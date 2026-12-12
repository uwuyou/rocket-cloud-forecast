#!/usr/bin/env python3
"""
从 FAA（Temporary Flight Restrictions / SPACE OPERATIONS 发射窗口）
与 The Space Devs Launch Library 2 获取火箭发射任务，
并按「火箭云 / 暮光现象（twilight phenomenon）」的观测条件逐条判断。

判断依据（球面地球近似）：
  1. 地面观测者处于地影中：发射场太阳高度角 h0 < 0°；
  2. 高空羽流仍被太阳照亮：羽流高度 A 需高于地影顶高
        z = R * (1 / cos(h0) - 1)
     羽流高度越高，可受光的太阳高度越低；80~100 km 主发光层约到 -10°，
     上面级羽流可延伸到 -18°；
  3. 天空不能太亮，也不能完全黑（观测带 -1°~-18°，覆盖主发光层到上面级）：
        -1° >= h0 >= -18°  -> 火箭云观测带（地面已暗、羽流受光）
        -0.83° > h0 > -1°  -> 曙暮光仍亮，可能出现但偏弱
        -21° < h0 < -18°  -> 只有更高处（二级/上面级）羽流受光
        h0 >= -0.83°       -> 太阳未落，地面受光，不满足
        h0 <= -21°         -> 地面全黑，需 >453 km 才有光，不满足

用法:
    python3 rocket_cloud.py [--days 30] [--refresh]
"""

import argparse
import csv
import datetime as dt
import hashlib
import json
import math
import os
import re
import sys
import urllib.request
import urllib.parse
from zoneinfo import ZoneInfo

try:
    from sgp4.api import Satrec, jday
    from sgp4.propagation import gstime
except Exception:  # 未安装 sgp4 时退化为无 TLE
    Satrec = None
    jday = None
    gstime = None

LL2_URL = "https://ll.thespacedevs.com/2.2.0/launch/upcoming/?limit=100&mode=detailed"
LL2_EVENT_URL = "https://ll.thespacedevs.com/2.2.0/event/upcoming/?limit=100&mode=normal"
LL2_PREV_URL = "https://ll.thespacedevs.com/2.2.0/launch/previous/?limit=100&mode=normal"
LL2_EVENT_PREV_URL = "https://ll.thespacedevs.com/2.2.0/event/previous/?limit=100&mode=normal"
# 历史返回单独回溯：LL2 每页 100 条事件约覆盖 6~8 个月，需翻页补齐往年任务
RETURN_ARCHIVE_START = dt.date(2024, 1, 1)
REENTRY_INDEX_URL = "https://exoplanet5.github.io/shenzhou-reentry/data/profiles.json"
REENTRY_BASE = "https://exoplanet5.github.io/shenzhou-reentry/"
REENTRY_SITE = "https://exoplanet5.github.io/shenzhou-reentry/"
FAA_TFR_URL = "https://tfr.faa.gov/tfrapi/getTfrList"
TLE_URL = "https://celestrak.org/NORAD/elements/gp.php?GROUP=STATIONS&FORMAT=tle"
TLE_CACHE = "tle_stations.txt"
NEWS_API = "https://api.spaceflightnewsapi.net/v4/articles/"
NEWS_CACHE = "news_cache.json"
NEWS_TTL = 6 * 3600
UA = "rocket-cloud-checker/1.0 (research)"

R_EARTH = 6371.0
R_GEO = 6371000.0
MU_GEO = 3.986004418e14
G_GEO = 9.80665
PRECISE = {"Second", "Minute", "Hour"}
SCORE = {"满足": 2, "可能": 1, "不满足": 0, "时间未定": -1}
# 仅刷新 NOTAM 时沿用上次构建时间，避免每半小时产生无意义的数据差异
SITE_STAMP = None


def _stamp():
    return SITE_STAMP or dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


# ---------------------------------------------------------------- 数据获取
def http_json(url, cache_path, refresh=False):
    if not refresh and os.path.exists(cache_path):
        with open(cache_path, encoding="utf-8") as f:
            return json.load(f)
    req = urllib.request.Request(url, headers={"User-Agent": UA, "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=60) as resp:
        data = json.load(resp)
    with open(cache_path, "w", encoding="utf-8") as f:
        json.dump(data, f, ensure_ascii=False)
    return data


# ---------------------------------------------------------------- 发射天气（Open-Meteo）
WX_CACHE = "wx_cache.json"
WX_PARAMS = "cloud_cover,wind_speed_10m,precipitation,temperature_2m"
OPEN_METEO = "https://api.open-meteo.com/v1/forecast"


def fetch_weather(pads, refresh=False):
    """按发射场坐标批量拉取未来 10 天逐小时云量/风/降水/气温（UTC）。"""
    cache = None
    if os.path.exists(WX_CACHE):
        try:
            with open(WX_CACHE, encoding="utf-8") as f:
                cache = json.load(f)
        except Exception:
            cache = None
    if not refresh and cache and cache.get("locations"):
        return cache
    uniq, seen = [], set()
    for lat, lon in pads:
        k = f"{round(float(lat), 3)},{round(float(lon), 3)}"
        if k in seen:
            continue
        seen.add(k)
        uniq.append((float(lat), float(lon), k))
    locs = {}
    for i in range(0, len(uniq), 20):
        chunk = uniq[i:i + 20]
        la = ",".join(f"{x[0]:.4f}" for x in chunk)
        lo = ",".join(f"{x[1]:.4f}" for x in chunk)
        url = (f"{OPEN_METEO}?latitude={la}&longitude={lo}"
               f"&hourly={WX_PARAMS}&forecast_days=10&timezone=UTC")
        req = urllib.request.Request(url, headers={"User-Agent": UA})
        try:
            with urllib.request.urlopen(req, timeout=60) as resp:
                data = json.load(resp)
        except Exception as exc:
            print(f"  ! 发射场天气获取失败（{len(chunk)} 个站点）：{exc}", file=sys.stderr)
            continue
        arr = data if isinstance(data, list) else [data]
        for (la_, lo_, k), d in zip(chunk, arr):
            h = d.get("hourly") or {}
            if not h.get("time"):
                continue
            locs[k] = {"time": h["time"],
                       "cloud": h.get("cloud_cover") or [],
                       "wind": h.get("wind_speed_10m") or [],
                       "precip": h.get("precipitation") or [],
                       "temp": h.get("temperature_2m") or []}
    if not locs and cache and cache.get("locations"):
        return cache
    out = {"generated_at": _stamp(), "locations": locs}
    with open(WX_CACHE, "w", encoding="utf-8") as f:
        json.dump(out, f, ensure_ascii=False)
    return out


def attach_news(rows):
    """按 LL2 发射 UUID 拉取 Spaceflight News 相关报道，6 小时内复用缓存。"""
    cache = {}
    if os.path.exists(NEWS_CACHE):
        try:
            with open(NEWS_CACHE, encoding="utf-8") as f:
                cache = json.load(f)
        except Exception:
            cache = {}
    now = dt.datetime.now(dt.timezone.utc)
    changed = False
    for r in rows:
        m = re.search(r"/launch/([0-9a-f-]{36})/", r.get("_ll2") or "")
        net = r.get("_net")
        if not m or not net:
            continue
        if not (now - dt.timedelta(days=4) <= net <= now + dt.timedelta(days=14)):
            continue
        uid = m.group(1)
        c = cache.get(uid)
        if c:
            try:
                age = (now - dt.datetime.fromisoformat(c["fetched"].replace("Z", "+00:00"))).total_seconds()
            except Exception:
                age = NEWS_TTL + 1
            if age < NEWS_TTL:
                r["_news"] = c.get("items") or []
                continue
        try:
            q = urllib.parse.urlencode({"launch": uid, "limit": 4, "ordering": "-published_at"})
            req = urllib.request.Request(NEWS_API + "?" + q, headers={"User-Agent": UA})
            with urllib.request.urlopen(req, timeout=20) as resp:
                data = json.load(resp)
            items = [{"title": a.get("title") or "",
                      "url": a.get("url") or "",
                      "site": a.get("news_site") or "",
                      "published": (a.get("published_at") or "")[:10]}
                     for a in (data.get("results") or [])][:4]
        except Exception as exc:
            print(f"  ! 相关报道获取失败 {uid[:8]}: {exc}", file=sys.stderr)
            items = (c or {}).get("items") or []
        cache[uid] = {"fetched": now.strftime("%Y-%m-%dT%H:%M:%SZ"), "items": items}
        r["_news"] = items
        changed = True
    if changed:
        with open(NEWS_CACHE, "w", encoding="utf-8") as f:
            json.dump(cache, f, ensure_ascii=False, indent=1)


def wx_lookup(wx, lat, lon, when):
    """取指定时刻最近整点的天气；超出 90 分钟或超预报范围返回 None。"""
    if not wx or when is None:
        return None
    loc = (wx.get("locations") or {}).get(f"{round(float(lat), 3)},{round(float(lon), 3)}")
    if not loc:
        return None
    times = loc.get("time") or []
    if not times:
        return None
    target = when.astimezone(dt.timezone.utc).replace(tzinfo=None)
    best_i, best_d = None, None
    for i, t in enumerate(times):
        try:
            ti = dt.datetime.fromisoformat(t)
        except Exception:
            continue
        d = abs((ti - target).total_seconds())
        if best_d is None or d < best_d:
            best_d, best_i = d, i
    if best_i is None or best_d > 5400:
        return None

    def g(key):
        arr = loc.get(key) or []
        return arr[best_i] if best_i < len(arr) else None

    return {"t": times[best_i], "cloud": g("cloud"), "wind": g("wind"),
            "precip": g("precip"), "temp": g("temp")}


def weather_score(wx):
    """云量/降水/风速折算的天气适宜度（0~100）。"""
    if not wx:
        return None
    c = wx.get("cloud") or 0
    p = wx.get("precip") or 0
    w = wx.get("wind") or 0
    s = 100 - min(70, c * 0.7) - min(20, p * 8) - min(15, max(0, w - 8) * 1.5)
    return int(max(0, min(100, round(s))))


def obs_score(level, wx):
    """把暮光等级与天气适宜度合成为可观测性评分（0~100）。"""
    base = {"满足": 100, "可能": 65, "不满足": 25}.get(level)
    if base is None:
        return None
    ws = weather_score(wx)
    if ws is None:
        return base
    return int(round(base * (0.55 + 0.45 * ws / 100)))


# ---------------------------------------------------------------- TLE / SGP4
def fetch_tle(refresh=False):
    """获取 CelesTrak STATIONS 组的公开 TLE（含 CSS 与神舟）。"""
    text = None
    if not refresh and os.path.exists(TLE_CACHE):
        with open(TLE_CACHE, encoding="utf-8") as f:
            text = f.read()
    if text is None:
        try:
            req = urllib.request.Request(TLE_URL, headers={"User-Agent": UA})
            with urllib.request.urlopen(req, timeout=60) as resp:
                text = resp.read().decode("utf-8", "replace")
            with open(TLE_CACHE, "w", encoding="utf-8") as f:
                f.write(text)
        except Exception as exc:
            print(f"  ! TLE 获取失败：{exc}", file=sys.stderr)
            if os.path.exists(TLE_CACHE):
                with open(TLE_CACHE, encoding="utf-8") as f:
                    text = f.read()
            else:
                return []
    return parse_tle(text)


def parse_tle(text):
    lines = [l.rstrip() for l in text.splitlines() if l.strip()]
    out = []
    for i in range(len(lines) - 2):
        if lines[i + 1].startswith("1 ") and lines[i + 2].startswith("2 "):
            name = lines[i].strip()
            if name.startswith("1 ") or name.startswith("2 "):
                continue
            out.append({"name": name, "line1": lines[i + 1], "line2": lines[i + 2]})
    return out


def _norm_name(s):
    return re.sub(r"[^A-Z0-9]+", " ", s.upper()).strip()


def match_tle(event_name, tles):
    """按神舟/联盟号编号匹配 TLE，避免误配空间站。"""
    n = _norm_name(event_name or "")
    for pattern in (r"SHENZHOU\s*(\d+)", r"SOYUZ\s*MS\s*(\d+)"):
        m = re.search(pattern, n)
        if not m:
            continue
        num = m.group(1)
        for t in tles:
            mt = re.search(pattern, _norm_name(t["name"]))
            if mt and mt.group(1) == num:
                return t
    return None


def _tle_epoch(sat):
    year = 2000 + sat.epochyr if sat.epochyr < 57 else 1900 + sat.epochyr
    return dt.datetime(year, 1, 1, tzinfo=dt.timezone.utc) + dt.timedelta(days=sat.epochdays - 1)


def tle_state(tle, when):
    """SGP4 推算指定时刻的 (lat, lon, alt_km, speed_kms)。"""
    if not Satrec or not tle:
        return None
    try:
        sat = Satrec.twoline2rv(tle["line1"], tle["line2"])
        jd, fr = jday(when.year, when.month, when.day, when.hour, when.minute,
                      when.second + when.microsecond / 1e6)
        err, r, v = sat.sgp4(jd, fr)
        if err != 0:
            return None
        theta = gstime(jd + fr)
        xe = r[0] * math.cos(theta) + r[1] * math.sin(theta)
        ye = -r[0] * math.sin(theta) + r[1] * math.cos(theta)
        ze = r[2]
        a = 6378.137
        f = 1 / 298.257223563
        e2 = f * (2 - f)
        p = math.hypot(xe, ye)
        lat = math.atan2(ze, p * (1 - e2))
        h = 0.0
        for _ in range(5):
            N = a / math.sqrt(1 - e2 * math.sin(lat) ** 2)
            h = p / math.cos(lat) - N
            lat = math.atan2(ze, p * (1 - e2 * N / (N + h)))
        lon = math.degrees(math.atan2(ye, xe))
        lon = (lon + 180) % 360 - 180
        speed = math.sqrt(v[0] ** 2 + v[1] ** 2 + v[2] ** 2)
        return math.degrees(lat), lon, h, speed
    except Exception:
        return None


def tle_orbit_track(tle, t_end, minutes=95, step=60):
    """从 TLE 生成逼真的在轨段轨迹（含地球自转引起的西移）。"""
    sat = Satrec.twoline2rv(tle["line1"], tle["line2"])
    lat, lon, alt, vin, met = [], [], [], [], []
    for sec in range(-minutes * 60, 1, step):
        t = t_end + dt.timedelta(seconds=sec)
        st = tle_state(tle, t)
        if not st:
            continue
        lat.append(st[0]); lon.append(st[1]); alt.append(st[2]); vin.append(st[3])
        met.append(float(sec))
    if not met:
        return None
    return {"label": "在轨（TLE）", "color": "#6ea8ff", "met0": met[0], "dt": step,
            "lat": lat, "lon": lon, "alt": alt, "vin": vin,
            "mach": [0.0] * len(met), "g": [0.0] * len(met)}


# ---------------------------------------------------------------- 太阳位置
def _julian_day(d):
    y, m = d.year, d.month
    day = d.day + (d.hour + d.minute / 60 + d.second / 3600) / 24
    if m <= 2:
        y -= 1
        m += 12
    a = math.floor(y / 100)
    b = 2 - a + math.floor(a / 4)
    return math.floor(365.25 * (y + 4716)) + math.floor(30.6001 * (m + 1)) + day + b - 1524.5


def solar_elevation(when_utc, lat, lon):
    """NOAA 太阳位置算法，返回太阳几何高度角（度）。lon 东经为正。"""
    jd = _julian_day(when_utc)
    t = (jd - 2451545.0) / 36525.0
    l0 = (280.46646 + t * (36000.76983 + 0.0003032 * t)) % 360
    m = 357.52911 + t * (35999.05029 - 0.0001537 * t)
    e = 0.016708634 - t * (0.000042037 + 0.0000001267 * t)
    mr = math.radians(m)
    c = (math.sin(mr) * (1.914602 - t * (0.004817 + 0.000014 * t))
         + math.sin(2 * mr) * (0.019993 - 0.000101 * t)
         + math.sin(3 * mr) * 0.000289)
    true_long = l0 + c
    omega = 125.04 - 1934.136 * t
    app_long = true_long - 0.00569 - 0.00478 * math.sin(math.radians(omega))
    eps0 = 23 + (26 + (21.448 - t * (46.815 + t * (0.00059 - t * 0.001813))) / 60) / 60
    eps = eps0 + 0.00256 * math.cos(math.radians(omega))
    decl = math.degrees(math.asin(
        math.sin(math.radians(eps)) * math.sin(math.radians(app_long))))
    y = math.tan(math.radians(eps / 2)) ** 2
    l0r = math.radians(l0)
    eqtime = 4 * math.degrees(
        y * math.sin(2 * l0r) - 2 * e * math.sin(mr)
        + 4 * e * y * math.sin(mr) * math.cos(2 * l0r)
        - 0.5 * y * y * math.sin(4 * l0r) - 1.25 * e * e * math.sin(2 * mr))
    minutes = when_utc.hour * 60 + when_utc.minute + when_utc.second / 60
    tst = (minutes + eqtime + 4 * lon) % 1440
    ha = tst / 4 - 180
    cosz = (math.sin(math.radians(lat)) * math.sin(math.radians(decl))
            + math.cos(math.radians(lat)) * math.cos(math.radians(decl))
            * math.cos(math.radians(ha)))
    cosz = max(-1.0, min(1.0, cosz))
    return 90 - math.degrees(math.acos(cosz))


def shadow_altitude(h0):
    """太阳高度角 h0(<0) 对应的地影顶高（km）。"""
    if h0 >= 0:
        return 0.0
    return R_EARTH * (1 / math.cos(math.radians(h0)) - 1)


def sunlit_at(h0, alt_km):
    if h0 >= 0:
        return True
    return shadow_altitude(h0) <= alt_km


def classify(h0):
    """返回 (等级, 说明)。等级 ∈ 满足/可能/不满足。晨昏对称，文案不分东西。

    火箭云观测带：太阳高度 -1° ~ -18°。
    """
    if h0 >= -0.833:
        return "不满足", f"太阳在地平线附近（h0 {h0:.1f}°），地面受光"
    z = shadow_altitude(h0)
    if h0 > -1:
        return "可能", f"曙暮光较亮（h0 {h0:.1f}°，地影顶 {z:.0f} km），羽流受光但天空偏亮"
    if h0 >= -18:
        note = ("80~100 km 羽流受光" if h0 >= -10
                else f"{z:.0f} km 以上羽流受光（主发光层已入影）")
        return "满足", f"地面已暗（h0 {h0:.1f}°，地影顶 {z:.0f} km），{note}"
    if h0 > -21:
        return "可能", f"地影顶 {z:.0f} km，仅更高处上面级羽流受光"
    return "不满足", f"夜间（h0 {h0:.1f}°），地影顶 {z:.0f} km，羽流不受光"


def day_twilight_runs(local_date, tz, lat, lon):
    """该地该日出现「满足/可能」晨昏时段，晨、昏都包含。"""
    start = dt.datetime.combine(local_date, dt.time(0, 0), tzinfo=tz)
    runs, cur, cur_lvl = [], None, None
    for i in range(0, 24 * 60 + 1):
        t = start + dt.timedelta(minutes=i)
        lvl = classify(solar_elevation(t.astimezone(dt.timezone.utc), lat, lon))[0]
        lvl = lvl if lvl in ("满足", "可能") else None
        if lvl != cur_lvl:
            if cur_lvl and cur is not None:
                runs.append((cur, t - dt.timedelta(minutes=1), cur_lvl))
            cur = t if lvl else None
            cur_lvl = lvl
    if cur_lvl and cur is not None:
        runs.append((cur, start + dt.timedelta(days=1), cur_lvl))
    return runs


def twilight_phase(t_utc, lat, lon):
    """判晨/昏：10 分钟后太阳升高为晨，降低为昏。"""
    h0 = solar_elevation(t_utc, lat, lon)
    h1 = solar_elevation(t_utc + dt.timedelta(minutes=10), lat, lon)
    return "晨" if h1 > h0 else "昏"


def _chaikin(points, iterations=3):
    pts = list(points)
    for _ in range(iterations):
        out = []
        for i, a in enumerate(pts):
            b = pts[(i + 1) % len(pts)]
            out.append((a[0] * 0.75 + b[0] * 0.25, a[1] * 0.75 + b[1] * 0.25))
            out.append((a[0] * 0.25 + b[0] * 0.75, a[1] * 0.25 + b[1] * 0.75))
        pts = out
    return pts


def _poly_area(points):
    area = 0.0
    for i, p in enumerate(points):
        q = points[(i + 1) % len(points)]
        area += p[0] * q[1] - q[0] * p[1]
    return abs(area / 2)


def _contour_loops(vals, nx, ny, lat_min, lon_min, step):
    """Marching squares，把标量场零等值线拼成闭合环。"""
    segs = []

    def interp(p1, p2, v1, v2):
        t = v1 / (v1 - v2)
        return (p1[0] + (p2[0] - p1[0]) * t, p1[1] + (p2[1] - p1[1]) * t)

    for i in range(nx - 1):
        for j in range(ny - 1):
            la, lo = lat_min + i * step, lon_min + j * step
            p00, p10 = (la, lo), (la, lo + step)
            p11, p01 = (la + step, lo + step), (la + step, lo)
            v00, v10 = vals[i * ny + j], vals[i * ny + j + 1]
            v11, v01 = vals[(i + 1) * ny + j + 1], vals[(i + 1) * ny + j]
            e = []
            if (v00 > 0) != (v10 > 0):
                e.append(interp(p00, p10, v00, v10))
            if (v10 > 0) != (v11 > 0):
                e.append(interp(p10, p11, v10, v11))
            if (v11 > 0) != (v01 > 0):
                e.append(interp(p11, p01, v11, v01))
            if (v01 > 0) != (v00 > 0):
                e.append(interp(p01, p00, v01, v00))
            if len(e) == 2:
                segs.append((e[0], e[1]))
            elif len(e) == 4:
                center = (v00 + v10 + v11 + v01) / 4
                if center > 0:
                    segs.append((e[0], e[1]))
                    segs.append((e[2], e[3]))
                else:
                    segs.append((e[1], e[2]))
                    segs.append((e[3], e[0]))

    def key(p):
        return (round(p[0], 7), round(p[1], 7))

    adj = {}
    for idx, s in enumerate(segs):
        for p in s:
            adj.setdefault(key(p), []).append(idx)
    used = [False] * len(segs)
    loops = []
    for idx in range(len(segs)):
        if used[idx]:
            continue
        used[idx] = True
        s = segs[idx]
        start_key = key(s[0])
        cur = s[1]
        loop = [s[0], s[1]]
        closed = False
        for _ in range(20000):
            if key(cur) == start_key:
                closed = True
                break
            nxt = next((k for k in adj.get(key(cur), []) if not used[k]), None)
            if nxt is None:
                break
            used[nxt] = True
            t = segs[nxt]
            cur = t[1] if key(t[0]) == key(cur) else t[0]
            loop.append(cur)
        if closed and len(loop) > 6:
            if key(loop[0]) == key(loop[-1]):
                loop.pop()
            loops.append(loop)
    return loops


def _visibility_png(vals, scores, nx, ny, lat_span, lon_span):
    """把可见性评分场画成带透明通道的 PNG，供 Cesium 贴地显示。"""
    if max(vals) <= 0:
        return ""
    from PIL import Image
    import base64
    import io
    W, H = 420, 280
    stops = [(0.0, (111, 91, 214)), (0.32, (168, 111, 201)), (0.5, (226, 154, 99)),
             (0.68, (255, 191, 116)), (0.84, (169, 227, 162)), (1.0, (232, 255, 216))]

    def palette(v):
        v = max(0.0, min(1.0, v))
        for k in range(1, len(stops)):
            if v <= stops[k][0]:
                a, b = stops[k - 1], stops[k]
                t = (v - a[0]) / max(1e-6, b[0] - a[0])
                return tuple(int(a[1][c] + (b[1][c] - a[1][c]) * t) for c in range(3))
        return stops[-1][1]

    def sample(arr, fi, fj):
        i0 = max(0, min(nx - 1, int(fi)))
        j0 = max(0, min(ny - 1, int(fj)))
        i1, j1 = min(nx - 1, i0 + 1), min(ny - 1, j0 + 1)
        ti, tj = fi - i0, fj - j0
        return (arr[i0 * ny + j0] * (1 - ti) * (1 - tj) + arr[i1 * ny + j0] * ti * (1 - tj)
                + arr[i0 * ny + j1] * (1 - ti) * tj + arr[i1 * ny + j1] * ti * tj)

    im = Image.new("RGBA", (W, H), (0, 0, 0, 0))
    px = im.load()
    for py in range(H):
        fi = (1.0 - py / (H - 1)) * (nx - 1)
        for pxx in range(W):
            fj = (pxx / (W - 1)) * (ny - 1)
            m = sample(vals, fi, fj)
            alpha = int(max(0.0, min(1.0, m * 1.6)) * 0.6 * 255)
            if alpha <= 1:
                continue
            r, g, b = palette(sample(scores, fi, fj))
            px[pxx, py] = (r, g, b, alpha)
    buf = io.BytesIO()
    im.save(buf, "PNG", optimize=True)
    return "data:image/png;base64," + base64.b64encode(buf.getvalue()).decode()


def observation_region(when_utc, lat, lon, alt_km=100.0):
    """返回发射时刻 100 km 主发光层羽流的有效观测范围。

    观测者只负责“天空够暗”（太阳高度 ≤ -1°）；羽流受光由发射场上空
    太阳高度计算。距离同时受两个条件限制：
      1. 100 km 羽流的地平距离（约 1130 km）；
      2. 有效观测仰角 ≥ 6°（约 950 km，避免贴地平线的大气消光）。
    """
    R = 6371.0
    horizon = R * math.acos(R / (R + alt_km))
    max_dist = min(horizon, alt_km / math.tan(math.radians(6.0)))
    h_pad = solar_elevation(when_utc, lat, lon)
    shadow_pad = shadow_altitude(h_pad)
    step = 0.3
    lat_span = 12.0
    lon_span = 18.0 / max(0.3, math.cos(math.radians(lat)))
    lat_min, lon_min = lat - lat_span, lon - lon_span
    nx = int(2 * lat_span / step) + 1
    ny = int(2 * lon_span / step) + 1
    vals = [0.0] * (nx * ny)
    scores = [0.0] * (nx * ny)
    cells = 0
    for i in range(nx):
        la = lat_min + i * step
        for j in range(ny):
            lo = lon_min + j * step
            h_obs = solar_elevation(when_utc, la, lo)
            dist = _dist_km((lat, lon), (la, lo))
            margin = min(-1.0 - h_obs,
                         (alt_km - shadow_pad) / 10.0,
                         (max_dist - dist) / 100.0,
                         (h_obs + 18.0) / 10.0)
            vals[i * ny + j] = margin
            if margin > 0:
                cells += 1
                dark = max(0.0, min(1.0, (-1.0 - h_obs) / 17.0))
                prox = max(0.0, min(1.0, 1.0 - dist / max_dist))
                illum = max(0.0, min(1.0, (alt_km - shadow_pad) / max(1.0, alt_km)))
                scores[i * ny + j] = 0.5 * dark + 0.4 * prox + 0.1 * illum
            else:
                scores[i * ny + j] = -1.0
    loops = [p for p in _contour_loops(vals, nx, ny, lat_min, lon_min, step)
             if _poly_area(p) > step * step * 1.2]
    polygons = [[[round(q[0], 4), round(q[1], 4)] for q in _chaikin(p, 3)] for p in loops]
    grid_bounds = [[round(lat_min, 4), round(lon_min, 4)],
                   [round(lat_min + 2 * lat_span, 4), round(lon_min + 2 * lon_span, 4)]]
    raster = _visibility_png(vals, scores, nx, ny, lat_span, lon_span)
    return {"polygons": polygons, "cells": cells, "horizonKm": round(max_dist),
            "altKm": alt_km, "gridBounds": grid_bounds, "raster": raster}


def twilight_window(local_date, tz, lat, lon):
    """返回该地该日（当地日期）满足典型火箭云的时段列表[(start,end)]。"""
    start = dt.datetime.combine(local_date, dt.time(0, 0), tzinfo=tz)
    runs, cur = [], None
    for i in range(0, 24 * 60 + 1):
        t = start + dt.timedelta(minutes=i)
        h0 = solar_elevation(t.astimezone(dt.timezone.utc), lat, lon)
        ok = classify(h0)[0] == "满足"
        if ok and cur is None:
            cur = t
        elif not ok and cur is not None:
            runs.append((cur, t - dt.timedelta(minutes=1)))
            cur = None
    if cur is not None:
        runs.append((cur, start + dt.timedelta(days=1)))
    return runs


# ---------------------------------------------------------------- 解析
def parse_ll2(data):
    rows = []
    for r in data.get("results", []):
        pad = r.get("pad") or {}
        loc = pad.get("location") or {}
        try:
            lat = float(pad.get("latitude"))
            lon = float(pad.get("longitude"))
        except (TypeError, ValueError):
            continue
        net = dt.datetime.fromisoformat(r["net"].replace("Z", "+00:00"))
        prec = (r.get("net_precision") or {}).get("name", "")
        window = []
        for key in ("window_start", "window_end"):
            v = r.get(key)
            if v:
                window.append(dt.datetime.fromisoformat(v.replace("Z", "+00:00")))
        tzname = loc.get("timezone_name") or "UTC"
        try:
            tz = ZoneInfo(tzname)
        except Exception:
            tz, tzname = dt.timezone.utc, "UTC"
        orbit = (r.get("mission") or {}).get("orbit") or {}
        rows.append({
            "source": "LL2",
            "name": r.get("name", ""),
            "rocket": ((r.get("rocket") or {}).get("configuration") or {}).get("full_name", ""),
            "provider": (r.get("launch_service_provider") or {}).get("name", ""),
            "mission": (r.get("mission") or {}).get("name", ""),
            "orbit": orbit.get("abbrev") or "",
            "orbit_name": orbit.get("name") or "",
            "apogee": orbit.get("apogee"),
            "perigee": orbit.get("perigee"),
            "inclination": orbit.get("inclination"),
            "site": loc.get("name", ""),
            "country": loc.get("country_code", ""),
            "lat": lat, "lon": lon, "tz": tz, "tzname": tzname,
            "net": net, "precision": prec,
            "window": sorted(set(window)),
            "status": (r.get("status") or {}).get("abbrev", ""),
            "image": r.get("image") or "",
            "desc": ((r.get("mission") or {}).get("description") or "")[:700],
            "mission_type": (r.get("mission") or {}).get("type") or "",
            "webcast_live": bool(r.get("webcast_live")),
            "probability": r.get("probability"),
            "weather_concerns": r.get("weather_concerns") or "",
            "vid": _ll2_video_urls(r),
            "landing": _ll2_landing(r),
            "ll2_url": r.get("url") or "",
            "slug": r.get("slug") or "",
        })
    return rows


def _ll2_video_urls(r):
    """提取官方/直播视频链接，优先 YouTube 与官方频道。"""
    raw = r.get("vidURLs") or (r.get("mission") or {}).get("vid_urls") or []
    out = []
    for v in raw:
        url = v.get("url")
        if not url:
            continue
        out.append({"url": url,
                    "title": v.get("title") or "",
                    "src": v.get("source") or "",
                    "pub": v.get("publisher") or "",
                    "type": v.get("type") or ""})
    def rank(x):
        src = (x.get("src") or "").lower()
        return 0 if ("youtube" in src or "spacex" in src or "官方" in (x.get("pub") or "")) else 1
    out.sort(key=rank)
    return out[:3]


def _ll2_landing(r):
    """提取一级/助推器着陆信息（LL2 detailed 才有）。"""
    for st in (r.get("rocket") or {}).get("launcher_stage") or []:
        ld = st.get("landing")
        if not ld:
            continue
        loc = ld.get("location") or {}
        return {
            "attempt": bool(ld.get("attempt")),
            "success": ld.get("success"),
            "desc": (ld.get("description") or "")[:200],
            "loc": loc.get("name") or loc.get("abbrev") or "",
            "downrange": ld.get("downrange_distance"),
            "type": st.get("type") or "",
            "reused": bool(st.get("reused")),
        }
    return None


MONTHS = {m: i for i, m in enumerate(
    ["January", "February", "March", "April", "May", "June", "July",
     "August", "September", "October", "November", "December"], 1)}

# ---------------------------------------------------------------- 返回/着陆事件
EVENT_TYPES = {"Spacecraft Landing", "Spacecraft Reentry"}
EVENT_SITES = [
    (("jiuquan", "dongfeng"), (41.30, 100.10, "Asia/Shanghai", "东风着陆场（酒泉附近）")),
    (("white sands",), (32.50, -106.30, "America/Denver", "白沙导弹靶场（美国·新墨西哥）")),
    (("kennedy",), (28.52, -80.65, "America/New_York", "肯尼迪航天中心（美国·佛罗里达）")),
    (("vandenberg",), (34.63, -120.61, "America/Los_Angeles", "范登堡太空军基地（美国·加州）")),
    (("wallops",), (37.94, -75.47, "America/New_York", "沃洛普斯飞行设施（美国·弗吉尼亚）")),
    (("starbase", "boca chica"), (25.997, -97.156, "America/Chicago", "星舰基地（美国·德州）")),
    (("mahia",), (-39.26, 177.87, "Pacific/Auckland", "火箭实验室1号发射场（新西兰）")),
    (("dzhezkazgan", "zhezkazgan"), (47.78, 67.77, "Asia/Almaty", "杰兹卡兹甘着陆区（哈萨克斯坦）")),
]


def geocode_event(location):
    low = (location or "").lower()
    for keys, (lat, lon, tzname, zh) in EVENT_SITES:
        if any(k in low for k in keys):
            try:
                return lat, lon, ZoneInfo(tzname), zh
            except Exception:
                return lat, lon, dt.timezone.utc, zh
    return None


def _cn_num(n):
    digits = "零一二三四五六七八九"
    if n < 10:
        return digits[n]
    if n < 20:
        return "十" + (digits[n % 10] if n % 10 else "")
    if n < 100:
        t, o = divmod(n, 10)
        return digits[t] + "十" + (digits[o] if o else "")
    return str(n)


def zh_event(name):
    m = re.search(r"Shenzhou\s*(\d+)\s+Landing", name or "", re.I)
    if m:
        return f"神舟{_cn_num(int(m.group(1)))}号返回"
    out = name or ""
    for a, b in (("Dream Chaser Landing", "追梦者飞船返回着陆"),
                 ("Starliner-1 Landing", "星际客机 Starliner-1 返回着陆"),
                 ("Soyuz", "联盟号"), ("Splashdown", "溅落"),
                 ("Landing", "返回着陆"), ("Reentry", "再入")):
        out = out.replace(a, b)
    return out


def parse_ll2_events(data):
    """解析 LL2 的返回/着陆事件，仅保留可定位到地面的条目。"""
    out = []
    for e in data.get("results", []):
        ty = (e.get("type") or {}).get("name", "")
        if ty not in EVENT_TYPES:
            continue
        loc = e.get("location") or ""
        geo = geocode_event(loc)
        if geo is None:
            continue
        try:
            net = dt.datetime.fromisoformat(e["date"].replace("Z", "+00:00"))
        except Exception:
            continue
        name = e.get("name", "")
        out.append({
            "source": "LL2 事件", "kind": "return",
            "name": name, "mission": name,
            "rocket": "神舟载人飞船" if "shenzhou" in name.lower() else "载人飞船",
            "provider": ", ".join(a.get("name", "") for a in (e.get("agencies") or [])),
            "site": loc, "siteZh": geo[3], "country": "",
            "lat": geo[0], "lon": geo[1], "tz": geo[2],
            "tzname": getattr(geo[2], "key", "UTC"),
            "net": net, "precision": (e.get("date_precision") or {}).get("name", ""),
            "window": [], "status": "Spacecraft Landing",
        })
    return out


def _uniq_events(events):
    seen, out = set(), []
    for e in events:
        k = ((e.get("name") or "").strip().lower(), e["net"].strftime("%Y%m%d%H%M"))
        if k in seen:
            continue
        seen.add(k)
        out.append(e)
    return out


def fetch_prev_events(refresh=False, since=RETURN_ARCHIVE_START, max_pages=8):
    """分页拉取历史返回/着陆事件，回溯到 since 之前，补齐往年任务。"""
    since_txt = dt.datetime(since.year, since.month, since.day,
                            tzinfo=dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    out, offset, pages = [], 0, 0
    while pages < max_pages:
        path = "ll2_events_previous.json" if offset == 0 else f"ll2_events_previous_{offset}.json"
        url = LL2_EVENT_PREV_URL + ("" if offset == 0 else f"&offset={offset}")
        try:
            data = http_json(url, path, refresh)
        except Exception as e:
            print(f"LL2 历史返回事件获取失败（offset={offset}）: {e}")
            break
        res = data.get("results") or []
        out += parse_ll2_events(data)
        pages += 1
        dates = [e.get("date") for e in res if e.get("date")]
        if not res or not dates or not data.get("next"):
            break
        if min(dates) < since_txt:
            break
        offset += len(res)
    return _uniq_events(out)


def fetch_reentry_forecasts(refresh=False):
    """拉取 Shenzhou Reentry 站点的再入模型（离轨/再入/黑障/着陆）。"""
    index = http_json(REENTRY_INDEX_URL, "reentry_profiles.json", refresh)
    out = []
    for prof in index.get("profiles", []):
        for m in prof.get("missions", []):
            fid = m.get("id") or "mission"
            try:
                out.append(http_json(REENTRY_BASE + m["file"], f"reentry_{fid}.json", refresh))
            except Exception:
                continue
    return out


def match_reentry_forecast(event, forecasts):
    m = re.search(r"shenzhou\s*[- ]?(\d+)", event.get("name", ""), re.I)
    if not m:
        return None
    num = int(m.group(1))
    for f in forecasts:
        meta = f.get("meta") or {}
        mv = re.search(r"shenzhou\s*[- ]?(\d+)", meta.get("vehicle", ""), re.I)
        if not mv or int(mv.group(1)) != num:
            continue
        md = meta.get("date")
        try:
            if md and abs((dt.date.fromisoformat(md) - event["net"].date()).days) > 1:
                continue
        except ValueError:
            pass
        return f
    return None


def reentry_timeline(f):
    meta = f.get("meta") or {}
    t0txt = (f.get("tle_ref") or {}).get("t0")
    landing = meta.get("landing") or {}
    if not t0txt or "lat" not in landing:
        return None
    t0 = dt.datetime.fromisoformat(t0txt.replace("Z", "+00:00"))
    events = {e.get("key"): e.get("met") for e in (f.get("events") or [])}

    def at(sec):
        return t0 + dt.timedelta(seconds=sec) if sec is not None else None

    phases = meta.get("phases") or []
    land_met = events.get("landing")
    if land_met is None and phases:
        land_met = phases[-1].get("until")
    if land_met is None:
        return None
    plasma = (meta.get("plasma_intervals") or [None])[0]
    return {
        "url": REENTRY_SITE,
        "burn": at(events.get("ignition", 0)),
        "entry": at(events.get("entry_interface")),
        "plasma": ((at(plasma[0]), at(plasma[1]))
                   if plasma and plasma[0] is not None else None),
        "touchdown": at(land_met),
        "landing": [float(landing["lat"]), float(landing["lon"])],
        "site": landing.get("name") or "",
    }


def _reentry_site_data(re, tz):
    """转换为前端直接可用的当地/UTC 时间文本。"""
    if not re:
        return None

    def pair(t):
        if t is None:
            return None
        return {"local": t.astimezone(tz).strftime("%m-%d %H:%M"),
                "utc": t.strftime("%H:%M:%SZ")}

    plasma = re.get("plasma")
    return {
        "url": "reentry.html",
        "burn": pair(re.get("burn")),
        "entry": pair(re.get("entry")),
        "touchdown": pair(re.get("touchdown")),
        "plasma": ({"local": (plasma[0].astimezone(tz).strftime("%H:%M") + "–"
                              + plasma[1].astimezone(tz).strftime("%H:%M")),
                    "utc": plasma[0].strftime("%H:%M") + "–" + plasma[1].strftime("%H:%M") + "Z"}
                   if plasma else None),
        "site": re.get("site") or "",
    }


# ---------------------------------------------------------------- 合成再入模型
REENTRY_SYNTH_EVENTS = [
    (0, "ignition", True), (160, "burn_end", False),
    (1464, "sm_separation", False), (1527, "trim", False),
    (1710, "entry_interface", True), (1750, "blackout_start", False),
    (1900, "peak_heating", False), (2050, "blackout_end", False),
    (2100, "max_g", False), (2230, "mach1", False),
    (2470, "chute", True), (2620, "main", False),
    (2760, "shield", False), (2928, "landing", True),
]


def _slerp(lat1, lon1, lat2, lon2, f):
    """球面大圆插值，用于从离轨点到落点生成地面航迹。"""
    p1, l1 = math.radians(lat1), math.radians(lon1)
    p2, l2 = math.radians(lat2), math.radians(lon2)
    v1 = (math.cos(p1) * math.cos(l1), math.cos(p1) * math.sin(l1), math.sin(p1))
    v2 = (math.cos(p2) * math.cos(l2), math.cos(p2) * math.sin(l2), math.sin(p2))
    dot = max(-1.0, min(1.0, sum(a * b for a, b in zip(v1, v2))))
    d = math.acos(dot)
    if d < 1e-9:
        return lat1, lon1
    s = math.sin(d)
    w1, w2 = math.sin((1 - f) * d) / s, math.sin(f * d) / s
    x = w1 * v1[0] + w2 * v2[0]
    y = w1 * v1[1] + w2 * v2[1]
    z = w1 * v1[2] + w2 * v2[2]
    return math.degrees(math.asin(max(-1.0, min(1.0, z)))), math.degrees(math.atan2(y, x))


def _destination(lat, lon, bearing, dist_km):
    """从起点沿方位角飞过 dist_km 后的落点。"""
    d = dist_km / R_EARTH
    br = math.radians(bearing)
    p1, l1 = math.radians(lat), math.radians(lon)
    p2 = math.asin(math.sin(p1) * math.cos(d) + math.cos(p1) * math.sin(d) * math.cos(br))
    l2 = l1 + math.atan2(math.sin(br) * math.sin(d) * math.cos(p1),
                         math.cos(d) - math.sin(p1) * math.sin(p2))
    return math.degrees(p2), (math.degrees(l2) + 180) % 360 - 180


def _descent_approach_bearing(lat, incl):
    """由轨道倾角与落点纬度推算下降段再入航迹的来向方位角。

    轨道地面航迹满足 sin(航向) = cos(i) / cos(lat)；下降段航向为
    180° - asin(...)（自西北向东南/自西向东）。返回从落点指向上游
    （再入界面）的方位角，使再入走廊沿真实轨道方向进入。
    """
    c = math.cos(math.radians(incl)) / max(1e-6, math.cos(math.radians(lat)))
    c = max(-1.0, min(1.0, c))
    heading = 180.0 - math.degrees(math.asin(c))
    return (heading + 180.0) % 360.0


# 公开资料近似参数（kg / N / s），用于三维弹道模拟，不代表厂家精确数据
# 分级数据取自各型号公开的发动机推力、推进剂质量与工作秒数；
# boosters 为并联助推器（数量 × 单台推力/装药），在起飞段与芯级同时工作。
ROCKET_SPECS = {
    "Falcon Heavy": {
        "stages": [
            {"thrust_sl": 7607000, "thrust_vac": 8227000, "isp_sl": 283, "isp_vac": 311,
             "dry": 25600, "prop": 411000, "burn": 162},
            {"thrust_sl": 981000, "thrust_vac": 981000, "isp_sl": 348, "isp_vac": 348,
             "dry": 4000, "prop": 111500, "burn": 397},
        ],
        "boosters": {"count": 2, "thrust_sl": 7607000, "thrust_vac": 8227000,
                     "isp_sl": 283, "isp_vac": 311, "dry": 25600, "prop": 411000, "burn": 162},
        "fairing": 1900, "payload": 15000, "diameter": 3.7, "cd": 0.30,
        "fairing_t": 210, "pitch_k": 0.50,
    },
    "Falcon 9": {
        "stages": [
            {"thrust_sl": 7607000, "thrust_vac": 8227000, "isp_sl": 283, "isp_vac": 311,
             "dry": 25600, "prop": 411000, "burn": 162},
            {"thrust_sl": 981000, "thrust_vac": 981000, "isp_sl": 348, "isp_vac": 348,
             "dry": 4000, "prop": 111500, "burn": 397},
        ],
        "fairing": 1900, "payload": 6000, "diameter": 3.7, "cd": 0.30,
        "fairing_t": 210, "pitch_k": 0.55,
    },
    "Electron": {
        "stages": [
            {"thrust_sl": 216000, "thrust_vac": 238000, "isp_sl": 303, "isp_vac": 333,
             "dry": 950, "prop": 9250, "burn": 154},
            {"thrust_sl": 25800, "thrust_vac": 25800, "isp_sl": 343, "isp_vac": 343,
             "dry": 250, "prop": 2050, "burn": 343},
        ],
        "fairing": 50, "payload": 300, "diameter": 1.2, "cd": 0.35,
        "fairing_t": 150, "pitch_k": 0.70,
    },
    "Long March 2F": {
        "stages": [
            {"thrust_sl": 2962000, "thrust_vac": 3300000, "isp_sl": 261, "isp_vac": 289,
             "dry": 9500, "prop": 170000, "burn": 160},
            {"thrust_sl": 742000, "thrust_vac": 742000, "isp_sl": 289, "isp_vac": 300,
             "dry": 4000, "prop": 60000, "burn": 300},
        ],
        "boosters": {"count": 4, "thrust_sl": 740400, "thrust_vac": 816000,
                     "isp_sl": 261, "isp_vac": 289, "dry": 3500, "prop": 41000, "burn": 128},
        "fairing": 800, "payload": 8400, "diameter": 3.35, "cd": 0.32,
        "fairing_t": 200, "pitch_k": 0.50,
    },
    "Long March 2D": {
        "stages": [
            {"thrust_sl": 2962000, "thrust_vac": 3300000, "isp_sl": 261, "isp_vac": 289,
             "dry": 9500, "prop": 182000, "burn": 165},
            {"thrust_sl": 742000, "thrust_vac": 742000, "isp_sl": 289, "isp_vac": 300,
             "dry": 4000, "prop": 60000, "burn": 300},
        ],
        "fairing": 400, "payload": 3500, "diameter": 3.35, "cd": 0.32,
        "fairing_t": 200, "pitch_k": 0.55,
    },
    "Long March 2C": {
        "stages": [
            {"thrust_sl": 2962000, "thrust_vac": 3300000, "isp_sl": 261, "isp_vac": 289,
             "dry": 9500, "prop": 162000, "burn": 150},
            {"thrust_sl": 742000, "thrust_vac": 742000, "isp_sl": 289, "isp_vac": 300,
             "dry": 4000, "prop": 54000, "burn": 290},
        ],
        "fairing": 400, "payload": 3850, "diameter": 3.35, "cd": 0.32,
        "fairing_t": 200, "pitch_k": 0.55,
    },
    "Long March 4C": {
        "stages": [
            {"thrust_sl": 2962000, "thrust_vac": 3300000, "isp_sl": 261, "isp_vac": 289,
             "dry": 9500, "prop": 168000, "burn": 160},
            {"thrust_sl": 742000, "thrust_vac": 742000, "isp_sl": 289, "isp_vac": 300,
             "dry": 4000, "prop": 40000, "burn": 130},
            {"thrust_sl": 100000, "thrust_vac": 110000, "isp_sl": 290, "isp_vac": 310,
             "dry": 1200, "prop": 14000, "burn": 380},
        ],
        "fairing": 500, "payload": 3000, "diameter": 3.35, "cd": 0.32,
        "fairing_t": 200, "pitch_k": 0.55,
    },
    "Long March 4B": {
        "stages": [
            {"thrust_sl": 2962000, "thrust_vac": 3300000, "isp_sl": 261, "isp_vac": 289,
             "dry": 9500, "prop": 168000, "burn": 160},
            {"thrust_sl": 742000, "thrust_vac": 742000, "isp_sl": 289, "isp_vac": 300,
             "dry": 4000, "prop": 40000, "burn": 130},
            {"thrust_sl": 100000, "thrust_vac": 110000, "isp_sl": 290, "isp_vac": 310,
             "dry": 1200, "prop": 12000, "burn": 380},
        ],
        "fairing": 500, "payload": 2800, "diameter": 3.35, "cd": 0.32,
        "fairing_t": 200, "pitch_k": 0.55,
    },
    "Long March 6A": {
        "stages": [
            {"thrust_sl": 2400000, "thrust_vac": 2680000, "isp_sl": 300, "isp_vac": 335,
             "dry": 12000, "prop": 150000, "burn": 170},
            {"thrust_sl": 180000, "thrust_vac": 180000, "isp_sl": 342, "isp_vac": 342,
             "dry": 5000, "prop": 50000, "burn": 400},
        ],
        "boosters": {"count": 2, "thrust_sl": 1200000, "thrust_vac": 1340000,
                     "isp_sl": 300, "isp_vac": 335, "dry": 6000, "prop": 60000, "burn": 150},
        "fairing": 800, "payload": 4500, "diameter": 3.35, "cd": 0.32,
        "fairing_t": 200, "pitch_k": 0.55,
    },
    "Long March 6C": {
        "stages": [
            {"thrust_sl": 2400000, "thrust_vac": 2680000, "isp_sl": 300, "isp_vac": 335,
             "dry": 12000, "prop": 150000, "burn": 170},
            {"thrust_sl": 180000, "thrust_vac": 180000, "isp_sl": 342, "isp_vac": 342,
             "dry": 5000, "prop": 50000, "burn": 400},
        ],
        "fairing": 800, "payload": 2000, "diameter": 3.35, "cd": 0.32,
        "fairing_t": 200, "pitch_k": 0.55,
    },
    "Long March 8A": {
        "stages": [
            {"thrust_sl": 2400000, "thrust_vac": 2680000, "isp_sl": 300, "isp_vac": 335,
             "dry": 12000, "prop": 170000, "burn": 175},
            {"thrust_sl": 200000, "thrust_vac": 200000, "isp_sl": 442, "isp_vac": 442,
             "dry": 5000, "prop": 40000, "burn": 500},
        ],
        "fairing": 800, "payload": 7000, "diameter": 3.35, "cd": 0.32,
        "fairing_t": 200, "pitch_k": 0.55,
    },
    "Long March 8": {
        "stages": [
            {"thrust_sl": 2400000, "thrust_vac": 2680000, "isp_sl": 300, "isp_vac": 335,
             "dry": 12000, "prop": 170000, "burn": 175},
            {"thrust_sl": 180000, "thrust_vac": 180000, "isp_sl": 438, "isp_vac": 438,
             "dry": 5000, "prop": 40000, "burn": 500},
        ],
        "fairing": 800, "payload": 8100, "diameter": 3.35, "cd": 0.32,
        "fairing_t": 200, "pitch_k": 0.55,
    },
    "Long March 12": {
        "stages": [
            {"thrust_sl": 5000000, "thrust_vac": 5400000, "isp_sl": 300, "isp_vac": 335,
             "dry": 20000, "prop": 330000, "burn": 165},
            {"thrust_sl": 360000, "thrust_vac": 360000, "isp_sl": 342, "isp_vac": 342,
             "dry": 8000, "prop": 80000, "burn": 400},
        ],
        "fairing": 1200, "payload": 10000, "diameter": 3.8, "cd": 0.32,
        "fairing_t": 200, "pitch_k": 0.55,
    },
    "Zhuque-3": {
        "stages": [
            {"thrust_sl": 6600000, "thrust_vac": 7200000, "isp_sl": 285, "isp_vac": 310,
             "dry": 30000, "prop": 400000, "burn": 190},
            {"thrust_sl": 600000, "thrust_vac": 600000, "isp_sl": 350, "isp_vac": 350,
             "dry": 6000, "prop": 60000, "burn": 420},
        ],
        "fairing": 1200, "payload": 18000, "diameter": 4.5, "cd": 0.33,
        "fairing_t": 200, "pitch_k": 0.50,
    },
    "Zhuque-2": {
        "stages": [
            {"thrust_sl": 2800000, "thrust_vac": 3100000, "isp_sl": 285, "isp_vac": 310,
             "dry": 12000, "prop": 160000, "burn": 170},
            {"thrust_sl": 120000, "thrust_vac": 120000, "isp_sl": 350, "isp_vac": 350,
             "dry": 3000, "prop": 20000, "burn": 400},
        ],
        "fairing": 600, "payload": 4000, "diameter": 4.5, "cd": 0.33,
        "fairing_t": 180, "pitch_k": 0.55,
    },
    "Kinetica 1": {
        "stages": [
            {"thrust_sl": 2000000, "thrust_vac": 2200000, "isp_sl": 250, "isp_vac": 270,
             "dry": 4000, "prop": 100000, "burn": 60},
            {"thrust_sl": 800000, "thrust_vac": 900000, "isp_sl": 270, "isp_vac": 290,
             "dry": 2500, "prop": 20000, "burn": 60},
            {"thrust_sl": 300000, "thrust_vac": 340000, "isp_sl": 280, "isp_vac": 300,
             "dry": 1200, "prop": 8000, "burn": 60},
            {"thrust_sl": 100000, "thrust_vac": 110000, "isp_sl": 290, "isp_vac": 310,
             "dry": 600, "prop": 3000, "burn": 60},
        ],
        "fairing": 600, "payload": 1500, "diameter": 2.65, "cd": 0.35,
        "fairing_t": 120, "pitch_k": 0.75,
    },
    "Kuaizhou 11": {
        "stages": [
            {"thrust_sl": 1200000, "thrust_vac": 1300000, "isp_sl": 250, "isp_vac": 270,
             "dry": 3000, "prop": 55000, "burn": 60},
            {"thrust_sl": 500000, "thrust_vac": 550000, "isp_sl": 270, "isp_vac": 290,
             "dry": 1800, "prop": 10000, "burn": 60},
            {"thrust_sl": 200000, "thrust_vac": 220000, "isp_sl": 280, "isp_vac": 300,
             "dry": 800, "prop": 4000, "burn": 60},
            {"thrust_sl": 80000, "thrust_vac": 90000, "isp_sl": 290, "isp_vac": 310,
             "dry": 400, "prop": 1500, "burn": 60},
        ],
        "fairing": 400, "payload": 1000, "diameter": 2.2, "cd": 0.35,
        "fairing_t": 110, "pitch_k": 0.75,
    },
    "Soyuz 2": {
        "stages": [
            {"thrust_sl": 792000, "thrust_vac": 990000, "isp_sl": 258, "isp_vac": 300,
             "dry": 6500, "prop": 90000, "burn": 290},
            {"thrust_sl": 294000, "thrust_vac": 294000, "isp_sl": 359, "isp_vac": 359,
             "dry": 4000, "prop": 25000, "burn": 270},
        ],
        "boosters": {"count": 4, "thrust_sl": 1019000, "thrust_vac": 1060000,
                     "isp_sl": 263, "isp_vac": 320, "dry": 3800, "prop": 39600, "burn": 118},
        "fairing": 1300, "payload": 8200, "diameter": 2.95, "cd": 0.32,
        "fairing_t": 160, "pitch_k": 0.55,
    },
    "H3": {
        "stages": [
            {"thrust_sl": 1400000, "thrust_vac": 1471000, "isp_sl": 400, "isp_vac": 425,
             "dry": 25000, "prop": 240000, "burn": 300},
            {"thrust_sl": 137000, "thrust_vac": 137000, "isp_sl": 448, "isp_vac": 448,
             "dry": 3000, "prop": 24000, "burn": 500},
        ],
        "boosters": {"count": 2, "thrust_sl": 2300000, "thrust_vac": 2300000,
                     "isp_sl": 283, "isp_vac": 283, "dry": 12000, "prop": 66000, "burn": 105},
        "fairing": 1200, "payload": 6500, "diameter": 5.27, "cd": 0.35,
        "fairing_t": 200, "pitch_k": 0.50,
    },
    "PSLV": {
        "stages": [
            {"thrust_sl": 4800000, "thrust_vac": 4800000, "isp_sl": 269, "isp_vac": 269,
             "dry": 6000, "prop": 138000, "burn": 110},
            {"thrust_sl": 800000, "thrust_vac": 800000, "isp_sl": 293, "isp_vac": 293,
             "dry": 5000, "prop": 41000, "burn": 150},
            {"thrust_sl": 240000, "thrust_vac": 240000, "isp_sl": 295, "isp_vac": 295,
             "dry": 1200, "prop": 7000, "burn": 110},
            {"thrust_sl": 14500, "thrust_vac": 14500, "isp_sl": 308, "isp_vac": 308,
             "dry": 600, "prop": 2500, "burn": 500},
        ],
        "boosters": {"count": 4, "thrust_sl": 500000, "thrust_vac": 500000,
                     "isp_sl": 262, "isp_vac": 262, "dry": 2000, "prop": 12000, "burn": 70},
        "fairing": 600, "payload": 1750, "diameter": 2.8, "cd": 0.33,
        "fairing_t": 150, "pitch_k": 0.60,
    },
    "Vega": {
        "stages": [
            {"thrust_sl": 4500000, "thrust_vac": 4500000, "isp_sl": 279, "isp_vac": 279,
             "dry": 11000, "prop": 143000, "burn": 135},
            {"thrust_sl": 1300000, "thrust_vac": 1300000, "isp_sl": 293, "isp_vac": 293,
             "dry": 3000, "prop": 36000, "burn": 93},
            {"thrust_sl": 300000, "thrust_vac": 300000, "isp_sl": 296, "isp_vac": 296,
             "dry": 1200, "prop": 10000, "burn": 120},
            {"thrust_sl": 2450, "thrust_vac": 2450, "isp_sl": 315, "isp_vac": 315,
             "dry": 600, "prop": 740, "burn": 900},
        ],
        "fairing": 500, "payload": 2300, "diameter": 3.4, "cd": 0.33,
        "fairing_t": 150, "pitch_k": 0.60,
    },
    "Vulcan": {
        "stages": [
            {"thrust_sl": 4900000, "thrust_vac": 5400000, "isp_sl": 310, "isp_vac": 340,
             "dry": 25000, "prop": 480000, "burn": 280},
            {"thrust_sl": 212000, "thrust_vac": 212000, "isp_sl": 451, "isp_vac": 451,
             "dry": 5000, "prop": 54000, "burn": 900},
        ],
        "boosters": {"count": 4, "thrust_sl": 1900000, "thrust_vac": 1900000,
                     "isp_sl": 280, "isp_vac": 280, "dry": 5000, "prop": 44000, "burn": 90},
        "fairing": 2000, "payload": 27000, "diameter": 5.4, "cd": 0.35,
        "fairing_t": 220, "pitch_k": 0.50,
    },
    "New Glenn": {
        "stages": [
            {"thrust_sl": 17400000, "thrust_vac": 19000000, "isp_sl": 310, "isp_vac": 340,
             "dry": 50000, "prop": 1100000, "burn": 190},
            {"thrust_sl": 1060000, "thrust_vac": 1060000, "isp_sl": 445, "isp_vac": 445,
             "dry": 10000, "prop": 200000, "burn": 500},
        ],
        "fairing": 2500, "payload": 45000, "diameter": 7.0, "cd": 0.35,
        "fairing_t": 220, "pitch_k": 0.50,
    },
}


GENERIC_SPECS = {
    "small": {
        "stages": [
            {"thrust_sl": 900000, "thrust_vac": 980000, "isp_sl": 250, "isp_vac": 270,
             "dry": 2000, "prop": 45000, "burn": 70},
            {"thrust_sl": 120000, "thrust_vac": 120000, "isp_sl": 320, "isp_vac": 320,
             "dry": 1500, "prop": 12000, "burn": 120},
        ],
        "fairing": 200, "payload": 500, "diameter": 1.8, "cd": 0.35,
        "fairing_t": 80, "pitch_k": 0.75,
    },
    "medium": {
        "stages": [
            {"thrust_sl": 3000000, "thrust_vac": 3300000, "isp_sl": 300, "isp_vac": 335,
             "dry": 12000, "prop": 200000, "burn": 170},
            {"thrust_sl": 200000, "thrust_vac": 200000, "isp_sl": 342, "isp_vac": 342,
             "dry": 5000, "prop": 40000, "burn": 350},
        ],
        "fairing": 800, "payload": 3000, "diameter": 3.35, "cd": 0.32,
        "fairing_t": 200, "pitch_k": 0.55,
    },
    "heavy": {
        "stages": [
            {"thrust_sl": 7000000, "thrust_vac": 7600000, "isp_sl": 300, "isp_vac": 335,
             "dry": 25000, "prop": 450000, "burn": 170},
            {"thrust_sl": 400000, "thrust_vac": 400000, "isp_sl": 342, "isp_vac": 342,
             "dry": 8000, "prop": 80000, "burn": 400},
        ],
        "fairing": 1500, "payload": 8000, "diameter": 4.2, "cd": 0.32,
        "fairing_t": 200, "pitch_k": 0.55,
    },
}


def _normalize_specs():
    """末级按“等效推力”折算燃烧时间。

    真实上面级推重比常在 0.6~0.8，本模型是二维两体积分，推重比过低会让末级
    在达到环绕速度前掉回大气层。这里保持推进剂与比冲（总冲不变），把末级燃烧
    时间折算到推重比约 1.05，保证入轨过程稳定，末端仍按环绕速度关机。
    """
    for spec in list(ROCKET_SPECS.values()) + list(GENERIC_SPECS.values()):
        st = spec["stages"][-1]
        m = st["dry"] + st["prop"] + spec["payload"]
        mdot = (1.05 * m * G_GEO) / (st["isp_vac"] * G_GEO)
        st["burn"] = max(30.0, round(st["prop"] / mdot))


_normalize_specs()


# ---------------------------------------------------------------- 真实型号库
# 公开资料整理（高度/直径/质量/运力/发动机/推进剂为近似值，用于展示与三维建模）
VEHICLES = {
    "falcon9": {
        "name": "Falcon 9 Block 5", "zh": "猎鹰9号 Block 5", "country": "美国",
        "height": 70.0, "diameter": 3.7, "mass": 549, "leo": 22.8, "gto": 8.3,
        "reuse": "一级回收复用", "note": "9 台梅林 1D，煤油/液氧",
        "stages": [
            {"name": "一级", "h": 41.0, "d": 3.7, "prop": "煤油/液氧", "engine": "9 × 梅林 1D",
             "thrust": 7607, "burn": 162, "color": "#e8eef8"},
            {"name": "二级", "h": 12.6, "d": 3.7, "prop": "煤油/液氧", "engine": "1 × 梅林 1D 真空",
             "thrust": 981, "burn": 397, "color": "#c6d2e6"},
        ],
        "boosters": None, "fairing": {"h": 13.1, "d": 5.2},
    },
    "falconheavy": {
        "name": "Falcon Heavy", "zh": "猎鹰重型", "country": "美国",
        "height": 70.0, "diameter": 3.7, "mass": 1420, "leo": 63.8, "gto": 26.7,
        "reuse": "两侧助推器回收", "note": "3 枚猎鹰一级并联",
        "stages": [
            {"name": "芯级", "h": 41.0, "d": 3.7, "prop": "煤油/液氧", "engine": "9 × 梅林 1D",
             "thrust": 7607, "burn": 162, "color": "#e8eef8"},
            {"name": "二级", "h": 12.6, "d": 3.7, "prop": "煤油/液氧", "engine": "1 × 梅林 1D 真空",
             "thrust": 981, "burn": 397, "color": "#c6d2e6"},
        ],
        "boosters": {"count": 2, "h": 41.0, "d": 3.7, "color": "#f0f4fb"},
        "fairing": {"h": 13.1, "d": 5.2},
    },
    "starship": {
        "name": "Starship", "zh": "星舰", "country": "美国",
        "height": 121.0, "diameter": 9.0, "mass": 5000, "leo": 100, "gto": 0,
        "reuse": "完全可复用", "note": "超重助推 + 星舰飞船，甲烷/液氧",
        "stages": [
            {"name": "超重助推", "h": 71.0, "d": 9.0, "prop": "甲烷/液氧", "engine": "33 × 猛禽",
             "thrust": 74500, "burn": 162, "color": "#c9d2de"},
            {"name": "星舰飞船", "h": 50.0, "d": 9.0, "prop": "甲烷/液氧", "engine": "6 × 猛禽",
             "thrust": 12000, "burn": 350, "color": "#e6ecf6"},
        ],
        "boosters": None, "fairing": None,
    },
    "electron": {
        "name": "Electron", "zh": "电子号", "country": "新西兰/美国",
        "height": 18.0, "diameter": 1.2, "mass": 13, "leo": 0.3, "gto": 0,
        "reuse": "一级海上回收试验", "note": "卢瑟福发动机，煤油/液氧",
        "stages": [
            {"name": "一级", "h": 12.1, "d": 1.2, "prop": "煤油/液氧", "engine": "9 × 卢瑟福",
             "thrust": 224, "burn": 154, "color": "#e8eef8"},
            {"name": "二级", "h": 2.4, "d": 1.2, "prop": "煤油/液氧", "engine": "1 × 卢瑟福真空",
             "thrust": 25, "burn": 343, "color": "#c6d2e6"},
        ],
        "boosters": None, "fairing": {"h": 2.5, "d": 1.2},
    },
    "cz2": {
        "name": "Long March 2F/G", "zh": "长征二号F/G", "country": "中国",
        "height": 62.0, "diameter": 3.35, "mass": 464, "leo": 8.4, "gto": 3.5,
        "reuse": "一次性", "note": "四助推 + 两级，载人运载，配逃逸塔",
        "stages": [
            {"name": "一级", "h": 23.7, "d": 3.35, "prop": "四氧化二氮/偏二甲肼", "engine": "4 × YF-20B",
             "thrust": 2960, "burn": 160, "color": "#dfe7f4"},
            {"name": "二级", "h": 15.5, "d": 3.35, "prop": "四氧化二氮/偏二甲肼", "engine": "1 × YF-24B",
             "thrust": 742, "burn": 300, "color": "#c2cee2"},
        ],
        "boosters": {"count": 4, "h": 15.3, "d": 2.25, "color": "#eef3fb"},
        "fairing": {"h": 12.0, "d": 4.2},
    },
    "cz2d": {
        "name": "Long March 2D", "zh": "长征二号丁", "country": "中国",
        "height": 41.0, "diameter": 3.35, "mass": 232, "leo": 3.1, "gto": 1.0,
        "reuse": "一次性", "note": "两级，无助推器",
        "stages": [
            {"name": "一级", "h": 24.0, "d": 3.35, "prop": "四氧化二氮/偏二甲肼", "engine": "4 × YF-21C",
             "thrust": 2960, "burn": 165, "color": "#dfe7f4"},
            {"name": "二级", "h": 10.5, "d": 3.35, "prop": "四氧化二氮/偏二甲肼", "engine": "1 × YF-24C",
             "thrust": 742, "burn": 290, "color": "#c2cee2"},
        ],
        "boosters": None,
        "fairing": {"h": 6.5, "d": 3.35},
    },
    "cz2c": {
        "name": "Long March 2C", "zh": "长征二号丙", "country": "中国",
        "height": 42.0, "diameter": 3.35, "mass": 233, "leo": 3.85, "gto": 1.25,
        "reuse": "一次性", "note": "两级，无助推器",
        "stages": [
            {"name": "一级", "h": 25.7, "d": 3.35, "prop": "四氧化二氮/偏二甲肼", "engine": "4 × YF-21C",
             "thrust": 2960, "burn": 165, "color": "#dfe7f4"},
            {"name": "二级", "h": 10.5, "d": 3.35, "prop": "四氧化二氮/偏二甲肼", "engine": "1 × YF-24C",
             "thrust": 742, "burn": 290, "color": "#c2cee2"},
        ],
        "boosters": None,
        "fairing": {"h": 6.5, "d": 3.35},
    },
    "cz4": {
        "name": "Long March 4B", "zh": "长征四号乙", "country": "中国",
        "height": 45.8, "diameter": 3.35, "mass": 250, "leo": 4.2, "gto": 1.5, "sso": 1.9,
        "reuse": "一次性", "note": "三级，常温推进剂，无助推",
        "stages": [
            {"name": "一级", "h": 27.0, "d": 3.35, "prop": "四氧化二氮/偏二甲肼", "engine": "4 × YF-21C",
             "thrust": 2960, "burn": 170, "color": "#dfe7f4"},
            {"name": "二级", "h": 12.0, "d": 3.35, "prop": "四氧化二氮/偏二甲肼", "engine": "1 × YF-24C",
             "thrust": 742, "burn": 320, "color": "#c2cee2"},
            {"name": "三级", "h": 4.9, "d": 2.9, "prop": "四氧化二氮/偏二甲肼", "engine": "2 × YF-40",
             "thrust": 100, "burn": 350, "color": "#d6deec"},
        ],
        "boosters": None,
        "fairing": {"h": 6.5, "d": 3.35},
    },
    "cz5": {
        "name": "Long March 5", "zh": "长征五号", "country": "中国",
        "height": 57.0, "diameter": 5.0, "mass": 869, "leo": 25, "gto": 14,
        "reuse": "一次性", "note": "氢氧芯级 + 煤油助推",
        "stages": [
            {"name": "芯一级", "h": 31.0, "d": 5.0, "prop": "液氢/液氧", "engine": "2 × YF-77",
             "thrust": 1020, "burn": 510, "color": "#e8eef8"},
            {"name": "芯二级", "h": 12.0, "d": 5.0, "prop": "液氢/液氧", "engine": "2 × YF-75D",
             "thrust": 176, "burn": 700, "color": "#c6d2e6"},
        ],
        "boosters": {"count": 4, "h": 27.6, "d": 3.35, "color": "#dfe7f4"},
        "fairing": {"h": 12.3, "d": 5.2},
    },
    "cz7a": {
        "name": "Long March 7A", "zh": "长征七号甲", "country": "中国",
        "height": 60.7, "diameter": 3.35, "mass": 573, "leo": 5.5, "gto": 7.0,
        "reuse": "一次性", "note": "煤油芯级 + 氢氧上面级",
        "stages": [
            {"name": "芯一级", "h": 27.0, "d": 3.35, "prop": "煤油/液氧", "engine": "2 × YF-100",
             "thrust": 2400, "burn": 170, "color": "#dfe7f4"},
            {"name": "芯二级", "h": 15.0, "d": 3.35, "prop": "液氢/液氧", "engine": "2 × YF-75",
             "thrust": 176, "burn": 400, "color": "#c6d2e6"},
        ],
        "boosters": {"count": 4, "h": 15.0, "d": 2.25, "color": "#eef3fb"},
        "fairing": {"h": 12.0, "d": 4.2},
    },
    "cz7": {
        "name": "Long March 7", "zh": "长征七号", "country": "中国",
        "height": 53.1, "diameter": 3.35, "mass": 597, "leo": 13.5, "gto": 0,
        "reuse": "一次性", "note": "全煤油两级 + 四助推，天舟货运飞船主力火箭",
        "stages": [
            {"name": "芯一级", "h": 25.0, "d": 3.35, "prop": "煤油/液氧", "engine": "2 × YF-100",
             "thrust": 2400, "burn": 170, "color": "#dfe7f4"},
            {"name": "芯二级", "h": 12.0, "d": 3.35, "prop": "煤油/液氧", "engine": "4 × YF-115",
             "thrust": 720, "burn": 360, "color": "#c6d2e6"},
        ],
        "boosters": {"count": 4, "h": 15.0, "d": 2.25, "color": "#eef3fb"},
        "fairing": {"h": 12.0, "d": 4.2},
    },
    "cz6a": {
        "name": "Long March 6A", "zh": "长征六号甲", "country": "中国",
        "height": 50.0, "diameter": 3.35, "mass": 530, "leo": 6.0, "gto": 0,
        "reuse": "一次性", "note": "煤油芯级 + 固体助推",
        "stages": [
            {"name": "芯一级", "h": 27.0, "d": 3.35, "prop": "煤油/液氧", "engine": "2 × YF-100",
             "thrust": 2400, "burn": 170, "color": "#dfe7f4"},
            {"name": "芯二级", "h": 12.0, "d": 3.35, "prop": "煤油/液氧", "engine": "1 × YF-115",
             "thrust": 180, "burn": 400, "color": "#c6d2e6"},
        ],
        "boosters": {"count": 4, "h": 15.0, "d": 2.25, "color": "#eef3fb"},
        "fairing": {"h": 8.0, "d": 3.35},
    },
    "cz6c": {
        "name": "Long March 6C", "zh": "长征六号丙", "country": "中国",
        "height": 43.0, "diameter": 3.35, "mass": 215, "leo": 2.4, "gto": 0,
        "reuse": "一次性", "note": "两级煤油/液氧，无助推",
        "stages": [
            {"name": "一级", "h": 25.0, "d": 3.35, "prop": "煤油/液氧", "engine": "2 × YF-100",
             "thrust": 2400, "burn": 170, "color": "#dfe7f4"},
            {"name": "二级", "h": 10.0, "d": 3.35, "prop": "煤油/液氧", "engine": "1 × YF-115",
             "thrust": 180, "burn": 400, "color": "#c6d2e6"},
        ],
        "boosters": None, "fairing": {"h": 8.0, "d": 3.35},
    },
    "cz8": {
        "name": "Long March 8A", "zh": "长征八号甲", "country": "中国",
        "height": 50.3, "diameter": 3.35, "mass": 371, "leo": 7.0, "gto": 0,
        "reuse": "一次性", "note": "煤油芯级 + 氢氧末级",
        "stages": [
            {"name": "芯一级", "h": 26.0, "d": 3.35, "prop": "煤油/液氧", "engine": "2 × YF-100",
             "thrust": 2400, "burn": 170, "color": "#dfe7f4"},
            {"name": "芯二级", "h": 12.0, "d": 3.35, "prop": "液氢/液氧", "engine": "2 × YF-75H",
             "thrust": 200, "burn": 500, "color": "#c6d2e6"},
        ],
        "boosters": {"count": 2, "h": 15.0, "d": 2.25, "color": "#eef3fb"},
        "fairing": {"h": 10.0, "d": 4.2},
    },
    "cz12": {
        "name": "Long March 12", "zh": "长征十二号", "country": "中国",
        "height": 62.0, "diameter": 3.8, "mass": 430, "leo": 10.0, "gto": 0,
        "reuse": "一次性", "note": "单芯级煤油/液氧，无助推",
        "stages": [
            {"name": "一级", "h": 30.0, "d": 3.8, "prop": "煤油/液氧", "engine": "4 × YF-100K",
             "thrust": 4800, "burn": 170, "color": "#dfe7f4"},
            {"name": "二级", "h": 12.0, "d": 3.8, "prop": "煤油/液氧", "engine": "2 × YF-115",
             "thrust": 360, "burn": 420, "color": "#c6d2e6"},
        ],
        "boosters": None, "fairing": {"h": 12.0, "d": 4.2},
    },
    "ariane6": {
        "name": "Ariane 62/64", "zh": "阿丽亚娜 6", "country": "欧洲",
        "height": 63.0, "diameter": 5.4, "mass": 540, "leo": 21.6, "gto": 11.5,
        "reuse": "一次性", "note": "氢氧芯级 + 固体助推",
        "stages": [
            {"name": "芯一级", "h": 30.0, "d": 5.4, "prop": "液氢/液氧", "engine": "1 × 火神 2.1",
             "thrust": 1350, "burn": 540, "color": "#e8eef8"},
            {"name": "上面级", "h": 12.0, "d": 5.4, "prop": "液氢/液氧", "engine": "1 × 芬奇",
             "thrust": 180, "burn": 700, "color": "#c6d2e6"},
        ],
        "boosters": {"count": 2, "h": 13.5, "d": 3.0, "color": "#dfe7f4"},
        "fairing": {"h": 14.0, "d": 5.4},
    },
    "h3": {
        "name": "H3", "zh": "H3", "country": "日本",
        "height": 57.0, "diameter": 5.2, "mass": 422, "leo": 6.5, "gto": 4.0,
        "reuse": "一次性", "note": "氢氧芯级 + 固体助推",
        "stages": [
            {"name": "芯一级", "h": 27.0, "d": 5.2, "prop": "液氢/液氧", "engine": "2 × LE-9",
             "thrust": 2940, "burn": 310, "color": "#e8eef8"},
            {"name": "芯二级", "h": 11.0, "d": 5.2, "prop": "液氢/液氧", "engine": "1 × LE-5B-3",
             "thrust": 137, "burn": 530, "color": "#c6d2e6"},
        ],
        "boosters": {"count": 2, "h": 14.0, "d": 2.5, "color": "#dfe7f4"},
        "fairing": {"h": 12.0, "d": 5.2},
    },
    "soyuz": {
        "name": "Soyuz 2.1b", "zh": "联盟号 2.1b", "country": "俄罗斯",
        "height": 46.3, "diameter": 2.95, "mass": 313, "leo": 8.2, "gto": 2.4,
        "reuse": "一次性", "note": "四助推 + 两级，煤油/液氧",
        "stages": [
            {"name": "芯级", "h": 27.1, "d": 2.95, "prop": "煤油/液氧", "engine": "1 × RD-108A",
             "thrust": 792, "burn": 286, "color": "#dfe7f4"},
            {"name": "三级", "h": 6.7, "d": 2.66, "prop": "煤油/液氧", "engine": "1 × RD-0124",
             "thrust": 294, "burn": 300, "color": "#c6d2e6"},
        ],
        "boosters": {"count": 4, "h": 19.6, "d": 2.68, "color": "#eef3fb"},
        "fairing": {"h": 7.7, "d": 2.95},
    },
    "vega": {
        "name": "Vega-C", "zh": "织女星-C", "country": "欧洲",
        "height": 34.8, "diameter": 3.0, "mass": 137, "leo": 2.3, "gto": 0,
        "reuse": "一次性", "note": "固体三级 + 液体上面级",
        "stages": [
            {"name": "一级", "h": 20.0, "d": 3.0, "prop": "固体", "engine": "P120C",
             "thrust": 4500, "burn": 135, "color": "#dfe7f4"},
            {"name": "上面级", "h": 8.0, "d": 2.0, "prop": "固体 + 肼类", "engine": "Zefiro-9 / AVUM+",
             "thrust": 300, "burn": 300, "color": "#c6d2e6"},
        ],
        "boosters": None, "fairing": {"h": 8.0, "d": 3.0},
    },
    "gslv2": {
        "name": "GSLV Mk II", "zh": "GSLV Mk. II", "country": "印度",
        "height": 49.0, "diameter": 2.8, "mass": 414, "leo": 5.0, "gto": 2.5,
        "reuse": "一次性", "note": "固体助推 + 液体芯级 + 氢氧上面级",
        "stages": [
            {"name": "芯一级", "h": 28.0, "d": 2.8, "prop": "四氧化二氮/偏二甲肼", "engine": "1 × Vikas",
             "thrust": 800, "burn": 160, "color": "#dfe7f4"},
            {"name": "上面级", "h": 10.0, "d": 2.8, "prop": "液氢/液氧", "engine": "1 × CE-7.5",
             "thrust": 73, "burn": 500, "color": "#c6d2e6"},
        ],
        "boosters": {"count": 4, "h": 12.0, "d": 2.1, "color": "#eef3fb"},
        "fairing": {"h": 8.0, "d": 2.8},
    },
    "zhuque2": {
        "name": "Zhuque-2E", "zh": "朱雀二号改进型", "country": "中国",
        "height": 47.5, "diameter": 3.35, "mass": 219, "leo": 6.0, "gto": 0,
        "reuse": "一次性", "note": "甲烷/液氧两级",
        "stages": [
            {"name": "一级", "h": 28.0, "d": 3.35, "prop": "甲烷/液氧", "engine": "4 × 天鹊 TQ-12",
             "thrust": 2680, "burn": 180, "color": "#dfe7f4"},
            {"name": "二级", "h": 12.0, "d": 3.35, "prop": "甲烷/液氧", "engine": "1 × 天鹊 TQ-15A",
             "thrust": 800, "burn": 300, "color": "#c6d2e6"},
        ],
        "boosters": None, "fairing": {"h": 8.0, "d": 3.35},
    },
    "zhuque3": {
        "name": "Zhuque-3", "zh": "朱雀三号", "country": "中国",
        "height": 66.0, "diameter": 4.5, "mass": 660, "leo": 21.3, "gto": 0,
        "reuse": "一级回收复用", "note": "不锈钢箭体，甲烷/液氧",
        "stages": [
            {"name": "一级", "h": 40.0, "d": 4.5, "prop": "甲烷/液氧", "engine": "9 × 天鹊 TQ-12A",
             "thrust": 7200, "burn": 170, "color": "#cfd8e6"},
            {"name": "二级", "h": 15.0, "d": 4.5, "prop": "甲烷/液氧", "engine": "1 × 天鹊 TQ-15A",
             "thrust": 800, "burn": 350, "color": "#c6d2e6"},
        ],
        "boosters": None, "fairing": {"h": 12.0, "d": 4.5},
    },
    "ceres1": {
        "name": "Ceres-1", "zh": "谷神星一号", "country": "中国",
        "height": 19.5, "diameter": 1.4, "mass": 33, "leo": 0.4, "gto": 0,
        "reuse": "一次性", "note": "四级固体运载",
        "stages": [
            {"name": "一级", "h": 12.0, "d": 1.4, "prop": "固体", "engine": "固体一级",
             "thrust": 600, "burn": 70, "color": "#dfe7f4"},
            {"name": "上面级", "h": 4.0, "d": 1.4, "prop": "固体", "engine": "固体上面级",
             "thrust": 100, "burn": 120, "color": "#c6d2e6"},
        ],
        "boosters": None, "fairing": {"h": 3.0, "d": 1.4},
    },
    "kz11": {
        "name": "Kuaizhou 11", "zh": "快舟十一号", "country": "中国",
        "height": 25.0, "diameter": 2.2, "mass": 78, "leo": 1.5, "gto": 0,
        "reuse": "一次性", "note": "固体运载，快速响应",
        "stages": [
            {"name": "一级", "h": 15.0, "d": 2.2, "prop": "固体", "engine": "固体一级",
             "thrust": 1800, "burn": 80, "color": "#dfe7f4"},
            {"name": "上面级", "h": 6.0, "d": 2.2, "prop": "固体", "engine": "固体上面级",
             "thrust": 300, "burn": 120, "color": "#c6d2e6"},
        ],
        "boosters": None, "fairing": {"h": 4.0, "d": 2.2},
    },
    "lijian1": {
        "name": "Lijian-1", "zh": "力箭一号", "country": "中国",
        "height": 30.0, "diameter": 2.65, "mass": 135, "leo": 1.5, "gto": 0,
        "reuse": "一次性", "note": "四级固体运载",
        "stages": [
            {"name": "一级", "h": 18.0, "d": 2.65, "prop": "固体", "engine": "固体一级",
             "thrust": 2000, "burn": 80, "color": "#dfe7f4"},
            {"name": "上面级", "h": 8.0, "d": 2.0, "prop": "固体", "engine": "固体上面级",
             "thrust": 250, "burn": 150, "color": "#c6d2e6"},
        ],
        "boosters": None, "fairing": {"h": 5.0, "d": 2.65},
    },
    "sd3": {
        "name": "Smart Dragon 3", "zh": "捷龙三号", "country": "中国",
        "height": 31.0, "diameter": 2.64, "mass": 140, "leo": 1.5, "gto": 0,
        "reuse": "一次性", "note": "固体运载，海上发射",
        "stages": [
            {"name": "一级", "h": 19.0, "d": 2.64, "prop": "固体", "engine": "固体一级",
             "thrust": 2000, "burn": 80, "color": "#dfe7f4"},
            {"name": "上面级", "h": 8.0, "d": 2.0, "prop": "固体", "engine": "固体上面级",
             "thrust": 260, "burn": 150, "color": "#c6d2e6"},
        ],
        "boosters": None, "fairing": {"h": 5.0, "d": 2.64},
    },
    "vulcan": {
        "name": "Vulcan VC6L", "zh": "火神 VC6L", "country": "美国",
        "height": 61.6, "diameter": 5.4, "mass": 546, "leo": 27.2, "gto": 0,
        "reuse": "一次性（发动机可回收）", "note": "甲烷/液氧芯级 + 固体助推",
        "stages": [
            {"name": "芯一级", "h": 33.0, "d": 5.4, "prop": "甲烷/液氧", "engine": "2 × BE-4",
             "thrust": 4800, "burn": 300, "color": "#dfe7f4"},
            {"name": "半人马五", "h": 12.0, "d": 5.4, "prop": "液氢/液氧", "engine": "2 × RL10C",
             "thrust": 220, "burn": 600, "color": "#c6d2e6"},
        ],
        "boosters": {"count": 6, "h": 13.0, "d": 1.6, "color": "#eef3fb"},
        "fairing": {"h": 16.0, "d": 5.4},
    },
    "nuri": {
        "name": "Nuri (KSLV-2)", "zh": "世界号", "country": "韩国",
        "height": 47.2, "diameter": 3.5, "mass": 200, "leo": 1.5, "gto": 0,
        "reuse": "一次性", "note": "三级煤油/液氧",
        "stages": [
            {"name": "一级", "h": 25.0, "d": 3.5, "prop": "煤油/液氧", "engine": "4 × KRE-075",
             "thrust": 2600, "burn": 127, "color": "#dfe7f4"},
            {"name": "上面级", "h": 10.0, "d": 2.6, "prop": "煤油/液氧", "engine": "1 × KRE-007",
             "thrust": 70, "burn": 500, "color": "#c6d2e6"},
        ],
        "boosters": None, "fairing": {"h": 8.0, "d": 3.5},
    },
    "gravity1": {
        "name": "Gravity-1", "zh": "引力一号", "country": "中国",
        "height": 30.0, "diameter": 4.2, "mass": 405, "leo": 6.5, "gto": 0,
        "reuse": "一次性", "note": "捆绑式固体运载",
        "stages": [
            {"name": "芯级", "h": 20.0, "d": 3.8, "prop": "固体", "engine": "芯级固体",
             "thrust": 2600, "burn": 120, "color": "#dfe7f4"},
            {"name": "上面级", "h": 8.0, "d": 2.6, "prop": "固体", "engine": "固体上面级",
             "thrust": 300, "burn": 150, "color": "#c6d2e6"},
        ],
        "boosters": {"count": 4, "h": 20.0, "d": 2.2, "color": "#eef3fb"},
        "fairing": {"h": 5.0, "d": 4.2},
    },
    "pslv": {
        "name": "PSLV-XL", "zh": "PSLV-XL", "country": "印度",
        "height": 44.4, "diameter": 2.8, "mass": 320, "leo": 3.8, "gto": 1.4,
        "reuse": "一次性", "note": "四级固液混合 + 六枚固体助推",
        "stages": [
            {"name": "一级", "h": 20.0, "d": 2.8, "prop": "固体 HTPB", "engine": "S139",
             "thrust": 4800, "burn": 110, "color": "#dfe7f4"},
            {"name": "二级", "h": 12.8, "d": 2.8, "prop": "四氧化二氮/偏二甲肼", "engine": "Vikas",
             "thrust": 800, "burn": 150, "color": "#c6d2e6"},
            {"name": "三级", "h": 3.6, "d": 2.0, "prop": "固体", "engine": "S7",
             "thrust": 240, "burn": 110, "color": "#dfe7f4"},
            {"name": "四级", "h": 3.0, "d": 1.3, "prop": "单组元", "engine": "L2-5",
             "thrust": 20, "burn": 500, "color": "#c6d2e6"},
        ],
        "boosters": {"count": 6, "h": 12.0, "d": 1.0, "color": "#eef3fb"},
        "fairing": {"h": 8.3, "d": 3.2},
    },
    "sls": {
        "name": "Space Launch System Block 1", "zh": "太空发射系统 Block 1", "country": "美国",
        "height": 98.0, "diameter": 8.4, "mass": 2600, "leo": 95, "gto": 0,
        "reuse": "一次性", "note": "芯级 + 两枚五段固体助推",
        "stages": [
            {"name": "芯级", "h": 64.6, "d": 8.4, "prop": "液氢/液氧", "engine": "4 × RS-25",
             "thrust": 7440, "burn": 480, "color": "#e8eef8"},
            {"name": "ICPS 上面级", "h": 13.7, "d": 5.0, "prop": "液氢/液氧", "engine": "RL10B-2",
             "thrust": 110, "burn": 1120, "color": "#c6d2e6"},
        ],
        "boosters": {"count": 2, "h": 54.0, "d": 3.7, "color": "#eef3fb"},
        "fairing": {"h": 13.7, "d": 8.4},
    },
    "newglenn": {
        "name": "New Glenn", "zh": "新格伦", "country": "美国",
        "height": 98.0, "diameter": 7.0, "mass": 1500, "leo": 45, "gto": 13,
        "reuse": "一级回收复用", "note": "甲烷芯级 + 氢氧二级，无助推器",
        "stages": [
            {"name": "一级", "h": 57.5, "d": 7.0, "prop": "甲烷/液氧", "engine": "7 × BE-4",
             "thrust": 17400, "burn": 190, "color": "#dfe7f4"},
            {"name": "二级", "h": 22.0, "d": 7.0, "prop": "液氢/液氧", "engine": "2 × BE-3U",
             "thrust": 1060, "burn": 600, "color": "#c6d2e6"},
        ],
        "boosters": None,
        "fairing": {"h": 21.3, "d": 7.0},
    },
    "small": {
        "name": "Small launcher", "zh": "小型运载（近似）", "country": "—",
        "height": 26.0, "diameter": 1.8, "mass": 60, "leo": 0.5, "gto": 0,
        "reuse": "一次性", "note": "按同级小型运载近似建模",
        "stages": [
            {"name": "一级", "h": 16.0, "d": 1.8, "prop": "固体/煤油", "engine": "一级",
             "thrust": 800, "burn": 90, "color": "#dfe7f4"},
            {"name": "上面级", "h": 5.0, "d": 1.5, "prop": "固体", "engine": "上面级",
             "thrust": 120, "burn": 120, "color": "#c6d2e6"},
        ],
        "boosters": None, "fairing": {"h": 4.0, "d": 1.8},
    },
    "medium": {
        "name": "Medium launcher", "zh": "中型运载（近似）", "country": "—",
        "height": 50.0, "diameter": 3.35, "mass": 350, "leo": 8.0, "gto": 3.0,
        "reuse": "一次性", "note": "按同级中型运载近似建模",
        "stages": [
            {"name": "一级", "h": 28.0, "d": 3.35, "prop": "煤油/液氧", "engine": "一级",
             "thrust": 2400, "burn": 170, "color": "#dfe7f4"},
            {"name": "二级", "h": 12.0, "d": 3.35, "prop": "煤油/液氧", "engine": "二级",
             "thrust": 300, "burn": 400, "color": "#c6d2e6"},
        ],
        "boosters": None,
        "fairing": {"h": 9.0, "d": 3.35},
    },
    "heavy": {
        "name": "Heavy launcher", "zh": "重型运载（近似）", "country": "—",
        "height": 60.0, "diameter": 5.0, "mass": 800, "leo": 20.0, "gto": 10.0,
        "reuse": "一次性", "note": "按同级重型运载近似建模",
        "stages": [
            {"name": "芯一级", "h": 32.0, "d": 5.0, "prop": "液氢/液氧", "engine": "芯级",
             "thrust": 3000, "burn": 400, "color": "#dfe7f4"},
            {"name": "上面级", "h": 12.0, "d": 5.0, "prop": "液氢/液氧", "engine": "上面级",
             "thrust": 300, "burn": 600, "color": "#c6d2e6"},
        ],
        "boosters": None,
        "fairing": {"h": 12.0, "d": 5.0},
    },
}

VEHICLE_ALIASES = [
    ("starship", "starship"), ("星舰", "starship"),
    ("falcon heavy", "falconheavy"), ("重型猎鹰", "falconheavy"),
    ("falcon 9", "falcon9"), ("猎鹰9", "falcon9"),
    ("electron", "electron"), ("电子号", "electron"),
    ("long march 5b", "cz5"), ("长征五号b", "cz5"),
    ("long march 5", "cz5"), ("长征五号", "cz5"),
    ("long march 6a", "cz6a"), ("长征六号甲", "cz6a"),
    ("long march 6c", "cz6c"), ("长征六号丙", "cz6c"),
    ("long march 7a", "cz7a"), ("长征七号甲", "cz7a"),
    ("long march 7", "cz7"), ("长征七号", "cz7"),
    ("long march 8", "cz8"), ("长征八号", "cz8"),
    ("long march 12", "cz12"), ("长征十二号", "cz12"),
    ("long march 4", "cz4"), ("长征四号", "cz4"),
    ("long march 2f", "cz2"), ("长征二号f", "cz2"),
    ("long march 2d", "cz2d"), ("长征二号丁", "cz2d"),
    ("long march 2c", "cz2c"), ("长征二号丙", "cz2c"),
    ("long march 2", "cz2d"), ("长征二号", "cz2d"),
    ("ariane", "ariane6"), ("阿丽亚娜", "ariane6"),
    ("h3", "h3"),
    ("soyuz", "soyuz"), ("联盟号", "soyuz"),
    ("vega", "vega"), ("织女星", "vega"),
    ("gslv", "gslv2"),
    ("zhuque-3", "zhuque3"), ("朱雀三号", "zhuque3"),
    ("zhuque", "zhuque2"), ("朱雀二号", "zhuque2"),
    ("ceres", "ceres1"), ("谷神星", "ceres1"),
    ("kuaizhou 11", "kz11"), ("快舟十一", "kz11"),
    ("lijian", "lijian1"), ("力箭", "lijian1"),
    ("smart dragon", "sd3"), ("捷龙", "sd3"),
    ("vulcan", "vulcan"),
    ("new glenn", "newglenn"), ("新格伦", "newglenn"),
    ("pslv", "pslv"),
    ("space launch system", "sls"),
    ("nuri", "nuri"), ("kslv", "nuri"),
    ("gravity", "gravity1"),
]

PAYLOADS = {
    "dragon": {"zh": "龙飞船 2", "h": 8.1, "d": 3.7, "mass": 12, "shape": "capsule",
               "note": "可载人/货运，加压舱 + 服务舱"},
    "cygnus": {"zh": "天鹅座货运飞船", "h": 6.4, "d": 3.07, "mass": 7.5, "shape": "cylinder",
               "note": "国际空间站货运飞船"},
    "tianzhou": {"zh": "天舟货运飞船", "h": 10.6, "d": 3.35, "mass": 13.5, "shape": "cylinder",
                 "note": "中国空间站货运飞船"},
    "shenzhou": {"zh": "神舟飞船", "h": 9.0, "d": 2.8, "mass": 8, "shape": "capsule",
                 "note": "返回舱 + 轨道舱 + 推进舱"},
    "soyuz": {"zh": "联盟号 / 进步号", "h": 7.5, "d": 2.7, "mass": 7, "shape": "capsule",
              "note": "载人/货运飞船"},
    "starliner": {"zh": "星际客机", "h": 5.0, "d": 4.6, "mass": 13, "shape": "capsule",
                  "note": "波音 CST-100 载人飞船"},
    "starship": {"zh": "星舰飞船", "h": 50.0, "d": 9.0, "mass": 120, "shape": "cylinder",
                 "note": "可复用超大载荷飞船"},
    "sat": {"zh": "卫星载荷", "h": 4.0, "d": 2.5, "mass": 3, "shape": "box",
            "note": "按整流罩内卫星近似建模"},
}


def vehicle_key_for(name):
    n = (name or "").lower()
    for key, vid in VEHICLE_ALIASES:
        if key in n:
            return vid
    if any(k in n for k in ("electron", "电子号", "spectrum", "光谱", "kairos", "凯罗斯",
                            "zephyr", "astra", "sr75", "ceres", "谷神星",
                            "kinetica 1", "力箭一号")):
        return "small"
    if any(k in n for k in ("heavy", "重型", "starship", "星舰", "ariane 6", "阿丽亚娜",
                            "vulcan", "atlas", "长征五号")):
        return "heavy"
    return "medium"


def payload_key_for(name):
    n = (name or "").lower()
    if "starship" in n or "星舰" in n:
        return "starship"
    if "dragon" in n or "龙飞船" in n:
        return "dragon"
    if "cygnus" in n or "天鹅座" in n:
        return "cygnus"
    if "shenzhou" in n or "神舟" in n:
        return "shenzhou"
    if "tianzhou" in n or "天舟" in n:
        return "tianzhou"
    if "starliner" in n or "星际客机" in n:
        return "starliner"
    if "soyuz" in n or "联盟号" in n or "progress" in n or "进步" in n:
        return "soyuz"
    return "sat"


def _spec_for(name):
    for key, spec in ROCKET_SPECS.items():
        if key.lower() in (name or "").lower():
            return spec
    n = (name or "").lower()
    if "falcon heavy" in n or "重型猎鹰" in n:
        return GENERIC_SPECS["heavy"]
    if any(k in n for k in ("electron", "电子号", "smart dragon", "捷龙", "kuaizhou",
                            "快舟", "kinetica", "力箭")):
        return GENERIC_SPECS["small"]
    return GENERIC_SPECS["medium"]


def _compass(bearing):
    dirs = ["北", "东北", "东", "东南", "南", "西南", "西", "西北"]
    return dirs[int((bearing % 360 + 22.5) // 45) % 8]


def _polar_azimuth(lat, site):
    """太阳同步/极轨任务的典型射向：由太阳同步倾角 97.5° 与发射场纬度推算，
    再按各靶场惯例选择向南或向北（库鲁、安岛、埃斯兰奇向北，其余向南）。"""
    c = math.cos(math.radians(97.5)) / max(1e-6, math.cos(math.radians(lat)))
    a = math.degrees(math.asin(max(-1.0, min(1.0, c))))
    north = any(k in site for k in ("Kourou", "库鲁", "Guiana", "Andøya", "Andoya",
                                    "安岛", "Esrange", "埃斯兰奇", "Plesetsk", "普列谢茨克"))
    return (360.0 + a) if north else (180.0 - a)


def _guess_dir(row):
    """历史任务或暂无 NOTAM 的任务：按发射场与目标轨道类型推定射向。"""
    site = str(row.get("发射场") or "") + str(row.get("发射场中文") or "")
    name = str(row.get("任务") or "") + str(row.get("任务中文") or "")
    orbit = str(row.get("_orbit") or "").upper()
    lat = row.get("_lat")
    if lat is not None and (orbit in ("SSO", "PO") or "POLAR" in orbit or "SUN" in orbit):
        b = _polar_azimuth(float(lat), site)
        return {"bearing": round(b, 1), "compass": _compass(b),
                "confidence": "推定", "polygons": []}
    if "范登堡" in site or "Vandenberg" in site:
        b = 190.0
    elif "卡纳维拉尔" in site or "Cape Canaveral" in site or "肯尼迪" in site or "Kennedy" in site:
        b = 45.0 if any(k in name for k in ("ISS", "Cygnus", "Dragon", "天鹅座", "龙飞船")) else 90.0
    elif "库鲁" in site or "Kourou" in site:
        b = 90.0
    elif "马希亚" in site or "Mahia" in site:
        b = 180.0
    elif "太原" in site:
        b = 190.0
    elif "酒泉" in site:
        b = 190.0
    elif "文昌" in site:
        b = 140.0 if any(k in name for k in ("星网", "卫星互联网", "Starlink", "星链")) else 100.0
    elif "西昌" in site:
        b = 97.0
    elif "海阳" in site:
        b = 195.0
    elif "斯里哈里科塔" in site or "Sriharikota" in site:
        b = 140.0
    else:
        b = 90.0
    return {"bearing": b, "compass": _compass(b), "confidence": "推定", "polygons": []}


_HIST_TFR_CACHE = None
_NOTAM_HIST = None
_NOTAM_HIST_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "notam_history.json")


def _load_notam_history():
    """自动归档：任务在发射前匹配到的 NOTAM 射向，转为历史后继续可用。"""
    global _NOTAM_HIST
    if _NOTAM_HIST is None:
        try:
            with open(_NOTAM_HIST_PATH, encoding="utf-8") as fh:
                _NOTAM_HIST = json.load(fh)
        except Exception:
            _NOTAM_HIST = {}
        if not isinstance(_NOTAM_HIST, dict):
            _NOTAM_HIST = {}
    return _NOTAM_HIST


def _remember_notam(row, direction):
    """记录一次 NOTAM 匹配结果（按发射日期归档，同一任务只保留最新）。"""
    hist = _load_notam_history()
    day = row["net"].strftime("%Y-%m-%d")
    rec = {
        "site": row.get("site") or "",
        "mission": row.get("name") or "",
        "t0": row["net"].strftime("%Y-%m-%dT%H:%M:%SZ"),
        "bearing": round(float(direction["bearing"]), 1),
        "compass": direction.get("compass") or _compass(float(direction["bearing"])),
        "source": direction.get("source") or "",
        "confidence": direction.get("confidence") or "",
        "notams": list(direction.get("notams") or []),
    }
    if direction.get("max_km"):
        rec["max_km"] = direction["max_km"]
    polys = [p for p in (direction.get("polygons") or []) if p][:3]
    if polys:
        rec["polygons"] = [[[round(float(x), 4) for x in pt[:2]] for pt in p] for p in polys]
    entries = hist.setdefault(day, [])
    for i, e in enumerate(entries):
        if (e.get("site"), e.get("t0")) == (rec["site"], rec["t0"]):
            entries[i] = rec
            break
    else:
        entries.append(rec)


def save_notam_history():
    """写出归档；排序+固定格式，内容无变化时文件保持字节一致。"""
    hist = _load_notam_history()
    with open(_NOTAM_HIST_PATH, "w", encoding="utf-8") as fh:
        json.dump(hist, fh, ensure_ascii=False, indent=1, sort_keys=True)
        fh.write("\n")


def _historical_dir(row):
    """历史任务的射向：优先人工归档 historical_tfr.json，其次自动 NOTAM 归档。"""
    global _HIST_TFR_CACHE
    if _HIST_TFR_CACHE is None:
        path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "historical_tfr.json")
        try:
            with open(path, encoding="utf-8") as fh:
                _HIST_TFR_CACHE = json.load(fh)
        except Exception:
            _HIST_TFR_CACHE = {}
    when = row.get("_net") or row.get("net")
    site = (str(row.get("发射场") or "") + str(row.get("发射场中文") or "")
            or str(row.get("site") or ""))
    mission = (str(row.get("任务") or "") + str(row.get("任务中文") or "")
               or str(row.get("mission") or "") + str(row.get("name") or ""))

    def site_ok(e):
        if not isinstance(e, dict) or "bearing" not in e or not e.get("site"):
            return isinstance(e, dict) and "bearing" in e
        a, b = e["site"].lower(), site.lower()
        return a in b or b in a

    def mission_ok(e):
        if not e.get("mission"):
            return False
        a, b = e["mission"].lower(), mission.lower()
        return a in b or b in a

    def pack(e):
        return {"bearing": float(e["bearing"]),
                "compass": e.get("compass") or _compass(float(e["bearing"])),
                "confidence": e.get("confidence") or "历史 NOTAM",
                "polygons": e.get("polygons") or [],
                "notams": e.get("notams") or [],
                "source": e.get("source") or "NOTAM 归档",
                "max_km": e.get("max_km")}

    day = when.strftime("%Y-%m-%d") if when else ""
    for src in (_HIST_TFR_CACHE, _load_notam_history()):
        entries = src.get(day) or src.get("*") or []
        if isinstance(entries, dict):
            entries = [entries]
        cands = [e for e in entries if site_ok(e)]
        exact = [e for e in cands if mission_ok(e)]
        if exact:
            return pack(exact[0])
        if len(cands) == 1:
            return pack(cands[0])
    # 发射日期发生滑移时，在 ±3 天内按发射场+任务取时间最接近的归档
    if when:
        best = None
        for entries in _load_notam_history().values():
            for e in entries:
                if not site_ok(e) or not mission_ok(e) or not e.get("t0"):
                    continue
                try:
                    t = dt.datetime.fromisoformat(e["t0"].replace("Z", "+00:00"))
                except Exception:
                    continue
                d = abs((t - when).total_seconds())
                if d <= 3 * 86400 and (best is None or d < best[0]):
                    best = (d, e)
        if best:
            return pack(best[1])
    return None


def _atmo(alt_m):
    return 1.225 * math.exp(-max(0.0, alt_m) / 8500.0) if alt_m < 100000 else 0.0


def _ballistic_km(x0, y0, vx0, vy0, area, cd, mass):
    """从分离状态开始，带阻力自由飞行到地面，返回落点航程 km。"""
    R, mu = 6371000.0, 3.986004418e14
    x, y, vx, vy = x0, y0, vx0, vy0
    dt = 0.5
    for _ in range(2400):
        r = R + y
        g = mu / (r * r)
        v = math.hypot(vx, vy)
        rho = _atmo(y)
        D = 0.5 * rho * v * v * cd * area if v > 1e-6 else 0.0
        ax = -D * vx / max(v, 1e-6) / mass - g * x / R
        ay = -D * vy / max(v, 1e-6) / mass - g + vx * vx / r
        vx += ax * dt
        vy += ay * dt
        x += vx * dt
        y += vy * dt
        if y <= 0:
            break
    return x / 1000.0


def _isp(s, alt_m):
    """按高度在真空/海平面比冲之间插值。"""
    return s["isp_vac"] + (s["isp_sl"] - s["isp_vac"]) * math.exp(-max(0.0, alt_m) / 8000.0)


def _upper_thrust(total, m, y, vx, vy, target_alt_km):
    """上面级制导：沿速度方向为主，用垂直分量把高度闭环到目标轨道高度。

    比冲/推力不变，只决定推力矢量方向：先按“保持上升率”算出所需竖直推力，
    剩余推力全部给前进方向，避免旧模型把推力压向地面导致轨迹下坠。
    """
    r = R_GEO + y
    vy_des = max(-40.0, min(260.0, (target_alt_km * 1000.0 - y) * 0.02))
    g_eff = MU_GEO / (r * r) - vx * vx / r
    ty = m * (g_eff + (vy_des - vy) * 0.15)
    ty = max(-0.55 * total, min(0.55 * total, ty))
    tx = math.sqrt(max(total * total - ty * ty, 0.0))
    return tx, ty


def _integrate(spec, k, target_alt_km, pad_lat=None, pad_lon=None, bearing=0.0):
    """上升段统一积分器（2D 球面近似：推力、质量流、大气阻力、曲率重力）。

    一级按程序俯仰（俯仰速率 k），上面级按高度闭环制导，末级达到目标环绕速度关机；
    可选 boosters 并联助推器。_ascent / _ascent_geo 共用本函数，保证物理一致。
    """
    stages = spec["stages"]
    n = len(stages)
    boost = spec.get("boosters")
    b_count = int(boost["count"]) if boost else 0
    dry_total = sum(s["dry"] + s["prop"] for s in stages)
    m = dry_total + spec["fairing"] + spec["payload"]
    if boost:
        m += b_count * (boost["dry"] + boost["prop"])
    area = math.pi * (spec["diameter"] / 2.0) ** 2
    x = y = vx = vy = 0.0
    t = 0.0
    dt = 0.1
    stage = 0
    burn = stages[0]["burn"]
    mdot = stages[0]["prop"] / burn
    b_burn = float(boost["burn"]) if boost else 0.0
    b_mdot = (boost["prop"] / b_burn) if boost else 0.0
    b_alive = bool(boost)
    samples, points, events = [], [], []
    sep1 = sep_t = seco_t = None
    fairing_done = False
    fairing_state = None
    maxq = (0.0, 0.0, 0.0, 0.0, 0.0)
    last_sample = -2.0
    v_circ = math.sqrt(MU_GEO / (R_GEO + target_alt_km * 1000.0))

    def add_event(key, label, major=False):
        events.append({"key": key, "label": label, "major": major,
                       "met": round(t, 1), "x": x, "y": y, "v": math.hypot(vx, vy)})

    add_event("liftoff", "点火起飞", True)
    while t < 900:
        thrust_x = thrust_y = 0.0
        g_force = 0.0
        total = 0.0
        if stage < n:
            total = mdot * _isp(stages[stage], y) * G_GEO
        if b_alive:
            total += b_count * b_mdot * _isp(boost, y) * G_GEO
        if total > 0:
            gam = 90.0 if t < 8 else None
            if gam is None and stage == 0:
                gam = max(22.0, 90.0 - k * (t - 8))
            if gam is None:
                thrust_x, thrust_y = _upper_thrust(total, m, y, vx, vy, target_alt_km)
            else:
                gr = math.radians(gam)
                thrust_x, thrust_y = total * math.cos(gr), total * math.sin(gr)
            g_force = total / (m * G_GEO)
        v = math.hypot(vx, vy)
        rho = _atmo(y)
        D = 0.5 * rho * v * v * spec["cd"] * area if v > 1e-6 else 0.0
        drag_x = D * vx / max(v, 1e-6)
        drag_y = D * vy / max(v, 1e-6)
        r = R_GEO + y
        g = MU_GEO / (r * r)
        ax = (thrust_x - drag_x) / m - g * x / R_GEO
        ay = (thrust_y - drag_y) / m - g + vx * vx / r
        vx += ax * dt
        vy += ay * dt
        x += vx * dt
        y += vy * dt
        t += dt
        if stage < n:
            burn -= dt
            m -= mdot * dt
        if b_alive:
            b_burn -= dt
            m -= b_count * b_mdot * dt
            if b_burn <= 0:
                b_alive = False
                m -= b_count * boost["dry"]
                add_event("boosters_sep", "助推器分离")
        q = 0.5 * rho * v * v
        if q > maxq[0]:
            maxq = (q, t, x, y, v)
        if t - last_sample >= 2.0:
            last_sample = t
            alt_km = y / 1000.0
            mach = 0.0 if alt_km < 5 or alt_km > 100 else v / 300.0
            samples.append([round(t, 1), alt_km, v / 1000.0, mach,
                            max(0.0, min(6.0, g_force))])
            if pad_lat is not None:
                la, lo = _destination(pad_lat, pad_lon, bearing, x / 1000.0)
                points.append([round(t, 1), round(la, 5), round(lo, 5), alt_km,
                               v / 1000.0, mach, max(0.0, min(6.0, g_force))])
        if (not fairing_done and stage >= 1 and t >= spec["fairing_t"]
                and (sep_t is None or t >= sep_t + 40.0)):
            fairing_done = True
            fairing_state = (x, y, vx, vy)
            m -= spec["fairing"]
            add_event("fairing", "整流罩分离")
        if stage < n:
            s = stages[stage]
            reached_orbit = stage == n - 1 and y > 100000 and vx >= v_circ * 0.995
            if burn <= 0 or reached_orbit:
                if stage == 0:
                    sep1 = (x, y, vx, vy)
                    sep_t = t
                    add_event("stage1_sep", "一级分离", True)
                elif stage < n - 1:
                    add_event("stage%d_sep" % (stage + 1), "%d级分离" % (stage + 1))
                else:
                    seco_t = t
                    add_event("seco", "末级关机 / 入轨", True)
                m -= s["dry"]
                stage += 1
                if stage >= n:
                    break
                burn = stages[stage]["burn"]
                mdot = stages[stage]["prop"] / burn
                # 分离后上面级立即点火，单独记一条事件，避免“一级分离→整流罩”的错觉
                add_event("stage%d_ignition" % (stage + 1), "%d级点火" % (stage + 1))
    if seco_t is None:
        seco_t = t
    if maxq[1] > 0:
        events.append({"key": "maxq", "label": "最大动压", "major": False,
                       "met": round(maxq[1], 1), "x": maxq[2], "y": maxq[3], "v": maxq[4]})
    events.sort(key=lambda e: e["met"])
    return {"samples": samples, "points": points, "events": events,
            "seco_km": x / 1000.0, "seco_t": seco_t, "sep_t": sep_t, "sep": sep1,
            "fairing": fairing_state, "area": area,
            "alt_peak": max((p[1] for p in samples), default=0.0),
            "alt_seco": y / 1000.0, "maxq_t": maxq[1],
            "mass_liftoff": dry_total + spec["fairing"] + spec["payload"]
            + (b_count * (boost["dry"] + boost["prop"]) if boost else 0.0)}


def _ascent(row, spec, k, target_alt_km):
    """3 自由度二维上升段：推力、质量流、大气阻力、曲率重力。"""
    stages = spec["stages"]
    res = _integrate(spec, k, target_alt_km)
    area = res["area"]
    stage1_impact = None
    if res["sep"]:
        s = res["sep"]
        stage1_impact = _ballistic_km(s[0], s[1], s[2], s[3], area, spec["cd"], stages[0]["dry"])
    fairing_impact = None
    if res["fairing"]:
        f = res["fairing"]
        fairing_impact = _ballistic_km(f[0], f[1], f[2], f[3], area, spec["cd"], spec["fairing"])
    return {"samples": res["samples"], "events": res["events"], "seco_km": res["seco_km"],
            "seco_t": res["seco_t"], "sep_t": res["sep_t"], "stage1_impact": stage1_impact,
            "fairing_impact": fairing_impact, "alt_peak": res["alt_peak"],
            "alt_seco": res["alt_seco"], "maxq_t": res["maxq_t"],
            "mass0": res["mass_liftoff"]}


def simulate_launch(row):
    """用公开动力参数、飞行时序与 NOTAM 落区生成三维发射弹道；历史任务射向按发射场推定。"""
    if row.get("_lat") is None or row.get("_lon") is None:
        return None
    rocket = row.get("火箭") or ""
    spec = _spec_for(rocket)
    direction = row.get("_dir")
    hist = None
    if not direction and row.get("_past"):
        hist = _historical_dir(row)
        direction = hist
    if not direction:
        direction = _guess_dir(row)
    bearing = float(direction["bearing"])
    pad_lat, pad_lon = float(row["_lat"]), float(row["_lon"])
    net = row["_net"]

    label_all = " ".join(str(row.get(k, "")) for k in ("任务", "任务中文", "火箭", "火箭中文"))
    orbit = str(row.get("_orbit") or "").upper()
    pe, ap = row.get("_perigee"), row.get("_apogee")
    if isinstance(pe, (int, float)) and 120 <= pe <= 800:
        alt_km = round(pe)
    elif isinstance(ap, (int, float)) and 120 <= ap <= 800:
        alt_km = round(ap)
    elif orbit in ("GTO", "DIRECT-GEO", "MEO", "LO", "L2"):
        alt_km = 200          # 高轨任务：入轨点按近地点高度近似
    elif orbit == "SUB":
        alt_km = 120
    elif any(k in label_all for k in ("Cygnus", "Crew", "Dragon", "ISS", "天舟", "神舟", "联盟号", "Soyuz")):
        alt_km = 420
    elif (orbit in ("SSO", "PO") or "POLAR" in orbit or "SUN" in orbit
          or any(k in label_all for k in ("Starlink", "星链", "卫星互联网", "OneWeb", "Amazon", "Leo", "Globalstar"))):
        alt_km = 550
    elif any(k in label_all for k in ("NROL", "USSF", "遥感", "高分", "实践", "气象", "Metop")):
        alt_km = 500
    else:
        alt_km = 200

    zones = []
    for poly in direction.get("polygons") or []:
        if not poly:
            continue
        clat = sum(p[0] for p in poly) / len(poly)
        clon = sum(p[1] for p in poly) / len(poly)
        d = _dist_km((pad_lat, pad_lon), (clat, clon))
        zones.append({"polygon": poly, "lat": clat, "lon": clon, "distKm": round(d, 1)})
    km_max = 3200 if row.get("_notam_only") else 2500
    usable = [z["distKm"] for z in zones if 100 <= z["distKm"] <= km_max]
    target_km = max(usable) if usable else None
    mode = None
    if target_km:
        mode = "stage1" if target_km < 800 else "fairing"

    best_k = spec["pitch_k"]
    calibration = None
    results = []
    if mode:
        for i in range(45):
            k = 0.10 + 0.02 * i
            results.append((k, _ascent(row, spec, k, alt_km)))
    else:
        results.append((best_k, _ascent(row, spec, best_k, alt_km)))
    valid = [x for x in results if 0 < x[1]["maxq_t"] < 200]
    pool = valid or results
    key = "stage1_impact" if mode == "stage1" else "fairing_impact"
    cand = [x for x in pool if x[1][key]] if mode else []
    if cand:
        best = min(cand, key=lambda x: abs(x[1][key] - target_km))
        achieved = best[1][key]
        calibration = {"mode": mode, "targetKm": round(target_km, 1),
                       "achievedKm": round(achieved, 1),
                       "deltaKm": round(achieved - target_km, 1),
                       "matched": abs(achieved - target_km) <= max(30.0, target_km * 0.12)}
    else:
        best = min(pool, key=lambda x: abs(x[1]["alt_seco"] - alt_km))
    best_k = best[0]
    res = best[1]
    seco_t = res["seco_t"]

    # 目标轨道未公开（N/A / Unknown）时，按射向与发射场纬度反推倾角：
    # cos i = cos(纬度)·sin(方位角)，给出推定近地轨道，避免前端无轨道可画。
    orbit_out = row.get("_orbit") or ""
    orbit_name_out = row.get("_orbit_name") or ""
    inc_out = row.get("_inclination")
    orbit_estimated = False
    suborbital = (str(row.get("_mission_type") or "").lower() == "test flight"
                  or bool(re.search(r"演示飞行|亚轨道|SUBORBITAL|TEST FLIGHT", label_all, re.I)))
    if (str(orbit_out).strip().upper() in ("", "N/A", "NONE", "UNKNOWN", "TBD", "UNK")
            and res["alt_seco"] >= 120 and not suborbital):
        lat_r = math.radians(pad_lat)
        az_r = math.radians(bearing)
        c = math.cos(lat_r) * math.sin(az_r)
        inc_out = round(math.degrees(math.acos(max(-1.0, min(1.0, c)))), 1)
        orbit_out = "LEO"
        orbit_name_out = "低地球轨道 LEO"
        orbit_estimated = True
        alt_km = max(alt_km, round(res["alt_seco"]))

    # 观测范围按当前实际受光的羽流高度计算：100 km 主发光层入影后改用 200/400 km 上面级
    h_pad = solar_elevation(net, pad_lat, pad_lon)
    vis_alt = next((a for a in (100, 200, 400) if sunlit_at(h_pad, a)), 100)

    # 地面投影按 NOTAM 危险区中心连线：由近及远依次穿过各区质心
    path = [(0.0, pad_lat, pad_lon)]
    prev_b = bearing
    for z in sorted(zones, key=lambda z: z["distKm"]):
        if z["distKm"] < 50:
            continue
        b = _bearing((pad_lat, pad_lon), (z["lat"], z["lon"]))
        if abs(((b - prev_b + 540) % 360) - 180) > 25:
            continue
        path.append((z["distKm"], z["lat"], z["lon"]))
        prev_b = b

    def _path_at(xkm):
        x = max(0.0, float(xkm))
        if x <= path[-1][0]:
            for (d0, la0, lo0), (d1, la1, lo1) in zip(path, path[1:]):
                if x <= d1:
                    f = 0.0 if d1 <= d0 else (x - d0) / (d1 - d0)
                    return (la0 + (la1 - la0) * f, lo0 + (lo1 - lo0) * f)
            return (path[-1][1], path[-1][2])
        d0, la0, lo0 = path[-2]
        d1, la1, lo1 = path[-1]
        return _destination(la1, lo1, _bearing((la0, lo0), (la1, lo1)), x - d1)

    def ll(xkm):
        if len(path) >= 2:
            return _path_at(xkm)
        return _destination(pad_lat, pad_lon, bearing, xkm)

    samples = []
    pts = _ascent_geo(row, spec, best_k, alt_km, pad_lat, pad_lon, bearing)
    if len(path) >= 2:
        remapped = []
        for p in pts:
            la, lo = _path_at(_dist_km((pad_lat, pad_lon), (p[1], p[2])))
            remapped.append([p[0], la, lo] + p[3:])
        pts = remapped

    def track(t0, t1, label, color):
        sub = [p for p in pts if t0 - 1 <= p[0] <= t1 + 1]
        if len(sub) < 2:
            return None
        return {"label": label, "color": color, "met0": sub[0][0], "dt": 2,
                "lat": [round(p[1], 4) for p in sub],
                "lon": [round(p[2], 4) for p in sub],
                "alt": [round(p[3], 1) for p in sub],
                "vin": [round(p[4], 2) for p in sub],
                "mach": [round(p[5], 1) for p in sub],
                "g": [round(p[6], 1) for p in sub]}

    sep_t = res["sep_t"] or seco_t * 0.45
    tracks = [x for x in (
        track(0, sep_t, "一级飞行", "#ffbf74"),
        track(sep_t, seco_t, "上面级飞行", "#61f2d6"),
        track(seco_t, 900, "入轨", "#8fb8ff"),
    ) if x]

    events = []
    for e in res["events"]:
        if e["x"] is None:
            continue
        lat, lon = ll(e["x"] / 1000.0)
        events.append({"key": e["key"], "met": e["met"], "label": e["label"],
                       "lat": lat, "lon": lon, "alt": round(e["y"] / 1000.0, 1),
                       "vin": round(e["v"] / 1000.0, 2), "major": e["major"]})
    stages = [{"key": e["key"], "label": e["label"], "met": e["met"],
               "lat": e["lat"], "lon": e["lon"], "alt": e["alt"]}
              for e in events if e["key"] != "maxq"]
    impacts = []
    if res["stage1_impact"]:
        la, lo = ll(res["stage1_impact"])
        impacts.append({"label": "一级模拟落区", "km": round(res["stage1_impact"], 1),
                        "lat": la, "lon": lo})
    if res["fairing_impact"]:
        la, lo = ll(res["fairing_impact"])
        impacts.append({"label": "整流罩模拟落区", "km": round(res["fairing_impact"], 1),
                        "lat": la, "lon": lo})

    tz = row["_tz"]
    loc = net.astimezone(tz)
    return {
        "key": f"L{net:%Y%m%d%H%M}",
        "title": f"{row.get('任务中文') or row.get('任务')} · 发射轨迹",
        "missionZh": row.get("任务中文") or row.get("任务"),
        "rocketZh": row.get("火箭中文") or row.get("火箭"),
        "siteZh": row.get("发射场中文") or row.get("发射场"),
        "t0": net.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "localFull": loc.strftime("%Y-%m-%d %H:%M"),
        "tz": row.get("时区") or "",
        "bearing": round(bearing, 1),
        "compass": direction.get("compass", ""),
        "confidence": direction.get("confidence", ""),
        "historical": bool(row.get("_past")),
        "dirEstimated": not (row.get("_dir") or hist),
        "pad": [pad_lat, pad_lon],
        "image": row.get("_image") or "",
        "level": row.get("等级") or "",
        "sunAlt": row.get("太阳高度角"),
        "sunlit": {"80": row.get("80km受光") or "",
                   "100": row.get("100km受光") or "",
                   "200": row.get("200km受光") or ""},
        "judge": row.get("说明") or "",
        "best": row.get("_best"),
        "phase": (twilight_phase(row["_net"], row["_lat"], row["_lon"])
                  if row.get("_net") and row.get("_precision") in PRECISE else ""),
        "tzOff": (row["_net"].astimezone(row["_tz"]).utcoffset().total_seconds() / 3600
                  if row.get("_tz") and row.get("_net") else None),
        "precision": row.get("_precision") or "",
        "status": row.get("_status") or "",
        "statusZh": zh_status(row.get("_status") or ""),
        "web": row.get("_web") or [],
        "landing": row.get("_land"),
        "orbit": orbit_out,
        "orbitName": orbit_name_out,
        "inclination": inc_out,
        "orbitEstimated": orbit_estimated,
        "apogee": row.get("_apogee"),
        "perigee": row.get("_perigee"),
        "desc": row.get("_desc") or "",
        "ll2": row.get("_ll2") or "",
        "news": row.get("_news") or [],
        "prob": row.get("_prob"),
        "concerns": row.get("_concerns") or "",
        "missionType": row.get("_mission_type") or "",
        "wx": row.get("_wx"),
        "wea": weather_score(row.get("_wx")),
        "obs": obs_score(row.get("等级"), row.get("_wx")),
        "events": events,
        "stages": stages,
        "tracks": tracks,
        "zones": sorted(zones, key=lambda z: z["distKm"]),
        "impacts": impacts,
        "visibility": observation_region(net, pad_lat, pad_lon, vis_alt),
        "calibration": calibration,
        "cloud": rocket_cloud_profile(row.get("火箭") or ""),
        "vehicle": vehicle_key_for(row.get("火箭") or ""),
        "payload": payload_key_for(row.get("任务") or ""),
        "model": {
            "engine": "3DOF + 大气阻力 + 曲率重力",
            "stageCount": len(spec["stages"]),
            "liftoffMassT": round(res["mass0"] / 1000.0),
            "pitchK": round(best_k, 3),
        },
        "rangeKm": round(res["seco_km"]),
        "altKm": alt_km,
        "duration": round(seco_t),
    }


def _ascent_geo(row, spec, k, target_alt_km, pad_lat, pad_lon, bearing):
    """记录每个采样点的经纬度（供轨迹绘制）；物理与 _ascent 共用同一积分器。"""
    return _integrate(spec, k, target_alt_km, pad_lat, pad_lon, bearing)["points"]


def synthetic_reentry_model(row, incl=None):
    """对没有现成轨迹的返回任务，按照落点与轨道倾角生成示意性再入轨迹。
    仅用于三维可视化，不用于精确落点或再入预报。"""
    name = (row.get("任务") or "").lower()
    if "shenzhou" in name or "神舟" in (row.get("任务中文") or ""):
        vehicle = "神舟载人飞船"
    elif "soyuz" in name or "联盟号" in (row.get("任务中文") or ""):
        vehicle = "联盟号飞船"
    else:
        vehicle = "载人飞船"
    lat0, lon0 = float(row["_lat"]), float(row["_lon"])
    net = row["_net"]
    dur = float(REENTRY_SYNTH_EVENTS[-1][0])
    t0 = net - dt.timedelta(seconds=dur)
    t_start = -4200.0

    # 再入界面（100 km）距落点约 1800 km，沿轨道下降段方向反推：
    # 由倾角与落点纬度决定来向，神舟返回走廊自新疆经甘肃至东风着陆场。
    entry_dist = 1800.0
    if incl is None:
        incl = 51.6 if "联盟" in vehicle else 41.5
    brg = _descent_approach_bearing(lat0, incl)
    ent_lat, ent_lon = _destination(lat0, lon0, brg, entry_dist)
    # 离轨段起点：再入界面上游约 320 km（仍在新疆境内），避免整段落在境外
    start_lat, start_lon = _destination(ent_lat, ent_lon, brg, 320.0)

    # 再入地面行程比例：100 km 处为 0，落点为 1；黑障结束约剩 400 km
    anchors = [(1710, 0.0), (1750, 0.10), (1830, 0.26), (1900, 0.42),
               (1970, 0.58), (2050, 0.78), (2300, 0.93), (2600, 0.99), (2928, 1.0)]

    def progress(met):
        if met <= 1710:
            return 0.0
        if met >= 2928:
            return 1.0
        for i in range(1, len(anchors)):
            m0, f0 = anchors[i - 1]
            m1, f1 = anchors[i]
            if met <= m1:
                return f0 + (f1 - f0) * (met - m0) / (m1 - m0)
        return 1.0

    def ground(met):
        if met <= 0:
            return start_lat, start_lon
        if met < 1710:
            return _slerp(start_lat, start_lon, ent_lat, ent_lon, met / 1710.0)
        return _slerp(ent_lat, ent_lon, lat0, lon0, progress(met))

    def track(name, label, color, t_a, t_b, alt_f, vin_f, mach_f, g_f, step):
        ts = []
        t = t_a
        while t < t_b:
            ts.append(t)
            t += step
        ts.append(t_b)
        lat, lon, alt, vin, mach, g = [], [], [], [], [], []
        for m in ts:
            la, lo = ground(m)
            lat.append(la); lon.append(lo)
            alt.append(alt_f(m)); vin.append(vin_f(m)); mach.append(mach_f(m)); g.append(g_f(m))
        return {"label": label, "color": color, "met0": ts[0], "dt": step,
                "lat": lat, "lon": lon, "alt": alt, "vin": vin, "mach": mach, "g": g}

    def clamp01(x):
        return max(0.0, min(1.0, x))

    tracks = {
        "orbit": track("orbit", "在轨", "#6ea8ff", t_start, 0,
                       lambda m: 400.0, lambda m: 7.68, lambda m: 0.0, lambda m: 0.0, 40),
        "deorbit": track("deorbit", "离轨", "#8fb8ff", 0, 1710,
                         lambda m: 400 - 300 * clamp01(m / 1710) ** 1.3,
                         lambda m: 7.68 + 0.15 * clamp01(m / 1710),
                         lambda m: 0.0, lambda m: 0.0, 30),
        "entry": track("entry", "再入", "#ffb15e", 1710, 2600,
                       lambda m: 10 + 90 * (1 - clamp01((m - 1710) / 890)) ** 1.2,
                       lambda m: 0.11 + 7.72 * (1 - clamp01((m - 1710) / 890)) ** 2.2,
                       lambda m: 25 * (1 - clamp01((m - 1710) / 890)) ** 1.3,
                       lambda m: 3.3 * math.sin(math.pi * clamp01((m - 1710) / 890)) ** 1.4,
                       20),
        "descent": track("descent", "降落", "#61f2d6", 2600, 2928,
                         lambda m: 10 * (1 - clamp01((m - 2600) / 328)) ** 1.5,
                         lambda m: 0.11 * (1 - clamp01((m - 2600) / 328)) + 0.004,
                         lambda m: 0.8 * (1 - clamp01((m - 2600) / 328)),
                         lambda m: 0.8 * (1 - clamp01((m - 2600) / 328)) + 0.1, 8),
    }
    return {
        "meta": {
            "vehicle": vehicle,
            "mission": row.get("任务中文") or row.get("任务") or "",
            "subtitle": f"{net:%Y-%m-%d %H:%M}Z · 模型推算（示意轨迹）",
            "landing": {"lat": lat0, "lon": lon0, "name": row.get("发射场中文") or "着陆场"},
            "plasma_intervals": [[1750, 2050]],
            "phases": [{"until": dur}],
        },
        "tle_ref": {"t0": t0.strftime("%Y-%m-%dT%H:%M:%SZ")},
        "events": [{"met": m, "key": k, "major": mj} for m, k, mj in REENTRY_SYNTH_EVENTS],
        "tracks": tracks,
        "synthetic": True,
    }


# ---------------------------------------------------------------- 中文翻译
ROCKET_ZH = {
    "Long March 6A": "长征六号甲", "Long March 6C": "长征六号丙",
    "Long March 12": "长征十二号", "Long March 12A": "长征十二号甲",
    "Long March 10A": "长征十号甲", "Falcon 9 Block 5": "猎鹰9号 Block 5",
    "Falcon Heavy": "猎鹰重型", "Ariane 62": "阿丽亚娜62", "Ariane 62 Block 2": "阿丽亚娜62 Block 2",
    "Kinetica 1": "力箭一号", "Kuaizhou 11": "快舟十一号", "H3-30": "H3-30",
    "KAIROS": "凯罗斯", "Electron": "电子号", "Spectrum": "光谱号",
    "Vega-C": "织女星-C", "New Glenn": "新格伦", "Starship": "星舰",
    "Atlas V N22": "宇宙神5号 N22", "Soyuz 2.1a": "联盟2.1a",
    "Gravity-2": "引力二号", "Hyperbola-3": "双曲线三号", "Nebula-1": "星云一号",
    "Vikram-I": "维克拉姆一号", "SLS Block 1": "SLS Block 1",
    "Kii-based Advanced & Instant ROcket System": "凯罗斯（KAIROS）",
    "SR75": "SR75",
}

MISSION_REPS = [
    ("SpaceX HLS LEO Demo", "星舰 HLS 登月演示"),
    ("SatNet LEO Group TBD?", "卫星互联网低轨组网（待定）"),
    ("SatNet LEO Group", "卫星互联网低轨组网"),
    ("Unknown Payload", "未知载荷"),
    ("Yaogan 50-04", "遥感五十号04组"),
    ("Cygnus CRS-2 NG-25", "天鹅座货运飞船 NG-25"),
    ("USSF-380", "美国太空军 USSF-380"),
    ("NROL-132", "国家侦察局 NROL-132"),
    ("NROL-195", "国家侦察局 NROL-195"),
    ("Metop-SG B1", "Metop-SG B1 气象卫星"),
    ("IGS Optical Diversification 1", "IGS 光学多样化卫星1号"),
    ("JSDF SDA Demonstration satellite", "日本防卫省 SDA 演示卫星"),
    ("SDA Tranche 2 Transport Layer D", "太空发展局 Tranche 2 传输层 D"),
    ("Starlink Group 15-21", "星链 Group 15-21"),
    ("Amazon Leo (LF-04)", "亚马逊 Leo 星座（LF-04）"),
    ("Globalstar 2-R Mission 2", "全球星 2-R 任务2"),
    ("OneWeb 21", "一网星座 21"),
    ("Demo Flight", "演示飞行"),
    ("Maiden Flight", "首飞"),
    ("Flight 2", "第二次飞行"),
]

SITE_ZH = [
    ("Cape Canaveral", "卡纳维拉尔角太空军基地（美国·佛罗里达）"),
    ("Kennedy Space Center", "肯尼迪航天中心（美国·佛罗里达）"),
    ("Vandenberg", "范登堡太空军基地（美国·加州）"),
    ("Wallops", "沃洛普斯飞行设施（美国·弗吉尼亚）"),
    ("Taiyuan", "太原卫星发射中心（中国·山西）"),
    ("Wenchang", "文昌航天发射场（中国·海南）"),
    ("Jiuquan", "酒泉卫星发射中心（中国·甘肃）"),
    ("Haiyang", "海阳东方航天港（中国·山东）"),
    ("Guiana", "库鲁航天中心（法属圭亚那）"),
    ("Tanegashima", "种子岛宇宙中心（日本）"),
    ("Spaceport Kii", "纪伊航天港（日本）"),
    ("Mahia", "火箭实验室1号发射场（新西兰·马希亚半岛）"),
    ("Andøya", "安岛航天港（挪威）"),
    ("Esrange", "埃斯兰奇航天中心（瑞典）"),
    ("Satish Dhawan", "萨蒂什·达万航天中心（印度）"),
    ("Bowen Orbital", "鲍文轨道航天港（澳大利亚）"),
    ("SaxaVord", "萨克萨沃德航天港（英国）"),
    ("Etlaq", "Etlaq 航天港（阿曼）"),
    ("Sea Launch", "海上发射平台"),
]

STATUS_ZH = {"Go": "计划发射", "TBC": "待确认", "TBD": "待定", "Success": "成功",
             "Failure": "失败", "In Flight": "飞行中", "Hold": "暂缓"}

COMPASS = ["北", "东北偏北", "东北", "东北偏东", "东", "东南偏东", "东南", "东南偏南",
           "南", "西南偏南", "西南", "西南偏西", "西", "西北偏西", "西北", "西北偏北"]


def zh_rocket(name):
    return ROCKET_ZH.get(name, name)


# ---------------------------------------------------------------- 火箭云追击指数
# 推进剂 → 羽流特征与基础分（0–100）。氢氧末级水汽羽流最易成云，煤油次之，
# 甲烷偏淡，肼类与固体亮度/扩散较弱。
PROPELLANT_INFO = {
    "lh2": {"zh": "液氢/液氧", "score": 96,
            "trait": "氢氧末级排出大量水汽，80–200 km 羽流膨胀成云，最易形成大面积暮光云"},
    "kerosene": {"zh": "煤油/液氧", "score": 84,
                 "trait": "煤油富燃产生碳烟，羽流亮橙，尾迹与凝结尾明显"},
    "methane": {"zh": "甲烷/液氧", "score": 74,
                "trait": "甲烷燃烧干净、羽流偏蓝偏淡，需要更暗的天空才明显"},
    "hypergolic": {"zh": "偏二甲肼/四氧化二氮", "score": 72,
                   "trait": "自燃推进剂羽流黄棕、烟量大，亮度与扩散中等"},
    "solid": {"zh": "固体推进剂", "score": 64,
              "trait": "含铝固体羽流亮白、颗粒多，持续时间短、扩散较差"},
}

# 型号知识库：first/upper/booster 为推进剂类型，adjust 为对基础分的型号修正。
# 匹配顺序从上到下，更具体的型号（含子型号）放在前面。
ROCKET_CLOUD_DB = [
    {"keys": ("long march 5", "长征五号", "cz-5"), "model": "长征五号",
     "first": "lh2", "upper": "lh2", "booster": "kerosene", "adjust": 3,
     "note": "芯级与末级均氢氧、助推煤油，暮光云规模最大"},
    {"keys": ("long march 10", "长征十号", "cz-10"), "model": "长征十号",
     "first": "kerosene", "upper": "lh2", "booster": "kerosene", "adjust": 3,
     "note": "煤油芯级配氢氧上面级，水汽羽流充足"},
    {"keys": ("long march 7", "长征七号", "cz-7"), "model": "长征七号",
     "first": "kerosene", "upper": "lh2", "booster": "kerosene", "adjust": 2,
     "note": "煤油芯级 + 氢氧末级，典型大面积暮光云配置"},
    {"keys": ("long march 3", "长征三号", "cz-3"), "model": "长征三号乙",
     "first": "hypergolic", "upper": "lh2", "booster": "hypergolic", "adjust": 0,
     "note": "氢氧三子级是主要成云来源"},
    {"keys": ("long march 2f", "长征二号f", "cz-2f", "shenzhou", "神舟"), "model": "长征二号F",
     "first": "hypergolic", "upper": "hypergolic", "booster": "hypergolic", "adjust": 0,
     "note": "全肼类推进，烟量大、颜色偏黄棕"},
    {"keys": ("long march 2", "长征二号", "cz-2"), "model": "长征二号",
     "first": "hypergolic", "upper": "hypergolic", "booster": None, "adjust": 0,
     "note": "全肼类推进，烟量大、颜色偏黄棕"},
    {"keys": ("long march 4", "长征四号", "cz-4"), "model": "长征四号",
     "first": "hypergolic", "upper": "hypergolic", "booster": None, "adjust": 0,
     "note": "全肼类推进，烟量大、颜色偏黄棕"},
    {"keys": ("long march 6a", "长征六号甲", "cz-6a"), "model": "长征六号甲",
     "first": "kerosene", "upper": "kerosene", "booster": "solid", "adjust": 1,
     "note": "煤油芯级 + 固体助推，起飞段尾迹明亮"},
    {"keys": ("long march 6c", "长征六号丙", "cz-6c"), "model": "长征六号丙",
     "first": "kerosene", "upper": "kerosene", "booster": None, "adjust": 0,
     "note": "两级煤油，尾迹橙亮"},
    {"keys": ("long march 6", "长征六号", "cz-6"), "model": "长征六号",
     "first": "kerosene", "upper": "kerosene", "booster": "kerosene", "adjust": 0,
     "note": "煤油芯级与助推，尾迹橙亮"},
    {"keys": ("long march 8", "长征八号", "cz-8"), "model": "长征八号",
     "first": "kerosene", "upper": "kerosene", "booster": "kerosene", "adjust": 1,
     "note": "煤油芯级与助推，尾迹橙亮"},
    {"keys": ("long march 12", "长征十二号", "cz-12"), "model": "长征十二号",
     "first": "kerosene", "upper": "kerosene", "booster": None, "adjust": 2,
     "note": "大直径煤油火箭，羽流粗壮"},
    {"keys": ("long march 11", "长征十一号", "cz-11"), "model": "长征十一号",
     "first": "solid", "upper": "solid", "booster": None, "adjust": 0,
     "note": "固体火箭，亮白尾迹但持续短"},
    {"keys": ("falcon heavy", "猎鹰重型", "重型猎鹰"), "model": "猎鹰重型",
     "first": "kerosene", "upper": "kerosene", "booster": "kerosene", "adjust": 4,
     "note": "三芯并联，羽流量大"},
    {"keys": ("falcon 9", "猎鹰9", "猎鹰九", "falcon 9 block 5"), "model": "猎鹰9号",
     "first": "kerosene", "upper": "kerosene", "booster": None, "adjust": 2,
     "note": "煤油两级，二级尾迹是常见“太空水母”来源"},
    {"keys": ("starship", "星舰"), "model": "星舰",
     "first": "methane", "upper": "methane", "booster": None, "adjust": 8,
     "note": "甲烷全流量发动机，羽流巨大但颜色偏蓝"},
    {"keys": ("new glenn", "新格伦"), "model": "新格伦",
     "first": "methane", "upper": "lh2", "booster": None, "adjust": 2,
     "note": "甲烷一级 + 氢氧二级，水汽羽流明显"},
    {"keys": ("vulcan", "火神"), "model": "火神",
     "first": "methane", "upper": "lh2", "booster": "solid", "adjust": 2,
     "note": "甲烷芯级 + 氢氧半人马上面级，易成云"},
    {"keys": ("atlas v", "宇宙神5", "宇宙神五"), "model": "宇宙神5号",
     "first": "kerosene", "upper": "lh2", "booster": "solid", "adjust": 0,
     "note": "氢氧半人马上面级是主要成云来源"},
    {"keys": ("sls",), "model": "SLS",
     "first": "lh2", "upper": "lh2", "booster": "solid", "adjust": 4,
     "note": "氢氧芯级 + 固体助推，羽流极大"},
    {"keys": ("ariane", "阿丽亚娜"), "model": "阿丽亚娜",
     "first": "lh2", "upper": "lh2", "booster": "solid", "adjust": 2,
     "note": "氢氧芯级/末级 + 固体助推，暮光云显著"},
    {"keys": ("h3-", "h3 "), "model": "H3",
     "first": "lh2", "upper": "lh2", "booster": "solid", "adjust": 2,
     "note": "氢氧芯级/末级 + 固体助推，暮光云显著"},
    {"keys": ("vega", "织女星"), "model": "织女星-C",
     "first": "solid", "upper": "hypergolic", "booster": "solid", "adjust": 0,
     "note": "固体为主，羽流亮白但扩散一般"},
    {"keys": ("gslv",), "model": "GSLV Mk.II",
     "first": "hypergolic", "upper": "lh2", "booster": "solid", "adjust": 0,
     "note": "氢氧低温上面级是成云来源"},
    {"keys": ("kslv-2", "nuri"), "model": "世界号（Nuri）",
     "first": "kerosene", "upper": "kerosene", "booster": None, "adjust": 0,
     "note": "三级煤油，尾迹橙亮"},
    {"keys": ("electron", "电子号"), "model": "电子号",
     "first": "kerosene", "upper": "kerosene", "booster": None, "adjust": -10,
     "note": "小运载，羽流规模有限"},
    {"keys": ("spectrum", "光谱号"), "model": "光谱号",
     "first": "kerosene", "upper": "kerosene", "booster": None, "adjust": -8,
     "note": "小运载，羽流规模有限"},
    {"keys": ("pallas-1", "帕拉斯"), "model": "帕拉斯一号",
     "first": "kerosene", "upper": "kerosene", "booster": None, "adjust": -1,
     "note": "煤油两级，中型规模"},
    {"keys": ("zhuque-2", "朱雀二号", "朱雀2"), "model": "朱雀二号",
     "first": "methane", "upper": "methane", "booster": None, "adjust": 1,
     "note": "甲烷两级，羽流偏淡蓝"},
    {"keys": ("zhuque-3", "朱雀三号", "朱雀3"), "model": "朱雀三号",
     "first": "methane", "upper": "methane", "booster": None, "adjust": 1,
     "note": "甲烷两级，羽流偏淡蓝"},
    {"keys": ("kinetica 2", "力箭二号"), "model": "力箭二号",
     "first": "kerosene", "upper": "kerosene", "booster": None, "adjust": 1,
     "note": "煤油两级，尾迹橙亮"},
    {"keys": ("kinetica 1", "力箭一号"), "model": "力箭一号",
     "first": "solid", "upper": "solid", "booster": None, "adjust": 0,
     "note": "固体火箭，亮白尾迹但持续短"},
    {"keys": ("kuaizhou", "快舟"), "model": "快舟",
     "first": "solid", "upper": "solid", "booster": None, "adjust": 0,
     "note": "固体火箭，亮白尾迹但持续短"},
    {"keys": ("smart dragon", "捷龙"), "model": "捷龙",
     "first": "solid", "upper": "solid", "booster": None, "adjust": 0,
     "note": "固体火箭，亮白尾迹但持续短"},
    {"keys": ("gravity-1", "引力一号"), "model": "引力一号",
     "first": "solid", "upper": "solid", "booster": None, "adjust": 0,
     "note": "固体火箭，亮白尾迹但持续短"},
    {"keys": ("gravity-2", "引力二号"), "model": "引力二号",
     "first": "kerosene", "upper": "kerosene", "booster": None, "adjust": 1,
     "note": "煤油两级，尾迹橙亮"},
    {"keys": ("ceres", "谷神星"), "model": "谷神星",
     "first": "solid", "upper": "solid", "booster": None, "adjust": 0,
     "note": "固体火箭，亮白尾迹但持续短"},
    {"keys": ("soyuz 2.1b fregat", "soyuz 2.1a fregat"), "model": "联盟2.1b/弗雷加特",
     "first": "kerosene", "upper": "hypergolic", "booster": "kerosene", "adjust": -1,
     "note": "弗雷加特末级为肼类，亮度中等"},
    {"keys": ("soyuz", "联盟号", "联盟2"), "model": "联盟2号",
     "first": "kerosene", "upper": "kerosene", "booster": "kerosene", "adjust": 0,
     "note": "煤油芯级与助推，尾迹橙亮"},
    {"keys": ("载人飞船",), "model": "载人飞船（推定）",
     "first": "hypergolic", "upper": "hypergolic", "booster": "hypergolic", "adjust": 0,
     "note": "按载人任务常用肼类推进估算"},
]

CHASE_GRADES = [(88, "S", "极佳"), (80, "A", "较佳"), (70, "B", "一般"),
                (60, "C", "偏低"), (0, "D", "较低")]


def _chase_grade(score):
    for th, g, label in CHASE_GRADES:
        if score >= th:
            return g, label
    return "D", "较低"


def rocket_cloud_profile(name):
    """按火箭型号与各子级推进剂估算“火箭云追击指数”（0–100）。"""
    raw = (name or "").strip()
    n = raw.lower()
    ent = next((e for e in ROCKET_CLOUD_DB
                if any(k.lower() in n for k in e["keys"])), None)
    estimated = ent is None
    if ent:
        first, upper = ent.get("first", "kerosene"), ent.get("upper", "kerosene")
        booster, adjust, model = ent.get("booster"), ent.get("adjust", 0), ent["model"]
        note = ent.get("note", "")
    else:
        model = raw or "未知型号"
        first = upper = "kerosene"
        booster, adjust = None, -4
        if any(k in n for k in ("solid", "固体", "srt", "minotaur")):
            first = upper = "solid"
        elif any(k in n for k in ("methane", "甲烷", "raptor")):
            first = upper = "methane"
        elif any(k in n for k in ("hydrogen", "氢氧", "cryogenic")):
            first = upper = "lh2"
        note = "型号公开资料不足，按推进剂类型估算"

    fi, ui = PROPELLANT_INFO[first], PROPELLANT_INFO[upper]
    if booster:
        base = 0.35 * fi["score"] + 0.45 * ui["score"] + 0.20 * PROPELLANT_INFO[booster]["score"]
    else:
        base = (0.35 * fi["score"] + 0.45 * ui["score"]) / 0.80
    score = int(round(max(35, min(98, base + adjust))))
    grade, label = _chase_grade(score)

    fuel = f"一级 {fi['zh']} · 末级 {ui['zh']}"
    if booster:
        fuel += f" · {PROPELLANT_INFO[booster]['zh']}助推"
    summary = ui["trait"] + ("；" + note if note else "")
    if estimated:
        summary = "（估算）" + summary

    return {
        "model": model, "fuel": fuel,
        "first": fi["zh"], "upper": ui["zh"],
        "booster": PROPELLANT_INFO[booster]["zh"] if booster else "",
        "score": score, "grade": grade, "label": label,
        "summary": summary, "estimated": estimated,
    }


def zh_mission(name):
    s = name.split("|")[-1].strip() if "|" in name else name
    for a, b in MISSION_REPS:
        s = s.replace(a, b)
    for a, b in (("Shijian", "实践"), ("Yaogan", "遥感"), ("Gaofen", "高分"),
                 ("Tianhui", "天绘"), ("Fengyun", "风云"), ("Haiyang", "海洋"),
                 ("Beidou", "北斗"), ("Soyuz", "联盟号")):
        s = s.replace(a, b)
    return s


def zh_site(site, lat=None, lon=None):
    label = None
    for a, b in SITE_ZH:
        if a.lower() in site.lower():
            label = b
            break
    if label is None:
        return site
    # 海上发射：坐标远离母港时，按实际海域标注，避免“山东”标签出现在南海点位
    if "海阳" in label and lat is not None and lon is not None:
        if not (35.5 <= lat <= 37.8 and 120.0 <= lon <= 122.5):
            area = "南海" if lat < 25 else ("东海" if lat < 33 else "黄海")
            return f"海上发射平台（{area}·海阳港出发）"
    return label


def zh_status(s):
    if "FAA" in s:
        return s.replace("FAA授权窗口", "FAA 授权窗口")
    return STATUS_ZH.get(s, s)


def compass(b):
    return COMPASS[int((b + 11.25) // 22.5) % 16]


def tz_label(when, tz):
    """当地时间时区描述，如 'EST UTC-05:00' / '北京时间 UTC+08:00'。"""
    loc = when.astimezone(tz)
    name = loc.tzname() or ""
    if getattr(tz, "key", "") == "Asia/Shanghai":
        name = "北京时间"
    if name[:1] in "+-" or name.isdigit():
        name = ""
    secs = int((loc.utcoffset() or dt.timedelta()).total_seconds())
    sign = "+" if secs >= 0 else "-"
    hh, mm = divmod(abs(secs) // 60, 60)
    return (name + " " + f"UTC{sign}{hh:02d}:{mm:02d}").strip()


# ---------------------------------------------------------------- TFR 解析
def _bearing(a, b):
    import math
    la1, lo1 = map(math.radians, a)
    la2, lo2 = map(math.radians, b)
    dl = lo2 - lo1
    y = math.sin(dl) * math.cos(la2)
    x = math.cos(la1) * math.sin(la2) - math.sin(la1) * math.cos(la2) * math.cos(dl)
    return (math.degrees(math.atan2(y, x)) + 360) % 360


def _dist_km(a, b):
    import math
    la1, lo1 = map(math.radians, a)
    la2, lo2 = map(math.radians, b)
    h = (math.sin((la2 - la1) / 2) ** 2
         + math.cos(la1) * math.cos(la2) * math.sin((lo2 - lo1) / 2) ** 2)
    return 2 * 6371.0 * math.asin(math.sqrt(h))


def polygon_stats(pad, pts):
    """由危险区多边形推断方位：面积质心方位、方位跨度、最远距离。"""
    import math
    if len(pts) < 3:
        return None
    lat0 = math.radians(sum(p[0] for p in pts) / len(pts))
    xy = [(math.radians(lo) * math.cos(lat0), math.radians(la)) for la, lo in pts]
    a = c = 0.0
    cx = cy = 0.0
    for i in range(len(xy)):
        x1, y1 = xy[i]
        x2, y2 = xy[(i + 1) % len(xy)]
        cross = x1 * y2 - x2 * y1
        a += cross
        cx += (x1 + x2) * cross
        cy += (y1 + y2) * cross
    if abs(a) < 1e-12:
        return None
    cx /= 3 * a
    cy /= 3 * a
    centroid = (math.degrees(cy), math.degrees(cx / math.cos(lat0)))
    cb = _bearing(pad, centroid)
    far = sorted(((_dist_km(pad, p), _bearing(pad, p)) for p in pts), reverse=True)
    # 取远离发射场的外缘顶点，代表危险区延伸方向
    maxd = far[0][0]
    bs = sorted(b for d, b in far if d >= max(30, 0.75 * maxd))
    if not bs:
        bs = sorted(b for d, b in far[:max(6, len(far) // 3)])
    bmin, bmax = bs[0], bs[-1]
    if bmax - bmin > 180:
        bs = [b + 360 if b < 90 else b for b in bs]
        bmin, bmax = min(bs), max(bs)
    return {
        "bearing": round(cb, 1),
        "compass": compass(cb),
        "span": [round(bmin, 1), round(bmax, 1)],
        "max_km": round(max(d for d, p in far), 1),
        "centroid": [round(centroid[0], 4), round(centroid[1], 4)],
    }


def parse_tfr_text(text):
    import re
    def times(key):
        m = re.search(rf"{key} Date and Time\s*:\s*([A-Z][a-z]+)\s+(\d{{1,2}}),\s*(\d{{4}})\s*at\s*(\d{{2}})(\d{{2}})\s*UTC", text)
        if not m:
            return None
        return dt.datetime(int(m.group(3)), MONTHS[m.group(1)], int(m.group(2)),
                           int(m.group(4)), int(m.group(5)), tzinfo=dt.timezone.utc)
    begin, end = times("Beginning"), times("Ending")
    pat = re.compile(r"(\d{1,3})º(\d{1,2})'(\d{1,2})\"([NS])\s+(\d{1,3})º(\d{1,2})'(\d{1,2})\"([EW])")
    pts, seen = [], set()
    for m in pat.finditer(text):
        la = float(m.group(1)) + float(m.group(2)) / 60 + float(m.group(3)) / 3600
        if m.group(4) == "S":
            la = -la
        lo = float(m.group(5)) + float(m.group(6)) / 60 + float(m.group(7)) / 3600
        if m.group(8) == "W":
            lo = -lo
        p = (round(la, 5), round(lo, 5))
        if p not in seen:
            seen.add(p)
            pts.append(p)
    return begin, end, pts


def fetch_tfr_text(notam_id, cache_path="faa_tfr_texts.json"):
    import urllib.parse
    cache = {}
    if os.path.exists(cache_path):
        try:
            cache = json.load(open(cache_path, encoding="utf-8"))
        except Exception:
            cache = {}
    if notam_id in cache:
        return cache[notam_id]
    url = ("https://tfr.faa.gov/tfrapi/getWebText?notamId="
           + urllib.parse.quote(notam_id, safe=""))
    req = urllib.request.Request(url, headers={"User-Agent": UA})
    data = json.load(urllib.request.urlopen(req, timeout=60))
    raw = data[0]["text"]
    import html
    import re
    plain = html.unescape(re.sub(r"<[^>]+>", " ", raw))
    plain = re.sub(r"[ \t\r]+", " ", plain)
    cache[notam_id] = plain
    json.dump(cache, open(cache_path, "w", encoding="utf-8"), ensure_ascii=False)
    return plain


# ---------------------------------------------------------------- 本地 NOTAM
def load_local_notams(path="local_notams.json"):
    """手动补充的 NOTAM 危险区（FAA 之外，按 UTC 窗口匹配）。"""
    if not os.path.isabs(path):
        path = os.path.join(os.path.dirname(os.path.abspath(__file__)), path)
    try:
        with open(path, encoding="utf-8") as f:
            rows = json.load(f)
    except (OSError, ValueError):
        return []
    for r in rows:
        try:
            r["_begin"] = dt.datetime.strptime(r["start"], "%Y-%m-%d %H:%M").replace(tzinfo=dt.timezone.utc)
            r["_end"] = dt.datetime.strptime(r["end"], "%Y-%m-%d %H:%M").replace(tzinfo=dt.timezone.utc)
        except (KeyError, ValueError):
            continue
    out = []
    for r in rows:
        if not (r.get("_begin") and r.get("_end")):
            continue
        polys = r.get("polygons") or ([r["polygon"]] if r.get("polygon") else [])
        polys = [p for p in polys if len(p) >= 3]
        if not polys:
            continue
        r["polygons"] = polys
        r["polygon"] = polys[0]
        out.append(r)
    return out


def match_local_notam(net, pad):
    """按时间窗口与危险区方位生成方向；没有匹配返回 None。"""
    for n in load_local_notams():
        if not (n["_begin"] - dt.timedelta(minutes=5) <= net <= n["_end"] + dt.timedelta(minutes=5)):
            continue
        polys = n.get("polygons") or [n["polygon"]]
        # 只匹配本场次附近的危险区，避免跨发射场误配
        if min(_dist_km(pad, p) for p in polys[0]) > 1000:
            continue
        st = polygon_stats(pad, polys[0])
        if not st:
            continue
        return {
            "source": "LOCAL NOTAM",
            "bearing": st["bearing"], "compass": st["compass"],
            "span": st["span"], "max_km": st["max_km"],
            "confidence": "高",
            "notams": [n["id"]],
            "polygons": polys,
            "note": f"{n['id']} 危险区质心方位（{n['fir']}）",
            "window": {"utc": f"{n['_begin']:%H:%M}–{n['_end']:%H:%M}Z",
                       "start": n["start"], "end": n["end"]},
        }
    return None


# ---------------------------------------------------------------- notam-whisper
NW_URL = "https://lzq1206.github.io/notam-whisper/notams.csv"
NW_CACHE = "notam_whisper.csv"
NW_QCODES = {"QRDCA", "QRALW", "QWMLW", "QRTCA", "QXXXX"}
NW_KW = None


def fetch_nw(refresh=False):
    path = NW_CACHE
    if os.path.exists(path) and not refresh:
        return open(path, encoding="utf-8-sig").read()
    req = urllib.request.Request(NW_URL, headers={"User-Agent": UA})
    txt = urllib.request.urlopen(req, timeout=90).read().decode("utf-8-sig", errors="replace")
    with open(path, "w", encoding="utf-8") as f:
        f.write(txt)
    return txt


def parse_nw(txt):
    """解析 notam-whisper 的 notams.csv，仅保留与发射/危险区相关的条目。"""
    import csv
    import io
    import re
    kw = re.compile(r"(ROCKET|LAUNCH|DEBRIS|SPACE|UNBURNED|FALLING|SPLASHDOWN)", re.I)
    out = []
    for r in csv.DictReader(io.StringIO(txt)):
        q = (r.get("qcode") or "").strip()
        raw = r.get("raw") or ""
        if q not in NW_QCODES and not kw.search(raw):
            continue
        try:
            f = dt.datetime.fromisoformat((r.get("from_utc") or "").replace("Z", "+00:00"))
        except Exception:
            continue
        to = None
        if r.get("to_utc"):
            try:
                to = dt.datetime.fromisoformat(r["to_utc"].replace("Z", "+00:00"))
            except Exception:
                to = None
        try:
            lat, lon = float(r["lat"]), float(r["lon"])
        except Exception:
            continue
        poly = []
        try:
            if r.get("polygon"):
                poly = json.loads(r["polygon"])
        except Exception:
            poly = []
        rings = _polygon_rings(poly)
        out.append({
            "id": r.get("notam_id", ""), "country": r.get("country", ""),
            "q": q, "raw": raw, "from": f, "to": to,
            "lat": lat, "lon": lon, "poly": poly, "rings": rings,
            "radius": r.get("radius_nm") or "",
        })
    return out


def _polygon_rings(poly):
    """统一多环：[[lat,lon],...] 或 [[[lat,lon],...],...]。"""
    if not isinstance(poly, list) or not poly:
        return []
    first = poly[0]
    if (isinstance(first, list) and first
            and isinstance(first[0], (int, float))):
        return [poly]
    return [ring for ring in poly
            if isinstance(ring, list) and len(ring) >= 3]


# ------------------------------------------------ 参考站全球 NOTAM（补充 notam-whisper）
# 数据来自公开的 joey0609/notams 站点快照，覆盖中国周边 FIR 的航天活动通告；
# notam-whisper 的 CSV 条目较少，缺的中国发射多由这里补齐。
REF_NOTAM_URL = "https://joey0609.github.io/notams/data_dict.json"
REF_NOTAM_CACHE = "ref_notams.json"
_REF_MONTHS = {m: i for i, m in enumerate(
    ["JAN", "FEB", "MAR", "APR", "MAY", "JUN",
     "JUL", "AUG", "SEP", "OCT", "NOV", "DEC"], 1)}


def _ref_time(s):
    """'11 DEC 02:00 2026 UNTIL 15 DEC 06:00 2026' -> (from, to)。"""
    import re
    m = re.search(r"(\d{1,2})\s+([A-Z]{3})\s+(\d{2}):(\d{2})\s+(\d{4})\s+UNTIL\s+"
                  r"(\d{1,2})\s+([A-Z]{3})\s+(\d{2}):(\d{2})\s+(\d{4})", s or "")
    if not m:
        return None, None
    try:
        f = dt.datetime(int(m.group(5)), _REF_MONTHS[m.group(2)], int(m.group(1)),
                        int(m.group(3)), int(m.group(4)), tzinfo=dt.timezone.utc)
        t = dt.datetime(int(m.group(10)), _REF_MONTHS[m.group(7)], int(m.group(6)),
                        int(m.group(8)), int(m.group(9)), tzinfo=dt.timezone.utc)
        return f, t
    except (KeyError, ValueError):
        return None, None


def _ref_point(tok):
    """N142200E1104300 / S0652E15253 -> (lat, lon)。"""
    import re
    m = re.match(r"([NS])(\d{2,6})([EW])(\d{3,7})$", tok or "")
    if not m:
        return None

    def conv(digits, deg_len):
        if len(digits) <= deg_len:
            return float(digits)
        rest = digits[deg_len:]
        if len(rest) == 2:
            return float(digits[:deg_len]) + float(rest) / 60.0
        if len(rest) == 4:
            return (float(digits[:deg_len]) + float(rest[:2]) / 60.0
                    + float(rest[2:]) / 3600.0)
        return float(digits[:deg_len])

    la = conv(m.group(2), 2)
    lo = conv(m.group(4), 3)
    return (-la if m.group(1) == "S" else la, -lo if m.group(3) == "W" else lo)


def _ref_geom(s):
    """'PATH|M=N142200E1104300|L=...|Z' -> [[lat, lon], ...]。"""
    pts = []
    for tok in (s or "").split("|"):
        if tok[:2] in ("M=", "L="):
            p = _ref_point(tok[2:])
            if p:
                pts.append([round(p[0], 5), round(p[1], 5)])
    return pts


def fetch_ref_notams(refresh=False):
    """抓取参考站全球 NOTAM 快照，转成与 notam-whisper 相同的行结构。"""
    import re
    data = None
    if os.path.exists(REF_NOTAM_CACHE) and not refresh:
        try:
            data = json.load(open(REF_NOTAM_CACHE, encoding="utf-8"))
        except (OSError, ValueError):
            data = None
    if data is None:
        try:
            req = urllib.request.Request(REF_NOTAM_URL, headers={"User-Agent": UA})
            data = json.load(urllib.request.urlopen(req, timeout=45))
            with open(REF_NOTAM_CACHE, "w", encoding="utf-8") as fh:
                json.dump(data, fh, ensure_ascii=False)
        except Exception:
            if not os.path.exists(REF_NOTAM_CACHE):
                return []
            try:
                data = json.load(open(REF_NOTAM_CACHE, encoding="utf-8"))
            except (OSError, ValueError):
                return []

    F = (data or {}).get("FOCUSED_NOTAM_DATA") or {}

    def col(name):
        v = F.get(name)
        return v if isinstance(v, list) else []

    out = []
    for i, cid in enumerate(col("CODE")):
        if not cid:
            continue
        times = col("TIME")
        f, to = _ref_time(times[i] if i < len(times) else "")
        if not f:
            continue
        raw = (col("RAWMESSAGE")[i] if i < len(col("RAWMESSAGE")) else "") or ""
        geo = col("GEOMETRY")
        poly = _ref_geom(geo[i] if i < len(geo) else "")
        if len(poly) < 3:
            continue
        firs = col("FIR")
        clat = sum(p[0] for p in poly) / len(poly)
        clon = sum(p[1] for p in poly) / len(poly)
        # D) 项里的每日窗口，如 “DAILY 0200-0600”
        daily = ""
        md = re.search(r"D\)\s*([^\n]*)", raw)
        if md and re.search(r"\d{4}\s*-\s*\d{4}", md.group(1)):
            daily = md.group(1).strip()
        out.append({
            "id": cid, "country": firs[i] if i < len(firs) else "",
            "q": "", "raw": raw, "from": f, "to": to,
            "lat": clat, "lon": clon, "poly": poly,
            "rings": [poly], "radius": "", "daily": daily,
        })
    return out


def _is_launch_notam(n):
    """只保留与航天发射/残骸相关的通告。"""
    import re
    raw = n.get("raw") or ""
    if n.get("q") and n["q"] in NW_QCODES:
        return True
    return re.search(r"AEROSPACE|SPACE ACTIVITY|SPACE DEBRIS|UNBURNED DEBRIS|"
                     r"ROCKET|LAUNCH VEHICLE|MISSILE", raw, re.I) is not None


# 人工校正：落区在数千公里外的上面级/残骸区，最近发射场启发式会误判，
# 按已知任务归属覆盖（坐标为对应发射场工位）。
NOTAM_SITE_OVERRIDES = {
    "A4747/26": (38.863128, 111.589567,
                 "Taiyuan Satellite Launch Center, People's Republic of China"),
    "D3775/26": (40.960482, 100.298059,
                 "Jiuquan Satellite Launch Center, People's Republic of China"),
    "P6086/26": (40.960482, 100.298059,
                 "Jiuquan Satellite Launch Center, People's Republic of China"),
}


def _site_from_zone(n, ll2_rows):
    """按落区质心反推最近的发射场（80–3000 km），用于 LL2 未收录的 NOTAM 活动。"""
    import re
    pts = _ring_points(n.get("rings") or [])
    if len(pts) < 3:
        return None
    clat = sum(p[0] for p in pts) / len(pts)
    clon = sum(p[1] for p in pts) / len(pts)
    ov = NOTAM_SITE_OVERRIDES.get(n.get("id"))
    if ov:
        lat, lon, site = ov
        return {"site": site, "lat": lat, "lon": lon,
                "tz": ZoneInfo("Asia/Shanghai"), "override": True,
                "d": round(_dist_km((lat, lon), (clat, clon)), 1)}
    raw = n.get("raw") or ""
    explicit = re.search(r"AEROSPACE|SPACE ACTIVITY|LAUNCH VEHICLE|ROCKET",
                         raw, re.I) is not None
    # 海上发射点常不在当次 LL2 快照里，固定补充已知的东方航天港海域位置
    cands = [{"site": r["site"], "lat": r["lat"], "lon": r["lon"], "tz": r["tz"]}
             for r in ll2_rows
             if r.get("lat") is not None and r.get("lon") is not None]
    for la, lo in ((31.2, 123.7), (21.133333, 112.683333)):
        cands.append({"site": "Haiyang Oriental Spaceport", "lat": la, "lon": lo,
                      "tz": ZoneInfo("Asia/Shanghai")})
    best, seen = None, set()
    for r in cands:
        # 排除 LL2 中的占位/错误坐标（如 Sea Launch 的海上平台被标在黄海）
        if re.search(r"Sea Launch|ADD Offshore|Unknown launch location",
                     (r.get("site") or ""), re.I):
            continue
        key = (round(r["lat"], 2), round(r["lon"], 2))
        if key in seen:
            continue
        seen.add(key)
        d = _dist_km((r["lat"], r["lon"]), (clat, clon))
        # 近场落区（一级）≤900 km 直接采信；远场必须明确是航天活动且 ≤1200 km，
        # 避免把残骸再入或境外活动误判成某个发射场的任务
        if d < 80 or d > (1200 if explicit else 900):
            continue
        # 向西发射不合常理（如种子岛→黄海），排除此类几何反推
        if 200 < _bearing((r["lat"], r["lon"]), (clat, clon)) < 340:
            continue
        if best is None or d < best["d"]:
            best = {"site": r["site"], "lat": r["lat"], "lon": r["lon"],
                    "tz": r["tz"], "d": d}
    return best


COMPASS8 = ["北", "东北", "东", "东南", "南", "西南", "西", "西北"]


def compass8(b):
    return COMPASS8[int((b + 22.5) // 45) % 8]


# ---- notam-whisper 匹配算法移植（参考 lzq1206/notam-whisper 的 index.html）----
# 严格层：时间表 D) 校验、近场警告、矩形射向几何、双区走廊配对；
# 未通过时回退到“时间 + 方位聚类”的近似层，并降级置信度。
LOCAL_LAUNCH_WARNING_DISTANCE_KM = 120.0
_FAMILIES = ["LONG MARCH", "GSLV", "PSLV", "LVM", "FALCON", "ELECTRON", "KSLV",
             "ARIANE", "VULCAN", "STARSHIP", "SOYUZ", "ATLAS", "CERES",
             "KUAIZHOU", "H3"]
_GENERIC_PROVIDERS = [
    ("SPACEX", "spacex"), ("ROCKET LAB", "rocket-lab"), ("CAS SPACE", "cas-space"),
    ("EXPEACE", "expace"), ("ARIANESPACE", "ariane"), ("MITSUBISHI", "mhi"),
    ("SPACE ONE", "space-one"), ("BLUE ORIGIN", "blue-origin"),
    ("ISRO", "isro"), ("UNITED LAUNCH", "ula"), ("ULA", "ula"),
    ("CHINA AEROSPACE", "casc"), ("CASC", "casc"),
]
_MONTH3 = {m: i for i, m in enumerate(
    ("JAN", "FEB", "MAR", "APR", "MAY", "JUN", "JUL", "AUG", "SEP", "OCT", "NOV", "DEC"), 1)}


def _launch_view(r):
    """把 LL2 行转换为匹配算法需要的发射视图。"""
    ws = we = r["net"]
    win = r.get("window") or []
    if len(win) >= 2:
        ws, we = win[0], win[1]
    return {
        "lat": float(r["lat"]), "lon": float(r["lon"]),
        "ts": r["net"], "ws": ws, "we": we,
        "vehicle": r.get("rocket") or "",
        "mission": r.get("mission") or "",
        "name": r.get("name") or "",
        "provider": r.get("provider") or "",
    }


def _row_rings(n):
    rings = n.get("rings")
    if rings:
        return rings
    return _polygon_rings(n.get("poly") or [])


def _rect_corners(n):
    for ring in _row_rings(n):
        pts = [(float(p[0]), float(p[1])) for p in ring if len(p) >= 2]
        if len(pts) == 5 and pts[0] == pts[4]:
            pts = pts[:4]
        if len(pts) == 4:
            return pts
    return None


def _window_matches(n, L):
    f, to = n["from"], (n.get("to") or n["from"])
    tol = dt.timedelta(minutes=30)
    if L["we"] >= L["ws"] and f <= L["we"] + tol and to >= L["ws"] - tol:
        return True
    return f - tol <= L["ts"] <= to + tol


def _schedule_text(n):
    m = re.search(r"\bD\)\s*(.*?)(?=\s+E\)|$)", n.get("raw") or "", re.S | re.I)
    if not m:
        return None
    return re.sub(r"\s+", " ", m.group(1)).strip().upper()


def _schedule_time_ranges(n):
    sched = _schedule_text(n)
    if not sched:
        return []
    ranges = []
    for m in re.finditer(r"(?:^|[^0-9])(\d{4})Z?\s*(?:TO|-|/)\s*(\d{4})Z?(?=$|[^0-9])", sched):
        a, b = int(m.group(1)), int(m.group(2))
        if a <= 2359 and b <= 2359 and a % 100 < 60 and b % 100 < 60:
            ranges.append((a, b))
    return ranges


def _schedule_allows(n, L):
    sched = _schedule_text(n)
    if sched is None:
        return True
    launch = L["ts"]
    m = re.search(r"DAILY\s+(\d{1,2})\s+([A-Z]{3})\s+THRU\s+(\d{1,2})\s+([A-Z]{3})", sched)
    m2 = None if m else re.search(r"DAILY\s+(\d{1,2})\s+THRU\s+(\d{1,2})\s+([A-Z]{3})", sched)
    if m:
        d1, mo1 = int(m.group(1)), _MONTH3.get(m.group(2), 1)
        d2, mo2 = int(m.group(3)), _MONTH3.get(m.group(4), 1)
    elif m2:
        d1, mo1 = int(m2.group(1)), _MONTH3.get(m2.group(3), 1)
        d2, mo2 = int(m2.group(2)), _MONTH3.get(m2.group(3), 1)
    else:
        d1 = None
    if d1 is not None:
        try:
            start = dt.date(launch.year, mo1, d1)
            end = dt.date(launch.year + (1 if mo2 < mo1 else 0), mo2, d2)
        except ValueError:
            return False
        if not (start <= launch.date() <= end):
            return False
    ranges = _schedule_time_ranges(n)
    if not ranges:
        return True
    t = launch.hour * 100 + launch.minute
    for a, b in ranges:
        if (a <= t <= b) if a <= b else (t >= a or t <= b):
            return True
    return False


def _time_matches(n, L):
    f, to = n["from"], (n.get("to") or n["from"])
    tol = dt.timedelta(minutes=30)
    if f - tol <= L["ts"] <= to + tol:
        if (to - f).total_seconds() > 6 * 3600:
            return _schedule_allows(n, L) and bool(_assoc_class(n, L))
        return True
    raw = (n.get("raw") or "").upper()
    provider = (L.get("provider") or "").upper()
    if not ("ROCKET LAB" in provider and "ROCKET LAB" in raw
            and re.search(r"ROCKET\s+DEBRIS\s+RETURN", raw)):
        return False
    dur = (to - f).total_seconds()
    if dur <= 0 or dur > 6 * 3600:
        return False
    mid = f + (to - f) / 2
    return abs((mid - L["ts"]).total_seconds()) <= 36 * 3600


def _near_pad(n, L):
    d = _dist_km((n["lat"], n["lon"]), (L["lat"], L["lon"]))
    if d > LOCAL_LAUNCH_WARNING_DISTANCE_KM:
        return False
    raw = (n.get("raw") or "").upper()
    provider = (L.get("provider") or "").upper()
    if not ("ROCKET LAB" in provider and "ROCKET LAB" in raw
            and re.search(r"ROCKET\s+LAUNCH", raw)):
        return False
    f, to = n["from"], (n.get("to") or n["from"])
    dur = (to - f).total_seconds()
    if dur <= 0 or dur > 6 * 3600:
        return False
    if _window_matches(n, L):
        return True
    mid = f + (to - f) / 2
    refs = [L["ts"]]
    if L["we"] > L["ws"]:
        refs.append(L["ws"] + (L["we"] - L["ws"]) / 2)
    return any(abs((mid - r).total_seconds()) <= 36 * 3600 for r in refs)


def _is_kinetica(n, L):
    text = " ".join((L["vehicle"], L["mission"], L["name"])).upper()
    provider = (L["provider"] or "").upper()
    return ("CAS SPACE" in provider and "KINETICA 1" in text
            and (n.get("q") or "").upper() in ("QRALW", "QWMLW"))


def _kinetica_window_matches(n, L):
    f, to = n["from"], (n.get("to") or n["from"])
    lt, ws, we = L["ts"], L["ws"], L["we"]
    if to <= f or we <= ws or (to - f).total_seconds() > 90 * 60:
        return False
    if not (f <= lt <= to):
        return False
    if abs((f - ws).total_seconds()) > 5 * 60 or not (to >= we):
        return False
    if (to - we).total_seconds() > 30 * 60:
        return False
    overlap = (min(to, we) - max(f, ws)).total_seconds()
    return overlap >= (we - ws).total_seconds() * 0.75 and _schedule_allows(n, L)


def _rect_geometry(n, L):
    """危险区须为沿射向背离发射台的窄长矩形。"""
    q = (n.get("q") or "").upper()
    raw = (n.get("raw") or "").upper()
    vehicle = (L["vehicle"] or "").upper()
    provider = (L["provider"] or "").upper()
    is_lm = "LONG MARCH" in vehicle and ("CHINA AEROSPACE" in provider or "CASC" in provider)
    is_fall = (q == "QWMLW" and "AEROSPACE FLT ACT" in raw
               and "FALL AREA OF UNBURNED DEBRIS" in raw
               and ("CONDUCTED BY CHINA" in raw or "CHINA AEROSPACE" in raw)
               and is_lm)
    is_kin = _is_kinetica(n, L)
    is_flex = is_lm and (q == "QRDCA" or is_fall)
    if q != "QRDCA" and not is_fall and not is_kin:
        return False
    corners = _rect_corners(n)
    if not corners:
        return False

    clat = sum(p[0] for p in corners) / 4
    clon = sum(p[1] for p in corners) / 4
    km_deg = 111.195
    lon_scale = math.cos(math.radians(clat))
    if lon_scale < 0.2:
        return False

    def to_local(p):
        return ((p[1] - clon) * km_deg * lon_scale, (p[0] - clat) * km_deg)

    pts = [to_local(p) for p in corners]
    edges = [(pts[(i + 1) % 4][0] - pts[i][0], pts[(i + 1) % 4][1] - pts[i][1])
             for i in range(4)]
    lengths = [math.hypot(e[0], e[1]) for e in edges]
    if any(l < 5 for l in lengths):
        return False

    def dot(a, b):
        return a[0] * b[0] + a[1] * b[1]

    for i in range(4):
        j = (i + 1) % 4
        if abs(dot(edges[i], edges[j]) / (lengths[i] * lengths[j])) > 0.25:
            return False
    pair_a = (lengths[0] + lengths[2]) / 2
    pair_b = (lengths[1] + lengths[3]) / 2
    long_idx = 0 if pair_a >= pair_b else 1
    long_len = max(pair_a, pair_b)
    short_len = min(pair_a, pair_b)
    min_ratio = 1 if is_flex else 1.5
    max_long = 500 if is_kin else 150
    if (long_len / short_len < min_ratio or long_len > max_long or short_len > 100
            or max(lengths[0], lengths[2]) / min(lengths[0], lengths[2]) > 1.3
            or max(lengths[1], lengths[3]) / min(lengths[1], lengths[3]) > 1.3):
        return False

    pad = (L["lat"], L["lon"])
    if is_kin:
        center = (clat, clon)
        dist = _dist_km(center, pad)
        if dist < 500 or dist > 8500:
            return False
        arrival = (_bearing(center, pad) + 180) % 360

        def mid(p, q2):
            la1, lo1 = map(math.radians, p)
            la2, lo2 = map(math.radians, q2)
            bx = math.cos(la2) * math.cos(lo2 - lo1)
            by = math.cos(la2) * math.sin(lo2 - lo1)
            la = math.atan2(math.sin(la1) + math.sin(la2),
                            math.hypot(math.cos(la1) + bx, by))
            lo = lo1 + math.atan2(by, math.cos(la1) + bx)
            return (math.degrees(la), math.degrees(lo))

        def angle_diff(a, b):
            diff = abs(((a - b + 540) % 360) - 180)
            return min(diff, 180 - diff)

        for idx in ((long_idx + 1) % 4, (long_idx + 3) % 4):
            axis = _bearing(center, mid(corners[idx], corners[(idx + 1) % 4]))
            if angle_diff(axis, arrival) <= 6:
                return True
        return False

    launch_pt = to_local(pad)
    dist = math.hypot(*launch_pt)
    candidates = [0, 1, 2, 3] if (is_flex and long_len / short_len < 1.5) else [long_idx, long_idx + 2]
    axes = []
    for idx in candidates:
        axis = edges[idx]
        alen = math.hypot(*axis)
        if alen < 1:
            continue
        axes.append({
            "along": abs(dot(launch_pt, axis) / alen),
            "cross": abs(launch_pt[0] * axis[1] - launch_pt[1] * axis[0]) / alen,
        })
    if not axes:
        return False
    best = min(axes, key=lambda a: a["cross"])
    max_dist = 1800 if is_flex else 600
    maneuver = min(10 if is_flex else 6, max(3, 2 + dist / 400))
    max_cross = min(180 if is_flex else 60,
                    max(15, dist * math.tan(math.radians(maneuver))))
    return dist <= max_dist and best["along"] > long_len / 2 and best["cross"] <= max_cross


def _rect_points(n, L):
    q = (n.get("q") or "").upper()
    raw = (n.get("raw") or "").upper()
    vehicle = (L["vehicle"] or "").upper()
    provider = (L["provider"] or "").upper()
    is_kin = _is_kinetica(n, L)
    if is_kin:
        return _kinetica_window_matches(n, L) and _rect_geometry(n, L)
    is_lm = "LONG MARCH" in vehicle and ("CHINA AEROSPACE" in provider or "CASC" in provider)
    is_fall = (q == "QWMLW" and "AEROSPACE FLT ACT" in raw
               and "FALL AREA OF UNBURNED DEBRIS" in raw
               and ("CONDUCTED BY CHINA" in raw or "CHINA AEROSPACE" in raw)
               and is_lm)
    if q != "QRDCA" and not is_fall:
        return False
    f, to = n["from"], (n.get("to") or n["from"])
    if (to - f).total_seconds() > 90 * 60 or (L["we"] - L["ws"]).total_seconds() > 90 * 60:
        return False
    if abs((f - L["ws"]).total_seconds()) > 2 * 60 or abs((to - L["we"]).total_seconds()) > 2 * 60:
        return False
    return _rect_geometry(n, L)


def _region_centers(n):
    out = []
    for ring in _row_rings(n):
        pts = [(float(p[0]), float(p[1])) for p in ring
               if len(p) >= 2 and all(isinstance(v, (int, float)) for v in p[:2])]
        if len(pts) < 3:
            continue
        lat = sum(p[0] for p in pts) / len(pts)
        sx = sum(math.cos(math.radians(p[1])) for p in pts)
        sy = sum(math.sin(math.radians(p[1])) for p in pts)
        lon = math.degrees(math.atan2(sy, sx)) if abs(sx) + abs(sy) > 1e-9 else pts[0][1]
        out.append({"lat": lat, "lon": lon, "ring": ring})
    return out


def _family_name(n, L):
    raw = re.sub(r"[^A-Z0-9]+", " ", (n.get("raw") or "").upper()).strip()
    if not (re.search(r"\bROCKET\s+LAUNCH\b", raw) or "WILL BE LAUNCHED" in raw):
        return ""
    text = re.sub(r"[^A-Z0-9]+", " ",
                  " ".join((L["vehicle"], L["mission"], L["name"])).upper()).strip()
    for fam in _FAMILIES:
        pat = r"(?:^|\s)" + r"\s+".join(re.escape(w) for w in fam.split()) + r"(?:\s|$)"
        if re.search(pat, raw) and re.search(pat, text):
            return fam
    return ""


def _assoc_class(n, L):
    q = (n.get("q") or "").upper()
    raw = (n.get("raw") or "").upper()
    text = " ".join((L["vehicle"], L["mission"], L["name"])).upper()
    provider = (L["provider"] or "").upper()
    if _is_kinetica(n, L):
        return "china-kinetica-debris"
    is_lm = "LONG MARCH" in text and ("CHINA AEROSPACE" in provider or "CASC" in provider)
    if (q == "QWMLW" and is_lm and "AEROSPACE FLT ACT" in raw
            and "FALL AREA OF UNBURNED DEBRIS" in raw
            and ("CONDUCTED BY CHINA" in raw or "CHINA AEROSPACE" in raw)):
        return "china-long-march-debris"
    if "ROCKET LAB" in provider and "ROCKET LAB" in raw and re.search(r"ROCKET\s+DEBRIS\s+RETURN", raw):
        return "rocket-lab-debris-return"
    fam = _family_name(n, L)
    if fam and q in ("QRDCA", "QWMLW", "QXXXX"):
        return "explicit-launch:" + fam
    if re.search(r"(ROCKET|LAUNCH|DEBRIS|REENTRY|STAGE|SPACE|EXCLUSION|FALL\s+AREA)", raw):
        for needle, cls in _GENERIC_PROVIDERS:
            if needle in raw and needle in provider:
                return "provider:" + cls
    return ""


def _corridor_pair(L, a, b):
    km_deg = 111.195
    scale = math.cos(math.radians(L["lat"]))
    ax = (a["lon"] - L["lon"]) * km_deg * scale
    ay = (a["lat"] - L["lat"]) * km_deg
    bx = (b["lon"] - L["lon"]) * km_deg * scale
    by = (b["lat"] - L["lat"]) * km_deg
    dx, dy = bx - ax, by - ay
    seg = math.hypot(dx, dy)
    if seg < 80 or seg > 4500:
        return False
    da, db = math.hypot(ax, ay), math.hypot(bx, by)
    if not da or not db:
        return False
    if (ax * bx + ay * by) / (da * db) < math.cos(math.pi / 4):
        return False
    proj = -(ax * dx + ay * dy) / (seg * seg)
    cross = abs(ax * dy - ay * dx) / seg
    beyond = -proj * seg if proj < 0 else (proj - 1) * seg if proj > 1 else 0
    allowed = min(220, max(80, seg * 0.10))
    return cross <= allowed and beyond <= 1300


def _pair_evidence(L, a, b):
    ca, cb = _assoc_class(a, L), _assoc_class(b, L)
    if not ca and not cb:
        return _unclassified_pair_evidence(L, a, b)
    if not ca or ca != cb:
        return False
    fa, fb = a["from"], b["from"]
    ta, tb = (a.get("to") or fa), (b.get("to") or fb)
    if abs((fa - fb).total_seconds()) > 6 * 3600 or abs((ta - tb).total_seconds()) > 6 * 3600:
        return False
    sa, sb = _schedule_time_ranges(a), _schedule_time_ranges(b)
    if len(sa) != len(sb):
        return False
    if not sa:
        return ((ta - fa).total_seconds() <= 6 * 3600 and (tb - fb).total_seconds() <= 6 * 3600)
    if not _schedule_allows(a, L) or not _schedule_allows(b, L):
        return False

    def mins(v):
        return (v // 100) * 60 + v % 100

    def clock(a1, b1):
        diff = abs(mins(a1) - mins(b1))
        return min(diff, 1440 - diff)

    return any(clock(x[0], y[0]) <= 90 and clock(x[1], y[1]) <= 90
               for x in sa for y in sb)


def _unclassified_pair_evidence(L, a, b):
    if (a.get("q") or "").upper() != "QRDCA" or (b.get("q") or "").upper() != "QRDCA":
        return False

    def source(n):
        m = re.search(r"\bSOURCE:\s*([A-Z0-9_-]+)", n.get("raw") or "", re.I)
        return m.group(1).upper() if m else ""

    src = source(a)
    if not src or src != source(b):
        return False
    ws, we, lt = L["ws"], L["we"], L["ts"]
    if we <= ws:
        return False
    for n in (a, b):
        f, to = n["from"], (n.get("to") or n["from"])
        dur = (to - f).total_seconds()
        overlap = (min(to, we) - max(f, ws)).total_seconds()
        if (dur <= 0 or dur > 90 * 60
                or abs((f - ws).total_seconds()) > 10 * 60
                or abs((to - we).total_seconds()) > 10 * 60
                or not (f <= lt <= to)
                or overlap < min(dur, (we - ws).total_seconds()) * 0.5):
            return False
        if not (_schedule_allows(n, L) and _rect_geometry(n, L)):
            return False
    return True


def _multi_region_corridor(n, L):
    if not _family_name(n, L):
        return False
    regions = _region_centers(n)
    if len(regions) < 2:
        return False
    for i in range(len(regions)):
        for j in range(i + 1, len(regions)):
            if _corridor_pair(L, regions[i], regions[j]):
                return True
    return False


def _direction_targets(n, L):
    if not _multi_region_corridor(n, L):
        return [{"lat": n["lat"], "lon": n["lon"], "id": n["id"], "n": n, "ring": None}]
    return [{"lat": r["lat"], "lon": r["lon"], "id": n["id"], "n": n, "ring": r["ring"]}
            for r in _region_centers(n)]


def _related_warnings(L, rows):
    def valid(n):
        return (isinstance(n.get("lat"), float) and isinstance(n.get("lon"), float))

    time_matched = [n for n in rows
                    if valid(n) and (_time_matches(n, L) or _near_pad(n, L))
                    and _schedule_allows(n, L)]
    related = {id(n) for n in time_matched
               if _near_pad(n, L) or _rect_points(n, L) or _multi_region_corridor(n, L)}
    for i in range(len(time_matched)):
        for j in range(i + 1, len(time_matched)):
            a, b = time_matched[i], time_matched[j]
            if (_pair_evidence(L, a, b)
                    and _corridor_pair(L, {"lat": a["lat"], "lon": a["lon"]},
                                       {"lat": b["lat"], "lon": b["lon"]})):
                related.add(id(a))
                related.add(id(b))
    # 同窗口且与已知落区同向的远场航天活动区（QXXXX / AEROSPACE FLIGHT ACTIVITY）
    # 通常是上面级或残骸走廊，一并纳入，避免只画近场两区。
    if related:
        pad = (L["lat"], L["lon"])
        base = min((n for n in time_matched if id(n) in related),
                   key=lambda n: _dist_km(pad, (n["lat"], n["lon"])))
        base_b = _bearing(pad, (base["lat"], base["lon"]))
        for n in time_matched:
            if id(n) in related:
                continue
            d = _dist_km(pad, (n["lat"], n["lon"]))
            if not (120 < d <= 4500):
                continue
            if not re.search(r"AEROSPACE|SPACE ACTIVITY|LAUNCH VEHICLE|ROCKET",
                             n.get("raw") or "", re.I):
                continue
            b = _bearing(pad, (n["lat"], n["lon"]))
            if abs(((b - base_b + 540) % 360) - 180) <= 10:
                related.add(id(n))
    return [n for n in rows if id(n) in related]


def _ring_points(rings):
    return [(float(p[0]), float(p[1])) for ring in rings for p in ring if len(p) >= 2]


def _strict_direction(L, nw_rows):
    related = _related_warnings(L, nw_rows)
    if not related:
        return None
    targets, multi = [], False
    for n in related:
        if _near_pad(n, L):
            continue
        if _multi_region_corridor(n, L):
            multi = True
        targets.extend(_direction_targets(n, L))
    uniq, seen = [], set()
    for t in targets:
        key = (t["id"], round(t["lat"], 4), round(t["lon"], 4))
        if key in seen:
            continue
        seen.add(key)
        t["_d"] = _dist_km((L["lat"], L["lon"]), (t["lat"], t["lon"]))
        uniq.append(t)
    if not uniq:
        return None
    uniq.sort(key=lambda t: t["_d"])
    bearing = _bearing((L["lat"], L["lon"]), (uniq[0]["lat"], uniq[0]["lon"]))
    polygons = []
    for t in uniq:
        if t.get("ring"):
            polygons.append(t["ring"])
        else:
            polygons.extend(_row_rings(t["n"]))
    stats = None
    pts = _ring_points(polygons)
    if len(pts) >= 3:
        stats = polygon_stats((L["lat"], L["lon"]), pts)
    max_km = round(max([t["_d"] for t in uniq] or [0]), 1)
    if stats and stats.get("max_km"):
        max_km = max(max_km, stats["max_km"])
    conf = "高" if (len(uniq) >= 2 or multi or any(_is_kinetica(t["n"], L) for t in uniq)) else "中"
    kind = ("残骸区链" if len(uniq) >= 2 else
            ("多区走廊" if multi else "单危险区"))
    ids = list(dict.fromkeys(t["id"] for t in uniq))
    return {
        "source": "GLOBAL NOTAM",
        "bearing": round(bearing, 1),
        "compass": compass8(bearing),
        "span": stats["span"] if stats else [round(bearing, 1), round(bearing, 1)],
        "max_km": max_km,
        "confidence": conf,
        "notams": ids,
        "polygons": polygons[:3],
        "chain": [{"lat": round(t["lat"], 3), "lon": round(t["lon"], 3),
                   "id": t["id"], "km": round(t["_d"], 1)} for t in uniq],
        "note": "、".join(ids) + f"（{kind}，严格射向校验通过）",
    }


def _generalized_direction(L, nw_rows):
    pad = (L["lat"], L["lon"])
    cands = []
    for n in nw_rows:
        if not (_time_matches(n, L) and _schedule_allows(n, L)):
            continue
        centers = _region_centers(n)
        pt = (centers[0]["lat"], centers[0]["lon"]) if centers else (n["lat"], n["lon"])
        d = _dist_km(pad, pt)
        if d < 60 or d > 5000:
            continue
        b = _bearing(pad, pt)
        start_off = abs((n["from"] - L["ts"]).total_seconds()) / 60
        covers = n["from"] <= L["ts"] <= (n.get("to") or n["from"])
        dur = ((n.get("to") or n["from"]) - n["from"]).total_seconds() / 3600
        cands.append({"n": n, "d": d, "b": b, "pt": pt,
                      "off": start_off, "covers": covers, "dur": dur})
    if not cands:
        return None
    clusters = []
    for c in cands:
        hit = None
        for cl in clusters:
            if min(abs(c["b"] - cl[0]["b"]), 360 - abs(c["b"] - cl[0]["b"])) <= 40:
                hit = cl
                break
        if hit is None:
            clusters.append([c])
        else:
            hit.append(c)
    cl = max(clusters, key=lambda x: (len(x), -min(c["off"] for c in x)))
    cl.sort(key=lambda x: x["d"])
    if len(cl) < 2 and cl[-1]["d"] > 2500:
        return None
    sx = sum(math.sin(math.radians(c["b"])) for c in cl)
    sy = sum(math.cos(math.radians(c["b"])) for c in cl)
    mean_b = (math.degrees(math.atan2(sx, sy)) + 360) % 360
    bs = sorted(c["b"] for c in cl)
    bmin, bmax = bs[0], bs[-1]
    if bmax - bmin > 180:
        bs2 = [b + 360 if b < 90 else b for b in bs]
        bmin, bmax = min(bs2), max(bs2)
    covers = any(c["covers"] for c in cl)
    strong = any(_assoc_class(c["n"], L) for c in cl)
    short = max(c["dur"] for c in cl) <= 6
    conf = "中" if (covers and (short or strong)) else "低"
    ids = [c["n"]["id"] for c in cl]
    kind = "残骸区链" if len(cl) >= 2 else "单危险区"
    polygons = []
    for c in cl:
        polygons.extend(_row_rings(c["n"]) or
                        [[[c["n"]["lat"], c["n"]["lon"]]]])
    return {
        "source": "GLOBAL NOTAM",
        "bearing": round(mean_b, 1),
        "compass": compass8(mean_b),
        "span": [round(bmin, 1), round(bmax, 1)],
        "max_km": round(max(c["d"] for c in cl), 1),
        "confidence": conf,
        "notams": ids,
        "polygons": polygons[:3],
        "note": "、".join(ids) + f"（{kind}，严格几何校验未通过，按时间+方位近似）",
    }


def infer_direction(r, nw_rows):
    """方向优先走严格算法，未通过时回退到近似层。"""
    L = _launch_view(r)
    return _strict_direction(L, nw_rows) or _generalized_direction(L, nw_rows)


def parse_faa(data):
    """提取 FAA SPACE OPERATIONS TFR：按 (城市, 州, 日期) 合并，并解析窗口与危险区。"""
    import re
    merged = {}
    for x in data:
        if (x.get("type") or "").upper() != "SPACE OPERATIONS":
            continue
        desc = x.get("description", "")
        m = None
        for mon, num in MONTHS.items():
            mm = re.search(rf"{mon}\s+(\d{{1,2}}),\s+(\d{{4}})", desc)
            if mm:
                m = dt.date(int(mm.group(2)), num, int(mm.group(1)))
                break
        if not m:
            continue
        city = desc.split(",")[0].strip()
        key = (city, x.get("state", ""), m)
        row = merged.setdefault(key, {"source": "FAA", "city": city,
                                      "state": x.get("state", ""), "date": m,
                                      "notams": []})
        row["notams"].append(x.get("notam_id", ""))

    out = []
    for row in merged.values():
        row["notams"] = [n for n in row["notams"] if n]
        text = ""
        for nid in row["notams"]:
            try:
                text = fetch_tfr_text(nid)
                if text:
                    break
            except Exception:
                continue
        begin = end = None
        pts = []
        if text:
            begin, end, pts = parse_tfr_text(text)
        row["begin"], row["end"], row["polygon"] = begin, end, pts
        out.append(row)
    return out


def find_site(ll2_rows, city):
    for r in ll2_rows:
        if city.lower() in r["site"].lower():
            return r
    return None


# ---------------------------------------------------------------- 判断
def judge_mission(row):
    """以 NET 时刻判定等级；另给出窗口内最有利时刻。
    返回 (NET等级, NET说明, NET h0, 窗口最佳等级, 最佳时刻, 最佳h0)。"""
    if row["precision"] not in PRECISE:
        return "时间未定", "仅有日期/粗略时间，无法确定是否落在暮光窗口", None, None, None, None
    h0_net = solar_elevation(row["net"], row["lat"], row["lon"])
    lvl_net, why_net = classify(h0_net)
    best_lvl, best_t, best_h0 = lvl_net, row["net"], h0_net
    for t in row["window"]:
        h0 = solar_elevation(t, row["lat"], row["lon"])
        lvl, _ = classify(h0)
        if SCORE[lvl] > SCORE[best_lvl]:
            best_lvl, best_t, best_h0 = lvl, t, h0
    return lvl_net, why_net, h0_net, best_lvl, best_t, best_h0


def fmt_local(t, tz):
    return t.astimezone(tz).strftime("%Y-%m-%d %H:%M")


def build_rows(ll2_rows, faa_rows, nw_rows, days, past=False):
    now = dt.datetime.now(dt.timezone.utc)
    if past:
        lower, upper = now - dt.timedelta(days=days), now
    else:
        lower, upper = now - dt.timedelta(hours=2), now + dt.timedelta(days=days)
    out = []

    # 先把 FAA TFR 窗口按发射场聚合，并挂到时间上重合的 LL2 任务
    by_site = {}
    for f in faa_rows:
        site = find_site(ll2_rows, f["city"])
        if site is None or f.get("begin") is None:
            continue
        f["_site_row"] = site
        by_site.setdefault(site["site"], []).append(f)
    attach = {}
    for site_name, wins in by_site.items():
        cands = [r for r in ll2_rows if r["site"] == site_name]
        if not cands:
            continue
        anchor = next((r for r in cands
                       if any(w["begin"] <= r["net"] <= w["end"] for w in wins)), None)
        if anchor is None:
            anchor = min(cands, key=lambda r: min(
                abs((r["net"] - w["begin"]).total_seconds()) for w in wins))
        attach.setdefault(anchor["net"], []).extend(wins)

    # LL2 任务
    for r in ll2_rows:
        if r["net"] < lower or r["net"] > upper:
            continue
        lvl, why, h0, w_lvl, w_t, w_h0 = judge_mission(r)
        shadow = shadow_altitude(h0) if h0 is not None and h0 < 0 else None
        note = why
        best = None
        if (w_lvl in SCORE and lvl in SCORE
                and w_lvl != lvl and SCORE[w_lvl] > SCORE[lvl]):
            best = {"lvl": w_lvl, "t": w_t.isoformat(), "h0": round(w_h0, 1),
                    "local": w_t.astimezone(r["tz"]).strftime("%H:%M")}
            note += (f"；窗口内 {w_t.strftime('%m-%d %H:%M')}Z"
                     f"（当地 {w_t.astimezone(r['tz']).strftime('%H:%M')}）"
                     f"可达「{w_lvl}」（h0={w_h0:.1f}°）")

        faa = None
        wins = attach.get(r["net"], [])
        if wins:
            wins = sorted(wins, key=lambda w: w["begin"])
            all_ids = sorted({n for w in wins for n in w["notams"]})
            poly = next((w["polygon"] for w in wins if w["polygon"]), [])
            stats = polygon_stats((r["lat"], r["lon"]), poly) if poly else None
            faa = {
                "windows": [{
                    "date": str(w["date"]),
                    "utc": f"{w['begin'].strftime('%H:%M')}–{w['end'].strftime('%H:%M')}Z",
                    "local": (f"{w['begin'].astimezone(r['tz']).strftime('%m/%d %H:%M')}–"
                              f"{w['end'].astimezone(r['tz']).strftime('%H:%M')}"),
                    "notams": w["notams"],
                } for w in wins],
                "notams": all_ids,
                "polygon": poly,
                "stats": stats,
            }
            note += "；FAA TFR 窗口 " + "、".join(x["local"] for x in faa["windows"]) + "（当地）"
            src = "LL2+FAA"
        else:
            src = "LL2"

        direction = None
        if past:
            direction = _historical_dir(r)
            src = "LL2 历史+NOTAM 归档" if direction else "LL2 历史"
        elif faa and faa.get("stats"):
            st = faa["stats"]
            direction = {
                "source": "FAA TFR",
                "bearing": st["bearing"], "compass": compass8(st["bearing"]),
                "span": st["span"], "max_km": st["max_km"],
                "confidence": "中",
                "notams": faa["notams"],
                "polygons": [faa["polygon"]] if faa.get("polygon") else [],
                "note": "FAA TFR 危险区质心方位，FAA 未公布精确射向",
            }
        else:
            direction = infer_direction(r, nw_rows)

        local_dir = match_local_notam(r["net"], (r["lat"], r["lon"]))
        if local_dir:
            direction = local_dir
            src = ("LL2 历史+LOCAL NOTAM" if past else "LL2+LOCAL NOTAM")

        # 发射前匹配到的 NOTAM 射向写入归档，任务转为历史后仍可查看
        if (not past and direction
                and (direction.get("source") or "") in ("GLOBAL NOTAM", "FAA TFR", "LOCAL NOTAM")):
            _remember_notam(r, direction)

        if r["precision"] in PRECISE:
            utc_txt = r["net"].strftime("%Y-%m-%d %H:%M")
            local_txt = fmt_local(r["net"], r["tz"])
        else:
            utc_txt = ""
            if r["precision"] == "Month":
                local_txt = r["net"].strftime("%Y-%m") + "（仅月份）"
            elif r["precision"] == "Day":
                local_txt = fmt_local(r["net"], r["tz"])[:10] + "（仅日期）"
            else:
                local_txt = "时间未定"
        out.append({
            "来源": src,
            "等级": lvl,
            "任务": r["name"],
            "任务中文": zh_mission(r["name"]),
            "火箭": r["rocket"],
            "火箭中文": zh_rocket(r["rocket"]),
            "发射场": r["site"],
            "发射场中文": zh_site(r["site"], r.get("lat"), r.get("lon")),
            "状态": r["status"],
            "状态中文": zh_status(r["status"]) + (" / FAA TFR" if faa else ""),
            "UTC时间": utc_txt,
            "当地时间": local_txt,
            "时区": tz_label(r["net"], r["tz"]),
            "太阳高度角": "" if h0 is None else round(h0, 1),
            "地影顶km": "" if shadow is None else round(shadow, 0),
            "80km受光": "" if h0 is None else ("是" if sunlit_at(h0, 80) else "否"),
            "100km受光": "" if h0 is None else ("是" if sunlit_at(h0, 100) else "否"),
            "200km受光": "" if h0 is None else ("是" if sunlit_at(h0, 200) else "否"),
            "弹道方向": (f"{direction['compass']}（约 {direction['bearing']:.0f}°，"
                       f"{direction['source']}）" if direction else "无 NOTAM 数据"),
            "弹道置信度": direction["confidence"] if direction else "",
            "依据NOTAM": ("、".join(direction["notams"]) if direction else ""),
            "FAA窗口(当地)": ("；".join(x["local"] for x in faa["windows"]) if faa else ""),
            "说明": note,
            "_localdate": r["net"].astimezone(r["tz"]).date(),
            "_site": r["site"],
            "_orbit": r.get("orbit") or "",
            "_apogee": r.get("apogee"),
            "_perigee": r.get("perigee"),
            "_inclination": r.get("inclination"),
            "_lat": r["lat"], "_lon": r["lon"], "_tz": r["tz"],
            "_precision": r["precision"],
            "_net": r["net"],
            "_kind": "launch",
            "_past": past,
            "_faa": faa,
            "_dir": direction,
            "_best": best,
            "_image": r.get("image") or "",
            "_wx": r.get("_wx"),
            "_desc": r.get("desc") or "",
            "_web": r.get("vid") or [],
            "_land": r.get("landing"),
            "_ll2": r.get("ll2_url") or "",
            "_orbit_name": r.get("orbit_name") or "",
            "_status": r.get("status") or "",
            "_prob": r.get("probability"),
            "_concerns": r.get("weather_concerns") or "",
            "_mission_type": r.get("mission_type") or "",
        })

    # 未能匹配到 LL2 任务的 FAA 窗口，仍单独列出（用 NOTAM 时刻判定）
    attached_ids = {n for wins in attach.values() for w in wins for n in w["notams"]}
    for f in faa_rows:
        if any(n in attached_ids for n in f["notams"]):
            continue
        site = f.get("_site_row") or find_site(ll2_rows, f["city"])
        if site is None or f.get("begin") is None:
            continue
        tz = site["tz"]
        begin = f["begin"]
        h0 = solar_elevation(begin, site["lat"], site["lon"])
        lvl, why = classify(h0)
        poly = f["polygon"]
        stats = polygon_stats((site["lat"], site["lon"]), poly) if poly else None
        direction = None
        if stats:
            direction = {
                "source": "FAA TFR", "bearing": stats["bearing"],
                "compass": compass8(stats["bearing"]), "span": stats["span"],
                "max_km": stats["max_km"], "confidence": "中",
                "notams": f["notams"], "polygons": [poly] if poly else [],
                "note": "FAA TFR 危险区质心方位",
            }
        else:
            direction = infer_direction({
                "lat": site["lat"], "lon": site["lon"], "net": begin,
                "window": [], "rocket": "", "mission": "", "name": "",
                "provider": "",
            }, nw_rows)
        out.append({
            "来源": "FAA", "等级": lvl,
            "任务": f"{f['city']} 发射窗口", "任务中文": f"{zh_site(site['site'])} 发射窗口",
            "火箭": "", "火箭中文": "",
            "发射场": site["site"], "发射场中文": zh_site(site["site"]),
            "状态": "FAA授权窗口", "状态中文": "FAA 授权窗口",
            "UTC时间": begin.strftime("%Y-%m-%d %H:%M"),
            "当地时间": fmt_local(begin, tz),
            "时区": tz_label(begin, tz),
            "太阳高度角": round(h0, 1),
            "地影顶km": round(shadow_altitude(h0)) if h0 < 0 else "",
            "80km受光": "是" if sunlit_at(h0, 80) else "否",
            "100km受光": "是" if sunlit_at(h0, 100) else "否",
            "200km受光": "是" if sunlit_at(h0, 200) else "否",
            "弹道方向": (f"{direction['compass']}（约 {direction['bearing']:.0f}°，"
                       f"{direction['source']}）" if direction else "无 NOTAM 数据"),
            "弹道置信度": direction["confidence"] if direction else "",
            "依据NOTAM": ("、".join(direction["notams"]) if direction else ""),
            "FAA窗口(当地)": (f"{f['begin'].astimezone(tz).strftime('%m/%d %H:%M')}–"
                            f"{f['end'].astimezone(tz).strftime('%H:%M')}"),
            "说明": why,
            "_localdate": begin.astimezone(tz).date(), "_site": site["site"],
            "_lat": site["lat"], "_lon": site["lon"], "_tz": tz,
            "_precision": "Minute", "_net": begin,
            "_faa": {"windows": [{
                "date": str(f["date"]),
                "utc": f"{f['begin'].strftime('%H:%M')}–{f['end'].strftime('%H:%M')}Z",
                "local": (f"{f['begin'].astimezone(tz).strftime('%m/%d %H:%M')}–"
                          f"{f['end'].astimezone(tz).strftime('%H:%M')}"),
                "notams": f["notams"]}],
                "notams": f["notams"], "polygon": poly, "stats": stats},
            "_dir": direction,
        })

    # LL2 未收录、但全球 NOTAM 已发布窗口的航天活动：按落区反推发射场后单独列出
    used_ids = set()
    for row in out:
        used_ids.update((row.get("_dir") or {}).get("notams") or [])
    inferred = []
    for n in nw_rows:
        nid = n.get("id")
        if not nid or nid in used_ids or not n.get("from"):
            continue
        if not _is_launch_notam(n):
            continue
        begin = n["from"]
        if not (lower <= begin <= upper):
            continue
        site = _site_from_zone(n, ll2_rows)
        if not site:
            continue
        rings = n.get("rings") or []
        pts = _ring_points(rings)
        clat = sum(p[0] for p in pts) / len(pts)
        clon = sum(p[1] for p in pts) / len(pts)
        # 同一时间窗内落区相邻的通告视为同一次活动（韩国/日本 FIR 常成对出现）
        same = next((c for c in inferred
                     if abs((c["begin"] - begin).total_seconds()) <= 3 * 3600
                     and (c["site"] == site["site"]
                          or _dist_km((c["clat"], c["clon"]), (clat, clon)) <= 500)), None)
        if same:
            d = same["direction"]
            for poly in rings:
                if poly not in d["polygons"]:
                    d["polygons"].append(poly)
            if nid not in d["notams"]:
                d["notams"].append(nid)
            row = same["row"]
            row["依据NOTAM"] = "、".join(d["notams"])
            if nid not in row["说明"]:
                row["说明"] += f"；另含 {nid}"
            continue
        st = polygon_stats((site["lat"], site["lon"]), pts) if len(pts) >= 3 else None
        if not st:
            continue
        h0 = solar_elevation(begin, site["lat"], site["lon"])
        lvl, why = classify(h0)
        tz = site["tz"]
        bearing = float(st["bearing"])
        d180 = abs(((bearing - 180 + 540) % 360) - 180)
        d000 = abs(((bearing + 540) % 360) - 180)
        orbit = "SSO" if min(d180, d000) <= 22 else ""
        direction = {
            "source": "GLOBAL NOTAM", "bearing": bearing,
            "compass": st["compass"], "span": st["span"],
            "max_km": st["max_km"], "confidence": "中",
            "notams": [nid], "polygons": rings[:3],
            "note": f"{nid} 落区质心方位（{n.get('country') or ''}）",
        }
        site_zh = zh_site(site["site"], site["lat"], site["lon"])
        # 通告若带每日窗口（如 DAILY 0200-0600），时间按时段展示而不是假装精确到分钟
        daily = n.get("daily") or ""
        hm = re.search(r"(\d{2}):?(\d{2})\s*-\s*(\d{2}):?(\d{2})", daily)
        utc_txt = begin.strftime("%Y-%m-%d %H:%M")
        local_txt = fmt_local(begin, tz)
        status_zh = "NOTAM 窗口（任务待确认）"
        daily_note = ""
        if hm:
            h1, m1, h2, m2 = (int(x) for x in hm.groups())
            e1 = begin.replace(hour=h1, minute=m1)
            e2 = begin.replace(hour=h2, minute=m2)
            utc_txt = f"{e1:%Y-%m-%d %H:%M}–{e2:%H:%M}"
            local_txt = f"{fmt_local(e1, tz)}–{e2.astimezone(tz):%H:%M}（每日）"
            status_zh = f"NOTAM 窗口（每日 {h1:02d}:{m1:02d}–{h2:02d}:{m2:02d}Z）"
            daily_note = f"；每日 {h1:02d}:{m1:02d}–{h2:02d}:{m2:02d}Z，至 {n['to']:%m-%d}"
        out.append({
            "来源": "GLOBAL NOTAM", "等级": lvl,
            "任务": f"{site['site']} aerospace activity",
            "任务中文": f"{site_zh} · 航天发射（NOTAM 推定）",
            "火箭": "", "火箭中文": "待确认",
            "发射场": site["site"], "发射场中文": site_zh,
            "状态": "NOTAM", "状态中文": status_zh,
            "UTC时间": utc_txt,
            "当地时间": local_txt,
            "时区": tz_label(begin, tz),
            "太阳高度角": round(h0, 1),
            "地影顶km": round(shadow_altitude(h0)) if h0 < 0 else "",
            "80km受光": "是" if sunlit_at(h0, 80) else "否",
            "100km受光": "是" if sunlit_at(h0, 100) else "否",
            "200km受光": "是" if sunlit_at(h0, 200) else "否",
            "弹道方向": f"{direction['compass']}（约 {bearing:.0f}°，GLOBAL NOTAM）",
            "弹道置信度": direction["confidence"],
            "依据NOTAM": nid,
            "FAA窗口(当地)": "",
            "说明": (f"{nid} 航天活动窗口 {begin:%m-%d %H:%M}Z"
                     f"–{n['to']:%m-%d %H:%M}Z{daily_note}（{why}）；LL2 暂无对应任务，"
                     f"{'发射场按已知任务归属校正' if site.get('override') else '按落区反推发射场'}"),
            "_localdate": begin.astimezone(tz).date(), "_site": site["site"],
            "_orbit": orbit, "_apogee": None, "_perigee": None, "_inclination": None,
            "_lat": site["lat"], "_lon": site["lon"], "_tz": tz,
            "_precision": "Minute", "_net": begin, "_kind": "launch",
            "_faa": None, "_dir": direction, "_image": "", "_desc": "",
            "_web": [], "_orbit_name": "", "_status": "NOTAM",
            "_prob": None, "_concerns": "", "_mission_type": "", "_wx": None,
            "_notam_only": True,
        })
        inferred.append({"site": site["site"], "begin": begin,
                         "direction": direction, "row": out[-1],
                         "clat": clat, "clon": clon})
    return out


def match_landing_notam(pt, t0, nw_rows):
    """返回/着陆事件：匹配着陆点附近的临时限制区，不推断射向。"""
    best = None
    for n in nw_rows:
        f, to = n["from"], (n.get("to") or n["from"])
        if not (f <= t0 + dt.timedelta(minutes=30) and to >= t0 - dt.timedelta(minutes=10)):
            continue
        d = _dist_km(pt, (n["lat"], n["lon"]))
        if d > 150:
            continue
        covers = f <= t0 <= to
        if best is None or (covers, -d) > (best["covers"], -best["d"]):
            best = {"n": n, "d": d, "covers": covers}
    if best is None:
        return None
    n = best["n"]
    conf = "高" if (best["covers"] and best["d"] <= 60) else ("中" if best["covers"] else "低")
    return {
        "source": "GLOBAL NOTAM", "landing": True,
        "bearing": None, "compass": None, "span": None,
        "max_km": round(best["d"], 1), "confidence": conf,
        "notams": [n["id"]], "polygons": _row_rings(n)[:3],
        "note": f"{n['id']}（返回着陆限制区，非射向）",
    }


def build_event_rows(event_rows, nw_rows, days, past=False):
    """把 LL2 返回/着陆事件转成与发射任务一致的表格行。"""
    now = dt.datetime.now(dt.timezone.utc)
    if past:
        lower, upper = now - dt.timedelta(days=days), now
    else:
        lower, upper = now - dt.timedelta(hours=2), now + dt.timedelta(days=days)
    out = []
    for r in event_rows:
        if "catch" in (r.get("name") or "").lower():
            continue
        if r["net"] < lower or r["net"] > upper:
            continue
        re_model = r.get("_re")
        lat, lon = (re_model["landing"] if re_model else (r["lat"], r["lon"]))
        h0 = solar_elevation(r["net"], lat, lon)
        shadow = shadow_altitude(h0) if h0 < 0 else None
        if h0 >= -0.833:
            sky = "天空较亮"
        elif h0 > -4:
            sky = "曙暮光"
        elif h0 >= -13:
            sky = "天空已暗"
        else:
            sky = "夜间"
        direction = None if past else match_landing_notam((lat, lon), r["net"], nw_rows)
        if r["precision"] in PRECISE:
            utc_txt = r["net"].strftime("%Y-%m-%d %H:%M")
            local_txt = fmt_local(r["net"], r["tz"])
        else:
            utc_txt = ""
            if r["precision"] == "Month":
                local_txt = r["net"].strftime("%Y-%m") + "（仅月份）"
            elif r["precision"] == "Day":
                local_txt = fmt_local(r["net"], r["tz"])[:10] + "（仅日期）"
            else:
                local_txt = "时间未定"
        out.append({
            "来源": "LL2 事件（历史）" if past else "LL2 事件",
            "等级": "返回",
            "任务": r["name"], "任务中文": zh_event(r["name"]),
            "火箭": r["rocket"], "火箭中文": r["rocket"],
            "发射场": r["site"], "发射场中文": r["siteZh"],
            "状态": r["status"], "状态中文": "返回着陆",
            "UTC时间": utc_txt, "当地时间": local_txt,
            "时区": tz_label(r["net"], r["tz"]),
            "太阳高度角": round(h0, 1),
            "地影顶km": "" if shadow is None else round(shadow, 0),
            "80km受光": "是" if sunlit_at(h0, 80) else "否",
            "100km受光": "是" if sunlit_at(h0, 100) else "否",
            "200km受光": "是" if sunlit_at(h0, 200) else "否",
            "弹道方向": "着陆区（无射向）" if direction else "无 NOTAM 数据",
            "弹道置信度": direction["confidence"] if direction else "",
            "依据NOTAM": ("、".join(direction["notams"]) if direction else ""),
            "FAA窗口(当地)": "",
            "reentry": _reentry_site_data(re_model, r["tz"]),
            "说明": (f"返回/着陆任务，不适用火箭云羽流判据；返回时刻当地太阳高度角 "
                     f"{h0:.1f}°（{sky}），仅作天空明暗参考"),
            "_localdate": r["net"].astimezone(r["tz"]).date(),
            "_site": r["site"], "_lat": lat, "_lon": lon, "_tz": r["tz"],
            "_precision": r["precision"], "_net": r["net"], "_kind": "return",
            "_past": past,
            "_reentry_key": r["net"].strftime("%Y%m%d%H%M"),
            "_model": r.get("_re_model"),
            "_faa": None, "_dir": direction,
        })
    return out


REENTRY_EVENT_ZH = {
    "om_separation": "轨道舱分离", "ignition": "离轨点火",
    "burn_end": "离轨发动机关机", "sm_separation": "返回舱／推进舱分离（145 km）",
    "trim": "调整姿态，大底朝前（120 km）", "entry_interface": "再入界面（100 km）",
    "blackout_start": "等离子体黑障开始（80 km）", "peak_heating": "峰值加热",
    "blackout_end": "黑障结束（40 km）", "max_g": "最大过载（3.3 g）",
    "mach1": "跨声速（Mach 1）", "chute": "开伞（10 km）",
    "main": "主伞（8 km）", "shield": "抛防热大底（6 km）", "landing": "着陆",
}


def _downsample_track(t, target=120):
    lons = t.get("lon") or []
    n = len(lons)
    if not n:
        return []
    step = max(1, math.ceil(n / target))
    idx = list(range(0, n, step))
    if idx[-1] != n - 1:
        idx.append(n - 1)
    met0, dtv = t.get("met0", 0.0), t.get("dt", 0.0)
    pts = []
    for i in idx:
        pts.append([round(met0 + i * dtv, 1),
                    round(float(t["lat"][i]), 4), round(float(t["lon"][i]), 4),
                    round(float(t["alt"][i]), 1), round(float(t["vin"][i]), 2),
                    round(float(t["mach"][i]), 2), round(float(t["g"][i]), 2)])
    return pts


def export_reentry_page(items, path="reentry_data.js"):
    """导出站内再入可视化数据（可包含多个返回任务）。"""
    missions, order = {}, []
    for row, model, timeline in items:
        meta = model.get("meta") or {}
        tracks = []
        for name, t in (model.get("tracks") or {}).items():
            pts = _downsample_track(t, 130 if name in ("orbit", "deorbit", "entry") else 60)
            if pts:
                tracks.append({"id": name, "label": t.get("label") or name,
                               "color": t.get("color") or "#61f2d6", "points": pts})
        events = [{"met": e.get("met"), "key": e.get("key"), "major": bool(e.get("major")),
                   "label": REENTRY_EVENT_ZH.get(e.get("key"), e.get("label"))}
                  for e in (model.get("events") or [])]
        landing = meta.get("landing") or {}
        d = (row or {}).get("_dir") or {}
        met_min = min((p[0] for t in tracks for p in t["points"]), default=0)
        met_max = max((p[0] for t in tracks for p in t["points"]), default=0)
        key = row.get("_reentry_key") or (row.get("_net").strftime("%Y%m%d%H%M")
                                          if row.get("_net") else str(len(order)))
        payload = {
            "generated_at": _stamp(),
            "key": key,
            "title": ((row or {}).get("任务中文") or meta.get("vehicle") or "神舟返回") + " · 再入轨迹",
            "vehicle": meta.get("vehicle") or "",
            "mission": meta.get("mission") or "",
            "subtitle": meta.get("subtitle") or "",
            "t0": (model.get("tle_ref") or {}).get("t0") or "",
            "touchdown": timeline["touchdown"].isoformat() if timeline.get("touchdown") else "",
            "met_range": [met_min, met_max],
            "plasma": (meta.get("plasma_intervals") or [None])[0],
            "landing": {"lat": landing.get("lat"), "lon": landing.get("lon"),
                        "name": (row or {}).get("发射场中文") or landing.get("name") or "着陆场"},
            "notam": ({"id": (d.get("notams") or [""])[0], "polygons": d.get("polygons") or [],
                       "max_km": d.get("max_km"), "confidence": d.get("confidence")}
                      if d else None),
            "synthetic": bool(model.get("synthetic")),
            "past": bool((row or {}).get("_past")),
            "tle": (row or {}).get("_tle"),
            "events": events,
            "tracks": tracks,
        }
        missions[key] = payload
        order.append(key)
    order.sort(key=lambda k: missions[k].get("t0") or "", reverse=True)
    out = {
        "generated_at": _stamp(),
        "order": order,
        "missions": missions,
    }
    with open(path, "w", encoding="utf-8") as f:
        f.write("window.REENTRIES = ")
        json.dump(out, f, ensure_ascii=False, separators=(",", ":"))
        f.write(";\n")
    print(f"已写入 {path}（{len(missions)} 个返回任务）")


def export_launch_page(items, path="launch_data.js"):
    """导出站内发射轨迹数据。"""
    missions, order = {}, []
    vehicles, payloads = {}, {}
    for sim in items:
        missions[sim["key"]] = sim
        order.append(sim["key"])
        vk = sim.get("vehicle")
        if vk and vk not in vehicles:
            vehicles[vk] = VEHICLES.get(vk)
        pk = sim.get("payload")
        if pk and pk not in payloads:
            payloads[pk] = PAYLOADS.get(pk)
    # 模型库常驻型号：即使当前窗口内没有对应任务，也保留可查看的三维模型
    for vk in ("cz5", "cz7"):
        if vk not in vehicles and VEHICLES.get(vk):
            vehicles[vk] = VEHICLES[vk]
    order.sort(key=lambda k: missions[k].get("t0") or "")
    out = {
        "generated_at": _stamp(),
        "order": order,
        "missions": missions,
        "vehicles": vehicles,
        "payloads": payloads,
    }
    with open(path, "w", encoding="utf-8") as f:
        f.write("window.LAUNCHES = ")
        json.dump(out, f, ensure_ascii=False, separators=(",", ":"))
        f.write(";\n")
    print(f"已写入 {path}（{len(missions)} 个发射任务）")


def _day_twilight_for(sim, lat, lon):
    """时间未定任务：给出当日晨、昏两个可观测时段，供发射场页展示。"""
    if sim.get("precision") in PRECISE:
        return []
    t0, off = sim.get("t0"), sim.get("tzOff")
    if not t0 or off is None:
        return []
    try:
        t = dt.datetime.fromisoformat(t0.replace("Z", "+00:00"))
        tz = dt.timezone(dt.timedelta(hours=float(off)))
        merged = []
        for a, b, lv in day_twilight_runs(t.astimezone(tz).date(), tz, lat, lon):
            phase = "晨" if (a.hour + a.minute / 60.0) < 12 else "昏"
            if merged and merged[-1]["p"] == phase:
                merged[-1]["b"] = b.strftime("%H:%M")
                if lv == "满足":
                    merged[-1]["lv"] = "满足"
            else:
                merged.append({"a": a.strftime("%H:%M"), "b": b.strftime("%H:%M"),
                               "lv": lv, "p": phase})
        return merged
    except Exception:
        return []


def export_sites(items, path="sites_data.js"):
    """全球发射场 + 各任务的官方发射图，用于发射场地图页。"""
    sites = {}
    for sim in items:
        pad = sim.get("pad") or []
        if len(pad) < 2:
            continue
        key = f"{round(float(pad[0]), 3)}|{round(float(pad[1]), 3)}"
        s = sites.setdefault(key, {"name": sim.get("siteZh") or "",
                                   "lat": float(pad[0]), "lon": float(pad[1]),
                                   "missions": []})
        s["missions"].append({
            "k": sim.get("key"),
            "zh": sim.get("missionZh") or "",
            "rocket": sim.get("rocketZh") or "",
            "t0": sim.get("t0") or "",
            "img": sim.get("image") or "",
            "past": bool(sim.get("historical")),
            "level": sim.get("level") or "",
            "h0": sim.get("sunAlt"),
            "lit": sim.get("sunlit") or {},
            "judge": (sim.get("judge") or "")[:90],
            "fuel": (sim.get("cloud") or {}).get("fuel") or "",
            "grade": (sim.get("cloud") or {}).get("grade") or "",
            "score": (sim.get("cloud") or {}).get("score"),
            "model": (sim.get("cloud") or {}).get("model") or "",
            "wlv": (sim.get("best") or {}).get("lvl") or "",
            "wl": (sim.get("best") or {}).get("local") or "",
            "phase": sim.get("phase") or "",
            "tw": _day_twilight_for(sim, pad[0], pad[1]),
            "st": sim.get("status") or "",
            "stZh": sim.get("statusZh") or "",
            "web": (sim.get("web") or [])[:2],
            "land": sim.get("landing"),
            "orbit": sim.get("orbit") or "",
            "orbitName": sim.get("orbitName") or "",
            "incl": sim.get("inclination"),
            "apogee": sim.get("apogee"),
            "perigee": sim.get("perigee"),
            "desc": (sim.get("desc") or "")[:520],
            "url": sim.get("ll2") or "",
            "prob": sim.get("prob"),
            "concerns": sim.get("concerns") or "",
            "wx": sim.get("wx"),
            "wea": sim.get("wea"),
            "obs": sim.get("obs"),
            "tzOff": sim.get("tzOff"),
        })
    for s in sites.values():
        s["missions"].sort(key=lambda m: m.get("t0") or "")
    out = {"generated_at": _stamp(),
           "sites": sorted(sites.values(), key=lambda s: s["missions"][0].get("t0") or "")}
    with open(path, "w", encoding="utf-8") as f:
        f.write("window.SITES = ")
        json.dump(out, f, ensure_ascii=False, separators=(",", ":"))
        f.write(";\n")
    print(f"已写入 {path}（{len(out['sites'])} 个发射场）")


def export_site(rows, days, path="forecast_data.js", history_days=0):
    """导出网页用数据：曲线、暮光窗口、判定信息。仅保留可判定任务与 FAA 窗口。"""
    missions = []
    for i, r in enumerate(rows):
        lat, lon, tz = r.get("_lat"), r.get("_lon"), r.get("_tz")
        local_date = r["_localdate"]
        net = r.get("_net")
        tz_abbr, tz_off = "", ""
        if net is not None and tz is not None:
            loc = net.astimezone(tz)
            tz_abbr = loc.tzname() or ""
            if getattr(tz, "key", "") == "Asia/Shanghai":
                tz_abbr = "北京时间"
            if tz_abbr[:1] in "+-" or tz_abbr.isdigit():
                tz_abbr = ""
            secs = int((loc.utcoffset() or dt.timedelta()).total_seconds())
            sign = "+" if secs >= 0 else "-"
            hh, mm = divmod(abs(secs) // 60, 60)
            tz_off = f"UTC{sign}{hh:02d}:{mm:02d}"
        re_site = r.get("reentry")
        if re_site:
            re_site = dict(re_site)
            re_site["url"] = "reentry.html"
            re_site["key"] = r.get("_reentry_key") or (net.strftime("%Y%m%d%H%M") if net else "")
        m = {
            "id": i,
            "kind": r.get("_kind", "launch"),
            "past": bool(r.get("_past")),
            "level": r["等级"],
            "source": r["来源"],
            "mission": r["任务"],
            "missionZh": r.get("任务中文", zh_mission(r["任务"])),
            "rocket": r["火箭"],
            "rocketZh": r.get("火箭中文", zh_rocket(r["火箭"])),
            "cloud": rocket_cloud_profile(r["火箭"]),
            "vehicle": vehicle_key_for(r["火箭"]),
            "payload": payload_key_for(r.get("任务") or ""),
            "site": r["发射场"],
            "siteZh": r.get("发射场中文", zh_site(r["发射场"])),
            "status": r["状态"],
            "statusZh": r.get("状态中文", zh_status(r["状态"])),
            "utc": r["UTC时间"],
            "local": r["当地时间"],
            "tzAbbr": tz_abbr,
            "tzOffset": tz_off,
            "h0": r["太阳高度角"],
            "shadow": r["地影顶km"],
            "sunlit80": r["80km受光"],
            "sunlit100": r["100km受光"],
            "sunlit200": r["200km受光"],
            "reason": r["说明"],
            "direction": r.get("弹道方向", ""),
            "web": (r.get("_web") or [])[:2],
            "st": r.get("_status") or "",
            "wx": r.get("_wx"),
            "wea": weather_score(r.get("_wx")),
            "obs": obs_score(r["等级"], r.get("_wx")),
            "land": r.get("_land"),
            "orbitName": r.get("_orbit_name") or "",
            "orbit": r.get("_orbit") or "",
            "incl": r.get("_inclination"),
            "desc": (r.get("_desc") or "")[:520],
            "ll2": r.get("_ll2") or "",
            "date": str(local_date),
            "time": "",
            "curve": [],
            "twilight": [],
            "faa": r.get("_faa"),
            "dir": r.get("_dir"),
            "reentry": re_site,
            "launchUrl": ("launch.html?id=" + r["_launch_key"]) if r.get("_launch_key") else None,
            "tle": r.get("_tle"),
        }
        if net is not None and tz is not None and r.get("_precision") in PRECISE:
            m["time"] = net.astimezone(tz).strftime("%H:%M")
            m["utc"] = net.strftime("%Y-%m-%d %H:%M")
            m["localFull"] = net.astimezone(tz).strftime("%Y-%m-%d %H:%M")
        m.setdefault("localFull", "")
        if lat is not None and lon is not None and tz is not None:
            m["lat"], m["lon"] = lat, lon
            start = dt.datetime.combine(local_date, dt.time(0, 0), tzinfo=tz)
            for k in range(0, 49):
                t = start + dt.timedelta(minutes=30 * k)
                m["curve"].append([
                    t.strftime("%H:%M"),
                    round(solar_elevation(t.astimezone(dt.timezone.utc), lat, lon), 2),
                ])
            m["twilight"] = [[a.strftime("%H:%M"), b.strftime("%H:%M")]
                             for a, b in twilight_window(local_date, tz, lat, lon)]
        missions.append(m)

    # 按发射场当地时刻排序（页面上展示的是当地时间）
    missions.sort(key=lambda x: (x.get("localFull") == "", x.get("localFull") or x["date"]))
    levels = ["满足", "可能", "不满足", "时间未定", "返回"]
    future = [m for m in missions if not m.get("past")]
    used_vehicles = {}
    for m in missions:
        vk = m.get("vehicle")
        if vk and vk not in used_vehicles:
            used_vehicles[vk] = VEHICLES.get(vk)
    payload = {
        "generated_at": _stamp(),
        "days": days,
        "history_days": history_days,
        "history_count": len(missions) - len(future),
        "summary": {lv: sum(m["level"] == lv for m in future) for lv in levels},
        "missions": missions,
        "vehicles": used_vehicles,
    }
    with open(path, "w", encoding="utf-8") as f:
        f.write("window.FORECAST = ")
        json.dump(payload, f, ensure_ascii=False, indent=1)
        f.write(";\n")
    print(f"已写入 {path}（{len(missions)} 条任务）")


def main():
    global SITE_STAMP
    ap = argparse.ArgumentParser()
    ap.add_argument("--days", type=int, default=30)
    ap.add_argument("--history-days", type=int, default=240)
    ap.add_argument("--refresh", action="store_true")
    ap.add_argument("--site", action="store_true", help="同时生成网页数据 forecast_data.js")
    ap.add_argument("--notam-refresh", action="store_true",
                    help="只刷新 NOTAM/FAA，其余上游数据复用本地缓存后重新匹配")
    ap.add_argument("--stamp", default=None,
                    help="固定数据生成时间，避免半小时刷新产生无意义差异")
    args = ap.parse_args()
    if args.stamp:
        SITE_STAMP = args.stamp
    else:
        SITE_STAMP = dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    net_refresh = args.refresh or args.notam_refresh

    ll2 = parse_ll2(http_json(LL2_URL, "ll2_upcoming.json", net_refresh))
    # 未来 10 天内的任务挂接 Open-Meteo 发射场逐小时天气
    try:
        horizon = dt.datetime.now(dt.timezone.utc) + dt.timedelta(days=10)
        wx_pads = [(r["lat"], r["lon"]) for r in ll2 if r["net"] <= horizon]
        wxc = fetch_weather(wx_pads, net_refresh) if wx_pads else None
        for r in ll2:
            if r["net"] <= horizon:
                x = wx_lookup(wxc, r["lat"], r["lon"], r["net"])
                if x:
                    r["_wx"] = x
    except Exception as e:
        print(f"发射天气(Open-Meteo)获取失败，跳过: {e}")
    try:
        events = parse_ll2_events(http_json(LL2_EVENT_URL, "ll2_events.json", args.refresh))
    except Exception as e:
        print(f"LL2 返回/着陆事件获取失败，跳过: {e}")
        events = []
    try:
        prev = parse_ll2(http_json(LL2_PREV_URL, "ll2_previous.json", args.refresh))
    except Exception as e:
        print(f"LL2 历史发射获取失败，跳过: {e}")
        prev = []
    try:
        prev_events = fetch_prev_events(args.refresh)
    except Exception as e:
        print(f"LL2 历史返回事件获取失败，跳过: {e}")
        prev_events = []
    try:
        re_models = fetch_reentry_forecasts(args.refresh)
    except Exception as e:
        print(f"再入模型获取失败，跳过: {e}")
        re_models = []
    re_entry = None
    for ev in events:
        fc = match_reentry_forecast(ev, re_models)
        if fc:
            tl = reentry_timeline(fc)
            if tl:
                ev["_re"] = tl
                ev["_re_model"] = fc
    try:
        faa = parse_faa(http_json(FAA_TFR_URL, "faa_tfr_list.json", net_refresh))
    except Exception as e:
        print(f"FAA TFR 获取失败，改用本地缓存: {e}")
        try:
            faa = parse_faa(http_json(FAA_TFR_URL, "faa_tfr_list.json", False))
        except Exception:
            faa = []
    try:
        nw = parse_nw(fetch_nw(net_refresh))
    except Exception as e:
        print(f"notam-whisper 数据获取失败，改用本地缓存: {e}")
        try:
            nw = parse_nw(fetch_nw(False))
        except Exception:
            nw = []
    # 补充参考站的全球 NOTAM（含中国周边 FIR 的航天活动通告）
    try:
        ref = fetch_ref_notams(net_refresh)
        if ref:
            have = {n.get("id") for n in nw}
            nw += [n for n in ref if n.get("id") not in have]
    except Exception as e:
        print(f"参考站 NOTAM 获取失败: {e}")

    rows = build_rows(ll2, faa, nw, args.days)
    rows += build_event_rows(events, nw, args.days)
    rows += build_rows(prev, [], [], args.history_days, past=True)
    return_days = (dt.datetime.now(dt.timezone.utc).date() - RETURN_ARCHIVE_START).days + 1
    rows += build_event_rows(prev_events, [], max(args.history_days, return_days), past=True)
    rows.sort(key=lambda x: (x["等级"] not in ("满足", "可能"),
                             x["UTC时间"] or "9999"))
    attach_news(rows)
    # 归档本次匹配到的 NOTAM 射向，供后续以历史任务查看
    save_notam_history()

    # 为所有返回任务准备三维再入数据：TLE 轨道 + 上游模型/合成再入段
    tles = fetch_tle(args.refresh)
    reentry_items = []
    for r in rows:
        if r.get("_kind") != "return":
            continue
        if r.get("_lat") is None or r.get("_lon") is None:
            continue
        model = r.get("_model")
        tle = match_tle(r.get("任务", ""), tles)
        t0 = None
        if model:
            raw = (model.get("tle_ref") or {}).get("t0")
            if raw:
                t0 = dt.datetime.fromisoformat(raw.replace("Z", "+00:00"))
        if t0 is None:
            t0 = r["_net"] - dt.timedelta(seconds=2928)
        tle_start = None
        incl = None
        if tle:
            try:
                incl = math.degrees(Satrec.twoline2rv(tle["line1"], tle["line2"]).inclo)
            except Exception:
                incl = None
            st = tle_state(tle, t0)
            if st:
                tle_start = (st[0], st[1])
        if model is None:
            model = synthetic_reentry_model(r, incl)
        if tle and tle_start:
            orbit = tle_orbit_track(tle, t0)
            if orbit:
                model.setdefault("tracks", {})["orbit"] = orbit
            try:
                sat = Satrec.twoline2rv(tle["line1"], tle["line2"])
                r["_tle"] = {"name": tle["name"], "norad": tle["line2"][2:7].strip(),
                             "epoch": _tle_epoch(sat).strftime("%Y-%m-%dT%H:%MZ")}
            except Exception:
                pass
        tl = reentry_timeline(model)
        if not tl:
            continue
        r["reentry"] = _reentry_site_data(tl, r["_tz"])
        r["reentry"]["synthetic"] = not bool(r.get("_model"))
        reentry_items.append((r, model, tl))

    # 为有射向的发射任务生成三维上升轨迹
    launch_items = []
    launch_seen = set()
    for r in rows:
        if r.get("_kind") == "return":
            continue
        sim = simulate_launch(r)
        if sim:
            key = sim["key"]
            if key in launch_seen:
                # 同一占位时刻（如月末 00:00）的任务会撞 key，追加任务指纹保证一任务一轨迹
                tag = hashlib.sha1(
                    f'{r.get("任务")}|{r.get("任务中文")}|{r.get("火箭")}'.encode("utf-8")
                ).hexdigest()[:4]
                base = f"{key}-{tag}"
                key = base
                n = 2
                while key in launch_seen:
                    key = f"{base}-{n}"
                    n += 1
                sim["key"] = key
            launch_seen.add(key)
            r["_launch_key"] = key
            launch_items.append(sim)

    cols = ["来源", "等级", "任务", "任务中文", "火箭", "火箭中文", "发射场", "发射场中文",
            "状态", "状态中文", "UTC时间", "当地时间", "时区", "FAA窗口(当地)", "太阳高度角",
            "地影顶km", "80km受光", "100km受光", "200km受光", "弹道方向",
            "弹道置信度", "依据NOTAM", "说明"]
    with open("rocket_cloud_report.csv", "w", newline="", encoding="utf-8-sig") as f:
        w = csv.DictWriter(f, fieldnames=cols, extrasaction="ignore")
        w.writeheader()
        for r in rows:
            w.writerow(r)

    hist_n = sum(1 for r in rows if r.get("_past"))
    print(f"数据源: LL2 {len(ll2)} 条 upcoming / 返回事件 {len(events)} 条 / "
          f"历史发射 {len(prev)} 条、历史返回 {len(prev_events)} 条 / "
          f"FAA SPACE OPERATIONS 窗口 {len(faa)} 条")
    print(f"时间范围: 未来 {args.days} 天 + 历史 {args.history_days} 天（历史行 {hist_n} 条）\n")
    print(f"{'等级':<6}{'来源':<8}{'UTC时间':<17}{'当地时':<17}"
          f"{'任务':<32}{'h0':>6}{'地影km':>8}")
    print("-" * 100)
    for r in rows:
        print(f"{r['等级']:<6}{r['来源']:<8}{r['UTC时间'] or '—':<17}"
              f"{r['当地时间'][:16]:<17}{r['任务'][:30]:<32}"
              f"{str(r['太阳高度角']):>6}{str(r['地影顶km']):>8}")
    if args.site:
        export_site(rows, args.days, history_days=args.history_days)
        if reentry_items:
            export_reentry_page(reentry_items, "reentry_data.js")
        if launch_items:
            export_launch_page(launch_items, "launch_data.js")
            export_sites(launch_items, "sites_data.js")

    print("\n明细见 rocket_cloud_report.csv")
    hit = [r for r in rows if r["等级"] in ("满足", "可能")]
    win = [r for r in rows if "窗口内" in r["说明"]]
    print(f"\n按预报时刻(NET)判定: 满足 {sum(r['等级']=='满足' for r in rows)} 条 / "
          f"可能 {sum(r['等级']=='可能' for r in rows)} 条 / "
          f"不满足 {sum(r['等级']=='不满足' for r in rows)} 条 / "
          f"返回 {sum(r['等级']=='返回' for r in rows)} 条 / "
          f"时间未定 {sum(r['等级']=='时间未定' for r in rows)} 条")
    for r in hit:
        print(f"  [{r['等级']}] {r['任务']} @ {r['发射场']} — {r['说明']}")
    for r in win:
        print(f"  [窗口提示] {r['任务']} — {r['说明']}")
    undecided = [r for r in rows if r["等级"] == "时间未定"]
    for r in undecided[:8]:
        print(f"  [时间未定] {r['任务']} — {r['说明']}")
    if len(undecided) > 8:
        print(f"  ...另有 {len(undecided) - 8} 条时间未定任务，见 CSV")


if __name__ == "__main__":
    main()
