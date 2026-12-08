/* 独立分享页：地面可观测范围 / NOTAM 弹道方向
   由 obs.html、notam.html 通过 window.MAP_VIEW 指定视图。 */
(function(){
  'use strict';

  /* ---------- 基础数学 ---------- */
  function utcDate(s){
    if(!s) return null;
    const t = String(s).trim().replace(' ', 'T');
    return new Date(/Z$|[+-]\d\d:\d\d$/.test(t) ? t : t + ':00Z');
  }
  function solarElevationJS(date, lat, lon){
    const rad = Math.PI/180;
    const jd = date.getTime()/86400000 + 2440587.5;
    const t = (jd - 2451545.0)/36525.0;
    const l0 = (280.46646 + t*(36000.76983 + 0.0003032*t)) % 360;
    const M = 357.52911 + t*(35999.05029 - 0.0001537*t);
    const e = 0.016708634 - t*(0.000042037 + 0.0000001267*t);
    const mr = M*rad;
    const C = Math.sin(mr)*(1.914602 - t*(0.004817 + 0.000014*t))
      + Math.sin(2*mr)*(0.019993 - 0.000101*t)
      + Math.sin(3*mr)*0.000289;
    const trueLong = l0 + C;
    const omega = 125.04 - 1934.136*t;
    const appLong = trueLong - 0.00569 - 0.00478*Math.sin(omega*rad);
    const eps0 = 23 + (26 + (21.448 - t*(46.815 + t*(0.00059 - t*0.001813)))/60)/60;
    const eps = eps0 + 0.00256*Math.cos(omega*rad);
    const decl = Math.asin(Math.sin(eps*rad)*Math.sin(appLong*rad));
    const y = Math.pow(Math.tan(eps*rad/2), 2);
    const l0r = l0*rad;
    const eq = (y*Math.sin(2*l0r) - 2*e*Math.sin(mr)
      + 4*e*y*Math.sin(mr)*Math.cos(2*l0r)
      - 0.5*y*y*Math.sin(4*l0r) - 1.25*e*e*Math.sin(2*mr)) * 180/Math.PI * 4;
    const minutes = date.getUTCHours()*60 + date.getUTCMinutes() + date.getUTCSeconds()/60;
    const tst = ((minutes + eq + 4*lon) % 1440 + 1440) % 1440;
    const ha = tst/4 - 180;
    const cosz = Math.sin(lat*rad)*Math.sin(decl)
      + Math.cos(lat*rad)*Math.cos(decl)*Math.cos(ha*rad);
    return 90 - Math.acos(Math.max(-1, Math.min(1, cosz)))/rad;
  }
  function gcKm(a, b, c, d){
    const R=6371, p1=a*Math.PI/180, p2=c*Math.PI/180;
    const dp=p2-p1, dl=(d-b)*Math.PI/180;
    const h=Math.sin(dp/2)**2 + Math.cos(p1)*Math.cos(p2)*Math.sin(dl/2)**2;
    return R*2*Math.asin(Math.min(1, Math.sqrt(h)));
  }
  function chaikin(pts, iter){
    let p = pts;
    for(let k=0;k<iter;k++){
      const out = [];
      for(let i=0;i<p.length;i++){
        const a=p[i], b=p[(i+1)%p.length];
        out.push([a[0]*0.75+b[0]*0.25, a[1]*0.75+b[1]*0.25]);
        out.push([a[0]*0.25+b[0]*0.75, a[1]*0.25+b[1]*0.75]);
      }
      p = out;
    }
    return p;
  }
  function contourLoops(vals, nx, ny, latMin, lonMin, step){
    const segs = [];
    const interp = (p1,p2,v1,v2)=>{
      const t = v1/(v1-v2);
      return [p1[0]+(p2[0]-p1[0])*t, p1[1]+(p2[1]-p1[1])*t];
    };
    for(let i=0;i<nx-1;i++){
      for(let j=0;j<ny-1;j++){
        const la=latMin+i*step, lo=lonMin+j*step;
        const p00=[la,lo], p10=[la,lo+step], p11=[la+step,lo+step], p01=[la+step,lo];
        const v00=vals[i*ny+j], v10=vals[i*ny+j+1];
        const v11=vals[(i+1)*ny+j+1], v01=vals[(i+1)*ny+j];
        const e=[];
        if((v00>0)!==(v10>0)) e.push(interp(p00,p10,v00,v10));
        if((v10>0)!==(v11>0)) e.push(interp(p10,p11,v10,v11));
        if((v11>0)!==(v01>0)) e.push(interp(p11,p01,v11,v01));
        if((v01>0)!==(v00>0)) e.push(interp(p01,p00,v01,v00));
        if(e.length===2) segs.push(e);
        else if(e.length===4){
          const c=(v00+v10+v11+v01)/4;
          if(c>0) segs.push([e[0],e[1]],[e[2],e[3]]);
          else segs.push([e[1],e[2]],[e[3],e[0]]);
        }
      }
    }
    const key = p => p[0].toFixed(7)+','+p[1].toFixed(7);
    const adj = new Map();
    segs.forEach((s,idx)=>{
      [key(s[0]),key(s[1])].forEach(function(k){
        if(!adj.has(k)) adj.set(k,[]);
        adj.get(k).push(idx);
      });
    });
    const used = new Array(segs.length).fill(false);
    const loops = [];
    for(let i=0;i<segs.length;i++){
      if(used[i]) continue;
      used[i]=true;
      const s=segs[i], startKey=key(s[0]);
      let cur=s[1], closed=false;
      const loop=[s[0],s[1]];
      for(let guard=0;guard<20000;guard++){
        if(key(cur)===startKey){ closed=true; break; }
        const cand=(adj.get(key(cur))||[]).find(idx=>!used[idx]);
        if(cand===undefined) break;
        used[cand]=true;
        const t=segs[cand];
        cur=key(t[0])===key(cur)?t[1]:t[0];
        loop.push(cur);
      }
      if(closed && loop.length>6){
        if(key(loop[0])===key(loop[loop.length-1])) loop.pop();
        loops.push(loop);
      }
    }
    return loops;
  }
  function polyArea(pts){
    let a=0;
    for(let i=0;i<pts.length;i++){
      const p=pts[i], q=pts[(i+1)%pts.length];
      a += p[0]*q[1] - q[0]*p[1];
    }
    return Math.abs(a/2);
  }

  /* ---------- 导出 KML / KMZ（可在 Google Earth / 奥维 / QGIS 等打开） ---------- */
  function buildKml(mission, data, rasterHref){
    function esc(s){
      return String(s == null ? '' : s).replace(/[&<>"']/g, function(c){
        return {'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&apos;'}[c];
      });
    }
    const title = mission.missionZh || mission.mission || mission.id || '火箭云可观测范围';
    const desc = esc((mission.utc ? mission.utc + ' UTC' : '') +
      ' · 羽流 ' + data.alt + ' km · ' + data.cells + ' 个网格');
    const styles = '<Style id="obs"><LineStyle><color>ff74bfff</color><width>2</width></LineStyle>' +
      '<PolyStyle><color>3374bfff</color></PolyStyle></Style>' +
      '<Style id="pad"><IconStyle><color>ff74bfff</color><scale>1</scale></IconStyle></Style>';
    let overlay = '';
    if(rasterHref && data.gridBounds){
      const gb = data.gridBounds;
      overlay = '<GroundOverlay><name>可观测性栅格</name><visibility>1</visibility>' +
        '<Icon><href>' + esc(rasterHref) + '</href></Icon><LatLonBox>' +
        '<north>' + gb[1][0].toFixed(6) + '</north><south>' + gb[0][0].toFixed(6) + '</south>' +
        '<east>' + gb[1][1].toFixed(6) + '</east><west>' + gb[0][1].toFixed(6) + '</west>' +
        '<rotation>0</rotation></LatLonBox></GroundOverlay>';
    }
    let pm = '';
    (data.polys || []).forEach(function(poly, i){
      if(!poly || poly.length < 3) return;
      const ring = poly.concat([poly[0]]).map(function(q){
        return q[1].toFixed(6) + ',' + q[0].toFixed(6) + ',0';
      }).join(' ');
      pm += '<Placemark><name>可观测范围 ' + (i+1) + '</name><styleUrl>#obs</styleUrl>' +
        '<Polygon><outerBoundaryIs><LinearRing><coordinates>' + ring +
        '</coordinates></LinearRing></outerBoundaryIs></Polygon></Placemark>';
    });
    pm += '<Placemark><name>' + esc(mission.kind === 'return' ? '着陆点' : '发射场') + '</name>' +
      '<styleUrl>#pad</styleUrl><Point><coordinates>' +
      Number(data.padLon).toFixed(6) + ',' + Number(data.padLat).toFixed(6) + ',0' +
      '</coordinates></Point></Placemark>';
    return '<?xml version="1.0" encoding="UTF-8"?>\n' +
      '<kml xmlns="http://www.opengis.net/kml/2.2"><Document><name>' + esc(title) + '</name>' +
      '<description>' + desc + '</description>' + styles + overlay + pm + '</Document></kml>';
  }

  function downloadBlob(blob, filename){
    const a = document.createElement('a');
    a.href = URL.createObjectURL(blob);
    a.download = filename;
    document.body.appendChild(a);
    a.click();
    a.remove();
    setTimeout(function(){ URL.revokeObjectURL(a.href); }, 4000);
  }

  function exportKml(mission, data){
    downloadBlob(new Blob([buildKml(mission, data, null)],
      {type:'application/vnd.google-earth.kml+xml'}),
      'rocket-cloud-' + String(mission.id || 'visibility') + '.kml');
  }

  /* 极简 ZIP（仅存储、不压缩），用于 KMZ 打包 */
  const CRC_TABLE = (function(){
    const t = new Uint32Array(256);
    for(let n = 0; n < 256; n++){
      let c = n;
      for(let k = 0; k < 8; k++) c = (c & 1) ? (0xEDB88320 ^ (c >>> 1)) : (c >>> 1);
      t[n] = c >>> 0;
    }
    return t;
  })();
  function crc32(u8){
    let c = 0xFFFFFFFF;
    for(let i = 0; i < u8.length; i++) c = CRC_TABLE[(c ^ u8[i]) & 0xFF] ^ (c >>> 8);
    return (c ^ 0xFFFFFFFF) >>> 0;
  }
  function zipStore(files){
    const chunks = [], central = [];
    let offset = 0;
    files.forEach(function(f){
      const name = new TextEncoder().encode(f.name), data = f.data, crc = crc32(data);
      const lh = new Uint8Array(30 + name.length), dv = new DataView(lh.buffer);
      dv.setUint32(0, 0x04034b50, true); dv.setUint16(4, 20, true);
      dv.setUint16(6, 0x0800, true); dv.setUint16(8, 0, true);
      dv.setUint16(10, 0, true); dv.setUint16(12, 0x21, true);
      dv.setUint32(14, crc, true); dv.setUint32(18, data.length, true);
      dv.setUint32(22, data.length, true); dv.setUint16(26, name.length, true);
      dv.setUint16(28, 0, true); lh.set(name, 30);
      chunks.push(lh, data);
      const cd = new Uint8Array(46 + name.length), cv = new DataView(cd.buffer);
      cv.setUint32(0, 0x02014b50, true); cv.setUint16(4, 20, true);
      cv.setUint16(6, 20, true); cv.setUint16(8, 0x0800, true);
      cv.setUint16(10, 0, true); cv.setUint16(12, 0, true);
      cv.setUint16(14, 0x21, true); cv.setUint32(16, crc, true);
      cv.setUint32(20, data.length, true); cv.setUint32(24, data.length, true);
      cv.setUint16(28, name.length, true); cv.setUint16(30, 0, true);
      cv.setUint16(32, 0, true); cv.setUint16(34, 0, true);
      cv.setUint16(36, 0, true); cv.setUint32(38, 0, true);
      cv.setUint32(42, offset, true); cd.set(name, 46);
      central.push(cd);
      offset += lh.length + data.length;
    });
    const cSize = central.reduce(function(a, x){ return a + x.length; }, 0);
    const eocd = new Uint8Array(22), ev = new DataView(eocd.buffer);
    ev.setUint32(0, 0x06054b50, true);
    ev.setUint16(8, files.length, true); ev.setUint16(10, files.length, true);
    ev.setUint32(12, cSize, true); ev.setUint32(16, offset, true);
    const parts = chunks.concat(central, [eocd]);
    let total = 0;
    parts.forEach(function(p){ total += p.length; });
    const out = new Uint8Array(total);
    let pos = 0;
    parts.forEach(function(p){ out.set(p, pos); pos += p.length; });
    return new Blob([out], {type:'application/vnd.google-earth.kmz'});
  }
  function dataUrlBytes(url){
    const bin = atob(String(url).split(',')[1]);
    const u8 = new Uint8Array(bin.length);
    for(let i = 0; i < bin.length; i++) u8[i] = bin.charCodeAt(i);
    return u8;
  }
  function exportKmz(mission, data){
    if(!data.raster){ exportKml(mission, data); return; }
    const xml = buildKml(mission, data, 'files/overlay.png');
    downloadBlob(zipStore([
      {name:'doc.kml', data:new TextEncoder().encode(xml)},
      {name:'files/overlay.png', data:dataUrlBytes(data.raster)}
    ]), 'rocket-cloud-' + String(mission.id || 'visibility') + '.kmz');
  }

  /* ---------- 可观测性栅格 ---------- */
  function obsMap(m){
    const d = utcDate(m.utc);
    if(!d || m.lat===undefined || m.lon===undefined) return null;
    const padLat = Number(m.lat), padLon = Number(m.lon);
    if(!isFinite(padLat) || !isFinite(padLon)) return null;
    const R=6371;
    const hPad = solarElevationJS(d, padLat, padLon);
    const shadowPad = hPad >= 0 ? 0 : R*(1/Math.cos(hPad*Math.PI/180)-1);
    /* 100 km 主发光层入影后，改用 200/400 km 上面级羽流计算可观测范围 */
    const alt = shadowPad >= 200 ? 400 : (shadowPad >= 100 ? 200 : 100);
    const horizon = R*Math.acos(R/(R+alt));
    const maxDist = Math.min(horizon, alt/Math.tan(6*Math.PI/180));
    const step=0.3, latSpan=12, lonSpan=18/Math.max(0.3, Math.cos(padLat*Math.PI/180));
    const latMin=padLat-latSpan, lonMin=padLon-lonSpan;
    const nx=Math.floor(2*latSpan/step)+1;
    const ny=Math.floor(2*lonSpan/step)+1;
    const vals=new Float32Array(nx*ny);
    const scores=new Float32Array(nx*ny);
    let cells=0;
    for(let i=0;i<nx;i++){
      const la=latMin+i*step;
      for(let j=0;j<ny;j++){
        const lo=lonMin+j*step;
        const hObs=solarElevationJS(d, la, lo);
        const dist=gcKm(padLat,padLon,la,lo);
        const margin=Math.min(-1-hObs, (alt-shadowPad)/10, (maxDist-dist)/100, (hObs+18)/10);
        vals[i*ny+j]=margin;
        if(margin>0){
          cells++;
          const dark=Math.max(0, Math.min(1, (-1-hObs)/17));
          const prox=Math.max(0, Math.min(1, 1-dist/maxDist));
          const illum=Math.max(0, Math.min(1, (alt-shadowPad)/alt));
          scores[i*ny+j]=0.5*dark + 0.4*prox + 0.1*illum;
        }else{
          scores[i*ny+j]=-1;
        }
      }
    }
    function contourPolys(v){
      return contourLoops(v,nx,ny,latMin,lonMin,step)
        .filter(function(p){ return polyArea(p) > step*step*1.2; })
        .map(function(p){
          return chaikin(p,3).map(function(q){ return [+q[0].toFixed(5), +q[1].toFixed(5)]; });
        });
    }
    const polys=contourPolys(vals);
    const RW=420, RH=280;
    const cv=document.createElement('canvas');
    cv.width=RW; cv.height=RH;
    const ctx=cv.getContext('2d');
    const img=ctx.createImageData(RW,RH);
    const stops=[[0,[111,91,214]],[0.32,[168,111,201]],[0.5,[226,154,99]],
                 [0.68,[255,191,116]],[0.84,[169,227,162]],[1,[232,255,216]]];
    function palette(v){
      v=Math.max(0,Math.min(1,v));
      for(let i=1;i<stops.length;i++){
        if(v<=stops[i][0]){
          const a=stops[i-1], b=stops[i];
          const t=(v-a[0])/Math.max(1e-6,b[0]-a[0]);
          return [a[1][0]+(b[1][0]-a[1][0])*t,
                  a[1][1]+(b[1][1]-a[1][1])*t,
                  a[1][2]+(b[1][2]-a[1][2])*t];
        }
      }
      return stops[stops.length-1][1];
    }
    function sampleAt(arr, fi, fj){
      const i0=Math.max(0,Math.min(nx-1,Math.floor(fi))), j0=Math.max(0,Math.min(ny-1,Math.floor(fj)));
      const i1=Math.min(nx-1,i0+1), j1=Math.min(ny-1,j0+1);
      const ti=fi-i0, tj=fj-j0;
      return arr[i0*ny+j0]*(1-ti)*(1-tj) + arr[i1*ny+j0]*ti*(1-tj)
            + arr[i0*ny+j1]*(1-ti)*tj + arr[i1*ny+j1]*ti*tj;
    }
    for(let py=0;py<RH;py++){
      const fi=(1-py/(RH-1))*(nx-1);
      for(let px=0;px<RW;px++){
        const fj=(px/(RW-1))*(ny-1);
        const v=sampleAt(vals,fi,fj);
        const alpha=Math.max(0,Math.min(1,v*1.6))*0.72;
        const idx=(py*RW+px)*4;
        if(alpha<=0.002){ img.data[idx+3]=0; continue; }
        const rgb=palette(sampleAt(scores,fi,fj));
        img.data[idx]=rgb[0]; img.data[idx+1]=rgb[1]; img.data[idx+2]=rgb[2];
        img.data[idx+3]=Math.round(alpha*255);
      }
    }
    /* 沿可观测范围外缘描一圈亮边：颜色渐隐到 0 时仍能看清界限 */
    const amask=new Uint8Array(RW*RH);
    for(let i=0;i<RW*RH;i++) amask[i]=img.data[i*4+3];
    for(let py=0;py<RH;py++){
      for(let px=0;px<RW;px++){
        const i=py*RW+px;
        if(!amask[i]) continue;
        const edge = px===0 || py===0 || px===RW-1 || py===RH-1 ||
          !amask[i-1] || !amask[i+1] || !amask[i-RW] || !amask[i+RW];
        if(!edge) continue;
        const idx=i*4;
        img.data[idx]=255; img.data[idx+1]=208; img.data[idx+2]=148; img.data[idx+3]=240;
      }
    }
    ctx.putImageData(img,0,0);
    let minLa=padLat-6, maxLa=padLat+6, minLo=padLon-8, maxLo=padLon+8;
    polys.forEach(function(p){
      p.forEach(function(q){
        minLa=Math.min(minLa,q[0]); maxLa=Math.max(maxLa,q[0]);
        minLo=Math.min(minLo,q[1]); maxLo=Math.max(maxLo,q[1]);
      });
    });
    const pa=(maxLa-minLa)*0.12, po=(maxLo-minLo)*0.12;
    minLa-=pa; maxLa+=pa; minLo-=po; maxLo+=po;
    return {
      cells: cells,
      polys: polys,
      raster: cv.toDataURL('image/png'),
      padLat: padLat,
      padLon: padLon,
      gridBounds: [[latMin,lonMin],[latMin+2*latSpan,lonMin+2*lonSpan]],
      bounds: [[minLa,minLo],[maxLa,maxLo]],
      horizon: Math.round(maxDist),
      alt: alt
    };
  }

  /* ---------- 页面 ---------- */
  const VIEW = window.MAP_VIEW || 'obs';
  let obsState = null;
  const qs = new URLSearchParams(location.search);
  const MISSIONS = (window.FORECAST && window.FORECAST.missions) || [];
  let m = MISSIONS.find(function(x){ return String(x.id) === String(qs.get('id')); });
  if(!m && qs.get('k')){
    const k = String(qs.get('k'));
    m = MISSIONS.find(function(x){
      const lu = x.launchUrl || '';
      return lu.indexOf('id=' + k) >= 0 || lu.indexOf('id=' + encodeURIComponent(k)) >= 0;
    });
  }
  if(!m && qs.get('name')){
    const nm = String(qs.get('name'));
    m = MISSIONS.find(function(x){ return (x.missionZh || '') === nm || (x.mission || '') === nm; });
  }
  if(!m) m = MISSIONS.find(function(x){ return !x.past; }) || MISSIONS[0];

  const $ = function(id){ return document.getElementById(id); };
  if(!m){
    if($('map')) $('map').innerHTML = '<div class="empty">未找到任务数据</div>';
    return;
  }

  function bjTime(m){
    const d = utcDate(m.utc);
    if(!d) return m.localFull || m.date || '时间待定';
    const t = new Date(d.getTime() + 8*3600*1000);
    const p = function(n){ return String(n).padStart(2,'0'); };
    return t.getUTCFullYear() + '-' + p(t.getUTCMonth()+1) + '-' + p(t.getUTCDate())
      + ' ' + p(t.getUTCHours()) + ':' + p(t.getUTCMinutes()) + ' 北京';
  }

  document.title = (m.missionZh || m.mission || '任务') + ' · ' + (VIEW === 'obs' ? '地面可观测范围' : 'NOTAM 弹道方向');
  if($('m-title')) $('m-title').textContent = m.missionZh || m.mission || '任务';
  if($('m-sub')) $('m-sub').textContent =
    [m.rocketZh || m.rocket, m.siteZh || m.site, bjTime(m)].filter(Boolean).join(' · ');

  const badge = $('m-badge');
  if(badge){
    if(VIEW === 'obs'){
      const lv = String(m.level || '—');
      const graded = /^[A-Ea-e]$/.test(lv);
      badge.textContent = (graded ? lv.toUpperCase() + ' 级' : lv)
        + (m.score !== undefined ? ' · ' + m.score + '/100' : '');
      badge.className = 'badge' + (graded ? ' lv-' + lv.toLowerCase() : '');
    }else{
      const conf = (m.dir && m.dir.confidence) || '—';
      badge.textContent = (m.direction || '—') + ' · 置信度 ' + conf;
      badge.className = 'badge';
    }
  }

  if(!window.L){
    if($('map')) $('map').innerHTML = '<div class="empty">地图组件加载失败</div>';
    return;
  }

  const map = L.map('map', {zoomControl:true, attributionControl:true, worldCopyJump:true});
  map.zoomControl.setPosition('bottomright');

  /* 底图可切换：城市名随底图/注记显示 */
  const gaode = function(style){
    return L.tileLayer('https://webst0{s}.is.autonavi.com/appmaptile?style=' + style + '&x={x}&y={y}&z={z}',
      {subdomains:'1234', maxZoom:18, attribution:'影像 © 高德地图'});
  };
  const bases = {
    '影像 + 注记': L.layerGroup([gaode(6), gaode(8)]),
    '高德路网': L.tileLayer(
      'https://webrd0{s}.is.autonavi.com/appmaptile?lang=zh_cn&size=1&scale=1&style=8&x={x}&y={y}&z={z}',
      {subdomains:'1234', maxZoom:18, attribution:'© 高德地图'}),
    'OpenStreetMap': L.tileLayer('https://tile.openstreetmap.org/{z}/{x}/{y}.png',
      {maxZoom:19, attribution:'© OpenStreetMap contributors'})
  };
  let baseName = '影像 + 注记';
  try{ baseName = localStorage.getItem('rc_map_base') || baseName; }catch(e){}
  if(!bases[baseName]) baseName = '影像 + 注记';
  bases[baseName].addTo(map);

  const tools = document.createElement('div');
  tools.className = 'map-tools';
  tools.innerHTML = '<div class="mt-group" id="mt-base">' +
      '<button data-base="影像 + 注记" title="高德卫星影像 + 注记">影像</button>' +
      '<button data-base="高德路网" title="高德路网，含中文城市名">路网</button>' +
      '<button data-base="OpenStreetMap" title="OpenStreetMap，含城市名">OSM</button>' +
    '</div>' +
    (VIEW === 'obs' ? '<div class="mt-group mt-exp">' +
      '<button id="mt-kml" title="KML：范围轮廓，可在其它地图打开">KML</button>' +
      '<button id="mt-kmz" title="KMZ：范围轮廓 + 可观测性栅格图片">KMZ</button></div>' : '');
  $('map').appendChild(tools);

  function setBase(name){
    if(!bases[name]) return;
    if(name !== baseName){
      if(bases[baseName]) map.removeLayer(bases[baseName]);
      bases[name].addTo(map);
      baseName = name;
      try{ localStorage.setItem('rc_map_base', name); }catch(_){}
    }
    tools.querySelectorAll('[data-base]').forEach(function(b){
      b.classList.toggle('on', b.dataset.base === name);
    });
  }
  tools.querySelectorAll('[data-base]').forEach(function(b){
    b.addEventListener('click', function(){ setBase(b.dataset.base); });
  });
  setBase(baseName);

  const kmlBtn = document.getElementById('mt-kml');
  if(kmlBtn) kmlBtn.addEventListener('click', function(){
    if(!obsState || !obsState.data.cells){
      alert('当前任务没有可导出的观测范围。');
      return;
    }
    if(!(obsState.data.polys || []).length){
      alert('该任务的范围边界未闭合，KML 无法生成多边形，请改用 KMZ 导出栅格。');
      return;
    }
    exportKml(obsState.m, obsState.data);
  });
  const kmzBtn = document.getElementById('mt-kmz');
  if(kmzBtn) kmzBtn.addEventListener('click', function(){
    if(!obsState || !obsState.data.cells){
      alert('当前任务没有可导出的观测范围。');
      return;
    }
    exportKmz(obsState.m, obsState.data);
  });

  const padTip = {permanent:true, direction:'top', offset:[0,-9], className:'pad-tip'};
  const note = $('note');

  if(VIEW === 'notam'){
    const d = m.dir || {};
    const polys = (d.polygons || []).filter(function(p){ return p && p.length >= 3; });
    if(!polys.length){
      if(note){
        note.textContent = m.past
          ? '历史任务的临时限制区 NOTAM 已过期，无可回溯范围。'
          : '未匹配到可用的 NOTAM 危险区数据。';
        note.hidden = false;
      }
    }else{
      const centers = [];
      polys.forEach(function(poly, i){
        L.polygon(poly, {
          color:'#61f2d6', weight:1.4, opacity:0.9,
          fillColor:'#61f2d6', fillOpacity:0.13, interactive:false, smoothFactor:0.4
        }).addTo(map);
        let cla = 0, clo = 0;
        poly.forEach(function(q){ cla += q[0]; clo += q[1]; });
        const c = [cla/poly.length, clo/poly.length];
        centers.push(c);
        L.marker(c, {interactive:false, icon:L.divIcon({
          className:'notam-num', html:String(i+1), iconSize:[16,16], iconAnchor:[8,8]
        })}).addTo(map);
      });
      /* 弹道线取 NOTAM 危险区中心的连线，由近及远 */
      if(centers.length){
        const chain = centers.slice().sort(function(a, b){
          return gcKm(m.lat, m.lon, a[0], a[1]) - gcKm(m.lat, m.lon, b[0], b[1]);
        });
        L.polyline([[m.lat, m.lon]].concat(chain), {
          color:'#ffbf74', weight:1.6, dashArray:'5 6', interactive:false
        }).addTo(map);
      }
      L.circleMarker([m.lat, m.lon], {
        radius:5, color:'#05060a', weight:1.6, fillColor:'#ffbf74', fillOpacity:1
      }).addTo(map).bindTooltip(m.kind === 'return' ? '着陆点' : '发射场', padTip);
      const pts = polys.reduce(function(a,p){ return a.concat(p); }, []).concat([[m.lat, m.lon]]);
      map.fitBounds(L.latLngBounds(pts), {padding:[34,34], maxZoom:9});
    }
  }else{
    if(m.kind === 'return'){
      if(note){ note.textContent = '返回/着陆任务不适用地面可观测范围。'; note.hidden = false; }
      map.setView([m.lat, m.lon], 4);
    }else{
      const data = obsMap(m);
      obsState = data ? {m:m, data:data} : null;
      if(!data){
        if(note){ note.textContent = '该任务缺少发射时刻或坐标，无法计算。'; note.hidden = false; }
        map.setView([20,110], 3);
      }else{
        L.imageOverlay(data.raster, data.gridBounds, {opacity:0.95, interactive:false}).addTo(map);
        data.polys.forEach(function(poly){
          L.polygon(poly, {
            fill:false, color:'#ffbf74', weight:1.1, opacity:0.85,
            interactive:false, smoothFactor:0.4
          }).addTo(map);
        });
        L.circleMarker([data.padLat, data.padLon], {
          radius:5, color:'#05060a', weight:1.6, fillColor:'#ffbf74', fillOpacity:1
        }).addTo(map).bindTooltip('发射场', padTip);
        if(data.polys.length) map.fitBounds(data.bounds, {padding:[34,34]});
        else map.setView([data.padLat, data.padLon], 5);
        const cover = $('cover');
        if(cover) cover.textContent = data.cells
          ? data.cells + ' 个网格可观测 · 羽流 ' + data.alt + ' km 可见半径 ' + data.horizon + ' km'
          : '该时刻发射场附近无满足条件的可见区';
        if(!data.cells && note){
          note.textContent = '该时刻太阳高度与距离条件不满足，地面看不到被照亮的羽流。';
          note.hidden = false;
        }
        const legend = $('legend');
        if(legend && !data.cells) legend.hidden = true;
      }
    }
  }

  setTimeout(function(){ map.invalidateSize(); }, 80);
  window.addEventListener('resize', function(){ map.invalidateSize(); });
  window.addEventListener('orientationchange', function(){ setTimeout(function(){ map.invalidateSize(); }, 260); });
})();
