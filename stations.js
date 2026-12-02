/* 中国空间站 / 国际空间站参考轨道
   TLE 快照（Space-Track via SatNOGS，2026-12-01），J2 交点退行推算到页面日期。
   仅作三维参考，不代表实时星历。 */
window.STATIONS = {
  generated_at: '2026-12-02T05:00:00Z',
  stations: [
    {
      id: 'css', name: '中国空间站', short: 'CSS', norad: 48274,
      epoch: '2026-12-01T04:58:27Z',
      inc: 41.4709, raan: 26.9582, ecc: 0.0009163,
      argp: 329.4157, ma: 30.6146, n: 15.59885294,
      color: '#ff8a5c',
      tle: [
        '1 48274U 21035A   26335.20726132  .00013954  00000-0  17199-3 0  9990',
        '2 48274  41.4709  26.9582 0009163 329.4157  30.6146 15.59885294319250'
      ]
    },
    {
      id: 'iss', name: '国际空间站', short: 'ISS', norad: 25544,
      epoch: '2026-12-01T21:49:48Z',
      inc: 51.6311, raan: 190.0513, ecc: 0.0007429,
      argp: 83.4733, ma: 276.7102, n: 15.49679019,
      color: '#7fd4ff',
      tle: [
        '1 25544U 98067A   26335.90958545  .00005323  00000-0  10229-3 0  9994',
        '2 25544  51.6311 190.0513 0007429  83.4733 276.7102 15.49679019597757'
      ]
    }
  ]
};

/* 以页面日期推算圆轨道一圈（ECEF 米），返回 {pts, altKm, periodMin} */
window.stationOrbit = function(st, when){
  const D = Math.PI / 180, MU = 398600.4418e9, ER = 6378137, J2 = 1.08262668e-3;
  const n = st.n * 2 * Math.PI / 86400;
  const a = Math.cbrt(MU / (n * n));
  const inc = st.inc * D;
  const date = (when instanceof Date && isFinite(when)) ? when : new Date();
  const dt = (date.getTime() - Date.parse(st.epoch)) / 1000;
  const raan = st.raan * D
    - 1.5 * n * J2 * Math.pow(ER / a, 2) * Math.cos(inc) * dt / Math.pow(1 - st.ecc * st.ecc, 2);
  const jd = date.getTime() / 86400000 + 2440587.5;
  const gmst = (280.46061837 + 360.98564736629 * (jd - 2451545.0)) * D;
  const cO = Math.cos(raan), sO = Math.sin(raan), ci = Math.cos(inc), si = Math.sin(inc);
  const P = [cO, sO, 0], Q = [-sO * ci, cO * ci, si];
  const pts = [];
  for(let u = 0; u <= 360; u += 2){
    const t = u * D, c = Math.cos(t), s = Math.sin(t);
    const x = a * (P[0] * c + Q[0] * s);
    const y = a * (P[1] * c + Q[1] * s);
    const z = a * (P[2] * c + Q[2] * s);
    pts.push([
      Math.cos(gmst) * x + Math.sin(gmst) * y,
      -Math.sin(gmst) * x + Math.cos(gmst) * y,
      z
    ]);
  }
  return { pts: pts, altKm: (a - ER) / 1000, periodMin: 2 * Math.PI / n / 60 };
};
