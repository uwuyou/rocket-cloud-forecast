/* 中国空间站 / 国际空间站实时参考轨道
   页面加载时从 TLE API 取最新两行根数，用 satellite.js（SGP4）推算当前轨道与位置；
   请求失败时回退到内置 TLE 快照。仅作三维参考，不用于定轨。 */
window.STATIONS = {
  generated_at: '2026-12-02T05:00:00Z',
  tle_api: 'https://tle.ivanstanojevic.me/api/tle/',
  stations: [
    {
      id: 'css', name: '中国空间站', short: 'CSS', norad: 48274,
      color: '#ff8a5c',
      tle: [
        '1 48274U 21035A   26335.20726132  .00013954  00000-0  17199-3 0  9990',
        '2 48274  41.4709  26.9582 0009163 329.4157  30.6146 15.59885294319250'
      ]
    },
    {
      id: 'iss', name: '国际空间站', short: 'ISS', norad: 25544,
      color: '#7fd4ff',
      tle: [
        '1 25544U 98067A   26335.90958545  .00005323  00000-0  10229-3 0  9994',
        '2 25544  51.6311 190.0513 0007429  83.4733 276.7102 15.49679019597757'
      ]
    }
  ]
};

window.initStationOrbits = function(viewer){
  const C = window.Cesium, S = window.satellite;
  if(!C || !S || !viewer) return;
  const stations = (window.STATIONS && window.STATIONS.stations) || [];
  if(!stations.length) return;
  const state = {};

  function ecefNow(satrec, date, gmst){
    const pv = S.propagate(satrec, date);
    if(!pv || !pv.position) return null;
    const e = S.eciToEcf(pv.position, gmst);
    return new C.Cartesian3(e.x * 1000, e.y * 1000, e.z * 1000);
  }

  function ring(satrec, date, gmst, periodMin){
    const pts = [], N = 180;
    for(let i = 0; i <= N; i++){
      const t = date.getTime() + (periodMin * i / N) * 60000;
      const pv = S.propagate(satrec, new Date(t));
      if(!pv || !pv.position) continue;
      const e = S.eciToEcf(pv.position, gmst);
      pts.push(new C.Cartesian3(e.x * 1000, e.y * 1000, e.z * 1000));
    }
    if(pts.length > 1) pts[pts.length - 1] = pts[0];
    return pts;
  }

  function rebuild(st){
    const s = state[st.id];
    if(!s) return;
    const now = new Date();
    const satrec = S.twoline2satrec(s.tle.line1, s.tle.line2);
    const gmst = S.gstime(now);
    const periodMin = 2 * Math.PI / satrec.no;
    s.satrec = satrec;
    const pts = ring(satrec, now, gmst, periodMin);
    if(s.ring){
      s.ring.polyline.positions = pts;
    }else{
      s.ring = viewer.entities.add({
        polyline:{
          positions:pts, width:1.15, arcType:C.ArcType.NONE,
          material:new C.PolylineDashMaterialProperty({
            color:C.Color.fromCssColorString(st.color).withAlpha(.5), dashLength:10
          })
        }
      });
    }
    const pos = ecefNow(satrec, now, gmst);
    if(!pos) return;
    if(s.marker){
      s.marker.position = pos;
    }else{
      s.marker = viewer.entities.add({
        position:pos,
        point:{
          pixelSize:5, color:C.Color.fromCssColorString(st.color),
          outlineColor:C.Color.fromCssColorString('#07090f'), outlineWidth:1.5
        },
        label:{
          text:st.name, font:'11px "Noto Sans SC", "Microsoft YaHei", sans-serif',
          fillColor:C.Color.fromCssColorString(st.color).withAlpha(.95),
          showBackground:true,
          backgroundColor:C.Color.fromCssColorString('#07090f').withAlpha(.65),
          backgroundPadding:new C.Cartesian2(5,2),
          pixelOffset:new C.Cartesian2(0,-12), scale:.85
        }
      });
    }
  }

  stations.forEach(function(st){
    state[st.id] = { tle:{ line1:st.tle[0], line2:st.tle[1] } };
    rebuild(st);
    fetch(window.STATIONS.tle_api + st.norad, { cache:'no-store' })
      .then(function(r){ return r.ok ? r.json() : null; })
      .then(function(j){
        if(j && j.line1 && j.line2){
          state[st.id].tle = { line1:j.line1, line2:j.line2 };
          rebuild(st);
        }
      })
      .catch(function(){});
  });

  setInterval(function(){
    const now = new Date();
    stations.forEach(function(st){
      const s = state[st.id];
      if(!s || !s.satrec || !s.marker) return;
      const pos = ecefNow(s.satrec, now, S.gstime(now));
      if(pos) s.marker.position = pos;
    });
  }, 1000);

  setInterval(function(){ stations.forEach(rebuild); }, 60000);
};
