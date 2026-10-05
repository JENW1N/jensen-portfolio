/* PongPing's own procedural assets, sampled at build time and composed as a rally. */
(() => {
  'use strict';
  const asset = window.PongPingMeshData;
  const palettes = {
    plain: { '#2456a8':'#70a8a8', '#f2f2ee':'#e5edab', '#141620':'#638c79', '#2a2d38':'#91bfa0', '#1e2a48':'#72a496', '#8a8f99':'#b0c7b1', '#eed2a4':'#e5d3a0', '#c9a06a':'#cba976', '#7d4f2b':'#9c8357', '#c8202b':'#cba976', '#8c1f26':'#997753', '#1a1a1f':'#83ab98', '#30303f':'#638878', '#ff7a30':'#cba976', '#4fe3ff':'#9fd4c3' },
    jam: { '#2456a8':'#73b2bf', '#f2f2ee':'#f0edcb', '#141620':'#76958d', '#2a2d38':'#9aaea1', '#1e2a48':'#82a7a3', '#8a8f99':'#b7c6b6', '#eed2a4':'#e4c798', '#c9a06a':'#d0a371', '#7d4f2b':'#997047', '#c8202b':'#f47b6d', '#8c1f26':'#b44943', '#1a1a1f':'#89a59f', '#30303f':'#698880', '#ff7a30':'#f47b6d', '#4fe3ff':'#b3d6c6' }
  };
  function rotation([x,y,z]) {
    const sx=Math.sin(x),cx=Math.cos(x),sy=Math.sin(y),cy=Math.cos(y),sz=Math.sin(z),cz=Math.cos(z);
    return p => {
      const a=[p[0],p[1]*cx-p[2]*sx,p[1]*sx+p[2]*cx];
      const b=[a[0]*cy+a[2]*sy,a[1],-a[0]*sy+a[2]*cy];
      return [b[0]*cz-b[1]*sz,b[0]*sz+b[1]*cz,b[2]];
    };
  }
  function rally(theme) {
    const points=[],positions=[],indices=[],palette=palettes[theme];
    function place(name,scale,at,angles=[0,0,0]) {
      const model=asset.models[name],rotate=rotation(angles),offset=positions.length/3;
      const transform=p=>rotate(p).map((v,i)=>v*scale+at[i]);
      for(let i=0;i<model.points.length;i+=7) {
        const values=model.points.slice(i,i+7),p=transform(values.slice(0,3).map(v=>v/asset.precision));
        const n=rotate(values.slice(3,6).map(v=>v/asset.precision));
        points.push({x:p[0],y:p[1],z:p[2],nx:n[0],ny:n[1],nz:n[2],color:palette[asset.colors[values[6]]]||asset.colors[values[6]],size:name==='table'?.61:name==='net'?.55:.73,opacity:1,shell:n.some(v=>v!==0),part:'rally'});
      }
      for(let i=0;i<model.positions.length;i+=3)positions.push(...transform(model.positions.slice(i,i+3).map(v=>v/asset.precision)));
      indices.push(...model.indices.map(i=>i+offset));
    }
    // These are display scales, not claims about regulation proportions between objects.
    // The underlying table, fitted-rubber racket, and banded ball shapes are unchanged.
    place('table',.88,[0,-.97,-.40]);
    place('net',.88,[0,-.97+.88*(.76-.06),-.40]);
    place('paddle',7.2,[-.80,.53,.18],[.10,-.12,.58]);
    place('paddle',7.2,[.84,.26,.24],[-.12,Math.PI-.20,-.61]);
    place('ball',9.0,[.13,1.15,.42],[.30,0,-.65]);
    // A dotted arc evokes the game's spin; this is a composed illustration, not a simulation.
    const controls=[[-.85,.58,.30],[-.58,1.65,-.02],[.76,1.56,.08],[.90,.36,.30]];
    for(let i=0;i<100;i++) {
      const t=i/99,u=1-t,p=[0,1,2].map(k=>u*u*u*controls[0][k]+3*u*u*t*controls[1][k]+3*u*t*t*controls[2][k]+t*t*t*controls[3][k]);
      points.push({x:p[0],y:p[1],z:p[2],color:theme==='jam'?'#f47b6d':'#91bfa0',size:.67,opacity:.3+.45*Math.sin(Math.PI*t),part:'wake'});
    }
    return {points,mesh:{positions,indices,part:'rally'},sculpted:true,physical:true,
      yaw:-.20,pitch:.30,fit:{width:3.85,height:3.35},sway:.14,dotScale:1.12};
  }
  window.ProjectModels.pongping=()=>rally('plain');
  window.ProjectModels['pongping-jam']=()=>rally('jam');
})();
