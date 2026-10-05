/* PongPing's original geometry, with separate rigid bodies for a recorded rally. */
(() => {
  'use strict';
  const asset=window.PongPingMeshData;
  const palette={
    '#2456a8':'#a2b9ae', '#f2f2ee':'#fff4df', '#141620':'#6f8a7b', '#2a2d38':'#9bb4a6',
    '#1e2a48':'#acbdb0', '#8a8f99':'#d7dace', '#eed2a4':'#e9d4af', '#c9a06a':'#c7ad85',
    '#7d4f2b':'#a68a63', '#c8202b':'#ff7159', '#8c1f26':'#d95846', '#1a1a1f':'#c4cbb9',
    '#30303f':'#738c7c', '#ff7a30':'#ff7159', '#4fe3ff':'#fff4df'
  };
  window.PongPingModel=(theme,narrow=false)=>{
    const points=[],positions=[],indices=[],objectParts=[];
    function add(name,body,at=[0,0,0]){
      const model=asset.models[name],offset=positions.length/3,cells=new Set();
      for(let i=0;i<model.points.length;i+=7){
        const v=model.points.slice(i,i+7),p=v.slice(0,3).map(n=>n/asset.precision),n=v.slice(3,6).map(n=>n/asset.precision);
        // Paddle faces already share a coarse Cartesian lattice: leave its
        // regular dot matrix intact rather than merging samples into cells.
        const white=asset.colors[v[6]]==='#f2f2ee';
        const spacing=body?(name==='ball'?.004:0):narrow&&!white?(name==='table'?.05:.027):0;
        if(spacing){const cell=p.map(x=>Math.round(x/spacing)).join(',')+':'+v[6]+':'+n.map(x=>Math.round(x)).join(',');if(cells.has(cell))continue;cells.add(cell);}
        let color=palette[asset.colors[v[6]]]||'#e5edab';
        if(body===2&&['#c8202b','#8c1f26'].includes(asset.colors[v[6]]))color='#f3edcf';
        if(theme==='plain'&&['#ff7159','#d95846'].includes(color))color='#d2b582';
        points.push({x:p[0]+at[0],y:p[1]+at[1],z:p[2]+at[2],nx:n[0],ny:n[1],nz:n[2],
          color,size:!body&&white?1.0:name==='table'?(narrow?.67:.56):name==='net'?.52:name==='paddle'?.48:.68,opacity:1,shell:n.some(x=>x!==0),objectPart:body});
      }
      for(let i=0;i<model.positions.length;i+=3){positions.push(...model.positions.slice(i,i+3).map((n,k)=>n/asset.precision+at[k]));objectParts.push(body);}
      indices.push(...model.indices.map(i=>i+offset));
    }
    add('table',0);add('net',0,[0,.76-.06,0]);add('paddle',1);add('paddle',2);add('ball',3);
    // A quiet dotted court surrounds the regulation table.
    for(let i=0;i<=100;i++){
      const z=-2.15+4.3*i/100,x=-1.4+2.8*i/100;
      for(const p of [[-1.4,.005,z],[1.4,.005,z],[x,.005,-2.15],[x,.005,2.15]])
        points.push({x:p[0],y:p[1],z:p[2],color:theme==='jam'?'#ed7059':'#8fa58f',opacity:.26,size:.52});
    }
    return {points,mesh:{positions,indices,objectParts},worldOffset:[0,-.64,0]};
  };
})();
