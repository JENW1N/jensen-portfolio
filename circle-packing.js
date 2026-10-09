/* SVG explorer. Coordinates come only from the checked radical constructions. */
(() => {
  'use strict';
  const rows=window.ResearchData.circles;
  let chosen=20,showGraph=false,showLabels=false;
  window.MathControls.circlePacking=()=>`<div class="packing-switch" role="group" aria-label="Number of unit disks">${rows.map(row=>`<button type="button" data-packing-count="${row.n}" aria-pressed="${row.n===chosen}"><strong>${row.n}</strong><span>disks</span></button>`).join('')}</div>`;
  const stage=()=>`<div class="packing-explorer"><div class="packing-topline"><span>EXACT CONSTRUCTION</span><span>UNIT RADIUS / 1</span></div><svg class="packing-svg" viewBox="0 0 640 640" role="group" aria-label="Interactive circle packing"></svg><div class="packing-options"><label><input type="checkbox" data-packing-graph ${showGraph?'checked':''}>Contact graph</label><label><input type="checkbox" data-packing-labels ${showLabels?'checked':''}>Labels</label></div><div class="packing-inspector" aria-live="polite"></div><div class="packing-metrics"><div><span>CONTAINER RADIUS</span><strong data-radius></strong></div><div><span>AREA FILLED</span><strong data-density></strong></div></div></div>`;
  const gallery=()=>`<div class="packing-catalog"><p class="eyebrow">The four constructions</p><div class="packing-catalog-grid">${rows.map(row=>{
    const scale=49/row.radius;
    return `<button type="button" class="packing-thumbnail" data-packing-count="${row.n}" aria-pressed="${row.n===chosen}" aria-label="Inspect the ${row.n}-disk construction"><svg viewBox="0 0 120 120" aria-hidden="true"><circle class="mini-rim" cx="60" cy="60" r="49"/>${row.points.map(([x,y],i)=>`<circle class="${row.wall.includes(i)?'mini-boundary':'mini-interior'}" cx="${60+x*scale}" cy="${60-y*scale}" r="${scale}"/>`).join('')}</svg><span class="packing-thumb-title">${row.n}<small>disks</small></span><span class="packing-thumb-radius">R ≈ ${row.radius.toFixed(9)}</span></button>`;
  }).join('')}</div></div>`;
  function mount(root) {
    const explorer=root.querySelector('.packing-explorer');if(!explorer)return;
    const figure=explorer.closest('figure'),entry=explorer.closest('.math-entry'),svg=explorer.querySelector('svg'),out=figure.querySelector('.math-readout');
    let row,active=null,pinned=null;
    function inspect(index) {
      active=index;
      const neighbors=new Set(index===null?[]:row.contacts.filter(edge=>edge.includes(index)).flat());
      svg.querySelectorAll('[data-disk]').forEach(g=>{
        const id=Number(g.dataset.disk);
        g.classList.toggle('is-active',id===index);
        g.classList.toggle('is-neighbor',id!==index&&neighbors.has(id));
        g.classList.toggle('is-dimmed',index!==null&&!neighbors.has(id)&&id!==index);
        g.setAttribute('aria-pressed',String(id===pinned));
      });
      svg.querySelectorAll('[data-edge]').forEach(line=>line.classList.toggle('is-incident',index!==null&&line.dataset.edge.split('-').map(Number).includes(index)));
      explorer.classList.toggle('has-selection',index!==null);
      const inspector=explorer.querySelector('.packing-inspector');
      if(index===null) {
        inspector.innerHTML='<span class="packing-key"><i></i> Boundary <i></i> Interior</span><span>Hover or tap a disk to explore</span>';
      } else {
        const count=row.contacts.filter(c=>c.includes(index)).length;
        inspector.textContent=`${row.labels[index]} · ${count} disk contact${count===1?'':'s'} · ${row.wall.includes(index)?'touches the container':count===0?'interior rattler':'interior disk'}`;
      }
    }
    function render(n) {
      chosen=n;row=rows.find(r=>r.n===n);active=null;pinned=null;
      entry.querySelectorAll('[data-packing-count]').forEach(b=>b.setAttribute('aria-pressed',String(Number(b.dataset.packingCount)===n)));
      const scale=268/row.radius,project=([x,y])=>[320+x*scale,320-y*scale];
      const ticks=Array.from({length:120},(_,i)=>{
        const angle=i*Math.PI/60,len=i%10===0?8:i%5===0?5:2;
        return `<line x1="${320+284*Math.sin(angle)}" y1="${320+284*Math.cos(angle)}" x2="${320+(284+len)*Math.sin(angle)}" y2="${320+(284+len)*Math.cos(angle)}"/>`;
      }).join('');
      const disks=row.points.map((p,i)=>{
        const [x,y]=project(p),wall=row.wall.includes(i),contacts=row.contacts.filter(e=>e.includes(i)).length;
        return `<g class="packing-disk ${wall?'boundary':'interior'} ${contacts===0?'rattler':''}" data-disk="${i}" role="button" tabindex="0" aria-label="Disk ${row.labels[i]}, ${contacts} disk contacts, ${wall?'touches container':'interior'}. Select to highlight contacts." aria-pressed="false"><circle class="disk-body" cx="${x}" cy="${y}" r="${scale}"/><circle class="disk-center" cx="${x}" cy="${y}" r="2"/><text x="${x}" y="${y}" dy=".35em">${row.labels[i]}</text></g>`;
      }).join('');
      const edges=row.contacts.map(([a,b])=>{
        const A=project(row.points[a]),B=project(row.points[b]);
        return `<line data-edge="${a}-${b}" x1="${A[0]}" y1="${A[1]}" x2="${B[0]}" y2="${B[1]}"/>`;
      }).join('');
      const contacts=row.contacts.map(([a,b])=>{const A=project(row.points[a]),B=project(row.points[b]);return `<circle cx="${(A[0]+B[0])/2}" cy="${(A[1]+B[1])/2}" r="2.4"/>`;}).join('');
      svg.setAttribute('aria-label',`${n} unit disks in a circular container of radius ${row.radius.toFixed(12)}. ${row.contacts.length} disk contacts and ${row.wall.length} wall contacts.`);
      svg.innerHTML=`<defs><radialGradient id="packing-field"><stop stop-color="#205745"/><stop offset="1" stop-color="#103a30"/></radialGradient><radialGradient id="packing-wall" cx="35%" cy="28%" r="90%"><stop stop-color="#aabc7330"/><stop offset="1" stop-color="#aabc7304"/></radialGradient><radialGradient id="packing-inner" cx="30%" cy="25%" r="85%"><stop stop-color="#88c7b43b"/><stop offset="1" stop-color="#34695d0b"/></radialGradient></defs><g class="packing-registration">${ticks}<path d="M16 320h13M611 320h13M320 16v13M320 611v13"/></g><circle class="packing-field" cx="320" cy="320" r="268"/><g class="packing-disks">${disks}</g><g class="packing-edges" aria-hidden="true">${edges}</g><g class="packing-contacts" aria-hidden="true">${contacts}</g><circle class="packing-rim" cx="320" cy="320" r="268"/>`;
      svg.querySelectorAll('[data-disk]').forEach(g=>{
        const i=Number(g.dataset.disk);
        g.addEventListener('pointerenter',()=>inspect(i));
        g.addEventListener('pointerleave',()=>inspect(pinned));
        g.addEventListener('focus',()=>inspect(i));
        g.addEventListener('blur',()=>inspect(pinned));
        const toggle=()=>{pinned=pinned===i?null:i;inspect(pinned);};
        g.addEventListener('click',toggle);
        g.addEventListener('keydown',e=>{
          if(e.key==='Enter'||e.key===' '){e.preventDefault();toggle();}
          if(e.key==='Escape'){pinned=null;inspect(null);g.blur();}
        });
      });
      explorer.querySelector('[data-radius]').textContent=row.radius.toFixed(12);
      explorer.querySelector('[data-density]').textContent=(100*row.density).toFixed(3)+'%';
      out.textContent=`${n} unit disks · ${row.contacts.length} disk contacts · ${row.wall.length} wall contacts.${row.exactRadius?' Exact radius: '+row.exactRadius+'.':''} All displayed centers satisfy pair separation ≥ 2 and fit in the container, to the numerical check’s tolerance. The drawing uses rounded coordinates.`;
      inspect(null);
    }
    entry.querySelectorAll('[data-packing-count]').forEach(b=>b.addEventListener('click',()=>render(Number(b.dataset.packingCount))));
    explorer.querySelector('[data-packing-graph]').addEventListener('change',e=>{showGraph=e.target.checked;explorer.classList.toggle('show-contact-graph',showGraph);});
    explorer.querySelector('[data-packing-labels]').addEventListener('change',e=>{showLabels=e.target.checked;explorer.classList.toggle('show-disk-labels',showLabels);});
    explorer.classList.toggle('show-contact-graph',showGraph);explorer.classList.toggle('show-disk-labels',showLabels);
    render(chosen);
  }
  window.CirclePacking={stage,gallery,mount};
})();
