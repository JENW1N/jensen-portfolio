(() => {
 'use strict';
 const tau=Math.PI*2, preference=matchMedia('(prefers-reduced-motion: reduce)');
 const reduced=()=>document.documentElement.dataset.motion==='paused';
 let scenes=[],frame=0,last=0;
 function source(type,state={}){const data=window.MathModels?.[type]?.(state)||window.ProjectModels?.[type]?.();return Array.isArray(data)?{points:data,flat:false}:data;}
 class Scene{
  constructor(el){this.el=el;this.canvas=el.querySelector('canvas');this.type=el.dataset.sculpture;this.figure=el.closest('.math-figure');this.state=()=>Object.fromEntries([...(this.figure?.querySelectorAll('[data-control]')||[])].map(c=>[c.dataset.control,c.value]));this.data=source(this.type,this.state());this.sculpted=this.data.sculpted??['arm','boat','resistor'].includes(this.type);this.physical=this.data.physical??['arm','boat','resistor','voxel'].includes(this.type);this.initRenderer();this.orbit=0;this.yaw=this.data.yaw??(this.type==='voxel'?.65:this.type==='boat'?-.52:this.type==='arm'?-.20:.28);this.pitch=this.data.pitch??(this.type==='voxel'?.28:this.type==='boat'?.26:this.type==='arm'?.08:.16);this.pointer={down:false,x:-1000,y:-1000};this.wave=null;this.waves=Array(4).fill(null);this.visible=false;this.life=new AbortController();if(this.renderer){this.canvas.addEventListener('webglcontextlost',e=>{if(e.currentTarget!==this.canvas)return;e.preventDefault();this.contextLost=true;},{signal:this.life.signal});this.canvas.addEventListener('webglcontextrestored',e=>{if(e.currentTarget!==this.canvas)return;this.initRenderer();this.contextLost=false;this.fit();wake();},{signal:this.life.signal});}this.surface=el.querySelector('.sculpture-surface');this.resize=new ResizeObserver(()=>{this.fit();wake();});this.resize.observe(el);this.observer=new IntersectionObserver(entries=>{this.visible=entries[0].isIntersecting;wake();});this.observer.observe(el);this.fit();this.bind();this.updateReadout();if(this.figure)this.figure.querySelectorAll('[data-control]').forEach(control=>control.addEventListener('input',()=>{this.data=source(this.type,this.state());this.updateReadout();this.draw(performance.now(),0);wake();},{signal:this.life.signal}));}
  initRenderer(){
   this.renderer=null;
   if(this.sculpted)try{this.renderer=window.createPointRenderer?.(this.canvas,this.data);}catch{
    // A canvas already bound to WebGL cannot switch to 2D after driver failure.
    this.canvas.getContext('webgl2')?.getExtension('WEBGL_lose_context')?.loseContext();
    const fallback=this.canvas.cloneNode(false);this.canvas.replaceWith(fallback);this.canvas=fallback;
   }
   this.ctx=this.renderer?null:this.canvas.getContext('2d');
  }
  updateReadout(){const out=this.figure?.querySelector('.math-readout');if(out)out.textContent=this.data?.note||'';}
  fit(){const r=this.el.getBoundingClientRect();this.w=r.width;this.h=r.height;if(!this.w||!this.h)return;const dpr=Math.min(devicePixelRatio||1,2);this.canvas.width=Math.round(this.w*dpr);this.canvas.height=Math.round(this.h*dpr);if(this.ctx)this.ctx.setTransform(dpr,0,0,dpr,0,0);}
  view(){
   const scale=Math.min(this.w/(this.data.fit?.width??(this.type==='arm'?4.75:this.type==='boat'?4.05:this.type==='resistor'?4.1:3.7)),this.h/(this.data.fit?.height??(this.type==='arm'?3.6:3.25)));
   const yaw=this.yaw+(this.sculpted?Math.sin(this.orbit)*(this.data.sway??(this.type==='arm'?.13:this.type==='resistor'?.28:.24)):0);
   return {scale,yaw,pitch:this.pitch};
  }
  triggerWave(screen,now=performance.now()){
   if(!this.physical){if(!reduced())this.wave={...screen,start:now};return;}
   const {scale,yaw,pitch}=this.view(),cy=Math.cos(yaw),sy=Math.sin(yaw),cp=Math.cos(pitch),sp=Math.sin(pitch);
   const rotate=p=>{const x=p[0]*cy+p[2]*sy,z=-p[0]*sy+p[2]*cy;return[x,p[1]*cp-z*sp,p[1]*sp+z*cp];};
   const candidates=[];let nearest=Infinity;
   for(const point of this.data.points){
    if(point.part==='wake')continue;
    const q=rotate(this.displacePoint(point,now));
    if(Number.isFinite(point.nx)){
     const n=rotate([point.nx,point.ny,point.nz]);
     if(n[0]*-q[0]+n[1]*-q[1]+n[2]*(5-q[2])<-.025)continue;
    }
    const perspective=5/(5-q[2]);
    const distance=Math.hypot(this.w/2+q[0]*scale*perspective-screen.x,this.h/2-q[1]*scale*perspective-screen.y);
    nearest=Math.min(nearest,distance);candidates.push({point,depth:q[2],distance});
   }
   // Resolve overlapping samples to the front surface, then keep the impact
   // in model coordinates so turning the sculpture never moves its origin.
   let hit=null;
   for(const candidate of candidates)if(candidate.distance<=nearest+3&&(!hit||candidate.depth>hit.depth))hit=candidate;
   if(!hit)return;
   const p=hit.point,normal=Number.isFinite(p.nx)?[p.nx,p.ny,p.nz]:[-sy*cp,sp,cy*cp];
   const size=Math.hypot(...normal)||1;
   this.waves[window.DotWaves.partIndex(p.part)]={origin:[p.x,p.y,p.z],direction:normal.map(v=>v/size),start:now};
  }
  bind(){
   if(!this.surface)return;
   const s=this.surface,opts={signal:this.life.signal},pos=e=>{const b=this.el.getBoundingClientRect();return{x:e.clientX-b.left,y:e.clientY-b.top};};
   s.addEventListener('pointerdown',e=>{
    if(!e.isPrimary||e.button!==0)return;
    const p=pos(e);this.pointer={...p,down:true,lastX:p.x,lastY:p.y,startX:p.x,startY:p.y,dragged:false,id:e.pointerId};
    s.setPointerCapture(e.pointerId);wake();
   },opts);
   s.addEventListener('pointermove',e=>{
    if(this.pointer.down&&e.pointerId!==this.pointer.id)return;
    const p=pos(e);
    if(this.pointer.down){
     this.pointer.dragged ||= Math.hypot(p.x-this.pointer.startX,p.y-this.pointer.startY)>6;
     if(this.pointer.dragged&&!this.data.flat){this.yaw+=(p.x-this.pointer.lastX)*.009;this.pitch=Math.max(-1,Math.min(1,this.pitch+(p.y-this.pointer.lastY)*.005));}
    }
    this.pointer={...this.pointer,...p,lastX:p.x,lastY:p.y};wake();
   },opts);
   const end=e=>{
    if(e.pointerId!==this.pointer.id||!this.pointer.down)return;
    const p=pos(e),tap=e.type==='pointerup'&&!this.pointer.dragged&&Math.hypot(p.x-this.pointer.startX,p.y-this.pointer.startY)<=6;
    this.pointer.down=false;
    if(tap)this.triggerWave(p);
    if(s.hasPointerCapture(e.pointerId))s.releasePointerCapture(e.pointerId);wake();
   };
   s.addEventListener('pointerup',end,opts);s.addEventListener('pointercancel',end,opts);
   s.addEventListener('lostpointercapture',()=>{this.pointer.down=false;},opts);
   s.addEventListener('pointerleave',()=>{if(!this.pointer.down){this.pointer.x=-1000;this.pointer.y=-1000;}},opts);
   s.addEventListener('keydown',e=>{
    if(!['ArrowLeft','ArrowRight','ArrowUp','ArrowDown','Enter',' '].includes(e.key))return;
    e.preventDefault();
    if(e.key==='Enter'||e.key===' ')this.triggerWave({x:this.w/2,y:this.h/2});
    else if(!this.data.flat){if(e.key==='ArrowLeft')this.yaw-=.15;if(e.key==='ArrowRight')this.yaw+=.15;if(e.key==='ArrowUp')this.pitch=Math.max(-1,this.pitch-.12);if(e.key==='ArrowDown')this.pitch=Math.min(1,this.pitch+.12);}
    wake();
   },opts);
  }
  displacePoint(p,now){const wave=this.waves[window.DotWaves.partIndex(p.part)];return window.DotWaves.displace([p.x,p.y,p.z],wave,wave?(now-wave.start)/1000:10);}
  hasWave(){return this.wave||this.waves.some(Boolean);}
  clearWaves(){this.wave=null;this.waves.fill(null);}
  expireWave(now){
   if(this.wave&&now-this.wave.start>=2600)this.wave=null;
   for(let slot=0;slot<this.waves.length;slot++)if(this.waves[slot]&&now-this.waves[slot].start>=window.DotWaves.duration*1000)this.waves[slot]=null;
  }
  draw(now,dt){this.expireWave(now);if(!this.data||!this.w||!this.h||this.contextLost)return;const age=this.wave?(now-this.wave.start)/1000:10;const c=this.ctx,calm=reduced();if(c)c.clearRect(0,0,this.w,this.h);if(!calm&&!this.pointer.down&&!this.data.flat){if(this.sculpted)this.orbit+=dt*.24;else this.yaw+=dt*.085;}const {scale,yaw}=this.view();if(this.renderer){this.renderer.draw({w:this.w,h:this.h,scale,yaw,pitch:this.pitch,now,calm,pointer:this.pointer,waves:this.waves,dotScale:this.data.dotScale??(this.type==='arm'?1.38:this.type==='resistor'?1.15:1.1)});return;}const cy=Math.cos(yaw),sy=Math.sin(yaw),cp=Math.cos(this.pitch),sp=Math.sin(this.pitch);const projected=this.data.points.map((p,i)=>{const displaced=this.physical?this.displacePoint(p,now):[p.x,p.y,p.z];let [x,y,z]=displaced;let nz=null,ny=null;if(!this.data.flat){const tx=x*cy+z*sy,tz=-x*sy+z*cy;x=tx;z=tz;const ty=y*cp-z*sp;z=y*sp+z*cp;y=ty;}if(Number.isFinite(p.nx)){const normalZ=-p.nx*sy+p.nz*cy;nz=p.ny*sp+normalZ*cp;ny=p.ny*cp-normalZ*sp;if(nz<-.08)return null;}const perspective=this.data.flat?1:5/(5-z);return{p,i,z,nz,ny,x:this.w/2+x*scale*perspective,y:this.h/2-y*scale*perspective,r:perspective};}).filter(Boolean);if(!this.data.flat)projected.sort((a,b)=>a.z-b.z);
   // Small depth splats keep the new mechanical surfaces opaque while preserving
   // the spaces between dots. Legacy diagrams keep their original renderer.
   let zbuffer=null, columns=0;
   if(this.sculpted){
    columns=Math.ceil(this.w/3);const rows=Math.ceil(this.h/3);
    zbuffer=new Float32Array(columns*rows);zbuffer.fill(-Infinity);
    for(const v of projected){if(!v.p.shell)continue;const ix=Math.floor(v.x/3),iy=Math.floor(v.y/3);
     for(let dy=-1;dy<=1;dy++)for(let dx=-1;dx<=1;dx++){const x=ix+dx,y=iy+dy;if(x>=0&&x<columns&&y>=0&&y<rows){const k=y*columns+x;zbuffer[k]=Math.max(zbuffer[k],v.z);}}
    }
   }
   for(const v of projected){if(zbuffer){const nearest=zbuffer[Math.floor(v.y/3)*columns+Math.floor(v.x/3)];if(v.z<nearest-.085)continue;}const p=v.p;let x=v.x,y=v.y,glow=0;const distance=Math.hypot(x-this.pointer.x,y-this.pointer.y);if(!calm){glow=Math.max(0,1-distance/80)*.3;if(this.wave&&!this.physical){const wx=x-this.wave.x,wy=y-this.wave.y,d=Math.hypot(wx,wy);const a=Math.exp(-Math.pow((d-age*160)/32,2))*(1-age/2.6);glow+=a*.9;}}
    const depth=this.data.flat?1:Math.max(.23,Math.min(1,(v.z+1.9)/3.1));c.fillStyle=Array.isArray(p.color)?`rgb(${p.color.map(v=>Math.round(v*255)).join(' ')})`:p.color;const lighting=v.nz===null?1:Math.max(.35,.55+v.nz*.32+Math.max(0,v.ny)*.2);const opacity=(p.opacity??1)*lighting;const alpha=Math.min(1,(p.edge?.45:.6)+depth*.32+glow)*opacity;c.globalAlpha=alpha;const r=Math.max(this.sculpted?.4:.48,(p.size||1)*(this.type==='arm'?1.2:1)*(this.data.flat?1:Math.max(this.sculpted?.65:.8,Math.min(1.35,scale/94)))*v.r);if(glow>.1){c.globalAlpha=glow*.12*opacity;c.beginPath();c.arc(x,y,r*4,0,tau);c.fill();c.globalAlpha=alpha;}c.beginPath();c.arc(x,y,r*(1+glow*.3),0,tau);c.fill();
   }
   c.globalAlpha=1;if(this.data.labels&&this.w>250){c.font='12px "IBM Plex Mono",monospace';c.textAlign='center';c.fillStyle='#c7d8b5';for(const l of this.data.labels){c.fillStyle=l.color||'#c7d8b5';c.fillText(l.text,this.w/2+l.x*scale,this.h/2-l.y*scale+(l.dy??(l.y>0?-17:24)));}}
  }
  destroy(){this.life.abort();this.renderer?.dispose?.();this.resize.disconnect();this.observer.disconnect();}
 }
 function needsFrame(){return scenes.some(s=>s.visible&&(!reduced()||s.hasWave()));}
 function tick(now){frame=0;if(document.hidden)return;const dt=Math.min(.06,(now-last)/1000);if(now-last>=32){for(const s of scenes){s.expireWave(now);if(s.visible&&s.el.getBoundingClientRect().height)s.draw(now,dt);}last=now;}if(needsFrame())frame=requestAnimationFrame(tick);}
 function wake(){if(document.hidden)return;if(reduced())for(const s of scenes)if(s.visible)s.draw(performance.now(),0);if(!frame&&needsFrame())frame=requestAnimationFrame(tick);}
 window.DotScenes={mount(root){root.querySelectorAll('[data-sculpture]').forEach(el=>{if(!scenes.some(s=>s.el===el)&&(window.MathModels?.[el.dataset.sculpture]||window.ProjectModels?.[el.dataset.sculpture]))scenes.push(new Scene(el));});wake();},destroy(){scenes.forEach(s=>s.destroy());scenes=[];cancelAnimationFrame(frame);frame=0;},refresh(){scenes.forEach(s=>s.fit());wake();}};
 window.addEventListener('portfolio-motion',()=>{if(reduced())for(const s of scenes)s.clearWaves();wake();});preference.addEventListener('change',wake);document.addEventListener('visibilitychange',()=>{if(document.hidden){cancelAnimationFrame(frame);frame=0;}else wake();});window.dispatchEvent(new Event('portfolio-ready'));
})();
