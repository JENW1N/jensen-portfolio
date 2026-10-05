/* A recorded CPU rally, rendered only while requested. All effects share its clock. */
(() => {
  'use strict';
  const recording=window.PongPingReplayData;
  const count=recording.frames.length/recording.stride;
  const clipDuration=(count-1)/recording.fps;
  const duration=clipDuration+recording.tailFrames/recording.fps;
  const sessions=new Map();let players=[];
  const paused=()=>document.documentElement.dataset.motion==='paused';
  class ReplayClock{
    constructor(time=0){this.time=time;this.running=false;this.last=0;}
    tick(now){if(this.running)this.time=(this.time+Math.max(0,now-this.last)/1000)%duration;this.last=now;return this.time;}
    setRunning(value,now){this.tick(now);this.running=value;}
  }
  // Kept small and independent so freeze/resume can be tested without a browser.
  window.PongPingReplayClock=ReplayClock;
  function pose(time){
    const f=Math.min(count-1,Math.max(0,time*recording.fps)),a=Math.floor(f),b=Math.min(count-1,a+1),t=f-a;
    const p=recording.frames,values=Array.from({length:21},(_,i)=>{
      let v=p[b*21+i];
      if(i%7>=3){let dot=0;for(let k=3;k<7;k++)dot+=p[a*21+Math.floor(i/7)*7+k]*p[b*21+Math.floor(i/7)*7+k];if(dot<0)v=-v;}
      return (p[a*21+i]*(1-t)+v*t)/recording.precision;
    });
    for(let body=0;body<3;body++){const i=body*7+3,n=Math.hypot(...values.slice(i,i+4));for(let j=0;j<4;j++)values[i+j]/=n||1;}
    return values;
  }
  function bodyMatrix(values,offset,scale=1){
    const [x,y,z,w]=values.slice(offset+3,offset+7),xx=x*x,yy=y*y,zz=z*z,xy=x*y,xz=x*z,yz=y*z,wx=w*x,wy=w*y,wz=w*z;
    return [(1-2*(yy+zz))*scale,2*(xy+wz)*scale,2*(xz-wy)*scale,0,
      2*(xy-wz)*scale,(1-2*(xx+zz))*scale,2*(yz+wx)*scale,0,
      2*(xz+wy)*scale,2*(yz-wx)*scale,(1-2*(xx+yy))*scale,0,
      values[offset],values[offset+1],values[offset+2],1];
  }
  const identity=[1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1];
  class Replay{
    constructor(el){
      this.el=el;this.card=el.closest('.project-card');this.jam=el.dataset.replay==='jam';
      this.court=el.querySelector('.rally-court');this.canvas=el.querySelector('.rally-model');this.effects=el.querySelector('.rally-effects');
      this.fx=this.effects.getContext('2d');this.narrow=this.court.getBoundingClientRect().width<480;
      this.data=window.PongPingModel(el.dataset.replay,this.narrow);
      this.clock=sessions.get(el.dataset.replayKey)||new ReplayClock(.28);sessions.set(el.dataset.replayKey,this.clock);
      this.hover=false;this.pinned=false;this.manualPause=false;this.visible=false;this.frame=0;this.life=new AbortController();
      this.button=el.querySelector('.rally-toggle');
      this.labels={time:el.querySelector('[data-rally-time]'),status:el.querySelector('[data-rally-status]'),
        count:el.querySelector('[data-rally-count]'),shot:el.querySelector('[data-rally-shot]'),instruction:el.querySelector('[data-rally-instruction]'),icon:el.querySelector('[data-play-icon]')};
      this.initRenderer();
      this.resizeObserver=new ResizeObserver(()=>this.resize());this.resizeObserver.observe(this.court);
      this.observer=new IntersectionObserver(entries=>{this.visible=entries[0].isIntersecting;this.sync();});this.observer.observe(this.court);
      this.bind();this.resize();this.sync();
    }
    initRenderer(){
      this.ctx=null;
      try{this.renderer=window.createPointRenderer(this.canvas,this.data);}catch{this.renderer=null;}
      if(!this.renderer){const fallback=this.canvas.cloneNode(false);this.canvas.replaceWith(fallback);this.canvas=fallback;this.ctx=this.canvas.getContext('2d');}
      this.canvas.addEventListener('webglcontextlost',e=>{if(e.currentTarget!==this.canvas)return;e.preventDefault();this.lost=true;this.sync();},{signal:this.life.signal});
      this.canvas.addEventListener('webglcontextrestored',e=>{if(e.currentTarget!==this.canvas)return;this.initRenderer();this.lost=false;this.resize();this.sync();},{signal:this.life.signal});
    }
    bind(){
      const opts={signal:this.life.signal};
      this.card.addEventListener('pointerenter',e=>{if(e.pointerType==='touch')return;this.hover=true;this.manualPause=false;this.sync();},opts);
      this.card.addEventListener('pointerleave',e=>{if(e.pointerType==='touch')return;this.hover=false;this.manualPause=false;this.sync();},opts);
      this.button.addEventListener('click',()=>{
        if(paused())return;
        if(this.clock.running){this.pinned=false;this.manualPause=true;}
        else{this.pinned=true;this.manualPause=false;}
        this.sync();
      },opts);
      this.card.addEventListener('keydown',e=>{if(e.key==='Escape'){this.pinned=false;this.manualPause=true;this.sync();}},opts);
    }
    sync(){
      const on=this.visible&&!document.hidden&&!this.lost&&!paused()&&!this.manualPause&&(this.hover||this.pinned);
      this.clock.setRunning(on,performance.now());
      this.el.dataset.playback=on?'playing':'frozen';
      this.button.disabled=paused();this.button.setAttribute('aria-pressed',String(on));
      this.button.setAttribute('aria-label',on?'Pause recorded CPU rally':'Play recorded CPU rally');
      this.labels.icon.textContent=on?'Ⅱ':'▶';
      this.labels.status.textContent=paused()?'Motion paused':on?'Rally in motion':'Frozen';
      this.labels.instruction.textContent=paused()?'Resume page motion to play':on?(this.pinned?'Playing · pause to freeze':'CPU vs CPU · leave to freeze'):this.manualPause?'Paused · play or re-hover to resume':this.clock.time>.3?'Hover to resume · same rally':'Hover to play · leave to freeze';
      this.draw();if(on&&!this.frame)this.frame=requestAnimationFrame(now=>this.tick(now));
      if(!on&&this.frame){cancelAnimationFrame(this.frame);this.frame=0;}
    }
    tick(now){
      this.frame=0;if(!this.clock.running)return;
      this.clock.tick(now);this.draw();this.frame=requestAnimationFrame(n=>this.tick(n));
    }
    resize(){
      const r=this.court.getBoundingClientRect();this.w=r.width;this.h=r.height;const dpr=Math.min(devicePixelRatio||1,2);
      if(this.narrow!==(this.w<480)){
        this.narrow=this.w<480;this.renderer?.dispose();
        const canvas=this.canvas.cloneNode(false);this.canvas.replaceWith(canvas);this.canvas=canvas;
        this.data=window.PongPingModel(this.el.dataset.replay,this.narrow);this.initRenderer();
      }
      for(const canvas of [this.canvas,this.effects]){canvas.width=Math.round(this.w*dpr);canvas.height=Math.round(this.h*dpr);}
      this.fx.setTransform(dpr,0,0,dpr,0,0);this.ctx?.setTransform(dpr,0,0,dpr,0,0);this.draw();
    }
    project(p){
      const {yaw,pitch,scale}=this.view,cy=Math.cos(yaw),sy=Math.sin(yaw),cp=Math.cos(pitch),sp=Math.sin(pitch);
      const x=p[0]*cy+p[2]*sy,z=-p[0]*sy+p[2]*cy,y=p[1]-.64;
      const py=y*cp-z*sp,pz=y*sp+z*cp,k=5/(5-pz);
      return {x:this.w/2+x*scale*k,y:this.h/2-py*scale*k,z:pz,k};
    }
    draw(){
      if(!this.w||!this.h||this.lost)return;
      const time=this.clock.time,values=pose(time),f=Math.min(count-1,time*recording.fps);
      const events=recording.events.filter(e=>e.frame<=f),lastHit=[...events].reverse().find(e=>e.type==='paddle');
      const hitAge=lastHit?(f-lastHit.frame)/recording.fps:10;
      const punch=Math.max(0,1-hitAge/.18);
      this.view={yaw:.57+Math.sin(hitAge*65)*punch*.006,pitch:.48,scale:Math.min(this.w/3.8,this.h/2.85)};
      const matrices=new Float32Array([...identity,...bodyMatrix(values,7,1.55),...bodyMatrix(values,14,1.55),...bodyMatrix(values,0,1.65)]);
      if(this.renderer)this.renderer.draw({w:this.w,h:this.h,...this.view,now:time*1000,calm:true,pointer:{x:-1000,y:-1000},dotScale:1.05,objectTransforms:matrices,worldOffset:this.data.worldOffset});
      else this.fallback(matrices);
      this.drawEffects(time,f,values,events);
      // The loop's brief dissolve is part of recorded time, and freezes with it.
      const opacity=time<.2?time/.2:time>clipDuration?Math.max(0,1-(time-clipDuration)/.22):1;
      this.canvas.style.opacity=opacity;this.effects.style.opacity=opacity;
      const returns=events.filter(e=>e.legal).length,point=f>=recording.pointFrame;
      this.labels.count.textContent=String(returns).padStart(2,'0');
      this.labels.shot.textContent=point?`CPU 0${recording.winner+1} / POINT`:(lastHit?`CPU 0${lastHit.owner+1} / ${lastHit.kind.toUpperCase()}`:'CPU 02 / SERVE');
      const tenths=Math.floor(time*10);this.labels.time.textContent=`00:${String(Math.floor(tenths/10)).padStart(2,'0')}.${tenths%10}`;
      this.el.style.setProperty('--progress',`${Math.min(100,time/duration*100)}%`);
      this.card.style.setProperty('--rally-impact',punch.toFixed(3));
      this.el.dataset.replayTime=time.toFixed(4);this.el.dataset.replayFrame=f.toFixed(3);
    }
    drawEffects(time,f,values,events){
      const c=this.fx;c.clearRect(0,0,this.w,this.h);
      // A short trail follows the recorded flight and resets at the last stroke.
      const lastHit=[...events].reverse().find(e=>e.type==='paddle');
      for(let i=19;i>=1;i--){const behind=f-i*1.3;if(behind<0||behind<(lastHit?.frame||0)||f>=recording.pointFrame+12)continue;
        const p=this.project(pose(behind/recording.fps).slice(0,3));
        c.globalAlpha=(1-i/20)*.62;c.fillStyle=this.jam?'#f8d4b4':'#d8e4af';c.beginPath();c.arc(p.x,p.y,(.6+(1-i/20)*.8)*p.k,0,Math.PI*2);c.fill();
      }
      for(const e of events){
        const age=(f-e.frame)/recording.fps;if(age>.42||age<0)continue;
        const center=e.p.map(n=>n/recording.precision),radius=.025+age*.4;
        c.strokeStyle=e.type==='table'?'#e1e8cf':this.jam&&e.owner===0?'#ff795e':'#fff2d8';
        c.globalAlpha=(1-age/.42)*.7;c.lineWidth=1;c.beginPath();
        for(let i=0;i<=28;i++){const a=i/28*Math.PI*2,p=this.project(e.type==='table'?[center[0]+Math.cos(a)*radius,.768,center[2]+Math.sin(a)*radius]:[center[0]+Math.cos(a)*radius,center[1]+Math.sin(a)*radius,center[2]]);if(i)c.lineTo(p.x,p.y);else c.moveTo(p.x,p.y);}
        c.stroke();
        if(e.type==='paddle')for(let i=0;i<7;i++){const a=i/7*Math.PI*2,p=this.project([center[0]+Math.cos(a)*age*.65,center[1]+Math.sin(a)*age*.65,center[2]]);c.fillStyle=c.strokeStyle;c.fillRect(p.x-1,p.y-1,2,2);}
      }
      if(f<recording.pointFrame+18){
        const b=this.project(values.slice(0,3)),ground=this.project([values[0],.764,values[2]]);
        if(Math.abs(values[0])<.76&&Math.abs(values[2])<1.37){c.globalAlpha=.14;c.fillStyle='#f5ebcc';c.beginPath();c.ellipse(ground.x,ground.y,5*ground.k,2*ground.k,0,0,Math.PI*2);c.fill();}
        c.globalAlpha=.25;c.strokeStyle=this.jam?'#ffab80':'#e5edab';c.lineWidth=1;c.beginPath();c.arc(b.x,b.y,7*b.k,0,Math.PI*2);c.stroke();
      }
      c.globalAlpha=1;
    }
    fallback(matrices){
      const c=this.ctx;if(!c)return;c.clearRect(0,0,this.w,this.h);
      const transform=(p,m)=>[m[0]*p.x+m[4]*p.y+m[8]*p.z+m[12],m[1]*p.x+m[5]*p.y+m[9]*p.z+m[13],m[2]*p.x+m[6]*p.y+m[10]*p.z+m[14]];
      const dots=this.data.points.filter((p,i)=>p.objectPart||i%2===0).map(p=>({p,...this.project(transform(p,matrices.subarray((p.objectPart||0)*16,(p.objectPart||0)*16+16)))})).sort((a,b)=>a.z-b.z);
      for(const d of dots){c.fillStyle=d.p.color;c.globalAlpha=(d.p.opacity??1)*.72;c.beginPath();c.arc(d.x,d.y,d.p.size*d.k,0,Math.PI*2);c.fill();}c.globalAlpha=1;
    }
    destroy(){this.clock.setRunning(false,performance.now());cancelAnimationFrame(this.frame);this.life.abort();this.resizeObserver.disconnect();this.observer.disconnect();this.renderer?.dispose();}
  }
  window.PongPingReplays={
    mount(root){root.querySelectorAll('[data-replay]').forEach(el=>{if(!players.some(p=>p.el===el))players.push(new Replay(el));});},
    destroy(){players.forEach(p=>p.destroy());players=[];}
  };
  window.addEventListener('portfolio-motion',()=>players.forEach(p=>p.sync()));
  document.addEventListener('visibilitychange',()=>players.forEach(p=>p.sync()));
  window.dispatchEvent(new Event('portfolio-replays-ready'));
})();
