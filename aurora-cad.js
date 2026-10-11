/* The original AURORA paddle-arm meshes, articulated using the recovered URDF.
 * Motion is an illustrative joint sweep, not a recording or a learned policy.
 */
(() => {
  'use strict';
  const script = document.currentScript;
  const assetBase = new URL('assets/aurora/', script?.src || location.href);
  const sessions = new WeakMap();
  let assetPromise;
  const I = () => [1,0,0,0, 0,1,0,0, 0,0,1,0, 0,0,0,1];
  const fromRows = rows => rows[0].map((_, c) => rows.map(row => row[c])).flat();
  const multiply = (a, b) => {
    const out = new Array(16).fill(0);
    for (let c=0;c<4;c++) for (let r=0;r<4;r++)
      for (let k=0;k<4;k++) out[c*4+r] += a[k*4+r]*b[c*4+k];
    return out;
  };
  const rotate = (axis, angle) => {
    const n=Math.hypot(...axis), [x,y,z]=axis.map(v=>v/(n||1));
    const c=Math.cos(angle),s=Math.sin(angle),t=1-c;
    return [t*x*x+c,t*x*y+s*z,t*x*z-s*y,0,
      t*x*y-s*z,t*y*y+c,t*y*z+s*x,0,
      t*x*z+s*y,t*y*z-s*x,t*z*z+c,0,0,0,0,1];
  };
  const transform = (p,m) => [m[0]*p.x+m[4]*p.y+m[8]*p.z+m[12],
    m[1]*p.x+m[5]*p.y+m[9]*p.z+m[13],m[2]*p.x+m[6]*p.y+m[10]*p.z+m[14]];

  async function loadAsset() {
    if (!assetPromise) assetPromise=(async()=>{
      const response=await fetch(new URL('paddle-arm.json',assetBase));
      if(!response.ok)throw new Error('CAD manifest could not be loaded.');
      const rig=await response.json();
      const binaryResponse=await fetch(new URL(rig.binary.file,assetBase));
      if(!binaryResponse.ok)throw new Error('CAD mesh could not be loaded.');
      const binary=await binaryResponse.arrayBuffer();
      if(binary.byteLength!==rig.binary.bytes)throw new Error('CAD mesh is incomplete.');
      const section=name=>{const s=rig.binary.sections[name];return new (s.type==='<u4'?Uint32Array:Float32Array)(binary,s.byteOffset,s.length);};
      const values=section('points'), points=[];
      const palette=['#c4cbb9','#839c91','#e5edab','#8ea79a','#d6dfb8','#94aa9d',
        '#d9e3c4','#9eb7a4','#c4d0b6','#cbd8bb','#91a697','#f0d2ad'];
      for(let i=0;i<values.length;i+=7)points.push({x:values[i],y:values[i+1],z:values[i+2],
        nx:values[i+3],ny:values[i+4],nz:values[i+5],objectPart:values[i+6],
        color:palette[values[i+6]],size:.66,opacity:1,shell:true});
      rig.links.forEach(link=>link.visual=fromRows(link.visualOrigin));
      rig.joints.forEach(joint=>joint.rest=fromRows(joint.origin));
      rig.conversion=fromRows(rig.coordinateConversion);
      rig.jointByChild=new Map(rig.joints.map(j=>[j.child,j]));
      return {rig,data:{points,mesh:{positions:section('positions'),indices:section('indices'),objectParts:section('objectParts')}}};
    })().catch(error=>{assetPromise=null;throw error;});
    return assetPromise;
  }

  function pose(rig,time) {
    const phase=2*Math.PI*time/rig.animation.durationSeconds;
    const sweep=Math.sin(phase)*(.5-.5*Math.cos(phase));
    const cache=new Map([[rig.rootLink,rig.conversion]]);
    const world=name=>{
      if(cache.has(name))return cache.get(name);
      const joint=rig.jointByChild.get(name);
      const local=joint.type==='fixed'?joint.rest:multiply(joint.rest,rotate(joint.axis,joint.sweepAmplitude*sweep));
      const result=multiply(world(joint.parent),local);cache.set(name,result);return result;
    };
    const out=new Float32Array(16*16);
    for(let i=0;i<16;i++)out.set(I(),i*16);
    for(const link of rig.links){
      const m=multiply(world(link.name),link.visual);
      // Presentation scale only. Original mesh coordinates remain in meters.
      for(let i=0;i<12;i++)m[i]*=5;
      m[12]=(m[12]-.25)*5;m[13]=(m[13]-.145)*5;m[14]*=5;
      out.set(m,link.objectPart*16);
    }
    return out;
  }

  function installStyles(){
    if(document.getElementById('aurora-cad-style'))return;
    const style=document.createElement('style');style.id='aurora-cad-style';
    style.textContent=`
      .aurora-cad-stage{position:relative;isolation:isolate;overflow:hidden;min-height:260px;width:100%;color:#dce4d2;background:radial-gradient(ellipse at 50% 45%,#1a2924 0%,#111c18 65%,#0c1512 100%);border-radius:inherit}
      .aurora-cad-canvas{display:block;position:absolute;inset:0;width:100%;height:100%;cursor:grab;touch-action:none;outline-offset:-5px}
      .aurora-cad-canvas:active{cursor:grabbing}.aurora-cad-canvas:focus-visible{outline:2px solid #d5dfb6}
      .aurora-cad-top{position:absolute;pointer-events:none;top:18px;left:20px;right:18px;display:flex;justify-content:space-between;gap:12px;font:10px/1.5 'IBM Plex Mono',monospace;text-transform:uppercase;letter-spacing:.09em;color:#a1b5a6}
      .aurora-cad-top strong{font-weight:500;color:#dce6ca}.aurora-cad-controls{position:absolute;left:16px;right:16px;bottom:15px;display:flex;align-items:center;gap:8px;flex-wrap:wrap}
      .aurora-cad-controls button{appearance:none;cursor:pointer;border:1px solid #697b68;background:#12221de8;color:#e5edcd;padding:8px 11px;border-radius:3px;font:11px/1.2 'IBM Plex Mono',monospace;min-height:34px}
      .aurora-cad-controls button:hover{background:#26392e}.aurora-cad-controls button:focus-visible{outline:2px solid #e5edab;outline-offset:3px}
      .aurora-cad-note{margin-left:auto;text-align:right;color:#a3b4a6;font:10px/1.45 'IBM Plex Mono',monospace;max-width:220px;pointer-events:none}
      .aurora-cad-status{position:absolute;left:20px;right:20px;top:50%;text-align:center;font:12px/1.6 'IBM Plex Mono',monospace;color:#c9d6bd}
      .aurora-cad-stage[data-compact=true] .aurora-cad-top{font-size:9px;top:14px;left:15px}.aurora-cad-stage[data-compact=true] .aurora-cad-note{font-size:9px;max-width:150px}
      @media(max-width:360px){.aurora-cad-note{max-width:135px}.aurora-cad-top span{display:none}}
    `;
    document.head.append(style);
  }

  class Viewer {
    constructor(el,asset){
      this.el=el;this.asset=asset;this.time=0;this.last=0;this.frame=0;this.visible=true;this.destroyed=false;
      this.yaw=-.55;this.pitch=.22;this.zoom=1;this.life=new AbortController();
      this.motion=matchMedia('(prefers-reduced-motion: reduce)');this.wantsPlay=!this.motion.matches;
      installStyles();el.classList.add('aurora-cad-stage');
      el.innerHTML='<canvas class="aurora-cad-canvas" tabindex="0" role="img" aria-label="Interactive original AURORA five-joint paddle-arm CAD. Drag or use arrow keys to rotate; Space pauses motion; Home resets the view."></canvas><div class="aurora-cad-top"><strong>Original paddle-arm CAD</strong><span>5 moving joints · recovered URDF</span></div><div class="aurora-cad-controls"><button type="button" data-cad-play>Pause</button><button type="button" data-cad-reset aria-label="Reset CAD view and pose">Reset view</button><span class="aurora-cad-note">Illustrative joint sweep<br>Not a recorded demo</span></div>';
      this.canvas=el.querySelector('canvas');this.button=el.querySelector('[data-cad-play]');
      this.initRenderer();this.bind();
      this.resizeObserver=new ResizeObserver(()=>this.resize());this.resizeObserver.observe(el);
      this.observer=new IntersectionObserver(entries=>{this.visible=entries[0].isIntersecting;this.sync();},{rootMargin:'100px'});this.observer.observe(el);
      this.resize();this.sync();
    }
    initRenderer(){
      try{this.renderer=window.createPointRenderer?.(this.canvas,this.asset.data);}catch(error){console.warn('AURORA WebGL fallback:',error);}
      if(!this.renderer){const replacement=this.canvas.cloneNode(true);this.canvas.replaceWith(replacement);this.canvas=replacement;this.context=this.canvas.getContext('2d');}
    }
    bind(){
      const options={signal:this.life.signal};
      this.el.querySelector('[data-cad-reset]').addEventListener('click',e=>{e.stopPropagation();this.resetView();},options);
      this.button.addEventListener('click',e=>{e.stopPropagation();this.wantsPlay=!this.wantsPlay;this.sync();},options);
      this.canvas.addEventListener('pointerdown',e=>{if(e.button!==0)return;e.stopPropagation();this.drag={id:e.pointerId,x:e.clientX,y:e.clientY};this.canvas.setPointerCapture(e.pointerId);this.canvas.focus({preventScroll:true});},options);
      this.canvas.addEventListener('pointermove',e=>{if(this.drag?.id!==e.pointerId)return;this.yaw+=(e.clientX-this.drag.x)*.008;this.pitch=Math.max(-1.1,Math.min(1.1,this.pitch+(e.clientY-this.drag.y)*.006));this.drag.x=e.clientX;this.drag.y=e.clientY;this.draw();},options);
      const end=e=>{if(this.drag?.id===e.pointerId)this.drag=null;};
      this.canvas.addEventListener('pointerup',end,options);this.canvas.addEventListener('pointercancel',end,options);
      this.canvas.addEventListener('click',e=>e.stopPropagation(),options);
      this.canvas.addEventListener('keydown',e=>{
        if(e.key==='ArrowLeft')this.yaw-=.12;else if(e.key==='ArrowRight')this.yaw+=.12;
        else if(e.key==='ArrowUp')this.pitch=Math.max(-1.1,this.pitch-.1);else if(e.key==='ArrowDown')this.pitch=Math.min(1.1,this.pitch+.1);
        else if(e.key===' '){this.wantsPlay=!this.wantsPlay;this.sync();}
        else if(e.key==='Home')this.resetView();else return;
        e.preventDefault();e.stopPropagation();this.draw();
      },options);
      this.motion.addEventListener('change',()=>{if(this.motion.matches)this.wantsPlay=false;this.sync();},options);
      document.addEventListener('visibilitychange',()=>this.sync(),options);
      window.addEventListener('portfolio-motion',()=>this.sync(),options);
      this.canvas.addEventListener('webglcontextlost',e=>{e.preventDefault();this.lost=true;this.sync();},options);
      this.canvas.addEventListener('webglcontextrestored',()=>{this.lost=false;this.initRenderer();this.resize();this.sync();},options);
    }
    resize(){
      const r=this.el.getBoundingClientRect();this.w=r.width;this.h=r.height;
      const dpr=Math.min(devicePixelRatio||1,2);this.canvas.width=Math.max(1,Math.round(this.w*dpr));this.canvas.height=Math.max(1,Math.round(this.h*dpr));
      this.context?.setTransform(dpr,0,0,dpr,0,0);this.el.dataset.compact=String(this.w<500);this.draw();
    }
    sync(){
      if(this.destroyed)return;
      const globalPause=document.documentElement.dataset.motion==='paused';
      this.running=this.wantsPlay&&this.visible&&!document.hidden&&!globalPause&&!this.lost;
      this.button.textContent=this.wantsPlay?'Pause':'Play sweep';this.button.setAttribute('aria-pressed',String(this.wantsPlay));
      this.button.setAttribute('aria-label',this.wantsPlay?'Pause illustrative joint sweep':'Play illustrative joint sweep');
      this.el.dataset.playback=this.running?'playing':'paused';this.button.disabled=globalPause;
      if(this.running&&!this.frame){this.last=performance.now();this.frame=requestAnimationFrame(now=>this.tick(now));}
      if(!this.running&&this.frame){cancelAnimationFrame(this.frame);this.frame=0;}
      this.draw();
    }
    tick(now){
      this.frame=0;if(!this.running||this.destroyed)return;
      this.time=(this.time+Math.min(.1,Math.max(0,(now-this.last)/1000)))%this.asset.rig.animation.durationSeconds;
      this.last=now;this.draw();this.frame=requestAnimationFrame(n=>this.tick(n));
    }
    draw(){
      if(!this.w||!this.h||this.lost||this.destroyed)return;
      this.matrices=pose(this.asset.rig,this.time);
      const scale=Math.min(this.w/3.8,this.h/2.5)*this.zoom;
      if(this.renderer)this.renderer.draw({w:this.w,h:this.h,scale,yaw:this.yaw,pitch:this.pitch,now:this.time*1000,
        calm:true,pointer:{x:-1000,y:-1000},dotScale:this.w<500?.83:1,objectTransforms:this.matrices});
      else this.fallback(scale);
      this.el.dataset.cadTime=this.time.toFixed(3);
    }
    fallback(scale){
      const c=this.context;if(!c)return;c.clearRect(0,0,this.w,this.h);
      const cy=Math.cos(this.yaw),sy=Math.sin(this.yaw),cp=Math.cos(this.pitch),sp=Math.sin(this.pitch);
      const dots=[];
      for(let i=0;i<this.asset.data.points.length;i+=2){const p=this.asset.data.points[i],m=this.matrices.subarray(p.objectPart*16,p.objectPart*16+16),v=transform(p,m);
        const x=v[0]*cy+v[2]*sy,z=-v[0]*sy+v[2]*cy,y=v[1]*cp-z*sp,depth=v[1]*sp+z*cp,k=5/(5-depth);
        dots.push({x:this.w/2+x*scale*k,y:this.h/2-y*scale*k,z:depth,k,color:p.color});}
      dots.sort((a,b)=>a.z-b.z);
      for(const dot of dots){c.fillStyle=dot.color;c.globalAlpha=.8;c.beginPath();c.arc(dot.x,dot.y,.6*dot.k,0,Math.PI*2);c.fill();}c.globalAlpha=1;
    }
    pause(){this.wantsPlay=false;this.sync();}
    resume(){this.wantsPlay=true;this.sync();}
    resetView(){this.yaw=-.55;this.pitch=.22;this.time=0;this.draw();}
    destroy(){
      if(this.destroyed)return;this.destroyed=true;cancelAnimationFrame(this.frame);this.life.abort();
      this.resizeObserver.disconnect();this.observer.disconnect();this.renderer?.dispose();sessions.delete(this.el);this.el.replaceChildren();this.el.classList.remove('aurora-cad-stage');
    }
  }
  window.AuroraCad={
    mount(container=document){
      if(typeof container==='string')container=document.querySelector(container);
      if(!container)throw new Error('AURORA CAD requires a container element.');
      if(container.nodeType===9||!container.matches('[data-aurora-cad]'))return this.mountAll(container);
      if(sessions.has(container))return sessions.get(container);
      let canceled=false;
      const promise=loadAsset().then(asset=>{
        if(canceled||!container.isConnected){sessions.delete(container);return null;}
        const viewer=new Viewer(container,asset);sessions.set(container,viewer);return viewer;
      }).catch(error=>{
        sessions.delete(container);if(canceled)return null;
        // Preserve the source-CAD fallback image when loading fails.
        if(!container.querySelector('.cad-fallback')){
          installStyles();container.classList.add('aurora-cad-stage');
          const status=document.createElement('p');status.className='aurora-cad-status';status.textContent='CAD preview unavailable. The original articulated model is available below.';container.append(status);
        }
        console.error(error);return null;
      });
      promise.destroy=()=>{canceled=true;const current=sessions.get(container);if(current!==promise)current?.destroy?.();sessions.delete(container);};
      sessions.set(container,promise);return promise;
    },
    mountAll(root=document){return Promise.all([...root.querySelectorAll('[data-aurora-cad]')].map(el=>this.mount(el)));},
    destroy(root=document){
      const elements=root.matches?.('[data-aurora-cad]')?[root]:[...root.querySelectorAll('[data-aurora-cad]')];
      elements.forEach(el=>sessions.get(el)?.destroy?.());
    },
    // Exposed pure kinematics for numerical tests and non-WebGL integrations.
    pose
  };
  window.dispatchEvent(new Event('aurora-cad-ready'));
})();
