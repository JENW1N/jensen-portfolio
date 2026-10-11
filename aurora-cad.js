/* AURORA — the recovered claw and paddle CAD, posed as an illustrative pair.
 * Exact source surfaces and recovered claw placement; illustrative paddle motion.
 */
(() => {
  'use strict';
  const scriptURL=new URL(document.currentScript?.src||location.href);
  const base=new URL('assets/aurora/',scriptURL);
  const assetURL=(name,version)=>{const url=new URL(name,base);if(version)url.searchParams.set('v',version);return url;};
  const sessions=new WeakMap();let assets;
  const identity=()=>[1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1];
  const rows=a=>a[0].map((_,i)=>a.map(row=>row[i])).flat();
  const mul=(a,b)=>{const c=new Array(16).fill(0);for(let j=0;j<4;j++)for(let i=0;i<4;i++)for(let k=0;k<4;k++)c[j*4+i]+=a[k*4+i]*b[j*4+k];return c;};
  const rotation=(axis,a)=>{const d=Math.hypot(...axis),[x,y,z]=axis.map(v=>v/(d||1)),c=Math.cos(a),s=Math.sin(a),t=1-c;return [t*x*x+c,t*x*y+s*z,t*x*z-s*y,0,t*x*y-s*z,t*y*y+c,t*y*z+s*x,0,t*x*z+s*y,t*y*z-s*x,t*z*z+c,0,0,0,0,1];};
  const at=(x,y,z)=>{const m=identity();m[12]=x;m[13]=y;m[14]=z;return m;};
  const point=(p,m)=>[m[0]*p[0]+m[4]*p[1]+m[8]*p[2]+m[12],m[1]*p[0]+m[5]*p[1]+m[9]*p[2]+m[13],m[2]*p[0]+m[6]*p[1]+m[10]*p[2]+m[14]];
  const corners=b=>Array.from({length:8},(_,i)=>[b[i&1][0],b[(i>>1)&1][1],b[(i>>2)&1][2]]);

  async function load(){
    if(!assets)assets=(async()=>{
      const r=await fetch(assetURL('pair-manifest.json',scriptURL.searchParams.get('v')));if(!r.ok)throw Error('CAD manifest unavailable');const data=await r.json();
      const response=await fetch(assetURL(data.binary,data.binarySha256||scriptURL.searchParams.get('v')));if(!response.ok)throw Error('CAD geometry unavailable');const binary=await response.arrayBuffer();
      if(binary.byteLength!==data.binaryBytes)throw Error('Incomplete CAD geometry');
      const section=s=>new ({'<f4':Float32Array,'<i2':Int16Array,'<u4':Uint32Array}[s.type])(binary,s.byteOffset,s.length);
      data.geometries.forEach(g=>{g.vertices=section(g.positions);g.normalValues=section(g.normals);g.elements=section(g.indices);g.edgeValues=section(g.edges);g.corners=corners(g.bounds);});
      data.rig.conversion=rows(data.rig.coordinateConversion);
      data.rig.joints.forEach(j=>j.matrix=rows(j.origin));data.rig.parents=new Map(data.rig.joints.map(j=>[j.child,j]));
      [...data.common,...data.claw,...data.paddle].forEach(part=>part.matrix=rows(part.local));
      return data;
    })().catch(e=>{assets=null;throw e;});return assets;
  }

  const placements=narrow=>narrow?[[-.26,-.12,.08],[.26,.29,-.08]]:[[-.50,0,.055],[.50,0,-.055]];
  function pose(data,time,narrow=false){
    const items=[];
    for(let arm=0;arm<2;arm++){
      const phase=time*Math.PI*2/18+arm*1.3;
      const angles=arm===0?[.10,.18,.25,-.05,.08]:[-.12,.05,.08,.04,-.20];
      const amplitude=[.035,.045,.055,.045,.06];
      const moving=data.rig.joints.filter(j=>j.type!=='fixed');
      const values=new Map(moving.map((j,i)=>[j.name,angles[i]+(arm===0&&data.clawStatic?0:Math.sin(phase+i*.7)*amplitude[i])]));
      // A second rigid placement changes the composition, never the link shape.
      const placement=mul(at(...placements(narrow)[arm]),rotation([0,1,0],arm===0?.04:Math.PI+.05));
      const cache=new Map([[data.rig.rootLink,mul(placement,data.rig.conversion)]]);
      const world=name=>{if(cache.has(name))return cache.get(name);const j=data.rig.parents.get(name);const local=j.type==='fixed'?j.matrix:mul(j.matrix,rotation(j.axis,values.get(j.name)));const m=mul(world(j.parent),local);cache.set(name,m);return m;};
      for(const part of [...data.common,...(arm===0?data.claw:data.paddle)])items.push({geometry:data.geometries[part.geometry],matrix:mul(world(part.link),part.matrix),material:part.material,arm});
    }
    return items;
  }

  class SurfaceRenderer{
    constructor(canvas,data){
      this.gl=canvas.getContext('webgl2',{alpha:true,antialias:true,premultipliedAlpha:false,powerPreference:'low-power'});
      if(!this.gl)throw Error('WebGL 2 unavailable');const gl=this.gl;this.buffers=[];this.vaos=[];
      const vertex=`#version 300 es
      precision highp float;
      in vec3 position;in vec3 normal;uniform mat4 model;uniform mat3 view;
      uniform vec3 focus;uniform vec3 projection;out vec3 N;out vec3 P;
      void main(){vec3 p=view*(model*vec4(position,1.)).xyz-focus;
        N=view*mat3(model)*normal;P=p;gl_Position=vec4(p.x*projection.x,p.y*projection.y,-p.z*projection.z,1.);}`;
      const fragment=`#version 300 es
      precision highp float;in vec3 N;in vec3 P;uniform vec3 color;uniform float line;out vec4 outColor;
      void main(){if(line>0.5){outColor=vec4(color,.30);return;}
        vec3 n=normalize(N);if(!gl_FrontFacing)n=-n;
        vec3 key=normalize(vec3(-.55,.8,1.2)),fill=normalize(vec3(.9,.35,.3));
        float a=.32+.48*max(0.,dot(n,key))+.19*max(0.,dot(n,fill));
        float gloss=pow(max(0.,dot(n,normalize(key+vec3(0,0,1)))),34.)*.19;
        float rim=pow(1.-abs(n.z),3.)*.06;
        vec3 ink=color*a+vec3(1.,.94,.80)*(gloss+rim);
        outColor=vec4(ink,1.);}`;
      const compile=(type,source)=>{const s=gl.createShader(type);gl.shaderSource(s,source);gl.compileShader(s);if(!gl.getShaderParameter(s,gl.COMPILE_STATUS))throw Error(gl.getShaderInfoLog(s));return s;};
      const vs=compile(gl.VERTEX_SHADER,vertex),fs=compile(gl.FRAGMENT_SHADER,fragment);this.program=gl.createProgram();gl.attachShader(this.program,vs);gl.attachShader(this.program,fs);gl.linkProgram(this.program);
      if(!gl.getProgramParameter(this.program,gl.LINK_STATUS))throw Error(gl.getProgramInfoLog(this.program));gl.deleteShader(vs);gl.deleteShader(fs);
      this.uniforms=Object.fromEntries(['model','view','focus','projection','color','line'].map(n=>[n,gl.getUniformLocation(this.program,n)]));
      this.position=gl.getAttribLocation(this.program,'position');this.normal=gl.getAttribLocation(this.program,'normal');
      const buffer=(target,values)=>{const b=gl.createBuffer();this.buffers.push(b);gl.bindBuffer(target,b);gl.bufferData(target,values,gl.STATIC_DRAW);return b;};
      this.geometry=new Map();
      for(const g of data.geometries){
        const vao=gl.createVertexArray();this.vaos.push(vao);gl.bindVertexArray(vao);
        buffer(gl.ARRAY_BUFFER,g.vertices);gl.enableVertexAttribArray(this.position);gl.vertexAttribPointer(this.position,3,gl.FLOAT,false,0,0);
        buffer(gl.ARRAY_BUFFER,g.normalValues);gl.enableVertexAttribArray(this.normal);gl.vertexAttribPointer(this.normal,3,gl.SHORT,true,0,0);
        buffer(gl.ELEMENT_ARRAY_BUFFER,g.elements);
        const edgeVao=gl.createVertexArray();this.vaos.push(edgeVao);gl.bindVertexArray(edgeVao);
        buffer(gl.ARRAY_BUFFER,g.edgeValues);gl.enableVertexAttribArray(this.position);gl.vertexAttribPointer(this.position,3,gl.FLOAT,false,0,0);gl.disableVertexAttribArray(this.normal);gl.vertexAttrib3f(this.normal,0,1,0);
        this.geometry.set(g,{vao,edgeVao,count:g.elements.length,edges:g.edgeValues.length/3});
      }
      this.colors={body:[.89,.87,.79],servo:[.25,.30,.28],claw:[.91,.88,.79],paddle:[.76,.43,.29]};
    }
    draw(items,camera,width,height){
      const gl=this.gl,u=this.uniforms;gl.viewport(0,0,width,height);gl.clearColor(0,0,0,0);gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT);
      gl.useProgram(this.program);gl.uniformMatrix3fv(u.view,false,camera.view);gl.uniform3fv(u.focus,camera.focus);gl.uniform3fv(u.projection,camera.projection);
      gl.enable(gl.DEPTH_TEST);gl.depthFunc(gl.LEQUAL);gl.depthMask(true);gl.disable(gl.BLEND);gl.enable(gl.POLYGON_OFFSET_FILL);gl.polygonOffset(1,1);gl.uniform1f(u.line,0);
      for(const item of items){const g=this.geometry.get(item.geometry);gl.bindVertexArray(g.vao);gl.uniformMatrix4fv(u.model,false,item.matrix);gl.uniform3fv(u.color,this.colors[item.material]);gl.drawElements(gl.TRIANGLES,g.count,gl.UNSIGNED_INT,0);}
      gl.disable(gl.POLYGON_OFFSET_FILL);gl.depthMask(false);gl.enable(gl.BLEND);gl.blendFunc(gl.SRC_ALPHA,gl.ONE_MINUS_SRC_ALPHA);gl.uniform1f(u.line,1);
      for(const item of items){const g=this.geometry.get(item.geometry);gl.bindVertexArray(g.edgeVao);gl.uniformMatrix4fv(u.model,false,item.matrix);gl.uniform3fv(u.color,item.material==='servo'?[.07,.13,.10]:[.22,.26,.21]);gl.drawArrays(gl.LINES,0,g.edges);}
      gl.depthMask(true);
    }
    dispose(){const gl=this.gl;this.buffers.forEach(b=>gl.deleteBuffer(b));this.vaos.forEach(v=>gl.deleteVertexArray(v));gl.deleteProgram(this.program);gl.getExtension('WEBGL_lose_context')?.loseContext();}
  }

  function styles(){
    if(document.getElementById('aurora-pair-style'))return;
    const s=document.createElement('style');s.id='aurora-pair-style';s.textContent=`
    .aurora-cad-stage{position:relative;isolation:isolate;overflow:hidden;min-height:280px;width:100%;border-radius:inherit}
    .aurora-cad-canvas,.aurora-cad-shadow{position:absolute;inset:0;width:100%;height:100%;display:block}
    .aurora-cad-shadow{pointer-events:none}.aurora-cad-canvas{cursor:grab;touch-action:pan-y;outline-offset:-5px}
    .aurora-cad-canvas:active{cursor:grabbing}.aurora-cad-canvas:focus-visible{outline:2px solid #b2bda3}
    .aurora-cad-controls{position:absolute;right:19px;bottom:17px;left:auto;display:flex;gap:5px;align-items:center;z-index:2}
    .aurora-cad-controls button{appearance:none;border:1px solid #8a96795e;background:#182e2610;color:inherit;min-width:36px;min-height:34px;padding:6px 9px;border-radius:3px;cursor:pointer;font:10px/1.2 'IBM Plex Mono',monospace;opacity:.7}
    .aurora-cad-controls button:hover,.aurora-cad-controls button:focus-visible{opacity:1;background:#86947520}
    .aurora-cad-controls button:focus-visible{outline:2px solid #b2bda3;outline-offset:3px}
    .aurora-cad-hint{position:absolute;left:20px;bottom:25px;font:9px/1.2 'IBM Plex Mono',monospace;letter-spacing:.08em;text-transform:uppercase;color:inherit;opacity:.47;pointer-events:none}
    .aurora-cad-static{height:100%;display:flex;align-items:center}.aurora-cad-static img{width:50%;height:90%;object-fit:contain}
    @media(max-width:600px){.aurora-cad-controls{bottom:12px;right:13px}.aurora-cad-controls button{min-height:40px}.aurora-cad-hint{left:14px;bottom:26px;font-size:8px}}
    `;document.head.append(s);
  }

  class Viewer{
    constructor(el,data){
      this.el=el;this.data=data;this.time=0;this.yaw=-.50;this.pitch=.56;this.frame=0;this.last=0;this.visible=true;this.life=new AbortController();this.motion=matchMedia('(prefers-reduced-motion: reduce)');this.wantsPlay=!this.motion.matches;
      styles();el.classList.add('aurora-cad-stage');
      const canvas=document.createElement('canvas');canvas.className='aurora-cad-canvas';canvas.tabIndex=0;canvas.setAttribute('role','img');canvas.setAttribute('aria-label','Two original AURORA CAD arms, one with a claw and one with a paddle. Drag horizontally or use arrow keys to rotate. Space pauses the illustrative motion; Home resets the view.');
      this.renderer=new SurfaceRenderer(canvas,data);this.canvas=canvas;
      el.replaceChildren();this.shadow=document.createElement('canvas');this.shadow.className='aurora-cad-shadow';this.shadow.setAttribute('aria-hidden','true');this.ctx=this.shadow.getContext('2d');el.append(this.shadow,canvas);
      const hint=document.createElement('span');hint.className='aurora-cad-hint';hint.textContent='Drag to rotate';el.append(hint);
      const controls=document.createElement('div');controls.className='aurora-cad-controls';controls.innerHTML='<button type="button" data-cad-play aria-label="Pause illustrative motion">Pause</button><button type="button" data-cad-reset aria-label="Reset CAD view">Reset</button>';el.append(controls);this.button=controls.querySelector('[data-cad-play]');
      this.fit();this.bind();this.ro=new ResizeObserver(()=>this.resize());this.ro.observe(el);this.io=new IntersectionObserver(entries=>{this.visible=entries[0].isIntersecting;this.sync();},{rootMargin:'100px'});this.io.observe(el);this.resize();this.sync();
    }
    fit(){
      const c=Math.cos(this.yaw),s=Math.sin(this.yaw),cp=Math.cos(this.pitch),sp=Math.sin(this.pitch);
      this.view=[c,-s*sp,-s*cp,0,cp,-sp,s,c*sp,c*cp];
      const toView=p=>[c*p[0]+s*p[2],-s*sp*p[0]+cp*p[1]+c*sp*p[2],-s*cp*p[0]-sp*p[1]+c*cp*p[2]];
      const low=[Infinity,Infinity,Infinity],high=[-Infinity,-Infinity,-Infinity];
      for(const t of [0,4.5,9,13.5])for(const item of pose(this.data,t,this.narrow))for(const corner of item.geometry.corners){const p=toView(point(corner,item.matrix));for(let i=0;i<3;i++){low[i]=Math.min(low[i],p[i]);high[i]=Math.max(high[i],p[i]);}}
      this.extents=high.map((v,i)=>v-low[i]);this.focus=high.map((v,i)=>(v+low[i])/2);this.fitView();
    }
    fitView(){
      if(!this.w||!this.h)return;
      const availableW=Math.max(120,this.w-48),availableH=Math.max(120,this.h-78);
      const scale=Math.min(availableW/this.extents[0],availableH/this.extents[1]);
      this.scale=scale;this.projection=[2*scale/this.w,2*scale/this.h,1/(this.extents[2]+1)];
      // Leave a quiet footer for the controls without reducing the form's scale.
      this.cameraFocus=[this.focus[0],this.focus[1]-18/scale,this.focus[2]];
    }
    bind(){const o={signal:this.life.signal};
      this.button.addEventListener('click',e=>{e.stopPropagation();this.wantsPlay=!this.wantsPlay;this.sync();},o);
      this.el.querySelector('[data-cad-reset]').addEventListener('click',e=>{e.stopPropagation();this.resetView();},o);
      this.canvas.addEventListener('pointerdown',e=>{if(e.button!==0)return;this.drag={id:e.pointerId,x:e.clientX,y:e.clientY,startX:e.clientX,startY:e.clientY,touch:e.pointerType==='touch',active:e.pointerType!=='touch'};if(this.drag.active){this.canvas.setPointerCapture(e.pointerId);this.canvas.focus({preventScroll:true});}e.stopPropagation();},o);
      this.canvas.addEventListener('pointermove',e=>{const d=this.drag;if(d?.id!==e.pointerId)return;
        if(!d.active){const dx=e.clientX-d.startX,dy=e.clientY-d.startY;if(Math.abs(dy)>Math.abs(dx)&&Math.abs(dy)>7){this.drag=null;return;}if(Math.abs(dx)<7)return;d.active=true;this.canvas.setPointerCapture(e.pointerId);}
        this.yaw+=(e.clientX-d.x)*.006;this.pitch=Math.max(-.5,Math.min(.85,this.pitch+(d.touch?0:(e.clientY-d.y)*.004)));d.x=e.clientX;d.y=e.clientY;this.fit();this.draw();},o);
      const up=e=>{if(this.drag?.id===e.pointerId)this.drag=null;};this.canvas.addEventListener('pointerup',up,o);this.canvas.addEventListener('pointercancel',up,o);this.canvas.addEventListener('click',e=>e.stopPropagation(),o);
      this.canvas.addEventListener('keydown',e=>{if(e.key==='ArrowLeft')this.yaw-=.1;else if(e.key==='ArrowRight')this.yaw+=.1;else if(e.key==='ArrowUp')this.pitch=Math.max(-.5,this.pitch-.08);else if(e.key==='ArrowDown')this.pitch=Math.min(.85,this.pitch+.08);else if(e.key===' '){this.wantsPlay=!this.wantsPlay;this.sync();}else if(e.key==='Home'){this.resetView();}else return;e.preventDefault();e.stopPropagation();this.fit();this.draw();},o);
      this.motion.addEventListener('change',()=>{if(this.motion.matches)this.wantsPlay=false;this.sync();},o);document.addEventListener('visibilitychange',()=>this.sync(),o);window.addEventListener('portfolio-motion',()=>this.sync(),o);
      this.canvas.addEventListener('webglcontextlost',e=>{e.preventDefault();this.lost=true;this.sync();},o);this.canvas.addEventListener('webglcontextrestored',()=>{this.renderer=new SurfaceRenderer(this.canvas,this.data);this.lost=false;this.resize();this.sync();},o);
    }
    resize(){const r=this.el.getBoundingClientRect();this.w=r.width;this.h=r.height;const dpr=Math.min(devicePixelRatio||1,2);for(const canvas of [this.canvas,this.shadow]){canvas.width=Math.max(1,Math.round(this.w*dpr));canvas.height=Math.max(1,Math.round(this.h*dpr));}this.ctx.setTransform(dpr,0,0,dpr,0,0);const narrow=this.w<600;if(this.narrow!==narrow){this.narrow=narrow;this.fit();}else this.fitView();this.draw();}
    sync(){if(this.destroyed)return;const globalPause=document.documentElement.dataset.motion==='paused';this.running=this.wantsPlay&&this.visible&&!document.hidden&&!globalPause&&!this.lost;this.button.textContent=this.wantsPlay?'Pause':'Play';this.button.disabled=globalPause;this.button.setAttribute('aria-pressed',String(this.wantsPlay));this.button.setAttribute('aria-label',this.wantsPlay?'Pause illustrative motion':'Play illustrative motion');this.el.dataset.playback=this.running?'playing':'paused';if(this.running&&!this.frame){this.last=performance.now();this.frame=requestAnimationFrame(t=>this.tick(t));}if(!this.running&&this.frame){cancelAnimationFrame(this.frame);this.frame=0;}this.draw();}
    tick(now){this.frame=0;if(!this.running)return;this.time=(this.time+Math.min(.1,Math.max(0,(now-this.last)/1000)))%18;this.last=now;this.draw();this.frame=requestAnimationFrame(t=>this.tick(t));}
    draw(){if(!this.w||!this.h||this.lost||this.destroyed)return;
      this.renderer.draw(pose(this.data,this.time,this.narrow),{view:this.view,focus:this.cameraFocus,projection:this.projection},this.canvas.width,this.canvas.height);this.drawShadows();this.el.dataset.cadTime=this.time.toFixed(3);
    }
    drawShadows(){const ctx=this.ctx;ctx.clearRect(0,0,this.w,this.h);const m=this.view;for(const base of placements(this.narrow)){const p=[m[0]*base[0]+m[3]*base[1]+m[6]*base[2],m[1]*base[0]+m[4]*base[1]+m[7]*base[2]];const x=this.w/2+(p[0]-this.cameraFocus[0])*this.scale,y=this.h/2-(p[1]-this.cameraFocus[1])*this.scale;ctx.save();ctx.translate(x,y);ctx.scale(this.scale*.14,this.scale*.034);const gradient=ctx.createRadialGradient(0,0,0,0,0,1);gradient.addColorStop(0,'rgba(4,18,12,.23)');gradient.addColorStop(.5,'rgba(4,18,12,.1)');gradient.addColorStop(1,'rgba(4,18,12,0)');ctx.fillStyle=gradient;ctx.fillRect(-1,-1,2,2);ctx.restore();}}
    pause(){this.wantsPlay=false;this.sync();}resume(){this.wantsPlay=true;this.sync();}
    resetView(){this.yaw=-.50;this.pitch=.56;this.time=0;this.fit();this.draw();}
    destroy(){if(this.destroyed)return;this.destroyed=true;cancelAnimationFrame(this.frame);this.life.abort();this.ro.disconnect();this.io.disconnect();this.renderer.dispose();sessions.delete(this.el);this.el.replaceChildren();this.el.classList.remove('aurora-cad-stage');}
  }
  window.AuroraCad={
    mount(container=document){if(typeof container==='string')container=document.querySelector(container);if(!container)throw Error('CAD container required');if(container.nodeType===9||!container.matches('[data-aurora-cad]'))return this.mountAll(container);if(sessions.has(container))return sessions.get(container);let canceled=false;
      const promise=load().then(data=>{if(canceled||!container.isConnected){sessions.delete(container);return null;}const viewer=new Viewer(container,data);sessions.set(container,viewer);return viewer;}).catch(error=>{sessions.delete(container);if(!canceled){console.warn('AURORA CAD:',error);styles();container.classList.add('aurora-cad-stage');container.innerHTML='<div class="aurora-cad-static"><img src="'+new URL('cad-claw.webp',base)+'" alt="Original claw-arm CAD"><img src="'+new URL('cad-paddle.webp',base)+'" alt="Original paddle-arm CAD"></div>';}return null;});promise.destroy=()=>{canceled=true;const v=sessions.get(container);if(v!==promise)v?.destroy?.();sessions.delete(container);};sessions.set(container,promise);return promise;},
    mountAll(root=document){return Promise.all([...root.querySelectorAll('[data-aurora-cad]')].map(el=>this.mount(el)));},
    destroy(root=document){(root.matches?.('[data-aurora-cad]')?[root]:[...root.querySelectorAll('[data-aurora-cad]')]).forEach(el=>sessions.get(el)?.destroy?.());},pose
  };
  window.dispatchEvent(new Event('aurora-cad-ready'));
})();
