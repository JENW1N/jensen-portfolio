/* GPU point-cloud rendering with a depth-only surface pass.
 * Surface meshes hide rear points without filling the spaces between visible dots.
 */
(() => {
  'use strict';
  const vertex = `#version 300 es
  precision highp float;
  precision highp int;
  in vec3 position;
  in vec3 normal;
  in vec4 color;
  in vec2 style;
  in float wavePart;
  in float objectPart;
  uniform mat4 objectTransforms[16];
  uniform vec3 worldOffset;
  uniform vec4 camera;
  uniform vec2 projection;
  uniform float pixelRatio;
  uniform float dotScale;
  uniform int pass;
  uniform vec2 viewport;
  uniform vec2 pointer;
  uniform float motion;
  out vec4 ink;
  out float facing;
  vec3 rotate(vec3 p) {
    vec3 a=vec3(p.x*camera.x+p.z*camera.y,p.y,-p.x*camera.y+p.z*camera.x);
    return vec3(a.x,a.y*camera.z-a.z*camera.w,a.y*camera.w+a.z*camera.z);
  }
  ${window.DotWaves.glsl}
  void main() {
    mat4 body=objectTransforms[int(objectPart)];
    vec3 p=rotate((body*vec4(displace(position),1.)).xyz+worldOffset);
    vec3 n=rotate(mat3(body)*normal);
    n=length(n)>.001 ? normalize(n) : n;
    float hasNormal=step(.1,length(normal));
    facing=mix(1.,dot(n,normalize(vec3(0.,0.,5.)-p)),hasNormal);
    float perspective=5./(5.-p.z);
    vec2 screen=vec2(viewport.x*.5+p.x*projection.x*viewport.x*.5*perspective,
                     viewport.y*.5-p.y*projection.y*viewport.y*.5*perspective);
    float hover=max(0.,1.-length(screen-pointer)/80.)*.2*motion;
    float light=mix(1.,.68+max(0.,n.z)*.34+max(0.,dot(n,normalize(vec3(-.5,.8,.4))))*.28,hasNormal);
    ink=vec4(min(vec3(1.),color.rgb*(light+hover)),color.a);
    float radius=style.x*dotScale*perspective;
    gl_PointSize=(pass==1 ? max(3.,radius*2.+1.6) : max(1.,radius*2.))*pixelRatio;
    float w=5.-p.z;
    gl_Position=vec4(p.x*projection.x*5.,p.y*projection.y*5.,(11./9.)*w-20./9.,w);
    if(pass==2)gl_Position.z-=.0015*w;
  }`;
  const fragment = `#version 300 es
  precision highp float;
  precision highp int;
  uniform int pass;
  in vec4 ink;
  in float facing;
  out vec4 outputColor;
  void main() {
    if(pass==0){outputColor=vec4(0.);return;}
    if(facing<-.025)discard;
    float r=length(gl_PointCoord*2.-1.);
    if(r>1.)discard;
    float coverage=1.-smoothstep(.64,1.,r);
    if(pass==1 && coverage<.3)discard;
    outputColor=vec4(ink.rgb,ink.a*coverage);
  }`;
  window.createPointRenderer = (canvas, data) => {
    const gl=canvas.getContext('webgl2',{alpha:true,antialias:true,premultipliedAlpha:true});
    if(!gl)return null;
    const compile=(type,source)=>{
      const shader=gl.createShader(type);gl.shaderSource(shader,source);gl.compileShader(shader);
      if(!gl.getShaderParameter(shader,gl.COMPILE_STATUS))throw new Error(gl.getShaderInfoLog(shader));
      return shader;
    };
    const vs=compile(gl.VERTEX_SHADER,vertex),fs=compile(gl.FRAGMENT_SHADER,fragment);
    const program=gl.createProgram();gl.attachShader(program,vs);gl.attachShader(program,fs);gl.linkProgram(program);
    if(!gl.getProgramParameter(program,gl.LINK_STATUS))throw new Error(gl.getProgramInfoLog(program));
    gl.deleteShader(vs);gl.deleteShader(fs);
    const uniforms=Object.fromEntries(['camera','projection','pixelRatio','dotScale','pass','viewport','pointer','waveOrigins','waveDirections','waveAges','motion','objectTransforms','worldOffset'].map(k=>[k,gl.getUniformLocation(program,k.startsWith('wave')||k==='objectTransforms'?k+'[0]':k)]));
    const attributes=Object.fromEntries(['position','normal','color','style','wavePart','objectPart'].map(k=>[k,gl.getAttribLocation(program,k)]));
    const buffers=[];
    const bind=(name,values,size)=>{
      const buffer=gl.createBuffer();buffers.push(buffer);gl.bindBuffer(gl.ARRAY_BUFFER,buffer);gl.bufferData(gl.ARRAY_BUFFER,values,gl.STATIC_DRAW);
      const a=attributes[name];gl.enableVertexAttribArray(a);gl.vertexAttribPointer(a,size,gl.FLOAT,false,0,0);
    };
    const rgba=color=>{
      if(Array.isArray(color))return color;
      const c=parseInt(color.slice(1),16);return[(c>>16&255)/255,(c>>8&255)/255,(c&255)/255];
    };
    const cloud=gl.createVertexArray();gl.bindVertexArray(cloud);
    const count=data.points.length,p=new Float32Array(count*3),n=new Float32Array(count*3),c=new Float32Array(count*4),s=new Float32Array(count*2),parts=new Float32Array(count),objects=new Float32Array(count);
    data.points.forEach((v,i)=>{
      p.set([v.x,v.y,v.z],i*3);n.set([v.nx||0,v.ny||0,v.nz||0],i*3);
      c.set([...rgba(v.color),v.opacity??1],i*4);s.set([v.size||.75,v.shell?1:0],i*2);parts[i]=window.DotWaves.partIndex(v.part);
      objects[i]=v.objectPart||0;
    });
    bind('position',p,3);bind('normal',n,3);bind('color',c,4);bind('style',s,2);bind('wavePart',parts,1);bind('objectPart',objects,1);
    let surface=null,indexCount=0;
    if(data.mesh){
      surface=gl.createVertexArray();gl.bindVertexArray(surface);
      bind('position',data.mesh.positions instanceof Float32Array?data.mesh.positions:new Float32Array(data.mesh.positions),3);
      for(const name of ['normal','color','style','wavePart'])gl.disableVertexAttribArray(attributes[name]);
      gl.vertexAttrib3f(attributes.normal,0,0,0);gl.vertexAttrib4f(attributes.color,0,0,0,0);gl.vertexAttrib2f(attributes.style,0,0);gl.vertexAttrib1f(attributes.wavePart,window.DotWaves.partIndex(data.mesh.part));
      if(data.mesh.objectParts)bind('objectPart',new Float32Array(data.mesh.objectParts),1);
      else{gl.disableVertexAttribArray(attributes.objectPart);gl.vertexAttrib1f(attributes.objectPart,0);}
      const indices=data.mesh.indices instanceof Uint32Array?data.mesh.indices:new Uint32Array(data.mesh.indices);
      const ib=gl.createBuffer();buffers.push(ib);gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,ib);gl.bufferData(gl.ELEMENT_ARRAY_BUFFER,indices,gl.STATIC_DRAW);indexCount=indices.length;
    }
    // Only opaque surface points participate in the arm's point-splat depth pass.
    const shellIndices=new Uint32Array(data.points.flatMap((v,i)=>v.shell?[i]:[]));
    gl.bindVertexArray(cloud);const shellBuffer=gl.createBuffer();buffers.push(shellBuffer);gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,shellBuffer);gl.bufferData(gl.ELEMENT_ARRAY_BUFFER,shellIndices,gl.STATIC_DRAW);
    const waveOrigins=new Float32Array(12),waveDirections=new Float32Array(12),waveAges=new Float32Array(4);
    const identities=new Float32Array(256);for(let i=0;i<16;i++)identities.set([1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1],i*16);
    return {
      draw({w,h,scale,yaw,pitch,now,calm,pointer,waves=[],dotScale=1,objectTransforms=identities,worldOffset=[0,0,0]}){
        gl.viewport(0,0,canvas.width,canvas.height);gl.clearColor(0,0,0,0);gl.clearDepth(1);gl.depthMask(true);gl.colorMask(true,true,true,true);gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT);
        gl.useProgram(program);gl.uniform4f(uniforms.camera,Math.cos(yaw),Math.sin(yaw),Math.cos(pitch),Math.sin(pitch));
        gl.uniform2f(uniforms.projection,2*scale/w,2*scale/h);gl.uniform2f(uniforms.viewport,w,h);gl.uniform1f(uniforms.pixelRatio,canvas.width/w);gl.uniform1f(uniforms.dotScale,dotScale*Math.max(.8,Math.min(1.3,scale/100)));
        gl.uniformMatrix4fv(uniforms.objectTransforms,false,objectTransforms);gl.uniform3fv(uniforms.worldOffset,worldOffset);
        for(let slot=0;slot<4;slot++){const wave=waves[slot];waveOrigins.set(wave?.origin||[0,0,0],slot*3);waveDirections.set(wave?.direction||[0,0,1],slot*3);waveAges[slot]=wave?(now-wave.start)/1000:10;}
        gl.uniform2f(uniforms.pointer,pointer.x,pointer.y);gl.uniform3fv(uniforms.waveOrigins,waveOrigins);gl.uniform3fv(uniforms.waveDirections,waveDirections);gl.uniform1fv(uniforms.waveAges,waveAges);gl.uniform1f(uniforms.motion,calm?0:1);
        gl.enable(gl.DEPTH_TEST);gl.depthFunc(gl.LEQUAL);gl.disable(gl.BLEND);gl.colorMask(false,false,false,false);
        if(surface){gl.bindVertexArray(surface);gl.uniform1i(uniforms.pass,0);gl.drawElements(gl.TRIANGLES,indexCount,gl.UNSIGNED_INT,0);}
        gl.bindVertexArray(cloud);gl.uniform1i(uniforms.pass,1);gl.drawElements(gl.POINTS,shellIndices.length,gl.UNSIGNED_INT,0);
        gl.colorMask(true,true,true,true);gl.depthMask(false);gl.enable(gl.BLEND);gl.blendFuncSeparate(gl.SRC_ALPHA,gl.ONE_MINUS_SRC_ALPHA,gl.ONE,gl.ONE_MINUS_SRC_ALPHA);gl.uniform1i(uniforms.pass,2);gl.drawArrays(gl.POINTS,0,count);gl.depthMask(true);
      },
      dispose(){buffers.forEach(b=>gl.deleteBuffer(b));gl.deleteVertexArray(cloud);if(surface)gl.deleteVertexArray(surface);gl.deleteProgram(program);gl.getExtension('WEBGL_lose_context')?.loseContext();}
    };
  };
})();
