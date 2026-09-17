/* Deterministic, renderer-independent point clouds. Coordinates are Y-up.
 * Each call returns fresh {x, y, z, color, size} points; size is a multiplier.
 * Detailed surfaces add unit normals (nx, ny, nz), opacity, and shell coverage.
 * Approximate extents are ±1.5. No dependencies, randomness, or DOM access.
 */
(function (root) {
  'use strict';
  const C = {
    light: '#e5edab', green: '#91bfa0', teal: '#70a8a8',
    copper: '#cba976', dark: '#42665a'
  };
  const TAU = Math.PI * 2;
  const add = (a, b) => a.map((v, i) => v + b[i]);
  const mul = (a, s) => a.map(v => v * s);
  const sub = (a, b) => a.map((v, i) => v - b[i]);
  const dot = (a, b) => a.reduce((s, v, i) => s + v * b[i], 0);
  const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
  const unit = a => mul(a, 1 / Math.hypot(...a));
  const lerp = (a, b, t) => add(mul(a, 1 - t), mul(b, t));
  const point = (out, p, color = C.light, size = 1) => out.push({ x: p[0], y: p[1], z: p[2], color, size });
  function frame(a, b) {
    const w = unit(sub(b, a));
    const u = unit(cross(w, Math.abs(w[1]) > 0.9 ? [1, 0, 0] : [0, 1, 0]));
    return [u, cross(w, u)];
  }
  function line(out, a, b, count, color, size = 1) {
    for (let i = 0; i < count; i++) point(out, lerp(a, b, i / (count - 1)), color, size);
  }
  function tube(out, a, b, radius, rings, sides, color, caps = false) {
    const [u, v] = frame(a, b);
    for (let i = 0; i < rings; i++) {
      const t = i / (rings - 1), center = lerp(a, b, t);
      for (let j = 0; j < sides; j++) {
        const angle = TAU * j / sides;
        const radial = add(mul(u, Math.cos(angle) * radius), mul(v, Math.sin(angle) * radius));
        point(out, add(center, radial), typeof color === 'function' ? color(t, j / sides) : color);
      }
    }
    if (caps) for (const center of [a, b]) {
      point(out, center, C.light, 1.2);
      for (let k = 1; k <= 3; k++) for (let j = 0; j < sides; j++) {
        const angle = TAU * j / sides, r = radius * k / 3;
        point(out, add(center, add(mul(u, Math.cos(angle) * r), mul(v, Math.sin(angle) * r))), typeof color === 'function' ? C.green : color);
      }
    }
  }
  function ellipsoid(out, center, radii, rings, sides, color) {
    for (let i = 0; i <= rings; i++) {
      const theta = Math.PI * i / rings;
      const n = i === 0 || i === rings ? 1 : sides;
      for (let j = 0; j < n; j++) {
        const phi = TAU * j / n;
        point(out, add(center, [radii[0] * Math.sin(theta) * Math.cos(phi), radii[1] * Math.cos(theta), radii[2] * Math.sin(theta) * Math.sin(phi)]), color);
      }
    }
  }
  function beam(out, a, b, width, depth, steps, edgeSteps, color) {
    const [u, v] = frame(a, b);
    for (let i = 0; i < steps; i++) {
      const c = lerp(a, b, i / (steps - 1));
      for (let j = 0; j < edgeSteps; j++) {
        const t = j / (edgeSteps - 1) * 2 - 1;
        for (const s of [-1, 1]) {
          point(out, add(c, add(mul(u, s * width / 2), mul(v, t * depth / 2))), color);
          point(out, add(c, add(mul(u, t * width / 2), mul(v, s * depth / 2))), s === 1 ? C.light : color);
        }
      }
    }
  }

  function resistor() {
    const points=[],positions=[],indices=[];
    const ceramic='#e7dcaa',metal='#b9d1cd';
    // A 1 kΩ, ±5% axial resistor: brown, black, red, then a spaced gold band.
    const bands=[[-.55,-.39,'#af744f'],[-.25,-.09,'#344444'],[.055,.215,'#db6656'],[.59,.69,'#dab45d']];
    const profile=[[-.91,.045],[-.90,.13],[-.86,.245],[-.80,.35],[-.72,.375],[-.64,.354],[-.55,.332],[.55,.332],[.64,.354],[.72,.375],[.80,.35],[.86,.245],[.90,.13],[.91,.045]];
    const radius=x=>{
      const j=Math.max(1,profile.findIndex(p=>p[0]>=x));
      const a=profile[j-1],b=profile[j],t=(x-a[0])/(b[0]-a[0]);
      return a[1]+(b[1]-a[1])*t;
    };
    const emit=(p,n,color,size=.86)=>{
      positions.push(...p);points.push({x:p[0],y:p[1],z:p[2],nx:n[0],ny:n[1],nz:n[2],color,size,opacity:1,shell:true,part:'resistor'});
    };
    const connect=(base,rings,sides)=>{
      for(let i=0;i<rings-1;i++)for(let j=0;j<sides;j++){
        const a=base+i*sides+j,b=base+i*sides+(j+1)%sides,c=b+sides,d=a+sides;
        indices.push(a,b,d,b,c,d);
      }
    };
    const rings=73,sides=48;
    for(let i=0;i<rings;i++){
      const x=-.91+1.82*i/(rings-1),r=radius(x),delta=.001;
      const slope=(radius(Math.min(.91,x+delta))-radius(Math.max(-.91,x-delta)))/(Math.min(.91,x+delta)-Math.max(-.91,x-delta));
      const band=bands.find(b=>x>=b[0]&&x<=b[1]);
      for(let j=0;j<sides;j++){
        const t=TAU*j/sides,n=unit([-slope,Math.cos(t),Math.sin(t)]);
        emit([x,r*Math.cos(t),r*Math.sin(t)],n,band?band[2]:ceramic,band?1.02:.88);
      }
    }
    connect(0,rings,sides);
    // Continuous round tinned leads with gently formed ends and visible cut faces.
    for(const sign of [-1,1]){
      const base=positions.length/3,count=49,sides=10;
      const path=t=>[sign*(.89+.91*t),-.20*Math.pow(Math.max(0,(t-.52)/.48),2),.055*Math.sin(t*Math.PI)];
      for(let i=0;i<count;i++){
        const t=i/(count-1),center=path(t),tangent=unit(sub(path(Math.min(1,t+.001)),path(Math.max(0,t-.001))));
        const u=unit(cross(tangent,[0,0,1])),v=cross(tangent,u),r=.027;
        for(let j=0;j<sides;j++){
          const angle=TAU*j/sides,n=add(mul(u,Math.cos(angle)),mul(v,Math.sin(angle)));
          emit(add(center,mul(n,r)),n,j<5?metal:'#8aa9a5',.68);
        }
      }
      connect(base,count,sides);
      const end=path(1),normal=unit(sub(end,path(.999)));
      emit(end,normal,metal,.8);
      const center=positions.length/3-1,last=base+(count-1)*sides;
      for(let j=0;j<sides;j++)indices.push(center,last+j,last+(j+1)%sides);
    }
    return {points,mesh:{positions:new Float32Array(positions),indices:new Uint32Array(indices)},flat:false};
  }

  function voxel() {
    const out = [], half = 0.83, n = 22;
    const hash = (a, b, c) => ((a * 31 + b * 17 + c * 43) ^ (a * b * 7 + c * 19)) >>> 0;
    // Quantized surface patches make the cube read as a grass/dirt voxel.
    for (let face = 0; face < 6; face++) for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) {
      const u = -half + 2 * half * i / (n - 1), v = -half + 2 * half * j / (n - 1);
      let p;
      if (face < 2) p = [face === 0 ? -half : half, v, u];
      else if (face < 4) p = [u, v, face === 2 ? -half : half];
      else p = [u, face === 4 ? half : -half, v];
      const tile = hash(Math.floor(i / 3), Math.floor(j / 3), face);
      const fringe = 0.47 + 0.08 * (hash(Math.floor(i / 3), 2, face) % 3);
      const grass = face === 4 || (face < 4 && v >= fringe);
      let color = grass ? [C.green, C.light, C.green, C.teal][tile % 4] : [C.copper, C.copper, C.dark, C.green, C.copper][tile % 5];
      if (face === 5) color = C.dark;
      point(out, p, color, grass ? 1.05 : 0.95);
    }
    return out;
  }

  // The flowing three-color bands use Rocket Wake's deployed soccer texture
  // parameters (fR in its application bundle), mapped onto the same sphere UVs.
  function gameBall(out,center,radius) {
    const red=[226/255,58/255,46/255],green=[0,160/255,90/255],blue=[36/255,86/255,214/255];
    const white=[251/255,250/255,246/255],gold=[201/255,161/255,59/255];
    const bands=[
      {y:256,a:50,p:2.4,w:44,v:14,q:.8,c:green},
      {y:158,a:40,p:.3,w:38,v:12,q:2,c:red},
      {y:354,a:40,p:4.5,w:38,v:12,q:4.1,c:blue}
    ];
    const side=(p,a,b)=>(p[0]-b[0])*(a[1]-b[1])-(a[0]-b[0])*(p[1]-b[1]);
    const inside=(p,a,b,c)=>{const d=[side(p,a,b),side(p,b,c),side(p,c,a)];return !d.some(x=>x<0)||!d.some(x=>x>0);};
    const edgeDistance=(p,a,b)=>{const d=[b[0]-a[0],b[1]-a[1]],t=Math.max(0,Math.min(1,((p[0]-a[0])*d[0]+(p[1]-a[1])*d[1])/(d[0]*d[0]+d[1]*d[1])));return Math.hypot(p[0]-a[0]-t*d[0],p[1]-a[1]-t*d[1]);};
    const colorAt=(u,v)=>{
      const yy=v*512,xx=u*1024;let color=white;
      for(const [y,phase] of [[96,1.4],[416,4.6]])if(Math.abs(yy-y-22*Math.sin(u*TAU*3+phase))<1.25)color=white.map(x=>x*.9);
      for(const b of bands){
        const mid=b.y+b.a*Math.sin(u*TAU*2+b.p),half=b.w+b.v*Math.sin(u*TAU*3+b.q);
        if(Math.abs(yy-mid)<half)color=b.c;
        if(Math.abs(Math.abs(yy-mid)-half)<1.5)color=color.map(x=>x*.84);
        if(Math.abs(yy-(mid+half+7))<1.5)color=gold;
      }
      for(let m=0;m<4;m++){
        const center=[1024*(.125+.25*m),[200,322,196,322][m]],p=[xx,yy];
        if(Math.hypot(xx-center[0],yy-center[1])>27)continue;
        color=white;
        const vertices=Array.from({length:3},(_,i)=>[center[0]+22*Math.sin(m*.7+i*TAU/3),center[1]-22*Math.cos(m*.7+i*TAU/3)]);
        for(let i=0;i<3;i++)if(inside(p,center,vertices[i],vertices[(i+1)%3]))color=[red,green,blue][i];
        if(vertices.some((a,i)=>edgeDistance(p,a,vertices[(i+1)%3])<1.25))color=gold;
      }
      return color.map((c,i)=>c*.8+[229,237,171][i]/255*.2);
    };
    // Equal-area Fibonacci samples avoid stacks of dots at the poles.
    const count=2400,golden=Math.PI*(3-Math.sqrt(5));
    for(let i=0;i<count;i++) {
      const y=1-2*(i+.5)/count,a=golden*i,r=Math.sqrt(1-y*y);
      const n=[-Math.cos(a)*r,y,Math.sin(a)*r];
      const u=((a/TAU)%1+1)%1,v=Math.acos(y)/Math.PI;
      const p=add(center,mul(n,radius));
      out.push({x:p[0],y:p[1],z:p[2],nx:n[0],ny:n[1],nz:n[2],color:colorAt(u,v),size:.84,opacity:1,shell:true,part:'ball'});
    }
  }
  function boat() {
    const data=root.PortfolioMeshData.jetski();
    gameBall(data.points,[1.04,.96,-.12],.45);
    // The craft planes across a small patch of water, with a stern wake.
    for(const sign of [-1,1]) for(let lane=0;lane<3;lane++)for(let i=0;i<84;i++){
      const t=i/83,p=[.97-2.95*t,-.80+.025*Math.sin(t*TAU*2+lane),sign*(.20+.65*Math.pow(t,.85)+lane*.09)];
      point(data.points,p,lane===0?C.green:C.teal,lane===0?.68:.54);
      data.points[data.points.length-1].opacity=(.24+.57*Math.sin(Math.PI*t))*(1-lane*.18);
    }
    // Center the taller game asset and floating ball together within the card.
    data.points.forEach(p=>p.y-=.18);
    for(let i=1;i<data.mesh.positions.length;i+=3)data.mesh.positions[i]-=.18;
    return data;
  }

  function arm() {
    const points = [];
    let part = 'arm';
    const palette = { cream: '#e5edab', green: '#91bfa0', teal: '#70a8a8', copper: '#cba976', dark: '#42665a' };
    const tau = Math.PI * 2;
    const add = (a, b) => a.map((v, i) => v + b[i]);
    const subtract = (a, b) => a.map((v, i) => v - b[i]);
    const scale = (a, n) => a.map(v => v * n);
    const length = a => Math.hypot(...a);
    const normalize = a => scale(a, 1 / (length(a) || 1));
    const interpolate = (a, b, t) => add(scale(a, 1 - t), scale(b, t));
    const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
    function emit(p, color, normal, size = 0.69, opacity = 0.94, shell = false) {
      const dot = { x: p[0], y: p[1], z: p[2], color, size, opacity, part };
      if (normal) [dot.nx, dot.ny, dot.nz] = normalize(normal);
      if (shell) dot.shell = true;
      points.push(dot);
    }
    function dottedLine(a, b, color = palette.cream, spacing = 0.021, size = 0.76, opacity = 1) {
      const count = Math.max(2, Math.ceil(length(subtract(b, a)) / spacing) + 1);
      for (let i = 0; i < count; i++) emit(interpolate(a, b, i / (count - 1)), color, null, size, opacity);
    }
    function inside(p, polygon) {
      let result = false;
      for (let i = 0, j = polygon.length - 1; i < polygon.length; j = i++) {
        const a = polygon[i], b = polygon[j];
        if ((a[1] > p[1]) !== (b[1] > p[1]) && p[0] < (b[0] - a[0]) * (p[1] - a[1]) / (b[1] - a[1]) + a[0]) result = !result;
      }
      return result;
    }
    function planarPlate(origin, axis, polygon, holes, z, thickness, color, spacing = 0.027) {
      const u = normalize(axis), v = [-u[1], u[0], 0];
      const transform = (p, depth) => add(origin, add(scale(u, p[0]), add(scale(v, p[1]), [0, 0, depth])));
      const xs = polygon.map(p => p[0]), ys = polygon.map(p => p[1]);
      const minU = Math.min(...xs), maxU = Math.max(...xs), minV = Math.min(...ys), maxV = Math.max(...ys);
      const countU = Math.ceil((maxU - minU) / spacing), countV = Math.ceil((maxV - minV) / spacing);
      for (const side of [-1, 1]) {
        const depth = z + side * thickness / 2;
        for (let i = 0; i <= countU; i++) for (let j = 0; j <= countV; j++) {
          const p = [minU + (maxU - minU) * i / countU, minV + (maxV - minV) * j / countV];
          if (inside(p, polygon) && !holes.some(hole => inside(p, hole))) emit(transform(p, depth), color, [0, 0, side], 0.62, 0.91, true);
        }
      }
      // Fine samples through the sheet thickness outline every real cutout.
      for (const boundary of [polygon, ...holes]) {
        const isHole = boundary !== polygon;
        const area = boundary.reduce((sum, p, i) => {
          const q = boundary[(i + 1) % boundary.length];
          return sum + p[0] * q[1] - q[0] * p[1];
        }, 0);
        for (let i = 0; i < boundary.length; i++) {
          const a = boundary[i], b = boundary[(i + 1) % boundary.length];
          const direction = subtract(b, a), count = Math.ceil(length(direction) / 0.023);
          const winding = (area > 0 ? 1 : -1) * (isHole ? -1 : 1);
          const n = normalize(add(scale(u, direction[1] * winding), scale(v, -direction[0] * winding)));
          for (let j = 0; j < count; j++) for (const face of [-1, 1]) {
            const p = interpolate(a, b, j / count);
            emit(transform(p, z + face * thickness / 2), isHole ? palette.green : palette.cream, n, isHole ? 0.68 : 0.74, 1, true);
          }
        }
      }
    }
    function box(center, dimensions, angle = 0, color = palette.green, spacing = 0.04, omitBottom = false) {
      const basis = [[Math.cos(angle), Math.sin(angle), 0], [-Math.sin(angle), Math.cos(angle), 0], [0, 0, 1]];
      const transform = local => local.reduce((p, v, i) => add(p, scale(basis[i], v)), center);
      for (let face = 0; face < 3; face++) for (const sign of [-1, 1]) {
        if (omitBottom && face === 1 && sign === -1) continue;
        const a = (face + 1) % 3, b = (face + 2) % 3;
        const countA = Math.ceil(dimensions[a] / spacing), countB = Math.ceil(dimensions[b] / spacing);
        for (let i = 0; i <= countA; i++) for (let j = 0; j <= countB; j++) {
          const p = [0, 0, 0];
          p[face] = sign * dimensions[face] / 2;
          p[a] = dimensions[a] * (i / countA - 0.5);
          p[b] = dimensions[b] * (j / countB - 0.5);
          const edge = i === 0 || j === 0 || i === countA || j === countB;
          emit(transform(p), edge ? palette.cream : color, scale(basis[face], sign), edge ? 0.72 : 0.61, 0.96, true);
        }
      }
    }
    function axialCylinder(center, radius, depth, color, spokes = 25, rows = 4, capped = true) {
      for (let i = 0; i < rows; i++) for (let j = 0; j < spokes; j++) {
        const a = tau * j / spokes, n = [Math.cos(a), Math.sin(a), 0];
        emit(add(center, [radius * n[0], radius * n[1], depth * (i / (rows - 1) - 0.5)]), color, n, 0.62, 0.98, true);
      }
      if (capped) for (const side of [-1, 1]) for (let ring = 1; ring <= 3; ring++) {
        const r = radius * ring / 3, count = Math.max(9, Math.round(spokes * ring / 3));
        for (let j = 0; j < count; j++) {
          const a = tau * j / count;
          emit(add(center, [r * Math.cos(a), r * Math.sin(a), side * depth / 2]), ring === 3 ? palette.cream : color, [0, 0, side], ring === 3 ? 0.77 : 0.64, 1, true);
        }
      }
    }
    function screw(center, radius = 0.016, normalSign = 1) {
      for (let j = 0; j < 8; j++) {
        const a = tau * j / 8;
        emit(add(center, [radius * Math.cos(a), radius * Math.sin(a), 0]), palette.copper, [0, 0, normalSign], 0.75, 1);
      }
      dottedLine(add(center, [-radius * 0.6, 0, 0.002 * normalSign]), add(center, [radius * 0.6, 0, 0.002 * normalSign]), palette.dark, 0.008, 0.58);
    }
    function joint(p, radius, depth, angle = 0) {
      // The servo is a rectangular housing; the shallow circular horn is
      // the bearing/fastener assembly, rather than the entire joint body.
      const housing = add(p, [-0.01, -0.075, 0]);
      box(housing, [radius * 1.9, radius * 2.1, depth * 0.83], angle, palette.dark, 0.049);
      axialCylinder(p, radius, depth, palette.teal, 26, 3);
      for (const side of [-1, 1]) {
        axialCylinder(add(p, [0, 0, side * (depth / 2 + 0.014)]), radius * 0.48, 0.024, palette.green, 17, 2);
        screw(add(p, [0, 0, side * (depth / 2 + 0.03)]), 0.016, side);
        for (let i = 0; i < 4; i++) {
          const a = tau * i / 4 + Math.PI / 4;
          screw(add(p, [radius * 0.76 * Math.cos(a), radius * 0.76 * Math.sin(a), side * (depth / 2 + 0.012)]), 0.013, side);
        }
      }
    }
    function truss(a, b, halfWidth, holesCount, separation) {
      const axis = subtract(b, a), total = length(axis), u = normalize(axis), v = [-u[1], u[0], 0];
      const outer = [[-0.07, -0.06], [0.015, -halfWidth], [total - 0.015, -halfWidth], [total + 0.07, -0.06], [total + 0.07, 0.06], [total - 0.015, halfWidth], [0.015, halfWidth], [-0.07, 0.06]];
      const start = 0.17, end = total - 0.17, cell = (end - start) / holesCount, inner = halfWidth - 0.030;
      const holes = [];
      for (let i = 0; i < holesCount; i++) {
        const s = i % 2 ? -1 : 1, x = start + i * cell;
        holes.push([[x + 0.014, inner * s], [x + cell - 0.014, inner * s], [x + cell / 2, -inner * s]]);
      }
      for (const z of [-separation / 2, separation / 2]) planarPlate(a, axis, outer, holes, z, 0.025, z > 0 ? palette.green : palette.teal);
      // Sparse cross-spacers join the two sheets only at structural nodes;
      // the large bays remain entirely empty through the assembly.
      for (const fraction of [0.13, 0.52, 0.87]) {
        const c = add(interpolate(a, b, fraction), scale(v, (fraction === 0.52 ? -1 : 1) * (halfWidth - 0.035)));
        box(c, [0.065, 0.043, separation - 0.015], Math.atan2(u[1], u[0]), palette.dark, 0.045);
        for (const side of [-1, 1]) screw(add(c, [0, 0, side * (separation / 2 + 0.016)]), 0.012, side);
      }
    }
    function cable(controlPoints, color, offset = 0, size = 0.71) {
      // Catmull-Rom keeps a thin continuous cable clear of plate cutouts.
      const p = [controlPoints[0], ...controlPoints, controlPoints[controlPoints.length - 1]];
      for (let segment = 1; segment < p.length - 2; segment++) {
        const a = p[segment - 1], b = p[segment], c = p[segment + 1], d = p[segment + 2];
        const count = Math.max(3, Math.ceil(length(subtract(c, b)) / 0.018));
        for (let j = 0; j < count; j++) {
          const t = j / count, t2 = t * t, t3 = t2 * t;
          const xyz = b.map((value, k) => 0.5 * (2 * value + (-a[k] + c[k]) * t + (2 * a[k] - 5 * value + 4 * c[k] - d[k]) * t2 + (-a[k] + 3 * value - 3 * c[k] + d[k]) * t3));
          xyz[2] += offset;
          emit(xyz, color, null, size, 1);
        }
      }
    }

    // Measured photo landmarks: lower-right shoulder, elbow at left, wrist
    // above/right. The central photographed arm carries NO gripper or paddle.
    const shoulder = [0.055, -0.745, 0];
    const elbow = [-0.72, 0.055, 0];
    const wrist = [0.145, 0.748, 0];

    // The long low base is much wider than the earlier generic pedestal.
    // The servo boxes sit side-by-side; the shoulder bracket is offset right.
    box([-0.21, -1.20, 0], [1.12, 0.065, 0.52], 0, palette.dark, 0.033, true);
    box([-0.25, -1.025, 0.028], [0.305, 0.282, 0.22], 0, palette.green, 0.031);
    box([0.115, -1.015, -0.026], [0.272, 0.312, 0.24], 0, palette.dark, 0.032);
    // Small base bracket beside the rectangular actuator, visibly hollow.
    const baseBracket = [[-0.085,-0.16],[0.082,-0.16],[0.082,0.125],[-0.085,0.16]];
    const bracketHole = [[-0.048,-0.10],[0.044,-0.10],[0.044,0.068],[-0.048,0.09]];
    for (const z of [-0.16,0.14]) planarPlate([-0.50,-1.025,0],[1,0,0],baseBracket,[bracketHole],z,0.024,palette.teal,0.024);
    // A slim rounded shoulder cheek replaces the old squat circular tower.
    for (const z of [-0.155,0.155]) planarPlate([0.052,-0.886,0],[0,1,0],[[-0.16,-0.105],[0.145,-0.105],[0.205,-0.055],[0.205,0.055],[0.14,0.105],[-0.16,0.105]],[],z,0.025,palette.dark,0.027);
    for (let i=0;i<9;i++) dottedLine([-0.368+i*0.028,-1.139,0.143],[-0.368+i*0.028,-0.924,0.143],palette.green,0.020,0.49,0.9);
    for (const x of [-0.69,0.26]) for (const z of [-0.206,0.206]) for (let k=0;k<12;k++) {
      const angle=tau*k/12;
      emit([x+0.021*Math.cos(angle),-1.161,z+0.021*Math.sin(angle)],palette.copper,[0,1,0],0.61,1);
    }

    // Two narrow long rails per link, with true triangular bays and a
    // substantial air gap between front and back plates.
    truss(shoulder,elbow,0.108,3,0.232);
    truss(elbow,wrist,0.099,3,0.222);
    joint(shoulder,0.108,0.293,-0.04);
    joint(elbow,0.094,0.283,-0.64);
    joint(wrist,0.089,0.269,0.62);

    // The photographed bare wrist has two angled rectangular motor blocks,
    // then a small coaxial mounting flange. Servo body proportions follow
    // the manufacturer's 45.22 × 24.72 × 35 mm housing drawing.
    const wristAxis=normalize([0.60,-0.80,0]), wristCross=[0.80,0.60,0];
    const wristAngle=Math.atan2(wristAxis[1],wristAxis[0]);
    const firstWrist=[0.303,0.600,0];
    box(firstWrist,[0.261,0.143,0.202],wristAngle,palette.dark,0.027);
    const secondWrist=[0.474,0.398,0.015];
    box(secondWrist,[0.245,0.139,0.192],wristAngle,palette.teal,0.026);
    for(const c of [firstWrist,secondWrist]) for(const face of [-1,1]) {
      for(const u of [-0.091,0.091]) for(const v of [-0.051,0.051]) screw(add(c,add(scale(wristAxis,u),add(scale(wristCross,v),[0,0,face*0.111]))),0.009,face);
      // Shallow lid seam across the motor, not decorative circular rings.
      dottedLine(add(c,add(scale(wristAxis,-0.065),add(scale(wristCross,-0.070),[0,0,face*0.102]))),add(c,add(scale(wristAxis,-0.065),add(scale(wristCross,0.070),[0,0,face*0.102]))),palette.cream,0.018,0.48);
    }
    function orientedTube(a,b,radius,color,rings=6,sides=28) {
      const axis=normalize(subtract(b,a)), u=normalize(cross(axis,Math.abs(axis[2])<0.85?[0,0,1]:[0,1,0])), v=cross(axis,u);
      for(let k=0;k<rings;k++) for(let j=0;j<sides;j++) {
        const angle=tau*j/sides,n=add(scale(u,Math.cos(angle)),scale(v,Math.sin(angle)));
        emit(add(interpolate(a,b,k/(rings-1)),scale(n,radius)),color,n,0.57,1,true);
      }
      for(const [c,sign] of [[a,-1],[b,1]]) for(let k=1;k<=3;k++) for(let j=0;j<sides;j++) {
        const angle=tau*j/sides,radial=add(scale(u,Math.cos(angle)),scale(v,Math.sin(angle)));
        emit(add(c,scale(radial,radius*k/3)),k===3?palette.cream:color,scale(axis,sign),0.58,1,true);
      }
    }
    const flangeA=add(secondWrist,scale(wristAxis,0.14)),flangeB=add(secondWrist,scale(wristAxis,0.222));
    orientedTube(flangeA,flangeB,0.064,palette.dark,6,26);
    orientedTube(add(flangeB,scale(wristAxis,0.002)),add(flangeB,scale(wristAxis,0.030)),0.091,palette.teal,3,28);
    orientedTube(add(flangeB,scale(wristAxis,0.030)),add(flangeB,scale(wristAxis,0.069)),0.034,palette.copper,4,18);

    // The wire follows the OUTSIDE of each link and loops over the top
    // wrist, as in the photograph; it does not bisect the triangular bays.
    const armWire=[[-0.56,-1.224,0.20],[-0.88,-1.21,0.20],[-0.94,-1.145,0.21],[-0.85,-1.11,0.21],[-0.55,-1.13,0.215],[0.05,-1.20,0.20],[0.21,-1.135,0.205],[0.16,-0.98,0.195],[-0.006,-0.585,0.17],[-0.62,0.024,0.162],[-0.80,0.095,0.162],[-0.83,0.217,0.16],[-0.71,0.307,0.16],[0.035,0.887,0.157],[0.173,0.932,0.15],[0.348,0.801,0.149],[0.439,0.584,0.14]];
    cable(armWire,palette.copper,0,0.66);
    cable(armWire.map(p=>[p[0]+0.012,p[1]-0.012,p[2]]),palette.cream,0.007,0.46);
    for(const q of [[-0.20,-0.38,0.173],[-0.45,-0.135,0.17],[-0.43,0.539,0.163],[-0.12,0.785,0.16]]) dottedLine(add(q,[-0.015,-0.015,0.003]),add(q,[0.015,0.015,0.003]),palette.dark,0.008,0.72);

    // Detached CLAW, enlarged like the image's upper-left inset. The near
    // jaw is a broad triangular cheek with a large triangular opening;
    // its far opposing jaw is long and narrow, leaving a visible pinch gap.
    part='claw';
    const clawPivot=[-1.25,1.105,0.02],clawDirection=normalize([-0.62,-0.785,0]),clawCross=[0.785,-0.62,0];
    const clawAngle=Math.atan2(clawDirection[1],clawDirection[0]);
    const jawShape=[[-0.13,-0.072],[-0.026,-0.14],[0.142,-0.126],[1.060,-0.050],[1.102,0.028],[0.667,0.377],[0.345,0.323],[0.006,0.104]];
    const jawAperture=[[0.250,0.003],[0.925,0.013],[0.612,0.250],[0.377,0.219]];
    planarPlate(clawPivot,clawDirection,jawShape,[jawAperture],0.177,0.045,palette.green,0.019);
    // A smaller rear matching triangle supplies real thickness/perspective;
    // it is deliberately offset and more slender than the near jaw.
    const backOrigin=add(clawPivot,scale(clawCross,-0.17));
    const backShape=[[-0.11,-0.060],[0.026,-0.087],[1.048,-0.040],[1.087,0.017],[0.621,0.18],[0.184,0.13]];
    const backHole=[[0.30,0.005],[0.88,0.008],[0.59,0.105]];
    planarPlate(backOrigin,clawDirection,backShape,[backHole],-0.153,0.038,palette.teal,0.021);
    // Cross-ribs stop at the hinge and heel. They never fill the open jaw.
    box(add(clawPivot,scale(clawDirection,0.18)),[0.13,0.114,0.345],clawAngle,palette.dark,0.030);
    box(add(clawPivot,add(scale(clawDirection,0.32),scale(clawCross,0.22))),[0.256,0.172,0.255],clawAngle,palette.dark,0.026);
    // Rectangular mount at the rear and its hanging rotary coupling.
    const clawMount=[-1.625,1.335,-0.038];
    box(clawMount,[0.435,0.050,0.326],-0.035,palette.teal,0.026);
    box([-1.41,1.225,-0.015],[0.316,0.077,0.18],-0.67,palette.dark,0.027);
    orientedTube([-1.635,1.306,-0.038],[-1.635,1.155,-0.038],0.102,palette.green,9,30);
    orientedTube([-1.635,1.154,-0.038],[-1.635,1.108,-0.038],0.074,palette.dark,4,27);
    // Shallow hinge, mounting bolts, and serrated gripping edges.
    axialCylinder(clawPivot,0.127,0.426,palette.teal,35,5);
    for(const z of [-0.222,0.244]) {
      screw(add(clawPivot,[0,0,z]),0.020,z>0?1:-1);
      for(let k=0;k<5;k++) {
        const angle=tau*k/5+0.32;
        screw(add(clawPivot,[0.090*Math.cos(angle),0.090*Math.sin(angle),z]),0.012,z>0?1:-1);
      }
    }
    for(let i=0;i<23;i++) {
      const t=0.25+i*0.032;
      const near=add(clawPivot,add(scale(clawDirection,t),scale(clawCross,-0.077)));
      dottedLine(add(near,[0,0,0.203]),add(near,add(scale(clawCross,0.025),[0,0,0.203])),palette.cream,0.011,0.52);
      const far=add(backOrigin,add(scale(clawDirection,t),scale(clawCross,0.006)));
      dottedLine(add(far,[0,0,-0.129]),add(far,add(scale(clawCross,-0.026),[0,0,-0.129])),palette.green,0.011,0.49);
    }

    // Detached PADDLE: a broad rounded blade, short neck, and rectangular
    // servo/mount above it. The blade is narrower at its shoulder and wider
    // toward its rounded end, matching the supplied product illustration.
    part='paddle';
    const paddleCenter=[1.405,0.467,0.008],paddleAxis=normalize([0.295,-0.955,0]),paddleCross=[0.955,0.295,0];
    const paddleAngle=Math.atan2(paddleAxis[1],paddleAxis[0]);
    const blade=[];
    for(let i=0;i<112;i++) {
      const a=tau*i/112,u=0.637*Math.cos(a),t=(u+0.637)/1.274;
      const width=0.450*(0.74+0.26*Math.pow(t,0.7));
      blade.push([u,width*Math.sin(a)]);
    }
    planarPlate(paddleCenter,paddleAxis,blade,[],0,0.049,palette.green,0.0157);
    // Narrow central spine on rear of the neck only; blade face stays clear.
    const neckCenter=add(paddleCenter,scale(paddleAxis,-0.726));
    box(neckCenter,[0.235,0.153,0.16],paddleAngle,palette.dark,0.024);
    const paddleMotor=add(paddleCenter,scale(paddleAxis,-0.94));
    box(paddleMotor,[0.307,0.244,0.243],paddleAngle,palette.teal,0.027);
    // A small rectangular mounting cap above the servo is tilted with it.
    box(add(paddleMotor,scale(paddleAxis,-0.172)),[0.035,0.260,0.259],paddleAngle,palette.dark,0.025);
    for(const side of [-1,1]) {
      const z=side*0.137;
      for(const u of [-0.108,0.108]) for(const v of [-0.081,0.081]) screw(add(paddleMotor,add(scale(paddleAxis,u),add(scale(paddleCross,v),[0,0,z]))),0.015,side);
      // Two visible neck bolts anchor the paddle to its replaceable mount.
      for(const u of [-0.065,0.065]) screw(add(neckCenter,add(scale(paddleAxis,u),[0,0,side*0.093])),0.012,side);
    }

    // Match the reference inset scales: the detached claw is enlarged,
    // while the paddle's mount sits slightly lower than the top image edge.
    for (const p of points) {
      if (p.part === 'claw') {
        p.x = -1.58 + (p.x + 1.58) * 1.12;
        p.y = 0.795 + (p.y - 0.795) * 1.12;
        p.z *= 1.12;
      } else if (p.part === 'paddle') p.y -= 0.12;
    }
    return points;
  }

  root.ProjectModels = { resistor, voxel, boat, arm };
})(typeof window !== 'undefined' ? window : globalThis);
