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
    return {points,mesh:{part:'resistor',positions:new Float32Array(positions),indices:new Uint32Array(indices)},flat:false};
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
    data.mesh.part='jetski';
    gameBall(data.points,[1.04,.96,-.12],.45);
    // The craft planes across a small patch of water, with a stern wake.
    for(const sign of [-1,1]) for(let lane=0;lane<3;lane++)for(let i=0;i<84;i++){
      const t=i/83,p=[.97-2.95*t,-.80+.025*Math.sin(t*TAU*2+lane),sign*(.20+.65*Math.pow(t,.85)+lane*.09)];
      point(data.points,p,lane===0?C.green:C.teal,lane===0?.68:.54);
      data.points[data.points.length-1].part='wake';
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
    function planarPlate(origin, axis, polygon, holes, z, thickness, color, spacing = 0.027, fillEdges = false) {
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
          const depths = fillEdges ? Array.from({length: Math.ceil(thickness / spacing) + 1}, (_, k) => -1 + 2 * k / Math.ceil(thickness / spacing)) : [-1, 1];
          for (let j = 0; j < count; j++) for (const face of depths) {
            const p = interpolate(a, b, j / count);
            const edgeColor = isHole ? palette.green : (fillEdges && Math.abs(face) < .999 ? color : palette.cream);
            emit(transform(p, z + face * thickness / 2), edgeColor, n, isHole ? 0.68 : 0.74, 1, true);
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

    function triangle(a,b,c,color,spacing=0.029) {
      const normal=normalize(cross(subtract(b,a),subtract(c,a)));
      const n=Math.max(2,Math.ceil(Math.max(length(subtract(b,a)),length(subtract(c,a)),length(subtract(c,b)))/spacing));
      for(let i=0;i<=n;i++) for(let j=0;j<=n-i;j++) emit(add(a,add(scale(subtract(b,a),i/n),scale(subtract(c,a),j/n))),color,normal,0.60,0.96,true);
    }
    function prismBar(a,b,width,depth,color) {
      const axis=normalize(subtract(b,a));
      const v=normalize(cross(axis,Math.abs(axis[2])<.9?[0,0,1]:[0,1,0]));
      const w=cross(axis,v),count=Math.max(2,Math.ceil(length(subtract(b,a))/.026));
      for(let i=0;i<=count;i++) for(let j=0;j<=2;j++) for(const sign of [-1,1]) {
        const t=j/2-.5,center=interpolate(a,b,i/count);
        emit(add(center,add(scale(v,sign*width/2),scale(w,t*depth))),color,scale(v,sign),.62,.98,true);
        emit(add(center,add(scale(v,t*width),scale(w,sign*depth/2))),color,scale(w,sign),.62,.98,true);
      }
    }
    function xLink(a,b,halfWidth,separation,color) {
      const axis=subtract(b,a),L=length(axis),u=normalize(axis),v=[-u[1],u[0],0];
      const outer=[[-.065,-.062],[.035,-halfWidth],[L-.030,-halfWidth],[L+.055,-.065],[L+.055,.065],[L-.030,halfWidth],[.035,halfWidth],[-.065,.062]];
      const start=.145,end=L-.145,mid=(start+end)/2,h=halfWidth-.035;
      // Four separate voids leave an actual X of material, not a zig-zag
      // strip. Front and back cheeks are tied into a deep open box frame.
      const holes=[[[start+.026,-h],[end-.026,-h],[mid,-.040]],[[start+.026,h],[mid,.040],[end-.026,h]],[[start,-h+.026],[start,h-.026],[mid-.069,0]],[[end,-h+.026],[mid+.069,0],[end,h-.026]]];
      for(const z of [-separation/2,separation/2]) planarPlate(a,axis,outer,holes,z,.038,color,.025);
      for(const t of [.075,.925]) {
        const p=interpolate(a,b,t);
        box(p,[.085,halfWidth*1.65,separation-.028],Math.atan2(u[1],u[0]),color,.043);
      }
      // An X across the depth face is particularly clear when dragged.
      for(const s of [-1,1]) {
        const p=add(interpolate(a,b,.19),add(scale(v,-halfWidth+.015),[0,0,s*(separation/2-.024)]));
        const q=add(interpolate(a,b,.81),add(scale(v,-halfWidth+.015),[0,0,-s*(separation/2-.024)]));
        prismBar(p,q,.024,.023,color);
      }
    }
    function transverseServo(p,along,width,depth,cheekColor) {
      const u=normalize(along),v=[-u[1],u[0],0],angle=Math.atan2(u[1],u[0]);
      const housing=add(p,scale(u,-.075));
      box(housing,[.234,width,depth-.04],angle,palette.dark,.036);
      // Compact semicircular yoke cheeks expose the rectangular transverse
      // servo between them. Four screws sit on a small flat horn.
      const profile=[[-.15,-width*.52],[-.15,width*.52],[.01,width*.59],[.096,.052],[.104,-.031],[.056,-width*.56]];
      for(const side of [-1,1]) {
        planarPlate(p,u,profile,[],side*(depth/2+.007),.026,cheekColor,.027);
        const center=add(p,[0,0,side*(depth/2+.025)]);
        axialCylinder(center,.060,.012,palette.dark,21,2);
        for(const delta of [[-.034,-.020],[.035,-.020],[0,.036]]) screw(add(center,[delta[0],delta[1],side*.009]),.010,side);
        screw(add(center,[0,0,side*.012]),.013,side);
      }
    }

    const shoulder=[.055,-.745,0],elbow=[-.72,.055,0],wrist=[.145,.748,0];
    box([-.21,-1.20,0],[1.12,.055,.56],0,palette.dark,.037,true);
    // Pale faceted yaw cover around the low horizontal servo, independently
    // visible in the new top and side photographs.
    const footprint=[[-.44,-.20],[-.33,-.265],[.22,-.26],[.36,-.13],[.34,.13],[.18,.255],[-.29,.24],[-.45,.105]];
    const bottom=footprint.map(([x,z])=>[x,-1.169,z]);
    const top=footprint.map(([x,z])=>[x*.88-.015,-.974,z*.81]);
    for(let i=0;i<footprint.length;i++) {
      const j=(i+1)%footprint.length;
      triangle(bottom[i],bottom[j],top[j],palette.cream,.035);
      triangle(bottom[i],top[j],top[i],palette.cream,.035);
      triangle([-.08,-.974,0],top[i],top[j],palette.cream,.034);
    }
    box([.020,-.951,0],[.272,.075,.179],0,palette.dark,.024);
    // Horizontal yaw horn rotates about world Y, separate from the later
    // transverse shoulder hinge, whose shaft runs across world Z.
    orientedTube([.055,-.909,0],[.055,-.887,0],.094,palette.dark,3,20);
    // The shoulder yoke rises from one end of the horizontal yaw servo.
    box([.058,-.887,0],[.225,.198,.277],0,palette.dark,.030);
    // Small exposed controller PCB beside the pale cover, with real raised
    // connectors and ICs rather than a closed second pedestal box.
    box([-.565,-1.080,.050],[.257,.029,.268],0,palette.teal,.025);
    box([-.562,-1.046,.053],[.089,.035,.095],0,palette.dark,.017);
    box([-.629,-1.042,-.030],[.060,.049,.077],0,palette.cream,.017);
    box([-.493,-1.032,-.040],[.050,.066,.072],0,palette.green,.017);
    box([-.576,-1.034,.148],[.085,.053,.057],0,palette.dark,.017);
    for(let i=0;i<6;i++) for(const sign of [-1,1]) dottedLine([-.611+i*.018,-1.024,.053+sign*.048],[-.611+i*.018,-1.024,.053+sign*.071],palette.copper,.009,.43);
    for(const x of [-.666,-.466]) for(const z of [-.057,.158]) for(let k=0;k<9;k++) {
      const a=tau*k/9;emit([x+.013*Math.cos(a),-1.059,z+.013*Math.sin(a)],palette.copper,[0,1,0],.6,1);
    }
    // Photo-correct material distinction and substantially deeper linkage.
    xLink(shoulder,elbow,.134,.350,palette.dark);
    xLink(elbow,wrist,.121,.301,palette.copper);
    transverseServo(shoulder,subtract(elbow,shoulder),.176,.366,palette.dark);
    transverseServo(elbow,subtract(wrist,elbow),.162,.342,palette.copper);
    transverseServo(wrist,[.6,-.8,0],.151,.282,palette.copper);

    const wristAxis=normalize([.60,-.80,0]),wristCross=[.80,.60,0],wristAngle=Math.atan2(wristAxis[1],wristAxis[0]);
    const firstWrist=[.303,.600,0],secondWrist=[.474,.398,.015];
    box(firstWrist,[.261,.143,.202],wristAngle,palette.dark,.029);
    box(secondWrist,[.245,.139,.192],wristAngle,palette.dark,.029);
    for(const c of [firstWrist,secondWrist]) for(const side of [-1,1]) for(const u of [-.091,.091]) for(const v of [-.051,.051]) screw(add(c,add(scale(wristAxis,u),add(scale(wristCross,v),[0,0,side*.111]))),.009,side);
    const flangeA=add(secondWrist,scale(wristAxis,.14)),flangeB=add(secondWrist,scale(wristAxis,.222));
    orientedTube(flangeA,flangeB,.064,palette.dark,5,25);
    orientedTube(add(flangeB,scale(wristAxis,.002)),add(flangeB,scale(wristAxis,.030)),.091,palette.teal,3,26);
    orientedTube(add(flangeB,scale(wristAxis,.030)),add(flangeB,scale(wristAxis,.069)),.034,palette.copper,3,17);
    const route=[[-.56,-1.06,.20],[-.77,-1.19,.22],[-.56,-1.24,.23],[.10,-1.205,.22],[.20,-1.09,.21],[.11,-.93,.225],[-.015,-.585,.225],[-.62,.024,.219],[-.82,.11,.207],[-.83,.235,.194],[-.71,.307,.189],[.035,.887,.181],[.173,.932,.168],[.348,.801,.160],[.439,.584,.151]];
    cable(route,palette.copper,0,.63);
    cable(route.map(p=>[p[0]+.012,p[1]-.012,p[2]]),palette.cream,.006,.48);
    cable([[-.595,-1.02,.025],[-.50,-.93,.08],[-.59,-.17,.09],[-.52,.32,.10],[.12,.83,.07],[.38,.64,.06]],palette.dark,.005,.84);
    for(const p of [[-.25,-.34,.227],[-.58,-.02,.221],[-.36,.58,.192]]) box(p,[.047,.056,.045],-.70,palette.cream,.018);

    // CLAW V6. L runs heel-to-tip, H is the upward servo shaft, C spans
    // the mouth. The top view is two broad, tapered fingers, not thin rails.
    part='claw';
    const clawStart=points.length;
    const clawOrigin=[-1.25,1.105,.020];
    const clawL=normalize([-.620,-.785,0]);
    const clawH=normalize([-.785,.620,0]);
    const clawC=[0,0,1];
    function tagged(component,draw) {
      const first=points.length;draw();
      for(let i=first;i<points.length;i++) points[i].component=component;
      return first;
    }
    function transformRange(first,mapPosition,mapNormal) {
      for(let i=first;i<points.length;i++) {
        const p=points[i];[p.x,p.y,p.z]=mapPosition([p.x,p.y,p.z]);
        if(p.nx!==undefined) [p.nx,p.ny,p.nz]=normalize(mapNormal([p.nx,p.ny,p.nz]));
      }
    }
    // Short, deep triangular bodies with real side openings. The filled edge
    // faces are the broad top spines visible in the supplied top photograph.
    const darkProfile=[[-.040,.106],[.165,.106],[.765,-.021],[.795,-.052],[.778,-.093],[.144,-.299],[-.040,-.260]];
    const darkCutout=[[.205,.002],[.619,-.071],[.570,-.119],[.238,-.210],[.201,-.167]];
    const paleProfile=[[-.119,.091],[.055,.091],[.786,-.025],[.806,-.049],[.797,-.078],[.150,-.202],[-.120,-.169]];
    const paleCutout=[[.204,-.001],[.626,-.065],[.576,-.096],[.237,-.139],[.204,-.109]];
    const hinge=[.070,.110,.205],movingAngle=-.230;
    const ca=Math.cos(movingAngle),sa=Math.sin(movingAngle);
    function movingPosition(p) {
      const l=p[0]-hinge[0],c=p[2]-hinge[2];
      return [hinge[0]+l*ca-c*sa,p[1],hinge[2]+l*sa+c*ca];
    }
    function movingNormal(n) {return [n[0]*ca-n[2]*sa,n[1],n[0]*sa+n[2]*ca];}
    function finger(component,profile,cutout,width,center,centerSlope,widthSlope,color,moving) {
      const first=tagged(component,()=>planarPlate([0,0,0],[1,0,0],profile,[cutout],0,width,color,.019,true));
      for(let i=first;i<points.length;i++) {
        const p=points[i],t=p.x,widthScale=1+widthSlope*t,z=p.z;
        const position=[t,p.y+.095*t,center+centerSlope*t+z*widthScale];
        const normal=normalize([p.nx-.095*p.ny-(centerSlope+z*widthSlope)*p.nz/widthScale,p.ny,p.nz/widthScale]);
        [p.x,p.y,p.z]=moving?movingPosition(position):position;
        [p.nx,p.ny,p.nz]=moving?movingNormal(normal):normal;
      }
    }
    finger('jaw_pale',paleProfile,paleCutout,.120,-.130,.072,-.375,palette.cream,false);
    finger('jaw_dark',darkProfile,darkCutout,.180,.205,0,-.560,palette.dark,true);
    tagged('jaw_pale_tip',()=>box([.781,.024,-.074],[.054,.061,.087],0,palette.cream,.013));
    const darkTipStart=tagged('jaw_dark_tip',()=>box([.772,.024,.205],[.054,.065,.102],0,palette.dark,.013));
    transformRange(darkTipStart,movingPosition,movingNormal);
    tagged('fixed_cradle',()=>{
      box([-.151,-.055,-.035],[.082,.272,.310],0,palette.dark,.027);
      box([-.085,-.177,-.094],[.184,.051,.175],0,palette.cream,.022);
    });
    // The H-axis shaft is at the moving finger's heel, to one side of the
    // mouth. The four-screw face and its rounded heel turn with that finger.
    tagged('claw_servo',()=>box([-.030,-.039,hinge[2]],[.270,.257,.220],0,palette.dark,.032));
    const hornStart=tagged('horn_top',()=>{
      orientedTube([hinge[0],.098,hinge[2]],[hinge[0],.126,hinge[2]],.074,palette.dark,3,25);
      // Draw an L-C plate, then turn its extrusion axis onto H.
      const plateStart=points.length;
      const heel=[[-.112,-.070],[-.094,-.103],[.024,-.108],[.091,-.068],[.134,-.044],[.134,.074],[-.068,.103],[-.112,.057]];
      planarPlate([0,0,0],[1,0,0],heel,[],0,.028,palette.dark,.017,true);
      transformRange(plateStart,p=>[hinge[0]+p[0],.136+p[2],hinge[2]+p[1]],n=>[n[0],n[2],n[1]]);
      for(const l of [-.046,.046]) for(const c of [-.046,.046]) {
        orientedTube([hinge[0]+l,.151,hinge[2]+c],[hinge[0]+l,.164,hinge[2]+c],.015,palette.cream,2,11);
        dottedLine([hinge[0]+l-.007,.167,hinge[2]+c],[hinge[0]+l+.007,.167,hinge[2]+c],palette.dark,.005,.43);
      }
    });
    transformRange(hornStart,movingPosition,movingNormal);

    // Camera assembly: optical axis and PCB normal are the same vector.
    // Preserve the reference-matched board, barrel, mount and optical axis.
    // The raised contact toes keep this ray inside the shortened mouth. All
    // camera hardware shares one rigid pose; its support stays behind the PCB.
    const boardCenter=[.060,.390,0];
    const opticalTarget=[.900,-.030,-.023];
    const opticalAxis=normalize(subtract(opticalTarget,boardCenter));
    const cameraRight=normalize(cross([0,1,0],opticalAxis));
    const cameraUp=normalize(cross(opticalAxis,cameraRight));
    const cameraPosition=p=>add(boardCenter,add(scale(cameraRight,p[0]),add(scale(cameraUp,p[1]),scale(opticalAxis,p[2]))));
    const cameraNormal=n=>add(scale(cameraRight,n[0]),add(scale(cameraUp,n[1]),scale(opticalAxis,n[2])));
    const cameraStart=points.length;
    tagged('camera_frame',()=>{
      box([0,0,-.031],[.389,.328,.035],0,palette.dark,.031);
      box([0,-.149,-.059],[.356,.039,.051],0,palette.dark,.024);
    });
    tagged('camera_board',()=>{
      box([0,0,0],[.371,.306,.017],0,palette.copper,.028);
      box([0,0,.011],[.349,.285,.006],0,palette.dark,.028);
      for(const x of [-.151,.151]) for(const y of [-.121,.121]) axialCylinder([x,y,.019],.015,.018,palette.cream,10,2);
      // Small off-axis chips, header pins, and the visible PCB edge.
      for(let i=0;i<6;i++) box([-.148+i*.022,.112,.023],[.014,.020,.011],0,palette.cream,.010);
      for(let i=0;i<4;i++) box([.133,-.070+i*.042,.024],[.030,.019,.013],0,palette.green,.012);
      box([-.115,-.085,.029],[.052,.040,.022],0,palette.dark,.014);
      box([.020,-.111,-.057],[.092,.039,.032],0,palette.cream,.017);
    });
    tagged('camera_lens',()=>{
      axialCylinder([0,0,.034],.083,.033,palette.dark,31,4);
      axialCylinder([0,0,.087],.069,.083,palette.dark,31,7);
      axialCylinder([0,0,.137],.060,.026,palette.dark,30,3);
    });
    tagged('camera_glass',()=>{
      for(let ring=1;ring<=4;ring++) for(let j=0;j<ring*10;j++) {
        const a=tau*j/(ring*10),r=.049*ring/4;
        emit([r*Math.cos(a),r*Math.sin(a),.153],ring===4?palette.green:palette.teal,[0,0,1],.48,.95,true);
      }
    });
    transformRange(cameraStart,cameraPosition,cameraNormal);
    // Bracket and cable run behind the heel, never across the optical path.
    tagged('camera_support',()=>{
      const rear=add(boardCenter,scale(opticalAxis,-.064));
      prismBar([-.162,.105,-.130],add(rear,scale(cameraRight,.145)),.042,.038,palette.dark);
      prismBar([-.162,.105,.130],add(rear,scale(cameraRight,-.145)),.042,.038,palette.dark);
      box([-.169,.099,0],[.052,.079,.294],0,palette.dark,.024);
      cable([[-.16,.085,-.11],[-.23,.19,-.15],add(rear,scale(cameraRight,.10)),add(boardCenter,add(scale(cameraRight,.09),scale(opticalAxis,-.075)))],palette.dark,0,.70);
    });

    // Place this intrinsic assembly into the original exploded scene.
    const worldPosition=p=>add(clawOrigin,add(scale(clawL,p[0]),add(scale(clawH,p[1]),scale(clawC,p[2]))));
    const worldNormal=n=>add(scale(clawL,n[0]),add(scale(clawH,n[1]),scale(clawC,n[2])));
    transformRange(clawStart,worldPosition,worldNormal);
    // PING-PONG PADDLE: the round blade meets its actuator through a very
    // short neck. This is a robot tool, not a full-length hand-held handle.
    part='paddle';
    const paddleCenter=[1.445,.302,.008],paddleAxis=normalize([.295,-.955,0]),paddleCross=[.955,.295,0],paddleAngle=Math.atan2(paddleAxis[1],paddleAxis[0]);
    const blade=[];
    for(let i=0;i<108;i++) {
      const a=tau*i/108,u=.496*Math.cos(a),t=(u+.496)/.992;
      const width=.440*(.84+.16*t);
      blade.push([u,width*Math.sin(a)]);
    }
    planarPlate(paddleCenter,paddleAxis,blade,[],0,.048,palette.green,.0175);
    // The mount collar ends at u=-.525 and the blade ends at -.496:
    // only .029 (3% of the blade length) remains as exposed neck.
    planarPlate(paddleCenter,paddleAxis,[[-.540,-.052],[-.467,-.088],[-.376,-.175],[-.351,-.147],[-.477,-.050],[-.477,.050],[-.351,.147],[-.376,.175],[-.467,.088],[-.540,.052]],[],0,.060,palette.copper,.020);
    const handleCenter=add(paddleCenter,scale(paddleAxis,-.520));
    box(handleCenter,[.140,.104,.073],paddleAngle,palette.copper,.019);
    const paddleMotor=add(paddleCenter,scale(paddleAxis,-.690));
    box(paddleMotor,[.257,.215,.220],paddleAngle,palette.dark,.027);
    box(add(paddleMotor,scale(paddleAxis,.140)),[.050,.144,.126],paddleAngle,palette.copper,.020);
    box(add(paddleMotor,scale(paddleAxis,-.151)),[.032,.233,.236],paddleAngle,palette.dark,.026);
    for(const side of [-1,1]) for(const u of [-.083,.083]) for(const v of [-.067,.067]) screw(add(paddleMotor,add(scale(paddleAxis,u),add(scale(paddleCross,v),[0,0,side*.124]))),.012,side);
    for(const p of points) {
      if(p.part==='claw') {
        p.x=-1.58+(p.x+1.58)*1.12;p.y=.795+(p.y-.795)*1.12;p.z*=1.12;
      } else if(p.part==='paddle') {p.y-=.09;p.x-=.016;}
    }
    return points;
  }

  root.ProjectModels = { resistor, voxel, boat, arm };
})(typeof window !== 'undefined' ? window : globalThis);
