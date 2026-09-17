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
    const out = [];
    // A ceramic barrel with gently rounded shoulders, four painted bands,
    // two metal end caps, and long bent axial leads.
    for (let i = 0; i < 49; i++) {
      const x = -0.76 + 1.52 * i / 48;
      const shoulder = Math.max(0, (Math.abs(x) - 0.55) / 0.21);
      const radius = 0.32 - 0.12 * shoulder * shoulder;
      let color = C.light;
      if (x > -0.51 && x < -0.36) color = C.copper;
      if (x > -0.22 && x < -0.08) color = C.dark;
      if (x > 0.06 && x < 0.20) color = C.teal;
      if (x > 0.45 && x < 0.54) color = C.copper;
      for (let j = 0; j < 32; j++) {
        const theta = TAU * j / 32;
        point(out, [x, radius * Math.cos(theta), radius * Math.sin(theta)], color, color === C.dark ? 1.2 : 1);
      }
    }
    for (const sign of [-1, 1]) {
      tube(out, [sign * 0.74, 0, 0], [sign * 0.80, 0, 0], 0.19, 3, 22, C.copper, true);
      tube(out, [sign * 0.79, 0, 0], [sign * 1.25, 0, 0], 0.025, 20, 5, C.green);
      tube(out, [sign * 1.25, 0, 0], [sign * 1.48, sign * -0.14, 0], 0.025, 12, 5, C.green);
    }
    return out;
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

  function soccerBall(out, center, radius) {
    // A truncated icosahedron: 12 pentagons and 20 hexagons, projected
    // to a sphere. Each face has a dark seam and a separated inset fill.
    const phi = (1 + Math.sqrt(5)) / 2, vertices = [];
    for (const a of [-1, 1]) for (const b of [-1, 1]) {
      vertices.push([0, a, b * phi], [a, b * phi, 0], [b * phi, 0, a]);
    }
    const neighbors = vertices.map((v, i) => vertices.map((w, j) => Math.abs(Math.hypot(...sub(v, w)) - 2) < 1e-6 ? j : -1).filter(j => j >= 0 && j !== i));
    const directed = (a, b) => unit(add(mul(vertices[a], 2 / 3), mul(vertices[b], 1 / 3)));
    const faces = [];
    for (let a = 0; a < 12; a++) {
      const normal = unit(vertices[a]), axis = unit(cross(normal, Math.abs(normal[1]) > 0.9 ? [1, 0, 0] : [0, 1, 0]));
      const other = cross(normal, axis);
      const poly = neighbors[a].map(b => directed(a, b));
      poly.sort((p, q) => Math.atan2(dot(p, other), dot(p, axis)) - Math.atan2(dot(q, other), dot(q, axis)));
      faces.push({ poly, pentagon: true });
    }
    for (let a = 0; a < 12; a++) for (const b of neighbors[a]) for (const c of neighbors[b]) {
      if (a < b && b < c && neighbors[c].includes(a)) faces.push({
        poly: [directed(a, b), directed(b, a), directed(b, c), directed(c, b), directed(c, a), directed(a, c)], pentagon: false
      });
    }
    const sampled = new Set();
    for (const { poly, pentagon } of faces) {
      const mid = unit(poly.reduce((s, p) => add(s, p), [0, 0, 0]));
      // Uniform triangular samples keep the 12 dark pentagons legible.
      // Normals hide the far hemisphere instead of superimposing its seams.
      for (let k = 0; k < poly.length; k++) {
        const a = poly[k], b = poly[(k + 1) % poly.length], steps = 5;
        for (let i = 0; i <= steps; i++) for (let j = 0; j <= i; j++) {
          const t = i / steps, edge = lerp(a, b, i ? j / i : 0);
          const n = unit(lerp(mid, edge, t));
          const key=n.map(v=>Math.round(v*1e5)).join();
          if(sampled.has(key)) continue; sampled.add(key);
          const q = add(center, mul(n, radius));
          out.push({ x:q[0], y:q[1], z:q[2], nx:n[0], ny:n[1], nz:n[2],
            color:pentagon ? '#3f776c' : C.light, size:pentagon ? .76 : .85,
            opacity:pentagon ? .88 : 1, shell:true });
        }
      }
    }
  }

  function boat() {
    const out = [];
    const surface = (p, n, color, size=.8, opacity=1) => {
      out.push({x:p[0],y:p[1],z:p[2],nx:n[0],ny:n[1],nz:n[2],color,size,opacity,shell:true});
    };
    // A planing hull: broad transom, rising chine, narrow pointed bow.
    const stations = [[0,.31],[.12,.43],[.38,.48],[.61,.46],[.79,.34],[.94,.14],[1,.012]];
    const width = t => {
      let k=1; while(k<stations.length-1 && stations[k][0]<t) k++;
      const [a,wa]=stations[k-1],[b,wb]=stations[k];
      const u=(t-a)/(b-a);return wa+(wb-wa)*u;
    };
    const hull = (t,a) => {
      const w=width(t),x=-1.38+2.8*t,rise=.17*Math.pow(t,3);
      return [x,-.30+rise-.31*Math.sin(a)*Math.pow(Math.sin(Math.PI*(.12+.88*t)),.6),w*Math.cos(a)];
    };
    for(let i=0;i<=82;i++) for(let j=0;j<=26;j++) {
      const t=i/82,a=Math.PI*j/26,p=hull(t,a);
      const along=sub(hull(Math.min(1,t+.001),a),hull(Math.max(0,t-.001),a));
      const around=sub(hull(t,Math.min(Math.PI,a+.001)),hull(t,Math.max(0,a-.001)));
      const n=unit(cross(around,along));
      surface(p,n,j<3||j>23?C.light:C.teal,j<3||j>23?.95:.73);
    }
    // Closed transom, rear boarding step, and twin footwells.
    for(let i=0;i<=18;i++) for(let j=0;j<=7;j++) {
      const z=-.31+.62*i/18,y=-.31-.16*j/7;
      surface([-1.385,y,z],[-1,0,0],C.green,.77);
    }
    const deck = (t,s) => {
      const x=-1.38+2.8*t, w=width(t), rise=.17*Math.pow(t,3);
      const hood=.40*Math.exp(-Math.pow((t-.72)/.195,2));
      return [x,-.295+rise+hood*Math.pow(Math.max(0,1-s*s),1.6),w*s];
    };
    for(let i=0;i<=80;i++) for(let j=0;j<=28;j++) {
      const t=i/80,s=-1+2*j/28,p=deck(t,s);
      const along=sub(deck(Math.min(1,t+.001),s),deck(Math.max(0,t-.001),s));
      const across=sub(deck(t,Math.min(1,s+.001)),deck(t,Math.max(-1,s-.001)));
      const n=unit(cross(across,along));
      const footwell=t<.58&&Math.abs(s)>.42&&Math.abs(s)<.81;
      const stripe=t>.59&&Math.abs(s)>.35&&Math.abs(s)<.52;
      surface(p,n,Math.abs(s)>.87?C.light:footwell?'#4c8070':stripe?C.copper:C.green,.8);
    }
    // Raised two-level saddle, with a stitched center ridge.
    const saddle = (t,a) => {
      const w=.16*Math.pow(Math.sin(Math.PI*(.05+.9*t)),.28);
      const y=-.165+.15*Math.pow(Math.sin(Math.PI*t),.32)+.055*(1-t);
      return [-1.03+1.22*t,y+.10*Math.sin(a),w*Math.cos(a)];
    };
    for(let i=0;i<=40;i++) for(let j=0;j<=16;j++) {
      const t=i/40,a=Math.PI*j/16;
      const along=sub(saddle(Math.min(1,t+.001),a),saddle(Math.max(0,t-.001),a));
      const around=sub(saddle(t,Math.min(Math.PI,a+.001)),saddle(t,Math.max(0,a-.001)));
      surface(saddle(t,a),unit(cross(along,around)),j===8?C.copper:'#567f70',.86);
    }
    // Close the saddle sides down to the deck rather than leaving a floating shell.
    for(const sign of [-1,1]) for(let i=0;i<=40;i++) for(let j=0;j<9;j++) {
      const t=i/40,x=-1.03+1.22*t;
      const w=.16*Math.pow(Math.sin(Math.PI*(.05+.9*t)),.28);
      const top=-.165+.15*Math.pow(Math.sin(Math.PI*t),.32)+.055*(1-t);
      surface([x,-.26+(top+.26)*j/8,sign*w],[0,0,sign],'#567f70',.85);
    }
    // Clean, paired rub rails and the textured rear deck.
    for(const sign of [-1,1]) {
      for(let i=0;i<=90;i++) {
        const t=i/90,p=hull(t,sign===1?0:Math.PI);
        point(out,add(p,[0,.018,0]),C.light,1.02);
        if(t>.12&&t<.57&&i%2===0) {
          const q=deck(t,sign*.78),r=deck(t,sign*.54);
          line(out,add(q,[0,.012,0]),add(r,[0,.012,0]),4,C.copper,.61);
        }
      }
    }
    for(let i=0;i<9;i++) line(out,[-1.35+i*.023,-.273,-.27],[-1.35+i*.023,-.273,.27],15,C.copper,.72);
    // Stem, control pod, swept handlebars, rubber grips.
    tube(out,[.25,-.04,0],[.10,.37,0],.037,12,7,C.teal);
    beam(out,[.10,.37,-.11],[.10,.37,.11],.11,.10,8,4,C.green);
    for(const sign of [-1,1]) {
      tube(out,[.10,.385,sign*.07],[-.015,.38,sign*.30],.022,13,6,C.light);
      tube(out,[-.015,.38,sign*.30],[-.105,.355,sign*.38],.033,8,8,C.copper);
    }
    // Jet nozzle and a few deliberately sparse spray points.
    tube(out,[-1.39,-.44,0],[-1.51,-.44,0],.075,5,14,C.copper,true);
    for(const sign of [-1,1]) for(let lane=0;lane<3;lane++) for(let i=0;i<66;i++) {
      const t=i/65,x=1.08-2.92*t,z=sign*(.18+.67*Math.pow(t,.82)+lane*.095);
      const p=[x,-.66+.026*Math.sin(t*TAU*2+lane),z];
      point(out,p,lane===0?C.green:C.teal,lane===0?.72:.55);
      out[out.length-1].opacity=(.24+.7*Math.sin(Math.PI*t))*(1-lane*.21);
    }
    for(let i=0;i<30;i++) {
      const t=i/29;point(out,[-1.5-.35*t,-.47+.12*Math.sin(Math.PI*t),.08*Math.sin(i*2.4)],C.light,.65);
      out[out.length-1].opacity=1-t;
    }
    soccerBall(out,[.82,.90,-.05],.39);
    return out;
  }

  function arm() {
    const points = [];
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
      const dot = { x: p[0], y: p[1], z: p[2], color, size, opacity };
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
    function planarPlate(origin, axis, polygon, holes, z, thickness, color, spacing = 0.039) {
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
          const direction = subtract(b, a), count = Math.ceil(length(direction) / 0.031);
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
      spacing *= 1.13;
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
      const start = 0.17, end = total - 0.17, cell = (end - start) / holesCount, inner = halfWidth - 0.045;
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

    const shoulder = [0.32, -0.76, 0];
    const elbow = [-0.63, 0.18, 0];
    const wrist = [0.43, 1.01, 0];
    // Low, clearly rectangular base with a modest turntable and support.
    box([0.09, -1.13, 0], [1.03, 0.075, 0.64], 0, palette.dark, 0.048, true);
    box([0.25, -0.94, 0], [0.35, 0.31, 0.34], 0, palette.green, 0.047);
    box([-0.11, -0.985, 0.075], [0.34, 0.225, 0.29], 0, palette.dark, 0.045);
    for (let i = 0; i < 6; i++) dottedLine([-0.25 + 0.042 * i, -1.065, 0.224], [-0.25 + 0.042 * i, -0.905, 0.224], palette.green, 0.026, 0.61, 0.8);
    for (const x of [-0.32, 0.51]) for (const z of [-0.25, 0.25]) {
      // Base bolts have upward normals and concentric dots in the XZ plane.
      for (let k = 0; k < 9; k++) {
        const a = tau * k / 9;
        emit([x + 0.022 * Math.cos(a), -1.085, z + 0.022 * Math.sin(a)], palette.copper, [0, 1, 0], 0.75, 1);
      }
    }
    truss(shoulder, elbow, 0.145, 3, 0.30);
    truss(elbow, wrist, 0.132, 3, 0.27);
    joint(shoulder, 0.145, 0.385, -0.15);
    joint(elbow, 0.122, 0.35, -0.68);
    joint(wrist, 0.109, 0.31, 0.62);

    // Compact wrist pitch motor followed by a visible bolted mount.
    const handAxis = [0.62, -0.785, 0], handPerp = [0.785, 0.62, 0];
    const handAngle = Math.atan2(handAxis[1], handAxis[0]);
    const handCenter = [0.635, 0.755, 0];
    box(handCenter, [0.32, 0.18, 0.23], handAngle, palette.dark, 0.037);
    for (const side of [-1, 1]) {
      const motorFace = add(handCenter, [0, 0, side * 0.127]);
      for (const u of [-0.115, 0.115]) for (const v of [-0.057, 0.057]) screw(add(motorFace, add(scale(handAxis, u), scale(handPerp, v))), 0.012, side);
    }
    const mount = add(handCenter, scale(handAxis, 0.21));
    box(mount, [0.062, 0.40, 0.26], handAngle, palette.teal, 0.035);
    // Long jaws taper to inward hooks. Each jaw is itself a triangular
    // open plate, echoing the reference gripper without a detached insert.
    const jawLength = 0.46;
    for (const side of [-1, 1]) {
      const jawOrigin = add(mount, scale(handPerp, side * 0.145));
      const outer = [[0, -0.047], [0.11, -0.055], [jawLength, side > 0 ? -0.155 : -0.037], [jawLength + 0.025, side > 0 ? -0.09 : 0.09], [0.12, 0.064], [0, 0.05]];
      const hole = side > 0 ? [[0.12, -0.018], [0.33, -0.07], [0.16, 0.02]] : [[0.12, -0.015], [0.33, 0.034], [0.15, 0.032]];
      for (const z of [-0.095, 0.095]) planarPlate(jawOrigin, handAxis, outer, [hole], z, 0.019, palette.green, 0.026);
      // A small transverse tip bridges the paired front/back jaw sheets.
      const tip = add(jawOrigin, add(scale(handAxis, jawLength), scale(handPerp, side > 0 ? -0.12 : 0.048)));
      box(tip, [0.045, 0.063, 0.21], handAngle, palette.copper, 0.033);
      for (const z of [-0.116, 0.116]) screw(add(jawOrigin, add(scale(handAxis, 0.045), [0, 0, z])), 0.017, z > 0 ? 1 : -1);
    }

    const route = [[-0.30, -1.09, 0.23], [-0.44, -1.00, 0.25], [-0.38, -0.91, 0.25], [0.34, -1.06, 0.25], [0.42, -0.90, 0.26], [0.29, -0.62, 0.235], [-0.36, 0.05, 0.218], [-0.67, 0.24, 0.216], [-0.59, 0.39, 0.211], [0.28, 1.08, 0.19], [0.48, 1.135, 0.19], [0.65, 0.95, 0.19], [0.71, 0.76, 0.15]];
    cable(route, palette.copper, 0, 0.77);
    cable(route.map(p => [p[0] + 0.016, p[1] - 0.018, p[2]]), palette.cream, 0.012, 0.53);
    // Small cable clips at intermediate points on the outside rail.
    for (const p of [[0.06, -0.39, 0.24], [-0.29, -0.035, 0.235], [-0.19, 0.70, 0.21], [0.19, 1.01, 0.20]]) dottedLine(add(p, [-0.023, -0.025, 0.006]), add(p, [0.023, 0.025, 0.006]), palette.dark, 0.013, 0.91);

    // Stretch only the vertical layout to fill the project-card camera.
    // Transform normals by the inverse transpose to preserve lighting.
    for (const p of points) {
      p.y *= 1.10;
      if (p.nx !== undefined) [p.nx, p.ny, p.nz] = normalize([p.nx, p.ny / 1.10, p.nz]);
    }
    return points;
  }

  root.ProjectModels = { resistor, voxel, boat, arm };
})(typeof window !== 'undefined' ? window : globalThis);
