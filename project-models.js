/* Deterministic, renderer-independent point clouds. Coordinates are Y-up.
 * Each call returns fresh {x, y, z, color, size} points; size is a multiplier.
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
    for (const { poly, pentagon } of faces) {
      const mid = unit(poly.reduce((s, p) => add(s, p), [0, 0, 0]));
      const fill = pentagon ? C.teal : C.light;
      point(out, add(center, mul(mid, radius)), fill, pentagon ? 1.2 : 1);
      for (let k = 0; k < poly.length; k++) {
        const a = poly[k], b = poly[(k + 1) % poly.length];
        for (const t of [0, 0.5]) {
          const rim = unit(lerp(a, b, t));
          point(out, add(center, mul(rim, radius)), C.dark, 0.85);
          point(out, add(center, mul(unit(lerp(mid, rim, 0.55)), radius)), fill, pentagon ? 1.15 : 1);
        }
      }
    }
  }

  function boat() {
    const out = [];
    // Longitudinal x axis: pointed bow at +x, broad stern at -x.
    // An asymmetric cross-section puts a clean flat deck above a deep keel.
    for (let i = 0; i < 33; i++) {
      const t = i / 32, x = -1.16 + 2.35 * t;
      const width = (0.28 + 0.16 * Math.sin(Math.PI * t)) * Math.pow(1 - t, 0.35) + 0.012;
      const rise = 0.13 * Math.pow(t, 3);
      for (let j = 0; j < 25; j++) {
        const a = Math.PI * j / 24;
        point(out, [x, -0.26 + rise - 0.27 * Math.sin(a) * (0.55 + 0.45 * Math.sin(Math.PI * t)), width * Math.cos(a)], j < 4 || j > 20 ? C.light : C.teal);
      }
      for (let j = 0; j < 11; j++) {
        const s = j / 10 * 2 - 1;
        const color = Math.abs(s) > 0.7 ? C.light : C.green;
        point(out, [x, -0.25 + rise + 0.035 * (1 - s * s), width * s], color);
      }
    }
    // Saddle, raised front console, handlebars, stern platform.
    ellipsoid(out, [-0.28, -0.115, 0], [0.49, 0.14, 0.145], 9, 20, C.dark);
    ellipsoid(out, [0.38, -0.045, 0], [0.28, 0.23, 0.23], 8, 20, C.teal);
    tube(out, [0.18, 0.06, 0], [0.05, 0.28, 0], 0.035, 8, 6, C.copper);
    tube(out, [0.05, 0.28, -0.30], [0.05, 0.28, 0.30], 0.025, 18, 5, C.light);
    for (const z of [-0.30, 0.30]) line(out, [0.05, 0.28, z], [-0.08, 0.26, z], 7, C.copper, 1.15);
    for (let i = 0; i < 10; i++) line(out, [-1.18 + i * 0.022, -0.245, -0.23], [-1.18 + i * 0.022, -0.245, 0.23], 12, C.copper, 0.9);
    // Thin spreading wakes in the water plane, clear of the silhouette.
    for (const sign of [-1, 1]) for (let lane = 0; lane < 3; lane++) for (let i = 0; i < 32; i++) {
      const t = i / 31;
      point(out, [0.83 - t * 2.24, -0.57 + 0.012 * Math.sin(t * TAU * 2), sign * (0.12 + t * (0.44 + lane * 0.13))], lane === 0 ? C.green : C.dark, 0.75);
    }
    soccerBall(out, [0.62, 0.79, -0.025], 0.39);
    return out;
  }

  function arm() {
    const out = [];
    // Stationary pedestal and rotary plinth.
    tube(out, [-0.43, -1.09, 0], [-0.43, -0.93, 0], 0.47, 5, 30, C.teal, true);
    tube(out, [-0.43, -0.93, 0], [-0.43, -0.59, 0], 0.23, 9, 22, C.green, true);
    const shoulder = [-0.43, -0.57, 0], elbow = [-0.78, 0.36, 0], wrist = [0.30, 0.80, 0];
    // Box-section links and three visibly round joints.
    beam(out, shoulder, elbow, 0.26, 0.24, 16, 5, C.green);
    beam(out, elbow, wrist, 0.22, 0.22, 20, 5, C.green);
    for (const [p, r] of [[shoulder, 0.25], [elbow, 0.22], [wrist, 0.17]]) {
      tube(out, add(p, [0, 0, -0.19]), add(p, [0, 0, 0.19]), r, 5, 20, C.teal, true);
      for (const z of [-0.205, 0.205]) {
        for (let j = 0; j < 20; j++) {
          const a = TAU * j / 20;
          point(out, add(p, [Math.cos(a) * r * 0.43, Math.sin(a) * r * 0.43, z]), C.copper, 1.05);
        }
      }
    }
    // Exposed slim actuator running beside the upper link.
    tube(out, [-0.28, -0.45, 0.20], [-0.46, 0.20, 0.20], 0.04, 15, 6, C.copper);
    const hand = [0.63, 0.51, 0];
    beam(out, wrist, hand, 0.17, 0.19, 9, 4, C.copper);
    tube(out, [0.60, 0.52, 0], [0.78, 0.38, 0], 0.14, 5, 16, C.teal, true);
    // Open two-finger gripper, with hooked inward tips and a visible gap.
    for (const s of [-1, 1]) {
      const a = [0.72 + s * 0.09, 0.38 + s * 0.10, 0];
      const b = [0.95 + s * 0.15, 0.08 + s * 0.15, 0];
      const c = [0.99 + s * 0.05, -0.005 + s * 0.05, 0];
      beam(out, a, b, 0.055, 0.10, 9, 3, C.light);
      beam(out, b, c, 0.055, 0.10, 5, 3, C.copper);
    }
    return out;
  }

  root.ProjectModels = { resistor, voxel, boat, arm };
})(typeof window !== 'undefined' ? window : globalThis);
