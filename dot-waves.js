/* One model-space wave field for visible dots, occluding surfaces, and Canvas. */
(() => {
  'use strict';
  const duration = 2.8;
  // Slots are local to a scene; zero is the whole single-object sculpture.
  const partSlots = { jetski: 1, ball: 2, wake: 3, arm: 1, claw: 2, paddle: 3 };
  const partIndex = part => partSlots[part] ?? 0;
  function displace(p, wave, age) {
    if (!wave?.origin || age <= 0 || age >= duration) return p;
    const q = p.map((v, i) => v - wave.origin[i]);
    const distance = Math.hypot(...q), phase = distance - age * 2.2;
    const end = Math.max(0, Math.min(1, (age - 2) / .8));
    const spread = phase / .65;
    const envelope = Math.exp(-spread * spread - age * .7)
      * Math.min(1, age / .08) * (1 - end * end * (3 - 2 * end));
    const amplitude = -.14 * Math.sin(phase * 7.2) * envelope;
    return p.map((v, i) => v + amplitude * (.55 * q[i] / Math.max(distance, .12) + .85 * wave.direction[i]));
  }
  // Same constants and operation order as displace(); no screen coordinates.
  const glsl = `
  uniform vec3 waveOrigins[4];
  uniform vec3 waveDirections[4];
  uniform float waveAges[4];
  vec3 displace(vec3 p) {
    int slot=int(wavePart+.5);
    float waveAge=waveAges[slot];
    vec3 waveOrigin=waveOrigins[slot],waveDirection=waveDirections[slot];
    if(waveAge<=0. || waveAge>=2.8) return p;
    vec3 q=p-waveOrigin;
    float distance=length(q), phase=distance-waveAge*2.2;
    float end=clamp((waveAge-2.)/.8,0.,1.);
    float spread=phase/.65;
    float envelope=exp(-spread*spread-waveAge*.7)
      *min(1.,waveAge/.08)*(1.-end*end*(3.-2.*end));
    float amplitude=-.14*sin(phase*7.2)*envelope;
    return p+amplitude*(.55*q/max(distance,.12)+.85*waveDirection);
  }`;
  window.DotWaves = { duration, partIndex, displace, glsl };
})();
