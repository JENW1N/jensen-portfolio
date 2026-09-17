/* One model-space wave field for visible dots, occluding surfaces, and Canvas. */
(() => {
  'use strict';
  const duration = 2.8;
  function displace(p, wave, age) {
    if (!wave?.origin || age <= 0 || age >= duration) return p;
    const q = p.map((v, i) => v - wave.origin[i]);
    const distance = Math.hypot(...q), phase = distance - age * 2.2;
    const end = Math.max(0, Math.min(1, (age - 2) / .8));
    const spread = phase / .65;
    const envelope = Math.exp(-spread * spread - age * .7)
      * Math.min(1, age / .08) * (1 - end * end * (3 - 2 * end));
    const amplitude = -.22 * Math.sin(phase * 7.2) * envelope;
    return p.map((v, i) => v + amplitude * (.55 * q[i] / Math.max(distance, .12) + .85 * wave.direction[i]));
  }
  // Same constants and operation order as displace(); no screen coordinates.
  const glsl = `
  uniform vec3 waveOrigin;
  uniform vec3 waveDirection;
  uniform float waveAge;
  vec3 displace(vec3 p) {
    if(waveAge<=0. || waveAge>=2.8) return p;
    vec3 q=p-waveOrigin;
    float distance=length(q), phase=distance-waveAge*2.2;
    float end=clamp((waveAge-2.)/.8,0.,1.);
    float spread=phase/.65;
    float envelope=exp(-spread*spread-waveAge*.7)
      *min(1.,waveAge/.08)*(1.-end*end*(3.-2.*end));
    float amplitude=-.22*sin(phase*7.2)*envelope;
    return p+amplitude*(.55*q/max(distance,.12)+.85*waveDirection);
  }`;
  window.DotWaves = { duration, displace, glsl };
})();
