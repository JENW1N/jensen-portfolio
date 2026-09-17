(() => {
  const display = document.querySelector('.identity-display');
  if (!display) return;

  const canvas = display.querySelector('.identity-field');
  const context = canvas.getContext('2d');
  if (!context) return;

  const surface = display.querySelector('.identity-surface');
  const replay = document.querySelector('.identity-replay');
  const preference = matchMedia('(prefers-reduced-motion: reduce)');
  const still = new URLSearchParams(location.search).has('still');
  const bleed = 24;
  const tau = Math.PI * 2;
  const pointer = { x: 0, y: 0, active: false };
  const waves = [];
  let points = [];
  let width = 0;
  let height = 0;
  let frame = 0;
  let previous = 0;
  let intro = null;
  let visible = true;
  let initialized = false;

  const reduced = () => still || preference.matches;
  const clamp = value => Math.max(0, Math.min(1, value));
  const smooth = value => { const t = clamp(value); return t * t * (3 - 2 * t); };
  const mix = (a, b, t) => a + (b - a) * t;

  function orbit(point) {
    // A figure-eight orbit connects the mathematical character of the page to its name.
    const angle = point.seed * tau;
    return {
      x: width * .5 + Math.cos(angle) * width * (.32 + point.band * .08),
      y: height * .5 + Math.sin(angle * 2) * height * (.3 + point.band * .12)
    };
  }

  function form(withDeparture = false) {
    if (reduced()) return;
    waves.length = 0;
    pointer.active = false;
    intro = { start: performance.now(), departure: withDeparture ? 520 : 0 };
    points.forEach(point => {
      point.fromX = point.x;
      point.fromY = point.y;
      point.vx = point.vy = 0;
    });
    wake();
  }

  function fit() {
    const box = display.getBoundingClientRect();
    if (!box.width || !box.height) return;
    const changed = Math.abs(width - box.width) > .1 || Math.abs(height - box.height) > .1;
    if (initialized && !changed) return;
    width = box.width;
    height = box.height;
    const ratio = Math.min(devicePixelRatio || 1, 2);
    canvas.width = Math.round((width + bleed * 2) * ratio);
    canvas.height = Math.round((height + bleed * 2) * ratio);
    context.setTransform(ratio, 0, 0, ratio, bleed * ratio, bleed * ratio);
    points = [];

    display.querySelectorAll('[data-identity-word]').forEach((word, line) => {
      const bounds = word.getBoundingClientRect();
      const rows = word.textContent.split('\n');
      const columns = Math.max(...rows.map(row => row.length));
      const cellWidth = bounds.width / columns;
      const cellHeight = bounds.height / rows.length;
      const radius = Math.max(.78, Math.min(1.65, cellHeight * .087));
      rows.forEach((row, y) => [...row].forEach((character, x) => {
        if (character !== ':') return;
        [.39, .78].forEach(offset => {
          const homeX = bounds.left - box.left + (x + .5) * cellWidth;
          const homeY = bounds.top - box.top + (y + offset) * cellHeight;
          const id = points.length;
          const seed = ((id * 137.508) % 360) / 360;
          points.push({
            homeX, homeY, x: homeX, y: homeY, vx: 0, vy: 0, radius, seed,
            band: Math.sin(id * 1.7) * .5 + .5,
            color: line ? '#cedd88' : '#eaf292'
          });
        });
      }));
    });

    if (initialized) {
      intro = null;
      waves.length = 0;
      pointer.active = false;
    } else if (!reduced()) {
      form();
    }
    initialized = true;
    display.dataset.motion = reduced() ? 'still' : 'interactive';
    draw(performance.now(), 1);
    display.classList.add('motion-ready');
    wake();
  }

  function draw(now, step) {
    context.clearRect(-bleed, -bleed, width + bleed * 2, height + bleed * 2);
    const radius = Math.max(65, Math.min(150, width * .2));
    const strength = Math.min(24, height * .09);
    let moving = false;
    const elapsed = intro ? now - intro.start : 0;
    const introDuration = intro ? intro.departure + 1700 : 0;
    if (intro && elapsed >= introDuration) intro = null;
    for (let i = waves.length - 1; i >= 0; i--) {
      if (now - waves[i].start > waves[i].duration) waves.splice(i, 1);
    }

    for (const point of points) {
      let glow = 0;
      let alpha = .96;
      if (intro && !reduced()) {
        const origin = orbit(point);
        if (elapsed < intro.departure) {
          const t = smooth(elapsed / intro.departure);
          point.x = mix(point.fromX, origin.x, t);
          point.y = mix(point.fromY, origin.y, t);
          alpha = mix(.96, .52, t);
        } else {
          const delay = point.seed * 170 + point.homeX / width * 120;
          const progress = clamp((elapsed - intro.departure - delay) / 1380);
          const t = 1 - Math.pow(1 - progress, 3);
          const bow = Math.sin(progress * Math.PI) * (1 - progress);
          point.x = mix(origin.x, point.homeX, t);
          point.y = mix(origin.y, point.homeY, t) + Math.sin(point.seed * tau + progress * 4) * bow * height * .15;
          alpha = mix(.45, .96, t);
          glow = Math.sin(progress * Math.PI) * .55;
        }
        moving = true;
      } else {
        let targetX = point.homeX;
        let targetY = point.homeY;
        if (pointer.active && !reduced()) {
          const dx = point.homeX - pointer.x;
          const dy = point.homeY - pointer.y;
          const distance = Math.hypot(dx, dy);
          const force = Math.pow(Math.max(0, 1 - distance / radius), 2);
          if (distance > .01) {
            targetX += (dx / distance * strength - dy / distance * strength * .2) * force;
            targetY += (dy / distance * strength + dx / distance * strength * .2) * force;
          }
          glow = force;
        }
        for (const wave of waves) {
          const dx = point.homeX - wave.x;
          const dy = point.homeY - wave.y;
          const distance = Math.max(.01, Math.hypot(dx, dy));
          const age = now - wave.start;
          const front = age * wave.speed;
          const gap = distance - front;
          const envelope = Math.exp(-Math.pow(gap / wave.spread, 2));
          const fade = 1 - age / wave.duration;
          const push = Math.sin(gap / wave.spread * 2) * envelope * fade * strength * 1.7;
          targetX += dx / distance * push;
          targetY += dy / distance * push;
          glow = Math.max(glow, envelope * fade);
        }
        if (reduced()) {
          point.x = point.homeX;
          point.y = point.homeY;
          point.vx = point.vy = 0;
        } else {
          const friction = Math.pow(.74, step);
          point.vx = (point.vx + (targetX - point.x) * .13 * step) * friction;
          point.vy = (point.vy + (targetY - point.y) * .13 * step) * friction;
          point.x += point.vx * step;
          point.y += point.vy * step;
          if (Math.abs(point.vx) + Math.abs(point.vy) + Math.abs(targetX - point.x) + Math.abs(targetY - point.y) > .025) moving = true;
        }
      }

      context.fillStyle = point.color;
      if (glow > .025) {
        context.globalAlpha = glow * .12;
        context.beginPath();
        context.arc(point.x, point.y, point.radius * 3.2, 0, tau);
        context.fill();
      }
      context.globalAlpha = alpha;
      context.beginPath();
      context.arc(point.x, point.y, point.radius * (1 + glow * .27), 0, tau);
      context.fill();
    }
    context.globalAlpha = 1;
    return moving || waves.length > 0 || !!intro;
  }

  function tick(now) {
    frame = 0;
    if (document.hidden || !visible) return;
    const step = Math.min(2, Math.max(.25, (now - previous) / (1000 / 60)));
    previous = now;
    if (draw(now, step) && !reduced()) frame = requestAnimationFrame(tick);
  }

  function wake() {
    if (!frame && initialized && !document.hidden && visible) {
      previous = performance.now();
      frame = requestAnimationFrame(tick);
    }
  }

  function pointerPosition(event) {
    const box = display.getBoundingClientRect();
    return { x: event.clientX - box.left, y: event.clientY - box.top };
  }

  surface.addEventListener('pointermove', event => {
    if (reduced() || intro || event.pointerType === 'touch') return;
    Object.assign(pointer, pointerPosition(event), { active: true });
    wake();
  }, { passive: true });
  surface.addEventListener('pointerleave', () => { pointer.active = false; wake(); });
  surface.addEventListener('pointercancel', () => { pointer.active = false; wake(); });
  surface.addEventListener('click', event => {
    if (reduced() || intro) return;
    const location = event.detail ? pointerPosition(event) : { x: width * .5, y: height * .5 };
    const speed = Math.max(.32, width / 1200);
    const farthest = Math.hypot(Math.max(location.x, width - location.x), Math.max(location.y, height - location.y));
    waves.push({ ...location, start: performance.now(), speed, spread: Math.max(25, width * .05), duration: farthest / speed + 450 });
    if (waves.length > 3) waves.shift();
    wake();
  });
  replay.addEventListener('click', () => form(true));

  preference.addEventListener('change', () => {
    intro = null;
    pointer.active = false;
    waves.length = 0;
    display.dataset.motion = reduced() ? 'still' : 'interactive';
    wake();
  });
  document.addEventListener('visibilitychange', () => {
    if (document.hidden) {
      cancelAnimationFrame(frame);
      frame = 0;
      pointer.active = false;
    } else wake();
  });
  new IntersectionObserver(entries => {
    visible = entries[0].isIntersecting;
    if (!visible) {
      cancelAnimationFrame(frame);
      frame = 0;
      pointer.active = false;
    } else wake();
  }).observe(display);
  document.fonts.ready.then(() => {
    fit();
    new ResizeObserver(fit).observe(display);
  });
})();
