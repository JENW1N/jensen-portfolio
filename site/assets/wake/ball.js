// The ball of Rocket Wake, painted by the game's own code (client/src/rendering/ball.js).
export function ball() {
  const canvas = document.createElement('canvas');
  canvas.width = 1024;
  canvas.height = 512;
  const ctx = canvas.getContext('2d');
  const W = canvas.width;
  const H = canvas.height;

  const RED = '#e23a2e';
  const GREEN = '#00a05a';
  const BLUE = '#2456d6';
  const GOLD = '#c9a13b';
  const WHITE = '#fbfaf6';
  const SEAM = 'rgba(0,0,0,0.16)'; // slightly darker bonded-seam curves

  ctx.fillStyle = WHITE;
  ctx.fillRect(0, 0, W, H);

  const waveY = (x, y0, amp, cycles, phase) =>
    y0 + amp * Math.sin((x / W) * Math.PI * 2 * cycles + phase);

  const strokeWave = (y0, amp, cycles, phase, style, width) => {
    ctx.beginPath();
    ctx.moveTo(0, waveY(0, y0, amp, cycles, phase));
    for (let x = 8; x <= W; x += 8) ctx.lineTo(x, waveY(x, y0, amp, cycles, phase));
    ctx.strokeStyle = style;
    ctx.lineWidth = width;
    ctx.stroke();
  };
  strokeWave(96, 22, 3, 1.4, 'rgba(0,0,0,0.10)', 2.5);
  strokeWave(416, 22, 3, 4.6, 'rgba(0,0,0,0.10)', 2.5);
  const ribbons = [
    { y0: 256, amp: 50, cycles: 2, phase: 2.4, hw: 44, hwVar: 14, hwCycles: 3, hwPhase: 0.8, color: GREEN },
    { y0: 158, amp: 40, cycles: 2, phase: 0.3, hw: 38, hwVar: 12, hwCycles: 3, hwPhase: 2.0, color: RED },
    { y0: 354, amp: 40, cycles: 2, phase: 4.5, hw: 38, hwVar: 12, hwCycles: 3, hwPhase: 4.1, color: BLUE }
  ];
  const edgeY = (r, x, side) =>
    waveY(x, r.y0, r.amp, r.cycles, r.phase) +
    side * (r.hw + r.hwVar * Math.sin((x / W) * Math.PI * 2 * r.hwCycles + r.hwPhase));
  const strokeEdge = (r, side, off, style, width) => {
    ctx.beginPath();
    ctx.moveTo(0, edgeY(r, 0, side) + off);
    for (let x = 8; x <= W; x += 8) ctx.lineTo(x, edgeY(r, x, side) + off);
    ctx.strokeStyle = style;
    ctx.lineWidth = width;
    ctx.stroke();
  };
  for (const r of ribbons) {
    ctx.beginPath();
    ctx.moveTo(0, edgeY(r, 0, -1));
    for (let x = 8; x <= W; x += 8) ctx.lineTo(x, edgeY(r, x, -1));
    for (let x = W; x >= 0; x -= 8) ctx.lineTo(x, edgeY(r, x, 1));
    ctx.closePath();
    ctx.fillStyle = r.color;
    ctx.fill();
    strokeEdge(r, -1, 0, SEAM, 3);
    strokeEdge(r, 1, 0, SEAM, 3);
    strokeEdge(r, 1, 7, GOLD, 3);
  }
  const motifY = [200, 322, 196, 322];
  const motifCols = [RED, GREEN, BLUE];
  for (let i = 0; i < 4; i++) {
    const cx = W * (0.125 + 0.25 * i);
    const cy = motifY[i];
    const rot = i * 0.7; // varied spin per motif — reinforces rotation readability
    const R = 22;
    ctx.beginPath();
    ctx.arc(cx, cy, R + 5, 0, Math.PI * 2);
    ctx.fillStyle = WHITE;
    ctx.fill();
    const px = [];
    const py = [];
    for (let k = 0; k < 3; k++) {
      const a = rot + (k * 2 * Math.PI) / 3;
      px.push(cx + R * Math.sin(a));
      py.push(cy - R * Math.cos(a));
    }
    for (let k = 0; k < 3; k++) {
      ctx.beginPath();
      ctx.moveTo(cx, cy);
      ctx.lineTo(px[k], py[k]);
      ctx.lineTo(px[(k + 1) % 3], py[(k + 1) % 3]);
      ctx.closePath();
      ctx.fillStyle = motifCols[k];
      ctx.fill();
    }
    ctx.beginPath();
    ctx.moveTo(px[0], py[0]);
    ctx.lineTo(px[1], py[1]);
    ctx.lineTo(px[2], py[2]);
    ctx.closePath();
    ctx.strokeStyle = GOLD;
    ctx.lineWidth = 2.5;
    ctx.stroke();
  }
  let seed = 0x51ab;
  const rand = () => {
    seed = (seed * 1103515245 + 12345) & 0x7fffffff;
    return seed / 0x7fffffff;
  };
  for (let i = 0; i < 2600; i++) {
    const x = rand() * W;
    const y = 56 + rand() * (H - 112);
    const s = rand() < 0.5 ? 1 : 2;
    ctx.fillStyle = i % 2 ? 'rgba(0,0,0,0.045)' : 'rgba(255,255,255,0.06)';
    ctx.fillRect(x | 0, y | 0, s, s);
  }

  return canvas;
}
