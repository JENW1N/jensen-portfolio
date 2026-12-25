// Four circuits as Ohmlet layout files, each checked in Ohmlet's own solver. `say` sorts the parts by the word that asks for them.
const R = (id, resistance, a, b) => ({ id, type: 'resistor', params: { resistance }, holes: [a, b] });
const PS = { id: 'PS1', type: 'power_supply', params: { voltage: 5 } };
const W = (id, from, to, color) => ({ id, from, to, color });
export const YEL = '#f2b50f', RED = '#d5231c', BLK = '#1b1b1e', BLU = '#1f55d8', ORG = '#ee7a1a', GRN = '#1d9a52';
export const BLINK = (color = 'red', rb = 43000) => ({ version: 1, board: 'standard', components: [PS,
  { id: 'U1', type: 'ne555', at: 'f24' }, R('R1', 10000, 'c24', 'c25'), R('R2', rb, 'b25', 'b26'),
  { id: 'C1', type: 'capacitor', params: { capacitance: 1e-5, polarized: true }, holes: ['a26', 'top-19'] },
  R('R3', 220, 'h26', 'h30'), { id: 'D1', type: 'led', params: { color }, holes: ['i30', 'i31'] }],
wires: [W('w3', 'a24', 'top+17', RED), W('w4', 'j24', 'bot-17', BLK), W('w5', 'j27', 'bot+21', RED), W('w6', 'g25', 'd26', YEL), W('w7', 'j31', 'bot-24', BLK), W('w8', 'top+28', 'bot+28', RED), W('w9', 'top-29', 'bot-29', BLK), W('P1', 'top+34', 'PS1:+', RED), W('P2', 'top-36', 'PS1:-', BLK)] });
export const SYNTH = () => ({ version: 1, board: 'standard', components: [PS, { id: 'U1', type: 'ne555', at: 'f32' }, R('R1', 1000, 'c32', 'c33'), R('R2', 7500, 'b27', 'b34'),
  R('R3', 1000, 'c23', 'c27'), R('R4', 1800, 'd19', 'd23'), R('R5', 1300, 'c15', 'c19'), R('R6', 1500, 'd11', 'd15'),
  ...[11, 15, 19, 23, 27].map((c, i) => ({ id: 'S' + (i + 1), type: 'pushbutton', at: 'f' + c })),
  { id: 'C1', type: 'capacitor', params: { capacitance: 1e-7, polarized: false }, holes: ['a34', 'top-26'] }, { id: 'BZ1', type: 'buzzer', holes: ['i34', 'i38'] }],
wires: [W('w1', 'a32', 'top+23', RED), W('w2', 'j32', 'bot-24', BLK), W('w3', 'j35', 'bot+27', RED), W('w4', 'd34', 'g33', YEL), W('w5', 'i13', 'j17', ORG), W('w6', 'i17', 'j21', ORG), W('w7', 'i21', 'j25', ORG), W('w8', 'i25', 'j29', ORG), W('w9', 'i29', 'b33', ORG),
  W('w10', 'j38', 'bot-29', BLK), W('w11', 'top+32', 'bot+32', RED), W('w12', 'top-33', 'bot-33', BLK), W('P1', 'top+36', 'PS1:+', RED), W('P2', 'top-38', 'PS1:-', BLK)] });
// Ohmlet's own "Automatic night light" and "0-9 counter with 7-segment display" examples, with the supply moved along the rails.
export const NIGHT = (color = 'yellow') => ({ version: 1, board: 'standard', components: [PS, { id: 'U1', type: 'lm358', at: 'f15' }, R('R1', 10000, 'top+2', 'a3'), { id: 'LDR1', type: 'photoresistor', params: { light: .9 }, holes: ['b3', 'top-2'] },
  { id: 'RV1', type: 'potentiometer', params: { resistance: 10000, position: .5 }, holes: ['a8', 'a9', 'a10'] }, R('R2', 330, 'g15', 'g22'), { id: 'D1', type: 'led', params: { color }, holes: ['h22', 'h23'] }],
wires: [W('w3', 'a15', 'top+10', RED), W('w4', 'g18', 'bot-13', BLK), W('w5', 'c3', 'g17', YEL), W('w6', 'c9', 'g16', GRN), W('w7', 'c8', 'top-3', BLK), W('w8', 'c10', 'top+6', RED), W('w9', 'j23', 'bot-17', BLK), W('w10', 'top-22', 'bot-22', BLK), W('P1', 'top+34', 'PS1:+', RED), W('P2', 'top-36', 'PS1:-', BLK)] });
export const COUNT = () => ({ version: 1, board: 'standard', components: [PS, { id: 'U1', type: 'ne555', at: 'f5' }, R('R1', 10000, 'b5', 'a6'), R('R2', 31000, 'b6', 'a7'), { id: 'C1', type: 'capacitor', params: { capacitance: 1e-5, polarized: true }, holes: ['b7', 'top-2'] },
  { id: 'U2', type: 'cd4026', at: 'f12' }, { id: 'DS1', type: 'seven_segment', at: 'f24' }, R('RA', 330, 'a18', 'a27'), R('RB', 330, 'a16', 'a28'), R('RC', 330, 'a15', 'g27'), R('RD', 330, 'a19', 'g25'), R('RE', 330, 'a17', 'g24'), R('RF', 330, 'g17', 'a25'), R('RG', 330, 'g18', 'a24'), R('R3', 10000, 'b13', 'top-5'), { id: 'SW1', type: 'pushbutton', at: 'f33' }],
wires: [W('w3', 'a5', 'top+1', RED), W('w4', 'g5', 'top-1', BLK), W('w5', 'g8', 'top+2', RED), W('w6', 'g6', 'c7', YEL), W('w7', 'g7', 'g12', ORG), W('w8', 'g13', 'top-3', BLK), W('w9', 'g14', 'top+3', RED), W('w10', 'g19', 'top-4', BLK), W('w11', 'a12', 'top+4', RED), W('w12', 'a13', 'g33', GRN), W('w13', 'h35', 'top+5', RED), W('w14', 'g26', 'top-6', BLK), W('P1', 'top+34', 'PS1:+', RED), W('P2', 'top-36', 'PS1:-', BLK)] });
// A light with nothing to do but shine.
export const STEADY = (color = 'red') => ({ version: 1, board: 'standard', components: [PS, R('R3', 220, 'h26', 'h30'), { id: 'D1', type: 'led', params: { color }, holes: ['i30', 'i31'] }],
wires: [W('w1', 'j26', 'bot+20', YEL), W('w7', 'j31', 'bot-24', BLK), W('w8', 'top+28', 'bot+28', RED), W('w9', 'top-29', 'bot-29', BLK), W('P1', 'top+34', 'PS1:+', RED), W('P2', 'top-36', 'PS1:-', BLK)] });

// Reads a request the way the page can answer it: which circuit, which colour, how fast. null means "not here".
const COL = { red: 'red', green: 'green', blue: 'blue', yellow: 'yellow', white: 'white', gold: 'yellow' };
export const WIRE_WORDS = new Set(['a', 'an', 'the', 'to', 'me', 'my', 'and', 'with', 'of', 'at', 'for', 'it', 'up', 'in', 'on', 'please']);
const LIT = new Set([...Object.keys(COL), 'light', 'lights', 'led', 'lamp', 'nine', 'ten', '9', '10', 'number', 'numbers', 'digit', 'digits', 'glow']);
// half a word still lights up, as soon as it can only be one of these
const soon = k => k.length > 1 && !/^(bl|no|nu)$/.test(k) && [...LIT].some(x => x.startsWith(k));
export function read(text) {
  const w = text.toLowerCase().split(/[^a-z0-9]+/).filter(Boolean), has = r => w.some(x => r.test(x)), color = COL[w.find(x => COL[x])] || COL[Object.keys(COL).find(c => w.some(x => x.length > 2 && c.startsWith(x)))];
  const words = text.split(/\s+/).filter(Boolean).map(t => { const k = t.toLowerCase().replace(/[^a-z0-9]/g, ''); return { text: t, kind: LIT.has(k) || soon(k) ? 'led' : WIRE_WORDS.has(k) ? 'wire' : 'chip' }; });
  let layout = null, name = null;
  if (has(/^(count|counter|counts|counting|digit|digits|number|numbers|seconds|timer)$/)) { name = 'count'; layout = COUNT(); }
  else if (has(/^(night|dark|dusk|evening|bedtime|nightlight)$/)) { name = 'night'; layout = NIGHT(color || 'yellow'); }
  else if (has(/^(blink|blinks|blinking|blinky|flash|flashes|flashing|strobe)$/)) { name = 'blink'; layout = BLINK(color || 'red', has(/^(slow|slowly|slower)$/) ? 100000 : has(/^(fast|quick|quickly|faster)$/) ? 22000 : 43000); }
  else if (has(/^(light|lights|led|lamp|glow)$/) || color) { name = 'steady'; layout = STEADY(color || 'red'); }
  return { words, layout, name, color: name === 'count' ? 'red' : color || (name === 'night' ? 'yellow' : 'red') };
}
