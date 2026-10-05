(() => {
  'use strict';
  const data = window.OtherMathData;
  const gold = '#e5edab', teal = '#70a8a8', copper = '#cba976', dim = '#42665a';
  const dot = (x, y, color = gold, size = 3) => ({x, y, z: 0, color, size, node: true});
  const label = (text, x, y, dy = 0) => ({text, x, y, dy});
  const select = (key, text, options) => `<label>${text}<select data-control="${key}">${options.map(([value, name]) => `<option value="${value}">${name}</option>`).join('')}</select></label>`;
  const find = (rows, key, value, fallback) => rows.find(row => row[key] === Number(value)) || rows.find(row => row[key] === fallback);
  const factorText = factors => factors.map(([p, e]) => e === 1 ? String(p) : `${p}^${e}`).join(' × ') || '1';

  function residuePlot(state, shortened) {
    const row = find(data.bala, 'p', state.prime, 5);
    const end = row.p ** 2 - (shortened ? 1 : 0);
    const X = k => -1.3 + 2.6 * k / end;
    const Y = residue => -.8 + 1.65 * residue / row.modulus;
    const target = shortened ? row.p ** 2 : 8 + row.p ** 2;
    const points = [];
    for (let i = 0; i <= 72; i++) {
      points.push(dot(-1.3 + 2.6 * i / 72, -.8, dim, .7));
      points.push(dot(-1.3 + 2.6 * i / 72, Y(target), dim, .7));
    }
    for (let i = 0; i <= 40; i++) points.push(dot(-1.3, -.8 + 1.65 * i / 40, dim, .7));
    for (let k = 0; k <= end; k++) {
      const highlight = shortened ? k >= row.tail : k === end;
      const before = !shortened && k === end - 1;
      points.push(dot(X(k), Y(row.partial[k]), highlight ? copper : before ? teal : gold,
                      highlight ? (k === row.tail || k === end ? 6 : 3.8) : before ? 5 : 2));
    }
    const labels = [
      label('A(k) mod ' + row.modulus, 0, 1.14),
      label('k = 0', -1.08, -1.12),
      label(String(end), 1.22, -1.12),
      label('0', -1.5, -.8), label(String(row.modulus), -1.45, .95)
    ];
    if (shortened) {
      return {points, labels, flat: true,
        note: `p = ${row.p}, p³ = ${row.modulus}. A(${row.tail}) ≡ A(${end}) ≡ ${row.p ** 2} (mod ${row.modulus}). All ${row.p} terms with ${row.tail} ≤ k < ${row.p ** 2} are 0 modulo p³. Copper marks the unchanged final partial sums; their actual vertical coordinate is ${row.p ** 2}/${row.modulus}. Exact residues, linear axes; a finite illustration.`};
    }
    return {points, labels, flat: true,
      note: `p = ${row.p}, p³ = ${row.modulus}. A(${end - 1}) ≡ ${row.p ** 2}; binom(${2 * end}, ${end})³ ≡ 8; A(${end}) ≡ ${target} (mod ${row.modulus}). Teal marks the preceding sum, copper the endpoint. Exact residues, linear axes; the selected example does not replace the general proof.`};
  }

  function connect(points, a, b) {
    const steps = Math.ceil(Math.hypot(a[0] - b[0], a[1] - b[1]) * 28);
    for (let i = 1; i < steps; i++) {
      const t = i / steps;
      points.push({...dot(a[0] * (1 - t) + b[0] * t, a[1] * (1 - t) + b[1] * t, dim, .8), edge: true});
    }
  }

  Object.assign(window.MathModels, {
    ordowski2(state = {}) {
      const row = find(data.ordowski, 'n', state.candidate, 75), points = [];
      for (let i = 0; i < row.e; i++) points.push(dot(-1.43 + (i % 7) * .17, .72 - Math.floor(i / 7) * .2, gold, 4));
      for (let i = 0; i < row.obstruction; i++) points.push(dot(.32 + (i % 7) * .17, .72 - Math.floor(i / 7) * .2, i < row.e ? gold : teal, 4));
      return {points, flat: true, labels: [
        label('e = ' + row.e, -.95, 1.12),
        label(`p^(e−1) = ${row.obstruction}`, .72, 1.12),
        label('one dot = one unit', 0, -1.14)
      ], note: `n = ${row.n} = ${factorText(row.factors)}; E(n) = ${row.e}, p = ${row.p}, λ(n) = ${row.carmichael}. The forced divisor ${row.p}^${row.e - 1} = ${row.obstruction} exceeds ${row.e}. For b = ${row.base}, bⁿ ≡ ${row.left} and bᴱ⁽ⁿ⁾ ≡ ${row.right} modulo pᵉ = ${row.modulus}; these unequal residues also exclude congruence modulo n.`};
    },
    bala1: (state = {}) => residuePlot(state, false),
    bala2: (state = {}) => residuePlot(state, true),
    triangularMatchstick(state = {}) {
      const row = find(data.matchstick, 'n', state.index, 111008771), points = [];
      for (let i = 0; i < 14; i++) {
        points.push(dot(-1.28 + i * .085, .83, teal, 2.5));
        points.push(dot(.18 + i * .085, .83, gold, 2.5));
      }
      connect(points, [.73, .76], [0, .05]);
      for (let i = 0; i <= 14; i++) {
        const t = i / 14;
        points.push(dot(-.38 + .76 * t, .01, copper, 2),
                    dot(-.38 + .76 * t, -.75, copper, 2));
        if (i > 0 && i < 14) points.push(dot(-.38, .01 - .76 * t, copper, 2),
                                       dot(.38, .01 - .76 * t, copper, 2));
      }
      return {points, flat: true, labels: [
        label('prime-prefix subtraction', 0, 1.14),
        label('remove 1…n−1', -.72, .49), label('keep n…2n', .74, .49),
        label('r²', 0, -.37), label('r = ' + row.root, 0, -1.02)
      ], note: `n = ${row.n}. pₙ = ${row.first}; p₂ₙ = ${row.last}; both endpoints are prime. π(pₙ − 1) = ${row.countBefore}, π(p₂ₙ) = ${row.countEnd}, so the block contains ${row.termCount} primes. P(p₂ₙ) − P(pₙ − 1) = ${row.sumEnd} − ${row.sumBefore} = ${row.total} = ${row.root}². ${row.counterexample ? 'This index is outside {3, 6, 4072}, so it disproves the proposed square classification.' : 'This is one of the three square terms in the proposed list.'} Every displayed integer comes from the exact prefix-sieve check; dot counts and square geometry are schematic.`};
    },
    eulerRabinowitsch(state = {}) {
      const row = find(data.eulerRows.rows, 'n', state.row, 14), points = [];
      const Y = n => .96 - 1.85 * (n - 1) / (data.eulerRows.maxN - 1);
      const witness = row.form || row.firstComposite;
      for (const r of data.eulerRows.rows) {
        for (const entry of r.entries) {
          const selected = r.n === row.n, highlight = selected && entry.k === witness?.k;
          points.push(dot((entry.k - (r.n + 1) / 2) * 2.55 / data.eulerRows.maxN, Y(r.n),
                          highlight ? copper : entry.prime ? gold : teal,
                          highlight ? 5 : selected ? 3.1 : 1.8));
        }
      }
      let note = `n = ${row.n}, pₙ = ${row.p}: a(${row.n}) = ${row.primeCount} of ${row.n} entries are prime. `;
      if (row.form) {
        const {A, B, C, k, value} = row.form;
        note += `Copper marks k = ${k}: ${k}² − ${k} + ${row.p} = ${value} = ${A} × ${C}. The reduced-form certificate (A, b, C) = (${A}, ${B}, ${C}) has discriminant ${row.discriminant}; k = (b + 1)/2 lies in this row. ${row.squarefree ? 'This squarefree example’s certificate was found by finite search.' : 'This nonsquarefree example uses the paper’s elementary certificate construction.'} `;
      } else if (witness) {
        note += `Copper marks k = ${witness.k}: ${witness.value} = ${witness.divisor} × ${witness.cofactor}, a composite in this small row. `;
      } else {
        note += `Every entry is prime. This is one of the six complete rows {1, 2, 3, 5, 7, 13}; row 13 begins with p₁₃ = 41. `;
      }
      return {points, flat: true, labels: [
        label(`row ${row.n}: pₙ = ${row.p}`, 0, 1.14),
        label(`n = ${row.n}`, 1.45, Y(row.n)),
        label('rows 1–24 · one dot per entry', 0, -1.12)
      ], note: note + 'All 300 displayed entries are checked by a sieve and independent trial factorization. These finite rows illustrate the paper; the general squarefree Lean input remains an explicit hypothesis.'};
    },
    saurasAltuzarra1(state = {}) {
      const row = find(data.sauras, 'p', state.prime, 7), points = [];
      connect(points, [-1.05, .62], [-.72, -.5]);
      connect(points, [1.05, .62], [.72, -.5]);
      points.push(dot(-1.05, .62, gold, 6), dot(0, .62, gold, 6),
                  dot(1.05, .62, gold, 6), dot(-.72, -.5, teal, 7),
                  dot(.72, -.5, copper, 7));
      return {points, flat: true, labels: [
        label(`12 × ${row.p} × ${row.q}`, 0, 1.14),
        label('12', -1.05, .35), label(`p = ${row.p}`, 0, .35),
        label(`q = ${row.q}`, 1.05, .35), label('cancel p', 0, -.12),
        label('12', -.72, -.78), label(String(row.q), .72, -.78),
        label(`a(${row.p}) = 12 × ${row.q} = ${row.denominator}`, 0, -1.12)
      ], note: `p = ${row.p}; q = ${row.q} is prime. B${2 * row.p} has reduced denominator 6 and numerator divisible by ${row.p}. Dividing by 2pq gives denominator ${row.rawDenominator} before reduction; canceling p leaves a(${row.p}) = ${row.denominator}. With B${2 * row.p} = pM/6, M ≡ ${row.mModQ} (mod ${row.q}) and gcd(M, 12) = 1, so neither 12 nor q cancels. The quotient a(${row.p})/12 = ${row.q} is prime. Exact rational calculation; a schematic of the denominator factors.`};
    },
    wilsonIntegrality(state = {}) {
      const n = Math.max(1, Math.min(data.wilson.maxN, Number(state.size) || 38));
      const row = data.wilson.rows[n - 1], points = [], rows = data.wilson.rows;
      const low = Math.min(...rows.map(r => r.valuation)) - 3;
      const high = Math.max(...rows.map(r => r.valuation)) + 3;
      const X = k => -1.3 + 2.6 * (k - 1) / (data.wilson.maxN - 1);
      const Y = e => -.82 + 1.7 * (e - low) / (high - low);
      for (let i = 0; i <= 80; i++) points.push(dot(-1.3 + 2.6 * i / 80, Y(0), dim, .8));
      for (let k = 120; k <= data.wilson.maxN; k += .5) points.push(dot(X(k), Y(20 - k / 6), '#91bfa0', .85));
      for (const r of rows) points.push(dot(X(r.n), Y(r.valuation), r.n === n ? copper : r.integral ? gold : teal, r.n === n ? 6 : r.integral ? 3.5 : 2));
      return {points, flat: true, labels: [
        label('v₂(Rₙ)', 0, 1.14), label('0', -1.46, Y(0)),
        label(String(Math.min(...rows.map(r => r.valuation))), -1.49, Y(Math.min(...rows.map(r => r.valuation)))),
        label('n = 1', -1.08, -1.1), label(String(data.wilson.maxN), 1.24, -1.1)
      ], note: `n = ${n}: v₂(Rₙ) = ${row.valuation}; the reduced denominator is ${row.denominator}. Rₙ ${row.integral ? 'is an integer' : 'is not an integer'}. Gold marks the 36 integral sizes in this exact finite range. ${n >= 120 ? `The paper’s bound is v₂(Rₙ) < 20 − ${n}/6 = ${(20 - n / 6).toFixed(3)}; twelve fixed primes establish it uniformly for all n ≥ 120.` : 'Sizes 35 and 37 are the first gaps, and 38 is the last integral size; the manuscript excludes every size from 39 onward.'} The 160 plotted values are independent finite checks of the rational-product formula.`};
    },
    bala4(state = {}) {
      const row = find(data.products, 'n', state.product, 15), points = [], labels = [];
      const positions = row.primes.map((_, i) => [(i - (row.primes.length - 1) / 2) * 1.05, .88]);
      positions.forEach((a, i) => {
        const b = [a[0], -.06], p = row.primes[i];
        connect(points, a, b); connect(points, b, [0, -.98]);
        points.push(dot(...a, gold, 6), dot(...b, teal, 6));
        labels.push(label(String(p), a[0], a[1], -19), label(String(p ** 2), b[0], b[1], -19));
      });
      if (!positions.length) labels.push(label('empty prime set', 0, .88));
      points.push(dot(0, -.98, copper, 7));
      labels.push(label('combined divisor: ' + row.divisor, 0, -.98, 25));
      return {points, labels, flat: true,
        note: `n = ${row.n} = ${factorText(row.factors)}; (n − 1)/2 = ${row.index}. A(${row.index}) mod ${row.divisor} = 0. ${row.squarefree ? `This is a squarefree product of eligible primes, so the combined divisor equals n² = ${row.n ** 2}${row.n === 1 ? ' (the empty product)' : ''}.` : `The odd-multiple theorem guarantees ${row.primes.map(p => p + '²').join(' and ')} divisibility. It does not assert n² divisibility for this example; A(${row.index}) mod n² = ${row.nSquaredRemainder}.`} Positions show the divisibility steps, rather than numerical scale.`};
    }
  });

  const primes = data.bala.map(row => [row.p, `${row.p} · ${row.p % 7} mod 7`]);
  // The first option matches each model's default and the initial readout.
  const primeOptions = [primes.find(([p]) => p === 5), ...primes.filter(([p]) => p !== 5)];
  Object.assign(window.MathControls, {
    ordowski2: () => select('candidate', 'Odd candidate n', [
      [75, '75 = 3 × 5²'], [9, '9 = 3²'], [25, '25 = 5²'], [27, '27 = 3³'],
      [45, '45 = 3² × 5'], [81, '81 = 3⁴'], [125, '125 = 5³'],
      [225, '225 = 3² × 5²'], [343, '343 = 7³']
    ]),
    bala1: () => select('prime', 'Eligible prime p', primeOptions),
    bala2: () => select('prime', 'Eligible prime p', primeOptions),
    triangularMatchstick: () => select('index', 'Index n', [
      [111008771, '111008771 · new'], [3, '3 · original'],
      [6, '6 · original'], [4072, '4072 · original']
    ]),
    eulerRabinowitsch: () => select('row', 'Row n',
      [data.eulerRows.rows[13], ...data.eulerRows.rows.filter(row => row.n !== 14)]
        .map(row => [row.n, `${row.n} · pₙ = ${row.p}`])),
    saurasAltuzarra1: () => select('prime', 'Prime p',
      data.sauras.map(row => [row.p, `${row.p} · q = ${row.q}`])),
    wilsonIntegrality: () => `<label class="range-control">Matrix size n<input data-control="size" type="range" min="1" max="${data.wilson.maxN}" value="38"></label>`,
    bala4: () => select('product', 'Example n', [
      [15, '3 × 5 = 15'], [195, '3 × 5 × 13 = 195'], [39, '3 × 13 = 39'],
      [65, '5 × 13 = 65'], [3, '3'], [5, '5'], [13, '13'], [1, '1 · empty product'],
      [21, '3 × 7 = 21 · odd multiple'], [9, '3² = 9 · odd multiple'],
      [25, '5² = 25 · odd multiple'], [105, '3 × 5 × 7 = 105 · odd multiple']
    ])
  });
})();
