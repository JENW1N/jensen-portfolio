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
    balaA141057(state = {}) {
      const sign = state.sign === '1' ? 1 : -1;
      const selected = Number(state.example) || 1;
      const row = data.balaA141057.rows.find(r => r.case === selected && r.sign === sign);
      const points = [], retained = [], maximum = Math.abs(row.large);
      const X = j => -1.12 + 2.24 * j / maximum;
      const Y = ell => -.86 + 1.72 * ell / maximum;
      for (let j = 0; j <= maximum; j++) {
        for (let ell = 0; ell <= maximum - j; ell++) {
          const onGrid = j % row.p === 0 && ell % row.p === 0;
          const point = dot(X(j), Y(ell), onGrid ? gold : copper,
                            onGrid ? (maximum > 25 ? 3.7 : 5) : (maximum > 25 ? 1.3 : 2.1));
          (onGrid ? retained : points).push(point);
        }
      }
      points.push(...retained);
      const signed = n => n < 0 ? '−' + Math.abs(n) : String(n);
      const extra = row.strongModulus > row.modulus
        ? ` The stronger paper modulus is ${row.strongModulus}, with common residue ${row.strongResidue}.` : '';
      return {points, flat: true, fit: {width: 3.4, height: 3.2}, labels: [
        label(`j + ℓ ≤ ${maximum}`, 0, 1.17),
        label('(0, 0)', -1.03, -1.13, -8), label(`j = ${maximum}`, 1.03, -1.13, -8),
        label(`ℓ = ${maximum}`, -1.03, 1.02)
      ], note: `p = ${row.p}, n = ${signed(row.n)}, r = ${row.r}: a(${signed(row.large)}) ≡ a(${signed(row.small)}) ≡ ${row.residue} (mod ${row.modulus}). Of ${row.pointCount} index pairs, ${row.offGridCount} copper terms vanish and ${row.onGridCount} gold terms match the smaller triangle. Every displayed coefficient was checked exactly.${extra}`};
    },
    dilliesVC2(state = {}) {
      const points = [], labels = [];
      if (state.view === 'patterns') {
        for (const [name, center] of [['S', -.92], ['T', .92]]) {
          const mask = data.dillies.patterns[name];
          labels.push(label(name, center, 1.08, 0));
          for (let index = 0; index < 9; index++) {
            const x = center + (index % 3 - 1) * .32;
            const y = .62 - Math.floor(index / 3) * .46;
            points.push(dot(x, y, mask[index] ? gold : copper, mask[index] ? 5 : 7));
            labels.push(label(String(index), x, y, 22));
          }
          labels.push(label(name === 'S' ? '0, 1 out' : '5, 8 out', center, -.96, 0));
        }
        return {points, labels, flat: true,
          note: `S = [001; 111; 111], T = [111; 110; 110]. Each mask includes seven cells. The indices are 3i + j, not spatial coordinates. After the paper’s normal-form reduction, both masks cannot come from translations of one convex set. Full shattering would require all ${data.dillies.allPatternCount} masks; these two finish the obstruction after nine single-cell omissions force the normal form.`};
      }
      const row = find(data.dillies.layouts, 'layout', state.view, 1);
      const rational = pair => pair[0] / pair[1];
      const text = pair => pair[1] === 1 ? String(pair[0]) : pair.join('/');
      const X = x => (x - .5) * 1.25, Y = y => (y - .5) * 1.25;
      const stroke = (a, b, color = dim, size = .7) => {
        const count = Math.max(1, Math.ceil(Math.hypot(b[0] - a[0], b[1] - a[1]) * 38));
        for (let i = 0; i <= count; i++) {
          const t = i / count;
          points.push(dot(X(a[0] + (b[0] - a[0]) * t),
                          Y(a[1] + (b[1] - a[1]) * t), color, size));
        }
      };
      stroke([0, 0], [1, 0]); stroke([1, 0], [1, 1]);
      stroke([1, 1], [0, 1]); stroke([0, 1], [0, 0]);
      stroke([-.3, 0], [1.7, 0]); stroke([0, -.3], [0, 1.7]);
      const nodes = row.points.map(point => point.map(rational));
      stroke(nodes[0], nodes[1], gold, 1);
      stroke(nodes[2], nodes[3], copper, 1);
      for (let i = 0; i < nodes.length; i++) {
        const [x, y] = nodes[i];
        points.push(dot(X(x), Y(y), i < 2 ? gold : copper, 5));
        const name = ['N₀ +', 'N₁ +', 'N₅ −', 'N₈ −'][i];
        labels.push(label(name, X(x) + (i === 2 ? .23 : i === 3 ? -.23 : 0),
                          Y(y), i < 2 ? -18 : -13));
      }
      const [qx, qy] = row.intersection.map(rational);
      points.push(dot(X(qx), Y(qy), teal, 5));
      labels.push(label('q', X(qx) + .17, Y(qy) + .09, 0),
                  label('0', X(0) - .12, Y(0) - .14, 0),
                  label('1', X(1), Y(0) - .17, 0),
                  label('1', X(0) - .17, Y(1), 0),
                  label('ξ', X(1.7) + .10, Y(0), 4),
                  label('η', X(0), Y(1.7) + .12, 0));
      return {points, labels, flat: true, fit: {width: 4, height: 4},
        note: `Layout ${row.layout}: q = (${row.intersection.map(text).join(', ')}). It is ${text(row.weights[0])} of the way from N₀ to N₁ and ${text(row.weights[1])} from N₅ to N₈. The required signs would make the same affine value ℓ(q) both positive and negative. These chosen rational coordinates illustrate Lemma 4.1; its proof covers all four-strip configurations.`};
    },
    wong235893(state = {}) {
      const row = find(data.wong.stages, 'stage', state.stage, 3), points = [];
      const X = t => -1.28 + 2.56 * t;
      const rational = pair => pair[0] / pair[1];
      for (let i = 0; i <= 64; i++) points.push(dot(X(i / 64), .82, gold, 1.65));
      const inverseArrow = (a, b) => {
        for (let i = 0; i <= 12; i++) {
          const t = i / 12;
          points.push(dot(a[0] + (b[0] - a[0]) * t,
                          a[1] + (b[1] - a[1]) * t, teal, 1.2));
        }
      };
      inverseArrow([0, .63], [0, .28]);
      inverseArrow([0, .28], [-.09, .38]);
      inverseArrow([0, .28], [.09, .38]);
      const labels = [label('connected arc A', 0, 1.13, 0), label('f⁻¹', .29, .48, 0)];
      for (const level of data.wong.stages.filter(level => level.stage <= row.stage)) {
        const y = row.stage === 1 ? -.62 : .10 - .72 * (level.stage - 1) / (row.stage - 1);
        for (const [left, right] of level.intervals) {
          const a = rational(left), b = rational(right);
          const samples = Math.max(1, Math.ceil(64 * (b - a)));
          for (let i = 0; i <= samples; i++) {
            points.push(dot(X(a + (b - a) * i / samples), y, teal,
                            level.stage === row.stage ? 1.8 : 1.1));
          }
        }
        labels.push(label(String(level.stage), -1.52, y, 4));
      }
      for (const [t, text] of [[.25, '1/4'], [.75, '3/4']]) {
        points.push(dot(X(t), -.62, copper, 4.5));
        connect(points, [X(t), -.69], [X(t), -.81]);
        labels.push(label(text, X(t), -.96, 0));
      }
      for (let i = -3; i <= 3; i++) {
        points.push(dot(i * .012, -.62 + i * .012, dim, 1),
                    dot(i * .012, -.62 - i * .012, dim, 1));
      }
      labels.push(label('1/2 ∉ C₀', 0, -.96, 0));
      const total = row.totalLength.join('/');
      return {points, labels, flat: true,
        note: `Stage ${row.stage}: ${row.intervals.length} closed intervals, each of length 1/${3 ** row.stage}; total length ${total}. The copper witnesses 1/4 and 3/4 belong to C₀, while 1/2 lies in the removed middle third. Each finite enclosure contains C₀; the full counterexample requires the paper’s construction.`};
    },
    sun5(state = {}) {
      const row = find(data.sun.rows, 'n', state.exception, 18), points = [];
      const integers = state.indices === 'integer';
      const counts = integers ? row.integer : row.natural;
      for (let i = 0; i < counts.length; i++) {
        const selected = row.start + i === row.n;
        points.push(dot(-1.12 + (i % 9) * .28, .83 - Math.floor(i / 9) * .255,
                        selected ? copper : counts[i] ? gold : dim,
                        selected ? 7 : counts[i] ? 4 : 2.5));
      }
      const represented = counts.filter(count => count > 0).length;
      return {points, flat: true, labels: [
        label('orders 34 / 35 / 36', 0, 1.16),
        label(`${row.start} → ${row.end}`, 0, -1.05)
      ], note: `T = ${row.t}, n = (T² − 392089)/35904 = ${row.n}. With ${integers ? 'arbitrary integer' : 'nonnegative'} indices, ${represented} of the ${counts.length} integers ${row.start}…${row.end} are representable; the copper exception has zero representations. ${row.n === 18 ? 'This is n₀ = 18 in the unbounded prime-power family.' : 'This Table 1 prime-parameter example is not a successive member of the prime-power family.'} Both exact counting methods agree for every displayed number.`};
    },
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
    balaA141057: () => select('example', 'Example', [
      [1, 'p = 5 · |n| = 1 · r = 1'], [2, 'p = 5 · |n| = 2 · r = 1'],
      [3, 'p = 5 · |n| = 5 · r = 1'], [4, 'p = 5 · |n| = 1 · r = 2'],
      [5, 'p = 5 · |n| = 2 · r = 2'], [6, 'p = 7 · |n| = 1 · r = 1'],
      [7, 'p = 7 · |n| = 1 · r = 2']
    ]) + select('sign', 'Index sign', [['-1', 'Negative'], ['1', 'Positive']]),
    dilliesVC2: () => select('view', 'View', [
      ['1', 'Four strips · 1'], ['2', 'Four strips · 2'], ['patterns', 'Two masks']
    ]),
    wong235893: () => select('stage', 'Cantor stage', [
      [3, '3 · 8 intervals'], [1, '1 · 2 intervals'],
      [2, '2 · 4 intervals'], [4, '4 · 16 intervals'],
      [5, '5 · 32 intervals']
    ]),
    sun5: () => select('exception', 'Exception n',
      data.sun.rows.map(row => [row.n, `${row.n} · T = ${row.t}`])) +
      select('indices', 'Indices', [['natural', 'Nonnegative integers'], ['integer', 'All integers']]),
    triangularMatchstick: () => select('index', 'Index n', [
      [111008771, '111008771 · new'], [3, '3 · original'],
      [6, '6 · original'], [4072, '4072 · original']
    ]),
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
