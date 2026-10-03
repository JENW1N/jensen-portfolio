(() => {
  'use strict';
  const balaCredit = 'Jensen Kohlmeyer and Liam Kruer. The manuscripts credit substantial OpenAI Codex assistance in mathematical exploration, proof development, Lean formalization, and manuscript preparation.';
  const balaDefinition = 'Write A(N) = Σₖ₌₀ᴺ binom(2k, k)³, the partial sums of cubed central binomial coefficients (OEIS A079727).';

  window.MathPortfolio.push(
    {
      id: 'ordowski-2', group: 'other', order: 0, number: 'O2',
      title: 'Ordowski’s second question: no odd solution',
      subtitle: 'Thomas Ordowski · OEIS A051903 · prime-power obstructions',
      type: 'Negative answer',
      visualTitle: 'A prime power too large to divide e',
      caption: 'Each dot represents one unit. Compare the largest prime-factor exponent e with p^(e−1), at a prime p that attains it. The live readout also checks the explicit failing base b = 1 + p. These are exact finite examples of the local obstruction.',
      headline: 'Every odd candidate fails.',
      result: 'Let E(n) be the largest exponent in the prime factorization of n. The manuscript proves that no odd positive integer with E(n) > 1 satisfies n ≡ E(n) modulo Carmichael’s function λ(n). Equivalently, no such integer satisfies bⁿ ≡ bᴱ⁽ⁿ⁾ modulo n for every nonnegative integer base b.',
      equation: 'n odd, e = E(n) &gt; 1 &nbsp; ⇒ &nbsp; ∃ b ≥ 0: b<sup>n</sup> ≢ b<sup>e</sup> (mod n)',
      explanation: 'Choose an odd prime p occurring to the maximal exponent e. The proposed congruence forces p^(e−1) to divide e, but p^(e−1) > e. The paper also identifies b = 1 + p as an explicit failing base and classifies all nonsquarefree solutions after allowing even n: they are 4m or 16m, with m odd and squarefree and additional divisibility conditions on its prime factors. Source: Theorem 1.1 and Sections 2–4.',
      scope: 'The Lean target is OeisA51903.conjecture2, with the answer resolved to False. The paper reports compilation with Lean 4.33.1 and only the standard axioms propext, Classical.choice, and Quot.sound. This portfolio does not replay that compilation. The explicit-base theorem and the even-solution classification are proved in the paper, rather than in the supplied Lean file. Ordowski’s separate fixed-base-2 question and infinitude of the even solutions remain outside this result.',
      credit: 'Jensen Kohlmeyer and Liam Kruer. The manuscript credits OpenAI Codex assistance with the argument, Lean formalization, finite computations, and manuscript preparation; the authors take responsibility for the content.',
      paper: 'ordowski-conjecture-2.pdf', formal: 'OrdowskiConjecture2.lean',
      certificate: 'verify_other.py', model: 'ordowski2'
    },
    {
      id: 'bala-1', group: 'other', order: 1, number: 'B1',
      title: 'Bala 1: the square endpoint',
      subtitle: 'Peter Bala · Conjecture 1 · cubic binomial supercongruences',
      type: 'Supercongruence',
      visualTitle: 'Follow the sum to p²',
      caption: 'The dotted plot shows A(k) modulo p³ for 0 ≤ k ≤ p². The copper endpoint is the exact residue 8 + p²; the teal dot immediately before it has residue p². Both axes use linear scales. Select a prime to recompute the displayed example.',
      headline: 'At p², the endpoint contributes eight.',
      result: balaDefinition + ' For every prime p ≡ 3, 5, or 6 modulo 7, the manuscript proves A(p²) ≡ 8 + p² modulo p³, answering Peter Bala’s first conjecture.',
      equation: 'A(p<sup>2</sup>) ≡ 8 + p<sup>2</sup> (mod p<sup>3</sup>)<br>p prime, p ≡ 3, 5, 6 (mod 7)',
      explanation: 'A second-order deformation of a truncated hypergeometric series controls the corrections that arise when the sum is split into prime-length blocks. Together with Zhi-Hong Sun’s prime-level supercongruence, a polynomial root identity gives A(p² − 1) ≡ p² modulo p³. Vandermonde’s identity shows that the final cubed binomial coefficient contributes 8. The prime p = 3 is checked separately. Source: Theorem 1.1 and Sections 3–5.',
      scope: 'The exact Lean target is A79727Cubic.conjecture1. Conjectures 1 and 2 share this manuscript and Lean file. The paper reports Lean 4.33.1 compilation, comparison with the original Formal Conjectures types, and an audit admitting only standard axioms; the prime-level input is proved within the file. This portfolio independently checks the displayed residues, but does not replay the Lean compilation. The hypotheses restrict p to the stated residue classes.',
      credit: balaCredit,
      paper: 'bala-conjectures-1-and-2.pdf',
      formal: {file: 'BalaConjectures1And2.lean', label: 'Conjectures 1 & 2'},
      certificate: 'verify_other.py', model: 'bala1'
    },
    {
      id: 'bala-2', group: 'other', order: 2, number: 'B2',
      title: 'Bala 2: the shortened sum',
      subtitle: 'Peter Bala · Conjecture 2 · a vanishing binomial tail',
      type: 'Supercongruence',
      visualTitle: 'A tail that changes nothing modulo p³',
      caption: 'The plot shows A(k) modulo p³ through p² − 1. Copper dots mark the final plateau from p(p − 1) onward: every term in that block is divisible by p³, so each displayed partial sum has residue p². This finite example illustrates the tail argument.',
      headline: 'Shorten the sum; keep the residue.',
      result: balaDefinition + ' For every prime p ≡ 3, 5, or 6 modulo 7, the manuscript proves A(p(p − 1)) ≡ p² modulo p³, answering Peter Bala’s second conjecture.',
      equation: 'A(p(p − 1)) ≡ p<sup>2</sup> (mod p<sup>3</sup>)<br>p prime, p ≡ 3, 5, 6 (mod 7)',
      explanation: 'The common block argument first establishes A(p² − 1) ≡ p² modulo p³. Lucas’s congruence then shows that every central binomial coefficient with p(p − 1) ≤ k < p² is divisible by p. Cubing makes each of these terms vanish modulo p³. Removing the terms after p(p − 1) therefore leaves the same residue. Source: Theorem 1.1 and Sections 4–5.',
      scope: 'The exact Lean target is A79727Cubic.conjecture2, in the same source as Conjecture 1. The manuscript reports a complete proof, comparison with the original Formal Conjectures statement, and only standard axiom dependencies. The finite plateau and all displayed term residues are checked independently here; the Lean compilation is not replayed. The result applies to primes in the three stated residue classes, rather than to arbitrary moduli.',
      credit: balaCredit,
      paper: 'bala-conjectures-1-and-2.pdf',
      formal: {file: 'BalaConjectures1And2.lean', label: 'Conjectures 1 & 2'},
      certificate: 'verify_other.py', model: 'bala2'
    },
    {
      id: 'bala-4', group: 'other', order: 3, number: 'B4',
      title: 'Bala 4: square divisibility',
      subtitle: 'Peter Bala · Conjecture 4 · squarefree products and odd multiples',
      type: 'Divisibility theorem',
      visualTitle: 'Combine the squares of the eligible primes',
      caption: 'Each eligible prime divisor leads to its square. The copper node combines these pairwise coprime guarantees. For squarefree products of eligible primes it equals n². The odd-multiple examples show the stronger theorem while retaining only its stated p² guarantee.',
      headline: 'Prime-square vanishing survives multiplication.',
      result: balaDefinition + ' If n is a product of distinct primes congruent to 3, 5, or 6 modulo 7, the manuscript proves n² divides A((n − 1)/2). More generally, each eligible prime p gives p² divisibility for every positive odd multiple n of p, with no restriction on the other prime factors.',
      equation: 'n = ∏<sub>p ∈ S</sub> p &nbsp; ⇒ &nbsp; n<sup>2</sup> ∣ A((n − 1)/2)<br>S a finite set of primes p ≡ 3, 5, 6 (mod 7)',
      explanation: 'Differentiate a classical Gegenbauer square identity in its parameter to cancel the harmonic correction in every translated half block. This propagates Zhi-Hong Sun’s prime-level congruence to odd multiples of p. For a squarefree product, the individual p² divisibilities combine because the prime squares are pairwise coprime. The empty product n = 1 is included. Source: Theorem 1.1, Corollary 1.2, and Sections 2–4.',
      scope: 'The Lean source proves A79727Proof.conjecture4 and the stronger A79727Proof.all_odd_multiples; it also proves the needed prime-level input and square identity. The paper reports Lean 4.33.1 verification, exact source-type comparison, and only standard axiom dependencies. This portfolio checks the displayed finite sums without replaying that compilation. Repeated factors or additional primes retain the p² conclusion for each eligible p; n² divisibility is asserted only under the squarefree-product hypotheses. Bala’s separate third conjecture is not addressed by these files.',
      credit: balaCredit,
      paper: 'bala-conjecture-4.pdf', formal: 'BalaConjecture4.lean',
      certificate: 'verify_other.py', model: 'bala4'
    },
    {
      id: 'wilson-integrality', group: 'other', order: 4, number: 'W1',
      title: 'Wilson: when a reciprocal determinant is an integer',
      subtitle: 'Robert G. Wilson V · OEIS A060841 · reciprocal LCM matrices',
      type: 'Exact classification',
      visualTitle: 'The denominator obstruction, size by size',
      caption: 'Each dot is the exact 2-adic valuation of Rₙ, the reciprocal determinant, for 1 ≤ n ≤ 160. Gold marks integer values, teal nonintegers, and copper the selected size. Below the zero line, a factor of 2 remains in the denominator. Axes are linear; the pale guide from n = 120 is the paper’s bound 20 − n/6.',
      headline: 'Exactly thirty-six sizes give an integer.',
      result: 'For Mₙ = (1/lcm(i, j)) with 1 ≤ i, j ≤ n, write Rₙ = 1/det Mₙ. The manuscript proves that Rₙ is an integer exactly for n = 1, …, 34, 36, and 38. For every n ≥ 39 it proves the stronger statement that Rₙ has negative 2-adic valuation, so its reduced denominator is even.',
      equation: 'R<sub>n</sub> = (n!)<sup>2</sup> / ∏<sub>k=1</sub><sup>n</sup> φ(k)<br>R<sub>n</sub> ∈ ℤ &nbsp; ⇔ &nbsp; n ∈ {1, …, 34, 36, 38}',
      explanation: 'Smith’s classical gcd-determinant factorization reduces the matrix problem to a factorial divided by a product of Euler totients. Twelve fixed odd primes force v₂(Rₙ) < 20 − n/6, excluding every n ≥ 120 without estimates on prime distribution. Exact arithmetic settles the first 119 cases, including the interruptions at 35 and 37 and the final integer at 38. The paper also checks the odd-prime valuations at the candidate integral sizes. Source: Theorem 1.1 and Sections 2–4.',
      scope: 'The supplied Lean file imports only Mathlib and proves OeisA60841.conjecture1 and WilsonA060841.two_adic_negative. The manuscript reports Lean 4.33.1 verification with only propext, Classical.choice, and Quot.sound; its finite cases use reduction in the kernel. This portfolio independently checks all displayed rational products and valuations, and compares small cases with exact matrix elimination, without replaying the Lean compilation. Wilson’s separate assertion that every denominator is a power of two is outside the integrality classification.',
      credit: 'Jensen Kohlmeyer and Liam Kruer. The manuscript credits substantial OpenAI Codex assistance in proof development, exact computations, Lean formalization, and manuscript preparation; the authors take responsibility for the content.',
      paper: 'wilson-integrality-a060841.pdf',
      formal: 'Wilson_Integrality_Conjecture_A060841.lean',
      certificate: 'verify_other.py', model: 'wilsonIntegrality'
    },
    {
      id: 'sauras-altuzarra-1', group: 'other', order: 5, number: 'S1',
      title: 'Sauras Altuzarra I: an exact denominator',
      subtitle: 'Lorenzo Sauras Altuzarra · OEIS A046969 · Bernoulli numbers',
      type: 'Exact denominator',
      visualTitle: 'Cancel p; retain 12 and 2p − 1',
      caption: 'Gold nodes show the factors of the unreduced denominator 12pq, where q = 2p − 1. The numerator cancels p. The teal factor 12 and copper prime q survive, giving the exact reduced denominator 12q. Select one of the manuscript’s first five qualifying primes. Positions describe the reduction steps without a numerical scale.',
      headline: 'The prime quotient is exactly 2p − 1.',
      result: 'For n ≥ 1, let a(n) be the positive reduced denominator of B₂ₙ / (2n(2n − 1)), where Bₘ is the mth Bernoulli number. These are the denominators of coefficients in Stirling’s expansion for log Γ. For every prime p > 3 for which 2p − 1 is also prime, the manuscript proves a(p) = 12(2p − 1). This gives the exact value of the prime quotient in Sauras Altuzarra’s Conjecture I.',
      equation: 'a(n) = den(B<sub>2n</sub> / (2n(2n − 1)))<br>p &gt; 3, p and 2p − 1 prime &nbsp; ⇒ &nbsp; a(p)/12 = 2p − 1',
      explanation: 'The von Staudt–Clausen theorem gives B₂ₚ = N/6. A power sum modulo p² proves that p divides N, so write N = pM. A second congruence, obtained directly from the Bernoulli recurrence at q = 2p − 1, gives M ≡ 1 modulo q. Together with coprimality to 12, this shows that B₂ₚ / (2pq) = M/(12q) is already reduced. Source: Theorem 1.1 and Sections 2–5.',
      scope: 'The supplied Lean file imports only Mathlib and proves SaurasAltuzarraConjectureI.exact_denominator and SaurasAltuzarraConjectureI.conjecture1. The manuscript reports verification with Lean 4.33.1, comparison with the pinned OeisA46969.conjecture1 type, and only propext, Classical.choice, and Quot.sound as axiom dependencies. This portfolio independently checks the five displayed examples using two exact Bernoulli calculations, without replaying the Lean compilation. The result assumes p > 3 and both primality hypotheses, and makes no claim that infinitely many such primes exist.',
      credit: 'Jensen Kohlmeyer and Liam Kruer. The manuscript credits OpenAI Codex assistance with mathematical development, Lean formalization, and manuscript preparation.',
      paper: 'sauras-altuzarra-conjecture-i.pdf',
      formal: 'SaurasAltuzarraConjectureI.lean',
      certificate: 'verify_other.py', model: 'saurasAltuzarra1'
    }
  );
})();
