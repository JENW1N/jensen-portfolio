/* Concise display notes. Full manuscript scopes remain in MathPortfolio. */
(() => {
  const report108='https://conjectures.io/results/8c083793-9c3c-4960-8a23-869e54fcb584';
  const report96='https://conjectures.io/results/7ffd1c09-2912-4c4c-a7ff-a4faa263f517';
  const notes={
    'erdos-10':{scope:'A lower bound on the number of powers of two required. The existence of a fixed bound remains open.',status:'Finite witness · open question'},
    'erdos-14':{scope:'A uniform square-root lower bound, with two Lean targets for the named parts. The unified manuscript did not rerun the earlier checks.'},
    'erdos-18b':{scope:'Part (b): the subpolynomial divisor bound. The stronger fixed-polylogarithmic question in part (c) is separate.'},
    'erdos-96':{scope:'The figure certifies 1,024 selected unit pairs, a lower bound. One finite example does not establish the asymptotic result.',status:'Hosted Lean result · Conjectures.io',report:report96,verifiedSource:report96+'/solution',verificationDetail:'The hosted report checks the submitted Lean version linked on Conjectures.io. This portfolio also preserves the supplied Lean file, whose digest differs; that archive was not recompiled here. The report records a production Lean-kernel check and review approval, without an independent second-kernel check. Erdős Problems carries the paired public proof claim; that listing is not an endorsement.',recognition:'https://www.erdosproblems.com/forum/thread/97/proof-claims',caption:'A certified 2,048-vertex instance with 1,024 selected unit pairs. The default view is an incidence diagram; its edges are not drawn to Euclidean scale.'},
    'erdos-97':{scope:'The figure is an incidence schematic, not the final polygon. The cardinality bound does not supply a coordinate list.',status:'Successful build archived · not replayed here',recognition:'https://www.erdosproblems.com/forum/thread/97/proof-claims',caption:'The exact 70-vertex, degree-four middle-levels graph, drawn schematically. Select a seed to inspect its four neighbors.'},
    'erdos-108':{scope:'Finite graphs and ordinary subgraphs, allowing vertex and edge deletions. Six is an upper bound; its optimality is not claimed.',status:'Lean passed · Conjectures.io',report:report108,verificationDetail:'The supplied Lean file’s SHA-256 matches the source linked in the hosted report. Conjectures.io records a production Lean-kernel check and review approval. A second kernel was not run, and this portfolio did not replay Lean. The public Erdős Problems listing describes an unreviewed proof claim.',recognition:'https://www.erdosproblems.com/forum/thread/108/proof-claims'},
    'erdos-196':{scope:'An infinite permutation construction. The finite binary order illustrates the prefix-extension argument; it does not establish infinitude.'},
    'erdos-272':{scope:'The linear-error variant, szabo_strong. No exact extremal formula or classification of all extremizers is claimed.'},
    'erdos-354':{scope:'The multiplier-two part of the question. The variant with multiplier between one and two is separate.'},
    'erdos-944':{scope:'An existence result for resilient critical graphs. The small displayed ingredient is vertex-critical but is not an edge-resilient witness.'},
    'erdos-859':{scope:'An asymptotic lower-limit statement, weaker than an asymptotic formula. The finite values illustrate Proposition 2.3 only.'},
    'erdos-1062':{scope:'The exact formula and irrational limiting ratio, part (ii). Exact checks through n = 324 illustrate the formula; they do not prove the limit.'},
    'green-15':{scope:'An infinite Lipschitz construction with no three-term arithmetic progression. This condition does not forbid all collinear triples.'},
    'green-40':{scope:'The radius-two case, f_two_eq_one. No claim about f(r) for general radius is made.'},
    'green-47':{scope:'A counterexample to exact containment. It does not refute versions permitting finitely many exceptions.'},
    'green-51':{scope:'The one-half-density case. The constants are not claimed optimal, and other density regimes are outside this result.'},
    'ordowski-2':{scope:'The Lean file proves the negative answer to Conjecture 2. Explicit failing bases and even-solution classification are paper results.'},
    'bala-1':{scope:'The p² endpoint supercongruence for primes in the stated residue classes. Shares a manuscript and Lean file with Conjecture 2.'},
    'bala-2':{scope:'The truncated supercongruence for primes in the stated residue classes. Its tail vanishes modulo p³.'},
    'bala-4':{scope:'Prime-square divisibility for eligible odd multiples. The n² conclusion requires the stated squarefree-product hypotheses.'},
    'wilson-integrality':{scope:'Exactly 36 sizes give an integer reciprocal determinant. The separate power-of-two denominator conjecture is outside this result.'},
    'sauras-altuzarra-1':{scope:'An exact denominator formula under p > 3 and both primality hypotheses. Infinitely many qualifying primes are not claimed.'},
    'triangular-matchstick-prime-sums':{scope:'One square-valued counterexample at n = 111008771. No classification or infinitude of square terms is claimed.',status:'Uses native_decide · Lean not replayed here'},
    'sun-5':{scope:'The eventual assertion fails at m = 33, even with integer indices. The finite explorer does not establish infinitude; other A160324 conjectures remain outside this result.'},
    'wong-235893':{scope:'A dimension-two counterexample refutes the universal assertion. The figure shows finite Cantor enclosures, rather than the noncomputable planar bijection.'},
    'dillies-convex-vc2':{scope:'The additive VC₂ bound in ℝ³ applies to every convex set. The displayed masks and rational normal coordinates illustrate the finite obstruction.'},
    'bala-a141057':{scope:'The exact scalar congruence for every nonzero integer n and prime p ≥ 5. The stronger modulus and polynomial theorem are paper results; the positive-index Lean proof is credited prior work.'}
  };
  window.MathPresentation={notes,selected:[
    {id:'erdos-108',number:'108',field:'Graph theory',title:'A limit to high-girth subgraphs.',description:'Graphs of arbitrarily high chromatic number whose four-cycle-free subgraphs are six-colorable.',status:'Lean verified on Conjectures.io',recognition:'https://www.erdosproblems.com/forum/thread/108/proof-claims',report:report108+'#verification-report',reportLabel:'Lean verification'},
    {id:'erdos-97',number:'96 / 97',field:'Convex geometry',title:'Unit distances beyond a linear bound.',description:'Strictly convex sets with superlinear unit pairs and arbitrarily large minimum unit degree.',status:'96: hosted Lean check · 97: archived build',recognition:'https://www.erdosproblems.com/forum/thread/97/proof-claims',report:report96+'#verification-report',reportLabel:'Erdős 96 verification'}
  ]};
})();
