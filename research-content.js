/* Supplied October 7–9 manuscripts. Claims and verification scope stay distinct. */
(() => {
  'use strict';
  const credit = 'Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer. The manuscripts disclose OpenAI Codex assistance in mathematical exploration, proof development, formalization, and manuscript preparation.';
  const problem = name => 'https://conjectures.io/problems/' + name;
  window.MathPortfolio.push(
    {
      id:'erdos-1057',group:'erdos',number:'1057',type:'Exponent-one growth',
      title:'Carmichael numbers: the exponent of growth',
      subtitle:'Erdős 1057 · analytic number theory · asymptotic counting',
      visualTitle:'Rare in the small. Exponent one in the limit.',
      caption:'Every dot is an actual Carmichael number up to one million. Both axes are logarithmic: x is the integer and y is its rank C(x). The selected number is copper. This short initial segment illustrates the counting function, not the asymptotic theorem. The readout checks Korselt’s criterion exactly.',
      headline:'An exponent-one answer to Erdős 1057.',
      result:'Let C(X) count Carmichael numbers at most X: composite integers n for which aⁿ⁻¹ ≡ 1 (mod n) whenever gcd(a, n) = 1. The manuscript proves that for every ε > 0, eventually C(X) ≥ X¹⁻ᵋ. Equivalently, log C(X) / log X tends to one.',
      equation:'C(X) = X<sup>1 − o(1)</sup><br>lim<sub>X → ∞</sub> log C(X) / log X = 1',
      explanation:'The argument combines primes with smooth predecessors and cancellation of nonprincipal characters with a finite-group transfer. It prunes unsupported character directions, uses Fejér kernels to control high-order phases, and finds many Bernoulli subset products satisfying Korselt’s criterion. The paper’s analytic route uses the zero-free region Re(s) > 23/24 and an ambient exponent 95/96. The exact target is the exponent-one statement of Erdős problem 1057. Source: Theorem 1.1 and Sections 2–6.',
      scope:'This is an exponent-of-growth result; it does not prove Pomerance’s finer conjectural asymptotic or a quantitative rate for o(1). The supplied single-file export ends with the unconditional Bounty.target of the exact type Erdos1057.erdos_1057. Its SHA-256 matches the extraction record for an author-audited 320-module snapshot. The preserved audit reports the whole target passed, with source_policy_checked = false and submission_ready = false. The manuscript reports Lean 4.35.0-rc2, kernel trust level zero and only standard axioms. The portfolio did not replay Lean, and independent verification remains pending. An early header describes an incomplete intermediate component; it does not describe the final appended target. The public problem page is a statement link, not a publication or acceptance claim.',
      credit:credit+' The manuscript separately records mathematical input from OpenAI and formalization by Jensen Kohlmeyer and Liam Kruer.',
      paper:'erdos-1057-carmichael-counting.pdf',formal:'Erdos1057.lean',
      problem:problem('erdos1057-erdos-1057'),
      repository:'https://github.com/JENW1N/erdos1057-lean/tree/55fe0f1cd4d8e63b417eb122067ab3e307b39f32',
      verification:'erdos1057-verification.json',certificate:'verify_research.py',model:'carmichael1057'
    },
    {
      id:'quartic-minimal-graphs',group:'other',order:11,number:'M28',type:'Polynomial rigidity',
      title:'Quartic minimal graphs are affine',
      subtitle:'Minimal surfaces · degree at most four · every dimension',
      visualTitle:'The equation rules out curvature',
      caption:'Compare an affine plane with the graph z = x⁴ + y⁴. The latter fails the minimal-surface equation: at (1, 0) its residual is 12. These two sampled surfaces illustrate the equation, not the proof excluding every nonaffine polynomial of degree at most four.',
      headline:'At degree four, a minimal graph must be a plane.',
      result:'In every dimension, a real scalar polynomial of total degree at most four whose graph is a minimal hypersurface is affine. The theorem includes every lower degree and constant polynomials.',
      equation:'deg u ≤ 4, &nbsp; M u = 0<br>⇒ &nbsp; u(x) = a + b · x',
      explanation:'A flux argument forces the highest nonlinear homogeneous part to change sign. The quartic step proves that a homogeneous quartic satisfying the relevant 1-Laplacian identity cannot change sign. A local coefficient identity at a spherical critical point supplies the contradiction; existing cubic rigidity finishes the reduction. The paper credits the Lewis–Vogel coefficient method and Tkachev’s cubic classification. Source: Theorem 1.1 and Sections 2–6.',
      scope:'The domain dimension is arbitrary; the graph has codimension one. This is a degree-at-most-four statement, not an unrestricted polynomial theorem in every dimension. The supplied Lean submission body ends in Bounty.target for Math30Catalog.source28. It requires the catalog validator’s imports and surrounding namespace. The manuscript reports kernel verification with standard axioms; this portfolio statically scans the source and does not replay that build.',
      credit,paper:'quartic-minimal-graphs.pdf',formal:'QuarticMinimalGraphs.lean',
      problem:problem('math30catalog-source28'),model:'quarticMinimal'
    },
    {
      id:'circle-packings',group:'other',order:12,number:'○',type:'Four least radii',
      title:'Sixteen, seventeen, eighteen, twenty circles',
      subtitle:'Congruent disk packing · exact constructions · certified exclusion',
      visualTitle:'A circle, filled with possibility',
      caption:'Unit disks drawn from the paper’s radical constructions, at their actual relative scale. Gold disks touch the container; teal disks are interior. Hover, focus or tap a disk to reveal its contacts. The contact graph joins centers exactly two units apart. Coordinates are checked numerically at 85-digit precision; this is not a replay of the global lower-bound certificates.',
      headline:'Four arrangements. Four claimed optimal radii.',
      result:'The manuscript determines the least circular container radii for 16, 17, 18 and 20 congruent unit disks, allowing arbitrary asymmetric placements. Eighteen has the exact radius 1 + √2 + √6; the other three are specified by radical closure equations and forty-decimal enclosures.',
      equation:'R<sub>18</sub> = 1 + √2 + √6<br>R<sub>20</sub> ≈ 5.122320736991528',
      explanation:'Strict dilation and maximal-boundary normalization reduce a hypothetical smaller packing to finitely many circular orders and radial boxes. Rational angular-cycle certificates exclude remote boxes; equilibrium stresses handle neighborhoods of the attaining arrangements. The twenty-disk proof additionally uses joint bounds on complete angular cycles. It covers 19,796 canonical circular orders and 199,234,854 tree nodes. Source: Theorems 1.1–1.3 and Sections 2–7. The explorer reconstructs only the feasible arrangements in Section 3.',
      scope:'The October 8 manuscript is a working draft for author review. It reports four compiled least-radius theorems, exact certificate replays, source binding and axiom audits. The finite native_decide receipts add trust in compiled evaluation to the standard Lean axioms. The supplied four short Lean files are entry modules importing the larger CirclePacking project; that dependency and certificate bundle is not included here, so they cannot be replayed in isolation. This portfolio checks the displayed construction coordinates, separations and contacts at high numerical precision, not the global optimality proof. Classical candidate arrangements are credited to Goldberg, Reis and Pirl, with Packomania as a coordinate reference; no independent acceptance or discovery-priority claim is implied.',
      credit:'Jensen Kohlmeyer, Grant Huffman, Will Howe, and Liam Kruer. The working draft credits OpenAI Codex assistance with mathematical exploration, certificate generation and checking, manuscript preparation, and Lean development.',
      paper:'circle-packings-16-17-18-20.pdf',
      formal:[{file:'SixteenCirclesInACircle.lean',label:'16'},{file:'SeventeenCirclesInACircle.lean',label:'17'},{file:'EighteenCirclesInACircle.lean',label:'18'},{file:'TwentyCirclesInACircle.lean',label:'20'}],
      problem:'https://en.wikipedia.org/wiki/Circle_packing_in_a_circle',problemLabel:'Packing background',certificate:'verify_research.py',model:'circlePacking'
    },
    {
      id:'two-entry-lonely-runner',group:'other',order:13,number:'LR',type:'Necessary condition',
      title:'Two replacements in the lonely runner problem',
      subtitle:'Canonical speeds · coprime windows · tight configurations',
      visualTitle:'How lonely can a runner become?',
      caption:'The fixed marker is the stationary runner. Moving runners are shown at a time of maximum loneliness; the gold arc measures the nearest runner’s distance. Compare the canonical speeds with three finite replacements. The modified examples need not be tight: their exact maxima are independently computed.',
      headline:'Tight replacements leave an arithmetic fingerprint.',
      result:'Start with speeds 1, …, n − 1. Remove distinct speeds r and s from the upper half, meaning n − 1 < 2r and n − 1 < 2s, and insert distinct A, B ≥ n. If the maximum loneliness is still exactly 1/n, then, after swapping A and B if needed, A = mr and B = ks for integers m, k ≥ 2, with a required coprimality obstruction in both replacement windows.',
      equation:'ML(V) = 1/n &nbsp; ⇒ &nbsp; A = mr, B = ks<br>GW(n; r, m) and GW(n; s, k)',
      explanation:'The condition GW(n; r, m) says that [n − r, m(n − r)) contains no integer coprime to r, with the analogous condition for s. Local interval geometry and arithmetic force the multiplicative pairing. An elementary coprime estimate and finite recurrence calculations close the remaining cases. The manuscript reports exact finite certificates through n = 120000 as part of its argument. Source: the main theorem and Sections 2–9.',
      scope:'This proves a necessary condition under the stated tightness and upper-half hypotheses. It does not prove the general Lonely Runner Conjecture or a converse characterization. The supplied file is a Lean submission body for Math15Catalog.source04, with target Math15.LonelyRunner.Target04 and a validator-supplied wrapper. The manuscript reports kernel-checked certificates and standard axioms, without native_decide. Only the finite visual examples are recomputed here; the Lean development is not replayed.',
      credit,paper:'two-entry-lonely-runner.pdf',formal:'TwoEntryLonelyRunner.lean',
      problem:problem('math15catalog-source04'),certificate:'verify_research.py',model:'twoEntryRunner'
    },
    {
      id:'graceful-five-leaf-43',group:'other',order:14,number:'T10',type:'Graceful labeling',
      title:'Five-leaf trees: branches of degree four and three',
      subtitle:'Graceful Tree Conjecture · the (4, 3) branch pattern',
      visualTitle:'Every edge difference, exactly once',
      caption:'Two actual trees from the (4, 3) family. Vertex labels are distinct integers from 0 to q; copper edge labels are their absolute differences, exactly 1 through q. The second example subdivides two edges. Labels are found and checked independently, rather than extracted from the general Lean construction.',
      headline:'Every tree with this branch pattern is graceful.',
      result:'Every finite tree with two branch vertices of degrees four and three, and all remaining vertices of degree at most two, has a graceful labeling. With q edges, the vertices receive distinct labels from 0 to q and the edge differences are precisely 1, …, q.',
      equation:'{ |f(u) − f(v)| : uv ∈ E } = {1, …, q}<br>branch degrees: (4, 3)',
      explanation:'Rooted labelings and rooted amalgamation build the two branching pieces and join them across the central path. A finite collection of parameter families and certificates covers all positive lengths of the six paths. The manuscript credits the classical rooted-labeling framework, prior work on five-leaf families, and a new branch-labeling construction. Source: Theorems 1.1–1.2 and the (4, 3) portion of the shared manuscript.',
      scope:'This is Math15Catalog.source10, the (4, 3) family. Together with source11 it covers five-leaf trees with at least two branch vertices. The one-branch, degree-five spider case is not the result supplied here, and the full Graceful Tree Conjecture remains outside the claim. The supplied Source10 submission body requires the validator’s imports and Bounty namespace. Reported Lean verification uses standard axioms; this portfolio checks the displayed finite labelings without replaying Lean.',
      credit,paper:'graceful-five-leaf-trees.pdf',formal:'GracefulFiveLeafSource10.lean',
      problem:problem('math15catalog-source10'),certificate:'verify_research.py',model:'graceful43'
    },
    {
      id:'graceful-five-leaf-333',group:'other',order:15,number:'T11',type:'Graceful labeling',
      title:'Five-leaf trees: three degree-three branches',
      subtitle:'Graceful Tree Conjecture · the (3, 3, 3) branch pattern',
      visualTitle:'Three branches. No repeated difference.',
      caption:'Two trees with three degree-three branch vertices and five leaves. Gold labels belong to vertices; copper labels are absolute edge differences. Each integer 1 through q appears exactly once on the edges. Layout distances are schematic; the labels and graph are exact.',
      headline:'The second five-leaf branch pattern is graceful, too.',
      result:'Every finite tree with three branch vertices of degree three and all remaining vertices of degree at most two has a graceful labeling. This completes the manuscript’s treatment of five-leaf trees with multiple branch vertices.',
      equation:'{ |f(u) − f(v)| : uv ∈ E } = {1, …, q}<br>branch degrees: (3, 3, 3)',
      explanation:'A label-transfer construction combines rooted pieces while keeping every edge difference distinct. Exceptional parameter families are handled by explicit certificates, with the remaining infinite families covered by the general construction. This is the second catalog target in the shared five-leaf manuscript, following the (4, 3) family. Source: Theorem 1.1 and the (3, 3, 3) portion of the manuscript.',
      scope:'The supplied Source11 submission body proves Bounty.target for Math15Catalog.source11 and needs the catalog validator’s imports and namespace. The manuscript reports standard-axiom Lean verification; this portfolio does not replay it. This branch family is a special case of the Graceful Tree Conjecture, not a proof for every finite tree or for the separate one-branch five-leaf family. The finite diagrams are independently labeled and checked.',
      credit,paper:'graceful-five-leaf-trees.pdf',formal:'GracefulFiveLeafSource11.lean',
      problem:problem('math15catalog-source11'),certificate:'verify_research.py',model:'graceful333'
    },
    {
      id:'minimal-graphs-dimension-eight',group:'other',order:16,number:'M29',type:'Polynomial rigidity',
      title:'Polynomial minimal graphs in dimension eight',
      subtitle:'Minimal hypersurfaces · arbitrary polynomial degree · ℝ⁸ → ℝ',
      visualTitle:'An integer degree with nowhere to land',
      caption:'The open interval between 3 and 4 is highlighted, while integer degrees sit at its endpoints and beyond. This schematic shows the degree obstruction in the written argument. It is not a drawing of an eight-dimensional graph or a reconstruction of the separate formal proof.',
      headline:'In eight dimensions, every polynomial minimal graph is affine.',
      result:'For any real scalar polynomial P on ℝ⁸, the minimal-surface equation M P = 0 forces P(x) = a + b · x. There is no bound on the polynomial’s degree. Its graph in ℝ⁹ is therefore an affine hyperplane.',
      equation:'P : ℝ<sup>8</sup> → ℝ, &nbsp; M P = 0<br>⇒ &nbsp; P(x) = a + b · x',
      explanation:'The written argument studies the leading homogeneous factor using complex algebraic geometry. A nonzero real zero would force a forbidden null-quadric configuration, and a separate argument excludes radial factors. Guo’s structure theorem then forces an integer degree strictly between three and four. The Lean development takes a different route, through calibrated homogeneous rigidity, dimension induction and dimension-eight phase charts. Source: Theorem 1.1 and Sections 2–6.',
      scope:'Dimension eight refers to the domain; the hypersurface lies in ℝ⁹. The result concerns polynomials of arbitrary degree, not all entire minimal graphs. The supplied Lean body targets Math30Catalog.source29 and requires ResearchTargets.Math30, TaskSupport and the validator’s Bounty namespace. The paper records standard-axiom verification, including a local audit on October 9. The portfolio statically inspects that source but does not recompile it. The written and formal arguments are distinct routes to the same target.',
      credit,paper:'polynomial-minimal-graphs-dimension-eight.pdf',formal:'PolynomialMinimalGraphsDimensionEight.lean',
      problem:problem('math30catalog-source29'),model:'minimalDimensionEight'
    }
  );
  Object.assign(window.MathPresentation.notes, {
    'erdos-1057':{scope:'The exponent-one asymptotic. Pomerance’s finer formula and a rate for o(1) remain outside this result.',status:'Author-side Lean audit · independent verification pending'},
    'quartic-minimal-graphs':{scope:'Scalar polynomials of degree at most four, in every domain dimension. The pictured surfaces are examples, not a proof of the classification.'},
    'circle-packings':{scope:'Four least-radius claims in a working draft. The displayed constructions are checked numerically; the full exclusion certificates are not replayed here.',status:'Reported Lean + native checks · project dependencies required'},
    'two-entry-lonely-runner':{scope:'A necessary condition for tight upper-half replacements. This is not the full Lonely Runner Conjecture or a converse.'},
    'graceful-five-leaf-43':{scope:'The (4, 3) branch family, with arbitrary positive path lengths. Shares a manuscript with the (3, 3, 3) family.'},
    'graceful-five-leaf-333':{scope:'The (3, 3, 3) branch family. Together the two entries cover five-leaf trees with multiple branch vertices.'},
    'minimal-graphs-dimension-eight':{scope:'All polynomial degrees on ℝ⁸, with a graph in ℝ⁹. General nonpolynomial minimal graphs are outside this statement.'}
  });
  window.MathPresentation.selected.unshift({
    id:'erdos-1057',number:'1057',field:'Analytic number theory',major:true,
    title:'Carmichael numbers reach exponent one.',
    description:'An asymptotic answer to the counting problem: for every ε > 0, at least X¹⁻ᵋ Carmichael numbers occur below all sufficiently large X.',
    status:'Author-side Lean audit · independent verification pending',
    recognition:problem('erdos1057-erdos-1057'),recognitionLabel:'The problem',
    report:'papers/erdos1057-verification.json',reportLabel:'Preserved audit record'
  });
})();
