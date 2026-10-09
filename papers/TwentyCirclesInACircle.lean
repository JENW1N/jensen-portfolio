import CirclePacking.TwentyFullCoverage

/-! Exact least container radius for twenty unit circles. -/
noncomputable section
open scoped NNReal
namespace TwentyCirclesInACircle

def candidateCenterRadius : ℝ := Classical.choose RadicalCertificate.root_exists

lemma candidateCenterRadius_mem : candidateCenterRadius ∈ constructionBracket :=
  (Classical.choose_spec RadicalCertificate.root_exists).1

lemma candidateCenterRadius_root : closureResidual candidateCenterRadius = 0 :=
  (Classical.choose_spec RadicalCertificate.root_exists).2

def candidateRadius : ℝ≥0 := radiusFor candidateCenterRadius candidateCenterRadius_mem

theorem candidate_packing : Nonempty (SquarePacking.Packing 20
    SquarePacking.UnitCircle (SquarePacking.Circle candidateRadius)) :=
  packing_for_root candidateCenterRadius_mem candidateCenterRadius_root

theorem isLeast : IsLeast {r : ℝ≥0 | Nonempty (SquarePacking.Packing 20
    SquarePacking.UnitCircle (SquarePacking.Circle r))} candidateRadius :=
  GlobalFoundation.isLeast_of_cases GlobalCertificates.FullCoverage.casesExcluded
    candidateCenterRadius_mem candidateCenterRadius_root

end TwentyCirclesInACircle

#print axioms TwentyCirclesInACircle.candidate_packing
#print axioms TwentyCirclesInACircle.isLeast
