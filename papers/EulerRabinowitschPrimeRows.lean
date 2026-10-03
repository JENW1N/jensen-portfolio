import Mathlib
import FormalConjectures.OEIS.«117531»

/-!
# Prime Rows in the Euler–Rabinowitsch Triangle (A117531)

Authors: Jensen Kohlmeyer and Liam Kruer.
AI assistance: OpenAI Codex, for mathematical exploration, drafting, and Lean code.

This file uses the actual upstream definition `OeisA117531.a`.
It never uses the upstream placeholder theorem `OeisA117531.conjecture` as a proof.

FORMAL STATUS: the class-number-one input is an explicit hypothesis, not a
declared axiom. The final conditional theorem is NOT an unconditional proof of
the upstream conjecture. See `SquarefreeReducedFormExistence` below.

Checked against Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
-/

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 800000

namespace A117531Conjecture

/-- The exact upstream target, with no change to the definition of `a`. -/
def RepositoryStatement : Prop := ∀ (n : ℕ), n > 13 → OeisA117531.a n < n

/-- One composite entry is sufficient, including the natural subtraction convention. -/
theorem row_lt_of_composite {n k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ n)
    (hk : ¬ Nat.Prime (k ^ 2 - k + Nat.nth Nat.Prime (n - 1))) :
    OeisA117531.a n < n := by
  classical
  unfold OeisA117531.a
  have hproper :
      (Finset.Icc 1 n).filter
        (fun j => Nat.Prime (j ^ 2 - j + Nat.nth Nat.Prime (n - 1))) ⊂
      Finset.Icc 1 n := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro heq
    have hmem : k ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hk₁, hk₂⟩
    rw [← heq] at hmem
    exact hk (Finset.mem_filter.mp hmem).2
  have hcard := Finset.card_lt_card hproper
  simpa [Nat.card_Icc, show n + 1 - 1 = n by omega] using hcard

/-- The central binomial coefficient is at most one factor `x` per prime at most `x`. -/
theorem choose_le_pow_primeCounting {x k : ℕ} (hx : 0 < x) (hk : k ≤ x) :
    x.choose k ≤ x ^ Nat.primeCounting x := by
  classical
  have hprod :
      (∏ p ∈ Nat.primesLE x, p ^ (x.choose k).factorization p) = x.choose k := by
    rw [Nat.primesLE_eq_filter_range]
    rw [Finset.prod_filter_of_ne]
    · exact Nat.prod_pow_factorization_choose x k hk
    · intro p _ hp
      contrapose! hp
      simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  calc
    x.choose k = ∏ p ∈ Nat.primesLE x, p ^ (x.choose k).factorization p := hprod.symm
    _ ≤ ∏ _ ∈ Nat.primesLE x, x := by
      exact Finset.prod_le_prod' fun _ _ => Nat.pow_factorization_choose_le hx
    _ = x ^ Nat.primeCounting x := by simp

/-- An integer-only estimate used to compare polynomial and exponential growth. -/
theorem cube_le_two_pow (t : ℕ) : (t + 13) ^ 3 ≤ 2 ^ (t + 12) := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    have hstep : (t + 14) ^ 3 ≤ 2 * (t + 13) ^ 3 := by
      have hid : 2 * (t + 13) ^ 3 =
          (t + 14) ^ 3 + t ^ 3 + 36 * t ^ 2 + 426 * t + 1650 := by ring
      rw [hid]
      omega
    calc
      (t + 1 + 13) ^ 3 = (t + 14) ^ 3 := by congr 1
      _ ≤ 2 * (t + 13) ^ 3 := hstep
      _ ≤ 2 * 2 ^ (t + 12) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (t + 1 + 12) := by rw [show t + 1 + 12 = (t + 12) + 1 by omega, pow_succ]; ring

/-- The elementary prime bound in the paper; it has no class-number hypothesis. -/
theorem nth_prime_le_square {n : ℕ} (hn : 14 ≤ n) :
    Nat.nth Nat.Prime (n - 1) ≤ (n - 1) ^ 2 := by
  let m := (n - 1) ^ 2 / 2
  let x := 2 * m
  have hn₁ : 1 ≤ n := by omega
  have hsub : n - 1 + 1 = n := by omega
  have hx_upper : x ≤ (n - 1) ^ 2 := by
    dsimp [x, m]
    omega
  have hx_near : (n - 1) ^ 2 ≤ x + 1 := by
    dsimp [x, m]
    omega
  have hx_lower : n * (n - 2) ≤ x := by
    have hsub₂ : n - 2 + 2 = n := by omega
    nlinarith
  have hx_pos : 2 ≤ x := by nlinarith
  have hcube : (n - 1) ^ 3 ≤ 2 ^ (n - 2) := by
    have h := cube_le_two_pow (n - 14)
    simpa only [show n - 14 + 13 = n - 1 by omega,
      show n - 14 + 12 = n - 2 by omega] using h
  have hcount : n ≤ Nat.primeCounting x := by
    by_contra h
    have hsmall : Nat.primeCounting x ≤ n - 1 := by omega
    have hC : x.choose m ≤ x ^ (n - 1) :=
      (choose_le_pow_primeCounting (by omega) (by dsimp [x]; omega)).trans
        (Nat.pow_le_pow_right (by omega) hsmall)
    have hlow : 2 ^ x ≤ (x + 1) * x.choose m := by
      simpa [x, pow_mul] using Nat.four_pow_le_two_mul_add_one_mul_central_binom m
    have hbound : 2 ^ x ≤ (n - 1) ^ (2 * (n + 1)) := by
      calc
        2 ^ x ≤ (x + 1) * x.choose m := hlow
        _ ≤ x ^ 2 * x ^ (n - 1) := by
          gcongr
          · nlinarith
        _ = x ^ (n + 1) := by rw [← pow_add]; congr 1; omega
        _ ≤ ((n - 1) ^ 2) ^ (n + 1) := Nat.pow_le_pow_left hx_upper _
        _ = (n - 1) ^ (2 * (n + 1)) := by rw [pow_mul]
    have hbound₃ := Nat.pow_le_pow_left hbound 3
    have hupper := Nat.pow_le_pow_left hcube (2 * (n + 1))
    have hpow : 2 ^ (3 * x) ≤ 2 ^ ((n - 2) * (2 * (n + 1))) := by
      calc
        2 ^ (3 * x) = (2 ^ x) ^ 3 := by rw [← pow_mul]; congr 1; ring
        _ ≤ ((n - 1) ^ (2 * (n + 1))) ^ 3 := hbound₃
        _ = ((n - 1) ^ 3) ^ (2 * (n + 1)) := by simp only [← pow_mul]; congr 1; ring
        _ ≤ (2 ^ (n - 2)) ^ (2 * (n + 1)) := hupper
        _ = 2 ^ ((n - 2) * (2 * (n + 1))) := by rw [← pow_mul]
    have he : 3 * x ≤ (n - 2) * (2 * (n + 1)) :=
      (Nat.pow_le_pow_iff_right (by norm_num : 1 < (2 : ℕ))).mp hpow
    have hsub₂ : n - 2 + 2 = n := by omega
    nlinarith
  have hnth : Nat.nth Nat.Prime (n - 1) < x + 1 := by
    apply Nat.nth_lt_of_lt_count
    change n - 1 < Nat.primeCounting x
    omega
  exact (by omega : Nat.nth Nat.Prime (n - 1) ≤ x).trans hx_upper

/-- A reduced form of discriminant `1 - 4*p`, expressed without signed coefficients. -/
structure ReducedFormCertificate (p : ℕ) where
  A : ℕ
  B : ℕ
  C : ℕ
  two_le_A : 2 ≤ A
  B_le_A : B ≤ A
  A_le_C : A ≤ C
  odd_B : Odd B
  discriminant : 4 * A * C + 1 = B ^ 2 + 4 * p

/-- Extract the exact factorization, taking account of truncated natural subtraction. -/
theorem certificate_factorization {p : ℕ} (Q : ReducedFormCertificate p) :
    ∃ k : ℕ, 1 ≤ k ∧ 2 * k = Q.B + 1 ∧ k ^ 2 - k + p = Q.A * Q.C := by
  obtain ⟨t, ht⟩ := Q.odd_B
  refine ⟨t + 1, by omega, ?_, ?_⟩
  · omega
  · have hsub : t + 1 ≤ (t + 1) ^ 2 := by nlinarith
    have hcancel := Nat.sub_add_cancel hsub
    have hd := Q.discriminant
    nlinarith

/-- The small witness lies in the row whenever the prime satisfies the square bound. -/
theorem certificate_composite_in_row {p n : ℕ} (hn : 14 ≤ n)
    (hp : p ≤ (n - 1) ^ 2) (Q : ReducedFormCertificate p) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ ¬ Nat.Prime (k ^ 2 - k + p) := by
  obtain ⟨k, hk₁, hkB, hfac⟩ := certificate_factorization Q
  have hB := Q.B_le_A
  have hA := Q.two_le_A
  have hC := Q.A_le_C
  have hd := Q.discriminant
  have hAA : 3 * Q.A ^ 2 + 1 ≤ 4 * p := by
    nlinarith [Nat.mul_le_mul_left Q.A hC,
      Nat.pow_le_pow_left hB 2]
  have hk₂ : k ≤ n := by
    have hsub : n - 1 + 1 = n := by omega
    by_contra h
    have hnk : n + 1 ≤ k := by omega
    have hAn : 2 * n + 1 ≤ Q.A := by omega
    have hs := Nat.pow_le_pow_left hAn 2
    nlinarith
  refine ⟨k, hk₁, hk₂, ?_⟩
  rw [hfac]
  exact Nat.not_prime_mul (by omega) (by omega)

/-- The not-yet-formalized squarefree case of the classical class-number-one input.

The paper derives this from Heegner--Baker--Stark and reduction of integral binary
quadratic forms. This is a proposition, not an axiom or a proved theorem.
-/
def SquarefreeReducedFormExistence : Prop :=
  ∀ p : ℕ, Nat.Prime p → 41 < p → Squarefree (4 * p - 1) →
    Nonempty (ReducedFormCertificate p)

/-- The nonsquarefree case is elementary and needs no class-number hypothesis. -/
theorem nonsquarefree_certificate {p : ℕ} (hp : 41 < p)
    (hs : ¬ Squarefree (4 * p - 1)) : Nonempty (ReducedFormCertificate p) := by
  classical
  simp only [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨q, hq, d, hd⟩ := hs
  have hdisc : 4 * p = q * q * d + 1 := by omega
  have hq_ne : q ≠ 2 := by
    intro heq
    subst q
    omega
  have hq₃ : 3 ≤ q := by have := hq.two_le; omega
  have hq_odd : Odd q := hq.odd_iff.mpr hq₃
  have hqmod : (q * q) % 4 = 1 := by
    obtain h | h := Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hq_odd)
    · simp [Nat.mul_mod, h]
    · simp [Nat.mul_mod, h]
  have hdmod : d % 4 = 3 := by
    have hm : (q * q * d + 1) % 4 = 0 := by rw [← hdisc]; omega
    rw [Nat.add_mod, Nat.mul_mod, hqmod] at hm
    norm_num at hm
    omega
  let c₀ := (d + 1) / 4
  have hc₀ : 1 ≤ c₀ := by dsimp [c₀]; omega
  have hd₀ : 4 * c₀ = d + 1 := by dsimp [c₀]; omega
  refine ⟨⟨q, q, q * c₀, by omega, le_rfl, ?_, hq_odd, ?_⟩⟩
  · nlinarith
  · calc
      4 * q * (q * c₀) + 1 = q * q * (4 * c₀) + 1 := by ring
      _ = q * q * (d + 1) + 1 := by rw [hd₀]
      _ = q ^ 2 + (q * q * d + 1) := by ring
      _ = q ^ 2 + 4 * p := by rw [← hdisc]

/-- The first excluded prime is exactly 43, proved by a finite kernel computation. -/
theorem nth_prime_thirteen : Nat.nth Nat.Prime 13 = 43 := by
  have hcount : Nat.count Nat.Prime 43 = 13 := by decide
  simpa only [hcount] using Nat.nth_count (by norm_num : Nat.Prime 43)

theorem nth_prime_gt_forty_one {n : ℕ} (hn : 14 ≤ n) :
    41 < Nat.nth Nat.Prime (n - 1) := by
  have hmono := Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega : 13 ≤ n - 1)
  rw [nth_prime_thirteen] at hmono
  change 43 ≤ Nat.nth Nat.Prime (n - 1) at hmono
  omega

/-- The final deduction uses the exact upstream sequence and target conclusion.

The additional hypothesis is deliberately visible: this theorem does not yet
discharge `RepositoryStatement` unconditionally.
-/
theorem conjecture_of_squarefree_reduced_forms
    (hclass : SquarefreeReducedFormExistence) : RepositoryStatement := by
  intro n hn
  have hn₁ : 14 ≤ n := by omega
  let p := Nat.nth Nat.Prime (n - 1)
  have hp : Nat.Prime p := Nat.prime_nth_prime _
  have hp₄₁ : 41 < p := nth_prime_gt_forty_one hn₁
  have hform : Nonempty (ReducedFormCertificate p) := by
    by_cases hs : Squarefree (4 * p - 1)
    · exact hclass p hp hp₄₁ hs
    · exact nonsquarefree_certificate hp₄₁ hs
  obtain ⟨Q⟩ := hform
  obtain ⟨k, hk₁, hk₂, hcomposite⟩ :=
    certificate_composite_in_row hn₁ (nth_prime_le_square hn₁) Q
  exact row_lt_of_composite hk₁ hk₂ hcomposite

/-- This entire branch of the repository statement is proved unconditionally. -/
theorem conjecture_of_nonsquarefree {n : ℕ} (hn : n > 13)
    (hs : ¬ Squarefree (4 * Nat.nth Nat.Prime (n - 1) - 1)) :
    OeisA117531.a n < n := by
  have hn₁ : 14 ≤ n := by omega
  obtain ⟨Q⟩ := nonsquarefree_certificate (nth_prime_gt_forty_one hn₁) hs
  obtain ⟨k, hk₁, hk₂, hcomposite⟩ :=
    certificate_composite_in_row hn₁ (nth_prime_le_square hn₁) Q
  exact row_lt_of_composite hk₁ hk₂ hcomposite

theorem nth_prime_five : Nat.nth Nat.Prime 5 = 13 := by
  have hc : Nat.count Nat.Prime 13 = 5 := by decide
  simpa only [hc] using Nat.nth_count (by norm_num : Nat.Prime 13)

theorem nth_prime_six : Nat.nth Nat.Prime 6 = 17 := by
  have hc : Nat.count Nat.Prime 17 = 6 := by decide
  simpa only [hc] using Nat.nth_count (by norm_num : Nat.Prime 17)

theorem nth_prime_seven : Nat.nth Nat.Prime 7 = 19 := by
  have hc : Nat.count Nat.Prime 19 = 7 := by decide
  simpa only [hc] using Nat.nth_count (by norm_num : Nat.Prime 19)

theorem nth_prime_eight : Nat.nth Nat.Prime 8 = 23 := by
  have hc : Nat.count Nat.Prime 23 = 8 := by decide
  simpa only [hc] using Nat.nth_count (by norm_num : Nat.Prime 23)

theorem nth_prime_nine : Nat.nth Nat.Prime 9 = 29 := by
  have hc : Nat.count Nat.Prime 29 = 9 := by decide
  simpa only [hc] using Nat.nth_count (by norm_num : Nat.Prime 29)

theorem nth_prime_ten : Nat.nth Nat.Prime 10 = 31 := by
  have hc : Nat.count Nat.Prime 31 = 10 := by decide
  simpa only [hc] using Nat.nth_count (by norm_num : Nat.Prime 31)

theorem nth_prime_eleven : Nat.nth Nat.Prime 11 = 37 := by
  have hc : Nat.count Nat.Prime 37 = 11 := by decide
  simpa only [hc] using Nat.nth_count (by norm_num : Nat.Prime 37)

theorem nth_prime_twelve : Nat.nth Nat.Prime 12 = 41 := by
  have hc : Nat.count Nat.Prime 41 = 12 := by decide
  simpa only [hc] using Nat.nth_count (by norm_num : Nat.Prime 41)

/-- Exact finite classification, using the repository's definition and kernel `decide`. -/
theorem small_rows {n : ℕ} (hn₁ : 1 ≤ n) (hn₂ : n ≤ 13) :
    OeisA117531.a n = n ↔ n ∈ ({1, 2, 3, 5, 7, 13} : Finset ℕ) := by
  interval_cases n
  all_goals
    simp only [OeisA117531.a, Nat.reduceSub, Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five,
      Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven,
      nth_prime_five, nth_prime_six, nth_prime_seven, nth_prime_eight,
      nth_prime_nine, nth_prime_ten, nth_prime_eleven, nth_prime_twelve]
    decide

/-- The stronger equality classification, with the same explicit classical input. -/
theorem equality_classification_of_squarefree_reduced_forms
    (hclass : SquarefreeReducedFormExistence) {n : ℕ} (hn : 0 < n) :
    OeisA117531.a n = n ↔ n ∈ ({1, 2, 3, 5, 7, 13} : Finset ℕ) := by
  by_cases hsmall : n ≤ 13
  · exact small_rows (by omega) hsmall
  · have hlt := conjecture_of_squarefree_reduced_forms hclass n (by omega)
    have hne : OeisA117531.a n ≠ n := ne_of_lt hlt
    have hmem : n ∉ ({1, 2, 3, 5, 7, 13} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    simp [hne, hmem]

#print axioms nth_prime_le_square
#print axioms certificate_composite_in_row
#print axioms nonsquarefree_certificate
#print axioms conjecture_of_squarefree_reduced_forms
#print axioms conjecture_of_nonsquarefree
#print axioms small_rows
#print axioms equality_classification_of_squarefree_reduced_forms

/- Inspect only the type of the upstream declaration; never its proof term. -/
run_cmd Lean.Elab.Command.liftTermElabM do
  let upstream ← Lean.getConstInfo ``OeisA117531.conjecture
  let target ← Lean.getConstInfo ``RepositoryStatement
  unless ← Lean.Meta.isDefEq upstream.type target.value! do
    throwError "RepositoryStatement does not match the exact upstream conjecture type"
  Lean.logInfo "Target audit passed: RepositoryStatement is the exact upstream conjecture type."

/- Reject any dependency outside Lean's standard foundational axioms. -/
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``row_lt_of_composite, ``choose_le_pow_primeCounting, ``cube_le_two_pow,
      ``nth_prime_le_square, ``certificate_factorization, ``certificate_composite_in_row,
      ``nonsquarefree_certificate, ``nth_prime_gt_forty_one,
      ``conjecture_of_squarefree_reduced_forms, ``conjecture_of_nonsquarefree,
      ``small_rows, ``equality_classification_of_squarefree_reduced_forms] do
    let axioms ← Lean.collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "Axiom audit passed. The squarefree existence input remains an explicit hypothesis."

#check conjecture_of_squarefree_reduced_forms

end A117531Conjecture
