module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kıraç, "On the asymptotically
   simplicity of periodic eigenvalues and Titchmarsh's formula", arXiv:1407.4994 (v1),
   https://arxiv.org/abs/1407.4994. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1407_4994.EigenfunctionFourier

import Papers.arxiv_1407_4994.EigenfunctionTailSums

/-!
# Perturbation Series Summability and Equations (`arXiv:1407.4994v1`)

This module proves absolute summability of the perturbation series `seriesCoeffA`,
`seriesCoeffB`, and `seriesRemR`, and derives the unified signed-frequency second-order
perturbation equations Eq. (2.5) and repaired Eq. (2.8) together with their periodic
specializations at `N = 2m + 2`, under standard Lean axioms.

## Main declarations

- `summable_seriesCoeffA`, `summable_seriesCoeffB`, `summable_seriesRemR`: absolute summability
  of the perturbation series `a`, `b`, and second-iterate remainder `R`.
- `perturbation_eq_unified`, `perturbation_eq_unified_neg`: unified signed-frequency perturbation
  equations (`N ≠ 0`, `∫₀ᵃ q = 0`).
- `perturbation_eq_pos`, `perturbation_eq_neg_repaired`: periodic mode `N = 2m + 2` equations
  Eq. (2.5) and repaired Eq. (2.8).

## Source correspondence

- `main.tex` (`arXiv:1407.4994v1`): Section 2 (Eq. (2.4), Eq. (2.5),
  Eq. (2.8), Eq. (2.7), Eq. (2.9)).

## Formalization notes

- `perturbation_eq_neg_repaired` proves the repaired `-N` perturbation equation matching
  `seriesRemR a q y lam (-N)` (`-i` exponent in Eq. (2.9)), rather than the literal printed
  `+i` exponent in `seriesRemRPrimeLiteral`.
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate Real Topology

namespace Papers.arxiv_1407_4994

/-! ### Summability and Second-Order Perturbation Equations (Eq. (2.5), Eq. (2.8)) -/

section PerturbationEquations

private lemma norm_innerOn_potential_mul_le_local {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) {y : ℝ → ℂ} (hy : ContinuousOn y (Icc 0 a))
    {B : ℝ} (hB : ∀ x ∈ Icc 0 a, ‖y x‖ ≤ B) (M : ℤ) :
    ‖innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a M)‖ ≤
      B * (a⁻¹ * ∫ x in (0 : ℝ)..a, |q x|) := by
  rw [innerOn_def, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hc : ContinuousOn (fun x ↦ y x * star (halfModeOn a M x)) (uIcc 0 a) := by
    rw [uIcc_of_le ha.le]
    exact hy.mul (continuous_star.comp (continuous_halfModeOn a M)).continuousOn
  have hi : IntervalIntegrable (fun x ↦ (q x : ℂ) * y x * star (halfModeOn a M x)) volume 0 a :=
    ((intervalIntegrable_ofReal_pot hq).mul_continuousOn hc).congr fun _ _ ↦ by ring
  calc a⁻¹ * ‖∫ x in (0 : ℝ)..a, (q x : ℂ) * y x * star (halfModeOn a M x)‖
      ≤ a⁻¹ * ∫ x in (0 : ℝ)..a, ‖(q x : ℂ) * y x * star (halfModeOn a M x)‖ :=
        mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm ha.le)
          (inv_nonneg.mpr ha.le)
    _ ≤ a⁻¹ * ∫ x in (0 : ℝ)..a, |q x| * B := by
        refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ha.le hi.norm
          (hq.abs.mul_const B) fun x hx ↦ ?_) (inv_nonneg.mpr ha.le)
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star,
          norm_halfModeOn, mul_one]
        exact mul_le_mul_of_nonneg_left (hB x hx) (abs_nonneg _)
    _ = B * (a⁻¹ * ∫ x in (0 : ℝ)..a, |q x|) := by rw [intervalIntegral.integral_mul_const]; ring

private lemma summable_seriesCoeff_aux {a : ℝ} (ha : 0 < a) (q : ℝ → ℝ) {N : ℤ} (hN : N ≠ 0)
    {lam c : ℝ} (hc : 0 ≤ c) (hlam : |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ c)
    (hc_bd : 2 * c ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1)) (idx : ℤ → ℤ) :
    Summable (fun m₁ : ℤ ↦ if m₁ ≠ 0 ∧ m₁ ≠ N then
      fourierCoeffQ a q m₁ * fourierCoeffQ a q (idx m₁) / eigDiff a lam (N - 2 * m₁) else 0) := by
  let Q₁ : ℝ := ∫ x in (0 : ℝ)..a, |q x|
  let K : ℝ := (a⁻¹ * Q₁) ^ 2 * (a ^ 2 / Real.pi ^ 2)
  have hQ₁_nn : 0 ≤ Q₁ := intervalIntegral.integral_nonneg ha.le fun _ _ ↦ abs_nonneg _
  have hmaj : Summable (fun m₁ : ℤ ↦ K * (if m₁ ≠ 0 ∧ m₁ ≠ N then
      |(m₁ : ℝ) * ((N : ℝ) - m₁)|⁻¹ else 0)) := (summable_inv_mul_sub hN).mul_left K
  refine Summable.of_norm_bounded hmaj fun m₁ ↦ ?_
  split_ifs with hm
  · have h1 := norm_div_eigDiff_sub_le ha hN hc hlam hc_bd hm.1 hm.2
      (fourierCoeffQ a q m₁ * fourierCoeffQ a q (idx m₁))
    have hmul : ‖fourierCoeffQ a q m₁ * fourierCoeffQ a q (idx m₁)‖ ≤ (a⁻¹ * Q₁) ^ 2 := by
      rw [norm_mul, sq]
      exact mul_le_mul (norm_fourierCoeffQ_le ha q m₁) (norm_fourierCoeffQ_le ha q (idx m₁))
        (norm_nonneg _) (by positivity)
    exact h1.trans <| by
      rw [show K * |(m₁ : ℝ) * ((N : ℝ) - m₁)|⁻¹ =
        (a⁻¹ * Q₁) ^ 2 * (a ^ 2 / Real.pi ^ 2) * |(m₁ : ℝ) * ((N : ℝ) - m₁)|⁻¹ from rfl]
      gcongr
  · simp

/-- Summability of `seriesCoeffA a q lam N`. -/
theorem summable_seriesCoeffA {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ} {N : ℤ} (hN : N ≠ 0)
    {lam c : ℝ} (hc : 0 ≤ c) (hlam : |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ c)
    (hc_bd : 2 * c ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1)) :
    Summable (fun m₁ : ℤ ↦ if m₁ ≠ 0 ∧ m₁ ≠ N then
      fourierCoeffQ a q m₁ * fourierCoeffQ a q (-m₁) / eigDiff a lam (N - 2 * m₁) else 0) :=
  summable_seriesCoeff_aux ha q hN hc hlam hc_bd (-·)

/-- Summability of `seriesCoeffB a q lam N`. -/
theorem summable_seriesCoeffB {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ} {N : ℤ} (hN : N ≠ 0)
    {lam c : ℝ} (hc : 0 ≤ c) (hlam : |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ c)
    (hc_bd : 2 * c ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1)) :
    Summable (fun m₁ : ℤ ↦ if m₁ ≠ 0 ∧ m₁ ≠ N then
      fourierCoeffQ a q m₁ * fourierCoeffQ a q (N - m₁) / eigDiff a lam (N - 2 * m₁) else 0) :=
  summable_seriesCoeff_aux ha q hN hc hlam hc_bd (N - ·)

private noncomputable def pairShiftEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.1, p.1 + p.2)
  invFun q := (q.1, q.2 - q.1)
  left_inv p := Prod.ext rfl (by dsimp; omega)
  right_inv q := Prod.ext rfl (by dsimp; omega)

/-- Absolute summability of the second-iterate remainder series `seriesRemR a q y lam N`. -/
theorem summable_seriesRemR {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) {N : ℤ} (hN : N ≠ 0) {lam c : ℝ} (hc : 0 ≤ c)
    (hlam : |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ c)
    (hc_bd : 2 * c ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1)) {y y' : ℝ → ℂ}
    (hy : IsTwistedHillEigenpairOn a q (lam : ℂ) ((-1 : ℂ) ^ N) y y') :
    Summable (fun p : ℤ × ℤ ↦
      if p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 ≠ N ∧ p.1 + p.2 ≠ N then
        fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 *
            innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a (N - 2 * (p.1 + p.2))) /
          (eigDiff a lam (N - 2 * p.1) * eigDiff a lam (N - 2 * (p.1 + p.2)))
      else 0) := by
  obtain ⟨_, hsol, _, _⟩ := isTwistedHillEigenpairOn_iff.mp hy
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hsol.continuousOn
  let Q₁ : ℝ := ∫ x in (0 : ℝ)..a, |q x|
  have hQ₁_nn : 0 ≤ Q₁ := intervalIntegral.integral_nonneg ha.le fun _ _ ↦ abs_nonneg _
  have hB_nn : 0 ≤ B := (norm_nonneg (y 0)).trans (hB 0 (left_mem_Icc.mpr ha.le))
  let K : ℝ := (a⁻¹ * Q₁) ^ 2 * (B * (a⁻¹ * Q₁)) * (a ^ 2 / Real.pi ^ 2) ^ 2
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  have hinv := summable_inv_mul_sub hN
  have hprod : Summable (fun q : ℤ × ℤ ↦
      (if q.1 ≠ 0 ∧ q.1 ≠ N then |(q.1 : ℝ) * ((N : ℝ) - q.1)|⁻¹ else 0) *
        (if q.2 ≠ 0 ∧ q.2 ≠ N then |(q.2 : ℝ) * ((N : ℝ) - q.2)|⁻¹ else 0)) :=
    hinv.mul_of_nonneg hinv (fun _ ↦ by simp only [Pi.zero_apply]; split_ifs <;> positivity)
      (fun _ ↦ by simp only [Pi.zero_apply]; split_ifs <;> positivity)
  have hmaj : Summable (fun p : ℤ × ℤ ↦ K *
      ((if p.1 ≠ 0 ∧ p.1 ≠ N then |(p.1 : ℝ) * ((N : ℝ) - p.1)|⁻¹ else 0) *
        (if p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ N then
          |((p.1 + p.2 : ℤ) : ℝ) * ((N : ℝ) - ((p.1 + p.2 : ℤ) : ℝ))|⁻¹ else 0))) := by
    have hcomp : (fun p : ℤ × ℤ ↦ K * ((if p.1 ≠ 0 ∧ p.1 ≠ N then
          |(p.1 : ℝ) * ((N : ℝ) - p.1)|⁻¹ else 0) * (if p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ N then
          |((p.1 + p.2 : ℤ) : ℝ) * ((N : ℝ) - ((p.1 + p.2 : ℤ) : ℝ))|⁻¹ else 0))) =
        (fun q : ℤ × ℤ ↦ K * ((if q.1 ≠ 0 ∧ q.1 ≠ N then
          |(q.1 : ℝ) * ((N : ℝ) - q.1)|⁻¹ else 0) * (if q.2 ≠ 0 ∧ q.2 ≠ N then
          |(q.2 : ℝ) * ((N : ℝ) - q.2)|⁻¹ else 0))) ∘ pairShiftEquiv := by
      ext p; dsimp [pairShiftEquiv]
    rw [hcomp]; exact pairShiftEquiv.summable_iff.mpr (hprod.mul_left K)
  refine Summable.of_norm_bounded hmaj fun p ↦ ?_
  by_cases hp : p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 ≠ N ∧ p.1 + p.2 ≠ N
  · have h1 := norm_div_eigDiff_sub_le ha hN hc hlam hc_bd hp.1 hp.2.2.2.1
      (fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2)
    have h2 := norm_div_eigDiff_sub_le ha hN hc hlam hc_bd hp.2.2.1 hp.2.2.2.2
      (innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a (N - 2 * (p.1 + p.2))))
    have hnum1 : ‖fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2‖ ≤ (a⁻¹ * Q₁) ^ 2 := by
      rw [norm_mul, sq]
      exact mul_le_mul (norm_fourierCoeffQ_le ha q p.1) (norm_fourierCoeffQ_le ha q p.2)
        (norm_nonneg _) (by positivity)
    have hnum2 : ‖innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a (N - 2 * (p.1 + p.2)))‖ ≤
        B * (a⁻¹ * Q₁) :=
      norm_innerOn_potential_mul_le_local ha hq hsol.continuousOn hB (N - 2 * (p.1 + p.2))
    have h1' : ‖fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 / eigDiff a lam (N - 2 * p.1)‖ ≤
        (a⁻¹ * Q₁) ^ 2 * (a ^ 2 / Real.pi ^ 2) * |(p.1 : ℝ) * ((N : ℝ) - p.1)|⁻¹ :=
      h1.trans (by gcongr)
    have h2' : ‖innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a (N - 2 * (p.1 + p.2))) /
          eigDiff a lam (N - 2 * (p.1 + p.2))‖ ≤ (B * (a⁻¹ * Q₁)) * (a ^ 2 / Real.pi ^ 2) *
          |((p.1 + p.2 : ℤ) : ℝ) * ((N : ℝ) - ((p.1 + p.2 : ℤ) : ℝ))|⁻¹ :=
      h2.trans (by gcongr)
    simp only [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2, ne_eq, not_false_eq_true,
      and_self, ↓reduceIte]
    rw [show fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 *
          innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a (N - 2 * (p.1 + p.2))) /
          (eigDiff a lam (N - 2 * p.1) * eigDiff a lam (N - 2 * (p.1 + p.2))) =
        (fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 / eigDiff a lam (N - 2 * p.1)) *
          (innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a (N - 2 * (p.1 + p.2))) /
            eigDiff a lam (N - 2 * (p.1 + p.2))) by ring, norm_mul]
    exact (mul_le_mul h1' h2' (norm_nonneg _) (by positivity)).trans_eq (by dsimp [K]; ring)
  · simp only [hp, ↓reduceIte, norm_zero]
    exact mul_nonneg hK_nn (mul_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity))

/-- Unified second-order perturbation equation (Eq. (2.5) for `+N`, repaired Eq. (2.8)
for `-N`) valid for any signed frequency `N : ℤ` (`N ≠ 0`) when `∫₀ᵃ q = 0`. -/
theorem perturbation_eq_unified {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0)
    {N : ℤ} (hN : N ≠ 0) {lam c : ℝ} (hc : 0 ≤ c)
    (hlam : |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ c)
    (hc_bd : 2 * c ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1)) {y y' : ℝ → ℂ}
    (hy : IsTwistedHillEigenpairOn a q (lam : ℂ) ((-1 : ℂ) ^ N) y y') :
    (eigDiff a lam N - seriesCoeffA a q lam N) * eigenCoeff a y N 0 =
      (fourierCoeffQ a q N + seriesCoeffB a q lam N) * eigenCoeff a y N N +
        seriesRemR a q y lam N := by
  let Q₁ : ℝ := ∫ x in (0 : ℝ)..a, |q x|
  have hQ₁_nn : 0 ≤ Q₁ := intervalIntegral.integral_nonneg ha.le fun _ _ ↦ abs_nonneg _
  have hc0 : fourierCoeffQ a q 0 = 0 := fourierCoeffQ_zero_of_integral_zero q hq0
  have hm1_0 : eigDiff a lam N * eigenCoeff a y N 0 =
      innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a N) := by
    simpa [mul_zero, sub_zero] using eigDiff_mul_eigenCoeff ha hq N lam hy 0
  have hm2_0 := innerOn_potential_mul_eq_tsum ha hq N lam hy 0
  simp only [zero_add, mul_zero, sub_zero] at hm2_0
  have hm4_has := hasSum_ite_sub_hasSum hm2_0 N
  have hm4_eq : (fun m₁ : ℤ ↦ if m₁ = N then (0 : ℂ) else
      fourierCoeffQ a q m₁ * eigenCoeff a y N m₁) = fun m₁ : ℤ ↦
      if m₁ ≠ 0 ∧ m₁ ≠ N then fourierCoeffQ a q m₁ * eigenCoeff a y N m₁ else 0 := by
    ext m₁; by_cases h0 : m₁ = 0 <;> by_cases hN' : m₁ = N <;> simp [h0, hN', hc0]
  rw [hm4_eq, ← hm1_0] at hm4_has
  let T : ℤ × ℤ → ℂ := fun p ↦ if p.1 ≠ 0 ∧ p.1 ≠ N then
    fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 * eigenCoeff a y N (p.1 + p.2) /
      eigDiff a lam (N - 2 * p.1) else 0
  have hT_norm_sum : Summable (fun p : ℤ × ℤ ↦ ‖T p‖) := by
    let g1 : ℤ → ℝ := fun m₁ ↦ if m₁ ≠ 0 ∧ m₁ ≠ N then
      (a⁻¹ * Q₁) ^ 2 * (a ^ 2 / Real.pi ^ 2) * |(m₁ : ℝ) * ((N : ℝ) - m₁)|⁻¹ else 0
    have hg1_sum : Summable g1 :=
      ((summable_inv_mul_sub hN).mul_left ((a⁻¹ * Q₁) ^ 2 * (a ^ 2 / Real.pi ^ 2))).congr
        fun m₁ ↦ by dsimp only [g1]; split_ifs <;> ring
    have hprod := hg1_sum.mul_of_nonneg (summable_norm_eigenCoeff ha hq N lam hy)
      (fun _ ↦ by simp only [Pi.zero_apply, g1]; split_ifs <;> positivity)
      (fun _ ↦ by simp only [Pi.zero_apply]; exact norm_nonneg _)
    have hmaj : Summable (fun p : ℤ × ℤ ↦ g1 p.1 * ‖eigenCoeff a y N (p.1 + p.2)‖) := by
      have hcomp : (fun p : ℤ × ℤ ↦ g1 p.1 * ‖eigenCoeff a y N (p.1 + p.2)‖) =
          (fun q : ℤ × ℤ ↦ g1 q.1 * ‖eigenCoeff a y N q.2‖) ∘ pairShiftEquiv := by
        ext p; dsimp [pairShiftEquiv]
      rw [hcomp]; exact pairShiftEquiv.summable_iff.mpr hprod
    refine hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
    dsimp only [T]
    split_ifs with hp
    · have h1 := norm_div_eigDiff_sub_le ha hN hc hlam hc_bd hp.1 hp.2
        (fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 * eigenCoeff a y N (p.1 + p.2))
      have hnum : ‖fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 * eigenCoeff a y N (p.1 + p.2)‖ ≤
          (a⁻¹ * Q₁) ^ 2 * ‖eigenCoeff a y N (p.1 + p.2)‖ := by
        rw [norm_mul, norm_mul, sq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (norm_fourierCoeffQ_le ha q p.1)
          (norm_fourierCoeffQ_le ha q p.2) (norm_nonneg _) (by positivity)) (norm_nonneg _)
      exact h1.trans <| by
        rw [show g1 p.1 * ‖eigenCoeff a y N (p.1 + p.2)‖ =
          ((a⁻¹ * Q₁) ^ 2 * ‖eigenCoeff a y N (p.1 + p.2)‖) * (a ^ 2 / Real.pi ^ 2) *
            |(p.1 : ℝ) * ((N : ℝ) - p.1)|⁻¹ by dsimp [g1]; simp [hp]; ring]
        gcongr
    · simp only [norm_zero]
      exact mul_nonneg (by dsimp [g1]; split_ifs <;> positivity) (norm_nonneg _)
  have hT_sum : Summable T := Summable.of_norm hT_norm_sum
  have hT_row : ∀ m₁ : ℤ, ∑' m₂ : ℤ, T (m₁, m₂) =
      if m₁ ≠ 0 ∧ m₁ ≠ N then fourierCoeffQ a q m₁ * eigenCoeff a y N m₁ else 0 := fun m₁ ↦ by
    by_cases hm : m₁ ≠ 0 ∧ m₁ ≠ N
    · have hm1 := eigDiff_mul_eigenCoeff ha hq N lam hy m₁
      have hne := eigDiff_sub_ne_zero ha hN hc hlam hc_bd hm.1 hm.2
      have hc_eq : eigenCoeff a y N m₁ =
          innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a (N - 2 * m₁)) /
            eigDiff a lam (N - 2 * m₁) := by rw [← hm1, mul_div_cancel_left₀ _ hne]
      have hm2 := (innerOn_potential_mul_eq_tsum ha hq N lam hy m₁).mul_left
        (fourierCoeffQ a q m₁ / eigDiff a lam (N - 2 * m₁))
      rw [show (fun m₂ : ℤ ↦ T (m₁, m₂)) = fun m₂ : ℤ ↦
        (fourierCoeffQ a q m₁ / eigDiff a lam (N - 2 * m₁)) *
          (fourierCoeffQ a q m₂ * eigenCoeff a y N (m₁ + m₂)) by
        ext m₂; simp [T, hm]; ring, hm2.tsum_eq, hc_eq]
      simp [hm]; ring
    · simp [T, hm]
  have hT_lhs : ∑' p : ℤ × ℤ, T p =
      eigDiff a lam N * eigenCoeff a y N 0 - fourierCoeffQ a q N * eigenCoeff a y N N := by
    rw [hT_sum.tsum_prod]; simp_rw [hT_row]; exact hm4_has.tsum_eq
  let A2 : ℤ × ℤ → ℂ := fun p ↦ if p.1 ≠ 0 ∧ p.1 ≠ N ∧ p.1 + p.2 = 0 then T p else 0
  let B2 : ℤ × ℤ → ℂ := fun p ↦ if p.1 ≠ 0 ∧ p.1 ≠ N ∧ p.1 + p.2 = N then T p else 0
  let R2 : ℤ × ℤ → ℂ :=
    fun p ↦ if p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 ≠ N ∧ p.1 + p.2 ≠ N then T p else 0
  have hsplit_T : T = fun p ↦ A2 p + B2 p + R2 p := by
    ext p; dsimp only [T, A2, B2, R2]
    by_cases hp1 : p.1 ≠ 0 ∧ p.1 ≠ N
    · by_cases hs0 : p.1 + p.2 = 0
      · simp [hp1, hs0, hN.symm]
      · by_cases hsN : p.1 + p.2 = N
        · simp [hp1, hsN, hN]
        · by_cases hp2 : p.2 = 0
          · simp [hp1, hp2, hc0]
          · simp [hp1, hs0, hsN, hp2]
    · simp [hp1]
  have hA2_sum : Summable A2 :=
    hT_norm_sum.of_norm_bounded fun p ↦ by dsimp [A2]; split_ifs <;> simp [norm_nonneg]
  have hB2_sum : Summable B2 :=
    hT_norm_sum.of_norm_bounded fun p ↦ by dsimp [B2]; split_ifs <;> simp [norm_nonneg]
  have hR2_sum : Summable R2 :=
    hT_norm_sum.of_norm_bounded fun p ↦ by dsimp [R2]; split_ifs <;> simp [norm_nonneg]
  have hA2_tsum : ∑' p : ℤ × ℤ, A2 p = seriesCoeffA a q lam N * eigenCoeff a y N 0 := by
    have hinj : Function.Injective (fun m₁ : ℤ ↦ (m₁, -m₁)) := fun _ _ h ↦ (Prod.ext_iff.mp h).1
    have hzero : ∀ p ∉ Set.range (fun m₁ : ℤ ↦ (m₁, -m₁)), A2 p = 0 := fun p hp ↦ by
      have hne : p.1 + p.2 ≠ 0 := fun heq ↦ hp ⟨p.1, Prod.ext rfl (by dsimp; omega)⟩
      dsimp [A2]; split_ifs with h <;> [exact absurd h.2.2 hne; rfl]
    rw [← hinj.tsum_eq (Function.support_subset_iff'.mpr hzero), seriesCoeffA_def,
      ← (summable_seriesCoeffA ha hN hc hlam hc_bd).tsum_mul_right]
    refine tsum_congr fun m₁ ↦ ?_
    simp only [A2, T, add_neg_cancel, and_true]; split_ifs <;> ring
  have hB2_tsum : ∑' p : ℤ × ℤ, B2 p = seriesCoeffB a q lam N * eigenCoeff a y N N := by
    have hinj : Function.Injective (fun m₁ : ℤ ↦ (m₁, N - m₁)) := fun _ _ h ↦ (Prod.ext_iff.mp h).1
    have hzero : ∀ p ∉ Set.range (fun m₁ : ℤ ↦ (m₁, N - m₁)), B2 p = 0 := fun p hp ↦ by
      have hne : p.1 + p.2 ≠ N := fun heq ↦ hp ⟨p.1, Prod.ext rfl (by dsimp; omega)⟩
      dsimp [B2]; split_ifs with h <;> [exact absurd h.2.2 hne; rfl]
    rw [← hinj.tsum_eq (Function.support_subset_iff'.mpr hzero), seriesCoeffB_def,
      ← (summable_seriesCoeffB ha hN hc hlam hc_bd).tsum_mul_right]
    refine tsum_congr fun m₁ ↦ ?_
    simp only [B2, T, add_sub_cancel, and_true]; split_ifs <;> ring
  have hR2_tsum : ∑' p : ℤ × ℤ, R2 p = seriesRemR a q y lam N := by
    rw [seriesRemR_def]
    refine tsum_congr fun p ↦ ?_
    dsimp only [R2, T]
    split_ifs with hp hp1
    · have hm1 := eigDiff_mul_eigenCoeff ha hq N lam hy (p.1 + p.2)
      have hne := eigDiff_sub_ne_zero ha hN hc hlam hc_bd hp.2.2.1 hp.2.2.2.2
      rw [show eigenCoeff a y N (p.1 + p.2) =
        innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a (N - 2 * (p.1 + p.2))) /
          eigDiff a lam (N - 2 * (p.1 + p.2)) by rw [← hm1, mul_div_cancel_left₀ _ hne] ]
      ring
    · exact absurd ⟨hp.1, hp.2.2.2.1⟩ hp1
    · rfl
  have hT_rhs : ∑' p : ℤ × ℤ, T p = seriesCoeffA a q lam N * eigenCoeff a y N 0 +
      seriesCoeffB a q lam N * eigenCoeff a y N N + seriesRemR a q y lam N := by
    conv_lhs => rw [hsplit_T]
    rw [Summable.tsum_add (hA2_sum.add hB2_sum) hR2_sum, Summable.tsum_add hA2_sum hB2_sum,
      hA2_tsum, hB2_tsum, hR2_tsum]
  linear_combination hT_rhs - hT_lhs

/-- Unified `-N` perturbation equation (repaired Eq. (2.8)) for any `N : ℤ` (`N ≠ 0`) when
`∫₀ᵃ q = 0`. -/
theorem perturbation_eq_unified_neg {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0)
    {N : ℤ} (hN : N ≠ 0) {lam c : ℝ} (hc : 0 ≤ c)
    (hlam : |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ c)
    (hc_bd : 2 * c ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1)) {y y' : ℝ → ℂ}
    (hy : IsTwistedHillEigenpairOn a q (lam : ℂ) ((-1 : ℂ) ^ N) y y') :
    (eigDiff a lam N - seriesCoeffA a q lam N) * eigenCoeff a y N N =
      (fourierCoeffQ a q (-N) + seriesCoeffB a q lam (-N)) * eigenCoeff a y N 0 +
        seriesRemR a q y lam (-N) := by
  have hy_neg : IsTwistedHillEigenpairOn a q (lam : ℂ) ((-1 : ℂ) ^ (-N)) y y' := by
    rwa [show (-1 : ℂ) ^ (-N) = (-1 : ℂ) ^ N by
      simpa [show N - 2 * N = -N by ring] using neg_one_zpow_sub_two_mul N N]
  have hlam' : |lam - (((-N : ℤ) : ℝ) * Real.pi / a) ^ 2| ≤ c := by
    simpa [Int.cast_neg, neg_mul, neg_div, neg_sq] using hlam
  have hc_bd' : 2 * c ≤ (Real.pi / a) ^ 2 * (((-N).natAbs : ℝ) - 1) := by
    simpa [Int.natAbs_neg] using hc_bd
  have h := perturbation_eq_unified ha hq hq0 (neg_ne_zero.mpr hN) hc hlam' hc_bd' hy_neg
  rwa [eigDiff_neg, seriesCoeffA_neg, eigenCoeff_neg_zero, eigenCoeff_neg_self] at h

private lemma neg_one_zpow_two_mul_add_two (m : ℕ) : (-1 : ℂ) ^ (2 * m + 2 : ℤ) = 1 := by
  rw [show (2 * m + 2 : ℤ) = ((2 * (m + 1) : ℕ) : ℤ) by omega, zpow_natCast, pow_mul]
  norm_num

/-- Second-order perturbation equation Eq. (2.5) for periodic mode `N = 2m + 2`. -/
theorem perturbation_eq_pos {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0)
    (m : ℕ) {lam c : ℝ} (hc : 0 ≤ c)
    (hlam : |lam - (((2 * m + 2 : ℕ) : ℝ) * Real.pi / a) ^ 2| ≤ c)
    (hc_bd : 2 * c ≤ (Real.pi / a) ^ 2 * (2 * (m : ℝ) + 1)) {y y' : ℝ → ℂ}
    (hy : IsTwistedHillEigenpairOn a q (lam : ℂ) 1 y y') :
    (eigDiff a lam (2 * m + 2 : ℤ) - seriesCoeffA a q lam (2 * m + 2 : ℤ)) *
        eigenCoeff a y (2 * m + 2 : ℤ) 0 =
      (fourierCoeffQ a q (2 * m + 2 : ℤ) + seriesCoeffB a q lam (2 * m + 2 : ℤ)) *
          eigenCoeff a y (2 * m + 2 : ℤ) (2 * m + 2 : ℤ) +
        seriesRemR a q y lam (2 * m + 2 : ℤ) := by
  have hy' : IsTwistedHillEigenpairOn a q (lam : ℂ) ((-1 : ℂ) ^ (2 * m + 2 : ℤ)) y y' := by
    simpa [neg_one_zpow_two_mul_add_two m] using hy
  have hc_bd' : 2 * c ≤ (Real.pi / a) ^ 2 * (((2 * m + 2 : ℤ).natAbs : ℝ) - 1) := by
    have hna : ((2 * m + 2 : ℤ).natAbs : ℝ) = 2 * (m : ℝ) + 2 := by
      rw [show (2 * m + 2 : ℤ).natAbs = 2 * m + 2 from rfl]; push_cast; ring
    simpa [hna, show (2 : ℝ) * m + 2 - 1 = 2 * m + 1 by ring] using hc_bd
  exact perturbation_eq_unified ha hq hq0 (by omega) hc (by simpa using hlam) hc_bd' hy'

/-- Repaired `-N` perturbation equation Eq. (2.8) for periodic mode `N = 2m + 2`. -/
theorem perturbation_eq_neg_repaired {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0)
    (m : ℕ) {lam c : ℝ} (hc : 0 ≤ c)
    (hlam : |lam - (((2 * m + 2 : ℕ) : ℝ) * Real.pi / a) ^ 2| ≤ c)
    (hc_bd : 2 * c ≤ (Real.pi / a) ^ 2 * (2 * (m : ℝ) + 1)) {y y' : ℝ → ℂ}
    (hy : IsTwistedHillEigenpairOn a q (lam : ℂ) 1 y y') :
    (eigDiff a lam (2 * m + 2 : ℤ) - seriesCoeffA a q lam (2 * m + 2 : ℤ)) *
        eigenCoeff a y (2 * m + 2 : ℤ) (2 * m + 2 : ℤ) =
      (fourierCoeffQ a q (-(2 * m + 2 : ℤ)) + seriesCoeffB a q lam (-(2 * m + 2 : ℤ))) *
          eigenCoeff a y (2 * m + 2 : ℤ) 0 +
        seriesRemR a q y lam (-(2 * m + 2 : ℤ)) := by
  have hy' : IsTwistedHillEigenpairOn a q (lam : ℂ) ((-1 : ℂ) ^ (2 * m + 2 : ℤ)) y y' := by
    simpa [neg_one_zpow_two_mul_add_two m] using hy
  have hc_bd' : 2 * c ≤ (Real.pi / a) ^ 2 * (((2 * m + 2 : ℤ).natAbs : ℝ) - 1) := by
    have hna : ((2 * m + 2 : ℤ).natAbs : ℝ) = 2 * (m : ℝ) + 2 := by
      rw [show (2 * m + 2 : ℤ).natAbs = 2 * m + 2 from rfl]; push_cast; ring
    simpa [hna, show (2 : ℝ) * m + 2 - 1 = 2 * m + 1 by ring] using hc_bd
  exact perturbation_eq_unified_neg ha hq hq0 (by omega) hc (by simpa using hlam) hc_bd' hy'

end PerturbationEquations

end Papers.arxiv_1407_4994
