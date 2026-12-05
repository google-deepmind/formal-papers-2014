module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Van Tien Nguyen, "Numerical analysis of the rescaling method for parabolic problems with blow-up
in finite time", arXiv:1403.7547 (Phys. D: Nonlinear Phenomena 339, 2016, pp. 49-62, DOI:
10.1016/j.physd.2016.09.002), https://arxiv.org/abs/1403.7547. Original paper copyright (c) 2014
Van Tien Nguyen, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1403_7547.DirichletHeatVolterra

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Periodic Extensions, Gradient Smoothing, and 1D Dirichlet Duhamel Formula
(`arXiv:1403.7547`, Appendix A)

This module builds on `DirichletHeatVolterra` to provide the periodic-extension convolution
bridges, gradient smoothing estimates, and 1D Dirichlet Duhamel formula used in
`DuhamelSpatialDeriv` and `ParabolicRegularity`:

1. `oddPeriodicExt`, `evenPeriodicExt`, `dirichletHeatSemigroup_eq_heatKernel_conv`, and
   `neumannHeatSemigroup`: $4a$-periodic odd and even extensions bridging the Dirichlet and Neumann
   interval semigroups with whole-line convolution against `TauCeti.heatKernel`.
2. `dirichletHeatSemigroupGrad`, `dirichletHeatSemigroupGrad_sup_le`,
   `dirichletHeatSemigroup_deriv_eq_grad`, `deriv_dirichletHeatSemigroup_eq_neumann`,
   `abs_deriv_dirichletHeatSemigroup_le_of_deriv`, `iteratedDeriv_two_dirichletHeatSemigroup_eq`,
   and `deriv_dirichletHeatSemigroup_le`: the gradient smoothing bound
   $\|e^{t \Delta} \partial_x \varphi\|_{L^\infty} \le (C' / \sqrt{t}) \|\varphi\|_{L^\infty}$
   (`\eqref{eq:rePa}`) and integration-by-parts identities.
3. `duhamel_formula_of_dirichlet`: classical 1D Dirichlet Duhamel representation on
   $(-a, a) \times [0, T_0]$.

## Main declarations

* `Papers.«arxiv-1403.7547».oddPeriodicExt`, `Papers.«arxiv-1403.7547».evenPeriodicExt`,
  `Papers.«arxiv-1403.7547».dirichletHeatSemigroup_eq_heatKernel_conv`,
  `Papers.«arxiv-1403.7547».neumannHeatSemigroup`: $4a$-periodic extensions, whole-line heat-kernel
  convolution identities, and Neumann $L^\infty$ contraction.
* `Papers.«arxiv-1403.7547».dirichletHeatSemigroupGrad`,
  `Papers.«arxiv-1403.7547».dirichletHeatSemigroupGrad_sup_le`,
  `Papers.«arxiv-1403.7547».dirichletHeatSemigroup_deriv_eq_grad`,
  `Papers.«arxiv-1403.7547».deriv_dirichletHeatSemigroup_eq_neumann`,
  `Papers.«arxiv-1403.7547».abs_deriv_dirichletHeatSemigroup_le_of_deriv`,
  `Papers.«arxiv-1403.7547».iteratedDeriv_two_dirichletHeatSemigroup_eq`,
  `Papers.«arxiv-1403.7547».deriv_dirichletHeatSemigroup_le`: Dirichlet gradient heat-semigroup
  operator, $O(t^{-1/2})$ gradient smoothing (`\eqref{eq:rePa}`), and integration-by-parts laws.
* `Papers.«arxiv-1403.7547».duhamel_formula_of_dirichlet`: 1D Dirichlet Duhamel formula.

## Source correspondence

* `Num14.tex`:
  * Appendix A, Proposition A.1 `\label{prop:reg}`, Eq. (64) (`\label{eq:rePa}`, lines 1050–1109).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1403_7547

open Filter MeasureTheory ProbabilityTheory Real Set Topology

section PeriodicExtensionsAndGrad

open scoped Convolution

private lemma exists_abs_bound_Icc {a : ℝ} {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc (-a) a)) :
    ∃ M : ℝ, ∀ y ∈ Set.Icc (-a) a, |φ y| ≤ M :=
  let ⟨M, hM⟩ := (isCompact_Icc (a := -a) (b := a)).exists_bound_of_continuousOn hφ
  ⟨M, fun y hy ↦ Real.norm_eq_abs _ ▸ hM y hy⟩
private lemma intervalIntegral_congr_Ioo {c d : ℝ} (hcd : c ≤ d) {f g : ℝ → ℝ}
    (h : ∀ y ∈ Set.Ioo c d, f y = g y) : ∫ y in c..d, f y = ∫ y in c..d, g y := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬ (x ≠ d)} = 0)] with y hd hy
  rw [uIoc_of_le hcd] at hy; exact h y ⟨hy.1, lt_of_le_of_ne hy.2 hd⟩

/-! ### Semigroup linearity and odd/even $4a$-periodic extensions -/

theorem dirichletHeatSemigroup_def : dirichletHeatSemigroup = fun a t φ x ↦ if 0 < t then
    ∫ y in (-a)..a, ProbabilityTheory.dirichlet1DKernel a (2 * t) x y * φ y else φ x := rfl
theorem dirichletHeatSemigroup_add {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) {φ ψ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc (-a) a)) (hψ : ContinuousOn ψ (Set.Icc (-a) a)) (x : ℝ) :
    dirichletHeatSemigroup a t (fun y ↦ φ y + ψ y) x =
      dirichletHeatSemigroup a t φ x + dirichletHeatSemigroup a t ψ x := by
  rw [dirichletHeatSemigroup_def]; rcases eq_or_lt_of_le ht with rfl | ht_pos; · simp
  have hi {ξ : ℝ → ℝ} (hξ : ContinuousOn ξ (Set.Icc (-a) a)) : IntervalIntegrable
      (fun y ↦ ProbabilityTheory.dirichlet1DKernel a (2 * t) x y * ξ y) volume (-a) a :=
    (((ProbabilityTheory.continuousOn_dirichlet1DKernel ha).comp
      ((continuousOn_const (c := 2 * t)).prodMk
        ((continuousOn_const (c := x)).prodMk continuousOn_id))
      fun _ _ ↦ ⟨Set.mem_Ioi.mpr (by positivity), trivial, trivial⟩).mul
      hξ).intervalIntegrable_of_Icc (by linarith)
  simp only [ht_pos, ↓reduceIte]; rw [← intervalIntegral.integral_add (hi hφ) (hi hψ)]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring
theorem dirichletHeatSemigroup_sub {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) {φ ψ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc (-a) a)) (hψ : ContinuousOn ψ (Set.Icc (-a) a)) (x : ℝ) :
    dirichletHeatSemigroup a t (fun y ↦ φ y - ψ y) x =
      dirichletHeatSemigroup a t φ x - dirichletHeatSemigroup a t ψ x := by
  have hneg : dirichletHeatSemigroup a t (-ψ) x = -dirichletHeatSemigroup a t ψ x := by
    simp only [dirichletHeatSemigroup_def]
    split_ifs <;> simp [mul_neg, intervalIntegral.integral_neg]
  simpa [sub_eq_add_neg, hneg] using dirichletHeatSemigroup_add ha ht hφ hψ.neg x
theorem dirichletHeatSemigroup_congr_Ioo {a t : ℝ} (ha : 0 < a) (ht : 0 < t) {φ ψ : ℝ → ℝ}
    (heq : ∀ y ∈ Set.Ioo (-a) a, φ y = ψ y) (x : ℝ) :
    dirichletHeatSemigroup a t φ x = dirichletHeatSemigroup a t ψ x := by
  rw [dirichletHeatSemigroup_def]; dsimp only; simp only [ht, ↓reduceIte]
  exact intervalIntegral_congr_Ioo (by linarith) fun y hy ↦ by rw [heq y hy]

/-- Odd $4a$-periodic extension of $\varphi : [-a, a] \to \mathbb{R}$ ($0$ for $a \le 0$). -/
def oddPeriodicExt (a : ℝ) (φ : ℝ → ℝ) (y : ℝ) : ℝ := if 0 < a then
    let z := y - 4 * a * (⌊(y + a) / (4 * a)⌋ : ℝ); if z ≤ a then φ z else -φ (2 * a - z) else 0
/-- Even $4a$-periodic extension of $\varphi : [-a, a] \to \mathbb{R}$ ($0$ for $a \le 0$). -/
def evenPeriodicExt (a : ℝ) (φ : ℝ → ℝ) (y : ℝ) : ℝ := if 0 < a then
    let z := y - 4 * a * (⌊(y + a) / (4 * a)⌋ : ℝ); if z ≤ a then φ z else φ (2 * a - z) else 0
/-- Neumann heat semigroup $(e_N^{t\Delta}\varphi)(x)$ on $(-a, a)$. -/
def neumannHeatSemigroup (a t : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ := if 0 < t then
    ∫ y in (-a)..a, (ProbabilityTheory.periodicGauss1D a (2 * t) (x - y) +
      ProbabilityTheory.periodicGauss1D a (2 * t) (x + y + 2 * a)) * φ y else φ x
/-- Gradient Dirichlet heat-semigroup operator $\partial_x(K_t \star \varphi_{\mathrm{even}})$. -/
def dirichletHeatSemigroupGrad (a t : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (fun z ↦ (TauCeti.heatKernel t ⋆ evenPeriodicExt a φ) z) x
theorem oddPeriodicExt_def : oddPeriodicExt = fun a φ y ↦ if 0 < a then let z := y - 4 * a *
    (⌊(y + a) / (4 * a)⌋ : ℝ); if z ≤ a then φ z else -φ (2 * a - z) else 0 := rfl
theorem evenPeriodicExt_def : evenPeriodicExt = fun a φ y ↦ if 0 < a then let z := y - 4 * a *
    (⌊(y + a) / (4 * a)⌋ : ℝ); if z ≤ a then φ z else φ (2 * a - z) else 0 := rfl
theorem neumannHeatSemigroup_def : neumannHeatSemigroup = fun a t φ x ↦ if 0 < t then
    ∫ y in (-a)..a, (ProbabilityTheory.periodicGauss1D a (2 * t) (x - y) +
      ProbabilityTheory.periodicGauss1D a (2 * t) (x + y + 2 * a)) * φ y else φ x := rfl
theorem dirichletHeatSemigroupGrad_def : dirichletHeatSemigroupGrad = fun a t φ x ↦
    deriv (fun z ↦ (TauCeti.heatKernel t ⋆ evenPeriodicExt a φ) z) x := rfl

private def signedPeriodicExt (sgn a : ℝ) (φ : ℝ → ℝ) (y : ℝ) : ℝ := if 0 < a then
    let z := y - 4 * a * (⌊(y + a) / (4 * a)⌋ : ℝ); if z ≤ a then φ z else sgn * φ (2 * a - z)
  else 0
private lemma oddPeriodicExt_eq_signed (a : ℝ) (φ : ℝ → ℝ) :
    oddPeriodicExt a φ = signedPeriodicExt (-1) a φ := by
  ext y; dsimp [oddPeriodicExt, signedPeriodicExt]; split_ifs <;> ring
private lemma evenPeriodicExt_eq_signed (a : ℝ) (φ : ℝ → ℝ) :
    evenPeriodicExt a φ = signedPeriodicExt 1 a φ := by
  ext y; dsimp [evenPeriodicExt, signedPeriodicExt]; split_ifs <;> ring
private lemma wrap4a_mem_Ico {a : ℝ} (ha : 0 < a) (y : ℝ) :
    y - 4 * a * (⌊(y + a) / (4 * a)⌋ : ℝ) ∈ Set.Ico (-a) (3 * a) := by
  have h4a : 0 < 4 * a := by positivity
  let q := (y + a) / (4 * a)
  exact ⟨by linarith [(le_div_iff₀ h4a).mp (Int.floor_le q)],
    by linarith [(div_lt_iff₀ h4a).mp (Int.lt_floor_add_one q)]⟩
private lemma wrap4a_eq_self {a : ℝ} (ha : 0 < a) {y : ℝ} (hy : y ∈ Set.Ico (-a) (3 * a)) :
    y - 4 * a * (⌊(y + a) / (4 * a)⌋ : ℝ) = y := by
  have h4a : 0 < 4 * a := by positivity
  rw [Int.floor_eq_zero_iff.mpr ⟨div_nonneg (by linarith [hy.1]) h4a.le,
    (div_lt_one h4a).mpr (by linarith [hy.2])⟩]; simp
private lemma signedPeriodicExt_add_period_mul (sgn a : ℝ) (φ : ℝ → ℝ) (k : ℤ) (y : ℝ) :
    signedPeriodicExt sgn a φ (y + 4 * a * (k : ℝ)) = signedPeriodicExt sgn a φ y := by
  by_cases ha : 0 < a
  · have hper : (y + 4 * a * (k : ℝ)) - 4 * a * (⌊((y + 4 * a * (k : ℝ)) + a) / (4 * a)⌋ : ℝ) =
        y - 4 * a * (⌊(y + a) / (4 * a)⌋ : ℝ) := by
      rw [show ((y + 4 * a * (k : ℝ)) + a) / (4 * a) = (y + a) / (4 * a) + (k : ℝ) by
        field_simp [ha.ne']; ring, Int.floor_add_intCast, Int.cast_add]; ring
    rw [signedPeriodicExt, signedPeriodicExt]; simp only [ha, ↓reduceIte, hper]
  · simp [signedPeriodicExt, ha]
private lemma signedPeriodicExt_eq_of_mem_Icc {a : ℝ} (ha : 0 < a) (sgn : ℝ) (φ : ℝ → ℝ)
    {y : ℝ} (hy : y ∈ Set.Icc (-a) a) : signedPeriodicExt sgn a φ y = φ y := by
  dsimp [signedPeriodicExt]
  simp only [ha, ↓reduceIte, wrap4a_eq_self ha ⟨hy.1, by linarith [hy.2]⟩, hy.2]
private lemma signedPeriodicExt_eq_of_mem_Ioo {a : ℝ} (ha : 0 < a) (sgn : ℝ) (φ : ℝ → ℝ)
    {y : ℝ} (hy : y ∈ Set.Ioo a (3 * a)) : signedPeriodicExt sgn a φ y = sgn * φ (2 * a - y) := by
  dsimp [signedPeriodicExt]
  simp only [ha, ↓reduceIte, wrap4a_eq_self ha ⟨by linarith [hy.1], hy.2⟩, not_le.mpr hy.1]
private lemma signedPeriodicExt_eq_of_mem_Ioo_left {a : ℝ} (ha : 0 < a) (sgn : ℝ) (φ : ℝ → ℝ)
    {y : ℝ} (hy : y ∈ Set.Ioo (-3 * a) (-a)) :
    signedPeriodicExt sgn a φ y = sgn * φ (-2 * a - y) := by
  have h1 := signedPeriodicExt_add_period_mul sgn a φ 1 y; simp only [Int.cast_one, mul_one] at h1
  rw [← h1, signedPeriodicExt_eq_of_mem_Ioo ha sgn φ ⟨by linarith [hy.1], by linarith [hy.2]⟩,
    show 2 * a - (y + 4 * a) = -2 * a - y by ring]
private lemma abs_signedPeriodicExt_le {sgn a M : ℝ} (ha : 0 < a) (hsgn : |sgn| = 1)
    {φ : ℝ → ℝ} (hφ : ∀ y ∈ Set.Icc (-a) a, |φ y| ≤ M) (y : ℝ) :
    |signedPeriodicExt sgn a φ y| ≤ M := by
  dsimp [signedPeriodicExt]; simp only [ha, ↓reduceIte]; have hz := wrap4a_mem_Ico ha y
  split_ifs with hle; exacts [hφ _ ⟨hz.1, hle⟩,
    by rw [abs_mul, hsgn, one_mul]; exact hφ _ ⟨by linarith [hz.2], by linarith [not_le.mp hle]⟩]
private lemma aestronglyMeasurable_signedPeriodicExt {sgn a : ℝ} (ha : 0 < a) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc (-a) a)) :
    AEStronglyMeasurable (signedPeriodicExt sgn a φ) volume := by
  let φ₀ := (Set.Icc (-a) a).piecewise φ 0
  let w : ℝ → ℝ := fun y ↦ y - 4 * a * (⌊(y + a) / (4 * a)⌋ : ℝ)
  have hφ₀ : Measurable φ₀ := hφ.measurable_piecewise continuousOn_const measurableSet_Icc
  have hw : Measurable w := continuous_id.measurable.sub (measurable_const.mul
    (measurable_from_top.comp (Int.measurable_floor.comp
      ((continuous_id.add continuous_const).div_const _).measurable)))
  have heq : signedPeriodicExt sgn a φ = fun y ↦
      if w y ≤ a then φ₀ (w y) else sgn * φ₀ (2 * a - w y) := funext fun y ↦ by
    dsimp [signedPeriodicExt, w, φ₀]; have hz := wrap4a_mem_Ico ha y; simp only [ha, ↓reduceIte]
    split_ifs with hle
    · rw [Set.piecewise_eq_of_mem (Set.Icc (-a) a) φ 0 ⟨hz.1, hle⟩]
    · rw [Set.piecewise_eq_of_mem (Set.Icc (-a) a) φ 0
        ⟨by linarith [hz.2], by linarith [not_le.mp hle]⟩]
  exact heq ▸ (Measurable.ite (measurableSet_Iic.preimage hw) (hφ₀.comp hw)
    (measurable_const.mul (hφ₀.comp (measurable_const.sub hw)))).aestronglyMeasurable
private lemma continuous_signedPeriodicExt {a sgn : ℝ} (ha : 0 < a) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc (-a) a)) (ha1 : φ a = sgn * φ a)
    (ha2 : φ (-a) = sgn * φ (-a)) : Continuous (signedPeriodicExt sgn a φ) := by
  let g := signedPeriodicExt sgn a φ
  have hp : ∀ y, g (y + 4 * a) = g y := fun y ↦ by
    simpa using signedPeriodicExt_add_period_mul sgn a φ 1 y
  have hc : ∀ y ∈ Set.Icc (-a) a, g y = φ y := fun _ ↦ signedPeriodicExt_eq_of_mem_Icc ha sgn φ
  have hsub_c : Continuous fun y : ℝ ↦ 2 * a - y := continuous_const.sub continuous_id
  have hadd_c : Continuous fun y : ℝ ↦ y + 4 * a := continuous_id.add continuous_const
  have h3 : ContinuousOn g (Set.Icc a (3 * a)) :=
    ((hφ.comp hsub_c.continuousOn fun _ hy ↦
      ⟨by linarith [hy.2], by linarith [hy.1]⟩).const_mul sgn).congr fun y hy ↦ by
      dsimp only [Function.comp_apply]; rcases eq_or_lt_of_le hy.1 with rfl | hgt
      · rw [hc a ⟨by linarith, le_rfl⟩, show 2 * a - a = a by ring]; exact ha1
      · rcases eq_or_lt_of_le hy.2 with rfl | hlt
        · rw [show (3 * a : ℝ) = -a + 4 * a by ring, hp (-a), hc (-a) ⟨le_rfl, by linarith⟩,
            show 2 * a - (-a + 4 * a) = -a by ring]; exact ha2
        · exact signedPeriodicExt_eq_of_mem_Ioo ha sgn φ ⟨hgt, hlt⟩
  have h1 : ContinuousOn g (Set.Icc (-3 * a) (-a)) := (h3.comp hadd_c.continuousOn fun _ hy ↦
    ⟨by linarith [hy.1], by linarith [hy.2]⟩).congr fun y _ ↦ (hp y).symm
  have hbig : ContinuousOn g (Set.Icc (-3 * a) (3 * a)) := by
    rw [← Set.Icc_union_Icc_eq_Icc (by linarith : -3 * a ≤ a) (by linarith : a ≤ 3 * a),
      ← Set.Icc_union_Icc_eq_Icc (by linarith : -3 * a ≤ -a) (by linarith : -a ≤ a)]
    exact (h1.union_of_isClosed (hφ.congr fun y hy ↦ hc y hy) isClosed_Icc
      isClosed_Icc).union_of_isClosed h3 (isClosed_Icc.union isClosed_Icc) isClosed_Icc
  rw [continuous_iff_continuousAt]; intro y₀
  let k : ℤ := ⌊(y₀ + a) / (4 * a)⌋; have hz := wrap4a_mem_Ico ha y₀
  refine ((hbig.continuousAt (Icc_mem_nhds (by linarith [hz.1]) hz.2)).comp
    (f := fun y ↦ y - 4 * a * (k : ℝ)) (continuous_id.sub continuous_const).continuousAt).congr
    (Eventually.of_forall fun y ↦ ?_)
  simpa [sub_add_cancel] using (signedPeriodicExt_add_period_mul sgn a φ k (y - 4 * a * k)).symm

theorem oddPeriodicExt_add_period_mul (a : ℝ) (φ : ℝ → ℝ) (k : ℤ) (y : ℝ) :
    oddPeriodicExt a φ (y + 4 * a * (k : ℝ)) = oddPeriodicExt a φ y := by
  simp only [oddPeriodicExt_eq_signed, signedPeriodicExt_add_period_mul]
theorem oddPeriodicExt_periodic (a : ℝ) (φ : ℝ → ℝ) (y : ℝ) : oddPeriodicExt a φ (y + 4 * a) =
    oddPeriodicExt a φ y := by simpa using oddPeriodicExt_add_period_mul a φ 1 y
theorem evenPeriodicExt_add_period_mul (a : ℝ) (φ : ℝ → ℝ) (k : ℤ) (y : ℝ) :
    evenPeriodicExt a φ (y + 4 * a * (k : ℝ)) = evenPeriodicExt a φ y := by
  simp only [evenPeriodicExt_eq_signed, signedPeriodicExt_add_period_mul]
theorem evenPeriodicExt_periodic (a : ℝ) (φ : ℝ → ℝ) (y : ℝ) : evenPeriodicExt a φ (y + 4 * a) =
    evenPeriodicExt a φ y := by simpa using evenPeriodicExt_add_period_mul a φ 1 y
theorem oddPeriodicExt_eq_of_mem_Icc {a : ℝ} (ha : 0 < a) (φ : ℝ → ℝ) {y : ℝ}
    (hy : y ∈ Set.Icc (-a) a) : oddPeriodicExt a φ y = φ y :=
  oddPeriodicExt_eq_signed a φ ▸ signedPeriodicExt_eq_of_mem_Icc ha (-1) φ hy
theorem oddPeriodicExt_eq_neg_of_mem_Ioo {a : ℝ} (ha : 0 < a) (φ : ℝ → ℝ) {y : ℝ}
    (hy : y ∈ Set.Ioo a (3 * a)) : oddPeriodicExt a φ y = -φ (2 * a - y) := by
  rw [oddPeriodicExt_eq_signed, signedPeriodicExt_eq_of_mem_Ioo ha (-1) φ hy]; ring
theorem oddPeriodicExt_eq_neg_of_mem_Ioo_left {a : ℝ} (ha : 0 < a) (φ : ℝ → ℝ) {y : ℝ}
    (hy : y ∈ Set.Ioo (-3 * a) (-a)) : oddPeriodicExt a φ y = -φ (-2 * a - y) := by
  rw [oddPeriodicExt_eq_signed, signedPeriodicExt_eq_of_mem_Ioo_left ha (-1) φ hy]; ring
theorem evenPeriodicExt_eq_of_mem_Icc {a : ℝ} (ha : 0 < a) (φ : ℝ → ℝ) {y : ℝ}
    (hy : y ∈ Set.Icc (-a) a) : evenPeriodicExt a φ y = φ y :=
  evenPeriodicExt_eq_signed a φ ▸ signedPeriodicExt_eq_of_mem_Icc ha 1 φ hy
theorem evenPeriodicExt_eq_of_mem_Ioo {a : ℝ} (ha : 0 < a) (φ : ℝ → ℝ) {y : ℝ}
    (hy : y ∈ Set.Ioo a (3 * a)) : evenPeriodicExt a φ y = φ (2 * a - y) := by
  rw [evenPeriodicExt_eq_signed, signedPeriodicExt_eq_of_mem_Ioo ha 1 φ hy, one_mul]
theorem evenPeriodicExt_eq_of_mem_Ioo_left {a : ℝ} (ha : 0 < a) (φ : ℝ → ℝ) {y : ℝ}
    (hy : y ∈ Set.Ioo (-3 * a) (-a)) : evenPeriodicExt a φ y = φ (-2 * a - y) := by
  rw [evenPeriodicExt_eq_signed, signedPeriodicExt_eq_of_mem_Ioo_left ha 1 φ hy, one_mul]
theorem abs_oddPeriodicExt_le {a M : ℝ} (ha : 0 < a) {φ : ℝ → ℝ}
    (hφ : ∀ y ∈ Set.Icc (-a) a, |φ y| ≤ M) (y : ℝ) : |oddPeriodicExt a φ y| ≤ M :=
  oddPeriodicExt_eq_signed a φ ▸ abs_signedPeriodicExt_le ha (by norm_num) hφ y
theorem abs_evenPeriodicExt_le {a M : ℝ} (ha : 0 < a) {φ : ℝ → ℝ}
    (hφ : ∀ y ∈ Set.Icc (-a) a, |φ y| ≤ M) (y : ℝ) : |evenPeriodicExt a φ y| ≤ M :=
  evenPeriodicExt_eq_signed a φ ▸ abs_signedPeriodicExt_le ha (by norm_num) hφ y
theorem aestronglyMeasurable_oddPeriodicExt {a : ℝ} (ha : 0 < a) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc (-a) a)) : AEStronglyMeasurable (oddPeriodicExt a φ) volume :=
  oddPeriodicExt_eq_signed a φ ▸ aestronglyMeasurable_signedPeriodicExt ha hφ
theorem continuous_evenPeriodicExt {a : ℝ} (ha : 0 < a) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc (-a) a)) : Continuous (evenPeriodicExt a φ) :=
  evenPeriodicExt_eq_signed a φ ▸ continuous_signedPeriodicExt ha hφ (by ring) (by ring)
theorem continuous_oddPeriodicExt {a : ℝ} (ha : 0 < a) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc (-a) a)) (hneg : φ (-a) = 0) (hpos : φ a = 0) :
    Continuous (oddPeriodicExt a φ) := oddPeriodicExt_eq_signed a φ ▸
  continuous_signedPeriodicExt ha hφ (by simp [hpos]) (by simp [hneg])

/-! ### Convolution bridge and Neumann heat semigroup -/

private lemma gauss1D_eq_heatKernel {t : ℝ} (ht : 0 < t) (u : ℝ) :
    ProbabilityTheory.gauss1D (2 * t) u = TauCeti.heatKernel t u := by
  rw [ProbabilityTheory.gauss1D_formula (by positivity), TauCeti.heatKernel_apply,
    Module.finrank_self, Real.norm_eq_abs, sq_abs, Nat.cast_one]
  simp only [neg_div]; congr 1; · congr 1; ring
  · congr 1; field_simp [ht.ne']; ring
private lemma gauss1D_nonneg' {r : ℝ} (hr : 0 < r) (u : ℝ) :
    0 ≤ ProbabilityTheory.gauss1D r u := by rw [ProbabilityTheory.gauss1D_formula hr]; positivity
private lemma summable_exp_neg_mul_int_sq' {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℤ ↦ Real.exp (-c * (k : ℝ) ^ 2)) := by
  have hnat : Summable (fun n : ℕ ↦ Real.exp (-c * (n : ℝ) ^ 2)) :=
    Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun n ↦ by
      rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
      rcases eq_or_ne n 0 with rfl | hn0; · simp
      · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
        nlinarith [mul_nonneg hc.le (by nlinarith : (0 : ℝ) ≤ (n : ℝ) ^ 2 - (n : ℝ))])
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)))
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat, by convert hnat using 1; ext n; push_cast; simp only [neg_sq]⟩
private lemma gauss1D_exp_tail_le' {a r M : ℝ} (hr : 0 < r) {u : ℝ} (hu : |u| ≤ M) (k : ℤ) :
    ProbabilityTheory.gauss1D r (u + (4 * k : ℝ) * a) ≤ (2 * Real.pi * r) ^ (-(1 : ℝ) / 2) *
      Real.exp (M ^ 2 / (2 * r)) * Real.exp (-((2 * a) ^ 2 / r) * (k : ℝ) ^ 2) := by
  rw [ProbabilityTheory.gauss1D_formula hr, mul_assoc ((2 * Real.pi * r) ^ (-(1 : ℝ) / 2)),
    ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hsq : (4 * (k : ℝ) * a) ^ 2 ≤ 2 * (u + 4 * (k : ℝ) * a) ^ 2 + 2 * u ^ 2 := by
    nlinarith [sq_nonneg (2 * u + 4 * (k : ℝ) * a)]
  have hu2 : u ^ 2 ≤ M ^ 2 := by nlinarith [sq_abs u, abs_nonneg u]
  simpa only [neg_div] using (div_le_div_of_nonneg_right
    (by nlinarith : -((u + 4 * (k : ℝ) * a) ^ 2) ≤ M ^ 2 - 8 * a ^ 2 * (k : ℝ) ^ 2)
    (by positivity : (0 : ℝ) ≤ 2 * r)).trans_eq (by field_simp [hr.ne']; ring)
private lemma continuous_periodicGauss1D {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Continuous (ProbabilityTheory.periodicGauss1D a r) := by
  rw [continuous_iff_continuousAt]; intro u₀; let M := |u₀| + 1; let c₀ := (2 * a) ^ 2 / r
  let C₀ := (2 * Real.pi * r) ^ (-(1 : ℝ) / 2) * Real.exp (M ^ 2 / (2 * r))
  refine (continuousOn_tsum (u := fun k : ℤ ↦ C₀ * Real.exp (-c₀ * (k : ℝ) ^ 2)) (fun k ↦ ?_)
    ((summable_exp_neg_mul_int_sq' (by positivity)).mul_left C₀) (fun k u hu ↦ ?_)).continuousAt
    (Ioo_mem_nhds (a := u₀ - 1) (b := u₀ + 1) (by linarith) (by linarith))
  · rw [show (fun u : ℝ ↦ ProbabilityTheory.gauss1D r (u + (4 * k : ℝ) * a)) = fun u ↦
        TauCeti.heatKernel (r / 2) (u + (4 * k : ℝ) * a) from funext fun u ↦ by
      rw [← gauss1D_eq_heatKernel (half_pos hr), show 2 * (r / 2) = r by ring]]
    exact ((TauCeti.contDiff_heatKernel (k := 0) (r / 2)).continuous.comp
      (continuous_id.add continuous_const)).continuousOn
  · rw [Real.norm_of_nonneg (gauss1D_nonneg' hr _)]; exact gauss1D_exp_tail_le' hr (abs_le.mpr
      ⟨by linarith [hu.1, neg_abs_le u₀], by linarith [hu.2, le_abs_self u₀]⟩) k
private lemma heatKernel_conv_eq_intervalIntegral {a t sgn M : ℝ} (ha : 0 < a) (ht : 0 < t)
    {φ g : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc (-a) a)) (hg_meas : AEStronglyMeasurable g volume)
    (hg_bdd : ∀ y : ℝ, |g y| ≤ M) (hg_per : ∀ k : ℤ, ∀ y : ℝ, g (y + 4 * a * (k : ℝ)) = g y)
    (hg_pos : ∀ y ∈ Set.Ioo (-a) a, g y = φ y)
    (hg_neg : ∀ y ∈ Set.Ioo (-a) a, g (-2 * a - y) = sgn * φ y) (x : ℝ) :
    (TauCeti.heatKernel t ⋆ g) x = ∫ y in (-a)..a,
      (ProbabilityTheory.periodicGauss1D a (2 * t) (x - y) +
        sgn * ProbabilityTheory.periodicGauss1D a (2 * t) (x + y + 2 * a)) * φ y := by
  have h2t : 0 < 2 * t := by positivity
  let K := ProbabilityTheory.gauss1D (2 * t)
  let P := ProbabilityTheory.periodicGauss1D a (2 * t); let J := Set.Ioo (-3 * a) a
  rw [MeasureTheory.convolution_def]; simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← integral_sub_left_eq_self (fun y ↦ TauCeti.heatKernel t y * g (x - y)) volume x,
    show (fun y ↦ TauCeti.heatKernel t (x - y) * g (x - (x - y))) = fun y ↦ K (x - y) * g y from
      funext fun y ↦ by simp only [K]; rw [sub_sub_cancel, gauss1D_eq_heatKernel ht]]
  have hg_int_k : Integrable (fun y : ℝ ↦ K (x - y)) volume := by
    rw [show (fun y ↦ K (x - y)) = fun y ↦ TauCeti.heatKernel t (y - x) from funext fun y ↦ by
      simp only [K]; rw [gauss1D_eq_heatKernel ht, ← TauCeti.heatKernel_neg, neg_sub]]
    exact (TauCeti.integrable_heatKernel ht).comp_sub_right x
  have hfull_int : Integrable (fun y ↦ K (x - y) * g y) volume := (hg_int_k.const_mul M).mono'
    (hg_int_k.aestronglyMeasurable.mul hg_meas) (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gauss1D_nonneg' h2t _), mul_comm M]
      exact mul_le_mul_of_nonneg_left (hg_bdd y) (gauss1D_nonneg' h2t _))
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℤ ↦
      Set.Ico (-3 * a - 4 * a * (k : ℝ)) (a - 4 * a * (k : ℝ))) := fun k₁ k₂ hne ↦
    Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ hne (by
      have h1r : ((k₁ - k₂ : ℤ) : ℝ) < 1 := by push_cast; nlinarith [hw₁.1, hw₁.2, hw₂.1, hw₂.2]
      have h2r : (-1 : ℝ) < ((k₁ - k₂ : ℤ) : ℝ) := by
        push_cast; nlinarith [hw₁.1, hw₁.2, hw₂.1, hw₂.2]
      have h1 : k₁ - k₂ < 1 := by exact_mod_cast h1r
      have h2 : (-1 : ℤ) < k₁ - k₂ := by exact_mod_cast h2r
      omega)
  have hunion : (⋃ k : ℤ, Set.Ico (-3 * a - 4 * a * (k : ℝ)) (a - 4 * a * (k : ℝ))) = univ := by
    ext w; simp only [mem_iUnion, mem_Ico, mem_univ, iff_true]
    let q := (w + 3 * a) / (4 * a); have h4a : 0 < 4 * a := by positivity
    refine ⟨-⌊q⌋, ?_, ?_⟩ <;> push_cast <;> linarith [(le_div_iff₀ h4a).mp (Int.floor_le q),
      (div_lt_iff₀ h4a).mp (Int.lt_floor_add_one q)]
  have h_tsum := hasSum_integral_iUnion (μ := volume) (fun _ ↦ measurableSet_Ico) hdisj
    hfull_int.integrableOn
  rw [hunion, setIntegral_univ] at h_tsum; rw [← h_tsum.tsum_eq]
  have hshift (k : ℤ) : ∫ y in Set.Ico (-3 * a - 4 * a * (k : ℝ)) (a - 4 * a * (k : ℝ)),
      K (x - y) * g y = ∫ y in J, K (x - y + (4 * k : ℝ) * a) * g y := by
    rw [integral_Ico_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
    have hsub := (integral_sub_right_eq_self (μ := volume) (fun y ↦ (Set.Ioo (-3 * a - 4 * a *
      (k : ℝ)) (a - 4 * a * (k : ℝ))).indicator (fun y ↦ K (x - y) * g y) y)
      (4 * a * (k : ℝ))).symm
    rw [hsub, ← integral_indicator (s := J) measurableSet_Ioo]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have hg_sub := hg_per (-k) y; simp only [Int.cast_neg, mul_neg, ← sub_eq_add_neg] at hg_sub
    by_cases hy : y ∈ J
    · have hy' : y - 4 * a * (k : ℝ) ∈ Set.Ioo (-3 * a - 4 * a * k) (a - 4 * a * k) :=
        ⟨by linarith [hy.1], by linarith [hy.2]⟩
      rw [indicator_of_mem hy', indicator_of_mem hy, hg_sub,
        show x - (y - 4 * a * k) = x - y + (4 * k : ℝ) * a by ring]
    · have hy' : y - 4 * a * (k : ℝ) ∉ Set.Ioo (-3 * a - 4 * a * k) (a - 4 * a * k) :=
        fun h ↦ hy ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [indicator_of_notMem hy', indicator_of_notMem hy]
  simp_rw [hshift]
  have hint_ker {f : ℝ → ℝ} (hf : Continuous f) (hnn : ∀ u, 0 ≤ f u) :
      IntegrableOn (fun y ↦ f (x - y) * g y) J volume := by
    have hf_sub : Continuous fun y ↦ f (x - y) := hf.comp ((continuous_const (y := x)).sub
      continuous_id)
    refine ((hf_sub.mul (continuous_const (y := M))).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self).mono' (hf_sub.aestronglyMeasurable.mul hg_meas.restrict)
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn _)]
    exact mul_le_mul_of_nonneg_left (hg_bdd y) (hnn _)
  have hsum_int (k : ℤ) : IntegrableOn (fun y ↦ K (x - y + (4 * k : ℝ) * a) * g y) J volume := by
    simpa only [add_assoc] using hint_ker (f := fun u ↦ K (u + (4 * k : ℝ) * a)) (by
      simp_rw [K, gauss1D_eq_heatKernel ht]
      exact (TauCeti.contDiff_heatKernel (k := 0) t).continuous.comp
        (continuous_id.add continuous_const)) (fun _ ↦ gauss1D_nonneg' h2t _)
  have hsum_norm : Summable (fun k : ℤ ↦ ∫ y in J, ‖K (x - y + (4 * k : ℝ) * a) * g y‖) := by
    let Mu := |x| + 3 * a
    let C₀ := (2 * Real.pi * (2 * t)) ^ (-(1 : ℝ) / 2) * Real.exp (Mu ^ 2 / (2 * (2 * t)))
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_exp_neg_mul_int_sq' (by positivity : 0 < (2 * a) ^ 2 / (2 * t))).mul_left
        (4 * a * (C₀ * M)))
    let Ck := C₀ * Real.exp (-((2 * a) ^ 2 / (2 * t)) * (k : ℝ) ^ 2) * M
    exact (setIntegral_mono_on (hsum_int k).norm
      (integrableOn_const (C := Ck) (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo fun y hy ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gauss1D_nonneg' h2t _)]
        exact (mul_le_mul (gauss1D_exp_tail_le' (M := Mu) h2t (abs_le.mpr
          ⟨by linarith [hy.2, neg_abs_le x], by linarith [hy.1, le_abs_self x]⟩) k) (hg_bdd y)
          (abs_nonneg _) (by positivity)).trans_eq (by dsimp [Ck])).trans_eq (by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)]; dsimp [Ck]
      ring)
  rw [integral_tsum_of_summable_integral_norm hsum_int hsum_norm, show
    (fun y ↦ ∑' k : ℤ, K (x - y + (4 * k : ℝ) * a) * g y) = fun y ↦ P (x - y) * g y from
    funext fun y ↦ by rw [tsum_mul_right]; rfl]
  have hP_int : IntegrableOn (fun y ↦ P (x - y) * g y) J volume := hint_ker
    (continuous_periodicGauss1D ha h2t) (fun _ ↦ tsum_nonneg fun _ ↦ gauss1D_nonneg' h2t _)
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : -3 * a ≤ a),
    ← intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr ((hP_int.mono_set
        (Set.Ioo_subset_Ioo_right (by linarith : -a ≤ a))).congr_set_ae Ioo_ae_eq_Ioc.symm))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr ((hP_int.mono_set
        (Set.Ioo_subset_Ioo_left (by linarith : -3 * a ≤ -a))).congr_set_ae Ioo_ae_eq_Ioc.symm))]
  have hleft : ∫ y in (-3 * a)..(-a), P (x - y) * g y =
      ∫ y in (-a)..a, sgn * P (x + y + 2 * a) * φ y := by
    rw [intervalIntegral_congr_Ioo (g := fun y ↦ sgn * P (x + (-2 * a - y) + 2 * a) *
        φ (-2 * a - y)) (by linarith) fun y hy ↦ by
      have hy' : -2 * a - y ∈ Set.Ioo (-a) a := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      rw [show g y = sgn * φ (-2 * a - y) by
        rw [← hg_neg _ hy', show -2 * a - (-2 * a - y) = y by ring],
        show x - y = x + (-2 * a - y) + 2 * a by ring]; ring]
    convert intervalIntegral.integral_comp_sub_left (fun u ↦ sgn * P (x + u + 2 * a) * φ u)
      (-2 * a) (a := -3 * a) (b := -a) using 2 <;> ring
  have hright : ∫ y in (-a)..a, P (x - y) * g y = ∫ y in (-a)..a, P (x - y) * φ y :=
    intervalIntegral_congr_Ioo (by linarith) fun y hy ↦ by rw [hg_pos y hy]
  have hi₁ : IntervalIntegrable (fun y ↦ sgn * P (x + y + 2 * a) * φ y) volume (-a) a :=
    ((continuousOn_const.mul ((continuous_periodicGauss1D ha h2t).comp
      ((continuous_const (y := x)).add continuous_id |>.add
        (continuous_const (y := 2 * a)))).continuousOn).mul hφ).intervalIntegrable_of_Icc
      (by linarith)
  have hi₂ : IntervalIntegrable (fun y ↦ P (x - y) * φ y) volume (-a) a :=
    (((continuous_periodicGauss1D ha h2t).comp
      ((continuous_const (y := x)).sub continuous_id)).continuousOn.mul
      hφ).intervalIntegrable_of_Icc (by linarith)
  rw [hleft, hright, ← intervalIntegral.integral_add hi₁ hi₂]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- **Heat-kernel convolution representation of `dirichletHeatSemigroup`**: for $a, t > 0$,
continuous $\varphi$ on $[-a, a]$, and $x \in \mathbb{R}$,
`dirichletHeatSemigroup a t φ x = (TauCeti.heatKernel t ⋆ oddPeriodicExt a φ) x`. -/
theorem dirichletHeatSemigroup_eq_heatKernel_conv {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc (-a) a)) (x : ℝ) :
    dirichletHeatSemigroup a t φ x = (TauCeti.heatKernel t ⋆ oddPeriodicExt a φ) x := by
  obtain ⟨M, hM⟩ := exists_abs_bound_Icc hφ
  have hconv := heatKernel_conv_eq_intervalIntegral (sgn := -1) ha ht hφ
    (aestronglyMeasurable_oddPeriodicExt ha hφ) (abs_oddPeriodicExt_le ha hM)
    (oddPeriodicExt_add_period_mul a φ) (fun _ hy ↦ oddPeriodicExt_eq_of_mem_Icc ha φ
      (Ioo_subset_Icc_self hy)) (fun y hy ↦ by
      rw [oddPeriodicExt_eq_neg_of_mem_Ioo_left ha φ ⟨by linarith [hy.2], by linarith [hy.1]⟩,
        show -2 * a - (-2 * a - y) = y by ring]; ring) x
  rw [hconv, dirichletHeatSemigroup_def]; simp only [ht, ↓reduceIte]
  exact intervalIntegral.integral_congr fun y _ ↦ by
    have hK : ProbabilityTheory.dirichlet1DKernel a (2 * t) x y =
        ProbabilityTheory.periodicGauss1D a (2 * t) (x - y) -
          ProbabilityTheory.periodicGauss1D a (2 * t) (x + y + 2 * a) := rfl
    rw [hK]; ring

/-- **Heat-kernel convolution representation of `neumannHeatSemigroup`**: for $a, t > 0$,
continuous $\varphi$ on $[-a, a]$, and $x \in \mathbb{R}$,
`neumannHeatSemigroup a t φ x = (TauCeti.heatKernel t ⋆ evenPeriodicExt a φ) x`. -/
theorem neumannHeatSemigroup_eq_heatKernel_conv {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc (-a) a)) (x : ℝ) :
    neumannHeatSemigroup a t φ x = (TauCeti.heatKernel t ⋆ evenPeriodicExt a φ) x := by
  obtain ⟨M, hM⟩ := exists_abs_bound_Icc hφ
  have hconv := heatKernel_conv_eq_intervalIntegral (sgn := 1) ha ht hφ
    (continuous_evenPeriodicExt ha hφ).aestronglyMeasurable (abs_evenPeriodicExt_le ha hM)
    (evenPeriodicExt_add_period_mul a φ) (fun _ hy ↦ evenPeriodicExt_eq_of_mem_Icc ha φ
      (Ioo_subset_Icc_self hy)) (fun y hy ↦ by
      rw [evenPeriodicExt_eq_of_mem_Ioo_left ha φ ⟨by linarith [hy.2], by linarith [hy.1]⟩,
        show -2 * a - (-2 * a - y) = y by ring, one_mul]) x
  rw [hconv, neumannHeatSemigroup_def]; simp only [ht, ↓reduceIte, one_mul]

/-- **Neumann heat semigroup $L^\infty$ contraction**:
$|e_N^{t\Delta}\varphi(x)| \le \|\varphi\|_{L^\infty([-a, a])}$ for $a > 0$, $t \ge 0$. -/
theorem neumannHeatSemigroup_sup_le {a t M : ℝ} (ha : 0 < a) (ht : 0 ≤ t)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Set.Icc (-a) a))
    (hφ_bd : ∀ y ∈ Set.Icc (-a) a, |φ y| ≤ M) {x : ℝ} (hx : x ∈ Set.Ioo (-a) a) :
    |neumannHeatSemigroup a t φ x| ≤ M := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [neumannHeatSemigroup_def]; simp only [lt_self_iff_false, ↓reduceIte]
    exact hφ_bd x (Ioo_subset_Icc_self hx)
  · rw [neumannHeatSemigroup_eq_heatKernel_conv ha ht_pos hφ_cont x, ← Real.norm_eq_abs]
    exact TauCeti.norm_heatKernel_convolution_le (E := ℝ) ht_pos (ae_of_all _ fun y ↦
      Real.norm_eq_abs _ ▸ abs_evenPeriodicExt_le ha hφ_bd y) x


/-! ### Gradient smoothing bound and integration-by-parts identities -/

private noncomputable def universalHeatGradConst : ℝ := max (Classical.choose
  (TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le (E := ℝ) 1)) 1
private lemma universalHeatGradConst_pos : 0 < universalHeatGradConst :=
  lt_of_lt_of_le zero_lt_one (le_max_right _ _)
private lemma abs_deriv_heatKernel_conv_le {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    {g : ℝ → ℝ} (hbd : ∀ y : ℝ, |g y| ≤ M) (x : ℝ) :
    |deriv (fun z ↦ (TauCeti.heatKernel t ⋆ g) z) x| ≤
      (universalHeatGradConst / Real.sqrt t) * M := by
  have hint : ∫ z : ℝ, ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel t : ℝ → ℝ) z‖ ≤
      universalHeatGradConst / Real.sqrt t := by
    rw [div_eq_mul_inv]
    refine (Classical.choose_spec (TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le
      (E := ℝ) 1) t ht).trans (mul_le_mul (le_max_left _ _) ?_ (by positivity)
      universalHeatGradConst_pos.le)
    rw [Nat.cast_one, neg_div, Real.rpow_neg ht.le, Real.sqrt_eq_rpow]
  rw [← Real.norm_eq_abs, norm_deriv_eq_norm_fderiv, ← norm_iteratedFDeriv_one]
  exact (TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le (E := ℝ) ht (ae_of_all _
    fun y ↦ Real.norm_eq_abs _ ▸ hbd y) 1 x).trans (mul_le_mul_of_nonneg_right hint hM)

/-- **Dirichlet heat semigroup gradient smoothing (Eq. (64) part 2)**:
$\|e^{t\Delta} \partial_x \varphi\|_{L^\infty(-a, a)} \le (C_{\mathrm{grad}} / \sqrt{t})
\|\varphi\|_{L^\infty([-a, a])}$ for $a, t > 0$. -/
theorem dirichletHeatSemigroupGrad_sup_le :
    ∃ C_grad : ℝ, 0 < C_grad ∧ ∀ {a t M : ℝ}, 0 < a → 0 < t → 0 ≤ M →
      ∀ {φ : ℝ → ℝ}, ContinuousOn φ (Set.Icc (-a) a) → (∀ y ∈ Set.Icc (-a) a, |φ y| ≤ M) →
        ∀ x ∈ Set.Ioo (-a) a, |dirichletHeatSemigroupGrad a t φ x| ≤ (C_grad / Real.sqrt t) * M :=
  ⟨universalHeatGradConst, universalHeatGradConst_pos, fun {_ _ _} ha ht hM {_} _ hbd x _ ↦
    dirichletHeatSemigroupGrad_def ▸ abs_deriv_heatKernel_conv_le ht hM
      (abs_evenPeriodicExt_le ha hbd) x⟩

/-- **Spatial derivative gradient bound (Eq. (64) part 2)** for
`deriv (dirichletHeatSemigroup a t φ)` for bounded continuous $\varphi$ on $[-a, a]$. -/
theorem deriv_dirichletHeatSemigroup_le :
    ∃ C_grad : ℝ, 0 < C_grad ∧ ∀ {a t M : ℝ}, 0 < a → 0 < t → 0 ≤ M →
      ∀ {φ : ℝ → ℝ}, ContinuousOn φ (Set.Icc (-a) a) → (∀ y ∈ Set.Icc (-a) a, |φ y| ≤ M) →
        ∀ x ∈ Set.Ioo (-a) a,
          |deriv (fun z ↦ dirichletHeatSemigroup a t φ z) x| ≤ (C_grad / Real.sqrt t) * M :=
  ⟨universalHeatGradConst, universalHeatGradConst_pos, fun {a t M} ha ht hM {φ} hφ hbd x _ ↦ by
    rw [show (fun z ↦ dirichletHeatSemigroup a t φ z) =
        fun z ↦ (TauCeti.heatKernel t ⋆ oddPeriodicExt a φ) z from
      funext fun z ↦ dirichletHeatSemigroup_eq_heatKernel_conv ha ht hφ z]
    exact abs_deriv_heatKernel_conv_le ht hM (abs_oddPeriodicExt_le ha hbd) x⟩

private lemma deriv_heatKernel_conv_eq_integral {t M : ℝ} (ht : 0 < t)
    {g : ℝ → ℝ} (hg : AEStronglyMeasurable g volume) (hbd : ∀ y : ℝ, |g y| ≤ M) (x : ℝ) :
    deriv (fun z ↦ (TauCeti.heatKernel t ⋆ g) z) x =
      ∫ y : ℝ, deriv (TauCeti.heatKernel t) (x - y) * g y := by
  have hM : ∀ᵐ y : ℝ, ‖g y‖ ≤ M := ae_of_all _ fun y ↦ Real.norm_eq_abs _ ▸ hbd y
  have hex : MeasureTheory.ConvolutionExistsAt (iteratedFDeriv ℝ 1 (TauCeti.heatKernel t : ℝ → ℝ))
      g x (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin 1 ↦ ℝ) ℝ) := by
    simpa only [MeasureTheory.ConvolutionExistsAt, ContinuousMultilinearMap.smulRightL_apply]
      using MeasureTheory.convolutionExists_of_integrable_of_ae_norm_le
        (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin 1 ↦ ℝ) ℝ)
        (TauCeti.integrable_iteratedFDeriv_heatKernel ht 1) hg hM x
  have happ := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ ℝ) ℝ
    ![1]).integral_comp_comm hex
  simp only [ContinuousMultilinearMap.apply_apply,
    ContinuousMultilinearMap.smulRightL_apply] at happ
  rw [show deriv (fun z ↦ (TauCeti.heatKernel t ⋆ g) z) x = iteratedFDeriv ℝ 1
      (TauCeti.heatKernel t ⋆ g) x ![1] by simp [iteratedFDeriv_one_apply, fderiv_eq_smul_deriv],
    TauCeti.iteratedFDeriv_heatKernel_convolution ht hg hM 1 x, ← happ,
    show (fun z : ℝ ↦ ((iteratedFDeriv ℝ 1 (TauCeti.heatKernel t : ℝ → ℝ) z).smulRight
      (g (x - z))) ![1]) = fun z ↦ deriv (TauCeti.heatKernel t) z * g (x - z) from funext fun z ↦
      by simp [iteratedFDeriv_one_apply, fderiv_eq_smul_deriv],
    ← integral_sub_left_eq_self (fun z ↦ deriv (TauCeti.heatKernel t) z * g (x - z)) volume x]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [sub_sub_cancel])
private lemma integral_deriv_heatKernel_mul_eq_integral_heatKernel_mul {a t Mg Mh : ℝ}
    (ha : 0 < a) (ht : 0 < t) {g h : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_bdd : ∀ y : ℝ, |g y| ≤ Mg) (hh_meas : AEStronglyMeasurable h volume)
    (hh_bdd : ∀ y : ℝ, |h y| ≤ Mh) (hderiv : ∀ n : ℤ, ∀ y ∈ Set.Ioo ((2 * (n : ℝ) - 1) * a)
      ((2 * (n : ℝ) + 1) * a), HasDerivAt g (h y) y) (x : ℝ) :
    ∫ y : ℝ, deriv (TauCeti.heatKernel t) (x - y) * g y =
      ∫ y : ℝ, TauCeti.heatKernel t (x - y) * h y := by
  have hK_cd : ContDiff ℝ ⊤ (TauCeti.heatKernel t : ℝ → ℝ) := TauCeti.contDiff_heatKernel t
  have hK_dc : Continuous (deriv (TauCeti.heatKernel t : ℝ → ℝ)) := by
    rw [show deriv (TauCeti.heatKernel t : ℝ → ℝ) = fun z ↦ fderiv ℝ (TauCeti.heatKernel t) z 1
      from funext fun z ↦ by rw [fderiv_eq_smul_deriv, smul_eq_mul, one_mul]]
    exact (hK_cd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hK1 : Integrable (fun y : ℝ ↦ ‖deriv (TauCeti.heatKernel t) (x - y)‖) volume := by
    simpa [norm_deriv_eq_norm_fderiv, norm_iteratedFDeriv_one] using
      ((TauCeti.integrable_iteratedFDeriv_heatKernel (E := ℝ) ht 1).norm).comp_sub_left x
  have h_lhs_int : Integrable (fun y ↦ deriv (TauCeti.heatKernel t) (x - y) * g y) volume :=
    (hK1.mul_const Mg).mono' ((hK_dc.comp (continuous_const.sub continuous_id)
      ).aestronglyMeasurable.mul hg_cont.aestronglyMeasurable) (ae_of_all _ fun y ↦
      (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hg_bdd y) (abs_nonneg _)))
  have h_rhs_int : Integrable (fun y ↦ TauCeti.heatKernel t (x - y) * h y) volume := by
    refine (((TauCeti.integrable_heatKernel ht).comp_sub_left x).mul_const Mh).mono'
      ((hK_cd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hh_meas) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos ht _)]
    exact mul_le_mul_of_nonneg_left (hh_bdd y) (TauCeti.heatKernel_pos ht _).le
  let b : ℤ → ℝ := fun k ↦ (2 * (k : ℝ) - 1) * a
  have hb_step (n : ℤ) : ∫ y in (b n)..(b (n + 1)), deriv (TauCeti.heatKernel t) (x - y) * g y =
      (∫ y in (b n)..(b (n + 1)), TauCeti.heatKernel t (x - y) * h y) - (TauCeti.heatKernel t
        (x - b (n + 1)) * g (b (n + 1)) - TauCeti.heatKernel t (x - b n) * g (b n)) := by
    have hbn_le : b n ≤ b (n + 1) := by dsimp [b]; push_cast; linarith
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := fun y ↦ TauCeti.heatKernel t (x - y))
      (u' := fun y ↦ -deriv (TauCeti.heatKernel t) (x - y)) (v := g) (v' := h)
      (hK_cd.continuous.comp (continuous_const.sub continuous_id)).continuousOn
      hg_cont.continuousOn (fun y _ ↦ by
        convert ((hK_cd.differentiable (by simp)) (x - y)).hasDerivAt.comp y
          (by simpa using (hasDerivAt_id y).const_sub x) using 1 <;> [rfl; ring])
      (fun y hy ↦ by
        rw [min_eq_left hbn_le, max_eq_right hbn_le] at hy; dsimp [b] at hy
        rw [show (2 * ((n + 1 : ℤ) : ℝ) - 1) * a = (2 * (n : ℝ) + 1) * a by push_cast; ring] at hy
        exact hderiv n y hy)
      ((hK_dc.comp (continuous_const.sub continuous_id)).neg.intervalIntegrable _ _)
      ((intervalIntegrable_const (c := Mh)).mono_fun' hh_meas.restrict
        (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hh_bdd y))
    simp_rw [neg_mul, intervalIntegral.integral_neg] at hibp; linarith only [hibp]
  have hb_sum (m₀ : ℤ) (m : ℕ) : ∫ y in (b m₀)..(b (m₀ + m)),
      deriv (TauCeti.heatKernel t) (x - y) * g y = (∫ y in (b m₀)..(b (m₀ + m)),
        TauCeti.heatKernel t (x - y) * h y) - (TauCeti.heatKernel t (x - b (m₀ + m)) *
        g (b (m₀ + m)) - TauCeti.heatKernel t (x - b m₀) * g (b m₀)) := by
    induction m with | zero => simp | succ m ih =>
      rw [Nat.cast_succ, ← add_assoc, ← intervalIntegral.integral_add_adjacent_intervals
        h_lhs_int.intervalIntegrable h_lhs_int.intervalIntegrable,
        ← intervalIntegral.integral_add_adjacent_intervals h_rhs_int.intervalIntegrable
        h_rhs_int.intervalIntegrable, ih, hb_step (m₀ + m)]; ring
  let lo : ℕ → ℝ := fun N ↦ b (-(N : ℤ)); let hi : ℕ → ℝ := fun N ↦ b ((N : ℤ) + 1)
  have hlo : Tendsto lo atTop atBot := (((tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
    (by norm_num : (-2 : ℝ) < 0)).atBot_add (tendsto_const_nhds (x := (-1 : ℝ)))).atBot_mul_const
    ha).congr fun N ↦ by dsimp [lo, b]; push_cast; ring
  have hhi : Tendsto hi atTop atTop := (((tendsto_natCast_atTop_atTop.const_mul_atTop
    (by norm_num : (0 : ℝ) < 2)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).atTop_mul_const
    ha).congr fun N ↦ by dsimp [hi, b]; push_cast; ring
  have hbd0 : ∀ {seq : ℕ → ℝ}, (Tendsto seq atTop atBot ∨ Tendsto seq atTop atTop) →
      Tendsto (fun N ↦ TauCeti.heatKernel t (x - seq N) * g (seq N)) atTop (𝓝 0) :=
    fun {seq} hseq ↦ by
      have hsq : Tendsto (fun N ↦ (x - seq N) ^ 2) atTop atTop := tendsto_atTop_atTop.mpr fun B ↦
        hseq.elim (fun h ↦ let ⟨N₀, hN⟩ := eventually_atTop.mp (tendsto_atBot.mp h (x - max B 1))
          ⟨N₀, fun N k ↦ by have := hN N k; nlinarith [le_max_left B 1, le_max_right B 1]⟩)
          (fun h ↦ let ⟨N₀, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp h (x + max B 1))
            ⟨N₀, fun N k ↦ by have := hN N k; nlinarith [le_max_left B 1, le_max_right B 1]⟩)
      refine squeeze_zero_norm (fun N ↦ ?_) (by simpa using ((Real.tendsto_exp_atBot.comp
        ((tendsto_neg_atTop_atBot.comp hsq).atBot_div_const (by positivity :
          0 < 4 * t))).const_mul (Mg * (4 * Real.pi * t) ^ (-(1 : ℝ) / 2))))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos ht _),
        TauCeti.heatKernel_apply, Module.finrank_self, Real.norm_eq_abs, sq_abs, Nat.cast_one]
      exact (mul_le_mul_of_nonneg_left (hg_bdd _) (by positivity)).trans_eq (by ring)
  have hfun : (fun N ↦ ∫ y in (lo N)..(hi N), deriv (TauCeti.heatKernel t) (x - y) * g y) =
      fun N ↦ (∫ y in (lo N)..(hi N), TauCeti.heatKernel t (x - y) * h y) -
        (TauCeti.heatKernel t (x - hi N) * g (hi N) - TauCeti.heatKernel t (x - lo N) *
          g (lo N)) := funext fun N ↦ by
    have hk : (-(N : ℤ)) + ((2 * N + 1 : ℕ) : ℤ) = (N : ℤ) + 1 := by push_cast; omega
    simpa only [lo, hi, hk] using hb_sum (-(N : ℤ)) (2 * N + 1)
  exact tendsto_nhds_unique (MeasureTheory.intervalIntegral_tendsto_integral h_lhs_int hlo hhi)
    (hfun ▸ by simpa only [sub_zero] using (MeasureTheory.intervalIntegral_tendsto_integral
      h_rhs_int hlo hhi).sub ((hbd0 (Or.inr hhi)).sub (hbd0 (Or.inl hlo))))
private lemma hasDerivAt_signedPeriodicExt_grid {a sgn : ℝ} (ha : 0 < a) {φ φ' : ℝ → ℝ}
    (hφ : ∀ y ∈ Set.Icc (-a) a, HasDerivWithinAt φ (φ' y) (Set.Icc (-a) a) y) :
    ∀ n : ℤ, ∀ y ∈ Set.Ioo ((2 * (n : ℝ) - 1) * a) ((2 * (n : ℝ) + 1) * a),
      HasDerivAt (signedPeriodicExt sgn a φ) (signedPeriodicExt (-sgn) a φ' y) y := by
  intro n y hy; let k : ℤ := n / 2
  have hd0 : HasDerivAt (fun z ↦ z - 4 * a * (k : ℝ)) 1 y := by
    simpa using (hasDerivAt_id y).sub_const (4 * a * (k : ℝ))
  have hpre {r₁ r₂ : ℝ} (h : y - 4 * a * (k : ℝ) ∈ Set.Ioo r₁ r₂) :
      ∀ᶠ z in 𝓝 y, z - 4 * a * (k : ℝ) ∈ Set.Ioo r₁ r₂ :=
    (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds (Ioo_mem_nhds h.1 h.2)
  rcases Int.emod_two_eq_zero_or_one n with h0 | h1
  · have hn : n = 2 * k := by omega
    have hy' : y - 4 * a * (k : ℝ) ∈ Set.Ioo (-a) a := by
      rw [hn] at hy; push_cast at hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    nth_rw 1 [← sub_add_cancel y (4 * a * k)]
    rw [signedPeriodicExt_add_period_mul (-sgn) a φ' k,
      signedPeriodicExt_eq_of_mem_Icc ha (-sgn) φ' (Ioo_subset_Icc_self hy')]
    have hd : HasDerivAt (fun z ↦ φ (z - 4 * a * (k : ℝ))) (φ' (y - 4 * a * (k : ℝ))) y := by
      convert ((hφ _ (Ioo_subset_Icc_self hy')).hasDerivAt (Icc_mem_nhds hy'.1 hy'.2)).comp y
        hd0 using 1 <;> [rfl; ring]
    refine hd.congr_of_eventuallyEq ?_; filter_upwards [hpre hy'] with z hz
    nth_rw 1 [← sub_add_cancel z (4 * a * k)]; rw [signedPeriodicExt_add_period_mul sgn a φ k,
      signedPeriodicExt_eq_of_mem_Icc ha sgn φ (Ioo_subset_Icc_self hz)]
  · have hn : n = 2 * k + 1 := by omega
    have hy' : y - 4 * a * (k : ℝ) ∈ Set.Ioo a (3 * a) := by
      rw [hn] at hy; push_cast at hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    nth_rw 1 [← sub_add_cancel y (4 * a * k)]
    rw [signedPeriodicExt_add_period_mul (-sgn) a φ' k,
      signedPeriodicExt_eq_of_mem_Ioo ha (-sgn) φ' hy']
    have hd : HasDerivAt (fun z ↦ sgn * φ (2 * a - (z - 4 * a * (k : ℝ))))
        (-sgn * φ' (2 * a - (y - 4 * a * (k : ℝ)))) y := by
      convert (((hφ _ (Ioo_subset_Icc_self ⟨by linarith [hy'.2], by linarith [hy'.1]⟩)).hasDerivAt
        (Icc_mem_nhds (by linarith [hy'.2]) (by linarith [hy'.1]))).comp y
        (hd0.const_sub (2 * a))).const_mul sgn using 1 <;> [rfl; ring]
    refine hd.congr_of_eventuallyEq ?_; filter_upwards [hpre hy'] with z hz
    nth_rw 1 [← sub_add_cancel z (4 * a * k)]; rw [signedPeriodicExt_add_period_mul sgn a φ k,
      signedPeriodicExt_eq_of_mem_Ioo ha sgn φ hz]
private lemma deriv_heatKernel_conv_signed_eq {a t sgn : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hsgn : |sgn| = 1) {φ φ' : ℝ → ℝ}
    (hφ : ∀ y ∈ Set.Icc (-a) a, HasDerivWithinAt φ (φ' y) (Set.Icc (-a) a) y)
    (hφ'_cont : ContinuousOn φ' (Set.Icc (-a) a)) (h1 : φ a = sgn * φ a)
    (h2 : φ (-a) = sgn * φ (-a)) (x : ℝ) :
    deriv (fun z ↦ (TauCeti.heatKernel t ⋆ signedPeriodicExt sgn a φ) z) x =
      (TauCeti.heatKernel t ⋆ signedPeriodicExt (-sgn) a φ') x := by
  have hφ_cont : ContinuousOn φ (Set.Icc (-a) a) := fun y hy ↦ (hφ y hy).continuousWithinAt
  obtain ⟨Mg, hMg⟩ := exists_abs_bound_Icc hφ_cont
  obtain ⟨Mh, hMh⟩ := exists_abs_bound_Icc hφ'_cont
  have hg_cont := continuous_signedPeriodicExt ha hφ_cont h1 h2
  have hibp := integral_deriv_heatKernel_mul_eq_integral_heatKernel_mul ha ht hg_cont
    (abs_signedPeriodicExt_le ha hsgn hMg) (aestronglyMeasurable_signedPeriodicExt ha hφ'_cont)
    (abs_signedPeriodicExt_le ha (by simpa [abs_neg] using hsgn) hMh)
    (hasDerivAt_signedPeriodicExt_grid ha hφ) x
  rw [deriv_heatKernel_conv_eq_integral ht hg_cont.aestronglyMeasurable
    (abs_signedPeriodicExt_le ha hsgn hMg) x, hibp, MeasureTheory.convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← integral_sub_left_eq_self
    (fun y ↦ TauCeti.heatKernel t y * signedPeriodicExt (-sgn) a φ' (x - y)) volume x]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [sub_sub_cancel])
private lemma contDiffOn_Icc_deriv_props {a : ℝ} (ha : 0 < a) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Set.Icc (-a) a)) :
    (∀ y ∈ Set.Icc (-a) a,
      HasDerivWithinAt φ (derivWithin φ (Set.Icc (-a) a) y) (Set.Icc (-a) a) y) ∧
    ContinuousOn (derivWithin φ (Set.Icc (-a) a)) (Set.Icc (-a) a) ∧
    ∀ y ∈ Set.Ioo (-a) a, derivWithin φ (Set.Icc (-a) a) y = deriv φ y :=
  ⟨fun y hy ↦ (hφ.differentiableOn one_ne_zero y hy).hasDerivWithinAt,
    hφ.continuousOn_derivWithin (uniqueDiffOn_Icc (by linarith)) le_rfl, fun y hy ↦
    ((hφ.differentiableOn one_ne_zero y (Ioo_subset_Icc_self hy)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hy.1 hy.2)).deriv.symm⟩

/-- Integration by parts for `dirichletHeatSemigroup` using `HasDerivWithinAt`. -/
theorem dirichletHeatSemigroup_hasDerivWithinAt_eq_grad {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {φ φ' : ℝ → ℝ}
    (hφ : ∀ y ∈ Set.Icc (-a) a, HasDerivWithinAt φ (φ' y) (Set.Icc (-a) a) y)
    (hφ'_cont : ContinuousOn φ' (Set.Icc (-a) a)) (x : ℝ) :
    dirichletHeatSemigroup a t φ' x = dirichletHeatSemigroupGrad a t φ x := by
  rw [dirichletHeatSemigroup_eq_heatKernel_conv ha ht hφ'_cont x, oddPeriodicExt_eq_signed]
  dsimp only [dirichletHeatSemigroupGrad]; rw [evenPeriodicExt_eq_signed]
  exact (deriv_heatKernel_conv_signed_eq ha ht (by norm_num) hφ hφ'_cont (by ring)
    (by ring) x).symm

/-- **Dirichlet semigroup IBP (`\eqref{eq:rePa}` bridge)**: for $C^1$ $\varphi$ on $[-a, a]$,
`dirichletHeatSemigroup a t (deriv φ) x = dirichletHeatSemigroupGrad a t φ x`. -/
theorem dirichletHeatSemigroup_deriv_eq_grad {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Set.Icc (-a) a)) (x : ℝ) :
    dirichletHeatSemigroup a t (deriv φ) x = dirichletHeatSemigroupGrad a t φ x := by
  obtain ⟨hφ', hφ'_cont, hφ'_eq⟩ := contDiffOn_Icc_deriv_props ha hφ
  rw [dirichletHeatSemigroup_congr_Ioo ha ht (fun y hy ↦ (hφ'_eq y hy).symm) x]
  exact dirichletHeatSemigroup_hasDerivWithinAt_eq_grad ha ht hφ' hφ'_cont x

theorem deriv_dirichletHeatSemigroup_eq_neumann_of_hasDerivWithinAt {a t : ℝ} (ha : 0 < a)
    (ht : 0 < t) {φ φ' : ℝ → ℝ}
    (hφ : ∀ y ∈ Set.Icc (-a) a, HasDerivWithinAt φ (φ' y) (Set.Icc (-a) a) y)
    (hφ'_cont : ContinuousOn φ' (Set.Icc (-a) a)) (hneg : φ (-a) = 0) (hpos : φ a = 0) (x : ℝ) :
    deriv (fun z ↦ dirichletHeatSemigroup a t φ z) x = neumannHeatSemigroup a t φ' x := by
  have hφ_cont : ContinuousOn φ (Set.Icc (-a) a) := fun y hy ↦ (hφ y hy).continuousWithinAt
  rw [show (fun z ↦ dirichletHeatSemigroup a t φ z) = fun z ↦ (TauCeti.heatKernel t ⋆
      signedPeriodicExt (-1) a φ) z from funext fun z ↦ by
    rw [dirichletHeatSemigroup_eq_heatKernel_conv ha ht hφ_cont z, oddPeriodicExt_eq_signed],
    neumannHeatSemigroup_eq_heatKernel_conv ha ht hφ'_cont x, evenPeriodicExt_eq_signed]
  have hibp := deriv_heatKernel_conv_signed_eq (sgn := -1) ha ht (by norm_num) hφ hφ'_cont
    (by simp [hpos]) (by simp [hneg]) x
  rwa [neg_neg] at hibp

/-- **Spatial derivative commutation**: $\partial_x (e^{t\Delta}\varphi)(x) =
e_N^{t\Delta}(\varphi')(x)$ when $\varphi \in C^1([-a, a])$ and $\varphi(\pm a) = 0$. -/
theorem deriv_dirichletHeatSemigroup_eq_neumann {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Set.Icc (-a) a))
    (hneg : φ (-a) = 0) (hpos : φ a = 0) (x : ℝ) :
    deriv (fun z ↦ dirichletHeatSemigroup a t φ z) x = neumannHeatSemigroup a t (deriv φ) x := by
  obtain ⟨hφ', hφ'_cont, hφ'_eq⟩ := contDiffOn_Icc_deriv_props ha hφ
  rw [deriv_dirichletHeatSemigroup_eq_neumann_of_hasDerivWithinAt ha ht hφ' hφ'_cont hneg hpos x]
  dsimp only [neumannHeatSemigroup]; simp only [ht, ↓reduceIte]
  exact intervalIntegral_congr_Ioo (by linarith) fun y hy ↦ by rw [hφ'_eq y hy]

private lemma abs_le_of_Ioo_of_continuousOn {a M : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Set.Icc (-a) a)) (hbd : ∀ y ∈ Set.Ioo (-a) a, |ψ y| ≤ M) :
    ∀ y ∈ Set.Icc (-a) a, |ψ y| ≤ M := fun y hy ↦ by
  have himg := (closure_Ioo (by linarith : -a ≠ a) ▸ hψ.abs :
    ContinuousOn (fun z ↦ |ψ z|) (closure (Set.Ioo (-a) a))).image_closure
  rw [closure_Ioo (by linarith : -a ≠ a)] at himg
  exact (isClosed_Iic.closure_subset_iff.mpr (Set.image_subset_iff.mpr fun z hz ↦
    by simpa using hbd z hz)) (himg ⟨y, hy, rfl⟩)

/-- Uniform gradient bound $|\partial_x (e^{t\Delta}\varphi)(x)| \le M$ when $\varphi \in C^1$,
$\varphi(\pm a) = 0$, and $|\varphi'| \le M$ on $[-a, a]$. -/
theorem abs_deriv_dirichletHeatSemigroup_le_of_deriv {a t M : ℝ} (ha : 0 < a) (ht : 0 ≤ t)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Set.Icc (-a) a)) (hneg : φ (-a) = 0) (hpos : φ a = 0)
    (hφ'_bd : ∀ y ∈ Set.Icc (-a) a, |deriv φ y| ≤ M) {x : ℝ} (hx : x ∈ Set.Ioo (-a) a) :
    |deriv (fun z ↦ dirichletHeatSemigroup a t φ z) x| ≤ M := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [show (fun z ↦ dirichletHeatSemigroup a 0 φ z) = φ from funext fun _ ↦ by
      rw [dirichletHeatSemigroup_def]; simp]; exact hφ'_bd x (Ioo_subset_Icc_self hx)
  · obtain ⟨hφ', hφ'_cont, hφ'_eq⟩ := contDiffOn_Icc_deriv_props ha hφ
    rw [deriv_dirichletHeatSemigroup_eq_neumann_of_hasDerivWithinAt ha ht_pos hφ' hφ'_cont hneg
      hpos x]
    exact neumannHeatSemigroup_sup_le ha ht_pos.le hφ'_cont (abs_le_of_Ioo_of_continuousOn ha
      hφ'_cont fun z hz ↦ by rw [hφ'_eq z hz]; exact hφ'_bd z (Ioo_subset_Icc_self hz)) hx

private lemma derivWithin_derivWithin_eq_iteratedDeriv_two {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ (Set.Icc (-a) a)) {y : ℝ} (hy : y ∈ Set.Ioo (-a) a) :
    derivWithin (derivWithin ψ (Set.Icc (-a) a)) (Set.Icc (-a) a) y = iteratedDeriv 2 ψ y := by
  obtain ⟨_, _, h1_eq⟩ := contDiffOn_Icc_deriv_props ha (hψ.of_le (by norm_cast))
  obtain ⟨_, _, h2_eq⟩ := contDiffOn_Icc_deriv_props ha
    (hψ.derivWithin (uniqueDiffOn_Icc (by linarith : -a < a)) (by norm_num))
  rw [h2_eq y hy, Filter.EventuallyEq.deriv_eq (eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) h1_eq),
    iteratedDeriv_succ, iteratedDeriv_one]

/-- **Second spatial derivative commutation**: $\partial_{xx}(e^{t\Delta}\varphi)(x) =
(e^{t\Delta}\varphi'')(x)$ for $\varphi \in C^2([-a, a])$ with $\varphi(\pm a) = 0$. -/
theorem iteratedDeriv_two_dirichletHeatSemigroup_eq {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Set.Icc (-a) a))
    (hneg : φ (-a) = 0) (hpos : φ a = 0) (x : ℝ) :
    iteratedDeriv 2 (fun z ↦ dirichletHeatSemigroup a t φ z) x =
      dirichletHeatSemigroup a t (iteratedDeriv 2 φ) x := by
  obtain ⟨hφ₁, _, _⟩ := contDiffOn_Icc_deriv_props ha (hφ.of_le (by norm_cast))
  have hφ₁_c1 : ContDiffOn ℝ 1 (derivWithin φ (Set.Icc (-a) a)) (Set.Icc (-a) a) :=
    hφ.derivWithin (uniqueDiffOn_Icc (by linarith : -a < a)) (by norm_num)
  obtain ⟨_, _, hφ₂_eq⟩ := contDiffOn_Icc_deriv_props ha hφ₁_c1
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  change deriv (fun z ↦ deriv (fun w ↦ dirichletHeatSemigroup a t φ w) z) x = _
  rw [show (fun z ↦ deriv (fun w ↦ dirichletHeatSemigroup a t φ w) z) =
      fun z ↦ (TauCeti.heatKernel t ⋆ evenPeriodicExt a (derivWithin φ (Set.Icc (-a) a))) z from
    funext fun z ↦ by rw [deriv_dirichletHeatSemigroup_eq_neumann_of_hasDerivWithinAt ha ht hφ₁
      hφ₁_c1.continuousOn hneg hpos z, neumannHeatSemigroup_eq_heatKernel_conv ha ht
      hφ₁_c1.continuousOn z]]
  change dirichletHeatSemigroupGrad a t (derivWithin φ (Set.Icc (-a) a)) x = _
  rw [← dirichletHeatSemigroup_deriv_eq_grad ha ht hφ₁_c1 x]
  exact dirichletHeatSemigroup_congr_Ioo ha ht (fun y hy ↦ by
    rw [← hφ₂_eq y hy, derivWithin_derivWithin_eq_iteratedDeriv_two ha hφ hy]) x

/-! ### 1D Dirichlet Duhamel formula -/

private lemma continuousOn_slice {a T₀ : ℝ} {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀))
    (s : ℝ) (hs : s ∈ Set.Icc 0 T₀) : ContinuousOn (fun y ↦ G y s) (Set.Icc (-a) a) :=
  hG.comp (continuousOn_id.prodMk continuousOn_const) fun _ hy ↦ ⟨hy, hs⟩
private lemma dirichletHeatSemigroup_const_mul {a t c : ℝ} (ht : 0 ≤ t) (φ : ℝ → ℝ) (x : ℝ) :
    dirichletHeatSemigroup a t (fun y ↦ c * φ y) x = c * dirichletHeatSemigroup a t φ x := by
  rw [dirichletHeatSemigroup_def]; rcases eq_or_lt_of_le ht with rfl | ht_pos; · simp
  simp only [ht_pos, ↓reduceIte, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ mul_left_comm _ _ _
private lemma tendsto_dirichletHeatSemigroup_sub_fixed {a t s₀ : ℝ} (ha : 0 < a) (hs₀ : s₀ < t)
    {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Set.Icc (-a) a)) (x : ℝ) :
    Tendsto (fun s ↦ dirichletHeatSemigroup a (t - s) ψ x) (𝓝 s₀)
      (𝓝 (dirichletHeatSemigroup a (t - s₀) ψ x)) := by
  obtain ⟨M, hM⟩ := exists_abs_bound_Icc hψ
  have hd := TauCeti.hasDerivAt_heatKernel_convolution (E := ℝ) (sub_pos.mpr hs₀)
    (ae_of_all _ fun y ↦ Real.norm_eq_abs _ ▸ abs_oddPeriodicExt_le ha hM y) x
  rw [dirichletHeatSemigroup_eq_heatKernel_conv ha (sub_pos.mpr hs₀) hψ x]
  exact (hd.continuousAt.comp (continuousAt_const.sub continuousAt_id)).tendsto.congr'
    (eventually_of_mem (Iio_mem_nhds hs₀) fun s hs ↦
      (dirichletHeatSemigroup_eq_heatKernel_conv ha (sub_pos.mpr hs) hψ x).symm)
private lemma tendsto_dirichletHeatSemigroup_sub_diff_zero {a T₀ t s₀ : ℝ} (ha : 0 < a)
    (ht : t ≤ T₀) (hs₀ : s₀ ∈ Set.Icc 0 t) {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀))
    {x : ℝ} (hx : x ∈ Set.Ioo (-a) a) :
    Tendsto (fun s ↦ dirichletHeatSemigroup a (t - s) (fun y ↦ G y s - G y s₀) x)
      (𝓝[Set.Icc 0 t] s₀) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hbd⟩ := Metric.uniformContinuousOn_iff.mp ((isCompact_Icc.prod
    isCompact_Icc).uniformContinuousOn_of_continuous hG) (ε / 2) (half_pos hε)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s₀ hδ)]
    with s hs hball; rw [Real.dist_eq, sub_zero]
  have hd : dist (s, s) (s₀, s₀) < δ := by simpa [Prod.dist_eq] using Metric.mem_ball.mp hball
  exact (dirichletHeatSemigroup_sup_le ha (sub_nonneg.mpr hs.2) (half_pos hε).le
    ((continuousOn_slice hG s ⟨hs.1, hs.2.trans ht⟩).sub (continuousOn_slice hG s₀
      ⟨hs₀.1, hs₀.2.trans ht⟩)) (fun y hy ↦ (Real.dist_eq _ _ ▸ hbd (y, s) ⟨hy, hs.1,
      hs.2.trans ht⟩ (y, s₀) ⟨hy, hs₀.1, hs₀.2.trans ht⟩ (by simpa [Prod.dist_eq] using hd)).le)
    hx).trans_lt (half_lt_self hε)
private lemma tendsto_dirichletHeatSemigroup_sub_of_continuousOn {a T₀ t s₀ : ℝ} (ha : 0 < a)
    (ht_le : t ≤ T₀) (hs₀ : s₀ ∈ Set.Ico 0 t) {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀))
    {x : ℝ} (hx : x ∈ Set.Ioo (-a) a) :
    Tendsto (fun s ↦ dirichletHeatSemigroup a (t - s) (fun y ↦ G y s) x) (𝓝[Set.Icc 0 t] s₀)
      (𝓝 (dirichletHeatSemigroup a (t - s₀) (fun y ↦ G y s₀) x)) := by
  have hs₀_T : s₀ ∈ Set.Icc 0 T₀ := ⟨hs₀.1, hs₀.2.le.trans ht_le⟩
  have hsum := (tendsto_dirichletHeatSemigroup_sub_diff_zero ha ht_le ⟨hs₀.1, hs₀.2.le⟩ hG hx).add
    ((tendsto_dirichletHeatSemigroup_sub_fixed ha hs₀.2 (continuousOn_slice hG s₀ hs₀_T) x
      ).mono_left nhdsWithin_le_nhds)
  rw [zero_add] at hsum; refine hsum.congr' (eventually_of_mem self_mem_nhdsWithin fun s hs ↦ ?_)
  rw [dirichletHeatSemigroup_sub ha (sub_nonneg.mpr hs.2) (continuousOn_slice hG s
    ⟨hs.1, hs.2.trans ht_le⟩) (continuousOn_slice hG s₀ hs₀_T) x, sub_add_cancel]

/-- **1D Dirichlet Duhamel formula** on $(-a, a) \times [0, T_0]$ for classical solutions of
$\varphi_s - \varphi_{yy} = F$ with $\varphi(\pm a, \cdot) = 0$. -/
theorem duhamel_formula_of_dirichlet {a T₀ : ℝ} (ha : 0 < a) {φ φ_s F : ℝ → ℝ → ℝ}
    (hφ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ φ p.1 p.2) (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀))
    (hφ_neg : ∀ s ∈ Set.Icc 0 T₀, φ (-a) s = 0) (hφ_pos : ∀ s ∈ Set.Icc 0 T₀, φ a s = 0)
    (hφ_c2 : ∀ s ∈ Set.Ioo 0 T₀, ContDiffOn ℝ 2 (fun y ↦ φ y s) (Set.Icc (-a) a))
    (hφ_s : ∀ y ∈ Set.Ioo (-a) a, ∀ s ∈ Set.Ioo 0 T₀, HasDerivAt (fun τ ↦ φ y τ) (φ_s y s) s)
    (hφ_s_cont : ContinuousOn (fun p : ℝ × ℝ ↦ φ_s p.1 p.2) (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀))
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀))
    (hpde : ∀ s ∈ Set.Ioo 0 T₀, ∀ y ∈ Set.Ioo (-a) a,
      φ_s y s - iteratedDeriv 2 (fun z ↦ φ z s) y = F y s) :
    ∀ t ∈ Set.Icc 0 T₀, ∀ x ∈ Set.Ioo (-a) a,
      φ x t = dirichletHeatSemigroup a t (fun y ↦ φ y 0) x +
        ∫ s in (0 : ℝ)..t, dirichletHeatSemigroup a (t - s) (fun y ↦ F y s) x := by
  intro t ht x hx; rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [dirichletHeatSemigroup_def]
  let Φ : ℝ → ℝ := fun s ↦ dirichletHeatSemigroup a (t - s) (fun y ↦ φ y s) x
  let Ψ : ℝ → ℝ := fun s ↦ dirichletHeatSemigroup a (t - s) (fun y ↦ F y s) x
  have hφ_sl := continuousOn_slice hφ_cont; have hφs_sl := continuousOn_slice hφ_s_cont
  have ha_lim : Tendsto Φ (𝓝[>] 0) (𝓝 (dirichletHeatSemigroup a t (fun y ↦ φ y 0) x)) := by
    simpa only [Function.comp_def, id_eq, sub_zero] using
      (tendsto_dirichletHeatSemigroup_sub_of_continuousOn ha ht.2 ⟨le_rfl, ht_pos⟩
        hφ_cont hx).comp (tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds,
          mem_of_superset (Ioo_mem_nhdsGT ht_pos) Set.Ioo_subset_Icc_self⟩)
  have hb_lim : Tendsto Φ (𝓝[<] t) (𝓝 (φ x t)) := by
    obtain ⟨Mt, hMt⟩ := exists_abs_bound_Icc (hφ_sl t ht)
    have hgt := continuous_oddPeriodicExt ha (hφ_sl t ht) (hφ_neg t ht) (hφ_pos t ht)
    have htau := TauCeti.tendsto_heatKernel_convolution (E := ℝ) hgt.aestronglyMeasurable
      (ae_of_all _ fun y ↦ Real.norm_eq_abs _ ▸ abs_oddPeriodicExt_le ha hMt y)
      (hgt.continuousAt (x := x))
    rw [oddPeriodicExt_eq_of_mem_Icc ha _ (Ioo_subset_Icc_self hx)] at htau
    have hts₀ : Tendsto (fun s ↦ t - s) (𝓝[<] t) (𝓝 0) := by
      have h : Tendsto (fun s ↦ t - s) (𝓝[<] t) (𝓝 (t - t)) :=
        tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
      simpa [sub_self] using h
    have hdiff := (tendsto_dirichletHeatSemigroup_sub_diff_zero ha ht.2 ⟨ht.1, le_rfl⟩ hφ_cont
      hx).comp (tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds,
        mem_of_superset (Ioo_mem_nhdsLT ht_pos) Set.Ioo_subset_Icc_self⟩)
    have hconv := htau.comp ((tendsto_nhdsWithin_iff.mpr ⟨hts₀, mem_of_superset
      self_mem_nhdsWithin fun _ hs ↦ sub_pos.mpr hs⟩).prodMk tendsto_const_nhds)
    simpa only [zero_add] using (hdiff.add hconv).congr' (eventually_of_mem (Ioo_mem_nhdsLT
      ht_pos) fun s hs ↦ by
      dsimp only [Function.comp_apply, id_eq]
      rw [← dirichletHeatSemigroup_eq_heatKernel_conv ha (sub_pos.mpr hs.2)
        (hφ_sl t ht) x, dirichletHeatSemigroup_sub ha (sub_pos.mpr hs.2).le
        (hφ_sl s ⟨hs.1.le, hs.2.le.trans ht.2⟩) (hφ_sl t ht) x, sub_add_cancel])
  have hint : IntervalIntegrable Ψ volume 0 t := by
    have hΨ_cont : ContinuousOn Ψ (Set.Ioo 0 t) := fun s₀ hs₀ ↦ ContinuousAt.continuousWithinAt
      ((tendsto_dirichletHeatSemigroup_sub_of_continuousOn ha ht.2 ⟨hs₀.1.le, hs₀.2⟩
        hF_cont hx).comp (tendsto_nhdsWithin_iff.mpr ⟨tendsto_id, Icc_mem_nhds hs₀.1 hs₀.2⟩))
    obtain ⟨MF, hMF⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF_cont
    have hΨ_meas : AEStronglyMeasurable Ψ (volume.restrict (Set.uIoc 0 t)) := by
      have h1 := hΨ_cont.aestronglyMeasurable (μ := volume) measurableSet_Ioo
      rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← uIoc_of_le ht_pos.le] at h1
    refine (intervalIntegrable_const (c := max MF 0)).mono_fun' hΨ_meas
      (ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦ ?_)
    rw [uIoc_of_le ht_pos.le] at hs; dsimp only; rw [Real.norm_eq_abs]
    exact dirichletHeatSemigroup_sup_le ha (sub_nonneg.mpr hs.2) (le_max_right _ _)
      (continuousOn_slice hF_cont s ⟨hs.1.le, hs.2.trans ht.2⟩) (fun y hy ↦ (Real.norm_eq_abs _ ▸
      hMF (y, s) ⟨hy, hs.1.le, hs.2.trans ht.2⟩).trans (le_max_left _ _)) hx
  have hφs_unif := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hφ_s_cont
  have hderiv : ∀ s₀ ∈ Set.Ioo 0 t, HasDerivAt Φ (Ψ s₀) s₀ := fun s₀ hs₀ ↦ by
    have hs₀_T₀ : s₀ ∈ Set.Ioo 0 T₀ := ⟨hs₀.1, hs₀.2.trans_le ht.2⟩
    have hs₀_cc := Ioo_subset_Icc_self hs₀_T₀; have hts₀ := sub_pos.mpr hs₀.2
    obtain ⟨M₀, hM₀⟩ := exists_abs_bound_Icc (hφ_sl s₀ hs₀_cc)
    have hf₂ : HasDerivAt (fun s ↦ dirichletHeatSemigroup a (t - s) (fun y ↦ φ y s₀) x)
        (-dirichletHeatSemigroup a (t - s₀) (iteratedDeriv 2 fun y ↦ φ y s₀) x) s₀ := by
      have hd := (TauCeti.hasDerivAt_heatKernel_convolution (E := ℝ) hts₀
        (ae_of_all _ fun y ↦
          Real.norm_eq_abs _ ▸ abs_oddPeriodicExt_le ha hM₀ y) x).comp s₀
        (by simpa using (hasDerivAt_id s₀).const_sub t)
      rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, show (TauCeti.heatKernel (t - s₀) ⋆
        oddPeriodicExt a (fun y ↦ φ y s₀)) = fun z ↦ dirichletHeatSemigroup a (t - s₀)
        (fun y ↦ φ y s₀) z from funext fun z ↦ (dirichletHeatSemigroup_eq_heatKernel_conv ha hts₀
        (hφ_sl s₀ hs₀_cc) z).symm, iteratedDeriv_two_dirichletHeatSemigroup_eq ha hts₀
        (hφ_c2 s₀ hs₀_T₀) (hφ_neg s₀ hs₀_cc) (hφ_pos s₀ hs₀_cc) x, mul_neg_one] at hd
      exact hd.congr_of_eventuallyEq (eventually_of_mem (Iio_mem_nhds hs₀.2) fun s hs ↦
        dirichletHeatSemigroup_eq_heatKernel_conv ha (sub_pos.mpr hs) (hφ_sl s₀ hs₀_cc) x)
    let f₁ : ℝ → ℝ := fun s ↦ dirichletHeatSemigroup a (t - s) (fun y ↦ φ y s - φ y s₀) x
    have hf₁ : HasDerivAt f₁ (dirichletHeatSemigroup a (t - s₀) (fun y ↦ φ_s y s₀) x) s₀ := by
      let gslope (s y : ℝ) : ℝ := (φ y s - φ y s₀) / (s - s₀) - φ_s y s₀
      have hg_cont : ∀ s ∈ Set.Ioo 0 t, ContinuousOn (gslope s) (Set.Icc (-a) a) := fun s hs ↦
        (((hφ_sl s ⟨hs.1.le, hs.2.le.trans ht.2⟩).sub (hφ_sl s₀ hs₀_cc)).div_const _).sub
          (hφs_sl s₀ hs₀_cc)
      rw [hasDerivAt_iff_tendsto_slope]
      have hrem : Tendsto (fun s ↦ dirichletHeatSemigroup a (t - s) (gslope s) x)
          (𝓝[≠] s₀) (𝓝 0) := by
        rw [Metric.tendsto_nhds]; intro ε hε
        obtain ⟨δ, hδ, hφs_bd⟩ := Metric.uniformContinuousOn_iff.mp hφs_unif (ε / 2) (half_pos hε)
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hs₀.1
          hs₀.2), mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s₀ hδ)] with s hne hs_oo
          hs_ball; rw [Real.dist_eq, sub_zero]
        refine (dirichletHeatSemigroup_sup_le ha (sub_nonneg.mpr hs_oo.2.le) (half_pos hε).le
          (hg_cont s hs_oo) (abs_le_of_Ioo_of_continuousOn ha (hg_cont s hs_oo) fun y hy ↦ ?_)
          hx).trans_lt (half_lt_self hε)
        let S : Set ℝ := Set.Ioo (s₀ - δ) (s₀ + δ) ∩ Set.Ioo 0 t
        have hs_dist := abs_lt.mp (by simpa [Real.dist_eq] using Metric.mem_ball.mp hs_ball)
        have hdτ : ∀ τ ∈ S, HasDerivAt (fun τ ↦ φ y τ - τ * φ_s y s₀) (φ_s y τ - φ_s y s₀) τ :=
          fun τ hτ ↦ (hφ_s y hy τ ⟨hτ.2.1, hτ.2.2.trans_le ht.2⟩).fun_sub
            (by simpa using (hasDerivAt_id τ).mul_const (φ_s y s₀))
        have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := S) (C := ε / 2)
          (f := fun τ ↦ φ y τ - τ * φ_s y s₀) (fun τ hτ ↦ (hdτ τ hτ).differentiableAt)
          (fun τ hτ ↦ by
            rw [(hdτ τ hτ).deriv, Real.norm_eq_abs]
            have hd_lt : dist (y, τ) (y, s₀) < δ := by
              simpa [Prod.dist_eq, max_eq_right dist_nonneg, Real.dist_eq] using
                abs_lt.mpr ⟨by linarith [hτ.1.1], by linarith [hτ.1.2]⟩
            exact (Real.dist_eq _ _ ▸ hφs_bd (y, τ) ⟨Ioo_subset_Icc_self hy, hτ.2.1.le,
              hτ.2.2.le.trans ht.2⟩ (y, s₀) ⟨Ioo_subset_Icc_self hy, hs₀_cc⟩ hd_lt).le)
          ((convex_Ioo (s₀ - δ) (s₀ + δ)).inter (convex_Ioo 0 t)) ⟨⟨by linarith, by linarith⟩,
            hs₀⟩ ⟨⟨by linarith [hs_dist.1], by linarith [hs_dist.2]⟩, hs_oo⟩
        simp only [Real.norm_eq_abs] at hmv; rw [show (φ y s - s * φ_s y s₀) -
          (φ y s₀ - s₀ * φ_s y s₀) = gslope s y * (s - s₀) by
          dsimp only [gslope]; field_simp [sub_ne_zero.mpr hne]; ring, abs_mul] at hmv
        exact le_of_mul_le_mul_right hmv (abs_pos.mpr (sub_ne_zero.mpr hne))
      have hsum := hrem.add ((tendsto_dirichletHeatSemigroup_sub_fixed ha hs₀.2
        (hφs_sl s₀ hs₀_cc) x).mono_left (nhdsWithin_le_nhds (s := {s₀}ᶜ)))
      rw [zero_add] at hsum; refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hs₀.1
        hs₀.2)] with s _ hs_oo; have hts_nn := sub_nonneg.mpr hs_oo.2.le
      have hf₁_zero : f₁ s₀ = 0 := abs_nonpos_iff.mp (by
        simpa [f₁] using dirichletHeatSemigroup_sup_le ha hts₀.le le_rfl
          (continuousOn_const (c := (0 : ℝ))) (fun _ _ ↦ by norm_num) hx)
      rw [← dirichletHeatSemigroup_add ha hts_nn (hg_cont s hs_oo) (hφs_sl s₀ hs₀_cc) x,
        slope_def_field, hf₁_zero, sub_zero, div_eq_inv_mul, ← dirichletHeatSemigroup_const_mul
        (c := (s - s₀)⁻¹) hts_nn (fun y ↦ φ y s - φ y s₀) x]
      congr 1; ext y; dsimp only [gslope]; ring
    have hud := uniqueDiffOn_Icc (by linarith : -a < a)
    have hφ₂ : ∀ y ∈ Set.Ioo (-a) a,
        derivWithin (derivWithin (fun z ↦ φ z s₀) (Set.Icc (-a) a)) (Set.Icc (-a) a) y =
          iteratedDeriv 2 (fun z ↦ φ z s₀) y :=
      fun y hy ↦ derivWithin_derivWithin_eq_iteratedDeriv_two ha (hφ_c2 s₀ hs₀_T₀) hy
    have hΨ_eq : dirichletHeatSemigroup a (t - s₀) (fun y ↦ φ_s y s₀) x -
        dirichletHeatSemigroup a (t - s₀) (iteratedDeriv 2 fun y ↦ φ y s₀) x = Ψ s₀ := by
      rw [dirichletHeatSemigroup_congr_Ioo ha hts₀ (fun y hy ↦ (hφ₂ y hy).symm) x,
        ← dirichletHeatSemigroup_sub ha hts₀.le (hφs_sl s₀ hs₀_cc)
          (((hφ_c2 s₀ hs₀_T₀).derivWithin hud (by norm_num)).continuousOn_derivWithin hud le_rfl)
          x]
      exact dirichletHeatSemigroup_congr_Ioo ha hts₀
        (fun y hy ↦ by rw [hφ₂ y hy, hpde s₀ hs₀_T₀ y hy]) x
    rw [← hΨ_eq]; refine ((hf₁.add hf₂).congr_of_eventuallyEq (eventually_of_mem
      (Ioo_mem_nhds hs₀.1 hs₀.2) fun s hs ↦ by
        dsimp [Φ, f₁]; rw [dirichletHeatSemigroup_sub ha (sub_nonneg.mpr hs.2.le)
          (hφ_sl s ⟨hs.1.le, hs.2.le.trans ht.2⟩) (hφ_sl s₀ hs₀_cc) x, sub_add_cancel])).congr_deriv
      (sub_eq_add_neg _ _)
  linarith only [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht_pos hderiv hint
    ha_lim hb_lim]

end PeriodicExtensionsAndGrad
end Papers.arxiv_1403_7547
