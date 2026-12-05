module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anhui Gu, Yangrong Li, Jia Li, "A random
   attractor for stochastic porous media equations on infinite lattices", arXiv:1409.5938v2,
   https://arxiv.org/abs/1409.5938. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicCutoffs
public import Papers.arxiv_1409_5938.StochasticRDS
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Pullback Absorbing Set, Asymptotic Nullity, and Global Random Attractor

Section 4 of `arXiv:1409.5938v2`: pullback dissipation inequality Eq. (4.1), tempered absorbing
radius `absorbingRadius` (Eq. (4.2)) and closed absorbing random set `absorbingSet`
(Eq. (4.4)), pullback absorption (Lemma 4.2 and Eq. (4.3)), smooth
cutoff asymptotic nullity (Lemma 4.3), main existence and uniqueness of a
global random attractor for `porousRDS` (Theorem 4.1), conjugated random
attractor for `conjugatedPorousRDS`, and an explicit non-vacuity witness, under standard Lean
axioms.

## Main declarations

* `porousRDS_pullback_norm_sq_add_integrals_le`, `porousRDS_pullback_norm_sq_le`: pullback
  energy dissipation inequality Eq. (4.1).
* `absorbingRadiusSq`, `absorbingRadius`, `absorbingSet`, `isTemperedRV_absorbingRadius`,
  `isTemperedRandomSet_absorbingSet`: Eqs. (4.2) and (4.4) tempered absorbing ball.
* `tendsto_pullback_absorbing_decay`, `isPullbackAbsorbing_absorbingSet`: Eq. (4.3) and
  Lemma 4.2.
* `smoothCutoff`, `latticeCutoff`, `isRandomAsymptoticallyNullAt_porousRDS`,
  `isRandomAsymptoticallyNull_porousRDS`: Lemma 4.3.
* `main_random_attractor`, `main_random_attractor_strict`: Theorem 4.1 —
  unique strict global random attractor for `porousRDS` given by `randomOmegaLimit`.
* `conjugatedPorousRDS_random_attractor`: conjugated attractor for `conjugatedPorousRDS`.
* `nonvacuity_powSign2_attractor`: explicit non-trivial `p = 2, g ≠ 0` witness proving the
  attractor fibers are nonempty everywhere and `A (0 : TemperedWienerPath) ≠ {0}`.

## Source correspondence

* Pullback absorption, Eqs. (4.1)–(4.4), and Lemma 4.2
  (`Porous_Media_lattice_v2-arxiv.tex`, lines 704–795).
* Smooth cutoff, Lemma 4.3, and Theorem 4.1
  (`Porous_Media_lattice_v2-arxiv.tex`, lines 690–703, 798–968).

## Formalization Notes

* Equations (4.1) and (4.9) write unshifted `e^{-λ s}` kernels on the integral
  terms and coefficient `λ` rather than `λ / 2` on the `L²` integral; our bounds use the corrected
  `e^{-λ (t - s)}` kernels and `λ / 2` coefficient from `DeterministicFlow`.
* In Lemma 4.3, the second integral estimate (line 946) prints `2 c_0 c_1 / (λ N)`, matching the
  `2 λ` coefficient on the `p + 1` dissipation integral in Eq. (4.1), while the first integral
  estimate (line 935) writes `4 c_0 c_1 / (λ N)` assuming coefficient `λ`; under the rigorous
  `λ / 2` dissipation coefficient on the `L²` integral, our proof applies
  `tsum_cutoff_mul_sq_le_of_isPorousSolutionOn_bound` to bound both cutoff commutator integrals
  jointly with exact factor `8 * δ * c₁ / lam`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_1409_5938

/-! ### 1. Pullback Energy Bound (Eq. (4.1)) and Absorbing Ball (Eqs. (4.2) and (4.4))
-/

section AbsorbingSet

private lemma intervalIntegral_shift_ou (ω : TemperedWienerPath) (s t : ℝ) :
    (∫ r in s..t, ouVar (temperedWienerShift r (temperedWienerShift (-t) ω))) =
      ∫ u in (s - t)..(0 : ℝ), ouVar (temperedWienerShift u ω) := by
  have h1 : (∫ r in s..t, ouVar (temperedWienerShift r (temperedWienerShift (-t) ω))) =
      ∫ r in s..t, ouVar (temperedWienerShift (r - t) ω) := by
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [← temperedWienerShift_add, add_comm (-t) r, ← sub_eq_add_neg]
  rw [h1, intervalIntegral.integral_comp_sub_right (fun u ↦ ouVar (temperedWienerShift u ω)) t]
  simp

private lemma intervalIntegral_shift_pullback_kernel {lam : ℝ} (hlam : 0 < lam) (α : ℝ)
    (ω : TemperedWienerPath) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, Real.exp
        (-2 * α * ouVar (temperedWienerShift s (temperedWienerShift (-t) ω)) - lam * (t - s) +
          2 * α * ∫ r in s..t, ouVar (temperedWienerShift r (temperedWienerShift (-t) ω)))) ≤
      ouPullbackIntegral lam α ω := by
  have hcongr : (∫ s in (0 : ℝ)..t, Real.exp
        (-2 * α * ouVar (temperedWienerShift s (temperedWienerShift (-t) ω)) - lam * (t - s) +
          2 * α * ∫ r in s..t,
            ouVar (temperedWienerShift r (temperedWienerShift (-t) ω)))) =
      ∫ u in (-t)..(0 : ℝ), Real.exp
        (lam * u - 2 * α * ouVar (temperedWienerShift u ω) +
          2 * α * ∫ r in u..(0 : ℝ), ouVar (temperedWienerShift r ω)) := by
    have h1 : (∫ s in (0 : ℝ)..t, Real.exp
          (-2 * α * ouVar (temperedWienerShift s (temperedWienerShift (-t) ω)) -
            lam * (t - s) + 2 * α * ∫ r in s..t,
              ouVar (temperedWienerShift r (temperedWienerShift (-t) ω)))) =
        ∫ s in (0 : ℝ)..t, Real.exp
          (lam * (s - t) - 2 * α * ouVar (temperedWienerShift (s - t) ω) +
            2 * α * ∫ r in (s - t)..(0 : ℝ), ouVar (temperedWienerShift r ω)) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hint : (∫ r in s..t,
            ouVar (temperedWienerShift r (temperedWienerShift (-t) ω))) =
          ∫ r in (s - t)..(0 : ℝ), ouVar (temperedWienerShift r ω) :=
        intervalIntegral_shift_ou ω s t
      rw [hint, ← temperedWienerShift_add, add_comm (-t) s, ← sub_eq_add_neg]
      congr 2; ring
    rw [h1, intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ Real.exp
      (lam * u - 2 * α * ouVar (temperedWienerShift u ω) +
        2 * α * ∫ r in u..(0 : ℝ), ouVar (temperedWienerShift r ω))) t]
    simp
  rw [hcongr]
  exact intervalIntegral_ouPullbackIntegral_le hlam α ω ht

/-- Pullback energy dissipation inequality (Eq. (4.1)): for `0 < T` and `t ∈ [0, T]`, replacing
`ω` by `temperedWienerShift (-t) ω` yields the finite-time pullback bound dominated by
`ouPullbackIntegral lam α ω`. -/
theorem porousRDS_pullback_norm_sq_add_integrals_le {p c₁ c₂ k : ℝ} {a : ℤ → ℝ}
    (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂) (h₁ : HasCond1 Φ p k a) {lam : ℝ} (hlam : 0 < lam)
    (α : ℝ) (g : L2Z) (ω : TemperedWienerPath) (v₀ : L2Z) {t : ℝ} (ht : 0 ≤ t) :
    let ωt : TemperedWienerPath := temperedWienerShift (-t) ω
    let v : ℝ → L2Z := fun s ↦ porousRDS Φ hΦ lam hlam α g s.toNNReal ωt v₀
    let zt : ℝ → ℝ := fun s ↦ ouVar (temperedWienerShift s ωt)
    ‖v t‖ ^ 2 + (lam / 2) * (∫ s in (0 : ℝ)..t,
          Real.exp (-lam * (t - s) + 2 * α * ∫ r in s..t, zt r) * ‖v s‖ ^ 2) +
        2 * lam * (∫ s in (0 : ℝ)..t, Real.exp (α * (p - 1) * zt s - lam * (t - s) +
          2 * α * ∫ r in s..t, zt r) * (∑' i : ℤ, |v s i| ^ (p + 1))) ≤
      Real.exp (-lam * t + 2 * α * ∫ s in (-t)..(0 : ℝ), ouVar (temperedWienerShift s ω)) *
          ‖v₀‖ ^ 2 +
        (8 * ‖g‖ ^ 2 / lam + 2 * ∑' i : ℤ, a i) * ouPullbackIntegral lam α ω := by
  intro ωt v zt
  let T : ℝ := max t 1
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right t 1)
  have htT : t ∈ Set.Icc (0 : ℝ) T := ⟨ht, le_max_left t 1⟩
  have hζ : ContinuousOn zt (Set.Icc 0 T) := (continuous_ouVar_temperedWienerShift ωt).continuousOn
  have hv_sol : IsPorousSolutionOn Φ hΦ lam α g zt v₀ T v :=
    isPorousSolutionOn_porousRDS Φ hΦ lam hlam α g hT ωt v₀
  have hdiss := norm_sq_add_integrals_le_of_isPorousSolutionOn Φ hΦ h₁ hlam α g hT hζ hv_sol htT
  have hshift_z : (∫ s in (0 : ℝ)..t, zt s) =
      ∫ s in (-t)..(0 : ℝ), ouVar (temperedWienerShift s ω) := by
    simpa only [zero_sub] using intervalIntegral_shift_ou ω 0 t
  have hkernel : (∫ s in (0 : ℝ)..t, Real.exp
        (-2 * α * zt s - lam * (t - s) + 2 * α * ∫ r in s..t, zt r)) ≤
      ouPullbackIntegral lam α ω :=
    intervalIntegral_shift_pullback_kernel hlam α ω ht
  have hC_nn : 0 ≤ 8 * ‖g‖ ^ 2 / lam + 2 * ∑' i : ℤ, a i :=
    add_nonneg (by positivity) (mul_nonneg zero_le_two (tsum_nonneg h₁.nonneg))
  rw [hshift_z] at hdiss
  exact hdiss.trans (add_le_add_right (mul_le_mul_of_nonneg_left hkernel hC_nn)
    (Real.exp (-lam * t + 2 * α * ∫ s in (-t)..(0 : ℝ), ouVar (temperedWienerShift s ω)) *
      ‖v₀‖ ^ 2))

/-- Pullback `‖φ(t, θ_{-t} ω, v₀)‖²` energy estimate extracted from Eq. (4.1). -/
theorem porousRDS_pullback_norm_sq_le {p c₁ c₂ k : ℝ} {a : ℤ → ℝ}
    (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂) (h₁ : HasCond1 Φ p k a) {lam : ℝ} (hlam : 0 < lam)
    (α : ℝ) (g : L2Z) (ω : TemperedWienerPath) (v₀ : L2Z) {t : ℝ} (ht : 0 ≤ t) :
    ‖porousRDS Φ hΦ lam hlam α g t.toNNReal (temperedWienerShift (-t) ω) v₀‖ ^ 2 ≤
      Real.exp (-lam * t + 2 * α * ∫ s in (-t)..(0 : ℝ), ouVar (temperedWienerShift s ω)) *
          ‖v₀‖ ^ 2 +
        (8 * ‖g‖ ^ 2 / lam + 2 * ∑' i : ℤ, a i) * ouPullbackIntegral lam α ω := by
  have hfull := porousRDS_pullback_norm_sq_add_integrals_le Φ hΦ h₁ hlam α g ω v₀ ht
  dsimp only at hfull
  have hI1_nn : 0 ≤ (lam / 2) * (∫ s in (0 : ℝ)..t, Real.exp
        (-lam * (t - s) + 2 * α * ∫ r in s..t,
          ouVar (temperedWienerShift r (temperedWienerShift (-t) ω))) *
        ‖porousRDS Φ hΦ lam hlam α g s.toNNReal (temperedWienerShift (-t) ω) v₀‖ ^ 2) :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg ht fun _ _ ↦ by positivity)
  have hI2_nn : 0 ≤ 2 * lam * (∫ s in (0 : ℝ)..t, Real.exp
        (α * (p - 1) * ouVar (temperedWienerShift s (temperedWienerShift (-t) ω)) -
          lam * (t - s) + 2 * α * ∫ r in s..t,
          ouVar (temperedWienerShift r (temperedWienerShift (-t) ω))) *
        (∑' i : ℤ, |porousRDS Φ hΦ lam hlam α g s.toNNReal (temperedWienerShift (-t) ω) v₀ i| ^
          (p + 1))) :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg ht fun _ _ ↦
      mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
  linarith

/-- Squared absorbing radius `R²(ω)` from Eq. (4.2). -/
def absorbingRadiusSq (lam α : ℝ) (g : L2Z) (a : ℤ → ℝ) (ω : TemperedWienerPath) : ℝ :=
  1 + (8 * ‖g‖ ^ 2 / lam + 2 * ∑' i : ℤ, a i) * ouPullbackIntegral lam α ω

theorem absorbingRadiusSq_def (lam α : ℝ) (g : L2Z) (a : ℤ → ℝ) :
    absorbingRadiusSq lam α g a = fun ω : TemperedWienerPath ↦
      1 + (8 * ‖g‖ ^ 2 / lam + 2 * ∑' i : ℤ, a i) * ouPullbackIntegral lam α ω := by
  rfl

@[simp, grind =]
theorem absorbingRadiusSq_apply (lam α : ℝ) (g : L2Z) (a : ℤ → ℝ)
    (ω : TemperedWienerPath) :
    absorbingRadiusSq lam α g a ω =
      1 + (8 * ‖g‖ ^ 2 / lam + 2 * ∑' i : ℤ, a i) * ouPullbackIntegral lam α ω := by
  rfl

/-- Lower bound `1 ≤ absorbingRadiusSq lam α g a ω` when `0 < lam` and `a ≥ 0`. -/
theorem one_le_absorbingRadiusSq {lam : ℝ} (hlam : 0 < lam) (α : ℝ) (g : L2Z) {a : ℤ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (ω : TemperedWienerPath) :
    1 ≤ absorbingRadiusSq lam α g a ω := by
  rw [absorbingRadiusSq_apply]
  have h1 : 0 ≤ 8 * ‖g‖ ^ 2 / lam + 2 * ∑' i : ℤ, a i :=
    add_nonneg (by positivity) (mul_nonneg zero_le_two (tsum_nonneg ha))
  have h2 := ouPullbackIntegral_nonneg lam α ω
  linarith [mul_nonneg h1 h2]

/-- Tempered absorbing radius `R(ω) = √(R²(ω))` (Eq. (4.2)). -/
def absorbingRadius (lam α : ℝ) (g : L2Z) (a : ℤ → ℝ) (ω : TemperedWienerPath) : ℝ :=
  Real.sqrt (absorbingRadiusSq lam α g a ω)

theorem absorbingRadius_def (lam α : ℝ) (g : L2Z) (a : ℤ → ℝ) :
    absorbingRadius lam α g a = fun ω ↦ Real.sqrt (absorbingRadiusSq lam α g a ω) := by rfl

@[simp, grind =]
theorem absorbingRadius_apply (lam α : ℝ) (g : L2Z) (a : ℤ → ℝ) (ω : TemperedWienerPath) :
    absorbingRadius lam α g a ω = Real.sqrt (absorbingRadiusSq lam α g a ω) := by rfl

/-- Strict positivity `1 ≤ absorbingRadius lam α g a ω` (`0 < R(ω)`). -/
theorem one_le_absorbingRadius {lam : ℝ} (hlam : 0 < lam) (α : ℝ) (g : L2Z) {a : ℤ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (ω : TemperedWienerPath) :
    1 ≤ absorbingRadius lam α g a ω := by
  rw [absorbingRadius_apply, ← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (one_le_absorbingRadiusSq hlam α g ha ω)

theorem absorbingRadius_pos {lam : ℝ} (hlam : 0 < lam) (α : ℝ) (g : L2Z) {a : ℤ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (ω : TemperedWienerPath) :
    0 < absorbingRadius lam α g a ω :=
  lt_of_lt_of_le zero_lt_one (one_le_absorbingRadius hlam α g ha ω)

/-- `absorbingRadiusSq` is Borel measurable on `TemperedWienerPath`. -/
theorem measurable_absorbingRadiusSq {lam : ℝ} (hlam : 0 < lam) (α : ℝ) (g : L2Z) (a : ℤ → ℝ) :
    Measurable (absorbingRadiusSq lam α g a) :=
  measurable_const.add
    (measurable_const.mul (measurable_ouPullbackIntegral hlam α))

/-- `absorbingRadius` is Borel measurable on `TemperedWienerPath`. -/
theorem measurable_absorbingRadius {lam : ℝ} (hlam : 0 < lam) (α : ℝ) (g : L2Z) (a : ℤ → ℝ) :
    Measurable (absorbingRadius lam α g a) :=
  Real.continuous_sqrt.measurable.comp (measurable_absorbingRadiusSq hlam α g a)

/-- Pointwise temperedness of `absorbingRadiusSq` at every sample `ω : TemperedWienerPath`. -/
theorem isTemperedRVAt_absorbingRadiusSq {lam : ℝ} (hlam : 0 < lam) (α : ℝ) (g : L2Z)
    (a : ℤ → ℝ) (ω : TemperedWienerPath) :
    Dynamics.Random.IsTemperedRVAt temperedWienerShift (absorbingRadiusSq lam α g a) ω := by
  rw [absorbingRadiusSq_def]
  exact (Dynamics.Random.isTemperedRVAt_const temperedWienerShift (1 : ℝ) ω).add
    ((isTemperedRVAt_ouPullbackIntegral hlam α ω).const_mul _)

/-- Pointwise temperedness of `absorbingRadius` at every sample `ω : TemperedWienerPath`. -/
theorem isTemperedRVAt_absorbingRadius {lam : ℝ} (hlam : 0 < lam) (α : ℝ) (g : L2Z)
    {a : ℤ → ℝ} (ha : ∀ i, 0 ≤ a i) (ω : TemperedWienerPath) :
    Dynamics.Random.IsTemperedRVAt temperedWienerShift (absorbingRadius lam α g a) ω := by
  refine (isTemperedRVAt_absorbingRadiusSq hlam α g a ω).mono fun ω' ↦ ?_
  have hr1 := one_le_absorbingRadius hlam α g ha ω'
  have hr2 : absorbingRadius lam α g a ω' ^ 2 = absorbingRadiusSq lam α g a ω' :=
    Real.sq_sqrt (zero_le_one.trans (one_le_absorbingRadiusSq hlam α g ha ω'))
  have hr_nn : 0 ≤ absorbingRadius lam α g a ω' := zero_le_one.trans hr1
  have hsq_nn : 0 ≤ absorbingRadiusSq lam α g a ω' := zero_le_one.trans
    (one_le_absorbingRadiusSq hlam α g ha ω')
  rw [abs_of_nonneg hr_nn, abs_of_nonneg hsq_nn, ← hr2]
  nlinarith

/-- `absorbingRadius` is a tempered random variable on `TemperedWienerPath`. -/
theorem isTemperedRV_absorbingRadius {lam : ℝ} (hlam : 0 < lam) (α : ℝ) (g : L2Z)
    {a : ℤ → ℝ} (ha : ∀ i, 0 ≤ a i) :
    Dynamics.Random.IsTemperedRV temperedWienerShift temperedWienerMeasure
      (absorbingRadius lam α g a) :=
  Dynamics.Random.isTemperedRV_iff.mpr
    (Eventually.of_forall (isTemperedRVAt_absorbingRadius hlam α g ha))

/-- Closed tempered absorbing ball `𝒦(ω) = closedBall 0 (absorbingRadius lam α g a ω)`
(Eq. (4.4)). -/
def absorbingSet (lam α : ℝ) (g : L2Z) (a : ℤ → ℝ) (ω : TemperedWienerPath) : Set L2Z :=
  Metric.closedBall (0 : L2Z) (absorbingRadius lam α g a ω)

theorem absorbingSet_def (lam α : ℝ) (g : L2Z) (a : ℤ → ℝ) :
    absorbingSet lam α g a = fun ω ↦ Metric.closedBall (0 : L2Z) (absorbingRadius lam α g a ω) := by
  rfl

@[simp, grind =]
theorem absorbingSet_apply (lam α : ℝ) (g : L2Z) (a : ℤ → ℝ) (ω : TemperedWienerPath) :
    absorbingSet lam α g a ω = Metric.closedBall (0 : L2Z) (absorbingRadius lam α g a ω) := by rfl

/-- Every fiber `absorbingSet lam α g a ω` is closed in `L2Z`. -/
theorem isClosed_absorbingSet (lam α : ℝ) (g : L2Z) (a : ℤ → ℝ) (ω : TemperedWienerPath) :
    IsClosed (absorbingSet lam α g a ω) :=
  Metric.isClosed_closedBall

/-- Every fiber `absorbingSet lam α g a ω` is nonempty (`0 ∈ absorbingSet ... ω`). -/
theorem nonempty_absorbingSet {lam : ℝ} (hlam : 0 < lam) (α : ℝ) (g : L2Z) {a : ℤ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (ω : TemperedWienerPath) :
    (absorbingSet lam α g a ω).Nonempty :=
  ⟨0, Metric.mem_closedBall_self (absorbingRadius_pos hlam α g ha ω).le⟩

/-- `absorbingSet lam α g a` belongs to `mathcal{D}(ℓ²)` (`IsTemperedRandomSet`). -/
theorem isTemperedRandomSet_absorbingSet {lam : ℝ} (hlam : 0 < lam) (α : ℝ) (g : L2Z)
    {a : ℤ → ℝ} (ha : ∀ i, 0 ≤ a i) :
    Dynamics.Random.IsTemperedRandomSet temperedWienerShift temperedWienerMeasure
      (absorbingSet lam α g a) :=
  Dynamics.Random.isTemperedRandomSet_closedBall_zero temperedWienerShift temperedWienerMeasure
    (measurable_absorbingRadius hlam α g a) (absorbingRadius_pos hlam α g ha)
    (isTemperedRV_absorbingRadius hlam α g ha)

/-- Equation (4.3): for any random set `B` whose norm radius `d(B)` is tempered at `ω`,
`exp(-lam * t + 2 * α * ∫_{-t}^0 z(θ_s ω) ds) * d(B(θ_{-t} ω))² → 0` as `t → +∞`. -/
theorem tendsto_pullback_absorbing_decay {lam : ℝ} (hlam : 0 < lam) (α : ℝ)
    (ω : TemperedWienerPath) {B : TemperedWienerPath → Set L2Z}
    (hB_temp : Dynamics.Random.IsTemperedRVAt temperedWienerShift
      (fun ω' ↦ Dynamics.Random.realSetNormRadius (B ω')) ω) :
    Tendsto
      (fun t : ℝ ↦ Real.exp (-lam * t +
          2 * α * ∫ s in (-t)..(0 : ℝ), ouVar (temperedWienerShift s ω)) *
        (Dynamics.Random.realSetNormRadius (B (temperedWienerShift (-t) ω))) ^ 2)
      atTop (𝓝 0) :=
  tendsto_exp_pullback_mul_tempered_sq hlam α ω hB_temp

/-- **Lemma 4.2**: `absorbingSet lam α g a` is a closed pullback-absorbing set in
`mathcal{D}(ℓ²)` for `porousRDS`. -/
theorem isPullbackAbsorbing_absorbingSet {p c₁ c₂ k : ℝ} {a : ℤ → ℝ}
    (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂) (h₁ : HasCond1 Φ p k a) {lam : ℝ} (hlam : 0 < lam)
    (α : ℝ) (g : L2Z) :
    Dynamics.Random.IsPullbackAbsorbing temperedWienerShift temperedWienerMeasure
      (porousRDS Φ hΦ lam hlam α g) (absorbingSet lam α g a) := by
  refine Dynamics.Random.isPullbackAbsorbing_iff.mpr
    ⟨isTemperedRandomSet_absorbingSet hlam α g h₁.nonneg, fun B hB ↦ ?_⟩
  filter_upwards [hB.ae_tempered] with ω hω
  have hB_at : Dynamics.Random.IsTemperedRVAt temperedWienerShift
      (fun ω' ↦ Dynamics.Random.realSetNormRadius (B ω')) ω :=
    (Dynamics.Random.isTemperedRVAt_iff_of_nonneg
      (fun _ ↦ Dynamics.Random.realSetNormRadius_nonneg _)).mpr hω
  have hlim := tendsto_pullback_absorbing_decay hlam α ω hB_at
  rcases eventually_atTop.mp (Metric.tendsto_nhds.mp hlim 1 zero_lt_one) with ⟨T₀, hT₀⟩
  refine ⟨max T₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right T₀ 1), fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := zero_le_one.trans ((le_max_right T₀ 1).trans ht)
  have hlt := hT₀ t ((le_max_left T₀ 1).trans ht)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))] at hlt
  rintro _ ⟨v₀, hv₀, rfl⟩
  rw [absorbingSet_apply, Metric.mem_closedBall, dist_zero_right]
  have hv₀_le : ‖v₀‖ ≤ Dynamics.Random.realSetNormRadius (B (temperedWienerShift (-t) ω)) :=
    Dynamics.Random.norm_le_realSetNormRadius
      (hB.isBoundedRandomSet.isBounded (temperedWienerShift (-t) ω)) hv₀
  have hv₀_sq : ‖v₀‖ ^ 2 ≤
      Dynamics.Random.realSetNormRadius (B (temperedWienerShift (-t) ω)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hv₀_le 2
  have hbound := porousRDS_pullback_norm_sq_le Φ hΦ h₁ hlam α g ω v₀ ht0
  have hsq_le : ‖porousRDS Φ hΦ lam hlam α g t.toNNReal (temperedWienerShift (-t) ω) v₀‖ ^ 2 ≤
      absorbingRadiusSq lam α g a ω := by
    rw [absorbingRadiusSq_apply]
    have hexp_le : Real.exp (-lam * t +
          2 * α * ∫ s in (-t)..(0 : ℝ), ouVar (temperedWienerShift s ω)) * ‖v₀‖ ^ 2 ≤
        Real.exp (-lam * t +
          2 * α * ∫ s in (-t)..(0 : ℝ), ouVar (temperedWienerShift s ω)) *
          Dynamics.Random.realSetNormRadius (B (temperedWienerShift (-t) ω)) ^ 2 :=
      mul_le_mul_of_nonneg_left hv₀_sq (Real.exp_pos _).le
    linarith
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    ((Real.sqrt_le_sqrt hsq_le).trans_eq (absorbingRadius_apply lam α g a ω).symm)

/-- Pointwise everywhere self-absorption of `absorbingSet` into `absorbingSet` (needed for strict
pointwise omega-limit invariance in Theorem 4.1). -/
theorem exists_pullback_self_absorbing_absorbingSet {p c₁ c₂ k : ℝ} {a : ℤ → ℝ}
    (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂) (h₁ : HasCond1 Φ p k a) {lam : ℝ} (hlam : 0 < lam)
    (α : ℝ) (g : L2Z) (ω : TemperedWienerPath) :
    ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
      porousRDS Φ hΦ lam hlam α g t.toNNReal (temperedWienerShift (-t) ω) ''
        absorbingSet lam α g a (temperedWienerShift (-t) ω) ⊆
        absorbingSet lam α g a ω := by
  have hR_at := isTemperedRVAt_absorbingRadius hlam α g h₁.nonneg ω
  have hlim := tendsto_exp_pullback_mul_tempered_sq hlam α ω hR_at
  rcases eventually_atTop.mp (Metric.tendsto_nhds.mp hlim 1 zero_lt_one) with ⟨T₀, hT₀⟩
  refine ⟨max T₀ 0, le_max_right T₀ 0, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_right T₀ 0).trans ht
  have hlt := hT₀ t ((le_max_left T₀ 0).trans ht)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))] at hlt
  rintro _ ⟨v₀, hv₀, rfl⟩
  rw [absorbingSet_apply, Metric.mem_closedBall, dist_zero_right] at hv₀ ⊢
  have hv₀_sq : ‖v₀‖ ^ 2 ≤ absorbingRadius lam α g a (temperedWienerShift (-t) ω) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hv₀ 2
  have hbound := porousRDS_pullback_norm_sq_le Φ hΦ h₁ hlam α g ω v₀ ht0
  have hsq_le : ‖porousRDS Φ hΦ lam hlam α g t.toNNReal (temperedWienerShift (-t) ω) v₀‖ ^ 2 ≤
      absorbingRadiusSq lam α g a ω := by
    rw [absorbingRadiusSq_apply]
    have hexp_le : Real.exp (-lam * t +
          2 * α * ∫ s in (-t)..(0 : ℝ), ouVar (temperedWienerShift s ω)) * ‖v₀‖ ^ 2 ≤
        Real.exp (-lam * t +
          2 * α * ∫ s in (-t)..(0 : ℝ), ouVar (temperedWienerShift s ω)) *
          absorbingRadius lam α g a (temperedWienerShift (-t) ω) ^ 2 :=
      mul_le_mul_of_nonneg_left hv₀_sq (Real.exp_pos _).le
    linarith
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    ((Real.sqrt_le_sqrt hsq_le).trans_eq (absorbingRadius_apply lam α g a ω).symm)

end AbsorbingSet

/-! ### 2. Smooth Cutoff and Random Asymptotic Nullity (Lemma 4.3) -/

section AsymptoticNullity

/-- Smooth monotone transition cutoff `ρ(s)` satisfying `0 ≤ ρ(s) ≤ 1`, `ρ(s) = 0` on `(-∞, 1]`,
`ρ(s) = 1` on `[2, ∞)`, and a global Lipschitz bound. -/
def smoothCutoff (s : ℝ) : ℝ := Real.smoothTransition (s - 1)

theorem smoothCutoff_def : smoothCutoff = fun s : ℝ ↦ Real.smoothTransition (s - 1) := by rfl

@[simp, grind =]
theorem smoothCutoff_apply (s : ℝ) : smoothCutoff s = Real.smoothTransition (s - 1) := by rfl

theorem smoothCutoff_nonneg (s : ℝ) : 0 ≤ smoothCutoff s :=
  Real.smoothTransition.nonneg (s - 1)

theorem smoothCutoff_le_one (s : ℝ) : smoothCutoff s ≤ 1 :=
  Real.smoothTransition.le_one (s - 1)

theorem smoothCutoff_eq_zero {s : ℝ} (hs : s ≤ 1) : smoothCutoff s = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs)

theorem smoothCutoff_eq_one {s : ℝ} (hs : 2 ≤ s) : smoothCutoff s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- Global Lipschitz bound `|smoothCutoff x - smoothCutoff y| ≤ c₀ * |x - y|`. -/
theorem exists_lip_smoothCutoff :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x y : ℝ, |smoothCutoff x - smoothCutoff y| ≤ c₀ * |x - y| := by
  obtain ⟨M₁, _, _, hM₁, _, _, h1, _, _⟩ := TauCeti.PDE.smoothTransition_deriv_bounds
  refine ⟨M₁ + 1, by positivity, fun x y ↦ ?_⟩
  have hdiff : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable_one
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ ↦ Real.smoothTransition (s - 1))
    (f' := fun t ↦ deriv Real.smoothTransition (t - 1))
    (fun t _ ↦ by
      have hd := (hdiff.differentiableAt (x := t - 1)).hasDerivAt.comp t
        ((hasDerivAt_id t).sub_const 1)
      simpa only [Function.comp_def, id_eq, mul_one] using hd.hasDerivWithinAt)
    (fun t _ ↦ by
      rw [Real.norm_eq_abs]
      exact (h1 (t - 1)).trans (le_add_of_nonneg_right zero_le_one))
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs, ← smoothCutoff_apply] using hmv

/-- Discrete spatial cutoff `χ_N(i) = ρ(|i| / N)` on `ℤ`. -/
def latticeCutoff (N : ℕ) (i : ℤ) : ℝ := smoothCutoff ((|i| : ℝ) / (N : ℝ))

theorem latticeCutoff_nonneg (N : ℕ) (i : ℤ) : 0 ≤ latticeCutoff N i :=
  smoothCutoff_nonneg _

theorem latticeCutoff_le_one (N : ℕ) (i : ℤ) : latticeCutoff N i ≤ 1 :=
  smoothCutoff_le_one _

theorem latticeCutoff_eq_zero {N : ℕ} (hN : 0 < N) {i : ℤ} (hi : |i| < (N : ℤ)) :
    latticeCutoff N i = 0 := by
  rw [latticeCutoff]
  refine smoothCutoff_eq_zero ?_
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hi_le : (|i| : ℝ) ≤ (N : ℝ) := by exact_mod_cast hi.le
  exact (div_le_one hN_pos).mpr hi_le

theorem latticeCutoff_eq_one {N : ℕ} (hN : 0 < N) {i : ℤ} (hi : (2 * N : ℤ) ≤ |i|) :
    latticeCutoff N i = 1 := by
  rw [latticeCutoff]
  refine smoothCutoff_eq_one ?_
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hi_ge : 2 * (N : ℝ) ≤ (|i| : ℝ) := by exact_mod_cast hi
  exact (le_div_iff₀ hN_pos).mpr hi_ge

/-- Discrete difference bound `|χ_N(i + 1) - χ_N(i)| ≤ c₀ / N` for all `i : ℤ` and `N > 0`. -/
theorem abs_latticeCutoff_step_le {c₀ : ℝ}
    (hc₀ : ∀ x y : ℝ, |smoothCutoff x - smoothCutoff y| ≤ c₀ * |x - y|)
    {N : ℕ} (hN : 0 < N) (i : ℤ) :
    |latticeCutoff N (i + 1) - latticeCutoff N i| ≤ c₀ / (N : ℝ) := by
  have hc₀_nn : 0 ≤ c₀ := by
    have h := hc₀ 1 0
    have hpos : 0 ≤ |smoothCutoff 1 - smoothCutoff 0| := abs_nonneg _
    rw [sub_zero, abs_one, mul_one] at h
    exact hpos.trans h
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hstep := hc₀ ((|(i + 1 : ℤ)| : ℝ) / (N : ℝ)) ((|i| : ℝ) / (N : ℝ))
  have hdiff : |( |(i + 1 : ℤ)| : ℝ) / (N : ℝ) - (|i| : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hN_pos]
    refine div_le_div_of_nonneg_right ?_ hN_pos.le
    have h1 : (|(i + 1 : ℤ)| : ℝ) - (|i| : ℝ) ≤ 1 := by
      have hz : |i + 1| - |i| ≤ 1 := by
        have hstep1 : |i + 1| - |i| ≤ |i + 1 - i| := abs_sub_abs_le_abs_sub (i + 1) i
        have hfin : |i + 1 - i| = 1 := by simp
        linarith
      exact_mod_cast hz
    have h2 : -(1 : ℝ) ≤ (|(i + 1 : ℤ)| : ℝ) - (|i| : ℝ) := by
      have hz : -1 ≤ |i + 1| - |i| := by
        have hstep1 : |i| - |i + 1| ≤ |i - (i + 1)| := abs_sub_abs_le_abs_sub i (i + 1)
        have hfin : |i - (i + 1)| = 1 := by simp
        linarith
      exact_mod_cast hz
    exact abs_le.mpr ⟨h2, h1⟩
  refine hstep.trans ((mul_le_mul_of_nonneg_left hdiff hc₀_nn).trans_eq ?_)
  ring

private lemma tendsto_tail_sum_atTop_zero {b : ℤ → ℝ} (hb_nn : ∀ i : ℤ, 0 ≤ b i)
    (hb_sum : Summable b) :
    Tendsto (fun N : ℕ ↦ ∑' i : ℤ, if (N : ℤ) ≤ |i| then b i else 0) atTop (𝓝 0) := by
  have hb_tail : ∀ N : ℕ, Summable fun i : ℤ ↦ if (N : ℤ) ≤ |i| then b i else 0 := fun N ↦
    Summable.of_nonneg_of_le (fun i ↦ by split_ifs <;> [exact hb_nn i; exact le_rfl])
      (fun i ↦ by split_ifs <;> [exact le_rfl; exact hb_nn i]) hb_sum
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp hb_sum.hasSum ε hε
  let M : ℕ := s.sup (fun i : ℤ ↦ i.natAbs) + 1
  refine ⟨M, fun N hN ↦ ?_⟩
  have hsub : ∀ i ∈ s, |i| < (N : ℤ) := fun i hi ↦ by
    have hnat : i.natAbs < M := (Finset.le_sup (f := fun j : ℤ ↦ j.natAbs) hi).trans_lt
      (Nat.lt_succ_self _)
    have hnatN : i.natAbs < N := hnat.trans_le hN
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hnatN
  have hs_sum : (∑ i ∈ s, b i) + ∑' i : ℤ, (if (N : ℤ) ≤ |i| then b i else 0) ≤
      ∑' i : ℤ, b i := by
    let f : ℤ → ℝ := fun i ↦ (if i ∈ s then b i else 0) +
      (if (N : ℤ) ≤ |i| then b i else 0)
    have hf_le : ∀ i : ℤ, f i ≤ b i := fun i ↦ by
      dsimp only [f]
      by_cases his : i ∈ s
      · have hnot : ¬ (N : ℤ) ≤ |i| := not_le.mpr (hsub i his)
        simp [his, hnot]
      · by_cases hiN : (N : ℤ) ≤ |i|
        · simp [his, hiN]
        · simp [his, hiN, hb_nn i]
    have hf1 : Summable (fun i : ℤ ↦ if i ∈ s then b i else 0) := by
      refine summable_of_ne_finset_zero (s := s) fun i hi ↦ ?_
      simp [hi]
    have htsum_f1 : (∑' i : ℤ, if i ∈ s then b i else 0) = ∑ i ∈ s, b i := by
      rw [tsum_eq_sum (s := s) (fun i hi ↦ by simp [hi])]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
    have hsum := (hf1.add (hb_tail N)).tsum_le_tsum hf_le hb_sum
    rwa [hf1.tsum_add (hb_tail N), htsum_f1] at hsum
  have htail_nn : 0 ≤ ∑' i : ℤ, if (N : ℤ) ≤ |i| then b i else 0 :=
    tsum_nonneg fun i ↦ by split_ifs <;> [exact hb_nn i; exact le_rfl]
  have hs_le : (∑' i : ℤ, b i) - ∑ i ∈ s, b i < ε := by
    have h := hs s le_rfl
    rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
      (hb_sum.sum_le_tsum s fun i _ ↦ hb_nn i))] at h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg htail_nn]
  linarith

/-- **Lemma 4.3**: `porousRDS` is pointwise random asymptotically null on
`absorbingSet` at every `ω : TemperedWienerPath`. -/
theorem isRandomAsymptoticallyNullAt_porousRDS {p c₁ c₂ k : ℝ} {a : ℤ → ℝ}
    (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂) (h₁ : HasCond1 Φ p k a) {lam : ℝ} (hlam : 0 < lam)
    (α : ℝ) (g : L2Z) (ω : TemperedWienerPath) :
    Dynamics.Random.IsRandomAsymptoticallyNullAt temperedWienerShift
      (porousRDS Φ hΦ lam hlam α g) (absorbingSet lam α g a) ω := by
  rw [Dynamics.Random.isRandomAsymptoticallyNullAt_iff]
  intro ε hε
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := exists_lip_smoothCutoff
  have hc₀_nn : 0 ≤ c₀ := hc₀_pos.le
  have hc₁_nn : 0 ≤ c₁ := hΦ.c₁_pos.le
  have hlam_nn : 0 ≤ lam := hlam.le
  let P_ou : ℝ := ouPullbackIntegral lam α ω
  have hP_pos : 0 < P_ou := ouPullbackIntegral_pos hlam α ω
  let C_g : ℝ := 8 * ‖g‖ ^ 2 / lam + 2 * ∑' i : ℤ, a i
  have hC_g_nn : 0 ≤ C_g :=
    add_nonneg (by positivity) (mul_nonneg zero_le_two (tsum_nonneg h₁.nonneg))
  let B_const : ℝ := (8 * c₀ * c₁ / lam) * C_g
  have hB_nn : 0 ≤ B_const := by
    dsimp only [B_const]
    positivity
  have hlim_tail : Tendsto
      (fun N : ℕ ↦ ∑' i : ℤ, if (N : ℤ) ≤ |i| then 2 * a i + (g i) ^ 2 / lam else 0)
      atTop (𝓝 0) := by
    have hb_sum : Summable (fun i : ℤ ↦ 2 * a i + (g i) ^ 2 / lam) := by
      have ha_sum : Summable a := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (h₁.nonneg _)] using h₁.memℓp.summable (by simp)
      exact (ha_sum.mul_left 2).add ((summable_sq g).div_const lam)
    exact tendsto_tail_sum_atTop_zero (fun i ↦ add_nonneg (mul_nonneg zero_le_two (h₁.nonneg i))
      (div_nonneg (sq_nonneg _) hlam_nn)) hb_sum
  have hlim_N : Tendsto (fun N : ℕ ↦ (B_const / (N : ℝ) +
        ∑' i : ℤ, if (N : ℤ) ≤ |i| then 2 * a i + (g i) ^ 2 / lam else 0) * P_ou)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ B_const / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using ((h1.add hlim_tail).mul_const P_ou)
  rcases eventually_atTop.mp (Metric.tendsto_nhds.mp hlim_N (ε ^ 2 / 2) (by positivity)) with
    ⟨N₀, hN₀⟩
  let N : ℕ := max N₀ 1
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_right N₀ 1)
  have hN_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hN_term : (B_const / (N : ℝ) +
        ∑' i : ℤ, if (N : ℤ) ≤ |i| then 2 * a i + (g i) ^ 2 / lam else 0) * P_ou ≤
      ε ^ 2 / 2 := by
    have h := hN₀ N (le_max_left N₀ 1)
    have hnn : 0 ≤ (B_const / (N : ℝ) +
        ∑' i : ℤ, if (N : ℤ) ≤ |i| then 2 * a i + (g i) ^ 2 / lam else 0) * P_ou := by
      refine mul_nonneg (add_nonneg (div_nonneg hB_nn hN_real.le) ?_) hP_pos.le
      exact tsum_nonneg fun i ↦ by
        split_ifs <;> [exact add_nonneg (mul_nonneg zero_le_two (h₁.nonneg i))
          (div_nonneg (sq_nonneg _) hlam_nn); exact le_rfl]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
    exact h.le
  let c_init : ℝ := 1 + 8 * (c₀ / (N : ℝ)) * c₁ / lam
  have hc_init_pos : 0 < c_init := by
    dsimp only [c_init]
    have hterm_nn : 0 ≤ 8 * (c₀ / (N : ℝ)) * c₁ / lam := by positivity
    linarith
  have hlim_t := tendsto_exp_pullback_mul_tempered_sq hlam α ω
    (isTemperedRVAt_absorbingRadius hlam α g h₁.nonneg ω)
  rcases eventually_atTop.mp (Metric.tendsto_nhds.mp hlim_t
      ((ε ^ 2 / 2) / c_init) (by positivity)) with ⟨T₀, hT₀⟩
  refine ⟨max T₀ 1, 2 * N, lt_of_lt_of_le zero_lt_one (le_max_right T₀ 1), fun t ht v₀ hv₀ ↦ ?_⟩
  have ht0 : 0 ≤ t := zero_le_one.trans ((le_max_right T₀ 1).trans ht)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right T₀ 1).trans ht)
  have hinit_le : c_init * (Real.exp (-lam * t +
        2 * α * ∫ s in (-t)..(0 : ℝ), ouVar (temperedWienerShift s ω)) * ‖v₀‖ ^ 2) ≤
      ε ^ 2 / 2 := by
    have hR := hT₀ t ((le_max_left T₀ 1).trans ht)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))] at hR
    rw [absorbingSet_apply, Metric.mem_closedBall, dist_zero_right] at hv₀
    have hv₀_sq : ‖v₀‖ ^ 2 ≤ absorbingRadius lam α g a (temperedWienerShift (-t) ω) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hv₀ 2
    have hmul : Real.exp (-lam * t +
          2 * α * ∫ s in (-t)..(0 : ℝ), ouVar (temperedWienerShift s ω)) * ‖v₀‖ ^ 2 ≤
        (ε ^ 2 / 2) / c_init :=
      (mul_le_mul_of_nonneg_left hv₀_sq (Real.exp_pos _).le).trans hR.le
    calc c_init * (Real.exp (-lam * t +
            2 * α * ∫ s in (-t)..(0 : ℝ), ouVar (temperedWienerShift s ω)) * ‖v₀‖ ^ 2)
        ≤ c_init * ((ε ^ 2 / 2) / c_init) := mul_le_mul_of_nonneg_left hmul hc_init_pos.le
      _ = ε ^ 2 / 2 := by field_simp [hc_init_pos.ne']
  let ωt : TemperedWienerPath := temperedWienerShift (-t) ω
  let v : ℝ → L2Z := fun s ↦ porousRDS Φ hΦ lam hlam α g s.toNNReal ωt v₀
  let zt : ℝ → ℝ := fun s ↦ ouVar (temperedWienerShift s ωt)
  have hζ : ContinuousOn zt (Set.Icc 0 t) := (continuous_ouVar_temperedWienerShift ωt).continuousOn
  have hv_sol : IsPorousSolutionOn Φ hΦ lam α g zt v₀ t v :=
    isPorousSolutionOn_porousRDS Φ hΦ lam hlam α g ht_pos ωt v₀
  have hcut := tsum_cutoff_mul_sq_le_of_isPorousSolutionOn_bound Φ hΦ h₁ hlam α g ht_pos hζ
    hv_sol (latticeCutoff_nonneg N) (latticeCutoff_le_one N) (by positivity)
    (abs_latticeCutoff_step_le hc₀ hN_pos) N (fun _ hi ↦ latticeCutoff_eq_zero hN_pos hi)
    ⟨ht0, le_rfl⟩
  have hshift_z : (∫ s in (0 : ℝ)..t, zt s) =
      ∫ s in (-t)..(0 : ℝ), ouVar (temperedWienerShift s ω) := by
    simpa only [zero_sub] using intervalIntegral_shift_ou ω 0 t
  have hkernel : (∫ s in (0 : ℝ)..t, Real.exp
        (-2 * α * zt s - lam * (t - s) + 2 * α * ∫ r in s..t, zt r)) ≤ P_ou :=
    intervalIntegral_shift_pullback_kernel hlam α ω ht0
  have hcoeff_eq : (8 * (c₀ / (N : ℝ)) * c₁ / lam) * C_g = B_const / (N : ℝ) := by
    dsimp only [B_const, C_g]; ring
  have htail_le : (∑' i : ℤ, if ((2 * N : ℕ) : ℤ) < |i| then
        (porousRDS Φ hΦ lam hlam α g t.toNNReal ωt v₀ i) ^ 2 else 0) ≤
      ∑' i : ℤ, latticeCutoff N i * (v t i) ^ 2 := by
    have hs1 : Summable fun i : ℤ ↦ if ((2 * N : ℕ) : ℤ) < |i| then (v t i) ^ 2 else 0 :=
      Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        (fun _ ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _]) (summable_sq (v t))
    have hs2 : Summable fun i : ℤ ↦ latticeCutoff N i * (v t i) ^ 2 :=
      Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (latticeCutoff_nonneg N i) (sq_nonneg _))
        (fun i ↦ mul_le_of_le_one_left (sq_nonneg _) (latticeCutoff_le_one N i))
        (summable_sq (v t))
    refine hs1.tsum_le_tsum (fun i ↦ ?_) hs2
    by_cases hi : ((2 * N : ℕ) : ℤ) < |i|
    · have hi2 : (2 * N : ℤ) ≤ |i| := by
        have : ((2 * N : ℕ) : ℤ) ≤ |i| := hi.le
        simpa using this
      simp only [hi, ↓reduceIte, latticeCutoff_eq_one hN_pos hi2, one_mul]
      exact le_rfl
    · simp only [hi, ↓reduceIte]
      exact mul_nonneg (latticeCutoff_nonneg N i) (sq_nonneg _)
  have hbound_mid : ∑' i : ℤ, latticeCutoff N i * (v t i) ^ 2 ≤
      c_init * (Real.exp (-lam * t +
          2 * α * ∫ s in (-t)..(0 : ℝ), ouVar (temperedWienerShift s ω)) * ‖v₀‖ ^ 2) +
        (B_const / (N : ℝ) +
          ∑' i : ℤ, if (N : ℤ) ≤ |i| then 2 * a i + (g i) ^ 2 / lam else 0) * P_ou := by
    rw [hshift_z, show 1 + 8 * (c₀ / (N : ℝ)) * c₁ / lam = c_init by rfl] at hcut
    have hcoeff_nn : 0 ≤ (8 * (c₀ / (N : ℝ)) * c₁ / lam) *
          (8 * ‖g‖ ^ 2 / lam + 2 * ∑' i : ℤ, a i) +
        ∑' i : ℤ, if (N : ℤ) ≤ |i| then 2 * a i + (g i) ^ 2 / lam else 0 := by
      refine add_nonneg (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (div_nonneg hc₀_nn hN_real.le)) hc₁_nn) hlam_nn) hC_g_nn) ?_
      exact tsum_nonneg fun i ↦ by
        split_ifs <;> [exact add_nonneg (mul_nonneg zero_le_two (h₁.nonneg i))
          (div_nonneg (sq_nonneg _) hlam_nn); exact le_rfl]
    refine hcut.trans (add_le_add_right ?_
      (c_init * (Real.exp (-lam * t +
        2 * α * ∫ s in (-t)..(0 : ℝ), ouVar (temperedWienerShift s ω)) * ‖v₀‖ ^ 2)))
    have hstep := mul_le_mul_of_nonneg_left hkernel hcoeff_nn
    have hstep' : (8 * (c₀ / (N : ℝ)) * c₁ / lam * (8 * ‖g‖ ^ 2 / lam + 2 * ∑' i : ℤ, a i) +
          ∑' i : ℤ, if (N : ℤ) ≤ |i| then 2 * a i + (g i) ^ 2 / lam else 0) *
          ∫ s in (0 : ℝ)..t, Real.exp (-2 * α * zt s - lam * (t - s) + 2 * α * ∫ r in s..t, zt r) ≤
        (B_const / (N : ℝ) +
          ∑' i : ℤ, if (N : ℤ) ≤ |i| then 2 * a i + (g i) ^ 2 / lam else 0) * P_ou := by
      simpa only [show 8 * ‖g‖ ^ 2 / lam + 2 * ∑' i : ℤ, a i = C_g from rfl, hcoeff_eq] using
        hstep
    exact hstep'
  have h1 : (∑' i : ℤ, if ((2 * N : ℕ) : ℤ) < |i| then
        (porousRDS Φ hΦ lam hlam α g t.toNNReal ωt v₀ i) ^ 2 else 0) ≤
      ε ^ 2 / 2 + ε ^ 2 / 2 :=
    htail_le.trans (hbound_mid.trans (add_le_add hinit_le hN_term))
  exact h1.trans_eq (add_halves (ε ^ 2))

/-- Almost-everywhere random asymptotic nullity (Lemma 4.3) of `porousRDS` on
`absorbingSet`. -/
theorem isRandomAsymptoticallyNull_porousRDS {p c₁ c₂ k : ℝ} {a : ℤ → ℝ}
    (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂) (h₁ : HasCond1 Φ p k a) {lam : ℝ} (hlam : 0 < lam)
    (α : ℝ) (g : L2Z) :
    Dynamics.Random.IsRandomAsymptoticallyNull temperedWienerShift temperedWienerMeasure
      (porousRDS Φ hΦ lam hlam α g) (absorbingSet lam α g a) :=
  Dynamics.Random.isRandomAsymptoticallyNull_iff.mpr
    (Eventually.of_forall (isRandomAsymptoticallyNullAt_porousRDS Φ hΦ h₁ hlam α g))

end AsymptoticNullity

/-! ### 3. Main Global Random Attractor Theorem (Theorem 4.1) -/

section MainTheorem

/-- **Theorem 4.1**: under conditions `HasCond0` and `HasCond1`, the continuous
RDS `porousRDS` generated by Eq. (3.7) admits a unique (up to `temperedWienerMeasure`-null
sets) global random attractor `A` in `L2Z`, equal almost everywhere to `randomOmegaLimit` of
`absorbingSet`, and admitting a strict representative with compact nonempty invariant fibers. -/
theorem main_random_attractor
    {p c₁ c₂ k : ℝ} {a : ℤ → ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂) (h₁ : HasCond1 Φ p k a)
    {lam : ℝ} (hlam : 0 < lam) (α : ℝ) (g : L2Z) :
    let : MeasurableSpace L2Z := borel L2Z
    ∃ A : TemperedWienerPath → Set L2Z,
      Dynamics.Random.IsStrictGlobalRandomAttractor temperedWienerShift temperedWienerMeasure
          (porousRDS Φ hΦ lam hlam α g) A ∧
        Dynamics.Random.IsGlobalRandomAttractor temperedWienerShift temperedWienerMeasure
          (porousRDS Φ hΦ lam hlam α g) A ∧
        A =ᵐ[temperedWienerMeasure]
          Dynamics.Random.randomOmegaLimit temperedWienerShift
            (porousRDS Φ hΦ lam hlam α g) (absorbingSet lam α g a) ∧
        ∀ A' : TemperedWienerPath → Set L2Z,
          Dynamics.Random.IsGlobalRandomAttractor temperedWienerShift temperedWienerMeasure
            (porousRDS Φ hΦ lam hlam α g) A' → A' =ᵐ[temperedWienerMeasure] A := by
  let : MeasurableSpace L2Z := borel L2Z
  exact prop_2_6_condition temperedWienerMDS (isContinuousRDS_porousRDS Φ hΦ lam hlam α g)
    (isPullbackAbsorbing_absorbingSet Φ hΦ h₁ hlam α g)
    (isRandomAsymptoticallyNull_porousRDS Φ hΦ h₁ hlam α g)

/-- Strict pointwise formulation of Theorem 4.1: `randomOmegaLimit` of
`absorbingSet` itself is a strict global random attractor (compact, strictly invariant, and nonempty
at every `ω : TemperedWienerPath`) and is unique up to `temperedWienerMeasure`-null sets. -/
theorem main_random_attractor_strict
    {p c₁ c₂ k : ℝ} {a : ℤ → ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂) (h₁ : HasCond1 Φ p k a)
    {lam : ℝ} (hlam : 0 < lam) (α : ℝ) (g : L2Z) :
    let : MeasurableSpace L2Z := borel L2Z
    let φ := porousRDS Φ hΦ lam hlam α g
    let A := Dynamics.Random.randomOmegaLimit temperedWienerShift φ (absorbingSet lam α g a)
    Dynamics.Random.IsStrictGlobalRandomAttractor temperedWienerShift temperedWienerMeasure φ A ∧
      (∀ ω : TemperedWienerPath, (A ω).Nonempty) ∧
      (∀ A' : TemperedWienerPath → Set L2Z,
        Dynamics.Random.IsGlobalRandomAttractor temperedWienerShift temperedWienerMeasure φ A' →
          A' =ᵐ[temperedWienerMeasure] A) := by
  intro mLp φ A
  have h_strict := prop_2_6_condition_strict temperedWienerMDS
    (isContinuousRDS_porousRDS Φ hΦ lam hlam α g)
    (isPullbackAbsorbing_absorbingSet Φ hΦ h₁ hlam α g)
    (nonempty_absorbingSet hlam α g h₁.nonneg)
    (fun ω ↦ by
      rcases exists_pullback_self_absorbing_absorbingSet Φ hΦ h₁ hlam α g ω with
        ⟨t₀, ht₀, hsub⟩
      exact ⟨t₀, ht₀, fun t ht ↦ (hsub t ht).trans subset_closure⟩)
    (isRandomAsymptoticallyNullAt_porousRDS Φ hΦ h₁ hlam α g)
  have hne : ∀ ω : TemperedWienerPath, (A ω).Nonempty := fun ω ↦ by
    have hac : Dynamics.Random.IsPullbackAsymptoticallyCompactAt temperedWienerShift φ
        (absorbingSet lam α g a) ω := by
      rcases exists_pullback_self_absorbing_absorbingSet Φ hΦ h₁ hlam α g ω with
        ⟨t₀, ht₀, hsub⟩
      exact (isRandomAsymptoticallyNullAt_porousRDS Φ hΦ h₁ hlam α g
          ω).isPullbackAsymptoticallyCompactAt
        ((isTemperedRandomSet_absorbingSet hlam α g h₁.nonneg).isBoundedRandomSet.isBounded ω)
        ⟨t₀, ht₀, fun t ht ↦ (hsub t ht).trans subset_closure⟩
    exact hac.nonempty_randomOmegaLimit (Frequently.of_forall fun _ ↦
      nonempty_absorbingSet hlam α g h₁.nonneg _)
  exact ⟨h_strict.1, hne, h_strict.2⟩

/-- Under `HasCond0` alone (taking the automatic `HasCond0.hasCond1_zero` witness with `a = 0`),
`porousRDS` possesses a unique strict global random attractor in `L2Z`. -/
theorem main_random_attractor_of_hasCond0
    {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂)
    {lam : ℝ} (hlam : 0 < lam) (α : ℝ) (g : L2Z) :
    let : MeasurableSpace L2Z := borel L2Z
    ∃ A : TemperedWienerPath → Set L2Z,
      Dynamics.Random.IsStrictGlobalRandomAttractor temperedWienerShift temperedWienerMeasure
          (porousRDS Φ hΦ lam hlam α g) A ∧
        (∀ ω : TemperedWienerPath, (A ω).Nonempty) ∧
        ∀ A' : TemperedWienerPath → Set L2Z,
          Dynamics.Random.IsGlobalRandomAttractor temperedWienerShift temperedWienerMeasure
            (porousRDS Φ hΦ lam hlam α g) A' → A' =ᵐ[temperedWienerMeasure] A := by
  let : MeasurableSpace L2Z := borel L2Z
  rcases main_random_attractor_strict Φ hΦ hΦ.hasCond1_zero hlam α g with ⟨h1, h2, h3⟩
  exact ⟨_, h1, h2, h3⟩

/-- **Conjugated Random Attractor**: pulling forward the strict global random attractor `A` of
`porousRDS` along `u₀ ↦ exp(α z(ω)) • u₀` yields a strict global random attractor `A_u` for
`conjugatedPorousRDS` (unique up to `temperedWienerMeasure`-null sets). -/
theorem conjugatedPorousRDS_random_attractor
    {p c₁ c₂ k : ℝ} {a : ℤ → ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂) (h₁ : HasCond1 Φ p k a)
    {lam : ℝ} (hlam : 0 < lam) (α : ℝ) (g : L2Z) :
    let : MeasurableSpace L2Z := borel L2Z
    let A := Dynamics.Random.randomOmegaLimit temperedWienerShift
      (porousRDS Φ hΦ lam hlam α g) (absorbingSet lam α g a)
    let Au : TemperedWienerPath → Set L2Z :=
      fun ω ↦ (fun x : L2Z ↦ Real.exp (α * ouVar ω) • x) '' A ω
    Dynamics.Random.IsStrictGlobalRandomAttractor temperedWienerShift temperedWienerMeasure
        (conjugatedPorousRDS Φ hΦ lam hlam α g) Au ∧
      (∀ ω : TemperedWienerPath, (Au ω).Nonempty) ∧
      (∀ A' : TemperedWienerPath → Set L2Z,
        Dynamics.Random.IsGlobalRandomAttractor temperedWienerShift temperedWienerMeasure
          (conjugatedPorousRDS Φ hΦ lam hlam α g) A' → A' =ᵐ[temperedWienerMeasure] Au) := by
  intro mLp A Au
  have : BorelSpace L2Z := ⟨rfl⟩
  have h_str := main_random_attractor_strict Φ hΦ h₁ hlam α g
  rcases h_str with ⟨hA_strict, hA_ne, _⟩
  have hAu_ne : ∀ ω : TemperedWienerPath, (Au ω).Nonempty := fun ω ↦ (hA_ne ω).image _
  have hA_cpt : Dynamics.Random.IsCompactRandomSet A := hA_strict.isCompactRandomSet
  have hAu_rand : Dynamics.Random.IsRandomSet Au := by
    rw [Dynamics.Random.isRandomSet_iff]
    intro x
    have hsep : TopologicalSpace.SeparableSpace L2Z :=
      lp.separableSpace (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    rcases hA_cpt.isRandomSet.exists_seq_measurable_selector
        (fun ω ↦ (hA_cpt.isCompact ω).isClosed) hA_ne with
      ⟨f, hf_meas, hf_mem, hf_dense⟩
    have hz_meas : Measurable (fun ω : TemperedWienerPath ↦ Real.exp (α * ouVar ω)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp
        measurable_ouVar
    have h_eq : (fun ω : TemperedWienerPath ↦ Metric.infEDist x (Au ω)) =
        fun ω ↦ ⨅ n : ℕ, edist x (Real.exp (α * ouVar ω) • f n ω) := by
      ext ω
      refine le_antisymm (le_iInf fun n ↦ Metric.infEDist_le_edist_of_mem
        ⟨f n ω, hf_mem n ω, rfl⟩) (Metric.le_infEDist.mpr ?_)
      rintro _ ⟨y, hy, rfl⟩
      have he_cont : Continuous (fun z : L2Z ↦ Real.exp (α * ouVar ω) • z) :=
        (continuous_id : Continuous (fun z : L2Z ↦ z)).const_smul
          (Real.exp (α * ouVar ω))
      have hy_cl : Real.exp (α * ouVar ω) • y ∈
          closure ((fun z : L2Z ↦ Real.exp (α * ouVar ω) • z) ''
            Set.range fun n ↦ f n ω) := by
        rw [hf_dense ω] at hy
        exact image_closure_subset_closure_image he_cont ⟨y, hy, rfl⟩
      have hle : (⨅ n : ℕ, edist x (Real.exp (α * ouVar ω) • f n ω)) ≤
          Metric.infEDist x ((fun z : L2Z ↦ Real.exp (α * ouVar ω) • z) ''
            Set.range fun n ↦ f n ω) := by
        rw [Metric.le_infEDist]
        rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
        exact iInf_le _ n
      rw [← Metric.infEDist_closure] at hle
      exact hle.trans (Metric.infEDist_le_edist_of_mem hy_cl)
    rw [h_eq]
    exact Measurable.iInf fun n ↦
      (continuous_const.edist continuous_id).measurable.comp (hz_meas.smul (hf_meas n))
  have hAu_cpt : Dynamics.Random.IsCompactRandomSet Au :=
    Dynamics.Random.isCompactRandomSet_iff.mpr ⟨hAu_rand, fun ω ↦
      (hA_cpt.isCompact ω).image ((continuous_id : Continuous (fun z : L2Z ↦ z)).const_smul
        (Real.exp (α * ouVar ω)))⟩
  have hAu_inv : ∀ (t : ℝ≥0) (ω : TemperedWienerPath),
      conjugatedPorousRDS Φ hΦ lam hlam α g t ω '' Au ω = Au (temperedWienerShift (t : ℝ) ω) := by
    intro t ω
    ext y
    simp only [Au, Set.mem_image, conjugatedPorousRDS_apply]
    have hinv := hA_strict.invariant t ω
    change porousRDS Φ hΦ lam hlam α g t ω '' A ω =
      A (temperedWienerShift (t : ℝ) ω) at hinv
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      have hinj : Real.exp (-α * ouVar ω) •
          (Real.exp (α * ouVar ω) • v) = v := by
        rw [smul_smul, ← Real.exp_add,
          show -α * ouVar ω + α * ouVar ω = 0 by ring, Real.exp_zero, one_smul]
      refine ⟨porousRDS Φ hΦ lam hlam α g t ω v, ?_, ?_⟩
      · rw [← hinv]
        exact ⟨v, hv, rfl⟩
      · rw [hinj]
    · rintro ⟨w, hw, rfl⟩
      rw [← hinv] at hw
      rcases hw with ⟨v, hv, rfl⟩
      refine ⟨Real.exp (α * ouVar ω) • v, ⟨v, hv, rfl⟩, ?_⟩
      rw [smul_smul, ← Real.exp_add,
        show -α * ouVar ω + α * ouVar ω = 0 by ring, Real.exp_zero, one_smul]
  have h_pull : ∀ B : TemperedWienerPath → Set L2Z,
      Dynamics.Random.IsTemperedRandomSet temperedWienerShift temperedWienerMeasure B →
      Dynamics.Random.PullbackAttractsRandom temperedWienerShift temperedWienerMeasure
        (conjugatedPorousRDS Φ hΦ lam hlam α g) Au B := by
    intro B hB
    let rB : TemperedWienerPath → ℝ := fun ω ↦
      Real.exp (-α * ouVar ω) *
        max 1 (Dynamics.Random.realSetNormRadius (B ω))
    have hrB_pos : ∀ ω, 0 < rB ω := fun ω ↦ by
      refine mul_pos (Real.exp_pos _) ?_
      exact lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    have hrB_meas : Measurable rB := by
      have hsep : TopologicalSpace.SeparableSpace L2Z :=
        lp.separableSpace (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      have hz_meas : Measurable (fun ω : TemperedWienerPath ↦ Real.exp (-α * ouVar ω)) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp
          measurable_ouVar
      let B' : TemperedWienerPath → Set L2Z := fun ω ↦ closure (B ω)
      have hB'_rand : Dynamics.Random.IsRandomSet B' :=
        Dynamics.Random.isRandomSet_closure.mpr hB.isRandomSet
      let B'' : TemperedWienerPath → Set L2Z :=
        fun ω ↦ if B' ω = ∅ then ({(0 : L2Z)} : Set L2Z) else B' ω
      have hB''_rand : Dynamics.Random.IsRandomSet B'' := by
        rw [Dynamics.Random.isRandomSet_iff]; intro x
        have heq : (fun ω ↦ Metric.infEDist x (B'' ω)) = fun ω ↦
            if ω ∈ {ω' | B' ω' = ∅} then edist x 0 else Metric.infEDist x (B' ω) := by
          ext ω; by_cases h : B' ω = ∅ <;> simp [B'', h]
        rw [heq]
        exact Measurable.ite hB'_rand.measurableSet_empty measurable_const
          (Dynamics.Random.isRandomSet_iff.mp hB'_rand x)
      have hr_meas : Measurable fun ω ↦ Dynamics.Random.realSetNormRadius (B'' ω) :=
        hB''_rand.measurable_realSetNormRadius
          (fun ω ↦ by
            dsimp only [B'']
            split_ifs <;> [exact isClosed_singleton; exact isClosed_closure])
          (fun ω ↦ by
            dsimp only [B'']; split_ifs with h
            · exact ⟨0, rfl⟩
            · exact Set.nonempty_iff_ne_empty.mpr h)
      have hr_eq : (fun ω ↦ max 1 (Dynamics.Random.realSetNormRadius (B ω))) =
          fun ω ↦ max 1 (Dynamics.Random.realSetNormRadius (B'' ω)) := by
        ext ω
        dsimp only [B'', B']
        split_ifs with h
        · have hB_emp : B ω = ∅ := Set.eq_empty_of_subset_empty (h ▸ subset_closure)
          simp [hB_emp]
        · rw [Dynamics.Random.realSetNormRadius_closure]
      rw [show rB = fun ω ↦ Real.exp (-α * ouVar ω) *
          max 1 (Dynamics.Random.realSetNormRadius (B'' ω)) from funext fun ω ↦ by
        simp [rB, congrFun hr_eq ω]]
      exact hz_meas.mul (measurable_const.max hr_meas)
    have hrB_temp :
        Dynamics.Random.IsTemperedRV temperedWienerShift temperedWienerMeasure rB := by
      rw [Dynamics.Random.isTemperedRV_iff]
      filter_upwards [hB.ae_tempered] with ω hω
      rw [Dynamics.Random.isTemperedRVAt_iff_of_nonneg (fun ω' ↦ (hrB_pos ω').le)]
      intro γ hγ
      have h_rad : Tendsto (fun t : ℝ ↦ Real.exp (-(γ / 2) * t) *
            max 1 (Dynamics.Random.realSetNormRadius (B (temperedWienerShift (-t) ω))))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-(γ / 2) * t) * 1) atTop (𝓝 0) := by
          have hmul : Tendsto (fun t : ℝ ↦ (γ / 2) * t) atTop atTop :=
            tendsto_atTop_atTop.mpr fun b ↦ ⟨b / (γ / 2), fun t ht ↦
              (div_le_iff₀' (half_pos hγ)).mp ht⟩
          simpa only [mul_one, neg_mul, Function.comp_def] using
            (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hmul))
        have h2 := hω (γ / 2) (half_pos hγ)
        have hadd : Tendsto (fun t : ℝ ↦ Real.exp (-(γ / 2) * t) * 1 +
              Real.exp (-(γ / 2) * t) *
                Dynamics.Random.realSetNormRadius (B (temperedWienerShift (-t) ω)))
            atTop (𝓝 0) := by
          simpa only [add_zero] using h1.add h2
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hadd
          (fun _ ↦ mul_nonneg (Real.exp_pos _).le (le_trans zero_le_one (le_max_left 1 _)))
          fun t ↦ ?_
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_right
          (Dynamics.Random.realSetNormRadius_nonneg _)) (le_add_of_nonneg_left zero_le_one))
          (Real.exp_pos _).le
      have h_ou_bd : ∀ᶠ t : ℝ in atTop,
          |ouVar (temperedWienerShift (-t) ω)| ≤ ((γ / 2) / (|α| + 1)) * t := by
        have hpos : 0 < (γ / 2) / (|α| + 1) := by positivity
        have h1 : Tendsto (fun x : ℝ ↦ |ouVar (temperedWienerShift x ω)| / |x|)
            atBot (𝓝 0) := by
          simpa only [abs_div, abs_zero] using (tendsto_ouVar_temperedWienerShift_div_atBot ω).abs
        have hcomp : Tendsto (fun t : ℝ ↦ |ouVar (temperedWienerShift (-t) ω)| / |-t|)
            atTop (𝓝 0) :=
          h1.comp tendsto_neg_atTop_atBot
        filter_upwards [eventually_gt_atTop (0 : ℝ),
          (Metric.tendsto_nhds.mp hcomp) ((γ / 2) / (|α| + 1)) hpos] with t ht hd
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) (abs_nonneg _)),
          abs_neg, abs_of_pos ht] at hd
        have hmul := mul_le_mul_of_nonneg_right hd.le ht.le
        rwa [div_mul_cancel₀ _ ht.ne'] at hmul
      have hexp_le : ∀ᶠ t : ℝ in atTop,
          Real.exp (-α * ouVar (temperedWienerShift (-t) ω)) ≤ Real.exp ((γ / 2) * t) := by
        filter_upwards [h_ou_bd, eventually_ge_atTop (0 : ℝ)] with t ht htnn
        refine Real.exp_le_exp.mpr ?_
        have hdiv_le : |α| / (|α| + 1) ≤ 1 :=
          (div_le_one (by positivity)).mpr (by linarith [abs_nonneg α])
        calc -α * ouVar (temperedWienerShift (-t) ω)
            ≤ |(-α) * ouVar (temperedWienerShift (-t) ω)| := le_abs_self _
          _ = |α| * |ouVar (temperedWienerShift (-t) ω)| := by rw [abs_mul, abs_neg]
          _ ≤ |α| * (((γ / 2) / (|α| + 1)) * t) := mul_le_mul_of_nonneg_left ht (abs_nonneg _)
          _ = (|α| / (|α| + 1)) * ((γ / 2) * t) := by ring
          _ ≤ 1 * ((γ / 2) * t) := mul_le_mul_of_nonneg_right hdiv_le (by positivity)
          _ = (γ / 2) * t := one_mul _
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_rad
        (Eventually.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (hrB_pos _).le) ?_
      filter_upwards [hexp_le] with t hexp
      have hcombine : Real.exp (-γ * t) * rB (temperedWienerShift (-t) ω) ≤
          Real.exp (-(γ / 2) * t) *
            max 1 (Dynamics.Random.realSetNormRadius (B (temperedWienerShift (-t) ω))) := by
        dsimp only [rB]
        calc Real.exp (-γ * t) * (Real.exp (-α * ouVar (temperedWienerShift (-t) ω)) *
              max 1 (Dynamics.Random.realSetNormRadius (B (temperedWienerShift (-t) ω))))
            ≤ Real.exp (-γ * t) * (Real.exp ((γ / 2) * t) *
              max 1 (Dynamics.Random.realSetNormRadius (B (temperedWienerShift (-t) ω)))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hexp (le_trans zero_le_one (le_max_left 1 _)))
                (Real.exp_pos _).le
          _ = (Real.exp (-γ * t) * Real.exp ((γ / 2) * t)) *
              max 1 (Dynamics.Random.realSetNormRadius (B (temperedWienerShift (-t) ω))) := by
              ring
          _ = Real.exp (-(γ / 2) * t) *
              max 1 (Dynamics.Random.realSetNormRadius (B (temperedWienerShift (-t) ω))) := by
              rw [← Real.exp_add]; congr 2; ring
      exact hcombine
    let K_B : TemperedWienerPath → Set L2Z := fun ω ↦ Metric.closedBall (0 : L2Z) (rB ω)
    have hKB_temp : Dynamics.Random.IsTemperedRandomSet temperedWienerShift
        temperedWienerMeasure K_B :=
      Dynamics.Random.isTemperedRandomSet_closedBall_zero temperedWienerShift
        temperedWienerMeasure hrB_meas hrB_pos hrB_temp
    have h_att := (hA_strict.isGlobalRandomAttractor.pullbackAttracts hKB_temp)
    rw [Dynamics.Random.pullbackAttractsRandom_iff] at h_att ⊢
    filter_upwards [h_att] with ω hω_lim
    have hω_e : Tendsto (fun t : ℝ ↦
          ENNReal.ofReal (Real.exp (α * ouVar ω)) *
            Metric.hausdorffESemidist
              (porousRDS Φ hΦ lam hlam α g t.toNNReal (temperedWienerShift (-t) ω) ''
                K_B (temperedWienerShift (-t) ω)) (A ω))
        atTop (𝓝 0) := by
      have hmul := ENNReal.Tendsto.const_mul hω_lim
        (Or.inr (ENNReal.ofReal_ne_top : ENNReal.ofReal (Real.exp (α * ouVar ω)) ≠ ⊤))
      simpa only [mul_zero] using hmul
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hω_e
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht_nn
    refine Metric.hausdorffESemidist_le_iff.mpr ?_
    rintro _ ⟨u₀, hu₀, rfl⟩
    let ωt : TemperedWienerPath := temperedWienerShift (-t) ω
    let v₀ : L2Z := Real.exp (-α * ouVar ωt) • u₀
    have hv₀_mem : v₀ ∈ K_B ωt := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      have hu₀_bd := Dynamics.Random.norm_le_realSetNormRadius
        (hB.isBoundedRandomSet.isBounded ωt) hu₀
      exact mul_le_mul_of_nonneg_left (hu₀_bd.trans (le_max_right 1 _)) (Real.exp_pos _).le
    let w : L2Z := porousRDS Φ hΦ lam hlam α g t.toNNReal ωt v₀
    have hw_mem : w ∈ porousRDS Φ hΦ lam hlam α g t.toNNReal ωt '' K_B ωt := ⟨v₀, hv₀_mem, rfl⟩
    have h_shift_w : ouVar (temperedWienerShift (t.toNNReal : ℝ) ωt) = ouVar ω := by
      rw [Real.coe_toNNReal t ht_nn]
      simp [ωt]
    have hconj_eq : conjugatedPorousRDS Φ hΦ lam hlam α g t.toNNReal ωt u₀ =
        Real.exp (α * ouVar ω) • w := by
      rw [conjugatedPorousRDS_apply, h_shift_w]
    rw [hconj_eq]
    rcases (hA_cpt.isCompact ω).exists_infDist_eq_dist (hA_ne ω) w with ⟨a₀, ha₀_mem, ha₀_eq⟩
    have hinf_eq : Metric.infEDist w (A ω) = edist w a₀ := by
      rw [← ENNReal.ofReal_toReal (Metric.infEDist_ne_top (hA_ne ω)), ← Metric.infDist, ha₀_eq,
        ← edist_dist]
    have h_inf_le : Metric.infEDist (Real.exp (α * ouVar ω) • w) (Au ω) ≤
        edist (Real.exp (α * ouVar ω) • w) (Real.exp (α * ouVar ω) • a₀) :=
      Metric.infEDist_le_edist_of_mem ⟨a₀, ha₀_mem, rfl⟩
    have hed : edist (Real.exp (α * ouVar ω) • w)
          (Real.exp (α * ouVar ω) • a₀) =
        ENNReal.ofReal (Real.exp (α * ouVar ω)) * edist w a₀ := by
      rw [edist_dist, dist_smul₀, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        ENNReal.ofReal_mul (Real.exp_pos _).le, ← edist_dist]
    exact h_inf_le.trans (hed.trans_le (by
      rw [← hinf_eq]
      exact mul_le_mul_of_nonneg_left (Metric.infEDist_le_hausdorffESemidist hw_mem) zero_le))
  have hsep : TopologicalSpace.SeparableSpace L2Z :=
    lp.separableSpace (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have hAu_strict : Dynamics.Random.IsStrictGlobalRandomAttractor temperedWienerShift
      temperedWienerMeasure (conjugatedPorousRDS Φ hΦ lam hlam α g) Au :=
    Dynamics.Random.isStrictGlobalRandomAttractor_iff.mpr ⟨hAu_cpt, hAu_inv, h_pull⟩
  exact ⟨hAu_strict, hAu_ne, fun A' hA' ↦ hA'.ae_eq temperedWienerMDS
    (isContinuousRDS_conjugatedPorousRDS Φ hΦ lam hlam α g) hAu_strict.isGlobalRandomAttractor⟩

/-- **Concrete Non-Vacuity Witness**: for `Φ = powSign 2` (`p = 2, c₁ = 2, c₂ = 4 / 9`), `λ = 1`,
`α = 1`, and `g = e₀ ∈ L2Z` (`‖g‖ = 1 ≠ 0`), `porousRDS` possesses a strict global random
attractor `A` with nonempty fibers everywhere and `A ω₀ ≠ {0}` at `ω₀ = (0 : TemperedWienerPath)`.
-/
theorem nonvacuity_powSign2_attractor :
    let : MeasurableSpace L2Z := borel L2Z
    let hΦ := hasCond0_powSign (by norm_num : (1 : ℝ) < 2)
    let g : L2Z := lp.single 2 (0 : ℤ) (1 : ℝ)
    let φ := porousRDS (powSign 2) hΦ 1 zero_lt_one 1 g
    let ω₀ : TemperedWienerPath := 0
    let A := Dynamics.Random.randomOmegaLimit temperedWienerShift φ
      (absorbingSet 1 1 g 0)
    Dynamics.Random.IsStrictGlobalRandomAttractor temperedWienerShift temperedWienerMeasure φ A ∧
      (∀ ω : TemperedWienerPath, (A ω).Nonempty) ∧
      A ω₀ ≠ ({(0 : L2Z)} : Set L2Z) := by
  intro mLp hΦ g φ ω₀ A
  rcases main_random_attractor_strict (powSign 2) hΦ hΦ.hasCond1_zero zero_lt_one 1 g with
    ⟨hA_strict, hA_ne, _⟩
  refine ⟨hA_strict, hA_ne, fun hzero ↦ ?_⟩
  have h0_mem : (0 : L2Z) ∈ A ω₀ := by rw [hzero]; rfl
  have hshift0 : ∀ s : ℝ, temperedWienerShift s ω₀ = ω₀ := fun s ↦ by
    ext t
    rw [temperedWienerShift_apply]
    change (0 : ℝ) - 0 = 0
    ring
  have h0_const : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t.toNNReal ω₀ 0 = 0 := by
    intro t _
    have hmem : φ t.toNNReal ω₀ 0 ∈ A ω₀ := by
      have hin := hA_strict.invariant t.toNNReal ω₀
      change φ t.toNNReal ω₀ '' A ω₀ = A (temperedWienerShift (t.toNNReal : ℝ) ω₀) at hin
      rw [hshift0] at hin
      rw [← hin]
      exact ⟨0, h0_mem, rfl⟩
    rwa [hzero, Set.mem_singleton_iff] at hmem
  have hsol : IsPorousSolutionOn (powSign 2) hΦ 1 1 g
      (fun s ↦ ouVar (temperedWienerShift s ω₀)) 0 1
      (fun t ↦ φ t.toNNReal ω₀ 0) :=
    isPorousSolutionOn_porousRDS (powSign 2) hΦ 1 zero_lt_one 1 g zero_lt_one ω₀ 0
  have hsol_deriv := ((isPorousSolutionOn_iff (powSign 2) hΦ 1 1 g
      (fun s ↦ ouVar (temperedWienerShift s ω₀)) 0 1
      (fun t ↦ φ t.toNNReal ω₀ 0)).mp hsol).2.2
  have h_eqon : Set.EqOn (fun t : ℝ ↦ φ t.toNNReal ω₀ 0) (fun _ : ℝ ↦ (0 : L2Z)) (Set.Icc 0 1) :=
    fun t ht ↦ h0_const t ht
  have hd_phi := (hsol_deriv 0 ⟨le_rfl, zero_le_one⟩).congr h_eqon.symm
    (h0_const 0 ⟨le_rfl, zero_le_one⟩).symm
  have hd_zero : HasDerivWithinAt (fun _ : ℝ ↦ (0 : L2Z)) (0 : L2Z) (Set.Icc 0 1) 0 :=
    hasDerivWithinAt_const 0 (Set.Icc 0 1) (0 : L2Z)
  have hud : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) 0 :=
    (uniqueDiffOn_Icc (zero_lt_one' ℝ)) 0 ⟨le_rfl, zero_le_one⟩
  have hderiv_eq : porousDrift (powSign 2) hΦ 1 1 g
      (ouVar (temperedWienerShift (0 : ℝ) ω₀)) (φ (Real.toNNReal 0) ω₀ 0) = 0 := by
    rw [← hd_phi.derivWithin hud, hd_zero.derivWithin hud]
  have hz0 : ouVar (temperedWienerShift (0 : ℝ) ω₀) = 0 := by
    rw [temperedWienerShift_zero]; exact ouVar_zero
  have h0_zero : φ (Real.toNNReal 0) ω₀ 0 = 0 := h0_const 0 ⟨le_rfl, zero_le_one⟩
  have hdrift0 : porousDrift (powSign 2) hΦ 1 1 g 0 0 = g := by
    ext i
    simp [porousDrift_apply, phiMap_apply, powSignMap_apply, powSign_apply, opA_apply]
  rw [hz0, h0_zero, hdrift0] at hderiv_eq
  have hg0 : g 0 = 1 := by simp [g]
  have hz_eval : g 0 = (0 : L2Z) 0 := congr_fun (congr_arg Subtype.val hderiv_eq) 0
  rw [hg0, lp.coeFn_zero, Pi.zero_apply] at hz_eval
  exact one_ne_zero hz_eval

end MainTheorem

end Papers.arxiv_1409_5938
