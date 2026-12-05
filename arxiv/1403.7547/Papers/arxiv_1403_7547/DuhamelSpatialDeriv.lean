module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Van Tien Nguyen, "Numerical analysis of the rescaling method for parabolic problems with blow-up
in finite time", arXiv:1403.7547 (Phys. D: Nonlinear Phenomena 339, 2016, pp. 49-62, DOI:
10.1016/j.physd.2016.09.002), https://arxiv.org/abs/1403.7547. Original paper copyright (c) 2014
Van Tien Nguyen, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1403_7547.DirichletHeatDuhamel

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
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
# Spatial Supremum Continuity and Spatial Differentiation under Duhamel
(`arXiv:1403.7547`, Appendix A)

This module provides the spatial differentiation and boundary-kernel estimates needed to apply
the 1D Dirichlet Duhamel formula inside `ParabolicRegularity`:

1. `bddAbove_image_abs_of_continuousOn` and `continuousOn_sSup_abs_of_continuousOn_prod`:
   continuity of $t \mapsto \sup_{x \in (-a, a)} |g(x, t)|$ on $[0, T_0]$ for jointly continuous
   functions on $[-a, a] \times [0, T_0]$.
2. `hasDerivAt_integral_dirichletHeatSemigroup` and
   `hasDerivAt_integral_deriv_dirichletHeatSemigroup`: first and second spatial differentiation
   under the Duhamel time integral $\int_0^t e^{(t - s)\Delta} G(\cdot, s)\,ds$, using boundary
   affine decomposition $G = \tilde{G} + G(-a, s)\ell_- + G(a, s)\ell_+$.
3. `exists_iteratedDeriv_two_dirichletHeatSemigroup_bound_of_affine`,
   `iteratedDeriv_two_dirichletHeatSemigroup_affine_nonpos`, and
   `integral_abs_iteratedDeriv_two_dirichletHeatSemigroup_affine_le`: interior uniform bounds,
   non-positivity, and $\int_0^t |\partial_{xx}(e^{(t-s)\Delta} \ell_\pm)(x)|\,ds \le 1$ for
   the linear boundary functions $\ell_\pm(y) = (a \pm y) / (2a)$.

## Main declarations

* `Papers.«arxiv-1403.7547».bddAbove_image_abs_of_continuousOn`: boundedness of $|g(\cdot)|$ on
  $(-a, a)$ from continuity on $[-a, a]$.
* `Papers.«arxiv-1403.7547».continuousOn_sSup_abs_of_continuousOn_prod`: continuity of
  $t \mapsto \sup_{x \in (-a, a)} |g(x, t)|$ on $[0, T_0]$.
* `Papers.«arxiv-1403.7547».exists_iteratedDeriv_two_dirichletHeatSemigroup_bound_of_affine`:
  uniform interior bound on $\partial_{xx}(e^{r \Delta} (c y + d))$ independent of $r > 0$.
* `Papers.«arxiv-1403.7547».iteratedDeriv_two_dirichletHeatSemigroup_affine_nonpos`:
  non-positivity of $\partial_{xx}(e^{r \Delta} \ell_\pm)(x)$ on $(-a, a)$.
* `Papers.«arxiv-1403.7547».integral_abs_iteratedDeriv_two_dirichletHeatSemigroup_affine_le`:
  bound $\int_0^t |\partial_{xx}(e^{(t - s)\Delta} \ell_\pm)(x)|\,ds \le 1$.
* `Papers.«arxiv-1403.7547».hasDerivAt_integral_dirichletHeatSemigroup`: first spatial derivative
  under the Duhamel time integral.
* `Papers.«arxiv-1403.7547».hasDerivAt_integral_deriv_dirichletHeatSemigroup`: second spatial
  derivative under the Duhamel time integral via boundary-affine splitting.

## Source correspondence

* `Num14.tex`:
  * Appendix A, Proposition A.1 `\label{prop:reg}` (lines 1028–1109).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1403_7547

open Filter MeasureTheory ProbabilityTheory Real Set Topology

open scoped Convolution

section DuhamelSpatialDeriv

private lemma continuousOn_slice' {a T₀ : ℝ} {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀))
    (s : ℝ) (hs : s ∈ Set.Icc 0 T₀) : ContinuousOn (fun y ↦ G y s) (Set.Icc (-a) a) :=
  hG.comp (continuousOn_id.prodMk continuousOn_const) fun _ hy ↦ ⟨hy, hs⟩

private lemma exists_abs_bound_Icc' {a : ℝ} {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc (-a) a)) : ∃ M : ℝ, ∀ y ∈ Set.Icc (-a) a, |φ y| ≤ M :=
  let ⟨M, hM⟩ := (isCompact_Icc (a := -a) (b := a)).exists_bound_of_continuousOn hφ
  ⟨M, fun y hy ↦ Real.norm_eq_abs _ ▸ hM y hy⟩

private lemma dirichletHeatSemigroup_const_mul' {a t c : ℝ} (ht : 0 ≤ t) (φ : ℝ → ℝ)
    (x : ℝ) : dirichletHeatSemigroup a t (fun y ↦ c * φ y) x =
      c * dirichletHeatSemigroup a t φ x := by
  rw [dirichletHeatSemigroup_def]; dsimp only
  rcases eq_or_lt_of_le ht with rfl | ht_pos; · simp
  simp only [ht_pos, ↓reduceIte, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ mul_left_comm _ _ _

/-- Image of `|g ·|` on `(-a, a)` is bounded above when `g` is continuous on `[-a, a]`. -/
theorem bddAbove_image_abs_of_continuousOn {a : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-a) a)) :
    BddAbove (Set.image (fun x ↦ |g x|) (Set.Ioo (-a) a)) := by
  obtain ⟨M, hM⟩ := exists_abs_bound_Icc' hg
  exact ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact hM x (Ioo_subset_Icc_self hx)⟩

/-- Continuity of $t \mapsto \sup_{x \in (-a, a)} |g(x, t)|$ on $[0, T_0]$ for jointly continuous
$g : [-a, a] \times [0, T_0] \to \mathbb{R}$. -/
theorem continuousOn_sSup_abs_of_continuousOn_prod {a T₀ : ℝ} (ha : 0 < a)
    {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀)) :
    ContinuousOn (fun t ↦ sSup (Set.image (fun x ↦ |g x t|) (Set.Ioo (-a) a)))
      (Set.Icc 0 T₀) := by
  have hne : (Set.Ioo (-a) a).Nonempty := ⟨0, by linarith, by linarith⟩
  have hunif := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hg
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  obtain ⟨δ, hδ, hbd⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
  have hstep : ∀ s₁ s₂ : ℝ, s₁ ∈ Set.Icc 0 T₀ → s₂ ∈ Set.Icc 0 T₀ → dist s₁ s₂ < δ →
      sSup (Set.image (fun x ↦ |g x s₁|) (Set.Ioo (-a) a)) ≤
        sSup (Set.image (fun x ↦ |g x s₂|) (Set.Ioo (-a) a)) + ε / 2 := by
    intro s₁ s₂ hs₁ hs₂ hs_dist
    have hbdd₂ := bddAbove_image_abs_of_continuousOn (continuousOn_slice' hg s₂ hs₂)
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx_cc := Ioo_subset_Icc_self hx
    have hpair : dist (x, s₁) (x, s₂) < δ := by
      simpa [Prod.dist_eq, max_eq_right dist_nonneg] using hs_dist
    have hdiff : |g x s₁ - g x s₂| < ε / 2 := by
      simpa [Real.dist_eq] using hbd (x, s₁) ⟨hx_cc, hs₁⟩ (x, s₂) ⟨hx_cc, hs₂⟩ hpair
    have habs : |g x s₁| ≤ |g x s₂| + ε / 2 := by
      linarith [(abs_sub_abs_le_abs_sub (g x s₁) (g x s₂)).trans_lt hdiff]
    linarith [le_csSup hbdd₂ ⟨x, hx, rfl⟩]
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith [hstep t₀ t ht₀ ht (by simpa [dist_comm] using hdist)],
    by linarith [hstep t t₀ ht ht₀ hdist]⟩

private def extChoice (isOdd : Bool) (a : ℝ) (φ : ℝ → ℝ) : ℝ → ℝ :=
  if isOdd then oddPeriodicExt a φ else evenPeriodicExt a φ

private lemma abs_extChoice_le {isOdd : Bool} {a M : ℝ} (ha : 0 < a) {φ : ℝ → ℝ}
    (hφ : ∀ y ∈ Set.Icc (-a) a, |φ y| ≤ M) (y : ℝ) : |extChoice isOdd a φ y| ≤ M := by
  cases isOdd <;> dsimp [extChoice]
  · exact abs_evenPeriodicExt_le ha hφ y
  · exact abs_oddPeriodicExt_le ha hφ y

private lemma measurable_extChoice {isOdd : Bool} {a : ℝ} (ha : 0 < a) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc (-a) a)) : Measurable (extChoice isOdd a φ) := by
  let φ₀ := (Set.Icc (-a) a).piecewise φ 0
  let w : ℝ → ℝ := fun y ↦ y - 4 * a * (⌊(y + a) / (4 * a)⌋ : ℝ)
  have hφ₀ : Measurable φ₀ := hφ.measurable_piecewise continuousOn_const measurableSet_Icc
  have hw : Measurable w := continuous_id.measurable.sub (measurable_const.mul
    (measurable_from_top.comp (Int.measurable_floor.comp
      ((continuous_id.add continuous_const).div_const _).measurable)))
  let sgn : ℝ := if isOdd then -1 else 1
  have heq : extChoice isOdd a φ = fun y ↦
      if w y ≤ a then φ₀ (w y) else sgn * φ₀ (2 * a - w y) := funext fun y ↦ by
    have h4a : 0 < 4 * a := by positivity
    have hz1 : -a ≤ w y := by
      dsimp [w]; linarith [(le_div_iff₀ h4a).mp (Int.floor_le ((y + a) / (4 * a)))]
    have hz2 : w y < 3 * a := by
      dsimp [w]; linarith [(div_lt_iff₀ h4a).mp (Int.lt_floor_add_one ((y + a) / (4 * a)))]
    cases isOdd <;>
      simp only [extChoice, Bool.false_eq_true, evenPeriodicExt_def, oddPeriodicExt_def,
        w, φ₀, sgn, ha, ↓reduceIte]
    · split_ifs with hle
      · rw [Set.piecewise_eq_of_mem (Set.Icc (-a) a) φ 0 ⟨hz1, hle⟩]
      · rw [Set.piecewise_eq_of_mem (Set.Icc (-a) a) φ 0
          ⟨by linarith, by linarith [not_le.mp hle]⟩]; ring
    · split_ifs with hle
      · rw [Set.piecewise_eq_of_mem (Set.Icc (-a) a) φ 0 ⟨hz1, hle⟩]
      · rw [Set.piecewise_eq_of_mem (Set.Icc (-a) a) φ 0
          ⟨by linarith, by linarith [not_le.mp hle]⟩]; ring
  exact heq ▸ Measurable.ite (measurableSet_Iic.preimage hw) (hφ₀.comp hw)
    (measurable_const.mul (hφ₀.comp (measurable_const.sub hw)))

private lemma aestronglyMeasurable_extChoice {isOdd : Bool} {a : ℝ} (ha : 0 < a) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc (-a) a)) : AEStronglyMeasurable (extChoice isOdd a φ) volume :=
  (measurable_extChoice ha hφ).aestronglyMeasurable

private lemma continuousOn_iteratedFDeriv_heatKernel_conv_sub (isOdd : Bool) {a T₀ t : ℝ}
    (ha : 0 < a) (ht : t ≤ T₀) {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀))
    (m : ℕ) (x : ℝ) :
    ContinuousOn (fun s ↦ iteratedFDeriv ℝ m
      (TauCeti.heatKernel (t - s) ⋆ extChoice isOdd a (fun y ↦ G y s)) x)
      (Set.Ico 0 t) := by
  obtain ⟨MG, hMG⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hG
  simp only [Real.norm_eq_abs] at hMG
  obtain ⟨CK, hCK⟩ := TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_rpow_mul_exp (E := ℝ) m
  have hG_bd : ∀ s ∈ Set.Icc 0 T₀, ∀ y : ℝ,
      |extChoice isOdd a (fun z ↦ G z s) y| ≤ MG := fun s hs y ↦
    abs_extChoice_le ha (fun z hz ↦ hMG (z, s) ⟨hz, hs⟩) y
  have hG_meas : ∀ s ∈ Set.Icc 0 T₀,
      AEStronglyMeasurable (extChoice isOdd a (fun y ↦ G y s)) volume := fun s hs ↦
    aestronglyMeasurable_extChoice ha (continuousOn_slice' hG s hs)
  intro s₀ hs₀
  have hts₀ : 0 < t - s₀ := sub_pos.mpr hs₀.2
  let δ : ℝ := (t - s₀) / 2
  have hδ : 0 < δ := half_pos hts₀
  have hev : ∀ᶠ s in 𝓝[Set.Ico 0 t] s₀, s ∈ Set.Ico 0 t ∩ Set.Ioo (s₀ - δ) (s₀ + δ) :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith)
      (by linarith)))
  let c₀ : ℝ := max (|CK| * δ ^ (-(1 + (m : ℝ)) / 2) * max MG 0) 0
  have hbound_int : Integrable (fun z : ℝ ↦ c₀ * Real.exp (-((8 * t)⁻¹) * z ^ 2)) volume := by
    have ht_pos : 0 < t := lt_of_le_of_lt hs₀.1 hs₀.2
    exact (integrable_exp_neg_mul_sq (by positivity : 0 < (8 * t)⁻¹)).const_mul c₀
  have hrew : ∀ s ∈ Set.Ico 0 t, iteratedFDeriv ℝ m
      (TauCeti.heatKernel (t - s) ⋆ extChoice isOdd a (fun y ↦ G y s)) x =
      ∫ z : ℝ, (iteratedFDeriv ℝ m (TauCeti.heatKernel (t - s) : ℝ → ℝ) z).smulRight
        (extChoice isOdd a (fun y ↦ G y s) (x - z)) := fun s hs ↦ by
    have hsT : s ∈ Set.Icc 0 T₀ := ⟨hs.1, hs.2.le.trans ht⟩
    exact TauCeti.iteratedFDeriv_heatKernel_convolution (E := ℝ) (sub_pos.mpr hs.2)
      (hG_meas s hsT) (ae_of_all _ fun y ↦ Real.norm_eq_abs _ ▸ hG_bd s hsT y) m x
  rw [ContinuousWithinAt, hrew s₀ hs₀]
  refine (tendsto_integral_filter_of_dominated_convergence
    (fun z : ℝ ↦ c₀ * Real.exp (-((8 * t)⁻¹) * z ^ 2)) ?_ ?_ hbound_int ?_).congr'
    (eventually_of_mem self_mem_nhdsWithin fun s hs ↦ (hrew s hs).symm)
  · filter_upwards [hev] with s ⟨hs_co, _⟩
    have hsT : s ∈ Set.Icc 0 T₀ := ⟨hs_co.1, hs_co.2.le.trans ht⟩
    have hKc : Continuous (fun z : ℝ ↦ iteratedFDeriv ℝ m (TauCeti.heatKernel (t - s) : ℝ → ℝ) z) :=
      (TauCeti.contDiff_heatKernel (E := ℝ) (k := ⊤) (t - s)).continuous_iteratedFDeriv le_top
    have hGm : Measurable (fun z : ℝ ↦ extChoice isOdd a (fun y ↦ G y s) (x - z)) :=
      (measurable_extChoice ha (continuousOn_slice' hG s hsT)).comp
        (measurable_const.sub measurable_id)
    exact (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin m ↦ ℝ) ℝ
      |>.isBoundedBilinearMap.continuous).comp_aestronglyMeasurable
        (hKc.aestronglyMeasurable.prodMk hGm.aestronglyMeasurable)
  · filter_upwards [hev] with s ⟨hs_co, hs_ball⟩
    have hsT : s ∈ Set.Icc 0 T₀ := ⟨hs_co.1, hs_co.2.le.trans ht⟩
    have hts : 0 < t - s := sub_pos.mpr hs_co.2
    have hs_lt : s < s₀ + δ := hs_ball.2
    have hts_ge : δ ≤ t - s := by dsimp [δ] at hs_lt ⊢; linarith only [hs_lt]
    filter_upwards with z
    rw [ContinuousMultilinearMap.norm_smulRight, Real.norm_eq_abs]
    have hk1 := hCK (t - s) hts z
    rw [Module.finrank_self, Nat.cast_one] at hk1
    have hrpow_le : (t - s) ^ (-(1 + (m : ℝ)) / 2) ≤ δ ^ (-(1 + (m : ℝ)) / 2) :=
      Real.rpow_le_rpow_of_nonpos hδ hts_ge (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hexp_le : Real.exp (-‖z‖ ^ 2 / (8 * (t - s))) ≤ Real.exp (-((8 * t)⁻¹) * z ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      rw [Real.norm_eq_abs, sq_abs]
      have hdiv : z ^ 2 / (8 * t) ≤ z ^ 2 / (8 * (t - s)) :=
        div_le_div_of_nonneg_left (sq_nonneg z) (by positivity) (by linarith [hs_co.1])
      rw [show -((8 * t)⁻¹) * z ^ 2 = -(z ^ 2 / (8 * t)) by ring, neg_div]
      linarith
    have hnormK : ‖iteratedFDeriv ℝ m (TauCeti.heatKernel (t - s) : ℝ → ℝ) z‖ ≤
        |CK| * δ ^ (-(1 + (m : ℝ)) / 2) * Real.exp (-((8 * t)⁻¹) * z ^ 2) :=
      hk1.trans (mul_le_mul (mul_le_mul (le_abs_self _) hrpow_le (by positivity) (abs_nonneg _))
        hexp_le (Real.exp_pos _).le (by positivity))
    have hM_nn : 0 ≤ max MG 0 := le_max_right _ _
    have hg_bd : |extChoice isOdd a (fun y ↦ G y s) (x - z)| ≤ max MG 0 :=
      (hG_bd s hsT _).trans (le_max_left _ _)
    calc
      ‖iteratedFDeriv ℝ m (TauCeti.heatKernel (t - s) : ℝ → ℝ) z‖ *
          |extChoice isOdd a (fun y ↦ G y s) (x - z)|
        ≤ (|CK| * δ ^ (-(1 + (m : ℝ)) / 2) * Real.exp (-((8 * t)⁻¹) * z ^ 2)) * max MG 0 :=
            mul_le_mul hnormK hg_bd (abs_nonneg _) (by positivity)
      _ = (|CK| * δ ^ (-(1 + (m : ℝ)) / 2) * max MG 0) * Real.exp (-((8 * t)⁻¹) * z ^ 2) := by
            ring
      _ ≤ c₀ * Real.exp (-((8 * t)⁻¹) * z ^ 2) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · filter_upwards with z
    have hk_cont : Tendsto (fun s ↦ iteratedFDeriv ℝ m (TauCeti.heatKernel (t - s) : ℝ → ℝ) z)
        (𝓝[Set.Ico 0 t] s₀)
        (𝓝 (iteratedFDeriv ℝ m (TauCeti.heatKernel (t - s₀) : ℝ → ℝ) z)) :=
      ((TauCeti.differentiableAt_iteratedFDeriv_heatKernel (E := ℝ) hts₀ m z).continuousAt.comp
        (continuousAt_const.sub continuousAt_id)).tendsto.mono_left nhdsWithin_le_nhds
    have hG_t : ∀ y ∈ Set.Icc (-a) a,
        Tendsto (fun s ↦ G y s) (𝓝[Set.Ico 0 t] s₀) (𝓝 (G y s₀)) := fun y hy ↦ by
      have hcw := hG.continuousWithinAt (x := (y, s₀)) ⟨hy, ⟨hs₀.1, hs₀.2.le.trans ht⟩⟩
      change Tendsto (Function.uncurry G ∘ fun s ↦ (y, s)) (𝓝[Set.Ico 0 t] s₀)
        (𝓝 (Function.uncurry G (y, s₀)))
      refine hcw.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
      · exact (continuousWithinAt_const (b := y)).prodMk continuousWithinAt_id
      · exact eventually_of_mem self_mem_nhdsWithin fun s hs ↦ ⟨hy, hs.1, hs.2.le.trans ht⟩
    have h4a : 0 < 4 * a := by positivity
    let q := ((x - z) + a) / (4 * a)
    let w := (x - z) - 4 * a * (⌊q⌋ : ℝ)
    have hw1 : -a ≤ w := by dsimp [w, q]; linarith [(le_div_iff₀ h4a).mp (Int.floor_le q)]
    have hw2 : w < 3 * a := by
      dsimp [w, q]; linarith [(div_lt_iff₀ h4a).mp (Int.lt_floor_add_one q)]
    have hg_cont : Tendsto (fun s ↦ extChoice isOdd a (fun y ↦ G y s) (x - z))
        (𝓝[Set.Ico 0 t] s₀) (𝓝 (extChoice isOdd a (fun y ↦ G y s₀) (x - z))) := by
      cases isOdd
      · simp only [extChoice, Bool.false_eq_true, evenPeriodicExt_def, ha, ↓reduceIte]
        split_ifs with hle
        · exact hG_t w ⟨hw1, hle⟩
        · exact hG_t (2 * a - w) ⟨by linarith, by linarith [not_le.mp hle]⟩
      · simp only [extChoice, oddPeriodicExt_def, ha, ↓reduceIte]
        split_ifs with hle
        · exact hG_t w ⟨hw1, hle⟩
        · exact (hG_t (2 * a - w) ⟨by linarith, by linarith [not_le.mp hle]⟩).neg
    exact ((ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin m ↦ ℝ) ℝ
      |>.isBoundedBilinearMap.continuous).tendsto _).comp (hk_cont.prodMk_nhds hg_cont)

private lemma continuousOn_deriv_dirichletHeatSemigroup_sub {a T₀ t : ℝ} (ha : 0 < a)
    (ht : t ≤ T₀) {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀)) (x : ℝ) :
    ContinuousOn (fun s ↦ deriv (fun z ↦ dirichletHeatSemigroup a (t - s) (fun y ↦ G y s) z) x)
      (Set.Ico 0 t) := by
  have hm := continuousOn_iteratedFDeriv_heatKernel_conv_sub true ha ht hG 1 x
  have heval := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ ℝ) ℝ
    ![1]).continuous.comp_continuousOn hm
  refine heval.congr fun s hs ↦ ?_
  have hsT : s ∈ Set.Icc 0 T₀ := ⟨hs.1, hs.2.le.trans ht⟩
  dsimp only [Function.comp_apply, extChoice, Bool.cond_true]
  rw [show (fun z ↦ dirichletHeatSemigroup a (t - s) (fun y ↦ G y s) z) =
      fun z ↦ (TauCeti.heatKernel (t - s) ⋆ oddPeriodicExt a (fun y ↦ G y s)) z from
    funext fun z ↦ dirichletHeatSemigroup_eq_heatKernel_conv ha (sub_pos.mpr hs.2)
      (continuousOn_slice' hG s hsT) z]
  simp [iteratedFDeriv_one_apply, fderiv_eq_smul_deriv]

private lemma continuousOn_dirichletHeatSemigroupGrad_sub {a T₀ t : ℝ} (ha : 0 < a)
    (ht : t ≤ T₀) {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀)) (x : ℝ) :
    ContinuousOn (fun s ↦ dirichletHeatSemigroupGrad a (t - s) (fun y ↦ G y s) x)
      (Set.Ico 0 t) := by
  have hm := continuousOn_iteratedFDeriv_heatKernel_conv_sub false ha ht hG 1 x
  have heval := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ ℝ) ℝ
    ![1]).continuous.comp_continuousOn hm
  refine heval.congr fun s _ ↦ ?_
  dsimp only [Function.comp_apply, extChoice, Bool.cond_false]
  rw [dirichletHeatSemigroupGrad_def]
  simp [iteratedFDeriv_one_apply, fderiv_eq_smul_deriv]

private lemma continuousOn_iteratedDeriv_two_dirichletHeatSemigroup_sub {a T₀ t : ℝ} (ha : 0 < a)
    (ht : t ≤ T₀) {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀)) (x : ℝ) :
    ContinuousOn (fun s ↦ iteratedDeriv 2
      (fun z ↦ dirichletHeatSemigroup a (t - s) (fun y ↦ G y s) z) x) (Set.Ico 0 t) := by
  have hm := continuousOn_iteratedFDeriv_heatKernel_conv_sub true ha ht hG 2 x
  have heval := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝ) ℝ
    (fun _ ↦ 1)).continuous.comp_continuousOn hm
  refine heval.congr fun s hs ↦ ?_
  have hsT : s ∈ Set.Icc 0 T₀ := ⟨hs.1, hs.2.le.trans ht⟩
  dsimp only [Function.comp_apply, extChoice, Bool.cond_true]
  rw [show (fun z ↦ dirichletHeatSemigroup a (t - s) (fun y ↦ G y s) z) =
      fun z ↦ (TauCeti.heatKernel (t - s) ⋆ oddPeriodicExt a (fun y ↦ G y s)) z from
    funext fun z ↦ dirichletHeatSemigroup_eq_heatKernel_conv ha (sub_pos.mpr hs.2)
      (continuousOn_slice' hG s hsT) z]
  exact (iteratedDeriv_eq_iteratedFDeriv).symm

/-- First spatial differentiation under the Duhamel time integral on `(-a, a)`. -/
theorem hasDerivAt_integral_dirichletHeatSemigroup {a T₀ t : ℝ} (ha : 0 < a) (ht_pos : 0 < t)
    (ht_le : t ≤ T₀) {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo (-a) a) :
    IntervalIntegrable
      (fun s ↦ deriv (fun z ↦ dirichletHeatSemigroup a (t - s) (fun y ↦ G y s) z) x₀) volume 0 t ∧
    HasDerivAt
      (fun x ↦ ∫ s in (0 : ℝ)..t, dirichletHeatSemigroup a (t - s) (fun y ↦ G y s) x)
      (∫ s in (0 : ℝ)..t,
        deriv (fun z ↦ dirichletHeatSemigroup a (t - s) (fun y ↦ G y s) z) x₀) x₀ := by
  obtain ⟨MG, hMG⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hG
  simp only [Real.norm_eq_abs] at hMG
  obtain ⟨C_grad, _, hCg_bd⟩ := deriv_dirichletHeatSemigroup_le
  let M : ℝ := max MG 0
  have hM : 0 ≤ M := le_max_right _ _
  have hG_bd : ∀ s ∈ Set.Icc 0 T₀, ∀ y ∈ Set.Icc (-a) a, |G y s| ≤ M := fun s hs y hy ↦
    (hMG (y, s) ⟨hy, hs⟩).trans (le_max_left _ _)
  have hF_cont : ∀ x, ContinuousOn (fun s ↦ dirichletHeatSemigroup a (t - s) (fun y ↦ G y s) x)
      (Set.Ico 0 t) := fun x ↦ by
    have hm := continuousOn_iteratedFDeriv_heatKernel_conv_sub true ha ht_le hG 0 x
    have heval := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ ℝ) ℝ
      Fin.elim0).continuous.comp_continuousOn hm
    refine heval.congr fun s hs ↦ ?_
    have hsT : s ∈ Set.Icc 0 T₀ := ⟨hs.1, hs.2.le.trans ht_le⟩
    dsimp only [Function.comp_apply, extChoice]
    simp only [↓reduceIte, ContinuousMultilinearMap.apply_apply, iteratedFDeriv_zero_apply]
    exact dirichletHeatSemigroup_eq_heatKernel_conv ha (sub_pos.mpr hs.2)
      (continuousOn_slice' hG s hsT) x
  have hmeas_int : ∀ x, AEStronglyMeasurable
      (fun s ↦ dirichletHeatSemigroup a (t - s) (fun y ↦ G y s) x)
      (volume.restrict (Set.uIoc 0 t)) := fun x ↦ by
    have h1 := ((hF_cont x).mono Set.Ioo_subset_Ico_self).aestronglyMeasurable (μ := volume)
      measurableSet_Ioo
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← uIoc_of_le ht_pos.le] at h1
  have hF'_meas : AEStronglyMeasurable
      (fun s ↦ deriv (fun z ↦ dirichletHeatSemigroup a (t - s) (fun y ↦ G y s) z) x₀)
      (volume.restrict (Set.uIoc 0 t)) := by
    have h1 := ((continuousOn_deriv_dirichletHeatSemigroup_sub ha ht_le hG x₀).mono
      Set.Ioo_subset_Ico_self).aestronglyMeasurable (μ := volume) measurableSet_Ioo
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← uIoc_of_le ht_pos.le] at h1
  have hF_int : IntervalIntegrable
      (fun s ↦ dirichletHeatSemigroup a (t - s) (fun y ↦ G y s) x₀) volume 0 t := by
    refine (intervalIntegrable_const (c := M)).mono_fun' (hmeas_int x₀)
      (ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦ ?_)
    rw [uIoc_of_le ht_pos.le] at hs; dsimp only; rw [Real.norm_eq_abs]
    exact dirichletHeatSemigroup_sup_le ha (sub_nonneg.mpr hs.2) hM
      (continuousOn_slice' hG s ⟨hs.1.le, hs.2.trans ht_le⟩)
      (hG_bd s ⟨hs.1.le, hs.2.trans ht_le⟩) hx₀
  have hbound_int : IntervalIntegrable (fun s ↦ (C_grad * M) / Real.sqrt (t - s)) volume 0 t :=
    ((MeasureTheory.intervalIntegrable_inv_sqrt_sub ht_pos.le).const_mul (C_grad * M)).congr
      fun _ _ ↦ by ring
  have hae_ne : ∀ᵐ s ∂volume, s ≠ t := ae_iff.mpr (by simp)
  refine intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun x s ↦ deriv (fun z ↦ dirichletHeatSemigroup a (t - s) (fun y ↦ G y s) z) x)
    (Ioo_mem_nhds hx₀.1 hx₀.2) (Eventually.of_forall hmeas_int) hF_int hF'_meas ?_ hbound_int ?_
  · filter_upwards [hae_ne] with s hst hs x hx
    rw [uIoc_of_le ht_pos.le] at hs
    have hts : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
    have hsT : s ∈ Set.Icc 0 T₀ := ⟨hs.1.le, hs.2.trans ht_le⟩
    rw [Real.norm_eq_abs]
    exact (hCg_bd ha hts hM (continuousOn_slice' hG s hsT) (hG_bd s hsT) x hx).trans_eq
      (by ring)
  · filter_upwards [hae_ne] with s hst hs x _
    rw [uIoc_of_le ht_pos.le] at hs
    have hts : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
    have hsT : s ∈ Set.Icc 0 T₀ := ⟨hs.1.le, hs.2.trans ht_le⟩
    have hcd : ContDiff ℝ (⊤ : ℕ∞)
        (fun z ↦ dirichletHeatSemigroup a (t - s) (fun y ↦ G y s) z) := by
      have heq : (fun z ↦ dirichletHeatSemigroup a (t - s) (fun y ↦ G y s) z) =
          TauCeti.heatKernel (t - s) ⋆ oddPeriodicExt a (fun y ↦ G y s) :=
        funext fun z ↦ dirichletHeatSemigroup_eq_heatKernel_conv ha hts
          (continuousOn_slice' hG s hsT) z
      rw [heq]
      exact TauCeti.contDiff_heatKernel_convolution (E := ℝ) (M := M) hts
        (ae_of_all _ fun y ↦ Real.norm_eq_abs _ ▸ abs_oddPeriodicExt_le ha (hG_bd s hsT) y)
    exact (hcd.differentiable (by simp) x).hasDerivAt

private lemma iteratedDeriv_two_neg_comp {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    iteratedDeriv 2 (fun z ↦ f (-z)) x = iteratedDeriv 2 f (-x) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf2 : Differentiable ℝ (deriv f) := by
    simpa only [iteratedDeriv_one] using
      hf.differentiable_iteratedDeriv 1 (by norm_num : ((1 : ℕ) : WithTop ℕ∞) < 2)
  have hd1 : (fun z ↦ deriv (fun w ↦ f (-w)) z) = fun z ↦ -deriv f (-z) := funext fun z ↦ by
    have hhd := (hf1 (-z)).hasDerivAt.comp z (hasDerivAt_id z).neg
    simpa [Function.comp_def] using hhd.deriv
  change deriv (fun z ↦ deriv (fun w ↦ f (-w)) z) x = _
  rw [hd1]
  have hhd := ((hf2 (-x)).hasDerivAt.comp x (hasDerivAt_id x).neg).neg
  simpa [Function.comp_def] using hhd.deriv

/-- Uniform interior second spatial derivative bound for `dirichletHeatSemigroup a r` applied to
any affine function `y ↦ c * y + d` on `[-a, a]`, independent of `r > 0`. -/
theorem exists_iteratedDeriv_two_dirichletHeatSemigroup_bound_of_affine {a : ℝ} (ha : 0 < a)
    (c d : ℝ) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo (-a) a) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ Set.Ioo (x₀ - δ) (x₀ + δ) ⊆ Set.Ioo (-a) a ∧
      ∀ {r : ℝ}, 0 < r → ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ),
        |iteratedDeriv 2 (fun z ↦ dirichletHeatSemigroup a r (fun y ↦ c * y + d) z) x| ≤ C := by
  let δ : ℝ := min (x₀ - (-a)) (a - x₀) / 4
  have hδ : 0 < δ := div_pos (lt_min (by linarith [hx₀.1]) (by linarith [hx₀.2])) (by norm_num)
  have hsub : Set.Ioo (x₀ - δ) (x₀ + δ) ⊆ Set.Ioo (-a) a := fun x hx ↦ by
    have hx1 : x₀ - δ < x := hx.1
    have hx2 : x < x₀ + δ := hx.2
    dsimp [δ] at hx1 hx2
    exact ⟨by linarith [min_le_left (x₀ - (-a)) (a - x₀), hx₀.1],
      by linarith [min_le_right (x₀ - (-a)) (a - x₀), hx₀.2]⟩
  obtain ⟨C₂, hC₂_pos, hC₂⟩ :=
    TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_mul_rpow_le (E := ℝ) 2 (α := 2)
      (by norm_num)
  let φ : ℝ → ℝ := fun y ↦ c * y + d
  let Mφ : ℝ := |c| * a + |d| + 1
  have hMφ : 0 < Mφ := by positivity
  have hφ_cont : ContinuousOn φ (Set.Icc (-a) a) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousOn
  have hφ_bd : ∀ y ∈ Set.Icc (-a) a, |φ y| ≤ Mφ := fun y hy ↦ by
    have hay : |y| ≤ a := abs_le.mpr hy
    have h1 : |c * y| ≤ |c| * a := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hay (abs_nonneg c)
    dsimp [φ, Mφ]; linarith [abs_add_le (c * y) d]
  let C : ℝ := 2 * Mφ / δ ^ 2 * C₂ + 1
  refine ⟨δ, C, hδ, by positivity, hsub, fun {r} hr x hx ↦ ?_⟩
  let g := oddPeriodicExt a φ
  have hg_meas : AEStronglyMeasurable g volume := aestronglyMeasurable_oddPeriodicExt ha hφ_cont
  have hg_bd : ∀ y : ℝ, |g y| ≤ Mφ := abs_oddPeriodicExt_le ha hφ_bd
  have hg_norm : ∀ᵐ y : ℝ, ‖g y‖ ≤ Mφ := ae_of_all _ fun y ↦ Real.norm_eq_abs _ ▸ hg_bd y
  have hconv_eq : (fun z ↦ dirichletHeatSemigroup a r φ z) = fun z ↦ (TauCeti.heatKernel r ⋆ g) z :=
    funext fun z ↦ dirichletHeatSemigroup_eq_heatKernel_conv ha hr hφ_cont z
  have hifd := TauCeti.iteratedFDeriv_heatKernel_convolution_eq_integral_sub (E := ℝ) hr hg_meas
    hg_norm (by decide : (2 : ℕ) ≠ 0) x
  have h_int : Integrable (fun z : ℝ ↦
      (iteratedFDeriv ℝ 2 (TauCeti.heatKernel r : ℝ → ℝ) z).smulRight
        (g (x - z) - g x)) volume := by
    have hk_int := TauCeti.integrable_iteratedFDeriv_heatKernel (E := ℝ) hr 2
    have hkc : Continuous (fun z : ℝ ↦ iteratedFDeriv ℝ 2 (TauCeti.heatKernel r : ℝ → ℝ) z) :=
      (TauCeti.contDiff_heatKernel (E := ℝ) (k := ⊤) r).continuous_iteratedFDeriv le_top
    have hgm : Measurable (fun z : ℝ ↦ g (x - z) - g x) := by
      have hge : g = extChoice true a φ := by ext y; simp [g, extChoice]
      rw [hge]
      exact ((measurable_extChoice ha hφ_cont).comp (measurable_const.sub measurable_id)).sub
        measurable_const
    refine (hk_int.norm.mul_const (2 * Mφ)).mono'
      ((ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin 2 ↦ ℝ) ℝ
        |>.isBoundedBilinearMap.continuous).comp_aestronglyMeasurable
          (hkc.aestronglyMeasurable.prodMk hgm.aestronglyMeasurable)) (ae_of_all _ fun z ↦ ?_)
    rw [ContinuousMultilinearMap.norm_smulRight, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (by linarith [hg_bd (x - z), hg_bd x])) (norm_nonneg _)
  have happ :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝ) ℝ (fun _ ↦ 1)).integral_comp_comm h_int
  have hid : iteratedDeriv 2 (fun z ↦ dirichletHeatSemigroup a r φ z) x =
      ∫ z : ℝ, iteratedDeriv 2 (TauCeti.heatKernel r : ℝ → ℝ) z * (g (x - z) - g x) := by
    rw [hconv_eq, iteratedDeriv_eq_iteratedFDeriv, hifd]
    change (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝ) ℝ (fun _ ↦ 1))
        (∫ z : ℝ, (iteratedFDeriv ℝ 2 (TauCeti.heatKernel r : ℝ → ℝ) z).smulRight
          (g (x - z) - g x)) = _
    rw [← happ]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp [iteratedDeriv_eq_iteratedFDeriv]
  let F : ℝ → ℝ := fun z ↦ iteratedDeriv 2 (TauCeti.heatKernel r : ℝ → ℝ) z * (g (x - z) - g x)
  have hF_int : Integrable F volume := by
    refine ((TauCeti.integrable_iteratedFDeriv_heatKernel (E := ℝ) hr 2).norm.mul_const
      (2 * Mφ)).mono' ?_ (ae_of_all _ fun z ↦ ?_)
    · exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝ) ℝ
        (fun _ ↦ 1)).continuous.comp_aestronglyMeasurable h_int.aestronglyMeasurable).congr
        (ae_of_all _ fun z ↦ by
          simp [F, iteratedDeriv_eq_iteratedFDeriv, ContinuousMultilinearMap.smulRight_apply])
    · rw [Real.norm_eq_abs, abs_mul]
      have hK2 : |iteratedDeriv 2 (TauCeti.heatKernel r : ℝ → ℝ) z| ≤
          ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel r : ℝ → ℝ) z‖ := by
        rw [← Real.norm_eq_abs, iteratedDeriv_eq_iteratedFDeriv]
        exact ContinuousMultilinearMap.le_opNorm _ (fun _ ↦ 1) |>.trans_eq (by simp)
      exact mul_le_mul hK2 ((abs_sub _ _).trans (by linarith [hg_bd (x - z), hg_bd x]))
        (abs_nonneg _) (norm_nonneg _)
  have hinner : ∫ z in Set.Ioc (-δ) δ, F z = 0 := by
    have hK_even : ∀ z : ℝ, iteratedDeriv 2 (TauCeti.heatKernel r : ℝ → ℝ) (-z) =
        iteratedDeriv 2 (TauCeti.heatKernel r : ℝ → ℝ) z := fun z ↦ by
      have hcd := TauCeti.contDiff_heatKernel (E := ℝ) (k := (2 : ℕ)) r
      rw [← iteratedDeriv_two_neg_comp hcd z]
      congr 1; ext w; exact TauCeti.heatKernel_neg r w
    let F_odd : ℝ → ℝ := fun z ↦ iteratedDeriv 2 (TauCeti.heatKernel r : ℝ → ℝ) z * (-c * z)
    have hF_eq : Set.EqOn F F_odd (Set.Ioc (-δ) δ) := fun z hz ↦ by
      have hx_cc : x ∈ Set.Icc (-a) a := Ioo_subset_Icc_self (hsub hx)
      have hxz_cc : x - z ∈ Set.Icc (-a) a := by
        have h1 : x₀ - 2 * δ ≥ -a := by
          dsimp [δ]; linarith [min_le_left (x₀ - (-a)) (a - x₀), hx₀.1]
        have h2 : x₀ + 2 * δ ≤ a := by
          dsimp [δ]; linarith [min_le_right (x₀ - (-a)) (a - x₀), hx₀.2]
        exact ⟨by linarith [hx.1, hz.2, h1], by linarith [hx.2, hz.1, h2]⟩
      dsimp only [F, F_odd, g]
      rw [oddPeriodicExt_eq_of_mem_Icc ha φ hxz_cc, oddPeriodicExt_eq_of_mem_Icc ha φ hx_cc]
      dsimp [φ]; ring
    rw [setIntegral_congr_fun measurableSet_Ioc hF_eq,
      ← intervalIntegral.integral_of_le (by linarith : -δ ≤ δ)]
    have hneg := intervalIntegral.integral_comp_neg F_odd (a := -δ) (b := δ)
    simp only [neg_neg] at hneg
    have hodd : ∫ z in (-δ)..δ, F_odd (-z) = -∫ z in (-δ)..δ, F_odd z := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun z _ ↦ by
        dsimp [F_odd]; rw [hK_even z]; ring
    linarith only [hneg, hodd]
  have hsplit : ∫ z : ℝ, F z = (∫ z in Set.Ioc (-δ) δ, F z) +
      ∫ z in (Set.Ioc (-δ) δ)ᶜ, F z := by
    rw [← setIntegral_univ, ← Set.union_compl_self (Set.Ioc (-δ) δ),
      setIntegral_union disjoint_compl_right measurableSet_Ioc.compl
        hF_int.integrableOn hF_int.integrableOn]
  have houter_int : Integrable (fun z : ℝ ↦
      (2 * Mφ / δ ^ 2) * (‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel r : ℝ → ℝ) z‖ * ‖z‖ ^ (2 : ℝ)))
      volume :=
    (TauCeti.integrable_norm_iteratedFDeriv_heatKernel_mul_rpow (E := ℝ) hr 2
      (by norm_num : (0 : ℝ) ≤ 2)).const_mul _
  have houter : |∫ z in (Set.Ioc (-δ) δ)ᶜ, F z| ≤ 2 * Mφ / δ ^ 2 * C₂ := by
    refine (abs_integral_le_integral_abs).trans ?_
    have hmono1 : ∫ z in (Set.Ioc (-δ) δ)ᶜ, |F z| ≤ ∫ z in (Set.Ioc (-δ) δ)ᶜ,
        (2 * Mφ / δ ^ 2) *
          (‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel r : ℝ → ℝ) z‖ * ‖z‖ ^ (2 : ℝ)) := by
      refine setIntegral_mono_on hF_int.abs.integrableOn houter_int.integrableOn
        measurableSet_Ioc.compl fun z hz ↦ ?_
      have hz_abs : δ ≤ |z| := by
        rw [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at hz
        rcases hz with h1 | h2
        · exact (by linarith : δ ≤ -z).trans (neg_le_abs z)
        · exact h2.le.trans (le_abs_self z)
      have h1_le : 1 ≤ ‖z‖ ^ (2 : ℝ) / δ ^ 2 := by
        rw [Real.norm_eq_abs, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast,
          one_le_div (sq_pos_of_pos hδ)]
        exact pow_le_pow_left₀ hδ.le hz_abs 2
      have hK2 : |iteratedDeriv 2 (TauCeti.heatKernel r : ℝ → ℝ) z| ≤
          ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel r : ℝ → ℝ) z‖ := by
        rw [← Real.norm_eq_abs, iteratedDeriv_eq_iteratedFDeriv]
        exact ContinuousMultilinearMap.le_opNorm _ (fun _ ↦ 1) |>.trans_eq (by simp)
      calc
        |F z| = |iteratedDeriv 2 (TauCeti.heatKernel r : ℝ → ℝ) z| * |g (x - z) - g x| :=
            abs_mul _ _
        _ ≤ ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel r : ℝ → ℝ) z‖ * (2 * Mφ) :=
            mul_le_mul hK2 ((abs_sub _ _).trans (by linarith [hg_bd (x - z), hg_bd x]))
              (abs_nonneg _) (norm_nonneg _)
        _ ≤ (‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel r : ℝ → ℝ) z‖ * (2 * Mφ)) *
              (‖z‖ ^ (2 : ℝ) / δ ^ 2) :=
            le_mul_of_one_le_right (by positivity) h1_le
        _ = (2 * Mφ / δ ^ 2) *
              (‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel r : ℝ → ℝ) z‖ * ‖z‖ ^ (2 : ℝ)) := by ring
    have hmono2 : ∫ z in (Set.Ioc (-δ) δ)ᶜ, (2 * Mφ / δ ^ 2) *
          (‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel r : ℝ → ℝ) z‖ * ‖z‖ ^ (2 : ℝ)) ≤
        ∫ z : ℝ, (2 * Mφ / δ ^ 2) *
          (‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel r : ℝ → ℝ) z‖ * ‖z‖ ^ (2 : ℝ)) :=
      setIntegral_le_integral houter_int (ae_of_all _ fun z ↦ by positivity)
    have hker : ∫ z : ℝ,
        (‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel r : ℝ → ℝ) z‖ * ‖z‖ ^ (2 : ℝ)) ≤ C₂ := by
      have h1 : r ^ (((2 : ℝ) - (2 : ℕ)) / 2) = 1 := by norm_num
      exact (hC₂ r hr).trans_eq (by rw [h1, mul_one])
    exact (hmono1.trans hmono2).trans (by
      rw [MeasureTheory.integral_const_mul]
      exact mul_le_mul_of_nonneg_left hker (by positivity))
  rw [hid, hsplit, hinner, zero_add]
  exact houter.trans (by dsimp [C]; linarith)

private lemma iteratedDeriv_two_dirichletHeatSemigroup_eq_integral {a r : ℝ} (ha : 0 < a)
    (hr : 0 < r) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc (-a) a)) (x : ℝ) :
    iteratedDeriv 2 (fun z ↦ dirichletHeatSemigroup a r φ z) x =
      ∫ z : ℝ, iteratedDeriv 2 (TauCeti.heatKernel r : ℝ → ℝ) z * oddPeriodicExt a φ (x - z) := by
  obtain ⟨M, hM⟩ := exists_abs_bound_Icc' hφ
  have hmeas : AEStronglyMeasurable (oddPeriodicExt a φ) volume :=
    aestronglyMeasurable_oddPeriodicExt ha hφ
  have hnorm : ∀ᵐ y : ℝ, ‖oddPeriodicExt a φ y‖ ≤ M :=
    ae_of_all _ fun y ↦ Real.norm_eq_abs _ ▸ abs_oddPeriodicExt_le ha hM y
  have hconv_eq : (fun z ↦ dirichletHeatSemigroup a r φ z) =
      fun z ↦ (TauCeti.heatKernel r ⋆ oddPeriodicExt a φ) z :=
    funext fun z ↦ dirichletHeatSemigroup_eq_heatKernel_conv ha hr hφ z
  have hifd := TauCeti.iteratedFDeriv_heatKernel_convolution (E := ℝ) hr hmeas hnorm 2 x
  have h_int : Integrable (fun z : ℝ ↦
      (iteratedFDeriv ℝ 2 (TauCeti.heatKernel r : ℝ → ℝ) z).smulRight
        (oddPeriodicExt a φ (x - z))) volume := by
    have hk_int := TauCeti.integrable_iteratedFDeriv_heatKernel (E := ℝ) hr 2
    have hkc : Continuous (fun z ↦ iteratedFDeriv ℝ 2 (TauCeti.heatKernel r : ℝ → ℝ) z) :=
      (TauCeti.contDiff_heatKernel (E := ℝ) (k := ⊤) r).continuous_iteratedFDeriv le_top
    have hgm : Measurable (fun z : ℝ ↦ oddPeriodicExt a φ (x - z)) := by
      have hge : oddPeriodicExt a φ = extChoice true a φ := by ext y; simp [extChoice]
      rw [hge]
      exact (measurable_extChoice ha hφ).comp (measurable_const.sub measurable_id)
    refine (hk_int.norm.mul_const M).mono'
      ((ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin 2 ↦ ℝ) ℝ
        |>.isBoundedBilinearMap.continuous).comp_aestronglyMeasurable
          (hkc.aestronglyMeasurable.prodMk hgm.aestronglyMeasurable)) (ae_of_all _ fun z ↦ ?_)
    rw [ContinuousMultilinearMap.norm_smulRight, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_oddPeriodicExt_le ha hM (x - z)) (norm_nonneg _)
  have happ :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝ) ℝ (fun _ ↦ 1)).integral_comp_comm h_int
  rw [hconv_eq, iteratedDeriv_eq_iteratedFDeriv, hifd]
  change (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝ) ℝ (fun _ ↦ 1))
      (∫ z : ℝ, (iteratedFDeriv ℝ 2 (TauCeti.heatKernel r : ℝ → ℝ) z).smulRight
        (oddPeriodicExt a φ (x - z))) = _
  rw [← happ]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp [iteratedDeriv_eq_iteratedFDeriv]

/-- For $r > 0$, $x \in (-a, a)$, and $\ell_\pm(y) = (a \pm y) / (2a)$, the second spatial
derivative $\partial_{xx}(e^{r \Delta}\ell_\pm)(x)$ is non-positive. -/
theorem iteratedDeriv_two_dirichletHeatSemigroup_affine_nonpos {a r sgn : ℝ} (ha : 0 < a)
    (hr : 0 < r) (hsgn : sgn = 1 ∨ sgn = -1) {x : ℝ} (hx : x ∈ Set.Ioo (-a) a) :
    iteratedDeriv 2 (fun z ↦ dirichletHeatSemigroup a r (fun y ↦ (a + sgn * y) / (2 * a)) z) x ≤
      0 := by
  let ell : ℝ → ℝ := fun y ↦ (a + sgn * y) / (2 * a)
  let ψ : ℕ → ℝ → ℝ := fun k y ↦ ell y - ell y ^ (k + 2)
  have hell_cont : Continuous ell :=
    ((continuous_const.add (continuous_const.mul continuous_id)).div_const (2 * a))
  have hell_cd : ContDiff ℝ ⊤ ell :=
    ((contDiff_const.add (contDiff_const.mul contDiff_id)).div_const (2 * a))
  have hell_bounds_Icc : ∀ y ∈ Set.Icc (-a) a, 0 ≤ ell y ∧ ell y ≤ 1 := fun y hy ↦ by
    rcases hsgn with rfl | rfl <;> dsimp [ell]
    · constructor
      · exact div_nonneg (by linarith [hy.1]) (by positivity)
      · rw [div_le_one (by positivity)]; linarith [hy.2]
    · constructor
      · exact div_nonneg (by linarith [hy.2]) (by positivity)
      · rw [div_le_one (by positivity)]; linarith [hy.1]
  have hell_bounds_Ioo : ∀ y ∈ Set.Ioo (-a) a, 0 < ell y ∧ ell y < 1 := fun y hy ↦ by
    rcases hsgn with rfl | rfl <;> dsimp [ell]
    · constructor
      · exact div_pos (by linarith [hy.1]) (by positivity)
      · rw [div_lt_one (by positivity)]; linarith [hy.2]
    · constructor
      · exact div_pos (by linarith [hy.2]) (by positivity)
      · rw [div_lt_one (by positivity)]; linarith [hy.1]
  have hψ_neg : ∀ k : ℕ, ψ k (-a) = 0 := fun k ↦ by
    rcases hsgn with rfl | rfl <;> dsimp [ψ, ell]
    · rw [show a + 1 * -a = 0 by ring, zero_div, zero_pow (by omega), sub_zero]
    · rw [show (a + -1 * -a) / (2 * a) = 1 by field_simp [ha.ne']; ring, one_pow, sub_self]
  have hψ_pos : ∀ k : ℕ, ψ k a = 0 := fun k ↦ by
    rcases hsgn with rfl | rfl <;> dsimp [ψ, ell]
    · rw [show (a + 1 * a) / (2 * a) = 1 by field_simp [ha.ne']; ring, one_pow, sub_self]
    · rw [show a + -1 * a = 0 by ring, zero_div, zero_pow (by omega), sub_zero]
  have hψ_cd : ∀ k : ℕ, ContDiff ℝ 2 (ψ k) := fun k ↦
    (hell_cd.of_le le_top).sub ((hell_cd.pow (k + 2)).of_le le_top)
  have hψ_bd : ∀ k : ℕ, ∀ y ∈ Set.Icc (-a) a, |ψ k y| ≤ 1 := fun k y hy ↦ by
    obtain ⟨h0, h1⟩ := hell_bounds_Icc y hy
    have hp1 : 0 ≤ ell y ^ (k + 2) := pow_nonneg h0 _
    have hp2 : ell y ^ (k + 2) ≤ ell y := by
      have : ell y ^ (k + 2) ≤ ell y ^ 1 := pow_le_pow_of_le_one h0 h1 (by omega)
      simpa using this
    rw [abs_le]; constructor <;> dsimp [ψ] <;> linarith
  have hψ_d2 : ∀ k : ℕ, ∀ y : ℝ, iteratedDeriv 2 (ψ k) y =
      -(((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ell y ^ k / (4 * a ^ 2)) := by
    intro k y
    have hell_d : ∀ z : ℝ, HasDerivAt ell (sgn / (2 * a)) z := fun z ↦ by
      have h1 := (((hasDerivAt_id z).const_mul sgn).const_add a).div_const (2 * a)
      simpa [ell, mul_one] using h1
    have hderiv1 : deriv (ψ k) = fun z ↦
        sgn / (2 * a) - ((k + 2 : ℕ) : ℝ) * ell z ^ (k + 1) * (sgn / (2 * a)) := funext fun z ↦ by
      have hpow : HasDerivAt (fun y ↦ ell y ^ (k + 2))
          (((k + 2 : ℕ) : ℝ) * ell z ^ (k + 1) * (sgn / (2 * a))) z := by
        have h0 := (hell_d z).pow (k + 2)
        change HasDerivAt (fun y ↦ ell y ^ (k + 2)) _ z at h0
        simpa only [show k + 2 - 1 = k + 1 by omega] using h0
      exact ((hell_d z).sub hpow).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv1]
    have hd2 : HasDerivAt (fun z ↦
        sgn / (2 * a) - ((k + 2 : ℕ) : ℝ) * ell z ^ (k + 1) * (sgn / (2 * a)))
        (0 - ((k + 2 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * ell y ^ k * (sgn / (2 * a))) *
          (sgn / (2 * a))) y := by
      have hpow : HasDerivAt (fun z ↦ ell z ^ (k + 1))
          (((k + 1 : ℕ) : ℝ) * ell y ^ k * (sgn / (2 * a))) y := by
        have h0 := (hell_d y).pow (k + 1)
        change HasDerivAt (fun z ↦ ell z ^ (k + 1)) _ y at h0
        simpa only [Nat.add_sub_cancel] using h0
      exact (hasDerivAt_const y _).sub ((hpow.const_mul _).mul_const _)
    rw [hd2.deriv]
    have hsgn2 : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    calc
      0 - ((k + 2 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * ell y ^ k * (sgn / (2 * a))) * (sgn / (2 * a))
        = -(((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ell y ^ k * ((sgn * sgn) / (4 * a ^ 2))) := by
            ring
      _ = -(((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ell y ^ k / (4 * a ^ 2)) := by
            rw [hsgn2]; ring
  have hle0 : ∀ k : ℕ,
      iteratedDeriv 2 (fun z ↦ dirichletHeatSemigroup a r (ψ k) z) x ≤ 0 := fun k ↦ by
    rw [iteratedDeriv_two_dirichletHeatSemigroup_eq ha hr (hψ_cd k).contDiffOn (hψ_neg k)
      (hψ_pos k) x, dirichletHeatSemigroup_def]
    dsimp only; simp only [hr, ↓reduceIte]
    have ha_le : -a ≤ a := by linarith
    have hker_cont : ContinuousOn (fun y ↦ ProbabilityTheory.dirichlet1DKernel a (2 * r) x y)
        (Set.Icc (-a) a) :=
      (ProbabilityTheory.continuousOn_dirichlet1DKernel ha).comp
        (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
        fun _ _ ↦ ⟨Set.mem_Ioi.mpr (by positivity), trivial, trivial⟩
    have hψ2_c : ContinuousOn (iteratedDeriv 2 (ψ k)) (Set.Icc (-a) a) :=
      ((hψ_cd k).continuous_iteratedDeriv 2 (by norm_num)).continuousOn
    have hprod_int : IntegrableOn (fun y ↦
        ProbabilityTheory.dirichlet1DKernel a (2 * r) x y * iteratedDeriv 2 (ψ k) y)
        (Set.Ioc (-a) a) volume :=
      (hker_cont.mul hψ2_c).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hae : ∀ᵐ y ∂volume, y ∈ Set.Ioc (-a) a →
        ProbabilityTheory.dirichlet1DKernel a (2 * r) x y * iteratedDeriv 2 (ψ k) y ≤ 0 := by
      filter_upwards [ae_iff.mpr (by simp : volume {y : ℝ | ¬ (y ≠ a)} = 0)] with y hya hy
      have hy_oo : y ∈ Set.Ioo (-a) a := ⟨hy.1, lt_of_le_of_ne hy.2 hya⟩
      have hK_nn : 0 ≤ ProbabilityTheory.dirichlet1DKernel a (2 * r) x y :=
        ProbabilityTheory.dirichlet1DKernel_nonneg ha (by positivity) hx hy_oo
      have hd2_np : iteratedDeriv 2 (ψ k) y ≤ 0 := by
        rw [hψ_d2 k y]
        have h0 := (hell_bounds_Icc y (Ioo_subset_Icc_self hy_oo)).1
        exact neg_nonpos.mpr (by positivity)
      exact mul_nonpos_of_nonneg_of_nonpos hK_nn hd2_np
    rw [intervalIntegral.integral_of_le ha_le]
    have hmono := setIntegral_mono_ae_restrict hprod_int (integrableOn_zero)
      ((ae_restrict_iff' measurableSet_Ioc).mpr hae)
    simpa using hmono
  have htend : Tendsto
      (fun k : ℕ ↦ iteratedDeriv 2 (fun z ↦ dirichletHeatSemigroup a r (ψ k) z) x) atTop
      (𝓝 (iteratedDeriv 2 (fun z ↦ dirichletHeatSemigroup a r ell z) x)) := by
    have hrew : ∀ k : ℕ, iteratedDeriv 2 (fun z ↦ dirichletHeatSemigroup a r (ψ k) z) x =
        ∫ z : ℝ, iteratedDeriv 2 (TauCeti.heatKernel r : ℝ → ℝ) z *
          oddPeriodicExt a (ψ k) (x - z) := fun k ↦
      iteratedDeriv_two_dirichletHeatSemigroup_eq_integral ha hr (hψ_cd k).continuous.continuousOn x
    have hrew_lim : iteratedDeriv 2 (fun z ↦ dirichletHeatSemigroup a r ell z) x =
        ∫ z : ℝ, iteratedDeriv 2 (TauCeti.heatKernel r : ℝ → ℝ) z *
          oddPeriodicExt a ell (x - z) :=
      iteratedDeriv_two_dirichletHeatSemigroup_eq_integral ha hr hell_cont.continuousOn x
    simp_rw [hrew]; rw [hrew_lim]
    have hK_cont : Continuous (fun z : ℝ ↦ iteratedDeriv 2 (TauCeti.heatKernel r : ℝ → ℝ) z) := by
      have h1 : Continuous (fun z : ℝ ↦ iteratedFDeriv ℝ 2 (TauCeti.heatKernel r : ℝ → ℝ) z) :=
        (TauCeti.contDiff_heatKernel (E := ℝ) (k := ⊤) r).continuous_iteratedFDeriv le_top
      exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝ) ℝ
        (fun _ ↦ 1)).continuous.comp h1).congr fun z ↦ by
        simp [iteratedDeriv_eq_iteratedFDeriv]
    have hK_int : Integrable (fun z : ℝ ↦ ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel r : ℝ → ℝ) z‖)
        volume :=
      (TauCeti.integrable_iteratedFDeriv_heatKernel (E := ℝ) hr 2).norm
    let S : Set ℝ := Set.range (fun n : ℤ ↦ x + a - 2 * a * (n : ℝ))
    have hS_zero : ∀ᵐ z : ℝ ∂volume, z ∉ S := by
      have hm : volume S = 0 := (Set.countable_range _).measure_zero volume
      exact ae_iff.mpr (by rwa [show {z : ℝ | ¬ z ∉ S} = S from Set.ext fun _ ↦ not_not])
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun z ↦ ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel r : ℝ → ℝ) z‖) ?_ hK_int ?_ ?_
    · intro k
      have hgm : Measurable (fun z : ℝ ↦ oddPeriodicExt a (ψ k) (x - z)) := by
        have hge : oddPeriodicExt a (ψ k) = extChoice true a (ψ k) := by
          ext y; simp [extChoice]
        rw [hge]
        exact (measurable_extChoice ha (hψ_cd k).continuous.continuousOn).comp
          (measurable_const.sub measurable_id)
      exact hK_cont.aestronglyMeasurable.mul hgm.aestronglyMeasurable
    · intro k
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_mul]
      have hK2 : |iteratedDeriv 2 (TauCeti.heatKernel r : ℝ → ℝ) z| ≤
          ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel r : ℝ → ℝ) z‖ := by
        rw [← Real.norm_eq_abs, iteratedDeriv_eq_iteratedFDeriv]
        exact ContinuousMultilinearMap.le_opNorm _ (fun _ ↦ 1) |>.trans_eq (by simp)
      have hbd := abs_oddPeriodicExt_le ha (hψ_bd k) (x - z)
      calc
        |iteratedDeriv 2 (TauCeti.heatKernel r : ℝ → ℝ) z| * |oddPeriodicExt a (ψ k) (x - z)|
          ≤ ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel r : ℝ → ℝ) z‖ * 1 :=
              mul_le_mul hK2 hbd (abs_nonneg _) (norm_nonneg _)
        _ = ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel r : ℝ → ℝ) z‖ := mul_one _
    · filter_upwards [hS_zero] with z hzS
      have h4a : 0 < 4 * a := by positivity
      let q : ℤ := ⌊((x - z) + a) / (4 * a)⌋
      let w : ℝ := (x - z) - 4 * a * (q : ℝ)
      have hw1 : -a ≤ w := by
        dsimp [w, q]; linarith [(le_div_iff₀ h4a).mp (Int.floor_le (((x - z) + a) / (4 * a)))]
      have hw2 : w < 3 * a := by
        dsimp [w, q]
        linarith [(div_lt_iff₀ h4a).mp (Int.lt_floor_add_one (((x - z) + a) / (4 * a)))]
      have hw_ne_neg : w ≠ -a := fun heq ↦ hzS ⟨2 * q, by
        dsimp [w] at heq; push_cast; linarith⟩
      have hw_ne_pos : w ≠ a := fun heq ↦ hzS ⟨2 * q + 1, by
        dsimp [w] at heq; push_cast; linarith⟩
      have htend_ext : Tendsto (fun k : ℕ ↦ oddPeriodicExt a (ψ k) (x - z)) atTop
          (𝓝 (oddPeriodicExt a ell (x - z))) := by
        simp only [oddPeriodicExt_def, ha, ↓reduceIte]
        change Tendsto (fun k : ℕ ↦ if w ≤ a then ψ k w else -ψ k (2 * a - w)) atTop
          (𝓝 (if w ≤ a then ell w else -ell (2 * a - w)))
        split_ifs with hle
        · have hw_oo : w ∈ Set.Ioo (-a) a := ⟨lt_of_le_of_ne hw1 hw_ne_neg.symm,
            lt_of_le_of_ne hle hw_ne_pos⟩
          obtain ⟨h0, h1⟩ := hell_bounds_Ioo w hw_oo
          have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).comp
            (tendsto_add_atTop_nat 2)
          simpa [ψ] using tendsto_const_nhds.sub hpow
        · have hw_oo : 2 * a - w ∈ Set.Ioo (-a) a :=
            ⟨by linarith [hw2], by linarith [not_le.mp hle]⟩
          obtain ⟨h0, h1⟩ := hell_bounds_Ioo (2 * a - w) hw_oo
          have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).comp
            (tendsto_add_atTop_nat 2)
          simpa [ψ] using (tendsto_const_nhds.sub hpow).neg
      exact tendsto_const_nhds.mul htend_ext
  exact le_of_tendsto htend (Eventually.of_forall hle0)

/-- For $\ell_\pm(y) = (a \pm y) / (2a)$, $t > 0$, and $x \in (-a, a)$, the second spatial
derivative satisfies $\int_0^t |\partial_{xx}(e^{(t-s)\Delta} \ell_\pm)(x)|\,ds \le 1$. -/
theorem integral_abs_iteratedDeriv_two_dirichletHeatSemigroup_affine_le {a t sgn : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hsgn : sgn = 1 ∨ sgn = -1) {x : ℝ} (hx : x ∈ Set.Ioo (-a) a) :
    IntervalIntegrable (fun s ↦ |iteratedDeriv 2
      (fun z ↦ dirichletHeatSemigroup a (t - s) (fun y ↦ (a + sgn * y) / (2 * a)) z) x|)
      volume 0 t ∧
    ∫ s in (0 : ℝ)..t, |iteratedDeriv 2
      (fun z ↦ dirichletHeatSemigroup a (t - s) (fun y ↦ (a + sgn * y) / (2 * a)) z) x| ≤ 1 := by
  let ell : ℝ → ℝ := fun y ↦ (a + sgn * y) / (2 * a)
  let g : ℝ → ℝ := fun s ↦ |iteratedDeriv 2 (fun z ↦ dirichletHeatSemigroup a (t - s) ell z) x|
  have hell_aff : ell = fun y ↦ (sgn / (2 * a)) * y + (1 / 2) := funext fun y ↦ by
    dsimp [ell]; field_simp [ha.ne']; ring
  have hell_cont : ContinuousOn ell (Set.Icc (-a) a) :=
    ((continuous_const.add (continuous_const.mul continuous_id)).div_const (2 * a)).continuousOn
  have hell_bounds : ∀ y ∈ Set.Icc (-a) a, 0 ≤ ell y ∧ ell y ≤ 1 := fun y hy ↦ by
    rcases hsgn with rfl | rfl <;> dsimp [ell]
    · exact ⟨div_nonneg (by linarith [hy.1]) (by positivity),
        (div_le_one (by positivity)).mpr (by linarith [hy.2])⟩
    · exact ⟨div_nonneg (by linarith [hy.2]) (by positivity),
        (div_le_one (by positivity)).mpr (by linarith [hy.1])⟩
  obtain ⟨δ, C, hδ, hC, _, hbd⟩ :=
    exists_iteratedDeriv_two_dirichletHeatSemigroup_bound_of_affine ha (sgn / (2 * a)) (1 / 2) hx
  have hbd_ell : ∀ {r : ℝ}, 0 < r →
      |iteratedDeriv 2 (fun z ↦ dirichletHeatSemigroup a r ell z) x| ≤ C := fun {r} hr ↦ by
    rw [hell_aff]
    exact hbd hr x ⟨by linarith, by linarith⟩
  have hG_cont : ContinuousOn (Function.uncurry (fun (y _ : ℝ) ↦ ell y))
      (Set.Icc (-a) a ×ˢ Set.Icc 0 t) :=
    hell_cont.comp continuousOn_fst fun _ hp ↦ hp.1
  have hg_cont : ContinuousOn g (Set.Ico 0 t) :=
    (continuousOn_iteratedDeriv_two_dirichletHeatSemigroup_sub ha le_rfl hG_cont x).abs
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioc 0 t)) := by
    have h1 := (hg_cont.mono Set.Ioo_subset_Ico_self).aestronglyMeasurable (μ := volume)
      measurableSet_Ioo
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h1
  have hg_int : IntervalIntegrable g volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
    refine (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono' hg_meas
      ((ae_restrict_iff' measurableSet_Ioc).mpr ?_)
    filter_upwards [ae_iff.mpr (by simp : volume {s : ℝ | ¬ (s ≠ t)} = 0)] with s hst hs
    rw [Real.norm_eq_abs, abs_abs]
    exact hbd_ell (sub_pos.mpr (lt_of_le_of_ne hs.2 hst))
  refine ⟨hg_int, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  let η : ℝ := min (t / 2) (ε / C)
  have hη_pos : 0 < η := lt_min (half_pos ht) (div_pos hε hC)
  have hη_lt : η < t := (min_le_left _ _).trans_lt (half_lt_self ht)
  have hCη : C * η ≤ ε := by
    have : η ≤ ε / C := min_le_right _ _
    exact (mul_le_mul_of_nonneg_left this hC.le).trans_eq (mul_div_cancel₀ ε hC.ne')
  let u : ℝ := t - η
  have hu0 : 0 < u := sub_pos.mpr hη_lt
  have hut : u < t := sub_lt_self t hη_pos
  have hg_0u : IntervalIntegrable g volume 0 u := hg_int.mono_set (by
    rw [uIcc_of_le hu0.le, uIcc_of_le ht.le]; exact Set.Icc_subset_Icc_right hut.le)
  have hg_ut : IntervalIntegrable g volume u t := hg_int.mono_set (by
    rw [uIcc_of_le hut.le, uIcc_of_le ht.le]; exact Set.Icc_subset_Icc_left hu0.le)
  let F : ℝ → ℝ := fun s ↦ dirichletHeatSemigroup a (t - s) ell x
  have hF_deriv : ∀ s ∈ Set.uIcc 0 u, HasDerivAt F (g s) s := by
    intro s hs
    rw [uIcc_of_le hu0.le] at hs
    have hst : s < t := hs.2.trans_lt hut
    have hts : 0 < t - s := sub_pos.mpr hst
    obtain ⟨M, hM⟩ := exists_abs_bound_Icc' hell_cont
    have hd := (TauCeti.hasDerivAt_heatKernel_convolution (E := ℝ) hts
      (ae_of_all _ fun y ↦ Real.norm_eq_abs _ ▸ abs_oddPeriodicExt_le ha hM y) x).comp s
      (by simpa using (hasDerivAt_id s).const_sub t)
    rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real,
      show (TauCeti.heatKernel (t - s) ⋆ oddPeriodicExt a ell) =
        fun z ↦ dirichletHeatSemigroup a (t - s) ell z from
      funext fun z ↦ (dirichletHeatSemigroup_eq_heatKernel_conv ha hts hell_cont z).symm,
      mul_neg_one, ← abs_of_nonpos (iteratedDeriv_two_dirichletHeatSemigroup_affine_nonpos
        ha hts hsgn hx)] at hd
    exact hd.congr_of_eventuallyEq (eventually_of_mem (Iio_mem_nhds hst) fun r hr ↦
      dirichletHeatSemigroup_eq_heatKernel_conv ha (sub_pos.mpr hr) hell_cont x)
  have h0u_eq : ∫ s in (0 : ℝ)..u, g s = F u - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hg_0u
  have hF_bounds : ∀ {r : ℝ}, 0 < r → 0 ≤ dirichletHeatSemigroup a r ell x ∧
      dirichletHeatSemigroup a r ell x ≤ 1 := fun {r} hr ↦ by
    refine ⟨?_, (le_abs_self _).trans (dirichletHeatSemigroup_sup_le ha hr.le zero_le_one
      hell_cont (fun y hy ↦ abs_le.mpr ⟨by linarith [(hell_bounds y hy).1],
        (hell_bounds y hy).2⟩) hx)⟩
    rw [dirichletHeatSemigroup_def]; dsimp only; simp only [hr, ↓reduceIte]
    have ha_le : -a ≤ a := by linarith
    have hker_cont : ContinuousOn (fun y ↦ ProbabilityTheory.dirichlet1DKernel a (2 * r) x y)
        (Set.Icc (-a) a) :=
      (ProbabilityTheory.continuousOn_dirichlet1DKernel ha).comp
        (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
        fun _ _ ↦ ⟨Set.mem_Ioi.mpr (by positivity), trivial, trivial⟩
    have hprod_int : IntegrableOn (fun y ↦
        ProbabilityTheory.dirichlet1DKernel a (2 * r) x y * ell y) (Set.Ioc (-a) a) volume :=
      (hker_cont.mul hell_cont).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hae : ∀ᵐ y ∂volume, y ∈ Set.Ioc (-a) a →
        0 ≤ ProbabilityTheory.dirichlet1DKernel a (2 * r) x y * ell y := by
      filter_upwards [ae_iff.mpr (by simp : volume {y : ℝ | ¬ (y ≠ a)} = 0)] with y hya hy
      have hy_oo : y ∈ Set.Ioo (-a) a := ⟨hy.1, lt_of_le_of_ne hy.2 hya⟩
      exact mul_nonneg (ProbabilityTheory.dirichlet1DKernel_nonneg ha (by positivity) hx hy_oo)
        (hell_bounds y (Ioo_subset_Icc_self hy_oo)).1
    rw [intervalIntegral.integral_of_le ha_le]
    have hmono := setIntegral_mono_ae_restrict (integrableOn_zero) hprod_int
      ((ae_restrict_iff' measurableSet_Ioc).mpr hae)
    simpa using hmono
  have h0u_le : ∫ s in (0 : ℝ)..u, g s ≤ 1 := by
    obtain ⟨_, hu_le⟩ := hF_bounds (sub_pos.mpr hut)
    obtain ⟨h0_nn, _⟩ := hF_bounds (by simpa using ht : 0 < t - 0)
    have hFu : F u ≤ 1 := hu_le
    have hF0 : 0 ≤ F 0 := h0_nn
    linarith [h0u_eq, hFu, hF0]
  have hut_le : ∫ s in u..t, g s ≤ ε := by
    have hmono : ∫ s in u..t, g s ≤ ∫ _ in u..t, C := by
      rw [intervalIntegral.integral_of_le hut.le, intervalIntegral.integral_of_le hut.le]
      refine setIntegral_mono_ae_restrict hg_ut.1 (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        ((ae_restrict_iff' measurableSet_Ioc).mpr ?_)
      filter_upwards [ae_iff.mpr (by simp : volume {s : ℝ | ¬ (s ≠ t)} = 0)] with s hst hs
      exact hbd_ell (sub_pos.mpr (lt_of_le_of_ne hs.2 hst))
    have hc_eq : ∫ _ in u..t, C = C * η := by
      simp only [intervalIntegral.integral_const, smul_eq_mul, u]
      ring
    linarith [hmono, hc_eq, hCη]
  have hsplit : ∫ s in (0 : ℝ)..t, g s = (∫ s in (0 : ℝ)..u, g s) + ∫ s in u..t, g s :=
    (intervalIntegral.integral_add_adjacent_intervals hg_0u hg_ut).symm
  linarith [h0u_le, hut_le, hsplit]

private lemma contDiff_dirichletHeatSemigroup {a r : ℝ} (ha : 0 < a) (hr : 0 < r) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc (-a) a)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ dirichletHeatSemigroup a r φ z) := by
  obtain ⟨M, hM⟩ := exists_abs_bound_Icc' hφ
  have heq : (fun z ↦ dirichletHeatSemigroup a r φ z) =
      TauCeti.heatKernel r ⋆ oddPeriodicExt a φ :=
    funext fun z ↦ dirichletHeatSemigroup_eq_heatKernel_conv ha hr hφ z
  rw [heq]
  exact TauCeti.contDiff_heatKernel_convolution (E := ℝ) (M := M) hr
    (ae_of_all _ fun y ↦ Real.norm_eq_abs _ ▸ abs_oddPeriodicExt_le ha hM y)

private lemma iteratedDeriv_two_add {f g : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x : ℝ) :
    iteratedDeriv 2 (fun z ↦ f z + g z) x = iteratedDeriv 2 f x + iteratedDeriv 2 g x := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by simp)
  have hg1 : Differentiable ℝ g := hg.differentiable (by simp)
  have hf2 : Differentiable ℝ (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.differentiable_iteratedDeriv 1 (by simp)
  have hg2 : Differentiable ℝ (deriv g) := by
    simpa only [iteratedDeriv_one] using hg.differentiable_iteratedDeriv 1 (by simp)
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
    iteratedDeriv_succ, iteratedDeriv_one]
  change deriv (fun z ↦ deriv (fun w ↦ f w + g w) z) x = deriv (deriv f) x + deriv (deriv g) x
  have hd1 : (fun z ↦ deriv (fun w ↦ f w + g w) z) = fun z ↦ deriv f z + deriv g z :=
    funext fun z ↦ deriv_add (hf1 z) (hg1 z)
  rw [hd1]
  exact deriv_add (hf2 x) (hg2 x)

private lemma iteratedDeriv_two_const_mul {c : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : ℝ) :
    iteratedDeriv 2 (fun z ↦ c * f z) x = c * iteratedDeriv 2 f x := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by simp)
  have hf2 : Differentiable ℝ (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.differentiable_iteratedDeriv 1 (by simp)
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
  change deriv (fun z ↦ deriv (fun w ↦ c * f w) z) x = c * deriv (deriv f) x
  have hd1 : (fun z ↦ deriv (fun w ↦ c * f w) z) = fun z ↦ c * deriv f z :=
    funext fun z ↦ deriv_const_mul c (hf1 z)
  rw [hd1]
  exact deriv_const_mul c (hf2 x)

/-- Boundary-affine decomposition of $\partial_{xx}(e^{r\Delta} \varphi)(x)$ for $r > 0$,
$x \in (-a, a)$, and $\varphi \in C^1([-a, a])$. -/
theorem iteratedDeriv_two_dirichletHeatSemigroup_decomp {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    {φ φ' : ℝ → ℝ}
    (hφ : ∀ y ∈ Set.Icc (-a) a, HasDerivWithinAt φ (φ' y) (Set.Icc (-a) a) y)
    (hφ'_cont : ContinuousOn φ' (Set.Icc (-a) a)) (x : ℝ) :
    let ellMinus : ℝ → ℝ := fun y ↦ (a + (-1) * y) / (2 * a)
    let ellPlus : ℝ → ℝ := fun y ↦ (a + 1 * y) / (2 * a)
    let φTilde' : ℝ → ℝ := fun y ↦ φ' y - (φ a - φ (-a)) / (2 * a)
    iteratedDeriv 2 (fun z ↦ dirichletHeatSemigroup a r φ z) x =
      dirichletHeatSemigroupGrad a r φTilde' x +
        φ (-a) * iteratedDeriv 2 (fun z ↦ dirichletHeatSemigroup a r ellMinus z) x +
        φ a * iteratedDeriv 2 (fun z ↦ dirichletHeatSemigroup a r ellPlus z) x := by
  intro ellMinus ellPlus φTilde'
  let φTilde : ℝ → ℝ := fun y ↦ φ y - φ (-a) * ellMinus y - φ a * ellPlus y
  have hellM_c : ContinuousOn ellMinus (Set.Icc (-a) a) :=
    ((continuous_const.add (continuous_const.mul continuous_id)).div_const (2 * a)).continuousOn
  have hellP_c : ContinuousOn ellPlus (Set.Icc (-a) a) :=
    ((continuous_const.add (continuous_const.mul continuous_id)).div_const (2 * a)).continuousOn
  have hφ_c : ContinuousOn φ (Set.Icc (-a) a) := fun y hy ↦ (hφ y hy).continuousWithinAt
  have hφT_c : ContinuousOn φTilde (Set.Icc (-a) a) :=
    (hφ_c.sub (continuousOn_const.mul hellM_c)).sub (continuousOn_const.mul hellP_c)
  have hφT'_c : ContinuousOn φTilde' (Set.Icc (-a) a) :=
    hφ'_cont.sub continuousOn_const
  have hφT_neg : φTilde (-a) = 0 := by
    dsimp [φTilde, ellMinus, ellPlus]
    field_simp [ha.ne']; ring
  have hφT_pos : φTilde a = 0 := by
    dsimp [φTilde, ellMinus, ellPlus]
    field_simp [ha.ne']; ring
  have hφT_d : ∀ y ∈ Set.Icc (-a) a,
      HasDerivWithinAt φTilde (φTilde' y) (Set.Icc (-a) a) y := fun y hy ↦ by
    have hdM : HasDerivWithinAt ellMinus (-1 / (2 * a)) (Set.Icc (-a) a) y := by
      have h1 := ((hasDerivAt_id y).const_mul (-1 : ℝ)).const_add a
      exact (h1.div_const (2 * a)).congr_deriv (by simp) |>.hasDerivWithinAt
    have hdP : HasDerivWithinAt ellPlus (1 / (2 * a)) (Set.Icc (-a) a) y := by
      have h1 := ((hasDerivAt_id y).const_mul (1 : ℝ)).const_add a
      exact (h1.div_const (2 * a)).congr_deriv (by simp) |>.hasDerivWithinAt
    have hd := ((hφ y hy).sub (hdM.const_mul (φ (-a)))).sub (hdP.const_mul (φ a))
    refine hd.congr_deriv ?_
    dsimp [φTilde']; field_simp [ha.ne']; ring
  have hsem_eq : (fun z ↦ dirichletHeatSemigroup a r φ z) = fun z ↦
      dirichletHeatSemigroup a r φTilde z +
        φ (-a) * dirichletHeatSemigroup a r ellMinus z +
        φ a * dirichletHeatSemigroup a r ellPlus z := funext fun z ↦ by
    have hsplit_fun : φ = fun y ↦ (φTilde y + φ (-a) * ellMinus y) + φ a * ellPlus y :=
      funext fun y ↦ by dsimp [φTilde]; ring
    have h1 := dirichletHeatSemigroup_add ha hr.le
      (φ := fun y ↦ φTilde y + φ (-a) * ellMinus y) (ψ := fun y ↦ φ a * ellPlus y)
      (hφT_c.add (continuousOn_const.mul hellM_c)) (continuousOn_const.mul hellP_c) z
    have h2 := dirichletHeatSemigroup_add ha hr.le
      (φ := φTilde) (ψ := fun y ↦ φ (-a) * ellMinus y)
      hφT_c (continuousOn_const.mul hellM_c) z
    conv_lhs => rw [hsplit_fun]
    rw [h1, h2, dirichletHeatSemigroup_const_mul' hr.le ellMinus z,
      dirichletHeatSemigroup_const_mul' hr.le ellPlus z]
  have hcdT := contDiff_dirichletHeatSemigroup ha hr hφT_c
  have hcdM := contDiff_dirichletHeatSemigroup ha hr hellM_c
  have hcdP := contDiff_dirichletHeatSemigroup ha hr hellP_c
  have hcdM' : ContDiff ℝ (⊤ : ℕ∞)
      (fun z ↦ φ (-a) * dirichletHeatSemigroup a r ellMinus z) :=
    contDiff_const.mul hcdM
  have hcdP' : ContDiff ℝ (⊤ : ℕ∞)
      (fun z ↦ φ a * dirichletHeatSemigroup a r ellPlus z) :=
    contDiff_const.mul hcdP
  rw [hsem_eq, iteratedDeriv_two_add (hcdT.add hcdM') hcdP' x,
    iteratedDeriv_two_add hcdT hcdM' x, iteratedDeriv_two_const_mul hcdM x,
    iteratedDeriv_two_const_mul hcdP x]
  have hT_eq : iteratedDeriv 2 (fun z ↦ dirichletHeatSemigroup a r φTilde z) x =
      dirichletHeatSemigroupGrad a r φTilde' x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : (fun z ↦ deriv (fun w ↦ dirichletHeatSemigroup a r φTilde w) z) =
        fun z ↦ (TauCeti.heatKernel r ⋆ evenPeriodicExt a φTilde') z := funext fun z ↦ by
      rw [deriv_dirichletHeatSemigroup_eq_neumann_of_hasDerivWithinAt ha hr hφT_d hφT'_c
        hφT_neg hφT_pos z, neumannHeatSemigroup_eq_heatKernel_conv ha hr hφT'_c z]
    change deriv (fun z ↦ deriv (fun w ↦ dirichletHeatSemigroup a r φTilde w) z) x = _
    rw [hd1, dirichletHeatSemigroupGrad_def]
  rw [hT_eq]

/-- Second spatial differentiation under the Duhamel time integral on `(-a, a)` for $C^{1, 0}$
source $G(y, s)$ (without assuming $G(\pm a, s) = 0$). -/
theorem hasDerivAt_integral_deriv_dirichletHeatSemigroup {a T₀ t : ℝ} (ha : 0 < a) (ht_pos : 0 < t)
    (ht_le : t ≤ T₀) {G G_y : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀))
    (hGy : ContinuousOn (Function.uncurry G_y) (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀))
    (hderiv : ∀ s ∈ Set.Icc 0 T₀, ∀ y ∈ Set.Icc (-a) a,
      HasDerivWithinAt (fun z ↦ G z s) (G_y y s) (Set.Icc (-a) a) y)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo (-a) a) :
    let ellMinus : ℝ → ℝ := fun y ↦ (a + (-1) * y) / (2 * a)
    let ellPlus : ℝ → ℝ := fun y ↦ (a + 1 * y) / (2 * a)
    let GTilde_y : ℝ → ℝ → ℝ := fun y s ↦ G_y y s - (G a s - G (-a) s) / (2 * a)
    IntervalIntegrable (fun s ↦ iteratedDeriv 2
      (fun z ↦ dirichletHeatSemigroup a (t - s) (fun y ↦ G y s) z) x₀) volume 0 t ∧
    IntervalIntegrable (fun s ↦ dirichletHeatSemigroupGrad a (t - s) (fun y ↦ GTilde_y y s) x₀)
      volume 0 t ∧
    IntervalIntegrable (fun s ↦ G (-a) s * iteratedDeriv 2
      (fun z ↦ dirichletHeatSemigroup a (t - s) ellMinus z) x₀) volume 0 t ∧
    IntervalIntegrable (fun s ↦ G a s * iteratedDeriv 2
      (fun z ↦ dirichletHeatSemigroup a (t - s) ellPlus z) x₀) volume 0 t ∧
    HasDerivAt
      (fun x ↦ ∫ s in (0 : ℝ)..t,
        deriv (fun z ↦ dirichletHeatSemigroup a (t - s) (fun y ↦ G y s) z) x)
      (∫ s in (0 : ℝ)..t, iteratedDeriv 2
        (fun z ↦ dirichletHeatSemigroup a (t - s) (fun y ↦ G y s) z) x₀) x₀ := by
  intro ellMinus ellPlus GTilde_y
  obtain ⟨MG, hMG⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hG
  obtain ⟨MGy, hMGy⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hGy
  simp only [Real.norm_eq_abs] at hMG hMGy
  let M_G : ℝ := max MG 0
  let M_Gy : ℝ := max MGy 0
  have hM_G : 0 ≤ M_G := le_max_right _ _
  have hM_Gy : 0 ≤ M_Gy := le_max_right _ _
  have hG_bd : ∀ s ∈ Set.Icc 0 T₀, ∀ y ∈ Set.Icc (-a) a, |G y s| ≤ M_G := fun s hs y hy ↦
    (hMG (y, s) ⟨hy, hs⟩).trans (le_max_left _ _)
  have hGy_bd : ∀ s ∈ Set.Icc 0 T₀, ∀ y ∈ Set.Icc (-a) a, |G_y y s| ≤ M_Gy := fun s hs y hy ↦
    (hMGy (y, s) ⟨hy, hs⟩).trans (le_max_left _ _)
  have hGTilde_cont : ContinuousOn (Function.uncurry GTilde_y)
      (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀) := by
    have ha_mem : a ∈ Set.Icc (-a) a := ⟨by linarith, le_rfl⟩
    have hna_mem : -a ∈ Set.Icc (-a) a := ⟨le_rfl, by linarith⟩
    have hGa : ContinuousOn (fun p : ℝ × ℝ ↦ G a p.2) (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀) :=
      hG.comp (continuousOn_const.prodMk continuousOn_snd) fun _ hp ↦ ⟨ha_mem, hp.2⟩
    have hGna : ContinuousOn (fun p : ℝ × ℝ ↦ G (-a) p.2) (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀) :=
      hG.comp (continuousOn_const.prodMk continuousOn_snd) fun _ hp ↦ ⟨hna_mem, hp.2⟩
    exact hGy.sub ((hGa.sub hGna).div_const _)
  have hGTilde_bd : ∀ s ∈ Set.Icc 0 T₀, ∀ y ∈ Set.Icc (-a) a,
      |GTilde_y y s| ≤ M_Gy + M_G / a := fun s hs y hy ↦ by
    have h1 := hGy_bd s hs y hy
    have h2 : |(G a s - G (-a) s) / (2 * a)| ≤ M_G / a := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * a), div_le_div_iff₀ (by positivity) ha]
      have ha1 := hG_bd s hs a ⟨by linarith, le_rfl⟩
      have ha2 := hG_bd s hs (-a) ⟨le_rfl, by linarith⟩
      nlinarith [abs_sub (G a s) (G (-a) s)]
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  obtain ⟨C_grad, hCg_pos, hCg_bd⟩ := dirichletHeatSemigroupGrad_sup_le
  have hellM_aff : ellMinus = fun y ↦ (-1 / (2 * a)) * y + (1 / 2) := funext fun y ↦ by
    dsimp [ellMinus]; field_simp [ha.ne']; ring
  have hellP_aff : ellPlus = fun y ↦ (1 / (2 * a)) * y + (1 / 2) := funext fun y ↦ by
    dsimp [ellPlus]; field_simp [ha.ne']; ring
  obtain ⟨δM, CM, hδM, hCM, hsubM, hbdM⟩ :=
    exists_iteratedDeriv_two_dirichletHeatSemigroup_bound_of_affine ha (-1 / (2 * a)) (1 / 2) hx₀
  obtain ⟨δP, CP, hδP, hCP, hsubP, hbdP⟩ :=
    exists_iteratedDeriv_two_dirichletHeatSemigroup_bound_of_affine ha (1 / (2 * a)) (1 / 2) hx₀
  let δ : ℝ := min δM δP
  have hδ : 0 < δ := lt_min hδM hδP
  have hsub_oo : Set.Ioo (x₀ - δ) (x₀ + δ) ⊆ Set.Ioo (-a) a := fun x hx ↦
    hsubM ⟨by linarith [hx.1, min_le_left δM δP], by linarith [hx.2, min_le_left δM δP]⟩
  have hbdM_δ : ∀ {r : ℝ}, 0 < r → ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ),
      |iteratedDeriv 2 (fun z ↦ dirichletHeatSemigroup a r ellMinus z) x| ≤ CM := by
    intro r hr x hx
    rw [hellM_aff]
    exact hbdM hr x ⟨by linarith [hx.1, min_le_left δM δP],
      by linarith [hx.2, min_le_left δM δP]⟩
  have hbdP_δ : ∀ {r : ℝ}, 0 < r → ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ),
      |iteratedDeriv 2 (fun z ↦ dirichletHeatSemigroup a r ellPlus z) x| ≤ CP := by
    intro r hr x hx
    rw [hellP_aff]
    exact hbdP hr x ⟨by linarith [hx.1, min_le_right δM δP],
      by linarith [hx.2, min_le_right δM δP]⟩
  let M_tilde : ℝ := M_Gy + M_G / a
  have hM_tilde : 0 ≤ M_tilde := by positivity
  let bound : ℝ → ℝ := fun s ↦ (C_grad * M_tilde) / Real.sqrt (t - s) + M_G * (CM + CP)
  have hbound_int : IntervalIntegrable bound volume 0 t :=
    (((MeasureTheory.intervalIntegrable_inv_sqrt_sub ht_pos.le).const_mul
      (C_grad * M_tilde)).congr fun _ _ ↦ by ring).add intervalIntegrable_const
  have hF_meas : ∀ x, AEStronglyMeasurable
      (fun s ↦ deriv (fun z ↦ dirichletHeatSemigroup a (t - s) (fun y ↦ G y s) z) x)
      (volume.restrict (Set.uIoc 0 t)) := fun x ↦ by
    have h1 := ((continuousOn_deriv_dirichletHeatSemigroup_sub ha ht_le hG x).mono
      Set.Ioo_subset_Ico_self).aestronglyMeasurable (μ := volume) measurableSet_Ioo
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← uIoc_of_le ht_pos.le] at h1
  have hF'_meas : AEStronglyMeasurable (fun s ↦ iteratedDeriv 2
      (fun z ↦ dirichletHeatSemigroup a (t - s) (fun y ↦ G y s) z) x₀)
      (volume.restrict (Set.uIoc 0 t)) := by
    have h1 := ((continuousOn_iteratedDeriv_two_dirichletHeatSemigroup_sub ha ht_le hG x₀).mono
      Set.Ioo_subset_Ico_self).aestronglyMeasurable (μ := volume) measurableSet_Ioo
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← uIoc_of_le ht_pos.le] at h1
  have hF_int : IntervalIntegrable
      (fun s ↦ deriv (fun z ↦ dirichletHeatSemigroup a (t - s) (fun y ↦ G y s) z) x₀)
      volume 0 t :=
    (hasDerivAt_integral_dirichletHeatSemigroup ha ht_pos ht_le hG hx₀).1
  have hae_ne : ∀ᵐ s ∂volume, s ≠ t := ae_iff.mpr (by simp)
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun x s ↦ iteratedDeriv 2
      (fun z ↦ dirichletHeatSemigroup a (t - s) (fun y ↦ G y s) z) x)
    (Ioo_mem_nhds (sub_lt_self x₀ hδ) (lt_add_of_pos_right x₀ hδ))
    (Eventually.of_forall hF_meas) hF_int hF'_meas ?_ hbound_int ?_
  · have hGT_int : IntervalIntegrable
        (fun s ↦ dirichletHeatSemigroupGrad a (t - s) (fun y ↦ GTilde_y y s) x₀) volume 0 t := by
      have hmeas : AEStronglyMeasurable
          (fun s ↦ dirichletHeatSemigroupGrad a (t - s) (fun y ↦ GTilde_y y s) x₀)
          (volume.restrict (Set.Ioc 0 t)) := by
        have h1 := ((continuousOn_dirichletHeatSemigroupGrad_sub ha ht_le hGTilde_cont x₀).mono
          Set.Ioo_subset_Ico_self).aestronglyMeasurable (μ := volume) measurableSet_Ioo
        rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h1
      have hbi : IntegrableOn (fun s ↦ (C_grad * M_tilde) / Real.sqrt (t - s)) (Set.Ioc 0 t)
          volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le).mp
          (((MeasureTheory.intervalIntegrable_inv_sqrt_sub ht_pos.le).const_mul
            (C_grad * M_tilde)).congr fun _ _ ↦ by ring)
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le).mpr
        (hbi.mono' hmeas ((ae_restrict_iff' measurableSet_Ioc).mpr ?_))
      filter_upwards [hae_ne] with s hst hs
      have hts : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
      have hsT : s ∈ Set.Icc 0 T₀ := ⟨hs.1.le, hs.2.trans ht_le⟩
      rw [Real.norm_eq_abs]
      exact (hCg_bd ha hts hM_tilde (continuousOn_slice' hGTilde_cont s hsT)
        (hGTilde_bd s hsT) x₀ hx₀).trans_eq (by ring)
    have hM_int : IntervalIntegrable (fun s ↦ G (-a) s * iteratedDeriv 2
        (fun z ↦ dirichletHeatSemigroup a (t - s) ellMinus z) x₀) volume 0 t := by
      have hellM_c : ContinuousOn (Function.uncurry (fun (y _ : ℝ) ↦ ellMinus y))
          (Set.Icc (-a) a ×ˢ Set.Icc 0 t) :=
        ((continuous_const.add (continuous_const.mul continuous_id)).div_const
          (2 * a)).continuousOn.comp continuousOn_fst fun _ hp ↦ hp.1
      have hGa_c : ContinuousOn (fun s ↦ G (-a) s) (Set.Ico 0 t) :=
        hG.comp (continuousOn_const.prodMk continuousOn_id) fun s (hs : s ∈ Set.Ico 0 t) ↦
          ⟨⟨le_rfl, by linarith⟩, hs.1, hs.2.le.trans ht_le⟩
      have hcont : ContinuousOn (fun s ↦ G (-a) s * iteratedDeriv 2
          (fun z ↦ dirichletHeatSemigroup a (t - s) ellMinus z) x₀) (Set.Ico 0 t) :=
        hGa_c.mul (continuousOn_iteratedDeriv_two_dirichletHeatSemigroup_sub ha le_rfl hellM_c x₀)
      have hmeas : AEStronglyMeasurable (fun s ↦ G (-a) s * iteratedDeriv 2
          (fun z ↦ dirichletHeatSemigroup a (t - s) ellMinus z) x₀)
          (volume.restrict (Set.Ioc 0 t)) := by
        have h1 := (hcont.mono Set.Ioo_subset_Ico_self).aestronglyMeasurable (μ := volume)
          measurableSet_Ioo
        rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h1
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le).mpr
        ((integrableOn_const (C := M_G * CM) (hs := measure_Ioc_lt_top.ne)).mono' hmeas
          ((ae_restrict_iff' measurableSet_Ioc).mpr ?_))
      filter_upwards [hae_ne] with s hst hs
      have hts : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
      have hsT : s ∈ Set.Icc 0 T₀ := ⟨hs.1.le, hs.2.trans ht_le⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hG_bd s hsT (-a) ⟨le_rfl, by linarith⟩)
        (hbdM_δ hts x₀ ⟨by linarith, by linarith⟩) (abs_nonneg _) hM_G
    have hP_int : IntervalIntegrable (fun s ↦ G a s * iteratedDeriv 2
        (fun z ↦ dirichletHeatSemigroup a (t - s) ellPlus z) x₀) volume 0 t := by
      have hellP_c : ContinuousOn (Function.uncurry (fun (y _ : ℝ) ↦ ellPlus y))
          (Set.Icc (-a) a ×ˢ Set.Icc 0 t) :=
        ((continuous_const.add (continuous_const.mul continuous_id)).div_const
          (2 * a)).continuousOn.comp continuousOn_fst fun _ hp ↦ hp.1
      have hGa_c : ContinuousOn (fun s ↦ G a s) (Set.Ico 0 t) :=
        hG.comp (continuousOn_const.prodMk continuousOn_id) fun s (hs : s ∈ Set.Ico 0 t) ↦
          ⟨⟨by linarith, le_rfl⟩, hs.1, hs.2.le.trans ht_le⟩
      have hcont : ContinuousOn (fun s ↦ G a s * iteratedDeriv 2
          (fun z ↦ dirichletHeatSemigroup a (t - s) ellPlus z) x₀) (Set.Ico 0 t) :=
        hGa_c.mul (continuousOn_iteratedDeriv_two_dirichletHeatSemigroup_sub ha le_rfl hellP_c x₀)
      have hmeas : AEStronglyMeasurable (fun s ↦ G a s * iteratedDeriv 2
          (fun z ↦ dirichletHeatSemigroup a (t - s) ellPlus z) x₀)
          (volume.restrict (Set.Ioc 0 t)) := by
        have h1 := (hcont.mono Set.Ioo_subset_Ico_self).aestronglyMeasurable (μ := volume)
          measurableSet_Ioo
        rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h1
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le).mpr
        ((integrableOn_const (C := M_G * CP) (hs := measure_Ioc_lt_top.ne)).mono' hmeas
          ((ae_restrict_iff' measurableSet_Ioc).mpr ?_))
      filter_upwards [hae_ne] with s hst hs
      have hts : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
      have hsT : s ∈ Set.Icc 0 T₀ := ⟨hs.1.le, hs.2.trans ht_le⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hG_bd s hsT a ⟨by linarith, le_rfl⟩)
        (hbdP_δ hts x₀ ⟨by linarith, by linarith⟩) (abs_nonneg _) hM_G
    exact ⟨hmain.1, hGT_int, hM_int, hP_int, hmain.2⟩
  · filter_upwards [hae_ne] with s hst hs x hx
    rw [uIoc_of_le ht_pos.le] at hs
    have hts : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
    have hsT : s ∈ Set.Icc 0 T₀ := ⟨hs.1.le, hs.2.trans ht_le⟩
    rw [Real.norm_eq_abs, iteratedDeriv_two_dirichletHeatSemigroup_decomp ha hts (hderiv s hsT)
      (continuousOn_slice' hGy s hsT) x]
    have h1 := hCg_bd ha hts hM_tilde (continuousOn_slice' hGTilde_cont s hsT)
      (hGTilde_bd s hsT) x (hsub_oo hx)
    have h2 : |G (-a) s * iteratedDeriv 2
        (fun z ↦ dirichletHeatSemigroup a (t - s) ellMinus z) x| ≤ M_G * CM := by
      rw [abs_mul]
      exact mul_le_mul (hG_bd s hsT (-a) ⟨le_rfl, by linarith⟩) (hbdM_δ hts x hx) (abs_nonneg _)
        hM_G
    have h3 : |G a s * iteratedDeriv 2
        (fun z ↦ dirichletHeatSemigroup a (t - s) ellPlus z) x| ≤ M_G * CP := by
      rw [abs_mul]
      exact mul_le_mul (hG_bd s hsT a ⟨by linarith, le_rfl⟩) (hbdP_δ hts x hx) (abs_nonneg _)
        hM_G
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    dsimp only [bound]
    linarith [h1, h2, h3, show C_grad * M_tilde / Real.sqrt (t - s) =
      C_grad / Real.sqrt (t - s) * M_tilde by ring]
  · filter_upwards [hae_ne] with s hst hs x _
    rw [uIoc_of_le ht_pos.le] at hs
    have hts : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
    have hsT : s ∈ Set.Icc 0 T₀ := ⟨hs.1.le, hs.2.trans ht_le⟩
    have hcd := contDiff_dirichletHeatSemigroup ha hts (continuousOn_slice' hG s hsT)
    have hf2 :
        Differentiable ℝ (deriv (fun z ↦ dirichletHeatSemigroup a (t - s) (fun y ↦ G y s) z)) :=
      by simpa only [iteratedDeriv_one] using hcd.differentiable_iteratedDeriv 1 (by simp)
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hf2 x).hasDerivAt

end DuhamelSpatialDeriv
end Papers.arxiv_1403_7547
