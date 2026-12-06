module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilias Diakonikolas, Rocco A. Servedio,
   Li-Yang Tan, and Andrew Wan, "A Regularity Lemma and Low-Weight Approximators for Low-Degree
   Polynomial Threshold Functions", toc-v010a002, DOI: https://doi.org/10.4086/toc.2014.v010a002.
   Original paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied.
   See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.Invariance
public import CslibFrontier.Foundations.Probability.Multilinear.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.toc_v010a002.Defs
import CslibFrontier.Foundations.BooleanAnalysis.InvarianceLevy
import CslibFrontier.Foundations.MeasureTheory.Integral.CauchySchwarz
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Multilinear.Bonami
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.toc_v010a002.CarberyWrightLoc

/-!
# Gaussian Polynomial Anti-Concentration (Carbery–Wright) and Invariance Principle

Proves Theorems 2.4 and 2.5 of Diakonikolas–Servedio–Tan–Wan (`toc-v010a002`) strictly under
standard Lean axioms:

* **Theorem 2.4** (`Papers.toc_v010a002.carberyWright_multilinear`,
  `Papers.toc_v010a002.theorem_2_4`, Carbery–Wright anti-concentration for multilinear Gaussian
  polynomials): `Pr_{G ~ N^n}[|p(G) - t| ≤ ε * √Var[p(G)]] ≤ constCW * d * ε^{1 / d}`.
* **Theorem 2.5** (`Papers.toc_v010a002.theorem_2_5`, Mossel–O'Donnell–Oleszkiewicz invariance
  principle in Kolmogorov distance):
  `|Pr_x[p(x) ≤ t] - Pr_G[p(G) ≤ t]| ≤ constMOO * d * τ^{1 / (8 d)}`.
-/

public section

namespace Papers.toc_v010a002

open Cslib Cslib.BitString Finset MeasureTheory ProbabilityTheory Polynomial Set
open scoped BigOperators ENNReal RealInnerProductSpace

/-- Explicit universal constant in Theorem 2.4 (Carbery–Wright anti-concentration). -/
@[expose] def constCW : ℝ := 9000000

/-- Explicit universal constant in Theorem 2.5 (MOO invariance in Kolmogorov distance). -/
@[expose] def constMOO : ℝ := 8 * (constCW + 1)

/-- `constCW` is at least `1`. -/
theorem one_le_constCW : 1 ≤ constCW := by
  unfold constCW; norm_num

/-- `constCW` is nonnegative. -/
theorem constCW_nonneg : 0 ≤ constCW :=
  le_trans zero_le_one one_le_constCW

/-- `constMOO` is at least `1`. -/
theorem one_le_constMOO : 1 ≤ constMOO := by
  unfold constMOO constCW; norm_num

/-- `constMOO` is nonnegative. -/
theorem constMOO_nonneg : 0 ≤ constMOO :=
  le_trans zero_le_one one_le_constMOO

section Localization

/-- `L¹`-normalized Gaussian Carbery–Wright inequality on a closed ball `closedBall 0 R`. -/
private theorem carberyWright_L1_ball {m d : ℕ} (hd : 1 ≤ d) {c : Finset (Fin (m + 1)) → ℝ}
    (hc : ∀ S, d < #S → c S = 0) {R α : ℝ} (hα : 0 < α) :
    let γ := stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))
    let P : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ multilinearEval c (WithLp.ofLp x)
    let K₀ : Set (EuclideanSpace ℝ (Fin (m + 1))) := Metric.closedBall 0 R
    γ.real (K₀ ∩ {x | |P x| ≤ α}) * (∫ x in K₀, |P x| ∂γ) ^ (1 / (d : ℝ)) ≤
      3000000 * (d : ℝ) * α ^ (1 / (d : ℝ)) := by
  intro γ P K₀
  have hP_cont : Continuous P := (continuous_multilinearEval c).comp (PiLp.continuous_ofLp 2 _)
  have hK₀_comp : IsCompact K₀ := isCompact_closedBall 0 R
  have hK₀_conv : Convex ℝ K₀ := convex_closedBall 0 R
  have hZ_nn : 0 ≤ γ.real K₀ := measureReal_nonneg
  have hZ_le1 : γ.real K₀ ≤ 1 := by
    calc γ.real K₀ ≤ γ.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := by simp [Measure.real_def, measure_univ]
  rcases hZ_nn.eq_or_lt with hZ0 | hZ_pos
  · have hmeas0 : γ.real (K₀ ∩ {x | |P x| ≤ α}) = 0 :=
      le_antisymm ((measureReal_mono Set.inter_subset_left).trans (by linarith)) measureReal_nonneg
    rw [hmeas0, zero_mul]; positivity
  have hA_nn : 0 ≤ ∫ x in K₀, |P x| ∂γ :=
    setIntegral_nonneg hK₀_comp.isClosed.measurableSet fun _ _ ↦ abs_nonneg _
  rcases hA_nn.eq_or_lt with hA0 | hA_pos
  · rw [← hA0, Real.zero_rpow (by positivity), mul_zero]; positivity
  by_contra hgt
  push Not at hgt
  let Z₀ : ℝ := γ.real K₀
  let A : ℝ := (∫ x in K₀, |P x| ∂γ) / Z₀
  have hA_val_pos : 0 < A := div_pos hA_pos hZ_pos
  let lam : ℝ := (3000000 * (d : ℝ) * α ^ (1 / (d : ℝ))) / A ^ (1 / (d : ℝ))
  have hlam_pos : 0 < lam := by positivity
  -- Continuous bump `φ x ∈ [0, 1]` with `1_{{|P| ≤ α}} ≤ φ ≤ 1_{{|P| ≤ 2 α}}`.
  let φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ max 0 (min 1 (2 - |P x| / α))
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_ge : ∀ x, (if |P x| ≤ α then (1 : ℝ) else 0) ≤ φ x := by
    intro x
    by_cases hx : |P x| ≤ α
    · rw [ite_eq_left hx]
      have hdiv : |P x| / α ≤ 1 := (div_le_one hα).2 hx
      dsimp [φ]; rw [min_eq_left (by linarith)]; norm_num
    · rw [ite_eq_right hx]; exact le_max_left _ _
  have hφ_le : ∀ x, φ x ≤ if |P x| ≤ 2 * α then (1 : ℝ) else 0 := by
    intro x
    by_cases hx : |P x| ≤ 2 * α
    · rw [ite_eq_left hx]; exact max_le (by norm_num) (min_le_left _ _)
    · rw [ite_eq_right hx]
      have hdiv : 2 < |P x| / α := (lt_div_iff₀ hα).2 (by linarith)
      dsimp [φ]
      have hmin : min 1 (2 - |P x| / α) ≤ 0 := (min_le_right _ _).trans (by linarith)
      exact max_le le_rfl hmin
  let g₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ |P x| - A
  let g₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ φ x - lam
  have hg₁_cont : Continuous g₁ := by fun_prop
  have hg₂_cont : Continuous g₂ := by fun_prop
  have hint_K0_abs : IntegrableOn (fun x ↦ |P x|) K₀ γ := by
    obtain ⟨Mp, hMp⟩ := hK₀_comp.exists_bound_of_continuousOn hP_cont.abs.continuousOn
    refine IntegrableOn.of_bound (measure_lt_top γ K₀)
      hP_cont.abs.aestronglyMeasurable (max Mp 0) ?_
    filter_upwards [ae_restrict_mem hK₀_comp.isClosed.measurableSet] with x hx
    exact (hMp x hx).trans (le_max_left _ _)
  have hint_K0_φ : IntegrableOn φ K₀ γ := by
    refine IntegrableOn.of_bound (measure_lt_top γ K₀) hφ_cont.aestronglyMeasurable 1 ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le (by norm_num) (min_le_left _ _)
  have hg₁_int : ∫ x in K₀, g₁ x ∂γ = 0 := by
    dsimp [g₁]
    rw [integral_sub hint_K0_abs (integrableOn_const (measure_ne_top γ K₀)), setIntegral_const,
      smul_eq_mul, mul_comm]
    dsimp [A, Z₀]
    rw [div_mul_cancel₀ _ hZ_pos.ne', sub_self]
  have hg₂_int : 0 < ∫ x in K₀, g₂ x ∂γ := by
    dsimp [g₂]
    rw [integral_sub hint_K0_φ (integrableOn_const (measure_ne_top γ K₀)), setIntegral_const,
      smul_eq_mul]
    have hφ_lb : γ.real (K₀ ∩ {x | |P x| ≤ α}) ≤ ∫ x in K₀, φ x ∂γ := by
      have hmeas_E : MeasurableSet (K₀ ∩ {x | |P x| ≤ α}) :=
        hK₀_comp.isClosed.measurableSet.inter
          (isClosed_le hP_cont.abs continuous_const).measurableSet
      have h1 : γ.real (K₀ ∩ {x | |P x| ≤ α}) =
          ∫ x in K₀, (if |P x| ≤ α then (1 : ℝ) else 0) ∂γ := by
        calc γ.real (K₀ ∩ {x | |P x| ≤ α})
            = ∫ _ in K₀ ∩ {x | |P x| ≤ α}, (1 : ℝ) ∂γ := by
              rw [setIntegral_const, smul_eq_mul, mul_one]
          _ = ∫ x, (K₀ ∩ {x | |P x| ≤ α}).indicator (fun _ ↦ (1 : ℝ)) x ∂γ :=
              (integral_indicator hmeas_E).symm
          _ = ∫ x, K₀.indicator (fun x ↦ if |P x| ≤ α then (1 : ℝ) else 0) x ∂γ := by
              refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
              by_cases hxK : x ∈ K₀
              · by_cases hxE : |P x| ≤ α <;> simp [Set.indicator, hxK, hxE]
              · simp [Set.indicator, hxK]
          _ = ∫ x in K₀, (if |P x| ≤ α then (1 : ℝ) else 0) ∂γ :=
              integral_indicator hK₀_comp.isClosed.measurableSet
      rw [h1]
      refine setIntegral_mono_on ?_ hint_K0_φ hK₀_comp.isClosed.measurableSet fun x _ ↦ hφ_ge x
      refine IntegrableOn.of_bound (measure_lt_top γ K₀)
        ((measurable_const.ite (isClosed_le hP_cont.abs continuous_const).measurableSet
          measurable_const).aestronglyMeasurable) 1 (ae_of_all _ fun x ↦ ?_)
      split_ifs <;> norm_num
    have hZ_rpow : Z₀ * lam < γ.real (K₀ ∩ {x | |P x| ≤ α}) := by
      have hA_eq : (∫ x in K₀, |P x| ∂γ) ^ (1 / (d : ℝ)) =
        A ^ (1 / (d : ℝ)) * Z₀ ^ (1 / (d : ℝ)) := by
        rw [← Real.mul_rpow hA_val_pos.le hZ_pos.le]
        dsimp [A]; rw [div_mul_cancel₀ _ hZ_pos.ne']
      have hZ_pow_le : Z₀ ≤ Z₀ ^ (1 / (d : ℝ)) := by
        have h1d : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.2 hd) (by positivity)
        calc Z₀ = Z₀ ^ (1 : ℝ) := (Real.rpow_one Z₀).symm
          _ ≤ Z₀ ^ (1 / (d : ℝ)) := Real.rpow_le_rpow_of_exponent_ge hZ_pos hZ_le1 h1d
      have hprod : 3000000 * (d : ℝ) * α ^ (1 / (d : ℝ)) <
          γ.real (K₀ ∩ {x | |P x| ≤ α}) * (A ^ (1 / (d : ℝ)) * Z₀ ^ (1 / (d : ℝ))) := by
        rwa [← hA_eq]
      have h1 : lam * Z₀ ^ (1 / (d : ℝ)) < γ.real (K₀ ∩ {x | |P x| ≤ α}) * Z₀ ^ (1 / (d : ℝ)) := by
        -- Wait: from `3000000 d α^{1/d} < γ.real(...) * A^{1/d} * Z₀^{1/d}`, dividing by `A^{1/d}`
        -- gives
        -- `lam < γ.real(...) * Z₀^{1/d} ≤ γ.real(...)`! Even stronger: `Z₀ * lam ≤ lam <
        -- γ.real(...)`!
        have hdiv := (div_lt_iff₀ (Real.rpow_pos_of_pos hA_val_pos _)).2 (show
          3000000 * (d : ℝ) * α ^ (1 / (d : ℝ)) <
            (γ.real (K₀ ∩ {x | |P x| ≤ α}) * Z₀ ^ (1 / (d : ℝ))) * A ^ (1 / (d : ℝ)) by linarith)
        have hZ1 : Z₀ ^ (1 / (d : ℝ)) ≤ 1 := Real.rpow_le_one hZ_pos.le hZ_le1 (by positivity)
        have hlam_lt : lam < γ.real (K₀ ∩ {x | |P x| ≤ α}) := by
          dsimp [lam]
          calc 3000000 * (d : ℝ) * α ^ (1 / (d : ℝ)) / A ^ (1 / (d : ℝ))
              < γ.real (K₀ ∩ {x | |P x| ≤ α}) * Z₀ ^ (1 / (d : ℝ)) := hdiv
            _ ≤ γ.real (K₀ ∩ {x | |P x| ≤ α}) * 1 := by gcongr
            _ = γ.real (K₀ ∩ {x | |P x| ≤ α}) := mul_one _
        exact mul_lt_mul_of_pos_right hlam_lt (Real.rpow_pos_of_pos hZ_pos _)
      have hlam_lt : lam < γ.real (K₀ ∩ {x | |P x| ≤ α}) :=
        (mul_lt_mul_iff_left₀ (Real.rpow_pos_of_pos hZ_pos _)).1 h1
      nlinarith
    linarith
  -- Uniform continuity of `P` on `closedBall 0 (R + 1)`.
  let εP : ℝ := min (α / 2) (A / 4)
  have hεP_pos : 0 < εP := by dsimp [εP]; positivity
  have huc := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (R +
    1)).uniformContinuousOn_of_continuous
    hP_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := huc εP hεP_pos
  let η : ℝ := min η₀ 1
  have hη_pos : 0 < η := lt_min hη₀_pos zero_lt_one
  -- Localize onto the `η`-tube around a line `{x₀ + t • u}`.
  obtain ⟨K, x₀, u, hK_sub, hK_comp, hK_conv, hK_g1, hK_g2, hu, hK_tube⟩ :=
    localization_to_line hK₀_comp hK₀_conv hg₁_cont hg₂_cont hg₁_int hg₂_int hη_pos
  -- Extract univariate polynomial `q` for `P` restricted to the line `π_L(x) = w₀ + ⟪u, x⟫ • u`.
  let w₀ : EuclideanSpace ℝ (Fin (m + 1)) := x₀ - ⟪u, x₀⟫ • u
  obtain ⟨q, hq_deg, hq_eval⟩ := exists_line_poly hc w₀ u
  have hK_Zpos : 0 < γ.real K := by
    by_contra hnp
    have h0 : γ.real K = 0 := le_antisymm (not_lt.1 hnp) measureReal_nonneg
    have hγ0 : γ K = 0 := (ENNReal.toReal_eq_zero_iff _).1 h0 |>.resolve_right (measure_ne_top γ K)
    rw [Measure.restrict_eq_zero.2 hγ0, integral_zero_measure] at hK_g2
    exact lt_irrefl 0 hK_g2
  -- Pointwise perturbation `|P x - q.eval ⟪u, x⟫| < εP` on `K`.
  have hpert : ∀ x ∈ K, |P x - q.eval ⟪u, x⟫| < εP := by
    intro x hx
    let πx : EuclideanSpace ℝ (Fin (m + 1)) := w₀ + ⟪u, x⟫ • u
    have hq_eq : q.eval ⟪u, x⟫ = P πx := hq_eval ⟪u, x⟫
    rw [hq_eq]
    have hdiff : x - πx = (x - x₀) - ⟪u, x - x₀⟫ • u := by
      dsimp [πx, w₀]; rw [inner_sub_right, sub_smul]; abel
    have hdist_lt : dist x πx < η := by
      rw [dist_eq_norm, hdiff]; exact hK_tube x hx
    have hx_ball : x ∈ Metric.closedBall 0 (R + 1) := by
      have h1 := hK_sub hx
      rw [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
      linarith
    have hπx_ball : πx ∈ Metric.closedBall 0 (R + 1) := by
      have h1 := hK_sub hx
      rw [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
      calc ‖πx‖ = ‖x - (x - πx)‖ := by abel_nf
        _ ≤ ‖x‖ + ‖x - πx‖ := norm_sub_le x (x - πx)
        _ ≤ R + 1 := by
            have : ‖x - πx‖ < 1 := lt_of_lt_of_le (by rwa [← dist_eq_norm]) (min_le_right _ _)
            linarith
    have hclose := hη₀ x hx_ball πx hπx_ball (lt_of_lt_of_le hdist_lt (min_le_left _ _))
    rwa [Real.dist_eq] at hclose
  -- Deduce lower bounds on both `(γ.real (K ∩ {|q ⟪u, ·⟫| ≤ 3 α})) / γ.real K` and `∫_K |q ⟪u, ·⟫|
  -- / γ.real K`.
  have hK_meas_lb : lam < γ.real (K ∩ {x | |q.eval ⟪u, x⟫| ≤ 3 * α}) / γ.real K := by
    rw [lt_div_iff₀ hK_Zpos]
    have hsub_E : K ∩ {x | |P x| ≤ 2 * α} ⊆ K ∩ {x | |q.eval ⟪u, x⟫| ≤ 3 * α} := by
      intro x ⟨hxK, hxP⟩
      refine ⟨hxK, ?_⟩
      change |P x| ≤ 2 * α at hxP
      change |q.eval ⟪u, x⟫| ≤ 3 * α
      have hp := hpert x hxK
      have hε1 : εP ≤ α / 2 := min_le_left _ _
      have h1 := abs_sub_abs_le_abs_sub (q.eval ⟪u, x⟫) (P x)
      rw [abs_sub_comm] at h1
      linarith [le_abs_self (|q.eval ⟪u, x⟫| - |P x|)]
    have hφ_int_le : ∫ x in K, φ x ∂γ ≤ γ.real (K ∩ {x | |P x| ≤ 2 * α}) := by
      have hmeas_E2 : MeasurableSet (K ∩ {x | |P x| ≤ 2 * α}) :=
        hK_comp.isClosed.measurableSet.inter
          (isClosed_le hP_cont.abs continuous_const).measurableSet
      have h1 : γ.real (K ∩ {x | |P x| ≤ 2 * α}) =
          ∫ x in K, (if |P x| ≤ 2 * α then (1 : ℝ) else 0) ∂γ := by
        calc γ.real (K ∩ {x | |P x| ≤ 2 * α})
            = ∫ _ in K ∩ {x | |P x| ≤ 2 * α}, (1 : ℝ) ∂γ := by
              rw [setIntegral_const, smul_eq_mul, mul_one]
          _ = ∫ x, (K ∩ {x | |P x| ≤ 2 * α}).indicator (fun _ ↦ (1 : ℝ)) x ∂γ :=
              (integral_indicator hmeas_E2).symm
          _ = ∫ x, K.indicator (fun x ↦ if |P x| ≤ 2 * α then (1 : ℝ) else 0) x ∂γ := by
              refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
              by_cases hxK : x ∈ K
              · by_cases hxE : |P x| ≤ 2 * α <;> simp [Set.indicator, hxK, hxE]
              · simp [Set.indicator, hxK]
          _ = ∫ x in K, (if |P x| ≤ 2 * α then (1 : ℝ) else 0) ∂γ :=
              integral_indicator hK_comp.isClosed.measurableSet
      rw [h1]
      refine setIntegral_mono_on (hint_K0_φ.mono_set hK_sub) ?_ hK_comp.isClosed.measurableSet
        fun x _ ↦ hφ_le x
      refine IntegrableOn.of_bound (measure_lt_top γ K)
        ((measurable_const.ite (isClosed_le hP_cont.abs continuous_const).measurableSet
          measurable_const).aestronglyMeasurable) 1 (ae_of_all _ fun x ↦ ?_)
      split_ifs <;> norm_num
    have hlam_lt : lam * γ.real K < ∫ x in K, φ x ∂γ := by
      dsimp [g₂] at hK_g2
      rw [integral_sub (hint_K0_φ.mono_set hK_sub) (integrableOn_const (measure_ne_top γ K)),
        setIntegral_const, smul_eq_mul] at hK_g2
      linarith
    calc lam * γ.real K < ∫ x in K, φ x ∂γ := hlam_lt
      _ ≤ γ.real (K ∩ {x | |P x| ≤ 2 * α}) := hφ_int_le
      _ ≤ γ.real (K ∩ {x | |q.eval ⟪u, x⟫| ≤ 3 * α}) := measureReal_mono hsub_E
  have hK_mom_lb : (3 / 4 : ℝ) * A ≤ (∫ x in K, |q.eval ⟪u, x⟫| ∂γ) / γ.real K := by
    rw [le_div_iff₀ hK_Zpos]
    have hP_int : ∫ x in K, |P x| ∂γ = A * γ.real K := by
      dsimp [g₁] at hK_g1
      rw [integral_sub (hint_K0_abs.mono_set hK_sub) (integrableOn_const (measure_ne_top γ K)),
        setIntegral_const, smul_eq_mul] at hK_g1
      linarith
    have hint_q : IntegrableOn (fun x ↦ |q.eval ⟪u, x⟫|) K γ := by
      have hcont_q : Continuous fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ |q.eval ⟪u, x⟫| :=
        q.continuous.abs.comp (continuous_const.inner continuous_id)
      obtain ⟨Mq, hMq⟩ := hK_comp.exists_bound_of_continuousOn hcont_q.continuousOn
      refine IntegrableOn.of_bound (measure_lt_top γ K) hcont_q.aestronglyMeasurable (max Mq 0) ?_
      filter_upwards [ae_restrict_mem hK_comp.isClosed.measurableSet] with x hx
      exact (hMq x hx).trans (le_max_left _ _)
    have hpt : ∀ x ∈ K, |P x| - A / 4 ≤ |q.eval ⟪u, x⟫| := by
      intro x hx
      have hp := hpert x hx
      have hε2 : εP ≤ A / 4 := min_le_right _ _
      have h1 := abs_sub_abs_le_abs_sub (P x) (q.eval ⟪u, x⟫)
      linarith [le_abs_self (|P x| - |q.eval ⟪u, x⟫|)]
    have hmono := setIntegral_mono_on ((hint_K0_abs.mono_set hK_sub).sub
      (integrableOn_const (measure_ne_top γ K))) hint_q hK_comp.isClosed.measurableSet hpt
    dsimp only [Pi.sub_apply] at hmono
    rw [integral_sub (hint_K0_abs.mono_set hK_sub) (integrableOn_const (measure_ne_top γ K)),
      setIntegral_const, smul_eq_mul, hP_int] at hmono
    linarith
  -- Apply 1D Carbery–Wright along `u` to `K`, `q`, `3 * α` and derive contradiction!
  have hcw := carberyWright_along_dir hd hK_comp.isClosed hK_conv hK_sub hK_Zpos hu hq_deg
    (by positivity : 0 < 3 * α)
  have h34_rpow : (3 / 4 : ℝ) * A ^ (1 / (d : ℝ)) ≤ ((3 / 4 : ℝ) * A) ^ (1 / (d : ℝ)) := by
    rw [Real.mul_rpow (by norm_num) hA_val_pos.le]
    have h1d : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.2 hd) (by positivity)
    have h1 : (3 / 4 : ℝ) ≤ (3 / 4 : ℝ) ^ (1 / (d : ℝ)) := by
      calc (3 / 4 : ℝ) = (3 / 4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (3 / 4 : ℝ) ^ (1 / (d : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h1d
    gcongr
  have h3_rpow : (3 * α) ^ (1 / (d : ℝ)) ≤ 3 * α ^ (1 / (d : ℝ)) := by
    rw [Real.mul_rpow (by norm_num) hα.le]
    have h1d : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.2 hd) (by positivity)
    have h1 : (3 : ℝ) ^ (1 / (d : ℝ)) ≤ 3 := by
      calc (3 : ℝ) ^ (1 / (d : ℝ)) ≤ (3 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h1d
        _ = 3 := Real.rpow_one _
    gcongr
  have hcomb : lam * ((3 / 4 : ℝ) * A ^ (1 / (d : ℝ))) ≤
      500000 * (d : ℝ) * (3 * α ^ (1 / (d : ℝ))) := by
    calc lam * ((3 / 4 : ℝ) * A ^ (1 / (d : ℝ)))
        ≤ lam * ((3 / 4 : ℝ) * A) ^ (1 / (d : ℝ)) := by gcongr
      _ ≤ (γ.real (K ∩ {x | |q.eval ⟪u, x⟫| ≤ 3 * α}) / γ.real K) *
            ((∫ x in K, |q.eval ⟪u, x⟫| ∂γ) / γ.real K) ^ (1 / (d : ℝ)) := by
          refine mul_le_mul hK_meas_lb.le ?_ (by positivity) (by positivity)
          exact Real.rpow_le_rpow (by positivity) hK_mom_lb (by positivity)
      _ ≤ 500000 * (d : ℝ) * (3 * α) ^ (1 / (d : ℝ)) := hcw
      _ ≤ 500000 * (d : ℝ) * (3 * α ^ (1 / (d : ℝ))) := by gcongr
  have hlamA : lam * A ^ (1 / (d : ℝ)) = 3000000 * (d : ℝ) * α ^ (1 / (d : ℝ)) := by
    dsimp [lam]; exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hA_val_pos _).ne'
  have hpos_rhs : 0 < (d : ℝ) * α ^ (1 / (d : ℝ)) := by positivity
  nlinarith

/-- Full-space `L¹`-normalized Gaussian Carbery–Wright inequality obtained by taking `R → ∞`. -/
private theorem carberyWright_L1 {m d : ℕ} (hd : 1 ≤ d) {c : Finset (Fin (m + 1)) → ℝ}
    (hc : ∀ S, d < #S → c S = 0) {α : ℝ} (hα : 0 < α) :
    let γ := stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))
    let P : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ multilinearEval c (WithLp.ofLp x)
    γ.real {x | |P x| ≤ α} * (∫ x, |P x| ∂γ) ^ (1 / (d : ℝ)) ≤
      3000000 * (d : ℝ) * α ^ (1 / (d : ℝ)) := by
  intro γ P
  let μ : Measure (Fin (m + 1) → ℝ) := Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1
  have hP_cont : Continuous P := (continuous_multilinearEval c).comp (PiLp.continuous_ofLp 2 _)
  have hint_P : Integrable (fun x ↦ |P x|) γ := by
    have h4 : Integrable (fun ω ↦ multilinearEval c ω ^ 2) μ :=
      integrable_multilinearEval_pow (fun _ ↦ gaussianReal 0 1)
        (fun _ ↦ by exact_mod_cast (hasInvarianceMoments_gaussianReal).memLp_four) c (j :=
          2) (by norm_num)
    have h1 : Integrable (fun ω ↦ |multilinearEval c ω|) μ := by
      refine ((h4.add (integrable_const (1 : ℝ))).mono'
        (continuous_multilinearEval c).abs.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_))
      rw [Real.norm_of_nonneg (abs_nonneg _), Pi.add_apply]
      nlinarith [sq_nonneg (|multilinearEval c ω| - 1), sq_abs (multilinearEval c ω)]
    have hmp := measurePreserving_toLp_pi_gaussianReal (Fin (m + 1))
    dsimp [γ]
    rw [← hmp.map_eq]
    exact (integrable_map_measure hP_cont.abs.aestronglyMeasurable hmp.measurable.aemeasurable).2 h1
  -- Convergence of measure and integral along `K_k := closedBall 0 (k + 1)`.
  let K : ℕ → Set (EuclideanSpace ℝ (Fin (m + 1))) := fun k ↦ Metric.closedBall 0 ((k : ℝ) + 1)
  have hK_mono : Monotone K := fun i j hij ↦
    Metric.closedBall_subset_closedBall (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hK_union : (⋃ k : ℕ, K k) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, K, Metric.mem_closedBall, dist_zero_right]
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
    exact ⟨k, by linarith⟩
  have htend_meas : Filter.Tendsto (fun k : ℕ ↦ γ.real (K k ∩ {x | |P x| ≤ α})) Filter.atTop
      (nhds (γ.real {x | |P x| ≤ α})) := by
    have hsub_union : (⋃ k : ℕ, (K k ∩ {x | |P x| ≤ α})) = {x | |P x| ≤ α} := by
      rw [← Set.iUnion_inter, hK_union, Set.univ_inter]
    have h1 := tendsto_measure_iUnion_atTop (μ := γ) (s := fun k ↦ K k ∩ {x | |P x| ≤ α})
      (fun i j hij ↦ Set.inter_subset_inter_left _ (hK_mono hij))
    rw [hsub_union] at h1
    exact (ENNReal.tendsto_toReal (measure_ne_top γ _)).comp h1
  have htend_int : Filter.Tendsto (fun k : ℕ ↦ ∫ x in K k, |P x| ∂γ) Filter.atTop
      (nhds (∫ x, |P x| ∂γ)) := by
    have hind : ∀ k : ℕ, ∫ x in K k, |P x| ∂γ = ∫ x, (K k).indicator (fun y ↦ |P y|) x ∂γ :=
      fun k ↦ (integral_indicator (Metric.isClosed_closedBall.measurableSet)).symm
    simp_rw [hind]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ |P x|)
      (fun k ↦ (hP_cont.abs.measurable.indicator
        Metric.isClosed_closedBall.measurableSet).aestronglyMeasurable)
      hint_P (fun k ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · by_cases hx : x ∈ K k
      · simp [Set.indicator_of_mem hx, Real.norm_of_nonneg (abs_nonneg _)]
      · simp [Set.indicator_of_notMem hx]
    · obtain ⟨k₀, hk₀⟩ := exists_nat_gt ‖x‖
      have hev : ∀ᶠ k in Filter.atTop, (K k).indicator (fun y ↦ |P y|) x = |P x| := by
        filter_upwards [Filter.eventually_ge_atTop k₀] with k hk
        have hmem : x ∈ K k := by
          simp only [K, Metric.mem_closedBall, dist_zero_right]
          have : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        exact Set.indicator_of_mem hmem _
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have htend_prod : Filter.Tendsto
      (fun k : ℕ ↦ γ.real (K k ∩ {x | |P x| ≤ α}) * (∫ x in K k, |P x| ∂γ) ^ (1 / (d : ℝ)))
      Filter.atTop (nhds (γ.real {x | |P x| ≤ α} * (∫ x, |P x| ∂γ) ^ (1 / (d : ℝ)))) :=
    htend_meas.mul ((Real.continuous_rpow_const (by positivity)).tendsto _ |>.comp htend_int)
  exact le_of_tendsto htend_prod (Filter.Eventually.of_forall fun k ↦
    carberyWright_L1_ball (R := (k : ℝ) + 1) hd hc hα)

end Localization

section MultilinearMomentAndMainTheorems

/-! ### Part 3: Multilinear `L²`–`L¹` comparison and Theorem 2.4 (Carbery–Wright) -/

/-- Multilinear `L²`–`L¹` moment comparison under standard Gaussians:
`√(∑_S c S ^ 2) ≤ 3^d * 𝔼_G[|multilinearEval c G|]` for degree-`d` `c`. -/
private theorem sqrt_sum_sq_le_three_pow_mul_expect_abs {n d : ℕ} {c : Finset (Fin n) → ℝ}
    (hc : ∀ S, d < #S → c S = 0) :
    let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
    √(∑ S, c S ^ 2) ≤ 3 ^ d * ∫ G, |multilinearEval c G| ∂μ := by
  intro μ
  let F : (Fin n → ℝ) → ℝ := multilinearEval c
  have hF_cont : Continuous F := continuous_multilinearEval c
  have h4_mem : ∀ i : Fin n, MemLp id 4 (gaussianReal 0 1) :=
    fun _ ↦ hasInvarianceMoments_gaussianReal.memLp_four
  have hint_pow : ∀ j ≤ 4, Integrable (fun G ↦ F G ^ j) μ :=
    fun j hj ↦ integrable_multilinearEval_pow (fun _ ↦ gaussianReal 0 1) h4_mem c hj
  have hint_abs : Integrable (fun G ↦ |F G|) μ := by
    refine ((hint_pow 2 (by norm_num)).add (integrable_const (1 : ℝ))).mono'
      hF_cont.abs.aestronglyMeasurable (ae_of_all _ fun G ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _), Pi.add_apply]
    nlinarith [sq_nonneg (|F G| - 1), sq_abs (F G)]
  have hint_abs3 : Integrable (fun G ↦ |F G| ^ 3) μ := by
    refine ((hint_pow 4 le_rfl).add (integrable_const (1 : ℝ))).mono'
      (hF_cont.abs.pow 3).aestronglyMeasurable (ae_of_all _ fun G ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3), Pi.add_apply]
    have h4eq : F G ^ 4 = |F G| ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    rw [h4eq]
    have hnn : 0 ≤ |F G| := abs_nonneg _
    nlinarith [sq_nonneg (|F G| ^ 2 - 1), sq_nonneg (|F G| - 1), pow_nonneg hnn 3]
  let a : ℝ := ∫ G, |F G| ∂μ
  let b : ℝ := ∫ G, F G ^ 2 ∂μ
  let m3 : ℝ := ∫ G, |F G| ^ 3 ∂μ
  let m4 : ℝ := ∫ G, F G ^ 4 ∂μ
  have hb_eq : b = ∑ S, c S ^ 2 :=
    integral_multilinearEval_sq_of_hasInvarianceMoments
      (fun _ ↦ gaussianReal 0 1) (fun _ ↦ hasInvarianceMoments_gaussianReal) c
  have hm4_le : m4 ≤ 9 ^ d * b ^ 2 := by
    rw [hb_eq]
    exact integral_multilinearEval_pow_four_le
      (fun _ ↦ gaussianReal 0 1) (fun _ ↦ hasInvarianceMoments_gaussianReal) hc
  -- First Cauchy–Schwarz: `b^2 ≤ a * m3` via `f = √|F|`, `g = |F| * √|F|`.
  have hcs1 : b ^ 2 ≤ a * m3 := by
    have hprod : (fun G ↦ √(|F G|) * (|F G| * √(|F G|))) = fun G ↦ F G ^ 2 := by
      funext G
      calc √(|F G|) * (|F G| * √(|F G|)) = |F G| * (√(|F G|) * √(|F G|)) := by ring
        _ = |F G| * |F G| := by rw [Real.mul_self_sqrt (abs_nonneg _)]
        _ = F G ^ 2 := by rw [← sq, sq_abs]
    have hfsq : (fun G ↦ √(|F G|) ^ 2) = fun G ↦ |F G| := by
      funext G; exact Real.sq_sqrt (abs_nonneg _)
    have hgsq : (fun G ↦ (|F G| * √(|F G|)) ^ 2) = fun G ↦ |F G| ^ 3 := by
      funext G; rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]; ring
    have h := sq_integral_mul_le (P := μ) (f := fun G ↦ √(|F G|)) (g := fun G ↦ |F G| * √(|F G|))
      (by rw [hfsq]; exact hint_abs) (by rw [hgsq]; exact hint_abs3)
        (by rw [hprod]; exact hint_pow 2 (by norm_num))
    rwa [hprod, hfsq, hgsq] at h
  -- Second Cauchy–Schwarz: `m3^2 ≤ b * m4` via `f = |F|`, `g = F^2`.
  have hcs2 : m3 ^ 2 ≤ b * m4 := by
    have hprod : (fun G ↦ |F G| * F G ^ 2) = fun G ↦ |F G| ^ 3 := by
      funext G; rw [← sq_abs (F G)]; ring
    have hfsq : (fun G ↦ |F G| ^ 2) = fun G ↦ F G ^ 2 := by funext G; exact sq_abs _
    have hgsq : (fun G ↦ (F G ^ 2) ^ 2) = fun G ↦ F G ^ 4 := by funext G; ring
    have h := sq_integral_mul_le (P := μ) (f := fun G ↦ |F G|) (g := fun G ↦ F G ^ 2)
      (by rw [hfsq]; exact hint_pow 2 (by norm_num)) (by rw [hgsq]; exact hint_pow 4 le_rfl)
      (by rw [hprod]; exact hint_abs3)
    rwa [hprod, hfsq, hgsq] at h
  have ha_nn : 0 ≤ a := integral_nonneg fun _ ↦ abs_nonneg _
  have hb_nn : 0 ≤ b := integral_nonneg fun _ ↦ sq_nonneg _
  have hm3_nn : 0 ≤ m3 := integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3
  rw [← hb_eq]
  rcases hb_nn.eq_or_lt with hb0 | hb_pos
  · rw [← hb0, Real.sqrt_zero]; positivity
  · have hb4 : b ^ 4 ≤ 9 ^ d * a ^ 2 * b ^ 3 := by
      calc b ^ 4 = (b ^ 2) ^ 2 := by ring
        _ ≤ (a * m3) ^ 2 := pow_le_pow_left₀ (sq_nonneg b) hcs1 2
        _ = a ^ 2 * m3 ^ 2 := by ring
        _ ≤ a ^ 2 * (b * m4) := by gcongr
        _ ≤ a ^ 2 * (b * (9 ^ d * b ^ 2)) := by gcongr
        _ = 9 ^ d * a ^ 2 * b ^ 3 := by ring
    have hb_le : b ≤ (3 ^ d * a) ^ 2 := by
      have h9 : (9 : ℝ) ^ d * a ^ 2 = (3 ^ d * a) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm d 2, pow_mul]; norm_num
      rw [← h9]
      have hpos3 : 0 < b ^ 3 := pow_pos hb_pos 3
      have h1 : b * b ^ 3 ≤ (9 ^ d * a ^ 2) * b ^ 3 := by linarith
      exact le_of_mul_le_mul_right h1 hpos3
    calc √b ≤ √((3 ^ d * a) ^ 2) := Real.sqrt_le_sqrt hb_le
      _ = 3 ^ d * a := Real.sqrt_sq (by positivity)

/-- Mean of a multilinear polynomial under standard Gaussians: `𝔼_G[multilinearEval c G] = c ∅`. -/
theorem integral_multilinearEval_gaussian {n : ℕ} (c : Finset (Fin n) → ℝ) :
    let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
    ∫ G, multilinearEval c G ∂μ = c ∅ := by
  intro μ
  let c1 : Finset (Fin n) → ℝ := fun S ↦ if S = ∅ then c ∅ + 1 else c S
  let c2 : Finset (Fin n) → ℝ := fun S ↦ if S = ∅ then c ∅ - 1 else c S
  have hc1 : ∀ G : Fin n → ℝ, multilinearEval c1 G = multilinearEval c G + 1 := by
    intro G
    rw [multilinearEval_def, multilinearEval_def]
    have hsplit1 := Finset.add_sum_erase (Finset.univ : Finset (Finset (Fin n)))
      (fun S ↦ c1 S * ∏ i ∈ S, G i) (Finset.mem_univ ∅)
    have hsplit2 := Finset.add_sum_erase (Finset.univ : Finset (Finset (Fin n)))
      (fun S ↦ c S * ∏ i ∈ S, G i) (Finset.mem_univ ∅)
    have hrest : ∑ S ∈ Finset.univ.erase ∅, c1 S * ∏ i ∈ S, G i =
        ∑ S ∈ Finset.univ.erase ∅, c S * ∏ i ∈ S, G i :=
      Finset.sum_congr rfl fun S hS ↦ by simp [c1, (Finset.mem_erase.1 hS).1]
    simp only [c1, ↓reduceIte, Finset.prod_empty, mul_one] at hsplit1
    simp only [Finset.prod_empty, mul_one] at hsplit2
    linarith
  have hc2 : ∀ G : Fin n → ℝ, multilinearEval c2 G = multilinearEval c G - 1 := by
    intro G
    rw [multilinearEval_def, multilinearEval_def]
    have hsplit1 := Finset.add_sum_erase (Finset.univ : Finset (Finset (Fin n)))
      (fun S ↦ c2 S * ∏ i ∈ S, G i) (Finset.mem_univ ∅)
    have hsplit2 := Finset.add_sum_erase (Finset.univ : Finset (Finset (Fin n)))
      (fun S ↦ c S * ∏ i ∈ S, G i) (Finset.mem_univ ∅)
    have hrest : ∑ S ∈ Finset.univ.erase ∅, c2 S * ∏ i ∈ S, G i =
        ∑ S ∈ Finset.univ.erase ∅, c S * ∏ i ∈ S, G i :=
      Finset.sum_congr rfl fun S hS ↦ by simp [c2, (Finset.mem_erase.1 hS).1]
    simp only [c2, ↓reduceIte, Finset.prod_empty, mul_one] at hsplit1
    simp only [Finset.prod_empty, mul_one] at hsplit2
    linarith
  have h4_mem : ∀ i : Fin n, MemLp id 4 (gaussianReal 0 1) :=
    fun _ ↦ hasInvarianceMoments_gaussianReal.memLp_four
  have hi1 : Integrable (fun G ↦ multilinearEval c1 G ^ 2) μ :=
    integrable_multilinearEval_pow (fun _ ↦ gaussianReal 0 1) h4_mem c1 (by norm_num)
  have hi2 : Integrable (fun G ↦ multilinearEval c2 G ^ 2) μ :=
    integrable_multilinearEval_pow (fun _ ↦ gaussianReal 0 1) h4_mem c2 (by norm_num)
  have hsq1 : ∫ G, multilinearEval c1 G ^ 2 ∂μ = ∑ S, c1 S ^ 2 :=
    integral_multilinearEval_sq_of_hasInvarianceMoments
      (fun _ ↦ gaussianReal 0 1) (fun _ ↦ hasInvarianceMoments_gaussianReal) c1
  have hsq2 : ∫ G, multilinearEval c2 G ^ 2 ∂μ = ∑ S, c2 S ^ 2 :=
    integral_multilinearEval_sq_of_hasInvarianceMoments
      (fun _ ↦ gaussianReal 0 1) (fun _ ↦ hasInvarianceMoments_gaussianReal) c2
  have hdiff_fn : (fun G ↦ 4 * multilinearEval c G) =
      fun G ↦ multilinearEval c1 G ^ 2 - multilinearEval c2 G ^ 2 := by
    funext G; rw [hc1 G, hc2 G]; ring
  have hint_eq : ∫ G, 4 * multilinearEval c G ∂μ = ∑ S, c1 S ^ 2 - ∑ S, c2 S ^ 2 := by
    rw [hdiff_fn, integral_sub hi1 hi2, hsq1, hsq2]
  have hsum_diff : ∑ S, c1 S ^ 2 - ∑ S, c2 S ^ 2 = 4 * c ∅ := by
    have hs1 := Finset.add_sum_erase (Finset.univ : Finset (Finset (Fin n)))
      (fun S ↦ c1 S ^ 2) (Finset.mem_univ ∅)
    have hs2 := Finset.add_sum_erase (Finset.univ : Finset (Finset (Fin n)))
      (fun S ↦ c2 S ^ 2) (Finset.mem_univ ∅)
    have hrest : ∑ S ∈ Finset.univ.erase ∅, c1 S ^ 2 =
        ∑ S ∈ Finset.univ.erase ∅, c2 S ^ 2 :=
      Finset.sum_congr rfl fun S hS ↦ by simp [c1, c2, (Finset.mem_erase.1 hS).1]
    simp only [c1, c2, ↓reduceIte] at hs1 hs2
    linarith
  rw [integral_const_mul] at hint_eq
  linarith

/-- Variance of a multilinear polynomial under standard Gaussians:
`Var_{G ~ N(0, I_n)}[multilinearEval c G] = ∑_{S ≠ ∅} (c S)^2`. -/
theorem variance_multilinearEval_gaussian {n : ℕ} (c : Finset (Fin n) → ℝ) :
    let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
    ∫ G, (multilinearEval c G - ∫ H, multilinearEval c H ∂μ) ^ 2 ∂μ =
      ∑ S with S ≠ ∅, c S ^ 2 := by
  intro μ
  rw [integral_multilinearEval_gaussian c]
  let c0 : Finset (Fin n) → ℝ := fun S ↦ if S = ∅ then 0 else c S
  have hc0 : ∀ G : Fin n → ℝ, multilinearEval c G - c ∅ = multilinearEval c0 G := by
    intro G
    rw [multilinearEval_def, multilinearEval_def]
    have hsplit1 := Finset.add_sum_erase (Finset.univ : Finset (Finset (Fin n)))
      (fun S ↦ c S * ∏ i ∈ S, G i) (Finset.mem_univ ∅)
    have hsplit2 := Finset.add_sum_erase (Finset.univ : Finset (Finset (Fin n)))
      (fun S ↦ c0 S * ∏ i ∈ S, G i) (Finset.mem_univ ∅)
    have hrest : ∑ S ∈ Finset.univ.erase ∅, c S * ∏ i ∈ S, G i =
        ∑ S ∈ Finset.univ.erase ∅, c0 S * ∏ i ∈ S, G i :=
      Finset.sum_congr rfl fun S hS ↦ by simp [c0, (Finset.mem_erase.1 hS).1]
    simp only [c0, ↓reduceIte, zero_add, Finset.prod_empty, mul_one] at hsplit1 hsplit2
    linarith
  simp_rw [hc0]
  rw [integral_multilinearEval_sq_of_hasInvarianceMoments
    (fun _ ↦ gaussianReal 0 1) (fun _ ↦ hasInvarianceMoments_gaussianReal) c0]
  have hfilt : (Finset.univ.filter fun S : Finset (Fin n) ↦ S ≠ ∅) = Finset.univ.erase ∅ := by
    ext S; simp
  rw [hfilt]
  have hs := Finset.add_sum_erase (Finset.univ : Finset (Finset (Fin n)))
    (fun S ↦ c0 S ^ 2) (Finset.mem_univ ∅)
  simp only [c0, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add] at hs
  rw [← hs]
  refine Finset.sum_congr rfl fun S hS ↦ by simp [(Finset.mem_erase.1 hS).1]

/-- **Theorem 2.4** (`paper.md:164`, Carbery–Wright Gaussian anti-concentration for general
multilinear polynomials): for any degree-`d` multilinear polynomial `multilinearEval c` with
nonzero Gaussian variance `0 < ∑_{S ≠ ∅} (c S)^2`, any `t : ℝ`, and any `ε > 0`,
`Pr_{G ~ N(0, I_n)}[|multilinearEval c G - t| ≤ ε * √Var[multilinearEval c G]] ≤
  constCW * d * ε ^ (1 / d)`. -/
theorem carberyWright_multilinear {n d : ℕ} {c : Finset (Fin n) → ℝ}
    (hc : ∀ S, d < #S → c S = 0) (hvar : 0 < ∑ S with S ≠ ∅, c S ^ 2)
    (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
    let v : ℝ := ∑ S with S ≠ ∅, c S ^ 2
    μ.real {G | |multilinearEval c G - t| ≤ ε * √v} ≤
      constCW * (d : ℝ) * ε ^ (1 / (d : ℝ)) := by
  intro μ v
  -- Nonzero non-constant variance implies `1 ≤ d` and `1 ≤ n`.
  have hd : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    subst hd0
    have hv0 : v = 0 := by
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      have hne : S ≠ ∅ := (Finset.mem_filter.1 hS).2
      have hpos : 0 < #S := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hne)
      rw [hc S hpos]; ring
    linarith
  cases n with
  | zero =>
    exfalso
    have hv0 : v = 0 := by
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      exfalso
      have hne : S ≠ ∅ := (Finset.mem_filter.1 hS).2
      obtain ⟨x, _⟩ := Finset.nonempty_iff_ne_empty.2 hne
      exact Fin.elim0 x
    linarith
  | succ m =>
    -- Shift constant coefficient `c' S = c S - (if S = ∅ then t else 0)`.
    let c' : Finset (Fin (m + 1)) → ℝ := fun S ↦ c S - if S = ∅ then t else 0
    have hc'_deg : ∀ S, d < #S → c' S = 0 := fun S hS ↦ by
      have hne : S ≠ ∅ := by intro h; subst h; simp at hS
      simp [c', hne, hc S hS]
    have hc'_eval : ∀ G : Fin (m + 1) → ℝ,
        multilinearEval c' G = multilinearEval c G - t := by
      intro G
      rw [multilinearEval_def, multilinearEval_def]
      simp_rw [c', sub_mul, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_eq_single ∅]
      · simp
      · intro S _ hS; simp [hS]
      · intro h; exact absurd (Finset.mem_univ ∅) h
    have hv_le : v ≤ ∑ S : Finset (Fin (m + 1)), c' S ^ 2 := by
      have hcoeff_ne : ∀ S : Finset (Fin (m + 1)), S ≠ ∅ → c' S = c S := by
        intro S hS; simp [c', hS]
      calc ∑ S with S ≠ ∅, c S ^ 2
          = ∑ S with S ≠ ∅, c' S ^ 2 :=
            Finset.sum_congr rfl fun S hS ↦ by rw [hcoeff_ne S (Finset.mem_filter.1 hS).2]
        _ ≤ ∑ S : Finset (Fin (m + 1)), c' S ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
    have hL1_lb : 3⁻¹ ^ d * √v ≤ ∫ G, |multilinearEval c' G| ∂μ := by
      have h1 := sqrt_sum_sq_le_three_pow_mul_expect_abs hc'_deg
      have h2 : √v ≤ √(∑ S, c' S ^ 2) := Real.sqrt_le_sqrt hv_le
      have h3 : √v ≤ 3 ^ d * ∫ G, |multilinearEval c' G| ∂μ := h2.trans h1
      rw [inv_pow]
      have hpos : (0 : ℝ) < 3 ^ d := by positivity
      calc (3 ^ d)⁻¹ * √v ≤
        (3 ^ d)⁻¹ * (3 ^ d * ∫ G, |multilinearEval c' G| ∂μ) :=
            mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hpos.le)
        _ = ∫ G, |multilinearEval c' G| ∂μ := by field_simp
    let α : ℝ := ε * √v
    have hα_pos : 0 < α := mul_pos hε (Real.sqrt_pos.2 hvar)
    have hcw1 := carberyWright_L1 hd hc'_deg hα_pos
    have hmp := measurePreserving_toLp_pi_gaussianReal (Fin (m + 1))
    have hmeas_tr : (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).real
        {x | |multilinearEval c' (WithLp.ofLp x)| ≤ α} =
        μ.real {G | |multilinearEval c G - t| ≤ α} := by
      have hms : MeasurableSet {x : EuclideanSpace ℝ (Fin (m + 1)) |
          |multilinearEval c' (WithLp.ofLp x)| ≤ α} :=
        (isClosed_le ((continuous_multilinearEval _).comp (PiLp.continuous_ofLp 2 _)).abs
          continuous_const).measurableSet
      rw [← measureReal_pi_gaussianReal_eq hms]
      congr 1
      ext G
      simp [hc'_eval G]
    have hint_tr : (∫ x, |multilinearEval c' (WithLp.ofLp x)| ∂
          stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))) =
        ∫ G, |multilinearEval c' G| ∂μ := by
      have hf_meas : AEStronglyMeasurable
          (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
            |multilinearEval c' (WithLp.ofLp x)|)
          (Measure.map (WithLp.toLp 2) μ) :=
        ((continuous_multilinearEval _).comp (PiLp.continuous_ofLp 2 _)).abs.aestronglyMeasurable
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hf_meas]
    dsimp only at hcw1
    rw [hmeas_tr, hint_tr] at hcw1
    have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hpow3 : (3⁻¹ ^ d : ℝ) ^ (1 / (d : ℝ)) = 1 / 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_one_div_cancel hdne,
        Real.rpow_one, one_div]
    have hlhs : (1 / 3 : ℝ) * (√v) ^ (1 / (d : ℝ)) ≤
        (∫ G, |multilinearEval c' G| ∂μ) ^ (1 / (d : ℝ)) := by
      calc (1 / 3 : ℝ) * (√v) ^ (1 / (d : ℝ))
          = (3⁻¹ ^ d : ℝ) ^ (1 / (d : ℝ)) * (√v) ^ (1 / (d : ℝ)) := by rw [hpow3]
        _ = (3⁻¹ ^ d * √v) ^ (1 / (d : ℝ)) :=
            (Real.mul_rpow (by positivity) (Real.sqrt_nonneg _)).symm
        _ ≤ (∫ G, |multilinearEval c' G| ∂μ) ^ (1 / (d : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hL1_lb (by positivity)
    have hα_rpow : α ^ (1 / (d : ℝ)) = ε ^ (1 / (d : ℝ)) * (√v) ^ (1 / (d : ℝ)) :=
      Real.mul_rpow hε.le (Real.sqrt_nonneg _)
    have hprod : μ.real {G | |multilinearEval c G - t| ≤ α} *
          ((1 / 3 : ℝ) * (√v) ^ (1 / (d : ℝ))) ≤
        3000000 * (d : ℝ) * (ε ^ (1 / (d : ℝ)) * (√v) ^ (1 / (d : ℝ))) := by
      calc μ.real {G | |multilinearEval c G - t| ≤ α} *
              ((1 / 3 : ℝ) * (√v) ^ (1 / (d : ℝ)))
          ≤ μ.real {G | |multilinearEval c G - t| ≤ α} *
              (∫ G, |multilinearEval c' G| ∂μ) ^ (1 / (d : ℝ)) :=
            mul_le_mul_of_nonneg_left hlhs measureReal_nonneg
        _ ≤ 3000000 * (d : ℝ) * α ^ (1 / (d : ℝ)) := hcw1
        _ = 3000000 * (d : ℝ) * (ε ^ (1 / (d : ℝ)) * (√v) ^ (1 / (d : ℝ))) := by
            rw [hα_rpow]
    have hsv_pos : 0 < (√v) ^ (1 / (d : ℝ)) :=
      Real.rpow_pos_of_pos (Real.sqrt_pos.2 hvar) _
    have hcancel : μ.real {G | |multilinearEval c G - t| ≤ α} * (1 / 3 : ℝ) ≤
        3000000 * (d : ℝ) * ε ^ (1 / (d : ℝ)) := by
      have h1 : (μ.real {G | |multilinearEval c G - t| ≤ α} * (1 / 3 : ℝ)) *
            (√v) ^ (1 / (d : ℝ)) ≤
          (3000000 * (d : ℝ) * ε ^ (1 / (d : ℝ))) * (√v) ^ (1 / (d : ℝ)) := by
        linarith
      exact le_of_mul_le_mul_right h1 hsv_pos
    unfold constCW
    linarith

/-- **Theorem 2.4** (`paper.md:164`, Carbery–Wright Gaussian anti-concentration):
for any degree-`d` multilinear polynomial `p : (Fin n → Bool) → ℝ` with `0 < variance p`,
any `t : ℝ`, and any `ε > 0`,
`Pr_{G ~ N(0, I_n)}[|p(G) - t| ≤ ε * √(Var[p])] ≤ constCW * d * ε ^ (1 / d)`. -/
theorem theorem_2_4 {n d : ℕ} {p : (Fin n → Bool) → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin n) d) (hvar : 0 < variance p) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
    μ.real {G | |multilinearEval (fourierCoeff p) G - t| ≤ ε * √(variance p)} ≤
      constCW * (d : ℝ) * ε ^ (1 / (d : ℝ)) := by
  have hc : ∀ S, d < #S → fourierCoeff p S = 0 :=
    fun S hS ↦ fourierCoeff_eq_zero_of_mem_lowDegree hp hS
  have hvar' : 0 < ∑ S with S ≠ ∅, fourierCoeff p S ^ 2 := by
    rwa [← variance_eq_sum_fourierCoeff_sq]
  simpa only [← variance_eq_sum_fourierCoeff_sq] using
    carberyWright_multilinear hc hvar' t hε

/-- Counterexample showing why Theorem 2.4 (`paper.md:164`) requires non-constant `0 < variance p`
rather than merely `p ≠ 0`: for the nonzero constant polynomial `p ≡ 1`, `Var[p] = 0`, so at
`t = 1` the Gaussian probability is `1` for every `ε > 0`. -/
private theorem theorem_2_4_const_counterexample :
    let p : (Fin 1 → Bool) → ℝ := fun _ ↦ 1
    let μ : Measure (Fin 1 → ℝ) := Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1
    let ε : ℝ := (2 * constCW)⁻¹
    p ∈ lowDegree ℝ (Fin 1) 1 ∧ p ≠ 0 ∧ 0 < ε ∧
      constCW * (1 : ℝ) * ε ^ (1 / (1 : ℝ)) <
        μ.real {G | |multilinearEval (fourierCoeff p) G - 1| ≤ ε * √(variance p)} := by
  intro p μ ε
  refine ⟨const_mem_lowDegree _ _, ?_, ?_, ?_⟩
  · intro h0
    have h1 := congrFun h0 (fun _ ↦ false)
    norm_num [p] at h1
  · dsimp [ε]; unfold constCW; positivity
  · have hv : variance p = 0 := by
      rw [variance_eq_expect_sq_sub]
      simp [p]
    have hval : ∀ G : Fin 1 → ℝ, multilinearEval (fourierCoeff p) G = 1 := by
      intro G
      rw [multilinearEval_def, Finset.sum_eq_single ∅]
      · simp [p]
      · intro S _ hS; simp [p, fourierCoeff_const, hS]
      · intro h; exact absurd (Finset.mem_univ ∅) h
    have hset : {G : Fin 1 → ℝ | |multilinearEval (fourierCoeff p) G - 1| ≤ ε * √(variance p)} =
        Set.univ := by
      ext G; simp [hval G, hv]
    rw [hset]
    have huniv : μ.real Set.univ = 1 := by simp [Measure.real_def, measure_univ]
    rw [huniv]
    have hcw_pos : 0 < constCW := lt_of_lt_of_le zero_lt_one one_le_constCW
    simp only [ε, div_self one_ne_zero, Real.rpow_one, mul_one]
    have hhalf : constCW * (2 * constCW)⁻¹ = (1 / 2 : ℝ) := by field_simp
    rw [hhalf]
    norm_num

/-! ### Part 4: Theorem 2.5 (MOO Invariance Principle in Kolmogorov Distance) -/

/-- **Theorem 2.5** (`paper.md:173`, Mossel–O'Donnell–Oleszkiewicz invariance principle):
if `p : (Fin n → Bool) → ℝ` has degree `≤ d`, `variance p = 1`, and
`∀ i, influence i p ≤ τ`, then for every threshold `t : ℝ`,
`|Pr_x[p(x) ≤ t] - Pr_G[p(G) ≤ t]| ≤ constMOO * d * τ ^ (1 / (8 * d))`. -/
theorem theorem_2_5 {n d : ℕ} {p : (Fin n → Bool) → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin n) d) (hvar : variance p = 1)
    {τ : ℝ} (hinf : ∀ i : Fin n, influence i p ≤ τ) (t : ℝ) :
    let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
    |(dens ({x : Fin n → Bool | p x ≤ t} : Finset (Fin n → Bool)) : ℝ) -
      μ.real {G | multilinearEval (fourierCoeff p) G ≤ t}| ≤
      constMOO * (d : ℝ) * τ ^ (1 / (8 * (d : ℝ))) := by
  classical
  intro μ
  -- `variance p = 1` implies `1 ≤ d` and `0 < τ`.
  have hd : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    subst hd0
    have hv0 : variance p = 0 := by
      rw [variance_eq_sum_fourierCoeff_sq]
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      have hne : S ≠ ∅ := (Finset.mem_filter.1 hS).2
      have hpos : 0 < #S := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hne)
      rw [fourierCoeff_eq_zero_of_mem_lowDegree hp hpos]; ring
    linarith
  have hτ0 : 0 < τ := by
    have htot_ge : 1 ≤ totalInfluence p := by
      linarith [variance_le_totalInfluence p]
    have htot_le : totalInfluence p ≤ (n : ℝ) * τ := by
      unfold totalInfluence
      calc ∑ i : Fin n, influence i p
          ≤ ∑ _i : Fin n, τ := Finset.sum_le_sum fun i _ ↦ hinf i
        _ = (n : ℝ) * τ := by simp
    have hmul : 1 ≤ (n : ℝ) * τ := htot_ge.trans htot_le
    by_contra hle
    push Not at hle
    have : (n : ℝ) * τ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hle
    linarith
  by_cases hτ1 : 1 < τ
  · have hprob1_nn : (0 : ℝ) ≤ (dens ({x : Fin n → Bool | p x ≤ t} : Finset (Fin n →
        Bool)) : ℝ) := NNRat.cast_nonneg _
    have hprob1_le : (dens ({x : Fin n → Bool | p x ≤ t} : Finset (Fin n → Bool)) : ℝ) ≤ 1 := by
      exact_mod_cast dens_le_one
    have hprob2_nn : 0 ≤ μ.real {G | multilinearEval (fourierCoeff p) G ≤ t} := measureReal_nonneg
    have hprob2_le : μ.real {G | multilinearEval (fourierCoeff p) G ≤ t} ≤ 1 := by
      calc μ.real _ ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := by simp [Measure.real_def, measure_univ]
    have habs : |(dens ({x : Fin n → Bool | p x ≤ t} : Finset (Fin n → Bool)) : ℝ) -
        μ.real {G | multilinearEval (fourierCoeff p) G ≤ t}| ≤ 1 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have hrpow : 1 ≤ τ ^ (1 / (8 * (d : ℝ))) := Real.one_le_rpow hτ1.le (by positivity)
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
    have hmoo1 : 1 ≤ constMOO := one_le_constMOO
    have h1 : 1 ≤ constMOO * (d : ℝ) * τ ^ (1 / (8 * (d : ℝ))) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hmoo1 hd1) hrpow
    exact habs.trans h1
  · push Not at hτ1
    let δ : ℝ := 4 * 2 ^ d * τ ^ (1 / 5 : ℝ)
    have hδ_pos : 0 < δ := by positivity
    -- Key bound: `δ ^ (1 / d) ≤ 8 * τ ^ (1 / (8 * d))`.
    have hδ_rpow : δ ^ (1 / (d : ℝ)) ≤ 8 * τ ^ (1 / (8 * (d : ℝ))) := by
      have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have h4 : (4 : ℝ) ^ (1 / (d : ℝ)) ≤ 4 := by
        have h1d : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.2 hd) (by positivity)
        calc (4 : ℝ) ^ (1 / (d : ℝ)) ≤ (4 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) h1d
          _ = 4 := Real.rpow_one _
      have h2 : ((2 : ℝ) ^ d) ^ (1 / (d : ℝ)) = 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_one_div_cancel hdne,
          Real.rpow_one]
      have hτ_exp : (τ ^ (1 / 5 : ℝ)) ^ (1 / (d : ℝ)) ≤ τ ^ (1 / (8 * (d : ℝ))) := by
        rw [← Real.rpow_mul hτ0.le]
        refine Real.rpow_le_rpow_of_exponent_ge hτ0 hτ1 ?_
        have h1 : (1 / 5 : ℝ) * (1 / (d : ℝ)) = 1 / (5 * (d : ℝ)) := by ring
        rw [h1]
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      dsimp [δ]
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by norm_num) (by positivity), h2]
      calc (4 : ℝ) ^ (1 / (d : ℝ)) * 2 * (τ ^ (1 / 5 : ℝ)) ^ (1 / (d : ℝ))
          ≤ 4 * 2 * τ ^ (1 / (8 * (d : ℝ))) := by gcongr
        _ = 8 * τ ^ (1 / (8 * (d : ℝ))) := by ring
    -- Handle `1 < δ` trivially since both probabilities lie in `[0, 1]`.
    by_cases hδ1 : 1 < δ
    · have h1le : 1 ≤ δ ^ (1 / (d : ℝ)) := Real.one_le_rpow hδ1.le (by positivity)
      have hprob1_nn : (0 : ℝ) ≤ (dens ({x : Fin n → Bool | p x ≤ t} : Finset (Fin n →
        Bool)) : ℝ) :=
        NNRat.cast_nonneg _
      have hprob1_le : (dens ({x : Fin n → Bool | p x ≤ t} : Finset (Fin n → Bool)) : ℝ) ≤ 1 := by
        exact_mod_cast dens_le_one
      have hprob2_nn : 0 ≤ μ.real {G | multilinearEval (fourierCoeff p) G ≤ t} := measureReal_nonneg
      have hprob2_le : μ.real {G | multilinearEval (fourierCoeff p) G ≤ t} ≤ 1 := by
        calc μ.real _ ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
          _ = 1 := by simp [Measure.real_def, measure_univ]
      have habs : |(dens ({x : Fin n → Bool | p x ≤ t} : Finset (Fin n → Bool)) : ℝ) -
          μ.real {G | multilinearEval (fourierCoeff p) G ≤ t}| ≤ 1 :=
            abs_le.2 ⟨by linarith, by linarith⟩
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
      have hcw1 : (1 : ℝ) ≤ constCW + 1 := by unfold constCW; norm_num
      calc _ ≤ 1 := habs
        _ ≤ 8 * τ ^ (1 / (8 * (d : ℝ))) := h1le.trans hδ_rpow
        _ ≤ constMOO * (d : ℝ) * τ ^ (1 / (8 * (d : ℝ))) := by
            unfold constMOO
            have hnn : 0 ≤ τ ^ (1 / (8 * (d : ℝ))) := by positivity
            have hmul : (8 : ℝ) ≤ 8 * (constCW + 1) * (d : ℝ) := by nlinarith
            exact mul_le_mul_of_nonneg_right hmul hnn
    · push Not at hδ1
      have hδ_le_rpow : δ ≤ δ ^ (1 / (d : ℝ)) := by
        have h1d : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.2 hd) (by positivity)
        calc δ = δ ^ (1 : ℝ) := (Real.rpow_one δ).symm
          _ ≤ δ ^ (1 / (d : ℝ)) := Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ1 h1d
      have hdeg : totalDegree p ≤ d := totalDegree_le_iff_mem_lowDegree.2 hp
      have hvar_le : 𝔼 x, (p x - 𝔼 y, p y) ^ 2 ≤ 1 := by
        have : variance p = 𝔼 x, (p x - 𝔼 y, p y) ^ 2 := rfl
        linarith
      have hup := dens_le_le_measureReal_multilinearEval_le_add
        (μ := fun _ : Fin n ↦ gaussianReal 0 1)
        (fun _ ↦ hasInvarianceMoments_gaussianReal) hdeg hvar_le hτ0.le hinf t
      have hlo := measureReal_multilinearEval_le_sub_le_dens
        (μ := fun _ : Fin n ↦ gaussianReal 0 1)
        (fun _ ↦ hasInvarianceMoments_gaussianReal) hdeg hvar_le hτ0.le hinf t
      have hcw := theorem_2_4 hp (by linarith) t hδ_pos
      rw [hvar, Real.sqrt_one, mul_one] at hcw
      -- Bound `μ.real {p(G) ≤ t + δ} - μ.real {p(G) ≤ t} ≤ μ.real {|p(G) - t| ≤ δ}`.
      have hdiff_up : μ.real {G | multilinearEval (fourierCoeff p) G ≤ t + δ} ≤
          μ.real {G | multilinearEval (fourierCoeff p) G ≤ t} +
          μ.real {G | |multilinearEval (fourierCoeff p) G - t| ≤ δ} := by
        have hsub : {G : Fin n → ℝ | multilinearEval (fourierCoeff p) G ≤ t + δ} ⊆
            {G | multilinearEval (fourierCoeff p) G ≤ t} ∪
            {G | |multilinearEval (fourierCoeff p) G - t| ≤ δ} := by
          intro G hG
          change multilinearEval (fourierCoeff p) G ≤ t + δ at hG
          rcases le_or_gt (multilinearEval (fourierCoeff p) G) t with hle | hgt
          · exact Or.inl hle
          · exact Or.inr (show |multilinearEval (fourierCoeff p) G - t| ≤ δ from
              abs_le.2 ⟨by linarith, by linarith⟩)
        exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
      have hdiff_lo : μ.real {G | multilinearEval (fourierCoeff p) G ≤ t} ≤
          μ.real {G | multilinearEval (fourierCoeff p) G ≤ t - δ} +
          μ.real {G | |multilinearEval (fourierCoeff p) G - t| ≤ δ} := by
        have hsub : {G : Fin n → ℝ | multilinearEval (fourierCoeff p) G ≤ t} ⊆
            {G | multilinearEval (fourierCoeff p) G ≤ t - δ} ∪
            {G | |multilinearEval (fourierCoeff p) G - t| ≤ δ} := by
          intro G hG
          change multilinearEval (fourierCoeff p) G ≤ t at hG
          rcases le_or_gt (multilinearEval (fourierCoeff p) G) (t - δ) with hle | hgt
          · exact Or.inl hle
          · exact Or.inr (show |multilinearEval (fourierCoeff p) G - t| ≤ δ from
              abs_le.2 ⟨by linarith, by linarith⟩)
        exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
      have hcomb : constCW * (d : ℝ) * δ ^ (1 / (d : ℝ)) + δ ≤
          constMOO * (d : ℝ) * τ ^ (1 / (8 * (d : ℝ))) := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
        have hδd : δ ≤ (d : ℝ) * δ ^ (1 / (d : ℝ)) := by
          nlinarith [hδ_le_rpow, Real.rpow_nonneg hδ_pos.le (1 / (d : ℝ))]
        calc constCW * (d : ℝ) * δ ^ (1 / (d : ℝ)) + δ
            ≤ (constCW + 1) * (d : ℝ) * δ ^ (1 / (d : ℝ)) := by linarith
          _ ≤ (constCW + 1) * (d : ℝ) * (8 * τ ^ (1 / (8 * (d : ℝ)))) := by
              have hcw_nn : 0 ≤ (constCW + 1) * (d : ℝ) := by unfold constCW; positivity
              exact mul_le_mul_of_nonneg_left hδ_rpow hcw_nn
          _ = constMOO * (d : ℝ) * τ ^ (1 / (8 * (d : ℝ))) := by unfold constMOO; ring
      rw [abs_le]
      constructor <;> linarith

end MultilinearMomentAndMainTheorems

end Papers.toc_v010a002
