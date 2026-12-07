module

public import Papers.arxiv_1411_0155.NeighborhoodSensitivity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples to Proposition 5.1 Away from `h = 0`

Formalizes the two counterexamples refuting the literal `h ≠ 0` statements of Proposition
`\ref{5.1}`(b)–(c) (Eqs. `\eqref{sensitivity_1}`–`\eqref{sensitivity_3}`) from R. B. Vinter,
*Multifunctions of Bounded Variation* (`arXiv:1411.0155v3`, `CC0 1.0`):

1. `Papers.«arxiv-1411.0155».counterexample_prop5_1_along_xBar_ne`: on `[0, 1]` with `C^∞` data
   `f(x, u) = ((x 0 + 1) * u) • e₀`, `g(x) = x 0`, `ū(t) = t` (continuous at both `0` and `1`),
   `x₀ = 0`, all hypotheses `(S1)`–`(S3)` and `(BV)` hold, `J(u^h) = exp((1 - h)² / 2) - 1`, yet
   evaluating the partial variation measure `d_t m^h(t, x̄(t))` along the nominal trajectory `x̄`
   makes all three formulas `\eqref{sensitivity_1}`–`\eqref{sensitivity_3}` strictly false for every
   `h ∈ (0, 1)` (and hence in no neighborhood of `0`).
2. `Papers.«arxiv-1411.0155».counterexample_prop5_1_clamping_nondiff`: on `[0, 2]` with state-free
   `C^∞` data `f(x, u) = u • e₀`, `g(x) = x 0`, `x₀ = 0`, and a monotone `[0, 1]`-valued control
   `ū` continuous at `0` and `2` whose jumps accumulate at `2`, all hypotheses `(S1)`–`(S3)`,
   `(BV)`, and endpoint continuity hold, yet in every neighborhood `(-ε, ε)` of `0` there exists
   `h = 1 / m > 0` (`m ≥ 3`) at which `h' ↦ J(u^{h'})` has distinct right and left derivatives
   `-(1 - 1 / m) ≠ -(1 - 1 / (m + 1))` (refuting Proposition `\ref{5.1}`(c)) and Eq.
   `\eqref{sensitivity_2}` fails along both `x̄` and `x^h`.

See `Papers.«arxiv-1411.0155».NeighborhoodSensitivity` for the sharp neighborhood repairs along
`x^h` and under locally constant endpoint controls.

All theorems are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1411.0155».counterexample_prop5_1_along_xBar_ne`
- `Papers.«arxiv-1411.0155».counterexample_prop5_1_clamping_nondiff`

## Source correspondence

- `main.tex` (Section 5, lines 1594–1638, Proposition `\ref{5.1}`,
  Eqs. `\eqref{sensitivity_1}`–`\eqref{sensitivity_3}`): literal `h ≠ 0` disproofs
  `counterexample_prop5_1_along_xBar_ne` and `counterexample_prop5_1_clamping_nondiff`.

## Formalization notes

See `README.md#formalization-notes` for full documentation of both `h ≠ 0` discrepancies in
Proposition `\ref{5.1}`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_1411_0155

/-! ### 1. Vector-measure and ODE uniqueness helpers -/

section SharedHelpers

private lemma integralVecMeasure_Ico_eq_of_singleton_right {S T : ℝ} (hST : S ≤ T)
    {n : ℕ} (μ : Fin n → RadonSignedMeasure (Icc S T))
    (p : ℝ → EuclideanSpace ℝ (Fin n)) (hp : ContinuousOn p (Icc S T))
    (hp_bdd : ∃ C, ∀ t : Icc S T, ‖p t.1‖ ≤ C)
    (hT : evalVecMeasure μ {⟨T, right_mem_Icc.mpr hST⟩} = 0) :
    integralVecMeasure μ ((Subtype.val ⁻¹' Ico S T).indicator fun s ↦ p s.1) =
      integralVecMeasure μ (fun s ↦ p s.1) := by
  let B₁ : Set (Icc S T) := Subtype.val ⁻¹' Ico S T
  let B₂ : Set (Icc S T) := {⟨T, right_mem_Icc.mpr hST⟩}
  let f₁ : Icc S T → EuclideanSpace ℝ (Fin n) := B₁.indicator fun s ↦ p s.1
  let f₂ : Icc S T → EuclideanSpace ℝ (Fin n) := B₂.indicator fun _ ↦ p T
  have hp_cont : Continuous fun s : Icc S T ↦ p s.1 := continuousOn_iff_continuous_domRestrict.mp hp
  have hp_meas : ∀ k, Measurable fun s : Icc S T ↦ p s.1 k := fun k ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) k).comp hp_cont).measurable
  have hB₁ : MeasurableSet B₁ := measurableSet_Ico.preimage continuous_subtype_val.measurable
  have hB₂ : MeasurableSet B₂ := measurableSet_singleton _
  obtain ⟨C, hC⟩ := hp_bdd
  have hf₁_meas : ∀ k, Measurable fun s ↦ f₁ s k := fun k ↦ by
    have heq : (fun s : Icc S T ↦ f₁ s k) = B₁.indicator fun s ↦ p s.1 k := by
      ext s; by_cases hs : s ∈ B₁ <;> simp [f₁, hs]
    exact heq ▸ (hp_meas k).indicator hB₁
  have hf₂_meas : ∀ k, Measurable fun s ↦ f₂ s k := fun k ↦ by
    have heq : (fun s : Icc S T ↦ f₂ s k) = B₂.indicator fun _ ↦ p T k := by
      ext s; by_cases hs : s ∈ B₂ <;> simp [f₂, hs]
    exact heq ▸ measurable_const.indicator hB₂
  have hf₁_bdd : ∃ C₁, ∀ s, ‖f₁ s‖ ≤ C₁ := ⟨max C 0, fun s ↦ by
    by_cases hs : s ∈ B₁
    · simp only [f₁, indicator_of_mem hs]; exact (hC s).trans (le_max_left _ _)
    · simp [f₁, hs]⟩
  have hf₂_bdd : ∃ C₂, ∀ s, ‖f₂ s‖ ≤ C₂ := ⟨‖p T‖, fun s ↦ by
    by_cases hs : s ∈ B₂ <;> simp [f₂, hs]⟩
  have hadd_fn : f₁ + f₂ = fun s ↦ p s.1 := by
    ext s k; dsimp only [Pi.add_apply, f₁, f₂]
    rcases s.2.2.eq_or_lt with hT_eq | hlt
    · have hs₁ : s ∉ B₁ := fun h ↦ hT_eq.not_lt h.2
      have hs₂ : s ∈ B₂ := Subtype.ext hT_eq
      simp [hs₁, hs₂, hT_eq]
    · have hs₁ : s ∈ B₁ := ⟨s.2.1, hlt⟩
      have hs₂ : s ∉ B₂ := fun h ↦ hlt.ne (congrArg Subtype.val h)
      simp [hs₁, hs₂]
  have hadd := integralVecMeasure_add μ hf₁_meas hf₁_bdd hf₂_meas hf₂_bdd
  rw [hadd_fn] at hadd
  have hf₂_int : integralVecMeasure μ f₂ = 0 := by
    rw [integralVecMeasure_indicator_const μ hB₂ (p T), hT, inner_zero_right]
  linarith

private lemma integralVecMeasure_Ioc_eq_of_singleton_left {S T : ℝ} (hST : S ≤ T)
    {n : ℕ} (μ : Fin n → RadonSignedMeasure (Icc S T))
    (p : ℝ → EuclideanSpace ℝ (Fin n)) (hp : ContinuousOn p (Icc S T))
    (hp_bdd : ∃ C, ∀ t : Icc S T, ‖p t.1‖ ≤ C)
    (hS : evalVecMeasure μ {⟨S, left_mem_Icc.mpr hST⟩} = 0) :
    integralVecMeasure μ ((Subtype.val ⁻¹' Ioc S T).indicator fun s ↦ p s.1) =
      integralVecMeasure μ (fun s ↦ p s.1) := by
  let B₁ : Set (Icc S T) := Subtype.val ⁻¹' Ioc S T
  let B₂ : Set (Icc S T) := {⟨S, left_mem_Icc.mpr hST⟩}
  let f₁ : Icc S T → EuclideanSpace ℝ (Fin n) := B₁.indicator fun s ↦ p s.1
  let f₂ : Icc S T → EuclideanSpace ℝ (Fin n) := B₂.indicator fun _ ↦ p S
  have hp_cont : Continuous fun s : Icc S T ↦ p s.1 := continuousOn_iff_continuous_domRestrict.mp hp
  have hp_meas : ∀ k, Measurable fun s : Icc S T ↦ p s.1 k := fun k ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) k).comp hp_cont).measurable
  have hB₁ : MeasurableSet B₁ := measurableSet_Ioc.preimage continuous_subtype_val.measurable
  have hB₂ : MeasurableSet B₂ := measurableSet_singleton _
  obtain ⟨C, hC⟩ := hp_bdd
  have hf₁_meas : ∀ k, Measurable fun s ↦ f₁ s k := fun k ↦ by
    have heq : (fun s : Icc S T ↦ f₁ s k) = B₁.indicator fun s ↦ p s.1 k := by
      ext s; by_cases hs : s ∈ B₁ <;> simp [f₁, hs]
    exact heq ▸ (hp_meas k).indicator hB₁
  have hf₂_meas : ∀ k, Measurable fun s ↦ f₂ s k := fun k ↦ by
    have heq : (fun s : Icc S T ↦ f₂ s k) = B₂.indicator fun _ ↦ p S k := by
      ext s; by_cases hs : s ∈ B₂ <;> simp [f₂, hs]
    exact heq ▸ measurable_const.indicator hB₂
  have hf₁_bdd : ∃ C₁, ∀ s, ‖f₁ s‖ ≤ C₁ := ⟨max C 0, fun s ↦ by
    by_cases hs : s ∈ B₁
    · simp only [f₁, indicator_of_mem hs]; exact (hC s).trans (le_max_left _ _)
    · simp [f₁, hs]⟩
  have hf₂_bdd : ∃ C₂, ∀ s, ‖f₂ s‖ ≤ C₂ := ⟨‖p S‖, fun s ↦ by
    by_cases hs : s ∈ B₂ <;> simp [f₂, hs]⟩
  have hadd_fn : f₁ + f₂ = fun s ↦ p s.1 := by
    ext s k; dsimp only [Pi.add_apply, f₁, f₂]
    rcases s.2.1.eq_or_lt with hS_eq | hlt
    · have hs₁ : s ∉ B₁ := fun h ↦ hS_eq.not_lt h.1
      have hs₂ : s ∈ B₂ := Subtype.ext hS_eq.symm
      simp [hs₁, hs₂, hS_eq]
    · have hs₁ : s ∈ B₁ := ⟨hlt, s.2.2⟩
      have hs₂ : s ∉ B₂ := fun h ↦ hlt.ne' (congrArg Subtype.val h)
      simp [hs₁, hs₂]
  have hadd := integralVecMeasure_add μ hf₁_meas hf₁_bdd hf₂_meas hf₂_bdd
  rw [hadd_fn] at hadd
  have hf₂_int : integralVecMeasure μ f₂ = 0 := by
    rw [integralVecMeasure_indicator_const μ hB₂ (p S), hS, inner_zero_right]
  linarith

private lemma stateSol_eqOn_of_eq_add_intervalIntegral {U : Type*} {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)} {u : ℝ → U}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {S T : ℝ} {k : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hf : ODE.IsCaratheodoryLipschitzOn (fun t z ↦ f z (u t)) S T k)
    (hx_cont : ContinuousOn x (Icc S T))
    (hx_eq : ∀ t ∈ Icc S T, x t = x₀ + ∫ s in S..t, f (x s) (u s)) :
    EqOn (stateSol f u S T x₀) x (Icc S T) := fun t ht ↦ by
  rw [eqOn_stateSol_forwardSol hf x₀ ht]
  exact (hf.eqOn_forwardSol_of_eq_add_intervalIntegral hx_cont hx_eq ht).symm

private lemma monotoneBounded_boundedVariationOn {f : ℝ → ℝ} {S T C : ℝ}
    (hmono : Monotone f) (hbdd : ∀ t ∈ Icc S T, |f t| ≤ C) :
    BoundedVariationOn f (Icc S T) :=
  (hmono.monotoneOn (Icc S T)).boundedVariationOn (C := C) hbdd

end SharedHelpers

/-! ### 2. Counterexample 1: evaluating `d_t m^h` along `x̄` fails for every `h ∈ (0, 1)` -/

section AlongNominalCounterexample

private noncomputable def ce1E₀ : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

private noncomputable def ce1Field (x : EuclideanSpace ℝ (Fin 1)) (u : ℝ) :
    EuclideanSpace ℝ (Fin 1) :=
  ((x 0 + 1) * u) • ce1E₀

private noncomputable def ce1Cost (x : EuclideanSpace ℝ (Fin 1)) : ℝ := x 0

private noncomputable def ce1Lin (u : ℝ) :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (u • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight ce1E₀

private noncomputable def ce1Sol (h t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (Real.exp ((max (t - h) 0) ^ 2 / 2) - 1) • ce1E₀

private noncomputable def ce1Costate (h t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  Real.exp (((1 - h) ^ 2 - (max (t - h) 0) ^ 2) / 2) • ce1E₀

private lemma ce1E₀_apply : ce1E₀ 0 = (1 : ℝ) := by simp [ce1E₀]

private lemma norm_ce1E₀ : ‖ce1E₀‖ = (1 : ℝ) := by simp [ce1E₀]

private lemma inner_ce1E₀_self : inner ℝ ce1E₀ ce1E₀ = (1 : ℝ) := by simp [ce1E₀]

private lemma ce1Lin_apply (u : ℝ) (z : EuclideanSpace ℝ (Fin 1)) :
    ce1Lin u z = (u * z 0) • ce1E₀ := by
  simp [ce1Lin]

private lemma ce1Field_eq_lin_add (u : ℝ) (z : EuclideanSpace ℝ (Fin 1)) :
    ce1Field z u = ce1Lin u z + u • ce1E₀ := by
  rw [ce1Field, ce1Lin_apply, ← add_smul]
  congr 1; ring

private lemma ce1Field_fderiv (u : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun z ↦ ce1Field z u) x = ce1Lin u := by
  rw [show (fun z ↦ ce1Field z u) = fun z ↦ ce1Lin u z + u • ce1E₀ from
    funext (ce1Field_eq_lin_add u)]
  exact ((ce1Lin u).hasFDerivAt.add_const (u • ce1E₀)).fderiv

private lemma norm_ce1Lin_le (u : ℝ) : ‖ce1Lin u‖ ≤ |u| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg u) fun z ↦ ?_
  rw [ce1Lin_apply, norm_smul, Real.norm_eq_abs, norm_ce1E₀, mul_one, abs_mul]
  exact mul_le_mul_of_nonneg_left
    ((Real.norm_eq_abs (z 0)).symm.le.trans (PiLp.norm_apply_le z 0)) (abs_nonneg u)

private lemma ce1Lin_adjoint_apply (u : ℝ) (w : EuclideanSpace ℝ (Fin 1)) :
    (ce1Lin u).adjoint w = (u * w 0) • ce1E₀ := by
  apply ext_inner_right ℝ; intro z
  rw [ContinuousLinearMap.adjoint_inner_left, ce1Lin_apply, inner_smul_right, inner_smul_left]
  have h1 : inner ℝ w ce1E₀ = w 0 := by
    rw [real_inner_comm]
    simpa [ce1E₀] using EuclideanSpace.inner_single_left (𝕜 := ℝ) (0 : Fin 1) 1 w
  have h2 : inner ℝ ce1E₀ z = z 0 := by
    simpa [ce1E₀] using EuclideanSpace.inner_single_left (𝕜 := ℝ) (0 : Fin 1) 1 z
  rw [h1, h2, conj_trivial]; ring

private lemma ce1Field_cont : Continuous (Function.uncurry ce1Field) := by
  have heq : Function.uncurry ce1Field =
      fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ ((p.1 0 + 1) * p.2) • ce1E₀ := rfl
  rw [heq]
  have hp0 : Continuous fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ p.1 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_fst
  exact ((hp0.add continuous_const).mul continuous_snd).smul continuous_const

private lemma ce1Field_c1 (v : ℝ) : ContDiff ℝ 1 (fun z ↦ ce1Field z v) := by
  rw [show (fun z ↦ ce1Field z v) = fun z ↦ ce1Lin v z + v • ce1E₀ from
    funext (ce1Field_eq_lin_add v)]
  exact (ce1Lin v).contDiff.add contDiff_const

private lemma ce1Field_growth (x : EuclideanSpace ℝ (Fin 1)) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    ‖ce1Field x v‖ ≤ 1 * (1 + ‖x‖) := by
  rw [ce1Field, norm_smul, Real.norm_eq_abs, norm_ce1E₀, mul_one, one_mul, abs_mul,
    abs_of_nonneg hv.1]
  have hx0 : |x 0| ≤ ‖x‖ := (Real.norm_eq_abs (x 0)).symm.le.trans (PiLp.norm_apply_le x 0)
  have hle : |x 0 + 1| ≤ 1 + ‖x‖ := by linarith [abs_add_le (x 0) 1, (abs_one : |(1 : ℝ)| = 1)]
  calc |x 0 + 1| * v ≤ |x 0 + 1| * 1 := mul_le_mul_of_nonneg_left hv.2 (abs_nonneg _)
    _ = |x 0 + 1| := mul_one _
    _ ≤ 1 + ‖x‖ := hle

private lemma ce1Field_df_bdd (x : EuclideanSpace ℝ (Fin 1)) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    ‖fderiv ℝ (fun z ↦ ce1Field z v) x‖ ≤ 1 := by
  rw [ce1Field_fderiv]
  exact (norm_ce1Lin_le v).trans (by rw [abs_of_nonneg hv.1]; exact hv.2)

private lemma ce1Sol_eval (h t : ℝ) :
    ce1Sol h t 0 + 1 = Real.exp ((max (t - h) 0) ^ 2 / 2) := by
  simp [ce1Sol, ce1E₀_apply]

private lemma ce1_exp_half_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
  have h := Real.exp_bound (x := (1 / 2 : ℝ)) (by norm_num) (n := 2) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  norm_num at h
  linarith [(abs_le.mp h).2]

private lemma ce1Sol_continuous (h : ℝ) : Continuous (ce1Sol h) := by
  unfold ce1Sol
  fun_prop

private lemma ce1_delayedControl_id_eq {h s : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    delayedControl (id : ℝ → ℝ) 0 1 h s = max (s - h) 0 := by
  rw [delayedControl_eq_clamp id zero_le_one h s, id_eq]
  exact min_eq_left (max_le (by linarith [hh.1, hs.2]) zero_le_one)

private lemma ce1_stateSol_eq {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    stateSol ce1Field (delayedControl id 0 1 h) 0 1 0 t = ce1Sol h t := by
  let u := delayedControl (id : ℝ → ℝ) 0 1 h
  have hu_mem : ∀ s ∈ Icc (0 : ℝ) 1, u s ∈ Icc (0 : ℝ) 1 := fun s _ ↦
    delayedControl_mem zero_le_one (fun _ hr ↦ hr) h s
  have hu_bv : BoundedVariationOn (id : ℝ → ℝ) (Icc 0 1) :=
    monotoneBounded_boundedVariationOn (C := 1) monotone_id fun r hr ↦ by
      rw [id_eq, abs_of_nonneg hr.1]; exact hr.2
  have hcara := isCaratheodoryLipschitzOn_of_s2 zero_le_one hu_mem
    (stronglyMeasurable_delayedControl zero_le_one hu_bv h).aestronglyMeasurable
    ce1Field_cont (fun v _ ↦ ce1Field_c1 v) (fun x _ hv ↦ ce1Field_growth x hv)
    (fun x _ hv ↦ ce1Field_df_bdd x hv)
  refine stateSol_eqOn_of_eq_add_intervalIntegral hcara (ce1Sol_continuous h).continuousOn
    (fun r hr ↦ ?_) ht
  rw [zero_add]
  have hint_congr : (∫ s in (0 : ℝ)..r, ce1Field (ce1Sol h s) (u s)) =
      ∫ s in (0 : ℝ)..r, (Real.exp ((max (s - h) 0) ^ 2 / 2) * max (s - h) 0) • ce1E₀ := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hr.1] at hs
    have hs_icc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hr.2⟩
    dsimp only [u]
    rw [ce1Field, ce1Sol_eval, ce1_delayedControl_id_eq hh hs_icc]
  rw [hint_congr]
  have hcont_int : Continuous fun s : ℝ ↦
      (Real.exp ((max (s - h) 0) ^ 2 / 2) * max (s - h) 0) • ce1E₀ := by fun_prop
  by_cases hrh : r ≤ h
  · have hz : (∫ s in (0 : ℝ)..r,
        (Real.exp ((max (s - h) 0) ^ 2 / 2) * max (s - h) 0) • ce1E₀) = 0 := by
      refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans intervalIntegral.integral_zero
      rw [uIcc_of_le hr.1] at hs
      rw [max_eq_right (by linarith [hs.2, hrh]), mul_zero, zero_smul]
    rw [hz, ce1Sol, max_eq_right (by linarith [hrh]), zero_pow (by norm_num), zero_div,
      Real.exp_zero, sub_self, zero_smul]
  · push Not at hrh
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont_int.intervalIntegrable (μ := volume) 0 h)
      (hcont_int.intervalIntegrable (μ := volume) h r)
    rw [← hsplit]
    have hleft : (∫ s in (0 : ℝ)..h,
        (Real.exp ((max (s - h) 0) ^ 2 / 2) * max (s - h) 0) • ce1E₀) = 0 := by
      refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans intervalIntegral.integral_zero
      rw [uIcc_of_le hh.1] at hs
      rw [max_eq_right (by linarith [hs.2]), mul_zero, zero_smul]
    let F : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ Real.exp ((s - h) ^ 2 / 2) • ce1E₀
    have hF_deriv : ∀ s ∈ uIcc h r, HasDerivAt F
        ((Real.exp ((max (s - h) 0) ^ 2 / 2) * max (s - h) 0) • ce1E₀) s := fun s hs ↦ by
      rw [uIcc_of_le hrh.le] at hs
      rw [max_eq_left (sub_nonneg.mpr hs.1)]
      have harg : HasDerivAt (fun s : ℝ ↦ (s - h) ^ 2 / 2) (s - h) s := by
        convert (((hasDerivAt_id s).sub_const h).pow 2).div_const 2 using 1
        · ext x; simp
        · simp
      simpa [F, mul_comm] using (harg.exp).smul_const ce1E₀
    have hright : (∫ s in h..r,
        (Real.exp ((max (s - h) 0) ^ 2 / 2) * max (s - h) 0) • ce1E₀) = F r - F h :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hcont_int.intervalIntegrable h r)
    rw [hleft, zero_add, hright]
    simp only [F, sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_div, Real.exp_zero, ce1Sol,
      max_eq_left (sub_nonneg.mpr hrh.le), sub_smul, one_smul]

private lemma ce1_costateSol_eq {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    costateSol ce1Field ce1Cost (delayedControl id 0 1 h)
      (stateSol ce1Field (delayedControl id 0 1 h) 0 1 0) 0 1 t = ce1Costate h t := by
  let u := delayedControl (id : ℝ → ℝ) 0 1 h
  let x := stateSol ce1Field u 0 1 0
  have hu_mem : ∀ s ∈ Icc (0 : ℝ) 1, u s ∈ Icc (0 : ℝ) 1 := fun s _ ↦
    delayedControl_mem zero_le_one (fun _ hr ↦ hr) h s
  have hu_bv : BoundedVariationOn (id : ℝ → ℝ) (Icc 0 1) :=
    monotoneBounded_boundedVariationOn (C := 1) monotone_id fun r hr ↦ by
      rw [id_eq, abs_of_nonneg hr.1]; exact hr.2
  have hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 1)) :=
    (stronglyMeasurable_delayedControl zero_le_one hu_bv h).aestronglyMeasurable
  have hx_cont : ContinuousOn x (Icc 0 1) := continuousOn_stateSol ce1Field u 0 1 0
  have hA := aestronglyMeasurable_fderiv_comp hu_mem hu_meas hx_cont ce1Field_cont
    (fun v _ ↦ ce1Field_c1 v)
  have hAnorm := integrableOn_norm_fderiv_comp hu_mem hu_meas hx_cont ce1Field_cont
    (fun v _ ↦ ce1Field_c1 v) (fun z _ hv ↦ ce1Field_df_bdd z hv)
  let hadj := ODE.isCaratheodoryLipschitzOn_neg_adjoint zero_le_one hA hAnorm integrableOn_zero
  let pT : EuclideanSpace ℝ (Fin 1) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm (fderiv ℝ ce1Cost (x 1))
  have hpT_eq : pT = ce1E₀ := by
    apply ext_inner_right ℝ; intro v
    rw [InnerProductSpace.toDual_symm_apply]
    have hclm : ce1Cost = ⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) := rfl
    rw [hclm, ContinuousLinearMap.fderiv, EuclideanSpace.coe_proj]
    simpa [ce1E₀] using (EuclideanSpace.inner_single_left (𝕜 := ℝ) (0 : Fin 1) 1 v).symm
  have h_eq_fn : ∀ s ∈ Icc (0 : ℝ) 1,
      costateSol ce1Field ce1Cost u x 0 1 s = hadj.backwardSol pT s := fun s hs ↦ by
    have hs_le : min (max s 0) 1 = s := by rw [max_eq_left hs.1, min_eq_left hs.2]
    have hex_eq : costateSol ce1Field ce1Cost u x 0 1 s = hadj.backwardSol pT (min (max s 0) 1) :=
      by
        classical
        rw [costateSol_def]
        dsimp only [hadj, pT]
        rw [dite_eq_left ⟨zero_le_one, hA, hAnorm⟩]
    rw [hex_eq, hs_le]
  rw [h_eq_fn t ht]
  have hc_cont : ContinuousOn (ce1Costate h) (Icc 0 1) := by
    unfold ce1Costate; fun_prop
  have hsol : ∀ r ∈ Icc (0 : ℝ) 1, ce1Costate h r = pT -
      ∫ s in r..1, (-(fderiv ℝ (fun z ↦ ce1Field z (u s)) (x s)).adjoint (ce1Costate h s) - 0) :=
    fun r hr ↦ by
      have hp1 : ce1Costate h 1 = pT := by
        rw [hpT_eq, ce1Costate, max_eq_left (sub_nonneg.mpr hh.2), sub_self, zero_div,
          Real.exp_zero, one_smul]
      have hint_eq : (∫ s in r..1,
          (-(fderiv ℝ (fun z ↦ ce1Field z (u s)) (x s)).adjoint (ce1Costate h s) - 0)) =
          -∫ s in r..1,
            (max (s - h) 0 * Real.exp (((1 - h) ^ 2 - (max (s - h) 0) ^ 2) / 2)) • ce1E₀ := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hr.2] at hs
        have hs_icc : s ∈ Icc (0 : ℝ) 1 := ⟨hr.1.trans hs.1, hs.2⟩
        dsimp only [u]
        rw [sub_zero, ce1Field_fderiv, ce1Lin_adjoint_apply,
          ce1_delayedControl_id_eq hh hs_icc]
        simp [ce1Costate, ce1E₀_apply]
      rw [hint_eq, sub_neg_eq_add, ← hp1]
      have hcont_int : Continuous fun s : ℝ ↦
          (max (s - h) 0 * Real.exp (((1 - h) ^ 2 - (max (s - h) 0) ^ 2) / 2)) • ce1E₀ := by
        fun_prop
      by_cases hrh : r ≤ h
      · have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hcont_int.intervalIntegrable (μ := volume) r h)
          (hcont_int.intervalIntegrable (μ := volume) h 1)
        rw [← hsplit]
        have hleft : (∫ s in r..h,
            (max (s - h) 0 * Real.exp (((1 - h) ^ 2 - (max (s - h) 0) ^ 2) / 2)) • ce1E₀) = 0 :=
          by
            refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans
              intervalIntegral.integral_zero
            rw [uIcc_of_le hrh] at hs
            rw [max_eq_right (by linarith [hs.2]), zero_mul, zero_smul]
        let G : ℝ → EuclideanSpace ℝ (Fin 1) :=
          fun s ↦ -Real.exp (((1 - h) ^ 2 - (s - h) ^ 2) / 2) • ce1E₀
        have hG_deriv : ∀ s ∈ uIcc h 1, HasDerivAt G
            ((max (s - h) 0 * Real.exp (((1 - h) ^ 2 - (max (s - h) 0) ^ 2) / 2)) • ce1E₀) s :=
          fun s hs ↦ by
            rw [uIcc_of_le hh.2] at hs
            rw [max_eq_left (sub_nonneg.mpr hs.1)]
            have harg : HasDerivAt (fun s : ℝ ↦ ((1 - h) ^ 2 - (s - h) ^ 2) / 2) (-(s - h)) s := by
              convert ((((hasDerivAt_id s).sub_const h).pow 2).const_sub
                ((1 - h) ^ 2)).div_const 2 using 1
              · ext x; simp
              · simp; ring
            have hexp : HasDerivAt (fun s : ℝ ↦ -Real.exp (((1 - h) ^ 2 - (s - h) ^ 2) / 2))
                ((s - h) * Real.exp (((1 - h) ^ 2 - (s - h) ^ 2) / 2)) s := by
              convert (harg.exp).neg using 1
              ring
            simpa [G, neg_smul] using hexp.smul_const ce1E₀
        have hright : (∫ s in h..1,
            (max (s - h) 0 * Real.exp (((1 - h) ^ 2 - (max (s - h) 0) ^ 2) / 2)) • ce1E₀) =
            G 1 - G h :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hcont_int.intervalIntegrable h 1)
        rw [hleft, zero_add, hright]
        have hcr : ce1Costate h r = ce1Costate h h := by
          simp [ce1Costate, max_eq_right (by linarith [hrh] : r - h ≤ 0)]
        rw [hcr]
        simp only [G, ce1Costate, max_eq_left (sub_nonneg.mpr hh.2), sub_self,
          max_eq_right le_rfl, neg_smul]
        abel
      · push Not at hrh
        let G : ℝ → EuclideanSpace ℝ (Fin 1) :=
          fun s ↦ -Real.exp (((1 - h) ^ 2 - (s - h) ^ 2) / 2) • ce1E₀
        have hG_deriv : ∀ s ∈ uIcc r 1, HasDerivAt G
            ((max (s - h) 0 * Real.exp (((1 - h) ^ 2 - (max (s - h) 0) ^ 2) / 2)) • ce1E₀) s :=
          fun s hs ↦ by
            rw [uIcc_of_le hr.2] at hs
            rw [max_eq_left (sub_nonneg.mpr (by linarith [hrh, hs.1]))]
            have harg : HasDerivAt (fun s : ℝ ↦ ((1 - h) ^ 2 - (s - h) ^ 2) / 2) (-(s - h)) s := by
              convert ((((hasDerivAt_id s).sub_const h).pow 2).const_sub
                ((1 - h) ^ 2)).div_const 2 using 1
              · ext x; simp
              · simp; ring
            have hexp : HasDerivAt (fun s : ℝ ↦ -Real.exp (((1 - h) ^ 2 - (s - h) ^ 2) / 2))
                ((s - h) * Real.exp (((1 - h) ^ 2 - (s - h) ^ 2) / 2)) s := by
              convert (harg.exp).neg using 1
              ring
            simpa [G, neg_smul] using hexp.smul_const ce1E₀
        have hint : (∫ s in r..1,
            (max (s - h) 0 * Real.exp (((1 - h) ^ 2 - (max (s - h) 0) ^ 2) / 2)) • ce1E₀) =
            G 1 - G r :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hcont_int.intervalIntegrable r 1)
        rw [hint]
        simp only [G, ce1Costate, max_eq_left (sub_nonneg.mpr hh.2),
          max_eq_left (sub_nonneg.mpr hrh.le), neg_smul]
        abel
  exact (hadj.eqOn_backwardSol_of_eq_sub_intervalIntegral hc_cont hsol ht).symm

private lemma ce1_s3_bound :
    ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ x ∈ Metric.closedBall (stateSol ce1Field id 0 1 0 t) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      ∀ v' ∈ Icc (0 : ℝ) 1,
      ‖ce1Field x v - ce1Field x v'‖ +
          ‖fderiv ℝ (fun z ↦ ce1Field z v) x - fderiv ℝ (fun z ↦ ce1Field z v') x‖ ≤
        4 * ‖v - v'‖ := by
  have hxBar_eq : ∀ t ∈ Icc (0 : ℝ) 1, stateSol ce1Field id 0 1 0 t = ce1Sol 0 t := fun t ht ↦ by
    rw [← stateSol_delayedControl_zero]
    exact ce1_stateSol_eq ⟨le_rfl, zero_le_one⟩ ht
  have hxBar_norm : ∀ t ∈ Icc (0 : ℝ) 1, ‖stateSol ce1Field id 0 1 0 t‖ < 1 := fun t ht ↦ by
    rw [hxBar_eq t ht, ce1Sol, norm_smul, Real.norm_eq_abs, norm_ce1E₀, mul_one]
    have hpow : (max (t - 0) 0) ^ 2 / 2 ≤ 1 / 2 := by
      rw [sub_zero, max_eq_left ht.1]
      nlinarith [ht.1, ht.2]
    have hexp_ge : 1 ≤ Real.exp ((max (t - 0) 0) ^ 2 / 2) := Real.one_le_exp (by positivity)
    rw [abs_of_nonneg (sub_nonneg.mpr hexp_ge)]
    linarith [Real.exp_le_exp.mpr hpow, ce1_exp_half_lt_two]
  intro t ht x hx v _ v' _
  have hxb : ‖x - stateSol ce1Field id 0 1 0 t‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hx_norm : ‖x‖ < 2 := by
    calc ‖x‖ = ‖(x - stateSol ce1Field id 0 1 0 t) + stateSol ce1Field id 0 1 0 t‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖x - stateSol ce1Field id 0 1 0 t‖ + ‖stateSol ce1Field id 0 1 0 t‖ :=
          norm_add_le _ _
      _ < 1 + 1 := add_lt_add_of_le_of_lt hxb (hxBar_norm t ht)
      _ = 2 := by norm_num
  have hx0 : |x 0 + 1| ≤ 3 := by
    have h0 : |x 0| ≤ ‖x‖ := (Real.norm_eq_abs (x 0)).symm.le.trans (PiLp.norm_apply_le x 0)
    linarith [abs_add_le (x 0) 1, (abs_one : |(1 : ℝ)| = 1)]
  have h1 : ‖ce1Field x v - ce1Field x v'‖ ≤ 3 * ‖v - v'‖ := by
    rw [ce1Field, ce1Field, ← sub_smul, ← mul_sub, norm_smul, Real.norm_eq_abs, norm_ce1E₀,
      mul_one, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx0 (abs_nonneg _)
  have h2 : ‖fderiv ℝ (fun z ↦ ce1Field z v) x - fderiv ℝ (fun z ↦ ce1Field z v') x‖ ≤
      ‖v - v'‖ := by
    rw [ce1Field_fderiv, ce1Field_fderiv, show ce1Lin v - ce1Lin v' = ce1Lin (v - v') from by
      ext z k; simp [ce1Lin_apply, sub_mul, sub_smul], Real.norm_eq_abs]
    exact norm_ce1Lin_le (v - v')
  linarith

private lemma ce1_hmain :
    ∀ h ∈ Ioo (0 : ℝ) 1,
      let uh := delayedControl id 0 1 h
      let xh := stateSol ce1Field uh 0 1 0
      let ph := costateSol ce1Field ce1Cost uh xh 0 1
      let μh_bar := partialVarMeasure (delayedField ce1Field id 0 1 h)
        (stateSol ce1Field id 0 1 0) 0 1
      controlCost ce1Cost ce1Field uh 0 1 0 = Real.exp ((1 - h) ^ 2 / 2) - 1 ∧
      HasDerivAt (fun h' ↦ controlCost ce1Cost ce1Field (delayedControl id 0 1 h') 0 1 0)
        (-(1 - h) * Real.exp ((1 - h) ^ 2 / 2)) h ∧
      (- integralVecMeasure μh_bar ((Subtype.val ⁻¹' Ico 0 1).indicator fun s ↦ ph s.1) <
        -(1 - h) * Real.exp ((1 - h) ^ 2 / 2)) ∧
      ¬ HasDerivWithinAt
        (fun h' ↦ controlCost ce1Cost ce1Field (delayedControl id 0 1 h') 0 1 0)
        (- integralVecMeasure μh_bar ((Subtype.val ⁻¹' Ico 0 1).indicator fun s ↦ ph s.1))
        (Ici h) h ∧
      ¬ HasDerivWithinAt
        (fun h' ↦ controlCost ce1Cost ce1Field (delayedControl id 0 1 h') 0 1 0)
        (- integralVecMeasure μh_bar ((Subtype.val ⁻¹' Ioc 0 1).indicator fun s ↦ ph s.1))
        (Iic h) h ∧
      ¬ HasDerivAt (fun h' ↦ controlCost ce1Cost ce1Field (delayedControl id 0 1 h') 0 1 0)
        (- integralVecMeasure μh_bar fun s ↦ ph s.1) h := by
  have hu_mem : ∀ t ∈ Icc (0 : ℝ) 1, (id : ℝ → ℝ) t ∈ Icc (0 : ℝ) 1 := fun _ ht ↦ ht
  have hu_bv : BoundedVariationOn (id : ℝ → ℝ) (Icc 0 1) :=
    monotoneBounded_boundedVariationOn (C := 1) monotone_id fun t ht ↦ by
      rw [id_eq, abs_of_nonneg ht.1]; exact ht.2
  have hxBar_eq : ∀ t ∈ Icc (0 : ℝ) 1, stateSol ce1Field id 0 1 0 t = ce1Sol 0 t := fun t ht ↦ by
    rw [← stateSol_delayedControl_zero]
    exact ce1_stateSol_eq ⟨le_rfl, zero_le_one⟩ ht
  intro h hh
  have hcost : ∀ h' ∈ Ioo (0 : ℝ) 1,
      controlCost ce1Cost ce1Field (delayedControl id 0 1 h') 0 1 0 =
        Real.exp ((1 - h') ^ 2 / 2) - 1 := fun h' hh' ↦ by
    rw [controlCost_apply, ce1_stateSol_eq ⟨hh'.1.le, hh'.2.le⟩ (right_mem_Icc.mpr zero_le_one),
      ce1Cost, ce1Sol, PiLp.smul_apply, smul_eq_mul, ce1E₀_apply, mul_one,
      max_eq_left (sub_nonneg.mpr hh'.2.le)]
  have hJ : controlCost ce1Cost ce1Field (delayedControl id 0 1 h) 0 1 0 =
      Real.exp ((1 - h) ^ 2 / 2) - 1 := hcost h hh
  have hd : HasDerivAt (fun h' ↦ controlCost ce1Cost ce1Field (delayedControl id 0 1 h') 0 1 0)
      (-(1 - h) * Real.exp ((1 - h) ^ 2 / 2)) h := by
    have harg : HasDerivAt (fun h' : ℝ ↦ (1 - h') ^ 2 / 2) (-(1 - h)) h := by
      convert ((((hasDerivAt_id h).const_sub (1 : ℝ)).pow 2).div_const 2) using 1
      · ext x; simp
      · simp; ring
    have hexp : HasDerivAt (fun h' : ℝ ↦ Real.exp ((1 - h') ^ 2 / 2) - 1)
        (-(1 - h) * Real.exp ((1 - h) ^ 2 / 2)) h := by
      convert (harg.exp).sub_const 1 using 1
      ring
    refine hexp.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hh.1 hh.2] with h' hh'
    exact hcost h' hh'
  let uh := delayedControl (id : ℝ → ℝ) 0 1 h
  let xh := stateSol ce1Field uh 0 1 0
  let ph := costateSol ce1Field ce1Cost uh xh 0 1
  let xBar := stateSol ce1Field id 0 1 0
  let mh := delayedField ce1Field id 0 1 h
  let μh_bar := partialVarMeasure mh xBar 0 1
  have hxBar_cont : ContinuousOn xBar (Icc 0 1) := continuousOn_stateSol ce1Field id 0 1 0
  have hp_cont : ContinuousOn ph (Icc 0 1) := continuousOn_costateSol ce1Field ce1Cost uh xh 0 1
  obtain ⟨Cp, hCp⟩ := isCompact_Icc.exists_bound_of_continuousOn hp_cont
  have hm_c1 : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ 1 (mh t) (Metric.ball (xBar t) 1) := fun t _ ↦
    (contDiff_delayedField zero_le_one hu_mem (fun v _ ↦ ce1Field_c1 v) h t).contDiffOn
  have hm_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {mh t x}) xBar univ 0 1 :=
    hasBoundedVariationAlong_delayedField_xBar zero_le_one hu_mem hu_bv one_pos
      (fun t ht x hx v hv v' hv' ↦
        (le_add_of_nonneg_right (norm_nonneg _)).trans (ce1_s3_bound t ht x hx v hv v' hv')) h
  have hDm_bv : HasBoundedVariationAlong
      (fun t x (_ : Unit) ↦ {fderiv ℝ (mh t) x}) xBar univ 0 1 :=
    hasBoundedVariationAlong_fderiv_delayedField_xBar zero_le_one hu_mem hu_bv one_pos
      (fun t ht x hx v hv v' hv' ↦
        (le_add_of_nonneg_left (norm_nonneg _)).trans (ce1_s3_bound t ht x hx v hv v' hv')) h
  have hfin_m := cumVarDelta_delayedField_xBar_lt_top zero_le_one hu_mem hu_bv le_rfl
    (fun t ht x hx v hv v' hv' ↦
      (le_add_of_nonneg_right (norm_nonneg _)).trans (ce1_s3_bound t ht x hx v hv v' hv')) h
  let F_h : ℝ → EuclideanSpace ℝ (Fin 1) → Unit → Set (EuclideanSpace ℝ (Fin 1)) :=
    fun t x _ ↦ {mh t x}
  have hcont_x : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Metric.closedBall (xBar t) 1,
      ∀ x' ∈ Metric.closedBall (xBar t) 1, ∀ a ∈ (univ : Set Unit), ∀ a' ∈ (univ : Set Unit),
      F_h t x a ⊆ F_h t x' a' +
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 * (dist x x' + dist a a')) := by
    intro t _ x _ x' _ a _ a' _ y hy
    rw [mem_singleton_iff.mp hy]
    refine ⟨mh t x', mem_singleton _, mh t x - mh t x', ?_, by abel_nf⟩
    rw [Metric.mem_closedBall, dist_zero_right, one_mul]
    have hdiff := (ce1Field_c1 (delayedControl id 0 1 h t)).differentiable one_ne_zero
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff z)
      (fun z _ ↦ ce1Field_df_bdd z (delayedControl_mem zero_le_one hu_mem h t))
      convex_univ (mem_univ x') (mem_univ x)
    simpa [mh, delayedField_apply, dist_eq_norm] using hmv
  have hγ_lim : Tendsto (fun r : ℝ ↦ (1 : ℝ) * r) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds.mul continuousWithinAt_id :
      Tendsto (fun r : ℝ ↦ (1 : ℝ) * r) (𝓝[>] 0) (𝓝 ((1 : ℝ) * 0)))
  have h_uh_cont : Continuous (fun s : ℝ ↦ delayedControl (id : ℝ → ℝ) 0 1 h s) := by
    have heq : delayedControl (id : ℝ → ℝ) 0 1 h = fun s ↦ min (max (s - h) 0) 1 :=
      funext fun s ↦ delayedControl_eq_clamp id zero_le_one h s
    rw [heq]; fun_prop
  have hjump_0 : ∀ a ∈ (univ : Set Unit),
      Metric.hausdorffEDist (F_h 0 (xBar 0) a) (setLimRight F_h 1 0 (xBar 0) a) = 0 :=
    fun _ _ ↦ by
      refine hausdorffEDist_setLimRight_eq_zero_of_tendsto hxBar_cont hfin_m
        ⟨le_rfl, zero_lt_one⟩ (half_lt_self one_pos)
        (Metric.mem_closedBall_self (half_pos one_pos).le) (mem_univ ()) ?_
      have hfx : Tendsto (fun s ↦ ce1Field (xBar 0) (uh s)) (𝓝[>] 0)
          (𝓝 (ce1Field (xBar 0) (uh 0))) :=
        ((ce1Field_cont.comp (continuous_const.prodMk h_uh_cont)).continuousAt).tendsto.mono_left
          nhdsWithin_le_nhds
      simpa only [F_h, mh, delayedField_apply, Metric.hausdorffEDist_singleton, edist_self] using
        hfx.edist (tendsto_const_nhds (x := ce1Field (xBar 0) (uh 0)))
  have hjump_1 : ∀ a ∈ (univ : Set Unit),
      Metric.hausdorffEDist (F_h 1 (xBar 1) a) (setLimLeft F_h 0 1 (xBar 1) a) = 0 :=
    fun _ _ ↦ by
      refine hausdorffEDist_setLimLeft_eq_zero_of_tendsto hxBar_cont hfin_m
        ⟨zero_lt_one, le_rfl⟩ (half_lt_self one_pos)
        (Metric.mem_closedBall_self (half_pos one_pos).le) (mem_univ ()) ?_
      have hfx : Tendsto (fun s ↦ ce1Field (xBar 1) (uh s)) (𝓝[<] 1)
          (𝓝 (ce1Field (xBar 1) (uh 1))) :=
        ((ce1Field_cont.comp (continuous_const.prodMk h_uh_cont)).continuousAt).tendsto.mono_left
          nhdsWithin_le_nhds
      simpa only [F_h, mh, delayedField_apply, Metric.hausdorffEDist_singleton, edist_self] using
        hfx.edist (tendsto_const_nhds (x := ce1Field (xBar 1) (uh 1)))
  have h0_zero : evalVecMeasure μh_bar {⟨0, left_mem_Icc.mpr zero_le_one⟩} = 0 :=
    partialVarMeasure_singleton_eq_zero_of_tendsto_nhdsGT_left mh xBar hxBar_cont one_pos hm_c1
      hm_bv hDm_bv zero_le_one
      (tendsto_cumVar_nhdsGT_left_of_jump_zero isCompact_univ hxBar_cont zero_lt_one one_pos
        hfin_m hcont_x hγ_lim hjump_0)
  have h1_zero : evalVecMeasure μh_bar {⟨1, right_mem_Icc.mpr zero_le_one⟩} = 0 :=
    partialVarMeasure_singleton_eq_zero_of_tendsto_nhdsLT_right mh xBar hxBar_cont one_pos hm_c1
      hm_bv hDm_bv zero_le_one
      (tendsto_cumVar_nhdsLT_right_of_jump_zero isCompact_univ hxBar_cont zero_lt_one one_pos
        hfin_m hcont_x hγ_lim hjump_1)
  have hIco_eq := integralVecMeasure_Ico_eq_of_singleton_right zero_le_one μh_bar ph hp_cont
    ⟨Cp, fun s ↦ hCp s.1 s.2⟩ h1_zero
  have hIoc_eq := integralVecMeasure_Ioc_eq_of_singleton_left zero_le_one μh_bar ph hp_cont
    ⟨Cp, fun s ↦ hCp s.1 s.2⟩ h0_zero
  let g_p : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) :=
    ⟨(Icc (0 : ℝ) 1).domRestrict ph, hp_cont.domRestrict⟩
  have hint_pair : integralVecMeasure μh_bar (fun s ↦ ph s.1) = pairVecMeasure μh_bar g_p :=
    integralVecMeasure_continuous μh_bar g_p
  let Q : ℕ → IntervalPartition 0 1 := fun j ↦
    (IntervalPartition.uniform zero_lt_one (j + 1) (Nat.succ_pos j)).insertPoint
      (Ioo_subset_Icc_self hh)
  have hQ_tend : Tendsto (fun j ↦ (Q j).mesh) atTop (𝓝 0) :=
    squeeze_zero (fun j ↦ (Q j).mesh_nonneg)
      (fun j ↦ IntervalPartition.mesh_insertPoint_le _ _) (tendsto_mesh_uniform zero_lt_one)
  have hweak := tendsto_pairVecMeasure_partialVarMeasure mh xBar hxBar_cont one_pos hm_c1
    hm_bv hDm_bv Q hQ_tend (fun _ ↦ 0) (fun _ ↦ le_rfl) tendsto_const_nhds
    (fun j i ↦ xBar ((Q j).pts i.castSucc))
    (fun j i ↦ mem_trajectoryTube.mpr
      ⟨(Q j).pts i.castSucc, ⟨le_rfl, ((Q j).step_lt i).le⟩, by simp⟩) g_p
  let L : ℝ := (1 - h) * Real.exp (((1 - h) ^ 2 + h ^ 2) / 2)
  have hlow : ∀ j : ℕ, L ≤
      pairVecMeasure (discretePartialMeasure mh (Q j) (fun i ↦ xBar ((Q j).pts i.castSucc)))
        g_p := fun j ↦ by
    rw [pairVecMeasure_discretePartialMeasure]
    have h_mem : h ∈ (Q j).toFinset := by
      dsimp only [Q]
      rw [IntervalPartition.toFinset_insertPoint]
      exact Finset.mem_insert_self _ _
    obtain ⟨ih, hih⟩ := IntervalPartition.mem_toFinset.mp h_mem
    let ψ : ℝ → ℝ := fun t ↦ max t h
    have hterm : ∀ i : Fin (Q j).n,
        Real.exp (((1 - h) ^ 2 + h ^ 2) / 2) *
          (ψ ((Q j).pts i.succ) - ψ ((Q j).pts i.castSucc)) ≤
        inner ℝ (mh ((Q j).pts i.succ) (xBar ((Q j).pts i.castSucc)) -
          mh ((Q j).pts i.castSucc) (xBar ((Q j).pts i.castSucc)))
          (g_p ⟨(Q j).pts i.castSucc, (Q j).pts_mem_Icc i.castSucc⟩) := fun i ↦ by
      let c := (Q j).pts i.castSucc
      let d := (Q j).pts i.succ
      have hc_icc : c ∈ Icc (0 : ℝ) 1 := (Q j).pts_mem_Icc i.castSucc
      have hd_icc : d ∈ Icc (0 : ℝ) 1 := (Q j).pts_mem_Icc i.succ
      have hph_c : ph c = ce1Costate h c :=
        ce1_costateSol_eq ⟨hh.1.le, hh.2.le⟩ hc_icc
      have hxB_c : xBar c = ce1Sol 0 c := hxBar_eq c hc_icc
      have hinner : inner ℝ (mh d (xBar c) - mh c (xBar c))
          (g_p ⟨c, hc_icc⟩) =
          (Real.exp (c ^ 2 / 2) * Real.exp (((1 - h) ^ 2 - (max (c - h) 0) ^ 2) / 2)) *
            (max (d - h) 0 - max (c - h) 0) := by
        rw [show g_p ⟨c, hc_icc⟩ = ph c from rfl]
        dsimp only [mh]
        rw [delayedField_apply, delayedField_apply,
          ce1_delayedControl_id_eq ⟨hh.1.le, hh.2.le⟩ hd_icc,
          ce1_delayedControl_id_eq ⟨hh.1.le, hh.2.le⟩ hc_icc, hph_c, hxB_c, ce1Field, ce1Field,
          ← sub_smul, ← mul_sub, ce1Costate, inner_smul_left, inner_smul_right, inner_ce1E₀_self,
          ce1Sol_eval, sub_zero, max_eq_left hc_icc.1]
        simp only [conj_trivial]
        ring
      rw [hinner]
      by_cases h_le : i.succ ≤ ih
      · have hd_le : d ≤ h := hih ▸ (Q j).monotone h_le
        have hc_le : c ≤ h := ((Q j).step_lt i).le.trans hd_le
        rw [max_eq_right (sub_nonpos.mpr hd_le), max_eq_right (sub_nonpos.mpr hc_le),
          show ψ d = h from max_eq_right hd_le, show ψ c = h from max_eq_right hc_le,
          sub_self, mul_zero, sub_self, mul_zero]
      · have hi_ge : ih ≤ i.castSucc := by
          rw [Fin.le_def]; push Not at h_le; rw [Fin.lt_def, Fin.val_succ] at h_le
          rw [Fin.val_castSucc]; omega
        have hc_ge : h ≤ c := hih ▸ (Q j).monotone hi_ge
        have hd_ge : h ≤ d := hc_ge.trans ((Q j).step_lt i).le
        rw [max_eq_left (sub_nonneg.mpr hd_ge), max_eq_left (sub_nonneg.mpr hc_ge),
          show ψ d = d from max_eq_left hd_ge, show ψ c = c from max_eq_left hc_ge,
          show (d - h) - (c - h) = d - c by ring, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
          (sub_nonneg.mpr ((Q j).step_lt i).le)
        have hpoly : h ^ 2 ≤ c ^ 2 - (c - h) ^ 2 := by nlinarith [hc_ge, hh.1]
        linarith
    refine le_trans ?_ (Finset.sum_le_sum fun i _ ↦ hterm i)
    rw [← Finset.mul_sum, sum_pts_sub (Q j) ψ]
    have hψ1 : ψ 1 = 1 := max_eq_left hh.2.le
    have hψ0 : ψ 0 = h := max_eq_right hh.1.le
    rw [hψ1, hψ0]; dsimp only [L]; ring_nf; exact le_rfl
  have hL_le : L ≤ integralVecMeasure μh_bar (fun s ↦ ph s.1) := by
    rw [hint_pair]
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hweak (Eventually.of_forall hlow)
  have hL_gt : (1 - h) * Real.exp ((1 - h) ^ 2 / 2) < L := by
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (sub_pos.mpr hh.2)
    nlinarith [sq_pos_of_pos hh.1]
  have hneg_lt : - integralVecMeasure μh_bar (fun s ↦ ph s.1) <
      -(1 - h) * Real.exp ((1 - h) ^ 2 / 2) := by linarith
  have hneg_ne : - integralVecMeasure μh_bar (fun s ↦ ph s.1) ≠
      -(1 - h) * Real.exp ((1 - h) ^ 2 / 2) := hneg_lt.ne
  refine ⟨hJ, hd, ?_, fun hR ↦ ?_, fun hL ↦ ?_, fun hA ↦ ?_⟩
  · rwa [hIco_eq]
  · exact hneg_ne
      (by rw [← hIco_eq]; exact (uniqueDiffWithinAt_Ici h).eq_deriv _ hR hd.hasDerivWithinAt)
  · exact hneg_ne
      (by rw [← hIoc_eq]; exact (uniqueDiffWithinAt_Iic h).eq_deriv _ hL hd.hasDerivWithinAt)
  · exact hneg_ne (hA.unique hd)

/-- Counterexample refuting Proposition `\ref{5.1}`(b)–(c) (Eqs. `\eqref{sensitivity_1}`–
`\eqref{sensitivity_3}`) away from `h = 0` when the partial variation measure `d_t m^h(t, x̄(t))`
is evaluated along the nominal trajectory `x̄` rather than the perturbed trajectory `x^h`: on
`[0, 1]` with `C^∞` data `f(x, u) = ((x 0 + 1) * u) • e₀`, `g(x) = x 0`, `ū(t) = t` (continuous
at both endpoints), and `x₀ = 0`, every hypothesis `(S1)`–`(S3)` and `(BV)` holds, yet all three
formulas fail at every `h ∈ (0, 1)` (and hence on no neighborhood of `0`). -/
theorem counterexample_prop5_1_along_xBar_ne :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let f : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun x u ↦ ((x 0 + 1) * u) • e₀
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
    let uBar : ℝ → ℝ := id
    let Ω : Set ℝ := Icc 0 1
    let xBar := stateSol f uBar 0 1 0
    (∀ t ∈ Icc (0 : ℝ) 1, uBar t ∈ Ω) ∧
    BoundedVariationOn uBar (Icc 0 1) ∧
    ContinuousWithinAt uBar (Icc 0 1) 0 ∧
    ContinuousWithinAt uBar (Icc 0 1) 1 ∧
    ContDiff ℝ 1 g ∧
    Continuous (Function.uncurry f) ∧
    (∀ v ∈ Ω, ContDiff ℝ 1 (fun x ↦ f x v)) ∧
    (∀ x, ∀ v ∈ Ω, ‖f x v‖ ≤ 1 * (1 + ‖x‖)) ∧
    (∀ x, ∀ v ∈ Ω, ‖fderiv ℝ (fun z ↦ f z v) x‖ ≤ 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      ∀ x ∈ Metric.closedBall (xBar t) 1,
      ∀ x' ∈ Metric.closedBall (xBar t) 1, ∀ v ∈ Ω,
      ‖f x v - f x' v - fderiv ℝ (fun z ↦ f z v) x' (x - x')‖ ≤ ‖x - x'‖ * ‖x - x'‖) ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      ∀ x ∈ Metric.closedBall (xBar t) 1, ∀ v ∈ Ω, ∀ v' ∈ Ω,
      ‖f x v - f x v'‖ + ‖fderiv ℝ (fun z ↦ f z v) x - fderiv ℝ (fun z ↦ f z v') x‖ ≤
        4 * ‖v - v'‖) ∧
    (∀ h ∈ Ioo (0 : ℝ) 1,
      let uh := delayedControl uBar 0 1 h
      let xh := stateSol f uh 0 1 0
      let ph := costateSol f g uh xh 0 1
      let μh_bar := partialVarMeasure (delayedField f uBar 0 1 h) xBar 0 1
      controlCost g f uh 0 1 0 = Real.exp ((1 - h) ^ 2 / 2) - 1 ∧
      HasDerivAt (fun h' ↦ controlCost g f (delayedControl uBar 0 1 h') 0 1 0)
        (-(1 - h) * Real.exp ((1 - h) ^ 2 / 2)) h ∧
      (- integralVecMeasure μh_bar ((Subtype.val ⁻¹' Ico 0 1).indicator fun s ↦ ph s.1) <
        -(1 - h) * Real.exp ((1 - h) ^ 2 / 2)) ∧
      ¬ HasDerivWithinAt (fun h' ↦ controlCost g f (delayedControl uBar 0 1 h') 0 1 0)
        (- integralVecMeasure μh_bar ((Subtype.val ⁻¹' Ico 0 1).indicator fun s ↦ ph s.1))
        (Ici h) h ∧
      ¬ HasDerivWithinAt (fun h' ↦ controlCost g f (delayedControl uBar 0 1 h') 0 1 0)
        (- integralVecMeasure μh_bar ((Subtype.val ⁻¹' Ioc 0 1).indicator fun s ↦ ph s.1))
        (Iic h) h ∧
      ¬ HasDerivAt (fun h' ↦ controlCost g f (delayedControl uBar 0 1 h') 0 1 0)
        (- integralVecMeasure μh_bar fun s ↦ ph s.1) h) ∧
    ¬ ∃ hBar > 0, ∀ h ∈ Ioo (-hBar) hBar,
      HasDerivAt (fun h' ↦ controlCost g f (delayedControl uBar 0 1 h') 0 1 0)
        (- integralVecMeasure (partialVarMeasure (delayedField f uBar 0 1 h) xBar 0 1)
          fun s ↦ costateSol f g (delayedControl uBar 0 1 h)
            (stateSol f (delayedControl uBar 0 1 h) 0 1 0) 0 1 s.1) h := by
  have hu_mem : ∀ t ∈ Icc (0 : ℝ) 1, (id : ℝ → ℝ) t ∈ Icc (0 : ℝ) 1 := fun _ ht ↦ ht
  have hu_bv : BoundedVariationOn (id : ℝ → ℝ) (Icc 0 1) :=
    monotoneBounded_boundedVariationOn (C := 1) monotone_id fun t ht ↦ by
      rw [id_eq, abs_of_nonneg ht.1]; exact ht.2
  have hg : ContDiff ℝ 1 ce1Cost := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hf_taylor : ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ x ∈ Metric.closedBall (stateSol ce1Field id 0 1 0 t) 1,
      ∀ x' ∈ Metric.closedBall (stateSol ce1Field id 0 1 0 t) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      ‖ce1Field x v - ce1Field x' v - fderiv ℝ (fun z ↦ ce1Field z v) x' (x - x')‖ ≤
        ‖x - x'‖ * ‖x - x'‖ := fun _ _ x _ x' _ v _ ↦ by
    rw [ce1Field_fderiv, ce1Field_eq_lin_add v x, ce1Field_eq_lin_add v x',
      show (ce1Lin v x + v • ce1E₀) - (ce1Lin v x' + v • ce1E₀) - ce1Lin v (x - x') = 0 by
        rw [map_sub]; abel,
      norm_zero]
    positivity
  refine ⟨hu_mem, hu_bv, continuous_id.continuousWithinAt, continuous_id.continuousWithinAt, hg,
    ce1Field_cont, fun v _ ↦ ce1Field_c1 v, fun x _ hv ↦ ce1Field_growth x hv,
    fun x _ hv ↦ ce1Field_df_bdd x hv, hf_taylor, ce1_s3_bound, ce1_hmain, ?_⟩
  rintro ⟨hBar, hhBar, hall⟩
  let h := min (hBar / 2) (1 / 2 : ℝ)
  have hh_pos : 0 < h := lt_min (half_pos hhBar) (by norm_num)
  have hh_bar : h ∈ Ioo (-hBar) hBar :=
    ⟨by linarith, (min_le_left _ _).trans_lt (half_lt_self hhBar)⟩
  have hh_01 : h ∈ Ioo (0 : ℝ) 1 := ⟨hh_pos, (min_le_right _ _).trans_lt (by norm_num)⟩
  exact (ce1_hmain h hh_01).2.2.2.2.2 (hall h hh_bar)

end AlongNominalCounterexample

/-! ### 3. Counterexample 2: clamping moves jumps to endpoints (`ū` continuous at `S, T`) -/

section ClampingNonDiffCounterexample

private noncomputable def ce2Control (t : ℝ) : ℝ :=
  if 2 ≤ t then 1
  else if t ≤ 3 / 2 then 0
  else 1 - 1 / ((Nat.ceil (1 / (2 - t)) : ℕ) : ℝ)

private noncomputable def ce2Field (_ : EuclideanSpace ℝ (Fin 1)) (u : ℝ) :
    EuclideanSpace ℝ (Fin 1) :=
  u • ce1E₀

private noncomputable def ce2Cost (x : EuclideanSpace ℝ (Fin 1)) : ℝ := x 0

private lemma ce2Control_mem (t : ℝ) : ce2Control t ∈ Icc (0 : ℝ) 1 := by
  dsimp only [ce2Control]
  split_ifs with h1 h2
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · have hlt2 : t < 2 := not_le.mp h1
    have hgt32 : (3 / 2 : ℝ) < t := not_le.mp h2
    have h_gt_two : (2 : ℝ) < 1 / (2 - t) := by
      rw [lt_div_iff₀ (sub_pos.mpr hlt2)]; linarith
    have hceil_gt : (2 : ℝ) < (Nat.ceil (1 / (2 - t)) : ℝ) :=
      h_gt_two.trans_le (Nat.le_ceil _)
    have hinv_pos : 0 < 1 / ((Nat.ceil (1 / (2 - t)) : ℕ) : ℝ) :=
      one_div_pos.mpr (by linarith)
    have hinv_lt : 1 / ((Nat.ceil (1 / (2 - t)) : ℕ) : ℝ) < 1 :=
      (div_lt_one (by linarith)).mpr (by linarith)
    exact ⟨by linarith, by linarith⟩

private lemma ce2Control_monotone : Monotone ce2Control := by
  intro a b hab
  by_cases hb2 : 2 ≤ b
  · have hb_eq : ce2Control b = 1 := by dsimp [ce2Control]; rw [ite_eq_left hb2]
    rw [hb_eq]; exact (ce2Control_mem a).2
  · push Not at hb2
    have ha2 : a < 2 := hab.trans_lt hb2
    by_cases ha32 : a ≤ 3 / 2
    · have ha_eq : ce2Control a = 0 := by
        dsimp [ce2Control]; rw [ite_eq_right (not_le.mpr ha2), ite_eq_left ha32]
      rw [ha_eq]; exact (ce2Control_mem b).1
    · push Not at ha32
      have hb32 : 3 / 2 < b := ha32.trans_le hab
      have ha_eq : ce2Control a = 1 - 1 / ((Nat.ceil (1 / (2 - a)) : ℕ) : ℝ) := by
        dsimp [ce2Control]; rw [ite_eq_right (not_le.mpr ha2), ite_eq_right (not_le.mpr ha32)]
      have hb_eq : ce2Control b = 1 - 1 / ((Nat.ceil (1 / (2 - b)) : ℕ) : ℝ) := by
        dsimp [ce2Control]; rw [ite_eq_right (not_le.mpr hb2), ite_eq_right (not_le.mpr hb32)]
      rw [ha_eq, hb_eq]
      have hceil_mono : Nat.ceil (1 / (2 - a)) ≤ Nat.ceil (1 / (2 - b)) :=
        Nat.ceil_mono (one_div_le_one_div_of_le (sub_pos.mpr hb2) (by linarith))
      have ha_pos : (0 : ℝ) < Nat.ceil (1 / (2 - a)) :=
        lt_of_lt_of_le (one_div_pos.mpr (sub_pos.mpr ha2)) (Nat.le_ceil _)
      have hinv : 1 / ((Nat.ceil (1 / (2 - b)) : ℕ) : ℝ) ≤
          1 / ((Nat.ceil (1 / (2 - a)) : ℕ) : ℝ) :=
        one_div_le_one_div_of_le ha_pos (Nat.cast_le.mpr hceil_mono)
      linarith

private lemma ce2Control_bv : BoundedVariationOn ce2Control (Icc (0 : ℝ) 2) :=
  monotoneBounded_boundedVariationOn (C := 1) ce2Control_monotone fun t _ ↦ by
    rw [abs_of_nonneg (ce2Control_mem t).1]; exact (ce2Control_mem t).2

private lemma ce2Control_zero : ce2Control 0 = 0 := by
  dsimp [ce2Control]; norm_num

private lemma ce2Control_two : ce2Control 2 = 1 := by
  dsimp [ce2Control]; norm_num

private lemma ce2Control_continuousAt_zero : ContinuousAt ce2Control 0 := by
  have hev : ce2Control =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 3 / 2)] with t ht
    dsimp only [ce2Control]
    rw [ite_eq_right (not_le.mpr (by linarith [mem_Iio.mp ht])), ite_eq_left ht.le]
  exact (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) 0).congr hev.symm

private lemma ce2Control_continuousAt_two : ContinuousAt ce2Control 2 := by
  rw [Metric.continuousAt_iff, ce2Control_two]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  let M : ℕ := max (N + 1) 2
  have hM_ge : 2 ≤ M := le_max_right _ _
  have hM_pos : (0 : ℝ) < M := by positivity
  refine ⟨1 / (M : ℝ), one_div_pos.mpr hM_pos, fun t ht ↦ ?_⟩
  rw [Real.dist_eq] at ht ⊢
  by_cases ht2 : 2 ≤ t
  · have hval : ce2Control t = 1 := by dsimp [ce2Control]; rw [ite_eq_left ht2]
    simpa [hval]
  · push Not at ht2
    have ht_gt : 2 - 1 / (M : ℝ) < t := by linarith [(abs_lt.mp ht).1]
    have ht32 : 3 / 2 < t := by
      have hM_half : (1 : ℝ) / (M : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hM_ge)
      linarith
    have hval : ce2Control t = 1 - 1 / ((Nat.ceil (1 / (2 - t)) : ℕ) : ℝ) := by
      dsimp [ce2Control]; rw [ite_eq_right (not_le.mpr ht2), ite_eq_right (not_le.mpr ht32)]
    rw [hval, show (1 - 1 / ((Nat.ceil (1 / (2 - t)) : ℕ) : ℝ)) - 1 =
      -(1 / ((Nat.ceil (1 / (2 - t)) : ℕ) : ℝ)) by ring, abs_neg]
    have hlt_inv : (M : ℝ) < 1 / (2 - t) := by
      rw [lt_div_iff₀ (sub_pos.mpr ht2)]
      have : (M : ℝ) * (2 - t) < (M : ℝ) * (1 / (M : ℝ)) :=
        mul_lt_mul_of_pos_left (by linarith) hM_pos
      rwa [mul_one_div_cancel hM_pos.ne'] at this
    have hceil_gt : (M : ℝ) < (Nat.ceil (1 / (2 - t)) : ℝ) := hlt_inv.trans_le (Nat.le_ceil _)
    have hceil_pos : (0 : ℝ) < (Nat.ceil (1 / (2 - t)) : ℝ) := hM_pos.trans hceil_gt
    rw [abs_of_pos (one_div_pos.mpr hceil_pos)]
    have hinv1 : 1 / ((Nat.ceil (1 / (2 - t)) : ℕ) : ℝ) < 1 / (M : ℝ) :=
      one_div_lt_one_div_of_lt hM_pos hceil_gt
    have hinv2 : 1 / (M : ℝ) ≤ 1 / ((N : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact_mod_cast le_max_left (N + 1) 2
    exact hinv1.trans (hinv2.trans_lt hN)

private lemma nat_ceil_eq_of_sub_one_lt_le {r : ℝ} {m : ℕ} (hm : 0 < m)
    (h1 : (m : ℝ) - 1 < r) (h2 : r ≤ m) : Nat.ceil r = m := by
  refine le_antisymm (Nat.ceil_le.mpr h2) ?_
  by_contra hlt
  push Not at hlt
  have hle : Nat.ceil r ≤ m - 1 := Nat.le_pred_of_lt hlt
  have hreal : (Nat.ceil r : ℝ) ≤ (m : ℝ) - 1 := by
    have := (Nat.cast_le (α := ℝ)).mpr hle
    rwa [Nat.cast_sub hm, Nat.cast_one] at this
  linarith [Nat.le_ceil r]

private lemma ce2Control_eq_of_Ioc_left {m : ℕ} (hm : 3 ≤ m) {y : ℝ}
    (hy : y ∈ Ioc (2 - 1 / ((m : ℝ) - 1)) (2 - 1 / (m : ℝ))) :
    ce2Control y = 1 - 1 / (m : ℝ) := by
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hm_pos : (0 : ℝ) < m := by positivity
  have hy32 : 3 / 2 < y := by
    have hge : (3 / 2 : ℝ) ≤ 2 - 1 / ((m : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (m : ℝ) - 1 := by
        have : (3 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      have : 1 / ((m : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
      linarith
    exact hge.trans_lt hy.1
  have hy2 : y < 2 := hy.2.trans_lt (by linarith [one_div_pos.mpr hm_pos])
  have hceil : Nat.ceil (1 / (2 - y)) = m := by
    refine nat_ceil_eq_of_sub_one_lt_le (by omega) ?_ ?_
    · rw [lt_div_iff₀ (sub_pos.mpr hy2)]
      have hsub : 2 - y < 1 / ((m : ℝ) - 1) := by linarith [hy.1]
      have := mul_lt_mul_of_pos_left hsub hm1_pos
      rwa [mul_one_div_cancel hm1_pos.ne'] at this
    · rw [div_le_iff₀ (sub_pos.mpr hy2)]
      have hsub : 1 / (m : ℝ) ≤ 2 - y := by linarith [hy.2]
      have := mul_le_mul_of_nonneg_left hsub hm_pos.le
      rwa [mul_one_div_cancel hm_pos.ne'] at this
  dsimp only [ce2Control]
  rw [ite_eq_right (not_le.mpr hy2), ite_eq_right (not_le.mpr hy32), hceil]

private lemma ce2Control_eq_of_Ioc_right {m : ℕ} (hm : 3 ≤ m) {y : ℝ}
    (hy : y ∈ Ioc (2 - 1 / (m : ℝ)) (2 - 1 / ((m : ℝ) + 1))) :
    ce2Control y = 1 - 1 / ((m : ℝ) + 1) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hy32 : 3 / 2 < y := by
    have hge : (3 / 2 : ℝ) ≤ 2 - 1 / (m : ℝ) := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
      have : 1 / (m : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
      linarith
    exact hge.trans_lt hy.1
  have hy2 : y < 2 := hy.2.trans_lt (by linarith [one_div_pos.mpr hm1_pos])
  have hceil : Nat.ceil (1 / (2 - y)) = m + 1 := by
    refine nat_ceil_eq_of_sub_one_lt_le (by omega) ?_ ?_
    · push_cast
      rw [show (m : ℝ) + 1 - 1 = (m : ℝ) by ring, lt_div_iff₀ (sub_pos.mpr hy2)]
      have hsub : 2 - y < 1 / (m : ℝ) := by linarith [hy.1]
      have := mul_lt_mul_of_pos_left hsub hm_pos
      rwa [mul_one_div_cancel hm_pos.ne'] at this
    · push_cast
      rw [div_le_iff₀ (sub_pos.mpr hy2)]
      have hsub : 1 / ((m : ℝ) + 1) ≤ 2 - y := by linarith [hy.2]
      have := mul_le_mul_of_nonneg_left hsub hm1_pos.le
      rwa [mul_one_div_cancel hm1_pos.ne'] at this
  dsimp only [ce2Control]
  rw [ite_eq_right (not_le.mpr hy2), ite_eq_right (not_le.mpr hy32), hceil]
  norm_cast

private lemma ce2Control_at_inv_nat {m : ℕ} (hm : 3 ≤ m) :
    ce2Control (2 - 1 / (m : ℝ)) = 1 - 1 / (m : ℝ) := by
  refine ce2Control_eq_of_Ioc_left hm ⟨?_, le_rfl⟩
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hm_pos : (0 : ℝ) < m := by positivity
  have : 1 / (m : ℝ) < 1 / ((m : ℝ) - 1) := one_div_lt_one_div_of_lt hm1_pos (by linarith)
  linarith

private lemma ce2Field_cont : Continuous (Function.uncurry ce2Field) := by
  change Continuous (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ p.2 • ce1E₀)
  fun_prop

private lemma ce2Field_c1 (v : ℝ) : ContDiff ℝ 1 (fun z ↦ ce2Field z v) := by
  change ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin 1) ↦ v • ce1E₀)
  exact contDiff_const

private lemma ce2Field_fderiv (x : EuclideanSpace ℝ (Fin 1)) (v : ℝ) :
    fderiv ℝ (fun z ↦ ce2Field z v) x = 0 := by
  rw [show (fun z ↦ ce2Field z v) = Function.const _ (v • ce1E₀) from rfl, fderiv_const,
    Pi.zero_apply]

private lemma ce2_controlCost_eq_integral {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 2) :
    controlCost ce2Cost ce2Field (delayedControl ce2Control 0 2 h) 0 2 0 =
      ∫ y in (0 : ℝ)..(2 - h), ce2Control y := by
  let u := delayedControl ce2Control 0 2 h
  have hu_mem : ∀ t ∈ Icc (0 : ℝ) 2, u t ∈ Icc (0 : ℝ) 1 := fun t _ ↦
    delayedControl_mem (by norm_num) (fun s _ ↦ ce2Control_mem s) h t
  have hcara := isCaratheodoryLipschitzOn_of_s2 (by norm_num : (0 : ℝ) ≤ 2) hu_mem
    (stronglyMeasurable_delayedControl (by norm_num) ce2Control_bv h).aestronglyMeasurable
    ce2Field_cont (fun v _ ↦ ce2Field_c1 v)
    (fun x v hv ↦ by
      rw [ce2Field, norm_smul, Real.norm_eq_abs, norm_ce1E₀, mul_one, one_mul,
        abs_of_nonneg hv.1]
      exact hv.2.trans (le_add_of_nonneg_right (norm_nonneg x)))
    (fun x v _ ↦ by rw [ce2Field_fderiv, norm_zero])
  have hsol := stateSol_eq_add_intervalIntegral hcara 0 2 (by norm_num : (2 : ℝ) ∈ Icc 0 2)
  rw [controlCost_apply, ce2Cost, hsol, zero_add]
  have hint_fn : (∫ s in (0 : ℝ)..2, ce2Field (stateSol ce2Field u 0 2 0 s) (u s)) =
      (∫ s in (0 : ℝ)..2, u s) • ce1E₀ := by
    simpa only [ce2Field] using intervalIntegral.integral_smul_const (μ := volume) (a := (0 : ℝ))
      (b := 2) u ce1E₀
  rw [hint_fn, PiLp.smul_apply, smul_eq_mul, ce1E₀_apply, mul_one]
  have hu_bv : BoundedVariationOn u (Icc 0 2) :=
    boundedVariationOn_delayedControl_Icc (by norm_num) ce2Control_bv h
  have hu_int : IntervalIntegrable u volume 0 2 := hu_bv.intervalIntegrable (by simp)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hu_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le (by norm_num)]; exact hh)))
    (hu_int.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le (by norm_num)]; exact hh)))
  rw [← hsplit]
  have hleft : (∫ s in (0 : ℝ)..h, u s) = 0 := by
    refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le hh.1] at hs
    dsimp only [u]
    rw [delayedControl_eq_clamp ce2Control (by norm_num) h s,
      max_eq_right (sub_nonpos.mpr hs.2), min_eq_left (by norm_num), ce2Control_zero]
  have hright : (∫ s in h..2, u s) = ∫ s in h..2, ce2Control (s - h) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hh.2] at hs
    dsimp only [u]
    rw [delayedControl_eq_clamp ce2Control (by norm_num) h s,
      max_eq_left (sub_nonneg.mpr hs.1), min_eq_left (by linarith [hs.2, hh.1])]
  rw [hleft, zero_add, hright, intervalIntegral.integral_comp_sub_right, sub_self]

private lemma ce2_hmain :
    ∀ ε > 0, ∃ m : ℕ, 3 ≤ m ∧ (1 / (m : ℝ)) ∈ Ioo (-ε) ε ∧
      let h : ℝ := 1 / (m : ℝ)
      let uh := delayedControl ce2Control 0 2 h
      let xh := stateSol ce2Field uh 0 2 0
      let ph := costateSol ce2Field ce2Cost uh xh 0 2
      let μh_xh := partialVarMeasure (delayedField ce2Field ce2Control 0 2 h) xh 0 2
      let μh_xBar := partialVarMeasure (delayedField ce2Field ce2Control 0 2 h)
        (stateSol ce2Field ce2Control 0 2 0) 0 2
      HasDerivWithinAt (fun h' ↦ controlCost ce2Cost ce2Field
          (delayedControl ce2Control 0 2 h') 0 2 0) (-(1 - 1 / (m : ℝ))) (Ici h) h ∧
      HasDerivWithinAt (fun h' ↦ controlCost ce2Cost ce2Field
          (delayedControl ce2Control 0 2 h') 0 2 0) (-(1 - 1 / ((m : ℝ) + 1))) (Iic h) h ∧
      ¬ DifferentiableAt ℝ (fun h' ↦ controlCost ce2Cost ce2Field
          (delayedControl ce2Control 0 2 h') 0 2 0) h ∧
      (- integralVecMeasure μh_xh ((Subtype.val ⁻¹' Ioc 0 2).indicator fun s ↦ ph s.1) =
        -(1 - 1 / (m : ℝ))) ∧
      (- integralVecMeasure μh_xBar ((Subtype.val ⁻¹' Ioc 0 2).indicator fun s ↦ ph s.1) =
        -(1 - 1 / (m : ℝ))) ∧
      ¬ HasDerivWithinAt (fun h' ↦ controlCost ce2Cost ce2Field
          (delayedControl ce2Control 0 2 h') 0 2 0)
        (- integralVecMeasure μh_xh ((Subtype.val ⁻¹' Ioc 0 2).indicator fun s ↦ ph s.1))
        (Iic h) h ∧
      ¬ HasDerivWithinAt (fun h' ↦ controlCost ce2Cost ce2Field
          (delayedControl ce2Control 0 2 h') 0 2 0)
        (- integralVecMeasure μh_xBar ((Subtype.val ⁻¹' Ioc 0 2).indicator fun s ↦ ph s.1))
        (Iic h) h := by
  have hu_mem : ∀ t ∈ Icc (0 : ℝ) 2, ce2Control t ∈ Icc (0 : ℝ) 1 := fun t _ ↦ ce2Control_mem t
  have hf_df : ∀ x, ∀ v ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ (fun z ↦ ce2Field z v) x‖ ≤ 1 := fun x v _ ↦ by
    rw [ce2Field_fderiv, norm_zero]; exact zero_le_one
  have hce2_int : IntervalIntegrable ce2Control volume 0 2 :=
    ce2Control_bv.intervalIntegrable (by simp)
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  let m : ℕ := max (N + 1) 3
  have hm3 : 3 ≤ m := le_max_right _ _
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm3
    linarith
  have hm_lt : 1 / (m : ℝ) < ε := by
    have h1 : 1 / (m : ℝ) ≤ 1 / ((N : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact_mod_cast le_max_left (N + 1) 3
    exact h1.trans_lt hN
  let h : ℝ := 1 / (m : ℝ)
  have hh_mem : h ∈ Ioo (-ε) ε := ⟨by linarith [one_div_pos.mpr hm_pos], hm_lt⟩
  have hh_icc : h ∈ Icc (0 : ℝ) 2 := by
    have : h ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm3)
    exact ⟨(one_div_pos.mpr hm_pos).le, by linarith⟩
  have hlt_right : h < 1 / ((m : ℝ) - 1) := one_div_lt_one_div_of_lt hm1_pos (by linarith)
  have hlt_left : 1 / ((m : ℝ) + 1) < h := one_div_lt_one_div_of_lt hm_pos (by linarith)
  have h_upper_right : 1 / ((m : ℝ) - 1) ≤ 2 := by
    have : (2 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (3 : ℝ) ≤ m := by exact_mod_cast hm3
      linarith
    have : 1 / ((m : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
    linarith
  have hR : HasDerivWithinAt (fun h' ↦ controlCost ce2Cost ce2Field
      (delayedControl ce2Control 0 2 h') 0 2 0) (-(1 - 1 / (m : ℝ))) (Ici h) h := by
    let J0 := controlCost ce2Cost ce2Field (delayedControl ce2Control 0 2 h) 0 2 0
    have hlin : HasDerivWithinAt (fun h' : ℝ ↦ J0 - (1 - 1 / (m : ℝ)) * (h' - h))
        (-(1 - 1 / (m : ℝ))) (Ici h) h := by
      have h1 : HasDerivAt (fun h' : ℝ ↦ J0 - (1 - 1 / (m : ℝ)) * (h' - h))
          (-(1 - 1 / (m : ℝ))) h := by
        simpa using ((hasDerivAt_const h J0).fun_sub
          (((hasDerivAt_id' h).sub_const h).const_mul (1 - 1 / (m : ℝ))))
      exact h1.hasDerivWithinAt
    refine hlin.congr_of_eventuallyEq ?_ (by simp [J0])
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds hlt_right] with h' hh'_lt hh'_ge
    have hh'_icc : h' ∈ Icc (0 : ℝ) 2 := ⟨hh_icc.1.trans hh'_ge, hh'_lt.le.trans h_upper_right⟩
    rw [ce2_controlCost_eq_integral hh'_icc]
    dsimp only [J0]; rw [ce2_controlCost_eq_integral hh_icc]
    have h0_uIcc : (0 : ℝ) ∈ uIcc (0 : ℝ) 2 := by
      rw [uIcc_of_le (by norm_num)]; exact ⟨le_rfl, by norm_num⟩
    have h2h'_uIcc : 2 - h' ∈ uIcc (0 : ℝ) 2 := by
      rw [uIcc_of_le (by norm_num)]; exact ⟨by linarith [hh'_icc.2], by linarith [hh'_icc.1]⟩
    have h2h_uIcc : 2 - h ∈ uIcc (0 : ℝ) 2 := by
      rw [uIcc_of_le (by norm_num)]; exact ⟨by linarith [hh_icc.2], by linarith [hh_icc.1]⟩
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hce2_int.mono_set (uIcc_subset_uIcc h0_uIcc h2h'_uIcc))
      (hce2_int.mono_set (uIcc_subset_uIcc h2h'_uIcc h2h_uIcc))
    have hint_sub : (∫ y in (2 - h')..(2 - h), ce2Control y) = (1 - 1 / (m : ℝ)) * (h' - h) := by
      have hc : (∫ y in (2 - h')..(2 - h), ce2Control y) =
          ∫ _ in (2 - h')..(2 - h), (1 - 1 / (m : ℝ)) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with y hy
        rw [uIoc_of_le (by linarith [mem_Ici.mp hh'_ge] : 2 - h' ≤ 2 - h)] at hy
        exact ce2Control_eq_of_Ioc_left hm3
          ⟨by linarith [mem_Iio.mp hh'_lt, hy.1], by dsimp only [h] at hy; exact hy.2⟩
      rw [hc, intervalIntegral.integral_const, smul_eq_mul]
      ring
    linarith
  have hL : HasDerivWithinAt (fun h' ↦ controlCost ce2Cost ce2Field
      (delayedControl ce2Control 0 2 h') 0 2 0) (-(1 - 1 / ((m : ℝ) + 1))) (Iic h) h := by
    let J0 := controlCost ce2Cost ce2Field (delayedControl ce2Control 0 2 h) 0 2 0
    have hlin : HasDerivWithinAt (fun h' : ℝ ↦ J0 - (1 - 1 / ((m : ℝ) + 1)) * (h' - h))
        (-(1 - 1 / ((m : ℝ) + 1))) (Iic h) h := by
      have h1 : HasDerivAt (fun h' : ℝ ↦ J0 - (1 - 1 / ((m : ℝ) + 1)) * (h' - h))
          (-(1 - 1 / ((m : ℝ) + 1))) h := by
        simpa using ((hasDerivAt_const h J0).fun_sub
          (((hasDerivAt_id' h).sub_const h).const_mul (1 - 1 / ((m : ℝ) + 1))))
      exact h1.hasDerivWithinAt
    refine hlin.congr_of_eventuallyEq ?_ (by simp [J0])
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [Ioi_mem_nhds hlt_left] with h' hh'_gt hh'_le
    have hh'_icc : h' ∈ Icc (0 : ℝ) 2 :=
      ⟨(by positivity : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1)).trans (mem_Ioi.mp hh'_gt).le,
        (mem_Iic.mp hh'_le).trans hh_icc.2⟩
    rw [ce2_controlCost_eq_integral hh'_icc]
    dsimp only [J0]; rw [ce2_controlCost_eq_integral hh_icc]
    have h0_uIcc : (0 : ℝ) ∈ uIcc (0 : ℝ) 2 := by
      rw [uIcc_of_le (by norm_num)]; exact ⟨le_rfl, by norm_num⟩
    have h2h_uIcc : 2 - h ∈ uIcc (0 : ℝ) 2 := by
      rw [uIcc_of_le (by norm_num)]; exact ⟨by linarith [hh_icc.2], by linarith [hh_icc.1]⟩
    have h2h'_uIcc : 2 - h' ∈ uIcc (0 : ℝ) 2 := by
      rw [uIcc_of_le (by norm_num)]; exact ⟨by linarith [hh'_icc.2], by linarith [hh'_icc.1]⟩
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hce2_int.mono_set (uIcc_subset_uIcc h0_uIcc h2h_uIcc))
      (hce2_int.mono_set (uIcc_subset_uIcc h2h_uIcc h2h'_uIcc))
    have hint_sub : (∫ y in (2 - h)..(2 - h'), ce2Control y) =
        (1 - 1 / ((m : ℝ) + 1)) * (h - h') := by
      have hc : (∫ y in (2 - h)..(2 - h'), ce2Control y) =
          ∫ _ in (2 - h)..(2 - h'), (1 - 1 / ((m : ℝ) + 1)) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with y hy
        rw [uIoc_of_le (by linarith [mem_Iic.mp hh'_le] : 2 - h ≤ 2 - h')] at hy
        exact ce2Control_eq_of_Ioc_right hm3
          ⟨by dsimp only [h] at hy; exact hy.1,
            hy.2.trans (by linarith [(mem_Ioi.mp hh'_gt).le])⟩
      rw [hc, intervalIntegral.integral_const, smul_eq_mul]
      ring
    linarith
  have hneq_deriv : -(1 - 1 / ((m : ℝ) + 1)) ≠ -(1 - 1 / (m : ℝ)) := by
    intro heq
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp at heq
    linarith
  have hnot_diff : ¬ DifferentiableAt ℝ (fun h' ↦ controlCost ce2Cost ce2Field
      (delayedControl ce2Control 0 2 h') 0 2 0) h := fun hdiff ↦ by
    have hd := hdiff.hasDerivAt
    exact hneq_deriv (((uniqueDiffWithinAt_Iic h).eq_deriv _ hL hd.hasDerivWithinAt).trans
      ((uniqueDiffWithinAt_Ici h).eq_deriv _ hd.hasDerivWithinAt hR))
  let uh := delayedControl ce2Control 0 2 h
  let xh := stateSol ce2Field uh 0 2 0
  let ph := costateSol ce2Field ce2Cost uh xh 0 2
  let mh := delayedField ce2Field ce2Control 0 2 h
  have hμ_int : ∀ (x_traj : ℝ → EuclideanSpace ℝ (Fin 1)),
      ContinuousOn x_traj (Icc 0 2) →
      - integralVecMeasure (partialVarMeasure mh x_traj 0 2)
        ((Subtype.val ⁻¹' Ioc 0 2).indicator fun s ↦ ph s.1) = -(1 - 1 / (m : ℝ)) :=
    fun x_traj hx_cont ↦ by
      let μ := partialVarMeasure mh x_traj 0 2
      have huh_mem : ∀ t ∈ Icc (0 : ℝ) 2, uh t ∈ Icc (0 : ℝ) 1 := fun t _ ↦
        delayedControl_mem (by norm_num) hu_mem h t
      have huh_meas : AEStronglyMeasurable uh (volume.restrict (Icc 0 2)) :=
        (stronglyMeasurable_delayedControl (by norm_num) ce2Control_bv h).aestronglyMeasurable
      have hxh_cont : ContinuousOn xh (Icc 0 2) := continuousOn_stateSol ce2Field uh 0 2 0
      have hA := aestronglyMeasurable_fderiv_comp huh_mem huh_meas hxh_cont ce2Field_cont
        (fun v _ ↦ ce2Field_c1 v)
      have hAnorm := integrableOn_norm_fderiv_comp huh_mem huh_meas hxh_cont ce2Field_cont
        (fun v _ ↦ ce2Field_c1 v) hf_df
      have hpT_eq : ph 2 = ce1E₀ := by
        apply ext_inner_right ℝ; intro v
        change inner ℝ (costateSol ce2Field ce2Cost uh xh 0 2 2) v = inner ℝ ce1E₀ v
        rw [costateSol_terminal]
        have hclm : ce2Cost = ⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) := rfl
        rw [hclm, ContinuousLinearMap.fderiv, EuclideanSpace.coe_proj]
        simpa [ce1E₀] using (EuclideanSpace.inner_single_left (𝕜 := ℝ) (0 : Fin 1) 1 v).symm
      have hph_eq : ∀ s : Icc (0 : ℝ) 2, ph s.1 = ce1E₀ := fun s ↦ by
        dsimp only [ph]
        rw [costateSol_eq_add_intervalIntegral ce2Cost (by norm_num : (0 : ℝ) ≤ 2)
          hA hAnorm s.1 s.2]
        have hint0 : (∫ r in s.1..2,
            (fderiv ℝ (fun z ↦ ce2Field z (uh r)) (xh r)).adjoint
              (costateSol ce2Field ce2Cost uh xh 0 2 r)) = 0 := by
          refine (intervalIntegral.integral_congr fun r _ ↦ ?_).trans
            intervalIntegral.integral_zero
          rw [ce2Field_fderiv, map_zero, zero_apply]
        rw [hint0, add_zero]; exact hpT_eq
      have hp_cont : ContinuousOn ph (Icc 0 2) :=
        continuousOn_costateSol ce2Field ce2Cost uh xh 0 2
      have hm_c1 : ∀ t ∈ Icc (0 : ℝ) 2, ContDiffOn ℝ 1 (mh t) (Metric.ball (x_traj t) 1) :=
        fun t _ ↦
          (contDiff_delayedField (by norm_num) hu_mem (fun v _ ↦ ce2Field_c1 v) h t).contDiffOn
      have hm_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {mh t x}) x_traj univ 0 2 :=
        hasBoundedVariationAlong_delayedField_xBar (by norm_num) hu_mem ce2Control_bv one_pos
          (fun _ _ x _ v _ v' _ ↦ by
            rw [ce2Field, ce2Field, ← sub_smul, norm_smul, Real.norm_eq_abs, norm_ce1E₀,
              mul_one, one_mul]) h
      have hDm_bv : HasBoundedVariationAlong
          (fun t x (_ : Unit) ↦ {fderiv ℝ (mh t) x}) x_traj univ 0 2 :=
        hasBoundedVariationAlong_fderiv_delayedField_xBar (by norm_num) hu_mem ce2Control_bv
          one_pos (fun _ _ x _ v _ v' _ ↦ by
            rw [ce2Field_fderiv, ce2Field_fderiv, sub_self, norm_zero]
            exact mul_nonneg zero_le_one (norm_nonneg _)) h
      have hfin_m := cumVarDelta_delayedField_xBar_lt_top (f := ce2Field) (xBar := x_traj)
        (δ := 1) (δ₀ := 1) (by norm_num) hu_mem ce2Control_bv le_rfl
        (fun _ _ x _ v _ v' _ ↦ by
          rw [ce2Field, ce2Field, ← sub_smul, norm_smul, Real.norm_eq_abs, norm_ce1E₀,
            mul_one, one_mul]) h
      let F_h : ℝ → EuclideanSpace ℝ (Fin 1) → Unit → Set (EuclideanSpace ℝ (Fin 1)) :=
        fun t x _ ↦ {mh t x}
      have hcont_x : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x ∈ Metric.closedBall (x_traj t) 1,
          ∀ x' ∈ Metric.closedBall (x_traj t) 1, ∀ a ∈ (univ : Set Unit),
          ∀ a' ∈ (univ : Set Unit), F_h t x a ⊆ F_h t x' a' +
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 * (dist x x' + dist a a')) := by
        intro t _ x _ x' _ a _ a' _ y hy
        rw [mem_singleton_iff.mp hy]
        refine ⟨mh t x', mem_singleton _, 0, Metric.mem_closedBall_self (by positivity), ?_⟩
        simp [mh, delayedField_apply, ce2Field]
      have hγ_lim : Tendsto (fun r : ℝ ↦ (1 : ℝ) * r) (𝓝[>] 0) (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_const_nhds.mul continuousWithinAt_id :
          Tendsto (fun r : ℝ ↦ (1 : ℝ) * r) (𝓝[>] 0) (𝓝 ((1 : ℝ) * 0)))
      have hjump_0 : ∀ a ∈ (univ : Set Unit),
          Metric.hausdorffEDist (F_h 0 (x_traj 0) a) (setLimRight F_h 2 0 (x_traj 0) a) = 0 :=
        fun _ _ ↦ by
          refine hausdorffEDist_setLimRight_eq_zero_of_tendsto hx_cont hfin_m
            ⟨le_rfl, (by norm_num : (0 : ℝ) < 2)⟩ (half_lt_self one_pos)
            (Metric.mem_closedBall_self (half_pos one_pos).le) (mem_univ ()) ?_
          have hfx : Tendsto (fun s ↦ ce2Field (x_traj 0) (uh s)) (𝓝[>] 0)
              (𝓝 (ce2Field (x_traj 0) (uh 0))) := by
            have heq : (fun s ↦ ce2Field (x_traj 0) (uh s)) =ᶠ[𝓝[>] 0]
                fun _ ↦ ce2Field (x_traj 0) (uh 0) := by
              refine eventually_nhdsWithin_of_eventually_nhds ?_
              filter_upwards [Iio_mem_nhds (one_div_pos.mpr hm_pos)] with s hs
              have hs0 : uh s = 0 := by
                dsimp only [uh]
                rw [delayedControl_eq_clamp ce2Control (by norm_num) h s,
                  max_eq_right (sub_nonpos.mpr hs.le), min_eq_left (by norm_num), ce2Control_zero]
              have h00 : uh 0 = 0 := by
                dsimp only [uh]
                rw [delayedControl_eq_clamp ce2Control (by norm_num) h 0,
                  max_eq_right (sub_nonpos.mpr hh_icc.1), min_eq_left (by norm_num),
                  ce2Control_zero]
              rw [hs0, h00]
            exact tendsto_const_nhds.congr' heq.symm
          simpa only [F_h, mh, delayedField_apply, Metric.hausdorffEDist_singleton,
            edist_self] using hfx.edist (tendsto_const_nhds (x := ce2Field (x_traj 0) (uh 0)))
      have h0_zero : evalVecMeasure μ {⟨0, left_mem_Icc.mpr (by norm_num)⟩} = 0 :=
        partialVarMeasure_singleton_eq_zero_of_tendsto_nhdsGT_left mh x_traj hx_cont one_pos hm_c1
          hm_bv hDm_bv (by norm_num)
          (tendsto_cumVar_nhdsGT_left_of_jump_zero isCompact_univ hx_cont (by norm_num) one_pos
            hfin_m hcont_x hγ_lim hjump_0)
      rw [integralVecMeasure_Ioc_eq_of_singleton_left (by norm_num : (0 : ℝ) ≤ 2) μ ph hp_cont
        ⟨‖ce1E₀‖, fun s ↦ by rw [hph_eq s]⟩ h0_zero]
      let g_const : C(Icc (0 : ℝ) 2, EuclideanSpace ℝ (Fin 1)) := ContinuousMap.const _ ce1E₀
      have hint_eq : integralVecMeasure μ (fun s ↦ ph s.1) = pairVecMeasure μ g_const := by
        rw [show (fun s : Icc (0 : ℝ) 2 ↦ ph s.1) = ⇑g_const from funext hph_eq,
          integralVecMeasure_continuous]
      have h02 : (0 : ℝ) < 2 := by norm_num
      let P : ℕ → IntervalPartition 0 2 :=
        fun j ↦ IntervalPartition.uniform h02 (j + 1) (Nat.succ_pos j)
      have hweak := tendsto_pairVecMeasure_partialVarMeasure mh x_traj hx_cont one_pos hm_c1
        hm_bv hDm_bv P (tendsto_mesh_uniform h02) (fun _ ↦ 0) (fun _ ↦ le_rfl)
        tendsto_const_nhds (fun j i ↦ x_traj ((P j).pts i.castSucc))
        (fun j i ↦ mem_trajectoryTube.mpr
          ⟨(P j).pts i.castSucc, ⟨le_rfl, ((P j).step_lt i).le⟩, by simp⟩) g_const
      have hconst_pair : ∀ j : ℕ, pairVecMeasure (discretePartialMeasure mh (P j)
          (fun i ↦ x_traj ((P j).pts i.castSucc))) g_const = 1 - 1 / (m : ℝ) := fun j ↦ by
        rw [pairVecMeasure_discretePartialMeasure]
        have hterm : ∀ i : Fin (P j).n,
            inner ℝ (mh ((P j).pts i.succ) (x_traj ((P j).pts i.castSucc)) -
              mh ((P j).pts i.castSucc) (x_traj ((P j).pts i.castSucc)))
              (g_const ⟨(P j).pts i.castSucc, (P j).pts_mem_Icc i.castSucc⟩) =
            uh ((P j).pts i.succ) - uh ((P j).pts i.castSucc) := fun i ↦ by
          dsimp only [mh, uh, g_const, ContinuousMap.const_apply]
          rw [delayedField_apply, delayedField_apply, ce2Field, ce2Field, ← sub_smul,
            inner_smul_left, inner_ce1E₀_self, mul_one, conj_trivial]
        simp_rw [hterm]
        rw [sum_pts_sub (P j) uh]
        have hu2 : uh 2 = 1 - 1 / (m : ℝ) := by
          dsimp only [uh]
          rw [delayedControl_eq_clamp ce2Control (by norm_num) h 2,
            max_eq_left (by linarith [hh_icc.2]), min_eq_left (by linarith [hh_icc.1])]
          exact ce2Control_at_inv_nat hm3
        have hu0 : uh 0 = 0 := by
          dsimp only [uh]
          rw [delayedControl_eq_clamp ce2Control (by norm_num) h 0,
            max_eq_right (by linarith [hh_icc.1]), min_eq_left (by norm_num), ce2Control_zero]
        rw [hu2, hu0, sub_zero]
      have hpair_eq : pairVecMeasure μ g_const = 1 - 1 / (m : ℝ) :=
        tendsto_nhds_unique hweak (by simp_rw [hconst_pair]; exact tendsto_const_nhds)
      rw [hint_eq, hpair_eq]
  have hμ_xh_val := hμ_int xh (continuousOn_stateSol ce2Field uh 0 2 0)
  have hμ_xBar_val := hμ_int (stateSol ce2Field ce2Control 0 2 0)
    (continuousOn_stateSol ce2Field ce2Control 0 2 0)
  refine ⟨m, hm3, hh_mem, hR, hL, hnot_diff, hμ_xh_val, hμ_xBar_val, ?_, ?_⟩
  · intro hL'
    rw [hμ_xh_val] at hL'
    exact hneq_deriv ((uniqueDiffWithinAt_Iic h).eq_deriv _ hL hL')
  · intro hL'
    rw [hμ_xBar_val] at hL'
    exact hneq_deriv ((uniqueDiffWithinAt_Iic h).eq_deriv _ hL hL')

/-- Counterexample showing that when `ū` is merely continuous at both endpoints `S` and `T` (not
locally constant near `S` and `T`), discontinuities of `ū` can accumulate at an endpoint and
clamping moves them into the boundary for arbitrarily small `h ≠ 0`, refuting Proposition
`\ref{5.1}`(c) (differentiability on a neighborhood of `0`) and Proposition `\ref{5.1}`(b) Eq.
`\eqref{sensitivity_2}` (both along `x̄` and along `x^h`) in every neighborhood of `0`. -/
theorem counterexample_prop5_1_clamping_nondiff :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let f : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ u ↦ u • e₀
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
    let uBar : ℝ → ℝ := fun t ↦ if 2 ≤ t then 1
      else if t ≤ 3 / 2 then 0 else 1 - 1 / ((Nat.ceil (1 / (2 - t)) : ℕ) : ℝ)
    let Ω : Set ℝ := Icc 0 1
    let xBar := stateSol f uBar 0 2 0
    (∀ t ∈ Icc (0 : ℝ) 2, uBar t ∈ Ω) ∧
    BoundedVariationOn uBar (Icc 0 2) ∧
    ContinuousWithinAt uBar (Icc 0 2) 0 ∧
    ContinuousWithinAt uBar (Icc 0 2) 2 ∧
    ContDiff ℝ 1 g ∧
    Continuous (Function.uncurry f) ∧
    (∀ v ∈ Ω, ContDiff ℝ 1 (fun x ↦ f x v)) ∧
    (∀ x, ∀ v ∈ Ω, ‖f x v‖ ≤ 1 * (1 + ‖x‖)) ∧
    (∀ x, ∀ v ∈ Ω, ‖fderiv ℝ (fun z ↦ f z v) x‖ ≤ 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 2,
      ∀ x ∈ Metric.closedBall (xBar t) 1,
      ∀ x' ∈ Metric.closedBall (xBar t) 1, ∀ v ∈ Ω,
      ‖f x v - f x' v - fderiv ℝ (fun z ↦ f z v) x' (x - x')‖ ≤ ‖x - x'‖ * ‖x - x'‖) ∧
    (∀ t ∈ Icc (0 : ℝ) 2,
      ∀ x ∈ Metric.closedBall (xBar t) 1, ∀ v ∈ Ω, ∀ v' ∈ Ω,
      ‖f x v - f x v'‖ + ‖fderiv ℝ (fun z ↦ f z v) x - fderiv ℝ (fun z ↦ f z v') x‖ ≤
        1 * ‖v - v'‖) ∧
    (∀ ε > 0, ∃ m : ℕ, 3 ≤ m ∧ (1 / (m : ℝ)) ∈ Ioo (-ε) ε ∧
      let h : ℝ := 1 / (m : ℝ)
      let uh := delayedControl uBar 0 2 h
      let xh := stateSol f uh 0 2 0
      let ph := costateSol f g uh xh 0 2
      let μh_xh := partialVarMeasure (delayedField f uBar 0 2 h) xh 0 2
      let μh_xBar := partialVarMeasure (delayedField f uBar 0 2 h) xBar 0 2
      HasDerivWithinAt (fun h' ↦ controlCost g f (delayedControl uBar 0 2 h') 0 2 0)
        (-(1 - 1 / (m : ℝ))) (Ici h) h ∧
      HasDerivWithinAt (fun h' ↦ controlCost g f (delayedControl uBar 0 2 h') 0 2 0)
        (-(1 - 1 / ((m : ℝ) + 1))) (Iic h) h ∧
      ¬ DifferentiableAt ℝ (fun h' ↦ controlCost g f (delayedControl uBar 0 2 h') 0 2 0) h ∧
      (- integralVecMeasure μh_xh ((Subtype.val ⁻¹' Ioc 0 2).indicator fun s ↦ ph s.1) =
        -(1 - 1 / (m : ℝ))) ∧
      (- integralVecMeasure μh_xBar ((Subtype.val ⁻¹' Ioc 0 2).indicator fun s ↦ ph s.1) =
        -(1 - 1 / (m : ℝ))) ∧
      ¬ HasDerivWithinAt (fun h' ↦ controlCost g f (delayedControl uBar 0 2 h') 0 2 0)
        (- integralVecMeasure μh_xh ((Subtype.val ⁻¹' Ioc 0 2).indicator fun s ↦ ph s.1))
        (Iic h) h ∧
      ¬ HasDerivWithinAt (fun h' ↦ controlCost g f (delayedControl uBar 0 2 h') 0 2 0)
        (- integralVecMeasure μh_xBar ((Subtype.val ⁻¹' Ioc 0 2).indicator fun s ↦ ph s.1))
        (Iic h) h) ∧
    ¬ ∃ hBar > 0, ∀ h ∈ Ioo (-hBar) hBar,
      DifferentiableAt ℝ (fun h' ↦ controlCost g f (delayedControl uBar 0 2 h') 0 2 0) h := by
  have hu_mem : ∀ t ∈ Icc (0 : ℝ) 2, ce2Control t ∈ Icc (0 : ℝ) 1 := fun t _ ↦ ce2Control_mem t
  have hg : ContDiff ℝ 1 ce2Cost := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hf_growth : ∀ x, ∀ v ∈ Icc (0 : ℝ) 1, ‖ce2Field x v‖ ≤ 1 * (1 + ‖x‖) := fun x v hv ↦ by
    rw [ce2Field, norm_smul, Real.norm_eq_abs, norm_ce1E₀, mul_one, one_mul, abs_of_nonneg hv.1]
    exact hv.2.trans (le_add_of_nonneg_right (norm_nonneg x))
  have hf_df : ∀ x, ∀ v ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ (fun z ↦ ce2Field z v) x‖ ≤ 1 := fun x v _ ↦ by
    rw [ce2Field_fderiv, norm_zero]; exact zero_le_one
  have hf_taylor : ∀ t ∈ Icc (0 : ℝ) 2,
      ∀ x ∈ Metric.closedBall (stateSol ce2Field ce2Control 0 2 0 t) 1,
      ∀ x' ∈ Metric.closedBall (stateSol ce2Field ce2Control 0 2 0 t) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      ‖ce2Field x v - ce2Field x' v - fderiv ℝ (fun z ↦ ce2Field z v) x' (x - x')‖ ≤
        ‖x - x'‖ * ‖x - x'‖ := fun _ _ x _ x' _ v _ ↦ by
    rw [ce2Field_fderiv, zero_apply, sub_zero, ce2Field, ce2Field, sub_self, norm_zero]
    positivity
  have hf_s3 : ∀ t ∈ Icc (0 : ℝ) 2,
      ∀ x ∈ Metric.closedBall (stateSol ce2Field ce2Control 0 2 0 t) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      ∀ v' ∈ Icc (0 : ℝ) 1,
      ‖ce2Field x v - ce2Field x v'‖ +
          ‖fderiv ℝ (fun z ↦ ce2Field z v) x - fderiv ℝ (fun z ↦ ce2Field z v') x‖ ≤
        1 * ‖v - v'‖ := fun _ _ x _ v _ v' _ ↦ by
    rw [ce2Field_fderiv, ce2Field_fderiv, sub_self, norm_zero, add_zero, ce2Field, ce2Field,
      ← sub_smul, norm_smul, Real.norm_eq_abs, norm_ce1E₀, mul_one, one_mul]
  refine ⟨hu_mem, ce2Control_bv, ce2Control_continuousAt_zero.continuousWithinAt,
    ce2Control_continuousAt_two.continuousWithinAt, hg, ce2Field_cont, fun v _ ↦ ce2Field_c1 v,
    hf_growth, hf_df, hf_taylor, hf_s3, ce2_hmain, ?_⟩
  rintro ⟨hBar, hhBar, hall⟩
  obtain ⟨m, _, hh_mem, _, _, hnot_diff, _⟩ := ce2_hmain hBar hhBar
  exact hnot_diff (hall (1 / (m : ℝ)) hh_mem)

end ClampingNonDiffCounterexample

end Papers.arxiv_1411_0155

end
