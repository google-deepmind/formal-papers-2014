module

public import PaperLib.Analysis.ODE.Caratheodory
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_1411_0155.PartialVariationEstimate

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Delayed Controls, State/Costate ODEs, Bounded Variation, and Adjoint Linearization

Formalizes the first half of Section 5 of R. B. Vinter, *Multifunctions of Bounded Variation*
(`arXiv:1411.0155v3`, `CC0 1.0`):

1. Clamped time-delayed (and advanced) controls `Papers.«arxiv-1411.0155».delayedControl`
   (`u^h`), outward shift semigroup identities (for same-sign shifts and for controls constant
   near the endpoints), preservation of `BoundedVariationOn` and `StronglyMeasurable`, and the
   quantitative $L^1$ shift bound in terms of total variation.
2. Delayed vector field `Papers.«arxiv-1411.0155».delayedField` (`m^h(t, x) = f(x, u^h(t))`),
   state trajectory `Papers.«arxiv-1411.0155».stateSol`, terminal cost functional
   `Papers.«arxiv-1411.0155».controlCost` (`J(u)`), $L^1$-Carathéodory-Lipschitz verification
   under hypothesis `(S2)`, measurable spatial Fréchet derivative along measurable controls, and
   backward adjoint costate trajectory `Papers.«arxiv-1411.0155».costateSol` (`p_h`) with uniform
   exponential bound.
3. Quantitative Filippov $L^\infty$ trajectory stability estimate
   `Papers.«arxiv-1411.0155».norm_stateSol_delayedControl_sub_le` and bounded variation along both
   the nominal trajectory `x̄` and perturbed trajectories `x^h` for `m^h` and `D_x m^h`.
4. Two-sided adjoint Taylor linearization `Papers.«arxiv-1411.0155».tendsto_adjoint_linearization`
   as `h → 0` (`h ≠ 0`), requiring no monotonicity on the spatial modulus `θ`.

All theorems are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1411.0155».delayedControl`, `delayedControl_eq_clamp`,
  `delayedControl_add_of_nonneg`, `delayedControl_add_of_nonpos`,
  `delayedControl_add_of_const_endpoints`, `eVariationOn_delayedControl_univ_le`,
  `boundedVariationOn_delayedControl_univ`, `stronglyMeasurable_delayedControl`,
  `integral_norm_delayedControl_sub_le`
- `Papers.«arxiv-1411.0155».delayedField`, `Papers.«arxiv-1411.0155».stateSol`,
  `Papers.«arxiv-1411.0155».controlCost`, `Papers.«arxiv-1411.0155».costateSol`,
  `isCaratheodoryLipschitzOn_of_s2`, `aestronglyMeasurable_fderiv_comp`, `norm_costateSol_le`
- `Papers.«arxiv-1411.0155».norm_stateSol_delayedControl_sub_le`,
  `cumVarDelta_delayedField_xBar_lt_top`, `hasBoundedVariationAlong_delayedField_xBar`,
  `cumVarDelta_fderiv_delayedField_xBar_lt_top`,
  `hasBoundedVariationAlong_fderiv_delayedField_xBar`,
  `exists_pos_hasBoundedVariationAlong_delayedField_stateSol`
- `Papers.«arxiv-1411.0155».tendsto_adjoint_linearization`,
  `tendsto_adjoint_linearization_delayedField`

## Source correspondence

- `main.tex` (Section 5, lines 1492–1743):
  - Eqs. (`\ref{cost}`), (`\ref{delay_control}`), (`\ref{adjoint}`), (`\ref{mfunction}`):
    `controlCost`, `delayedControl`, `costateSol`, `delayedField`, `stateSol`.
  - Eq. (`\ref{filippov}`) and Proposition (`\label{5.1}`)(a) (lines 1612–1613, 1677–1702):
    `integral_norm_delayedControl_sub_le`, `norm_stateSol_delayedControl_sub_le`,
    `hasBoundedVariationAlong_delayedField_xBar`,
    `hasBoundedVariationAlong_fderiv_delayedField_xBar`,
    `exists_pos_hasBoundedVariationAlong_delayedField_stateSol`.
  - Eqs. (`\ref{A1}`)–(`\ref{B1}`) (lines 1716–1743): `tendsto_adjoint_linearization`,
    `tendsto_adjoint_linearization_delayedField`.

-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_1411_0155

/-! ### 1. Clamped time-delayed controls, bounded variation, and $L^1$ shift estimate -/

section DelayedControl

/-- The time-delayed (or time-advanced) control `u^h(t)` clamped to `[S, T]`: equals `ū(S)` when
`t - h < S`, `ū(t - h)` when `S ≤ t - h ≤ T`, and `ū(T)` when `T < t - h`. -/
def delayedControl {U : Type*} (uBar : ℝ → U) (S T h t : ℝ) : U :=
  if t - h < S then uBar S else if t - h ≤ T then uBar (t - h) else uBar T

/-- Unapplied definitional equation for `delayedControl`. -/
theorem delayedControl_def {U : Type*} :
    @delayedControl U = fun uBar S T h t ↦
      if t - h < S then uBar S else if t - h ≤ T then uBar (t - h) else uBar T := by
  funext uBar S T h t; rw [delayedControl]

/-- Pointwise piecewise formula for `delayedControl`. -/
theorem delayedControl_apply {U : Type*} (uBar : ℝ → U) (S T h t : ℝ) :
    delayedControl uBar S T h t =
      if t - h < S then uBar S else if t - h ≤ T then uBar (t - h) else uBar T := by
  rw [delayedControl_def]

/-- Left-clamped evaluation of `delayedControl` when `t - h < S`. -/
@[simp]
theorem delayedControl_of_lt {U : Type*} (uBar : ℝ → U) {S T h t : ℝ} (hlt : t - h < S) :
    delayedControl uBar S T h t = uBar S := by
  rw [delayedControl_apply, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]

/-- Interior evaluation of `delayedControl` when `t - h ∈ Icc S T`. -/
@[simp]
theorem delayedControl_of_mem {U : Type*} (uBar : ℝ → U) {S T h t : ℝ} (hmem : t - h ∈ Icc S T) :
    delayedControl uBar S T h t = uBar (t - h) := by
  rw [delayedControl_apply, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hmem.1),
    ite_eq_left_iff.mpr fun hle ↦ absurd hmem.2 hle]

/-- Right-clamped evaluation of `delayedControl` when `S ≤ T` and `T < t - h`. -/
theorem delayedControl_of_gt {U : Type*} (uBar : ℝ → U) {S T h t : ℝ}
    (hST : S ≤ T) (hgt : T < t - h) :
    delayedControl uBar S T h t = uBar T := by
  rw [delayedControl_apply,
    ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr (hST.trans hgt.le)),
    ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hgt)]

/-- Zero-delay identity `u^0(t) = ū(t)` on `[S, T]`. -/
theorem delayedControl_zero_of_mem {U : Type*} (uBar : ℝ → U) {S T t : ℝ} (ht : t ∈ Icc S T) :
    delayedControl uBar S T 0 t = uBar t := by
  simpa only [sub_zero] using
    delayedControl_of_mem uBar (h := 0) (by simpa only [sub_zero] using ht)

/-- When `S ≤ T`, `delayedControl uBar S T h t` agrees with composing `uBar` with the monotone
projection `t ↦ min (max (t - h) S) T` onto `[S, T]`. -/
theorem delayedControl_eq_clamp {U : Type*} (uBar : ℝ → U) {S T : ℝ} (hST : S ≤ T) (h t : ℝ) :
    delayedControl uBar S T h t = uBar (min (max (t - h) S) T) := by
  rw [delayedControl_apply]; split_ifs with h1 h2
  · rw [max_eq_right h1.le, min_eq_left hST]
  · rw [max_eq_left (not_lt.mp h1), min_eq_left h2]
  · rw [max_eq_left (not_lt.mp h1), min_eq_right (not_le.mp h2).le]

/-- If `uBar` takes values in `Ω` on `[S, T]` and `S ≤ T`, then `delayedControl uBar S T h` takes
values in `Ω` everywhere on `ℝ`. -/
theorem delayedControl_mem {U : Type*} {uBar : ℝ → U} {Ω : Set U} {S T : ℝ}
    (hST : S ≤ T) (hu : ∀ t ∈ Icc S T, uBar t ∈ Ω) (h t : ℝ) :
    delayedControl uBar S T h t ∈ Ω := by
  rw [delayedControl_eq_clamp uBar hST h t]
  exact hu _ ⟨le_min (le_max_right _ _) hST, min_le_right _ _⟩

/-- Outward shift composition law on `[S, T]` for nonnegative delays `0 ≤ h` and `0 ≤ d`. -/
theorem delayedControl_add_of_nonneg {U : Type*} (uBar : ℝ → U) {S T h d : ℝ}
    (hST : S ≤ T) (hh : 0 ≤ h) (hd : 0 ≤ d) {t : ℝ} (ht : t ∈ Icc S T) :
    delayedControl (delayedControl uBar S T h) S T d t = delayedControl uBar S T (h + d) t := by
  rw [delayedControl_eq_clamp _ hST d t, delayedControl_eq_clamp uBar hST h _,
    delayedControl_eq_clamp uBar hST (h + d) t]; congr 1
  have h1 : min (max (t - d) S) T = max (t - d) S := min_eq_left (max_le (by linarith [ht.2]) hST)
  have h2 : min (max (t - (h + d)) S) T = max (t - (h + d)) S :=
    min_eq_left (max_le (by linarith [ht.2]) hST)
  have h3 : min (max (max (t - d) S - h) S) T = max (max (t - d) S - h) S :=
    min_eq_left (max_le (sub_le_iff_le_add.mpr (max_le (by linarith [ht.2]) (by linarith))) hST)
  rw [h1, h3, h2]
  by_cases htd : t - d ≤ S
  · rw [max_eq_right htd, max_eq_right (by linarith), max_eq_right (by linarith)]
  · rw [max_eq_left (not_le.mp htd).le, show t - d - h = t - (h + d) by ring]

/-- Outward shift composition law on `[S, T]` for nonpositive shifts `h ≤ 0` and `d ≤ 0`. -/
theorem delayedControl_add_of_nonpos {U : Type*} (uBar : ℝ → U) {S T h d : ℝ}
    (hST : S ≤ T) (hh : h ≤ 0) (hd : d ≤ 0) {t : ℝ} (ht : t ∈ Icc S T) :
    delayedControl (delayedControl uBar S T h) S T d t = delayedControl uBar S T (h + d) t := by
  rw [delayedControl_eq_clamp _ hST d t, delayedControl_eq_clamp uBar hST h _,
    delayedControl_eq_clamp uBar hST (h + d) t]; congr 1
  have h1 : max (t - d) S = t - d := max_eq_left (by linarith [ht.1])
  have h2 : max (t - (h + d)) S = t - (h + d) := max_eq_left (by linarith [ht.1])
  have h3 : max (min (t - d) T - h) S = min (t - d) T - h :=
    max_eq_left (by have := le_min (by linarith [ht.1] : S ≤ t - d) hST; linarith)
  rw [h1, h3, h2]
  by_cases htd : T ≤ t - d
  · rw [min_eq_right htd, min_eq_right (by linarith), min_eq_right (by linarith)]
  · rw [min_eq_left (not_le.mp htd).le, show t - d - h = t - (h + d) by ring]

/-- Two-sided shift composition law on all of `ℝ` when `uBar` is constant on `[S, S + h₀]` and on
`[T - h₀, T]` and `|h| ≤ h₀ / 2`, `|d| ≤ h₀ / 2`. -/
theorem delayedControl_add_of_const_endpoints {U : Type*} {uBar : ℝ → U} {S T h₀ h d : ℝ}
    (hST : S + 2 * h₀ ≤ T) (hS : ∀ s ∈ Icc S (S + h₀), uBar s = uBar S)
    (hT : ∀ s ∈ Icc (T - h₀) T, uBar s = uBar T)
    (hh : |h| ≤ h₀ / 2) (hd : |d| ≤ h₀ / 2) (t : ℝ) :
    delayedControl (delayedControl uBar S T h) S T d t = delayedControl uBar S T (h + d) t := by
  have hh' := abs_le.mp hh; have hd' := abs_le.mp hd; have hST' : S ≤ T := by linarith
  rw [delayedControl_eq_clamp _ hST' d t, delayedControl_eq_clamp uBar hST' h _,
    delayedControl_eq_clamp uBar hST' (h + d) t]
  by_cases hleft : t - d < S
  · rw [max_eq_right hleft.le, min_eq_left hST',
      hS _ ⟨le_min (le_max_right _ _) hST',
        (min_le_left _ _).trans (max_le (by linarith) (by linarith))⟩,
      hS _ ⟨le_min (le_max_right _ _) hST',
        (min_le_left _ _).trans (max_le (by linarith) (by linarith))⟩]
  · push Not at hleft; by_cases hright : t - d ≤ T
    · rw [max_eq_left hleft, min_eq_left hright, show t - d - h = t - (h + d) by ring]
    · push Not at hright; rw [max_eq_left hleft, min_eq_right hright.le,
        hT _ ⟨le_min ((le_max_left _ _).trans' (by linarith)) (by linarith), min_le_right _ _⟩,
        hT _ ⟨le_min ((le_max_left _ _).trans' (by linarith)) (by linarith), min_le_right _ _⟩]

/-- Clamped time shifts never increase total variation: the variation of `delayedControl uBar S T h`
on all of `ℝ` is bounded by the variation of `uBar` on `[S, T]`. -/
theorem eVariationOn_delayedControl_univ_le {U : Type*} [PseudoEMetricSpace U]
    (uBar : ℝ → U) {S T : ℝ} (hST : S ≤ T) (h : ℝ) :
    eVariationOn (delayedControl uBar S T h) univ ≤ eVariationOn uBar (Icc S T) := by
  rw [show delayedControl uBar S T h = uBar ∘ (fun t ↦ min (max (t - h) S) T) from
    funext fun t ↦ delayedControl_eq_clamp uBar hST h t]
  exact eVariationOn.comp_le_of_monotoneOn uBar _
    (fun _ _ _ _ hab ↦ min_le_min_right T (max_le_max_right S (sub_le_sub_right hab h)))
    (fun _ _ ↦ ⟨le_min (le_max_right _ _) hST, min_le_right _ _⟩)

/-- If `uBar` has bounded variation on `[S, T]` (`S ≤ T`), then `delayedControl uBar S T h` has
bounded variation on `univ`. -/
theorem boundedVariationOn_delayedControl_univ {U : Type*} [PseudoEMetricSpace U]
    {uBar : ℝ → U} {S T : ℝ} (hST : S ≤ T) (hu : BoundedVariationOn uBar (Icc S T)) (h : ℝ) :
    BoundedVariationOn (delayedControl uBar S T h) univ :=
  ne_top_of_le_ne_top hu (eVariationOn_delayedControl_univ_le uBar hST h)

/-- If `uBar` has bounded variation on `[S, T]` (`S ≤ T`), then `delayedControl uBar S T h` has
bounded variation on `[S, T]`. -/
theorem boundedVariationOn_delayedControl_Icc {U : Type*} [PseudoEMetricSpace U]
    {uBar : ℝ → U} {S T : ℝ} (hST : S ≤ T) (hu : BoundedVariationOn uBar (Icc S T)) (h : ℝ) :
    BoundedVariationOn (delayedControl uBar S T h) (Icc S T) :=
  (boundedVariationOn_delayedControl_univ hST hu h).mono (subset_univ _)

/-- Every delayed control formed from a function of bounded variation on `[S, T]` (`S ≤ T`) is
strongly measurable on `ℝ`. -/
theorem stronglyMeasurable_delayedControl {U : Type*} [PseudoEMetricSpace U]
    {uBar : ℝ → U} {S T : ℝ} (hST : S ≤ T) (hu : BoundedVariationOn uBar (Icc S T)) (h : ℝ) :
    StronglyMeasurable (delayedControl uBar S T h) :=
  (boundedVariationOn_delayedControl_univ hST hu h).stronglyMeasurable

private lemma integrableOn_norm_delayedControl_sub {U : Type*} [NormedAddCommGroup U]
    {uBar : ℝ → U} {S T : ℝ} (hST : S ≤ T) (hu : BoundedVariationOn uBar (Icc S T)) (h : ℝ) :
    IntegrableOn (fun t ↦ ‖delayedControl uBar S T h t - uBar t‖) (Icc S T) := by
  have hu_iv := hu.intervalIntegrable (μ := volume) (by rw [uIcc_of_le hST])
  have hd_iv := (boundedVariationOn_delayedControl_Icc hST hu h).intervalIntegrable
    (μ := volume) (by rw [uIcc_of_le hST])
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hST).mp (hd_iv.sub hu_iv).norm

/-- Quantitative $L^1$ shift bound on `[S, T]` for functions of bounded variation:
`∫_{[S, T]} ‖u^h(t) - ū(t)‖ dt ≤ V_{[S, T]}(ū) · |h|`. -/
theorem integral_norm_delayedControl_sub_le {U : Type*} [NormedAddCommGroup U]
    {uBar : ℝ → U} {S T : ℝ} (hST : S ≤ T) (hu : BoundedVariationOn uBar (Icc S T)) (h : ℝ) :
    ∫ t in Icc S T, ‖delayedControl uBar S T h t - uBar t‖ ≤
      (eVariationOn uBar (Icc S T)).toReal * |h| := by
  let V : ℝ → ℝ := fun t ↦ (eVariationOn uBar (Icc S t)).toReal
  have hfin : ∀ {t : ℝ}, t ∈ Icc S T → eVariationOn uBar (Icc S t) < ⊤ := fun ht ↦
    (eVariationOn.mono uBar (Icc_subset_Icc_right ht.2)).trans_lt hu.lt_top
  have hVS : V S = 0 := by simp [V, Icc_self]
  have hinc : ∀ {a b : ℝ}, a ∈ Icc S T → b ∈ Icc S T → a ≤ b →
      ‖uBar b - uBar a‖ ≤ V b - V a := fun {a b} ha hb hab ↦ by
    have hsplit : eVariationOn uBar (Icc S a) + eVariationOn uBar (Icc a b) =
        eVariationOn uBar (Icc S b) := by
      simpa only [univ_inter] using eVariationOn.Icc_add_Icc uBar (s := univ) ha.1 hab (mem_univ a)
    have hfab : eVariationOn uBar (Icc a b) < ⊤ := (le_add_self.trans hsplit.le).trans_lt (hfin hb)
    have hreal := congrArg ENNReal.toReal hsplit
    rw [ENNReal.toReal_add (hfin ha).ne hfab.ne] at hreal
    have hed : ‖uBar b - uBar a‖ ≤ (eVariationOn uBar (Icc a b)).toReal := by
      rw [← dist_eq_norm, dist_edist]
      exact ENNReal.toReal_mono hfab.ne
        (eVariationOn.edist_le uBar (right_mem_Icc.mpr hab) (left_mem_Icc.mpr hab))
    dsimp only [V]; linarith
  have hV_mono : MonotoneOn V (Icc S T) := fun a ha b hb hab ↦ by
    have := hinc ha hb hab; linarith [norm_nonneg (uBar b - uBar a)]
  have hV_int : IntegrableOn V (Icc S T) := hV_mono.integrableOn_isCompact isCompact_Icc
  have hdiff_iv : IntervalIntegrable (fun t ↦ ‖delayedControl uBar S T h t - uBar t‖) volume S T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hST).mpr
      (integrableOn_norm_delayedControl_sub hST hu h)
  have hVi : ∀ {a b : ℝ}, a ∈ Icc S T → b ∈ Icc S T → a ≤ b → IntervalIntegrable V volume a b :=
    fun ha hb hab ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hV_int.mono_set (Icc_subset_Icc ha.1 hb.2))
  rw [show (∫ t in Icc S T, ‖delayedControl uBar S T h t - uBar t‖) =
      ∫ t in S..T, ‖delayedControl uBar S T h t - uBar t‖ by
    rw [intervalIntegral.integral_of_le hST, ← integral_Icc_eq_integral_Ioc]]
  by_cases hh_big : T - S < |h|
  · calc (∫ t in S..T, ‖delayedControl uBar S T h t - uBar t‖)
      _ ≤ ∫ _ in S..T, V T := intervalIntegral.integral_mono_on hST hdiff_iv
          intervalIntegrable_const fun t ht ↦ by
            rw [delayedControl_eq_clamp uBar hST h t, ← dist_eq_norm]
            exact hu.dist_le ⟨le_min (le_max_right _ _) hST, min_le_right _ _⟩ ht
      _ = (T - S) * V T := by simp
      _ ≤ |h| * V T := mul_le_mul_of_nonneg_right hh_big.le ENNReal.toReal_nonneg
      _ = V T * |h| := mul_comm _ _
  · push Not at hh_big
    have hV_iv : IntervalIntegrable V volume S T := hVi ⟨le_rfl, hST⟩ ⟨hST, le_rfl⟩ hST
    rcases le_or_gt 0 h with hh0 | hh0
    · have hh_le : h ≤ T - S := by rwa [abs_of_nonneg hh0] at hh_big
      have hSh : S + h ∈ Icc S T := ⟨by linarith, by linarith⟩
      have hTh : T - h ∈ Icc S T := ⟨by linarith, by linarith⟩
      let W : ℝ → ℝ := fun t ↦ V (max (t - h) S)
      have hW_iv : IntervalIntegrable W volume S T :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hST).mpr
          ((MonotoneOn.integrableOn_isCompact isCompact_Icc) fun a ha b hb hab ↦
            hV_mono ⟨le_max_right _ _, max_le (by linarith [ha.2]) hST⟩
              ⟨le_max_right _ _, max_le (by linarith [hb.2]) hST⟩
              (max_le_max_right S (sub_le_sub_right hab h)))
      have hW_left : (∫ t in S..(S + h), W t) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun t ht ↦ by
          rw [uIcc_of_le hSh.1] at ht; change V (max (t - h) S) = 0
          rw [max_eq_right (by linarith [ht.2]), hVS], intervalIntegral.integral_zero]
      have hW_right : (∫ t in (S + h)..T, W t) = ∫ s in S..(T - h), V s := by
        rw [intervalIntegral.integral_congr (g := fun t ↦ V (t - h)) fun t ht ↦ by
          rw [uIcc_of_le hSh.2] at ht; change V (max (t - h) S) = V (t - h)
          rw [max_eq_left (by linarith [ht.1])]]
        simpa only [add_sub_cancel_right] using
          intervalIntegral.integral_comp_sub_right V h (a := S + h) (b := T)
      have hW_tot : (∫ t in S..T, W t) = ∫ s in S..(T - h), V s := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hW_iv.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hST ▸ hSh)))
          (hW_iv.mono_set (uIcc_subset_uIcc_right (uIcc_of_le hST ▸ hSh))),
          hW_left, zero_add, hW_right]
      have hV_split := intervalIntegral.integral_add_adjacent_intervals
        (hVi ⟨le_rfl, hST⟩ hTh hTh.1) (hVi hTh ⟨hST, le_rfl⟩ hTh.2)
      calc (∫ t in S..T, ‖delayedControl uBar S T h t - uBar t‖)
        _ ≤ ∫ t in S..T, (V t - W t) := intervalIntegral.integral_mono_on hST hdiff_iv
            (hV_iv.sub hW_iv) fun t ht ↦ by
              rw [delayedControl_eq_clamp uBar hST h t,
                min_eq_left (max_le (by linarith [ht.2]) hST), norm_sub_rev]
              exact hinc ⟨le_max_right _ _, max_le (by linarith [ht.2]) hST⟩ ht
                (max_le (by linarith) ht.1)
        _ = (∫ t in S..T, V t) - ∫ t in S..T, W t := intervalIntegral.integral_sub hV_iv hW_iv
        _ = ∫ s in (T - h)..T, V s := by rw [hW_tot, ← hV_split]; ring
        _ ≤ ∫ _ in (T - h)..T, V T := intervalIntegral.integral_mono_on hTh.2
            (hVi hTh ⟨hST, le_rfl⟩ hTh.2) intervalIntegrable_const
            fun s hs ↦ hV_mono ⟨hTh.1.trans hs.1, hs.2⟩ ⟨hST, le_rfl⟩ hs.2
        _ = V T * |h| := by simp [abs_of_nonneg hh0, mul_comm]
    · set d := -h
      have hd0 : 0 ≤ d := by linarith
      have hd_le : d ≤ T - S := by simpa [d, abs_of_neg hh0] using hh_big
      have hSd : S + d ∈ Icc S T := ⟨by linarith, by linarith⟩
      have hTd : T - d ∈ Icc S T := ⟨by linarith, by linarith⟩
      let W : ℝ → ℝ := fun t ↦ V (min (t + d) T)
      have hW_iv : IntervalIntegrable W volume S T :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hST).mpr
          ((MonotoneOn.integrableOn_isCompact isCompact_Icc) fun a ha b hb hab ↦
            hV_mono ⟨le_min (by linarith [ha.1]) hST, min_le_right _ _⟩
              ⟨le_min (by linarith [hb.1]) hST, min_le_right _ _⟩
              (min_le_min_right T (add_le_add_left hab d)))
      have hW_left : (∫ t in S..(T - d), W t) = ∫ s in (S + d)..T, V s := by
        rw [intervalIntegral.integral_congr (g := fun t ↦ V (t + d)) fun t ht ↦ by
          rw [uIcc_of_le hTd.1] at ht; change V (min (t + d) T) = V (t + d)
          rw [min_eq_left (by linarith [ht.2])]]
        simpa only [sub_add_cancel] using
          intervalIntegral.integral_comp_add_right V d (a := S) (b := T - d)
      have hW_right : (∫ t in (T - d)..T, W t) = d * V T := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ V T) fun t ht ↦ by
          rw [uIcc_of_le hTd.2] at ht; change V (min (t + d) T) = V T
          rw [min_eq_right (by linarith [ht.1])], intervalIntegral.integral_const, smul_eq_mul,
          sub_sub_cancel]
      have hW_tot : (∫ t in S..T, W t) = (∫ s in (S + d)..T, V s) + d * V T := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hW_iv.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hST ▸ hTd)))
          (hW_iv.mono_set (uIcc_subset_uIcc_right (uIcc_of_le hST ▸ hTd))),
          hW_left, hW_right]
      have hV_split := intervalIntegral.integral_add_adjacent_intervals
        (hVi ⟨le_rfl, hST⟩ hSd hSd.1) (hVi hSd ⟨hST, le_rfl⟩ hSd.2)
      have hV_nonneg : 0 ≤ ∫ s in S..(S + d), V s :=
        intervalIntegral.integral_nonneg hSd.1 fun _ _ ↦ ENNReal.toReal_nonneg
      calc (∫ t in S..T, ‖delayedControl uBar S T h t - uBar t‖)
        _ ≤ ∫ t in S..T, (W t - V t) := intervalIntegral.integral_mono_on hST hdiff_iv
            (hW_iv.sub hV_iv) fun t ht ↦ by
              rw [delayedControl_eq_clamp uBar hST h t,
                show t - h = t + d by simp [d, sub_eq_add_neg], max_eq_left (by linarith [ht.1])]
              exact hinc ht ⟨le_min (by linarith [ht.1]) hST, min_le_right _ _⟩
                (le_min (by linarith) ht.2)
        _ = (∫ t in S..T, W t) - ∫ t in S..T, V t := intervalIntegral.integral_sub hW_iv hV_iv
        _ = d * V T - ∫ s in S..(S + d), V s := by rw [hW_tot, ← hV_split]; ring
        _ ≤ d * V T := by linarith
        _ = V T * |h| := by simp [d, abs_of_neg hh0, mul_comm]

end DelayedControl

/-! ### 2. State trajectories, cost functional, delayed vector field, and costate ODE -/

section StateCostate

variable {U : Type*} {n : ℕ}

/-- Delayed time-dependent vector field `m^h(t, x) = f(x, u^h(t))`. -/
def delayedField (f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n))
    (uBar : ℝ → U) (S T h t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  f x (delayedControl uBar S T h t)

/-- Unapplied definitional equation for `delayedField`. -/
theorem delayedField_def :
    @delayedField U n = fun f uBar S T h t x ↦ f x (delayedControl uBar S T h t) := by
  funext f uBar S T h t x; rw [delayedField]

/-- Pointwise evaluation of `delayedField`. -/
@[simp]
theorem delayedField_apply (f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n))
    (uBar : ℝ → U) (S T h t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    delayedField f uBar S T h t x = f x (delayedControl uBar S T h t) := by
  rw [delayedField_def]

/-- Spatial Fréchet derivative of `delayedField f uBar S T h t`. -/
@[simp]
theorem fderiv_delayedField (f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n))
    (uBar : ℝ → U) (S T h t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (delayedField f uBar S T h t) x =
      fderiv ℝ (fun z ↦ f z (delayedControl uBar S T h t)) x := by
  rw [delayedField_def]

/-- Spatial `C¹` smoothness of `delayedField` when `f(·, u)` is `C¹` for all `u ∈ Ω`. -/
theorem contDiff_delayedField {f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)}
    {uBar : ℝ → U} {Ω : Set U} {S T : ℝ} (hST : S ≤ T) (hu_mem : ∀ t ∈ Icc S T, uBar t ∈ Ω)
    (hf_c1 : ∀ u ∈ Ω, ContDiff ℝ 1 (fun x ↦ f x u)) (h t : ℝ) :
    ContDiff ℝ 1 (delayedField f uBar S T h t) := by
  rw [show delayedField f uBar S T h t = fun x ↦ f x (delayedControl uBar S T h t) from
    funext fun x ↦ delayedField_apply f uBar S T h t x]
  exact hf_c1 _ (delayedControl_mem hST hu_mem h t)

/-- State trajectory `x(·; u, x₀)` solving `ẋ(t) = f(x(t), u(t))` on `[S, T]` with `x(S) = x₀`,
clamped continuously to `[S, T]` on `ℝ` when `(t, x) ↦ f(x, u(t))` is $L^1$-Carathéodory-Lipschitz
on `[S, T]`, and constant `x₀` otherwise. -/
def stateSol (f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n))
    (u : ℝ → U) (S T : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : ℝ → EuclideanSpace ℝ (Fin n) := by
  classical
  exact if hcara : ∃ k, ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x (u t)) S T k then
    fun t ↦ hcara.choose_spec.forwardSol x₀ (min (max t S) T)
  else fun _ ↦ x₀

/-- Unapplied definitional equation for `stateSol`. -/
theorem stateSol_def :
    @stateSol U n = fun f u S T x₀ ↦ (by
      classical
      exact if hcara : ∃ k, ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x (u t)) S T k then
        fun t ↦ hcara.choose_spec.forwardSol x₀ (min (max t S) T)
      else fun _ ↦ x₀) := by
  funext f u S T x₀; rw [stateSol]

private lemma stateSol_of_not_cara {f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → U} {S T : ℝ} (hnc : ¬ ∃ k, ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x (u t)) S T k)
    (x₀ : EuclideanSpace ℝ (Fin n)) : stateSol f u S T x₀ = fun _ ↦ x₀ := by
  classical
  rw [stateSol_def]; dsimp only; split_ifs; rfl

/-- Uniqueness-independent characterization of `stateSol`: for any Carathéodory-Lipschitz weight
`k` of `(t, x) ↦ f(x, u(t))` on `[S, T]`, `stateSol` equals `hf.forwardSol x₀` clamped to
`[S, T]`. -/
theorem stateSol_eq_forwardSol_clamp {f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → U} {S T : ℝ} {k : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x (u t)) S T k)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    stateSol f u S T x₀ t = hf.forwardSol x₀ (min (max t S) T) := by
  classical
  have hfn : stateSol f u S T x₀ =
      if hcara : ∃ k', ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x (u t)) S T k' then
        fun s ↦ hcara.choose_spec.forwardSol x₀ (min (max s S) T)
      else fun _ ↦ x₀ := by rw [stateSol_def]
  rw [hfn]; split_ifs with hcara
  · exact hf.eqOn_forwardSol_of_eq_add_intervalIntegral
      (hcara.choose_spec.continuousOn_forwardSol x₀)
      (hcara.choose_spec.forwardSol_eq_add_intervalIntegral x₀)
      ⟨le_min (le_max_right _ _) hf.le, min_le_right _ _⟩
  · exact (hcara ⟨k, hf⟩).elim

/-- On `[S, T]`, `stateSol f u S T x₀` agrees with `hf.forwardSol x₀`. -/
theorem eqOn_stateSol_forwardSol {f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → U} {S T : ℝ} {k : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x (u t)) S T k)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    EqOn (stateSol f u S T x₀) (hf.forwardSol x₀) (Icc S T) := fun t ht ↦ by
  rw [stateSol_eq_forwardSol_clamp hf x₀ t, max_eq_left ht.1, min_eq_left ht.2]

/-- Initial condition `stateSol f u S T x₀ S = x₀`. -/
@[simp]
theorem stateSol_initial (f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n))
    (u : ℝ → U) (S T : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    stateSol f u S T x₀ S = x₀ := by
  by_cases hex : ∃ k, ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x (u t)) S T k
  · obtain ⟨k, hf⟩ := hex
    rw [stateSol_eq_forwardSol_clamp hf x₀ S, max_self, min_eq_left hf.le, hf.forwardSol_initial]
  · rw [stateSol_of_not_cara hex]

/-- Continuity of `stateSol f u S T x₀` on `[S, T]`. -/
theorem continuousOn_stateSol (f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n))
    (u : ℝ → U) (S T : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (stateSol f u S T x₀) (Icc S T) := by
  by_cases hex : ∃ k, ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x (u t)) S T k
  · exact (hex.choose_spec.continuousOn_forwardSol x₀).congr
      (eqOn_stateSol_forwardSol hex.choose_spec x₀)
  · rw [stateSol_of_not_cara hex]; exact continuousOn_const

/-- Integral equation satisfied by `stateSol` on `[S, T]`. -/
theorem stateSol_eq_add_intervalIntegral
    {f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)} {u : ℝ → U} {S T : ℝ} {k : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x (u t)) S T k)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ t ∈ Icc S T, stateSol f u S T x₀ t =
      x₀ + ∫ s in S..t, f (stateSol f u S T x₀ s) (u s) := by
  intro t ht; have heq := eqOn_stateSol_forwardSol hf x₀
  rw [heq ht, hf.forwardSol_eq_add_intervalIntegral x₀ t ht]; congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs; rw [heq ⟨hs.1, hs.2.trans ht.2⟩]

/-- Absolute continuity of `stateSol` on `[S, T]`. -/
theorem absolutelyContinuousOnInterval_stateSol
    {f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)} {u : ℝ → U} {S T : ℝ} {k : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x (u t)) S T k)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    AbsolutelyContinuousOnInterval (stateSol f u S T x₀) S T :=
  (hf.absolutelyContinuousOnInterval_forwardSol x₀).congr
    (by rw [uIcc_of_le hf.le]; exact (eqOn_stateSol_forwardSol hf x₀).symm)

/-- Almost-everywhere differential equation satisfied by `stateSol` on `[S, T]`. -/
theorem ae_hasDerivAt_stateSol
    {f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)} {u : ℝ → U} {S T : ℝ} {k : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x (u t)) S T k)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ t ∂volume.restrict (Icc S T),
      HasDerivAt (stateSol f u S T x₀) (f (stateSol f u S T x₀ t) (u t)) t :=
  ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hf.le
    (hf.integrableOn_comp (continuousOn_stateSol f u S T x₀))).mpr fun t ht ↦ by
      rw [stateSol_initial]; exact stateSol_eq_add_intervalIntegral hf x₀ t ht).2

private lemma isCaratheodoryLipschitzOn_congr_Icc
    {f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)}
    {u₁ u₂ : ℝ → U} {S T : ℝ} {k : ℝ → ℝ} (hu : EqOn u₁ u₂ (Icc S T))
    (hf : ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x (u₁ t)) S T k) :
    ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x (u₂ t)) S T k := by
  refine ⟨hf.le, hf.integrableOn_bound, hf.ae_nonneg, fun x ↦ ?_, ?_, ?_⟩
  · exact (hf.aestronglyMeasurable x).congr
      (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ by dsimp only; rw [hu ht])
  · exact hf.integrableOn_zero.congr_fun (fun t ht ↦ by dsimp only; rw [hu ht]) measurableSet_Icc
  · filter_upwards [hf.ae_lipschitz, ae_restrict_mem measurableSet_Icc] with t hlip ht x y
    simpa only [hu ht] using hlip x y

/-- Controls agreeing on `[S, T]` generate identical `stateSol` trajectories on all of `ℝ`. -/
theorem stateSol_congr_Icc (f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n))
    {u₁ u₂ : ℝ → U} {S T : ℝ} (hu : EqOn u₁ u₂ (Icc S T)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    stateSol f u₁ S T x₀ = stateSol f u₂ S T x₀ := by
  by_cases hex₁ : ∃ k, ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x (u₁ t)) S T k
  · obtain ⟨k, hf₁⟩ := hex₁
    have hf₂ := isCaratheodoryLipschitzOn_congr_Icc hu hf₁
    funext t
    rw [stateSol_eq_forwardSol_clamp hf₁ x₀ t, stateSol_eq_forwardSol_clamp hf₂ x₀ t]
    refine (hf₂.eqOn_forwardSol_of_eq_add_intervalIntegral (hf₁.continuousOn_forwardSol x₀) ?_)
      ⟨le_min (le_max_right _ _) hf₁.le, min_le_right _ _⟩
    intro r hr; rw [hf₁.forwardSol_eq_add_intervalIntegral x₀ r hr]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hr.1] at hs; rw [hu ⟨hs.1, hs.2.trans hr.2⟩]
  · have hex₂ : ¬ ∃ k, ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x (u₂ t)) S T k :=
      fun ⟨k, hf₂⟩ ↦ hex₁ ⟨k, isCaratheodoryLipschitzOn_congr_Icc hu.symm hf₂⟩
    rw [stateSol_of_not_cara hex₁, stateSol_of_not_cara hex₂]

/-- Zero-delay identity for `stateSol`. -/
@[simp]
theorem stateSol_delayedControl_zero (f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n))
    (uBar : ℝ → U) (S T : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    stateSol f (delayedControl uBar S T 0) S T x₀ = stateSol f uBar S T x₀ :=
  stateSol_congr_Icc f (fun _ ht ↦ delayedControl_zero_of_mem uBar ht) x₀

/-- Terminal cost functional `J(u) = g(x(T; u, x₀))`. -/
def controlCost (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n))
    (u : ℝ → U) (S T : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  g (stateSol f u S T x₀ T)

/-- Unapplied definitional equation for `controlCost`. -/
theorem controlCost_def :
    @controlCost U n = fun g f u S T x₀ ↦ g (stateSol f u S T x₀ T) := by
  funext g f u S T x₀; rw [controlCost]

/-- Evaluation formula for `controlCost`. -/
@[simp]
theorem controlCost_apply (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n))
    (u : ℝ → U) (S T : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    controlCost g f u S T x₀ = g (stateSol f u S T x₀ T) := by
  rw [controlCost_def]

/-- Zero-delay identity for `controlCost`. -/
theorem controlCost_delayedControl_zero (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n))
    (uBar : ℝ → U) (S T : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    controlCost g f (delayedControl uBar S T 0) S T x₀ = controlCost g f uBar S T x₀ := by
  simp

/-- Under hypothesis `(S2)`, for any a.e. strongly measurable `Ω`-valued control `u` on `[S, T]`,
the controlled vector field `(t, x) ↦ f(x, u(t))` is $L^1$-Carathéodory-Lipschitz on `[S, T]`
with constant Lipschitz weight `K`. -/
theorem isCaratheodoryLipschitzOn_of_s2 [TopologicalSpace U]
    {f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → U} {Ω : Set U} {S T c K : ℝ} (hST : S ≤ T)
    (hu_mem : ∀ t ∈ Icc S T, u t ∈ Ω)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc S T)))
    (hf_cont : Continuous (Function.uncurry f))
    (hf_c1 : ∀ v ∈ Ω, ContDiff ℝ 1 (fun x ↦ f x v))
    (hf_growth : ∀ x, ∀ v ∈ Ω, ‖f x v‖ ≤ c * (1 + ‖x‖))
    (hf_df_bdd : ∀ x, ∀ v ∈ Ω, ‖fderiv ℝ (fun z ↦ f z v) x‖ ≤ K) :
    ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x (u t)) S T (fun _ ↦ K) := by
  have hK_nn : 0 ≤ K := (norm_nonneg _).trans (hf_df_bdd 0 (u S) (hu_mem S ⟨le_rfl, hST⟩))
  have hmeas : ∀ x, AEStronglyMeasurable (fun t ↦ f x (u t)) (volume.restrict (Icc S T)) :=
    fun x ↦ (hf_cont.comp (continuous_const.prodMk continuous_id)).comp_aestronglyMeasurable hu_meas
  refine ⟨hST, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Filter.Eventually.of_forall fun _ ↦ hK_nn, hmeas, ?_, ?_⟩
  · refine (integrableOn_const (C := c) (hs := measure_Icc_lt_top.ne)).mono' (hmeas 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simpa using hf_growth 0 (u t) (hu_mem t ht)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht x y
    have hdiff := (hf_c1 (u t) (hu_mem t ht)).differentiable one_ne_zero
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff z)
      (fun z _ ↦ hf_df_bdd z (u t) (hu_mem t ht)) convex_univ (mem_univ y) (mem_univ x)

private lemma clm_eq_sum_single (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    L = ∑ i : Fin n,
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i ∘L
        (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap).smulRight
        (L (EuclideanSpace.single i 1)) := by
  ext z j
  have hz : z = ∑ i : Fin n, z i • EuclideanSpace.single i (1 : ℝ) := by
    ext k; simp [EuclideanSpace.single, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hz, map_sum]
  simp [ContinuousLinearMap.smulRight_apply]

/-- If `f` is jointly continuous, `f(·, v)` is `C¹` for each `v ∈ Ω`, `u` is a.e. strongly
measurable with values in `Ω` on `[S, T]`, and `x` is continuous on `[S, T]`, then
`t ↦ fderiv ℝ (fun z ↦ f z (u t)) (x t)` is a.e. strongly measurable on `[S, T]`. -/
theorem aestronglyMeasurable_fderiv_comp [TopologicalSpace U]
    {f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → U} {Ω : Set U} {x : ℝ → EuclideanSpace ℝ (Fin n)} {S T : ℝ}
    (hu_mem : ∀ t ∈ Icc S T, u t ∈ Ω)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc S T)))
    (hx_cont : ContinuousOn x (Icc S T))
    (hf_cont : Continuous (Function.uncurry f))
    (hf_c1 : ∀ v ∈ Ω, ContDiff ℝ 1 (fun z ↦ f z v)) :
    AEStronglyMeasurable (fun t ↦ fderiv ℝ (fun z ↦ f z (u t)) (x t))
      (volume.restrict (Icc S T)) := by
  let μ := volume.restrict (Icc S T)
  have hx_meas : AEStronglyMeasurable x μ := hx_cont.aestronglyMeasurable measurableSet_Icc
  have hdir : ∀ v : EuclideanSpace ℝ (Fin n),
      AEStronglyMeasurable (fun t ↦ fderiv ℝ (fun z ↦ f z (u t)) (x t) v) μ := fun v ↦ by
    let q : ℕ → ℝ → EuclideanSpace ℝ (Fin n) := fun k t ↦
      ((k : ℝ) + 1) • (f (x t + ((k : ℝ) + 1)⁻¹ • v) (u t) - f (x t) (u t))
    have hq_meas : ∀ k, AEStronglyMeasurable (q k) μ := fun k ↦
      ((hf_cont.comp_aestronglyMeasurable₂ (hx_meas.add_const _) hu_meas).sub
        (hf_cont.comp_aestronglyMeasurable₂ hx_meas hu_meas)).const_smul ((k : ℝ) + 1)
    have hq_tend : ∀ᵐ t ∂μ, Tendsto (fun k ↦ q k t) atTop
        (𝓝 (fderiv ℝ (fun z ↦ f z (u t)) (x t) v)) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have hfd := ((hf_c1 (u t) (hu_mem t ht)).differentiable one_ne_zero (x t)).hasFDerivAt
      have hfd0 : HasFDerivAt (fun z ↦ f z (u t))
          (fderiv ℝ (fun z ↦ f z (u t)) (x t)) (x t + (0 : ℝ) • v) := by simpa using hfd
      have hline : HasDerivAt (fun r : ℝ ↦ x t + r • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (x t)
      have hslope := hasDerivAt_iff_tendsto_slope_zero.mp (hfd0.comp_hasDerivAt (0 : ℝ) hline)
      have hr : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun k ↦ one_div _)
          (Filter.Eventually.of_forall fun k ↦ inv_ne_zero (by positivity))
      exact (hslope.comp hr).congr fun k ↦ by
        dsimp only [Function.comp_apply, q]; rw [inv_inv, zero_add, zero_smul, add_zero]
    exact aestronglyMeasurable_of_tendsto_ae atTop hq_meas hq_tend
  rw [show (fun t ↦ fderiv ℝ (fun z ↦ f z (u t)) (x t)) = fun t ↦ ∑ i : Fin n,
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i ∘L
        (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap).smulRight
        (fderiv ℝ (fun z ↦ f z (u t)) (x t) (EuclideanSpace.single i 1)) from
    funext fun _ ↦ clm_eq_sum_single _]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
    (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i ∘L
        (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap)).continuous
      |>.comp_aestronglyMeasurable (hdir (EuclideanSpace.single i 1))

/-- Integrability of `t ↦ ‖fderiv ℝ (fun z ↦ f z (u t)) (x t)‖` on `[S, T]` under `(S2)`. -/
theorem integrableOn_norm_fderiv_comp [TopologicalSpace U]
    {f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → U} {Ω : Set U} {x : ℝ → EuclideanSpace ℝ (Fin n)} {S T K : ℝ}
    (hu_mem : ∀ t ∈ Icc S T, u t ∈ Ω)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc S T)))
    (hx_cont : ContinuousOn x (Icc S T))
    (hf_cont : Continuous (Function.uncurry f))
    (hf_c1 : ∀ v ∈ Ω, ContDiff ℝ 1 (fun z ↦ f z v))
    (hf_df_bdd : ∀ z, ∀ v ∈ Ω, ‖fderiv ℝ (fun w ↦ f w v) z‖ ≤ K) :
    IntegrableOn (fun t ↦ ‖fderiv ℝ (fun z ↦ f z (u t)) (x t)‖) (Icc S T) := by
  refine (integrableOn_const (C := K) (hs := measure_Icc_lt_top.ne)).mono'
    (aestronglyMeasurable_fderiv_comp hu_mem hu_meas hx_cont hf_cont hf_c1).norm ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hf_df_bdd (x t) (u t) (hu_mem t ht)

/-- Backward adjoint costate trajectory `p(·)` solving `-ṗ(t) = (D_x f(x(t), u(t)))^* p(t)` on
`[S, T]` with terminal condition `p(T) = ∇g(x(T))`, clamped continuously to `[S, T]` on `ℝ`. -/
def costateSol (f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (u : ℝ → U) (x : ℝ → EuclideanSpace ℝ (Fin n)) (S T : ℝ) :
    ℝ → EuclideanSpace ℝ (Fin n) := by
  classical
  exact if hadj : S ≤ T ∧ AEStronglyMeasurable (fun t ↦ fderiv ℝ (fun z ↦ f z (u t)) (x t))
      (volume.restrict (Icc S T)) ∧
      IntegrableOn (fun t ↦ ‖fderiv ℝ (fun z ↦ f z (u t)) (x t)‖) (Icc S T) then
    fun t ↦ (ODE.isCaratheodoryLipschitzOn_neg_adjoint hadj.1 hadj.2.1 hadj.2.2
      integrableOn_zero).backwardSol
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ g (x T)))
      (min (max t S) T)
  else fun _ ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ g (x T))

/-- Unapplied definitional equation for `costateSol`. -/
theorem costateSol_def :
    @costateSol U n = fun f g u x S T ↦ (by
      classical
      exact if hadj : S ≤ T ∧ AEStronglyMeasurable (fun t ↦ fderiv ℝ (fun z ↦ f z (u t)) (x t))
          (volume.restrict (Icc S T)) ∧
          IntegrableOn (fun t ↦ ‖fderiv ℝ (fun z ↦ f z (u t)) (x t)‖) (Icc S T) then
        fun t ↦ (ODE.isCaratheodoryLipschitzOn_neg_adjoint hadj.1 hadj.2.1 hadj.2.2
          integrableOn_zero).backwardSol
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ g (x T)))
          (min (max t S) T)
      else fun _ ↦
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ g (x T))) := by
  funext f g u x S T; rw [costateSol]

private lemma costateSol_eq_clamp_backwardSol
    {f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    {u : ℝ → U} {x : ℝ → EuclideanSpace ℝ (Fin n)} {S T : ℝ} (hST : S ≤ T)
    (hA : AEStronglyMeasurable (fun t ↦ fderiv ℝ (fun z ↦ f z (u t)) (x t))
      (volume.restrict (Icc S T)))
    (hAnorm : IntegrableOn (fun t ↦ ‖fderiv ℝ (fun z ↦ f z (u t)) (x t)‖) (Icc S T)) (t : ℝ) :
    costateSol f g u x S T t =
      (ODE.isCaratheodoryLipschitzOn_neg_adjoint hST hA hAnorm integrableOn_zero).backwardSol
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ g (x T)))
        (min (max t S) T) := by
  classical
  have hfn : costateSol f g u x S T = fun s ↦
      (ODE.isCaratheodoryLipschitzOn_neg_adjoint hST hA hAnorm integrableOn_zero).backwardSol
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ g (x T)))
        (min (max s S) T) := by
    rw [costateSol_def]; dsimp only; split_ifs with h
    · rfl
    · exact (h ⟨hST, hA, hAnorm⟩).elim
  exact congrFun hfn t

private lemma costateSol_of_not_adj
    {f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    {u : ℝ → U} {x : ℝ → EuclideanSpace ℝ (Fin n)} {S T : ℝ}
    (hnadj : ¬ (S ≤ T ∧ AEStronglyMeasurable (fun t ↦ fderiv ℝ (fun z ↦ f z (u t)) (x t))
      (volume.restrict (Icc S T)) ∧
      IntegrableOn (fun t ↦ ‖fderiv ℝ (fun z ↦ f z (u t)) (x t)‖) (Icc S T))) :
    costateSol f g u x S T =
      fun _ ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ g (x T)) := by
  classical
  rw [costateSol_def]; dsimp only; split_ifs; rfl

private lemma costateSol_terminal_eq
    (f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℝ → U) (x : ℝ → EuclideanSpace ℝ (Fin n)) (S T : ℝ) :
    costateSol f g u x S T T =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ g (x T)) := by
  by_cases hadj : S ≤ T ∧
      AEStronglyMeasurable (fun t ↦ fderiv ℝ (fun z ↦ f z (u t)) (x t))
        (volume.restrict (Icc S T)) ∧
      IntegrableOn (fun t ↦ ‖fderiv ℝ (fun z ↦ f z (u t)) (x t)‖) (Icc S T)
  · rw [costateSol_eq_clamp_backwardSol g hadj.1 hadj.2.1 hadj.2.2 T, max_eq_left hadj.1,
      min_self, ODE.IsCaratheodoryLipschitzOn.backwardSol_terminal]
  · rw [costateSol_of_not_adj g hadj]

/-- Terminal Riesz duality identity `⟪p(T), v⟫ = Dg(x(T)) v`. -/
@[simp]
theorem costateSol_terminal (f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℝ → U) (x : ℝ → EuclideanSpace ℝ (Fin n)) (S T : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (costateSol f g u x S T T) v = fderiv ℝ g (x T) v := by
  rw [costateSol_terminal_eq, InnerProductSpace.toDual_symm_apply]

/-- Continuity of `costateSol` on `[S, T]`. -/
theorem continuousOn_costateSol (f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℝ → U) (x : ℝ → EuclideanSpace ℝ (Fin n)) (S T : ℝ) :
    ContinuousOn (costateSol f g u x S T) (Icc S T) := by
  by_cases hadj : S ≤ T ∧
      AEStronglyMeasurable (fun t ↦ fderiv ℝ (fun z ↦ f z (u t)) (x t))
        (volume.restrict (Icc S T)) ∧
      IntegrableOn (fun t ↦ ‖fderiv ℝ (fun z ↦ f z (u t)) (x t)‖) (Icc S T)
  · refine ((ODE.isCaratheodoryLipschitzOn_neg_adjoint hadj.1 hadj.2.1 hadj.2.2
      integrableOn_zero).continuousOn_backwardSol
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ g (x T)))).congr
      fun t ht ↦ ?_
    rw [costateSol_eq_clamp_backwardSol g hadj.1 hadj.2.1 hadj.2.2 t, max_eq_left ht.1,
      min_eq_left ht.2]
  · rw [costateSol_of_not_adj g hadj]; exact continuousOn_const

/-- Backward integral equation satisfied by `costateSol` on `[S, T]`. -/
theorem costateSol_eq_add_intervalIntegral
    {f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)}
    (g : EuclideanSpace ℝ (Fin n) → ℝ)
    {u : ℝ → U} {x : ℝ → EuclideanSpace ℝ (Fin n)} {S T : ℝ} (hST : S ≤ T)
    (hA : AEStronglyMeasurable (fun t ↦ fderiv ℝ (fun z ↦ f z (u t)) (x t))
      (volume.restrict (Icc S T)))
    (hAnorm : IntegrableOn (fun t ↦ ‖fderiv ℝ (fun z ↦ f z (u t)) (x t)‖) (Icc S T)) :
    ∀ t ∈ Icc S T, costateSol f g u x S T t =
      costateSol f g u x S T T +
        ∫ s in t..T, (fderiv ℝ (fun z ↦ f z (u s)) (x s)).adjoint (costateSol f g u x S T s) := by
  let hf := ODE.isCaratheodoryLipschitzOn_neg_adjoint hST hA hAnorm integrableOn_zero
  let pT := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ g (x T))
  have heq : EqOn (costateSol f g u x S T) (hf.backwardSol pT) (Icc S T) := fun t ht ↦ by
    rw [costateSol_eq_clamp_backwardSol g hST hA hAnorm t, max_eq_left ht.1, min_eq_left ht.2]
  intro t ht
  rw [heq ht, costateSol_terminal_eq, hf.backwardSol_eq_sub_intervalIntegral pT t ht]
  have hint : (∫ s in t..T, (-(fderiv ℝ (fun z ↦ f z (u s)) (x s)).adjoint
      (hf.backwardSol pT s) - 0)) =
      -∫ s in t..T, (fderiv ℝ (fun z ↦ f z (u s)) (x s)).adjoint (costateSol f g u x S T s) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.2] at hs; rw [← heq ⟨ht.1.trans hs.1, hs.2⟩, sub_zero]
  rw [hint, sub_neg_eq_add]

/-- Absolute continuity of `costateSol` on `[S, T]`. -/
theorem absolutelyContinuousOnInterval_costateSol
    {f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)}
    (g : EuclideanSpace ℝ (Fin n) → ℝ)
    {u : ℝ → U} {x : ℝ → EuclideanSpace ℝ (Fin n)} {S T : ℝ} (hST : S ≤ T)
    (hA : AEStronglyMeasurable (fun t ↦ fderiv ℝ (fun z ↦ f z (u t)) (x t))
      (volume.restrict (Icc S T)))
    (hAnorm : IntegrableOn (fun t ↦ ‖fderiv ℝ (fun z ↦ f z (u t)) (x t)‖) (Icc S T)) :
    AbsolutelyContinuousOnInterval (costateSol f g u x S T) S T := by
  refine ((ODE.isCaratheodoryLipschitzOn_neg_adjoint hST hA hAnorm
    integrableOn_zero).absolutelyContinuousOnInterval_backwardSol
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ g (x T)))).congr ?_
  rw [uIcc_of_le hST]; intro t ht
  rw [costateSol_eq_clamp_backwardSol g hST hA hAnorm t, max_eq_left ht.1, min_eq_left ht.2]

/-- Almost-everywhere differential equation satisfied by `costateSol` on `[S, T]`. -/
theorem ae_hasDerivAt_costateSol
    {f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)}
    (g : EuclideanSpace ℝ (Fin n) → ℝ)
    {u : ℝ → U} {x : ℝ → EuclideanSpace ℝ (Fin n)} {S T : ℝ} (hST : S ≤ T)
    (hA : AEStronglyMeasurable (fun t ↦ fderiv ℝ (fun z ↦ f z (u t)) (x t))
      (volume.restrict (Icc S T)))
    (hAnorm : IntegrableOn (fun t ↦ ‖fderiv ℝ (fun z ↦ f z (u t)) (x t)‖) (Icc S T)) :
    ∀ᵐ t ∂volume.restrict (Icc S T), HasDerivAt (costateSol f g u x S T)
      (-(fderiv ℝ (fun z ↦ f z (u t)) (x t)).adjoint (costateSol f g u x S T t)) t := by
  have hf := ODE.isCaratheodoryLipschitzOn_neg_adjoint hST hA hAnorm integrableOn_zero
  have hg_int : IntegrableOn
      (fun t ↦ -(fderiv ℝ (fun z ↦ f z (u t)) (x t)).adjoint (costateSol f g u x S T t))
      (Icc S T) := by
    simpa only [sub_zero] using hf.integrableOn_comp (continuousOn_costateSol f g u x S T)
  exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
    hST hg_int).mpr fun t ht ↦ by
      rw [costateSol_eq_add_intervalIntegral g hST hA hAnorm t ht, intervalIntegral.integral_neg,
        sub_neg_eq_add]).2

/-- Uniform exponential bound on `costateSol` across `[S, T]` when `‖D_x f(x(t), u(t))‖ ≤ K`. -/
theorem norm_costateSol_le [TopologicalSpace U]
    {f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)}
    (g : EuclideanSpace ℝ (Fin n) → ℝ)
    {u : ℝ → U} {Ω : Set U} {x : ℝ → EuclideanSpace ℝ (Fin n)} {S T K : ℝ} (hST : S ≤ T)
    (hu_mem : ∀ t ∈ Icc S T, u t ∈ Ω)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc S T)))
    (hx_cont : ContinuousOn x (Icc S T))
    (hf_cont : Continuous (Function.uncurry f))
    (hf_c1 : ∀ v ∈ Ω, ContDiff ℝ 1 (fun z ↦ f z v))
    (hf_df_bdd : ∀ z, ∀ v ∈ Ω, ‖fderiv ℝ (fun w ↦ f w v) z‖ ≤ K) :
    ∀ t ∈ Icc S T, ‖costateSol f g u x S T t‖ ≤
      ‖fderiv ℝ g (x T)‖ * Real.exp (K * (T - S)) := by
  have hA := aestronglyMeasurable_fderiv_comp hu_mem hu_meas hx_cont hf_cont hf_c1
  have hAnorm := integrableOn_norm_fderiv_comp hu_mem hu_meas hx_cont hf_cont hf_c1 hf_df_bdd
  have hK_nn : 0 ≤ K := (norm_nonneg _).trans (hf_df_bdd 0 (u S) (hu_mem S ⟨le_rfl, hST⟩))
  have hp_cont := continuousOn_costateSol f g u x S T
  have hpT_norm : ‖costateSol f g u x S T T‖ = ‖fderiv ℝ g (x T)‖ := by
    rw [costateSol_terminal_eq, LinearIsometryEquiv.norm_map]
  have hle : ∀ t ∈ Icc S T, ‖costateSol f g u x S T t‖ ≤
      ‖fderiv ℝ g (x T)‖ + ∫ s in t..T, K * ‖costateSol f g u x S T s‖ := by
    intro t ht
    rw [costateSol_eq_add_intervalIntegral g hST hA hAnorm t ht, ← hpT_norm]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    have hdom : IntervalIntegrable (fun s ↦ K * ‖costateSol f g u x S T s‖) volume t T :=
      (hp_cont.norm.mono (Icc_subset_Icc_left ht.1)).const_mul K
        |>.intervalIntegrable_of_Icc ht.2
    refine intervalIntegral.norm_integral_le_of_norm_le ht.2 ?_ hdom
    filter_upwards with s hs
    have hs_mem : s ∈ Icc S T := ⟨ht.1.trans hs.1.le, hs.2⟩
    calc ‖(fderiv ℝ (fun z ↦ f z (u s)) (x s)).adjoint (costateSol f g u x S T s)‖
      _ ≤ ‖(fderiv ℝ (fun z ↦ f z (u s)) (x s)).adjoint‖ * ‖costateSol f g u x S T s‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (fun z ↦ f z (u s)) (x s)‖ * ‖costateSol f g u x S T s‖ := by
          rw [LinearIsometryEquiv.norm_map]
      _ ≤ K * ‖costateSol f g u x S T s‖ := mul_le_mul_of_nonneg_right
          (hf_df_bdd (x s) (u s) (hu_mem s hs_mem)) (norm_nonneg _)
  intro t ht
  refine (ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right hp_cont.norm
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (Filter.Eventually.of_forall fun _ ↦ hK_nn) hle t ht).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
  rw [intervalIntegral.integral_const, smul_eq_mul]; nlinarith [ht.1]

/-- Controls and trajectories agreeing on `[S, T]` (`S ≤ T`) generate identical `costateSol`
functions on all of `ℝ`. -/
theorem costateSol_congr_Icc (f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → ℝ)
    {u₁ u₂ : ℝ → U} {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)} {S T : ℝ} (hST : S ≤ T)
    (hu : EqOn u₁ u₂ (Icc S T)) (hx : EqOn x₁ x₂ (Icc S T)) :
    costateSol f g u₁ x₁ S T = costateSol f g u₂ x₂ S T := by
  let A₁ := fun t ↦ fderiv ℝ (fun z ↦ f z (u₁ t)) (x₁ t)
  let A₂ := fun t ↦ fderiv ℝ (fun z ↦ f z (u₂ t)) (x₂ t)
  have hA_eq : EqOn A₁ A₂ (Icc S T) := fun t ht ↦ by dsimp only [A₁, A₂]; rw [hu ht, hx ht]
  have hxT : x₁ T = x₂ T := hx ⟨hST, le_rfl⟩
  by_cases hadj₁ : S ≤ T ∧ AEStronglyMeasurable A₁ (volume.restrict (Icc S T)) ∧
      IntegrableOn (fun t ↦ ‖A₁ t‖) (Icc S T)
  · have hadj₂ : S ≤ T ∧ AEStronglyMeasurable A₂ (volume.restrict (Icc S T)) ∧
        IntegrableOn (fun t ↦ ‖A₂ t‖) (Icc S T) :=
      ⟨hST, hadj₁.2.1.congr (ae_restrict_of_forall_mem measurableSet_Icc hA_eq),
        hadj₁.2.2.congr_fun (fun t ht ↦ congrArg norm (hA_eq ht)) measurableSet_Icc⟩
    let hf₁ := ODE.isCaratheodoryLipschitzOn_neg_adjoint hadj₁.1 hadj₁.2.1 hadj₁.2.2
      integrableOn_zero
    let hf₂ := ODE.isCaratheodoryLipschitzOn_neg_adjoint hadj₂.1 hadj₂.2.1 hadj₂.2.2
      integrableOn_zero
    let pT := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ g (x₂ T))
    funext t
    rw [costateSol_eq_clamp_backwardSol g hadj₁.1 hadj₁.2.1 hadj₁.2.2 t,
      costateSol_eq_clamp_backwardSol g hadj₂.1 hadj₂.2.1 hadj₂.2.2 t, hxT]
    refine (hf₂.eqOn_backwardSol_of_eq_sub_intervalIntegral (hf₁.continuousOn_backwardSol pT) ?_)
      ⟨le_min (le_max_right _ _) hST, min_le_right _ _⟩
    intro r hr; rw [hf₁.backwardSol_eq_sub_intervalIntegral pT r hr]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hr.2] at hs
    change -(A₁ s).adjoint (hf₁.backwardSol pT s) - 0 = -(A₂ s).adjoint (hf₁.backwardSol pT s) - 0
    rw [hA_eq ⟨hr.1.trans hs.1, hs.2⟩]
  · have hadj₂ : ¬ (S ≤ T ∧ AEStronglyMeasurable A₂ (volume.restrict (Icc S T)) ∧
        IntegrableOn (fun t ↦ ‖A₂ t‖) (Icc S T)) := fun h2 ↦
      hadj₁ ⟨hST, h2.2.1.congr (ae_restrict_of_forall_mem measurableSet_Icc hA_eq.symm),
        h2.2.2.congr_fun (fun t ht ↦ congrArg norm (hA_eq.symm ht)) measurableSet_Icc⟩
    rw [costateSol_of_not_adj g hadj₁, costateSol_of_not_adj g hadj₂, hxT]

/-- Zero-delay identity for `costateSol`. -/
@[simp]
theorem costateSol_delayedControl_zero (f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (uBar : ℝ → U) (x : ℝ → EuclideanSpace ℝ (Fin n))
    {S T : ℝ} (hST : S ≤ T) :
    costateSol f g (delayedControl uBar S T 0) x S T = costateSol f g uBar x S T :=
  costateSol_congr_Icc f g hST (fun _ ht ↦ delayedControl_zero_of_mem uBar ht) (fun _ _ ↦ rfl)

end StateCostate

/-! ### 3. Filippov $L^\infty$ trajectory stability and bounded variation of $m^h$, $D_x m^h$ -/

section FilippovAndBV

private lemma aestronglyMeasurable_of_bv_Icc {U : Type*} [PseudoEMetricSpace U]
    {uBar : ℝ → U} {S T : ℝ} (hST : S ≤ T) (hu_bv : BoundedVariationOn uBar (Icc S T)) :
    AEStronglyMeasurable uBar (volume.restrict (Icc S T)) :=
  (stronglyMeasurable_delayedControl hST hu_bv 0).aestronglyMeasurable.congr
    (ae_restrict_of_forall_mem measurableSet_Icc fun _ ht ↦ delayedControl_zero_of_mem uBar ht)

variable {U : Type*} [NormedAddCommGroup U] {n : ℕ}

/-- Quantitative Filippov $L^\infty$ trajectory perturbation bound for delayed controls:
`‖x^h(t) - x̄(t)‖ ≤ k₁ · V_{[S, T]}(ū) · exp(K (T - S)) · |h|` for all `t ∈ [S, T]`. -/
theorem norm_stateSol_delayedControl_sub_le
    {f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)}
    {uBar : ℝ → U} {Ω : Set U} {S T c K k₁ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} (hST : S ≤ T)
    (hu_mem : ∀ t ∈ Icc S T, uBar t ∈ Ω) (hu_bv : BoundedVariationOn uBar (Icc S T))
    (hf_cont : Continuous (Function.uncurry f)) (hf_c1 : ∀ v ∈ Ω, ContDiff ℝ 1 (fun x ↦ f x v))
    (hf_growth : ∀ x, ∀ v ∈ Ω, ‖f x v‖ ≤ c * (1 + ‖x‖))
    (hf_df_bdd : ∀ x, ∀ v ∈ Ω, ‖fderiv ℝ (fun z ↦ f z v) x‖ ≤ K)
    (hf_lip_u : ∀ t ∈ Icc S T, ∀ v ∈ Ω, ∀ v' ∈ Ω,
      ‖f (stateSol f uBar S T x₀ t) v - f (stateSol f uBar S T x₀ t) v'‖ ≤ k₁ * ‖v - v'‖)
    (h : ℝ) {t : ℝ} (ht : t ∈ Icc S T) :
    ‖stateSol f (delayedControl uBar S T h) S T x₀ t - stateSol f uBar S T x₀ t‖ ≤
      k₁ * (eVariationOn uBar (Icc S T)).toReal * Real.exp (K * (T - S)) * |h| := by
  by_cases hconst : ∀ s ∈ Icc S T, uBar s = uBar S
  · have heq : EqOn (delayedControl uBar S T h) uBar (Icc S T) := fun s hs ↦ by
      rw [delayedControl_eq_clamp uBar hST h s,
        hconst _ ⟨le_min (le_max_right _ _) hST, min_le_right _ _⟩, (hconst s hs).symm]
    have hvar : eVariationOn uBar (Icc S T) = 0 :=
      eVariationOn.constant_on fun y₁ ⟨s₁, hs₁, hy₁⟩ y₂ ⟨s₂, hs₂, hy₂⟩ ↦
        hy₁ ▸ hy₂ ▸ (hconst s₁ hs₁).trans (hconst s₂ hs₂).symm
    rw [stateSol_congr_Icc f heq x₀, sub_self, norm_zero, hvar]; simp
  · push Not at hconst; obtain ⟨s₀, hs₀, hne₀⟩ := hconst
    have hk₁_nn : 0 ≤ k₁ := nonneg_of_mul_nonneg_left
      ((norm_nonneg _).trans (hf_lip_u S ⟨le_rfl, hST⟩ (uBar s₀) (hu_mem s₀ hs₀)
        (uBar S) (hu_mem S ⟨le_rfl, hST⟩))) (norm_sub_pos_iff.mpr hne₀)
    have hK_nn : 0 ≤ K := (norm_nonneg _).trans (hf_df_bdd 0 (uBar S) (hu_mem S ⟨le_rfl, hST⟩))
    let uh := delayedControl uBar S T h
    have huh_mem : ∀ s ∈ Icc S T, uh s ∈ Ω := fun s _ ↦ delayedControl_mem hST hu_mem h s
    have hf₁ := isCaratheodoryLipschitzOn_of_s2 hST huh_mem
      (stronglyMeasurable_delayedControl hST hu_bv h).aestronglyMeasurable
      hf_cont hf_c1 hf_growth hf_df_bdd
    have hf₂ := isCaratheodoryLipschitzOn_of_s2 hST hu_mem
      (aestronglyMeasurable_of_bv_Icc hST hu_bv) hf_cont hf_c1 hf_growth hf_df_bdd
    let xBar := stateSol f uBar S T x₀
    let xh := stateSol f uh S T x₀
    have hdiff_int : IntegrableOn (fun s ↦ ‖f (xBar s) (uh s) - f (xBar s) (uBar s)‖)
        (Icc S T) := ((hf₁.integrableOn_comp (continuousOn_stateSol f uBar S T x₀)).sub
          (hf₂.integrableOn_comp (continuousOn_stateSol f uBar S T x₀))).norm
    have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral (f₂ := fun s z ↦ f z (uBar s)) hf₁
      (continuousOn_stateSol f uh S T x₀) (continuousOn_stateSol f uBar S T x₀)
      (hf₂.integrableOn_comp (continuousOn_stateSol f uBar S T x₀))
      (fun r hr ↦ by rw [stateSol_initial]; exact stateSol_eq_add_intervalIntegral hf₁ x₀ r hr)
      (fun r hr ↦ by rw [stateSol_initial]; exact stateSol_eq_add_intervalIntegral hf₂ x₀ r hr)
      t ht
    have hinit : ‖xh S - xBar S‖ = 0 := by simp [xh, xBar]
    rw [hinit, zero_add] at hgr
    have hint_le : (∫ s in S..t, ‖f (xBar s) (uh s) - f (xBar s) (uBar s)‖) ≤
        k₁ * ((eVariationOn uBar (Icc S T)).toReal * |h|) := by
      have hm1 := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hST).mpr hdiff_int)
      have hm2 : (∫ s in S..T, ‖f (xBar s) (uh s) - f (xBar s) (uBar s)‖) =
          ∫ s in Icc S T, ‖f (xBar s) (uh s) - f (xBar s) (uBar s)‖ := by
        rw [intervalIntegral.integral_of_le hST, ← integral_Icc_eq_integral_Ioc]
      have hm3 := setIntegral_mono_on hdiff_int
        ((integrableOn_norm_delayedControl_sub hST hu_bv h).const_mul k₁) measurableSet_Icc
        fun s hs ↦ hf_lip_u s hs (uh s) (huh_mem s hs) (uBar s) (hu_mem s hs)
      rw [integral_const_mul] at hm3
      exact (hm1.trans (hm2.le.trans hm3)).trans
        (mul_le_mul_of_nonneg_left (integral_norm_delayedControl_sub_le hST hu_bv h) hk₁_nn)
    have hexp_le : Real.exp (∫ s in S..t, K) ≤ Real.exp (K * (T - S)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      exact Real.exp_le_exp.mpr (by nlinarith [ht.2])
    exact hgr.trans ((mul_le_mul hint_le hexp_le (Real.exp_nonneg _)
      (mul_nonneg hk₁_nn (mul_nonneg ENNReal.toReal_nonneg (abs_nonneg h)))).trans_eq (by ring))

private lemma cumVarEpsDelta_delayed_le {V : Type*} [NormedAddCommGroup V]
    (Φ : EuclideanSpace ℝ (Fin n) → U → V) (y : ℝ → EuclideanSpace ℝ (Fin n))
    {uBar : ℝ → U} {Ω : Set U} {S T δ₀ ε k₁ : ℝ} (hST : S ≤ T)
    (hu_mem : ∀ t ∈ Icc S T, uBar t ∈ Ω)
    (hΦ : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (y t) δ₀, ∀ v ∈ Ω, ∀ v' ∈ Ω,
      ‖Φ x v - Φ x v'‖ ≤ k₁ * ‖v - v'‖) (h : ℝ) :
    cumVarEpsDelta (fun t x (_ : Unit) ↦ {Φ x (delayedControl uBar S T h t)}) y univ S δ₀ ε T ≤
      ENNReal.ofReal (max k₁ 0) * eVariationOn uBar (Icc S T) := by
  let uh := delayedControl uBar S T h
  have huh_mem : ∀ t, uh t ∈ Ω := delayedControl_mem hST hu_mem h
  rcases hST.eq_or_lt with rfl | hlt
  · simp
  · rw [cumVarEpsDelta_eq_iSup_of_lt _ _ _ hlt]; refine iSup₂_le fun P _ ↦ ?_; rw [partVarSum_def]
    let τ : ℕ → ℝ := fun j ↦ if hj : j < P.n + 1 then P.pts ⟨j, hj⟩ else T
    have hτ_mono : Monotone τ := fun a b hab ↦ by
      dsimp only [τ]; split_ifs with ha hb hb
      · exact P.monotone (Fin.mk_le_mk.mpr hab)
      · exact (P.pts_mem_Icc ⟨a, ha⟩).2
      · omega
      · exact le_rfl
    have hterm : ∀ i : Fin P.n,
        (⨆ x ∈ trajectoryTube y (P.pts i.castSucc) (P.pts i.succ) δ₀,
          ⨆ _ ∈ (univ : Set Unit),
            Metric.hausdorffEDist {Φ x (uh (P.pts i.succ))} {Φ x (uh (P.pts i.castSucc))}) ≤
          ENNReal.ofReal (max k₁ 0) * edist (uh (τ (i.1 + 1))) (uh (τ i.1)) := fun i ↦ by
      have h1 : τ (i.1 + 1) = P.pts i.succ := by
        dsimp only [τ]; split_ifs with hj
        · rfl
        · exact (hj (Nat.add_lt_add_right i.isLt 1)).elim
      have h0 : τ i.1 = P.pts i.castSucc := by
        dsimp only [τ]; split_ifs with hj
        · rfl
        · exact (hj (Nat.lt_succ_of_lt i.isLt)).elim
      rw [h1, h0]; refine iSup₂_le fun x hx ↦ iSup₂_le fun _ _ ↦ ?_
      obtain ⟨s, hs, hxs⟩ := mem_trajectoryTube.mp hx
      have hs_Icc : s ∈ Icc S T :=
        ⟨(P.pts_mem_Icc i.castSucc).1.trans hs.1, hs.2.trans (P.pts_mem_Icc i.succ).2⟩
      rw [Metric.hausdorffEDist_singleton, edist_dist, dist_eq_norm, edist_dist, dist_eq_norm,
        ← ENNReal.ofReal_mul (le_max_right k₁ 0)]
      refine ENNReal.ofReal_le_ofReal ((hΦ s hs_Icc x hxs _ (huh_mem _) _ (huh_mem _)).trans ?_)
      exact mul_le_mul_of_nonneg_right (le_max_left k₁ 0) (norm_nonneg _)
    calc ∑ i : Fin P.n,
          ⨆ x ∈ trajectoryTube y (P.pts i.castSucc) (P.pts i.succ) δ₀,
            ⨆ _ ∈ (univ : Set Unit),
              Metric.hausdorffEDist {Φ x (uh (P.pts i.succ))} {Φ x (uh (P.pts i.castSucc))}
      _ ≤ ∑ i : Fin P.n, ENNReal.ofReal (max k₁ 0) * edist (uh (τ (i.1 + 1))) (uh (τ i.1)) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = ENNReal.ofReal (max k₁ 0) *
            ∑ j ∈ Finset.range P.n, edist (uh (τ (j + 1))) (uh (τ j)) := by
          rw [← Finset.mul_sum,
            Fin.sum_univ_eq_sum_range (fun j ↦ edist (uh (τ (j + 1))) (uh (τ j))) P.n]
      _ ≤ ENNReal.ofReal (max k₁ 0) * eVariationOn uh univ := by
          gcongr; exact eVariationOn.sum_le hτ_mono fun _ ↦ mem_univ _
      _ ≤ ENNReal.ofReal (max k₁ 0) * eVariationOn uBar (Icc S T) := by
          gcongr; exact eVariationOn_delayedControl_univ_le uBar hST h

/-- Finiteness of the `δ₀`-perturbed cumulative variation of `delayedField` along `x̄` for any
`δ₀ ≤ δ` and any shift `h : ℝ`. -/
theorem cumVarDelta_delayedField_xBar_lt_top
    {f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)}
    {xBar : ℝ → EuclideanSpace ℝ (Fin n)} {uBar : ℝ → U} {Ω : Set U} {S T δ δ₀ k₁ : ℝ}
    (hST : S ≤ T) (hu_mem : ∀ t ∈ Icc S T, uBar t ∈ Ω)
    (hu_bv : BoundedVariationOn uBar (Icc S T)) (hδ₀ : δ₀ ≤ δ)
    (hf_lip : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δ, ∀ v ∈ Ω, ∀ v' ∈ Ω,
      ‖f x v - f x v'‖ ≤ k₁ * ‖v - v'‖)
    (h : ℝ) :
    cumVarDelta (fun t x (_ : Unit) ↦ {delayedField f uBar S T h t x}) xBar univ S δ₀ T < ⊤ := by
  refine (cumVarDelta_le_cumVarEpsDelta _ xBar univ S δ₀ one_pos T).trans_lt ?_
  refine (cumVarEpsDelta_delayed_le f xBar hST hu_mem
    (fun t ht x hx ↦ hf_lip t ht x (Metric.closedBall_subset_closedBall hδ₀ hx)) h).trans_lt ?_
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu_bv.lt_top

/-- Bounded variation of `delayedField f uBar S T h` along `x̄` for every shift `h : ℝ`. -/
theorem hasBoundedVariationAlong_delayedField_xBar
    {f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)}
    {xBar : ℝ → EuclideanSpace ℝ (Fin n)} {uBar : ℝ → U} {Ω : Set U} {S T δ k₁ : ℝ}
    (hST : S ≤ T) (hu_mem : ∀ t ∈ Icc S T, uBar t ∈ Ω)
    (hu_bv : BoundedVariationOn uBar (Icc S T)) (hδ : 0 < δ)
    (hf_lip : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δ, ∀ v ∈ Ω, ∀ v' ∈ Ω,
      ‖f x v - f x v'‖ ≤ k₁ * ‖v - v'‖)
    (h : ℝ) :
    HasBoundedVariationAlong
      (fun t x (_ : Unit) ↦ {delayedField f uBar S T h t x}) xBar univ S T := by
  rw [hasBoundedVariationAlong_iff]
  exact (cumVar_le_cumVarDelta _ xBar univ S hδ T).trans_lt
    (cumVarDelta_delayedField_xBar_lt_top hST hu_mem hu_bv le_rfl hf_lip h)

/-- Finiteness of the `δ₀`-perturbed cumulative variation of `D_x (delayedField)` along `x̄` for
any `δ₀ ≤ δ` and any shift `h : ℝ`. -/
theorem cumVarDelta_fderiv_delayedField_xBar_lt_top
    {f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)}
    {xBar : ℝ → EuclideanSpace ℝ (Fin n)} {uBar : ℝ → U} {Ω : Set U} {S T δ δ₀ k₁ : ℝ}
    (hST : S ≤ T) (hu_mem : ∀ t ∈ Icc S T, uBar t ∈ Ω)
    (hu_bv : BoundedVariationOn uBar (Icc S T)) (hδ₀ : δ₀ ≤ δ)
    (hdf_lip : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δ, ∀ v ∈ Ω, ∀ v' ∈ Ω,
      ‖fderiv ℝ (fun z ↦ f z v) x - fderiv ℝ (fun z ↦ f z v') x‖ ≤ k₁ * ‖v - v'‖)
    (h : ℝ) :
    cumVarDelta (fun t x (_ : Unit) ↦ {fderiv ℝ (delayedField f uBar S T h t) x})
      xBar univ S δ₀ T < ⊤ := by
  have heq : (fun t x (_ : Unit) ↦
      ({fderiv ℝ (delayedField f uBar S T h t) x} :
        Set (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))) =
      fun t x (_ : Unit) ↦ {fderiv ℝ (fun z ↦ f z (delayedControl uBar S T h t)) x} := by
    funext t x _; simp
  rw [heq]
  refine (cumVarDelta_le_cumVarEpsDelta _ xBar univ S δ₀ one_pos T).trans_lt ?_
  refine (cumVarEpsDelta_delayed_le (fun x v ↦ fderiv ℝ (fun z ↦ f z v) x) xBar hST hu_mem
    (fun t ht x hx ↦ hdf_lip t ht x (Metric.closedBall_subset_closedBall hδ₀ hx)) h).trans_lt ?_
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu_bv.lt_top

/-- Bounded variation of `D_x (delayedField f uBar S T h)` along `x̄` for every shift `h : ℝ`. -/
theorem hasBoundedVariationAlong_fderiv_delayedField_xBar
    {f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)}
    {xBar : ℝ → EuclideanSpace ℝ (Fin n)} {uBar : ℝ → U} {Ω : Set U} {S T δ k₁ : ℝ}
    (hST : S ≤ T) (hu_mem : ∀ t ∈ Icc S T, uBar t ∈ Ω)
    (hu_bv : BoundedVariationOn uBar (Icc S T)) (hδ : 0 < δ)
    (hdf_lip : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δ, ∀ v ∈ Ω, ∀ v' ∈ Ω,
      ‖fderiv ℝ (fun z ↦ f z v) x - fderiv ℝ (fun z ↦ f z v') x‖ ≤ k₁ * ‖v - v'‖)
    (h : ℝ) :
    HasBoundedVariationAlong
      (fun t x (_ : Unit) ↦ {fderiv ℝ (delayedField f uBar S T h t) x}) xBar univ S T := by
  rw [hasBoundedVariationAlong_iff]
  exact (cumVar_le_cumVarDelta _ xBar univ S hδ T).trans_lt
    (cumVarDelta_fderiv_delayedField_xBar_lt_top hST hu_mem hu_bv le_rfl hdf_lip h)

/-- Existence of a positive shift threshold `hBar > 0` such that for every `h ∈ [-hBar, hBar]`,
the perturbed trajectory `x^h` stays within distance `δ / 2` of `x̄` on `[S, T]`, and both `m^h`
and `D_x m^h` have finite `(δ / 2)`-perturbed cumulative variation and bounded variation along
`x^h`. -/
theorem exists_pos_hasBoundedVariationAlong_delayedField_stateSol
    {f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)}
    {uBar : ℝ → U} {Ω : Set U} {S T c K δ k₁ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} (hST : S ≤ T)
    (hu_mem : ∀ t ∈ Icc S T, uBar t ∈ Ω) (hu_bv : BoundedVariationOn uBar (Icc S T))
    (hf_cont : Continuous (Function.uncurry f)) (hf_c1 : ∀ v ∈ Ω, ContDiff ℝ 1 (fun x ↦ f x v))
    (hf_growth : ∀ x, ∀ v ∈ Ω, ‖f x v‖ ≤ c * (1 + ‖x‖))
    (hf_df_bdd : ∀ x, ∀ v ∈ Ω, ‖fderiv ℝ (fun z ↦ f z v) x‖ ≤ K) (hδ : 0 < δ)
    (hf_s3 : ∀ t ∈ Icc S T,
      ∀ x ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ, ∀ v ∈ Ω, ∀ v' ∈ Ω,
      ‖f x v - f x v'‖ + ‖fderiv ℝ (fun z ↦ f z v) x - fderiv ℝ (fun z ↦ f z v') x‖ ≤
        k₁ * ‖v - v'‖) :
    ∃ hBar > 0, ∀ h ∈ Icc (-hBar) hBar,
      (∀ t ∈ Icc S T, stateSol f (delayedControl uBar S T h) S T x₀ t ∈
        Metric.closedBall (stateSol f uBar S T x₀ t) (δ / 2)) ∧
      cumVarDelta (fun t x (_ : Unit) ↦ {delayedField f uBar S T h t x})
        (stateSol f (delayedControl uBar S T h) S T x₀) univ S (δ / 2) T < ⊤ ∧
      HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {delayedField f uBar S T h t x})
        (stateSol f (delayedControl uBar S T h) S T x₀) univ S T ∧
      cumVarDelta (fun t x (_ : Unit) ↦ {fderiv ℝ (delayedField f uBar S T h t) x})
        (stateSol f (delayedControl uBar S T h) S T x₀) univ S (δ / 2) T < ⊤ ∧
      HasBoundedVariationAlong
        (fun t x (_ : Unit) ↦ {fderiv ℝ (delayedField f uBar S T h t) x})
        (stateSol f (delayedControl uBar S T h) S T x₀) univ S T := by
  let xBar := stateSol f uBar S T x₀
  let K₁ : ℝ := max (k₁ * (eVariationOn uBar (Icc S T)).toReal * Real.exp (K * (T - S))) 0 + 1
  have hK₁_pos : 0 < K₁ := by positivity
  refine ⟨(δ / 2) / K₁, div_pos (half_pos hδ) hK₁_pos, fun h hh ↦ ?_⟩
  have habs : |h| ≤ (δ / 2) / K₁ := abs_le.mpr hh
  have hball : ∀ t ∈ Icc S T, stateSol f (delayedControl uBar S T h) S T x₀ t ∈
      Metric.closedBall (xBar t) (δ / 2) := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hfil := norm_stateSol_delayedControl_sub_le hST hu_mem hu_bv hf_cont hf_c1 hf_growth
      hf_df_bdd (fun s hs v hv v' hv' ↦
        (le_add_of_nonneg_right (norm_nonneg _)).trans
          (hf_s3 s hs (xBar s) (Metric.mem_closedBall_self hδ.le) v hv v' hv')) h ht
    calc ‖stateSol f (delayedControl uBar S T h) S T x₀ t - xBar t‖
      _ ≤ K₁ * |h| := hfil.trans (mul_le_mul_of_nonneg_right
          ((le_max_left _ 0).trans (by linarith)) (abs_nonneg h))
      _ ≤ K₁ * ((δ / 2) / K₁) := mul_le_mul_of_nonneg_left habs hK₁_pos.le
      _ = δ / 2 := mul_div_cancel₀ _ hK₁_pos.ne'
  have hsub : ∀ t ∈ Icc S T, Metric.closedBall
      (stateSol f (delayedControl uBar S T h) S T x₀ t) (δ / 2) ⊆
      Metric.closedBall (xBar t) δ := fun t ht z hz ↦ by
    rw [Metric.mem_closedBall] at hz ⊢
    exact (dist_triangle z _ (xBar t)).trans (by linarith [Metric.mem_closedBall.mp (hball t ht)])
  have hf_lip : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall
      (stateSol f (delayedControl uBar S T h) S T x₀ t) (δ / 2), ∀ v ∈ Ω, ∀ v' ∈ Ω,
      ‖f x v - f x v'‖ ≤ k₁ * ‖v - v'‖ := fun t ht x hx v hv v' hv' ↦
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hf_s3 t ht x (hsub t ht hx) v hv v' hv')
  have hdf_lip : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall
      (stateSol f (delayedControl uBar S T h) S T x₀ t) (δ / 2), ∀ v ∈ Ω, ∀ v' ∈ Ω,
      ‖fderiv ℝ (fun z ↦ f z v) x - fderiv ℝ (fun z ↦ f z v') x‖ ≤ k₁ * ‖v - v'‖ :=
    fun t ht x hx v hv v' hv' ↦
      (le_add_of_nonneg_left (norm_nonneg _)).trans (hf_s3 t ht x (hsub t ht hx) v hv v' hv')
  exact ⟨hball,
    cumVarDelta_delayedField_xBar_lt_top hST hu_mem hu_bv le_rfl hf_lip h,
    hasBoundedVariationAlong_delayedField_xBar hST hu_mem hu_bv (half_pos hδ) hf_lip h,
    cumVarDelta_fderiv_delayedField_xBar_lt_top hST hu_mem hu_bv le_rfl hdf_lip h,
    hasBoundedVariationAlong_fderiv_delayedField_xBar hST hu_mem hu_bv (half_pos hδ) hdf_lip h⟩

end FilippovAndBV

/-! ### 4. Two-sided adjoint Taylor linearization -/

section AdjointLinearization

private lemma integrableOn_inner_continuousOn {n : ℕ}
    {p w : ℝ → EuclideanSpace ℝ (Fin n)} {S T : ℝ}
    (hp : ContinuousOn p (Icc S T)) (hw : IntegrableOn w (Icc S T)) :
    IntegrableOn (fun t ↦ inner ℝ (p t) (w t)) (Icc S T) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  refine (hw.norm.const_mul (max M 0)).mono'
    (continuous_inner.comp_aestronglyMeasurable₂
      (hp.aestronglyMeasurable measurableSet_Icc) hw.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm (p t) (w t)).trans
    (mul_le_mul_of_nonneg_right ((hM t ht).trans (le_max_left M 0)) (norm_nonneg _))

variable {U : Type*} [NormedAddCommGroup U] {n : ℕ}

/-- Two-sided adjoint Taylor linearization of the perturbed cost functional `J(u^h)` around `h = 0`:
`h⁻¹ (J(u^h) - J(ū) - ∫_{[S, T]} ⟪p₀(t), m^0(clamp(t - h), x̄(t)) - m^0(t, x̄(t))⟫ dt) → 0`
as `h → 0` (`h ≠ 0`), requiring no monotonicity on the modulus `θ`. -/
theorem tendsto_adjoint_linearization
    {f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {uBar : ℝ → U} {Ω : Set U} {S T c K δ k₁ : ℝ} {θ : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hST : S ≤ T)
    (hu_mem : ∀ t ∈ Icc S T, uBar t ∈ Ω) (hu_bv : BoundedVariationOn uBar (Icc S T))
    (hg : ContDiff ℝ 1 g) (hf_cont : Continuous (Function.uncurry f))
    (hf_c1 : ∀ v ∈ Ω, ContDiff ℝ 1 (fun x ↦ f x v))
    (hf_growth : ∀ x, ∀ v ∈ Ω, ‖f x v‖ ≤ c * (1 + ‖x‖))
    (hf_df_bdd : ∀ x, ∀ v ∈ Ω, ‖fderiv ℝ (fun z ↦ f z v) x‖ ≤ K)
    (hδ : 0 < δ) (hθ : Tendsto θ (𝓝[>] 0) (𝓝 0))
    (hf_taylor : ∀ t ∈ Icc S T,
      ∀ x ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ,
      ∀ x' ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ, ∀ v ∈ Ω,
      ‖f x v - f x' v - fderiv ℝ (fun z ↦ f z v) x' (x - x')‖ ≤ θ ‖x - x'‖ * ‖x - x'‖)
    (hf_s3 : ∀ t ∈ Icc S T,
      ∀ x ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ, ∀ v ∈ Ω, ∀ v' ∈ Ω,
      ‖f x v - f x v'‖ + ‖fderiv ℝ (fun z ↦ f z v) x - fderiv ℝ (fun z ↦ f z v') x‖ ≤
        k₁ * ‖v - v'‖) :
    Tendsto (fun h ↦ h⁻¹ * (controlCost g f (delayedControl uBar S T h) S T x₀ -
        controlCost g f uBar S T x₀ -
        ∫ t in Icc S T, inner ℝ (costateSol f g uBar (stateSol f uBar S T x₀) S T t)
          (delayedField f uBar S T 0 (min (max (t - h) S) T) (stateSol f uBar S T x₀ t) -
            delayedField f uBar S T 0 t (stateSol f uBar S T x₀ t))))
      (𝓝[≠] 0) (𝓝 0) := by
  let xBar := stateSol f uBar S T x₀; let p₀ := costateSol f g uBar xBar S T
  have hxBar_cont := continuousOn_stateSol f uBar S T x₀
  have hp₀_cont := continuousOn_costateSol f g uBar xBar S T
  have hu_meas := aestronglyMeasurable_of_bv_Icc hST hu_bv
  have hA := aestronglyMeasurable_fderiv_comp hu_mem hu_meas hxBar_cont hf_cont hf_c1
  have hAnorm := integrableOn_norm_fderiv_comp hu_mem hu_meas hxBar_cont hf_cont hf_c1 hf_df_bdd
  have hf_uBar := isCaratheodoryLipschitzOn_of_s2 hST hu_mem hu_meas
    hf_cont hf_c1 hf_growth hf_df_bdd
  let K₁ : ℝ := max (k₁ * (eVariationOn uBar (Icc S T)).toReal * Real.exp (K * (T - S))) 0 + 1
  let Mp : ℝ := ‖fderiv ℝ g (xBar T)‖ * Real.exp (K * (T - S)) + 1
  have hK₁_pos : 0 < K₁ := by positivity
  have hMp_pos : 0 < Mp := by positivity
  have hp₀_bdd : ∀ t ∈ Icc S T, ‖p₀ t‖ ≤ Mp := fun t ht ↦
    (norm_costateSol_le g hST hu_mem hu_meas hxBar_cont hf_cont hf_c1 hf_df_bdd t ht).trans
      (by dsimp only [Mp]; linarith)
  have hfil_all : ∀ (h : ℝ), ∀ t ∈ Icc S T,
      ‖stateSol f (delayedControl uBar S T h) S T x₀ t - xBar t‖ ≤ K₁ * |h| := fun h t ht ↦
    (norm_stateSol_delayedControl_sub_le hST hu_mem hu_bv hf_cont hf_c1 hf_growth hf_df_bdd
      (fun s hs v hv v' hv' ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans
        (hf_s3 s hs (xBar s) (Metric.mem_closedBall_self hδ.le) v hv v' hv')) h ht).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ 0).trans (by linarith)) (abs_nonneg h))
  let Clin : ℝ := Mp * max k₁ 0 * K₁ * (eVariationOn uBar (Icc S T)).toReal
  have hg_o := hasFDerivAt_iff_isLittleO_nhds_zero.mp
    ((hg.differentiable one_ne_zero (xBar T)).hasFDerivAt)
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  let D : ℝ := K₁ + (T - S) * Mp * K₁ + 1
  have hD_pos : 0 < D := by have : 0 ≤ T - S := sub_nonneg.mpr hST; positivity
  let η : ℝ := (ε / 4) / D; have hη_pos : 0 < η := div_pos (by positivity) hD_pos
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp (hg_o.bound hη_pos)
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp hθ η hη_pos
  let r₃ : ℝ := (ε / 4) / (Clin + 1)
  have hr₃_pos : 0 < r₃ := div_pos (by positivity) (by positivity)
  refine ⟨min (min (r₁ / K₁) (r₂ / K₁)) (min (δ / K₁) r₃), by positivity, fun h hh_ne hh_lt ↦ ?_⟩
  rw [mem_compl_singleton_iff] at hh_ne; rw [Real.dist_eq, sub_zero] at hh_lt ⊢
  have hh_pos : 0 < |h| := abs_pos.mpr hh_ne
  have hKr₁ : K₁ * |h| < r₁ := (lt_div_iff₀' hK₁_pos).mp
    (hh_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hKr₂ : K₁ * |h| < r₂ := (lt_div_iff₀' hK₁_pos).mp
    (hh_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hKδ : K₁ * |h| < δ := (lt_div_iff₀' hK₁_pos).mp
    (hh_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hhr₃ : |h| < r₃ := hh_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let uh := delayedControl uBar S T h; let xh := stateSol f uh S T x₀
  let y : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ xh t - xBar t
  let A : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun t ↦ fderiv ℝ (fun z ↦ f z (uBar t)) (xBar t)
  let v : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ f (xh t) (uh t) - f (xBar t) (uBar t) - A t (y t)
  let dh : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ f (xBar t) (uh t) - f (xBar t) (uBar t)
  let rh : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ v t - dh t
  have huh_mem : ∀ t ∈ Icc S T, uh t ∈ Ω := fun t _ ↦ delayedControl_mem hST hu_mem h t
  have hf_uh := isCaratheodoryLipschitzOn_of_s2 hST huh_mem
    (stronglyMeasurable_delayedControl hST hu_bv h).aestronglyMeasurable
    hf_cont hf_c1 hf_growth hf_df_bdd
  have hxh_cont := continuousOn_stateSol f uh S T x₀
  have hAy_int : IntegrableOn (fun t ↦ A t (y t)) (Icc S T) :=
    ((ODE.isCaratheodoryLipschitzOn_linear (g := 0) hST hA hAnorm
      integrableOn_zero).integrableOn_comp (hxh_cont.sub hxBar_cont)).congr_fun
      (fun t _ ↦ by dsimp only [A, y, xh, xBar]; simp) measurableSet_Icc
  have hv_int : IntegrableOn v (Icc S T) :=
    ((hf_uh.integrableOn_comp hxh_cont).sub (hf_uBar.integrableOn_comp hxBar_cont)).sub hAy_int
  have hdh_int : IntegrableOn dh (Icc S T) :=
    (hf_uh.integrableOn_comp hxBar_cont).sub (hf_uBar.integrableOn_comp hxBar_cont)
  have hrh_int : IntegrableOn rh (Icc S T) := hv_int.sub hdh_int
  have hyS : y S = 0 := by simp [y, xh, xBar]
  have hy_sol : ∀ t ∈ Icc S T, y t = y S + ∫ s in S..t, (A s (y s) + v s) := fun t ht ↦ by
    have hi1 : IntervalIntegrable (fun s ↦ f (xh s) (uh s)) volume S t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((hf_uh.integrableOn_comp hxh_cont).mono_set (Icc_subset_Icc_right ht.2))
    have hi2 : IntervalIntegrable (fun s ↦ f (xBar s) (uBar s)) volume S t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((hf_uBar.integrableOn_comp hxBar_cont).mono_set (Icc_subset_Icc_right ht.2))
    rw [hyS, zero_add]; dsimp only [y, xh, xBar]
    rw [stateSol_eq_add_intervalIntegral hf_uh x₀ t ht,
      stateSol_eq_add_intervalIntegral hf_uBar x₀ t ht, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub hi1 hi2]
    exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [v, xh, xBar, y]; abel
  have hadj_duality : inner ℝ (p₀ T) (y T) - inner ℝ (p₀ S) (y S) =
      ∫ t in S..T, (inner ℝ (p₀ t) (v t) - inner ℝ 0 (y t)) :=
    ODE.inner_adjoint_sub_eq_integral hST hA hAnorm hv_int integrableOn_zero
      (hxh_cont.sub hxBar_cont) hp₀_cont hy_sol fun t ht ↦ by
        simpa only [add_zero] using costateSol_eq_add_intervalIntegral g hST hA hAnorm t ht
  dsimp only [p₀] at hadj_duality
  rw [hyS, inner_zero_right, sub_zero, costateSol_terminal] at hadj_duality
  have hadj_Icc : fderiv ℝ g (xBar T) (y T) =
      (∫ t in Icc S T, inner ℝ (p₀ t) (dh t)) + ∫ t in Icc S T, inner ℝ (p₀ t) (rh t) := by
    simp_rw [inner_zero_left, sub_zero] at hadj_duality
    rw [hadj_duality, intervalIntegral.integral_of_le hST, ← integral_Icc_eq_integral_Ioc,
      show (fun t ↦ inner ℝ (p₀ t) (v t)) = fun t ↦ inner ℝ (p₀ t) (dh t) + inner ℝ (p₀ t) (rh t)
        from funext fun _ ↦ by rw [← inner_add_right]; congr 1; dsimp only [rh]; abel,
      integral_add (integrableOn_inner_continuousOn hp₀_cont hdh_int)
        (integrableOn_inner_continuousOn hp₀_cont hrh_int)]
  have hdh_congr : (∫ t in Icc S T, inner ℝ (p₀ t)
      (delayedField f uBar S T 0 (min (max (t - h) S) T) (xBar t) -
        delayedField f uBar S T 0 t (xBar t))) = ∫ t in Icc S T, inner ℝ (p₀ t) (dh t) :=
    setIntegral_congr_fun measurableSet_Icc fun t ht ↦ by
      have hcl : min (max (t - h) S) T ∈ Icc S T :=
        ⟨le_min (le_max_right _ _) hST, min_le_right _ _⟩
      rw [delayedField_apply, delayedControl_zero_of_mem uBar hcl,
        ← delayedControl_eq_clamp uBar hST h t, delayedField_apply,
        delayedControl_zero_of_mem uBar ht]
  rw [controlCost_apply, controlCost_apply, hdh_congr,
    show g (xh T) - g (xBar T) - ∫ t in Icc S T, inner ℝ (p₀ t) (dh t) =
      (g (xBar T + y T) - g (xBar T) - fderiv ℝ g (xBar T) (y T)) +
        ∫ t in Icc S T, inner ℝ (p₀ t) (rh t) by
      rw [show xBar T + y T = xh T from add_sub_cancel _ _, hadj_Icc]; ring]
  have hg_err : |g (xBar T + y T) - g (xBar T) - fderiv ℝ g (xBar T) (y T)| ≤ η * K₁ * |h| := by
    have hyT_le : ‖y T‖ ≤ K₁ * |h| := hfil_all h T ⟨hST, le_rfl⟩
    have hb := hr₁ (by rw [dist_zero_right]; exact hyT_le.trans_lt hKr₁)
    simp only [Real.norm_eq_abs] at hb; exact hb.trans (by nlinarith)
  have hrh_err : |∫ t in Icc S T, inner ℝ (p₀ t) (rh t)| ≤
      (T - S) * Mp * η * K₁ * |h| + Clin * (|h| * |h|) := by
    let maj : ℝ → ℝ := fun t ↦ Mp * (η * K₁ * |h| + max k₁ 0 * (K₁ * |h|) * ‖uh t - uBar t‖)
    have hmaj_int : IntegrableOn maj (Icc S T) :=
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add
        ((integrableOn_norm_delayedControl_sub hST hu_bv h).const_mul _)).const_mul Mp
    have hpt : ∀ t ∈ Icc S T, ‖inner ℝ (p₀ t) (rh t)‖ ≤ maj t := fun t ht ↦ by
      rw [Real.norm_eq_abs]; have hyt_le : ‖y t‖ ≤ K₁ * |h| := hfil_all h t ht
      have hrh_split : rh t =
          (f (xh t) (uh t) - f (xBar t) (uh t) - fderiv ℝ (fun z ↦ f z (uh t)) (xBar t) (y t)) +
          (fderiv ℝ (fun z ↦ f z (uh t)) (xBar t) (y t) - A t (y t)) := by
        dsimp only [rh, v, dh, A]; abel
      have hr1 : ‖f (xh t) (uh t) - f (xBar t) (uh t) -
          fderiv ℝ (fun z ↦ f z (uh t)) (xBar t) (y t)‖ ≤ η * K₁ * |h| := by
        rcases (norm_nonneg (y t)).eq_or_lt with hy0 | hy_pos
        · have heq_x : xh t = xBar t := sub_eq_zero.mp (norm_eq_zero.mp hy0.symm)
          rw [heq_x, show y t = 0 from sub_eq_zero.mpr heq_x, sub_self, map_zero, sub_zero,
            norm_zero]; positivity
        · have hx_ball : xh t ∈ Metric.closedBall (xBar t) δ := by
            rw [Metric.mem_closedBall, dist_eq_norm]; exact hyt_le.trans hKδ.le
          have hθ_lt := hr₂ hy_pos (by
            rw [Real.dist_eq, sub_zero, abs_of_pos hy_pos]; exact hyt_le.trans_lt hKr₂)
          rw [Real.dist_eq, sub_zero] at hθ_lt
          exact ((hf_taylor t ht (xh t) hx_ball (xBar t) (Metric.mem_closedBall_self hδ.le)
            (uh t) (huh_mem t ht)).trans (mul_le_mul ((le_abs_self _).trans hθ_lt.le) hyt_le
              (norm_nonneg _) hη_pos.le)).trans_eq (by ring)
      have hr2 : ‖fderiv ℝ (fun z ↦ f z (uh t)) (xBar t) (y t) - A t (y t)‖ ≤
          max k₁ 0 * (K₁ * |h|) * ‖uh t - uBar t‖ := by
        rw [← sub_apply]
        have hop : ‖fderiv ℝ (fun z ↦ f z (uh t)) (xBar t) - A t‖ ≤
            max k₁ 0 * ‖uh t - uBar t‖ :=
          ((le_add_of_nonneg_left (norm_nonneg _)).trans
            (hf_s3 t ht (xBar t) (Metric.mem_closedBall_self hδ.le)
              (uh t) (huh_mem t ht) (uBar t) (hu_mem t ht))).trans
            (mul_le_mul_of_nonneg_right (le_max_left k₁ 0) (norm_nonneg _))
        exact ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hop hyt_le (norm_nonneg _) (by positivity))).trans_eq (by ring)
      calc |inner ℝ (p₀ t) (rh t)|
        _ ≤ ‖p₀ t‖ * ‖rh t‖ := abs_real_inner_le_norm _ _
        _ ≤ Mp * ‖rh t‖ := mul_le_mul_of_nonneg_right (hp₀_bdd t ht) (norm_nonneg _)
        _ ≤ Mp * (η * K₁ * |h| + max k₁ 0 * (K₁ * |h|) * ‖uh t - uBar t‖) := by
            rw [hrh_split]; exact mul_le_mul_of_nonneg_left
              ((norm_add_le _ _).trans (add_le_add hr1 hr2)) hMp_pos.le
    rw [← Real.norm_eq_abs]; refine (norm_integral_le_of_norm_le hmaj_int
      (ae_restrict_of_forall_mem measurableSet_Icc hpt)).trans ?_
    dsimp only [maj]
    rw [integral_const_mul, integral_add (integrableOn_const (hs := measure_Icc_lt_top.ne))
      ((integrableOn_norm_delayedControl_sub hST hu_bv h).const_mul _),
      setIntegral_const, Real.volume_real_Icc_of_le hST, smul_eq_mul, integral_const_mul]
    have hmul : Mp * (max k₁ 0 * (K₁ * |h|) * ∫ t in Icc S T, ‖uh t - uBar t‖) ≤
        Mp * (max k₁ 0 * (K₁ * |h|) * ((eVariationOn uBar (Icc S T)).toReal * |h|)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (integral_norm_delayedControl_sub_le hST hu_bv h) (by positivity)) hMp_pos.le
    dsimp only [Clin]; linarith
  rw [abs_mul, abs_inv]
  have hsum_le : |h|⁻¹ * |(g (xBar T + y T) - g (xBar T) - fderiv ℝ g (xBar T) (y T)) +
      ∫ t in Icc S T, inner ℝ (p₀ t) (rh t)| ≤ η * (K₁ + (T - S) * Mp * K₁) + Clin * |h| :=
    ((mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hg_err hrh_err))
      (inv_nonneg.mpr hh_pos.le)).trans_eq
      (show |h|⁻¹ * (η * K₁ * |h| + ((T - S) * Mp * η * K₁ * |h| + Clin * (|h| * |h|))) =
        (η * (K₁ + (T - S) * Mp * K₁) + Clin * |h|) * (|h|⁻¹ * |h|) by ring)).trans_eq
      (by rw [inv_mul_cancel₀ hh_pos.ne', mul_one])
  have h1_lt : η * (K₁ + (T - S) * Mp * K₁) < ε / 4 :=
    (mul_lt_mul_of_pos_left (by dsimp only [D]; linarith) hη_pos).trans_eq
      (div_mul_cancel₀ _ hD_pos.ne')
  have h2_lt : Clin * |h| < ε / 4 :=
    ((by nlinarith [hh_pos] : Clin * |h| ≤ (Clin + 1) * |h|).trans_lt
      (mul_lt_mul_of_pos_left hhr₃ (by positivity))).trans_eq (mul_div_cancel₀ _ (by positivity))
  linarith

/-- Equivalent `delayedField` form of `tendsto_adjoint_linearization` written directly in terms of
`delayedField f uBar S T h t (x̄(t)) - delayedField f uBar S T 0 t (x̄(t))`. -/
theorem tendsto_adjoint_linearization_delayedField
    {f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {uBar : ℝ → U} {Ω : Set U} {S T c K δ k₁ : ℝ} {θ : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hST : S ≤ T)
    (hu_mem : ∀ t ∈ Icc S T, uBar t ∈ Ω) (hu_bv : BoundedVariationOn uBar (Icc S T))
    (hg : ContDiff ℝ 1 g) (hf_cont : Continuous (Function.uncurry f))
    (hf_c1 : ∀ v ∈ Ω, ContDiff ℝ 1 (fun x ↦ f x v))
    (hf_growth : ∀ x, ∀ v ∈ Ω, ‖f x v‖ ≤ c * (1 + ‖x‖))
    (hf_df_bdd : ∀ x, ∀ v ∈ Ω, ‖fderiv ℝ (fun z ↦ f z v) x‖ ≤ K)
    (hδ : 0 < δ) (hθ : Tendsto θ (𝓝[>] 0) (𝓝 0))
    (hf_taylor : ∀ t ∈ Icc S T,
      ∀ x ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ,
      ∀ x' ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ, ∀ v ∈ Ω,
      ‖f x v - f x' v - fderiv ℝ (fun z ↦ f z v) x' (x - x')‖ ≤ θ ‖x - x'‖ * ‖x - x'‖)
    (hf_s3 : ∀ t ∈ Icc S T,
      ∀ x ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ, ∀ v ∈ Ω, ∀ v' ∈ Ω,
      ‖f x v - f x v'‖ + ‖fderiv ℝ (fun z ↦ f z v) x - fderiv ℝ (fun z ↦ f z v') x‖ ≤
        k₁ * ‖v - v'‖) :
    Tendsto (fun h ↦ h⁻¹ * (controlCost g f (delayedControl uBar S T h) S T x₀ -
        controlCost g f uBar S T x₀ -
        ∫ t in Icc S T, inner ℝ (costateSol f g uBar (stateSol f uBar S T x₀) S T t)
          (delayedField f uBar S T h t (stateSol f uBar S T x₀ t) -
            delayedField f uBar S T 0 t (stateSol f uBar S T x₀ t))))
      (𝓝[≠] 0) (𝓝 0) := by
  refine (tendsto_adjoint_linearization hST hu_mem hu_bv hg hf_cont hf_c1 hf_growth hf_df_bdd
    hδ hθ hf_taylor hf_s3).congr fun h ↦ ?_
  have hint : (∫ t in Icc S T, inner ℝ (costateSol f g uBar (stateSol f uBar S T x₀) S T t)
      (delayedField f uBar S T 0 (min (max (t - h) S) T) (stateSol f uBar S T x₀ t) -
        delayedField f uBar S T 0 t (stateSol f uBar S T x₀ t))) =
      ∫ t in Icc S T, inner ℝ (costateSol f g uBar (stateSol f uBar S T x₀) S T t)
        (delayedField f uBar S T h t (stateSol f uBar S T x₀ t) -
          delayedField f uBar S T 0 t (stateSol f uBar S T x₀ t)) :=
    setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by
      have hcl : min (max (t - h) S) T ∈ Icc S T :=
        ⟨le_min (le_max_right _ _) hST, min_le_right _ _⟩
      rw [delayedField_apply, delayedControl_zero_of_mem uBar hcl,
        ← delayedControl_eq_clamp uBar hST h t, delayedField_apply f uBar S T h t]
  rw [hint]

end AdjointLinearization

end Papers.arxiv_1411_0155

end
