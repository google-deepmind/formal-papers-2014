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

public import Papers.arxiv_1409_5938.LatticeOperators
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Porous-Medium Nonlinearities on `ℤ` and `ℓ²(ℤ, ℝ)`

Formalization of the scalar nonlinearity assumptions (Eqs. (3.2) and (3.3)), the odd
power function `x ↦ |x|^(p - 1) * x`, and the lifted Nemytskii operators `phiMap` and `powSignMap`
on `L2Z` for stochastic porous media lattice equations (`arXiv:1409.5938v2`, Sections 3–4), under
standard Lean axioms.

## Main declarations

* `HasCond0`, `HasCond1`, `HasCond0.hasCond1_zero`: derivative growth/ellipticity condition and
  implied global monotonicity condition for `Φ : ℝ → ℝ`.
* `HasCond0.abs_sub_le`, `HasCond0.abs_le`: scalar local Lipschitz and polynomial growth bounds.
* `powSign`, `hasDerivAt_powSign`, `hasCond0_powSign`, `powSign_abs_sub_le`,
  `powSign_sub_mul_ge`: the canonical model `x ↦ |x|^(p - 1) * x`.
* `phiMap`, `norm_phiMap_sub_le`, `norm_opA_phiMap_sub_le`, `inner_opA_phiMap_self`,
  `inv_mul_inner_opA_phiMap_smul_ge`, `neg_rpow_mul_tsum_le_inv_mul_inner_opA_phiMap_smul`,
  `inner_opA_phiMap_cutoff_ge`, `abs_tsum_diff_phiMap_cutoff_le`: Nemytskii lift of `Φ` to `L2Z`
  with Lipschitz, `opA`-coercivity, and spatial cutoff commutator bounds.
* `powSignMap`, `norm_powSignMap_sub_le`, `inner_powSignMap_self`, `inner_powSignMap_sub_nonneg`:
  lifted power nonlinearity `u ↦ (|u i|^(p - 1) * u i)_i` on `L2Z`.
-/

public section

noncomputable section

open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_1409_5938

private lemma summable_of_memℓp_one_nonneg {a : ℤ → ℝ} (ha0 : ∀ i, 0 ≤ a i) (ha1 : Memℓp a 1) :
    Summable a := by
  simpa [Real.norm_eq_abs, abs_of_nonneg (ha0 _)] using ha1.summable (by simp)

/-! ### Porous-Medium Nonlinearity Conditions and `powSign` -/

/-- Derivative ellipticity and polynomial growth condition on `Φ : ℝ → ℝ`. -/
def HasCond0 (Φ : ℝ → ℝ) (p c₁ c₂ : ℝ) : Prop :=
  1 < p ∧ 0 < c₁ ∧ 0 < c₂ ∧ Continuous Φ ∧ Φ 0 = 0 ∧ Differentiable ℝ Φ ∧
    ∀ u : ℝ, ((p + 1) ^ 2 / 4) * c₂ * |u| ^ (p - 1) ≤ deriv Φ u ∧
      deriv Φ u ≤ c₁ * (1 + |u| ^ (p - 1))

theorem hasCond0_def (Φ : ℝ → ℝ) (p c₁ c₂ : ℝ) :
    HasCond0 Φ p c₁ c₂ ↔
      1 < p ∧ 0 < c₁ ∧ 0 < c₂ ∧ Continuous Φ ∧ Φ 0 = 0 ∧ Differentiable ℝ Φ ∧
        ∀ u : ℝ, ((p + 1) ^ 2 / 4) * c₂ * |u| ^ (p - 1) ≤ deriv Φ u ∧
          deriv Φ u ≤ c₁ * (1 + |u| ^ (p - 1)) := by rfl

theorem HasCond0.one_lt_p {Φ : ℝ → ℝ} {p c₁ c₂ : ℝ} (h : HasCond0 Φ p c₁ c₂) : 1 < p := h.1
theorem HasCond0.c₁_pos {Φ : ℝ → ℝ} {p c₁ c₂ : ℝ} (h : HasCond0 Φ p c₁ c₂) : 0 < c₁ := h.2.1
theorem HasCond0.c₂_pos {Φ : ℝ → ℝ} {p c₁ c₂ : ℝ} (h : HasCond0 Φ p c₁ c₂) : 0 < c₂ := h.2.2.1
theorem HasCond0.continuous {Φ : ℝ → ℝ} {p c₁ c₂ : ℝ} (h : HasCond0 Φ p c₁ c₂) : Continuous Φ :=
  h.2.2.2.1
theorem HasCond0.map_zero {Φ : ℝ → ℝ} {p c₁ c₂ : ℝ} (h : HasCond0 Φ p c₁ c₂) : Φ 0 = 0 :=
  h.2.2.2.2.1
theorem HasCond0.differentiable {Φ : ℝ → ℝ} {p c₁ c₂ : ℝ} (h : HasCond0 Φ p c₁ c₂) :
    Differentiable ℝ Φ := h.2.2.2.2.2.1
theorem HasCond0.deriv_lower {Φ : ℝ → ℝ} {p c₁ c₂ : ℝ} (h : HasCond0 Φ p c₁ c₂) (u : ℝ) :
    ((p + 1) ^ 2 / 4) * c₂ * |u| ^ (p - 1) ≤ deriv Φ u := (h.2.2.2.2.2.2 u).1
theorem HasCond0.deriv_upper {Φ : ℝ → ℝ} {p c₁ c₂ : ℝ} (h : HasCond0 Φ p c₁ c₂) (u : ℝ) :
    deriv Φ u ≤ c₁ * (1 + |u| ^ (p - 1)) := (h.2.2.2.2.2.2 u).2

/-- Monotonicity condition on `Φ : ℝ → ℝ` with an `ℓ¹` perturbation sequence `a : ℤ → ℝ`. -/
def HasCond1 (Φ : ℝ → ℝ) (p k : ℝ) (a : ℤ → ℝ) : Prop :=
  1 < p ∧ 0 < k ∧ (∀ i, 0 ≤ a i) ∧ Memℓp a 1 ∧
    ∀ i : ℤ, ∀ u v : ℝ, (Φ u - Φ v) * (u - v) ≥ k * |u - v| ^ (p + 1) - a i

theorem hasCond1_def (Φ : ℝ → ℝ) (p k : ℝ) (a : ℤ → ℝ) :
    HasCond1 Φ p k a ↔
      1 < p ∧ 0 < k ∧ (∀ i, 0 ≤ a i) ∧ Memℓp a 1 ∧
        ∀ i : ℤ, ∀ u v : ℝ, (Φ u - Φ v) * (u - v) ≥ k * |u - v| ^ (p + 1) - a i := by rfl

theorem HasCond1.one_lt_p {Φ : ℝ → ℝ} {p k : ℝ} {a : ℤ → ℝ} (h : HasCond1 Φ p k a) : 1 < p := h.1
theorem HasCond1.k_pos {Φ : ℝ → ℝ} {p k : ℝ} {a : ℤ → ℝ} (h : HasCond1 Φ p k a) : 0 < k := h.2.1
theorem HasCond1.nonneg {Φ : ℝ → ℝ} {p k : ℝ} {a : ℤ → ℝ} (h : HasCond1 Φ p k a) (i : ℤ) :
    0 ≤ a i := h.2.2.1 i
theorem HasCond1.memℓp {Φ : ℝ → ℝ} {p k : ℝ} {a : ℤ → ℝ} (h : HasCond1 Φ p k a) : Memℓp a 1 :=
  h.2.2.2.1
theorem HasCond1.mono_ineq {Φ : ℝ → ℝ} {p k : ℝ} {a : ℤ → ℝ} (h : HasCond1 Φ p k a) (i : ℤ)
    (u v : ℝ) : k * |u - v| ^ (p + 1) - a i ≤ (Φ u - Φ v) * (u - v) := h.2.2.2.2 i u v

private lemma abs_sub_le_of_bounds {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {B : ℝ → ℝ → ℝ} (hB_symm : ∀ x y, B x y = B y x)
    (hB : ∀ u v ξ, u < ξ → ξ < v → 0 ≤ deriv f ξ ∧ deriv f ξ ≤ B u v)
    (u v : ℝ) : |f u - f v| ≤ B u v * |u - v| := by
  have hlt : ∀ x y : ℝ, x < y → |f x - f y| ≤ B x y * |x - y| := by
    intro x y hxy
    have hcont : ContinuousOn f (Set.Icc x y) := hf.continuous.continuousOn
    have hderiv : ∀ ξ ∈ Set.Ioo x y, HasDerivAt f (deriv f ξ) ξ :=
      fun ξ _ ↦ (hf ξ).hasDerivAt
    obtain ⟨ξ, ⟨hxξ, hξy⟩, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) hxy hcont hderiv
    have hbd := hB x y ξ hxξ hξy
    have heq : f y - f x = deriv f ξ * (y - x) := by
      have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy.ne'
      rw [hslope, div_mul_cancel₀ _ hne]
    calc |f x - f y| = |f y - f x| := abs_sub_comm _ _
      _ = |deriv f ξ * (y - x)| := by rw [heq]
      _ = deriv f ξ * |x - y| := by rw [abs_mul, abs_of_nonneg hbd.1, abs_sub_comm]
      _ ≤ B x y * |x - y| := mul_le_mul_of_nonneg_right hbd.2 (abs_nonneg _)
  rcases lt_trichotomy u v with huv | rfl | hvu
  · exact hlt u v huv
  · simp
  · rw [abs_sub_comm (f u), hB_symm u v, abs_sub_comm u v]
    exact hlt v u hvu

private lemma abs_lt_max_of_mem_Ioo {u v ξ : ℝ} (hu : u < ξ) (hv : ξ < v) :
    |ξ| ≤ max |u| |v| := by
  rcases le_total 0 ξ with hξ | hξ
  · rw [abs_of_nonneg hξ]
    exact (hv.le.trans (le_abs_self v)).trans (le_max_right _ _)
  · rw [abs_of_nonpos hξ]
    exact ((neg_le_neg hu.le).trans (neg_le_abs u)).trans (le_max_left _ _)

/-- Local Lipschitz bound for `Φ` under `HasCond0`. -/
theorem HasCond0.abs_sub_le {Φ : ℝ → ℝ} {p c₁ c₂ : ℝ} (hΦ : HasCond0 Φ p c₁ c₂) (u v : ℝ) :
    |Φ u - Φ v| ≤ c₁ * (1 + (|u| + |v|) ^ (p - 1)) * |u - v| := by
  have hp0 : 0 ≤ p - 1 := sub_nonneg.mpr hΦ.one_lt_p.le
  refine abs_sub_le_of_bounds hΦ.differentiable
    (B := fun x y ↦ c₁ * (1 + (|x| + |y|) ^ (p - 1)))
    (fun x y ↦ by rw [add_comm |x| |y|]) ?_ u v
  intro x y ξ hxξ hξy
  refine ⟨?_, ?_⟩
  · have hlow : 0 ≤ ((p + 1) ^ 2 / 4) * c₂ * |ξ| ^ (p - 1) :=
      mul_nonneg (mul_nonneg (by positivity) hΦ.c₂_pos.le) (Real.rpow_nonneg (abs_nonneg _) _)
    exact hlow.trans (hΦ.deriv_lower ξ)
  · refine (hΦ.deriv_upper ξ).trans ?_
    have hξ : |ξ| ≤ |x| + |y| := (abs_lt_max_of_mem_Ioo hxξ hξy).trans
      (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))
    have hc1 := hΦ.c₁_pos.le
    gcongr

/-- Polynomial growth bound `|Φ u| ≤ c₁ * (|u| + |u| ^ p)` under `HasCond0`. -/
theorem HasCond0.abs_le {Φ : ℝ → ℝ} {p c₁ c₂ : ℝ} (hΦ : HasCond0 Φ p c₁ c₂) (u : ℝ) :
    |Φ u| ≤ c₁ * (|u| + |u| ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hΦ.one_lt_p
  have hsub := hΦ.abs_sub_le u 0
  rw [hΦ.map_zero, sub_zero, abs_zero, add_zero, sub_zero] at hsub
  rcases eq_or_ne u 0 with rfl | hu
  · simp [hΦ.map_zero, Real.zero_rpow hp0.ne']
  · have hu_pos : 0 < |u| := abs_pos.mpr hu
    have hrpow : |u| ^ (p - 1) * |u| = |u| ^ p := by
      rw [← Real.rpow_add_one hu_pos.ne', sub_add_cancel]
    calc |Φ u| ≤ c₁ * (1 + |u| ^ (p - 1)) * |u| := hsub
      _ = c₁ * (|u| + |u| ^ (p - 1) * |u|) := by ring
      _ = c₁ * (|u| + |u| ^ p) := by rw [hrpow]

/-- The odd power function `powSign p x = |x| ^ (p - 1) * x`. -/
def powSign (p : ℝ) (x : ℝ) : ℝ := |x| ^ (p - 1) * x

theorem powSign_def (p : ℝ) : powSign p = fun x ↦ |x| ^ (p - 1) * x := by rfl

@[simp, grind =]
theorem powSign_apply (p x : ℝ) : powSign p x = |x| ^ (p - 1) * x := by rfl

theorem powSign_neg (p x : ℝ) : powSign p (-x) = -powSign p x := by
  simp [powSign_apply, abs_neg]

theorem powSign_of_nonneg {p x : ℝ} (hp : 1 < p) (hx : 0 ≤ x) : powSign p x = x ^ p := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [powSign_apply, Real.zero_rpow (by linarith : p ≠ 0)]
  · rw [powSign_apply, abs_of_nonneg hx, ← Real.rpow_add_one hx_pos.ne', sub_add_cancel]

theorem powSign_of_nonpos {p x : ℝ} (hp : 1 < p) (hx : x ≤ 0) :
    powSign p x = -((-x) ^ p) := by
  have h := powSign_of_nonneg hp (neg_nonneg.mpr hx)
  rw [powSign_neg, neg_eq_iff_eq_neg] at h
  exact h

/-- `powSign p` is differentiable everywhere for `1 < p` with derivative `p * |x| ^ (p - 1)`. -/
theorem hasDerivAt_powSign {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (powSign p) (p * |x| ^ (p - 1)) x := by
  have hp0 : 0 ≤ p - 1 := sub_nonneg.mpr hp.le
  have hcont_f : Continuous (powSign p) := by
    rw [powSign_def]
    exact (continuous_abs.rpow_const fun _ ↦ Or.inr hp0).mul continuous_id
  have hcont_f' : Continuous fun y : ℝ ↦ p * |y| ^ (p - 1) :=
    continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hp0)
  refine hasDerivAt_of_hasDerivAt_of_ne' (x := (0 : ℝ)) (fun y hy ↦ ?_)
    hcont_f.continuousAt hcont_f'.continuousAt x
  rcases lt_or_gt_of_ne hy with hy_neg | hy_pos
  · have hev : powSign p =ᶠ[nhds y] fun t ↦ -((-t) ^ p) := by
      filter_upwards [eventually_lt_nhds hy_neg] with t ht
      exact powSign_of_nonpos hp ht.le
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have h1 : HasDerivAt (fun t : ℝ ↦ -t) (-1) y := (hasDerivAt_id y).neg
    have h2 : HasDerivAt (fun t : ℝ ↦ (-t) ^ p) (p * (-y) ^ (p - 1) * (-1)) y := by
      simpa [mul_comm, mul_assoc] using h1.rpow_const (Or.inl (neg_ne_zero.mpr hy_neg.ne))
    convert h2.neg using 1
    rw [abs_of_neg hy_neg]
    ring
  · have hev : powSign p =ᶠ[nhds y] fun t ↦ t ^ p := by
      filter_upwards [eventually_gt_nhds hy_pos] with t ht
      exact powSign_of_nonneg hp ht.le
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have h := Real.hasDerivAt_rpow_const (p := p) (Or.inl hy_pos.ne')
    simpa [abs_of_pos hy_pos] using h

theorem differentiable_powSign {p : ℝ} (hp : 1 < p) : Differentiable ℝ (powSign p) :=
  fun x ↦ (hasDerivAt_powSign hp x).differentiableAt

theorem deriv_powSign {p : ℝ} (hp : 1 < p) (x : ℝ) : deriv (powSign p) x = p * |x| ^ (p - 1) :=
  (hasDerivAt_powSign hp x).deriv

/-- The model nonlinearity `x ↦ |x|^(p - 1) * x` satisfies `HasCond0`. -/
theorem hasCond0_powSign {p : ℝ} (hp : 1 < p) :
    HasCond0 (powSign p) p p (4 * p / (p + 1) ^ 2) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : p + 1 ≠ 0 := by linarith
  refine ⟨hp, hp0, by positivity, (differentiable_powSign hp).continuous, ?_,
    differentiable_powSign hp, fun u ↦ ?_⟩
  · simp [powSign_apply]
  · rw [deriv_powSign hp u]
    refine ⟨le_of_eq ?_, ?_⟩
    · field_simp
    · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hp0.le

/-- Scalar local Lipschitz bound for `powSign p`. -/
theorem powSign_abs_sub_le {p : ℝ} (hp : 1 < p) (x y : ℝ) :
    |powSign p x - powSign p y| ≤ p * (max |x| |y|) ^ (p - 1) * |x - y| := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp.le
  refine abs_sub_le_of_bounds (differentiable_powSign hp)
    (B := fun a b ↦ p * (max |a| |b|) ^ (p - 1))
    (fun a b ↦ by rw [max_comm |a| |b|]) ?_ x y
  intro u v ξ hu hv
  rw [deriv_powSign hp ξ]
  refine ⟨mul_nonneg hp0.le (Real.rpow_nonneg (abs_nonneg _) _), ?_⟩
  have hξ : |ξ| ≤ max |u| |v| := abs_lt_max_of_mem_Ioo hu hv
  gcongr

/-- Coercive monotonicity inequality for `powSign p`. -/
theorem powSign_sub_mul_ge {p : ℝ} (hp : 1 < p) (x y : ℝ) :
    (2 : ℝ) ^ (1 - p) * |x - y| ^ (p + 1) ≤ (powSign p x - powSign p y) * (x - y) := by
  have hlt : ∀ u v : ℝ, v < u →
      (2 : ℝ) ^ (1 - p) * (u - v) ^ p ≤ powSign p u - powSign p v := by
    intro u v hvu
    have h2 : (2 : ℝ) ^ (1 - p) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have hsub : 0 ≤ u - v := sub_nonneg.mpr hvu.le
    rcases le_total 0 v with hv0 | hv0
    · have hu0 : 0 ≤ u := hv0.trans hvu.le
      rw [powSign_of_nonneg hp hu0, powSign_of_nonneg hp hv0]
      have hadd := Real.add_rpow_le_rpow_add hsub hv0 hp.le
      rw [sub_add_cancel] at hadd
      calc (2 : ℝ) ^ (1 - p) * (u - v) ^ p ≤ 1 * (u - v) ^ p :=
            mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hsub _)
        _ = (u - v) ^ p := one_mul _
        _ ≤ u ^ p - v ^ p := le_sub_iff_add_le.mpr hadd
    · rcases le_total u 0 with hu0 | hu0
      · have hneg_u : 0 ≤ -u := neg_nonneg.mpr hu0
        rw [powSign_of_nonpos hp hu0, powSign_of_nonpos hp hv0]
        have hadd := Real.add_rpow_le_rpow_add hsub hneg_u hp.le
        have hsum : u - v + -u = -v := by ring
        rw [hsum] at hadd
        calc (2 : ℝ) ^ (1 - p) * (u - v) ^ p ≤ 1 * (u - v) ^ p :=
              mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hsub _)
          _ = (u - v) ^ p := one_mul _
          _ ≤ -((-u) ^ p) - -((-v) ^ p) := by linarith
      · rw [powSign_of_nonneg hp hu0, powSign_of_nonpos hp hv0, sub_neg_eq_add]
        have hconv := (convexOn_rpow hp.le).2 hu0 (neg_nonneg.mpr hv0)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simp only [smul_eq_mul] at hconv
        have hmid : (1 / 2 : ℝ) * u + (1 / 2 : ℝ) * (-v) = (u - v) / 2 := by ring
        rw [hmid, Real.div_rpow hsub (by norm_num)] at hconv
        have hmul : 2 * ((u - v) ^ p / (2 : ℝ) ^ p) ≤ u ^ p + (-v) ^ p := by linarith
        have hpow : (2 : ℝ) ^ (1 - p) = 2 / (2 : ℝ) ^ p := by
          rw [Real.rpow_sub (by norm_num), Real.rpow_one]
        linarith [show (2 : ℝ) ^ (1 - p) * (u - v) ^ p = 2 * ((u - v) ^ p / (2 : ℝ) ^ p) by
          rw [hpow]; ring]
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hstep := mul_le_mul_of_nonneg_right (hlt y x hxy) (sub_nonneg.mpr hxy.le)
    have hpos : 0 < y - x := sub_pos.mpr hxy
    rw [mul_assoc, ← Real.rpow_add_one hpos.ne'] at hstep
    have heq1 : |x - y| = y - x := by rw [abs_sub_comm, abs_of_pos hpos]
    have heq2 : (powSign p x - powSign p y) * (x - y) =
        (powSign p y - powSign p x) * (y - x) := by ring
    rw [heq1, heq2]
    exact hstep
  · simp [Real.zero_rpow (by linarith : p + 1 ≠ 0)]
  · have hstep := mul_le_mul_of_nonneg_right (hlt x y hyx) (sub_nonneg.mpr hyx.le)
    have hpos : 0 < x - y := sub_pos.mpr hyx
    rw [mul_assoc, ← Real.rpow_add_one hpos.ne'] at hstep
    rw [abs_of_pos hpos]
    exact hstep

/-- `HasCond0` implies `HasCond1` with `k = ((p + 1)^2 * c₂) / (p * 2^(p + 1))` and `a = 0`. -/
theorem HasCond0.hasCond1_zero {Φ : ℝ → ℝ} {p c₁ c₂ : ℝ} (hΦ : HasCond0 Φ p c₁ c₂) :
    HasCond1 Φ p (((p + 1) ^ 2 * c₂) / (p * (2 : ℝ) ^ (p + 1))) 0 := by
  have hp1 : 1 < p := hΦ.one_lt_p
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hc2 : 0 < c₂ := hΦ.c₂_pos
  have hk : 0 < ((p + 1) ^ 2 * c₂) / (p * (2 : ℝ) ^ (p + 1)) := by positivity
  refine ⟨hp1, hk, fun _ ↦ le_rfl, zero_memℓp, fun _ u v ↦ ?_⟩
  simp only [Pi.zero_apply, sub_zero]
  set M : ℝ := ((p + 1) ^ 2 / 4) * c₂
  let g : ℝ → ℝ := fun t ↦ Φ t - (M / p) * powSign p t
  have hg_diff : Differentiable ℝ g :=
    hΦ.differentiable.sub ((differentiable_powSign hp1).const_mul (M / p))
  have hg_deriv : ∀ t : ℝ, 0 ≤ deriv g t := by
    intro t
    have hg' : HasDerivAt g (deriv Φ t - (M / p) * (p * |t| ^ (p - 1))) t :=
      (hΦ.differentiable t).hasDerivAt.sub ((hasDerivAt_powSign hp1 t).const_mul (M / p))
    have hcancel : (M / p) * (p * |t| ^ (p - 1)) = M * |t| ^ (p - 1) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hp0.ne']
    rw [hg'.deriv, hcancel]
    exact sub_nonneg.mpr (hΦ.deriv_lower t)
  have hg_mono : Monotone g := monotone_of_deriv_nonneg hg_diff hg_deriv
  have hconst : ((p + 1) ^ 2 * c₂) / (p * (2 : ℝ) ^ (p + 1)) = (M / p) * (2 : ℝ) ^ (1 - p) := by
    have h2 : (2 : ℝ) ^ (1 - p) = 4 / (2 : ℝ) ^ (p + 1) := by
      have h2sub : (2 : ℝ) ^ (1 - p) = (2 : ℝ) ^ ((2 : ℝ) - (p + 1)) := by congr 1; ring
      rw [h2sub, Real.rpow_sub (by norm_num), Real.rpow_two]
      norm_num
    rw [h2]
    dsimp only [M]
    ring
  have hmono_uv : ∀ x y : ℝ, y ≤ x →
      (M / p) * (powSign p x - powSign p y) * (x - y) ≤ (Φ x - Φ y) * (x - y) := by
    intro x y hyx
    have h1 : g y ≤ g x := hg_mono hyx
    have h2 : (M / p) * (powSign p x - powSign p y) ≤ Φ x - Φ y := by
      dsimp only [g] at h1
      linarith
    exact mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hyx)
  have hM : 0 ≤ M / p := by dsimp only [M]; positivity
  rcases le_total v u with hvu | huv
  · calc (((p + 1) ^ 2 * c₂) / (p * (2 : ℝ) ^ (p + 1))) * |u - v| ^ (p + 1)
        = (M / p) * ((2 : ℝ) ^ (1 - p) * |u - v| ^ (p + 1)) := by rw [hconst, mul_assoc]
      _ ≤ (M / p) * ((powSign p u - powSign p v) * (u - v)) :=
          mul_le_mul_of_nonneg_left (powSign_sub_mul_ge hp1 u v) hM
      _ = (M / p) * (powSign p u - powSign p v) * (u - v) := by ring
      _ ≤ (Φ u - Φ v) * (u - v) := hmono_uv u v hvu
  · have hswap : (Φ u - Φ v) * (u - v) = (Φ v - Φ u) * (v - u) := by ring
    rw [hswap, abs_sub_comm u v]
    calc (((p + 1) ^ 2 * c₂) / (p * (2 : ℝ) ^ (p + 1))) * |v - u| ^ (p + 1)
        = (M / p) * ((2 : ℝ) ^ (1 - p) * |v - u| ^ (p + 1)) := by rw [hconst, mul_assoc]
      _ ≤ (M / p) * ((powSign p v - powSign p u) * (v - u)) :=
          mul_le_mul_of_nonneg_left (powSign_sub_mul_ge hp1 v u) hM
      _ = (M / p) * (powSign p v - powSign p u) * (v - u) := by ring
      _ ≤ (Φ v - Φ u) * (v - u) := hmono_uv v u huv

/-! ### Lifted Nonlinear Operators `phiMap` and `powSignMap` on `L2Z` -/

/-- The Nemytskii operator `phiMap Φ hΦ u i = Φ (u i)` on `L2Z`. -/
def phiMap {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂) (u : L2Z) : L2Z :=
  ⟨fun i ↦ Φ (u i), by
    have hC : 0 ≤ c₁ * (1 + ‖u‖ ^ (p - 1)) :=
      mul_nonneg hΦ.c₁_pos.le (add_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg _) _))
    refine memℓp_two_of_abs_le_const_mul hC (v := u) fun i ↦ ?_
    have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hΦ.one_lt_p.le
    have hui : |u i| ^ (p - 1) ≤ ‖u‖ ^ (p - 1) :=
      Real.rpow_le_rpow (abs_nonneg _) (abs_apply_le_norm u i) hp1
    have hsub := hΦ.abs_sub_le (u i) 0
    rw [hΦ.map_zero, sub_zero, abs_zero, add_zero, sub_zero] at hsub
    calc |Φ (u i)| ≤ c₁ * (1 + |u i| ^ (p - 1)) * |u i| := hsub
      _ ≤ c₁ * (1 + ‖u‖ ^ (p - 1)) * |u i| := by
        gcongr
        exact hΦ.c₁_pos.le⟩

@[simp, grind =]
theorem phiMap_apply {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂) (u : L2Z) (i : ℤ) :
    phiMap Φ hΦ u i = Φ (u i) := by rfl

/-- Local Lipschitz bound for `phiMap` on `L2Z`. -/
theorem norm_phiMap_sub_le {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂) (u v : L2Z) :
    ‖phiMap Φ hΦ u - phiMap Φ hΦ v‖ ≤ c₁ * (1 + (‖u‖ + ‖v‖) ^ (p - 1)) * ‖u - v‖ := by
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hΦ.one_lt_p.le
  have hC : 0 ≤ c₁ * (1 + (‖u‖ + ‖v‖) ^ (p - 1)) :=
    mul_nonneg hΦ.c₁_pos.le (add_nonneg zero_le_one (Real.rpow_nonneg (by positivity) _))
  refine norm_lp_le_const_mul hC fun i ↦ ?_
  have hsum : |u i| + |v i| ≤ ‖u‖ + ‖v‖ :=
    add_le_add (abs_apply_le_norm u i) (abs_apply_le_norm v i)
  have hc1 := hΦ.c₁_pos.le
  calc |(phiMap Φ hΦ u - phiMap Φ hΦ v) i| = |Φ (u i) - Φ (v i)| := rfl
    _ ≤ c₁ * (1 + (|u i| + |v i|) ^ (p - 1)) * |u i - v i| := hΦ.abs_sub_le (u i) (v i)
    _ ≤ c₁ * (1 + (‖u‖ + ‖v‖) ^ (p - 1)) * |(u - v) i| := by
      have hsub : |(u - v) i| = |u i - v i| := rfl
      rw [hsub]
      gcongr

/-- Local Lipschitz bound for `opA ∘ phiMap` on `L2Z`. -/
theorem norm_opA_phiMap_sub_le {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂) (u v : L2Z) :
    ‖opA (phiMap Φ hΦ u) - opA (phiMap Φ hΦ v)‖ ≤
      4 * c₁ * (1 + (‖u‖ + ‖v‖) ^ (p - 1)) * ‖u - v‖ := by
  rw [← map_sub]
  calc ‖opA (phiMap Φ hΦ u - phiMap Φ hΦ v)‖
      ≤ ‖opA‖ * ‖phiMap Φ hΦ u - phiMap Φ hΦ v‖ := opA.le_opNorm _
    _ ≤ 4 * (c₁ * (1 + (‖u‖ + ‖v‖) ^ (p - 1)) * ‖u - v‖) :=
        mul_le_mul norm_opA_le (norm_phiMap_sub_le Φ hΦ u v) (norm_nonneg _) (by norm_num)
    _ = 4 * c₁ * (1 + (‖u‖ + ‖v‖) ^ (p - 1)) * ‖u - v‖ := by ring

/-- Series expansion of `⟪opA (phiMap Φ hΦ u), v⟫_ℝ`. -/
theorem inner_opA_phiMap_sub_mul {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂)
    (u v : L2Z) :
    ⟪opA (phiMap Φ hΦ u), v⟫_ℝ = ∑' i : ℤ, (Φ (u (i + 1)) - Φ (u i)) * (v (i + 1) - v i) := by
  simp [inner_opA_eq_tsum]

/-- Cutoff-bilinear identity for `⟪opA (phiMap Φ hΦ u), cutoffMul χ hχ v⟫_ℝ`. -/
theorem inner_opA_phiMap_cutoff {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂)
    (u v : L2Z) (χ : ℤ → ℝ) (hχ : ∃ C : ℝ, ∀ i, |χ i| ≤ C) :
    ⟪opA (phiMap Φ hΦ u), cutoffMul χ hχ v⟫_ℝ =
      (∑' i : ℤ, (Φ (u (i + 1)) - Φ (u i)) * (χ (i + 1) - χ i) * v (i + 1)) +
        ∑' i : ℤ, χ i * (Φ (u (i + 1)) - Φ (u i)) * (v (i + 1) - v i) := by
  simpa [phiMap_apply] using inner_opA_cutoffMul (phiMap Φ hΦ u) v χ hχ

/-- Coercive lower bound for `⟪opA (phiMap Φ hΦ u), u⟫_ℝ` under `HasCond1`. -/
theorem inner_opA_phiMap_self {p c₁ c₂ k : ℝ} {a : ℤ → ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂)
    (h₁ : HasCond1 Φ p k a) (u : L2Z) :
    k * ∑' i : ℤ, |opB u i| ^ (p + 1) - ∑' i : ℤ, a i ≤ ⟪opA (phiMap Φ hΦ u), u⟫_ℝ := by
  have hp2 : 2 ≤ p + 1 := by linarith [hΦ.one_lt_p]
  have hs_pow : Summable fun i : ℤ ↦ |opB u i| ^ (p + 1) := summable_abs_rpow_of_le hp2 (opB u)
  have hs_k : Summable fun i : ℤ ↦ k * |opB u i| ^ (p + 1) := hs_pow.mul_left k
  have hs_a : Summable a := summable_of_memℓp_one_nonneg h₁.nonneg h₁.memℓp
  have hs_lhs : Summable fun i : ℤ ↦ k * |opB u i| ^ (p + 1) - a i := hs_k.sub hs_a
  have hs_rhs : Summable fun i : ℤ ↦ (Φ (u (i + 1)) - Φ (u i)) * (u (i + 1) - u i) := by
    simpa [opB_apply, phiMap_apply] using summable_mul (opB (phiMap Φ hΦ u)) (opB u)
  rw [inner_opA_phiMap_sub_mul, ← tsum_mul_left, ← hs_k.tsum_sub hs_a]
  exact hs_lhs.tsum_le_tsum (fun i ↦ by simpa [opB_apply] using h₁.mono_ineq i (u (i + 1)) (u i))
    hs_rhs

/-- Scaled coercive lower bound for `⟪opA (phiMap Φ hΦ (e • v)), e • v⟫_ℝ`. -/
theorem inner_opA_phiMap_smul_self {p c₁ c₂ k : ℝ} {a : ℤ → ℝ} (Φ : ℝ → ℝ)
    (hΦ : HasCond0 Φ p c₁ c₂) (h₁ : HasCond1 Φ p k a) {e : ℝ} (he : 0 ≤ e) (v : L2Z) :
    k * e ^ (p + 1) * ∑' i : ℤ, |opB v i| ^ (p + 1) - ∑' i : ℤ, a i ≤
      ⟪opA (phiMap Φ hΦ (e • v)), e • v⟫_ℝ := by
  have h := inner_opA_phiMap_self Φ hΦ h₁ (e • v)
  have hsmul : ∀ i : ℤ, |opB (e • v) i| ^ (p + 1) = e ^ (p + 1) * |opB v i| ^ (p + 1) := by
    intro i
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg he,
      Real.mul_rpow he (abs_nonneg _)]
  simp_rw [hsmul, tsum_mul_left] at h
  linarith

/-- Scaled coercive lower bound for `e⁻¹ * ⟪opA (phiMap Φ hΦ (e • v)), v⟫_ℝ`. -/
theorem inv_mul_inner_opA_phiMap_smul_ge {p c₁ c₂ k : ℝ} {a : ℤ → ℝ} (Φ : ℝ → ℝ)
    (hΦ : HasCond0 Φ p c₁ c₂) (h₁ : HasCond1 Φ p k a) {e : ℝ} (he : 0 < e) (v : L2Z) :
    k * e ^ (p - 1) * ∑' i : ℤ, |opB v i| ^ (p + 1) - e ^ (-2 : ℝ) * ∑' i : ℤ, a i ≤
      e⁻¹ * ⟪opA (phiMap Φ hΦ (e • v)), v⟫_ℝ := by
  have h := inner_opA_phiMap_smul_self Φ hΦ h₁ he.le v
  rw [real_inner_smul_right] at h
  have he2 : 0 < e ^ 2 := pow_pos he 2
  have hmul := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr he2.le)
  have hrhs : (e ^ 2)⁻¹ * (e * ⟪opA (phiMap Φ hΦ (e • v)), v⟫_ℝ) =
      e⁻¹ * ⟪opA (phiMap Φ hΦ (e • v)), v⟫_ℝ := by
    field_simp
  have hpow1 : (e ^ 2)⁻¹ * e ^ (p + 1) = e ^ (p - 1) := by
    rw [← Real.rpow_natCast e 2, ← Real.rpow_neg he.le, ← Real.rpow_add he]
    congr 1
    norm_num
    ring
  have hpow2 : (e ^ 2)⁻¹ = e ^ (-2 : ℝ) := by
    rw [← Real.rpow_natCast e 2, ← Real.rpow_neg he.le]
    norm_num
  rw [hrhs] at hmul
  have hlhs : k * e ^ (p - 1) * ∑' i : ℤ, |opB v i| ^ (p + 1) - e ^ (-2 : ℝ) * ∑' i : ℤ, a i =
      (e ^ 2)⁻¹ * (k * e ^ (p + 1) * ∑' i : ℤ, |opB v i| ^ (p + 1) - ∑' i : ℤ, a i) := by
    rw [mul_sub]
    congr 1
    · rw [← hpow1]
      ring
    · rw [hpow2]
  exact hlhs.symm ▸ hmul

/-- Nonnegative lower bound on `e⁻¹ * ⟪opA (phiMap Φ hΦ (e • v)), v⟫_ℝ` dropping the `|opB v|`
term. -/
theorem neg_rpow_mul_tsum_le_inv_mul_inner_opA_phiMap_smul {p c₁ c₂ k : ℝ} {a : ℤ → ℝ}
    (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂) (h₁ : HasCond1 Φ p k a) {e : ℝ} (he : 0 < e)
    (v : L2Z) :
    -(e ^ (-2 : ℝ) * ∑' i : ℤ, a i) ≤ e⁻¹ * ⟪opA (phiMap Φ hΦ (e • v)), v⟫_ℝ := by
  have h := inv_mul_inner_opA_phiMap_smul_ge Φ hΦ h₁ he v
  have hnonneg : 0 ≤ k * e ^ (p - 1) * ∑' i : ℤ, |opB v i| ^ (p + 1) :=
    mul_nonneg (mul_nonneg h₁.k_pos.le (Real.rpow_nonneg he.le _))
      (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  linarith

/-- Weighted cutoff coercivity lower bound for `e⁻¹ * ∑' i, χ i * (Φ(e v_{i+1}) - Φ(e v_i))
(v_{i+1} - v_i)` when `0 ≤ χ i ≤ 1`. -/
theorem inner_opA_phiMap_cutoff_ge {p c₁ c₂ k : ℝ} {a : ℤ → ℝ} (Φ : ℝ → ℝ)
    (hΦ : HasCond0 Φ p c₁ c₂) (h₁ : HasCond1 Φ p k a) {e : ℝ} (he : 0 < e)
    {χ : ℤ → ℝ} (hχ0 : ∀ i, 0 ≤ χ i) (hχ1 : ∀ i, χ i ≤ 1) (v : L2Z) :
    k * e ^ (p - 1) * ∑' i : ℤ, χ i * |opB v i| ^ (p + 1) -
        e ^ (-2 : ℝ) * ∑' i : ℤ, χ i * a i ≤
      e⁻¹ * ∑' i : ℤ, χ i * (Φ (e * v (i + 1)) - Φ (e * v i)) * (v (i + 1) - v i) := by
  have hp2 : 2 ≤ p + 1 := by linarith [hΦ.one_lt_p]
  have hs_pow : Summable fun i : ℤ ↦ |opB v i| ^ (p + 1) := summable_abs_rpow_of_le hp2 (opB v)
  have hs_chi_pow : Summable fun i : ℤ ↦ χ i * |opB v i| ^ (p + 1) :=
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hχ0 i) (Real.rpow_nonneg (abs_nonneg _) _))
      (fun i ↦ mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _) (hχ1 i)) hs_pow
  have hs_a : Summable a := summable_of_memℓp_one_nonneg h₁.nonneg h₁.memℓp
  have hs_chi_a : Summable fun i : ℤ ↦ χ i * a i :=
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hχ0 i) (h₁.nonneg i))
      (fun i ↦ mul_le_of_le_one_left (h₁.nonneg i) (hχ1 i)) hs_a
  have hχ_bd : ∃ C : ℝ, ∀ i, |χ i| ≤ C := ⟨1, fun i ↦ by rw [abs_of_nonneg (hχ0 i)]; exact hχ1 i⟩
  have hs_rhs : Summable fun i : ℤ ↦
      χ i * (Φ (e * v (i + 1)) - Φ (e * v i)) * (v (i + 1) - v i) := by
    have hs := summable_mul (opB (phiMap Φ hΦ (e • v))) (cutoffMul χ hχ_bd (opB v))
    refine hs.congr fun i ↦ ?_
    simp [opB_apply, phiMap_apply, cutoffMul_apply]
    ring
  have hs_lhs : Summable fun i : ℤ ↦
      k * e ^ (p - 1) * (χ i * |opB v i| ^ (p + 1)) - e ^ (-2 : ℝ) * (χ i * a i) :=
    (hs_chi_pow.mul_left _).sub (hs_chi_a.mul_left _)
  have hpt : ∀ i : ℤ,
      k * e ^ (p - 1) * (χ i * |opB v i| ^ (p + 1)) - e ^ (-2 : ℝ) * (χ i * a i) ≤
        e⁻¹ * (χ i * (Φ (e * v (i + 1)) - Φ (e * v i)) * (v (i + 1) - v i)) := by
    intro i
    have hi := h₁.mono_ineq i (e * v (i + 1)) (e * v i)
    have hsm : |e * v (i + 1) - e * v i| ^ (p + 1) = e ^ (p + 1) * |opB v i| ^ (p + 1) := by
      rw [← mul_sub, abs_mul, abs_of_pos he, Real.mul_rpow he.le (abs_nonneg _), opB_apply]
    rw [hsm] at hi
    have hi_chi := mul_le_mul_of_nonneg_left hi (hχ0 i)
    have hi_inv := mul_le_mul_of_nonneg_left hi_chi (inv_nonneg.mpr (pow_pos he 2).le)
    have hpow1 : (e ^ 2)⁻¹ * e ^ (p + 1) = e ^ (p - 1) := by
      rw [← Real.rpow_natCast e 2, ← Real.rpow_neg he.le, ← Real.rpow_add he]
      congr 1; norm_num; ring
    have hpow2 : (e ^ 2)⁻¹ = e ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast e 2, ← Real.rpow_neg he.le]; norm_num
    have hlhs : k * e ^ (p - 1) * (χ i * |opB v i| ^ (p + 1)) - e ^ (-2 : ℝ) * (χ i * a i) =
        (e ^ 2)⁻¹ * (χ i * (k * (e ^ (p + 1) * |opB v i| ^ (p + 1)) - a i)) := by
      rw [← hpow1, ← hpow2]; ring
    have hrhs : e⁻¹ * (χ i * (Φ (e * v (i + 1)) - Φ (e * v i)) * (v (i + 1) - v i)) =
        (e ^ 2)⁻¹ * (χ i * ((Φ (e * v (i + 1)) - Φ (e * v i)) * (e * v (i + 1) - e * v i))) := by
      have hne : e ≠ 0 := he.ne'; field_simp
    rw [hlhs, hrhs]; exact hi_inv
  calc k * e ^ (p - 1) * ∑' i : ℤ, χ i * |opB v i| ^ (p + 1) - e ^ (-2 : ℝ) * ∑' i : ℤ, χ i * a i
      = ∑' i : ℤ, (k * e ^ (p - 1) * (χ i * |opB v i| ^ (p + 1)) -
          e ^ (-2 : ℝ) * (χ i * a i)) := by
        rw [← tsum_mul_left, ← tsum_mul_left, ← (hs_chi_pow.mul_left _).tsum_sub
          (hs_chi_a.mul_left _)]
    _ ≤ ∑' i : ℤ, e⁻¹ * (χ i * (Φ (e * v (i + 1)) - Φ (e * v i)) * (v (i + 1) - v i)) :=
        hs_lhs.tsum_le_tsum hpt (hs_rhs.mul_left _)
    _ = e⁻¹ * ∑' i : ℤ, χ i * (Φ (e * v (i + 1)) - Φ (e * v i)) * (v (i + 1) - v i) :=
        tsum_mul_left

private lemma young_rpow_mul {p : ℝ} (hp : 1 < p) (x y : ℝ) :
    |x| ^ p * |y| ≤ (p / (p + 1)) * |x| ^ (p + 1) + (1 / (p + 1)) * |y| ^ (p + 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1_ne : p + 1 ≠ 0 := by linarith
  have hconj : ((p + 1) / p).HolderConjugate (p + 1) := by
    refine Real.holderConjugate_iff.mpr ⟨by rw [lt_div_iff₀ hp0]; linarith, by field_simp⟩
  have hy := Real.young_inequality_of_nonneg (Real.rpow_nonneg (abs_nonneg x) p) (abs_nonneg y)
    hconj
  rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp0.ne'] at hy
  calc |x| ^ p * |y| ≤ |x| ^ (p + 1) / ((p + 1) / p) + |y| ^ (p + 1) / (p + 1) := hy
    _ = (p / (p + 1)) * |x| ^ (p + 1) + (1 / (p + 1)) * |y| ^ (p + 1) := by field_simp

/-- Cutoff commutator estimate when `|χ (i + 1) - χ i| ≤ δ`. -/
theorem abs_tsum_diff_phiMap_cutoff_le {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂)
    {e δ : ℝ} (he : 0 ≤ e) (hδ : 0 ≤ δ) {χ : ℤ → ℝ}
    (hχ_lip : ∀ i : ℤ, |χ (i + 1) - χ i| ≤ δ) (v : L2Z) :
    |∑' i : ℤ, (Φ (e * v (i + 1)) - Φ (e * v i)) * (χ (i + 1) - χ i) * v (i + 1)| ≤
      2 * δ * c₁ * (e * ‖v‖ ^ 2 + e ^ p * ∑' i : ℤ, |v i| ^ (p + 1)) := by
  have hp1 : 1 < p := hΦ.one_lt_p
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hs_v2 : Summable fun i : ℤ ↦ (v i) ^ 2 := summable_sq v
  have hs_v2_shift : Summable fun i : ℤ ↦ (v (i + 1)) ^ 2 :=
    (Equiv.summable_iff (Equiv.addRight (1 : ℤ))).2 hs_v2
  have hs_vp : Summable fun i : ℤ ↦ |v i| ^ (p + 1) := summable_abs_rpow_of_le (by linarith) v
  have hs_vp_shift : Summable fun i : ℤ ↦ |v (i + 1)| ^ (p + 1) :=
    (Equiv.summable_iff (Equiv.addRight (1 : ℤ))).2 hs_vp
  let bound : ℤ → ℝ := fun i ↦ δ * c₁ * (e * (v (i + 1)) ^ 2 +
    e * ((v i) ^ 2 + (v (i + 1)) ^ 2) / 2 + e ^ p * (|v (i + 1)| ^ (p + 1) +
      ((p / (p + 1)) * |v i| ^ (p + 1) + (1 / (p + 1)) * |v (i + 1)| ^ (p + 1))))
  have hs_bound : Summable bound :=
    (((hs_v2_shift.mul_left e).add (((hs_v2.add hs_v2_shift).mul_left e).div_const 2)).add
      ((hs_vp_shift.add ((hs_vp.mul_left (p / (p + 1))).add
        (hs_vp_shift.mul_left (1 / (p + 1))))).mul_left (e ^ p))).mul_left (δ * c₁)
  let dχ : ℤ → ℝ := fun i ↦ χ (i + 1) - χ i
  have hs_series : Summable fun i : ℤ ↦
      (Φ (e * v (i + 1)) - Φ (e * v i)) * (χ (i + 1) - χ i) * v (i + 1) := by
    simpa [opB_apply, phiMap_apply, cutoffMul_apply, shiftL2Z_apply, dχ, mul_assoc] using
      summable_mul (opB (phiMap Φ hΦ (e • v))) (cutoffMul dχ ⟨δ, hχ_lip⟩ (shiftL2Z 1 v))
  have hpt : ∀ i : ℤ,
      |(Φ (e * v (i + 1)) - Φ (e * v i)) * (χ (i + 1) - χ i) * v (i + 1)| ≤ bound i := by
    intro i
    have h1 := hΦ.abs_le (e * v (i + 1))
    have h2 := hΦ.abs_le (e * v i)
    rw [abs_mul, abs_of_nonneg he, Real.mul_rpow he (abs_nonneg _)] at h1 h2
    have hdiff : |Φ (e * v (i + 1)) - Φ (e * v i)| ≤
        c₁ * (e * |v (i + 1)| + e ^ p * |v (i + 1)| ^ p + e * |v i| + e ^ p * |v i| ^ p) :=
      (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    have hprod1 : |v (i + 1)| * |v (i + 1)| = (v (i + 1)) ^ 2 := by rw [← sq, sq_abs]
    have hprod2 : |v i| * |v (i + 1)| ≤ ((v i) ^ 2 + (v (i + 1)) ^ 2) / 2 := by
      nlinarith [sq_abs (v i), sq_abs (v (i + 1)), sq_nonneg (|v i| - |v (i + 1)|)]
    have hprod3 : |v (i + 1)| ^ p * |v (i + 1)| = |v (i + 1)| ^ (p + 1) := by
      rcases eq_or_ne (v (i + 1)) 0 with h0 | h0
      · simp [h0, Real.zero_rpow hp0.ne', Real.zero_rpow (by linarith : p + 1 ≠ 0)]
      · rw [← Real.rpow_add_one (abs_pos.mpr h0).ne']
    have hprod4 := young_rpow_mul hp1 (v i) (v (i + 1))
    have hc1 := hΦ.c₁_pos.le
    have hdiff_nonneg : 0 ≤ c₁ *
        (e * |v (i + 1)| + e ^ p * |v (i + 1)| ^ p + e * |v i| + e ^ p * |v i| ^ p) := by
      positivity
    have hep : 0 ≤ e ^ p := Real.rpow_nonneg he p
    have hδc : 0 ≤ δ * c₁ := mul_nonneg hδ hc1
    calc |(Φ (e * v (i + 1)) - Φ (e * v i)) * (χ (i + 1) - χ i) * v (i + 1)|
        = |Φ (e * v (i + 1)) - Φ (e * v i)| * |χ (i + 1) - χ i| * |v (i + 1)| := by
          rw [abs_mul, abs_mul]
      _ ≤ c₁ * (e * |v (i + 1)| + e ^ p * |v (i + 1)| ^ p + e * |v i| + e ^ p * |v i| ^ p) *
            δ * |v (i + 1)| := by gcongr; exact hχ_lip i
      _ = δ * c₁ * (e * (|v (i + 1)| * |v (i + 1)|) + e * (|v i| * |v (i + 1)|) +
            e ^ p * (|v (i + 1)| ^ p * |v (i + 1)| + |v i| ^ p * |v (i + 1)|)) := by ring
      _ ≤ bound i := by
          dsimp only [bound]
          rw [hprod1, hprod3, mul_div_assoc e]
          gcongr
  have hshift_v2 : ∑' i : ℤ, (v (i + 1)) ^ 2 = ∑' i : ℤ, (v i) ^ 2 :=
    (Equiv.addRight (1 : ℤ)).tsum_eq (fun i ↦ (v i) ^ 2)
  have hshift_vp : ∑' i : ℤ, |v (i + 1)| ^ (p + 1) = ∑' i : ℤ, |v i| ^ (p + 1) :=
    (Equiv.addRight (1 : ℤ)).tsum_eq (fun i ↦ |v i| ^ (p + 1))
  have htsum : ∑' i : ℤ, bound i =
      2 * δ * c₁ * (e * ‖v‖ ^ 2 + e ^ p * ∑' i : ℤ, |v i| ^ (p + 1)) := by
    dsimp only [bound]
    rw [tsum_mul_left, Summable.tsum_add
      ((hs_v2_shift.mul_left e).add (((hs_v2.add hs_v2_shift).mul_left e).div_const 2))
      ((hs_vp_shift.add ((hs_vp.mul_left (p / (p + 1))).add
        (hs_vp_shift.mul_left (1 / (p + 1))))).mul_left (e ^ p))]
    rw [Summable.tsum_add (hs_v2_shift.mul_left e)
      (((hs_v2.add hs_v2_shift).mul_left e).div_const 2)]
    rw [tsum_mul_left, tsum_div_const, tsum_mul_left, hs_v2.tsum_add hs_v2_shift, hshift_v2]
    rw [tsum_mul_left, hs_vp_shift.tsum_add ((hs_vp.mul_left _).add (hs_vp_shift.mul_left _)),
      (hs_vp.mul_left _).tsum_add (hs_vp_shift.mul_left _), tsum_mul_left, tsum_mul_left,
      hshift_vp, norm_sq_eq_tsum]
    have hp1_ne : p + 1 ≠ 0 := by linarith
    field_simp
    ring
  calc |∑' i : ℤ, (Φ (e * v (i + 1)) - Φ (e * v i)) * (χ (i + 1) - χ i) * v (i + 1)|
      ≤ ∑' i : ℤ, |(Φ (e * v (i + 1)) - Φ (e * v i)) * (χ (i + 1) - χ i) * v (i + 1)| :=
        norm_tsum_le_tsum_norm (f := fun i : ℤ ↦
          (Φ (e * v (i + 1)) - Φ (e * v i)) * (χ (i + 1) - χ i) * v (i + 1)) hs_series.abs
    _ ≤ ∑' i : ℤ, bound i := hs_series.abs.tsum_le_tsum hpt hs_bound
    _ = 2 * δ * c₁ * (e * ‖v‖ ^ 2 + e ^ p * ∑' i : ℤ, |v i| ^ (p + 1)) := htsum

/-- The lifted porous-medium power nonlinearity `u ↦ (|u i|^(p - 1) * u i)_i` on `L2Z`. -/
def powSignMap (p : ℝ) (hp : 1 < p) (u : L2Z) : L2Z :=
  phiMap (powSign p) (hasCond0_powSign hp) u

@[simp, grind =]
theorem powSignMap_apply (p : ℝ) (hp : 1 < p) (u : L2Z) (i : ℤ) :
    powSignMap p hp u i = |u i| ^ (p - 1) * u i := by rfl

theorem powSignMap_apply_eq_powSign (p : ℝ) (hp : 1 < p) (u : L2Z) (i : ℤ) :
    powSignMap p hp u i = powSign p (u i) := by rfl

/-- Local Lipschitz bound for `powSignMap` on `L2Z`. -/
theorem norm_powSignMap_sub_le (p : ℝ) (hp : 1 < p) (u v : L2Z) :
    ‖powSignMap p hp u - powSignMap p hp v‖ ≤ p * (max ‖u‖ ‖v‖) ^ (p - 1) * ‖u - v‖ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp.le
  have hC : 0 ≤ p * (max ‖u‖ ‖v‖) ^ (p - 1) :=
    mul_nonneg hp0.le (Real.rpow_nonneg (le_max_of_le_left (norm_nonneg _)) _)
  refine norm_lp_le_const_mul hC fun i ↦ ?_
  have hmax : max |u i| |v i| ≤ max ‖u‖ ‖v‖ :=
    max_le_max (abs_apply_le_norm u i) (abs_apply_le_norm v i)
  calc |(powSignMap p hp u - powSignMap p hp v) i|
      = |powSign p (u i) - powSign p (v i)| := by rfl
    _ ≤ p * (max |u i| |v i|) ^ (p - 1) * |u i - v i| := powSign_abs_sub_le hp (u i) (v i)
    _ ≤ p * (max ‖u‖ ‖v‖) ^ (p - 1) * |(u - v) i| := by
      have hsub : |(u - v) i| = |u i - v i| := rfl
      rw [hsub]
      gcongr

/-- Coercivity identity `⟪powSignMap p hp u, u⟫_ℝ = ∑' i, |u i| ^ (p + 1)`. -/
theorem inner_powSignMap_self (p : ℝ) (hp : 1 < p) (u : L2Z) :
    ⟪powSignMap p hp u, u⟫_ℝ = ∑' i : ℤ, |u i| ^ (p + 1) := by
  rw [inner_eq_tsum]
  refine tsum_congr fun i ↦ ?_
  rw [powSignMap_apply]
  rcases eq_or_ne (u i) 0 with h0 | h0
  · simp [h0, Real.zero_rpow (by linarith : p + 1 ≠ 0)]
  · have hpos : 0 < |u i| := abs_pos.mpr h0
    calc (|u i| ^ (p - 1) * u i) * u i
        = |u i| ^ (p - 1) * (u i * u i) := by ring
      _ = |u i| ^ (p - 1) * |u i| ^ (2 : ℝ) := by
        rw [← sq, ← sq_abs, ← Real.rpow_natCast]; norm_num
      _ = |u i| ^ ((p - 1) + 2) := (Real.rpow_add hpos _ _).symm
      _ = |u i| ^ (p + 1) := by congr 1; ring

/-- Monotonicity of `powSignMap` in `L2Z`: `0 ≤ ⟪powSignMap p hp u - powSignMap p hp v, u - v⟫_ℝ`.
-/
theorem inner_powSignMap_sub_nonneg (p : ℝ) (hp : 1 < p) (u v : L2Z) :
    0 ≤ ⟪powSignMap p hp u - powSignMap p hp v, u - v⟫_ℝ := by
  rw [inner_eq_tsum]
  refine tsum_nonneg fun i ↦ ?_
  have h := powSign_sub_mul_ge hp (u i) (v i)
  have h0 : 0 ≤ (2 : ℝ) ^ (1 - p) * |u i - v i| ^ (p + 1) :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (abs_nonneg _) _)
  exact h0.trans h

end Papers.arxiv_1409_5938
