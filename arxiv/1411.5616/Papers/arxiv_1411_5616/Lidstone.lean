module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas R. Anderson, "Positive Green's
   functions for some fractional-order boundary value problems", arXiv:1411.5616v1,
   https://arxiv.org/abs/1411.5616. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1411_5616.ConformableCalculus

import Papers.arxiv_1411_5616.CantileverBeam
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Four Iterated Fractional Derivatives: Lidstone BVP

Formalizes the second half of Section 4 of Douglas R. Anderson, "Positive Green's functions for some
fractional-order boundary value problems" (`arXiv:1411.5616v1`), covering the four-term iterated
conformable Lidstone boundary value problem on $[0, 1]$ under standard Lean axioms.

## Main declarations

* `fourthCauchy`, `fourthCauchy_eq`, `lidstoneAuxU`, `lidstoneAuxU_add_fourthCauchy`,
  `lidstoneGreen`, `lidstoneGreen_symm`, `continuousOn_lidstoneGreen`:
  the fourth-order Cauchy function, auxiliary kernel $u(t, s)$, symmetric Lidstone Green's kernel,
  boundary vanishing, joint continuity on $[0, 1]^2$, and gluing identity.
* `IsLidstoneBVPSolution`, `IsLidstoneGreensFunction`, `lidstoneGreenOp`,
  `isLidstoneBVPSolution_lidstoneGreenOp`, `isLidstoneBVPSolution_iff_eqOn_lidstoneGreenOp`,
  `isLidstoneGreensFunction_lidstoneGreen`, `isLidstoneGreensFunction_iff_eqOn`:
  Theorem 4.3 (solution representation, uniqueness, and kernel characterization for the
  fractional Lidstone BVP).
* `lidstoneAuxU_ge`, `lidstoneGreen_nonneg_of_mem_Icc`, `lidstoneGreen_pos_of_mem_Ioo`:
  Theorem 4.4 (strict positivity of the Lidstone Green's kernel on $(0, 1)^2$ and nonnegativity
  on $[0, 1]^2$).

## Source correspondence

* `main.tex` (`arXiv:1411.5616v1`), Section 4:
  * Eqs. (4.6)–(4.10), Theorem 4.3: `fourthCauchy`,
    `fourthCauchy_eq`, `lidstoneAuxU`, `lidstoneAuxU_add_fourthCauchy`, `lidstoneGreen`,
    `lidstoneGreen_symm`, `IsLidstoneBVPSolution`, `IsLidstoneGreensFunction`, `lidstoneGreenOp`,
    `isLidstoneBVPSolution_lidstoneGreenOp`, `isLidstoneBVPSolution_iff_eqOn_lidstoneGreenOp`,
    `isLidstoneGreensFunction_lidstoneGreen`, `isLidstoneGreensFunction_iff_eqOn`.
  * Theorem 4.4: `lidstoneAuxU_ge`, `lidstoneGreen_nonneg_of_mem_Icc`,
    `lidstoneGreen_pos_of_mem_Ioo`.
-/

@[expose] public section

namespace Papers.arxiv_1411_5616

open Filter Set
open scoped Topology

private theorem integral_rpow_sub_one {r a b : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ x in a..b, x ^ (r - 1)) = (b ^ r - a ^ r) / r := by
  have hle : ∀ u v : ℝ, 0 ≤ u → u ≤ v → (∫ x in u..v, x ^ (r - 1)) = (v ^ r - u ^ r) / r :=
    fun u v hu huv ↦ by
    have hf : ContinuousOn (fun x : ℝ ↦ x ^ r / r) (Set.uIcc u v) := by
      rw [Set.uIcc_of_le huv]
      exact ((continuous_id.rpow_const fun _ ↦ Or.inr hr.le).div_const r).continuousOn
    have hd : ∀ x ∈ Set.Ioo (min u v) (max u v),
        HasDerivWithinAt (fun x : ℝ ↦ x ^ r / r) (x ^ (r - 1)) (Set.Ioi x) x := fun x hx ↦ by
      rw [min_eq_left huv, max_eq_right huv] at hx
      have hx0 : x ≠ 0 := (lt_of_le_of_lt hu hx.1).ne'
      have h1 := ((Real.hasDerivAt_rpow_const (p := r) (Or.inl hx0)).div_const r).hasDerivWithinAt
        (s := Set.Ioi x)
      convert h1 using 1; field_simp [hr.ne']
    have hi : IntervalIntegrable (fun x : ℝ ↦ x ^ (r - 1)) MeasureTheory.volume u v :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right hf hd hi]; ring
  rcases le_total a b with hab | hba
  · exact hle a b ha hab
  · rw [intervalIntegral.integral_symm b a, hle b a hb hba]; ring

private noncomputable def powIntL (r : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, h s * s ^ (r - 1)


/-! ### 1. Fractional Lidstone: Cauchy Function and Green's Kernel
(`main.tex` Eqs. (4.8)–(4.10)) -/

/-- Fourth-order iterated conformable Cauchy function. -/
noncomputable def fourthCauchy (α β γ t s : ℝ) : ℝ :=
  (1 / γ) * ∫ τ in s..t, ∫ ξ in s..τ, (ξ ^ γ - s ^ γ) * ξ ^ (β - 1) * τ ^ (α - 1)

/-- Definitional unfolding formula for `fourthCauchy`. -/
theorem fourthCauchy_def (α β γ t s : ℝ) :
    fourthCauchy α β γ t s =
      (1 / γ) * ∫ τ in s..t, ∫ ξ in s..τ, (ξ ^ γ - s ^ γ) * ξ ^ (β - 1) * τ ^ (α - 1) := rfl

/-- Pointwise evaluation formula for `fourthCauchy`. -/
@[simp, grind =] theorem fourthCauchy_apply (α β γ t s : ℝ) :
    fourthCauchy α β γ t s =
      (1 / γ) * ∫ τ in s..t, ∫ ξ in s..τ, (ξ ^ γ - s ^ γ) * ξ ^ (β - 1) * τ ^ (α - 1) := rfl

/-- Diagonal vanishing: `fourthCauchy α β γ s s = 0`. -/
theorem fourthCauchy_diag (α β γ s : ℝ) : fourthCauchy α β γ s s = 0 := by
  simp [fourthCauchy]

/-- Closed-form evaluation of `fourthCauchy α β γ t s` for `0 < α, β, γ` and `0 ≤ t, s`. -/
theorem fourthCauchy_eq {α β γ t s : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (ht : 0 ≤ t) (hs : 0 ≤ s) :
    fourthCauchy α β γ t s =
      (t ^ (α + β + γ) - s ^ (α + β + γ)) / (γ * (β + γ) * (α + β + γ)) -
        s ^ γ * (t ^ (α + β) - s ^ (α + β)) / (β * γ * (α + β)) +
        s ^ (β + γ) * (t ^ α - s ^ α) / (α * β * (β + γ)) := by
  have hne : α ≠ 0 ∧ β ≠ 0 ∧ γ ≠ 0 ∧ α + β ≠ 0 ∧ β + γ ≠ 0 ∧ α + β + γ ≠ 0 :=
    ⟨hα.ne', hβ.ne', hγ.ne', by linarith, by linarith, by linarith⟩
  have hinner : ∀ τ : ℝ, 0 < τ →
      (∫ ξ in s..τ, (ξ ^ γ - s ^ γ) * ξ ^ (β - 1) * τ ^ (α - 1)) =
        (τ ^ (α + β + γ - 1) / (β + γ) - (s ^ γ / β) * τ ^ (α + β - 1)) +
          (s ^ (β + γ) * γ / (β * (β + γ))) * τ ^ (α - 1) := fun τ hτ ↦ by
    rw [intervalIntegral.integral_mul_const]
    have hcongr : (∫ ξ in s..τ, (ξ ^ γ - s ^ γ) * ξ ^ (β - 1)) =
        ∫ ξ in s..τ, (ξ ^ (β + γ - 1) - s ^ γ * ξ ^ (β - 1)) :=
      intervalIntegral.integral_congr_ae <| Filter.Eventually.of_forall fun ξ hξ ↦ by
        have hpos : 0 < ξ := (le_min hs hτ.le).trans_lt hξ.1
        rw [sub_mul, show ξ ^ γ * ξ ^ (β - 1) = ξ ^ (β + γ - 1) by
          rw [← Real.rpow_add hpos]; congr 1; ring]
    rw [hcongr, intervalIntegral.integral_sub
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _),
      intervalIntegral.integral_const_mul, integral_rpow_sub_one (by linarith) hs hτ.le,
      integral_rpow_sub_one hβ hs hτ.le]
    have hsb := rpow_mul_rpow_of_nonneg hs hne.2.2.1 (by linarith : γ + β ≠ 0) (c := β)
    rw [show γ + β = β + γ by ring] at hsb
    have h1 : τ ^ (β + γ) * τ ^ (α - 1) = τ ^ (α + β + γ - 1) := by
      rw [← Real.rpow_add hτ]; congr 1; ring
    have h2 : τ ^ β * τ ^ (α - 1) = τ ^ (α + β - 1) := by
      rw [← Real.rpow_add hτ]; congr 1; ring
    calc
      _ = (τ ^ (β + γ) * τ ^ (α - 1)) / (β + γ) - s ^ γ * (τ ^ β * τ ^ (α - 1)) / β +
            (s ^ γ * s ^ β / β - s ^ (β + γ) / (β + γ)) * τ ^ (α - 1) := by
        field_simp [hne.2.1, hne.2.2.2.2.1]; ring
      _ = _ := by rw [h1, h2, hsb]; field_simp [hne.2.1, hne.2.2.2.2.1]; ring
  rw [fourthCauchy_apply]
  have hout : (∫ τ in s..t, ∫ ξ in s..τ, (ξ ^ γ - s ^ γ) * ξ ^ (β - 1) * τ ^ (α - 1)) =
      ∫ τ in s..t, ((τ ^ (α + β + γ - 1) / (β + γ) - (s ^ γ / β) * τ ^ (α + β - 1)) +
        (s ^ (β + γ) * γ / (β * (β + γ))) * τ ^ (α - 1)) :=
    intervalIntegral.integral_congr_ae <| Filter.Eventually.of_forall fun τ hτ ↦
      hinner τ ((le_min hs ht).trans_lt hτ.1)
  rw [hout, intervalIntegral.integral_add
    (((intervalIntegral.intervalIntegrable_rpow' (by linarith)).div_const _).sub
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _))
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _),
    intervalIntegral.integral_sub
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).div_const _)
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _),
    intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_rpow_sub_one (by linarith) hs ht,
    integral_rpow_sub_one (by linarith) hs ht, integral_rpow_sub_one hα hs ht]
  field_simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2]

/-- Auxiliary kernel function `u(t, s)` for the fractional Lidstone problem. -/
noncomputable def lidstoneAuxU (α β t s : ℝ) : ℝ :=
  (t ^ α / (α * β * (α + β) * (2 * α + β))) *
    (2 * α * s ^ α * (1 - s ^ β) - β * (1 - s ^ α) * (t ^ (α + β) + s ^ (α + β)))

/-- Definitional unfolding formula for `lidstoneAuxU`. -/
theorem lidstoneAuxU_def (α β t s : ℝ) :
    lidstoneAuxU α β t s =
      (t ^ α / (α * β * (α + β) * (2 * α + β))) *
        (2 * α * s ^ α * (1 - s ^ β) - β * (1 - s ^ α) * (t ^ (α + β) + s ^ (α + β))) := rfl

/-- Pointwise evaluation formula for `lidstoneAuxU`. -/
@[simp, grind =] theorem lidstoneAuxU_apply (α β t s : ℝ) :
    lidstoneAuxU α β t s =
      (t ^ α / (α * β * (α + β) * (2 * α + β))) *
        (2 * α * s ^ α * (1 - s ^ β) - β * (1 - s ^ α) * (t ^ (α + β) + s ^ (α + β))) := rfl

@[simp high] theorem lidstoneAuxU_zero_left {α β : ℝ} (hα : α ≠ 0) (s : ℝ) :
    lidstoneAuxU α β 0 s = 0 := by
  simp [lidstoneAuxU, Real.zero_rpow hα]

@[simp high] theorem lidstoneAuxU_one_right (α β t : ℝ) : lidstoneAuxU α β t 1 = 0 := by
  simp [lidstoneAuxU]

/-- Fundamental gluing identity `u(t, s) + x(t, s) = u(s, t)` linking `lidstoneAuxU` and
`fourthCauchy` with `γ = α`. -/
theorem lidstoneAuxU_add_fourthCauchy {α β t s : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ht : 0 ≤ t) (hs : 0 ≤ s) :
    lidstoneAuxU α β t s + fourthCauchy α β α t s = lidstoneAuxU α β s t := by
  rw [fourthCauchy_eq hα hβ hα ht hs, lidstoneAuxU_apply, lidstoneAuxU_apply]
  have hne : α ≠ 0 ∧ β ≠ 0 ∧ α + β ≠ 0 ∧ 2 * α + β ≠ 0 :=
    ⟨hα.ne', hβ.ne', by linarith, by linarith⟩
  have ht2 : t ^ (α + β + α) = t ^ α * t ^ (α + β) := by
    simpa [show α + (α + β) = α + β + α by ring] using
      (rpow_mul_rpow_of_nonneg ht hne.1 (by linarith) (c := α + β)).symm
  have hs2 : s ^ (α + β + α) = s ^ α * s ^ (α + β) := by
    simpa [show α + (α + β) = α + β + α by ring] using
      (rpow_mul_rpow_of_nonneg hs hne.1 (by linarith) (c := α + β)).symm
  have htab : t ^ (α + β) = t ^ α * t ^ β :=
    (rpow_mul_rpow_of_nonneg ht hne.1 hne.2.2.1 (c := β)).symm
  have hsab : s ^ (α + β) = s ^ α * s ^ β :=
    (rpow_mul_rpow_of_nonneg hs hne.1 hne.2.2.1 (c := β)).symm
  rw [show β + α = α + β by ring, ht2, hs2, htab, hsab]
  field_simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2]; ring

/-- Symmetric Green's kernel for the four-term fractional Lidstone problem (`0 < α, β`). -/
noncomputable def lidstoneGreen (α β t s : ℝ) : ℝ :=
  if t ≤ s then lidstoneAuxU α β t s else lidstoneAuxU α β s t

/-- Definitional unfolding formula for `lidstoneGreen`. -/
theorem lidstoneGreen_def (α β t s : ℝ) :
    lidstoneGreen α β t s =
      if t ≤ s then lidstoneAuxU α β t s else lidstoneAuxU α β s t := rfl

/-- Evaluation of `lidstoneGreen` on `t ≤ s`. -/
theorem lidstoneGreen_of_le (α β : ℝ) {t s : ℝ} (hts : t ≤ s) :
    lidstoneGreen α β t s = lidstoneAuxU α β t s := by simp [lidstoneGreen_def, hts]

/-- Evaluation of `lidstoneGreen` on `s ≤ t`. -/
theorem lidstoneGreen_of_ge (α β : ℝ) {t s : ℝ} (hst : s ≤ t) :
    lidstoneGreen α β t s = lidstoneAuxU α β s t := by
  by_cases hts : t ≤ s
  · rw [le_antisymm hst hts, lidstoneGreen_of_le α β le_rfl]
  · simp [lidstoneGreen_def, hts]

/-- Symmetry of `lidstoneGreen`: `lidstoneGreen α β t s = lidstoneGreen α β s t`. -/
theorem lidstoneGreen_symm (α β t s : ℝ) : lidstoneGreen α β t s = lidstoneGreen α β s t := by
  rcases le_total t s with hts | hst
  · rw [lidstoneGreen_of_le α β hts, lidstoneGreen_of_ge α β hts]
  · rw [lidstoneGreen_of_ge α β hst, lidstoneGreen_of_le α β hst]

@[simp] theorem lidstoneGreen_zero_left (α β : ℝ) {s : ℝ} (hα : 0 < α) (hs : 0 ≤ s) :
    lidstoneGreen α β 0 s = 0 := by rw [lidstoneGreen_of_le α β hs, lidstoneAuxU_zero_left hα.ne']

@[simp] theorem lidstoneGreen_zero_right (α β : ℝ) {t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    lidstoneGreen α β t 0 = 0 := by rw [lidstoneGreen_symm, lidstoneGreen_zero_left α β hα ht]

@[simp] theorem lidstoneGreen_one_left (α β : ℝ) {s : ℝ} (hs : s ≤ 1) :
    lidstoneGreen α β 1 s = 0 := by rw [lidstoneGreen_of_ge α β hs, lidstoneAuxU_one_right]

@[simp] theorem lidstoneGreen_one_right (α β : ℝ) {t : ℝ} (ht : t ≤ 1) :
    lidstoneGreen α β t 1 = 0 := by rw [lidstoneGreen_symm, lidstoneGreen_one_left α β ht]

/-- Joint continuity of `lidstoneGreen α β` on `Set.Icc 0 1 ×ˢ Set.Icc 0 1`. -/
theorem continuousOn_lidstoneGreen {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ContinuousOn (Function.uncurry (lidstoneGreen α β)) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
  have hcU : Continuous (fun p : ℝ × ℝ ↦ lidstoneAuxU α β p.1 p.2) := by
    simp only [lidstoneAuxU_apply]
    exact (((continuous_fst.rpow_const fun _ ↦ Or.inr hα.le).div_const _).mul
      (((continuous_const.mul (continuous_snd.rpow_const fun _ ↦ Or.inr hα.le)).mul
        (continuous_const.sub (continuous_snd.rpow_const fun _ ↦ Or.inr hβ.le))).sub
        ((continuous_const.mul (continuous_const.sub
          (continuous_snd.rpow_const fun _ ↦ Or.inr hα.le))).mul
          ((continuous_fst.rpow_const fun _ ↦ Or.inr (by linarith)).add
            (continuous_snd.rpow_const fun _ ↦ Or.inr (by linarith))))))
  exact continuousOn_triangle_kernel hcU (hcU.comp continuous_swap)
    (fun t s _ hts ↦ lidstoneGreen_of_le α β hts)
    fun t s _ hst ↦ lidstoneGreen_of_ge α β hst

/-! ### 2. Theorem 4.3: Fractional Lidstone BVP and Green's Operator -/

/-- `x : ℝ → ℝ` solves the four-term fractional Lidstone BVP
`D^β D^α D^β D^α x = h` on `[0, 1]` with `x 0 = D^β D^α x 0 = x 1 = D^β D^α x 1 = 0`. -/
def IsLidstoneBVPSolution (α β : ℝ) (h x : ℝ → ℝ) : Prop :=
  ContinuousOn x (Set.Icc 0 1) ∧ (∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt α x t) ∧
    ContinuousOn (conformableDerivIcc α x) (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt β (conformableDerivIcc α x) t) ∧
    ContinuousOn (conformableDerivIcc β (conformableDerivIcc α x)) (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc 0 1,
      ConformableDiffIccAt α (conformableDerivIcc β (conformableDerivIcc α x)) t) ∧
    ContinuousOn
      (conformableDerivIcc α (conformableDerivIcc β (conformableDerivIcc α x))) (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc 0 1, HasConformableDerivIccAt β
      (conformableDerivIcc α (conformableDerivIcc β (conformableDerivIcc α x))) (h t) t) ∧
    x 0 = 0 ∧ conformableDerivIcc β (conformableDerivIcc α x) 0 = 0 ∧
    x 1 = 0 ∧ conformableDerivIcc β (conformableDerivIcc α x) 1 = 0

/-- Definitional characterization of `IsLidstoneBVPSolution`. -/
theorem isLidstoneBVPSolution_def (α β : ℝ) (h x : ℝ → ℝ) :
    IsLidstoneBVPSolution α β h x ↔
      ContinuousOn x (Set.Icc 0 1) ∧ (∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt α x t) ∧
        ContinuousOn (conformableDerivIcc α x) (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt β (conformableDerivIcc α x) t) ∧
        ContinuousOn (conformableDerivIcc β (conformableDerivIcc α x)) (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc 0 1,
          ConformableDiffIccAt α (conformableDerivIcc β (conformableDerivIcc α x)) t) ∧
        ContinuousOn (conformableDerivIcc α (conformableDerivIcc β (conformableDerivIcc α x)))
          (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc 0 1, HasConformableDerivIccAt β
          (conformableDerivIcc α (conformableDerivIcc β (conformableDerivIcc α x))) (h t) t) ∧
        x 0 = 0 ∧ conformableDerivIcc β (conformableDerivIcc α x) 0 = 0 ∧
        x 1 = 0 ∧ conformableDerivIcc β (conformableDerivIcc α x) 1 = 0 := Iff.rfl

/-- Equational characterization of `IsLidstoneBVPSolution` for `grind`. -/
@[grind =] theorem isLidstoneBVPSolution_iff (α β : ℝ) (h x : ℝ → ℝ) :
    IsLidstoneBVPSolution α β h x ↔
      ContinuousOn x (Set.Icc 0 1) ∧ (∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt α x t) ∧
        ContinuousOn (conformableDerivIcc α x) (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt β (conformableDerivIcc α x) t) ∧
        ContinuousOn (conformableDerivIcc β (conformableDerivIcc α x)) (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc 0 1,
          ConformableDiffIccAt α (conformableDerivIcc β (conformableDerivIcc α x)) t) ∧
        ContinuousOn (conformableDerivIcc α (conformableDerivIcc β (conformableDerivIcc α x)))
          (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc 0 1, HasConformableDerivIccAt β
          (conformableDerivIcc α (conformableDerivIcc β (conformableDerivIcc α x))) (h t) t) ∧
        x 0 = 0 ∧ conformableDerivIcc β (conformableDerivIcc α x) 0 = 0 ∧
        x 1 = 0 ∧ conformableDerivIcc β (conformableDerivIcc α x) 1 = 0 := Iff.rfl

/-- Locality of `IsLidstoneBVPSolution` under equality on `Set.Icc 0 1`. -/
theorem IsLidstoneBVPSolution.congr_of_eqOn {α β : ℝ} {h₁ h₂ x₁ x₂ : ℝ → ℝ}
    (hh : Set.EqOn h₁ h₂ (Set.Icc 0 1)) (hx : Set.EqOn x₁ x₂ (Set.Icc 0 1))
    (hsol : IsLidstoneBVPSolution α β h₁ x₁) : IsLidstoneBVPSolution α β h₂ x₂ := by
  rcases hsol with ⟨hcx, hd₁, hcd₁, hd₂, hcd₂, hd₃, hcd₃, hd₄, b0, b1, b2, b3⟩
  obtain ⟨hode, _, heq₂, _⟩ :=
    fourIteratedODE_congr_of_eqOn hh hx hcx hd₁ hcd₁ hd₂ hcd₂ hd₃ hcd₃ hd₄
  refine ⟨hode.1, hode.2.1, hode.2.2.1, hode.2.2.2.1, hode.2.2.2.2.1, hode.2.2.2.2.2.1,
    hode.2.2.2.2.2.2.1, hode.2.2.2.2.2.2.2, ?_, ?_, ?_, ?_⟩
  · rw [← hx (left_mem_Icc.mpr zero_le_one), b0]
  · rw [← heq₂ (left_mem_Icc.mpr zero_le_one), b1]
  · rw [← hx (right_mem_Icc.mpr zero_le_one), b2]
  · rw [← heq₂ (right_mem_Icc.mpr zero_le_one), b3]

/-- Predicate expressing that `K` is a Green's function for the four-term fractional Lidstone BVP.
-/
def IsLidstoneGreensFunction (α β : ℝ) (K : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry K) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
    ∀ h : ℝ → ℝ, ContinuousOn h (Set.Icc 0 1) →
      IsLidstoneBVPSolution α β h (fun t ↦ ∫ s in (0 : ℝ)..1, K t s * h s * s ^ (β - 1))

/-- Definitional characterization of `IsLidstoneGreensFunction`. -/
theorem isLidstoneGreensFunction_def (α β : ℝ) (K : ℝ → ℝ → ℝ) :
    IsLidstoneGreensFunction α β K ↔
      ContinuousOn (Function.uncurry K) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
        ∀ h : ℝ → ℝ, ContinuousOn h (Set.Icc 0 1) → IsLidstoneBVPSolution α β h
          (fun t ↦ ∫ s in (0 : ℝ)..1, K t s * h s * s ^ (β - 1)) := Iff.rfl

/-- Equational characterization of `IsLidstoneGreensFunction` for `grind`. -/
@[grind =] theorem isLidstoneGreensFunction_iff (α β : ℝ) (K : ℝ → ℝ → ℝ) :
    IsLidstoneGreensFunction α β K ↔
      ContinuousOn (Function.uncurry K) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
        ∀ h : ℝ → ℝ, ContinuousOn h (Set.Icc 0 1) → IsLidstoneBVPSolution α β h
          (fun t ↦ ∫ s in (0 : ℝ)..1, K t s * h s * s ^ (β - 1)) := Iff.rfl

/-- Integral operator with kernel `lidstoneGreen α β` and conformable weight `s ^ (β - 1)`. -/
noncomputable def lidstoneGreenOp (α β : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, lidstoneGreen α β t s * h s * s ^ (β - 1)

/-- Definitional unfolding formula for `lidstoneGreenOp`. -/
theorem lidstoneGreenOp_def (α β : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    lidstoneGreenOp α β h t = ∫ s in (0 : ℝ)..1, lidstoneGreen α β t s * h s * s ^ (β - 1) := rfl

/-- Pointwise evaluation formula for `lidstoneGreenOp`. -/
@[simp, grind =] theorem lidstoneGreenOp_apply (α β : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    lidstoneGreenOp α β h t = ∫ s in (0 : ℝ)..1, lidstoneGreen α β t s * h s * s ^ (β - 1) := rfl

private noncomputable def lidB (α β : ℝ) (h : ℝ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, ((2 * α * s ^ α * (1 - s ^ β) - β * (1 - s ^ α) * s ^ (α + β)) /
    (α * β * (α + β) * (2 * α + β))) * h s * s ^ (β - 1)

private noncomputable def lidD (α β : ℝ) (h : ℝ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, ((s ^ α - 1) / (α * (α + β) * (2 * α + β))) * h s * s ^ (β - 1)

private noncomputable def lidD₁ (α β : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  lidB α β h * α + lidD α β h * (2 * α + β) * t ^ (α + β) +
    (1 / (α * (α + β))) * t ^ (α + β) * powIntL β h t -
    (1 / (α * β)) * t ^ β * powIntL (α + β) h t +
    (1 / (β * (α + β))) * powIntL (α + 2 * β) h t

private noncomputable def lidD₂ (α β : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  lidD α β h * (2 * α + β) * (α + β) * t ^ α + (1 / α) * t ^ α * powIntL β h t -
    (1 / α) * powIntL (α + β) h t

private noncomputable def lidD₃ (α β : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  lidD α β h * (2 * α + β) * (α + β) * α + powIntL β h t

private theorem lidD_eq {α β : ℝ} {h : ℝ → ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hh : ContinuousOn h (Set.Icc 0 1)) :
    lidD α β h = (1 / (α * (α + β) * (2 * α + β))) * (powIntL (α + β) h 1 - powIntL β h 1) := by
  have h01 : (0 : ℝ) ∈ Set.Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h11 : (1 : ℝ) ∈ Set.Icc 0 1 := right_mem_Icc.mpr zero_le_one
  rw [lidD, powIntL, powIntL, ← intervalIntegral.integral_sub
    (intervalIntegrable_mul_rpow_sub_one (by linarith) hh h01 h11)
    (intervalIntegrable_mul_rpow_sub_one hβ hh h01 h11), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae <| Filter.Eventually.of_forall fun s hs ↦ ?_
  have hpos : 0 < s := by simpa using hs.1
  rw [show s ^ (α + β - 1) = s ^ α * s ^ (β - 1) by rw [← Real.rpow_add hpos]; congr 1; ring]
  ring

private theorem lidstoneGreenOp_eq_decomp {α β : ℝ} {h : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hh : ContinuousOn h (Set.Icc 0 1))
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    lidstoneGreenOp α β h t =
      lidB α β h * t ^ α + lidD α β h * t ^ (2 * α + β) +
        (1 / (α * (α + β) * (2 * α + β))) * t ^ (2 * α + β) * powIntL β h t -
        (1 / (α * β * (α + β))) * t ^ (α + β) * powIntL (α + β) h t +
        (1 / (α * β * (α + β))) * t ^ α * powIntL (α + 2 * β) h t -
        (1 / (α * (α + β) * (2 * α + β))) * powIntL (2 * α + 2 * β) h t := by
  have h01 : (0 : ℝ) ∈ Set.Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h11 : (1 : ℝ) ∈ Set.Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hne : α ≠ 0 ∧ β ≠ 0 ∧ α + β ≠ 0 ∧ 2 * α + β ≠ 0 :=
    ⟨hα.ne', hβ.ne', by linarith, by linarith⟩
  have hcontK : ContinuousOn (lidstoneGreen α β t) (Set.Icc 0 1) :=
    (continuousOn_lidstoneGreen hα hβ).comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ hs ↦ ⟨ht, hs⟩
  let bF : ℝ → ℝ := fun s ↦ (2 * α * s ^ α * (1 - s ^ β) - β * (1 - s ^ α) * s ^ (α + β)) /
    (α * β * (α + β) * (2 * α + β))
  let dF : ℝ → ℝ := fun s ↦ (s ^ α - 1) / (α * (α + β) * (2 * α + β))
  have hbF_cont : ContinuousOn bF (Set.Icc 0 1) := by
    refine ContinuousOn.div_const ?_ _
    exact (((continuousOn_const.mul
      (continuous_id.rpow_const fun _ ↦ Or.inr hα.le).continuousOn).mul
      (continuousOn_const.sub
        (continuous_id.rpow_const fun _ ↦ Or.inr hβ.le).continuousOn)).sub
      ((continuousOn_const.mul (continuousOn_const.sub
        (continuous_id.rpow_const fun _ ↦ Or.inr hα.le).continuousOn)).mul
        (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn))
  have hdF_cont : ContinuousOn dF (Set.Icc 0 1) :=
    ((continuous_id.rpow_const fun _ ↦ Or.inr hα.le).continuousOn.sub
      continuousOn_const).div_const _
  have hu_eq : ∀ s : ℝ, 0 ≤ s →
      lidstoneAuxU α β t s = bF s * t ^ α + dF s * t ^ (2 * α + β) := fun s _ ↦ by
    have ht2 := rpow_mul_rpow_of_nonneg ht.1 hne.1 (by linarith : α + (α + β) ≠ 0) (c := α + β)
    rw [show α + (α + β) = 2 * α + β by ring] at ht2
    dsimp only [lidstoneAuxU, bF, dF]; rw [← ht2]
    field_simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2]; ring
  have hc_eq : ∀ s : ℝ, 0 ≤ s →
      fourthCauchy α β α t s =
        (1 / (α * (α + β) * (2 * α + β))) * t ^ (2 * α + β) -
          (1 / (α * β * (α + β))) * t ^ (α + β) * s ^ α +
          (1 / (α * β * (α + β))) * t ^ α * s ^ (α + β) -
          (1 / (α * (α + β) * (2 * α + β))) * s ^ (2 * α + β) := fun s hs ↦ by
    rw [fourthCauchy_eq hα hβ hα ht.1 hs]
    have hss := rpow_mul_rpow_of_nonneg hs hne.1 (by linarith : α + (α + β) ≠ 0) (c := α + β)
    rw [show α + (α + β) = 2 * α + β by ring] at hss
    rw [show β + α = α + β by ring, show α + β + α = 2 * α + β by ring, ← hss]
    field_simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2]; ring
  have hiU : ∀ a b, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 →
      (∫ s in a..b, (bF s * t ^ α + dF s * t ^ (2 * α + β)) * h s * s ^ (β - 1)) =
        t ^ α * (∫ s in a..b, bF s * h s * s ^ (β - 1)) +
          t ^ (2 * α + β) * ∫ s in a..b, dF s * h s * s ^ (β - 1) := fun a b ha hb ↦ by
    have ha1 : IntervalIntegrable (fun s ↦ t ^ α * (bF s * h s * s ^ (β - 1)))
        MeasureTheory.volume a b :=
      (intervalIntegrable_mul_rpow_sub_one hβ (hbF_cont.mul hh) ha hb).const_mul _
    have ha2 : IntervalIntegrable (fun s ↦ t ^ (2 * α + β) * (dF s * h s * s ^ (β - 1)))
        MeasureTheory.volume a b :=
      (intervalIntegrable_mul_rpow_sub_one hβ (hdF_cont.mul hh) ha hb).const_mul _
    have hfun : (fun s ↦ (bF s * t ^ α + dF s * t ^ (2 * α + β)) * h s * s ^ (β - 1)) =
        fun s ↦ t ^ α * (bF s * h s * s ^ (β - 1)) +
          t ^ (2 * α + β) * (dF s * h s * s ^ (β - 1)) := funext fun _ ↦ by ring
    rw [hfun, intervalIntegral.integral_add ha1 ha2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hleft : (∫ s in (0 : ℝ)..t, lidstoneGreen α β t s * h s * s ^ (β - 1)) =
      (t ^ α * (∫ s in (0 : ℝ)..t, bF s * h s * s ^ (β - 1)) +
        t ^ (2 * α + β) * ∫ s in (0 : ℝ)..t, dF s * h s * s ^ (β - 1)) +
      ((1 / (α * (α + β) * (2 * α + β))) * t ^ (2 * α + β) * powIntL β h t -
        (1 / (α * β * (α + β))) * t ^ (α + β) * powIntL (α + β) h t +
        (1 / (α * β * (α + β))) * t ^ α * powIntL (α + 2 * β) h t -
        (1 / (α * (α + β) * (2 * α + β))) * powIntL (2 * α + 2 * β) h t) := by
    have hc1 : Set.EqOn (fun s ↦ lidstoneGreen α β t s * h s * s ^ (β - 1))
        (fun s ↦ (bF s * t ^ α + dF s * t ^ (2 * α + β)) * h s * s ^ (β - 1) +
          ((1 / (α * (α + β) * (2 * α + β))) * t ^ (2 * α + β) * h s * s ^ (β - 1) -
            (1 / (α * β * (α + β))) * t ^ (α + β) * s ^ α * h s * s ^ (β - 1) +
            (1 / (α * β * (α + β))) * t ^ α * s ^ (α + β) * h s * s ^ (β - 1) -
            (1 / (α * (α + β) * (2 * α + β))) * s ^ (2 * α + β) * h s * s ^ (β - 1)))
        (Set.uIcc 0 t) := by
      rw [Set.uIcc_of_le ht.1]; intro s hs; dsimp only
      rw [lidstoneGreen_of_ge α β hs.2, ← lidstoneAuxU_add_fourthCauchy hα hβ ht.1 hs.1,
        hu_eq s hs.1, hc_eq s hs.1]; ring
    have hiA : IntervalIntegrable
        (fun s ↦ (bF s * t ^ α + dF s * t ^ (2 * α + β)) * h s * s ^ (β - 1))
        MeasureTheory.volume 0 t := by
      have hc : ContinuousOn (fun s ↦ (bF s * t ^ α + dF s * t ^ (2 * α + β)) * h s)
          (Set.Icc 0 1) :=
        ((hbF_cont.mul continuousOn_const).add (hdF_cont.mul continuousOn_const)).mul hh
      simpa [mul_assoc] using intervalIntegrable_mul_rpow_sub_one hβ hc h01 ht
    have hiC1 : IntervalIntegrable
        (fun s ↦ (1 / (α * (α + β) * (2 * α + β))) * t ^ (2 * α + β) * h s * s ^ (β - 1))
        MeasureTheory.volume 0 t := by
      simpa [mul_assoc] using (intervalIntegrable_mul_rpow_sub_one hβ hh h01 ht).const_mul
        ((1 / (α * (α + β) * (2 * α + β))) * t ^ (2 * α + β))
    have hiC2 := intervalIntegrable_const_rpow_mul hα.le hβ hh h01 ht
      (c := (1 / (α * β * (α + β))) * t ^ (α + β))
    have hiC3 := intervalIntegrable_const_rpow_mul (by linarith : 0 ≤ α + β) hβ hh h01 ht
      (c := (1 / (α * β * (α + β))) * t ^ α)
    have hiC4 := intervalIntegrable_const_rpow_mul (by linarith : 0 ≤ 2 * α + β) hβ hh h01 ht
      (c := 1 / (α * (α + β) * (2 * α + β)))
    rw [intervalIntegral.integral_congr hc1, intervalIntegral.integral_add hiA
      ((((hiC1.sub hiC2).add hiC3).sub hiC4)), hiU 0 t h01 ht,
      intervalIntegral.integral_sub ((hiC1.sub hiC2).add hiC3) hiC4,
      intervalIntegral.integral_add (hiC1.sub hiC2) hiC3,
      intervalIntegral.integral_sub hiC1 hiC2]
    have hm1 : (∫ s in (0 : ℝ)..t,
        (1 / (α * (α + β) * (2 * α + β))) * t ^ (2 * α + β) * h s * s ^ (β - 1)) =
        (1 / (α * (α + β) * (2 * α + β))) * t ^ (2 * α + β) * powIntL β h t := by
      rw [show (fun s ↦ (1 / (α * (α + β) * (2 * α + β))) * t ^ (2 * α + β) * h s *
          s ^ (β - 1)) = fun s ↦ ((1 / (α * (α + β) * (2 * α + β))) * t ^ (2 * α + β)) *
          (h s * s ^ (β - 1)) from funext fun _ ↦ by ring,
        intervalIntegral.integral_const_mul]; rfl
    rw [hm1, integral_rpow_mul_split_right h01 ht, integral_rpow_mul_split_right h01 ht,
      integral_rpow_mul_split_right h01 ht]
    simp only [powIntL, show α + 2 * β - 1 = α + β + β - 1 by ring,
      show 2 * α + 2 * β - 1 = 2 * α + β + β - 1 by ring]
  have hright : (∫ s in t..1, lidstoneGreen α β t s * h s * s ^ (β - 1)) =
      t ^ α * (∫ s in t..1, bF s * h s * s ^ (β - 1)) +
        t ^ (2 * α + β) * ∫ s in t..1, dF s * h s * s ^ (β - 1) := by
    have hc2 : Set.EqOn (fun s ↦ lidstoneGreen α β t s * h s * s ^ (β - 1))
        (fun s ↦ (bF s * t ^ α + dF s * t ^ (2 * α + β)) * h s * s ^ (β - 1))
        (Set.uIcc t 1) := by
      rw [Set.uIcc_of_le ht.2]; intro s hs; dsimp only
      rw [lidstoneGreen_of_le α β hs.1, hu_eq s (ht.1.trans hs.1)]
    rw [intervalIntegral.integral_congr hc2, hiU t 1 ht h11]
  rw [lidstoneGreenOp_apply, integral_mul_rpow_split hβ hcontK hh ht, hleft, hright]
  have haddB : (∫ s in (0 : ℝ)..t, bF s * h s * s ^ (β - 1)) +
      (∫ s in t..1, bF s * h s * s ^ (β - 1)) = lidB α β h :=
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mul_rpow_sub_one hβ (hbF_cont.mul hh) h01 ht)
      (intervalIntegrable_mul_rpow_sub_one hβ (hbF_cont.mul hh) ht h11)
  have haddD : (∫ s in (0 : ℝ)..t, dF s * h s * s ^ (β - 1)) +
      (∫ s in t..1, dF s * h s * s ^ (β - 1)) = lidD α β h :=
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mul_rpow_sub_one hβ (hdF_cont.mul hh) h01 ht)
      (intervalIntegrable_mul_rpow_sub_one hβ (hdF_cont.mul hh) ht h11)
  linear_combination t ^ α * haddB + t ^ (2 * α + β) * haddD

/-- Joint continuity of `lidstoneGreenOp α β h` on `Set.Icc 0 1`. -/
theorem continuousOn_lidstoneGreenOp {α β : ℝ} {h : ℝ → ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hh : ContinuousOn h (Set.Icc 0 1)) :
    ContinuousOn (lidstoneGreenOp α β h) (Set.Icc 0 1) := by
  have h01 : (0 : ℝ) ∈ Set.Icc 0 1 := left_mem_Icc.mpr zero_le_one
  refine ContinuousOn.congr (f := fun t ↦ lidB α β h * t ^ α + lidD α β h * t ^ (2 * α + β) +
      (1 / (α * (α + β) * (2 * α + β))) * t ^ (2 * α + β) * powIntL β h t -
      (1 / (α * β * (α + β))) * t ^ (α + β) * powIntL (α + β) h t +
      (1 / (α * β * (α + β))) * t ^ α * powIntL (α + 2 * β) h t -
      (1 / (α * (α + β) * (2 * α + β))) * powIntL (2 * α + 2 * β) h t)
    (((((((continuousOn_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα.le).continuousOn).add
        (continuousOn_const.mul
          (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn)).add
        ((continuousOn_const.mul
          (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn).mul
          (continuousOn_integral_mul_rpow_left hβ hh h01))).sub
        ((continuousOn_const.mul
          (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn).mul
          (continuousOn_integral_mul_rpow_left (by linarith : 0 < α + β) hh h01))).add
        ((continuousOn_const.mul
          (continuous_id.rpow_const fun _ ↦ Or.inr hα.le).continuousOn).mul
          (continuousOn_integral_mul_rpow_left (by linarith : 0 < α + 2 * β) hh h01))).sub
        (continuousOn_const.mul
          (continuousOn_integral_mul_rpow_left (by linarith : 0 < 2 * α + 2 * β) hh h01))))
    fun t ht ↦ lidstoneGreenOp_eq_decomp hα hβ hh ht

private theorem continuousOn_lidD₁ {α β : ℝ} {h : ℝ → ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hh : ContinuousOn h (Set.Icc 0 1)) : ContinuousOn (lidD₁ α β h) (Set.Icc 0 1) := by
  have h01 : (0 : ℝ) ∈ Set.Icc 0 1 := left_mem_Icc.mpr zero_le_one
  exact ((((continuousOn_const.add (continuousOn_const.mul
      (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn)).add
      ((continuousOn_const.mul
        (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn).mul
        (continuousOn_integral_mul_rpow_left hβ hh h01))).sub
      ((continuousOn_const.mul
        (continuous_id.rpow_const fun _ ↦ Or.inr hβ.le).continuousOn).mul
        (continuousOn_integral_mul_rpow_left (by linarith : 0 < α + β) hh h01))).add
      (continuousOn_const.mul
        (continuousOn_integral_mul_rpow_left (by linarith : 0 < α + 2 * β) hh h01)))

private theorem continuousOn_lidD₂ {α β : ℝ} {h : ℝ → ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hh : ContinuousOn h (Set.Icc 0 1)) : ContinuousOn (lidD₂ α β h) (Set.Icc 0 1) := by
  have h01 : (0 : ℝ) ∈ Set.Icc 0 1 := left_mem_Icc.mpr zero_le_one
  exact ((continuousOn_const.mul
      (continuous_id.rpow_const fun _ ↦ Or.inr hα.le).continuousOn).add
      ((continuousOn_const.mul
        (continuous_id.rpow_const fun _ ↦ Or.inr hα.le).continuousOn).mul
        (continuousOn_integral_mul_rpow_left hβ hh h01))).sub
      (continuousOn_const.mul
        (continuousOn_integral_mul_rpow_left (by linarith : 0 < α + β) hh h01))

/-- First conformable derivative formula of `lidstoneGreenOp` on `Set.Icc 0 1`. -/
theorem hasConformableDerivIccAt_lidstoneGreenOp {α β : ℝ} {h : ℝ → ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hh : ContinuousOn h (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    HasConformableDerivIccAt α (lidstoneGreenOp α β h)
      ((∫ s in (0 : ℝ)..1, ((2 * α * s ^ α * (1 - s ^ β) - β * (1 - s ^ α) * s ^ (α + β)) /
          (α * β * (α + β) * (2 * α + β))) * h s * s ^ (β - 1)) * α +
        (∫ s in (0 : ℝ)..1, ((s ^ α - 1) / (α * (α + β) * (2 * α + β))) * h s * s ^ (β - 1)) *
          (2 * α + β) * t ^ (α + β) +
        (1 / (α * (α + β))) * t ^ (α + β) * (∫ s in (0 : ℝ)..t, h s * s ^ (β - 1)) -
        (1 / (α * β)) * t ^ β * (∫ s in (0 : ℝ)..t, h s * s ^ (α + β - 1)) +
        (1 / (β * (α + β))) * (∫ s in (0 : ℝ)..t, h s * s ^ (α + 2 * β - 1))) t := by
  change HasConformableDerivIccAt α (lidstoneGreenOp α β h) (lidD₁ α β h t) t
  have h01 : (0 : ℝ) ∈ Set.Icc 0 1 := left_mem_Icc.mpr zero_le_one
  refine hasConformableDerivIccAt_of_Ioc_continuousOn (continuousOn_lidD₁ hα hβ hh)
    (fun u hu ↦ ?_) t ht
  have dB := (hasConformableDerivIccAt_rpow_of_mem_Ioc α α hu).const_mul (lidB α β h)
  have dD := (hasConformableDerivIccAt_rpow_of_mem_Ioc α (2 * α + β) hu).const_mul (lidD α β h)
  have d₁ := hasConformableDerivIccAt_mul_integral_left_Ioc (α := α)
    (c := 1 / (α * (α + β) * (2 * α + β))) (p := 2 * α + β) hβ hh h01 hu
  have d₂ := hasConformableDerivIccAt_mul_integral_left_Ioc (α := α)
    (c := 1 / (α * β * (α + β))) (p := α + β) (by linarith : 0 < α + β) hh h01 hu
  have d₃ := hasConformableDerivIccAt_mul_integral_left_Ioc (α := α)
    (c := 1 / (α * β * (α + β))) (p := α) (by linarith : 0 < α + 2 * β) hh h01 hu
  have d₄ := (hasConformableDerivIccAt_integral_mul_rpow_left_of_mem_Ioc (α := α)
    (by linarith : 0 < 2 * α + 2 * β) hh h01 hu).const_mul (1 / (α * (α + β) * (2 * α + β)))
  have hsum := (((((dB.add dD).add d₁).sub d₂).add d₃).sub d₄).congr_of_eqOn
    (f₂ := lidstoneGreenOp α β h) (fun v hv ↦ by
      rw [lidstoneGreenOp_eq_decomp hα hβ hh hv]; simp only [powIntL])
    (Set.Ioc_subset_Icc_self hu)
  convert hsum using 1
  simp only [lidD₁, powIntL]
  rw [show u ^ (α - α) = 1 by simp, show u ^ (2 * α + β - α) = u ^ (α + β) by congr 1; ring,
    show u ^ (α + β - α) = u ^ β by congr 1; ring,
    show u ^ (2 * α + β + β - α) = u ^ (α + 2 * β) by congr 1; ring,
    show u ^ (α + β + (α + β) - α) = u ^ (α + 2 * β) by congr 1; ring,
    show u ^ (α + (α + 2 * β) - α) = u ^ (α + 2 * β) by congr 1; ring,
    show u ^ (2 * α + 2 * β - α) = u ^ (α + 2 * β) by congr 1; ring]
  field_simp [hα.ne', hβ.ne', (by linarith : α + β ≠ 0), (by linarith : 2 * α + β ≠ 0)]; ring

/-- Second conformable derivative formula of `lidstoneGreenOp` on `Set.Icc 0 1`. -/
theorem hasConformableDerivIccAt_conformableDerivIcc_lidstoneGreenOp {α β : ℝ} {h : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hh : ContinuousOn h (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    HasConformableDerivIccAt β (conformableDerivIcc α (lidstoneGreenOp α β h))
      ((∫ s in (0 : ℝ)..1, ((s ^ α - 1) / (α * (α + β) * (2 * α + β))) * h s * s ^ (β - 1)) *
          (2 * α + β) * (α + β) * t ^ α +
        (1 / α) * t ^ α * (∫ s in (0 : ℝ)..t, h s * s ^ (β - 1)) -
        (1 / α) * (∫ s in (0 : ℝ)..t, h s * s ^ (α + β - 1))) t := by
  change HasConformableDerivIccAt β (conformableDerivIcc α (lidstoneGreenOp α β h))
    (lidD₂ α β h t) t
  refine HasConformableDerivIccAt.congr_of_eqOn (f₁ := lidD₁ α β h) (fun v hv ↦ by
    rw [(hasConformableDerivIccAt_lidstoneGreenOp hα hβ hh hv).conformableDerivIcc hv]
    rfl) ht ?_
  have h01 : (0 : ℝ) ∈ Set.Icc 0 1 := left_mem_Icc.mpr zero_le_one
  refine hasConformableDerivIccAt_of_Ioc_continuousOn (continuousOn_lidD₂ hα hβ hh)
    (fun u hu ↦ ?_) t ht
  have dB := hasConformableDerivIccAt_const β (lidB α β h * α) u
  have dD := (hasConformableDerivIccAt_rpow_of_mem_Ioc β (α + β) hu).const_mul
    (lidD α β h * (2 * α + β))
  have d₁ := hasConformableDerivIccAt_mul_integral_left_Ioc (α := β)
    (c := 1 / (α * (α + β))) (p := α + β) hβ hh h01 hu
  have d₂ := hasConformableDerivIccAt_mul_integral_left_Ioc (α := β)
    (c := 1 / (α * β)) (p := β) (by linarith : 0 < α + β) hh h01 hu
  have d₃ := (hasConformableDerivIccAt_integral_mul_rpow_left_of_mem_Ioc (α := β)
    (by linarith : 0 < α + 2 * β) hh h01 hu).const_mul (1 / (β * (α + β)))
  have hsum := ((((dB.add dD).add d₁).sub d₂).add d₃).congr_of_eqOn (f₂ := lidD₁ α β h)
    (fun v _ ↦ by dsimp only [lidD₁, powIntL]) (Set.Ioc_subset_Icc_self hu)
  convert hsum using 1
  simp only [lidD₂, powIntL]
  rw [show u ^ (α + β - β) = u ^ α by congr 1; ring,
    show u ^ (β - β) = 1 by simp,
    show u ^ (α + β + β - β) = u ^ (α + β) by congr 1; ring,
    show u ^ (β + (α + β) - β) = u ^ (α + β) by congr 1; ring,
    show u ^ (α + 2 * β - β) = u ^ (α + β) by congr 1; ring]
  field_simp [hα.ne', hβ.ne', (by linarith : α + β ≠ 0)]; ring

/-- Third conformable derivative formula of `lidstoneGreenOp` on `Set.Icc 0 1`. -/
theorem hasConformableDerivIccAt_conformableDerivIcc_two_lidstoneGreenOp {α β : ℝ} {h : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hh : ContinuousOn h (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    HasConformableDerivIccAt α
      (conformableDerivIcc β (conformableDerivIcc α (lidstoneGreenOp α β h)))
      ((∫ s in (0 : ℝ)..1, ((s ^ α - 1) / (α * (α + β) * (2 * α + β))) * h s * s ^ (β - 1)) *
          (2 * α + β) * (α + β) * α + ∫ s in (0 : ℝ)..t, h s * s ^ (β - 1)) t := by
  change HasConformableDerivIccAt α
    (conformableDerivIcc β (conformableDerivIcc α (lidstoneGreenOp α β h))) (lidD₃ α β h t) t
  refine HasConformableDerivIccAt.congr_of_eqOn (f₁ := lidD₂ α β h) (fun v hv ↦ by
    rw [(hasConformableDerivIccAt_conformableDerivIcc_lidstoneGreenOp hα hβ hh
      hv).conformableDerivIcc hv]
    rfl) ht ?_
  have h01 : (0 : ℝ) ∈ Set.Icc 0 1 := left_mem_Icc.mpr zero_le_one
  refine hasConformableDerivIccAt_of_Ioc_continuousOn
    (continuousOn_const.add (continuousOn_integral_mul_rpow_left hβ hh h01)) (fun u hu ↦ ?_) t ht
  have dD := (hasConformableDerivIccAt_rpow_of_mem_Ioc α α hu).const_mul
    (lidD α β h * (2 * α + β) * (α + β))
  have d₁ := hasConformableDerivIccAt_mul_integral_left_Ioc (α := α)
    (c := 1 / α) (p := α) hβ hh h01 hu
  have d₂ := (hasConformableDerivIccAt_integral_mul_rpow_left_of_mem_Ioc (α := α)
    (by linarith : 0 < α + β) hh h01 hu).const_mul (1 / α)
  have hsum := ((dD.add d₁).sub d₂).congr_of_eqOn (f₂ := lidD₂ α β h)
    (fun v _ ↦ by dsimp only [lidD₂, powIntL]) (Set.Ioc_subset_Icc_self hu)
  have hder : (lidD α β h * (2 * α + β) * (α + β) * (α * u ^ (α - α)) +
      ((1 / α * α * u ^ (α - α) * ∫ s in (0 : ℝ)..u, h s * s ^ (β - 1)) +
        1 / α * h u * u ^ (α + β - α)) -
      1 / α * (h u * u ^ (α + β - α))) = lidD₃ α β h u := by
    dsimp only [lidD₃, powIntL]
    rw [show u ^ (α - α) = 1 by simp]
    field_simp [hα.ne']; ring
  rwa [hder] at hsum

/-- Fourth conformable derivative formula `D^β D^α D^β D^α (lidstoneGreenOp) = h` on
`Set.Icc 0 1`. -/
theorem hasConformableDerivIccAt_conformableDerivIcc_three_lidstoneGreenOp {α β : ℝ} {h : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hh : ContinuousOn h (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    HasConformableDerivIccAt β
      (conformableDerivIcc α
        (conformableDerivIcc β (conformableDerivIcc α (lidstoneGreenOp α β h)))) (h t) t := by
  refine HasConformableDerivIccAt.congr_of_eqOn (f₁ := lidD₃ α β h) (fun v hv ↦ by
    rw [(hasConformableDerivIccAt_conformableDerivIcc_two_lidstoneGreenOp
      hα hβ hh hv).conformableDerivIcc hv]
    rfl) ht ?_
  change HasConformableDerivIccAt β
    (fun u ↦ lidD α β h * (2 * α + β) * (α + β) * α + ∫ s in (0 : ℝ)..u, h s * s ^ (β - 1))
    (h t) t
  simpa using (hasConformableDerivIccAt_const β
    (lidD α β h * (2 * α + β) * (α + β) * α) t).add
    (hasConformableDerivIccAt_integral_mul_rpow_self_left hβ hh
      (left_mem_Icc.mpr zero_le_one) ht)

/-- Agreement of `conformableDeriv` with `conformableDerivIcc` across all four iterated orders
of `lidstoneGreenOp α β h` on `Set.Ioo 0 1`. -/
theorem conformableDeriv_lidstoneGreenOp_on_Ioo {α β : ℝ} {h : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hh : ContinuousOn h (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    conformableDeriv α (lidstoneGreenOp α β h) t =
        conformableDerivIcc α (lidstoneGreenOp α β h) t ∧
      conformableDeriv β (conformableDeriv α (lidstoneGreenOp α β h)) t =
        conformableDerivIcc β (conformableDerivIcc α (lidstoneGreenOp α β h)) t ∧
      conformableDeriv α
          (conformableDeriv β (conformableDeriv α (lidstoneGreenOp α β h))) t =
        conformableDerivIcc α
          (conformableDerivIcc β (conformableDerivIcc α (lidstoneGreenOp α β h))) t ∧
      conformableDeriv β (conformableDeriv α
          (conformableDeriv β (conformableDeriv α (lidstoneGreenOp α β h)))) t = h t := by
  have hf := conformableDeriv_four_on_Ioo α β α β (lidstoneGreenOp α β h) ht
  refine ⟨hf.1, hf.2.1, hf.2.2.1, ?_⟩
  rw [hf.2.2.2, (hasConformableDerivIccAt_conformableDerivIcc_three_lidstoneGreenOp hα hβ hh
    (Set.Ioo_subset_Icc_self ht)).conformableDerivIcc (Set.Ioo_subset_Icc_self ht)]

/-- `lidstoneGreenOp α β h` solves the four-term fractional Lidstone BVP for every `h` continuous
on `[0, 1]`. -/
theorem isLidstoneBVPSolution_lidstoneGreenOp {α β : ℝ} {h : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hh : ContinuousOn h (Set.Icc 0 1)) :
    IsLidstoneBVPSolution α β h (lidstoneGreenOp α β h) := by
  have h01 : (0 : ℝ) ∈ Set.Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h11 : (1 : ℝ) ∈ Set.Icc 0 1 := right_mem_Icc.mpr zero_le_one
  refine ⟨continuousOn_lidstoneGreenOp hα hβ hh,
    fun t ht ↦ (hasConformableDerivIccAt_lidstoneGreenOp hα hβ hh ht).conformableDiffIccAt,
    (continuousOn_lidD₁ hα hβ hh).congr fun t ht ↦
      (hasConformableDerivIccAt_lidstoneGreenOp hα hβ hh ht).conformableDerivIcc ht,
    fun t ht ↦ (hasConformableDerivIccAt_conformableDerivIcc_lidstoneGreenOp
      hα hβ hh ht).conformableDiffIccAt,
    (continuousOn_lidD₂ hα hβ hh).congr fun t ht ↦
      (hasConformableDerivIccAt_conformableDerivIcc_lidstoneGreenOp
        hα hβ hh ht).conformableDerivIcc ht,
    fun t ht ↦ (hasConformableDerivIccAt_conformableDerivIcc_two_lidstoneGreenOp
      hα hβ hh ht).conformableDiffIccAt,
    (continuousOn_const.add (continuousOn_integral_mul_rpow_left hβ hh h01)).congr
      (f := lidD₃ α β h) fun t ht ↦
      (hasConformableDerivIccAt_conformableDerivIcc_two_lidstoneGreenOp
        hα hβ hh ht).conformableDerivIcc ht,
    fun t ht ↦ hasConformableDerivIccAt_conformableDerivIcc_three_lidstoneGreenOp hα hβ hh ht,
    ?_, ?_, ?_, ?_⟩
  · rw [lidstoneGreenOp_apply]
    have hcongr : Set.EqOn (fun s ↦ lidstoneGreen α β 0 s * h s * s ^ (β - 1)) (fun _ ↦ 0)
        (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]; intro s hs; simp [lidstoneGreen_zero_left α β hα hs.1]
    rw [intervalIntegral.integral_congr hcongr]; simp
  · rw [(hasConformableDerivIccAt_conformableDerivIcc_lidstoneGreenOp hα hβ hh
      h01).conformableDerivIcc h01]
    change lidD₂ α β h 0 = 0
    simp [lidD₂, powIntL, Real.zero_rpow hα.ne']
  · rw [lidstoneGreenOp_apply]
    have hcongr : Set.EqOn (fun s ↦ lidstoneGreen α β 1 s * h s * s ^ (β - 1)) (fun _ ↦ 0)
        (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]; intro s hs; simp [lidstoneGreen_one_left α β hs.2]
    rw [intervalIntegral.integral_congr hcongr]; simp
  · rw [(hasConformableDerivIccAt_conformableDerivIcc_lidstoneGreenOp hα hβ hh
      h11).conformableDerivIcc h11]
    change lidD₂ α β h 1 = 0
    rw [lidD₂, lidD_eq hα hβ hh]
    simp only [Real.one_rpow, mul_one]
    field_simp [hα.ne', (by linarith : α + β ≠ 0), (by linarith : 2 * α + β ≠ 0)]; ring

/-- Homogeneous uniqueness for the fractional Lidstone BVP (`h = 0`). -/
theorem eqOn_zero_of_isLidstoneBVPSolution_zero {α β : ℝ} {x : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hsol : IsLidstoneBVPSolution α β (fun _ ↦ 0) x) :
    ∀ t ∈ Set.Icc 0 1, x t = 0 := by
  rcases hsol with ⟨hcx, hd₁, hcd₁, hd₂, hcd₂, hd₃, hcd₃, hd₄, hbc0, hbc1, hbc2, hbc3⟩
  have h11 : (1 : ℝ) ∈ Set.Icc 0 1 := right_mem_Icc.mpr zero_le_one
  let d₁ := conformableDerivIcc α x
  let d₂ := conformableDerivIcc β d₁
  let d₃ := conformableDerivIcc α d₂
  have hc₃ : ∀ t ∈ Set.Icc 0 1, d₃ t = d₃ 0 := fun t ht ↦ by
    simpa using eq_add_rpow_div_of_hasConformableDerivIccAt_const (c := 0) hβ hcd₃
      (fun u hu ↦ hd₄ u (Set.Ioo_subset_Icc_self hu)) t ht
  have hc₂ : ∀ t ∈ Set.Icc 0 1, d₂ t = d₃ 0 * (t ^ α / α) := fun t ht ↦ by
    have hder : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasConformableDerivIccAt α d₂ (d₃ 0) u := fun u hu ↦ by
      rw [← hc₃ u (Set.Ioo_subset_Icc_self hu)]
      exact (hd₃ u (Set.Ioo_subset_Icc_self hu)).hasConformableDerivIccAt
    simpa [hbc1] using eq_add_rpow_div_of_hasConformableDerivIccAt_const hα hcd₂ hder t ht
  have hd₃_0 : d₃ 0 = 0 := by
    have h1 := hc₂ 1 h11
    change conformableDerivIcc β (conformableDerivIcc α x) 1 = d₃ 0 * (1 ^ α / α) at h1
    rw [hbc3, Real.one_rpow] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_right (div_ne_zero one_ne_zero hα.ne')
  have hz₂ : ∀ t ∈ Set.Icc 0 1, d₂ t = 0 := fun t ht ↦ by simpa [hd₃_0] using hc₂ t ht
  have hc₁ : ∀ t ∈ Set.Icc 0 1, d₁ t = d₁ 0 := fun t ht ↦ by
    have hder : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasConformableDerivIccAt β d₁ 0 u := fun u hu ↦ by
      rw [← hz₂ u (Set.Ioo_subset_Icc_self hu)]
      exact (hd₂ u (Set.Ioo_subset_Icc_self hu)).hasConformableDerivIccAt
    simpa using eq_add_rpow_div_of_hasConformableDerivIccAt_const (c := 0) hβ hcd₁ hder t ht
  have hc₀ : ∀ t ∈ Set.Icc 0 1, x t = d₁ 0 * (t ^ α / α) := fun t ht ↦ by
    have hder : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasConformableDerivIccAt α x (d₁ 0) u := fun u hu ↦ by
      rw [← hc₁ u (Set.Ioo_subset_Icc_self hu)]
      exact (hd₁ u (Set.Ioo_subset_Icc_self hu)).hasConformableDerivIccAt
    simpa [hbc0] using eq_add_rpow_div_of_hasConformableDerivIccAt_const hα hcx hder t ht
  have hd₁_0 : d₁ 0 = 0 := by
    have h1 := hc₀ 1 h11; rw [hbc2, Real.one_rpow] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_right (div_ne_zero one_ne_zero hα.ne')
  intro t ht; simpa [hd₁_0] using hc₀ t ht

private theorem isLidstoneBVPSolution_sub {α β : ℝ} {h₁ h₂ x₁ x₂ : ℝ → ℝ}
    (hs₁ : IsLidstoneBVPSolution α β h₁ x₁) (hs₂ : IsLidstoneBVPSolution α β h₂ x₂) :
    IsLidstoneBVPSolution α β (fun t ↦ h₁ t - h₂ t) (fun t ↦ x₁ t - x₂ t) := by
  rcases hs₁ with ⟨c₁, d1₁, cd1₁, d2₁, cd2₁, d3₁, cd3₁, d4₁, b0₁, b1₁, b2₁, b3₁⟩
  rcases hs₂ with ⟨c₂, d1₂, cd1₂, d2₂, cd2₂, d3₂, cd3₂, d4₂, b0₂, b1₂, b2₂, b3₂⟩
  obtain ⟨hode, _, heq₂, _⟩ :=
    fourIteratedODE_sub c₁ d1₁ cd1₁ d2₁ cd2₁ d3₁ cd3₁ d4₁ c₂ d1₂ cd1₂ d2₂ cd2₂ d3₂ cd3₂ d4₂
  refine ⟨hode.1, hode.2.1, hode.2.2.1, hode.2.2.2.1, hode.2.2.2.2.1, hode.2.2.2.2.2.1,
    hode.2.2.2.2.2.2.1, hode.2.2.2.2.2.2.2, by simp [b0₁, b0₂], ?_, by simp [b2₁, b2₂], ?_⟩
  · rw [← heq₂ (left_mem_Icc.mpr zero_le_one)]; simp [b1₁, b1₂]
  · rw [← heq₂ (right_mem_Icc.mpr zero_le_one)]; simp [b3₁, b3₂]

/-- Solution uniqueness on `Set.Icc 0 1` for the fractional Lidstone BVP. -/
theorem eqOn_of_isLidstoneBVPSolution {α β : ℝ} {h₁ h₂ x₁ x₂ : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hh : Set.EqOn h₁ h₂ (Set.Icc 0 1))
    (hs₁ : IsLidstoneBVPSolution α β h₁ x₁) (hs₂ : IsLidstoneBVPSolution α β h₂ x₂) :
    Set.EqOn x₁ x₂ (Set.Icc 0 1) := fun t ht ↦ sub_eq_zero.mp <|
  eqOn_zero_of_isLidstoneBVPSolution_zero hα hβ
    ((isLidstoneBVPSolution_sub hs₁ hs₂).congr_of_eqOn (h₂ := fun _ ↦ 0)
      (fun u hu ↦ by simp [hh hu]) (Set.eqOn_refl _ _)) t ht

/-- Full solution characterization for the inhomogeneous Lidstone BVP on `Set.Icc 0 1`. -/
theorem isLidstoneBVPSolution_iff_eqOn_lidstoneGreenOp {α β : ℝ} {h x : ℝ → ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1) (hh : ContinuousOn h (Set.Icc 0 1)) :
    IsLidstoneBVPSolution α β h x ↔ Set.EqOn x (lidstoneGreenOp α β h) (Set.Icc 0 1) :=
  ⟨fun hx ↦ eqOn_of_isLidstoneBVPSolution hα.1 hβ.1 (Set.eqOn_refl _ _) hx
      (isLidstoneBVPSolution_lidstoneGreenOp hα.1 hβ.1 hh),
    fun hx ↦ (isLidstoneBVPSolution_lidstoneGreenOp hα.1 hβ.1 hh).congr_of_eqOn
      (Set.eqOn_refl _ _) hx.symm⟩

/-- `lidstoneGreen α β` is a Green's function for the four-term fractional Lidstone BVP. -/
theorem isLidstoneGreensFunction_lidstoneGreen {α β : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1) :
    IsLidstoneGreensFunction α β (lidstoneGreen α β) :=
  ⟨continuousOn_lidstoneGreen hα.1 hβ.1,
    fun _ hh ↦ isLidstoneBVPSolution_lidstoneGreenOp hα.1 hβ.1 hh⟩

/-- Kernel uniqueness characterization for `IsLidstoneGreensFunction` on `[0, 1]^2`. -/
theorem isLidstoneGreensFunction_iff_eqOn {α β : ℝ} {K : ℝ → ℝ → ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1) :
    IsLidstoneGreensFunction α β K ↔
      ∀ t ∈ Set.Icc 0 1, ∀ s ∈ Set.Icc 0 1, K t s = lidstoneGreen α β t s := by
  constructor
  · rintro ⟨hKc, hKbvp⟩
    exact eqOn_of_integral_kernel_eq hβ.1
      (fun t ht ↦ hKc.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hs ↦
        ⟨ht, hs⟩)
      (fun t ht ↦ (continuousOn_lidstoneGreen hα.1 hβ.1).comp
        (continuous_const.prodMk continuous_id).continuousOn fun _ hs ↦ ⟨ht, hs⟩)
      fun h hh t ht ↦ (isLidstoneBVPSolution_iff_eqOn_lidstoneGreenOp
        hα hβ hh).mp (hKbvp h hh) ht
  · intro hK
    refine ⟨(continuousOn_lidstoneGreen hα.1 hβ.1).congr fun p hp ↦ hK p.1 hp.1 p.2 hp.2,
      fun h hh ↦ (isLidstoneBVPSolution_lidstoneGreenOp hα.1 hβ.1 hh).congr_of_eqOn
        (Set.eqOn_refl _ _) fun t ht ↦ intervalIntegral.integral_congr fun s hs ↦ ?_⟩
    rw [Set.uIcc_of_le zero_le_one] at hs; rw [hK t ht s hs]

/-! ### 3. Theorem 4.4: Positivity of the Fractional Lidstone Green's Kernel -/

private theorem lidstoneK_pos_of_mem_Ico {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hs : s ∈ Set.Ico 0 1) :
    0 < α * (1 - s ^ β) - β * (1 - s ^ α) * s ^ β := by
  let k : ℝ → ℝ := fun u ↦ β * u ^ (α + β) - (α + β) * u ^ β + α
  have hk_eq : ∀ u : ℝ, 0 ≤ u → k u = α * (1 - u ^ β) - β * (1 - u ^ α) * u ^ β := fun u hu ↦ by
    have hub := (rpow_mul_rpow_of_nonneg hu hα.ne' (by linarith) (c := β)).symm
    dsimp only [k]; rw [hub]; ring
  have hk_cont : ContinuousOn k (Set.Icc 0 1) :=
    ((continuousOn_const.mul
      (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn).sub
      (continuousOn_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hβ.le).continuousOn)).add
      continuousOn_const
  have hk_anti : StrictAntiOn k (Set.Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) hk_cont fun u hu ↦ ?_
    rw [interior_Icc] at hu
    have hd₁ := (Real.hasDerivAt_rpow_const (p := α + β) (Or.inl hu.1.ne')).const_mul β
    have hd₂ := (Real.hasDerivAt_rpow_const (p := β) (Or.inl hu.1.ne')).const_mul (α + β)
    have hdu := (hd₁.sub hd₂).add_const α
    have hk_deriv : deriv k u =
        β * ((α + β) * u ^ (α + β - 1)) - (α + β) * (β * u ^ (β - 1)) := by
      have hk_eq' : k =
          fun x ↦ ((fun y ↦ β * y ^ (α + β)) - fun y ↦ (α + β) * y ^ β) x + α := rfl
      rw [hk_eq', hdu.deriv]
    rw [hk_deriv]
    have hup : u ^ (α + β - 1) = u ^ (β - 1) * u ^ α := by
      rw [← Real.rpow_add hu.1]; congr 1; ring
    rw [hup]
    have hval : β * ((α + β) * (u ^ (β - 1) * u ^ α)) - (α + β) * (β * u ^ (β - 1)) =
        β * (α + β) * u ^ (β - 1) * (u ^ α - 1) := by ring
    rw [hval]
    exact mul_neg_of_pos_of_neg
      (mul_pos (mul_pos hβ (add_pos hα hβ)) (Real.rpow_pos_of_pos hu.1 _))
      (sub_neg.mpr (Real.rpow_lt_one hu.1.le hu.2 hα))
  have hk1 : k 1 = 0 := by simp [k]
  rw [← hk_eq s hs.1, ← hk1]
  exact hk_anti (Set.Ico_subset_Icc_self hs) (right_mem_Icc.mpr zero_le_one) hs.2

/-- Lower bound on `lidstoneAuxU α β t s` for `0 ≤ t ≤ s ≤ 1`. -/
theorem lidstoneAuxU_ge {α β t s : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : 0 ≤ t) (hts : t ≤ s)
    (hs1 : s ≤ 1) :
    (2 * s ^ α * t ^ α / (α * β * (α + β) * (2 * α + β))) *
        (α * (1 - s ^ β) - β * (1 - s ^ α) * s ^ β) ≤ lidstoneAuxU α β t s := by
  have h1s : 0 ≤ 1 - s ^ α := sub_nonneg.mpr (Real.rpow_le_one (ht.trans hts) hs1 hα.le)
  have hts_pow : t ^ (α + β) ≤ s ^ (α + β) := Real.rpow_le_rpow ht hts (by linarith)
  have hnum : 2 * s ^ α * (α * (1 - s ^ β) - β * (1 - s ^ α) * s ^ β) ≤
      2 * α * s ^ α * (1 - s ^ β) - β * (1 - s ^ α) * (t ^ (α + β) + s ^ (α + β)) := by
    have hsab := (rpow_mul_rpow_of_nonneg (ht.trans hts) hα.ne' (by linarith) (c := β)).symm
    nlinarith [mul_nonneg hβ.le h1s]
  rw [lidstoneAuxU_apply, show (2 * s ^ α * t ^ α / (α * β * (α + β) * (2 * α + β))) *
      (α * (1 - s ^ β) - β * (1 - s ^ α) * s ^ β) =
      (t ^ α / (α * β * (α + β) * (2 * α + β))) *
        (2 * s ^ α * (α * (1 - s ^ β) - β * (1 - s ^ α) * s ^ β)) by ring]
  exact mul_le_mul_of_nonneg_left hnum (div_nonneg (Real.rpow_nonneg ht _)
    (mul_pos (mul_pos (mul_pos hα hβ) (add_pos hα hβ)) (by linarith)).le)

/-- Nonnegativity `0 ≤ lidstoneGreen α β t s` on `Set.Icc 0 1 ×ˢ Set.Icc 0 1`. -/
theorem lidstoneGreen_nonneg_of_mem_Icc {α β t s : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ht : t ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc 0 1) : 0 ≤ lidstoneGreen α β t s := by
  have haux : ∀ u v : ℝ, u ∈ Set.Icc 0 1 → v ∈ Set.Icc 0 1 → u ≤ v →
      0 ≤ lidstoneAuxU α β u v := fun u v hu hv huv ↦ by
    rcases eq_or_lt_of_le hv.2 with rfl | hv1
    · simp
    · exact le_trans (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg zero_le_two
          (Real.rpow_nonneg hv.1 _)) (Real.rpow_nonneg hu.1 _))
          (mul_pos (mul_pos (mul_pos hα hβ) (add_pos hα hβ)) (by linarith)).le)
          (lidstoneK_pos_of_mem_Ico hα hβ ⟨hv.1, hv1⟩).le)
        (lidstoneAuxU_ge hα hβ hu.1 huv hv.2)
  rcases le_total t s with hts | hst
  · rw [lidstoneGreen_of_le α β hts]; exact haux t s ht hs hts
  · rw [lidstoneGreen_of_ge α β hst]; exact haux s t hs ht hst

/-- Strict interior positivity `0 < lidstoneGreen α β t s` for all `α, β ∈ Set.Ioc 0 1` and
`t, s ∈ Set.Ioo 0 1`. -/
theorem lidstoneGreen_pos_of_mem_Ioo {α β t s : ℝ} (hα : α ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1)
    (ht : t ∈ Set.Ioo 0 1) (hs : s ∈ Set.Ioo 0 1) : 0 < lidstoneGreen α β t s := by
  have haux : ∀ u v : ℝ, u ∈ Set.Ioo 0 1 → v ∈ Set.Ioo 0 1 → u ≤ v →
      0 < lidstoneAuxU α β u v := fun u v hu hv huv ↦ lt_of_lt_of_le
    (mul_pos (div_pos (mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos hv.1 _))
        (Real.rpow_pos_of_pos hu.1 _))
        (mul_pos (mul_pos (mul_pos hα.1 hβ.1) (add_pos hα.1 hβ.1)) (by linarith [hα.1, hβ.1])))
      (lidstoneK_pos_of_mem_Ico hα.1 hβ.1 ⟨hv.1.le, hv.2⟩))
    (lidstoneAuxU_ge hα.1 hβ.1 hu.1.le huv hv.2.le)
  rcases le_total t s with hts | hst
  · rw [lidstoneGreen_of_le α β hts]; exact haux t s ht hs hts
  · rw [lidstoneGreen_of_ge α β hst]; exact haux s t hs ht hst

end Papers.arxiv_1411_5616
