module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehdi Nadjafikhah, Mehdi Jafari, "Symmetry
   Reduction of the Two-Dimensional Ricci Flow Equation", arXiv:1408.0242 (v1),
   https://arxiv.org/abs/1408.0242, DOI: https://doi.org/10.1155/2013/373701. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_1408_0242.Defs
public import Papers.arxiv_1408_0242.ChainRules
public import Papers.arxiv_1408_0242.SimilarityReductions
public import Papers.arxiv_1408_0242.ODEReductions2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Section 5: Group-Invariant Solutions for Table 5, Rows 5–9

Formalizes all 14 ODE solutions and exact two-dimensional Ricci flow group-invariant solutions in
Table 5, Rows 5–9 (`A^1_5` through `A^2_9`) of Nadjafikhah–Jafari. Each ODE solution `g_A...` is
verified directly as a `C²` classical solution of its corresponding reduced ODE from
`ODEReductions2`, then lifted to a `C²` classical solution of the 2D Ricci flow PDE by composing
the Table 4 and Table 3 lifting theorems and transferring via `IsRicciFlow2DSolution.congr` to the
exact Table 5 closed-form expression `u_A...`.

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_1408_0242

public section

/-! ### Private Calculus & ODE Solution Helpers -/

private lemma isRicciFlow2DSolution_of_set_eq {U V : Set (ℝ × ℝ × ℝ)} {u v : ℝ → ℝ → ℝ → ℝ}
    (hu : IsRicciFlow2DSolution U u) (hUV : U = V)
    (huv : ∀ p ∈ V, u p.1 p.2.1 p.2.2 = v p.1 p.2.1 p.2.2) :
    IsRicciFlow2DSolution V v := by
  subst hUV
  exact hu.congr huv

private lemma deriv_const_mul_exp (c1 c2 s : ℝ) :
    deriv (fun t : ℝ ↦ c2 * Real.exp (c1 * t)) s = c1 * c2 * Real.exp (c1 * s) := by
  have h : HasDerivAt (fun t : ℝ ↦ c2 * Real.exp (c1 * t)) (c1 * c2 * Real.exp (c1 * s)) s := by
    have h1 : HasDerivAt (fun t : ℝ ↦ c1 * t) c1 s := by
      simpa only [mul_one] using (hasDerivAt_id' s).const_mul c1
    convert (h1.exp).const_mul c2 using 1
    ring
  exact h.deriv

private lemma deriv2_const_mul_exp (c1 c2 s : ℝ) :
    deriv (deriv (fun t : ℝ ↦ c2 * Real.exp (c1 * t))) s = c1 ^ 2 * c2 * Real.exp (c1 * s) := by
  have hfun : deriv (fun t : ℝ ↦ c2 * Real.exp (c1 * t)) =
      fun t ↦ (c1 * c2) * Real.exp (c1 * t) := funext (deriv_const_mul_exp c1 c2)
  rw [hfun, deriv_const_mul_exp]
  ring

private lemma contDiffAt_const_mul_exp (c1 c2 s : ℝ) :
    ContDiffAt ℝ 2 (fun t : ℝ ↦ c2 * Real.exp (c1 * t)) s :=
  contDiffAt_const.mul (contDiffAt_const.mul contDiffAt_id).exp

private noncomputable def logisticExp (α β γ c1 c2 s : ℝ) : ℝ :=
  (α * c1 * Real.exp (c1 * (s + c2))) / (β + γ * Real.exp (c1 * (s + c2)))

private lemma isOpen_logisticExp (β γ c1 c2 : ℝ) :
    IsOpen { s : ℝ | β + γ * Real.exp (c1 * (s + c2)) ≠ 0 } := by
  have hcont : Continuous (fun s : ℝ ↦ β + γ * Real.exp (c1 * (s + c2))) :=
    continuous_const.add
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.add continuous_const))))
  exact isOpen_ne.preimage hcont

private lemma contDiffAt_logisticExp (α β γ c1 c2 : ℝ) {s : ℝ}
    (hden : β + γ * Real.exp (c1 * (s + c2)) ≠ 0) :
    ContDiffAt ℝ 2 (logisticExp α β γ c1 c2) s := by
  have hexp : ContDiffAt ℝ 2 (fun t : ℝ ↦ Real.exp (c1 * (t + c2))) s :=
    (contDiffAt_const.mul (contDiffAt_id.add contDiffAt_const)).exp
  exact (contDiffAt_const.mul hexp).div (contDiffAt_const.add (contDiffAt_const.mul hexp)) hden

private lemma hasDerivAt_exp_shift (c1 c2 s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (c1 * (t + c2))) (c1 * Real.exp (c1 * (s + c2))) s := by
  have hlin : HasDerivAt (fun t : ℝ ↦ c1 * (t + c2)) c1 s := by
    simpa only [mul_one] using ((hasDerivAt_id' s).add_const c2).const_mul c1
  convert hlin.exp using 1
  ring

private lemma deriv_logisticExp (α β γ c1 c2 : ℝ) {s : ℝ}
    (hden : β + γ * Real.exp (c1 * (s + c2)) ≠ 0) :
    deriv (logisticExp α β γ c1 c2) s =
      (α * β * c1 ^ 2 * Real.exp (c1 * (s + c2))) /
        (β + γ * Real.exp (c1 * (s + c2))) ^ 2 := by
  have hexp := hasDerivAt_exp_shift c1 c2 s
  have hnum := hexp.const_mul (α * c1)
  have hd := (hexp.const_mul γ).const_add β
  have hq : HasDerivAt
      (fun t : ℝ ↦ (α * c1 * Real.exp (c1 * (t + c2))) / (β + γ * Real.exp (c1 * (t + c2))))
      ((α * β * c1 ^ 2 * Real.exp (c1 * (s + c2))) /
        (β + γ * Real.exp (c1 * (s + c2))) ^ 2) s := by
    convert hnum.fun_div hd hden using 1
    field_simp [hden]
    ring
  exact hq.deriv

private lemma deriv2_logisticExp (α β γ c1 c2 : ℝ) {s : ℝ}
    (hden : β + γ * Real.exp (c1 * (s + c2)) ≠ 0) :
    deriv (deriv (logisticExp α β γ c1 c2)) s =
      (α * β * c1 ^ 3 * Real.exp (c1 * (s + c2)) *
        (β - γ * Real.exp (c1 * (s + c2)))) /
        (β + γ * Real.exp (c1 * (s + c2))) ^ 3 := by
  have hev : deriv (logisticExp α β γ c1 c2) =ᶠ[nhds s]
      fun t ↦ (α * β * c1 ^ 2 * Real.exp (c1 * (t + c2))) /
        (β + γ * Real.exp (c1 * (t + c2))) ^ 2 := by
    filter_upwards [(isOpen_logisticExp β γ c1 c2).mem_nhds hden] with t ht
    exact deriv_logisticExp α β γ c1 c2 ht
  have hexp := hasDerivAt_exp_shift c1 c2 s
  have hnum := hexp.const_mul (α * β * c1 ^ 2)
  have hd : HasDerivAt (fun t : ℝ ↦ (β + γ * Real.exp (c1 * (t + c2))) ^ 2)
      (2 * (β + γ * Real.exp (c1 * (s + c2))) * (γ * (c1 * Real.exp (c1 * (s + c2))))) s := by
    convert ((hexp.const_mul γ).const_add β).pow 2 using 1
    ring
  have hq : HasDerivAt
      (fun t : ℝ ↦ (α * β * c1 ^ 2 * Real.exp (c1 * (t + c2))) /
        (β + γ * Real.exp (c1 * (t + c2))) ^ 2)
      ((α * β * c1 ^ 3 * Real.exp (c1 * (s + c2)) *
        (β - γ * Real.exp (c1 * (s + c2)))) /
        (β + γ * Real.exp (c1 * (s + c2))) ^ 3) s := by
    convert hnum.fun_div hd (pow_ne_zero 2 hden) using 1
    field_simp [hden]
    ring
  exact (hq.congr_of_eventuallyEq hev).deriv

private lemma logisticExp_ode_identity (α β γ c1 c2 : ℝ) {s : ℝ}
    (hden : β + γ * Real.exp (c1 * (s + c2)) ≠ 0) :
    γ * logisticExp α β γ c1 c2 s ^ 2 * deriv (logisticExp α β γ c1 c2) s -
      α * deriv (logisticExp α β γ c1 c2) s ^ 2 +
      α * logisticExp α β γ c1 c2 s * deriv (deriv (logisticExp α β γ c1 c2)) s = 0 := by
  rw [deriv_logisticExp α β γ c1 c2 hden, deriv2_logisticExp α β γ c1 c2 hden, logisticExp]
  field_simp [hden]
  ring

private lemma isReducedODESolution_logisticExp {odeOp : (ℝ → ℝ) → ℝ → ℝ}
    {I : Set ℝ} {g : ℝ → ℝ} (α β γ c1 c2 : ℝ)
    (hI : I = { s : ℝ | β + γ * Real.exp (c1 * (s + c2)) ≠ 0 })
    (hg : ∀ s, g s = logisticExp α β γ c1 c2 s)
    (hode : ∀ s, β + γ * Real.exp (c1 * (s + c2)) ≠ 0 →
      (γ * logisticExp α β γ c1 c2 s ^ 2 * deriv (logisticExp α β γ c1 c2) s -
        α * deriv (logisticExp α β γ c1 c2) s ^ 2 +
        α * logisticExp α β γ c1 c2 s * deriv (deriv (logisticExp α β γ c1 c2)) s = 0) →
      odeOp (logisticExp α β γ c1 c2) s = 0) :
    IsReducedODESolution odeOp I g := by
  subst hI
  rw [funext hg, isReducedODESolution_iff]
  exact ⟨isOpen_logisticExp β γ c1 c2,
    fun s hs ↦ contDiffAt_logisticExp α β γ c1 c2 hs,
    fun s hs ↦ hode s hs (logisticExp_ode_identity α β γ c1 c2 hs)⟩

private lemma contDiffAt_tanh (u : ℝ) : ContDiffAt ℝ 2 Real.tanh u := by
  have hfun : Real.tanh = fun t ↦ Real.sinh t / Real.cosh t :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  exact Real.contDiff_sinh.contDiffAt.div Real.contDiff_cosh.contDiffAt (Real.cosh_pos u).ne'

private lemma hasDerivAt_tanh (u : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh u ^ 2) u := by
  have hfun : Real.tanh = fun t ↦ Real.sinh t / Real.cosh t :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  have hc : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  convert (Real.hasDerivAt_sinh u).fun_div (Real.hasDerivAt_cosh u) hc using 1
  field_simp [hc]

private lemma deriv_div_of_eq_on {I : Set ℝ} {g h h1 h2 : ℝ → ℝ} {K : ℝ}
    (hI : IsOpen I)
    (heq : ∀ s ∈ I, g s = K / h s)
    (hhne : ∀ s ∈ I, h s ≠ 0)
    (hh1 : ∀ s ∈ I, HasDerivAt h (h1 s) s)
    (hh2 : ∀ s ∈ I, HasDerivAt h1 (h2 s) s)
    {s : ℝ} (hs : s ∈ I) :
    deriv g s = -(K * h1 s) / (h s) ^ 2 ∧
    deriv (deriv g) s = K * (2 * (h1 s) ^ 2 - h s * h2 s) / (h s) ^ 3 := by
  have hderiv1 : ∀ t ∈ I, deriv g t = -(K * h1 t) / (h t) ^ 2 := fun t ht ↦ by
    have hev : g =ᶠ[nhds t] fun x ↦ K / h x := by
      filter_upwards [hI.mem_nhds ht] with x hx
      exact heq x hx
    have hq : HasDerivAt (fun x ↦ K / h x) (-(K * h1 t) / (h t) ^ 2) t := by
      convert (hasDerivAt_const t K).fun_div (hh1 t ht) (hhne t ht) using 1
      field_simp [hhne t ht]
      ring
    exact (hq.congr_of_eventuallyEq hev).deriv
  refine ⟨hderiv1 s hs, ?_⟩
  have hev2 : deriv g =ᶠ[nhds s] fun t ↦ -(K * h1 t) / (h t) ^ 2 := by
    filter_upwards [hI.mem_nhds hs] with t ht
    exact hderiv1 t ht
  have hnum : HasDerivAt (fun t ↦ -(K * h1 t)) (-(K * h2 s)) s :=
    ((hh2 s hs).const_mul K).neg
  have hden : HasDerivAt (fun t ↦ (h t) ^ 2) (2 * h s * h1 s) s := by
    convert (hh1 s hs).pow 2 using 1
    ring
  have hq2 : HasDerivAt (fun t ↦ -(K * h1 t) / (h t) ^ 2)
      (K * (2 * (h1 s) ^ 2 - h s * h2 s) / (h s) ^ 3) s := by
    convert hnum.fun_div hden (pow_ne_zero 2 (hhne s hs)) using 1
    field_simp [hhne s hs]
    ring
  exact (hq2.congr_of_eventuallyEq hev2).deriv

/-! ### Row 5: `A^1_5`, `A^2_5`, `A^3_5` -/

/-- Reduced ODE solution for `A^1_5`. -/
noncomputable def g_A1_5 (c1 c2 s : ℝ) : ℝ :=
  (c1 * (1 + c1) * s ^ c1) /
    (-(s ^ c1) * (1 + c1 - s) + c1 * c2 * (1 + c1) * (s - 1) ^ (c1 + 1))

theorem g_A1_5_def (c1 c2 s : ℝ) :
    g_A1_5 c1 c2 s =
      (c1 * (1 + c1) * s ^ c1) /
        (-(s ^ c1) * (1 + c1 - s) + c1 * c2 * (1 + c1) * (s - 1) ^ (c1 + 1)) := by rfl

/-- Exact 2D Ricci flow invariant solution for `A^1_5`. -/
noncomputable def u_A1_5 (c1 c2 x y t : ℝ) : ℝ :=
  (c1 * (1 + c1) * ((t - Real.log x) / (y - Real.log x)) ^ c1) /
    (x * (y - Real.log x) *
      (-(((t - Real.log x) / (y - Real.log x)) ^ c1) *
          (1 + c1 - (t - Real.log x) / (y - Real.log x)) +
        c1 * c2 * (1 + c1) * ((t - y) / (y - Real.log x)) ^ (c1 + 1)))

theorem u_A1_5_def (c1 c2 x y t : ℝ) :
    u_A1_5 c1 c2 x y t =
      (c1 * (1 + c1) * ((t - Real.log x) / (y - Real.log x)) ^ c1) /
        (x * (y - Real.log x) *
          (-(((t - Real.log x) / (y - Real.log x)) ^ c1) *
              (1 + c1 - (t - Real.log x) / (y - Real.log x)) +
            c1 * c2 * (1 + c1) * ((t - y) / (y - Real.log x)) ^ (c1 + 1))) := by rfl

/-- `g_A1_5 c1 c2` is a `C²` solution of `ode_A1_5` on its natural open domain. -/
theorem isReducedODESolution_g_A1_5 (c1 c2 : ℝ) :
    IsReducedODESolution ode_A1_5
      { s : ℝ | 0 < s ∧ 1 < s ∧
        -(s ^ c1) * (1 + c1 - s) + c1 * c2 * (1 + c1) * (s - 1) ^ (c1 + 1) ≠ 0 }
      (g_A1_5 c1 c2) := by
  set I : Set ℝ :=
    { s : ℝ | 0 < s ∧ 1 < s ∧
      -(s ^ c1) * (1 + c1 - s) + c1 * c2 * (1 + c1) * (s - 1) ^ (c1 + 1) ≠ 0 }
  let K : ℝ := c1 * (1 + c1)
  let h : ℝ → ℝ := fun s ↦ s - 1 - c1 + K * c2 * ((s - 1) ^ (c1 + 1) / s ^ c1)
  let h1 : ℝ → ℝ := fun s ↦ 1 + K * c2 * (((s - 1) ^ c1 / s ^ (c1 + 1)) * (s + c1))
  let h2 : ℝ → ℝ :=
    fun s ↦ K * c2 * (((s - 1) ^ c1 / s ^ (c1 + 1)) * K / (s * (s - 1)))
  have hIopen : IsOpen I := by
    rw [isOpen_iff_mem_nhds]
    intro s ⟨hs0, hs1, hden⟩
    have hc1 : ContinuousAt (fun t : ℝ ↦ t ^ c1) s :=
      Real.continuousAt_rpow_const s c1 (Or.inl hs0.ne')
    have hc2 : ContinuousAt (fun t : ℝ ↦ (t - 1) ^ (c1 + 1)) s := by
      have hcd2 : ContDiffAt ℝ 2 (fun t : ℝ ↦ (t - 1) ^ (c1 + 1)) s :=
        (Real.contDiffAt_rpow_const (n := 2) (Or.inl (sub_pos.mpr hs1).ne')).comp s
          (contDiffAt_id.sub contDiffAt_const)
      exact hcd2.continuousAt
    have hcont : ContinuousAt
        (fun t : ℝ ↦ -(t ^ c1) * (1 + c1 - t) + c1 * c2 * (1 + c1) * (t - 1) ^ (c1 + 1)) s :=
      ((hc1.neg).mul (continuousAt_const.sub continuousAt_id)).add
        (continuousAt_const.mul hc2)
    exact Filter.inter_mem (isOpen_Ioi.mem_nhds hs0)
      (Filter.inter_mem (isOpen_Ioi.mem_nhds hs1)
        (hcont.preimage_mem_nhds (isOpen_ne.mem_nhds hden)))
  have hh_mul : ∀ s ∈ I, h s * s ^ c1 =
      -(s ^ c1) * (1 + c1 - s) + c1 * c2 * (1 + c1) * (s - 1) ^ (c1 + 1) := by
    intro s ⟨hs0, _, _⟩
    have hsc : s ^ c1 ≠ 0 := (Real.rpow_pos_of_pos hs0 c1).ne'
    dsimp only [h, K]
    field_simp [hsc]
    ring
  have hhne : ∀ s ∈ I, h s ≠ 0 := fun s hs hzero ↦ by
    have := hh_mul s hs
    rw [hzero, zero_mul] at this
    exact hs.2.2 this.symm
  have heq : ∀ s ∈ I, g_A1_5 c1 c2 s = K / h s := fun s hs ↦ by
    have hsc : s ^ c1 ≠ 0 := (Real.rpow_pos_of_pos hs.1 c1).ne'
    rw [g_A1_5_def, ← hh_mul s hs]
    dsimp only [K]
    field_simp [hsc, hhne s hs]
  have hh1 : ∀ s ∈ I, HasDerivAt h (h1 s) s := fun s ⟨hs0, hs1, _⟩ ↦ by
    have hs1p : 0 < s - 1 := sub_pos.mpr hs1
    have hsc : s ^ c1 ≠ 0 := (Real.rpow_pos_of_pos hs0 c1).ne'
    have hnum : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ (c1 + 1))
        ((c1 + 1) * (s - 1) ^ c1) s := by
      have hd := (Real.hasDerivAt_rpow_const (p := c1 + 1) (x := s - 1)
        (Or.inl hs1p.ne')).comp s ((hasDerivAt_id' s).sub_const 1)
      simpa only [Function.comp_def, add_sub_cancel_right, mul_one] using hd
    have hden' : HasDerivAt (fun t : ℝ ↦ t ^ c1) (c1 * s ^ (c1 - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hs0.ne')
    have hpow1 : s ^ (c1 + 1) = s ^ c1 * s := Real.rpow_add_one hs0.ne' c1
    have hpow2 : (s - 1) ^ (c1 + 1) = (s - 1) ^ c1 * (s - 1) :=
      Real.rpow_add_one hs1p.ne' c1
    have hsc_sub : s ^ (c1 - 1) = s ^ c1 / s := by rw [Real.rpow_sub hs0, Real.rpow_one]
    have hq : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ (c1 + 1) / t ^ c1)
        (((s - 1) ^ c1 / s ^ (c1 + 1)) * (s + c1)) s := by
      convert hnum.fun_div hden' hsc using 1
      rw [hpow1, hpow2, hsc_sub]
      field_simp [hsc, hs0.ne']
      ring
    have hlin : HasDerivAt (fun t : ℝ ↦ t - 1 - c1) 1 s :=
      ((hasDerivAt_id' s).sub_const 1).sub_const c1
    exact hlin.fun_add (hq.const_mul (K * c2))
  have hh2 : ∀ s ∈ I, HasDerivAt h1 (h2 s) s := fun s ⟨hs0, hs1, _⟩ ↦ by
    have hs1p : 0 < s - 1 := sub_pos.mpr hs1
    have hsc : s ^ c1 ≠ 0 := (Real.rpow_pos_of_pos hs0 c1).ne'
    have hsc1 : s ^ (c1 + 1) ≠ 0 := (Real.rpow_pos_of_pos hs0 (c1 + 1)).ne'
    have hnum : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ c1) (c1 * (s - 1) ^ (c1 - 1)) s := by
      simpa only [Function.comp_def, mul_one] using
        (Real.hasDerivAt_rpow_const (p := c1) (x := s - 1)
          (Or.inl hs1p.ne')).comp s ((hasDerivAt_id' s).sub_const 1)
    have hden' : HasDerivAt (fun t : ℝ ↦ t ^ (c1 + 1)) ((c1 + 1) * s ^ c1) s := by
      simpa only [add_sub_cancel_right] using
        Real.hasDerivAt_rpow_const (p := c1 + 1) (x := s) (Or.inl hs0.ne')
    have hR := hnum.fun_div hden' hsc1
    have hmul := hR.fun_mul ((hasDerivAt_id' s).add_const c1)
    have hpow1 : s ^ (c1 + 1) = s ^ c1 * s := Real.rpow_add_one hs0.ne' c1
    have hs1_sub : (s - 1) ^ (c1 - 1) = (s - 1) ^ c1 / (s - 1) := by
      rw [Real.rpow_sub hs1p, Real.rpow_one]
    have hq : HasDerivAt (fun t : ℝ ↦ ((t - 1) ^ c1 / t ^ (c1 + 1)) * (t + c1))
        (((s - 1) ^ c1 / s ^ (c1 + 1)) * K / (s * (s - 1))) s := by
      convert hmul using 1
      dsimp only [K]
      rw [hpow1, hs1_sub]
      field_simp [hsc, hs0.ne', hs1p.ne']
      ring
    exact (hq.const_mul (K * c2)).const_add 1
  rw [isReducedODESolution_iff]
  refine ⟨hIopen, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hs1p : 0 < s - 1 := sub_pos.mpr hs.2.1
    have hcd1 : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ c1) s :=
      Real.contDiffAt_rpow_const (n := 2) (Or.inl hs.1.ne')
    have hcd2 : ContDiffAt ℝ 2 (fun t : ℝ ↦ (t - 1) ^ (c1 + 1)) s :=
      (Real.contDiffAt_rpow_const (n := 2) (Or.inl hs1p.ne')).comp s
        (contDiffAt_id.sub contDiffAt_const)
    exact (contDiffAt_const.mul hcd1).div
      ((hcd1.neg.mul (contDiffAt_const.sub contDiffAt_id)).add (contDiffAt_const.mul hcd2)) hs.2.2
  · rcases deriv_div_of_eq_on hIopen heq hhne hh1 hh2 hs with ⟨hd1, hd2⟩
    have hs0 : s ≠ 0 := hs.1.ne'
    have hs1 : s - 1 ≠ 0 := (sub_pos.mpr hs.2.1).ne'
    have hsc : s ^ c1 ≠ 0 := (Real.rpow_pos_of_pos hs.1 c1).ne'
    have hpow1 : s ^ (c1 + 1) = s ^ c1 * s := Real.rpow_add_one hs0 c1
    have hpow2 : (s - 1) ^ (c1 + 1) = (s - 1) ^ c1 * (s - 1) :=
      Real.rpow_add_one hs1 c1
    rw [ode_A1_5_def, heq s hs, hd1, hd2]
    have hhs : h s ≠ 0 := hhne s hs
    field_simp [hhs]
    dsimp only [h, h1, h2, K]
    rw [hpow1, hpow2]
    field_simp [hsc, hs0, hs1]
    ring

/-- `u_A1_5 c1 c2` is a `C²` classical solution of the 2D Ricci flow PDE on its open domain. -/
theorem isRicciFlow2DSolution_u_A1_5 (c1 c2 : ℝ) :
    IsRicciFlow2DSolution
      { p : ℝ × ℝ × ℝ | 0 < p.1 ∧ p.2.1 - Real.log p.1 ≠ 0 ∧
        1 < (p.2.2 - Real.log p.1) / (p.2.1 - Real.log p.1) ∧
        -(((p.2.2 - Real.log p.1) / (p.2.1 - Real.log p.1)) ^ c1) *
            (1 + c1 - (p.2.2 - Real.log p.1) / (p.2.1 - Real.log p.1)) +
          c1 * c2 * (1 + c1) * ((p.2.2 - p.2.1) / (p.2.1 - Real.log p.1)) ^ (c1 + 1) ≠ 0 }
      (u_A1_5 c1 c2) := by
  have hsol := table3_row5_solution (table4_A1_5_solution (isReducedODESolution_g_A1_5 c1 c2))
  refine isRicciFlow2DSolution_of_set_eq hsol ?_ ?_
  · ext ⟨x, y, t⟩
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hne, _, hs1, hden⟩
      have hsub : (t - Real.log x) / (y - Real.log x) - 1 = (t - y) / (y - Real.log x) := by
        field_simp [hne]; ring
      rw [hsub] at hden
      exact ⟨hx, hne, hs1, hden⟩
    · rintro ⟨hx, hne, hs1, hden⟩
      have hsub : (t - Real.log x) / (y - Real.log x) - 1 = (t - y) / (y - Real.log x) := by
        field_simp [hne]; ring
      refine ⟨hx, hne, by linarith, hs1, ?_⟩
      rwa [hsub]
  · intro ⟨x, y, t⟩ ⟨hx, hne, _, _⟩
    have hsub : (t - Real.log x) / (y - Real.log x) - 1 = (t - y) / (y - Real.log x) := by
      field_simp [hne]; ring
    dsimp only
    rw [g_A1_5_def, u_A1_5_def, hsub]
    field_simp [hx.ne', hne]

/-- Reduced ODE solution for `A^2_5`. -/
noncomputable def g_A2_5 (c1 c2 s : ℝ) : ℝ :=
  c2 * Real.exp (c1 * s)

theorem g_A2_5_def (c1 c2 s : ℝ) :
    g_A2_5 c1 c2 s = c2 * Real.exp (c1 * s) := by rfl

/-- Exact 2D Ricci flow invariant solution for `A^2_5`. -/
noncomputable def u_A2_5 (c1 c2 x y _ : ℝ) : ℝ :=
  (c2 / x) * Real.exp (c1 * (y - Real.log x))

theorem u_A2_5_def (c1 c2 x y t : ℝ) :
    u_A2_5 c1 c2 x y t = (c2 / x) * Real.exp (c1 * (y - Real.log x)) := by rfl

/-- `g_A2_5 c1 c2` is a `C²` solution of `ode_A2_5` on `ℝ`. -/
theorem isReducedODESolution_g_A2_5 (c1 c2 : ℝ) :
    IsReducedODESolution ode_A2_5 Set.univ (g_A2_5 c1 c2) := by
  rw [isReducedODESolution_iff]
  refine ⟨isOpen_univ, fun s _ ↦ contDiffAt_const_mul_exp c1 c2 s, fun s _ ↦ ?_⟩
  rw [ode_A2_5_def, show g_A2_5 c1 c2 = fun t ↦ c2 * Real.exp (c1 * t) from rfl,
    deriv_const_mul_exp, deriv2_const_mul_exp]
  ring

/-- `u_A2_5 c1 c2` is a `C²` classical solution of the 2D Ricci flow PDE on `x > 0`. -/
theorem isRicciFlow2DSolution_u_A2_5 (c1 c2 : ℝ) :
    IsRicciFlow2DSolution { p : ℝ × ℝ × ℝ | 0 < p.1 } (u_A2_5 c1 c2) := by
  have hsol := table3_row5_solution (table4_A2_5_solution (isReducedODESolution_g_A2_5 c1 c2))
  refine isRicciFlow2DSolution_of_set_eq hsol (by ext ⟨x, y, t⟩; simp) ?_
  intro ⟨x, y, t⟩ hx
  rw [Set.mem_ofPred_eq] at hx
  dsimp only at hx ⊢
  rw [g_A2_5_def, u_A2_5_def]
  field_simp [hx.ne']

/-- Reduced ODE solution for `A^3_5`. -/
noncomputable def g_A3_5 (c1 c2 s : ℝ) : ℝ :=
  (2 * c1 * Real.exp (c1 * (s + c2))) / (-1 + Real.exp (c1 * (s + c2)))

theorem g_A3_5_def (c1 c2 s : ℝ) :
    g_A3_5 c1 c2 s =
      (2 * c1 * Real.exp (c1 * (s + c2))) / (-1 + Real.exp (c1 * (s + c2))) := by rfl

/-- Exact 2D Ricci flow invariant solution for `A^3_5`. -/
noncomputable def u_A3_5 (c1 c2 x y t : ℝ) : ℝ :=
  (2 * c1 * Real.exp (c1 * (t + y - 2 * Real.log x + c2))) /
    (-x + x * Real.exp (c1 * (t + y - 2 * Real.log x + c2)))

theorem u_A3_5_def (c1 c2 x y t : ℝ) :
    u_A3_5 c1 c2 x y t =
      (2 * c1 * Real.exp (c1 * (t + y - 2 * Real.log x + c2))) /
        (-x + x * Real.exp (c1 * (t + y - 2 * Real.log x + c2))) := by rfl

/-- `g_A3_5 c1 c2` is a `C²` solution of the repaired `ode_A3_5` on its open domain. -/
theorem isReducedODESolution_g_A3_5 (c1 c2 : ℝ) :
    IsReducedODESolution ode_A3_5
      { s : ℝ | -1 + Real.exp (c1 * (s + c2)) ≠ 0 } (g_A3_5 c1 c2) :=
  isReducedODESolution_logisticExp 2 (-1) 1 c1 c2 (by ext s; simp)
    (fun s ↦ by simp only [g_A3_5_def, logisticExp, one_mul])
    (fun s _ hid ↦ by rw [ode_A3_5_def]; linarith)

/-- `u_A3_5 c1 c2` is a `C²` classical solution of the 2D Ricci flow PDE on its open domain. -/
theorem isRicciFlow2DSolution_u_A3_5 (c1 c2 : ℝ) :
    IsRicciFlow2DSolution
      { p : ℝ × ℝ × ℝ | 0 < p.1 ∧
        -1 + Real.exp (c1 * (p.2.2 + p.2.1 - 2 * Real.log p.1 + c2)) ≠ 0 }
      (u_A3_5 c1 c2) := by
  have hsol := table3_row5_solution (table4_A3_5_solution (isReducedODESolution_g_A3_5 c1 c2))
  refine isRicciFlow2DSolution_of_set_eq hsol ?_ ?_
  · ext ⟨x, y, t⟩
    have harg : (y - Real.log x) + (t - Real.log x) + c2 = t + y - 2 * Real.log x + c2 := by ring
    simp [harg]
  · intro ⟨x, y, t⟩ ⟨hx, hden⟩
    have harg : (y - Real.log x) + (t - Real.log x) + c2 = t + y - 2 * Real.log x + c2 := by ring
    dsimp only
    rw [g_A3_5_def, u_A3_5_def, harg]
    have hden' : -x + x * Real.exp (c1 * (t + y - 2 * Real.log x + c2)) ≠ 0 := by
      have hf : -x + x * Real.exp (c1 * (t + y - 2 * Real.log x + c2)) =
          x * (-1 + Real.exp (c1 * (t + y - 2 * Real.log x + c2))) := by ring
      rw [hf]
      exact mul_ne_zero hx.ne' hden
    field_simp [hx.ne', hden, hden']

/-! ### Row 6: `A^1_6`, `A^2_6`, `A^3_6` -/

/-- Reduced ODE solution for `A^1_6`. -/
def g_A1_6 (c1 s : ℝ) : ℝ :=
  -2 * s + c1

theorem g_A1_6_def (c1 s : ℝ) :
    g_A1_6 c1 s = -2 * s + c1 := by rfl

/-- Exact 2D Ricci flow invariant solution for `A^1_6`. -/
noncomputable def u_A1_6 (c1 x y t : ℝ) : ℝ :=
  (-2 * t + c1) / (x * (y - Real.log x) ^ 2)

theorem u_A1_6_def (c1 x y t : ℝ) :
    u_A1_6 c1 x y t = (-2 * t + c1) / (x * (y - Real.log x) ^ 2) := by rfl

/-- `g_A1_6 c1` is a `C²` solution of `ode_A1_6` on `ℝ`. -/
theorem isReducedODESolution_g_A1_6 (c1 : ℝ) :
    IsReducedODESolution ode_A1_6 Set.univ (g_A1_6 c1) := by
  rw [isReducedODESolution_iff]
  refine ⟨isOpen_univ, fun s _ ↦ (contDiffAt_const.mul contDiffAt_id).add contDiffAt_const,
    fun s _ ↦ ?_⟩
  have hd : HasDerivAt (fun t : ℝ ↦ -2 * t + c1) (-2) s := by
    simpa only [mul_one] using ((hasDerivAt_id' s).const_mul (-2)).add_const c1
  rw [ode_A1_6_def, show g_A1_6 c1 = fun t ↦ -2 * t + c1 from rfl, hd.deriv]
  ring

/-- `u_A1_6 c1` is a `C²` classical solution of the 2D Ricci flow PDE on its open domain. -/
theorem isRicciFlow2DSolution_u_A1_6 (c1 : ℝ) :
    IsRicciFlow2DSolution
      { p : ℝ × ℝ × ℝ | 0 < p.1 ∧ p.2.1 - Real.log p.1 ≠ 0 } (u_A1_6 c1) := by
  have hsol := table3_row6_solution (table4_A1_6_solution (isReducedODESolution_g_A1_6 c1))
  refine isRicciFlow2DSolution_of_set_eq hsol (by ext ⟨x, y, t⟩; simp) ?_
  intro ⟨x, y, t⟩ ⟨hx, hne⟩
  dsimp only
  rw [g_A1_6_def, u_A1_6_def]
  field_simp [hx.ne', hne]

/-- Reduced ODE solution for `A^2_6`. -/
noncomputable def g_A2_6 (c1 c2 s : ℝ) : ℝ :=
  (1 / (2 * c1 ^ 2)) * (1 - Real.tanh ((s + c2) / (2 * c1)) ^ 2)

theorem g_A2_6_def (c1 c2 s : ℝ) :
    g_A2_6 c1 c2 s = (1 / (2 * c1 ^ 2)) * (1 - Real.tanh ((s + c2) / (2 * c1)) ^ 2) := by rfl

/-- Exact 2D Ricci flow invariant solution for `A^2_6`. -/
noncomputable def u_A2_6 (c1 c2 x y t : ℝ) : ℝ :=
  (t / (2 * c1 ^ 2 * x)) * (1 - Real.tanh ((y - Real.log x + c2) / (2 * c1)) ^ 2)

theorem u_A2_6_def (c1 c2 x y t : ℝ) :
    u_A2_6 c1 c2 x y t =
      (t / (2 * c1 ^ 2 * x)) * (1 - Real.tanh ((y - Real.log x + c2) / (2 * c1)) ^ 2) := by rfl

/-- `g_A2_6 c1 c2` is a `C²` solution of `ode_A2_6` on `ℝ` whenever `c1 ≠ 0`. -/
theorem isReducedODESolution_g_A2_6 {c1 : ℝ} (hc1 : c1 ≠ 0) (c2 : ℝ) :
    IsReducedODESolution ode_A2_6 Set.univ (g_A2_6 c1 c2) := by
  let θ : ℝ → ℝ := fun t ↦ (t + c2) / (2 * c1)
  have hθ : ∀ s : ℝ, HasDerivAt θ (1 / (2 * c1)) s := fun s ↦ by
    simpa only [one_div] using ((hasDerivAt_id' s).add_const c2).div_const (2 * c1)
  have hT : ∀ s : ℝ, HasDerivAt (fun t ↦ Real.tanh (θ t))
      ((1 - Real.tanh (θ s) ^ 2) / (2 * c1)) s := fun s ↦ by
    simpa only [Function.comp_def, mul_one_div] using (hasDerivAt_tanh (θ s)).comp s (hθ s)
  have h1m : ∀ s : ℝ, HasDerivAt (fun t ↦ 1 - Real.tanh (θ t) ^ 2)
      (-(2 * Real.tanh (θ s) * ((1 - Real.tanh (θ s) ^ 2) / (2 * c1)))) s := fun s ↦ by
    have hp : HasDerivAt (fun t ↦ Real.tanh (θ t) ^ 2)
        (2 * Real.tanh (θ s) * ((1 - Real.tanh (θ s) ^ 2) / (2 * c1))) s := by
      convert (hT s).pow 2 using 1
      ring
    simpa only [zero_sub] using (hasDerivAt_const s (1 : ℝ)).fun_sub hp
  have hd1 : ∀ s : ℝ, deriv (g_A2_6 c1 c2) s =
      -(Real.tanh (θ s) * (1 - Real.tanh (θ s) ^ 2)) / (2 * c1 ^ 3) := fun s ↦ by
    have hg : HasDerivAt (fun t ↦ (1 / (2 * c1 ^ 2)) * (1 - Real.tanh (θ t) ^ 2))
        (-(Real.tanh (θ s) * (1 - Real.tanh (θ s) ^ 2)) / (2 * c1 ^ 3)) s := by
      convert (h1m s).const_mul (1 / (2 * c1 ^ 2)) using 1
      field_simp [hc1]
    exact hg.deriv
  have hd2 : ∀ s : ℝ, deriv (deriv (g_A2_6 c1 c2)) s =
      -((1 - Real.tanh (θ s) ^ 2) * (1 - 3 * Real.tanh (θ s) ^ 2)) / (4 * c1 ^ 4) := fun s ↦ by
    rw [show deriv (g_A2_6 c1 c2) =
      fun t ↦ -(Real.tanh (θ t) * (1 - Real.tanh (θ t) ^ 2)) / (2 * c1 ^ 3) from funext hd1]
    have hprod := (((hT s).fun_mul (h1m s)).neg).div_const (2 * c1 ^ 3)
    have hq : HasDerivAt
        (fun t ↦ -(Real.tanh (θ t) * (1 - Real.tanh (θ t) ^ 2)) / (2 * c1 ^ 3))
        (-((1 - Real.tanh (θ s) ^ 2) * (1 - 3 * Real.tanh (θ s) ^ 2)) / (4 * c1 ^ 4)) s := by
      convert hprod using 1
      field_simp [hc1]
      ring
    exact hq.deriv
  rw [isReducedODESolution_iff]
  refine ⟨isOpen_univ, fun s _ ↦ ?_, fun s _ ↦ ?_⟩
  · have hθcd : ContDiffAt ℝ 2 θ s :=
      (contDiffAt_id.add contDiffAt_const).div_const (2 * c1)
    have hTcd : ContDiffAt ℝ 2 (fun t ↦ Real.tanh (θ t)) s :=
      (contDiffAt_tanh (θ s)).comp s hθcd
    exact contDiffAt_const.mul (contDiffAt_const.sub (hTcd.pow 2))
  · rw [ode_A2_6_def, hd1 s, hd2 s, g_A2_6_def]
    dsimp only [θ]
    field_simp [hc1]
    ring

/-- `u_A2_6 c1 c2` is a `C²` classical solution of the 2D Ricci flow PDE on `x > 0`
whenever `c1 ≠ 0`. -/
theorem isRicciFlow2DSolution_u_A2_6 {c1 : ℝ} (hc1 : c1 ≠ 0) (c2 : ℝ) :
    IsRicciFlow2DSolution { p : ℝ × ℝ × ℝ | 0 < p.1 } (u_A2_6 c1 c2) := by
  have hsol := table3_row6_solution (table4_A2_6_solution (isReducedODESolution_g_A2_6 hc1 c2))
  refine isRicciFlow2DSolution_of_set_eq hsol (by ext ⟨x, y, t⟩; simp) ?_
  intro ⟨x, y, t⟩ hx
  rw [Set.mem_ofPred_eq] at hx
  dsimp only at hx ⊢
  rw [g_A2_6_def, u_A2_6_def]
  field_simp [hx.ne', hc1]

/-- Reduced ODE solution for `A^3_6`. -/
noncomputable def g_A3_6 (c1 c2 s : ℝ) : ℝ :=
  (c1 * Real.exp (c1 * (s + c2))) / (-1 + Real.exp (c1 * (s + c2)))

theorem g_A3_6_def (c1 c2 s : ℝ) :
    g_A3_6 c1 c2 s =
      (c1 * Real.exp (c1 * (s + c2))) / (-1 + Real.exp (c1 * (s + c2))) := by rfl

/-- Exact 2D Ricci flow invariant solution for `A^3_6`. -/
noncomputable def u_A3_6 (c1 c2 x y t : ℝ) : ℝ :=
  (c1 * Real.exp (c1 * (t - y + Real.log x + c2))) /
    (-x + x * Real.exp (c1 * (t - y + Real.log x + c2)))

theorem u_A3_6_def (c1 c2 x y t : ℝ) :
    u_A3_6 c1 c2 x y t =
      (c1 * Real.exp (c1 * (t - y + Real.log x + c2))) /
        (-x + x * Real.exp (c1 * (t - y + Real.log x + c2))) := by rfl

/-- `g_A3_6 c1 c2` is a `C²` solution of `ode_A3_6` on its open domain. -/
theorem isReducedODESolution_g_A3_6 (c1 c2 : ℝ) :
    IsReducedODESolution ode_A3_6
      { s : ℝ | -1 + Real.exp (c1 * (s + c2)) ≠ 0 } (g_A3_6 c1 c2) :=
  isReducedODESolution_logisticExp 1 (-1) 1 c1 c2 (by ext s; simp)
    (fun s ↦ by simp only [g_A3_6_def, logisticExp, one_mul])
    (fun s _ hid ↦ by rw [ode_A3_6_def]; linarith)

/-- `u_A3_6 c1 c2` is a `C²` classical solution of the 2D Ricci flow PDE on its open domain. -/
theorem isRicciFlow2DSolution_u_A3_6 (c1 c2 : ℝ) :
    IsRicciFlow2DSolution
      { p : ℝ × ℝ × ℝ | 0 < p.1 ∧
        -1 + Real.exp (c1 * (p.2.2 - p.2.1 + Real.log p.1 + c2)) ≠ 0 }
      (u_A3_6 c1 c2) := by
  have hsol := table3_row6_solution (table4_A3_6_solution (isReducedODESolution_g_A3_6 c1 c2))
  refine isRicciFlow2DSolution_of_set_eq hsol ?_ ?_
  · ext ⟨x, y, t⟩
    have harg : t - (y - Real.log x) + c2 = t - y + Real.log x + c2 := by ring
    simp [harg]
  · intro ⟨x, y, t⟩ ⟨hx, hden⟩
    have harg : t - (y - Real.log x) + c2 = t - y + Real.log x + c2 := by ring
    dsimp only
    rw [g_A3_6_def, u_A3_6_def, harg]
    have hden' : -x + x * Real.exp (c1 * (t - y + Real.log x + c2)) ≠ 0 := by
      have hf : -x + x * Real.exp (c1 * (t - y + Real.log x + c2)) =
          x * (-1 + Real.exp (c1 * (t - y + Real.log x + c2))) := by ring
      rw [hf]
      exact mul_ne_zero hx.ne' hden
    field_simp [hx.ne', hden, hden']

/-! ### Row 7: `A^1_7`, `A^2_7` -/

/-- Reduced ODE solution for `A^1_7`. -/
def g_A1_7 (c1 _ : ℝ) : ℝ :=
  c1

theorem g_A1_7_def (c1 s : ℝ) :
    g_A1_7 c1 s = c1 := by rfl

/-- Exact 2D Ricci flow invariant solution for `A^1_7`. -/
noncomputable def u_A1_7 (c1 _ y _ : ℝ) : ℝ :=
  c1 / y

theorem u_A1_7_def (c1 x y t : ℝ) :
    u_A1_7 c1 x y t = c1 / y := by rfl

/-- `g_A1_7 c1` is a `C²` solution of `ode_A1_7` on `ℝ`. -/
theorem isReducedODESolution_g_A1_7 (c1 : ℝ) :
    IsReducedODESolution ode_A1_7 Set.univ (g_A1_7 c1) := by
  rw [isReducedODESolution_iff]
  refine ⟨isOpen_univ, fun _ _ ↦ contDiffAt_const, fun s _ ↦ ?_⟩
  rw [ode_A1_7_def, show g_A1_7 c1 = fun _ ↦ c1 from rfl, deriv_const]

/-- `u_A1_7 c1` is a `C²` classical solution of the 2D Ricci flow PDE on `y > 0`. -/
theorem isRicciFlow2DSolution_u_A1_7 (c1 : ℝ) :
    IsRicciFlow2DSolution { p : ℝ × ℝ × ℝ | 0 < p.2.1 } (u_A1_7 c1) := by
  have hsol := table3_row7_solution (table4_A1_7_solution (isReducedODESolution_g_A1_7 c1))
  refine isRicciFlow2DSolution_of_set_eq hsol (by ext ⟨x, y, t⟩; simp) ?_
  intro ⟨x, y, t⟩ hy
  rw [Set.mem_ofPred_eq] at hy
  dsimp only at hy ⊢
  rw [g_A1_7_def, u_A1_7_def]
  field_simp [hy.ne']

/-- Reduced ODE solution for `A^2_7`. -/
noncomputable def g_A2_7 (c1 c2 s : ℝ) : ℝ :=
  (c1 * Real.exp (c1 * (s + c2))) / (-1 + Real.exp (c1 * (s + c2)))

theorem g_A2_7_def (c1 c2 s : ℝ) :
    g_A2_7 c1 c2 s =
      (c1 * Real.exp (c1 * (s + c2))) / (-1 + Real.exp (c1 * (s + c2))) := by rfl

/-- Exact 2D Ricci flow invariant solution for `A^2_7`. -/
noncomputable def u_A2_7 (c1 c2 x y t : ℝ) : ℝ :=
  (c1 * Real.exp (c1 * (Real.log y - Real.log x + t + c2))) /
    (x * y * (-1 + Real.exp (c1 * (Real.log y - Real.log x + t + c2))))

theorem u_A2_7_def (c1 c2 x y t : ℝ) :
    u_A2_7 c1 c2 x y t =
      (c1 * Real.exp (c1 * (Real.log y - Real.log x + t + c2))) /
        (x * y * (-1 + Real.exp (c1 * (Real.log y - Real.log x + t + c2)))) := by rfl

/-- `g_A2_7 c1 c2` is a `C²` solution of `ode_A2_7` on its open domain. -/
theorem isReducedODESolution_g_A2_7 (c1 c2 : ℝ) :
    IsReducedODESolution ode_A2_7
      { s : ℝ | -1 + Real.exp (c1 * (s + c2)) ≠ 0 } (g_A2_7 c1 c2) :=
  isReducedODESolution_logisticExp 1 (-1) 1 c1 c2 (by ext s; simp)
    (fun s ↦ by simp only [g_A2_7_def, logisticExp, one_mul])
    (fun s _ hid ↦ by rw [ode_A2_7_def]; linarith)

/-- `u_A2_7 c1 c2` is a `C²` classical solution of the 2D Ricci flow PDE on its open domain. -/
theorem isRicciFlow2DSolution_u_A2_7 (c1 c2 : ℝ) :
    IsRicciFlow2DSolution
      { p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1 ∧
        -1 + Real.exp (c1 * (Real.log p.2.1 - Real.log p.1 + p.2.2 + c2)) ≠ 0 }
      (u_A2_7 c1 c2) := by
  have hsol := table3_row7_solution (table4_A2_7_solution (isReducedODESolution_g_A2_7 c1 c2))
  refine isRicciFlow2DSolution_of_set_eq hsol ?_ ?_
  · ext ⟨x, y, t⟩
    have harg : (t + Real.log y) - Real.log x + c2 = Real.log y - Real.log x + t + c2 := by ring
    simp only [Set.mem_ofPred_eq, harg]
    tauto
  · intro ⟨x, y, t⟩ ⟨hx, hy, hden⟩
    have harg : (t + Real.log y) - Real.log x + c2 = Real.log y - Real.log x + t + c2 := by ring
    dsimp only
    rw [g_A2_7_def, u_A2_7_def, harg]
    field_simp [hx.ne', hy.ne', hden]

/-! ### Row 8: `A^1_8`, `A^2_8`, `A^3_8`, `A^4_8` -/

/-- Reduced ODE solution for `A^1_8`. -/
noncomputable def g_A1_8 (c1 c2 s : ℝ) : ℝ :=
  c2 * Real.exp (c1 * s)

theorem g_A1_8_def (c1 c2 s : ℝ) :
    g_A1_8 c1 c2 s = c2 * Real.exp (c1 * s) := by rfl

/-- Exact 2D Ricci flow invariant solution for `A^1_8`. -/
noncomputable def u_A1_8 (a c1 c2 x y _ : ℝ) : ℝ :=
  c2 * Real.exp (c1 * (y - a * x))

theorem u_A1_8_def (a c1 c2 x y t : ℝ) :
    u_A1_8 a c1 c2 x y t = c2 * Real.exp (c1 * (y - a * x)) := by rfl

/-- `g_A1_8 c1 c2` is a `C²` solution of `ode_A1_8` on `ℝ`. -/
theorem isReducedODESolution_g_A1_8 (c1 c2 : ℝ) :
    IsReducedODESolution ode_A1_8 Set.univ (g_A1_8 c1 c2) := by
  rw [isReducedODESolution_iff]
  refine ⟨isOpen_univ, fun s _ ↦ contDiffAt_const_mul_exp c1 c2 s, fun s _ ↦ ?_⟩
  rw [ode_A1_8_def, show g_A1_8 c1 c2 = fun t ↦ c2 * Real.exp (c1 * t) from rfl,
    deriv_const_mul_exp, deriv2_const_mul_exp]
  ring

/-- `u_A1_8 a c1 c2` is a `C²` classical solution of the 2D Ricci flow PDE on `ℝ³`. -/
theorem isRicciFlow2DSolution_u_A1_8 (a c1 c2 : ℝ) :
    IsRicciFlow2DSolution Set.univ (u_A1_8 a c1 c2) := by
  have hsol := table3_row8_solution a (table4_A1_8_solution a (isReducedODESolution_g_A1_8 c1 c2))
  refine isRicciFlow2DSolution_of_set_eq hsol (by ext ⟨x, y, t⟩; simp) ?_
  intro ⟨x, y, t⟩ _
  rfl

/-- Reduced ODE solution for `A^2_8`. -/
def g_A2_8 (a c1 s : ℝ) : ℝ :=
  -2 * a * s + c1

theorem g_A2_8_def (a c1 s : ℝ) :
    g_A2_8 a c1 s = -2 * a * s + c1 := by rfl

/-- Exact 2D Ricci flow invariant solution for `A^2_8`. -/
noncomputable def u_A2_8 (a c1 x y t : ℝ) : ℝ :=
  (-2 * a * t + c1) / (y - a * x) ^ 2

theorem u_A2_8_def (a c1 x y t : ℝ) :
    u_A2_8 a c1 x y t = (-2 * a * t + c1) / (y - a * x) ^ 2 := by rfl

/-- `g_A2_8 a c1` is a `C²` solution of `ode_A2_8 a` on `ℝ`. -/
theorem isReducedODESolution_g_A2_8 (a c1 : ℝ) :
    IsReducedODESolution (ode_A2_8 a) Set.univ (g_A2_8 a c1) := by
  rw [isReducedODESolution_iff]
  refine ⟨isOpen_univ, fun s _ ↦ (contDiffAt_const.mul contDiffAt_id).add contDiffAt_const,
    fun s _ ↦ ?_⟩
  have hd : HasDerivAt (fun t : ℝ ↦ -2 * a * t + c1) (-2 * a) s := by
    simpa only [mul_one] using ((hasDerivAt_id' s).const_mul (-2 * a)).add_const c1
  rw [ode_A2_8_def, show g_A2_8 a c1 = fun t ↦ -2 * a * t + c1 from rfl, hd.deriv]
  ring

/-- `u_A2_8 a c1` is a `C²` classical solution of the 2D Ricci flow PDE on `y - a x ≠ 0`. -/
theorem isRicciFlow2DSolution_u_A2_8 (a c1 : ℝ) :
    IsRicciFlow2DSolution { p : ℝ × ℝ × ℝ | p.2.1 - a * p.1 ≠ 0 } (u_A2_8 a c1) := by
  have hsol := table3_row8_solution a (table4_A2_8_solution a (isReducedODESolution_g_A2_8 a c1))
  refine isRicciFlow2DSolution_of_set_eq hsol (by ext ⟨x, y, t⟩; simp) ?_
  intro ⟨x, y, t⟩ _
  rfl

/-- Reduced ODE solution for `A^3_8`. -/
noncomputable def g_A3_8 (a c1 c2 s : ℝ) : ℝ :=
  (c1 * a * Real.exp (c1 * (s + c2))) / (-1 + Real.exp (c1 * (s + c2)))

theorem g_A3_8_def (a c1 c2 s : ℝ) :
    g_A3_8 a c1 c2 s =
      (c1 * a * Real.exp (c1 * (s + c2))) / (-1 + Real.exp (c1 * (s + c2))) := by rfl

/-- Exact 2D Ricci flow invariant solution for `A^3_8`. -/
noncomputable def u_A3_8 (a c1 c2 x y t : ℝ) : ℝ :=
  (c1 * a * Real.exp (c1 * (a * x - y + t + c2))) /
    (-1 + Real.exp (c1 * (a * x - y + t + c2)))

theorem u_A3_8_def (a c1 c2 x y t : ℝ) :
    u_A3_8 a c1 c2 x y t =
      (c1 * a * Real.exp (c1 * (a * x - y + t + c2))) /
        (-1 + Real.exp (c1 * (a * x - y + t + c2))) := by rfl

/-- `g_A3_8 a c1 c2` is a `C²` solution of `ode_A3_8 a` on its open domain. -/
theorem isReducedODESolution_g_A3_8 (a c1 c2 : ℝ) :
    IsReducedODESolution (ode_A3_8 a)
      { s : ℝ | -1 + Real.exp (c1 * (s + c2)) ≠ 0 } (g_A3_8 a c1 c2) :=
  isReducedODESolution_logisticExp a (-1) 1 c1 c2 (by ext s; simp)
    (fun s ↦ by simp only [g_A3_8_def, logisticExp, one_mul]; ring)
    (fun s _ hid ↦ by rw [ode_A3_8_def]; linarith)

/-- `u_A3_8 a c1 c2` is a `C²` classical solution of the 2D Ricci flow PDE on its open domain. -/
theorem isRicciFlow2DSolution_u_A3_8 (a c1 c2 : ℝ) :
    IsRicciFlow2DSolution
      { p : ℝ × ℝ × ℝ | -1 + Real.exp (c1 * (a * p.1 - p.2.1 + p.2.2 + c2)) ≠ 0 }
      (u_A3_8 a c1 c2) := by
  have hsol :=
    table3_row8_solution a (table4_A3_8_solution a (isReducedODESolution_g_A3_8 a c1 c2))
  refine isRicciFlow2DSolution_of_set_eq hsol ?_ ?_
  · ext ⟨x, y, t⟩
    have harg : t - (y - a * x) + c2 = a * x - y + t + c2 := by ring
    simp [harg]
  · intro ⟨x, y, t⟩ _
    have harg : t - (y - a * x) + c2 = a * x - y + t + c2 := by ring
    dsimp only
    rw [g_A3_8_def, u_A3_8_def, harg]

/-- Reduced ODE solution for `A^4_8`. -/
noncomputable def g_A4_8 (a c1 c2 s : ℝ) : ℝ :=
  (-(c1 ^ 2) * a * Real.exp (c1 / s)) /
    (Real.exp (c1 / s) * (c1 - s) - s * a * c1 ^ 2 * c2)

theorem g_A4_8_def (a c1 c2 s : ℝ) :
    g_A4_8 a c1 c2 s =
      (-(c1 ^ 2) * a * Real.exp (c1 / s)) /
        (Real.exp (c1 / s) * (c1 - s) - s * a * c1 ^ 2 * c2) := by rfl

/-- Exact 2D Ricci flow invariant solution for `A^4_8`. -/
noncomputable def u_A4_8 (a c1 c2 x y t : ℝ) : ℝ :=
  (-(c1 ^ 2) * a * Real.exp (c1 * (y - a * x) / t)) /
    (Real.exp (c1 * (y - a * x) / t) * (c1 * y - c1 * a * x - t) - c1 ^ 2 * c2 * a * t)

theorem u_A4_8_def (a c1 c2 x y t : ℝ) :
    u_A4_8 a c1 c2 x y t =
      (-(c1 ^ 2) * a * Real.exp (c1 * (y - a * x) / t)) /
        (Real.exp (c1 * (y - a * x) / t) * (c1 * y - c1 * a * x - t) - c1 ^ 2 * c2 * a * t) := by
  rfl

/-- `g_A4_8 a c1 c2` is a `C²` solution of `ode_A4_8 a` on its open domain. -/
theorem isReducedODESolution_g_A4_8 (a c1 c2 : ℝ) :
    IsReducedODESolution (ode_A4_8 a)
      { s : ℝ | s ≠ 0 ∧ Real.exp (c1 / s) * (c1 - s) - s * a * c1 ^ 2 * c2 ≠ 0 }
      (g_A4_8 a c1 c2) := by
  set I : Set ℝ :=
    { s : ℝ | s ≠ 0 ∧ Real.exp (c1 / s) * (c1 - s) - s * a * c1 ^ 2 * c2 ≠ 0 }
  let K : ℝ := -(c1 ^ 2) * a
  let C : ℝ := a * c1 ^ 2 * c2
  let h : ℝ → ℝ := fun s ↦ (c1 - s) - C * (s * Real.exp (-c1 / s))
  let h1 : ℝ → ℝ := fun s ↦ -1 - C * (((s + c1) / s) * Real.exp (-c1 / s))
  let h2 : ℝ → ℝ := fun s ↦ -C * ((c1 ^ 2 / s ^ 3) * Real.exp (-c1 / s))
  have hIopen : IsOpen I := by
    rw [isOpen_iff_mem_nhds]
    intro s ⟨hs0, hden⟩
    have hcont : ContinuousAt
        (fun t : ℝ ↦ Real.exp (c1 / t) * (c1 - t) - t * a * c1 ^ 2 * c2) s := by
      have hexp : ContinuousAt (fun t : ℝ ↦ Real.exp (c1 / t)) s :=
        (Real.continuous_exp.continuousAt).comp (continuousAt_const.div continuousAt_id hs0)
      exact (hexp.mul (continuousAt_const.sub continuousAt_id)).sub
        (((continuousAt_id.mul continuousAt_const).mul continuousAt_const).mul continuousAt_const)
    exact Filter.inter_mem (isOpen_ne.mem_nhds hs0)
      (hcont.preimage_mem_nhds (isOpen_ne.mem_nhds hden))
  have hh_mul : ∀ s ∈ I, h s * Real.exp (c1 / s) =
      Real.exp (c1 / s) * (c1 - s) - s * a * c1 ^ 2 * c2 := fun s _ ↦ by
    have hexp1 : Real.exp (-c1 / s) * Real.exp (c1 / s) = 1 := by
      rw [← Real.exp_add, show -c1 / s + c1 / s = 0 by ring, Real.exp_zero]
    dsimp only [h, C]
    linear_combination -(a * c1 ^ 2 * c2 * s) * hexp1
  have hhne : ∀ s ∈ I, h s ≠ 0 := fun s hs hzero ↦ by
    have := hh_mul s hs
    rw [hzero, zero_mul] at this
    exact hs.2 this.symm
  have heq : ∀ s ∈ I, g_A4_8 a c1 c2 s = K / h s := fun s hs ↦ by
    have hexp : Real.exp (c1 / s) ≠ 0 := Real.exp_ne_zero _
    rw [g_A4_8_def, ← hh_mul s hs]
    dsimp only [K]
    field_simp [hexp, hhne s hs]
  have hF : ∀ s : ℝ, s ≠ 0 →
      HasDerivAt (fun t : ℝ ↦ Real.exp (-c1 / t)) ((c1 / s ^ 2) * Real.exp (-c1 / s)) s :=
    fun s hs0 ↦ by
      have hdiv : HasDerivAt (fun t : ℝ ↦ -c1 / t) (c1 / s ^ 2) s := by
        convert (hasDerivAt_const s (-c1)).fun_div (hasDerivAt_id' s) hs0 using 1
        field_simp [hs0]
        ring
      convert hdiv.exp using 1
      ring
  have hh1 : ∀ s ∈ I, HasDerivAt h (h1 s) s := fun s ⟨hs0, _⟩ ↦ by
    have hprod : HasDerivAt (fun t : ℝ ↦ t * Real.exp (-c1 / t))
        (((s + c1) / s) * Real.exp (-c1 / s)) s := by
      convert (hasDerivAt_id' s).fun_mul (hF s hs0) using 1
      field_simp [hs0]
    have hlin : HasDerivAt (fun t : ℝ ↦ c1 - t) (-1) s := by
      simpa only [zero_sub] using (hasDerivAt_const s c1).fun_sub (hasDerivAt_id' s)
    exact hlin.fun_sub (hprod.const_mul C)
  have hh2 : ∀ s ∈ I, HasDerivAt h1 (h2 s) s := fun s ⟨hs0, _⟩ ↦ by
    have hq : HasDerivAt (fun t : ℝ ↦ (t + c1) / t) (-c1 / s ^ 2) s := by
      convert ((hasDerivAt_id' s).add_const c1).fun_div (hasDerivAt_id' s) hs0 using 1
      field_simp [hs0]
      ring
    have hprod : HasDerivAt (fun t : ℝ ↦ ((t + c1) / t) * Real.exp (-c1 / t))
        ((c1 ^ 2 / s ^ 3) * Real.exp (-c1 / s)) s := by
      convert hq.fun_mul (hF s hs0) using 1
      field_simp [hs0]
      ring
    have hsub := (hasDerivAt_const s (-1 : ℝ)).fun_sub (hprod.const_mul C)
    convert hsub using 1
    dsimp only [h2]
    ring
  rw [isReducedODESolution_iff]
  refine ⟨hIopen, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hexp : ContDiffAt ℝ 2 (fun t : ℝ ↦ Real.exp (c1 / t)) s :=
      (contDiffAt_const.div contDiffAt_id hs.1).exp
    exact (contDiffAt_const.mul hexp).div
      ((hexp.mul (contDiffAt_const.sub contDiffAt_id)).sub
        (((contDiffAt_id.mul contDiffAt_const).mul contDiffAt_const).mul contDiffAt_const)) hs.2
  · rcases deriv_div_of_eq_on hIopen heq hhne hh1 hh2 hs with ⟨hd1, hd2⟩
    rw [ode_A4_8_def, heq s hs, hd1, hd2]
    have hhs : h s ≠ 0 := hhne s hs
    have hs0 : s ≠ 0 := hs.1
    field_simp [hhs]
    dsimp only [h, h1, h2, K, C]
    field_simp [hs0]
    ring

/-- `u_A4_8 a c1 c2` is a `C²` classical solution of the 2D Ricci flow PDE on its open domain. -/
theorem isRicciFlow2DSolution_u_A4_8 (a c1 c2 : ℝ) :
    IsRicciFlow2DSolution
      { p : ℝ × ℝ × ℝ | p.2.1 - a * p.1 ≠ 0 ∧ p.2.2 ≠ 0 ∧
        Real.exp (c1 * (p.2.1 - a * p.1) / p.2.2) * (c1 * p.2.1 - c1 * a * p.1 - p.2.2) -
          c1 ^ 2 * c2 * a * p.2.2 ≠ 0 }
      (u_A4_8 a c1 c2) := by
  have hsol :=
    table3_row8_solution a (table4_A4_8_solution a (isReducedODESolution_g_A4_8 a c1 c2))
  refine isRicciFlow2DSolution_of_set_eq hsol ?_ ?_
  · ext ⟨x, y, t⟩
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hz, hdiv, hden⟩
      have ht : t ≠ 0 := fun ht0 ↦ hdiv (by simp [ht0])
      have harg : c1 / (t / (y - a * x)) = c1 * (y - a * x) / t := by
        field_simp [hz, ht]
      rw [harg] at hden
      refine ⟨hz, ht, fun hzero ↦ hden ?_⟩
      have hf : (Real.exp (c1 * (y - a * x) / t) * (c1 - t / (y - a * x)) -
          t / (y - a * x) * a * c1 ^ 2 * c2) * (y - a * x) =
          Real.exp (c1 * (y - a * x) / t) * (c1 * y - c1 * a * x - t) -
            c1 ^ 2 * c2 * a * t := by
        field_simp [hz]
      have hmul : (Real.exp (c1 * (y - a * x) / t) * (c1 - t / (y - a * x)) -
          t / (y - a * x) * a * c1 ^ 2 * c2) * (y - a * x) = 0 := by
        rw [hf, hzero]
      exact (mul_eq_zero.mp hmul).resolve_right hz
    · rintro ⟨hz, ht, hden⟩
      have harg : c1 / (t / (y - a * x)) = c1 * (y - a * x) / t := by
        field_simp [hz, ht]
      refine ⟨hz, div_ne_zero ht hz, ?_⟩
      rw [harg]
      intro hzero
      apply hden
      have hf : (Real.exp (c1 * (y - a * x) / t) * (c1 - t / (y - a * x)) -
          t / (y - a * x) * a * c1 ^ 2 * c2) * (y - a * x) =
          Real.exp (c1 * (y - a * x) / t) * (c1 * y - c1 * a * x - t) -
            c1 ^ 2 * c2 * a * t := by
        field_simp [hz]
      rw [← hf, hzero, zero_mul]
  · intro ⟨x, y, t⟩ ⟨hz, ht, hden⟩
    have harg : c1 / (t / (y - a * x)) = c1 * (y - a * x) / t := by
      field_simp [hz, ht]
    dsimp only
    rw [g_A4_8_def, u_A4_8_def, harg]
    have hden' : Real.exp (c1 * (y - a * x) / t) * (c1 - t / (y - a * x)) -
        t / (y - a * x) * a * c1 ^ 2 * c2 ≠ 0 := by
      intro hzero
      apply hden
      have hf : (Real.exp (c1 * (y - a * x) / t) * (c1 - t / (y - a * x)) -
          t / (y - a * x) * a * c1 ^ 2 * c2) * (y - a * x) =
          Real.exp (c1 * (y - a * x) / t) * (c1 * y - c1 * a * x - t) -
            c1 ^ 2 * c2 * a * t := by
        field_simp [hz]
      rw [← hf, hzero, zero_mul]
    field_simp [hz, hden, hden']

/-! ### Row 9: `A^1_9`, `A^2_9` -/

/-- Reduced ODE solution for `A^1_9`. -/
noncomputable def g_A1_9 (a c1 c2 s : ℝ) : ℝ :=
  (c1 * Real.exp (c1 * (s + c2))) / (1 - a * Real.exp (c1 * (s + c2)))

theorem g_A1_9_def (a c1 c2 s : ℝ) :
    g_A1_9 a c1 c2 s =
      (c1 * Real.exp (c1 * (s + c2))) / (1 - a * Real.exp (c1 * (s + c2))) := by rfl

/-- Exact 2D Ricci flow invariant solution for `A^1_9`. -/
noncomputable def u_A1_9 (a c1 c2 x y t : ℝ) : ℝ :=
  (c1 * Real.exp (c1 * (t - x - y / a + c2))) /
    (1 - a * Real.exp (c1 * (t - x - y / a + c2)))

theorem u_A1_9_def (a c1 c2 x y t : ℝ) :
    u_A1_9 a c1 c2 x y t =
      (c1 * Real.exp (c1 * (t - x - y / a + c2))) /
        (1 - a * Real.exp (c1 * (t - x - y / a + c2))) := by rfl

/-- `g_A1_9 a c1 c2` is a `C²` solution of `ode_A1_9 a` on its open domain. -/
theorem isReducedODESolution_g_A1_9 (a c1 c2 : ℝ) :
    IsReducedODESolution (ode_A1_9 a)
      { s : ℝ | 1 - a * Real.exp (c1 * (s + c2)) ≠ 0 } (g_A1_9 a c1 c2) :=
  isReducedODESolution_logisticExp 1 1 (-a) c1 c2 (by ext s; simp [sub_eq_add_neg])
    (fun s ↦ by simp only [g_A1_9_def, logisticExp, one_mul, neg_mul, ← sub_eq_add_neg])
    (fun s _ hid ↦ by rw [ode_A1_9_def]; linarith)

/-- `u_A1_9 a c1 c2` is a `C²` classical solution of the 2D Ricci flow PDE for `a ≠ 0`. -/
theorem isRicciFlow2DSolution_u_A1_9 {a : ℝ} (ha : a ≠ 0) (c1 c2 : ℝ) :
    IsRicciFlow2DSolution
      { p : ℝ × ℝ × ℝ | 1 - a * Real.exp (c1 * (p.2.2 - p.1 - p.2.1 / a + c2)) ≠ 0 }
      (u_A1_9 a c1 c2) := by
  have hsol :=
    table3_row9_solution ha (table4_A1_9_solution a (isReducedODESolution_g_A1_9 a c1 c2))
  refine isRicciFlow2DSolution_of_set_eq hsol ?_ ?_
  · ext ⟨x, y, t⟩
    have harg : (t * a - y) / a - x + c2 = t - x - y / a + c2 := by field_simp [ha]; ring
    simp [harg]
  · intro ⟨x, y, t⟩ _
    have harg : (t * a - y) / a - x + c2 = t - x - y / a + c2 := by field_simp [ha]; ring
    dsimp only
    rw [g_A1_9_def, u_A1_9_def, harg]

/-- Reduced ODE solution for `A^2_9`. -/
noncomputable def g_A2_9 (a c1 c2 s : ℝ) : ℝ :=
  (c1 * Real.exp (c1 * (s + c2))) / (1 - a * Real.exp (c1 * (s + c2)))

theorem g_A2_9_def (a c1 c2 s : ℝ) :
    g_A2_9 a c1 c2 s =
      (c1 * Real.exp (c1 * (s + c2))) / (1 - a * Real.exp (c1 * (s + c2))) := by rfl

/-- Exact 2D Ricci flow invariant solution for `A^2_9`. -/
noncomputable def u_A2_9 (a c1 c2 x y t : ℝ) : ℝ :=
  (c1 * Real.exp (c1 * (t - Real.log x - y / a + c2))) /
    (x - a * x * Real.exp (c1 * (t - Real.log x - y / a + c2)))

theorem u_A2_9_def (a c1 c2 x y t : ℝ) :
    u_A2_9 a c1 c2 x y t =
      (c1 * Real.exp (c1 * (t - Real.log x - y / a + c2))) /
        (x - a * x * Real.exp (c1 * (t - Real.log x - y / a + c2))) := by rfl

/-- `g_A2_9 a c1 c2` is a `C²` solution of `ode_A2_9 a` on its open domain. -/
theorem isReducedODESolution_g_A2_9 (a c1 c2 : ℝ) :
    IsReducedODESolution (ode_A2_9 a)
      { s : ℝ | 1 - a * Real.exp (c1 * (s + c2)) ≠ 0 } (g_A2_9 a c1 c2) :=
  isReducedODESolution_logisticExp 1 1 (-a) c1 c2 (by ext s; simp [sub_eq_add_neg])
    (fun s ↦ by simp only [g_A2_9_def, logisticExp, one_mul, neg_mul, ← sub_eq_add_neg])
    (fun s _ hid ↦ by rw [ode_A2_9_def]; linarith)

/-- `u_A2_9 a c1 c2` is a `C²` classical solution of the 2D Ricci flow PDE for `a ≠ 0`. -/
theorem isRicciFlow2DSolution_u_A2_9 {a : ℝ} (ha : a ≠ 0) (c1 c2 : ℝ) :
    IsRicciFlow2DSolution
      { p : ℝ × ℝ × ℝ | 0 < p.1 ∧
        1 - a * Real.exp (c1 * (p.2.2 - Real.log p.1 - p.2.1 / a + c2)) ≠ 0 }
      (u_A2_9 a c1 c2) := by
  have hsol :=
    table3_row9_solution ha (table4_A2_9_solution a (isReducedODESolution_g_A2_9 a c1 c2))
  refine isRicciFlow2DSolution_of_set_eq hsol ?_ ?_
  · ext ⟨x, y, t⟩
    have harg : (t * a - y) / a - Real.log x + c2 = t - Real.log x - y / a + c2 := by
      field_simp [ha]; ring
    simp [harg]
  · intro ⟨x, y, t⟩ ⟨hx, hden⟩
    have harg : (t * a - y) / a - Real.log x + c2 = t - Real.log x - y / a + c2 := by
      field_simp [ha]; ring
    dsimp only
    rw [g_A2_9_def, u_A2_9_def, harg]
    have hden' : x - a * x * Real.exp (c1 * (t - Real.log x - y / a + c2)) ≠ 0 := by
      have hf : x - a * x * Real.exp (c1 * (t - Real.log x - y / a + c2)) =
          x * (1 - a * Real.exp (c1 * (t - Real.log x - y / a + c2))) := by ring
      rw [hf]
      exact mul_ne_zero hx.ne' hden
    field_simp [hx.ne', hden, hden']

end

end Papers.arxiv_1408_0242
