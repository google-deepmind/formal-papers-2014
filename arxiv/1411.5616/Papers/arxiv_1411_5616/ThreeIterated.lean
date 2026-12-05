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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Three-Iterated Fractional Right-Focal Boundary Value Problems

Formalizes Section 3 of Douglas R. Anderson's paper *Positive Green's functions for some
fractional-order boundary value problems* (`arXiv:1411.5616v1`), developing the three-iterated
conformable right-focal Green's function $G(t, s)$ for
$D^\gamma D^\beta D^\alpha x(t) = h(t)$ on $[0, 1]$ with boundary conditions
$x(0) = D^\alpha x(\tau) = D^\beta D^\alpha x(1) = 0$ ($\alpha, \beta, \gamma \in (0, 1]$,
$\tau \in (0, 1)$), its existence and uniqueness theory, positivity under the boundary-distance
condition $\tau > (\alpha / (\alpha + \beta))^{1/\beta}$, and two-sided Green's function bounds
$g(t) G(\tau, s) \le G(t, s) \le G(\tau, s)$ under standard Lean axioms.

## Main declarations

* `threeFocalAuxU`, `threeFocalCauchy`, `threeFocalGreen`:
  the auxiliary kernel $u(t, s)$, Cauchy function $x(t, s)$, and piecewise right-focal Green's
  function $G(t, s)$, with branch-overlap identities, boundary vanishing, and joint continuity on
  $[0, 1]^2$ (`continuousOn_threeFocalGreen`).
* `IsThreeFocalBVPSolution`, `IsThreeFocalGreensFunction`, `threeFocalGreenOp`:
  solution predicate, Green's function predicate, and Green's integral operator, with branch
  expansions, unified closed-interval iterated conformable derivatives, homogeneous triviality,
  solution uniqueness (`isThreeFocalBVPSolution_iff_eqOn_threeFocalGreenOp`), and kernel
  characterization (`isThreeFocalGreensFunction_iff_eqOn`).
* `threeFocalAuxU_one_pos_iff`, `threeFocalGreen_le_at_tau`, `threeFocalGreen_pos_and_le`,
  `threeFocalGreen_one_one_nonpos_of_le`, `threeFocal_nonvacuity_witness`:
  positivity and upper bound $0 < G(t, s) \le G(\tau, s)$ on $(0, 1]^2$, sharpness at $(1, 1)$,
  and a joint non-vacuity witness at $\alpha = \beta = \gamma = \tau = 1/2$.
* `threeFocalBoundAux`, `threeFocalGreen_bounds_Icc`, `threeFocalBoundAux_pos_of_mem_Ioo`:
  two-sided bounds $g(t) G(\tau, s) \le G(t, s) \le G(\tau, s)$ on $[0, 1]^2$ and positivity of
  $g$ on $(0, 1)$.

## Source correspondence

* `main.tex` (`arXiv:1411.5616v1`), Section 3:
  * Eqs. (3.3)–(3.5): `threeFocalAuxU`,
    `threeFocalCauchy`, `threeFocalGreen`, branch consistency and joint continuity lemmas.
  * Theorem 3.1 (Eqs. (3.1)–(3.2), (3.6)–(3.7)):
    `IsThreeFocalBVPSolution`, `IsThreeFocalGreensFunction`, `threeFocalGreenOp`,
    `threeFocalGreenOp_eq_of_mem_Icc_left`, `threeFocalGreenOp_eq_of_mem_Icc_right`,
    `isThreeFocalBVPSolution_threeFocalGreenOp`,
    `isThreeFocalBVPSolution_iff_eqOn_threeFocalGreenOp`,
    `isThreeFocalGreensFunction_threeFocalGreen`, `isThreeFocalGreensFunction_iff_eqOn`.
  * Theorem 3.2 (Eqs. (3.8)–(3.9)): `threeFocalAuxU_one_pos_iff`,
    `threeFocalGreen_le_at_tau`, `threeFocalGreen_pos_and_le`,
    `threeFocalGreen_pos_and_le_of_auxU_pos`, `threeFocalGreen_one_one_nonpos_of_le`.
  * Theorem 3.3 (Eqs. (3.10)–(3.11)): `threeFocalBoundAux`,
    `threeFocalGreen_bounds_Icc`, `threeFocalBoundAux_pos_of_mem_Ioo`.
-/

@[expose] public section

namespace Papers.arxiv_1411_5616

open Filter Set
open scoped Topology

/-! ### 1. Three-Iterated Right-Focal Green's Kernel and Cauchy Function -/

/-- Auxiliary function `u(t, s)` appearing in the three-iterated right-focal Green's function. -/
noncomputable def threeFocalAuxU (α β t s : ℝ) : ℝ :=
  ((α + β) * t ^ α * s ^ β - α * t ^ (α + β)) / (α * β * (α + β))

/-- Definitional unfolding formula for `threeFocalAuxU`. -/
theorem threeFocalAuxU_def (α β t s : ℝ) :
    threeFocalAuxU α β t s =
      ((α + β) * t ^ α * s ^ β - α * t ^ (α + β)) / (α * β * (α + β)) := rfl

/-- Pointwise evaluation formula for `threeFocalAuxU`. -/
@[simp, grind =] theorem threeFocalAuxU_apply (α β t s : ℝ) :
    threeFocalAuxU α β t s =
      ((α + β) * t ^ α * s ^ β - α * t ^ (α + β)) / (α * β * (α + β)) := rfl

/-- Cauchy function `x(t, s)` for the three-iterated conformable operator `D^γ D^β D^α`. -/
noncomputable def threeFocalCauchy (α β t s : ℝ) : ℝ :=
  (α * t ^ α * (t ^ β - s ^ β) + β * s ^ β * (s ^ α - t ^ α)) / (α * β * (α + β))

/-- Definitional unfolding formula for `threeFocalCauchy`. -/
theorem threeFocalCauchy_def (α β t s : ℝ) :
    threeFocalCauchy α β t s =
      (α * t ^ α * (t ^ β - s ^ β) + β * s ^ β * (s ^ α - t ^ α)) / (α * β * (α + β)) := rfl

/-- Pointwise evaluation formula for `threeFocalCauchy`. -/
@[simp, grind =] theorem threeFocalCauchy_apply (α β t s : ℝ) :
    threeFocalCauchy α β t s =
      (α * t ^ α * (t ^ β - s ^ β) + β * s ^ β * (s ^ α - t ^ α)) / (α * β * (α + β)) := rfl

/-- Three-iterated right-focal Green's function `G(t, s)` with focal point `τ`. -/
noncomputable def threeFocalGreen (α β τ t s : ℝ) : ℝ :=
  if s ≤ τ then (if t ≤ s then threeFocalAuxU α β t s else threeFocalCauchy α β 0 s)
  else (if t ≤ s then threeFocalAuxU α β t τ else threeFocalAuxU α β t τ + threeFocalCauchy α β t s)

/-- Definitional unfolding formula for `threeFocalGreen`. -/
theorem threeFocalGreen_def (α β τ t s : ℝ) :
    threeFocalGreen α β τ t s =
      if s ≤ τ then (if t ≤ s then threeFocalAuxU α β t s else threeFocalCauchy α β 0 s)
      else (if t ≤ s then threeFocalAuxU α β t τ
        else threeFocalAuxU α β t τ + threeFocalCauchy α β t s) := rfl

/-- Pointwise evaluation formula for `threeFocalGreen`. -/
theorem threeFocalGreen_apply (α β τ t s : ℝ) :
    threeFocalGreen α β τ t s =
      if s ≤ τ then (if t ≤ s then threeFocalAuxU α β t s else threeFocalCauchy α β 0 s)
      else (if t ≤ s then threeFocalAuxU α β t τ
        else threeFocalAuxU α β t τ + threeFocalCauchy α β t s) := rfl

/-- Vanishing of `threeFocalAuxU α β 0 s` whenever `0 < α` and `0 < β`. -/
theorem threeFocalAuxU_zero_left {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (s : ℝ) :
    threeFocalAuxU α β 0 s = 0 := by
  simp [threeFocalAuxU_apply, Real.zero_rpow hα.ne', Real.zero_rpow (add_pos hα hβ).ne']

/-- Simplified formula for `threeFocalCauchy α β 0 s` when `0 < α`, `0 < β`, and `0 ≤ s`. -/
theorem threeFocalCauchy_zero_left {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs : 0 ≤ s) :
    threeFocalCauchy α β 0 s = s ^ (α + β) / (α * (α + β)) := by
  have hmul : s ^ β * s ^ α = s ^ (α + β) := by
    rw [mul_comm, ← Real.rpow_add' hs (add_pos hα hβ).ne']
  simp only [threeFocalCauchy_apply, Real.zero_rpow hα.ne', Real.zero_rpow hβ.ne',
    mul_zero, zero_mul, sub_zero, zero_add]
  rw [mul_assoc β (s ^ β) (s ^ α), hmul]
  field_simp [hα.ne', hβ.ne', (add_pos hα hβ).ne']

/-- The Cauchy function vanishes along the diagonal `t = s`. -/
theorem threeFocalCauchy_diag (α β s : ℝ) : threeFocalCauchy α β s s = 0 := by
  simp [threeFocalCauchy_apply]

/-- Diagonal consistency `u(s, s) = x(0, s)` for `0 < α`, `0 < β`, and `0 ≤ s`. -/
theorem threeFocalAuxU_diag_eq_cauchy_zero {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs : 0 ≤ s) :
    threeFocalAuxU α β s s = threeFocalCauchy α β 0 s := by
  have hmul : s ^ α * s ^ β = s ^ (α + β) := by
    rw [← Real.rpow_add' hs (add_pos hα hβ).ne']
  rw [threeFocalCauchy_zero_left hα hβ hs, threeFocalAuxU_apply, mul_assoc (α + β), hmul]
  field_simp [hα.ne', hβ.ne', (add_pos hα hβ).ne']
  ring

/-- Consistency identity `u(t, τ) + x(t, τ) = x(0, τ)` for `0 < α`, `0 < β`, `0 ≤ t`, `0 ≤ τ`. -/
theorem threeFocalAuxU_add_cauchy_eq_cauchy_zero {α β t τ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ht : 0 ≤ t) (hτ : 0 ≤ τ) :
    threeFocalAuxU α β t τ + threeFocalCauchy α β t τ = threeFocalCauchy α β 0 τ := by
  have htmul : t ^ α * t ^ β = t ^ (α + β) := (Real.rpow_add' ht (add_pos hα hβ).ne').symm
  have hτmul : τ ^ β * τ ^ α = τ ^ (α + β) := by
    rw [mul_comm, ← Real.rpow_add' hτ (add_pos hα hβ).ne']
  rw [threeFocalAuxU_apply, threeFocalCauchy_apply, threeFocalCauchy_zero_left hα hβ hτ]
  have hden : α * β * (α + β) ≠ 0 := mul_ne_zero (mul_ne_zero hα.ne' hβ.ne') (add_pos hα hβ).ne'
  rw [← add_div, div_eq_div_iff hden (mul_ne_zero hα.ne' (add_pos hα hβ).ne')]
  calc
    (((α + β) * t ^ α * τ ^ β - α * t ^ (α + β)) +
        (α * t ^ α * (t ^ β - τ ^ β) + β * τ ^ β * (τ ^ α - t ^ α))) * (α * (α + β))
      = ((α + β) * t ^ α * τ ^ β - α * t ^ (α + β) +
          (α * (t ^ α * t ^ β) - α * t ^ α * τ ^ β + β * (τ ^ β * τ ^ α) - β * t ^ α * τ ^ β)) *
          (α * (α + β)) := by ring
    _ = (β * τ ^ (α + β)) * (α * (α + β)) := by rw [htmul, hτmul]; ring
    _ = τ ^ (α + β) * (α * β * (α + β)) := by ring

/-- First closed branch of `threeFocalGreen` (`s ∈ Set.Icc 0 τ` and `t ≤ s`). -/
theorem threeFocalGreen_of_mem_Icc_le {α β τ t s : ℝ} (hs : s ∈ Set.Icc 0 τ) (hts : t ≤ s) :
    threeFocalGreen α β τ t s = threeFocalAuxU α β t s := by
  rw [threeFocalGreen_apply]; split_ifs <;> linarith [hs.2]

/-- Second closed branch of `threeFocalGreen` (`s ∈ Set.Icc 0 τ` and `s ≤ t`), including `t = s`. -/
theorem threeFocalGreen_of_mem_Icc_ge {α β τ t s : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hs : s ∈ Set.Icc 0 τ) (hst : s ≤ t) :
    threeFocalGreen α β τ t s = threeFocalCauchy α β 0 s := by
  rw [threeFocalGreen_apply]
  by_cases hts : t ≤ s
  · have heq : t = s := le_antisymm hts hst
    subst heq; simp only [hs.2, le_refl, ↓reduceIte]
    exact threeFocalAuxU_diag_eq_cauchy_zero hα hβ hs.1
  · simp only [hs.2, hts, ↓reduceIte]

/-- Third closed branch of `threeFocalGreen` (`s ∈ Set.Icc τ 1` and `t ≤ s`), including `s = τ`. -/
theorem threeFocalGreen_of_Icc_right_le {α β τ t s : ℝ} (hs : s ∈ Set.Icc τ 1) (hts : t ≤ s) :
    threeFocalGreen α β τ t s = threeFocalAuxU α β t τ := by
  rw [threeFocalGreen_apply]
  by_cases hsτ : s ≤ τ
  · have heq : s = τ := le_antisymm hsτ hs.1
    subst heq; simp only [le_refl, hts, ↓reduceIte]
  · simp only [hsτ, hts, ↓reduceIte]

/-- Fourth closed branch of `threeFocalGreen` (`s ∈ Set.Icc τ 1` and `s ≤ t`), including the
boundaries `s = τ` and `t = s`. -/
theorem threeFocalGreen_of_Icc_right_ge {α β τ t s : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hs : s ∈ Set.Icc τ 1) (hst : s ≤ t) :
    threeFocalGreen α β τ t s = threeFocalAuxU α β t τ + threeFocalCauchy α β t s := by
  rw [threeFocalGreen_apply]
  by_cases hsτ : s ≤ τ <;> by_cases hts : t ≤ s
  · have heq_s : s = τ := le_antisymm hsτ hs.1
    have heq_t : t = s := le_antisymm hts hst
    subst heq_s; subst heq_t
    simp only [le_refl, ↓reduceIte, threeFocalCauchy_diag, add_zero]
  · have heq_s : s = τ := le_antisymm hsτ hs.1
    subst heq_s; simp only [le_refl, hts, ↓reduceIte]
    exact (threeFocalAuxU_add_cauchy_eq_cauchy_zero hα hβ (hτ.trans hst) hτ).symm
  · have heq_t : t = s := le_antisymm hts hst
    subst heq_t; simp only [hsτ, le_refl, ↓reduceIte, threeFocalCauchy_diag, add_zero]
  · simp only [hsτ, hts, ↓reduceIte]

/-- Boundary vanishing `G(0, s) = 0` for `0 < α`, `0 < β`, and `0 ≤ s`. -/
theorem threeFocalGreen_zero_left {α β τ s : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs : 0 ≤ s) :
    threeFocalGreen α β τ 0 s = 0 := by
  rw [threeFocalGreen_apply]
  by_cases hsτ : s ≤ τ
  · simp only [hsτ, hs, ↓reduceIte]; exact threeFocalAuxU_zero_left hα hβ s
  · simp only [hsτ, hs, ↓reduceIte]; exact threeFocalAuxU_zero_left hα hβ τ

/-- Boundary vanishing `G(t, 0) = 0` for `0 < α`, `0 < β`, `0 ≤ τ`, and `0 ≤ t`. -/
theorem threeFocalGreen_zero_right {α β τ t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (ht : 0 ≤ t) : threeFocalGreen α β τ t 0 = 0 := by
  rw [threeFocalGreen_of_mem_Icc_ge hα hβ ⟨le_rfl, hτ⟩ ht,
    threeFocalCauchy_zero_left hα hβ le_rfl, Real.zero_rpow (add_pos hα hβ).ne', zero_div]

private lemma continuousOn_rpow_const_Ici {p : ℝ} (hp : 0 < p) :
    ContinuousOn (fun x : ℝ ↦ x ^ p) (Set.Ici 0) :=
  (continuous_id.rpow_const fun _ ↦ Or.inr hp.le).continuousOn

private lemma continuousOn_rpow_mul {p : ℝ} (hp : 0 < p) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc 0 1)) :
    ContinuousOn (fun s : ℝ ↦ s ^ p * h s) (Set.Icc 0 1) :=
  ((continuousOn_rpow_const_Ici hp).mono Set.Icc_subset_Ici_self).mul hh

/-- Joint continuity of `threeFocalAuxU α β` on `Set.Ici 0 ×ˢ Set.Ici 0` for `0 < α`, `0 < β`. -/
theorem continuousOn_threeFocalAuxU {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ContinuousOn (Function.uncurry (threeFocalAuxU α β)) (Set.Ici 0 ×ˢ Set.Ici 0) := by
  have htα : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ α) (Set.Ici 0 ×ˢ Set.Ici 0) :=
    (continuousOn_rpow_const_Ici hα).comp continuous_fst.continuousOn fun _ hp ↦ hp.1
  have hsβ : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 ^ β) (Set.Ici 0 ×ˢ Set.Ici 0) :=
    (continuousOn_rpow_const_Ici hβ).comp continuous_snd.continuousOn fun _ hp ↦ hp.2
  have htαβ : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ (α + β)) (Set.Ici 0 ×ˢ Set.Ici 0) :=
    (continuousOn_rpow_const_Ici (add_pos hα hβ)).comp continuous_fst.continuousOn
      fun _ hp ↦ hp.1
  exact ((((continuousOn_const (c := α + β)).mul htα).mul hsβ).sub
    ((continuousOn_const (c := α)).mul htαβ)).div_const (α * β * (α + β))

/-- Joint continuity of `threeFocalCauchy α β` on `Set.Ici 0 ×ˢ Set.Ici 0` for `0 < α`, `0 < β`. -/
theorem continuousOn_threeFocalCauchy {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ContinuousOn (Function.uncurry (threeFocalCauchy α β)) (Set.Ici 0 ×ˢ Set.Ici 0) := by
  have htα : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ α) (Set.Ici 0 ×ˢ Set.Ici 0) :=
    (continuousOn_rpow_const_Ici hα).comp continuous_fst.continuousOn fun _ hp ↦ hp.1
  have htβ : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ β) (Set.Ici 0 ×ˢ Set.Ici 0) :=
    (continuousOn_rpow_const_Ici hβ).comp continuous_fst.continuousOn fun _ hp ↦ hp.1
  have hsα : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 ^ α) (Set.Ici 0 ×ˢ Set.Ici 0) :=
    (continuousOn_rpow_const_Ici hα).comp continuous_snd.continuousOn fun _ hp ↦ hp.2
  have hsβ : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 ^ β) (Set.Ici 0 ×ˢ Set.Ici 0) :=
    (continuousOn_rpow_const_Ici hβ).comp continuous_snd.continuousOn fun _ hp ↦ hp.2
  exact ((((continuousOn_const (c := α)).mul htα).mul (htβ.sub hsβ)).add
    (((continuousOn_const (c := β)).mul hsβ).mul (hsα.sub htα))).div_const (α * β * (α + β))

/-- Joint continuity of `threeFocalGreen α β τ` on `Set.Icc 0 1 ×ˢ Set.Icc 0 1`. -/
theorem continuousOn_threeFocalGreen {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hτ : τ ∈ Set.Icc 0 1) :
    ContinuousOn (Function.uncurry (threeFocalGreen α β τ)) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
  let S₁ : Set (ℝ × ℝ) := (Set.Icc 0 1 ×ˢ Set.Icc 0 τ) ∩ {p | p.1 ≤ p.2}
  let S₂ : Set (ℝ × ℝ) := (Set.Icc 0 1 ×ˢ Set.Icc 0 τ) ∩ {p | p.2 ≤ p.1}
  let S₃ : Set (ℝ × ℝ) := (Set.Icc 0 1 ×ˢ Set.Icc τ 1) ∩ {p | p.1 ≤ p.2}
  let S₄ : Set (ℝ × ℝ) := (Set.Icc 0 1 ×ˢ Set.Icc τ 1) ∩ {p | p.2 ≤ p.1}
  have hu : ContinuousOn (Function.uncurry (threeFocalAuxU α β)) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    (continuousOn_threeFocalAuxU hα hβ).mono (Set.prod_mono Set.Icc_subset_Ici_self
      Set.Icc_subset_Ici_self)
  have hx : ContinuousOn (Function.uncurry (threeFocalCauchy α β)) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    (continuousOn_threeFocalCauchy hα hβ).mono (Set.prod_mono Set.Icc_subset_Ici_self
      Set.Icc_subset_Ici_self)
  have hx0 : ContinuousOn (fun p : ℝ × ℝ ↦ threeFocalCauchy α β 0 p.2)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    (continuousOn_threeFocalCauchy hα hβ).comp (continuousOn_const.prodMk continuousOn_snd)
      fun _ hp ↦ ⟨le_rfl, hp.2.1⟩
  have huτ : ContinuousOn (fun p : ℝ × ℝ ↦ threeFocalAuxU α β p.1 τ)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    (continuousOn_threeFocalAuxU hα hβ).comp (continuousOn_fst.prodMk continuousOn_const)
      fun _ hp ↦ ⟨hp.1.1, hτ.1⟩
  have hS₁ : S₁ ⊆ Set.Icc 0 1 ×ˢ Set.Icc 0 1 := fun p hp ↦
    ⟨hp.1.1, hp.1.2.1, hp.1.2.2.trans hτ.2⟩
  have hS₂ : S₂ ⊆ Set.Icc 0 1 ×ˢ Set.Icc 0 1 := fun p hp ↦
    ⟨hp.1.1, hp.1.2.1, hp.1.2.2.trans hτ.2⟩
  have hS₃ : S₃ ⊆ Set.Icc 0 1 ×ˢ Set.Icc 0 1 := fun p hp ↦
    ⟨hp.1.1, hτ.1.trans hp.1.2.1, hp.1.2.2⟩
  have hS₄ : S₄ ⊆ Set.Icc 0 1 ×ˢ Set.Icc 0 1 := fun p hp ↦
    ⟨hp.1.1, hτ.1.trans hp.1.2.1, hp.1.2.2⟩
  have hC₁ : ContinuousOn (Function.uncurry (threeFocalGreen α β τ)) S₁ :=
    (hu.mono hS₁).congr fun _ hp ↦ threeFocalGreen_of_mem_Icc_le hp.1.2 hp.2
  have hC₂ : ContinuousOn (Function.uncurry (threeFocalGreen α β τ)) S₂ :=
    (hx0.mono hS₂).congr fun _ hp ↦ threeFocalGreen_of_mem_Icc_ge hα hβ hp.1.2 hp.2
  have hC₃ : ContinuousOn (Function.uncurry (threeFocalGreen α β τ)) S₃ :=
    (huτ.mono hS₃).congr fun _ hp ↦ threeFocalGreen_of_Icc_right_le hp.1.2 hp.2
  have hC₄ : ContinuousOn (Function.uncurry (threeFocalGreen α β τ)) S₄ :=
    ((huτ.add hx).mono hS₄).congr fun _ hp ↦
      threeFocalGreen_of_Icc_right_ge hα hβ hτ.1 hp.1.2 hp.2
  have hS₁_c : IsClosed S₁ := (isClosed_Icc.prod isClosed_Icc).inter (isClosed_le continuous_fst
    continuous_snd)
  have hS₂_c : IsClosed S₂ := (isClosed_Icc.prod isClosed_Icc).inter (isClosed_le continuous_snd
    continuous_fst)
  have hS₃_c : IsClosed S₃ := (isClosed_Icc.prod isClosed_Icc).inter (isClosed_le continuous_fst
    continuous_snd)
  have hS₄_c : IsClosed S₄ := (isClosed_Icc.prod isClosed_Icc).inter (isClosed_le continuous_snd
    continuous_fst)
  have hcov : S₁ ∪ S₂ ∪ (S₃ ∪ S₄) = Set.Icc 0 1 ×ˢ Set.Icc 0 1 := by
    ext p
    simp only [S₁, S₂, S₃, S₄, Set.mem_union, Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc,
      Set.mem_ofPred_eq]
    refine ⟨?_, fun ⟨hp1, hp2⟩ ↦ ?_⟩
    · rintro ((⟨⟨hp1, hp2⟩, _⟩ | ⟨⟨hp1, hp2⟩, _⟩) | (⟨⟨hp1, hp2⟩, _⟩ | ⟨⟨hp1, hp2⟩, _⟩)) <;>
        exact ⟨hp1, by linarith [hτ.1, hτ.2, hp2.1, hp2.2], by linarith [hτ.1, hτ.2, hp2.1, hp2.2]⟩
    · rcases le_total p.2 τ with hleτ | hgeτ <;> rcases le_total p.1 p.2 with h12 | h21
      · exact Or.inl (Or.inl ⟨⟨hp1, hp2.1, hleτ⟩, h12⟩)
      · exact Or.inl (Or.inr ⟨⟨hp1, hp2.1, hleτ⟩, h21⟩)
      · exact Or.inr (Or.inl ⟨⟨hp1, hgeτ, hp2.2⟩, h12⟩)
      · exact Or.inr (Or.inr ⟨⟨hp1, hgeτ, hp2.2⟩, h21⟩)
  rw [← hcov]
  exact (hC₁.union_of_isClosed hC₂ hS₁_c hS₂_c).union_of_isClosed
    (hC₃.union_of_isClosed hC₄ hS₃_c hS₄_c) (hS₁_c.union hS₂_c) (hS₃_c.union hS₄_c)

/-- Continuity of `s ↦ threeFocalGreen α β τ t s` on `Set.Icc 0 1` for fixed `t ∈ Set.Icc 0 1`. -/
theorem continuousOn_threeFocalGreen_snd {α β τ t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hτ : τ ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) :
    ContinuousOn (threeFocalGreen α β τ t) (Set.Icc 0 1) :=
  (continuousOn_threeFocalGreen hα hβ hτ).comp (continuousOn_const.prodMk continuousOn_id)
    fun _ hs ↦ ⟨ht, hs⟩

/-! ### 2. Three-Iterated Right-Focal BVP, Integral Operator, and Uniqueness -/

/-- Solution predicate for the linear three-iterated conformable right-focal boundary value problem
`D^γ D^β D^α x(t) = h(t)` on `[0, 1]` with `x(0) = D^α x(τ) = D^β D^α x(1) = 0`. -/
def IsThreeFocalBVPSolution (α β γ τ : ℝ) (h x : ℝ → ℝ) : Prop :=
  ContinuousOn x (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt α x t) ∧
    ContinuousOn (conformableDerivIcc α x) (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt β (conformableDerivIcc α x) t) ∧
    ContinuousOn (conformableDerivIcc β (conformableDerivIcc α x)) (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc 0 1,
      HasConformableDerivIccAt γ (conformableDerivIcc β (conformableDerivIcc α x)) (h t) t) ∧
    x 0 = 0 ∧
    conformableDerivIcc α x τ = 0 ∧
    conformableDerivIcc β (conformableDerivIcc α x) 1 = 0

/-- Definitional characterization of `IsThreeFocalBVPSolution`. -/
theorem isThreeFocalBVPSolution_def (α β γ τ : ℝ) (h x : ℝ → ℝ) :
    IsThreeFocalBVPSolution α β γ τ h x ↔
      ContinuousOn x (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt α x t) ∧
        ContinuousOn (conformableDerivIcc α x) (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt β (conformableDerivIcc α x) t) ∧
        ContinuousOn (conformableDerivIcc β (conformableDerivIcc α x)) (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc 0 1,
          HasConformableDerivIccAt γ (conformableDerivIcc β (conformableDerivIcc α x)) (h t) t) ∧
        x 0 = 0 ∧
        conformableDerivIcc α x τ = 0 ∧
        conformableDerivIcc β (conformableDerivIcc α x) 1 = 0 := Iff.rfl

/-- Equational characterization of `IsThreeFocalBVPSolution` for `grind`. -/
@[grind =] theorem isThreeFocalBVPSolution_iff (α β γ τ : ℝ) (h x : ℝ → ℝ) :
    IsThreeFocalBVPSolution α β γ τ h x ↔
      ContinuousOn x (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt α x t) ∧
        ContinuousOn (conformableDerivIcc α x) (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt β (conformableDerivIcc α x) t) ∧
        ContinuousOn (conformableDerivIcc β (conformableDerivIcc α x)) (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc 0 1,
          HasConformableDerivIccAt γ (conformableDerivIcc β (conformableDerivIcc α x)) (h t) t) ∧
        x 0 = 0 ∧
        conformableDerivIcc α x τ = 0 ∧
        conformableDerivIcc β (conformableDerivIcc α x) 1 = 0 := Iff.rfl

/-- Predicate specifying that `K : ℝ → ℝ → ℝ` is a Green's function on `[0, 1]^2` for the
three-iterated conformable right-focal boundary value problem. -/
def IsThreeFocalGreensFunction (α β γ τ : ℝ) (K : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry K) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
    ∀ h : ℝ → ℝ, ContinuousOn h (Set.Icc 0 1) →
      IsThreeFocalBVPSolution α β γ τ h (fun t ↦ ∫ s in (0 : ℝ)..1, K t s * h s * s ^ (γ - 1))

/-- Definitional characterization of `IsThreeFocalGreensFunction`. -/
theorem isThreeFocalGreensFunction_def (α β γ τ : ℝ) (K : ℝ → ℝ → ℝ) :
    IsThreeFocalGreensFunction α β γ τ K ↔
      ContinuousOn (Function.uncurry K) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
        ∀ h : ℝ → ℝ, ContinuousOn h (Set.Icc 0 1) →
          IsThreeFocalBVPSolution α β γ τ h
            (fun t ↦ ∫ s in (0 : ℝ)..1, K t s * h s * s ^ (γ - 1)) := Iff.rfl

/-- Equational characterization of `IsThreeFocalGreensFunction` for `grind`. -/
@[grind =] theorem isThreeFocalGreensFunction_iff (α β γ τ : ℝ) (K : ℝ → ℝ → ℝ) :
    IsThreeFocalGreensFunction α β γ τ K ↔
      ContinuousOn (Function.uncurry K) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
        ∀ h : ℝ → ℝ, ContinuousOn h (Set.Icc 0 1) →
          IsThreeFocalBVPSolution α β γ τ h
            (fun t ↦ ∫ s in (0 : ℝ)..1, K t s * h s * s ^ (γ - 1)) := Iff.rfl

/-- Weighted integral operator associated with `threeFocalGreen`. -/
noncomputable def threeFocalGreenOp (α β γ τ : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, threeFocalGreen α β τ t s * h s * s ^ (γ - 1)

/-- Definitional unfolding formula for `threeFocalGreenOp`. -/
theorem threeFocalGreenOp_def (α β γ τ : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    threeFocalGreenOp α β γ τ h t =
      ∫ s in (0 : ℝ)..1, threeFocalGreen α β τ t s * h s * s ^ (γ - 1) := rfl

/-- Pointwise evaluation formula for `threeFocalGreenOp`. -/
theorem threeFocalGreenOp_apply (α β γ τ : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    threeFocalGreenOp α β γ τ h t =
      ∫ s in (0 : ℝ)..1, threeFocalGreen α β τ t s * h s * s ^ (γ - 1) := rfl

/-- First branch integral formula for `threeFocalGreenOp` when `t ∈ Set.Icc 0 τ`. -/
theorem threeFocalGreenOp_eq_of_mem_Icc_left {α β γ τ t : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hβ : β ∈ Set.Ioc 0 1) (hγ : γ ∈ Set.Ioc 0 1) (hτ : τ ∈ Set.Ioo 0 1)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) (ht : t ∈ Set.Icc 0 τ) :
    threeFocalGreenOp α β γ τ h t =
      (∫ s in (0 : ℝ)..t, threeFocalCauchy α β 0 s * h s * s ^ (γ - 1)) +
        (∫ s in t..τ, threeFocalAuxU α β t s * h s * s ^ (γ - 1)) +
        (∫ s in τ..1, threeFocalAuxU α β t τ * h s * s ^ (γ - 1)) := by
  have hτ_Icc : τ ∈ Set.Icc 0 1 := Set.Ioo_subset_Icc_self hτ
  have ht_Icc : t ∈ Set.Icc 0 1 := ⟨ht.1, ht.2.trans hτ.2.le⟩
  have hG_cont : ContinuousOn (fun s ↦ threeFocalGreen α β τ t s * h s) (Set.Icc 0 1) :=
    (continuousOn_threeFocalGreen_snd hα.1 hβ.1 hτ_Icc ht_Icc).mul hh
  have hi0t := intervalIntegrable_mul_rpow_sub_one hγ.1 hG_cont
    (left_mem_Icc.mpr zero_le_one) ht_Icc
  have hitτ := intervalIntegrable_mul_rpow_sub_one hγ.1 hG_cont ht_Icc hτ_Icc
  have hiτ1 := intervalIntegrable_mul_rpow_sub_one hγ.1 hG_cont hτ_Icc
    (right_mem_Icc.mpr zero_le_one)
  rw [threeFocalGreenOp_apply, ← intervalIntegral.integral_add_adjacent_intervals (hi0t.trans hitτ)
    hiτ1, ← intervalIntegral.integral_add_adjacent_intervals hi0t hitτ]
  have h1 : (∫ s in (0 : ℝ)..t, threeFocalGreen α β τ t s * h s * s ^ (γ - 1)) =
      ∫ s in (0 : ℝ)..t, threeFocalCauchy α β 0 s * h s * s ^ (γ - 1) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs
      rw [threeFocalGreen_of_mem_Icc_ge hα.1 hβ.1 ⟨hs.1, hs.2.trans ht.2⟩ hs.2]
  have h2 : (∫ s in t..τ, threeFocalGreen α β τ t s * h s * s ^ (γ - 1)) =
      ∫ s in t..τ, threeFocalAuxU α β t s * h s * s ^ (γ - 1) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht.2] at hs
      rw [threeFocalGreen_of_mem_Icc_le ⟨ht.1.trans hs.1, hs.2⟩ hs.1]
  have h3 : (∫ s in τ..1, threeFocalGreen α β τ t s * h s * s ^ (γ - 1)) =
      ∫ s in τ..1, threeFocalAuxU α β t τ * h s * s ^ (γ - 1) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hτ.2.le] at hs
      rw [threeFocalGreen_of_Icc_right_le hs (ht.2.trans hs.1)]
  rw [h1, h2, h3]

/-- Second branch integral formula for `threeFocalGreenOp` when `t ∈ Set.Icc τ 1`. -/
theorem threeFocalGreenOp_eq_of_mem_Icc_right {α β γ τ t : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hβ : β ∈ Set.Ioc 0 1) (hγ : γ ∈ Set.Ioc 0 1) (hτ : τ ∈ Set.Ioo 0 1)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) (ht : t ∈ Set.Icc τ 1) :
    threeFocalGreenOp α β γ τ h t =
      (∫ s in (0 : ℝ)..τ, threeFocalCauchy α β 0 s * h s * s ^ (γ - 1)) +
        (∫ s in τ..t, threeFocalCauchy α β t s * h s * s ^ (γ - 1)) +
        threeFocalAuxU α β t τ * (∫ s in τ..1, h s * s ^ (γ - 1)) := by
  have h01_r : (1 : ℝ) ∈ Set.Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hτ_Icc : τ ∈ Set.Icc 0 1 := Set.Ioo_subset_Icc_self hτ
  have ht_Icc : t ∈ Set.Icc 0 1 := ⟨hτ.1.le.trans ht.1, ht.2⟩
  have hG_cont : ContinuousOn (fun s ↦ threeFocalGreen α β τ t s * h s) (Set.Icc 0 1) :=
    (continuousOn_threeFocalGreen_snd hα.1 hβ.1 hτ_Icc ht_Icc).mul hh
  have hi0τ := intervalIntegrable_mul_rpow_sub_one hγ.1 hG_cont (left_mem_Icc.mpr zero_le_one)
    hτ_Icc
  have hiτt := intervalIntegrable_mul_rpow_sub_one hγ.1 hG_cont hτ_Icc ht_Icc
  have hit1 := intervalIntegrable_mul_rpow_sub_one hγ.1 hG_cont ht_Icc h01_r
  rw [threeFocalGreenOp_apply, ← intervalIntegral.integral_add_adjacent_intervals hi0τ
    (hiτt.trans hit1), ← intervalIntegral.integral_add_adjacent_intervals hiτt hit1]
  have h1 : (∫ s in (0 : ℝ)..τ, threeFocalGreen α β τ t s * h s * s ^ (γ - 1)) =
      ∫ s in (0 : ℝ)..τ, threeFocalCauchy α β 0 s * h s * s ^ (γ - 1) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hτ.1.le] at hs
      rw [threeFocalGreen_of_mem_Icc_ge hα.1 hβ.1 hs (hs.2.trans ht.1)]
  have h2 : (∫ s in τ..t, threeFocalGreen α β τ t s * h s * s ^ (γ - 1)) =
      ∫ s in τ..t, (threeFocalAuxU α β t τ + threeFocalCauchy α β t s) * h s * s ^ (γ - 1) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs
      rw [threeFocalGreen_of_Icc_right_ge hα.1 hβ.1 hτ.1.le ⟨hs.1, hs.2.trans ht.2⟩ hs.2]
  have h3 : (∫ s in t..1, threeFocalGreen α β τ t s * h s * s ^ (γ - 1)) =
      ∫ s in t..1, threeFocalAuxU α β t τ * h s * s ^ (γ - 1) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht.2] at hs
      rw [threeFocalGreen_of_Icc_right_le ⟨ht.1.trans hs.1, hs.2⟩ hs.1]
  have hc_u : ContinuousOn (fun s ↦ threeFocalAuxU α β t τ * h s) (Set.Icc 0 1) :=
    (continuousOn_const (c := threeFocalAuxU α β t τ)).mul hh
  have hc_x : ContinuousOn (fun s ↦ threeFocalCauchy α β t s * h s) (Set.Icc 0 1) :=
    ((continuousOn_threeFocalCauchy hα.1 hβ.1).comp (continuousOn_const.prodMk continuousOn_id)
      (s := Set.Icc 0 1) fun _ hs ↦ ⟨ht_Icc.1, hs.1⟩).mul hh
  have hint_uτ := intervalIntegrable_mul_rpow_sub_one hγ.1 hc_u hτ_Icc ht_Icc
  have hint_ut1 := intervalIntegrable_mul_rpow_sub_one hγ.1 hc_u ht_Icc h01_r
  have hsplit_mid : (∫ s in τ..t,
      (threeFocalAuxU α β t τ + threeFocalCauchy α β t s) * h s * s ^ (γ - 1)) =
      (∫ s in τ..t, threeFocalAuxU α β t τ * h s * s ^ (γ - 1)) +
        (∫ s in τ..t, threeFocalCauchy α β t s * h s * s ^ (γ - 1)) := by
    have hfun : (fun s ↦ (threeFocalAuxU α β t τ + threeFocalCauchy α β t s) * h s * s ^ (γ - 1)) =
        fun s ↦ threeFocalAuxU α β t τ * h s * s ^ (γ - 1) +
          threeFocalCauchy α β t s * h s * s ^ (γ - 1) := by ext s; ring
    rw [hfun, intervalIntegral.integral_add hint_uτ
      (intervalIntegrable_mul_rpow_sub_one hγ.1 hc_x hτ_Icc ht_Icc)]
  have hcomb : (∫ s in τ..t, threeFocalAuxU α β t τ * h s * s ^ (γ - 1)) +
      (∫ s in t..1, threeFocalAuxU α β t τ * h s * s ^ (γ - 1)) =
      threeFocalAuxU α β t τ * (∫ s in τ..1, h s * s ^ (γ - 1)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hint_uτ hint_ut1,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [h1, h2, h3, hsplit_mid]; linarith

private lemma threeFocalAuxU_split {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (t s : ℝ) :
    threeFocalAuxU α β t s =
      t ^ α * (s ^ β / (α * β)) - t ^ (α + β) * (1 / (β * (α + β))) := by
  rw [threeFocalAuxU_apply]; field_simp [hα.ne', hβ.ne', (add_pos hα hβ).ne']

private lemma threeFocalCauchy_split {α β t s : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : 0 ≤ t)
    (hs : 0 ≤ s) :
    threeFocalCauchy α β t s =
      s ^ (α + β) / (α * (α + β)) - t ^ α * (s ^ β / (α * β)) +
        t ^ (α + β) * (1 / (β * (α + β))) := by
  have heq := threeFocalAuxU_add_cauchy_eq_cauchy_zero hα hβ ht hs
  rw [threeFocalCauchy_zero_left hα hβ hs] at heq
  rw [eq_sub_of_add_eq' heq, threeFocalAuxU_split hα hβ t s]; ring

private noncomputable def greenOpUnified (α β γ τ : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / (α * β)) * ((∫ s in (0 : ℝ)..τ, s ^ β * h s * s ^ (γ - 1)) +
      τ ^ β * (∫ s in τ..1, h s * s ^ (γ - 1))) * t ^ α -
    (1 / (β * (α + β))) * (∫ s in (0 : ℝ)..1, h s * s ^ (γ - 1)) * t ^ (α + β) +
    (1 / (α * (α + β))) * (∫ s in (0 : ℝ)..t, s ^ (α + β) * h s * s ^ (γ - 1)) -
    (t ^ α / (α * β)) * (∫ s in (0 : ℝ)..t, s ^ β * h s * s ^ (γ - 1)) +
    (t ^ (α + β) / (β * (α + β))) * (∫ s in (0 : ℝ)..t, h s * s ^ (γ - 1))

private lemma greenOpUnified_eq_threeFocalGreenOp {α β γ τ t : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hβ : β ∈ Set.Ioc 0 1) (hγ : γ ∈ Set.Ioc 0 1) (hτ : τ ∈ Set.Ioo 0 1)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) (ht : t ∈ Set.Icc 0 1) :
    greenOpUnified α β γ τ h t = threeFocalGreenOp α β γ τ h t := by
  have h01_l : (0 : ℝ) ∈ Set.Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have hτ_Icc : τ ∈ Set.Icc 0 1 := Set.Ioo_subset_Icc_self hτ
  have hc_sαβ := continuousOn_rpow_mul (add_pos hα.1 hβ.1) hh
  have hc_sβ := continuousOn_rpow_mul hβ.1 hh
  have hsplit_01 : (∫ s in (0 : ℝ)..1, h s * s ^ (γ - 1)) =
      (∫ s in (0 : ℝ)..τ, h s * s ^ (γ - 1)) + (∫ s in τ..1, h s * s ^ (γ - 1)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mul_rpow_sub_one hγ.1 hh h01_l hτ_Icc)
      (intervalIntegrable_mul_rpow_sub_one hγ.1 hh hτ_Icc (right_mem_Icc.mpr zero_le_one))).symm
  have h_u0τ : (∫ s in (0 : ℝ)..τ, threeFocalAuxU α β t s * h s * s ^ (γ - 1)) =
      (t ^ α / (α * β)) * (∫ s in (0 : ℝ)..τ, s ^ β * h s * s ^ (γ - 1)) -
        (t ^ (α + β) / (β * (α + β))) * (∫ s in (0 : ℝ)..τ, h s * s ^ (γ - 1)) := by
    have hfun : (fun s ↦ threeFocalAuxU α β t s * h s * s ^ (γ - 1)) =
        fun s ↦ (t ^ α / (α * β)) * (s ^ β * h s * s ^ (γ - 1)) -
          (t ^ (α + β) / (β * (α + β))) * (h s * s ^ (γ - 1)) := by
      ext s; rw [threeFocalAuxU_split hα.1 hβ.1 t s]; ring
    rw [hfun, intervalIntegral.integral_sub
        ((intervalIntegrable_mul_rpow_sub_one hγ.1 hc_sβ h01_l hτ_Icc).const_mul _)
        ((intervalIntegrable_mul_rpow_sub_one hγ.1 hh h01_l hτ_Icc).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have h_x0t : (∫ s in (0 : ℝ)..t, threeFocalCauchy α β t s * h s * s ^ (γ - 1)) =
      (1 / (α * (α + β))) * (∫ s in (0 : ℝ)..t, s ^ (α + β) * h s * s ^ (γ - 1)) -
        (t ^ α / (α * β)) * (∫ s in (0 : ℝ)..t, s ^ β * h s * s ^ (γ - 1)) +
        (t ^ (α + β) / (β * (α + β))) * (∫ s in (0 : ℝ)..t, h s * s ^ (γ - 1)) := by
    have hsub : Set.EqOn (fun s ↦ threeFocalCauchy α β t s * h s * s ^ (γ - 1))
        (fun s ↦ (1 / (α * (α + β))) * (s ^ (α + β) * h s * s ^ (γ - 1)) -
          (t ^ α / (α * β)) * (s ^ β * h s * s ^ (γ - 1)) +
          (t ^ (α + β) / (β * (α + β))) * (h s * s ^ (γ - 1))) (Set.uIcc 0 t) := by
      rw [uIcc_of_le ht.1]; intro s hs; dsimp only
      rw [threeFocalCauchy_split hα.1 hβ.1 ht.1 hs.1]; ring
    rw [intervalIntegral.integral_congr hsub,
      intervalIntegral.integral_add
        ((intervalIntegrable_mul_rpow_sub_one hγ.1 hc_sαβ h01_l ht).const_mul _ |>.sub
          ((intervalIntegrable_mul_rpow_sub_one hγ.1 hc_sβ h01_l ht).const_mul _))
        ((intervalIntegrable_mul_rpow_sub_one hγ.1 hh h01_l ht).const_mul _),
      intervalIntegral.integral_sub
        ((intervalIntegrable_mul_rpow_sub_one hγ.1 hc_sαβ h01_l ht).const_mul _)
        ((intervalIntegrable_mul_rpow_sub_one hγ.1 hc_sβ h01_l ht).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hbranch : greenOpUnified α β γ τ h t =
      (∫ s in (0 : ℝ)..τ, threeFocalAuxU α β t s * h s * s ^ (γ - 1)) +
        (∫ s in (0 : ℝ)..t, threeFocalCauchy α β t s * h s * s ^ (γ - 1)) +
        threeFocalAuxU α β t τ * (∫ s in τ..1, h s * s ^ (γ - 1)) := by
    rw [greenOpUnified, hsplit_01, h_u0τ, h_x0t, threeFocalAuxU_split hα.1 hβ.1 t τ]; ring
  rw [hbranch]
  have hc_u : ContinuousOn (fun s ↦ threeFocalAuxU α β t s * h s) (Set.Icc 0 1) :=
    ((continuousOn_threeFocalAuxU hα.1 hβ.1).comp (continuousOn_const.prodMk continuousOn_id)
      (s := Set.Icc 0 1) fun _ hs ↦ ⟨ht.1, hs.1⟩).mul hh
  have hc_x : ContinuousOn (fun s ↦ threeFocalCauchy α β t s * h s) (Set.Icc 0 1) :=
    ((continuousOn_threeFocalCauchy hα.1 hβ.1).comp (continuousOn_const.prodMk continuousOn_id)
      (s := Set.Icc 0 1) fun _ hs ↦ ⟨ht.1, hs.1⟩).mul hh
  have hsum_ux : ∀ a b : ℝ, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 →
      (∫ s in a..b, threeFocalAuxU α β t s * h s * s ^ (γ - 1)) +
        (∫ s in a..b, threeFocalCauchy α β t s * h s * s ^ (γ - 1)) =
        ∫ s in a..b, threeFocalCauchy α β 0 s * h s * s ^ (γ - 1) := fun a b ha hb ↦ by
    rw [← intervalIntegral.integral_add (intervalIntegrable_mul_rpow_sub_one hγ.1 hc_u ha hb)
      (intervalIntegrable_mul_rpow_sub_one hγ.1 hc_x ha hb)]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_nn : 0 ≤ s :=
      (Set.mem_uIcc.mp hs).elim (fun h ↦ ha.1.trans h.1) (fun h ↦ hb.1.trans h.1)
    rw [← add_mul, ← add_mul, threeFocalAuxU_add_cauchy_eq_cauchy_zero hα.1 hβ.1 ht.1 hs_nn]
  by_cases htτ : t ≤ τ
  · rw [threeFocalGreenOp_eq_of_mem_Icc_left hα hβ hγ hτ hh ⟨ht.1, htτ⟩,
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_mul_rpow_sub_one hγ.1 hc_u h01_l ht)
        (intervalIntegrable_mul_rpow_sub_one hγ.1 hc_u ht hτ_Icc)]
    have hτ1 : threeFocalAuxU α β t τ * (∫ s in τ..1, h s * s ^ (γ - 1)) =
        ∫ s in τ..1, threeFocalAuxU α β t τ * h s * s ^ (γ - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [hτ1]; linarith [hsum_ux 0 t h01_l ht]
  · rw [threeFocalGreenOp_eq_of_mem_Icc_right hα hβ hγ hτ hh ⟨le_of_not_ge htτ, ht.2⟩,
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_mul_rpow_sub_one hγ.1 hc_x h01_l hτ_Icc)
        (intervalIntegrable_mul_rpow_sub_one hγ.1 hc_x hτ_Icc ht)]
    linarith [hsum_ux 0 τ h01_l hτ_Icc]

/-- Continuity of `threeFocalGreenOp α β γ τ h` on `Set.Icc 0 1`. -/
theorem continuousOn_threeFocalGreenOp {α β γ τ : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hβ : β ∈ Set.Ioc 0 1) (hγ : γ ∈ Set.Ioc 0 1) (hτ : τ ∈ Set.Ioo 0 1)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) :
    ContinuousOn (threeFocalGreenOp α β γ τ h) (Set.Icc 0 1) := by
  have h01_l : (0 : ℝ) ∈ Set.Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have htα : ContinuousOn (fun t : ℝ ↦ t ^ α) (Set.Icc 0 1) :=
    (continuousOn_rpow_const_Ici hα.1).mono Set.Icc_subset_Ici_self
  have htαβ : ContinuousOn (fun t : ℝ ↦ t ^ (α + β)) (Set.Icc 0 1) :=
    (continuousOn_rpow_const_Ici (add_pos hα.1 hβ.1)).mono Set.Icc_subset_Ici_self
  have hI0 := continuousOn_integral_mul_rpow_left hγ.1
    (continuousOn_rpow_mul (add_pos hα.1 hβ.1) hh) h01_l
  have hI1 := continuousOn_integral_mul_rpow_left hγ.1 (continuousOn_rpow_mul hβ.1 hh) h01_l
  have hI2 := continuousOn_integral_mul_rpow_left hγ.1 hh h01_l
  exact (((((continuousOn_const.mul htα).sub (continuousOn_const.mul htαβ)).add
    (continuousOn_const.mul hI0)).sub ((htα.div_const _).mul hI1)).add
      ((htαβ.div_const _).mul hI2)).congr fun t ht ↦
        (greenOpUnified_eq_threeFocalGreenOp hα hβ hγ hτ hh ht).symm

private noncomputable def greenOpFirstDeriv (β γ τ : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / β) * (∫ s in t..τ, s ^ β * h s * s ^ (γ - 1)) -
    (t ^ β / β) * (∫ s in t..τ, h s * s ^ (γ - 1)) +
    ((τ ^ β - t ^ β) / β) * (∫ s in τ..1, h s * s ^ (γ - 1))

private lemma greenOpFirstDeriv_eq {β γ τ t : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hτ : τ ∈ Set.Icc 0 1) {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) (ht : t ∈ Set.Icc 0 1) :
    greenOpFirstDeriv β γ τ h t =
      (1 / β) * (∫ s in t..τ, (s ^ β - t ^ β) * h s * s ^ (γ - 1)) +
        ((τ ^ β - t ^ β) / β) * (∫ s in τ..1, h s * s ^ (γ - 1)) := by
  have hi1 := intervalIntegrable_mul_rpow_sub_one hγ (continuousOn_rpow_mul hβ hh) ht hτ
  have hi2 := intervalIntegrable_mul_rpow_sub_one hγ hh ht hτ
  have hfun : (fun s ↦ (s ^ β - t ^ β) * h s * s ^ (γ - 1)) =
      fun s ↦ s ^ β * h s * s ^ (γ - 1) - t ^ β * (h s * s ^ (γ - 1)) := by ext s; ring
  rw [hfun, intervalIntegral.integral_sub hi1 (hi2.const_mul _),
    intervalIntegral.integral_const_mul, greenOpFirstDeriv]; ring

private lemma continuousOn_greenOpFirstDeriv {β γ τ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hτ : τ ∈ Set.Icc 0 1) {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) :
    ContinuousOn (greenOpFirstDeriv β γ τ h) (Set.Icc 0 1) := by
  have h1 := continuousOn_integral_mul_rpow_right hγ (continuousOn_rpow_mul hβ hh) hτ
  have h2 := continuousOn_integral_mul_rpow_right hγ hh hτ
  have huβ : ContinuousOn (fun u : ℝ ↦ u ^ β) (Set.Icc 0 1) :=
    (continuousOn_rpow_const_Ici hβ).mono Set.Icc_subset_Ici_self
  exact (((continuousOn_const.mul h1).sub ((huβ.div_const β).mul h2)).add
    (((continuousOn_const.sub huβ).div_const β).mul continuousOn_const))

/-- First-order `[0, 1]`-conformable derivative of `threeFocalGreenOp α β γ τ h` of order `α`
on all of `Set.Icc 0 1`. -/
theorem hasConformableDerivIccAt_threeFocalGreenOp {α β γ τ t : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hβ : β ∈ Set.Ioc 0 1) (hγ : γ ∈ Set.Ioc 0 1) (hτ : τ ∈ Set.Ioo 0 1)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) (ht : t ∈ Set.Icc 0 1) :
    HasConformableDerivIccAt α (threeFocalGreenOp α β γ τ h)
      ((1 / β) * (∫ s in t..τ, (s ^ β - t ^ β) * h s * s ^ (γ - 1)) +
        ((τ ^ β - t ^ β) / β) * (∫ s in τ..1, h s * s ^ (γ - 1))) t := by
  have h01_l : (0 : ℝ) ∈ Set.Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have hτ_Icc : τ ∈ Set.Icc 0 1 := Set.Ioo_subset_Icc_self hτ
  have hc_sαβ := continuousOn_rpow_mul (add_pos hα.1 hβ.1) hh
  have hc_sβ := continuousOn_rpow_mul hβ.1 hh
  have h_Ioc : ∀ u ∈ Set.Ioc 0 1,
      HasConformableDerivIccAt α (greenOpUnified α β γ τ h) (greenOpFirstDeriv β γ τ h u) u := by
    intro u hu
    have hu_Icc : u ∈ Set.Icc 0 1 := Set.Ioc_subset_Icc_self hu
    let C₁ : ℝ := (1 / (α * β)) * ((∫ s in (0 : ℝ)..τ, s ^ β * h s * s ^ (γ - 1)) +
      τ ^ β * (∫ s in τ..1, h s * s ^ (γ - 1)))
    let C₂ : ℝ := (1 / (β * (α + β))) * (∫ s in (0 : ℝ)..1, h s * s ^ (γ - 1))
    have hd_uα : HasDerivWithinAt (fun x : ℝ ↦ x ^ α) (α * u ^ (α - 1)) (Set.Icc 0 1) u :=
      (Real.hasDerivAt_rpow_const (p := α) (Or.inl hu.1.ne')).hasDerivWithinAt
    have hd_uαβ : HasDerivWithinAt (fun x : ℝ ↦ x ^ (α + β))
        ((α + β) * u ^ (α + β - 1)) (Set.Icc 0 1) u :=
      (Real.hasDerivAt_rpow_const (p := α + β) (Or.inl hu.1.ne')).hasDerivWithinAt
    have hd_I0 := hasDerivWithinAt_integral_mul_rpow_left hγ.1 hc_sαβ h01_l hu
    have hd_I1 := hasDerivWithinAt_integral_mul_rpow_left hγ.1 hc_sβ h01_l hu
    have hd_I2 := hasDerivWithinAt_integral_mul_rpow_left hγ.1 hh h01_l hu
    have hconf := HasDerivWithinAt.hasConformableDerivIccAt
      (((((hd_uα.const_mul C₁).sub (hd_uαβ.const_mul C₂)).add
        (hd_I0.const_mul (1 / (α * (α + β))))).sub
        ((hd_uα.div_const (α * β)).mul hd_I1)).add
        ((hd_uαβ.div_const (β * (α + β))).mul hd_I2)) α hu
    have hr1 : u ^ (1 - α) * u ^ (α - 1) = 1 := by rw [← Real.rpow_add hu.1]; simp
    have hr2 : u ^ (1 - α) * u ^ (α + β - 1) = u ^ β := by
      rw [← Real.rpow_add hu.1]; congr 1; ring
    have hr3 : u ^ α * u ^ β = u ^ (α + β) := (Real.rpow_add hu.1 α β).symm
    have hsplit_sβ : (∫ s in (0 : ℝ)..τ, s ^ β * h s * s ^ (γ - 1)) -
        (∫ s in (0 : ℝ)..u, s ^ β * h s * s ^ (γ - 1)) =
        ∫ s in u..τ, s ^ β * h s * s ^ (γ - 1) := by
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_mul_rpow_sub_one hγ.1 hc_sβ h01_l hu_Icc)
        (intervalIntegrable_mul_rpow_sub_one hγ.1 hc_sβ hu_Icc hτ_Icc)]
    have hsplit_h : (∫ s in (0 : ℝ)..1, h s * s ^ (γ - 1)) -
        (∫ s in (0 : ℝ)..u, h s * s ^ (γ - 1)) =
        (∫ s in u..τ, h s * s ^ (γ - 1)) + (∫ s in τ..1, h s * s ^ (γ - 1)) := by
      have hi1 := intervalIntegrable_mul_rpow_sub_one hγ.1 hh h01_l hu_Icc
      have hi2 := intervalIntegrable_mul_rpow_sub_one hγ.1 hh hu_Icc hτ_Icc
      have hi3 := intervalIntegrable_mul_rpow_sub_one hγ.1 hh hτ_Icc (right_mem_Icc.mpr zero_le_one)
      linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
        intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
    have hval : u ^ (1 - α) * (C₁ * (α * u ^ (α - 1)) - C₂ * ((α + β) * u ^ (α + β - 1)) +
          1 / (α * (α + β)) * (u ^ (α + β) * h u * u ^ (γ - 1)) -
          (α * u ^ (α - 1) / (α * β) * (∫ s in (0 : ℝ)..u, s ^ β * h s * s ^ (γ - 1)) +
            u ^ α / (α * β) * (u ^ β * h u * u ^ (γ - 1))) +
          ((α + β) * u ^ (α + β - 1) / (β * (α + β)) * (∫ s in (0 : ℝ)..u, h s * s ^ (γ - 1)) +
            u ^ (α + β) / (β * (α + β)) * (h u * u ^ (γ - 1)))) =
        greenOpFirstDeriv β γ τ h u := by
      have hlin : u ^ (1 - α) * (C₁ * (α * u ^ (α - 1)) - C₂ * ((α + β) * u ^ (α + β - 1)) +
            1 / (α * (α + β)) * (u ^ (α + β) * h u * u ^ (γ - 1)) -
            (α * u ^ (α - 1) / (α * β) * (∫ s in (0 : ℝ)..u, s ^ β * h s * s ^ (γ - 1)) +
              u ^ α / (α * β) * (u ^ β * h u * u ^ (γ - 1))) +
            ((α + β) * u ^ (α + β - 1) / (β * (α + β)) *
                (∫ s in (0 : ℝ)..u, h s * s ^ (γ - 1)) +
              u ^ (α + β) / (β * (α + β)) * (h u * u ^ (γ - 1)))) =
          (C₁ * α - α / (α * β) * (∫ s in (0 : ℝ)..u, s ^ β * h s * s ^ (γ - 1))) *
              (u ^ (1 - α) * u ^ (α - 1)) -
            (C₂ * (α + β) - (α + β) / (β * (α + β)) * (∫ s in (0 : ℝ)..u, h s * s ^ (γ - 1))) *
              (u ^ (1 - α) * u ^ (α + β - 1)) +
            u ^ (1 - α) * (h u * u ^ (γ - 1)) *
              (u ^ (α + β) / (α * (α + β)) - (u ^ α * u ^ β) / (α * β) +
                u ^ (α + β) / (β * (α + β))) := by ring
      rw [hlin, hr1, hr2, hr3]
      have hcancel : u ^ (α + β) / (α * (α + β)) - u ^ (α + β) / (α * β) +
          u ^ (α + β) / (β * (α + β)) = 0 := by
        field_simp [hα.1.ne', hβ.1.ne', (add_pos hα.1 hβ.1).ne']; ring
      rw [hcancel, mul_zero, add_zero]
      dsimp only [C₁, C₂, greenOpFirstDeriv]
      have hrew : ((1 / (α * β)) * ((∫ s in (0 : ℝ)..τ, s ^ β * h s * s ^ (γ - 1)) +
              τ ^ β * (∫ s in τ..1, h s * s ^ (γ - 1))) * α -
            α / (α * β) * (∫ s in (0 : ℝ)..u, s ^ β * h s * s ^ (γ - 1))) * 1 -
          ((1 / (β * (α + β))) * (∫ s in (0 : ℝ)..1, h s * s ^ (γ - 1)) * (α + β) -
            (α + β) / (β * (α + β)) * (∫ s in (0 : ℝ)..u, h s * s ^ (γ - 1))) * u ^ β =
        (1 / β) * ((∫ s in (0 : ℝ)..τ, s ^ β * h s * s ^ (γ - 1)) -
            (∫ s in (0 : ℝ)..u, s ^ β * h s * s ^ (γ - 1))) -
          (u ^ β / β) * ((∫ s in (0 : ℝ)..1, h s * s ^ (γ - 1)) -
            (∫ s in (0 : ℝ)..u, h s * s ^ (γ - 1))) +
          (τ ^ β / β) * (∫ s in τ..1, h s * s ^ (γ - 1)) := by
        field_simp [hα.1.ne', hβ.1.ne', (add_pos hα.1 hβ.1).ne']; ring
      rw [hrew, hsplit_sβ, hsplit_h]; ring
    rwa [hval] at hconf
  have h_Icc := hasConformableDerivIccAt_of_Ioc_continuousOn
    (continuousOn_greenOpFirstDeriv hβ.1 hγ.1 hτ_Icc hh) h_Ioc t ht
  rw [← greenOpFirstDeriv_eq hβ.1 hγ.1 hτ_Icc hh ht]
  exact h_Icc.congr_of_eqOn (fun u hu ↦ greenOpUnified_eq_threeFocalGreenOp hα hβ hγ hτ hh hu) ht

/-- Pointwise evaluation formula for `conformableDerivIcc α (threeFocalGreenOp α β γ τ h)` on
`Set.Icc 0 1`. -/
theorem conformableDerivIcc_threeFocalGreenOp {α β γ τ t : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hβ : β ∈ Set.Ioc 0 1) (hγ : γ ∈ Set.Ioc 0 1) (hτ : τ ∈ Set.Ioo 0 1)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) (ht : t ∈ Set.Icc 0 1) :
    conformableDerivIcc α (threeFocalGreenOp α β γ τ h) t =
      (1 / β) * (∫ s in t..τ, (s ^ β - t ^ β) * h s * s ^ (γ - 1)) +
        ((τ ^ β - t ^ β) / β) * (∫ s in τ..1, h s * s ^ (γ - 1)) :=
  (hasConformableDerivIccAt_threeFocalGreenOp hα hβ hγ hτ hh ht).conformableDerivIcc ht

/-- Second-order `[0, 1]`-conformable derivative of `threeFocalGreenOp α β γ τ h` of order `β`
on all of `Set.Icc 0 1`. -/
theorem hasConformableDerivIccAt_conformableDerivIcc_threeFocalGreenOp {α β γ τ t : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1) (hγ : γ ∈ Set.Ioc 0 1) (hτ : τ ∈ Set.Ioo 0 1)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) (ht : t ∈ Set.Icc 0 1) :
    HasConformableDerivIccAt β
      (conformableDerivIcc α (threeFocalGreenOp α β γ τ h))
      (∫ s in (1 : ℝ)..t, h s * s ^ (γ - 1)) t := by
  have h01_r : (1 : ℝ) ∈ Set.Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hτ_Icc : τ ∈ Set.Icc 0 1 := Set.Ioo_subset_Icc_self hτ
  let g₂ : ℝ → ℝ := fun u ↦ ∫ s in (1 : ℝ)..u, h s * s ^ (γ - 1)
  have h_Ioc : ∀ u ∈ Set.Ioc 0 1,
      HasConformableDerivIccAt β (greenOpFirstDeriv β γ τ h) (g₂ u) u := by
    intro u hu
    have hu_Icc : u ∈ Set.Icc 0 1 := Set.Ioc_subset_Icc_self hu
    let K : ℝ := ∫ s in τ..1, h s * s ^ (γ - 1)
    have hd_J1 := hasDerivWithinAt_integral_mul_rpow_right hγ.1
      (continuousOn_rpow_mul hβ.1 hh) hτ_Icc hu
    have hd_J2 := hasDerivWithinAt_integral_mul_rpow_right hγ.1 hh hτ_Icc hu
    have hd_uβ : HasDerivWithinAt (fun x : ℝ ↦ x ^ β) (β * u ^ (β - 1)) (Set.Icc 0 1) u :=
      (Real.hasDerivAt_rpow_const (p := β) (Or.inl hu.1.ne')).hasDerivWithinAt
    have hd_K : HasDerivWithinAt (fun x : ℝ ↦ ((τ ^ β - x ^ β) / β) * K)
        (((-(β * u ^ (β - 1))) / β) * K) (Set.Icc 0 1) u := by
      have h0 := ((((Real.hasDerivAt_rpow_const (p := β) (Or.inl hu.1.ne')).const_sub
        (τ ^ β)).div_const β).mul_const K).hasDerivWithinAt (s := Set.Icc 0 1)
      simpa using h0
    have hconf := HasDerivWithinAt.hasConformableDerivIccAt
      (((hd_J1.const_mul (1 / β)).sub ((hd_uβ.div_const β).mul hd_J2)).add hd_K) β hu
    have hr1 : u ^ (1 - β) * u ^ (β - 1) = 1 := by rw [← Real.rpow_add hu.1]; simp
    have hcomb : (∫ s in u..τ, h s * s ^ (γ - 1)) + K = -(g₂ u) := by
      dsimp only [K, g₂]
      rw [intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_mul_rpow_sub_one hγ.1 hh hu_Icc hτ_Icc)
        (intervalIntegrable_mul_rpow_sub_one hγ.1 hh hτ_Icc h01_r),
        intervalIntegral.integral_symm 1 u]
    have hval : u ^ (1 - β) * ((1 / β) * (-(u ^ β * h u * u ^ (γ - 1))) -
          ((β * u ^ (β - 1) / β) * (∫ s in u..τ, h s * s ^ (γ - 1)) +
            (u ^ β / β) * (-(h u * u ^ (γ - 1)))) +
          (((-(β * u ^ (β - 1))) / β) * K)) = g₂ u := by
      have hlin : u ^ (1 - β) * ((1 / β) * (-(u ^ β * h u * u ^ (γ - 1))) -
            ((β * u ^ (β - 1) / β) * (∫ s in u..τ, h s * s ^ (γ - 1)) +
              (u ^ β / β) * (-(h u * u ^ (γ - 1)))) +
            (((-(β * u ^ (β - 1))) / β) * K)) =
          -(u ^ (1 - β) * u ^ (β - 1)) * ((∫ s in u..τ, h s * s ^ (γ - 1)) + K) := by
        field_simp [hβ.1.ne']; ring
      rw [hlin, hr1, hcomb]; ring
    rwa [hval] at hconf
  have h_Icc := hasConformableDerivIccAt_of_Ioc_continuousOn
    (continuousOn_integral_mul_rpow_left hγ.1 hh h01_r) h_Ioc t ht
  refine h_Icc.congr_of_eqOn (fun u hu ↦ ?_) ht
  rw [conformableDerivIcc_threeFocalGreenOp hα hβ hγ hτ hh hu,
    greenOpFirstDeriv_eq hβ.1 hγ.1 hτ_Icc hh hu]

/-- Pointwise evaluation formula for
`conformableDerivIcc β (conformableDerivIcc α (threeFocalGreenOp α β γ τ h))` on `Set.Icc 0 1`. -/
theorem conformableDerivIcc_conformableDerivIcc_threeFocalGreenOp {α β γ τ t : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1) (hγ : γ ∈ Set.Ioc 0 1) (hτ : τ ∈ Set.Ioo 0 1)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) (ht : t ∈ Set.Icc 0 1) :
    conformableDerivIcc β (conformableDerivIcc α (threeFocalGreenOp α β γ τ h)) t =
      ∫ s in (1 : ℝ)..t, h s * s ^ (γ - 1) :=
  (hasConformableDerivIccAt_conformableDerivIcc_threeFocalGreenOp
    hα hβ hγ hτ hh ht).conformableDerivIcc ht

/-- Third-order `[0, 1]`-conformable derivative of `threeFocalGreenOp α β γ τ h` equals `h t`
on all of `Set.Icc 0 1`. -/
theorem hasConformableDerivIccAt_three_iterated_threeFocalGreenOp {α β γ τ t : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1) (hγ : γ ∈ Set.Ioc 0 1) (hτ : τ ∈ Set.Ioo 0 1)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) (ht : t ∈ Set.Icc 0 1) :
    HasConformableDerivIccAt γ
      (conformableDerivIcc β (conformableDerivIcc α (threeFocalGreenOp α β γ τ h))) (h t) t := by
  have h_int := hasConformableDerivIccAt_integral_mul_rpow_self_left hγ.1 hh
    (right_mem_Icc.mpr zero_le_one) ht
  exact h_int.congr_of_eqOn (fun u hu ↦
    (conformableDerivIcc_conformableDerivIcc_threeFocalGreenOp hα hβ hγ hτ hh hu).symm) ht

/-- Pointwise evaluation formula for the third iterated `[0, 1]`-conformable derivative of
`threeFocalGreenOp α β γ τ h` on `Set.Icc 0 1`. -/
theorem conformableDerivIcc_three_iterated_threeFocalGreenOp {α β γ τ t : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1) (hγ : γ ∈ Set.Ioc 0 1) (hτ : τ ∈ Set.Ioo 0 1)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) (ht : t ∈ Set.Icc 0 1) :
    conformableDerivIcc γ
      (conformableDerivIcc β (conformableDerivIcc α (threeFocalGreenOp α β γ τ h))) t = h t :=
  (hasConformableDerivIccAt_three_iterated_threeFocalGreenOp hα hβ hγ hτ hh ht).conformableDerivIcc
    ht

/-- Pointwise open-interval evaluation of the third iterated `conformableDeriv` of
`threeFocalGreenOp α β γ τ h` on `Set.Ioo 0 1`. -/
theorem conformableDeriv_three_iterated_threeFocalGreenOp {α β γ τ t : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1) (hγ : γ ∈ Set.Ioc 0 1) (hτ : τ ∈ Set.Ioo 0 1)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) (ht : t ∈ Set.Ioo 0 1) :
    conformableDeriv γ
      (conformableDeriv β (conformableDeriv α (threeFocalGreenOp α β γ τ h))) t = h t := by
  have hev2 : conformableDeriv β (conformableDeriv α (threeFocalGreenOp α β γ τ h)) =ᶠ[𝓝 t]
      conformableDerivIcc β (conformableDerivIcc α (threeFocalGreenOp α β γ τ h)) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have hloc : conformableDeriv α (threeFocalGreenOp α β γ τ h) =ᶠ[𝓝 s]
        conformableDerivIcc α (threeFocalGreenOp α β γ τ h) := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
      exact (conformableDerivIcc_eq_conformableDeriv α _ hr).symm
    rw [conformableDeriv_congr_of_eventuallyEq hloc hs.1,
      ← conformableDerivIcc_eq_conformableDeriv β _ hs]
  rw [conformableDeriv_congr_of_eventuallyEq hev2 ht.1,
    ← conformableDerivIcc_eq_conformableDeriv γ _ ht]
  exact conformableDerivIcc_three_iterated_threeFocalGreenOp hα hβ hγ hτ hh
    (Set.Ioo_subset_Icc_self ht)

/-- Boundary condition `threeFocalGreenOp α β γ τ h 0 = 0`. -/
theorem threeFocalGreenOp_zero {α β γ τ : ℝ} (hα : α ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1)
    (h : ℝ → ℝ) : threeFocalGreenOp α β γ τ h 0 = 0 := by
  rw [threeFocalGreenOp_apply]
  have h0 : Set.EqOn (fun s ↦ threeFocalGreen α β τ 0 s * h s * s ^ (γ - 1)) (fun _ ↦ 0)
      (Set.uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro s hs; dsimp only; rw [threeFocalGreen_zero_left hα.1 hβ.1 hs.1, zero_mul, zero_mul]
  rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]

/-- Boundary condition `conformableDerivIcc α (threeFocalGreenOp α β γ τ h) τ = 0`. -/
theorem conformableDerivIcc_threeFocalGreenOp_tau {α β γ τ : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hβ : β ∈ Set.Ioc 0 1) (hγ : γ ∈ Set.Ioc 0 1) (hτ : τ ∈ Set.Ioo 0 1)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) :
    conformableDerivIcc α (threeFocalGreenOp α β γ τ h) τ = 0 := by
  rw [conformableDerivIcc_threeFocalGreenOp hα hβ hγ hτ hh (Set.Ioo_subset_Icc_self hτ),
    intervalIntegral.integral_same, mul_zero, sub_self, zero_div, zero_mul, add_zero]

/-- Boundary condition
`conformableDerivIcc β (conformableDerivIcc α (threeFocalGreenOp α β γ τ h)) 1 = 0`. -/
theorem conformableDerivIcc_two_threeFocalGreenOp_one {α β γ τ : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hβ : β ∈ Set.Ioc 0 1) (hγ : γ ∈ Set.Ioc 0 1) (hτ : τ ∈ Set.Ioo 0 1)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) :
    conformableDerivIcc β (conformableDerivIcc α (threeFocalGreenOp α β γ τ h)) 1 = 0 := by
  rw [conformableDerivIcc_conformableDerivIcc_threeFocalGreenOp hα hβ hγ hτ hh
    (right_mem_Icc.mpr zero_le_one), intervalIntegral.integral_same]

/-- Existence half of the three-iterated right-focal theorem: `threeFocalGreenOp α β γ τ h` solves
the linear three-iterated conformable right-focal boundary value problem. -/
theorem isThreeFocalBVPSolution_threeFocalGreenOp {α β γ τ : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hβ : β ∈ Set.Ioc 0 1) (hγ : γ ∈ Set.Ioc 0 1) (hτ : τ ∈ Set.Ioo 0 1)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) :
    IsThreeFocalBVPSolution α β γ τ h (threeFocalGreenOp α β γ τ h) := by
  have hτ_Icc : τ ∈ Set.Icc 0 1 := Set.Ioo_subset_Icc_self hτ
  refine ⟨continuousOn_threeFocalGreenOp hα hβ hγ hτ hh, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun t ht ↦
      (hasConformableDerivIccAt_threeFocalGreenOp hα hβ hγ hτ hh ht).conformableDiffIccAt
  · refine (continuousOn_greenOpFirstDeriv hβ.1 hγ.1 hτ_Icc hh).congr fun t ht ↦ ?_
    rw [conformableDerivIcc_threeFocalGreenOp hα hβ hγ hτ hh ht,
      greenOpFirstDeriv_eq hβ.1 hγ.1 hτ_Icc hh ht]
  · exact fun t ht ↦
      (hasConformableDerivIccAt_conformableDerivIcc_threeFocalGreenOp
        hα hβ hγ hτ hh ht).conformableDiffIccAt
  · refine (continuousOn_integral_mul_rpow_left hγ.1 hh (right_mem_Icc.mpr zero_le_one)).congr
      fun t ht ↦ conformableDerivIcc_conformableDerivIcc_threeFocalGreenOp hα hβ hγ hτ hh ht
  · exact fun t ht ↦ hasConformableDerivIccAt_three_iterated_threeFocalGreenOp hα hβ hγ hτ hh ht
  · exact threeFocalGreenOp_zero hα hβ h
  · exact conformableDerivIcc_threeFocalGreenOp_tau hα hβ hγ hτ hh
  · exact conformableDerivIcc_two_threeFocalGreenOp_one hα hβ hγ hτ hh

/-- Homogeneous triviality: any solution to the homogeneous three-iterated right-focal problem
vanishes identically on `Set.Icc 0 1`. -/
theorem eqOn_zero_of_isThreeFocalBVPSolution_zero {α β γ τ : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hβ : β ∈ Set.Ioc 0 1) (hγ : γ ∈ Set.Ioc 0 1) (hτ : τ ∈ Set.Ioo 0 1) {x : ℝ → ℝ}
    (hx : IsThreeFocalBVPSolution α β γ τ 0 x) : ∀ t ∈ Set.Icc 0 1, x t = 0 := by
  rcases hx with ⟨hx_cont, hx_diff1, hx1_cont, hx_diff2, hx2_cont, hx_deriv3, hx0, hx1τ, hx21⟩
  have hx_deriv3' : ∀ t ∈ Set.Icc 0 1,
      HasConformableDerivIccAt γ (conformableDerivIcc β (conformableDerivIcc α x)) 0 t :=
    fun t ht ↦ by simpa using hx_deriv3 t ht
  have h2_const : ∀ t ∈ Set.Icc 0 1,
      conformableDerivIcc β (conformableDerivIcc α x) t =
        conformableDerivIcc β (conformableDerivIcc α x) 0 := fun t ht ↦ by
    simpa using eq_add_rpow_div_of_hasConformableDerivIccAt_const hγ.1 hx2_cont
      (fun u hu ↦ hx_deriv3' u (Set.Ioo_subset_Icc_self hu)) t ht
  have h2_zero : ∀ t ∈ Set.Icc 0 1,
      conformableDerivIcc β (conformableDerivIcc α x) t = 0 := fun t ht ↦ by
    have h1 := h2_const 1 (right_mem_Icc.mpr zero_le_one); rw [h2_const t ht]; linarith
  have h1_const : ∀ t ∈ Set.Icc 0 1,
      conformableDerivIcc α x t = conformableDerivIcc α x 0 := fun t ht ↦ by
    have hd : ∀ u ∈ Set.Ioo 0 1, HasConformableDerivIccAt β (conformableDerivIcc α x) 0 u := by
      intro u hu
      have hu_Icc := Set.Ioo_subset_Icc_self hu
      have hd_u := (hx_diff2 u hu_Icc).hasConformableDerivIccAt
      rwa [h2_zero u hu_Icc] at hd_u
    simpa using eq_add_rpow_div_of_hasConformableDerivIccAt_const hβ.1 hx1_cont hd t ht
  have h1_zero : ∀ t ∈ Set.Icc 0 1, conformableDerivIcc α x t = 0 := fun t ht ↦ by
    have hτ_eq := h1_const τ (Set.Ioo_subset_Icc_self hτ); rw [h1_const t ht]; linarith
  intro t ht
  have hd : ∀ u ∈ Set.Ioo 0 1, HasConformableDerivIccAt α x 0 u := fun u hu ↦ by
    have hu_Icc := Set.Ioo_subset_Icc_self hu
    have hd_u := (hx_diff1 u hu_Icc).hasConformableDerivIccAt
    rwa [h1_zero u hu_Icc] at hd_u
  simpa [hx0] using eq_add_rpow_div_of_hasConformableDerivIccAt_const hα.1 hx_cont hd t ht

private lemma isThreeFocalBVPSolution_sub {α β γ τ : ℝ} (hτ : τ ∈ Set.Icc 0 1)
    {h₁ h₂ x₁ x₂ : ℝ → ℝ} (hx₁ : IsThreeFocalBVPSolution α β γ τ h₁ x₁)
    (hx₂ : IsThreeFocalBVPSolution α β γ τ h₂ x₂) :
    IsThreeFocalBVPSolution α β γ τ (fun t ↦ h₁ t - h₂ t) (fun t ↦ x₁ t - x₂ t) := by
  rcases hx₁ with ⟨c1, d1_1, c1_1, d1_2, c1_2, d1_3, bc1_0, bc1_τ, bc1_1⟩
  rcases hx₂ with ⟨c2, d2_1, c2_1, d2_2, c2_2, d2_3, bc2_0, bc2_τ, bc2_1⟩
  have h_eq1 : Set.EqOn (fun t ↦ conformableDerivIcc α x₁ t - conformableDerivIcc α x₂ t)
      (conformableDerivIcc α (fun t ↦ x₁ t - x₂ t)) (Set.Icc 0 1) := fun t ht ↦
    (conformableDerivIcc_sub ht (d1_1 t ht) (d2_1 t ht)).symm
  have h_eq2 : Set.EqOn
      (fun t ↦ conformableDerivIcc β (conformableDerivIcc α x₁) t -
        conformableDerivIcc β (conformableDerivIcc α x₂) t)
      (conformableDerivIcc β (conformableDerivIcc α (fun t ↦ x₁ t - x₂ t))) (Set.Icc 0 1) :=
    fun t ht ↦ by
      rw [conformableDerivIcc_congr_of_eqOn h_eq1.symm ht,
        conformableDerivIcc_sub ht (d1_2 t ht) (d2_2 t ht)]
  refine ⟨c1.sub c2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun t ht ↦
      ((d1_1 t ht).hasConformableDerivIccAt.sub
        (d2_1 t ht).hasConformableDerivIccAt).conformableDiffIccAt
  · exact (c1_1.sub c2_1).congr fun t ht ↦ (h_eq1 ht).symm
  · exact fun t ht ↦ (((d1_2 t ht).hasConformableDerivIccAt.sub
      (d2_2 t ht).hasConformableDerivIccAt).congr_of_eqOn h_eq1 ht).conformableDiffIccAt
  · exact (c1_2.sub c2_2).congr fun t ht ↦ (h_eq2 ht).symm
  · exact fun t ht ↦ ((d1_3 t ht).sub (d2_3 t ht)).congr_of_eqOn h_eq2 ht
  · simp [bc1_0, bc2_0]
  · have hτe := h_eq1 hτ; dsimp only at hτe; rw [← hτe, bc1_τ, bc2_τ, sub_self]
  · have h1e := h_eq2 (right_mem_Icc.mpr zero_le_one); dsimp only at h1e
    rw [← h1e, bc1_1, bc2_1, sub_self]

/-- Complete solution characterization: `x` solves the linear three-iterated right-focal BVP if
and only if `x` agrees with `threeFocalGreenOp α β γ τ h` on `Set.Icc 0 1`. -/
theorem isThreeFocalBVPSolution_iff_eqOn_threeFocalGreenOp {α β γ τ : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hβ : β ∈ Set.Ioc 0 1) (hγ : γ ∈ Set.Ioc 0 1) (hτ : τ ∈ Set.Ioo 0 1)
    {h x : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) :
    IsThreeFocalBVPSolution α β γ τ h x ↔
      Set.EqOn x (threeFocalGreenOp α β γ τ h) (Set.Icc 0 1) := by
  constructor
  · intro hx
    have hdiff := isThreeFocalBVPSolution_sub (Set.Ioo_subset_Icc_self hτ) hx
      (isThreeFocalBVPSolution_threeFocalGreenOp hα hβ hγ hτ hh)
    have hfun : (fun t ↦ h t - h t) = (0 : ℝ → ℝ) := funext fun _ ↦ sub_self _
    rw [hfun] at hdiff
    intro t ht
    exact sub_eq_zero.mp (eqOn_zero_of_isThreeFocalBVPSolution_zero hα hβ hγ hτ hdiff t ht)
  · intro heq
    rcases isThreeFocalBVPSolution_threeFocalGreenOp hα hβ hγ hτ hh with
      ⟨c0, d1, c1, d2, c2, d3, bc0, bcτ, bc1⟩
    have h_eq1 : Set.EqOn (conformableDerivIcc α (threeFocalGreenOp α β γ τ h))
        (conformableDerivIcc α x) (Set.Icc 0 1) := fun t ht ↦
      conformableDerivIcc_congr_of_eqOn heq.symm ht
    have h_eq2 : Set.EqOn
        (conformableDerivIcc β (conformableDerivIcc α (threeFocalGreenOp α β γ τ h)))
        (conformableDerivIcc β (conformableDerivIcc α x)) (Set.Icc 0 1) := fun t ht ↦
      conformableDerivIcc_congr_of_eqOn h_eq1 ht
    refine ⟨c0.congr fun t ht ↦ heq ht, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun t ht ↦ ((d1 t ht).hasConformableDerivIccAt.congr_of_eqOn heq.symm
        ht).conformableDiffIccAt
    · exact c1.congr fun t ht ↦ (h_eq1 ht).symm
    · exact fun t ht ↦ ((d2 t ht).hasConformableDerivIccAt.congr_of_eqOn h_eq1
        ht).conformableDiffIccAt
    · exact c2.congr fun t ht ↦ (h_eq2 ht).symm
    · exact fun t ht ↦ (d3 t ht).congr_of_eqOn h_eq2 ht
    · rw [heq (left_mem_Icc.mpr zero_le_one), bc0]
    · rw [← h_eq1 (Set.Ioo_subset_Icc_self hτ), bcτ]
    · rw [← h_eq2 (right_mem_Icc.mpr zero_le_one), bc1]

/-- `threeFocalGreen α β τ` is a Green's function for the three-iterated conformable right-focal
boundary value problem. -/
theorem isThreeFocalGreensFunction_threeFocalGreen {α β γ τ : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hβ : β ∈ Set.Ioc 0 1) (hγ : γ ∈ Set.Ioc 0 1) (hτ : τ ∈ Set.Ioo 0 1) :
    IsThreeFocalGreensFunction α β γ τ (threeFocalGreen α β τ) :=
  ⟨continuousOn_threeFocalGreen hα.1 hβ.1 (Set.Ioo_subset_Icc_self hτ),
    fun _ hh ↦ isThreeFocalBVPSolution_threeFocalGreenOp hα hβ hγ hτ hh⟩

/-- Uniqueness characterization of the three-iterated right-focal Green's function on `[0, 1]^2`. -/
theorem isThreeFocalGreensFunction_iff_eqOn {α β γ τ : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hβ : β ∈ Set.Ioc 0 1) (hγ : γ ∈ Set.Ioc 0 1) (hτ : τ ∈ Set.Ioo 0 1)
    {K : ℝ → ℝ → ℝ} :
    IsThreeFocalGreensFunction α β γ τ K ↔
      ContinuousOn (Function.uncurry K) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
        ∀ t ∈ Set.Icc 0 1, ∀ s ∈ Set.Icc 0 1, K t s = threeFocalGreen α β τ t s := by
  constructor
  · rintro ⟨hK_cont, hK_sol⟩
    refine ⟨hK_cont, eqOn_of_integral_kernel_eq hγ.1 ?_ ?_ ?_⟩
    · intro t ht
      exact hK_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hs ↦ ⟨ht, hs⟩
    · intro t ht
      exact continuousOn_threeFocalGreen_snd hα.1 hβ.1 (Set.Ioo_subset_Icc_self hτ) ht
    · intro h hh t ht
      exact (isThreeFocalBVPSolution_iff_eqOn_threeFocalGreenOp hα hβ hγ hτ hh).mp (hK_sol h hh) ht
  · rintro ⟨hK_cont, hK_eq⟩
    refine ⟨hK_cont, fun h hh ↦ ?_⟩
    refine (isThreeFocalBVPSolution_iff_eqOn_threeFocalGreenOp hα hβ hγ hτ hh).mpr fun t ht ↦ ?_
    rw [threeFocalGreenOp_apply]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le zero_le_one] at hs
    rw [hK_eq t ht s hs]

/-! ### 3. Positivity and Upper Bound at `τ` -/

private lemma le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b)) (hd : ∀ r ∈ Set.Ioo a b, HasDerivAt f (f' r) r)
    (hnonneg : ∀ r ∈ Set.Ioo a b, 0 ≤ f' r) : f a ≤ f b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hd
    have hmul := mul_nonneg (hslope.symm ▸ hnonneg c hc) (sub_pos.mpr hlt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hmul
    linarith

private lemma le_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b)) (hd : ∀ r ∈ Set.Ioo a b, HasDerivAt f (f' r) r)
    (hnonpos : ∀ r ∈ Set.Ioo a b, f' r ≤ 0) : f b ≤ f a := by
  have h := le_of_hasDerivAt_nonneg (f := fun r ↦ -f r) (f' := fun r ↦ -(f' r)) hab hcont.neg
    (fun r hr ↦ (hd r hr).neg) (fun r hr ↦ neg_nonneg.mpr (hnonpos r hr))
  linarith

private lemma hasDerivAt_threeFocalAuxU_fst {α β r s : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hr : 0 < r) :
    HasDerivAt (fun t ↦ threeFocalAuxU α β t s) (r ^ (α - 1) * (s ^ β - r ^ β) / β) r := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (α + β) * t ^ α * s ^ β)
      ((α + β) * (α * r ^ (α - 1)) * s ^ β) r :=
    (((Real.hasDerivAt_rpow_const (p := α) (Or.inl hr.ne')).const_mul (α + β)).mul_const _)
  have h2 : HasDerivAt (fun t : ℝ ↦ α * t ^ (α + β))
      (α * ((α + β) * r ^ (α + β - 1))) r :=
    (Real.hasDerivAt_rpow_const (p := α + β) (Or.inl hr.ne')).const_mul α
  have hd := (h1.sub h2).div_const (α * β * (α + β))
  have hmul : r ^ (α + β - 1) = r ^ (α - 1) * r ^ β := by
    rw [← Real.rpow_add hr]; congr 1; ring
  have hval : ((α + β) * (α * r ^ (α - 1)) * s ^ β - α * ((α + β) * r ^ (α + β - 1))) /
      (α * β * (α + β)) = r ^ (α - 1) * (s ^ β - r ^ β) / β := by
    rw [hmul]; field_simp [hα.ne', hβ.ne', (add_pos hα hβ).ne']
  rwa [hval] at hd

private lemma hasDerivAt_threeFocalCauchy_fst {α β r s : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hs : 0 ≤ s) (hr : 0 < r) :
    HasDerivAt (fun t ↦ threeFocalCauchy α β t s) (r ^ (α - 1) * (r ^ β - s ^ β) / β) r := by
  have heq : Set.EqOn (fun x ↦ threeFocalCauchy α β 0 s - threeFocalAuxU α β x s)
      (fun x ↦ threeFocalCauchy α β x s) (Set.Ioi 0) := fun x hx ↦ by
    linarith [threeFocalAuxU_add_cauchy_eq_cauchy_zero hα hβ hx.le hs]
  have hd := ((hasDerivAt_const r (threeFocalCauchy α β 0 s)).sub
    (hasDerivAt_threeFocalAuxU_fst hα hβ hr)).congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Set.Ioi 0, Ioi_mem_nhds hr, fun x hx ↦ (heq hx).symm⟩)
  convert hd using 1; ring

private lemma threeFocalAuxU_le_diag {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {t τ : ℝ}
    (ht : 0 ≤ t) (hτ : 0 ≤ τ) : threeFocalAuxU α β t τ ≤ threeFocalAuxU α β τ τ := by
  have hcont : ContinuousOn (fun r ↦ threeFocalAuxU α β r τ) (Set.Ici 0) :=
    (continuousOn_threeFocalAuxU hα hβ).comp (continuousOn_id.prodMk continuousOn_const)
      (s := Set.Ici 0) fun _ hr ↦ ⟨hr, hτ⟩
  rcases le_total t τ with htτ | hτt
  · refine le_of_hasDerivAt_nonneg htτ (hcont.mono fun _ hr ↦ ht.trans hr.1)
      (fun r hr ↦ hasDerivAt_threeFocalAuxU_fst hα hβ (ht.trans_lt hr.1)) fun r hr ↦ ?_
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg (ht.trans hr.1.le) _)
      (sub_nonneg.mpr (Real.rpow_le_rpow (ht.trans hr.1.le) hr.2.le hβ.le))) hβ.le
  · refine le_of_hasDerivAt_nonpos hτt (hcont.mono fun _ hr ↦ hτ.trans hr.1)
      (fun r hr ↦ hasDerivAt_threeFocalAuxU_fst hα hβ (hτ.trans_lt hr.1)) fun r hr ↦ ?_
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (Real.rpow_nonneg (hτ.trans hr.1.le) _)
      (sub_nonpos.mpr (Real.rpow_le_rpow hτ hr.1.le hβ.le))) hβ.le

private lemma threeFocalCauchy_nonneg_of_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {t s : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) : 0 ≤ threeFocalCauchy α β t s := by
  have hcont : ContinuousOn (fun r ↦ threeFocalCauchy α β r s) (Set.Icc s t) :=
    (continuousOn_threeFocalCauchy hα hβ).comp (continuousOn_id.prodMk continuousOn_const)
      (s := Set.Icc s t) fun _ hr ↦ ⟨hs.trans hr.1, hs⟩
  have hle : threeFocalCauchy α β s s ≤ threeFocalCauchy α β t s := by
    refine le_of_hasDerivAt_nonneg hst hcont
      (fun r hr ↦ hasDerivAt_threeFocalCauchy_fst hα hβ hs (hs.trans_lt hr.1)) fun r hr ↦ ?_
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg (hs.trans hr.1.le) _)
      (sub_nonneg.mpr (Real.rpow_le_rpow hs hr.1.le hβ.le))) hβ.le
  rwa [threeFocalCauchy_diag] at hle

private lemma threeFocalAuxU_add_cauchy_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {τ s t : ℝ}
    (hτ : 0 ≤ τ) (hτs : τ ≤ s) (hst : s ≤ t) :
    threeFocalAuxU α β t τ + threeFocalCauchy α β t s ≤ threeFocalAuxU α β s τ := by
  have hs : 0 ≤ s := hτ.trans hτs
  have hcont : ContinuousOn (fun r ↦ threeFocalAuxU α β r τ + threeFocalCauchy α β r s)
      (Set.Icc s t) :=
    ((continuousOn_threeFocalAuxU hα hβ).comp (continuousOn_id.prodMk continuousOn_const)
      (s := Set.Icc s t) fun _ hr ↦ ⟨hs.trans hr.1, hτ⟩).add
      ((continuousOn_threeFocalCauchy hα hβ).comp (continuousOn_id.prodMk continuousOn_const)
        (s := Set.Icc s t) fun _ hr ↦ ⟨hs.trans hr.1, hs⟩)
  have hle : threeFocalAuxU α β t τ + threeFocalCauchy α β t s ≤
      threeFocalAuxU α β s τ + threeFocalCauchy α β s s := by
    refine le_of_hasDerivAt_nonpos (f' := fun r ↦ r ^ (α - 1) * (τ ^ β - s ^ β) / β)
      hst hcont (fun r hr ↦ ?_) fun r hr ↦ ?_
    · have hsum := (hasDerivAt_threeFocalAuxU_fst (s := τ) hα hβ (hs.trans_lt hr.1)).add
        (hasDerivAt_threeFocalCauchy_fst hα hβ hs (hs.trans_lt hr.1))
      convert hsum using 1; ring
    · exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (Real.rpow_nonneg (hs.trans hr.1.le) _)
        (sub_nonpos.mpr (Real.rpow_le_rpow hτ hτs hβ.le))) hβ.le
  rwa [threeFocalCauchy_diag, add_zero] at hle

/-- Boundary-distance equivalence `u(1, τ) > 0 ↔ (α / (α + β)) ^ (1 / β) < τ`. -/
theorem threeFocalAuxU_one_pos_iff {α β τ : ℝ} (hα : α ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1)
    (hτ : τ ∈ Set.Ioo 0 1) :
    0 < threeFocalAuxU α β 1 τ ↔ (α / (α + β)) ^ (1 / β) < τ := by
  have hαβ : 0 < α + β := add_pos hα.1 hβ.1
  have hden : 0 < α * β * (α + β) := mul_pos (mul_pos hα.1 hβ.1) hαβ
  have hu : threeFocalAuxU α β 1 τ = ((α + β) * τ ^ β - α) / (α * β * (α + β)) := by
    simp [threeFocalAuxU_apply, Real.one_rpow]
  rw [hu, div_pos_iff_of_pos_right hden, sub_pos]
  constructor
  · intro hlt
    have hr := Real.rpow_lt_rpow (div_pos hα.1 hαβ).le ((div_lt_iff₀' hαβ).mpr hlt)
      (one_div_pos.mpr hβ.1)
    rwa [← Real.rpow_mul hτ.1.le, mul_one_div_cancel hβ.1.ne', Real.rpow_one] at hr
  · intro hlt
    have hr := Real.rpow_lt_rpow (Real.rpow_nonneg (div_pos hα.1 hαβ).le _) hlt hβ.1
    rw [← Real.rpow_mul (div_pos hα.1 hαβ).le, one_div_mul_cancel hβ.1.ne', Real.rpow_one] at hr
    exact (div_lt_iff₀' hαβ).mp hr

/-- Equivalent nonpositivity characterization `u(1, τ) ≤ 0 ↔ τ ≤ (α / (α + β)) ^ (1 / β)`. -/
theorem threeFocalAuxU_one_nonpos_iff {α β τ : ℝ} (hα : α ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1)
    (hτ : τ ∈ Set.Ioo 0 1) :
    threeFocalAuxU α β 1 τ ≤ 0 ↔ τ ≤ (α / (α + β)) ^ (1 / β) := by
  rw [← not_lt, threeFocalAuxU_one_pos_iff hα hβ hτ, not_lt]

/-- Global upper bound `G(t, s) ≤ G(τ, s)` for all `t, s ∈ Set.Icc 0 1`. -/
theorem threeFocalGreen_le_at_tau {α β τ t s : ℝ} (hα : α ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1)
    (hτ : τ ∈ Set.Ioo 0 1) (ht : t ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc 0 1) :
    threeFocalGreen α β τ t s ≤ threeFocalGreen α β τ τ s := by
  rcases le_total s τ with hsτ | hτs
  · rw [threeFocalGreen_of_mem_Icc_ge hα.1 hβ.1 ⟨hs.1, hsτ⟩ hsτ]
    rcases le_total t s with hts | hst
    · rw [threeFocalGreen_of_mem_Icc_le ⟨hs.1, hsτ⟩ hts,
        ← threeFocalAuxU_diag_eq_cauchy_zero hα.1 hβ.1 hs.1]
      exact threeFocalAuxU_le_diag hα.1 hβ.1 ht.1 hs.1
    · rw [threeFocalGreen_of_mem_Icc_ge hα.1 hβ.1 ⟨hs.1, hsτ⟩ hst]
  · rw [threeFocalGreen_of_Icc_right_le ⟨hτs, hs.2⟩ hτs]
    rcases le_total t s with hts | hst
    · rw [threeFocalGreen_of_Icc_right_le ⟨hτs, hs.2⟩ hts]
      exact threeFocalAuxU_le_diag hα.1 hβ.1 ht.1 hτ.1.le
    · rw [threeFocalGreen_of_Icc_right_ge hα.1 hβ.1 hτ.1.le ⟨hτs, hs.2⟩ hst]
      exact (threeFocalAuxU_add_cauchy_le hα.1 hβ.1 hτ.1.le hτs hst).trans
        (threeFocalAuxU_le_diag hα.1 hβ.1 hs.1 hτ.1.le)

/-- Positivity and upper bound `0 < G(t, s) ≤ G(τ, s)` on `Set.Ioc 0 1 × Set.Ioc 0 1` under
`0 < threeFocalAuxU α β 1 τ`. -/
theorem threeFocalGreen_pos_and_le_of_auxU_pos {α β τ t s : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hβ : β ∈ Set.Ioc 0 1) (hτ : τ ∈ Set.Ioo 0 1) (hu : 0 < threeFocalAuxU α β 1 τ)
    (ht : t ∈ Set.Ioc 0 1) (hs : s ∈ Set.Ioc 0 1) :
    0 < threeFocalGreen α β τ t s ∧ threeFocalGreen α β τ t s ≤ threeFocalGreen α β τ τ s := by
  refine ⟨?_, threeFocalGreen_le_at_tau hα hβ hτ (Set.Ioc_subset_Icc_self ht)
    (Set.Ioc_subset_Icc_self hs)⟩
  have hαβ : 0 < α + β := add_pos hα.1 hβ.1
  have hden : 0 < α * β * (α + β) := mul_pos (mul_pos hα.1 hβ.1) hαβ
  have hauxU_pos : ∀ {x y : ℝ}, 0 < x → x ≤ y → 0 < threeFocalAuxU α β x y := by
    intro x y hx hxy
    rw [threeFocalAuxU_apply, div_pos_iff_of_pos_right hden, sub_pos, Real.rpow_add hx α β]
    have hxα := Real.rpow_pos_of_pos hx α
    have hxyβ : x ^ β ≤ y ^ β := Real.rpow_le_rpow hx.le hxy hβ.1.le
    have h1 : α * (x ^ α * x ^ β) ≤ α * (x ^ α * y ^ β) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxyβ hxα.le) hα.1.le
    have h2 : 0 < β * x ^ α * y ^ β :=
      mul_pos (mul_pos hβ.1 hxα) (Real.rpow_pos_of_pos (hx.trans_le hxy) β)
    linarith
  rcases le_total s τ with hsτ | hτs
  · rcases le_total t s with hts | hst
    · rw [threeFocalGreen_of_mem_Icc_le ⟨hs.1.le, hsτ⟩ hts]; exact hauxU_pos ht.1 hts
    · rw [threeFocalGreen_of_mem_Icc_ge hα.1 hβ.1 ⟨hs.1.le, hsτ⟩ hst,
        threeFocalCauchy_zero_left hα.1 hβ.1 hs.1.le]
      exact div_pos (Real.rpow_pos_of_pos hs.1 (α + β)) (mul_pos hα.1 hαβ)
  · rcases le_total t τ with htτ | hτt
    · rw [threeFocalGreen_of_Icc_right_le ⟨hτs, hs.2⟩ (htτ.trans hτs)]
      exact hauxU_pos ht.1 htτ
    · have hu_min : threeFocalAuxU α β 1 τ ≤ threeFocalAuxU α β t τ := by
        have hcont : ContinuousOn (fun r ↦ threeFocalAuxU α β r τ) (Set.Icc t 1) :=
          (continuousOn_threeFocalAuxU hα.1 hβ.1).comp (continuousOn_id.prodMk continuousOn_const)
            (s := Set.Icc t 1) fun _ hr ↦ ⟨ht.1.le.trans hr.1, hτ.1.le⟩
        refine le_of_hasDerivAt_nonpos ht.2 hcont
          (fun r hr ↦ hasDerivAt_threeFocalAuxU_fst hα.1 hβ.1 (ht.1.trans hr.1)) fun r hr ↦ ?_
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
          (Real.rpow_nonneg (ht.1.trans hr.1).le _)
          (sub_nonpos.mpr (Real.rpow_le_rpow hτ.1.le (hτt.trans hr.1.le) hβ.1.le))) hβ.1.le
      rcases le_total t s with hts | hst
      · rw [threeFocalGreen_of_Icc_right_le ⟨hτs, hs.2⟩ hts]; exact hu.trans_le hu_min
      · rw [threeFocalGreen_of_Icc_right_ge hα.1 hβ.1 hτ.1.le ⟨hτs, hs.2⟩ hst]
        linarith [threeFocalCauchy_nonneg_of_le hα.1 hβ.1 hs.1.le hst]

/-- Positivity and upper bound `0 < G(t, s) ≤ G(τ, s)` on `Set.Ioc 0 1 × Set.Ioc 0 1` under
the boundary-distance condition `(α / (α + β)) ^ (1 / β) < τ`. -/
theorem threeFocalGreen_pos_and_le {α β τ t s : ℝ} (hα : α ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1)
    (hτ : τ ∈ Set.Ioo 0 1) (hbd : (α / (α + β)) ^ (1 / β) < τ) (ht : t ∈ Set.Ioc 0 1)
    (hs : s ∈ Set.Ioc 0 1) :
    0 < threeFocalGreen α β τ t s ∧ threeFocalGreen α β τ t s ≤ threeFocalGreen α β τ τ s :=
  threeFocalGreen_pos_and_le_of_auxU_pos hα hβ hτ
    ((threeFocalAuxU_one_pos_iff hα hβ hτ).mpr hbd) ht hs

/-- Converse sharpness at `(1, 1) ∈ (0, 1]^2`: whenever `τ ≤ (α / (α + β)) ^ (1 / β)`,
`G(1, 1) ≤ 0`. -/
theorem threeFocalGreen_one_one_nonpos_of_le {α β τ : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hβ : β ∈ Set.Ioc 0 1) (hτ : τ ∈ Set.Ioo 0 1) (hle : τ ≤ (α / (α + β)) ^ (1 / β)) :
    threeFocalGreen α β τ 1 1 ≤ 0 := by
  rw [threeFocalGreen_of_Icc_right_le ⟨hτ.2.le, le_rfl⟩ le_rfl]
  exact (threeFocalAuxU_one_nonpos_iff hα hβ hτ).mpr hle

/-- At `(1, τ)`, `G(1, τ) = x(0, τ) > 0` holds unconditionally, so `(1, 1)` rather than `(1, τ)`
witnesses sharpness of the boundary-distance condition on `(0, 1]^2`. -/
theorem threeFocalGreen_one_tau_pos {α β τ : ℝ} (hα : α ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1)
    (hτ : τ ∈ Set.Ioo 0 1) : 0 < threeFocalGreen α β τ 1 τ := by
  rw [threeFocalGreen_of_mem_Icc_ge hα.1 hβ.1 ⟨hτ.1.le, le_rfl⟩ hτ.2.le,
    threeFocalCauchy_zero_left hα.1 hβ.1 hτ.1.le]
  exact div_pos (Real.rpow_pos_of_pos hτ.1 (α + β)) (mul_pos hα.1 (add_pos hα.1 hβ.1))

/-! ### 4. Two-Sided Green's Function Bounds -/

/-- Lower-bound weight function `g(t)` for the three-iterated right-focal Green's function. -/
noncomputable def threeFocalBoundAux (α β τ t : ℝ) : ℝ :=
  min ((t ^ α / (β * τ ^ (α + β))) * ((α + β) * τ ^ β - α * t ^ β)) ((1 - t) / (1 - τ))

/-- Definitional unfolding formula for `threeFocalBoundAux`. -/
theorem threeFocalBoundAux_def (α β τ t : ℝ) :
    threeFocalBoundAux α β τ t =
      min ((t ^ α / (β * τ ^ (α + β))) * ((α + β) * τ ^ β - α * t ^ β)) ((1 - t) / (1 - τ)) :=
  rfl

/-- Pointwise evaluation formula for `threeFocalBoundAux`. -/
@[simp, grind =] theorem threeFocalBoundAux_apply (α β τ t : ℝ) :
    threeFocalBoundAux α β τ t =
      min ((t ^ α / (β * τ ^ (α + β))) * ((α + β) * τ ^ β - α * t ^ β)) ((1 - t) / (1 - τ)) :=
  rfl

private lemma threeFocalBound_ratio_mul_diag {α β τ t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hτ : 0 < τ) (ht : 0 ≤ t) :
    ((t ^ α / (β * τ ^ (α + β))) * ((α + β) * τ ^ β - α * t ^ β)) * threeFocalAuxU α β τ τ =
      threeFocalAuxU α β t τ := by
  rw [threeFocalAuxU_diag_eq_cauchy_zero hα hβ hτ.le, threeFocalCauchy_zero_left hα hβ hτ.le,
    threeFocalAuxU_apply]
  have hτ_ne : τ ^ (α + β) ≠ 0 := (Real.rpow_pos_of_pos hτ (α + β)).ne'
  have htmul : t ^ α * t ^ β = t ^ (α + β) := (Real.rpow_add' ht (add_pos hα hβ).ne').symm
  field_simp [hα.ne', hβ.ne', (add_pos hα hβ).ne', hτ_ne]
  rw [← htmul]; ring

private lemma threeFocalBound_ratio_le_one {α β τ t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hτ : τ ∈ Set.Ioo 0 1) (ht : 0 ≤ t) : threeFocalBoundAux α β τ t ≤ 1 := by
  have huττ : 0 < threeFocalAuxU α β τ τ := by
    rw [threeFocalAuxU_diag_eq_cauchy_zero hα hβ hτ.1.le, threeFocalCauchy_zero_left hα hβ hτ.1.le]
    exact div_pos (Real.rpow_pos_of_pos hτ.1 (α + β)) (mul_pos hα (add_pos hα hβ))
  have hle : ((t ^ α / (β * τ ^ (α + β))) * ((α + β) * τ ^ β - α * t ^ β)) *
      threeFocalAuxU α β τ τ ≤ 1 * threeFocalAuxU α β τ τ := by
    rw [threeFocalBound_ratio_mul_diag hα hβ hτ.1 ht, one_mul]
    exact threeFocalAuxU_le_diag hα hβ ht hτ.1.le
  exact (min_le_left _ _).trans (le_of_mul_le_mul_right hle huττ)

private lemma threeFocalBound_left_le {α β τ t s : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hτ : 0 < τ) (ht : 0 ≤ t) (hts : t ≤ s) (hsτ : s ≤ τ) :
    threeFocalBoundAux α β τ t * threeFocalCauchy α β 0 s ≤ threeFocalAuxU α β t s := by
  have hαβ : 0 < α + β := add_pos hα hβ
  have hs : 0 ≤ s := ht.trans hts
  have hg_le : threeFocalBoundAux α β τ t ≤
      (t ^ α / (β * τ ^ (α + β))) * ((α + β) * τ ^ β - α * t ^ β) := min_le_left _ _
  by_cases ht0 : t = 0
  · subst ht0
    rw [threeFocalAuxU_zero_left hα hβ, threeFocalCauchy_zero_left hα hβ hs]
    have hg0 : threeFocalBoundAux α β τ 0 ≤ 0 := by
      refine hg_le.trans ?_; simp [Real.zero_rpow hα.ne']
    exact mul_nonpos_of_nonpos_of_nonneg hg0
      (div_nonneg (Real.rpow_nonneg hs _) (mul_pos hα hαβ).le)
  · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hs_pos : 0 < s := ht_pos.trans_le hts
    let ψ : ℝ → ℝ := fun r ↦ (t ^ α / β) * ((α + β) * r ^ (-α) - α * t ^ β * r ^ (-α - β))
    have hψτ : ψ τ = (t ^ α / (β * τ ^ (α + β))) * ((α + β) * τ ^ β - α * t ^ β) := by
      have h1 : τ ^ (-α) = τ ^ β * (τ ^ (α + β))⁻¹ := by
        rw [← Real.rpow_neg hτ.le, ← Real.rpow_add hτ]; congr 1; ring
      have h2 : τ ^ (-α - β) = (τ ^ (α + β))⁻¹ := by
        rw [← Real.rpow_neg hτ.le]; congr 1; ring
      dsimp only [ψ]; rw [h1, h2]; ring
    have hψs_eq : ψ s * threeFocalCauchy α β 0 s = threeFocalAuxU α β t s := by
      dsimp only [ψ]
      rw [threeFocalCauchy_zero_left hα hβ hs, threeFocalAuxU_apply]
      have h1 : s ^ (-α) * s ^ (α + β) = s ^ β := by
        rw [← Real.rpow_add hs_pos]; congr 1; ring
      have h2 : s ^ (-α - β) * s ^ (α + β) = 1 := by
        rw [← Real.rpow_add hs_pos, show (-α - β) + (α + β) = 0 by ring, Real.rpow_zero]
      have h3 : t ^ α * t ^ β = t ^ (α + β) := (Real.rpow_add ht_pos α β).symm
      have hmul : ((t ^ α / β) * ((α + β) * s ^ (-α) - α * t ^ β * s ^ (-α - β))) *
          (s ^ (α + β) / (α * (α + β))) =
          ((α + β) * t ^ α * (s ^ (-α) * s ^ (α + β)) -
            α * (t ^ α * t ^ β) * (s ^ (-α - β) * s ^ (α + β))) / (α * β * (α + β)) := by
        field_simp [hα.ne', hβ.ne', hαβ.ne']
      rw [hmul, h1, h2, h3, mul_one]
    have hψ_cont : ContinuousOn ψ (Set.Icc s τ) :=
      continuousOn_const.mul ((continuousOn_const.mul (continuousOn_id.rpow_const
        (s := Set.Icc s τ) fun _ hr ↦ Or.inl (hs_pos.trans_le hr.1).ne')).sub
        (continuousOn_const.mul (continuousOn_id.rpow_const (s := Set.Icc s τ)
          fun _ hr ↦ Or.inl (hs_pos.trans_le hr.1).ne')))
    have hψ_le : ψ τ ≤ ψ s := by
      refine le_of_hasDerivAt_nonpos
        (f' := fun r ↦ (t ^ α / β) * ((α + β) * (-α * r ^ (-α - 1)) -
          α * t ^ β * ((-α - β) * r ^ (-α - β - 1)))) hsτ hψ_cont (fun r hr ↦ ?_) fun r hr ↦ ?_
      · have hr_pos : 0 < r := hs_pos.trans hr.1
        exact (((Real.hasDerivAt_rpow_const (p := -α) (Or.inl hr_pos.ne')).const_mul (α + β)).sub
          ((Real.hasDerivAt_rpow_const (p := -α - β) (Or.inl hr_pos.ne')).const_mul
            (α * t ^ β))).const_mul (t ^ α / β)
      · have hr_pos : 0 < r := hs_pos.trans hr.1
        have hpow_r : r ^ (-α - 1) = r ^ (-α - β - 1) * r ^ β := by
          rw [← Real.rpow_add hr_pos]; congr 1; ring
        have hder_eq : (t ^ α / β) * ((α + β) * (-α * r ^ (-α - 1)) -
              α * t ^ β * ((-α - β) * r ^ (-α - β - 1))) =
            (t ^ α * α * (α + β) * r ^ (-α - β - 1) / β) * (t ^ β - r ^ β) := by
          rw [hpow_r]; ring
        rw [hder_eq]
        exact mul_nonpos_of_nonneg_of_nonpos
          (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg ht_pos.le _) hα.le)
            hαβ.le) (Real.rpow_nonneg hr_pos.le _)) hβ.le)
          (sub_nonpos.mpr (Real.rpow_le_rpow ht_pos.le (hts.trans hr.1.le) hβ.le))
    have hx0_nn : 0 ≤ threeFocalCauchy α β 0 s := by
      rw [threeFocalCauchy_zero_left hα hβ hs]
      exact div_nonneg (Real.rpow_nonneg hs _) (mul_pos hα hαβ).le
    have hstep := mul_le_mul_of_nonneg_right (hg_le.trans (hψτ ▸ hψ_le)) hx0_nn
    rwa [hψs_eq] at hstep

/-- Two-sided Green's function bounds `g(t) * G(τ, s) ≤ G(t, s) ≤ G(τ, s)` for all
`t, s ∈ Set.Icc 0 1`. -/
theorem threeFocalGreen_bounds_Icc {α β τ t s : ℝ} (hα : α ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1)
    (hτ : τ ∈ Set.Ioo 0 1) (ht : t ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc 0 1) :
    threeFocalBoundAux α β τ t * threeFocalGreen α β τ τ s ≤ threeFocalGreen α β τ t s ∧
      threeFocalGreen α β τ t s ≤ threeFocalGreen α β τ τ s := by
  refine ⟨?_, threeFocalGreen_le_at_tau hα hβ hτ ht hs⟩
  have hαβ : 0 < α + β := add_pos hα.1 hβ.1
  rcases le_total s τ with hsτ | hτs
  · rw [threeFocalGreen_of_mem_Icc_ge hα.1 hβ.1 ⟨hs.1, hsτ⟩ hsτ]
    rcases le_total t s with hts | hst
    · rw [threeFocalGreen_of_mem_Icc_le ⟨hs.1, hsτ⟩ hts]
      exact threeFocalBound_left_le hα.1 hβ.1 hτ.1 ht.1 hts hsτ
    · rw [threeFocalGreen_of_mem_Icc_ge hα.1 hβ.1 ⟨hs.1, hsτ⟩ hst]
      have hx0_nn : 0 ≤ threeFocalCauchy α β 0 s := by
        rw [threeFocalCauchy_zero_left hα.1 hβ.1 hs.1]
        exact div_nonneg (Real.rpow_nonneg hs.1 _) (mul_pos hα.1 hαβ).le
      simpa using mul_le_mul_of_nonneg_right (threeFocalBound_ratio_le_one hα.1 hβ.1 hτ ht.1)
        hx0_nn
  · rw [threeFocalGreen_of_Icc_right_le ⟨hτs, hs.2⟩ hτs]
    have huττ_nn : 0 ≤ threeFocalAuxU α β τ τ := by
      rw [threeFocalAuxU_diag_eq_cauchy_zero hα.1 hβ.1 hτ.1.le,
        threeFocalCauchy_zero_left hα.1 hβ.1 hτ.1.le]
      exact div_nonneg (Real.rpow_nonneg hτ.1.le _) (mul_pos hα.1 hαβ).le
    have hmul_u : threeFocalBoundAux α β τ t * threeFocalAuxU α β τ τ ≤ threeFocalAuxU α β t τ := by
      calc
        threeFocalBoundAux α β τ t * threeFocalAuxU α β τ τ
          ≤ ((t ^ α / (β * τ ^ (α + β))) * ((α + β) * τ ^ β - α * t ^ β)) *
              threeFocalAuxU α β τ τ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) huττ_nn
        _ = threeFocalAuxU α β t τ := threeFocalBound_ratio_mul_diag hα.1 hβ.1 hτ.1 ht.1
    rcases le_total t s with hts | hst
    · rw [threeFocalGreen_of_Icc_right_le ⟨hτs, hs.2⟩ hts]; exact hmul_u
    · rw [threeFocalGreen_of_Icc_right_ge hα.1 hβ.1 hτ.1.le ⟨hτs, hs.2⟩ hst]
      linarith [threeFocalCauchy_nonneg_of_le hα.1 hβ.1 hs.1 hst]

/-- Strict positivity of `threeFocalBoundAux α β τ t` on `Set.Ioo 0 1` under the boundary-distance
condition `(α / (α + β)) ^ (1 / β) < τ`. -/
theorem threeFocalBoundAux_pos_of_mem_Ioo {α β τ t : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hβ : β ∈ Set.Ioc 0 1) (hτ : τ ∈ Set.Ioo 0 1) (hbd : (α / (α + β)) ^ (1 / β) < τ)
    (ht : t ∈ Set.Ioo 0 1) :
    0 < threeFocalBoundAux α β τ t := by
  rw [threeFocalBoundAux_apply, lt_min_iff]
  refine ⟨?_, div_pos (sub_pos.mpr ht.2) (sub_pos.mpr hτ.2)⟩
  have hu : 0 < threeFocalAuxU α β 1 τ := (threeFocalAuxU_one_pos_iff hα hβ hτ).mpr hbd
  have hden : 0 < α * β * (α + β) := mul_pos (mul_pos hα.1 hβ.1) (add_pos hα.1 hβ.1)
  have hnum : 0 < (α + β) * τ ^ β - α := by
    have h1 : threeFocalAuxU α β 1 τ = ((α + β) * τ ^ β - α) / (α * β * (α + β)) := by
      simp [threeFocalAuxU_apply, Real.one_rpow]
    exact (div_pos_iff_of_pos_right hden).mp (h1 ▸ hu)
  have htβ : t ^ β < 1 := by simpa using Real.rpow_lt_rpow ht.1.le ht.2 hβ.1
  have hfac : 0 < (α + β) * τ ^ β - α * t ^ β := by nlinarith [hα.1, htβ, hnum]
  exact mul_pos (div_pos (Real.rpow_pos_of_pos ht.1 α)
    (mul_pos hβ.1 (Real.rpow_pos_of_pos hτ.1 (α + β)))) hfac

/-- Concrete fractional non-vacuity witness (`α = β = γ = τ = 1/2`, `h = 1`) jointly satisfying
the hypotheses and conclusions of the three-iterated right-focal BVP existence, Green's function,
positivity, and two-sided bound theorems. -/
theorem threeFocal_nonvacuity_witness :
    let α : ℝ := 1 / 2
    let β : ℝ := 1 / 2
    let γ : ℝ := 1 / 2
    let τ : ℝ := 1 / 2
    let h : ℝ → ℝ := fun _ ↦ 1
    α ∈ Set.Ioc 0 1 ∧ β ∈ Set.Ioc 0 1 ∧ γ ∈ Set.Ioc 0 1 ∧ τ ∈ Set.Ioo 0 1 ∧
      (α / (α + β)) ^ (1 / β) < τ ∧ ContinuousOn h (Set.Icc 0 1) ∧
      IsThreeFocalGreensFunction α β γ τ (threeFocalGreen α β τ) ∧
      IsThreeFocalBVPSolution α β γ τ h (threeFocalGreenOp α β γ τ h) ∧
      (∀ t ∈ Set.Ioc 0 1, ∀ s ∈ Set.Ioc 0 1,
        0 < threeFocalGreen α β τ t s ∧
          threeFocalGreen α β τ t s ≤ threeFocalGreen α β τ τ s) ∧
      (∀ t ∈ Set.Ioo 0 1, 0 < threeFocalBoundAux α β τ t) := by
  dsimp only
  have hmem : (1 / 2 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  have hτ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hbd : ((1 / 2 : ℝ) / (1 / 2 + 1 / 2)) ^ (1 / (1 / 2 : ℝ)) < 1 / 2 := by norm_num
  have hh : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc 0 1) := continuousOn_const
  refine ⟨hmem, hmem, hmem, hτ, hbd, hh,
    isThreeFocalGreensFunction_threeFocalGreen hmem hmem hmem hτ,
    isThreeFocalBVPSolution_threeFocalGreenOp hmem hmem hmem hτ hh,
    fun t ht s hs ↦ threeFocalGreen_pos_and_le hmem hmem hτ hbd ht hs,
    fun t ht ↦ threeFocalBoundAux_pos_of_mem_Ioo hmem hmem hτ hbd ht⟩

end Papers.arxiv_1411_5616
