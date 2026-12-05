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
public import Papers.arxiv_1408_0242.ODEReductions1

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Section 5 (Table 5, Rows 1–4): Group-Invariant Solutions and Formalization Note 4

Formalizes the first 11 entries (`A^1_1` through `A^2_4`) of Table 5 in Section 5 of
Nadjafikhah–Jafari:
- Each reduced ODE solution `g_A...` is verified to satisfy `IsReducedODESolution` for the
  corresponding Table 4 ODE operator on its natural open domain;
- Each 2D Ricci flow solution `u_A...` is obtained by composing the Table 4 and Table 3 lifting
  theorems (`ODEReductions1` and `SimilarityReductions`) and transferring via local congruence;
- For `A^2_3`, both the general-`a` family `u_A2_3` and the literal `a = 1` Table 5 formula
  `u_A2_3_literal` are proved to solve Eq. (2);
- For `A^1_3`, `A^1_4`, and `A^2_4`, the repaired general-`a` formulas are proved to solve
  Eq. (2), their `a = 1` agreement with the literal Table 5 formulas is verified, and explicit
  counterexamples at `a = 2` (`counterexample_table5_A1_3_paper`,
  `counterexample_table5_A1_4_paper`, `counterexample_table5_A2_4_paper`) disprove the literal
  Table 5 expressions for general `a`.

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_1408_0242

public section

/-! ### Private Calculus, Congruence, and Hyperbolic Helpers -/

private lemma hasDerivAt_of_eq {f g : ℝ → ℝ} {s v w : ℝ}
    (h : HasDerivAt g v s) (hfg : ∀ t, f t = g t) (hvw : v = w) : HasDerivAt f w s := by
  have heq : f = g := funext hfg
  rw [heq, ← hvw]
  exact h

private lemma deriv_of_hasDerivAt {f g : ℝ → ℝ} {s v w : ℝ}
    (h : HasDerivAt g v s) (hfg : ∀ t, f t = g t) (hvw : v = w) : deriv f s = w :=
  (hasDerivAt_of_eq h hfg hvw).deriv

private lemma continuousAt_log_x3 {p : ℝ × ℝ × ℝ} (hx : 0 < p.1) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ Real.log q.1) p :=
  (Real.continuousAt_log hx.ne').comp
    (continuous_fst.continuousAt : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ q.1) p)

private lemma continuousAt_log_y3 {p : ℝ × ℝ × ℝ} (hy : 0 < p.2.1) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ Real.log q.2.1) p := by
  have h : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ q.2.1) p :=
    (continuous_fst.comp continuous_snd).continuousAt
  exact ContinuousAt.comp (g := Real.log) (f := fun q : ℝ × ℝ × ℝ ↦ q.2.1)
    (Real.continuousAt_log hy.ne') h

private lemma ricciFlow2D_of_subset_congr {U U' : Set (ℝ × ℝ × ℝ)} {u v : ℝ → ℝ → ℝ → ℝ}
    (hu : IsRicciFlow2DSolution U' u) (hU : IsOpen U) (hsub : U ⊆ U')
    (huv : ∀ p ∈ U, u p.1 p.2.1 p.2.2 = v p.1 p.2.1 p.2.2) :
    IsRicciFlow2DSolution U v := by
  rw [isRicciFlow2DSolution_iff] at hu
  have huU : IsRicciFlow2DSolution U u := by
    rw [isRicciFlow2DSolution_iff]
    exact ⟨hU, fun p hp ↦ hu.2.1 p (hsub hp), fun p hp ↦ hu.2.2 p (hsub hp)⟩
  exact huU.congr huv

private lemma ricciFlow2DOp_congr_of_eventuallyEq {u v : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hev : uncurry3 u =ᶠ[nhds (x, y, t)] uncurry3 v) :
    ricciFlow2DOp u x y t = ricciFlow2DOp v x y t := by
  have hpt : u x y t = v x y t := by
    have h := hev.self_of_nhds
    simpa only [uncurry3_apply] using h
  have hx : partialX u x y t = partialX v x y t := by
    rw [partialX_def, partialX_def]
    have hc : ContinuousAt (fun x' : ℝ ↦ ((x', y, t) : ℝ × ℝ × ℝ)) x :=
      continuousAt_id.prodMk (continuousAt_const.prodMk continuousAt_const)
    exact Filter.EventuallyEq.deriv_eq <| by
      filter_upwards [hc.eventually hev] with x' hx'
      simpa only [uncurry3_apply] using hx'
  have hy : partialY u x y t = partialY v x y t := by
    rw [partialY_def, partialY_def]
    have hc : ContinuousAt (fun y' : ℝ ↦ ((x, y', t) : ℝ × ℝ × ℝ)) y :=
      continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
    exact Filter.EventuallyEq.deriv_eq <| by
      filter_upwards [hc.eventually hev] with y' hy'
      simpa only [uncurry3_apply] using hy'
  have ht : partialT u x y t = partialT v x y t := by
    rw [partialT_def, partialT_def]
    have hc : ContinuousAt (fun t' : ℝ ↦ ((x, y, t') : ℝ × ℝ × ℝ)) t :=
      continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)
    exact Filter.EventuallyEq.deriv_eq <| by
      filter_upwards [hc.eventually hev] with t' ht'
      simpa only [uncurry3_apply] using ht'
  have hxy : partialXY u x y t = partialXY v x y t := by
    rw [partialXY_def, partialXY_def]
    rcases mem_nhds_iff.mp hev with ⟨W, hWsub, hWopen, hWmem⟩
    have hc : ContinuousAt (fun y' : ℝ ↦ ((x, y', t) : ℝ × ℝ × ℝ)) y :=
      continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
    exact Filter.EventuallyEq.deriv_eq <| by
      filter_upwards [hc.eventually (hWopen.mem_nhds hWmem)] with y' hy'
      rw [partialX_def, partialX_def]
      have hcx : ContinuousAt (fun x' : ℝ ↦ ((x', y', t) : ℝ × ℝ × ℝ)) x :=
        continuousAt_id.prodMk (continuousAt_const.prodMk continuousAt_const)
      exact Filter.EventuallyEq.deriv_eq <| by
        filter_upwards [hcx.eventually (hWopen.mem_nhds hy')] with x' hx'
        simpa only [Set.mem_ofPred_eq, uncurry3_apply] using hWsub hx'
  rw [ricciFlow2DOp_def, ricciFlow2DOp_def, hpt, hx, hy, ht, hxy]

private lemma ricciFlow2DOp_const_mul (c : ℝ) (v : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    ricciFlow2DOp (fun x' y' t' ↦ c * v x' y' t') x y t =
      c ^ 2 * ricciFlow2DOp v x y t + (c ^ 3 - c ^ 2) * v x y t ^ 2 * partialT v x y t := by
  have hx : ∀ y', partialX (fun x' y'' t' ↦ c * v x' y'' t') x y' t = c * partialX v x y' t :=
    fun y' ↦ by rw [partialX_def, partialX_def, deriv_const_mul_field]
  have hy : partialY (fun x' y' t' ↦ c * v x' y' t') x y t = c * partialY v x y t := by
    rw [partialY_def, partialY_def, deriv_const_mul_field]
  have ht : partialT (fun x' y' t' ↦ c * v x' y' t') x y t = c * partialT v x y t := by
    rw [partialT_def, partialT_def, deriv_const_mul_field]
  have hxy : partialXY (fun x' y' t' ↦ c * v x' y' t') x y t = c * partialXY v x y t := by
    rw [partialXY_def, partialXY_def]
    have hfun : (fun y' ↦ partialX (fun x' y'' t' ↦ c * v x' y'' t') x y' t) =
        fun y' ↦ c * partialX v x y' t := funext hx
    rw [hfun, deriv_const_mul_field]
  rw [ricciFlow2DOp_def, ricciFlow2DOp_def, hx y, hy, ht, hxy]
  ring

private lemma not_isRicciFlow2DSolution_of_op_ne_zero {u : ℝ → ℝ → ℝ → ℝ}
    {U : Set (ℝ × ℝ × ℝ)} {x y t : ℝ} (hmem : (x, y, t) ∈ U)
    (hne : ricciFlow2DOp u x y t ≠ 0) :
    ¬ IsRicciFlow2DSolution U u := by
  intro hsol
  rw [isRicciFlow2DSolution_iff] at hsol
  exact hne (hsol.2.2 (x, y, t) hmem)

private lemma hasDerivAt_tanh (u : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh u ^ 2) u := by
  have hc : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  refine hasDerivAt_of_eq ((Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) hc)
    Real.tanh_eq_sinh_div_cosh ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp

private lemma contDiff_tanh : ContDiff ℝ 2 Real.tanh := by
  have hsinh : ContDiff ℝ 2 Real.sinh := by
    have hfun : Real.sinh = fun x ↦ (Real.exp x - Real.exp (-x)) / 2 := funext Real.sinh_eq
    rw [hfun]
    exact (Real.contDiff_exp.sub (Real.contDiff_exp.comp contDiff_neg)).div_const 2
  have hcosh : ContDiff ℝ 2 Real.cosh := by
    have hfun : Real.cosh = fun x ↦ (Real.exp x + Real.exp (-x)) / 2 := funext Real.cosh_eq
    rw [hfun]
    exact (Real.contDiff_exp.add (Real.contDiff_exp.comp contDiff_neg)).div_const 2
  have hfun : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  exact hsinh.div hcosh (fun x ↦ (Real.cosh_pos x).ne')

private lemma hasDerivAt_sechSq (u : ℝ) :
    HasDerivAt (fun x ↦ 1 - Real.tanh x ^ 2)
      (-2 * Real.tanh u * (1 - Real.tanh u ^ 2)) u := by
  refine hasDerivAt_of_eq ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_tanh u).pow 2))
    (fun _ ↦ rfl) ?_
  simp only [Nat.cast_ofNat]
  ring

private lemma hasDerivAt_sechSq_deriv (u : ℝ) :
    HasDerivAt (fun x ↦ -2 * Real.tanh x * (1 - Real.tanh x ^ 2))
      (2 * (1 - Real.tanh u ^ 2) * (3 * Real.tanh u ^ 2 - 1)) u := by
  refine hasDerivAt_of_eq (((hasDerivAt_tanh u).const_mul (-2 : ℝ)).mul (hasDerivAt_sechSq u))
    (fun _ ↦ rfl) ?_
  ring

private lemma hasDerivAt_rpow_of_pos {s : ℝ} (hs : 0 < s) (c : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ c) (c * s ^ c / s) s := by
  refine hasDerivAt_of_eq (Real.hasDerivAt_rpow_const (p := c) (Or.inl hs.ne'))
    (fun _ ↦ rfl) ?_
  rw [Real.rpow_sub hs, Real.rpow_one]
  ring

private lemma log_div_rpow (a : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (y / x ^ a) = Real.log y - a * Real.log x := by
  rw [Real.log_div hy.ne' (Real.rpow_pos_of_pos hx a).ne', Real.log_rpow hx]

private lemma rpow_neg_add_one (a : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ (-(a + 1)) = (x ^ a * x)⁻¹ := by
  rw [Real.rpow_neg hx.le, Real.rpow_add_one hx.ne']

private lemma isOpen_pos_y : IsOpen { p : ℝ × ℝ × ℝ | 0 < p.2.1 } :=
  isOpen_lt continuous_const (continuous_fst.comp continuous_snd)

private lemma isOpen_pos_xy : IsOpen { p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1 } :=
  (isOpen_lt continuous_const continuous_fst).inter isOpen_pos_y

/-! ### Entry 1: `A^1_1` (`main.tex:346` and worked example `main.tex:283`) -/

/-- Table 5 (`A^1_1`) reduced ODE solution `g(s) = c₂ s^{c₁}`. -/
noncomputable def g_A1_1 (c1 c2 s : ℝ) : ℝ :=
  c2 * s ^ c1

@[simp] theorem g_A1_1_apply (c1 c2 s : ℝ) : g_A1_1 c1 c2 s = c2 * s ^ c1 := by rfl

/-- Table 5 (`A^1_1`) 2D Ricci flow solution `u(x, y, t) = c₂ y^{c₁ - 1} e^{-c₁ x}`
(also the worked example in Section 5, `main.tex:283`). -/
noncomputable def u_A1_1 (c1 c2 x y _t : ℝ) : ℝ :=
  c2 * y ^ (c1 - 1) * Real.exp (-c1 * x)

@[simp] theorem u_A1_1_apply (c1 c2 x y t : ℝ) :
    u_A1_1 c1 c2 x y t = c2 * y ^ (c1 - 1) * Real.exp (-c1 * x) := by rfl

/-- `g_A1_1 c1 c2` solves `ode_A1_1` on `{s | 0 < s}`. -/
theorem isReducedODESolution_g_A1_1 (c1 c2 : ℝ) :
    IsReducedODESolution ode_A1_1 { s : ℝ | 0 < s } (g_A1_1 c1 c2) := by
  have hd1 : ∀ s : ℝ, 0 < s → deriv (g_A1_1 c1 c2) s = c2 * (c1 * s ^ c1 / s) := fun s hs ↦
    deriv_of_hasDerivAt ((hasDerivAt_rpow_of_pos hs c1).const_mul c2)
      (fun t ↦ g_A1_1_apply c1 c2 t) rfl
  have hd2 : ∀ s : ℝ, 0 < s →
      deriv (deriv (g_A1_1 c1 c2)) s = c2 * c1 * (c1 - 1) * s ^ c1 / s ^ 2 := by
    intro s hs
    have hev : deriv (g_A1_1 c1 c2) =ᶠ[nhds s] fun t ↦ c2 * (c1 * t ^ c1 / t) := by
      filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hs] with t ht
      exact hd1 t ht
    have hq := (((hasDerivAt_rpow_of_pos hs c1).const_mul c1).div
      (hasDerivAt_id' s) hs.ne').const_mul c2
    have hq' := hasDerivAt_of_eq hq (fun _ ↦ rfl) (v := _)
      (w := c2 * c1 * (c1 - 1) * s ^ c1 / s ^ 2) (by field_simp)
    exact (hq'.congr_of_eventuallyEq hev).deriv
  rw [isReducedODESolution_iff]
  refine ⟨isOpen_lt continuous_const continuous_id, ?_, ?_⟩
  · intro s hs
    rw [Set.mem_ofPred_eq] at hs
    exact contDiffAt_const.mul (Real.contDiffAt_rpow_const (n := 2) (Or.inl hs.ne'))
  · intro s hs
    rw [Set.mem_ofPred_eq] at hs
    rw [ode_A1_1_def, g_A1_1_apply, hd1 s hs, hd2 s hs]
    field_simp
    ring

/-- Table 5 (`A^1_1`) and Section 5 worked example (`main.tex:283,346`):
`u_A1_1 c1 c2` is a `C²` solution of the 2D Ricci flow PDE on `{p | 0 < p.2.1}`. -/
theorem table5_A1_1_solution (c1 c2 : ℝ) :
    IsRicciFlow2DSolution { p : ℝ × ℝ × ℝ | 0 < p.2.1 } (u_A1_1 c1 c2) := by
  have hlift := table3_row1_solution (table4_A1_1_solution (isReducedODESolution_g_A1_1 c1 c2))
  refine ricciFlow2D_of_subset_congr hlift isOpen_pos_y ?_ ?_
  · intro ⟨x, y, t⟩ hy
    rw [Set.mem_ofPred_eq] at hy
    exact ⟨hy.ne', mul_pos hy (Real.exp_pos (-x))⟩
  · intro ⟨x, y, t⟩ hy
    rw [Set.mem_ofPred_eq] at hy
    dsimp only at hy ⊢
    rw [g_A1_1_apply, u_A1_1_apply, Real.mul_rpow hy.le (Real.exp_pos (-x)).le,
      Real.rpow_def_of_pos (Real.exp_pos (-x)) c1, Real.log_exp, Real.rpow_sub hy, Real.rpow_one]
    have he : -x * c1 = -c1 * x := by ring
    rw [he]
    field_simp

/-! ### Entry 2: `A^2_1` (`main.tex:348`) -/

/-- Table 5 (`A^2_1`) reduced ODE solution `g(s) = -2 s + c₁`. -/
def g_A2_1 (c1 s : ℝ) : ℝ :=
  -2 * s + c1

@[simp] theorem g_A2_1_apply (c1 s : ℝ) : g_A2_1 c1 s = -2 * s + c1 := by rfl

/-- Table 5 (`A^2_1`) 2D Ricci flow solution `u(x, y, t) = (-2 t + c₁) / (y (ln y - x)²)`. -/
noncomputable def u_A2_1 (c1 x y t : ℝ) : ℝ :=
  (-2 * t + c1) / (y * (Real.log y - x) ^ 2)

@[simp] theorem u_A2_1_apply (c1 x y t : ℝ) :
    u_A2_1 c1 x y t = (-2 * t + c1) / (y * (Real.log y - x) ^ 2) := by rfl

/-- `g_A2_1 c1` solves `ode_A2_1` on `Set.univ`. -/
theorem isReducedODESolution_g_A2_1 (c1 : ℝ) :
    IsReducedODESolution ode_A2_1 Set.univ (g_A2_1 c1) := by
  rw [isReducedODESolution_iff]
  refine ⟨isOpen_univ, ?_, ?_⟩
  · intro s _
    exact (contDiffAt_const.mul contDiffAt_id).add contDiffAt_const
  · intro s _
    have hd : deriv (g_A2_1 c1) s = -2 :=
      deriv_of_hasDerivAt (((hasDerivAt_id' s).const_mul (-2 : ℝ)).add (hasDerivAt_const s c1))
        (fun t ↦ g_A2_1_apply c1 t) (by ring)
    rw [ode_A2_1_def, hd]
    ring

/-- Table 5 (`A^2_1`, `main.tex:348`): `u_A2_1 c1` is a `C²` solution of the 2D Ricci flow PDE
on `{p | 0 < p.2.1 ∧ Real.log p.2.1 - p.1 ≠ 0}`. -/
theorem table5_A2_1_solution (c1 : ℝ) :
    IsRicciFlow2DSolution
      { p : ℝ × ℝ × ℝ | 0 < p.2.1 ∧ Real.log p.2.1 - p.1 ≠ 0 } (u_A2_1 c1) := by
  have hlift := table3_row1_solution (table4_A2_1_solution (isReducedODESolution_g_A2_1 c1))
  have hopen : IsOpen { p : ℝ × ℝ × ℝ | 0 < p.2.1 ∧ Real.log p.2.1 - p.1 ≠ 0 } := by
    rw [isOpen_iff_mem_nhds]
    intro p ⟨hy, hne⟩
    have hcont : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ Real.log q.2.1 - q.1) p :=
      (continuousAt_log_y3 hy).sub continuous_fst.continuousAt
    exact Filter.inter_mem (isOpen_pos_y.mem_nhds hy)
      (hcont.preimage_mem_nhds (isOpen_ne.mem_nhds hne))
  refine ricciFlow2D_of_subset_congr hlift hopen ?_ ?_
  · intro ⟨x, y, t⟩ ⟨hy, hne⟩
    refine ⟨hy.ne', mul_pos hy (Real.exp_pos (-x)), ?_, trivial⟩
    rw [Real.log_mul hy.ne' (Real.exp_pos (-x)).ne', Real.log_exp, ← sub_eq_add_neg]
    exact hne
  · intro ⟨x, y, t⟩ ⟨hy, _⟩
    dsimp only at hy ⊢
    rw [g_A2_1_apply, u_A2_1_apply, Real.log_mul hy.ne' (Real.exp_pos (-x)).ne', Real.log_exp,
      ← sub_eq_add_neg, div_div, mul_comm ((Real.log y - x) ^ 2) y]

/-! ### Entry 3: `A^3_1` (`main.tex:350`) -/

/-- Table 5 (`A^3_1`) reduced ODE solution
`g(s) = (1 / (2 c₁²)) (1 - tanh((ln s - c₂) / (2 c₁))²)`. -/
noncomputable def g_A3_1 (c1 c2 s : ℝ) : ℝ :=
  (1 / (2 * c1 ^ 2)) * (1 - Real.tanh ((Real.log s - c2) / (2 * c1)) ^ 2)

@[simp] theorem g_A3_1_apply (c1 c2 s : ℝ) :
    g_A3_1 c1 c2 s =
      (1 / (2 * c1 ^ 2)) * (1 - Real.tanh ((Real.log s - c2) / (2 * c1)) ^ 2) := by rfl

/-- Table 5 (`A^3_1`) 2D Ricci flow solution
`u(x, y, t) = (t / (2 c₁² y)) (1 - tanh((ln y - x - c₂) / (2 c₁))²)`. -/
noncomputable def u_A3_1 (c1 c2 x y t : ℝ) : ℝ :=
  (t / (2 * c1 ^ 2 * y)) * (1 - Real.tanh ((Real.log y - x - c2) / (2 * c1)) ^ 2)

@[simp] theorem u_A3_1_apply (c1 c2 x y t : ℝ) :
    u_A3_1 c1 c2 x y t =
      (t / (2 * c1 ^ 2 * y)) * (1 - Real.tanh ((Real.log y - x - c2) / (2 * c1)) ^ 2) := by rfl

/-- `g_A3_1 c1 c2` solves `ode_A3_1` on `{s | 0 < s}` whenever `c1 ≠ 0`. -/
theorem isReducedODESolution_g_A3_1 {c1 : ℝ} (hc1 : c1 ≠ 0) (c2 : ℝ) :
    IsReducedODESolution ode_A3_1 { s : ℝ | 0 < s } (g_A3_1 c1 c2) := by
  let θ : ℝ → ℝ := fun s ↦ (Real.log s - c2) / (2 * c1)
  have hθ : ∀ s : ℝ, 0 < s → HasDerivAt θ (1 / (2 * c1 * s)) s := fun s hs ↦
    hasDerivAt_of_eq
      (((Real.hasDerivAt_log hs.ne').sub (hasDerivAt_const s c2)).div_const (2 * c1))
      (fun _ ↦ rfl) (by field_simp; ring)
  have hd1 : ∀ s : ℝ, 0 < s →
      deriv (g_A3_1 c1 c2) s =
        -(Real.tanh (θ s) * (1 - Real.tanh (θ s) ^ 2)) / (2 * c1 ^ 3 * s) := fun s hs ↦
    deriv_of_hasDerivAt
      (((hasDerivAt_sechSq (θ s)).comp s (hθ s hs)).const_mul (1 / (2 * c1 ^ 2)))
      (fun t ↦ g_A3_1_apply c1 c2 t) (by field_simp)
  have hd2 : ∀ s : ℝ, 0 < s →
      deriv (deriv (g_A3_1 c1 c2)) s =
        (1 - Real.tanh (θ s) ^ 2) * (3 * Real.tanh (θ s) ^ 2 - 1) / (4 * c1 ^ 4 * s ^ 2) +
          Real.tanh (θ s) * (1 - Real.tanh (θ s) ^ 2) / (2 * c1 ^ 3 * s ^ 2) := by
    intro s hs
    have hev : deriv (g_A3_1 c1 c2) =ᶠ[nhds s]
        fun t ↦ -(Real.tanh (θ t) * (1 - Real.tanh (θ t) ^ 2)) / (2 * c1 ^ 3 * t) := by
      filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hs] with t ht
      exact hd1 t ht
    have hnum : HasDerivAt (fun t ↦ -(Real.tanh (θ t) * (1 - Real.tanh (θ t) ^ 2)))
        ((1 - Real.tanh (θ s) ^ 2) * (3 * Real.tanh (θ s) ^ 2 - 1) / (2 * c1 * s)) s :=
      hasDerivAt_of_eq (((hasDerivAt_sechSq_deriv (θ s)).comp s (hθ s hs)).div_const 2)
        (fun t ↦ by simp only [Function.comp_def]; ring) (by field_simp)
    have hden : HasDerivAt (fun t ↦ 2 * c1 ^ 3 * t) (2 * c1 ^ 3) s :=
      hasDerivAt_of_eq ((hasDerivAt_id' s).const_mul (2 * c1 ^ 3)) (fun _ ↦ rfl) (mul_one _)
    have hq := hasDerivAt_of_eq
      (hnum.div hden (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 3 hc1)) hs.ne'))
      (fun _ ↦ rfl)
      (w := (1 - Real.tanh (θ s) ^ 2) * (3 * Real.tanh (θ s) ^ 2 - 1) / (4 * c1 ^ 4 * s ^ 2) +
        Real.tanh (θ s) * (1 - Real.tanh (θ s) ^ 2) / (2 * c1 ^ 3 * s ^ 2))
      (by field_simp; ring)
    exact (hq.congr_of_eventuallyEq hev).deriv
  rw [isReducedODESolution_iff]
  refine ⟨isOpen_lt continuous_const continuous_id, ?_, ?_⟩
  · intro s hs
    rw [Set.mem_ofPred_eq] at hs
    have hcdθ : ContDiffAt ℝ 2 θ s := ((contDiffAt_id.log hs.ne').sub contDiffAt_const).div_const _
    exact contDiffAt_const.mul
      (contDiffAt_const.sub ((contDiff_tanh.contDiffAt.comp s hcdθ).pow 2))
  · intro s hs
    rw [Set.mem_ofPred_eq] at hs
    rw [ode_A3_1_def, g_A3_1_apply, hd1 s hs, hd2 s hs]
    have hθs : (Real.log s - c2) / (2 * c1) = θ s := rfl
    rw [hθs]
    field_simp
    ring

/-- Table 5 (`A^3_1`, `main.tex:350`): `u_A3_1 c1 c2` is a `C²` solution of the 2D Ricci flow PDE
on `{p | 0 < p.2.1}` whenever `c1 ≠ 0`. -/
theorem table5_A3_1_solution {c1 : ℝ} (hc1 : c1 ≠ 0) (c2 : ℝ) :
    IsRicciFlow2DSolution { p : ℝ × ℝ × ℝ | 0 < p.2.1 } (u_A3_1 c1 c2) := by
  have hlift := table3_row1_solution (table4_A3_1_solution (isReducedODESolution_g_A3_1 hc1 c2))
  refine ricciFlow2D_of_subset_congr hlift isOpen_pos_y ?_ ?_
  · intro ⟨x, y, t⟩ hy
    rw [Set.mem_ofPred_eq] at hy
    exact ⟨hy.ne', mul_pos hy (Real.exp_pos (-x))⟩
  · intro ⟨x, y, t⟩ hy
    rw [Set.mem_ofPred_eq] at hy
    dsimp only at hy ⊢
    rw [g_A3_1_apply, u_A3_1_apply, Real.log_mul hy.ne' (Real.exp_pos (-x)).ne', Real.log_exp,
      ← sub_eq_add_neg]
    field_simp

/-! ### Entry 4: `A^4_1` (`main.tex:352`) -/

/-- Table 5 (`A^4_1`) reduced ODE solution `g(s) = c₁ e^{c₁ (s + c₂)} / (-1 + e^{c₁ (s + c₂)})`. -/
noncomputable def g_A4_1 (c1 c2 s : ℝ) : ℝ :=
  (c1 * Real.exp (c1 * (s + c2))) / (-1 + Real.exp (c1 * (s + c2)))

@[simp] theorem g_A4_1_apply (c1 c2 s : ℝ) :
    g_A4_1 c1 c2 s =
      (c1 * Real.exp (c1 * (s + c2))) / (-1 + Real.exp (c1 * (s + c2))) := by rfl

/-- Table 5 (`A^4_1`) 2D Ricci flow solution
`u(x, y, t) = c₁ e^{c₁ (x + t - ln y + c₂)} / (-y + y e^{c₁ (x + t - ln y + c₂)})`. -/
noncomputable def u_A4_1 (c1 c2 x y t : ℝ) : ℝ :=
  (c1 * Real.exp (c1 * (x + t - Real.log y + c2))) /
    (-y + y * Real.exp (c1 * (x + t - Real.log y + c2)))

@[simp] theorem u_A4_1_apply (c1 c2 x y t : ℝ) :
    u_A4_1 c1 c2 x y t =
      (c1 * Real.exp (c1 * (x + t - Real.log y + c2))) /
        (-y + y * Real.exp (c1 * (x + t - Real.log y + c2))) := by rfl

/-- The natural domain of `g_A4_1 c1 c2` is nonempty whenever `c1 ≠ 0`. -/
theorem domain_g_A4_1_nonempty {c1 : ℝ} (hc1 : c1 ≠ 0) (c2 : ℝ) :
    { s : ℝ | -1 + Real.exp (c1 * (s + c2)) ≠ 0 }.Nonempty := by
  refine ⟨c1⁻¹ - c2, ?_⟩
  have harg : c1 * (c1⁻¹ - c2 + c2) = 1 := by field_simp; ring
  rw [Set.mem_ofPred_eq, harg]
  have hlt : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  linarith

/-- `g_A4_1 c1 c2` solves `ode_A4_1` on `{s | -1 + Real.exp (c1 * (s + c2)) ≠ 0}`. -/
theorem isReducedODESolution_g_A4_1 (c1 c2 : ℝ) :
    IsReducedODESolution ode_A4_1
      { s : ℝ | -1 + Real.exp (c1 * (s + c2)) ≠ 0 } (g_A4_1 c1 c2) := by
  let E : ℝ → ℝ := fun s ↦ Real.exp (c1 * (s + c2))
  have hE : ∀ s : ℝ, HasDerivAt E (c1 * E s) s := by
    intro s
    have hlin : HasDerivAt (fun t ↦ c1 * (t + c2)) c1 s :=
      hasDerivAt_of_eq (((hasDerivAt_id' s).add (hasDerivAt_const s c2)).const_mul c1)
        (fun _ ↦ rfl) (by ring)
    exact hasDerivAt_of_eq hlin.exp (fun _ ↦ rfl) (mul_comm _ _)
  have hd1 : ∀ s : ℝ, -1 + E s ≠ 0 →
      deriv (g_A4_1 c1 c2) s = -(c1 ^ 2 * E s) / (-1 + E s) ^ 2 := fun s hD ↦
    deriv_of_hasDerivAt
      (((hE s).const_mul c1).div ((hasDerivAt_const s (-1 : ℝ)).add (hE s)) hD)
      (fun t ↦ g_A4_1_apply c1 c2 t)
      (by simp only [Pi.add_apply]; field_simp; ring)
  have hd2 : ∀ s : ℝ, -1 + E s ≠ 0 →
      deriv (deriv (g_A4_1 c1 c2)) s = c1 ^ 3 * E s * (E s + 1) / (-1 + E s) ^ 3 := by
    intro s hD
    have hcont : Continuous (fun t ↦ -1 + E t) :=
      continuous_const.add
        (Real.continuous_exp.comp (continuous_const.mul (continuous_id.add continuous_const)))
    have hev : deriv (g_A4_1 c1 c2) =ᶠ[nhds s] fun t ↦ -(c1 ^ 2 * E t) / (-1 + E t) ^ 2 := by
      filter_upwards [(isOpen_ne.preimage hcont).mem_nhds hD] with t ht
      exact hd1 t ht
    have hq := hasDerivAt_of_eq
      ((((hE s).const_mul (c1 ^ 2)).neg).div
        (((hasDerivAt_const s (-1 : ℝ)).add (hE s)).pow 2) (pow_ne_zero 2 hD))
      (fun _ ↦ rfl)
      (w := c1 ^ 3 * E s * (E s + 1) / (-1 + E s) ^ 3)
      (by
        simp only [Pi.add_apply, Pi.pow_apply, Pi.neg_apply, Nat.cast_ofNat]
        field_simp
        ring)
    exact (hq.congr_of_eventuallyEq hev).deriv
  have hopen : IsOpen { s : ℝ | -1 + Real.exp (c1 * (s + c2)) ≠ 0 } :=
    isOpen_ne.preimage (continuous_const.add
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.add continuous_const))))
  rw [isReducedODESolution_iff]
  refine ⟨hopen, ?_, ?_⟩
  · intro s hD
    rw [Set.mem_ofPred_eq] at hD
    have hcdE : ContDiffAt ℝ 2 E s :=
      (contDiffAt_const.mul (contDiffAt_id.add contDiffAt_const)).exp
    exact (contDiffAt_const.mul hcdE).div (contDiffAt_const.add hcdE) hD
  · intro s hD
    rw [Set.mem_ofPred_eq] at hD
    rw [ode_A4_1_def, g_A4_1_apply, hd1 s hD, hd2 s hD]
    have hEs : Real.exp (c1 * (s + c2)) = E s := rfl
    rw [hEs]
    field_simp
    ring

/-- Table 5 (`A^4_1`, `main.tex:352`): `u_A4_1 c1 c2` is a `C²` solution of the 2D Ricci flow PDE
on `{p | 0 < p.2.1 ∧ -1 + Real.exp (c1 * (p.1 + p.2.2 - Real.log p.2.1 + c2)) ≠ 0}`. -/
theorem table5_A4_1_solution (c1 c2 : ℝ) :
    IsRicciFlow2DSolution
      { p : ℝ × ℝ × ℝ |
        0 < p.2.1 ∧ -1 + Real.exp (c1 * (p.1 + p.2.2 - Real.log p.2.1 + c2)) ≠ 0 }
      (u_A4_1 c1 c2) := by
  have hlift := table3_row1_solution (table4_A4_1_solution (isReducedODESolution_g_A4_1 c1 c2))
  have hopen : IsOpen { p : ℝ × ℝ × ℝ |
      0 < p.2.1 ∧ -1 + Real.exp (c1 * (p.1 + p.2.2 - Real.log p.2.1 + c2)) ≠ 0 } := by
    rw [isOpen_iff_mem_nhds]
    intro p ⟨hy, hD⟩
    have harg : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ c1 * (q.1 + q.2.2 - Real.log q.2.1 + c2)) p :=
      continuousAt_const.mul
        (((continuous_fst.continuousAt.add (continuous_snd.comp continuous_snd).continuousAt).sub
          (continuousAt_log_y3 hy)).add continuousAt_const)
    have hcont : ContinuousAt
        (fun q : ℝ × ℝ × ℝ ↦ -1 + Real.exp (c1 * (q.1 + q.2.2 - Real.log q.2.1 + c2))) p :=
      continuousAt_const.add (Real.continuous_exp.continuousAt.comp harg)
    exact Filter.inter_mem (isOpen_pos_y.mem_nhds hy)
      (hcont.preimage_mem_nhds (isOpen_ne.mem_nhds hD))
  refine ricciFlow2D_of_subset_congr hlift hopen ?_ ?_
  · intro ⟨x, y, t⟩ ⟨hy, hD⟩
    refine ⟨hy.ne', mul_pos hy (Real.exp_pos (-x)), ?_⟩
    rw [Real.log_mul hy.ne' (Real.exp_pos (-x)).ne', Real.log_exp]
    have harg : t - (Real.log y + -x) + c2 = x + t - Real.log y + c2 := by ring
    simpa only [Set.mem_ofPred_eq, harg] using hD
  · intro ⟨x, y, t⟩ ⟨hy, hD⟩
    dsimp only at hy hD ⊢
    rw [g_A4_1_apply, u_A4_1_apply, Real.log_mul hy.ne' (Real.exp_pos (-x)).ne', Real.log_exp]
    have harg : t - (Real.log y + -x) + c2 = x + t - Real.log y + c2 := by ring
    rw [harg]
    have hD' : -y + y * Real.exp (c1 * (x + t - Real.log y + c2)) ≠ 0 := by
      have hfac : -y + y * Real.exp (c1 * (x + t - Real.log y + c2)) =
          y * (-1 + Real.exp (c1 * (x + t - Real.log y + c2))) := by ring
      rw [hfac]
      exact mul_ne_zero hy.ne' hD
    field_simp

/-! ### Entry 5: `A^1_2` (`main.tex:354`) -/

/-- Table 5 (`A^1_2`) reduced ODE solution `g(s) = c₁`. -/
def g_A1_2 (c1 _s : ℝ) : ℝ := c1

@[simp] theorem g_A1_2_apply (c1 s : ℝ) : g_A1_2 c1 s = c1 := by rfl

/-- Table 5 (`A^1_2`) 2D Ricci flow solution `u(x, y, t) = (c₁ / x) e^y`. -/
noncomputable def u_A1_2 (c1 x y _t : ℝ) : ℝ :=
  (c1 / x) * Real.exp y

@[simp] theorem u_A1_2_apply (c1 x y t : ℝ) : u_A1_2 c1 x y t = (c1 / x) * Real.exp y := by rfl

/-- `g_A1_2 c1` solves `ode_A1_2` on `Set.univ`. -/
theorem isReducedODESolution_g_A1_2 (c1 : ℝ) :
    IsReducedODESolution ode_A1_2 Set.univ (g_A1_2 c1) := by
  rw [isReducedODESolution_iff]
  refine ⟨isOpen_univ, fun _ _ ↦ contDiffAt_const, fun s _ ↦ ?_⟩
  rw [ode_A1_2_def, show deriv (g_A1_2 c1) s = 0 from (hasDerivAt_const s c1).deriv, mul_zero]

/-- Table 5 (`A^1_2`, `main.tex:354`): `u_A1_2 c1` is a `C²` solution of the 2D Ricci flow PDE
on `{p | p.1 ≠ 0}`. -/
theorem table5_A1_2_solution (c1 : ℝ) :
    IsRicciFlow2DSolution { p : ℝ × ℝ × ℝ | p.1 ≠ 0 } (u_A1_2 c1) := by
  have hlift := table3_row2_solution (table4_A1_2_solution (isReducedODESolution_g_A1_2 c1))
  refine ricciFlow2D_of_subset_congr hlift (isOpen_ne.preimage continuous_fst) ?_ ?_
  · intro ⟨x, y, t⟩ hx
    exact ⟨hx, trivial⟩
  · intro ⟨x, y, t⟩ _
    rw [g_A1_2_apply, u_A1_2_apply, mul_comm]

/-! ### Entry 6: `A^2_2` (`main.tex:356`) -/

/-- Table 5 (`A^2_2`) reduced ODE solution `g(s) = c₁`. -/
def g_A2_2 (c1 _s : ℝ) : ℝ := c1

@[simp] theorem g_A2_2_apply (c1 s : ℝ) : g_A2_2 c1 s = c1 := by rfl

/-- Table 5 (`A^2_2`) 2D Ricci flow solution `u(x, y, t) = c₁ e^y`. -/
noncomputable def u_A2_2 (c1 _x y _t : ℝ) : ℝ :=
  c1 * Real.exp y

@[simp] theorem u_A2_2_apply (c1 x y t : ℝ) : u_A2_2 c1 x y t = c1 * Real.exp y := by rfl

/-- `g_A2_2 c1` solves `ode_A2_2` on `Set.univ`. -/
theorem isReducedODESolution_g_A2_2 (c1 : ℝ) :
    IsReducedODESolution ode_A2_2 Set.univ (g_A2_2 c1) := by
  rw [isReducedODESolution_iff]
  refine ⟨isOpen_univ, fun _ _ ↦ contDiffAt_const, fun s _ ↦ ?_⟩
  rw [ode_A2_2_def, show deriv (g_A2_2 c1) s = 0 from (hasDerivAt_const s c1).deriv, mul_zero]

/-- Table 5 (`A^2_2`, `main.tex:356`): `u_A2_2 c1` is a `C²` solution of the 2D Ricci flow PDE
on `Set.univ`. -/
theorem table5_A2_2_solution (c1 : ℝ) :
    IsRicciFlow2DSolution Set.univ (u_A2_2 c1) := by
  have hlift := table3_row2_solution (table4_A2_2_solution (isReducedODESolution_g_A2_2 c1))
  refine ricciFlow2D_of_subset_congr hlift isOpen_univ (fun _ _ ↦ trivial) ?_
  intro ⟨x, y, t⟩ _
  rw [g_A2_2_apply, u_A2_2_apply, mul_comm]

/-! ### Entry 7: `A^1_3` (`main.tex:358-359`) and Formalization Note 4 Disproof -/

/-- Table 5 (`A^1_3`) reduced ODE solution
`g(s) = c₁ (1 + c₁) s^{c₁} / (-s^{c₁} (1 + c₁ - a s) + a c₁ c₂ (1 + c₁) (a s - 1)^{c₁ + 1})`. -/
noncomputable def g_A1_3 (a c1 c2 s : ℝ) : ℝ :=
  (c1 * (1 + c1) * s ^ c1) /
    (-(s ^ c1) * (1 + c1 - a * s) + a * c1 * c2 * (1 + c1) * (a * s - 1) ^ (c1 + 1))

@[simp] theorem g_A1_3_apply (a c1 c2 s : ℝ) :
    g_A1_3 a c1 c2 s =
      (c1 * (1 + c1) * s ^ c1) /
        (-(s ^ c1) * (1 + c1 - a * s) +
          a * c1 * c2 * (1 + c1) * (a * s - 1) ^ (c1 + 1)) := by rfl

/-- Repaired Table 5 (`A^1_3`) 2D Ricci flow solution obtained from `z = y / x^a` and
`w = t - ln x`, replacing `ln y - ln x` with `ln y - a ln x`. -/
noncomputable def u_A1_3 (a c1 c2 x y t : ℝ) : ℝ :=
  g_A1_3 a c1 c2 ((t - Real.log x) / (Real.log y - a * Real.log x)) /
    (x * y * (Real.log y - a * Real.log x))

@[simp] theorem u_A1_3_apply (a c1 c2 x y t : ℝ) :
    u_A1_3 a c1 c2 x y t =
      g_A1_3 a c1 c2 ((t - Real.log x) / (Real.log y - a * Real.log x)) /
        (x * y * (Real.log y - a * Real.log x)) := by rfl

/-- Literal published Table 5 (`A^1_3`, `main.tex:359`) expression using `ln y - ln x` and
`ln(y / x)` instead of `ln y - a ln x`. -/
noncomputable def u_A1_3_paper (a c1 c2 x y t : ℝ) : ℝ :=
  let s := (t - Real.log x) / (Real.log y - Real.log x)
  let as_ := (a * t - a * Real.log x) / (Real.log y - Real.log x)
  (c1 * (1 + c1) * s ^ c1) /
    (x * y * Real.log (y / x) *
      (-(s ^ c1) * (1 + c1 - as_) + a * c1 * c2 * (1 + c1) * (as_ - 1) ^ (c1 + 1)))

@[simp] theorem u_A1_3_paper_apply (a c1 c2 x y t : ℝ) :
    u_A1_3_paper a c1 c2 x y t =
      (c1 * (1 + c1) * ((t - Real.log x) / (Real.log y - Real.log x)) ^ c1) /
        (x * y * Real.log (y / x) *
          (-(((t - Real.log x) / (Real.log y - Real.log x)) ^ c1) *
              (1 + c1 - (a * t - a * Real.log x) / (Real.log y - Real.log x)) +
            a * c1 * c2 * (1 + c1) *
              ((a * t - a * Real.log x) / (Real.log y - Real.log x) - 1) ^ (c1 + 1))) := by rfl

/-- Non-vacuity witness for the natural domain of `g_A1_3` (at `a = 2, c1 = 1, c2 = 0, s = 2`). -/
theorem domain_g_A1_3_nonempty_example :
    (2 : ℝ) ∈ { s : ℝ | 0 < s ∧ 0 < 2 * s - 1 ∧
      -(s ^ (1 : ℝ)) * (1 + 1 - 2 * s) +
        2 * 1 * 0 * (1 + 1) * (2 * s - 1) ^ ((1 : ℝ) + 1) ≠ 0 } := by
  simp only [Set.mem_ofPred_eq, Real.rpow_one]
  norm_num

/-- `g_A1_3 a c1 c2` solves `ode_A1_3 a` on its natural open domain. -/
theorem isReducedODESolution_g_A1_3 (a c1 c2 : ℝ) :
    IsReducedODESolution (ode_A1_3 a)
      { s : ℝ | 0 < s ∧ 0 < a * s - 1 ∧
        -(s ^ c1) * (1 + c1 - a * s) + a * c1 * c2 * (1 + c1) * (a * s - 1) ^ (c1 + 1) ≠ 0 }
      (g_A1_3 a c1 c2) := by
  let K : ℝ := a * c1 * c2 * (1 + c1)
  let P : ℝ → ℝ := fun s ↦ s ^ c1
  let Q : ℝ → ℝ := fun s ↦ (a * s - 1) ^ (c1 + 1)
  let D : ℝ → ℝ := fun s ↦ -P s * (1 + c1 - a * s) + K * Q s
  have hP : ∀ s : ℝ, 0 < s → HasDerivAt P (c1 * P s / s) s :=
    fun s hs ↦ hasDerivAt_rpow_of_pos hs c1
  have hQ : ∀ s : ℝ, 0 < a * s - 1 →
      HasDerivAt Q (a * (c1 + 1) * Q s / (a * s - 1)) s := by
    intro s has1
    have hlin : HasDerivAt (fun t ↦ a * t - 1) a s :=
      hasDerivAt_of_eq (((hasDerivAt_id' s).const_mul a).sub (hasDerivAt_const s (1 : ℝ)))
        (fun _ ↦ rfl) (by ring)
    exact hasDerivAt_of_eq ((hasDerivAt_rpow_of_pos has1 (c1 + 1)).comp s hlin)
      (fun _ ↦ rfl) (by ring)
  have hD' : ∀ s : ℝ, 0 < s → 0 < a * s - 1 →
      HasDerivAt D
        (-(c1 * P s / s) * (1 + c1 - a * s) + a * P s +
          K * (a * (c1 + 1) * Q s / (a * s - 1))) s := by
    intro s hs has1
    have hlin : HasDerivAt (fun t ↦ 1 + c1 - a * t) (-a) s :=
      hasDerivAt_of_eq ((hasDerivAt_const s (1 + c1)).sub ((hasDerivAt_id' s).const_mul a))
        (fun _ ↦ rfl) (by ring)
    exact hasDerivAt_of_eq (((hP s hs).neg.mul hlin).add ((hQ s has1).const_mul K))
      (fun _ ↦ rfl) (by simp only [Pi.neg_apply]; ring)
  have hd1 : ∀ s : ℝ, 0 < s → 0 < a * s - 1 → D s ≠ 0 →
      deriv (g_A1_3 a c1 c2) s =
        -(c1 * (1 + c1) * P s *
            (a * s * (a * s - 1) * P s + K * (a * s + c1) * Q s)) /
          (s * (a * s - 1) * D s ^ 2) := by
    intro s hs has1 hDs
    refine deriv_of_hasDerivAt (((hP s hs).const_mul (c1 * (1 + c1))).div (hD' s hs has1) hDs)
      (fun t ↦ g_A1_3_apply a c1 c2 t) ?_
    have hD2 : D s ^ 2 ≠ 0 := pow_ne_zero 2 hDs
    have hB : s * (a * s - 1) * D s ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero hs.ne' has1.ne') hD2
    rw [div_eq_div_iff hD2 hB]
    have hDs_def : D s = -P s * (1 + c1 - a * s) + K * Q s := rfl
    have h1 : (c1 * P s / s) * s = c1 * P s := div_mul_cancel₀ _ hs.ne'
    have h2 : (a * (c1 + 1) * Q s / (a * s - 1)) * (a * s - 1) = a * (c1 + 1) * Q s :=
      div_mul_cancel₀ _ has1.ne'
    calc
      (c1 * (1 + c1) * (c1 * P s / s) * D s -
          c1 * (1 + c1) * P s *
            (-(c1 * P s / s) * (1 + c1 - a * s) + a * P s +
              K * (a * (c1 + 1) * Q s / (a * s - 1)))) *
          (s * (a * s - 1) * D s ^ 2)
        = c1 * (1 + c1) * D s ^ 2 *
            (((c1 * P s / s) * s) * (a * s - 1) * D s -
              P s * (-((c1 * P s / s) * s) * (1 + c1 - a * s) * (a * s - 1) +
                a * P s * s * (a * s - 1) +
                K * ((a * (c1 + 1) * Q s / (a * s - 1)) * (a * s - 1)) * s)) := by ring
      _ = -(c1 * (1 + c1) * P s * (a * s * (a * s - 1) * P s + K * (a * s + c1) * Q s)) *
            D s ^ 2 := by rw [h1, h2, hDs_def]; ring
  have hopen : IsOpen { s : ℝ | 0 < s ∧ 0 < a * s - 1 ∧ D s ≠ 0 } := by
    rw [isOpen_iff_mem_nhds]
    intro s ⟨hs, has1, hDs⟩
    have h1 : { t : ℝ | 0 < t } ∈ nhds s := (isOpen_lt continuous_const continuous_id).mem_nhds hs
    have h2 : { t : ℝ | 0 < a * t - 1 } ∈ nhds s :=
      (isOpen_lt continuous_const
        ((continuous_const.mul continuous_id).sub continuous_const)).mem_nhds has1
    have hcontQ : ContinuousAt Q s := by
      have hlin : ContinuousAt (fun t : ℝ ↦ a * t - 1) s :=
        ((continuous_const.mul continuous_id).sub continuous_const).continuousAt
      exact ContinuousAt.comp (g := fun t : ℝ ↦ t ^ (c1 + 1)) (f := fun t : ℝ ↦ a * t - 1)
        (Real.continuousAt_rpow_const (a * s - 1) (c1 + 1) (Or.inl has1.ne')) hlin
    have hcontD : ContinuousAt D s :=
      ((Real.continuousAt_rpow_const s c1 (Or.inl hs.ne')).neg.mul
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))).add
        (continuousAt_const.mul hcontQ)
    exact Filter.inter_mem h1
      (Filter.inter_mem h2 (hcontD.preimage_mem_nhds (isOpen_ne.mem_nhds hDs)))
  have hd2 : ∀ s : ℝ, 0 < s → 0 < a * s - 1 → D s ≠ 0 →
      let M := -(c1 * (1 + c1) * P s *
        (a * s * (a * s - 1) * P s + K * (a * s + c1) * Q s))
      let M' := -(c1 * (1 + c1) * (c1 * P s / s) *
          (a * s * (a * s - 1) * P s + K * (a * s + c1) * Q s) +
        c1 * (1 + c1) * P s *
          ((a * (a * s - 1) + a * s * a) * P s + a * s * (a * s - 1) * (c1 * P s / s) +
            K * a * Q s + K * (a * s + c1) * (a * (c1 + 1) * Q s / (a * s - 1))))
      let D' := -(c1 * P s / s) * (1 + c1 - a * s) + a * P s +
        K * (a * (c1 + 1) * Q s / (a * s - 1))
      let B := s * (a * s - 1) * D s ^ 2
      let B' := ((a * s - 1) + s * a) * D s ^ 2 + s * (a * s - 1) * (2 * D s * D')
      deriv (deriv (g_A1_3 a c1 c2)) s = (M' * B - M * B') / B ^ 2 := by
    intro s hs has1 hDs
    have hev : deriv (g_A1_3 a c1 c2) =ᶠ[nhds s] fun t ↦
        -(c1 * (1 + c1) * P t * (a * t * (a * t - 1) * P t + K * (a * t + c1) * Q t)) /
          (t * (a * t - 1) * D t ^ 2) := by
      filter_upwards [hopen.mem_nhds ⟨hs, has1, hDs⟩] with t ⟨ht, hat, hDt⟩
      exact hd1 t ht hat hDt
    have hlin1 : HasDerivAt (fun t ↦ a * t - 1) a s :=
      hasDerivAt_of_eq (((hasDerivAt_id' s).const_mul a).sub (hasDerivAt_const s (1 : ℝ)))
        (fun _ ↦ rfl) (by ring)
    have hlin2 : HasDerivAt (fun t ↦ a * t + c1) a s :=
      hasDerivAt_of_eq (((hasDerivAt_id' s).const_mul a).add (hasDerivAt_const s c1))
        (fun _ ↦ rfl) (by ring)
    have hlin3 : HasDerivAt (fun t ↦ a * t) a s :=
      hasDerivAt_of_eq ((hasDerivAt_id' s).const_mul a) (fun _ ↦ rfl) (mul_one _)
    have hterm1 : HasDerivAt (fun t ↦ a * t * (a * t - 1) * P t)
        ((a * (a * s - 1) + a * s * a) * P s + a * s * (a * s - 1) * (c1 * P s / s)) s :=
      hasDerivAt_of_eq ((hlin3.mul hlin1).mul (hP s hs)) (fun _ ↦ rfl)
        (by simp only [Pi.mul_apply])
    have hterm2 : HasDerivAt (fun t ↦ K * (a * t + c1) * Q t)
        (K * a * Q s + K * (a * s + c1) * (a * (c1 + 1) * Q s / (a * s - 1))) s :=
      hasDerivAt_of_eq ((hlin2.const_mul K).mul (hQ s has1)) (fun _ ↦ rfl) (by ring)
    have hM : HasDerivAt
        (fun t ↦ -(c1 * (1 + c1) * P t * (a * t * (a * t - 1) * P t + K * (a * t + c1) * Q t)))
        (-(c1 * (1 + c1) * (c1 * P s / s) *
            (a * s * (a * s - 1) * P s + K * (a * s + c1) * Q s) +
          c1 * (1 + c1) * P s *
            ((a * (a * s - 1) + a * s * a) * P s + a * s * (a * s - 1) * (c1 * P s / s) +
              K * a * Q s + K * (a * s + c1) * (a * (c1 + 1) * Q s / (a * s - 1))))) s :=
      hasDerivAt_of_eq ((((hP s hs).const_mul (c1 * (1 + c1))).mul (hterm1.add hterm2)).neg)
        (fun _ ↦ rfl) (by simp only [Pi.add_apply]; ring)
    have hB : HasDerivAt (fun t ↦ t * (a * t - 1) * D t ^ 2)
        (((a * s - 1) + s * a) * D s ^ 2 +
          s * (a * s - 1) * (2 * D s * (-(c1 * P s / s) * (1 + c1 - a * s) + a * P s +
            K * (a * (c1 + 1) * Q s / (a * s - 1))))) s :=
      hasDerivAt_of_eq (((hasDerivAt_id' s).mul hlin1).mul ((hD' s hs has1).pow 2))
        (fun _ ↦ rfl)
        (by simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat]; ring)
    have hBne : s * (a * s - 1) * D s ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero hs.ne' has1.ne') (pow_ne_zero 2 hDs)
    have hq := hasDerivAt_of_eq (hM.div hB hBne) (fun _ ↦ rfl) rfl
    exact (hq.congr_of_eventuallyEq hev).deriv
  rw [isReducedODESolution_iff]
  refine ⟨hopen, ?_, ?_⟩
  · intro s ⟨hs, has1, hDs⟩
    have hcdP : ContDiffAt ℝ 2 P s := Real.contDiffAt_rpow_const (n := 2) (Or.inl hs.ne')
    have hcdQ : ContDiffAt ℝ 2 Q s :=
      (Real.contDiffAt_rpow_const (n := 2) (Or.inl has1.ne')).comp s
        ((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const)
    have hcdD : ContDiffAt ℝ 2 D s :=
      (hcdP.neg.mul (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id))).add
        (contDiffAt_const.mul hcdQ)
    exact (contDiffAt_const.mul hcdP).div hcdD hDs
  · intro s ⟨hs, has1, hDs⟩
    rw [ode_A1_3_def, g_A1_3_apply, hd1 s hs has1 hDs, hd2 s hs has1 hDs]
    have hD_eq : -(s ^ c1) * (1 + c1 - a * s) + a * c1 * c2 * (1 + c1) * (a * s - 1) ^ (c1 + 1) =
        D s := rfl
    rw [hD_eq]
    set Pv : ℝ := P s
    set Qv : ℝ := Q s
    set Dv : ℝ := D s
    have hDv_def : Dv = -Pv * (1 + c1 - a * s) + K * Qv := rfl
    have hPv_eq : s ^ c1 = Pv := rfl
    rw [hPv_eq]
    have hDv : Dv ≠ 0 := hDs
    field_simp
    rw [hDv_def]
    ring

/-- Table 5 (`A^1_3`, repaired for general `a`): `u_A1_3 a c1 c2` is a `C²` solution of the 2D
Ricci flow PDE on its natural open domain. -/
theorem table5_A1_3_solution (a c1 c2 : ℝ) :
    IsRicciFlow2DSolution
      { p : ℝ × ℝ × ℝ |
        0 < p.1 ∧ 0 < p.2.1 ∧ Real.log p.2.1 - a * Real.log p.1 ≠ 0 ∧
        let s := (p.2.2 - Real.log p.1) / (Real.log p.2.1 - a * Real.log p.1)
        0 < s ∧ 0 < a * s - 1 ∧
        -(s ^ c1) * (1 + c1 - a * s) +
          a * c1 * c2 * (1 + c1) * (a * s - 1) ^ (c1 + 1) ≠ 0 }
      (u_A1_3 a c1 c2) := by
  have hlift :=
    table3_row3_solution a (table4_A1_3_solution a (isReducedODESolution_g_A1_3 a c1 c2))
  have hdom_eq :
      { p : ℝ × ℝ × ℝ |
        0 < p.1 ∧ 0 < p.2.1 ∧ Real.log p.2.1 - a * Real.log p.1 ≠ 0 ∧
        let s := (p.2.2 - Real.log p.1) / (Real.log p.2.1 - a * Real.log p.1)
        0 < s ∧ 0 < a * s - 1 ∧
        -(s ^ c1) * (1 + c1 - a * s) +
          a * c1 * c2 * (1 + c1) * (a * s - 1) ^ (c1 + 1) ≠ 0 } =
      { p : ℝ × ℝ × ℝ | 0 < p.1 ∧
        (p.2.1 / p.1 ^ a, p.2.2 - Real.log p.1) ∈
          { q : ℝ × ℝ | 0 < q.1 ∧ Real.log q.1 ≠ 0 ∧
            q.2 / Real.log q.1 ∈
              { s : ℝ | 0 < s ∧ 0 < a * s - 1 ∧
                -(s ^ c1) * (1 + c1 - a * s) +
                  a * c1 * c2 * (1 + c1) * (a * s - 1) ^ (c1 + 1) ≠ 0 } } } := by
    ext ⟨x, y, t⟩
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hy, hl, hs, has1, hD⟩
      rw [log_div_rpow a hx hy]
      exact ⟨hx, div_pos hy (Real.rpow_pos_of_pos hx a), hl, hs, has1, hD⟩
    · rintro ⟨hx, hz, hl, hs, has1, hD⟩
      have hy : 0 < y := (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos hx a)).mp hz
      rw [log_div_rpow a hx hy] at hl hs has1 hD
      exact ⟨hx, hy, hl, hs, has1, hD⟩
  rw [hdom_eq]
  refine hlift.congr ?_
  rintro ⟨x, y, t⟩ ⟨hx, hz, _, _, _, _⟩
  have hy : 0 < y := (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos hx a)).mp hz
  rw [u_A1_3_apply, log_div_rpow a hx hy, rpow_neg_add_one a hx]
  field_simp

/-- When `a = 1`, the literal published Table 5 expression `u_A1_3_paper 1 c1 c2` agrees with the
repaired solution `u_A1_3 1 c1 c2` on `0 < x ∧ 0 < y`. -/
theorem table5_A1_3_paper_eq_of_a_eq_one (c1 c2 : ℝ) {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) :
    u_A1_3_paper 1 c1 c2 x y t = u_A1_3 1 c1 c2 x y t := by
  rw [u_A1_3_paper_apply, u_A1_3_apply, g_A1_3_apply, Real.log_div hy.ne' hx.ne']
  simp only [one_mul, div_div]
  congr 1
  ring

/-- When `a = 1`, the literal published Table 5 expression `u_A1_3_paper 1 c1 c2` solves Eq. (2). -/
theorem table5_A1_3_paper_solution_a_eq_one (c1 c2 : ℝ) :
    IsRicciFlow2DSolution
      { p : ℝ × ℝ × ℝ |
        0 < p.1 ∧ 0 < p.2.1 ∧ Real.log p.2.1 - 1 * Real.log p.1 ≠ 0 ∧
        let s := (p.2.2 - Real.log p.1) / (Real.log p.2.1 - 1 * Real.log p.1)
        0 < s ∧ 0 < 1 * s - 1 ∧
        -(s ^ c1) * (1 + c1 - 1 * s) +
          1 * c1 * c2 * (1 + c1) * (1 * s - 1) ^ (c1 + 1) ≠ 0 }
      (u_A1_3_paper 1 c1 c2) :=
  (table5_A1_3_solution 1 c1 c2).congr fun ⟨_, _, _⟩ hp ↦
    (table5_A1_3_paper_eq_of_a_eq_one c1 c2 hp.1 hp.2.1).symm

/-- Formalization Note 4 (`A^1_3`) disproof: for `a = 2, c1 = 1, c2 = 0`, the literal published
Table 5 formula `u_A1_3_paper 2 1 0` evaluates `ricciFlow2DOp` to `-(Real.exp 1 ^ 3)⁻¹ ≠ 0` at
`(1, e, 2)` and therefore does not solve the 2D Ricci flow PDE on any open neighborhood of
`(1, e, 2)`. -/
theorem counterexample_table5_A1_3_paper :
    ricciFlow2DOp (u_A1_3_paper 2 1 0) 1 (Real.exp 1) 2 = -(Real.exp 1 ^ 3)⁻¹ ∧
    ricciFlow2DOp (u_A1_3_paper 2 1 0) 1 (Real.exp 1) 2 ≠ 0 ∧
    ∀ U : Set (ℝ × ℝ × ℝ), (1, Real.exp 1, 2) ∈ U →
      ¬ IsRicciFlow2DSolution U (u_A1_3_paper 2 1 0) := by
  let v : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ (x * y * (t - Real.log y))⁻¹
  have hev : uncurry3 (u_A1_3_paper 2 1 0) =ᶠ[nhds (1, Real.exp 1, 2)] uncurry3 v := by
    have h1 : { p : ℝ × ℝ × ℝ | 0 < p.1 } ∈ nhds (1, Real.exp 1, 2) :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds (by norm_num)
    have h2 : { p : ℝ × ℝ × ℝ | 0 < p.2.1 } ∈ nhds (1, Real.exp 1, 2) :=
      isOpen_pos_y.mem_nhds (Real.exp_pos 1)
    have hcLogY : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ Real.log p.2.1) (1, Real.exp 1, 2) :=
      continuousAt_log_y3 (p := (1, Real.exp 1, 2)) (Real.exp_pos 1)
    have hcLogX : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ Real.log p.1) (1, Real.exp 1, 2) :=
      continuousAt_log_x3 (p := (1, Real.exp 1, 2)) zero_lt_one
    have hcDiff : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ Real.log p.2.1 - Real.log p.1)
        (1, Real.exp 1, 2) := hcLogY.sub hcLogX
    have hcNum : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2 - Real.log p.1)
        (1, Real.exp 1, 2) := (continuous_snd.comp continuous_snd).continuousAt.sub hcLogX
    have hcTLogY : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2 - Real.log p.2.1)
        (1, Real.exp 1, 2) := (continuous_snd.comp continuous_snd).continuousAt.sub hcLogY
    have h3 : { p : ℝ × ℝ × ℝ | Real.log p.2.1 - Real.log p.1 ≠ 0 } ∈ nhds (1, Real.exp 1, 2) :=
      hcDiff.preimage_mem_nhds (isOpen_ne.mem_nhds (by simp))
    have h4 : { p : ℝ × ℝ × ℝ | p.2.2 - Real.log p.1 ≠ 0 } ∈ nhds (1, Real.exp 1, 2) :=
      hcNum.preimage_mem_nhds (isOpen_ne.mem_nhds (by simp))
    have h5 : { p : ℝ × ℝ × ℝ | p.2.2 - Real.log p.2.1 ≠ 0 } ∈ nhds (1, Real.exp 1, 2) :=
      hcTLogY.preimage_mem_nhds (isOpen_ne.mem_nhds (by simp; norm_num))
    filter_upwards [h1, h2, h3, h4, h5] with ⟨x, y, t⟩ hx hy hlyx htx htly
    simp only [uncurry3_apply, u_A1_3_paper_apply, v, Real.rpow_one, mul_zero, zero_mul, add_zero]
    rw [Real.log_div hy.ne' hx.ne']
    have hne : Real.log y - Real.log x ≠ 0 := hlyx
    have hne2 : t - Real.log x ≠ 0 := htx
    have hne3 : t - Real.log y ≠ 0 := htly
    have hden : -((t - Real.log x) / (Real.log y - Real.log x)) *
        (1 + 1 - (2 * t - 2 * Real.log x) / (Real.log y - Real.log x)) =
        2 * (t - Real.log x) * (t - Real.log y) / (Real.log y - Real.log x) ^ 2 := by
      field_simp
      ring
    rw [hden]
    field_simp
    norm_num
  have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have hv_val : v 1 (Real.exp 1) 2 = (Real.exp 1)⁻¹ := by
    simp [v]; norm_num
  have hv_t : partialT v 1 (Real.exp 1) 2 = -(Real.exp 1)⁻¹ := by
    rw [partialT_def]
    have hlin : HasDerivAt (fun t' : ℝ ↦ (1 : ℝ) * Real.exp 1 * (t' - Real.log (Real.exp 1)))
        (Real.exp 1) 2 :=
      hasDerivAt_of_eq
        (((hasDerivAt_id' (2 : ℝ)).sub (hasDerivAt_const 2 (Real.log (Real.exp 1)))).const_mul
          ((1 : ℝ) * Real.exp 1))
        (fun _ ↦ rfl) (by ring)
    exact deriv_of_hasDerivAt (hlin.inv (by simp [he]; norm_num)) (fun _ ↦ rfl)
      (by simp only [Real.log_exp]; field_simp; ring)
  have hv_x : ∀ y' : ℝ, 0 < y' → 2 - Real.log y' ≠ 0 →
      partialX v 1 y' 2 = -(y' * (2 - Real.log y'))⁻¹ := by
    intro y' hy' hty'
    rw [partialX_def]
    have hlin : HasDerivAt (fun x' : ℝ ↦ x' * y' * (2 - Real.log y'))
        (y' * (2 - Real.log y')) 1 :=
      hasDerivAt_of_eq (((hasDerivAt_id' (1 : ℝ)).mul_const y').mul_const (2 - Real.log y'))
        (fun _ ↦ rfl) (by ring)
    exact deriv_of_hasDerivAt (hlin.inv (by simp [hy'.ne', hty'])) (fun _ ↦ rfl)
      (by field_simp)
  have hv_y : partialY v 1 (Real.exp 1) 2 = 0 := by
    rw [partialY_def]
    have hden : HasDerivAt (fun y' : ℝ ↦ (1 : ℝ) * y' * (2 - Real.log y')) 0 (Real.exp 1) :=
      hasDerivAt_of_eq
        (((hasDerivAt_id' (Real.exp 1)).const_mul (1 : ℝ)).mul
          ((hasDerivAt_const (Real.exp 1) (2 : ℝ)).sub (Real.hasDerivAt_log he)))
        (fun _ ↦ rfl)
        (by simp only [Pi.sub_apply, Real.log_exp]; field_simp; ring)
    exact deriv_of_hasDerivAt (hden.inv (by simp [he]; norm_num)) (fun _ ↦ rfl) (by simp)
  have hv_xy : partialXY v 1 (Real.exp 1) 2 = 0 := by
    rw [partialXY_def]
    have hevX : (fun y' ↦ partialX v 1 y' 2) =ᶠ[nhds (Real.exp 1)]
        fun y' ↦ -(y' * (2 - Real.log y'))⁻¹ := by
      have hpos : { y' : ℝ | 0 < y' } ∈ nhds (Real.exp 1) :=
        (isOpen_lt continuous_const continuous_id).mem_nhds (Real.exp_pos 1)
      have hcont : ContinuousAt (fun y' : ℝ ↦ 2 - Real.log y') (Real.exp 1) :=
        continuousAt_const.sub (Real.continuousAt_log he)
      have hne : { y' : ℝ | 2 - Real.log y' ≠ 0 } ∈ nhds (Real.exp 1) :=
        hcont.preimage_mem_nhds (isOpen_ne.mem_nhds (by simp; norm_num))
      filter_upwards [hpos, hne] with y' hy' hty'
      exact hv_x y' hy' hty'
    have hden : HasDerivAt (fun y' : ℝ ↦ y' * (2 - Real.log y')) 0 (Real.exp 1) :=
      hasDerivAt_of_eq
        ((hasDerivAt_id' (Real.exp 1)).mul
          ((hasDerivAt_const (Real.exp 1) (2 : ℝ)).sub (Real.hasDerivAt_log he)))
        (fun _ ↦ rfl)
        (by simp only [Pi.sub_apply, Real.log_exp]; field_simp; ring)
    have hinv := hasDerivAt_of_eq (hden.inv (by simp [he]; norm_num)).neg (fun _ ↦ rfl)
      (w := 0) (by simp)
    exact (hinv.congr_of_eventuallyEq hevX).deriv
  have heval : ricciFlow2DOp (u_A1_3_paper 2 1 0) 1 (Real.exp 1) 2 = -(Real.exp 1 ^ 3)⁻¹ := by
    rw [ricciFlow2DOp_congr_of_eventuallyEq hev, ricciFlow2DOp_def, hv_val, hv_t, hv_y, hv_xy]
    field_simp
    ring
  have hne : ricciFlow2DOp (u_A1_3_paper 2 1 0) 1 (Real.exp 1) 2 ≠ 0 := by
    rw [heval]
    exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 3 he))
  exact ⟨heval, hne, fun U hmem ↦ not_isRicciFlow2DSolution_of_op_ne_zero hmem hne⟩

/-! ### Entry 8: `A^2_3` (`main.tex:361`) -/

/-- Table 5 (`A^2_3`) reduced ODE solution `g(s) = c₂ s^{c₁}`. -/
noncomputable def g_A2_3 (c1 c2 s : ℝ) : ℝ :=
  c2 * s ^ c1

@[simp] theorem g_A2_3_apply (c1 c2 s : ℝ) : g_A2_3 c1 c2 s = c2 * s ^ c1 := by rfl

/-- General-`a` 2D Ricci flow solution for `A^2_3`: `u(x, y, t) = (c₂ / x^{a+1}) (y / x^a)^{c₁}`. -/
noncomputable def u_A2_3 (a c1 c2 x y _t : ℝ) : ℝ :=
  (c2 / x ^ (a + 1)) * (y / x ^ a) ^ c1

@[simp] theorem u_A2_3_apply (a c1 c2 x y t : ℝ) :
    u_A2_3 a c1 c2 x y t = (c2 / x ^ (a + 1)) * (y / x ^ a) ^ c1 := by rfl

/-- Literal published Table 5 (`A^2_3`, `main.tex:361`) `a = 1` specialization:
`u(x, y, t) = (c₂ / x²) (y / x)^{c₁}`. -/
noncomputable def u_A2_3_literal (c1 c2 x y _t : ℝ) : ℝ :=
  (c2 / x ^ 2) * (y / x) ^ c1

@[simp] theorem u_A2_3_literal_apply (c1 c2 x y t : ℝ) :
    u_A2_3_literal c1 c2 x y t = (c2 / x ^ 2) * (y / x) ^ c1 := by rfl

/-- `g_A2_3 c1 c2` solves `ode_A2_3` on `{s | 0 < s}`. -/
theorem isReducedODESolution_g_A2_3 (c1 c2 : ℝ) :
    IsReducedODESolution ode_A2_3 { s : ℝ | 0 < s } (g_A2_3 c1 c2) := by
  have h := isReducedODESolution_g_A1_1 c1 c2
  rw [isReducedODESolution_iff] at h ⊢
  refine ⟨h.1, h.2.1, fun s hs ↦ ?_⟩
  rw [ode_A2_3_def]
  have h0 := h.2.2 s hs
  rw [ode_A1_1_def] at h0
  exact h0

/-- General-`a` Table 5 (`A^2_3`) solution: `u_A2_3 a c1 c2` is a `C²` solution of Eq. (2) on
`{p | 0 < p.1 ∧ 0 < p.2.1}`. -/
theorem table5_A2_3_solution (a c1 c2 : ℝ) :
    IsRicciFlow2DSolution { p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1 } (u_A2_3 a c1 c2) := by
  have hlift := table3_row3_solution a (table4_A2_3_solution a (isReducedODESolution_g_A2_3 c1 c2))
  refine ricciFlow2D_of_subset_congr hlift isOpen_pos_xy ?_ ?_
  · intro ⟨x, y, t⟩ ⟨hx, hy⟩
    exact ⟨hx, div_pos hy (Real.rpow_pos_of_pos hx a)⟩
  · intro ⟨x, y, t⟩ ⟨hx, _⟩
    dsimp only at hx ⊢
    rw [g_A2_3_apply, u_A2_3_apply, Real.rpow_neg hx.le, div_eq_mul_inv]
    ring

/-- Literal Table 5 (`A^2_3`, `main.tex:361`) `a = 1` solution: `u_A2_3_literal c1 c2` is a `C²`
solution of Eq. (2) on `{p | 0 < p.1 ∧ 0 < p.2.1}`. -/
theorem table5_A2_3_literal_solution (c1 c2 : ℝ) :
    IsRicciFlow2DSolution { p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1 } (u_A2_3_literal c1 c2) := by
  refine (table5_A2_3_solution 1 c1 c2).congr ?_
  intro ⟨x, y, t⟩ _
  rw [u_A2_3_apply, u_A2_3_literal_apply, Real.rpow_one, show (1 : ℝ) + 1 = 2 by norm_num,
    Real.rpow_two]

/-! ### Entry 9: `A^3_3` (`main.tex:363`) -/

/-- Table 5 (`A^3_3`) reduced ODE solution `g(s) = c₁`. -/
def g_A3_3 (c1 _s : ℝ) : ℝ := c1

@[simp] theorem g_A3_3_apply (c1 s : ℝ) : g_A3_3 c1 s = c1 := by rfl

/-- Table 5 (`A^3_3`) 2D Ricci flow solution `u(x, y, t) = c₁ / (y x)`. -/
noncomputable def u_A3_3 (c1 x y _t : ℝ) : ℝ :=
  c1 / (y * x)

@[simp] theorem u_A3_3_apply (c1 x y t : ℝ) : u_A3_3 c1 x y t = c1 / (y * x) := by rfl

/-- `g_A3_3 c1` solves `ode_A3_3` on `Set.univ`. -/
theorem isReducedODESolution_g_A3_3 (c1 : ℝ) :
    IsReducedODESolution ode_A3_3 Set.univ (g_A3_3 c1) := by
  rw [isReducedODESolution_iff]
  refine ⟨isOpen_univ, fun _ _ ↦ contDiffAt_const, fun s _ ↦ ?_⟩
  rw [ode_A3_3_def, show deriv (g_A3_3 c1) s = 0 from (hasDerivAt_const s c1).deriv, mul_zero]

/-- Table 5 (`A^3_3`, `main.tex:363`): `u_A3_3 c1` is a `C²` solution of the 2D Ricci flow PDE on
`{p | 0 < p.1 ∧ p.2.1 ≠ 0}` via the `A^3_3` similarity reduction. -/
theorem table5_A3_3_solution (c1 : ℝ) :
    IsRicciFlow2DSolution { p : ℝ × ℝ × ℝ | 0 < p.1 ∧ p.2.1 ≠ 0 } (u_A3_3 c1) := by
  have hlift := table3_row3_solution 1 (table4_A3_3_solution 1 (isReducedODESolution_g_A3_3 c1))
  have hopen : IsOpen { p : ℝ × ℝ × ℝ | 0 < p.1 ∧ p.2.1 ≠ 0 } :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_ne.preimage (continuous_fst.comp continuous_snd))
  refine ricciFlow2D_of_subset_congr hlift hopen ?_ ?_
  · intro ⟨x, y, t⟩ ⟨hx, hy⟩
    exact ⟨hx, div_ne_zero hy (Real.rpow_pos_of_pos hx 1).ne', trivial⟩
  · intro ⟨x, y, t⟩ ⟨hx, hy⟩
    dsimp only at hx hy ⊢
    rw [g_A3_3_apply, u_A3_3_apply, Real.rpow_one,
      show -(1 + 1 : ℝ) = -2 by norm_num, Real.rpow_neg hx.le, Real.rpow_two]
    field_simp

/-- Extension of `table5_A3_3_solution` to the full nonzero domain `{p | p.1 ≠ 0 ∧ p.2.1 ≠ 0}`. -/
theorem table5_A3_3_solution_ne_zero (c1 : ℝ) :
    IsRicciFlow2DSolution { p : ℝ × ℝ × ℝ | p.1 ≠ 0 ∧ p.2.1 ≠ 0 } (u_A3_3 c1) := by
  have hopen : IsOpen { p : ℝ × ℝ × ℝ | p.1 ≠ 0 ∧ p.2.1 ≠ 0 } :=
    (isOpen_ne.preimage continuous_fst).inter
      (isOpen_ne.preimage (continuous_fst.comp continuous_snd))
  rw [isRicciFlow2DSolution_iff]
  refine ⟨hopen, ?_, ?_⟩
  · intro ⟨x, y, t⟩ ⟨hx, hy⟩
    have hfun : uncurry3 (u_A3_3 c1) = fun p : ℝ × ℝ × ℝ ↦ c1 / (p.2.1 * p.1) := by
      funext ⟨_, _, _⟩; rw [uncurry3_apply, u_A3_3_apply]
    rw [hfun]
    exact contDiffAt_const.div
      ((contDiffAt_fst.comp (x, y, t) contDiffAt_snd).mul contDiffAt_fst) (mul_ne_zero hy hx)
  · intro ⟨x, y, t⟩ ⟨hx, hy⟩
    dsimp only at hx hy ⊢
    have hpx : ∀ y' : ℝ, y' ≠ 0 → partialX (u_A3_3 c1) x y' t = -c1 / (y' * x ^ 2) := by
      intro y' hy'
      rw [partialX_def]
      exact deriv_of_hasDerivAt
        ((hasDerivAt_const x c1).div ((hasDerivAt_id' x).const_mul y') (mul_ne_zero hy' hx))
        (fun x' ↦ u_A3_3_apply c1 x' y' t) (by field_simp; ring)
    have hpy : partialY (u_A3_3 c1) x y t = -c1 / (y ^ 2 * x) := by
      rw [partialY_def]
      exact deriv_of_hasDerivAt
        ((hasDerivAt_const y c1).div ((hasDerivAt_id' y).mul_const x) (mul_ne_zero hy hx))
        (fun y' ↦ u_A3_3_apply c1 x y' t) (by field_simp; ring)
    have hpt : partialT (u_A3_3 c1) x y t = 0 := by
      rw [partialT_def]
      exact (hasDerivAt_const t (c1 / (y * x))).deriv
    have hpxy : partialXY (u_A3_3 c1) x y t = c1 / (y ^ 2 * x ^ 2) := by
      rw [partialXY_def]
      have hev : (fun y' ↦ partialX (u_A3_3 c1) x y' t) =ᶠ[nhds y] fun y' ↦ -c1 / (y' * x ^ 2) := by
        filter_upwards [isOpen_ne.mem_nhds hy] with y' hy'
        exact hpx y' hy'
      have h := hasDerivAt_of_eq
        ((hasDerivAt_const y (-c1)).div ((hasDerivAt_id' y).mul_const (x ^ 2))
          (mul_ne_zero hy (pow_ne_zero 2 hx)))
        (fun _ ↦ rfl) (w := c1 / (y ^ 2 * x ^ 2)) (by field_simp; ring)
      exact (h.congr_of_eventuallyEq hev).deriv
    rw [ricciFlow2DOp_def, u_A3_3_apply, hpx y hy, hpy, hpt, hpxy]
    field_simp
    ring

/-! ### Entry 10: `A^1_4` (`main.tex:365`) and Formalization Note 4 Disproof -/

/-- Table 5 (`A^1_4`) reduced ODE solution `g(s) = -2 a s + c₁`. -/
def g_A1_4 (a c1 s : ℝ) : ℝ :=
  -2 * a * s + c1

@[simp] theorem g_A1_4_apply (a c1 s : ℝ) : g_A1_4 a c1 s = -2 * a * s + c1 := by rfl

/-- Repaired Table 5 (`A^1_4`) 2D Ricci flow solution for general `a`:
`u(x, y, t) = (-2 a t + c₁) / (x y (4 - 4 (ln y - a ln x) + (ln y - a ln x)²))`. -/
noncomputable def u_A1_4 (a c1 x y t : ℝ) : ℝ :=
  (-2 * a * t + c1) /
    (x * y * (4 - 4 * (Real.log y - a * Real.log x) + (Real.log y - a * Real.log x) ^ 2))

@[simp] theorem u_A1_4_apply (a c1 x y t : ℝ) :
    u_A1_4 a c1 x y t =
      (-2 * a * t + c1) /
        (x * y * (4 - 4 * (Real.log y - a * Real.log x) +
          (Real.log y - a * Real.log x) ^ 2)) := by rfl

/-- Literal published Table 5 (`A^1_4`, `main.tex:365`) expression using `ln(y / x)` instead of
`ln y - a ln x`. -/
noncomputable def u_A1_4_paper (a c1 x y t : ℝ) : ℝ :=
  (-2 * a * t + c1) / (x * y * (4 - 4 * Real.log (y / x) + Real.log (y / x) ^ 2))

@[simp] theorem u_A1_4_paper_apply (a c1 x y t : ℝ) :
    u_A1_4_paper a c1 x y t =
      (-2 * a * t + c1) / (x * y * (4 - 4 * Real.log (y / x) + Real.log (y / x) ^ 2)) := by rfl

/-- `g_A1_4 a c1` solves `ode_A1_4 a` on `Set.univ`. -/
theorem isReducedODESolution_g_A1_4 (a c1 : ℝ) :
    IsReducedODESolution (ode_A1_4 a) Set.univ (g_A1_4 a c1) := by
  rw [isReducedODESolution_iff]
  refine ⟨isOpen_univ, fun _ _ ↦ (contDiffAt_const.mul contDiffAt_id).add contDiffAt_const, ?_⟩
  intro s _
  have hd : deriv (g_A1_4 a c1) s = -2 * a :=
    deriv_of_hasDerivAt (((hasDerivAt_id' s).const_mul (-2 * a)).add (hasDerivAt_const s c1))
      (fun t ↦ g_A1_4_apply a c1 t) (by ring)
  rw [ode_A1_4_def, hd]
  ring

/-- Table 5 (`A^1_4`, repaired for general `a`): `u_A1_4 a c1` is a `C²` solution of Eq. (2) on
`{p | 0 < p.1 ∧ 0 < p.2.1 ∧ 4 - 4 * (ln p.2.1 - a * ln p.1) + (ln p.2.1 - a * ln p.1)² ≠ 0}`. -/
theorem table5_A1_4_solution (a c1 : ℝ) :
    IsRicciFlow2DSolution
      { p : ℝ × ℝ × ℝ |
        0 < p.1 ∧ 0 < p.2.1 ∧
        4 - 4 * (Real.log p.2.1 - a * Real.log p.1) +
          (Real.log p.2.1 - a * Real.log p.1) ^ 2 ≠ 0 }
      (u_A1_4 a c1) := by
  have hlift := table3_row4_solution a (table4_A1_4_solution a (isReducedODESolution_g_A1_4 a c1))
  have hopen : IsOpen
      { p : ℝ × ℝ × ℝ |
        0 < p.1 ∧ 0 < p.2.1 ∧
        4 - 4 * (Real.log p.2.1 - a * Real.log p.1) +
          (Real.log p.2.1 - a * Real.log p.1) ^ 2 ≠ 0 } := by
    rw [isOpen_iff_mem_nhds]
    intro p ⟨hx, hy, hP⟩
    have hcL : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ Real.log q.2.1 - a * Real.log q.1) p :=
      (continuousAt_log_y3 hy).sub (continuousAt_const.mul (continuousAt_log_x3 hx))
    have hcP : ContinuousAt
        (fun q : ℝ × ℝ × ℝ ↦
          4 - 4 * (Real.log q.2.1 - a * Real.log q.1) +
            (Real.log q.2.1 - a * Real.log q.1) ^ 2) p :=
      (continuousAt_const.sub (continuousAt_const.mul hcL)).add (hcL.pow 2)
    exact Filter.inter_mem ((isOpen_lt continuous_const continuous_fst).mem_nhds hx)
      (Filter.inter_mem (isOpen_pos_y.mem_nhds hy) (hcP.preimage_mem_nhds (isOpen_ne.mem_nhds hP)))
  refine ricciFlow2D_of_subset_congr hlift hopen ?_ ?_
  · intro ⟨x, y, t⟩ ⟨hx, hy, hP⟩
    refine ⟨hx, div_pos hy (Real.rpow_pos_of_pos hx a), ?_, trivial⟩
    rw [log_div_rpow a hx hy]
    have heq : 4 - (Real.log y - a * Real.log x) * (4 - (Real.log y - a * Real.log x)) =
        4 - 4 * (Real.log y - a * Real.log x) + (Real.log y - a * Real.log x) ^ 2 := by ring
    rwa [heq]
  · intro ⟨x, y, t⟩ ⟨hx, hy, hP⟩
    dsimp only at hx hy hP ⊢
    rw [g_A1_4_apply, u_A1_4_apply, log_div_rpow a hx hy, rpow_neg_add_one a hx]
    have heq : 4 - (Real.log y - a * Real.log x) * (4 - (Real.log y - a * Real.log x)) =
        4 - 4 * (Real.log y - a * Real.log x) + (Real.log y - a * Real.log x) ^ 2 := by ring
    rw [heq]
    field_simp

/-- When `a = 1`, `u_A1_4_paper 1 c1` agrees with `u_A1_4 1 c1` on `0 < x ∧ 0 < y` and solves
Eq. (2). -/
theorem table5_A1_4_paper_solution_a_eq_one (c1 : ℝ) :
    IsRicciFlow2DSolution
      { p : ℝ × ℝ × ℝ |
        0 < p.1 ∧ 0 < p.2.1 ∧
        4 - 4 * (Real.log p.2.1 - 1 * Real.log p.1) +
          (Real.log p.2.1 - 1 * Real.log p.1) ^ 2 ≠ 0 }
      (u_A1_4_paper 1 c1) := by
  refine (table5_A1_4_solution 1 c1).congr ?_
  intro ⟨x, y, t⟩ ⟨hx, hy, _⟩
  rw [u_A1_4_apply, u_A1_4_paper_apply, Real.log_div hy.ne' hx.ne', one_mul]

/-- Formalization Note 4 (`A^1_4`) disproof: for `a = 2, c1 = 0`, the literal published Table 5
formula `u_A1_4_paper 2 0` evaluates `ricciFlow2DOp` to `-(1 / 2) ≠ 0` at `(1, 1, 1)` and
therefore does not solve the 2D Ricci flow PDE on any open neighborhood of `(1, 1, 1)`. -/
theorem counterexample_table5_A1_4_paper :
    ricciFlow2DOp (u_A1_4_paper 2 0) 1 1 1 = -(1 / 2) ∧
    ricciFlow2DOp (u_A1_4_paper 2 0) 1 1 1 ≠ 0 ∧
    ∀ U : Set (ℝ × ℝ × ℝ), (1, 1, 1) ∈ U →
      ¬ IsRicciFlow2DSolution U (u_A1_4_paper 2 0) := by
  have hev : uncurry3 (u_A1_4_paper 2 0) =ᶠ[nhds (1, 1, 1)]
      uncurry3 (fun x y t ↦ 2 * u_A1_4 1 0 x y t) := by
    filter_upwards [isOpen_pos_xy.mem_nhds ⟨zero_lt_one, zero_lt_one⟩] with ⟨x, y, t⟩ ⟨hx, hy⟩
    simp only [uncurry3_apply, u_A1_4_paper_apply, u_A1_4_apply, Real.log_div hy.ne' hx.ne',
      one_mul, add_zero]
    ring
  have hsol1 := table5_A1_4_solution 1 0
  rw [isRicciFlow2DSolution_iff] at hsol1
  have h0 : ricciFlow2DOp (u_A1_4 1 0) 1 1 1 = 0 :=
    hsol1.2.2 (1, 1, 1) ⟨zero_lt_one, zero_lt_one, by norm_num⟩
  have hv_val : u_A1_4 1 0 1 1 1 = -(1 / 2) := by
    simp only [u_A1_4_apply, Real.log_one]
    norm_num
  have hv_t : partialT (u_A1_4 1 0) 1 1 1 = -(1 / 2) := by
    rw [partialT_def]
    exact deriv_of_hasDerivAt (((hasDerivAt_id' (1 : ℝ)).const_mul (-2 : ℝ)).div_const 4)
      (fun t' ↦ by simp only [u_A1_4_apply, Real.log_one]; ring) (by norm_num)
  have heval : ricciFlow2DOp (u_A1_4_paper 2 0) 1 1 1 = -(1 / 2) := by
    rw [ricciFlow2DOp_congr_of_eventuallyEq hev, ricciFlow2DOp_const_mul, h0, hv_val, hv_t]
    norm_num
  have hne : ricciFlow2DOp (u_A1_4_paper 2 0) 1 1 1 ≠ 0 := by
    rw [heval]; norm_num
  exact ⟨heval, hne, fun U hmem ↦ not_isRicciFlow2DSolution_of_op_ne_zero hmem hne⟩

/-! ### Entry 11: `A^2_4` (`main.tex:367`) and Formalization Note 4 Disproof -/

/-- Table 5 (`A^2_4`) reduced ODE solution
`g(s) = (1 / (2 c₁ s)) (1 - tanh((ln s + c₂) / (2 √(a c₁)))²)`. -/
noncomputable def g_A2_4 (a c1 c2 s : ℝ) : ℝ :=
  (1 / (2 * c1 * s)) *
    (1 - Real.tanh ((Real.log s + c2) / (2 * Real.sqrt (a * c1))) ^ 2)

@[simp] theorem g_A2_4_apply (a c1 c2 s : ℝ) :
    g_A2_4 a c1 c2 s =
      (1 / (2 * c1 * s)) *
        (1 - Real.tanh ((Real.log s + c2) / (2 * Real.sqrt (a * c1))) ^ 2) := by rfl

/-- Repaired Table 5 (`A^2_4`) 2D Ricci flow solution for general `a`:
`u(x, y, t) = (t / (2 c₁ x y)) (1 - tanh((ln y - a ln x + c₂) / (2 √(a c₁)))²)`. -/
noncomputable def u_A2_4 (a c1 c2 x y t : ℝ) : ℝ :=
  (t / (2 * c1 * x * y)) *
    (1 - Real.tanh ((Real.log y - a * Real.log x + c2) / (2 * Real.sqrt (a * c1))) ^ 2)

@[simp] theorem u_A2_4_apply (a c1 c2 x y t : ℝ) :
    u_A2_4 a c1 c2 x y t =
      (t / (2 * c1 * x * y)) *
        (1 - Real.tanh
          ((Real.log y - a * Real.log x + c2) / (2 * Real.sqrt (a * c1))) ^ 2) := by rfl

/-- Literal published Table 5 (`A^2_4`, `main.tex:367`) expression using `ln y - ln x` instead of
`ln y - a ln x`. -/
noncomputable def u_A2_4_paper (a c1 c2 x y t : ℝ) : ℝ :=
  (t / (2 * c1 * x * y)) *
    (1 - Real.tanh ((Real.log y - Real.log x + c2) / (2 * Real.sqrt (a * c1))) ^ 2)

@[simp] theorem u_A2_4_paper_apply (a c1 c2 x y t : ℝ) :
    u_A2_4_paper a c1 c2 x y t =
      (t / (2 * c1 * x * y)) *
        (1 - Real.tanh ((Real.log y - Real.log x + c2) / (2 * Real.sqrt (a * c1))) ^ 2) := by rfl

/-- `g_A2_4 a c1 c2` solves the repaired ODE `ode_A2_4 a` on `{s | 0 < s}` whenever `0 < a * c1`. -/
theorem isReducedODESolution_g_A2_4 {a c1 : ℝ} (hac : 0 < a * c1) (c2 : ℝ) :
    IsReducedODESolution (ode_A2_4 a) { s : ℝ | 0 < s } (g_A2_4 a c1 c2) := by
  have hc1 : c1 ≠ 0 := right_ne_zero_of_mul hac.ne'
  have hr : Real.sqrt (a * c1) ≠ 0 := (Real.sqrt_pos.mpr hac).ne'
  have hr2 : Real.sqrt (a * c1) ^ 2 = a * c1 := Real.sq_sqrt hac.le
  let r : ℝ := Real.sqrt (a * c1)
  have hr' : r ≠ 0 := hr
  let θ : ℝ → ℝ := fun s ↦ (Real.log s + c2) / (2 * r)
  have hθ : ∀ s : ℝ, 0 < s → HasDerivAt θ (1 / (2 * r * s)) s := fun s hs ↦
    hasDerivAt_of_eq
      (((Real.hasDerivAt_log hs.ne').add (hasDerivAt_const s c2)).div_const (2 * r))
      (fun _ ↦ rfl) (by field_simp; ring)
  have hd1 : ∀ s : ℝ, 0 < s →
      deriv (g_A2_4 a c1 c2) s =
        -(1 - Real.tanh (θ s) ^ 2) * (r + Real.tanh (θ s)) / (2 * c1 * r * s ^ 2) := by
    intro s hs
    have h1 : HasDerivAt (fun t ↦ 1 / (2 * c1 * t)) (-(1 / (2 * c1 * s ^ 2))) s :=
      hasDerivAt_of_eq
        ((hasDerivAt_const s (1 : ℝ)).div ((hasDerivAt_id' s).const_mul (2 * c1))
          (mul_ne_zero (mul_ne_zero two_ne_zero hc1) hs.ne'))
        (fun _ ↦ rfl) (by field_simp; ring)
    have h2 : HasDerivAt (fun t ↦ 1 - Real.tanh (θ t) ^ 2)
        ((-2 * Real.tanh (θ s) * (1 - Real.tanh (θ s) ^ 2)) * (1 / (2 * r * s))) s :=
      hasDerivAt_of_eq ((hasDerivAt_sechSq (θ s)).comp s (hθ s hs)) (fun _ ↦ rfl) rfl
    exact deriv_of_hasDerivAt (h1.mul h2) (fun t ↦ g_A2_4_apply a c1 c2 t)
      (by field_simp; ring)
  have hd2 : ∀ s : ℝ, 0 < s →
      deriv (deriv (g_A2_4 a c1 c2)) s =
        (1 - Real.tanh (θ s) ^ 2) *
          (4 * r ^ 2 + 6 * r * Real.tanh (θ s) + 3 * Real.tanh (θ s) ^ 2 - 1) /
          (4 * c1 * r ^ 2 * s ^ 3) := by
    intro s hs
    have hev : deriv (g_A2_4 a c1 c2) =ᶠ[nhds s]
        fun t ↦ -(1 - Real.tanh (θ t) ^ 2) * (r + Real.tanh (θ t)) / (2 * c1 * r * t ^ 2) := by
      filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hs] with t ht
      exact hd1 t ht
    have hF1 : HasDerivAt (fun t ↦ -(1 - Real.tanh (θ t) ^ 2))
        (-((-2 * Real.tanh (θ s) * (1 - Real.tanh (θ s) ^ 2)) * (1 / (2 * r * s)))) s :=
      hasDerivAt_of_eq ((hasDerivAt_sechSq (θ s)).comp s (hθ s hs)).neg (fun _ ↦ rfl) rfl
    have hF2 : HasDerivAt (fun t ↦ r + Real.tanh (θ t))
        ((1 - Real.tanh (θ s) ^ 2) * (1 / (2 * r * s))) s :=
      hasDerivAt_of_eq ((hasDerivAt_const s r).add ((hasDerivAt_tanh (θ s)).comp s (hθ s hs)))
        (fun _ ↦ rfl) (zero_add _)
    have hden : HasDerivAt (fun t ↦ 2 * c1 * r * t ^ 2) (2 * c1 * r * (2 * s)) s :=
      hasDerivAt_of_eq ((hasDerivAt_pow 2 s).const_mul (2 * c1 * r)) (fun _ ↦ rfl)
        (by simp only [Nat.cast_ofNat]; ring)
    have hden_ne : 2 * c1 * r * s ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc1) hr') (pow_ne_zero 2 hs.ne')
    have hq := hasDerivAt_of_eq ((hF1.mul hF2).div hden hden_ne) (fun _ ↦ rfl)
      (w := (1 - Real.tanh (θ s) ^ 2) *
        (4 * r ^ 2 + 6 * r * Real.tanh (θ s) + 3 * Real.tanh (θ s) ^ 2 - 1) /
        (4 * c1 * r ^ 2 * s ^ 3))
      (by simp only [Pi.mul_apply]; field_simp; ring)
    exact (hq.congr_of_eventuallyEq hev).deriv
  rw [isReducedODESolution_iff]
  refine ⟨isOpen_lt continuous_const continuous_id, ?_, ?_⟩
  · intro s hs
    rw [Set.mem_ofPred_eq] at hs
    have hcdθ : ContDiffAt ℝ 2 θ s :=
      ((contDiffAt_id.log hs.ne').add contDiffAt_const).div_const _
    exact (contDiffAt_const.div (contDiffAt_const.mul contDiffAt_id)
        (mul_ne_zero (mul_ne_zero two_ne_zero hc1) hs.ne')).mul
      (contDiffAt_const.sub ((contDiff_tanh.contDiffAt.comp s hcdθ).pow 2))
  · intro s hs
    rw [Set.mem_ofPred_eq] at hs
    rw [ode_A2_4_def, g_A2_4_apply, hd1 s hs, hd2 s hs]
    have hθs : (Real.log s + c2) / (2 * Real.sqrt (a * c1)) = θ s := rfl
    rw [hθs]
    field_simp
    have hr2' : r ^ 2 = a * c1 := hr2
    rw [hr2']
    ring

/-- Table 5 (`A^2_4`, repaired for general `a`): `u_A2_4 a c1 c2` is a `C²` solution of Eq. (2) on
`{p | 0 < p.1 ∧ 0 < p.2.1}` whenever `0 < a * c1`. -/
theorem table5_A2_4_solution {a c1 : ℝ} (hac : 0 < a * c1) (c2 : ℝ) :
    IsRicciFlow2DSolution { p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1 } (u_A2_4 a c1 c2) := by
  have hc1 : c1 ≠ 0 := right_ne_zero_of_mul hac.ne'
  have hlift := table3_row4_solution a (table4_A2_4_solution a (isReducedODESolution_g_A2_4 hac c2))
  refine ricciFlow2D_of_subset_congr hlift isOpen_pos_xy ?_ ?_
  · intro ⟨x, y, t⟩ ⟨hx, hy⟩
    exact ⟨hx, div_pos hy (Real.rpow_pos_of_pos hx a)⟩
  · intro ⟨x, y, t⟩ ⟨hx, hy⟩
    dsimp only at hx hy ⊢
    rw [g_A2_4_apply, u_A2_4_apply, log_div_rpow a hx hy, rpow_neg_add_one a hx]
    field_simp

/-- When `a = 1` and `0 < c1`, `u_A2_4_paper 1 c1 c2` agrees with `u_A2_4 1 c1 c2` and solves
Eq. (2) on `{p | 0 < p.1 ∧ 0 < p.2.1}`. -/
theorem table5_A2_4_paper_solution_a_eq_one {c1 : ℝ} (hc1 : 0 < c1) (c2 : ℝ) :
    IsRicciFlow2DSolution { p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1 } (u_A2_4_paper 1 c1 c2) := by
  have hac : 0 < (1 : ℝ) * c1 := by simpa only [one_mul] using hc1
  refine (table5_A2_4_solution hac c2).congr ?_
  intro ⟨x, y, t⟩ _
  rw [u_A2_4_apply, u_A2_4_paper_apply, one_mul]

/-- Formalization Note 4 (`A^2_4`) disproof: for `a = 2, c1 = 1 / 2, c2 = 0`, the literal
published Table 5 formula `u_A2_4_paper 2 (1 / 2) 0` evaluates `ricciFlow2DOp` to `1 / 2 ≠ 0` at
`(1, 1, 1)` and therefore does not solve the 2D Ricci flow PDE on any open neighborhood of
`(1, 1, 1)`. -/
theorem counterexample_table5_A2_4_paper :
    ricciFlow2DOp (u_A2_4_paper 2 (1 / 2) 0) 1 1 1 = 1 / 2 ∧
    ricciFlow2DOp (u_A2_4_paper 2 (1 / 2) 0) 1 1 1 ≠ 0 ∧
    ∀ U : Set (ℝ × ℝ × ℝ), (1, 1, 1) ∈ U →
      ¬ IsRicciFlow2DSolution U (u_A2_4_paper 2 (1 / 2) 0) := by
  have hfun : u_A2_4_paper 2 (1 / 2) 0 = fun x y t ↦ 2 * u_A2_4 1 1 0 x y t := by
    funext x y t
    simp only [u_A2_4_paper_apply, u_A2_4_apply, one_mul, add_zero]
    have h2 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    rw [h2]
    ring
  have hsol1 := table5_A2_4_solution (a := 1) (c1 := 1) (by norm_num) 0
  rw [isRicciFlow2DSolution_iff] at hsol1
  have h0 : ricciFlow2DOp (u_A2_4 1 1 0) 1 1 1 = 0 :=
    hsol1.2.2 (1, 1, 1) ⟨zero_lt_one, zero_lt_one⟩
  have hv_val : u_A2_4 1 1 0 1 1 1 = 1 / 2 := by
    simp [u_A2_4_apply]
  have hv_t : partialT (u_A2_4 1 1 0) 1 1 1 = 1 / 2 := by
    rw [partialT_def]
    exact deriv_of_hasDerivAt ((hasDerivAt_id' (1 : ℝ)).div_const 2)
      (fun t' ↦ by simp [u_A2_4_apply]) rfl
  have heval : ricciFlow2DOp (u_A2_4_paper 2 (1 / 2) 0) 1 1 1 = 1 / 2 := by
    rw [hfun, ricciFlow2DOp_const_mul, h0, hv_val, hv_t]
    norm_num
  have hne : ricciFlow2DOp (u_A2_4_paper 2 (1 / 2) 0) 1 1 1 ≠ 0 := by
    rw [heval]; norm_num
  exact ⟨heval, hne, fun U hmem ↦ not_isRicciFlow2DSolution_of_op_ne_zero hmem hne⟩

end

end Papers.arxiv_1408_0242
