
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuil H. Georgoulis, Omar Lakkis,
   Charalambos G. Makridakis, Juha M. Virtanen, "A posteriori error estimates for leap-frog
   and cosine methods for second order evolution problems", arXiv:1411.7572 (v1),
   https://arxiv.org/abs/1411.7572, DOI: https://doi.org/10.1137/140996318. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections
   5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_1411_7572.OperatorAndGrid

/-!
# Continuous Model Problem and Staggered Reformulations of Leap-Frog and Cosine Methods

This module formalizes Sections 1 and 2 of Georgoulis, Lakkis, Makridakis, and Virtanen
(`arXiv:1411.7572v1`):

## Main declarations

- `IsWaveSolution`: solution `(u, v)` to the second-order linear evolution problem
  `u'' + A u = f` (`u' = v`, `v' + A u = f`, `u(0) = u₀`, `v(0) = v₀`).
- `I₀` and `I₀Tilde`: piecewise constant midpoint interpolators on `{(t^n, t^{n+1}]}` and
  `{(t^{n-1/2}, t^{n+1/2}]}`.
- `primalInterp`, `velInterp`, `midU`, `nodeV`, `staggeredU₁`, `staggeredV₁`: primal and
  staggered piecewise linear interpolants and their midpoint identities.
- `IsLeapFrogSeq`, `lfVel`, `lfResidualU`, `lfResidualV`: the explicit two-step leap-frog
  scheme, its ghost-step initialization, its staggered two-grid formulation, its staggered
  midpoint form, and its continuous perturbation form `U' - I₀ V₁ = R_V`,
  `V' + A I₀Tilde U₁ = I₀Tilde f + R_U`.
- `cosineRational`, `cosineRational_approx`: second-order rational approximation
  `r(x) = (1 + p₁ x²) / (1 + q₁ x²)` to `cos(x)` for `p₁ = q₁ - 1/2`.
- `IsCosineSeq` and Reformulations 1 and 2: staggered two-grid, staggered midpoint, and
  continuous perturbation forms for both cosine method formulations.

## Source correspondence

- Section 1 (lines 373–442): continuous wave problem Eq. (1.1), leap-frog
  scheme Eqs. (1.2)–(1.4), and cosine methods Eqs. (1.5)–(1.6).
- Section 2.1 (lines 476–577): leap-frog staggered system Eq. (2.3), midpoint
  identities Eq. (2.5), staggered midpoint equations Eq. (2.6), and
  continuous perturbation form Eq. (2.8).
- Section 2.2 (lines 579–648): cosine method Formulation 1
  (Eqs. (2.12)–(2.15)).
- Section 2.3 (lines 650–700): cosine method Formulation 2
  (Eqs. (2.18)–(2.20)).
-/

@[expose] public section

namespace Papers.arxiv_1411_7572

section ContinuousModel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Solution `(u, v)` to the linear second-order hyperbolic problem `u'' + A u = f` on `[0, T]`
written in first-order form `u' = v`, `v' + A u = f`, `u(0) = u₀`, `v(0) = v₀`. -/
structure IsWaveSolution (A : SelfAdjointPosDefOperator H) (T : ℝ) (f : ℝ → H)
    (u₀ : A.op.domain) (v₀ : H) (u : ℝ → A.op.domain) (v : ℝ → H) : Prop where
  /-- Initial displacement `u(0) = u₀`. -/
  init_pos : u 0 = u₀
  /-- Initial velocity `v(0) = v₀`. -/
  init_vel : v 0 = v₀
  /-- Displacement derivative `u'(t) = v(t)` on `[0, T]`. -/
  deriv_pos : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt (fun s ↦ (u s : H)) (v t) t
  /-- Velocity derivative `v'(t) = f(t) - A u(t)` on `[0, T]`. -/
  deriv_vel : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt v (f t - (A.op (u t) : H)) t

theorem IsWaveSolution.first_order_system {A : SelfAdjointPosDefOperator H} {T : ℝ}
    {f : ℝ → H} {u₀ : A.op.domain} {v₀ : H} {u : ℝ → A.op.domain} {v : ℝ → H}
    (hsol : IsWaveSolution A T f u₀ v₀ u v) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    HasDerivAt (fun s ↦ (u s : H) - v s) (v t - (f t - (A.op (u t) : H))) t :=
  (hsol.deriv_pos t ht).sub (hsol.deriv_vel t ht)

end ContinuousModel

section StaggeredInterpolants

/-- Piecewise constant midpoint interpolator `I₀` on `{(t^n, t^{n+1}]}`. -/
noncomputable def I₀ {α : Type*} (k : ℝ) (g : ℝ → α) (t : ℝ) : α :=
  pwConstMid 0 k g t

/-- Piecewise constant midpoint interpolator `I₀Tilde` on `{(t^{n-1/2}, t^{n+1/2}]}`. -/
noncomputable def I₀Tilde {α : Type*} (k : ℝ) (g : ℝ → α) (t : ℝ) : α :=
  pwConstMid (-k / 2) k g t

theorem gridNode_half_shift_midpoint (k : ℝ) (n : ℤ) :
    gridNode (-k / 2) k n + k / 2 = gridNode 0 k n := by
  simp only [gridNode_def]
  ring

theorem gridNode_half_shift_eq (k : ℝ) (n : ℤ) :
    gridNode (-k / 2) k n = gridNode (k / 2) k (n - 1) := by
  simp only [gridNode_def, Int.cast_sub, Int.cast_one]
  ring

theorem I₀_eq_on_Ioc {α : Type*} {k : ℝ} (hk : 0 < k) (g : ℝ → α) (n : ℤ) {t : ℝ}
    (ht : t ∈ Set.Ioc (gridNode 0 k n) (gridNode 0 k (n + 1))) :
    I₀ k g t = g (gridNode 0 k n + k / 2) :=
  pwConstMid_eq_on_Ioc hk g n ht

theorem I₀Tilde_eq_on_Ioc {α : Type*} {k : ℝ} (hk : 0 < k) (g : ℝ → α) (n : ℤ) {t : ℝ}
    (ht : t ∈ Set.Ioc (gridNode (-k / 2) k n) (gridNode (-k / 2) k (n + 1))) :
    I₀Tilde k g t = g (gridNode 0 k n) := by
  rw [I₀Tilde, pwConstMid_eq_on_Ioc hk g n ht, gridNode_half_shift_midpoint]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Midpoint displacement `U^{n+1/2} = (1/2) (U^{n+1} + U^n)`. -/
noncomputable def midU {A : SelfAdjointPosDefOperator H} (U : ℤ → A.op.domain) (n : ℤ) :
    A.op.domain :=
  (1 / 2 : ℝ) • (U (n + 1) + U n)

theorem midU_def {A : SelfAdjointPosDefOperator H} (U : ℤ → A.op.domain) (n : ℤ) :
    midU U n = (1 / 2 : ℝ) • (U (n + 1) + U n) :=
  rfl

/-- Nodal velocity `V^n = (1/2) (V^{n+1/2} + V^{n-1/2})`. -/
noncomputable def nodeV {A : SelfAdjointPosDefOperator H} (V : ℤ → A.op.domain) (n : ℤ) :
    A.op.domain :=
  (1 / 2 : ℝ) • (V n + V (n - 1))

theorem nodeV_def {A : SelfAdjointPosDefOperator H} (V : ℤ → A.op.domain) (n : ℤ) :
    nodeV V n = (1 / 2 : ℝ) • (V n + V (n - 1)) :=
  rfl

/-- Piecewise linear primal displacement interpolant `U(t)` on `{t^n}`. -/
noncomputable def primalInterp {A : SelfAdjointPosDefOperator H} (k : ℝ)
    (U : ℤ → A.op.domain) (t : ℝ) : H :=
  pwLinear 0 k (fun n ↦ (U n : H)) t

/-- Piecewise linear staggered velocity interpolant `V(t)` on `{t^{n+1/2}}`. -/
noncomputable def velInterp {A : SelfAdjointPosDefOperator H} (k : ℝ)
    (V : ℤ → A.op.domain) (t : ℝ) : H :=
  pwLinear (k / 2) k (fun n ↦ (V n : H)) t

/-- Staggered piecewise linear displacement interpolant `U₁(t)` on `{t^{n+1/2}}`. -/
noncomputable def staggeredU₁ {A : SelfAdjointPosDefOperator H} (k : ℝ)
    (U : ℤ → A.op.domain) (t : ℝ) : H :=
  pwLinear (-k / 2) k (fun n ↦ (midU U (n - 1) : H)) t

theorem staggeredU₁_def {A : SelfAdjointPosDefOperator H} (k : ℝ)
    (U : ℤ → A.op.domain) (t : ℝ) :
    staggeredU₁ k U t = pwLinear (-k / 2) k (fun n ↦ (midU U (n - 1) : H)) t :=
  rfl

/-- Staggered piecewise linear velocity interpolant `V₁(t)` on `{t^n}`. -/
noncomputable def staggeredV₁ {A : SelfAdjointPosDefOperator H} (k : ℝ)
    (V : ℤ → A.op.domain) (t : ℝ) : H :=
  pwLinear 0 k (fun n ↦ (nodeV V n : H)) t

theorem staggeredV₁_def {A : SelfAdjointPosDefOperator H} (k : ℝ)
    (V : ℤ → A.op.domain) (t : ℝ) :
    staggeredV₁ k V t = pwLinear 0 k (fun n ↦ (nodeV V n : H)) t :=
  rfl

theorem primalInterp_at_half_node {A : SelfAdjointPosDefOperator H} {k : ℝ} (hk : 0 < k)
    (U : ℤ → A.op.domain) (n : ℤ) :
    primalInterp k U (gridNode (k / 2) k n) = (midU U n : H) := by
  have hnode : gridNode (k / 2) k n = gridNode 0 k n + k / 2 := by
    simp only [gridNode_def]
    ring
  rw [primalInterp, hnode, pwLinear_at_midpoint hk, midU, add_comm]
  rfl

theorem velInterp_at_node {A : SelfAdjointPosDefOperator H} {k : ℝ} (hk : 0 < k)
    (V : ℤ → A.op.domain) (n : ℤ) :
    velInterp k V (gridNode 0 k n) = (nodeV V n : H) := by
  have hnode : gridNode 0 k n = gridNode (k / 2) k (n - 1) + k / 2 := by
    simp only [gridNode_def, Int.cast_sub, Int.cast_one]
    ring
  rw [velInterp, hnode, pwLinear_at_midpoint hk, sub_add_cancel, nodeV, add_comm]
  rfl

theorem I₀_staggeredV₁_on_Ioc {A : SelfAdjointPosDefOperator H} {k : ℝ} (hk : 0 < k)
    (V : ℤ → A.op.domain) (n : ℤ) {t : ℝ}
    (ht : t ∈ Set.Ioc (gridNode 0 k n) (gridNode 0 k (n + 1))) :
    I₀ k (staggeredV₁ k V) t = (1 / 2 : ℝ) • ((nodeV V (n + 1) : H) + (nodeV V n : H)) := by
  rw [I₀_eq_on_Ioc hk _ n ht, staggeredV₁, pwLinear_at_midpoint hk, add_comm]

theorem I₀Tilde_staggeredU₁_on_Ioc {A : SelfAdjointPosDefOperator H} {k : ℝ} (hk : 0 < k)
    (U : ℤ → A.op.domain) (n : ℤ) {t : ℝ}
    (ht : t ∈ Set.Ioc (gridNode (-k / 2) k n) (gridNode (-k / 2) k (n + 1))) :
    I₀Tilde k (staggeredU₁ k U) t =
      (1 / 2 : ℝ) • ((midU U n : H) + (midU U (n - 1) : H)) := by
  rw [I₀Tilde_eq_on_Ioc hk _ n ht, staggeredU₁, ← gridNode_half_shift_midpoint,
    pwLinear_at_midpoint hk, add_sub_cancel_right, add_comm]

/-- General continuous perturbation bridge on `(t^n, t^{n+1})` for displacement `U`. -/
theorem primalInterp_perturbation_on_Ioo {A : SelfAdjointPosDefOperator H} {k : ℝ} (hk : 0 < k)
    (U V : ℤ → A.op.domain) (rvCell : ℤ → H) (n : ℤ)
    (hstep : fwdDiff k (fun m ↦ (U m : H)) n -
      (1 / 2 : ℝ) • ((nodeV V (n + 1) : H) + (nodeV V n : H)) = rvCell n)
    {t : ℝ} (ht : t ∈ Set.Ioo (gridNode 0 k n) (gridNode 0 k (n + 1))) :
    HasDerivAt (primalInterp k U)
      (I₀ k (staggeredV₁ k V) t + pwConstLeft 0 k rvCell t) t := by
  have hd : HasDerivAt (primalInterp k U) (fwdDiff k (fun m ↦ (U m : H)) n) t :=
    pwLinear_hasDerivAt hk (fun m ↦ (U m : H)) n ht
  have hi : I₀ k (staggeredV₁ k V) t =
      (1 / 2 : ℝ) • ((nodeV V (n + 1) : H) + (nodeV V n : H)) :=
    I₀_staggeredV₁_on_Ioc hk V n ⟨ht.1, le_of_lt ht.2⟩
  have hr : pwConstLeft 0 k rvCell t = rvCell n :=
    pwConstLeft_eq_on_Ioc hk rvCell n ⟨ht.1, le_of_lt ht.2⟩
  rw [hi, hr]
  convert hd using 1
  exact (sub_eq_iff_eq_add'.mp hstep).symm

/-- General continuous perturbation bridge on `(t^{n-1/2}, t^{n+1/2})` for velocity `V`. -/
theorem velInterp_perturbation_on_Ioo {A : SelfAdjointPosDefOperator H} {k : ℝ} (hk : 0 < k)
    (U V : ℤ → A.op.domain) (fEff ruCell : ℤ → H) (n : ℤ)
    (hstep : fwdDiff k (fun m ↦ (V m : H)) (n - 1) +
      (1 / 2 : ℝ) • ((A.op (midU U n) : H) + (A.op (midU U (n - 1)) : H)) =
      fEff n + ruCell n)
    {t : ℝ} (ht : t ∈ Set.Ioo (gridNode (-k / 2) k n) (gridNode (-k / 2) k (n + 1))) :
    HasDerivAt (velInterp k V)
      (-((1 / 2 : ℝ) • ((A.op (midU U n) : H) + (A.op (midU U (n - 1)) : H))) +
        pwConstLeft (-k / 2) k fEff t + pwConstLeft (-k / 2) k ruCell t) t := by
  have ht' : t ∈ Set.Ioo (gridNode (k / 2) k (n - 1)) (gridNode (k / 2) k (n - 1 + 1)) := by
    rw [sub_add_cancel, ← gridNode_half_shift_eq k n]
    have h1 : gridNode (k / 2) k n = gridNode (-k / 2) k (n + 1) := by
      rw [gridNode_half_shift_eq k (n + 1), add_sub_cancel_right]
    rw [h1]
    exact ht
  have hd : HasDerivAt (velInterp k V) (fwdDiff k (fun m ↦ (V m : H)) (n - 1)) t :=
    pwLinear_hasDerivAt hk (fun m ↦ (V m : H)) (n - 1) ht'
  have hf : pwConstLeft (-k / 2) k fEff t = fEff n :=
    pwConstLeft_eq_on_Ioc hk fEff n ⟨ht.1, le_of_lt ht.2⟩
  have hr : pwConstLeft (-k / 2) k ruCell t = ruCell n :=
    pwConstLeft_eq_on_Ioc hk ruCell n ⟨ht.1, le_of_lt ht.2⟩
  rw [hf, hr]
  convert hd using 1
  have hsub := eq_sub_of_add_eq hstep
  rw [hsub]
  abel

end StaggeredInterpolants

section LeapFrog

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Discrete two-step leap-frog sequence `{U^n}_{n=-1}^{N+1}` with ghost initialization
`U^{-1}` and initial half-step velocity condition. -/
structure IsLeapFrogSeq (A : SelfAdjointPosDefOperator H) (N : ℕ) (k : ℝ)
    (f : ℝ → H) (u₀ v₀ : A.op.domain) (U : ℤ → A.op.domain) : Prop where
  /-- Initial value `U^0 = u₀`. -/
  init_zero : U 0 = u₀
  /-- Initial velocity equation `(∂U¹ - v₀)/k + (1/2) A U⁰ = (1/2) f⁰`. -/
  init_one : k⁻¹ • (fwdDiff k (fun m ↦ (U m : H)) 0 - (v₀ : H)) +
    (1 / 2 : ℝ) • (A.op (U 0) : H) = (1 / 2 : ℝ) • f (gridNode 0 k 0)
  /-- Two-step leap-frog recurrence `∂²U^{n+1} + A U^n = f^n` for `1 ≤ n ≤ N`. -/
  step : ∀ n : ℤ, 1 ≤ n → n ≤ N →
    secondDiff k (fun m ↦ (U m : H)) n + (A.op (U n) : H) = f (gridNode 0 k n)
  /-- Ghost node `U^{-1} = U^0 - k (2 v₀ - ∂U¹)`. -/
  ghost_neg_one : U (-1) = U 0 - k • ((2 : ℝ) • v₀ - fwdDiff k U 0)

/-- Staggered velocity `V^{n+1/2} = ∂U^{n+1}` for the leap-frog scheme. -/
noncomputable def lfVel {A : SelfAdjointPosDefOperator H} (k : ℝ) (U : ℤ → A.op.domain)
    (n : ℤ) : A.op.domain :=
  fwdDiff k U n

theorem lfVel_coe {A : SelfAdjointPosDefOperator H} (k : ℝ) (U : ℤ → A.op.domain) (n : ℤ) :
    (lfVel k U n : H) = fwdDiff k (fun m ↦ (U m : H)) n := by
  simp only [lfVel, fwdDiff_def, Submodule.coe_smul, Submodule.coe_sub]

/-- Ghost velocity identity `V^{-1/2} = 2 v₀ - V^{1/2}` and `v₀ = (U¹ - U^{-1}) / (2 k)`. -/
theorem IsLeapFrogSeq.ghost_vel_identities {A : SelfAdjointPosDefOperator H} {N : ℕ} {k : ℝ}
    (hk : 0 < k) {f : ℝ → H} {u₀ v₀ : A.op.domain} {U : ℤ → A.op.domain}
    (hlf : IsLeapFrogSeq A N k f u₀ v₀ U) :
    lfVel k U (-1) = (2 : ℝ) • v₀ - lfVel k U 0 ∧
      (v₀ : H) = (2 * k)⁻¹ • ((U 1 : H) - (U (-1) : H)) := by
  have hk0 : k ≠ 0 := ne_of_gt hk
  have hv : lfVel k U (-1) = (2 : ℝ) • v₀ - lfVel k U 0 := by
    rw [lfVel, fwdDiff_def, neg_add_cancel, hlf.ghost_neg_one, sub_sub_cancel,
      smul_smul, inv_mul_cancel₀ hk0, one_smul]
    rfl
  refine ⟨hv, ?_⟩
  have h1 : (lfVel k U (-1) : H) + (lfVel k U 0 : H) = (2 : ℝ) • (v₀ : H) := by
    rw [hv]
    simp only [Submodule.coe_sub, Submodule.coe_smul]
    abel
  rw [lfVel_coe, lfVel_coe, fwdDiff_def, fwdDiff_def, neg_add_cancel, zero_add, ← smul_add,
    sub_add_sub_cancel'] at h1
  have h2 : (2 : ℝ)⁻¹ • (k⁻¹ • ((U 1 : H) - (U (-1) : H))) =
      (2 : ℝ)⁻¹ • ((2 : ℝ) • (v₀ : H)) := congrArg ((2 : ℝ)⁻¹ • ·) h1
  rw [smul_smul, ← mul_inv, smul_smul] at h2
  have h2_two : (2 : ℝ)⁻¹ * 2 = 1 := by norm_num
  rw [h2_two, one_smul] at h2
  exact h2.symm

/-- Staggered two-grid system Eq. (2.3) for the leap-frog method (`0 ≤ n ≤ N`). -/
theorem IsLeapFrogSeq.staggered_two_grid {A : SelfAdjointPosDefOperator H} {N : ℕ} {k : ℝ}
    (hk : 0 < k) {f : ℝ → H} {u₀ v₀ : A.op.domain} {U : ℤ → A.op.domain}
    (hlf : IsLeapFrogSeq A N k f u₀ v₀ U) {n : ℤ} (hn0 : 0 ≤ n) (hnN : n ≤ N) :
    fwdDiff k (fun m ↦ (U m : H)) n - (lfVel k U n : H) = 0 ∧
      fwdDiff k (fun m ↦ (lfVel k U m : H)) (n - 1) + (A.op (U n) : H) = f (gridNode 0 k n) := by
  refine ⟨sub_eq_zero.mpr (lfVel_coe k U n).symm, ?_⟩
  rcases eq_or_lt_of_le hn0 with rfl | hpos
  · have hgv := (hlf.ghost_vel_identities hk).1
    have hdiff0 : fwdDiff k (fun m ↦ (lfVel k U m : H)) (0 - 1) =
        (2 : ℝ) • (k⁻¹ • (fwdDiff k (fun m ↦ (U m : H)) 0 - (v₀ : H))) := by
      rw [fwdDiff_def, sub_add_cancel]
      have hgv_coe : (lfVel k U (0 - 1) : H) = (2 : ℝ) • (v₀ : H) - (lfVel k U 0 : H) := by
        simpa using congrArg (Subtype.val : A.op.domain → H) hgv
      rw [hgv_coe, lfVel_coe]
      module
    have hinit := congrArg ((2 : ℝ) • ·) hlf.init_one
    rw [smul_add, smul_smul, smul_smul] at hinit
    norm_num at hinit
    rw [hdiff0, ← mul_smul]
    simpa [gridNode_zero] using hinit
  · have h1 : fwdDiff k (fun m ↦ (lfVel k U m : H)) (n - 1) =
        secondDiff k (fun m ↦ (U m : H)) n := by
      have heq : (fun m ↦ (lfVel k U m : H)) = fwdDiff k (fun m ↦ (U m : H)) := by
        ext m
        exact lfVel_coe k U m
      rw [heq, ← secondDiff_eq_fwdDiff]
    rw [h1]
    exact hlf.step n (by omega) hnN

/-- Cell-wise leap-frog displacement residual `R_U^n`. -/
noncomputable def lfResidualUCell (A : SelfAdjointPosDefOperator H)
    (U : ℤ → A.op.domain) (n : ℤ) : H :=
  (1 / 4 : ℝ) • ((A.op (U (n + 1)) : H) - (2 : ℝ) • (A.op (U n) : H) + (A.op (U (n - 1)) : H))

/-- Cell-wise leap-frog velocity residual `R_V^{n+1/2}`. -/
noncomputable def lfResidualVCell {A : SelfAdjointPosDefOperator H}
    (V : ℤ → A.op.domain) (n : ℤ) : H :=
  -(1 / 4 : ℝ) • ((V (n + 1) : H) - (2 : ℝ) • (V n : H) + (V (n - 1) : H))

theorem lfResidualVCell_def {A : SelfAdjointPosDefOperator H}
    (V : ℤ → A.op.domain) (n : ℤ) :
    lfResidualVCell V n =
      -(1 / 4 : ℝ) • ((V (n + 1) : H) - (2 : ℝ) • (V n : H) + (V (n - 1) : H)) :=
  rfl

/-- Staggered midpoint system Eq. (2.6) for leap-frog (`0 ≤ n ≤ N`). -/
theorem IsLeapFrogSeq.staggered_midpoint {A : SelfAdjointPosDefOperator H} {N : ℕ} {k : ℝ}
    (hk : 0 < k) {f : ℝ → H} {u₀ v₀ : A.op.domain} {U : ℤ → A.op.domain}
    (hlf : IsLeapFrogSeq A N k f u₀ v₀ U) {n : ℤ} (hn0 : 0 ≤ n) (hnN : n ≤ N) :
    fwdDiff k (fun m ↦ (U m : H)) n -
      (1 / 2 : ℝ) • ((nodeV (lfVel k U) (n + 1) : H) + (nodeV (lfVel k U) n : H)) =
      lfResidualVCell (lfVel k U) n ∧
    fwdDiff k (fun m ↦ (lfVel k U m : H)) (n - 1) +
      (1 / 2 : ℝ) • ((A.op (midU U n) : H) + (A.op (midU U (n - 1)) : H)) =
      f (gridNode 0 k n) + lfResidualUCell A U n := by
  have ⟨heq1, heq2⟩ := hlf.staggered_two_grid hk hn0 hnN
  constructor
  · have hu : fwdDiff k (fun m ↦ (U m : H)) n = (lfVel k U n : H) := sub_eq_zero.mp heq1
    rw [hu]
    simp only [nodeV, lfResidualVCell, add_sub_cancel_right, Submodule.coe_smul, Submodule.coe_add]
    module
  · have hv : fwdDiff k (fun m ↦ (lfVel k U m : H)) (n - 1) =
        f (gridNode 0 k n) - (A.op (U n) : H) :=
      eq_sub_of_add_eq heq2
    rw [hv]
    simp only [midU, lfResidualUCell, sub_add_cancel, A.op.map_smul, A.op.map_add]
    module

/-- Continuous perturbation form Eq. (2.8) for the leap-frog method. -/
theorem IsLeapFrogSeq.continuous_perturbation {A : SelfAdjointPosDefOperator H} {N : ℕ} {k : ℝ}
    (hk : 0 < k) {f : ℝ → H} {u₀ v₀ : A.op.domain} {U : ℤ → A.op.domain}
    (hlf : IsLeapFrogSeq A N k f u₀ v₀ U) {n : ℤ} (hn0 : 0 ≤ n) (hnN : n ≤ N) :
    (∀ t ∈ Set.Ioo (gridNode 0 k n) (gridNode 0 k (n + 1)),
      HasDerivAt (primalInterp k U)
        (I₀ k (staggeredV₁ k (lfVel k U)) t + pwConstLeft 0 k (lfResidualVCell (lfVel k U)) t) t) ∧
    (∀ t ∈ Set.Ioo (gridNode (-k / 2) k n) (gridNode (-k / 2) k (n + 1)),
      HasDerivAt (velInterp k (lfVel k U))
        (-((1 / 2 : ℝ) • ((A.op (midU U n) : H) + (A.op (midU U (n - 1)) : H))) +
          I₀Tilde k f t + pwConstLeft (-k / 2) k (lfResidualUCell A U) t) t) := by
  have ⟨hm1, hm2⟩ := hlf.staggered_midpoint hk hn0 hnN
  refine ⟨fun t ht ↦ primalInterp_perturbation_on_Ioo hk U (lfVel k U) _ n hm1 ht, ?_⟩
  intro t ht
  have hf : I₀Tilde k f t = pwConstLeft (-k / 2) k (fun m ↦ f (gridNode 0 k m)) t := by
    rw [I₀Tilde_eq_on_Ioc hk f n ⟨ht.1, le_of_lt ht.2⟩,
      pwConstLeft_eq_on_Ioc hk (fun m ↦ f (gridNode 0 k m)) n ⟨ht.1, le_of_lt ht.2⟩]
  rw [hf]
  exact velInterp_perturbation_on_Ioo hk U (lfVel k U) _ _ n hm2 ht

end LeapFrog

section CosineMethods

/-- Second-order rational approximation `r(x) = (1 + p₁ x²) / (1 + q₁ x²)` to `cos(x)`. -/
noncomputable def cosineRational (q₁ p₁ x : ℝ) : ℝ :=
  (1 + p₁ * x ^ 2) / (1 + q₁ * x ^ 2)

/-- Error bound Eq. (1.6): for `p₁ = q₁ - 1/2`, `|x| ≤ 1`, and `|q₁| x² ≤ 1/2`,
`|r(x) - cos(x)| ≤ (1 + 2 |q₁|) x⁴`. -/
theorem cosineRational_approx {q₁ p₁ x : ℝ} (hp : p₁ = q₁ - 1 / 2)
    (hx1 : abs x ≤ 1) (hxq : abs q₁ * x ^ 2 ≤ 1 / 2) :
    abs (cosineRational q₁ p₁ x - Real.cos x) ≤ (1 + 2 * abs q₁) * x ^ 4 := by
  have hden : 1 / 2 ≤ 1 + q₁ * x ^ 2 := by
    have hqx : abs (q₁ * x ^ 2) ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
      exact hxq
    linarith [(neg_abs_le (q₁ * x ^ 2))]
  have hden_pos : 0 < 1 + q₁ * x ^ 2 := by linarith
  have hx4_nonneg : 0 ≤ x ^ 4 := by positivity
  have hcos : abs (1 - Real.cos x - x ^ 2 / 2) ≤ x ^ 4 / 2 := by
    have hb := Real.cos_bound hx1
    have h4 : abs x ^ 4 = x ^ 4 := by
      have : abs x ^ 4 = (abs x ^ 2) ^ 2 := by ring
      rw [this, sq_abs]
      ring
    rw [h4] at hb
    have hneg : abs (1 - Real.cos x - x ^ 2 / 2) = abs (Real.cos x - (1 - x ^ 2 / 2)) := by
      rw [← abs_neg]
      ring_nf
    rw [hneg]
    linarith
  have h1cos : abs (1 - Real.cos x) ≤ x ^ 2 := by
    have htri : abs (1 - Real.cos x) ≤ abs (1 - Real.cos x - x ^ 2 / 2) + abs (x ^ 2 / 2) := by
      convert abs_add_le (1 - Real.cos x - x ^ 2 / 2) (x ^ 2 / 2) using 2
      ring
    have hx4 : x ^ 4 ≤ x ^ 2 := by
      have hx2 : x ^ 2 ≤ 1 := by
        nlinarith [abs_nonneg x, le_abs_self x, neg_abs_le x]
      nlinarith [sq_nonneg x]
    have habs2 : abs (x ^ 2 / 2) = x ^ 2 / 2 := abs_of_nonneg (by positivity)
    linarith
  have hnum_eq : cosineRational q₁ p₁ x - Real.cos x =
      ((1 - Real.cos x - x ^ 2 / 2) + q₁ * x ^ 2 * (1 - Real.cos x)) / (1 + q₁ * x ^ 2) := by
    rw [cosineRational, hp]
    field_simp [ne_of_gt hden_pos]
    ring
  rw [hnum_eq, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  have hnum_le : abs ((1 - Real.cos x - x ^ 2 / 2) + q₁ * x ^ 2 * (1 - Real.cos x)) ≤
      (1 / 2 + abs q₁) * x ^ 4 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg x)]
    have hmul : abs q₁ * x ^ 2 * abs (1 - Real.cos x) ≤ abs q₁ * x ^ 2 * x ^ 2 :=
      mul_le_mul_of_nonneg_left h1cos (by positivity)
    nlinarith [sq_nonneg x]
  have hrhs : (1 / 2 + abs q₁) * x ^ 4 ≤ (1 + 2 * abs q₁) * x ^ 4 * (1 + q₁ * x ^ 2) := by
    have hprod : 1 / 2 + abs q₁ ≤ (1 + 2 * abs q₁) * (1 + q₁ * x ^ 2) := by
      nlinarith [abs_nonneg q₁]
    calc
      (1 / 2 + abs q₁) * x ^ 4 ≤ (1 + 2 * abs q₁) * (1 + q₁ * x ^ 2) * x ^ 4 :=
        mul_le_mul_of_nonneg_right hprod hx4_nonneg
      _ = (1 + 2 * abs q₁) * x ^ 4 * (1 + q₁ * x ^ 2) := by ring
  exact hnum_le.trans hrhs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Two-step cosine method Eq. (1.5) with `p₁ = q₁ - 1/2`. -/
structure IsCosineSeq (A : SelfAdjointPosDefOperator H) (N : ℕ) (k q₁ p₁ : ℝ)
    (f : ℝ → H) (U : ℤ → A.op.domain) : Prop where
  /-- Second-order accuracy relation `p₁ = q₁ - 1/2`. -/
  param_rel : p₁ = q₁ - 1 / 2
  /-- Two-step cosine recurrence Eq. (1.5) for `0 ≤ n ≤ N`. -/
  step : ∀ n : ℤ, 0 ≤ n → n ≤ N →
    secondDiff k (fun m ↦ (U m : H)) n +
      (q₁ • (A.op (U (n + 1)) : H) - (2 * p₁) • (A.op (U n) : H) +
        q₁ • (A.op (U (n - 1)) : H)) =
      q₁ • f (gridNode 0 k (n + 1)) - (2 * p₁) • f (gridNode 0 k n) +
        q₁ • f (gridNode 0 k (n - 1))

/-- When `q₁ = 0` (`p₁ = -1/2`), the cosine recurrence reduces identically to leap-frog. -/
theorem IsCosineSeq.eq_leapfrog_of_q₁_zero {A : SelfAdjointPosDefOperator H} {N : ℕ} {k p₁ : ℝ}
    {f : ℝ → H} {U : ℤ → A.op.domain} (hcos : IsCosineSeq A N k 0 p₁ f U)
    {n : ℤ} (hn0 : 0 ≤ n) (hnN : n ≤ N) :
    secondDiff k (fun m ↦ (U m : H)) n + (A.op (U n) : H) = f (gridNode 0 k n) := by
  have hp : p₁ = -1 / 2 := by linarith [hcos.param_rel]
  have hs := hcos.step n hn0 hnN
  rw [hp] at hs
  simp only [zero_smul, zero_sub] at hs
  norm_num at hs
  exact hs

/-- Stiffness decomposition Eq. (2.13) for `p₁ = q₁ - 1/2`. -/
theorem cosine_stiffness_decomp (A : SelfAdjointPosDefOperator H)
    (U : ℤ → A.op.domain) {q₁ p₁ : ℝ} (hp : p₁ = q₁ - 1 / 2) (n : ℤ) :
    q₁ • (A.op (U (n + 1)) : H) - (2 * p₁) • (A.op (U n) : H) +
      q₁ • (A.op (U (n - 1)) : H) =
    (1 / 2 : ℝ) • ((A.op (midU U n) : H) + (A.op (midU U (n - 1)) : H)) -
      ((1 - 4 * q₁) / 4) • ((A.op (U (n + 1)) : H) - (2 : ℝ) • (A.op (U n) : H) +
        (A.op (U (n - 1)) : H)) := by
  rw [hp]
  simp only [midU, sub_add_cancel, A.op.map_smul, A.op.map_add]
  module

/-- Filtered source term `f̃^n = q₁ f^{n+1} - 2 p₁ f^n + q₁ f^{n-1}`. -/
noncomputable def cosineFilteredSource (q₁ p₁ k : ℝ) (f : ℝ → H) (n : ℤ) : H :=
  q₁ • f (gridNode 0 k (n + 1)) - (2 * p₁) • f (gridNode 0 k n) +
    q₁ • f (gridNode 0 k (n - 1))

theorem cosineFilteredSource_eq {q₁ p₁ k : ℝ} (hp : p₁ = q₁ - 1 / 2) (f : ℝ → H) (n : ℤ) :
    cosineFilteredSource q₁ p₁ k f n =
      f (gridNode 0 k n) + q₁ • (f (gridNode 0 k (n + 1)) - (2 : ℝ) • f (gridNode 0 k n) +
        f (gridNode 0 k (n - 1))) := by
  rw [cosineFilteredSource, hp]
  module

/-- Cosine Formulation 1 displacement residual `R_U^{cos, n}`. -/
noncomputable def cos1ResidualUCell (A : SelfAdjointPosDefOperator H) (q₁ k : ℝ)
    (f : ℝ → H) (U : ℤ → A.op.domain) (n : ℤ) : H :=
  ((1 - 4 * q₁) / 4) • ((A.op (U (n + 1)) : H) - (2 : ℝ) • (A.op (U n) : H) +
    (A.op (U (n - 1)) : H)) +
  q₁ • (f (gridNode 0 k (n + 1)) - (2 : ℝ) • f (gridNode 0 k n) + f (gridNode 0 k (n - 1)))

/-- Cosine Formulation 1 velocity residual `R_V^{cos, n+1/2}`. -/
noncomputable def cos1ResidualVCell {A : SelfAdjointPosDefOperator H}
    (V : ℤ → A.op.domain) (n : ℤ) : H :=
  lfResidualVCell V n

/-- Staggered midpoint system Eq. (2.14) for Cosine Formulation 1. -/
theorem IsCosineSeq.formulation1_staggered_midpoint {A : SelfAdjointPosDefOperator H}
    {N : ℕ} {k q₁ p₁ : ℝ} {f : ℝ → H} {U : ℤ → A.op.domain}
    (hcos : IsCosineSeq A N k q₁ p₁ f U) {n : ℤ} (hn0 : 0 ≤ n) (hnN : n ≤ N) :
    fwdDiff k (fun m ↦ (U m : H)) n -
      (1 / 2 : ℝ) • ((nodeV (lfVel k U) (n + 1) : H) + (nodeV (lfVel k U) n : H)) =
      cos1ResidualVCell (lfVel k U) n ∧
    fwdDiff k (fun m ↦ (lfVel k U m : H)) (n - 1) +
      (1 / 2 : ℝ) • ((A.op (midU U n) : H) + (A.op (midU U (n - 1)) : H)) =
      f (gridNode 0 k n) + cos1ResidualUCell A q₁ k f U n := by
  constructor
  · simp only [cos1ResidualVCell, lfResidualVCell, nodeV, lfVel_coe, fwdDiff_def,
      add_sub_cancel_right, Submodule.coe_smul, Submodule.coe_add]
    module
  · have hsec : fwdDiff k (fun m ↦ (lfVel k U m : H)) (n - 1) =
        secondDiff k (fun m ↦ (U m : H)) n := by
      have heq : (fun m ↦ (lfVel k U m : H)) = fwdDiff k (fun m ↦ (U m : H)) := by
        ext m
        exact lfVel_coe k U m
      rw [heq, ← secondDiff_eq_fwdDiff]
    have hs := hcos.step n hn0 hnN
    rw [cosine_stiffness_decomp A U hcos.param_rel n] at hs
    have hf := cosineFilteredSource_eq (k := k) hcos.param_rel f n
    rw [hsec]
    rw [cosineFilteredSource] at hf
    rw [hf] at hs
    rw [cos1ResidualUCell]
    rw [← add_sub_assoc, sub_eq_iff_eq_add] at hs
    rw [hs]
    module

/-- Continuous perturbation form corresponding to Eq. (2.15) for Cosine Formulation 1, using
`I₀Tilde k f + R_U^{cos}` (matching Eq. (3.1) and avoiding double-counting
`q₁ (f^{n+1} - 2 f^n + f^{n-1})`). -/
theorem IsCosineSeq.formulation1_continuous_perturbation {A : SelfAdjointPosDefOperator H}
    {N : ℕ} {k q₁ p₁ : ℝ} (hk : 0 < k) {f : ℝ → H} {U : ℤ → A.op.domain}
    (hcos : IsCosineSeq A N k q₁ p₁ f U) {n : ℤ} (hn0 : 0 ≤ n) (hnN : n ≤ N) :
    (∀ t ∈ Set.Ioo (gridNode 0 k n) (gridNode 0 k (n + 1)),
      HasDerivAt (primalInterp k U)
        (I₀ k (staggeredV₁ k (lfVel k U)) t +
          pwConstLeft 0 k (cos1ResidualVCell (lfVel k U)) t) t) ∧
    (∀ t ∈ Set.Ioo (gridNode (-k / 2) k n) (gridNode (-k / 2) k (n + 1)),
      HasDerivAt (velInterp k (lfVel k U))
        (-((1 / 2 : ℝ) • ((A.op (midU U n) : H) + (A.op (midU U (n - 1)) : H))) +
          I₀Tilde k f t + pwConstLeft (-k / 2) k (cos1ResidualUCell A q₁ k f U) t) t) := by
  have ⟨hm1, hm2⟩ := hcos.formulation1_staggered_midpoint hn0 hnN
  refine ⟨fun t ht ↦ primalInterp_perturbation_on_Ioo hk U (lfVel k U) _ n hm1 ht, ?_⟩
  intro t ht
  have hf : I₀Tilde k f t = pwConstLeft (-k / 2) k (fun m ↦ f (gridNode 0 k m)) t := by
    rw [I₀Tilde_eq_on_Ioc hk f n ⟨ht.1, le_of_lt ht.2⟩,
      pwConstLeft_eq_on_Ioc hk (fun m ↦ f (gridNode 0 k m)) n ⟨ht.1, le_of_lt ht.2⟩]
  rw [hf]
  exact velInterp_perturbation_on_Ioo hk U (lfVel k U) _ _ n hm2 ht

/-- Staggered velocity `V^{n+1/2} = (I + k² q₁ A) ∂U^{n+1}` for Cosine Formulation 2. -/
noncomputable def cos2Vel (A : SelfAdjointPosDefOperator H) (k q₁ : ℝ)
    (U : ℤ → A.op.domain) (hDom : ∀ m : ℤ, (A.op (fwdDiff k U m) : H) ∈ A.op.domain)
    (n : ℤ) : A.op.domain :=
  fwdDiff k U n + (k ^ 2 * q₁) • ⟨(A.op (fwdDiff k U n) : H), hDom n⟩

/-- Cosine Formulation 2 displacement residual `R_U^{cos,2,n}`. -/
noncomputable def cos2ResidualUCell (A : SelfAdjointPosDefOperator H) (q₁ k : ℝ)
    (f : ℝ → H) (U : ℤ → A.op.domain) (n : ℤ) : H :=
  (1 / 4 : ℝ) • ((A.op (U (n + 1)) : H) - (2 : ℝ) • (A.op (U n) : H) + (A.op (U (n - 1)) : H)) +
  q₁ • (f (gridNode 0 k (n + 1)) - (2 : ℝ) • f (gridNode 0 k n) + f (gridNode 0 k (n - 1)))

/-- Cosine Formulation 2 velocity residual `R_V^{cos,2,n+1/2}`. -/
noncomputable def cos2ResidualVCell (A : SelfAdjointPosDefOperator H) (k q₁ : ℝ)
    (U V : ℤ → A.op.domain) (n : ℤ) : H :=
  -(k ^ 2 * q₁) • (A.op (fwdDiff k U n) : H) + lfResidualVCell V n

theorem cos2ResidualVCell_def (A : SelfAdjointPosDefOperator H) (k q₁ : ℝ)
    (U V : ℤ → A.op.domain) (n : ℤ) :
    cos2ResidualVCell A k q₁ U V n =
      -(k ^ 2 * q₁) • (A.op (fwdDiff k U n) : H) + lfResidualVCell V n :=
  rfl

/-- Staggered two-grid system Eq. (2.18) for Cosine Formulation 2. -/
theorem IsCosineSeq.formulation2_staggered_two_grid {A : SelfAdjointPosDefOperator H}
    {N : ℕ} {k q₁ p₁ : ℝ} (hk : k ≠ 0) {f : ℝ → H} {U : ℤ → A.op.domain}
    (hcos : IsCosineSeq A N k q₁ p₁ f U)
    (hDom : ∀ m : ℤ, (A.op (fwdDiff k U m) : H) ∈ A.op.domain)
    {n : ℤ} (hn0 : 0 ≤ n) (hnN : n ≤ N) :
    fwdDiff k (fun m ↦ (U m : H)) n - (cos2Vel A k q₁ U hDom n : H) =
      -(k ^ 2 * q₁) • (A.op (fwdDiff k U n) : H) ∧
    fwdDiff k (fun m ↦ (cos2Vel A k q₁ U hDom m : H)) (n - 1) + (A.op (U n) : H) =
      cosineFilteredSource q₁ p₁ k f n := by
  constructor
  · simp only [cos2Vel, fwdDiff_def, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sub]
    module
  · have hv : fwdDiff k (fun m ↦ (cos2Vel A k q₁ U hDom m : H)) (n - 1) =
        secondDiff k (fun m ↦ (U m : H)) n +
          q₁ • ((A.op (U (n + 1)) : H) - (2 : ℝ) • (A.op (U n) : H) + (A.op (U (n - 1)) : H)) := by
      simp only [cos2Vel, fwdDiff_def, secondDiff_def, sub_add_cancel, Submodule.coe_add,
        Submodule.coe_smul, A.op.map_smul, A.op.map_sub, Submodule.coe_sub]
      rw [smul_add, smul_sub, smul_add, smul_sub, smul_sub,
        smul_smul, smul_smul, smul_smul, smul_smul,
        smul_add, smul_sub, smul_smul, smul_smul, smul_smul]
      have hk1 : k⁻¹ * k⁻¹ = (k ^ 2)⁻¹ := by rw [← mul_inv, ← sq]
      have hk2 : k⁻¹ * (k ^ 2 * q₁) * k⁻¹ = q₁ := by field_simp [hk]
      rw [hk1, hk2]
      module
    have hs := hcos.step n hn0 hnN
    rw [hv, cosineFilteredSource]
    rw [hcos.param_rel] at hs ⊢
    rw [← hs]
    module

/-- Staggered midpoint system Eq. (2.19) for Cosine Formulation 2. -/
theorem IsCosineSeq.formulation2_staggered_midpoint {A : SelfAdjointPosDefOperator H}
    {N : ℕ} {k q₁ p₁ : ℝ} (hk : k ≠ 0) {f : ℝ → H} {U : ℤ → A.op.domain}
    (hcos : IsCosineSeq A N k q₁ p₁ f U)
    (hDom : ∀ m : ℤ, (A.op (fwdDiff k U m) : H) ∈ A.op.domain)
    {n : ℤ} (hn0 : 0 ≤ n) (hnN : n ≤ N) :
    fwdDiff k (fun m ↦ (U m : H)) n -
      (1 / 2 : ℝ) • ((nodeV (cos2Vel A k q₁ U hDom) (n + 1) : H) +
        (nodeV (cos2Vel A k q₁ U hDom) n : H)) =
      cos2ResidualVCell A k q₁ U (cos2Vel A k q₁ U hDom) n ∧
    fwdDiff k (fun m ↦ (cos2Vel A k q₁ U hDom m : H)) (n - 1) +
      (1 / 2 : ℝ) • ((A.op (midU U n) : H) + (A.op (midU U (n - 1)) : H)) =
      f (gridNode 0 k n) + cos2ResidualUCell A q₁ k f U n := by
  have ⟨heq1, heq2⟩ := hcos.formulation2_staggered_two_grid hk hDom hn0 hnN
  constructor
  · have hu : fwdDiff k (fun m ↦ (U m : H)) n =
        (cos2Vel A k q₁ U hDom n : H) - (k ^ 2 * q₁) • (A.op (fwdDiff k U n) : H) := by
      have h1 := sub_eq_iff_eq_add.mp heq1
      rw [h1]
      module
    rw [hu]
    simp only [cos2ResidualVCell, lfResidualVCell, nodeV, add_sub_cancel_right,
      Submodule.coe_smul, Submodule.coe_add]
    module
  · have hf := cosineFilteredSource_eq (k := k) hcos.param_rel f n
    rw [hf] at heq2
    have hv : fwdDiff k (fun m ↦ (cos2Vel A k q₁ U hDom m : H)) (n - 1) =
        f (gridNode 0 k n) +
          q₁ • (f (gridNode 0 k (n + 1)) - (2 : ℝ) • f (gridNode 0 k n) +
            f (gridNode 0 k (n - 1))) - (A.op (U n) : H) :=
      eq_sub_of_add_eq heq2
    rw [hv]
    simp only [cos2ResidualUCell, midU, sub_add_cancel, A.op.map_smul, A.op.map_add]
    module

/-- Continuous perturbation form corresponding to Eq. (2.20) for Cosine Formulation 2, using
`I₀Tilde k f + R_U^{cos,2}` (matching Eq. (3.1) and avoiding double-counting
`q₁ (f^{n+1} - 2 f^n + f^{n-1})`). -/
theorem IsCosineSeq.formulation2_continuous_perturbation {A : SelfAdjointPosDefOperator H}
    {N : ℕ} {k q₁ p₁ : ℝ} (hk : 0 < k) {f : ℝ → H} {U : ℤ → A.op.domain}
    (hcos : IsCosineSeq A N k q₁ p₁ f U)
    (hDom : ∀ m : ℤ, (A.op (fwdDiff k U m) : H) ∈ A.op.domain)
    {n : ℤ} (hn0 : 0 ≤ n) (hnN : n ≤ N) :
    (∀ t ∈ Set.Ioo (gridNode 0 k n) (gridNode 0 k (n + 1)),
      HasDerivAt (primalInterp k U)
        (I₀ k (staggeredV₁ k (cos2Vel A k q₁ U hDom)) t +
          pwConstLeft 0 k (cos2ResidualVCell A k q₁ U (cos2Vel A k q₁ U hDom)) t) t) ∧
    (∀ t ∈ Set.Ioo (gridNode (-k / 2) k n) (gridNode (-k / 2) k (n + 1)),
      HasDerivAt (velInterp k (cos2Vel A k q₁ U hDom))
        (-((1 / 2 : ℝ) • ((A.op (midU U n) : H) + (A.op (midU U (n - 1)) : H))) +
          I₀Tilde k f t + pwConstLeft (-k / 2) k (cos2ResidualUCell A q₁ k f U) t) t) := by
  have ⟨hm1, hm2⟩ := hcos.formulation2_staggered_midpoint (ne_of_gt hk) hDom hn0 hnN
  refine ⟨fun t ht ↦ primalInterp_perturbation_on_Ioo hk U (cos2Vel A k q₁ U hDom) _ n hm1 ht, ?_⟩
  intro t ht
  have hf : I₀Tilde k f t = pwConstLeft (-k / 2) k (fun m ↦ f (gridNode 0 k m)) t := by
    rw [I₀Tilde_eq_on_Ioc hk f n ⟨ht.1, le_of_lt ht.2⟩,
      pwConstLeft_eq_on_Ioc hk (fun m ↦ f (gridNode 0 k m)) n ⟨ht.1, le_of_lt ht.2⟩]
  rw [hf]
  exact velInterp_perturbation_on_Ioo hk U (cos2Vel A k q₁ U hDom) _ _ n hm2 ht

end CosineMethods

end Papers.arxiv_1411_7572
