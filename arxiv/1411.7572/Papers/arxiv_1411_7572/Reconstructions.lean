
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

public import Papers.arxiv_1411_7572.Reformulation

/-!
# Unified Staggered Midpoint System and Time Reconstructions

This module formalizes Section 3.1 (lines 704–739) of Georgoulis, Lakkis,
Makridakis, and Virtanen (`arXiv:1411.7572v1`):

## Main declarations

- `IsStaggeredMidpointScheme`: unified staggered midpoint formulation Eq. (3.1)
  covering leap-frog (`IsLeapFrogSeq.toStaggeredMidpointScheme`) and both cosine method
  formulations (`IsCosineSeq.formulation1_toStaggeredMidpointScheme`,
  `IsCosineSeq.formulation2_toStaggeredMidpointScheme`).
- `IsMidpointSourceNodes`, `exists_midpointSourceNodes`, `tildeI1`: piecewise linear source
  interpolant `\tilde{I}_1 f` on `{(t^{n-1/2}, t^{n+1/2}]}` satisfying `\tilde{I}_1 f(t^n) = f^n`.
- `vHat`: globally continuous piecewise quadratic velocity reconstruction `\hat{V}(t)`, proved
  equal to `V^{n-1/2} + \int_{t^{n-1/2}}^t (-A U_1 + \tilde{I}_1 f + \rho_U)` and nodal at
  `{t^{n+1/2}}`.
- `uHatDom`, `uHat`: globally continuous piecewise quadratic displacement reconstruction
  `\hat{U}(t)`, proved equal to `U^m + \int_{t^m}^t (V_1 + \rho_V)` and nodal at `{t^m}`.

## Source correspondence

- Section 3 (lines 704–715): unified system Eq. (3.1).
- Section 3.1 (lines 717–739): reconstructions `\hat{V}` and `\hat{U}` via midpoint quadrature.
-/

@[expose] public section

namespace Papers.arxiv_1411_7572

section UnifiedScheme

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem SelfAdjointPosDefOperator.sqrtOp_toSqrtDomain_add (A : SelfAdjointPosDefOperator H)
    (x y : A.op.domain) :
    A.sqrtOp (A.toSqrtDomain (x + y)) =
      A.sqrtOp (A.toSqrtDomain x) + A.sqrtOp (A.toSqrtDomain y) := by
  have h : A.toSqrtDomain (x + y) = A.toSqrtDomain x + A.toSqrtDomain y := by
    ext
    rfl
  rw [h, A.sqrtOp.map_add]

theorem SelfAdjointPosDefOperator.sqrtOp_toSqrtDomain_sub (A : SelfAdjointPosDefOperator H)
    (x y : A.op.domain) :
    A.sqrtOp (A.toSqrtDomain (x - y)) =
      A.sqrtOp (A.toSqrtDomain x) - A.sqrtOp (A.toSqrtDomain y) := by
  have h : A.toSqrtDomain (x - y) = A.toSqrtDomain x - A.toSqrtDomain y := by
    ext
    rfl
  rw [h, A.sqrtOp.map_sub]

theorem SelfAdjointPosDefOperator.sqrtOp_toSqrtDomain_smul (A : SelfAdjointPosDefOperator H)
    (c : ℝ) (x : A.op.domain) :
    A.sqrtOp (A.toSqrtDomain (c • x)) = c • A.sqrtOp (A.toSqrtDomain x) := by
  have h : A.toSqrtDomain (c • x) = c • A.toSqrtDomain x := by
    ext
    rfl
  rw [h, A.sqrtOp.map_smul]

/-- Unified staggered midpoint system Eq. (3.1) on `n = 0, ..., N - 1`. -/
structure IsStaggeredMidpointScheme (A : SelfAdjointPosDefOperator H) (N : ℕ) (k : ℝ)
    (fSrc : ℝ → H) (U V : ℤ → A.op.domain) (ruCell : ℤ → H)
    (rvCellDom : ℤ → A.op.domain) : Prop where
  /-- Displacement midpoint equation `∂U^{n+1} - (1/2)(V^{n+1} + V^n) = R_V^{n+1/2}`. -/
  step_u : ∀ n : ℤ, 0 ≤ n → n < N →
    fwdDiff k (fun m ↦ (U m : H)) n -
      (1 / 2 : ℝ) • ((nodeV V (n + 1) : H) + (nodeV V n : H)) = (rvCellDom n : H)
  /-- Velocity midpoint equation `∂V^{n+1/2} + (1/2) A (U^{n+1/2} + U^{n-1/2}) = f^n + R_U^n`. -/
  step_v : ∀ n : ℤ, 0 ≤ n → n < N →
    fwdDiff k (fun m ↦ (V m : H)) (n - 1) +
      (1 / 2 : ℝ) • ((A.op (midU U n) : H) + (A.op (midU U (n - 1)) : H)) =
      fSrc (gridNode 0 k n) + ruCell n

/-- Domain-valued leap-frog velocity residual `R_V^{n+1/2} ∈ D(A)`. -/
noncomputable def lfResidualVCellDom {A : SelfAdjointPosDefOperator H}
    (V : ℤ → A.op.domain) (n : ℤ) : A.op.domain :=
  -(1 / 4 : ℝ) • (V (n + 1) - (2 : ℝ) • V n + V (n - 1))

theorem lfResidualVCellDom_coe {A : SelfAdjointPosDefOperator H}
    (V : ℤ → A.op.domain) (n : ℤ) :
    (lfResidualVCellDom V n : H) = lfResidualVCell V n := by
  simp only [lfResidualVCellDom, lfResidualVCell_def, Submodule.coe_smul,
    Submodule.coe_add, Submodule.coe_sub]

/-- Domain-valued cosine Formulation 2 velocity residual `R_V^{cos,2,n+1/2} ∈ D(A)`. -/
noncomputable def cos2ResidualVCellDom (A : SelfAdjointPosDefOperator H) (k q₁ : ℝ)
    (U V : ℤ → A.op.domain) (hDom : ∀ m : ℤ, (A.op (fwdDiff k U m) : H) ∈ A.op.domain)
    (n : ℤ) : A.op.domain :=
  -(k ^ 2 * q₁) • ⟨(A.op (fwdDiff k U n) : H), hDom n⟩ + lfResidualVCellDom V n

theorem cos2ResidualVCellDom_coe (A : SelfAdjointPosDefOperator H) (k q₁ : ℝ)
    (U V : ℤ → A.op.domain) (hDom : ∀ m : ℤ, (A.op (fwdDiff k U m) : H) ∈ A.op.domain)
    (n : ℤ) :
    (cos2ResidualVCellDom A k q₁ U V hDom n : H) = cos2ResidualVCell A k q₁ U V n := by
  simp only [cos2ResidualVCellDom, cos2ResidualVCell_def, lfResidualVCellDom_coe,
    Submodule.coe_add, Submodule.coe_smul]

/-- Leap-frog solutions satisfy the unified staggered midpoint scheme Eq. (3.1). -/
theorem IsLeapFrogSeq.toStaggeredMidpointScheme {A : SelfAdjointPosDefOperator H} {N : ℕ} {k : ℝ}
    (hk : 0 < k) {f : ℝ → H} {u₀ v₀ : A.op.domain} {U : ℤ → A.op.domain}
    (hlf : IsLeapFrogSeq A N k f u₀ v₀ U) :
    IsStaggeredMidpointScheme A N k f U (lfVel k U)
      (lfResidualUCell A U) (lfResidualVCellDom (lfVel k U)) where
  step_u n hn0 hnN := by
    rw [lfResidualVCellDom_coe]
    exact (hlf.staggered_midpoint hk hn0 (le_of_lt hnN)).1
  step_v n hn0 hnN :=
    (hlf.staggered_midpoint hk hn0 (le_of_lt hnN)).2

/-- Cosine Formulation 1 satisfies the unified staggered midpoint scheme Eq. (3.1). -/
theorem IsCosineSeq.formulation1_toStaggeredMidpointScheme {A : SelfAdjointPosDefOperator H}
    {N : ℕ} {k q₁ p₁ : ℝ} {f : ℝ → H} {U : ℤ → A.op.domain}
    (hcos : IsCosineSeq A N k q₁ p₁ f U) :
    IsStaggeredMidpointScheme A N k f
      U (lfVel k U) (cos1ResidualUCell A q₁ k f U) (lfResidualVCellDom (lfVel k U)) where
  step_u n hn0 hnN := by
    rw [lfResidualVCellDom_coe]
    exact (hcos.formulation1_staggered_midpoint hn0 (le_of_lt hnN)).1
  step_v n hn0 hnN :=
    (hcos.formulation1_staggered_midpoint hn0 (le_of_lt hnN)).2

/-- Cosine Formulation 2 satisfies the unified staggered midpoint scheme Eq. (3.1). -/
theorem IsCosineSeq.formulation2_toStaggeredMidpointScheme {A : SelfAdjointPosDefOperator H}
    {N : ℕ} {k q₁ p₁ : ℝ} (hk : 0 < k) {f : ℝ → H} {U : ℤ → A.op.domain}
    (hcos : IsCosineSeq A N k q₁ p₁ f U)
    (hDom : ∀ m : ℤ, (A.op (fwdDiff k U m) : H) ∈ A.op.domain) :
    IsStaggeredMidpointScheme A N k f
      U (cos2Vel A k q₁ U hDom) (cos2ResidualUCell A q₁ k f U)
      (cos2ResidualVCellDom A k q₁ U (cos2Vel A k q₁ U hDom) hDom) where
  step_u n hn0 hnN := by
    rw [cos2ResidualVCellDom_coe]
    exact (hcos.formulation2_staggered_midpoint (ne_of_gt hk) hDom hn0 (le_of_lt hnN)).1
  step_v n hn0 hnN :=
    (hcos.formulation2_staggered_midpoint (ne_of_gt hk) hDom hn0 (le_of_lt hnN)).2

end UnifiedScheme

section Reconstructions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Nodal condition `(1/2) (g n + g (n + 1)) = fSrc (t^n)` for a piecewise linear source
interpolant `\tilde{I}_1 f` on `{(t^{n-1/2}, t^{n+1/2}]}`. -/
def IsMidpointSourceNodes (k : ℝ) (fSrc : ℝ → H) (g : ℤ → H) : Prop :=
  ∀ n : ℤ, (1 / 2 : ℝ) • (g n + g (n + 1)) = fSrc (gridNode 0 k n)

private noncomputable def midpointNodesPos (k : ℝ) (fSrc : ℝ → H) : ℕ → H
  | 0 => fSrc (gridNode (-k / 2) k 0)
  | m + 1 => (2 : ℝ) • fSrc (gridNode 0 k m) - midpointNodesPos k fSrc m

private noncomputable def midpointNodesNeg (k : ℝ) (fSrc : ℝ → H) : ℕ → H
  | 0 => fSrc (gridNode (-k / 2) k 0)
  | m + 1 => (2 : ℝ) • fSrc (gridNode 0 k (-(m + 1 : ℤ))) - midpointNodesNeg k fSrc m

private noncomputable def midpointNodes (k : ℝ) (fSrc : ℝ → H) : ℤ → H
  | Int.ofNat m => midpointNodesPos k fSrc m
  | Int.negSucc m => midpointNodesNeg k fSrc (m + 1)

/-- Existence of staggered-grid source nodes `g : ℤ → H` with `(1/2)(g n + g (n+1)) = fSrc(t^n)`. -/
theorem exists_midpointSourceNodes (k : ℝ) (fSrc : ℝ → H) :
    ∃ g : ℤ → H, IsMidpointSourceNodes k fSrc g := by
  refine ⟨midpointNodes k fSrc, fun n ↦ ?_⟩
  cases n with
  | ofNat m =>
    change (1 / 2 : ℝ) • (midpointNodesPos k fSrc m + midpointNodesPos k fSrc (m + 1)) =
      fSrc (gridNode 0 k m)
    rw [midpointNodesPos]
    module
  | negSucc m =>
    cases m with
    | zero =>
      change (1 / 2 : ℝ) • (midpointNodesNeg k fSrc 1 + midpointNodesPos k fSrc 0) =
        fSrc (gridNode 0 k (-1))
      simp only [midpointNodesNeg, midpointNodesPos, Nat.cast_zero, zero_add]
      module
    | succ j =>
      change (1 / 2 : ℝ) • (midpointNodesNeg k fSrc (j + 2) + midpointNodesNeg k fSrc (j + 1)) =
        fSrc (gridNode 0 k (Int.negSucc (j + 1)))
      simp only [midpointNodesNeg, Int.negSucc_eq]
      module

/-- Piecewise linear source interpolant `\tilde{I}_1 f` on `{(t^{n-1/2}, t^{n+1/2}]}`. -/
noncomputable def tildeI1 (k : ℝ) (g : ℤ → H) (t : ℝ) : H :=
  pwLinear (-k / 2) k g t

theorem tildeI1_at_node {k : ℝ} (hk : 0 < k) {fSrc : ℝ → H} {g : ℤ → H}
    (hg : IsMidpointSourceNodes k fSrc g) (n : ℤ) :
    tildeI1 k g (gridNode 0 k n) = fSrc (gridNode 0 k n) := by
  have hnode : gridNode 0 k n = gridNode (-k / 2) k n + k / 2 := by
    simp only [gridNode_def]
    ring
  rw [tildeI1, hnode, pwLinear_at_midpoint hk, hg n, ← hnode]

/-- Domain-valued staggered piecewise linear displacement `U₁(t) ∈ D(A)`. -/
noncomputable def staggeredU₁Dom {A : SelfAdjointPosDefOperator H} (k : ℝ)
    (U : ℤ → A.op.domain) (t : ℝ) : A.op.domain :=
  pwLinear (-k / 2) k (fun n ↦ midU U (n - 1)) t

theorem staggeredU₁Dom_def {A : SelfAdjointPosDefOperator H} (k : ℝ)
    (U : ℤ → A.op.domain) (t : ℝ) :
    staggeredU₁Dom k U t = pwLinear (-k / 2) k (fun n ↦ midU U (n - 1)) t :=
  rfl

theorem staggeredU₁Dom_coe {A : SelfAdjointPosDefOperator H} {k : ℝ} (hk : 0 < k)
    (U : ℤ → A.op.domain) (t : ℝ) :
    (staggeredU₁Dom k U t : H) = staggeredU₁ k U t := by
  set n := cellIndex (-k / 2) k t
  have ht : gridNode (-k / 2) k n ≤ t ∧ t < gridNode (-k / 2) k (n + 1) :=
    (cellIndex_eq_iff hk n).1 rfl
  rw [staggeredU₁Dom, staggeredU₁_def,
    pwLinear_eq_on_Icc hk (fun m ↦ midU U (m - 1)) n ⟨ht.1, le_of_lt ht.2⟩,
    pwLinear_eq_on_Icc hk (fun m ↦ (midU U (m - 1) : H)) n ⟨ht.1, le_of_lt ht.2⟩]
  simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sub]

/-- Domain-valued staggered piecewise linear velocity `V₁(t) ∈ D(A)`. -/
noncomputable def staggeredV₁Dom {A : SelfAdjointPosDefOperator H} (k : ℝ)
    (V : ℤ → A.op.domain) (t : ℝ) : A.op.domain :=
  pwLinear 0 k (fun n ↦ nodeV V n) t

theorem staggeredV₁Dom_def {A : SelfAdjointPosDefOperator H} (k : ℝ)
    (V : ℤ → A.op.domain) (t : ℝ) :
    staggeredV₁Dom k V t = pwLinear 0 k (fun n ↦ nodeV V n) t :=
  rfl

theorem staggeredV₁Dom_coe {A : SelfAdjointPosDefOperator H} {k : ℝ} (hk : 0 < k)
    (V : ℤ → A.op.domain) (t : ℝ) :
    (staggeredV₁Dom k V t : H) = staggeredV₁ k V t := by
  set n := cellIndex 0 k t
  have ht : gridNode 0 k n ≤ t ∧ t < gridNode 0 k (n + 1) :=
    (cellIndex_eq_iff hk n).1 rfl
  rw [staggeredV₁Dom, staggeredV₁_def,
    pwLinear_eq_on_Icc hk (fun m ↦ nodeV V m) n ⟨ht.1, le_of_lt ht.2⟩,
    pwLinear_eq_on_Icc hk (fun m ↦ (nodeV V m : H)) n ⟨ht.1, le_of_lt ht.2⟩]
  simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sub]

/-- Velocity reconstruction `\hat{V}(t)` on `{(t^{n-1/2}, t^{n+1/2}]}`. -/
noncomputable def vHat (A : SelfAdjointPosDefOperator H) (k : ℝ)
    (U V : ℤ → A.op.domain) (g ruCell : ℤ → H) (t : ℝ) : H :=
  let n := cellIndex (-k / 2) k t
  let τ := t - gridNode (-k / 2) k n
  (V (n - 1) : H) +
    τ • (-(A.op (midU U (n - 1)) : H) + g n + ruCell n) +
    ((τ ^ 2) / (2 * k)) •
      (-((A.op (midU U n) : H) - (A.op (midU U (n - 1)) : H)) + (g (n + 1) - g n))

theorem vHat_def (A : SelfAdjointPosDefOperator H) (k : ℝ)
    (U V : ℤ → A.op.domain) (g ruCell : ℤ → H) (t : ℝ) :
    vHat A k U V g ruCell t =
      let n := cellIndex (-k / 2) k t
      let τ := t - gridNode (-k / 2) k n
      (V (n - 1) : H) +
        τ • (-(A.op (midU U (n - 1)) : H) + g n + ruCell n) +
        ((τ ^ 2) / (2 * k)) •
          (-((A.op (midU U n) : H) - (A.op (midU U (n - 1)) : H)) + (g (n + 1) - g n)) :=
  rfl

theorem vHat_eq_on_Ico {A : SelfAdjointPosDefOperator H} {k : ℝ} (hk : 0 < k)
    (U V : ℤ → A.op.domain) (g ruCell : ℤ → H) (n : ℤ) {t : ℝ}
    (ht : t ∈ Set.Ico (gridNode (-k / 2) k n) (gridNode (-k / 2) k (n + 1))) :
    vHat A k U V g ruCell t =
      (V (n - 1) : H) +
        (t - gridNode (-k / 2) k n) • (-(A.op (midU U (n - 1)) : H) + g n + ruCell n) +
        (((t - gridNode (-k / 2) k n) ^ 2) / (2 * k)) •
          (-((A.op (midU U n) : H) - (A.op (midU U (n - 1)) : H)) + (g (n + 1) - g n)) := by
  have hidx : cellIndex (-k / 2) k t = n := (cellIndex_eq_iff hk n).2 ht
  simp only [vHat, hidx]

theorem vHat_eq_on_Icc {A : SelfAdjointPosDefOperator H} {N : ℕ} {k : ℝ} (hk : 0 < k)
    {fSrc : ℝ → H} {U V : ℤ → A.op.domain} {g ruCell : ℤ → H}
    {rvCellDom : ℤ → A.op.domain}
    (hsch : IsStaggeredMidpointScheme A N k fSrc U V ruCell rvCellDom)
    (hg : IsMidpointSourceNodes k fSrc g)
    {n : ℤ} (hn0 : 0 ≤ n) (hnN : n < N) {t : ℝ}
    (ht : t ∈ Set.Icc (gridNode (-k / 2) k n) (gridNode (-k / 2) k (n + 1))) :
    vHat A k U V g ruCell t =
      (V (n - 1) : H) +
        (t - gridNode (-k / 2) k n) • (-(A.op (midU U (n - 1)) : H) + g n + ruCell n) +
        (((t - gridNode (-k / 2) k n) ^ 2) / (2 * k)) •
          (-((A.op (midU U n) : H) - (A.op (midU U (n - 1)) : H)) + (g (n + 1) - g n)) := by
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · exact vHat_eq_on_Ico hk U V g ruCell n ⟨ht.1, hlt⟩
  · have hlt2 : gridNode (-k / 2) k (n + 1) < gridNode (-k / 2) k (n + 1 + 1) := by
      rw [gridNode_add_one (-k / 2) k (n + 1)]
      linarith
    have hleft : vHat A k U V g ruCell (gridNode (-k / 2) k (n + 1)) = (V n : H) := by
      rw [vHat_eq_on_Ico hk U V g ruCell (n + 1) ⟨le_rfl, hlt2⟩]
      simp
    rw [hleft, gridNode_add_one, add_sub_cancel_left]
    have hk0 : k ≠ 0 := ne_of_gt hk
    have hk2 : k ^ 2 / (2 * k) = k / 2 := by field_simp [hk0]
    rw [hk2]
    have hsv := hsch.step_v n hn0 hnN
    have hvn : (V n : H) = (V (n - 1) : H) + k • fwdDiff k (fun m ↦ (V m : H)) (n - 1) := by
      rw [fwdDiff_def, sub_add_cancel, smul_smul, mul_inv_cancel₀ hk0, one_smul]
      abel
    have hmid : (1 / 2 : ℝ) • (g n + g (n + 1)) = fSrc (gridNode 0 k n) := hg n
    have hdiff : fwdDiff k (fun m ↦ (V m : H)) (n - 1) =
        -(1 / 2 : ℝ) • ((A.op (midU U n) : H) + (A.op (midU U (n - 1)) : H)) +
          (1 / 2 : ℝ) • (g n + g (n + 1)) + ruCell n := by
      rw [hmid, eq_sub_of_add_eq hsv]
      module
    rw [hvn, hdiff]
    module

/-- Nodal interpolation `\hat{V}(t^{n+1/2}) = V^{n+1/2}` for `-1 ≤ n < N`. -/
theorem vHat_at_half_node {A : SelfAdjointPosDefOperator H} {N : ℕ} {k : ℝ} (hk : 0 < k)
    {fSrc : ℝ → H} {U V : ℤ → A.op.domain} {g ruCell : ℤ → H}
    {rvCellDom : ℤ → A.op.domain}
    (hsch : IsStaggeredMidpointScheme A N k fSrc U V ruCell rvCellDom)
    (hg : IsMidpointSourceNodes k fSrc g)
    {n : ℤ} (hn1 : -1 ≤ n) (hnN : n < N) :
    vHat A k U V g ruCell (gridNode (k / 2) k n) = (V n : H) := by
  have hnode : gridNode (k / 2) k n = gridNode (-k / 2) k (n + 1) := by
    rw [gridNode_half_shift_eq k (n + 1), add_sub_cancel_right]
  rw [hnode]
  rcases eq_or_lt_of_le hn1 with rfl | hgt
  · have hlt : gridNode (-k / 2) k (-1 + 1) < gridNode (-k / 2) k (-1 + 1 + 1) := by
      rw [gridNode_add_one (-k / 2) k (-1 + 1)]
      linarith
    rw [vHat_eq_on_Ico hk U V g ruCell (-1 + 1) ⟨le_rfl, hlt⟩]
    simp
  · have hmem : gridNode (-k / 2) k (n + 1) ∈
        Set.Icc (gridNode (-k / 2) k n) (gridNode (-k / 2) k (n + 1)) := by
      rw [gridNode_add_one]
      exact ⟨by linarith, le_rfl⟩
    rw [vHat_eq_on_Icc hk hsch hg (by omega) hnN hmem, gridNode_add_one, add_sub_cancel_left]
    have hk0 : k ≠ 0 := ne_of_gt hk
    have hk2 : k ^ 2 / (2 * k) = k / 2 := by field_simp [hk0]
    rw [hk2]
    have hsv := hsch.step_v n (by omega) hnN
    have hvn : (V n : H) = (V (n - 1) : H) + k • fwdDiff k (fun m ↦ (V m : H)) (n - 1) := by
      rw [fwdDiff_def, sub_add_cancel, smul_smul, mul_inv_cancel₀ hk0, one_smul]
      abel
    have hmid : (1 / 2 : ℝ) • (g n + g (n + 1)) = fSrc (gridNode 0 k n) := hg n
    have hdiff : fwdDiff k (fun m ↦ (V m : H)) (n - 1) =
        -(1 / 2 : ℝ) • ((A.op (midU U n) : H) + (A.op (midU U (n - 1)) : H)) +
          (1 / 2 : ℝ) • (g n + g (n + 1)) + ruCell n := by
      rw [hmid, eq_sub_of_add_eq hsv]
      module
    rw [hvn, hdiff]
    module

/-- Global continuity of `\hat{V}` on `[0, t^N]`. -/
theorem vHat_continuousOn_Icc {A : SelfAdjointPosDefOperator H} {N : ℕ} {k : ℝ} (hk : 0 < k)
    {fSrc : ℝ → H} {U V : ℤ → A.op.domain} {g ruCell : ℤ → H}
    {rvCellDom : ℤ → A.op.domain}
    (hsch : IsStaggeredMidpointScheme A N k fSrc U V ruCell rvCellDom)
    (hg : IsMidpointSourceNodes k fSrc g) :
    ContinuousOn (vHat A k U V g ruCell) (Set.Icc (0 : ℝ) (gridNode 0 k N)) := by
  have hind : ∀ M : ℕ, M ≤ N →
      ContinuousOn (vHat A k U V g ruCell)
        (Set.Icc (gridNode (-k / 2) k 0) (gridNode (-k / 2) k M)) := by
    intro M hMN
    induction M with
    | zero =>
      simp only [Nat.cast_zero, Set.Icc_self]
      exact continuousOn_singleton _ _
    | succ M ih =>
      have hprev := ih (Nat.le_of_succ_le hMN)
      have hcell : ContinuousOn (vHat A k U V g ruCell)
          (Set.Icc (gridNode (-k / 2) k M) (gridNode (-k / 2) k (M + 1))) := by
        have hpoly : Continuous (fun t : ℝ ↦
            (V ((M : ℤ) - 1) : H) +
              (t - gridNode (-k / 2) k M) • (-(A.op (midU U ((M : ℤ) - 1)) : H) + g M + ruCell M) +
              (((t - gridNode (-k / 2) k M) ^ 2) / (2 * k)) •
                (-((A.op (midU U M) : H) - (A.op (midU U ((M : ℤ) - 1)) : H)) +
                  (g ((M : ℤ) + 1) - g M))) := by
          fun_prop
        refine hpoly.continuousOn.congr fun t ht ↦ ?_
        have ht' : t ∈ Set.Icc (gridNode (-k / 2) k M) (gridNode (-k / 2) k ((M : ℤ) + 1)) := by
          simpa [Nat.cast_add, Nat.cast_one] using ht
        exact vHat_eq_on_Icc hk hsch hg (by omega) (by exact_mod_cast Nat.lt_of_succ_le hMN) ht'
      have hunion := hprev.union_of_isClosed hcell isClosed_Icc isClosed_Icc
      have heq : Set.Icc (gridNode (-k / 2) k 0) (gridNode (-k / 2) k M) ∪
          Set.Icc (gridNode (-k / 2) k M) (gridNode (-k / 2) k (M + 1)) =
          Set.Icc (gridNode (-k / 2) k 0) (gridNode (-k / 2) k (M + 1)) := by
        apply Set.Icc_union_Icc_eq_Icc
        · simp only [gridNode_def]; push_cast; nlinarith
        · simp only [gridNode_def]; push_cast; nlinarith
      rwa [heq] at hunion
  have hmain := hind N le_rfl
  have hlast : ContinuousOn (vHat A k U V g ruCell)
      (Set.Icc (gridNode (-k / 2) k N) (gridNode 0 k N)) := by
    have hpoly : Continuous (fun t : ℝ ↦
        (V ((N : ℤ) - 1) : H) +
          (t - gridNode (-k / 2) k N) • (-(A.op (midU U ((N : ℤ) - 1)) : H) + g N + ruCell N) +
          (((t - gridNode (-k / 2) k N) ^ 2) / (2 * k)) •
            (-((A.op (midU U N) : H) - (A.op (midU U ((N : ℤ) - 1)) : H)) +
              (g ((N : ℤ) + 1) - g N))) := by
      fun_prop
    refine hpoly.continuousOn.congr fun t ht ↦ ?_
    have hlt : t < gridNode (-k / 2) k ((N : ℤ) + 1) := by
      have h1 : gridNode 0 k N < gridNode (-k / 2) k ((N : ℤ) + 1) := by
        simp only [gridNode_def, Int.cast_add, Int.cast_natCast, Int.cast_one]
        linarith
      exact lt_of_le_of_lt ht.2 h1
    exact vHat_eq_on_Ico hk U V g ruCell N ⟨ht.1, hlt⟩
  have hunion := hmain.union_of_isClosed hlast isClosed_Icc isClosed_Icc
  have heq : Set.Icc (gridNode (-k / 2) k 0) (gridNode (-k / 2) k N) ∪
      Set.Icc (gridNode (-k / 2) k N) (gridNode 0 k N) =
      Set.Icc (gridNode (-k / 2) k 0) (gridNode 0 k N) := by
    apply Set.Icc_union_Icc_eq_Icc <;> (simp only [gridNode_def]; push_cast; nlinarith)
  rw [heq] at hunion
  refine hunion.mono fun t ht ↦ ⟨?_, ht.2⟩
  have h0 : gridNode (-k / 2) k 0 ≤ 0 := by
    simp only [gridNode_def]
    linarith
  exact h0.trans ht.1

private theorem hasDerivAt_quad_step {k : ℝ} (hk : 0 < k) (a t : ℝ) (c y₀ d : H) :
    HasDerivAt (fun s : ℝ ↦ c + (s - a) • y₀ + (((s - a) ^ 2) / (2 * k)) • d)
      (y₀ + ((t - a) / k) • d) t := by
  have hk0 : k ≠ 0 := ne_of_gt hk
  have h1 : HasDerivAt (fun r : ℝ ↦ (r - a) • y₀) y₀ t := by
    simpa using ((hasDerivAt_id t).sub_const a).smul_const y₀
  have h2 : HasDerivAt (fun r : ℝ ↦ ((r - a) ^ 2) / (2 * k)) ((t - a) / k) t := by
    have hp : HasDerivAt (fun r : ℝ ↦ (r - a) ^ 2) ((2 : ℕ) * (t - a) ^ 1 * 1) t :=
      ((hasDerivAt_id t).sub_const a).pow 2
    convert hp.div_const (2 * k) using 1
    push_cast
    field_simp [hk0]
  simpa [add_assoc] using (h1.add (h2.smul_const d)).const_add c

/-- Derivative of `\hat{V}` on `(t^{n-1/2}, t^{n+1/2})`. -/
theorem vHat_hasDerivAt {A : SelfAdjointPosDefOperator H} {k : ℝ} (hk : 0 < k)
    (U V : ℤ → A.op.domain) (g ruCell : ℤ → H) (n : ℤ) {t : ℝ}
    (ht : t ∈ Set.Ioo (gridNode (-k / 2) k n) (gridNode (-k / 2) k (n + 1))) :
    HasDerivAt (vHat A k U V g ruCell)
      (-(A.op (staggeredU₁Dom k U t) : H) + tildeI1 k g t +
        pwConstLeft (-k / 2) k ruCell t) t := by
  let a := gridNode (-k / 2) k n
  let y₀ : H := -(A.op (midU U (n - 1)) : H) + g n + ruCell n
  let d : H := -((A.op (midU U n) : H) - (A.op (midU U (n - 1)) : H)) + (g (n + 1) - g n)
  let F : ℝ → H := fun s ↦ (V (n - 1) : H) + (s - a) • y₀ + (((s - a) ^ 2) / (2 * k)) • d
  have hF : HasDerivAt F (y₀ + ((t - a) / k) • d) t :=
    hasDerivAt_quad_step hk a t (V (n - 1) : H) y₀ d
  have ht_cc : t ∈ Set.Icc a (gridNode (-k / 2) k (n + 1)) := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  have hu1 : (A.op (staggeredU₁Dom k U t) : H) =
      (A.op (midU U (n - 1)) : H) +
        ((t - a) / k) • ((A.op (midU U n) : H) - (A.op (midU U (n - 1)) : H)) := by
    rw [staggeredU₁Dom, pwLinear_eq_on_Icc hk (fun m ↦ midU U (m - 1)) n ht_cc,
      add_sub_cancel_right]
    simp only [A.op.map_add, A.op.map_smul, A.op.map_sub, a]
  have hg1 : tildeI1 k g t = g n + ((t - a) / k) • (g (n + 1) - g n) := by
    rw [tildeI1, pwLinear_eq_on_Icc hk g n ht_cc]
  have hr1 : pwConstLeft (-k / 2) k ruCell t = ruCell n :=
    pwConstLeft_eq_on_Ioc hk ruCell n ⟨ht.1, le_of_lt ht.2⟩
  have hval : -(A.op (staggeredU₁Dom k U t) : H) + tildeI1 k g t +
      pwConstLeft (-k / 2) k ruCell t = y₀ + ((t - a) / k) • d := by
    rw [hu1, hg1, hr1]
    simp only [y₀, d]
    module
  rw [hval]
  refine hF.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact vHat_eq_on_Ico hk U V g ruCell n ⟨le_of_lt hs.1, hs.2⟩

/-- Integral representation
`\hat{V}(t) = V^{n-1/2} + \int_{t^{n-1/2}}^t (-A U_1 + \tilde{I}_1 f + \rho_U)`. -/
theorem vHat_eq_integral [CompleteSpace H] {A : SelfAdjointPosDefOperator H} {k : ℝ} (hk : 0 < k)
    (U V : ℤ → A.op.domain) (g ruCell : ℤ → H) (n : ℤ) {t : ℝ}
    (ht : t ∈ Set.Ico (gridNode (-k / 2) k n) (gridNode (-k / 2) k (n + 1))) :
    vHat A k U V g ruCell t =
      (V (n - 1) : H) +
        ∫ s in (gridNode (-k / 2) k n)..t,
          (-(A.op (staggeredU₁Dom k U s) : H) + tildeI1 k g s +
            pwConstLeft (-k / 2) k ruCell s) := by
  let a := gridNode (-k / 2) k n
  let y₀ : H := -(A.op (midU U (n - 1)) : H) + g n + ruCell n
  let d : H := -((A.op (midU U n) : H) - (A.op (midU U (n - 1)) : H)) + (g (n + 1) - g n)
  let G : ℝ → H := fun s ↦ y₀ + ((s - a) / k) • d
  have hG_int : (∫ s in a..t, G s) =
      (t - a) • y₀ + (((t - a) ^ 2) / (2 * k)) • d := by
    let F : ℝ → H := fun s ↦ (s - a) • y₀ + (((s - a) ^ 2) / (2 * k)) • d
    have hderiv : ∀ s ∈ Set.uIcc a t, HasDerivAt F (G s) s := by
      intro s _
      simpa [F] using hasDerivAt_quad_step hk a s (0 : H) y₀ d
    have hint : IntervalIntegrable G MeasureTheory.volume a t := by
      have hcont : Continuous G := by fun_prop
      exact hcont.intervalIntegrable a t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [F]
  have hae : ∀ s ∈ Set.Ioc a t,
      (-(A.op (staggeredU₁Dom k U s) : H) + tildeI1 k g s +
        pwConstLeft (-k / 2) k ruCell s) = G s := by
    intro s hs
    have hs_cc : s ∈ Set.Icc a (gridNode (-k / 2) k (n + 1)) :=
      ⟨le_of_lt hs.1, hs.2.trans (le_of_lt ht.2)⟩
    have hu1 : (A.op (staggeredU₁Dom k U s) : H) =
        (A.op (midU U (n - 1)) : H) +
          ((s - a) / k) • ((A.op (midU U n) : H) - (A.op (midU U (n - 1)) : H)) := by
      rw [staggeredU₁Dom, pwLinear_eq_on_Icc hk (fun m ↦ midU U (m - 1)) n hs_cc,
        add_sub_cancel_right]
      simp only [A.op.map_add, A.op.map_smul, A.op.map_sub, a]
    have hg1 : tildeI1 k g s = g n + ((s - a) / k) • (g (n + 1) - g n) := by
      rw [tildeI1, pwLinear_eq_on_Icc hk g n hs_cc]
    have hr1 : pwConstLeft (-k / 2) k ruCell s = ruCell n :=
      pwConstLeft_eq_on_Ioc hk ruCell n ⟨hs.1, hs.2.trans (le_of_lt ht.2)⟩
    rw [hu1, hg1, hr1]
    simp only [G, y₀, d]
    module
  have hint_eq : (∫ s in a..t,
      (-(A.op (staggeredU₁Dom k U s) : H) + tildeI1 k g s +
        pwConstLeft (-k / 2) k ruCell s)) = ∫ s in a..t, G s := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le ht.1]
    exact Filter.Eventually.of_forall hae
  rw [hint_eq, hG_int, vHat_eq_on_Ico hk U V g ruCell n ht, add_assoc]

/-- Domain-valued displacement reconstruction `\hat{U}(t) ∈ D(A)` on `{(t^{m-1}, t^m]}`. -/
noncomputable def uHatDom {A : SelfAdjointPosDefOperator H} (k : ℝ)
    (U V : ℤ → A.op.domain) (rvCellDom : ℤ → A.op.domain) (t : ℝ) : A.op.domain :=
  let m := cellIndex 0 k t
  let τ := t - gridNode 0 k m
  U m + τ • (nodeV V m + rvCellDom m) +
    ((τ ^ 2) / (2 * k)) • (nodeV V (m + 1) - nodeV V m)

/-- Hilbert-space displacement reconstruction `\hat{U}(t)`. -/
noncomputable def uHat {A : SelfAdjointPosDefOperator H} (k : ℝ)
    (U V : ℤ → A.op.domain) (rvCellDom : ℤ → A.op.domain) (t : ℝ) : H :=
  (uHatDom k U V rvCellDom t : H)

theorem uHatDom_eq_on_Ico {A : SelfAdjointPosDefOperator H} {k : ℝ} (hk : 0 < k)
    (U V : ℤ → A.op.domain) (rvCellDom : ℤ → A.op.domain) (m : ℤ) {t : ℝ}
    (ht : t ∈ Set.Ico (gridNode 0 k m) (gridNode 0 k (m + 1))) :
    uHatDom k U V rvCellDom t =
      U m + (t - gridNode 0 k m) • (nodeV V m + rvCellDom m) +
        (((t - gridNode 0 k m) ^ 2) / (2 * k)) • (nodeV V (m + 1) - nodeV V m) := by
  have hidx : cellIndex 0 k t = m := (cellIndex_eq_iff hk m).2 ht
  simp only [uHatDom, hidx]

theorem uHatDom_eq_on_Icc {A : SelfAdjointPosDefOperator H} {N : ℕ} {k : ℝ} (hk : 0 < k)
    {fSrc : ℝ → H} {U V : ℤ → A.op.domain} {ruCell : ℤ → H}
    {rvCellDom : ℤ → A.op.domain}
    (hsch : IsStaggeredMidpointScheme A N k fSrc U V ruCell rvCellDom)
    {m : ℤ} (hm0 : 0 ≤ m) (hmN : m < N) {t : ℝ}
    (ht : t ∈ Set.Icc (gridNode 0 k m) (gridNode 0 k (m + 1))) :
    uHatDom k U V rvCellDom t =
      U m + (t - gridNode 0 k m) • (nodeV V m + rvCellDom m) +
        (((t - gridNode 0 k m) ^ 2) / (2 * k)) • (nodeV V (m + 1) - nodeV V m) := by
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · exact uHatDom_eq_on_Ico hk U V rvCellDom m ⟨ht.1, hlt⟩
  · ext
    have hlt2 : gridNode 0 k (m + 1) < gridNode 0 k (m + 1 + 1) := by
      rw [gridNode_add_one 0 k (m + 1)]
      linarith
    have hleft : (uHatDom k U V rvCellDom (gridNode 0 k (m + 1)) : H) = (U (m + 1) : H) := by
      rw [uHatDom_eq_on_Ico hk U V rvCellDom (m + 1) ⟨le_rfl, hlt2⟩]
      simp
    rw [hleft, gridNode_add_one, add_sub_cancel_left]
    have hk0 : k ≠ 0 := ne_of_gt hk
    have hk2 : k ^ 2 / (2 * k) = k / 2 := by field_simp [hk0]
    rw [hk2]
    have hsu := hsch.step_u m hm0 hmN
    have hum : (U (m + 1) : H) = (U m : H) + k • fwdDiff k (fun j ↦ (U j : H)) m := by
      rw [fwdDiff_def, smul_smul, mul_inv_cancel₀ hk0, one_smul]
      abel
    have hdiff : fwdDiff k (fun j ↦ (U j : H)) m =
        (1 / 2 : ℝ) • ((nodeV V (m + 1) : H) + (nodeV V m : H)) + (rvCellDom m : H) :=
      sub_eq_iff_eq_add'.mp hsu
    rw [hum, hdiff, smul_add, smul_add]
    have hhalf : (k / 2 : ℝ) = k * (1 / 2 : ℝ) := by ring
    rw [hhalf, ← smul_smul]
    simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sub]
    module

/-- Nodal interpolation `\hat{U}(t^m) = U^m` for `0 ≤ m ≤ N`. -/
theorem uHatDom_at_node {A : SelfAdjointPosDefOperator H} {N : ℕ} {k : ℝ} (hk : 0 < k)
    {fSrc : ℝ → H} {U V : ℤ → A.op.domain} {ruCell : ℤ → H}
    {rvCellDom : ℤ → A.op.domain}
    (hsch : IsStaggeredMidpointScheme A N k fSrc U V ruCell rvCellDom)
    {m : ℤ} (hm0 : 0 ≤ m) (hmN : m ≤ N) :
    uHatDom k U V rvCellDom (gridNode 0 k m) = U m := by
  rcases lt_or_eq_of_le hmN with hlt | rfl
  · have hmem : gridNode 0 k m ∈ Set.Icc (gridNode 0 k m) (gridNode 0 k (m + 1)) := by
      rw [gridNode_add_one]
      exact ⟨le_rfl, by linarith⟩
    rw [uHatDom_eq_on_Icc hk hsch hm0 hlt hmem]
    simp
  · have hlt2 : gridNode 0 k N < gridNode 0 k ((N : ℤ) + 1) := by
      rw [gridNode_add_one]
      linarith
    rw [uHatDom_eq_on_Ico hk U V rvCellDom N ⟨le_rfl, hlt2⟩]
    simp

/-- Global continuity of `t ↦ A^{1/2} \hat{U}(t)` on `[0, t^N]`. -/
theorem uHat_sqrt_continuousOn_Icc {A : SelfAdjointPosDefOperator H} {N : ℕ} {k : ℝ} (hk : 0 < k)
    {fSrc : ℝ → H} {U V : ℤ → A.op.domain} {ruCell : ℤ → H}
    {rvCellDom : ℤ → A.op.domain}
    (hsch : IsStaggeredMidpointScheme A N k fSrc U V ruCell rvCellDom) :
    ContinuousOn (fun t ↦ A.sqrtOp (A.toSqrtDomain (uHatDom k U V rvCellDom t)))
      (Set.Icc (0 : ℝ) (gridNode 0 k N)) := by
  have hind : ∀ M : ℕ, M ≤ N →
      ContinuousOn (fun t ↦ A.sqrtOp (A.toSqrtDomain (uHatDom k U V rvCellDom t)))
        (Set.Icc (gridNode 0 k 0) (gridNode 0 k M)) := by
    intro M hMN
    induction M with
    | zero =>
      simp only [Nat.cast_zero, Set.Icc_self]
      exact continuousOn_singleton _ _
    | succ M ih =>
      have hprev := ih (Nat.le_of_succ_le hMN)
      have hcell : ContinuousOn (fun t ↦ A.sqrtOp (A.toSqrtDomain (uHatDom k U V rvCellDom t)))
          (Set.Icc (gridNode 0 k M) (gridNode 0 k (M + 1))) := by
        have hpoly : Continuous (fun t : ℝ ↦
            A.sqrtOp (A.toSqrtDomain (U M)) +
              (t - gridNode 0 k M) •
                (A.sqrtOp (A.toSqrtDomain (nodeV V M)) +
                  A.sqrtOp (A.toSqrtDomain (rvCellDom M))) +
              (((t - gridNode 0 k M) ^ 2) / (2 * k)) •
                (A.sqrtOp (A.toSqrtDomain (nodeV V ((M : ℤ) + 1))) -
                  A.sqrtOp (A.toSqrtDomain (nodeV V M)))) := by
          fun_prop
        refine hpoly.continuousOn.congr fun t ht ↦ ?_
        have ht' : t ∈ Set.Icc (gridNode 0 k M) (gridNode 0 k ((M : ℤ) + 1)) := by
          simpa [Nat.cast_add, Nat.cast_one] using ht
        rw [uHatDom_eq_on_Icc hk hsch (by omega) (by exact_mod_cast Nat.lt_of_succ_le hMN) ht']
        simp only [A.sqrtOp_toSqrtDomain_add, A.sqrtOp_toSqrtDomain_smul,
          A.sqrtOp_toSqrtDomain_sub]
      have hunion := hprev.union_of_isClosed hcell isClosed_Icc isClosed_Icc
      have heq : Set.Icc (gridNode 0 k 0) (gridNode 0 k M) ∪
          Set.Icc (gridNode 0 k M) (gridNode 0 k (M + 1)) =
          Set.Icc (gridNode 0 k 0) (gridNode 0 k (M + 1)) := by
        apply Set.Icc_union_Icc_eq_Icc
        · simp only [gridNode_def]; push_cast; nlinarith
        · simp only [gridNode_def]; push_cast; nlinarith
      rwa [heq] at hunion
  simpa using hind N le_rfl

/-- Derivative of `\hat{U}` in `H` on `(t^m, t^{m+1})`. -/
theorem uHat_hasDerivAt {A : SelfAdjointPosDefOperator H} {k : ℝ} (hk : 0 < k)
    (U V : ℤ → A.op.domain) (rvCellDom : ℤ → A.op.domain) (m : ℤ) {t : ℝ}
    (ht : t ∈ Set.Ioo (gridNode 0 k m) (gridNode 0 k (m + 1))) :
    HasDerivAt (uHat k U V rvCellDom)
      (staggeredV₁ k V t + pwConstLeft 0 k (fun j ↦ (rvCellDom j : H)) t) t := by
  let a := gridNode 0 k m
  let y₀ : H := (nodeV V m : H) + (rvCellDom m : H)
  let d : H := (nodeV V (m + 1) : H) - (nodeV V m : H)
  let F : ℝ → H := fun s ↦ (U m : H) + (s - a) • y₀ + (((s - a) ^ 2) / (2 * k)) • d
  have hF : HasDerivAt F (y₀ + ((t - a) / k) • d) t :=
    hasDerivAt_quad_step hk a t (U m : H) y₀ d
  have ht_cc : t ∈ Set.Icc a (gridNode 0 k (m + 1)) := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  have hv1 : staggeredV₁ k V t =
      (nodeV V m : H) + ((t - a) / k) • ((nodeV V (m + 1) : H) - (nodeV V m : H)) := by
    rw [staggeredV₁_def, pwLinear_eq_on_Icc hk (fun j ↦ (nodeV V j : H)) m ht_cc]
  have hr1 : pwConstLeft 0 k (fun j ↦ (rvCellDom j : H)) t = (rvCellDom m : H) :=
    pwConstLeft_eq_on_Ioc hk (fun j ↦ (rvCellDom j : H)) m ⟨ht.1, le_of_lt ht.2⟩
  have hval : staggeredV₁ k V t + pwConstLeft 0 k (fun j ↦ (rvCellDom j : H)) t =
      y₀ + ((t - a) / k) • d := by
    rw [hv1, hr1]
    simp only [y₀, d]
    module
  rw [hval]
  refine hF.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  have heq := uHatDom_eq_on_Ico hk U V rvCellDom m ⟨le_of_lt hs.1, hs.2⟩
  have hcoe := congrArg (Subtype.val : A.op.domain → H) heq
  simpa [uHat, F, y₀, d, a] using hcoe

/-- Derivative of `t ↦ A^{1/2} \hat{U}(t)` on `(t^m, t^{m+1})`. -/
theorem uHat_sqrt_hasDerivAt {A : SelfAdjointPosDefOperator H} {k : ℝ} (hk : 0 < k)
    (U V : ℤ → A.op.domain) (rvCellDom : ℤ → A.op.domain) (m : ℤ) {t : ℝ}
    (ht : t ∈ Set.Ioo (gridNode 0 k m) (gridNode 0 k (m + 1))) :
    HasDerivAt (fun s ↦ A.sqrtOp (A.toSqrtDomain (uHatDom k U V rvCellDom s)))
      (A.sqrtOp (A.toSqrtDomain (staggeredV₁Dom k V t + rvCellDom m))) t := by
  let a := gridNode 0 k m
  let y₀ : H := A.sqrtOp (A.toSqrtDomain (nodeV V m)) + A.sqrtOp (A.toSqrtDomain (rvCellDom m))
  let d : H := A.sqrtOp (A.toSqrtDomain (nodeV V (m + 1))) - A.sqrtOp (A.toSqrtDomain (nodeV V m))
  let F : ℝ → H := fun s ↦ A.sqrtOp (A.toSqrtDomain (U m)) + (s - a) • y₀ +
    (((s - a) ^ 2) / (2 * k)) • d
  have hF : HasDerivAt F (y₀ + ((t - a) / k) • d) t :=
    hasDerivAt_quad_step hk a t (A.sqrtOp (A.toSqrtDomain (U m))) y₀ d
  have ht_cc : t ∈ Set.Icc a (gridNode 0 k (m + 1)) := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  have hval : A.sqrtOp (A.toSqrtDomain (staggeredV₁Dom k V t + rvCellDom m)) =
      y₀ + ((t - a) / k) • d := by
    have hv1 : staggeredV₁Dom k V t =
        nodeV V m + ((t - a) / k) • (nodeV V (m + 1) - nodeV V m) := by
      rw [staggeredV₁Dom, pwLinear_eq_on_Icc hk (fun j ↦ nodeV V j) m ht_cc]
    rw [hv1]
    simp only [A.sqrtOp_toSqrtDomain_add, A.sqrtOp_toSqrtDomain_smul,
      A.sqrtOp_toSqrtDomain_sub, y₀, d]
    module
  rw [hval]
  refine hF.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  rw [uHatDom_eq_on_Ico hk U V rvCellDom m ⟨le_of_lt hs.1, hs.2⟩]
  simp only [A.sqrtOp_toSqrtDomain_add, A.sqrtOp_toSqrtDomain_smul,
    A.sqrtOp_toSqrtDomain_sub, F, y₀, d, a]

/-- Integral representation `\hat{U}(t) = U^m + \int_{t^m}^t (V_1 + \rho_V)`. -/
theorem uHat_eq_integral [CompleteSpace H] {A : SelfAdjointPosDefOperator H} {k : ℝ} (hk : 0 < k)
    (U V : ℤ → A.op.domain) (rvCellDom : ℤ → A.op.domain) (m : ℤ) {t : ℝ}
    (ht : t ∈ Set.Ico (gridNode 0 k m) (gridNode 0 k (m + 1))) :
    uHat k U V rvCellDom t =
      (U m : H) +
        ∫ s in (gridNode 0 k m)..t,
          (staggeredV₁ k V s + pwConstLeft 0 k (fun j ↦ (rvCellDom j : H)) s) := by
  let a := gridNode 0 k m
  let y₀ : H := (nodeV V m : H) + (rvCellDom m : H)
  let d : H := (nodeV V (m + 1) : H) - (nodeV V m : H)
  let G : ℝ → H := fun s ↦ y₀ + ((s - a) / k) • d
  have hG_int : (∫ s in a..t, G s) = (t - a) • y₀ + (((t - a) ^ 2) / (2 * k)) • d := by
    let F : ℝ → H := fun s ↦ (s - a) • y₀ + (((s - a) ^ 2) / (2 * k)) • d
    have hderiv : ∀ s ∈ Set.uIcc a t, HasDerivAt F (G s) s := by
      intro s _
      simpa [F] using hasDerivAt_quad_step hk a s (0 : H) y₀ d
    have hint : IntervalIntegrable G MeasureTheory.volume a t := by
      have hcont : Continuous G := by fun_prop
      exact hcont.intervalIntegrable a t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [F]
  have hae : ∀ s ∈ Set.Ioc a t,
      (staggeredV₁ k V s + pwConstLeft 0 k (fun j ↦ (rvCellDom j : H)) s) = G s := by
    intro s hs
    have hs_cc : s ∈ Set.Icc a (gridNode 0 k (m + 1)) :=
      ⟨le_of_lt hs.1, hs.2.trans (le_of_lt ht.2)⟩
    have hv1 : staggeredV₁ k V s =
        (nodeV V m : H) + ((s - a) / k) • ((nodeV V (m + 1) : H) - (nodeV V m : H)) := by
      rw [staggeredV₁_def, pwLinear_eq_on_Icc hk (fun j ↦ (nodeV V j : H)) m hs_cc]
    have hr1 : pwConstLeft 0 k (fun j ↦ (rvCellDom j : H)) s = (rvCellDom m : H) :=
      pwConstLeft_eq_on_Ioc hk (fun j ↦ (rvCellDom j : H)) m ⟨hs.1, hs.2.trans (le_of_lt ht.2)⟩
    rw [hv1, hr1]
    simp only [G, y₀, d]
    module
  have hint_eq : (∫ s in a..t,
      (staggeredV₁ k V s + pwConstLeft 0 k (fun j ↦ (rvCellDom j : H)) s)) =
      ∫ s in a..t, G s := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le ht.1]
    exact Filter.Eventually.of_forall hae
  have heq := uHatDom_eq_on_Ico hk U V rvCellDom m ht
  have hcoe := congrArg (Subtype.val : A.op.domain → H) heq
  rw [hint_eq, hG_int]
  simpa [uHat, a, y₀, d, add_assoc] using hcoe

end Reconstructions

end Papers.arxiv_1411_7572
