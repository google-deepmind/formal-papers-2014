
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

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Topology.Order.Compact
public import Papers.arxiv_1411_7572.Reconstructions

/-!
# Error Equations and A Posteriori Energy Bounds

This module formalizes Section 3.2 (lines 741–821) of Georgoulis, Lakkis,
Makridakis, and Virtanen (`arXiv:1411.7572v1`):

## Main declarations

- `uHatErr`, `vHatErr`: reconstruction errors `\hat{e}_U = u - \hat{U}` and
  `\hat{e}_V = u' - \hat{V}`.
- `residualR1`, `residualR2`, `residualR2Sqrt`, `residualRf`: residuals `\mathcal{R}_1`,
  `\mathcal{R}_2`, `\mathcal{R}_f` (Eq. (3.3)).
- `error_eq_u_hasDerivAt`, `error_eq_v_hasDerivAt`: reconstruction error system Eq. (3.2).
- `half_energyNorm_sq_hasDerivAt`, `half_energyNorm_sq_deriv_le`: energy differentiation identity
  and Cauchy-Schwarz bound.
- `main_a_posteriori_estimate`: Theorem 3.1, proving
  `sup_{t ∈ [0, t^N]} |||(ê_U, ê_V)(t)|||² ≤`
  `2 |||(ê_U, ê_V)(0)|||² + 4 (∫_0^{t^N} |||(R_2, R_1 + R_f)||| dt)²`.
- `direct_approximation_error_bound`: triangle-inequality corollary for `(u - U, u' - V)`.
- `scalarIdentityOperator`, `nonVacuous_scalar_wave_example`: non-trivial instantiation
  verifying joint satisfiability of the theorem hypotheses.

## Source correspondence

- Section 3.2 (lines 741–821): error system Eq. (3.2), residuals Eq. (3.3),
  energy differentiation identity, Theorem 3.1, and triangle-inequality corollary.
-/

@[expose] public section

namespace Papers.arxiv_1411_7572

open scoped RealInnerProductSpace

section ErrorEquationsAndMainTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Displacement reconstruction error `\hat{e}_U = u - \hat{U} ∈ D(A)`. -/
noncomputable def uHatErr {A : SelfAdjointPosDefOperator H} (k : ℝ)
    (u : ℝ → A.op.domain) (U V : ℤ → A.op.domain) (rvCellDom : ℤ → A.op.domain)
    (t : ℝ) : A.op.domain :=
  u t - uHatDom k U V rvCellDom t

theorem uHatErr_def {A : SelfAdjointPosDefOperator H} (k : ℝ)
    (u : ℝ → A.op.domain) (U V : ℤ → A.op.domain) (rvCellDom : ℤ → A.op.domain)
    (t : ℝ) :
    uHatErr k u U V rvCellDom t = u t - uHatDom k U V rvCellDom t :=
  rfl

/-- Velocity reconstruction error `\hat{e}_V = u' - \hat{V} ∈ H`. -/
noncomputable def vHatErr (A : SelfAdjointPosDefOperator H) (k : ℝ)
    (v : ℝ → H) (U V : ℤ → A.op.domain) (g ruCell : ℤ → H) (t : ℝ) : H :=
  v t - vHat A k U V g ruCell t

theorem vHatErr_def (A : SelfAdjointPosDefOperator H) (k : ℝ)
    (v : ℝ → H) (U V : ℤ → A.op.domain) (g ruCell : ℤ → H) (t : ℝ) :
    vHatErr A k v U V g ruCell t = v t - vHat A k U V g ruCell t :=
  rfl

/-- Residual `\mathcal{R}_1 = -A(\hat{U} - U_1) - \rho_U` (Eq. (3.3)). -/
noncomputable def residualR1 (A : SelfAdjointPosDefOperator H) (k : ℝ)
    (U V : ℤ → A.op.domain) (ruCell : ℤ → H) (rvCellDom : ℤ → A.op.domain) (t : ℝ) : H :=
  -(A.op (uHatDom k U V rvCellDom t - staggeredU₁Dom k U t) : H) -
    pwConstLeft (-k / 2) k ruCell t

/-- Residual `\mathcal{R}_2 = \hat{V} - V_1 - \rho_V` in `H` (Eq. (3.3)). -/
noncomputable def residualR2 (A : SelfAdjointPosDefOperator H) (k : ℝ)
    (U V : ℤ → A.op.domain) (g ruCell : ℤ → H) (rvCellDom : ℤ → A.op.domain) (t : ℝ) : H :=
  vHat A k U V g ruCell t - staggeredV₁ k V t -
    pwConstLeft 0 k (fun j ↦ (rvCellDom j : H)) t

/-- Regularity predicate ensuring `\hat{V}(t) ∈ D(A^{1/2})` so `\mathcal{R}_2(t) ∈ D(A^{1/2})`. -/
def HasSqrtRegularData (A : SelfAdjointPosDefOperator H)
    (U : ℤ → A.op.domain) (g ruCell : ℤ → H) : Prop :=
  (∀ m : ℤ, (A.op (U m) : H) ∈ A.sqrtOp.domain) ∧
  (∀ m : ℤ, g m ∈ A.sqrtOp.domain) ∧
  (∀ m : ℤ, ruCell m ∈ A.sqrtOp.domain)

theorem vHat_mem_sqrtDomain {A : SelfAdjointPosDefOperator H} (k : ℝ)
    {U V : ℤ → A.op.domain} {g ruCell : ℤ → H}
    (hreg : HasSqrtRegularData A U g ruCell) (t : ℝ) :
    vHat A k U V g ruCell t ∈ A.sqrtOp.domain := by
  rcases hreg with ⟨hAU, hg, hru⟩
  have hAmid : ∀ m : ℤ, (A.op (midU U m) : H) ∈ A.sqrtOp.domain := by
    intro m
    simp only [midU_def, A.op.map_smul, A.op.map_add]
    exact A.sqrtOp.domain.smul_mem _ (A.sqrtOp.domain.add_mem (hAU (m + 1)) (hAU m))
  rw [vHat_def]
  refine A.sqrtOp.domain.add_mem (A.sqrtOp.domain.add_mem (A.domain_le (V _).2) ?_) ?_
  · refine A.sqrtOp.domain.smul_mem _ (A.sqrtOp.domain.add_mem (A.sqrtOp.domain.add_mem ?_ ?_) ?_)
    · exact A.sqrtOp.domain.neg_mem (hAmid _)
    · exact hg _
    · exact hru _
  · refine A.sqrtOp.domain.smul_mem _ (A.sqrtOp.domain.add_mem ?_ ?_)
    · exact A.sqrtOp.domain.neg_mem (A.sqrtOp.domain.sub_mem (hAmid _) (hAmid _))
    · exact A.sqrtOp.domain.sub_mem (hg _) (hg _)

/-- Element of `D(A^{1/2})` representing `\mathcal{R}_2(t) = \hat{V}(t) - V_1(t) - \rho_V(t)`. -/
noncomputable def residualR2Sqrt (A : SelfAdjointPosDefOperator H) (k : ℝ)
    (U V : ℤ → A.op.domain) (g ruCell : ℤ → H) (rvCellDom : ℤ → A.op.domain)
    (hreg : HasSqrtRegularData A U g ruCell) (t : ℝ) : A.sqrtOp.domain :=
  ⟨vHat A k U V g ruCell t, vHat_mem_sqrtDomain k hreg t⟩ -
    A.toSqrtDomain (staggeredV₁Dom k V t) -
    A.toSqrtDomain (pwConstLeft 0 k rvCellDom t)

theorem residualR2Sqrt_coe {A : SelfAdjointPosDefOperator H} {k : ℝ} (hk : 0 < k)
    (U V : ℤ → A.op.domain) (g ruCell : ℤ → H) (rvCellDom : ℤ → A.op.domain)
    (hreg : HasSqrtRegularData A U g ruCell) (t : ℝ) :
    (residualR2Sqrt A k U V g ruCell rvCellDom hreg t : H) =
      residualR2 A k U V g ruCell rvCellDom t := by
  simp only [residualR2Sqrt, residualR2, Submodule.coe_sub,
    SelfAdjointPosDefOperator.coe_toSqrtDomain, staggeredV₁Dom_coe hk]
  congr 1

/-- Data residual `\mathcal{R}_f = f - \tilde{I}_1 f` (Eq. (3.3)). -/
noncomputable def residualRf (k : ℝ) (fSrc : ℝ → H) (g : ℤ → H) (t : ℝ) : H :=
  fSrc t - tildeI1 k g t

/-- Error equation `\hat{e}_U' - \hat{e}_V = \mathcal{R}_2` (Eq. (3.2), second line). -/
theorem error_eq_u_hasDerivAt {A : SelfAdjointPosDefOperator H} {T k : ℝ} (hk : 0 < k)
    {fSrc : ℝ → H} {u₀ : A.op.domain} {v₀ : H} {u : ℝ → A.op.domain} {v : ℝ → H}
    (hsol : IsWaveSolution A T fSrc u₀ v₀ u v)
    (U V : ℤ → A.op.domain) (g ruCell : ℤ → H) (rvCellDom : ℤ → A.op.domain)
    (m : ℤ) {t : ℝ} (htT : t ∈ Set.Icc (0 : ℝ) T)
    (ht : t ∈ Set.Ioo (gridNode 0 k m) (gridNode 0 k (m + 1))) :
    HasDerivAt (fun s ↦ (uHatErr k u U V rvCellDom s : H))
      (vHatErr A k v U V g ruCell t + residualR2 A k U V g ruCell rvCellDom t) t := by
  have h1 := (hsol.deriv_pos t htT).sub (uHat_hasDerivAt hk U V rvCellDom m ht)
  have heq : v t - (staggeredV₁ k V t + pwConstLeft 0 k (fun j ↦ (rvCellDom j : H)) t) =
      vHatErr A k v U V g ruCell t + residualR2 A k U V g ruCell rvCellDom t := by
    simp only [vHatErr, residualR2]
    abel
  rw [heq] at h1
  exact h1

/-- Error equation `\hat{e}_V' + A \hat{e}_U = \mathcal{R}_1 + \mathcal{R}_f`
(Eq. (3.2), first line). -/
theorem error_eq_v_hasDerivAt {A : SelfAdjointPosDefOperator H} {T k : ℝ} (hk : 0 < k)
    {fSrc : ℝ → H} {u₀ : A.op.domain} {v₀ : H} {u : ℝ → A.op.domain} {v : ℝ → H}
    (hsol : IsWaveSolution A T fSrc u₀ v₀ u v)
    (U V : ℤ → A.op.domain) (g ruCell : ℤ → H) (rvCellDom : ℤ → A.op.domain)
    (n : ℤ) {t : ℝ} (htT : t ∈ Set.Icc (0 : ℝ) T)
    (ht : t ∈ Set.Ioo (gridNode (-k / 2) k n) (gridNode (-k / 2) k (n + 1))) :
    HasDerivAt (vHatErr A k v U V g ruCell)
      (-(A.op (uHatErr k u U V rvCellDom t) : H) +
        residualR1 A k U V ruCell rvCellDom t + residualRf k fSrc g t) t := by
  have h1 := (hsol.deriv_vel t htT).sub (vHat_hasDerivAt hk U V g ruCell n ht)
  have heq : (fSrc t - (A.op (u t) : H)) -
      (-(A.op (staggeredU₁Dom k U t) : H) + tildeI1 k g t + pwConstLeft (-k / 2) k ruCell t) =
      -(A.op (uHatErr k u U V rvCellDom t) : H) +
        residualR1 A k U V ruCell rvCellDom t + residualRf k fSrc g t := by
    simp only [uHatErr, residualR1, residualRf, A.op.map_sub]
    abel
  rw [heq] at h1
  exact h1

/-- Energy differentiation identity
`\frac{1}{2} \frac{d}{dt} |||(\hat{e}_U, \hat{e}_V)|||^2 =`
`\langle\langle (\mathcal{R}_2, \mathcal{R}_1 + \mathcal{R}_f),`
`(\hat{e}_U, \hat{e}_V) \rangle\rangle` (lines 768–779). -/
theorem half_energyNorm_sq_hasDerivAt {A : SelfAdjointPosDefOperator H} {T k : ℝ} (hk : 0 < k)
    {fSrc : ℝ → H} {u₀ : A.op.domain} {v₀ : H} {u : ℝ → A.op.domain} {v : ℝ → H}
    (hsol : IsWaveSolution A T fSrc u₀ v₀ u v)
    (hSolSqrt : ∀ t ∈ Set.Icc (0 : ℝ) T, ∃ hv : v t ∈ A.sqrtOp.domain,
      HasDerivAt (fun s ↦ A.sqrtOp (A.toSqrtDomain (u s))) (A.sqrtOp ⟨v t, hv⟩) t)
    (U V : ℤ → A.op.domain) (g ruCell : ℤ → H) (rvCellDom : ℤ → A.op.domain)
    (hreg : HasSqrtRegularData A U g ruCell)
    (m n : ℤ) {t : ℝ} (htT : t ∈ Set.Icc (0 : ℝ) T)
    (htm : t ∈ Set.Ioo (gridNode 0 k m) (gridNode 0 k (m + 1)))
    (htn : t ∈ Set.Ioo (gridNode (-k / 2) k n) (gridNode (-k / 2) k (n + 1))) :
    HasDerivAt
      (fun s ↦ (1 / 2 : ℝ) * energyNorm A
        (A.toSqrtDomain (uHatErr k u U V rvCellDom s), vHatErr A k v U V g ruCell s) ^ 2)
      (energyInner A
        (residualR2Sqrt A k U V g ruCell rvCellDom hreg t,
          residualR1 A k U V ruCell rvCellDom t + residualRf k fSrc g t)
        (A.toSqrtDomain (uHatErr k u U V rvCellDom t), vHatErr A k v U V g ruCell t)) t := by
  obtain ⟨hv_mem, hu_sqrt⟩ := hSolSqrt t htT
  have hsu := hu_sqrt.sub (uHat_sqrt_hasDerivAt hk U V rvCellDom m htm)
  have hsv := error_eq_v_hasDerivAt hk hsol U V g ruCell rvCellDom n htT htn
  have hsqrt_eq : ((fun s ↦ A.sqrtOp (A.toSqrtDomain (u s))) -
      fun s ↦ A.sqrtOp (A.toSqrtDomain (uHatDom k U V rvCellDom s))) =
      (fun s ↦ A.sqrtOp (A.toSqrtDomain (uHatErr k u U V rvCellDom s))) := by
    ext s
    change A.sqrtOp (A.toSqrtDomain (u s)) -
        A.sqrtOp (A.toSqrtDomain (uHatDom k U V rvCellDom s)) =
      A.sqrtOp (A.toSqrtDomain (u s - uHatDom k U V rvCellDom s))
    rw [A.sqrtOp_toSqrtDomain_sub]
  rw [hsqrt_eq] at hsu
  have hd1 := hasDerivAt_half_norm_sq
    (w := fun s ↦ A.sqrtOp (A.toSqrtDomain (uHatErr k u U V rvCellDom s)))
    (w' := fun _ ↦ A.sqrtOp ⟨v t, hv_mem⟩ -
      A.sqrtOp (A.toSqrtDomain (staggeredV₁Dom k V t + rvCellDom m))) hsu
  have hd2 := hasDerivAt_half_norm_sq
    (w := vHatErr A k v U V g ruCell)
    (w' := fun _ ↦ -(A.op (uHatErr k u U V rvCellDom t) : H) +
      residualR1 A k U V ruCell rvCellDom t + residualRf k fSrc g t) hsv
  have hsum : (fun s ↦ (1 / 2 : ℝ) * energyNorm A
      (A.toSqrtDomain (uHatErr k u U V rvCellDom s), vHatErr A k v U V g ruCell s) ^ 2) =
      (fun s ↦ (1 / 2 : ℝ) * ‖A.sqrtOp (A.toSqrtDomain (uHatErr k u U V rvCellDom s))‖ ^ 2 +
        (1 / 2 : ℝ) * ‖vHatErr A k v U V g ruCell s‖ ^ 2) := by
    ext s
    rw [energyNorm_sq, energyInner_self_eq_norm_sq]
    ring
  rw [hsum]
  convert hd1.add hd2 using 1
  let evSqrt : A.sqrtOp.domain :=
    ⟨vHatErr A k v U V g ruCell t, A.sqrtOp.domain.sub_mem hv_mem (vHat_mem_sqrtDomain k hreg t)⟩
  have hr2_val : A.sqrtOp ⟨v t, hv_mem⟩ -
      A.sqrtOp (A.toSqrtDomain (staggeredV₁Dom k V t + rvCellDom m)) =
      A.sqrtOp (evSqrt + residualR2Sqrt A k U V g ruCell rvCellDom hreg t) := by
    have h1 : (⟨v t, hv_mem⟩ : A.sqrtOp.domain) -
        A.toSqrtDomain (staggeredV₁Dom k V t + rvCellDom m) =
        evSqrt + residualR2Sqrt A k U V g ruCell rvCellDom hreg t := by
      ext
      rw [Submodule.coe_sub, Submodule.coe_add, SelfAdjointPosDefOperator.coe_toSqrtDomain,
        Submodule.coe_add, residualR2Sqrt_coe hk, staggeredV₁Dom_coe hk]
      simp only [evSqrt, vHatErr, residualR2]
      rw [pwConstLeft_eq_on_Ioc hk (fun j ↦ (rvCellDom j : H)) m ⟨htm.1, le_of_lt htm.2⟩]
      abel
    rw [← A.sqrtOp.map_sub, h1]
  rw [hr2_val, A.sqrtOp.map_add, inner_add_left]
  have h1 : inner ℝ (A.sqrtOp evSqrt)
      (A.sqrtOp (A.toSqrtDomain (uHatErr k u U V rvCellDom t))) =
      inner ℝ (vHatErr A k v U V g ruCell t) (A.op (uHatErr k u U V rvCellDom t)) :=
    A.inner_sqrt_eq_inner_op evSqrt (uHatErr k u U V rvCellDom t)
  rw [h1, inner_add_left, inner_add_left, inner_neg_left,
    real_inner_comm (vHatErr A k v U V g ruCell t) (A.op (uHatErr k u U V rvCellDom t))]
  rw [energyInner_def, inner_add_left]
  ring

/-- Differential energy inequality `\frac{1}{2} \frac{d}{dt} |||e|||² ≤ |||R||| |||e|||`
(Eq. (3.2)–line 786). -/
theorem half_energyNorm_sq_deriv_le {A : SelfAdjointPosDefOperator H}
    (R Φ : A.sqrtOp.domain × H) :
    energyInner A R Φ ≤ energyNorm A R * energyNorm A Φ :=
  (le_abs_self _).trans (abs_energyInner_le A R Φ)

/-- Global continuity of the reconstruction error energy norm on `[0, t^N]`. -/
theorem errNorm_continuousOn_Icc {A : SelfAdjointPosDefOperator H} {N : ℕ} {k : ℝ} (hk : 0 < k)
    {fSrc : ℝ → H} {u₀ : A.op.domain} {v₀ : H} {u : ℝ → A.op.domain} {v : ℝ → H}
    (hsol : IsWaveSolution A (gridNode 0 k N) fSrc u₀ v₀ u v)
    (hSolSqrt : ∀ t ∈ Set.Icc (0 : ℝ) (gridNode 0 k N), ∃ hv : v t ∈ A.sqrtOp.domain,
      HasDerivAt (fun s ↦ A.sqrtOp (A.toSqrtDomain (u s))) (A.sqrtOp ⟨v t, hv⟩) t)
    {U V : ℤ → A.op.domain} {g ruCell : ℤ → H} {rvCellDom : ℤ → A.op.domain}
    (hsch : IsStaggeredMidpointScheme A N k fSrc U V ruCell rvCellDom)
    (hg : IsMidpointSourceNodes k fSrc g) :
    ContinuousOn
      (fun t ↦ energyNorm A
        (A.toSqrtDomain (uHatErr k u U V rvCellDom t), vHatErr A k v U V g ruCell t))
      (Set.Icc (0 : ℝ) (gridNode 0 k N)) := by
  have hu_sqrt : ContinuousOn (fun t ↦ A.sqrtOp (A.toSqrtDomain (u t)))
      (Set.Icc (0 : ℝ) (gridNode 0 k N)) := by
    intro t ht
    obtain ⟨_, hd⟩ := hSolSqrt t ht
    exact hd.continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn v (Set.Icc (0 : ℝ) (gridNode 0 k N)) := by
    intro t ht
    exact (hsol.deriv_vel t ht).continuousAt.continuousWithinAt
  have heu_cont : ContinuousOn
      (fun t ↦ A.sqrtOp (A.toSqrtDomain (uHatErr k u U V rvCellDom t)))
      (Set.Icc (0 : ℝ) (gridNode 0 k N)) := by
    have heq : (fun t ↦ A.sqrtOp (A.toSqrtDomain (uHatErr k u U V rvCellDom t))) =
        (fun t ↦ A.sqrtOp (A.toSqrtDomain (u t)) -
          A.sqrtOp (A.toSqrtDomain (uHatDom k U V rvCellDom t))) := by
      ext t
      simp only [uHatErr, A.sqrtOp_toSqrtDomain_sub]
    rw [heq]
    exact hu_sqrt.sub (uHat_sqrt_continuousOn_Icc hk hsch)
  have hev_cont : ContinuousOn (vHatErr A k v U V g ruCell)
      (Set.Icc (0 : ℝ) (gridNode 0 k N)) :=
    hv_cont.sub (vHat_continuousOn_Icc hk hsch hg)
  have heq_norm : (fun t ↦ energyNorm A
      (A.toSqrtDomain (uHatErr k u U V rvCellDom t), vHatErr A k v U V g ruCell t)) =
      (fun t ↦ Real.sqrt (‖A.sqrtOp (A.toSqrtDomain (uHatErr k u U V rvCellDom t))‖ ^ 2 +
        ‖vHatErr A k v U V g ruCell t‖ ^ 2)) := by
    ext t
    rw [energyNorm_def, energyInner_self_eq_norm_sq]
  rw [heq_norm]
  exact ((heu_cont.norm.pow 2).add (hev_cont.norm.pow 2)).sqrt

/-- Piece-by-piece integration and `IntervalIntegrable` on a subinterval `[a, b]` inside a
half-grid cell `[j * (k / 2), (j + 1) * (k / 2)]`. -/
private theorem halfCell_bound_and_integrable
    {A : SelfAdjointPosDefOperator H} {N : ℕ} {k : ℝ} (hk : 0 < k)
    {fSrc : ℝ → H} {u₀ : A.op.domain} {v₀ : H} {u : ℝ → A.op.domain} {v : ℝ → H}
    (hsol : IsWaveSolution A (gridNode 0 k N) fSrc u₀ v₀ u v)
    (hSolSqrt : ∀ t ∈ Set.Icc (0 : ℝ) (gridNode 0 k N), ∃ hv : v t ∈ A.sqrtOp.domain,
      HasDerivAt (fun s ↦ A.sqrtOp (A.toSqrtDomain (u s))) (A.sqrtOp ⟨v t, hv⟩) t)
    (hfCont : ContinuousOn fSrc (Set.Icc (0 : ℝ) (gridNode 0 k N)))
    {U V : ℤ → A.op.domain} {g ruCell : ℤ → H} {rvCellDom : ℤ → A.op.domain}
    (hsch : IsStaggeredMidpointScheme A N k fSrc U V ruCell rvCellDom)
    (hg : IsMidpointSourceNodes k fSrc g)
    (hreg : HasSqrtRegularData A U g ruCell)
    (j : ℕ) {a b : ℝ}
    (ha : (j : ℝ) * (k / 2) ≤ a) (hab : a ≤ b)
    (hb : b ≤ ((j + 1 : ℕ) : ℝ) * (k / 2)) (hbN : b ≤ gridNode 0 k N) :
    let err := fun t ↦ (A.toSqrtDomain (uHatErr k u U V rvCellDom t), vHatErr A k v U V g ruCell t)
    let res := fun t ↦ (residualR2Sqrt A k U V g ruCell rvCellDom hreg t,
      residualR1 A k U V ruCell rvCellDom t + residualRf k fSrc g t)
    IntervalIntegrable (fun t ↦ energyNorm A (res t)) MeasureTheory.volume a b ∧
    IntervalIntegrable (fun t ↦ energyNorm A (res t) * energyNorm A (err t))
      MeasureTheory.volume a b ∧
    (1 / 2 : ℝ) * energyNorm A (err b) ^ 2 - (1 / 2 : ℝ) * energyNorm A (err a) ^ 2 ≤
      ∫ t in a..b, energyNorm A (res t) * energyNorm A (err t) := by
  intro err res
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact ⟨by simp [IntervalIntegrable, MeasureTheory.IntegrableOn],
      by simp [IntervalIntegrable, MeasureTheory.IntegrableOn], by simp⟩
  · set m : ℤ := ((j / 2 : ℕ) : ℤ)
    set n : ℤ := (((j + 1) / 2 : ℕ) : ℤ)
    have hcell_m : ∀ t ∈ Set.Ioo a b, t ∈ Set.Ioo (gridNode 0 k m) (gridNode 0 k (m + 1)) := by
      intro t ht
      have hm_le : gridNode 0 k m ≤ (j : ℝ) * (k / 2) := by
        simp only [gridNode_def, m, zero_add, Int.cast_natCast]
        have h2 : (2 : ℝ) * (j / 2 : ℕ) ≤ (j : ℝ) := by exact_mod_cast Nat.mul_div_le j 2
        nlinarith
      have hm_ge : ((j + 1 : ℕ) : ℝ) * (k / 2) ≤ gridNode 0 k (m + 1) := by
        simp only [gridNode_def, m, zero_add, Int.cast_add, Int.cast_natCast, Int.cast_one]
        push_cast
        have h2 : (j : ℝ) + 1 ≤ (2 : ℝ) * ((j / 2 : ℕ) + 1) := by
          exact_mod_cast (by omega : j + 1 ≤ 2 * (j / 2 + 1))
        nlinarith
      exact ⟨lt_of_le_of_lt (hm_le.trans ha) ht.1, lt_of_lt_of_le ht.2 (hb.trans hm_ge)⟩
    have hcell_n : ∀ t ∈ Set.Ioo a b,
        t ∈ Set.Ioo (gridNode (-k / 2) k n) (gridNode (-k / 2) k (n + 1)) := by
      intro t ht
      have hn_le : gridNode (-k / 2) k n ≤ (j : ℝ) * (k / 2) := by
        simp only [gridNode_def, n, Int.cast_natCast]
        have h2 : (2 : ℝ) * ((j + 1) / 2 : ℕ) ≤ (j : ℝ) + 1 := by
          exact_mod_cast Nat.mul_div_le (j + 1) 2
        nlinarith
      have hn_ge : ((j + 1 : ℕ) : ℝ) * (k / 2) ≤ gridNode (-k / 2) k (n + 1) := by
        simp only [gridNode_def, n, Int.cast_add, Int.cast_natCast, Int.cast_one]
        push_cast
        have h2 : (j : ℝ) + 2 ≤ (2 : ℝ) * (((j + 1) / 2 : ℕ) + 1) := by
          exact_mod_cast (by omega : j + 2 ≤ 2 * ((j + 1) / 2 + 1))
        nlinarith
      exact ⟨lt_of_le_of_lt (hn_le.trans ha) ht.1, lt_of_lt_of_le ht.2 (hb.trans hn_ge)⟩
    have ha0 : 0 ≤ a := le_trans (by positivity) ha
    have hab_sub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) (gridNode 0 k N) :=
      fun t ht ↦ ⟨ha0.trans ht.1, ht.2.trans hbN⟩
    let uHatSqrtPoly : ℝ → H := fun t ↦
      A.sqrtOp (A.toSqrtDomain (U m)) +
        (t - gridNode 0 k m) •
          (A.sqrtOp (A.toSqrtDomain (nodeV V m)) + A.sqrtOp (A.toSqrtDomain (rvCellDom m))) +
        (((t - gridNode 0 k m) ^ 2) / (2 * k)) •
          (A.sqrtOp (A.toSqrtDomain (nodeV V (m + 1))) - A.sqrtOp (A.toSqrtDomain (nodeV V m)))
    let AuHatPoly : ℝ → H := fun t ↦
      (A.op (U m) : H) +
        (t - gridNode 0 k m) • ((A.op (nodeV V m) : H) + (A.op (rvCellDom m) : H)) +
        (((t - gridNode 0 k m) ^ 2) / (2 * k)) •
          ((A.op (nodeV V (m + 1)) : H) - (A.op (nodeV V m) : H))
    let vHatPoly : ℝ → H := fun t ↦
      (V (n - 1) : H) +
        (t - gridNode (-k / 2) k n) • (-(A.op (midU U (n - 1)) : H) + g n + ruCell n) +
        (((t - gridNode (-k / 2) k n) ^ 2) / (2 * k)) •
          (-((A.op (midU U n) : H) - (A.op (midU U (n - 1)) : H)) + (g (n + 1) - g n))
    let vHatSqrtPoly : ℝ → H := fun t ↦
      A.sqrtOp ⟨(V (n - 1) : H), A.domain_le (V (n - 1)).2⟩ +
        (t - gridNode (-k / 2) k n) •
          (A.sqrtOp ⟨-(A.op (midU U (n - 1)) : H) + g n + ruCell n,
            A.sqrtOp.domain.add_mem (A.sqrtOp.domain.add_mem
              (A.sqrtOp.domain.neg_mem (by
                simp only [midU_def, A.op.map_smul, A.op.map_add]
                exact A.sqrtOp.domain.smul_mem _
                  (A.sqrtOp.domain.add_mem (hreg.1 (n - 1 + 1)) (hreg.1 (n - 1)))))
              (hreg.2.1 n)) (hreg.2.2 n)⟩) +
        (((t - gridNode (-k / 2) k n) ^ 2) / (2 * k)) •
          (A.sqrtOp ⟨-((A.op (midU U n) : H) - (A.op (midU U (n - 1)) : H)) + (g (n + 1) - g n),
            A.sqrtOp.domain.add_mem
              (A.sqrtOp.domain.neg_mem (A.sqrtOp.domain.sub_mem
                (by
                  simp only [midU_def, A.op.map_smul, A.op.map_add]
                  exact A.sqrtOp.domain.smul_mem _
                    (A.sqrtOp.domain.add_mem (hreg.1 (n + 1)) (hreg.1 n)))
                (by
                  simp only [midU_def, A.op.map_smul, A.op.map_add]
                  exact A.sqrtOp.domain.smul_mem _
                    (A.sqrtOp.domain.add_mem (hreg.1 (n - 1 + 1)) (hreg.1 (n - 1))))))
              (A.sqrtOp.domain.sub_mem (hreg.2.1 (n + 1)) (hreg.2.1 n))⟩)
    let v1SqrtNodes : ℤ → H := fun r ↦
      (1 / 2 : ℝ) • (A.sqrtOp (A.toSqrtDomain (V r)) + A.sqrtOp (A.toSqrtDomain (V (r - 1))))
    let r2SqrtCont : ℝ → H := fun t ↦
      vHatSqrtPoly t - pwLinear 0 k v1SqrtNodes t - A.sqrtOp (A.toSqrtDomain (rvCellDom m))
    let r1fCont : ℝ → H := fun t ↦
      -(AuHatPoly t - (A.op (staggeredU₁Dom k U t) : H)) - ruCell n + (fSrc t - tildeI1 k g t)
    let resNormCont : ℝ → ℝ := fun t ↦ Real.sqrt (‖r2SqrtCont t‖ ^ 2 + ‖r1fCont t‖ ^ 2)
    have hu_sqrt_cont : ContinuousOn (fun t ↦ A.sqrtOp (A.toSqrtDomain (u t))) (Set.Icc a b) := by
      intro t ht
      obtain ⟨_, hd⟩ := hSolSqrt t (hab_sub ht)
      exact hd.continuousAt.continuousWithinAt
    have hv_cont : ContinuousOn v (Set.Icc a b) := by
      intro t ht
      exact (hsol.deriv_vel t (hab_sub ht)).continuousAt.continuousWithinAt
    have hAu1_cont : Continuous (fun t ↦ (A.op (staggeredU₁Dom k U t) : H)) := by
      have heq : (fun t ↦ (A.op (staggeredU₁Dom k U t) : H)) =
          pwLinear (-k / 2) k (fun r ↦ (A.op (midU U (r - 1)) : H)) := by
        ext t
        set r := cellIndex (-k / 2) k t
        have htr : gridNode (-k / 2) k r ≤ t ∧ t < gridNode (-k / 2) k (r + 1) :=
          (cellIndex_eq_iff hk r).1 rfl
        rw [staggeredU₁Dom_def,
          pwLinear_eq_on_Icc hk (fun q ↦ midU U (q - 1)) r ⟨htr.1, le_of_lt htr.2⟩,
          pwLinear_eq_on_Icc hk (fun q ↦ (A.op (midU U (q - 1)) : H)) r
            ⟨htr.1, le_of_lt htr.2⟩]
        simp only [A.op.map_add, A.op.map_smul, A.op.map_sub]
      rw [heq]
      exact pwLinear_continuous hk _
    have hV1sqrt_cont : Continuous (pwLinear 0 k v1SqrtNodes) :=
      pwLinear_continuous hk v1SqrtNodes
    have hr2SqrtCont_cont : Continuous r2SqrtCont := by
      have hvhat_c : Continuous vHatSqrtPoly := by fun_prop
      exact (hvhat_c.sub hV1sqrt_cont).sub continuous_const
    have hr1fCont_cont : ContinuousOn r1fCont (Set.Icc a b) := by
      have hAu_c : Continuous AuHatPoly := by fun_prop
      have ht1_c : Continuous (tildeI1 k g) := pwLinear_continuous hk g
      exact (((hAu_c.sub hAu1_cont).neg.sub continuous_const).continuousOn).add
        ((hfCont.mono hab_sub).sub ht1_c.continuousOn)
    have hresNormCont_cont : ContinuousOn resNormCont (Set.Icc a b) :=
      ((hr2SqrtCont_cont.continuousOn.norm.pow 2).add (hr1fCont_cont.norm.pow 2)).sqrt
    have herrNorm_cont : ContinuousOn (fun t ↦ energyNorm A (err t)) (Set.Icc a b) :=
      (errNorm_continuousOn_Icc hk hsol hSolSqrt hsch hg).mono hab_sub
    have hvh_all : ∀ t ∈ Set.Ioo a b,
        A.sqrtOp ⟨vHat A k U V g ruCell t, vHat_mem_sqrtDomain k hreg t⟩ = vHatSqrtPoly t := by
      intro t ht
      have htn := hcell_n t ht
      have heq := vHat_eq_on_Ico hk U V g ruCell n ⟨le_of_lt htn.1, htn.2⟩
      have hAmid : ∀ r : ℤ, (A.op (midU U r) : H) ∈ A.sqrtOp.domain := by
        intro r
        simp only [midU_def, A.op.map_smul, A.op.map_add]
        exact A.sqrtOp.domain.smul_mem _ (A.sqrtOp.domain.add_mem (hreg.1 (r + 1)) (hreg.1 r))
      have hm1 : -(A.op (midU U (n - 1)) : H) + g n + ruCell n ∈ A.sqrtOp.domain :=
        A.sqrtOp.domain.add_mem
          (A.sqrtOp.domain.add_mem (A.sqrtOp.domain.neg_mem (hAmid (n - 1))) (hreg.2.1 n))
          (hreg.2.2 n)
      have hm2 : -((A.op (midU U n) : H) - (A.op (midU U (n - 1)) : H)) +
          (g (n + 1) - g n) ∈ A.sqrtOp.domain :=
        A.sqrtOp.domain.add_mem
          (A.sqrtOp.domain.neg_mem (A.sqrtOp.domain.sub_mem (hAmid n) (hAmid (n - 1))))
          (A.sqrtOp.domain.sub_mem (hreg.2.1 (n + 1)) (hreg.2.1 n))
      simp only [vHatSqrtPoly]
      have hsub : (⟨vHat A k U V g ruCell t, vHat_mem_sqrtDomain k hreg t⟩ : A.sqrtOp.domain) =
          ⟨(V (n - 1) : H), A.domain_le (V (n - 1)).2⟩ +
            (t - gridNode (-k / 2) k n) •
              ⟨-(A.op (midU U (n - 1)) : H) + g n + ruCell n, hm1⟩ +
            (((t - gridNode (-k / 2) k n) ^ 2) / (2 * k)) •
              ⟨-((A.op (midU U n) : H) - (A.op (midU U (n - 1)) : H)) +
                (g (n + 1) - g n), hm2⟩ := by
        ext
        exact heq
      rw [hsub, A.sqrtOp.map_add, A.sqrtOp.map_add, A.sqrtOp.map_smul, A.sqrtOp.map_smul]
    have hres_eq_oo : ∀ t ∈ Set.Ioo a b, energyNorm A (res t) = resNormCont t := by
      intro t ht
      have htm := hcell_m t ht
      have htn := hcell_n t ht
      rw [energyNorm_def, energyInner_self_eq_norm_sq]
      dsimp only [resNormCont, res, r2SqrtCont, r1fCont]
      congr 2
      · congr 1
        simp only [residualR2Sqrt, A.sqrtOp.map_sub]
        have hv1 : A.sqrtOp (A.toSqrtDomain (staggeredV₁Dom k V t)) =
            pwLinear 0 k v1SqrtNodes t := by
          rw [staggeredV₁Dom_def,
            pwLinear_eq_on_Icc hk (nodeV V) m ⟨le_of_lt htm.1, le_of_lt htm.2⟩,
            pwLinear_eq_on_Icc hk v1SqrtNodes m ⟨le_of_lt htm.1, le_of_lt htm.2⟩]
          simp only [nodeV_def, v1SqrtNodes, A.sqrtOp_toSqrtDomain_sub,
            A.sqrtOp_toSqrtDomain_smul, A.sqrtOp_toSqrtDomain_add]
        have hrv : A.sqrtOp (A.toSqrtDomain (pwConstLeft 0 k rvCellDom t)) =
            A.sqrtOp (A.toSqrtDomain (rvCellDom m)) := by
          rw [pwConstLeft_eq_on_Ioc hk rvCellDom m ⟨htm.1, le_of_lt htm.2⟩]
        rw [hvh_all t ht, hv1, hrv]
      · congr 1
        rw [residualR1, residualRf, pwConstLeft_eq_on_Ioc hk ruCell n ⟨htn.1, le_of_lt htn.2⟩,
          A.op.map_sub, uHatDom_eq_on_Ico hk U V rvCellDom m ⟨le_of_lt htm.1, htm.2⟩]
        simp only [AuHatPoly, A.op.map_add, A.op.map_smul, A.op.map_sub]
    have hinner_eq_oo : ∀ t ∈ Set.Ioo a b,
        energyInner A (res t) (err t) =
          inner ℝ (r2SqrtCont t) (A.sqrtOp (A.toSqrtDomain (u t)) - uHatSqrtPoly t) +
            inner ℝ (r1fCont t) (v t - vHatPoly t) := by
      intro t ht
      have htm := hcell_m t ht
      have htn := hcell_n t ht
      rw [energyInner_def]
      dsimp only [res, err, r2SqrtCont, r1fCont]
      congr 1
      · congr 1
        · simp only [residualR2Sqrt, A.sqrtOp.map_sub]
          have hv1 : A.sqrtOp (A.toSqrtDomain (staggeredV₁Dom k V t)) =
              pwLinear 0 k v1SqrtNodes t := by
            rw [staggeredV₁Dom_def,
              pwLinear_eq_on_Icc hk (nodeV V) m ⟨le_of_lt htm.1, le_of_lt htm.2⟩,
              pwLinear_eq_on_Icc hk v1SqrtNodes m ⟨le_of_lt htm.1, le_of_lt htm.2⟩]
            simp only [nodeV_def, v1SqrtNodes, A.sqrtOp_toSqrtDomain_sub,
              A.sqrtOp_toSqrtDomain_smul, A.sqrtOp_toSqrtDomain_add]
          have hrv : A.sqrtOp (A.toSqrtDomain (pwConstLeft 0 k rvCellDom t)) =
              A.sqrtOp (A.toSqrtDomain (rvCellDom m)) := by
            rw [pwConstLeft_eq_on_Ioc hk rvCellDom m ⟨htm.1, le_of_lt htm.2⟩]
          rw [hvh_all t ht, hv1, hrv]
        · simp only [uHatErr, A.sqrtOp_toSqrtDomain_sub]
          rw [uHatDom_eq_on_Ico hk U V rvCellDom m ⟨le_of_lt htm.1, htm.2⟩]
          simp only [A.sqrtOp_toSqrtDomain_add, A.sqrtOp_toSqrtDomain_smul,
            A.sqrtOp_toSqrtDomain_sub, uHatSqrtPoly]
      · congr 1
        · rw [residualR1, residualRf, pwConstLeft_eq_on_Ioc hk ruCell n ⟨htn.1, le_of_lt htn.2⟩,
            A.op.map_sub, uHatDom_eq_on_Ico hk U V rvCellDom m ⟨le_of_lt htm.1, htm.2⟩]
          simp only [AuHatPoly, A.op.map_add, A.op.map_smul, A.op.map_sub]
        · rw [vHatErr, vHat_eq_on_Ico hk U V g ruCell n ⟨le_of_lt htn.1, htn.2⟩]
    have hae_Ioo : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioc a b), t ∈ Set.Ioo a b := by
      have hne : ∀ᵐ t ∂MeasureTheory.volume, t ≠ b :=
        MeasureTheory.ae_iff.mpr (by simp)
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc,
        MeasureTheory.ae_restrict_of_ae hne] with t ht htb
      exact ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩
    have hint_res : IntervalIntegrable (fun t ↦ energyNorm A (res t)) MeasureTheory.volume a b := by
      refine (hresNormCont_cont.intervalIntegrable_of_Icc hab).congr_ae ?_
      rw [Set.uIoc_of_le hab]
      filter_upwards [hae_Ioo] with t ht
      exact (hres_eq_oo t ht).symm
    have hint_prod : IntervalIntegrable (fun t ↦ energyNorm A (res t) * energyNorm A (err t))
        MeasureTheory.volume a b := by
      refine ((hresNormCont_cont.mul herrNorm_cont).intervalIntegrable_of_Icc hab).congr_ae ?_
      rw [Set.uIoc_of_le hab]
      filter_upwards [hae_Ioo] with t ht
      change resNormCont t * energyNorm A (err t) = energyNorm A (res t) * energyNorm A (err t)
      rw [hres_eq_oo t ht]
    have hinnerCont_cont : ContinuousOn
        (fun t ↦ inner ℝ (r2SqrtCont t) (A.sqrtOp (A.toSqrtDomain (u t)) - uHatSqrtPoly t) +
          inner ℝ (r1fCont t) (v t - vHatPoly t)) (Set.Icc a b) := by
      have h1 : ContinuousOn (fun t ↦ A.sqrtOp (A.toSqrtDomain (u t)) - uHatSqrtPoly t)
          (Set.Icc a b) :=
        hu_sqrt_cont.sub (by fun_prop : Continuous uHatSqrtPoly).continuousOn
      have h2 : ContinuousOn (fun t ↦ v t - vHatPoly t) (Set.Icc a b) :=
        hv_cont.sub (by fun_prop : Continuous vHatPoly).continuousOn
      exact (hr2SqrtCont_cont.continuousOn.inner h1).add (hr1fCont_cont.inner h2)
    have hint_inner : IntervalIntegrable (fun t ↦ energyInner A (res t) (err t))
        MeasureTheory.volume a b := by
      refine (hinnerCont_cont.intervalIntegrable_of_Icc hab).congr_ae ?_
      rw [Set.uIoc_of_le hab]
      filter_upwards [hae_Ioo] with t ht
      exact (hinner_eq_oo t ht).symm
    have hE_cont : ContinuousOn (fun t ↦ (1 / 2 : ℝ) * energyNorm A (err t) ^ 2) (Set.Icc a b) :=
      continuousOn_const.mul (herrNorm_cont.pow 2)
    have hE_deriv : ∀ t ∈ Set.Ioo a b,
        HasDerivAt (fun s ↦ (1 / 2 : ℝ) * energyNorm A (err s) ^ 2)
          (energyInner A (res t) (err t)) t := by
      intro t ht
      exact half_energyNorm_sq_hasDerivAt hk hsol hSolSqrt U V g ruCell rvCellDom hreg m n
        (hab_sub ⟨le_of_lt ht.1, le_of_lt ht.2⟩) (hcell_m t ht) (hcell_n t ht)
    have hftc :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hE_cont hE_deriv hint_inner
    have hmono : (∫ t in a..b, energyInner A (res t) (err t)) ≤
        ∫ t in a..b, energyNorm A (res t) * energyNorm A (err t) :=
      intervalIntegral.integral_mono_on hab hint_inner hint_prod fun t _ ↦
        half_energyNorm_sq_deriv_le (res t) (err t)
    exact ⟨hint_res, hint_prod, hftc ▸ hmono⟩

/-- Inductive energy integration from `0` to `τ` when `0 ≤ τ ≤ m * (k / 2)`
and `τ ≤ gridNode 0 k N`. -/
private theorem half_energyNorm_sq_le_on_prefix
    {A : SelfAdjointPosDefOperator H} {N : ℕ} {k : ℝ} (hk : 0 < k)
    {fSrc : ℝ → H} {u₀ : A.op.domain} {v₀ : H} {u : ℝ → A.op.domain} {v : ℝ → H}
    (hsol : IsWaveSolution A (gridNode 0 k N) fSrc u₀ v₀ u v)
    (hSolSqrt : ∀ t ∈ Set.Icc (0 : ℝ) (gridNode 0 k N), ∃ hv : v t ∈ A.sqrtOp.domain,
      HasDerivAt (fun s ↦ A.sqrtOp (A.toSqrtDomain (u s))) (A.sqrtOp ⟨v t, hv⟩) t)
    (hfCont : ContinuousOn fSrc (Set.Icc (0 : ℝ) (gridNode 0 k N)))
    {U V : ℤ → A.op.domain} {g ruCell : ℤ → H} {rvCellDom : ℤ → A.op.domain}
    (hsch : IsStaggeredMidpointScheme A N k fSrc U V ruCell rvCellDom)
    (hg : IsMidpointSourceNodes k fSrc g)
    (hreg : HasSqrtRegularData A U g ruCell) :
    let err := fun t ↦ (A.toSqrtDomain (uHatErr k u U V rvCellDom t), vHatErr A k v U V g ruCell t)
    let res := fun t ↦ (residualR2Sqrt A k U V g ruCell rvCellDom hreg t,
      residualR1 A k U V ruCell rvCellDom t + residualRf k fSrc g t)
    ∀ (m : ℕ) {τ : ℝ}, 0 ≤ τ → τ ≤ (m : ℝ) * (k / 2) → τ ≤ gridNode 0 k N →
      IntervalIntegrable (fun t ↦ energyNorm A (res t)) MeasureTheory.volume 0 τ ∧
      IntervalIntegrable (fun t ↦ energyNorm A (res t) * energyNorm A (err t))
        MeasureTheory.volume 0 τ ∧
      (1 / 2 : ℝ) * energyNorm A (err τ) ^ 2 - (1 / 2 : ℝ) * energyNorm A (err 0) ^ 2 ≤
        ∫ t in (0 : ℝ)..τ, energyNorm A (res t) * energyNorm A (err t) := by
  intro err res m
  induction m with
  | zero =>
    intro τ hτ0 hτm _
    have h0 : τ = 0 := by
      simp only [Nat.cast_zero, zero_mul] at hτm
      linarith
    subst h0
    exact ⟨by simp [IntervalIntegrable, MeasureTheory.IntegrableOn],
      by simp [IntervalIntegrable, MeasureTheory.IntegrableOn], by simp⟩
  | succ m ih =>
    intro τ hτ0 hτm hτN
    set tm : ℝ := (m : ℝ) * (k / 2)
    rcases le_or_gt τ tm with hle | hgt
    · exact ih hτ0 hle hτN
    · have htm0 : 0 ≤ tm := by positivity
      have htmN : tm ≤ gridNode 0 k N := (le_of_lt hgt).trans hτN
      obtain ⟨h1_res, h1_prod, h1_le⟩ := ih htm0 le_rfl htmN
      obtain ⟨h2_res, h2_prod, h2_le⟩ :=
        halfCell_bound_and_integrable hk hsol hSolSqrt hfCont hsch hg hreg m
          le_rfl (le_of_lt hgt) hτm hτN
      refine ⟨h1_res.trans h2_res, h1_prod.trans h2_prod, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals h1_prod h2_prod]
      linarith

/-- Theorem 3.1 (lines 805–813): a posteriori energy error estimate for leap-frog and
cosine time discretizations on `[0, t^N]`. -/
theorem main_a_posteriori_estimate
    {A : SelfAdjointPosDefOperator H} {N : ℕ} {k : ℝ} (hk : 0 < k)
    {fSrc : ℝ → H} {u₀ : A.op.domain} {v₀ : H} {u : ℝ → A.op.domain} {v : ℝ → H}
    (hsol : IsWaveSolution A (gridNode 0 k N) fSrc u₀ v₀ u v)
    (hSolSqrt : ∀ t ∈ Set.Icc (0 : ℝ) (gridNode 0 k N), ∃ hv : v t ∈ A.sqrtOp.domain,
      HasDerivAt (fun s ↦ A.sqrtOp (A.toSqrtDomain (u s))) (A.sqrtOp ⟨v t, hv⟩) t)
    (hfCont : ContinuousOn fSrc (Set.Icc (0 : ℝ) (gridNode 0 k N)))
    {U V : ℤ → A.op.domain} {g ruCell : ℤ → H} {rvCellDom : ℤ → A.op.domain}
    (hsch : IsStaggeredMidpointScheme A N k fSrc U V ruCell rvCellDom)
    (hg : IsMidpointSourceNodes k fSrc g)
    (hreg : HasSqrtRegularData A U g ruCell) :
    let err := fun t ↦ (A.toSqrtDomain (uHatErr k u U V rvCellDom t), vHatErr A k v U V g ruCell t)
    let res := fun t ↦ (residualR2Sqrt A k U V g ruCell rvCellDom hreg t,
      residualR1 A k U V ruCell rvCellDom t + residualRf k fSrc g t)
    sSup ((fun t ↦ energyNorm A (err t) ^ 2) '' Set.Icc (0 : ℝ) (gridNode 0 k N)) ≤
      2 * energyNorm A (err 0) ^ 2 +
        4 * (∫ t in (0 : ℝ)..(gridNode 0 k N), energyNorm A (res t)) ^ 2 := by
  intro err res
  have htN_nonneg : 0 ≤ gridNode 0 k N := by
    simp only [gridNode_def, zero_add]
    positivity
  have h2N : gridNode 0 k N ≤ ((2 * N : ℕ) : ℝ) * (k / 2) := by
    simp only [gridNode_def, zero_add, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  obtain ⟨hres_int_N, _, _⟩ :=
    half_energyNorm_sq_le_on_prefix hk hsol hSolSqrt hfCont hsch hg hreg (2 * N)
      htN_nonneg h2N le_rfl
  have hcont_sq : ContinuousOn (fun t ↦ energyNorm A (err t) ^ 2)
      (Set.Icc (0 : ℝ) (gridNode 0 k N)) :=
    (errNorm_continuousOn_Icc hk hsol hSolSqrt hsch hg).pow 2
  obtain ⟨τ, hτ_mem, hτ_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr htN_nonneg) hcont_sq
  have hτ_2N : τ ≤ ((2 * N : ℕ) : ℝ) * (k / 2) := hτ_mem.2.trans h2N
  obtain ⟨hres_int_τ, hprod_int_τ, hstep_τ⟩ :=
    half_energyNorm_sq_le_on_prefix hk hsol hSolSqrt hfCont hsch hg hreg (2 * N)
      hτ_mem.1 hτ_2N hτ_mem.2
  have hprod_le : (∫ t in (0 : ℝ)..τ, energyNorm A (res t) * energyNorm A (err t)) ≤
      energyNorm A (err τ) * ∫ t in (0 : ℝ)..τ, energyNorm A (res t) := by
    have hconst_int : IntervalIntegrable
        (fun t ↦ energyNorm A (res t) * energyNorm A (err τ)) MeasureTheory.volume 0 τ :=
      hres_int_τ.mul_const _
    have hmono : (∫ t in (0 : ℝ)..τ, energyNorm A (res t) * energyNorm A (err t)) ≤
        ∫ t in (0 : ℝ)..τ, energyNorm A (res t) * energyNorm A (err τ) := by
      refine intervalIntegral.integral_mono_on hτ_mem.1 hprod_int_τ hconst_int fun t ht ↦ ?_
      have htN : t ∈ Set.Icc (0 : ℝ) (gridNode 0 k N) := ⟨ht.1, ht.2.trans hτ_mem.2⟩
      have hle_sq : energyNorm A (err t) ^ 2 ≤ energyNorm A (err τ) ^ 2 := hτ_max htN
      have hle : energyNorm A (err t) ≤ energyNorm A (err τ) := by
        nlinarith [energyNorm_nonneg A (err t), energyNorm_nonneg A (err τ)]
      exact mul_le_mul_of_nonneg_left hle (energyNorm_nonneg A (res t))
    rw [intervalIntegral.integral_mul_const, mul_comm] at hmono
    exact hmono
  have hint_nonneg : 0 ≤ ∫ t in (0 : ℝ)..τ, energyNorm A (res t) :=
    intervalIntegral.integral_nonneg hτ_mem.1 fun t _ ↦ energyNorm_nonneg A (res t)
  have hint_le_N : (∫ t in (0 : ℝ)..τ, energyNorm A (res t)) ≤
      ∫ t in (0 : ℝ)..(gridNode 0 k N), energyNorm A (res t) := by
    have hsub1 : Set.uIcc (0 : ℝ) τ ⊆ Set.uIcc (0 : ℝ) (gridNode 0 k N) := by
      rw [Set.uIcc_of_le hτ_mem.1, Set.uIcc_of_le htN_nonneg]
      exact Set.Icc_subset_Icc le_rfl hτ_mem.2
    have hsub2 : Set.uIcc τ (gridNode 0 k N) ⊆ Set.uIcc (0 : ℝ) (gridNode 0 k N) := by
      rw [Set.uIcc_of_le hτ_mem.2, Set.uIcc_of_le htN_nonneg]
      exact Set.Icc_subset_Icc hτ_mem.1 le_rfl
    have hsplit : (∫ t in (0 : ℝ)..τ, energyNorm A (res t)) +
        (∫ t in τ..(gridNode 0 k N), energyNorm A (res t)) =
        ∫ t in (0 : ℝ)..(gridNode 0 k N), energyNorm A (res t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (hres_int_N.mono_set hsub1) (hres_int_N.mono_set hsub2)
    have htail : 0 ≤ ∫ t in τ..(gridNode 0 k N), energyNorm A (res t) :=
      intervalIntegral.integral_nonneg hτ_mem.2 fun t _ ↦ energyNorm_nonneg A (res t)
    linarith
  have hτ_bound : energyNorm A (err τ) ^ 2 ≤
      2 * energyNorm A (err 0) ^ 2 +
        4 * (∫ t in (0 : ℝ)..(gridNode 0 k N), energyNorm A (res t)) ^ 2 := by
    set Iτ := ∫ t in (0 : ℝ)..τ, energyNorm A (res t)
    set IN := ∫ t in (0 : ℝ)..(gridNode 0 k N), energyNorm A (res t)
    have h1 : energyNorm A (err τ) ^ 2 ≤
        energyNorm A (err 0) ^ 2 + 2 * energyNorm A (err τ) * Iτ := by
      linarith
    have h2 : 2 * energyNorm A (err τ) * Iτ ≤
        (1 / 2 : ℝ) * energyNorm A (err τ) ^ 2 + 2 * Iτ ^ 2 := by
      nlinarith [sq_nonneg (energyNorm A (err τ) - 2 * Iτ)]
    have h3 : Iτ ^ 2 ≤ IN ^ 2 := by
      nlinarith
    linarith
  refine Real.sSup_le ?_ (by positivity : (0 : ℝ) ≤ _)
  rintro _ ⟨t, ht, rfl⟩
  exact (hτ_max ht).trans hτ_bound

/-- Domain-valued continuous piecewise linear primal displacement `U(t) ∈ D(A)`. -/
noncomputable def primalInterpDom {A : SelfAdjointPosDefOperator H} (k : ℝ)
    (U : ℤ → A.op.domain) (t : ℝ) : A.op.domain :=
  pwLinear 0 k U t

/-- Triangle-inequality corollary (lines 814–816): pointwise a posteriori energy bound for the
direct piecewise linear approximation error `(u - U, u' - V)`. -/
theorem direct_approximation_error_bound
    {A : SelfAdjointPosDefOperator H} {N : ℕ} {k : ℝ} (hk : 0 < k)
    {fSrc : ℝ → H} {u₀ : A.op.domain} {v₀ : H} {u : ℝ → A.op.domain} {v : ℝ → H}
    (hsol : IsWaveSolution A (gridNode 0 k N) fSrc u₀ v₀ u v)
    (hSolSqrt : ∀ t ∈ Set.Icc (0 : ℝ) (gridNode 0 k N), ∃ hv : v t ∈ A.sqrtOp.domain,
      HasDerivAt (fun s ↦ A.sqrtOp (A.toSqrtDomain (u s))) (A.sqrtOp ⟨v t, hv⟩) t)
    (hfCont : ContinuousOn fSrc (Set.Icc (0 : ℝ) (gridNode 0 k N)))
    {U V : ℤ → A.op.domain} {g ruCell : ℤ → H} {rvCellDom : ℤ → A.op.domain}
    (hsch : IsStaggeredMidpointScheme A N k fSrc U V ruCell rvCellDom)
    (hg : IsMidpointSourceNodes k fSrc g)
    (hreg : HasSqrtRegularData A U g ruCell)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (gridNode 0 k N)) :
    let errHat := fun s ↦
      (A.toSqrtDomain (uHatErr k u U V rvCellDom s), vHatErr A k v U V g ruCell s)
    let res := fun s ↦ (residualR2Sqrt A k U V g ruCell rvCellDom hreg s,
      residualR1 A k U V ruCell rvCellDom s + residualRf k fSrc g s)
    energyNorm A (A.toSqrtDomain (u t - primalInterpDom k U t), v t - velInterp k V t) ≤
      Real.sqrt (2 * energyNorm A (errHat 0) ^ 2 +
        4 * (∫ s in (0 : ℝ)..(gridNode 0 k N), energyNorm A (res s)) ^ 2) +
      energyNorm A (A.toSqrtDomain (uHatDom k U V rvCellDom t - primalInterpDom k U t),
        vHat A k U V g ruCell t - velInterp k V t) := by
  intro errHat res
  have hsplit : (A.toSqrtDomain (u t - primalInterpDom k U t), v t - velInterp k V t) =
      errHat t +
        (A.toSqrtDomain (uHatDom k U V rvCellDom t - primalInterpDom k U t),
          vHat A k U V g ruCell t - velInterp k V t) := by
    ext <;> simp [errHat, uHatErr, vHatErr, SelfAdjointPosDefOperator.toSqrtDomain_def,
      sub_add_sub_cancel]
  rw [hsplit]
  refine (energyNorm_add_le A _ _).trans (add_le_add_left ?_ _)
  have hmt := main_a_posteriori_estimate hk hsol hSolSqrt hfCont hsch hg hreg
  have hcomp : IsCompact ((fun r ↦ energyNorm A (errHat r) ^ 2) ''
      Set.Icc (0 : ℝ) (gridNode 0 k N)) :=
    isCompact_Icc.image_of_continuousOn
      ((errNorm_continuousOn_Icc hk hsol hSolSqrt hsch hg).pow 2)
  have hle_sq : energyNorm A (errHat t) ^ 2 ≤
      2 * energyNorm A (errHat 0) ^ 2 +
        4 * (∫ s in (0 : ℝ)..(gridNode 0 k N), energyNorm A (res s)) ^ 2 :=
    (le_csSup hcomp.bddAbove ⟨t, ht, rfl⟩).trans hmt
  exact Real.le_sqrt_of_sq_le hle_sq

/-- Non-trivial instantiation of `SelfAdjointPosDefOperator ℝ` (`A = I`) and `IsLeapFrogSeq`
(`N = 1`, `k = 1`, `u₀ = 1`, `v₀ = 0`, `f = 0`) witnessing joint satisfiability of the hypotheses
of `IsLeapFrogSeq.toStaggeredMidpointScheme` and `main_a_posteriori_estimate`. -/
noncomputable def scalarIdentityOperator : SelfAdjointPosDefOperator ℝ where
  op := LinearPMap.mk (⊤ : Submodule ℝ ℝ) (Submodule.subtype ⊤)
  sqrtOp := LinearPMap.mk (⊤ : Submodule ℝ ℝ) (Submodule.subtype ⊤)
  dense_domain := by simp
  domain_le := le_rfl
  sqrt_maps_domain _ _ := Submodule.mem_top
  sqrt_sq _ := rfl
  sqrt_symm x y := by simp [mul_comm]
  sqrt_pos x hx := by
    have hx0 : (x : ℝ) ≠ 0 := fun h ↦ hx (Subtype.ext h)
    rw [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    exact mul_self_pos.mpr hx0

theorem nonVacuous_scalar_wave_example :
    ∃ (u₀ : scalarIdentityOperator.op.domain) (U : ℤ → scalarIdentityOperator.op.domain),
      (u₀ : ℝ) = 1 ∧
      IsLeapFrogSeq scalarIdentityOperator 1 1 (fun _ ↦ 0) u₀ ⟨0, Submodule.mem_top⟩ U ∧
      HasSqrtRegularData scalarIdentityOperator U (fun _ ↦ 0)
        (lfResidualUCell scalarIdentityOperator U) := by
  let u₀ : scalarIdentityOperator.op.domain := ⟨1, Submodule.mem_top⟩
  let U : ℤ → scalarIdentityOperator.op.domain := fun n ↦
    if n = 0 then ⟨1, Submodule.mem_top⟩
    else if n = 1 then ⟨1 / 2, Submodule.mem_top⟩
    else if n = 2 then ⟨-(1 / 2), Submodule.mem_top⟩
    else if n = -1 then ⟨1 / 2, Submodule.mem_top⟩
    else ⟨0, Submodule.mem_top⟩
  refine ⟨u₀, U, rfl, ?_,
    ⟨fun _ ↦ Submodule.mem_top, fun _ ↦ Submodule.mem_top, fun _ ↦ Submodule.mem_top⟩⟩
  refine
    { init_zero := by simp [U, u₀]
      init_one := by
        simp [U, scalarIdentityOperator, fwdDiff_def]
        norm_num
      step := by
        intro n hn1 hnN
        have hn : n = 1 := by omega
        subst hn
        simp [U, scalarIdentityOperator, secondDiff_def]
      ghost_neg_one := by
        ext
        simp [U, fwdDiff_def] }

/- Non-vacuity witness jointly inhabiting `IsWaveSolution`, `IsLeapFrogSeq`,
`IsMidpointSourceNodes`, `HasSqrtRegularData`, and `main_a_posteriori_estimate` on a forced
cubic wave problem `u(t) = 1 + t + t³`, `f(t) = t³ + 7 t + 1` with `A = I`, `N = 1`, `k = 1`. -/
example :
    ∃ (f : ℝ → ℝ) (u₀ v₀ : scalarIdentityOperator.op.domain)
      (u : ℝ → scalarIdentityOperator.op.domain) (v : ℝ → ℝ)
      (U : ℤ → scalarIdentityOperator.op.domain) (g : ℤ → ℝ),
      IsWaveSolution scalarIdentityOperator (gridNode 0 1 1) f u₀ (v₀ : ℝ) u v ∧
      IsLeapFrogSeq scalarIdentityOperator 1 1 f u₀ v₀ U ∧
      IsMidpointSourceNodes 1 f g ∧
      HasSqrtRegularData scalarIdentityOperator U g (lfResidualUCell scalarIdentityOperator U) ∧
      let V := lfVel 1 U
      let ru := lfResidualUCell scalarIdentityOperator U
      let rv := lfResidualVCellDom V
      let hreg : HasSqrtRegularData scalarIdentityOperator U g ru :=
        ⟨fun _ ↦ Submodule.mem_top, fun _ ↦ Submodule.mem_top, fun _ ↦ Submodule.mem_top⟩
      let err := fun t ↦ (scalarIdentityOperator.toSqrtDomain (uHatErr 1 u U V rv t),
        vHatErr scalarIdentityOperator 1 v U V g ru t)
      let res := fun t ↦ (residualR2Sqrt scalarIdentityOperator 1 U V g ru rv hreg t,
        residualR1 scalarIdentityOperator 1 U V ru rv t + residualRf 1 f g t)
      sSup ((fun t ↦ energyNorm scalarIdentityOperator (err t) ^ 2) ''
          Set.Icc (0 : ℝ) (gridNode 0 1 1)) ≤
        2 * energyNorm scalarIdentityOperator (err 0) ^ 2 +
          4 * (∫ t in (0 : ℝ)..(gridNode 0 1 1),
            energyNorm scalarIdentityOperator (res t)) ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ t ^ 3 + 7 * t + 1
  let u₀ : scalarIdentityOperator.op.domain := ⟨1, Submodule.mem_top⟩
  let v₀ : scalarIdentityOperator.op.domain := ⟨1, Submodule.mem_top⟩
  let u : ℝ → scalarIdentityOperator.op.domain := fun t ↦ ⟨1 + t + t ^ 3, Submodule.mem_top⟩
  let v : ℝ → ℝ := fun t ↦ 1 + 3 * t ^ 2
  let U : ℤ → scalarIdentityOperator.op.domain := fun n ↦
    if n = 0 then ⟨1, Submodule.mem_top⟩
    else if n = 1 then ⟨2, Submodule.mem_top⟩
    else if n = 2 then ⟨10, Submodule.mem_top⟩
    else ⟨0, Submodule.mem_top⟩
  obtain ⟨g, hg⟩ := exists_midpointSourceNodes 1 f
  have hsol : IsWaveSolution scalarIdentityOperator (gridNode 0 1 1) f u₀ (v₀ : ℝ) u v :=
    { init_pos := by ext; simp [u, u₀]
      init_vel := by simp [v, v₀]
      deriv_pos := fun t _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
          simpa using (hasDerivAt_id t).const_add (1 : ℝ)
        have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 3) ((3 : ℕ) * t ^ (3 - 1)) t :=
          hasDerivAt_pow 3 t
        convert h1.add h2 using 1
      deriv_vel := fun t _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 + 3 * s ^ 2) (3 * ((2 : ℕ) * t ^ (2 - 1))) t :=
          ((hasDerivAt_pow 2 t).const_mul (3 : ℝ)).const_add (1 : ℝ)
        convert h1 using 1
        change (t ^ 3 + 7 * t + 1) - (1 + t + t ^ 3) = 3 * ((2 : ℕ) * t ^ (2 - 1))
        push_cast
        ring }
  have hSolSqrt : ∀ t ∈ Set.Icc (0 : ℝ) (gridNode 0 1 1),
      ∃ hv : v t ∈ scalarIdentityOperator.sqrtOp.domain,
        HasDerivAt (fun s ↦ scalarIdentityOperator.sqrtOp
          (scalarIdentityOperator.toSqrtDomain (u s)))
          (scalarIdentityOperator.sqrtOp ⟨v t, hv⟩) t :=
    fun t ht ↦ ⟨Submodule.mem_top, hsol.deriv_pos t ht⟩
  have hfCont : ContinuousOn f (Set.Icc (0 : ℝ) (gridNode 0 1 1)) := by
    dsimp only [f]
    fun_prop
  have hlf : IsLeapFrogSeq scalarIdentityOperator 1 1 f u₀ v₀ U :=
    { init_zero := by simp [U, u₀]
      init_one := by
        change (1 : ℝ)⁻¹ * ((1 : ℝ)⁻¹ * ((2 : ℝ) - 1) - 1) + (1 / 2 : ℝ) * 1 =
          (1 / 2 : ℝ) * ((0 + (0 : ℤ) * 1) ^ 3 + 7 * (0 + (0 : ℤ) * 1) + 1)
        norm_num
      step := fun n hn1 hnN ↦ by
        have hn : n = 1 := by omega
        subst hn
        change ((1 : ℝ) ^ 2)⁻¹ * ((10 : ℝ) - 2 * 2 + 1) + (2 : ℝ) =
          (0 + (1 : ℤ) * 1) ^ 3 + 7 * (0 + (1 : ℤ) * 1) + 1
        norm_num
      ghost_neg_one := by
        ext
        change (0 : ℝ) = 1 - 1 * (2 * 1 - (1 : ℝ)⁻¹ * ((2 : ℝ) - 1))
        norm_num }
  have hreg : HasSqrtRegularData scalarIdentityOperator U g
      (lfResidualUCell scalarIdentityOperator U) :=
    ⟨fun _ ↦ Submodule.mem_top, fun _ ↦ Submodule.mem_top, fun _ ↦ Submodule.mem_top⟩
  have hsch := hlf.toStaggeredMidpointScheme (by norm_num : (0 : ℝ) < 1)
  exact ⟨f, u₀, v₀, u, v, U, g, hsol, hlf, hg, hreg,
    main_a_posteriori_estimate (by norm_num : (0 : ℝ) < 1) hsol hSolSqrt hfCont hsch hg hreg⟩

end ErrorEquationsAndMainTheorem

end Papers.arxiv_1411_7572
