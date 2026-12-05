module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Ali Al-Radhawi, David Angeli, "New
   Approach to the Stability of Chemical Reaction Networks: Piecewise Linear in Rates Lyapunov
   Functions", arXiv:1407.0662 (v2), https://arxiv.org/abs/1407.0662, DOI:
   https://doi.org/10.1109/TAC.2015.2427691. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1407_0662.PWLRDefs
public import PaperLib.Topology.FixedPoint.Kakutani
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.ODE.PicardLindelof

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.LinearAlgebra.Projection

/-!
# Section III.B: CRN Geometry, Forward Invariance, Equilibria, and ODE Well-Posedness

Formalizes geometric invariance of $\mathscr{C}_{x_0}$ and $\Psi_P$, conservative compactness,
Brouwer equilibrium existence on bounded $\Psi_P$ and $\mathscr{C}_{x_0}$, Grönwall uniqueness,
continuous dependence on initial data, and global ODE existence on bounded $\mathscr{C}_{x_0}$.
-/

public section

namespace Papers.arxiv_1407_0662

open Filter Matrix Set Topology
open scoped NNReal

/-- Every stoichiometric compatibility class $\mathscr{C}_{x_0}$ is closed in $\mathbb{R}^S$. -/
theorem isClosed_stoichClass {S R : Type*} [Fintype R]
    (N : ReactionNetwork S R) (x₀ : S → ℝ) : IsClosed (N.stoichClass x₀) := by
  let W : Submodule ℝ (S → ℝ) := LinearMap.range N.stoichMatrix.mulVecLin
  have heq : N.stoichClass x₀ = nonnegOrthant S ∩ (fun z ↦ z - x₀) ⁻¹' (W : Set (S → ℝ)) := by
    ext z; rw [N.mem_stoichClass_iff]
    exact ⟨fun ⟨h, w, hw⟩ ↦ ⟨h, w, by
        change N.stoichMatrix *ᵥ w = z - x₀; rw [hw, add_sub_cancel_left]⟩,
      fun ⟨h, w, hw⟩ ↦ ⟨h, w, eq_add_of_sub_eq' hw.symm⟩⟩
  exact heq ▸ (isClosed_nonnegOrthant S).inter
    ((Submodule.isClosed_of_finiteDimensional W).preimage (continuous_id.sub continuous_const))

/-- Every stoichiometric compatibility class $\mathscr{C}_{x_0}$ is convex. -/
theorem convex_stoichClass {S R : Type*} [Fintype R] (N : ReactionNetwork S R) (x₀ : S → ℝ) :
    Convex ℝ (N.stoichClass x₀) := by
  intro x hx y hy a b ha hb hab; rw [N.mem_stoichClass_iff] at hx hy ⊢
  obtain ⟨hx_nn, w₁, rfl⟩ := hx; obtain ⟨hy_nn, w₂, rfl⟩ := hy
  refine ⟨convex_nonnegOrthant S hx_nn hy_nn ha hb hab, a • w₁ + b • w₂, ?_⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  calc a • (x₀ + N.stoichMatrix *ᵥ w₁) + b • (x₀ + N.stoichMatrix *ᵥ w₂)
      = (a + b) • x₀ + (a • (N.stoichMatrix *ᵥ w₁) + b • (N.stoichMatrix *ᵥ w₂)) := by
          rw [smul_add, smul_add, add_smul]; abel
    _ = x₀ + (a • (N.stoichMatrix *ᵥ w₁) + b • (N.stoichMatrix *ᵥ w₂)) := by rw [hab, one_smul]

/-- Every boundary siphon face $\Psi_P$ is closed in $\mathbb{R}^S$. -/
theorem isClosed_siphonFace {S R : Type*} [Fintype R]
    (N : ReactionNetwork S R) (x₀ : S → ℝ) (P : Set S) : IsClosed (N.siphonFace x₀ P) :=
  (Set.ext fun x ↦ by simp [N.mem_siphonFace_iff] :
      N.siphonFace x₀ P = N.stoichClass x₀ ∩ ⋂ i ∈ P, {x : S → ℝ | x i = 0}) ▸
    (isClosed_stoichClass N x₀).inter
      (isClosed_biInter fun i _ ↦ isClosed_eq (continuous_apply i) continuous_const)

/-- Every boundary siphon face $\Psi_P$ is convex. -/
theorem convex_siphonFace {S R : Type*} [Fintype R]
    (N : ReactionNetwork S R) (x₀ : S → ℝ) (P : Set S) : Convex ℝ (N.siphonFace x₀ P) := by
  intro x hx y hy a b ha hb hab; rw [N.mem_siphonFace_iff] at hx hy ⊢
  exact ⟨convex_stoichClass N x₀ hx.1 hy.1 ha hb hab, fun i hi ↦ by simp [hx.2 i hi, hy.2 i hi]⟩

@[simp]
lemma siphonFace_empty {S R : Type*} [Fintype R] (N : ReactionNetwork S R) (x₀ : S → ℝ) :
    N.siphonFace x₀ ∅ = N.stoichClass x₀ := by ext x; simp [N.mem_siphonFace_iff]

/-- Under admissible kinetics $R \in \mathscr{K}_\Gamma$, the drift $x \mapsto \Gamma R(x)$ is
continuous on $\bar{\mathbb{R}}_+^S$. -/
theorem continuousOn_drift {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    (N : ReactionNetwork S R) {R_rate : (S → ℝ) → (R → ℝ)}
    (hR : IsAdmissibleKinetics N R_rate) : ContinuousOn (N.drift R_rate) (nonnegOrthant S) := by
  simpa [Function.comp_def, ← N.drift_def R_rate] using
    N.stoichMatrix.mulVecLin.continuous_of_finiteDimensional.comp_continuousOn
      hR.contDiffOn.continuousOn

/-- Under admissible kinetics, the equilibrium set $E_{x_0}$ is closed in $\mathbb{R}^S$. -/
theorem isClosed_equilibriumSet {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    (N : ReactionNetwork S R) {R_rate : (S → ℝ) → (R → ℝ)}
    (hR : IsAdmissibleKinetics N R_rate) (x₀ : S → ℝ) :
    IsClosed (N.equilibriumSet R_rate x₀) :=
  (Set.ext fun x ↦ by simp [N.mem_equilibriumSet_iff] :
      N.equilibriumSet R_rate x₀ = N.stoichClass x₀ ∩ N.drift R_rate ⁻¹' {0}) ▸
    ((continuousOn_drift N hR).mono fun _ h ↦
      ((N.mem_stoichClass_iff).mp h).1).preimage_isClosed_of_isClosed
      (isClosed_stoichClass N x₀) isClosed_singleton

/-- Any equilibrium $e \in E_{x_0}$ defines a constant CRN trajectory. -/
theorem isCRNSolution_const_of_mem_equilibriumSet {S R : Type*} [Finite S] [Fintype R]
    (N : ReactionNetwork S R) {R_rate : (S → ℝ) → (R → ℝ)} {x₀ e : S → ℝ}
    (he : e ∈ N.equilibriumSet R_rate x₀) : N.IsCRNSolution R_rate (fun _ ↦ e) := by
  have : Fintype S := Fintype.ofFinite S
  rw [N.mem_equilibriumSet_iff] at he; rw [N.isCRNSolution_def]
  exact ⟨fun _ _ ↦ ((N.mem_stoichClass_iff).mp he.1).1,
    fun t _ ↦ he.2 ▸ hasDerivWithinAt_const t (Ici 0) e⟩

/-- Autonomous time-shift invariance of CRN trajectories on $[0, \infty)$. -/
theorem isCRNSolution_shift {S R : Type*} [Finite S] [Fintype R]
    (N : ReactionNetwork S R) {R_rate : (S → ℝ) → (R → ℝ)} {y : ℝ → S → ℝ}
    (hy : N.IsCRNSolution R_rate y) {T : ℝ} (hT : 0 ≤ T) :
    N.IsCRNSolution R_rate (fun s ↦ y (T + s)) := by
  have : Fintype S := Fintype.ofFinite S
  rw [N.isCRNSolution_def] at hy ⊢
  refine ⟨fun s hs ↦ hy.1 (T + s) (add_nonneg hT hs), fun s hs ↦ ?_⟩
  have hc := (hy.2 (T + s) (add_nonneg hT hs)).scomp s
    (by simpa using ((hasDerivAt_id s).const_add T).hasDerivWithinAt)
    fun u hu ↦ add_nonneg hT (mem_Ici.mp hu)
  simpa only [Function.comp_def, one_smul] using hc

private lemma mem_stoichSubspace_of_hasDerivWithinAt {S R : Type*} [Finite S] [Fintype R]
    (N : ReactionNetwork S R) {D : Set ℝ} (hD : Convex ℝ D) {y y' : ℝ → S → ℝ}
    (hy : ∀ t ∈ D, HasDerivWithinAt y (y' t) D t)
    (hy' : ∀ t ∈ D, ∃ v : R → ℝ, y' t = N.stoichMatrix *ᵥ v)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ D) (ht : t ∈ D) :
    ∃ w : R → ℝ, y t - y t₀ = N.stoichMatrix *ᵥ w := by
  have : Fintype S := Fintype.ofFinite S
  let W : Submodule ℝ (S → ℝ) := LinearMap.range N.stoichMatrix.mulVecLin
  obtain ⟨U, hWU⟩ := W.exists_isCompl
  let q : (S → ℝ) →L[ℝ] (S → ℝ) := (U.subtype.comp (LinearMap.linearProjOfIsCompl W U.subtype
    U.injective_subtype (by simpa [Submodule.range_subtype] using hWU.symm))).toContinuousLinearMap
  have hq_ker : ∀ z : S → ℝ, q z = 0 ↔ z ∈ W := fun z ↦ by
    simp [q, ← LinearMap.mem_ker, LinearMap.ker_linearProjOfIsCompl]
  have hq_const : q (y t) = q (y t₀) := by
    ext i; let φ : (S → ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp q
    have hφ_d : ∀ s ∈ D, HasDerivWithinAt (fun u ↦ φ (y u)) 0 D s := fun s hs ↦ by
      obtain ⟨v, hv⟩ := hy' s hs
      have hz : φ (y' s) = 0 := by
        simp [φ, (hq_ker (y' s)).mpr ⟨v, by rw [Matrix.mulVecLin_apply, hv]⟩]
      simpa [Function.comp_def, hz] using φ.hasFDerivAt.comp_hasDerivWithinAt s (hy s hs)
    have hm := monotoneOn_of_hasDerivWithinAt_nonneg hD (fun s hs ↦ (hφ_d s hs).continuousWithinAt)
      (fun s hs ↦ (hφ_d s (interior_subset hs)).mono interior_subset) (fun _ _ ↦ le_rfl)
    have ha := antitoneOn_of_hasDerivWithinAt_nonpos hD (fun s hs ↦ (hφ_d s hs).continuousWithinAt)
      (fun s hs ↦ (hφ_d s (interior_subset hs)).mono interior_subset) (fun _ _ ↦ le_rfl)
    rcases le_total t₀ t with hle | hge
    · exact le_antisymm (ha ht₀ ht hle) (hm ht₀ ht hle)
    · exact le_antisymm (hm ht ht₀ hge) (ha ht ht₀ hge)
  obtain ⟨w, hw⟩ := (hq_ker (y t - y t₀)).mp (by rw [map_sub, hq_const, sub_self])
  exact ⟨w, by rw [← hw, Matrix.mulVecLin_apply]⟩

/-- Forward invariance of $\mathscr{C}_{x_0}$ along CRN trajectories. -/
theorem stoichClass_invariant {S R : Type*} [Finite S] [Fintype R]
    (N : ReactionNetwork S R) {R_rate : (S → ℝ) → (R → ℝ)} {y : ℝ → S → ℝ}
    (hy : N.IsCRNSolution R_rate y) {x₀ : S → ℝ} (hy0 : y 0 ∈ N.stoichClass x₀) :
    ∀ t ≥ 0, y t ∈ N.stoichClass x₀ := fun t ht ↦ by
  rw [N.isCRNSolution_def] at hy; rw [N.mem_stoichClass_iff] at hy0 ⊢
  obtain ⟨-, w₀, hw₀⟩ := hy0
  obtain ⟨w₁, hw₁⟩ := mem_stoichSubspace_of_hasDerivWithinAt N (convex_Ici 0)
    hy.2 (fun s _ ↦ ⟨R_rate (y s), N.drift_def R_rate (y s)⟩) (mem_Ici.mpr le_rfl) ht
  exact ⟨hy.1 t ht, w₀ + w₁, by rw [Matrix.mulVec_add, ← add_assoc, ← hw₀, ← hw₁, add_sub_cancel]⟩

/-- Conservative CRNs have bounded stoichiometric compatibility classes (Remark, L385). -/
theorem isBounded_stoichClass_of_isConservative {S R : Type*} [Fintype S] [Fintype R]
    (N : ReactionNetwork S R) (hcons : N.IsConservative) (x₀ : S → ℝ) :
    Bornology.IsBounded (N.stoichClass x₀) := by
  obtain ⟨d, hd_pos, hd_ker⟩ := (N.isConservative_def).mp hcons
  let f : S → ℝ := fun i ↦ max ((d ⬝ᵥ x₀) / d i) 0
  refine isBounded_iff_forall_norm_le.mpr ⟨∑ i : S, f i, fun x hx ↦ ?_⟩
  obtain ⟨hx_nn, w, rfl⟩ := (N.mem_stoichClass_iff).mp hx
  have hdot : d ⬝ᵥ (x₀ + N.stoichMatrix *ᵥ w) = d ⬝ᵥ x₀ := by
    rw [dotProduct_add, dotProduct_mulVec, hd_ker, zero_dotProduct, add_zero]
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ le_max_right _ _)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hx_nn i)]
  have hxi : (x₀ + N.stoichMatrix *ᵥ w) i ≤ (d ⬝ᵥ x₀) / d i := (le_div_iff₀' (hd_pos i)).mpr <|
    hdot ▸ Finset.single_le_sum (fun k _ ↦ mul_nonneg (hd_pos k).le (hx_nn k)) (Finset.mem_univ i)
  exact hxi.trans ((le_max_left _ 0).trans
    (Finset.single_le_sum (f := f) (fun k _ ↦ le_max_right _ _) (Finset.mem_univ i)))

/-- Conservative CRNs have compact stoichiometric compatibility classes (Remark, L385). -/
theorem isCompact_stoichClass_of_isConservative {S R : Type*} [Fintype S] [Fintype R]
    (N : ReactionNetwork S R) (hcons : N.IsConservative) (x₀ : S → ℝ) :
    IsCompact (N.stoichClass x₀) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_stoichClass N x₀)
    (isBounded_stoichClass_of_isConservative N hcons x₀)

private lemma exists_lipschitzOnWith_rate_box {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    {N : ReactionNetwork S R} {R_rate : (S → ℝ) → (R → ℝ)}
    (hR : IsAdmissibleKinetics N R_rate) (M : ℝ) :
    ∃ L_R : ℝ≥0, LipschitzOnWith L_R R_rate {x : S → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ max M 1} := by
  let B : Set (S → ℝ) := Set.pi Set.univ (fun _ : S ↦ Icc (0 : ℝ) (max M 1))
  have hB_eq : {x : S → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ max M 1} = B :=
    Set.ext fun x ↦ by simp only [B, Set.mem_univ_pi, Set.mem_Icc]; rfl
  rw [hB_eq]
  have hB_conv : Convex ℝ B := convex_pi fun _ _ ↦ convex_Icc 0 (max M 1)
  have hB_sub : B ⊆ nonnegOrthant S := fun _ hx i ↦ (hx i trivial).1
  have hB_uniq : UniqueDiffOn ℝ B := uniqueDiffOn_convex hB_conv ⟨fun _ ↦ 1 / 2,
    interior_maximal (s := B) (t := Set.pi Set.univ (fun _ : S ↦ Ioo (0 : ℝ) (max M 1)))
      (fun _ hx i hi ↦ Ioo_subset_Icc_self (hx i hi))
      (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)
      fun _ _ ↦ ⟨by norm_num, by linarith [le_max_right M 1]⟩⟩
  have hdiff : DifferentiableOn ℝ R_rate (nonnegOrthant S) := hR.contDiffOn.differentiableOn_one
  obtain ⟨L_R, hL_R⟩ := ((isCompact_univ_pi fun _ : S ↦
    isCompact_Icc (a := 0) (b := max M 1)).image_of_continuousOn
      ((continuous_nnNorm.comp_continuousOn (hR.contDiffOn.continuousOn_fderivWithin
        (uniqueDiffOn_nonnegOrthant S) le_rfl)).mono hB_sub)).bddAbove
  refine ⟨L_R, hB_conv.lipschitzOnWith_of_nnNorm_fderivWithin_le (hdiff.mono hB_sub) fun x hx ↦
    (((hdiff x (hB_sub hx)).hasFDerivWithinAt.mono hB_sub).fderivWithin
      (hB_uniq x hx)) ▸ hL_R ⟨x, hx, rfl⟩⟩

/-- Local Lipschitz continuity of the CRN drift $\Gamma R(x)$ on any bounded subset of
$\bar{\mathbb{R}}_+^S$. -/
theorem lipschitzOnWith_drift_of_isBounded {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    (N : ReactionNetwork S R) {R_rate : (S → ℝ) → (R → ℝ)}
    (hR : IsAdmissibleKinetics N R_rate) {K : Set (S → ℝ)}
    (hK_sub : K ⊆ nonnegOrthant S) (hK_bdd : Bornology.IsBounded K) :
    ∃ L : ℝ≥0, LipschitzOnWith L (N.drift R_rate) K := by
  obtain ⟨M, hM⟩ := hK_bdd.exists_norm_le
  obtain ⟨L_R, hLip_R⟩ := exists_lipschitzOnWith_rate_box hR M
  let Γ_clm : (R → ℝ) →L[ℝ] (S → ℝ) := N.stoichMatrix.mulVecLin.toContinuousLinearMap
  have hfn : N.drift R_rate = Γ_clm ∘ R_rate := by ext x i; simp [Γ_clm]
  exact hfn ▸ ⟨‖Γ_clm‖₊ * L_R, Γ_clm.lipschitzWith.comp_lipschitzOnWith
    (hLip_R.mono fun x hx i ↦ ⟨hK_sub hx i,
      ((le_abs_self (x i)).trans (norm_le_pi_norm x i)).trans ((hM x hx).trans (le_max_left M 1))⟩)⟩

/-- **Brouwer equilibrium existence on bounded siphon faces $\Psi_P$**: for any species subset $P$
satisfying $\mathrm{in}(P) \subseteq \Lambda(P)$ (including $P = \emptyset$ and any siphon $P$),
if $\Psi_P$ is nonempty and bounded, it contains an equilibrium. -/
theorem exists_equilibrium_on_siphonFace_of_isBounded {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] (N : ReactionNetwork S R) {R_rate : (S → ℝ) → (R → ℝ)}
    (hR : IsAdmissibleKinetics N R_rate) {x₀ : S → ℝ} {P : Set S}
    (hP : N.inputReactions P ⊆ N.outputReactions P)
    (hface_ne : (N.siphonFace x₀ P).Nonempty)
    (hbdd : Bornology.IsBounded (N.siphonFace x₀ P)) :
    ∃ xStar ∈ N.siphonFace x₀ P, N.drift R_rate xStar = 0 := by
  set K := N.siphonFace x₀ P
  obtain ⟨M, hM⟩ := hbdd.exists_norm_le
  obtain ⟨L_R, hLip_R⟩ := exists_lipschitzOnWith_rate_box hR M
  let B : Set (S → ℝ) := {x : S → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ max M 1}
  have hK_B : K ⊆ B := fun x hx i ↦
    ⟨((N.mem_stoichClass_iff).mp ((N.mem_siphonFace_iff).mp hx).1).1 i,
      ((le_abs_self (x i)).trans (norm_le_pi_norm x i)).trans ((hM x hx).trans (le_max_left M 1))⟩
  let L : ℝ := 1 + ∑ i : S, ∑ j : R, (N.alpha i j : ℝ) * (L_R : ℝ)
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity))
  let g : (S → ℝ) → (S → ℝ) := fun x ↦ x + (1 / L) • N.drift R_rate x
  have hg_mem : ∀ x ∈ K, g x ∈ K := fun x hx ↦ by
    have hxB := hK_B hx; obtain ⟨hx_sc, hxP⟩ := (N.mem_siphonFace_iff).mp hx
    obtain ⟨hx_nn, w, hw⟩ := (N.mem_stoichClass_iff).mp hx_sc
    refine (N.mem_siphonFace_iff).mpr ⟨(N.mem_stoichClass_iff).mpr
        ⟨fun i ↦ ?_, w + (1 / L) • R_rate x, ?_⟩, fun i hi ↦ ?_⟩
    · let x' : S → ℝ := Function.update x i 0
      have hx'B : x' ∈ B := fun k ↦ by
        by_cases hk : k = i
        · subst hk; simp [x', zero_le_one.trans (le_max_right M 1)]
        · simp [x', hk, (hxB k).1, (hxB k).2]
      have hnorm_le : ‖x - x'‖ ≤ x i := (pi_norm_le_iff_of_nonneg (hx_nn i)).mpr fun k ↦ by
        by_cases hk : k = i
        · subst hk; simp [x', abs_of_nonneg (hx_nn k)]
        · simp [x', hk, hx_nn i]
      have hR_bd : ∀ j : R, 0 < N.alpha i j → R_rate x j ≤ (L_R : ℝ) * x i := fun j hp ↦ by
        have hz := hR.zero_of_reactant_zero x' (fun k ↦ (hx'B k).1) i j hp
          (Function.update_self i 0 x)
        have hlip : ‖R_rate x - R_rate x'‖ ≤ (L_R : ℝ) * ‖x - x'‖ := by
          simpa [dist_eq_norm] using hLip_R.dist_le_mul x hxB x' hx'B
        exact (show R_rate x j = (R_rate x - R_rate x') j by simp [hz]).symm ▸
          ((Real.le_norm_self _).trans (norm_le_pi_norm _ j)).trans
            (hlip.trans (mul_le_mul_of_nonneg_left hnorm_le L_R.2))
      have hdrift_lb : -(∑ j : R, (N.alpha i j : ℝ) * (L_R : ℝ)) * x i ≤ N.drift R_rate x i := by
        rw [N.drift_apply, Matrix.mulVec, dotProduct, neg_mul, Finset.sum_mul,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun j _ ↦ ?_; rw [N.stoichMatrix_apply]
        rcases Nat.eq_zero_or_pos (N.alpha i j) with ha0 | hapos
        · simp [ha0, mul_nonneg (Nat.cast_nonneg _) (hR.mapsTo_nonneg x hx_nn j)]
        · have := mul_le_mul_of_nonneg_left (hR_bd j hapos) (Nat.cast_nonneg (N.alpha i j))
          have := mul_nonneg (Nat.cast_nonneg (N.beta i j)) (hR.mapsTo_nonneg x hx_nn j); linarith
      have hLi : ∑ j : R, (N.alpha i j : ℝ) * (L_R : ℝ) ≤ L := by
        linarith [Finset.single_le_sum (f := fun i' : S ↦
          ∑ j : R, (N.alpha i' j : ℝ) * (L_R : ℝ)) (fun _ _ ↦ Finset.sum_nonneg
            fun _ _ ↦ by positivity) (Finset.mem_univ i)]
      have hdrift_L : -L * x i ≤ N.drift R_rate x i := by nlinarith [hx_nn i]
      have hmul := mul_le_mul_of_nonneg_left hdrift_L (by positivity : 0 ≤ 1 / L)
      have hcancel : x i + 1 / L * (-L * x i) = 0 := by field_simp [hL_pos.ne']; ring
      dsimp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
    · dsimp only [g]; rw [N.drift_def, Matrix.mulVec_add, Matrix.mulVec_smul, ← add_assoc, ← hw]
    · have hdz : N.drift R_rate x i = 0 := by
        rw [N.drift_apply, Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [N.stoichMatrix_apply]
        rcases Nat.eq_zero_or_pos (N.alpha i j) with ha0 | hapos
        · rcases Nat.eq_zero_or_pos (N.beta i j) with hb0 | hbpos
          · simp [ha0, hb0]
          · obtain ⟨i', hi', ha'⟩ := (N.mem_outputReactions_iff).mp
              (hP ((N.mem_inputReactions_iff).mpr ⟨i, hi, hbpos⟩))
            rw [hR.zero_of_reactant_zero x hx_nn i' j ha' (hxP i' hi'), mul_zero]
        · rw [hR.zero_of_reactant_zero x hx_nn i j hapos (hxP i hi), mul_zero]
      dsimp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hxP i hi, hdz, mul_zero, add_zero]
  have hg_cont : ContinuousOn g K := continuousOn_id.add
    (((continuousOn_drift N hR).mono fun x hx ↦
      ((N.mem_stoichClass_iff).mp ((N.mem_siphonFace_iff).mp hx).1).1).const_smul (1 / L))
  obtain ⟨xStar, hxStar_fp⟩ := exists_isKakutaniFixedPtOn_of_isCompact_of_convex
    hface_ne (Metric.isCompact_of_isClosed_isBounded (isClosed_siphonFace N x₀ P) hbdd)
    (convex_siphonFace N x₀ P) (hasClosedGraphOn_singleton_of_continuousOn hg_cont)
    (fun x _ ↦ singleton_nonempty (g x)) (fun x _ ↦ convex_singleton (g x))
    (fun x hx ↦ singleton_subset_iff.mpr (hg_mem x hx))
  rw [isKakutaniFixedPtOn_singleton_iff] at hxStar_fp
  exact ⟨xStar, hxStar_fp.1, (smul_eq_zero.mp (left_eq_add.mp hxStar_fp.2.symm)).resolve_left
    (one_div_ne_zero hL_pos.ne')⟩

/-- **Brouwer equilibrium existence on bounded $\mathscr{C}_{x_0}$**: every nonempty bounded
stoichiometric compatibility class contains at least one equilibrium. -/
theorem nonempty_equilibriumSet_of_isBounded_stoichClass {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] (N : ReactionNetwork S R) {R_rate : (S → ℝ) → (R → ℝ)}
    (hR : IsAdmissibleKinetics N R_rate) {x₀ : S → ℝ} (hx₀ : x₀ ∈ nonnegOrthant S)
    (hbdd : Bornology.IsBounded (N.stoichClass x₀)) :
    (N.equilibriumSet R_rate x₀).Nonempty := by
  have hne : (N.siphonFace x₀ ∅).Nonempty :=
    siphonFace_empty N x₀ ▸ ⟨x₀, (N.mem_stoichClass_iff).mpr ⟨hx₀, 0, by simp⟩⟩
  have hsub : N.inputReactions ∅ ⊆ N.outputReactions ∅ := fun _ hj ↦ by
    obtain ⟨_, hi, -⟩ := (N.mem_inputReactions_iff).mp hj; cases hi
  obtain ⟨xStar, hxStar_mem, hxStar_eq⟩ := exists_equilibrium_on_siphonFace_of_isBounded
    N hR hsub hne (by rwa [siphonFace_empty])
  exact ⟨xStar, (N.mem_equilibriumSet_iff).mpr ⟨siphonFace_empty N x₀ ▸ hxStar_mem, hxStar_eq⟩⟩

/-- **Grönwall uniqueness** of forward-in-time CRN trajectories under admissible kinetics. -/
theorem isCRNSolution_unique {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    (N : ReactionNetwork S R) {R_rate : (S → ℝ) → (R → ℝ)}
    (hR : IsAdmissibleKinetics N R_rate) {y₁ y₂ : ℝ → S → ℝ}
    (hy₁ : N.IsCRNSolution R_rate y₁) (hy₂ : N.IsCRNSolution R_rate y₂) (h0 : y₁ 0 = y₂ 0) :
    ∀ t ≥ 0, y₁ t = y₂ t := by
  rw [N.isCRNSolution_def] at hy₁ hy₂; intro T hT
  have hc₁ : ContinuousOn y₁ (Icc 0 T) :=
    fun t ht ↦ (hy₁.2 t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hc₂ : ContinuousOn y₂ (Icc 0 T) :=
    fun t ht ↦ (hy₂.2 t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  obtain ⟨L, hLip⟩ := lipschitzOnWith_drift_of_isBounded N hR
    (by rintro z (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;> [exact hy₁.1 t ht.1; exact hy₂.1 t ht.1])
    ((isCompact_Icc.image_of_continuousOn hc₁).union
      (isCompact_Icc.image_of_continuousOn hc₂)).isBounded
  have hdist := dist_le_of_trajectories_ODE_of_mem (v := fun _ ↦ N.drift R_rate)
    (s := fun _ ↦ y₁ '' Icc 0 T ∪ y₂ '' Icc 0 T) (a := 0) (b := T) (K := L) (δ := 0)
    (fun _ _ ↦ hLip) hc₁ (fun t ht ↦ (hy₁.2 t ht.1).mono (Ici_subset_Ici.mpr ht.1))
    (fun t ht ↦ Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩) hc₂
    (fun t ht ↦ (hy₂.2 t ht.1).mono (Ici_subset_Ici.mpr ht.1))
    (fun t ht ↦ Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩) (by simp [h0]) T (right_mem_Icc.mpr hT)
  rw [zero_mul] at hdist; exact dist_le_zero.mp hdist

/-- **Continuous dependence on initial conditions** on compact time intervals $[0, T]$. -/
theorem continuous_dependence_isCRNSolution {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    (N : ReactionNetwork S R) {R_rate : (S → ℝ) → (R → ℝ)}
    (hR : IsAdmissibleKinetics N R_rate) {y : ℝ → S → ℝ}
    (hy : N.IsCRNSolution R_rate y) {T : ℝ} (hT : 0 ≤ T) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ z : ℝ → S → ℝ, N.IsCRNSolution R_rate z →
      dist (z 0) (y 0) < η → ∀ t ∈ Icc 0 T, dist (z t) (y t) < ε := by
  rw [N.isCRNSolution_def] at hy
  have hy_cont : ContinuousOn y (Icc 0 T) :=
    fun t ht ↦ (hy.2 t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  obtain ⟨R₀, hR₀⟩ := (isCompact_Icc.image_of_continuousOn hy_cont).isBounded.exists_norm_le
  let K : Set (S → ℝ) := Metric.closedBall 0 (max R₀ 0 + 1) ∩ nonnegOrthant S
  obtain ⟨L, hLip⟩ := lipschitzOnWith_drift_of_isBounded N hR (K := K) inter_subset_right
    (Metric.isBounded_closedBall.subset inter_subset_left)
  set ε₁ : ℝ := min ε 1; have hε₁_pos : 0 < ε₁ := lt_min hε zero_lt_one
  set η : ℝ := (ε₁ / 2) * Real.exp (-(L : ℝ) * T)
  refine ⟨η, mul_pos (half_pos hε₁_pos) (Real.exp_pos _), fun z hz h0 t ht ↦ ?_⟩
  rw [N.isCRNSolution_def] at hz
  have hz_cont : ContinuousOn z (Icc 0 T) :=
    fun s hs ↦ (hz.2 s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  suffices hlt : dist (z t) (y t) < ε₁ from hlt.trans_le (min_le_left ε 1)
  by_contra! hge
  let S_bad : Set ℝ := Icc 0 T ∩ (fun s ↦ dist (z s) (y s)) ⁻¹' Ici ε₁
  have hS_closed : IsClosed S_bad := (((hz_cont.sub hy_cont).norm).congr fun s _ ↦
    (dist_eq_norm (z s) (y s)).symm).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  obtain ⟨t₁, ht₁_mem, ht₁_least⟩ :=
    (isCompact_Icc.of_isClosed_subset hS_closed inter_subset_left).exists_isLeast ⟨t, ht, hge⟩
  have ht₁_ge : ε₁ ≤ dist (z t₁) (y t₁) := ht₁_mem.2
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h0eq ↦ by
    have hη_le : η ≤ ε₁ / 2 := mul_le_of_le_one_right (half_pos hε₁_pos).le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr L.2) hT))
    linarith [h0eq ▸ h0]
  have hy_in : ∀ s ∈ Ico 0 t₁, y s ∈ K := fun s hs ↦
    ⟨by rw [Metric.mem_closedBall, dist_zero_right]
        exact (hR₀ _ ⟨s, ⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, rfl⟩).trans
          ((le_max_left R₀ 0).trans (by linarith)), hy.1 s hs.1⟩
  have hz_in : ∀ s ∈ Ico 0 t₁, z s ∈ K := fun s hs ↦ by
    refine ⟨?_, hz.1 s hs.1⟩
    have hlt' : dist (z s) (y s) < ε₁ := by
      by_contra! hbad; exact not_le_of_gt hs.2 (ht₁_least ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, hbad⟩)
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm := norm_le_norm_sub_add (z s) (y s); rw [← dist_eq_norm] at hnorm
    linarith [hR₀ _ ⟨s, ⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, rfl⟩, min_le_right ε 1, le_max_left R₀ 0]
  have hgron := dist_le_of_trajectories_ODE_of_mem (v := fun _ ↦ N.drift R_rate) (s := fun _ ↦ K)
    (a := 0) (b := t₁) (K := L) (δ := η) (fun _ _ ↦ hLip)
    (hz_cont.mono (Icc_subset_Icc_right ht₁_mem.1.2))
    (fun s hs ↦ (hz.2 s hs.1).mono (Ici_subset_Ici.mpr hs.1)) hz_in
    (hy_cont.mono (Icc_subset_Icc_right ht₁_mem.1.2))
    (fun s hs ↦ (hy.2 s hs.1).mono (Ici_subset_Ici.mpr hs.1)) hy_in h0.le t₁
    (right_mem_Icc.mpr ht₁_pos.le)
  have hexp_le : η * Real.exp ((L : ℝ) * (t₁ - 0)) ≤ ε₁ / 2 := by
    rw [sub_zero, show η * Real.exp ((L : ℝ) * t₁) = (ε₁ / 2) * Real.exp ((L : ℝ) * (t₁ - T)) by
      simp only [η, mul_assoc, ← Real.exp_add]; congr 2; ring]
    exact mul_le_of_le_one_right (half_pos hε₁_pos).le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos L.2 (sub_nonpos.mpr ht₁_mem.1.2)))
  linarith

private def clampBox (S : Type*) (B : ℝ) (x : S → ℝ) : S → ℝ := fun i ↦ min (max (x i) 0) B

private lemma lipschitzWith_clampBox (S : Type*) [Fintype S] (B : ℝ) :
    LipschitzWith 1 (clampBox S B) := LipschitzWith.mk_one fun x y ↦
  (dist_pi_le_iff dist_nonneg).mpr fun i ↦ (Real.dist_eq _ _ ▸
    ((abs_min_sub_min_le_max (max (x i) 0) B (max (y i) 0) B).trans (by
      simpa [sub_self, abs_zero] using abs_max_sub_max_le_abs (x i) (y i) 0))).trans
    (Real.dist_eq (x i) (y i) ▸ dist_le_pi_dist x y i)

private lemma local_sol_mem_stoichClass {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    (N : ReactionNetwork S R) {R_rate : (S → ℝ) → (R → ℝ)}
    (hR : IsAdmissibleKinetics N R_rate) {x₀ : S → ℝ} {φ : ℝ → S → ℝ} {B T : ℝ}
    (hB : 0 ≤ B) (hT : 0 ≤ T) (hφ0 : φ 0 ∈ N.stoichClass x₀)
    (hφ : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt φ (N.drift R_rate (clampBox S B (φ s))) (Icc 0 T) s) :
    ∀ s ∈ Icc 0 T, φ s ∈ N.stoichClass x₀ := by
  have hcont : ContinuousOn φ (Icc 0 T) := fun s hs ↦ (hφ s hs).continuousWithinAt
  have hnn : ∀ s ∈ Icc 0 T, φ s ∈ nonnegOrthant S := fun s hs i ↦ by
    by_contra! hneg
    let U : Set ℝ := Icc 0 s ∩ (fun r ↦ φ r i) ⁻¹' Ici 0
    have hU_cl : IsClosed U := ((continuous_apply i).comp_continuousOn
      (hcont.mono (Icc_subset_Icc_right hs.2))).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
    let t₀ : ℝ := sSup U
    have ht₀_mem : t₀ ∈ U := hU_cl.csSup_mem
      ⟨0, left_mem_Icc.mpr hs.1, ((N.mem_stoichClass_iff).mp hφ0).1 i⟩ ⟨s, fun _ hr ↦ hr.1.2⟩
    have ht₀_ge : 0 ≤ φ t₀ i := ht₀_mem.2
    have ht₀_lt : t₀ < s := lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦ by linarith [heq ▸ ht₀_ge]
    have hr_neg : ∀ r ∈ Ioc t₀ s, φ r i < 0 := fun r hr ↦ by
      by_contra! hnn_r; exact not_le_of_gt hr.1 (le_csSup ⟨s, fun _ hq ↦ hq.1.2⟩
        ⟨⟨ht₀_mem.1.1.trans hr.1.le, hr.2⟩, hnn_r⟩)
    have ht₀_le : φ t₀ i ≤ 0 := le_of_tendsto
      (((continuous_apply i).continuousAt.comp_continuousWithinAt
        (hcont t₀ ⟨ht₀_mem.1.1, ht₀_mem.1.2.trans hs.2⟩)).mono_left (nhdsWithin_le_iff.mpr
        (Eventually.mono (Ioc_mem_nhdsGT ht₀_lt) fun r hr ↦
          ⟨ht₀_mem.1.1.trans hr.1.le, hr.2.trans hs.2⟩)))
      (Eventually.mono (Ioc_mem_nhdsGT ht₀_lt) fun r hr ↦ (hr_neg r hr).le)
    have hIcc_sub : Icc t₀ s ⊆ Icc 0 T := fun r hr ↦ ⟨ht₀_mem.1.1.trans hr.1, hr.2.trans hs.2⟩
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₀ s)
      (f' := fun r ↦ N.drift R_rate (clampBox S B (φ r)) i)
      ((continuous_apply i).continuousOn.comp (hcont.mono hIcc_sub) (mapsTo_univ _ _))
      (fun r hr ↦ (((ContinuousLinearMap.proj i :
        (S → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt r
        (hφ r (hIcc_sub (interior_subset hr)))).mono hIcc_sub).mono interior_subset) fun r hr ↦ by
      have hri := interior_subset hr
      have hr_le0 : φ r i ≤ 0 := (eq_or_lt_of_le hri.1).elim (fun h ↦ h ▸ ht₀_le)
        fun h ↦ (hr_neg r ⟨h, hri.2⟩).le
      have hpi : clampBox S B (φ r) i = 0 := by simp [clampBox, max_eq_right hr_le0, hB]
      have hp_nn : clampBox S B (φ r) ∈ nonnegOrthant S := fun _ ↦ le_min (le_max_right _ _) hB
      rw [N.drift_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_nonneg fun j _ ↦ ?_; rw [N.stoichMatrix_apply]
      rcases Nat.eq_zero_or_pos (N.alpha i j) with ha0 | hapos
      · simp [ha0, mul_nonneg (Nat.cast_nonneg _) (hR.mapsTo_nonneg _ hp_nn j)]
      · rw [hR.zero_of_reactant_zero _ hp_nn i j hapos hpi, mul_zero]
    have hle : φ t₀ i ≤ φ s i :=
      hmono (left_mem_Icc.mpr ht₀_lt.le) (right_mem_Icc.mpr ht₀_lt.le) ht₀_lt.le
    linarith
  intro s hs
  obtain ⟨-, w₀, hw₀⟩ := (N.mem_stoichClass_iff).mp hφ0
  obtain ⟨w₁, hw₁⟩ := mem_stoichSubspace_of_hasDerivWithinAt N (convex_Icc 0 T)
    hφ (fun r _ ↦ ⟨R_rate (clampBox S B (φ r)), N.drift_def _ _⟩) (left_mem_Icc.mpr hT) hs
  exact (N.mem_stoichClass_iff).mpr ⟨hnn s hs, w₀ + w₁, by
    rw [Matrix.mulVec_add, ← add_assoc, ← hw₀, ← hw₁, add_sub_cancel]⟩

/-- **Global ODE existence on bounded $\mathscr{C}_{x_0}$**: if $\mathscr{C}_{x_0}$ is bounded,
then every $y_0 \in \mathscr{C}_{x_0}$ admits a forward-in-time CRN trajectory on $[0, \infty)$. -/
theorem exists_isCRNSolution_of_isBounded_stoichClass {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] (N : ReactionNetwork S R) {R_rate : (S → ℝ) → (R → ℝ)}
    (hR : IsAdmissibleKinetics N R_rate) {x₀ y₀ : S → ℝ}
    (hbdd : Bornology.IsBounded (N.stoichClass x₀)) (hy₀ : y₀ ∈ N.stoichClass x₀) :
    ∃ y : ℝ → S → ℝ, N.IsCRNSolution R_rate y ∧ y 0 = y₀ := by
  obtain ⟨R₀, hR₀⟩ := hbdd.exists_norm_le
  set B : ℝ := max R₀ 0 + 1; have hB_pos : 0 < B := by positivity
  let K : Set (S → ℝ) := Metric.closedBall 0 B ∩ nonnegOrthant S
  obtain ⟨L_d, hLip_d⟩ := lipschitzOnWith_drift_of_isBounded N hR (K := K) inter_subset_right
    (Metric.isBounded_closedBall.subset inter_subset_left)
  obtain ⟨M₀, hM₀⟩ := (((isCompact_closedBall 0 B).inter_right
    (isClosed_nonnegOrthant S)).image_of_continuousOn
      ((continuousOn_drift N hR).mono inter_subset_right)).isBounded.exists_norm_le
  set M_d : ℝ≥0 := ⟨max M₀ 1, zero_le_one.trans (le_max_right M₀ 1)⟩
  let Ftilde : (S → ℝ) → (S → ℝ) := fun z ↦ N.drift R_rate (clampBox S B z)
  have hclamp_mem : ∀ z : S → ℝ, clampBox S B z ∈ K := fun z ↦
    ⟨by rw [Metric.mem_closedBall, dist_zero_right]
        exact (pi_norm_le_iff_of_nonneg hB_pos.le).mpr fun i ↦ by
          change |clampBox S B z i| ≤ B
          rw [clampBox, abs_of_nonneg (le_min (le_max_right _ _) hB_pos.le)]
          exact min_le_right _ _,
      fun _ ↦ le_min (le_max_right _ _) hB_pos.le⟩
  have hLip_F : LipschitzWith L_d Ftilde := fun x y ↦ (hLip_d (hclamp_mem x) (hclamp_mem y)).trans
    (mul_le_mul_right (by simpa only [ENNReal.coe_one, one_mul] using
      (lipschitzWith_clampBox S B) x y) _)
  have hBd_F : ∀ z : S → ℝ, ‖Ftilde z‖ ≤ M_d := fun z ↦
    (hM₀ _ ⟨clampBox S B z, hclamp_mem z, rfl⟩).trans (le_max_left M₀ 1)
  have hsol_n : ∀ n : ℕ, ∃ φ : ℝ → S → ℝ, φ 0 = y₀ ∧ ∀ t ∈ Icc 0 ((n + 1 : ℕ) : ℝ),
      HasDerivWithinAt φ (Ftilde (φ t)) (Icc 0 ((n + 1 : ℕ) : ℝ)) t := fun n ↦ by
    let T : ℝ≥0 := ⟨(n + 1 : ℕ), Nat.cast_nonneg _⟩
    exact (IsPicardLindelof.of_time_independent (t₀ := ⟨0, left_mem_Icc.mpr T.2⟩) (x₀ := y₀)
      (a := M_d * T) (r := 0) (L := M_d) (K := L_d) (hb := fun z _ ↦ hBd_F z)
      (hl := hLip_F.lipschitzOnWith) (hm := by simp)).exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose φ hφ0 hφd using hsol_n
  have hagree : ∀ m n : ℕ, m ≤ n → EqOn (φ m) (φ n) (Icc 0 ((m + 1 : ℕ) : ℝ)) := fun m n hmn ↦
    have hsub : Icc (0 : ℝ) ((m + 1 : ℕ) : ℝ) ⊆ Icc 0 ((n + 1 : ℕ) : ℝ) :=
      Icc_subset_Icc_right (by exact_mod_cast Nat.succ_le_succ hmn)
    ODE_solution_unique (v := fun _ ↦ Ftilde) (K := L_d) (fun _ ↦ hLip_F)
      (fun t ht ↦ (hφd m t ht).continuousWithinAt)
      (fun t ht ↦ (hφd m t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Ico_mem_nhdsGE ht.2) fun s hs ↦ ⟨ht.1.trans hs.1, hs.2.le⟩))
      (fun t ht ↦ ((hφd n t (hsub ht)).continuousWithinAt).mono hsub)
      (fun t ht ↦ (hφd n t (hsub (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Ico_mem_nhdsGE (lt_of_lt_of_le ht.2
          (by exact_mod_cast Nat.succ_le_succ hmn)))
          fun s hs ↦ ⟨ht.1.trans hs.1, hs.2.le⟩)) ((hφ0 m).trans (hφ0 n).symm)
  let y : ℝ → S → ℝ := fun t ↦ φ ⌊max t 0⌋₊ t
  have hy_ev : ∀ t ≥ 0, ∀ᶠ s in 𝓝[Ici 0] t, y s = φ (⌊t⌋₊ + 1) s := fun t ht ↦ by
    let k : ℕ := ⌊t⌋₊ + 1
    have ht_lt : t < (k : ℝ) := by push_cast [k]; exact Nat.lt_floor_add_one t
    have hsub : ∀ s ∈ Ico 0 (k : ℝ), y s = φ k s := fun s hs ↦
      hagree ⌊max s 0⌋₊ k (by rw [max_eq_left hs.1]; exact Nat.floor_le_of_le hs.2.le)
        ⟨hs.1, by rw [max_eq_left hs.1]; push_cast; exact (Nat.lt_floor_add_one s).le⟩
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact Eventually.mono (Ico_mem_nhdsGE (by positivity : (0 : ℝ) < (k : ℝ))) hsub
    · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds ht_pos ht_lt)] with s hs
      exact hsub s ⟨hs.1.le, hs.2⟩
  have hy_mem : ∀ t ≥ 0, y t ∈ N.stoichClass x₀ ∧
      HasDerivWithinAt y (N.drift R_rate (y t)) (Ici 0) t := fun t ht ↦ by
    let k : ℕ := ⌊t⌋₊ + 1
    have ht_mem : t ∈ Icc 0 ((k + 1 : ℕ) : ℝ) :=
      ⟨ht, (Nat.lt_floor_add_one t).le.trans (by push_cast [k]; linarith)⟩
    have hφ_sc := local_sol_mem_stoichClass N hR hB_pos.le (by positivity)
      ((hφ0 k).symm ▸ hy₀) (hφd k)
    have hyk : y t = φ k t := (hy_ev t ht).self_of_nhdsWithin (mem_Ici.mpr ht)
    have hclamp_eq : clampBox S B (φ k t) = φ k t := by
      ext i; have hnn := ((N.mem_stoichClass_iff).mp (hφ_sc t ht_mem)).1 i
      have hle : φ k t i ≤ B := ((Real.le_norm_self _).trans (norm_le_pi_norm _ i)).trans
        ((hR₀ _ (hφ_sc t ht_mem)).trans ((le_max_left R₀ 0).trans (by dsimp [B]; linarith)))
      simp [clampBox, max_eq_left hnn, min_eq_left hle]
    have hnh : Icc 0 ((k + 1 : ℕ) : ℝ) ∈ 𝓝[Ici 0] t := by
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · exact Icc_mem_nhdsGE (by positivity)
      · exact nhdsWithin_le_nhds (Icc_mem_nhds ht_pos
          (by push_cast [k]; linarith [Nat.lt_floor_add_one t]))
    have hd := ((hφd k t ht_mem).mono_of_mem_nhdsWithin hnh).congr_deriv
      (show Ftilde (φ k t) = N.drift R_rate (y t) by dsimp [Ftilde]; rw [hclamp_eq, hyk])
    exact ⟨hyk ▸ hφ_sc t ht_mem, hd.congr_of_eventuallyEq_of_mem (hy_ev t ht) (mem_Ici.mpr ht)⟩
  exact ⟨y, (N.isCRNSolution_def R_rate y).mpr
    ⟨fun t ht ↦ ((N.mem_stoichClass_iff).mp (hy_mem t ht).1).1, fun t ht ↦ (hy_mem t ht).2⟩,
    by simp [y, hφ0 0]⟩

end Papers.arxiv_1407_0662
