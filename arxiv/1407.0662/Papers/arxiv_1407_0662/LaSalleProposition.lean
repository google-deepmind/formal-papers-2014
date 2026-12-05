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

public import Papers.arxiv_1407_0662.LaSalleGraphical

import Papers.arxiv_1407_0662.DiniChainRule
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Section III.F: Baire-Category LaSalle Theorems and Proposition 7

Proves the Baire-category interior and face LaSalle invariance theorems for **C5i** / **C5$'$i**,
siphon-subnetwork restriction theorems, trajectory support persistence on siphons, and
Proposition 7 (`th.lasalle`) for M. A. Al-Radhawi and D. Angeli (`arXiv:1407.0662v2`).
-/

public section

namespace Papers.arxiv_1407_0662

open Filter Matrix Set Topology
open scoped NNReal

private lemma hasConsistentSigns_neg_prop {S R : Type*} {N : ReactionNetwork S R} {c : R → ℝ}
    (h : HasConsistentReactantSigns N c) : HasConsistentReactantSigns N (-c) := by
  rw [hasConsistentReactantSigns_def] at h ⊢; intro i hi j₁ h₁ j₂ h₂
  simp only [mem_activeReactantSpecies_iff, mem_activeReactantReactions_iff, Pi.neg_apply,
    neg_ne_zero] at hi h₁ h₂
  simpa [Pi.neg_apply, realSign_neg] using h i (mem_activeReactantSpecies_iff.mpr hi)
    j₁ (mem_activeReactantReactions_iff.mpr h₁) j₂ (mem_activeReactantReactions_iff.mpr h₂)

private lemma hasConsistentSigns_full {S R K : Type*} {N : ReactionNetwork S R}
    {C : Matrix K R ℝ} (h : ∀ k : K, HasConsistentReactantSigns N (C k)) (q : K ⊕ K) :
    HasConsistentReactantSigns N (fullCoeff C q) :=
  q.casesOn h fun k ↦ hasConsistentSigns_neg_prop (h k)

private lemma realSign_mul_abs' (a : ℝ) : realSign a * |a| = a := by
  rcases lt_trichotomy 0 a with h | rfl | h
  · rw [realSign_of_pos h, abs_of_pos h, one_mul]
  · simp
  · rw [realSign_of_neg h, abs_of_neg h]; ring

/-! ## 2. Baire-Category Interior & Face LaSalle Theorems -/

section
variable {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R] {N : ReactionNetwork S R}
  {R_rate : (S → ℝ) → R → ℝ} (hR : IsAdmissibleKinetics N R_rate)
include hR

private lemma fderivWithin_rate_coord_apply (j : R) {x : S → ℝ} (hx : x ∈ nonnegOrthant S)
    (v : S → ℝ) :
    (fderivWithin ℝ R_rate (nonnegOrthant S) x v) j = ∑ m : S, rateJacobian R_rate x j m * v m := by
  have hfeq := ((ContinuousLinearMap.proj j : (R → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasFDerivWithinAt
    x (hR.contDiffOn.differentiableOn_one x hx).hasFDerivWithinAt).fderivWithin
      (uniqueDiffOn_nonnegOrthant S x hx)
  change ((ContinuousLinearMap.proj j).comp (fderivWithin ℝ R_rate (nonnegOrthant S) x)) v = _
  conv_lhs => rw [← hfeq, pi_eq_sum_univ' v, map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [map_smul, smul_eq_mul, mul_comm, rateJacobian_apply]; rfl

private lemma hasDerivWithinAt_rate_single {z : S → ℝ} (hz : z ∈ nonnegOrthant S) (i : S) (j : R)
    {u : ℝ} (hu : 0 ≤ u) :
    HasDerivWithinAt (fun h : ℝ ↦ R_rate (z + h • Pi.single i (1 : ℝ)) j)
      (rateJacobian R_rate (z + u • Pi.single i (1 : ℝ)) j i) (Ici 0) u := by
  have hline : HasDerivWithinAt (fun h : ℝ ↦ z + h • Pi.single i (1 : ℝ))
      (Pi.single i (1 : ℝ)) (Ici 0) u := by
    simpa using (HasDerivAt.const_add z ((hasDerivAt_id u).smul_const
      (Pi.single i (1 : ℝ)))).hasDerivWithinAt
  have hmaps : MapsTo (fun h : ℝ ↦ z + h • Pi.single i (1 : ℝ)) (Ici 0) (nonnegOrthant S) :=
    fun h hh m ↦ add_nonneg (hz m)
      (by by_cases hm : m = i <;> [simpa [hm] using mem_Ici.mp hh; simp [hm]])
  refine (((ContinuousLinearMap.proj j : (R → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasFDerivWithinAt
    (z + u • Pi.single i (1 : ℝ))
    (hR.contDiffOn.differentiableOn_one _ (hmaps hu)).hasFDerivWithinAt).comp_hasDerivWithinAt
      u hline hmaps).congr_deriv ?_
  dsimp only
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    fderivWithin_rate_coord_apply hR j (hmaps hu),
    Finset.sum_eq_single i (fun m _ hm ↦ by simp [Pi.single_eq_of_ne hm])
      (fun hi' ↦ absurd (Finset.mem_univ i) hi'), Pi.single_eq_same, mul_one]

private lemma rate_eq_of_eqOffFace (P_face : Set S) {x x' : S → ℝ} (hx : x ∈ nonnegOrthant S)
    (hx' : x' ∈ nonnegOrthant S) (heq : ∀ m ∉ P_face, x m = x' m)
    {j : R} (hj : j ∉ N.outputReactions P_face) : R_rate x j = R_rate x' j := by
  classical
  let γ : ℝ → S → ℝ := fun t ↦ (1 - t) • x + t • x'
  have hγ_nn : MapsTo γ (Icc 0 1) (nonnegOrthant S) := fun t ht m ↦
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hx m)) (mul_nonneg ht.1 (hx' m))
  have hγ_d : ∀ t, HasDerivAt γ (x' - x) t := fun t ↦
    ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const x).add
      ((hasDerivAt_id t).smul_const x')).congr_deriv (by ext m; simp; ring)
  have hφ_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s ↦ R_rate (γ s) j) 0 (Icc 0 1) t :=
    fun t ht ↦ (((ContinuousLinearMap.proj j : (R → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasFDerivWithinAt
      (γ t) (hR.contDiffOn.differentiableOn_one (γ t) (hγ_nn ht)).hasFDerivWithinAt)
      |>.comp_hasDerivWithinAt t (hγ_d t).hasDerivWithinAt hγ_nn).congr_deriv <| by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        fderivWithin_rate_coord_apply hR j (hγ_nn ht)]
      exact Finset.sum_eq_zero fun m _ ↦ if hm : m ∈ P_face then by
        rw [(hR.monotone_reactants (γ t) (hγ_nn ht) m j).2 (Nat.eq_zero_of_not_pos
          fun hp ↦ hj (N.mem_outputReactions_iff.mpr ⟨m, hm, hp⟩)), zero_mul]
      else by rw [Pi.sub_apply, heq m hm, sub_self, mul_zero]
  have hc : ContinuousOn (fun s ↦ R_rate (γ s) j) (Icc 0 1) :=
    fun t ht ↦ (hφ_d t ht).continuousWithinAt
  have h01 : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h11 : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  simpa [γ] using le_antisymm
    (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hc
      (fun t ht ↦ (hφ_d t (interior_subset ht)).mono interior_subset) (fun _ _ ↦ le_rfl) h01 h11
      zero_le_one)
    (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) hc
      (fun t ht ↦ (hφ_d t (interior_subset ht)).mono interior_subset) (fun _ _ ↦ le_rfl) h01 h11
      zero_le_one)

private lemma rateJacobian_pos_on_face (P_face : Set S) {x : S → ℝ} (hx_nn : x ∈ nonnegOrthant S)
    (hx_pos : ∀ m ∉ P_face, 0 < x m) {j : R} (hj : j ∉ N.outputReactions P_face)
    {i : S} (hal : 0 < N.alpha i j) : 0 < rateJacobian R_rate x j i := by
  classical
  let x' : S → ℝ := fun m ↦ if m ∈ P_face then 1 else x m
  have hx'_pos : x' ∈ posOrthant S := fun m ↦ by
    dsimp [x']; split_ifs with hm; exacts [zero_lt_one, hx_pos m hm]
  have hx'_nn := posOrthant_subset_nonnegOrthant S hx'_pos
  have hd1 := hasDerivWithinAt_rate_single hR hx_nn i j le_rfl
  have hd2 := hasDerivWithinAt_rate_single hR hx'_nn i j le_rfl
  simp only [zero_smul, add_zero] at hd1 hd2
  exact ((uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ hd1
    (hd2.congr_of_eventuallyEq_of_mem (Eventually.mono self_mem_nhdsWithin fun h hh ↦
      rate_eq_of_eqOffFace hR P_face
        (fun m ↦ add_nonneg (hx_nn m) (by by_cases hm : m = i <;> [simpa [hm] using mem_Ici.mp hh;
          simp [hm]]))
        (fun m ↦ add_nonneg (hx'_nn m) (by by_cases hm : m = i <;> [simpa [hm] using mem_Ici.mp hh;
          simp [hm]]))
        (fun m hm ↦ by simp [x', hm]) hj) self_mem_Ici)) ▸ hR.strict_pos_interior x' hx'_pos i j hal

private lemma drift_zero_on_face_mem {P_face : Set S} (hP : P_face = ∅ ∨ N.IsSiphon P_face)
    {x : S → ℝ} (hx_nn : x ∈ nonnegOrthant S) (hx_zero : ∀ i ∈ P_face, x i = 0) :
    (∀ j ∈ N.outputReactions P_face, R_rate x j = 0) ∧
      ∀ i ∈ P_face, N.drift R_rate x i = 0 := by
  have hRj : ∀ j ∈ N.outputReactions P_face, R_rate x j = 0 := fun j hj ↦
    let ⟨i₀, hi₀, hal⟩ := (N.mem_outputReactions_iff).mp hj
    hR.zero_of_reactant_zero x hx_nn i₀ j hal (hx_zero i₀ hi₀)
  refine ⟨hRj, fun i hi ↦ ?_⟩; rw [N.drift_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [N.stoichMatrix_apply]
  rcases Nat.eq_zero_or_pos (N.alpha i j) with ha0 | hapos
  · rcases Nat.eq_zero_or_pos (N.beta i j) with hb0 | hbpos
    · simp [ha0, hb0]
    · rcases hP with rfl | hSiph
      · cases hi
      · rw [hRj j (((N.isSiphon_def P_face).mp hSiph).2
          ((N.mem_inputReactions_iff).mpr ⟨i, hi, hbpos⟩)), mul_zero]
  · rw [hRj j ((N.mem_outputReactions_iff).mpr ⟨i, hi, hapos⟩), mul_zero]

private lemma dotProduct_rateTimeDeriv_eq_of_eqOn_open {xtilde : ℝ → S → ℝ}
    (hx : N.IsCRNSolution R_rate xtilde) {U : Set ℝ} (hU : IsOpen U) (hU_sub : U ⊆ Ioi 0)
    {c₁ c₂ : R → ℝ} (heq : ∀ t ∈ U, c₁ ⬝ᵥ R_rate (xtilde t) = c₂ ⬝ᵥ R_rate (xtilde t))
    {t₀ : ℝ} (ht₀ : t₀ ∈ U) :
    c₁ ⬝ᵥ rateTimeDeriv N R_rate (xtilde t₀) = c₂ ⬝ᵥ rateTimeDeriv N R_rate (xtilde t₀) := by
  have hder : ∀ c : R → ℝ, HasDerivAt (fun t ↦ c ⬝ᵥ R_rate (xtilde t))
      (c ⬝ᵥ rateTimeDeriv N R_rate (xtilde t₀)) t₀ := fun c ↦
    (HasDerivWithinAt.fun_sum fun j _ ↦ ((ContinuousLinearMap.proj j :
      (R → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t₀
      (hasDerivWithinAt_rate_comp N hR hx (le_of_lt (hU_sub ht₀)))).const_mul (c j)).hasDerivAt
      (Filter.mem_of_superset (hU.mem_nhds ht₀) fun _ h ↦ (hU_sub h).le)
  exact (hder c₁).unique ((hder c₂).congr_of_eventuallyEq
    (Filter.Eventually.mono (hU.mem_nhds ht₀) fun t ht ↦ heq t ht))

private lemma drift_zero_of_dotProduct_rateTimeDeriv_eq_zero {P_face : Set S} {c : R → ℝ}
    (hcons : HasConsistentReactantSigns N c) {x : S → ℝ} (hx_nn : x ∈ nonnegOrthant S)
    (hx_pos : ∀ m ∉ P_face, 0 < x m)
    (hperm : ∀ i' ∈ activeReactantSpecies N c,
      commonReactantSign N c i' * (N.stoichMatrix *ᵥ R_rate x) i' ≤ 0)
    (hdot : c ⬝ᵥ rateTimeDeriv N R_rate x = 0)
    {i : S} (hi : i ∈ activeReactantSpeciesOnFace N P_face c) :
    commonReactantSign N c i * (N.stoichMatrix *ᵥ R_rate x) i = 0 ∧ N.drift R_rate x i = 0 := by
  classical
  set d : S → ℝ := N.stoichMatrix *ᵥ R_rate x
  have ha0 : ∀ i' j, N.alpha i' j = 0 → rateJacobian R_rate x j i' = 0 :=
    fun i' j h ↦ (hR.monotone_reactants x hx_nn i' j).2 h
  have hterm_nn : ∀ i' : S, 0 ≤ ∑ j : R, |c j| * rateJacobian R_rate x j i' := fun i' ↦
    Finset.sum_nonneg fun j _ ↦ (Nat.eq_zero_or_pos (N.alpha i' j)).elim
      (fun h ↦ by rw [ha0 i' j h, mul_zero])
      fun hp ↦ mul_nonneg (abs_nonneg _) ((hR.monotone_reactants x hx_nn i' j).1 hp)
  have hdot_exp : c ⬝ᵥ rateTimeDeriv N R_rate x = ∑ i' : S,
      (∑ j : R, |c j| * rateJacobian R_rate x j i') * (commonReactantSign N c i' * d i') := by
    rw [rateTimeDeriv_def, N.drift_def, show c ⬝ᵥ (rateJacobian R_rate x *ᵥ d) =
        ∑ i' : S, (∑ j : R, c j * rateJacobian R_rate x j i') * d i' by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    by_cases hi' : i' ∈ activeReactantSpecies N c
    · have ht : ∀ j : R, c j * rateJacobian R_rate x j i' =
          commonReactantSign N c i' * (|c j| * rateJacobian R_rate x j i') := fun j ↦ by
        rcases Nat.eq_zero_or_pos (N.alpha i' j) with h | hal
        · rw [ha0 i' j h]; simp
        · by_cases hcj : c j = 0
          · simp [hcj]
          · rw [commonReactantSign_eq_realSign hcons
              (mem_activeReactantReactions_iff.mpr ⟨hcj, hal⟩), ← mul_assoc, realSign_mul_abs']
      simp_rw [ht, ← Finset.mul_sum]; ring
    · have hz : ∑ j : R, c j * rateJacobian R_rate x j i' = 0 := Finset.sum_eq_zero fun j _ ↦
        (Nat.eq_zero_or_pos (N.alpha i' j)).elim (fun h ↦ by rw [ha0 i' j h, mul_zero]) fun hal ↦
          by simp [by_contra fun h ↦ hi' (mem_activeReactantSpecies_iff.mpr ⟨j, h, hal⟩)]
      rw [commonReactantSign_of_not_mem hi', zero_mul, mul_zero, hz, zero_mul]
  have hi0 := (Finset.sum_eq_zero_iff_of_nonpos fun i' _ ↦ mul_nonpos_of_nonneg_of_nonpos
    (hterm_nn i') (if h : i' ∈ activeReactantSpecies N c then hperm i' h
      else by rw [commonReactantSign_of_not_mem h, zero_mul])).mp (hdot_exp ▸ hdot)
    i (Finset.mem_univ i)
  obtain ⟨j₀, hj₀_out, hj₀_ne, hj₀_pos⟩ := hi.2
  have hcoef_pos : 0 < ∑ j : R, |c j| * rateJacobian R_rate x j i := lt_of_lt_of_le
    (mul_pos (abs_pos.mpr hj₀_ne) (rateJacobian_pos_on_face hR P_face hx_nn hx_pos hj₀_out
      hj₀_pos))
    (Finset.single_le_sum (fun j _ ↦ (Nat.eq_zero_or_pos (N.alpha i j)).elim
      (fun h ↦ by rw [ha0 i j h, mul_zero])
      fun hp ↦ mul_nonneg (abs_nonneg _) ((hR.monotone_reactants x hx_nn i j).1 hp))
      (Finset.mem_univ j₀))
  have hνd0 := (mul_eq_zero.mp hi0).resolve_left hcoef_pos.ne'
  have hν_ne : commonReactantSign N c i ≠ 0 := (commonReactantSign_eq_realSign hcons
    (mem_activeReactantReactions_iff.mpr ⟨hj₀_ne, hj₀_pos⟩)) ▸
    realSign_eq_zero_iff.not.mpr hj₀_ne
  exact ⟨hνd0, N.drift_def R_rate x ▸ (mul_eq_zero.mp hνd0).resolve_left hν_ne⟩
end

private lemma chambersOnFace_iUnion_eq_univ {S R K : Type*} [Finite R] [Finite K]
    (N : ReactionNetwork S R) (P_face : Set S) (cone : K ⊕ K → Set (R → ℝ))
    (hcl_cone : ∀ q, IsClosed (cone q)) (hcov_cone : (⋃ q : K ⊕ K, cone q) = Set.univ) :
    (⋃ q ∈ {q | (interior ((zeroPadRate N P_face) ⁻¹' cone q)).Nonempty},
      (zeroPadRate N P_face) ⁻¹' cone q) = Set.univ := by
  classical
  let _ := Fintype.ofFinite R; let _ := Fintype.ofFinite K
  have : BaireSpace ({j : R // j ∉ N.outputReactions P_face} → ℝ) :=
    BaireSpace.of_completelyPseudoMetrizable
  have hcont : Continuous (zeroPadRate N P_face) := continuous_pi fun j ↦ by
    by_cases h : j ∈ N.outputReactions P_face
    · simpa [zeroPadRate_apply_of_mem _ _ _ h] using continuous_const
    · simpa [zeroPadRate_apply_of_not_mem _ _ _ h] using continuous_apply _
  have hcl : ∀ q, IsClosed ((zeroPadRate N P_face) ⁻¹' cone q) :=
    fun q ↦ (hcl_cone q).preimage hcont
  have hcov : (⋃ q : K ⊕ K, (zeroPadRate N P_face) ⁻¹' cone q) = Set.univ := by
    rw [Set.eq_univ_iff_forall]; intro r
    have hmem : zeroPadRate N P_face r ∈ ⋃ q : K ⊕ K, cone q := hcov_cone ▸ Set.mem_univ _
    simpa using hmem
  let s := Finset.univ.filter (· ∈ {q | (interior ((zeroPadRate N P_face) ⁻¹' cone q)).Nonempty})
  have hU_eq : (⋃ q ∈ s, (zeroPadRate N P_face) ⁻¹' cone q) = Set.univ :=
    (isClosed_biUnion_finset fun q _ ↦ hcl q).closure_eq ▸
      ((dense_iUnion_interior_of_closed hcl hcov).mono fun _ hr ↦
        let ⟨q, hqr⟩ := Set.mem_iUnion.mp hr
        Set.mem_iUnion₂.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨_, hqr⟩⟩,
          interior_subset hqr⟩).closure_eq
  ext r; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
  obtain ⟨q, hqs, hqr⟩ := Set.mem_iUnion₂.mp (hU_eq ▸ Set.mem_univ r)
  exact ⟨q, (Finset.mem_filter.mp hqs).2, hqr⟩

private lemma face_lasalle_core {S R K : Type*} [Fintype S] [DecidableEq S] [Fintype R] [Finite K]
    {N : ReactionNetwork S R} {C : Matrix K R ℝ} {Vtilde : (R → ℝ) → ℝ} {Vdot : (S → ℝ) → ℝ}
    (cone : K ⊕ K → Set (R → ℝ)) (hcl_cone : ∀ q, IsClosed (cone q))
    (hcov_cone : (⋃ q : K ⊕ K, cone q) = Set.univ) (hV_cont : Continuous Vtilde)
    (hV_cone : ∀ q r, r ∈ cone q → Vtilde r = fullCoeff C q ⬝ᵥ r)
    (hCons : ∀ k : K, HasConsistentReactantSigns N (C k))
    {R_rate : (S → ℝ) → R → ℝ} (hR : IsAdmissibleKinetics N R_rate)
    (hVdot_ex : ∀ x, ∃ q, R_rate x ∈ cone q ∧ fullCoeff C q ⬝ᵥ rateTimeDeriv N R_rate x = Vdot x)
    (hperm : ∀ q r, r ∈ cone q → ∀ i ∈ activeReactantSpecies N (fullCoeff C q),
      commonReactantSign N (fullCoeff C q) i * (N.stoichMatrix *ᵥ r) i ≤ 0)
    {xtilde : ℝ → S → ℝ} (hx : N.IsCRNSolution R_rate xtilde)
    {P_face : Set S} (hP_siph : P_face = ∅ ∨ N.IsSiphon P_face)
    (hx_face : ∀ t > 0, (∀ i ∈ P_face, xtilde t i = 0) ∧ (∀ i ∉ P_face, 0 < xtilde t i))
    (hVdot : ∀ t ≥ 0, Vdot (xtilde t) = 0)
    (hposDef : ∀ x ∈ nonnegOrthant S, Vtilde (R_rate x) = 0 ↔ N.stoichMatrix *ᵥ R_rate x = 0)
    (stepSet : K ⊕ K → Set (K ⊕ K))
    (hstep_prop : ∀ a b, b ∈ stepSet a → ∀ U, IsOpen U → U ⊆ Ioi 0 →
      (∀ t ∈ U, R_rate (xtilde t) ∈ cone a) →
      (∀ t ∈ U, fullCoeff C a ⬝ᵥ rateTimeDeriv N R_rate (xtilde t) = 0) →
      (∀ t ∈ U, R_rate (xtilde t) ∈ cone b))
    (hC5 : (∀ q ∈ {q | (interior ((zeroPadRate N P_face) ⁻¹' cone q)).Nonempty},
        (⋃ ℓ ∈ {ℓ | Relation.ReflTransGen (fun a b ↦ b ∈ stepSet a) q ℓ},
          activeReactantSpeciesOnFace N P_face (fullCoeff C ℓ)) = {i | i ∉ P_face}) ∨
      (∀ q ∈ {q | (interior ((zeroPadRate N P_face) ⁻¹' cone q)).Nonempty}, ∃ u : S → ℝ,
        (∀ i ∉ (⋃ ℓ ∈ {ℓ | Relation.ReflTransGen (fun a b ↦ b ∈ stepSet a) q ℓ},
          activeReactantSpeciesOnFace N P_face (fullCoeff C ℓ)), u i = 0) ∧
        ∀ j, j ∉ N.outputReactions P_face →
          fullCoeff C q j = (∑ i : S, u i • N.stoichMatrix i) j)) :
    ∀ t ≥ 0, N.drift R_rate (xtilde t) = 0 := by
  classical
  let active := {q | (interior ((zeroPadRate N P_face) ⁻¹' cone q)).Nonempty}
  have hx_sol := (N.isCRNSolution_def R_rate xtilde).mp hx
  have hx_cont : ContinuousOn xtilde (Ici 0) := fun t ht ↦ (hx_sol.2 t ht).continuousWithinAt
  have hR_cont : ContinuousOn (fun t ↦ R_rate (xtilde t)) (Ici 0) :=
    hR.contDiffOn.continuousOn.comp hx_cont hx_sol.1
  let F : (K ⊕ K) × (K ⊕ K) → Set (Ioi (0 : ℝ)) := fun p ↦
    {t | p.1 ∈ active ∧ R_rate (xtilde t.1) ∈ cone p.1 ∧ R_rate (xtilde t.1) ∈ cone p.2 ∧
      fullCoeff C p.2 ⬝ᵥ rateTimeDeriv N R_rate (xtilde t.1) = 0}
  have hRt : Continuous (fun t : Ioi (0 : ℝ) ↦ R_rate (xtilde t.1)) :=
    (hR_cont.mono Ioi_subset_Ici_self).comp_continuous continuous_subtype_val fun t ↦ t.2
  have hRd_on : ContinuousOn (fun t ↦ rateTimeDeriv N R_rate (xtilde t)) (Ici 0) :=
    (((hR.contDiffOn.continuousOn_fderivWithin (uniqueDiffOn_nonnegOrthant S) le_rfl).comp
      hx_cont hx_sol.1).clm_apply ((continuousOn_drift N hR).comp hx_cont hx_sol.1)).congr
      fun t ht ↦ by
        ext j; rw [rateTimeDeriv_def, Matrix.mulVec, dotProduct]
        exact (fderivWithin_rate_coord_apply hR j (hx_sol.1 t ht) (N.drift R_rate (xtilde t))).symm
  have hRd : Continuous (fun t : Ioi (0 : ℝ) ↦ rateTimeDeriv N R_rate (xtilde t.1)) :=
    (hRd_on.mono Ioi_subset_Ici_self).comp_continuous continuous_subtype_val fun t ↦ t.2
  have hF_cl : ∀ p, IsClosed (F p) := fun p ↦ if hp : p.1 ∈ active then by
    rw [show F p = (fun t : Ioi (0 : ℝ) ↦ R_rate (xtilde t.1)) ⁻¹' cone p.1 ∩
      ((fun t : Ioi (0 : ℝ) ↦ R_rate (xtilde t.1)) ⁻¹' cone p.2 ∩ (fun t : Ioi (0 : ℝ) ↦
        fullCoeff C p.2 ⬝ᵥ rateTimeDeriv N R_rate (xtilde t.1)) ⁻¹' {0}) by ext; simp [F, hp]]
    exact ((hcl_cone p.1).preimage hRt).inter (((hcl_cone p.2).preimage hRt).inter
      (isClosed_singleton.preimage (continuous_const.dotProduct hRd)))
    else by rw [show F p = ∅ by ext; simp [F, hp]]; exact isClosed_empty
  have hF_cov : (⋃ p, F p) = Set.univ := Set.eq_univ_iff_forall.mpr fun t ↦ by
    have hR0 := (drift_zero_on_face_mem hR hP_siph (hx_sol.1 t.1 t.2.le) (hx_face t.1 t.2).1).1
    let r_P : {j : R // j ∉ N.outputReactions P_face} → ℝ := fun j ↦ R_rate (xtilde t.1) j.1
    have hpad : zeroPadRate N P_face r_P = R_rate (xtilde t.1) := by
      ext j; by_cases h : j ∈ N.outputReactions P_face <;> simp [h, hR0, r_P]
    obtain ⟨q₁, hq₁_act, hq₁_cone⟩ := Set.mem_iUnion₂.mp
      ((chambersOnFace_iUnion_eq_univ N P_face cone hcl_cone hcov_cone).symm ▸ Set.mem_univ r_P)
    obtain ⟨q₂, hq₂_cone, hq₂_dot⟩ := hVdot_ex (xtilde t.1)
    exact Set.mem_iUnion.mpr ⟨(q₁, q₂), hq₁_act, hpad ▸ hq₁_cone, hq₂_cone,
      hq₂_dot.trans (hVdot t.1 t.2.le)⟩
  have : BaireSpace (Ioi (0 : ℝ)) := isOpen_Ioi.baireSpace
  have hdense := dense_iUnion_interior_of_closed hF_cl hF_cov
  let D : Set ℝ := Subtype.val '' (⋃ p, interior (F p))
  have hIci_sub_cl : Ici (0 : ℝ) ⊆ closure D := fun t ht ↦ closure_minimal (fun s hs ↦
    Metric.mem_closure_iff.mpr fun ε hε ↦ by
      obtain ⟨y, hyW, hyU⟩ := hdense.inter_open_nonempty (Subtype.val ⁻¹' Metric.ball s ε)
        (Metric.isOpen_ball.preimage continuous_subtype_val) ⟨⟨s, hs⟩, Metric.mem_ball_self hε⟩
      exact ⟨y.1, ⟨y, hyU, rfl⟩, by simpa [dist_comm] using Metric.mem_ball.mp hyW⟩)
    isClosed_closure (closure_Ioi (a := (0 : ℝ)) ▸ ht)
  have hD_V0 : ∀ t ∈ D, Vtilde (R_rate (xtilde t)) = 0 := by
    rintro _ ⟨⟨t₀', ht₀'_pos⟩, ht₀'_mem, rfl⟩; obtain ⟨p, hp⟩ := Set.mem_iUnion.mp ht₀'_mem
    let U : Set ℝ := Subtype.val '' interior (F p)
    have hU_open : IsOpen U := isOpen_Ioi.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_interior
    have hU_sub : U ⊆ Ioi 0 := fun _ ⟨u, _, h⟩ ↦ h ▸ u.2
    have ht₀U : t₀' ∈ U := ⟨⟨t₀', ht₀'_pos⟩, hp, rfl⟩
    have hU_mem : ∀ t ∈ U, ∃ h : t ∈ Ioi 0, (⟨t, h⟩ : Ioi (0 : ℝ)) ∈ F p :=
      fun t ⟨⟨u, hu⟩, hmem, hut⟩ ↦ ⟨hut ▸ hu, by subst hut; exact interior_subset hmem⟩
    have hU_c1 : ∀ t ∈ U, R_rate (xtilde t) ∈ cone p.1 := fun t ht ↦ (hU_mem t ht).2.2.1
    have hq₁_dot : ∀ t ∈ U, fullCoeff C p.1 ⬝ᵥ rateTimeDeriv N R_rate (xtilde t) = 0 := fun t ht ↦
      (dotProduct_rateTimeDeriv_eq_of_eqOn_open hR hx hU_open hU_sub (fun τ hτ ↦ by
        rw [← hV_cone p.1 _ (hU_c1 τ hτ), hV_cone p.2 _ (hU_mem τ hτ).2.2.2.1]) ht).trans
        (hU_mem t ht).2.2.2.2
    have hprop_reach : ∀ {ℓ}, Relation.ReflTransGen (fun a b ↦ b ∈ stepSet a) p.1 ℓ →
        (∀ t ∈ U, R_rate (xtilde t) ∈ cone ℓ) ∧
        (∀ t ∈ U, fullCoeff C ℓ ⬝ᵥ rateTimeDeriv N R_rate (xtilde t) = 0) := fun hreach ↦ by
      induction hreach with
      | refl => exact ⟨hU_c1, hq₁_dot⟩
      | @tail a b _ hstep ih =>
          have hb := hstep_prop a b hstep U hU_open hU_sub ih.1 ih.2
          exact ⟨hb, fun t ht ↦ (dotProduct_rateTimeDeriv_eq_of_eqOn_open hR hx hU_open hU_sub
            (fun τ hτ ↦ by rw [← hV_cone b _ (hb τ hτ), hV_cone a _ (ih.1 τ hτ)]) ht).trans
            (ih.2 t ht)⟩
    set reachS := ⋃ ℓ ∈ {ℓ | Relation.ReflTransGen (fun a b ↦ b ∈ stepSet a) p.1 ℓ},
      activeReactantSpeciesOnFace N P_face (fullCoeff C ℓ)
    have hdrift_reach : ∀ i ∈ reachS, N.drift R_rate (xtilde t₀') i = 0 := fun i hi ↦ by
      obtain ⟨ℓ, hℓ_reach, hi_face⟩ := Set.mem_iUnion₂.mp hi
      obtain ⟨hℓ_cone, hℓ_dot⟩ := hprop_reach hℓ_reach
      exact (drift_zero_of_dotProduct_rateTimeDeriv_eq_zero hR (hasConsistentSigns_full hCons ℓ)
        (hx_sol.1 t₀' ht₀'_pos.le) (hx_face t₀' ht₀'_pos).2
        (fun i' hi' ↦ hperm ℓ _ (hℓ_cone t₀' ht₀U) i' hi') (hℓ_dot t₀' ht₀U) hi_face).2
    rcases hC5 with hC5i | hC5p
    · refine (hposDef _ (hx_sol.1 t₀' ht₀'_pos.le)).mpr (N.drift_def R_rate _ ▸ funext fun i ↦ ?_)
      by_cases hi : i ∈ P_face
      · exact (drift_zero_on_face_mem hR hP_siph
          (hx_sol.1 _ ht₀'_pos.le) (hx_face _ ht₀'_pos).1).2 i hi
      · exact hdrift_reach i (by dsimp only [reachS]; rw [hC5i p.1 (hU_mem t₀' ht₀U).2.1]; exact hi)
    · obtain ⟨u, hu_zero, hu_eq⟩ := hC5p p.1 (hU_mem t₀' ht₀U).2.1
      rw [hV_cone p.1 _ (hU_c1 t₀' ht₀U)]
      calc fullCoeff C p.1 ⬝ᵥ R_rate (xtilde t₀')
          = ∑ j : R, (∑ i : S, u i • N.stoichMatrix i) j * R_rate (xtilde t₀') j :=
              Finset.sum_congr rfl fun j _ ↦ if hj : j ∈ N.outputReactions P_face then by
                rw [(drift_zero_on_face_mem hR hP_siph (hx_sol.1 _ ht₀'_pos.le)
                  (hx_face _ ht₀'_pos).1).1 j hj, mul_zero, mul_zero]
              else by rw [hu_eq j hj]
        _ = ∑ i : S, u i * N.drift R_rate (xtilde t₀') i := by
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, N.drift_apply,
              Matrix.mulVec, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := Finset.sum_eq_zero fun i _ ↦ if hi : i ∈ reachS then by
            rw [hdrift_reach i hi, mul_zero] else by rw [hu_zero i hi, zero_mul]
  intro t ht
  have : (𝓝[D] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hIci_sub_cl ht)
  exact N.drift_def R_rate (xtilde t) ▸ (hposDef (xtilde t) (hx_sol.1 t ht)).mp
    (tendsto_nhds_unique (((hV_cont.comp_continuousOn hR_cont) t ht).mono_left
      (nhdsWithin_mono t (by rintro _ ⟨u, _, rfl⟩; exact u.2.le))) (tendsto_const_nhds.congr'
      (Eventually.mono self_mem_nhdsWithin fun s hs ↦ (hD_V0 s hs).symm)))

private lemma conic_sum_nonneg_of_eq {S R M : Type*} [Fintype R] [Fintype M]
    {N : ReactionNetwork S R} {c : R → ℝ} {i : S} {w : M → ℝ} {v : M → R → ℝ} {r : R → ℝ}
    (hw : ∀ p, 0 ≤ w p) (hv : ∀ p, 0 ≤ v p ⬝ᵥ r)
    (hcomb : (-commonReactantSign N c i) • N.stoichMatrix i = ∑ p : M, w p • v p) :
    commonReactantSign N c i * (N.stoichMatrix *ᵥ r) i ≤ 0 := by
  have hrhs : 0 ≤ (∑ p : M, w p • v p) ⬝ᵥ r := by
    rw [sum_dotProduct]; exact Finset.sum_nonneg fun p _ ↦ by
      rw [smul_dotProduct, smul_eq_mul]; exact mul_nonneg (hw p) (hv p)
  rw [← hcomb, smul_dotProduct, smul_eq_mul, neg_mul] at hrhs
  change commonReactantSign N c i * (N.stoichMatrix i ⬝ᵥ r) ≤ 0; linarith

private lemma c4_row_nonpos_of_mem_cone {S P R K : Type*} [Fintype P] [DecidableEq P] [Fintype R]
    {N : ReactionNetwork S R} {Part : OrderedConicPartition P R K} {C : Matrix K R ℝ}
    {lam : (K ⊕ K) → S → P → ℝ} (hlam : IsC4Multipliers N Part C lam) {q : K ⊕ K} {r : R → ℝ}
    (hr : r ∈ Part.cone q) {i : S} (hi : i ∈ activeReactantSpecies N (fullCoeff C q)) :
    commonReactantSign N (fullCoeff C q) i * (N.stoichMatrix *ᵥ r) i ≤ 0 :=
  conic_sum_nonneg_of_eq (hlam q i hi).1 (fun p ↦ by
    rw [smul_dotProduct, smul_eq_mul]; exact Part.mem_cone_iff.mp hr p) (hlam q i hi).2.2

private lemma c4Prime_row_nonpos_of_mem_cone {S R K : Type*} [Fintype K] [Fintype R]
    {N : ReactionNetwork S R} {C : Matrix K R ℝ} {lam : (K ⊕ K) → S → (K ⊕ K) → ℝ}
    (hlam : IsC4PrimeMultipliers N C lam) {q : K ⊕ K} {r : R → ℝ} (hr : r ∈ cvxActiveCone C q)
    {i : S} (hi : i ∈ activeReactantSpecies N (fullCoeff C q)) :
    commonReactantSign N (fullCoeff C q) i * (N.stoichMatrix *ᵥ r) i ≤ 0 :=
  conic_sum_nonneg_of_eq (hlam q i hi).1 (fun ℓ ↦ by
    rw [sub_dotProduct]; exact sub_nonneg.mpr (mem_cvxActiveCone_iff.mp hr ℓ)) (hlam q i hi).2

private lemma dotProduct_eq_zero_of_sum_smul {S R M : Type*} [Fintype R] [Fintype M]
    {N : ReactionNetwork S R} {c : R → ℝ} {i : S} {w : M → ℝ} {v : M → R → ℝ} {r : R → ℝ}
    (hw : ∀ p, 0 ≤ w p) (hv : ∀ p, 0 ≤ v p ⬝ᵥ r)
    (hcomb : (-commonReactantSign N c i) • N.stoichMatrix i = ∑ p : M, w p • v p)
    (hνd0 : commonReactantSign N c i * (N.stoichMatrix *ᵥ r) i = 0) {p : M} (hp : w p ≠ 0) :
    v p ⬝ᵥ r = 0 := by
  have hconic0 : (∑ p : M, w p • v p) ⬝ᵥ r = 0 := by
    rw [← hcomb, smul_dotProduct, smul_eq_mul, neg_mul]
    change -(commonReactantSign N c i * (N.stoichMatrix *ᵥ r) i) = 0; rw [hνd0, neg_zero]
  rw [sum_dotProduct] at hconic0
  have hp0 := (Finset.sum_eq_zero_iff_of_nonneg fun p' _ ↦ by
    rw [smul_dotProduct, smul_eq_mul]; exact mul_nonneg (hw p') (hv p')).mp
    hconic0 p (Finset.mem_univ p)
  rw [smul_dotProduct, smul_eq_mul] at hp0; exact (mul_eq_zero.mp hp0).resolve_left hp

private lemma step_act_and_nu_d0 {S R K : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    {N : ReactionNetwork S R} {C : Matrix K R ℝ} {R_rate : (S → ℝ) → R → ℝ}
    (hR : IsAdmissibleKinetics N R_rate) (hCons : ∀ k : K, HasConsistentReactantSigns N (C k))
    {xtilde : ℝ → S → ℝ} (hx : N.IsCRNSolution R_rate xtilde) {P_face : Set S}
    (hx_face : ∀ t > 0, (∀ i ∈ P_face, xtilde t i = 0) ∧ (∀ i ∉ P_face, 0 < xtilde t i))
    {a : K ⊕ K} {i : S} (hi : i ∈ activeReactantSpeciesOnFace N P_face (fullCoeff C a))
    {t : ℝ} (ht_pos : 0 < t)
    (hperm : ∀ i' ∈ activeReactantSpecies N (fullCoeff C a),
      commonReactantSign N (fullCoeff C a) i' * (N.stoichMatrix *ᵥ R_rate (xtilde t)) i' ≤ 0)
    (ha_dot : fullCoeff C a ⬝ᵥ rateTimeDeriv N R_rate (xtilde t) = 0) :
    i ∈ activeReactantSpecies N (fullCoeff C a) ∧
      commonReactantSign N (fullCoeff C a) i * (N.stoichMatrix *ᵥ R_rate (xtilde t)) i = 0 :=
  ⟨mem_activeReactantSpecies_iff.mpr ⟨_, hi.2.choose_spec.2.1, hi.2.choose_spec.2.2⟩,
   (drift_zero_of_dotProduct_rateTimeDeriv_eq_zero hR (hasConsistentSigns_full hCons a)
     (((N.isCRNSolution_def R_rate xtilde).mp hx).1 t ht_pos.le) (hx_face t ht_pos).2 hperm
     ha_dot hi).1⟩

private lemma pwlr_face_lasalle_core {S P R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype P] [DecidableEq P] [Fintype R] [Fintype K]
    {N : ReactionNetwork S R} {Part : OrderedConicPartition P R K} {C : Matrix K R ℝ}
    {Vtilde : (R → ℝ) → ℝ} {lam : (K ⊕ K) → S → P → ℝ}
    (hCont : IsContinuousPWL Part C Vtilde) (hCons : ∀ k : K, HasConsistentReactantSigns N (C k))
    (hLam : IsC4Multipliers N Part C lam) {R_rate : (S → ℝ) → R → ℝ}
    (hR : IsAdmissibleKinetics N R_rate) {xtilde : ℝ → S → ℝ} (hx : N.IsCRNSolution R_rate xtilde)
    {P_face : Set S} (hP_siph : P_face = ∅ ∨ N.IsSiphon P_face)
    (hx_face : ∀ t > 0, (∀ i ∈ P_face, xtilde t i = 0) ∧ (∀ i ∉ P_face, 0 < xtilde t i))
    (hVdot : ∀ t ≥ 0, pwlrDot Part C N R_rate (xtilde t) = 0)
    (hposDef : ∀ x ∈ nonnegOrthant S, Vtilde (R_rate x) = 0 ↔ N.stoichMatrix *ᵥ R_rate x = 0)
    (hC5 : (∀ q ∈ activeChambersOnFace N Part P_face,
        lasalleIterSpeciesOnFace N Part C lam P_face q = {i | i ∉ P_face}) ∨
      (∀ q ∈ activeChambersOnFace N Part P_face, ∃ u : S → ℝ,
        (∀ i ∉ lasalleIterSpeciesOnFace N Part C lam P_face q, u i = 0) ∧
        ∀ j, j ∉ N.outputReactions P_face →
          fullCoeff C q j = (∑ i : S, u i • N.stoichMatrix i) j)) :
    ∀ t ≥ 0, N.drift R_rate (xtilde t) = 0 := by
  have hc := (isContinuousPWL_def Part C Vtilde).mp hCont
  refine face_lasalle_core Part.cone Part.isClosed_cone Part.iUnion_cone hc.1 hc.2 hCons hR
    (fun x ↦ exists_mem_cone_and_eq_pwlrDot Part C N R_rate x (Part.exists_mem_cone _))
    (fun q _ hr i hi ↦ c4_row_nonpos_of_mem_cone hLam hr hi) hx hP_siph hx_face hVdot hposDef
    (lasalleNeighborsOnFace N Part C lam P_face)
    (fun a b hstep U _ hU_sub ha_cone ha_dot t ht ↦ ?_) hC5
  obtain ⟨i, hi_face, hb_nbr, hb_supp⟩ := Set.mem_iUnion₂.mp hstep
  obtain ⟨hi_act, hνd0⟩ := step_act_and_nu_d0 hR hCons hx hx_face hi_face (hU_sub ht)
    (fun i' hi' ↦ c4_row_nonpos_of_mem_cone hLam (ha_cone t ht) hi') (ha_dot t ht)
  obtain ⟨hnn, -, hcomb⟩ := hLam a i hi_act
  have hsw := dotProduct_eq_zero_of_sum_smul hnn (fun p ↦ by
    rw [smul_dotProduct, smul_eq_mul]; exact Part.mem_cone_iff.mp (ha_cone t ht) p)
    hcomb hνd0 (mem_vecSupport_iff.mp hb_supp)
  rw [smul_dotProduct, smul_eq_mul] at hsw
  have hHsw0 : (Part.H *ᵥ R_rate (xtilde t)) (switchedRow Part a b) = 0 :=
    (mul_eq_zero.mp hsw).resolve_left <| by
      rcases (isSignVector_def _).mp (Part.isSignVector_signOf a) (switchedRow Part a b) with
        h | h <;> rw [h] <;> norm_num
  refine Part.mem_cone_iff.mpr fun p ↦ ?_
  by_cases hprop : RowProportional Part.H p (switchedRow Part a b)
  · obtain ⟨c, -, hc⟩ := (rowProportional_def Part.H (switchedRow Part a b) p).mp hprop.symm
    have hHp : (Part.H *ᵥ R_rate (xtilde t)) p = 0 := by
      change Part.H p ⬝ᵥ R_rate (xtilde t) = 0; rw [hc, smul_dotProduct, smul_eq_mul]
      change c * (Part.H *ᵥ R_rate (xtilde t)) (switchedRow Part a b) = 0; rw [hHsw0, mul_zero]
    rw [hHp, mul_zero]
  · rw [signOf_eq_of_not_rowProportional hb_nbr hprop]; exact Part.mem_cone_iff.mp (ha_cone t ht) p

private lemma cvx_face_lasalle_core {S R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype K] [Nonempty K]
    {N : ReactionNetwork S R} {C : Matrix K R ℝ} {lam : (K ⊕ K) → S → (K ⊕ K) → ℝ}
    (hCons : ∀ k : K, HasConsistentReactantSigns N (C k)) (hLam : IsC4PrimeMultipliers N C lam)
    {R_rate : (S → ℝ) → R → ℝ} (hR : IsAdmissibleKinetics N R_rate)
    {xtilde : ℝ → S → ℝ} (hx : N.IsCRNSolution R_rate xtilde)
    {P_face : Set S} (hP_siph : P_face = ∅ ∨ N.IsSiphon P_face)
    (hx_face : ∀ t > 0, (∀ i ∈ P_face, xtilde t i = 0) ∧ (∀ i ∉ P_face, 0 < xtilde t i))
    (hVdot : ∀ t ≥ 0, cvxPwlrDot C N R_rate (xtilde t) = 0)
    (hposDef : ∀ x ∈ nonnegOrthant S, cvxPWL C (R_rate x) = 0 ↔ N.stoichMatrix *ᵥ R_rate x = 0)
    (hC5 : (∀ q ∈ cvxActiveChambersOnFace N C P_face,
        cvxLasalleIterSpeciesOnFace N C lam P_face q = {i | i ∉ P_face}) ∨
      (∀ q ∈ cvxActiveChambersOnFace N C P_face, ∃ u : S → ℝ,
        (∀ i ∉ cvxLasalleIterSpeciesOnFace N C lam P_face q, u i = 0) ∧
        ∀ j, j ∉ N.outputReactions P_face →
          fullCoeff C q j = (∑ i : S, u i • N.stoichMatrix i) j)) :
    ∀ t ≥ 0, N.drift R_rate (xtilde t) = 0 := by
  have hcone_cl : ∀ q : K ⊕ K, IsClosed (cvxActiveCone C q) := fun q ↦ by
    rw [show cvxActiveCone C q = ⋂ ℓ : K ⊕ K,
      {r : R → ℝ | fullCoeff C ℓ ⬝ᵥ r ≤ fullCoeff C q ⬝ᵥ r} by ext r; simp [mem_cvxActiveCone_iff]]
    exact isClosed_iInter fun _ ↦ isClosed_le
      (continuous_const.dotProduct continuous_id) (continuous_const.dotProduct continuous_id)
  have hcone_cov : (⋃ q : K ⊕ K, cvxActiveCone C q) = Set.univ := Set.eq_univ_iff_forall.mpr fun r ↦
    let ⟨q, hq⟩ := exists_fullCoeff_dotProduct_eq_cvxPWL C r
    Set.mem_iUnion.mpr ⟨q, mem_cvxActiveCone_iff_eq_cvxPWL.mpr hq⟩
  have hV_cont : Continuous (cvxPWL C) := by
    simp_rw [show (fun r ↦ cvxPWL C r) = fun r ↦ ‖C.mulVecLin.toContinuousLinearMap r‖ from
      funext fun r ↦ cvxPWL_def C r]
    exact C.mulVecLin.toContinuousLinearMap.continuous.norm
  refine face_lasalle_core (cvxActiveCone C) hcone_cl hcone_cov hV_cont
    (fun _ _ hr ↦ (mem_cvxActiveCone_iff_eq_cvxPWL.mp hr).symm) hCons hR
    (fun x ↦ let ⟨q, h1, h2⟩ := exists_eq_cvxPWL_and_eq_cvxPwlrDot C N R_rate x
      ⟨q, mem_cvxActiveCone_iff_eq_cvxPWL.mpr h1, h2⟩)
    (fun q _ hr i hi ↦ c4Prime_row_nonpos_of_mem_cone hLam hr hi) hx hP_siph hx_face hVdot hposDef
    (cvxLasalleNeighborsOnFace N C lam P_face)
    (fun a b hstep U _ hU_sub ha_cone ha_dot t ht ↦ ?_) hC5
  obtain ⟨i, hi_face, hb_supp⟩ := Set.mem_iUnion₂.mp hstep
  obtain ⟨hi_act, hνd0⟩ := step_act_and_nu_d0 hR hCons hx hx_face hi_face (hU_sub ht)
    (fun i' hi' ↦ c4Prime_row_nonpos_of_mem_cone hLam (ha_cone t ht) hi') (ha_dot t ht)
  obtain ⟨hnn, hcomb⟩ := hLam a i hi_act
  have heq0 := dotProduct_eq_zero_of_sum_smul hnn (fun ℓ' ↦ by
    rw [sub_dotProduct]; exact sub_nonneg.mpr (mem_cvxActiveCone_iff.mp (ha_cone t ht) ℓ'))
    hcomb hνd0 (mem_vecSupport_iff.mp hb_supp)
  rw [sub_dotProduct] at heq0
  exact mem_cvxActiveCone_iff_eq_cvxPWL.mpr
    ((by linarith : fullCoeff C b ⬝ᵥ R_rate (xtilde t) = fullCoeff C a ⬝ᵥ R_rate (xtilde t)).trans
      (mem_cvxActiveCone_iff_eq_cvxPWL.mp (ha_cone t ht)))

theorem lasalle_face_of_c5iOnFace {S P R K : Type*} [Fintype S] [DecidableEq S] [Fintype P]
    [DecidableEq P] [Fintype R] [Fintype K] (N : ReactionNetwork S R)
    (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ) (Vtilde : (R → ℝ) → ℝ)
    (lam : (K ⊕ K) → S → P → ℝ) {R_rate : (S → ℝ) → R → ℝ}
    (hL : IsPWLRLyapunovOn N Part C Vtilde R_rate) (hR : IsAdmissibleKinetics N R_rate)
    {P_face : Set S} (hP_siph : P_face = ∅ ∨ N.IsSiphon P_face)
    (hC5 : SatisfiesC5iOnFace N Part C lam P_face) {x₀ : S → ℝ} {xtilde : ℝ → S → ℝ}
    (hx : N.IsCRNSolution R_rate xtilde)
    (hx_face : ∀ t > 0, (∀ i ∈ P_face, xtilde t i = 0) ∧ (∀ i ∉ P_face, 0 < xtilde t i))
    (hker : ∀ t ≥ 0, pwlrDot Part C N R_rate (xtilde t) = 0 ∧ xtilde t ∈ N.stoichClass x₀) :
    ∀ t ≥ 0, xtilde t ∈ N.equilibriumSet R_rate x₀ := fun t ht ↦
  (N.mem_equilibriumSet_iff).mpr ⟨(hker t ht).2, pwlr_face_lasalle_core hL.continuousPWL hC5.1
    hC5.2.1 hR hx hP_siph hx_face (fun s hs ↦ (hker s hs).1) hL.posDef (Or.inl hC5.2.2) t ht⟩

theorem lasalle_face_of_c5PrimeiOnFace {S P R K : Type*} [Fintype S] [DecidableEq S] [Fintype P]
    [DecidableEq P] [Fintype R] [Fintype K] (N : ReactionNetwork S R)
    (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ) (Vtilde : (R → ℝ) → ℝ)
    (lam : (K ⊕ K) → S → P → ℝ) {R_rate : (S → ℝ) → R → ℝ}
    (hL : IsPWLRLyapunovOn N Part C Vtilde R_rate) (hR : IsAdmissibleKinetics N R_rate)
    {P_face : Set S} (hP_siph : P_face = ∅ ∨ N.IsSiphon P_face)
    (hC5 : SatisfiesC5PrimeiOnFace N Part C lam P_face) {x₀ : S → ℝ} {xtilde : ℝ → S → ℝ}
    (hx : N.IsCRNSolution R_rate xtilde)
    (hx_face : ∀ t > 0, (∀ i ∈ P_face, xtilde t i = 0) ∧ (∀ i ∉ P_face, 0 < xtilde t i))
    (hker : ∀ t ≥ 0, pwlrDot Part C N R_rate (xtilde t) = 0 ∧ xtilde t ∈ N.stoichClass x₀) :
    ∀ t ≥ 0, xtilde t ∈ N.equilibriumSet R_rate x₀ := fun t ht ↦
  (N.mem_equilibriumSet_iff).mpr ⟨(hker t ht).2, pwlr_face_lasalle_core hL.continuousPWL hC5.1
    hC5.2.1 hR hx hP_siph hx_face (fun s hs ↦ (hker s hs).1) hL.posDef (Or.inr hC5.2.2) t ht⟩

theorem theorem_lasalle_interior_c5i {S P R K : Type*} [Fintype S] [DecidableEq S] [Fintype P]
    [DecidableEq P] [Fintype R] [Fintype K] (N : ReactionNetwork S R)
    (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ) (Vtilde : (R → ℝ) → ℝ)
    (lam : (K ⊕ K) → S → P → ℝ) {R_rate : (S → ℝ) → R → ℝ}
    (hL : IsPWLRLyapunovOn N Part C Vtilde R_rate) (hR : IsAdmissibleKinetics N R_rate)
    (hC5 : SatisfiesC5i N Part C lam) {x₀ : S → ℝ} {xtilde : ℝ → S → ℝ}
    (hx : N.IsCRNSolution R_rate xtilde) (hx_pos : ∀ t > 0, xtilde t ∈ posOrthant S)
    (hker : ∀ t ≥ 0, pwlrDot Part C N R_rate (xtilde t) = 0 ∧ xtilde t ∈ N.stoichClass x₀) :
    ∀ t ≥ 0, xtilde t ∈ N.equilibriumSet R_rate x₀ :=
  lasalle_face_of_c5iOnFace N Part C Vtilde lam hL hR (Or.inl rfl)
    ((satisfiesC5iOnFace_empty_iff N Part C lam).mpr hC5) hx
    (fun s hs ↦ ⟨fun _ h ↦ False.elim h, fun i _ ↦ hx_pos s hs i⟩) hker

theorem theorem_lasalle_interior_c5Primei {S P R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype P] [DecidableEq P] [Fintype R] [Fintype K] (N : ReactionNetwork S R)
    (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ) (Vtilde : (R → ℝ) → ℝ)
    (lam : (K ⊕ K) → S → P → ℝ) {R_rate : (S → ℝ) → R → ℝ}
    (hL : IsPWLRLyapunovOn N Part C Vtilde R_rate) (hR : IsAdmissibleKinetics N R_rate)
    (hC5 : SatisfiesC5Primei N Part C lam) {x₀ : S → ℝ} {xtilde : ℝ → S → ℝ}
    (hx : N.IsCRNSolution R_rate xtilde) (hx_pos : ∀ t > 0, xtilde t ∈ posOrthant S)
    (hker : ∀ t ≥ 0, pwlrDot Part C N R_rate (xtilde t) = 0 ∧ xtilde t ∈ N.stoichClass x₀) :
    ∀ t ≥ 0, xtilde t ∈ N.equilibriumSet R_rate x₀ :=
  lasalle_face_of_c5PrimeiOnFace N Part C Vtilde lam hL hR (Or.inl rfl)
    ((satisfiesC5PrimeiOnFace_empty_iff N Part C lam).mpr hC5) hx
    (fun s hs ↦ ⟨fun _ h ↦ False.elim h, fun i _ ↦ hx_pos s hs i⟩) hker

theorem lasalle_face_of_cvxC5iOnFace {S R K : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    [Fintype K] (N : ReactionNetwork S R) (C : Matrix K R ℝ) (lam : (K ⊕ K) → S → (K ⊕ K) → ℝ)
    {R_rate : (S → ℝ) → R → ℝ} (hL : IsCvxPWLRLyapunovOn N C R_rate)
    (hR : IsAdmissibleKinetics N R_rate) {P_face : Set S}
    (hP_siph : P_face = ∅ ∨ N.IsSiphon P_face) (hC5 : SatisfiesCvxC5iOnFace N C lam P_face)
    {x₀ : S → ℝ} {xtilde : ℝ → S → ℝ} (hx : N.IsCRNSolution R_rate xtilde)
    (hx_face : ∀ t > 0, (∀ i ∈ P_face, xtilde t i = 0) ∧ (∀ i ∉ P_face, 0 < xtilde t i))
    (hker : ∀ t ≥ 0, cvxPwlrDot C N R_rate (xtilde t) = 0 ∧ xtilde t ∈ N.stoichClass x₀) :
    ∀ t ≥ 0, xtilde t ∈ N.equilibriumSet R_rate x₀ := fun t ht ↦ by
  have : Nonempty K := hL.nonempty_rows
  exact (N.mem_equilibriumSet_iff).mpr ⟨(hker t ht).2, cvx_face_lasalle_core hC5.1 hC5.2.1 hR hx
    hP_siph hx_face (fun s hs ↦ (hker s hs).1) hL.posDef (Or.inl hC5.2.2) t ht⟩

theorem lasalle_face_of_cvxC5PrimeiOnFace {S R K : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    [Fintype K] (N : ReactionNetwork S R) (C : Matrix K R ℝ) (lam : (K ⊕ K) → S → (K ⊕ K) → ℝ)
    {R_rate : (S → ℝ) → R → ℝ} (hL : IsCvxPWLRLyapunovOn N C R_rate)
    (hR : IsAdmissibleKinetics N R_rate) {P_face : Set S}
    (hP_siph : P_face = ∅ ∨ N.IsSiphon P_face) (hC5 : SatisfiesCvxC5PrimeiOnFace N C lam P_face)
    {x₀ : S → ℝ} {xtilde : ℝ → S → ℝ} (hx : N.IsCRNSolution R_rate xtilde)
    (hx_face : ∀ t > 0, (∀ i ∈ P_face, xtilde t i = 0) ∧ (∀ i ∉ P_face, 0 < xtilde t i))
    (hker : ∀ t ≥ 0, cvxPwlrDot C N R_rate (xtilde t) = 0 ∧ xtilde t ∈ N.stoichClass x₀) :
    ∀ t ≥ 0, xtilde t ∈ N.equilibriumSet R_rate x₀ := fun t ht ↦ by
  have : Nonempty K := hL.nonempty_rows
  exact (N.mem_equilibriumSet_iff).mpr ⟨(hker t ht).2, cvx_face_lasalle_core hC5.1 hC5.2.1 hR hx
    hP_siph hx_face (fun s hs ↦ (hker s hs).1) hL.posDef (Or.inr hC5.2.2) t ht⟩

theorem theorem_lasalle_interior_cvx_c5i {S R K : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    [Fintype K] (N : ReactionNetwork S R) (C : Matrix K R ℝ) (lam : (K ⊕ K) → S → (K ⊕ K) → ℝ)
    {R_rate : (S → ℝ) → R → ℝ} (hL : IsCvxPWLRLyapunovOn N C R_rate)
    (hR : IsAdmissibleKinetics N R_rate) (hC5 : SatisfiesCvxC5i N C lam)
    {x₀ : S → ℝ} {xtilde : ℝ → S → ℝ} (hx : N.IsCRNSolution R_rate xtilde)
    (hx_pos : ∀ t > 0, xtilde t ∈ posOrthant S)
    (hker : ∀ t ≥ 0, cvxPwlrDot C N R_rate (xtilde t) = 0 ∧ xtilde t ∈ N.stoichClass x₀) :
    ∀ t ≥ 0, xtilde t ∈ N.equilibriumSet R_rate x₀ :=
  lasalle_face_of_cvxC5iOnFace N C lam hL hR (Or.inl rfl)
    ⟨hC5.1, hC5.2.1, fun q _ ↦ by rw [cvxLasalleIterSpeciesOnFace_empty, hC5.2.2 q]; ext i; simp⟩
    hx (fun s hs ↦ ⟨fun _ h ↦ False.elim h, fun i _ ↦ hx_pos s hs i⟩) hker

theorem theorem_lasalle_interior_cvx_c5Primei {S R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype K] (N : ReactionNetwork S R) (C : Matrix K R ℝ)
    (lam : (K ⊕ K) → S → (K ⊕ K) → ℝ) {R_rate : (S → ℝ) → R → ℝ}
    (hL : IsCvxPWLRLyapunovOn N C R_rate) (hR : IsAdmissibleKinetics N R_rate)
    (hC5 : SatisfiesCvxC5Primei N C lam) {x₀ : S → ℝ} {xtilde : ℝ → S → ℝ}
    (hx : N.IsCRNSolution R_rate xtilde) (hx_pos : ∀ t > 0, xtilde t ∈ posOrthant S)
    (hker : ∀ t ≥ 0, cvxPwlrDot C N R_rate (xtilde t) = 0 ∧ xtilde t ∈ N.stoichClass x₀) :
    ∀ t ≥ 0, xtilde t ∈ N.equilibriumSet R_rate x₀ :=
  lasalle_face_of_cvxC5PrimeiOnFace N C lam hL hR (Or.inl rfl)
    ⟨hC5.1, hC5.2.1, fun q _ ↦ let ⟨u, hu0, hueq⟩ := hC5.2.2 q
      ⟨u, fun i hi ↦ hu0 i (cvxLasalleIterSpeciesOnFace_empty N C lam q ▸ hi),
        fun j _ ↦ congrFun hueq j⟩⟩
    hx (fun s hs ↦ ⟨fun _ h ↦ False.elim h, fun i _ ↦ hx_pos s hs i⟩) hker

/-! ### Siphon-Subnetwork Reduction Lemmas -/

private noncomputable def zeroPadSpecies {S : Type*} (P : Set S)
    (y : {i : S // i ∉ P} → ℝ) : S → ℝ := by
  classical exact fun i ↦ if h : i ∈ P then 0 else y ⟨i, h⟩

private lemma zeroPadSpecies_nn {S : Type*} {P : Set S} {y : {i : S // i ∉ P} → ℝ}
    (hy : y ∈ nonnegOrthant {i : S // i ∉ P}) : zeroPadSpecies P y ∈ nonnegOrthant S :=
  fun m ↦ by classical dsimp [zeroPadSpecies]; split_ifs with hm; exacts [le_rfl, hy ⟨m, hm⟩]

private noncomputable def zeroPadL {S : Type*} (P : Set S) :
    ({i : S // i ∉ P} → ℝ) →L[ℝ] (S → ℝ) := by
  classical exact
    ⟨⟨⟨zeroPadSpecies P, fun _ _ ↦ by ext m; dsimp [zeroPadSpecies]; split_ifs <;> simp⟩,
      fun _ _ ↦ by ext m; dsimp [zeroPadSpecies]; split_ifs <;> simp⟩,
      continuous_pi fun m ↦ by
        by_cases hm : m ∈ P <;> simp only [zeroPadSpecies, hm, ↓reduceDIte]
        exacts [continuous_const, continuous_apply _]⟩

private lemma rateJacobian_restrictRate {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    {N : ReactionNetwork S R} {R_rate : (S → ℝ) → R → ℝ} (hR : IsAdmissibleKinetics N R_rate)
    (P : Set S) {y : {i : S // i ∉ P} → ℝ} (hy : y ∈ nonnegOrthant {i : S // i ∉ P})
    (j : {j : R // j ∉ N.outputReactions P}) (i : {i : S // i ∉ P}) :
    rateJacobian (restrictRate N P R_rate) y j i =
      rateJacobian R_rate (zeroPadSpecies P y) j.1 i.1 := by
  classical
  have hL_single : zeroPadL P (Pi.single i (1 : ℝ)) = Pi.single i.1 (1 : ℝ) := by
    ext m; change zeroPadSpecies P (Pi.single i (1 : ℝ)) m = _; dsimp [zeroPadSpecies]
    split_ifs with hm
    · exact (Pi.single_eq_of_ne (M := fun _ ↦ ℝ) (fun h : m = i.1 ↦ i.2 (h ▸ hm)) 1).symm
    · by_cases hmi : m = i.1
      · subst hmi; simp
      · rw [Pi.single_eq_of_ne (M := fun _ : {i : S // i ∉ P} ↦ ℝ)
            (fun h ↦ hmi (congrArg Subtype.val h)) (1 : ℝ),
          Pi.single_eq_of_ne (M := fun _ : S ↦ ℝ) hmi (1 : ℝ)]
  have hRj : HasFDerivWithinAt (fun w ↦ R_rate w j.1) ((ContinuousLinearMap.proj j.1).comp
      (fderivWithin ℝ R_rate (nonnegOrthant S) (zeroPadSpecies P y)))
      (nonnegOrthant S) (zeroPadSpecies P y) :=
    (ContinuousLinearMap.proj j.1 : (R → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasFDerivWithinAt _
      (hR.contDiffOn.differentiableOn_one _ (zeroPadSpecies_nn hy)).hasFDerivWithinAt
  have hcomp := hRj.comp y (zeroPadL P).hasFDerivAt.hasFDerivWithinAt
    fun _ hz ↦ zeroPadSpecies_nn hz
  rw [rateJacobian_apply, rateJacobian_apply,
    show (fun z ↦ restrictRate N P R_rate z j) = (fun w ↦ R_rate w j.1) ∘ zeroPadSpecies P from rfl,
    hcomp.fderivWithin (uniqueDiffOn_nonnegOrthant _ y hy),
    ← hRj.fderivWithin (uniqueDiffOn_nonnegOrthant S _ (zeroPadSpecies_nn hy))]
  simp [ContinuousLinearMap.comp_apply, hL_single]

theorem isAdmissibleKinetics_siphonSubnetwork {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] (N : ReactionNetwork S R) (P : Set S) [Fintype {i : S // i ∉ P}]
    [Fintype {j : R // j ∉ N.outputReactions P}] {R_rate : (S → ℝ) → R → ℝ}
    (hR : IsAdmissibleKinetics N R_rate) :
    IsAdmissibleKinetics (N.siphonSubnetwork P) (restrictRate N P R_rate) := by
  classical
  have hproj : ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun (r : R → ℝ) (j : {j : R // j ∉ N.outputReactions P}) ↦ r j.1) :=
    contDiff_pi.mpr fun j ↦ contDiff_apply ℝ (fun _ : R ↦ ℝ) j.1
  refine ⟨fun y hy j ↦ hR.mapsTo_nonneg _ (zeroPadSpecies_nn hy) j.1, ?_,
    fun y hy i j hal h0 ↦ ?_, fun y hy i j ↦ ?_, fun y hy i j hal ↦ ?_⟩
  · rw [show restrictRate N P R_rate = (fun (r : R → ℝ) j ↦ r j.1) ∘ R_rate ∘ zeroPadL P from rfl]
    exact (hproj.of_le le_top).contDiffOn.comp (hR.contDiffOn.comp
      ((zeroPadL P).contDiff.of_le le_top).contDiffOn fun _ hz ↦ zeroPadSpecies_nn hz)
      (mapsTo_univ _ _)
  · rw [ReactionNetwork.siphonSubnetwork_alpha] at hal
    exact hR.zero_of_reactant_zero _ (zeroPadSpecies_nn hy) i.1 j.1 hal
      (by simp [zeroPadSpecies, i.2, h0])
  · rw [rateJacobian_restrictRate hR P hy j i, ReactionNetwork.siphonSubnetwork_alpha]
    exact hR.monotone_reactants (zeroPadSpecies P y) (zeroPadSpecies_nn hy) i.1 j.1
  · rw [ReactionNetwork.siphonSubnetwork_alpha] at hal
    rw [rateJacobian_restrictRate hR P (posOrthant_subset_nonnegOrthant _ hy) j i]
    exact rateJacobian_pos_on_face hR P (zeroPadSpecies_nn (posOrthant_subset_nonnegOrthant _ hy))
      (fun m hm ↦ by simp [zeroPadSpecies, hm, hy ⟨m, hm⟩]) j.2 hal

theorem isCRNSolution_siphonSubnetwork {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    (N : ReactionNetwork S R) {P : Set S} [Fintype {j : R // j ∉ N.outputReactions P}]
    (hP : P = ∅ ∨ N.IsSiphon P) {R_rate : (S → ℝ) → R → ℝ} (hR : IsAdmissibleKinetics N R_rate)
    {xtilde : ℝ → S → ℝ} (hx : N.IsCRNSolution R_rate xtilde)
    (hx_zero : ∀ t ≥ 0, ∀ i ∈ P, xtilde t i = 0) :
    (N.siphonSubnetwork P).IsCRNSolution (restrictRate N P R_rate)
      (fun t ↦ restrictSpecies P (xtilde t)) := by
  classical
  let L : (S → ℝ) →L[ℝ] ({i : S // i ∉ P} → ℝ) :=
    ⟨⟨⟨restrictSpecies P, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
      continuous_pi fun i ↦ continuous_apply i.1⟩
  rw [ReactionNetwork.isCRNSolution_def] at hx ⊢
  refine ⟨fun t ht i ↦ hx.1 t ht i.1, fun t ht ↦
    (L.hasFDerivAt.comp_hasDerivWithinAt t (hx.2 t ht)).congr_deriv ?_⟩
  ext i; change restrictSpecies P (N.drift R_rate (xtilde t)) i = _
  rw [restrictSpecies_apply, ReactionNetwork.drift_apply, ReactionNetwork.drift_apply,
    Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  have hR_zero := (drift_zero_on_face_mem hR hP (hx.1 t ht) (hx_zero t ht)).1
  have hzx : zeroPadSpecies P (restrictSpecies P (xtilde t)) = xtilde t := by
    ext m; simp only [zeroPadSpecies, restrictSpecies_apply]; split_ifs with hm
    exacts [(hx_zero t ht m hm).symm, rfl]
  have hr_eq : ∀ j, restrictRate N P R_rate (restrictSpecies P (xtilde t)) j =
      R_rate (xtilde t) j.1 :=
    fun j ↦ by
      rw [restrictRate_apply]
      exact congrFun (congrArg R_rate ((funext fun m ↦ by
        by_cases hm : m ∈ P <;> simp [zeroPadSpecies, hm]).trans hzx)) j.1
  simp_rw [hr_eq, ReactionNetwork.stoichMatrix_apply, ReactionNetwork.siphonSubnetwork_alpha,
    ReactionNetwork.siphonSubnetwork_beta]
  have hsplit := Fintype.sum_subtype_add_sum_subtype (fun j : R ↦ j ∉ N.outputReactions P)
    (fun j ↦ ((N.beta i.1 j : ℝ) - N.alpha i.1 j) * R_rate (xtilde t) j)
  rw [show (∑ j : {j : R // ¬ j ∉ N.outputReactions P},
      ((N.beta i.1 j.1 : ℝ) - N.alpha i.1 j.1) * R_rate (xtilde t) j.1) = 0 from
    Finset.sum_eq_zero fun j _ ↦ by rw [hR_zero j.1 (not_not.mp j.2), mul_zero], add_zero] at hsplit
  have : (Subtype.fintype fun j : R ↦ j ∉ N.outputReactions P) = ‹_› := Subsingleton.elim _ _
  rw [← this]; exact hsplit.symm

theorem satisfiesC4Prime_siphonSubnetwork {S R K : Type*} [Fintype K]
    (N : ReactionNetwork S R) (P : Set S) (C : Matrix K R ℝ) (hC4 : SatisfiesC4Prime N C) :
    SatisfiesC4Prime (N.siphonSubnetwork P) (restrictC N P C) := by
  classical
  rw [satisfiesC4Prime_def] at hC4 ⊢
  have hcons : ∀ k, HasConsistentReactantSigns (N.siphonSubnetwork P) (restrictC N P C k) :=
    fun k ↦ (hasConsistentReactantSigns_def _ _).mpr fun i _ j₁ hj₁ j₂ hj₂ ↦ by
      rw [mem_activeReactantReactions_iff, ReactionNetwork.siphonSubnetwork_alpha] at hj₁ hj₂
      exact (hasConsistentReactantSigns_def _ _).mp (hC4.1 k) i.1
        (mem_activeReactantSpecies_iff.mpr ⟨j₁.1, hj₁.1, hj₁.2⟩)
        j₁.1 (mem_activeReactantReactions_iff.mpr ⟨hj₁.1, hj₁.2⟩)
        j₂.1 (mem_activeReactantReactions_iff.mpr ⟨hj₂.1, hj₂.2⟩)
  refine ⟨hcons, fun k i hi ↦ ?_⟩
  obtain ⟨j₀, hj₀_ne, hj₀_pos⟩ := mem_activeReactantSpecies_iff.mp hi
  rw [ReactionNetwork.siphonSubnetwork_alpha] at hj₀_pos
  obtain ⟨lam, hlam_nn, hlam_eq⟩ := hC4.2 k i.1 (mem_activeReactantSpecies_iff.mpr
    ⟨j₀.1, hj₀_ne, hj₀_pos⟩)
  have hν : commonReactantSign (N.siphonSubnetwork P) (restrictC N P C k) i =
      commonReactantSign N (C k) i.1 := by
    rw [commonReactantSign_eq_realSign (hcons k) (mem_activeReactantReactions_iff.mpr
        ⟨hj₀_ne, (ReactionNetwork.siphonSubnetwork_alpha N P i j₀).symm ▸ hj₀_pos⟩),
      commonReactantSign_eq_realSign (hC4.1 k) (mem_activeReactantReactions_iff.mpr
        ⟨hj₀_ne, hj₀_pos⟩)]; rfl
  exact ⟨lam, hlam_nn, funext fun j ↦ by
    simpa [hν, restrictC_apply, ReactionNetwork.stoichMatrix_apply] using congrFun hlam_eq j.1⟩

/-! ## 3. Support Persistence and Proposition 7 (`\ref{th.lasalle}`) -/

/-- Condition that every inflow reaction (no reactants) has strictly positive rate everywhere on
the nonnegative orthant (automatically satisfied by positive mass-action kinetics). -/
def IsPositiveInflows {S R : Type*} (N : ReactionNetwork S R) (R_rate : (S → ℝ) → R → ℝ) : Prop :=
  ∀ j ∈ N.inflowReactions, ∀ x ∈ nonnegOrthant S, 0 < R_rate x j
lemma isPositiveInflows_def {S R : Type*} (N : ReactionNetwork S R) (R_rate : (S → ℝ) → R → ℝ) :
    IsPositiveInflows N R_rate ↔
      ∀ j ∈ N.inflowReactions, ∀ x ∈ nonnegOrthant S, 0 < R_rate x j := Iff.rfl

lemma isPositiveInflows_massActionKinetics {S R : Type*} [Fintype S] (N : ReactionNetwork S R)
    {k : R → ℝ} (hk : k ∈ posOrthant R) : IsPositiveInflows N (N.massActionKinetics k) :=
  fun j hj _ _ ↦ by
    have hα : ∀ i : S, N.alpha i j = 0 := fun i ↦ Nat.eq_zero_of_not_pos fun hp ↦ by
      have hm := (N.mem_reactantsOf_iff).mpr hp; rw [N.mem_inflowReactions_iff.mp hj] at hm
      cases hm
    simp [ReactionNetwork.massActionKinetics_apply, hα, hk j]

lemma isPositiveInflows_of_inflowReactions_eq_empty {S R : Type*} (N : ReactionNetwork S R)
    (R_rate : (S → ℝ) → R → ℝ) (h : N.inflowReactions = ∅) : IsPositiveInflows N R_rate :=
  fun _ hj ↦ (h ▸ hj).elim

private lemma exists_rate_lipschitzOnSolution {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] {N : ReactionNetwork S R} {R_rate : (S → ℝ) → R → ℝ}
    (hR : IsAdmissibleKinetics N R_rate) {xtilde : ℝ → S → ℝ} (hx : N.IsCRNSolution R_rate xtilde)
    {a b : ℝ} (ha : 0 ≤ a) :
    ∃ (M : ℝ) (L_R : ℝ≥0),
      LipschitzOnWith L_R R_rate {x : S → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ max M 1} ∧
      ∀ τ ∈ Icc a b, ∀ m : S, 0 ≤ xtilde τ m ∧ xtilde τ m ≤ max M 1 := by
  have hx_sol := (N.isCRNSolution_def R_rate xtilde).mp hx
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn fun τ hτ ↦
    (hx_sol.2 τ (ha.trans hτ.1)).continuousWithinAt.mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha))).isBounded.exists_norm_le
  let B : Set (S → ℝ) := Set.pi Set.univ fun _ : S ↦ Icc (0 : ℝ) (max M 1)
  have hB_eq : {x : S → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ max M 1} = B :=
    Set.ext fun _ ↦ by simp only [B, Set.mem_univ_pi, Set.mem_Icc]; rfl
  have hB_conv : Convex ℝ B := convex_pi fun _ _ ↦ convex_Icc 0 (max M 1)
  have hB_sub : B ⊆ nonnegOrthant S := fun _ hx' i ↦ (hx' i trivial).1
  have hB_uniq : UniqueDiffOn ℝ B := uniqueDiffOn_convex hB_conv ⟨fun _ ↦ 1 / 2,
    interior_maximal (s := B) (t := Set.pi Set.univ fun _ : S ↦ Ioo (0 : ℝ) (max M 1))
      (fun _ hx' i hi ↦ Ioo_subset_Icc_self (hx' i hi)) (isOpen_set_pi Set.finite_univ
      fun _ _ ↦ isOpen_Ioo) fun _ _ ↦ ⟨by norm_num, by linarith [le_max_right M 1]⟩⟩
  have hdiff := hR.contDiffOn.differentiableOn_one
  obtain ⟨L_R, hL_R⟩ := ((isCompact_univ_pi fun _ : S ↦
      isCompact_Icc (a := 0) (b := max M 1)).image_of_continuousOn
      ((continuous_nnNorm.comp_continuousOn (hR.contDiffOn.continuousOn_fderivWithin
        (uniqueDiffOn_nonnegOrthant S) le_rfl)).mono hB_sub)).bddAbove
  refine ⟨M, L_R, hB_eq ▸ hB_conv.lipschitzOnWith_of_nnNorm_fderivWithin_le (hdiff.mono hB_sub)
    (fun x hxB ↦ (((hdiff x (hB_sub hxB)).hasFDerivWithinAt.mono hB_sub).fderivWithin
      (hB_uniq x hxB)) ▸ hL_R ⟨x, hxB, rfl⟩), fun τ hτ m ↦ ⟨hx_sol.1 τ (ha.trans hτ.1) m,
    ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ norm_le_pi_norm (xtilde τ) m)).trans
      ((hM _ ⟨τ, hτ, rfl⟩).trans (le_max_left M 1))⟩⟩

private lemma rate_le_lipschitz_mul_coord {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    {N : ReactionNetwork S R} {R_rate : (S → ℝ) → R → ℝ} (hR : IsAdmissibleKinetics N R_rate)
    {M : ℝ} {L_R : ℝ≥0}
    (hLip : LipschitzOnWith L_R R_rate {x : S → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ max M 1})
    {x : S → ℝ} (hxB : ∀ m, 0 ≤ x m ∧ x m ≤ max M 1) {i : S} {j : R} (hal : 0 < N.alpha i j) :
    R_rate x j ≤ (L_R : ℝ) * x i := by
  classical
  let x' : S → ℝ := Function.update x i 0
  have hx'B : ∀ m, 0 ≤ x' m ∧ x' m ≤ max M 1 := fun m ↦ by
    by_cases hm : m = i <;>
      simp [x', hm, zero_le_one.trans (le_max_right M 1), (hxB m).1, (hxB m).2]
  have hnorm : ‖x - x'‖ ≤ x i := (pi_norm_le_iff_of_nonneg (hxB i).1).mpr fun m ↦ by
    by_cases hm : m = i <;> simp [x', hm, abs_of_nonneg (hxB i).1, (hxB i).1]
  have hz := hR.zero_of_reactant_zero x' (fun m ↦ (hx'B m).1) i j hal (Function.update_self i 0 x)
  have hlip : ‖R_rate x - R_rate x'‖ ≤ (L_R : ℝ) * ‖x - x'‖ := by
    simpa [dist_eq_norm] using hLip.dist_le_mul x hxB x' hx'B
  exact (show R_rate x j = (R_rate x - R_rate x') j by simp [hz]).symm ▸
    ((Real.le_norm_self _).trans (norm_le_pi_norm _ j)).trans
      (hlip.trans (mul_le_mul_of_nonneg_left hnorm L_R.2))

private lemma exp_mul_le_of_deriv_ge {h h' : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hd : ∀ τ ∈ Icc a b, HasDerivWithinAt h (h' τ) (Icc a b) τ)
    (hineq : ∀ τ ∈ Ioo a b, 0 ≤ h' τ + c * h τ) :
    Real.exp (c * a) * h a ≤ Real.exp (c * b) * h b := by
  have hg : ∀ τ ∈ Icc a b, HasDerivWithinAt (fun s ↦ Real.exp (c * s) * h s)
      (Real.exp (c * τ) * (h' τ + c * h τ)) (Icc a b) τ := fun τ hτ ↦
    (((hasDerivAt_id τ).const_mul c).exp.hasDerivWithinAt.mul (hd τ hτ)).congr_deriv
      (by simp; ring)
  exact (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun τ hτ ↦ (hg τ hτ).continuousWithinAt) (fun τ hτ ↦ (hg τ (interior_subset hτ)).mono
      interior_subset) fun τ hτ ↦ mul_nonneg (Real.exp_pos _).le (hineq τ (by
        simpa [interior_Icc] using hτ))) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

theorem x_pos_of_pos_le {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    {N : ReactionNetwork S R} {R_rate : (S → ℝ) → R → ℝ} (hR : IsAdmissibleKinetics N R_rate)
    {xtilde : ℝ → S → ℝ} (hx : N.IsCRNSolution R_rate xtilde) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) {i : S} (hpos : 0 < xtilde s i) : 0 < xtilde t i := by
  have hx_sol := (N.isCRNSolution_def R_rate xtilde).mp hx
  obtain ⟨M, L_R, hLip, hτB⟩ := exists_rate_lipschitzOnSolution hR hx hs (b := t)
  have hle := exp_mul_le_of_deriv_ge (h := fun τ ↦ xtilde τ i)
    (h' := fun τ ↦ N.drift R_rate (xtilde τ) i) (c := ∑ j : R, (N.alpha i j : ℝ) * (L_R : ℝ)) hst
    (fun τ hτ ↦ ((ContinuousLinearMap.proj i : (S → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt
      τ (hx_sol.2 τ (hs.trans hτ.1))).mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs)))
    fun τ hτ ↦ by
      have hτ' := Ioo_subset_Icc_self hτ
      rw [N.drift_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_nonneg fun j _ ↦ by
        rw [N.stoichMatrix_apply]; rcases Nat.eq_zero_or_pos (N.alpha i j) with ha0 | hapos
        · simp [ha0, mul_nonneg (Nat.cast_nonneg _)
            (hR.mapsTo_nonneg _ (hx_sol.1 τ (hs.trans hτ'.1)) j)]
        · have := mul_le_mul_of_nonneg_left (rate_le_lipschitz_mul_coord hR hLip (hτB τ hτ') hapos)
            (Nat.cast_nonneg (N.alpha i j))
          have := mul_nonneg (Nat.cast_nonneg (N.beta i j))
            (hR.mapsTo_nonneg _ (hx_sol.1 τ (hs.trans hτ'.1)) j)
          linarith [mul_assoc (N.alpha i j : ℝ) (L_R : ℝ) (xtilde τ i)]
  exact pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos (Real.exp_pos _) hpos) hle)
    (Real.exp_pos _).le

lemma rate_pos_of_reactants_pos {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    {N : ReactionNetwork S R} {R_rate : (S → ℝ) → R → ℝ}
    (hR : IsAdmissibleKinetics N R_rate) (hIn : IsPositiveInflows N R_rate)
    {P_face : Set S} {x : S → ℝ} (hx_nn : x ∈ nonnegOrthant S)
    (hx_pos : ∀ m ∉ P_face, 0 < x m) {j : R} (hj : j ∉ N.outputReactions P_face) :
    0 < R_rate x j := by
  classical
  by_cases hj_in : j ∈ N.inflowReactions
  · exact hIn j hj_in x hx_nn
  · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : S, 0 < N.alpha i₀ j := by
      by_contra! h0; exact hj_in (N.mem_inflowReactions_iff.mpr <| by ext m; simp [h0 m])
    let x' : S → ℝ := fun m ↦ if m ∈ P_face then 1 else x m
    have hx'_pos : x' ∈ posOrthant S := fun m ↦ by
      dsimp [x']; split_ifs with hm; exacts [zero_lt_one, hx_pos m hm]
    rw [rate_eq_of_eqOffFace hR P_face hx_nn (posOrthant_subset_nonnegOrthant S hx'_pos)
      (fun m hm ↦ by simp [x', hm]) hj]
    let z : S → ℝ := Function.update x' i₀ 0
    have hz : z ∈ nonnegOrthant S := fun m ↦ by
      by_cases hm : m = i₀ <;> simp [z, hm, (hx'_pos m).le]
    have hzx : z + x' i₀ • Pi.single i₀ (1 : ℝ) = x' := funext fun m ↦ by
      by_cases hm : m = i₀ <;> simp [z, hm]
    have hder : ∀ u ∈ Icc (0 : ℝ) (x' i₀), HasDerivWithinAt
        (fun h ↦ R_rate (z + h • Pi.single i₀ (1 : ℝ)) j)
        (rateJacobian R_rate (z + u • Pi.single i₀ (1 : ℝ)) j i₀) (Icc 0 (x' i₀)) u :=
      fun u hu ↦ (hasDerivWithinAt_rate_single hR hz i₀ j hu.1).mono Icc_subset_Ici_self
    have hlt := (strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 (x' i₀))
      (fun u hu ↦ (hder u hu).continuousWithinAt) (fun u hu ↦ (hder u (interior_subset hu)).mono
        interior_subset) fun u hu ↦ by
        rw [interior_Icc] at hu
        exact hR.strict_pos_interior _ (fun m ↦ by
          by_cases hm : m = i₀ <;> simp [z, hm, hu.1, hx'_pos m]) i₀ j hi₀)
      (left_mem_Icc.mpr (hx'_pos i₀).le) (right_mem_Icc.mpr (hx'_pos i₀).le) (hx'_pos i₀)
    simpa [hzx, hR.zero_of_reactant_zero z hz i₀ j hi₀ (Function.update_self i₀ 0 x')] using hlt

/-- **Trajectory Support-Persistence Theorem**: along any `IsCRNSolution` with admissible
kinetics and positive inflows, the zero-set $P$ is constant for $t > 0$, vanishes on $[0, \infty)$,
and satisfies $P = \emptyset$ or $P$ is a siphon of $N$. -/
theorem siphon_persistence_along_isCRNSolution {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] {N : ReactionNetwork S R} {R_rate : (S → ℝ) → R → ℝ}
    (hR : IsAdmissibleKinetics N R_rate) (hIn : IsPositiveInflows N R_rate)
    {xtilde : ℝ → S → ℝ} (hx : N.IsCRNSolution R_rate xtilde) :
    ∃ P : Set S, (P = ∅ ∨ N.IsSiphon P) ∧
      (∀ t ≥ 0, ∀ i ∈ P, xtilde t i = 0) ∧ (∀ t > 0, ∀ i ∉ P, 0 < xtilde t i) := by
  classical
  have hx_sol := (N.isCRNSolution_def R_rate xtilde).mp hx
  let Z : ℝ → Finset S := fun t ↦ Finset.univ.filter (fun i ↦ xtilde t i = 0)
  have hZ_anti : ∀ s t : ℝ, 0 ≤ s → s ≤ t → Z t ⊆ Z s := fun s t hs hst i hi ↦ by
    simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact by_contra fun hne ↦ (x_pos_of_pos_le hR hx hs hst
      (lt_of_le_of_ne (hx_sol.1 s hs i) (Ne.symm hne))).ne' hi
  let cards := (Finset.range (Fintype.card S + 1)).filter (fun n ↦ ∃ t > 0, (Z t).card = n)
  have hcards_mem : ∀ t > 0, (Z t).card ∈ cards := fun t ht ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _)), t, ht, rfl⟩
  obtain ⟨δ, hδ_pos, hδ_card⟩ := (Finset.mem_filter.mp
    (Finset.max'_mem cards ⟨(Z 1).card, hcards_mem 1 zero_lt_one⟩)).2
  have hZ_const : ∀ t ∈ Ioc 0 δ, Z t = Z δ := fun t ht ↦ (Finset.eq_of_subset_of_card_le
    (hZ_anti t δ ht.1.le ht.2) (hδ_card ▸ Finset.le_max' cards _ (hcards_mem t ht.1))).symm
  let P : Set S := (Z δ : Set S)
  have hP_siph : P = ∅ ∨ N.IsSiphon P := by
    by_cases hne : P.Nonempty
    · refine Or.inr ((N.isSiphon_def P).mpr ⟨hne, fun j hj ↦ by_contra fun hj_out ↦ ?_⟩)
      obtain ⟨i, hi_P, hβ_pos⟩ := (N.mem_inputReactions_iff).mp hj
      let t₀ : ℝ := δ / 2; have ht₀ : t₀ ∈ Ioc 0 δ := ⟨half_pos hδ_pos, half_le_self hδ_pos.le⟩
      have hi_z : xtilde t₀ i = 0 := by
        have hm : i ∈ Z t₀ := (hZ_const t₀ ht₀).symm ▸ Finset.mem_coe.mp hi_P
        exact (Finset.mem_filter.mp hm).2
      have hx_pos_t₀ : ∀ m ∉ P, 0 < xtilde t₀ m := fun m hm ↦ lt_of_le_of_ne
        (hx_sol.1 t₀ ht₀.1.le m) (Ne.symm fun h ↦ hm (Finset.mem_coe.mpr (hZ_const t₀ ht₀ ▸
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
      have hmin : IsLocalMin (fun s ↦ xtilde s i) t₀ := Eventually.mono (Ioi_mem_nhds ht₀.1)
        fun s hs ↦ show xtilde t₀ i ≤ xtilde s i from hi_z.symm ▸ hx_sol.1 s (le_of_lt hs) i
      have hdrift0 := hmin.hasDerivAt_eq_zero (((ContinuousLinearMap.proj i :
        (S → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t₀
          (hx_sol.2 t₀ ht₀.1.le)).hasDerivAt (Ici_mem_nhds ht₀.1))
      dsimp only [ContinuousLinearMap.proj_apply] at hdrift0
      rw [N.drift_apply, Matrix.mulVec, dotProduct] at hdrift0
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ by
        rw [N.stoichMatrix_apply]; rcases Nat.eq_zero_or_pos (N.alpha i j') with ha0 | hapos
        · simp [ha0, mul_nonneg (Nat.cast_nonneg _)
            (hR.mapsTo_nonneg _ (hx_sol.1 t₀ ht₀.1.le) j')]
        · simp [hR.zero_of_reactant_zero _ (hx_sol.1 t₀ ht₀.1.le) i j' hapos hi_z]).mp
        hdrift0 j (Finset.mem_univ j)
      have hα0 : N.alpha i j = 0 :=
        Nat.eq_zero_of_not_pos fun hp ↦ hj_out (N.mem_outputReactions_iff.mpr ⟨i, hi_P, hp⟩)
      rw [N.stoichMatrix_apply, hα0, Nat.cast_zero, sub_zero] at hj0
      exact (mul_pos (Nat.cast_pos.mpr hβ_pos)
        (rate_pos_of_reactants_pos hR hIn (hx_sol.1 t₀ ht₀.1.le) hx_pos_t₀ hj_out)).ne' hj0
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)
  have hx_zero : ∀ t ≥ 0, ∀ i ∈ P, xtilde t i = 0 := fun t ht i hi ↦ by
    rcases le_total t δ with htd | hdt
    · exact (Finset.mem_filter.mp (hZ_anti t δ ht htd (Finset.mem_coe.mp hi))).2
    · by_contra hne_t
      obtain ⟨M, L_R, hLip, hτB⟩ := exists_rate_lipschitzOnSolution hR hx hδ_pos.le (b := t)
      let C : ℝ := ∑ m ∈ Z δ, ∑ j : R, (N.beta m j : ℝ) * (L_R : ℝ)
      have hle := exp_mul_le_of_deriv_ge (h := fun τ ↦ - ∑ m ∈ Z δ, xtilde τ m)
        (h' := fun τ ↦ - ∑ m ∈ Z δ, N.drift R_rate (xtilde τ) m) (c := -C) hdt
        (fun τ hτ ↦ (HasDerivWithinAt.fun_sum fun m _ ↦ ((ContinuousLinearMap.proj m :
          (S → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt τ (hx_sol.2 τ
            (hδ_pos.le.trans hτ.1))).mono
          (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hδ_pos.le))).neg)
        fun τ hτ ↦ by
          have hτ' := Ioo_subset_Icc_self hτ
          have hS_ub : ∑ m ∈ Z δ, N.drift R_rate (xtilde τ) m ≤ C * ∑ m ∈ Z δ, xtilde τ m :=
            calc ∑ m ∈ Z δ, N.drift R_rate (xtilde τ) m
                ≤ ∑ m ∈ Z δ, ∑ j : R,
                    ((N.beta m j : ℝ) * (L_R : ℝ)) * ∑ m' ∈ Z δ, xtilde τ m' :=
                  Finset.sum_le_sum fun m hm ↦ by
                    simp only [N.drift_apply, Matrix.mulVec, dotProduct]
                    refine Finset.sum_le_sum fun j _ ↦ ?_; rw [N.stoichMatrix_apply]
                    by_cases hj : j ∈ N.outputReactions P
                    · obtain ⟨m₀, hm₀, hal₀⟩ := (N.mem_outputReactions_iff).mp hj
                      have := mul_le_mul_of_nonneg_left ((rate_le_lipschitz_mul_coord hR hLip
                        (hτB τ hτ') hal₀).trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum
                        (fun m' _ ↦ hx_sol.1 τ (hδ_pos.le.trans hτ'.1) m') hm₀) L_R.2))
                        (Nat.cast_nonneg (N.beta m j))
                      have := mul_nonneg (Nat.cast_nonneg (N.alpha m j))
                        (hR.mapsTo_nonneg _ (hx_sol.1 τ (hδ_pos.le.trans hτ'.1)) j)
                      linarith [mul_assoc (N.beta m j : ℝ) (L_R : ℝ) (∑ m' ∈ Z δ, xtilde τ m')]
                    · have hα0 : N.alpha m j = 0 := Nat.eq_zero_of_not_pos fun hp ↦
                        hj (N.mem_outputReactions_iff.mpr ⟨m, hm, hp⟩)
                      have hβ0 : N.beta m j = 0 := hP_siph.elim
                        (fun h0 ↦ absurd (show m ∈ P from hm) (h0 ▸ Set.notMem_empty m))
                        fun hSiph ↦ Nat.eq_zero_of_not_pos fun hp ↦ hj (((N.isSiphon_def P).mp
                          hSiph).2 ((N.mem_inputReactions_iff).mpr ⟨m, hm, hp⟩))
                      simp [hα0, hβ0]
              _ = C * ∑ m ∈ Z δ, xtilde τ m := by dsimp only [C]; simp only [Finset.sum_mul]
          linarith
      rw [Finset.sum_eq_zero fun m hm ↦ (Finset.mem_filter.mp hm).2, neg_zero, mul_zero] at hle
      have hSt0 : ∑ m ∈ Z δ, xtilde t m ≤ 0 := by
        linarith [nonpos_of_mul_nonpos_right (by simpa [mul_neg] using hle)
          (Real.exp_pos (-C * t))]
      exact hne_t (le_antisymm ((Finset.single_le_sum (fun m _ ↦ hx_sol.1 t ht m)
        (Finset.mem_coe.mp hi)).trans hSt0) (hx_sol.1 t ht i))
  refine ⟨P, hP_siph, hx_zero, fun t ht i hi ↦ ?_⟩
  rcases le_total t δ with htd | hdt
  · have hm : i ∉ Z t := fun h ↦ hi (Finset.mem_coe.mpr (hZ_const t ⟨ht, htd⟩ ▸ h))
    simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact lt_of_le_of_ne (hx_sol.1 t ht.le i) (Ne.symm hm)
  · have hm : i ∉ Z δ := hi; simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact x_pos_of_pos_le hR hx hδ_pos.le hdt
      (lt_of_le_of_ne (hx_sol.1 δ hδ_pos.le i) (Ne.symm hm))

lemma siphon_critical_of_mem_stoichClass_posOrthant {S R : Type*} [Fintype S] [Fintype R]
    {N : ReactionNetwork S R} {x₀ x : S → ℝ} (hx₀ : x₀ ∈ posOrthant S) (hx : x ∈ N.stoichClass x₀)
    {P : Set S} (hP : N.IsSiphon P) (hx_zero : ∀ i ∈ P, x i = 0) : N.IsCriticalSiphon P := by
  classical
  refine (N.isCriticalSiphon_def P).mpr
    ⟨hP, (N.isCriticalSpeciesSet_def P).mpr fun ⟨d, hd, hs⟩ ↦ ?_⟩
  rw [N.isConservationLaw_def, isSemipositive_def] at hd
  obtain ⟨-, w, rfl⟩ := (N.mem_stoichClass_iff).mp hx
  have hdx0 : d ⬝ᵥ x₀ = 0 := by
    rw [← show d ⬝ᵥ (x₀ + N.stoichMatrix *ᵥ w) = d ⬝ᵥ x₀ by
      rw [dotProduct_add, dotProduct_mulVec, hd.2, zero_dotProduct, add_zero]]
    exact Finset.sum_eq_zero fun i _ ↦ if hi : i ∈ P then by rw [hx_zero i hi, mul_zero]
      else by rw [by_contra fun hn ↦ hi (hs (mem_vecSupport_iff.mpr hn)), zero_mul]
  rw [dotProduct] at hdx0; obtain ⟨i₀, hi₀⟩ := hd.1.2
  linarith [lt_of_lt_of_le (mul_pos hi₀ (hx₀ i₀))
    (Finset.single_le_sum (fun m _ ↦ mul_nonneg (hd.1.1 m) (hx₀ m).le) (Finset.mem_univ i₀))]

private lemma siphonSubnetwork_empty_isSiphon {S R : Type*} (N : ReactionNetwork S R)
    {P : Set S} (hP : N.IsSiphon P) : (N.siphonSubnetwork ∅).IsSiphon (Subtype.val ⁻¹' P) := by
  obtain ⟨⟨i, hi⟩, hio⟩ := (N.isSiphon_def P).mp hP
  refine (ReactionNetwork.isSiphon_def _ _).mpr ⟨⟨⟨i, Set.notMem_empty i⟩, hi⟩, fun j hj ↦ ?_⟩
  obtain ⟨i₁, hi₁, hβ⟩ := ((N.siphonSubnetwork ∅).mem_inputReactions_iff).mp hj
  obtain ⟨i', hi', hα⟩ := (N.mem_outputReactions_iff).mp
    (hio ((N.mem_inputReactions_iff).mpr ⟨i₁.1, hi₁, by simpa using hβ⟩))
  exact ((N.siphonSubnetwork ∅).mem_outputReactions_iff).mpr
    ⟨⟨i', Set.notMem_empty i'⟩, hi', by simpa using hα⟩

private lemma siphonSubnetwork_empty_isCriticalSiphon {S R : Type*} [Fintype S]
    (N : ReactionNetwork S R) {P : Set S} (hP : N.IsCriticalSiphon P) :
    (N.siphonSubnetwork ∅).IsCriticalSiphon (Subtype.val ⁻¹' P) := by
  classical
  obtain ⟨hP1, hP2⟩ := (N.isCriticalSiphon_def P).mp hP
  refine (ReactionNetwork.isCriticalSiphon_def _ _).mpr ⟨siphonSubnetwork_empty_isSiphon N hP1,
    (ReactionNetwork.isCriticalSpeciesSet_def _ _).mpr fun ⟨d, hd, hsupp⟩ ↦ ?_⟩
  rw [ReactionNetwork.isConservationLaw_def, isSemipositive_def] at hd
  refine (N.isCriticalSpeciesSet_def P).mp hP2 ⟨fun i ↦ d ⟨i, Set.notMem_empty i⟩,
    (N.isConservationLaw_def _).mpr ⟨(isSemipositive_def _).mpr
      ⟨fun i ↦ hd.1.1 _, let ⟨i, hi⟩ := hd.1.2; ⟨i.1, hi⟩⟩, funext fun j ↦ ?_⟩,
    fun i hi ↦ hsupp (mem_vecSupport_iff.mpr (by simpa [mem_vecSupport_iff] using hi))⟩
  have hj := congrFun hd.2 ⟨j, fun h ↦ by simp [ReactionNetwork.mem_outputReactions_iff] at h⟩
  simp only [Matrix.vecMul, dotProduct, ReactionNetwork.stoichMatrix_apply,
    ReactionNetwork.siphonSubnetwork_alpha, ReactionNetwork.siphonSubnetwork_beta,
    Pi.zero_apply] at hj ⊢
  exact (Fintype.sum_equiv (Equiv.subtypeUnivEquiv Set.notMem_empty) _ _
    fun _ ↦ rfl).symm.trans hj

private lemma empty_union_image_preimage {S : Type*} (P : Set S) :
    (∅ : Set S) ∪ Subtype.val '' (Subtype.val ⁻¹' P : Set {i : S // i ∉ (∅ : Set S)}) = P :=
  Set.ext fun i ↦ ⟨fun h ↦ h.elim False.elim fun ⟨_, hx, heq⟩ ↦ heq ▸ hx,
    fun hi ↦ Or.inr ⟨⟨i, Set.notMem_empty i⟩, hi, rfl⟩⟩

lemma isIteratedCriticalSiphon_of_isCriticalSiphon {S R : Type*} [Fintype S] [DecidableEq S]
    (N : ReactionNetwork S R) {P : Set S} (hP : N.IsCriticalSiphon P) :
    N.IsIteratedCriticalSiphon P :=
  empty_union_image_preimage P ▸ ReactionNetwork.IsIteratedCriticalSiphon.step
    ReactionNetwork.IsIteratedCriticalSiphon.base (siphonSubnetwork_empty_isCriticalSiphon N hP)

lemma isIteratedSiphon_of_isSiphon {S R : Type*} (N : ReactionNetwork S R) {P : Set S}
    (hP : N.IsSiphon P) : N.IsIteratedSiphon P :=
  empty_union_image_preimage P ▸ ReactionNetwork.IsIteratedSiphon.step
    ReactionNetwork.IsIteratedSiphon.base (siphonSubnetwork_empty_isSiphon N hP)

/-- **Proposition 7 (`\ref{th.lasalle}` on $\mathscr{C}_{x_0}$ for $x_0 \gg 0$)**. -/
theorem proposition7_lasalle_posOrthant {S P R K : Type*} [Fintype S] [DecidableEq S] [Fintype P]
    [DecidableEq P] [Fintype R] [Fintype K] (N : ReactionNetwork S R)
    (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ) (Vtilde : (R → ℝ) → ℝ)
    (lam : (K ⊕ K) → S → P → ℝ) {R_rate : (S → ℝ) → R → ℝ}
    (hL : IsPWLRLyapunovOn N Part C Vtilde R_rate) (hR : IsAdmissibleKinetics N R_rate)
    (hIn : IsPositiveInflows N R_rate) (hC5 : SatisfiesC5 N Part C lam) {x₀ : S → ℝ}
    (hx₀ : x₀ ∈ posOrthant S) : SatisfiesLaSalleOn N (pwlrDot Part C N R_rate) R_rate x₀ := by
  rw [satisfiesLaSalleOn_def]; intro xtilde hx hker
  obtain ⟨P_face, hP_siph, hx_zero, hx_pos⟩ := siphon_persistence_along_isCRNSolution hR hIn hx
  exact lasalle_face_of_c5iOnFace N Part C Vtilde lam hL hR hP_siph (hC5 P_face (hP_siph.elim
    (· ▸ ReactionNetwork.IsIteratedCriticalSiphon.base) fun hS ↦
      isIteratedCriticalSiphon_of_isCriticalSiphon N (siphon_critical_of_mem_stoichClass_posOrthant
        hx₀ (hker 0 le_rfl).2 hS (hx_zero 0 le_rfl))))
    hx (fun t ht ↦ ⟨hx_zero t ht.le, hx_pos t ht⟩) hker

theorem proposition7_lasalle_cvx_posOrthant {S R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype K] (N : ReactionNetwork S R) (C : Matrix K R ℝ)
    (lam : (K ⊕ K) → S → (K ⊕ K) → ℝ) {R_rate : (S → ℝ) → R → ℝ}
    (hL : IsCvxPWLRLyapunovOn N C R_rate) (hR : IsAdmissibleKinetics N R_rate)
    (hIn : IsPositiveInflows N R_rate) (hC5 : SatisfiesCvxC5 N C lam) {x₀ : S → ℝ}
    (hx₀ : x₀ ∈ posOrthant S) : SatisfiesLaSalleOn N (cvxPwlrDot C N R_rate) R_rate x₀ := by
  rw [satisfiesLaSalleOn_def]; intro xtilde hx hker
  obtain ⟨P_face, hP_siph, hx_zero, hx_pos⟩ := siphon_persistence_along_isCRNSolution hR hIn hx
  exact lasalle_face_of_cvxC5PrimeiOnFace N C lam hL hR hP_siph (hC5 P_face (hP_siph.elim
    (· ▸ ReactionNetwork.IsIteratedCriticalSiphon.base) fun hS ↦
      isIteratedCriticalSiphon_of_isCriticalSiphon N (siphon_critical_of_mem_stoichClass_posOrthant
        hx₀ (hker 0 le_rfl).2 hS (hx_zero 0 le_rfl))))
    hx (fun t ht ↦ ⟨hx_zero t ht.le, hx_pos t ht⟩) hker

theorem proposition7_lasalle_posOrthant_massAction {S P R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype P] [DecidableEq P] [Fintype R] [Fintype K] (N : ReactionNetwork S R)
    (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ) (Vtilde : (R → ℝ) → ℝ)
    (lam : (K ⊕ K) → S → P → ℝ) {k : R → ℝ} (hk : k ∈ posOrthant R)
    (hL : IsPWLRLyapunovOn N Part C Vtilde (N.massActionKinetics k))
    (hC5 : SatisfiesC5 N Part C lam) {x₀ : S → ℝ} (hx₀ : x₀ ∈ posOrthant S) :
    SatisfiesLaSalleOn N (pwlrDot Part C N (N.massActionKinetics k))
      (N.massActionKinetics k) x₀ :=
  proposition7_lasalle_posOrthant N Part C Vtilde lam hL
    (isAdmissibleKinetics_massActionKinetics N hk) (isPositiveInflows_massActionKinetics N hk)
    hC5 hx₀

theorem proposition7_lasalle_allSiphons {S P R K : Type*} [Fintype S] [DecidableEq S] [Fintype P]
    [DecidableEq P] [Fintype R] [Fintype K] (N : ReactionNetwork S R)
    (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ) (Vtilde : (R → ℝ) → ℝ)
    (lam : (K ⊕ K) → S → P → ℝ) {R_rate : (S → ℝ) → R → ℝ}
    (hL : IsPWLRLyapunovOn N Part C Vtilde R_rate) (hR : IsAdmissibleKinetics N R_rate)
    (hIn : IsPositiveInflows N R_rate) (hC5 : SatisfiesC5AllSiphons N Part C lam) (x₀ : S → ℝ) :
    SatisfiesLaSalleOn N (pwlrDot Part C N R_rate) R_rate x₀ := by
  rw [satisfiesLaSalleOn_def]; intro xtilde hx hker
  obtain ⟨P_face, hP_siph, hx_zero, hx_pos⟩ := siphon_persistence_along_isCRNSolution hR hIn hx
  exact lasalle_face_of_c5iOnFace N Part C Vtilde lam hL hR hP_siph (hC5 P_face (hP_siph.elim
    (· ▸ ReactionNetwork.IsIteratedSiphon.base) (isIteratedSiphon_of_isSiphon N)))
    hx (fun t ht ↦ ⟨hx_zero t ht.le, hx_pos t ht⟩) hker

theorem proposition7_lasalle_cvx_allSiphons {S R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype K] (N : ReactionNetwork S R) (C : Matrix K R ℝ)
    (lam : (K ⊕ K) → S → (K ⊕ K) → ℝ) {R_rate : (S → ℝ) → R → ℝ}
    (hL : IsCvxPWLRLyapunovOn N C R_rate) (hR : IsAdmissibleKinetics N R_rate)
    (hIn : IsPositiveInflows N R_rate) (hC5 : SatisfiesCvxC5AllSiphons N C lam) (x₀ : S → ℝ) :
    SatisfiesLaSalleOn N (cvxPwlrDot C N R_rate) R_rate x₀ := by
  rw [satisfiesLaSalleOn_def]; intro xtilde hx hker
  obtain ⟨P_face, hP_siph, hx_zero, hx_pos⟩ := siphon_persistence_along_isCRNSolution hR hIn hx
  exact lasalle_face_of_cvxC5PrimeiOnFace N C lam hL hR hP_siph (hC5 P_face (hP_siph.elim
    (· ▸ ReactionNetwork.IsIteratedSiphon.base) (isIteratedSiphon_of_isSiphon N)))
    hx (fun t ht ↦ ⟨hx_zero t ht.le, hx_pos t ht⟩) hker

theorem proposition7_lasalle_noCriticalSiphons_interior {S P R K : Type*} [Fintype S]
    [DecidableEq S] [Fintype P] [DecidableEq P] [Fintype R] [Fintype K]
    (N : ReactionNetwork S R) (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ)
    (Vtilde : (R → ℝ) → ℝ) (lam : (K ⊕ K) → S → P → ℝ) {R_rate : (S → ℝ) → R → ℝ}
    (hL : IsPWLRLyapunovOn N Part C Vtilde R_rate) (hR : IsAdmissibleKinetics N R_rate)
    (hIn : IsPositiveInflows N R_rate) (hno : ∀ P_face : Set S, ¬ N.IsCriticalSiphon P_face)
    (hC5i : SatisfiesC5i N Part C lam) {x₀ : S → ℝ} (hx₀ : x₀ ∈ posOrthant S) :
    SatisfiesLaSalleOn N (pwlrDot Part C N R_rate) R_rate x₀ := by
  rw [satisfiesLaSalleOn_def]; intro xtilde hx hker
  obtain ⟨P_face, hP_siph, hx_zero, hx_pos⟩ := siphon_persistence_along_isCRNSolution hR hIn hx
  have hP0 : P_face = ∅ := hP_siph.elim id fun hS ↦
    absurd (siphon_critical_of_mem_stoichClass_posOrthant hx₀ (hker 0 le_rfl).2 hS
      (hx_zero 0 le_rfl)) (hno P_face)
  exact theorem_lasalle_interior_c5i N Part C Vtilde lam hL hR hC5i hx
    (fun t ht i ↦ hx_pos t ht i (hP0 ▸ Set.notMem_empty i)) hker

end Papers.arxiv_1407_0662
