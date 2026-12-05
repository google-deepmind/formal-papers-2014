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

public import Papers.arxiv_1407_0662.PartitionCones
public import PaperLib.LinearAlgebra.Matrix.PZeroMatrix
public import PaperLib.Optimization.IntegerProgramming.Basic

/-!
# Sections IV & V.A: Necessary Conditions and Fixed-Partition LP for PWLR Lyapunov Functions

Formalizes Sections IV.A--B (`Theorem \ref{th.p0}`, sign regions $\mathcal{S}_k$, diagonal
constraint matrices $B_k$, `Theorem \ref{th.necessary}`, `Corollary \ref{cor.criticalSiphon}`)
and Section V.A (`FixedPartitionLP`, `Theorem \ref{th.fixedH}`, both the convex equivalence and
the sharp cone-positive-definite repair, plus the Erratum 1 counterexample) of M. A. Al-Radhawi
and D. Angeli (`arXiv:1407.0662v2`).
-/

public section

namespace Papers.arxiv_1407_0662

open Filter Matrix Set Topology

/-! ## 1. Internal Helpers and Checking-Condition Extraction / Synthesis -/

private lemma realSign_mul_abs (a : ℝ) : realSign a * |a| = a := by
  rcases lt_trichotomy 0 a with h | rfl | h
  exacts [by rw [realSign_of_pos h, abs_of_pos h, one_mul], by simp,
    by rw [realSign_of_neg h, abs_of_neg h]; ring]
lemma isSignVector_ne_zero {P : Type*} {σ : P → ℝ} (hσ : IsSignVector σ) (i : P) :
    σ i ≠ 0 := by rcases (isSignVector_def σ).mp hσ i with h | h <;> norm_num [h]
lemma isSignVector_mul_self {P : Type*} {σ : P → ℝ} (hσ : IsSignVector σ) (i : P) :
    σ i * σ i = 1 := by rcases (isSignVector_def σ).mp hσ i with h | h <;> norm_num [h]
private lemma neg_sign_eq_realSign_of_mul_nonpos {s c : ℝ} (hs : s = 1 ∨ s = -1) (hc : c ≠ 0)
    (hmul : realSign c * s ≤ 0) : -s = realSign c := by
  rcases hs with rfl | rfl <;> rcases lt_or_gt_of_ne hc with h | h
  exacts [(realSign_of_neg h).symm, by rw [realSign_of_pos h] at hmul; linarith,
    by rw [realSign_of_neg h] at hmul; linarith, by rw [realSign_of_pos h, neg_neg]]
lemma hasConsistentReactantSigns_neg {S R : Type*} {N : ReactionNetwork S R} {c : R → ℝ}
    (h : HasConsistentReactantSigns N c) : HasConsistentReactantSigns N (-c) :=
  (hasConsistentReactantSigns_def N (-c)).mpr fun i hi j₁ hj₁ j₂ hj₂ ↦ by
    simp only [mem_activeReactantSpecies_iff, mem_activeReactantReactions_iff, Pi.neg_apply,
      neg_ne_zero] at hi hj₁ hj₂
    simpa [Pi.neg_apply, realSign_neg] using (hasConsistentReactantSigns_def N c).mp h i
      (mem_activeReactantSpecies_iff.mpr hi) j₁ (mem_activeReactantReactions_iff.mpr hj₁)
      j₂ (mem_activeReactantReactions_iff.mpr hj₂)
private lemma hasConsistentReactantSigns_fullCoeff {S R K : Type*} {N : ReactionNetwork S R}
    {C : Matrix K R ℝ} (h : ∀ k : K, HasConsistentReactantSigns N (C k)) :
    ∀ q : K ⊕ K, HasConsistentReactantSigns N (fullCoeff C q)
  | Sum.inl k => by simpa using h k
  | Sum.inr k => by simpa using hasConsistentReactantSigns_neg (h k)
private lemma dotProduct_self_pos {R : Type*} [Fintype R] {v : R → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v :=
  let ⟨j, hj⟩ := Classical.not_forall.mp fun h ↦ hv (funext h)
  (mul_self_pos.mpr hj).trans_le (Finset.single_le_sum (fun _ _ ↦ mul_self_nonneg _)
    (Finset.mem_univ j))
private lemma exists_pos_add_smul_mem_open {R : Type*} {U : Set (R → ℝ)} (hU : IsOpen U)
    {x : R → ℝ} (hx : x ∈ U) (v : R → ℝ) : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x + t • v ∈ U := by
  have hc : Continuous fun t : ℝ ↦ x + t • v :=
    continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp (hc.isOpen_preimage U hU) 0 (by simpa using hx)
  have ht : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ) (by norm_num)
  exact ⟨_, ht, (min_le_right _ _).trans_lt (by norm_num), hsub <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)⟩
private lemma exists_mem_open_forall_dotProduct_ne {R ι : Type*} [Fintype R] {U : Set (R → ℝ)}
    (hU : IsOpen U) (hU_ne : U.Nonempty) (s : Finset ι) (v : ι → R → ℝ) (c : ι → ℝ)
    (hv : ∀ m ∈ s, v m ≠ 0) : ∃ y ∈ U, ∀ m ∈ s, v m ⬝ᵥ y ≠ c m := by
  classical induction s using Finset.induction with
  | empty => exact ⟨hU_ne.some, hU_ne.some_mem, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨y₀, hy₀, hs⟩ := ih fun m hm ↦ hv m (Finset.mem_insert_of_mem hm)
    by_cases hya : v a ⬝ᵥ y₀ ≠ c a
    · exact ⟨y₀, hy₀, fun m hm ↦ (Finset.mem_insert.mp hm).elim (· ▸ hya) (hs m)⟩
    · obtain ⟨t, ht, -, hyW⟩ := exists_pos_add_smul_mem_open (hU.inter (isOpen_biInter_finset
        fun m _ ↦ isOpen_ne_fun (continuous_const.dotProduct continuous_id) continuous_const))
        ⟨hy₀, Set.mem_iInter₂.mpr hs⟩ (v a)
      refine ⟨y₀ + t • v a, hyW.1, fun m hm ↦ (Finset.mem_insert.mp hm).elim (fun h ↦ ?_)
        (Set.mem_iInter₂.mp hyW.2 m)⟩
      subst h; rw [dotProduct_add, dotProduct_smul, smul_eq_mul, not_not.mp hya]
      linarith [mul_pos ht (dotProduct_self_pos (hv m (Finset.mem_insert_self m s)))]
private lemma shift_mem_posOrthant {R : Type*} [Finite R] (r : R → ℝ) {v : R → ℝ}
    (hv : v ∈ posOrthant R) : ∃ t : ℝ, 0 < t ∧ r + t • v ∈ posOrthant R := by
  let _ := Fintype.ofFinite R; let f : R → ℝ := fun j ↦ max (-r j / v j) 0
  have hsum : 0 ≤ ∑ j : R, f j := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  refine ⟨1 + ∑ j : R, f j, by linarith, fun j ↦ ?_⟩
  have hle := Finset.single_le_sum (f := f) (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ j)
  have hmul : -r j < (1 + ∑ x, f x) * v j :=
    (div_lt_iff₀ (hv j)).mp (by linarith [le_max_left (-r j / v j) 0])
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
private lemma realize_rate_posOrthant {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    (N : ReactionNetwork S R) {r : R → ℝ} (hr : r ∈ posOrthant R) :
    ∃ (R_rate : (S → ℝ) → (R → ℝ)) (x : S → ℝ),
      IsAdmissibleKinetics N R_rate ∧ x ∈ posOrthant S ∧ R_rate x = r :=
  let ⟨R₁, x₁, hAdm, hx, hRx, _⟩ := exists_admissibleKinetics_with_rate_and_jacobian
    (D := Matrix.of fun j i ↦ if 0 < N.alpha i j then 1 else 0) N hr
    (fun i j h ↦ by simp [h]) (fun i j h ↦ by simp [h])
  ⟨R₁, x₁, hAdm, hx, hRx⟩
lemma mem_cone_of_compatible_mulVec_zero {S P R K : Type*} [Fintype R]
    {N : ReactionNetwork S R} {Part : OrderedConicPartition P R K}
    (hCompat : Part.IsCompatibleWith N) {v : R → ℝ} (hΓv : N.stoichMatrix *ᵥ v = 0)
    (q : K ⊕ K) : v ∈ Part.cone q :=
  Part.mem_cone_iff.mpr fun p ↦ by simp [(((Part.isCompatibleWith_def N).mp hCompat) v).mpr hΓv]
private lemma add_smul_mem_cone_of_mulVec_zero {P R K : Type*} [Fintype R]
    {Part : OrderedConicPartition P R K} {q : K ⊕ K} {r v : R → ℝ} (hr : r ∈ Part.cone q)
    (hHv : Part.H *ᵥ v = 0) (t : ℝ) : r + t • v ∈ Part.cone q := Part.mem_cone_iff.mpr fun p ↦ by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, hHv, smul_zero, add_zero]
  exact Part.mem_cone_iff.mp hr p
lemma farkas_nonpos_cone {M R : Type*} [Fintype M] [Fintype R] (v : M → R → ℝ)
    (c : R → ℝ) (hc : ∀ r : R → ℝ, (∀ m : M, 0 ≤ v m ⬝ᵥ r) → c ⬝ᵥ r ≤ 0) :
    ∃ lam : M → ℝ, (∀ m, 0 ≤ lam m) ∧ -c = ∑ m : M, lam m • v m := by
  obtain ⟨lam, hlam, hAt⟩ := ((Matrix.of fun m ↦ -v m).farkas_homogeneous c).mpr fun r hAr ↦
    hc r fun m ↦ by have hm : (-v m) ⬝ᵥ r ≤ 0 := hAr m; rw [neg_dotProduct] at hm; linarith
  refine ⟨lam, hlam, funext fun j ↦ ?_⟩; have hAt_j := congrFun hAt j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, Pi.neg_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hAt_j ⊢
  rw [show ∑ m : M, (-v m j) * lam m = -(∑ m : M, lam m * v m j) from by
    simp [← Finset.sum_neg_distrib, mul_comm]] at hAt_j; linarith
private lemma fullCoeff_dotProduct_nonneg_of_c1 {P R K : Type*} [Fintype P] [Fintype R]
    {Part : OrderedConicPartition P R K} {C : Matrix K R ℝ} (hC1 : SatisfiesC1 Part C)
    {q : K ⊕ K} {r : R → ℝ} (hr : r ∈ Part.cone q) : 0 ≤ fullCoeff C q ⬝ᵥ r := by
  have hinl : ∀ (k : K) {y : R → ℝ}, y ∈ Part.cone (.inl k) → 0 ≤ C k ⬝ᵥ y := fun k {y} hy ↦ by
    obtain ⟨ξ, hξ, hCk⟩ := (satisfiesC1_iff_sum Part C).mp hC1 k; rw [hCk, sum_dotProduct]
    exact Finset.sum_nonneg fun p _ ↦ by
      rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      exact mul_nonneg (((isSemipositive_def ξ).mp hξ).1 p) (Part.mem_cone_iff.mp hy p)
  cases q with
  | inl k => rw [fullCoeff_inl]; exact hinl k hr
  | inr k => rw [fullCoeff_inr, neg_dotProduct, ← dotProduct_neg]
             exact hinl k (by simpa using (Part.cone_swap (.inl k)).subset hr)
lemma fullCoeff_dotProduct_eq_zero_iff_of_conePosDef {S P R K : Type*} [Fintype R]
    {N : ReactionNetwork S R} {Part : OrderedConicPartition P R K} {C : Matrix K R ℝ}
    (hPosDef : SatisfiesConePosDef N Part C) {q : K ⊕ K} {r : R → ℝ} (hr : r ∈ Part.cone q) :
    fullCoeff C q ⬝ᵥ r = 0 ↔ N.stoichMatrix *ᵥ r = 0 := by
  cases q with
  | inl k => rw [fullCoeff_inl]; exact (satisfiesConePosDef_def N Part C).mp hPosDef k r hr
  | inr k => rw [fullCoeff_inr, neg_dotProduct, neg_eq_zero, ← neg_eq_zero (a := C k ⬝ᵥ r),
      ← dotProduct_neg, (satisfiesConePosDef_def N Part C).mp hPosDef k (-r)
        (by simpa using (Part.cone_swap (.inl k)).subset hr), Matrix.mulVec_neg, neg_eq_zero]
private lemma isPWLR_ker_witness {S P R K : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    [Fintype K] {N : ReactionNetwork S R} {Part : OrderedConicPartition P R K}
    {C : Matrix K R ℝ} {Vtilde : (R → ℝ) → ℝ} (hFam : IsPWLRLyapunovForFamily N Part C Vtilde) :
    ∃ v ∈ posOrthant R, Part.H *ᵥ v = 0 ∧ N.stoichMatrix *ᵥ v = 0 ∧ ∀ k : K, C k ⬝ᵥ v = 0 := by
  obtain ⟨hCompat, hPWL, hLyap⟩ := (isPWLRLyapunovForFamily_def N Part C Vtilde).mp hFam
  obtain ⟨v, hv_pos, hHv⟩ := ((isValidPartitionMatrix_def Part.H).mp Part.valid_H).2.2
  have hΓv : N.stoichMatrix *ᵥ v = 0 := (((Part.isCompatibleWith_def N).mp hCompat) v).mp hHv
  obtain ⟨R₀, x₀, hAdm₀, hx₀, hRx₀⟩ := realize_rate_posOrthant N hv_pos
  have hVv : Vtilde v = 0 := by
    simpa [hRx₀, hΓv] using (hLyap R₀ hAdm₀).posDef x₀ (posOrthant_subset_nonnegOrthant S hx₀)
  refine ⟨v, hv_pos, hHv, hΓv, fun k ↦ ?_⟩
  simpa [fullCoeff_inl, hVv] using (((isContinuousPWL_def Part C Vtilde).mp hPWL).2 (.inl k)
    v (mem_cone_of_compatible_mulVec_zero hCompat hΓv (.inl k))).symm
lemma satisfiesConePosDef_of_isPWLR {S P R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype K] {N : ReactionNetwork S R} {Part : OrderedConicPartition P R K}
    {C : Matrix K R ℝ} {Vtilde : (R → ℝ) → ℝ}
    (hFam : IsPWLRLyapunovForFamily N Part C Vtilde) : SatisfiesConePosDef N Part C := by
  obtain ⟨_, hPWL, hLyap⟩ := (isPWLRLyapunovForFamily_def N Part C Vtilde).mp hFam
  obtain ⟨v, hv_pos, hHv, hΓv, hCv⟩ := isPWLR_ker_witness hFam
  rw [satisfiesConePosDef_def]; intro k r hr; obtain ⟨t, -, hr'⟩ := shift_mem_posOrthant r hv_pos
  obtain ⟨R₁, x₁, hAdm₁, hx₁, hRx₁⟩ := realize_rate_posOrthant N hr'
  have hVk := ((isContinuousPWL_def Part C Vtilde).mp hPWL).2 (.inl k) _
    (add_smul_mem_cone_of_mulVec_zero hr hHv t)
  rw [fullCoeff_inl, dotProduct_add, dotProduct_smul, hCv k, smul_zero, add_zero] at hVk
  simpa [hRx₁, hVk, Matrix.mulVec_add, Matrix.mulVec_smul, hΓv] using
    (hLyap R₁ hAdm₁).posDef x₁ (posOrthant_subset_nonnegOrthant S hx₁)
lemma satisfiesC1_of_isPWLR {S P R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype P] [Fintype K] {N : ReactionNetwork S R}
    {Part : OrderedConicPartition P R K} {C : Matrix K R ℝ} {Vtilde : (R → ℝ) → ℝ}
    (hFam : IsPWLRLyapunovForFamily N Part C Vtilde) : SatisfiesC1 Part C := by
  classical let _ := Classical.decEq R; have hPosDef := satisfiesConePosDef_of_isPWLR hFam
  obtain ⟨hCompat, hPWL, hLyap⟩ := (isPWLRLyapunovForFamily_def N Part C Vtilde).mp hFam
  obtain ⟨v, hv_pos, hHv, -, hCv⟩ := isPWLR_ker_witness hFam
  have hCk_nn : ∀ (k : K) {r : R → ℝ},
      r ∈ Part.cone (.inl k) → (∀ j, 0 ≤ r j) → 0 ≤ C k ⬝ᵥ r := fun k {r} hr hr_nn ↦ by
    obtain ⟨rS, hrS_i, hrS_p⟩ := Part.interior_cone_inter_posOrthant_nonempty (.inl k)
    have hstep : ∀ ε : ℝ, 0 < ε → 0 ≤ C k ⬝ᵥ (r + ε • rS) := fun ε hε ↦ by
      obtain ⟨R₁, x₁, hAdm₁, hx₁, hRx₁⟩ := realize_rate_posOrthant N (r := r + ε • rS)
        fun j ↦ add_pos_of_nonneg_of_pos (hr_nn j) (mul_pos hε (hrS_p j))
      have hnn := (hLyap R₁ hAdm₁).nonneg x₁ (posOrthant_subset_nonnegOrthant S hx₁)
      have hVk := ((isContinuousPWL_def Part C Vtilde).mp hPWL).2 (.inl k) (r + ε • rS)
        (Part.mem_cone_iff.mpr fun p ↦ by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          nlinarith [Part.mem_cone_iff.mp hr p, Part.mem_cone_iff.mp (interior_subset hrS_i) p])
      rw [fullCoeff_inl] at hVk; rwa [hRx₁, hVk] at hnn
    by_contra hlt; replace hlt : C k ⬝ᵥ r < 0 := not_le.mp hlt
    by_cases hs : 0 < C k ⬝ᵥ rS
    · have hbad := hstep (-(C k ⬝ᵥ r) / (2 * C k ⬝ᵥ rS))
        (div_pos (neg_pos.mpr hlt) (mul_pos two_pos hs))
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, div_mul_eq_mul_div,
        show -(C k ⬝ᵥ r) * (C k ⬝ᵥ rS) / (2 * C k ⬝ᵥ rS) = -(C k ⬝ᵥ r) / 2 by
          field_simp [hs.ne']] at hbad; linarith
    · have hbad := hstep 1 one_pos; rw [dotProduct_add, one_smul] at hbad; linarith
  rw [satisfiesC1_iff_sum]; intro k
  let rays : P ⊕ R → R → ℝ :=
    Sum.elim (fun p ↦ Part.signOf (.inl k) p • Part.H p) (fun j ↦ Pi.single j 1)
  obtain ⟨u, hu_nn, hAu⟩ := farkas_nonpos_cone rays (-C k) fun r hr ↦ by
    rw [neg_dotProduct, neg_nonpos]; exact hCk_nn k (Part.mem_cone_iff.mpr fun p ↦ by
      have hp := hr (.inl p); dsimp [rays] at hp; rwa [smul_dotProduct, smul_eq_mul] at hp)
      fun j ↦ by simpa [rays, dotProduct_comm, dotProduct_single] using hr (.inr j)
  let ξ : P → ℝ := fun p ↦ u (.inl p); let e : R → ℝ := fun j ↦ u (.inr j)
  have hCk_eq : C k = (∑ p : P, ξ p • (Part.signOf (.inl k) p • Part.H p)) + e := by
    rw [neg_neg] at hAu; rw [hAu, Fintype.sum_sum_type]; congr 1; ext j
    simp [rays, e, Finset.sum_apply, Pi.single_apply]
  have hev : e ⬝ᵥ v = 0 := by
    have hdot := congrArg (· ⬝ᵥ v) hCk_eq
    simp [hCv k, add_dotProduct, sum_dotProduct, smul_dotProduct,
      show ∀ p, Part.H p ⬝ᵥ v = 0 from congrFun hHv] at hdot; exact hdot.symm
  have he0 : e = 0 := funext fun j ↦ le_antisymm (nonpos_of_mul_nonpos_left (by
    change ∑ j' : R, e j' * v j' = 0 at hev
    linarith [Finset.single_le_sum (fun j' _ ↦ mul_nonneg (hu_nn (.inr j')) (hv_pos j').le)
      (Finset.mem_univ j)]) (hv_pos j)) (hu_nn (.inr j))
  rw [he0, add_zero] at hCk_eq
  refine ⟨ξ, (isSemipositive_def ξ).mpr ⟨fun p ↦ hu_nn (.inl p), ?_⟩, hCk_eq⟩
  by_contra hno; push Not at hno
  have hCk0 : C k = 0 := by
    rw [hCk_eq, show ξ = 0 from funext fun p ↦ le_antisymm (hno p) (hu_nn (.inl p))]; simp
  obtain ⟨r₀, hr₀⟩ := Part.interior_cone_nonempty (.inl k)
  have hHr₀ : Part.H *ᵥ r₀ = 0 := (((Part.isCompatibleWith_def N).mp hCompat) r₀).mpr
    (((satisfiesConePosDef_def N Part C).mp hPosDef k r₀ (interior_subset hr₀)).mp
      (by simp [hCk0]))
  obtain ⟨p₀⟩ := ((isValidPartitionMatrix_def Part.H).mp Part.valid_H).1
  have hp₀ := Part.mem_interior_cone_iff.mp hr₀ p₀; simp [hHr₀] at hp₀
private lemma termwise_nonpos_on_cone {S P R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype K] {N : ReactionNetwork S R} {Part : OrderedConicPartition P R K}
    {C : Matrix K R ℝ} {Vtilde : (R → ℝ) → ℝ} (hFam : IsPWLRLyapunovForFamily N Part C Vtilde)
    (q : K ⊕ K) {r : R → ℝ} (hr : r ∈ Part.cone q) {i₀ : S} {j₀ : R} (hal : 0 < N.alpha i₀ j₀) :
    fullCoeff C q j₀ * (N.stoichMatrix *ᵥ r) i₀ ≤ 0 := by
  classical let _ := Classical.decEq R
  obtain ⟨-, -, hLyap⟩ := (isPWLRLyapunovForFamily_def N Part C Vtilde).mp hFam
  obtain ⟨v, hv_pos, hHv, hΓv, -⟩ := isPWLR_ker_witness hFam
  by_contra hgt; replace hgt : 0 < fullCoeff C q j₀ * (N.stoichMatrix *ᵥ r) i₀ := not_le.mp hgt
  obtain ⟨t, -, hr'⟩ := shift_mem_posOrthant r hv_pos; set d : S → ℝ := N.stoichMatrix *ᵥ r
  let rest : ℝ := ∑ p ∈ (Finset.univ : Finset (R × S)).erase (j₀, i₀),
    if 0 < N.alpha p.2 p.1 then fullCoeff C q p.1 * d p.2 else 0
  let M : ℝ := 1 + max (-rest) 0 / (fullCoeff C q j₀ * d i₀)
  have hM_pos : 0 < M := by linarith [div_nonneg (le_max_right (-rest) 0) hgt.le]
  let D : Matrix R S ℝ := Matrix.of fun j i ↦
    if 0 < N.alpha i j then (if (j, i) = (j₀, i₀) then M else 1) else 0
  obtain ⟨R_rate, xStar, hAdm, hxStar, hRx, hJac⟩ :=
    exists_admissibleKinetics_with_rate_and_jacobian (D := D) N hr'
      (fun i j h ↦ by dsimp [D]; simp only [h, ↓reduceIte]; split_ifs; exacts [hM_pos, one_pos])
      (fun i j h0 ↦ by simp [D, h0])
  have hle0 : fullCoeff C q ⬝ᵥ rateTimeDeriv N R_rate xStar ≤ 0 :=
    (le_pwlrDot_of_mem Part C N R_rate xStar
      (hRx ▸ add_smul_mem_cone_of_mulVec_zero hr hHv t)).trans
      ((hLyap R_rate hAdm).nonincreasing xStar (posOrthant_subset_nonnegOrthant S hxStar))
  have hexp : fullCoeff C q ⬝ᵥ rateTimeDeriv N R_rate xStar =
      M * (fullCoeff C q j₀ * d i₀) + rest := by
    rw [rateTimeDeriv_def, ReactionNetwork.drift_def, hRx, show N.stoichMatrix *ᵥ (r + t • v) = d
      by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hΓv, smul_zero, add_zero], hJac,
      show fullCoeff C q ⬝ᵥ (D *ᵥ d) = ∑ p : R × S, fullCoeff C q p.1 * (D p.1 p.2 * d p.2) by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [← Fintype.sum_prod_type'],
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (j₀, i₀))]
    refine congrArg₂ (· + ·) (by simp [D, hal]; ring) (Finset.sum_congr rfl fun p hp ↦ ?_)
    have hne : (p.1, p.2) ≠ (j₀, i₀) := by simpa using Finset.ne_of_mem_erase hp
    simp only [D, Matrix.of_apply, hne, ↓reduceIte]; split_ifs <;> ring
  have hM_mul : M * (fullCoeff C q j₀ * d i₀) = fullCoeff C q j₀ * d i₀ + max (-rest) 0 := by
    dsimp [M]; rw [add_mul, one_mul, div_mul_cancel₀ _ hgt.ne']
  linarith [le_max_left (-rest) 0]
lemma stoichMatrix_neg_of_alpha {S R : Type*} {N : ReactionNetwork S R}
    (hAG1 : N.NoAutocatalysis) {i : S} {j : R} (hij : 0 < N.alpha i j) :
    N.stoichMatrix i j < 0 := by
  have hb0 := (Nat.mul_eq_zero.mp (N.noAutocatalysis_def.mp hAG1 i j)).resolve_left hij.ne'
  rw [ReactionNetwork.stoichMatrix_apply, hb0, Nat.cast_zero, zero_sub]
  exact neg_neg_of_pos (Nat.cast_pos.mpr hij)
lemma satisfiesC4_of_isPWLR {S P R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype P] [DecidableEq P] [Fintype K] {N : ReactionNetwork S R}
    (hAG1 : N.NoAutocatalysis) {Part : OrderedConicPartition P R K} {C : Matrix K R ℝ}
    {Vtilde : (R → ℝ) → ℝ} (hFam : IsPWLRLyapunovForFamily N Part C Vtilde) :
    SatisfiesC4 N Part C := by
  classical let _ := Classical.decEq R
  have hcons : ∀ k : K, HasConsistentReactantSigns N (C k) := fun k ↦
    (hasConsistentReactantSigns_def N (C k)).mpr fun i _ j₁ hj₁ j₂ hj₂ ↦ by
      rw [mem_activeReactantReactions_iff] at hj₁ hj₂; by_contra hneg
      have hprod_neg : C k j₁ * C k j₂ < 0 := by
        rw [← realSign_mul_abs (C k j₁), ← realSign_mul_abs (C k j₂), mul_mul_mul_comm]
        exact mul_neg_of_neg_of_pos (not_le.mp hneg)
          (mul_pos (abs_pos.mpr hj₁.1) (abs_pos.mpr hj₂.1))
      obtain ⟨r₀, hr₀⟩ := Part.interior_cone_nonempty (.inl k)
      obtain ⟨t, ht, -, hr₁⟩ := exists_pos_add_smul_mem_open isOpen_interior hr₀ (Pi.single j₁ 1)
      have hvanish : ∀ r ∈ Part.cone (.inl k), (N.stoichMatrix *ᵥ r) i = 0 := fun r hr ↦ by
        by_contra hd_ne
        have ht₁ := termwise_nonpos_on_cone hFam (.inl k) hr hj₁.2
        have ht₂ := termwise_nonpos_on_cone hFam (.inl k) hr hj₂.2; rw [fullCoeff_inl] at ht₁ ht₂
        nlinarith [mul_nonneg_of_nonpos_of_nonpos ht₁ ht₂,
          mul_neg_of_neg_of_pos hprod_neg (mul_self_pos.mpr hd_ne)]
      have h0 := hvanish r₀ (interior_subset hr₀); have h1 := hvanish _ (interior_subset hr₁)
      have hexp : (N.stoichMatrix *ᵥ (r₀ + t • Pi.single j₁ (1 : ℝ))) i =
          (N.stoichMatrix *ᵥ r₀) i + t * N.stoichMatrix i j₁ := by simp [Matrix.mulVec]
      exact (stoichMatrix_neg_of_alpha hAG1 hj₁.2).ne
        ((mul_eq_zero.mp (by linarith : t * N.stoichMatrix i j₁ = 0)).resolve_left ht.ne')
  refine (satisfiesC4_iff_unrestricted N Part C).mpr ⟨hcons, fun q i hi ↦ ?_⟩
  obtain ⟨j, hj_ne, hj_pos⟩ := mem_activeReactantSpecies_iff.mp hi
  simpa [neg_smul] using farkas_nonpos_cone (fun p ↦ Part.signOf q p • Part.H p)
    (commonReactantSign N (fullCoeff C q) i • N.stoichMatrix i) fun r hr ↦ by
      have hterm := termwise_nonpos_on_cone hFam q (Part.mem_cone_iff.mpr fun p ↦ by
        have hp := hr p; rwa [smul_dotProduct, smul_eq_mul] at hp) hj_pos
      rw [show fullCoeff C q j = |fullCoeff C q j| * commonReactantSign N (fullCoeff C q) i by
        rw [commonReactantSign_eq_realSign (hasConsistentReactantSigns_fullCoeff hcons q)
          (mem_activeReactantReactions_iff.mpr ⟨hj_ne, hj_pos⟩), mul_comm, realSign_mul_abs],
        mul_assoc] at hterm
      have hsign := nonpos_of_mul_nonpos_right hterm (abs_pos.mpr hj_ne)
      rw [smul_dotProduct, smul_eq_mul]; exact hsign
private lemma mem_cone_inter_of_switchedRow {P R K : Type*} [Fintype P] [DecidableEq P]
    [Fintype R] (Part : OrderedConicPartition P R K) {q j : K ⊕ K} (hj : j ∈ neighborSet Part q)
    {z : R → ℝ} (hzs : (Part.H *ᵥ z) (switchedRow Part q j) = 0)
    (hzo : ∀ i : P, ¬ RowProportional Part.H i (switchedRow Part q j) →
      0 < Part.signOf q i * (Part.H *ᵥ z) i) : z ∈ Part.cone q ∩ Part.cone j := by
  have hz : ∀ i : P, RowProportional Part.H i (switchedRow Part q j) → (Part.H *ᵥ z) i = 0 :=
    fun i hp ↦ let ⟨c, hc, hrow⟩ := (rowProportional_def Part.H i _).mp hp
      (mul_eq_zero.mp (by change c * (Part.H i ⬝ᵥ z) = 0
                          rw [← smul_eq_mul, ← smul_dotProduct, ← hrow]; exact hzs)).resolve_left hc
  refine ⟨Part.mem_cone_iff.mpr fun i ↦ ?_, Part.mem_cone_iff.mpr fun i ↦ ?_⟩ <;>
    by_cases hp : RowProportional Part.H i (switchedRow Part q j)
  · rw [hz i hp, mul_zero]
  · exact (hzo i hp).le
  · rw [hz i hp, mul_zero]
  · rw [signOf_eq_of_not_rowProportional hj hp]; exact (hzo i hp).le
lemma boundary_facet_witness {P R K : Type*} [Fintype P] [DecidableEq P] [Fintype R]
    (Part : OrderedConicPartition P R K) {q j : K ⊕ K} (hj : j ∈ neighborSet Part q) :
    ∃ (r₀ rj : R → ℝ) (α : ℝ), r₀ ∈ interior (Part.cone q) ∧ rj ∈ interior (Part.cone j) ∧
      0 < α ∧ α < 1 ∧ let y := (1 - α) • r₀ + α • rj; (Part.H *ᵥ y) (switchedRow Part q j) = 0 ∧
      (∀ i : P, ¬ RowProportional Part.H i (switchedRow Part q j) →
        0 < Part.signOf q i * (Part.H *ᵥ y) i) ∧ y ∈ Part.cone q ∩ Part.cone j := by
  obtain ⟨r₀, hr₀⟩ := Part.interior_cone_nonempty q
  obtain ⟨rj, hrj⟩ := Part.interior_cone_nonempty j
  have h0 := Part.mem_interior_cone_iff.mp hr₀; have hj_pos := Part.mem_interior_cone_iff.mp hrj
  let s : P := switchedRow Part q j; let a : ℝ := Part.signOf q s * (Part.H *ᵥ r₀) s
  let b : ℝ := -(Part.signOf q s * (Part.H *ᵥ rj) s)
  have hb : 0 < b := by
    have hsj := hj_pos s; rw [signOf_switchedRow_eq_neg hj, neg_mul] at hsj; dsimp [b]; linarith
  have hab : 0 < a + b := add_pos (h0 s) hb; let α : ℝ := a / (a + b)
  let y : R → ℝ := (1 - α) • r₀ + α • rj
  have hys : (Part.H *ᵥ y) s = 0 := by
    have hsum : (1 - α) * a + α * (-b) = 0 := by
      dsimp [α]; rw [sub_mul, one_mul,
        show a - a / (a + b) * a + a / (a + b) * -b = a - a * (a + b) / (a + b) by ring,
        mul_div_cancel_right₀ a hab.ne', sub_self]
    have hmul0 : Part.signOf q s * (Part.H *ᵥ y) s = 0 := by
      dsimp [y]; rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; dsimp [a, b] at hsum; linarith
    exact (mul_eq_zero.mp hmul0).resolve_left
      (isSignVector_ne_zero (Part.isSignVector_signOf q) s)
  have hy_other : ∀ i : P, ¬ RowProportional Part.H i s → 0 < Part.signOf q i * (Part.H *ᵥ y) i :=
    fun i hnot ↦ by
      have hrj_i := hj_pos i; rw [signOf_eq_of_not_rowProportional hj hnot] at hrj_i
      dsimp [y]; rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        show Part.signOf q i * ((1 - α) * (Part.H *ᵥ r₀) i + α * (Part.H *ᵥ rj) i) =
          (1 - α) * (Part.signOf q i * (Part.H *ᵥ r₀) i) +
          α * (Part.signOf q i * (Part.H *ᵥ rj) i) by ring]
      exact add_pos (mul_pos (sub_pos.mpr ((div_lt_one hab).mpr (by linarith))) (h0 i))
        (mul_pos (div_pos (h0 s) hab) hrj_i)
  exact ⟨r₀, rj, α, hr₀, hrj, div_pos (h0 s) hab, (div_lt_one hab).mpr (by linarith), hys,
    hy_other, mem_cone_inter_of_switchedRow Part hj hys hy_other⟩
lemma satisfiesC3_of_isPWLR {P R K : Type*} [Fintype P] [DecidableEq P] [Fintype R]
    {Part : OrderedConicPartition P R K} {C : Matrix K R ℝ} {Vtilde : (R → ℝ) → ℝ}
    (hPWL : IsContinuousPWL Part C Vtilde) : SatisfiesC3 Part C := by
  classical let _ := Classical.decEq R; have hV := ((isContinuousPWL_def Part C Vtilde).mp hPWL).2
  rw [satisfiesC3_def]; intro q j hj; let s : P := switchedRow Part q j
  obtain ⟨r₀, rj, α, -, -, -, -, hys, hy_other, hy_mem⟩ := boundary_facet_witness Part hj
  let y : R → ℝ := (1 - α) • r₀ + α • rj
  suffices horth : ∀ r : R → ℝ, Part.H s ⬝ᵥ r = 0 → (fullCoeff C q - fullCoeff C j) ⬝ᵥ r = 0 by
    by_cases hw : Part.H s = 0
    · exact ⟨0, funext fun k ↦ by
        simpa [dotProduct_single] using horth (Pi.single k 1) (by simp [hw])⟩
    · have hww : 0 < Part.H s ⬝ᵥ Part.H s := dotProduct_self_pos hw
      let η : ℝ := (Part.H s ⬝ᵥ (fullCoeff C q - fullCoeff C j)) / (Part.H s ⬝ᵥ Part.H s)
      let u : R → ℝ := (fullCoeff C q - fullCoeff C j) - η • Part.H s
      have hwu : Part.H s ⬝ᵥ u = 0 := by
        simp [u, η, dotProduct_sub, dotProduct_smul, div_mul_cancel₀ _ hww.ne']
      have huu : u ⬝ᵥ u = 0 := by
        have h := horth u hwu
        simp only [u, sub_dotProduct, smul_dotProduct, smul_eq_mul, hwu, mul_zero,
          sub_zero] at h ⊢; exact h
      exact ⟨η, sub_eq_zero.mp (by_contra fun hne ↦ by linarith [dotProduct_self_pos hne])⟩
  intro r hr
  have hdot_y : (fullCoeff C q - fullCoeff C j) ⬝ᵥ y = 0 := by
    rw [sub_dotProduct, ← hV q y hy_mem.1, ← hV j y hy_mem.2, sub_self]
  let _ : DecidablePred (fun i : P ↦ ¬ RowProportional Part.H i s) := Classical.decPred _
  let bad := Finset.univ.filter fun i : P ↦ ¬ RowProportional Part.H i s
  let f : P → ℝ := fun i ↦
    |Part.signOf q i * (Part.H *ᵥ r) i| / (Part.signOf q i * (Part.H *ᵥ y) i)
  let t : ℝ := (1 + ∑ i ∈ bad, f i)⁻¹
  have hf_nn : ∀ i ∈ bad, 0 ≤ f i := fun i hi ↦
    div_nonneg (abs_nonneg _) (hy_other i (Finset.mem_filter.mp hi).2).le
  have ht_pos : 0 < t := inv_pos.mpr (by linarith [Finset.sum_nonneg hf_nn])
  have hyr_mem : y + t • r ∈ Part.cone q ∩ Part.cone j := mem_cone_inter_of_switchedRow Part hj
    (by rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hys]
        change 0 + t * (Part.H s ⬝ᵥ r) = 0; rw [hr, mul_zero, add_zero])
    fun i hnot ↦ by
      have hdiv : f i < t⁻¹ := by
        dsimp [t]; rw [inv_inv]
        linarith [Finset.single_le_sum hf_nn (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnot⟩)]
      dsimp [f] at hdiv; rw [div_lt_iff₀ (hy_other i hnot)] at hdiv
      have ht_lt : t * |Part.signOf q i * (Part.H *ᵥ r) i| < Part.signOf q i * (Part.H *ᵥ y) i :=
        (mul_lt_mul_of_pos_left hdiv ht_pos).trans_eq
          (by rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul])
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [neg_le_abs (Part.signOf q i * (Part.H *ᵥ r) i)]
  have hdot_yr : (fullCoeff C q - fullCoeff C j) ⬝ᵥ (y + t • r) = 0 := by
    rw [sub_dotProduct, ← hV q _ hyr_mem.1, ← hV j _ hyr_mem.2, sub_self]
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hdot_y, zero_add] at hdot_yr
  exact (mul_eq_zero.mp hdot_yr).resolve_left ht_pos.ne'
private lemma fullCoeff_dotProduct_chain_le {P R K : Type*} [Fintype P] [DecidableEq P]
    [Fintype R] (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ) (r : R → ℝ)
    {q₁ q₂ : K ⊕ K} (hstep : ∀ q j : K ⊕ K, j ∈ neighborSet Part q →
      Part.signOf q (switchedRow Part q j) = Part.signOf q₁ (switchedRow Part q j) →
      Part.signOf q₁ (switchedRow Part q j) ≠ Part.signOf q₂ (switchedRow Part q j) →
      fullCoeff C j ⬝ᵥ r ≤ fullCoeff C q ⬝ᵥ r) :
    fullCoeff C q₂ ⬝ᵥ r ≤ fullCoeff C q₁ ⬝ᵥ r := by
  obtain ⟨seq, hseq0, hseqL, hch⟩ := exists_neighbor_chain Part (rfl : regionDist Part q₁ q₂ = _)
  have hind : ∀ i : Fin (regionDist Part q₁ q₂ + 1),
      fullCoeff C (seq i) ⬝ᵥ r ≤ fullCoeff C (seq 0) ⬝ᵥ r :=
    Fin.induction le_rfl fun i ih ↦ le_trans (let ⟨hd1, hs1, hs2⟩ := hch i
      hstep _ _ (mem_neighborSet_iff.mpr ((regionDist_comm _ _ _).trans hd1)) hs1 hs2) ih
  simpa [hseq0, hseqL] using hind (Fin.last _)
lemma fullCoeff_dotProduct_le_of_c3Convex {P R K : Type*} [Fintype P] [DecidableEq P]
    [Fintype R] {Part : OrderedConicPartition P R K} {C : Matrix K R ℝ}
    (hC3 : SatisfiesC3Convex Part C) {q₁ q₂ : K ⊕ K} {r : R → ℝ} (h₁ : r ∈ Part.cone q₁) :
    fullCoeff C q₂ ⬝ᵥ r ≤ fullCoeff C q₁ ⬝ᵥ r :=
  fullCoeff_dotProduct_chain_le Part C r fun q j hj hsq1 _ ↦ by
    obtain ⟨η, hη, heq⟩ := (satisfiesC3Convex_def Part C).mp hC3 q j hj
    let s := switchedRow Part q j
    have hsub : 0 ≤ (fullCoeff C q - fullCoeff C j) ⬝ᵥ r := by
      rw [heq, smul_dotProduct, smul_eq_mul]; change 0 ≤ η * (Part.H *ᵥ r) s
      rw [show η * (Part.H *ᵥ r) s =
          (η * Part.signOf q s) * (Part.signOf q₁ s * (Part.H *ᵥ r) s) by
        rw [← hsq1, ← mul_assoc, mul_assoc η,
          isSignVector_mul_self (Part.isSignVector_signOf q) s, mul_one]]
      exact mul_nonneg hη (Part.mem_cone_iff.mp h₁ s)
    rw [sub_dotProduct] at hsub; linarith
lemma isPWLRLyapunovForFamily_of_conditions {S P R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype P] [DecidableEq P] [Fintype R] [Fintype K] {N : ReactionNetwork S R}
    {Part : OrderedConicPartition P R K} {C : Matrix K R ℝ} (hCompat : Part.IsCompatibleWith N)
    (hC1 : SatisfiesC1 Part C) (hPosDef : SatisfiesConePosDef N Part C)
    (hC3 : SatisfiesC3 Part C) (hC4 : SatisfiesC4 N Part C) :
    ∃ Vtilde : (R → ℝ) → ℝ, IsPWLRLyapunovForFamily N Part C Vtilde := by
  classical
  have hceq : ∀ {q₁ q₂ : K ⊕ K} {r : R → ℝ}, r ∈ Part.cone q₁ → r ∈ Part.cone q₂ →
      fullCoeff C q₁ ⬝ᵥ r = fullCoeff C q₂ ⬝ᵥ r := fun {q₁ q₂ r} h1 h2 ↦
    have hle : ∀ {a b}, r ∈ Part.cone a → r ∈ Part.cone b →
        fullCoeff C b ⬝ᵥ r ≤ fullCoeff C a ⬝ᵥ r := fun {a b} ha hb ↦
      fullCoeff_dotProduct_chain_le Part C r fun q j hj _ hne ↦ by
        obtain ⟨η, heq⟩ := (satisfiesC3_def Part C).mp hC3 q j hj; let s := switchedRow Part q j
        have h1' := Part.mem_cone_iff.mp ha s; have h2' := Part.mem_cone_iff.mp hb s
        have hneg : Part.signOf b s = -Part.signOf a s := by
          rcases (isSignVector_def _).mp (Part.isSignVector_signOf a) s with x | x <;>
            rcases (isSignVector_def _).mp (Part.isSignVector_signOf b) s with y | y <;>
            first | exact absurd (x.trans y.symm) hne | norm_num [x, y]
        rw [hneg, neg_mul] at h2'
        have hHs : (Part.H *ᵥ r) s = 0 := (mul_eq_zero.mp (by linarith)).resolve_left
          (isSignVector_ne_zero (Part.isSignVector_signOf a) s)
        have hsub : (fullCoeff C q - fullCoeff C j) ⬝ᵥ r = 0 := by
          rw [heq, smul_dotProduct, smul_eq_mul]; change η * (Part.H *ᵥ r) s = 0; rw [hHs, mul_zero]
        rw [sub_dotProduct] at hsub; linarith
    le_antisymm (hle h2 h1) (hle h1 h2)
  let Vtilde : (R → ℝ) → ℝ := fun r ↦ fullCoeff C (Part.exists_mem_cone r).choose ⬝ᵥ r
  have hV : ∀ (q : K ⊕ K) (r : R → ℝ), r ∈ Part.cone q → Vtilde r = fullCoeff C q ⬝ᵥ r :=
    fun q r hr ↦ hceq (Part.exists_mem_cone r).choose_spec hr
  have hPWL : IsContinuousPWL Part C Vtilde := (isContinuousPWL_def Part C Vtilde).mpr ⟨by
    rw [continuous_iff_isClosed]; intro s hs
    have hpre : Vtilde ⁻¹' s = ⋃ q : K ⊕ K, Part.cone q ∩ (fun r ↦ fullCoeff C q ⬝ᵥ r) ⁻¹' s := by
      ext r; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun hr ↦ let ⟨q, hq⟩ := Part.exists_mem_cone r; ⟨q, hq, by rwa [← hV q r hq]⟩,
        fun ⟨q, hq, hr⟩ ↦ by rwa [hV q r hq]⟩
    rw [hpre]; exact isClosed_iUnion_of_finite fun q ↦
      (Part.isClosed_cone q).inter (hs.preimage (continuous_const.dotProduct continuous_id)), hV⟩
  refine ⟨Vtilde, (isPWLRLyapunovForFamily_def N Part C Vtilde).mpr
    ⟨hCompat, hPWL, fun R_rate hR ↦ ⟨hCompat, hPWL, fun x _ ↦ ?_, fun x _ ↦ ?_, fun x hx ↦ ?_⟩⟩⟩
  · obtain ⟨q, hq⟩ := Part.exists_mem_cone (R_rate x); rw [hV q _ hq]
    exact fullCoeff_dotProduct_nonneg_of_c1 hC1 hq
  · obtain ⟨q, hq⟩ := Part.exists_mem_cone (R_rate x); rw [hV q _ hq]
    exact fullCoeff_dotProduct_eq_zero_iff_of_conePosDef hPosDef hq
  · rw [pwlrDot_le_iff_of_exists_mem _ _ _ _ _ (Part.exists_mem_cone (R_rate x))]
    intro q hq; rw [rateTimeDeriv_def, ReactionNetwork.drift_def]
    set c : R → ℝ := fullCoeff C q; set d : S → ℝ := N.stoichMatrix *ᵥ R_rate x
    rw [show c ⬝ᵥ (rateJacobian R_rate x *ᵥ d) =
        ∑ i : S, (∑ j : R, c j * rateJacobian R_rate x j i) * d i by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    by_cases hi : i ∈ activeReactantSpecies N c
    · have hcons := hasConsistentReactantSigns_fullCoeff ((satisfiesC4_def N Part C).mp hC4).1 q
      have hterm : ∀ j : R, c j * rateJacobian R_rate x j i =
          commonReactantSign N c i * (|c j| * rateJacobian R_rate x j i) ∧
          0 ≤ |c j| * rateJacobian R_rate x j i := fun j ↦ by
        by_cases hal : 0 < N.alpha i j
        · refine ⟨?_, mul_nonneg (abs_nonneg _) ((hR.monotone_reactants x hx i j).1 hal)⟩
          by_cases hcj : c j = 0; · simp [hcj]
          · rw [commonReactantSign_eq_realSign hcons (mem_activeReactantReactions_iff.mpr
              ⟨hcj, hal⟩), ← mul_assoc, realSign_mul_abs]
        · rw [(hR.monotone_reactants x hx i j).2 (Nat.eq_zero_of_not_pos hal)]; simp
      simp_rw [fun j ↦ (hterm j).1, ← Finset.mul_sum, mul_comm (commonReactantSign N c i),
        mul_assoc]
      refine mul_nonpos_of_nonneg_of_nonpos (Finset.sum_nonneg fun j _ ↦ (hterm j).2) ?_
      obtain ⟨lam, hlam_nn, -, hcomb⟩ := ((satisfiesC4_def N Part C).mp hC4).2 q i hi
      have hnn : 0 ≤ ((-commonReactantSign N c i) • N.stoichMatrix i) ⬝ᵥ R_rate x := by
        rw [hcomb, sum_dotProduct]; exact Finset.sum_nonneg fun p _ ↦ by
          rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
          exact mul_nonneg (hlam_nn p) (Part.mem_cone_iff.mp hq p)
      rw [smul_dotProduct, smul_eq_mul, neg_mul] at hnn
      change 0 ≤ -(commonReactantSign N c i * d i) at hnn; linarith
    · have hzero : ∀ j : R, c j * rateJacobian R_rate x j i = 0 := fun j ↦ by
        by_cases hal : 0 < N.alpha i j
        · simp [by_contra fun hne ↦ hi (mem_activeReactantSpecies_iff.mpr ⟨j, hne, hal⟩)]
        · rw [(hR.monotone_reactants x hx i j).2 (Nat.eq_zero_of_not_pos hal), mul_zero]
      rw [Finset.sum_eq_zero fun j _ ↦ hzero j, zero_mul]

/-! ## 2. Nonzero Stoichiometric Rows and Section IV.A — Theorem 8 (`\ref{th.p0}`) -/

/-- Nonzero rows of the stoichiometry matrix $\Gamma$. -/
@[expose] def stoichNonZeroRows {S R : Type*} (N : ReactionNetwork S R) : Type _ :=
  {i : S // N.stoichMatrix i ≠ 0}
/-- Finiteness of `stoichNonZeroRows N` when `S` is finite. -/
instance instFiniteStoichNonZeroRows {S R : Type*} [Finite S] (N : ReactionNetwork S R) :
    Finite (stoichNonZeroRows N) := Subtype.finite
lemma nonempty_stoichNonZeroRows_iff {S R : Type*} (N : ReactionNetwork S R) :
    Nonempty (stoichNonZeroRows N) ↔ N.stoichMatrix ≠ 0 :=
  ⟨fun ⟨⟨i, hi⟩⟩ h0 ↦ hi (congrFun h0 i), fun hne ↦
    let ⟨i, hi⟩ := Classical.not_forall.mp fun h ↦ hne (Matrix.ext fun i j ↦ congrFun (h i) j)
    ⟨⟨i, hi⟩⟩⟩
/-- Submatrix of $\Gamma$ retaining only its nonzero rows, generating the sign regions
$\mathcal{S}_k$ (`\eqref{e.sign_regions}`). -/
def signRegionMatrix {S R : Type*} (N : ReactionNetwork S R) :
    Matrix (stoichNonZeroRows N) R ℝ := Matrix.of fun i ↦ N.stoichMatrix i.1
lemma signRegionMatrix_def {S R : Type*} (N : ReactionNetwork S R) :
    signRegionMatrix N = Matrix.of fun i ↦ N.stoichMatrix i.1 := by rfl
@[simp] lemma signRegionMatrix_apply {S R : Type*} (N : ReactionNetwork S R)
    (i : stoichNonZeroRows N) (j : R) : signRegionMatrix N i j = N.stoichMatrix i.1 j := by rfl
lemma signRegionMatrix_row_ne_zero {S R : Type*} (N : ReactionNetwork S R)
    (i : stoichNonZeroRows N) : signRegionMatrix N i ≠ 0 := i.2
@[simp] lemma signRegionMatrix_mulVec_apply {S R : Type*} [Fintype R] (N : ReactionNetwork S R)
    (r : R → ℝ) (i : stoichNonZeroRows N) :
    (signRegionMatrix N *ᵥ r) i = (N.stoichMatrix *ᵥ r) i.1 := by rfl
lemma signRegionMatrix_mulVec_eq_zero_iff {S R : Type*} [Fintype R] (N : ReactionNetwork S R)
    (r : R → ℝ) : signRegionMatrix N *ᵥ r = 0 ↔ N.stoichMatrix *ᵥ r = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ funext fun i ↦ congrFun h i.1⟩
  by_cases hi : N.stoichMatrix i = 0
  · change N.stoichMatrix i ⬝ᵥ r = 0; simp [hi]
  · exact congrFun h ⟨i, hi⟩
lemma pos_stoich_of_mem_interior_signCone {S R : Type*} [Finite S] [Fintype R]
    {N : ReactionNetwork S R} {σ : S → ℝ} (hσ : IsSignVector σ) {r₁ : R → ℝ}
    (hr₁ : r₁ ∈ interior (signCone N.stoichMatrix σ)) {i : S} (hi : N.stoichMatrix i ≠ 0) :
    0 < σ i * (N.stoichMatrix *ᵥ r₁) i :=
  (mem_interior_signCone_iff (signRegionMatrix_row_ne_zero N)
    ((isSignVector_def _).mpr fun i' ↦ (isSignVector_def σ).mp hσ i'.1)).mp
    (interior_mono (fun _ hr ↦ mem_signCone_iff.mpr fun i' ↦ mem_signCone_iff.mp hr i'.1) hr₁)
    ⟨i, hi⟩
lemma reactant_sign_prod_nonpos_of_c4 {S P R : Type*} [Fintype P] [Fintype R]
    {N : ReactionNetwork S R} {H : Matrix P R ℝ} {σ_h : P → ℝ} {r₁ : R → ℝ}
    (hr₁_h : r₁ ∈ signCone H σ_h) {σ_s : S → ℝ} (hσ_s : IsSignVector σ_s)
    (hr₁_s : ∀ i : S, N.stoichMatrix i ≠ 0 → 0 < σ_s i * (N.stoichMatrix *ᵥ r₁) i)
    {c : R → ℝ} (hcons : HasConsistentReactantSigns N c)
    (hcomb : ∀ i : S, i ∈ activeReactantSpecies N c →
      ∃ lam : P → ℝ, (∀ p, 0 ≤ lam p) ∧
        (-commonReactantSign N c i) • N.stoichMatrix i = ∑ p : P, lam p • (σ_h p • H p)) :
    ∀ {i : S} {j : R}, 0 < N.alpha i j → c j ≠ 0 → N.stoichMatrix i ≠ 0 →
      realSign (c j) * σ_s i ≤ 0 := fun {i j} hij hcj hrow_nz ↦ by
  obtain ⟨lam, hlam_nn, hlam_eq⟩ := hcomb i (mem_activeReactantSpecies_iff.mpr ⟨j, hcj, hij⟩)
  have hdot_nn : 0 ≤ ((-commonReactantSign N c i) • N.stoichMatrix i) ⬝ᵥ r₁ := by
    rw [hlam_eq, sum_dotProduct]; exact Finset.sum_nonneg fun p _ ↦ by
      rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      exact mul_nonneg (hlam_nn p) (mem_signCone_iff.mp hr₁_h p)
  rw [smul_dotProduct, smul_eq_mul, neg_mul, Left.nonneg_neg_iff, commonReactantSign_eq_realSign
    hcons (mem_activeReactantReactions_iff.mpr ⟨hcj, hij⟩)] at hdot_nn
  change realSign (c j) * (N.stoichMatrix *ᵥ r₁) i ≤ 0 at hdot_nn
  rw [show realSign (c j) * (N.stoichMatrix *ᵥ r₁) i =
      (realSign (c j) * σ_s i) * (σ_s i * (N.stoichMatrix *ᵥ r₁) i) by
    rw [← mul_assoc, mul_assoc (realSign _), isSignVector_mul_self hσ_s i, mul_one]] at hdot_nn
  exact nonpos_of_mul_nonpos_left hdot_nn (hr₁_s i hrow_nz)

/-- **Remark 13 strengthening of Theorem 8**: any matrix pair $(H, C)$ satisfying **C1**,
cone-wise positive-definiteness (`SatisfiesConePosDef`), and **C4** (with no continuity assumption
**C3**) forces $-\Gamma \frac{\partial R}{\partial x}(x)$ to be a $P_0$-matrix for every
admissible kinetics $R \in \mathscr{K}_\Gamma$ and $x \in \bar{\mathbb{R}}_+^S$. -/
theorem theorem8_jacobian_isP0Matrix_of_C1_conePosDef_C4
    {S R P K : Type*} [Fintype S] [DecidableEq S] [Fintype R] [Fintype P] [DecidableEq P]
    (N : ReactionNetwork S R) (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ)
    (hC1 : SatisfiesC1 Part C) (hPosDef : SatisfiesConePosDef N Part C)
    (hC4 : SatisfiesC4 N Part C) {R_rate : (S → ℝ) → (R → ℝ)}
    (hAdm : IsAdmissibleKinetics N R_rate) {x : S → ℝ} (hx : x ∈ nonnegOrthant S) :
    (-(N.stoichMatrix * rateJacobian R_rate x)).IsP0Matrix := by
  classical set D : Matrix R S ℝ := rateJacobian R_rate x
  apply Matrix.isP0Matrix_of_forall_exists_ne_zero_and_mul_mulVec_nonneg; intro z hz
  set r : R → ℝ := D *ᵥ z; by_contra hno; push Not at hno
  have hzpos : ∀ i : S, z i ≠ 0 → 0 < z i * (N.stoichMatrix *ᵥ r) i := fun i hi ↦ by
    have hlt := hno i hi
    rwa [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, Pi.neg_apply, mul_neg, neg_lt_zero] at hlt
  have hrow_nz : ∀ i : S, z i ≠ 0 → N.stoichMatrix i ≠ 0 := fun i hi h0 ↦ by
    have hmul : (N.stoichMatrix *ᵥ r) i = 0 := by change N.stoichMatrix i ⬝ᵥ r = 0; simp [h0]
    have hlt := hzpos i hi; rw [hmul, mul_zero] at hlt; exact lt_irrefl 0 hlt
  let Hhat : Matrix (stoichNonZeroRows N ⊕ P) R ℝ :=
    Matrix.of (Sum.elim (fun i ↦ N.stoichMatrix i.1) Part.H)
  have hH_nz : ∀ p, Part.H p ≠ 0 := ((isValidPartitionMatrix_def Part.H).mp Part.valid_H).2.1
  have hHhat_nz : ∀ a, Hhat a ≠ 0 := fun a ↦ Sum.casesOn a (fun i ↦ i.2) hH_nz
  let τ : stoichNonZeroRows N ⊕ P → ℝ := Sum.elim
    (fun i ↦ if z i.1 ≠ 0 then realSign (z i.1)
      else if 0 ≤ (N.stoichMatrix *ᵥ r) i.1 then 1 else -1)
    (fun p ↦ if 0 ≤ (Part.H *ᵥ r) p then 1 else -1)
  have hτ_sign : IsSignVector τ := (isSignVector_def τ).mpr fun a ↦ by
    rcases a with i | p <;> dsimp [τ]
    · by_cases hzi : z i.1 = 0
      · simp only [hzi, not_true_eq_false, ↓reduceIte]; split_ifs <;> simp
      · simp only [hzi, not_false_eq_true, ↓reduceIte]; rcases lt_or_gt_of_ne hzi with hn | hp
        exacts [Or.inr (realSign_of_neg hn), Or.inl (realSign_of_pos hp)]
    · split_ifs <;> simp
  have hr_mem : r ∈ signCone Hhat τ := mem_signCone_iff.mpr fun a ↦ by
    rcases a with i | p <;> dsimp [τ]
    · change 0 ≤ _ * (N.stoichMatrix *ᵥ r) i.1; by_cases hzi : z i.1 = 0
      · simp only [hzi, not_true_eq_false, ↓reduceIte]; split_ifs with hp <;> linarith
      · simp only [hzi, not_false_eq_true, ↓reduceIte]; have hlt := hzpos i.1 hzi
        rw [← realSign_mul_abs (z i.1), mul_comm (realSign _), mul_assoc] at hlt
        exact (pos_of_mul_pos_right hlt (abs_nonneg _)).le
    · change 0 ≤ _ * (Part.H *ᵥ r) p; split_ifs with hp <;> linarith
  obtain ⟨τ', hτ'_act, hτ'_sub⟩ := exists_activeSign_superset hHhat_nz hτ_sign
  obtain ⟨hτ'_sign, r₀, hr₀⟩ := (isActiveSign_def Hhat τ').mp hτ'_act
  have hr₀_pos := (mem_interior_signCone_iff hHhat_nz hτ'_sign).mp hr₀
  let σ's : stoichNonZeroRows N → ℝ := fun i ↦ τ' (.inl i); let σ'h : P → ℝ := fun p ↦ τ' (.inr p)
  have hσ'h_sign : IsSignVector σ'h :=
    (isSignVector_def σ'h).mpr fun p ↦ (isSignVector_def τ').mp hτ'_sign (.inr p)
  have hHhat_inr : ∀ (y : R → ℝ) (p : P), (Hhat *ᵥ y) (.inr p) = (Part.H *ᵥ y) p := fun _ _ ↦ rfl
  obtain ⟨q, hq_eq⟩ := (Part.active_iff σ'h).mp ((isActiveSign_def Part.H σ'h).mpr
    ⟨hσ'h_sign, r₀, (mem_interior_signCone_iff hH_nz hσ'h_sign).mpr
      fun p ↦ by simpa [σ'h, hHhat_inr] using hr₀_pos (.inr p)⟩)
  have hr_τ' := hτ'_sub hr_mem
  have hr_cone : r ∈ Part.cone q := Part.mem_cone_iff.mpr fun p ↦ by
    simpa [σ'h, hq_eq, hHhat_inr] using mem_signCone_iff.mp hr_τ' (.inr p)
  have hr₀_cone : r₀ ∈ Part.cone q := Part.mem_cone_iff.mpr fun p ↦
    (by simpa [σ'h, hq_eq, hHhat_inr] using hr₀_pos (.inr p) :
      0 < Part.signOf q p * (Part.H *ᵥ r₀) p).le
  have hσ's_eq : ∀ i : stoichNonZeroRows N, z i.1 ≠ 0 → σ's i = realSign (z i.1) := fun i hzi ↦ by
    have h1 : 0 ≤ σ's i * (N.stoichMatrix *ᵥ r) i.1 := by
      simpa [σ's, show ∀ y p, (Hhat *ᵥ y) (.inl p) = (N.stoichMatrix *ᵥ y) p.1 from fun _ _ ↦ rfl]
        using mem_signCone_iff.mp hr_τ' (.inl i)
    have h2 := hzpos i.1 hzi
    rw [← realSign_mul_abs (z i.1), mul_comm (realSign _), mul_assoc] at h2
    have hpos := pos_of_mul_pos_right h2 (abs_nonneg _)
    rcases (isSignVector_def τ').mp hτ'_sign (.inl i) with hs | hs <;>
      rcases lt_or_gt_of_ne hzi with hzneg | hzpos_i <;> change σ's i = _ at hs
    exacts [by rw [hs, one_mul] at h1; rw [realSign_of_neg hzneg] at hpos; linarith,
      by rw [hs, realSign_of_pos hzpos_i], by rw [hs, realSign_of_neg hzneg],
      by rw [hs] at h1; rw [realSign_of_pos hzpos_i, one_mul] at hpos; linarith]
  let σ_full : S → ℝ := fun i ↦ if hi : N.stoichMatrix i = 0 then 1 else σ's ⟨i, hi⟩
  have hσ_full_sign : IsSignVector σ_full := (isSignVector_def σ_full).mpr fun i ↦ by
    dsimp [σ_full]; split_ifs with hi
    exacts [Or.inl rfl, (isSignVector_def τ').mp hτ'_sign (.inl ⟨i, hi⟩)]
  have hr₀_s : ∀ i : S, N.stoichMatrix i ≠ 0 → 0 < σ_full i * (N.stoichMatrix *ᵥ r₀) i :=
    fun i hi ↦ by
      have hp : 0 < τ' (.inl ⟨i, hi⟩) * (Hhat *ᵥ r₀) (.inl ⟨i, hi⟩) := hr₀_pos (.inl ⟨i, hi⟩)
      change 0 < τ' (.inl ⟨i, hi⟩) * (N.stoichMatrix *ᵥ r₀) i at hp
      simpa [σ_full, σ's, hi] using hp
  have hprod_nonpos : ∀ {i : S} {j : R}, 0 < N.alpha i j → fullCoeff C q j ≠ 0 →
      N.stoichMatrix i ≠ 0 → realSign (fullCoeff C q j) * σ_full i ≤ 0 := fun {i j} hij hcj hi ↦
    reactant_sign_prod_nonpos_of_c4 (Part.cone_def q ▸ hr₀_cone) hσ_full_sign hr₀_s
      (hasConsistentReactantSigns_fullCoeff ((satisfiesC4_def N Part C).mp hC4).1 q)
      (fun i' hi' ↦ let ⟨lam, hnn, _, heq⟩ := ((satisfiesC4_def N Part C).mp hC4).2 q i' hi'
        ⟨lam, hnn, heq⟩) hij hcj hi
  have hcq_nonpos : fullCoeff C q ⬝ᵥ r ≤ 0 := by
    change fullCoeff C q ⬝ᵥ (D *ᵥ z) ≤ 0; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_nonpos fun j _ ↦ Finset.sum_nonpos fun i _ ↦ ?_
    rw [← mul_assoc, mul_comm (fullCoeff C q j) (D j i), mul_assoc]
    by_cases hal : 0 < N.alpha i j
    · refine mul_nonpos_of_nonneg_of_nonpos ((hAdm.monotone_reactants x hx i j).1 hal) ?_
      by_cases hzi : z i = 0; · simp [hzi]
      by_cases hcj : fullCoeff C q j = 0; · simp [hcj]
      have hmul_le := hprod_nonpos hal hcj (hrow_nz i hzi)
      rw [show σ_full i = realSign (z i) by
        dsimp [σ_full]; simp only [hrow_nz i hzi, ↓reduceDIte]; exact hσ's_eq ⟨i, _⟩ hzi] at hmul_le
      rw [show fullCoeff C q j * z i =
          (|fullCoeff C q j| * |z i|) * (realSign (fullCoeff C q j) * realSign (z i)) by
        conv_lhs => rw [← realSign_mul_abs (fullCoeff C q j), ← realSign_mul_abs (z i)]
        exact (mul_mul_mul_comm _ _ _ _).trans (mul_comm _ _)]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hmul_le
    · dsimp only [D]
      rw [(hAdm.monotone_reactants x hx i j).2 (Nat.eq_zero_of_not_pos hal), zero_mul]
  have hΓr : N.stoichMatrix *ᵥ r = 0 := (fullCoeff_dotProduct_eq_zero_iff_of_conePosDef hPosDef
    hr_cone).mp (le_antisymm hcq_nonpos (fullCoeff_dotProduct_nonneg_of_c1 hC1 hr_cone))
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz; have hlt := hzpos i₀ hi₀
  rw [hΓr, Pi.zero_apply, mul_zero] at hlt; exact lt_irrefl 0 hlt

/-- **Theorem 8 (`Theorem \ref{th.p0}`)**: if $\mathscr{N}_\Gamma \subset \mathscr{P}$ under
standing assumptions **AG1--AG2**, then $-\Gamma \frac{\partial R}{\partial x}(x)$ is a
$P_0$-matrix for every admissible kinetics $R \in \mathscr{K}_\Gamma$ and every
$x \in \bar{\mathbb{R}}_+^S$. -/
theorem theorem8_jacobian_isP0Matrix {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    {N : ReactionNetwork S R} (hN : N.IsWellPosedNetwork) (hP : InPWLRClass N)
    {R_rate : (S → ℝ) → (R → ℝ)} (hAdm : IsAdmissibleKinetics N R_rate)
    {x : S → ℝ} (hx : x ∈ nonnegOrthant S) :
    (-(N.stoichMatrix * rateJacobian R_rate x)).IsP0Matrix :=
  let ⟨_, _, Part, C, _, hFam⟩ := (inPWLRClass_def N).mp hP
  theorem8_jacobian_isP0Matrix_of_C1_conePosDef_C4 N Part C (satisfiesC1_of_isPWLR hFam)
    (satisfiesConePosDef_of_isPWLR hFam)
    (satisfiesC4_of_isPWLR (N.isWellPosedNetwork_def.mp hN).1 hFam) hAdm hx

/-! ## 3. Section IV.B — Sign Regions $\mathcal{S}_k$, Diagonal Matrices $B_k$, Theorem 9, and
Corollary 10 -/

/-- Under **AG2**, the nonzero-row stoichiometry matrix `signRegionMatrix N` is a valid partition
matrix whenever $\Gamma \ne 0$. -/
theorem isValidPartitionMatrix_signRegionMatrix {S R : Type*} [Fintype R]
    {N : ReactionNetwork S R} (hAG2 : N.HasPositiveFluxInKer)
    (hne : Nonempty (stoichNonZeroRows N)) : IsValidPartitionMatrix (signRegionMatrix N) :=
  let ⟨v, hv, hΓv⟩ := (N.hasPositiveFluxInKer_def).mp hAG2
  (isValidPartitionMatrix_def _).mpr ⟨hne, fun i ↦ i.2, v, hv,
    (signRegionMatrix_mulVec_eq_zero_iff N v).mpr hΓv⟩
/-- Half-number $m_s / 2$ of active sign regions $\mathcal{S}_k$ of $\Gamma$. -/
noncomputable def stoichSignPartitionHalfCount {S R : Type*} [Finite S] [Fintype R]
    {N : ReactionNetwork S R} (hAG2 : N.HasPositiveFluxInKer)
    (hne : Nonempty (stoichNonZeroRows N)) : ℕ :=
  Classical.choose (exists_orderedConicPartition (isValidPartitionMatrix_signRegionMatrix hAG2 hne))
lemma stoichSignPartitionHalfCount_pos {S R : Type*} [Finite S] [Fintype R]
    {N : ReactionNetwork S R} (hAG2 : N.HasPositiveFluxInKer)
    (hne : Nonempty (stoichNonZeroRows N)) : 0 < stoichSignPartitionHalfCount hAG2 hne :=
  (Classical.choose_spec
    (exists_orderedConicPartition (isValidPartitionMatrix_signRegionMatrix hAG2 hne))).choose
/-- Canonical symmetric conic partition $\{\mathcal{S}_k\}_{k=1}^{m_s}$ induced by
$H = \Gamma$ (`\eqref{e.sign_regions}`, Section IV.B). -/
noncomputable def stoichSignPartition {S R : Type*} [Finite S] [Fintype R]
    {N : ReactionNetwork S R} (hAG2 : N.HasPositiveFluxInKer)
    (hne : Nonempty (stoichNonZeroRows N)) :
    OrderedConicPartition (stoichNonZeroRows N) R (Fin (stoichSignPartitionHalfCount hAG2 hne)) :=
  (Classical.choose_spec (exists_orderedConicPartition
    (isValidPartitionMatrix_signRegionMatrix hAG2 hne))).choose_spec.choose
lemma stoichSignPartition_H {S R : Type*} [Finite S] [Fintype R]
    {N : ReactionNetwork S R} (hAG2 : N.HasPositiveFluxInKer)
    (hne : Nonempty (stoichNonZeroRows N)) :
    (stoichSignPartition hAG2 hne).H = signRegionMatrix N :=
  (Classical.choose_spec (exists_orderedConicPartition
    (isValidPartitionMatrix_signRegionMatrix hAG2 hne))).choose_spec.choose_spec
lemma stoichSignPartition_isCompatibleWith {S R : Type*} [Finite S] [Fintype R]
    {N : ReactionNetwork S R} (hAG2 : N.HasPositiveFluxInKer)
    (hne : Nonempty (stoichNonZeroRows N)) :
    (stoichSignPartition hAG2 hne).IsCompatibleWith N := by
  rw [OrderedConicPartition.isCompatibleWith_def, stoichSignPartition_H]
  exact signRegionMatrix_mulVec_eq_zero_iff N
/-- Sign region $\mathcal{S}(\sigma) = \{r \in \mathbb{R}^R \mid \Sigma \Gamma r \ge 0\}$
(`\eqref{e.sign_regions}`). -/
def signRegionCone {S R : Type*} [Fintype R] (N : ReactionNetwork S R) (σ : S → ℝ) :
    Set (R → ℝ) := signCone N.stoichMatrix σ
lemma signRegionCone_def {S R : Type*} [Fintype R] (N : ReactionNetwork S R) (σ : S → ℝ) :
    signRegionCone N σ = signCone N.stoichMatrix σ := by rfl
@[simp] lemma mem_signRegionCone_iff {S R : Type*} [Fintype R] {N : ReactionNetwork S R}
    {σ : S → ℝ} {r : R → ℝ} :
    r ∈ signRegionCone N σ ↔ ∀ i : S, 0 ≤ σ i * (N.stoichMatrix *ᵥ r) i := by
  rw [signRegionCone_def, mem_signCone_iff]
/-- Extension of a sign vector on `stoichNonZeroRows N` to all species `S` (assigning `1` to zero
rows of $\Gamma$). -/
noncomputable def stoichSignExtend {S R : Type*} (N : ReactionNetwork S R)
    (σ : stoichNonZeroRows N → ℝ) (i : S) : ℝ :=
  @dite ℝ (N.stoichMatrix i ≠ 0) (Classical.propDecidable _) (fun h ↦ σ ⟨i, h⟩) (fun _ ↦ 1)
lemma stoichSignExtend_def {S R : Type*} (N : ReactionNetwork S R)
    (σ : stoichNonZeroRows N → ℝ) (i : S) :
    stoichSignExtend N σ i = @dite ℝ (N.stoichMatrix i ≠ 0) (Classical.propDecidable _)
      (fun h ↦ σ ⟨i, h⟩) (fun _ ↦ 1) := by rfl
@[simp] lemma stoichSignExtend_of_ne_zero {S R : Type*} {N : ReactionNetwork S R}
    (σ : stoichNonZeroRows N → ℝ) {i : S} (hi : N.stoichMatrix i ≠ 0) :
    stoichSignExtend N σ i = σ ⟨i, hi⟩ := by dsimp only [stoichSignExtend]; simp [hi]
lemma isSignVector_stoichSignExtend {S R : Type*} {N : ReactionNetwork S R}
    {σ : stoichNonZeroRows N → ℝ} (hσ : IsSignVector σ) : IsSignVector (stoichSignExtend N σ) := by
  rw [isSignVector_def] at hσ ⊢; intro i; dsimp only [stoichSignExtend]
  split_ifs with hi; exacts [hσ ⟨i, hi⟩, Or.inl rfl]
lemma signCone_stoichSignExtend {S R : Type*} [Fintype R] (N : ReactionNetwork S R)
    (σ : stoichNonZeroRows N → ℝ) :
    signCone N.stoichMatrix (stoichSignExtend N σ) = signCone (signRegionMatrix N) σ := by
  ext r; simp only [mem_signCone_iff]; refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have h1 := h i.1; rwa [stoichSignExtend_of_ne_zero σ i.2] at h1
  · by_cases hi : N.stoichMatrix i = 0
    · change 0 ≤ stoichSignExtend N σ i * (N.stoichMatrix i ⬝ᵥ r); simp [hi]
    · have h' := h ⟨i, hi⟩; change 0 ≤ σ ⟨i, hi⟩ * (N.stoichMatrix *ᵥ r) i at h'
      rw [stoichSignExtend_of_ne_zero σ hi]; exact h'
lemma isActiveSign_stoichSignExtend_iff {S R : Type*} [Fintype R] (N : ReactionNetwork S R)
    {σ : stoichNonZeroRows N → ℝ} (hσ : IsSignVector σ) :
    IsActiveSign N.stoichMatrix (stoichSignExtend N σ) ↔ IsActiveSign (signRegionMatrix N) σ := by
  rw [isActiveSign_def, isActiveSign_def, signCone_stoichSignExtend]
  exact ⟨fun h ↦ ⟨hσ, h.2⟩, fun h ↦ ⟨isSignVector_stoichSignExtend hσ, h.2⟩⟩
/-- Diagonal entry $b_{kj}$ of the sign-constraint matrix $B_k$ (`\eqref{e.sign_constraints}`,
L537, with paper typo $-\sigma_{j i^*}$ corrected to $-\sigma_{k i^*}$): `1` for inflow
reactions ($M_j = \emptyset$), `0` if reactants of $j$ have mixed signs under $\sigma$, and
$-\sigma_{i^*}$ when all reactants $i \in M_j$ share the same sign. -/
noncomputable def signConstraintVec {S R : Type*} (N : ReactionNetwork S R) (σ : S → ℝ)
    (j : R) : ℝ :=
  @dite ℝ (j ∈ N.inflowReactions) (Classical.propDecidable _) (fun _ ↦ 1) fun hI ↦
    @ite ℝ (∃ i₁ ∈ N.reactantsOf j, ∃ i₂ ∈ N.reactantsOf j, σ i₁ * σ i₂ < 0)
      (Classical.propDecidable _) 0
      (-σ (Classical.choose (Set.nonempty_iff_ne_empty.mpr (N.mem_inflowReactions_iff.not.mp hI))))
lemma signConstraintVec_def {S R : Type*} (N : ReactionNetwork S R) (σ : S → ℝ) (j : R) :
    signConstraintVec N σ j =
      @dite ℝ (j ∈ N.inflowReactions) (Classical.propDecidable _) (fun _ ↦ 1) fun hI ↦
        @ite ℝ (∃ i₁ ∈ N.reactantsOf j, ∃ i₂ ∈ N.reactantsOf j, σ i₁ * σ i₂ < 0)
          (Classical.propDecidable _) 0 (-σ (Classical.choose
            (Set.nonempty_iff_ne_empty.mpr (N.mem_inflowReactions_iff.not.mp hI)))) := by rfl
lemma signConstraintVec_of_inflow {S R : Type*} {N : ReactionNetwork S R} (σ : S → ℝ) {j : R}
    (hj : j ∈ N.inflowReactions) : signConstraintVec N σ j = 1 := by
  dsimp only [signConstraintVec]; simp [hj]
lemma signConstraintVec_of_mixed_signs {S R : Type*} {N : ReactionNetwork S R} {σ : S → ℝ}
    {j : R} (hmix : ∃ i₁ ∈ N.reactantsOf j, ∃ i₂ ∈ N.reactantsOf j, σ i₁ * σ i₂ < 0) :
    signConstraintVec N σ j = 0 := by
  have hnot : j ∉ N.inflowReactions := by
    obtain ⟨i₁, hi₁, -⟩ := hmix; rw [ReactionNetwork.mem_inflowReactions_iff]
    exact Set.nonempty_iff_ne_empty.mp ⟨i₁, hi₁⟩
  dsimp only [signConstraintVec]; split_ifs; rfl
lemma signConstraintVec_of_consistent_signs {S R : Type*} {N : ReactionNetwork S R} {σ : S → ℝ}
    (hσ : IsSignVector σ) {j : R} {iStar : S} (hiStar : iStar ∈ N.reactantsOf j)
    (hcons : ∀ i₁ ∈ N.reactantsOf j, ∀ i₂ ∈ N.reactantsOf j, 0 ≤ σ i₁ * σ i₂) :
    signConstraintVec N σ j = -σ iStar := by
  have hnot : j ∉ N.inflowReactions := by
    rw [ReactionNetwork.mem_inflowReactions_iff]; exact Set.nonempty_iff_ne_empty.mp ⟨iStar, hiStar⟩
  have hnomix : ¬ ∃ i₁ ∈ N.reactantsOf j, ∃ i₂ ∈ N.reactantsOf j, σ i₁ * σ i₂ < 0 :=
    fun ⟨i₁, hi₁, i₂, hi₂, hlt⟩ ↦ by linarith [hcons i₁ hi₁ i₂ hi₂]
  dsimp only [signConstraintVec]; split_ifs; generalize_proofs hp
  have hmul := hcons _ (Classical.choose_spec hp) iStar hiStar
  rcases (isSignVector_def σ).mp hσ (Classical.choose hp) with ha | ha <;>
    rcases (isSignVector_def σ).mp hσ iStar with hb | hb <;>
    simp only [ha, hb] at hmul ⊢ <;> linarith
/-- Diagonal constraint matrix $B_k = \mathrm{diag}(b_{k1}, \dots, b_{k\nu})$
(`\eqref{e.sign_constraints}`, L536). -/
noncomputable def signConstraintDiag {S R : Type*} [DecidableEq R] (N : ReactionNetwork S R)
    (σ : S → ℝ) : Matrix R R ℝ := Matrix.diagonal (signConstraintVec N σ)
lemma signConstraintDiag_def {S R : Type*} [DecidableEq R] (N : ReactionNetwork S R) (σ : S → ℝ) :
    signConstraintDiag N σ = Matrix.diagonal (signConstraintVec N σ) := by rfl
@[simp] lemma signConstraintDiag_mulVec_apply {S R : Type*} [Fintype R] [DecidableEq R]
    (N : ReactionNetwork S R) (σ : S → ℝ) (v : R → ℝ) :
    (signConstraintDiag N σ *ᵥ v) = fun j ↦ signConstraintVec N σ j * v j := by
  ext j; rw [signConstraintDiag_def, Matrix.mulVec_diagonal]
lemma signConstraint_factor_of_c4 {S R : Type*} {N : ReactionNetwork S R} {σ : S → ℝ}
    (hσ : IsSignVector σ) {c : R → ℝ}
    (hprod : ∀ {i : S} {j : R}, 0 < N.alpha i j → c j ≠ 0 → realSign (c j) * σ i ≤ 0) :
    (∀ j ∉ N.inflowReactions, 0 ≤ signConstraintVec N σ j * c j) ∧
      (fun j ↦ signConstraintVec N σ j * (signConstraintVec N σ j * c j)) = c := by
  have hcase : ∀ j ∉ N.inflowReactions, (signConstraintVec N σ j = 0 ∧ c j = 0) ∨
      ∃ iStar, signConstraintVec N σ j = -σ iStar ∧ (c j ≠ 0 → -σ iStar = realSign (c j)) := by
    intro j hnot
    by_cases hmix : ∃ i₁ ∈ N.reactantsOf j, ∃ i₂ ∈ N.reactantsOf j, σ i₁ * σ i₂ < 0
    · refine Or.inl ⟨signConstraintVec_of_mixed_signs hmix, by_contra fun hne ↦ ?_⟩
      obtain ⟨i₁, hi₁, i₂, hi₂, hlt⟩ := hmix
      have h1 := neg_sign_eq_realSign_of_mul_nonpos ((isSignVector_def σ).mp hσ i₁) hne
        (hprod (N.mem_reactantsOf_iff.mp hi₁) hne)
      have h2 := neg_sign_eq_realSign_of_mul_nonpos ((isSignVector_def σ).mp hσ i₂) hne
        (hprod (N.mem_reactantsOf_iff.mp hi₂) hne)
      rw [show σ i₁ = σ i₂ by linarith, isSignVector_mul_self hσ i₂] at hlt; linarith
    · obtain ⟨iStar, hiStar⟩ :=
        Set.nonempty_iff_ne_empty.mpr (N.mem_inflowReactions_iff.not.mp hnot)
      exact Or.inr ⟨iStar, signConstraintVec_of_consistent_signs hσ hiStar fun i₁ hi₁ i₂ hi₂ ↦
        by_contra fun hlt ↦ hmix ⟨i₁, hi₁, i₂, hi₂, not_le.mp hlt⟩, fun hcj ↦
        neg_sign_eq_realSign_of_mul_nonpos ((isSignVector_def σ).mp hσ iStar) hcj
          (hprod (N.mem_reactantsOf_iff.mp hiStar) hcj)⟩
  refine ⟨fun j hnot ↦ ?_, funext fun j ↦ ?_⟩
  · rcases hcase j hnot with ⟨hb0, _⟩ | ⟨iStar, hb, hsign⟩
    · rw [hb0, zero_mul]
    · by_cases hcj : c j = 0; · simp [hcj]
      · rw [hb, hsign hcj]; exact realSign_mul_self_nonneg (c j)
  · by_cases hI : j ∈ N.inflowReactions; · rw [signConstraintVec_of_inflow σ hI]; ring
    rcases hcase j hI with ⟨hb0, hc0⟩ | ⟨iStar, hb, _⟩
    · simp [hb0, hc0]
    · rw [hb, ← mul_assoc, show (-σ iStar) * (-σ iStar) = σ iStar * σ iStar by ring,
        isSignVector_mul_self hσ iStar, one_mul]
/-- **Remark 13 strengthening of Theorem 9 (cone-positive-definite + C4 form)**: under
`N.NoAutocatalysis`, `N.stoichMatrix ≠ 0`, `Part.IsCompatibleWith N`, `SatisfiesConePosDef`, and
`SatisfiesC4`, without assuming **C1** or **C3**, every active sign $\sigma$ of $\Gamma$ admits
a nonzero $\zeta$ with $\zeta_j \ge 0$ ($j \notin \mathcal{I}$) and $(B_\sigma \zeta)^T v = 0$ on
$\ker \Gamma$. -/
theorem theorem9_necessary_of_conePosDef_C4 {S R P K : Type*} [Finite S] [Fintype R]
    [DecidableEq R] [Fintype P] [DecidableEq P] {N : ReactionNetwork S R}
    (hAG1 : N.NoAutocatalysis) (hneΓ : N.stoichMatrix ≠ 0) (Part : OrderedConicPartition P R K)
    (C : Matrix K R ℝ) (hCompat : Part.IsCompatibleWith N)
    (hPosDef : SatisfiesConePosDef N Part C) (hC4 : SatisfiesC4 N Part C) {σ : S → ℝ}
    (hσ : IsActiveSign N.stoichMatrix σ) :
    ∃ ζ : R → ℝ,
      signConstraintDiag N σ *ᵥ ζ ≠ 0 ∧ ζ ≠ 0 ∧ (∀ j ∉ N.inflowReactions, 0 ≤ ζ j) ∧
      ∀ v : R → ℝ, N.stoichMatrix *ᵥ v = 0 → (signConstraintDiag N σ *ᵥ ζ) ⬝ᵥ v = 0 := by
  classical obtain ⟨hσ_sign, r₀, hr₀⟩ := (isActiveSign_def N.stoichMatrix σ).mp hσ
  have hH_nz : ∀ p, Part.H p ≠ 0 := ((isValidPartitionMatrix_def Part.H).mp Part.valid_H).2.1
  obtain ⟨r₁, hr₁U, hr₁_nz⟩ := exists_mem_open_forall_dotProduct_ne isOpen_interior ⟨r₀, hr₀⟩
    (Finset.univ : Finset P) Part.H (fun _ ↦ 0) fun p _ ↦ hH_nz p
  let σ_h : P → ℝ := fun p ↦ if 0 < (Part.H *ᵥ r₁) p then 1 else -1
  have hσ_h : IsSignVector σ_h := (isSignVector_def _).mpr fun p ↦ by
    dsimp [σ_h]; split_ifs <;> simp
  have hr₁_int_h : r₁ ∈ interior (signCone Part.H σ_h) :=
    (mem_interior_signCone_iff hH_nz hσ_h).mpr fun p ↦ by
      dsimp [σ_h]; split_ifs with hp
      exacts [by simpa using hp,
        by linarith [lt_of_le_of_ne (not_lt.mp hp) (hr₁_nz p (Finset.mem_univ p))]]
  obtain ⟨q, hq_eq⟩ := (Part.active_iff σ_h).mp ((isActiveSign_def Part.H σ_h).mpr ⟨hσ_h, r₁,
    hr₁_int_h⟩)
  have hr₁_q : r₁ ∈ interior (Part.cone q) := by rw [Part.cone_def, hq_eq]; exact hr₁_int_h
  have hr₁_s : ∀ i : S, N.stoichMatrix i ≠ 0 → 0 < σ i * (N.stoichMatrix *ᵥ r₁) i :=
    fun i hi ↦ pos_stoich_of_mem_interior_signCone hσ_sign hr₁U hi
  have hΓr₁_nz : N.stoichMatrix *ᵥ r₁ ≠ 0 := by
    obtain ⟨⟨i₀, hi₀⟩⟩ := (nonempty_stoichNonZeroRows_iff N).mpr hneΓ
    intro h0; have hlt := hr₁_s i₀ hi₀; simp [h0] at hlt
  let c : R → ℝ := fullCoeff C q
  have hc_nz : c ≠ 0 := fun h0 ↦ hΓr₁_nz ((fullCoeff_dotProduct_eq_zero_iff_of_conePosDef hPosDef
    (interior_subset hr₁_q)).mp (by simp [c, h0]))
  obtain ⟨hζ_nn, hmul_eq⟩ := signConstraint_factor_of_c4 hσ_sign fun {i j} hij hcj ↦
    reactant_sign_prod_nonpos_of_c4 (Part.cone_def q ▸ interior_subset hr₁_q) hσ_sign hr₁_s
      (hasConsistentReactantSigns_fullCoeff ((satisfiesC4_def N Part C).mp hC4).1 q)
      (fun i' hi' ↦ let ⟨lam, hnn, _, heq⟩ := ((satisfiesC4_def N Part C).mp hC4).2 q i' hi'
        ⟨lam, hnn, heq⟩) hij hcj fun h0 ↦ (stoichMatrix_neg_of_alpha hAG1 hij).ne (congrFun h0 j)
  have hBc_nz : (fun j ↦ signConstraintVec N σ j * (signConstraintVec N σ j * c j)) ≠ 0 := by
    rwa [hmul_eq]
  refine ⟨fun j ↦ signConstraintVec N σ j * c j,
    by simpa [signConstraintDiag_mulVec_apply] using hBc_nz,
    fun hζ0 ↦ hBc_nz (funext fun j ↦ by
      have hj := congrFun hζ0 j; dsimp at hj ⊢; rw [hj, mul_zero]),
    hζ_nn, fun v hΓv ↦ ?_⟩
  rw [signConstraintDiag_mulVec_apply, hmul_eq]
  exact (fullCoeff_dotProduct_eq_zero_iff_of_conePosDef hPosDef
    (mem_cone_of_compatible_mulVec_zero hCompat hΓv q)).mpr hΓv
/-- **Theorem 9 (`Theorem \ref{th.necessary}`)**: if $\mathscr{N}_\Gamma \in \mathscr{P}$ under
**AG1--AG2**, then for every active sign $\sigma$ of $\Gamma$, there exists $\zeta \ne 0$ with
$\zeta_j \ge 0$ for non-inflow reactions $j \notin \mathcal{I}$ such that $B_\sigma \zeta \ne 0$
and $(B_\sigma \zeta)^T v = 0$ for all $v \in \ker \Gamma$. -/
theorem theorem9_necessary {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
    {N : ReactionNetwork S R} (hN : N.IsWellPosedNetwork) (hP : InPWLRClass N)
    {σ : S → ℝ} (hσ : IsActiveSign N.stoichMatrix σ) :
    ∃ ζ : R → ℝ,
      signConstraintDiag N σ *ᵥ ζ ≠ 0 ∧ ζ ≠ 0 ∧ (∀ j ∉ N.inflowReactions, 0 ≤ ζ j) ∧
      ∀ v : R → ℝ, N.stoichMatrix *ᵥ v = 0 → (signConstraintDiag N σ *ᵥ ζ) ⬝ᵥ v = 0 := by
  obtain ⟨p, halfM, Part, C, Vtilde, hFam⟩ := (inPWLRClass_def N).mp hP
  have hCompat := ((isPWLRLyapunovForFamily_def N Part C Vtilde).mp hFam).1
  have hneΓ : N.stoichMatrix ≠ 0 := fun h0 ↦ by
    obtain ⟨⟨p₀⟩, hH_nz, -⟩ := (isValidPartitionMatrix_def Part.H).mp Part.valid_H
    have hHr := (((Part.isCompatibleWith_def N).mp hCompat) (Part.H p₀)).mpr (by simp [h0])
    linarith [dotProduct_self_pos (hH_nz p₀), show Part.H p₀ ⬝ᵥ Part.H p₀ = 0 from congrFun hHr p₀]
  exact theorem9_necessary_of_conePosDef_C4 ((N.isWellPosedNetwork_def.mp hN).1) hneΓ Part C
    hCompat (satisfiesConePosDef_of_isPWLR hFam)
    (satisfiesC4_of_isPWLR ((N.isWellPosedNetwork_def.mp hN).1) hFam) hσ
/-- **Theorem 9 (Matrix-Basis Form, `Theorem \ref{th.necessary}`)**: for any matrix $U$ whose
columns span $\ker \Gamma$, $(B_\sigma \zeta)^T U = 0$ (equivalently $U^T B_\sigma \zeta = 0$). -/
theorem theorem9_necessary_basis {S R K₀ : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    [DecidableEq R] [Fintype K₀] {N : ReactionNetwork S R} (hN : N.IsWellPosedNetwork)
    (hP : InPWLRClass N) {σ : S → ℝ} (hσ : IsActiveSign N.stoichMatrix σ)
    (U : Matrix R K₀ ℝ) (hU : ∀ v : R → ℝ, N.stoichMatrix *ᵥ v = 0 ↔ v ∈ Set.range U.mulVecLin) :
    ∃ ζ : R → ℝ,
      signConstraintDiag N σ *ᵥ ζ ≠ 0 ∧ ζ ≠ 0 ∧ (∀ j ∉ N.inflowReactions, 0 ≤ ζ j) ∧
      (signConstraintDiag N σ *ᵥ ζ) ᵥ* U = 0 ∧ Uᵀ *ᵥ (signConstraintDiag N σ *ᵥ ζ) = 0 := by
  classical let _ := Classical.decEq K₀
  obtain ⟨ζ, hB, hζ, hnn, hker⟩ := theorem9_necessary hN hP hσ
  have hcol : ∀ k₀ : K₀, (signConstraintDiag N σ *ᵥ ζ) ⬝ᵥ (U *ᵥ Pi.single k₀ (1 : ℝ)) = 0 :=
    fun k₀ ↦ hker _ ((hU _).mpr ⟨Pi.single k₀ 1, rfl⟩)
  refine ⟨ζ, hB, hζ, hnn, funext fun k₀ ↦ ?_, funext fun k₀ ↦ ?_⟩
  · simpa [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.single_apply] using hcol k₀
  · simpa [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.single_apply, mul_comm] using
      hcol k₀
/-- **Theorem 9 (Indexed `stoichSignPartition` Form, `k = 1..m_s/2`)**: applies
`theorem9_necessary` to each positive-half chamber `Sum.inl k` of `stoichSignPartition`. -/
theorem theorem9_necessary_stoichSignPartition {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R] {N : ReactionNetwork S R} (hN : N.IsWellPosedNetwork)
    (hP : InPWLRClass N) (hne : Nonempty (stoichNonZeroRows N))
    (k : Fin (stoichSignPartitionHalfCount (N.isWellPosedNetwork_def.mp hN).2 hne)) :
    let σ := stoichSignExtend N
      ((stoichSignPartition (N.isWellPosedNetwork_def.mp hN).2 hne).signOf (Sum.inl k))
    ∃ ζ : R → ℝ,
      signConstraintDiag N σ *ᵥ ζ ≠ 0 ∧ ζ ≠ 0 ∧ (∀ j ∉ N.inflowReactions, 0 ≤ ζ j) ∧
      ∀ v : R → ℝ, N.stoichMatrix *ᵥ v = 0 → (signConstraintDiag N σ *ᵥ ζ) ⬝ᵥ v = 0 := by
  let part := stoichSignPartition (N.isWellPosedNetwork_def.mp hN).2 hne
  exact theorem9_necessary hN hP
    ((isActiveSign_stoichSignExtend_iff N (part.isSignVector_signOf (Sum.inl k))).mpr
      ((stoichSignPartition_H (N.isWellPosedNetwork_def.mp hN).2 hne) ▸
        part.isActiveSign_signOf (Sum.inl k)))
/-- **Corollary 10 (`Corollary \ref{cor.criticalSiphon}`)**: under **AG1--AG2**, any CRN
possessing a critical deadlock $P$ cannot lie in $\mathscr{P}$ (admits no PWLR Lyapunov function
for $\mathscr{N}_\Gamma$). -/
theorem corollary10_criticalDeadlock {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    {N : ReactionNetwork S R} (hN : N.IsWellPosedNetwork)
    (hdead : ∃ P : Set S, N.IsCriticalDeadlock P) : ¬ InPWLRClass N := by
  classical let _ := Fintype.ofFinite (stoichNonZeroRows N); intro hP; obtain ⟨P, hP_cd⟩ := hdead
  let _ : DecidablePred (· ∈ P) := Classical.decPred _; let _ := Classical.decEq R
  have hP_out := ((N.isDeadlock_def P).mp ((N.isCriticalDeadlock_def P).mp hP_cd).1).2
  have hex_pos : ∃ r : R → ℝ, ∀ i ∈ P, 0 < (N.stoichMatrix *ᵥ r) i := by
    let Psub := {i : S // i ∈ P}; let D : Matrix Psub R ℝ := Matrix.of fun i ↦ -N.stoichMatrix i.1
    by_contra hno; push Not at hno
    have hno_le : ¬ ∃ r : R → ℝ, D *ᵥ r ≤ fun _ ↦ -1 := fun ⟨r, hr⟩ ↦
      let ⟨i, hiP, hle⟩ := hno r
      by have hri := hr ⟨i, hiP⟩; change (-N.stoichMatrix i) ⬝ᵥ r ≤ -1 at hri
         rw [neg_dotProduct] at hri; change -((N.stoichMatrix *ᵥ r) i) ≤ -1 at hri; linarith
    rw [Matrix.exists_mulVec_le_iff_not_exists_dual, not_not] at hno_le
    obtain ⟨w, hw_nn, hDw, hwd⟩ := hno_le
    let c : S → ℝ := fun i ↦ if hi : i ∈ P then w ⟨i, hi⟩ else 0
    have hc_nn : ∀ i, 0 ≤ c i := fun i ↦ by
      dsimp [c]; split_ifs with hi; exacts [hw_nn ⟨i, hi⟩, le_rfl]
    have hsum_pos : 0 < ∑ i : Psub, w i := by
      have hwd' : ∑ i : Psub, w i * (-1) < 0 := hwd
      simpa [dotProduct, mul_neg, mul_one, Finset.sum_neg_distrib] using hwd'
    obtain ⟨⟨i₀, hi₀⟩, hwi₀⟩ : ∃ i : Psub, 0 < w i := by
      by_contra h0; push Not at h0
      linarith [Finset.sum_nonpos (s := (Finset.univ : Finset Psub)) fun i _ ↦ h0 i]
    have hc_vecMul : c ᵥ* N.stoichMatrix = 0 := by
      ext j; have hDwj : (Dᵀ *ᵥ w) j = 0 := congrFun hDw j
      have h1 : ∑ i : S, c i * N.stoichMatrix i j =
          ∑ i ∈ Finset.univ.filter (· ∈ P), c i * N.stoichMatrix i j := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [c]; split_ifs <;> simp
      rw [← Finset.sum_coe_sort (Finset.univ.filter (· ∈ P))] at h1
      have h2 : ∑ i : {x : S // x ∈ Finset.univ.filter (· ∈ P)}, c i.1 * N.stoichMatrix i.1 j =
          ∑ i : Psub, w i * N.stoichMatrix i.1 j :=
        Fintype.sum_equiv (Equiv.subtypeEquivRight (by simp)) _ _ fun i ↦ by
          dsimp only [c]; split_ifs with h; exacts [rfl, absurd (Finset.mem_filter.mp i.2).2 h]
      have hD_eq : (Dᵀ *ᵥ w) j = -(c ᵥ* N.stoichMatrix) j := by
        change ∑ i : Psub, (-N.stoichMatrix i.1 j) * w i = -(∑ i : S, c i * N.stoichMatrix i j)
        rw [h1, h2, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [Pi.zero_apply]; linarith
    exact ((N.isCriticalSpeciesSet_def P).mp ((N.isCriticalDeadlock_def P).mp hP_cd).2)
      ⟨c, (N.isConservationLaw_def c).mpr ⟨(isSemipositive_def c).mpr ⟨hc_nn, i₀, by
        dsimp [c]; simp [hi₀, hwi₀]⟩, hc_vecMul⟩, fun i hi ↦ by
          rw [mem_vecSupport_iff] at hi; by_contra hnot; exact hi (by dsimp [c]; simp [hnot])⟩
  obtain ⟨r₀, hr₀⟩ := hex_pos
  obtain ⟨r₁, hr₁U, hr₁_nz⟩ := exists_mem_open_forall_dotProduct_ne
    (isOpen_biInter_finset fun i (_ : i ∈ Finset.univ.filter (· ∈ P)) ↦
      isOpen_lt continuous_const (continuous_const.dotProduct continuous_id))
    ⟨r₀, Set.mem_iInter₂.mpr fun i hi ↦ hr₀ i (Finset.mem_filter.mp hi).2⟩
    (Finset.univ : Finset (stoichNonZeroRows N)) (fun i ↦ N.stoichMatrix i.1) (fun _ ↦ 0)
    fun i _ ↦ i.2
  let σ : S → ℝ := fun i ↦ if i ∈ P then 1 else if 0 < (N.stoichMatrix *ᵥ r₁) i then 1 else -1
  have hσ_sign : IsSignVector σ :=
    (isSignVector_def σ).mpr fun i ↦ by dsimp [σ]; split_ifs <;> simp
  have hr₁_pos : ∀ i : stoichNonZeroRows N, 0 < σ i.1 * (N.stoichMatrix *ᵥ r₁) i.1 := fun i ↦ by
    dsimp [σ]; split_ifs with hiP hpos
    · rw [one_mul]
      exact Set.mem_iInter₂.mp hr₁U i.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiP⟩)
    · simpa using hpos
    · linarith [lt_of_le_of_ne (not_lt.mp hpos) (hr₁_nz i (Finset.mem_univ i))]
  have hσ_act : IsActiveSign N.stoichMatrix σ := (isActiveSign_def N.stoichMatrix σ).mpr
    ⟨hσ_sign, r₁, mem_interior.mpr ⟨
      ⋂ i : stoichNonZeroRows N, {r : R → ℝ | 0 < σ i.1 * (N.stoichMatrix *ᵥ r) i.1},
      fun r hr ↦ mem_signCone_iff.mpr fun i ↦ by
        by_cases hi : N.stoichMatrix i = 0
        · change 0 ≤ σ i * (N.stoichMatrix i ⬝ᵥ r); simp [hi]
        · exact (Set.mem_iInter.mp hr ⟨i, hi⟩).le,
      isOpen_iInter_of_finite fun i ↦
        isOpen_lt continuous_const
          (continuous_const.mul (continuous_const.dotProduct continuous_id)),
      Set.mem_iInter.mpr hr₁_pos⟩⟩
  have hinflow_empty : N.inflowReactions = ∅ := by
    ext j; simp only [ReactionNetwork.mem_inflowReactions_iff, Set.mem_empty_iff_false, iff_false]
    obtain ⟨i, -, hij⟩ := N.mem_outputReactions_iff.mp (hP_out ▸ Set.mem_univ j)
    exact Set.nonempty_iff_ne_empty.mp ⟨i, N.mem_reactantsOf_iff.mpr hij⟩
  have hB_nonpos : ∀ j : R, signConstraintVec N σ j ≤ 0 := fun j ↦ by
    by_cases hmix : ∃ i₁ ∈ N.reactantsOf j, ∃ i₂ ∈ N.reactantsOf j, σ i₁ * σ i₂ < 0
    · rw [signConstraintVec_of_mixed_signs hmix]
    · obtain ⟨iStar, hiStarP, hiStar_al⟩ := N.mem_outputReactions_iff.mp (hP_out ▸ Set.mem_univ j)
      rw [signConstraintVec_of_consistent_signs hσ_sign (N.mem_reactantsOf_iff.mpr hiStar_al)
        (fun i₁ hi₁ i₂ hi₂ ↦ by_contra fun hlt ↦ hmix ⟨i₁, hi₁, i₂, hi₂, not_le.mp hlt⟩),
        show σ iStar = 1 by dsimp [σ]; simp [hiStarP]]; norm_num
  obtain ⟨ζ, hBζ_nz, -, hζ_nn, hBζ_ker⟩ := theorem9_necessary hN hP hσ_act
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hBζ_nz
  have hBζ_nn : ∀ j : R, (signConstraintDiag N σ *ᵥ ζ) j ≤ 0 := fun j ↦ by
    rw [signConstraintDiag_mulVec_apply]
    exact mul_nonpos_of_nonpos_of_nonneg (hB_nonpos j)
      (hζ_nn j (by rw [hinflow_empty]; exact Set.notMem_empty j))
  obtain ⟨v, hv_pos, hΓv⟩ :=
    (N.hasPositiveFluxInKer_def).mp (N.isWellPosedNetwork_def.mp hN).2
  have hsum_neg : (signConstraintDiag N σ *ᵥ ζ) ⬝ᵥ v < 0 := by
    change ∑ j : R, (signConstraintDiag N σ *ᵥ ζ) j * v j < 0
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    linarith [mul_neg_of_neg_of_pos (lt_of_le_of_ne (hBζ_nn j₀) hj₀) (hv_pos j₀),
      Finset.sum_nonpos (s := Finset.univ.erase j₀) fun j _ ↦
        mul_nonpos_of_nonpos_of_nonneg (hBζ_nn j) (hv_pos j).le]
  linarith [hBζ_ker v hΓv]

end Papers.arxiv_1407_0662
