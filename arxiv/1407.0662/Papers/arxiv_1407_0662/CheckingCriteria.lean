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
public import Papers.arxiv_1407_0662.ConvexCheckingAndAlg
public import PaperLib.Optimization.IntegerProgramming.Basic

/-!
# Section III.C: Checking Criteria for Continuous and Convex PWLR Lyapunov Functions

Formalizes Section III.C (`Theorem \ref{th.checkcont}`) of M. A. Al-Radhawi and D. Angeli
(`arXiv:1407.0662v2`): necessity of **C1**, `SatisfiesConePosDef`, **C2**, **C3**, and **C4**;
sharp sufficiency and equivalence using `SatisfiesConePosDef`; characterization of convexity via
`SatisfiesC3Convex` and identity $\tilde{V}(r) = \|C r\|_\infty$; and the 4-species counterexample
showing that **C2** ($\ker C = \ker \Gamma$) alone does not guarantee cone-wise positive
definiteness for nonconvex continuous PWLR candidates.
-/

public section

namespace Papers.arxiv_1407_0662

open Filter Matrix Set Topology

/-! ## 1. Auxiliary Cone-Wise Farkas and Positivity Helpers -/

private lemma isSignVector_ne_zero {P : Type*} {σ : P → ℝ} (hσ : IsSignVector σ) (i : P) :
    σ i ≠ 0 := by rcases (isSignVector_def σ).mp hσ i with h | h <;> norm_num [h]

private lemma isSignVector_eq_neg_of_ne {P : Type*} {σ₁ σ₂ : P → ℝ} (h₁ : IsSignVector σ₁)
    (h₂ : IsSignVector σ₂) {i : P} (hne : σ₁ i ≠ σ₂ i) : σ₁ i = -σ₂ i := by
  rcases (isSignVector_def σ₁).mp h₁ i with a | a <;>
    rcases (isSignVector_def σ₂).mp h₂ i with b | b <;>
    first | exact absurd (a.trans b.symm) hne | norm_num [a, b]

private lemma mulVec_row_smul' {P R : Type*} [Fintype R] {H : Matrix P R ℝ} {i₁ i₂ : P} {c : ℝ}
    (h : H i₂ = c • H i₁) (r : R → ℝ) : (H *ᵥ r) i₂ = c * (H *ᵥ r) i₁ :=
  show H i₂ ⬝ᵥ r = c * (H i₁ ⬝ᵥ r) from by rw [h, smul_dotProduct, smul_eq_mul]

private lemma shift_mem_posOrthant' {R : Type*} [Finite R]
    (r : R → ℝ) {v : R → ℝ} (hv : v ∈ posOrthant R) :
    ∃ t : ℝ, 0 < t ∧ r + t • v ∈ posOrthant R := by
  let _ := Fintype.ofFinite R
  let f : R → ℝ := fun j ↦ max (-r j / v j) 0
  have hsum : 0 ≤ ∑ j : R, f j := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  refine ⟨1 + ∑ j : R, f j, by linarith, fun j ↦ ?_⟩
  have hle := Finset.single_le_sum (f := f) (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ j)
  have hmul : -r j < (1 + ∑ j' : R, f j') * v j :=
    (div_lt_iff₀ (hv j)).mp (by linarith [le_max_left (-r j / v j) 0])
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith

private lemma realize_posOrthant_point {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    (N : ReactionNetwork S R) {r : R → ℝ} (hr : r ∈ posOrthant R) :
    ∃ (R_rate : (S → ℝ) → (R → ℝ)) (x : S → ℝ),
      IsAdmissibleKinetics N R_rate ∧ x ∈ posOrthant S ∧ R_rate x = r := by
  let D₀ : Matrix R S ℝ := Matrix.of fun j i ↦ if 0 < N.alpha i j then 1 else 0
  have hD₀_pos : ∀ i j, 0 < N.alpha i j → 0 < D₀ j i := fun i j h ↦ by simp [D₀, h]
  have hD₀_zero : ∀ i j, N.alpha i j = 0 → D₀ j i = 0 := fun i j h ↦ by simp [D₀, h]
  obtain ⟨R_rate, x, hAdm, hx, hRx, -⟩ :=
    exists_admissibleKinetics_with_rate_and_jacobian N hr hD₀_pos hD₀_zero
  exact ⟨R_rate, x, hAdm, hx, hRx⟩

private lemma add_smul_mem_cone_inter_posOrthant {P R K : Type*} [Fintype R]
    {Part : OrderedConicPartition P R K} {q : K ⊕ K} {r r₀ : R → ℝ}
    (hr : r ∈ Part.cone q) (hr_nn : r ∈ nonnegOrthant R)
    (hr₀ : r₀ ∈ Part.cone q) (hr₀_pos : r₀ ∈ posOrthant R) {t : ℝ} (ht : 0 < t) :
    r + t • r₀ ∈ Part.cone q ∧ r + t • r₀ ∈ posOrthant R := by
  refine ⟨Part.mem_cone_iff.mpr fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add]
    exact add_nonneg (Part.mem_cone_iff.mp hr i)
      (by rw [← mul_assoc, mul_comm _ t, mul_assoc]
          exact mul_nonneg ht.le (Part.mem_cone_iff.mp hr₀ i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (hr_nn j) (mul_pos ht (hr₀_pos j))

private lemma dotProduct_nonpos_of_posOrthant_cone {P R K : Type*} [Finite P] [Fintype R]
    {Part : OrderedConicPartition P R K} {q : K ⊕ K} (u : R → ℝ)
    (hpos : ∀ y ∈ Part.cone q, y ∈ posOrthant R → u ⬝ᵥ y ≤ 0)
    {r : R → ℝ} (hr : r ∈ Part.cone q) (hr_nn : r ∈ nonnegOrthant R) : u ⬝ᵥ r ≤ 0 := by
  obtain ⟨r₀, hr₀_int, hr₀_pos⟩ := Part.interior_cone_inter_posOrthant_nonempty q
  have hlin : ∀ t : ℝ, 0 < t → u ⬝ᵥ r + t * (u ⬝ᵥ r₀) ≤ 0 := fun t ht ↦ by
    have ⟨h1, h2⟩ := add_smul_mem_cone_inter_posOrthant hr hr_nn (interior_subset hr₀_int)
      hr₀_pos ht
    simpa [dotProduct_add, dotProduct_smul, smul_eq_mul] using hpos _ h1 h2
  by_contra hgt; push Not at hgt
  let t : ℝ := (u ⬝ᵥ r) / (2 * (|u ⬝ᵥ r₀| + 1))
  have hden : 0 < 2 * (|u ⬝ᵥ r₀| + 1) := by positivity
  have ht_pos : 0 < t := div_pos hgt hden
  have h1 := hlin t ht_pos
  have hbd : t * (u ⬝ᵥ r₀) ≥ -((u ⬝ᵥ r) / 2) := by
    have hab : -(|u ⬝ᵥ r₀| + 1) ≤ u ⬝ᵥ r₀ := by linarith [neg_le_abs (u ⬝ᵥ r₀)]
    have hmul := mul_le_mul_of_nonneg_left hab ht_pos.le
    have hsimp : t * -(|u ⬝ᵥ r₀| + 1) = -((u ⬝ᵥ r) / 2) := by
      dsimp [t]; field_simp
    linarith
  linarith

private lemma conic_span_of_nonneg_on_cone_inter_nonneg {P R K : Type*} [Fintype P] [Fintype R]
    (Part : OrderedConicPartition P R K) (q : K ⊕ K) {v : R → ℝ}
    (hv_pos : v ∈ posOrthant R) (hHv : Part.H *ᵥ v = 0)
    (c : R → ℝ) (hcv : c ⬝ᵥ v = 0)
    (hnonneg : ∀ r ∈ Part.cone q, r ∈ nonnegOrthant R → 0 ≤ c ⬝ᵥ r) :
    ∃ ξ : P → ℝ, (∀ i, 0 ≤ ξ i) ∧ c = ∑ i : P, ξ i • (Part.signOf q i • Part.H i) := by
  classical
  let A : Matrix (P ⊕ R) R ℝ := Matrix.of fun idx ↦
    match idx with
    | Sum.inl i => -(Part.signOf q i • Part.H i)
    | Sum.inr j => -(Pi.single j (1 : ℝ))
  have himp : ∀ r : R → ℝ, A *ᵥ r ≤ 0 → (-c) ⬝ᵥ r ≤ 0 := fun r hAr ↦ by
    have hr_cone : r ∈ Part.cone q := Part.mem_cone_iff.mpr fun i ↦ by
      have hi : (-(Part.signOf q i • Part.H i)) ⬝ᵥ r ≤ 0 := hAr (Sum.inl i)
      rw [neg_dotProduct, smul_dotProduct, smul_eq_mul] at hi
      change 0 ≤ Part.signOf q i * (Part.H i ⬝ᵥ r); linarith
    have hr_nn : r ∈ nonnegOrthant R := fun j ↦ by
      have hj : (-(Pi.single j (1 : ℝ))) ⬝ᵥ r ≤ 0 := hAr (Sum.inr j)
      rw [neg_dotProduct, single_dotProduct, one_mul] at hj; linarith
    rw [neg_dotProduct]; linarith [hnonneg r hr_cone hr_nn]
  obtain ⟨u, hu_nn, hAu⟩ := (A.farkas_homogeneous (-c)).mpr himp
  let ξ : P → ℝ := fun i ↦ u (Sum.inl i)
  let e : R → ℝ := fun j ↦ u (Sum.inr j)
  have heq : c = (∑ i : P, ξ i • (Part.signOf q i • Part.H i)) + e := by
    ext j; have hj := congrFun hAu j
    simp only [A, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Fintype.sum_sum_type, Pi.neg_apply, neg_mul, Pi.smul_apply,
      smul_eq_mul, Finset.sum_apply, Pi.add_apply] at hj ⊢
    have he_sum : ∑ j' : R, -((Pi.single j' (1 : ℝ) : R → ℝ) j * u (Sum.inr j')) = -e j := by
      rw [Finset.sum_eq_single j]
      · simp [e]
      · intro j' _ hj'; simp [Pi.single_eq_of_ne hj'.symm]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hp_sum : ∑ i : P, -(Part.signOf q i * Part.H i j * u (Sum.inl i)) =
        -(∑ i : P, ξ i * (Part.signOf q i * Part.H i j)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp [ξ]; ring
    rw [hp_sum, he_sum] at hj
    linarith
  have hev : e ⬝ᵥ v = 0 := by
    have hdot := congrArg (· ⬝ᵥ v) heq
    rw [add_dotProduct, sum_dotProduct, hcv] at hdot
    have hH : ∑ i : P, (ξ i • (Part.signOf q i • Part.H i)) ⬝ᵥ v = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        have hi : Part.H i ⬝ᵥ v = 0 := congrFun hHv i
        simp [hi]
    linarith
  have he_zero : e = 0 := by
    ext j
    have hsum0 : ∑ j' : R, e j' * v j' = 0 := hev
    have hterm : e j * v j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
        mul_nonneg (hu_nn (Sum.inr j')) (hv_pos j').le).mp hsum0 j (Finset.mem_univ j)
    exact (mul_eq_zero.mp hterm).resolve_right (hv_pos j).ne'
  exact ⟨ξ, fun i ↦ hu_nn (Sum.inl i), by rw [heq, he_zero, add_zero]⟩

private lemma hasConsistentReactantSigns_neg' {S R : Type*} {N : ReactionNetwork S R} {c : R → ℝ}
    (h : HasConsistentReactantSigns N c) : HasConsistentReactantSigns N (-c) := by
  rw [hasConsistentReactantSigns_def] at h ⊢; intro i hi j₁ hj₁ j₂ hj₂
  simp only [mem_activeReactantSpecies_iff, mem_activeReactantReactions_iff, Pi.neg_apply,
    neg_ne_zero] at hi hj₁ hj₂
  simpa [Pi.neg_apply, realSign_neg] using h i (mem_activeReactantSpecies_iff.mpr hi)
    j₁ (mem_activeReactantReactions_iff.mpr hj₁) j₂ (mem_activeReactantReactions_iff.mpr hj₂)

private lemma commonReactantSign_neg' {S R : Type*} {N : ReactionNetwork S R} {c : R → ℝ}
    (hcons : HasConsistentReactantSigns N c) (i : S) :
    commonReactantSign N (-c) i = -commonReactantSign N c i := by
  by_cases hi : i ∈ activeReactantSpecies N c
  · obtain ⟨j, hj_ne, hj_pos⟩ := mem_activeReactantSpecies_iff.mp hi
    rw [commonReactantSign_eq_realSign (hasConsistentReactantSigns_neg' hcons)
        (mem_activeReactantReactions_iff.mpr ⟨neg_ne_zero.mpr hj_ne, hj_pos⟩),
      commonReactantSign_eq_realSign hcons (mem_activeReactantReactions_iff.mpr ⟨hj_ne, hj_pos⟩),
      Pi.neg_apply, realSign_neg]
  · rw [commonReactantSign_of_not_mem (by simpa [mem_activeReactantSpecies_iff] using hi),
      commonReactantSign_of_not_mem hi, neg_zero]

private lemma fullCoeff_dotProduct_kerH_eq_zero {P R K : Type*} [Fintype R]
    (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ) {Vtilde : (R → ℝ) → ℝ}
    (hV : IsContinuousPWL Part C Vtilde) {u : R → ℝ} (hu : Part.H *ᵥ u = 0) (k : K) :
    fullCoeff C (Sum.inl k) ⬝ᵥ u = 0 ∧ Vtilde u = 0 := by
  have hu_inl : u ∈ Part.cone (Sum.inl k) := Part.mem_cone_iff.mpr fun i ↦ by simp [hu]
  have hu_inr : u ∈ Part.cone (Sum.inr k) := Part.mem_cone_iff.mpr fun i ↦ by simp [hu]
  have h1 := ((isContinuousPWL_def Part C Vtilde).mp hV).2 (Sum.inl k) u hu_inl
  have h2 := ((isContinuousPWL_def Part C Vtilde).mp hV).2 (Sum.inr k) u hu_inr
  rw [fullCoeff_inl] at h1
  rw [fullCoeff_inr, neg_dotProduct] at h2
  have h0 : C k ⬝ᵥ u = 0 := by linarith
  have h0' : fullCoeff C (Sum.inl k) ⬝ᵥ u = 0 := by rw [fullCoeff_inl]; exact h0
  exact ⟨h0', h1.trans h0⟩

private lemma realSign_mul_abs' (a : ℝ) : realSign a * |a| = a := by
  rcases lt_trichotomy 0 a with h | rfl | h
  · rw [realSign_of_pos h, abs_of_pos h, one_mul]
  · simp
  · rw [realSign_of_neg h, abs_of_neg h]; ring

/-! ## 2. Theorem 4 (`\ref{th.checkcont}`): Necessity, Sharp Sufficiency, and Convexity -/

/-- **Theorem 4 (Necessity of C1, `Theorem \ref{th.checkcont}`)**: every PWLR Lyapunov function
for $\mathscr{N}_\Gamma$ satisfies **C1**. -/
theorem theorem4_c1_of_isPWLRLyapunovForFamily {S R P K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype P] [Fintype K]
    {N : ReactionNetwork S R} (hN : N.IsWellPosedNetwork)
    {Part : OrderedConicPartition P R K} {C : Matrix K R ℝ} {Vtilde : (R → ℝ) → ℝ}
    (hLyap : IsPWLRLyapunovForFamily N Part C Vtilde) : SatisfiesC1 Part C := by
  classical
  obtain ⟨hComp, hCont, hFam⟩ := (isPWLRLyapunovForFamily_def N Part C Vtilde).mp hLyap
  obtain ⟨v, hv_pos, hΓv⟩ := N.hasPositiveFluxInKer_def.mp (N.isWellPosedNetwork_def.mp hN).2
  have hHv : Part.H *ᵥ v = 0 := ((Part.isCompatibleWith_def N).mp hComp v).mpr hΓv
  rw [satisfiesC1_iff_sum]; intro k
  have hCv : C k ⬝ᵥ v = 0 := (fullCoeff_dotProduct_kerH_eq_zero Part C hCont hHv k).1
  have hnonneg : ∀ r ∈ Part.cone (Sum.inl k), r ∈ nonnegOrthant R → 0 ≤ C k ⬝ᵥ r :=
    fun r hr hr_nn ↦ by
      have hle := dotProduct_nonpos_of_posOrthant_cone (-C k) (fun y hy hy_pos ↦ by
        obtain ⟨R_rate, x, hAdm, hx, hRx⟩ := realize_posOrthant_point N hy_pos
        have hy_nn := (hFam R_rate hAdm).nonneg x (posOrthant_subset_nonnegOrthant S hx)
        have hV := ((isContinuousPWL_def Part C Vtilde).mp hCont).2 (Sum.inl k) y hy
        rw [hRx, hV, fullCoeff_inl] at hy_nn; rw [neg_dotProduct]; linarith) hr hr_nn
      rw [neg_dotProduct] at hle; linarith
  obtain ⟨ξ, hξ_nn, hCk_eq⟩ :=
    conic_span_of_nonneg_on_cone_inter_nonneg Part (Sum.inl k) hv_pos hHv (C k) hCv hnonneg
  have hξ_ne : ∃ i : P, 0 < ξ i := by
    by_contra hnone; push Not at hnone
    have hξ0 : ∀ i, ξ i = 0 := fun i ↦ le_antisymm (hnone i) (hξ_nn i)
    have hCk0 : C k = 0 := by simp [hCk_eq, hξ0]
    obtain ⟨r₀, hr₀_int, hr₀_pos⟩ := Part.interior_cone_inter_posOrthant_nonempty (Sum.inl k)
    have hopen : IsOpen (interior (Part.cone (Sum.inl k)) ∩ posOrthant R) :=
      isOpen_interior.inter (isOpen_posOrthant R)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds ⟨hr₀_int, hr₀_pos⟩)
    have hΓ0 : ∀ r ∈ Metric.ball r₀ ε, N.stoichMatrix *ᵥ r = 0 := fun r hr ↦ by
      have hr_mem := hball hr
      obtain ⟨R_rate, x, hAdm, hx, hRx⟩ := realize_posOrthant_point N hr_mem.2
      have hpd := (hFam R_rate hAdm).posDef x (posOrthant_subset_nonnegOrthant S hx)
      have hV := ((isContinuousPWL_def Part C Vtilde).mp hCont).2 (Sum.inl k) r
        (interior_subset hr_mem.1)
      rw [hRx, hV, fullCoeff_inl, hCk0, zero_dotProduct] at hpd
      exact hpd.mp rfl
    have hΓ_zero : N.stoichMatrix = 0 := by
      ext i j
      have h0 : (N.stoichMatrix *ᵥ r₀) i = 0 := congrFun (hΓ0 r₀ (Metric.mem_ball_self hε)) i
      let δ : ℝ := ε / 2
      have hsingle : r₀ + δ • Pi.single j (1 : ℝ) ∈ Metric.ball r₀ ε := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity)]
        have hle1 : ‖(Pi.single j (1 : ℝ) : R → ℝ)‖ ≤ 1 :=
          (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j' ↦ by by_cases h : j' = j <;> simp [h]
        calc δ * ‖(Pi.single j (1 : ℝ) : R → ℝ)‖ ≤ δ * 1 :=
            mul_le_mul_of_nonneg_left hle1 (by positivity)
          _ = ε / 2 := mul_one δ
          _ < ε := half_lt_self hε
      have h1 : (N.stoichMatrix *ᵥ (r₀ + δ • Pi.single j (1 : ℝ))) i = 0 :=
        congrFun (hΓ0 _ hsingle) i
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0,
        zero_add] at h1
      have hcol : (N.stoichMatrix *ᵥ Pi.single j (1 : ℝ)) i = N.stoichMatrix i j := by
        simp [Matrix.mulVec]
      rw [hcol] at h1
      exact (mul_eq_zero.mp h1).resolve_left (by positivity)
    obtain ⟨⟨i₀⟩, hH_rows, -⟩ := (isValidPartitionMatrix_def Part.H).mp Part.valid_H
    apply hH_rows i₀; ext j
    have hj := congrFun (((Part.isCompatibleWith_def N).mp hComp (Pi.single j 1)).mpr
      (by rw [hΓ_zero, Matrix.zero_mulVec])) i₀
    simpa [Matrix.mulVec] using hj
  exact ⟨ξ, (isSemipositive_def ξ).mpr ⟨hξ_nn, hξ_ne⟩, hCk_eq⟩

/-- **Theorem 4 (Necessity of `SatisfiesConePosDef`, `Theorem \ref{th.checkcont}`)**:
every PWLR Lyapunov function for $\mathscr{N}_\Gamma$ satisfies cone-wise positive
definiteness `C k ⬝ᵥ r = 0 ↔ Γ *ᵥ r = 0` on `Part.cone (Sum.inl k)`. -/
theorem theorem4_conePosDef_of_isPWLRLyapunovForFamily {S R P K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype K]
    {N : ReactionNetwork S R} (hN : N.IsWellPosedNetwork)
    {Part : OrderedConicPartition P R K} {C : Matrix K R ℝ} {Vtilde : (R → ℝ) → ℝ}
    (hLyap : IsPWLRLyapunovForFamily N Part C Vtilde) : SatisfiesConePosDef N Part C := by
  obtain ⟨hComp, hCont, hFam⟩ := (isPWLRLyapunovForFamily_def N Part C Vtilde).mp hLyap
  obtain ⟨v, hv_pos, hΓv⟩ := N.hasPositiveFluxInKer_def.mp (N.isWellPosedNetwork_def.mp hN).2
  have hHv : Part.H *ᵥ v = 0 := ((Part.isCompatibleWith_def N).mp hComp v).mpr hΓv
  rw [satisfiesConePosDef_def]; intro k r hr
  have hCv : C k ⬝ᵥ v = 0 := (fullCoeff_dotProduct_kerH_eq_zero Part C hCont hHv k).1
  obtain ⟨t, _, hr'⟩ := shift_mem_posOrthant' r hv_pos
  have hr'_cone : r + t • v ∈ Part.cone (Sum.inl k) := Part.mem_cone_iff.mpr fun i ↦ by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hHv, smul_zero, add_zero]
    exact Part.mem_cone_iff.mp hr i
  obtain ⟨R_rate, x, hAdm, hx, hRx⟩ := realize_posOrthant_point N hr'
  have hpd := (hFam R_rate hAdm).posDef x (posOrthant_subset_nonnegOrthant S hx)
  have hV := ((isContinuousPWL_def Part C Vtilde).mp hCont).2 (Sum.inl k) (r + t • v) hr'_cone
  rw [hRx, hV, fullCoeff_inl, dotProduct_add, dotProduct_smul, hCv, smul_zero, add_zero,
    Matrix.mulVec_add, Matrix.mulVec_smul, hΓv, smul_zero, add_zero] at hpd
  exact hpd

/-- **Theorem 4 (Necessity of C2, `Theorem \ref{th.checkcont}`)**: every PWLR Lyapunov function
for $\mathscr{N}_\Gamma$ satisfies $\ker C = \ker \Gamma$. -/
theorem theorem4_c2_of_isPWLRLyapunovForFamily {S R P K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Finite P] [Fintype K]
    {N : ReactionNetwork S R} (hN : N.IsWellPosedNetwork)
    {Part : OrderedConicPartition P R K} {C : Matrix K R ℝ} {Vtilde : (R → ℝ) → ℝ}
    (hLyap : IsPWLRLyapunovForFamily N Part C Vtilde) : SatisfiesC2 N C := by
  have hCone := theorem4_conePosDef_of_isPWLRLyapunovForFamily hN hLyap
  have hComp := ((isPWLRLyapunovForFamily_def N Part C Vtilde).mp hLyap).1
  rw [satisfiesC2_def]; intro r; refine ⟨fun hCr ↦ ?_, fun hΓr ↦ ?_⟩
  · obtain ⟨q, hq⟩ := Part.exists_mem_cone r
    cases q with
    | inl k => exact ((satisfiesConePosDef_def N Part C).mp hCone k r hq).mp (congrFun hCr k)
    | inr k =>
        have hnr : -r ∈ Part.cone (Sum.inl k) := by
          have := (Part.cone_swap (Sum.inr k)).symm; simp only [Sum.swap_inr] at this
          rw [← neg_neg r] at hq; exact (this ▸ hq : -r ∈ Part.cone (Sum.inl k))
        have hΓnr := ((satisfiesConePosDef_def N Part C).mp hCone k (-r) hnr).mp
          (by rw [dotProduct_neg, show C k ⬝ᵥ r = 0 from congrFun hCr k, neg_zero])
        simpa [Matrix.mulVec_neg] using hΓnr
  · have hHr : Part.H *ᵥ r = 0 := ((Part.isCompatibleWith_def N).mp hComp r).mpr hΓr
    ext k
    exact ((satisfiesConePosDef_def N Part C).mp hCone k r
      (Part.mem_cone_iff.mpr fun i ↦ by simp [hHr])).mpr hΓr

/-- **Theorem 4 (Necessity of C3, `Theorem \ref{th.checkcont}`)**: continuity of a PWL function
over `OrderedConicPartition` implies **C3**. -/
theorem theorem4_c3_of_isContinuousPWL {P R K : Type*} [Fintype P] [DecidableEq P] [Fintype R]
    {Part : OrderedConicPartition P R K} {C : Matrix K R ℝ} {Vtilde : (R → ℝ) → ℝ}
    (hV : IsContinuousPWL Part C Vtilde) : SatisfiesC3 Part C := by
  obtain ⟨-, hVcone⟩ := (isContinuousPWL_def Part C Vtilde).mp hV
  rw [satisfiesC3_def]; intro q j hj
  let s : P := switchedRow Part q j
  have hs_red : s ∈ reducedRows Part.H := switchedRow_mem_reducedRows hj
  have hs_neg : Part.signOf j s = -Part.signOf q s := signOf_switchedRow_eq_neg hj
  have hs_other : ∀ i ∈ reducedRows Part.H, i ≠ s → Part.signOf j i = Part.signOf q i :=
    fun i hi hne ↦ by
      by_contra hdiff
      exact hne (eq_switchedRow_of_mem_reducedRows hj hi fun h ↦ hdiff h.symm)
  obtain ⟨rq, hrq⟩ := Part.interior_cone_nonempty q
  obtain ⟨rj, hrj⟩ := Part.interior_cone_nonempty j
  have hrq_pos := Part.mem_interior_cone_iff.mp hrq
  have hrj_pos := Part.mem_interior_cone_iff.mp hrj
  let a : ℝ := Part.signOf q s * (Part.H *ᵥ rq) s
  let b : ℝ := -Part.signOf q s * (Part.H *ᵥ rj) s
  have ha_pos : 0 < a := hrq_pos s
  have hb_pos : 0 < b := by dsimp [b]; rw [← hs_neg]; exact hrj_pos s
  let t : ℝ := a / (a + b)
  have ht0 : 0 < t := div_pos ha_pos (add_pos ha_pos hb_pos)
  have ht1 : t < 1 := (div_lt_one (add_pos ha_pos hb_pos)).mpr (by linarith)
  let r₀ : R → ℝ := (1 - t) • rq + t • rj
  have hr₀_s : Part.H s ⬝ᵥ r₀ = 0 := by
    have hmul : Part.signOf q s * (Part.H *ᵥ r₀) s = 0 := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      have h1 : Part.signOf q s * ((1 - t) * (Part.H *ᵥ rq) s + t * (Part.H *ᵥ rj) s) =
          (1 - t) * a - t * b := by dsimp [a, b]; ring
      rw [h1]; dsimp [t]; have hab : a + b ≠ 0 := (add_pos ha_pos hb_pos).ne'; field_simp; ring
    exact (mul_eq_zero.mp hmul).resolve_left (isSignVector_ne_zero (Part.isSignVector_signOf q) s)
  let U : Set (R → ℝ) := ⋂ i ∈ (reducedRows Part.H).erase s,
    {r : R → ℝ | 0 < Part.signOf q i * (Part.H *ᵥ r) i}
  have hU_open : IsOpen U := isOpen_biInter_finset fun i _ ↦
    isOpen_lt continuous_const (continuous_const.mul (continuous_const.dotProduct continuous_id))
  have hr₀_U : r₀ ∈ U := mem_iInter₂.mpr fun i hi ↦ by
    obtain ⟨hne, hi_red⟩ := Finset.mem_erase.mp hi
    change 0 < Part.signOf q i * (Part.H *ᵥ ((1 - t) • rq + t • rj)) i
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have hq_i : 0 < Part.signOf q i * (Part.H *ᵥ rq) i := hrq_pos i
    have hj_i : 0 < Part.signOf q i * (Part.H *ᵥ rj) i := by
      rw [← hs_other i hi_red hne]; exact hrj_pos i
    rw [show Part.signOf q i * ((1 - t) * (Part.H *ᵥ rq) i + t * (Part.H *ᵥ rj) i) =
        (1 - t) * (Part.signOf q i * (Part.H *ᵥ rq) i) +
          t * (Part.signOf q i * (Part.H *ᵥ rj) i) by ring]
    exact add_pos (mul_pos (by linarith) hq_i) (mul_pos ht0 hj_i)
  have hmem_cones : ∀ r ∈ U, Part.H s ⬝ᵥ r = 0 → r ∈ Part.cone q ∧ r ∈ Part.cone j :=
    fun r hrU hrs ↦ by
      rw [Part.cone_eq_reducedRows q, Part.cone_eq_reducedRows j]
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · by_cases his : i = s
        · subst his; change 0 ≤ Part.signOf q s * (Part.H s ⬝ᵥ r); simp [hrs]
        · exact (mem_iInter₂.mp hrU i (Finset.mem_erase.mpr ⟨his, hi⟩)).le
      · by_cases his : i = s
        · subst his; change 0 ≤ Part.signOf j s * (Part.H s ⬝ᵥ r); simp [hrs]
        · rw [hs_other i hi his]; exact (mem_iInter₂.mp hrU i (Finset.mem_erase.mpr ⟨his, hi⟩)).le
  have hvanish : ∀ w : R → ℝ, Part.H s ⬝ᵥ w = 0 → (fullCoeff C q - fullCoeff C j) ⬝ᵥ w = 0 := by
    intro w hsw
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds hr₀_U)
    let η : ℝ := δ / (2 * (‖w‖ + 1))
    have hη_pos : 0 < η := div_pos hδ (by positivity)
    have hr₁_U : r₀ + η • w ∈ U := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hη_pos.le]
      dsimp [η]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg w])
    have hr₁_s : Part.H s ⬝ᵥ (r₀ + η • w) = 0 := by
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hr₀_s, hsw, mul_zero, add_zero]
    have ⟨h0q, h0j⟩ := hmem_cones r₀ hr₀_U hr₀_s
    have ⟨h1q, h1j⟩ := hmem_cones (r₀ + η • w) hr₁_U hr₁_s
    have hdiff0 : (fullCoeff C q - fullCoeff C j) ⬝ᵥ r₀ = 0 := by
      rw [sub_dotProduct, ← hVcone q r₀ h0q, ← hVcone j r₀ h0j, sub_self]
    have hdiff1 : (fullCoeff C q - fullCoeff C j) ⬝ᵥ (r₀ + η • w) = 0 := by
      rw [sub_dotProduct, ← hVcone q _ h1q, ← hVcone j _ h1j, sub_self]
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hdiff0, zero_add] at hdiff1
    exact (mul_eq_zero.mp hdiff1).resolve_left hη_pos.ne'
  have hs_nz : Part.H s ≠ 0 := ((isValidPartitionMatrix_def Part.H).mp Part.valid_H).2.1 s
  have hss_pos : 0 < Part.H s ⬝ᵥ Part.H s := by
    obtain ⟨j₀, hj₀⟩ := Classical.not_forall.mp fun h ↦ hs_nz (funext h)
    exact (mul_self_pos.mpr hj₀).trans_le
      (Finset.single_le_sum (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ j₀))
  let η : ℝ := ((fullCoeff C q - fullCoeff C j) ⬝ᵥ Part.H s) / (Part.H s ⬝ᵥ Part.H s)
  let u : R → ℝ := (fullCoeff C q - fullCoeff C j) - η • Part.H s
  have hus : Part.H s ⬝ᵥ u = 0 := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm]
    dsimp [η]; rw [div_mul_cancel₀ _ hss_pos.ne', sub_self]
  have huu : u ⬝ᵥ u = 0 := by
    change ((fullCoeff C q - fullCoeff C j) - η • Part.H s) ⬝ᵥ u = 0
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, hvanish u hus, hus, mul_zero, sub_zero]
  have hu0 : u = 0 := by
    by_contra hne
    obtain ⟨j₀, hj₀⟩ := Classical.not_forall.mp fun h ↦ hne (funext h)
    have hpos : 0 < u ⬝ᵥ u := (mul_self_pos.mpr hj₀).trans_le
      (Finset.single_le_sum (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ j₀))
    linarith
  exact ⟨η, sub_eq_zero.mp hu0⟩

/-- **Theorem 4 (Necessity of C4, `Theorem \ref{th.checkcont}`)**: every PWLR Lyapunov function
for a well-posed network $\mathscr{N}_\Gamma$ satisfies **C4**. -/
theorem theorem4_c4_of_isPWLRLyapunovForFamily {S R P K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype P] [DecidableEq P] [Fintype K]
    {N : ReactionNetwork S R} (hN : N.IsWellPosedNetwork)
    {Part : OrderedConicPartition P R K} {C : Matrix K R ℝ} {Vtilde : (R → ℝ) → ℝ}
    (hLyap : IsPWLRLyapunovForFamily N Part C Vtilde) : SatisfiesC4 N Part C := by
  classical
  obtain ⟨hComp, _, hFam⟩ := (isPWLRLyapunovForFamily_def N Part C Vtilde).mp hLyap
  have hAG1 := N.noAutocatalysis_def.mp (N.isWellPosedNetwork_def.mp hN).1
  obtain ⟨v, hv_pos, hΓv⟩ := N.hasPositiveFluxInKer_def.mp (N.isWellPosedNetwork_def.mp hN).2
  have hHv : Part.H *ᵥ v = 0 := ((Part.isCompatibleWith_def N).mp hComp v).mpr hΓv
  have hterm_pos : ∀ (q : K ⊕ K) {r : R → ℝ}, r ∈ Part.cone q → r ∈ posOrthant R →
      ∀ {i₀ : S} {j₀ : R}, 0 < N.alpha i₀ j₀ →
        fullCoeff C q j₀ * (N.stoichMatrix *ᵥ r) i₀ ≤ 0 := by
    intro q r hr_cone hr_pos i₀ j₀ hal
    by_contra hgt; replace hgt : 0 < fullCoeff C q j₀ * (N.stoichMatrix *ᵥ r) i₀ := not_le.mp hgt
    set d : S → ℝ := N.stoichMatrix *ᵥ r
    let rest : ℝ := ∑ p ∈ (Finset.univ : Finset (R × S)).erase (j₀, i₀),
      if 0 < N.alpha p.2 p.1 then fullCoeff C q p.1 * d p.2 else 0
    let M : ℝ := 1 + max (-rest) 0 / (fullCoeff C q j₀ * d i₀)
    have hM_pos : 0 < M := by linarith [div_nonneg (le_max_right (-rest) 0) hgt.le]
    let D : Matrix R S ℝ := Matrix.of fun j i ↦
      if 0 < N.alpha i j then (if (j, i) = (j₀, i₀) then M else 1) else 0
    have hD_pos : ∀ i j, 0 < N.alpha i j → 0 < D j i := fun i j _ ↦ by
      dsimp [D]; split_ifs <;> [exact hM_pos; exact zero_lt_one]
    have hD_zero : ∀ i j, N.alpha i j = 0 → D j i = 0 := fun i j h0 ↦ by simp [D, h0]
    obtain ⟨R_rate, xStar, hAdm, hxStar, hRx, hJac⟩ :=
      exists_admissibleKinetics_with_rate_and_jacobian N hr_pos hD_pos hD_zero
    have hle0 : fullCoeff C q ⬝ᵥ rateTimeDeriv N R_rate xStar ≤ 0 :=
      (le_pwlrDot_of_mem Part C N R_rate xStar (hRx ▸ hr_cone)).trans
        ((hFam R_rate hAdm).nonincreasing xStar (posOrthant_subset_nonnegOrthant S hxStar))
    have hexp : fullCoeff C q ⬝ᵥ rateTimeDeriv N R_rate xStar =
        M * (fullCoeff C q j₀ * d i₀) + rest := by
      rw [rateTimeDeriv_def, ReactionNetwork.drift_def, hRx, hJac]
      rw [show fullCoeff C q ⬝ᵥ (D *ᵥ d) = ∑ p : R × S, fullCoeff C q p.1 * (D p.1 p.2 * d p.2) by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [← Fintype.sum_prod_type'],
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (j₀, i₀))]
      refine congrArg₂ (· + ·) (by simp [D, hal]; ring) (Finset.sum_congr rfl fun p hp ↦ ?_)
      have hne : (p.1, p.2) ≠ (j₀, i₀) := by simpa using Finset.ne_of_mem_erase hp
      simp only [D, Matrix.of_apply, hne, ↓reduceIte]; split_ifs <;> ring
    have hM_mul : M * (fullCoeff C q j₀ * d i₀) = fullCoeff C q j₀ * d i₀ + max (-rest) 0 := by
      dsimp [M]; rw [add_mul, one_mul, div_mul_cancel₀ _ hgt.ne']
    linarith [le_max_left (-rest) 0]
  have hcons : ∀ k : K, HasConsistentReactantSigns N (C k) := by
    intro k; rw [hasConsistentReactantSigns_def]; intro i _ j₁ hj₁ j₂ hj₂
    rw [mem_activeReactantReactions_iff] at hj₁ hj₂
    by_contra hneg; replace hneg : realSign (C k j₁) * realSign (C k j₂) < 0 := not_le.mp hneg
    have hprod_neg : C k j₁ * C k j₂ < 0 := by
      rw [← realSign_mul_abs' (C k j₁), ← realSign_mul_abs' (C k j₂), mul_mul_mul_comm]
      exact mul_neg_of_neg_of_pos hneg (mul_pos (abs_pos.mpr hj₁.1) (abs_pos.mpr hj₂.1))
    obtain ⟨r₀, hr₀_int, hr₀_pos⟩ := Part.interior_cone_inter_posOrthant_nonempty (Sum.inl k)
    have hopen : IsOpen (interior (Part.cone (Sum.inl k)) ∩ posOrthant R) :=
      isOpen_interior.inter (isOpen_posOrthant R)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds ⟨hr₀_int, hr₀_pos⟩)
    have hr₁_mem : r₀ + (ε / 2 : ℝ) • Pi.single j₁ (1 : ℝ) ∈
        Part.cone (Sum.inl k) ∩ posOrthant R := by
      have hm := hball (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
          norm_smul (ε / 2 : ℝ) (Pi.single j₁ (1 : ℝ)), Real.norm_of_nonneg (by positivity)]
        have hle1 : ‖(Pi.single j₁ (1 : ℝ) : R → ℝ)‖ ≤ 1 :=
          (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by by_cases hj : j = j₁ <;> simp [hj]
        calc (ε / 2 : ℝ) * ‖(Pi.single j₁ (1 : ℝ) : R → ℝ)‖ ≤ (ε / 2) * 1 :=
            mul_le_mul_of_nonneg_left hle1 (by positivity)
          _ = ε / 2 := mul_one _
          _ < ε := half_lt_self hε)
      exact ⟨interior_subset hm.1, hm.2⟩
    have hvanish : ∀ r ∈ Part.cone (Sum.inl k) ∩ posOrthant R,
        (N.stoichMatrix *ᵥ r) i = 0 := fun r ⟨hr1, hr2⟩ ↦ by
      by_contra hd_ne
      nlinarith [mul_nonneg_of_nonpos_of_nonpos
          (by simpa [fullCoeff_inl] using hterm_pos (Sum.inl k) hr1 hr2 hj₁.2)
          (by simpa [fullCoeff_inl] using hterm_pos (Sum.inl k) hr1 hr2 hj₂.2),
        mul_neg_of_neg_of_pos hprod_neg (mul_self_pos.mpr hd_ne)]
    have h0 := hvanish r₀ ⟨interior_subset hr₀_int, hr₀_pos⟩
    have h1 := hvanish _ hr₁_mem
    have hexp : (N.stoichMatrix *ᵥ (r₀ + (ε / 2 : ℝ) • Pi.single j₁ (1 : ℝ))) i =
        (N.stoichMatrix *ᵥ r₀) i + (ε / 2) * N.stoichMatrix i j₁ := by simp [Matrix.mulVec]
    have hst0 : N.stoichMatrix i j₁ = 0 :=
      (mul_eq_zero.mp (by linarith : (ε / 2) * N.stoichMatrix i j₁ = 0)).resolve_left (by linarith)
    have hb0 : N.beta i j₁ = 0 := (Nat.mul_eq_zero.mp (hAG1 i j₁)).resolve_left hj₁.2.ne'
    rw [ReactionNetwork.stoichMatrix_apply, hb0, Nat.cast_zero, zero_sub] at hst0
    linarith [Nat.cast_pos (α := ℝ) |>.mpr hj₁.2]
  have hcons_q : ∀ q : K ⊕ K, HasConsistentReactantSigns N (fullCoeff C q) := fun q ↦ by
    cases q with
    | inl k => exact hcons k
    | inr k => exact hasConsistentReactantSigns_neg' (hcons k)
  rw [satisfiesC4_iff_unrestricted]; refine ⟨hcons, fun q i hi ↦ ?_⟩
  obtain ⟨j, hj_ne, hj_pos⟩ := mem_activeReactantSpecies_iff.mp hi
  have hterm_nn : ∀ r ∈ Part.cone q, r ∈ nonnegOrthant R →
      fullCoeff C q j * (N.stoichMatrix *ᵥ r) i ≤ 0 := fun r hr hr_nn ↦ by
    have hdp := dotProduct_nonpos_of_posOrthant_cone (fullCoeff C q j • N.stoichMatrix i)
      (fun y hy hy_pos ↦ by
        rw [smul_dotProduct, smul_eq_mul]; exact hterm_pos q hy hy_pos hj_pos) hr hr_nn
    rw [smul_dotProduct, smul_eq_mul] at hdp; exact hdp
  have hsign_nn : ∀ r ∈ Part.cone q, r ∈ nonnegOrthant R →
      0 ≤ (-commonReactantSign N (fullCoeff C q) i • N.stoichMatrix i) ⬝ᵥ r :=
    fun r hr hr_nn ↦ by
      have ht := hterm_nn r hr hr_nn
      rw [show fullCoeff C q j = |fullCoeff C q j| * commonReactantSign N (fullCoeff C q) i by
        rw [commonReactantSign_eq_realSign (hcons_q q)
          (mem_activeReactantReactions_iff.mpr ⟨hj_ne, hj_pos⟩), mul_comm, realSign_mul_abs'],
        mul_assoc] at ht
      have hs := nonpos_of_mul_nonpos_right ht (abs_pos.mpr hj_ne)
      rw [neg_smul, neg_dotProduct, smul_dotProduct, smul_eq_mul]
      change -(commonReactantSign N (fullCoeff C q) i * (N.stoichMatrix *ᵥ r) i) ≥ 0
      linarith
  exact conic_span_of_nonneg_on_cone_inter_nonneg Part q hv_pos hHv
    (-commonReactantSign N (fullCoeff C q) i • N.stoichMatrix i)
    (by rw [smul_dotProduct, smul_eq_mul]; change _ * (N.stoichMatrix *ᵥ v) i = 0; simp [hΓv])
    hsign_nn

private lemma fullCoeff_dotProduct_eq_of_c3 {P R K : Type*} [Fintype P] [DecidableEq P]
    [Fintype R] (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ)
    (hC3 : SatisfiesC3 Part C) {q₁ q₂ : K ⊕ K} {r : R → ℝ}
    (hr₁ : r ∈ Part.cone q₁) (hr₂ : r ∈ Part.cone q₂) :
    fullCoeff C q₁ ⬝ᵥ r = fullCoeff C q₂ ⬝ᵥ r := by
  obtain ⟨seq, hseq0, hseqL, hstep⟩ := exists_neighbor_chain Part (rfl : regionDist Part q₁ q₂ = _)
  have hconst : ∀ m : ℕ, (hm : m ≤ regionDist Part q₁ q₂) →
      fullCoeff C q₁ ⬝ᵥ r = fullCoeff C (seq ⟨m, Nat.lt_succ_of_le hm⟩) ⬝ᵥ r := by
    intro m; induction m with
    | zero => intro _; rw [show (⟨0, _⟩ : Fin _) = 0 from rfl, hseq0]
    | succ m ih =>
        intro hm
        have hm' : m < regionDist Part q₁ q₂ := hm
        let idx : Fin (regionDist Part q₁ q₂) := ⟨m, hm'⟩
        obtain ⟨hd, hsq1, hne⟩ := hstep idx
        have hnbr : seq idx.succ ∈ neighborSet Part (seq idx.castSucc) :=
          (mem_neighborSet_iff).mpr ((regionDist_comm _ _ _).trans hd)
        obtain ⟨η, heq⟩ := (satisfiesC3_def Part C).mp hC3 _ _ hnbr
        let s := switchedRow Part (seq idx.castSucc) (seq idx.succ)
        have hsign2 : Part.signOf q₂ s = -Part.signOf q₁ s :=
          isSignVector_eq_neg_of_ne (Part.isSignVector_signOf q₂) (Part.isSignVector_signOf q₁)
            hne.symm
        have h1 := Part.mem_cone_iff.mp hr₁ s
        have h2 := Part.mem_cone_iff.mp hr₂ s
        rw [hsign2, neg_mul] at h2
        have hmul0 : Part.signOf q₁ s * (Part.H *ᵥ r) s = 0 := by linarith
        have hHs0 : Part.H s ⬝ᵥ r = 0 :=
          (mul_eq_zero.mp hmul0).resolve_left (isSignVector_ne_zero (Part.isSignVector_signOf q₁) s)
        have hstep_eq : fullCoeff C (seq idx.castSucc) ⬝ᵥ r = fullCoeff C (seq idx.succ) ⬝ᵥ r := by
          have := congrArg (· ⬝ᵥ r) heq
          rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, hHs0, mul_zero] at this
          exact sub_eq_zero.mp this
        exact (ih (Nat.le_of_lt hm')).trans hstep_eq
  have heq := hconst (regionDist Part q₁ q₂) le_rfl
  rwa [show (⟨regionDist Part q₁ q₂, _⟩ : Fin _) = Fin.last _ from rfl, hseqL] at heq

private lemma isPWLRLyapunovForFamily_of_conditions {S R P K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype P] [DecidableEq P] [Fintype K]
    {N : ReactionNetwork S R} {Part : OrderedConicPartition P R K} {C : Matrix K R ℝ}
    {Vtilde : (R → ℝ) → ℝ} (hComp : Part.IsCompatibleWith N)
    (hCont : IsContinuousPWL Part C Vtilde) (hC1 : SatisfiesC1 Part C)
    (hC2 : SatisfiesConePosDef N Part C) (hC4 : SatisfiesC4 N Part C) :
    IsPWLRLyapunovForFamily N Part C Vtilde := by
  have hVcone := ((isContinuousPWL_def Part C Vtilde).mp hCont).2
  have hC1_nn : ∀ (q : K ⊕ K) (r : R → ℝ), r ∈ Part.cone q → 0 ≤ fullCoeff C q ⬝ᵥ r := by
    intro q r hr
    cases q with
    | inl k =>
        obtain ⟨ξ, hξ, hCk⟩ := (satisfiesC1_iff_sum Part C).mp hC1 k
        rw [fullCoeff_inl, hCk, sum_dotProduct]
        exact Finset.sum_nonneg fun i _ ↦ by
          rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
          exact mul_nonneg (((isSemipositive_def ξ).mp hξ).1 i) (Part.mem_cone_iff.mp hr i)
    | inr k =>
        have hnr : -r ∈ Part.cone (Sum.inl k) := by
          have := (Part.cone_swap (Sum.inr k)).symm; simp only [Sum.swap_inr] at this
          rw [← neg_neg r] at hr; exact (this ▸ hr : -r ∈ Part.cone (Sum.inl k))
        obtain ⟨ξ, hξ, hCk⟩ := (satisfiesC1_iff_sum Part C).mp hC1 k
        rw [fullCoeff_inr, neg_dotProduct, ← dotProduct_neg, hCk, sum_dotProduct]
        exact Finset.sum_nonneg fun i _ ↦ by
          rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
          exact mul_nonneg (((isSemipositive_def ξ).mp hξ).1 i) (Part.mem_cone_iff.mp hnr i)
  refine (isPWLRLyapunovForFamily_def N Part C Vtilde).mpr
    ⟨hComp, hCont, fun R_rate hR ↦ ⟨hComp, hCont, fun x _ ↦ ?_, fun x _ ↦ ?_, fun x hx ↦ ?_⟩⟩
  · obtain ⟨q, hq⟩ := Part.exists_mem_cone (R_rate x)
    rw [hVcone q _ hq]; exact hC1_nn q _ hq
  · obtain ⟨q, hq⟩ := Part.exists_mem_cone (R_rate x)
    rw [hVcone q _ hq]
    cases q with
    | inl k => exact (satisfiesConePosDef_def N Part C).mp hC2 k _ hq
    | inr k =>
        have hnr : -R_rate x ∈ Part.cone (Sum.inl k) := by
          have := (Part.cone_swap (Sum.inr k)).symm; simp only [Sum.swap_inr] at this
          rw [← neg_neg (R_rate x)] at hq; exact (this ▸ hq : -R_rate x ∈ Part.cone (Sum.inl k))
        rw [fullCoeff_inr, neg_dotProduct, ← dotProduct_neg]
        simpa [Matrix.mulVec_neg] using (satisfiesConePosDef_def N Part C).mp hC2 k _ hnr
  · rw [pwlrDot_le_iff_of_exists_mem _ _ _ _ _ (Part.exists_mem_cone (R_rate x))]
    intro q hq
    have hcons_q : HasConsistentReactantSigns N (fullCoeff C q) := by
      cases q with
      | inl k => exact ((satisfiesC4_def N Part C).mp hC4).1 k
      | inr k => exact hasConsistentReactantSigns_neg' (((satisfiesC4_def N Part C).mp hC4).1 k)
    refine permissibleRegion_nonincreasing hcons_q hR hx
      (mem_permissibleRegion_iff.mpr fun i hi ↦ ?_)
    obtain ⟨lam, hlam_nn, _, heq⟩ := ((satisfiesC4_def N Part C).mp hC4).2 q i hi
    have hnn : 0 ≤ (-commonReactantSign N (fullCoeff C q) i • N.stoichMatrix i) ⬝ᵥ R_rate x := by
      rw [heq, sum_dotProduct]; refine Finset.sum_nonneg fun p _ ↦ ?_
      rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      exact mul_nonneg (hlam_nn p) (Part.mem_cone_iff.mp hq p)
    rw [smul_dotProduct, smul_eq_mul, neg_mul] at hnn
    change 0 ≤ -(commonReactantSign N (fullCoeff C q) i *
      (N.stoichMatrix *ᵥ R_rate x) i) at hnn
    change commonReactantSign N (fullCoeff C q) i * (N.stoichMatrix *ᵥ R_rate x) i ≤ 0; linarith

/-- **Theorem 4 (Sharp Sufficiency, `Theorem \ref{th.checkcont}`)**: kernel compatibility
together with **C1**, `SatisfiesConePosDef`, **C3**, and **C4** yields a continuous PWLR
Lyapunov function for $\mathscr{N}_\Gamma$. -/
theorem theorem4_sufficiency_conePosDef {S R P K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype P] [DecidableEq P] [Fintype K]
    {N : ReactionNetwork S R} {Part : OrderedConicPartition P R K} {C : Matrix K R ℝ}
    (hComp : Part.IsCompatibleWith N) (hC1 : SatisfiesC1 Part C)
    (hC2 : SatisfiesConePosDef N Part C) (hC3 : SatisfiesC3 Part C)
    (hC4 : SatisfiesC4 N Part C) :
    ∃ Vtilde : (R → ℝ) → ℝ, IsPWLRLyapunovForFamily N Part C Vtilde := by
  classical
  let Vtilde : (R → ℝ) → ℝ := fun r ↦
    fullCoeff C (Classical.choose (Part.exists_mem_cone r)) ⬝ᵥ r
  have hVcone : ∀ (q : K ⊕ K) (r : R → ℝ), r ∈ Part.cone q → Vtilde r = fullCoeff C q ⬝ᵥ r :=
    fun q r hr ↦ fullCoeff_dotProduct_eq_of_c3 Part C hC3
      (Classical.choose_spec (Part.exists_mem_cone r)) hr
  have hVcont : Continuous Vtilde := continuous_iff_isClosed.mpr fun F hF ↦ by
    have heq : Vtilde ⁻¹' F =
        ⋃ q : K ⊕ K, Part.cone q ∩ (fun r : R → ℝ ↦ fullCoeff C q ⬝ᵥ r) ⁻¹' F := by
      ext r; simp only [mem_preimage, mem_iUnion, mem_inter_iff]
      refine ⟨fun hr ↦ ?_, fun ⟨q, hq, hFr⟩ ↦ ?_⟩
      · obtain ⟨q, hq⟩ := Part.exists_mem_cone r
        exact ⟨q, hq, by rwa [← hVcone q r hq]⟩
      · rwa [hVcone q r hq]
    rw [heq]
    exact isClosed_iUnion_of_finite fun q ↦
      (Part.isClosed_cone q).inter (hF.preimage (continuous_const.dotProduct continuous_id))
  exact ⟨Vtilde, isPWLRLyapunovForFamily_of_conditions hComp
    ((isContinuousPWL_def Part C Vtilde).mpr ⟨hVcont, hVcone⟩) hC1 hC2 hC4⟩

/-- **Theorem 4 (Sharp Equivalence, `Theorem \ref{th.checkcont}`)**: for a well-posed network
$\mathscr{N}_\Gamma$ and compatible conic partition, a candidate `(Part, C, Vtilde)` yields a
PWLR Lyapunov function for $\mathscr{N}_\Gamma$ iff `IsContinuousPWL`, **C1**,
`SatisfiesConePosDef`, **C3**, and **C4** hold. -/
theorem theorem4_checkcont_iff_conePosDef {S R P K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype P] [DecidableEq P] [Fintype K]
    {N : ReactionNetwork S R} (hN : N.IsWellPosedNetwork)
    {Part : OrderedConicPartition P R K} (hComp : Part.IsCompatibleWith N)
    {C : Matrix K R ℝ} {Vtilde : (R → ℝ) → ℝ} :
    IsPWLRLyapunovForFamily N Part C Vtilde ↔
      IsContinuousPWL Part C Vtilde ∧ SatisfiesC1 Part C ∧ SatisfiesConePosDef N Part C ∧
        SatisfiesC3 Part C ∧ SatisfiesC4 N Part C := by
  refine ⟨fun hL ↦ ?_, fun ⟨hCont, hC1, hC2, _, hC4⟩ ↦
    isPWLRLyapunovForFamily_of_conditions hComp hCont hC1 hC2 hC4⟩
  exact ⟨((isPWLRLyapunovForFamily_def N Part C Vtilde).mp hL).2.1,
    theorem4_c1_of_isPWLRLyapunovForFamily hN hL,
    theorem4_conePosDef_of_isPWLRLyapunovForFamily hN hL,
    theorem4_c3_of_isContinuousPWL ((isPWLRLyapunovForFamily_def N Part C Vtilde).mp hL).2.1,
    theorem4_c4_of_isPWLRLyapunovForFamily hN hL⟩

private lemma fullCoeff_le_of_c3Convex {P R K : Type*} [Fintype P] [DecidableEq P] [Fintype R]
    (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ) (hC3C : SatisfiesC3Convex Part C)
    (q₁ q₂ : K ⊕ K) {r : R → ℝ} (hr : r ∈ Part.cone q₂) :
    fullCoeff C q₁ ⬝ᵥ r ≤ fullCoeff C q₂ ⬝ᵥ r := by
  obtain ⟨seq, hseq0, hseqL, hstep⟩ := exists_neighbor_chain Part (rfl : regionDist Part q₁ q₂ = _)
  have hmono : ∀ m : ℕ, (hm : m ≤ regionDist Part q₁ q₂) →
      fullCoeff C q₁ ⬝ᵥ r ≤ fullCoeff C (seq ⟨m, Nat.lt_succ_of_le hm⟩) ⬝ᵥ r := by
    intro m; induction m with
    | zero => intro _; rw [show (⟨0, _⟩ : Fin _) = 0 from rfl, hseq0]
    | succ m ih =>
        intro hm
        let idx : Fin (regionDist Part q₁ q₂) := ⟨m, hm⟩
        obtain ⟨hd, hsq1, hne⟩ := hstep idx
        have hnbr : seq idx.succ ∈ neighborSet Part (seq idx.castSucc) :=
          (mem_neighborSet_iff).mpr ((regionDist_comm _ _ _).trans hd)
        obtain ⟨η, hη_sign, heq⟩ := (satisfiesC3Convex_def Part C).mp hC3C _ _ hnbr
        let s := switchedRow Part (seq idx.castSucc) (seq idx.succ)
        have hsign2 : Part.signOf q₂ s = -Part.signOf (seq idx.castSucc) s :=
          isSignVector_eq_neg_of_ne (Part.isSignVector_signOf q₂)
            (Part.isSignVector_signOf (seq idx.castSucc))
            (fun h ↦ hne ((hsq1 : Part.signOf (seq idx.castSucc) s = Part.signOf q₁ s).symm.trans
              h.symm))
        have h2 := Part.mem_cone_iff.mp hr s
        rw [hsign2, neg_mul] at h2
        have hle_prod : η * (Part.H s ⬝ᵥ r) ≤ 0 := by
          have hsq : Part.signOf (seq idx.castSucc) s * Part.signOf (seq idx.castSucc) s = 1 := by
            rcases (isSignVector_def _).mp (Part.isSignVector_signOf (seq idx.castSucc)) s with
              h | h <;> norm_num [h]
          rw [show η * (Part.H s ⬝ᵥ r) = (η * Part.signOf (seq idx.castSucc) s) *
              (Part.signOf (seq idx.castSucc) s * (Part.H *ᵥ r) s) by
            change η * (Part.H *ᵥ r) s = _; linear_combination (η * (Part.H *ᵥ r) s) * hsq.symm]
          exact mul_nonpos_of_nonneg_of_nonpos hη_sign (by linarith)
        have hstep_le : fullCoeff C (seq idx.castSucc) ⬝ᵥ r ≤ fullCoeff C (seq idx.succ) ⬝ᵥ r := by
          have hdot := congrArg (· ⬝ᵥ r) heq
          rw [sub_dotProduct, smul_dotProduct, smul_eq_mul] at hdot
          linarith
        exact (ih (Nat.le_of_lt hm)).trans hstep_le
  have hres := hmono (regionDist Part q₁ q₂) le_rfl
  rwa [show (⟨regionDist Part q₁ q₂, _⟩ : Fin _) = Fin.last _ from rfl, hseqL] at hres

/-- **Theorem 4 (Convexity Characterization, `Theorem \ref{th.checkcont}`)**: a continuous PWL
function $\tilde{V}$ over `OrderedConicPartition` is convex on $\mathbb{R}^R$ iff
`SatisfiesC3Convex Part C` holds, in which case $\tilde{V}(r) = \|C r\|_\infty$. -/
theorem theorem4_convex_iff_c3Convex {P R K : Type*} [Fintype P] [DecidableEq P] [Fintype R]
    [Fintype K] {Part : OrderedConicPartition P R K} {C : Matrix K R ℝ} {Vtilde : (R → ℝ) → ℝ}
    (hV : IsContinuousPWL Part C Vtilde) :
    (ConvexOn ℝ Set.univ Vtilde ↔ SatisfiesC3Convex Part C) ∧
      (SatisfiesC3Convex Part C → Vtilde = cvxPWL C) := by
  have hVcone := ((isContinuousPWL_def Part C Vtilde).mp hV).2
  have hEq : SatisfiesC3Convex Part C → Vtilde = cvxPWL C := fun hC3C ↦ by
    have : Nonempty K := Part.nonempty_index
    ext r; obtain ⟨q, hq⟩ := Part.exists_mem_cone r
    rw [hVcone q r hq]
    exact (mem_cvxActiveCone_iff_eq_cvxPWL).mp
      ((mem_cvxActiveCone_iff).mpr fun ℓ ↦ fullCoeff_le_of_c3Convex Part C hC3C ℓ q hq)
  refine ⟨⟨fun hConv ↦ ?_, fun hC3C ↦ ?_⟩, hEq⟩
  · have hC3 := theorem4_c3_of_isContinuousPWL hV
    rw [satisfiesC3Convex_def]; intro q j hj
    obtain ⟨η, heq⟩ := (satisfiesC3_def Part C).mp hC3 q j hj
    refine ⟨η, ?_, heq⟩
    let s := switchedRow Part q j
    obtain ⟨rq, hrq⟩ := Part.interior_cone_nonempty q
    obtain ⟨rj, hrj⟩ := Part.interior_cone_nonempty j
    have hrq_pos := Part.mem_interior_cone_iff.mp hrq
    have hrj_pos := Part.mem_interior_cone_iff.mp hrj
    let a : ℝ := Part.signOf q s * (Part.H *ᵥ rq) s
    let b : ℝ := -Part.signOf q s * (Part.H *ᵥ rj) s
    have ha_pos : 0 < a := hrq_pos s
    have hb_pos : 0 < b := by dsimp [b]; rw [← signOf_switchedRow_eq_neg hj]; exact hrj_pos s
    let t : ℝ := a / (a + b)
    have ht0 : 0 < t := div_pos ha_pos (add_pos ha_pos hb_pos)
    have ht1 : t < 1 := (div_lt_one (add_pos ha_pos hb_pos)).mpr (by linarith)
    let r₀ : R → ℝ := (1 - t) • rq + t • rj
    have hr₀_q : r₀ ∈ Part.cone q := Part.mem_cone_iff.mpr fun i ↦ by
      obtain ⟨i', hi', hprop⟩ := exists_mem_reducedRows_rowProportional Part.H i
      obtain ⟨c, hc, hrow⟩ := (rowProportional_def Part.H i' i).mp hprop
      rw [show Part.signOf q i * (Part.H *ᵥ r₀) i = (realSign c * c) *
          (Part.signOf q i' * (Part.H *ᵥ r₀) i') by
        rw [Part.signOf_eq_realSign_mul_of_smul hc hrow q, mulVec_row_smul' hrow r₀]; ring]
      refine mul_nonneg (realSign_mul_self_nonneg c) ?_
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      by_cases his : i' = s
      · rw [his]
        have h0 : Part.signOf q s * ((1 - t) * (Part.H *ᵥ rq) s + t * (Part.H *ᵥ rj) s) =
            (1 - t) * a - t * b := by dsimp [a, b]; ring
        rw [h0]; dsimp [t]; have hab := (add_pos ha_pos hb_pos).ne'; field_simp; simp
      · have hs_other : Part.signOf j i' = Part.signOf q i' := by
          by_contra hdiff
          exact his (eq_switchedRow_of_mem_reducedRows hj hi' fun h ↦ hdiff h.symm)
        have hqi := hrq_pos i'
        have hji : 0 < Part.signOf q i' * (Part.H *ᵥ rj) i' := hs_other ▸ hrj_pos i'
        rw [show Part.signOf q i' * ((1 - t) * (Part.H *ᵥ rq) i' + t * (Part.H *ᵥ rj) i') =
            (1 - t) * (Part.signOf q i' * (Part.H *ᵥ rq) i') +
              t * (Part.signOf q i' * (Part.H *ᵥ rj) i') by ring]
        exact (add_pos (mul_pos (by linarith) hqi) (mul_pos ht0 hji)).le
    have hsum : (1 - t) + t = 1 := by ring
    have hconv_le := hConv.2 (mem_univ rq) (mem_univ rj) (by linarith) ht0.le hsum
    simp only [smul_eq_mul] at hconv_le
    change Vtilde r₀ ≤ (1 - t) * Vtilde rq + t * Vtilde rj at hconv_le
    rw [hVcone q r₀ hr₀_q, hVcone q rq (interior_subset hrq), hVcone j rj (interior_subset hrj)]
      at hconv_le
    dsimp only [r₀] at hconv_le
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hconv_le
    have hdot_le : (fullCoeff C q - fullCoeff C j) ⬝ᵥ rj ≤ 0 := by
      rw [sub_dotProduct]; nlinarith
    rw [heq, smul_dotProduct, smul_eq_mul] at hdot_le
    have hsq : Part.signOf q s * Part.signOf q s = 1 := by
      rcases (isSignVector_def _).mp (Part.isSignVector_signOf q) s with h | h <;> norm_num [h]
    have hneg_prod : (η * Part.signOf q s) * (-b) ≤ 0 := by
      have hrewrite : (η * Part.signOf q s) * (-b) = η * (Part.H s ⬝ᵥ rj) := by
        dsimp [b]
        calc (η * Part.signOf q s) * (-(-Part.signOf q s * (Part.H *ᵥ rj) s))
            = η * (Part.signOf q s * Part.signOf q s) * (Part.H *ᵥ rj) s := by ring
          _ = η * (Part.H s ⬝ᵥ rj) := by rw [hsq, mul_one]; rfl
      rw [hrewrite]
      exact hdot_le
    nlinarith
  · rw [hEq hC3C]
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    rw [cvxPWL_def, cvxPWL_def, cvxPWL_def, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul]
    calc ‖a • (C *ᵥ x) + b • (C *ᵥ y)‖
        ≤ ‖a • (C *ᵥ x)‖ + ‖b • (C *ᵥ y)‖ := norm_add_le _ _
      _ = a * ‖C *ᵥ x‖ + b * ‖C *ᵥ y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

/-- **Theorem 4 (Convex PWLR Specialization, `Theorem \ref{th.checkcont}`)**: a PWLR candidate
is a convex PWLR Lyapunov function for $\mathscr{N}_\Gamma$ iff compatibility, `IsContinuousPWL`,
**C1**, **C2**, `SatisfiesC3Convex`, and **C4** hold. -/
theorem theorem4_checkcont_convex_iff {S R P K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype P] [DecidableEq P] [Fintype K]
    {N : ReactionNetwork S R} (hN : N.IsWellPosedNetwork)
    {Part : OrderedConicPartition P R K} {C : Matrix K R ℝ} {Vtilde : (R → ℝ) → ℝ} :
    IsPWLRLyapunovForFamily N Part C Vtilde ∧ ConvexOn ℝ Set.univ Vtilde ↔
      Part.IsCompatibleWith N ∧ IsContinuousPWL Part C Vtilde ∧ SatisfiesC1 Part C ∧
        SatisfiesC2 N C ∧ SatisfiesC3Convex Part C ∧ SatisfiesC4 N Part C := by
  refine ⟨fun ⟨hL, hConv⟩ ↦ ?_, fun ⟨hComp, hCont, hC1, hC2, hC3C, hC4⟩ ↦ ?_⟩
  · have hCont := ((isPWLRLyapunovForFamily_def N Part C Vtilde).mp hL).2.1
    exact ⟨((isPWLRLyapunovForFamily_def N Part C Vtilde).mp hL).1, hCont,
      theorem4_c1_of_isPWLRLyapunovForFamily hN hL, theorem4_c2_of_isPWLRLyapunovForFamily hN hL,
      ((theorem4_convex_iff_c3Convex hCont).1.mp hConv),
      theorem4_c4_of_isPWLRLyapunovForFamily hN hL⟩
  · have hVeq : Vtilde = cvxPWL C := (theorem4_convex_iff_c3Convex hCont).2 hC3C
    have hConv : ConvexOn ℝ Set.univ Vtilde :=
      ((theorem4_convex_iff_c3Convex hCont).1.mpr hC3C)
    have hConePD : SatisfiesConePosDef N Part C := (satisfiesConePosDef_def N Part C).mpr
      fun k r hr ↦ by
        have hVr := ((isContinuousPWL_def Part C Vtilde).mp hCont).2 (Sum.inl k) r hr
        rw [hVeq, cvxPWL_def, fullCoeff_inl] at hVr
        rw [← hVr, norm_eq_zero]; exact (satisfiesC2_def N C).mp hC2 r
    exact ⟨isPWLRLyapunovForFamily_of_conditions hComp hCont hC1 hConePD hC4, hConv⟩

/-! ## 3. Erratum 1 Counterexample: **C1--C4** Without `SatisfiesConePosDef` -/

/-- Reversible 4-species, 4-reaction network $X_0 \rightleftharpoons X_1,\; X_2 \rightleftharpoons
X_3$ (`S = Fin 4`, `R = Fin 4`) witnessing Erratum 1. -/
def erratum1CRN : ReactionNetwork (Fin 4) (Fin 4) where
  alpha := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  beta := !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]

/-- Three-row partition matrix $H \in \mathbb{R}^{3 \times 4}$ with $\ker H = \ker \Gamma$. -/
def erratum1H : Matrix (Fin 3) (Fin 4) ℝ :=
  !![1, -1, 0, 0; 0, 0, 1, -1; 1, -1, -1, 1]

/-- Candidate coefficient matrix $C \in \mathbb{R}^{3 \times 4}$ satisfying $\ker C = \ker \Gamma$
yet vanishing on a non-equilibrium ray in $\mathcal{W}_0$. -/
def erratum1C : Matrix (Fin 3) (Fin 4) ℝ :=
  !![0, 0, 2, -2; 1, -1, 1, -1; 0, 0, -1, 1]

private def erratum1SignOf : Fin 3 ⊕ Fin 3 → Fin 3 → ℝ
  | Sum.inl 0 => ![1, 1, 1]
  | Sum.inl 1 => ![1, 1, -1]
  | Sum.inl 2 => ![1, -1, 1]
  | Sum.inr 0 => ![-1, -1, -1]
  | Sum.inr 1 => ![-1, -1, 1]
  | Sum.inr 2 => ![-1, 1, -1]

private lemma erratum1SignOf_inl_zero (k : Fin 3) : erratum1SignOf (Sum.inl k) 0 = 1 := by
  match k with | 0 | 1 | 2 => rfl

private lemma erratum1SignOf_inr_zero (k : Fin 3) : erratum1SignOf (Sum.inr k) 0 = -1 := by
  match k with | 0 | 1 | 2 => rfl

private lemma erratum1H_rows :
    erratum1H 0 = ![1, -1, 0, 0] ∧ erratum1H 1 = ![0, 0, 1, -1] ∧
      erratum1H 2 = ![1, -1, -1, 1] := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (funext j; fin_cases j <;> simp [erratum1H])

private lemma erratum1C_rows :
    erratum1C 0 = ![0, 0, 2, -2] ∧ erratum1C 1 = ![1, -1, 1, -1] ∧
      erratum1C 2 = ![0, 0, -1, 1] := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (funext j; fin_cases j <;> simp [erratum1C])

private lemma erratum1H_mulVec (r : Fin 4 → ℝ) :
    (erratum1H *ᵥ r) 0 = r 0 - r 1 ∧
      (erratum1H *ᵥ r) 1 = r 2 - r 3 ∧
      (erratum1H *ᵥ r) 2 = (r 0 - r 1) - (r 2 - r 3) := by
  obtain ⟨h0, h1, h2⟩ := erratum1H_rows
  refine ⟨?_, ?_, ?_⟩
  · change erratum1H 0 ⬝ᵥ r = _; rw [h0, dotProduct, Fin.sum_univ_four]; simp; ring
  · change erratum1H 1 ⬝ᵥ r = _; rw [h1, dotProduct, Fin.sum_univ_four]; simp; ring
  · change erratum1H 2 ⬝ᵥ r = _; rw [h2, dotProduct, Fin.sum_univ_four]; simp; ring

private lemma erratum1_validH : IsValidPartitionMatrix erratum1H := by
  rw [isValidPartitionMatrix_def]
  obtain ⟨h0, h1, h2⟩ := erratum1H_rows
  refine ⟨⟨0⟩, fun i hi0 ↦ ?_, fun _ ↦ 1, fun _ ↦ zero_lt_one, ?_⟩
  · match i with
    | 0 => have h := congrFun hi0 0; rw [h0] at h; simp at h
    | 1 => have h := congrFun hi0 2; rw [h1] at h; simp at h
    | 2 => have h := congrFun hi0 0; rw [h2] at h; simp at h
  · funext i; simp only [Pi.zero_apply]
    obtain ⟨m0, m1, m2⟩ := erratum1H_mulVec (fun _ ↦ 1)
    match i with
    | 0 => rw [m0, sub_self]
    | 1 => rw [m1, sub_self]
    | 2 => rw [m2, sub_self]

private def erratum1Witness : Fin 3 ⊕ Fin 3 → Fin 4 → ℝ
  | Sum.inl 0 => ![2, 0, 1, 0]
  | Sum.inl 1 => ![1, 0, 2, 0]
  | Sum.inl 2 => ![1, 0, 0, 1]
  | Sum.inr 0 => ![0, 2, 0, 1]
  | Sum.inr 1 => ![0, 1, 0, 2]
  | Sum.inr 2 => ![0, 1, 1, 0]

private lemma erratum1Witness_pos (q : Fin 3 ⊕ Fin 3) (i : Fin 3) :
    0 < erratum1SignOf q i * (erratum1H *ᵥ erratum1Witness q) i := by
  obtain ⟨m0, m1, m2⟩ := erratum1H_mulVec (erratum1Witness q)
  rcases q with k | k <;> fin_cases k <;> match i with
    | 0 => rw [m0]; dsimp [erratum1Witness, erratum1SignOf]; norm_num
    | 1 => rw [m1]; dsimp [erratum1Witness, erratum1SignOf]; norm_num
    | 2 => rw [m2]; dsimp [erratum1Witness, erratum1SignOf]; norm_num

private lemma erratum1SignOf_spec :
    Function.Injective erratum1SignOf ∧
      (∀ σ : Fin 3 → ℝ, IsActiveSign erratum1H σ ↔ ∃ q, erratum1SignOf q = σ) ∧
      (∀ q : Fin 3 ⊕ Fin 3, erratum1SignOf (Sum.swap q) = -erratum1SignOf q) := by
  have hinj : Function.Injective erratum1SignOf := by
    rintro (a | a) (b | b) hab
    · match a, b with
      | 0, 0 | 1, 1 | 2, 2 => rfl
      | 0, 1 | 1, 0 =>
          have h := congrFun hab 2; dsimp [erratum1SignOf] at h; norm_num at h
      | 0, 2 | 2, 0 | 1, 2 | 2, 1 =>
          have h := congrFun hab 1; dsimp [erratum1SignOf] at h; norm_num at h
    · have h := congrFun hab 0
      rw [erratum1SignOf_inl_zero, erratum1SignOf_inr_zero] at h; norm_num at h
    · have h := congrFun hab 0
      rw [erratum1SignOf_inr_zero, erratum1SignOf_inl_zero] at h; norm_num at h
    · match a, b with
      | 0, 0 | 1, 1 | 2, 2 => rfl
      | 0, 1 | 1, 0 =>
          have h := congrFun hab 2; dsimp [erratum1SignOf] at h; norm_num at h
      | 0, 2 | 2, 0 | 1, 2 | 2, 1 =>
          have h := congrFun hab 1; dsimp [erratum1SignOf] at h; norm_num at h
  have hsym : ∀ q : Fin 3 ⊕ Fin 3, erratum1SignOf (Sum.swap q) = -erratum1SignOf q := by
    intro q; funext i
    rcases q with k | k <;> fin_cases k <;> fin_cases i <;>
      simp [erratum1SignOf]
  have hact : ∀ σ : Fin 3 → ℝ, IsActiveSign erratum1H σ ↔ ∃ q, erratum1SignOf q = σ := by
    have hrow : ∀ i : Fin 3, erratum1H i ≠ 0 :=
      ((isValidPartitionMatrix_def erratum1H).mp erratum1_validH).2.1
    intro σ; refine ⟨fun h ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
    · obtain ⟨hσ, r, hr⟩ := (isActiveSign_def erratum1H σ).mp h
      have hrp := (mem_interior_signCone_iff hrow hσ).mp hr
      have h0 := hrp 0; have h1 := hrp 1; have h2 := hrp 2
      obtain ⟨e0, e1, e2⟩ := erratum1H_mulVec r; rw [e0] at h0; rw [e1] at h1; rw [e2] at h2
      have hvec : ∀ a b c : ℝ, σ 0 = a → σ 1 = b → σ 2 = c → σ = ![a, b, c] := by
        intro a b c ha hb hc; funext i
        match i with | 0 => exact ha | 1 => exact hb | 2 => exact hc
      rcases (isSignVector_def σ).mp hσ 0 with s0 | s0 <;>
        rcases (isSignVector_def σ).mp hσ 1 with s1 | s1 <;>
        rcases (isSignVector_def σ).mp hσ 2 with s2 | s2
      · exact ⟨Sum.inl 0, (hvec 1 1 1 s0 s1 s2).symm⟩
      · exact ⟨Sum.inl 1, (hvec 1 1 (-1) s0 s1 s2).symm⟩
      · exact ⟨Sum.inl 2, (hvec 1 (-1) 1 s0 s1 s2).symm⟩
      · exfalso; rw [s0] at h0; rw [s1] at h1; rw [s2] at h2; linarith
      · exfalso; rw [s0] at h0; rw [s1] at h1; rw [s2] at h2; linarith
      · exact ⟨Sum.inr 2, (hvec (-1) 1 (-1) s0 s1 s2).symm⟩
      · exact ⟨Sum.inr 1, (hvec (-1) (-1) 1 s0 s1 s2).symm⟩
      · exact ⟨Sum.inr 0, (hvec (-1) (-1) (-1) s0 s1 s2).symm⟩
    · subst hq
      have hσ : IsSignVector (erratum1SignOf q) := (isSignVector_def _).mpr fun i ↦ by
        rcases q with k | k <;> fin_cases k <;> fin_cases i <;>
          (dsimp [erratum1SignOf]; simp)
      exact (isActiveSign_def erratum1H _).mpr ⟨hσ, erratum1Witness q,
        (mem_interior_signCone_iff hrow hσ).mpr (erratum1Witness_pos q)⟩
  exact ⟨hinj, hact, hsym⟩

/-- Canonical `OrderedConicPartition` generated by `erratum1H` into 6 active chambers. -/
def erratum1Part : OrderedConicPartition (Fin 3) (Fin 4) (Fin 3) where
  H := erratum1H
  valid_H := erratum1_validH
  signOf := erratum1SignOf
  injective_signOf := erratum1SignOf_spec.1
  active_iff := erratum1SignOf_spec.2.1
  symm_signOf := erratum1SignOf_spec.2.2

private noncomputable def erratum1HalfV (u v : ℝ) : ℝ :=
  min (2 * max v 0) (u + max v 0) + max (-v) 0

/-- Continuous PWL function $\tilde{V}(r)$ represented by `(erratum1Part, erratum1C)`. -/
noncomputable def erratum1Vtilde (r : Fin 4 → ℝ) : ℝ :=
  if 0 ≤ r 0 - r 1 then erratum1HalfV (r 0 - r 1) (r 2 - r 3)
  else erratum1HalfV (r 1 - r 0) (r 3 - r 2)

private lemma erratum1CRN_stoich_rows :
    erratum1CRN.stoichMatrix 0 = ![-1, 1, 0, 0] ∧
      erratum1CRN.stoichMatrix 1 = ![1, -1, 0, 0] ∧
      erratum1CRN.stoichMatrix 2 = ![0, 0, -1, 1] ∧
      erratum1CRN.stoichMatrix 3 = ![0, 0, 1, -1] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (funext j; fin_cases j <;> simp [erratum1CRN, ReactionNetwork.stoichMatrix_apply])

private lemma erratum1CRN_stoich (r : Fin 4 → ℝ) :
    erratum1CRN.stoichMatrix *ᵥ r =
      ![-(r 0 - r 1), r 0 - r 1, -(r 2 - r 3), r 2 - r 3] := by
  obtain ⟨s0, s1, s2, s3⟩ := erratum1CRN_stoich_rows
  funext i; match i with
  | 0 => change erratum1CRN.stoichMatrix 0 ⬝ᵥ r = _; rw [s0, dotProduct, Fin.sum_univ_four]
         simp; ring
  | 1 => change erratum1CRN.stoichMatrix 1 ⬝ᵥ r = _; rw [s1, dotProduct, Fin.sum_univ_four]
         simp; ring
  | 2 => change erratum1CRN.stoichMatrix 2 ⬝ᵥ r = _; rw [s2, dotProduct, Fin.sum_univ_four]
         simp; ring
  | 3 => change erratum1CRN.stoichMatrix 3 ⬝ᵥ r = _; rw [s3, dotProduct, Fin.sum_univ_four]
         simp; ring

private lemma erratum1C_mulVec (r : Fin 4 → ℝ) :
    (erratum1C *ᵥ r) 0 = 2 * (r 2 - r 3) ∧
      (erratum1C *ᵥ r) 1 = (r 0 - r 1) + (r 2 - r 3) ∧
      (erratum1C *ᵥ r) 2 = -(r 2 - r 3) := by
  obtain ⟨c0, c1, c2⟩ := erratum1C_rows
  refine ⟨?_, ?_, ?_⟩
  · change erratum1C 0 ⬝ᵥ r = _; rw [c0, dotProduct, Fin.sum_univ_four]; simp; ring
  · change erratum1C 1 ⬝ᵥ r = _; rw [c1, dotProduct, Fin.sum_univ_four]; simp; ring
  · change erratum1C 2 ⬝ᵥ r = _; rw [c2, dotProduct, Fin.sum_univ_four]; simp; ring

private lemma erratum1CRN_alpha_pos_iff (i j : Fin 4) :
    0 < erratum1CRN.alpha i j ↔ i = j := by
  fin_cases i <;> fin_cases j <;> decide

private lemma erratum1_c4_inl (k : Fin 3) (i : Fin 4) (hi : erratum1C k i ≠ 0) :
    ∃ lam : Fin 3 → ℝ, (∀ p, 0 ≤ lam p) ∧
      (-realSign (erratum1C k i)) • erratum1CRN.stoichMatrix i =
        ∑ p : Fin 3, lam p • (erratum1Part.signOf (Sum.inl k) p • erratum1Part.H p) := by
  obtain ⟨h0, h1, h2⟩ := erratum1H_rows
  obtain ⟨c0, c1, c2⟩ := erratum1C_rows
  obtain ⟨s0, s1, s2, s3⟩ := erratum1CRN_stoich_rows
  have hsum_lam : ∀ (sg : Fin 3 → ℝ) (a b c : ℝ),
      ∑ p : Fin 3, (![a, b, c] p) • (sg p • erratum1H p) =
        (a * sg 0) • erratum1H 0 + (b * sg 1) • erratum1H 1 + (c * sg 2) • erratum1H 2 := by
    intro sg a b c; rw [Fin.sum_univ_three]; simp [smul_smul]
  have hnn01 : ∀ p : Fin 3, 0 ≤ (![0, 1, 0] : Fin 3 → ℝ) p := fun p ↦ by
    match p with | 0 | 1 | 2 => norm_num
  have hnn10 : ∀ p : Fin 3, 0 ≤ (![1, 0, 0] : Fin 3 → ℝ) p := fun p ↦ by
    match p with | 0 | 1 | 2 => norm_num
  match k, i with
  | 0, 0 => exfalso; apply hi; rw [c0]; norm_num
  | 0, 1 => exfalso; apply hi; rw [c0]; norm_num
  | 2, 0 => exfalso; apply hi; rw [c2]; norm_num
  | 2, 1 => exfalso; apply hi; rw [c2]; norm_num
  | 0, 2 =>
      refine ⟨![0, 1, 0], hnn01, ?_⟩
      rw [show erratum1C 0 2 = 2 by rw [c0]; rfl, realSign_of_pos (by norm_num)]
      dsimp only [erratum1Part]; rw [hsum_lam, s2, h0, h1, h2]
      funext m; match m with | 0 | 1 | 2 | 3 => dsimp [erratum1SignOf]; norm_num
  | 0, 3 =>
      refine ⟨![0, 1, 0], hnn01, ?_⟩
      rw [show erratum1C 0 3 = -2 by rw [c0]; rfl, realSign_of_neg (by norm_num)]
      dsimp only [erratum1Part]; rw [hsum_lam, s3, h0, h1, h2]
      funext m; match m with | 0 | 1 | 2 | 3 => dsimp [erratum1SignOf]; norm_num
  | 1, 0 =>
      refine ⟨![1, 0, 0], hnn10, ?_⟩
      rw [show erratum1C 1 0 = 1 by rw [c1]; rfl, realSign_of_pos (by norm_num)]
      dsimp only [erratum1Part]; rw [hsum_lam, s0, h0, h1, h2]
      funext m; match m with | 0 | 1 | 2 | 3 => dsimp [erratum1SignOf]; norm_num
  | 1, 1 =>
      refine ⟨![1, 0, 0], hnn10, ?_⟩
      rw [show erratum1C 1 1 = -1 by rw [c1]; rfl, realSign_of_neg (by norm_num)]
      dsimp only [erratum1Part]; rw [hsum_lam, s1, h0, h1, h2]
      funext m; match m with | 0 | 1 | 2 | 3 => dsimp [erratum1SignOf]; norm_num
  | 1, 2 =>
      refine ⟨![0, 1, 0], hnn01, ?_⟩
      rw [show erratum1C 1 2 = 1 by rw [c1]; rfl, realSign_of_pos (by norm_num)]
      dsimp only [erratum1Part]; rw [hsum_lam, s2, h0, h1, h2]
      funext m; match m with | 0 | 1 | 2 | 3 => dsimp [erratum1SignOf]; norm_num
  | 1, 3 =>
      refine ⟨![0, 1, 0], hnn01, ?_⟩
      rw [show erratum1C 1 3 = -1 by rw [c1]; rfl, realSign_of_neg (by norm_num)]
      dsimp only [erratum1Part]; rw [hsum_lam, s3, h0, h1, h2]
      funext m; match m with | 0 | 1 | 2 | 3 => dsimp [erratum1SignOf]; norm_num
  | 2, 2 =>
      refine ⟨![0, 1, 0], hnn01, ?_⟩
      rw [show erratum1C 2 2 = -1 by rw [c2]; rfl, realSign_of_neg (by norm_num)]
      dsimp only [erratum1Part]; rw [hsum_lam, s2, h0, h1, h2]
      funext m; match m with | 0 | 1 | 2 | 3 => dsimp [erratum1SignOf]; norm_num
  | 2, 3 =>
      refine ⟨![0, 1, 0], hnn01, ?_⟩
      rw [show erratum1C 2 3 = 1 by rw [c2]; rfl, realSign_of_pos (by norm_num)]
      dsimp only [erratum1Part]; rw [hsum_lam, s3, h0, h1, h2]
      funext m; match m with | 0 | 1 | 2 | 3 => dsimp [erratum1SignOf]; norm_num

/-- **Erratum 1 Counterexample (`Theorem \ref{th.checkcont}`)**: `erratum1CRN`, `erratum1Part`,
`erratum1C`, and `erratum1Vtilde` satisfy well-posedness, kernel compatibility, `IsContinuousPWL`,
**C1**, **C2**, **C3**, and **C4**, yet fail `SatisfiesConePosDef` and fail to be a PWLR
Lyapunov function (witnessed at `(2, 1, 1, 1)` under unit mass-action kinetics). -/
theorem theorem4_c2_insufficient_counterexample :
    erratum1CRN.IsWellPosedNetwork ∧
      erratum1Part.IsCompatibleWith erratum1CRN ∧
      IsContinuousPWL erratum1Part erratum1C erratum1Vtilde ∧
      SatisfiesC1 erratum1Part erratum1C ∧
      SatisfiesC2 erratum1CRN erratum1C ∧
      SatisfiesC3 erratum1Part erratum1C ∧
      SatisfiesC4 erratum1CRN erratum1Part erratum1C ∧
      ¬ SatisfiesConePosDef erratum1CRN erratum1Part erratum1C ∧
      ¬ IsPWLRLyapunovForFamily erratum1CRN erratum1Part erratum1C erratum1Vtilde ∧
      IsAdmissibleKinetics erratum1CRN (erratum1CRN.massActionKinetics (fun _ ↦ 1)) ∧
      (![2, 1, 1, 1] : Fin 4 → ℝ) ∈ nonnegOrthant (Fin 4) ∧
      erratum1Vtilde (erratum1CRN.massActionKinetics (fun _ ↦ 1) ![2, 1, 1, 1]) = 0 ∧
      erratum1CRN.stoichMatrix *ᵥ
        erratum1CRN.massActionKinetics (fun _ ↦ 1) ![2, 1, 1, 1] ≠ 0 := by
  have hWP : erratum1CRN.IsWellPosedNetwork := by
    rw [ReactionNetwork.isWellPosedNetwork_def, ReactionNetwork.noAutocatalysis_def,
      ReactionNetwork.hasPositiveFluxInKer_def]
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> decide,
      ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, by
        rw [erratum1CRN_stoich]; funext i; match i with | 0 | 1 | 2 | 3 => norm_num⟩⟩
  have hComp : erratum1Part.IsCompatibleWith erratum1CRN := by
    rw [OrderedConicPartition.isCompatibleWith_def]; intro r
    obtain ⟨h0, h1, h2⟩ := erratum1H_mulVec r; rw [erratum1CRN_stoich]
    refine ⟨fun hH ↦ ?_, fun hG ↦ ?_⟩
    · have hH0 : r 0 - r 1 = 0 := by
        have h := congrFun hH 0; dsimp [erratum1Part] at h; rw [h0] at h; exact h
      have hH1 : r 2 - r 3 = 0 := by
        have h := congrFun hH 1; dsimp [erratum1Part] at h; rw [h1] at h; exact h
      funext i; simp only [Pi.zero_apply]; match i with
        | 0 | 1 | 2 | 3 => simp [hH0, hH1]
    · have hG1 : r 0 - r 1 = 0 := by have h := congrFun hG 1; simpa using h
      have hG3 : r 2 - r 3 = 0 := by have h := congrFun hG 3; simpa using h
      funext i; simp only [Pi.zero_apply]; change (erratum1H *ᵥ r) i = 0
      match i with
      | 0 => rw [h0, hG1]
      | 1 => rw [h1, hG3]
      | 2 => rw [h2, hG1, hG3, sub_self]
  have hCont : IsContinuousPWL erratum1Part erratum1C erratum1Vtilde := by
    rw [isContinuousPWL_def]; refine ⟨?_, fun q r hr ↦ ?_⟩
    · have hcHalf : Continuous (fun p : ℝ × ℝ ↦ erratum1HalfV p.1 p.2) := by
        dsimp [erratum1HalfV]; fun_prop
      have hc1 : Continuous fun r : Fin 4 → ℝ ↦ erratum1HalfV (r 0 - r 1) (r 2 - r 3) :=
        hcHalf.comp (Continuous.prodMk ((continuous_apply (0 : Fin 4)).sub (continuous_apply 1))
          ((continuous_apply 2).sub (continuous_apply 3)))
      have hc2 : Continuous fun r : Fin 4 → ℝ ↦ erratum1HalfV (r 1 - r 0) (r 3 - r 2) :=
        hcHalf.comp (Continuous.prodMk ((continuous_apply (1 : Fin 4)).sub (continuous_apply 0))
          ((continuous_apply 3).sub (continuous_apply 2)))
      refine Continuous.if_le hc1 hc2 continuous_const
        ((continuous_apply (0 : Fin 4)).sub (continuous_apply 1)) fun r hr_eq ↦ ?_
      have h0 : r 0 - r 1 = 0 := hr_eq.symm
      have h1 : r 1 - r 0 = 0 := by linarith
      dsimp only [erratum1HalfV]; rw [h0, h1, show r 3 - r 2 = -(r 2 - r 3) by ring]
      rcases le_total 0 (r 2 - r 3) with hv | hv
      · have h2' : max (-(r 2 - r 3)) 0 = 0 := max_eq_right (by linarith)
        have h4' : max (-(-(r 2 - r 3))) 0 = r 2 - r 3 := by
          rw [neg_neg]; exact max_eq_left hv
        simp only [max_eq_left hv, h2', h4', zero_add, add_zero, mul_zero, min_self]
        exact min_eq_right (by linarith : r 2 - r 3 ≤ 2 * (r 2 - r 3))
      · have h2' : max (-(r 2 - r 3)) 0 = -(r 2 - r 3) := max_eq_left (by linarith)
        have h4' : max (-(-(r 2 - r 3))) 0 = 0 := by rw [neg_neg]; exact max_eq_right hv
        simp only [max_eq_right hv, h2', h4', zero_add, add_zero, mul_zero, min_self]
        exact (min_eq_right (by linarith : -(r 2 - r 3) ≤ 2 * -(r 2 - r 3))).symm
    · obtain ⟨h0, h1, h2⟩ := erratum1H_mulVec r; obtain ⟨c0, c1, c2⟩ := erratum1C_mulVec r
      have hi0 := erratum1Part.mem_cone_iff.mp hr 0
      have hi1 := erratum1Part.mem_cone_iff.mp hr 1
      have hi2 := erratum1Part.mem_cone_iff.mp hr 2
      dsimp [erratum1Part] at hi0 hi1 hi2
      rw [h0] at hi0; rw [h1] at hi1; rw [h2] at hi2
      dsimp only [erratum1Vtilde, erratum1HalfV]
      cases q with
      | inl k => match k with
        | 0 =>
            have hu : 0 ≤ r 0 - r 1 := by
              change 0 ≤ (1 : ℝ) * (r 0 - r 1) at hi0; linarith
            have hv : 0 ≤ r 2 - r 3 := by
              change 0 ≤ (1 : ℝ) * (r 2 - r 3) at hi1; linarith
            have huv : r 2 - r 3 ≤ r 0 - r 1 := by
              change 0 ≤ (1 : ℝ) * (r 0 - r 1 - (r 2 - r 3)) at hi2; linarith
            rw [ite_eq_left_iff.mpr fun hn ↦ absurd hu hn, max_eq_left hv,
              max_eq_right (by linarith : -(r 2 - r 3) ≤ 0),
              min_eq_left (by linarith : 2 * (r 2 - r 3) ≤ r 0 - r 1 + (r 2 - r 3)), add_zero,
              fullCoeff_inl]
            change _ = (erratum1C *ᵥ r) 0; rw [c0]
        | 1 =>
            have hu : 0 ≤ r 0 - r 1 := by
              change 0 ≤ (1 : ℝ) * (r 0 - r 1) at hi0; linarith
            have hv : 0 ≤ r 2 - r 3 := by
              change 0 ≤ (1 : ℝ) * (r 2 - r 3) at hi1; linarith
            have huv : r 0 - r 1 ≤ r 2 - r 3 := by
              change 0 ≤ (-1 : ℝ) * (r 0 - r 1 - (r 2 - r 3)) at hi2; linarith
            rw [ite_eq_left_iff.mpr fun hn ↦ absurd hu hn, max_eq_left hv,
              max_eq_right (by linarith : -(r 2 - r 3) ≤ 0),
              min_eq_right (by linarith : r 0 - r 1 + (r 2 - r 3) ≤ 2 * (r 2 - r 3)), add_zero,
              fullCoeff_inl]
            change _ = (erratum1C *ᵥ r) 1; rw [c1]
        | 2 =>
            have hu : 0 ≤ r 0 - r 1 := by
              change 0 ≤ (1 : ℝ) * (r 0 - r 1) at hi0; linarith
            have hv : r 2 - r 3 ≤ 0 := by
              change 0 ≤ (-1 : ℝ) * (r 2 - r 3) at hi1; linarith
            rw [ite_eq_left_iff.mpr fun hn ↦ absurd hu hn, max_eq_right hv, add_zero, mul_zero,
              min_eq_left (by linarith : (0 : ℝ) ≤ r 0 - r 1), zero_add,
              max_eq_left (by linarith : 0 ≤ -(r 2 - r 3)), fullCoeff_inl]
            change _ = (erratum1C *ᵥ r) 2; rw [c2]
      | inr k => match k with
        | 0 =>
            have hu : r 0 - r 1 ≤ 0 := by
              change 0 ≤ (-1 : ℝ) * (r 0 - r 1) at hi0; linarith
            have hv : r 2 - r 3 ≤ 0 := by
              change 0 ≤ (-1 : ℝ) * (r 2 - r 3) at hi1; linarith
            have huv : r 0 - r 1 ≤ r 2 - r 3 := by
              change 0 ≤ (-1 : ℝ) * (r 0 - r 1 - (r 2 - r 3)) at hi2; linarith
            by_cases heq : r 0 - r 1 = 0
            · have hv0 : r 2 - r 3 = 0 := by linarith
              rw [ite_eq_left_iff.mpr fun hn ↦ absurd heq.ge hn, heq, hv0,
                fullCoeff_inr, neg_dotProduct]
              change _ = -((erratum1C *ᵥ r) 0); rw [c0, hv0]; simp
            · have hlt : ¬ (0 ≤ r 0 - r 1) := fun hge ↦ heq (le_antisymm hu hge)
              rw [ite_eq_right_iff.mpr fun hge ↦ absurd hge hlt,
                max_eq_left (by linarith : 0 ≤ r 3 - r 2),
                max_eq_right (by linarith : -(r 3 - r 2) ≤ 0),
                min_eq_left (by linarith : 2 * (r 3 - r 2) ≤ r 1 - r 0 + (r 3 - r 2)), add_zero,
                fullCoeff_inr, neg_dotProduct]
              change _ = -((erratum1C *ᵥ r) 0); rw [c0]; ring
        | 1 =>
            have hu : r 0 - r 1 ≤ 0 := by
              change 0 ≤ (-1 : ℝ) * (r 0 - r 1) at hi0; linarith
            have hv : r 2 - r 3 ≤ 0 := by
              change 0 ≤ (-1 : ℝ) * (r 2 - r 3) at hi1; linarith
            have huv : r 2 - r 3 ≤ r 0 - r 1 := by
              change 0 ≤ (1 : ℝ) * (r 0 - r 1 - (r 2 - r 3)) at hi2; linarith
            by_cases heq : r 0 - r 1 = 0
            · rw [ite_eq_left_iff.mpr fun hn ↦ absurd heq.ge hn, max_eq_right hv, add_zero,
                mul_zero, min_eq_left (by linarith : (0 : ℝ) ≤ r 0 - r 1), zero_add,
                max_eq_left (by linarith : 0 ≤ -(r 2 - r 3)), fullCoeff_inr, neg_dotProduct]
              change _ = -((erratum1C *ᵥ r) 1); rw [c1, heq]; ring
            · have hlt : ¬ (0 ≤ r 0 - r 1) := fun hge ↦ heq (le_antisymm hu hge)
              rw [ite_eq_right_iff.mpr fun hge ↦ absurd hge hlt,
                max_eq_left (by linarith : 0 ≤ r 3 - r 2),
                max_eq_right (by linarith : -(r 3 - r 2) ≤ 0),
                min_eq_right (by linarith : r 1 - r 0 + (r 3 - r 2) ≤ 2 * (r 3 - r 2)), add_zero,
                fullCoeff_inr, neg_dotProduct]
              change _ = -((erratum1C *ᵥ r) 1); rw [c1]; ring
        | 2 =>
            have hu : r 0 - r 1 ≤ 0 := by
              change 0 ≤ (-1 : ℝ) * (r 0 - r 1) at hi0; linarith
            have hv : 0 ≤ r 2 - r 3 := by
              change 0 ≤ (1 : ℝ) * (r 2 - r 3) at hi1; linarith
            by_cases heq : r 0 - r 1 = 0
            · rw [ite_eq_left_iff.mpr fun hn ↦ absurd heq.ge hn, max_eq_left hv,
                max_eq_right (by linarith : -(r 2 - r 3) ≤ 0),
                min_eq_right (by linarith : r 0 - r 1 + (r 2 - r 3) ≤ 2 * (r 2 - r 3)), add_zero,
                fullCoeff_inr, neg_dotProduct]
              change _ = -((erratum1C *ᵥ r) 2); rw [c2, heq]; ring
            · have hlt : ¬ (0 ≤ r 0 - r 1) := fun hge ↦ heq (le_antisymm hu hge)
              rw [ite_eq_right_iff.mpr fun hge ↦ absurd hge hlt,
                max_eq_right (by linarith : r 3 - r 2 ≤ 0), add_zero, mul_zero,
                min_eq_left (by linarith : (0 : ℝ) ≤ r 1 - r 0), zero_add,
                max_eq_left (by linarith : 0 ≤ -(r 3 - r 2)), fullCoeff_inr, neg_dotProduct]
              change _ = -((erratum1C *ᵥ r) 2); rw [c2]; ring
  have hC1 : SatisfiesC1 erratum1Part erratum1C := by
    rw [satisfiesC1_iff_sum]
    obtain ⟨h0, h1, h2⟩ := erratum1H_rows
    obtain ⟨c0, c1, c2⟩ := erratum1C_rows
    intro k; match k with
    | 0 =>
        refine ⟨![0, 2, 0], (isSemipositive_def _).mpr ⟨fun i ↦ by
          match i with | 0 | 1 | 2 => norm_num, ⟨1, by norm_num⟩⟩, ?_⟩
        rw [Fin.sum_univ_three, c0]; dsimp only [erratum1Part, erratum1SignOf]
        rw [h0, h1, h2]; funext j; match j with | 0 | 1 | 2 | 3 => simp
    | 1 =>
        refine ⟨![1, 1, 0], (isSemipositive_def _).mpr ⟨fun i ↦ by
          match i with | 0 | 1 | 2 => norm_num, ⟨0, by norm_num⟩⟩, ?_⟩
        rw [Fin.sum_univ_three, c1]; dsimp only [erratum1Part, erratum1SignOf]
        rw [h0, h1, h2]; funext j; match j with | 0 | 1 | 2 | 3 => simp
    | 2 =>
        refine ⟨![0, 1, 0], (isSemipositive_def _).mpr ⟨fun i ↦ by
          match i with | 0 | 1 | 2 => norm_num, ⟨1, by norm_num⟩⟩, ?_⟩
        rw [Fin.sum_univ_three, c2]; dsimp only [erratum1Part, erratum1SignOf]
        rw [h0, h1, h2]; funext j; match j with | 0 | 1 | 2 | 3 => simp
  have hC2 : SatisfiesC2 erratum1CRN erratum1C := by
    rw [satisfiesC2_def]; intro r
    obtain ⟨c0, c1, c2⟩ := erratum1C_mulVec r; rw [erratum1CRN_stoich]
    refine ⟨fun hCr ↦ ?_, fun hGr ↦ ?_⟩
    · have hC1' : (r 0 - r 1) + (r 2 - r 3) = 0 := by
        have h := congrFun hCr 1; simpa [c1] using h
      have hC2' : -(r 2 - r 3) = 0 := by
        have h := congrFun hCr 2; simpa [c2] using h
      have h01 : r 0 - r 1 = 0 := by linarith
      have h23 : r 2 - r 3 = 0 := by linarith
      funext i; simp only [Pi.zero_apply]; match i with
        | 0 | 1 | 2 | 3 => simp [h01, h23]
    · have hG1 : r 0 - r 1 = 0 := by have h := congrFun hGr 1; simpa using h
      have hG3 : r 2 - r 3 = 0 := by have h := congrFun hGr 3; simpa using h
      funext i; simp only [Pi.zero_apply]; match i with
        | 0 => simp [c0, hG3]
        | 1 => simp [c1, hG1, hG3]
        | 2 => simp [c2, hG3]
  have hC3 : SatisfiesC3 erratum1Part erratum1C := theorem4_c3_of_isContinuousPWL hCont
  have hC4 : SatisfiesC4 erratum1CRN erratum1Part erratum1C := by
    have hcons : ∀ k : Fin 3, HasConsistentReactantSigns erratum1CRN (erratum1C k) := by
      intro k; rw [hasConsistentReactantSigns_def]; intro i _ j₁ hj₁ j₂ hj₂
      rw [mem_activeReactantReactions_iff, erratum1CRN_alpha_pos_iff] at hj₁ hj₂
      rw [← hj₁.2, ← hj₂.2]; exact mul_self_nonneg _
    have hcons_q : ∀ q : Fin 3 ⊕ Fin 3,
        HasConsistentReactantSigns erratum1CRN (fullCoeff erratum1C q) := fun q ↦ match q with
      | Sum.inl k => hcons k
      | Sum.inr k => hasConsistentReactantSigns_neg' (hcons k)
    rw [satisfiesC4_iff_unrestricted]; refine ⟨hcons, fun q i hi ↦ ?_⟩
    obtain ⟨j, hj_ne, hj_pos⟩ := mem_activeReactantSpecies_iff.mp hi
    rw [erratum1CRN_alpha_pos_iff] at hj_pos; subst hj_pos
    rw [commonReactantSign_eq_realSign (hcons_q q)
      (mem_activeReactantReactions_iff.mpr ⟨hj_ne, (erratum1CRN_alpha_pos_iff _ _).mpr rfl⟩)]
    cases q with
    | inl k =>
        rw [fullCoeff_inl] at hj_ne ⊢
        exact erratum1_c4_inl k i hj_ne
    | inr k =>
        rw [fullCoeff_inr, Pi.neg_apply, neg_ne_zero] at hj_ne
        obtain ⟨lam, hlam_nn, heq⟩ := erratum1_c4_inl k i hj_ne
        refine ⟨lam, hlam_nn, ?_⟩
        rw [fullCoeff_inr, Pi.neg_apply, realSign_neg, neg_neg]
        have hswap : ∀ p : Fin 3, erratum1Part.signOf (Sum.inr k) p =
            -erratum1Part.signOf (Sum.inl k) p := fun p ↦ by
          simpa [erratum1Part] using congrFun (erratum1SignOf_spec.2.2 (Sum.inl k)) p
        simp_rw [hswap, neg_smul, smul_neg, Finset.sum_neg_distrib]
        have hneg := congrArg (-·) heq
        simpa [neg_smul] using hneg
  have hNotConePD : ¬ SatisfiesConePosDef erratum1CRN erratum1Part erratum1C := by
    intro hpd
    let w : Fin 4 → ℝ := ![2, 1, 1, 1]
    have hw_cone : w ∈ erratum1Part.cone (Sum.inl 0) :=
      erratum1Part.mem_cone_iff.mpr fun i ↦ by
        obtain ⟨h0, h1, h2⟩ := erratum1H_mulVec w
        dsimp only [erratum1Part]
        match i with
        | 0 => rw [h0]; dsimp [erratum1SignOf, w]; norm_num
        | 1 => rw [h1]; dsimp [erratum1SignOf, w]; norm_num
        | 2 => rw [h2]; dsimp [erratum1SignOf, w]; norm_num
    have hw_C0 : erratum1C 0 ⬝ᵥ w = 0 := by
      change (erratum1C *ᵥ w) 0 = 0; rw [(erratum1C_mulVec w).1]; norm_num [w]
    have hΓw := ((satisfiesConePosDef_def _ _ _).mp hpd 0 w hw_cone).mp hw_C0
    have h0 := congrFun hΓw 0; rw [erratum1CRN_stoich] at h0; norm_num [w] at h0
  have hAdm : IsAdmissibleKinetics erratum1CRN (erratum1CRN.massActionKinetics (fun _ ↦ 1)) :=
    isAdmissibleKinetics_massActionKinetics erratum1CRN fun _ ↦ zero_lt_one
  have hx_nn : (![2, 1, 1, 1] : Fin 4 → ℝ) ∈ nonnegOrthant (Fin 4) := fun i ↦ by
    match i with | 0 | 1 | 2 | 3 => norm_num
  have hRx : erratum1CRN.massActionKinetics (fun _ ↦ 1) ![2, 1, 1, 1] = ![2, 1, 1, 1] := by
    funext j; rw [ReactionNetwork.massActionKinetics_apply, Fin.prod_univ_four]
    match j with | 0 | 1 | 2 | 3 => simp [erratum1CRN]
  have hV0 : erratum1Vtilde (erratum1CRN.massActionKinetics (fun _ ↦ 1) ![2, 1, 1, 1]) = 0 := by
    rw [hRx]; dsimp [erratum1Vtilde, erratum1HalfV]; norm_num
  have hΓ_ne : erratum1CRN.stoichMatrix *ᵥ
      erratum1CRN.massActionKinetics (fun _ ↦ 1) ![2, 1, 1, 1] ≠ 0 := by
    rw [hRx, erratum1CRN_stoich]; intro h0; have := congrFun h0 0; norm_num at this
  have hNotLyap : ¬ IsPWLRLyapunovForFamily erratum1CRN erratum1Part erratum1C erratum1Vtilde :=
    fun hL ↦ hNotConePD (theorem4_conePosDef_of_isPWLRLyapunovForFamily hWP hL)
  exact ⟨hWP, hComp, hCont, hC1, hC2, hC3, hC4, hNotConePD, hNotLyap, hAdm, hx_nn, hV0, hΓ_ne⟩

end Papers.arxiv_1407_0662
