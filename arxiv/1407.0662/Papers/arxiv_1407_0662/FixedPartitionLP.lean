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

public import Papers.arxiv_1407_0662.NecessaryConditions

/-!
# Section V.A: Fixed-Partition Linear Programming Construction and Theorem 11

Formalizes Section V.A (`FixedPartitionLP`, `FixedPartitionLPConvex`, `Theorem \ref{th.fixedH}`,
both the convex equivalence and the sharp cone-positive-definite repair, plus the Erratum 1
counterexample showing **C2** is insufficient without convexity) of M. A. Al-Radhawi and D. Angeli
(`arXiv:1407.0662v2`).
-/

public section

namespace Papers.arxiv_1407_0662

open Filter Matrix Set Topology

/-! ## 4. Section V.A — Fixed-Partition LP Construction and Theorem 11 (`\ref{th.fixedH}`) -/

lemma isSemipositive_iff_nonneg_and_sum_pos {P : Type*} [Fintype P] (ξ : P → ℝ) :
    IsSemipositive ξ ↔ (∀ i, 0 ≤ ξ i) ∧ 0 < ∑ i : P, ξ i := by
  rw [isSemipositive_def]
  refine and_congr_right fun hnn ↦ ⟨fun ⟨i, hi⟩ ↦
    lt_of_lt_of_le hi (Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)),
    fun hsum ↦ by_contra fun hno ↦ by
      push Not at hno
      linarith [Finset.sum_eq_zero (s := (Finset.univ : Finset P))
        fun i _ ↦ le_antisymm (hno i) (hnn i)]⟩
/-- Feasible solution witness for the fixed-partition linear program of Theorem 11
(`Theorem \ref{th.fixedH}`, L596--605) over a partition `Part` refining the stoichiometric
sign cones via `qOf : K → S → ℝ`. -/
structure FixedPartitionLPSolution {S P R K : Type*} [Fintype P] [DecidableEq P]
    [Fintype R] [DecidableEq R] (N : ReactionNetwork S R) (Part : OrderedConicPartition P R K)
    (qOf : K → S → ℝ) (C : Matrix K R ℝ) where
  /-- Nonnegative conic multipliers $\xi_k > 0$ (semipositive) for **C1**. -/
  xi : K → P → ℝ
  /-- Reaction-sign multipliers $\zeta_k$ for **C4**. -/
  zeta : K → R → ℝ
  /-- Continuity multipliers $\eta_{kj}$ across neighbor chambers $j \in \mathcal{N}_k$ (**C3**). -/
  eta : K → K ⊕ K → ℝ
  /-- Semipositivity $\xi_k \ge 0$, $\mathbf{1}^T \xi_k > 0$ (L602). -/
  xi_semipositive : ∀ k : K, IsSemipositive (xi k)
  /-- **C1** equation $c_k^T = \xi_k^T \Sigma_k H$ (L599). -/
  c_eq_xi : ∀ k : K, C k = xi k ᵥ* (signDiag (Part.signOf (Sum.inl k)) * Part.H)
  /-- Nonnegativity $\zeta_{kj} \ge 0$ for non-inflow reactions $j \notin \mathcal{I}$ (L603). -/
  zeta_nonneg : ∀ k : K, ∀ j ∉ N.inflowReactions, 0 ≤ zeta k j
  /-- **C4** linear encoding $c_k^T = \zeta_k^T B_{q_k}$ (L600). -/
  c_eq_zeta : ∀ k : K, C k = signConstraintDiag N (qOf k) *ᵥ zeta k
  /-- **C3** equation $c_k - c_j = \eta_{kj} \sigma_{k s_{kj}} h_{s_{kj}}$ (L601). -/
  c_sub_eq_eta : ∀ (k : K) (j : K ⊕ K), j ∈ neighborSet Part (Sum.inl k) →
    C k - fullCoeff C j = eta k j • (Part.signOf (Sum.inl k)
      (switchedRow Part (Sum.inl k) j) • Part.H (switchedRow Part (Sum.inl k) j))
/-- Feasibility of the general fixed-partition linear program of Theorem 11
(`Theorem \ref{th.fixedH}`, L596--605). -/
def FixedPartitionLP {S P R K : Type*} [Fintype P] [DecidableEq P] [Fintype R] [DecidableEq R]
    (N : ReactionNetwork S R) (Part : OrderedConicPartition P R K)
    (qOf : K → S → ℝ) (C : Matrix K R ℝ) : Prop :=
  Nonempty (FixedPartitionLPSolution N Part qOf C)
lemma fixedPartitionLP_def {S P R K : Type*} [Fintype P] [DecidableEq P] [Fintype R]
    [DecidableEq R] (N : ReactionNetwork S R) (Part : OrderedConicPartition P R K)
    (qOf : K → S → ℝ) (C : Matrix K R ℝ) :
    FixedPartitionLP N Part qOf C ↔ Nonempty (FixedPartitionLPSolution N Part qOf C) := by rfl
/-- Feasibility of the convex fixed-partition linear program (`\eta_{kj} \ge 0`, Theorem 11
L606). -/
def FixedPartitionLPConvex {S P R K : Type*} [Fintype P] [DecidableEq P] [Fintype R]
    [DecidableEq R] (N : ReactionNetwork S R) (Part : OrderedConicPartition P R K)
    (qOf : K → S → ℝ) (C : Matrix K R ℝ) : Prop :=
  ∃ sol : FixedPartitionLPSolution N Part qOf C,
    ∀ (k : K) (j : K ⊕ K), j ∈ neighborSet Part (Sum.inl k) → 0 ≤ sol.eta k j
lemma fixedPartitionLPConvex_def {S P R K : Type*} [Fintype P] [DecidableEq P] [Fintype R]
    [DecidableEq R] (N : ReactionNetwork S R) (Part : OrderedConicPartition P R K)
    (qOf : K → S → ℝ) (C : Matrix K R ℝ) :
    FixedPartitionLPConvex N Part qOf C ↔
      ∃ sol : FixedPartitionLPSolution N Part qOf C,
        ∀ (k : K) (j : K ⊕ K), j ∈ neighborSet Part (Sum.inl k) → 0 ≤ sol.eta k j := by rfl
lemma FixedPartitionLPConvex.fixedPartitionLP {S P R K : Type*} [Fintype P] [DecidableEq P]
    [Fintype R] [DecidableEq R] {N : ReactionNetwork S R} {Part : OrderedConicPartition P R K}
    {qOf : K → S → ℝ} {C : Matrix K R ℝ} (h : FixedPartitionLPConvex N Part qOf C) :
    FixedPartitionLP N Part qOf C :=
  let ⟨sol, _⟩ := (fixedPartitionLPConvex_def N Part qOf C).mp h
  (fixedPartitionLP_def N Part qOf C).mpr ⟨sol⟩
private lemma neighborSet_inr_swap {P R K : Type*} [Fintype P] [DecidableEq P] [Fintype R]
    (Part : OrderedConicPartition P R K) {k : K} {j : K ⊕ K}
    (hj : j ∈ neighborSet Part (Sum.inr k)) : Sum.swap j ∈ neighborSet Part (Sum.inl k) ∧
      switchedRow Part (Sum.inr k) j = switchedRow Part (Sum.inl k) (Sum.swap j) := by
  let j' := Sum.swap j; let s := switchedRow Part (Sum.inr k) j
  have hs_red := switchedRow_mem_reducedRows hj
  have hsymm_j : ∀ i, Part.signOf j' i = -Part.signOf j i := fun i ↦ congrFun (Part.symm_signOf j) i
  have hsymm_k : ∀ i, Part.signOf (.inr k) i = -Part.signOf (.inl k) i := fun i ↦ by
    simpa using congrFun (Part.symm_signOf (.inl k)) i
  have hs_ne : Part.signOf (.inl k) s ≠ Part.signOf j' s := by
    rw [← neg_neg (Part.signOf (.inl k) s), ← hsymm_k s, hsymm_j s]
    exact fun h ↦ signOf_switchedRow_ne hj (neg_inj.mp h)
  have hother : ∀ i, ¬ RowProportional Part.H i s → Part.signOf j' i = Part.signOf (.inl k) i :=
    fun i hn ↦ by rw [hsymm_j i, signOf_eq_of_not_rowProportional hj hn, hsymm_k i, neg_neg]
  have hdist_pos : 0 < regionDist Part (.inl k) j' := Nat.pos_of_ne_zero fun h0 ↦
    hs_ne (congrFun (congrArg Part.signOf ((regionDist_eq_zero_iff Part).mp h0)) s)
  have hdist_le : regionDist Part (.inl k) j' ≤ 1 := by
    by_contra hgt; have hgt1 : 1 < regionDist Part (.inl k) j' := Nat.lt_of_not_ge hgt
    obtain ⟨seq, -, -, hstep⟩ := exists_neighbor_chain Part (rfl : regionDist Part (.inl k) j' = _)
    let m₀ : Fin (regionDist Part (.inl k) j') := ⟨0, by omega⟩
    let m₁ : Fin (regionDist Part (.inl k) j') := ⟨1, by omega⟩
    have hs_eq : ∀ m : Fin (regionDist Part (.inl k) j'),
        switchedRow Part (seq m.castSucc) (seq m.succ) = s := fun m ↦
      eq_of_mem_reducedRows_of_rowProportional (switchedRow_mem_reducedRows
        (mem_neighborSet_iff.mpr ((regionDist_comm _ _ _).trans (hstep m).1))) hs_red
        (by_contra fun hn ↦ (hstep m).2.2 (hother _ hn).symm)
    have hneg0 := signOf_switchedRow_eq_neg
      (mem_neighborSet_iff.mpr ((regionDist_comm _ _ _).trans (hstep m₀).1))
    have h20 := (hstep m₀).2.1; have h21 := (hstep m₁).2.1
    rw [hs_eq m₀] at hneg0 h20; rw [hs_eq m₁] at h21
    rw [h20, show seq m₀.succ = seq m₁.castSucc from rfl, h21] at hneg0
    exact isSignVector_ne_zero (Part.isSignVector_signOf (.inl k)) s (by linarith)
  have hj' : j' ∈ neighborSet Part (.inl k) := by rw [mem_neighborSet_iff, regionDist_comm]; omega
  exact ⟨hj', eq_switchedRow_of_mem_reducedRows hj' hs_red hs_ne⟩
private lemma c1_c3_c4_of_fixedPartitionLPSolution {S P R K : Type*} [Fintype P] [DecidableEq P]
    [Fintype R] [DecidableEq R] [Finite K] {N : ReactionNetwork S R}
    {Part : OrderedConicPartition P R K} {qOf : K → S → ℝ}
    (hqOf_sign : ∀ k : K, IsSignVector (qOf k))
    (hqOf_ref : ∀ k : K, Part.cone (Sum.inl k) ⊆ signCone N.stoichMatrix (qOf k))
    {C : Matrix K R ℝ} (sol : FixedPartitionLPSolution N Part qOf C) :
    SatisfiesC1 Part C ∧ SatisfiesC3 Part C ∧ SatisfiesC4 N Part C ∧
      ((∀ (k : K) (j : K ⊕ K), j ∈ neighborSet Part (Sum.inl k) → 0 ≤ sol.eta k j) →
        SatisfiesC3Convex Part C) := by
  classical
  have hsymm_k : ∀ k i, Part.signOf (.inr k) i = -Part.signOf (.inl k) i := fun k i ↦ by
    simpa using congrFun (Part.symm_signOf (.inl k)) i
  have hC3_pair : ∀ (q j : K ⊕ K), j ∈ neighborSet Part q →
      ∃ η : ℝ, fullCoeff C q - fullCoeff C j = η • Part.H (switchedRow Part q j) ∧
        ((∀ (k' : K) (j' : K ⊕ K), j' ∈ neighborSet Part (.inl k') → 0 ≤ sol.eta k' j') →
          0 ≤ η * Part.signOf q (switchedRow Part q j)) := fun q j hj ↦ by
    cases q with
    | inl k =>
      let s := switchedRow Part (.inl k) j
      refine ⟨sol.eta k j * Part.signOf (.inl k) s, by rw [fullCoeff_inl, sol.c_sub_eq_eta k j hj,
        smul_smul], fun hnn ↦ ?_⟩
      rw [mul_assoc, isSignVector_mul_self (Part.isSignVector_signOf (.inl k)) s, mul_one]
      exact hnn k j hj
    | inr k =>
      obtain ⟨hj', hs_eq⟩ := neighborSet_inr_swap Part hj; let j' := Sum.swap j
      let s := switchedRow Part (.inr k) j
      have hsub := sol.c_sub_eq_eta k j' hj'; rw [← hs_eq] at hsub
      refine ⟨sol.eta k j' * Part.signOf (.inr k) s, ?_, fun hnn ↦ ?_⟩
      · have hneg : fullCoeff C (.inr k) - fullCoeff C j = -(C k - fullCoeff C j') := by
          cases j <;> simp only [j', Sum.swap_inl, Sum.swap_inr, fullCoeff_inr, fullCoeff_inl] <;>
            abel
        rw [hneg, hsub, ← neg_smul, smul_smul, hsymm_k k s]; congr 1; ring
      · rw [mul_assoc, isSignVector_mul_self (Part.isSignVector_signOf (.inr k)) s, mul_one]
        exact hnn k j' hj'
  have hreac_sign : ∀ (k : K) {i : S} {j : R}, C k j ≠ 0 → 0 < N.alpha i j →
      realSign (C k j) = -(qOf k i) := fun k {i j} hcj hal ↦ by
    have hζ_nn := sol.zeta_nonneg k j (by
      rw [ReactionNetwork.mem_inflowReactions_iff]
      exact Set.nonempty_iff_ne_empty.mp ⟨i, N.mem_reactantsOf_iff.mpr hal⟩)
    have hce : C k j = signConstraintVec N (qOf k) j * sol.zeta k j := by
      simpa [signConstraintDiag_mulVec_apply] using congrFun (sol.c_eq_zeta k) j
    rw [hce] at hcj ⊢; have hB_ne := left_ne_zero_of_mul hcj
    have hζ_pos : 0 < sol.zeta k j := lt_of_le_of_ne hζ_nn (right_ne_zero_of_mul hcj).symm
    rw [signConstraintVec_of_consistent_signs (hqOf_sign k) (N.mem_reactantsOf_iff.mpr hal)
      fun i₁ hi₁ i₂ hi₂ ↦ by_contra fun hlt ↦
        hB_ne (signConstraintVec_of_mixed_signs ⟨i₁, hi₁, i₂, hi₂, not_le.mp hlt⟩)]
    rcases (isSignVector_def (qOf k)).mp (hqOf_sign k) i with h | h
    · rw [h, neg_mul, one_mul, realSign_of_neg (neg_lt_zero.mpr hζ_pos)]
    · rw [h, neg_neg, one_mul, realSign_of_pos hζ_pos]
  have hcons : ∀ k : K, HasConsistentReactantSigns N (C k) := fun k ↦
    (hasConsistentReactantSigns_def N (C k)).mpr fun i _ j₁ hj₁ j₂ hj₂ ↦ by
      rw [mem_activeReactantReactions_iff] at hj₁ hj₂
      rw [hreac_sign k hj₁.1 hj₁.2, hreac_sign k hj₂.1 hj₂.2]
      nlinarith [mul_self_nonneg (qOf k i)]
  have hC4 : SatisfiesC4 N Part C :=
    (satisfiesC4_iff_unrestricted N Part C).mpr ⟨hcons, fun q i hi ↦ by
    have hcommon : ∀ k, i ∈ activeReactantSpecies N (C k) → commonReactantSign N (C k) i =
        -(qOf k i) := fun k hik ↦ let ⟨j, hcj, hal⟩ := mem_activeReactantSpecies_iff.mp hik
      (commonReactantSign_eq_realSign (hcons k) (mem_activeReactantReactions_iff.mpr
        ⟨hcj, hal⟩)).trans (hreac_sign k hcj hal)
    have hfarkas : ∀ k : K, ∃ lam : P → ℝ, (∀ p, 0 ≤ lam p) ∧ (qOf k i) • N.stoichMatrix i =
        ∑ p : P, lam p • (Part.signOf (.inl k) p • Part.H p) := fun k ↦ by
      simpa [neg_smul] using farkas_nonpos_cone (fun p ↦ Part.signOf (.inl k) p • Part.H p)
        ((-(qOf k i)) • N.stoichMatrix i) fun r hr ↦ by
          rw [smul_dotProduct, smul_eq_mul, neg_mul, Left.neg_nonpos_iff]
          exact mem_signCone_iff.mp (hqOf_ref k (Part.mem_cone_iff.mpr fun p ↦ by
            have hp := hr p; rwa [smul_dotProduct, smul_eq_mul] at hp)) i
    cases q with
    | inl k =>
      obtain ⟨lam, hnn, heq⟩ := hfarkas k; refine ⟨lam, hnn, ?_⟩
      rwa [fullCoeff_inl, hcommon k (by simpa [fullCoeff_inl] using hi), neg_neg]
    | inr k =>
      obtain ⟨lam, hnn, heq⟩ := hfarkas k; refine ⟨lam, hnn, ?_⟩
      obtain ⟨j, hj_ne, hj_pos⟩ := mem_activeReactantSpecies_iff.mp hi
      simp only [fullCoeff_inr, Pi.neg_apply, neg_ne_zero] at hj_ne
      rw [fullCoeff_inr, commonReactantSign_eq_realSign (hasConsistentReactantSigns_neg (hcons k))
          (mem_activeReactantReactions_iff.mpr ⟨neg_ne_zero.mpr hj_ne, hj_pos⟩),
        Pi.neg_apply, realSign_neg, ← commonReactantSign_eq_realSign (hcons k)
          (mem_activeReactantReactions_iff.mpr ⟨hj_ne, hj_pos⟩),
        hcommon k (mem_activeReactantSpecies_iff.mpr ⟨j, hj_ne, hj_pos⟩), neg_neg]
      have hneg := congrArg Neg.neg heq
      rw [← neg_smul] at hneg; rw [hneg, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [hsymm_k k p, neg_smul, smul_neg]⟩
  exact ⟨(satisfiesC1_def Part C).mpr fun k ↦ ⟨sol.xi k, sol.xi_semipositive k, sol.c_eq_xi k⟩,
    (satisfiesC3_def Part C).mpr fun q j hj ↦ let ⟨η, heq, _⟩ := hC3_pair q j hj; ⟨η, heq⟩,
    hC4, fun hnn ↦ (satisfiesC3Convex_def Part C).mpr fun q j hj ↦
      let ⟨η, heq, hpos⟩ := hC3_pair q j hj; ⟨η, hpos hnn, heq⟩⟩
private lemma fixedPartitionLPSolution_of_isPWLR {S P R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype P] [DecidableEq P] [Fintype R] [DecidableEq R] [Fintype K]
    {N : ReactionNetwork S R} (hAG1 : N.NoAutocatalysis) {Part : OrderedConicPartition P R K}
    {qOf : K → S → ℝ} (hqOf_sign : ∀ k : K, IsSignVector (qOf k))
    (hqOf_ref : ∀ k : K, Part.cone (Sum.inl k) ⊆ signCone N.stoichMatrix (qOf k))
    {C : Matrix K R ℝ} {Vtilde : (R → ℝ) → ℝ}
    (hFam : IsPWLRLyapunovForFamily N Part C Vtilde) :
    ∃ sol : FixedPartitionLPSolution N Part qOf C,
      (ConvexOn ℝ Set.univ Vtilde →
        ∀ (k : K) (j : K ⊕ K), j ∈ neighborSet Part (Sum.inl k) → 0 ≤ sol.eta k j) := by
  classical have hPWL := ((isPWLRLyapunovForFamily_def N Part C Vtilde).mp hFam).2.1
  have hC4 := satisfiesC4_of_isPWLR hAG1 hFam
  choose ξ hξ_semi hξ_eq using (satisfiesC1_def Part C).mp (satisfiesC1_of_isPWLR hFam)
  choose η₀ hη₀_eq using (satisfiesC3_def Part C).mp (satisfiesC3_of_isPWLR hPWL)
  let _ : ∀ k : K, DecidablePred (· ∈ neighborSet Part (.inl k)) := fun _ ↦ Classical.decPred _
  let η : K → K ⊕ K → ℝ := fun k j ↦
    if hj : j ∈ neighborSet Part (.inl k) then
      η₀ (.inl k) j hj * Part.signOf (.inl k) (switchedRow Part (.inl k) j) else 0
  let ζ : K → R → ℝ := fun k j ↦ signConstraintVec N (qOf k) j * C k j
  have hζ_prop : ∀ k : K,
      (∀ j ∉ N.inflowReactions, 0 ≤ ζ k j) ∧ C k = signConstraintDiag N (qOf k) *ᵥ ζ k := by
    intro k; obtain ⟨r₁, hr₁⟩ := Part.interior_cone_nonempty (.inl k)
    obtain ⟨hζ_nn, hmul_eq⟩ := signConstraint_factor_of_c4 (hqOf_sign k) fun {i j} hij hcj ↦
      reactant_sign_prod_nonpos_of_c4 (Part.cone_def (.inl k) ▸ interior_subset hr₁) (hqOf_sign k)
        (fun i' hi' ↦ pos_stoich_of_mem_interior_signCone (hqOf_sign k)
          (interior_mono (hqOf_ref k) hr₁) hi')
        (((satisfiesC4_def N Part C).mp hC4).1 k) (fun i hi ↦ by
          obtain ⟨lam, hnn, -, hc⟩ := ((satisfiesC4_def N Part C).mp hC4).2 (.inl k) i
            (by simpa [fullCoeff_inl] using hi)
          exact ⟨lam, hnn, by simpa [fullCoeff_inl] using hc⟩)
        hij hcj fun h0 ↦ (stoichMatrix_neg_of_alpha hAG1 hij).ne (congrFun h0 j)
    exact ⟨hζ_nn, by rw [signConstraintDiag_mulVec_apply]; exact hmul_eq.symm⟩
  let sol : FixedPartitionLPSolution N Part qOf C :=
    { xi := ξ, zeta := ζ, eta := η, xi_semipositive := hξ_semi, c_eq_xi := hξ_eq
      zeta_nonneg := fun k ↦ (hζ_prop k).1, c_eq_zeta := fun k ↦ (hζ_prop k).2
      c_sub_eq_eta := fun k j hj ↦ by
        dsimp [η]; simp only [hj, ↓reduceDIte]
        rw [smul_smul, mul_assoc, isSignVector_mul_self (Part.isSignVector_signOf (.inl k)) _,
          mul_one]; simpa [fullCoeff_inl] using hη₀_eq (.inl k) j hj }
  refine ⟨sol, fun hconv k j hj ↦ ?_⟩
  obtain ⟨r₀, rj, α, hr₀, hrj, hα0, hα1, -, -, hy_mem⟩ := boundary_facet_witness Part hj
  have hineq := hconv.2 (Set.mem_univ r₀) (Set.mem_univ rj) (sub_nonneg.mpr hα1.le) hα0.le
    (sub_add_cancel 1 α)
  have hV := ((isContinuousPWL_def Part C Vtilde).mp hPWL).2
  rw [hV (.inl k) _ hy_mem.1, hV (.inl k) r₀ (interior_subset hr₀), hV j rj (interior_subset hrj),
    fullCoeff_inl, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul] at hineq
  have hdiff : (C k - fullCoeff C j) ⬝ᵥ rj ≤ 0 := by
    rw [sub_dotProduct]; have hα : α * (C k ⬝ᵥ rj) ≤ α * (fullCoeff C j ⬝ᵥ rj) := by
      change (1 - α) * (C k ⬝ᵥ r₀) + α * (C k ⬝ᵥ rj) ≤
        (1 - α) * (C k ⬝ᵥ r₀) + α * (fullCoeff C j ⬝ᵥ rj) at hineq; linarith
    linarith [le_of_mul_le_mul_left hα hα0]
  let s := switchedRow Part (.inl k) j
  rw [sol.c_sub_eq_eta k j hj, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hdiff
  have hs_neg : Part.signOf (.inl k) s * (Part.H s ⬝ᵥ rj) < 0 := by
    have := Part.mem_interior_cone_iff.mp hrj s; rw [signOf_switchedRow_eq_neg hj, neg_mul] at this
    change -(Part.signOf (.inl k) s * (Part.H s ⬝ᵥ rj)) > 0 at this; linarith
  exact nonneg_of_mul_nonpos_left hdiff hs_neg
/-- **Theorem 11 (General Sharp Form, `Theorem \ref{th.fixedH}`, Erratum 1 Repair)**: over a
fixed compatible partition `Part` refining the stoichiometric sign cones via `qOf`, there exists
a PWLR Lyapunov function `(Part, C, Vtilde)` for $\mathscr{N}_\Gamma$ if and only if the
fixed-partition LP `FixedPartitionLP N Part qOf C` is feasible and `SatisfiesConePosDef N Part C`
holds. -/
theorem theorem11_fixedH {S P R K : Type*} [Fintype S] [DecidableEq S] [Fintype P] [DecidableEq P]
    [Fintype R] [DecidableEq R] [Fintype K] {N : ReactionNetwork S R} (hN : N.IsWellPosedNetwork)
    {Part : OrderedConicPartition P R K} (hCompat : Part.IsCompatibleWith N)
    {qOf : K → S → ℝ} (hqOf_sign : ∀ k : K, IsSignVector (qOf k))
    (hqOf_ref : ∀ k : K, Part.cone (Sum.inl k) ⊆ signCone N.stoichMatrix (qOf k))
    (C : Matrix K R ℝ) :
    FixedPartitionLP N Part qOf C ∧ SatisfiesConePosDef N Part C ↔
      ∃ Vtilde : (R → ℝ) → ℝ, IsPWLRLyapunovForFamily N Part C Vtilde := by
  constructor
  · rintro ⟨hLP, hPosDef⟩; obtain ⟨sol⟩ := (fixedPartitionLP_def N Part qOf C).mp hLP
    obtain ⟨hC1, hC3, hC4, -⟩ := c1_c3_c4_of_fixedPartitionLPSolution hqOf_sign hqOf_ref sol
    exact isPWLRLyapunovForFamily_of_conditions hCompat hC1 hPosDef hC3 hC4
  · rintro ⟨Vtilde, hFam⟩
    obtain ⟨sol, -⟩ := fixedPartitionLPSolution_of_isPWLR
      (N.isWellPosedNetwork_def.mp hN).1 hqOf_sign hqOf_ref hFam
    exact ⟨(fixedPartitionLP_def N Part qOf C).mpr ⟨sol⟩, satisfiesConePosDef_of_isPWLR hFam⟩
/-- **Theorem 11 (Convex Form, `Theorem \ref{th.fixedH}`, L606)**: adding the linear constraint
$\eta_{kj} \ge 0$ (`FixedPartitionLPConvex`) together with **C2** ($\ker C = \ker \Gamma$) is
equivalent to the existence of a **convex** PWLR Lyapunov function `(Part, C, Vtilde)` for
$\mathscr{N}_\Gamma$. -/
theorem theorem11_fixedH_convex {S P R K : Type*} [Fintype S] [DecidableEq S] [Fintype P]
    [DecidableEq P] [Fintype R] [DecidableEq R] [Fintype K] {N : ReactionNetwork S R}
    (hN : N.IsWellPosedNetwork) {Part : OrderedConicPartition P R K}
    (hCompat : Part.IsCompatibleWith N)
    {qOf : K → S → ℝ} (hqOf_sign : ∀ k : K, IsSignVector (qOf k))
    (hqOf_ref : ∀ k : K, Part.cone (Sum.inl k) ⊆ signCone N.stoichMatrix (qOf k))
    (C : Matrix K R ℝ) :
    FixedPartitionLPConvex N Part qOf C ∧ SatisfiesC2 N C ↔
      ∃ Vtilde : (R → ℝ) → ℝ,
        IsPWLRLyapunovForFamily N Part C Vtilde ∧ ConvexOn ℝ Set.univ Vtilde := by
  constructor
  · rintro ⟨hLP, hC2⟩; obtain ⟨sol, hη_nn⟩ := (fixedPartitionLPConvex_def N Part qOf C).mp hLP
    obtain ⟨hC1, hC3, hC4, hC3conv⟩ := c1_c3_c4_of_fixedPartitionLPSolution hqOf_sign hqOf_ref sol
    have hConvC3 := hC3conv hη_nn
    have hPosDef : SatisfiesConePosDef N Part C :=
      (satisfiesConePosDef_def N Part C).mpr fun k r hr ↦
        ⟨fun hCk ↦ ((satisfiesC2_def N C).mp hC2 r).mp (funext fun k' ↦ by
          change C k' ⬝ᵥ r = 0
          have h1 : C k' ⬝ᵥ r ≤ 0 := by
            simpa [hCk] using fullCoeff_dotProduct_le_of_c3Convex hConvC3 (q₂ := Sum.inl k') hr
          have h2 : (-C k') ⬝ᵥ r ≤ 0 := by
            simpa [hCk] using fullCoeff_dotProduct_le_of_c3Convex hConvC3 (q₂ := Sum.inr k') hr
          rw [neg_dotProduct] at h2; linarith),
        fun hΓr ↦ congrFun (((satisfiesC2_def N C).mp hC2 r).mpr hΓr) k⟩
    obtain ⟨Vtilde, hFam⟩ := isPWLRLyapunovForFamily_of_conditions hCompat hC1 hPosDef hC3 hC4
    have hV := ((isContinuousPWL_def Part C Vtilde).mp
      ((isPWLRLyapunovForFamily_def N Part C Vtilde).mp hFam).2.1).2
    refine ⟨Vtilde, hFam, convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    obtain ⟨q, hq⟩ := Part.exists_mem_cone (a • x + b • y)
    obtain ⟨qx, hqx⟩ := Part.exists_mem_cone x; obtain ⟨qy, hqy⟩ := Part.exists_mem_cone y
    rw [hV q _ hq, hV qx x hqx, hV qy y hqy, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (fullCoeff_dotProduct_le_of_c3Convex hConvC3 hqx) ha)
      (mul_le_mul_of_nonneg_left (fullCoeff_dotProduct_le_of_c3Convex hConvC3 hqy) hb)
  · rintro ⟨Vtilde, hFam, hconv⟩
    obtain ⟨sol, hconv_η⟩ := fixedPartitionLPSolution_of_isPWLR
      (N.isWellPosedNetwork_def.mp hN).1 hqOf_sign hqOf_ref hFam
    have hPosDef := satisfiesConePosDef_of_isPWLR hFam
    refine ⟨(fixedPartitionLPConvex_def N Part qOf C).mpr ⟨sol, hconv_η hconv⟩,
      (satisfiesC2_def N C).mpr fun r ↦ ⟨fun hCr ↦ ?_, fun hΓr ↦ funext fun k ↦
        ((satisfiesConePosDef_def N Part C).mp hPosDef k r
          (mem_cone_of_compatible_mulVec_zero hCompat hΓr (Sum.inl k))).mpr hΓr⟩⟩
    obtain ⟨q, hq⟩ := Part.exists_mem_cone r
    refine (fullCoeff_dotProduct_eq_zero_iff_of_conePosDef hPosDef hq).mp ?_
    cases q with
    | inl k => exact congrFun hCr k
    | inr k => rw [fullCoeff_inr, neg_dotProduct]; change -((C *ᵥ r) k) = 0; simp [hCr]
private lemma stoichSignPartition_refinement_aux {S P R K : Type*} [Finite S] [Fintype R]
    {N : ReactionNetwork S R} (hAG2 : N.HasPositiveFluxInKer)
    (hne : Nonempty (stoichNonZeroRows N)) {Part : OrderedConicPartition P R K}
    (qIdx : K → Fin (stoichSignPartitionHalfCount hAG2 hne) ⊕
      Fin (stoichSignPartitionHalfCount hAG2 hne))
    (hq_ref : ∀ k : K, Part.cone (Sum.inl k) ⊆ (stoichSignPartition hAG2 hne).cone (qIdx k)) :
    (∀ k, IsSignVector (stoichSignExtend N ((stoichSignPartition hAG2 hne).signOf (qIdx k)))) ∧
      (∀ k, Part.cone (Sum.inl k) ⊆ signCone N.stoichMatrix
        (stoichSignExtend N ((stoichSignPartition hAG2 hne).signOf (qIdx k)))) :=
  ⟨fun k ↦ isSignVector_stoichSignExtend ((stoichSignPartition hAG2 hne).isSignVector_signOf _),
    fun k ↦ by
      have hcone : (stoichSignPartition hAG2 hne).cone (qIdx k) = signCone N.stoichMatrix
          (stoichSignExtend N ((stoichSignPartition hAG2 hne).signOf (qIdx k))) := by
        rw [OrderedConicPartition.cone_def, stoichSignPartition_H, ← signCone_stoichSignExtend]
      exact hcone ▸ hq_ref k⟩
/-- **Theorem 11 (`stoichSignPartition`-Indexed General Form)**: specializes `theorem11_fixedH`
to an explicit partition-refinement map `qIdx` into `stoichSignPartition`. -/
theorem theorem11_fixedH_stoichSignPartition {S P R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype P] [DecidableEq P] [Fintype R] [DecidableEq R] [Fintype K]
    {N : ReactionNetwork S R} (hN : N.IsWellPosedNetwork) (hne : Nonempty (stoichNonZeroRows N))
    {Part : OrderedConicPartition P R K} (hCompat : Part.IsCompatibleWith N)
    (qIdx : K → Fin (stoichSignPartitionHalfCount (N.isWellPosedNetwork_def.mp hN).2 hne) ⊕
      Fin (stoichSignPartitionHalfCount (N.isWellPosedNetwork_def.mp hN).2 hne))
    (hq_ref : ∀ k : K, Part.cone (Sum.inl k) ⊆
      (stoichSignPartition (N.isWellPosedNetwork_def.mp hN).2 hne).cone (qIdx k))
    (C : Matrix K R ℝ) :
    let qOf := fun k ↦ stoichSignExtend N
      ((stoichSignPartition (N.isWellPosedNetwork_def.mp hN).2 hne).signOf (qIdx k))
    FixedPartitionLP N Part qOf C ∧ SatisfiesConePosDef N Part C ↔
      ∃ Vtilde : (R → ℝ) → ℝ, IsPWLRLyapunovForFamily N Part C Vtilde :=
  let h := stoichSignPartition_refinement_aux (N.isWellPosedNetwork_def.mp hN).2 hne qIdx hq_ref
  theorem11_fixedH hN hCompat h.1 h.2 C
/-- **Theorem 11 (`stoichSignPartition`-Indexed Convex Form)**: specializes
`theorem11_fixedH_convex` to an explicit partition-refinement map `qIdx` into
`stoichSignPartition`. -/
theorem theorem11_fixedH_convex_stoichSignPartition {S P R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype P] [DecidableEq P] [Fintype R] [DecidableEq R] [Fintype K]
    {N : ReactionNetwork S R} (hN : N.IsWellPosedNetwork) (hne : Nonempty (stoichNonZeroRows N))
    {Part : OrderedConicPartition P R K} (hCompat : Part.IsCompatibleWith N)
    (qIdx : K → Fin (stoichSignPartitionHalfCount (N.isWellPosedNetwork_def.mp hN).2 hne) ⊕
      Fin (stoichSignPartitionHalfCount (N.isWellPosedNetwork_def.mp hN).2 hne))
    (hq_ref : ∀ k : K, Part.cone (Sum.inl k) ⊆
      (stoichSignPartition (N.isWellPosedNetwork_def.mp hN).2 hne).cone (qIdx k))
    (C : Matrix K R ℝ) :
    let qOf := fun k ↦ stoichSignExtend N
      ((stoichSignPartition (N.isWellPosedNetwork_def.mp hN).2 hne).signOf (qIdx k))
    FixedPartitionLPConvex N Part qOf C ∧ SatisfiesC2 N C ↔
      ∃ Vtilde : (R → ℝ) → ℝ,
        IsPWLRLyapunovForFamily N Part C Vtilde ∧ ConvexOn ℝ Set.univ Vtilde :=
  let h := stoichSignPartition_refinement_aux (N.isWellPosedNetwork_def.mp hN).2 hne qIdx hq_ref
  theorem11_fixedH_convex hN hCompat h.1 h.2 C

/-! ## 5. Erratum 1 Counterexample: `FixedPartitionLP ∧ SatisfiesC2` Without Convexity -/

private lemma fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  rcases k with ⟨_ | _ | _ | k, hk⟩
  exacts [Or.inl rfl, Or.inr (.inl rfl), Or.inr (.inr rfl), by omega]
/-- Two-species, three-reaction chain network $0 \to X_0 \to X_1 \to 0$ witnessing Erratum 1. -/
def chainNet : ReactionNetwork (Fin 2) (Fin 3) where
  alpha := !![1, 0, 0; 0, 1, 0]; beta := !![0, 0, 1; 1, 0, 0]
/-- Three-row partition generator matrix $H$ for `chainNet` ($h_2 = h_0 + h_1$). -/
def chainH : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(-1 : ℝ), 0, 1], ![1, -1, 0], ![0, -1, 1]]
/-- Active signature vectors of `chainH` on `Fin 3 ⊕ Fin 3`. -/
def chainSignOf : Fin 3 ⊕ Fin 3 → Fin 3 → ℝ
  | Sum.inl 0 => ![1, 1, 1] | Sum.inl 1 => ![1, -1, 1] | Sum.inl 2 => ![1, -1, -1]
  | Sum.inr 0 => ![-1, -1, -1] | Sum.inr 1 => ![-1, 1, -1] | Sum.inr 2 => ![-1, 1, 1]
/-- Candidate nonconvex PWLR coefficient matrix $C$ for `chainNet` ($\eta_{1,2} = -1 < 0$). -/
def chainC : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(-1 : ℝ), 0, 1], ![-2, 1, 1], ![-2, 0, 2]]
/-- Stoichiometric sign-region assignment `qOf` for `chainPart`. -/
def chainQOf : Fin 3 → Fin 2 → ℝ
  | 0 => ![1, 1] | 1 => ![1, -1] | 2 => ![1, -1]
private lemma chainH_row_ne_zero (i : Fin 3) : chainH i ≠ 0 := fun h0 ↦ by
  rcases fin3_cases i with rfl | rfl | rfl <;>
    [have h := congrFun h0 0; have h := congrFun h0 0; have h := congrFun h0 1] <;>
    norm_num [chainH, Matrix.of_apply] at h
/-- Ordered conic partition induced by `chainH` and `chainSignOf`. -/
noncomputable def chainPart : OrderedConicPartition (Fin 3) (Fin 3) (Fin 3) where
  H := chainH
  valid_H := (isValidPartitionMatrix_def chainH).mpr ⟨inferInstance, chainH_row_ne_zero,
    ![1, 1, 1], fun j ↦ by rcases fin3_cases j with rfl | rfl | rfl <;> norm_num, by
      ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, chainH, Matrix.of_apply]⟩
  signOf := chainSignOf
  injective_signOf := fun a b hab ↦ by
    rcases a with a | a <;> rcases b with b | b <;> rcases fin3_cases a with rfl | rfl | rfl <;>
      rcases fin3_cases b with rfl | rfl | rfl <;> first | rfl | {
        have h0 := congrFun hab 0; have h1 := congrFun hab 1; have h2 := congrFun hab 2
        norm_num [chainSignOf] at * }
  active_iff σ := by
    have hsq : ∀ q, IsSignVector (chainSignOf q) := fun q ↦ (isSignVector_def _).mpr fun i ↦ by
      rcases q with k | k <;> rcases fin3_cases k with rfl | rfl | rfl <;>
        rcases fin3_cases i with rfl | rfl | rfl <;> norm_num [chainSignOf]
    refine ⟨fun hact ↦ ?_, fun ⟨q, hq⟩ ↦ hq ▸ ?_⟩
    · obtain ⟨hσ, r, hr⟩ := (isActiveSign_def chainH σ).mp hact
      have hr_pos := (mem_interior_signCone_iff chainH_row_ne_zero hσ).mp hr
      have h0 := hr_pos 0; have h1 := hr_pos 1; have h2 := hr_pos 2
      have hsum : (chainH *ᵥ r) 2 = (chainH *ᵥ r) 0 + (chainH *ᵥ r) 1 := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, chainH, Matrix.of_apply]
        norm_num; ring
      have mk : ∀ (a : Fin 3 ⊕ Fin 3) (s0 s1 s2 : ℝ), σ 0 = s0 → σ 1 = s1 → σ 2 = s2 →
          (chainSignOf a 0 = s0 ∧ chainSignOf a 1 = s1 ∧ chainSignOf a 2 = s2) →
          ∃ q, chainSignOf q = σ := fun a s0 s1 s2 e0 e1 e2 ⟨c0, c1, c2⟩ ↦ ⟨a, funext fun i ↦ by
        rcases fin3_cases i with rfl | rfl | rfl <;> simp [e0, e1, e2, c0, c1, c2]⟩
      rcases (isSignVector_def σ).mp hσ 0 with s0 | s0 <;>
        rcases (isSignVector_def σ).mp hσ 1 with s1 | s1 <;>
        rcases (isSignVector_def σ).mp hσ 2 with s2 | s2
      · exact mk (.inl 0) _ _ _ s0 s1 s2 (by norm_num [chainSignOf])
      · exfalso; rw [s0, one_mul] at h0; rw [s1, one_mul] at h1
        rw [s2, neg_one_mul] at h2; linarith
      · exact mk (.inl 1) _ _ _ s0 s1 s2 (by norm_num [chainSignOf])
      · exact mk (.inl 2) _ _ _ s0 s1 s2 (by norm_num [chainSignOf])
      · exact mk (.inr 2) _ _ _ s0 s1 s2 (by norm_num [chainSignOf])
      · exact mk (.inr 1) _ _ _ s0 s1 s2 (by norm_num [chainSignOf])
      · exfalso; rw [s0, neg_one_mul] at h0; rw [s1, neg_one_mul] at h1
        rw [s2, one_mul] at h2; linarith
      · exact mk (.inr 0) _ _ _ s0 s1 s2 (by norm_num [chainSignOf])
    · let w : Fin 3 ⊕ Fin 3 → Fin 3 → ℝ
        | Sum.inl 0 => ![1, 0, 2] | Sum.inl 1 => ![0, 1, 2] | Sum.inl 2 => ![2, 4, 3]
        | Sum.inr 0 => ![-1, 0, -2] | Sum.inr 1 => ![0, -1, -2] | Sum.inr 2 => ![-2, -4, -3]
      exact (isActiveSign_def chainH _).mpr ⟨hsq q, w q,
        (mem_interior_signCone_iff chainH_row_ne_zero (hsq q)).mpr fun i ↦ by
          rcases q with k | k <;> rcases fin3_cases k with rfl | rfl | rfl <;>
            rcases fin3_cases i with rfl | rfl | rfl <;> norm_num [Matrix.mulVec, dotProduct,
              Fin.sum_univ_three, chainH, Matrix.of_apply, chainSignOf, w]⟩
  symm_signOf q := by
    ext i; rcases q with k | k <;> rcases fin3_cases k with rfl | rfl | rfl <;>
      rcases fin3_cases i with rfl | rfl | rfl <;> norm_num [chainSignOf]
private lemma chain_mulVec_eq_zero_iff (r : Fin 3 → ℝ) :
    (chainNet.stoichMatrix *ᵥ r = 0 ↔ r 0 = r 2 ∧ r 1 = r 0) ∧
      (chainH *ᵥ r = 0 ↔ r 0 = r 2 ∧ r 1 = r 0) :=
  ⟨⟨fun h ↦ by
      have h0 := congrFun h 0; have h1 := congrFun h 1
      simp only [chainNet, ReactionNetwork.stoichMatrix_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Pi.zero_apply] at h0 h1
      norm_num at h0 h1; exact ⟨by linarith, by linarith⟩,
    fun h ↦ funext fun i ↦ by fin_cases i <;> simp [chainNet, ReactionNetwork.stoichMatrix_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> linarith⟩,
   ⟨fun h ↦ by
      have h0 := congrFun h 0; have h1 := congrFun h 1
      simp only [chainH, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
        Pi.zero_apply] at h0 h1; norm_num at h0 h1; exact ⟨by linarith, by linarith⟩,
    fun h ↦ funext fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;> norm_num [chainH,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply] <;> linarith⟩⟩
private def chainSignBool : Fin 3 ⊕ Fin 3 → Fin 3 → Bool
  | Sum.inl 0 => ![true, true, true] | Sum.inl 1 => ![true, false, true]
  | Sum.inl 2 => ![true, false, false] | Sum.inr 0 => ![false, false, false]
  | Sum.inr 1 => ![false, true, false] | Sum.inr 2 => ![false, true, true]
private lemma chainSignOf_eq_bool (q : Fin 3 ⊕ Fin 3) (i : Fin 3) :
    chainSignOf q i = if chainSignBool q i then 1 else -1 := by
  rcases q with k | k <;> rcases fin3_cases k with rfl | rfl | rfl <;>
    rcases fin3_cases i with rfl | rfl | rfl <;> norm_num [chainSignOf, chainSignBool]
/-- **Erratum 1 Counterexample (Section V.A / Theorem 4 & Theorem 11 Gap)**: on `chainNet`
($0 \to X_0 \to X_1 \to 0$), `chainPart` refines `signCone chainNet.stoichMatrix` and is
compatible with `chainNet`, while `chainC` satisfies both `FixedPartitionLP` and `SatisfiesC2`
($\ker C = \ker \Gamma$), yet fails `SatisfiesConePosDef` (and admits no PWLR Lyapunov
function `Vtilde`) because $\eta_{1,2} = -1 < 0$ violates convexity. -/
theorem theorem11_fixedH_c2_insufficient_without_convexity :
    chainNet.IsWellPosedNetwork ∧ chainPart.IsCompatibleWith chainNet ∧
      (∀ k : Fin 3, IsSignVector (chainQOf k)) ∧
      (∀ k : Fin 3,
        chainPart.cone (Sum.inl k) ⊆ signCone chainNet.stoichMatrix (chainQOf k)) ∧
      FixedPartitionLP chainNet chainPart chainQOf chainC ∧ SatisfiesC2 chainNet chainC ∧
      ¬ SatisfiesConePosDef chainNet chainPart chainC ∧
      ∀ Vtilde : (Fin 3 → ℝ) → ℝ, ¬ IsPWLRLyapunovForFamily chainNet chainPart chainC Vtilde := by
  have hWP : chainNet.IsWellPosedNetwork := (ReactionNetwork.isWellPosedNetwork_def chainNet).mpr
    ⟨(ReactionNetwork.noAutocatalysis_def chainNet).mpr fun i j ↦ by
      fin_cases i <;> fin_cases j <;> decide,
     (ReactionNetwork.hasPositiveFluxInKer_def chainNet).mpr ⟨![1, 1, 1],
      fun j ↦ by rcases fin3_cases j with rfl | rfl | rfl <;> norm_num,
      (chain_mulVec_eq_zero_iff _).1.mpr ⟨rfl, rfl⟩⟩⟩
  have hCompat : chainPart.IsCompatibleWith chainNet :=
    (OrderedConicPartition.isCompatibleWith_def chainPart chainNet).mpr fun r ↦
      (chain_mulVec_eq_zero_iff r).2.trans (chain_mulVec_eq_zero_iff r).1.symm
  have hqSign : ∀ k : Fin 3, IsSignVector (chainQOf k) := fun k ↦ (isSignVector_def _).mpr
    fun i ↦ by rcases fin3_cases k with rfl | rfl | rfl <;> fin_cases i <;> norm_num [chainQOf]
  have hqRef : ∀ k : Fin 3,
      chainPart.cone (Sum.inl k) ⊆ signCone chainNet.stoichMatrix (chainQOf k) := fun k r hr ↦ by
    rw [mem_signCone_iff]; intro i
    have h0 := chainPart.mem_cone_iff.mp hr 0; have h1 := chainPart.mem_cone_iff.mp hr 1
    change 0 ≤ chainSignOf (.inl k) 0 * (chainH *ᵥ r) 0 at h0
    change 0 ≤ chainSignOf (.inl k) 1 * (chainH *ᵥ r) 1 at h1
    rcases fin3_cases k with rfl | rfl | rfl <;> fin_cases i <;>
      norm_num [chainH, chainSignOf, chainQOf, chainNet, ReactionNetwork.stoichMatrix_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 ⊢ <;> linarith
  have hred : ∀ i : Fin 3, i ∈ reducedRows chainPart.H := fun i ↦ by
    obtain ⟨i', hi', hprop⟩ := exists_mem_reducedRows_rowProportional chainH i
    obtain ⟨c, -, hrow⟩ := (rowProportional_def chainH i' i).mp hprop
    suffices heq : i' = i from heq ▸ hi'
    refine by_contra fun hne ↦ ?_
    have h0 := congrFun hrow 0; have h1 := congrFun hrow 1; have h2 := congrFun hrow 2
    simp only [Pi.smul_apply, smul_eq_mul, chainH, Matrix.of_apply] at h0 h1 h2
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases i' with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hne
      | (norm_num at h0; done)
      | (norm_num at h1; done)
      | norm_num at h2
  have hsw_of : ∀ {k j} (s : Fin 3), j ∈ neighborSet chainPart (Sum.inl k) →
      chainSignBool (Sum.inl k) s ≠ chainSignBool j s → switchedRow chainPart (Sum.inl k) j = s :=
    fun {k j} s hj hne ↦ by_contra fun hns ↦ hne (by
      have heq := (signOf_eq_of_not_rowProportional hj fun hp ↦ hns
        (eq_of_mem_reducedRows_of_rowProportional
          (switchedRow_mem_reducedRows hj) (hred s) hp.symm)).symm
      change chainSignOf (.inl k) s = chainSignOf j s at heq
      rw [chainSignOf_eq_bool, chainSignOf_eq_bool] at heq
      cases h1 : chainSignBool (.inl k) s <;> cases h2 : chainSignBool j s <;>
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at heq <;>
        first | rfl | norm_num at heq)
  let xi : Fin 3 → Fin 3 → ℝ | 0 => ![1, 0, 0] | 1 => ![1, 1, 0] | 2 => ![2, 0, 0]
  let zeta : Fin 3 → Fin 3 → ℝ | 0 => ![1, 0, 1] | 1 => ![2, 1, 1] | 2 => ![2, 0, 2]
  let eta : Fin 3 → Fin 3 ⊕ Fin 3 → ℝ
    | 0, Sum.inl 1 => 1 | 0, Sum.inr 2 => 3 | 1, Sum.inl 0 => 1 | 1, Sum.inl 2 => -1
    | 2, Sum.inl 1 => -1 | 2, Sum.inr 0 => 3 | _, _ => 0
  have h2in : (2 : Fin 3) ∈ chainNet.inflowReactions := by
    rw [ReactionNetwork.mem_inflowReactions_iff, Set.eq_empty_iff_forall_notMem]
    intro i hi; rw [chainNet.mem_reactantsOf_iff] at hi; fin_cases i <;> revert hi <;> decide
  have hb : ∀ (k' j' : Fin 3), signConstraintVec chainNet (chainQOf k') j' =
      if j' = 2 then 1 else if j' = 0 then -1 else -(chainQOf k' 1) := fun k' j' ↦ by
    have hcons : ∀ j₀, ∀ i₁ ∈ chainNet.reactantsOf j₀, ∀ i₂ ∈ chainNet.reactantsOf j₀,
        0 ≤ chainQOf k' i₁ * chainQOf k' i₂ := fun j₀ i₁ hi₁ i₂ hi₂ ↦ by
      rw [chainNet.mem_reactantsOf_iff] at hi₁ hi₂
      rcases fin3_cases j₀ with rfl | rfl | rfl <;> fin_cases i₁ <;> fin_cases i₂ <;>
        first | (exfalso; revert hi₁; decide) | (exfalso; revert hi₂; decide) |
          (rcases fin3_cases k' with rfl | rfl | rfl <;> norm_num [chainQOf])
    rcases fin3_cases j' with rfl | rfl | rfl
    · rw [signConstraintVec_of_consistent_signs (hqSign k')
        (chainNet.mem_reactantsOf_iff.mpr (by decide : 0 < chainNet.alpha 0 0)) (hcons 0)]
      rcases fin3_cases k' with rfl | rfl | rfl <;> norm_num [chainQOf]
    · rw [signConstraintVec_of_consistent_signs (hqSign k')
        (chainNet.mem_reactantsOf_iff.mpr (by decide : 0 < chainNet.alpha 1 1)) (hcons 1)]
      norm_num
    · rw [signConstraintVec_of_inflow _ h2in]; norm_num
  have hLP : FixedPartitionLP chainNet chainPart chainQOf chainC :=
    (fixedPartitionLP_def _ _ _ _).mpr ⟨{
      xi := xi, zeta := zeta, eta := eta
      xi_semipositive := fun k ↦ (isSemipositive_def _).mpr (by
        rcases fin3_cases k with rfl | rfl | rfl <;> exact ⟨fun p ↦ by
          rcases fin3_cases p with rfl | rfl | rfl <;> norm_num [xi], ⟨0, by norm_num [xi]⟩⟩)
      c_eq_xi := fun k ↦ by
        rw [vecMul_signDiag_mul]; ext j
        change chainC k j = ∑ p : Fin 3, xi k p * (chainSignOf (.inl k) p * chainH p j)
        rcases fin3_cases k with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
          norm_num [chainC, chainSignOf, chainH, Matrix.of_apply, xi, Fin.sum_univ_three]
      zeta_nonneg := fun k j hj_not ↦ by
        have hj2 : j ≠ 2 := fun h ↦ hj_not (h ▸ h2in)
        rcases fin3_cases k with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
          first | exact absurd rfl hj2 | norm_num [zeta]
      c_eq_zeta := fun k ↦ by
        ext j; rw [signConstraintDiag_mulVec_apply]; dsimp only; rw [hb k j]
        rcases fin3_cases k with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
          norm_num [chainC, Matrix.of_apply, chainQOf, zeta]
      c_sub_eq_eta := fun k j hj ↦ by
        have hgo : ∀ (s : Fin 3), chainSignBool (.inl k) s ≠ chainSignBool j s →
            (∀ c, (chainC k - fullCoeff chainC j) c =
              eta k j * (chainSignOf (.inl k) s * chainH s c)) →
            chainC k - fullCoeff chainC j = eta k j • (chainPart.signOf (.inl k)
              (switchedRow chainPart (.inl k) j) •
              chainPart.H (switchedRow chainPart (.inl k) j)) := fun s hs hc ↦ by
          rw [hsw_of s hj hs]; ext c; exact hc c
        have hbad : ∀ s₁ s₂ : Fin 3, s₁ ≠ s₂ → chainSignBool (.inl k) s₁ ≠ chainSignBool j s₁ →
            chainSignBool (.inl k) s₂ ≠ chainSignBool j s₂ → False :=
          fun s₁ s₂ hs h1 h2 ↦ hs ((hsw_of s₁ hj h1).symm.trans (hsw_of s₂ hj h2))
        have hne_sw : chainSignBool (.inl k) (switchedRow chainPart (.inl k) j) ≠
            chainSignBool j (switchedRow chainPart (.inl k) j) := fun heq ↦
          signOf_switchedRow_ne hj (by
            change chainSignOf (.inl k) _ = chainSignOf j _
            rw [chainSignOf_eq_bool, chainSignOf_eq_bool, heq])
        rcases fin3_cases k with rfl | rfl | rfl <;> rcases j with j' | j' <;>
          rcases fin3_cases j' with rfl | rfl | rfl <;>
          first | exact absurd rfl hne_sw |
            exact False.elim (hbad 0 1 (by decide) (by decide) (by decide)) |
            exact False.elim (hbad 0 2 (by decide) (by decide) (by decide)) |
            exact False.elim (hbad 1 2 (by decide) (by decide) (by decide)) |
            (refine hgo 0 (by decide) fun c ↦ ?_; rcases fin3_cases c with rfl | rfl | rfl <;>
              norm_num [chainC, chainH, Matrix.of_apply, chainSignOf, eta]) |
            (refine hgo 1 (by decide) fun c ↦ ?_; rcases fin3_cases c with rfl | rfl | rfl <;>
              norm_num [chainC, chainH, Matrix.of_apply, chainSignOf, eta]) |
            (refine hgo 2 (by decide) fun c ↦ ?_; rcases fin3_cases c with rfl | rfl | rfl <;>
              norm_num [chainC, chainH, Matrix.of_apply, chainSignOf, eta]) }⟩
  have hC2 : SatisfiesC2 chainNet chainC := (satisfiesC2_def chainNet chainC).mpr fun r ↦ by
    rw [(chain_mulVec_eq_zero_iff r).1]; refine ⟨fun h ↦ ?_, fun h ↦ funext fun k ↦ ?_⟩
    · have h0 := congrFun h 0; have h1 := congrFun h 1
      simp only [chainC, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
        Pi.zero_apply] at h0 h1; norm_num at h0 h1; exact ⟨by linarith, by linarith⟩
    · rcases fin3_cases k with rfl | rfl | rfl <;> norm_num [chainC, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Matrix.of_apply] <;> linarith
  have hNotPosDef : ¬ SatisfiesConePosDef chainNet chainPart chainC := fun hpd ↦ by
    let rStar : Fin 3 → ℝ := ![2, 1, 2]
    have hr_cone : rStar ∈ chainPart.cone (.inl 0) := chainPart.mem_cone_iff.mpr fun i ↦ by
      change 0 ≤ chainSignOf (.inl 0) i * (chainH *ᵥ rStar) i
      rcases fin3_cases i with rfl | rfl | rfl <;> norm_num [rStar, chainH, Matrix.of_apply,
        chainSignOf, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hΓ0 := ((satisfiesConePosDef_def chainNet chainPart chainC).mp hpd 0 rStar hr_cone).mp
      (by norm_num [rStar, chainC, Matrix.of_apply, dotProduct, Fin.sum_univ_three])
    have h1 := congrFun hΓ0 1; norm_num [rStar, chainNet, ReactionNetwork.stoichMatrix_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1
  exact ⟨hWP, hCompat, hqSign, hqRef, hLP, hC2, hNotPosDef,
    fun Vtilde hFam ↦ hNotPosDef (satisfiesConePosDef_of_isPWLR hFam)⟩

end Papers.arxiv_1407_0662
