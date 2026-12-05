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
public import Papers.arxiv_1407_0662.CRNTrajectories
public import Papers.arxiv_1407_0662.ConvexCheckingAndAlg


/-!
# Section III.F: Graphical LaSalle Definitions (**C5i**, **C5$'$i**, **C5**) and Face Restrictions

Formalizes the graphical LaSalle definitions from Section III.F of M. A. Al-Radhawi and D. Angeli
(`arXiv:1407.0662v2`): neighbor maps $L_{qi}$ and $L_q$, cumulative vs. raw region closures and
terminal species sets $\bar{I}_q$, checking conditions **C5i**, **C5$'$i**, and **C5**, and
siphon-face restriction operators.
-/

public section

namespace Papers.arxiv_1407_0662

open Filter Matrix Set Topology

/-! ## 1. Graphical Sets $L_{qi}, L_q$, Cumulative Closure, and Conditions **C5i**, **C5$'$i** -/

private lemma hasConsistentSigns_neg {S R : Type*} {N : ReactionNetwork S R} {c : R → ℝ}
    (h : HasConsistentReactantSigns N c) : HasConsistentReactantSigns N (-c) := by
  rw [hasConsistentReactantSigns_def] at h ⊢; intro i hi j₁ h₁ j₂ h₂
  simp only [mem_activeReactantSpecies_iff, mem_activeReactantReactions_iff, Pi.neg_apply,
    neg_ne_zero] at hi h₁ h₂
  simpa [Pi.neg_apply, realSign_neg] using h i (mem_activeReactantSpecies_iff.mpr hi)
    j₁ (mem_activeReactantReactions_iff.mpr h₁) j₂ (mem_activeReactantReactions_iff.mpr h₂)

private lemma hasConsistentSigns_full {S R K : Type*} {N : ReactionNetwork S R}
    {C : Matrix K R ℝ} (h : ∀ k : K, HasConsistentReactantSigns N (C k)) (q : K ⊕ K) :
    HasConsistentReactantSigns N (fullCoeff C q) :=
  q.casesOn h fun k ↦ hasConsistentSigns_neg (h k)

private lemma commonReactantSign_neg' {S R : Type*} {N : ReactionNetwork S R} {c : R → ℝ}
    (hc : HasConsistentReactantSigns N c) (i : S) :
    commonReactantSign N (-c) i = -commonReactantSign N c i := by
  by_cases hi : i ∈ activeReactantSpecies N c
  · obtain ⟨j, hne, hp⟩ := mem_activeReactantSpecies_iff.mp hi
    rw [commonReactantSign_eq_realSign (hasConsistentSigns_neg hc)
        (mem_activeReactantReactions_iff.mpr ⟨neg_ne_zero.mpr hne, hp⟩),
      commonReactantSign_eq_realSign hc (mem_activeReactantReactions_iff.mpr ⟨hne, hp⟩),
      Pi.neg_apply, realSign_neg]
  · rw [commonReactantSign_of_not_mem (by simpa [mem_activeReactantSpecies_iff] using hi),
      commonReactantSign_of_not_mem hi, neg_zero]

private lemma realSign_mul_abs' (a : ℝ) : realSign a * |a| = a := by
  rcases lt_trichotomy 0 a with h | rfl | h
  · rw [realSign_of_pos h, abs_of_pos h, one_mul]
  · simp
  · rw [realSign_of_neg h, abs_of_neg h]; ring

private lemma farkas_range_transpose {S R : Type*} [Fintype S] [Fintype R]
    (Γ : Matrix S R ℝ) (c : R → ℝ) (hker : ∀ r : R → ℝ, Γ *ᵥ r = 0 → c ⬝ᵥ r = 0) :
    ∃ u : S → ℝ, c = ∑ i : S, u i • Γ i := by
  let A : Matrix (S ⊕ S) R ℝ := Matrix.of (Sum.elim Γ (-Γ))
  obtain ⟨y, _, hyA⟩ := (A.farkas_homogeneous c).mpr fun r hAr ↦ (hker r <| funext fun i ↦
    le_antisymm (hAr (.inl i)) (neg_nonpos.mp <| by
      change -(Γ i ⬝ᵥ r) ≤ 0; rw [← neg_dotProduct]; exact hAr (.inr i))).le
  refine ⟨fun i ↦ y (.inl i) - y (.inr i), funext fun j ↦ ?_⟩
  have hj := congrFun hyA j
  simp only [A, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
    Fintype.sum_sum_type] at hj
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hj, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by
    change Γ x j * y (Sum.inl x) + (-Γ x j) * y (Sum.inr x) = _
    ring

private lemma mem_neighborSet_of_single_row {P R K : Type*} [Fintype P] [DecidableEq P]
    [Fintype R] (Part : OrderedConicPartition P R K) {q₁ q₂ : K ⊕ K} (hne : q₁ ≠ q₂)
    {p₀ : P} (hprop : ∀ p : P, Part.signOf q₁ p ≠ Part.signOf q₂ p →
      RowProportional Part.H p p₀) : q₂ ∈ neighborSet Part q₁ := by
  have hpos : 0 < regionDist Part q₁ q₂ :=
    Nat.pos_of_ne_zero fun h ↦ hne ((regionDist_eq_zero_iff Part).mp h)
  obtain ⟨seq, h0, -, hst⟩ := exists_neighbor_chain Part (N := regionDist Part q₁ q₂) rfl
  obtain ⟨hd1, -, hne_s⟩ := hst ⟨0, hpos⟩
  rw [show seq (⟨0, hpos⟩ : Fin (regionDist Part q₁ q₂)).castSucc = q₁ from h0] at hne_s hd1
  set q' := seq (⟨0, hpos⟩ : Fin (regionDist Part q₁ q₂)).succ
  have hnbr : q' ∈ neighborSet Part q₁ := mem_neighborSet_comm.mp (mem_neighborSet_iff.mpr hd1)
  suffices q' = q₂ by exact this ▸ hnbr
  refine Part.injective_signOf (funext fun p ↦ ?_)
  by_cases hp : RowProportional Part.H p (switchedRow Part q₁ q')
  · refine (Part.signOf_eq_iff_of_rowProportional hp.symm q' q₂).mp ?_
    rw [signOf_switchedRow_eq_neg hnbr]
    rcases (isSignVector_def _).mp (Part.isSignVector_signOf q₁) (switchedRow Part q₁ q') with
      ha | ha <;> rcases (isSignVector_def _).mp (Part.isSignVector_signOf q₂)
        (switchedRow Part q₁ q') with hb | hb <;>
      first | exact absurd (ha.trans hb.symm) hne_s | simp [ha, hb]
  · exact (signOf_eq_of_not_rowProportional hnbr hp).trans
      (by_contra fun h ↦ hp ((hprop p h).trans (hprop _ hne_s).symm))

private def signPartition {p halfM : ℕ} [NeZero p] {R : Type*} [Fintype R]
    (H : Matrix (Fin p) R ℝ) (B : Matrix R (Fin p) ℝ) (hHB : H * B = 1)
    (hμ : ∃ μ ∈ posOrthant R, H *ᵥ μ = 0)
    (signOf : Fin halfM ⊕ Fin halfM → Fin p → ℝ)
    (hsv : ∀ q, IsSignVector (signOf q)) (hinj : Function.Injective signOf)
    (hsurj : ∀ σ : Fin p → ℝ, IsSignVector σ → ∃ q, signOf q = σ)
    (hsymm : ∀ q, signOf (Sum.swap q) = -signOf q) :
    OrderedConicPartition (Fin p) R (Fin halfM) :=
  have hH_nz : ∀ i : Fin p, H i ≠ 0 := fun i h0 ↦ by
    have := congrFun (congrFun hHB i) i
    simp [Matrix.mul_apply, h0] at this
  { H := H, valid_H := (isValidPartitionMatrix_def H).mpr ⟨⟨0⟩, hH_nz, hμ⟩, signOf := signOf,
    injective_signOf := hinj,
    active_iff := fun σ ↦ (isActiveSign_def H σ).trans ⟨fun ⟨hs, _⟩ ↦ hsurj σ hs,
      fun ⟨q, hq⟩ ↦ hq ▸ ⟨hsv q, B *ᵥ signOf q, (mem_interior_signCone_iff hH_nz (hsv q)).mpr
        fun i ↦ by
          rw [Matrix.mulVec_mulVec, hHB, Matrix.one_mulVec]
          rcases (isSignVector_def _).mp (hsv q) i with h | h <;> simp [h]⟩⟩,
    symm_signOf := hsymm }

/-- Explicit nonnegative multiplier witness `lam q i p` for **C4(b)** (`\eqref{e.decreasing}`). -/
@[expose] def IsC4Multipliers {S P R K : Type*} [Fintype P] [DecidableEq P] [Fintype R]
    (N : ReactionNetwork S R) (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ)
    (lam : (K ⊕ K) → S → P → ℝ) : Prop :=
  ∀ q i, i ∈ activeReactantSpecies N (fullCoeff C q) →
    (∀ p, 0 ≤ lam q i p) ∧ vecSupport (lam q i) ⊆ switchedRow Part q '' neighborSet Part q ∧
      (-commonReactantSign N (fullCoeff C q) i) • N.stoichMatrix i =
        ∑ p, lam q i p • (Part.signOf q p • Part.H p)
lemma isC4Multipliers_def {S P R K : Type*} [Fintype P] [DecidableEq P] [Fintype R]
    (N : ReactionNetwork S R) (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ)
    (lam : (K ⊕ K) → S → P → ℝ) :
    IsC4Multipliers N Part C lam ↔ ∀ q i, i ∈ activeReactantSpecies N (fullCoeff C q) →
      (∀ p, 0 ≤ lam q i p) ∧ vecSupport (lam q i) ⊆ switchedRow Part q '' neighborSet Part q ∧
      (-commonReactantSign N (fullCoeff C q) i) • N.stoichMatrix i =
        ∑ p, lam q i p • (Part.signOf q p • Part.H p) := Iff.rfl

theorem satisfiesC4_iff_exists_isC4Multipliers {S P R K : Type*} [Fintype P] [DecidableEq P]
    [Fintype R] (N : ReactionNetwork S R) (Part : OrderedConicPartition P R K)
    (C : Matrix K R ℝ) :
    SatisfiesC4 N Part C ↔
      (∀ k : K, HasConsistentReactantSigns N (C k)) ∧ ∃ lam, IsC4Multipliers N Part C lam := by
  classical
  rw [satisfiesC4_def]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨l, hl⟩ q i hi ↦ ⟨l q i, hl q i hi⟩⟩
  choose lam hlam using h
  exact ⟨fun q i p ↦ if hqi : i ∈ activeReactantSpecies N (fullCoeff C q) then lam q i hqi p
    else 0, fun q i hi ↦ by simpa [hi] using hlam q i hi⟩

/-- Neighbor chambers $L_{qi} = s_q^{-1}(\mathrm{supp}(\lambda^{(qi)})) \cap \mathcal{N}_q$. -/
@[expose] def lasalleNeighborSpecies {P R K S : Type*} [Fintype P] [DecidableEq P] [Fintype R]
    (Part : OrderedConicPartition P R K) (lam : (K ⊕ K) → S → P → ℝ) (q : K ⊕ K) (i : S) :
    Set (K ⊕ K) :=
  {j ∈ neighborSet Part q | switchedRow Part q j ∈ vecSupport (lam q i)}
@[simp] lemma mem_lasalleNeighborSpecies_iff {P R K S : Type*} [Fintype P] [DecidableEq P]
    [Fintype R] {Part : OrderedConicPartition P R K} {lam : (K ⊕ K) → S → P → ℝ}
    {q j : K ⊕ K} {i : S} :
    j ∈ lasalleNeighborSpecies Part lam q i ↔
      j ∈ neighborSet Part q ∧ switchedRow Part q j ∈ vecSupport (lam q i) := Iff.rfl

theorem lasalleNeighborSpecies_nonempty {S P R K : Type*} [Fintype P] [DecidableEq P] [Fintype R]
    {N : ReactionNetwork S R} (hAG1 : N.NoAutocatalysis) {Part : OrderedConicPartition P R K}
    {C : Matrix K R ℝ} {lam : (K ⊕ K) → S → P → ℝ}
    (hcons : ∀ k : K, HasConsistentReactantSigns N (C k)) (hlam : IsC4Multipliers N Part C lam)
    {q : K ⊕ K} {i : S} (hi : i ∈ activeReactantSpecies N (fullCoeff C q)) :
    (lasalleNeighborSpecies Part lam q i).Nonempty := by
  obtain ⟨j₀, hj₀_ne, hj₀_pos⟩ := mem_activeReactantSpecies_iff.mp hi
  obtain ⟨-, hsupp, hcomb⟩ := hlam q i hi
  have hν_ne : commonReactantSign N (fullCoeff C q) i ≠ 0 :=
    (commonReactantSign_eq_realSign (hasConsistentSigns_full hcons q)
      (mem_activeReactantReactions_iff.mpr ⟨hj₀_ne, hj₀_pos⟩)) ▸
      realSign_eq_zero_iff.not.mpr hj₀_ne
  have hb0 : N.beta i j₀ = 0 :=
    (Nat.mul_eq_zero.mp ((N.noAutocatalysis_def.mp hAG1) i j₀)).resolve_left hj₀_pos.ne'
  have hLHS : ((-commonReactantSign N (fullCoeff C q) i) • N.stoichMatrix i) j₀ ≠ 0 := by
    simp only [Pi.smul_apply, smul_eq_mul, ReactionNetwork.stoichMatrix_apply, hb0, Nat.cast_zero,
      zero_sub]
    exact mul_ne_zero (neg_ne_zero.mpr hν_ne)
      (neg_ne_zero.mpr (Nat.cast_pos (α := ℝ) |>.mpr hj₀_pos).ne')
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (fun h0 ↦ hLHS (congrFun (h0 ▸ hcomb) j₀) :
      ∑ p : P, lam q i p • (Part.signOf q p • Part.H p) ≠ 0)
  have hp_nz : lam q i p ≠ 0 := fun h0 ↦ hp (by simp [h0])
  obtain ⟨j, hj_nbr, hj_eq⟩ := hsupp (mem_vecSupport_iff.mpr hp_nz)
  exact ⟨j, hj_nbr, hj_eq.symm ▸ mem_vecSupport_iff.mpr hp_nz⟩

private def graphIter {α : Type*} (L : α → Set α) (q : α) : ℕ → Set α
  | 0 => {q}
  | m + 1 => graphIter L q m ∪ ⋃ ℓ ∈ graphIter L q m, L ℓ

private lemma graphIter_subset_reachable {α : Type*} (L : α → Set α) (q : α) :
    ∀ m : ℕ, graphIter L q m ⊆ {ℓ | Relation.ReflTransGen (fun a b ↦ b ∈ L a) q ℓ}
  | 0, _, h => (Set.mem_singleton_iff.mp h) ▸ Relation.ReflTransGen.refl
  | m + 1, _, Or.inl h => graphIter_subset_reachable L q m h
  | m + 1, _, Or.inr h =>
      let ⟨_, hℓ, hx⟩ := Set.mem_iUnion₂.mp h; (graphIter_subset_reachable L q m hℓ).tail hx

private lemma graphIter_stabilizes {α : Type*} [Fintype α] (L : α → Set α) (q : α) :
    ∀ m ≥ Fintype.card α, graphIter L q (m + 1) = graphIter L q m ∧
      graphIter L q m = {ℓ | Relation.ReflTransGen (fun a b ↦ b ∈ L a) q ℓ} := by
  classical
  set F := graphIter L q; let S : ℕ → Finset α := fun k ↦ Finset.univ.filter (· ∈ F k)
  have hmono : Monotone F := monotone_nat_of_le_succ fun _ ↦ Set.subset_union_left
  have hstep : ∀ {m}, F (m + 1) = F m → ∀ k, F (m + k) = F m := fun {m} he k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [← add_assoc]; exact (congrArg (fun T ↦ T ∪ ⋃ ℓ ∈ T, L ℓ) ih).trans he
  obtain ⟨m₀, _, hm₀⟩ : ∃ m ≤ Fintype.card α, F (m + 1) = F m := by
    by_contra! hne
    have hge : ∀ m ≤ Fintype.card α + 1, m + 1 ≤ (S m).card := fun m _ ↦ by
      induction m with
      | zero => exact Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      | succ m ih =>
          have hss : S m ⊂ S (m + 1) := Finset.ssubset_iff_subset_ne.mpr
            ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmono (Nat.le_succ m)
              (Finset.mem_filter.mp hx).2⟩, fun heq ↦ hne m (by omega)
              (Set.Subset.antisymm (fun x hx ↦ (Finset.mem_filter.mp
                (heq.symm ▸ show x ∈ S (m + 1) from
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)).2)
                (hmono (Nat.le_succ m)))⟩
          have := Finset.card_lt_card hss; have := ih (by omega); omega
    have := hge (Fintype.card α + 1) le_rfl; have := (S (Fintype.card α + 1)).card_le_univ; omega
  intro m hm_ge; have hm_eq : F m = F m₀ := by rw [show m = m₀ + (m - m₀) by omega, hstep hm₀]
  refine ⟨by rw [show m + 1 = m₀ + (m + 1 - m₀) by omega, hstep hm₀, ← hm_eq],
    Set.Subset.antisymm (graphIter_subset_reachable L q m) fun x hx ↦ ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, x ∈ F k := by
    induction hx with
    | refl => exact ⟨0, rfl⟩
    | tail _ h ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, Or.inr (Set.mem_iUnion₂.mpr ⟨_, hk, h⟩)⟩
  rcases le_total k m with hkm | _
  · exact hmono hkm hk
  · rw [hm_eq, ← show F k = F m₀ by rw [show k = m₀ + (k - m₀) by omega, hstep hm₀]]; exact hk

section
variable {S P R K : Type*} [Fintype P] [DecidableEq P] [Fintype R]
variable (N : ReactionNetwork S R) (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ)
variable (lam : (K ⊕ K) → S → P → ℝ)
/-- One-step graphical LaSalle neighbor set $L_q = \bigcup_{i \in I_q} L_{qi}$. -/
@[expose] def lasalleNeighbors (q : K ⊕ K) : Set (K ⊕ K) :=
  ⋃ i ∈ activeReactantSpecies N (fullCoeff C q), lasalleNeighborSpecies Part lam q i
@[simp] lemma mem_lasalleNeighbors_iff {N : ReactionNetwork S R}
    {Part : OrderedConicPartition P R K} {C : Matrix K R ℝ} {lam : (K ⊕ K) → S → P → ℝ}
    {q j : K ⊕ K} :
    j ∈ lasalleNeighbors N Part C lam q ↔
      ∃ i ∈ activeReactantSpecies N (fullCoeff C q), j ∈ lasalleNeighborSpecies Part lam q i := by
  simp only [lasalleNeighbors, Set.mem_iUnion, exists_prop]
/-- Cumulative $n$-step graphical LaSalle region closure starting from chamber $q$. -/
@[expose] def lasalleRegionIter (q : K ⊕ K) : ℕ → Set (K ⊕ K)
  | 0 => {q}
  | m + 1 => lasalleRegionIter q m ∪ ⋃ ℓ ∈ lasalleRegionIter q m, lasalleNeighbors N Part C lam ℓ
lemma lasalleRegionIter_zero (q : K ⊕ K) : lasalleRegionIter N Part C lam q 0 = {q} := by
  rw [lasalleRegionIter]
lemma lasalleRegionIter_succ (q : K ⊕ K) (m : ℕ) :
    lasalleRegionIter N Part C lam q (m + 1) = lasalleRegionIter N Part C lam q m ∪
      ⋃ ℓ ∈ lasalleRegionIter N Part C lam q m, lasalleNeighbors N Part C lam ℓ := by
  rw [lasalleRegionIter]
lemma lasalleRegionIter_mono (q : K ⊕ K) {m n : ℕ} (hmn : m ≤ n) :
    lasalleRegionIter N Part C lam q m ⊆ lasalleRegionIter N Part C lam q n := by
  induction hmn with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (by rw [lasalleRegionIter_succ]; exact Set.subset_union_left)
/-- Reachable chambers from $q$ under the graphical LaSalle transition relation $L_q$. -/
@[expose] def lasalleReachable (q : K ⊕ K) : Set (K ⊕ K) :=
  {ℓ | Relation.ReflTransGen (fun a b ↦ b ∈ lasalleNeighbors N Part C lam a) q ℓ}
@[simp] lemma mem_lasalleReachable_iff {N : ReactionNetwork S R}
    {Part : OrderedConicPartition P R K} {C : Matrix K R ℝ} {lam : (K ⊕ K) → S → P → ℝ}
    {q ℓ : K ⊕ K} :
    ℓ ∈ lasalleReachable N Part C lam q ↔
      Relation.ReflTransGen (fun a b ↦ b ∈ lasalleNeighbors N Part C lam a) q ℓ := Iff.rfl
private lemma lasalleRegionIter_eq_graphIter (q : K ⊕ K) (m : ℕ) :
    lasalleRegionIter N Part C lam q m = graphIter (lasalleNeighbors N Part C lam) q m := by
  induction m with | zero => rfl | succ m ih => rw [lasalleRegionIter_succ, ih]; rfl
lemma lasalleRegionIter_subset_lasalleReachable (q : K ⊕ K) (m : ℕ) :
    lasalleRegionIter N Part C lam q m ⊆ lasalleReachable N Part C lam q :=
  lasalleRegionIter_eq_graphIter N Part C lam q m ▸ graphIter_subset_reachable _ q m
theorem lasalleRegionIter_stabilizes [Fintype K] (q : K ⊕ K) {m : ℕ}
    (hm : 2 * Fintype.card K ≤ m) :
    lasalleRegionIter N Part C lam q (m + 1) = lasalleRegionIter N Part C lam q m ∧
      lasalleRegionIter N Part C lam q m = lasalleReachable N Part C lam q := by
  have hcard : Fintype.card (K ⊕ K) = 2 * Fintype.card K := by rw [Fintype.card_sum]; ring
  simpa only [lasalleRegionIter_eq_graphIter, lasalleReachable] using
    graphIter_stabilizes (lasalleNeighbors N Part C lam) q m (hcard ▸ hm)
/-- Terminal active reactant species set $\bar{I}_q$ along reachable LaSalle chambers. -/
@[expose] def lasalleIterSpecies (q : K ⊕ K) : Set S :=
  ⋃ ℓ ∈ lasalleReachable N Part C lam q, activeReactantSpecies N (fullCoeff C ℓ)
@[simp] lemma mem_lasalleIterSpecies_iff {N : ReactionNetwork S R}
    {Part : OrderedConicPartition P R K} {C : Matrix K R ℝ} {lam : (K ⊕ K) → S → P → ℝ}
    {q : K ⊕ K} {i : S} :
    i ∈ lasalleIterSpecies N Part C lam q ↔
      ∃ ℓ ∈ lasalleReachable N Part C lam q, i ∈ activeReactantSpecies N (fullCoeff C ℓ) := by
  simp only [lasalleIterSpecies, Set.mem_iUnion, exists_prop]
/-- Non-cumulative (raw) $n$-step graphical LaSalle region iteration (Section III.F). -/
@[expose] def rawLasalleRegionIter (q : K ⊕ K) : ℕ → Set (K ⊕ K)
  | 0 => lasalleNeighbors N Part C lam q
  | m + 1 => ⋃ ℓ ∈ rawLasalleRegionIter q m, lasalleNeighbors N Part C lam ℓ
lemma rawLasalleRegionIter_subset_lasalleRegionIter (q : K ⊕ K) (m : ℕ) :
    rawLasalleRegionIter N Part C lam q m ⊆ lasalleRegionIter N Part C lam q (m + 1) := by
  induction m generalizing q with
  | zero => rw [lasalleRegionIter_succ, lasalleRegionIter_zero]
            exact fun _ hx ↦ Or.inr (Set.mem_iUnion₂.mpr ⟨q, Set.mem_singleton q, hx⟩)
  | succ m ih => intro _ hx; obtain ⟨ℓ, hℓ, hxℓ⟩ := Set.mem_iUnion₂.mp hx
                 rw [lasalleRegionIter_succ]; exact Or.inr (Set.mem_iUnion₂.mpr ⟨ℓ, ih q hℓ, hxℓ⟩)
end

/-- **Remark on graphical iteration**: on $X_0 \rightleftharpoons X_1$, $L_q^{(m)}$ alternates with
period 2 while cumulative $L_q^{[m]}$ stabilizes at $m = 1$ to `Set.univ`. -/
theorem rawLasalleRegionIter_period_two_remark :
    ∃ (N : ReactionNetwork (Fin 2) (Fin 2)) (Part : OrderedConicPartition (Fin 1) (Fin 2) (Fin 1))
      (C : Matrix (Fin 1) (Fin 2) ℝ) (lam : (Fin 1 ⊕ Fin 1) → (Fin 2) → (Fin 1) → ℝ),
      N.IsWellPosedNetwork ∧ IsC4Multipliers N Part C lam ∧
      (∀ m : ℕ, rawLasalleRegionIter N Part C lam (Sum.inl 0) (m + 1) ≠
        rawLasalleRegionIter N Part C lam (Sum.inl 0) m) ∧
      lasalleRegionIter N Part C lam (Sum.inl 0) 1 = Set.univ ∧
      lasalleRegionIter N Part C lam (Sum.inl 0) 2 =
        lasalleRegionIter N Part C lam (Sum.inl 0) 1 := by
  let N : ReactionNetwork (Fin 2) (Fin 2) := { alpha := !![1, 0; 0, 1], beta := !![0, 1; 1, 0] }
  let H : Matrix (Fin 1) (Fin 2) ℝ := !![1, -1]
  let signOf : (Fin 1 ⊕ Fin 1) → Fin 1 → ℝ := Sum.elim (fun _ _ ↦ 1) (fun _ _ ↦ -1)
  let Part := signPartition H !![1; 0] (by ext i j; fin_cases i; fin_cases j; norm_num [H])
    ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, by ext i; fin_cases i; norm_num [H, Matrix.mulVec,
      dotProduct]⟩ signOf
    (fun q ↦ (isSignVector_def _).mpr fun _ ↦ q.casesOn (fun _ ↦ Or.inl rfl) (fun _ ↦ Or.inr rfl))
    (by rintro (a | a) (b | b) h <;> fin_cases a <;> fin_cases b <;>
        first | rfl | exact False.elim (by have := congrFun h 0; norm_num [signOf] at this))
    (fun σ hσ ↦ ((isSignVector_def σ).mp hσ 0).elim
      (fun h ↦ ⟨.inl 0, funext fun i ↦ Subsingleton.elim i 0 ▸ h.symm⟩)
      (fun h ↦ ⟨.inr 0, funext fun i ↦ Subsingleton.elim i 0 ▸ h.symm⟩))
    (by rintro (a | a) <;> ext i <;> fin_cases i <;> simp [signOf])
  let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, -1]
  let lam : (Fin 1 ⊕ Fin 1) → Fin 2 → Fin 1 → ℝ := fun _ _ _ ↦ 1
  have hnbr_inl : Sum.inr (0 : Fin 1) ∈ neighborSet Part (Sum.inl 0) :=
    mem_neighborSet_of_single_row Part Sum.inl_ne_inr (p₀ := 0) fun p _ ↦
      Subsingleton.elim p 0 ▸ RowProportional.refl (H := Part.H) 0
  have hnbr_inr := mem_neighborSet_comm.mp hnbr_inl
  have hcons : ∀ k : Fin 1, HasConsistentReactantSigns N (C k) := fun k ↦
    (hasConsistentReactantSigns_def _ _).mpr fun i _ j₁ hj₁ j₂ hj₂ ↦ by
      rw [mem_activeReactantReactions_iff] at hj₁ hj₂
      have hα : ∀ a b : Fin 2, 0 < N.alpha a b → a = b := fun a b h ↦ by
        fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h; decide)
      rw [← hα i j₁ hj₁.2, ← hα i j₂ hj₂.2]; exact mul_self_nonneg _
  have hlam : IsC4Multipliers N Part C lam := fun q i _ ↦ ⟨fun _ ↦ zero_le_one, fun p _ ↦ by
    obtain rfl : p = 0 := Subsingleton.elim p 0
    rcases q with k | k <;> obtain rfl : k = 0 := Subsingleton.elim k 0
    exacts [⟨.inr 0, hnbr_inl, Subsingleton.elim _ 0⟩, ⟨.inl 0, hnbr_inr, Subsingleton.elim _ 0⟩],
    by
      have hν : ∀ q' i', commonReactantSign N (fullCoeff C q') i' = realSign (fullCoeff C q' i') :=
        fun q' i' ↦ commonReactantSign_eq_realSign (j := i') (hasConsistentSigns_full hcons q')
          (mem_activeReactantReactions_iff.mpr ⟨by
            rcases q' with k' | k' <;> obtain rfl : k' = 0 := Subsingleton.elim k' 0 <;>
              fin_cases i' <;> norm_num [C], by fin_cases i' <;> decide⟩)
      rw [hν]; rcases q with k | k <;> obtain rfl : k = 0 := Subsingleton.elim k 0 <;>
        fin_cases i <;> ext j <;> fin_cases j <;> simp <;>
        norm_num [lam, Part, signPartition, signOf, H, N, ReactionNetwork.stoichMatrix_apply, C,
          realSign_of_pos, realSign_of_neg]⟩
  have hL : ∀ q, lasalleNeighbors N Part C lam q = {Sum.swap q} := fun q ↦ by
    ext x; rw [mem_lasalleNeighbors_iff, Set.mem_singleton_iff]
    have hact0 : 0 ∈ activeReactantSpecies N (fullCoeff C q) := mem_activeReactantSpecies_iff.mpr
      ⟨0, by rcases q with k | k <;> obtain rfl : k = 0 := Subsingleton.elim k 0 <;> norm_num [C],
        by decide⟩
    rcases q with k | k <;> rcases x with k' | k' <;>
      obtain rfl : k = 0 := Subsingleton.elim k 0 <;> obtain rfl : k' = 0 := Subsingleton.elim k' 0
    exacts [⟨fun ⟨_, _, hx, _⟩ ↦ absurd hx (by simp [regionDist_self]), fun h ↦ by cases h⟩,
      ⟨fun _ ↦ rfl, fun _ ↦ ⟨0, hact0, hnbr_inl, mem_vecSupport_iff.mpr one_ne_zero⟩⟩,
      ⟨fun _ ↦ rfl, fun _ ↦ ⟨0, hact0, hnbr_inr, mem_vecSupport_iff.mpr one_ne_zero⟩⟩,
      ⟨fun ⟨_, _, hx, _⟩ ↦ absurd hx (by simp [regionDist_self]), fun h ↦ by cases h⟩]
  have hraw : ∀ m, rawLasalleRegionIter N Part C lam (.inl 0) m =
      if Even m then {.inr 0} else {.inl 0} := fun m ↦ by
    induction m with
    | zero => simp [rawLasalleRegionIter, hL]
    | succ m ih => rw [rawLasalleRegionIter, ih]; by_cases hm : Even m <;>
        simp [hm, Nat.even_add_one, hL]
  have hiter1 : lasalleRegionIter N Part C lam (.inl 0) 1 = Set.univ := by
    ext x; rcases x with k | k <;> obtain rfl : k = 0 := Subsingleton.elim k 0 <;>
      simp [lasalleRegionIter_succ, lasalleRegionIter_zero, hL]
  refine ⟨N, Part, C, lam, (ReactionNetwork.isWellPosedNetwork_def N).mpr
      ⟨(ReactionNetwork.noAutocatalysis_def N).mpr fun i j ↦ by fin_cases i <;> fin_cases j <;>
        decide, (ReactionNetwork.hasPositiveFluxInKer_def N).mpr ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one,
        by ext i; fin_cases i <;> norm_num [N, ReactionNetwork.stoichMatrix_apply, Matrix.mulVec,
          dotProduct]⟩⟩,
    hlam, fun m heq ↦ ?_, hiter1, by rw [lasalleRegionIter_succ, hiter1]; ext x; simp⟩
  by_cases hm : Even m <;> simp [hraw, hm, Nat.even_add_one, Set.ext_iff] at heq

/-- Interior graphical LaSalle checking condition **C5i** (Section III.F). -/
@[expose] def SatisfiesC5i {S P R K : Type*} [Fintype P] [DecidableEq P] [Fintype R]
    (N : ReactionNetwork S R) (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ)
    (lam : (K ⊕ K) → S → P → ℝ) : Prop :=
  (∀ k : K, HasConsistentReactantSigns N (C k)) ∧ IsC4Multipliers N Part C lam ∧
    ∀ q : K ⊕ K, lasalleIterSpecies N Part C lam q = Set.univ
lemma satisfiesC5i_def {S P R K : Type*} [Fintype P] [DecidableEq P] [Fintype R]
    (N : ReactionNetwork S R) (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ)
    (lam : (K ⊕ K) → S → P → ℝ) :
    SatisfiesC5i N Part C lam ↔ (∀ k : K, HasConsistentReactantSigns N (C k)) ∧
      IsC4Multipliers N Part C lam ∧
      ∀ q : K ⊕ K, lasalleIterSpecies N Part C lam q = Set.univ := Iff.rfl
/-- Interior graphical LaSalle checking condition **C5$'$i** (Section III.F). -/
@[expose]
def SatisfiesC5Primei {S P R K : Type*} [Fintype S] [Fintype P] [DecidableEq P] [Fintype R]
    (N : ReactionNetwork S R) (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ)
    (lam : (K ⊕ K) → S → P → ℝ) : Prop :=
  (∀ k : K, HasConsistentReactantSigns N (C k)) ∧ IsC4Multipliers N Part C lam ∧
    ∀ q : K ⊕ K, ∃ u : S → ℝ, (∀ i ∉ lasalleIterSpecies N Part C lam q, u i = 0) ∧
      fullCoeff C q = ∑ i : S, u i • N.stoichMatrix i
lemma satisfiesC5Primei_def {S P R K : Type*} [Fintype S] [Fintype P] [DecidableEq P] [Fintype R]
    (N : ReactionNetwork S R) (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ)
    (lam : (K ⊕ K) → S → P → ℝ) :
    SatisfiesC5Primei N Part C lam ↔ (∀ k : K, HasConsistentReactantSigns N (C k)) ∧
      IsC4Multipliers N Part C lam ∧ ∀ q : K ⊕ K, ∃ u : S → ℝ,
        (∀ i ∉ lasalleIterSpecies N Part C lam q, u i = 0) ∧
        fullCoeff C q = ∑ i : S, u i • N.stoichMatrix i := Iff.rfl

private lemma fullCoeff_eq_range_transpose_of_ker {S R K : Type*} [Fintype S] [Fintype R]
    {N : ReactionNetwork S R} {C : Matrix K R ℝ}
    (hker : ∀ r : R → ℝ, N.stoichMatrix *ᵥ r = 0 → C *ᵥ r = 0) (q : K ⊕ K) :
    ∃ u : S → ℝ, fullCoeff C q = ∑ i : S, u i • N.stoichMatrix i :=
  farkas_range_transpose N.stoichMatrix (fullCoeff C q) fun r hr ↦ by
    have hCr := hker r hr; cases q with
    | inl k => exact congrFun hCr k
    | inr k => rw [fullCoeff_inr, neg_dotProduct]; change -(C *ᵥ r) k = 0; rw [hCr]; simp

theorem SatisfiesC5i.satisfiesC5Primei {S P R K : Type*} [Fintype S] [Fintype P] [DecidableEq P]
    [Fintype R] {N : ReactionNetwork S R} {Part : OrderedConicPartition P R K}
    {C : Matrix K R ℝ} {lam : (K ⊕ K) → S → P → ℝ}
    (hker : ∀ r : R → ℝ, N.stoichMatrix *ᵥ r = 0 → C *ᵥ r = 0)
    (hC5 : SatisfiesC5i N Part C lam) : SatisfiesC5Primei N Part C lam :=
  ⟨hC5.1, hC5.2.1, fun q ↦ let ⟨u, hu⟩ := fullCoeff_eq_range_transpose_of_ker hker q
    ⟨u, fun i hi ↦ by simp [hC5.2.2 q] at hi, hu⟩⟩

/-! ### Convex-PWLR Multipliers and Graphical Conditions -/

/-- Explicit **C4$'$** multiplier family $\lambda_{qi}$ for a convex PWLR matrix $C$. -/
@[expose] def IsC4PrimeMultipliers {S R K : Type*} [Fintype K]
    (N : ReactionNetwork S R) (C : Matrix K R ℝ) (lam : (K ⊕ K) → S → (K ⊕ K) → ℝ) : Prop :=
  ∀ (q : K ⊕ K) (i : S), i ∈ activeReactantSpecies N (fullCoeff C q) →
    (∀ ℓ : K ⊕ K, 0 ≤ lam q i ℓ) ∧ (-commonReactantSign N (fullCoeff C q) i) • N.stoichMatrix i =
      ∑ ℓ : K ⊕ K, lam q i ℓ • (fullCoeff C q - fullCoeff C ℓ)

theorem satisfiesC4Prime_iff_exists_isC4PrimeMultipliers {S R K : Type*} [Fintype K]
    (N : ReactionNetwork S R) (C : Matrix K R ℝ) :
    SatisfiesC4Prime N C ↔
      (∀ k : K, HasConsistentReactantSigns N (C k)) ∧ ∃ lam, IsC4PrimeMultipliers N C lam := by
  classical
  rw [satisfiesC4Prime_def]
  refine and_congr_right fun hcons ↦ ⟨fun h ↦ ?_, fun ⟨lam, hlam⟩ k i hi ↦
    ⟨lam (Sum.inl k) i, by simpa [fullCoeff_inl] using hlam (Sum.inl k) i hi⟩⟩
  choose lam hlam using h
  refine ⟨fun q i ℓ ↦ match q with
      | .inl k => if hk : i ∈ activeReactantSpecies N (C k) then lam k i hk ℓ else 0
      | .inr k => if hk : i ∈ activeReactantSpecies N (C k) then lam k i hk (Sum.swap ℓ) else 0,
    fun q i hi ↦ ?_⟩
  cases q with
  | inl k => rw [fullCoeff_inl] at hi ⊢; simpa [hi] using hlam k i hi
  | inr k =>
      have hik : i ∈ activeReactantSpecies N (C k) := by
        simpa [fullCoeff_inr, mem_activeReactantSpecies_iff] using hi
      obtain ⟨hnn, heq⟩ := hlam k i hik
      refine ⟨fun ℓ ↦ by dsimp; simp only [hik, ↓reduceDIte]; exact hnn (Sum.swap ℓ), ?_⟩
      rw [fullCoeff_inr, commonReactantSign_neg' (hcons k) i, neg_neg,
        show commonReactantSign N (C k) i • N.stoichMatrix i =
          -((-commonReactantSign N (C k) i) • N.stoichMatrix i) by simp, heq,
        ← Equiv.sum_comp (Equiv.sumComm K K) (fun ℓ ↦ (if hk : i ∈ activeReactantSpecies N (C k)
          then lam k i hk (Sum.swap ℓ) else 0) • (-C k - fullCoeff C ℓ))]
      simp only [Equiv.sumComm_apply, Sum.swap_swap, hik, ↓reduceDIte, fullCoeff_swap,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [← smul_neg]; congr 1; abel

section
variable {S R K : Type*} (N : ReactionNetwork S R) (C : Matrix K R ℝ)
  (lam : (K ⊕ K) → S → (K ⊕ K) → ℝ)
/-- One-step graphical LaSalle neighbor set $L_q$ for a convex PWLR function. -/
@[expose] def cvxLasalleNeighbors (q : K ⊕ K) : Set (K ⊕ K) :=
  ⋃ i ∈ activeReactantSpecies N (fullCoeff C q), vecSupport (lam q i)
@[simp] lemma mem_cvxLasalleNeighbors_iff {N : ReactionNetwork S R} {C : Matrix K R ℝ}
    {lam : (K ⊕ K) → S → (K ⊕ K) → ℝ} {q ℓ : K ⊕ K} :
    ℓ ∈ cvxLasalleNeighbors N C lam q ↔
      ∃ i ∈ activeReactantSpecies N (fullCoeff C q), lam q i ℓ ≠ 0 := by
  simp only [cvxLasalleNeighbors, Set.mem_iUnion, mem_vecSupport_iff, exists_prop]
/-- Reachable chambers from $q$ for a convex PWLR function. -/
@[expose] def cvxLasalleReachable (q : K ⊕ K) : Set (K ⊕ K) :=
  {ℓ | Relation.ReflTransGen (fun a b ↦ b ∈ cvxLasalleNeighbors N C lam a) q ℓ}
/-- Terminal active reactant species set $\bar{I}_q$ for a convex PWLR function. -/
@[expose] def cvxLasalleIterSpecies (q : K ⊕ K) : Set S :=
  ⋃ ℓ ∈ cvxLasalleReachable N C lam q, activeReactantSpecies N (fullCoeff C ℓ)
@[simp] lemma mem_cvxLasalleIterSpecies_iff {N : ReactionNetwork S R} {C : Matrix K R ℝ}
    {lam : (K ⊕ K) → S → (K ⊕ K) → ℝ} {q : K ⊕ K} {i : S} :
    i ∈ cvxLasalleIterSpecies N C lam q ↔
      ∃ ℓ ∈ cvxLasalleReachable N C lam q, i ∈ activeReactantSpecies N (fullCoeff C ℓ) := by
  simp only [cvxLasalleIterSpecies, Set.mem_iUnion, exists_prop]
/-- Interior graphical LaSalle condition **C5i** for a convex PWLR function. -/
@[expose] def SatisfiesCvxC5i [Fintype K] : Prop :=
  (∀ k : K, HasConsistentReactantSigns N (C k)) ∧ IsC4PrimeMultipliers N C lam ∧
    ∀ q : K ⊕ K, cvxLasalleIterSpecies N C lam q = Set.univ
/-- Interior graphical LaSalle condition **C5$'$i** for a convex PWLR function. -/
@[expose] def SatisfiesCvxC5Primei [Fintype S] [Fintype K] : Prop :=
  (∀ k : K, HasConsistentReactantSigns N (C k)) ∧ IsC4PrimeMultipliers N C lam ∧
    ∀ q : K ⊕ K, ∃ u : S → ℝ, (∀ i ∉ cvxLasalleIterSpecies N C lam q, u i = 0) ∧
      fullCoeff C q = ∑ i : S, u i • N.stoichMatrix i
theorem SatisfiesCvxC5i.satisfiesCvxC5Primei [Fintype S] [Fintype R] [Fintype K]
    {N : ReactionNetwork S R} {C : Matrix K R ℝ} {lam : (K ⊕ K) → S → (K ⊕ K) → ℝ}
    (hker : ∀ r : R → ℝ, N.stoichMatrix *ᵥ r = 0 → C *ᵥ r = 0)
    (hC5 : SatisfiesCvxC5i N C lam) : SatisfiesCvxC5Primei N C lam :=
  ⟨hC5.1, hC5.2.1, fun q ↦ let ⟨u, hu⟩ := fullCoeff_eq_range_transpose_of_ker hker q
    ⟨u, fun i hi ↦ by simp [hC5.2.2 q] at hi, hu⟩⟩
end

/-! ### Face & Siphon-Subnetwork Restrictions and Condition **C5** -/

/-- Embeds face reaction rates into $\mathbb{R}^R$ by zero-padding output reactions of $P$. -/
@[expose] noncomputable def zeroPadRate {S R : Type*} (N : ReactionNetwork S R) (P : Set S)
    (r : {j : R // j ∉ N.outputReactions P} → ℝ) : R → ℝ := by
  classical exact fun j ↦ if h : j ∈ N.outputReactions P then 0 else r ⟨j, h⟩
@[simp] lemma zeroPadRate_apply_of_mem {S R : Type*} (N : ReactionNetwork S R) (P : Set S)
    (r : {j : R // j ∉ N.outputReactions P} → ℝ) {j : R} (hj : j ∈ N.outputReactions P) :
    zeroPadRate N P r j = 0 := by simp [zeroPadRate, hj]
@[simp] lemma zeroPadRate_apply_of_not_mem {S R : Type*} (N : ReactionNetwork S R) (P : Set S)
    (r : {j : R // j ∉ N.outputReactions P} → ℝ) {j : R} (hj : j ∉ N.outputReactions P) :
    zeroPadRate N P r j = r ⟨j, hj⟩ := by simp [zeroPadRate, hj]
/-- Restricts a species concentration vector to species outside the siphon $P$. -/
@[expose]
def restrictSpecies {S : Type*} (P : Set S) (x : S → ℝ) : {i : S // i ∉ P} → ℝ := fun i ↦ x i.1
@[simp] lemma restrictSpecies_apply {S : Type*} (P : Set S) (x : S → ℝ) (i : {i : S // i ∉ P}) :
    restrictSpecies P x i = x i.1 := rfl
/-- Restricts kinetics $R$ to the siphon subnetwork obtained by setting species in $P$ to $0$. -/
@[expose] noncomputable def restrictRate {S R : Type*} (N : ReactionNetwork S R) (P : Set S)
    (R_rate : (S → ℝ) → (R → ℝ)) (x : {i : S // i ∉ P} → ℝ) :
    {j : R // j ∉ N.outputReactions P} → ℝ := by
  classical exact fun j ↦ R_rate (fun i ↦ if h : i ∈ P then 0 else x ⟨i, h⟩) j.1
lemma restrictRate_apply {S R : Type*} (N : ReactionNetwork S R) (P : Set S)
    (R_rate : (S → ℝ) → (R → ℝ)) (x : {i : S // i ∉ P} → ℝ)
    (j : {j : R // j ∉ N.outputReactions P}) :
    restrictRate N P R_rate x j =
      R_rate (by classical exact fun i ↦ if h : i ∈ P then 0 else x ⟨i, h⟩) j.1 := by
  classical rfl
/-- Restricts PWLR coefficient matrix $C$ to reactions not leaving the siphon $P$. -/
@[expose] def restrictC {S R K : Type*} (N : ReactionNetwork S R) (P : Set S) (C : Matrix K R ℝ) :
    Matrix K {j : R // j ∉ N.outputReactions P} ℝ := fun k j ↦ C k j.1
@[simp] lemma restrictC_apply {S R K : Type*} (N : ReactionNetwork S R) (P : Set S)
    (C : Matrix K R ℝ) (k : K) (j : {j : R // j ∉ N.outputReactions P}) :
    restrictC N P C k j = C k j.1 := rfl
/-- Active reactant species outside siphon $P$ for row vector $c$ on the $P$-face. -/
@[expose] def activeReactantSpeciesOnFace {S R : Type*} (N : ReactionNetwork S R) (P : Set S)
    (c : R → ℝ) : Set S :=
  {i | i ∉ P ∧ ∃ j, j ∉ N.outputReactions P ∧ c j ≠ 0 ∧ 0 < N.alpha i j}
@[simp] lemma mem_activeReactantSpeciesOnFace_iff {S R : Type*} {N : ReactionNetwork S R}
    {P : Set S} {c : R → ℝ} {i : S} :
    i ∈ activeReactantSpeciesOnFace N P c ↔
      i ∉ P ∧ ∃ j, j ∉ N.outputReactions P ∧ c j ≠ 0 ∧ 0 < N.alpha i j := Iff.rfl
/-- Conic partition chambers with nonempty interior on the zero-padded face of siphon $P$. -/
@[expose] def activeChambersOnFace {S P R K : Type*} [Fintype R]
    (N : ReactionNetwork S R) (Part : OrderedConicPartition P R K) (P_face : Set S) :
    Set (K ⊕ K) := {q | (interior ((zeroPadRate N P_face) ⁻¹' Part.cone q)).Nonempty}
section
variable {S P R K : Type*} [Fintype P] [DecidableEq P] [Fintype R]
variable (N : ReactionNetwork S R) (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ)
variable (lam : (K ⊕ K) → S → P → ℝ)
/-- One-step graphical LaSalle neighbors restricted to the boundary face of siphon $P$. -/
@[expose] def lasalleNeighborsOnFace (P_face : Set S) (q : K ⊕ K) : Set (K ⊕ K) :=
  ⋃ i ∈ activeReactantSpeciesOnFace N P_face (fullCoeff C q), lasalleNeighborSpecies Part lam q i
/-- Reachable chambers from $q$ under face-restricted LaSalle transitions on siphon $P$. -/
@[expose] def lasalleReachableOnFace (P_face : Set S) (q : K ⊕ K) : Set (K ⊕ K) :=
  {ℓ | Relation.ReflTransGen (fun a b ↦ b ∈ lasalleNeighborsOnFace N Part C lam P_face a) q ℓ}
/-- Terminal active reactant species $\bar{I}_q$ restricted to the boundary face of $P$. -/
@[expose] def lasalleIterSpeciesOnFace (P_face : Set S) (q : K ⊕ K) : Set S :=
  ⋃ ℓ ∈ lasalleReachableOnFace N Part C lam P_face q,
    activeReactantSpeciesOnFace N P_face (fullCoeff C ℓ)
/-- Graphical LaSalle condition **C5i** restricted to the boundary face of siphon $P$. -/
@[expose] def SatisfiesC5iOnFace (P_face : Set S) : Prop :=
  (∀ k : K, HasConsistentReactantSigns N (C k)) ∧ IsC4Multipliers N Part C lam ∧
    ∀ q ∈ activeChambersOnFace N Part P_face,
      lasalleIterSpeciesOnFace N Part C lam P_face q = {i | i ∉ P_face}
/-- Graphical LaSalle condition **C5$'$i** restricted to the boundary face of siphon $P$. -/
@[expose] def SatisfiesC5PrimeiOnFace [Fintype S] (P_face : Set S) : Prop :=
  (∀ k : K, HasConsistentReactantSigns N (C k)) ∧ IsC4Multipliers N Part C lam ∧
    ∀ q ∈ activeChambersOnFace N Part P_face, ∃ u : S → ℝ,
      (∀ i ∉ lasalleIterSpeciesOnFace N Part C lam P_face q, u i = 0) ∧
      ∀ j, j ∉ N.outputReactions P_face → fullCoeff C q j = (∑ i : S, u i • N.stoichMatrix i) j
/-- Full graphical LaSalle condition **C5** across all iterated critical siphons. -/
@[expose] def SatisfiesC5 [Fintype S] [DecidableEq S] : Prop :=
  ∀ P_face : Set S, N.IsIteratedCriticalSiphon P_face → SatisfiesC5iOnFace N Part C lam P_face
/-- Full graphical LaSalle condition **C5** across all iterated siphons. -/
@[expose] def SatisfiesC5AllSiphons : Prop :=
  ∀ P_face : Set S, N.IsIteratedSiphon P_face → SatisfiesC5iOnFace N Part C lam P_face
end
/-- Convex active chambers with nonempty interior on the zero-padded face of siphon $P$. -/
@[expose] def cvxActiveChambersOnFace {S R K : Type*} [Fintype R]
    (N : ReactionNetwork S R) (C : Matrix K R ℝ) (P_face : Set S) : Set (K ⊕ K) :=
  {q | (interior ((zeroPadRate N P_face) ⁻¹' cvxActiveCone C q)).Nonempty}
section
variable {S R K : Type*} (N : ReactionNetwork S R) (C : Matrix K R ℝ)
  (lam : (K ⊕ K) → S → (K ⊕ K) → ℝ)
/-- One-step convex graphical LaSalle neighbors restricted to the face of siphon $P$. -/
@[expose] def cvxLasalleNeighborsOnFace (P_face : Set S) (q : K ⊕ K) : Set (K ⊕ K) :=
  ⋃ i ∈ activeReactantSpeciesOnFace N P_face (fullCoeff C q), vecSupport (lam q i)
/-- Reachable convex chambers from $q$ restricted to the boundary face of siphon $P$. -/
@[expose] def cvxLasalleReachableOnFace (P_face : Set S) (q : K ⊕ K) : Set (K ⊕ K) :=
  {ℓ | Relation.ReflTransGen (fun a b ↦ b ∈ cvxLasalleNeighborsOnFace N C lam P_face a) q ℓ}
/-- Terminal active reactant species $\bar{I}_q$ for convex PWLR on the face of $P$. -/
@[expose] def cvxLasalleIterSpeciesOnFace (P_face : Set S) (q : K ⊕ K) : Set S :=
  ⋃ ℓ ∈ cvxLasalleReachableOnFace N C lam P_face q,
    activeReactantSpeciesOnFace N P_face (fullCoeff C ℓ)
/-- Convex graphical LaSalle condition **C5i** restricted to the face of siphon $P$. -/
@[expose] def SatisfiesCvxC5iOnFace [Fintype R] [Fintype K] (P_face : Set S) : Prop :=
  (∀ k : K, HasConsistentReactantSigns N (C k)) ∧ IsC4PrimeMultipliers N C lam ∧
    ∀ q ∈ cvxActiveChambersOnFace N C P_face,
      cvxLasalleIterSpeciesOnFace N C lam P_face q = {i | i ∉ P_face}
/-- Convex graphical LaSalle condition **C5$'$i** restricted to the face of siphon $P$. -/
@[expose]
def SatisfiesCvxC5PrimeiOnFace [Fintype S] [Fintype R] [Fintype K] (P_face : Set S) : Prop :=
  (∀ k : K, HasConsistentReactantSigns N (C k)) ∧ IsC4PrimeMultipliers N C lam ∧
    ∀ q ∈ cvxActiveChambersOnFace N C P_face, ∃ u : S → ℝ,
      (∀ i ∉ cvxLasalleIterSpeciesOnFace N C lam P_face q, u i = 0) ∧
      ∀ j, j ∉ N.outputReactions P_face → fullCoeff C q j = (∑ i : S, u i • N.stoichMatrix i) j
/-- Full convex graphical LaSalle condition **C5** across all iterated critical siphons. -/
@[expose] def SatisfiesCvxC5 [Fintype S] [DecidableEq S] [Fintype R] [Fintype K] : Prop :=
  ∀ P_face : Set S, N.IsIteratedCriticalSiphon P_face → SatisfiesCvxC5PrimeiOnFace N C lam P_face
/-- Full convex graphical LaSalle condition **C5** across all iterated siphons. -/
@[expose] def SatisfiesCvxC5AllSiphons [Fintype S] [Fintype R] [Fintype K] : Prop :=
  ∀ P_face : Set S, N.IsIteratedSiphon P_face → SatisfiesCvxC5PrimeiOnFace N C lam P_face
end

private lemma activeChambersOnFace_empty {S P R K : Type*} [Fintype R]
    (N : ReactionNetwork S R) (Part : OrderedConicPartition P R K) :
    activeChambersOnFace N Part ∅ = Set.univ := by
  classical
  let h : ({j : R // j ∉ N.outputReactions ∅} → ℝ) ≃ₜ (R → ℝ) :=
    { toFun := zeroPadRate N ∅, invFun := fun r j ↦ r j.1,
      left_inv := fun r ↦ by ext j; simp [zeroPadRate, j.2],
      right_inv := fun r ↦ by ext j; simp [zeroPadRate, ReactionNetwork.mem_outputReactions_iff],
      continuous_toFun := continuous_pi fun j ↦ by
        simpa [zeroPadRate, ReactionNetwork.mem_outputReactions_iff] using continuous_apply _,
      continuous_invFun := continuous_pi fun j ↦ continuous_apply j.1 }
  ext q; simp only [activeChambersOnFace, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  change (interior (h ⁻¹' Part.cone q)).Nonempty
  rw [← h.preimage_interior]; obtain ⟨r, hr⟩ := Part.interior_cone_nonempty q
  exact ⟨h.symm r, by simpa using hr⟩

private lemma lasalleIterSpeciesOnFace_empty {S P R K : Type*} [Fintype P] [DecidableEq P]
    [Fintype R] (N : ReactionNetwork S R) (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ)
    (lam : (K ⊕ K) → S → P → ℝ) (q : K ⊕ K) :
    lasalleIterSpeciesOnFace N Part C lam ∅ q = lasalleIterSpecies N Part C lam q := by
  ext i; simp [lasalleIterSpeciesOnFace, lasalleReachableOnFace, lasalleNeighborsOnFace,
    lasalleNeighbors, lasalleReachable, mem_activeReactantSpecies_iff,
    ReactionNetwork.mem_outputReactions_iff]

theorem satisfiesC5iOnFace_empty_iff {S P R K : Type*} [Fintype P] [DecidableEq P] [Fintype R]
    (N : ReactionNetwork S R) (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ)
    (lam : (K ⊕ K) → S → P → ℝ) :
    SatisfiesC5iOnFace N Part C lam ∅ ↔ SatisfiesC5i N Part C lam := by
  simp [SatisfiesC5iOnFace, SatisfiesC5i, activeChambersOnFace_empty,
    lasalleIterSpeciesOnFace_empty]

theorem satisfiesC5PrimeiOnFace_empty_iff {S P R K : Type*} [Fintype S] [Fintype P]
    [DecidableEq P] [Fintype R] (N : ReactionNetwork S R) (Part : OrderedConicPartition P R K)
    (C : Matrix K R ℝ) (lam : (K ⊕ K) → S → P → ℝ) :
    SatisfiesC5PrimeiOnFace N Part C lam ∅ ↔ SatisfiesC5Primei N Part C lam := by
  simp only [SatisfiesC5PrimeiOnFace, SatisfiesC5Primei, activeChambersOnFace_empty,
    Set.mem_univ, forall_true_left, lasalleIterSpeciesOnFace_empty]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun q ↦
    exists_congr fun u ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ funext fun j ↦ h j (by simp [ReactionNetwork.mem_outputReactions_iff]),
      fun h j _ ↦ congrFun h j⟩

lemma cvxLasalleIterSpeciesOnFace_empty {S R K : Type*} (N : ReactionNetwork S R)
    (C : Matrix K R ℝ) (lam : (K ⊕ K) → S → (K ⊕ K) → ℝ) (q : K ⊕ K) :
    cvxLasalleIterSpeciesOnFace N C lam ∅ q = cvxLasalleIterSpecies N C lam q := by
  ext i; simp [cvxLasalleIterSpeciesOnFace, cvxLasalleReachableOnFace, cvxLasalleNeighborsOnFace,
    cvxLasalleReachable, cvxLasalleNeighbors, mem_activeReactantSpecies_iff,
    ReactionNetwork.mem_outputReactions_iff]

end Papers.arxiv_1407_0662
