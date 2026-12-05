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
public import PaperLib.Optimization.IntegerProgramming.Basic

/-!
# Sections III.A & III.C: Polyhedral Conic Partitions, Chamber Adjacency, and Checking Predicates

Formalizes Proposition 1 (`prop1`), reduced rows $\tilde{H}$, chamber distance $d_r$, neighbor sets
$\mathcal{N}_k, \mathcal{N}$, switched indices $s_{kj}$, Lemmas 1--2, and **C1/C3/C4**.
-/

public section

namespace Papers.arxiv_1407_0662

open Filter Matrix Set Topology

/-! ## 1. Interior Characterization of `signCone` and Proposition 1 (`prop1`) -/

private lemma IsSignVector.ne_zero {P : Type*} {σ : P → ℝ} (hσ : IsSignVector σ) (i : P) :
    σ i ≠ 0 := by rcases (isSignVector_def σ).mp hσ i with h | h <;> norm_num [h]
private lemma IsSignVector.neg {P : Type*} {σ : P → ℝ} (hσ : IsSignVector σ) :
    IsSignVector (-σ) := (isSignVector_def (-σ)).mpr fun i ↦
  ((isSignVector_def σ).mp hσ i).elim (fun h ↦ Or.inr (by simp [h])) (fun h ↦ Or.inl (by simp [h]))
private lemma IsSignVector.eq_neg_of_ne {P : Type*} {σ₁ σ₂ : P → ℝ} (h₁ : IsSignVector σ₁)
    (h₂ : IsSignVector σ₂) {i : P} (hne : σ₁ i ≠ σ₂ i) : σ₁ i = -σ₂ i := by
  rcases (isSignVector_def σ₁).mp h₁ i with a | a <;> rcases (isSignVector_def σ₂).mp h₂ i with
    b | b <;> first | exact absurd (a.trans b.symm) hne | norm_num [a, b]
private lemma sign_eq_of_mul_pos {s₁ s₂ x : ℝ} (h₁ : s₁ = 1 ∨ s₁ = -1) (h₂ : s₂ = 1 ∨ s₂ = -1)
    (hp₁ : 0 < s₁ * x) (hp₂ : 0 < s₂ * x) : s₁ = s₂ := by
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> linarith
private lemma dotProduct_self_pos {R : Type*} [Fintype R] {v : R → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v :=
  let ⟨j, hj⟩ := Classical.not_forall.mp fun h ↦ hv (funext h)
  (mul_self_pos.mpr hj).trans_le (Finset.single_le_sum (fun _ _ ↦ mul_self_nonneg _)
    (Finset.mem_univ j))
private lemma cont_dot {R : Type*} [Fintype R] (v : R → ℝ) :
    Continuous (fun y : R → ℝ ↦ v ⬝ᵥ y) := continuous_const.dotProduct continuous_id
private lemma mulVec_row_smul {P R : Type*} [Fintype R] {H : Matrix P R ℝ} {i₁ i₂ : P} {c : ℝ}
    (h : H i₂ = c • H i₁) (r : R → ℝ) : (H *ᵥ r) i₂ = c * (H *ᵥ r) i₁ :=
  show H i₂ ⬝ᵥ r = c * (H i₁ ⬝ᵥ r) from by rw [h, smul_dotProduct, smul_eq_mul]
private lemma exists_pos_add_smul_mem_open {R : Type*} {U : Set (R → ℝ)} (hU : IsOpen U)
    {x : R → ℝ} (hx : x ∈ U) (v : R → ℝ) : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x + t • v ∈ U := by
  have hc : Continuous fun t : ℝ ↦ x + t • v :=
    continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp (hc.isOpen_preimage U hU) 0 (by simpa using hx)
  have ht : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ) (by norm_num)
  exact ⟨_, ht, (min_le_right _ _).trans_lt (by norm_num), hsub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ))⟩
private lemma exists_mem_open_forall_dotProduct_ne {R ι : Type*} [Fintype R] {U : Set (R → ℝ)}
    (hU : IsOpen U) (hU_ne : U.Nonempty) (s : Finset ι) (v : ι → R → ℝ) (c : ι → ℝ)
    (hv : ∀ m ∈ s, v m ≠ 0) : ∃ y ∈ U, ∀ m ∈ s, v m ⬝ᵥ y ≠ c m := by
  classical induction s using Finset.induction with
  | empty => exact ⟨hU_ne.some, hU_ne.some_mem, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨y₀, hy₀, hs⟩ := ih fun m hm ↦ hv m (Finset.mem_insert_of_mem hm)
    by_cases hya : v a ⬝ᵥ y₀ ≠ c a
    · exact ⟨y₀, hy₀, fun m hm ↦ (Finset.mem_insert.mp hm).elim (· ▸ hya) (hs m)⟩
    · obtain ⟨t, ht, -, hyW⟩ := exists_pos_add_smul_mem_open (hU.inter (isOpen_biInter_finset fun
        m _ ↦ isOpen_ne_fun (cont_dot (v m)) continuous_const)) ⟨hy₀, Set.mem_iInter₂.mpr hs⟩ (v a)
      refine ⟨y₀ + t • v a, hyW.1, fun m hm ↦ (Finset.mem_insert.mp hm).elim (fun h ↦ ?_)
        (Set.mem_iInter₂.mp hyW.2 m)⟩
      subst h; rw [dotProduct_add, dotProduct_smul, smul_eq_mul, not_not.mp hya]
      linarith [mul_pos ht (dotProduct_self_pos (hv m (Finset.mem_insert_self m s)))]

/-- Closedness of the polyhedral cone $\mathcal{W}(\sigma)$. -/
lemma isClosed_signCone {P R : Type*} [Fintype R] (H : Matrix P R ℝ) (σ : P → ℝ) :
    IsClosed (signCone H σ) :=
  (by ext r; simp [mem_signCone_iff] :
    signCone H σ = ⋂ i : P, {r : R → ℝ | 0 ≤ σ i * (H *ᵥ r) i}) ▸
    isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_const.mul (cont_dot (H i)))

/-- Interior characterization of $\mathcal{W}(\sigma)$ when $H$ has no zero rows. -/
theorem mem_interior_signCone_iff {P R : Type*} [Finite P] [Fintype R] {H : Matrix P R ℝ}
    (hH : ∀ i : P, H i ≠ 0) {σ : P → ℝ} (hσ : IsSignVector σ) {r : R → ℝ} :
    r ∈ interior (signCone H σ) ↔ ∀ i : P, 0 < σ i * (H *ᵥ r) i := by
  refine ⟨fun hr i ↦ (mem_signCone_iff.mp (interior_subset hr) i).lt_of_ne' fun heq ↦ ?_, fun hr ↦
    mem_interior.mpr ⟨⋂ i : P, {y | 0 < σ i * (H *ᵥ y) i}, fun y hy ↦ mem_signCone_iff.mpr fun i ↦
      (Set.mem_iInter.mp hy i).le, isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const
        (continuous_const.mul (cont_dot (H i))), Set.mem_iInter.mpr hr⟩⟩
  obtain ⟨t, ht, -, hmem⟩ := exists_pos_add_smul_mem_open isOpen_interior hr ((-σ i) • H i)
  have hineq := mem_signCone_iff.mp (interior_subset hmem) i
  have hm : σ i * σ i = 1 := by rcases (isSignVector_def σ).mp hσ i with h | h <;> norm_num [h]
  rw [show σ i * (H *ᵥ (r + t • ((-σ i) • H i))) i =
      σ i * (H *ᵥ r) i - t * (σ i * σ i) * (H i ⬝ᵥ H i) from by
    change σ i * (H i ⬝ᵥ (r + t • ((-σ i) • H i))) = σ i * (H i ⬝ᵥ r) - _
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring,
    heq, hm] at hineq
  linarith [mul_pos ht (dotProduct_self_pos (hH i))]

/-- Active-chamber superset existence (`Proposition \ref{prop1}`, Proof a, L962--964). -/
theorem exists_activeSign_superset {P R : Type*} [Finite P] [Fintype R] {H : Matrix P R ℝ}
    (hH : ∀ i : P, H i ≠ 0) {σ : P → ℝ} (hσ : IsSignVector σ) :
    ∃ σ' : P → ℝ, IsActiveSign H σ' ∧ signCone H σ ⊆ signCone H σ' := by
  classical cases nonempty_fintype P; let _ : DecidableEq P := Classical.decEq P
  suffices ∀ s : Finset P, ∃ σ' : P → ℝ, IsSignVector σ' ∧
      (∃ r₀ : R → ℝ, ∀ i ∈ s, 0 < σ' i * (H *ᵥ r₀) i) ∧
      ∀ r : R → ℝ, (∀ i ∈ s, 0 ≤ σ i * (H *ᵥ r) i) → ∀ i ∈ s, 0 ≤ σ' i * (H *ᵥ r) i by
    obtain ⟨σ', hσ', ⟨r₀, hr₀⟩, hsub⟩ := this Finset.univ
    exact ⟨σ', (isActiveSign_def H σ').mpr ⟨hσ', r₀, (mem_interior_signCone_iff hH hσ').mpr fun i ↦
      hr₀ i (Finset.mem_univ i)⟩, fun r hr ↦ mem_signCone_iff.mpr fun i ↦ hsub r (fun j _ ↦
        mem_signCone_iff.mp hr j) i (Finset.mem_univ i)⟩
  intro s; induction s using Finset.induction with
  | empty => exact ⟨σ, hσ, ⟨0, by simp⟩, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨σ', hσ', ⟨r₀, hr₀⟩, hsub⟩ := ih
    let U : Set (R → ℝ) := ⋂ i ∈ s, {y : R → ℝ | 0 < σ' i * (H *ᵥ y) i}
    have ⟨v, hv, ⟨r₁, hr₁U, hr₁a⟩, ha_le⟩ : ∃ v : ℝ, (v = 1 ∨ v = -1) ∧
        (∃ r₁ ∈ U, 0 < v * (H *ᵥ r₁) a) ∧
        ∀ r : R → ℝ, (∀ i ∈ insert a s, 0 ≤ σ i * (H *ᵥ r) i) → 0 ≤ v * (H *ᵥ r) a := by
      by_cases hex : ∃ r₁ ∈ U, 0 < σ a * (H *ᵥ r₁) a
      · exact ⟨σ a, (isSignVector_def σ).mp hσ a, hex, fun r hr ↦ hr a (Finset.mem_insert_self a s)⟩
      · push Not at hex
        obtain ⟨r₁, hr₁U, hr₁_ne⟩ := exists_mem_open_forall_dotProduct_ne (isOpen_biInter_finset fun
          i _ ↦ isOpen_lt continuous_const (continuous_const.mul (cont_dot (H i))))
          ⟨r₀, Set.mem_iInter₂.mpr hr₀⟩ {a} (fun _ ↦ H a) (fun _ ↦ 0) (by simpa using hH a)
        have hlt := (hex r₁ hr₁U).lt_of_ne
          (mul_ne_zero (hσ.ne_zero a) (hr₁_ne a (Finset.mem_singleton_self a)))
        refine ⟨-σ a, (isSignVector_def (-σ)).mp hσ.neg a, ⟨r₁, hr₁U, by linarith⟩, fun r hr ↦ ?_⟩
        rw [neg_mul, Left.nonneg_neg_iff]; by_contra hpos; push Not at hpos
        obtain ⟨t, ht0, _, hrt_a⟩ := exists_pos_add_smul_mem_open
          (isOpen_lt continuous_const (continuous_const.mul (cont_dot (H a)))) hpos (r₀ - r)
        have hrtU : r + t • (r₀ - r) ∈ U := Set.mem_iInter₂.mpr fun j hj ↦ by
          change 0 < σ' j * (H *ᵥ (r + t • (r₀ - r))) j
          rw [show σ' j * (H *ᵥ (r + t • (r₀ - r))) j =
              (1 - t) * (σ' j * (H *ᵥ r) j) + t * (σ' j * (H *ᵥ r₀) j) by
            simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub, Pi.add_apply,
              Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring]
          exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hsub r (fun k hk ↦ hr k
            (Finset.mem_insert_of_mem hk)) j hj)) (mul_pos ht0 (hr₀ j hj))
        linarith [hex _ hrtU, show 0 < σ a * (H *ᵥ (r + t • (r₀ - r))) a from hrt_a]
    refine ⟨Function.update σ' a v, ((isSignVector_def _).mpr fun i ↦ if hi : i = a then
        by subst hi; simpa using hv else by simpa [hi] using (isSignVector_def σ').mp hσ' i),
      ⟨r₁, fun i hi ↦ by
        rcases Finset.mem_insert.mp hi with rfl | his
        · simpa using hr₁a
        · simpa [show i ≠ a from fun h ↦ ha (h ▸ his)] using Set.mem_iInter₂.mp hr₁U i his⟩,
      fun r hr i hi ↦ by
        rcases Finset.mem_insert.mp hi with rfl | his
        · simpa using ha_le r hr
        · simpa [show i ≠ a from fun h ↦ ha (h ▸ his)] using
            hsub r (fun j hj ↦ hr j (Finset.mem_insert_of_mem hj)) i his⟩

namespace OrderedConicPartition
variable {P R K : Type*} [Fintype R]
private lemma row_ne_zero (Part : OrderedConicPartition P R K) (i : P) : Part.H i ≠ 0 :=
  ((isValidPartitionMatrix_def Part.H).mp Part.valid_H).2.1 i
lemma isActiveSign_signOf (Part : OrderedConicPartition P R K) (q : K ⊕ K) :
    IsActiveSign Part.H (Part.signOf q) := (Part.active_iff (Part.signOf q)).mpr ⟨q, rfl⟩
lemma isSignVector_signOf (Part : OrderedConicPartition P R K) (q : K ⊕ K) :
    IsSignVector (Part.signOf q) := ((isActiveSign_def Part.H _).mp (Part.isActiveSign_signOf q)).1
lemma interior_cone_nonempty (Part : OrderedConicPartition P R K) (q : K ⊕ K) :
    (interior (Part.cone q)).Nonempty :=
  Part.cone_def q ▸ ((isActiveSign_def Part.H _).mp (Part.isActiveSign_signOf q)).2
lemma isClosed_cone (Part : OrderedConicPartition P R K) (q : K ⊕ K) : IsClosed (Part.cone q) :=
  Part.cone_def q ▸ isClosed_signCone Part.H (Part.signOf q)
lemma mem_interior_cone_iff [Finite P] (Part : OrderedConicPartition P R K) {q : K ⊕ K}
    {r : R → ℝ} : r ∈ interior (Part.cone q) ↔ ∀ i : P, 0 < Part.signOf q i * (Part.H *ᵥ r) i :=
  Part.cone_def q ▸ mem_interior_signCone_iff Part.row_ne_zero (Part.isSignVector_signOf q)
lemma nonempty_index [Finite P] (Part : OrderedConicPartition P R K) : Nonempty K := by
  obtain ⟨σ', hact, -⟩ := exists_activeSign_superset Part.row_ne_zero
    ((isSignVector_def (fun _ : P ↦ (1 : ℝ))).mpr fun _ ↦ Or.inl rfl)
  obtain ⟨k | k, -⟩ := (Part.active_iff σ').mp hact <;> exact ⟨k⟩
/-- **Proposition 1, Part 1a** (`prop1`, L318): $\bigcup_q \mathcal{W}_q = \mathbb{R}^R$. -/
theorem exists_mem_cone [Finite P] (Part : OrderedConicPartition P R K) (r : R → ℝ) :
    ∃ q : K ⊕ K, r ∈ Part.cone q := by
  classical let σ : P → ℝ := fun i ↦ if 0 ≤ (Part.H *ᵥ r) i then 1 else -1
  obtain ⟨σ', hact, hsub⟩ := exists_activeSign_superset Part.row_ne_zero
    ((isSignVector_def σ).mpr fun i ↦ by dsimp [σ]; split_ifs <;> simp)
  obtain ⟨q, rfl⟩ := (Part.active_iff σ').mp hact
  exact ⟨q, (Part.cone_def q).symm ▸
    hsub (mem_signCone_iff.mpr fun i ↦ by dsimp [σ]; split_ifs <;> linarith)⟩
theorem iUnion_cone [Finite P] (Part : OrderedConicPartition P R K) :
    (⋃ q : K ⊕ K, Part.cone q) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun r ↦ Set.mem_iUnion.mpr (Part.exists_mem_cone r)
/-- **Proposition 1, Part 1b** (`prop1`, L318): $\bigcap_q \mathcal{W}_q = \ker H$. -/
theorem iInter_cone [Finite P] (Part : OrderedConicPartition P R K) :
    (⋂ q : K ⊕ K, Part.cone q) = {r | Part.H *ᵥ r = 0} := by
  ext r; simp only [Set.mem_iInter, Part.mem_cone_iff, Set.mem_ofPred_eq]
  refine ⟨fun hr ↦ ?_, fun hr q i ↦ by simp [hr]⟩; obtain ⟨k₀⟩ := Part.nonempty_index; ext i
  have h1 := hr (Sum.inl k₀) i; have h2 := hr (Sum.swap (Sum.inl k₀)) i
  rw [Part.symm_signOf, Pi.neg_apply, neg_mul] at h2
  exact (mul_eq_zero.mp (by linarith)).resolve_left ((Part.isSignVector_signOf _).ne_zero i)
private lemma not_mem_interior_of_inter [Finite P] (Part : OrderedConicPartition P R K)
    {q₁ q₂ : K ⊕ K} (hne : q₁ ≠ q₂) {r : R → ℝ} (hr₂ : r ∈ Part.cone q₂) :
    r ∉ interior (Part.cone q₁) := fun hint ↦ by
  obtain ⟨i, hi⟩ : ∃ i : P, Part.signOf q₁ i ≠ Part.signOf q₂ i :=
    Classical.not_forall.mp fun h ↦ hne (Part.injective_signOf (funext h))
  have hge := Part.mem_cone_iff.mp hr₂ i
  rw [(Part.isSignVector_signOf q₂).eq_neg_of_ne (Part.isSignVector_signOf q₁) hi.symm,
    neg_mul] at hge
  linarith [Part.mem_interior_cone_iff.mp hint i]
/-- **Proposition 1, Part 1c** (`prop1`, L318): distinct chambers meet only on their boundaries. -/
theorem cone_inter_eq_frontier_inter [Finite P] (Part : OrderedConicPartition P R K)
    {q₁ q₂ : K ⊕ K} (hne : q₁ ≠ q₂) :
    Part.cone q₁ ∩ Part.cone q₂ = frontier (Part.cone q₁) ∩ frontier (Part.cone q₂) := by
  rw [(Part.isClosed_cone q₁).frontier_eq, (Part.isClosed_cone q₂).frontier_eq]
  ext r; simp only [Set.mem_inter_iff, Set.mem_sdiff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, Part.not_mem_interior_of_inter hne h2⟩,
    ⟨h2, Part.not_mem_interior_of_inter hne.symm h1⟩⟩, fun ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ ↦ ⟨h1, h2⟩⟩
/-- **Proposition 1, Part 2** (`prop1`, L319): $\mathcal{W}_q^\circ \cap \mathbb{R}_+^R \ne
\emptyset$ and $\bigcup_q (\mathcal{W}_q \cap \mathbb{R}_+^R) = \mathbb{R}_+^R$. -/
theorem interior_cone_inter_posOrthant_nonempty [Finite P] (Part : OrderedConicPartition P R K)
    (q : K ⊕ K) : (interior (Part.cone q) ∩ posOrthant R).Nonempty := by
  obtain ⟨rStar, hrStar⟩ := Part.interior_cone_nonempty q
  obtain ⟨μ, hμ_pos, hHμ⟩ := ((isValidPartitionMatrix_def Part.H).mp Part.valid_H).2.2
  refine ⟨rStar + (1 + ∑ j : R, |rStar j| / μ j) • μ, Part.mem_interior_cone_iff.mpr fun i ↦ by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hHμ, smul_zero, add_zero]
      exact Part.mem_interior_cone_iff.mp hrStar i, mem_posOrthant_iff.mpr fun j ↦ ?_⟩
  have hle_sum : |rStar j| / μ j ≤ ∑ j' : R, |rStar j'| / μ j' := Finset.single_le_sum
    (fun j' _ ↦ div_nonneg (abs_nonneg (rStar j')) (mem_posOrthant_iff.mp hμ_pos j').le)
    (Finset.mem_univ j)
  have hlt : |rStar j| < (1 + ∑ j' : R, |rStar j'| / μ j') * μ j :=
    (div_lt_iff₀ (mem_posOrthant_iff.mp hμ_pos j)).mp (by linarith)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [neg_le_abs (rStar j)]
theorem iUnion_cone_inter_posOrthant [Finite P] (Part : OrderedConicPartition P R K) :
    (⋃ q : K ⊕ K, Part.cone q ∩ posOrthant R) = posOrthant R := by
  rw [← Set.iUnion_inter, Part.iUnion_cone, Set.univ_inter]
/-- **Proposition 1, Part 3** (`prop1`, L320): $\mathcal{W}_{-q} = -\mathcal{W}_q$. -/
theorem cone_swap (Part : OrderedConicPartition P R K) (q : K ⊕ K) :
    Part.cone (Sum.swap q) = {r | -r ∈ Part.cone q} := by
  ext r; simp [Part.cone_def, Part.symm_signOf, Matrix.mulVec_neg]
end OrderedConicPartition

private lemma isActiveSign_neg_iff {P R : Type*} [Finite P] [Fintype R] {H : Matrix P R ℝ}
    (hH : ∀ i : P, H i ≠ 0) {σ : P → ℝ} : IsActiveSign H (-σ) ↔ IsActiveSign H σ :=
  have haux : ∀ τ : P → ℝ, IsActiveSign H τ → IsActiveSign H (-τ) := fun τ hτ ↦
    let ⟨hτ_s, r, hr⟩ := (isActiveSign_def H τ).mp hτ
    (isActiveSign_def H (-τ)).mpr ⟨hτ_s.neg, -r, (mem_interior_signCone_iff hH hτ_s.neg).mpr
      fun i ↦ by simpa [Matrix.mulVec_neg] using (mem_interior_signCone_iff hH hτ_s).mp hr i⟩
  ⟨fun h ↦ neg_neg σ ▸ haux (-σ) h, haux σ⟩

/-- **Proposition 1 Construction** (`prop1`, L320): every valid partition matrix $H$ admits an
`OrderedConicPartition` into $2 \cdot \mathrm{halfM}$ active chambers with $\mathrm{halfM} > 0$. -/
theorem exists_orderedConicPartition {P R : Type*} [Finite P] [Fintype R] {H : Matrix P R ℝ}
    (hH : IsValidPartitionMatrix H) :
    ∃ (halfM : ℕ) (_ : 0 < halfM) (Part : OrderedConicPartition P R (Fin halfM)), Part.H = H := by
  classical cases nonempty_fintype P; let _ : DecidableEq P := Classical.decEq P
  obtain ⟨⟨i₀⟩, hH_rows, -⟩ := (isValidPartitionMatrix_def H).mp hH
  let _ : Fintype (P → Bool) := Pi.instFintype
  let allSigns := Finset.univ.image (fun b : P → Bool ↦ fun i ↦ if b i then (1 : ℝ) else -1)
  have mem_all : ∀ {τ : P → ℝ}, IsSignVector τ → τ ∈ allSigns := fun {τ} hτ ↦
    Finset.mem_image.mpr ⟨fun i ↦ decide (τ i = 1), Finset.mem_univ _,
      funext fun i ↦ by rcases (isSignVector_def τ).mp hτ i with h | h <;> norm_num [h]⟩
  let _ : DecidablePred (fun σ : P → ℝ ↦ σ i₀ = 1 ∧ IsActiveSign H σ) := Classical.decPred _
  let posSigns := allSigns.filter (fun σ ↦ σ i₀ = 1 ∧ IsActiveSign H σ)
  have hpos_ne : posSigns.Nonempty := by
    obtain ⟨σ₀, hact₀, -⟩ := exists_activeSign_superset hH_rows
      ((isSignVector_def (fun _ : P ↦ (1 : ℝ))).mpr fun _ ↦ Or.inl rfl)
    have hσ₀ := ((isActiveSign_def H σ₀).mp hact₀).1
    rcases (isSignVector_def σ₀).mp hσ₀ i₀ with hi | hi
    exacts [⟨σ₀, Finset.mem_filter.mpr ⟨mem_all hσ₀, hi, hact₀⟩⟩, ⟨-σ₀, Finset.mem_filter.mpr
      ⟨mem_all hσ₀.neg, by norm_num [hi], (isActiveSign_neg_iff hH_rows).mpr hact₀⟩⟩]
  let e := posSigns.equivFin.symm; let signOf := Sum.elim (fun k ↦ (e k).1) (fun k ↦ -(e k).1)
  refine ⟨posSigns.card, Finset.card_pos.mpr hpos_ne, ⟨H, hH, signOf, ?_, ?_, ?_⟩, rfl⟩
  · have hno : ∀ k₁ k₂, (e k₁).1 = -(e k₂).1 → False := fun k₁ k₂ h ↦ by
      linarith [congrFun h i₀, (Finset.mem_filter.mp (e k₁).2).2.1,
        (Finset.mem_filter.mp (e k₂).2).2.1, Pi.neg_apply (e k₂).1 i₀]
    rintro (k₁ | k₁) (k₂ | k₂) heq
    exacts [congrArg Sum.inl (e.injective (Subtype.ext heq)), absurd heq (hno k₁ k₂),
      absurd heq.symm (hno k₂ k₁), congrArg Sum.inr (e.injective (Subtype.ext (neg_injective heq)))]
  · refine fun σ ↦ ⟨fun hact ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
    · have hσ_s := ((isActiveSign_def H σ).mp hact).1
      rcases (isSignVector_def σ).mp hσ_s i₀ with hi₀ | hi₀
      exacts [⟨Sum.inl (e.symm ⟨σ, Finset.mem_filter.mpr ⟨mem_all hσ_s, hi₀, hact⟩⟩), by
        simp [signOf]⟩, ⟨Sum.inr (e.symm ⟨-σ, Finset.mem_filter.mpr ⟨mem_all hσ_s.neg,
          by norm_num [hi₀], (isActiveSign_neg_iff hH_rows).mpr hact⟩⟩), by simp [signOf]⟩]
    · rcases q with k | k <;> subst hq
      exacts [(Finset.mem_filter.mp (e k).2).2.2,
        (isActiveSign_neg_iff hH_rows).mpr (Finset.mem_filter.mp (e k).2).2.2]
  · rintro (k | k) <;> simp [signOf]

/-! ## 2. Reduced Matrix $\tilde{H}$, Distance $d_r$, Neighbors, and Switched Index $s_{kj}$ -/

/-- Row proportionality equivalence on $P$: row $i_2$ is a nonzero multiple of row $i_1$ (L403). -/
def RowProportional {P R : Type*} (H : Matrix P R ℝ) (i₁ i₂ : P) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ H i₂ = c • H i₁
lemma rowProportional_def {P R : Type*} (H : Matrix P R ℝ) (i₁ i₂ : P) :
    RowProportional H i₁ i₂ ↔ ∃ c : ℝ, c ≠ 0 ∧ H i₂ = c • H i₁ := Iff.rfl
lemma RowProportional.refl {P R : Type*} {H : Matrix P R ℝ} (i : P) : RowProportional H i i :=
  ⟨1, one_ne_zero, (one_smul ℝ (H i)).symm⟩
lemma RowProportional.symm {P R : Type*} {H : Matrix P R ℝ} {i₁ i₂ : P}
    (h : RowProportional H i₁ i₂) : RowProportional H i₂ i₁ :=
  let ⟨c, hc, hr⟩ := h; ⟨c⁻¹, inv_ne_zero hc, by rw [hr, inv_smul_smul₀ hc]⟩
lemma RowProportional.trans {P R : Type*} {H : Matrix P R ℝ} {i₁ i₂ i₃ : P}
    (h₁₂ : RowProportional H i₁ i₂) (h₂₃ : RowProportional H i₂ i₃) : RowProportional H i₁ i₃ :=
  let ⟨c₁, hc₁, hr₁⟩ := h₁₂; let ⟨c₂, hc₂, hr₂⟩ := h₂₃
  ⟨c₂ * c₁, mul_ne_zero hc₂ hc₁, by rw [hr₂, hr₁, smul_smul]⟩
lemma equivalence_rowProportional {P R : Type*} (H : Matrix P R ℝ) :
    Equivalence (RowProportional H) :=
  ⟨RowProportional.refl, RowProportional.symm, RowProportional.trans⟩
/-- Setoid of proportional rows on `P` (`RowProportional H`). -/
def rowProportionalSetoid {P R : Type*} (H : Matrix P R ℝ) : Setoid P :=
  ⟨RowProportional H, equivalence_rowProportional H⟩
/-- Canonical reduced row index set $\tilde{P} \subseteq P$ (`reducedRows H`, L403). -/
noncomputable def reducedRows {P R : Type*} [Fintype P] [DecidableEq P] (H : Matrix P R ℝ) :
    Finset P := by
  classical exact Finset.univ.image fun i : P ↦
    @Quotient.out P (rowProportionalSetoid H) (@Quotient.mk P (rowProportionalSetoid H) i)
lemma exists_mem_reducedRows_rowProportional {P R : Type*} [Fintype P] [DecidableEq P]
    (H : Matrix P R ℝ) (i : P) : ∃ i' ∈ reducedRows H, RowProportional H i' i := by
  classical let s := rowProportionalSetoid H
  exact ⟨@Quotient.out P s (@Quotient.mk P s i),
    Finset.mem_image_of_mem _ (Finset.mem_univ _), @Quotient.mk_out P s i⟩
lemma eq_of_mem_reducedRows_of_rowProportional {P R : Type*} [Fintype P] [DecidableEq P]
    {H : Matrix P R ℝ} {i₁ i₂ : P} (hi₁ : i₁ ∈ reducedRows H) (hi₂ : i₂ ∈ reducedRows H)
    (hprop : RowProportional H i₁ i₂) : i₁ = i₂ := by
  classical dsimp [reducedRows] at hi₁ hi₂; let s := rowProportionalSetoid H
  obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp hi₁; obtain ⟨j₂, -, rfl⟩ := Finset.mem_image.mp hi₂
  have hmk := @Quotient.sound P s _ _ hprop
  rw [@Quotient.out_eq P s, @Quotient.out_eq P s] at hmk; exact congrArg (@Quotient.out P s) hmk
lemma reducedRows_not_smul {P R : Type*} [Fintype P] [DecidableEq P] {H : Matrix P R ℝ}
    (hH : ∀ i : P, H i ≠ 0) {i₁ i₂ : P} (hi₁ : i₁ ∈ reducedRows H) (hi₂ : i₂ ∈ reducedRows H)
    (hne : i₁ ≠ i₂) (c : ℝ) : H i₂ ≠ c • H i₁ := fun heq ↦ hne
  (eq_of_mem_reducedRows_of_rowProportional hi₁ hi₂ ⟨c, fun hc ↦ hH i₂ (by simp [heq, hc]), heq⟩)

namespace OrderedConicPartition
variable {P R K : Type*} [Fintype R] (Part : OrderedConicPartition P R K)
lemma signOf_eq_realSign_mul_of_smul [Finite P] {i₁ i₂ : P} {c : ℝ} (hc : c ≠ 0)
    (hrow : Part.H i₂ = c • Part.H i₁) (q : K ⊕ K) :
    Part.signOf q i₂ = realSign c * Part.signOf q i₁ := by
  obtain ⟨r, hr⟩ := Part.interior_cone_nonempty q
  have h1 := Part.mem_interior_cone_iff.mp hr i₁; have h2 := Part.mem_interior_cone_iff.mp hr i₂
  rw [mulVec_row_smul hrow r] at h2; have hs := (isSignVector_def _).mp (Part.isSignVector_signOf q)
  rcases hc.lt_or_gt with hc_neg | hc_pos
  · rw [realSign_of_neg hc_neg, neg_one_mul]
    have heq := sign_eq_of_mul_pos ((isSignVector_def _).mp (Part.isSignVector_signOf q).neg i₂)
      (hs i₁) (by simp only [Pi.neg_apply]; nlinarith) h1
    simp only [Pi.neg_apply] at heq; linarith
  · rw [realSign_of_pos hc_pos, one_mul]
    exact sign_eq_of_mul_pos (hs i₂) (hs i₁) ((mul_pos_iff_of_pos_right hc_pos).mp (by linarith)) h1
lemma signOf_eq_iff_of_rowProportional [Finite P] {i₁ i₂ : P} (hprop : RowProportional Part.H i₁ i₂)
    (q₁ q₂ : K ⊕ K) :
    Part.signOf q₁ i₁ = Part.signOf q₂ i₁ ↔ Part.signOf q₁ i₂ = Part.signOf q₂ i₂ :=
  let ⟨c, hc, hrow⟩ := hprop
  by rw [Part.signOf_eq_realSign_mul_of_smul hc hrow q₁, Part.signOf_eq_realSign_mul_of_smul hc
      hrow q₂]
     exact (mul_right_inj' (realSign_eq_zero_iff.not.mpr hc)).symm
lemma cone_eq_reducedRows [Fintype P] [DecidableEq P] (q : K ⊕ K) :
    Part.cone q = {r | ∀ i ∈ reducedRows Part.H, 0 ≤ Part.signOf q i * (Part.H *ᵥ r) i} := by
  ext r; rw [Part.mem_cone_iff, Set.mem_ofPred_eq]; refine ⟨fun hr i _ ↦ hr i, fun hr i ↦ ?_⟩
  obtain ⟨i', hi', c, hc, hrow⟩ := exists_mem_reducedRows_rowProportional Part.H i
  rw [show Part.signOf q i * (Part.H *ᵥ r) i = (realSign c * c) *
      (Part.signOf q i' * (Part.H *ᵥ r) i') by
    rw [Part.signOf_eq_realSign_mul_of_smul hc hrow q, mulVec_row_smul hrow r]; ring]
  exact mul_nonneg (realSign_mul_self_nonneg c) (hr i' hi')
end OrderedConicPartition

section Adjacency
variable {P R K : Type*} [Fintype P] [DecidableEq P] [Fintype R]

/-- Chamber Hamming distance $d_r(\mathcal{W}_{q_1}, \mathcal{W}_{q_2})$ on $\tilde{\Sigma}$. -/
noncomputable def regionDist (Part : OrderedConicPartition P R K) (q₁ q₂ : K ⊕ K) : ℕ := by
  classical exact ((reducedRows Part.H).filter (fun i ↦ Part.signOf q₁ i ≠ Part.signOf q₂ i)).card
@[simp] lemma regionDist_self (Part : OrderedConicPartition P R K) (q : K ⊕ K) :
    regionDist Part q q = 0 := by classical dsimp [regionDist]; simp
@[simp] lemma regionDist_eq_zero_iff (Part : OrderedConicPartition P R K) {q₁ q₂ : K ⊕ K} :
    regionDist Part q₁ q₂ = 0 ↔ q₁ = q₂ := by
  classical dsimp [regionDist]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  refine ⟨fun h ↦ Part.injective_signOf (funext fun i ↦ ?_), fun h ↦ h ▸ by simp⟩
  obtain ⟨i', hi', hprop⟩ := exists_mem_reducedRows_rowProportional Part.H i
  exact (Part.signOf_eq_iff_of_rowProportional hprop q₁ q₂).mp (not_not.mp (h hi'))
lemma regionDist_comm (Part : OrderedConicPartition P R K) (q₁ q₂ : K ⊕ K) :
    regionDist Part q₁ q₂ = regionDist Part q₂ q₁ := by
  classical dsimp [regionDist]; congr 1; ext i; simp [ne_comm]
lemma regionDist_triangle (Part : OrderedConicPartition P R K) (q₁ q₂ q₃ : K ⊕ K) :
    regionDist Part q₁ q₃ ≤ regionDist Part q₁ q₂ + regionDist Part q₂ q₃ := by
  classical refine (Finset.card_le_card fun i hi ↦ ?_).trans (Finset.card_union_le _ _)
  rw [Finset.mem_filter] at hi; rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  exact (eq_or_ne (Part.signOf q₁ i) (Part.signOf q₂ i)).elim (fun h ↦ Or.inr ⟨hi.1, h ▸ hi.2⟩)
    (fun h ↦ Or.inl ⟨hi.1, h⟩)
/-- Neighbor chamber set $\mathcal{N}_q = \{q' \mid d_r(\mathcal{W}_{q'}, \mathcal{W}_q) = 1\}$. -/
def neighborSet (Part : OrderedConicPartition P R K) (q : K ⊕ K) : Set (K ⊕ K) :=
  {q' | regionDist Part q' q = 1}
lemma neighborSet_def (Part : OrderedConicPartition P R K) (q : K ⊕ K) :
    neighborSet Part q = {q' | regionDist Part q' q = 1} := by dsimp [neighborSet]
@[simp] lemma mem_neighborSet_iff {Part : OrderedConicPartition P R K} {q j : K ⊕ K} :
    j ∈ neighborSet Part q ↔ regionDist Part j q = 1 := Iff.rfl
lemma mem_neighborSet_comm {Part : OrderedConicPartition P R K} {q j : K ⊕ K} :
    j ∈ neighborSet Part q ↔ q ∈ neighborSet Part j := by simp [regionDist_comm]
/-- Neighboring pair set $\mathcal{N} = \{(j, q) \mid d_r(\mathcal{W}_j, \mathcal{W}_q) = 1\}$. -/
def neighborPairs (Part : OrderedConicPartition P R K) : Set ((K ⊕ K) × (K ⊕ K)) :=
  {p | regionDist Part p.1 p.2 = 1}
lemma neighborPairs_def (Part : OrderedConicPartition P R K) :
    neighborPairs Part = {p | regionDist Part p.1 p.2 = 1} := by dsimp [neighborPairs]
@[simp] lemma mem_neighborPairs_iff {Part : OrderedConicPartition P R K} {p : (K ⊕ K) × (K ⊕ K)} :
    p ∈ neighborPairs Part ↔ regionDist Part p.1 p.2 = 1 := Iff.rfl
/-- Switched row index $s_{qj} \in \tilde{P}$ (`switchedRow Part q j`, L408). -/
noncomputable def switchedRow (Part : OrderedConicPartition P R K) (q j : K ⊕ K) : P := by
  classical let _ : Nonempty P := ((isValidPartitionMatrix_def Part.H).mp Part.valid_H).1
  exact if h : ∃ i ∈ reducedRows Part.H, Part.signOf q i ≠ Part.signOf j i then Classical.choose h
    else Classical.arbitrary P
private lemma switchedRow_spec {Part : OrderedConicPartition P R K} {q j : K ⊕ K}
    (hj : j ∈ neighborSet Part q) : switchedRow Part q j ∈ reducedRows Part.H ∧
      Part.signOf q (switchedRow Part q j) ≠ Part.signOf j (switchedRow Part q j) := by
  classical have hc1 : regionDist Part q j = 1 := (regionDist_comm Part q j).trans hj
  dsimp [regionDist] at hc1; obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
  have ha_m := Finset.mem_filter.mp (ha ▸ Finset.mem_singleton_self a)
  dsimp [switchedRow]; split_ifs with h
  exacts [Classical.choose_spec h, absurd ⟨a, ha_m.1, ha_m.2⟩ h]
lemma switchedRow_mem_reducedRows {Part : OrderedConicPartition P R K} {q j : K ⊕ K}
    (hj : j ∈ neighborSet Part q) : switchedRow Part q j ∈ reducedRows Part.H :=
  (switchedRow_spec hj).1
lemma signOf_switchedRow_ne {Part : OrderedConicPartition P R K} {q j : K ⊕ K}
    (hj : j ∈ neighborSet Part q) :
    Part.signOf q (switchedRow Part q j) ≠ Part.signOf j (switchedRow Part q j) :=
  (switchedRow_spec hj).2
lemma eq_switchedRow_of_mem_reducedRows {Part : OrderedConicPartition P R K} {q j : K ⊕ K}
    (hj : j ∈ neighborSet Part q) {i : P} (hi : i ∈ reducedRows Part.H)
    (hne : Part.signOf q i ≠ Part.signOf j i) : i = switchedRow Part q j := by
  classical have hc1 : regionDist Part q j = 1 := (regionDist_comm Part q j).trans hj
  dsimp [regionDist] at hc1; obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
  exact (Finset.mem_singleton.mp (ha ▸ Finset.mem_filter.mpr ⟨hi, hne⟩)).trans
    (Finset.mem_singleton.mp (ha ▸ Finset.mem_filter.mpr (switchedRow_spec hj))).symm
lemma signOf_switchedRow_eq_neg {Part : OrderedConicPartition P R K} {q j : K ⊕ K}
    (hj : j ∈ neighborSet Part q) :
    Part.signOf j (switchedRow Part q j) = -Part.signOf q (switchedRow Part q j) :=
  (Part.isSignVector_signOf j).eq_neg_of_ne (Part.isSignVector_signOf q)
    (signOf_switchedRow_ne hj).symm
lemma signOf_eq_of_not_rowProportional {Part : OrderedConicPartition P R K} {q j : K ⊕ K}
    (hj : j ∈ neighborSet Part q) {i : P}
    (hnot : ¬ RowProportional Part.H i (switchedRow Part q j)) :
    Part.signOf j i = Part.signOf q i := by
  obtain ⟨i', hi', hprop⟩ := exists_mem_reducedRows_rowProportional Part.H i
  exact ((Part.signOf_eq_iff_of_rowProportional hprop q j).mp <| by
    by_contra hne; exact hnot ((eq_switchedRow_of_mem_reducedRows hj hi' hne) ▸ hprop.symm)).symm
lemma switchedRow_comm {Part : OrderedConicPartition P R K} {q j : K ⊕ K}
    (hj : j ∈ neighborSet Part q) : switchedRow Part q j = switchedRow Part j q :=
  have hq := mem_neighborSet_comm.mp hj
  (eq_switchedRow_of_mem_reducedRows hj (switchedRow_mem_reducedRows hq)
    (signOf_switchedRow_ne hq).symm).symm
lemma switchedRow_rowProportional {Part : OrderedConicPartition P R K} {q j : K ⊕ K}
    (hj : j ∈ neighborSet Part q) :
    RowProportional Part.H (switchedRow Part q j) (switchedRow Part j q) :=
  (switchedRow_comm hj) ▸ RowProportional.refl _

/-! ## 3. Lemma 1 (`lem.cont_induction`) and Lemma 2 (`lem.basis`) -/

private lemma exists_first_crossing_neighbor (Part : OrderedConicPartition P R K) (q₁ : K ⊕ K)
    {U : Set (R → ℝ)} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ∃ r₂ ∈ U, (∃ a ∈ reducedRows Part.H, Part.signOf q₁ a * (Part.H *ᵥ r₂) a < 0) →
      ∃ aStar ∈ reducedRows Part.H, Part.signOf q₁ aStar * (Part.H *ᵥ r₂) aStar < 0 ∧
        ∃ ℓ ∈ neighborSet Part q₁, switchedRow Part q₁ ℓ = aStar ∧
          Part.signOf ℓ aStar = -Part.signOf q₁ aStar ∧
          ∀ a ∈ reducedRows Part.H, a ≠ aStar → Part.signOf ℓ a = Part.signOf q₁ a := by
  classical obtain ⟨r₁, hr₁⟩ := Part.interior_cone_nonempty q₁
  have hr₁_pos := Part.mem_interior_cone_iff.mp hr₁
  let v : P × P → R → ℝ :=
    fun p ↦ ((Part.H *ᵥ r₁) p.1) • Part.H p.2 - ((Part.H *ᵥ r₁) p.2) • Part.H p.1
  obtain ⟨r₂, hr₂U, havoid⟩ := exists_mem_open_forall_dotProduct_ne hU_open hU_ne
    (((reducedRows Part.H) ×ˢ (reducedRows Part.H)).filter (fun p ↦ p.1 ≠ p.2)) v (fun _ ↦ 0)
    fun p hp hz ↦ by
      obtain ⟨hp_m, hp_ne⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_m
      have hp1_nz : (Part.H *ᵥ r₁) p.1 ≠ 0 := fun h0 ↦ by have := hr₁_pos p.1; simp [h0] at this
      refine reducedRows_not_smul Part.row_ne_zero hp1 hp2 hp_ne
        ((Part.H *ᵥ r₁) p.2 / (Part.H *ᵥ r₁) p.1) ?_
      rw [← inv_smul_smul₀ hp1_nz (Part.H p.2), sub_eq_zero.mp hz, smul_smul, div_eq_mul_inv,
        mul_comm]
  refine ⟨r₂, hr₂U, fun ⟨a₀, ha₀_r, ha₀_n⟩ ↦ ?_⟩
  let D := (reducedRows Part.H).filter (fun a ↦ Part.signOf q₁ a * (Part.H *ᵥ r₂) a < 0)
  let u : P → ℝ := fun a ↦ Part.signOf q₁ a * (Part.H *ᵥ r₁) a
  let w : P → ℝ := fun a ↦ -Part.signOf q₁ a * (Part.H *ᵥ r₂) a
  let τ : P → ℝ := fun a ↦ u a / (u a + w a)
  have hw_pos : ∀ a ∈ D, 0 < w a := fun a ha ↦ by dsimp [w]; linarith [(Finset.mem_filter.mp ha).2]
  have hτ_bds : ∀ a ∈ D, 0 < τ a ∧ τ a < 1 := fun a ha ↦
    ⟨div_pos (hr₁_pos a) (add_pos (hr₁_pos a) (hw_pos a ha)),
      (div_lt_one (add_pos (hr₁_pos a) (hw_pos a ha))).mpr (by linarith [hw_pos a ha])⟩
  have hτ_inj : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → τ a ≠ τ b := fun a ha b hb hab heq ↦ by
    apply havoid (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp hb).1⟩, hab⟩)
    have hcross := (div_eq_div_iff (add_pos (hr₁_pos a) (hw_pos a ha)).ne'
      (add_pos (hr₁_pos b) (hw_pos b hb)).ne').mp heq
    have hdet : Part.signOf q₁ a * Part.signOf q₁ b *
        ((Part.H *ᵥ r₁) a * (Part.H *ᵥ r₂) b - (Part.H *ᵥ r₁) b * (Part.H *ᵥ r₂) a) = 0 := by
      dsimp [u, w] at hcross; linarith
    simp only [v, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    exact (mul_eq_zero.mp hdet).resolve_left (mul_ne_zero
      ((Part.isSignVector_signOf q₁).ne_zero a) ((Part.isSignVector_signOf q₁).ne_zero b))
  obtain ⟨aStar, haStarD, haStar_min⟩ :=
    D.exists_min_image τ ⟨a₀, Finset.mem_filter.mpr ⟨ha₀_r, ha₀_n⟩⟩
  have haStar_red := (Finset.mem_filter.mp haStarD).1
  let S : Finset ℝ := insert 1 ((D.erase aStar).image τ)
  let thi := S.min' (Finset.insert_nonempty _ _); let tStar := (τ aStar + thi) / 2
  have hτ_lt_thi : τ aStar < thi := (Finset.lt_min'_iff S _).mpr fun x hx ↦
    (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ (hτ_bds aStar haStarD).2) fun hx' ↦
      let ⟨b, hb, hbx⟩ := Finset.mem_image.mp hx'
      hbx ▸ (haStar_min b (Finset.mem_of_mem_erase hb)).lt_of_ne
        (hτ_inj aStar haStarD b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb).symm)
  have ⟨ht0, ht1⟩ : 0 < tStar ∧ tStar < 1 :=
    ⟨by dsimp [tStar]; linarith [(hτ_bds aStar haStarD).1],
      by have := S.min'_le 1 (Finset.mem_insert_self _ _); dsimp [tStar]; linarith⟩
  let γ : R → ℝ := (1 - tStar) • r₁ + tStar • r₂
  have hγ_eq : ∀ a : P, Part.signOf q₁ a * (Part.H *ᵥ γ) a = u a - tStar * (u a + w a) := fun a ↦ by
    simp only [γ, u, w, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]; ring
  have hγ_aStar : Part.signOf q₁ aStar * (Part.H *ᵥ γ) aStar < 0 := by
    have := (div_lt_iff₀ (add_pos (hr₁_pos aStar) (hw_pos aStar haStarD))).mp
      (show τ aStar < tStar by dsimp [tStar]; linarith); linarith [hγ_eq aStar]
  have hγ_other : ∀ a ∈ reducedRows Part.H, a ≠ aStar → 0 < Part.signOf q₁ a * (Part.H *ᵥ γ) a := by
    intro a ha hne; by_cases haD : a ∈ D
    · have hthi_a : thi ≤ τ a := S.min'_le _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem τ (Finset.mem_erase.mpr ⟨hne, haD⟩)))
      have := (lt_div_iff₀ (add_pos (hr₁_pos a) (hw_pos a haD))).mp
        (show tStar < τ a by dsimp [tStar]; linarith); linarith [hγ_eq a]
    · have hpos := not_lt.mp fun hn ↦ haD (Finset.mem_filter.mpr ⟨ha, hn⟩)
      rw [show Part.signOf q₁ a * (Part.H *ᵥ γ) a =
          (1 - tStar) * u a + tStar * (Part.signOf q₁ a * (Part.H *ᵥ r₂) a) by
        dsimp [w] at *; linarith [hγ_eq a]]
      exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (hr₁_pos a)) (mul_nonneg ht0.le hpos)
  have hγ_nz : ∀ i : P, (Part.H *ᵥ γ) i ≠ 0 := fun i ↦ by
    obtain ⟨a, ha, c, hc, hrow⟩ := exists_mem_reducedRows_rowProportional Part.H i
    rw [mulVec_row_smul hrow γ]
    exact mul_ne_zero hc fun h0 ↦ if heq : a = aStar then by subst heq; simp [h0] at hγ_aStar
      else by simpa [h0] using hγ_other a ha heq
  let σStar : P → ℝ := fun i ↦ if 0 < (Part.H *ᵥ γ) i then 1 else -1
  have hσStar : IsSignVector σStar := (isSignVector_def _).mpr fun i ↦ by
    dsimp [σStar]; split_ifs <;> simp
  have hγ_int : γ ∈ interior (signCone Part.H σStar) :=
    (mem_interior_signCone_iff Part.row_ne_zero hσStar).mpr fun i ↦ by
      dsimp [σStar]; split_ifs with hp
      exacts [by linarith, by linarith [lt_of_le_of_ne (not_lt.mp hp) (hγ_nz i)]]
  obtain ⟨ℓ, hℓ_eq⟩ :=
    (Part.active_iff σStar).mp ((isActiveSign_def Part.H σStar).mpr ⟨hσStar, γ, hγ_int⟩)
  have hℓ_pos := Part.mem_interior_cone_iff.mp
    (show γ ∈ interior (Part.cone ℓ) by rw [Part.cone_def, hℓ_eq]; exact hγ_int)
  have hsℓ := (isSignVector_def _).mp (Part.isSignVector_signOf ℓ)
  have hℓ_aStar : Part.signOf ℓ aStar = -Part.signOf q₁ aStar := sign_eq_of_mul_pos (hsℓ aStar)
    ((isSignVector_def _).mp (Part.isSignVector_signOf q₁).neg aStar) (hℓ_pos aStar)
    (by simp; linarith)
  have hℓ_other : ∀ a ∈ reducedRows Part.H, a ≠ aStar → Part.signOf ℓ a = Part.signOf q₁ a :=
    fun a ha hne ↦ sign_eq_of_mul_pos (hsℓ a)
      ((isSignVector_def _).mp (Part.isSignVector_signOf q₁) a) (hℓ_pos a) (hγ_other a ha hne)
  have hStar_ne : Part.signOf q₁ aStar ≠ Part.signOf ℓ aStar := fun heq ↦
    (Part.isSignVector_signOf q₁).ne_zero aStar (by linarith)
  have hdist : regionDist Part ℓ q₁ = 1 := by
    rw [regionDist_comm]; dsimp [regionDist]
    rw [show (reducedRows Part.H).filter (fun i ↦ Part.signOf q₁ i ≠ Part.signOf ℓ i) =
        {aStar} from Finset.ext fun b ↦ by
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hb, hne⟩ ↦ by by_contra h; exact hne (hℓ_other b hb h).symm,
        fun hb ↦ hb ▸ ⟨haStar_red, hStar_ne⟩⟩, Finset.card_singleton]
  exact ⟨aStar, haStar_red, (Finset.mem_filter.mp haStarD).2, ℓ, hdist,
    (eq_switchedRow_of_mem_reducedRows hdist haStar_red hStar_ne).symm, hℓ_aStar, hℓ_other⟩

private lemma lemma1_step (Part : OrderedConicPartition P R K) {q₁ q₂ : K ⊕ K} {N : ℕ}
    (hdist : regionDist Part q₁ q₂ = N) (hN : 0 < N) :
    ∃ ℓ : K ⊕ K, regionDist Part q₁ ℓ = 1 ∧ regionDist Part ℓ q₂ = N - 1 ∧
      Part.signOf ℓ (switchedRow Part q₁ ℓ) = Part.signOf q₂ (switchedRow Part q₁ ℓ) := by
  classical
  obtain ⟨r₂, hr₂, hcross⟩ := exists_first_crossing_neighbor Part q₁
    isOpen_interior (Part.interior_cone_nonempty q₂)
  have hr₂_pos := Part.mem_interior_cone_iff.mp hr₂
  have hneg_iff : ∀ a ∈ reducedRows Part.H,
      Part.signOf q₁ a * (Part.H *ᵥ r₂) a < 0 ↔ Part.signOf q₁ a ≠ Part.signOf q₂ a := fun a _ ↦
    ⟨fun hn heq ↦ by linarith [hr₂_pos a, heq ▸ hn], fun hne ↦ by
      rw [(Part.isSignVector_signOf q₁).eq_neg_of_ne (Part.isSignVector_signOf q₂) hne, neg_mul]
      linarith [hr₂_pos a]⟩
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (show 0 < ((reducedRows Part.H).filter (fun i ↦
    Part.signOf q₁ i ≠ Part.signOf q₂ i)).card by change 0 < regionDist Part q₁ q₂; omega)
  obtain ⟨aStar, haStar_red, haStar_neg, ℓ, hℓ_nbr, hsw, hℓ_aStar, hℓ_other⟩ := hcross
    ⟨a₀, (Finset.mem_filter.mp ha₀).1,
      (hneg_iff a₀ (Finset.mem_filter.mp ha₀).1).mpr (Finset.mem_filter.mp ha₀).2⟩
  have haStar_ne := (hneg_iff aStar haStar_red).mp haStar_neg
  have hℓ_q₂ : Part.signOf ℓ aStar = Part.signOf q₂ aStar := by
    rw [hℓ_aStar, (Part.isSignVector_signOf q₁).eq_neg_of_ne
      (Part.isSignVector_signOf q₂) haStar_ne, neg_neg]
  have hd2 : regionDist Part ℓ q₂ = N - 1 := by
    dsimp [regionDist] at hdist ⊢
    rw [show (reducedRows Part.H).filter (fun i ↦ Part.signOf ℓ i ≠ Part.signOf q₂ i) =
        ((reducedRows Part.H).filter (fun i ↦ Part.signOf q₁ i ≠ Part.signOf q₂ i)).erase aStar
        from Finset.ext fun b ↦ by
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨hb, hne⟩ ↦ ⟨fun h ↦ hne (h ▸ hℓ_q₂), hb,
        (hℓ_other b hb fun h ↦ hne (h ▸ hℓ_q₂)) ▸ hne⟩,
        fun ⟨hb_ne, hb, hne⟩ ↦ ⟨hb, (hℓ_other b hb hb_ne).symm ▸ hne⟩⟩,
      Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨haStar_red, haStar_ne⟩), hdist]
  exact ⟨ℓ, (regionDist_comm Part q₁ ℓ).trans hℓ_nbr, hd2, hsw.symm ▸ hℓ_q₂⟩

/-- **Lemma 1** (`lem.cont_induction`, L1005--1011): neighbor step when $d_r = N > 1$. -/
theorem lemma1_cont_induction (Part : OrderedConicPartition P R K) {q₁ q₂ : K ⊕ K} {N : ℕ}
    (hdist : regionDist Part q₁ q₂ = N) (hN : 1 < N) :
    ∃ ℓ : K ⊕ K, ℓ ≠ q₁ ∧ ℓ ≠ q₂ ∧ regionDist Part q₁ ℓ = 1 ∧
      regionDist Part ℓ q₂ = N - 1 ∧ regionDist Part q₁ ℓ + regionDist Part ℓ q₂ = N := by
  obtain ⟨ℓ, hd1, hd2, -⟩ := lemma1_step Part hdist (by omega)
  exact ⟨ℓ, by rintro rfl; simp at hd1, by rintro rfl; simp at hd2; omega, hd1, hd2, by omega⟩

/-- Neighbor-chain induction corollary of Lemma 1 (L1013--1015). -/
theorem exists_neighbor_chain (Part : OrderedConicPartition P R K) {q₁ q₂ : K ⊕ K} {N : ℕ}
    (hdist : regionDist Part q₁ q₂ = N) :
    ∃ seq : Fin (N + 1) → K ⊕ K, seq 0 = q₁ ∧ seq (Fin.last N) = q₂ ∧
      ∀ m : Fin N, regionDist Part (seq m.castSucc) (seq m.succ) = 1 ∧
        Part.signOf (seq m.castSucc) (switchedRow Part (seq m.castSucc) (seq m.succ)) =
          Part.signOf q₁ (switchedRow Part (seq m.castSucc) (seq m.succ)) ∧
        Part.signOf q₁ (switchedRow Part (seq m.castSucc) (seq m.succ)) ≠
          Part.signOf q₂ (switchedRow Part (seq m.castSucc) (seq m.succ)) := by
  induction N generalizing q₁ with
  | zero => exact ⟨fun _ ↦ q₁, rfl, (regionDist_eq_zero_iff Part).mp hdist, Fin.elim0⟩
  | succ N ih =>
    obtain ⟨ℓ, hd1, hd2, hℓ_q₂_s₀⟩ := lemma1_step Part hdist (Nat.succ_pos N)
    have hnbr := mem_neighborSet_iff.mpr ((regionDist_comm Part ℓ q₁).trans hd1)
    let s₀ := switchedRow Part q₁ ℓ; obtain ⟨seq', hseq'0, hseq'L, hstep'⟩ := ih hd2
    refine ⟨Fin.cons q₁ seq', rfl, by rw [← Fin.succ_last N, Fin.cons_succ, hseq'L],
      Fin.cases (by rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, hseq'0]
                    exact ⟨hd1, rfl, hℓ_q₂_s₀ ▸ signOf_switchedRow_ne hnbr⟩) fun m' ↦ ?_⟩
    rw [Fin.castSucc_succ, Fin.cons_succ, Fin.cons_succ]; obtain ⟨h1', h2', h3'⟩ := hstep' m'
    have hnbr' := mem_neighborSet_iff.mpr ((regionDist_comm _ _ _).trans h1')
    have hℓ_q₁ := signOf_eq_of_not_rowProportional hnbr fun hp ↦ by
      have heq : switchedRow Part (seq' m'.castSucc) (seq' m'.succ) = switchedRow Part q₁ ℓ :=
        eq_of_mem_reducedRows_of_rowProportional (switchedRow_mem_reducedRows hnbr')
          (switchedRow_mem_reducedRows hnbr) hp
      rw [heq] at h3'; exact h3' hℓ_q₂_s₀
    exact ⟨h1', h2'.trans hℓ_q₁, fun hq ↦ h3' (hℓ_q₁.trans hq)⟩
end Adjacency

namespace OrderedConicPartition
/-- **Lemma 2, Part 1** (`lem.basis`, L1027--1032): facet inequalities of $\mathcal{N}_q$ cut out
$\mathcal{W}_q$. -/
theorem cone_eq_neighborSet {P R K : Type*} [Fintype P] [DecidableEq P] [Fintype R] [Finite K]
    (Part : OrderedConicPartition P R K) (q : K ⊕ K) :
    Part.cone q = {r | ∀ j ∈ neighborSet Part q,
      0 ≤ Part.signOf q (switchedRow Part q j) * (Part.H *ᵥ r) (switchedRow Part q j)} := by
  classical cases nonempty_fintype K
  let _ : DecidablePred (· ∈ neighborSet Part q) := Classical.decPred _
  ext y₀; rw [Set.mem_ofPred_eq]
  refine ⟨fun hy j _ ↦ Part.mem_cone_iff.mp hy (switchedRow Part q j), fun hy₀ ↦ ?_⟩
  by_contra hy₀_not; obtain ⟨rq, hrq⟩ := Part.interior_cone_nonempty q
  have hrq_pos := Part.mem_interior_cone_iff.mp hrq
  obtain ⟨η, hη_pos, -, hy₁_compl⟩ :=
    exists_pos_add_smul_mem_open (Part.isClosed_cone q).isOpen_compl hy₀_not rq
  let U := (Part.cone q)ᶜ ∩ ⋂ j ∈ Finset.univ.filter (· ∈ neighborSet Part q),
    {y : R → ℝ | 0 < Part.signOf q (switchedRow Part q j) * (Part.H *ᵥ y) (switchedRow Part q j)}
  have hy₁U : y₀ + η • rq ∈ U := ⟨hy₁_compl, Set.mem_iInter₂.mpr fun j hj ↦ by
    let s := switchedRow Part q j; change 0 < Part.signOf q s * (Part.H *ᵥ (y₀ + η • rq)) s
    rw [show Part.signOf q s * (Part.H *ᵥ (y₀ + η • rq)) s =
        Part.signOf q s * (Part.H *ᵥ y₀) s + η * (Part.signOf q s * (Part.H *ᵥ rq) s) by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]; ring]
    exact add_pos_of_nonneg_of_pos (hy₀ j (Finset.mem_filter.mp hj).2)
      (mul_pos hη_pos (hrq_pos s))⟩
  obtain ⟨r₂, hr₂U, hcross⟩ := exists_first_crossing_neighbor Part q
    ((Part.isClosed_cone q).isOpen_compl.inter (isOpen_biInter_finset fun j _ ↦ isOpen_lt
      continuous_const (continuous_const.mul (cont_dot (Part.H (switchedRow Part q j)))))) ⟨_, hy₁U⟩
  obtain ⟨aStar, -, haStar_neg, ℓ, hℓ_nbr, hsw, -, -⟩ := hcross (by
    by_contra hno; push Not at hno; exact hr₂U.1 ((Part.cone_eq_reducedRows q).symm ▸ hno))
  exact lt_asymm haStar_neg (hsw ▸ Set.mem_iInter₂.mp hr₂U.2 ℓ
    (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hℓ_nbr⟩))

/-- **Lemma 2, Part 2** (`lem.basis`, L1027--1032): conic spanning by neighbor-switched rows. -/
theorem exists_conic_comb_switchedRow {P R K : Type*} [Fintype P] [DecidableEq P] [Fintype R]
    [Finite K] (Part : OrderedConicPartition P R K) (q : K ⊕ K) (i : P) :
    ∃ u : P → ℝ, (∀ p, 0 ≤ u p) ∧ vecSupport u ⊆ switchedRow Part q '' neighborSet Part q ∧
      Part.signOf q i • Part.H i = ∑ p : P, u p • (Part.signOf q p • Part.H p) := by
  classical cases nonempty_fintype K
  let _ : DecidablePred (· ∈ neighborSet Part q) := Classical.decPred _
  let Nbr := {j : K ⊕ K // j ∈ neighborSet Part q}; let _ : Fintype Nbr := Subtype.fintype _
  let f : Nbr → P := fun j ↦ switchedRow Part q j.1
  let A : Matrix Nbr R ℝ := Matrix.of fun j ↦ -(Part.signOf q (f j) • Part.H (f j))
  let c : R → ℝ := -(Part.signOf q i • Part.H i)
  obtain ⟨w, hw, hAw⟩ := (A.farkas_homogeneous c).mpr fun x hx ↦ by
    have hx_cone : x ∈ Part.cone q := (Part.cone_eq_neighborSet q).symm ▸ fun j hj ↦ by
      have hjx : (-(Part.signOf q (f ⟨j, hj⟩) • Part.H (f ⟨j, hj⟩))) ⬝ᵥ x ≤ 0 := hx ⟨j, hj⟩
      rw [neg_dotProduct, smul_dotProduct, smul_eq_mul] at hjx
      change 0 ≤ Part.signOf q (f ⟨j, hj⟩) * (Part.H (f ⟨j, hj⟩) ⬝ᵥ x); linarith
    have hix : 0 ≤ Part.signOf q i * (Part.H i ⬝ᵥ x) := Part.mem_cone_iff.mp hx_cone i
    change (-(Part.signOf q i • Part.H i)) ⬝ᵥ x ≤ 0
    rw [neg_dotProduct, smul_dotProduct, smul_eq_mul]; linarith
  let u : P → ℝ := fun p ↦ ∑ j ∈ Finset.univ.filter (fun j : Nbr ↦ f j = p), w j
  refine ⟨u, fun p ↦ Finset.sum_nonneg fun j _ ↦ hw j, fun p hp ↦ ?_, ?_⟩
  · rw [mem_vecSupport_iff] at hp; by_contra hnot
    exact hp (Finset.sum_eq_zero fun j hj ↦ absurd ⟨j.1, j.2, (Finset.mem_filter.mp hj).2⟩ hnot)
  · have hsum_w : Part.signOf q i • Part.H i =
        ∑ j : Nbr, w j • (Part.signOf q (f j) • Part.H (f j)) := by
      ext r; have hr := congrFun hAw r
      simp only [A, c, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_mul, Finset.sum_neg_distrib, neg_inj] at hr
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact hr ▸ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_w, ← Finset.sum_fiberwise_of_maps_to (g := f) (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]

/-- **Lemma 2, Part 3** (`lem.basis`, L1027--1032): conical independence of switched rows. -/
theorem not_mem_conicSpan_other_rows {P R K : Type*} [Fintype P] [DecidableEq P] [Fintype R]
    (Part : OrderedConicPartition P R K) {q j : K ⊕ K} (hj : j ∈ neighborSet Part q) :
    ¬ ∃ u : P → ℝ, (∀ i, 0 ≤ u i) ∧
      (∀ i, RowProportional Part.H i (switchedRow Part q j) → u i = 0) ∧
      Part.signOf q (switchedRow Part q j) • Part.H (switchedRow Part q j) =
        ∑ i : P, u i • (Part.signOf q i • Part.H i) := by
  rintro ⟨u, hu_nn, hu_zero, heq⟩; obtain ⟨r, hr⟩ := Part.interior_cone_nonempty j
  have hr_pos := Part.mem_interior_cone_iff.mp hr; let s : P := switchedRow Part q j
  have hlhs : (Part.signOf q s • Part.H s) ⬝ᵥ r < 0 := by
    rw [smul_dotProduct, smul_eq_mul]; have h3 := hr_pos s
    rw [signOf_switchedRow_eq_neg hj, neg_mul] at h3
    change Part.signOf q s * (Part.H *ᵥ r) s < 0; linarith
  have hrhs : 0 ≤ (∑ i : P, u i • (Part.signOf q i • Part.H i)) ⬝ᵥ r := by
    rw [sum_dotProduct]; refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    by_cases hprop : RowProportional Part.H i s
    · simp [hu_zero i hprop]
    · exact mul_nonneg (hu_nn i) ((signOf_eq_of_not_rowProportional hj hprop) ▸ hr_pos i).le
  rw [heq] at hlhs; linarith
end OrderedConicPartition

/-- **Lemma 2** (`lem.basis`, L1027--1032): conic basis theorem for $\mathcal{W}_q$. -/
theorem lemma2_conic_basis {P R K : Type*} [Fintype P] [DecidableEq P] [Fintype R] [Finite K]
    (Part : OrderedConicPartition P R K) (q : K ⊕ K) :
    (Part.cone q = {r | ∀ j ∈ neighborSet Part q,
      0 ≤ Part.signOf q (switchedRow Part q j) * (Part.H *ᵥ r) (switchedRow Part q j)}) ∧
    (∀ i : P, ∃ u : P → ℝ, (∀ p, 0 ≤ u p) ∧
      vecSupport u ⊆ switchedRow Part q '' neighborSet Part q ∧
      Part.signOf q i • Part.H i = ∑ p : P, u p • (Part.signOf q p • Part.H p)) ∧
    (∀ j ∈ neighborSet Part q, ¬ ∃ u : P → ℝ, (∀ i, 0 ≤ u i) ∧
      (∀ i, RowProportional Part.H i (switchedRow Part q j) → u i = 0) ∧
      Part.signOf q (switchedRow Part q j) • Part.H (switchedRow Part q j) =
        ∑ i : P, u i • (Part.signOf q i • Part.H i)) :=
  ⟨Part.cone_eq_neighborSet q, Part.exists_conic_comb_switchedRow q,
    fun _ hj ↦ Part.not_mem_conicSpan_other_rows hj⟩

/-! ## 4. Candidate PWLR Checking Predicates C1, ConePosDef, C3, C3Convex, and C4 -/

/-- Expansion of $\xi^T \Sigma H$ as a conic combination of signed rows of $H$. -/
lemma vecMul_signDiag_mul {P R : Type*} [Fintype P] [DecidableEq P] (ξ σ : P → ℝ)
    (H : Matrix P R ℝ) : ξ ᵥ* (signDiag σ * H) = ∑ i : P, ξ i • (σ i • H i) := by
  ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [signDiag_def]; simp [Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply]

/-- **Condition C1** (Nonnegativity, `Theorem \ref{th.checkcont}`, L425). -/
def SatisfiesC1 {P R K : Type*} [Fintype P] [Fintype R] (Part : OrderedConicPartition P R K)
    (C : Matrix K R ℝ) : Prop := by
  classical exact ∀ k : K, ∃ ξ : P → ℝ,
    IsSemipositive ξ ∧ C k = (ξ ᵥ* (signDiag (Part.signOf (Sum.inl k)) * Part.H))
lemma satisfiesC1_def {P R K : Type*} [Fintype P] [DecidableEq P] [Fintype R]
    (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ) :
    SatisfiesC1 Part C ↔ ∀ k : K, ∃ ξ : P → ℝ,
      IsSemipositive ξ ∧ C k = (ξ ᵥ* (signDiag (Part.signOf (Sum.inl k)) * Part.H)) := by
  dsimp [SatisfiesC1]; refine forall_congr' fun k ↦ exists_congr fun ξ ↦ and_congr_right fun _ ↦ ?_
  rw [@vecMul_signDiag_mul P R _ (Classical.decEq P), @vecMul_signDiag_mul P R _ _]
lemma satisfiesC1_iff_sum {P R K : Type*} [Fintype P] [Fintype R]
    (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ) :
    SatisfiesC1 Part C ↔ ∀ k : K, ∃ ξ : P → ℝ,
      IsSemipositive ξ ∧ C k = (∑ i : P, ξ i • (Part.signOf (Sum.inl k) i • Part.H i)) := by
  classical dsimp [SatisfiesC1]; let _ : DecidableEq P := Classical.decEq P
  exact forall_congr' fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    by rw [vecMul_signDiag_mul]

/-- Sharp cone-wise positive-definiteness condition for partition-based PWLR functions. -/
def SatisfiesConePosDef {S P R K : Type*} [Fintype R] (N : ReactionNetwork S R)
    (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ) : Prop :=
  ∀ (k : K) (r : R → ℝ), r ∈ Part.cone (Sum.inl k) → (C k ⬝ᵥ r = 0 ↔ N.stoichMatrix *ᵥ r = 0)
lemma satisfiesConePosDef_def {S P R K : Type*} [Fintype R] (N : ReactionNetwork S R)
    (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ) :
    SatisfiesConePosDef N Part C ↔ ∀ (k : K) (r : R → ℝ), r ∈ Part.cone (Sum.inl k) →
      (C k ⬝ᵥ r = 0 ↔ N.stoichMatrix *ᵥ r = 0) := Iff.rfl

/-- **Condition C3** (Continuity, `\eqref{e.continuety}`, L427). -/
def SatisfiesC3 {P R K : Type*} [Fintype P] [DecidableEq P] [Fintype R]
    (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ) : Prop :=
  ∀ q j : K ⊕ K, j ∈ neighborSet Part q →
    ∃ η : ℝ, fullCoeff C q - fullCoeff C j = η • Part.H (switchedRow Part q j)
lemma satisfiesC3_def {P R K : Type*} [Fintype P] [DecidableEq P] [Fintype R]
    (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ) :
    SatisfiesC3 Part C ↔ ∀ q j : K ⊕ K, j ∈ neighborSet Part q →
      ∃ η : ℝ, fullCoeff C q - fullCoeff C j = η • Part.H (switchedRow Part q j) := Iff.rfl

/-- Convexity condition in `Theorem \ref{th.checkcont}` (L438). -/
def SatisfiesC3Convex {P R K : Type*} [Fintype P] [DecidableEq P] [Fintype R]
    (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ) : Prop :=
  ∀ q j : K ⊕ K, j ∈ neighborSet Part q → ∃ η : ℝ,
    0 ≤ η * Part.signOf q (switchedRow Part q j) ∧
      fullCoeff C q - fullCoeff C j = η • Part.H (switchedRow Part q j)
lemma satisfiesC3Convex_def {P R K : Type*} [Fintype P] [DecidableEq P] [Fintype R]
    (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ) :
    SatisfiesC3Convex Part C ↔ ∀ q j : K ⊕ K, j ∈ neighborSet Part q → ∃ η : ℝ,
      0 ≤ η * Part.signOf q (switchedRow Part q j) ∧
        fullCoeff C q - fullCoeff C j = η • Part.H (switchedRow Part q j) := Iff.rfl
lemma SatisfiesC3Convex.satisfiesC3 {P R K : Type*} [Fintype P] [DecidableEq P] [Fintype R]
    {Part : OrderedConicPartition P R K} {C : Matrix K R ℝ} (h : SatisfiesC3Convex Part C) :
    SatisfiesC3 Part C := fun q j hj ↦ let ⟨η, _, heq⟩ := h q j hj; ⟨η, heq⟩

/-- **Condition C4** (Nonincreasingness, `\eqref{e.decreasing}`, L428--436). -/
def SatisfiesC4 {S P R K : Type*} [Fintype P] [DecidableEq P] [Fintype R] (N : ReactionNetwork S R)
    (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ) : Prop :=
  (∀ k : K, HasConsistentReactantSigns N (C k)) ∧
    ∀ (q : K ⊕ K) (i : S), i ∈ activeReactantSpecies N (fullCoeff C q) →
      ∃ lam : P → ℝ, (∀ p, 0 ≤ lam p) ∧ vecSupport lam ⊆ switchedRow Part q '' neighborSet Part q ∧
        (-commonReactantSign N (fullCoeff C q) i) • N.stoichMatrix i =
          ∑ p : P, lam p • (Part.signOf q p • Part.H p)
lemma satisfiesC4_def {S P R K : Type*} [Fintype P] [DecidableEq P] [Fintype R]
    (N : ReactionNetwork S R) (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ) :
    SatisfiesC4 N Part C ↔ (∀ k : K, HasConsistentReactantSigns N (C k)) ∧
      ∀ (q : K ⊕ K) (i : S), i ∈ activeReactantSpecies N (fullCoeff C q) →
        ∃ lam : P → ℝ, (∀ p, 0 ≤ lam p) ∧
          vecSupport lam ⊆ switchedRow Part q '' neighborSet Part q ∧
          (-commonReactantSign N (fullCoeff C q) i) • N.stoichMatrix i =
            ∑ p : P, lam p • (Part.signOf q p • Part.H p) := Iff.rfl

/-- Support-reduction equivalence in **C4(b)** via Lemma 2 (L435, L1026--1032). -/
theorem satisfiesC4_iff_unrestricted {S P R K : Type*} [Fintype P] [DecidableEq P] [Fintype R]
    [Finite K] (N : ReactionNetwork S R) (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ) :
    SatisfiesC4 N Part C ↔ (∀ k : K, HasConsistentReactantSigns N (C k)) ∧
      ∀ (q : K ⊕ K) (i : S), i ∈ activeReactantSpecies N (fullCoeff C q) →
        ∃ lam : P → ℝ, (∀ p, 0 ≤ lam p) ∧
          (-commonReactantSign N (fullCoeff C q) i) • N.stoichMatrix i =
            ∑ p : P, lam p • (Part.signOf q p • Part.H p) := by
  refine and_congr_right fun _ ↦ forall_congr' fun q ↦ forall_congr' fun i ↦ imp_congr_right fun _ ↦
    ⟨fun ⟨lam, hlam, _, heq⟩ ↦ ⟨lam, hlam, heq⟩, fun ⟨lam₀, hlam₀, heq⟩ ↦ ?_⟩
  choose u hu_nn hu_supp hu_eq using fun p : P ↦ Part.exists_conic_comb_switchedRow q p
  refine ⟨fun a ↦ ∑ p : P, lam₀ p * u p a, fun a ↦
    Finset.sum_nonneg fun p _ ↦ mul_nonneg (hlam₀ p) (hu_nn p a), fun a ha ↦ ?_, ?_⟩
  · rw [mem_vecSupport_iff] at ha; by_contra hnot
    exact ha (Finset.sum_eq_zero fun p _ ↦ by
      have hu0 : u p a = 0 := by by_contra hne; exact hnot (hu_supp p (mem_vecSupport_iff.mpr hne))
      simp [hu0])
  · rw [heq]
    calc ∑ p : P, lam₀ p • (Part.signOf q p • Part.H p)
        = ∑ p : P, lam₀ p • ∑ a : P, u p a • (Part.signOf q a • Part.H a) :=
            Finset.sum_congr rfl fun p _ ↦ by rw [hu_eq]
      _ = ∑ p : P, ∑ a : P, (lam₀ p * u p a) • (Part.signOf q a • Part.H a) :=
            Finset.sum_congr rfl fun p _ ↦ by
              rw [Finset.smul_sum]
              exact Finset.sum_congr rfl fun a _ ↦ smul_smul _ _ _
      _ = ∑ a : P, ∑ p : P, (lam₀ p * u p a) • (Part.signOf q a • Part.H a) := Finset.sum_comm
      _ = ∑ a : P, (∑ p : P, lam₀ p * u p a) • (Part.signOf q a • Part.H a) :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_smul.symm

end Papers.arxiv_1407_0662
