module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Deák, "Limits of Random Trees",
   arXiv:1401.2521 (v1), https://arxiv.org/abs/1401.2521, DOI:
   https://doi.org/10.1007/s10474-013-0321-0. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1401_2521.Asymptotics
public import Papers.arxiv_1401_2521.Defs
public import Papers.arxiv_1401_2521.ForestDefs
public import Papers.arxiv_1401_2521.FourthMomentPatterns

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Nat
import Papers.arxiv_1401_2521.ForestProb
import Papers.arxiv_1401_2521.Gluing

/-!
# Fourth Centered Moment and Subgraph Deviation Bound

Formalizes the disjoint `j`-fold labeled-tree family expectation, the pattern-uniform fourth
centered moment bound across overlap-component regimes, Lemma 5 (`\label{4th_moment_bound}`),
Theorem 3 / Remark 2 (`\label{labeled_tree_deviation}`, `main.tex:265–288`), and the Case IV
overlap counterexample (`main.tex:636`, Formalization Note 6) in Section 4 of Attila Deák, *Limits
of Random Trees* (`arXiv:1401.2521v1`, Acta Math. Hungar. 141 (2013), 185–201).

## Main declarations

- `Papers.«arxiv-1401.2521».card_familyVerts_of_disjoint`,
  `Papers.«arxiv-1401.2521».isValidFamilyGluing_of_disjoint`,
  `Papers.«arxiv-1401.2521».card_connectedComponent_familyGraph_of_disjoint`,
  `Papers.«arxiv-1401.2521».sum_familyRemDeg_of_disjoint`,
  `Papers.«arxiv-1401.2521».forestConst_familyGraph_of_disjoint`,
  `Papers.«arxiv-1401.2521».integral_prod_forestIndicator_of_disjoint`
- `Papers.«arxiv-1401.2521».exists_const_centeredForestIndicator_pattern_le`
- `Papers.«arxiv-1401.2521».fourth_moment_forestCount_le_eventually`,
  `Papers.«arxiv-1401.2521».fourth_moment_forestCount_le`,
  `Papers.«arxiv-1401.2521».fourth_moment_forestCount_isBigO`
- `Papers.«arxiv-1401.2521».labeled_tree_deviation`
- `Papers.«arxiv-1401.2521».caseIV_gluing_overlap_counterexample`
-/

public section

namespace Papers.arxiv_1401_2521

open MeasureTheory Filter Asymptotics

/-! ### 1. Disjoint `j`-Fold Tree Family Expectations -/

section DisjointFamily

private lemma card_connectedComponent_of_isTree {V : Type*} {F : SimpleGraph V} (hF : F.IsTree) :
    Nat.card F.ConnectedComponent = 1 :=
  let _ : Unique F.ConnectedComponent :=
    ⟨⟨F.connectedComponentMk hF.connected.nonempty.some⟩,
      fun C ↦ Quot.inductionOn C fun v ↦ Quot.sound (hF.connected v _)⟩
  Nat.card_unique

private lemma ncard_neighborSet_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : (G.neighborSet v).ncard = (H.neighborSet (e v)).ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine Nat.card_congr
    { toFun := fun w ↦ ⟨e w.1, e.map_rel_iff.mpr w.2⟩
      invFun := fun w ↦ ⟨e.symm w.1, e.map_rel_iff.mp (by
        have hw : H.Adj (e v) w.1 := w.2
        simpa only [e.apply_symm_apply] using hw)⟩
      left_inv := fun w ↦ Subtype.ext (e.symm_apply_apply w.1)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1) }

private def disjointCopiesGraph (j k : ℕ) (F : SimpleGraph (Fin k)) :
    SimpleGraph (Fin j × Fin k) where
  Adj x y := x.1 = y.1 ∧ F.Adj x.2 y.2
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun x ⟨_, h2⟩ ↦ F.loopless.irrefl x.2 h2⟩

private def disjointCopiesGraphSuccIso (j k : ℕ) (F : SimpleGraph (Fin k)) :
    disjointCopiesGraph (j + 1) k F ≃g (F ⊕g disjointCopiesGraph j k F) where
  toEquiv :=
    { toFun := fun ⟨a, i⟩ ↦ Fin.cases (Sum.inl i) (fun a' ↦ Sum.inr (a', i)) a
      invFun := Sum.elim (fun i ↦ (0, i)) (fun ⟨a', i⟩ ↦ (a'.succ, i))
      left_inv := fun ⟨a, i⟩ ↦ Fin.cases rfl (fun _ ↦ rfl) a
      right_inv := fun x ↦ by rcases x with i | ⟨a', i⟩ <;> rfl }
  map_rel_iff' := by
    rintro ⟨a₁, i₁⟩ ⟨a₂, i₂⟩
    refine Fin.cases ?_ (fun a₁' ↦ ?_) a₁ <;> refine Fin.cases ?_ (fun a₂' ↦ ?_) a₂
    · simp [disjointCopiesGraph]
    · simp [disjointCopiesGraph, (Fin.succ_ne_zero a₂').symm]
    · simp [disjointCopiesGraph, Fin.succ_ne_zero a₁']
    · simp [disjointCopiesGraph]

private lemma isAcyclic_disjointCopiesGraph (j : ℕ) {k : ℕ} {F : SimpleGraph (Fin k)}
    (hF : F.IsAcyclic) : (disjointCopiesGraph j k F).IsAcyclic := by
  induction j with
  | zero => exact fun x ↦ Fin.elim0 x.1
  | succ j ih =>
    exact (isAcyclic_sum_iff.mpr ⟨hF, ih⟩).embedding
      (disjointCopiesGraphSuccIso j k F).toEmbedding

private lemma card_connectedComponent_disjointCopiesGraph (j : ℕ) {k : ℕ}
    (F : SimpleGraph (Fin k)) :
    Nat.card (disjointCopiesGraph j k F).ConnectedComponent =
      j * Nat.card F.ConnectedComponent := by
  induction j with
  | zero =>
    let _ : IsEmpty (disjointCopiesGraph 0 k F).ConnectedComponent :=
      ⟨fun C ↦ Quot.inductionOn C fun p ↦ Fin.elim0 p.1⟩
    simp
  | succ j ih =>
    rw [Nat.card_congr ((disjointCopiesGraphSuccIso j k F).connectedComponentEquiv.trans
      (connectedComponentSumEquiv F (disjointCopiesGraph j k F))), Nat.card_sum, ih]
    ring

private lemma forestConst_disjointCopiesGraph (j : ℕ) {k : ℕ}
    (F : SimpleGraph (Fin k)) (r : Fin k → ℕ) :
    forestConst (disjointCopiesGraph j k F) (fun p ↦ r p.2) = (forestConst F r) ^ j := by
  induction j with
  | zero =>
    classical
    let _ : Fintype (disjointCopiesGraph 0 k F).ConnectedComponent := Fintype.ofFinite _
    let _ : IsEmpty (disjointCopiesGraph 0 k F).ConnectedComponent :=
      ⟨fun C ↦ Quot.inductionOn C fun p ↦ Fin.elim0 p.1⟩
    rw [forestConst_def]
    simp
  | succ j ih =>
    rw [forestConst_iso (disjointCopiesGraphSuccIso j k F) (r' := Sum.elim r (fun p ↦ r p.2))
      (fun ⟨a, i⟩ ↦ Fin.cases rfl (fun _ ↦ rfl) a),
      forestConst_disjointUnion, ih, pow_succ']

private lemma ncard_neighborSet_disjointCopiesGraph {j k : ℕ} (F : SimpleGraph (Fin k))
    (p : Fin j × Fin k) :
    ((disjointCopiesGraph j k F).neighborSet p).ncard = (F.neighborSet p.2).ncard := by
  have heq : (disjointCopiesGraph j k F).neighborSet p =
      (fun i ↦ (p.1, i)) '' F.neighborSet p.2 := by
    ext q
    simp only [SimpleGraph.mem_neighborSet, Set.mem_image, disjointCopiesGraph]
    exact ⟨fun ⟨hp, hadj⟩ ↦ ⟨q.2, hadj, Prod.ext hp rfl⟩,
      fun ⟨i, hi, hq⟩ ↦ hq ▸ ⟨rfl, hi⟩⟩
  rw [heq, Set.ncard_image_of_injective _ fun _ _ h ↦ (Prod.ext_iff.mp h).2]

private lemma pairwise_disjoint_inj {n k j : ℕ} {s : Fin j → Fin k ↪ Fin n}
    (hdisj : Pairwise fun a b ↦ Disjoint (Set.range (s a)) (Set.range (s b)))
    {a₁ a₂ : Fin j} {i₁ i₂ : Fin k} (h : s a₁ i₁ = s a₂ i₂) : a₁ = a₂ ∧ i₁ = i₂ := by
  by_cases ha : a₁ = a₂
  · subst ha; exact ⟨rfl, (s a₁).injective h⟩
  · exact absurd (h ▸ Set.mem_range_self i₂)
      (Set.disjoint_left.mp (hdisj ha) (Set.mem_range_self i₁))

private noncomputable def familyGraphDisjointIso {n k j : ℕ} (F : SimpleGraph (Fin k))
    (s : Fin j → Fin k ↪ Fin n)
    (hdisj : Pairwise fun a b ↦ Disjoint (Set.range (s a)) (Set.range (s b))) :
    disjointCopiesGraph j k F ≃g familyGraph F s :=
  let f (p : Fin j × Fin k) : Fin (familyVerts s).card := (exists_familyEmb_eq s p.1 p.2).choose
  have hf p : familyEmb s (f p) = s p.1 p.2 := (exists_familyEmb_eq s p.1 p.2).choose_spec
  { toEquiv := Equiv.ofBijective f
      ⟨fun p₁ p₂ h ↦ by
        have heq := pairwise_disjoint_inj hdisj
          ((hf p₁).symm.trans (congrArg (familyEmb s) h |>.trans (hf p₂)))
        exact Prod.ext heq.1 heq.2,
      fun u ↦ by
        obtain ⟨a, i, hi⟩ := mem_familyVerts.mp (familyEmb_mem s u)
        exact ⟨(a, i), (familyEmb s).injective ((hf (a, i)).trans hi)⟩⟩
    map_rel_iff' := fun {p₁ p₂} ↦ by
      change (familyGraph F s).Adj (f p₁) (f p₂) ↔ (disjointCopiesGraph j k F).Adj p₁ p₂
      rw [familyGraph_adj, hf p₁, hf p₂]
      constructor
      · rintro ⟨a, i, l, h₁, h₂, hil⟩
        obtain ⟨rfl, rfl⟩ := pairwise_disjoint_inj hdisj h₁
        obtain ⟨ha, rfl⟩ := pairwise_disjoint_inj hdisj h₂
        exact ⟨ha, hil⟩
      · rintro ⟨ha, hil⟩
        exact ⟨p₁.1, p₁.2, p₂.2, rfl, congrArg (fun a ↦ s a p₂.2) ha, hil⟩ }

private lemma familyEmb_familyGraphDisjointIso {n k j : ℕ} (F : SimpleGraph (Fin k))
    (s : Fin j → Fin k ↪ Fin n)
    (hdisj : Pairwise fun a b ↦ Disjoint (Set.range (s a)) (Set.range (s b)))
    (p : Fin j × Fin k) :
    familyEmb s (familyGraphDisjointIso F s hdisj p) = s p.1 p.2 :=
  (exists_familyEmb_eq s p.1 p.2).choose_spec

/-- Vertex count of the union of `j` pairwise disjoint embeddings `s : Fin j → Fin k ↪ Fin n`. -/
theorem card_familyVerts_of_disjoint {n k j : ℕ} {s : Fin j → Fin k ↪ Fin n}
    (hdisj : Pairwise fun a b ↦ Disjoint (Set.range (s a)) (Set.range (s b))) :
    (familyVerts s).card = j * k := by
  have h := Fintype.card_congr (familyGraphDisjointIso (⊥ : SimpleGraph (Fin k)) s hdisj).toEquiv
  simpa [Fintype.card_prod, Fintype.card_fin] using h.symm

private lemma familyTargetDeg_agree_of_disjoint {n k j : ℕ} (F : SimpleGraph (Fin k))
    (r : Fin k → ℕ) {s : Fin j → Fin k ↪ Fin n}
    (hdisj : Pairwise fun a b ↦ Disjoint (Set.range (s a)) (Set.range (s b)))
    {a₁ a₂ : Fin j} {i₁ i₂ : Fin k} (h : s a₁ i₁ = s a₂ i₂) :
    (F.neighborSet i₁).ncard + r i₁ = (F.neighborSet i₂).ncard + r i₂ := by
  obtain ⟨rfl, rfl⟩ := pairwise_disjoint_inj hdisj h
  rfl

private lemma familyRemDeg_disjointIso {n k j : ℕ} (F : SimpleGraph (Fin k)) (r : Fin k → ℕ)
    {s : Fin j → Fin k ↪ Fin n}
    (hdisj : Pairwise fun a b ↦ Disjoint (Set.range (s a)) (Set.range (s b)))
    (p : Fin j × Fin k) :
    familyRemDeg F r s (familyGraphDisjointIso F s hdisj p) = r p.2 := by
  let e := familyGraphDisjointIso F s hdisj
  rw [familyRemDeg_apply,
    familyTargetDeg_eq_of_agree (fun _ _ _ _ h ↦ familyTargetDeg_agree_of_disjoint F r hdisj h)
      (familyEmb_familyGraphDisjointIso F s hdisj p).symm,
    ← ncard_neighborSet_iso e p, ncard_neighborSet_disjointCopiesGraph]
  omega

/-- Pairwise disjoint embeddings always give a valid family gluing for any acyclic forest `F`. -/
theorem isValidFamilyGluing_of_disjoint {n k j : ℕ} {F : SimpleGraph (Fin k)} (hF : F.IsAcyclic)
    (r : Fin k → ℕ) {s : Fin j → Fin k ↪ Fin n}
    (hdisj : Pairwise fun a b ↦ Disjoint (Set.range (s a)) (Set.range (s b))) :
    IsValidFamilyGluing F r s := by
  let e := familyGraphDisjointIso F s hdisj
  have hagree : ∀ a₁ i₁ a₂ i₂, s a₁ i₁ = s a₂ i₂ →
      (F.neighborSet i₁).ncard + r i₁ = (F.neighborSet i₂).ncard + r i₂ :=
    fun _ _ _ _ h ↦ familyTargetDeg_agree_of_disjoint F r hdisj h
  rw [isValidFamilyGluing_def]
  refine ⟨(isAcyclic_disjointCopiesGraph j hF).embedding e.symm.toEmbedding, hagree, fun u ↦ ?_⟩
  obtain ⟨p, rfl⟩ := e.surjective u
  rw [← ncard_neighborSet_iso e p, ncard_neighborSet_disjointCopiesGraph,
    familyTargetDeg_eq_of_agree hagree (familyEmb_familyGraphDisjointIso F s hdisj p).symm]
  exact Nat.le_add_right _ _

/-- Connected component count of `familyGraph F s` for `j` pairwise disjoint copies of a tree `F`.
-/
theorem card_connectedComponent_familyGraph_of_disjoint {n k j : ℕ} {F : SimpleGraph (Fin k)}
    (hF : F.IsTree) {s : Fin j → Fin k ↪ Fin n}
    (hdisj : Pairwise fun a b ↦ Disjoint (Set.range (s a)) (Set.range (s b))) :
    Nat.card (familyGraph F s).ConnectedComponent = j := by
  rw [← Nat.card_congr (familyGraphDisjointIso F s hdisj).connectedComponentEquiv,
    card_connectedComponent_disjointCopiesGraph, card_connectedComponent_of_isTree hF, mul_one]

/-- Total remainder degree of `familyGraph F s` for `j` pairwise disjoint copies of `F`. -/
theorem sum_familyRemDeg_of_disjoint {n k j : ℕ} (F : SimpleGraph (Fin k)) (r : Fin k → ℕ)
    {s : Fin j → Fin k ↪ Fin n}
    (hdisj : Pairwise fun a b ↦ Disjoint (Set.range (s a)) (Set.range (s b))) :
    ∑ u, familyRemDeg F r s u = j * ∑ i, r i := by
  rw [← Fintype.sum_equiv (familyGraphDisjointIso F s hdisj).toEquiv
      (fun p ↦ r p.2) (familyRemDeg F r s)
      (fun p ↦ (familyRemDeg_disjointIso F r hdisj p).symm),
    Fintype.sum_prod_type]
  simp

/-- Multiplicativity of `forestConst` for `j` pairwise disjoint copies of `F`. -/
theorem forestConst_familyGraph_of_disjoint {n k j : ℕ} (F : SimpleGraph (Fin k))
    (r : Fin k → ℕ) {s : Fin j → Fin k ↪ Fin n}
    (hdisj : Pairwise fun a b ↦ Disjoint (Set.range (s a)) (Set.range (s b))) :
    forestConst (familyGraph F s) (familyRemDeg F r s) = (forestConst F r) ^ j := by
  rw [← forestConst_iso (familyGraphDisjointIso F s hdisj)
      (fun p ↦ (familyRemDeg_disjointIso F r hdisj p).symm),
    forestConst_disjointCopiesGraph]

private lemma integral_prod_forestIndicator {n k : ℕ} {ι : Type*} (hn : 2 ≤ n)
    (F : SimpleGraph (Fin k)) (r : Fin k → ℕ) (p : ι → Fin k ↪ Fin n) (S : Finset ι) :
    ∫ T, ∏ a ∈ S, forestIndicator F r (p a) T ∂(deakTreeMeasure n hn) =
      (deakTreeMeasure n hn).real
        {T : LabeledTree n | ∀ a ∈ S, HasLabeledForest F r (p a) T} := by
  classical
  have hind : ∀ T : LabeledTree n,
      (∏ a ∈ S, forestIndicator F r (p a) T) =
        {T : LabeledTree n | ∀ a ∈ S, HasLabeledForest F r (p a) T}.indicator (fun _ ↦ 1) T := by
    intro T
    by_cases hT : ∀ a ∈ S, HasLabeledForest F r (p a) T
    · rw [Finset.prod_eq_one (fun a ha ↦ forestIndicator_eq_one_iff.mpr (hT a ha)),
        Set.indicator_of_mem hT]
    · push Not at hT
      obtain ⟨a, ha, hna⟩ := hT
      rw [Finset.prod_eq_zero ha (forestIndicator_eq_zero_iff.mpr hna),
        Set.indicator_of_notMem (by simpa using ⟨a, ha, hna⟩)]
  rw [deakTreeMeasure_integral, deakTreeMeasure_real_apply_indicator]
  congr 1
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [hind T]
  simp [Set.indicator]

/-- Exact expectation of the product of `j` pairwise disjoint labeled-tree indicators under
`deakTreeMeasure n hn`. -/
theorem integral_prod_forestIndicator_of_disjoint {n k j : ℕ} (hn : 2 ≤ n)
    {F : SimpleGraph (Fin k)} (hF : F.IsTree) (r : Fin k → ℕ)
    {s : Fin j → Fin k ↪ Fin n}
    (hdisj : Pairwise fun a b ↦ Disjoint (Set.range (s a)) (Set.range (s b)))
    (hm : j * k < n) (hR : j * ∑ i, r i + j * k + 2 ≤ n + 2 * j) :
    ∫ T, ∏ a : Fin j, forestIndicator F r (s a) T ∂(deakTreeMeasure n hn) =
      (forestConst F r : ℝ) ^ j * forestBinomFactor n (j * k) j (j * ∑ i, r i) := by
  have hval := isValidFamilyGluing_of_disjoint hF.isAcyclic r hdisj
  have hv := card_familyVerts_of_disjoint hdisj
  have hc := card_connectedComponent_familyGraph_of_disjoint hF hdisj
  have hs := sum_familyRemDeg_of_disjoint F r hdisj
  have hH := forestConst_familyGraph_of_disjoint F r hdisj
  rw [integral_prod_forestIndicator hn F r s Finset.univ]
  have hset :
      {T : LabeledTree n |
        ∀ a ∈ (Finset.univ : Finset (Fin j)), HasLabeledForest F r (s a) T} =
      {T : LabeledTree n |
        HasLabeledForest (familyGraph F s) (familyRemDeg F r s) (familyEmb s) T} := by
    ext T
    simpa only [Set.mem_ofPred_eq, Finset.mem_univ, forall_true_left] using
      hasLabeledForest_forall_iff_of_isValidFamilyGluing hval T
  rw [hset, deakTreeMeasure_real_hasLabeledForest hn (by rwa [hv]) (familyGraph F s)
    ((isValidFamilyGluing_def F r s).mp hval).1 (familyRemDeg F r s) (familyEmb s)
    (by rw [hs, hc, hv]; exact hR), hH, hs, hc, hv, Nat.cast_pow, mul_comm]

end DisjointFamily

/-! ### 2. Pattern-Uniform Fourth Centered Moment Bound -/

section PatternBound

private lemma pos_of_isTree {k : ℕ} {F : SimpleGraph (Fin k)} (hF : F.IsTree) : 1 ≤ k :=
  Nat.pos_of_ne_zero fun h ↦ Fin.elim0 (h ▸ hF.connected.nonempty.some)

private lemma forestIndicator_eq_zero_of_sum_eq_zero {n k : ℕ} (hn : 2 ≤ n) (hk : k < n)
    {F : SimpleGraph (Fin k)} (hF : F.IsTree) {r : Fin k → ℕ} (hR : ∑ i, r i = 0)
    (s : Fin k ↪ Fin n) (T : LabeledTree n) :
    forestIndicator F r s T = 0 := by
  classical
  rw [forestIndicator_eq_zero_iff]
  intro hFT
  have hc : Nat.card F.ConnectedComponent = 1 := card_connectedComponent_of_isTree hF
  have hp : (deakTreeMeasure n hn).real {T' | HasLabeledForest F r s T'} = 0 := by
    rw [deakTreeMeasure_real_hasLabeledForest hn hk F hF.isAcyclic r s (by rw [hR, hc]; omega),
      forestConst_of_isTree hF r, hR, Nat.zero_mul, Nat.cast_zero, mul_zero]
  rw [deakTreeMeasure_real_apply] at hp
  have hsum0 :
      ∑ T' ∈ Finset.univ.filter (· ∈ {T' : LabeledTree n | HasLabeledForest F r s T'}),
        (deakTreeWeight T' : ℝ) = 0 :=
    (div_eq_zero_iff.mp hp).resolve_right (Nat.cast_ne_zero.mpr (deakTreeConst_pos hn).ne')
  have hpos : 0 < (deakTreeWeight T : ℝ) := Nat.cast_pos.mpr (deakTreeWeight_pos T)
  have hle :
      (deakTreeWeight T : ℝ) ≤
        ∑ T' ∈ Finset.univ.filter (· ∈ {T' : LabeledTree n | HasLabeledForest F r s T'}),
          (deakTreeWeight T' : ℝ) :=
    Finset.single_le_sum (fun T' _ ↦ Nat.cast_nonneg _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hFT⟩)
  linarith

private lemma centeredForestIndicator_eq_zero_of_sum_eq_zero {n k : ℕ} (hn : 2 ≤ n) (hk : k < n)
    {F : SimpleGraph (Fin k)} (hF : F.IsTree) {r : Fin k → ℕ} (hR : ∑ i, r i = 0)
    (s : Fin k ↪ Fin n) (T : LabeledTree n) :
    centeredForestIndicator hn F r s T = 0 := by
  rw [centeredForestIndicator_def]
  simp [forestIndicator_eq_zero_of_sum_eq_zero hn hk hF hR s]

private lemma card_familyVerts_univ {m k : ℕ} {ι : Type*} [Fintype ι] (p : ι → Fin k ↪ Fin m) :
    (familyVerts fun j : (Finset.univ : Finset ι) ↦ p j.1).card = (familyVerts p).card := by
  congr 1; ext v; simp

private lemma card_connectedComponent_induce_univ {ι : Type*} [Fintype ι] (G : SimpleGraph ι) :
    Nat.card (G.induce (Finset.univ : Finset ι)).ConnectedComponent =
      Nat.card G.ConnectedComponent :=
  Nat.card_congr (SimpleGraph.Iso.connectedComponentEquiv
    ⟨⟨fun x ↦ x.1, fun x ↦ ⟨x, Finset.mem_univ x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      fun {_ _} ↦ Iff.rfl⟩)

private lemma exists_const_family_mem_inter_le {m k : ℕ} {ι : Type*}
    {F : SimpleGraph (Fin k)} (hF : F.IsTree) (r : Fin k → ℕ) (p : ι → Fin k ↪ Fin m)
    (S : Finset ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ (n : ℕ) (hn : 2 ≤ n), N ≤ n → ∀ σ : Fin m ↪ Fin n,
      (deakTreeMeasure n hn).real {T | ∀ a ∈ S, HasLabeledForest F r ((p a).trans σ) T} ≤
        C * (n : ℝ) ^ ((Nat.card ((overlapGraph p).induce S).ConnectedComponent : ℤ) -
          ((familyVerts fun a : S ↦ p a.1).card : ℤ)) := by
  obtain ⟨C, hC, N, hN, hb⟩ := exists_const_family_inter_le F r (fun a : S ↦ p a.1)
  refine ⟨C, hC, N, hN, fun n hn hnN σ ↦ ?_⟩
  have hset : {T : LabeledTree n | ∀ a ∈ S, HasLabeledForest F r ((p a).trans σ) T} =
      {T : LabeledTree n | ∀ a : S, HasLabeledForest F r ((p a.1).trans σ) T} := by
    ext T; simp
  have hcc : Nat.card (familyGraph F fun a : S ↦ p a.1).ConnectedComponent ≤
      Nat.card ((overlapGraph p).induce S).ConnectedComponent := by
    rw [← overlapGraph_restrict p S]
    exact card_connectedComponent_familyGraph_le_overlapGraph hF (fun a : S ↦ p a.1)
  have hpow : (n : ℝ) ^ ((Nat.card (familyGraph F fun a : S ↦ p a.1).ConnectedComponent : ℤ) -
        ((familyVerts fun a : S ↦ p a.1).card : ℤ)) ≤
      (n : ℝ) ^ ((Nat.card ((overlapGraph p).induce S).ConnectedComponent : ℤ) -
        ((familyVerts fun a : S ↦ p a.1).card : ℤ)) :=
    zpow_le_zpow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) (by omega)
  rw [hset]
  exact (hb n hn hnN σ).trans (mul_le_mul_of_nonneg_left hpow hC)

private lemma exists_const_prod_mean_le {m k : ℕ} {F : SimpleGraph (Fin k)} (hF : F.IsTree)
    (r : Fin k → ℕ) (q : Fin 4 → Fin k ↪ Fin m) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∃ N₁ : ℕ, 2 ≤ N₁ ∧ ∀ (n : ℕ) (hn : 2 ≤ n), N₁ ≤ n →
      ∀ (σ : Fin m ↪ Fin n) (D : Finset (Fin 4)),
        ∏ d ∈ D, |-(∫ T, forestIndicator F r ((q d).trans σ) T ∂(deakTreeMeasure n hn))| ≤
          C₁ ^ D.card * (n : ℝ) ^ ((D.card : ℤ) * ((1 : ℤ) - (k : ℤ))) := by
  obtain ⟨C₁, hC₁, N₁, hN₁, hb₁⟩ := exists_const_hasLabeledForest_le F hF.isAcyclic r
  have hcF : Nat.card F.ConnectedComponent = 1 := card_connectedComponent_of_isTree hF
  refine ⟨C₁, hC₁, N₁, hN₁, fun n hn hnN σ D ↦ ?_⟩
  have hterm : ∀ d ∈ D,
      |-(∫ T, forestIndicator F r ((q d).trans σ) T ∂(deakTreeMeasure n hn))| ≤
        C₁ * (n : ℝ) ^ ((1 : ℤ) - (k : ℤ)) := by
    intro d _
    rw [abs_neg, integral_forestIndicator hn F r ((q d).trans σ),
      abs_of_nonneg measureReal_nonneg]
    simpa only [hcF, Nat.cast_one] using hb₁ n hn hnN ((q d).trans σ)
  calc ∏ d ∈ D, |-(∫ T, forestIndicator F r ((q d).trans σ) T ∂(deakTreeMeasure n hn))|
      ≤ ∏ _d ∈ D, (C₁ * (n : ℝ) ^ ((1 : ℤ) - (k : ℤ))) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) hterm
    _ = (C₁ * (n : ℝ) ^ ((1 : ℤ) - (k : ℤ))) ^ D.card := by rw [Finset.prod_const]
    _ = C₁ ^ D.card * (n : ℝ) ^ ((D.card : ℤ) * ((1 : ℤ) - (k : ℤ))) := by
        rw [mul_pow, ← zpow_natCast ((n : ℝ) ^ ((1 : ℤ) - (k : ℤ))), ← zpow_mul,
          mul_comm ((1 : ℤ) - (k : ℤ))]

private lemma exists_isolated_of_card_cc_eq_three {m k : ℕ} (q : Fin 4 → Fin k ↪ Fin m)
    (hc3 : Nat.card (overlapGraph q).ConnectedComponent = 3) :
    ∃ a₀ : Fin 4, ∀ b : Fin 4, b ≠ a₀ → Disjoint (Set.range (q a₀)) (Set.range (q b)) := by
  classical
  let G := overlapGraph q
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let fiber (C : G.ConnectedComponent) : Finset (Fin 4) :=
    Finset.univ.filter fun a ↦ G.connectedComponentMk a = C
  have hne : ∀ C : G.ConnectedComponent, (fiber C).Nonempty := fun C ↦ by
    obtain ⟨a, rfl⟩ := Quot.exists_rep C
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩⟩
  have hex : ∃ C : G.ConnectedComponent, (fiber C).card ≤ 1 := by
    by_contra! hge
    have hsum : ∑ C : G.ConnectedComponent, (fiber C).card = 4 := by
      have h := Finset.sum_fiberwise (Finset.univ : Finset (Fin 4)) G.connectedComponentMk
        (fun _ ↦ 1)
      simpa [fiber] using h
    have h6 : 6 ≤ ∑ C : G.ConnectedComponent, (fiber C).card := by
      calc 6 = ∑ _C : G.ConnectedComponent, 2 := by
            rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hc3, smul_eq_mul]
        _ ≤ ∑ C : G.ConnectedComponent, (fiber C).card := Finset.sum_le_sum fun C _ ↦ hge C
    omega
  obtain ⟨C₀, hC₀⟩ := hex
  obtain ⟨a₀, ha₀⟩ := hne C₀
  refine ⟨a₀, fun b hba ↦ ?_⟩
  by_contra hndisj
  have hadj : G.Adj a₀ b := (overlapGraph_adj q a₀ b).mpr ⟨hba.symm, hndisj⟩
  have hb : b ∈ fiber C₀ := Finset.mem_filter.mpr
    ⟨Finset.mem_univ b, (Quot.sound hadj.symm.reachable).trans (Finset.mem_filter.mp ha₀).2⟩
  have hpair : ({a₀, b} : Finset (Fin 4)) ⊆ fiber C₀ := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha₀
    · rw [Finset.mem_singleton.mp hx]; exact hb
  have h2 : 2 ≤ (fiber C₀).card := by
    simpa [Finset.card_pair hba.symm] using Finset.card_le_card hpair
  omega

private lemma card_familyVerts_singleton {m k : ℕ} {ι : Type*} (p : ι → Fin k ↪ Fin m) (a₀ : ι) :
    (familyVerts fun x : ({a₀} : Finset ι) ↦ p x.1).card = k := by
  have heq : (familyVerts fun x : ({a₀} : Finset ι) ↦ p x.1) = Finset.univ.image (p a₀) := by
    ext v; simp
  rw [heq, Finset.card_image_of_injective _ (p a₀).injective, Finset.card_univ, Fintype.card_fin]

private lemma card_connectedComponent_familyGraph_singleton {m k : ℕ} {ι : Type*}
    {F : SimpleGraph (Fin k)} (hF : F.IsTree) (p : ι → Fin k ↪ Fin m) (a₀ : ι) :
    Nat.card (familyGraph F fun x : ({a₀} : Finset ι) ↦ p x.1).ConnectedComponent = 1 := by
  have hk : 1 ≤ k := pos_of_isTree hF
  have hle := card_connectedComponent_familyGraph_le_overlapGraph hF
    (fun x : ({a₀} : Finset ι) ↦ p x.1)
  let _ : Unique (overlapGraph fun x : ({a₀} : Finset ι) ↦ p x.1).ConnectedComponent :=
    ⟨⟨(overlapGraph fun x : ({a₀} : Finset ι) ↦ p x.1).connectedComponentMk
        ⟨a₀, Finset.mem_singleton_self a₀⟩⟩,
      fun C ↦ Quot.inductionOn C fun ⟨x, hx⟩ ↦
        congrArg _ (Subtype.ext (Finset.mem_singleton.mp hx))⟩
  have h1 : Nat.card (overlapGraph fun x : ({a₀} : Finset ι) ↦ p x.1).ConnectedComponent = 1 :=
    Nat.card_unique
  rw [h1] at hle
  let _ : Finite (familyGraph F fun x : ({a₀} : Finset ι) ↦ p x.1).ConnectedComponent :=
    Finite.of_surjective _ Quot.mk_surjective
  have hv : 0 < (familyVerts fun x : ({a₀} : Finset ι) ↦ p x.1).card := by
    rw [card_familyVerts_singleton]; exact hk
  let _ : Nonempty (familyGraph F fun x : ({a₀} : Finset ι) ↦ p x.1).ConnectedComponent :=
    ⟨(familyGraph F fun x : ({a₀} : Finset ι) ↦ p x.1).connectedComponentMk ⟨0, hv⟩⟩
  have hpos : 1 ≤ Nat.card (familyGraph F fun x : ({a₀} : Finset ι) ↦ p x.1).ConnectedComponent :=
    Nat.card_pos
  omega

private lemma prod_sub_expand {ι : Type*} [DecidableEq ι] (J : Finset ι) (f g : ι → ℝ) :
    ∏ a ∈ J, (f a - g a) =
      ∑ S ∈ J.powerset, (∏ a ∈ S, f a) * ∏ d ∈ J \ S, (-g d) := by
  simpa only [sub_eq_add_neg] using Finset.prod_add f (fun d ↦ -g d) J

private lemma prod_centeredForestIndicator_expand {n m k : ℕ} (hn : 2 ≤ n)
    (F : SimpleGraph (Fin k)) (r : Fin k → ℕ) (q : Fin 4 → Fin k ↪ Fin m)
    (σ : Fin m ↪ Fin n) (T : LabeledTree n) :
    ∏ a : Fin 4, centeredForestIndicator hn F r ((q a).trans σ) T =
      ∑ S : Finset (Fin 4),
        (∏ a ∈ S, forestIndicator F r ((q a).trans σ) T) *
          ∏ d ∈ Sᶜ,
            (-(∫ T', forestIndicator F r ((q d).trans σ) T' ∂(deakTreeMeasure n hn))) := by
  simp only [centeredForestIndicator_def]
  rw [prod_sub_expand Finset.univ, ← Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.compl_eq_univ_sdiff]

private lemma pattern_le_of_cc_le_two {m k : ℕ} {F : SimpleGraph (Fin k)} (hF : F.IsTree)
    (r : Fin k → ℕ) (q : Fin 4 → Fin k ↪ Fin m)
    (_hc2 : Nat.card (overlapGraph q).ConnectedComponent ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ (n : ℕ) (hn : 2 ≤ n), N ≤ n → ∀ σ : Fin m ↪ Fin n,
      |∫ T, ∏ a : Fin 4, centeredForestIndicator hn F r ((q a).trans σ) T
          ∂(deakTreeMeasure n hn)| ≤
        C * (n : ℝ) ^ ((2 : ℤ) - ((familyVerts q).card : ℤ)) := by
  classical
  choose CS hCS NS hNS hbS using fun S : Finset (Fin 4) ↦
    exists_const_family_mem_inter_le hF r q S
  obtain ⟨C₁, hC₁, N₁, hN₁, hb₁⟩ := exists_const_prod_mean_le hF r q
  let N : ℕ := max N₁ (Finset.univ.sup NS)
  let C : ℝ := ∑ S : Finset (Fin 4), CS S * C₁ ^ (4 - S.card)
  refine ⟨C, Finset.sum_nonneg fun S _ ↦ mul_nonneg (hCS S) (pow_nonneg hC₁ _), N,
    le_trans hN₁ (le_max_left _ _), fun n hn hnN σ ↦ ?_⟩
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1le : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hint_eq :
      ∫ T, ∏ a : Fin 4, centeredForestIndicator hn F r ((q a).trans σ) T ∂(deakTreeMeasure n hn) =
        ∑ S : Finset (Fin 4),
          (deakTreeMeasure n hn).real {T | ∀ a ∈ S, HasLabeledForest F r ((q a).trans σ) T} *
            ∏ d ∈ Sᶜ,
              (-(∫ T', forestIndicator F r ((q d).trans σ) T' ∂(deakTreeMeasure n hn))) := by
    simp_rw [prod_centeredForestIndicator_expand hn F r q σ]
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [integral_mul_const, integral_prod_forestIndicator]
  rw [hint_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  have hNS_le : NS S ≤ n :=
    le_trans (Finset.le_sup (Finset.mem_univ S)) (le_trans (le_max_right _ _) hnN)
  have hN1_le : N₁ ≤ n := le_trans (le_max_left _ _) hnN
  have hterm1 := hbS S n hn hNS_le σ
  have hterm2 :
      |∏ d ∈ Sᶜ, (-(∫ T', forestIndicator F r ((q d).trans σ) T' ∂(deakTreeMeasure n hn)))| ≤
        C₁ ^ (4 - S.card) * (n : ℝ) ^ (((4 - S.card : ℕ) : ℤ) * ((1 : ℤ) - (k : ℤ))) := by
    rw [Finset.abs_prod]
    have hcard : Sᶜ.card = 4 - S.card := by rw [Finset.card_compl, Fintype.card_fin]
    simpa only [hcard] using hb₁ n hn hN1_le σ Sᶜ
  have hpot := card_familyVerts_sub_card_connectedComponent_le q (Finset.subset_univ S)
  rw [card_familyVerts_univ, card_connectedComponent_induce_univ, Finset.card_univ,
    Fintype.card_fin] at hpot
  have hexp_le :
      (Nat.card ((overlapGraph q).induce S).ConnectedComponent : ℤ) -
          ((familyVerts fun a : S ↦ q a.1).card : ℤ) +
          ((4 - S.card : ℕ) : ℤ) * ((1 : ℤ) - (k : ℤ)) ≤
        (2 : ℤ) - ((familyVerts q).card : ℤ) := by
    have h1k : ((4 - S.card : ℕ) : ℤ) * ((1 : ℤ) - (k : ℤ)) =
        -(((4 - S.card : ℕ) : ℤ) * ((k : ℤ) - 1)) := by ring
    omega
  rw [abs_mul, abs_of_nonneg measureReal_nonneg]
  calc (deakTreeMeasure n hn).real {T | ∀ a ∈ S, HasLabeledForest F r ((q a).trans σ) T} *
          |∏ d ∈ Sᶜ, (-(∫ T', forestIndicator F r ((q d).trans σ) T' ∂(deakTreeMeasure n hn)))|
      ≤ (CS S * (n : ℝ) ^ ((Nat.card ((overlapGraph q).induce S).ConnectedComponent : ℤ) -
            ((familyVerts fun a : S ↦ q a.1).card : ℤ))) *
          (C₁ ^ (4 - S.card) * (n : ℝ) ^ (((4 - S.card : ℕ) : ℤ) * ((1 : ℤ) - (k : ℤ)))) :=
        mul_le_mul hterm1 hterm2 (abs_nonneg _) (mul_nonneg (hCS S) (zpow_pos hnpos _).le)
    _ = CS S * C₁ ^ (4 - S.card) *
          (n : ℝ) ^ ((Nat.card ((overlapGraph q).induce S).ConnectedComponent : ℤ) -
            ((familyVerts fun a : S ↦ q a.1).card : ℤ) +
            ((4 - S.card : ℕ) : ℤ) * ((1 : ℤ) - (k : ℤ))) := by
        rw [mul_mul_mul_comm, ← zpow_add₀ hnpos.ne']
    _ ≤ CS S * C₁ ^ (4 - S.card) * (n : ℝ) ^ ((2 : ℤ) - ((familyVerts q).card : ℤ)) :=
        mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ h1le hexp_le)
          (mul_nonneg (hCS S) (pow_nonneg hC₁ _))

private lemma pattern_le_of_cc_eq_three {m k : ℕ} {F : SimpleGraph (Fin k)} (hF : F.IsTree)
    (r : Fin k → ℕ) (q : Fin 4 → Fin k ↪ Fin m)
    (hc3 : Nat.card (overlapGraph q).ConnectedComponent = 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ (n : ℕ) (hn : 2 ≤ n), N ≤ n → ∀ σ : Fin m ↪ Fin n,
      |∫ T, ∏ a : Fin 4, centeredForestIndicator hn F r ((q a).trans σ) T
          ∂(deakTreeMeasure n hn)| ≤
        C * (n : ℝ) ^ ((2 : ℤ) - ((familyVerts q).card : ℤ)) := by
  classical
  obtain ⟨a₀, ha₀⟩ := exists_isolated_of_card_cc_eq_three q hc3
  let J₂ : Finset (Fin 4) := Finset.univ.erase a₀
  have hcov_all : ∀ S : Finset (Fin 4),
      ∃ C_cov : ℝ, 0 ≤ C_cov ∧ ∃ N_cov : ℕ, 2 ≤ N_cov ∧
        ∀ (n : ℕ) (hn : 2 ≤ n), N_cov ≤ n → ∀ σ : Fin m ↪ Fin n,
          S ⊆ J₂ →
          |(deakTreeMeasure n hn).real
                ({T | ∀ a ∈ ({a₀} : Finset (Fin 4)), HasLabeledForest F r ((q a).trans σ) T} ∩
                  {T | ∀ b ∈ S, HasLabeledForest F r ((q b).trans σ) T}) -
              (deakTreeMeasure n hn).real
                {T | ∀ a ∈ ({a₀} : Finset (Fin 4)), HasLabeledForest F r ((q a).trans σ) T} *
              (deakTreeMeasure n hn).real
                {T | ∀ b ∈ S, HasLabeledForest F r ((q b).trans σ) T}| ≤
            C_cov * (deakTreeMeasure n hn).real
                {T | ∀ b ∈ S, HasLabeledForest F r ((q b).trans σ) T} *
              (n : ℝ) ^ (-(k : ℤ)) := by
    intro S
    by_cases hSJ : S ⊆ J₂
    · have hdisj : Disjoint (familyVerts fun a : ({a₀} : Finset (Fin 4)) ↦ q a.1)
          (familyVerts fun b : S ↦ q b.1) := by
        rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        obtain ⟨⟨a, ha⟩, i, hi⟩ := mem_familyVerts.mp hv₁
        obtain ⟨⟨b, hb⟩, j, hj⟩ := mem_familyVerts.mp hv₂
        have hba : b ≠ a₀ := (Finset.mem_erase.mp (hSJ hb)).1
        rcases Finset.mem_singleton.mp ha with rfl
        exact Set.disjoint_left.mp (ha₀ b hba) ⟨i, hi⟩ ⟨j, hj⟩
      obtain ⟨C, hC, N, hN, hb⟩ := exists_const_family_disjoint_cov_le F r q {a₀} S hdisj
      have hv1 := card_familyVerts_singleton q a₀
      have hc1 := card_connectedComponent_familyGraph_singleton hF q a₀
      refine ⟨C, hC, N, hN, fun n hn hnN σ _ ↦ ?_⟩
      have h := hb n hn hnN σ
      have hexp :
          (Nat.card (familyGraph F fun x : ({a₀} : Finset (Fin 4)) ↦ q x.1).ConnectedComponent :
              ℤ) - ((familyVerts fun x : ({a₀} : Finset (Fin 4)) ↦ q x.1).card : ℤ) - 1 =
            -(k : ℤ) := by
        rw [hc1, hv1, Nat.cast_one]; ring
      rw [hexp] at h
      exact h
    · exact ⟨0, le_rfl, 2, le_rfl, fun _ _ _ _ h ↦ absurd h hSJ⟩
  choose Ccov hCcov Ncov hNcov hbcov using hcov_all
  choose CS hCS NS hNS hbS using fun S : Finset (Fin 4) ↦
    exists_const_family_mem_inter_le hF r q S
  obtain ⟨C₁, hC₁, N₁, hN₁, hb₁⟩ := exists_const_prod_mean_le hF r q
  let N : ℕ := max N₁ (max (J₂.powerset.sup Ncov) (J₂.powerset.sup NS))
  let C : ℝ := ∑ S ∈ J₂.powerset, Ccov S * CS S * C₁ ^ (3 - S.card)
  refine ⟨C, Finset.sum_nonneg fun S _ ↦
      mul_nonneg (mul_nonneg (hCcov S) (hCS S)) (pow_nonneg hC₁ _),
    N, le_trans hN₁ (le_max_left _ _), fun n hn hnN σ ↦ ?_⟩
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1le : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hJ2_card : J₂.card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ, Fintype.card_fin]
  have huniv : Finset.univ = insert a₀ J₂ := (Finset.insert_erase (Finset.mem_univ a₀)).symm
  have ha0_notMem : a₀ ∉ J₂ := Finset.notMem_erase a₀ _
  have hexp_eq : ∀ T : LabeledTree n,
      ∏ a : Fin 4, centeredForestIndicator hn F r ((q a).trans σ) T =
        ∑ S ∈ J₂.powerset,
          (centeredForestIndicator hn F r ((q a₀).trans σ) T *
              ∏ b ∈ S, forestIndicator F r ((q b).trans σ) T) *
            ∏ d ∈ J₂ \ S,
              (-(∫ T', forestIndicator F r ((q d).trans σ) T' ∂(deakTreeMeasure n hn))) := by
    intro T
    rw [huniv, Finset.prod_insert ha0_notMem]
    have hprodJ2 :
        ∏ b ∈ J₂, centeredForestIndicator hn F r ((q b).trans σ) T =
          ∑ S ∈ J₂.powerset,
            (∏ b ∈ S, forestIndicator F r ((q b).trans σ) T) *
              ∏ d ∈ J₂ \ S,
                (-(∫ T', forestIndicator F r ((q d).trans σ) T' ∂(deakTreeMeasure n hn))) := by
      simp only [centeredForestIndicator_def]
      exact prod_sub_expand J₂ _ _
    rw [hprodJ2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    ring
  have hcov_int : ∀ S ∈ J₂.powerset,
      ∫ T, centeredForestIndicator hn F r ((q a₀).trans σ) T *
          ∏ b ∈ S, forestIndicator F r ((q b).trans σ) T ∂(deakTreeMeasure n hn) =
        (deakTreeMeasure n hn).real
            ({T | ∀ a ∈ ({a₀} : Finset (Fin 4)), HasLabeledForest F r ((q a).trans σ) T} ∩
              {T | ∀ b ∈ S, HasLabeledForest F r ((q b).trans σ) T}) -
          (deakTreeMeasure n hn).real
              {T | ∀ a ∈ ({a₀} : Finset (Fin 4)), HasLabeledForest F r ((q a).trans σ) T} *
            (deakTreeMeasure n hn).real
              {T | ∀ b ∈ S, HasLabeledForest F r ((q b).trans σ) T} := by
    intro S hSmem
    have ha0S : a₀ ∉ S := fun h ↦ ha0_notMem (Finset.mem_powerset.mp hSmem h)
    have hsub : ∀ T : LabeledTree n,
        centeredForestIndicator hn F r ((q a₀).trans σ) T *
            ∏ b ∈ S, forestIndicator F r ((q b).trans σ) T =
          (∏ a ∈ insert a₀ S, forestIndicator F r ((q a).trans σ) T) -
            (∫ T', forestIndicator F r ((q a₀).trans σ) T' ∂(deakTreeMeasure n hn)) *
              ∏ b ∈ S, forestIndicator F r ((q b).trans σ) T := fun T ↦ by
      rw [centeredForestIndicator_def, sub_mul, Finset.prod_insert ha0S]
    simp_rw [hsub]
    rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
      integral_prod_forestIndicator, integral_prod_forestIndicator,
      integral_forestIndicator hn F r ((q a₀).trans σ)]
    have hset_inter :
        {T : LabeledTree n | ∀ a ∈ insert a₀ S, HasLabeledForest F r ((q a).trans σ) T} =
          {T : LabeledTree n |
              ∀ a ∈ ({a₀} : Finset (Fin 4)), HasLabeledForest F r ((q a).trans σ) T} ∩
            {T : LabeledTree n | ∀ b ∈ S, HasLabeledForest F r ((q b).trans σ) T} := by
      ext T; simp
    have hset_sing :
        {T : LabeledTree n | HasLabeledForest F r ((q a₀).trans σ) T} =
          {T : LabeledTree n |
            ∀ a ∈ ({a₀} : Finset (Fin 4)), HasLabeledForest F r ((q a).trans σ) T} := by
      ext T; simp
    rw [hset_inter, hset_sing]
  have hint_eq :
      ∫ T, ∏ a : Fin 4, centeredForestIndicator hn F r ((q a).trans σ) T ∂(deakTreeMeasure n hn) =
        ∑ S ∈ J₂.powerset,
          (∫ T, centeredForestIndicator hn F r ((q a₀).trans σ) T *
              ∏ b ∈ S, forestIndicator F r ((q b).trans σ) T ∂(deakTreeMeasure n hn)) *
            ∏ d ∈ J₂ \ S,
              (-(∫ T', forestIndicator F r ((q d).trans σ) T' ∂(deakTreeMeasure n hn))) := by
    simp_rw [hexp_eq]
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [integral_mul_const]
  rw [hint_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun S hSmem ↦ ?_
  have hSJ : S ⊆ J₂ := Finset.mem_powerset.mp hSmem
  have hS_le : S.card ≤ 3 := hJ2_card ▸ Finset.card_le_card hSJ
  have hNcov_le : Ncov S ≤ n :=
    le_trans (Finset.le_sup hSmem) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnN))
  have hNS_le : NS S ≤ n :=
    le_trans (Finset.le_sup hSmem) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnN))
  have hN1_le : N₁ ≤ n := le_trans (le_max_left _ _) hnN
  have hb_cov := hbcov S n hn hNcov_le σ hSJ
  rw [← hcov_int S hSmem] at hb_cov
  have hb_S := hbS S n hn hNS_le σ
  have hterm_cov :
      |∫ T, centeredForestIndicator hn F r ((q a₀).trans σ) T *
          ∏ b ∈ S, forestIndicator F r ((q b).trans σ) T ∂(deakTreeMeasure n hn)| ≤
        Ccov S * CS S *
          (n : ℝ) ^ (-(k : ℤ) + ((Nat.card ((overlapGraph q).induce S).ConnectedComponent : ℤ) -
            ((familyVerts fun b : S ↦ q b.1).card : ℤ))) := by
    calc |∫ T, centeredForestIndicator hn F r ((q a₀).trans σ) T *
            ∏ b ∈ S, forestIndicator F r ((q b).trans σ) T ∂(deakTreeMeasure n hn)|
        ≤ Ccov S *
              (deakTreeMeasure n hn).real {T | ∀ b ∈ S, HasLabeledForest F r ((q b).trans σ) T} *
            (n : ℝ) ^ (-(k : ℤ)) := hb_cov
      _ ≤ Ccov S *
              (CS S *
                (n : ℝ) ^ ((Nat.card ((overlapGraph q).induce S).ConnectedComponent : ℤ) -
                  ((familyVerts fun b : S ↦ q b.1).card : ℤ))) *
            (n : ℝ) ^ (-(k : ℤ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb_S (hCcov S))
            (zpow_pos hnpos _).le
      _ = Ccov S * CS S *
            (n : ℝ) ^ (-(k : ℤ) + ((Nat.card ((overlapGraph q).induce S).ConnectedComponent : ℤ) -
              ((familyVerts fun b : S ↦ q b.1).card : ℤ))) := by
          rw [← mul_assoc (Ccov S) (CS S) _, mul_assoc (Ccov S * CS S),
            ← zpow_add₀ hnpos.ne', add_comm (-(k : ℤ))]
  have hcard_diff : (J₂ \ S).card = 3 - S.card := by
    rw [Finset.card_sdiff_of_subset hSJ, hJ2_card]
  have hterm_mean :
      |∏ d ∈ J₂ \ S, (-(∫ T', forestIndicator F r ((q d).trans σ) T' ∂(deakTreeMeasure n hn)))| ≤
        C₁ ^ (3 - S.card) * (n : ℝ) ^ (((3 - S.card : ℕ) : ℤ) * ((1 : ℤ) - (k : ℤ))) := by
    rw [Finset.abs_prod]
    simpa only [hcard_diff] using hb₁ n hn hN1_le σ (J₂ \ S)
  have hpot := card_familyVerts_sub_card_connectedComponent_le q (Finset.subset_univ S)
  rw [card_familyVerts_univ, card_connectedComponent_induce_univ, Finset.card_univ,
    Fintype.card_fin, hc3] at hpot
  have hexp_le :
      -(k : ℤ) +
          ((Nat.card ((overlapGraph q).induce S).ConnectedComponent : ℤ) -
            ((familyVerts fun b : S ↦ q b.1).card : ℤ)) +
          ((3 - S.card : ℕ) : ℤ) * ((1 : ℤ) - (k : ℤ)) ≤
        (2 : ℤ) - ((familyVerts q).card : ℤ) := by
    have h4 : ((4 - S.card : ℕ) : ℤ) = ((3 - S.card : ℕ) : ℤ) + 1 := by omega
    have hmul : ((4 - S.card : ℕ) : ℤ) * ((k : ℤ) - 1) =
        -(((3 - S.card : ℕ) : ℤ) * ((1 : ℤ) - (k : ℤ))) + ((k : ℤ) - 1) := by
      rw [h4]; ring
    rw [hmul, show ((3 : ℕ) : ℤ) = 3 from rfl] at hpot
    linarith
  rw [abs_mul]
  calc |∫ T, centeredForestIndicator hn F r ((q a₀).trans σ) T *
          ∏ b ∈ S, forestIndicator F r ((q b).trans σ) T ∂(deakTreeMeasure n hn)| *
        |∏ d ∈ J₂ \ S, (-(∫ T', forestIndicator F r ((q d).trans σ) T' ∂(deakTreeMeasure n hn)))|
      ≤ (Ccov S * CS S *
            (n : ℝ) ^ (-(k : ℤ) +
              ((Nat.card ((overlapGraph q).induce S).ConnectedComponent : ℤ) -
                ((familyVerts fun b : S ↦ q b.1).card : ℤ)))) *
          (C₁ ^ (3 - S.card) * (n : ℝ) ^ (((3 - S.card : ℕ) : ℤ) * ((1 : ℤ) - (k : ℤ)))) :=
        mul_le_mul hterm_cov hterm_mean (abs_nonneg _)
          (mul_nonneg (mul_nonneg (hCcov S) (hCS S)) (zpow_pos hnpos _).le)
    _ = Ccov S * CS S * C₁ ^ (3 - S.card) *
          (n : ℝ) ^ (-(k : ℤ) +
            ((Nat.card ((overlapGraph q).induce S).ConnectedComponent : ℤ) -
              ((familyVerts fun b : S ↦ q b.1).card : ℤ)) +
            ((3 - S.card : ℕ) : ℤ) * ((1 : ℤ) - (k : ℤ))) := by
        rw [mul_mul_mul_comm, ← zpow_add₀ hnpos.ne']
    _ ≤ Ccov S * CS S * C₁ ^ (3 - S.card) * (n : ℝ) ^ ((2 : ℤ) - ((familyVerts q).card : ℤ)) :=
        mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ h1le hexp_le)
          (mul_nonneg (mul_nonneg (hCcov S) (hCS S)) (pow_nonneg hC₁ _))

private lemma pattern_le_of_cc_eq_four {m k : ℕ} {F : SimpleGraph (Fin k)} (hF : F.IsTree)
    (r : Fin k → ℕ) (hR : 1 ≤ ∑ i, r i) (q : Fin 4 → Fin k ↪ Fin m)
    (hc4 : Nat.card (overlapGraph q).ConnectedComponent = 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ (n : ℕ) (hn : 2 ≤ n), N ≤ n → ∀ σ : Fin m ↪ Fin n,
      |∫ T, ∏ a : Fin 4, centeredForestIndicator hn F r ((q a).trans σ) T
          ∂(deakTreeMeasure n hn)| ≤
        C * (n : ℝ) ^ ((2 : ℤ) - ((familyVerts q).card : ℤ)) := by
  classical
  have hk : 1 ≤ k := pos_of_isTree hF
  have hinj : Function.Injective (overlapGraph q).connectedComponentMk := by
    let _ : Fintype (overlapGraph q).ConnectedComponent := Fintype.ofFinite _
    exact (Fintype.bijective_iff_surjective_and_card (overlapGraph q).connectedComponentMk).mpr
      ⟨Quot.mk_surjective, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact hc4.symm⟩
      |>.1
  have hdisj_q : Pairwise fun a b ↦ Disjoint (Set.range (q a)) (Set.range (q b)) := by
    intro a b hne
    by_contra hndisj
    have hadj : (overlapGraph q).Adj a b := (overlapGraph_adj q a b).mpr ⟨hne, hndisj⟩
    exact hne (hinj (Quot.sound hadj.reachable))
  have hv4k : (familyVerts q).card = 4 * k := card_familyVerts_of_disjoint hdisj_q
  let R : ℕ := ∑ i, r i
  let H : ℝ := (forestConst F r : ℝ)
  let p : ℕ → ℕ → ℝ := fun j n ↦ H ^ j * forestBinomFactor n (j * k) j (j * R)
  have hRk : 2 ≤ R + k := by omega
  obtain ⟨C, hC⟩ := isBigO_iff.mp (forestBinomFactor_fourth_centered_isBigO hk hRk H)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hC
  refine ⟨max C 0, le_max_right _ _, max N₀ (4 * R + 4 * k + 2), by omega, fun n hn hnN σ ↦ ?_⟩
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge : 4 * R + 4 * k + 2 ≤ n := le_trans (le_max_right _ _) hnN
  have hdisj_σ : Pairwise fun a b ↦
      Disjoint (Set.range ((q a).trans σ)) (Set.range ((q b).trans σ)) := by
    intro a b hne
    rw [Set.disjoint_left]
    rintro _ ⟨i, hi⟩ ⟨j, hj⟩
    have hqeq : q a i = q b j := σ.injective (hi.trans hj.symm)
    exact Set.disjoint_left.mp (hdisj_q hne) ⟨i, rfl⟩ ⟨j, hqeq.symm⟩
  have hS_int : ∀ S : Finset (Fin 4),
      ∫ T, ∏ a ∈ S, forestIndicator F r ((q a).trans σ) T ∂(deakTreeMeasure n hn) =
        p S.card n := by
    intro S
    let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let sS : Fin S.card → Fin k ↪ Fin n := fun idx ↦ (q (eS idx).1).trans σ
    have hdisj_S : Pairwise fun i₁ i₂ ↦ Disjoint (Set.range (sS i₁)) (Set.range (sS i₂)) := by
      intro i₁ i₂ hne
      exact hdisj_σ fun heq ↦ hne (eS.injective (Subtype.ext heq))
    have hprod_eq : ∀ T : LabeledTree n,
        ∏ a ∈ S, forestIndicator F r ((q a).trans σ) T =
          ∏ idx : Fin S.card, forestIndicator F r (sS idx) T := fun T ↦ by
      rw [← Finset.prod_coe_sort S, ← Fintype.prod_equiv eS _ _ fun _ ↦ rfl]
    simp_rw [hprod_eq]
    have hScard : S.card ≤ 4 := by
      simpa [Fintype.card_fin] using Finset.card_le_univ S
    have hSk : S.card * k < n := by
      have : S.card * k ≤ 4 * k := Nat.mul_le_mul_right k hScard
      omega
    have hSR : S.card * R + S.card * k + 2 ≤ n + 2 * S.card := by
      have h1 : S.card * R ≤ 4 * R := Nat.mul_le_mul_right R hScard
      have h2 : S.card * k ≤ 4 * k := Nat.mul_le_mul_right k hScard
      omega
    exact integral_prod_forestIndicator_of_disjoint hn hF r hdisj_S hSk hSR
  have hmean : ∀ d : Fin 4,
      ∫ T', forestIndicator F r ((q d).trans σ) T' ∂(deakTreeMeasure n hn) = p 1 n := fun d ↦ by
    simpa only [Finset.prod_singleton, Finset.card_singleton] using hS_int {d}
  have hp0 : p 0 n = 1 := by
    simpa only [Finset.prod_empty, Finset.card_empty, integral_const, Measure.real_def,
      measure_univ, ENNReal.toReal_one, one_smul] using (hS_int ∅).symm
  have hint_eq :
      ∫ T, ∏ a : Fin 4, centeredForestIndicator hn F r ((q a).trans σ) T ∂(deakTreeMeasure n hn) =
        ∑ S : Finset (Fin 4), p S.card n * (-p 1 n) ^ (4 - S.card) := by
    simp_rw [prod_centeredForestIndicator_expand hn F r q σ]
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [integral_mul_const, hS_int S]
    congr 1
    have hcard : Sᶜ.card = 4 - S.card := by rw [Finset.card_compl, Fintype.card_fin]
    calc ∏ d ∈ Sᶜ, (-(∫ T', forestIndicator F r ((q d).trans σ) T' ∂(deakTreeMeasure n hn)))
        = ∏ _d ∈ Sᶜ, (-p 1 n) := Finset.prod_congr rfl fun d _ ↦ by rw [hmean d]
      _ = (-p 1 n) ^ (4 - S.card) := by rw [Finset.prod_const, hcard]
  have hcomb :
      ∑ S : Finset (Fin 4), p S.card n * (-p 1 n) ^ (4 - S.card) =
        p 4 n - 4 * p 3 n * p 1 n + 6 * p 2 n * (p 1 n) ^ 2 - 3 * (p 1 n) ^ 4 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range 5)
      (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)))]
    have hfib : ∀ j ∈ Finset.range 5,
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = j),
            p S.card n * (-p 1 n) ^ (4 - S.card) =
          (Nat.choose 4 j : ℝ) * (p j n * (-p 1 n) ^ (4 - j)) := by
      intro j _
      have hconst : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = j),
          p S.card n * (-p 1 n) ^ (4 - S.card) = p j n * (-p 1 n) ^ (4 - j) := fun S hS ↦ by
        rw [(Finset.mem_filter.mp hS).2]
      have hfilt : (Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = j)).card =
          Nat.choose 4 j := by
        have heq : Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = j) =
            (Finset.univ : Finset (Fin 4)).powersetCard j := by
          ext S; simp
        rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfilt, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hfib]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [Nat.choose]
    rw [hp0]
    ring
  rw [hint_eq, hcomb, hv4k]
  have hb := hN₀ n (le_trans (le_max_left _ _) hnN)
  simp only [Real.norm_eq_abs, abs_of_pos (zpow_pos hnpos _)] at hb
  calc |p 4 n - 4 * p 3 n * p 1 n + 6 * p 2 n * (p 1 n) ^ 2 - 3 * (p 1 n) ^ 4|
      ≤ C * (n : ℝ) ^ (2 - 4 * (k : ℤ)) := hb
    _ ≤ max C 0 * (n : ℝ) ^ ((2 : ℤ) - ((4 * k : ℕ) : ℤ)) := by
        have hexp : (2 - 4 * (k : ℤ)) = (2 : ℤ) - ((4 * k : ℕ) : ℤ) := by push_cast; ring
        rw [hexp]
        exact mul_le_mul_of_nonneg_right (le_max_left C 0) (zpow_pos hnpos _).le

/-- Pattern-uniform fourth centered moment bound: for any tree `F` on `Fin k`, remainder degrees
`r : Fin k → ℕ`, and 4-tuple pattern `q : Fin 4 → Fin k ↪ Fin m`, there exist `C ≥ 0` and
`N ≥ 2` uniform in `n ≥ N` and ambient embeddings `σ : Fin m ↪ Fin n` such that
`|E[∏ a, A_{(q a).trans σ}^F]| ≤ C * n^{2 - |V(q)|}`. -/
theorem exists_const_centeredForestIndicator_pattern_le {m k : ℕ}
    (F : SimpleGraph (Fin k)) (hF : F.IsTree) (r : Fin k → ℕ) (q : Fin 4 → Fin k ↪ Fin m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ (n : ℕ) (hn : 2 ≤ n), N ≤ n → ∀ σ : Fin m ↪ Fin n,
      |∫ T, ∏ a : Fin 4, centeredForestIndicator hn F r ((q a).trans σ) T
          ∂(deakTreeMeasure n hn)| ≤
        C * (n : ℝ) ^ ((2 : ℤ) - ((familyVerts q).card : ℤ)) := by
  by_cases hR0 : ∑ i, r i = 0
  · refine ⟨0, le_rfl, max k 2 + 1, by omega, fun n hn hnN σ ↦ ?_⟩
    have hzero : ∀ T : LabeledTree n,
        ∏ a : Fin 4, centeredForestIndicator hn F r ((q a).trans σ) T = 0 := fun T ↦ by
      rw [Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 4))
        (centeredForestIndicator_eq_zero_of_sum_eq_zero hn (by omega) hF hR0 ((q 0).trans σ) T)]
    simp_rw [hzero]
    rw [integral_zero, abs_zero, zero_mul]
  · have hR : 1 ≤ ∑ i, r i := Nat.pos_of_ne_zero hR0
    have hc_le : Nat.card (overlapGraph q).ConnectedComponent ≤ 4 := by
      simpa [Fintype.card_fin] using card_connectedComponent_le (overlapGraph q)
    by_cases hc2 : Nat.card (overlapGraph q).ConnectedComponent ≤ 2
    · exact pattern_le_of_cc_le_two hF r q hc2
    · by_cases hc3 : Nat.card (overlapGraph q).ConnectedComponent = 3
      · exact pattern_le_of_cc_eq_three hF r q hc3
      · have hc4 : Nat.card (overlapGraph q).ConnectedComponent = 4 := by omega
        exact pattern_le_of_cc_eq_four hF r hR q hc4

end PatternBound

/-! ### 3. Lemma 5 (`\label{4th_moment_bound}`) & Theorem 3 (`\label{labeled_tree_deviation}`) -/

section FourthMomentAndDeviation

private abbrev CanonicalPattern (k : ℕ) : Type :=
  Σ m : Fin (4 * k + 1), {q : Fin 4 → Fin k ↪ Fin m.1 // (familyVerts q).card = m.1}

private lemma familyEmb_apply {n k : ℕ} {ι : Type*} [Fintype ι] (s : ι → Fin k ↪ Fin n)
    (u : Fin (familyVerts s).card) :
    familyEmb s u = (familyVerts s).orderEmbOfFin rfl u :=
  DFunLike.congr_fun (familyEmb_def s) u

private noncomputable def canonicalMap {k n : ℕ} (s : Fin 4 → Fin k ↪ Fin n) :
    Σ p : CanonicalPattern k, (Fin p.1.1 ↪o Fin n) :=
  let m : ℕ := (familyVerts s).card
  let hm : m < 4 * k + 1 := Nat.lt_succ_of_le (by simpa using card_familyVerts_le s)
  let e : Fin m ↪o Fin n := (familyVerts s).orderEmbOfFin rfl
  let q : Fin 4 → Fin k ↪ Fin m := fun a ↦
    ⟨fun i ↦ (exists_familyEmb_eq s a i).choose, fun i₁ i₂ heq ↦ (s a).injective (by
      dsimp only at heq
      rw [← (exists_familyEmb_eq s a i₁).choose_spec,
        ← (exists_familyEmb_eq s a i₂).choose_spec, heq])⟩
  have htrans : ∀ a, (q a).trans e.toEmbedding = s a := fun a ↦ by
    refine DFunLike.ext _ _ fun i ↦ ?_
    change e (q a i) = s a i
    rw [← familyEmb_apply s]
    exact (exists_familyEmb_eq s a i).choose_spec
  have hcard : (familyVerts q).card = m := by
    have heq := card_familyVerts_trans q e.toEmbedding
    have hfun : (fun a ↦ (q a).trans e.toEmbedding) = s := funext htrans
    rw [hfun] at heq
    exact heq.symm
  ⟨⟨⟨m, hm⟩, ⟨q, hcard⟩⟩, e⟩

private noncomputable def recoverCanonical {k n : ℕ}
    (x : Σ p : CanonicalPattern k, (Fin p.1.1 ↪o Fin n)) : Fin 4 → Fin k ↪ Fin n :=
  fun a ↦ (x.1.2.1 a).trans x.2.toEmbedding

private lemma recoverCanonical_canonicalMap {k n : ℕ} (s : Fin 4 → Fin k ↪ Fin n) :
    recoverCanonical (canonicalMap s) = s := by
  funext a
  refine DFunLike.ext _ _ fun i ↦ ?_
  dsimp only [recoverCanonical, canonicalMap]
  change ((familyVerts s).orderEmbOfFin rfl) (exists_familyEmb_eq s a i).choose = s a i
  rw [← familyEmb_apply s]
  exact (exists_familyEmb_eq s a i).choose_spec

private lemma canonicalMap_injective {k n : ℕ} :
    Function.Injective (canonicalMap (k := k) (n := n)) :=
  Function.LeftInverse.injective recoverCanonical_canonicalMap

/-- **Lemma 5** (`\label{4th_moment_bound}`, asymptotic form): for any tree `F` on `Fin k` and
remainder degrees `r : Fin k → ℕ`, there exist `C ≥ 0` and `N ≥ 2` such that for all `n ≥ N`,
`E_n[(X_n^F - E_n[X_n^F])^4] ≤ C * n^2`. -/
theorem fourth_moment_forestCount_le_eventually {k : ℕ} (F : SimpleGraph (Fin k))
    (hF : F.IsTree) (r : Fin k → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ (n : ℕ) (hn : 2 ≤ n), N ≤ n →
      ∫ T, (forestCount F r T - ∫ T', forestCount F r T' ∂(deakTreeMeasure n hn)) ^ 4
        ∂(deakTreeMeasure n hn) ≤ C * (n : ℝ) ^ 2 := by
  classical
  have hb : ∀ p : CanonicalPattern k,
      ∃ C_p : ℝ, 0 ≤ C_p ∧ ∃ N_p : ℕ, 2 ≤ N_p ∧ ∀ (n : ℕ) (hn : 2 ≤ n), N_p ≤ n →
        ∀ σ : Fin p.1.1 ↪ Fin n,
          |∫ T, ∏ a : Fin 4, centeredForestIndicator hn F r ((p.2.1 a).trans σ) T
              ∂(deakTreeMeasure n hn)| ≤
            C_p * (n : ℝ) ^ ((2 : ℤ) - (p.1.1 : ℤ)) := fun p ↦ by
    simpa only [p.2.2] using exists_const_centeredForestIndicator_pattern_le F hF r p.2.1
  choose Cp hCp Np hNp hbp using hb
  let C : ℝ := ∑ p : CanonicalPattern k, Cp p
  let N : ℕ := max 2 (Finset.univ.sup Np)
  refine ⟨C, Finset.sum_nonneg fun p _ ↦ hCp p, N, le_max_left _ _, fun n hn hnN ↦ ?_⟩
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hexp : ∀ T : LabeledTree n,
      (forestCount F r T - ∫ T', forestCount F r T' ∂(deakTreeMeasure n hn)) ^ 4 =
        ∑ s : Fin 4 → Fin k ↪ Fin n, ∏ a : Fin 4, centeredForestIndicator hn F r (s a) T := by
    intro T
    rw [← sum_centeredForestIndicator hn F r T,
      show (4 : ℕ) = (Finset.univ : Finset (Fin 4)).card from
        (Finset.card_univ.trans (Fintype.card_fin 4)).symm,
      ← Finset.prod_const]
    exact Fintype.prod_sum fun (_ : Fin 4) (s : Fin k ↪ Fin n) ↦
      centeredForestIndicator hn F r s T
  have hint :
      ∫ T, (forestCount F r T - ∫ T', forestCount F r T' ∂(deakTreeMeasure n hn)) ^ 4
          ∂(deakTreeMeasure n hn) =
        ∑ s : Fin 4 → Fin k ↪ Fin n,
          ∫ T, ∏ a : Fin 4, centeredForestIndicator hn F r (s a) T ∂(deakTreeMeasure n hn) := by
    simp_rw [hexp]
    exact integral_finsetSum _ fun _ _ ↦ Integrable.of_finite
  let bound (p : CanonicalPattern k) : ℝ := Cp p * (n : ℝ) ^ ((2 : ℤ) - (p.1.1 : ℤ))
  have hbound_nn : ∀ p : CanonicalPattern k, 0 ≤ bound p := fun p ↦
    mul_nonneg (hCp p) (zpow_pos hnpos _).le
  have hsum_le :
      (∑ s : Fin 4 → Fin k ↪ Fin n,
          ∫ T, ∏ a : Fin 4, centeredForestIndicator hn F r (s a) T ∂(deakTreeMeasure n hn)) ≤
        ∑ s : Fin 4 → Fin k ↪ Fin n, bound (canonicalMap s).1 := by
    refine Finset.sum_le_sum fun s _ ↦ (le_abs_self _).trans ?_
    have hs_rec : ∀ a, ((canonicalMap s).1.2.1 a).trans (canonicalMap s).2.toEmbedding = s a :=
      fun a ↦ congrFun (recoverCanonical_canonicalMap s) a
    have hprod_eq : ∀ T : LabeledTree n,
        ∏ a : Fin 4, centeredForestIndicator hn F r (s a) T =
          ∏ a : Fin 4, centeredForestIndicator hn F r
            (((canonicalMap s).1.2.1 a).trans (canonicalMap s).2.toEmbedding) T := fun T ↦
      Finset.prod_congr rfl fun a _ ↦ by rw [hs_rec a]
    simp_rw [hprod_eq]
    have hN_le : Np (canonicalMap s).1 ≤ n :=
      le_trans (Finset.le_sup (Finset.mem_univ _)) (le_trans (le_max_right _ _) hnN)
    exact hbp (canonicalMap s).1 n hn hN_le (canonicalMap s).2.toEmbedding
  have himg_le :
      (∑ s : Fin 4 → Fin k ↪ Fin n, bound (canonicalMap s).1) ≤
        ∑ x : (Σ p : CanonicalPattern k, (Fin p.1.1 ↪o Fin n)), bound x.1 := by
    let f : (Σ p : CanonicalPattern k, (Fin p.1.1 ↪o Fin n)) → ℝ := fun x ↦ bound x.1
    change (∑ s ∈ Finset.univ, f (canonicalMap s)) ≤ ∑ x : _, f x
    rw [← Finset.sum_image (f := f) (fun s₁ _ s₂ _ h ↦ canonicalMap_injective h)]
    exact Finset.sum_le_univ_sum_of_nonneg (fun x ↦ hbound_nn x.1)
  have hcard_emb : ∀ m : ℕ, (Fintype.card (Fin m ↪o Fin n) : ℝ) ≤ (n : ℝ) ^ m := by
    intro m
    have hnat : Fintype.card (Fin m ↪o Fin n) ≤ Fintype.card (Fin m → Fin n) :=
      Fintype.card_le_of_injective (fun e : Fin m ↪o Fin n ↦ (e : Fin m → Fin n))
        DFunLike.coe_injective
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hnat
    exact_mod_cast hnat
  calc ∫ T, (forestCount F r T - ∫ T', forestCount F r T' ∂(deakTreeMeasure n hn)) ^ 4
          ∂(deakTreeMeasure n hn)
      = ∑ s : Fin 4 → Fin k ↪ Fin n,
          ∫ T, ∏ a : Fin 4, centeredForestIndicator hn F r (s a) T ∂(deakTreeMeasure n hn) := hint
    _ ≤ ∑ s : Fin 4 → Fin k ↪ Fin n, bound (canonicalMap s).1 := hsum_le
    _ ≤ ∑ x : (Σ p : CanonicalPattern k, (Fin p.1.1 ↪o Fin n)), bound x.1 := himg_le
    _ = ∑ p : CanonicalPattern k, (Fintype.card (Fin p.1.1 ↪o Fin n) : ℝ) * bound p := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        dsimp only
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ p : CanonicalPattern k, (n : ℝ) ^ p.1.1 * bound p :=
        Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right (hcard_emb p.1.1) (hbound_nn p)
    _ = ∑ p : CanonicalPattern k, Cp p * (n : ℝ) ^ 2 := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        dsimp only [bound]
        rw [mul_left_comm, ← zpow_natCast (n : ℝ) p.1.1, ← zpow_add₀ hnpos.ne',
          show (p.1.1 : ℤ) + ((2 : ℤ) - (p.1.1 : ℤ)) = 2 by ring, zpow_two, sq]
    _ = C * (n : ℝ) ^ 2 := by rw [← Finset.sum_mul]

/-- **Lemma 5** (`\label{4th_moment_bound}`, global form): for any tree `F` on `Fin k` and
remainder degrees `r : Fin k → ℕ`, there exists `C ≥ 0` such that for all `n ≥ 2`,
`E_n[(X_n^F - E_n[X_n^F])^4] ≤ C * n^2`. -/
theorem fourth_moment_forestCount_le {k : ℕ} (F : SimpleGraph (Fin k))
    (hF : F.IsTree) (r : Fin k → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (hn : 2 ≤ n),
      ∫ T, (forestCount F r T - ∫ T', forestCount F r T' ∂(deakTreeMeasure n hn)) ^ 4
        ∂(deakTreeMeasure n hn) ≤ C * (n : ℝ) ^ 2 := by
  obtain ⟨C₀, hC₀, N, hN, hbound⟩ := fourth_moment_forestCount_le_eventually F hF r
  let M (n : ℕ) : ℝ :=
    if hn : 2 ≤ n then
      (∫ T, (forestCount F r T - ∫ T', forestCount F r T' ∂(deakTreeMeasure n hn)) ^ 4
          ∂(deakTreeMeasure n hn)) / (n : ℝ) ^ 2
    else 0
  have hM_nn : ∀ n : ℕ, 0 ≤ M n := fun n ↦ by
    dsimp only [M]
    split_ifs with hn
    · exact div_nonneg (integral_nonneg fun T ↦ by positivity) (by positivity)
    · exact le_rfl
  let C : ℝ := C₀ + ∑ n ∈ Finset.Ico 2 N, M n
  refine ⟨C, add_nonneg hC₀ (Finset.sum_nonneg fun n _ ↦ hM_nn n), fun n hn ↦ ?_⟩
  by_cases hnN : N ≤ n
  · have hC_le : C₀ ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun m _ ↦ hM_nn m)
    exact (hbound n hn hnN).trans (mul_le_mul_of_nonneg_right hC_le (by positivity))
  · have hmem : n ∈ Finset.Ico 2 N := Finset.mem_Ico.mpr ⟨hn, by omega⟩
    have hnpos : (0 : ℝ) < (n : ℝ) ^ 2 := by
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      positivity
    have hMn_le : M n ≤ C :=
      (Finset.single_le_sum (fun m _ ↦ hM_nn m) hmem).trans (le_add_of_nonneg_left hC₀)
    have hMn_eq :
        ∫ T, (forestCount F r T - ∫ T', forestCount F r T' ∂(deakTreeMeasure n hn)) ^ 4
            ∂(deakTreeMeasure n hn) =
          M n * (n : ℝ) ^ 2 := by
      dsimp only [M]
      rw [dite_eq_left hn, div_mul_cancel₀ _ hnpos.ne']
    rw [hMn_eq]
    exact mul_le_mul_of_nonneg_right hMn_le hnpos.le

/-- **Lemma 5** (`\label{4th_moment_bound}`, `=O[atTop]` form): for any tree `F` on `Fin k` and
remainder degrees `r : Fin k → ℕ`, `E_n[(X_n^F - E_n[X_n^F])^4] = O(n^2)`. -/
theorem fourth_moment_forestCount_isBigO {k : ℕ} (F : SimpleGraph (Fin k))
    (hF : F.IsTree) (r : Fin k → ℕ) :
    (fun n : ℕ ↦ if hn : 2 ≤ n then
        ∫ T, (forestCount F r T - ∫ T', forestCount F r T' ∂(deakTreeMeasure n hn)) ^ 4
          ∂(deakTreeMeasure n hn)
      else 0) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2 := by
  obtain ⟨C, _, hbound⟩ := fourth_moment_forestCount_le F hF r
  refine isBigO_iff.mpr ⟨C, eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  rw [dite_eq_left hn, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg fun T ↦ by positivity), abs_of_nonneg (by positivity)]
  exact hbound n hn

/-- **Theorem 3** (`\label{labeled_tree_deviation}`) and **Remark 2** (`main.tex:280`): for any
tree `F` on `Fin k`, remainder degrees `r : Fin k → ℕ`, `n ≥ 2`, and `ε > 0`,
`Π_n(|X_n^F - E_n[X_n^F]| / n > ε) ≤ C / (n^2 * ε^4)`. -/
theorem labeled_tree_deviation {k : ℕ} (F : SimpleGraph (Fin k)) (hF : F.IsTree) (r : Fin k → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (hn : 2 ≤ n) (ε : ℝ), 0 < ε →
      (deakTreeMeasure n hn).real
          {T : LabeledTree n |
            |forestCount F r T - ∫ T', forestCount F r T' ∂(deakTreeMeasure n hn)| /
              (n : ℝ) > ε} ≤
        C / ((n : ℝ) ^ 2 * ε ^ 4) := by
  obtain ⟨C, hC, hbound⟩ := fourth_moment_forestCount_le F hF r
  refine ⟨C, hC, fun n hn ε hε ↦ ?_⟩
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let μ : ℝ := ∫ T', forestCount F r T' ∂(deakTreeMeasure n hn)
  let S : Set (LabeledTree n) := {T : LabeledTree n | |forestCount F r T - μ| / (n : ℝ) > ε}
  have hpoint : ∀ T : LabeledTree n,
      S.indicator (fun _ ↦ (n : ℝ) ^ 4 * ε ^ 4) T ≤ (forestCount F r T - μ) ^ 4 := by
    intro T
    by_cases hT : T ∈ S
    · rw [Set.indicator_of_mem hT]
      have hgt : ε * (n : ℝ) < |forestCount F r T - μ| :=
        (lt_div_iff₀ hnpos).mp (by simpa [S, gt_iff_lt] using hT)
      have h4 : (ε * (n : ℝ)) ^ 4 ≤ |forestCount F r T - μ| ^ 4 :=
        pow_le_pow_left₀ (by positivity) hgt.le 4
      have habs4 : |forestCount F r T - μ| ^ 4 = (forestCount F r T - μ) ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
      nlinarith [h4, habs4]
    · rw [Set.indicator_of_notMem hT]
      positivity
  have hint_ind :
      ∫ T, S.indicator (fun _ ↦ (n : ℝ) ^ 4 * ε ^ 4) T ∂(deakTreeMeasure n hn) =
        ((n : ℝ) ^ 4 * ε ^ 4) * (deakTreeMeasure n hn).real S := by
    rw [integral_indicator (MeasurableSet.of_discrete), setIntegral_const, smul_eq_mul, mul_comm]
  have hint_le :
      ((n : ℝ) ^ 4 * ε ^ 4) * (deakTreeMeasure n hn).real S ≤ C * (n : ℝ) ^ 2 := by
    rw [← hint_ind]
    exact (integral_mono Integrable.of_finite Integrable.of_finite hpoint).trans (hbound n hn)
  rw [le_div_iff₀ (by positivity : 0 < (n : ℝ) ^ 2 * ε ^ 4)]
  have hrew : (deakTreeMeasure n hn).real S * ((n : ℝ) ^ 2 * ε ^ 4) * (n : ℝ) ^ 2 =
      ((n : ℝ) ^ 4 * ε ^ 4) * (deakTreeMeasure n hn).real S := by ring
  have hmul : (deakTreeMeasure n hn).real S * ((n : ℝ) ^ 2 * ε ^ 4) * (n : ℝ) ^ 2 ≤
      C * (n : ℝ) ^ 2 := hrew ▸ hint_le
  exact le_of_mul_le_mul_right hmul (by positivity : 0 < (n : ℝ) ^ 2)

end FourthMomentAndDeviation

/-! ### 4. Case IV Overlap Counterexample (`main.tex:636`) -/

section CaseIVCounterexample

private def caseIVTree : SimpleGraph (Fin 3) where
  Adj a b := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)
  symm := ⟨by rintro a b h; fin_cases a <;> fin_cases b <;> simp_all⟩
  loopless := ⟨by intro a h; fin_cases a <;> simp at h⟩

private instance : DecidableRel caseIVTree.Adj := fun a b ↦
  inferInstanceAs (Decidable ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
    (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)))

private lemma caseIVTree_isTree : caseIVTree.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨SimpleGraph.Connected.mk fun a b ↦ ?_, ?_⟩
  · have hr (x : Fin 3) : caseIVTree.Reachable 1 x := by
      fin_cases x
      · exact SimpleGraph.Adj.reachable (by simp [caseIVTree])
      · exact .refl _
      · exact SimpleGraph.Adj.reachable (by simp [caseIVTree])
    exact (hr a).symm.trans (hr b)
  · have hed : caseIVTree.edgeSet = ({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 3))) := by
      ext e
      obtain ⟨⟨a, b⟩, rfl⟩ := Quot.exists_rep e
      fin_cases a <;> fin_cases b <;> simp [caseIVTree]
    rw [hed, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_fin,
      Finset.card_pair (by decide)]

private lemma caseIVTree_deg (i : Fin 3) :
    (caseIVTree.neighborSet i).ncard = if i = 1 then 2 else 1 := by
  fin_cases i
  · change (caseIVTree.neighborSet 0).ncard = _
    rw [show caseIVTree.neighborSet 0 = {1} by ext x; fin_cases x <;> simp [caseIVTree],
      Set.ncard_singleton]; rfl
  · change (caseIVTree.neighborSet 1).ncard = _
    rw [show caseIVTree.neighborSet 1 = {0, 2} by ext x; fin_cases x <;> simp [caseIVTree],
      Set.ncard_pair (by decide)]; rfl
  · change (caseIVTree.neighborSet 2).ncard = _
    rw [show caseIVTree.neighborSet 2 = {1} by ext x; fin_cases x <;> simp [caseIVTree],
      Set.ncard_singleton]; rfl

private def caseIVSubGraph : SimpleGraph (Fin 4) where
  Adj a b := (a = 1 ∧ b ≠ 1) ∨ (b = 1 ∧ a ≠ 1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h1 ↦ h1.2 h1.1) (fun h1 ↦ h1.2 h1.1)⟩

private instance : DecidableRel caseIVSubGraph.Adj := fun a b ↦
  inferInstanceAs (Decidable ((a = 1 ∧ b ≠ 1) ∨ (b = 1 ∧ a ≠ 1)))

private instance : DecidableRel (caseIVSubGraph ⊕g caseIVTree).Adj := fun x y ↦
  match x, y with
  | .inl a, .inl b => inferInstanceAs (Decidable (caseIVSubGraph.Adj a b))
  | .inr a, .inr b => inferInstanceAs (Decidable (caseIVTree.Adj a b))
  | .inl a, .inr b => isFalse (SimpleGraph.not_adj_sum_inl_inr a b)
  | .inr a, .inl b => isFalse fun h ↦ SimpleGraph.not_adj_sum_inl_inr b a h.symm

private lemma caseIVSubGraph_isTree : caseIVSubGraph.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨SimpleGraph.Connected.mk fun a b ↦ ?_, ?_⟩
  · have hr (x : Fin 4) : caseIVSubGraph.Reachable 1 x := by
      by_cases hx : x = 1
      · rw [hx]
      · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, hx⟩)
    exact (hr a).symm.trans (hr b)
  · have hed : caseIVSubGraph.edgeSet =
        ({s(1, 0), s(1, 2), s(1, 3)} : Finset (Sym2 (Fin 4))) := by
      ext e
      obtain ⟨⟨a, b⟩, rfl⟩ := Quot.exists_rep e
      fin_cases a <;> fin_cases b <;> simp [caseIVSubGraph]
    rw [hed, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_fin,
      Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]

private lemma caseIVSubGraph_deg (i : Fin 4) :
    (caseIVSubGraph.neighborSet i).ncard = if i = 1 then 3 else 1 := by
  by_cases hi : i = 1
  · subst hi; change (caseIVSubGraph.neighborSet 1).ncard = 3
    rw [show caseIVSubGraph.neighborSet 1 = (({0, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) by
      ext x; fin_cases x <;> simp [caseIVSubGraph], Set.ncard_coe_finset]; decide
  · rw [show caseIVSubGraph.neighborSet i = {1} by ext x; simp [caseIVSubGraph, hi],
      Set.ncard_singleton, ite_eq_right_iff.mpr fun h ↦ absurd h hi]

private def caseIVS1 : Fin 3 ↪ Fin 7 := ⟨![4, 5, 6], by decide⟩
private def caseIVS2 : Fin 3 ↪ Fin 7 := ⟨![0, 1, 2], by decide⟩
private def caseIVS3 : Fin 3 ↪ Fin 7 := ⟨![0, 1, 3], by decide⟩
private def caseIVS4 : Fin 3 ↪ Fin 7 := ⟨![2, 1, 3], by decide⟩
private def caseIVFam : Fin 4 → Fin 3 ↪ Fin 7 := ![caseIVS1, caseIVS2, caseIVS3, caseIVS4]
private def caseIVSub : Fin 3 → Fin 3 ↪ Fin 7 := ![caseIVS2, caseIVS3, caseIVS4]

private lemma caseIVFam_verts : familyVerts caseIVFam = Finset.univ := by
  rw [familyVerts_def]; decide

private lemma caseIVSub_verts : familyVerts caseIVSub = ({0, 1, 2, 3} : Finset (Fin 7)) := by
  rw [familyVerts_def]; decide

private lemma orderEmb_fin_eq_val {m : ℕ} (e : Fin m ↪o Fin m) (i : Fin m) : (e i : ℕ) = i.1 := by
  have hle : ∀ j : Fin m, j.1 ≤ (e j : ℕ) := by
    rcases m with _ | m
    · intro j; exact Fin.elim0 j
    · intro j
      induction j using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        have hlt : (e j.castSucc : ℕ) < e j.succ := e.strictMono j.castSucc_lt_succ
        have hj : j.1 ≤ (e j.castSucc : ℕ) := ih
        change j.1 + 1 ≤ (e j.succ : ℕ)
        omega
  have hbij : Function.Bijective e :=
    (Fintype.bijective_iff_injective_and_card e).mpr ⟨e.injective, rfl⟩
  have hsum : ∑ j : Fin m, (e j : ℕ) = ∑ j : Fin m, j.1 :=
    Fintype.sum_bijective e hbij (fun j ↦ (e j).1) (fun j ↦ j.1) (fun _ ↦ rfl)
  by_contra hne
  have hlt : i.1 < (e i : ℕ) := lt_of_le_of_ne (hle i) (Ne.symm hne)
  have hstrict : ∑ j : Fin m, j.1 < ∑ j : Fin m, (e j : ℕ) :=
    Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, Finset.mem_univ i, hlt⟩
  omega

private lemma caseIVFam_emb_val (u : Fin (familyVerts caseIVFam).card) :
    (familyEmb caseIVFam u : ℕ) = u.1 := by
  have hc : (familyVerts caseIVFam).card = 7 := by rw [caseIVFam_verts]; decide
  let e' : Fin 7 ↪o Fin 7 :=
    (Fin.castOrderIso hc).symm.toOrderEmbedding.trans ((familyVerts caseIVFam).orderEmbOfFin rfl)
  have hval := orderEmb_fin_eq_val e' (Fin.cast hc u)
  rw [familyEmb_apply]
  simpa [e'] using hval

private lemma caseIVSub_emb_val (u : Fin (familyVerts caseIVSub).card) :
    (familyEmb caseIVSub u : ℕ) = u.1 := by
  have hc : (familyVerts caseIVSub).card = 4 := by rw [caseIVSub_verts]; decide
  let emb : Fin 4 ↪o Fin 4 :=
    { toFun := fun x ↦ ⟨((familyVerts caseIVSub).orderEmbOfFin rfl (Fin.cast hc.symm x) : ℕ), by
        have h : (familyVerts caseIVSub).orderEmbOfFin rfl (Fin.cast hc.symm x) ∈
            ({0, 1, 2, 3} : Finset (Fin 7)) :=
          caseIVSub_verts ▸ Finset.orderEmbOfFin_mem _ rfl _
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h
        omega⟩
      inj' := fun x y h ↦ Fin.ext (by
        have heq := ((familyVerts caseIVSub).orderEmbOfFin rfl).injective
          (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h))
        simpa using congrArg Fin.val heq)
      map_rel_iff' := fun {x y} ↦ by
        change ((familyVerts caseIVSub).orderEmbOfFin rfl (Fin.cast hc.symm x) : ℕ) ≤
            ((familyVerts caseIVSub).orderEmbOfFin rfl (Fin.cast hc.symm y) : ℕ) ↔
          x.1 ≤ y.1
        simpa only [Fin.le_def, Fin.val_cast] using
          ((familyVerts caseIVSub).orderEmbOfFin rfl).map_rel_iff
            (a := Fin.cast hc.symm x) (b := Fin.cast hc.symm y) }
  have hval := orderEmb_fin_eq_val emb (Fin.cast hc u)
  change ((familyVerts caseIVSub).orderEmbOfFin rfl u : ℕ) = u.1 at hval
  rw [familyEmb_apply]
  exact hval

private lemma caseIVSub_iso :
    Nonempty (familyGraph caseIVTree caseIVSub ≃g caseIVSubGraph) := by
  have hc : (familyVerts caseIVSub).card = 4 := by rw [caseIVSub_verts]; decide
  have hdec : ∀ x y : Fin 4, caseIVSubGraph.Adj x y ↔
      ∃ a i j, caseIVSub a i = Fin.castLE (by decide) x ∧
        caseIVSub a j = Fin.castLE (by decide) y ∧ caseIVTree.Adj i j := by
    decide
  refine ⟨{
    toEquiv := (Fin.castOrderIso hc).toEquiv
    map_rel_iff' := fun {u v} ↦ ?_
  }⟩
  change caseIVSubGraph.Adj (Fin.cast hc u) (Fin.cast hc v) ↔
    (familyGraph caseIVTree caseIVSub).Adj u v
  rw [hdec, familyGraph_adj]
  have hu : familyEmb caseIVSub u = Fin.castLE (by decide) (Fin.cast hc u) :=
    Fin.ext (caseIVSub_emb_val u)
  have hv : familyEmb caseIVSub v = Fin.castLE (by decide) (Fin.cast hc v) :=
    Fin.ext (caseIVSub_emb_val v)
  rw [hu, hv]

private lemma caseIVFam_iso (hc : (familyVerts caseIVFam).card = 7) :
    ∃ e : familyGraph caseIVTree caseIVFam ≃g (caseIVSubGraph ⊕g caseIVTree),
      ∀ x : Fin 7, e (Fin.cast hc.symm x) =
        if hx : x.1 < 4 then .inl ⟨x.1, hx⟩
        else .inr ⟨x.1 - 4, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hx) x.isLt⟩ := by
  let toSum7 (x : Fin 7) : Fin 4 ⊕ Fin 3 :=
    if hx : x.1 < 4 then .inl ⟨x.1, hx⟩
    else .inr ⟨x.1 - 4, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hx) x.isLt⟩
  let ofSum7 : Fin 4 ⊕ Fin 3 → Fin 7
    | .inl a => ⟨a.1, by omega⟩
    | .inr b => ⟨b.1 + 4, by omega⟩
  have hdec : ∀ x y : Fin 7, (caseIVSubGraph ⊕g caseIVTree).Adj (toSum7 x) (toSum7 y) ↔
      ∃ a i j, caseIVFam a i = x ∧ caseIVFam a j = y ∧ caseIVTree.Adj i j := by
    decide
  refine ⟨{
    toFun := fun u ↦ toSum7 (Fin.cast hc u)
    invFun := fun z ↦ Fin.cast hc.symm (ofSum7 z)
    left_inv := fun ⟨k, hk⟩ ↦ Fin.ext (by
      dsimp only [toSum7, ofSum7, Fin.cast_mk]
      split_ifs with h4 <;> simp; omega)
    right_inv := by
      rintro (⟨k, hk⟩ | ⟨k, hk⟩) <;> dsimp only [toSum7, ofSum7, Fin.cast_mk]
      · simp [hk]
      · have hnot : ¬ (k + 4 < 4) := by omega
        simp [hnot]
    map_rel_iff' := fun {u v} ↦ ?_
  }, fun _ ↦ rfl⟩
  change (caseIVSubGraph ⊕g caseIVTree).Adj (toSum7 (Fin.cast hc u)) (toSum7 (Fin.cast hc v)) ↔
    (familyGraph caseIVTree caseIVFam).Adj u v
  rw [hdec, familyGraph_adj]
  have hu : familyEmb caseIVFam u = Fin.cast hc u := Fin.ext (caseIVFam_emb_val u)
  have hv : familyEmb caseIVFam v = Fin.cast hc v := Fin.ext (caseIVFam_emb_val v)
  rw [hu, hv]

/-- **Formalization Note 6 (Case IV overlap counterexample)** (`main.tex:636, 639`): on `T = P₃`
(`Fin 3`) with
`r = ![1, 1, 1]` and `S₁ = ![4, 5, 6]`, `S₂ = ![0, 1, 2]`, `S₃ = ![0, 1, 3]`, `S₄ = ![2, 1, 3]`
in `Fin 7`: `S₁` is disjoint from `S₂ ∪ S₃ ∪ S₄`, `|S₂ ∩ S₃| = 2 ≥ 1`, `|S₃ ∩ S₄| = 2 ≥ 1`,
the gluing is valid (`IsValidFamilyGluing` with positive `forestConst`) and
`g(T_{S₂}, T_{S₃}, T_{S₄})` is a valid 4-star tree, yet `(S₂ ∪ S₄) \ S₃ ≠ ∅`,
`(S₂ ∩ S₄) \ S₃ ≠ ∅`, and `|S₁ ∪ S₂ ∪ S₃ ∪ S₄| = 7 ≠ 4 * 3 - 2 - 2 + 1 = 9`. -/
theorem caseIV_gluing_overlap_counterexample :
    ∃ (T : SimpleGraph (Fin 3)) (r : Fin 3 → ℕ) (s : Fin 4 → Fin 3 ↪ Fin 7),
      T.IsTree ∧
      Disjoint (Finset.univ.image (s 0))
        (Finset.univ.image (s 1) ∪ Finset.univ.image (s 2) ∪ Finset.univ.image (s 3)) ∧
      1 ≤ (Finset.univ.image (s 1) ∩ Finset.univ.image (s 2)).card ∧
      1 ≤ (Finset.univ.image (s 2) ∩ Finset.univ.image (s 3)).card ∧
      IsValidFamilyGluing T r s ∧
      forestConst (familyGraph T s) (familyRemDeg T r s) ≠ 0 ∧
      (familyGraph T ![s 1, s 2, s 3]).IsTree ∧
      ((Finset.univ.image (s 1) ∪ Finset.univ.image (s 3)) \ Finset.univ.image (s 2)).Nonempty ∧
      ((Finset.univ.image (s 1) ∩ Finset.univ.image (s 3)) \ Finset.univ.image (s 2)).Nonempty ∧
      (familyVerts s).card ≠
        4 * 3 - (Finset.univ.image (s 1) ∩ Finset.univ.image (s 2)).card -
          (Finset.univ.image (s 2) ∩ Finset.univ.image (s 3)).card +
          (Finset.univ.image (s 1) ∩ Finset.univ.image (s 2) ∩ Finset.univ.image (s 3)).card := by
  let r : Fin 3 → ℕ := fun _ ↦ 1
  have hc7 : (familyVerts caseIVFam).card = 7 := by rw [caseIVFam_verts]; decide
  obtain ⟨eSub⟩ := caseIVSub_iso
  obtain ⟨eFam, heFam⟩ := caseIVFam_iso hc7
  have hagree : ∀ a₁ i₁ a₂ i₂, caseIVFam a₁ i₁ = caseIVFam a₂ i₂ →
      (caseIVTree.neighborSet i₁).ncard + r i₁ = (caseIVTree.neighborSet i₂).ncard + r i₂ := by
    intro a₁ i₁ a₂ i₂ h
    have hval := congrArg Fin.val h
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases i₁ <;> fin_cases i₂ <;>
      simp [caseIVFam, caseIVS1, caseIVS2, caseIVS3, caseIVS4] at hval
    all_goals simp only [caseIVTree_deg, r]
    all_goals decide
  have hdeg_sum : ∀ z : Fin 4 ⊕ Fin 3,
      ((caseIVSubGraph ⊕g caseIVTree).neighborSet z).ncard =
        Sum.elim ![1, 3, 1, 1] ![1, 2, 1] z := by
    rintro (a | b)
    · rw [SimpleGraph.neighborSet_sum_inl, Set.ncard_image_of_injective _ Sum.inl_injective,
        caseIVSubGraph_deg]
      fin_cases a <;> decide
    · rw [SimpleGraph.neighborSet_sum_inr, Set.ncard_image_of_injective _ Sum.inr_injective,
        caseIVTree_deg]
      fin_cases b <;> decide
  have hdeg : ∀ u : Fin (familyVerts caseIVFam).card,
      ((familyGraph caseIVTree caseIVFam).neighborSet u).ncard =
        Sum.elim ![1, 3, 1, 1] ![1, 2, 1] (eFam u) := fun u ↦ by
    rw [ncard_neighborSet_iso eFam u, hdeg_sum]
  have htdeg_fin : ∀ x : Fin 7,
      familyTargetDeg caseIVTree r caseIVFam (Fin.cast hc7.symm x) =
        Sum.elim ![2, 3, 2, 2] ![2, 3, 2] (eFam (Fin.cast hc7.symm x)) := by
    intro x
    have hux : familyEmb caseIVFam (Fin.cast hc7.symm x) = x :=
      Fin.ext (caseIVFam_emb_val (Fin.cast hc7.symm x))
    rw [heFam x]
    fin_cases x <;>
      first
      | rw [familyTargetDeg_eq_of_agree hagree (a := 1) (i := 0) (by rw [hux]; rfl)]
      | rw [familyTargetDeg_eq_of_agree hagree (a := 1) (i := 1) (by rw [hux]; rfl)]
      | rw [familyTargetDeg_eq_of_agree hagree (a := 1) (i := 2) (by rw [hux]; rfl)]
      | rw [familyTargetDeg_eq_of_agree hagree (a := 2) (i := 2) (by rw [hux]; rfl)]
      | rw [familyTargetDeg_eq_of_agree hagree (a := 0) (i := 0) (by rw [hux]; rfl)]
      | rw [familyTargetDeg_eq_of_agree hagree (a := 0) (i := 1) (by rw [hux]; rfl)]
      | rw [familyTargetDeg_eq_of_agree hagree (a := 0) (i := 2) (by rw [hux]; rfl)]
    all_goals (rw [caseIVTree_deg]; dsimp only [r]; decide)
  have htdeg_sum : ∀ u : Fin (familyVerts caseIVFam).card,
      familyTargetDeg caseIVTree r caseIVFam u =
        Sum.elim ![2, 3, 2, 2] ![2, 3, 2] (eFam u) := fun u ↦
    htdeg_fin (Fin.cast hc7 u)
  have hacyc : (familyGraph caseIVTree caseIVFam).IsAcyclic :=
    (isAcyclic_sum_iff.mpr ⟨caseIVSubGraph_isTree.isAcyclic,
      caseIVTree_isTree.isAcyclic⟩).embedding eFam.toEmbedding
  have hval : IsValidFamilyGluing caseIVTree r caseIVFam := by
    rw [isValidFamilyGluing_def]
    refine ⟨hacyc, hagree, fun u ↦ ?_⟩
    rw [hdeg u, htdeg_sum u]
    rcases eFam u with a | b
    · simp only [Sum.elim_inl]; fin_cases a <;> decide
    · simp only [Sum.elim_inr]; fin_cases b <;> decide
  have hH : forestConst (familyGraph caseIVTree caseIVFam)
      (familyRemDeg caseIVTree r caseIVFam) ≠ 0 := by
    let r₁ : Fin 4 → ℕ := ![1, 0, 1, 1]
    let r₂ : Fin 3 → ℕ := fun _ ↦ 1
    have hrem : ∀ u, familyRemDeg caseIVTree r caseIVFam u = Sum.elim r₁ r₂ (eFam u) := fun u ↦ by
      rw [familyRemDeg_apply, htdeg_sum u, hdeg u]
      rcases eFam u with a | b
      · simp only [Sum.elim_inl]; fin_cases a <;> decide
      · simp only [Sum.elim_inr]; fin_cases b <;> decide
    rw [forestConst_iso eFam hrem, forestConst_disjointUnion,
      forestConst_of_isTree caseIVSubGraph_isTree, forestConst_of_isTree caseIVTree_isTree]
    have hs1 : 0 < ∑ i : Fin 4, r₁ i := by decide
    have hs2 : 0 < ∑ j : Fin 3, r₂ j := by decide
    have hp1 : 0 < ∏ i : Fin 4,
        ((caseIVSubGraph.neighborSet i).ncard + r₁ i).factorial / (r₁ i).factorial :=
      Finset.prod_pos fun i _ ↦ Nat.div_pos (Nat.factorial_le (Nat.le_add_left _ _))
        (Nat.factorial_pos _)
    have hp2 : 0 < ∏ j : Fin 3,
        ((caseIVTree.neighborSet j).ncard + r₂ j).factorial / (r₂ j).factorial :=
      Finset.prod_pos fun j _ ↦ Nat.div_pos (Nat.factorial_le (Nat.le_add_left _ _))
        (Nat.factorial_pos _)
    exact Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos hs1 hp1) (Nat.mul_pos hs2 hp2))
  have hsub_eq : ![caseIVFam 1, caseIVFam 2, caseIVFam 3] = caseIVSub := by
    ext a i; fin_cases a <;> rfl
  have hsub_tree : (familyGraph caseIVTree caseIVSub).IsTree := by
    refine ⟨{ preconnected := fun x y ↦ ?_, nonempty := ⟨eSub.symm 0⟩ },
      caseIVSubGraph_isTree.isAcyclic.embedding eSub.toEmbedding⟩
    have hr := (caseIVSubGraph_isTree.connected (eSub x) (eSub y)).map eSub.symm.toHom
    rw [show eSub.symm.toHom (eSub x) = x from eSub.symm_apply_apply x,
      show eSub.symm.toHom (eSub y) = y from eSub.symm_apply_apply y] at hr
    exact hr
  refine ⟨caseIVTree, r, caseIVFam, caseIVTree_isTree, by decide, by decide, by decide,
    hval, hH, hsub_eq ▸ hsub_tree, ⟨2, by decide⟩, ⟨2, by decide⟩, ?_⟩
  rw [caseIVFam_verts]; decide

end CaseIVCounterexample

end Papers.arxiv_1401_2521
