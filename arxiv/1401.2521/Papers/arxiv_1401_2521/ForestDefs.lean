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

public import PaperLib.Combinatorics.LabeledTree.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_1401_2521.Defs

/-!
# Labeled Forest Definitions and `forestConst`

Formalizes the labeled-forest occurrence definitions, indicator and count variables, the
multiplicative forest degree constant `forestConst` (`H(r, F)`), and basic forest/embedding
combinatorial lemmas from Section 4 of Attila Deák, *Limits of Random Trees*
(`arXiv:1401.2521v1`, Acta Math. Hungar. 141 (2013), 185–201).

## Main declarations

- `Papers.«arxiv-1401.2521».HasLabeledForest`, `Papers.«arxiv-1401.2521».forestIndicator`,
  `Papers.«arxiv-1401.2521».forestCount`, `Papers.«arxiv-1401.2521».centeredForestIndicator`
- `Papers.«arxiv-1401.2521».forestConst`, `Papers.«arxiv-1401.2521».forestConst_eq_zero_iff`,
  `Papers.«arxiv-1401.2521».two_mul_card_connectedComponent_le_of_forestConst_ne_zero`,
  `Papers.«arxiv-1401.2521».forestConst_of_isTree`, `Papers.«arxiv-1401.2521».forestConst_iso`,
  `Papers.«arxiv-1401.2521».forestConst_disjointUnion`
- `Papers.«arxiv-1401.2521».isAcyclic_sum_iff`,
  `Papers.«arxiv-1401.2521».connectedComponentSumEquiv`
- `Papers.«arxiv-1401.2521».sum_ncard_neighborSet_of_isAcyclic`,
  `Papers.«arxiv-1401.2521».card_connectedComponent_le`,
  `Papers.«arxiv-1401.2521».sum_split_range`, `Papers.«arxiv-1401.2521».card_compl_range`
-/

@[expose] public section

namespace Papers.arxiv_1401_2521

open scoped Nat
open MeasureTheory

/-! ### 1. Labeled Forests, Indicator Variables, and `forestConst` -/

section ForestDefs

/-- Occurrence event `X_S^F = 1`: `s : Fin m ↪ Fin n` is a graph homomorphism from `F` into `T`
such that every embedded vertex `s i` has total degree `(F.neighborSet i).ncard + r i` in `T`. -/
def HasLabeledForest {n m : ℕ} (F : SimpleGraph (Fin m)) (r : Fin m → ℕ)
    (s : Fin m ↪ Fin n) (T : LabeledTree n) : Prop :=
  (∀ i j : Fin m, F.Adj i j → T.1.Adj (s i) (s j)) ∧
    ∀ i : Fin m, treeDeg T (s i) = (F.neighborSet i).ncard + r i

theorem hasLabeledForest_def {n m : ℕ} (F : SimpleGraph (Fin m)) (r : Fin m → ℕ)
    (s : Fin m ↪ Fin n) (T : LabeledTree n) :
    HasLabeledForest F r s T ↔
      (∀ i j : Fin m, F.Adj i j → T.1.Adj (s i) (s j)) ∧
        ∀ i : Fin m, treeDeg T (s i) = (F.neighborSet i).ncard + r i :=
  Iff.rfl

/-- Relabeling `T` by a vertex permutation `σ` shifts `HasLabeledForest` by `σ`. -/
theorem hasLabeledForest_relabelTree {n m : ℕ} (F : SimpleGraph (Fin m)) (r : Fin m → ℕ)
    (s : Fin m ↪ Fin n) (σ : Equiv.Perm (Fin n)) (T : LabeledTree n) :
    HasLabeledForest F r (s.trans σ.toEmbedding) (relabelTree σ T) ↔ HasLabeledForest F r s T := by
  simp only [hasLabeledForest_def, treeDeg_relabelTree]
  refine ⟨fun ⟨hadj, hdeg⟩ ↦ ⟨fun i j hij ↦ ?_, fun i ↦ by simpa using hdeg i⟩,
    fun ⟨hadj, hdeg⟩ ↦ ⟨fun i j hij ↦ ?_, fun i ↦ by simpa using hdeg i⟩⟩
  · have h := hadj i j hij
    change T.1.Adj (σ.symm (σ (s i))) (σ.symm (σ (s j))) at h
    simpa using h
  · change T.1.Adj (σ.symm (σ (s i))) (σ.symm (σ (s j)))
    simpa using hadj i j hij

/-- Indicator random variable `X_S^F` of the event `HasLabeledForest F r s T`. -/
noncomputable def forestIndicator {n m : ℕ} (F : SimpleGraph (Fin m)) (r : Fin m → ℕ)
    (s : Fin m ↪ Fin n) (T : LabeledTree n) : ℝ :=
  @ite ℝ (HasLabeledForest F r s T) (Classical.propDecidable _) 1 0

theorem forestIndicator_def {n m : ℕ} (F : SimpleGraph (Fin m)) (r : Fin m → ℕ)
    (s : Fin m ↪ Fin n) (T : LabeledTree n) :
    forestIndicator F r s T =
      @ite ℝ (HasLabeledForest F r s T) (Classical.propDecidable _) 1 0 := rfl

@[simp]
theorem forestIndicator_eq_one_iff {n m : ℕ} {F : SimpleGraph (Fin m)} {r : Fin m → ℕ}
    {s : Fin m ↪ Fin n} {T : LabeledTree n} :
    forestIndicator F r s T = 1 ↔ HasLabeledForest F r s T := by
  classical simp [forestIndicator]

@[simp]
theorem forestIndicator_eq_zero_iff {n m : ℕ} {F : SimpleGraph (Fin m)} {r : Fin m → ℕ}
    {s : Fin m ↪ Fin n} {T : LabeledTree n} :
    forestIndicator F r s T = 0 ↔ ¬ HasLabeledForest F r s T := by
  classical simp [forestIndicator]

/-- Expectation of `forestIndicator F r s` under `Π_n` equals the probability of
`HasLabeledForest F r s`. -/
theorem integral_forestIndicator {n m : ℕ} (hn : 2 ≤ n) (F : SimpleGraph (Fin m)) (r : Fin m → ℕ)
    (s : Fin m ↪ Fin n) :
    ∫ T, forestIndicator F r s T ∂(deakTreeMeasure n hn) =
      (deakTreeMeasure n hn).real {T : LabeledTree n | HasLabeledForest F r s T} := by
  classical
  rw [deakTreeMeasure_integral, deakTreeMeasure_real_apply_indicator]
  congr 1; refine Finset.sum_congr rfl fun T _ ↦ ?_
  simp [forestIndicator, Set.indicator]

/-- Total labeled subgraph count `X_n^F = ∑_S X_S^F` over injective embeddings `Fin m ↪ Fin n`. -/
noncomputable def forestCount {n m : ℕ} (F : SimpleGraph (Fin m)) (r : Fin m → ℕ)
    (T : LabeledTree n) : ℝ :=
  ∑ s : Fin m ↪ Fin n, forestIndicator F r s T

theorem forestCount_def {n m : ℕ} (F : SimpleGraph (Fin m)) (r : Fin m → ℕ) (T : LabeledTree n) :
    forestCount F r T = ∑ s : Fin m ↪ Fin n, forestIndicator F r s T := rfl

/-- Centered indicator `A_S^F = X_S^F - E[X_S^F]` under `deakTreeMeasure n hn`. -/
noncomputable def centeredForestIndicator {n m : ℕ} (hn : 2 ≤ n) (F : SimpleGraph (Fin m))
    (r : Fin m → ℕ) (s : Fin m ↪ Fin n) (T : LabeledTree n) : ℝ :=
  forestIndicator F r s T - ∫ T', forestIndicator F r s T' ∂(deakTreeMeasure n hn)

theorem centeredForestIndicator_def {n m : ℕ} (hn : 2 ≤ n) (F : SimpleGraph (Fin m))
    (r : Fin m → ℕ) (s : Fin m ↪ Fin n) (T : LabeledTree n) :
    centeredForestIndicator hn F r s T =
      forestIndicator F r s T - ∫ T', forestIndicator F r s T' ∂(deakTreeMeasure n hn) := rfl

/-- Summing `centeredForestIndicator` over all embeddings recovers `X_n^F - E[X_n^F]`. -/
theorem sum_centeredForestIndicator {n m : ℕ} (hn : 2 ≤ n) (F : SimpleGraph (Fin m))
    (r : Fin m → ℕ) (T : LabeledTree n) :
    ∑ s : Fin m ↪ Fin n, centeredForestIndicator hn F r s T =
      forestCount F r T - ∫ T', forestCount F r T' ∂(deakTreeMeasure n hn) := by
  simp only [centeredForestIndicator_def, Finset.sum_sub_distrib, forestCount_def]
  congr 1; exact (integral_finsetSum _ fun _ _ ↦ Integrable.of_finite).symm

/-- Each centered indicator has mean zero under `deakTreeMeasure n hn`. -/
theorem integral_centeredForestIndicator {n m : ℕ} (hn : 2 ≤ n) (F : SimpleGraph (Fin m))
    (r : Fin m → ℕ) (s : Fin m ↪ Fin n) :
    ∫ T, centeredForestIndicator hn F r s T ∂(deakTreeMeasure n hn) = 0 := by
  simp only [centeredForestIndicator_def]
  rw [integral_sub Integrable.of_finite (integrable_const _), integral_const,
    Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul, sub_self]

/-- The forest degree constant `H(r, F) = ∏_C (R_C * ∏_{j ∈ C} ((d_j^F + r_j)! / r_j!))`. -/
noncomputable def forestConst {V : Type*} [Fintype V] (F : SimpleGraph V) (r : V → ℕ) : ℕ :=
  let _ : Fintype F.ConnectedComponent := Fintype.ofFinite _
  ∏ C : F.ConnectedComponent,
    ((∑ j ∈ @Finset.filter V (fun j ↦ F.connectedComponentMk j = C)
        (Classical.decPred _) Finset.univ, r j) *
      ∏ j ∈ @Finset.filter V (fun j ↦ F.connectedComponentMk j = C)
        (Classical.decPred _) Finset.univ, (((F.neighborSet j).ncard + r j)! / (r j)!))

theorem forestConst_def {V : Type*} [Fintype V] (F : SimpleGraph V) (r : V → ℕ) :
    forestConst F r =
      let _ : Fintype F.ConnectedComponent := Fintype.ofFinite _
      ∏ C : F.ConnectedComponent,
        ((∑ j ∈ @Finset.filter V (fun j ↦ F.connectedComponentMk j = C)
            (Classical.decPred _) Finset.univ, r j) *
          ∏ j ∈ @Finset.filter V (fun j ↦ F.connectedComponentMk j = C)
            (Classical.decPred _) Finset.univ, (((F.neighborSet j).ncard + r j)! / (r j)!)) := rfl

private lemma comp_filter_prod_factorial_pos {V : Type*} [Fintype V] (F : SimpleGraph V)
    (r : V → ℕ) (C : F.ConnectedComponent) :
    0 < ∏ j ∈ @Finset.filter V (fun j ↦ F.connectedComponentMk j = C)
        (Classical.decPred _) Finset.univ, (((F.neighborSet j).ncard + r j)! / (r j)!) :=
  Finset.prod_pos fun _ _ ↦ Nat.div_pos (Nat.factorial_le (Nat.le_add_left _ _))
    (Nat.factorial_pos _)

/-- `forestConst F r = 0` iff some connected component of `F` has zero total remainder degree. -/
theorem forestConst_eq_zero_iff {V : Type*} [Fintype V] (F : SimpleGraph V) (r : V → ℕ) :
    forestConst F r = 0 ↔
      ∃ C : F.ConnectedComponent,
        ∑ j ∈ @Finset.filter V (fun j ↦ F.connectedComponentMk j = C)
          (Classical.decPred _) Finset.univ, r j = 0 := by
  classical
  let inst : Fintype F.ConnectedComponent := Fintype.ofFinite _
  rw [forestConst_def]; change (∏ C : F.ConnectedComponent, _) = 0 ↔ _
  rw [Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨C, _, hC⟩
    rcases Nat.mul_eq_zero.mp hC with hsum | hprod
    · exact ⟨C, by convert hsum⟩
    · exact absurd hprod (comp_filter_prod_factorial_pos F r C).ne'
  · rintro ⟨C, hC⟩; exact ⟨C, Finset.mem_univ C, by convert mul_eq_zero_of_left hC _⟩

/-- If `forestConst F r ≠ 0`, then
`2 * Nat.card F.ConnectedComponent ≤ (∑ i, r i) + Fintype.card V`. -/
theorem two_mul_card_connectedComponent_le_of_forestConst_ne_zero {V : Type*} [Fintype V]
    (F : SimpleGraph V) (r : V → ℕ) (hH : forestConst F r ≠ 0) :
    2 * Nat.card F.ConnectedComponent ≤ (∑ i : V, r i) + Fintype.card V := by
  classical
  let inst : Fintype F.ConnectedComponent := Fintype.ofFinite _
  have hpos : ∀ C : F.ConnectedComponent,
      1 ≤ ∑ j ∈ @Finset.filter V (fun j ↦ F.connectedComponentMk j = C)
        (Classical.decPred _) Finset.univ, r j := fun C ↦ by
    by_contra! h0; exact hH ((forestConst_eq_zero_iff F r).mpr ⟨C, by omega⟩)
  have hcR : Nat.card F.ConnectedComponent ≤ ∑ i : V, r i := by
    rw [Nat.card_eq_fintype_card, ← Finset.sum_fiberwise Finset.univ F.connectedComponentMk r]
    calc Fintype.card F.ConnectedComponent = ∑ _C : F.ConnectedComponent, 1 := by simp
      _ ≤ ∑ C : F.ConnectedComponent,
          ∑ j ∈ Finset.univ.filter (fun j ↦ F.connectedComponentMk j = C), r j :=
          Finset.sum_le_sum fun C _ ↦ by convert hpos C
  have hcV : Nat.card F.ConnectedComponent ≤ Fintype.card V := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_surjective F.connectedComponentMk Quot.mk_surjective
  omega

/-- For a tree, `forestConst T r = (∑ i, r i) * ∏ i, ((d_i^T + r_i)! / r_i!)`. -/
theorem forestConst_of_isTree {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V → ℕ) :
    forestConst T r = (∑ j : V, r j) * ∏ j : V, (((T.neighborSet j).ncard + r j)! / (r j)!) := by
  classical
  let inst : Fintype T.ConnectedComponent := Fintype.ofFinite _
  let C₀ : T.ConnectedComponent := T.connectedComponentMk hT.connected.nonempty.some
  have huniq : ∀ C : T.ConnectedComponent, C = C₀ :=
    fun C ↦ Quot.inductionOn C fun v ↦ Quot.sound (hT.connected v _)
  rw [forestConst_def]; change ∏ C : T.ConnectedComponent, _ = _
  rw [Finset.prod_eq_single C₀ (fun C _ hne ↦ absurd (huniq C) hne)
    (fun h ↦ absurd (Finset.mem_univ C₀) h)]
  have hfilt : @Finset.filter V (fun j ↦ T.connectedComponentMk j = C₀)
      (Classical.decPred _) Finset.univ = Finset.univ := by
    ext j; simp [huniq (T.connectedComponentMk j)]
  rw [hfilt]

/-- `forestConst` is invariant under graph isomorphisms transporting remainder degrees. -/
theorem forestConst_iso {V W : Type*} [Fintype V] [Fintype W] {F : SimpleGraph V}
    {G : SimpleGraph W} (e : F ≃g G) {r : V → ℕ} {r' : W → ℕ} (hr : ∀ v : V, r v = r' (e v)) :
    forestConst F r = forestConst G r' := by
  classical
  let instF : Fintype F.ConnectedComponent := Fintype.ofFinite _
  let instG : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [forestConst_def, forestConst_def]
  change ∏ C : F.ConnectedComponent, _ = ∏ C' : G.ConnectedComponent, _
  refine Fintype.prod_equiv e.connectedComponentEquiv _ _ fun C ↦ ?_
  have hfilt : ∀ C : F.ConnectedComponent,
      @Finset.filter W (fun w ↦ G.connectedComponentMk w = e.connectedComponentEquiv C)
        (Classical.decPred _) Finset.univ =
      (@Finset.filter V (fun j ↦ F.connectedComponentMk j = C)
        (Classical.decPred _) Finset.univ).map e.toEquiv.toEmbedding := by
    intro C; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply]
    refine ⟨fun hw ↦ ⟨e.symm w, e.connectedComponentEquiv.injective (by
      rw [← hw]; change G.connectedComponentMk (e (e.symm w)) = G.connectedComponentMk w; simp),
      e.apply_symm_apply w⟩, ?_⟩
    rintro ⟨v, rfl, rfl⟩; rfl
  rw [hfilt C, Finset.sum_map, Finset.prod_map]
  congr 1
  · exact Finset.sum_congr rfl fun v _ ↦ hr v
  · refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hdeg : (F.neighborSet v).ncard = (G.neighborSet (e v)).ncard := by
      rw [F.ncard_neighborSet, G.ncard_neighborSet, e.degree_eq v]
    rw [hdeg, hr v]; rfl

theorem reachable_sum_inl_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (u v : V) :
    (G ⊕g H).Reachable (.inl u) (.inl v) ↔ G.Reachable u v := by
  refine ⟨?_, fun h ↦ h.map SimpleGraph.Embedding.sumInl.toHom⟩
  rintro ⟨p⟩
  have hl : ∀ {x y : V ⊕ W} (q : (G ⊕g H).Walk x y) (a : V),
      x = .inl a → ∃ b : V, y = .inl b ∧ G.Reachable a b := by
    intro x y q; induction q with
    | nil => intro a ha; exact ⟨a, ha, SimpleGraph.Reachable.refl a⟩
    | @cons x z y hxz _ ih =>
      intro a ha; subst ha
      cases z with
      | inl c =>
        obtain ⟨b, hy, hbc⟩ := ih c rfl
        exact ⟨b, hy, (SimpleGraph.sum_adj_inl.mp hxz).reachable.trans hbc⟩
      | inr _ => exact absurd hxz (SimpleGraph.not_adj_sum_inl_inr _ _)
  obtain ⟨b, hvb, hab⟩ := hl p u rfl
  cases hvb; exact hab

theorem reachable_sum_inr_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (u v : W) :
    (G ⊕g H).Reachable (.inr u) (.inr v) ↔ H.Reachable u v := by
  have h1 := reachable_sum_inl_iff (G := H) (H := G) u v
  exact ⟨fun h ↦ h1.mp (h.map SimpleGraph.Iso.sumComm.symm.toHom),
    fun h ↦ (h1.mpr h).map SimpleGraph.Iso.sumComm.toHom⟩

/-- Connected components of `F₁ ⊕g F₂` are in bijection with
`F₁.ConnectedComponent ⊕ F₂.ConnectedComponent`. -/
def connectedComponentSumEquiv {V W : Type*} (F₁ : SimpleGraph V) (F₂ : SimpleGraph W) :
    (F₁ ⊕g F₂).ConnectedComponent ≃ F₁.ConnectedComponent ⊕ F₂.ConnectedComponent where
  toFun := Quot.lift
    (Sum.elim (fun v ↦ .inl (F₁.connectedComponentMk v))
      (fun w ↦ .inr (F₂.connectedComponentMk w)))
    (by
      rintro (v₁ | w₁) (v₂ | w₂) h
      · exact congrArg Sum.inl (Quot.sound ((reachable_sum_inl_iff v₁ v₂).mp h))
      · exact absurd h (SimpleGraph.not_reachable_sum_inl_inr v₁ w₂)
      · exact absurd h.symm (SimpleGraph.not_reachable_sum_inl_inr v₂ w₁)
      · exact congrArg Sum.inr (Quot.sound ((reachable_sum_inr_iff w₁ w₂).mp h)))
  invFun := Sum.elim
    (Quot.lift (fun v ↦ (F₁ ⊕g F₂).connectedComponentMk (.inl v))
      (fun v₁ v₂ h ↦ Quot.sound ((reachable_sum_inl_iff v₁ v₂).mpr h)))
    (Quot.lift (fun w ↦ (F₁ ⊕g F₂).connectedComponentMk (.inr w))
      (fun w₁ w₂ h ↦ Quot.sound ((reachable_sum_inr_iff w₁ w₂).mpr h)))
  left_inv C := Quot.inductionOn C fun x ↦ by cases x <;> rfl
  right_inv x := by rcases x with C | C <;> exact Quot.inductionOn C fun _ ↦ rfl

/-- Acyclicity of a disjoint sum graph `F₁ ⊕g F₂`. -/
theorem isAcyclic_sum_iff {V W : Type*} {F₁ : SimpleGraph V} {F₂ : SimpleGraph W} :
    (F₁ ⊕g F₂).IsAcyclic ↔ F₁.IsAcyclic ∧ F₂.IsAcyclic := by
  refine ⟨fun h ↦ ⟨h.embedding SimpleGraph.Embedding.sumInl,
    h.embedding SimpleGraph.Embedding.sumInr⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  rintro (u | u) (v | v) hadj
  · have hbr := SimpleGraph.isBridge_iff.mp
      (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp h₁ hadj)
    rw [SimpleGraph.isBridge_iff]; intro hr
    have hle : (F₁ ⊕g F₂).deleteEdges {s(.inl u, .inl v)} ≤
        (F₁.deleteEdges {s(u, v)}) ⊕g F₂ := by
      rintro (a | a) (b | b) h <;> simp_all [SimpleGraph.deleteEdges_adj]
    exact hbr ((reachable_sum_inl_iff u v).mp (hr.mono hle))
  · exact absurd hadj (SimpleGraph.not_adj_sum_inl_inr u v)
  · exact absurd hadj.symm (SimpleGraph.not_adj_sum_inl_inr v u)
  · have hbr := SimpleGraph.isBridge_iff.mp
      (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp h₂ hadj)
    rw [SimpleGraph.isBridge_iff]; intro hr
    have hle : (F₁ ⊕g F₂).deleteEdges {s(.inr u, .inr v)} ≤
        F₁ ⊕g (F₂.deleteEdges {s(u, v)}) := by
      rintro (a | a) (b | b) h <;> simp_all [SimpleGraph.deleteEdges_adj]
    exact hbr ((reachable_sum_inr_iff u v).mp (hr.mono hle))

private lemma filter_map_inl_eq {V W : Type*} [Fintype V] [Fintype W]
    (F₁ : SimpleGraph V) (F₂ : SimpleGraph W) (v₀ : V) :
    (@Finset.filter (V ⊕ W) (fun j ↦ (F₁ ⊕g F₂).connectedComponentMk j =
          (F₁ ⊕g F₂).connectedComponentMk (.inl v₀))
        (Classical.decPred _) Finset.univ) =
      (@Finset.filter V (fun j ↦ F₁.connectedComponentMk j = F₁.connectedComponentMk v₀)
        (Classical.decPred _) Finset.univ).map ⟨Sum.inl, Sum.inl_injective⟩ := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  cases j with
  | inl v => simp [SimpleGraph.ConnectedComponent.eq, reachable_sum_inl_iff]
  | inr w =>
    simp only [reduceCtorEq, and_false, exists_false, iff_false]
    intro h
    exact SimpleGraph.not_reachable_sum_inl_inr v₀ w (SimpleGraph.ConnectedComponent.eq.mp h).symm

private lemma filter_map_inr_eq {V W : Type*} [Fintype V] [Fintype W]
    (F₁ : SimpleGraph V) (F₂ : SimpleGraph W) (w₀ : W) :
    (@Finset.filter (V ⊕ W) (fun j ↦ (F₁ ⊕g F₂).connectedComponentMk j =
          (F₁ ⊕g F₂).connectedComponentMk (.inr w₀))
        (Classical.decPred _) Finset.univ) =
      (@Finset.filter W (fun j ↦ F₂.connectedComponentMk j = F₂.connectedComponentMk w₀)
        (Classical.decPred _) Finset.univ).map ⟨Sum.inr, Sum.inr_injective⟩ := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  cases j with
  | inl v =>
    simp only [reduceCtorEq, and_false, exists_false, iff_false]
    intro h
    exact SimpleGraph.not_reachable_sum_inl_inr v w₀ (SimpleGraph.ConnectedComponent.eq.mp h)
  | inr w => simp [SimpleGraph.ConnectedComponent.eq, reachable_sum_inr_iff]

/-- **Remark 3**: `forestConst` is multiplicative under disjoint unions of forests. -/
theorem forestConst_disjointUnion {V W : Type*} [Fintype V] [Fintype W]
    (F₁ : SimpleGraph V) (F₂ : SimpleGraph W) (r₁ : V → ℕ) (r₂ : W → ℕ) :
    forestConst (F₁ ⊕g F₂) (Sum.elim r₁ r₂) = forestConst F₁ r₁ * forestConst F₂ r₂ := by
  classical
  let instSum : Fintype (F₁ ⊕g F₂).ConnectedComponent := Fintype.ofFinite _
  let inst₁ : Fintype F₁.ConnectedComponent := Fintype.ofFinite _
  let inst₂ : Fintype F₂.ConnectedComponent := Fintype.ofFinite _
  rw [forestConst_def, forestConst_def, forestConst_def]
  let term₁ (C₁ : F₁.ConnectedComponent) : ℕ :=
    (∑ j ∈ @Finset.filter V (fun j ↦ F₁.connectedComponentMk j = C₁)
        (Classical.decPred _) Finset.univ, r₁ j) *
      ∏ j ∈ @Finset.filter V (fun j ↦ F₁.connectedComponentMk j = C₁)
        (Classical.decPred _) Finset.univ, (((F₁.neighborSet j).ncard + r₁ j)! / (r₁ j)!)
  let term₂ (C₂ : F₂.ConnectedComponent) : ℕ :=
    (∑ j ∈ @Finset.filter W (fun j ↦ F₂.connectedComponentMk j = C₂)
        (Classical.decPred _) Finset.univ, r₂ j) *
      ∏ j ∈ @Finset.filter W (fun j ↦ F₂.connectedComponentMk j = C₂)
        (Classical.decPred _) Finset.univ, (((F₂.neighborSet j).ncard + r₂ j)! / (r₂ j)!)
  change ∏ C : (F₁ ⊕g F₂).ConnectedComponent, _ =
    (∏ C₁ : F₁.ConnectedComponent, term₁ C₁) * (∏ C₂ : F₂.ConnectedComponent, term₂ C₂)
  have hsumProd : (∏ C : F₁.ConnectedComponent ⊕ F₂.ConnectedComponent, Sum.elim term₁ term₂ C) =
      (∏ C₁ : F₁.ConnectedComponent, term₁ C₁) * (∏ C₂ : F₂.ConnectedComponent, term₂ C₂) :=
    Fintype.prod_sum_type _
  rw [← hsumProd]
  refine Fintype.prod_equiv (connectedComponentSumEquiv F₁ F₂) _ (Sum.elim term₁ term₂) fun C ↦ ?_
  refine Quot.inductionOn C fun x ↦ ?_
  cases x with
  | inl v₀ =>
    rw [show Quot.mk (F₁ ⊕g F₂).Reachable (.inl v₀) =
      (F₁ ⊕g F₂).connectedComponentMk (.inl v₀) from rfl]
    change (_ * _) = term₁ (F₁.connectedComponentMk v₀)
    rw [filter_map_inl_eq F₁ F₂ v₀, Finset.sum_map, Finset.prod_map]
    congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
    change (((F₁ ⊕g F₂).neighborSet (.inl j)).ncard + r₁ j)! / (r₁ j)! = _
    rw [SimpleGraph.neighborSet_sum_inl, Set.ncard_image_of_injective _ Sum.inl_injective]
  | inr w₀ =>
    rw [show Quot.mk (F₁ ⊕g F₂).Reachable (.inr w₀) =
      (F₁ ⊕g F₂).connectedComponentMk (.inr w₀) from rfl]
    change (_ * _) = term₂ (F₂.connectedComponentMk w₀)
    rw [filter_map_inr_eq F₁ F₂ w₀, Finset.sum_map, Finset.prod_map]
    congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
    change (((F₁ ⊕g F₂).neighborSet (.inr j)).ncard + r₂ j)! / (r₂ j)! = _
    rw [SimpleGraph.neighborSet_sum_inr, Set.ncard_image_of_injective _ Sum.inr_injective]

end ForestDefs

section ForestCombinatorics

/-- Total degree sum of an acyclic graph `F` on `Fin m` plus `2 * c` equals `2 * m`. -/
theorem sum_ncard_neighborSet_of_isAcyclic {m : ℕ} {F : SimpleGraph (Fin m)}
    (hF : F.IsAcyclic) :
    (∑ i : Fin m, (F.neighborSet i).ncard) + 2 * Nat.card F.ConnectedComponent = 2 * m := by
  classical
  have hdeg : ∑ i : Fin m, (F.neighborSet i).ncard = 2 * F.edgeSet.ncard := by
    have h := F.sum_degrees_eq_twice_card_edges
    have h' : ∑ i : Fin m, F.degree i = ∑ i : Fin m, (F.neighborSet i).ncard :=
      Finset.sum_congr rfl fun i _ ↦ (F.ncard_neighborSet i).symm
    have hec : F.edgeFinset.card = F.edgeSet.ncard := by
      rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      congr 1; ext e; simp [SimpleGraph.mem_edgeFinset]
    rw [← h', h, hec]
  have he := hF.ncard_edgeSet_add_card_connectedComponent; rw [Nat.card_fin] at he; omega

/-- A graph on `Fin m` has at most `m` connected components. -/
theorem card_connectedComponent_le {m : ℕ} (F : SimpleGraph (Fin m)) :
    Nat.card F.ConnectedComponent ≤ m := by
  classical
  let inst : Fintype F.ConnectedComponent := Fintype.ofFinite _
  calc Nat.card F.ConnectedComponent = Fintype.card F.ConnectedComponent := Nat.card_eq_fintype_card
    _ ≤ Fintype.card (Fin m) :=
        Fintype.card_le_of_injective (fun C : F.ConnectedComponent ↦ Quot.out C) fun a b h ↦ by
          have hq := congrArg F.connectedComponentMk h
          have ha : F.connectedComponentMk (Quot.out a) = a := Quot.out_eq a
          have hb : F.connectedComponentMk (Quot.out b) = b := Quot.out_eq b
          rw [ha, hb] at hq; exact hq
    _ = m := Fintype.card_fin m

/-- Splitting a sum over `Fin n` along the range of an embedding `s : Fin m ↪ Fin n`. -/
theorem sum_split_range {n m : ℕ} (s : Fin m ↪ Fin n) (f : Fin n → ℕ) :
    ∑ v : Fin n, f v = (∑ i : Fin m, f (s i)) + ∑ w : {v : Fin n // v ∉ Set.range s}, f w.1 := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Set.range s) f]
  congr 1
  · have himg : Finset.univ.filter (· ∈ Set.range s) = Finset.univ.image s := by ext v; simp
    rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ s.injective h)]
  · exact Finset.sum_subtype (Finset.univ.filter (· ∉ Set.range s))
      (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) f

/-- Number of vertices outside the range of `s : Fin m ↪ Fin n`. -/
theorem card_compl_range {n m : ℕ} (s : Fin m ↪ Fin n) :
    Fintype.card {v : Fin n // v ∉ Set.range s} = n - m := by
  classical
  rw [Fintype.card_subtype_compl, Fintype.card_fin,
    Fintype.card_of_subtype (Finset.univ.image s) (fun _ ↦ by simp),
    Finset.card_image_of_injective _ s.injective, Finset.card_univ, Fintype.card_fin]

end ForestCombinatorics

end Papers.arxiv_1401_2521
