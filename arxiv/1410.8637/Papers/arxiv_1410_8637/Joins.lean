module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, Susanth C, "Introduction to the
   McPherson number, $\Upsilon(G)$ of a simple connected graph", arXiv:1410.8637 (v1),
   https://arxiv.org/abs/1410.8637. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.ObstructionSet
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Papers.arxiv_1410_8637.BasicTheory

/-!
# Multipartite Joins and Algebraic Structure of Complete Joins (`arXiv:1410.8637`)

Formalization of Section 2.4 Corollary 2.9 (`main.tex` lines 163–169) and the Section 2 algebraic
identities and commutative monoid structure of complete graph joins (`main.tex` lines 170–172)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

All declarations live inside `namespace Papers.arxiv_1410_8637.SimpleGraph`:
- **Multipartite joins and Corollary 2.9 (`main.tex` lines 163–169)**:
  - `SimpleGraph.subst_top_connected`
  - `SimpleGraph.subst_top_cliqueNum`
  - `SimpleGraph.subst_top_mcPhersonNum`, `SimpleGraph.subst_top_fin_mcPhersonNum`
  - `SimpleGraph.subst_top_explodeList_underlyingGraph_eq_top_iff`
- **Complete-join McPherson identities (`main.tex` lines 170–172)**:
  - `SimpleGraph.mcPhersonNum_join`
  - `SimpleGraph.mcPhersonNum_join_comm`
  - `SimpleGraph.mcPhersonNum_join_assoc`
  - `SimpleGraph.mcPhersonNum_join_right_comm`
  - `SimpleGraph.mcPhersonNum_join_top_right`, `SimpleGraph.mcPhersonNum_join_top_left`
- **Commutative monoid of finite graph isomorphism classes (`main.tex` line 172)**:
  - `SimpleGraph.FinIsoClass` (reusing `_root_.SimpleGraph.FinGraphIso`)
  - `SimpleGraph.finJoin`, `SimpleGraph.finJoin_def`
  - `SimpleGraph.instCommMonoidFinGraphIso`
  - `SimpleGraph.FinIsoClass.mcPhersonNumHom`, `SimpleGraph.FinIsoClass.mcPhersonNumHom_mk`,
    `SimpleGraph.FinIsoClass.toAdd_mcPhersonNumHom_mk`,
    `SimpleGraph.FinIsoClass.mcPhersonNumHom_mk_top`,
    `SimpleGraph.FinIsoClass.toAdd_mcPhersonNumHom_mk_top`,
    `SimpleGraph.FinIsoClass.mcPhersonNumHom_eq_one_iff`,
    `SimpleGraph.FinIsoClass.mcPhersonNumHom_surjective`,
    `SimpleGraph.FinIsoClass.mcPhersonNumHom_toFinGraphIso`
-/

@[expose] public section

namespace Papers.arxiv_1410_8637

namespace SimpleGraph
open _root_.SimpleGraph

section MultipartiteJoin

/-- Substituting a family of graphs `G` into the complete graph `⊤ : SimpleGraph ι` with
`2 ≤ Fintype.card ι` and nonempty parts yields a connected graph. -/
theorem subst_top_connected {ι : Type*} [Fintype ι] {V : ι → Type*}
    (G : ∀ i : ι, SimpleGraph (V i)) [∀ i, Nonempty (V i)] (hι : 2 ≤ Fintype.card ι) :
    ((⊤ : SimpleGraph ι).subst G).Connected := by
  have hnontriv : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let i₀ : ι := Classical.arbitrary ι
  refine { preconnected := fun x y ↦ ?_, nonempty := ⟨⟨i₀, Classical.arbitrary (V i₀)⟩⟩ }
  rcases x with ⟨i, u⟩
  rcases y with ⟨j, v⟩
  by_cases hij : i = j
  · subst hij
    obtain ⟨k, hki⟩ := exists_ne i
    let z : Σ m, V m := ⟨k, Classical.arbitrary (V k)⟩
    have hxz : ((⊤ : SimpleGraph ι).subst G).Adj ⟨i, u⟩ z :=
      (subst_adj_mk_of_ne hki.symm).mpr hki.symm
    have hzy : ((⊤ : SimpleGraph ι).subst G).Adj z ⟨i, v⟩ :=
      (subst_adj_mk_of_ne hki).mpr hki
    exact hxz.reachable.trans hzy.reachable
  · exact ((subst_adj_mk_of_ne hij).mpr hij).reachable

/-- The clique number of the multipartite join `(⊤ : SimpleGraph ι).subst G` equals
`∑ i : ι, (G i).cliqueNum`. -/
theorem subst_top_cliqueNum {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, Finite (V i)]
    (G : ∀ i : ι, SimpleGraph (V i)) :
    ((⊤ : SimpleGraph ι).subst G).cliqueNum = ∑ i : ι, (G i).cliqueNum := by
  classical
  have : ∀ i, Fintype (V i) := fun i ↦ Fintype.ofFinite (V i)
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := ((⊤ : SimpleGraph ι).subst G).exists_isNClique_cliqueNum
    let emb (i : ι) : V i ↪ Σ k, V k :=
      ⟨Sigma.mk i, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
    let fiber (i : ι) : Finset (V i) := Finset.univ.filter fun u ↦ (⟨i, u⟩ : Σ k, V k) ∈ s
    have hcard_s : s.card = ∑ i : ι, (fiber i).card := by
      have hbi : s = Finset.univ.biUnion fun i : ι ↦ (fiber i).map (emb i) := by
        ext ⟨i, u⟩
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map, Finset.mem_filter,
          true_and, emb, fiber]
        exact ⟨fun h ↦ ⟨i, u, h, rfl⟩, fun ⟨_, _, hb, heq⟩ ↦ heq ▸ hb⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.card_map]
      · intro i _ j _ hij
        change Disjoint ((fiber i).map (emb i)) ((fiber j).map (emb j))
        rw [Finset.disjoint_left]
        rintro ⟨k, w⟩ h1 h2
        simp only [Finset.mem_map, emb] at h1 h2
        obtain ⟨_, _, heq1⟩ := h1
        obtain ⟨_, _, heq2⟩ := h2
        exact hij ((Sigma.mk.inj_iff.mp heq1).1.trans (Sigma.mk.inj_iff.mp heq2).1.symm)
    have hfiber_le : ∀ i : ι, (fiber i).card ≤ (G i).cliqueNum := by
      intro i
      have hcl : (G i).IsClique (fiber i : Set (V i)) := by
        intro u hu v hv huv
        simp only [fiber, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
        have hadj := hs.isClique hu hv fun heq ↦
          huv (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
        exact subst_adj_mk_same.mp hadj
      exact hcl.card_le_cliqueNum
    calc
      ((⊤ : SimpleGraph ι).subst G).cliqueNum = s.card := hs.card_eq.symm
      _ = ∑ i : ι, (fiber i).card := hcard_s
      _ ≤ ∑ i : ι, (G i).cliqueNum := Finset.sum_le_sum fun i _ ↦ hfiber_le i
  · have hex : ∀ i : ι, ∃ t : Finset (V i), (G i).IsNClique (G i).cliqueNum t :=
      fun i ↦ (G i).exists_isNClique_cliqueNum
    choose t ht using hex
    let emb (i : ι) : V i ↪ Σ k, V k :=
      ⟨Sigma.mk i, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
    let S : Finset (Σ i, V i) := Finset.univ.biUnion fun i : ι ↦ (t i).map (emb i)
    have hcl : ((⊤ : SimpleGraph ι).subst G).IsClique (S : Set (Σ i, V i)) := by
      rintro ⟨i, u⟩ hu ⟨j, v⟩ hv hne
      simp only [S, Finset.coe_biUnion, Finset.mem_coe, Finset.mem_univ, Set.iUnion_true,
        Set.mem_iUnion, Finset.mem_map, emb] at hu hv
      obtain ⟨i', u', hu', hequ⟩ := hu
      obtain ⟨j', v', hv', heqv⟩ := hv
      rcases Sigma.mk.inj_iff.mp hequ with ⟨rfl, hequ2⟩
      rcases Sigma.mk.inj_iff.mp heqv with ⟨rfl, heqv2⟩
      obtain rfl := eq_of_heq hequ2
      obtain rfl := eq_of_heq heqv2
      by_cases hij : i' = j'
      · subst hij
        rw [subst_adj_mk_same]
        exact (ht i').isClique hu' hv' fun huv ↦ hne (congrArg (Sigma.mk i') huv)
      · exact (subst_adj_mk_of_ne hij).mpr hij
    have hcard_S : S.card = ∑ i : ι, (G i).cliqueNum := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.card_map, (ht i).card_eq]
      · intro i _ j _ hij
        change Disjoint ((t i).map (emb i)) ((t j).map (emb j))
        rw [Finset.disjoint_left]
        rintro ⟨k, w⟩ h1 h2
        simp only [Finset.mem_map, emb] at h1 h2
        obtain ⟨_, _, heq1⟩ := h1
        obtain ⟨_, _, heq2⟩ := h2
        exact hij ((Sigma.mk.inj_iff.mp heq1).1.trans (Sigma.mk.inj_iff.mp heq2).1.symm)
    simpa [hcard_S] using hcl.card_le_cliqueNum

/-- **Corollary 2.9**: For any finite family `G : ∀ i : ι, SimpleGraph (V i)` on finite vertex
types `V i`, the multipartite join `(⊤ : SimpleGraph ι).subst G` has McPherson number
`∑ i : ι, mcPhersonNum (G i)`. -/
theorem subst_top_mcPhersonNum {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, Fintype (V i)]
    (G : ∀ i : ι, SimpleGraph (V i)) :
    mcPhersonNum ((⊤ : SimpleGraph ι).subst G) = ∑ i : ι, mcPhersonNum (G i) := by
  have hle_sum : ∀ i : ι, (G i).cliqueNum ≤ Fintype.card (V i) := by
    intro i
    simpa [Nat.card_eq_fintype_card] using (G i).cliqueNum_le_natCard
  have hsum :
      (∑ i : ι, (Fintype.card (V i) - (G i).cliqueNum)) + ∑ i : ι, (G i).cliqueNum =
        ∑ i : ι, Fintype.card (V i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle_sum i)
  rw [mcPhersonNum_eq_card_sub_cliqueNum, Fintype.card_sigma, subst_top_cliqueNum]
  simp_rw [mcPhersonNum_eq_card_sub_cliqueNum]
  omega

/-- Finite-index specialization of Corollary 2.9 for `n : ℕ`, `V : Fin n → Type*`, and
`G : ∀ i : Fin n, SimpleGraph (V i)`. -/
theorem subst_top_fin_mcPhersonNum {n : ℕ} {V : Fin n → Type*} [∀ i, Fintype (V i)]
    (G : ∀ i : Fin n, SimpleGraph (V i)) :
    mcPhersonNum ((⊤ : SimpleGraph (Fin n)).subst G) = ∑ i : Fin n, mcPhersonNum (G i) :=
  subst_top_mcPhersonNum G

private lemma mem_filterMap_sigma_iff {ι : Type*} [DecidableEq ι] {V : ι → Type*}
    (vs : List (Σ i, V i)) (i : ι) (u : V i) :
    u ∈ (vs.filterMap fun x ↦ if h : x.1 = i then some (h ▸ x.2) else none) ↔
      (⟨i, u⟩ : Σ k, V k) ∈ vs := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨j, w⟩, hmem, hsome⟩
    by_cases hij : j = i
    · subst hij
      simp only [↓reduceDIte, Option.some.injEq] at hsome
      rwa [← hsome]
    · simp [hij] at hsome
  · intro hmem
    exact ⟨⟨i, u⟩, hmem, dite_eq_left rfl⟩

/-- Partwise explosion relaxation on `n_G`-partite joins (`main.tex` line 163): exploding
`vs : List (Σ i, V i)` completes `(⊤ : SimpleGraph ι).subst G` iff for every `i : ι`, exploding
the projected list `(vs.filterMap fun x ↦ if h : x.1 = i then some (h ▸ x.2) else none)` completes
`G i`. -/
theorem subst_top_explodeList_underlyingGraph_eq_top_iff {ι : Type*} [DecidableEq ι]
    {V : ι → Type*} (G : ∀ i : ι, SimpleGraph (V i)) (vs : List (Σ i, V i)) :
    (McPherson.explodeList (MixedGraph.ofSimpleGraph ((⊤ : SimpleGraph ι).subst G))
      vs).underlyingGraph = ⊤ ↔
    ∀ i : ι,
      (McPherson.explodeList (MixedGraph.ofSimpleGraph (G i))
        (vs.filterMap fun x ↦ if h : x.1 = i then some (h ▸ x.2) else none)).underlyingGraph =
        ⊤ := by
  simp only [eq_top_iff_forall_ne_adj, McPherson.explodeList_underlyingGraph_adj,
    MixedGraph.underlyingGraph_ofSimpleGraph, mem_filterMap_sigma_iff]
  constructor
  · intro h i u v huv
    have hne : (⟨i, u⟩ : Σ k, V k) ≠ ⟨i, v⟩ :=
      fun h' ↦ huv (eq_of_heq (Sigma.mk.inj_iff.mp h').2)
    rcases h ⟨i, u⟩ ⟨i, v⟩ hne with hadj | ⟨_, hmem⟩
    · exact .inl (subst_adj_mk_same.mp hadj)
    · exact .inr ⟨huv, hmem⟩
  · rintro hall ⟨i, u⟩ ⟨j, v⟩ hne
    by_cases hij : i = j
    · subst hij
      have huv : u ≠ v := fun h ↦ hne (congrArg (Sigma.mk i) h)
      rcases hall i u v huv with hadj | ⟨_, hmem⟩
      · exact .inl (subst_adj_mk_same.mpr hadj)
      · exact .inr ⟨hne, hmem⟩
    · exact .inl ((subst_adj_mk_of_ne hij).mpr hij)

end MultipartiteJoin

section BinaryJoinIdentities

/-- Join additivity of the McPherson number (`main.tex` line 170):
`mcPhersonNum (G.join H) = mcPhersonNum G + mcPhersonNum H`. -/
theorem mcPhersonNum_join.{u, v} {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    mcPhersonNum (G.join H) = mcPhersonNum G + mcPhersonNum H := by
  let F : Bool → Type (max u v) := fun
    | true => ULift.{v} V
    | false => ULift.{u} W
  let Gs : ∀ b : Bool, SimpleGraph (F b) := fun
    | true => G.comap ULift.down
    | false => H.comap ULift.down
  let e : G.join H ≃g (⊤ : SimpleGraph Bool).subst Gs :=
    { toFun := fun | .inl u => ⟨true, ⟨u⟩⟩ | .inr w => ⟨false, ⟨w⟩⟩
      invFun := fun | ⟨true, ⟨u⟩⟩ => .inl u | ⟨false, ⟨w⟩⟩ => .inr w
      left_inv := fun | .inl _ => rfl | .inr _ => rfl
      right_inv := fun | ⟨true, ⟨_⟩⟩ => rfl | ⟨false, ⟨_⟩⟩ => rfl
      map_rel_iff' := fun {x y} ↦ by cases x <;> cases y <;> simp [Gs] }
  have : ∀ b : Bool, Fintype (F b) := fun
    | true => inferInstanceAs (Fintype (ULift V))
    | false => inferInstanceAs (Fintype (ULift W))
  have hG : mcPhersonNum (G.comap ULift.down) = mcPhersonNum G :=
    Iso.mcPhersonNum_eq ⟨Equiv.ulift, Iff.rfl⟩
  have hH : mcPhersonNum (H.comap ULift.down) = mcPhersonNum H :=
    Iso.mcPhersonNum_eq ⟨Equiv.ulift, Iff.rfl⟩
  rw [Iso.mcPhersonNum_eq e, subst_top_mcPhersonNum, Fintype.sum_bool]
  exact congrArg₂ (· + ·) hG hH

/-- Join commutativity of the McPherson number (`main.tex` line 170):
`mcPhersonNum (G.join H) = mcPhersonNum (H.join G)`. -/
theorem mcPhersonNum_join_comm {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    mcPhersonNum (G.join H) = mcPhersonNum (H.join G) :=
  Iso.mcPhersonNum_eq (Iso.joinComm : G.join H ≃g H.join G)

/-- Join associativity of the McPherson number (`main.tex` lines 171–172):
`mcPhersonNum ((G.join H).join K) = mcPhersonNum (G.join (H.join K))`. -/
theorem mcPhersonNum_join_assoc {U V W : Type*} [Fintype U] [Fintype V] [Fintype W]
    (G : SimpleGraph U) (H : SimpleGraph V) (K : SimpleGraph W) :
    mcPhersonNum ((G.join H).join K) = mcPhersonNum (G.join (H.join K)) :=
  Iso.mcPhersonNum_eq (Iso.joinAssoc : (G.join H).join K ≃g G.join (H.join K))

/-- Join right-commutativity of the McPherson number (`main.tex` line 171):
`mcPhersonNum ((G.join H).join K) = mcPhersonNum ((G.join K).join H)`. -/
theorem mcPhersonNum_join_right_comm {U V W : Type*} [Fintype U] [Fintype V] [Fintype W]
    (G : SimpleGraph U) (H : SimpleGraph V) (K : SimpleGraph W) :
    mcPhersonNum ((G.join H).join K) = mcPhersonNum ((G.join K).join H) := by
  rw [mcPhersonNum_join, mcPhersonNum_join, mcPhersonNum_join, mcPhersonNum_join,
    Nat.add_right_comm]

/-- Complete graphs act as right identity elements for `Υ` under complete joins
(`main.tex` line 172): `mcPhersonNum (G.join (⊤ : SimpleGraph W)) = mcPhersonNum G`. -/
theorem mcPhersonNum_join_top_right {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) :
    mcPhersonNum (G.join (⊤ : SimpleGraph W)) = mcPhersonNum G := by
  rw [mcPhersonNum_join, mcPhersonNum_top, Nat.add_zero]

/-- Complete graphs act as left identity elements for `Υ` under complete joins
(`main.tex` line 172): `mcPhersonNum ((⊤ : SimpleGraph W).join G) = mcPhersonNum G`. -/
theorem mcPhersonNum_join_top_left {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) :
    mcPhersonNum ((⊤ : SimpleGraph W).join G) = mcPhersonNum G := by
  rw [mcPhersonNum_join, mcPhersonNum_top, Nat.zero_add]

end BinaryJoinIdentities

section FinIsoMonoid

/-- Isomorphism classes of finite simple graphs, reusing canonical
`_root_.SimpleGraph.FinGraphIso`. -/
abbrev FinIsoClass := _root_.SimpleGraph.FinGraphIso

/-- Reindexed complete join of two graphs on `Fin n` and `Fin m`, transported along
`finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n + m)`. -/
def finJoin (G H : Σ n : ℕ, SimpleGraph (Fin n)) : Σ n : ℕ, SimpleGraph (Fin n) :=
  ⟨G.1 + H.1, (G.2.join H.2).comap finSumFinEquiv.symm⟩

/-- Definitional unfolding of `SimpleGraph.finJoin`. -/
theorem finJoin_def (G H : Σ n : ℕ, SimpleGraph (Fin n)) :
    finJoin G H = ⟨G.1 + H.1, (G.2.join H.2).comap finSumFinEquiv.symm⟩ := rfl

private def finJoinIso (G H : Σ n : ℕ, SimpleGraph (Fin n)) :
    G.2.join H.2 ≃g (finJoin G H).2 where
  toEquiv := finSumFinEquiv
  map_rel_iff' {x y} := Iff.of_eq
    (congrArg₂ (G.2.join H.2).Adj (finSumFinEquiv.symm_apply_apply x)
      (finSumFinEquiv.symm_apply_apply y))

private def emptyJoinIso {W : Type*} (G : SimpleGraph W) :
    (⊥ : SimpleGraph (Fin 0)).join G ≃g G where
  toEquiv := Equiv.emptySum (Fin 0) W
  map_rel_iff' {x y} := by
    cases x with
    | inl i => exact Fin.elim0 i
    | inr u =>
      cases y with
      | inl j => exact Fin.elim0 j
      | inr v => simp

/-- Graph isomorphism is a congruence for `SimpleGraph.finJoin`. -/
theorem finJoin_wellDefined {G₁ G₂ H₁ H₂ : Σ n : ℕ, SimpleGraph (Fin n)}
    (hG : _root_.SimpleGraph.finGraphIsoSetoid.r G₁ G₂)
    (hH : _root_.SimpleGraph.finGraphIsoSetoid.r H₁ H₂) :
    _root_.SimpleGraph.finGraphIsoSetoid.r (finJoin G₁ H₁) (finJoin G₂ H₂) := by
  rcases hG with ⟨eG⟩
  rcases hH with ⟨eH⟩
  exact ⟨(finJoinIso G₁ H₁).symm.trans ((Iso.joinCongr eG eH).trans (finJoinIso G₂ H₂))⟩

/-- Associativity of `SimpleGraph.finJoin` up to graph isomorphism. -/
theorem finJoin_assoc_equiv (G H K : Σ n : ℕ, SimpleGraph (Fin n)) :
    _root_.SimpleGraph.finGraphIsoSetoid.r (finJoin (finJoin G H) K)
      (finJoin G (finJoin H K)) :=
  ⟨(finJoinIso (finJoin G H) K).symm.trans
    ((Iso.joinCongr (finJoinIso G H).symm Iso.refl).trans
      (Iso.joinAssoc.trans
        ((Iso.joinCongr Iso.refl (finJoinIso H K)).trans
          (finJoinIso G (finJoin H K)))))⟩

/-- Commutativity of `SimpleGraph.finJoin` up to graph isomorphism. -/
theorem finJoin_comm_equiv (G H : Σ n : ℕ, SimpleGraph (Fin n)) :
    _root_.SimpleGraph.finGraphIsoSetoid.r (finJoin G H) (finJoin H G) :=
  ⟨(finJoinIso G H).symm.trans (Iso.joinComm.trans (finJoinIso H G))⟩

/-- Left unit law for `SimpleGraph.finJoin` up to graph isomorphism. -/
theorem finJoin_one_mul_equiv (G : Σ n : ℕ, SimpleGraph (Fin n)) :
    _root_.SimpleGraph.finGraphIsoSetoid.r (finJoin ⟨0, ⊥⟩ G) G :=
  ⟨(finJoinIso ⟨0, ⊥⟩ G).symm.trans (emptyJoinIso G.2)⟩

/-- Commutative monoid structure on `_root_.SimpleGraph.FinGraphIso` (`main.tex` line 172), where
multiplication is induced by `SimpleGraph.join` (reindexed to `Fin (n + m)` via `finSumFinEquiv`)
and `1` is the empty graph class `⟨0, ⊥⟩`. -/
scoped instance instCommMonoidFinGraphIso : CommMonoid _root_.SimpleGraph.FinGraphIso where
  mul := Quotient.lift₂ (s₁ := _root_.SimpleGraph.finGraphIsoSetoid)
    (s₂ := _root_.SimpleGraph.finGraphIsoSetoid)
    (fun G H ↦ Quotient.mk _root_.SimpleGraph.finGraphIsoSetoid (finJoin G H))
    fun _ _ _ _ hG hH ↦ Quotient.sound (finJoin_wellDefined hG hH)
  mul_assoc x y z := Quotient.inductionOn₃ x y z fun G H K ↦
    Quotient.sound (finJoin_assoc_equiv G H K)
  one := Quotient.mk _root_.SimpleGraph.finGraphIsoSetoid ⟨0, ⊥⟩
  one_mul x := Quotient.inductionOn x fun G ↦
    Quotient.sound (finJoin_one_mul_equiv G)
  mul_one x := Quotient.inductionOn x fun G ↦
    Quotient.sound (_root_.SimpleGraph.finGraphIsoSetoid.iseqv.trans
      (finJoin_comm_equiv G ⟨0, ⊥⟩) (finJoin_one_mul_equiv G))
  mul_comm x y := Quotient.inductionOn₂ x y fun G H ↦
    Quotient.sound (finJoin_comm_equiv G H)

namespace FinIsoClass

/-- Constructor sending a finite simple graph `⟨n, G⟩` to its isomorphism class in
`FinIsoClass`. -/
abbrev mk (G : Σ n : ℕ, SimpleGraph (Fin n)) : FinIsoClass :=
  Quotient.mk _root_.SimpleGraph.finGraphIsoSetoid G

/-- Reduction of `1 : FinIsoClass` to the empty graph class `mk ⟨0, ⊥⟩`. -/
theorem one_def : (1 : FinIsoClass) = mk ⟨0, ⊥⟩ := rfl

/-- Reduction of multiplication of representatives in `FinIsoClass`. -/
@[simp]
theorem mk_mul_mk (G H : Σ n : ℕ, SimpleGraph (Fin n)) :
    mk G * mk H = mk (finJoin G H) := rfl

/-- The McPherson number `Υ` descends to a commutative monoid homomorphism
`FinIsoClass →* Multiplicative ℕ` (`main.tex` line 172). -/
noncomputable def mcPhersonNumHom : FinIsoClass →* Multiplicative ℕ where
  toFun := Quotient.lift (s := _root_.SimpleGraph.finGraphIsoSetoid)
    (fun G ↦ Multiplicative.ofAdd (mcPhersonNum G.2)) fun _ _ ⟨e⟩ ↦
      congrArg Multiplicative.ofAdd (Iso.mcPhersonNum_eq e)
  map_one' := by
    change Multiplicative.ofAdd (mcPhersonNum (⊥ : SimpleGraph (Fin 0))) = 1
    rw [Subsingleton.elim (⊥ : SimpleGraph (Fin 0)) ⊤, mcPhersonNum_top]
    rfl
  map_mul' x y := Quotient.inductionOn₂ x y fun G H ↦ by
    change Multiplicative.ofAdd (mcPhersonNum (finJoin G H).2) =
      Multiplicative.ofAdd (mcPhersonNum G.2) * Multiplicative.ofAdd (mcPhersonNum H.2)
    rw [← Iso.mcPhersonNum_eq (finJoinIso G H), mcPhersonNum_join]
    rfl

/-- Evaluation of `FinIsoClass.mcPhersonNumHom` on a quotient representative `⟨n, G⟩`. -/
@[simp]
theorem mcPhersonNumHom_mk (n : ℕ) (G : SimpleGraph (Fin n)) :
    mcPhersonNumHom (Quotient.mk _root_.SimpleGraph.finGraphIsoSetoid ⟨n, G⟩) =
      Multiplicative.ofAdd (mcPhersonNum G) := rfl

/-- Additive evaluation of `FinIsoClass.mcPhersonNumHom` on a quotient representative `⟨n, G⟩`. -/
@[simp]
theorem toAdd_mcPhersonNumHom_mk (n : ℕ) (G : SimpleGraph (Fin n)) :
    Multiplicative.toAdd
      (mcPhersonNumHom (Quotient.mk _root_.SimpleGraph.finGraphIsoSetoid ⟨n, G⟩)) =
      mcPhersonNum G := rfl

/-- Every complete graph `⟨n, ⊤⟩` lies in the kernel of `FinIsoClass.mcPhersonNumHom`
(`main.tex` line 172). -/
theorem mcPhersonNumHom_mk_top (n : ℕ) :
    mcPhersonNumHom
      (Quotient.mk _root_.SimpleGraph.finGraphIsoSetoid ⟨n, (⊤ : SimpleGraph (Fin n))⟩) = 1 := by
  rw [mcPhersonNumHom_mk, mcPhersonNum_top]
  rfl

/-- Additive form: `Υ` sends every complete graph `⟨n, ⊤⟩` to `0` (`main.tex` line 172). -/
theorem toAdd_mcPhersonNumHom_mk_top (n : ℕ) :
    Multiplicative.toAdd
      (mcPhersonNumHom
        (Quotient.mk _root_.SimpleGraph.finGraphIsoSetoid ⟨n, (⊤ : SimpleGraph (Fin n))⟩)) =
      0 := by
  rw [toAdd_mcPhersonNumHom_mk, mcPhersonNum_top]

/-- The kernel of `FinIsoClass.mcPhersonNumHom` consists precisely of the complete graph classes
`⟨n, ⊤⟩`. -/
theorem mcPhersonNumHom_eq_one_iff (x : FinIsoClass) :
    mcPhersonNumHom x = 1 ↔
      ∃ n : ℕ,
        x = Quotient.mk _root_.SimpleGraph.finGraphIsoSetoid ⟨n, (⊤ : SimpleGraph (Fin n))⟩ := by
  refine Quotient.inductionOn x fun ⟨n, G⟩ ↦ ?_
  rw [mcPhersonNumHom_mk]
  change mcPhersonNum G = 0 ↔
    ∃ m : ℕ,
      (Quotient.mk _root_.SimpleGraph.finGraphIsoSetoid ⟨n, G⟩ : FinIsoClass) =
        Quotient.mk _root_.SimpleGraph.finGraphIsoSetoid ⟨m, (⊤ : SimpleGraph (Fin m))⟩
  rw [mcPhersonNum_eq_zero_iff]
  constructor
  · rintro rfl
    exact ⟨n, rfl⟩
  · rintro ⟨m, hm⟩
    rcases Quotient.exact hm with ⟨e⟩
    have hnm : n = m := by simpa using Fintype.card_eq.mpr ⟨e.toEquiv⟩
    subst hnm
    exact eq_top_of_iso_top e

/-- `FinIsoClass.mcPhersonNumHom : FinIsoClass →* Multiplicative ℕ` is surjective, realized on
each `k : ℕ` by the `(k + 1)`-vertex edgeless graph `⟨k + 1, ⊥⟩`. -/
theorem mcPhersonNumHom_surjective : Function.Surjective mcPhersonNumHom := by
  intro y
  let k : ℕ := Multiplicative.toAdd y
  refine ⟨Quotient.mk _root_.SimpleGraph.finGraphIsoSetoid
    ⟨k + 1, (⊥ : SimpleGraph (Fin (k + 1)))⟩, ?_⟩
  rw [mcPhersonNumHom_mk, mcPhersonNum_eq_card_sub_cliqueNum]
  simp [k]

/-- Evaluation of `FinIsoClass.mcPhersonNumHom` on `_root_.SimpleGraph.toFinGraphIso G`. -/
@[simp]
theorem mcPhersonNumHom_toFinGraphIso {V : Type*} [Fintype V] (G : SimpleGraph V) :
    mcPhersonNumHom (_root_.SimpleGraph.toFinGraphIso G) =
      Multiplicative.ofAdd (mcPhersonNum G) := by
  rw [_root_.SimpleGraph.toFinGraphIso_def, _root_.SimpleGraph.FinGraphIso.mk_def,
    mcPhersonNumHom_mk]
  exact congrArg Multiplicative.ofAdd
    (Iso.mcPhersonNum_eq (Iso.comap (Finite.equivFin V).symm G))

end FinIsoClass

end FinIsoMonoid

end SimpleGraph

end Papers.arxiv_1410_8637
