module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Cameron, C. A. Glass, Kamilla
   Rekvényi, and R. U. Schumacher, "Acyclic orientations and poly-Bernoulli numbers",
   arXiv:1412.3685v3, https://arxiv.org/abs/1412.3685 (submitted 2014, revised 2022).
   Original paper copyright (c) 2014–2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1412_3685.EdgeDeletion
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

import Mathlib.Tactic.Linarith

/-!
# Complete Tripartite Graphs $K_{n_1, n_2, 1}$, Local Optimality, and Theorem 4.6

This module formalizes Section 4.1 (Theorem 4.1, Lemma 4.2, Lemma 4.3 Equations (5)–(6),
Corollaries 4.4–4.5) and Section 4.2 (Theorem 4.6) of Cameron, Glass, Rekvényi, and Schumacher,
*"Acyclic orientations and poly-Bernoulli numbers"* (`arXiv:1412.3685v3`):

1. **Complete tripartite graphs (`completeTripartiteGraph`) and Lemma 4.2**:
   Defines `completeTripartiteGraph α β γ` as a transparent abbreviation for Mathlib's canonical
   `completeMultipartiteGraph` on three parts, and proves all three graph isomorphisms of Lemma 4.2:
   - `completeTripartiteGraphIsoContractEdge`: $K_{n_1, n_2, 1} \cong K_{n_1 + 1, n_2 + 1} / e$,
   - `completeTripartiteGraphIsoJoinBot`: $K_{n_1, n_2, 1} \cong K_{n_1, n_2} + N_1$,
   - `completeTripartiteGraphIsoSupRightStar`: $K_{n_1, n_2, 1} \cong K_{n_1, n_2 + 1} \cup E_2$.
2. **Neighbor-graph identities (Lemma 4.3 Equations (5)–(6) and Corollaries 4.4–4.5)**:
   - `acyclicOrientationCount_completeBipartiteGraph_sup_edge_deleteEdge`:
     $a(K_{n_1, n_2} + e_1 - e) = a(K_{n_1, n_2} - e) + a(K_{n_1 - 1, n_2})$,
   - `acyclicOrientationCount_completeBipartiteGraph_eq_deleteEdge_add_tripartite`:
     $a(K_{n_1, n_2}) = a(K_{n_1, n_2} - e) + a(K_{n_1 - 1, n_2 - 1, 1})$,
   - `acyclicOrientationCount_completeBipartiteGraph_eq_sup_delete_add_tripartite_sub`:
     $a(K_{n_1, n_2}) = a(K_{n_1, n_2} + e_1 - e) + a(K_{n_1 - 1, n_2 - 1, 1}) -
     a(K_{n_1 - 1, n_2})$.
3. **Local optimality of complete bipartite graphs (Theorem 4.1)**:
   Proves edge-monotonicity `acyclicOrientationCount_mono`, the tripartite-vs-bipartite inequality
   `acyclicOrientationCount_tripartite_gt_bipartite` ($a(K_{n_1 - 1, n_2 - 1, 1}) >
   a(K_{n_1 - 1, n_2})$ for $n_2 \ge 2$), and Theorem 4.1:
   $a(K_{n_1, n_2}) > a(K_{n_1, n_2} + e_1 - e)$ for all $n_1 \ge 2, n_2 \ge 2$.
4. **Exact formula for $a(K_{n_1 - 1, n_2 - 1, 1})$ (Theorem 4.6)**:
   Combines Lemma 4.3 Equation (6) with the flippable-orientation formula of `EdgeDeletion.lean`
   to prove `two_mul_acyclicOrientationCount_completeTripartiteGraph_one` and
   `acyclicOrientationCount_completeTripartiteGraph_one`:
   $a(K_{n_1 - 1, n_2 - 1, 1}) = X / 2$ for all $n_1 \ge 1, n_2 \ge 1$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1412.3685v3`):

- Section 4.1, Lemma 4.2: `completeTripartiteGraph`, `completeTripartiteGraphCongr`,
  `completeTripartiteGraphIsoContractEdgeSubtype`, `completeTripartiteGraphIsoContractEdge`,
  `completeTripartiteGraphIsoJoinBot`, `rightStarEdges`,
  `completeTripartiteGraphIsoSupRightStar`.
- Section 4.1, Lemma 4.3, Equations (5) and (6):
  `acyclicOrientationCount_completeBipartiteGraph_sup_edge_deleteEdge`,
  `acyclicOrientationCount_completeBipartiteGraph_eq_deleteEdge_add_tripartite`.
- Section 4.1, Corollaries 4.4 and 4.5:
  `acyclicOrientationCount_completeBipartiteGraph_add_eq_sup_delete_add_tripartite`,
  `acyclicOrientationCount_completeBipartiteGraph_eq_sup_delete_add_tripartite_sub_int`,
  `acyclicOrientationCount_completeBipartiteGraph_eq_sup_delete_add_tripartite_sub`.
- Section 4.1, Theorem 4.1: `acyclicOrientationCount_mono`,
  `acyclicOrientationCount_tripartite_gt_bipartite`,
  `acyclicOrientationCount_completeBipartiteGraph_gt_sup_edge_deleteEdge`.
- Section 4.2, Theorem 4.6: `two_mul_acyclicOrientationCount_completeTripartiteGraph_one`,
  `acyclicOrientationCount_completeTripartiteGraph_one`,
  `acyclicOrientationCount_completeTripartiteGraph_one_succ`.
-/

public section

open SimpleGraph

namespace Papers.arxiv_1412_3685

universe u

/-! ### 1. Complete tripartite graphs and Lemma 4.2 isomorphisms -/

section TripartiteIsomorphisms

/-- Indexed family of three vertex parts for `completeMultipartiteGraph`. -/
abbrev triPart (α β γ : Type u) : Fin 3 → Type u
  | ⟨0, _⟩ => α
  | ⟨1, _⟩ => β
  | ⟨2, _⟩ => γ

/-- `Fintype` instance on each fiber of `triPart α β γ`. -/
scoped instance instFintypeTriPart {α β γ : Type u} [Fintype α] [Fintype β] [Fintype γ] :
    ∀ i : Fin 3, Fintype (triPart α β γ i)
  | ⟨0, _⟩ => ‹Fintype α›
  | ⟨1, _⟩ => ‹Fintype β›
  | ⟨2, _⟩ => ‹Fintype γ›

/-- The complete tripartite graph $K_{\alpha, \beta, \gamma}$ as a specialization of Mathlib's
canonical `SimpleGraph.completeMultipartiteGraph`. -/
abbrev completeTripartiteGraph (α β γ : Type u) :
    SimpleGraph (Σ i : Fin 3, triPart α β γ i) :=
  completeMultipartiteGraph (triPart α β γ)

/-- Graph isomorphism of `completeTripartiteGraph` induced by bijections on the three parts. -/
def completeTripartiteGraphCongr {α₁ β₁ γ₁ α₂ β₂ γ₂ : Type u}
    (e₁ : α₁ ≃ α₂) (e₂ : β₁ ≃ β₂) (e₃ : γ₁ ≃ γ₂) :
    completeTripartiteGraph α₁ β₁ γ₁ ≃g completeTripartiteGraph α₂ β₂ γ₂ where
  toFun
    | ⟨⟨0, h⟩, x⟩ => ⟨⟨0, h⟩, e₁ x⟩
    | ⟨⟨1, h⟩, y⟩ => ⟨⟨1, h⟩, e₂ y⟩
    | ⟨⟨2, h⟩, z⟩ => ⟨⟨2, h⟩, e₃ z⟩
  invFun
    | ⟨⟨0, h⟩, x⟩ => ⟨⟨0, h⟩, e₁.symm x⟩
    | ⟨⟨1, h⟩, y⟩ => ⟨⟨1, h⟩, e₂.symm y⟩
    | ⟨⟨2, h⟩, z⟩ => ⟨⟨2, h⟩, e₃.symm z⟩
  left_inv := by
    rintro ⟨⟨i, hi⟩, x⟩
    match i, hi, x with
    | 0, _, x => exact Sigma.ext rfl (heq_of_eq (e₁.symm_apply_apply x))
    | 1, _, y => exact Sigma.ext rfl (heq_of_eq (e₂.symm_apply_apply y))
    | 2, _, z => exact Sigma.ext rfl (heq_of_eq (e₃.symm_apply_apply z))
  right_inv := by
    rintro ⟨⟨i, hi⟩, x⟩
    match i, hi, x with
    | 0, _, x => exact Sigma.ext rfl (heq_of_eq (e₁.apply_symm_apply x))
    | 1, _, y => exact Sigma.ext rfl (heq_of_eq (e₂.apply_symm_apply y))
    | 2, _, z => exact Sigma.ext rfl (heq_of_eq (e₃.apply_symm_apply z))
  map_rel_iff' := by
    rintro ⟨⟨i, hi⟩, x⟩ ⟨⟨j, hj⟩, y⟩
    match i, hi, x, j, hj, y with
    | 0, _, _, 0, _, _ | 0, _, _, 1, _, _ | 0, _, _, 2, _, _
    | 1, _, _, 0, _, _ | 1, _, _, 1, _, _ | 1, _, _, 2, _, _
    | 2, _, _, 0, _, _ | 2, _, _, 1, _, _ | 2, _, _, 2, _, _ =>
      simp [completeTripartiteGraph]

/-- **Lemma 4.2, part 1 (subtype version)**: contracting the edge `s(Sum.inl a, Sum.inr b)` in
`completeBipartiteGraph α β` produces a graph isomorphic to
`completeTripartiteGraph {x : α // x ≠ a} {y : β // y ≠ b} PUnit`. -/
noncomputable def completeTripartiteGraphIsoContractEdgeSubtype {α β : Type u} (a : α) (b : β) :
    completeTripartiteGraph {x : α // x ≠ a} {y : β // y ≠ b} PUnit ≃g
      (completeBipartiteGraph α β).contractEdge s(Sum.inl a, Sum.inr b) := by
  classical
  let e : Sym2 (α ⊕ β) := s(Sum.inl a, Sum.inr b)
  let π := contractProj e
  have hπ_ab : π (Sum.inl a) = π (Sum.inr b) := contractProj_eq_iff.mpr (.inr rfl)
  let fwd : (Σ i : Fin 3, triPart {x : α // x ≠ a} {y : β // y ≠ b} PUnit i) →
      Quotient (edgeSetoid e)
    | ⟨⟨0, _⟩, x⟩ => π (Sum.inl x.1)
    | ⟨⟨1, _⟩, y⟩ => π (Sum.inr y.1)
    | ⟨⟨2, _⟩, _⟩ => π (Sum.inl a)
  let invRaw : α ⊕ β → Σ i : Fin 3, triPart {x : α // x ≠ a} {y : β // y ≠ b} PUnit i
    | Sum.inl x =>
        if hx : x = a then ⟨⟨2, by decide⟩, PUnit.unit⟩
        else ⟨⟨0, by decide⟩, ⟨x, hx⟩⟩
    | Sum.inr y =>
        if hy : y = b then ⟨⟨2, by decide⟩, PUnit.unit⟩
        else ⟨⟨1, by decide⟩, ⟨y, hy⟩⟩
  let inv : Quotient (edgeSetoid e) →
      Σ i : Fin 3, triPart {x : α // x ≠ a} {y : β // y ≠ b} PUnit i :=
    Quotient.lift invRaw fun u v huv ↦ by
      rcases huv with rfl | hpair
      · rfl
      · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [invRaw]
  have hleft : ∀ p, inv (fwd p) = p := by
    rintro ⟨⟨i, hi⟩, v⟩
    match i, hi, v with
    | 0, _, ⟨x, hx⟩ =>
      change invRaw (Sum.inl x) = _
      simp [invRaw, hx]
    | 1, _, ⟨y, hy⟩ =>
      change invRaw (Sum.inr y) = _
      simp [invRaw, hy]
    | 2, _, PUnit.unit =>
      change invRaw (Sum.inl a) = _
      simp [invRaw]
  have hright : ∀ c, fwd (inv c) = c := fun c ↦ by
    obtain ⟨v, rfl⟩ := Quotient.exists_rep c
    rcases v with x | y
    · change fwd (invRaw (Sum.inl x)) = π (Sum.inl x)
      by_cases hx : x = a
      · subst hx; simp [invRaw, fwd]
      · simp [invRaw, hx, fwd]
    · change fwd (invRaw (Sum.inr y)) = π (Sum.inr y)
      by_cases hy : y = b
      · subst hy; simpa [invRaw, fwd] using hπ_ab
      · simp [invRaw, hy, fwd]
  have hne_inl_a : ∀ {x : α}, x ≠ a → π (Sum.inl x) ≠ π (Sum.inl a) := fun {x} hx h ↦ by
    rcases contractProj_eq_iff.mp h with h1 | hpair
    · exact hx (Sum.inl.inj h1)
    · rcases Sym2.eq_iff.mp hpair with ⟨_, h2⟩ | ⟨h1, _⟩
      · nomatch h2
      · nomatch h1
  have hne_inr_b : ∀ {y : β}, y ≠ b → π (Sum.inr y) ≠ π (Sum.inl a) := fun {y} hy h ↦ by
    rw [hπ_ab] at h
    rcases contractProj_eq_iff.mp h with h1 | hpair
    · exact hy (Sum.inr.inj h1)
    · rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨_, h2⟩
      · nomatch h1
      · nomatch h2
  have hne_inl_inr : ∀ {x : α} {y : β}, x ≠ a → y ≠ b → π (Sum.inl x) ≠ π (Sum.inr y) :=
    fun {x y} hx _ h ↦ by
      rcases contractProj_eq_iff.mp h with h1 | hpair
      · nomatch h1
      · rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hx (Sum.inl.inj h1)
        · nomatch h1
  have hpre_inl : ∀ {x : α}, x ≠ a → ∀ w, π w = π (Sum.inl x) → w = Sum.inl x :=
    fun {x} hx w h ↦ by
      rcases contractProj_eq_iff.mp h with rfl | hpair
      · rfl
      · rcases Sym2.eq_iff.mp hpair with ⟨_, h2⟩ | ⟨_, h2⟩
        · nomatch h2
        · exact False.elim (hx (Sum.inl.inj h2))
  have hpre_inr : ∀ {y : β}, y ≠ b → ∀ w, π w = π (Sum.inr y) → w = Sum.inr y :=
    fun {y} hy w h ↦ by
      rcases contractProj_eq_iff.mp h with rfl | hpair
      · rfl
      · rcases Sym2.eq_iff.mp hpair with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact False.elim (hy (Sum.inr.inj h2))
        · nomatch h2
  refine ⟨⟨fwd, inv, hleft, hright⟩, ?_⟩
  rintro ⟨⟨i, hi⟩, u⟩ ⟨⟨j, hj⟩, v⟩
  match i, hi, u, j, hj, v with
  | 0, _, ⟨x₁, hx₁⟩, 0, _, ⟨x₂, hx₂⟩ =>
    simp only [Equiv.coe_fn_mk, fwd, completeTripartiteGraph, completeMultipartiteGraph, comap_adj,
      top_adj, ne_eq, not_true_eq_false, contractEdge_adj_iff, iff_false, not_and, not_exists]
    intro _ w₁ w₂ hadj hw₁ hw₂
    rw [hpre_inl hx₁ w₁ hw₁, hpre_inl hx₂ w₂ hw₂] at hadj
    simp at hadj
  | 1, _, ⟨y₁, hy₁⟩, 1, _, ⟨y₂, hy₂⟩ =>
    simp only [Equiv.coe_fn_mk, fwd, completeTripartiteGraph, completeMultipartiteGraph, comap_adj,
      top_adj, ne_eq, not_true_eq_false, contractEdge_adj_iff, iff_false, not_and, not_exists]
    intro _ w₁ w₂ hadj hw₁ hw₂
    rw [hpre_inr hy₁ w₁ hw₁, hpre_inr hy₂ w₂ hw₂] at hadj
    simp at hadj
  | 2, _, _, 2, _, _ =>
    simp only [Equiv.coe_fn_mk, fwd, completeTripartiteGraph, completeMultipartiteGraph, comap_adj,
      top_adj, ne_eq, not_true_eq_false, contractEdge_adj_iff, false_and]
  | 0, _, ⟨x, hx⟩, 1, _, ⟨y, hy⟩ =>
    refine iff_of_true ?_ (by simp [completeTripartiteGraph, completeMultipartiteGraph])
    exact contractEdge_adj_iff.mpr ⟨hne_inl_inr hx hy, Sum.inl x, Sum.inr y, by simp, rfl, rfl⟩
  | 1, _, ⟨y, hy⟩, 0, _, ⟨x, hx⟩ =>
    refine iff_of_true ?_ (by simp [completeTripartiteGraph, completeMultipartiteGraph])
    exact contractEdge_adj_iff.mpr
      ⟨(hne_inl_inr hx hy).symm, Sum.inr y, Sum.inl x, by simp, rfl, rfl⟩
  | 0, _, ⟨x, hx⟩, 2, _, _ =>
    refine iff_of_true ?_ (by simp [completeTripartiteGraph, completeMultipartiteGraph])
    exact contractEdge_adj_iff.mpr ⟨hne_inl_a hx, Sum.inl x, Sum.inr b, by simp, rfl, hπ_ab.symm⟩
  | 2, _, _, 0, _, ⟨x, hx⟩ =>
    refine iff_of_true ?_ (by simp [completeTripartiteGraph, completeMultipartiteGraph])
    exact contractEdge_adj_iff.mpr
      ⟨(hne_inl_a hx).symm, Sum.inr b, Sum.inl x, by simp, hπ_ab.symm, rfl⟩
  | 1, _, ⟨y, hy⟩, 2, _, _ =>
    refine iff_of_true ?_ (by simp [completeTripartiteGraph, completeMultipartiteGraph])
    exact contractEdge_adj_iff.mpr ⟨hne_inr_b hy, Sum.inr y, Sum.inl a, by simp, rfl, rfl⟩
  | 2, _, _, 1, _, ⟨y, hy⟩ =>
    refine iff_of_true ?_ (by simp [completeTripartiteGraph, completeMultipartiteGraph])
    exact contractEdge_adj_iff.mpr ⟨(hne_inr_b hy).symm, Sum.inl a, Sum.inr y, by simp, rfl, rfl⟩

/-- **Lemma 4.2, part 1 (`Fin` version)**: for any edge `e` of `K_{n₁ + 1, n₂ + 1}`,
`K_{n₁, n₂, 1} ≃g K_{n₁ + 1, n₂ + 1} / e`. -/
noncomputable def completeTripartiteGraphIsoContractEdge (n₁ n₂ : ℕ)
    {e : Sym2 (Fin (n₁ + 1) ⊕ Fin (n₂ + 1))}
    (he : e ∈ (completeBipartiteGraph (Fin (n₁ + 1)) (Fin (n₂ + 1))).edgeSet) :
    completeTripartiteGraph (Fin n₁) (Fin n₂) (Fin 1) ≃g
      (completeBipartiteGraph (Fin (n₁ + 1)) (Fin (n₂ + 1))).contractEdge e := by
  classical
  have hex : ∃ (a : Fin (n₁ + 1)) (b : Fin (n₂ + 1)), e = s(Sum.inl a, Sum.inr b) := by
    induction e with | h u v =>
      have hadj : (completeBipartiteGraph (Fin (n₁ + 1)) (Fin (n₂ + 1))).Adj u v :=
        (completeBipartiteGraph _ _).mem_edgeSet.mp he
      rcases u with a | b <;> rcases v with a' | b'
      · simp at hadj
      · exact ⟨a, b', rfl⟩
      · exact ⟨a', b, Sym2.eq_swap⟩
      · simp at hadj
  let a := hex.choose
  let b := hex.choose_spec.choose
  have hab : e = s(Sum.inl a, Sum.inr b) := hex.choose_spec.choose_spec
  have hca : Fintype.card {x : Fin (n₁ + 1) // x ≠ a} = n₁ := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    omega
  have hcb : Fintype.card {y : Fin (n₂ + 1) // y ≠ b} = n₂ := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    omega
  let ea : Fin n₁ ≃ {x : Fin (n₁ + 1) // x ≠ a} := (Fintype.equivFinOfCardEq hca).symm
  let eb : Fin n₂ ≃ {y : Fin (n₂ + 1) // y ≠ b} := (Fintype.equivFinOfCardEq hcb).symm
  let ec : Fin 1 ≃ PUnit :=
    { toFun := fun _ ↦ PUnit.unit
      invFun := fun _ ↦ 0
      left_inv := fun x ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ rfl }
  have hiso := (completeTripartiteGraphCongr ea eb ec).trans
    (completeTripartiteGraphIsoContractEdgeSubtype a b)
  exact hab ▸ hiso

/-- **Lemma 4.2, part 2**: `K_{α, β, γ}` is isomorphic to the complete graph join
`(completeBipartiteGraph α β).join (⊥ : SimpleGraph γ)` (in particular $K_{n_1, n_2, 1} \cong
K_{n_1, n_2} + N_1$). -/
def completeTripartiteGraphIsoJoinBot (α β γ : Type u) :
    completeTripartiteGraph α β γ ≃g (completeBipartiteGraph α β).join (⊥ : SimpleGraph γ) where
  toFun
    | ⟨⟨0, _⟩, x⟩ => Sum.inl (Sum.inl x)
    | ⟨⟨1, _⟩, y⟩ => Sum.inl (Sum.inr y)
    | ⟨⟨2, _⟩, z⟩ => Sum.inr z
  invFun
    | Sum.inl (Sum.inl x) => ⟨⟨0, by decide⟩, x⟩
    | Sum.inl (Sum.inr y) => ⟨⟨1, by decide⟩, y⟩
    | Sum.inr z => ⟨⟨2, by decide⟩, z⟩
  left_inv := by
    rintro ⟨⟨i, hi⟩, x⟩
    match i, hi, x with
    | 0, _, _ | 1, _, _ | 2, _, _ => rfl
  right_inv := by
    rintro ((x | y) | z) <;> rfl
  map_rel_iff' := by
    rintro ⟨⟨i, hi⟩, x⟩ ⟨⟨j, hj⟩, y⟩
    match i, hi, x, j, hj, y with
    | 0, _, _, 0, _, _ | 0, _, _, 1, _, _ | 0, _, _, 2, _, _
    | 1, _, _, 0, _, _ | 1, _, _, 1, _, _ | 1, _, _, 2, _, _
    | 2, _, _, 0, _, _ | 2, _, _, 1, _, _ | 2, _, _, 2, _, _ =>
      simp [completeTripartiteGraph]

/-- The edge set $E_2 = \{\{v, w\} \mid v \in V_2\}$ inside the second part of `K_{n₁, n₂ + 1}`,
where $w = \mathrm{Fin.last}\, n_2$. -/
@[expose]
def rightStarEdges (n₁ n₂ : ℕ) : Set (Sym2 (Fin n₁ ⊕ Fin (n₂ + 1))) :=
  {e | ∃ v : Fin n₂, e = s(Sum.inr v.castSucc, Sum.inr (Fin.last n₂))}

/-- **Lemma 4.2, part 3**: `K_{n₁, n₂, 1}` is isomorphic to `K_{n₁, n₂ + 1} ∪ E₂`, where `E₂`
joins the distinguished vertex `Sum.inr (Fin.last n₂)` to every other vertex in the right part. -/
def completeTripartiteGraphIsoSupRightStar (n₁ n₂ : ℕ) :
    completeTripartiteGraph (Fin n₁) (Fin n₂) (Fin 1) ≃g
      completeBipartiteGraph (Fin n₁) (Fin (n₂ + 1)) ⊔
        SimpleGraph.fromEdgeSet (rightStarEdges n₁ n₂) where
  toFun
    | ⟨⟨0, _⟩, x⟩ => Sum.inl x
    | ⟨⟨1, _⟩, y⟩ => Sum.inr y.castSucc
    | ⟨⟨2, _⟩, _⟩ => Sum.inr (Fin.last n₂)
  invFun
    | Sum.inl x => ⟨⟨0, by decide⟩, x⟩
    | Sum.inr z =>
        if h : z.1 < n₂ then ⟨⟨1, by decide⟩, ⟨z.1, h⟩⟩
        else ⟨⟨2, by decide⟩, 0⟩
  left_inv := by
    rintro ⟨⟨i, hi⟩, x⟩
    match i, hi, x with
    | 0, _, _ => rfl
    | 1, _, y =>
      have hy : y.1 < n₂ := y.isLt
      simp [hy]
    | 2, _, z =>
      have hz0 : z = 0 := Subsingleton.elim z 0
      subst hz0
      simp
  right_inv := by
    rintro (x | z)
    · rfl
    · by_cases h : z.1 < n₂
      · simp only [h, ↓reduceDIte, Sum.inr.injEq]
        ext; rfl
      · simp only [h, ↓reduceDIte, Sum.inr.injEq]
        ext; simp only [Fin.val_last]; omega
  map_rel_iff' := by
    rintro ⟨⟨i, hi⟩, x⟩ ⟨⟨j, hj⟩, y⟩
    match i, hi, x, j, hj, y with
    | 0, _, x, 0, _, y =>
      simp only [Equiv.coe_fn_mk, sup_adj, completeBipartiteGraph_adj, Sum.isLeft_inl,
        Sum.isRight_inl, Bool.false_eq_true, and_false, false_and, or_self, false_or,
        fromEdgeSet_adj, rightStarEdges, Set.mem_ofPred_eq, completeTripartiteGraph,
        completeMultipartiteGraph, comap_adj, top_adj, ne_eq, not_true_eq_false, iff_false,
        not_and]
      rintro ⟨v, hv⟩ _
      rcases Sym2.eq_iff.mp hv with ⟨h1, _⟩ | ⟨h1, _⟩ <;> nomatch h1
    | 0, _, _, 1, _, _ | 0, _, _, 2, _, _ | 1, _, _, 0, _, _ | 2, _, _, 0, _, _ =>
      simp [completeTripartiteGraph, completeMultipartiteGraph]
    | 1, _, x, 1, _, y =>
      simp only [Equiv.coe_fn_mk, sup_adj, completeBipartiteGraph_adj, Sum.isLeft_inr,
        Sum.isRight_inr, Bool.false_eq_true, and_false, false_and, or_self, false_or,
        fromEdgeSet_adj, rightStarEdges, Set.mem_ofPred_eq, completeTripartiteGraph,
        completeMultipartiteGraph, comap_adj, top_adj, ne_eq, not_true_eq_false, iff_false,
        not_and]
      rintro ⟨v, hv⟩ _
      rcases Sym2.eq_iff.mp hv with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Fin.castSucc_ne_last y (Sum.inr.inj h2)
      · exact Fin.castSucc_ne_last x (Sum.inr.inj h1)
    | 1, _, x, 2, _, _ =>
      refine iff_of_true ?_ (by simp [completeTripartiteGraph, completeMultipartiteGraph])
      exact Or.inr ⟨⟨x, rfl⟩, fun h ↦ Fin.castSucc_ne_last x (Sum.inr.inj h)⟩
    | 2, _, _, 1, _, y =>
      refine iff_of_true ?_ (by simp [completeTripartiteGraph, completeMultipartiteGraph])
      exact Or.inr ⟨⟨y, Sym2.eq_swap⟩, fun h ↦ Fin.castSucc_ne_last y (Sum.inr.inj h.symm)⟩
    | 2, _, _, 2, _, _ =>
      simp [completeTripartiteGraph, completeMultipartiteGraph]

end TripartiteIsomorphisms

/-! ### 2. Lemma 4.3 (Equations (5)–(6)), Corollaries 4.4–4.5, and Theorem 4.1 -/

section LocalOptimality

/-- Contracting an intra-part edge `e₁ = s(Sum.inl a₁, Sum.inl a₂)` (`a₁ ≠ a₂`) in
`K_{α, β} - s(Sum.inl a₁, Sum.inr b)` yields the exact same graph as contracting `e₁` in
`K_{α, β}` because `Sum.inl a₂` remains adjacent to `Sum.inr b`. -/
private lemma contractEdge_deleteEdges_eq_contractEdge {α β : Type*} {a₁ a₂ : α} (hne : a₁ ≠ a₂)
    (b : β) :
    ((completeBipartiteGraph α β).deleteEdges {s(Sum.inl a₁, Sum.inr b)}).contractEdge
        s(Sum.inl a₁, Sum.inl a₂) =
      (completeBipartiteGraph α β).contractEdge s(Sum.inl a₁, Sum.inl a₂) := by
  let π := contractProj (s(Sum.inl a₁, Sum.inl a₂) : Sym2 (α ⊕ β))
  have hπ12 : π (Sum.inl a₁) = π (Sum.inl a₂) := contractProj_eq_iff.mpr (.inr rfl)
  ext c₁ c₂
  simp only [contractEdge_adj_iff, deleteEdges_adj, Set.mem_singleton_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨x, y, ⟨hxy, _⟩, hx, hy⟩ ↦ ⟨x, y, hxy, hx, hy⟩, ?_⟩
  rintro ⟨x, y, hxy, hx, hy⟩
  by_cases hp : s(x, y) = s(Sum.inl a₁, Sum.inr b)
  · rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨Sum.inl a₂, Sum.inr b, ⟨by simp, ?_⟩, hπ12.symm.trans hx, hy⟩
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hne.symm (Sum.inl.inj h1)
      · nomatch h1
    · refine ⟨Sum.inr b, Sum.inl a₂, ⟨by simp, ?_⟩, hx, hπ12.symm.trans hy⟩
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · nomatch h1
      · exact hne.symm (Sum.inl.inj h2)
  · exact ⟨x, y, ⟨hxy, hp⟩, hx, hy⟩

/-- Commutation of adding an intra-part edge `e₁` and deleting a cross-part edge `e` in
`completeBipartiteGraph α β`. -/
private lemma sup_fromEdgeSet_deleteEdges_eq {α β : Type*} (a₁ a₂ : α) (b : β) :
    (completeBipartiteGraph α β ⊔ fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).deleteEdges
        {s(Sum.inl a₁, Sum.inr b)} =
      (completeBipartiteGraph α β).deleteEdges {s(Sum.inl a₁, Sum.inr b)} ⊔
        fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)} := by
  ext x y
  simp only [deleteEdges_adj, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨h | h, hne⟩
    · exact .inl ⟨h, hne⟩
    · exact .inr h
  · rintro (⟨h, hne⟩ | ⟨hp, hxy⟩)
    · exact ⟨.inl h, hne⟩
    · refine ⟨.inr ⟨hp, hxy⟩, fun hbad ↦ ?_⟩
      have heq := hp.symm.trans hbad
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · nomatch h2
      · nomatch h1

/-- **Lemma 4.3, Equation (5)**: for `n₁ ≥ 2`, distinct `a₁ ≠ a₂ : Fin n₁`, and `b : Fin n₂`,
letting `e₁ = {a₁, a₂}` and `e = {a₁, b}`,
`a(K_{n₁, n₂} + e₁ - e) = a(K_{n₁, n₂} - e) + a(K_{n₁ - 1, n₂})`. -/
theorem acyclicOrientationCount_completeBipartiteGraph_sup_edge_deleteEdge (n₁ n₂ : ℕ)
    (hn₁ : 1 < n₁) {a₁ a₂ : Fin n₁} (hne : a₁ ≠ a₂) (b : Fin n₂) :
    ((completeBipartiteGraph (Fin n₁) (Fin n₂) ⊔
        fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).deleteEdges
          {s(Sum.inl a₁, Sum.inr b)}).acyclicOrientationCount =
      ((completeBipartiteGraph (Fin n₁) (Fin n₂)).deleteEdges
        {s(Sum.inl a₁, Sum.inr b)}).acyclicOrientationCount +
        (completeBipartiteGraph (Fin (n₁ - 1)) (Fin n₂)).acyclicOrientationCount := by
  rw [sup_fromEdgeSet_deleteEdges_eq]
  have hne_sum : (Sum.inl a₁ : Fin n₁ ⊕ Fin n₂) ≠ Sum.inl a₂ := fun h ↦ hne (Sum.inl.inj h)
  have hnot : ¬ ((completeBipartiteGraph (Fin n₁) (Fin n₂)).deleteEdges
      {s(Sum.inl a₁, Sum.inr b)}).Adj (Sum.inl a₁) (Sum.inl a₂) := by simp
  rw [acyclicOrientationCount_sup_fromEdgeSet_singleton hne_sum hnot,
    contractEdge_deleteEdges_eq_contractEdge hne b,
    (completeBipartiteGraphContractInlFinIso n₁ n₂ hn₁ hne).acyclicOrientationCount_eq]

/-- **Lemma 4.3, Equation (6)**: for `1 ≤ n₁`, `1 ≤ n₂`, and any edge `e` of `K_{n₁, n₂}`,
`a(K_{n₁, n₂}) = a(K_{n₁, n₂} - e) + a(K_{n₁ - 1, n₂ - 1, 1})`. -/
theorem acyclicOrientationCount_completeBipartiteGraph_eq_deleteEdge_add_tripartite {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) {e : Sym2 (Fin n₁ ⊕ Fin n₂)}
    (he : e ∈ (completeBipartiteGraph (Fin n₁) (Fin n₂)).edgeSet) :
    (completeBipartiteGraph (Fin n₁) (Fin n₂)).acyclicOrientationCount =
      ((completeBipartiteGraph (Fin n₁) (Fin n₂)).deleteEdges {e}).acyclicOrientationCount +
        (completeTripartiteGraph (Fin (n₁ - 1)) (Fin (n₂ - 1))
          (Fin 1)).acyclicOrientationCount := by
  obtain ⟨m₁, rfl⟩ := Nat.exists_eq_add_of_le' hn₁
  obtain ⟨m₂, rfl⟩ := Nat.exists_eq_add_of_le' hn₂
  rw [acyclicOrientationCount_eq_deleteEdges_add_contractEdge_of_mem_edgeSet he,
    ← (completeTripartiteGraphIsoContractEdge m₁ m₂ he).acyclicOrientationCount_eq]
  rfl

/-- **Corollaries 4.4 and 4.5 (additive `ℕ` form)**: for `n₁ ≥ 2`, `n₂ ≥ 1`, distinct
`a₁ ≠ a₂ : Fin n₁`, and `b : Fin n₂`,
`a(K_{n₁, n₂}) + a(K_{n₁ - 1, n₂}) = a(K_{n₁, n₂} + e₁ - e) + a(K_{n₁ - 1, n₂ - 1, 1})`. -/
theorem acyclicOrientationCount_completeBipartiteGraph_add_eq_sup_delete_add_tripartite
    {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 1 ≤ n₂) {a₁ a₂ : Fin n₁} (hne : a₁ ≠ a₂) (b : Fin n₂) :
    (completeBipartiteGraph (Fin n₁) (Fin n₂)).acyclicOrientationCount +
        (completeBipartiteGraph (Fin (n₁ - 1)) (Fin n₂)).acyclicOrientationCount =
      ((completeBipartiteGraph (Fin n₁) (Fin n₂) ⊔
          fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).deleteEdges
            {s(Sum.inl a₁, Sum.inr b)}).acyclicOrientationCount +
        (completeTripartiteGraph (Fin (n₁ - 1)) (Fin (n₂ - 1))
          (Fin 1)).acyclicOrientationCount := by
  have he : s(Sum.inl a₁, Sum.inr b) ∈ (completeBipartiteGraph (Fin n₁) (Fin n₂)).edgeSet := by
    simp
  have h5 := acyclicOrientationCount_completeBipartiteGraph_sup_edge_deleteEdge n₁ n₂ (by omega)
    hne b
  have h6 := acyclicOrientationCount_completeBipartiteGraph_eq_deleteEdge_add_tripartite
    (by omega : 1 ≤ n₁) hn₂ he
  omega

/-- **Corollaries 4.4 and 4.5 (integer difference form)**: for `n₁ ≥ 2`, `n₂ ≥ 2`,
`a(K_{n₁, n₂}) = a(K_{n₁, n₂} + e₁ - e) + a(K_{n₁ - 1, n₂ - 1, 1}) - a(K_{n₁ - 1, n₂})`. -/
theorem acyclicOrientationCount_completeBipartiteGraph_eq_sup_delete_add_tripartite_sub_int
    {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) {a₁ a₂ : Fin n₁} (hne : a₁ ≠ a₂) (b : Fin n₂) :
    ((completeBipartiteGraph (Fin n₁) (Fin n₂)).acyclicOrientationCount : ℤ) =
      (((completeBipartiteGraph (Fin n₁) (Fin n₂) ⊔
          fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).deleteEdges
            {s(Sum.inl a₁, Sum.inr b)}).acyclicOrientationCount : ℤ) +
        ((completeTripartiteGraph (Fin (n₁ - 1)) (Fin (n₂ - 1))
          (Fin 1)).acyclicOrientationCount : ℤ) -
        ((completeBipartiteGraph (Fin (n₁ - 1)) (Fin n₂)).acyclicOrientationCount : ℤ) := by
  have h := congrArg (Nat.cast (R := ℤ))
    (acyclicOrientationCount_completeBipartiteGraph_add_eq_sup_delete_add_tripartite
      hn₁ (by omega) hne b)
  push_cast at h
  linarith

private lemma acyclicOrientationCount_mono_aux (m : ℕ) :
    ∀ {V : Type*} [Finite V] {H G : SimpleGraph V}, H ≤ G →
      (G.edgeSet \ H.edgeSet).ncard ≤ m →
      H.acyclicOrientationCount ≤ G.acyclicOrientationCount := by
  induction m with
  | zero =>
    intro V _ H G hle hcard
    have hzero : (G.edgeSet \ H.edgeSet).ncard = 0 := Nat.eq_zero_of_le_zero hcard
    have hempty : G.edgeSet \ H.edgeSet = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite _)).mp hzero
    have heq : H = G := by
      ext u v
      refine ⟨fun huv ↦ hle huv, fun huv ↦ ?_⟩
      by_contra hnot
      have hmem : s(u, v) ∈ G.edgeSet \ H.edgeSet :=
        ⟨G.mem_edgeSet.mpr huv, fun h ↦ hnot (H.mem_edgeSet.mp h)⟩
      rw [hempty] at hmem
      exact hmem
    rw [heq]
  | succ m ih =>
    intro V _ H G hle hcard
    rcases (G.edgeSet \ H.edgeSet).eq_empty_or_nonempty with hempty | ⟨e, he⟩
    · exact ih hle (by simp [hempty])
    · have heG : e ∈ G.edgeSet := he.1
      have heH : e ∉ H.edgeSet := he.2
      have hle' : H ≤ G.deleteEdges {e} := by
        intro u v huv
        rw [deleteEdges_adj, Set.mem_singleton_iff]
        refine ⟨hle huv, fun hpair ↦ heH (hpair ▸ H.mem_edgeSet.mpr huv)⟩
      have hdiff_eq : (G.deleteEdges {e}).edgeSet \ H.edgeSet = (G.edgeSet \ H.edgeSet) \ {e} := by
        ext x
        simp only [Set.mem_sdiff, edgeSet_deleteEdges, Set.mem_singleton_iff]
        tauto
      have hcard' : ((G.deleteEdges {e}).edgeSet \ H.edgeSet).ncard ≤ m := by
        rw [hdiff_eq]
        have hsum := Set.ncard_sdiff_add_ncard_of_subset
          (Set.singleton_subset_iff.mpr he) (Set.toFinite (G.edgeSet \ H.edgeSet))
        rw [Set.ncard_singleton] at hsum
        omega
      have hdc := acyclicOrientationCount_eq_deleteEdges_add_contractEdge_of_mem_edgeSet heG
      have hih := ih hle' hcard'
      omega

/-- Edge-inclusion monotonicity of `SimpleGraph.acyclicOrientationCount`: adding edges to a finite
simple graph never decreases its number of acyclic orientations. -/
theorem acyclicOrientationCount_mono {V : Type*} [Finite V] {H G : SimpleGraph V} (hle : H ≤ G) :
    H.acyclicOrientationCount ≤ G.acyclicOrientationCount :=
  acyclicOrientationCount_mono_aux (G.edgeSet \ H.edgeSet).ncard hle le_rfl

/-- Strict comparison `a(K_{n₁, n₂}) < a(K_{n₁, n₂ - 1, 1})` for every `n₁ : ℕ` and `n₂ ≥ 2`
(key step in the proof of Theorem 4.1). -/
theorem acyclicOrientationCount_tripartite_gt_bipartite {n₁ n₂ : ℕ} (hn₂ : 2 ≤ n₂) :
    (completeBipartiteGraph (Fin n₁) (Fin n₂)).acyclicOrientationCount <
      (completeTripartiteGraph (Fin n₁) (Fin (n₂ - 1)) (Fin 1)).acyclicOrientationCount := by
  obtain ⟨m, rfl⟩ : ∃ m, n₂ = m + 1 := ⟨n₂ - 1, by omega⟩
  have hm : 0 < m := by omega
  let v₀ : Fin m := ⟨0, hm⟩
  let e₂ : Sym2 (Fin n₁ ⊕ Fin (m + 1)) := s(Sum.inr v₀.castSucc, Sum.inr (Fin.last m))
  have he₂_mem : e₂ ∈ rightStarEdges n₁ m := ⟨v₀, rfl⟩
  have hle : completeBipartiteGraph (Fin n₁) (Fin (m + 1)) ⊔ fromEdgeSet {e₂} ≤
      completeBipartiteGraph (Fin n₁) (Fin (m + 1)) ⊔ fromEdgeSet (rightStarEdges n₁ m) :=
    sup_le_sup_left (fromEdgeSet_mono (Set.singleton_subset_iff.mpr he₂_mem)) _
  have hmono := acyclicOrientationCount_mono hle
  rw [← (completeTripartiteGraphIsoSupRightStar n₁ m).acyclicOrientationCount_eq] at hmono
  have hne : (Sum.inr v₀.castSucc : Fin n₁ ⊕ Fin (m + 1)) ≠ Sum.inr (Fin.last m) := fun h ↦
    Fin.castSucc_ne_last v₀ (Sum.inr.inj h)
  have hnot : ¬ (completeBipartiteGraph (Fin n₁) (Fin (m + 1))).Adj
      (Sum.inr v₀.castSucc) (Sum.inr (Fin.last m)) := by simp
  have hadd := acyclicOrientationCount_sup_fromEdgeSet_singleton hne hnot
  have hpos : 0 < ((completeBipartiteGraph (Fin n₁) (Fin (m + 1))).contractEdge
      s(Sum.inr v₀.castSucc, Sum.inr (Fin.last m))).acyclicOrientationCount :=
    acyclicOrientationCount_pos _
  dsimp only [e₂] at hmono
  change (completeBipartiteGraph (Fin n₁) (Fin (m + 1))).acyclicOrientationCount <
    (completeTripartiteGraph (Fin n₁) (Fin m) (Fin 1)).acyclicOrientationCount
  omega

/-- **Corollaries 4.4 and 4.5 (natural-number subtraction form)**: for `n₁ ≥ 2`, `n₂ ≥ 2`,
`a(K_{n₁, n₂}) = a(K_{n₁, n₂} + e₁ - e) + (a(K_{n₁ - 1, n₂ - 1, 1}) - a(K_{n₁ - 1, n₂}))`. -/
theorem acyclicOrientationCount_completeBipartiteGraph_eq_sup_delete_add_tripartite_sub
    {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) {a₁ a₂ : Fin n₁} (hne : a₁ ≠ a₂) (b : Fin n₂) :
    (completeBipartiteGraph (Fin n₁) (Fin n₂)).acyclicOrientationCount =
      ((completeBipartiteGraph (Fin n₁) (Fin n₂) ⊔
          fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).deleteEdges
            {s(Sum.inl a₁, Sum.inr b)}).acyclicOrientationCount +
        ((completeTripartiteGraph (Fin (n₁ - 1)) (Fin (n₂ - 1)) (Fin 1)).acyclicOrientationCount -
          (completeBipartiteGraph (Fin (n₁ - 1)) (Fin n₂)).acyclicOrientationCount) := by
  have hadd := acyclicOrientationCount_completeBipartiteGraph_add_eq_sup_delete_add_tripartite
    hn₁ (by omega) hne b
  have hlt := acyclicOrientationCount_tripartite_gt_bipartite (n₁ := n₁ - 1) hn₂
  omega

/-- **Theorem 4.1 (Local optimality of complete bipartite graphs)**: for all `n₁ ≥ 2`, `n₂ ≥ 2`,
any distinct `a₁ ≠ a₂ : Fin n₁`, and any `b : Fin n₂`, letting `e₁ = {a₁, a₂}` and `e = {a₁, b}`,
`a(K_{n₁, n₂} + e₁ - e) < a(K_{n₁, n₂})`. -/
theorem acyclicOrientationCount_completeBipartiteGraph_gt_sup_edge_deleteEdge {n₁ n₂ : ℕ}
    (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) {a₁ a₂ : Fin n₁} (hne : a₁ ≠ a₂) (b : Fin n₂) :
    ((completeBipartiteGraph (Fin n₁) (Fin n₂) ⊔
        fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).deleteEdges
          {s(Sum.inl a₁, Sum.inr b)}).acyclicOrientationCount <
      (completeBipartiteGraph (Fin n₁) (Fin n₂)).acyclicOrientationCount := by
  have hadd := acyclicOrientationCount_completeBipartiteGraph_add_eq_sup_delete_add_tripartite
    hn₁ (by omega) hne b
  have hlt := acyclicOrientationCount_tripartite_gt_bipartite (n₁ := n₁ - 1) hn₂
  omega

end LocalOptimality

/-! ### 3. Theorem 4.6: Exact formula for $a(K_{n_1 - 1, n_2 - 1, 1}) = X / 2$ -/

section TripartiteEnumeration

/-- **Theorem 4.6 (integer doubled form)**: for all `1 ≤ n₁` and `1 ≤ n₂`,
`2 * a(K_{n₁ - 1, n₂ - 1, 1}) = bipartiteEdgeFlipFormula n₁ n₂`. -/
theorem two_mul_acyclicOrientationCount_completeTripartiteGraph_one {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    2 * ((completeTripartiteGraph (Fin (n₁ - 1)) (Fin (n₂ - 1))
        (Fin 1)).acyclicOrientationCount : ℤ) =
      bipartiteEdgeFlipFormula n₁ n₂ := by
  let a : Fin n₁ := ⟨0, by omega⟩
  let b : Fin n₂ := ⟨0, by omega⟩
  have he : s(Sum.inl a, Sum.inr b) ∈ (completeBipartiteGraph (Fin n₁) (Fin n₂)).edgeSet := by
    simp
  have h6 := congrArg (Nat.cast (R := ℤ))
    (acyclicOrientationCount_completeBipartiteGraph_eq_deleteEdge_add_tripartite hn₁ hn₂ he)
  have hdel := two_mul_acyclicOrientationCount_completeBipartiteGraph_deleteEdge n₁ n₂ he
  push_cast at h6
  linarith

/-- **Theorem 4.6 (exact rational formula)**: for all `1 ≤ n₁` and `1 ≤ n₂`,
`a(K_{n₁ - 1, n₂ - 1, 1}) = X / 2`, where `X = bipartiteEdgeFlipFormula n₁ n₂`. -/
theorem acyclicOrientationCount_completeTripartiteGraph_one {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    ((completeTripartiteGraph (Fin (n₁ - 1)) (Fin (n₂ - 1))
        (Fin 1)).acyclicOrientationCount : ℚ) =
      (bipartiteEdgeFlipFormula n₁ n₂ : ℚ) / 2 := by
  have h := congrArg (Int.cast (R := ℚ))
    (two_mul_acyclicOrientationCount_completeTripartiteGraph_one hn₁ hn₂)
  push_cast at h
  linarith

/-- **Theorem 4.6 (successor-indexed form)**: for all `n₁ n₂ : ℕ`,
`a(K_{n₁, n₂, 1}) = bipartiteEdgeFlipFormula (n₁ + 1) (n₂ + 1) / 2`. -/
theorem acyclicOrientationCount_completeTripartiteGraph_one_succ (n₁ n₂ : ℕ) :
    ((completeTripartiteGraph (Fin n₁) (Fin n₂) (Fin 1)).acyclicOrientationCount : ℚ) =
      (bipartiteEdgeFlipFormula (n₁ + 1) (n₂ + 1) : ℚ) / 2 := by
  simpa using acyclicOrientationCount_completeTripartiteGraph_one (n₁ := n₁ + 1) (n₂ := n₂ + 1)
    (Nat.succ_pos n₁) (Nat.succ_pos n₂)

end TripartiteEnumeration

end Papers.arxiv_1412_3685
