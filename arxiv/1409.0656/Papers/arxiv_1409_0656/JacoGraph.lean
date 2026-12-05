module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok and Vivian Mukungunugwa,
   "A note on the number of edges of the Jaco Graph, $J_n(1), n \in \mathbb{N}$",
   arXiv:1409.0656 (v1), https://arxiv.org/abs/1409.0656. Original paper copyright (c) 2014
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode,
   Sections 5-6). Modifications: mathematical statements and proofs translated and
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic

/-!
# Infinite and Finite Order-1 Jaco Graphs

This module formalizes the infinite order-1 Jaco graph $J_\infty(1)$ as a genuine directed graph on
positive natural numbers (`Digraph ℕ+`) and the family of finite order-1 Jaco graphs $J_n(1)$ on
`Fin n` (`Digraph (Fin n)`), together with their vertex indegrees, outdegrees, undirected degrees,
truncation isomorphism, and recursive arc-count identities.

## Main declarations (in `namespace Papers.arxiv_1409_0656`)

- `infiniteJacoGraph`: the infinite order-1 Jaco digraph $J_\infty(1)$ on `ℕ+`, whose
  directed arcs satisfy `infiniteJacoGraph.Adj u v ↔ u < v ∧ (v : ℕ) ≤ 2 * (u : ℕ) - d⁻(u)`.
- `jacoInfInDegree`, `jacoInfOutDegree`, `jacoInfDegree`,
  `jacoInfOutDegreePNat`: genuine graph-theoretic indegree, outdegree, and underlying
  undirected degree of vertices in `infiniteJacoGraph`.
- `infiniteJacoGraph_adj`, `jacoInfInDegree_lt`, `jacoInfOutDegree_eq_sub`,
  `jacoInfDegree_eq`: the self-referential adjacency equivalence, strict bound
  $d^-(v_k) < k$, identity $d^+(v_k) = k - d^-(v_k)$, and fundamental degree law $d(v_k) = k$.
- `jacoVertex`, `jacoGraph`, `jacoGraphIsoInduce`: the finite Jaco digraph
  $J_n(1)$ on `Fin n` and its canonical digraph isomorphism onto the subdigraph of
  `infiniteJacoGraph` induced by $\{v \in \mathbb{N}^+ \mid v \le n\}$.
- `inDegree_jacoGraph`, `outDegree_jacoGraph`, `degree_jacoGraph_le`:
  vertex degree formulas in $J_n(1)$ and the truncation bound $d_{J_n(1)}(v_i) \le i$.
- `arcCount_jacoGraph_eq_sum_inDegree`, `arcCount_jacoGraph_succ`,
  `arcCount_jacoGraph_eq_pred_add`, `arcCount_jacoGraph_sub_one_add`: the
  indegree-sum formula $\varepsilon(J_n(1)) = \sum_{i=1}^n d^-(v_i)$ and the step recursion
  $\varepsilon(J_n(1)) = \varepsilon(J_{n-1}(1)) + d^-(v_n)$.

## Source correspondence

- `main.tex` (`arXiv:1409.0656v1`):
  - Section 1 (`main.tex` line 47): definition of $J_\infty(1)$ (`infiniteJacoGraph`,
    `infiniteJacoGraph_adj`), fundamental properties that arcs satisfy $i < j$
    (`infiniteJacoGraph_lt_of_adj`, `isOriented_infiniteJacoGraph`) and total
    degree $d(v_k) = k$ (`jacoInfDegree_eq`), finite truncation by removing vertices
    $v_t$ with $t > n$ (`jacoGraph`, `jacoGraphIsoInduce`), and finite degree
    bound $d(v_i) \le i$ (`degree_jacoGraph_le`).
  - Section 2, Lemma 2.1 (`main.tex` lines 50–52): recursive edge-count formula
    $\varepsilon(J_n(1)) = \varepsilon(J_{n-1}(1)) + d^-(v_n)$ (`arcCount_jacoGraph_succ`,
    `arcCount_jacoGraph_eq_pred_add`, `arcCount_jacoGraph_sub_one_add`, bridged to
    undirected edge counts via `arcCount_jacoGraph_eq_card_edgeFinset`).
  - Section 2.1, Second formula (`main.tex` line 143): indegree-sum identity
    $\varepsilon(J_n(1)) = \sum_{i=1}^n d^-(v_i)$ (`arcCount_jacoGraph_eq_sum_inDegree`).
-/

public section

namespace Papers.arxiv_1409_0656

open Digraph Finset Function

section InfiniteJacoGraph

/-- Auxiliary well-founded recursion computing the indegree sequence of $J_\infty(1)$ on `ℕ` prior
to constructing `infiniteJacoGraph` and identifying it with `jacoInfInDegree`. -/
private def jacoRecInDegree : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    #(Finset.filter
      (fun x : {i // i ∈ Finset.Ico 1 (j + 1)} ↦ j + 1 ≤ 2 * x.1 - jacoRecInDegree x.1)
      (Finset.Ico 1 (j + 1)).attach)
termination_by j => j
decreasing_by
  all_goals
    first
    | exact (Finset.mem_Ico.mp x.2).2
    | exact (Finset.mem_Ico.mp a.2).2

private lemma jacoRecInDegree_eq_card_filter (j : ℕ) :
    jacoRecInDegree j = #((Finset.Ico 1 j).filter fun i ↦ j ≤ 2 * i - jacoRecInDegree i) := by
  cases j with
  | zero => simp [jacoRecInDegree]
  | succ k =>
    rw [jacoRecInDegree]
    refine Finset.card_bij (fun x _ ↦ x.1)
      (fun x hx ↦ by
        rcases Finset.mem_filter.mp hx with ⟨_, hle⟩
        exact Finset.mem_filter.mpr ⟨x.2, hle⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun i hi ↦ by
        rcases Finset.mem_filter.mp hi with ⟨hiIco, hle⟩
        exact ⟨⟨i, hiIco⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hle⟩, rfl⟩)

private lemma jacoRecInDegree_lt {j : ℕ} (hj : 0 < j) : jacoRecInDegree j < j := by
  rw [jacoRecInDegree_eq_card_filter]
  calc
    #((Finset.Ico 1 j).filter fun i ↦ j ≤ 2 * i - jacoRecInDegree i)
        ≤ #(Finset.Ico 1 j) := Finset.card_filter_le _ _
    _ = j - 1 := Nat.card_Ico 1 j
    _ < j := Nat.sub_lt hj Nat.one_pos

/-- The infinite order-1 Jaco digraph $J_\infty(1)$ on positive natural numbers `ℕ+`, in which a
directed arc runs from `u` to `v` precisely when `u < v` and `(v : ℕ) ≤ 2 * (u : ℕ) - d⁻(u)`. -/
def infiniteJacoGraph : Digraph ℕ+ where
  Adj u v := u < v ∧ (v : ℕ) ≤ 2 * (u : ℕ) - jacoRecInDegree u

private lemma infiniteJacoGraph_adj_rec {u v : ℕ+} :
    infiniteJacoGraph.Adj u v ↔ u < v ∧ (v : ℕ) ≤ 2 * (u : ℕ) - jacoRecInDegree u := .rfl

/-- The graph-theoretic indegree $d^-(v)$ of vertex `v` in `infiniteJacoGraph`, defined as the
cardinality of its in-neighborhood `infiniteJacoGraph.inNeighborSet v`. -/
@[expose] noncomputable def jacoInfInDegree (v : ℕ+) : ℕ :=
  (infiniteJacoGraph.inNeighborSet v).ncard

/-- Definitional unfolding of `jacoInfInDegree`. -/
lemma jacoInfInDegree_def (v : ℕ+) :
    jacoInfInDegree v = (infiniteJacoGraph.inNeighborSet v).ncard := rfl

/-- The graph-theoretic outdegree $d^+(v)$ of vertex `v` in `infiniteJacoGraph`, defined as the
cardinality of its out-neighborhood `infiniteJacoGraph.outNeighborSet v`. -/
@[expose] noncomputable def jacoInfOutDegree (v : ℕ+) : ℕ :=
  (infiniteJacoGraph.outNeighborSet v).ncard

/-- Definitional unfolding of `jacoInfOutDegree`. -/
lemma jacoInfOutDegree_def (v : ℕ+) :
    jacoInfOutDegree v = (infiniteJacoGraph.outNeighborSet v).ncard := rfl

/-- The underlying undirected degree $d(v)$ of vertex `v` in `infiniteJacoGraph`, defined as the
cardinality of its neighbor set in `infiniteJacoGraph.toSimpleGraphInclusive`. -/
@[expose] noncomputable def jacoInfDegree (v : ℕ+) : ℕ :=
  (infiniteJacoGraph.toSimpleGraphInclusive.neighborSet v).ncard

/-- Definitional unfolding of `jacoInfDegree`. -/
lemma jacoInfDegree_def (v : ℕ+) :
    jacoInfDegree v = (infiniteJacoGraph.toSimpleGraphInclusive.neighborSet v).ncard := rfl

private lemma image_val_inNeighborSet_infiniteJacoGraph (v : ℕ+) :
    ((↑) : ℕ+ → ℕ) '' infiniteJacoGraph.inNeighborSet v =
      ↑((Finset.Ico 1 (v : ℕ)).filter fun i ↦ (v : ℕ) ≤ 2 * i - jacoRecInDegree i) := by
  ext i
  simp only [Set.mem_image, mem_inNeighborSet_iff, infiniteJacoGraph_adj_rec, Finset.mem_coe,
    Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨u, ⟨huv, hle⟩, rfl⟩
    exact ⟨⟨Nat.succ_le_of_lt u.pos, huv⟩, hle⟩
  · rintro ⟨⟨hi1, hiv⟩, hle⟩
    exact ⟨⟨i, hi1⟩, ⟨hiv, hle⟩, rfl⟩

/-- Every vertex `v` in `infiniteJacoGraph` has a finite in-neighborhood. -/
theorem finite_inNeighborSet_infiniteJacoGraph (v : ℕ+) :
    (infiniteJacoGraph.inNeighborSet v).Finite := by
  refine Set.Finite.of_finite_image ?_ PNat.coe_injective.injOn
  rw [image_val_inNeighborSet_infiniteJacoGraph]
  exact Finset.finite_toSet _

private lemma jacoInfInDegree_eq_jacoRecInDegree (v : ℕ+) :
    jacoInfInDegree v = jacoRecInDegree v := by
  rw [jacoInfInDegree_def, ← Set.ncard_image_of_injective _ PNat.coe_injective,
    image_val_inNeighborSet_infiniteJacoGraph, Set.ncard_coe_finset,
    jacoRecInDegree_eq_card_filter]

/-- Characterization of `infiniteJacoGraph` in terms of its graph-theoretic indegree
`jacoInfInDegree`. -/
lemma infiniteJacoGraph_def :
    infiniteJacoGraph =
      ⟨fun u v ↦ u < v ∧ (v : ℕ) ≤ 2 * (u : ℕ) - jacoInfInDegree u⟩ := by
  ext u v
  dsimp only
  rw [infiniteJacoGraph_adj_rec, jacoInfInDegree_eq_jacoRecInDegree]

/-- Self-referential adjacency characterization of $J_\infty(1)$: `infiniteJacoGraph.Adj u v` holds
if and only if `u < v` and `(v : ℕ) ≤ 2 * (u : ℕ) - jacoInfInDegree u`. -/
@[simp, grind =] theorem infiniteJacoGraph_adj {u v : ℕ+} :
    infiniteJacoGraph.Adj u v ↔ u < v ∧ (v : ℕ) ≤ 2 * (u : ℕ) - jacoInfInDegree u := by
  rw [infiniteJacoGraph_adj_rec, jacoInfInDegree_eq_jacoRecInDegree]

/-- Every directed arc `(u, v)` in `infiniteJacoGraph` satisfies `u < v`. -/
theorem infiniteJacoGraph_lt_of_adj {u v : ℕ+} (h : infiniteJacoGraph.Adj u v) : u < v :=
  (infiniteJacoGraph_adj.mp h).1

private lemma infiniteJacoGraph_adj_iff_natRec (u v : ℕ+) :
    (u < v ∧ (v : ℕ) ≤ 2 * (u : ℕ) -
      @Nat.rec (fun m ↦ Fin m → ℕ) Fin.elim0
        (fun k prev ↦ Fin.lastCases
          (#(Finset.univ.filter fun x : Fin k ↦ k + 1 ≤ 2 * (x.val + 1) - prev x)) prev)
        (u : ℕ) ⟨(u : ℕ) - 1, Nat.sub_lt u.pos Nat.one_pos⟩) ↔
      infiniteJacoGraph.Adj u v := by
  let step (k : ℕ) (prev : Fin k → ℕ) : Fin (k + 1) → ℕ :=
    Fin.lastCases (#(Finset.univ.filter fun x : Fin k ↦ k + 1 ≤ 2 * (x.val + 1) - prev x)) prev
  let seq : ∀ m : ℕ, Fin m → ℕ := @Nat.rec (fun m ↦ Fin m → ℕ) Fin.elim0 step
  have hseq : ∀ (m : ℕ) (x : Fin m), seq m x = jacoRecInDegree (x.val + 1) := by
    intro m
    induction m with
    | zero => exact fun x ↦ Fin.elim0 x
    | succ k ih =>
      intro y
      dsimp only [seq, step] at ih ⊢
      refine Fin.lastCases ?_ (fun x ↦ ?_) y
      · rw [Fin.lastCases_last, Fin.val_last, jacoRecInDegree_eq_card_filter]
        refine Finset.card_bij (fun x _ ↦ x.val + 1)
          (fun x hx ↦ by
            have hle := (Finset.mem_filter.mp hx).2
            rw [ih x] at hle
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_Ico.mpr ⟨Nat.succ_pos x.val, Nat.add_lt_add_right x.isLt 1⟩, hle⟩)
          (fun a _ b _ h ↦ Fin.ext (Nat.add_right_cancel h))
          (fun i hi ↦ by
            rcases Finset.mem_filter.mp hi with ⟨hiIco, hle⟩
            rcases Finset.mem_Ico.mp hiIco with ⟨hi1, hik⟩
            let x : Fin k := ⟨i - 1, by omega⟩
            have hx : x.val + 1 = i := Nat.sub_add_cancel hi1
            refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩, hx⟩
            rwa [ih x, hx])
      · rw [Fin.lastCases_castSucc, Fin.val_castSucc, ih x]
  change (u < v ∧ (v : ℕ) ≤ 2 * (u : ℕ) - seq (u : ℕ) ⟨(u : ℕ) - 1, _⟩) ↔
    infiniteJacoGraph.Adj u v
  rw [hseq, Fin.val_mk, Nat.sub_add_cancel u.pos, infiniteJacoGraph_adj_rec]

/-- Decidability of the directed adjacency relation of `infiniteJacoGraph`. -/
scoped instance instDecidableRelInfiniteJacoGraphAdj :
    DecidableRel infiniteJacoGraph.Adj := fun u v ↦
  decidable_of_iff
    (u < v ∧ (v : ℕ) ≤ 2 * (u : ℕ) -
      @Nat.rec (fun m ↦ Fin m → ℕ) Fin.elim0
        (fun k prev ↦ Fin.lastCases
          (#(Finset.univ.filter fun x : Fin k ↦ k + 1 ≤ 2 * (x.val + 1) - prev x)) prev)
        (u : ℕ) ⟨(u : ℕ) - 1, Nat.sub_lt u.pos Nat.one_pos⟩)
    (by exact infiniteJacoGraph_adj_iff_natRec u v)

/-- The infinite Jaco digraph `infiniteJacoGraph` is asymmetric (`IsOriented`). -/
theorem isOriented_infiniteJacoGraph : infiniteJacoGraph.IsOriented :=
  isOriented_iff.mpr fun _ _ huv hvu ↦
    lt_asymm (infiniteJacoGraph_lt_of_adj huv) (infiniteJacoGraph_lt_of_adj hvu)

/-- The infinite Jaco digraph `infiniteJacoGraph` has no self-loops. -/
theorem isLoopless_infiniteJacoGraph : infiniteJacoGraph.IsLoopless :=
  isOriented_infiniteJacoGraph.isLoopless

/-- `infiniteJacoGraph` is a directed orientation of its inclusive underlying simple graph. -/
theorem isOrientationOf_infiniteJacoGraph :
    infiniteJacoGraph.IsOrientationOf infiniteJacoGraph.toSimpleGraphInclusive :=
  isOrientationOf_iff.mpr ⟨isOriented_infiniteJacoGraph, rfl⟩

/-- The indegree of every vertex `v` in `infiniteJacoGraph` is strictly less than `(v : ℕ)`. -/
theorem jacoInfInDegree_lt (v : ℕ+) : jacoInfInDegree v < (v : ℕ) := by
  rw [jacoInfInDegree_eq_jacoRecInDegree]
  exact jacoRecInDegree_lt v.pos

private lemma image_val_outNeighborSet_infiniteJacoGraph (u : ℕ+) :
    ((↑) : ℕ+ → ℕ) '' infiniteJacoGraph.outNeighborSet u =
      ↑(Finset.Icc ((u : ℕ) + 1) (2 * (u : ℕ) - jacoInfInDegree u)) := by
  ext j
  simp only [Set.mem_image, mem_outNeighborSet_iff, infiniteJacoGraph_adj, Finset.mem_coe,
    Finset.mem_Icc]
  constructor
  · rintro ⟨w, ⟨huw, hle⟩, rfl⟩
    exact ⟨Nat.succ_le_of_lt huw, hle⟩
  · rintro ⟨huj, hle⟩
    have hj : 0 < j := Nat.zero_lt_of_lt huj
    exact ⟨⟨j, hj⟩, ⟨Nat.lt_of_succ_le huj, hle⟩, rfl⟩

/-- Every vertex `u` in `infiniteJacoGraph` has a finite out-neighborhood. -/
theorem finite_outNeighborSet_infiniteJacoGraph (u : ℕ+) :
    (infiniteJacoGraph.outNeighborSet u).Finite := by
  refine Set.Finite.of_finite_image ?_ PNat.coe_injective.injOn
  rw [image_val_outNeighborSet_infiniteJacoGraph]
  exact Finset.finite_toSet _

/-- In `infiniteJacoGraph`, the outdegree of vertex `u` satisfies
`jacoInfOutDegree u = (u : ℕ) - jacoInfInDegree u`. -/
theorem jacoInfOutDegree_eq_sub (u : ℕ+) :
    jacoInfOutDegree u = (u : ℕ) - jacoInfInDegree u := by
  rw [jacoInfOutDegree_def, ← Set.ncard_image_of_injective _ PNat.coe_injective,
    image_val_outNeighborSet_infiniteJacoGraph, Set.ncard_coe_finset, Nat.card_Icc]
  have hlt : jacoInfInDegree u < (u : ℕ) := jacoInfInDegree_lt u
  omega

/-- Every vertex `u` in `infiniteJacoGraph` has strictly positive outdegree. -/
theorem jacoInfOutDegree_pos (u : ℕ+) : 0 < jacoInfOutDegree u := by
  rw [jacoInfOutDegree_eq_sub]
  exact Nat.sub_pos_of_lt (jacoInfInDegree_lt u)

/-- The outdegree of vertex `u` in `infiniteJacoGraph` bundled as a positive natural number `ℕ+`. -/
@[expose] noncomputable def jacoInfOutDegreePNat (u : ℕ+) : ℕ+ :=
  ⟨jacoInfOutDegree u, jacoInfOutDegree_pos u⟩

/-- Definitional unfolding of `jacoInfOutDegreePNat`. -/
lemma jacoInfOutDegreePNat_def (u : ℕ+) :
    jacoInfOutDegreePNat u = ⟨jacoInfOutDegree u, jacoInfOutDegree_pos u⟩ := rfl

/-- Coercion of `jacoInfOutDegreePNat u` to `ℕ` recovers `jacoInfOutDegree u`. -/
@[simp] theorem coe_jacoInfOutDegreePNat (u : ℕ+) :
    (jacoInfOutDegreePNat u : ℕ) = jacoInfOutDegree u := rfl

/-- In `infiniteJacoGraph`, the sum of the indegree and outdegree of vertex `v` equals `(v : ℕ)`. -/
theorem jacoInfInDegree_add_jacoInfOutDegree (v : ℕ+) :
    jacoInfInDegree v + jacoInfOutDegree v = (v : ℕ) := by
  rw [jacoInfOutDegree_eq_sub]
  exact Nat.add_sub_of_le (jacoInfInDegree_lt v).le

/-- Fundamental degree identity of $J_\infty(1)$: the total undirected degree of vertex `v` equals
`(v : ℕ)`. -/
theorem jacoInfDegree_eq (v : ℕ+) : jacoInfDegree v = (v : ℕ) := by
  have hnei : infiniteJacoGraph.toSimpleGraphInclusive.neighborSet v =
      infiniteJacoGraph.inNeighborSet v ∪ infiniteJacoGraph.outNeighborSet v := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, Set.mem_union, mem_inNeighborSet_iff,
      mem_outNeighborSet_iff]
    exact ⟨fun h ↦ (isOrientationOf_infiniteJacoGraph.adj_or_adj_of_adj h).symm,
      fun h ↦ h.elim (fun hwv ↦ (isOrientationOf_infiniteJacoGraph.adj_of_adj hwv).symm)
        isOrientationOf_infiniteJacoGraph.adj_of_adj⟩
  have hdisj : Disjoint (infiniteJacoGraph.inNeighborSet v)
      (infiniteJacoGraph.outNeighborSet v) :=
    Set.disjoint_left.mpr fun _ hwin hwout ↦
      isOriented_infiniteJacoGraph.not_adj_symm hwin hwout
  rw [jacoInfDegree_def, hnei,
    Set.ncard_union_eq hdisj (finite_inNeighborSet_infiniteJacoGraph v)
      (finite_outNeighborSet_infiniteJacoGraph v),
    ← jacoInfInDegree_def, ← jacoInfOutDegree_def, jacoInfInDegree_add_jacoInfOutDegree]

/-- The first vertex `1 : ℕ+` of `infiniteJacoGraph` has indegree `0`. -/
@[simp] theorem jacoInfInDegree_one : jacoInfInDegree 1 = 0 := by
  simpa using jacoInfInDegree_lt 1

/-- The first vertex `1 : ℕ+` of `infiniteJacoGraph` has outdegree `1`. -/
@[simp] theorem jacoInfOutDegree_one : jacoInfOutDegree 1 = 1 := by
  rw [jacoInfOutDegree_eq_sub, jacoInfInDegree_one]
  rfl

end InfiniteJacoGraph

section FiniteJacoGraph

/-- Embedding of `Fin n` into `ℕ+` sending `x` to the `1`-indexed vertex label `x.val + 1`. -/
@[expose] def jacoVertex {n : ℕ} (x : Fin n) : ℕ+ :=
  ⟨x.val + 1, Nat.succ_pos x.val⟩

/-- Definitional unfolding of `jacoVertex`. -/
lemma jacoVertex_def {n : ℕ} (x : Fin n) :
    jacoVertex x = ⟨x.val + 1, Nat.succ_pos x.val⟩ := rfl

/-- Coercing `jacoVertex x` to `ℕ` yields `x.val + 1`. -/
@[simp] theorem coe_jacoVertex {n : ℕ} (x : Fin n) :
    (jacoVertex x : ℕ) = x.val + 1 := rfl

/-- The vertex-index map `jacoVertex` is strictly monotone. -/
theorem jacoVertex_strictMono (n : ℕ) : StrictMono (jacoVertex (n := n)) :=
  fun _ _ h ↦ Nat.add_lt_add_right h 1

/-- `jacoVertex` preserves and reflects the strict linear order on `Fin n`. -/
@[simp] theorem jacoVertex_lt_iff {n : ℕ} {x y : Fin n} :
    jacoVertex x < jacoVertex y ↔ x < y :=
  (jacoVertex_strictMono n).lt_iff_lt

/-- The vertex-index map `jacoVertex` is injective. -/
theorem jacoVertex_injective (n : ℕ) : Injective (jacoVertex (n := n)) :=
  (jacoVertex_strictMono n).injective

/-- The finite order-1 Jaco digraph $J_n(1)$ on `Fin n`, induced from `infiniteJacoGraph` along
the `1`-indexed vertex embedding `jacoVertex`. -/
@[expose] def jacoGraph (n : ℕ) : Digraph (Fin n) where
  Adj x y := infiniteJacoGraph.Adj (jacoVertex x) (jacoVertex y)

/-- Definitional unfolding of `jacoGraph`. -/
lemma jacoGraph_def (n : ℕ) :
    jacoGraph n = ⟨fun x y ↦ infiniteJacoGraph.Adj (jacoVertex x) (jacoVertex y)⟩ := rfl

/-- Adjacency in `jacoGraph n` is adjacency of the corresponding `1`-indexed vertices in
`infiniteJacoGraph`. -/
@[simp, grind =] theorem jacoGraph_adj {n : ℕ} {x y : Fin n} :
    (jacoGraph n).Adj x y ↔ infiniteJacoGraph.Adj (jacoVertex x) (jacoVertex y) := .rfl

/-- Decidability of directed adjacency in `jacoGraph n`. -/
scoped instance instDecidableRelJacoGraphAdj (n : ℕ) : DecidableRel (jacoGraph n).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (infiniteJacoGraph.Adj (jacoVertex x) (jacoVertex y)))

/-- Every finite Jaco digraph `jacoGraph n` is asymmetric (`IsOriented`). -/
theorem isOriented_jacoGraph (n : ℕ) : (jacoGraph n).IsOriented :=
  isOriented_iff.mpr fun _ _ hxy hyx ↦ isOriented_infiniteJacoGraph.not_adj_symm hxy hyx

/-- Every finite Jaco digraph `jacoGraph n` is loopless. -/
theorem isLoopless_jacoGraph (n : ℕ) : (jacoGraph n).IsLoopless :=
  (isOriented_jacoGraph n).isLoopless

/-- Every finite Jaco digraph `jacoGraph n` is a directed orientation of its inclusive underlying
simple graph. -/
theorem isOrientationOf_jacoGraph (n : ℕ) :
    (jacoGraph n).IsOrientationOf (jacoGraph n).toSimpleGraphInclusive :=
  isOrientationOf_iff.mpr ⟨isOriented_jacoGraph n, rfl⟩

/-- Decidability of undirected adjacency in `(jacoGraph n).toSimpleGraphInclusive`. -/
scoped instance instDecidableRelJacoSimpleGraphAdj (n : ℕ) :
    DecidableRel (jacoGraph n).toSimpleGraphInclusive.Adj := fun x y ↦
  decidable_of_iff ((jacoGraph n).Adj x y ∨ (jacoGraph n).Adj y x)
    ⟨fun h ↦ h.elim (isOrientationOf_jacoGraph n).adj_of_adj
      fun hyx ↦ ((isOrientationOf_jacoGraph n).adj_of_adj hyx).symm,
     (isOrientationOf_jacoGraph n).adj_or_adj_of_adj⟩

/-- Canonical digraph isomorphism identifying `jacoGraph n` with the subdigraph of
`infiniteJacoGraph` induced by $\{v \in \mathbb{N}^+ \mid v \le n\}$. -/
@[expose] def jacoGraphIsoInduce (n : ℕ) :
    (jacoGraph n).Iso (infiniteJacoGraph.induce {v : ℕ+ | (v : ℕ) ≤ n}) where
  toFun x := ⟨jacoVertex x, Nat.succ_le_of_lt x.isLt⟩
  invFun v := ⟨(v.1 : ℕ) - 1, by
    have hvpos : 0 < (v.1 : ℕ) := v.1.pos
    have hvle : (v.1 : ℕ) ≤ n := v.2
    omega⟩
  left_inv x := Fin.ext (Nat.add_sub_cancel x.val 1)
  right_inv v := Subtype.ext (PNat.eq (Nat.sub_add_cancel v.1.pos))
  map_rel_iff' := induce_adj

/-- Forward action of `jacoGraphIsoInduce n` coerced to `ℕ+`. -/
@[simp] theorem jacoGraphIsoInduce_apply {n : ℕ} (x : Fin n) :
    (jacoGraphIsoInduce n x : ℕ+) = jacoVertex x := rfl

/-- Inverse action of `(jacoGraphIsoInduce n).symm` coerced to `ℕ`. -/
@[simp] theorem jacoGraphIsoInduce_symm_apply {n : ℕ} (v : {v : ℕ+ | (v : ℕ) ≤ n}) :
    ((jacoGraphIsoInduce n).symm v : ℕ) = (v.1 : ℕ) - 1 := rfl

/-- The directed arc count of `jacoGraph n` coincides with the number of undirected edges of its
underlying simple graph. -/
theorem arcCount_jacoGraph_eq_card_edgeFinset (n : ℕ) :
    (jacoGraph n).arcCount = #(jacoGraph n).toSimpleGraphInclusive.edgeFinset :=
  (isOrientationOf_jacoGraph n).arcCount_eq_card_edgeFinset

/-- Truncating `infiniteJacoGraph` to `jacoGraph n` preserves the indegree of every retained
vertex `x : Fin n`. -/
@[simp] theorem inDegree_jacoGraph {n : ℕ} (x : Fin n) :
    (jacoGraph n).inDegree x = jacoInfInDegree (jacoVertex x) := by
  rw [inDegree_def, jacoInfInDegree_def, ← Set.ncard_image_of_injective _ (jacoVertex_injective n)]
  congr 1
  ext u
  simp only [Set.mem_image, mem_inNeighborSet_iff, jacoGraph_adj]
  constructor
  · rintro ⟨y, hyx, rfl⟩
    exact hyx
  · intro hux
    have hlt : (u : ℕ) < x.val + 1 := infiniteJacoGraph_lt_of_adj hux
    have hu_pos : 0 < (u : ℕ) := u.pos
    have hu_sub : (u : ℕ) - 1 < n := by omega
    refine ⟨⟨(u : ℕ) - 1, hu_sub⟩, ?_, ?_⟩
    · have hyu : jacoVertex (⟨(u : ℕ) - 1, hu_sub⟩ : Fin n) = u :=
        PNat.eq (Nat.sub_add_cancel hu_pos)
      rwa [hyu]
    · exact PNat.eq (Nat.sub_add_cancel hu_pos)

/-- Explicit formula for the outdegree of vertex `x` in the finite truncation `jacoGraph n`. -/
theorem outDegree_jacoGraph {n : ℕ} (x : Fin n) :
    (jacoGraph n).outDegree x =
      min n ((x.val + 1) + jacoInfOutDegree (jacoVertex x)) - (x.val + 1) := by
  have himg : Fin.val '' (jacoGraph n).outNeighborSet x =
      ↑(Finset.Ico (x.val + 1) (min n ((x.val + 1) + jacoInfOutDegree (jacoVertex x)))) := by
    have hlt : jacoInfInDegree (jacoVertex x) < (jacoVertex x : ℕ) :=
      jacoInfInDegree_lt (jacoVertex x)
    have hsub := jacoInfOutDegree_eq_sub (jacoVertex x)
    rw [coe_jacoVertex] at hlt hsub
    ext k
    simp only [Set.mem_image, mem_outNeighborSet_iff, jacoGraph_adj, infiniteJacoGraph_adj,
      jacoVertex_lt_iff, Fin.lt_def, coe_jacoVertex, Finset.mem_coe, Finset.mem_Ico, lt_min_iff]
    constructor
    · rintro ⟨y, ⟨hxy, hle⟩, rfl⟩
      exact ⟨hxy, y.isLt, by omega⟩
    · rintro ⟨hxk, hkn, hle⟩
      exact ⟨⟨k, hkn⟩, ⟨hxk, by dsimp only; omega⟩, rfl⟩
  rw [outDegree_def, ← Set.ncard_image_of_injective _ Fin.val_injective, himg,
    Set.ncard_coe_finset, Nat.card_Ico]

/-- The outdegree of vertex `x` in `jacoGraph n` is at most its outdegree in `infiniteJacoGraph`.
-/
theorem outDegree_jacoGraph_le {n : ℕ} (x : Fin n) :
    (jacoGraph n).outDegree x ≤ jacoInfOutDegree (jacoVertex x) := by
  rw [outDegree_jacoGraph]
  omega

/-- At every vertex `x` of `jacoGraph n`, the underlying undirected degree equals outdegree plus
indegree. -/
theorem degree_jacoGraph_eq {n : ℕ} (x : Fin n) :
    (jacoGraph n).toSimpleGraphInclusive.degree x =
      (jacoGraph n).outDegree x + (jacoGraph n).inDegree x :=
  ((isOrientationOf_jacoGraph n).outDegree_add_inDegree x).symm

/-- Finite truncation bound: every vertex `x` of `jacoGraph n` has underlying undirected degree at
most `(jacoVertex x : ℕ) = x.val + 1`. -/
theorem degree_jacoGraph_le {n : ℕ} (x : Fin n) :
    (jacoGraph n).toSimpleGraphInclusive.degree x ≤ (jacoVertex x : ℕ) := by
  rw [degree_jacoGraph_eq, inDegree_jacoGraph, add_comm, ← jacoInfInDegree_add_jacoInfOutDegree]
  exact Nat.add_le_add_left (outDegree_jacoGraph_le x) _

/-- The empty finite Jaco digraph `jacoGraph 0` has `0` arcs. -/
@[simp] theorem arcCount_jacoGraph_zero : (jacoGraph 0).arcCount = 0 := by
  rw [← sum_inDegree_eq_arcCount]
  simp

/-- The single-vertex finite Jaco digraph `jacoGraph 1` has `0` arcs. -/
@[simp] theorem arcCount_jacoGraph_one : (jacoGraph 1).arcCount = 0 := by
  rw [← sum_inDegree_eq_arcCount, Fin.sum_univ_one, inDegree_jacoGraph]
  exact jacoInfInDegree_one

/-- Indegree-sum formula for the number of arcs of $J_n(1)$:
`(jacoGraph n).arcCount = ∑ x : Fin n, jacoInfInDegree (jacoVertex x)`. -/
theorem arcCount_jacoGraph_eq_sum_inDegree (n : ℕ) :
    (jacoGraph n).arcCount = ∑ x : Fin n, jacoInfInDegree (jacoVertex x) := by
  rw [← sum_inDegree_eq_arcCount]
  simp only [inDegree_jacoGraph]

/-- Step recursion for the number of arcs of $J_{n+1}(1)$: adding vertex $v_{n+1}$ increases the
arc count by `jacoInfInDegree ⟨n + 1, Nat.succ_pos n⟩`. -/
theorem arcCount_jacoGraph_succ (n : ℕ) :
    (jacoGraph (n + 1)).arcCount =
      (jacoGraph n).arcCount + jacoInfInDegree ⟨n + 1, Nat.succ_pos n⟩ := by
  rw [arcCount_jacoGraph_eq_sum_inDegree (n + 1), Fin.sum_univ_castSucc,
    arcCount_jacoGraph_eq_sum_inDegree n]
  congr 1

/-- Guarded `ℕ`-indexed predecessor recursion for the number of arcs of $J_n(1)$ for `1 ≤ n`. -/
theorem arcCount_jacoGraph_sub_one_add {n : ℕ} (hn : 1 ≤ n) :
    (jacoGraph n).arcCount = (jacoGraph (n - 1)).arcCount + jacoInfInDegree ⟨n, hn⟩ := by
  cases n with
  | zero => omega
  | succ k => exact arcCount_jacoGraph_succ k

/-- Predecessor recursion for the number of arcs of $J_n(1)$ at a positive natural number `n : ℕ+`.
-/
theorem arcCount_jacoGraph_eq_pred_add (n : ℕ+) :
    (jacoGraph n).arcCount = (jacoGraph ((n : ℕ) - 1)).arcCount + jacoInfInDegree n :=
  arcCount_jacoGraph_sub_one_add n.pos

end FiniteJacoGraph

end Papers.arxiv_1409_0656
