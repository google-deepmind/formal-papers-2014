module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fern Y. Hunt, "Optimal Spread in Network
   Consensus Models", arXiv:1401.6963, https://arxiv.org/abs/1401.6963. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Papers.arxiv_1401_6963.HittingTimes
public import TauCeti.Order.Lattice.Submodular

/-!
# Vertex Covers, Maximal Matchings, Rank Function, and Near-Optimal Sets

This module formalizes Section 2 (`\label{S:newsolution}`) of Fern Y. Hunt's
*Optimal Spread in Network Consensus Models* (`arXiv:1401.6963`):

* **Section 2.1 (`\label{S:maxmatch}`, Maximal Matches)**:
  * Every vertex cover `A` of a graph `G` supporting `P` satisfies `h(i, A) = 1` for all `i ∉ A`,
    `F(A) = N - |A|`, and is optimal for problem (`E:opt`) at cardinality `C = |A|`.
  * Maximal matchings (`IsMaximalMatching`) always exist on finite graphs, their vertex sets form
    vertex covers of `G`, and satisfy the 2-approximation bound `|M.verts| ≤ 2 * vertexCoverNum G`
    (Cormen et al.).
* **Section 2.2 (`\label{S:optnopt}`, Optimal and Near Optimal Sets)**:
  * Extrema `fMax` and `fMin` over nonempty subsets of cardinality `≤ C`, with exact evaluations
    via singletons (`fMax`) and vertex covers (`fMin`).
  * The rank function `rankFn` (`\rho(A) = (F_{\max} - F(A)) / (F_{\max} - F_{\min})`, eq.
    `E:rank`), its `[0, 1]` range, monotonicity, submodularity on intersecting nonempty sets
    (connecting to `TauCeti.IsSubmodular`), and normalization `\rho(\emptyset) = 0`.
  * The near-optimal class `nearOptimalClass` (`L_{\nu, C}`, eq. `E:Lck`), its upward closure,
    and the greedy extension algorithm (`greedyStep`, `greedyExtend`) with its rank `≥ \nu`
    guarantee.

All proofs rely solely on standard Lean axioms.
-/

public section

open Finset SimpleGraph
open Cslib.Probability Cslib.Probability.MarkovChain
open scoped BigOperators ENNReal

namespace Papers.arxiv_1401_6963

/-! ### 1. Vertex Covers and Optimality for Their Own Cardinality (Section 2.1) -/

section VertexCoverOptimality

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `P` is supported on `G` and `A` is a vertex cover of `G`, then the chain cannot avoid `A`
for even a single positive step (`setSurvival P A (l + 1) x = 0`). -/
theorem setSurvival_succ_eq_zero_of_isVertexCover {P : MarkovChain V} {G : SimpleGraph V}
    (hPG : IsSupportedOn P G) {A : Finset V} (hA : G.IsVertexCover (A : Set V))
    (l : ℕ) (x : V) :
    setSurvival P A (l + 1) x = 0 := by
  by_cases hx : x ∈ A
  · exact setSurvival_of_mem P hx (l + 1)
  · rw [setSurvival_succ_of_notMem P hx]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases hxy : P x y = 0
    · simp [hxy]
    · have hadj : G.Adj x y := hPG hxy
      rcases hA hadj with hxA | hyA
      · exact absurd hxA hx
      · rw [setSurvival_of_mem P hyA l, mul_zero]

/-- For a Markov chain supported on `G` and a vertex cover `A`, every vertex `i ∉ A` hits `A`
on the first step: `setHittingTime P A i = 1` (Section 2.1). -/
theorem setHittingTime_eq_one_of_isVertexCover {P : MarkovChain V} {G : SimpleGraph V}
    (hPG : IsSupportedOn P G) {A : Finset V} (hA : G.IsVertexCover (A : Set V))
    {i : V} (hi : i ∉ A) :
    setHittingTime P A i = 1 := by
  rw [setHittingTime_eq_tsum, tsum_eq_single 0]
  · exact setSurvival_zero_of_notMem P hi
  · intro l hl
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl
    exact setSurvival_succ_eq_zero_of_isVertexCover hPG hA k i

/-- Real-valued hitting time of a vertex cover `A` from `i ∉ A` is `h(i, A) = 1` (Section 2.1). -/
theorem meanHittingTime_eq_one_of_isVertexCover {P : MarkovChain V} {G : SimpleGraph V}
    (hPG : IsSupportedOn P G) {A : Finset V} (hA : G.IsVertexCover (A : Set V))
    {i : V} (hi : i ∉ A) :
    meanHittingTime P A i = 1 := by
  rw [meanHittingTime_eq_toReal, setHittingTime_eq_one_of_isVertexCover hPG hA hi,
    ENNReal.toReal_one]

/-- For a vertex cover `A` of `G`, the spread objective equals `N - |A|` (Section 2.1). -/
theorem spreadObjective_eq_card_compl_of_isVertexCover {P : MarkovChain V} {G : SimpleGraph V}
    (hPG : IsSupportedOn P G) {A : Finset V} (hA : G.IsVertexCover (A : Set V)) :
    spreadObjective P A = ((Fintype.card V - A.card : ℕ) : ℝ) := by
  have hcard : (univ \ A).card = Fintype.card V - A.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ]
  rw [spreadObjective_eq_sum_sdiff, ← hcard]
  calc ∑ i ∈ univ \ A, meanHittingTime P A i
      = ∑ _i ∈ univ \ A, (1 : ℝ) :=
        Finset.sum_congr rfl fun i hi ↦
          meanHittingTime_eq_one_of_isVertexCover hPG hA (Finset.mem_sdiff.mp hi).2
    _ = ((univ \ A).card : ℝ) := by simp

/-- **Optimality of vertex covers (Section 2.1)**: if `P` is irreducible and supported on `G`,
then any vertex cover `A` of `G` minimizes `F` among all nonempty subsets `B ⊆ V` with
`|B| ≤ |A|`. -/
theorem isOptimal_of_isVertexCover {P : MarkovChain V} {G : SimpleGraph V}
    (hP : IsIrreducible P) (hPG : IsSupportedOn P G) {A : Finset V}
    (hA : G.IsVertexCover (A : Set V)) {B : Finset V} (hB : B.Nonempty)
    (hcard : B.card ≤ A.card) :
    spreadObjective P A ≤ spreadObjective P B := by
  rw [spreadObjective_eq_card_compl_of_isVertexCover hPG hA]
  have hsub : Fintype.card V - A.card ≤ Fintype.card V - B.card := Nat.sub_le_sub_left hcard _
  exact (Nat.cast_le.mpr hsub).trans (card_compl_le_spreadObjective hP hB)

end VertexCoverOptimality

/-! ### 2. Maximal Matchings and the 2-Approximation Vertex Cover Bound (Section 2.1) -/

section MaximalMatching

variable {V : Type*} {G : SimpleGraph V}

/-- A subgraph `M` of `G` is a **maximal matching** if `M` is a matching and every edge of `G`
is incident to at least one matched vertex in `M.verts`. -/
@[expose] def IsMaximalMatching (M : G.Subgraph) : Prop :=
  M.IsMatching ∧ ∀ ⦃u v : V⦄, G.Adj u v → u ∈ M.verts ∨ v ∈ M.verts

/-- The matched vertices of a maximal matching form a vertex cover of `G` (Section 2.1). -/
theorem IsMaximalMatching.isVertexCover_verts {M : G.Subgraph} (hM : IsMaximalMatching M) :
    G.IsVertexCover M.verts :=
  hM.2

private def addMatchingEdge {M : G.Subgraph} {u v : V} (hadj : G.Adj u v) : G.Subgraph where
  verts := M.verts ∪ {u, v}
  Adj x y := M.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  adj_sub h := by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact M.adj_sub h
    · exact hadj
    · exact hadj.symm
  edge_vert h := by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (M.edge_vert h)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (M.symm.symm _ _ h)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

private lemma isMatching_addMatchingEdge {M : G.Subgraph} (hM : M.IsMatching) {u v : V}
    (hadj : G.Adj u v) (hu : u ∉ M.verts) (hv : v ∉ M.verts) :
    (addMatchingEdge (M := M) hadj).IsMatching := by
  intro x hx
  rcases hx with hxM | rfl | rfl
  · obtain ⟨w, hw, huniq⟩ := hM hxM
    refine ⟨w, Or.inl hw, fun y hy ↦ ?_⟩
    rcases hy with hyM | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huniq y hyM
    · exact absurd hxM hu
    · exact absurd hxM hv
  · refine ⟨v, Or.inr (Or.inl ⟨rfl, rfl⟩), fun y hy ↦ ?_⟩
    rcases hy with hyM | ⟨_, rfl⟩ | ⟨huv, _⟩
    · exact absurd (M.edge_vert hyM) hu
    · rfl
    · exact absurd huv hadj.ne
  · refine ⟨u, Or.inr (Or.inr ⟨rfl, rfl⟩), fun y hy ↦ ?_⟩
    rcases hy with hyM | ⟨hvu, _⟩ | ⟨_, rfl⟩
    · exact absurd (M.edge_vert hyM) hv
    · exact absurd hvu.symm hadj.ne
    · rfl

/-- Equivalent inclusion-maximality characterization: a matching `M` is maximal if and only if
no strictly larger matching extends `M`. -/
theorem isMaximalMatching_iff_maximal {M : G.Subgraph} :
    IsMaximalMatching M ↔ M.IsMatching ∧ ∀ ⦃M' : G.Subgraph⦄, M'.IsMatching → M ≤ M' → M' = M := by
  constructor
  · rintro ⟨hM, hcov⟩
    refine ⟨hM, fun M' hM' hle ↦ ?_⟩
    have hverts : M'.verts = M.verts := by
      refine Set.Subset.antisymm (fun u hu ↦ ?_) hle.1
      obtain ⟨v, huv, _⟩ := hM' hu
      rcases hcov (M'.adj_sub huv) with huM | hvM
      · exact huM
      · obtain ⟨w, hvw, _⟩ := hM hvM
        have hvw' : M'.Adj v w := hle.2 hvw
        have huw : u = w := hM'.eq_of_adj_left huv.symm hvw'
        exact huw ▸ M.edge_vert hvw.symm
    ext x y
    · exact Set.ext_iff.mp hverts x
    · refine ⟨fun hxy ↦ ?_, fun hxy ↦ hle.2 hxy⟩
      have hxM : x ∈ M.verts := hverts ▸ M'.edge_vert hxy
      obtain ⟨w, hxw, _⟩ := hM hxM
      have hyw : y = w := hM'.eq_of_adj_left hxy (hle.2 hxw)
      exact hyw ▸ hxw
  · rintro ⟨hM, hmax⟩
    refine ⟨hM, fun u v hadj ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    let M' := addMatchingEdge (M := M) hadj
    have hM' : M'.IsMatching := isMatching_addMatchingEdge hM hadj hnot.1 hnot.2
    have hle : M ≤ M' := ⟨fun _ hx ↦ Or.inl hx, fun _ _ h ↦ Or.inl h⟩
    have heq : M' = M := hmax hM' hle
    have huM' : u ∈ M'.verts := Or.inr (Or.inl rfl)
    exact hnot.1 (heq ▸ huM')

/-- Every finite simple graph admits a maximal matching. -/
theorem exists_isMaximalMatching [Finite V] (G : SimpleGraph V) :
    ∃ M : G.Subgraph, IsMaximalMatching M := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let sizes : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun k ↦
    ∃ M : G.Subgraph, M.IsMatching ∧ (Finset.univ.filter (· ∈ M.verts)).card = k
  have h0 : 0 ∈ sizes := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), ⊥, ?_, by simp⟩
    intro v hv
    exact False.elim hv
  let kmax := sizes.max' ⟨0, h0⟩
  have hkmax_mem : kmax ∈ sizes := Finset.max'_mem sizes ⟨0, h0⟩
  obtain ⟨M, hM, hcard⟩ := (Finset.mem_filter.mp hkmax_mem).2
  refine ⟨M, hM, fun u v hadj ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  let M' := addMatchingEdge (M := M) hadj
  have hM' : M'.IsMatching := isMatching_addMatchingEdge hM hadj hnot.1 hnot.2
  have hset : Finset.univ.filter (· ∈ M'.verts) =
      insert u (insert v (Finset.univ.filter (· ∈ M.verts))) := by
    ext x
    simp [M', addMatchingEdge, or_comm]
  have hv_not : v ∉ Finset.univ.filter (· ∈ M.verts) := by simp [hnot.2]
  have hu_not : u ∉ insert v (Finset.univ.filter (· ∈ M.verts)) := by
    simp [hadj.ne, hnot.1]
  have hcard' : (Finset.univ.filter (· ∈ M'.verts)).card = kmax + 2 := by
    rw [hset, Finset.card_insert_of_notMem hu_not, Finset.card_insert_of_notMem hv_not, hcard]
  have hle_univ : (Finset.univ.filter (· ∈ M'.verts)).card ≤ Fintype.card V :=
    (Finset.card_filter_le _ _).trans_eq Finset.card_univ
  have hmem' : kmax + 2 ∈ sizes :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), M', hM', hcard'⟩
  have hle_max : kmax + 2 ≤ kmax := Finset.le_max' sizes _ hmem'
  omega

/-- **2-Approximation bound for matchings vs. vertex covers (Section 2.1, Cormen et al.)**:
for any matching `M` and any finite vertex cover `S` of `G`, `M.verts.ncard ≤ 2 * |S|`. -/
theorem ncard_verts_le_two_mul_card_of_isVertexCover [Finite V]
    {M : G.Subgraph} (hM : M.IsMatching) {S : Finset V} (hS : G.IsVertexCover (S : Set V)) :
    M.verts.ncard ≤ 2 * S.card := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let MV : Finset V := Finset.univ.filter fun v : V ↦ v ∈ M.verts
  have hMV_ncard : M.verts.ncard = MV.card := by
    have hfin : M.verts.Finite := Set.toFinite M.verts
    rw [Set.ncard_eq_toFinset_card M.verts hfin]
    congr 1
    ext v
    simp [MV]
  let A1 : Finset V := MV.filter (· ∈ S)
  let A2 : Finset V := MV.filter (· ∉ S)
  have hunion : A1 ∪ A2 = MV := by
    ext x
    simp only [A1, A2, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
  have hpart : MV.card = A1.card + A2.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hA1 : A1.card ≤ S.card :=
    Finset.card_le_card fun x hx ↦ (Finset.mem_filter.mp hx).2
  let partner : V → V := fun x ↦ if hx : x ∈ M.verts then (hM hx).choose else x
  have hpartner_adj : ∀ {x : V}, x ∈ M.verts → M.Adj x (partner x) := fun hx ↦ by
    simp only [partner, dite_eq_left hx]
    exact (hM hx).choose_spec.1
  have hA2_maps : ∀ x ∈ A2, partner x ∈ S := fun x hx ↦ by
    have hxMV : x ∈ MV := (Finset.mem_filter.mp hx).1
    have hxM : x ∈ M.verts := (Finset.mem_filter.mp hxMV).2
    have hxS : x ∉ S := (Finset.mem_filter.mp hx).2
    rcases hS (M.adj_sub (hpartner_adj hxM)) with h1 | h2
    · exact absurd h1 hxS
    · exact h2
  have hA2_inj : Set.InjOn partner (A2 : Set V) := by
    intro x hx y hy hxy
    have hxM : x ∈ M.verts := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
    have hyM : y ∈ M.verts := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
    have h1 : M.Adj (partner x) x := (hpartner_adj hxM).symm
    have h2 : M.Adj (partner x) y := hxy ▸ (hpartner_adj hyM).symm
    exact hM.eq_of_adj_left h1 h2
  have hA2 : A2.card ≤ S.card := Finset.card_le_card_of_injOn partner hA2_maps hA2_inj
  rw [hMV_ncard]
  omega

/-- **2-Approximation bound against `SimpleGraph.vertexCoverNum` (Section 2.1)**:
for any maximal matching `M` of a finite graph `G`, `M.verts` is a vertex cover with
`M.verts.encard ≤ 2 * G.vertexCoverNum`. -/
theorem IsMaximalMatching.encard_verts_le_two_mul_vertexCoverNum [Finite V]
    {M : G.Subgraph} (hM : IsMaximalMatching M) :
    M.verts.encard ≤ 2 * G.vertexCoverNum := by
  classical
  obtain ⟨S, hSnum, hS⟩ := G.vertexCoverNum_exists
  have hSfin : S.Finite := Set.toFinite S
  have hbound := ncard_verts_le_two_mul_card_of_isVertexCover hM.1 (S := hSfin.toFinset)
    (by simpa [Set.Finite.coe_toFinset] using hS)
  have hMfin : M.verts.Finite := Set.toFinite M.verts
  rw [← hMfin.cast_ncard_eq, ← hSnum, hSfin.encard_eq_coe_toFinset_card]
  exact_mod_cast hbound

end MaximalMatching

/-! ### 3. Extrema `F_max`, `F_min`, Rank Function `ρ`, and Near-Optimal Sets `L_{ν, C}` -/

/-- The finite collection of all nonempty subsets `A ⊆ V` with `|A| ≤ C`. -/
def nonemptySubsetsLe (V : Type*) [Fintype V] (C : ℕ) : Finset (Finset V) :=
  Finset.univ.filter fun A : Finset V ↦ A.Nonempty ∧ A.card ≤ C

/-- Membership characterization of `nonemptySubsetsLe`. -/
theorem mem_nonemptySubsetsLe {V : Type*} [Fintype V] {C : ℕ} {A : Finset V} :
    A ∈ nonemptySubsetsLe V C ↔ A.Nonempty ∧ A.card ≤ C := by
  simp [nonemptySubsetsLe]

/-- `nonemptySubsetsLe V C` is nonempty whenever `V` is nonempty and `1 ≤ C`. -/
theorem nonemptySubsetsLe_nonempty {V : Type*} [Fintype V] [Nonempty V] {C : ℕ} (hC : 1 ≤ C) :
    (nonemptySubsetsLe V C).Nonempty := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact ⟨{v}, mem_nonemptySubsetsLe.mpr ⟨Finset.singleton_nonempty v, by simpa using hC⟩⟩

section RankAndNearOptimal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `F_{\max} = \max \{F(A) : \emptyset \ne A \subseteq V, |A| \le C\}` (Section 2.2),
returning `0` when the family is empty. -/
noncomputable def fMax (P : MarkovChain V) (C : ℕ) : ℝ :=
  if h : (nonemptySubsetsLe V C).Nonempty then
    (nonemptySubsetsLe V C).sup' h (spreadObjective P)
  else 0

/-- `F_{\min} = \min \{F(A) : \emptyset \ne A \subseteq V, |A| \le C\}` (Section 2.2),
returning `0` when the family is empty. -/
noncomputable def fMin (P : MarkovChain V) (C : ℕ) : ℝ :=
  if h : (nonemptySubsetsLe V C).Nonempty then
    (nonemptySubsetsLe V C).inf' h (spreadObjective P)
  else 0

/-- Every nonempty `A` with `|A| ≤ C` satisfies `F(A) ≤ F_{\max}`. -/
theorem spreadObjective_le_fMax (P : MarkovChain V) {C : ℕ} {A : Finset V}
    (hA : A ∈ nonemptySubsetsLe V C) :
    spreadObjective P A ≤ fMax P C := by
  have hne : (nonemptySubsetsLe V C).Nonempty := ⟨A, hA⟩
  rw [fMax, dite_eq_left hne]
  exact Finset.le_sup' (spreadObjective P) hA

/-- Every nonempty `A` with `|A| ≤ C` satisfies `F_{\min} ≤ F(A)`. -/
theorem fMin_le_spreadObjective (P : MarkovChain V) {C : ℕ} {A : Finset V}
    (hA : A ∈ nonemptySubsetsLe V C) :
    fMin P C ≤ spreadObjective P A := by
  have hne : (nonemptySubsetsLe V C).Nonempty := ⟨A, hA⟩
  rw [fMin, dite_eq_left hne]
  exact Finset.inf'_le (spreadObjective P) hA

/-- `fMax P C` is attained by some nonempty subset `A` with `|A| ≤ C`. -/
theorem exists_spreadObjective_eq_fMax [Nonempty V] (P : MarkovChain V) {C : ℕ} (hC : 1 ≤ C) :
    ∃ A ∈ nonemptySubsetsLe V C, spreadObjective P A = fMax P C := by
  have hne := nonemptySubsetsLe_nonempty (V := V) hC
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image (nonemptySubsetsLe V C) (spreadObjective P) hne
  refine ⟨A, hA, le_antisymm (spreadObjective_le_fMax P hA) ?_⟩
  rw [fMax, dite_eq_left hne]
  exact Finset.sup'_le hne (spreadObjective P) fun B hB ↦ hmax B hB

/-- `fMin P C` is attained by some nonempty subset `A` with `|A| ≤ C`. -/
theorem exists_spreadObjective_eq_fMin [Nonempty V] (P : MarkovChain V) {C : ℕ} (hC : 1 ≤ C) :
    ∃ A ∈ nonemptySubsetsLe V C, spreadObjective P A = fMin P C := by
  have hne := nonemptySubsetsLe_nonempty (V := V) hC
  obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image (nonemptySubsetsLe V C) (spreadObjective P) hne
  refine ⟨A, hA, le_antisymm ?_ (fMin_le_spreadObjective P hA)⟩
  rw [fMin, dite_eq_left hne]
  exact Finset.le_inf' hne (spreadObjective P) fun B hB ↦ hmin B hB

/-- `F_{\min} ≤ F_{\max}` whenever `V` is nonempty and `1 ≤ C`. -/
theorem fMin_le_fMax [Nonempty V] (P : MarkovChain V) {C : ℕ} (hC : 1 ≤ C) :
    fMin P C ≤ fMax P C := by
  obtain ⟨A, hA, hEq⟩ := exists_spreadObjective_eq_fMin P hC
  exact hEq ▸ spreadObjective_le_fMax P hA

/-- `0 ≤ F_{\min}`. -/
theorem fMin_nonneg (P : MarkovChain V) (C : ℕ) : 0 ≤ fMin P C := by
  unfold fMin
  split_ifs with hne
  · exact Finset.le_inf' hne _ fun A _ ↦ spreadObjective_nonneg P A
  · exact le_rfl

/-- **Singleton characterization of `F_{\max}` (Section 2.2)**: `F_{\max}` equals the maximum of
`F({v})` over all one-element subsets `{v} ⊆ V`. -/
theorem fMax_eq_sup_singletons [Nonempty V] {P : MarkovChain V} (hP : IsIrreducible P)
    {C : ℕ} (hC : 1 ≤ C) :
    fMax P C = Finset.univ.sup' Finset.univ_nonempty (fun v : V ↦ spreadObjective P {v}) := by
  have hne := nonemptySubsetsLe_nonempty (V := V) hC
  rw [fMax, dite_eq_left hne]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le hne _ fun A hA ↦ ?_
    obtain ⟨v, hv⟩ := (mem_nonemptySubsetsLe.mp hA).1
    have hle : spreadObjective P A ≤ spreadObjective P {v} :=
      spreadObjective_anti_of_subset hP (Finset.singleton_nonempty v)
        (Finset.singleton_subset_iff.mpr hv)
    exact hle.trans (Finset.le_sup' (fun u : V ↦ spreadObjective P {u}) (Finset.mem_univ v))
  · refine Finset.sup'_le Finset.univ_nonempty _ fun v _ ↦ ?_
    have hv_mem : ({v} : Finset V) ∈ nonemptySubsetsLe V C :=
      mem_nonemptySubsetsLe.mpr ⟨Finset.singleton_nonempty v, by simpa using hC⟩
    exact Finset.le_sup' (spreadObjective P) hv_mem

/-- **Vertex-cover characterization of `F_{\min}` (Section 2.2)**: if `A` is a nonempty vertex
cover of `G` with `|A| = C`, then `F_{\min} = F(A) = N - C`. -/
theorem fMin_eq_of_isVertexCover {P : MarkovChain V} {G : SimpleGraph V}
    (hP : IsIrreducible P) (hPG : IsSupportedOn P G) {A : Finset V}
    (hA : G.IsVertexCover (A : Set V)) (hAne : A.Nonempty) :
    fMin P A.card = spreadObjective P A := by
  have hAmem : A ∈ nonemptySubsetsLe V A.card := mem_nonemptySubsetsLe.mpr ⟨hAne, le_rfl⟩
  have hne : (nonemptySubsetsLe V A.card).Nonempty := ⟨A, hAmem⟩
  refine le_antisymm (fMin_le_spreadObjective P hAmem) ?_
  rw [fMin, dite_eq_left hne]
  refine Finset.le_inf' hne _ fun B hB ↦ ?_
  obtain ⟨hBne, hBcard⟩ := mem_nonemptySubsetsLe.mp hB
  exact isOptimal_of_isVertexCover hP hPG hA hBne hBcard

/-- **Rank function `\rho(A)`** (eq. `E:rank`, Section 2.2, normalized with `\rho(\emptyset) = 0`
as in Section 4): `\rho(A) = (F_{\max} - F(A)) / (F_{\max} - F_{\min})` for nonempty `A`. -/
noncomputable def rankFn (P : MarkovChain V) (C : ℕ) (A : Finset V) : ℝ :=
  if A.Nonempty then (fMax P C - spreadObjective P A) / (fMax P C - fMin P C) else 0

/-- Normalization `\rho(\emptyset) = 0` (Section 4). -/
@[simp]
theorem rankFn_empty (P : MarkovChain V) (C : ℕ) : rankFn P C ∅ = 0 := by
  simp [rankFn]

/-- Formula for `rankFn` on nonempty subsets (eq. `E:rank`). -/
theorem rankFn_of_nonempty (P : MarkovChain V) (C : ℕ) {A : Finset V} (hA : A.Nonempty) :
    rankFn P C A = (fMax P C - spreadObjective P A) / (fMax P C - fMin P C) := by
  simp [rankFn, hA]

/-- For `A ∈ nonemptySubsetsLe V C` and `F_{\min} < F_{\max}`, `0 ≤ \rho(A)`. -/
theorem rankFn_nonneg (P : MarkovChain V) {C : ℕ} (hgap : fMin P C < fMax P C)
    {A : Finset V} (hA : A ∈ nonemptySubsetsLe V C) :
    0 ≤ rankFn P C A := by
  rw [rankFn_of_nonempty P C (mem_nonemptySubsetsLe.mp hA).1]
  exact div_nonneg (sub_nonneg.mpr (spreadObjective_le_fMax P hA)) (sub_pos.mpr hgap).le

/-- For `A ∈ nonemptySubsetsLe V C` and `F_{\min} < F_{\max}`, `\rho(A) ≤ 1`. -/
theorem rankFn_le_one (P : MarkovChain V) {C : ℕ} (hgap : fMin P C < fMax P C)
    {A : Finset V} (hA : A ∈ nonemptySubsetsLe V C) :
    rankFn P C A ≤ 1 := by
  rw [rankFn_of_nonempty P C (mem_nonemptySubsetsLe.mp hA).1, div_le_one (sub_pos.mpr hgap)]
  linarith [fMin_le_spreadObjective P hA]

/-- Optimal sets attaining `F_{\min}` have rank `1` (Section 2.2). -/
theorem rankFn_eq_one_of_eq_fMin (P : MarkovChain V) {C : ℕ} (hgap : fMin P C < fMax P C)
    {A : Finset V} (hA : A.Nonempty) (hmin : spreadObjective P A = fMin P C) :
    rankFn P C A = 1 := by
  rw [rankFn_of_nonempty P C hA, hmin, div_self (sub_pos.mpr hgap).ne']

/-- Worst-performing sets attaining `F_{\max}` have rank `0` (Section 2.2). -/
theorem rankFn_eq_zero_of_eq_fMax (P : MarkovChain V) {C : ℕ} {A : Finset V}
    (hmax : spreadObjective P A = fMax P C) :
    rankFn P C A = 0 := by
  by_cases hA : A.Nonempty
  · rw [rankFn_of_nonempty P C hA, hmax, sub_self, zero_div]
  · simp [rankFn, hA]

/-- Monotonicity of `\rho` on nonempty subsets (Section 4): if `A` is nonempty and `A ⊆ B`,
then `\rho(A) ≤ \rho(B)`. -/
theorem rankFn_mono_of_nonempty {P : MarkovChain V} (hP : IsIrreducible P) {C : ℕ}
    (hgap : fMin P C < fMax P C) {A B : Finset V} (hA : A.Nonempty) (hAB : A ⊆ B) :
    rankFn P C A ≤ rankFn P C B := by
  rw [rankFn_of_nonempty P C hA, rankFn_of_nonempty P C (hA.mono hAB)]
  exact div_le_div_of_nonneg_right (sub_le_sub_left (spreadObjective_anti_of_subset hP hA hAB) _)
    (sub_pos.mpr hgap).le

/-- Monotonicity of `\rho` on all subsets of cardinality `≤ C` (including `\emptyset`). -/
theorem rankFn_mono_of_le_card {P : MarkovChain V} (hP : IsIrreducible P) {C : ℕ}
    (hgap : fMin P C < fMax P C) {A B : Finset V} (hAB : A ⊆ B) (hBcard : B.card ≤ C) :
    rankFn P C A ≤ rankFn P C B := by
  by_cases hA : A.Nonempty
  · exact rankFn_mono_of_nonempty hP hgap hA hAB
  · have hA0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    rw [hA0, rankFn_empty]
    by_cases hB : B.Nonempty
    · exact rankFn_nonneg P hgap (mem_nonemptySubsetsLe.mpr ⟨hB, hBcard⟩)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hB, rankFn_empty]

/-- **Submodularity of `\rho` on intersecting nonempty subsets (Section 4)**: whenever
`(A ∩ B).Nonempty`, `\rho(A ∪ B) + \rho(A ∩ B) ≤ \rho(A) + \rho(B)`. -/
theorem rankFn_submodular_of_inter_nonempty {P : MarkovChain V} (hP : IsIrreducible P) {C : ℕ}
    (hgap : fMin P C < fMax P C) {A B : Finset V} (hAB : (A ∩ B).Nonempty) :
    rankFn P C (A ∪ B) + rankFn P C (A ∩ B) ≤ rankFn P C A + rankFn P C B := by
  have hA : A.Nonempty := hAB.mono Finset.inter_subset_left
  have hB : B.Nonempty := hAB.mono Finset.inter_subset_right
  have hAuB : (A ∪ B).Nonempty := hA.mono Finset.subset_union_left
  rw [rankFn_of_nonempty P C hAuB, rankFn_of_nonempty P C hAB, rankFn_of_nonempty P C hA,
    rankFn_of_nonempty P C hB, ← add_div, ← add_div]
  have hsup := spreadObjective_supermodular hP hAB
  exact div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hgap).le

/-- Bridge to `TauCeti.IsSubmodular`: shifting `rankFn P C` by any fixed base vertex `v₀ : V`
produces a globally submodular set function on `Finset V`. -/
theorem isSubmodular_rankFn_insert {P : MarkovChain V} (hP : IsIrreducible P) {C : ℕ}
    (hgap : fMin P C < fMax P C) (v₀ : V) :
    TauCeti.IsSubmodular (fun A : Finset V ↦ rankFn P C (insert v₀ A)) := by
  rw [TauCeti.isSubmodular_def]
  intro A B
  have hu : insert v₀ (A ⊔ B) = insert v₀ A ∪ insert v₀ B := by
    ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
  have hi : insert v₀ (A ⊓ B) = insert v₀ A ∩ insert v₀ B := by
    ext x; simp only [Finset.mem_insert, Finset.mem_inter]; tauto
  rw [hu, hi]
  exact rankFn_submodular_of_inter_nonempty hP hgap
    ⟨v₀, Finset.mem_inter.mpr ⟨Finset.mem_insert_self v₀ A, Finset.mem_insert_self v₀ B⟩⟩

/-- **Class of optimal and near-optimal sets `L_{\nu, C}`** (eq. `E:Lck`, Section 2.2):
nonempty subsets `A ⊆ V` with `|A| ≤ C` and `\rho(A) ≥ \nu`. -/
noncomputable def nearOptimalClass (P : MarkovChain V) (ν : ℝ) (C : ℕ) : Finset (Finset V) :=
  Finset.univ.filter fun A : Finset V ↦ A.Nonempty ∧ A.card ≤ C ∧ ν ≤ rankFn P C A

/-- Membership characterization of `nearOptimalClass`. -/
theorem mem_nearOptimalClass {P : MarkovChain V} {ν : ℝ} {C : ℕ} {A : Finset V} :
    A ∈ nearOptimalClass P ν C ↔ A.Nonempty ∧ A.card ≤ C ∧ ν ≤ rankFn P C A := by
  simp [nearOptimalClass]

/-- For `0 < \nu`, `A.Nonempty` is redundant in eq. (`E:Lck`) because
`\rho(\emptyset) = 0 < \nu`. -/
theorem mem_nearOptimalClass_iff_of_pos {P : MarkovChain V} {ν : ℝ} (hν : 0 < ν) {C : ℕ}
    {A : Finset V} :
    A ∈ nearOptimalClass P ν C ↔ A.card ≤ C ∧ ν ≤ rankFn P C A := by
  rw [mem_nearOptimalClass]
  refine ⟨fun h ↦ h.2, fun ⟨hcard, hrank⟩ ↦ ⟨?_, hcard, hrank⟩⟩
  by_contra hnot
  have h0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnot
  rw [h0, rankFn_empty] at hrank
  linarith

/-- For `1 ≤ C`, `F_{\min} < F_{\max}`, and `\nu ≤ 1`, the class `L_{\nu, C}` is nonempty. -/
theorem nearOptimalClass_nonempty [Nonempty V] (P : MarkovChain V) {ν : ℝ} {C : ℕ}
    (hC : 1 ≤ C) (hgap : fMin P C < fMax P C) (hν : ν ≤ 1) :
    (nearOptimalClass P ν C).Nonempty := by
  obtain ⟨A, hA, hmin⟩ := exists_spreadObjective_eq_fMin P hC
  obtain ⟨hAne, hAcard⟩ := mem_nonemptySubsetsLe.mp hA
  refine ⟨A, mem_nearOptimalClass.mpr ⟨hAne, hAcard, ?_⟩⟩
  rw [rankFn_eq_one_of_eq_fMin P hgap hAne hmin]
  exact hν

/-- **Upward closure of `L_{\nu, C}` (Sections 1 & 2.2)**: if `A ∈ L_{\nu, C}`, `A ⊆ B`, and
`|B| ≤ C`, then `B ∈ L_{\nu, C}`. -/
theorem superset_mem_nearOptimalClass {P : MarkovChain V} (hP : IsIrreducible P) {ν : ℝ} {C : ℕ}
    (hgap : fMin P C < fMax P C) {A B : Finset V} (hA : A ∈ nearOptimalClass P ν C)
    (hAB : A ⊆ B) (hBcard : B.card ≤ C) :
    B ∈ nearOptimalClass P ν C := by
  obtain ⟨hAne, _, hArank⟩ := mem_nearOptimalClass.mp hA
  exact mem_nearOptimalClass.mpr
    ⟨hAne.mono hAB, hBcard, hArank.trans (rankFn_mono_of_nonempty hP hgap hAne hAB)⟩

end RankAndNearOptimal

/-! ### 4. Greedy Extension Algorithm and Quality Guarantee (Section 2.2) -/

section GreedyExtension

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One step of greedy augmentation: given `A ⊂ V`, add a vertex `x ∉ A` minimizing
`spreadObjective P (insert x A)`; returns `A` if `A = univ`. -/
noncomputable def greedyStep (P : MarkovChain V) (A : Finset V) : Finset V :=
  if h : (univ \ A).Nonempty then
    insert (Finset.exists_min_image (univ \ A) (fun x ↦ spreadObjective P (insert x A)) h).choose A
  else A

/-- `k`-step iterated greedy extension of a seed set `A` (Section 2.2). -/
noncomputable def greedyExtend (P : MarkovChain V) (A : Finset V) (k : ℕ) : Finset V :=
  (greedyStep P)^[k] A

/-- `A ⊆ greedyStep P A`. -/
theorem subset_greedyStep (P : MarkovChain V) (A : Finset V) : A ⊆ greedyStep P A := by
  unfold greedyStep
  split_ifs with h
  · exact Finset.subset_insert _ _
  · exact Finset.Subset.rfl

/-- If `|A| < |V|`, one greedy step increases cardinality by `1`. -/
theorem card_greedyStep (P : MarkovChain V) {A : Finset V} (hcard : A.card < Fintype.card V) :
    (greedyStep P A).card = A.card + 1 := by
  have hne : (univ \ A).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ]
    omega
  rw [greedyStep, dite_eq_left hne]
  have hmem := (Finset.exists_min_image (univ \ A) (fun x ↦ spreadObjective P (insert x A))
    hne).choose_spec.1
  exact Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hmem).2

/-- Optimality of a single greedy step among all one-element extensions of `A`. -/
theorem spreadObjective_greedyStep_le (P : MarkovChain V) {A : Finset V} {y : V} (hy : y ∉ A) :
    spreadObjective P (greedyStep P A) ≤ spreadObjective P (insert y A) := by
  have hy_mem : y ∈ univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩
  have hne : (univ \ A).Nonempty := ⟨y, hy_mem⟩
  rw [greedyStep, dite_eq_left hne]
  exact (Finset.exists_min_image (univ \ A) (fun x ↦ spreadObjective P (insert x A))
    hne).choose_spec.2 y hy_mem

/-- `A ⊆ greedyExtend P A k` for all `k`. -/
theorem subset_greedyExtend (P : MarkovChain V) (A : Finset V) (k : ℕ) :
    A ⊆ greedyExtend P A k := by
  induction k with
  | zero => exact Finset.Subset.rfl
  | succ k ih =>
    rw [greedyExtend, Function.iterate_succ_apply']
    exact ih.trans (subset_greedyStep P _)

/-- Cardinality after `k` greedy steps when `|A| + k ≤ |V|`. -/
theorem card_greedyExtend (P : MarkovChain V) {A : Finset V} {k : ℕ}
    (hk : A.card + k ≤ Fintype.card V) :
    (greedyExtend P A k).card = A.card + k := by
  induction k with
  | zero => simp [greedyExtend]
  | succ k ih =>
    have hstep : greedyExtend P A (k + 1) = greedyStep P (greedyExtend P A k) :=
      Function.iterate_succ_apply' (greedyStep P) k A
    have hprev := ih (by omega)
    rw [hstep, card_greedyStep P (by rw [hprev]; omega), hprev]
    omega

/-- **Quality guarantee for greedy extension (Section 2.2)**: greedily extending any seed set
`A ∈ L_{\nu, C}` from cardinality `|A|` to `K` (`|A| ≤ K ≤ C ≤ |V|`) yields a set of cardinality
`K` that remains in `L_{\nu, C}` (and hence has rank `≥ \nu`). -/
theorem greedyExtend_mem_nearOptimalClass {P : MarkovChain V} (hP : IsIrreducible P)
    {ν : ℝ} {C K : ℕ} (hgap : fMin P C < fMax P C) {A : Finset V}
    (hA : A ∈ nearOptimalClass P ν C) (hAK : A.card ≤ K) (hKC : K ≤ C)
    (hCV : C ≤ Fintype.card V) :
    greedyExtend P A (K - A.card) ∈ nearOptimalClass P ν C ∧
      (greedyExtend P A (K - A.card)).card = K ∧
      ν ≤ rankFn P C (greedyExtend P A (K - A.card)) := by
  have hcard : (greedyExtend P A (K - A.card)).card = K := by
    rw [card_greedyExtend P (by omega)]
    omega
  have hmem : greedyExtend P A (K - A.card) ∈ nearOptimalClass P ν C :=
    superset_mem_nearOptimalClass hP hgap hA (subset_greedyExtend P A (K - A.card))
      (hcard.le.trans hKC)
  exact ⟨hmem, hcard, (mem_nearOptimalClass.mp hmem).2.2⟩

/-- **Offered approximation guarantee (Section 2.2)**: starting from any nonempty collection
`Seeds ⊆ L_{\nu, C}` of sets of cardinality `m ≤ K ≤ C ≤ |V|`, the best (minimum-`F`) greedy
extension to size `K` lies in `L_{\nu, C}`, has size `K`, and has rank `≥ \nu`. -/
theorem exists_bestGreedyExtension_mem_nearOptimalClass {P : MarkovChain V} (hP : IsIrreducible P)
    {ν : ℝ} {C K m : ℕ} (hgap : fMin P C < fMax P C) {Seeds : Finset (Finset V)}
    (hSeeds_ne : Seeds.Nonempty) (hSeeds_sub : Seeds ⊆ nearOptimalClass P ν C)
    (hSeeds_card : ∀ S ∈ Seeds, S.card = m) (hmK : m ≤ K) (hKC : K ≤ C)
    (hCV : C ≤ Fintype.card V) :
    ∃ A ∈ Seeds,
      let B := greedyExtend P A (K - m)
      B ∈ nearOptimalClass P ν C ∧ B.card = K ∧ ν ≤ rankFn P C B ∧
        ∀ S ∈ Seeds, spreadObjective P B ≤ spreadObjective P (greedyExtend P S (K - m)) := by
  obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image Seeds
    (fun S ↦ spreadObjective P (greedyExtend P S (K - m))) hSeeds_ne
  have hAcard : A.card = m := hSeeds_card A hA
  have hres := greedyExtend_mem_nearOptimalClass hP hgap (hSeeds_sub hA) (hAcard.le.trans hmK)
    hKC hCV
  rw [hAcard] at hres
  exact ⟨A, hA, hres.1, hres.2.1, hres.2.2, hmin⟩

end GreedyExtension

end Papers.arxiv_1401_6963
