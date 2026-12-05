module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, Paul Fisher, Bettina Wilkens,
   Mokhwetha Mabula, Vivian Mukungunugwa, "Characteristics of Finite Jaco Graphs, $J_n(1), n \in
   \Bbb N$", arXiv:1404.0484 (v1), https://arxiv.org/abs/1404.0484. Original paper copyright (c)
   2014 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.PNat.Interval
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Subgraph
public import PaperLib.Combinatorics.Digraph.Tournament

/-!
# Section 1: Infinite and Finite Jaco Graphs, Jaconian Vertices, and Degree Structure

This module formalizes Section 1 of Kok, Fisher, Wilkens, Mabula, and Mukungunugwa,
*Characteristics of Finite Jaco Graphs, $J_n(1), n \in \mathbb{N}$* (`arXiv:1404.0484v1`),
together with the foundational reach and degree recurrence theory under standard Lean axioms.

In the source paper $\mathbb{N} = \{1, 2, 3, \dots\}$, so the vertex set of the infinite Jaco
graph $J_\infty(1)$ is modeled by `ℕ+` (`PNat`) and the vertex set of the finite Jaco graph
$J_n(1)$ ($n : ℕ+$) is modeled by `Set.Iic n = {v : ℕ+ | v ≤ n}`.

## Main declarations

- `Papers.«arxiv-1404.0484».jacoInf`, `Papers.«arxiv-1404.0484».jacoInfInDegree`,
  `Papers.«arxiv-1404.0484».jacoInfOutDegree`, `Papers.«arxiv-1404.0484».jacoReach`:
  the infinite Jaco graph $J_\infty(1)$, its vertex in-degree $d^-(v_i)$ and out-degree
  $d^+(v_i)$, and the reach $2i - d^-(v_i) = i + d^+(v_i)$.
- `Papers.«arxiv-1404.0484».jacoReach_strictMono`,
  `Papers.«arxiv-1404.0484».jacoInfInDegree_of_jacoReach_eq`,
  `Papers.«arxiv-1404.0484».jacoInfOutDegree_of_jacoReach_eq`,
  `Papers.«arxiv-1404.0484».jacoInfOutDegree_lt_add_two`:
  strict monotonicity of reach, step recurrences for $d^-(v_{i+1})$ and $d^+(v_{i+1})$, exact
  degree formulas from reach, and gap bounds on the reach sequence.
- `Papers.«arxiv-1404.0484».jacoGraph`, `Papers.«arxiv-1404.0484».jacoSubgraph`,
  `Papers.«arxiv-1404.0484».jacoUnderlyingGraph`, `Papers.«arxiv-1404.0484».jacoDegree`,
  `Papers.«arxiv-1404.0484».jacoMaxDegree`, `Papers.«arxiv-1404.0484».jaconianVertices`,
  `Papers.«arxiv-1404.0484».jaconianSet`, `Papers.«arxiv-1404.0484».primeJaconian`,
  `Papers.«arxiv-1404.0484».hopeVerts`, `Papers.«arxiv-1404.0484».hopeSubgraph`,
  `Papers.«arxiv-1404.0484».hopeDigraph`, `Papers.«arxiv-1404.0484».atDegree`:
  finite Jaco graphs $J_n(1)$, underlying simple graphs, Jaconian sets $\mathbb{J}(J_n(1))$,
  prime Jaconian vertices, Hope subgraphs $\mathbb{H}(J_n(1))$, and at-degrees $d^*(v_i)@v_k$.
- `Papers.«arxiv-1404.0484».jacoDegree_eq_val_of_le_primeJaconian`,
  `Papers.«arxiv-1404.0484».jacoMaxDegree_mono`,
  `Papers.«arxiv-1404.0484».inDegree_jacoGraph_eq_jacoDegree_self`,
  `Papers.«arxiv-1404.0484».primeJaconian_eq_of_jacoDegree_eq_of_adj`,
  `Papers.«arxiv-1404.0484».natAbs_jacoDegree_sub_le_one`,
  `Papers.«arxiv-1404.0484».jacoMaxDegree_add_one_eq_or_eq_succ`:
  Properties 1–3, Lemmas 1.1–1.2, and Corollary 1.3.

## Source correspondence

- Definition 1.1 (lines 54–56): `jacoInf`, `jacoInf_adj_iff`, `jacoInfInDegree`,
  `jacoInfOutDegree`, `jacoReach`.
- Definition 1.2 (lines 57–59): `jacoGraph`, `jacoSubgraph`, `jacoUnderlyingGraph`.
- Definition 1.3 (lines 60–62): `jacoDegree`, `jacoMaxDegree`, `jaconianVertices`, `jaconianSet`.
- Definition 1.4 (lines 63–65): `primeJaconian`, `primeJaconianVertex`.
- Definition 1.5 (lines 66–68): `hopeVerts`, `hopeSubgraph`, `hopeDigraph`,
  `isTournament_hopeDigraph`, `toSimpleGraphInclusive_hopeDigraph`.
- Definition 1.6 (lines 69–71): `atDegree`, `atDegree_eq_jacoDegree`.
- Definition 1.7 (lines 72–74): `jacoInfOutDegree_add_jacoInfInDegree`,
  `jacoDegree_eq_outDegree_add_inDegree`.
- Property 1 (line 75): `jacoDegree_eq_val_of_le_primeJaconian`, `not_jacoDegree_one_eq_val`.
- Property 2 (line 76): `jacoMaxDegree_mono`.
- Property 3 (line 77): `inDegree_jacoGraph_eq_jacoDegree_self`.
- Lemma 1.1 (lines 79–84): `primeJaconian_eq_of_jacoDegree_eq_of_adj`.
- Lemma 1.2 (lines 85–91): `natAbs_jacoDegree_sub_le_one`, `jacoDegree_succ_le_and_le_succ`.
- Corollary 1.3 (lines 92–97): `jacoMaxDegree_add_one_eq_or_eq_succ`.

## Formalization Notes

- Property 1 (`main.tex` line 75) asserts $d(v_m) = m$ for all $m \in \{1, \dots, i\}$ where $v_i$
  is the prime Jaconian vertex of $J_n(1)$, without excluding the trivial one-vertex graph $n = 1$.
  For $n = 1$, $J_1(1)$ has a single isolated vertex $v_1$ of degree $0 \neq 1$, so $v_1$ is the
  prime Jaconian vertex yet $d(v_1) = 0$ (`not_jacoDegree_one_eq_val`). For every $n \ge 2$, the
  equality holds unconditionally (`jacoDegree_eq_val_of_le_primeJaconian`).
-/

public section

namespace Papers.arxiv_1404_0484

/-! ### 1. Infinite Jaco Graph, In-Degree, Out-Degree, and Reach -/

/-- Auxiliary well-founded in-degree recursion on `ℕ` used to construct `jacoInf` without
circularity. -/
private def jacoInDegAux : ℕ → ℕ :=
  WellFounded.fix Nat.lt_wfRel.wf fun i rec ↦
    ((Finset.Ico 1 i).attach.filter fun u ↦
      i ≤ 2 * u.1 - rec u.1 (Finset.mem_Ico.mp u.2).2).card

private lemma jacoInDegAux_eq (i : ℕ) :
    jacoInDegAux i = ((Finset.Ico 1 i).filter fun u ↦ i ≤ 2 * u - jacoInDegAux u).card := by
  rw [jacoInDegAux, WellFounded.fix_eq]
  refine Finset.card_bij (fun u _ ↦ u.1)
    (fun u hu ↦ by
      rcases Finset.mem_filter.mp hu with ⟨_, hle⟩
      exact Finset.mem_filter.mpr ⟨u.2, hle⟩)
    (fun u₁ _ u₂ _ h ↦ Subtype.ext h)
    (fun u hu ↦ by
      rcases Finset.mem_filter.mp hu with ⟨huIco, hle⟩
      exact ⟨⟨u, huIco⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hle⟩, rfl⟩)

/-- The infinite Jaco graph $J_\infty(1)$ on vertex set `ℕ+`, where an arc `(i, j)` is present if
and only if `i < j` and `j ≤ 2 * i - d⁻(v_i)`. -/
def jacoInf : Digraph ℕ+ :=
  { Adj := fun i j ↦ i < j ∧ (j : ℕ) ≤ 2 * (i : ℕ) - jacoInDegAux i }

/-- The in-degree $d^-(v_i)$ of vertex $v_i$ in the infinite Jaco graph $J_\infty(1)$, defined as
the cardinality of its genuine in-neighborhood in `jacoInf`. -/
noncomputable def jacoInfInDegree (i : ℕ+) : ℕ :=
  (jacoInf.inNeighborSet i).ncard

/-- Definitional unfolding of `jacoInfInDegree`. -/
lemma jacoInfInDegree_def (i : ℕ+) : jacoInfInDegree i = (jacoInf.inNeighborSet i).ncard := by
  rfl

/-- The out-degree $d^+(v_i)$ of vertex $v_i$ in the infinite Jaco graph $J_\infty(1)$, defined as
the cardinality of its genuine out-neighborhood in `jacoInf`. -/
noncomputable def jacoInfOutDegree (i : ℕ+) : ℕ :=
  (jacoInf.outNeighborSet i).ncard

/-- Definitional unfolding of `jacoInfOutDegree`. -/
lemma jacoInfOutDegree_def (i : ℕ+) : jacoInfOutDegree i = (jacoInf.outNeighborSet i).ncard := by
  rfl

/-- Every in-neighbor of `i` in `jacoInf` is strictly smaller than `i`. -/
theorem lt_of_jacoInf_adj {i j : ℕ+} (h : jacoInf.Adj i j) : i < j := h.1

/-- The in-neighborhood of every vertex `i` in `jacoInf` is finite. -/
theorem finite_inNeighborSet_jacoInf (i : ℕ+) : (jacoInf.inNeighborSet i).Finite :=
  (Set.finite_Iio i).subset fun _ hu ↦ hu.1

/-- The out-neighborhood of every vertex `i` in `jacoInf` is finite. -/
theorem finite_outNeighborSet_jacoInf (i : ℕ+) : (jacoInf.outNeighborSet i).Finite := by
  refine (Set.finite_Icc 1 ⟨2 * (i : ℕ), Nat.mul_pos (by decide) i.2⟩).subset fun j hj ↦ ?_
  refine ⟨j.2, ?_⟩
  change (j : ℕ) ≤ 2 * (i : ℕ)
  exact le_trans hj.2 (Nat.sub_le _ _)

private lemma inNeighborSet_jacoInf_image_val (i : ℕ+) :
    (fun v : ℕ+ ↦ (v : ℕ)) '' (jacoInf.inNeighborSet i) =
      ↑((Finset.Ico 1 (i : ℕ)).filter fun u ↦ (i : ℕ) ≤ 2 * u - jacoInDegAux u) := by
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hv' : v < i ∧ (i : ℕ) ≤ 2 * (v : ℕ) - jacoInDegAux v := hv
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨v.2, hv'.1⟩, hv'.2⟩)
  · intro hu
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hu) with ⟨huIco, hle⟩
    rcases Finset.mem_Ico.mp huIco with ⟨hu1, hult⟩
    exact ⟨⟨u, hu1⟩, ⟨hult, hle⟩, rfl⟩

private lemma jacoInfInDegree_eq_aux (i : ℕ+) : jacoInfInDegree i = jacoInDegAux i := by
  rw [jacoInfInDegree_def, ← Set.ncard_image_of_injective (jacoInf.inNeighborSet i)
    PNat.coe_injective, inNeighborSet_jacoInf_image_val, Set.ncard_coe_finset, jacoInDegAux_eq]

/-- Fixed-point characterization of adjacency in the infinite Jaco graph $J_\infty(1)$: `(i, j)` is
an arc if and only if `i < j` and `j ≤ 2 * i - d⁻(v_i)`. -/
@[simp, grind =]
theorem jacoInf_adj_iff {i j : ℕ+} :
    jacoInf.Adj i j ↔ i < j ∧ (j : ℕ) ≤ 2 * (i : ℕ) - jacoInfInDegree i := by
  rw [jacoInfInDegree_eq_aux]
  rfl

/-- Decidability of adjacency in the infinite Jaco graph `jacoInf`. -/
noncomputable instance instDecidableRelJacoInfAdj : DecidableRel jacoInf.Adj :=
  fun i j ↦ decidable_of_iff' (i < j ∧ (j : ℕ) ≤ 2 * (i : ℕ) - jacoInfInDegree i) jacoInf_adj_iff

/-- The infinite Jaco graph `jacoInf` is an oriented (asymmetric) digraph. -/
theorem isOriented_jacoInf : jacoInf.IsOriented :=
  fun _ _ huv hvu ↦ lt_asymm huv.1 hvu.1

/-- The infinite Jaco graph `jacoInf` is loopless. -/
theorem isLoopless_jacoInf : jacoInf.IsLoopless :=
  isOriented_jacoInf.isLoopless

/-- In-neighborhood Finset representation for `jacoInf`. -/
theorem inNeighborSet_jacoInf_eq_coe_filter (i : ℕ+) :
    jacoInf.inNeighborSet i =
      ↑((Finset.Ico 1 i).filter fun u : ℕ+ ↦ (i : ℕ) ≤ 2 * (u : ℕ) - jacoInfInDegree u) := by
  ext u
  change jacoInf.Adj u i ↔ u ∈ (Finset.Ico 1 i).filter
    fun u : ℕ+ ↦ (i : ℕ) ≤ 2 * (u : ℕ) - jacoInfInDegree u
  rw [jacoInf_adj_iff, Finset.mem_filter, Finset.mem_Ico]
  exact ⟨fun ⟨hlt, hle⟩ ↦ ⟨⟨u.2, hlt⟩, hle⟩, fun ⟨⟨_, hlt⟩, hle⟩ ↦ ⟨hlt, hle⟩⟩

/-- Every vertex `i` in `jacoInf` has `jacoInfInDegree i < i`. -/
theorem jacoInfInDegree_lt_val (i : ℕ+) : jacoInfInDegree i < (i : ℕ) := by
  rw [jacoInfInDegree_eq_aux, jacoInDegAux_eq]
  have hle : ((Finset.Ico 1 (i : ℕ)).filter fun u ↦ (i : ℕ) ≤ 2 * u - jacoInDegAux u).card ≤
      (Finset.Ico 1 (i : ℕ)).card := Finset.card_filter_le _ _
  rw [Nat.card_Ico] at hle
  have hi : 1 ≤ (i : ℕ) := i.2
  omega

/-- Every vertex `i` in `jacoInf` has an outgoing arc to `i + 1`. -/
theorem jacoInf_adj_succ (i : ℕ+) : jacoInf.Adj i (i + 1) := by
  rw [jacoInf_adj_iff]
  have hlt := jacoInfInDegree_lt_val i
  refine ⟨PNat.lt_add_right i 1, ?_⟩
  change (i : ℕ) + 1 ≤ 2 * (i : ℕ) - jacoInfInDegree i
  omega

/-- Explicit characterization of `jacoInf.outNeighborSet i`. -/
theorem outNeighborSet_jacoInf_eq (i : ℕ+) :
    jacoInf.outNeighborSet i = {j : ℕ+ | i < j ∧ (j : ℕ) ≤ 2 * (i : ℕ) - jacoInfInDegree i} := by
  ext j
  exact jacoInf_adj_iff

/-- The reach $2i - d^-(v_i)$ of vertex $v_i$ in $J_\infty(1)$, i.e., the largest vertex index
receiving an arc from $v_i$. -/
noncomputable def jacoReach (i : ℕ+) : ℕ :=
  2 * (i : ℕ) - jacoInfInDegree i

/-- Definitional unfolding of `jacoReach`. -/
lemma jacoReach_def (i : ℕ+) : jacoReach i = 2 * (i : ℕ) - jacoInfInDegree i := by
  rfl

/-- Adjacency in `jacoInf` in terms of `jacoReach`: `(i, j)` is an arc iff `i < j` and
`j ≤ jacoReach i`. -/
theorem jacoInf_adj_iff_lt_and_le_jacoReach {i j : ℕ+} :
    jacoInf.Adj i j ↔ i < j ∧ (j : ℕ) ≤ jacoReach i := by
  rw [jacoInf_adj_iff, jacoReach_def]

/-- Every vertex `i` satisfies `i + 1 ≤ jacoReach i`. -/
theorem succ_le_jacoReach (i : ℕ+) : (i : ℕ) + 1 ≤ jacoReach i := by
  have hlt := jacoInfInDegree_lt_val i
  rw [jacoReach_def]
  omega

/-- Every vertex `i` satisfies `(i : ℕ) < jacoReach i`. -/
theorem val_lt_jacoReach (i : ℕ+) : (i : ℕ) < jacoReach i :=
  succ_le_jacoReach i

/-- `jacoReach i` is always positive. -/
theorem jacoReach_pos (i : ℕ+) : 0 < jacoReach i :=
  lt_trans i.2 (val_lt_jacoReach i)

/-- The out-neighborhood of `i` in `jacoInf` mapped to `ℕ` is `Finset.Ioc (i : ℕ) (jacoReach i)`. -/
private lemma outNeighborSet_jacoInf_image_val (i : ℕ+) :
    (fun v : ℕ+ ↦ (v : ℕ)) '' (jacoInf.outNeighborSet i) = ↑(Finset.Ioc (i : ℕ) (jacoReach i)) := by
  ext m
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj' : i < j ∧ (j : ℕ) ≤ jacoReach i := jacoInf_adj_iff_lt_and_le_jacoReach.mp hj
    exact Finset.mem_coe.mpr (Finset.mem_Ioc.mpr ⟨hj'.1, hj'.2⟩)
  · intro hm
    rcases Finset.mem_Ioc.mp (Finset.mem_coe.mp hm) with ⟨hlt, hle⟩
    have hmpos : 0 < m := lt_trans i.2 hlt
    exact ⟨⟨m, hmpos⟩, jacoInf_adj_iff_lt_and_le_jacoReach.mpr ⟨hlt, hle⟩, rfl⟩

/-- Out-degree minus-in-degree formula in $J_\infty(1)$: $d^+(v_n) = n - d^-(v_n)$. -/
theorem jacoInfOutDegree_eq_sub (n : ℕ+) : jacoInfOutDegree n = (n : ℕ) - jacoInfInDegree n := by
  rw [jacoInfOutDegree_def, ← Set.ncard_image_of_injective (jacoInf.outNeighborSet n)
    PNat.coe_injective, outNeighborSet_jacoInf_image_val, Set.ncard_coe_finset, Nat.card_Ioc,
    jacoReach_def]
  have hlt := jacoInfInDegree_lt_val n
  omega

/-- Total degree balance in $J_\infty(1)$: $d^+(v_n) + d^-(v_n) = n$. -/
theorem jacoInfOutDegree_add_jacoInfInDegree (n : ℕ+) :
    jacoInfOutDegree n + jacoInfInDegree n = (n : ℕ) := by
  have hlt := jacoInfInDegree_lt_val n
  rw [jacoInfOutDegree_eq_sub]
  omega

/-- In-degree in terms of out-degree in $J_\infty(1)$: $d^-(v_n) = n - d^+(v_n)$. -/
theorem jacoInfInDegree_eq_sub (n : ℕ+) : jacoInfInDegree n = (n : ℕ) - jacoInfOutDegree n := by
  have h := jacoInfOutDegree_add_jacoInfInDegree n
  omega

/-- Every vertex in $J_\infty(1)$ has positive out-degree. -/
theorem jacoInfOutDegree_pos (n : ℕ+) : 0 < jacoInfOutDegree n := by
  have hlt := jacoInfInDegree_lt_val n
  rw [jacoInfOutDegree_eq_sub]
  omega

/-- Every vertex in $J_\infty(1)$ has out-degree at most its index. -/
theorem jacoInfOutDegree_le_val (n : ℕ+) : jacoInfOutDegree n ≤ (n : ℕ) := by
  rw [jacoInfOutDegree_eq_sub]
  exact Nat.sub_le _ _

/-- Reach equals vertex index plus out-degree: `jacoReach i = i + d⁺(v_i)`. -/
theorem jacoReach_eq_add_outDegree (i : ℕ+) : jacoReach i = (i : ℕ) + jacoInfOutDegree i := by
  have hlt := jacoInfInDegree_lt_val i
  rw [jacoReach_def, jacoInfOutDegree_eq_sub]
  omega

/-! ### 2. Core Reach and Degree Recurrence Engine -/

private lemma pnat_strictMono_of_lt_add_one {β : Type*} [Preorder β] {f : ℕ+ → β}
    (h : ∀ i : ℕ+, f i < f (i + 1)) : StrictMono f := by
  have hg : StrictMono (fun n : ℕ ↦ f n.succPNat) :=
    strictMono_nat_of_lt_succ fun n ↦ by
      have heq : (n + 1).succPNat = n.succPNat + 1 := Subtype.ext rfl
      rw [heq]
      exact h n.succPNat
  intro a b hab
  have ha : (a.natPred).succPNat = a := OrderIso.pnatIsoNat.symm_apply_apply a
  have hb : (b.natPred).succPNat = b := OrderIso.pnatIsoNat.symm_apply_apply b
  rw [← ha, ← hb]
  exact hg (PNat.natPred_lt_natPred.mpr hab)

private lemma pnat_monotone_of_le_add_one {β : Type*} [Preorder β] {f : ℕ+ → β}
    (h : ∀ i : ℕ+, f i ≤ f (i + 1)) : Monotone f := by
  have hg : Monotone (fun n : ℕ ↦ f n.succPNat) :=
    monotone_nat_of_le_succ fun n ↦ by
      have heq : (n + 1).succPNat = n.succPNat + 1 := Subtype.ext rfl
      rw [heq]
      exact h n.succPNat
  intro a b hab
  have ha : (a.natPred).succPNat = a := OrderIso.pnatIsoNat.symm_apply_apply a
  have hb : (b.natPred).succPNat = b := OrderIso.pnatIsoNat.symm_apply_apply b
  rw [← ha, ← hb]
  exact hg (PNat.natPred_le_natPred.mpr hab)

/-- Decomposition of `jacoInf.inNeighborSet (i + 1)`: an incoming arc to `i + 1` comes either from
`i` itself or from a vertex `u < i` with `jacoReach u ≥ i + 1`. -/
theorem inNeighborSet_jacoInf_add_one (i : ℕ+) :
    jacoInf.inNeighborSet (i + 1) =
      insert i {u : ℕ+ | u < i ∧ (i : ℕ) + 1 ≤ jacoReach u} := by
  ext u
  simp only [Digraph.mem_inNeighborSet_iff, jacoInf_adj_iff_lt_and_le_jacoReach, Set.mem_insert_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hlt, hle⟩
    have hule : u ≤ i := PNat.lt_add_one_iff.mp hlt
    rcases lt_or_eq_of_le hule with hult | rfl
    · exact .inr ⟨hult, hle⟩
    · exact .inl rfl
  · rintro (rfl | ⟨hult, hle⟩)
    · exact ⟨PNat.lt_add_right u 1, succ_le_jacoReach u⟩
    · exact ⟨lt_trans hult (PNat.lt_add_right i 1), hle⟩

/-- Decomposition of `jacoInf.inNeighborSet i` into vertices `u < i` with `jacoReach u = i` and
vertices `u < i` with `jacoReach u ≥ i + 1`. -/
theorem inNeighborSet_jacoInf_eq_union (i : ℕ+) :
    jacoInf.inNeighborSet i =
      {u : ℕ+ | u < i ∧ jacoReach u = (i : ℕ)} ∪
        {u : ℕ+ | u < i ∧ (i : ℕ) + 1 ≤ jacoReach u} := by
  ext u
  simp only [Digraph.mem_inNeighborSet_iff, jacoInf_adj_iff_lt_and_le_jacoReach, Set.mem_union,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hlt, hle⟩
    rcases eq_or_lt_of_le hle with heq | hgt
    · exact .inl ⟨hlt, heq.symm⟩
    · exact .inr ⟨hlt, hgt⟩
  · rintro (⟨hlt, heq⟩ | ⟨hlt, hgt⟩)
    · exact ⟨hlt, heq.ge⟩
    · exact ⟨hlt, le_of_lt hgt⟩

/-- Any vertex `u` with `jacoReach u = i` must satisfy `u < i`. -/
theorem lt_of_jacoReach_eq {u i : ℕ+} (h : jacoReach u = (i : ℕ)) : u < i := by
  have hlt := val_lt_jacoReach u
  rw [h] at hlt
  exact hlt

private lemma jacoInfInDegree_add_one_add_card_reach_eq (i : ℕ+) :
    jacoInfInDegree (i + 1) + {u : ℕ+ | jacoReach u = (i : ℕ)}.ncard =
      jacoInfInDegree i + 1 := by
  let A : Set ℕ+ := {u : ℕ+ | u < i ∧ jacoReach u = (i : ℕ)}
  let B : Set ℕ+ := {u : ℕ+ | u < i ∧ (i : ℕ) + 1 ≤ jacoReach u}
  have hAfin : A.Finite := (Set.finite_Iio i).subset fun _ hu ↦ hu.1
  have hBfin : B.Finite := (Set.finite_Iio i).subset fun _ hu ↦ hu.1
  have hAeq : {u : ℕ+ | jacoReach u = (i : ℕ)} = A := by
    ext u
    exact ⟨fun hu ↦ ⟨lt_of_jacoReach_eq hu, hu⟩, fun hu ↦ hu.2⟩
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun _ huA huB ↦ by
    have h1 := huA.2
    have h2 := huB.2
    omega
  have hinotB : i ∉ B := fun hiB ↦ lt_irrefl i hiB.1
  have h1 : jacoInfInDegree (i + 1) = B.ncard + 1 := by
    rw [jacoInfInDegree_def, inNeighborSet_jacoInf_add_one,
      Set.ncard_insert_of_notMem hinotB hBfin]
  have h2 : jacoInfInDegree i = A.ncard + B.ncard := by
    rw [jacoInfInDegree_def, inNeighborSet_jacoInf_eq_union,
      Set.ncard_union_eq hdisj hAfin hBfin]
  rw [hAeq, h1, h2]
  omega

/-- Step upper bound on in-degree: $d^-(v_{i+1}) \le d^-(v_i) + 1$. -/
theorem jacoInfInDegree_succ_le (i : ℕ+) :
    jacoInfInDegree (i + 1) ≤ jacoInfInDegree i + 1 := by
  have h := jacoInfInDegree_add_one_add_card_reach_eq i
  omega

/-- Strict step inequality for `jacoReach`: `jacoReach i < jacoReach (i + 1)` for every `i : ℕ+`. -/
theorem jacoReach_lt_succ (i : ℕ+) : jacoReach i < jacoReach (i + 1) := by
  have hstep := jacoInfInDegree_succ_le i
  have hlt := jacoInfInDegree_lt_val (i + 1)
  have hlt' := jacoInfInDegree_lt_val i
  rw [jacoReach_def, jacoReach_def]
  change 2 * (i : ℕ) - jacoInfInDegree i < 2 * ((i : ℕ) + 1) - jacoInfInDegree (i + 1)
  omega

/-- `jacoReach` is strictly monotone on `ℕ+`. -/
theorem jacoReach_strictMono : StrictMono jacoReach :=
  pnat_strictMono_of_lt_add_one jacoReach_lt_succ

/-- `jacoReach` is injective on `ℕ+`. -/
theorem jacoReach_injective : Function.Injective jacoReach :=
  jacoReach_strictMono.injective

/-- Strict comparison of `jacoReach` values reflects vertex order. -/
@[simp]
theorem jacoReach_lt_jacoReach_iff {i j : ℕ+} : jacoReach i < jacoReach j ↔ i < j :=
  jacoReach_strictMono.lt_iff_lt

/-- Non-strict comparison of `jacoReach` values reflects vertex order. -/
@[simp]
theorem jacoReach_le_jacoReach_iff {i j : ℕ+} : jacoReach i ≤ jacoReach j ↔ i ≤ j :=
  jacoReach_strictMono.le_iff_le

/-- Equality of `jacoReach` values reflects vertex equality. -/
@[simp]
theorem jacoReach_inj {i j : ℕ+} : jacoReach i = jacoReach j ↔ i = j :=
  jacoReach_injective.eq_iff

/-- If some vertex has reach `i`, then `d⁻(v_{i+1}) = d⁻(v_i)`. -/
theorem jacoInfInDegree_succ_of_exists_jacoReach {i : ℕ+}
    (h : ∃ u : ℕ+, jacoReach u = (i : ℕ)) :
    jacoInfInDegree (i + 1) = jacoInfInDegree i := by
  rcases h with ⟨u, hu⟩
  have hset : {v : ℕ+ | jacoReach v = (i : ℕ)} = {u} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun hv ↦ jacoReach_injective (hv.trans hu.symm), fun hv ↦ hv ▸ hu⟩
  have hcard := jacoInfInDegree_add_one_add_card_reach_eq i
  rw [hset, Set.ncard_singleton] at hcard
  omega

/-- If no vertex has reach `i`, then `d⁻(v_{i+1}) = d⁻(v_i) + 1`. -/
theorem jacoInfInDegree_succ_of_not_exists_jacoReach {i : ℕ+}
    (h : ¬ ∃ u : ℕ+, jacoReach u = (i : ℕ)) :
    jacoInfInDegree (i + 1) = jacoInfInDegree i + 1 := by
  have hset : {v : ℕ+ | jacoReach v = (i : ℕ)} = ∅ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun hv ↦ h ⟨v, hv⟩
  have hcard := jacoInfInDegree_add_one_add_card_reach_eq i
  rw [hset, Set.ncard_empty] at hcard
  omega

/-- Step dichotomy for in-degree: $d^-(v_{i+1})$ equals either $d^-(v_i)$ or $d^-(v_i) + 1$. -/
theorem jacoInfInDegree_succ_eq_or_eq_succ (i : ℕ+) :
    jacoInfInDegree (i + 1) = jacoInfInDegree i ∨
      jacoInfInDegree (i + 1) = jacoInfInDegree i + 1 := by
  by_cases h : ∃ u : ℕ+, jacoReach u = (i : ℕ)
  · exact .inl (jacoInfInDegree_succ_of_exists_jacoReach h)
  · exact .inr (jacoInfInDegree_succ_of_not_exists_jacoReach h)

/-- `jacoInfInDegree` is monotone on `ℕ+`. -/
theorem jacoInfInDegree_mono : Monotone jacoInfInDegree :=
  pnat_monotone_of_le_add_one fun i ↦ by
    rcases jacoInfInDegree_succ_eq_or_eq_succ i with h | h <;> omega

/-- If some vertex has reach `i`, then `d⁺(v_{i+1}) = d⁺(v_i) + 1`. -/
theorem jacoInfOutDegree_succ_of_exists_jacoReach {i : ℕ+}
    (h : ∃ u : ℕ+, jacoReach u = (i : ℕ)) :
    jacoInfOutDegree (i + 1) = jacoInfOutDegree i + 1 := by
  have hin := jacoInfInDegree_succ_of_exists_jacoReach h
  have hlt := jacoInfInDegree_lt_val i
  rw [jacoInfOutDegree_eq_sub, jacoInfOutDegree_eq_sub, hin]
  change (i : ℕ) + 1 - jacoInfInDegree i = (i : ℕ) - jacoInfInDegree i + 1
  omega

/-- If no vertex has reach `i`, then `d⁺(v_{i+1}) = d⁺(v_i)`. -/
theorem jacoInfOutDegree_succ_of_not_exists_jacoReach {i : ℕ+}
    (h : ¬ ∃ u : ℕ+, jacoReach u = (i : ℕ)) :
    jacoInfOutDegree (i + 1) = jacoInfOutDegree i := by
  have hin := jacoInfInDegree_succ_of_not_exists_jacoReach h
  have hlt := jacoInfInDegree_lt_val i
  rw [jacoInfOutDegree_eq_sub, jacoInfOutDegree_eq_sub, hin]
  change (i : ℕ) + 1 - (jacoInfInDegree i + 1) = (i : ℕ) - jacoInfInDegree i
  omega

/-- Step dichotomy for out-degree: $d^+(v_{i+1})$ equals either $d^+(v_i)$ or $d^+(v_i) + 1$. -/
theorem jacoInfOutDegree_succ_eq_or_eq_succ (i : ℕ+) :
    jacoInfOutDegree (i + 1) = jacoInfOutDegree i ∨
      jacoInfOutDegree (i + 1) = jacoInfOutDegree i + 1 := by
  by_cases h : ∃ u : ℕ+, jacoReach u = (i : ℕ)
  · exact .inr (jacoInfOutDegree_succ_of_exists_jacoReach h)
  · exact .inl (jacoInfOutDegree_succ_of_not_exists_jacoReach h)

/-- Step upper bound on out-degree: $d^+(v_{i+1}) \le d^+(v_i) + 1$. -/
theorem jacoInfOutDegree_succ_le (i : ℕ+) :
    jacoInfOutDegree (i + 1) ≤ jacoInfOutDegree i + 1 := by
  rcases jacoInfOutDegree_succ_eq_or_eq_succ i with h | h <;> omega

/-- `jacoInfOutDegree` is monotone on `ℕ+`. -/
theorem jacoInfOutDegree_mono : Monotone jacoInfOutDegree :=
  pnat_monotone_of_le_add_one fun i ↦ by
    rcases jacoInfOutDegree_succ_eq_or_eq_succ i with h | h <;> omega

/-- If some vertex has reach `i`, then `jacoReach (i + 1) = jacoReach i + 2`. -/
theorem jacoReach_succ_of_exists_jacoReach {i : ℕ+}
    (h : ∃ u : ℕ+, jacoReach u = (i : ℕ)) :
    jacoReach (i + 1) = jacoReach i + 2 := by
  rw [jacoReach_eq_add_outDegree, jacoReach_eq_add_outDegree,
    jacoInfOutDegree_succ_of_exists_jacoReach h]
  change (i : ℕ) + 1 + (jacoInfOutDegree i + 1) = (i : ℕ) + jacoInfOutDegree i + 2
  omega

/-- If no vertex has reach `i`, then `jacoReach (i + 1) = jacoReach i + 1`. -/
theorem jacoReach_succ_of_not_exists_jacoReach {i : ℕ+}
    (h : ¬ ∃ u : ℕ+, jacoReach u = (i : ℕ)) :
    jacoReach (i + 1) = jacoReach i + 1 := by
  rw [jacoReach_eq_add_outDegree, jacoReach_eq_add_outDegree,
    jacoInfOutDegree_succ_of_not_exists_jacoReach h]
  change (i : ℕ) + 1 + jacoInfOutDegree i = (i : ℕ) + jacoInfOutDegree i + 1
  omega

/-- Step dichotomy for `jacoReach`: consecutive reaches differ by `1` or `2`. -/
theorem jacoReach_succ_eq_or_eq_add_two (i : ℕ+) :
    jacoReach (i + 1) = jacoReach i + 1 ∨ jacoReach (i + 1) = jacoReach i + 2 := by
  by_cases h : ∃ u : ℕ+, jacoReach u = (i : ℕ)
  · exact .inr (jacoReach_succ_of_exists_jacoReach h)
  · exact .inl (jacoReach_succ_of_not_exists_jacoReach h)

/-- Out-degree increases at step `i + 1` if and only if `i` lies in the range of `jacoReach`. -/
theorem jacoInfOutDegree_succ_eq_iff_exists_jacoReach (i : ℕ+) :
    jacoInfOutDegree (i + 1) = jacoInfOutDegree i + 1 ↔ ∃ u : ℕ+, jacoReach u = (i : ℕ) := by
  constructor
  · intro h
    by_contra hno
    have heq := jacoInfOutDegree_succ_of_not_exists_jacoReach hno
    omega
  · exact jacoInfOutDegree_succ_of_exists_jacoReach

/-- Out-degree repeats at step `i + 1` if and only if `i` is not in the range of `jacoReach`. -/
theorem jacoInfOutDegree_succ_eq_self_iff_not_exists_jacoReach (i : ℕ+) :
    jacoInfOutDegree (i + 1) = jacoInfOutDegree i ↔ ¬ ∃ u : ℕ+, jacoReach u = (i : ℕ) := by
  constructor
  · intro h hex
    have hsucc := jacoInfOutDegree_succ_of_exists_jacoReach hex
    omega
  · exact jacoInfOutDegree_succ_of_not_exists_jacoReach

/-- In-degree repeats at step `i + 1` if and only if `i` lies in the range of `jacoReach`. -/
theorem jacoInfInDegree_succ_eq_self_iff_exists_jacoReach (i : ℕ+) :
    jacoInfInDegree (i + 1) = jacoInfInDegree i ↔ ∃ u : ℕ+, jacoReach u = (i : ℕ) := by
  constructor
  · intro h
    by_contra hno
    have hsucc := jacoInfInDegree_succ_of_not_exists_jacoReach hno
    omega
  · exact jacoInfInDegree_succ_of_exists_jacoReach

/-- In-degree increases at step `i + 1` if and only if `i` is not in the range of `jacoReach`. -/
theorem jacoInfInDegree_succ_eq_iff_not_exists_jacoReach (i : ℕ+) :
    jacoInfInDegree (i + 1) = jacoInfInDegree i + 1 ↔ ¬ ∃ u : ℕ+, jacoReach u = (i : ℕ) := by
  constructor
  · intro h hex
    have heq := jacoInfInDegree_succ_of_exists_jacoReach hex
    omega
  · exact jacoInfInDegree_succ_of_not_exists_jacoReach

/-- Contiguity of in-neighbors in `jacoInf`: if `(k, n)` is an arc and `k ≤ u < n`, then `(u, n)`
is also an arc. -/
theorem jacoInf_adj_of_adj_of_le_of_lt {k u n : ℕ+} (hkn : jacoInf.Adj k n) (hku : k ≤ u)
    (hun : u < n) : jacoInf.Adj u n := by
  rw [jacoInf_adj_iff_lt_and_le_jacoReach] at hkn ⊢
  exact ⟨hun, le_trans hkn.2 (jacoReach_strictMono.monotone hku)⟩

/-- If `jacoReach k = n`, then `jacoInf.inNeighborSet n` is the half-open interval `[k, n)`. -/
theorem inNeighborSet_jacoInf_of_jacoReach_eq {k n : ℕ+} (h : jacoReach k = (n : ℕ)) :
    jacoInf.inNeighborSet n = {u : ℕ+ | k ≤ u ∧ u < n} := by
  ext u
  rw [Digraph.mem_inNeighborSet_iff, jacoInf_adj_iff_lt_and_le_jacoReach, Set.mem_ofPred_eq, ← h,
    jacoReach_le_jacoReach_iff]
  exact and_comm

/-- Exact in-degree formula from reach: if `jacoReach k = n`, then `d⁻(v_n) = n - k`. -/
theorem jacoInfInDegree_of_jacoReach_eq {k n : ℕ+} (h : jacoReach k = (n : ℕ)) :
    jacoInfInDegree n = (n : ℕ) - (k : ℕ) := by
  have heq : jacoInf.inNeighborSet n = ↑(Finset.Ico k n) := by
    rw [inNeighborSet_jacoInf_of_jacoReach_eq h]; ext u; simp
  rw [jacoInfInDegree_def, heq, Set.ncard_coe_finset, PNat.card_Ico]

/-- Exact out-degree formula from reach: if `jacoReach k = n`, then `d⁺(v_n) = k`. -/
theorem jacoInfOutDegree_of_jacoReach_eq {k n : ℕ+} (h : jacoReach k = (n : ℕ)) :
    jacoInfOutDegree n = (k : ℕ) := by
  have hkn : (k : ℕ) < (n : ℕ) := lt_of_jacoReach_eq h
  rw [jacoInfOutDegree_eq_sub, jacoInfInDegree_of_jacoReach_eq h]; omega

/-- Base value `d⁻(v_1) = 0`. -/
@[simp] theorem jacoInfInDegree_one : jacoInfInDegree 1 = 0 := by
  have hlt := jacoInfInDegree_lt_val 1; change jacoInfInDegree 1 < 1 at hlt; omega

/-- Base value `d⁺(v_1) = 1`. -/
@[simp] theorem jacoInfOutDegree_one : jacoInfOutDegree 1 = 1 := by
  rw [jacoInfOutDegree_eq_sub, jacoInfInDegree_one]; rfl

/-- Base value `jacoReach 1 = 2`. -/
@[simp] theorem jacoReach_one : jacoReach 1 = 2 := by
  rw [jacoReach_def, jacoInfInDegree_one]; rfl

/-- Every integer `m ≥ 2` either lies in `range jacoReach` or `m + 1` lies in `range jacoReach`. -/
theorem exists_jacoReach_eq_or_eq_succ {m : ℕ} (hm : 2 ≤ m) :
    (∃ u : ℕ+, jacoReach u = m) ∨ (∃ u : ℕ+, jacoReach u = m + 1) := by
  have hfin : {u : ℕ+ | jacoReach u ≤ m + 1}.Finite :=
    (Set.finite_Icc 1 ⟨m, by omega⟩).subset fun u hu ↦ ⟨u.2, by
      have hu' : jacoReach u ≤ m + 1 := hu
      have hlt := val_lt_jacoReach u; change (u : ℕ) ≤ m; omega⟩
  have hne : {u : ℕ+ | jacoReach u ≤ m + 1}.Nonempty :=
    ⟨1, by rw [Set.mem_ofPred_eq, jacoReach_one]; omega⟩
  let S := hfin.toFinset
  have hSne : S.Nonempty := hfin.toFinset_nonempty.mpr hne
  let u := S.max' hSne
  have hu : jacoReach u ≤ m + 1 := hfin.mem_toFinset.mp (Finset.max'_mem S hSne)
  have hunext : m + 1 < jacoReach (u + 1) := by
    by_contra hle; push Not at hle
    exact not_lt_of_ge (Finset.le_max' S (u + 1) (hfin.mem_toFinset.mpr hle))
      (PNat.lt_add_right u 1)
  rcases jacoReach_succ_eq_or_eq_add_two u with h1 | h2
  · exact .inr ⟨u, by omega⟩
  · rcases (by omega : jacoReach u = m ∨ jacoReach u = m + 1) with hm0 | hm1
    exacts [.inl ⟨u, hm0⟩, .inr ⟨u, hm1⟩]

/-- Variant of `exists_jacoReach_eq_or_eq_succ` stated for `m : ℕ+` with `2 ≤ m`. -/
theorem exists_jacoReach_eq_val_or_succ {m : ℕ+} (hm : 2 ≤ m) :
    (∃ u : ℕ+, jacoReach u = (m : ℕ)) ∨ (∃ u : ℕ+, jacoReach u = (m : ℕ) + 1) :=
  exists_jacoReach_eq_or_eq_succ hm

/-- Base value `d⁻(v_2) = 1`. -/
@[simp] theorem jacoInfInDegree_two : jacoInfInDegree 2 = 1 := by
  have hno : ¬ ∃ u : ℕ+, jacoReach u = ((1 : ℕ+) : ℕ) := by
    rintro ⟨u, hu⟩
    have hge : 2 ≤ jacoReach u := jacoReach_one ▸ jacoReach_strictMono.monotone u.2
    change jacoReach u = 1 at hu; omega
  have h := jacoInfInDegree_succ_of_not_exists_jacoReach (i := 1) hno
  have h11 : (1 + 1 : ℕ+) = 2 := rfl
  rwa [h11, jacoInfInDegree_one] at h

/-- Base value `d⁺(v_2) = 1`. -/
@[simp] theorem jacoInfOutDegree_two : jacoInfOutDegree 2 = 1 := by
  rw [jacoInfOutDegree_eq_sub, jacoInfInDegree_two]; rfl

/-- Base value `jacoReach 2 = 3`. -/
@[simp] theorem jacoReach_two : jacoReach 2 = 3 := by
  rw [jacoReach_def, jacoInfInDegree_two]; rfl

/-- Base value `d⁻(v_3) = 1`. -/
@[simp] theorem jacoInfInDegree_three : jacoInfInDegree 3 = 1 := by
  have h := jacoInfInDegree_succ_of_exists_jacoReach (i := 2) ⟨1, jacoReach_one⟩
  have h21 : (2 + 1 : ℕ+) = 3 := rfl
  rwa [h21, jacoInfInDegree_two] at h

/-- Base value `d⁺(v_3) = 2`. -/
@[simp] theorem jacoInfOutDegree_three : jacoInfOutDegree 3 = 2 := by
  rw [jacoInfOutDegree_eq_sub, jacoInfInDegree_three]; rfl

/-- Base value `jacoReach 3 = 5`. -/
@[simp] theorem jacoReach_three : jacoReach 3 = 5 := by
  rw [jacoReach_def, jacoInfInDegree_three]; rfl

/-- `jacoInfOutDegree` never repeats three times in a row: `d⁺(v_k) < d⁺(v_{k+2})`. -/
theorem jacoInfOutDegree_lt_add_two (k : ℕ+) :
    jacoInfOutDegree k < jacoInfOutDegree (k + 2) := by
  by_cases hk : k = 1
  · subst hk; change jacoInfOutDegree 1 < jacoInfOutDegree 3
    rw [jacoInfOutDegree_one, jacoInfOutDegree_three]; decide
  · have hk2 : 2 ≤ k := PNat.add_one_le_iff.mpr (lt_of_le_of_ne k.2 (Ne.symm hk))
    have heq : k + 1 + 1 = k + 2 := by
      apply Subtype.ext; change (k : ℕ) + 1 + 1 = (k : ℕ) + 2; omega
    rcases exists_jacoReach_eq_val_or_succ hk2 with hex | hex
    · have h1 := jacoInfOutDegree_succ_of_exists_jacoReach hex
      have h2 := heq ▸ jacoInfOutDegree_mono (le_of_lt (PNat.lt_add_right (k + 1) 1)); omega
    · have hex' : ∃ u : ℕ+, jacoReach u = ((k + 1 : ℕ+) : ℕ) := hex
      have h1 := jacoInfOutDegree_mono (le_of_lt (PNat.lt_add_right k 1))
      have h2 := heq ▸ jacoInfOutDegree_succ_of_exists_jacoReach hex'; omega

/-- The reach sequence never contains three consecutive integers `m, m + 1, m + 2`. -/
theorem not_exists_three_consecutive_jacoReach (m : ℕ) :
    ¬ ((∃ u : ℕ+, jacoReach u = m) ∧ (∃ u : ℕ+, jacoReach u = m + 1) ∧
      (∃ u : ℕ+, jacoReach u = m + 2)) := by
  rintro ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩⟩
  have huv : u < v := jacoReach_lt_jacoReach_iff.mp (by omega)
  have hvw : v < w := jacoReach_lt_jacoReach_iff.mp (by omega)
  have hv_eq : v = u + 1 := by
    by_contra hne
    have := jacoReach_strictMono (lt_of_le_of_ne (PNat.add_one_le_iff.mpr huv) (Ne.symm hne))
    have := jacoReach_lt_succ u; omega
  have hw_eq : w = v + 1 := by
    by_contra hne
    have := jacoReach_strictMono (lt_of_le_of_ne (PNat.add_one_le_iff.mpr hvw) (Ne.symm hne))
    have := jacoReach_lt_succ v; omega
  subst hv_eq hw_eq
  have hn1 : ¬ ∃ z : ℕ+, jacoReach z = (u : ℕ) := fun hex ↦ by
    have := jacoReach_succ_of_exists_jacoReach hex; omega
  have hn2 : ¬ ∃ z : ℕ+, jacoReach z = ((u + 1 : ℕ+) : ℕ) := fun hex ↦ by
    have := jacoReach_succ_of_exists_jacoReach hex; omega
  have hd1 := jacoInfOutDegree_succ_of_not_exists_jacoReach hn1
  have hd2 := jacoInfOutDegree_succ_of_not_exists_jacoReach hn2
  have heq : u + 1 + 1 = u + 2 := by
    apply Subtype.ext; change (u : ℕ) + 1 + 1 = (u : ℕ) + 2; omega
  rw [heq] at hd2; have := jacoInfOutDegree_lt_add_two u; omega

/-- `jacoInfInDegree` never repeats four times in a row: `d⁻(v_k) < d⁻(v_{k+3})`. -/
theorem jacoInfInDegree_lt_add_three (k : ℕ+) :
    jacoInfInDegree k < jacoInfInDegree (k + 3) := by
  by_contra hle; push Not at hle
  have hm1 := jacoInfInDegree_mono (le_of_lt (PNat.lt_add_right k 1))
  have hm2 := jacoInfInDegree_mono (le_of_lt (PNat.lt_add_right (k + 1) 1))
  have hm3 := jacoInfInDegree_mono (le_of_lt (PNat.lt_add_right (k + 1 + 1) 1))
  have heq2 : k + 1 + 1 = k + 2 := by
    apply Subtype.ext; change (k : ℕ) + 1 + 1 = (k : ℕ) + 2; omega
  have heq3 : k + 1 + 1 + 1 = k + 3 := by
    apply Subtype.ext; change (k : ℕ) + 1 + 1 + 1 = (k : ℕ) + 3; omega
  rw [heq3] at hm3
  have hd1 : jacoInfInDegree (k + 1) = jacoInfInDegree k := by omega
  have hd2 : jacoInfInDegree (k + 1 + 1) = jacoInfInDegree (k + 1) := by omega
  have hd3 : jacoInfInDegree (k + 2 + 1) = jacoInfInDegree (k + 2) := by rw [← heq2, heq3]; omega
  exact not_exists_three_consecutive_jacoReach (k : ℕ)
    ⟨(jacoInfInDegree_succ_eq_self_iff_exists_jacoReach k).mp hd1,
      (jacoInfInDegree_succ_eq_self_iff_exists_jacoReach (k + 1)).mp hd2,
      (jacoInfInDegree_succ_eq_self_iff_exists_jacoReach (k + 2)).mp hd3⟩

/-! ### 3. Finite Jaco Graphs, Jaconian Vertices, Hope Subgraph, and At-Degree -/

private lemma coe_sub_one_of_two_le {i : ℕ+} (hi : 2 ≤ i) :
    ((i - 1 : ℕ+) : ℕ) = (i : ℕ) - 1 := by
  have hlt : (1 : ℕ+) < i := PNat.add_one_le_iff.mp hi
  rw [PNat.sub_coe, ite_eq_left hlt]; rfl

private lemma sub_one_add_one_of_two_le {i : ℕ+} (hi : 2 ≤ i) : i - 1 + 1 = i :=
  PNat.sub_add_of_lt (PNat.add_one_le_iff.mp hi)

/-- The finite Jaco graph $J_n(1)$ as an induced subdigraph of `jacoInf` on `Set.Iic n`. -/
def jacoSubgraph (n : ℕ+) : jacoInf.Subgraph := jacoInf.induceSubgraph (Set.Iic n)
/-- Definitional unfolding of `jacoSubgraph`. -/
lemma jacoSubgraph_def (n : ℕ+) : jacoSubgraph n = jacoInf.induceSubgraph (Set.Iic n) := by rfl
/-- The vertex set of `jacoSubgraph n` is `Set.Iic n`. -/
@[simp] theorem jacoSubgraph_verts (n : ℕ+) : (jacoSubgraph n).verts = Set.Iic n := by rfl
/-- Adjacency in `jacoSubgraph n` holds iff both endpoints are `≤ n` and adjacent in `jacoInf`. -/
@[simp, grind =] theorem jacoSubgraph_adj {n i j : ℕ+} :
    (jacoSubgraph n).Adj i j ↔ i ≤ n ∧ j ≤ n ∧ jacoInf.Adj i j := by rfl

/-- The finite Jaco graph $J_n(1)$ as an induced `Digraph` on `Set.Iic n`. -/
def jacoGraph (n : ℕ+) : Digraph (Set.Iic n) := jacoInf.induce (Set.Iic n)
/-- Definitional unfolding of `jacoGraph`. -/
lemma jacoGraph_def (n : ℕ+) : jacoGraph n = jacoInf.induce (Set.Iic n) := by rfl
/-- Adjacency in `jacoGraph n` coincides with adjacency in `jacoInf`. -/
@[simp, grind =] theorem jacoGraph_adj {n : ℕ+} {u v : Set.Iic n} :
    (jacoGraph n).Adj u v ↔ jacoInf.Adj u.1 v.1 := by rw [jacoGraph_def, Digraph.induce_adj]
/-- Decidability of adjacency in `jacoGraph n`. -/
noncomputable instance instDecidableRelJacoGraphAdj (n : ℕ+) : DecidableRel (jacoGraph n).Adj :=
  fun u v ↦ decidable_of_iff' (jacoInf.Adj u.1 v.1) jacoGraph_adj
/-- Every finite Jaco graph `jacoGraph n` is an oriented (asymmetric) digraph. -/
theorem isOriented_jacoGraph (n : ℕ+) : (jacoGraph n).IsOriented :=
  isOriented_jacoInf.induce (Set.Iic n)
/-- Every finite Jaco graph `jacoGraph n` is loopless. -/
theorem isLoopless_jacoGraph (n : ℕ+) : (jacoGraph n).IsLoopless :=
  (isOriented_jacoGraph n).isLoopless

/-- The underlying undirected simple graph of the finite Jaco graph $J_n(1)$. -/
def jacoUnderlyingGraph (n : ℕ+) : SimpleGraph (Set.Iic n) :=
  (jacoGraph n).toSimpleGraphInclusive
/-- Definitional unfolding of `jacoUnderlyingGraph`. -/
lemma jacoUnderlyingGraph_def (n : ℕ+) :
    jacoUnderlyingGraph n = (jacoGraph n).toSimpleGraphInclusive := by rfl
/-- Adjacency in `jacoUnderlyingGraph n` holds iff there is an arc in `jacoGraph n` either way. -/
@[simp] theorem jacoUnderlyingGraph_adj {n : ℕ+} {u v : Set.Iic n} :
    (jacoUnderlyingGraph n).Adj u v ↔ (jacoGraph n).Adj u v ∨ (jacoGraph n).Adj v u := by
  rw [jacoUnderlyingGraph_def, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  exact ⟨fun h ↦ h.2, fun h ↦
    ⟨h.elim (isLoopless_jacoGraph n).ne_of_adj
      fun hvu ↦ ((isLoopless_jacoGraph n).ne_of_adj hvu).symm, h⟩⟩
/-- `jacoGraph n` is an orientation of `jacoUnderlyingGraph n`. -/
theorem isOrientationOf_jacoGraph (n : ℕ+) :
    (jacoGraph n).IsOrientationOf (jacoUnderlyingGraph n) :=
  ⟨isOriented_jacoGraph n, jacoUnderlyingGraph_def n ▸ rfl⟩
/-- Decidability of adjacency in `jacoUnderlyingGraph n`. -/
noncomputable instance instDecidableRelJacoUnderlyingGraphAdj (n : ℕ+) :
    DecidableRel (jacoUnderlyingGraph n).Adj := Classical.decRel _

/-- The undirected degree $d(v_i)$ of vertex $v_i$ in the finite Jaco graph $J_n(1)$, defined as
the neighborhood cardinality in the underlying simple graph of `jacoSubgraph n`. -/
noncomputable def jacoDegree (n i : ℕ+) : ℕ :=
  (((jacoSubgraph n).spanningCoe.toSimpleGraphInclusive).neighborSet i).ncard
/-- Definitional unfolding of `jacoDegree`. -/
lemma jacoDegree_def (n i : ℕ+) :
    jacoDegree n i =
      (((jacoSubgraph n).spanningCoe.toSimpleGraphInclusive).neighborSet i).ncard := by rfl

/-- For `i ≤ n`, `jacoDegree n i` coincides with `(jacoUnderlyingGraph n).degree ⟨i, hi⟩`. -/
theorem jacoDegree_eq_degree {n i : ℕ+} (hi : i ≤ n) :
    jacoDegree n i = (jacoUnderlyingGraph n).degree ⟨i, hi⟩ := by
  rw [jacoDegree_def, ← (jacoUnderlyingGraph n).ncard_neighborSet ⟨i, hi⟩,
    ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1; ext j
  simp only [SimpleGraph.mem_neighborSet, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
    Digraph.Subgraph.spanningCoe_adj, jacoSubgraph_adj, Set.mem_image, jacoUnderlyingGraph_adj,
    jacoGraph_adj]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, (⟨_, hj, hadj⟩ | ⟨hj, _, hadj⟩)⟩
    exacts [⟨⟨j, hj⟩, .inl hadj, rfl⟩, ⟨⟨j, hj⟩, .inr hadj, rfl⟩]
  · rintro ⟨⟨w, hw⟩, (hadj | hadj), rfl⟩
    exacts [⟨isLoopless_jacoInf.ne_of_adj hadj, .inl ⟨hi, hw, hadj⟩⟩,
      ⟨(isLoopless_jacoInf.ne_of_adj hadj).symm, .inr ⟨hw, hi, hadj⟩⟩]

/-- In `jacoGraph n`, the total degree `jacoDegree n i` (`i ≤ n`) equals truncated out-degree plus
in-degree. -/
theorem jacoDegree_eq_outDegree_add_inDegree {n i : ℕ+} (hi : i ≤ n) :
    jacoDegree n i = (jacoGraph n).outDegree ⟨i, hi⟩ + (jacoGraph n).inDegree ⟨i, hi⟩ := by
  rw [jacoDegree_eq_degree hi, ← (isOrientationOf_jacoGraph n).outDegree_add_inDegree ⟨i, hi⟩]

/-- Truncating $J_\infty(1)$ at `n` preserves the in-degree of every vertex `i ≤ n`. -/
theorem inDegree_jacoGraph_eq_jacoInfInDegree {n i : ℕ+} (hi : i ≤ n) :
    (jacoGraph n).inDegree ⟨i, hi⟩ = jacoInfInDegree i := by
  rw [Digraph.inDegree_def, jacoInfInDegree_def,
    ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1; ext u
  exact ⟨fun ⟨⟨_, _⟩, hadj, h⟩ ↦ h ▸ jacoGraph_adj.mp hadj, fun hadj ↦
    ⟨⟨u, le_trans (le_of_lt (lt_of_jacoInf_adj hadj)) hi⟩, jacoGraph_adj.mpr hadj, rfl⟩⟩

/-- Truncated out-degree formula in $J_n(1)$: for `i ≤ n`, out-degree equals `min (n - i) d⁺(v_i)`.
-/
theorem outDegree_jacoGraph_eq_min {n i : ℕ+} (hi : i ≤ n) :
    (jacoGraph n).outDegree ⟨i, hi⟩ = min ((n : ℕ) - (i : ℕ)) (jacoInfOutDegree i) := by
  have hinj : Function.Injective (fun w : Set.Iic n ↦ (w.1 : ℕ)) :=
    PNat.coe_injective.comp Subtype.val_injective
  have himg : (fun w : Set.Iic n ↦ (w.1 : ℕ)) '' ((jacoGraph n).outNeighborSet ⟨i, hi⟩) =
      ↑(Finset.Ioc (i : ℕ) (min (n : ℕ) (jacoReach i))) := by
    ext m
    simp only [Set.mem_image, Digraph.mem_outNeighborSet_iff, jacoGraph_adj,
      jacoInf_adj_iff_lt_and_le_jacoReach, Finset.mem_coe, Finset.mem_Ioc, le_min_iff]
    exact ⟨fun ⟨⟨w, hw⟩, ⟨hlt, hr⟩, h⟩ ↦ h ▸ ⟨hlt, hw, hr⟩, fun ⟨hlt, hmn, hmr⟩ ↦
      ⟨⟨⟨m, lt_trans i.2 hlt⟩, hmn⟩, ⟨hlt, hmr⟩, rfl⟩⟩
  rw [Digraph.outDegree_def, ← Set.ncard_image_of_injective _ hinj, himg, Set.ncard_coe_finset,
    Nat.card_Ioc, jacoReach_eq_add_outDegree]
  omega

/-- If `jacoReach i ≤ n`, vertex `i ≤ n` retains out-degree `jacoInfOutDegree i` in `jacoGraph n`.
-/
theorem outDegree_jacoGraph_eq_jacoInfOutDegree_of_jacoReach_le {n i : ℕ+} (hi : i ≤ n)
    (hr : jacoReach i ≤ (n : ℕ)) :
    (jacoGraph n).outDegree ⟨i, hi⟩ = jacoInfOutDegree i := by
  rw [outDegree_jacoGraph_eq_min hi]; rw [jacoReach_eq_add_outDegree] at hr; omega

/-- If `n < jacoReach i`, vertex `i ≤ n` has out-degree `n - i` in `jacoGraph n`. -/
theorem outDegree_jacoGraph_eq_sub_of_lt_jacoReach {n i : ℕ+} (hi : i ≤ n)
    (hr : (n : ℕ) < jacoReach i) :
    (jacoGraph n).outDegree ⟨i, hi⟩ = (n : ℕ) - (i : ℕ) := by
  rw [outDegree_jacoGraph_eq_min hi]; rw [jacoReach_eq_add_outDegree] at hr; omega

/-- Closed-form degree formula in $J_n(1)$: for `i ≤ n`, `d(v_i) = min i (n - d⁺(v_i))`. -/
theorem jacoDegree_eq_min {n i : ℕ+} (hi : i ≤ n) :
    jacoDegree n i = min (i : ℕ) ((n : ℕ) - jacoInfOutDegree i) := by
  rw [jacoDegree_eq_outDegree_add_inDegree hi, outDegree_jacoGraph_eq_min hi,
    inDegree_jacoGraph_eq_jacoInfInDegree hi]
  have hbal := jacoInfOutDegree_add_jacoInfInDegree i
  have hin : (i : ℕ) ≤ (n : ℕ) := hi; omega

/-- If `jacoReach i ≤ n`, then `jacoDegree n i = i`. -/
theorem jacoDegree_eq_val_of_jacoReach_le {n i : ℕ+} (hi : i ≤ n) (hr : jacoReach i ≤ (n : ℕ)) :
    jacoDegree n i = (i : ℕ) := by
  rw [jacoDegree_eq_min hi]; rw [jacoReach_eq_add_outDegree] at hr; omega

/-- If `n < jacoReach i`, then `jacoDegree n i = n - d⁺(v_i)`. -/
theorem jacoDegree_eq_sub_outDegree_of_lt_jacoReach {n i : ℕ+} (hi : i ≤ n)
    (hr : (n : ℕ) < jacoReach i) :
    jacoDegree n i = (n : ℕ) - jacoInfOutDegree i := by
  rw [jacoDegree_eq_min hi]; rw [jacoReach_eq_add_outDegree] at hr; omega

/-- For `i ≤ n` with `n < jacoReach i`, `jacoDegree n i = n - i + d⁻(v_i)`. -/
theorem jacoDegree_eq_sub_add_inDegree_of_lt_jacoReach {n i : ℕ+} (hi : i ≤ n)
    (hr : (n : ℕ) < jacoReach i) :
    jacoDegree n i = (n : ℕ) - (i : ℕ) + jacoInfInDegree i := by
  rw [jacoDegree_eq_sub_outDegree_of_lt_jacoReach hi hr]
  have hbal := jacoInfOutDegree_add_jacoInfInDegree i
  have hin : (i : ℕ) ≤ (n : ℕ) := hi; omega

/-- For `i ≤ n`, `jacoDegree n i = i` holds if and only if `jacoReach i ≤ n`. -/
theorem jacoDegree_eq_val_iff_jacoReach_le {n i : ℕ+} (hi : i ≤ n) :
    jacoDegree n i = (i : ℕ) ↔ jacoReach i ≤ (n : ℕ) := by
  rw [jacoDegree_eq_min hi, jacoReach_eq_add_outDegree]
  have hipos : 1 ≤ (i : ℕ) := i.2; omega

/-- Every vertex `i ≤ n` satisfies `jacoDegree n i ≤ i`. -/
theorem jacoDegree_le_val {n i : ℕ+} (hi : i ≤ n) : jacoDegree n i ≤ (i : ℕ) := by
  rw [jacoDegree_eq_min hi]; exact min_le_left _ _

/-- The maximum degree $\Delta(J_n(1))$ of `jacoUnderlyingGraph n`. -/
noncomputable def jacoMaxDegree (n : ℕ+) : ℕ := (jacoUnderlyingGraph n).maxDegree
/-- Definitional unfolding of `jacoMaxDegree`. -/
lemma jacoMaxDegree_def (n : ℕ+) : jacoMaxDegree n = (jacoUnderlyingGraph n).maxDegree := by rfl
/-- Every vertex `i ≤ n` has degree at most `jacoMaxDegree n`. -/
theorem jacoDegree_le_jacoMaxDegree {n i : ℕ+} (hi : i ≤ n) :
    jacoDegree n i ≤ jacoMaxDegree n := by
  rw [jacoDegree_eq_degree hi, jacoMaxDegree_def]
  exact (jacoUnderlyingGraph n).degree_le_maxDegree ⟨i, hi⟩

/-- Upper-bound characterization of `jacoMaxDegree n`. -/
theorem jacoMaxDegree_le_iff {n : ℕ+} {k : ℕ} :
    jacoMaxDegree n ≤ k ↔ ∀ i : ℕ+, i ≤ n → jacoDegree n i ≤ k := by
  rw [jacoMaxDegree_def]
  refine ⟨fun h i hi ↦ ?_, fun h ↦
    (jacoUnderlyingGraph n).maxDegree_le_of_forall_degree_le k fun ⟨i, hi⟩ ↦ ?_⟩
  · rw [jacoDegree_eq_degree hi]
    exact le_trans ((jacoUnderlyingGraph n).degree_le_maxDegree ⟨i, hi⟩) h
  · rw [← jacoDegree_eq_degree hi]; exact h i hi

/-- Lower-bound characterization of `jacoMaxDegree n`. -/
theorem le_jacoMaxDegree_iff {n : ℕ+} {k : ℕ} :
    k ≤ jacoMaxDegree n ↔ ∃ i : ℕ+, i ≤ n ∧ k ≤ jacoDegree n i := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hi, hki⟩ ↦ le_trans hki (jacoDegree_le_jacoMaxDegree hi)⟩
  have hne : Nonempty (Set.Iic n) := ⟨⟨1, n.2⟩⟩
  obtain ⟨⟨i, hi⟩, hmax⟩ := (jacoUnderlyingGraph n).exists_maximal_degree_vertex
  exact ⟨i, hi, by rw [jacoDegree_eq_degree hi, ← hmax, ← jacoMaxDegree_def]; exact h⟩

/-- The set of Jaconian vertices of $J_n(1)$ as a subset of `Set.Iic n`. -/
def jaconianVertices (n : ℕ+) : Set (Set.Iic n) :=
  {v : Set.Iic n | (jacoUnderlyingGraph n).degree v = jacoMaxDegree n}
/-- Definitional unfolding of `jaconianVertices`. -/
lemma jaconianVertices_def (n : ℕ+) :
    jaconianVertices n =
      {v : Set.Iic n | (jacoUnderlyingGraph n).degree v = jacoMaxDegree n} := by rfl
/-- Membership characterization for `jaconianVertices n`. -/
@[simp, grind =] theorem mem_jaconianVertices_iff {n : ℕ+} {v : Set.Iic n} :
    v ∈ jaconianVertices n ↔ (jacoUnderlyingGraph n).degree v = jacoMaxDegree n := by
  rw [jaconianVertices_def]; rfl

/-- The finite set $\mathbb{J}(J_n(1))$ of Jaconian vertex indices in `ℕ+`. -/
noncomputable def jaconianSet (n : ℕ+) : Finset ℕ+ :=
  (Finset.univ.filter fun v : Set.Iic n ↦ (jacoUnderlyingGraph n).degree v = jacoMaxDegree n).map
    ⟨Subtype.val, Subtype.val_injective⟩
/-- Definitional unfolding of `jaconianSet`. -/
lemma jaconianSet_def (n : ℕ+) :
    jaconianSet n =
      (Finset.univ.filter
        fun v : Set.Iic n ↦ (jacoUnderlyingGraph n).degree v = jacoMaxDegree n).map
        ⟨Subtype.val, Subtype.val_injective⟩ := by rfl
/-- `i ∈ jaconianSet n` holds iff `i ≤ n` and `jacoDegree n i = jacoMaxDegree n`. -/
@[simp, grind =] theorem mem_jaconianSet_iff {n i : ℕ+} :
    i ∈ jaconianSet n ↔ i ≤ n ∧ jacoDegree n i = jacoMaxDegree n := by
  rw [jaconianSet_def, Finset.mem_map]
  refine ⟨?_, fun ⟨hi, hdeg⟩ ↦
    ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (jacoDegree_eq_degree hi).symm.trans hdeg⟩,
      rfl⟩⟩
  rintro ⟨⟨v, hv⟩, hmem, rfl⟩
  exact ⟨hv, (jacoDegree_eq_degree hv).trans (Finset.mem_filter.mp hmem).2⟩

/-- Every Jaconian vertex of $J_n(1)$ satisfies `i ≤ n`. -/
theorem le_of_mem_jaconianSet {n i : ℕ+} (h : i ∈ jaconianSet n) : i ≤ n :=
  (mem_jaconianSet_iff.mp h).1
/-- Every Jaconian vertex of $J_n(1)$ has degree `jacoMaxDegree n`. -/
theorem jacoDegree_eq_of_mem_jaconianSet {n i : ℕ+} (h : i ∈ jaconianSet n) :
    jacoDegree n i = jacoMaxDegree n := (mem_jaconianSet_iff.mp h).2
/-- Every finite Jaco graph $J_n(1)$ has at least one Jaconian vertex. -/
theorem jaconianSet_nonempty (n : ℕ+) : (jaconianSet n).Nonempty := by
  have hne : Nonempty (Set.Iic n) := ⟨⟨1, n.2⟩⟩
  obtain ⟨v, hv⟩ := (jacoUnderlyingGraph n).exists_maximal_degree_vertex
  exact ⟨v.1, mem_jaconianSet_iff.mpr ⟨v.2, (jacoDegree_eq_degree v.2).trans (hv.symm.trans
    (jacoMaxDegree_def n).symm)⟩⟩

/-- The prime Jaconian vertex index of $J_n(1)$, i.e., the least element of `jaconianSet n`. -/
noncomputable def primeJaconian (n : ℕ+) : ℕ+ := (jaconianSet n).min' (jaconianSet_nonempty n)
/-- Definitional unfolding of `primeJaconian`. -/
lemma primeJaconian_def (n : ℕ+) :
    primeJaconian n = (jaconianSet n).min' (jaconianSet_nonempty n) := by rfl
/-- `primeJaconian n` belongs to `jaconianSet n`. -/
theorem primeJaconian_mem_jaconianSet (n : ℕ+) : primeJaconian n ∈ jaconianSet n :=
  Finset.min'_mem _ _
/-- `primeJaconian n` is at most `n`. -/
theorem primeJaconian_le (n : ℕ+) : primeJaconian n ≤ n :=
  le_of_mem_jaconianSet (primeJaconian_mem_jaconianSet n)
/-- `primeJaconian n` is minimal among all Jaconian vertices of $J_n(1)$. -/
theorem primeJaconian_le_of_mem_jaconianSet {n i : ℕ+} (h : i ∈ jaconianSet n) :
    primeJaconian n ≤ i := Finset.min'_le _ i h
/-- The degree of `primeJaconian n` in $J_n(1)$ equals `jacoMaxDegree n`. -/
theorem jacoDegree_primeJaconian (n : ℕ+) : jacoDegree n (primeJaconian n) = jacoMaxDegree n :=
  jacoDegree_eq_of_mem_jaconianSet (primeJaconian_mem_jaconianSet n)

/-- Characterization of `primeJaconian n` as the unique least member of `jaconianSet n`. -/
theorem primeJaconian_eq_iff {n i : ℕ+} :
    primeJaconian n = i ↔ i ∈ jaconianSet n ∧ ∀ j ∈ jaconianSet n, i ≤ j :=
  ⟨by rintro rfl; exact ⟨primeJaconian_mem_jaconianSet n,
      fun _ hj ↦ primeJaconian_le_of_mem_jaconianSet hj⟩,
    fun ⟨hi, hmin⟩ ↦ le_antisymm (primeJaconian_le_of_mem_jaconianSet hi)
      (hmin _ (primeJaconian_mem_jaconianSet n))⟩

/-- If `jaconianSet n = {k}`, then `primeJaconian n = k`. -/
theorem primeJaconian_of_jaconianSet_eq_singleton {n k : ℕ+} (h : jaconianSet n = {k}) :
    primeJaconian n = k := by simp only [primeJaconian_def, h, Finset.min'_singleton]

/-- The prime Jaconian vertex packaged as a vertex in `Set.Iic n`. -/
noncomputable def primeJaconianVertex (n : ℕ+) : Set.Iic n :=
  ⟨primeJaconian n, primeJaconian_le n⟩
/-- Definitional unfolding of `primeJaconianVertex`. -/
lemma primeJaconianVertex_def (n : ℕ+) :
    primeJaconianVertex n = ⟨primeJaconian n, primeJaconian_le n⟩ := by rfl
/-- Underlying vertex index of `primeJaconianVertex n`. -/
@[simp] theorem coe_primeJaconianVertex (n : ℕ+) :
    (primeJaconianVertex n : ℕ+) = primeJaconian n := by rfl
/-- `primeJaconianVertex n` belongs to `jaconianVertices n`. -/
theorem primeJaconianVertex_mem_jaconianVertices (n : ℕ+) :
    primeJaconianVertex n ∈ jaconianVertices n := by
  rw [mem_jaconianVertices_iff, primeJaconianVertex_def,
    ← jacoDegree_eq_degree (primeJaconian_le n)]
  exact jacoDegree_primeJaconian n

/-- In the one-vertex Jaco graph $J_1(1)$, vertex `1` has degree `0`. -/
@[simp] theorem jacoDegree_one_one : jacoDegree 1 1 = 0 := by
  rw [jacoDegree_eq_min le_rfl, jacoInfOutDegree_one]; rfl
/-- The maximum degree of $J_1(1)$ is `0`. -/
@[simp] theorem jacoMaxDegree_one : jacoMaxDegree 1 = 0 := by
  refine Nat.eq_zero_of_le_zero (jacoMaxDegree_le_iff.mpr fun i hi ↦ ?_)
  rcases le_one_iff_eq_one.mp hi with rfl; exact le_of_eq jacoDegree_one_one
/-- The Jaconian set of $J_1(1)$ is `{1}`. -/
@[simp] theorem jaconianSet_one : jaconianSet 1 = {1} := by
  ext i; rw [mem_jaconianSet_iff, Finset.mem_singleton, jacoMaxDegree_one, le_one_iff_eq_one]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ jacoDegree_one_one⟩⟩
/-- The prime Jaconian vertex of $J_1(1)$ is `1`. -/
@[simp] theorem primeJaconian_one : primeJaconian 1 = 1 :=
  primeJaconian_of_jaconianSet_eq_singleton jaconianSet_one

private lemma exists_reach_threshold {n : ℕ+} (hn : 2 ≤ n) :
    ∃ k : ℕ+, k < n ∧ jacoReach k ≤ (n : ℕ) ∧ (n : ℕ) < jacoReach (k + 1) := by
  let S : Finset ℕ+ := (Finset.Icc 1 n).filter fun u ↦ jacoReach u ≤ (n : ℕ)
  have h1S : (1 : ℕ+) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, n.2⟩, by rw [jacoReach_one]; exact hn⟩
  let k : ℕ+ := S.max' ⟨1, h1S⟩
  have hk_reach : jacoReach k ≤ (n : ℕ) := (Finset.mem_filter.mp (Finset.max'_mem S ⟨1, h1S⟩)).2
  have hkn : k < n := (PNat.coe_lt_coe k n).mp (lt_of_lt_of_le (val_lt_jacoReach k) hk_reach)
  refine ⟨k, hkn, hk_reach, ?_⟩
  by_contra hle; push Not at hle
  have hk1 : k + 1 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(k + 1).2, PNat.add_one_le_iff.mpr hkn⟩, hle⟩
  exact not_lt_of_ge (Finset.le_max' S (k + 1) hk1) (PNat.lt_add_right k 1)

private lemma master_jaconian_of_threshold {n k : ℕ+} (hkn : k < n)
    (hk_reach : jacoReach k ≤ (n : ℕ)) (hk1_gt : (n : ℕ) < jacoReach (k + 1)) :
    jacoInfInDegree (n + 1) = (n : ℕ) - (k : ℕ) ∧ jacoMaxDegree n = (k : ℕ) ∧
      primeJaconian n = k ∧ ∀ u : ℕ+, u ∈ jaconianSet n ↔
        u = k ∨ (k < u ∧ u ≤ n ∧ jacoInfOutDegree u = (n : ℕ) - (k : ℕ)) := by
  have hreach_iff : ∀ u : ℕ+, jacoReach u ≤ (n : ℕ) ↔ u ≤ k := fun u ↦
    ⟨fun hu ↦ PNat.lt_add_one_iff.mp (jacoReach_lt_jacoReach_iff.mp (lt_of_le_of_lt hu hk1_gt)),
      fun hu ↦ le_trans (jacoReach_strictMono.monotone hu) hk_reach⟩
  have hin_set : jacoInf.inNeighborSet (n + 1) = ↑(Finset.Ioc k n) := by
    ext u
    rw [Digraph.mem_inNeighborSet_iff, jacoInf_adj_iff_lt_and_le_jacoReach, Finset.mem_coe,
      Finset.mem_Ioc, PNat.lt_add_one_iff]
    change (u ≤ n ∧ (n : ℕ) + 1 ≤ jacoReach u) ↔ k < u ∧ u ≤ n
    rw [← not_lt (a := jacoReach u), Nat.lt_add_one_iff, hreach_iff, not_le, and_comm]
  have hin_deg : jacoInfInDegree (n + 1) = (n : ℕ) - (k : ℕ) := by
    rw [jacoInfInDegree_def, hin_set, Set.ncard_coe_finset, PNat.card_Ioc]
  have hout_k1 : (n : ℕ) - (k : ℕ) ≤ jacoInfOutDegree (k + 1) := by
    have h1 := hk1_gt; rw [jacoReach_eq_add_outDegree] at h1
    change (n : ℕ) < (k : ℕ) + 1 + jacoInfOutDegree (k + 1) at h1; omega
  have hkn' : (k : ℕ) < (n : ℕ) := hkn
  have hdeg_le : ∀ u : ℕ+, u ≤ n → jacoDegree n u ≤ (k : ℕ) := fun u hun ↦ by
    rcases le_or_gt u k with huk | hku
    · rw [jacoDegree_eq_val_of_jacoReach_le hun ((hreach_iff u).mpr huk)]; exact huk
    · have hr : (n : ℕ) < jacoReach u := not_le.mp (mt (hreach_iff u).mp (not_le.mpr hku))
      rw [jacoDegree_eq_sub_outDegree_of_lt_jacoReach hun hr]
      have := le_trans hout_k1 (jacoInfOutDegree_mono (PNat.add_one_le_iff.mpr hku)); omega
  have hdeg_k : jacoDegree n k = (k : ℕ) :=
    jacoDegree_eq_val_of_jacoReach_le (le_of_lt hkn) hk_reach
  have hmax : jacoMaxDegree n = (k : ℕ) :=
    le_antisymm (jacoMaxDegree_le_iff.mpr hdeg_le)
      (hdeg_k ▸ jacoDegree_le_jacoMaxDegree (le_of_lt hkn))
  have hmem_iff : ∀ u : ℕ+, u ∈ jaconianSet n ↔
      u = k ∨ (k < u ∧ u ≤ n ∧ jacoInfOutDegree u = (n : ℕ) - (k : ℕ)) := fun u ↦ by
    rw [mem_jaconianSet_iff, hmax]
    rcases lt_trichotomy u k with huk | rfl | hku
    · refine ⟨fun ⟨hun, hdu⟩ ↦ ?_, fun h ↦ h.elim (fun e ↦ (lt_irrefl u (e ▸ huk)).elim)
        fun ⟨hg, _⟩ ↦ (lt_asymm huk hg).elim⟩
      rw [jacoDegree_eq_val_of_jacoReach_le hun ((hreach_iff u).mpr (le_of_lt huk))] at hdu
      have huk' : (u : ℕ) < (k : ℕ) := huk; omega
    · exact ⟨fun _ ↦ .inl rfl, fun _ ↦ ⟨le_of_lt hkn, hdeg_k⟩⟩
    · have hr : (n : ℕ) < jacoReach u := not_le.mp (mt (hreach_iff u).mp (not_le.mpr hku))
      have hout_u : (n : ℕ) - (k : ℕ) ≤ jacoInfOutDegree u :=
        le_trans hout_k1 (jacoInfOutDegree_mono (PNat.add_one_le_iff.mpr hku))
      have hkpos : 1 ≤ (k : ℕ) := k.2
      refine ⟨fun ⟨hun, hdu⟩ ↦ .inr ⟨hku, hun, ?_⟩, ?_⟩
      · rw [jacoDegree_eq_sub_outDegree_of_lt_jacoReach hun hr] at hdu; omega
      · rintro (rfl | ⟨_, hun, hout_eq⟩)
        · exact (lt_irrefl u hku).elim
        · rw [jacoDegree_eq_sub_outDegree_of_lt_jacoReach hun hr, hout_eq]; exact ⟨hun, by omega⟩
  refine ⟨hin_deg, hmax, primeJaconian_eq_iff.mpr ⟨(hmem_iff k).mpr (.inl rfl), fun u hu ↦ ?_⟩,
    hmem_iff⟩
  rcases (hmem_iff u).mp hu with rfl | ⟨hku, _⟩
  exacts [le_rfl, le_of_lt hku]

/-- For every `n ≥ 2`, `(primeJaconian n : ℕ) = jacoMaxDegree n`. -/
theorem primeJaconian_eq_jacoMaxDegree {n : ℕ+} (hn : 2 ≤ n) :
    (primeJaconian n : ℕ) = jacoMaxDegree n := by
  obtain ⟨k, hkn, hkr, hk1⟩ := exists_reach_threshold hn
  obtain ⟨_, hmax, hprime, _⟩ := master_jaconian_of_threshold hkn hkr hk1
  rw [hprime, hmax]

/-- For every `n ≥ 2`, `jacoReach (primeJaconian n) ≤ n`. -/
theorem jacoReach_primeJaconian_le {n : ℕ+} (hn : 2 ≤ n) :
    jacoReach (primeJaconian n) ≤ (n : ℕ) := by
  obtain ⟨k, hkn, hkr, hk1⟩ := exists_reach_threshold hn
  obtain ⟨_, _, hprime, _⟩ := master_jaconian_of_threshold hkn hkr hk1
  rwa [hprime]

/-- For every `n ≥ 2`, `n < jacoReach (primeJaconian n + 1)`. -/
theorem lt_jacoReach_primeJaconian_succ {n : ℕ+} (hn : 2 ≤ n) :
    (n : ℕ) < jacoReach (primeJaconian n + 1) := by
  obtain ⟨k, hkn, hkr, hk1⟩ := exists_reach_threshold hn
  obtain ⟨_, _, hprime, _⟩ := master_jaconian_of_threshold hkn hkr hk1
  rwa [hprime]

/-- For `n ≥ 2`, `jacoReach u ≤ n` holds if and only if `u ≤ primeJaconian n`. -/
theorem jacoReach_le_iff_le_primeJaconian {n u : ℕ+} (hn : 2 ≤ n) :
    jacoReach u ≤ (n : ℕ) ↔ u ≤ primeJaconian n :=
  ⟨fun hu ↦ PNat.lt_add_one_iff.mp (jacoReach_lt_jacoReach_iff.mp
    (lt_of_le_of_lt hu (lt_jacoReach_primeJaconian_succ hn))),
    fun hu ↦ le_trans (jacoReach_strictMono.monotone hu) (jacoReach_primeJaconian_le hn)⟩

/-- For `n ≥ 2`, `primeJaconian n < n`. -/
theorem primeJaconian_lt_of_two_le {n : ℕ+} (hn : 2 ≤ n) : primeJaconian n < n :=
  (PNat.coe_lt_coe _ _).mp (lt_of_lt_of_le (val_lt_jacoReach (primeJaconian n))
    (jacoReach_primeJaconian_le hn))

/-- For every `n : ℕ+`, `jacoMaxDegree n < n`. -/
theorem jacoMaxDegree_lt_val (n : ℕ+) : jacoMaxDegree n < (n : ℕ) := by
  by_cases hn : n = 1
  · subst hn; rw [jacoMaxDegree_one]; decide
  · have hn2 : 2 ≤ n := PNat.add_one_le_iff.mpr (lt_of_le_of_ne n.2 (Ne.symm hn))
    rw [← primeJaconian_eq_jacoMaxDegree hn2]; exact primeJaconian_lt_of_two_le hn2

/-- For every `n ≥ 2`, `0 < jacoMaxDegree n`. -/
theorem jacoMaxDegree_pos_of_two_le {n : ℕ+} (hn : 2 ≤ n) : 0 < jacoMaxDegree n := by
  rw [← primeJaconian_eq_jacoMaxDegree hn]; exact (primeJaconian n).2

/-- Exact relation `jacoMaxDegree n = n - d⁻(v_{n+1})` for every `n : ℕ+`. -/
theorem jacoMaxDegree_eq_sub_inDegree_succ (n : ℕ+) :
    jacoMaxDegree n = (n : ℕ) - jacoInfInDegree (n + 1) := by
  by_cases hn : n = 1
  · subst hn; change jacoMaxDegree 1 = 1 - jacoInfInDegree 2
    rw [jacoMaxDegree_one, jacoInfInDegree_two]
  · have hn2 : 2 ≤ n := PNat.add_one_le_iff.mpr (lt_of_le_of_ne n.2 (Ne.symm hn))
    obtain ⟨k, hkn, hkr, hk1⟩ := exists_reach_threshold hn2
    obtain ⟨hin, hmax, _, _⟩ := master_jaconian_of_threshold hkn hkr hk1
    have hkn' : (k : ℕ) < (n : ℕ) := hkn; rw [hmax, hin]; omega

/-- Dual recurrence `d⁻(v_{n+1}) = n - jacoMaxDegree n` for every `n : ℕ+`. -/
theorem jacoInfInDegree_succ_eq_sub_jacoMaxDegree (n : ℕ+) :
    jacoInfInDegree (n + 1) = (n : ℕ) - jacoMaxDegree n := by
  have h := jacoMaxDegree_eq_sub_inDegree_succ n
  have hlt := jacoInfInDegree_lt_val (n + 1)
  change jacoInfInDegree (n + 1) < (n : ℕ) + 1 at hlt; omega

/-- Exact relation `jacoMaxDegree n = d⁺(v_{n+1}) - 1` for every `n : ℕ+`. -/
theorem jacoMaxDegree_eq_outDegree_succ_sub_one (n : ℕ+) :
    jacoMaxDegree n = jacoInfOutDegree (n + 1) - 1 := by
  rw [jacoMaxDegree_eq_sub_inDegree_succ, jacoInfOutDegree_eq_sub]
  have hlt := jacoInfInDegree_lt_val (n + 1)
  change jacoInfInDegree (n + 1) < (n : ℕ) + 1 at hlt
  change (n : ℕ) - jacoInfInDegree (n + 1) = (n : ℕ) + 1 - jacoInfInDegree (n + 1) - 1; omega

/-- Additive form `d⁺(v_{n+1}) = jacoMaxDegree n + 1` for every `n : ℕ+`. -/
theorem jacoInfOutDegree_succ_eq_jacoMaxDegree_add_one (n : ℕ+) :
    jacoInfOutDegree (n + 1) = jacoMaxDegree n + 1 := by
  have h := jacoMaxDegree_eq_outDegree_succ_sub_one n
  have hpos := jacoInfOutDegree_pos (n + 1); omega

/-- Characterization of `jaconianSet n` for `n ≥ 2`. -/
theorem mem_jaconianSet_iff_of_two_le {n u : ℕ+} (hn : 2 ≤ n) :
    u ∈ jaconianSet n ↔
      u = primeJaconian n ∨
        (primeJaconian n < u ∧ u ≤ n ∧ jacoInfOutDegree u = (n : ℕ) - jacoMaxDegree n) := by
  obtain ⟨k, hkn, hkr, hk1⟩ := exists_reach_threshold hn
  obtain ⟨_, hmax, hprime, hmem⟩ := master_jaconian_of_threshold hkn hkr hk1
  rw [hprime, hmax]; exact hmem u

/-- If `jacoReach i = n`, then `i` is the prime Jaconian vertex of $J_n(1)$. -/
theorem primeJaconian_eq_of_jacoReach_eq {n i : ℕ+} (h : jacoReach i = (n : ℕ)) :
    primeJaconian n = i := by
  have hn : 2 ≤ n := by
    have hge : 2 ≤ jacoReach i := jacoReach_one ▸ jacoReach_strictMono.monotone i.2
    change 2 ≤ (n : ℕ); omega
  have hle : i ≤ primeJaconian n := (jacoReach_le_iff_le_primeJaconian hn).mp h.le
  refine le_antisymm (PNat.lt_add_one_iff.mp (not_le.mp fun hge ↦ ?_)) hle
  have h1 := (jacoReach_le_iff_le_primeJaconian hn).mpr hge
  have h2 := jacoReach_lt_succ i; omega

/-- For `n ≥ 2`, `n - 1 ≤ jacoReach (primeJaconian n)`. -/
theorem sub_one_le_jacoReach_primeJaconian {n : ℕ+} (hn : 2 ≤ n) :
    (n : ℕ) - 1 ≤ jacoReach (primeJaconian n) := by
  have hgt := lt_jacoReach_primeJaconian_succ hn
  rcases jacoReach_succ_eq_or_eq_add_two (primeJaconian n) with h1 | h2 <;> omega

/-- For `n ≥ 2`, `d⁺(v_{primeJaconian n + 1})` equals `n - jacoMaxDegree n` or
`n - jacoMaxDegree n + 1`. -/
theorem jacoInfOutDegree_primeJaconian_succ_eq_or_eq {n : ℕ+} (hn : 2 ≤ n) :
    jacoInfOutDegree (primeJaconian n + 1) = (n : ℕ) - jacoMaxDegree n ∨
      jacoInfOutDegree (primeJaconian n + 1) = (n : ℕ) - jacoMaxDegree n + 1 := by
  have hgt := lt_jacoReach_primeJaconian_succ hn
  have hle := jacoReach_primeJaconian_le hn
  have hstep := jacoReach_succ_eq_or_eq_add_two (primeJaconian n)
  rw [jacoReach_eq_add_outDegree, PNat.add_coe, PNat.one_coe] at hgt hstep
  have hk := primeJaconian_eq_jacoMaxDegree hn
  have hlt := jacoMaxDegree_lt_val n
  rcases hstep with h1 | h2 <;> omega

/-- The vertex set `{v : ℕ+ | primeJaconian n < v ∧ v ≤ n}` of the Hope subgraph. -/
def hopeVerts (n : ℕ+) : Set ℕ+ := {v : ℕ+ | primeJaconian n < v ∧ v ≤ n}
/-- Definitional unfolding of `hopeVerts`. -/
lemma hopeVerts_def (n : ℕ+) : hopeVerts n = {v : ℕ+ | primeJaconian n < v ∧ v ≤ n} := by rfl
/-- Membership characterization for `hopeVerts n`. -/
@[simp, grind =] theorem mem_hopeVerts_iff {n v : ℕ+} :
    v ∈ hopeVerts n ↔ primeJaconian n < v ∧ v ≤ n := by rw [hopeVerts_def]; rfl
/-- The Hope vertex set `hopeVerts n` has `n - primeJaconian n` vertices. -/
theorem ncard_hopeVerts (n : ℕ+) : (hopeVerts n).ncard = (n : ℕ) - (primeJaconian n : ℕ) := by
  have heq : hopeVerts n = ↑(Finset.Ioc (primeJaconian n) n) := by ext v; simp
  rw [heq, Set.ncard_coe_finset, PNat.card_Ioc]

/-- The Hope subgraph $\mathbb{H}(J_n(1))$ as an induced subdigraph of `jacoInf` on `hopeVerts n`.
-/
noncomputable def hopeSubgraph (n : ℕ+) : jacoInf.Subgraph :=
  jacoInf.induceSubgraph (hopeVerts n)
/-- Definitional unfolding of `hopeSubgraph`. -/
lemma hopeSubgraph_def (n : ℕ+) : hopeSubgraph n = jacoInf.induceSubgraph (hopeVerts n) := by rfl
/-- The vertex set of `hopeSubgraph n` is `hopeVerts n`. -/
@[simp] theorem hopeSubgraph_verts (n : ℕ+) : (hopeSubgraph n).verts = hopeVerts n := by rfl
/-- Adjacency characterization for `hopeSubgraph n`. -/
@[simp, grind =] theorem hopeSubgraph_adj {n u v : ℕ+} :
    (hopeSubgraph n).Adj u v ↔ u ∈ hopeVerts n ∧ v ∈ hopeVerts n ∧ jacoInf.Adj u v := by rfl

/-- The Hope subdigraph $\mathbb{H}(J_n(1))$ as an induced `Digraph` of `jacoGraph n`. -/
noncomputable def hopeDigraph (n : ℕ+) : Digraph {v : Set.Iic n | primeJaconian n < v.1} :=
  (jacoGraph n).induce {v : Set.Iic n | primeJaconian n < v.1}
/-- Definitional unfolding of `hopeDigraph`. -/
lemma hopeDigraph_def (n : ℕ+) :
    hopeDigraph n = (jacoGraph n).induce {v : Set.Iic n | primeJaconian n < v.1} := by rfl
/-- Adjacency in `hopeDigraph n` coincides with adjacency in `jacoInf`. -/
@[simp, grind =] theorem hopeDigraph_adj {n : ℕ+} {u v : {v : Set.Iic n | primeJaconian n < v.1}} :
    (hopeDigraph n).Adj u v ↔ jacoInf.Adj u.1.1 v.1.1 := by
  rw [hopeDigraph_def, Digraph.induce_adj, jacoGraph_adj]

/-- The Hope subdigraph `hopeDigraph n` is a tournament. -/
theorem isTournament_hopeDigraph (n : ℕ+) : (hopeDigraph n).IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨(isLoopless_jacoGraph n).induce _, fun u v hne ↦ ?_⟩
  have hn : 2 ≤ n := PNat.add_one_le_iff.mpr
    (lt_of_le_of_lt (a := 1) (primeJaconian n).2 (lt_of_lt_of_le u.2 u.1.2))
  have huv_ne : u.1.1 ≠ v.1.1 := fun h ↦ hne (Subtype.ext (Subtype.ext h))
  refine ⟨fun huv hvu ↦ isOriented_jacoInf (hopeDigraph_adj.mp huv) (hopeDigraph_adj.mp hvu),
    fun hnvu ↦ ?_⟩
  rw [hopeDigraph_adj, jacoInf_adj_iff_lt_and_le_jacoReach] at hnvu ⊢
  rcases lt_or_gt_of_ne huv_ne with hlt | hgt
  · exact ⟨hlt, le_trans v.1.2 (le_trans (le_of_lt (lt_jacoReach_primeJaconian_succ hn))
      (jacoReach_strictMono.monotone (PNat.add_one_le_iff.mpr u.2)))⟩
  · exact (hnvu ⟨hgt, le_trans u.1.2 (le_trans (le_of_lt (lt_jacoReach_primeJaconian_succ hn))
      (jacoReach_strictMono.monotone (PNat.add_one_le_iff.mpr v.2)))⟩).elim

/-- The underlying undirected simple graph of `hopeDigraph n` is the complete graph `⊤`. -/
theorem toSimpleGraphInclusive_hopeDigraph (n : ℕ+) :
    (hopeDigraph n).toSimpleGraphInclusive = ⊤ :=
  (isTournament_hopeDigraph n).isOrientationOf_top.toSimpleGraphInclusive_eq

/-- The at-degree $d^*(v_i)@v_k$ attained by vertex $v_i$ in the truncated Jaco graph $J_k(1)$. -/
noncomputable def atDegree (i k : ℕ+) : ℕ := jacoDegree k i
/-- Definitional unfolding of `atDegree`. -/
lemma atDegree_def (i k : ℕ+) : atDegree i k = jacoDegree k i := by rfl
/-- `atDegree i k` equals `jacoDegree k i`. -/
theorem atDegree_eq_jacoDegree (i k : ℕ+) : atDegree i k = jacoDegree k i := by rfl

/-- When `(i, k)` is an arc of `jacoInf`, `atDegree i k = d⁻(v_i) + (k - i)`. -/
theorem atDegree_eq_inDegree_add_sub {i k : ℕ+} (hadj : jacoInf.Adj i k) :
    atDegree i k = jacoInfInDegree i + ((k : ℕ) - (i : ℕ)) := by
  have hik : i ≤ k := le_of_lt (lt_of_jacoInf_adj hadj)
  have hr : (k : ℕ) ≤ jacoReach i := (jacoInf_adj_iff_lt_and_le_jacoReach.mp hadj).2
  rw [jacoReach_eq_add_outDegree] at hr
  rw [atDegree_def, jacoDegree_eq_outDegree_add_inDegree hik, outDegree_jacoGraph_eq_min hik,
    inDegree_jacoGraph_eq_jacoInfInDegree hik]
  omega

/-- When `(i, k)` is an arc of `jacoInf`, `atDegree i k ≤ i`. -/
theorem atDegree_le_val_of_adj {i k : ℕ+} (hadj : jacoInf.Adj i k) : atDegree i k ≤ (i : ℕ) :=
  jacoDegree_le_val (le_of_lt (lt_of_jacoInf_adj hadj))

/-- When `(i, k)` is an arc of `jacoInf`, `(i, k + 1)` is an arc iff `atDegree i k < i`. -/
theorem jacoInf_adj_succ_iff_atDegree_lt {i k : ℕ+} (hadj : jacoInf.Adj i k) :
    jacoInf.Adj i (k + 1) ↔ atDegree i k < (i : ℕ) := by
  have hik : (i : ℕ) < (k : ℕ) := lt_of_jacoInf_adj hadj
  have hlt_in := jacoInfInDegree_lt_val i
  have hik1 : i < k + 1 := lt_trans (lt_of_jacoInf_adj hadj) (PNat.lt_add_right k 1)
  rw [atDegree_eq_inDegree_add_sub hadj, jacoInf_adj_iff, PNat.add_coe, PNat.one_coe]
  exact ⟨fun ⟨_, hle⟩ ↦ by omega, fun hlt ↦ ⟨hik1, by omega⟩⟩

/-! ### 4. Fundamental Properties, Adjacent-Vertex Degree Bound, and Maximum-Degree Step -/

/-- For every finite Jaco graph $J_n(1)$ with `2 ≤ n` and every `m ≤ primeJaconian n`, the degree
of $v_m$ in $J_n(1)$ equals `m`. -/
theorem jacoDegree_eq_val_of_le_primeJaconian {n m : ℕ+} (hn : 2 ≤ n)
    (hm : m ≤ primeJaconian n) : jacoDegree n m = (m : ℕ) :=
  jacoDegree_eq_val_of_jacoReach_le (le_trans hm (primeJaconian_le n))
    ((jacoReach_le_iff_le_primeJaconian hn).mpr hm)

/-- Sharpness witness on $J_1(1)$: `primeJaconian 1 = 1` yet `jacoDegree 1 1 = 0 ≠ 1`. -/
theorem not_jacoDegree_one_eq_val : primeJaconian 1 = 1 ∧ jacoDegree 1 1 ≠ (1 : ℕ) :=
  ⟨primeJaconian_one, by rw [jacoDegree_one_one]; decide⟩

/-- Monotonicity of maximum degree: `k ≤ n → jacoMaxDegree k ≤ jacoMaxDegree n`. -/
theorem jacoMaxDegree_mono : Monotone jacoMaxDegree := fun k n hkn ↦ by
  rw [jacoMaxDegree_eq_outDegree_succ_sub_one, jacoMaxDegree_eq_outDegree_succ_sub_one]
  have hm := jacoInfOutDegree_mono (add_le_add_left hkn 1); omega

/-- For every `k ≤ n`, the in-degree of vertex `k` in $J_n(1)$ equals `jacoDegree k k`. -/
theorem inDegree_jacoGraph_eq_jacoDegree_self {n k : ℕ+} (hkn : k ≤ n) :
    (jacoGraph n).inDegree ⟨k, hkn⟩ = jacoDegree k k := by
  rw [inDegree_jacoGraph_eq_jacoInfInDegree hkn, jacoDegree_eq_min le_rfl, jacoInfInDegree_eq_sub]
  have hle := jacoInfOutDegree_le_val k; omega

/-- If vertex `i ≤ n` in $J_n(1)$ has `jacoDegree n i = i` and sends an arc `(i, n)` to the last
vertex `n`, then `i` is the prime Jaconian vertex of $J_n(1)$. -/
theorem primeJaconian_eq_of_jacoDegree_eq_of_adj {n i : ℕ+} (hi : i ≤ n)
    (hd : jacoDegree n i = (i : ℕ)) (hadj : (jacoGraph n).Adj ⟨i, hi⟩ ⟨n, le_refl n⟩) :
    primeJaconian n = i :=
  primeJaconian_eq_of_jacoReach_eq <| le_antisymm
    ((jacoDegree_eq_val_iff_jacoReach_le hi).mp hd)
    (jacoInf_adj_iff_lt_and_le_jacoReach.mp (jacoGraph_adj.mp hadj)).2

/-- Consecutive vertices `j` and `j + 1` in $J_n(1)$ have degrees differing by at most `1`. -/
theorem jacoDegree_succ_le_and_le_succ {n j : ℕ+} (hj : j + 1 ≤ n) :
    jacoDegree n j ≤ jacoDegree n (j + 1) + 1 ∧
      jacoDegree n (j + 1) ≤ jacoDegree n j + 1 := by
  have hjn : j ≤ n := le_trans (le_of_lt (PNat.lt_add_right j 1)) hj
  rw [jacoDegree_eq_min hjn, jacoDegree_eq_min hj, PNat.add_coe, PNat.one_coe]
  rcases jacoInfOutDegree_succ_eq_or_eq_succ j with h | h <;> omega

/-- For any finite Jaco graph $J_n(1)$ with `2 ≤ n` and adjacent indices `2 ≤ i ≤ n`,
`|d(v_i) - d(v_{i-1})| ≤ 1`. -/
theorem natAbs_jacoDegree_sub_le_one {n i : ℕ+} (hn : 2 ≤ n) (hi2 : 2 ≤ i) (hin : i ≤ n) :
    ((jacoDegree n i : ℤ) - (jacoDegree n (i - 1) : ℤ)).natAbs ≤ 1 := by
  have hsub_succ : i - 1 + 1 = i := sub_one_add_one_of_two_le hi2
  rcases le_or_gt i (primeJaconian n) with hle | hgt
  · rw [jacoDegree_eq_val_of_le_primeJaconian hn hle,
      jacoDegree_eq_val_of_le_primeJaconian hn (le_trans (PNat.sub_le i 1) hle),
      coe_sub_one_of_two_le hi2]
    have hi2' : 2 ≤ (i : ℕ) := hi2; omega
  · obtain ⟨h1, h2⟩ := jacoDegree_succ_le_and_le_succ (n := n) (j := i - 1) (hsub_succ.symm ▸ hin)
    rw [hsub_succ] at h1 h2; omega

/-- As `n` increases to `n + 1`, `jacoMaxDegree` either repeats or increases by `1`. -/
theorem jacoMaxDegree_add_one_eq_or_eq_succ (n : ℕ+) :
    jacoMaxDegree (n + 1) = jacoMaxDegree n ∨ jacoMaxDegree (n + 1) = jacoMaxDegree n + 1 := by
  rw [jacoMaxDegree_eq_outDegree_succ_sub_one (n + 1),
    jacoMaxDegree_eq_outDegree_succ_sub_one n]
  have hpos := jacoInfOutDegree_pos (n + 1)
  rcases jacoInfOutDegree_succ_eq_or_eq_succ (n + 1) with h | h
  exacts [.inl (by omega), .inr (by omega)]

/-- Whenever `jacoMaxDegree n < jacoMaxDegree (n + 1)`, the maximum degree increases by `1`. -/
theorem jacoMaxDegree_add_one_eq_succ_of_lt {n : ℕ+}
    (h : jacoMaxDegree n < jacoMaxDegree (n + 1)) :
    jacoMaxDegree (n + 1) = jacoMaxDegree n + 1 :=
  (jacoMaxDegree_add_one_eq_or_eq_succ n).resolve_left (by omega)

/-- `jacoMaxDegree` increases at step `n + 1` iff `n + 1` lies in the range of `jacoReach`. -/
theorem jacoMaxDegree_add_one_eq_succ_iff_exists_jacoReach (n : ℕ+) :
    jacoMaxDegree (n + 1) = jacoMaxDegree n + 1 ↔ ∃ u : ℕ+, jacoReach u = (n : ℕ) + 1 := by
  have hiff := jacoInfOutDegree_succ_eq_iff_exists_jacoReach (n + 1)
  rw [PNat.add_coe, PNat.one_coe] at hiff
  rw [jacoMaxDegree_eq_outDegree_succ_sub_one (n + 1),
    jacoMaxDegree_eq_outDegree_succ_sub_one n, ← hiff]
  have hpos := jacoInfOutDegree_pos (n + 1); omega

/-- `jacoMaxDegree` repeats at step `n + 1` iff `n + 1` is not in the range of `jacoReach`. -/
theorem jacoMaxDegree_add_one_eq_self_iff_not_exists_jacoReach (n : ℕ+) :
    jacoMaxDegree (n + 1) = jacoMaxDegree n ↔ ¬ ∃ u : ℕ+, jacoReach u = (n : ℕ) + 1 := by
  have hiff := jacoInfOutDegree_succ_eq_self_iff_not_exists_jacoReach (n + 1)
  rw [PNat.add_coe, PNat.one_coe] at hiff
  rw [jacoMaxDegree_eq_outDegree_succ_sub_one (n + 1),
    jacoMaxDegree_eq_outDegree_succ_sub_one n, ← hiff]
  have hpos := jacoInfOutDegree_pos (n + 1)
  have hpos' := jacoInfOutDegree_pos (n + 1 + 1); omega

/-- Maximum degree of $J_2(1)$: `jacoMaxDegree 2 = 1`. -/
@[simp] theorem jacoMaxDegree_two : jacoMaxDegree 2 = 1 := by
  rw [jacoMaxDegree_eq_outDegree_succ_sub_one]
  change jacoInfOutDegree 3 - 1 = 1; rw [jacoInfOutDegree_three]
/-- Prime Jaconian vertex of $J_2(1)$: `primeJaconian 2 = 1`. -/
@[simp] theorem primeJaconian_two : primeJaconian 2 = 1 := by
  apply PNat.eq; rw [primeJaconian_eq_jacoMaxDegree (by decide), jacoMaxDegree_two]; rfl
/-- Maximum degree of $J_3(1)$: `jacoMaxDegree 3 = 2`. -/
@[simp] theorem jacoMaxDegree_three : jacoMaxDegree 3 = 2 := by
  have h := (jacoMaxDegree_add_one_eq_succ_iff_exists_jacoReach 2).mpr ⟨2, jacoReach_two⟩
  change jacoMaxDegree 3 = jacoMaxDegree 2 + 1 at h; rw [h, jacoMaxDegree_two]
/-- Prime Jaconian vertex of $J_3(1)$: `primeJaconian 3 = 2`. -/
@[simp] theorem primeJaconian_three : primeJaconian 3 = 2 :=
  primeJaconian_eq_of_jacoReach_eq jacoReach_two
/-- Maximum degree of $J_4(1)$: `jacoMaxDegree 4 = 2`. -/
@[simp] theorem jacoMaxDegree_four : jacoMaxDegree 4 = 2 := by
  have hno : ¬ ∃ u : ℕ+, jacoReach u = (3 : ℕ) + 1 := by
    rintro ⟨u, hu⟩
    rcases le_or_gt u 2 with hu2 | hu3
    · have := jacoReach_two ▸ jacoReach_strictMono.monotone hu2; omega
    · have := jacoReach_three ▸ jacoReach_strictMono.monotone (PNat.add_one_le_iff.mpr hu3); omega
  have h := (jacoMaxDegree_add_one_eq_self_iff_not_exists_jacoReach 3).mpr hno
  change jacoMaxDegree 4 = jacoMaxDegree 3 at h; rw [h, jacoMaxDegree_three]

/-- Non-vacuity witness on genuine finite Jaco graphs verifying both hypotheses of
`primeJaconian_eq_of_jacoDegree_eq_of_adj` at `(n, i) = (3, 2)` and both step regimes of
`jacoMaxDegree_add_one_eq_or_eq_succ` (`2 → 3` increases `1 → 2`, while `3 → 4` repeats `2`). -/
theorem jaco_section_one_witnesses :
    (jacoDegree 3 2 = 2 ∧
      (jacoGraph 3).Adj ⟨2, by decide⟩ ⟨3, le_refl 3⟩ ∧
      primeJaconian 3 = 2) ∧
    (jacoMaxDegree 3 = jacoMaxDegree 2 + 1 ∧ jacoMaxDegree 4 = jacoMaxDegree 3) := by
  refine ⟨⟨jacoDegree_eq_val_of_jacoReach_le (by decide) jacoReach_two.le, ?_,
    primeJaconian_three⟩, ⟨by simp, by simp⟩⟩
  rw [jacoGraph_adj, jacoInf_adj_iff_lt_and_le_jacoReach, jacoReach_two]
  exact ⟨by decide, le_rfl⟩

end Papers.arxiv_1404_0484
