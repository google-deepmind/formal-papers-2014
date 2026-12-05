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

public import PaperLib.Combinatorics.Digraph.Metric
public import Papers.arxiv_1404_0484.Defs

/-!
# Section 2 (Part I): Directed Distance, the Fisher Algorithm, and Jaconian Set Transitions

This module formalizes the first half of Section 2 (lines 98–198 and Open Problem 2 on line 286) of
Kok, Fisher, Wilkens, Mabula, and Mukungunugwa, *Characteristics of Finite Jaco Graphs, $J_n(1),
n \in \mathbb{N}$* (`arXiv:1404.0484v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1404.0484».jacoInf_edist_one_ne_top`,
  `Papers.«arxiv-1404.0484».jacoGraph_edist_one_ne_top`,
  `Papers.«arxiv-1404.0484».jacoGraph_dist_one_eq_jacoInf_dist`,
  `Papers.«arxiv-1404.0484».jacoInf_dist_one_mono`,
  `Papers.«arxiv-1404.0484».jacoGraph_dist_one_eq_succ_of_least_reach`:
  reachability from $v_1$, truncation invariance and monotonicity of directed distance, and the
  greedy Step 7 shortest-path recurrence.
- `Papers.«arxiv-1404.0484».jaconianSet_eq_singleton_or_pair_or_triple`,
  `Papers.«arxiv-1404.0484».card_jaconianSet_le_three`:
  three-shape classification of $\mathbb{J}(J_n(1))$ and cardinality bound $\le 3$.
- `Papers.«arxiv-1404.0484».FisherRow`, `Papers.«arxiv-1404.0484».fisherRow`,
  `Papers.«arxiv-1404.0484».fisherTable`, `Papers.«arxiv-1404.0484».fisherRow_spec`:
  executable 6-column Fisher Algorithm with exact Step 5 early exit and full 6-column soundness.
- `Papers.«arxiv-1404.0484».jacoReach_lt_and_succ_gt_of_jaconianSet_sub_one_eq_singleton`,
  `Papers.«arxiv-1404.0484».jaconianSet_eq_singleton_of_outDegree_strict_between`,
  `Papers.«arxiv-1404.0484».morrie_part_a_iff_of_jaconianSet_eq_singleton`,
  `Papers.«arxiv-1404.0484».morrie_part_b_iff_of_jaconianSet_eq_singleton`,
  `Papers.«arxiv-1404.0484».jaconianSet_sub_one_eq_singleton_iff`,
  `Papers.«arxiv-1404.0484».jaconianSet_eq_singleton_of_reach_eq_and_succ_gt`,
  `Papers.«arxiv-1404.0484».jaconianSet_eq_singleton_of_inDegree_eq_three`,
  `Papers.«arxiv-1404.0484».jaconianSet_sub_one_eq_singleton_iff_outDegree_eq`,
  `Papers.«arxiv-1404.0484».jacoMaxDegree_add_jacoMaxDegree_eq_or_sub_one`:
  reach bounds, unconditional proof of the non-repetitive out-degree conjecture, Morrie's theorem,
  Jaconian transition corollaries, triple equal in-degree uniqueness, repeated out-degree
  characterization, and the iterated maximum-degree dichotomy.

## Source correspondence

- Fisher Algorithm (lines 98–117): `FisherRow`, `fisherStep5Aux`, `fisherStep7Aux`,
  `fisherNextRow`, `fisherPrefix`, `fisherRow`, `fisherTable`, `fisherRow_spec`,
  `fisherRow_ent1`–`fisherRow_ent6`, `jacoGraph_dist_one_eq_succ_of_least_reach`.
- Proposition 2.1 (lines 118–124): `jacoReach_lt_and_succ_gt_of_jaconianSet_sub_one_eq_singleton`,
  `jacoReach_lt_and_succ_gt_witness_four`.
- Conjectured Lemma 2.2 & Open Problem 2 (lines 125–127, line 286):
  `jaconianSet_eq_singleton_of_outDegree_strict_between`, `outDegree_strict_between_witnesses`.
- Theorem 2.3 / Morrie's Theorem (lines 128–152): `morrie_part_a_of_jaconianSet`,
  `morrie_part_b_of_jaconianSet`, `not_morrie_part_a_forward_six`,
  `not_morrie_part_b_forward_four`, `morrie_part_a_iff_of_jaconianSet_eq_singleton`,
  `morrie_part_b_iff_of_jaconianSet_eq_singleton`, `morrie_part_a_iff`, `morrie_part_b_iff`,
  `morrie_witnesses`.
- Proposition 2.4 (lines 153–159): `jaconianSet_eq_singleton_or_pair_or_triple`,
  `card_jaconianSet_le_three`, `card_jaconianSet_six`.
- Corollary 2.5 (lines 160–168): `jaconianSet_eq_pair_or_triple_of_sub_one_eq_singleton`,
  `jaconianSet_sub_one_eq_singleton_of_eq_triple`,
  `not_jaconianSet_sub_one_eq_singleton_of_pair_seven`, `jaconianSet_sub_one_eq_singleton_iff`,
  `jaconianSet_sub_one_of_eq_pair`, `jaconianSet_eq_pair_iff_sub_one`.
- Corollary 2.6 (lines 169–174): `jaconianSet_eq_singleton_of_reach_eq_and_succ_gt`.
- Proposition 2.7 (lines 175–183): `jaconianSet_eq_singleton_of_inDegree_eq_three`,
  `inDegree_eq_three_witness_three_five`.
- Proposition 2.8 (lines 184–190): `not_outDegree_eq_of_jaconianSet_sub_one_two`,
  `jaconianSet_sub_one_eq_singleton_iff_outDegree_eq`, `outDegree_eq_witness_four_three`.
- Theorem 2.9 (lines 191–198): `jacoMaxDegree_add_jacoMaxDegree_eq_or_sub_one`,
  `jacoMaxDegree_add_jacoMaxDegree_eq_of_card_jaconianSet_eq_one`,
  `jacoMaxDegree_add_jacoMaxDegree_witnesses`.

## Formalization Notes

- Theorem 2.3 (`main.tex` lines 128–132) states both parts (a) and (b) as unconditional
  biconditionals assuming only that $v_k$ is the prime Jaconian vertex of $J_n(1)$ ($n \ge 2$),
  while its own proof (line 134) additionally assumes $\mathbb{J}(J_n(1)) = \{v_k\}$. Without that
  uniqueness (or reach equality $2k - d^-(v_k) = n$), the forward implications fail at $(n, k) =
  (6, 3)$ for part (a) (`not_morrie_part_a_forward_six`) and at $(n, k) = (4, 2)$ for part (b)
  (`not_morrie_part_b_forward_four`).
- Corollary 2.5 (`main.tex` lines 160–162) states that $\mathbb{J}(J_{i-1}(1)) = \{v_k\}$ ($i \ge
  2$) holds if and only if $\mathbb{J}(J_i(1))$ is $\{v_k, v_{k+1}\}$ or $\{v_k, v_{k+1},
  v_{k+2}\}$. When $\mathbb{J}(J_i(1)) = \{v_k, v_{k+1}\}$, $\mathbb{J}(J_{i-1}(1))$ can instead be
  $\{v_{k-1}, v_k, v_{k+1}\}$, as occurs at $i = 7, k = 4$ where $\mathbb{J}(J_7(1)) = \{v_4, v_5\}$
  yet $\mathbb{J}(J_6(1)) = \{v_3, v_4, v_5\}$
  (`not_jaconianSet_sub_one_eq_singleton_of_pair_seven`).
- Proposition 2.8 (`main.tex` lines 184–186) states $\mathbb{J}(J_{k-1}(1)) = \{v_{l-1}\}
  \Longleftrightarrow d^+(v_k) = d^+(v_{k+1}) = l$ without requiring $k \ge 3$. At $k = 2, l = 2$,
  $\mathbb{J}(J_1(1)) = \{v_1\}$ holds while $d^+(v_2) = 1 \neq 2$
  (`not_outDegree_eq_of_jaconianSet_sub_one_two`); for all $k \ge 3$ and $l \ge 2$, the
  biconditional holds (`jaconianSet_sub_one_eq_singleton_iff_outDegree_eq`).
-/

@[expose] public section

namespace Papers.arxiv_1404_0484

/-! ### 1. Directed Shortest-Path Distance and the Greedy Step 7 Recurrence -/

private lemma coe_sub_one_of_two_le {i : ℕ+} (hi : 2 ≤ i) :
    ((i - 1 : ℕ+) : ℕ) = (i : ℕ) - 1 := by
  have hlt : (1 : ℕ+) < i := PNat.add_one_le_iff.mp hi
  rw [PNat.sub_coe, ite_eq_left hlt]; rfl
private lemma sub_one_add_one_of_two_le {i : ℕ+} (hi : 2 ≤ i) : i - 1 + 1 = i :=
  PNat.sub_add_of_lt (PNat.add_one_le_iff.mp hi)
private lemma sub_one_add_two_of_two_le {k : ℕ+} (hk : 2 ≤ k) : k - 1 + 2 = k + 1 := by
  apply PNat.eq; rw [PNat.add_coe, coe_sub_one_of_two_le hk, PNat.add_coe, PNat.one_coe]
  have hk' : 2 ≤ (k : ℕ) := hk; change (k : ℕ) - 1 + 2 = (k : ℕ) + 1; omega
private lemma two_le_sub_one_of_three_le {i : ℕ+} (hi : 3 ≤ i) : 2 ≤ i - 1 := by
  change 2 ≤ ((i - 1 : ℕ+) : ℕ)
  rw [coe_sub_one_of_two_le (le_trans (by decide : (2 : ℕ+) ≤ 3) hi)]
  have hi' : 3 ≤ (i : ℕ) := hi; omega
private lemma three_le_of_two_le_ne {i : ℕ+} (hi : 2 ≤ i) (hne : i ≠ 2) : 3 ≤ i := by
  change 3 ≤ (i : ℕ)
  have hi' : 2 ≤ (i : ℕ) := hi
  have hne' : (i : ℕ) ≠ 2 := fun e ↦ hne (PNat.eq e); omega
private lemma sub_one_val_lt {i : ℕ+} (hi : 2 ≤ i) : ((i - 1 : ℕ+) : ℕ) < (i : ℕ) := by
  rw [coe_sub_one_of_two_le hi]; have hp : 1 ≤ (i : ℕ) := i.2; omega
private lemma add_one_le_add_two (k : ℕ+) : k + 1 ≤ k + 2 := by
  change (k : ℕ) + 1 ≤ (k : ℕ) + 2; omega
private lemma add_one_add_one_eq_add_two (k : ℕ+) : k + 1 + 1 = k + 2 :=
  Subtype.ext (by change (k : ℕ) + 1 + 1 = (k : ℕ) + 2; omega)
private lemma pnat_ne_of_val_ne {a b : ℕ+} (h : (a : ℕ) ≠ (b : ℕ)) : a ≠ b :=
  fun e ↦ h (congrArg PNat.val e)

private lemma pnat_monotone_of_le_add_one {β : Type*} [Preorder β] {f : ℕ+ → β}
    (h : ∀ i : ℕ+, f i ≤ f (i + 1)) : Monotone f := by
  have hg : Monotone (fun n : ℕ ↦ f n.succPNat) :=
    monotone_nat_of_le_succ fun n ↦ by
      have heq : (n + 1).succPNat = n.succPNat + 1 := Subtype.ext rfl
      rw [heq]; exact h n.succPNat
  intro a b hab
  have ha : (a.natPred).succPNat = a := OrderIso.pnatIsoNat.symm_apply_apply a
  have hb : (b.natPred).succPNat = b := OrderIso.pnatIsoNat.symm_apply_apply b
  rw [← ha, ← hb]; exact hg (PNat.natPred_le_natPred.mpr hab)

private lemma reflTransGen_jacoInf_one (i : ℕ+) : Relation.ReflTransGen jacoInf.Adj 1 i := by
  suffices h : ∀ m : ℕ, Relation.ReflTransGen jacoInf.Adj 1 m.succPNat by
    have hi : (i.natPred).succPNat = i := OrderIso.pnatIsoNat.symm_apply_apply i
    exact hi ▸ h i.natPred
  intro m; induction m with
  | zero => exact .refl
  | succ m ih =>
    have heq : (m + 1).succPNat = m.succPNat + 1 := Subtype.ext rfl
    exact heq ▸ ih.tail (jacoInf_adj_succ m.succPNat)

/-- Every vertex `i` in the infinite Jaco graph `jacoInf` is at finite directed distance from `1`.
-/
theorem jacoInf_edist_one_ne_top (i : ℕ+) : jacoInf.edist 1 i ≠ ⊤ :=
  Digraph.edist_ne_top_iff_reflTransGen.mpr (reflTransGen_jacoInf_one i)
/-- Casting `jacoInf.dist 1 i` to `ℕ∞` recovers `jacoInf.edist 1 i`. -/
theorem natCast_jacoInf_dist_one (i : ℕ+) :
    ((jacoInf.dist 1 i : ℕ) : ℕ∞) = jacoInf.edist 1 i := by
  rw [Digraph.dist_def]; exact ENat.natCast_toNat (jacoInf_edist_one_ne_top i)

private lemma jacoGraph_edist_le_length_arrowWalk {n u v : ℕ+} (hu : u ≤ n)
    (p : TauCeti.ArrowWalk jacoInf.AdjHom u v) (hv : v ≤ n) :
    (jacoGraph n).edist ⟨u, hu⟩ ⟨v, hv⟩ ≤ p.length := by
  induction p with
  | nil => simp
  | @cons x y q e ih =>
    have hx : x ≤ n := le_trans (le_of_lt (lt_of_jacoInf_adj e.down)) hv
    have htri := (jacoGraph n).edist_triangle ⟨u, hu⟩ ⟨x, hx⟩ ⟨y, hv⟩
    have hstep := Digraph.edist_le_of_adj (D := jacoGraph n)
      (u := ⟨x, hx⟩) (v := ⟨y, hv⟩) (jacoGraph_adj.mpr e.down)
    change (jacoGraph n).edist ⟨u, hu⟩ ⟨y, hv⟩ ≤ (TauCeti.ArrowWalk.length q : ℕ∞) + 1
    exact htri.trans (add_le_add (ih hx) hstep)

/-- Extended directed distance between any two vertices `u, v ≤ n` in `jacoGraph n` equals their
extended directed distance in `jacoInf`. -/
theorem jacoGraph_edist_eq_jacoInf_edist {n u v : ℕ+} (hu : u ≤ n) (hv : v ≤ n) :
    (jacoGraph n).edist ⟨u, hu⟩ ⟨v, hv⟩ = jacoInf.edist u v := by
  refine le_antisymm ?_
    (Digraph.Hom.edist_le ⟨Subtype.val, fun h ↦ jacoGraph_adj.mp h⟩ ⟨u, hu⟩ ⟨v, hv⟩)
  rw [Digraph.edist_def]; exact le_iInf fun p ↦ jacoGraph_edist_le_length_arrowWalk hu p hv
/-- Extended directed distance from `1` to `i ≤ n` in `jacoGraph n` equals `jacoInf.edist 1 i`. -/
theorem jacoGraph_edist_one_eq_jacoInf_edist {n i : ℕ+} (hi : i ≤ n) :
    (jacoGraph n).edist ⟨1, n.2⟩ ⟨i, hi⟩ = jacoInf.edist 1 i :=
  jacoGraph_edist_eq_jacoInf_edist n.2 hi
/-- Every vertex `i ≤ n` in `jacoGraph n` is at finite directed distance from `1`. -/
theorem jacoGraph_edist_one_ne_top {n i : ℕ+} (hi : i ≤ n) :
    (jacoGraph n).edist ⟨1, n.2⟩ ⟨i, hi⟩ ≠ ⊤ := by
  rw [jacoGraph_edist_one_eq_jacoInf_edist hi]; exact jacoInf_edist_one_ne_top i
/-- Finite directed distance between any two vertices `u, v ≤ n` in `jacoGraph n` equals their
finite directed distance in `jacoInf`. -/
theorem jacoGraph_dist_eq_jacoInf_dist {n u v : ℕ+} (hu : u ≤ n) (hv : v ≤ n) :
    (jacoGraph n).dist ⟨u, hu⟩ ⟨v, hv⟩ = jacoInf.dist u v := by
  rw [Digraph.dist_def, Digraph.dist_def, jacoGraph_edist_eq_jacoInf_edist hu hv]
/-- Finite directed distance from `1` to `i ≤ n` in `jacoGraph n` equals `jacoInf.dist 1 i`. -/
theorem jacoGraph_dist_one_eq_jacoInf_dist {n i : ℕ+} (hi : i ≤ n) :
    (jacoGraph n).dist ⟨1, n.2⟩ ⟨i, hi⟩ = jacoInf.dist 1 i :=
  jacoGraph_dist_eq_jacoInf_dist n.2 hi
/-- Casting `(jacoGraph n).dist ⟨1, n.2⟩ ⟨i, hi⟩` to `ℕ∞` recovers `(jacoGraph n).edist`. -/
theorem natCast_jacoGraph_dist_one {n i : ℕ+} (hi : i ≤ n) :
    (((jacoGraph n).dist ⟨1, n.2⟩ ⟨i, hi⟩ : ℕ) : ℕ∞) = (jacoGraph n).edist ⟨1, n.2⟩ ⟨i, hi⟩ := by
  rw [Digraph.dist_def]; exact ENat.natCast_toNat (jacoGraph_edist_one_ne_top hi)

private lemma jacoInf_dist_one_le_succ (i : ℕ+) :
    jacoInf.dist 1 i ≤ jacoInf.dist 1 (i + 1) := by
  obtain ⟨p, hp⟩ :=
    Digraph.exists_arrowWalk_length_eq_edist_of_ne_top (jacoInf_edist_one_ne_top (i + 1))
  have hplen : p.length = jacoInf.dist 1 (i + 1) :=
    Nat.cast_injective (R := ℕ∞) (hp.trans (natCast_jacoInf_dist_one (i + 1)).symm)
  generalize hv : i + 1 = v at p hp hplen
  cases p with
  | nil => exact (ne_of_gt (lt_of_le_of_lt i.2 (PNat.lt_add_right i 1)) hv).elim
  | @cons u _ q e =>
    subst hv
    rcases jacoInf_adj_iff_lt_and_le_jacoReach.mp e.down with ⟨hult1, hreach⟩
    have hplen' : TauCeti.ArrowWalk.length q + 1 = jacoInf.dist 1 (i + 1) := hplen
    rcases eq_or_lt_of_le (PNat.lt_add_one_iff.mp hult1) with rfl | hult
    · have hle : jacoInf.dist 1 u ≤ TauCeti.ArrowWalk.length q := by
        rw [← Nat.cast_le (α := ℕ∞), natCast_jacoInf_dist_one]; exact Digraph.edist_le_length q
      omega
    · have hadj_ui : jacoInf.Adj u i :=
        jacoInf_adj_iff_lt_and_le_jacoReach.mpr ⟨hult, le_trans (Nat.le_succ _) hreach⟩
      have hle : jacoInf.dist 1 i ≤ (TauCeti.ArrowWalk.cons q ⟨hadj_ui⟩).length := by
        rw [← Nat.cast_le (α := ℕ∞), natCast_jacoInf_dist_one]
        exact Digraph.edist_le_length (TauCeti.ArrowWalk.cons q ⟨hadj_ui⟩)
      change jacoInf.dist 1 i ≤ TauCeti.ArrowWalk.length q + 1 at hle; omega

/-- Shortest-path distance from `1` in `jacoInf` is monotone in the target vertex index. -/
theorem jacoInf_dist_one_mono : Monotone (jacoInf.dist 1) :=
  pnat_monotone_of_le_add_one jacoInf_dist_one_le_succ
/-- Extended shortest-path distance from `1` in `jacoInf` is monotone in the target vertex index. -/
theorem jacoInf_edist_one_mono : Monotone (jacoInf.edist 1) := fun _ _ hij ↦ by
  rw [← natCast_jacoInf_dist_one, ← natCast_jacoInf_dist_one]
  exact Nat.cast_le.mpr (jacoInf_dist_one_mono hij)

/-- Greedy shortest-path recurrence in `jacoInf`: for `2 ≤ i`, if `k < i` is the smallest vertex
with `i ≤ k + d⁺(v_k)`, then `jacoInf.dist 1 i = jacoInf.dist 1 k + 1`. -/
theorem jacoInf_dist_one_eq_succ_of_least_reach {i k : ℕ+} (hi : 2 ≤ i) (hki : k < i)
    (hreach : (i : ℕ) ≤ (k : ℕ) + jacoInfOutDegree k)
    (hmin : ∀ m : ℕ+, m < k → (m : ℕ) + jacoInfOutDegree m < (i : ℕ)) :
    jacoInf.dist 1 i = jacoInf.dist 1 k + 1 := by
  have hadj_ki : jacoInf.Adj k i := by
    rw [jacoInf_adj_iff_lt_and_le_jacoReach, jacoReach_eq_add_outDegree]; exact ⟨hki, hreach⟩
  have hle : jacoInf.dist 1 i ≤ jacoInf.dist 1 k + 1 := by
    rw [← Nat.cast_le (α := ℕ∞), Nat.cast_add, Nat.cast_one, natCast_jacoInf_dist_one,
      natCast_jacoInf_dist_one]
    exact (jacoInf.edist_triangle 1 k i).trans
      (add_le_add_right (Digraph.edist_le_of_adj hadj_ki) _)
  refine le_antisymm hle ?_
  obtain ⟨p, hp⟩ :=
    Digraph.exists_arrowWalk_length_eq_edist_of_ne_top (jacoInf_edist_one_ne_top i)
  have hplen : p.length = jacoInf.dist 1 i :=
    Nat.cast_injective (R := ℕ∞) (hp.trans (natCast_jacoInf_dist_one i).symm)
  generalize hv : i = v at p hp hplen; cases p with
  | nil => exact (ne_of_gt (PNat.add_one_le_iff.mp hi) hv).elim
  | @cons u _ q e =>
    subst hv
    have hu_reach : (i : ℕ) ≤ (u : ℕ) + jacoInfOutDegree u := by
      rw [← jacoReach_eq_add_outDegree]; exact (jacoInf_adj_iff_lt_and_le_jacoReach.mp e.down).2
    have hku : k ≤ u := not_lt.mp fun huk ↦ not_lt_of_ge hu_reach (hmin u huk)
    have hdu : jacoInf.dist 1 u ≤ TauCeti.ArrowWalk.length q := by
      rw [← Nat.cast_le (α := ℕ∞), natCast_jacoInf_dist_one]; exact Digraph.edist_le_length q
    have hdk : jacoInf.dist 1 k ≤ jacoInf.dist 1 u := jacoInf_dist_one_mono hku
    have hplen' : TauCeti.ArrowWalk.length q + 1 = jacoInf.dist 1 i := hplen; omega
/-- Greedy shortest-path recurrence in `jacoGraph`: for `2 ≤ i`, if `k < i` is the smallest vertex
with `i ≤ k + d⁺(v_k)`, then `d_{J_i(1)}(v_1, v_i) = d_{J_k(1)}(v_1, v_k) + 1`. -/
theorem jacoGraph_dist_one_eq_succ_of_least_reach {i k : ℕ+} (hi : 2 ≤ i) (hki : k < i)
    (hreach : (i : ℕ) ≤ (k : ℕ) + jacoInfOutDegree k)
    (hmin : ∀ m : ℕ+, m < k → (m : ℕ) + jacoInfOutDegree m < (i : ℕ)) :
    (jacoGraph i).dist ⟨1, i.2⟩ ⟨i, le_refl i⟩ =
      (jacoGraph k).dist ⟨1, k.2⟩ ⟨k, le_refl k⟩ + 1 := by
  rw [jacoGraph_dist_one_eq_jacoInf_dist (le_refl i),
    jacoGraph_dist_one_eq_jacoInf_dist (le_refl k)]
  exact jacoInf_dist_one_eq_succ_of_least_reach hi hki hreach hmin

/-! ### 2. Three-Shape Classification of `jaconianSet` and Reach Threshold Equivalences -/

private lemma mem_jaconianSet_primeJaconian_add_iff {n u : ℕ+} (hn : 2 ≤ n)
    (hu : primeJaconian n < u) (hule : u ≤ primeJaconian n + 2) :
    u ∈ jaconianSet n ↔ jacoInfOutDegree u = (n : ℕ) - (primeJaconian n : ℕ) := by
  rw [mem_jaconianSet_iff_of_two_le hn]
  have hmax : (primeJaconian n : ℕ) = jacoMaxDegree n := primeJaconian_eq_jacoMaxDegree hn
  refine ⟨fun h ↦ h.elim (fun heq ↦ (ne_of_gt hu heq).elim) fun h' ↦ hmax ▸ h'.2.2,
    fun hout ↦ .inr ⟨hu, ?_, hmax ▸ hout⟩⟩
  have hkn : primeJaconian n < n := primeJaconian_lt_of_two_le hn
  rcases eq_or_lt_of_le (PNat.add_one_le_iff.mpr hu) with rfl | hgt
  · exact PNat.add_one_le_iff.mpr hkn
  · have hu_eq : u = primeJaconian n + 2 :=
      le_antisymm hule (by have h1 : (primeJaconian n : ℕ) + 2 ≤ (u : ℕ) := hgt; exact h1)
    by_contra hnotle; push Not at hnotle
    have hn_eq : n = primeJaconian n + 1 :=
      le_antisymm (PNat.lt_add_one_iff.mp (hu_eq ▸ hnotle)) (PNat.add_one_le_iff.mpr hkn)
    have hn_val : (n : ℕ) = (primeJaconian n : ℕ) + 1 := congrArg PNat.val hn_eq
    have hu3 : (3 : ℕ+) ≤ u := by
      rw [hu_eq]; change 3 ≤ (primeJaconian n : ℕ) + 2
      have hp : 1 ≤ (primeJaconian n : ℕ) := (primeJaconian n).2; omega
    have hge2 : 2 ≤ jacoInfOutDegree u := jacoInfOutDegree_three ▸ jacoInfOutDegree_mono hu3; omega
private lemma subset_primeJaconian_triple (n : ℕ+) :
    jaconianSet n ⊆ {primeJaconian n, primeJaconian n + 1, primeJaconian n + 2} := by
  intro u hu; by_cases hn1 : n = 1
  · subst hn1; rw [jaconianSet_one] at hu; rw [primeJaconian_one]
    simp only [Finset.mem_singleton] at hu; subst hu; simp
  · have hn2 : 2 ≤ n := PNat.add_one_le_iff.mpr (lt_of_le_of_ne n.2 (Ne.symm hn1))
    rcases (mem_jaconianSet_iff_of_two_le hn2).mp hu with rfl | ⟨hgt, _, hout⟩
    · simp
    · by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hu3 : primeJaconian n + 1 + 2 ≤ u := by
        change (primeJaconian n : ℕ) + 1 + 2 ≤ (u : ℕ)
        have hgt' : (primeJaconian n : ℕ) < (u : ℕ) := hgt
        have h1 : (u : ℕ) ≠ (primeJaconian n : ℕ) + 1 := fun e ↦ hnot.2.1 (PNat.eq e)
        have h2 : (u : ℕ) ≠ (primeJaconian n : ℕ) + 2 := fun e ↦ hnot.2.2 (PNat.eq e); omega
      have hk1_gt := lt_jacoReach_primeJaconian_succ hn2
      rw [jacoReach_eq_add_outDegree, PNat.add_coe, PNat.one_coe] at hk1_gt
      have hmax := primeJaconian_eq_jacoMaxDegree hn2
      have hlt2 := jacoInfOutDegree_lt_add_two (primeJaconian n + 1)
      have hmono := jacoInfOutDegree_mono hu3; omega

/-- For every finite Jaco graph $J_n(1)$, with `k = primeJaconian n`, `jaconianSet n` is `{k}`,
`{k, k + 1}`, or `{k, k + 1, k + 2}`. -/
theorem jaconianSet_eq_singleton_or_pair_or_triple (n : ℕ+) :
    jaconianSet n = {primeJaconian n} ∨ jaconianSet n = {primeJaconian n, primeJaconian n + 1} ∨
      jaconianSet n = {primeJaconian n, primeJaconian n + 1, primeJaconian n + 2} := by
  have hk_mem : primeJaconian n ∈ jaconianSet n := primeJaconian_mem_jaconianSet n
  have hsub := subset_primeJaconian_triple n
  by_cases hn1 : n = 1
  · subst hn1; exact .inl (by rw [jaconianSet_one, primeJaconian_one])
  · have hn2 : 2 ≤ n := PNat.add_one_le_iff.mpr (lt_of_le_of_ne n.2 (Ne.symm hn1))
    by_cases hk2 : primeJaconian n + 2 ∈ jaconianSet n
    · have hk1 : primeJaconian n + 1 ∈ jaconianSet n := by
        have hout2 :=
          (mem_jaconianSet_primeJaconian_add_iff hn2 (PNat.lt_add_right _ 2) le_rfl).mp hk2
        have h := lt_jacoReach_primeJaconian_succ hn2
        rw [jacoReach_eq_add_outDegree, PNat.add_coe, PNat.one_coe] at h
        have hle := jacoInfOutDegree_mono (add_one_le_add_two (primeJaconian n))
        exact (mem_jaconianSet_primeJaconian_add_iff hn2 (PNat.lt_add_right _ 1)
          (add_one_le_add_two _)).mpr (by omega)
      refine .inr (.inr (Finset.Subset.antisymm hsub fun u hu ↦ ?_))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption
    · by_cases hk1 : primeJaconian n + 1 ∈ jaconianSet n
      · refine .inr (.inl (Finset.Subset.antisymm (fun u hu ↦ ?_) fun u hu ↦ ?_))
        · have hu' := hsub hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu' ⊢
          rcases hu' with rfl | rfl | rfl; exacts [.inl rfl, .inr rfl, (hk2 hu).elim]
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl <;> assumption
      · refine .inl (Finset.Subset.antisymm (fun u hu ↦ ?_)
          (Finset.singleton_subset_iff.mpr hk_mem))
        have hu' := hsub hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu' ⊢
        rcases hu' with rfl | rfl | rfl; exacts [rfl, (hk1 hu).elim, (hk2 hu).elim]
/-- Every finite Jaco graph $J_n(1)$ has at most `3` Jaconian vertices. -/
theorem card_jaconianSet_le_three (n : ℕ+) : (jaconianSet n).card ≤ 3 := by
  rcases jaconianSet_eq_singleton_or_pair_or_triple n with h | h | h
  · rw [h, Finset.card_singleton]; decide
  · rw [h]; exact le_trans (Finset.card_insert_le _ _) (by simp)
  · rw [h]; exact le_trans (Finset.card_insert_le _ _)
      (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1)

private lemma primeJaconian_of_jaconianSet_eq_pair {n k : ℕ+} (h : jaconianSet n = {k, k + 1}) :
    primeJaconian n = k := by
  refine primeJaconian_eq_iff.mpr ⟨by rw [h]; simp, fun j hj ↦ ?_⟩
  rw [h, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl; exacts [le_rfl, le_of_lt (PNat.lt_add_right k 1)]
private lemma primeJaconian_of_jaconianSet_eq_triple {n k : ℕ+}
    (h : jaconianSet n = {k, k + 1, k + 2}) : primeJaconian n = k := by
  refine primeJaconian_eq_iff.mpr ⟨by rw [h]; simp, fun j hj ↦ ?_⟩
  rw [h, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl
  exacts [le_rfl, le_of_lt (PNat.lt_add_right k 1), le_of_lt (PNat.lt_add_right k 2)]
private lemma jaconianSet_eq_singleton_primeJaconian_iff {n : ℕ+} (hn : 2 ≤ n) :
    jaconianSet n = {primeJaconian n} ↔ (n : ℕ) + 1 < jacoReach (primeJaconian n + 1) := by
  have hk1_ge : (n : ℕ) + 1 ≤ jacoReach (primeJaconian n + 1) := lt_jacoReach_primeJaconian_succ hn
  have hk1_mem : primeJaconian n + 1 ∈ jaconianSet n ↔
      jacoReach (primeJaconian n + 1) = (n : ℕ) + 1 := by
    rw [mem_jaconianSet_primeJaconian_add_iff hn (PNat.lt_add_right _ 1) (add_one_le_add_two _),
      jacoReach_eq_add_outDegree, PNat.add_coe, PNat.one_coe]
    have hlt : (primeJaconian n : ℕ) < (n : ℕ) := primeJaconian_lt_of_two_le hn; omega
  refine ⟨fun h ↦ ?_, fun hgt ↦ ?_⟩
  · have hnot : primeJaconian n + 1 ∉ jaconianSet n := by
      rw [h, Finset.mem_singleton]; exact ne_of_gt (PNat.lt_add_right _ 1)
    have hne := hk1_mem.not.mp hnot; omega
  · have hnot : primeJaconian n + 1 ∉ jaconianSet n := hk1_mem.not.mpr (by omega)
    rcases jaconianSet_eq_singleton_or_pair_or_triple n with h1 | h2 | h3
    · exact h1
    · exfalso; apply hnot; rw [h2]; simp
    · exfalso; apply hnot; rw [h3]; simp
private lemma jaconianSet_eq_singleton_iff_reach_and_succ {n k : ℕ+} (hn : 2 ≤ n) :
    jaconianSet n = {k} ↔ jacoReach k = (n : ℕ) ∧ jacoReach (k + 1) = (n : ℕ) + 2 := by
  refine ⟨fun h ↦ ?_, fun ⟨hrk, hrk1⟩ ↦ ?_⟩
  · have hk := primeJaconian_of_jaconianSet_eq_singleton h
    have hgt := hk ▸ (jaconianSet_eq_singleton_primeJaconian_iff hn).mp (hk.symm ▸ h)
    have hle := hk ▸ jacoReach_primeJaconian_le hn
    rcases jacoReach_succ_eq_or_eq_add_two k with hs1 | hs2 <;> omega
  · have hk := primeJaconian_eq_of_jacoReach_eq hrk
    rw [← hk]; exact (jaconianSet_eq_singleton_primeJaconian_iff hn).mpr (by rw [hk, hrk1]; omega)
private lemma primeJaconian_add_one_eq_if_jaconianSet {n : ℕ+} (hn : 2 ≤ n) :
    primeJaconian (n + 1) =
      if jaconianSet n = {primeJaconian n} then primeJaconian n else primeJaconian n + 1 := by
  have hn1 : 2 ≤ n + 1 := le_trans hn (le_of_lt (PNat.lt_add_right n 1))
  have hk_reach : jacoReach (primeJaconian n) ≤ (n : ℕ) + 1 :=
    le_trans (jacoReach_primeJaconian_le hn) (Nat.le_succ _)
  split_ifs with huniq
  · have hgt := (jaconianSet_eq_singleton_primeJaconian_iff hn).mp huniq
    refine le_antisymm ?_ ((jacoReach_le_iff_le_primeJaconian hn1).mp hk_reach)
    exact PNat.lt_add_one_iff.mp (not_le.mp fun hle ↦
      not_lt_of_ge ((jacoReach_le_iff_le_primeJaconian hn1).mpr hle) hgt)
  · have hge := lt_jacoReach_primeJaconian_succ hn
    have hnotgt := (jaconianSet_eq_singleton_primeJaconian_iff hn).not.mp huniq
    have heq1 : jacoReach (primeJaconian n + 1) = (n : ℕ) + 1 := by omega
    have hgt2 := heq1 ▸ jacoReach_lt_succ (primeJaconian n + 1)
    refine le_antisymm ?_ ((jacoReach_le_iff_le_primeJaconian hn1).mp heq1.le)
    exact PNat.lt_add_one_iff.mp (not_le.mp fun hle ↦
      not_lt_of_ge ((jacoReach_le_iff_le_primeJaconian hn1).mpr hle) hgt2)

/-! ### 3. Executable Fisher Algorithm and 6-Column Soundness -/

/-- A single row of the 6-column table produced by the Fisher Algorithm for the finite Jaco graph
$J_i(1)$, storing `(i, d⁻(v_i), d⁺(v_i), 𝕁(J_i(1)), Δ(J_i(1)), d_{J_i(1)}(v_1, v_i))`. -/
@[ext]
structure FisherRow where
  /-- Column 1: vertex index `i`. -/
  ent1 : ℕ+
  /-- Column 2: in-degree `d⁻(v_i)`. -/
  ent2 : ℕ
  /-- Column 3: infinite out-degree `d⁺(v_i)`. -/
  ent3 : ℕ
  /-- Column 4: Jaconian vertex set `𝕁(J_i(1))`. -/
  ent4 : Finset ℕ+
  /-- Column 5: maximum degree `Δ(J_i(1))`. -/
  ent5 : ℕ
  /-- Column 6: shortest-path distance `d_{J_i(1)}(v_1, v_i)`. -/
  ent6 : ℕ
  deriving DecidableEq

/-- Step 5 early-exit scan of the Fisher Algorithm by structural fuel recursion: starting from
`acc` at `l = t + 1`, tests `i - ent_{1l} + ent_{2l} = t` for `l = t + 1, …, i - 1`, inserting `l`
while equality holds and exiting immediately to Step 6 on the first mismatch. -/
def fisherStep5Aux : ℕ → ℕ+ → ℕ+ → (ℕ+ → FisherRow) → ℕ+ → Finset ℕ+ → Finset ℕ+
  | 0, _, _, _, _, acc => acc
  | fuel + 1, i, t, lookup, l, acc =>
    if l < i then
      let rl := lookup l
      if (i : ℕ) - (rl.ent1 : ℕ) + rl.ent2 = (t : ℕ) then
        fisherStep5Aux fuel i t lookup (l + 1) (insert l acc)
      else acc
    else acc
/-- Definitional unfolding of `fisherStep5Aux` at successor fuel. -/
lemma fisherStep5Aux_succ (fuel : ℕ) (i t : ℕ+) (lookup : ℕ+ → FisherRow)
    (l : ℕ+) (acc : Finset ℕ+) :
    fisherStep5Aux (fuel + 1) i t lookup l acc =
      if l < i then
        let rl := lookup l
        if (i : ℕ) - (rl.ent1 : ℕ) + rl.ent2 = (t : ℕ) then
          fisherStep5Aux fuel i t lookup (l + 1) (insert l acc)
        else acc
      else acc := rfl

/-- Step 7 greedy search of the Fisher Algorithm by structural fuel recursion: scans `cur = 1, 2,
…, i - 1`, selects the smallest `k` with `i ≤ k + ent_{3k}`, and returns `ent_{6k} + 1`. -/
def fisherStep7Aux : ℕ → ℕ+ → (ℕ+ → FisherRow) → ℕ+ → ℕ
  | 0, _, _, _ => 0
  | fuel + 1, i, lookup, cur =>
    if cur < i then
      let rk := lookup cur
      if (i : ℕ) ≤ (cur : ℕ) + rk.ent3 then rk.ent6 + 1
      else fisherStep7Aux fuel i lookup (cur + 1)
    else 0
/-- Definitional unfolding of `fisherStep7Aux` at successor fuel. -/
lemma fisherStep7Aux_succ (fuel : ℕ) (i : ℕ+) (lookup : ℕ+ → FisherRow) (cur : ℕ+) :
    fisherStep7Aux (fuel + 1) i lookup cur =
      if cur < i then
        let rk := lookup cur
        if (i : ℕ) ≤ (cur : ℕ) + rk.ent3 then rk.ent6 + 1
        else fisherStep7Aux fuel i lookup (cur + 1)
      else 0 := rfl

/-- Single-step row transition implementing Steps 1–7 of the Fisher Algorithm for `i ≥ 4` from a
prefix row lookup `lookup`. -/
def fisherNextRow (i : ℕ+) (lookup : ℕ+ → FisherRow) : FisherRow :=
  let prev := lookup (i - 1)
  let ent2 : ℕ := (prev.ent1 : ℕ) - prev.ent5
  let k : ℕ+ := if hne : prev.ent4.Nonempty then prev.ent4.min' hne else 1
  let t : ℕ+ := if prev.ent4 = {k} then k else k + 1
  ⟨i, ent2, (i : ℕ) - ent2, fisherStep5Aux (i : ℕ) i t lookup (t + 1) {t},
    (t : ℕ), fisherStep7Aux (i : ℕ) i lookup 1⟩
/-- Definitional unfolding of `fisherNextRow`. -/
lemma fisherNextRow_def (i : ℕ+) (lookup : ℕ+ → FisherRow) :
    fisherNextRow i lookup =
      let prev := lookup (i - 1)
      let ent2 : ℕ := (prev.ent1 : ℕ) - prev.ent5
      let k : ℕ+ := if hne : prev.ent4.Nonempty then prev.ent4.min' hne else 1
      let t : ℕ+ := if prev.ent4 = {k} then k else k + 1
      ⟨i, ent2, (i : ℕ) - ent2, fisherStep5Aux (i : ℕ) i t lookup (t + 1) {t},
        (t : ℕ), fisherStep7Aux (i : ℕ) i lookup 1⟩ := rfl

/-- Bottom-up prefix table of the first `n` rows of the Fisher Algorithm, defined by structural
recursion on `n` for fast kernel reduction. -/
def fisherPrefix : ℕ → List FisherRow
  | 0 => []
  | 1 => [⟨1, 0, 1, {1}, 0, 0⟩]
  | 2 => [⟨1, 0, 1, {1}, 0, 0⟩, ⟨2, 1, 1, {1, 2}, 1, 1⟩]
  | 3 => [⟨1, 0, 1, {1}, 0, 0⟩, ⟨2, 1, 1, {1, 2}, 1, 1⟩, ⟨3, 1, 2, {2}, 2, 2⟩]
  | m + 4 =>
    let rows := fisherPrefix (m + 3)
    let fallback : FisherRow := ⟨1, 0, 1, {1}, 0, 0⟩
    rows ++ [fisherNextRow ⟨m + 4, Nat.succ_pos _⟩ fun idx ↦ rows.getD ((idx : ℕ) - 1) fallback]
/-- Definitional unfolding of `fisherPrefix` at `m + 4`. -/
lemma fisherPrefix_add_four (m : ℕ) :
    fisherPrefix (m + 4) =
      let rows := fisherPrefix (m + 3)
      let fallback : FisherRow := ⟨1, 0, 1, {1}, 0, 0⟩
      rows ++ [fisherNextRow ⟨m + 4, Nat.succ_pos _⟩
        fun idx ↦ rows.getD ((idx : ℕ) - 1) fallback] := rfl

/-- Computable 6-column Fisher Algorithm row function on `ℕ+`. -/
def fisherRow (i : ℕ+) : FisherRow :=
  (fisherPrefix (i : ℕ)).getD ((i : ℕ) - 1) ⟨1, 0, 1, {1}, 0, 0⟩
/-- Definitional unfolding of `fisherRow`. -/
lemma fisherRow_def (i : ℕ+) :
    fisherRow i = (fisherPrefix (i : ℕ)).getD ((i : ℕ) - 1) ⟨1, 0, 1, {1}, 0, 0⟩ := rfl

private lemma length_fisherPrefix (n : ℕ) : (fisherPrefix n).length = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 | 3 => rfl
    | m + 4 =>
      rw [fisherPrefix_add_four, List.length_append, List.length_singleton, ih (m + 3) (by omega)]

private lemma getD_fisherPrefix_of_le {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (fisherPrefix n).getD (k - 1) ⟨1, 0, 1, {1}, 0, 0⟩ =
      (fisherPrefix k).getD (k - 1) ⟨1, 0, 1, {1}, 0, 0⟩ := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · rfl
    · rw [← ih (Nat.lt_succ_iff.mp hlt)]
      match m with
      | 0 => omega
      | 1 => obtain rfl : k = 1 := (by omega); rfl
      | 2 => rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;> rfl
      | r + 3 =>
        have hlen : k - 1 < (fisherPrefix (r + 3)).length := by rw [length_fisherPrefix]; omega
        change ((fisherPrefix (r + 3) ++ [_]).getD (k - 1) _) = _
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]
private lemma fisherStep5Aux_congr {fuel : ℕ} {i t : ℕ+} {f g : ℕ+ → FisherRow} {l : ℕ+}
    {acc : Finset ℕ+} (hfg : ∀ m : ℕ+, m < i → f m = g m) :
    fisherStep5Aux fuel i t f l acc = fisherStep5Aux fuel i t g l acc := by
  induction fuel generalizing l acc with
  | zero => rfl
  | succ fuel ih =>
    rw [fisherStep5Aux_succ, fisherStep5Aux_succ]
    by_cases hl : l < i
    · rw [ite_eq_left hl, ite_eq_left hl]; dsimp only; rw [hfg l hl]; split_ifs; exacts [ih, rfl]
    · rw [ite_eq_right hl, ite_eq_right hl]
private lemma fisherStep7Aux_congr {fuel : ℕ} {i : ℕ+} {f g : ℕ+ → FisherRow} {cur : ℕ+}
    (hfg : ∀ m : ℕ+, m < i → f m = g m) :
    fisherStep7Aux fuel i f cur = fisherStep7Aux fuel i g cur := by
  induction fuel generalizing cur with
  | zero => rfl
  | succ fuel ih =>
    rw [fisherStep7Aux_succ, fisherStep7Aux_succ]
    by_cases hcur : cur < i
    · rw [ite_eq_left hcur, ite_eq_left hcur]; dsimp only; rw [hfg cur hcur]
      split_ifs; exacts [rfl, ih]
    · rw [ite_eq_right hcur, ite_eq_right hcur]

/-- Base evaluation of `fisherRow 1`. -/
@[simp] theorem fisherRow_one : fisherRow 1 = ⟨1, 0, 1, {1}, 0, 0⟩ := rfl
/-- Base evaluation of `fisherRow 2`. -/
@[simp] theorem fisherRow_two : fisherRow 2 = ⟨2, 1, 1, {1, 2}, 1, 1⟩ := rfl
/-- Base evaluation of `fisherRow 3`. -/
@[simp] theorem fisherRow_three : fisherRow 3 = ⟨3, 1, 2, {2}, 2, 2⟩ := rfl
/-- Recursive characterization of `fisherRow i` for `4 ≤ i` via `fisherNextRow i fisherRow`. -/
theorem fisherRow_eq_fisherNextRow {i : ℕ+} (hi : 4 ≤ i) :
    fisherRow i = fisherNextRow i fisherRow := by
  have hi' : 4 ≤ (i : ℕ) := hi
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (i : ℕ) = m + 4 := ⟨(i : ℕ) - 4, by omega⟩
  have hi_eq : i = ⟨m + 4, Nat.succ_pos _⟩ := PNat.eq hm
  rw [fisherRow_def]; conv_lhs => rw [hm, fisherPrefix_add_four]
  have hlen : (fisherPrefix (m + 3)).length = m + 3 := length_fisherPrefix (m + 3)
  have hlast : ((fisherPrefix (m + 3) ++
      [fisherNextRow ⟨m + 4, Nat.succ_pos _⟩ fun idx ↦
        (fisherPrefix (m + 3)).getD ((idx : ℕ) - 1) ⟨1, 0, 1, {1}, 0, 0⟩]).getD
      (m + 4 - 1) ⟨1, 0, 1, {1}, 0, 0⟩) =
      fisherNextRow ⟨m + 4, Nat.succ_pos _⟩ (fun idx ↦
        (fisherPrefix (m + 3)).getD ((idx : ℕ) - 1) ⟨1, 0, 1, {1}, 0, 0⟩) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen]; omega)]
    have hidx : m + 4 - 1 - (fisherPrefix (m + 3)).length = 0 := by rw [hlen]; omega
    rw [hidx]; rfl
  rw [hlast, ← hi_eq]
  have hlookup : ∀ idx : ℕ+, idx < i →
      (fisherPrefix (m + 3)).getD ((idx : ℕ) - 1) ⟨1, 0, 1, {1}, 0, 0⟩ = fisherRow idx := by
    intro idx hidx; have hlt : (idx : ℕ) < (i : ℕ) := hidx
    exact getD_fisherPrefix_of_le idx.2 (by omega)
  have hprev_lt : i - 1 < i := sub_one_val_lt (le_trans (by decide : (2 : ℕ+) ≤ 4) hi)
  rw [fisherNextRow_def, fisherNextRow_def, hlookup (i - 1) hprev_lt]; dsimp only; congr 1
  exacts [fisherStep5Aux_congr hlookup, fisherStep7Aux_congr hlookup]

/-- Outer table loop (Steps 0, 8, 9) of the Fisher Algorithm for `4 ≤ s`, producing the list of
rows `i = 4, 5, …, s`. -/
def fisherTable (s : ℕ+) : List FisherRow :=
  (List.range ((s : ℕ) - 3)).map fun m ↦ fisherRow ⟨m + 4, by omega⟩
/-- Definitional unfolding of `fisherTable`. -/
lemma fisherTable_def (s : ℕ+) :
    fisherTable s = (List.range ((s : ℕ) - 3)).map fun m ↦ fisherRow ⟨m + 4, by omega⟩ := rfl
/-- Length of `fisherTable s` is `(s : ℕ) - 3`. -/
@[simp, grind =] theorem fisherTable_length (s : ℕ+) :
    (fisherTable s).length = (s : ℕ) - 3 := by
  rw [fisherTable_def, List.length_map, List.length_range]
/-- Membership characterization for `fisherTable s`. -/
@[simp, grind =] theorem mem_fisherTable_iff {s : ℕ+} {row : FisherRow} :
    row ∈ fisherTable s ↔ ∃ i : ℕ+, 4 ≤ i ∧ i ≤ s ∧ fisherRow i = row := by
  rw [fisherTable_def, List.mem_map]; refine ⟨?_, ?_⟩
  · rintro ⟨m, hm, rfl⟩; rw [List.mem_range] at hm
    exact ⟨⟨m + 4, by omega⟩, by change 4 ≤ m + 4; omega, by change m + 4 ≤ (s : ℕ); omega, rfl⟩
  · rintro ⟨i, hi4, his, rfl⟩
    have hi4' : 4 ≤ (i : ℕ) := hi4; have his' : (i : ℕ) ≤ (s : ℕ) := his
    refine ⟨(i : ℕ) - 4, List.mem_range.mpr (by omega), ?_⟩
    congr 1; apply PNat.eq; change (i : ℕ) - 4 + 4 = (i : ℕ); omega
private lemma jacoInfInDegree_four : jacoInfInDegree 4 = 1 := by
  change jacoInfInDegree (3 + 1) = 1
  rw [jacoInfInDegree_succ_eq_sub_jacoMaxDegree 3, jacoMaxDegree_three]; rfl
private lemma jacoInfOutDegree_four : jacoInfOutDegree 4 = 3 := by
  rw [jacoInfOutDegree_eq_sub, jacoInfInDegree_four]; rfl
private lemma not_mem_jaconianSet_self_of_four_le {i : ℕ+} (hi : 4 ≤ i) :
    i ∉ jaconianSet i := by
  have hi2 : 2 ≤ i := le_trans (by decide : (2 : ℕ+) ≤ 4) hi
  intro hmem; have hsub := subset_primeJaconian_triple i hmem
  rw [mem_jaconianSet_iff_of_two_le hi2] at hmem
  rcases hmem with heq | ⟨_, _, hout⟩
  · exact ne_of_gt (primeJaconian_lt_of_two_le hi2) heq
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hsub
    have hmax := primeJaconian_eq_jacoMaxDegree hi2
    have hge3 : 3 ≤ jacoInfOutDegree i := jacoInfOutDegree_four ▸ jacoInfOutDegree_mono hi
    rcases hsub with heq | heq | heq
    · exact ne_of_gt (primeJaconian_lt_of_two_le hi2) heq
    · have hval : (i : ℕ) = (primeJaconian i : ℕ) + 1 := congrArg PNat.val heq; omega
    · have hval : (i : ℕ) = (primeJaconian i : ℕ) + 2 := congrArg PNat.val heq; omega

private lemma fisherStep5Aux_eq_jaconianSet {i : ℕ+} (hi : 4 ≤ i) (lookup : ℕ+ → FisherRow)
    (h1 : ∀ m : ℕ+, m < i → (lookup m).ent1 = m)
    (h2 : ∀ m : ℕ+, m < i → (lookup m).ent2 = jacoInfInDegree m) :
    fisherStep5Aux (i : ℕ) i (primeJaconian i) lookup (primeJaconian i + 1) {primeJaconian i} =
      jaconianSet i := by
  have hi2 : 2 ≤ i := le_trans (by decide : (2 : ℕ+) ≤ 4) hi
  have hi4' : 4 ≤ (i : ℕ) := hi
  obtain ⟨f, hf⟩ : ∃ f : ℕ, (i : ℕ) = f + 3 := ⟨(i : ℕ) - 3, by omega⟩
  have hmax := primeJaconian_eq_jacoMaxDegree hi2
  have htest_iff : ∀ l : ℕ+, l < i → primeJaconian i < l →
      ((i : ℕ) - ((lookup l).ent1 : ℕ) + (lookup l).ent2 = (primeJaconian i : ℕ) ↔
        l ∈ jaconianSet i) := by
    intro l hl htl; rw [h1 l hl, h2 l hl, mem_jaconianSet_iff_of_two_le hi2]
    have hbal := jacoInfOutDegree_add_jacoInfInDegree l
    have hlt_val : (l : ℕ) < (i : ℕ) := hl
    have ht_lt : (primeJaconian i : ℕ) < (i : ℕ) := primeJaconian_lt_of_two_le hi2
    exact ⟨fun _ ↦ .inr ⟨htl, le_of_lt hl, by omega⟩,
      fun h ↦ h.elim (fun e ↦ (ne_of_gt htl e).elim) fun ⟨_, _, _⟩ ↦ by omega⟩
  have heq_ins1 : insert (primeJaconian i + 1) ({primeJaconian i} : Finset ℕ+) =
      {primeJaconian i, primeJaconian i + 1} := by ext x; simp [or_comm]
  have heq_ins2 : insert (primeJaconian i + 2)
      ({primeJaconian i, primeJaconian i + 1} : Finset ℕ+) =
      {primeJaconian i, primeJaconian i + 1, primeJaconian i + 2} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  conv_lhs => rw [hf]
  rcases jaconianSet_eq_singleton_or_pair_or_triple i with hs1 | hs2 | hs3
  · rw [fisherStep5Aux_succ]
    by_cases hl1 : primeJaconian i + 1 < i
    · have hnot1 : primeJaconian i + 1 ∉ jaconianSet i := by
        rw [hs1, Finset.mem_singleton]; exact ne_of_gt (PNat.lt_add_right _ 1)
      have hcond1 := (htest_iff _ hl1 (PNat.lt_add_right _ 1)).not.mpr hnot1
      rw [ite_eq_left hl1]; dsimp only; rw [ite_eq_right hcond1, hs1]
    · rw [ite_eq_right hl1, hs1]
  · have ht1_mem : primeJaconian i + 1 ∈ jaconianSet i := by rw [hs2]; simp
    have hl1 : primeJaconian i + 1 < i :=
      lt_of_le_of_ne (le_of_mem_jaconianSet ht1_mem) fun heq ↦
        not_mem_jaconianSet_self_of_four_le hi (by rw [heq] at ht1_mem; exact ht1_mem)
    have hcond1 := (htest_iff _ hl1 (PNat.lt_add_right _ 1)).mpr ht1_mem
    rw [fisherStep5Aux_succ, ite_eq_left hl1]; dsimp only
    rw [ite_eq_left hcond1, heq_ins1, add_one_add_one_eq_add_two, fisherStep5Aux_succ]
    by_cases hl2 : primeJaconian i + 2 < i
    · have hnot2 : primeJaconian i + 2 ∉ jaconianSet i := by
        rw [hs2, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨ne_of_gt (PNat.lt_add_right _ 2), pnat_ne_of_val_ne (by
          change (primeJaconian i : ℕ) + 2 ≠ (primeJaconian i : ℕ) + 1; omega)⟩
      have hcond2 := (htest_iff _ hl2 (PNat.lt_add_right _ 2)).not.mpr hnot2
      rw [ite_eq_left hl2]; dsimp only; rw [ite_eq_right hcond2, hs2]
    · rw [ite_eq_right hl2, hs2]
  · have ht1_mem : primeJaconian i + 1 ∈ jaconianSet i := by rw [hs3]; simp
    have ht2_mem : primeJaconian i + 2 ∈ jaconianSet i := by rw [hs3]; simp
    have hl2 : primeJaconian i + 2 < i :=
      lt_of_le_of_ne (le_of_mem_jaconianSet ht2_mem) fun heq ↦
        not_mem_jaconianSet_self_of_four_le hi (by rw [heq] at ht2_mem; exact ht2_mem)
    have hl1 : primeJaconian i + 1 < i := lt_of_le_of_lt (add_one_le_add_two _) hl2
    have hcond1 := (htest_iff _ hl1 (PNat.lt_add_right _ 1)).mpr ht1_mem
    have hcond2 := (htest_iff _ hl2 (PNat.lt_add_right _ 2)).mpr ht2_mem
    rw [fisherStep5Aux_succ, ite_eq_left hl1]; dsimp only
    rw [ite_eq_left hcond1, heq_ins1, add_one_add_one_eq_add_two, fisherStep5Aux_succ,
      ite_eq_left hl2]; dsimp only
    rw [ite_eq_left hcond2, heq_ins2, fisherStep5Aux_succ]
    by_cases hl3 : primeJaconian i + 2 + 1 < i
    · have hnot3 : primeJaconian i + 2 + 1 ∉ jaconianSet i := by
        rw [hs3]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨pnat_ne_of_val_ne (by
            change (primeJaconian i : ℕ) + 2 + 1 ≠ (primeJaconian i : ℕ); omega),
          pnat_ne_of_val_ne (by
            change (primeJaconian i : ℕ) + 2 + 1 ≠ (primeJaconian i : ℕ) + 1; omega),
          pnat_ne_of_val_ne (by
            change (primeJaconian i : ℕ) + 2 + 1 ≠ (primeJaconian i : ℕ) + 2; omega)⟩
      have hcond3 := (htest_iff _ hl3
        (lt_trans (PNat.lt_add_right _ 2) (PNat.lt_add_right _ 1))).not.mpr hnot3
      rw [ite_eq_left hl3]; dsimp only; rw [ite_eq_right hcond3, hs3]
    · rw [ite_eq_right hl3, hs3]

private lemma fisherStep7Aux_eq_dist {i : ℕ+} (hi : 2 ≤ i) (lookup : ℕ+ → FisherRow)
    (h3 : ∀ m : ℕ+, m < i → (lookup m).ent3 = jacoInfOutDegree m)
    (h6 : ∀ m : ℕ+, m < i → (lookup m).ent6 = (jacoGraph m).dist ⟨1, m.2⟩ ⟨m, le_refl m⟩) :
    fisherStep7Aux (i : ℕ) i lookup 1 = (jacoGraph i).dist ⟨1, i.2⟩ ⟨i, le_refl i⟩ := by
  have haux : ∀ (fuel : ℕ) (cur : ℕ+), cur < i → (i : ℕ) - (cur : ℕ) ≤ fuel →
      (∀ m : ℕ+, m < cur → (m : ℕ) + jacoInfOutDegree m < (i : ℕ)) →
      fisherStep7Aux fuel i lookup cur = (jacoGraph i).dist ⟨1, i.2⟩ ⟨i, le_refl i⟩ := by
    intro fuel; induction fuel with
    | zero => intro cur hcur hfuel _; have hlt : (cur : ℕ) < (i : ℕ) := hcur; omega
    | succ fuel ih =>
      intro cur hcur hfuel hmin; rw [fisherStep7Aux_succ, ite_eq_left hcur]; dsimp only
      by_cases hle : (i : ℕ) ≤ (cur : ℕ) + (lookup cur).ent3
      · rw [ite_eq_left hle, h6 cur hcur]; rw [h3 cur hcur] at hle
        exact (jacoGraph_dist_one_eq_succ_of_least_reach hi hcur hle hmin).symm
      · rw [ite_eq_right hle]
        have hlt_reach : (cur : ℕ) + jacoInfOutDegree cur < (i : ℕ) := by
          rw [h3 cur hcur] at hle; omega
        have hcur1_lt : cur + 1 < i := by
          by_contra hge
          have hcur_eq : cur = i - 1 := PNat.eq (by
            rw [coe_sub_one_of_two_le hi]
            have h1 : (cur : ℕ) < (i : ℕ) := hcur
            have h2 : ¬ ((cur : ℕ) + 1 < (i : ℕ)) := hge; omega)
          rw [hcur_eq, coe_sub_one_of_two_le hi] at hlt_reach
          have hpos := jacoInfOutDegree_pos (i - 1); have hi' : 2 ≤ (i : ℕ) := hi; omega
        refine ih (cur + 1) hcur1_lt
          (by change (i : ℕ) - ((cur : ℕ) + 1) ≤ fuel; have : (cur : ℕ) < (i : ℕ) := hcur; omega)
          fun m hm ↦ ?_
        rcases lt_or_eq_of_le (PNat.lt_add_one_iff.mp hm) with hmc | rfl
        exacts [hmin m hmc, hlt_reach]
  exact haux (i : ℕ) 1 (PNat.add_one_le_iff.mp hi) (Nat.sub_le _ _)
    fun m hm ↦ (not_lt_of_ge m.2 hm).elim

/-- Complete 6-column soundness of `fisherRow` for every `i : ℕ+`. -/
theorem fisherRow_spec (i : ℕ+) :
    (fisherRow i).ent1 = i ∧ (fisherRow i).ent2 = jacoInfInDegree i ∧
      (fisherRow i).ent3 = jacoInfOutDegree i ∧ (fisherRow i).ent4 = jaconianSet i ∧
      (fisherRow i).ent5 = jacoMaxDegree i ∧
      (fisherRow i).ent6 = (jacoGraph i).dist ⟨1, i.2⟩ ⟨i, le_refl i⟩ := by
  have hadj12 : jacoInf.Adj 1 2 := jacoInf_adj_succ 1
  have hdist12 : jacoInf.dist 1 2 = 1 := by
    rw [Digraph.dist_def, Digraph.edist_eq_one_of_adj_of_ne hadj12 (by decide)]; rfl
  induction hn : (i : ℕ) using Nat.strongRecOn generalizing i with
  | ind n ih =>
    subst hn
    by_cases hi1 : i = 1
    · subst hi1; simp
    · by_cases hi2 : i = 2
      · subst hi2
        have hset2 : jaconianSet 2 = {1, 2} := by
          rcases jaconianSet_eq_singleton_or_pair_or_triple 2 with h | h | h
          · exfalso
            have := (jaconianSet_eq_singleton_primeJaconian_iff (by decide : (2 : ℕ+) ≤ 2)).mp h
            rw [primeJaconian_two] at this; change 2 + 1 < jacoReach 2 at this
            rw [jacoReach_two] at this; omega
          · rwa [primeJaconian_two] at h
          · exfalso; have h3 : (3 : ℕ+) ∈ jaconianSet 2 := by rw [h, primeJaconian_two]; decide
            exact absurd (le_of_mem_jaconianSet h3) (by decide)
        have hdist2 : (jacoGraph 2).dist ⟨1, by decide⟩ ⟨2, le_refl 2⟩ = 1 := by
          rw [jacoGraph_dist_one_eq_jacoInf_dist (le_refl 2), hdist12]
        simp [hset2, hdist2]
      · by_cases hi3 : i = 3
        · subst hi3
          have hset3 : jaconianSet 3 = {2} :=
            (jaconianSet_eq_singleton_iff_reach_and_succ (by decide : (2 : ℕ+) ≤ 3)).mpr
              ⟨jacoReach_two, jacoReach_three⟩
          have hdist3 : (jacoGraph 3).dist ⟨1, by decide⟩ ⟨3, le_refl 3⟩ = 2 := by
            rw [jacoGraph_dist_one_eq_jacoInf_dist (le_refl 3),
              jacoInf_dist_one_eq_succ_of_least_reach (i := 3) (k := 2) (by decide) (by decide)
                (by rw [jacoInfOutDegree_two]; decide) (fun m hm ↦ by
                  obtain rfl : m = 1 := le_one_iff_eq_one.mp (PNat.lt_add_one_iff.mp hm)
                  rw [jacoInfOutDegree_one]; decide), hdist12]
          simp [hset3, hdist3]
        · have hi4 : 4 ≤ i := by
            change 4 ≤ (i : ℕ); have h1 : (i : ℕ) ≠ 1 := fun e ↦ hi1 (PNat.eq e)
            have h2 : (i : ℕ) ≠ 2 := fun e ↦ hi2 (PNat.eq e)
            have h3 : (i : ℕ) ≠ 3 := fun e ↦ hi3 (PNat.eq e); have hp : 1 ≤ (i : ℕ) := i.2; omega
          have hi2_le : 2 ≤ i := le_trans (by decide : (2 : ℕ+) ≤ 4) hi4
          have hi1_two := two_le_sub_one_of_three_le (le_trans (by decide : (3 : ℕ+) ≤ 4) hi4)
          have hsub_add := sub_one_add_one_of_two_le hi2_le
          obtain ⟨hp1, _, _, hp4, hp5, _⟩ := ih _ (sub_one_val_lt hi2_le) (i - 1) rfl
          rw [fisherRow_eq_fisherNextRow hi4, fisherNextRow_def]
          have hent2 : ((fisherRow (i - 1)).ent1 : ℕ) - (fisherRow (i - 1)).ent5 =
              jacoInfInDegree i := by
            rw [hp1, hp5, ← hsub_add, jacoInfInDegree_succ_eq_sub_jacoMaxDegree, hsub_add]
          have hk_eq : (if hne : (fisherRow (i - 1)).ent4.Nonempty
              then (fisherRow (i - 1)).ent4.min' hne else 1) = primeJaconian (i - 1) := by
            have hne : (fisherRow (i - 1)).ent4.Nonempty := hp4 ▸ jaconianSet_nonempty (i - 1)
            rw [dite_eq_left hne]; simp_rw [hp4]; exact (primeJaconian_def (i - 1)).symm
          have ht_eq : (if (fisherRow (i - 1)).ent4 = {primeJaconian (i - 1)}
              then primeJaconian (i - 1) else primeJaconian (i - 1) + 1) = primeJaconian i := by
            rw [hp4, ← primeJaconian_add_one_eq_if_jaconianSet hi1_two, hsub_add]
          refine ⟨rfl, hent2, ?_, ?_, ?_, ?_⟩
          · dsimp only; rw [hent2, ← jacoInfOutDegree_eq_sub]
          · dsimp only; rw [hk_eq, ht_eq]; exact fisherStep5Aux_eq_jaconianSet hi4 fisherRow
              (fun m hm ↦ (ih m hm m rfl).1) (fun m hm ↦ (ih m hm m rfl).2.1)
          · dsimp only; rw [hk_eq, ht_eq, primeJaconian_eq_jacoMaxDegree hi2_le]
          · dsimp only; exact fisherStep7Aux_eq_dist hi2_le fisherRow
              (fun m hm ↦ (ih m hm m rfl).2.2.1) (fun m hm ↦ (ih m hm m rfl).2.2.2.2.2)

/-- Column 1 projection of `fisherRow`: `(fisherRow i).ent1 = i`. -/
@[simp, grind =] theorem fisherRow_ent1 (i : ℕ+) : (fisherRow i).ent1 = i := (fisherRow_spec i).1
/-- Column 2 projection of `fisherRow`: `(fisherRow i).ent2 = jacoInfInDegree i`. -/
@[simp, grind =] theorem fisherRow_ent2 (i : ℕ+) : (fisherRow i).ent2 = jacoInfInDegree i :=
  (fisherRow_spec i).2.1
/-- Column 3 projection of `fisherRow`: `(fisherRow i).ent3 = jacoInfOutDegree i`. -/
@[simp, grind =] theorem fisherRow_ent3 (i : ℕ+) : (fisherRow i).ent3 = jacoInfOutDegree i :=
  (fisherRow_spec i).2.2.1
/-- Column 4 projection of `fisherRow`: `(fisherRow i).ent4 = jaconianSet i`. -/
@[simp, grind =] theorem fisherRow_ent4 (i : ℕ+) : (fisherRow i).ent4 = jaconianSet i :=
  (fisherRow_spec i).2.2.2.1
/-- Column 5 projection of `fisherRow`: `(fisherRow i).ent5 = jacoMaxDegree i`. -/
@[simp, grind =] theorem fisherRow_ent5 (i : ℕ+) : (fisherRow i).ent5 = jacoMaxDegree i :=
  (fisherRow_spec i).2.2.2.2.1
/-- Column 6 projection of `fisherRow`: `(fisherRow i).ent6` equals `d_{J_i(1)}(v_1, v_i)`. -/
@[simp, grind =] theorem fisherRow_ent6 (i : ℕ+) :
    (fisherRow i).ent6 = (jacoGraph i).dist ⟨1, i.2⟩ ⟨i, le_refl i⟩ :=
  (fisherRow_spec i).2.2.2.2.2
/-- Extended-distance form of Column 6 of `fisherRow`. -/
theorem natCast_fisherRow_ent6 (i : ℕ+) :
    (((fisherRow i).ent6 : ℕ) : ℕ∞) = (jacoGraph i).edist ⟨1, i.2⟩ ⟨i, le_refl i⟩ := by
  rw [fisherRow_ent6, natCast_jacoGraph_dist_one (le_refl i)]

/-- Step 2 recurrence identity for `2 ≤ i`: `d⁻(v_i) = (i - 1) - Δ(J_{i-1}(1))`. -/
theorem jacoInfInDegree_eq_sub_one_sub_jacoMaxDegree {i : ℕ+} (hi : 2 ≤ i) :
    jacoInfInDegree i = ((i : ℕ) - 1) - jacoMaxDegree (i - 1) := by
  conv_lhs => rw [← sub_one_add_one_of_two_le hi]
  rw [jacoInfInDegree_succ_eq_sub_jacoMaxDegree, coe_sub_one_of_two_le hi]
/-- Step 2 Hope-vertex cardinality identity for `3 ≤ i`: `d⁻(v_i)` equals the order of the Hope
subgraph `hopeVerts (i - 1)`. -/
theorem jacoInfInDegree_eq_ncard_hopeVerts_sub_one {i : ℕ+} (hi : 3 ≤ i) :
    jacoInfInDegree i = (hopeVerts (i - 1)).ncard := by
  have hi2 : 2 ≤ i := le_trans (by decide : (2 : ℕ+) ≤ 3) hi
  rw [jacoInfInDegree_eq_sub_one_sub_jacoMaxDegree hi2, ncard_hopeVerts,
    primeJaconian_eq_jacoMaxDegree (two_le_sub_one_of_three_le hi), coe_sub_one_of_two_le hi2]
/-- Step 2 column recurrence for `4 ≤ i`: `(fisherRow i).ent2 = (i - 1) - Δ(J_{i-1}(1))`. -/
theorem fisherRow_ent2_eq_sub_jacoMaxDegree {i : ℕ+} (hi : 4 ≤ i) :
    (fisherRow i).ent2 = ((i : ℕ) - 1) - jacoMaxDegree (i - 1) := by
  rw [fisherRow_ent2]
  exact jacoInfInDegree_eq_sub_one_sub_jacoMaxDegree (le_trans (by decide : (2 : ℕ+) ≤ 4) hi)
/-- Sharpness witness for `card_jaconianSet_le_three`: `J_6(1)` has `3` Jaconian vertices
`{3, 4, 5}`. -/
theorem card_jaconianSet_six : (jaconianSet 6).card = 3 := by
  rw [← fisherRow_ent4]; decide

/-! ### 4. Reach Bounds, Non-Repetitive Out-Degrees, and Uniqueness Criteria -/

/-- If `4 ≤ i` and `jaconianSet (i - 1) = {k}`, then `k + d⁺(v_k) < i` and
`i < (k + 1) + d⁺(v_{k+1})`. -/
theorem jacoReach_lt_and_succ_gt_of_jaconianSet_sub_one_eq_singleton {i k : ℕ+} (hi : 4 ≤ i)
    (huniq : jaconianSet (i - 1) = {k}) :
    (k : ℕ) + jacoInfOutDegree k < (i : ℕ) ∧
      (i : ℕ) < ((k : ℕ) + 1) + jacoInfOutDegree (k + 1) := by
  have hi2 : 2 ≤ i := le_trans (by decide : (2 : ℕ+) ≤ 4) hi
  have hi1_two := two_le_sub_one_of_three_le (le_trans (by decide : (3 : ℕ+) ≤ 4) hi)
  obtain ⟨hrk, hrk1⟩ := (jaconianSet_eq_singleton_iff_reach_and_succ hi1_two).mp huniq
  rw [jacoReach_eq_add_outDegree, coe_sub_one_of_two_le hi2] at hrk
  rw [jacoReach_eq_add_outDegree, PNat.add_coe, PNat.one_coe, coe_sub_one_of_two_le hi2] at hrk1
  have hi4 : 4 ≤ (i : ℕ) := hi; omega

/-- Non-vacuity witness at `i = 4, k = 2` for
`jacoReach_lt_and_succ_gt_of_jaconianSet_sub_one_eq_singleton`. -/
theorem jacoReach_lt_and_succ_gt_witness_four :
    4 ≤ (4 : ℕ+) ∧ jaconianSet (4 - 1) = {2} ∧
      2 + jacoInfOutDegree 2 < 4 ∧ 4 < (2 + 1) + jacoInfOutDegree (2 + 1) := by
  change 4 ≤ (4 : ℕ+) ∧ jaconianSet 3 = {2} ∧
    2 + jacoInfOutDegree 2 < 4 ∧ 4 < 3 + jacoInfOutDegree 3
  simp only [← fisherRow_ent4, ← fisherRow_ent3]; decide

/-- If `k + d⁺(v_k) = i` and `i + 1 < (k + 1) + d⁺(v_{k+1})`, then `k` is the unique Jaconian
vertex of $J_i(1)$. -/
theorem jaconianSet_eq_singleton_of_reach_eq_and_succ_gt {i k : ℕ+}
    (hk : (k : ℕ) + jacoInfOutDegree k = (i : ℕ))
    (hk1 : (i : ℕ) + 1 < ((k : ℕ) + 1) + jacoInfOutDegree (k + 1)) :
    jaconianSet i = {k} := by
  have hrk : jacoReach k = (i : ℕ) := by rw [jacoReach_eq_add_outDegree]; exact hk
  have hi2 : 2 ≤ i := by
    have hge : 2 ≤ jacoReach k := jacoReach_one ▸ jacoReach_strictMono.monotone k.2
    change 2 ≤ (i : ℕ); omega
  have hprime : primeJaconian i = k := primeJaconian_eq_of_jacoReach_eq hrk
  have hrk1 : (i : ℕ) + 1 < jacoReach (k + 1) := by
    rw [jacoReach_eq_add_outDegree, PNat.add_coe, PNat.one_coe]; exact hk1
  rw [← hprime]
  exact (jaconianSet_eq_singleton_primeJaconian_iff hi2).mpr (hprime ▸ hrk1)

/-- Unconditional proof of the non-repetitive out-degree conjecture: if `2 ≤ n`, `d⁺(v_n) = l`,
and `d⁺(v_{n-1}) < d⁺(v_n) < d⁺(v_{n+1})`, then `jaconianSet n = {l}`. -/
theorem jaconianSet_eq_singleton_of_outDegree_strict_between {n l : ℕ+} (hn : 2 ≤ n)
    (hl : jacoInfOutDegree n = (l : ℕ))
    (hprev : jacoInfOutDegree (n - 1) < jacoInfOutDegree n)
    (hnext : jacoInfOutDegree n < jacoInfOutDegree (n + 1)) :
    jaconianSet n = {l} := by
  have hsub : n - 1 + 1 = n := sub_one_add_one_of_two_le hn
  have hstep_prev : jacoInfOutDegree (n - 1 + 1) = jacoInfOutDegree (n - 1) + 1 :=
    (jacoInfOutDegree_succ_eq_or_eq_succ (n - 1)).resolve_left fun h ↦ by rw [hsub] at h; omega
  obtain ⟨u, hu⟩ := (jacoInfOutDegree_succ_eq_iff_exists_jacoReach (n - 1)).mp hstep_prev
  rw [coe_sub_one_of_two_le hn] at hu
  have hstep_next : jacoInfOutDegree (n + 1) = jacoInfOutDegree n + 1 :=
    (jacoInfOutDegree_succ_eq_or_eq_succ n).resolve_left (by omega)
  obtain ⟨w, hw⟩ := (jacoInfOutDegree_succ_eq_iff_exists_jacoReach n).mp hstep_next
  obtain rfl : w = l := PNat.eq ((jacoInfOutDegree_of_jacoReach_eq hw).symm.trans hl)
  have hn' : 2 ≤ (n : ℕ) := hn
  have hno : ¬ ∃ z : ℕ+, jacoReach z = (n : ℕ) + 1 := fun ⟨z, hz⟩ ↦
    not_exists_three_consecutive_jacoReach ((n : ℕ) - 1)
      ⟨⟨u, hu⟩, ⟨w, by omega⟩, ⟨z, by omega⟩⟩
  have hr1 : jacoReach (w + 1) = (n : ℕ) + 2 :=
    hw ▸ (jacoReach_succ_eq_or_eq_add_two w).resolve_left fun h1 ↦ hno ⟨w + 1, by omega⟩
  refine jaconianSet_eq_singleton_of_reach_eq_and_succ_gt ?_ ?_
  · rw [← jacoReach_eq_add_outDegree]; exact hw
  · rw [jacoReach_eq_add_outDegree, PNat.add_coe, PNat.one_coe] at hr1; omega

/-- Non-vacuity witnesses at `(n, l) = (3, 2)` and `(n, l) = (8, 5)` for
`jaconianSet_eq_singleton_of_outDegree_strict_between`. -/
theorem outDegree_strict_between_witnesses :
    (jacoInfOutDegree 3 = 2 ∧ jacoInfOutDegree (3 - 1) < jacoInfOutDegree 3 ∧
      jacoInfOutDegree 3 < jacoInfOutDegree 4 ∧ jaconianSet 3 = {2}) ∧
    (jacoInfOutDegree 8 = 5 ∧ jacoInfOutDegree (8 - 1) < jacoInfOutDegree 8 ∧
      jacoInfOutDegree 8 < jacoInfOutDegree 9 ∧ jaconianSet 8 = {5}) := by
  change (jacoInfOutDegree 3 = 2 ∧ jacoInfOutDegree 2 < jacoInfOutDegree 3 ∧
      jacoInfOutDegree 3 < jacoInfOutDegree 4 ∧ jaconianSet 3 = {2}) ∧
    (jacoInfOutDegree 8 = 5 ∧ jacoInfOutDegree 7 < jacoInfOutDegree 8 ∧
      jacoInfOutDegree 8 < jacoInfOutDegree 9 ∧ jaconianSet 8 = {5})
  simp only [← fisherRow_ent3, ← fisherRow_ent4]; decide

/-! ### 5. Morrie's Theorem and Jaconian Predecessor-Successor Transitions -/

private lemma morrie_core_of_singleton {n k : ℕ+} (hn : 2 ≤ n) (huniq : jaconianSet n = {k}) :
    jacoInfInDegree k = jacoInfInDegree (k + 1) ∧
      primeJaconian (n + 1) = k ∧
      k + 1 ∈ jaconianSet (n + 1) ∧
      (k + 2 ∈ jaconianSet (n + 1) ↔ jacoInfInDegree (k + 2) = jacoInfInDegree (k + 1) + 1) := by
  obtain ⟨hrk, hrk1⟩ := (jaconianSet_eq_singleton_iff_reach_and_succ hn).mp huniq
  have hex_k : ∃ u : ℕ+, jacoReach u = (k : ℕ) := by
    by_contra hno; have := jacoReach_succ_of_not_exists_jacoReach hno; omega
  have hink := (jacoInfInDegree_succ_of_exists_jacoReach hex_k).symm
  have hk_prime := primeJaconian_of_jaconianSet_eq_singleton huniq
  have hprime_succ : primeJaconian (n + 1) = k := by
    rw [primeJaconian_add_one_eq_if_jaconianSet hn, hk_prime, ite_eq_left huniq]
  have hn1 : 2 ≤ n + 1 := le_trans hn (le_of_lt (PNat.lt_add_right n 1))
  have hout_k1 : jacoInfOutDegree (k + 1) = (n : ℕ) + 1 - (k : ℕ) := by
    rw [jacoReach_eq_add_outDegree, PNat.add_coe, PNat.one_coe] at hrk1
    have hlt : (k : ℕ) < (n : ℕ) := lt_of_jacoReach_eq hrk; omega
  have hk1_mem : k + 1 ∈ jaconianSet (n + 1) := by
    have hmem := mem_jaconianSet_primeJaconian_add_iff hn1
      (u := k + 1) (by rw [hprime_succ]; exact PNat.lt_add_right k 1)
      (by rw [hprime_succ]; exact add_one_le_add_two k)
    rw [hprime_succ, PNat.add_coe, PNat.one_coe] at hmem; exact hmem.mpr hout_k1
  have hk2_iff : k + 2 ∈ jaconianSet (n + 1) ↔
      jacoInfInDegree (k + 2) = jacoInfInDegree (k + 1) + 1 := by
    have hmem := mem_jaconianSet_primeJaconian_add_iff hn1
      (u := k + 2) (by rw [hprime_succ]; exact PNat.lt_add_right k 2) (by rw [hprime_succ])
    rw [hprime_succ, PNat.add_coe, PNat.one_coe, ← hout_k1] at hmem; rw [hmem]
    have hb1 := jacoInfOutDegree_add_jacoInfInDegree (k + 1)
    have hb2 := jacoInfOutDegree_add_jacoInfInDegree (k + 2)
    rw [PNat.add_coe, PNat.one_coe] at hb1
    change jacoInfOutDegree (k + 2) + jacoInfInDegree (k + 2) = (k : ℕ) + 2 at hb2; omega
  exact ⟨hink, hprime_succ, hk1_mem, hk2_iff⟩

private lemma jaconianSet_succ_of_pair {n m : ℕ+} (hn : 2 ≤ n)
    (hpair : jaconianSet n = {m, m + 1}) : jaconianSet (n + 1) = {m + 1} := by
  have hp := primeJaconian_of_jaconianSet_eq_pair hpair
  have hm1_mem : m + 1 ∈ jaconianSet n := by rw [hpair]; simp
  have hm2_not : m + 2 ∉ jaconianSet n := by
    rw [hpair, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_of_gt (PNat.lt_add_right m 2), pnat_ne_of_val_ne (by
      change (m : ℕ) + 2 ≠ (m : ℕ) + 1; omega)⟩
  have hout1 : jacoInfOutDegree (m + 1) = (n : ℕ) - (m : ℕ) := by
    have hm := mem_jaconianSet_primeJaconian_add_iff hn (u := m + 1)
      (by rw [hp]; exact PNat.lt_add_right m 1) (by rw [hp]; exact add_one_le_add_two m)
    rw [hp] at hm; exact hm.mp hm1_mem
  have hout2 : jacoInfOutDegree (m + 2) ≠ (n : ℕ) - (m : ℕ) := by
    have hm := mem_jaconianSet_primeJaconian_add_iff hn
      (u := m + 2) (by rw [hp]; exact PNat.lt_add_right m 2) (by rw [hp])
    rw [hp] at hm; exact hm.not.mp hm2_not
  have hlt : (m : ℕ) < (n : ℕ) := hp ▸ primeJaconian_lt_of_two_le hn
  have hr1 : jacoReach (m + 1) = (n : ℕ) + 1 := by
    rw [jacoReach_eq_add_outDegree, PNat.add_coe, PNat.one_coe, hout1]; omega
  have hr2_ne : jacoReach (m + 1 + 1) ≠ (n : ℕ) + 2 := by
    rw [add_one_add_one_eq_add_two, jacoReach_eq_add_outDegree, PNat.add_coe]
    intro heq; apply hout2
    change (m : ℕ) + 2 + jacoInfOutDegree (m + 2) = (n : ℕ) + 2 at heq; omega
  have hr2 : jacoReach (m + 1 + 1) = (n : ℕ) + 3 := by
    rcases jacoReach_succ_eq_or_eq_add_two (m + 1) with h1 | h2 <;> omega
  have hn1 : 2 ≤ n + 1 := le_trans hn (le_of_lt (PNat.lt_add_right n 1))
  exact (jaconianSet_eq_singleton_iff_reach_and_succ hn1).mpr ⟨hr1, hr2⟩

private lemma jaconianSet_succ_of_triple {n m : ℕ+} (hn : 2 ≤ n)
    (htri : jaconianSet n = {m, m + 1, m + 2}) : jaconianSet (n + 1) = {m + 1, m + 2} := by
  have hp := primeJaconian_of_jaconianSet_eq_triple htri
  have hm1_mem : m + 1 ∈ jaconianSet n := by rw [htri]; simp
  have hm2_mem : m + 2 ∈ jaconianSet n := by rw [htri]; simp
  have hout1 : jacoInfOutDegree (m + 1) = (n : ℕ) - (m : ℕ) := by
    have hm := mem_jaconianSet_primeJaconian_add_iff hn (u := m + 1)
      (by rw [hp]; exact PNat.lt_add_right m 1) (by rw [hp]; exact add_one_le_add_two m)
    rw [hp] at hm; exact hm.mp hm1_mem
  have hout2 : jacoInfOutDegree (m + 2) = (n : ℕ) - (m : ℕ) := by
    have hm := mem_jaconianSet_primeJaconian_add_iff hn
      (u := m + 2) (by rw [hp]; exact PNat.lt_add_right m 2) (by rw [hp])
    rw [hp] at hm; exact hm.mp hm2_mem
  have hlt : (m : ℕ) < (n : ℕ) := hp ▸ primeJaconian_lt_of_two_le hn
  have hr1 : jacoReach (m + 1) = (n : ℕ) + 1 := by
    rw [jacoReach_eq_add_outDegree, PNat.add_coe, PNat.one_coe, hout1]; omega
  have hr2 : jacoReach (m + 2) = (n : ℕ) + 2 := by
    rw [jacoReach_eq_add_outDegree, PNat.add_coe, hout2]
    change (m : ℕ) + 2 + ((n : ℕ) - (m : ℕ)) = (n : ℕ) + 2; omega
  have hn1 : 2 ≤ n + 1 := le_trans hn (le_of_lt (PNat.lt_add_right n 1))
  have hp1 : primeJaconian (n + 1) = m + 1 := primeJaconian_eq_of_jacoReach_eq hr1
  have hm2_in : m + 2 ∈ jaconianSet (n + 1) := by
    have hm := mem_jaconianSet_primeJaconian_add_iff hn1
      (u := m + 2) (by rw [hp1, ← add_one_add_one_eq_add_two]; exact PNat.lt_add_right _ 1)
      (by rw [hp1, ← add_one_add_one_eq_add_two]; exact add_one_le_add_two _)
    rw [hp1, PNat.add_coe, PNat.one_coe, PNat.add_coe, PNat.one_coe] at hm
    exact hm.mpr (by omega)
  have hm3_not : m + 1 + 2 ∉ jaconianSet (n + 1) := by
    intro hm3_in
    have hm := mem_jaconianSet_primeJaconian_add_iff hn1
      (u := m + 1 + 2) (by rw [hp1]; exact PNat.lt_add_right _ 2) (by rw [hp1])
    rw [hp1, PNat.add_coe, PNat.one_coe, PNat.add_coe, PNat.one_coe] at hm
    have hout3 := hm.mp hm3_in
    have hr3 : jacoReach (m + 1 + 2) = (n : ℕ) + 3 := by
      rw [jacoReach_eq_add_outDegree, PNat.add_coe, PNat.add_coe, PNat.one_coe, hout3]
      change (m : ℕ) + 1 + 2 + ((n : ℕ) + 1 - ((m : ℕ) + 1)) = (n : ℕ) + 3; omega
    exact not_exists_three_consecutive_jacoReach ((n : ℕ) + 1)
      ⟨⟨m + 1, hr1⟩, ⟨m + 2, hr2⟩, ⟨m + 1 + 2, hr3⟩⟩
  rcases jaconianSet_eq_singleton_or_pair_or_triple (n + 1) with hs1 | hs2 | hs3
  · rw [hp1] at hs1; rw [hs1, Finset.mem_singleton] at hm2_in
    exact (pnat_ne_of_val_ne (by change (m : ℕ) + 2 ≠ (m : ℕ) + 1; omega) hm2_in).elim
  · rwa [hp1, add_one_add_one_eq_add_two] at hs2
  · rw [hp1] at hs3; exact (hm3_not (by rw [hs3]; simp)).elim

/-- Unconditional converse (`⇐`) of Morrie's theorem, part (a): if `2 ≤ n`,
`jaconianSet n = {k}`, and `jaconianSet (n + 1) = {k, k + 1, k + 2}`, then
`d⁻(v_k) = d⁻(v_{k+1})` and `d⁻(v_{k+2}) = d⁻(v_{k+1}) + 1`. -/
theorem morrie_part_a_of_jaconianSet {n k : ℕ+} (hn : 2 ≤ n)
    (hn_set : jaconianSet n = {k}) (hn1_set : jaconianSet (n + 1) = {k, k + 1, k + 2}) :
    jacoInfInDegree k = jacoInfInDegree (k + 1) ∧
      jacoInfInDegree (k + 2) = jacoInfInDegree (k + 1) + 1 := by
  obtain ⟨hink, _, _, hk2_iff⟩ := morrie_core_of_singleton hn hn_set
  exact ⟨hink, hk2_iff.mp (by rw [hn1_set]; simp)⟩
/-- Unconditional converse (`⇐`) of Morrie's theorem, part (b): if `2 ≤ n`,
`jaconianSet n = {k}`, and `jaconianSet (n + 1) = {k, k + 1}`, then
`d⁻(v_k) = d⁻(v_{k+1}) = d⁻(v_{k+2})`. -/
theorem morrie_part_b_of_jaconianSet {n k : ℕ+} (hn : 2 ≤ n)
    (hn_set : jaconianSet n = {k}) (hn1_set : jaconianSet (n + 1) = {k, k + 1}) :
    jacoInfInDegree k = jacoInfInDegree (k + 1) ∧
      jacoInfInDegree (k + 1) = jacoInfInDegree (k + 2) := by
  obtain ⟨hink, _, _, hk2_iff⟩ := morrie_core_of_singleton hn hn_set
  have hnot : k + 2 ∉ jaconianSet (n + 1) := by
    rw [hn1_set, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_of_gt (PNat.lt_add_right k 2),
      pnat_ne_of_val_ne (by change (k : ℕ) + 2 ≠ (k : ℕ) + 1; omega)⟩
  have hne := hk2_iff.not.mp hnot
  rcases add_one_add_one_eq_add_two k ▸ jacoInfInDegree_succ_eq_or_eq_succ (k + 1) with h | h
  exacts [⟨hink, h.symm⟩, (hne h).elim]

/-- Counterexample on $J_6(1)$ (`k = 3`) refuting the unguarded forward direction of Morrie's
theorem, part (a): `primeJaconian 6 = 3`, `d⁻(v_3) = d⁻(v_4)`, and `d⁻(v_5) = d⁻(v_4) + 1`, yet
`jaconianSet 6 = {3, 4, 5} ≠ {3}` and `jaconianSet 7 = {4, 5} ≠ {3, 4, 5}`. -/
theorem not_morrie_part_a_forward_six :
    2 ≤ (6 : ℕ+) ∧ primeJaconian 6 = 3 ∧ jacoInfInDegree 3 = jacoInfInDegree 4 ∧
      jacoInfInDegree 5 = jacoInfInDegree 4 + 1 ∧
      ¬ (jaconianSet 6 = {3} ∧ jaconianSet 7 = {3, 4, 5}) := by
  have hset6 : jaconianSet 6 = {3, 4, 5} := by rw [← fisherRow_ent4]; decide
  refine ⟨by decide, primeJaconian_of_jaconianSet_eq_triple (k := 3) hset6, ?_, ?_, ?_⟩ <;>
    simp only [← fisherRow_ent2, ← fisherRow_ent4] <;> decide
/-- Counterexample on $J_4(1)$ (`k = 2`) refuting the unguarded forward direction of Morrie's
theorem, part (b): `primeJaconian 4 = 2` and `d⁻(v_2) = d⁻(v_3) = d⁻(v_4)`, yet
`jaconianSet 4 = {2, 3} ≠ {2}` and `jaconianSet 5 = {3} ≠ {2, 3}`. -/
theorem not_morrie_part_b_forward_four :
    2 ≤ (4 : ℕ+) ∧ primeJaconian 4 = 2 ∧ jacoInfInDegree 2 = jacoInfInDegree 3 ∧
      jacoInfInDegree 3 = jacoInfInDegree 4 ∧
      ¬ (jaconianSet 4 = {2} ∧ jaconianSet 5 = {2, 3}) := by
  have hset4 : jaconianSet 4 = {2, 3} := by rw [← fisherRow_ent4]; decide
  refine ⟨by decide, primeJaconian_of_jaconianSet_eq_pair (k := 2) hset4, ?_, ?_, ?_⟩ <;>
    simp only [← fisherRow_ent2, ← fisherRow_ent4] <;> decide

/-- Sharp repaired biconditional for Morrie's theorem, part (a), under the uniqueness hypothesis
`jaconianSet n = {k}` assumed in the source proof (`2 ≤ n`). -/
theorem morrie_part_a_iff_of_jaconianSet_eq_singleton {n k : ℕ+} (hn : 2 ≤ n)
    (huniq : jaconianSet n = {k}) :
    (jacoInfInDegree k = jacoInfInDegree (k + 1) ∧
      jacoInfInDegree (k + 2) = jacoInfInDegree (k + 1) + 1) ↔
      jaconianSet (n + 1) = {k, k + 1, k + 2} := by
  obtain ⟨_, hprime_succ, hk1_mem, hk2_iff⟩ := morrie_core_of_singleton hn huniq
  refine ⟨fun ⟨_, hin2⟩ ↦ ?_, morrie_part_a_of_jaconianSet hn huniq⟩
  have hk2_mem : k + 2 ∈ jaconianSet (n + 1) := hk2_iff.mpr hin2
  rcases jaconianSet_eq_singleton_or_pair_or_triple (n + 1) with h1 | h2 | h3
  · rw [hprime_succ] at h1; rw [h1, Finset.mem_singleton] at hk1_mem
    exact (ne_of_gt (PNat.lt_add_right k 1) hk1_mem).elim
  · rw [hprime_succ] at h2; rw [h2, Finset.mem_insert, Finset.mem_singleton] at hk2_mem
    rcases hk2_mem with heq | heq
    exacts [(ne_of_gt (PNat.lt_add_right k 2) heq).elim,
      (pnat_ne_of_val_ne (by change (k : ℕ) + 2 ≠ (k : ℕ) + 1; omega) heq).elim]
  · rwa [hprime_succ] at h3
/-- Sharp repaired biconditional for Morrie's theorem, part (b), under the uniqueness hypothesis
`jaconianSet n = {k}` assumed in the source proof (`2 ≤ n`). -/
theorem morrie_part_b_iff_of_jaconianSet_eq_singleton {n k : ℕ+} (hn : 2 ≤ n)
    (huniq : jaconianSet n = {k}) :
    (jacoInfInDegree k = jacoInfInDegree (k + 1) ∧
      jacoInfInDegree (k + 1) = jacoInfInDegree (k + 2)) ↔
      jaconianSet (n + 1) = {k, k + 1} := by
  obtain ⟨_, hprime_succ, hk1_mem, hk2_iff⟩ := morrie_core_of_singleton hn huniq
  refine ⟨fun ⟨_, hin2⟩ ↦ ?_, morrie_part_b_of_jaconianSet hn huniq⟩
  have hk2_not : k + 2 ∉ jaconianSet (n + 1) := hk2_iff.not.mpr (by omega)
  rcases jaconianSet_eq_singleton_or_pair_or_triple (n + 1) with h1 | h2 | h3
  · rw [hprime_succ] at h1; rw [h1, Finset.mem_singleton] at hk1_mem
    exact (ne_of_gt (PNat.lt_add_right k 1) hk1_mem).elim
  · rwa [hprime_succ] at h2
  · rw [hprime_succ] at h3; exact (hk2_not (by rw [h3]; simp)).elim

/-- Unconditional full biconditional for Morrie's theorem, part (a), under `primeJaconian n = k`
(`2 ≤ n`) by conjoining `jacoReach k = n`. -/
theorem morrie_part_a_iff {n k : ℕ+} (hn : 2 ≤ n) (hk : primeJaconian n = k) :
    (jacoReach k = (n : ℕ) ∧ jacoInfInDegree k = jacoInfInDegree (k + 1) ∧
      jacoInfInDegree (k + 2) = jacoInfInDegree (k + 1) + 1) ↔
      (jaconianSet n = {k} ∧ jaconianSet (n + 1) = {k, k + 1, k + 2}) := by
  refine ⟨fun ⟨hrk, hink, hin2⟩ ↦ ?_, fun ⟨huniq, hn1_set⟩ ↦ ?_⟩
  · have hex := (jacoInfInDegree_succ_eq_self_iff_exists_jacoReach k).mp hink.symm
    have hgt : (n : ℕ) + 1 < jacoReach (primeJaconian n + 1) := by
      rw [hk, jacoReach_succ_of_exists_jacoReach hex, hrk]; omega
    have huniq : jaconianSet n = {k} :=
      hk ▸ (jaconianSet_eq_singleton_primeJaconian_iff hn).mpr hgt
    exact ⟨huniq, (morrie_part_a_iff_of_jaconianSet_eq_singleton hn huniq).mp ⟨hink, hin2⟩⟩
  · obtain ⟨h1, h2⟩ := morrie_part_a_of_jaconianSet hn huniq hn1_set
    exact ⟨((jaconianSet_eq_singleton_iff_reach_and_succ hn).mp huniq).1, h1, h2⟩
/-- Unconditional full biconditional for Morrie's theorem, part (b), under `primeJaconian n = k`
(`2 ≤ n`) by conjoining `jacoReach k = n`. -/
theorem morrie_part_b_iff {n k : ℕ+} (hn : 2 ≤ n) (hk : primeJaconian n = k) :
    (jacoReach k = (n : ℕ) ∧ jacoInfInDegree k = jacoInfInDegree (k + 1) ∧
      jacoInfInDegree (k + 1) = jacoInfInDegree (k + 2)) ↔
      (jaconianSet n = {k} ∧ jaconianSet (n + 1) = {k, k + 1}) := by
  refine ⟨fun ⟨hrk, hink, hin2⟩ ↦ ?_, fun ⟨huniq, hn1_set⟩ ↦ ?_⟩
  · have hex := (jacoInfInDegree_succ_eq_self_iff_exists_jacoReach k).mp hink.symm
    have hgt : (n : ℕ) + 1 < jacoReach (primeJaconian n + 1) := by
      rw [hk, jacoReach_succ_of_exists_jacoReach hex, hrk]; omega
    have huniq : jaconianSet n = {k} :=
      hk ▸ (jaconianSet_eq_singleton_primeJaconian_iff hn).mpr hgt
    exact ⟨huniq, (morrie_part_b_iff_of_jaconianSet_eq_singleton hn huniq).mp ⟨hink, hin2⟩⟩
  · obtain ⟨h1, h2⟩ := morrie_part_b_of_jaconianSet hn huniq hn1_set
    exact ⟨((jaconianSet_eq_singleton_iff_reach_and_succ hn).mp huniq).1, h1, h2⟩
/-- Non-vacuity witnesses on genuine Jaco graphs for both branches of Morrie's theorem:
`(n, k) = (5, 3)` for part (a) and `(n, k) = (3, 2)` for part (b). -/
theorem morrie_witnesses :
    (jaconianSet 5 = {3} ∧ jaconianSet 6 = {3, 4, 5} ∧
      jacoInfInDegree 3 = jacoInfInDegree 4 ∧ jacoInfInDegree 5 = jacoInfInDegree 4 + 1) ∧
    (jaconianSet 3 = {2} ∧ jaconianSet 4 = {2, 3} ∧
      jacoInfInDegree 2 = jacoInfInDegree 3 ∧ jacoInfInDegree 3 = jacoInfInDegree 4) := by
  simp only [← fisherRow_ent4, ← fisherRow_ent2]; decide

/-- Forward direction of the Jaconian transition corollary: for `2 ≤ i`, if
`jaconianSet (i - 1) = {k}`, then `jaconianSet i` is `{k, k + 1}` or `{k, k + 1, k + 2}`. -/
theorem jaconianSet_eq_pair_or_triple_of_sub_one_eq_singleton {i k : ℕ+} (hi : 2 ≤ i)
    (huniq : jaconianSet (i - 1) = {k}) :
    jaconianSet i = {k, k + 1} ∨ jaconianSet i = {k, k + 1, k + 2} := by
  by_cases hi2 : i = 2
  · subst hi2; change jaconianSet 1 = {k} at huniq
    rw [jaconianSet_one, Finset.singleton_inj] at huniq; subst huniq
    left; rw [← fisherRow_ent4]; decide
  · have hi1_two := two_le_sub_one_of_three_le (three_le_of_two_le_ne hi hi2)
    have hsub := sub_one_add_one_of_two_le hi
    obtain ⟨_, hprime_succ, hk1_mem, _⟩ := morrie_core_of_singleton hi1_two huniq
    rw [hsub] at hprime_succ hk1_mem
    rcases jaconianSet_eq_singleton_or_pair_or_triple i with h1 | h2 | h3
    · rw [hprime_succ] at h1; rw [h1, Finset.mem_singleton] at hk1_mem
      exact (ne_of_gt (PNat.lt_add_right k 1) hk1_mem).elim
    · rw [hprime_succ] at h2; exact .inl h2
    · rw [hprime_succ] at h3; exact .inr h3

private lemma card_triple_pnat (k : ℕ+) : ({k, k + 1, k + 2} : Finset ℕ+).card = 3 := by
  have hne : k ≠ k + 1 ∧ k ≠ k + 2 ∧ k + 1 ≠ k + 2 :=
    ⟨ne_of_lt (PNat.lt_add_right k 1), ne_of_lt (PNat.lt_add_right k 2),
      pnat_ne_of_val_ne (by change (k : ℕ) + 1 ≠ (k : ℕ) + 2; omega)⟩
  rw [Finset.card_insert_of_notMem (by simp [hne.1, hne.2.1]),
    Finset.card_insert_of_notMem (by simp [hne.2.2]), Finset.card_singleton]
private lemma card_pair_pnat (k : ℕ+) : ({k, k + 1} : Finset ℕ+).card = 2 := by
  rw [Finset.card_insert_of_notMem (by simp [ne_of_lt (PNat.lt_add_right k 1)]),
    Finset.card_singleton]

/-- Unconditional size-3 converse: for `2 ≤ i`, if `jaconianSet i = {k, k + 1, k + 2}`, then
`jaconianSet (i - 1) = {k}`. -/
theorem jaconianSet_sub_one_eq_singleton_of_eq_triple {i k : ℕ+} (hi : 2 ≤ i)
    (htri : jaconianSet i = {k, k + 1, k + 2}) : jaconianSet (i - 1) = {k} := by
  have hi_ne2 : i ≠ 2 := by
    intro rfl; have hcard : (jaconianSet 2).card = 2 := by rw [← fisherRow_ent4]; decide
    rw [htri, card_triple_pnat] at hcard; omega
  have hi1_two := two_le_sub_one_of_three_le (three_le_of_two_le_ne hi hi_ne2)
  have hsub := sub_one_add_one_of_two_le hi
  have hprime_i := primeJaconian_of_jaconianSet_eq_triple htri
  rcases jaconianSet_eq_singleton_or_pair_or_triple (i - 1) with hs1 | hs2 | hs3
  · obtain ⟨_, hp, _, _⟩ := morrie_core_of_singleton hi1_two hs1
    rw [hsub, hprime_i] at hp; rwa [← hp] at hs1
  · have hsucc := jaconianSet_succ_of_pair hi1_two hs2; rw [hsub] at hsucc
    have hc := congrArg Finset.card (hsucc.symm.trans htri)
    rw [Finset.card_singleton, card_triple_pnat] at hc; omega
  · have hsucc := jaconianSet_succ_of_triple hi1_two hs3
    rw [hsub, ← add_one_add_one_eq_add_two] at hsucc
    have hc := congrArg Finset.card (hsucc.symm.trans htri)
    rw [card_pair_pnat, card_triple_pnat] at hc; omega
/-- Counterexample on $J_7(1)$ (`i = 7, k = 4`) refuting the unguarded size-2 converse:
`jaconianSet 7 = {4, 5}`, yet `jaconianSet (7 - 1) = {3, 4, 5} ≠ {4}`. -/
theorem not_jaconianSet_sub_one_eq_singleton_of_pair_seven :
    2 ≤ (7 : ℕ+) ∧ (jaconianSet 7 = {4, 5} ∨ jaconianSet 7 = {4, 5, 6}) ∧
      jaconianSet (7 - 1) ≠ {4} := by
  refine ⟨by decide, .inl (by rw [← fisherRow_ent4]; decide), ?_⟩
  change jaconianSet 6 ≠ {4}; rw [← fisherRow_ent4]; decide

/-- Sharp repaired biconditional for `jaconianSet (i - 1) = {k}` (`2 ≤ i`), disambiguating the
size-2 successor branch via `primeJaconian (i - 1) = k`. -/
theorem jaconianSet_sub_one_eq_singleton_iff {i k : ℕ+} (hi : 2 ≤ i) :
    jaconianSet (i - 1) = {k} ↔ primeJaconian (i - 1) = k ∧
      (jaconianSet i = {k, k + 1} ∨ jaconianSet i = {k, k + 1, k + 2}) := by
  refine ⟨fun h ↦ ⟨primeJaconian_of_jaconianSet_eq_singleton h,
    jaconianSet_eq_pair_or_triple_of_sub_one_eq_singleton hi h⟩, ?_⟩
  rintro ⟨hprime_prev, hpair | htri⟩
  · by_cases hi2 : i = 2
    · subst hi2; change primeJaconian 1 = k at hprime_prev
      rw [primeJaconian_one] at hprime_prev; subst hprime_prev; exact jaconianSet_one
    · have hi1_two := two_le_sub_one_of_three_le (three_le_of_two_le_ne hi hi2)
      have hif := primeJaconian_add_one_eq_if_jaconianSet hi1_two
      rw [sub_one_add_one_of_two_le hi, primeJaconian_of_jaconianSet_eq_pair hpair,
        hprime_prev] at hif
      by_contra hnot; rw [ite_eq_right hnot] at hif
      exact ne_of_lt (PNat.lt_add_right k 1) hif
  · exact jaconianSet_sub_one_eq_singleton_of_eq_triple hi htri

/-- Exact predecessor characterization of `jaconianSet i = {k, k + 1}` for `2 ≤ i`. -/
theorem jaconianSet_eq_pair_iff_sub_one {i k : ℕ+} (hi : 2 ≤ i) :
    jaconianSet i = {k, k + 1} ↔
      (jaconianSet (i - 1) = {k} ∧ jacoInfInDegree (k + 1) = jacoInfInDegree (k + 2)) ∨
        (2 ≤ k ∧ jaconianSet (i - 1) = {k - 1, k, k + 1}) := by
  by_cases hi2 : i = 2
  · subst hi2; change jaconianSet 2 = {k, k + 1} ↔
      (jaconianSet 1 = {k} ∧ jacoInfInDegree (k + 1) = jacoInfInDegree (k + 2)) ∨
        (2 ≤ k ∧ jaconianSet 1 = {k - 1, k, k + 1})
    have hset2 : jaconianSet 2 = {1, 2} := by rw [← fisherRow_ent4]; decide
    refine ⟨fun h ↦ ?_, ?_⟩
    · have hp := primeJaconian_of_jaconianSet_eq_pair h; rw [primeJaconian_two] at hp; subst hp
      exact .inl ⟨jaconianSet_one, by
        change jacoInfInDegree 2 = jacoInfInDegree 3
        rw [jacoInfInDegree_two, jacoInfInDegree_three]⟩
    · rintro (⟨h1, _⟩ | ⟨_, h3⟩)
      · rw [jaconianSet_one, Finset.singleton_inj] at h1; subst h1; exact hset2
      · exfalso; have hmem : k + 1 ∈ jaconianSet 1 := by rw [h3]; simp
        rw [jaconianSet_one, Finset.mem_singleton] at hmem
        have : (k : ℕ) + 1 = 1 := congrArg PNat.val hmem; have : 1 ≤ (k : ℕ) := k.2; omega
  · have hi1_two := two_le_sub_one_of_three_le (three_le_of_two_le_ne hi hi2)
    have hsub := sub_one_add_one_of_two_le hi
    refine ⟨fun hpair ↦ ?_, ?_⟩
    · have hp_i := primeJaconian_of_jaconianSet_eq_pair hpair
      rcases jaconianSet_eq_singleton_or_pair_or_triple (i - 1) with hs1 | hs2 | hs3
      · obtain ⟨_, hp_succ, _, _⟩ := morrie_core_of_singleton hi1_two hs1
        rw [hsub, hp_i] at hp_succ; rw [← hp_succ] at hs1
        exact .inl ⟨hs1, (morrie_part_b_of_jaconianSet hi1_two hs1 (hsub.symm ▸ hpair)).2⟩
      · have hsucc := jaconianSet_succ_of_pair hi1_two hs2; rw [hsub] at hsucc
        have hc := congrArg Finset.card (hsucc.symm.trans hpair)
        rw [Finset.card_singleton, card_pair_pnat] at hc; omega
      · have hsucc := jaconianSet_succ_of_triple hi1_two hs3
        rw [hsub, ← add_one_add_one_eq_add_two] at hsucc
        have hm1_eq : primeJaconian (i - 1) + 1 = k :=
          (primeJaconian_of_jaconianSet_eq_pair hsucc).symm.trans hp_i
        have hk2 : 2 ≤ k := by
          rw [← hm1_eq]; change 2 ≤ (primeJaconian (i - 1) : ℕ) + 1
          have hp : 1 ≤ (primeJaconian (i - 1) : ℕ) := (primeJaconian (i - 1)).2; omega
        have hm_eq : primeJaconian (i - 1) = k - 1 := PNat.eq (by
          rw [coe_sub_one_of_two_le hk2, ← hm1_eq, PNat.add_coe, PNat.one_coe]; omega)
        rw [hm_eq, sub_one_add_one_of_two_le hk2, sub_one_add_two_of_two_le hk2] at hs3
        exact .inr ⟨hk2, hs3⟩
    · rintro (⟨huniq, hin⟩ | ⟨hk2, htri⟩)
      · obtain ⟨hink, _, _, _⟩ := morrie_core_of_singleton hi1_two huniq
        have hb := (morrie_part_b_iff_of_jaconianSet_eq_singleton hi1_two huniq).mp ⟨hink, hin⟩
        rwa [hsub] at hb
      · have htri' : jaconianSet (i - 1) = {k - 1, k - 1 + 1, k - 1 + 2} := by
          rwa [sub_one_add_one_of_two_le hk2, sub_one_add_two_of_two_le hk2]
        have hsucc := jaconianSet_succ_of_triple hi1_two htri'
        rwa [hsub, sub_one_add_one_of_two_le hk2, sub_one_add_two_of_two_le hk2] at hsucc
/-- Predecessor disjunction for size-2 Jaconian sets: if `2 ≤ i` and `jaconianSet i = {k, k + 1}`,
then `jaconianSet (i - 1) = {k}` or `2 ≤ k ∧ jaconianSet (i - 1) = {k - 1, k, k + 1}`. -/
theorem jaconianSet_sub_one_of_eq_pair {i k : ℕ+} (hi : 2 ≤ i)
    (hpair : jaconianSet i = {k, k + 1}) :
    jaconianSet (i - 1) = {k} ∨ (2 ≤ k ∧ jaconianSet (i - 1) = {k - 1, k, k + 1}) := by
  rcases (jaconianSet_eq_pair_iff_sub_one hi).mp hpair with ⟨h, _⟩ | h; exacts [.inl h, .inr h]

/-! ### 6. Triple Equal In-Degrees, Repeated Out-Degrees, and Iterated Maximum Degree -/

/-- If `2 ≤ k`, `l = 2k - d⁻(v_k)`, and `d⁻(v_{k-1}) = d⁻(v_k) = d⁻(v_{k+1})`, then `k` is the
unique Jaconian vertex of $J_l(1)$. -/
theorem jaconianSet_eq_singleton_of_inDegree_eq_three {k l : ℕ+} (hk : 2 ≤ k)
    (hl : (l : ℕ) = 2 * (k : ℕ) - jacoInfInDegree k)
    (h1 : jacoInfInDegree (k - 1) = jacoInfInDegree k)
    (h2 : jacoInfInDegree k = jacoInfInDegree (k + 1)) : jaconianSet l = {k} := by
  have hlt_in : jacoInfInDegree k < (k : ℕ) := jacoInfInDegree_lt_val k
  have hk_le_l : k ≤ l := by change (k : ℕ) ≤ (l : ℕ); omega
  have hdeg_k : jacoDegree l k = (k : ℕ) := by
    rw [jacoDegree_eq_min hk_le_l, jacoInfOutDegree_eq_sub, hl]; omega
  have hdeg_km1 : jacoDegree l (k - 1) = (k : ℕ) - 1 := by
    have hkm1_le : k - 1 ≤ l := le_trans (PNat.sub_le k 1) hk_le_l
    rw [jacoDegree_eq_min hkm1_le, jacoInfOutDegree_eq_sub, h1, coe_sub_one_of_two_le hk, hl]
    have hk' : 2 ≤ (k : ℕ) := hk; omega
  have hout_kp1 : jacoInfOutDegree (k + 1) = (k : ℕ) + 1 - jacoInfInDegree k := by
    rw [jacoInfOutDegree_eq_sub, ← h2, PNat.add_coe, PNat.one_coe]
  have hdeg_lt_of_ne : ∀ u : ℕ+, u ≤ l → u ≠ k → jacoDegree l u < (k : ℕ) := by
    intro u hul hne; rcases lt_or_gt_of_ne hne with hult | hugt
    · have hule : u ≤ k - 1 := by
        change (u : ℕ) ≤ ((k - 1 : ℕ+) : ℕ)
        rw [coe_sub_one_of_two_le hk]; have : (u : ℕ) < (k : ℕ) := hult; omega
      rcases eq_or_lt_of_le hule with rfl | hlt_km1
      · rw [hdeg_km1]; have : 2 ≤ (k : ℕ) := hk; omega
      · have hle_val := jacoDegree_le_val hul
        have hlt' : (u : ℕ) < ((k - 1 : ℕ+) : ℕ) := hlt_km1
        rw [coe_sub_one_of_two_le hk] at hlt'; omega
    · have hout_ge := jacoInfOutDegree_mono (PNat.add_one_le_iff.mpr hugt)
      rw [jacoDegree_eq_min hul]; exact lt_of_le_of_lt (min_le_right _ _) (by omega)
  have hmax : jacoMaxDegree l = (k : ℕ) := by
    refine le_antisymm (jacoMaxDegree_le_iff.mpr fun u hul ↦ ?_)
      (hdeg_k ▸ jacoDegree_le_jacoMaxDegree hk_le_l)
    rcases eq_or_ne u k with rfl | hne; exacts [hdeg_k.le, le_of_lt (hdeg_lt_of_ne u hul hne)]
  ext u; rw [mem_jaconianSet_iff, Finset.mem_singleton, hmax]
  refine ⟨fun ⟨hul, hdu⟩ ↦ ?_, ?_⟩
  · by_contra hne; exact ne_of_lt (hdeg_lt_of_ne u hul hne) hdu
  · rintro rfl; exact ⟨hk_le_l, hdeg_k⟩
/-- Non-vacuity witness at `k = 3, l = 5` for `jaconianSet_eq_singleton_of_inDegree_eq_three`. -/
theorem inDegree_eq_three_witness_three_five :
    2 ≤ (3 : ℕ+) ∧ (5 : ℕ) = 2 * 3 - jacoInfInDegree 3 ∧
      jacoInfInDegree (3 - 1) = jacoInfInDegree 3 ∧
      jacoInfInDegree 3 = jacoInfInDegree (3 + 1) ∧ jaconianSet 5 = {3} := by
  change 2 ≤ (3 : ℕ+) ∧ (5 : ℕ) = 2 * 3 - jacoInfInDegree 3 ∧
    jacoInfInDegree 2 = jacoInfInDegree 3 ∧
    jacoInfInDegree 3 = jacoInfInDegree 4 ∧ jaconianSet 5 = {3}
  simp only [← fisherRow_ent2, ← fisherRow_ent4]; decide

/-- Boundary counterexample at `k = 2, l = 2` showing that `jaconianSet (k - 1) = {l - 1}` does not
imply `d⁺(v_k) = d⁺(v_{k+1}) = l` without `3 ≤ k`: `jaconianSet (2 - 1) = {2 - 1}`, yet
`d⁺(v_2) = 1 ≠ 2`. -/
theorem not_outDegree_eq_of_jaconianSet_sub_one_two :
    jaconianSet ((2 : ℕ+) - 1) = {(2 : ℕ+) - 1} ∧
      ¬ (jacoInfOutDegree 2 = 2 ∧ jacoInfOutDegree (2 + 1) = 2) := by
  change jaconianSet 1 = {1} ∧ ¬ (jacoInfOutDegree 2 = 2 ∧ jacoInfOutDegree 3 = 2)
  rw [jaconianSet_one, jacoInfOutDegree_two, jacoInfOutDegree_three]; decide
/-- Sharp repaired biconditional for repeated out-degrees (`3 ≤ k`, `2 ≤ l`):
`jaconianSet (k - 1) = {l - 1}` holds if and only if `d⁺(v_k) = l` and `d⁺(v_{k+1}) = l`. -/
theorem jaconianSet_sub_one_eq_singleton_iff_outDegree_eq {k l : ℕ+} (hk : 3 ≤ k) (hl : 2 ≤ l) :
    jaconianSet (k - 1) = {l - 1} ↔
      jacoInfOutDegree k = (l : ℕ) ∧ jacoInfOutDegree (k + 1) = (l : ℕ) := by
  have hk2 : 2 ≤ k := le_trans (by decide : (2 : ℕ+) ≤ 3) hk
  have hk1_two := two_le_sub_one_of_three_le hk
  have hsub_k := sub_one_add_one_of_two_le hk2
  have hl2' : 2 ≤ (l : ℕ) := hl
  refine ⟨fun huniq ↦ ?_, fun ⟨hout_k, hout_k1⟩ ↦ ?_⟩
  · have hp_prev := primeJaconian_of_jaconianSet_eq_singleton huniq
    have hmax_prev : jacoMaxDegree (k - 1) = (l : ℕ) - 1 := by
      rw [← primeJaconian_eq_jacoMaxDegree hk1_two, hp_prev, coe_sub_one_of_two_le hl]
    have hp_k : primeJaconian k = l - 1 := by
      rw [← hsub_k, primeJaconian_add_one_eq_if_jaconianSet hk1_two, hp_prev, ite_eq_left huniq]
    have hmax_k : jacoMaxDegree k = (l : ℕ) - 1 := by
      rw [← primeJaconian_eq_jacoMaxDegree hk2, hp_k, coe_sub_one_of_two_le hl]
    refine ⟨?_, by rw [jacoInfOutDegree_succ_eq_jacoMaxDegree_add_one, hmax_k]; omega⟩
    conv_lhs => rw [← hsub_k]
    rw [jacoInfOutDegree_succ_eq_jacoMaxDegree_add_one, hmax_prev]; omega
  · have hmax_prev : jacoMaxDegree (k - 1) = (l : ℕ) - 1 := by
      rw [jacoMaxDegree_eq_outDegree_succ_sub_one, hsub_k, hout_k]
    have hmax_k : jacoMaxDegree k = (l : ℕ) - 1 := by
      rw [jacoMaxDegree_eq_outDegree_succ_sub_one, hout_k1]
    have hp_prev : primeJaconian (k - 1) = l - 1 := PNat.eq (by
      rw [primeJaconian_eq_jacoMaxDegree hk1_two, hmax_prev, coe_sub_one_of_two_le hl])
    have hp_k : primeJaconian k = l - 1 := PNat.eq (by
      rw [primeJaconian_eq_jacoMaxDegree hk2, hmax_k, coe_sub_one_of_two_le hl])
    have hif := primeJaconian_add_one_eq_if_jaconianSet hk1_two
    rw [hsub_k, hp_k, hp_prev] at hif
    by_contra hnot; rw [ite_eq_right hnot] at hif; exact ne_of_lt (PNat.lt_add_right (l - 1) 1) hif
/-- Non-vacuity witness at `k = 4, l = 3` for `jaconianSet_sub_one_eq_singleton_iff_outDegree_eq`.
-/
theorem outDegree_eq_witness_four_three :
    3 ≤ (4 : ℕ+) ∧ 2 ≤ (3 : ℕ+) ∧ jaconianSet ((4 : ℕ+) - 1) = {(3 : ℕ+) - 1} ∧
      jacoInfOutDegree 4 = 3 ∧ jacoInfOutDegree (4 + 1) = 3 := by
  change 3 ≤ (4 : ℕ+) ∧ 2 ≤ (3 : ℕ+) ∧ jaconianSet 3 = {2} ∧
    jacoInfOutDegree 4 = 3 ∧ jacoInfOutDegree 5 = 3
  simp only [← fisherRow_ent4, ← fisherRow_ent3]; decide

/-- Iterated maximum-degree dichotomy: for `m = n + Δ(J_n(1))`, `Δ(J_m(1))` equals either `n` or
`n - 1`. -/
theorem jacoMaxDegree_add_jacoMaxDegree_eq_or_sub_one {n m : ℕ+}
    (hm : (m : ℕ) = (n : ℕ) + jacoMaxDegree n) :
    jacoMaxDegree m = (n : ℕ) ∨ jacoMaxDegree m = (n : ℕ) - 1 := by
  by_cases hn1 : n = 1
  · subst hn1; rw [jacoMaxDegree_one] at hm
    obtain rfl : m = 1 := PNat.eq hm; exact .inr jacoMaxDegree_one
  · have hn2 : 2 ≤ n := PNat.add_one_le_iff.mpr (lt_of_le_of_ne n.2 (Ne.symm hn1))
    have hpos_max := jacoMaxDegree_pos_of_two_le hn2
    have hm2 : 2 ≤ m := by change 2 ≤ (m : ℕ); have : 2 ≤ (n : ℕ) := hn2; omega
    have hsub_n := sub_one_add_one_of_two_le hn2
    have hout_n : jacoInfOutDegree n = jacoMaxDegree (n - 1) + 1 := by
      conv_lhs => rw [← hsub_n]; exact jacoInfOutDegree_succ_eq_jacoMaxDegree_add_one (n - 1)
    have hstep_max := jacoMaxDegree_add_one_eq_or_eq_succ (n - 1); rw [hsub_n] at hstep_max
    rcases hstep_max with hrep | hinc
    · right; have hout_eq : jacoInfOutDegree n = jacoMaxDegree n + 1 := by omega
      have hr_n : jacoReach n = (m : ℕ) + 1 := by
        rw [jacoReach_eq_add_outDegree, hout_eq, hm]; omega
      have hr_nm1 : jacoReach (n - 1) ≤ (m : ℕ) := by
        have hmono := jacoInfOutDegree_mono (PNat.sub_le n 1)
        rw [jacoReach_eq_add_outDegree, coe_sub_one_of_two_le hn2]; have : 2 ≤ (n : ℕ) := hn2; omega
      have hle_p := (jacoReach_le_iff_le_primeJaconian hm2).mp hr_nm1
      have hlt_p : primeJaconian m < n := not_le.mp fun hge ↦ by
        have := (jacoReach_le_iff_le_primeJaconian hm2).mpr hge; omega
      have hp_eq : primeJaconian m = n - 1 :=
        le_antisymm (PNat.lt_add_one_iff.mp (hsub_n.symm ▸ hlt_p)) hle_p
      rw [← primeJaconian_eq_jacoMaxDegree hm2, hp_eq, coe_sub_one_of_two_le hn2]
    · left; have hout_eq : jacoInfOutDegree n = jacoMaxDegree n := by omega
      have hr_n : jacoReach n = (m : ℕ) := by rw [jacoReach_eq_add_outDegree, hout_eq, hm]
      rw [← primeJaconian_eq_jacoMaxDegree hm2, primeJaconian_eq_of_jacoReach_eq hr_n]
/-- Case 1 refinement of `jacoMaxDegree_add_jacoMaxDegree_eq_or_sub_one`: whenever `2 ≤ n`,
`(jaconianSet n).card = 1`, and `m = n + Δ(J_n(1))`, we have `Δ(J_m(1)) = n`. -/
theorem jacoMaxDegree_add_jacoMaxDegree_eq_of_card_jaconianSet_eq_one {n m : ℕ+} (hn : 2 ≤ n)
    (hcard : (jaconianSet n).card = 1) (hm : (m : ℕ) = (n : ℕ) + jacoMaxDegree n) :
    jacoMaxDegree m = (n : ℕ) := by
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard
  have hrk := ((jaconianSet_eq_singleton_iff_reach_and_succ hn).mp hk).1
  have hout_n : jacoInfOutDegree n = jacoMaxDegree n := by
    rw [jacoInfOutDegree_of_jacoReach_eq hrk,
      ← primeJaconian_of_jaconianSet_eq_singleton hk, primeJaconian_eq_jacoMaxDegree hn]
  have hr_n : jacoReach n = (m : ℕ) := by rw [jacoReach_eq_add_outDegree, hout_n, hm]
  have hpos_max := jacoMaxDegree_pos_of_two_le hn
  have hm2 : 2 ≤ m := by change 2 ≤ (m : ℕ); have : 2 ≤ (n : ℕ) := hn; omega
  rw [← primeJaconian_eq_jacoMaxDegree hm2, primeJaconian_eq_of_jacoReach_eq hr_n]
/-- Concrete witnesses attaining both outcomes of `jacoMaxDegree_add_jacoMaxDegree_eq_or_sub_one`:
`(n, m) = (3, 5)` attains `Δ(J_5(1)) = 3 = n` and `(n, m) = (6, 9)` attains
`Δ(J_9(1)) = 5 = n - 1`. -/
theorem jacoMaxDegree_add_jacoMaxDegree_witnesses :
    ((5 : ℕ) = 3 + jacoMaxDegree 3 ∧ (jaconianSet 3).card = 1 ∧ jacoMaxDegree 5 = 3) ∧
    ((9 : ℕ) = 6 + jacoMaxDegree 6 ∧ jacoMaxDegree 9 = 6 - 1) := by
  simp only [← fisherRow_ent5, ← fisherRow_ent4]; decide

end Papers.arxiv_1404_0484
