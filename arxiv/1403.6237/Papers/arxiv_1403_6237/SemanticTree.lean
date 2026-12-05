module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi-Minh-Tam Nguyen, Viet-Trung Vu,
   The-Vinh Doan, Duc-Khanh Tran, "Resolution in Linguistic First Order Logic based on Linear
   Symmetrical Hedge Algebra", arXiv:1403.6237, https://arxiv.org/abs/1403.6237. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_1403_6237.Herbrand

import Mathlib.Basic.Denumerable
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Cases

/-!
# Semantic Trees, Inference Nodes, and Herbrand's Theorem

This module formalizes semantic trees, failure and inference nodes, König's infinity lemma, and
Herbrand's Theorem (`lemma:inferencenode`, `theo:HerbrandI`, `main.tex:346-435`) from Section 3.2
of Nguyen, Vu, Doan, and Tran, *Resolution in Linguistic First Order Logic based on Linear
Symmetrical Hedge Algebra* (`arXiv:1403.6237`).

## Main definitions

- `SemanticTree`: complete binary semantic tree enumerating the Herbrand base `A(S)`
  (`main.tex:346-351`).
- `SemanticTree.FalsifiesAt`, `SemanticTree.IsFailedNode`, `SemanticTree.IsFailureNode`,
  `SemanticTree.IsInferenceNode`, `SemanticTree.ClosedTreeNodes`, `SemanticTree.IsClosedTree`,
  `SemanticTree.IsFiniteClosedTree`: semantic-tree falsification, failure/inference nodes, and
  closed trees (`main.tex:390-392`).

## Main results

- `exists_semanticTree`: every clause set with countable Herbrand base admits a semantic tree.
- `SemanticTree.counterexample_inferenceNode_root_only`: counterexample showing the literal
  statement of `lemma:inferencenode` fails on a single-root closed tree (`emptyClause ∈ S`).
- `SemanticTree.exists_inferenceNode_of_finiteClosedTree`: repaired Lemma `lemma:inferencenode`
  (`main.tex:393-422`) when the root is not a failure node.
- `SemanticTree.konig_closedTree_finite`: König's infinity lemma for closed semantic trees.
- `SemanticTree.closedTreeNodes_prune_strict`: strict pruning of a finite closed semantic tree at
  an inference node (`main.tex:538`).
- `unsatisfiable_iff_every_semanticTree_has_finiteClosedTree`: Lemma `theo:HerbrandI`
  (`main.tex:423-431`).
-/

public section

namespace Papers.arxiv_1403_6237

open FirstOrder

universe u v w t d

private theorem enat_succ_le_of_lt {n : ℕ} {m : ENat} (h : (n : ENat) < m) :
    ((n + 1 : ℕ) : ENat) ≤ m := by
  cases m with
  | top => exact le_top
  | coe k => exact ENat.natCast_le_natCast.mpr (ENat.natCast_lt_natCast.mp h)

private theorem enat_natCast_zero_le (m : ENat) : ((0 : ℕ) : ENat) ≤ m := by
  cases m with
  | top => exact le_top
  | coe k => exact ENat.natCast_le_natCast.mpr (Nat.zero_le k)

private theorem enat_zero_le (m : ENat) : (0 : ENat) ≤ m := by
  cases m with
  | top => exact le_top
  | coe k => exact WithTop.coe_le_coe.mpr (Nat.zero_le k)

/-- A semantic tree for clause set `S` (`main.tex:346-351`): a complete binary tree whose `i`-th
level corresponds bijectively to an atom `A_i ∈ A(S)` (with left edge `A_i < W` and right edge
`A_i ≥ W`). -/
structure SemanticTree {L : Language.{u, v}} {V : Type w} {τ : Type t}
    (S : ClauseSet L V τ) : Type max u v where
  /-- Number of levels (`k` when `A(S)` is finite of size `k`, `⊤` when countably infinite). -/
  depth : ENat
  /-- Ground atom `A_i ∈ A(S)` assigned to level `i < depth`. -/
  atomAt : (i : ℕ) → (i : ENat) < depth → HerbrandAtom S
  /-- Each atom appears at most once (`main.tex:350`). -/
  atomAt_injective : ∀ {i j : ℕ} (hi : (i : ENat) < depth) (hj : (j : ENat) < depth),
    atomAt i hi = atomAt j hj → i = j
  /-- Every atom in `A(S)` appears at some level (`main.tex:350`). -/
  atomAt_surjective : ∀ A : HerbrandAtom S, ∃ (i : ℕ) (hi : (i : ENat) < depth), atomAt i hi = A

/-- Every clause set with a countable Herbrand base admits a semantic tree. -/
theorem exists_semanticTree {L : Language.{u, v}} {V : Type w} {τ : Type t}
    (S : ClauseSet L V τ) [Countable (HerbrandAtom S)] :
    Nonempty (SemanticTree S) := by
  by_cases hfin : Finite (HerbrandAtom S)
  · have : Fintype (HerbrandAtom S) := Fintype.ofFinite (HerbrandAtom S)
    let e : HerbrandAtom S ≃ Fin (Fintype.card (HerbrandAtom S)) := Fintype.equivFin _
    refine ⟨⟨(Fintype.card (HerbrandAtom S) : ENat),
      fun i hi => e.symm ⟨i, ENat.natCast_lt_natCast.mp hi⟩,
      fun hi hj heq => congrArg Fin.val (e.symm.injective heq),
      fun A => ⟨(e A).val, ENat.natCast_lt_natCast.mpr (e A).isLt, by simp⟩⟩⟩
  · have : Infinite (HerbrandAtom S) := not_finite_iff_infinite.mp hfin
    obtain ⟨hden⟩ := nonempty_denumerable (HerbrandAtom S)
    let e : HerbrandAtom S ≃ ℕ := Denumerable.eqv (HerbrandAtom S)
    refine ⟨⟨⊤,
      fun i _ => e.symm i,
      fun _ _ heq => e.symm.injective heq,
      fun A => ⟨e A, ENat.natCast_lt_top _, by simp⟩⟩⟩

namespace SemanticTree

section TreeCore

variable {L : Language.{u, v}} {V : Type w} {τ : Type t}
variable {S : ClauseSet L V τ} (T : SemanticTree S)

/-- A maximal branch of semantic tree `T`: assigns `false` (`< W`) or `true` (`≥ W`) to every
level `i < T.depth`. -/
abbrev Branch : Type :=
  (i : ℕ) → (i : ENat) < T.depth → Bool

private theorem branch_congr (B : T.Branch) {i j : ℕ}
    (hi : (i : ENat) < T.depth) (hj : (j : ENat) < T.depth) (h : i = j) :
    B i hi = B j hj := by
  subst h; rfl

/-- Prefix of length `k ≤ T.depth` along branch `B`. -/
def branchPrefix (B : T.Branch) (k : ℕ) (hk : (k : ENat) ≤ T.depth) : List Bool :=
  List.ofFn fun i : Fin k => B i.val (lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr i.isLt) hk)

theorem branchPrefix_length (B : T.Branch) (k : ℕ) (hk : (k : ENat) ≤ T.depth) :
    (T.branchPrefix B k hk).length = k := by
  unfold branchPrefix
  exact List.length_ofFn

theorem branchPrefix_getElem (B : T.Branch) {k : ℕ} (hk : (k : ENat) ≤ T.depth) {i : ℕ}
    (hi : i < k) :
    (T.branchPrefix B k hk)[i]'(by rw [branchPrefix_length]; exact hi) =
      B i (lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr hi) hk) := by
  simp only [branchPrefix, List.getElem_ofFn]

theorem branchPrefix_take (B : T.Branch) {k m : ℕ} (hk : (k : ENat) ≤ T.depth) (hm : m ≤ k) :
    (T.branchPrefix B k hk).take m =
      T.branchPrefix B m (le_trans (ENat.natCast_le_natCast.mpr hm) hk) := by
  apply List.ext_getElem
  · rw [List.length_take, branchPrefix_length, branchPrefix_length, Nat.min_eq_left hm]
  · intro i hi₁ hi₂
    have him : i < m := by rwa [branchPrefix_length] at hi₂
    rw [List.getElem_take, T.branchPrefix_getElem B hk (lt_of_lt_of_le him hm),
      T.branchPrefix_getElem B _ him]

/-- Extend any node `N` of `T` to a full branch of `T`. -/
private def extendNodeToBranch (N : List Bool) : T.Branch :=
  fun i _ => if h : i < N.length then N[i]'h else false

private theorem branchPrefix_extendNodeToBranch (N : List Bool) (hN : (N.length : ENat) ≤ T.depth) :
    T.branchPrefix (T.extendNodeToBranch N) N.length hN = N := by
  apply List.ext_getElem
  · exact T.branchPrefix_length _ _ _
  · intro i hi₁ hi₂
    rw [T.branchPrefix_getElem _ hN hi₂]
    unfold extendNodeToBranch
    simp [hi₂]

end TreeCore

section Semantics

variable {L : Language.{u, v}} {V : Type w} {τ : Type t} [LinguisticTruthDomain τ]
variable {S : ClauseSet L V τ} (T : SemanticTree S)

/-- Partial-assignment falsification of a ground clause `C'` at node `N` of `T` (`main.tex:390`):
every literal `A^a ∈ C'` has its atom assigned by some edge `i < N.length` along `N`, with
`(N[i] = false ∧ W < a) ∨ (N[i] = true ∧ a < W)`. -/
def FalsifiesAt (N : List Bool) (C' : Clause L Unit τ) : Prop :=
  ∀ lit ∈ C', ∃ (i : ℕ) (hiN : i < N.length) (hiT : (i : ENat) < T.depth),
    (T.atomAt i hiT).toAtom = lit.atom ∧
    ((N[i]'hiN = false ∧ LinguisticTruthDomain.neutral < lit.val) ∨
      (N[i]'hiN = true ∧ lit.val < LinguisticTruthDomain.neutral))

theorem falsifiesAt_iff {N : List Bool} {C' : Clause L Unit τ} :
    T.FalsifiesAt N C' ↔
      ∀ lit ∈ C', ∃ (i : ℕ) (hiN : i < N.length) (hiT : (i : ENat) < T.depth),
        (T.atomAt i hiT).toAtom = lit.atom ∧
        ((N[i]'hiN = false ∧ LinguisticTruthDomain.neutral < lit.val) ∨
          (N[i]'hiN = true ∧ lit.val < LinguisticTruthDomain.neutral)) := Iff.rfl

theorem falsifiesAt_empty (N : List Bool) : T.FalsifiesAt N (emptyClause : Clause L Unit τ) := by
  intro lit hlit
  rw [emptyClause_eq_empty] at hlit
  exact False.elim (Finset.notMem_empty lit hlit)

theorem falsifiesAt_mono {N₁ N₂ : List Bool} {C' : Clause L Unit τ}
    (hpref : N₁ <+: N₂) (hf : T.FalsifiesAt N₁ C') : T.FalsifiesAt N₂ C' := by
  rcases hpref with ⟨suffix, rfl⟩
  intro lit hlit
  rcases hf lit hlit with ⟨i, hiN, hiT, hatom, hval⟩
  have hiN' : i < (N₁ ++ suffix).length := Nat.lt_of_lt_of_le hiN (by simp)
  refine ⟨i, hiN', hiT, hatom, ?_⟩
  simpa [List.getElem_append_left hiN] using hval

theorem falsifiesAt_subset {N : List Bool} {C₁ C₂ : Clause L Unit τ}
    (hsub : C₁ ⊆ C₂) (hf : T.FalsifiesAt N C₂) : T.FalsifiesAt N C₁ :=
  fun lit hlit => hf lit (hsub hlit)

/-- Node `N` is a *failed node* for `S'` iff `S'` has a ground instance falsified at `N`
(`main.tex:390`). -/
def IsFailedNode (S' : ClauseSet L V τ) (N : List Bool) : Prop :=
  (N.length : ENat) ≤ T.depth ∧
    ∃ C ∈ S', ∃ σ : V → HerbrandUniverse S, T.FalsifiesAt N (herbrandInstance σ C)

theorem isFailedNode_iff {S' : ClauseSet L V τ} {N : List Bool} :
    T.IsFailedNode S' N ↔
      (N.length : ENat) ≤ T.depth ∧
        ∃ C ∈ S', ∃ σ : V → HerbrandUniverse S, T.FalsifiesAt N (herbrandInstance σ C) := Iff.rfl

/-- Node `N` is a *failure node* for `S'` iff `N` is failed and no proper ancestor of `N` is failed
(`main.tex:390`). -/
def IsFailureNode (S' : ClauseSet L V τ) (N : List Bool) : Prop :=
  T.IsFailedNode S' N ∧ ∀ k < N.length, ¬ T.IsFailedNode S' (N.take k)

theorem isFailureNode_iff {S' : ClauseSet L V τ} {N : List Bool} :
    T.IsFailureNode S' N ↔
      T.IsFailedNode S' N ∧ ∀ k < N.length, ¬ T.IsFailedNode S' (N.take k) := Iff.rfl

/-- Node `N` is an *inference node* for `S'` iff both immediate children of `N` are failure nodes
(`main.tex:390`). -/
def IsInferenceNode (S' : ClauseSet L V τ) (N : List Bool) : Prop :=
  ((N.length + 1 : ℕ) : ENat) ≤ T.depth ∧
    ¬ T.IsFailedNode S' N ∧
    T.IsFailureNode S' (N ++ [false]) ∧
    T.IsFailureNode S' (N ++ [true])

theorem isInferenceNode_iff {S' : ClauseSet L V τ} {N : List Bool} :
    T.IsInferenceNode S' N ↔
      ((N.length + 1 : ℕ) : ENat) ≤ T.depth ∧
        ¬ T.IsFailedNode S' N ∧
        T.IsFailureNode S' (N ++ [false]) ∧
        T.IsFailureNode S' (N ++ [true]) := Iff.rfl

/-- Nodes of the closed semantic tree obtained by pruning strict descendants of failure nodes
(`main.tex:391`). -/
def ClosedTreeNodes (S' : ClauseSet L V τ) : Set (List Bool) :=
  { N | (N.length : ENat) ≤ T.depth ∧ ∀ k < N.length, ¬ T.IsFailedNode S' (N.take k) }

/-- `T` yields a *closed tree* for `S'` iff every branch of `T` contains a failure node
(`main.tex:391`). -/
def IsClosedTree (S' : ClauseSet L V τ) : Prop :=
  ∀ B : T.Branch, ∃ (k : ℕ) (hk : (k : ENat) ≤ T.depth),
    T.IsFailureNode S' (T.branchPrefix B k hk)

/-- `T` yields a *finite closed tree* for `S'` iff it is closed and has finitely many nodes
(`main.tex:391`). -/
def IsFiniteClosedTree (S' : ClauseSet L V τ) : Prop :=
  T.IsClosedTree S' ∧ (T.ClosedTreeNodes S').Finite

theorem isFiniteClosedTree_iff {S' : ClauseSet L V τ} :
    T.IsFiniteClosedTree S' ↔ T.IsClosedTree S' ∧ (T.ClosedTreeNodes S').Finite := Iff.rfl

theorem root_mem_closedTreeNodes (S' : ClauseSet L V τ) : [] ∈ T.ClosedTreeNodes S' :=
  ⟨enat_natCast_zero_le T.depth, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

theorem isFailureNode_root_iff_emptyClause_mem {S' : ClauseSet L V τ} :
    T.IsFailureNode S' [] ↔ emptyClause ∈ S' := by
  constructor
  · rintro ⟨⟨_, C, hC, σ, hf⟩, _⟩
    have hCempty : C = emptyClause := by
      ext lit
      rw [emptyClause_eq_empty]
      simp only [Finset.notMem_empty, iff_false]
      intro hlit
      have hmem : lit.subst (fun v => (σ v).toTerm) ∈ herbrandInstance σ C :=
        mem_herbrandInstance_iff.mpr ⟨lit, hlit, rfl⟩
      rcases hf _ hmem with ⟨i, hiN, _⟩
      exact absurd hiN (Nat.not_lt_zero i)
    exact hCempty ▸ hC
  · intro hemp
    refine ⟨⟨enat_natCast_zero_le T.depth, emptyClause, hemp,
      fun _ => Classical.choice (instNonemptyHerbrandUniverse S), ?_⟩,
      fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    rw [herbrandInstance_empty]
    exact T.falsifiesAt_empty []

/-- **Counterexample for literal `lemma:inferencenode` (`main.tex:393-396`)**:
When `□ ∈ S`, the closed semantic tree consists solely of the root node (a failure node), so it is
a finite closed tree with **no** inference node. -/
theorem counterexample_inferenceNode_root_only (hemp : emptyClause ∈ S) :
    T.IsFiniteClosedTree S ∧ ¬ ∃ N : List Bool, T.IsInferenceNode S N := by
  have hroot : T.IsFailureNode S [] := T.isFailureNode_root_iff_emptyClause_mem.mpr hemp
  have h0le : ((0 : ℕ) : ENat) ≤ T.depth := enat_natCast_zero_le T.depth
  refine ⟨⟨fun B => ⟨0, h0le, by
      have hp : T.branchPrefix B 0 h0le = [] := by
        apply List.eq_nil_of_length_eq_zero; exact T.branchPrefix_length B 0 h0le
      rw [hp]; exact hroot⟩, ?_⟩, ?_⟩
  · have hsub : T.ClosedTreeNodes S ⊆ {[]} := by
      intro N hN
      cases N with
      | nil => rfl
      | cons b t =>
        exact False.elim (hN.2 0 (Nat.zero_lt_succ _) hroot.1)
    exact (Set.finite_singleton []).subset hsub
  · rintro ⟨N, _, hnot, hfal, _⟩
    cases N with
    | nil => exact hnot hroot.1
    | cons b t =>
      have h0 : 0 < (b :: t ++ [false]).length := by simp
      have htake : (b :: t ++ [false]).take 0 = [] := rfl
      exact hfal.2 0 h0 (htake ▸ hroot.1)

/-- **Repaired Lemma (`lemma:inferencenode`, `main.tex:393-422`)**:
Every finite closed semantic tree with more than one node (equivalently, whose root is not a
failure node) contains at least one inference node. -/
theorem exists_inferenceNode_of_finiteClosedTree {S' : ClauseSet L V τ}
    (hfin : T.IsFiniteClosedTree S') (hroot : ¬ T.IsFailureNode S' []) :
    ∃ N ∈ T.ClosedTreeNodes S', T.IsInferenceNode S' N := by
  classical
  have hne : (T.ClosedTreeNodes S').Nonempty := ⟨[], T.root_mem_closedTreeNodes S'⟩
  let Sfin : Finset (List Bool) := hfin.2.toFinset
  have hSne : Sfin.Nonempty := by
    obtain ⟨N, hN⟩ := hne
    exact ⟨N, hfin.2.mem_toFinset.mpr hN⟩
  obtain ⟨j, hj_mem, hj_max⟩ := Sfin.exists_max_image List.length hSne
  have hj_ct : j ∈ T.ClosedTreeNodes S' := hfin.2.mem_toFinset.mp hj_mem
  have hj_pos : 0 < j.length := by
    by_contra hzero
    have hj_nil : j = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos hzero)
    have hnot_fail_root : ¬ T.IsFailedNode S' [] := fun hf =>
      hroot ⟨hf, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    by_cases hdepth : (0 : ENat) < T.depth
    · have h1le : (1 : ENat) ≤ T.depth := enat_succ_le_of_lt hdepth
      have hchild : [false] ∈ T.ClosedTreeNodes S' := by
        refine ⟨h1le, fun k hk => ?_⟩
        have hk0 : k = 0 := Nat.lt_one_iff.mp hk
        subst hk0
        exact hnot_fail_root
      have hle := hj_max [false] (hfin.2.mem_toFinset.mpr hchild)
      rw [hj_nil] at hle
      simp at hle
    · have hd0 : T.depth = 0 := le_antisymm (not_lt.mp hdepth) (enat_zero_le _)
      let B : T.Branch := fun i hi =>
        absurd hi (by rw [hd0]; exact not_lt_of_ge (enat_zero_le _))
      rcases hfin.1 B with ⟨k, hk, hfk⟩
      have hk0 : k = 0 := by
        rw [hd0] at hk
        exact Nat.eq_zero_of_le_zero (ENat.natCast_le_natCast.mp hk)
      subst hk0
      have hp : T.branchPrefix B 0 hk = [] := by
        apply List.eq_nil_of_length_eq_zero; exact T.branchPrefix_length B 0 hk
      exact hroot (hp ▸ hfk)
  have hleaf_failure : ∀ u ∈ T.ClosedTreeNodes S', j.length ≤ u.length → T.IsFailureNode S' u := by
    intro u hu hlen
    refine ⟨?_, hu.2⟩
    by_contra hnotf
    by_cases hlt : (u.length : ENat) < T.depth
    · have h1le : ((u ++ [false]).length : ENat) ≤ T.depth := by
        simp only [List.length_append, List.length_singleton]
        exact enat_succ_le_of_lt hlt
      have hchild : u ++ [false] ∈ T.ClosedTreeNodes S' := by
        refine ⟨h1le, fun k hk => ?_⟩
        simp only [List.length_append, List.length_singleton] at hk
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hku | rfl
        · rw [List.take_append_of_le_length (Nat.le_of_lt hku)]
          exact hu.2 k hku
        · rw [List.take_left]
          exact hnotf
      have hle := hj_max (u ++ [false]) (hfin.2.mem_toFinset.mpr hchild)
      simp only [List.length_append, List.length_singleton] at hle
      omega
    · have heq_d : (u.length : ENat) = T.depth := le_antisymm hu.1 (not_lt.mp hlt)
      let B := T.extendNodeToBranch u
      rcases hfin.1 B with ⟨k, hk, hfk⟩
      have hk_le : k ≤ u.length := ENat.natCast_le_natCast.mp (heq_d ▸ hk)
      have hpref : T.branchPrefix B k hk = u.take k := by
        have h1 := T.branchPrefix_take B hu.1 hk_le
        rw [T.branchPrefix_extendNodeToBranch u hu.1] at h1
        exact h1.symm
      rw [hpref] at hfk
      rcases Nat.lt_or_eq_of_le hk_le with hku | rfl
      · exact hu.2 k hku hfk.1
      · rw [List.take_length] at hfk
        exact hnotf hfk.1
  let i := j.dropLast
  have hi_len : i.length + 1 = j.length := by
    simp [i, Nat.sub_add_cancel hj_pos]
  have hi_eq : i = j.take i.length := by
    unfold i
    rw [List.dropLast_eq_take]
    simp
  have hi_not_fail : ¬ T.IsFailedNode S' i := by
    rw [hi_eq]
    exact hj_ct.2 i.length (by omega)
  have hi_ct : i ∈ T.ClosedTreeNodes S' := by
    refine ⟨le_trans (ENat.natCast_le_natCast.mpr (by omega)) hj_ct.1, fun k hk => ?_⟩
    rw [hi_eq, List.take_take, Nat.min_eq_left (Nat.le_of_lt hk)]
    exact hj_ct.2 k (by omega)
  have hchild_ct : ∀ b : Bool, i ++ [b] ∈ T.ClosedTreeNodes S' := by
    intro b
    refine ⟨by simpa [hi_len] using hj_ct.1, fun k hk => ?_⟩
    simp only [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hki | rfl
    · rw [List.take_append_of_le_length (Nat.le_of_lt hki)]
      exact hi_ct.2 k hki
    · rw [List.take_left]
      exact hi_not_fail
  exact ⟨i, hi_ct, hi_len ▸ hj_ct.1, hi_not_fail,
    hleaf_failure (i ++ [false]) (hchild_ct false) (by simp [hi_len]),
    hleaf_failure (i ++ [true]) (hchild_ct true) (by simp [hi_len])⟩

/-- Helper for König's lemma: recursively pick a branch whose prefixes always have infinitely many
descendants in `U`. -/
private noncomputable def konigPath (U : Set (List Bool)) (hinf : U.Infinite) :
    (n : ℕ) → { p : List Bool // p.length = n ∧ { N ∈ U | p <+: N }.Infinite }
  | 0 => ⟨[], rfl, by simpa using hinf⟩
  | n + 1 =>
    let prev := konigPath U hinf n
    have hsplit : { N ∈ U | prev.val <+: N } ⊆
        {prev.val} ∪ { N ∈ U | prev.val ++ [false] <+: N } ∪
          { N ∈ U | prev.val ++ [true] <+: N } := by
      rintro N ⟨hNU, ⟨rest, rfl⟩⟩
      cases rest with
      | nil => left; left; simp
      | cons b rest' =>
        cases b
        · left; right; exact ⟨hNU, ⟨rest', by simp⟩⟩
        · right; exact ⟨hNU, ⟨rest', by simp⟩⟩
    have hpair : { N ∈ U | prev.val ++ [false] <+: N }.Infinite ∨
        { N ∈ U | prev.val ++ [true] <+: N }.Infinite := by
      by_contra hboth
      push Not at hboth
      have hfin_union : ({prev.val} ∪ { N ∈ U | prev.val ++ [false] <+: N } ∪
          { N ∈ U | prev.val ++ [true] <+: N }).Finite :=
        ((Set.finite_singleton prev.val).union hboth.1).union hboth.2
      exact prev.property.2 (hfin_union.subset hsplit)
    let _ := Classical.propDecidable ({ N ∈ U | prev.val ++ [false] <+: N }.Infinite)
    if h0 : { N ∈ U | prev.val ++ [false] <+: N }.Infinite then
      ⟨prev.val ++ [false], by simp [prev.property.1], h0⟩
    else
      ⟨prev.val ++ [true], by simp [prev.property.1], hpair.resolve_left h0⟩

private theorem konigPath_prefix (U : Set (List Bool)) (hinf : U.Infinite) {m n : ℕ} (hmn : m ≤ n) :
    (konigPath U hinf m).val <+: (konigPath U hinf n).val := by
  induction n, hmn using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ k hmk ih =>
    conv_rhs => unfold konigPath
    dsimp only
    split_ifs
    · exact ih.trans (List.prefix_append _ _)
    · exact ih.trans (List.prefix_append _ _)

/-- **König's Infinity Lemma** for closed semantic trees (`main.tex:428`):
Every closed semantic tree has finitely many nodes. -/
theorem konig_closedTree_finite {S' : ClauseSet L V τ} (hcl : T.IsClosedTree S') :
    (T.ClosedTreeNodes S').Finite := by
  by_contra hinf
  change (T.ClosedTreeNodes S').Infinite at hinf
  have hdepth_top : T.depth = ⊤ := by
    cases hd : T.depth with
    | top => rfl
    | coe d =>
      exfalso
      have hsub : T.ClosedTreeNodes S' ⊆ { N : List Bool | N.length ≤ d } := by
        intro N hN
        have hle := hN.1
        rw [hd] at hle
        exact ENat.natCast_le_natCast.mp hle
      have hfin_len : { N : List Bool | N.length ≤ d }.Finite := by
        have hunion : { N : List Bool | N.length ≤ d } =
            ⋃ k : Fin (d + 1), Set.range (fun f : Fin k.val → Bool => List.ofFn f) := by
          ext N
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_range]
          constructor
          · intro hN
            exact ⟨⟨N.length, Nat.lt_succ_of_le hN⟩, fun i => N[i.val], List.ofFn_getElem⟩
          · rintro ⟨k, f, rfl⟩
            simp only [List.length_ofFn]
            exact Nat.lt_succ_iff.mp k.isLt
        rw [hunion]
        exact Set.finite_iUnion fun k => Set.finite_range _
      exact hinf (hfin_len.subset hsub)
  let B : T.Branch := fun i _ =>
    (konigPath (T.ClosedTreeNodes S') hinf (i + 1)).val[i]'(by
      rw [(konigPath (T.ClosedTreeNodes S') hinf (i + 1)).property.1]; exact Nat.lt_succ_self i)
  have hpref_eq : ∀ (k : ℕ) (hk : (k : ENat) ≤ T.depth),
      T.branchPrefix B k hk = (konigPath (T.ClosedTreeNodes S') hinf k).val := by
    intro k hk
    apply List.ext_getElem
    · rw [T.branchPrefix_length, (konigPath (T.ClosedTreeNodes S') hinf k).property.1]
    · intro i hi₁ hi₂
      have hik : i < k := by rwa [(konigPath _ _ k).property.1] at hi₂
      rw [T.branchPrefix_getElem B hk hik]
      have hsub := konigPath_prefix (T.ClosedTreeNodes S') hinf (Nat.succ_le_of_lt hik)
      rcases hsub with ⟨rest, hrest⟩
      have hi1 : i < (konigPath (T.ClosedTreeNodes S') hinf (i + 1)).val.length := by
        rw [(konigPath _ _ (i + 1)).property.1]; exact Nat.lt_succ_self i
      have hi_app : i < ((konigPath (T.ClosedTreeNodes S') hinf (i + 1)).val ++ rest).length := by
        rw [hrest]; exact hi₂
      have hget : (konigPath (T.ClosedTreeNodes S') hinf k).val[i]'hi₂ =
          ((konigPath (T.ClosedTreeNodes S') hinf (i + 1)).val ++ rest)[i]'hi_app := by
        simp only [hrest]
      rw [hget, List.getElem_append_left hi1]
  rcases hcl B with ⟨k, hk, hfk⟩
  rw [hpref_eq k hk] at hfk
  have hsub_sing : { N ∈ T.ClosedTreeNodes S' |
      (konigPath (T.ClosedTreeNodes S') hinf k).val <+: N } ⊆
      {(konigPath (T.ClosedTreeNodes S') hinf k).val} := by
    rintro N ⟨hNU, ⟨rest, rfl⟩⟩
    cases rest with
    | nil => simp
    | cons b rest' =>
      exfalso
      have hlt : (konigPath (T.ClosedTreeNodes S') hinf k).val.length <
          ((konigPath (T.ClosedTreeNodes S') hinf k).val ++ b :: rest').length := by simp
      have hfail : T.IsFailedNode S'
          (((konigPath (T.ClosedTreeNodes S') hinf k).val ++ b :: rest').take
            (konigPath (T.ClosedTreeNodes S') hinf k).val.length) := by
        rw [List.take_left]
        exact hfk.1
      exact hNU.2 _ hlt hfail
  exact (konigPath (T.ClosedTreeNodes S') hinf k).property.2
    ((Set.finite_singleton _).subset hsub_sing)

/-- Canonical non-neutral H-interpretation associated to a branch `B` of `T` (`main.tex:428`):
assigns `⊥` to `false` edges (`< W`) and `⊤` to `true` edges (`> W`). -/
noncomputable def interpOfBranch (B : T.Branch) : Interpretation L τ (HerbrandUniverse S) where
  funMap := herbrandFunMap S
  relVal {n} r xs := by
    classical
    exact if hr : OccursRel S n r then
      let A : HerbrandAtom S := ⟨n, ⟨r, hr⟩, xs⟩
      let hA := T.atomAt_surjective A
      if B hA.choose hA.choose_spec.choose then ⊤ else ⊥
    else ⊤

theorem isHerbrandInterpretation_interpOfBranch (B : T.Branch) :
    IsHerbrandInterpretation S (T.interpOfBranch B) :=
  isHerbrandInterpretation_of_funMap _
    (fun c hc xs => herbrandFunMap_zero S c hc xs)
    (fun f hf xs => herbrandFunMap_succ S f hf xs)

theorem isNonNeutral_interpOfBranch (B : T.Branch) : (T.interpOfBranch B).IsNonNeutral := by
  classical
  rw [Interpretation.isNonNeutral_iff]
  intro n r xs
  simp only [interpOfBranch]
  split_ifs
  · exact ne_of_gt LinguisticTruthDomain.neutral_lt_top
  · exact ne_of_lt LinguisticTruthDomain.bot_lt_neutral
  · exact ne_of_gt LinguisticTruthDomain.neutral_lt_top

private theorem interpOfBranch_evalAtom_at (B : T.Branch) {i : ℕ} (hi : (i : ENat) < T.depth) :
    (T.interpOfBranch B).relVal (T.atomAt i hi).rel.val (T.atomAt i hi).args =
      if B i hi then ⊤ else ⊥ := by
  classical
  have hr : OccursRel S (T.atomAt i hi).arity (T.atomAt i hi).rel.val :=
    (T.atomAt i hi).rel.property
  simp only [interpOfBranch, hr, ↓reduceDIte]
  let A' : HerbrandAtom S :=
    ⟨(T.atomAt i hi).arity, ⟨(T.atomAt i hi).rel.val, hr⟩, (T.atomAt i hi).args⟩
  have hA_eq : A' = T.atomAt i hi := rfl
  have hidx : (T.atomAt_surjective A').choose = i := by
    apply T.atomAt_injective _ hi
    rw [(T.atomAt_surjective A').choose_spec.choose_spec, hA_eq]
  have hBeq : B (T.atomAt_surjective A').choose (T.atomAt_surjective A').choose_spec.choose =
      B i hi := T.branch_congr B _ hi hidx
  change (if B (T.atomAt_surjective A').choose (T.atomAt_surjective A').choose_spec.choose
    then ⊤ else ⊥) = if B i hi then ⊤ else ⊥
  rw [hBeq]

/-- Branch induced by any non-neutral H-interpretation `HI` (`B i = true ↔ W < HI(A_i)`). -/
noncomputable def branchOfInterp (HI : Interpretation L τ (HerbrandUniverse S)) : T.Branch :=
  fun i hi => by
    classical
    exact decide
      (LinguisticTruthDomain.neutral < HI.relVal (T.atomAt i hi).rel.val (T.atomAt i hi).args)

omit [LinguisticTruthDomain τ] in
private theorem evalAtom_eq_of_toAtom_eq {HI : Interpretation L τ (HerbrandUniverse S)}
    (hHI : IsHerbrandInterpretation S HI)
    {lit₀ : Literal L V τ} {σ : V → HerbrandUniverse S} {A : HerbrandAtom S}
    (hatom : A.toAtom = lit₀.atom.subst (fun v => (σ v).toTerm)) :
    HI.evalAtom σ lit₀.atom = HI.relVal A.rel.val A.args := by
  classical
  let h₀ : HerbrandUniverse S :=
    if h : HasConst S then Classical.choice (instNonemptyHerbrandUniverse S)
    else Language.Term.func (L := HerbrandLang S) (l := 0) ⟨none, h⟩ Fin.elim0
  have hh₀ : ∀ hn : ¬ HasConst S,
      h₀ = Language.Term.func (L := HerbrandLang S) (l := 0) ⟨none, hn⟩ Fin.elim0 :=
    fun hn => by simp [h₀, hn]
  have h1 : HI.evalAtom (fun _ => h₀) (lit₀.atom.subst (fun v => (σ v).toTerm)) =
      HI.evalAtom σ lit₀.atom := by
    rw [HI.evalAtom_subst]
    congr 1; funext v
    exact herbrand_evalTerm_toTerm hHI h₀ (σ v) hh₀
  rw [← h1, ← hatom, evalAtom_eq]
  cases A with | mk n r args =>
  rw [HerbrandAtom.toAtom_mk]
  congr 1; funext j
  exact herbrand_evalTerm_toTerm hHI h₀ (args j) hh₀

/-- If `T.FalsifiesAt N (herbrandInstance σ C)`, then every H-interpretation `HI` agreeing with
branch prefix `N` falsifies `C` under assignment `σ`. -/
theorem falsifies_of_falsifiesAt {HI : Interpretation L τ (HerbrandUniverse S)}
    (hHI : IsHerbrandInterpretation S HI)
    {N : List Bool} (hagree : ∀ (i : ℕ) (hiN : i < N.length) (hiT : (i : ENat) < T.depth),
      (N[i]'hiN = false →
        HI.relVal (T.atomAt i hiT).rel.val (T.atomAt i hiT).args < LinguisticTruthDomain.neutral) ∧
      (N[i]'hiN = true →
        LinguisticTruthDomain.neutral < HI.relVal (T.atomAt i hiT).rel.val (T.atomAt i hiT).args))
    {C : Clause L V τ} {σ : V → HerbrandUniverse S}
    (hf : T.FalsifiesAt N (herbrandInstance σ C)) :
    HI.evalClause σ C < LinguisticTruthDomain.neutral := by
  rw [HI.evalClause_lt_neutral_iff]
  intro lit₀ hlit₀
  have hmem : lit₀.subst (fun v => (σ v).toTerm) ∈ herbrandInstance σ C :=
    mem_herbrandInstance_iff.mpr ⟨lit₀, hlit₀, rfl⟩
  rcases hf _ hmem with ⟨i, hiN, hiT, hatom, hval⟩
  rw [Literal.subst_atom] at hatom
  rw [Literal.subst_val] at hval
  rw [evalLiteral_eq, evalAtom_eq_of_toAtom_eq hHI hatom, evalLitVal_lt_neutral_iff]
  rcases hval with ⟨hf0, hgt⟩ | ⟨ht0, hlt⟩
  · exact Or.inr ⟨(hagree i hiN hiT).1 hf0, hgt⟩
  · exact Or.inl ⟨(hagree i hiN hiT).2 ht0, hlt⟩

/-- Every branch of `T` hits a failure node when `S` is unsatisfiable over non-neutral
interpretations (`main.tex:428`). -/
theorem isClosedTree_of_unsatisfiable (hunsat : UnsatisfiableClauseSetNonNeutral S) :
    T.IsClosedTree S := by
  classical
  intro B
  have hnot_sat : ¬ SatisfiesClauseSet (T.interpOfBranch B) S :=
    (unsatisfiableNonNeutral_iff_all_herbrand_falsify S).mp hunsat (T.interpOfBranch B)
      (T.isHerbrandInterpretation_interpOfBranch B) (T.isNonNeutral_interpOfBranch B)
  rw [satisfiesClauseSet_iff] at hnot_sat
  push Not at hnot_sat
  rcases hnot_sat with ⟨C, hC, hnotC⟩
  rw [satisfiesClause_iff] at hnotC
  push Not at hnotC
  rcases hnotC with ⟨σ, hlt⟩
  rw [Interpretation.evalClause_lt_neutral_iff] at hlt
  have hlit_idx : ∀ lit ∈ C, ∃ (i : ℕ) (hiT : (i : ENat) < T.depth),
      (T.atomAt i hiT).toAtom = lit.atom.subst (fun v => (σ v).toTerm) ∧
      ((B i hiT = false ∧ LinguisticTruthDomain.neutral < lit.val) ∨
        (B i hiT = true ∧ lit.val < LinguisticTruthDomain.neutral)) := by
    rintro ⟨⟨n, r, args⟩, val⟩ hlit
    have hr : OccursRel S n r := occursRel_of_mem_clause hC hlit
    let r' : (HerbrandLang S).Relations n := ⟨r, hr⟩
    let A : HerbrandAtom S :=
      ⟨n, r', fun j => (T.interpOfBranch B).evalTerm σ (args j)⟩
    have hA_toAtom : A.toAtom = Atom.subst (fun v => (σ v).toTerm) ⟨n, r, args⟩ := by
      rw [Atom.subst_mk]
      dsimp only [A]
      rw [HerbrandAtom.toAtom_mk]
      congr 1
      funext j
      exact toTerm_evalTerm_of_termFuncsIn (T.isHerbrandInterpretation_interpOfBranch B) σ
        (termFuncsIn_of_mem_clause hC hlit j)
    rcases T.atomAt_surjective A with ⟨i, hiT, hiA⟩
    refine ⟨i, hiT, hiA.symm ▸ hA_toAtom, ?_⟩
    have hlt_lit := hlt ⟨⟨n, r, args⟩, val⟩ hlit
    rw [evalLiteral_eq] at hlt_lit
    have hev : (T.interpOfBranch B).evalAtom σ ⟨n, r, args⟩ = if B i hiT then ⊤ else ⊥ := by
      have h1 : (T.interpOfBranch B).evalAtom σ ⟨n, r, args⟩ =
          (T.interpOfBranch B).relVal A.rel.val A.args := evalAtom_eq _ _ _
      rw [h1, ← hiA]
      exact T.interpOfBranch_evalAtom_at B hiT
    rw [hev, evalLitVal_lt_neutral_iff] at hlt_lit
    cases hBi : B i hiT
    · simp only [hBi, Bool.false_eq_true, ↓reduceIte,
        not_lt_of_gt LinguisticTruthDomain.bot_lt_neutral, false_and,
        LinguisticTruthDomain.bot_lt_neutral, true_and, false_or] at hlt_lit
      exact Or.inl ⟨rfl, hlt_lit⟩
    · simp only [hBi, ↓reduceIte, LinguisticTruthDomain.neutral_lt_top, true_and,
        not_lt_of_gt LinguisticTruthDomain.neutral_lt_top, false_and, or_false] at hlt_lit
      exact Or.inr ⟨rfl, hlt_lit⟩
  let levelOf : Literal L V τ → ℕ := fun lit =>
    if h : lit ∈ C then (hlit_idx lit h).choose + 1 else 0
  let k : ℕ := C.sup levelOf
  have hk_le : (k : ENat) ≤ T.depth := by
    by_cases hCne : C.Nonempty
    · obtain ⟨lit, hlit, hmax⟩ := C.exists_max_image levelOf hCne
      have hk_eq : k = levelOf lit :=
        le_antisymm (Finset.sup_le fun l hl => hmax l hl) (Finset.le_sup hlit)
      rw [hk_eq]
      simp only [levelOf, hlit, ↓reduceDIte]
      exact enat_succ_le_of_lt (hlit_idx lit hlit).choose_spec.choose
    · rw [Finset.not_nonempty_iff_eq_empty] at hCne
      subst hCne
      simp only [k, Finset.sup_empty, Nat.bot_eq_zero]
      exact enat_natCast_zero_le T.depth
  have hfailed_k : T.IsFailedNode S (T.branchPrefix B k hk_le) := by
    refine ⟨by rw [T.branchPrefix_length]; exact hk_le, C, hC, σ, ?_⟩
    intro lit' hlit'
    rcases mem_herbrandInstance_iff.mp hlit' with ⟨lit, hlit, rfl⟩
    let i := (hlit_idx lit hlit).choose
    have hiT : (i : ENat) < T.depth := (hlit_idx lit hlit).choose_spec.choose
    have hspec := (hlit_idx lit hlit).choose_spec.choose_spec
    have hik : i < k := by
      have hle : levelOf lit ≤ k := Finset.le_sup hlit
      simp only [levelOf, hlit, ↓reduceDIte] at hle
      exact Nat.lt_of_succ_le hle
    have hiN : i < (T.branchPrefix B k hk_le).length := by
      rw [T.branchPrefix_length]; exact hik
    refine ⟨i, hiN, hiT, ?_, ?_⟩
    · rw [Literal.subst_atom]; exact hspec.1
    · rw [Literal.subst_val, T.branchPrefix_getElem B hk_le hik]
      exact hspec.2
  have hex : ∃ m : ℕ, ∃ hm : (m : ENat) ≤ T.depth, T.IsFailedNode S (T.branchPrefix B m hm) :=
    ⟨k, hk_le, hfailed_k⟩
  let m := Nat.find hex
  have hm_spec := Nat.find_spec hex
  rcases hm_spec with ⟨hm_le, hm_fail⟩
  refine ⟨m, hm_le, hm_fail, fun j hj hfail_j => ?_⟩
  rw [T.branchPrefix_length] at hj
  have hj_le : (j : ENat) ≤ T.depth :=
    le_trans (ENat.natCast_le_natCast.mpr (Nat.le_of_lt hj)) hm_le
  rw [T.branchPrefix_take B hm_le (Nat.le_of_lt hj)] at hfail_j
  exact Nat.find_min hex hj ⟨hj_le, hfail_j⟩

/-- If `T` has a closed semantic tree for `S`, then `S` is unsatisfiable over non-neutral
interpretations (`main.tex:430`). -/
theorem unsatisfiable_of_isClosedTree (hcl : T.IsClosedTree S) :
    UnsatisfiableClauseSetNonNeutral S := by
  rw [unsatisfiableNonNeutral_iff_all_herbrand_falsify]
  intro HI hHI hnn hsat
  rw [Interpretation.isNonNeutral_iff] at hnn
  rw [satisfiesClauseSet_iff] at hsat
  let B := T.branchOfInterp HI
  rcases hcl B with ⟨k, hk, ⟨_, C, hC, σ, hf⟩, _⟩
  have hagree : ∀ (i : ℕ) (hiN : i < (T.branchPrefix B k hk).length) (hiT : (i : ENat) < T.depth),
      ((T.branchPrefix B k hk)[i]'hiN = false →
        HI.relVal (T.atomAt i hiT).rel.val (T.atomAt i hiT).args < LinguisticTruthDomain.neutral) ∧
      ((T.branchPrefix B k hk)[i]'hiN = true →
        LinguisticTruthDomain.neutral < HI.relVal (T.atomAt i hiT).rel.val (T.atomAt i hiT).args) :=
    by
      intro i hiN hiT
      have hik : i < k := by rwa [T.branchPrefix_length] at hiN
      rw [T.branchPrefix_getElem B hk hik]
      unfold B branchOfInterp
      have hne := hnn (T.atomAt i hiT).rel.val (T.atomAt i hiT).args
      constructor
      · intro hf0
        have hnotgt : ¬ LinguisticTruthDomain.neutral <
            HI.relVal (T.atomAt i hiT).rel.val (T.atomAt i hiT).args :=
          of_decide_eq_false hf0
        exact lt_of_le_of_ne (not_lt.mp hnotgt) hne
      · intro ht0
        exact of_decide_eq_true ht0
  have hlt := T.falsifies_of_falsifiesAt hHI hagree hf
  exact not_le_of_gt hlt ((satisfiesClause_iff.mp (hsat C hC)) σ)

/-- Pruning lemma for completeness (`main.tex:538`): adding a clause `C` that has a ground instance
falsified at an inference node `N` of `S'` preserves `IsFiniteClosedTree` and strictly reduces
the set of `ClosedTreeNodes`. -/
theorem closedTreeNodes_prune_strict {S' : ClauseSet L V τ}
    (hfin : T.IsFiniteClosedTree S') {N : List Bool}
    (hN_ct : N ∈ T.ClosedTreeNodes S') (hinf : T.IsInferenceNode S' N)
    {C : Clause L V τ} {σ : V → HerbrandUniverse S}
    (hf : T.FalsifiesAt N (herbrandInstance σ C)) :
    T.IsFiniteClosedTree (insert C S') ∧
      T.ClosedTreeNodes (insert C S') ⊂ T.ClosedTreeNodes S' := by
  classical
  have hmono_failed : ∀ M, T.IsFailedNode S' M → T.IsFailedNode (insert C S') M := by
    rintro M ⟨hM, D, hD, τs, hDf⟩
    exact ⟨hM, D, Set.mem_insert_of_mem C hD, τs, hDf⟩
  have hsub : T.ClosedTreeNodes (insert C S') ⊆ T.ClosedTreeNodes S' := by
    rintro M ⟨hM, hpre⟩
    exact ⟨hM, fun k hk hf' => hpre k hk (hmono_failed _ hf')⟩
  have hcl' : T.IsClosedTree (insert C S') := by
    intro B
    rcases hfin.1 B with ⟨k, hk, hfk⟩
    have hex : ∃ m : ℕ, ∃ hm : (m : ENat) ≤ T.depth,
        T.IsFailedNode (insert C S') (T.branchPrefix B m hm) :=
      ⟨k, hk, hmono_failed _ hfk.1⟩
    let m := Nat.find hex
    rcases Nat.find_spec hex with ⟨hm_le, hm_fail⟩
    refine ⟨m, hm_le, hm_fail, fun j hj hfj => ?_⟩
    rw [T.branchPrefix_length] at hj
    have hj_le : (j : ENat) ≤ T.depth :=
      le_trans (ENat.natCast_le_natCast.mpr (Nat.le_of_lt hj)) hm_le
    rw [T.branchPrefix_take B hm_le (Nat.le_of_lt hj)] at hfj
    exact Nat.find_min hex hj ⟨hj_le, hfj⟩
  have hfin' : T.IsFiniteClosedTree (insert C S') := ⟨hcl', hfin.2.subset hsub⟩
  have hstrict : T.ClosedTreeNodes (insert C S') ⊂ T.ClosedTreeNodes S' := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => ?_⟩
    have hchild_mem : N ++ [false] ∈ T.ClosedTreeNodes S' := by
      refine ⟨by simpa using hinf.1, fun k hk => ?_⟩
      simp only [List.length_append, List.length_singleton] at hk
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hkN | rfl
      · rw [List.take_append_of_le_length (Nat.le_of_lt hkN)]
        exact hN_ct.2 k hkN
      · rw [List.take_left]
        exact hinf.2.1
    rw [← heq] at hchild_mem
    have hfailed_N : T.IsFailedNode (insert C S') N :=
      ⟨hN_ct.1, C, Set.mem_insert C S', σ, hf⟩
    have hlt : N.length < (N ++ [false]).length := by simp
    have htake : (N ++ [false]).take N.length = N := List.take_left
    rw [← htake] at hfailed_N
    exact hchild_mem.2 N.length hlt hfailed_N
  exact ⟨hfin', hstrict⟩

end Semantics

end SemanticTree

/-- **Lemma (`theo:HerbrandI`, `main.tex:423-431`)**:
For any clause set `S` with a countable Herbrand base `A(S)` (in particular, any countable clause
set `S` or any clause set over a countable language), `S` is unsatisfiable (over non-neutral
interpretations) iff every semantic tree for `S` has a finite closed semantic tree. -/
theorem unsatisfiable_iff_every_semanticTree_has_finiteClosedTree
    {L : Language.{u, v}} {V : Type w} {τ : Type t} [LinguisticTruthDomain τ]
    (S : ClauseSet L V τ) [Countable (HerbrandAtom S)] :
    UnsatisfiableClauseSetNonNeutral S ↔ ∀ T : SemanticTree S, T.IsFiniteClosedTree S := by
  constructor
  · intro hunsat T
    have hcl := T.isClosedTree_of_unsatisfiable hunsat
    exact ⟨hcl, T.konig_closedTree_finite hcl⟩
  · intro hall
    obtain ⟨T⟩ := exists_semanticTree S
    exact T.unsatisfiable_of_isClosedTree (hall T).1

end Papers.arxiv_1403_6237
