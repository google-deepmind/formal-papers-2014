module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, Naduvath Sudev, "A Study on
   Sprout Graphs", arXiv:1403.8109v1, https://arxiv.org/abs/1403.8109. Original paper copyright
   (c) 2014 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.SimpleGraph.AcyclicOrientation
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Foundations of Sprout Graphs

This module formalizes Section 2 of Johan Kok and Naduvath Sudev, *A Study on Sprout Graphs*
(`arXiv:1403.8109v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
index patterns (`IndexPattern`, `toIndexPattern`, `shiftIndexPattern`, `concatIndexPattern`,
`ofEquivFinSum`), sprout digraphs and timelines (`sproutDigraph`, `sproutMaxTime`, `sproutTimeLine`,
`sproutingDigraph`), adult and initiator vertices (`IsAdultVertex`, `IsInitiatorVertex`,
`disjointUnion_adult_initiator_count`, `exists_two_indexPatterns_tree`,
`exists_two_indexPatterns_connected`), arc/maturity weights and cut-decomposition (`arcWeight`,
`edgeWeight`, `maturityWeight`, `minMaturityWeight`, `maxMaturityWeight`,
`maturityWeight_eq_sum_cutEdgeCount`, shift invariance, disjoint-union additivity), and the
`t = 1` Hamilton-path and acyclicity results.

## Main declarations

In `Papers.arxiv_1403_8109`: `IndexPattern`, `toIndexPattern`, `shiftIndexPattern`,
`concatIndexPattern`, `ofEquivFinSum`, `sproutDigraph`, `sproutMaxTime`, `sproutTimeLine`,
`sproutingDigraph`, `IsAdultVertex`, `IsInitiatorVertex`,
`exists_adult_and_initiator_of_nontrivial`, `disjointUnion_adult_initiator_count`,
`exists_two_indexPatterns_tree`, `exists_two_indexPatterns_connected`, `arcWeight`, `edgeWeight`,
`maturityWeight`, `minMaturityWeight`, `maxMaturityWeight`, `maturityWeight_eq_sum_cutEdgeCount`,
`minMaturityWeightShifted_eq`, `maxMaturityWeightShifted_eq`, `maturityWeight_sum`,
`maturityWeight_disjointUnion`, `sproutMaxTime_comp_iso`, `sproutTimeLine_comp_iso`,
`directedPathDigraph`, `sproutingDigraph_one_iso_directedPath_iff`,
`isAcyclic_toSimpleGraphInclusive_sproutingDigraph_one`.

## Source correspondence

`main.tex` (Section 2, lines 86–192):
- `Defn-2.1` (`IndexPattern`, `toIndexPattern`, `range_toIndexPattern`, `bijOn_toIndexPattern`);
- `Defn-2.2` (`sproutDigraph`, `sproutMaxTime`, `sproutTimeLine`, `sproutTimeLine_subset_range`);
- `Defn-2.3` (`sproutingDigraph`, `sproutingDigraph_zero`, `sproutingDigraph_of_sproutMaxTime_le`,
  `sproutingDigraph_mono`);
- Adult/initiator (`IsAdultVertex`, `IsInitiatorVertex`, `isAdultVertex_of_isOrientationOf_iff`,
  `isInitiatorVertex_of_isOrientationOf_iff`);
  `prop-1.1` (`exists_adult_and_initiator_of_nontrivial`);
- `Defn-2.5` (`concatIndexPattern`, `ofEquivFinSum`, `toIndexPattern_ofEquivFinSum`);
- `Cor-1.2a` (`disjointUnion_adult_initiator_count` on `SimpleGraph.disjointUnion`);
- `Lem-2.6` (`exists_two_indexPatterns_tree`); `Cor-2.6a` (`exists_two_indexPatterns_connected`);
- `Defn-2.7` & weights (`arcWeight`, `edgeWeight`, `maturityWeight`, `maturityWeight_eq_sum_arcs`,
  `minMaturityWeight`, `maxMaturityWeight`); shift lemma (`maturityWeight_shiftIndexPattern`,
  `minMaturityWeightShifted_eq`, `maxMaturityWeightShifted_eq`);
- Union additivity (`maturityWeight_sum`, `maturityWeight_concatIndexPattern`,
  `maturityWeight_disjointUnion`, `sproutingDigraph_toSimpleGraphInclusive_le`);
- `Thm-2.12` (`directedPathDigraph`, `sproutingDigraph_one_iso_directedPath_iff`) & `t = 1`
  acyclicity (`isAcyclic_toSimpleGraphInclusive_sproutingDigraph_one`,
  `isAcyclic_toSimpleGraphStrict_sproutingDigraph_one`).

## Formalization Notes

None in Section 2.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_1403_8109

/-! ### 1. Index Patterns, Shifting, and Concatenation -/

section IndexPatterns

/-- An index pattern on a vertex type `V` is an injective map from vertices to `ℕ`. -/
abbrev IndexPattern (V : Type*) := V ↪ ℕ

/-- The standard `{1, ..., n}` index pattern induced by `f : V ≃ Fin (Fintype.card V)`. -/
def toIndexPattern {V : Type*} [Fintype V] (f : V ≃ Fin (Fintype.card V)) : IndexPattern V where
  toFun v := (f v : ℕ) + 1
  inj' _ _ h := f.injective (Fin.ext (Nat.succ.inj h))

/-- Definitional unfolding of `toIndexPattern`. -/
lemma toIndexPattern_def {V : Type*} [Fintype V] (f : V ≃ Fin (Fintype.card V)) :
    (toIndexPattern f : V → ℕ) = fun v ↦ (f v : ℕ) + 1 := rfl

/-- Evaluation of `toIndexPattern f` at a vertex `v`. -/
@[simp, grind =] theorem toIndexPattern_apply {V : Type*} [Fintype V]
    (f : V ≃ Fin (Fintype.card V)) (v : V) : toIndexPattern f v = (f v : ℕ) + 1 := rfl

/-- Distinct bijections `V ≃ Fin (Fintype.card V)` yield distinct index patterns. -/
theorem toIndexPattern_injective {V : Type*} [Fintype V] :
    Injective (toIndexPattern (V := V)) := by
  intro f₁ f₂ h; ext v
  have hv := DFunLike.congr_fun h v
  simp only [toIndexPattern_apply] at hv; exact Nat.succ.inj hv

/-- Every label assigned by `toIndexPattern f` is at least `1`. -/
theorem toIndexPattern_pos {V : Type*} [Fintype V] (f : V ≃ Fin (Fintype.card V)) (v : V) :
    1 ≤ toIndexPattern f v := Nat.succ_le_succ (Nat.zero_le _)

/-- Every label assigned by `toIndexPattern f` is at most `Fintype.card V`. -/
theorem toIndexPattern_le_card {V : Type*} [Fintype V] (f : V ≃ Fin (Fintype.card V)) (v : V) :
    toIndexPattern f v ≤ Fintype.card V := (f v).isLt

/-- The image of `toIndexPattern f` is `{1, ..., Fintype.card V}`. -/
theorem range_toIndexPattern {V : Type*} [Fintype V] (f : V ≃ Fin (Fintype.card V)) :
    Set.range (toIndexPattern f) = Set.Icc 1 (Fintype.card V) := by
  ext m; simp only [Set.mem_range, toIndexPattern_apply, Set.mem_Icc]
  refine ⟨fun ⟨v, hv⟩ ↦ hv ▸ ⟨toIndexPattern_pos f v, toIndexPattern_le_card f v⟩,
    fun ⟨h1, hm⟩ ↦ ⟨f.symm ⟨m - 1, by omega⟩, by simp only [Equiv.apply_symm_apply]; omega⟩⟩

/-- `toIndexPattern f` maps `Set.univ` bijectively onto `Set.Icc 1 (Fintype.card V)`. -/
theorem bijOn_toIndexPattern {V : Type*} [Fintype V] (f : V ≃ Fin (Fintype.card V)) :
    Set.BijOn (toIndexPattern f) Set.univ (Set.Icc 1 (Fintype.card V)) := by
  refine ⟨fun v _ ↦ ⟨toIndexPattern_pos f v, toIndexPattern_le_card f v⟩,
    fun _ _ _ _ h ↦ (toIndexPattern f).injective h, fun m hm ↦ ?_⟩
  obtain ⟨v, hv⟩ := (range_toIndexPattern f).symm ▸ hm; exact ⟨v, Set.mem_univ v, hv⟩

/-- Shift every label of an index pattern `f` upward by `k`. -/
def shiftIndexPattern {V : Type*} (f : IndexPattern V) (k : ℕ) : IndexPattern V where
  toFun v := f v + k
  inj' _ _ h := f.injective (Nat.add_right_cancel h)

/-- Definitional unfolding of `shiftIndexPattern`. -/
lemma shiftIndexPattern_def {V : Type*} (f : IndexPattern V) (k : ℕ) :
    (shiftIndexPattern f k : V → ℕ) = fun v ↦ f v + k := rfl

/-- Evaluation of `shiftIndexPattern f k` at a vertex `v`. -/
@[simp, grind =] theorem shiftIndexPattern_apply {V : Type*} (f : IndexPattern V) (k : ℕ)
    (v : V) : shiftIndexPattern f k v = f v + k := rfl

/-- Shifting an index pattern by `0` leaves it unchanged. -/
@[simp] theorem shiftIndexPattern_zero {V : Type*} (f : IndexPattern V) :
    shiftIndexPattern f 0 = f := by ext v; simp

/-- Shifting consecutively by `k₁` and `k₂` shifts by `k₁ + k₂`. -/
theorem shiftIndexPattern_add {V : Type*} (f : IndexPattern V) (k₁ k₂ : ℕ) :
    shiftIndexPattern (shiftIndexPattern f k₁) k₂ = shiftIndexPattern f (k₁ + k₂) := by
  ext v; simp [Nat.add_assoc]

/-- `shiftIndexPattern (toIndexPattern f) k` maps `Set.univ` bijectively onto
`Set.Icc (1 + k) (Fintype.card V + k)`. -/
theorem bijOn_shiftIndexPattern_toIndexPattern {V : Type*} [Fintype V]
    (f : V ≃ Fin (Fintype.card V)) (k : ℕ) :
    Set.BijOn (shiftIndexPattern (toIndexPattern f) k) Set.univ
      (Set.Icc (1 + k) (Fintype.card V + k)) := by
  refine ⟨fun v _ ↦ ⟨Nat.add_le_add_right (toIndexPattern_pos f v) k,
      Nat.add_le_add_right (toIndexPattern_le_card f v) k⟩,
    fun _ _ _ _ h ↦ (shiftIndexPattern (toIndexPattern f) k).injective h, fun m ⟨hlo, hhi⟩ ↦ ?_⟩
  obtain ⟨v, -, hv⟩ := (bijOn_toIndexPattern f).surjOn
    (show m - k ∈ Set.Icc 1 (Fintype.card V) from ⟨by omega, by omega⟩)
  exact ⟨v, Set.mem_univ v, by simp only [shiftIndexPattern_apply]; omega⟩

/-- Concatenate `f₁ : IndexPattern V` and `f₂ : IndexPattern W` by shifting `f₂` by `n`. -/
def concatIndexPattern {V W : Type*} (f₁ : IndexPattern V) (f₂ : IndexPattern W) (n : ℕ)
    (hn : ∀ v w, f₁ v ≠ f₂ w + n) : IndexPattern (V ⊕ W) where
  toFun := Sum.elim f₁ (fun w ↦ f₂ w + n)
  inj' x y h := by
    rcases x with v₁ | w₁ <;> rcases y with v₂ | w₂ <;> first
      | exact congrArg Sum.inl (f₁.injective h)
      | exact absurd h (hn v₁ w₂)
      | exact absurd h.symm (hn v₂ w₁)
      | exact congrArg Sum.inr (f₂.injective (Nat.add_right_cancel h))

/-- Definitional unfolding of `concatIndexPattern`. -/
lemma concatIndexPattern_def {V W : Type*} (f₁ : IndexPattern V) (f₂ : IndexPattern W) (n : ℕ)
    (hn : ∀ v w, f₁ v ≠ f₂ w + n) :
    (concatIndexPattern f₁ f₂ n hn : V ⊕ W → ℕ) = Sum.elim f₁ (fun w ↦ f₂ w + n) := rfl

/-- Evaluation of `concatIndexPattern` on `Sum.inl v`. -/
@[simp, grind =] theorem concatIndexPattern_inl {V W : Type*} (f₁ : IndexPattern V)
    (f₂ : IndexPattern W) (n : ℕ) (hn : ∀ v w, f₁ v ≠ f₂ w + n) (v : V) :
    concatIndexPattern f₁ f₂ n hn (Sum.inl v) = f₁ v := rfl

/-- Evaluation of `concatIndexPattern` on `Sum.inr w`. -/
@[simp, grind =] theorem concatIndexPattern_inr {V W : Type*} (f₁ : IndexPattern V)
    (f₂ : IndexPattern W) (n : ℕ) (hn : ∀ v w, f₁ v ≠ f₂ w + n) (w : W) :
    concatIndexPattern f₁ f₂ n hn (Sum.inr w) = f₂ w + n := rfl

/-- Combine bijections `f₁ : V ≃ Fin n` and `f₂ : W ≃ Fin m` into `(V ⊕ W) ≃ Fin (n + m)`. -/
def ofEquivFinSum {V W : Type*} {n m : ℕ} (f₁ : V ≃ Fin n) (f₂ : W ≃ Fin m) :
    (V ⊕ W) ≃ Fin (n + m) := (Equiv.sumCongr f₁ f₂).trans finSumFinEquiv

/-- Evaluation of `ofEquivFinSum` on `Sum.inl v`. -/
@[simp, grind =] theorem ofEquivFinSum_inl {V W : Type*} {n m : ℕ}
    (f₁ : V ≃ Fin n) (f₂ : W ≃ Fin m) (v : V) :
    ofEquivFinSum f₁ f₂ (Sum.inl v) = Fin.castAdd m (f₁ v) := rfl

/-- Evaluation of `ofEquivFinSum` on `Sum.inr w`. -/
@[simp, grind =] theorem ofEquivFinSum_inr {V W : Type*} {n m : ℕ}
    (f₁ : V ≃ Fin n) (f₂ : W ≃ Fin m) (w : W) :
    ofEquivFinSum f₁ f₂ (Sum.inr w) = Fin.natAdd n (f₂ w) := rfl

/-- `toIndexPattern` of `ofEquivFinSum f₁ f₂` equals `concatIndexPattern`. -/
theorem toIndexPattern_ofEquivFinSum {V W : Type*} [Fintype V] [Fintype W]
    (f₁ : V ≃ Fin (Fintype.card V)) (f₂ : W ≃ Fin (Fintype.card W)) :
    toIndexPattern ((ofEquivFinSum f₁ f₂).trans (finCongr Fintype.card_sum.symm)) =
      concatIndexPattern (toIndexPattern f₁) (toIndexPattern f₂) (Fintype.card V)
        (fun v w ↦ by
          have := toIndexPattern_le_card f₁ v; have := toIndexPattern_pos f₂ w; omega) := by
  ext x; cases x with | inl v => simp | inr w => simp; omega

/-- Reverse a bijection `f : V ≃ Fin n` by replacing each index `i` with `i.rev`. -/
def reverseEquivFin {V : Type*} {n : ℕ} (f : V ≃ Fin n) : V ≃ Fin n := f.trans Fin.revPerm

/-- Evaluation of `reverseEquivFin f` at `v`. -/
@[simp, grind =] theorem reverseEquivFin_apply {V : Type*} {n : ℕ} (f : V ≃ Fin n) (v : V) :
    reverseEquivFin f v = (f v).rev := rfl

/-- On at least two vertices, `reverseEquivFin f` is distinct from `f`. -/
theorem reverseEquivFin_ne_self {V : Type*} {n : ℕ} (hn : 2 ≤ n) (f : V ≃ Fin n) :
    reverseEquivFin f ≠ f := by
  intro heq; let v : V := f.symm ⟨0, by omega⟩
  have hval := congrArg Fin.val (congrArg (fun e : V ≃ Fin n ↦ e v) heq)
  simp only [reverseEquivFin_apply, Fin.val_rev, v, Equiv.apply_symm_apply] at hval; omega

/-- Reversing `f` reverses the strict label order of `toIndexPattern`. -/
theorem toIndexPattern_reverseEquivFin_lt_iff {V : Type*} [Fintype V]
    (f : V ≃ Fin (Fintype.card V)) (u v : V) :
    toIndexPattern (reverseEquivFin f) u < toIndexPattern (reverseEquivFin f) v ↔
      toIndexPattern f v < toIndexPattern f u := by
  simp only [toIndexPattern_apply, reverseEquivFin_apply, Fin.val_rev]
  have hu := (f u).isLt; have hv := (f v).isLt; omega

end IndexPatterns

/-! ### 2. Arc Weights, Sprout Digraphs, Timelines, and Sprouting Digraphs -/

section ArcWeightAndSproutDigraph

/-- The arc-weight `|f u - f v|` between vertices `u` and `v` under an index pattern `f`. -/
def arcWeight {V : Type*} (f : IndexPattern V) (u v : V) : ℕ :=
  Int.natAbs ((f u : ℤ) - (f v : ℤ))

/-- Definitional unfolding of `arcWeight`. -/
lemma arcWeight_def {V : Type*} (f : IndexPattern V) (u v : V) :
    arcWeight f u v = Int.natAbs ((f u : ℤ) - (f v : ℤ)) := rfl

/-- `arcWeight` is symmetric in its vertex arguments. -/
theorem arcWeight_symm {V : Type*} (f : IndexPattern V) (u v : V) :
    arcWeight f u v = arcWeight f v u := by
  rw [arcWeight_def, arcWeight_def, ← Int.natAbs_neg, neg_sub]

/-- Every vertex has zero `arcWeight` to itself. -/
@[simp] theorem arcWeight_self {V : Type*} (f : IndexPattern V) (v : V) :
    arcWeight f v v = 0 := by simp [arcWeight_def]

/-- When `f u ≤ f v`, `arcWeight f u v = f v - f u`. -/
theorem arcWeight_of_le {V : Type*} (f : IndexPattern V) {u v : V} (h : f u ≤ f v) :
    arcWeight f u v = f v - f u := by
  rw [arcWeight_symm, arcWeight_def]
  rcases Int.natAbs_eq ((f v : ℤ) - (f u : ℤ)) with h1 | h1 <;> omega

/-- When `f u < f v`, `arcWeight f u v = f v - f u`. -/
theorem arcWeight_of_lt {V : Type*} (f : IndexPattern V) {u v : V} (h : f u < f v) :
    arcWeight f u v = f v - f u := arcWeight_of_le f h.le

/-- Distinct vertices have positive `arcWeight` under an injective index pattern. -/
theorem arcWeight_pos_of_ne {V : Type*} (f : IndexPattern V) {u v : V} (hne : u ≠ v) :
    0 < arcWeight f u v := by
  by_contra h0
  have hzero : Int.natAbs ((f u : ℤ) - (f v : ℤ)) = 0 := by rw [← arcWeight_def]; omega
  exact hne (f.injective (by have := Int.natAbs_eq_zero.mp hzero; omega))

/-- Shifting an index pattern preserves all arc-weights. -/
@[simp] theorem arcWeight_shiftIndexPattern {V : Type*} (f : IndexPattern V) (k : ℕ)
    (u v : V) : arcWeight (shiftIndexPattern f k) u v = arcWeight f u v := by
  simp only [arcWeight_def, shiftIndexPattern_apply]; congr 1; push_cast; ring

/-- The edge-weight assigned to an unordered pair `e : Sym2 V` by an index pattern `f`. -/
def edgeWeight {V : Type*} (f : IndexPattern V) (e : Sym2 V) : ℕ :=
  Sym2.lift ⟨arcWeight f, arcWeight_symm f⟩ e

/-- Definitional unfolding of `edgeWeight`. -/
lemma edgeWeight_def {V : Type*} (f : IndexPattern V) (e : Sym2 V) :
    edgeWeight f e = Sym2.lift ⟨arcWeight f, arcWeight_symm f⟩ e := rfl

/-- Evaluation of `edgeWeight f` on `s(u, v)`. -/
@[simp, grind =] theorem edgeWeight_mk {V : Type*} (f : IndexPattern V) (u v : V) :
    edgeWeight f s(u, v) = arcWeight f u v := rfl

/-- Non-diagonal pairs have edge-weight at least `1`. -/
theorem edgeWeight_pos_of_not_isDiag {V : Type*} (f : IndexPattern V) {e : Sym2 V}
    (hne : ¬ e.IsDiag) : 1 ≤ edgeWeight f e := by
  induction e using Sym2.ind with | _ u v => exact arcWeight_pos_of_ne f (by simpa using hne)

/-- Shifting an index pattern preserves `edgeWeight` on every pair. -/
@[simp] theorem edgeWeight_shiftIndexPattern {V : Type*} (f : IndexPattern V) (k : ℕ)
    (e : Sym2 V) : edgeWeight (shiftIndexPattern f k) e = edgeWeight f e := by
  induction e using Sym2.ind with | _ u v => simp

/-- The matured sprout digraph of `G` with respect to `f`. -/
def sproutDigraph {V : Type*} (G : SimpleGraph V) (f : IndexPattern V) : Digraph V where
  Adj u v := G.Adj u v ∧ f u < f v

/-- Definitional unfolding of `sproutDigraph`. -/
lemma sproutDigraph_def {V : Type*} (G : SimpleGraph V) (f : IndexPattern V) :
    sproutDigraph G f = ⟨fun u v ↦ G.Adj u v ∧ f u < f v⟩ := rfl

/-- Adjacency characterization for `sproutDigraph`. -/
@[simp, grind =] theorem sproutDigraph_adj {V : Type*} (G : SimpleGraph V) (f : IndexPattern V)
    (u v : V) : (sproutDigraph G f).Adj u v ↔ G.Adj u v ∧ f u < f v := .rfl

/-- Decidability of adjacency in `sproutDigraph G f` when `G.Adj` is decidable. -/
instance instDecidableRelSproutDigraphAdj {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : IndexPattern V) : DecidableRel (sproutDigraph G f).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.Adj u v ∧ f u < f v))

/-- `sproutDigraph G f` is an orientation of `G`. -/
theorem sproutDigraph_isOrientationOf {V : Type*} (G : SimpleGraph V) (f : IndexPattern V) :
    (sproutDigraph G f).IsOrientationOf G :=
  (SimpleGraph.AcyclicOrientation.ofHeight G f
    (fun _ _ h ↦ lt_or_gt_of_ne (f.injective.ne h.ne))).isOrientationOf

/-- `sproutDigraph G f` is acyclic. -/
theorem sproutDigraph_isAcyclic {V : Type*} (G : SimpleGraph V) (f : IndexPattern V) :
    (sproutDigraph G f).IsAcyclic :=
  (SimpleGraph.AcyclicOrientation.ofHeight G f
    (fun _ _ h ↦ lt_or_gt_of_ne (f.injective.ne h.ne))).isAcyclic

/-- `sproutDigraph G f` is oriented (asymmetric). -/
theorem sproutDigraph_isOriented {V : Type*} (G : SimpleGraph V) (f : IndexPattern V) :
    (sproutDigraph G f).IsOriented := (sproutDigraph_isAcyclic G f).isOriented

/-- `sproutDigraph G f` is loopless. -/
theorem sproutDigraph_isLoopless {V : Type*} (G : SimpleGraph V) (f : IndexPattern V) :
    (sproutDigraph G f).IsLoopless := (sproutDigraph_isAcyclic G f).isLoopless

/-- `sproutDigraph G (toIndexPattern f)` coincides with `AcyclicOrientation.ofEquivFin G f`. -/
theorem sproutDigraph_toIndexPattern_eq_ofEquivFin {V : Type*} [Fintype V]
    (G : SimpleGraph V) (f : V ≃ Fin (Fintype.card V)) :
    sproutDigraph G (toIndexPattern f) =
      (SimpleGraph.AcyclicOrientation.ofEquivFin G f).toDigraph := by
  ext u v; simp only [sproutDigraph_adj, SimpleGraph.AcyclicOrientation.ofEquivFin_adj_iff,
    toIndexPattern_apply]
  exact and_congr_right fun _ ↦
    ⟨fun hlt ↦ Fin.lt_def.mpr (by omega), fun hlt ↦ by have := Fin.lt_def.mp hlt; omega⟩

/-- The sprout digraph of the empty graph `⊥` is `⊥`. -/
@[simp] theorem sproutDigraph_bot {V : Type*} (f : IndexPattern V) :
    sproutDigraph (⊥ : SimpleGraph V) f = ⊥ := by ext; simp

/-- `sproutDigraph` is monotone in the underlying simple graph. -/
theorem sproutDigraph_mono {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂)
    (f : IndexPattern V) : sproutDigraph G₁ f ≤ sproutDigraph G₂ f :=
  fun _ _ hadj ↦ ⟨h hadj.1, hadj.2⟩

/-- Shifting an index pattern does not change `sproutDigraph`. -/
@[simp] theorem sproutDigraph_shiftIndexPattern {V : Type*} (G : SimpleGraph V)
    (f : IndexPattern V) (k : ℕ) : sproutDigraph G (shiftIndexPattern f k) = sproutDigraph G f := by
  ext u v; simp [sproutDigraph_adj, shiftIndexPattern_apply]

/-- Reversing `f` via `reverseEquivFin` reverses all arcs of `sproutDigraph`. -/
theorem sproutDigraph_reverseEquivFin {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : V ≃ Fin (Fintype.card V)) :
    sproutDigraph G (toIndexPattern (reverseEquivFin f)) =
      (sproutDigraph G (toIndexPattern f)).reverse := by
  ext u v; simp only [sproutDigraph_adj, Digraph.reverse_adj, toIndexPattern_reverseEquivFin_lt_iff]
  exact and_congr_left fun _ ↦ G.adj_comm u v

/-- The maximum arc-weight (maturation time) among edges of `G` under `f`, or `0` if empty. -/
noncomputable def sproutMaxTime {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : IndexPattern V) : ℕ := by classical exact G.edgeFinset.sup (edgeWeight f)

/-- Definitional unfolding of `sproutMaxTime`. -/
lemma sproutMaxTime_def {V : Type*} [Fintype V] (G : SimpleGraph V) (f : IndexPattern V) :
    sproutMaxTime G f = by classical exact G.edgeFinset.sup (edgeWeight f) := rfl

/-- The empty graph `⊥` has maturation time `0`. -/
@[simp] theorem sproutMaxTime_bot {V : Type*} [Fintype V] (f : IndexPattern V) :
    sproutMaxTime (⊥ : SimpleGraph V) f = 0 := by classical simp [sproutMaxTime]

/-- Characterization of upper bounds on `sproutMaxTime G f`. -/
theorem sproutMaxTime_le_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {f : IndexPattern V}
    {m : ℕ} : sproutMaxTime G f ≤ m ↔ ∀ u v, G.Adj u v → arcWeight f u v ≤ m := by
  classical
  rw [sproutMaxTime, Finset.sup_le_iff]
  exact ⟨fun h u v huv ↦ h s(u, v) (G.mem_edgeFinset.mpr huv),
    fun h e he ↦ by induction e using Sym2.ind with | _ u v => exact h u v (G.mem_edgeFinset.mp he)⟩

/-- Every edge of `G` has `arcWeight` at most `sproutMaxTime G f`. -/
theorem arcWeight_le_sproutMaxTime {V : Type*} [Fintype V] {G : SimpleGraph V}
    {f : IndexPattern V} {u v : V} (huv : G.Adj u v) :
    arcWeight f u v ≤ sproutMaxTime G f := sproutMaxTime_le_iff.mp le_rfl u v huv

/-- Every arc `(u, v)` of `sproutDigraph G f` has `f v - f u ≤ sproutMaxTime G f`. -/
theorem sub_le_sproutMaxTime {V : Type*} [Fintype V] {G : SimpleGraph V} {f : IndexPattern V}
    {u v : V} (huv : (sproutDigraph G f).Adj u v) : f v - f u ≤ sproutMaxTime G f :=
  arcWeight_of_lt f huv.2 ▸ arcWeight_le_sproutMaxTime huv.1

/-- Shifting an index pattern preserves `sproutMaxTime`. -/
@[simp] theorem sproutMaxTime_shiftIndexPattern {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : IndexPattern V) (k : ℕ) :
    sproutMaxTime G (shiftIndexPattern f k) = sproutMaxTime G f := by
  classical simp only [sproutMaxTime]; congr 1; ext e; exact edgeWeight_shiftIndexPattern f k e

/-- For `toIndexPattern f`, `sproutMaxTime G (toIndexPattern f) ≤ Fintype.card V - 1`. -/
theorem sproutMaxTime_le_card_sub_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : V ≃ Fin (Fintype.card V)) :
    sproutMaxTime G (toIndexPattern f) ≤ Fintype.card V - 1 := by
  rw [sproutMaxTime_le_iff]; intro u v _; rw [arcWeight_def]
  have := (f u).isLt; have := (f v).isLt; simp only [toIndexPattern_apply]; omega

/-- If `G ≠ ⊥`, some directed arc of `sproutDigraph G f` attains `sproutMaxTime G f`. -/
theorem exists_adj_eq_sproutMaxTime {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hne : G ≠ ⊥) (f : IndexPattern V) :
    ∃ u v : V, (sproutDigraph G f).Adj u v ∧ f v - f u = sproutMaxTime G f := by
  classical
  have hne_edge : G.edgeFinset.Nonempty := by_contra fun hemp ↦ hne <| by
    rw [Finset.not_nonempty_iff_eq_empty] at hemp; ext u v
    exact ⟨fun h ↦ absurd (hemp ▸ G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr h))
      (Finset.notMem_empty _), False.elim⟩
  obtain ⟨e, he, hsup⟩ := Finset.exists_mem_eq_sup G.edgeFinset hne_edge (edgeWeight f)
  have hs : G.edgeFinset.sup (edgeWeight f) = sproutMaxTime G f := rfl
  induction e using Sym2.ind with | _ u v =>
  have huv := G.mem_edgeFinset.mp he
  rcases lt_or_gt_of_ne (f.injective.ne huv.ne) with hlt | hgt
  · exact ⟨u, v, ⟨huv, hlt⟩, by rw [← arcWeight_of_lt f hlt, ← edgeWeight_mk f u v, ← hsup, hs]⟩
  · exact ⟨v, u, ⟨huv.symm, hgt⟩,
      by rw [← arcWeight_of_lt f hgt, arcWeight_symm, ← edgeWeight_mk f u v, ← hsup, hs]⟩

/-- The finite sprouting timeline `{0, 1, ..., sproutMaxTime G f}` associated to `G` and `f`. -/
noncomputable def sproutTimeLine {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : IndexPattern V) : Finset ℕ := Finset.range (sproutMaxTime G f + 1)

/-- Definitional unfolding of `sproutTimeLine`. -/
lemma sproutTimeLine_def {V : Type*} [Fintype V] (G : SimpleGraph V) (f : IndexPattern V) :
    sproutTimeLine G f = Finset.range (sproutMaxTime G f + 1) := rfl

/-- Membership characterization for `sproutTimeLine`. -/
@[simp, grind =] theorem mem_sproutTimeLine_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : IndexPattern V) (t : ℕ) : t ∈ sproutTimeLine G f ↔ t ≤ sproutMaxTime G f := by
  rw [sproutTimeLine_def, Finset.mem_range, Nat.lt_succ_iff]

/-- `0` always belongs to `sproutTimeLine G f`. -/
theorem zero_mem_sproutTimeLine {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : IndexPattern V) : 0 ∈ sproutTimeLine G f :=
  (mem_sproutTimeLine_iff G f 0).mpr (Nat.zero_le _)

/-- `sproutMaxTime G f` always belongs to `sproutTimeLine G f`. -/
theorem sproutMaxTime_mem_sproutTimeLine {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : IndexPattern V) : sproutMaxTime G f ∈ sproutTimeLine G f :=
  (mem_sproutTimeLine_iff G f (sproutMaxTime G f)).mpr le_rfl

/-- Shifting an index pattern preserves `sproutTimeLine`. -/
@[simp] theorem sproutTimeLine_shiftIndexPattern {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : IndexPattern V) (k : ℕ) :
    sproutTimeLine G (shiftIndexPattern f k) = sproutTimeLine G f := by simp [sproutTimeLine_def]

/-- `sproutTimeLine G (toIndexPattern f) ⊆ Finset.range (Fintype.card V)` when nonempty. -/
theorem sproutTimeLine_subset_range {V : Type*} [Fintype V] (hn : 1 ≤ Fintype.card V)
    (G : SimpleGraph V) (f : V ≃ Fin (Fintype.card V)) :
    sproutTimeLine G (toIndexPattern f) ⊆ Finset.range (Fintype.card V) := fun t ht ↦ by
  rw [mem_sproutTimeLine_iff] at ht
  have := sproutMaxTime_le_card_sub_one G f; rw [Finset.mem_range]; omega

/-- The `k`-stage sprouting digraph of `G` under `f` (arcs with `f v - f u ≤ k`). -/
def sproutingDigraph {V : Type*} (G : SimpleGraph V) (f : IndexPattern V) (k : ℕ) :
    Digraph V where Adj u v := G.Adj u v ∧ f u < f v ∧ f v - f u ≤ k

/-- Definitional unfolding of `sproutingDigraph`. -/
lemma sproutingDigraph_def {V : Type*} (G : SimpleGraph V) (f : IndexPattern V) (k : ℕ) :
    sproutingDigraph G f k = ⟨fun u v ↦ G.Adj u v ∧ f u < f v ∧ f v - f u ≤ k⟩ := rfl

/-- Adjacency characterization for `sproutingDigraph`. -/
@[simp, grind =] theorem sproutingDigraph_adj {V : Type*} (G : SimpleGraph V) (f : IndexPattern V)
    (k : ℕ) (u v : V) :
    (sproutingDigraph G f k).Adj u v ↔ G.Adj u v ∧ f u < f v ∧ f v - f u ≤ k := .rfl

/-- Decidability of adjacency in `sproutingDigraph G f k` when `G.Adj` is decidable. -/
instance instDecidableRelSproutingDigraphAdj {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : IndexPattern V) (k : ℕ) : DecidableRel (sproutingDigraph G f k).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.Adj u v ∧ f u < f v ∧ f v - f u ≤ k))

/-- Every sprouting stage `sproutingDigraph G f k` is a subdigraph of `sproutDigraph G f`. -/
theorem sproutingDigraph_le_sproutDigraph {V : Type*} (G : SimpleGraph V) (f : IndexPattern V)
    (k : ℕ) : sproutingDigraph G f k ≤ sproutDigraph G f := fun _ _ h ↦ ⟨h.1, h.2.1⟩

/-- Every sprouting stage `sproutingDigraph G f k` is acyclic. -/
theorem sproutingDigraph_isAcyclic {V : Type*} (G : SimpleGraph V) (f : IndexPattern V) (k : ℕ) :
    (sproutingDigraph G f k).IsAcyclic :=
  (sproutDigraph_isAcyclic G f).anti (sproutingDigraph_le_sproutDigraph G f k)

/-- Every sprouting stage `sproutingDigraph G f k` is oriented (asymmetric). -/
theorem sproutingDigraph_isOriented {V : Type*} (G : SimpleGraph V) (f : IndexPattern V) (k : ℕ) :
    (sproutingDigraph G f k).IsOriented := (sproutingDigraph_isAcyclic G f k).isOriented

/-- At `t = 0`, no arcs have matured: `sproutingDigraph G f 0 = ⊥`. -/
@[simp] theorem sproutingDigraph_zero {V : Type*} (G : SimpleGraph V) (f : IndexPattern V) :
    sproutingDigraph G f 0 = ⊥ := by
  ext u v; simp only [sproutingDigraph_adj, Digraph.bot_adj, iff_false, not_and]
  exact fun _ _ _ ↦ by omega

/-- Once `sproutMaxTime G f ≤ k`, `sproutingDigraph G f k = sproutDigraph G f`. -/
theorem sproutingDigraph_of_sproutMaxTime_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {f : IndexPattern V} {k : ℕ} (hk : sproutMaxTime G f ≤ k) :
    sproutingDigraph G f k = sproutDigraph G f := by
  ext u v; simp only [sproutingDigraph_adj, sproutDigraph_adj]
  exact ⟨fun h ↦ ⟨h.1, h.2.1⟩,
    fun h ↦ ⟨h.1, h.2, (sub_le_sproutMaxTime ((sproutDigraph_adj G f u v).mpr h)).trans hk⟩⟩

/-- `sproutingDigraph` is monotone in the time bound `k`. -/
theorem sproutingDigraph_mono {V : Type*} (G : SimpleGraph V) (f : IndexPattern V)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : sproutingDigraph G f k₁ ≤ sproutingDigraph G f k₂ :=
  fun _ _ h ↦ ⟨h.1, h.2.1, h.2.2.trans hk⟩

/-- `sproutingDigraph` is monotone in the underlying simple graph `G`. -/
theorem sproutingDigraph_mono_graph {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂)
    (f : IndexPattern V) (k : ℕ) : sproutingDigraph G₁ f k ≤ sproutingDigraph G₂ f k :=
  fun _ _ hadj ↦ ⟨h hadj.1, hadj.2⟩

/-- Shifting an index pattern preserves `sproutingDigraph`. -/
@[simp] theorem sproutingDigraph_shiftIndexPattern {V : Type*} (G : SimpleGraph V)
    (f : IndexPattern V) (c k : ℕ) :
    sproutingDigraph G (shiftIndexPattern f c) k = sproutingDigraph G f k := by
  ext u v; simp only [sproutingDigraph_adj, shiftIndexPattern_apply]
  refine and_congr_right fun _ ↦ ?_; omega

/-- The inclusive underlying simple graph of `sproutingDigraph G f k` is a subgraph of `G`. -/
theorem sproutingDigraph_toSimpleGraphInclusive_le {V : Type*} (G : SimpleGraph V)
    (f : IndexPattern V) (k : ℕ) : (sproutingDigraph G f k).toSimpleGraphInclusive ≤ G :=
  fun _ _ huv ↦ huv.2.elim (fun h ↦ h.1) (fun h ↦ h.1.symm)

/-- Because `sproutingDigraph G f k` is oriented, its strict underlying simple graph is `⊥`. -/
@[simp] theorem sproutingDigraph_toSimpleGraphStrict_eq_bot {V : Type*} (G : SimpleGraph V)
    (f : IndexPattern V) (k : ℕ) : (sproutingDigraph G f k).toSimpleGraphStrict = ⊥ := by
  ext u v; simp only [Digraph.toSimpleGraphStrict, SimpleGraph.bot_adj, iff_false, not_and]
  intro _ h1 h2; exact (sproutingDigraph_isOriented G f k).not_adj_symm h1 h2

/-- The strict underlying simple graph of `sproutingDigraph G f k` is a subgraph of `G`. -/
theorem sproutingDigraph_toSimpleGraphStrict_le {V : Type*} (G : SimpleGraph V)
    (f : IndexPattern V) (k : ℕ) : (sproutingDigraph G f k).toSimpleGraphStrict ≤ G := by
  rw [sproutingDigraph_toSimpleGraphStrict_eq_bot]; exact bot_le

end ArcWeightAndSproutDigraph

/-! ### 3. Adult and Initiator Vertices -/

section AdultAndInitiatorVertices

/-- A vertex `v` in a finite digraph `D` is an *adult vertex* if
`D.inDegree v + D.outDegree v = D.inDegree v` (equivalently, `D.outDegree v = 0`). -/
def IsAdultVertex {V : Type*} [Fintype V] (D : Digraph V) (v : V) : Prop :=
  D.inDegree v + D.outDegree v = D.inDegree v

/-- Definitional unfolding of `IsAdultVertex`. -/
lemma isAdultVertex_def {V : Type*} [Fintype V] (D : Digraph V) (v : V) :
    IsAdultVertex D v = (D.inDegree v + D.outDegree v = D.inDegree v) := rfl

/-- A vertex is an adult vertex iff its outdegree is zero. -/
theorem isAdultVertex_iff_outDegree_eq_zero {V : Type*} [Fintype V] {D : Digraph V} {v : V} :
    IsAdultVertex D v ↔ D.outDegree v = 0 := by rw [isAdultVertex_def]; omega

/-- A vertex is an adult vertex iff it is a sink in `D`. -/
theorem isAdultVertex_iff_isSink {V : Type*} [Fintype V] {D : Digraph V} {v : V} :
    IsAdultVertex D v ↔ D.IsSink v :=
  isAdultVertex_iff_outDegree_eq_zero.trans Digraph.isSink_iff_outDegree_eq_zero.symm

/-- In any orientation `D` of `G`, `v` is an adult vertex iff `G.degree v = D.inDegree v`. -/
theorem isAdultVertex_of_isOrientationOf_iff {V : Type*} [Fintype V] {D : Digraph V}
    {G : SimpleGraph V} [DecidableRel G.Adj] (hD : D.IsOrientationOf G) (v : V) :
    IsAdultVertex D v ↔ G.degree v = D.inDegree v := by
  rw [isAdultVertex_def, ← hD.outDegree_add_inDegree v, Nat.add_comm, eq_comm]

/-- Digraph isomorphisms preserve and reflect adult vertices. -/
theorem Iso.isAdultVertex_iff {V W : Type*} [Fintype V] [Fintype W] {D : Digraph V}
    {E : Digraph W} (φ : D.Iso E) {v : V} : IsAdultVertex E (φ v) ↔ IsAdultVertex D v := by
  simp only [isAdultVertex_iff_isSink, Digraph.Iso.isSink_iff φ]

/-- A vertex `v` in a finite digraph `D` is an *initiator vertex* if
`D.inDegree v + D.outDegree v = D.outDegree v` (equivalently, `D.inDegree v = 0`). -/
def IsInitiatorVertex {V : Type*} [Fintype V] (D : Digraph V) (v : V) : Prop :=
  D.inDegree v + D.outDegree v = D.outDegree v

/-- Definitional unfolding of `IsInitiatorVertex`. -/
lemma isInitiatorVertex_def {V : Type*} [Fintype V] (D : Digraph V) (v : V) :
    IsInitiatorVertex D v = (D.inDegree v + D.outDegree v = D.outDegree v) := rfl

/-- A vertex is an initiator vertex iff its indegree is zero. -/
theorem isInitiatorVertex_iff_inDegree_eq_zero {V : Type*} [Fintype V] {D : Digraph V} {v : V} :
    IsInitiatorVertex D v ↔ D.inDegree v = 0 := by rw [isInitiatorVertex_def]; omega

/-- A vertex is an initiator vertex iff it is a source in `D`. -/
theorem isInitiatorVertex_iff_isSource {V : Type*} [Fintype V] {D : Digraph V} {v : V} :
    IsInitiatorVertex D v ↔ D.IsSource v :=
  isInitiatorVertex_iff_inDegree_eq_zero.trans Digraph.isSource_iff_inDegree_eq_zero.symm

/-- In any orientation `D` of `G`, `v` is an initiator vertex iff `G.degree v = D.outDegree v`. -/
theorem isInitiatorVertex_of_isOrientationOf_iff {V : Type*} [Fintype V] {D : Digraph V}
    {G : SimpleGraph V} [DecidableRel G.Adj] (hD : D.IsOrientationOf G) (v : V) :
    IsInitiatorVertex D v ↔ G.degree v = D.outDegree v := by
  rw [isInitiatorVertex_def, ← hD.outDegree_add_inDegree v, Nat.add_comm, eq_comm]

/-- Digraph isomorphisms preserve and reflect initiator vertices. -/
theorem Iso.isInitiatorVertex_iff {V W : Type*} [Fintype V] [Fintype W] {D : Digraph V}
    {E : Digraph W} (φ : D.Iso E) {v : V} :
    IsInitiatorVertex E (φ v) ↔ IsInitiatorVertex D v := by
  simp only [isInitiatorVertex_iff_isSource, Digraph.Iso.isSource_iff φ]

/-- A vertex is an adult vertex in `D.reverse` iff it is an initiator vertex in `D`. -/
@[simp] theorem isAdultVertex_reverse_iff {V : Type*} [Fintype V] {D : Digraph V} {v : V} :
    IsAdultVertex D.reverse v ↔ IsInitiatorVertex D v := by
  simp only [isAdultVertex_iff_isSink, isInitiatorVertex_iff_isSource, Digraph.isSink_reverse_iff]

/-- A vertex is an initiator vertex in `D.reverse` iff it is an adult vertex in `D`. -/
@[simp] theorem isInitiatorVertex_reverse_iff {V : Type*} [Fintype V] {D : Digraph V} {v : V} :
    IsInitiatorVertex D.reverse v ↔ IsAdultVertex D v := by
  simp only [isInitiatorVertex_iff_isSource, isAdultVertex_iff_isSink, Digraph.isSource_reverse_iff]

/-- The finset of adult vertices of a finite digraph `D`. -/
noncomputable def adultVertices {V : Type*} [Fintype V] (D : Digraph V) : Finset V := by
  classical exact Finset.univ.filter (IsAdultVertex D)

/-- Membership characterization for `adultVertices`. -/
@[simp, grind =] theorem mem_adultVertices_iff {V : Type*} [Fintype V] {D : Digraph V} {v : V} :
    v ∈ adultVertices D ↔ IsAdultVertex D v := by classical simp [adultVertices]

/-- `(adultVertices D).card = {v | IsAdultVertex D v}.ncard`. -/
theorem card_adultVertices_eq_ncard {V : Type*} [Fintype V] (D : Digraph V) :
    (adultVertices D).card = {v | IsAdultVertex D v}.ncard := by
  rw [← Set.ncard_coe_finset]; congr 1; ext v; simp

/-- The finset of initiator vertices of a finite digraph `D`. -/
noncomputable def initiatorVertices {V : Type*} [Fintype V] (D : Digraph V) : Finset V := by
  classical exact Finset.univ.filter (IsInitiatorVertex D)

/-- Membership characterization for `initiatorVertices`. -/
@[simp, grind =] theorem mem_initiatorVertices_iff {V : Type*} [Fintype V] {D : Digraph V}
    {v : V} : v ∈ initiatorVertices D ↔ IsInitiatorVertex D v := by
  classical simp [initiatorVertices]

/-- `(initiatorVertices D).card = {v | IsInitiatorVertex D v}.ncard`. -/
theorem card_initiatorVertices_eq_ncard {V : Type*} [Fintype V] (D : Digraph V) :
    (initiatorVertices D).card = {v | IsInitiatorVertex D v}.ncard := by
  rw [← Set.ncard_coe_finset]; congr 1; ext v; simp

/-- In `sproutDigraph G (toIndexPattern f)` on a nonempty graph, `f.symm ⟨Fintype.card V - 1, _⟩`
is always an adult vertex. -/
theorem isAdultVertex_toIndexPattern_last {V : Type*} [Fintype V] (hn : 1 ≤ Fintype.card V)
    (G : SimpleGraph V) (f : V ≃ Fin (Fintype.card V)) :
    IsAdultVertex (sproutDigraph G (toIndexPattern f)) (f.symm ⟨Fintype.card V - 1, by omega⟩) := by
  rw [isAdultVertex_iff_isSink, Digraph.isSink_iff]; intro w hadj
  have := hadj.2; have := toIndexPattern_le_card f w
  simp only [toIndexPattern_apply, Equiv.apply_symm_apply] at *; omega

/-- In `sproutDigraph G (toIndexPattern f)` on a nonempty graph, `f.symm ⟨0, _⟩` is an initiator. -/
theorem isInitiatorVertex_toIndexPattern_zero {V : Type*} [Fintype V] (hn : 1 ≤ Fintype.card V)
    (G : SimpleGraph V) (f : V ≃ Fin (Fintype.card V)) :
    IsInitiatorVertex (sproutDigraph G (toIndexPattern f)) (f.symm ⟨0, by omega⟩) := by
  rw [isInitiatorVertex_iff_isSource, Digraph.isSource_iff]; intro u hadj
  have := hadj.2; have := toIndexPattern_pos f u
  simp only [toIndexPattern_apply, Equiv.apply_symm_apply] at *; omega

/-- Every sprout digraph on a finite nonempty vertex set has an adult and an initiator vertex. -/
theorem exists_adult_and_initiator_of_nonempty {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (f : IndexPattern V) :
    (∃ a : V, IsAdultVertex (sproutDigraph G f) a) ∧
      ∃ b : V, IsInitiatorVertex (sproutDigraph G f) b :=
  let ⟨a, ha⟩ := (sproutDigraph_isAcyclic G f).exists_isSink
  let ⟨b, hb⟩ := (sproutDigraph_isAcyclic G f).exists_isSource
  ⟨⟨a, isAdultVertex_iff_isSink.mpr ha⟩, ⟨b, isInitiatorVertex_iff_isSource.mpr hb⟩⟩

/-- On a graph with at least two vertices, `sproutDigraph G (toIndexPattern f)` has distinct adult
and initiator vertices. -/
theorem exists_adult_and_initiator_of_nontrivial {V : Type*} [Fintype V] (hn : 2 ≤ Fintype.card V)
    (G : SimpleGraph V) (f : V ≃ Fin (Fintype.card V)) :
    ∃ a b : V, a ≠ b ∧ IsAdultVertex (sproutDigraph G (toIndexPattern f)) a ∧
      IsInitiatorVertex (sproutDigraph G (toIndexPattern f)) b := by
  refine ⟨f.symm ⟨Fintype.card V - 1, by omega⟩, f.symm ⟨0, by omega⟩, fun heq ↦ ?_,
    isAdultVertex_toIndexPattern_last (by omega) G f,
    isInitiatorVertex_toIndexPattern_zero (by omega) G f⟩
  have hval := congrArg Fin.val (f.symm.injective heq); simp only at hval; omega

/-- Every sprout digraph of a disjoint union of `k` nonempty finite graphs has at least `k`
adult vertices and at least `k` initiator vertices under any index pattern. -/
theorem disjointUnion_adult_initiator_count {k : ℕ} {V : Fin k → Type*}
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
    (G : ∀ i, SimpleGraph (V i)) (f : IndexPattern (Σ i, V i)) :
    k ≤ (adultVertices (sproutDigraph (SimpleGraph.disjointUnion G) f)).card ∧
      k ≤ (initiatorVertices (sproutDigraph (SimpleGraph.disjointUnion G) f)).card := by
  let fi : ∀ i : Fin k, IndexPattern (V i) :=
    fun i ↦ ⟨fun v ↦ f ⟨i, v⟩, fun _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp (f.injective h)).2⟩
  have hcount : ∀ (S : Finset (Σ i, V i)) (h : ∀ i : Fin k, ∃ v : V i, (⟨i, v⟩ : Σ j, V j) ∈ S),
      k ≤ S.card := fun S h ↦ by
    choose c hc using h
    calc k = (Finset.univ.map ⟨fun i ↦ ⟨i, c i⟩, fun _ _ e ↦ (Sigma.ext_iff.mp e).1⟩).card := by
          simp
      _ ≤ S.card := Finset.card_le_card fun _ hx ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx; exact hc i
  refine ⟨hcount _ fun i ↦ ?_, hcount _ fun i ↦ ?_⟩
  · obtain ⟨a, ha⟩ := (exists_adult_and_initiator_of_nonempty (G i) (fi i)).1
    refine ⟨a, mem_adultVertices_iff.mpr (isAdultVertex_iff_isSink.mpr (Digraph.isSink_iff.mpr ?_))⟩
    rintro ⟨j, w⟩ ⟨hadj_u, hlt⟩
    obtain ⟨h, hadj⟩ := (SimpleGraph.disjointUnion_adj G _ _).mp hadj_u
    dsimp only at h hadj; cases h; exact (isAdultVertex_iff_isSink.mp ha) w ⟨hadj, hlt⟩
  · obtain ⟨b, hb⟩ := (exists_adult_and_initiator_of_nonempty (G i) (fi i)).2
    refine ⟨b, mem_initiatorVertices_iff.mpr
      (isInitiatorVertex_iff_isSource.mpr (Digraph.isSource_iff.mpr ?_))⟩
    rintro ⟨j, u⟩ ⟨hadj_u, hlt⟩
    obtain ⟨h, hadj⟩ := (SimpleGraph.disjointUnion_adj G _ _).mp hadj_u
    dsimp only at h hadj; cases h; exact (isInitiatorVertex_iff_isSource.mp hb) u ⟨hadj, hlt⟩

/-- Every finite connected graph on at least two vertices admits two distinct standard index
patterns: one with a unique adult vertex, and another with a unique initiator vertex. -/
theorem exists_two_indexPatterns_connected {V : Type*} [Fintype V] (hn : 2 ≤ Fintype.card V)
    {G : SimpleGraph V} (hG : G.Connected) :
    ∃ f₁ f₂ : V ≃ Fin (Fintype.card V), f₁ ≠ f₂ ∧
      (∃! v : V, IsAdultVertex (sproutDigraph G (toIndexPattern f₁)) v) ∧
      (∃! u : V, IsInitiatorVertex (sproutDigraph G (toIndexPattern f₂)) u) := by
  classical
  have : Nonempty V := hG.nonempty; obtain ⟨r⟩ := hG.nonempty
  let e := Fintype.equivFin V
  let key : V ↪ ℕᵒᵈ ×ₗ Fin (Fintype.card V) :=
    ⟨fun v ↦ toLex (OrderDual.toDual (G.dist r v), e v),
      fun _ _ h ↦ e.injective (congrArg (fun p : ℕᵒᵈ ×ₗ Fin (Fintype.card V) ↦ (ofLex p).2) h)⟩
  let S := Finset.univ.map key
  have hcard : S.card = Fintype.card V := by simp [S]
  let g : V → Fin (Fintype.card V) :=
    fun v ↦ (S.orderIsoOfFin hcard).symm ⟨key v, Finset.mem_map_of_mem key (Finset.mem_univ v)⟩
  have hbij : Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨fun _ _ huv ↦
      key.injective (congrArg Subtype.val ((S.orderIsoOfFin hcard).symm.injective huv)), by simp⟩
  let f₁ : V ≃ Fin (Fintype.card V) := Equiv.ofBijective g hbij
  have hf₁_lt : ∀ {u v : V}, G.dist r v < G.dist r u → f₁ u < f₁ v := fun hdist ↦ by
    change (S.orderIsoOfFin hcard).symm ⟨key _, _⟩ < (S.orderIsoOfFin hcard).symm ⟨key _, _⟩
    rw [OrderIso.lt_iff_lt, Subtype.mk_lt_mk]; exact Prod.Lex.lt_iff.mpr (.inl hdist)
  have huniq_adult : ∃! v : V, IsAdultVertex (sproutDigraph G (toIndexPattern f₁)) v := by
    refine ⟨r, ?_, ?_⟩
    · dsimp only; rw [isAdultVertex_iff_isSink, Digraph.isSink_iff]; intro w hadj
      have hlt : (f₁ w : ℕ) < (f₁ r : ℕ) :=
        Fin.lt_def.mp (hf₁_lt (by simpa using hG.pos_dist_of_ne hadj.1.ne))
      have hgt : toIndexPattern f₁ r < toIndexPattern f₁ w := hadj.2
      simp only [toIndexPattern_apply] at hgt; omega
    · intro v hv; by_contra hne
      obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v r
      have hnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hne
      have hdist_le : G.dist r p.snd ≤ p.tail.length :=
        SimpleGraph.dist_comm (G := G) ▸ SimpleGraph.dist_le p.tail
      have htail_len := p.length_tail_add_one hnil
      have hdist_lt : G.dist r p.snd < G.dist r v := by
        have hcomm : G.dist r v = G.dist v r := SimpleGraph.dist_comm; omega
      have hflt : (f₁ v : ℕ) < (f₁ p.snd : ℕ) := Fin.lt_def.mp (hf₁_lt hdist_lt)
      exact (isAdultVertex_iff_isSink.mp hv) p.snd
        ⟨p.adj_snd hnil, by rw [toIndexPattern_apply, toIndexPattern_apply]; omega⟩
  refine ⟨f₁, reverseEquivFin f₁, (reverseEquivFin_ne_self hn f₁).symm, huniq_adult, ?_⟩
  simpa only [sproutDigraph_reverseEquivFin, isInitiatorVertex_reverse_iff] using huniq_adult

/-- Every finite tree on at least two vertices admits two distinct standard index patterns: one
with a unique adult vertex, and another with a unique initiator vertex. -/
theorem exists_two_indexPatterns_tree {V : Type*} [Fintype V] (hn : 2 ≤ Fintype.card V)
    {T : SimpleGraph V} (hT : T.IsTree) :
    ∃ f₁ f₂ : V ≃ Fin (Fintype.card V), f₁ ≠ f₂ ∧
      (∃! v : V, IsAdultVertex (sproutDigraph T (toIndexPattern f₁)) v) ∧
      (∃! u : V, IsInitiatorVertex (sproutDigraph T (toIndexPattern f₂)) u) :=
  exists_two_indexPatterns_connected hn hT.connected

end AdultAndInitiatorVertices

/-! ### 4. Maturity Weight, Cut-Decomposition, Shift Invariance, and Additivity -/

section MaturityWeightAndCutDecomposition

/-- The maturity weight of a sprout digraph of `G` under `f`: the sum of `edgeWeight f e` over
all edges `e` of `G`. -/
noncomputable def maturityWeight {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : IndexPattern V) : ℕ := by classical exact ∑ e ∈ G.edgeFinset, edgeWeight f e

/-- Definitional unfolding of `maturityWeight`. -/
lemma maturityWeight_def {V : Type*} [Fintype V] (G : SimpleGraph V) (f : IndexPattern V) :
    maturityWeight G f = by classical exact ∑ e ∈ G.edgeFinset, edgeWeight f e := rfl

/-- When `G.Adj` is decidable, `maturityWeight G f = ∑ e ∈ G.edgeFinset, edgeWeight f e`. -/
theorem maturityWeight_eq_sum_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : IndexPattern V) :
    maturityWeight G f = ∑ e ∈ G.edgeFinset, edgeWeight f e := by
  rw [maturityWeight_def]; exact Finset.sum_congr (by ext e; simp) fun _ _ ↦ rfl

/-- Arc-sum formulation of `maturityWeight`: summing `f p.2 - f p.1` over directed arcs of
`sproutDigraph G f`. -/
theorem maturityWeight_eq_sum_arcs {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : IndexPattern V) :
    maturityWeight G f =
      ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ (sproutDigraph G f).Adj p.1 p.2),
        (f p.2 - f p.1) := by
  classical
  rw [maturityWeight_eq_sum_edgeFinset]; symm
  refine Finset.sum_bij (fun p _ ↦ s(p.1, p.2))
    (fun p hp ↦ G.mem_edgeFinset.mpr ((Finset.mem_filter.mp hp).2.1))
    (fun p₁ hp₁ p₂ hp₂ heq ↦ by
      rw [Finset.mem_filter, sproutDigraph_adj] at hp₁ hp₂
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · have := hp₁.2.2; have := hp₂.2.2; rw [h1, h2] at *; omega)
    (fun e he ↦ by
      induction e using Sym2.ind with | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp he
      rcases lt_or_gt_of_ne (f.injective.ne huv.ne) with h | h
      · exact ⟨(u, v), by simp [huv, h], rfl⟩
      · exact ⟨(v, u), by simp [huv.symm, h], Sym2.eq_swap⟩)
    (fun p hp ↦ by
      rw [Finset.mem_filter, sproutDigraph_adj] at hp
      rw [edgeWeight_mk, arcWeight_of_lt f hp.2.2])

/-- The empty graph `⊥` has maturity weight `0`. -/
@[simp] theorem maturityWeight_bot {V : Type*} [Fintype V] (f : IndexPattern V) :
    maturityWeight (⊥ : SimpleGraph V) f = 0 := by classical simp [maturityWeight]

/-- `maturityWeight` is monotone in the underlying graph `G`. -/
theorem maturityWeight_mono {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂)
    (f : IndexPattern V) : maturityWeight G₁ f ≤ maturityWeight G₂ f := by
  classical
  rw [maturityWeight_eq_sum_edgeFinset, maturityWeight_eq_sum_edgeFinset]
  exact Finset.sum_le_sum_of_subset (SimpleGraph.edgeFinset_mono h)

/-- Pulling back `maturityWeight` along a graph isomorphism `φ : G ≃g H`. -/
theorem maturityWeight_comp_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (f : IndexPattern W) :
    maturityWeight G (φ.toEquiv.toEmbedding.trans f) = maturityWeight H f := by
  classical
  rw [maturityWeight_eq_sum_edgeFinset, maturityWeight_eq_sum_edgeFinset]
  refine Finset.sum_bij (fun e _ ↦ Sym2.map φ e)
    (fun e he ↦ by
      induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at he ⊢; exact φ.map_rel_iff.mpr he)
    (fun _ _ _ _ heq ↦ Sym2.map.injective φ.injective heq)
    (fun e he ↦ by
      induction e using Sym2.ind with | _ x y =>
      rw [SimpleGraph.mem_edgeFinset] at he
      exact ⟨s(φ.symm x, φ.symm y),
        SimpleGraph.mem_edgeFinset.mpr (φ.map_rel_iff.mp (by simpa using he)), by simp⟩)
    (fun e _ ↦ by induction e using Sym2.ind with | _ u v => simp [edgeWeight_mk, arcWeight_def])

/-- Pulling back `sproutMaxTime` along a graph isomorphism `φ : G ≃g H`. -/
theorem sproutMaxTime_comp_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (f : IndexPattern W) :
    sproutMaxTime G (φ.toEquiv.toEmbedding.trans f) = sproutMaxTime H f := by
  classical
  simp only [sproutMaxTime]
  refine le_antisymm (Finset.sup_le fun e he ↦ ?_) (Finset.sup_le fun e he ↦ ?_)
  · induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    have hφ : s(φ u, φ v) ∈ H.edgeFinset :=
      SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet (G := H)).mpr (φ.map_rel_iff.mpr he))
    exact (Finset.le_sup (f := edgeWeight f) hφ).trans_eq' (by simp [edgeWeight_mk, arcWeight_def])
  · induction e using Sym2.ind with | _ x y =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    have hφ : s(φ.symm x, φ.symm y) ∈ G.edgeFinset :=
      SimpleGraph.mem_edgeFinset.mpr
        ((SimpleGraph.mem_edgeSet (G := G)).mpr (φ.map_rel_iff.mp (by simpa using he)))
    exact (Finset.le_sup (f := edgeWeight (φ.toEquiv.toEmbedding.trans f)) hφ).trans_eq'
      (by simp [edgeWeight_mk, arcWeight_def])

/-- Pulling back `sproutTimeLine` along a graph isomorphism `φ : G ≃g H`. -/
theorem sproutTimeLine_comp_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (f : IndexPattern W) :
    sproutTimeLine G (φ.toEquiv.toEmbedding.trans f) = sproutTimeLine H f := by
  simp [sproutTimeLine_def, sproutMaxTime_comp_iso]

/-- **Shift Lemma (single pattern)**: shifting an index pattern preserves `maturityWeight`. -/
@[simp] theorem maturityWeight_shiftIndexPattern {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : IndexPattern V) (k : ℕ) :
    maturityWeight G (shiftIndexPattern f k) = maturityWeight G f := by
  classical simp [maturityWeight]

/-- **Cut-Decomposition Identity**: `maturityWeight G (toIndexPattern f)` equals the sum over
`k : Fin (Fintype.card V - 1)` of `G.cutEdgeCount` across `{v | f v ≤ k}` and `{v | k < f v}`. -/
theorem maturityWeight_eq_sum_cutEdgeCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V ≃ Fin (Fintype.card V)) :
    maturityWeight G (toIndexPattern f) =
      ∑ k : Fin (Fintype.card V - 1),
        G.cutEdgeCount
          (Finset.univ.filter fun v ↦ (f v : ℕ) ≤ k.val)
          (Finset.univ.filter fun v ↦ k.val < (f v : ℕ)) := by
  let A := Finset.univ.filter fun p : V × V ↦ (sproutDigraph G (toIndexPattern f)).Adj p.1 p.2
  have hcut : ∀ k : Fin (Fintype.card V - 1),
      G.cutEdgeCount (Finset.univ.filter fun v ↦ (f v : ℕ) ≤ k.val)
          (Finset.univ.filter fun v ↦ k.val < (f v : ℕ)) =
        ∑ p ∈ A, if (f p.1 : ℕ) ≤ k.val ∧ k.val < (f p.2 : ℕ) then (1 : ℕ) else 0 := fun k ↦ by
    rw [SimpleGraph.cutEdgeCount_def, ← Finset.card_filter]; congr 1; ext p
    simp only [SimpleGraph.mem_interedges_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      A, sproutDigraph_adj, toIndexPattern_apply]
    exact ⟨fun ⟨h1, h2, hadj⟩ ↦ ⟨⟨hadj, by omega⟩, h1, h2⟩,
      fun ⟨⟨hadj, _⟩, h1, h2⟩ ↦ ⟨h1, h2, hadj⟩⟩
  calc maturityWeight G (toIndexPattern f)
        = ∑ p ∈ A, (toIndexPattern f p.2 - toIndexPattern f p.1) :=
      maturityWeight_eq_sum_arcs G (toIndexPattern f)
    _ = ∑ p ∈ A, ∑ k : Fin (Fintype.card V - 1),
          (if (f p.1 : ℕ) ≤ k.val ∧ k.val < (f p.2 : ℕ) then (1 : ℕ) else 0) :=
      Finset.sum_congr rfl fun p hp ↦ by
        have hp_lt : (f p.1 : ℕ) < (f p.2 : ℕ) := by
          have := ((Finset.mem_filter.mp hp).2).2; simp only [toIndexPattern_apply] at this; omega
        have hcard_p := (f p.2).isLt
        have hsum_eq : ∑ k : Fin (Fintype.card V - 1),
              (if (f p.1 : ℕ) ≤ k.val ∧ k.val < (f p.2 : ℕ) then (1 : ℕ) else 0) =
            (Finset.Ico (f p.1 : ℕ) (f p.2 : ℕ)).card := by
          rw [← Finset.card_filter]; refine Finset.card_bij (fun k _ ↦ k.val)
            (fun _ hk ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hk).2)
            (fun _ _ _ _ heq ↦ Fin.ext heq)
            (fun m hm ↦ let ⟨h1, h2⟩ := Finset.mem_Ico.mp hm
              ⟨⟨m, by omega⟩, by simp [h1, h2], rfl⟩)
        rw [hsum_eq, Nat.card_Ico, toIndexPattern_apply, toIndexPattern_apply]; omega
    _ = ∑ k : Fin (Fintype.card V - 1),
          ∑ p ∈ A, (if (f p.1 : ℕ) ≤ k.val ∧ k.val < (f p.2 : ℕ) then (1 : ℕ) else 0) :=
      Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun k _ ↦ (hcut k).symm

/-- Each prefix/suffix split `(f · ≤ k, k < f ·)` forms a vertex bipartition of `V`. -/
theorem isBipartition_cut_filter {V : Type*} [Fintype V] [DecidableEq V]
    (f : V ≃ Fin (Fintype.card V)) (k : ℕ) :
    SimpleGraph.IsBipartition (Finset.univ.filter fun v ↦ (f v : ℕ) ≤ k)
      (Finset.univ.filter fun v ↦ k < (f v : ℕ)) := by
  rw [SimpleGraph.isBipartition_iff]
  refine ⟨Finset.disjoint_filter.mpr (fun _ _ h1 h2 ↦ by omega), ?_⟩
  ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact le_or_gt (f v : ℕ) k

/-- Every edge contributes at least `1` to `maturityWeight G f`. -/
theorem edgeFinset_card_le_maturityWeight {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : IndexPattern V) : G.edgeFinset.card ≤ maturityWeight G f := by
  rw [maturityWeight_eq_sum_edgeFinset, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun e he ↦
    edgeWeight_pos_of_not_isDiag f (G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp he))

/-- The minimum maturity weight of `G` over all standard `{1, ..., n}` index patterns. -/
noncomputable def minMaturityWeight {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {w : ℕ | ∃ f : V ≃ Fin (Fintype.card V), w = maturityWeight G (toIndexPattern f)}

/-- Definitional unfolding of `minMaturityWeight`. -/
lemma minMaturityWeight_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    minMaturityWeight G =
      sInf {w : ℕ | ∃ f : V ≃ Fin (Fintype.card V), w = maturityWeight G (toIndexPattern f)} := rfl

/-- The maximum maturity weight of `G` over all standard `{1, ..., n}` index patterns. -/
noncomputable def maxMaturityWeight {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup {w : ℕ | ∃ f : V ≃ Fin (Fintype.card V), w = maturityWeight G (toIndexPattern f)}

/-- Definitional unfolding of `maxMaturityWeight`. -/
lemma maxMaturityWeight_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    maxMaturityWeight G =
      sSup {w : ℕ | ∃ f : V ≃ Fin (Fintype.card V), w = maturityWeight G (toIndexPattern f)} := rfl

private lemma maturityWeightSet_nonempty {V : Type*} [Fintype V] (G : SimpleGraph V) :
    {w : ℕ | ∃ f : V ≃ Fin (Fintype.card V),
      w = maturityWeight G (toIndexPattern f)}.Nonempty :=
  ⟨maturityWeight G (toIndexPattern (Fintype.equivFin V)), Fintype.equivFin V, rfl⟩

private lemma maturityWeightSet_bddAbove {V : Type*} [Fintype V] (G : SimpleGraph V) :
    BddAbove {w : ℕ | ∃ f : V ≃ Fin (Fintype.card V),
      w = maturityWeight G (toIndexPattern f)} := by
  classical
  refine ⟨G.edgeFinset.card * Fintype.card V, ?_⟩
  rintro w ⟨f, rfl⟩; rw [maturityWeight_eq_sum_edgeFinset]
  calc ∑ e ∈ G.edgeFinset, edgeWeight (toIndexPattern f) e
      ≤ ∑ _ ∈ G.edgeFinset, Fintype.card V := Finset.sum_le_sum fun e _ ↦ by
        induction e using Sym2.ind with | _ u v =>
        have := toIndexPattern_le_card f u; have := toIndexPattern_le_card f v
        rw [edgeWeight_mk, arcWeight_def]
        rcases Int.natAbs_eq ((toIndexPattern f u : ℤ) - (toIndexPattern f v : ℤ)) with h | h <;>
          omega
    _ = G.edgeFinset.card * Fintype.card V := by simp

/-- Every standard index pattern has maturity weight at least `minMaturityWeight G`. -/
theorem minMaturityWeight_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : V ≃ Fin (Fintype.card V)) :
    minMaturityWeight G ≤ maturityWeight G (toIndexPattern f) := Nat.sInf_le ⟨f, rfl⟩

/-- `minMaturityWeight G` is attained by some standard index pattern `f`. -/
theorem exists_eq_minMaturityWeight {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ f : V ≃ Fin (Fintype.card V),
      maturityWeight G (toIndexPattern f) = minMaturityWeight G :=
  let ⟨f, hf⟩ := Nat.sInf_mem (maturityWeightSet_nonempty G); ⟨f, hf.symm⟩

/-- `w ≤ minMaturityWeight G` iff every standard index pattern has maturity weight at least `w`. -/
theorem le_minMaturityWeight_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {w : ℕ} :
    w ≤ minMaturityWeight G ↔ ∀ f : V ≃ Fin (Fintype.card V),
      w ≤ maturityWeight G (toIndexPattern f) :=
  ⟨fun h f ↦ h.trans (minMaturityWeight_le G f),
    fun h ↦ let ⟨f, hf⟩ := exists_eq_minMaturityWeight G; hf ▸ h f⟩

/-- Every standard index pattern has maturity weight at most `maxMaturityWeight G`. -/
theorem le_maxMaturityWeight {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : V ≃ Fin (Fintype.card V)) :
    maturityWeight G (toIndexPattern f) ≤ maxMaturityWeight G :=
  le_csSup (maturityWeightSet_bddAbove G) ⟨f, rfl⟩

/-- `maxMaturityWeight G` is attained by some standard index pattern `f`. -/
theorem exists_eq_maxMaturityWeight {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ f : V ≃ Fin (Fintype.card V),
      maturityWeight G (toIndexPattern f) = maxMaturityWeight G :=
  let ⟨f, hf⟩ := Nat.sSup_mem (maturityWeightSet_nonempty G) (maturityWeightSet_bddAbove G)
  ⟨f, hf.symm⟩

/-- `maxMaturityWeight G ≤ w` iff every standard index pattern has maturity weight at most `w`. -/
theorem maxMaturityWeight_le_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {w : ℕ} :
    maxMaturityWeight G ≤ w ↔ ∀ f : V ≃ Fin (Fintype.card V),
      maturityWeight G (toIndexPattern f) ≤ w :=
  ⟨fun h f ↦ (le_maxMaturityWeight G f).trans h,
    fun h ↦ csSup_le (maturityWeightSet_nonempty G) (by rintro _ ⟨f, rfl⟩; exact h f)⟩

/-- `minMaturityWeight G ≤ maxMaturityWeight G`. -/
theorem minMaturityWeight_le_maxMaturityWeight {V : Type*} [Fintype V] (G : SimpleGraph V) :
    minMaturityWeight G ≤ maxMaturityWeight G :=
  (minMaturityWeight_le G (Fintype.equivFin V)).trans (le_maxMaturityWeight G (Fintype.equivFin V))

/-- Every finite graph has `#G.edgeFinset ≤ minMaturityWeight G`. -/
theorem edgeFinset_card_le_minMaturityWeight {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.edgeFinset.card ≤ minMaturityWeight G :=
  le_minMaturityWeight_iff.mpr fun f ↦ edgeFinset_card_le_maturityWeight G (toIndexPattern f)

/-- `minMaturityWeight` is monotone under subgraph inclusion. -/
theorem minMaturityWeight_mono {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    minMaturityWeight G₁ ≤ minMaturityWeight G₂ :=
  let ⟨f, hf⟩ := exists_eq_minMaturityWeight G₂
  (minMaturityWeight_le G₁ f).trans ((maturityWeight_mono h (toIndexPattern f)).trans_eq hf)

/-- `maxMaturityWeight` is monotone under subgraph inclusion. -/
theorem maxMaturityWeight_mono {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    maxMaturityWeight G₁ ≤ maxMaturityWeight G₂ :=
  let ⟨f, hf⟩ := exists_eq_maxMaturityWeight G₁
  hf ▸ (maturityWeight_mono h (toIndexPattern f)).trans (le_maxMaturityWeight G₂ f)

private lemma minMaturityWeight_le_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    minMaturityWeight G ≤ minMaturityWeight H := by
  obtain ⟨f, hf⟩ := exists_eq_minMaturityWeight H
  let g := (φ.toEquiv.trans f).trans (finCongr (Fintype.card_congr φ.toEquiv).symm)
  have hcomp : φ.toEquiv.toEmbedding.trans (toIndexPattern f) = toIndexPattern g := by
    ext v; simp [g]
  calc minMaturityWeight G ≤ maturityWeight G (toIndexPattern g) := minMaturityWeight_le G g
    _ = maturityWeight H (toIndexPattern f) := by
      rw [← hcomp, maturityWeight_comp_iso φ (toIndexPattern f)]
    _ = minMaturityWeight H := hf

/-- Graph isomorphisms preserve `minMaturityWeight`. -/
theorem Iso.minMaturityWeight_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    minMaturityWeight G = minMaturityWeight H :=
  le_antisymm (minMaturityWeight_le_of_iso φ) (minMaturityWeight_le_of_iso φ.symm)

private lemma maxMaturityWeight_le_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    maxMaturityWeight G ≤ maxMaturityWeight H := by
  obtain ⟨f, hf⟩ := exists_eq_maxMaturityWeight G
  let g := (φ.symm.toEquiv.trans f).trans (finCongr (Fintype.card_congr φ.toEquiv))
  have hcomp : φ.toEquiv.toEmbedding.trans (toIndexPattern g) = toIndexPattern f := by
    ext v; simp [g]
  calc maxMaturityWeight G = maturityWeight G (toIndexPattern f) := hf.symm
    _ = maturityWeight H (toIndexPattern g) := by
      rw [← hcomp, maturityWeight_comp_iso φ (toIndexPattern g)]
    _ ≤ maxMaturityWeight H := le_maxMaturityWeight H g

/-- Graph isomorphisms preserve `maxMaturityWeight`. -/
theorem Iso.maxMaturityWeight_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    maxMaturityWeight G = maxMaturityWeight H :=
  le_antisymm (maxMaturityWeight_le_of_iso φ) (maxMaturityWeight_le_of_iso φ.symm)

/-- The empty graph `⊥` has minimum maturity weight `0`. -/
@[simp] theorem minMaturityWeight_bot {V : Type*} [Fintype V] :
    minMaturityWeight (⊥ : SimpleGraph V) = 0 :=
  let ⟨_, hf⟩ := exists_eq_minMaturityWeight (⊥ : SimpleGraph V); hf ▸ maturityWeight_bot _

/-- The empty graph `⊥` has maximum maturity weight `0`. -/
@[simp] theorem maxMaturityWeight_bot {V : Type*} [Fintype V] :
    maxMaturityWeight (⊥ : SimpleGraph V) = 0 :=
  let ⟨_, hf⟩ := exists_eq_maxMaturityWeight (⊥ : SimpleGraph V); hf ▸ maturityWeight_bot _

/-- Minimum maturity weight over `k`-shifted `{1 + k, ..., n + k}` index patterns. -/
noncomputable def minMaturityWeightShifted {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) : ℕ :=
  sInf {w : ℕ | ∃ f : V ≃ Fin (Fintype.card V),
    w = maturityWeight G (shiftIndexPattern (toIndexPattern f) k)}

/-- Maximum maturity weight over `k`-shifted `{1 + k, ..., n + k}` index patterns. -/
noncomputable def maxMaturityWeightShifted {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) : ℕ :=
  sSup {w : ℕ | ∃ f : V ≃ Fin (Fintype.card V),
    w = maturityWeight G (shiftIndexPattern (toIndexPattern f) k)}

/-- **Shift Lemma (minimum)**: shifting all labels by `k` preserves `minMaturityWeight`. -/
@[simp] theorem minMaturityWeightShifted_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) : minMaturityWeightShifted G k = minMaturityWeight G := by
  simp only [minMaturityWeightShifted, minMaturityWeight, maturityWeight_shiftIndexPattern]

/-- **Shift Lemma (maximum)**: shifting all labels by `k` preserves `maxMaturityWeight`. -/
@[simp] theorem maxMaturityWeightShifted_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) : maxMaturityWeightShifted G k = maxMaturityWeight G := by
  simp only [maxMaturityWeightShifted, maxMaturityWeight, maturityWeight_shiftIndexPattern]

/-- Maturity weight is additive over binary disjoint unions `G₁ ⊕g G₂`. -/
theorem maturityWeight_sum {V W : Type*} [Fintype V] [Fintype W] (G₁ : SimpleGraph V)
    (G₂ : SimpleGraph W) (f : IndexPattern (V ⊕ W)) :
    maturityWeight (G₁ ⊕g G₂) f =
      maturityWeight G₁ ((⟨Sum.inl, Sum.inl_injective⟩ : V ↪ V ⊕ W).trans f) +
        maturityWeight G₂ ((⟨Sum.inr, Sum.inr_injective⟩ : W ↪ V ⊕ W).trans f) := by
  classical
  rw [maturityWeight_eq_sum_edgeFinset, maturityWeight_eq_sum_edgeFinset,
    maturityWeight_eq_sum_edgeFinset, ← Finset.sum_coe_sort (G₁ ⊕g G₂).edgeFinset,
    ← Finset.sum_coe_sort G₁.edgeFinset, ← Finset.sum_coe_sort G₂.edgeFinset]
  let eSum : ((G₁ ⊕g G₂).edgeFinset : Set (Sym2 (V ⊕ W))) ≃
      (G₁.edgeFinset : Set (Sym2 V)) ⊕ (G₂.edgeFinset : Set (Sym2 W)) :=
    (Equiv.subtypeEquivRight (fun _ ↦ SimpleGraph.mem_edgeFinset)).trans <|
      SimpleGraph.edgeSetSumEquiv.trans <| Equiv.sumCongr
        (Equiv.subtypeEquivRight (fun _ ↦ SimpleGraph.mem_edgeFinset.symm))
        (Equiv.subtypeEquivRight (fun _ ↦ SimpleGraph.mem_edgeFinset.symm))
  have hsum : ∑ e : (G₁.edgeFinset : Set (Sym2 V)) ⊕ (G₂.edgeFinset : Set (Sym2 W)),
        Sum.elim
          (fun e₁ ↦ edgeWeight ((⟨Sum.inl, Sum.inl_injective⟩ : V ↪ V ⊕ W).trans f) e₁.1)
          (fun e₂ ↦ edgeWeight ((⟨Sum.inr, Sum.inr_injective⟩ : W ↪ V ⊕ W).trans f) e₂.1) e =
      ∑ e : (G₁ ⊕g G₂).edgeFinset, edgeWeight f e.1 :=
    Fintype.sum_equiv eSum.symm _ _ fun e ↦ by
      rcases e with (⟨e, _⟩ | ⟨e, _⟩) <;> (induction e using Sym2.ind with | _ _ _ => rfl)
  rw [← hsum, Fintype.sum_sum_type]; rfl

/-- Maturity weight of `G₁ ⊕g G₂` under `concatIndexPattern f₁ f₂ n hn` equals the sum of the
component maturity weights. -/
theorem maturityWeight_concatIndexPattern {V W : Type*} [Fintype V] [Fintype W]
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (f₁ : IndexPattern V) (f₂ : IndexPattern W)
    (n : ℕ) (hn : ∀ v w, f₁ v ≠ f₂ w + n) :
    maturityWeight (G₁ ⊕g G₂) (concatIndexPattern f₁ f₂ n hn) =
      maturityWeight G₁ f₁ + maturityWeight G₂ f₂ := by
  rw [maturityWeight_sum,
    show (⟨Sum.inl, Sum.inl_injective⟩ : V ↪ V ⊕ W).trans (concatIndexPattern f₁ f₂ n hn) = f₁
      from by ext v; simp,
    show (⟨Sum.inr, Sum.inr_injective⟩ : W ↪ V ⊕ W).trans (concatIndexPattern f₁ f₂ n hn) =
      shiftIndexPattern f₂ n from by ext w; simp,
    maturityWeight_shiftIndexPattern]

/-- Maturity weight is additive over any finite indexed disjoint union
`SimpleGraph.disjointUnion G`. -/
theorem maturityWeight_disjointUnion {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, Fintype (V i)] (G : ∀ i, SimpleGraph (V i)) (f : IndexPattern (Σ i, V i)) :
    maturityWeight (SimpleGraph.disjointUnion G) f =
      ∑ i : ι, maturityWeight (G i) ((⟨Sigma.mk i, fun _ _ h ↦
        eq_of_heq (Sigma.ext_iff.mp h).2⟩ : V i ↪ Σ j, V j).trans f) := by
  classical
  let mapEdge (i : ι) : Sym2 (V i) ↪ Sym2 (Σ j, V j) :=
    ⟨Sym2.map (Sigma.mk i), Sym2.map.injective (fun _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp h).2)⟩
  let S : ι → Finset (Sym2 (Σ j, V j)) := fun i ↦ (G i).edgeFinset.map (mapEdge i)
  have hpw : Pairwise (fun i j ↦ Disjoint (S i) (S j)) := fun i j hij ↦
    Finset.disjoint_left.mpr fun e hei hej ↦ by
      obtain ⟨ei, _, rfl⟩ := Finset.mem_map.mp hei; obtain ⟨ej, _, heq⟩ := Finset.mem_map.mp hej
      induction ei using Sym2.ind with | _ _ _ =>
      induction ej using Sym2.ind with | _ _ _ =>
      rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact hij ((Sigma.ext_iff.mp h).1).symm
  have hunion : (SimpleGraph.disjointUnion G).edgeFinset = Finset.univ.biUnion S := by
    ext e; induction e using Sym2.ind with | _ x y =>
    rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      SimpleGraph.disjointUnion_adj, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_map, Function.Embedding.coeFn_mk, S, mapEdge]
    refine ⟨fun ⟨h, huv⟩ ↦ by cases h; exact ⟨i, s(u, v), huv, rfl⟩,
      fun ⟨m, e', he', heq⟩ ↦ by
        induction e' using Sym2.ind with | _ a b =>
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · cases h1; cases h2; exact ⟨rfl, he'⟩
        · cases h1; cases h2; exact ⟨rfl, he'.symm⟩⟩
  rw [maturityWeight_eq_sum_edgeFinset, hunion, Finset.sum_biUnion (fun _ _ _ _ hij ↦ hpw hij)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [maturityWeight_eq_sum_edgeFinset, Finset.sum_map]
    exact Finset.sum_congr rfl fun e _ ↦ by induction e using Sym2.ind with | _ _ _ => rfl

end MaturityWeightAndCutDecomposition

/-! ### 5. Sprouting at `t = 1` and Hamilton Paths -/

section SproutingOneAndHamiltonPaths

/-- The directed path digraph on `Fin n` with arcs `i → i + 1`. -/
def directedPathDigraph (n : ℕ) : Digraph (Fin n) where Adj i j := i.val + 1 = j.val

/-- Definitional unfolding of `directedPathDigraph`. -/
lemma directedPathDigraph_def (n : ℕ) :
    directedPathDigraph n = ⟨fun i j ↦ i.val + 1 = j.val⟩ := rfl

/-- Adjacency characterization for `directedPathDigraph`. -/
@[simp, grind =] theorem directedPathDigraph_adj (n : ℕ) (i j : Fin n) :
    (directedPathDigraph n).Adj i j ↔ i.val + 1 = j.val := .rfl

/-- `directedPathDigraph n` is acyclic. -/
theorem directedPathDigraph_isAcyclic (n : ℕ) : (directedPathDigraph n).IsAcyclic :=
  Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance,
    fun _ _ h ↦ by rw [directedPathDigraph_adj] at h; exact Fin.lt_def.mpr (by omega)⟩

/-- The inclusive underlying simple graph of `directedPathDigraph n` is `pathGraph n`. -/
@[simp] theorem directedPathDigraph_toSimpleGraphInclusive_eq_pathGraph (n : ℕ) :
    (directedPathDigraph n).toSimpleGraphInclusive = SimpleGraph.pathGraph n := by
  ext i j; simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
    directedPathDigraph_adj, SimpleGraph.pathGraph_adj]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by rintro rfl; omega, h⟩⟩

/-- `directedPathDigraph n` is an orientation of `SimpleGraph.pathGraph n`. -/
theorem directedPathDigraph_isOrientationOf_pathGraph (n : ℕ) :
    (directedPathDigraph n).IsOrientationOf (SimpleGraph.pathGraph n) :=
  ⟨(directedPathDigraph_isAcyclic n).isOriented,
    directedPathDigraph_toSimpleGraphInclusive_eq_pathGraph n⟩

private def pathGraphWalkUp (n : ℕ) :
    ∀ (k : ℕ) (hk : k < n), (SimpleGraph.pathGraph n).Walk ⟨0, Nat.zero_lt_of_lt hk⟩ ⟨k, hk⟩
  | 0, _ => .nil
  | k + 1, hk =>
    (pathGraphWalkUp n k (Nat.lt_of_succ_lt hk)).concat (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))

private lemma pathGraphWalkUp_length (n : ℕ) :
    ∀ (k : ℕ) (hk : k < n), (pathGraphWalkUp n k hk).length = k
  | 0, _ => rfl
  | k + 1, hk => by simp [pathGraphWalkUp, pathGraphWalkUp_length n k (Nat.lt_of_succ_lt hk)]

private lemma pathGraphWalkUp_mem_support_le (n : ℕ) :
    ∀ (k : ℕ) (hk : k < n) {x : Fin n}, x ∈ (pathGraphWalkUp n k hk).support → x.val ≤ k
  | 0, _, _, hx => by
    simp only [pathGraphWalkUp, SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    subst hx; exact Nat.le_refl 0
  | k + 1, hk, _, hx => by
    simp only [pathGraphWalkUp, SimpleGraph.Walk.support_concat, List.mem_append,
      List.mem_singleton] at hx
    exact hx.elim (fun h ↦ Nat.le_succ_of_le (pathGraphWalkUp_mem_support_le n k _ h))
      (fun h ↦ h ▸ Nat.le_refl _)

private lemma pathGraphWalkUp_isPath (n : ℕ) :
    ∀ (k : ℕ) (hk : k < n), (pathGraphWalkUp n k hk).IsPath
  | 0, _ => SimpleGraph.Walk.IsPath.nil
  | k + 1, hk => (pathGraphWalkUp_isPath n k (Nat.lt_of_succ_lt hk)).concat (fun hmem ↦ by
    have := pathGraphWalkUp_mem_support_le n k (Nat.lt_of_succ_lt hk) hmem; simp at this) _

private lemma pathGraphWalkUp_isHamiltonian (n : ℕ) (hn : 0 < n) :
    (pathGraphWalkUp n (n - 1) (Nat.sub_lt hn Nat.zero_lt_one)).IsHamiltonian :=
  SimpleGraph.Walk.isHamiltonian_iff_isPath_and_length_eq.mpr
    ⟨pathGraphWalkUp_isPath n (n - 1) (Nat.sub_lt hn Nat.zero_lt_one),
      by rw [pathGraphWalkUp_length, Fintype.card_fin]⟩

private def directedPathWalkUp (n : ℕ) :
    ∀ (k : ℕ) (hk : k < n),
      TauCeti.ArrowWalk (directedPathDigraph n).AdjHom ⟨0, Nat.zero_lt_of_lt hk⟩ ⟨k, hk⟩
  | 0, _ => .nil _
  | k + 1, hk => (directedPathWalkUp n k (Nat.lt_of_succ_lt hk)).cons ⟨by simp⟩

private lemma mem_directedPathWalkUp_vertices (n : ℕ) :
    ∀ (k : ℕ) (hk : k < n) (i : Fin n), i.val ≤ k → i ∈ (directedPathWalkUp n k hk).vertices
  | 0, hk, i, hi => by
    obtain rfl : i = ⟨0, Nat.zero_lt_of_lt hk⟩ := Fin.ext (Nat.le_zero.mp hi)
    simp [directedPathWalkUp]
  | k + 1, hk, i, hi => by
    rw [directedPathWalkUp, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
      List.mem_append, List.mem_singleton]
    exact (Nat.lt_or_eq_of_le hi).elim
      (fun h ↦ Or.inl (mem_directedPathWalkUp_vertices n k _ i (Nat.lt_succ_iff.mp h)))
      (fun h ↦ Or.inr (Fin.ext h))

/-- A finite nonempty simple graph `G` has a Hamilton path if and only if there exists a standard
index pattern `f` whose `t = 1` sprouting digraph is isomorphic to `directedPathDigraph`. -/
theorem sproutingDigraph_one_iso_directedPath_iff {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) :
    (∃ f : V ≃ Fin (Fintype.card V),
        Nonempty ((sproutingDigraph G (toIndexPattern f) 1).Iso
          (directedPathDigraph (Fintype.card V)))) ↔
      ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian := by
  constructor
  · rintro ⟨f, ⟨φ⟩⟩
    let ψ : SimpleGraph.pathGraph (Fintype.card V) →g G :=
      { toFun := φ.symm
        map_rel' := by
          intro i j hij; rw [SimpleGraph.pathGraph_adj] at hij
          rcases hij with h | h
          · exact ((φ.symm.map_rel_iff).mpr (by simpa using h)).1
          · exact (((φ.symm.map_rel_iff).mpr (by simpa using h)).1).symm }
    let w := pathGraphWalkUp (Fintype.card V) (Fintype.card V - 1)
      (Nat.sub_lt Fintype.card_pos Nat.zero_lt_one)
    exact ⟨_, _, w.map ψ, (pathGraphWalkUp_isHamiltonian (Fintype.card V) Fintype.card_pos).map
      (f := ψ) φ.symm.bijective⟩
  · rintro ⟨u, v, p, hp⟩
    have hlen : p.support.length = Fintype.card V := hp.length_support
    let e := (finCongr hlen.symm).trans hp.getVertEquiv
    refine ⟨e.symm, ⟨{
      toEquiv := e.symm
      map_rel_iff' := by
        intro x y; simp only [sproutingDigraph_adj, toIndexPattern_apply, directedPathDigraph_adj]
        refine ⟨fun hij ↦ ?_, fun ⟨_, hlt, hle⟩ ↦ by omega⟩
        have he_eq : ∀ i : Fin (Fintype.card V), e i = p.getVert i.val := fun i ↦ by
          simp [e, SimpleGraph.Walk.IsHamiltonian.getVertEquiv]
        have hx : x = e (e.symm x) := (e.symm.symm_apply_apply x).symm
        have hy : y = e (e.symm y) := (e.symm.symm_apply_apply y).symm
        have hlt_len : (e.symm x).val < p.length := by
          have hy_lt : (e.symm y).val < p.support.length := by rw [hlen]; exact (e.symm y).isLt
          rw [SimpleGraph.Walk.length_support] at hy_lt; omega
        refine ⟨?_, by omega, by omega⟩
        rw [hx, hy, he_eq, he_eq, ← hij]; exact p.adj_getVert_succ hlt_len }⟩⟩

/-- Existence of an index pattern making `sproutingDigraph G (toIndexPattern f) 1` isomorphic to
`directedPathDigraph` is equivalent to existence of an index pattern admitting a spanning
directed path in `sproutingDigraph G (toIndexPattern f) 1`. -/
theorem sproutingDigraph_one_iso_directedPath_iff_exists_arrowWalk {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) :
    (∃ f : V ≃ Fin (Fintype.card V),
        Nonempty ((sproutingDigraph G (toIndexPattern f) 1).Iso
          (directedPathDigraph (Fintype.card V)))) ↔
      ∃ (f : V ≃ Fin (Fintype.card V)) (u v : V)
        (q : TauCeti.ArrowWalk (sproutingDigraph G (toIndexPattern f) 1).AdjHom u v),
        q.IsPath ∧ ∀ x : V, x ∈ q.vertices := by
  classical
  constructor
  · rintro ⟨f, ⟨φ⟩⟩
    let D := sproutingDigraph G (toIndexPattern f) 1
    let dw := directedPathWalkUp (Fintype.card V) (Fintype.card V - 1)
      (Nat.sub_lt Fintype.card_pos Nat.zero_lt_one)
    let ψ : (directedPathDigraph (Fintype.card V)).Hom D := φ.symm.toRelEmbedding.toRelHom
    let q : TauCeti.ArrowWalk D.AdjHom _ _ := ψ.mapArrowWalk dw
    refine ⟨f, _, _, q, (sproutingDigraph_isAcyclic G (toIndexPattern f) 1).isPath_arrowWalk q,
      fun x ↦ ?_⟩
    rw [ψ.vertices_mapArrowWalk, List.mem_map]
    exact ⟨φ x, mem_directedPathWalkUp_vertices (Fintype.card V) (Fintype.card V - 1) _ (φ x)
      (by have := (φ x).isLt; omega), φ.symm_apply_apply x⟩
  · rintro ⟨f, u, v, q, hq_path, hq_mem⟩
    let D := sproutingDigraph G (toIndexPattern f) 1
    have hlen_verts : q.vertices.length = Fintype.card V := by
      have hfin : q.vertices.toFinset = Finset.univ := by ext x; simp [hq_mem x]
      rw [← List.toFinset_card_of_nodup ((TauCeti.ArrowWalk.isPath_def q).mp hq_path),
        hfin, Finset.card_univ]
    have hchain : q.vertices.IsChain D.Adj := Digraph.isChain_vertices q
    have hstep : ∀ i (hi : i + 1 < q.vertices.length),
        (f q.vertices[i + 1] : ℕ) = (f q.vertices[i] : ℕ) + 1 := fun i hi ↦ by
      have hadj := List.isChain_iff_getElem.mp hchain i hi
      simp only [D, sproutingDigraph_adj, toIndexPattern_apply] at hadj; omega
    have hval : ∀ i (hi : i < q.vertices.length),
        (f q.vertices[i] : ℕ) = (f q.vertices[0] : ℕ) + i := by
      intro i; induction i with
      | zero => intro _; simp
      | succ i ih => intro hi; rw [hstep i hi, ih (Nat.lt_of_succ_lt hi)]; omega
    have hzero_start : (f q.vertices[0] : ℕ) = 0 := by
      have hlast_idx : Fintype.card V - 1 < q.vertices.length := by
        rw [hlen_verts]; exact Nat.sub_lt Fintype.card_pos Nat.zero_lt_one
      have hlast_lt := (f (q.vertices[Fintype.card V - 1]'hlast_idx)).isLt
      have hval_last := hval (Fintype.card V - 1) hlast_idx; omega
    have hval_exact : ∀ i (hi : i < Fintype.card V), (f q.vertices[i] : ℕ) = i := fun i hi ↦ by
      rw [hval i (hlen_verts ▸ hi), hzero_start, Nat.zero_add]
    refine ⟨f, ⟨{
      toEquiv := f
      map_rel_iff' := by
        intro x y; simp only [sproutingDigraph_adj, toIndexPattern_apply, directedPathDigraph_adj]
        refine ⟨fun hij ↦ ?_, fun ⟨_, hlt, hle⟩ ↦ by omega⟩
        have hxi : (f x).val + 1 < Fintype.card V := by rw [hij]; exact (f y).isLt
        have hsi : (f x).val + 1 < q.vertices.length := by rw [hlen_verts]; exact hxi
        have hx_eq : q.vertices[(f x).val] = x := f.injective (Fin.ext (hval_exact _ (f x).isLt))
        have hy_eq : q.vertices[(f x).val + 1] = y :=
          f.injective (Fin.ext (by rw [hval_exact _ hxi]; exact hij))
        have hadjD := List.isChain_iff_getElem.mp hchain (f x).val hsi
        rw [hx_eq, hy_eq] at hadjD
        simp only [D, sproutingDigraph_adj, toIndexPattern_apply] at hadjD; exact hadjD }⟩⟩

/-- For any simple graph `G` and index pattern `f`,
`(sproutingDigraph G f 1).toSimpleGraphInclusive` is acyclic. -/
theorem isAcyclic_toSimpleGraphInclusive_sproutingDigraph_one {V : Type*} (G : SimpleGraph V)
    (f : IndexPattern V) : (sproutingDigraph G f 1).toSimpleGraphInclusive.IsAcyclic := by
  have hle : (sproutingDigraph G f 1).toSimpleGraphInclusive ≤ (SimpleGraph.hasse ℕ).comap f := by
    intro u v huv; simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
      sproutingDigraph_adj, SimpleGraph.comap_adj, SimpleGraph.hasse_adj,
      Nat.covBy_iff_add_one_eq] at huv ⊢
    rcases huv.2 with ⟨_, hlt, hle⟩ | ⟨_, hlt, hle⟩
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  exact ((SimpleGraph.isAcyclic_hasse_of_linearOrder ℕ).of_comap f).anti hle

/-- For any simple graph `G` and index pattern `f`,
`(sproutingDigraph G f 1).toSimpleGraphStrict` is acyclic. -/
theorem isAcyclic_toSimpleGraphStrict_sproutingDigraph_one {V : Type*} (G : SimpleGraph V)
    (f : IndexPattern V) : (sproutingDigraph G f 1).toSimpleGraphStrict.IsAcyclic := by
  rw [sproutingDigraph_toSimpleGraphStrict_eq_bot]; exact SimpleGraph.isAcyclic_bot

end SproutingOneAndHamiltonPaths

/-! ### 6. Benchmark Witnesses -/

section Witnesses

/-- On `K_3` (`⊤ : SimpleGraph (Fin 3)`) with the identity index pattern, `sproutMaxTime = 2`,
`sproutTimeLine = {0, 1, 2}`, and `maturityWeight = 4`. -/
theorem witness_completeGraph_fin_three :
    let G : SimpleGraph (Fin 3) := ⊤
    let f0 : Fin 3 ≃ Fin (Fintype.card (Fin 3)) := finCongr (Fintype.card_fin 3).symm
    let f : IndexPattern (Fin 3) := toIndexPattern f0
    sproutMaxTime G f = 2 ∧ sproutTimeLine G f = {0, 1, 2} ∧ maturityWeight G f = 4 ∧
      IsAdultVertex (sproutDigraph G f) 2 ∧ IsInitiatorVertex (sproutDigraph G f) 0 := by
  intro G f0 f
  have hmax : sproutMaxTime G f = 2 := le_antisymm
    (by simpa [Fintype.card_fin] using sproutMaxTime_le_card_sub_one G f0)
    ((by simp [f, f0, arcWeight_def] : 2 ≤ arcWeight f 0 2).trans
      (arcWeight_le_sproutMaxTime (f := f) (by decide : G.Adj 0 2)))
  refine ⟨hmax, by rw [sproutTimeLine_def, hmax]; decide,
    by rw [maturityWeight_eq_sum_cutEdgeCount G f0]; decide,
    isAdultVertex_toIndexPattern_last (by decide) G f0,
    isInitiatorVertex_toIndexPattern_zero (by decide) G f0⟩

end Witnesses

end Papers.arxiv_1403_8109
