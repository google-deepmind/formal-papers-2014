module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda Cameron, "Kinser inequalities and
   related matroids", arXiv:1401.0500 (v1), https://arxiv.org/abs/1401.0500. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1401_0500.VMatroidAndBasics
public import PaperLib.Combinatorics.Matroid.KinserMatroid
public import PaperLib.Combinatorics.Polymatroid.MatroidMinor
public import PaperLib.Combinatorics.StructuralDecomposition.RegularMatroid
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.TautoSet

/-!
# Chapter 3 & Chapter 4: Kinser Inequalities, Kinser Matroids, and the Kinser Hierarchy

This module formalizes Chapters 3 and 4 of Amanda Cameron's *"Kinser inequalities and related
matroids"* (`final2.tex:293-935`) inside `namespace Papers.«arxiv-1401.0500»` under standard Lean
axioms.

## Contents

- **Chapter 3, Section 1 (Definition 3.1, Lemma 3.2, Definitions 3.3–3.4)**: `kinserGraph` and its
  `2 * n - 3` edge count (`kinserGraph_edgeFinset_card`, `kinser_num_terms`), the subspace Kinser
  inequality (`submodule_kinser_ineq`) and linear-representability soundness
  (`matroid_isRepresentableOver_isInKinserClass`), and class predicates `KinserClass`,
  `KinserClassInf`, `DualKinserClass`, `DualKinserClassInf`, and `IsBadFamily`.
- **Chapter 3, Section 2**: `kinserMatroid` ground-set cardinality `r^2 - 3r + 4`, the series pair
  `kinserPart r 1` in `kinserTransversalMatroid r`, infinite-field representability of `Kin(r)` and
  `Kin(r)_i^=`, circuit–hyperplane pairs, and non-Kinser/non-representability of `Kin(r)^-`.
- **Chapter 3, Sections 3–4 (Lemmas 3.9–3.11, Definition 3.12, Lemma 3.13)**: minor closure of
  `\mathcal{K}_n` (`IsInKinserClass.contractElem`, `IsInKinserClass.deleteElem`,
  `isMinorClosedClass_finiteKinserClass`), independent and flat reductions of bad families
  (`exists_badFamily_indep`, `exists_badFamily_isFlat`), and direct-sum rank and closure.
- **Chapter 4 (Lemmas 4.1–4.5, `\mathcal{K}_4 = \mathcal{K}_4^*`)**:
  characteristic criteria for `F_7` and `F_7^-`, strict containment of representable matroids in
  `\mathcal{K}_\infty` via `fanoDisjointSumNonFano`, descending hierarchy `isInKinserClass_of_succ`,
  gap separation `kinserMatroidRelax n ∈ \mathcal{K}_{n-1} \ \mathcal{K}_n` (`5 ≤ n`) via the
  cycle/length-3-path graph proof, excluded-minor partition of `\mathcal{K}_4`, and duality closure
  `\mathcal{K}_4 = \mathcal{K}_4^*`.
-/

public section

namespace Papers.arxiv_1401_0500

open Set Function
open scoped Matroid

/-! ### Chapter 3, Section 1: Kinser Inequalities and the Kinser Graph (`final2.tex:299-402`) -/

section Chapter3Inequalities

/-- The Kinser graph `G` (`final2.tex:390`, `kin6.pdf`) on `Fin n`: two vertices `i` and `j` are
adjacent iff `X i ∪ X j` appears as a two-set union on the right-hand side of Kinser inequality
`n` (`4 ≤ n`). -/
def kinserGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := 4 ≤ n ∧
    (((i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 0 ∧ j.1 = n - 1) ∨
        (i.1 = 1 ∧ 2 ≤ j.1) ∨ (2 ≤ i.1 ∧ j.1 = i.1 + 1)) ∨
      ((j.1 = 0 ∧ i.1 = 2) ∨ (j.1 = 0 ∧ i.1 = n - 1) ∨
        (j.1 = 1 ∧ 2 ≤ i.1) ∨ (2 ≤ j.1 ∧ i.1 = j.1 + 1)))
  symm := ⟨fun _ _ ⟨hn, h⟩ ↦ ⟨hn, h.symm⟩⟩
  loopless := ⟨fun i ⟨hn, h⟩ ↦ by
    rcases h with (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) |
      (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> omega⟩

/-- Characterization of adjacency in `kinserGraph n`. -/
theorem kinserGraph_adj_iff (n : ℕ) (i j : Fin n) :
    (kinserGraph n).Adj i j ↔
      4 ≤ n ∧ (((i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 0 ∧ j.1 = n - 1) ∨
          (i.1 = 1 ∧ 2 ≤ j.1) ∨ (2 ≤ i.1 ∧ j.1 = i.1 + 1)) ∨
        ((j.1 = 0 ∧ i.1 = 2) ∨ (j.1 = 0 ∧ i.1 = n - 1) ∨
          (j.1 = 1 ∧ 2 ≤ i.1) ∨ (2 ≤ j.1 ∧ i.1 = j.1 + 1))) := by
  rfl

instance instDecidableRelKinserGraphAdj (n : ℕ) : DecidableRel (kinserGraph n).Adj :=
  fun i j ↦ decidable_of_iff' _ (kinserGraph_adj_iff n i j)

private lemma fin_filter_ge_card {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ m ≤ i.1).card = n - m := by
  rw [show (Finset.univ.filter fun i : Fin n ↦ m ≤ i.1) =
      Finset.univ.image (fun k : Fin (n - m) ↦ ⟨k.1 + m, by omega⟩) from by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun h ↦ ⟨⟨i.1 - m, by omega⟩, Fin.ext (by simp; omega)⟩,
      fun ⟨k, hk⟩ ↦ hk ▸ by simp⟩]
  rw [Finset.card_image_of_injective _ fun _ _ h ↦
    Fin.ext (Nat.add_right_cancel (congrArg Fin.val h)), Finset.card_univ, Fintype.card_fin]

/-- Term count (`final2.tex:308`): for `4 ≤ n`, Kinser inequality `n` has `2 * n - 3` rank terms
on the left-hand side and `2 * n - 3` rank terms on the right-hand side. -/
theorem kinser_num_terms {n : ℕ} (hn : 4 ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ 2 ≤ i.1).card + 1 + 1 +
        (Finset.univ.filter fun i : Fin n ↦ 3 ≤ i.1).card = 2 * n - 3 ∧
      1 + 1 + (Finset.univ.filter fun i : Fin n ↦ 2 ≤ i.1).card +
        (Finset.univ.filter fun i : Fin n ↦ 3 ≤ i.1).card = 2 * n - 3 := by
  rw [fin_filter_ge_card (by omega : 2 ≤ n), fin_filter_ge_card (by omega : 3 ≤ n)]
  omega

/-- Edge count of `kinserGraph n` (`final2.tex:308, 390`): for `4 ≤ n`, `kinserGraph n` has
precisely `2 * n - 3` edges. -/
theorem kinserGraph_edgeFinset_card {n : ℕ} (hn : 4 ≤ n) :
    (kinserGraph n).edgeFinset.card = 2 * n - 3 := by
  classical
  let e02 : Sym2 (Fin n) := s(⟨0, by omega⟩, ⟨2, by omega⟩)
  let e0n : Sym2 (Fin n) := s(⟨0, by omega⟩, ⟨n - 1, by omega⟩)
  let S₁ : Finset (Sym2 (Fin n)) :=
    (Finset.univ.filter fun j : Fin n ↦ 2 ≤ j.1).image fun j ↦ s(⟨1, by omega⟩, j)
  let S₂ : Finset (Sym2 (Fin n)) :=
    (Finset.univ.filter fun j : Fin n ↦ 3 ≤ j.1).image fun j ↦ s(⟨j.1 - 1, by omega⟩, j)
  have hS1_mem : ∀ e, e ∈ S₁ ↔ ∃ j : Fin n, 2 ≤ j.1 ∧ e = s(⟨1, by omega⟩, j) := fun _ ↦ by
    simp only [S₁, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_comm
  have hS2_mem : ∀ e, e ∈ S₂ ↔ ∃ j : Fin n, 3 ≤ j.1 ∧ e = s(⟨j.1 - 1, by omega⟩, j) := fun _ ↦ by
    simp only [S₂, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_comm
  have hval : ∀ {a b c d : Fin n}, s(a, b) = s(c, d) →
      (a.1 = c.1 ∧ b.1 = d.1) ∨ (b.1 = c.1 ∧ a.1 = d.1) := fun h ↦
    (Sym2.eq_iff.mp h).elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩)
      (fun ⟨h1, h2⟩ ↦ Or.inr ⟨congrArg Fin.val h2, congrArg Fin.val h1⟩)
  have hmk : ∀ {a b c d : Fin n}, (a.1 = c.1 ∧ b.1 = d.1) ∨ (b.1 = c.1 ∧ a.1 = d.1) →
      s(a, b) = s(c, d) := fun h ↦ Sym2.eq_iff.mpr <|
    h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨Fin.ext h1, Fin.ext h2⟩)
      (fun ⟨h1, h2⟩ ↦ Or.inr ⟨Fin.ext h2, Fin.ext h1⟩)
  have hedge : (kinserGraph n).edgeFinset = insert e02 (insert e0n (S₁ ∪ S₂)) := by
    ext e; induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, kinserGraph_adj_iff]
      simp only [Finset.mem_insert, Finset.mem_union, hS1_mem, hS2_mem]
      refine ⟨fun ⟨_, h⟩ ↦ ?_, ?_⟩
      · rcases h with (⟨h0, h2⟩ | ⟨h0, hn1⟩ | ⟨h1, h2⟩ | ⟨h2, hs⟩) |
            (⟨h0, h2⟩ | ⟨h0, hn1⟩ | ⟨h1, h2⟩ | ⟨h2, hs⟩)
        exacts [Or.inl (hmk (Or.inl ⟨h0, h2⟩)), Or.inr (Or.inl (hmk (Or.inl ⟨h0, hn1⟩))),
          Or.inr (Or.inr (Or.inl ⟨b, h2, hmk (Or.inl ⟨h1, rfl⟩)⟩)),
          Or.inr (Or.inr (Or.inr ⟨b, by omega, hmk (Or.inl ⟨by dsimp; omega, rfl⟩)⟩)),
          Or.inl (hmk (Or.inr ⟨h0, h2⟩)), Or.inr (Or.inl (hmk (Or.inr ⟨h0, hn1⟩))),
          Or.inr (Or.inr (Or.inl ⟨a, h2, hmk (Or.inr ⟨h1, rfl⟩)⟩)),
          Or.inr (Or.inr (Or.inr ⟨a, by omega, hmk (Or.inr ⟨by dsimp; omega, rfl⟩)⟩))]
      · rintro (h | h | ⟨j, hj, h⟩ | ⟨j, hj, h⟩)
        · exact ⟨hn, (hval h).elim (fun x ↦ Or.inl (Or.inl x)) (fun x ↦ Or.inr (Or.inl x))⟩
        · exact ⟨hn, (hval h).elim (fun x ↦ Or.inl (Or.inr (Or.inl x)))
            (fun x ↦ Or.inr (Or.inr (Or.inl x)))⟩
        · exact ⟨hn, (hval h).elim
            (fun ⟨h1, hbj⟩ ↦ Or.inl (Or.inr (Or.inr (Or.inl ⟨h1, hbj ▸ hj⟩))))
            (fun ⟨h1, haj⟩ ↦ Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, haj ▸ hj⟩))))⟩
        · exact ⟨hn, (hval h).elim
            (fun ⟨ha, hb⟩ ↦ Or.inl (Or.inr (Or.inr (Or.inr ⟨by dsimp at ha; omega,
              by dsimp at ha; omega⟩))))
            (fun ⟨hb, ha⟩ ↦ Or.inr (Or.inr (Or.inr (Or.inr ⟨by dsimp at hb; omega,
              by dsimp at hb; omega⟩))))⟩
  have hne02 : e02 ≠ e0n := fun h ↦ by
    rcases hval h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> dsimp only at ha hb <;> omega
  have hnot0 : ∀ k : Fin n, 2 ≤ k.1 → s(⟨0, by omega⟩, k) ∉ S₁ ∪ S₂ := fun k hk h ↦
    (Finset.mem_union.mp h).elim
      (fun h1 ↦ by obtain ⟨j, _, heq⟩ := (hS1_mem _).mp h1
                   rcases hval heq with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> dsimp only at ha hb <;> omega)
      (fun h2 ↦ by obtain ⟨j, hj, heq⟩ := (hS2_mem _).mp h2
                   rcases hval heq with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> dsimp only at ha hb <;> omega)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    obtain ⟨j₁, hj₁, rfl⟩ := (hS1_mem e).mp h1
    obtain ⟨j₂, hj₂, heq⟩ := (hS2_mem _).mp h2
    rcases hval heq with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> dsimp only at ha hb <;> omega
  have hS1_card : S₁.card = n - 2 := by
    rw [Finset.card_image_of_injOn fun j₁ _ j₂ _ h ↦ (hval h).elim (fun ⟨_, h12⟩ ↦ Fin.ext h12)
        (fun ⟨ha, hb⟩ ↦ by dsimp only at ha hb; exact Fin.ext (by omega)),
      fin_filter_ge_card (by omega)]
  have hS2_card : S₂.card = n - 3 := by
    rw [Finset.card_image_of_injOn fun j₁ h1 j₂ h2 h ↦ by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
        rcases hval h with ⟨_, h12⟩ | ⟨ha, hb⟩
        · exact Fin.ext h12
        · dsimp only at ha hb; exact Fin.ext (by omega),
      fin_filter_ge_card (by omega : 3 ≤ n)]
  rw [hedge, Finset.card_insert_of_notMem (fun h ↦ (Finset.mem_insert.mp h).elim hne02
        (hnot0 ⟨2, by omega⟩ le_rfl)),
    Finset.card_insert_of_notMem (hnot0 ⟨n - 1, by omega⟩ (by dsimp; omega)),
    Finset.card_union_of_disjoint hdisj, hS1_card, hS2_card]
  omega

/-- Kinser's subspace inequality (`final2.tex:332-387`, adapted from Kinser [2011, Thm. 1]): any
`n ≥ 4` finite-dimensional subspaces `S : Fin n → Submodule K V` over a division ring `K` satisfy
the `n`-th Kinser inequality under `Module.finrank K`. -/
theorem submodule_kinser_ineq {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {n : ℕ} (hn : 4 ≤ n) (S : Fin n → Submodule K V)
    [∀ i : Fin n, FiniteDimensional K ↥(S i)] :
    (∑ i : Fin n with 2 ≤ i.1, Module.finrank K ↥(S i)) +
        Module.finrank K ↥(S ⟨0, by omega⟩ ⊔ S ⟨1, by omega⟩) +
        Module.finrank K ↥(S ⟨0, by omega⟩ ⊔ S ⟨2, by omega⟩ ⊔ S ⟨n - 1, by omega⟩) +
        (∑ i : Fin n with 3 ≤ i.1,
          Module.finrank K ↥(S ⟨1, by omega⟩ ⊔ S ⟨i.1 - 1, by omega⟩ ⊔ S i)) ≤
      Module.finrank K ↥(S ⟨0, by omega⟩ ⊔ S ⟨2, by omega⟩) +
        Module.finrank K ↥(S ⟨0, by omega⟩ ⊔ S ⟨n - 1, by omega⟩) +
        (∑ i : Fin n with 2 ≤ i.1, Module.finrank K ↥(S ⟨1, by omega⟩ ⊔ S i)) +
        (∑ i : Fin n with 3 ≤ i.1,
          Module.finrank K ↥(S ⟨i.1 - 1, by omega⟩ ⊔ S i)) :=
  Matroid.kinser_submodule_finrank hn S

private lemma vectorMatroid_rk_eq_finrank_of_rf {K V α : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] (v : α → V) (E : Set α)
    [(Matroid.vectorMatroid K v E).RankFinite] (X : Set α) :
    (Matroid.vectorMatroid K v E).rk X =
      Module.finrank K ↥(Submodule.span K (v '' (X ∩ E))) := by
  have _ : Module.Finite K ↥(Submodule.span K (v '' (X ∩ E))) := by
    obtain ⟨I, hI⟩ := (Matroid.vectorMatroid K v E).exists_isBasis (X ∩ E) Set.inter_subset_right
    have hIfin : I.Finite := hI.indep.finite
    have hIE : I ⊆ E := by simpa [Matroid.vectorMatroid_ground] using hI.indep.subset_ground
    have hspan : Submodule.span K (v '' (X ∩ E)) = Submodule.span K (v '' I) := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono (image_mono hI.subset))
      rintro _ ⟨a, haXE, rfl⟩
      have ha_cl := hI.subset_closure haXE
      rw [Matroid.mem_vectorMatroid_closure_iff, inter_eq_self_of_subset_left hIE] at ha_cl
      exact ha_cl.2
    rw [hspan]
    exact Module.Finite.span_of_finite K (hIfin.image v)
  exact Matroid.vectorMatroid_rk_eq_finrank K v E X

/-- Span-sum bridge (`final2.tex:383-386`): in a finite-rank vector matroid,
`r(V_i ∪ V_j) = dim(⟨V_i⟩ + ⟨V_j⟩)`. -/
theorem vectorMatroid_rk_union_eq_finrank_sup {K V α : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] (v : α → V) (E : Set α)
    [(Matroid.vectorMatroid K v E).RankFinite] (A B : Set α) :
    (Matroid.vectorMatroid K v E).rk (A ∪ B) =
      Module.finrank K ↥(Submodule.span K (v '' (A ∩ E)) ⊔ Submodule.span K (v '' (B ∩ E))) := by
  rw [vectorMatroid_rk_eq_finrank_of_rf, union_inter_distrib_right, image_union,
    Submodule.span_union]

/-- Three-set span-sum bridge (`final2.tex:385-386`): `r(V_i ∪ V_j ∪ V_k) = dim(⟨V_i⟩ + ⟨V_j⟩ +
⟨V_k⟩)`. -/
theorem vectorMatroid_rk_union₃_eq_finrank_sup {K V α : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] (v : α → V) (E : Set α)
    [(Matroid.vectorMatroid K v E).RankFinite] (A B C : Set α) :
    (Matroid.vectorMatroid K v E).rk (A ∪ B ∪ C) =
      Module.finrank K ↥(Submodule.span K (v '' (A ∩ E)) ⊔ Submodule.span K (v '' (B ∩ E)) ⊔
        Submodule.span K (v '' (C ∩ E))) := by
  rw [vectorMatroid_rk_eq_finrank_of_rf, union_inter_distrib_right, union_inter_distrib_right,
    image_union, image_union, Submodule.span_union, Submodule.span_union]

/-- Lemma 3.2 (`final2.tex:327-387`): every finite-rank representable matroid satisfies
every Kinser inequality `n ≥ 4`. -/
theorem matroid_isRepresentableOver_isInKinserClass {K α : Type*} [DivisionRing K]
    {M : Matroid α} [M.RankFinite] (hrep : M.IsRepresentableOver K) {n : ℕ} (hn : 4 ≤ n) :
    M.IsInKinserClass n := by
  obtain ⟨v, hMv⟩ := hrep
  have _ : (Matroid.vectorMatroid K v M.E).RankFinite := by rwa [← hMv]
  rw [Matroid.isInKinserClass_iff, and_iff_right hn]
  intro X
  let S : Fin n → Submodule K (M.E →₀ K) := fun i ↦ Submodule.span K (v '' (X i ∩ M.E))
  have _ : ∀ i : Fin n, FiniteDimensional K ↥(S i) := fun i ↦ by
    obtain ⟨I, hI⟩ := M.exists_isBasis (X i ∩ M.E) Set.inter_subset_right
    have hIfin : I.Finite := hI.indep.finite
    have hIE : I ⊆ M.E := hI.indep.subset_ground
    have hspan : S i = Submodule.span K (v '' I) := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono (image_mono hI.subset))
      rintro _ ⟨a, haXE, rfl⟩
      have ha_cl := hI.subset_closure haXE
      rw [hMv, Matroid.mem_vectorMatroid_closure_iff, inter_eq_self_of_subset_left hIE] at ha_cl
      exact ha_cl.2
    change Module.Finite K ↥(S i)
    rw [hspan]
    exact Module.Finite.span_of_finite K (hIfin.image v)
  have h1 : ∀ i, M.rk (X i) = Module.finrank K ↥(S i) := fun i ↦
    (congrArg (fun N : Matroid α ↦ N.rk (X i)) hMv).trans
      (vectorMatroid_rk_eq_finrank_of_rf v M.E (X i))
  have h2 : ∀ i j, M.rk (X i ∪ X j) = Module.finrank K ↥(S i ⊔ S j) := fun i j ↦
    (congrArg (fun N : Matroid α ↦ N.rk (X i ∪ X j)) hMv).trans
      (vectorMatroid_rk_union_eq_finrank_sup v M.E (X i) (X j))
  have h3 : ∀ i j k, M.rk (X i ∪ X j ∪ X k) = Module.finrank K ↥(S i ⊔ S j ⊔ S k) :=
    fun i j k ↦ (congrArg (fun N : Matroid α ↦ N.rk (X i ∪ X j ∪ X k)) hMv).trans
      (vectorMatroid_rk_union₃_eq_finrank_sup v M.E (X i) (X j) (X k))
  rw [Matroid.kinserLHS_def M hn, Matroid.kinserRHS_def M hn]
  simp_rw [h1, h2, h3]
  exact submodule_kinser_ineq hn S

/-- Every finite-rank representable matroid belongs to `\mathcal{K}_\infty` (`final2.tex:394`). -/
theorem matroid_isRepresentableOver_isInKinserClassInf {K α : Type*} [DivisionRing K]
    {M : Matroid α} [M.RankFinite] (hrep : M.IsRepresentableOver K) :
    M.IsInKinserClassInf := by
  rw [Matroid.isInKinserClassInf_iff]
  exact fun _ hn ↦ matroid_isRepresentableOver_isInKinserClass hrep hn

/-- A bad family for matroid `M` relative to `n` (`final2.tex:388`): subsets `X : Fin n → Set α`
of `M.E` violating the `n`-th Kinser inequality. -/
def IsBadFamily {α : Type*} (M : Matroid α) (n : ℕ) (X : Fin n → Set α) : Prop :=
  4 ≤ n ∧ (∀ i, X i ⊆ M.E) ∧ M.kinserRHS n X < M.kinserLHS n X

/-- Unfolded definition of `IsBadFamily`. -/
theorem isBadFamily_def {α : Type*} (M : Matroid α) (n : ℕ) (X : Fin n → Set α) :
    IsBadFamily M n X ↔ 4 ≤ n ∧ (∀ i, X i ⊆ M.E) ∧ M.kinserRHS n X < M.kinserLHS n X :=
  Iff.rfl

/-- Kinser class `\mathcal{K}_n` (Definition 3.3, `final2.tex:392-395`). -/
def KinserClass (n : ℕ) {α : Type*} (M : Matroid α) : Prop := M.IsInKinserClass n

/-- Equivalence between `KinserClass n M` and `M.IsInKinserClass n`. -/
@[simp] theorem kinserClass_iff {α : Type*} (n : ℕ) (M : Matroid α) :
    KinserClass n M ↔ M.IsInKinserClass n := Iff.rfl

/-- Infinite Kinser class `\mathcal{K}_\infty = \bigcap_{n \ge 4} \mathcal{K}_n`
(Definition 3.3, `final2.tex:394`). -/
def KinserClassInf {α : Type*} (M : Matroid α) : Prop := M.IsInKinserClassInf

/-- Equivalence between `KinserClassInf M` and `M.IsInKinserClassInf`. -/
@[simp] theorem kinserClassInf_iff {α : Type*} (M : Matroid α) :
    KinserClassInf M ↔ M.IsInKinserClassInf := Iff.rfl

/-- Dual Kinser class `\mathcal{K}_n^*` (Definition 3.4, `final2.tex:399-402`). -/
def DualKinserClass (n : ℕ) {α : Type*} (M : Matroid α) : Prop := M.IsInDualKinserClass n

/-- Equivalence between `DualKinserClass n M` and `M.IsInDualKinserClass n`. -/
@[simp] theorem dualKinserClass_iff {α : Type*} (n : ℕ) (M : Matroid α) :
    DualKinserClass n M ↔ M.IsInDualKinserClass n := Iff.rfl

/-- Dual infinite Kinser class `\mathcal{K}_\infty^*`. -/
def DualKinserClassInf {α : Type*} (M : Matroid α) : Prop := M.IsInDualKinserClassInf

/-- Equivalence between `DualKinserClassInf M` and `M.IsInDualKinserClassInf`. -/
@[simp] theorem dualKinserClassInf_iff {α : Type*} (M : Matroid α) :
    DualKinserClassInf M ↔ M.IsInDualKinserClassInf := Iff.rfl

/-- `final2.tex:397`: for `4 ≤ n`, a matroid `M` has a bad family relative to `n` iff
`M ∉ \mathcal{K}_n`. -/
theorem not_isInKinserClass_iff_exists_isBadFamily {α : Type*} (M : Matroid α) {n : ℕ}
    (hn : 4 ≤ n) : ¬ M.IsInKinserClass n ↔ ∃ X : Fin n → Set α, IsBadFamily M n X := by
  rw [isInKinserClass_iff_subsets M hn]
  push Not
  simp only [isBadFamily_def, hn, true_and]

end Chapter3Inequalities

/-! ### Chapter 3, Section 2: Kinser Matroids (`final2.tex:404-511`) -/

section Chapter3KinserMatroids

/-- Ground-set size of Kinser's matroid (`final2.tex:406`): for `4 ≤ r`, `kinserMatroid r` has
ground set of size `r^2 - 3r + 4`. -/
theorem kinserMatroid_ground_ncard {r : ℕ} (hr : 4 ≤ r) :
    (Matroid.kinserMatroid r).E.ncard = r ^ 2 - 3 * r + 4 := by
  rw [Matroid.kinserMatroid_ground, Set.ncard_univ, Nat.card_eq_fintype_card]
  change Fintype.card (Σ i : Fin r, Fin (if i.1 = 1 then 2 else r - 2)) = _
  rw [Fintype.card_sigma, Finset.sum_congr rfl fun i _ ↦ Fintype.card_fin _]
  let i1 : Fin r := ⟨1, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ (fun i : Fin r ↦ if i.1 = 1 then 2 else r - 2)
      (Finset.mem_univ i1),
    show (if i1.1 = 1 then 2 else r - 2) = 2 from rfl,
    Finset.sum_congr rfl fun i hi ↦ show (if i.1 = 1 then 2 else r - 2) = r - 2 from by
      split_ifs with h
      · exact absurd (Fin.ext h) (Finset.mem_erase.mp hi).1
      · rfl,
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i1), Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  zify [show 1 ≤ r by omega, show 2 ≤ r by omega, show 3 * r ≤ r ^ 2 by nlinarith]
  ring

private def kinserCycleIndex {r : ℕ} (hr : 4 ≤ r) : Fin (r - 1) ≃ {i : Fin r // i.1 ≠ 1} where
  toFun k := if hk : k.1 = 0 then ⟨⟨0, by omega⟩, by simp⟩
    else ⟨⟨k.1 + 1, by omega⟩, by simp; omega⟩
  invFun i := if i.1.1 = 0 then ⟨0, by omega⟩ else ⟨i.1.1 - 1, by have := i.2; omega⟩
  left_inv k := by ext; dsimp; split_ifs <;> simp_all
  right_inv := fun ⟨⟨j, hj⟩, hj1⟩ ↦ Subtype.ext <| Fin.ext <| by
    dsimp at hj1 ⊢
    by_cases hj0 : j = 0
    · simp [hj0]
    · have : (⟨j - 1, by omega⟩ : Fin (r - 1)).1 ≠ 0 := by simp; omega
      simp [hj0, this]; omega

private lemma mem_kinserCycle_iff {r : ℕ} {i : Fin r} :
    i ∈ Matroid.kinserCycle r ↔ i.1 ≠ 1 := by
  rw [Matroid.kinserCycle_def]; rfl

private lemma mem_kinserPart_iff {r : ℕ} {i : Fin r} {x : Matroid.kinserElem r} :
    x ∈ Matroid.kinserPart r i ↔ x.1 = i := by
  rw [Matroid.kinserPart_def]; rfl

private lemma kinserCycleIndex_symm_val {r : ℕ} (hr : 4 ≤ r) {i : Fin r}
    (hi : i ∈ Matroid.kinserCycle r) :
    (kinserCycleIndex hr ((kinserCycleIndex hr).symm ⟨i, mem_kinserCycle_iff.mp hi⟩)).1 = i :=
  congrArg Subtype.val ((kinserCycleIndex hr).apply_symm_apply _)

private lemma kinserCycleNext_step {r : ℕ} (hr : 4 ≤ r) (k : Fin (r - 1)) :
    have : NeZero (r - 1) := ⟨by omega⟩
    Matroid.kinserCycleNext r (kinserCycleIndex hr k).1 = (kinserCycleIndex hr (k + 1)).1 := by
  have : NeZero (r - 1) := ⟨by omega⟩
  have hone : (1 : Fin (r - 1)).1 = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hnext : ∀ x : Fin r, x.1 ≠ 1 → (Matroid.kinserCycleNext r x).1 =
      if x.1 = 0 then 2 else if x.1 + 1 < r then x.1 + 1 else 0 := fun x hx1 ↦ by
    rw [Matroid.kinserCycleNext_def]; split_ifs <;> simp_all
  have hval : ∀ m : Fin (r - 1), (kinserCycleIndex hr m).1.1 = if m.1 = 0 then 0 else m.1 + 1 :=
    fun m ↦ by simp only [kinserCycleIndex, Equiv.coe_fn_mk]; split_ifs <;> rfl
  apply Fin.ext
  rw [hnext _ (kinserCycleIndex hr k).2, hval k, hval (k + 1)]
  by_cases hk0 : k.1 = 0
  · simp [hk0, show (k + 1).1 = 1 by rw [Fin.val_add, hone, hk0, Nat.mod_eq_of_lt (by omega)]]
  · by_cases hklast : k.1 + 1 = r - 1
    · rw [show (k + 1).1 = 0 by rw [Fin.val_add, hone, hklast, Nat.mod_self]]
      split_ifs <;> omega
    · rw [show (k + 1).1 = k.1 + 1 by rw [Fin.val_add, hone, Nat.mod_eq_of_lt (by omega)]]
      split_ifs <;> omega

private lemma kinserCycleNext_mem_cycle {r : ℕ} (hr : 4 ≤ r) {i : Fin r}
    (hi : i ∈ Matroid.kinserCycle r) : Matroid.kinserCycleNext r i ∈ Matroid.kinserCycle r := by
  have : NeZero (r - 1) := ⟨by omega⟩
  let k := (kinserCycleIndex hr).symm ⟨i, mem_kinserCycle_iff.mp hi⟩
  rw [← kinserCycleIndex_symm_val hr hi, kinserCycleNext_step hr k, mem_kinserCycle_iff]
  exact (kinserCycleIndex hr (k + 1)).2

private lemma kinserCycleNext_ne_self_of_mem {r : ℕ} (hr : 4 ≤ r) {i : Fin r}
    (hi : i ∈ Matroid.kinserCycle r) : Matroid.kinserCycleNext r i ≠ i := by
  have : NeZero (r - 1) := ⟨by omega⟩
  let k := (kinserCycleIndex hr).symm ⟨i, mem_kinserCycle_iff.mp hi⟩
  rw [← kinserCycleIndex_symm_val hr hi, kinserCycleNext_step hr k]
  intro heq
  have h10 := congrArg Fin.val (add_left_cancel (a := k)
    ((add_zero k).trans ((kinserCycleIndex hr).injective (Subtype.ext heq)).symm))
  have hone : (1 : Fin (r - 1)).1 = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_zero, hone] at h10; omega

private lemma kinserCycleNext_twice_ne_self {r : ℕ} (hr : 4 ≤ r) {i : Fin r}
    (hi : i ∈ Matroid.kinserCycle r) :
    Matroid.kinserCycleNext r (Matroid.kinserCycleNext r i) ≠ i := by
  have : NeZero (r - 1) := ⟨by omega⟩
  let k := (kinserCycleIndex hr).symm ⟨i, mem_kinserCycle_iff.mp hi⟩
  rw [← kinserCycleIndex_symm_val hr hi, kinserCycleNext_step hr k, kinserCycleNext_step hr (k + 1)]
  intro heq
  have h20 := congrArg Fin.val (add_left_cancel (a := k) (by
    rw [add_zero, ← add_assoc]
    exact (kinserCycleIndex hr).injective (Subtype.ext heq) : k + (1 + 1) = k + 0))
  have hone : (1 : Fin (r - 1)).1 = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, hone, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at h20; omega

private lemma kinserCycleNext_injOn {r : ℕ} (hr : 4 ≤ r) {i j : Fin r}
    (hi : i ∈ Matroid.kinserCycle r) (hj : j ∈ Matroid.kinserCycle r)
    (heq : Matroid.kinserCycleNext r i = Matroid.kinserCycleNext r j) : i = j := by
  have : NeZero (r - 1) := ⟨by omega⟩
  let ki := (kinserCycleIndex hr).symm ⟨i, mem_kinserCycle_iff.mp hi⟩
  let kj := (kinserCycleIndex hr).symm ⟨j, mem_kinserCycle_iff.mp hj⟩
  rw [← kinserCycleIndex_symm_val hr hi, ← kinserCycleIndex_symm_val hr hj,
    kinserCycleNext_step hr ki, kinserCycleNext_step hr kj] at heq
  have hkk : (kinserCycleIndex hr).symm ⟨i, mem_kinserCycle_iff.mp hi⟩ =
      (kinserCycleIndex hr).symm ⟨j, mem_kinserCycle_iff.mp hj⟩ :=
    add_right_cancel ((kinserCycleIndex hr).injective (Subtype.ext heq))
  rw [← kinserCycleIndex_symm_val hr hi, ← kinserCycleIndex_symm_val hr hj, hkk]

private lemma kinserTransversalMatroid_indep_card_le {r : ℕ} (I : Set (Matroid.kinserElem r))
    (hI : (Matroid.kinserTransversalMatroid r).Indep I) : I.ncard ≤ r + 1 := by
  classical
  let _ : Fintype I := hI.finite.fintype
  rw [Matroid.kinserTransversalMatroid_def, Matroid.transversalMatroid_indep_iff] at hI
  obtain ⟨σ, hσ, _⟩ := hI.2
  simpa [Nat.card_coe_set_eq] using Fintype.card_le_of_injective σ hσ

private lemma kinserTransversalMatroid_witness_base {r : ℕ} (hr : 4 ≤ r)
    (w : Matroid.kinserElem r) (hw : w ∈ Matroid.kinserPart r ⟨1, by omega⟩) :
    ∃ B : Set (Matroid.kinserElem r), (Matroid.kinserTransversalMatroid r).IsBase B ∧
      B.ncard = r + 1 ∧ B ∩ Matroid.kinserPart r ⟨1, by omega⟩ = {w} := by
  classical
  replace hw : w.1 = ⟨1, by omega⟩ := mem_kinserPart_iff.mp hw
  let e01 : Matroid.kinserElem r := ⟨⟨0, by omega⟩, ⟨1, by simp; omega⟩⟩
  let τ : Option (Fin r) → Matroid.kinserElem r
    | none => e01
    | some j => if hj : j.1 = 1 then w
        else ⟨Matroid.kinserCycleNext r j, ⟨0, by
          simp [mem_kinserCycle_iff.mp (kinserCycleNext_mem_cycle hr (mem_kinserCycle_iff.mpr hj))]
          omega⟩⟩
  have hτ_inj : Injective τ := by
    rintro (_ | j₁) (_ | j₂) h
    · rfl
    · dsimp [τ] at h; by_cases hj2 : j₂.1 = 1 <;> simp only [hj2, ↓reduceDIte] at h
      · exact absurd (congrArg (fun x : Matroid.kinserElem r ↦ x.1.1) h) (by simp [e01, hw])
      · exact absurd (congrArg (fun x : Matroid.kinserElem r ↦ (x.2 : ℕ)) h) (by simp [e01])
    · dsimp [τ] at h; by_cases hj1 : j₁.1 = 1 <;> simp only [hj1, ↓reduceDIte] at h
      · exact absurd (congrArg (fun x : Matroid.kinserElem r ↦ x.1.1) h) (by simp [e01, hw])
      · exact absurd (congrArg (fun x : Matroid.kinserElem r ↦ (x.2 : ℕ)) h) (by simp [e01])
    · dsimp [τ] at h; by_cases hj1 : j₁.1 = 1 <;> by_cases hj2 : j₂.1 = 1 <;>
        simp only [hj1, hj2, ↓reduceDIte] at h
      · exact congrArg some (Fin.ext (hj1.trans hj2.symm))
      · exact absurd (by simpa [hw] using congrArg (fun x : Matroid.kinserElem r ↦ x.1.1) h.symm)
          (mem_kinserCycle_iff.mp (kinserCycleNext_mem_cycle hr (mem_kinserCycle_iff.mpr hj2)))
      · exact absurd (by simpa [hw] using congrArg (fun x : Matroid.kinserElem r ↦ x.1.1) h)
          (mem_kinserCycle_iff.mp (kinserCycleNext_mem_cycle hr (mem_kinserCycle_iff.mpr hj1)))
      · exact congrArg some (kinserCycleNext_injOn hr (mem_kinserCycle_iff.mpr hj1)
          (mem_kinserCycle_iff.mpr hj2) (congrArg (fun x : Matroid.kinserElem r ↦ x.1) h))
  have hτ_mem : ∀ ι : Option (Fin r), τ ι ∈ Matroid.kinserTransversalFamily r ι := by
    rintro (_ | j)
    · rw [Matroid.kinserTransversalFamily_def]; exact Set.mem_univ _
    · rw [Matroid.kinserTransversalFamily_def]; by_cases hj : j.1 = 1
      · simp only [τ, hj, ↓reduceDIte, ↓reduceIte]
        rw [mem_kinserPart_iff, hw, show j = ⟨1, by omega⟩ from Fin.ext hj]
      · simp only [τ, hj, ↓reduceDIte, ↓reduceIte]
        exact ⟨kinserCycleNext_mem_cycle hr (mem_kinserCycle_iff.mpr hj),
          kinserCycleNext_ne_self_of_mem hr (mem_kinserCycle_iff.mpr hj),
          kinserCycleNext_twice_ne_self hr (mem_kinserCycle_iff.mpr hj)⟩
  let B := Set.range τ
  have hB_ind : (Matroid.kinserTransversalMatroid r).Indep B := by
    rw [Matroid.kinserTransversalMatroid_def, Matroid.transversalMatroid_indep_iff]
    refine ⟨Set.subset_univ _, ?_⟩
    let g : B → Option (Fin r) := fun x ↦ Classical.choose x.2
    have hg : ∀ x : B, τ (g x) = x.1 := fun x ↦ Classical.choose_spec x.2
    refine ⟨g, fun a b hab ↦ Subtype.ext ((hg a).symm.trans (hab ▸ hg b)), fun x ↦ ?_⟩
    rw [← hg x]; exact hτ_mem (g x)
  have hB_card : B.ncard = r + 1 := by
    rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hτ_inj, Nat.card_eq_fintype_card,
      Fintype.card_option, Fintype.card_fin]
  have hB_base : (Matroid.kinserTransversalMatroid r).IsBase B := by
    rw [Matroid.isBase_iff_maximal_indep]
    refine ⟨hB_ind, fun I hI hBI ↦
      (Set.eq_of_subset_of_ncard_le hBI
        (by have := kinserTransversalMatroid_indep_card_le I hI; omega) hI.finite).symm.subset⟩
  refine ⟨B, hB_base, hB_card, Set.ext fun x ↦ ?_⟩
  simp only [Set.mem_inter_iff, mem_kinserPart_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨_ | j, rfl⟩, hx1⟩
    · exact absurd (congrArg Fin.val hx1) (by simp [e01])
    · dsimp [τ] at hx1 ⊢
      by_cases hj : j.1 = 1
      · simp [hj]
      · simp only [hj, ↓reduceDIte] at hx1
        exact absurd (congrArg Fin.val hx1)
          (mem_kinserCycle_iff.mp (kinserCycleNext_mem_cycle hr (mem_kinserCycle_iff.mpr hj)))
  · rintro rfl; exact ⟨⟨some ⟨1, by omega⟩, by simp [τ]⟩, hw⟩

/-- Rank of the un-truncated transversal matroid `kinserTransversalMatroid r` (`final2.tex:408`):
`r + 1` for `4 ≤ r`. -/
theorem kinserTransversalMatroid_rank {r : ℕ} (hr : 4 ≤ r) :
    (Matroid.kinserTransversalMatroid r).rank = r + 1 := by
  let w : Matroid.kinserElem r := ⟨⟨1, by omega⟩, ⟨0, by simp⟩⟩
  obtain ⟨B, hB, hBcard, _⟩ :=
    kinserTransversalMatroid_witness_base hr w (mem_kinserPart_iff.mpr rfl)
  rw [← hB.ncard_eq_rank, hBcard]

/-- `final2.tex:417`: `{e, f} = kinserPart r 1` is a 2-element cocircuit (series pair) in the
transversal matroid `kinserTransversalMatroid r` (`4 ≤ r`). -/
theorem kinserTransversalMatroid_series_pair {r : ℕ} (hr : 4 ≤ r) :
    (Matroid.kinserTransversalMatroid r).IsCocircuit (Matroid.kinserPart r ⟨1, by omega⟩) ∧
      (Matroid.kinserPart r ⟨1, by omega⟩).ncard = 2 ∧
      ∀ e ∈ Matroid.kinserPart r ⟨1, by omega⟩, ∀ f ∈ Matroid.kinserPart r ⟨1, by omega⟩,
        e ≠ f → (Matroid.kinserTransversalMatroid r)✶.Parallel e f := by
  let M := Matroid.kinserTransversalMatroid r
  let K := Matroid.kinserPart r ⟨1, by omega⟩
  let e₀ : Matroid.kinserElem r := ⟨⟨1, by omega⟩, ⟨0, by simp⟩⟩
  let e₁ : Matroid.kinserElem r := ⟨⟨1, by omega⟩, ⟨1, by simp⟩⟩
  have he₀₁ : e₀ ≠ e₁ := fun h ↦ by simpa [e₀, e₁] using congrArg (fun x ↦ (x.2 : ℕ)) h
  have hK_eq : K = {e₀, e₁} := Set.ext fun x ↦ by
    rw [show x ∈ K ↔ x.1 = ⟨1, by omega⟩ from mem_kinserPart_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases x with ⟨i, j⟩
    refine ⟨fun hi ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ rfl) (fun h ↦ h ▸ rfl)⟩
    dsimp only at hi; subst hi; change Fin 2 at j
    fin_cases j <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hK_card : K.ncard = 2 := by rw [hK_eq, Set.ncard_pair he₀₁]
  have hM_rank : M.rank = r + 1 := kinserTransversalMatroid_rank hr
  have hnot_span : ¬ M.Spanning (M.E \ K) := by
    intro hsp
    rw [spanning_iff_rk_eq_rank M Set.sdiff_subset, hM_rank] at hsp
    obtain ⟨I, hI⟩ := M.exists_isBasis (M.E \ K) Set.sdiff_subset
    have hIc : I.ncard = r + 1 := by rw [← hI.rk_eq_ncard, hsp]
    have hIind : (Matroid.kinserTransversalMatroid r).Indep I := hI.indep
    rw [Matroid.kinserTransversalMatroid_def, Matroid.transversalMatroid_indep_iff] at hIind
    obtain ⟨σ, hσ, hσA⟩ := hIind.2
    let _ : Fintype I := hI.indep.finite.fintype
    have hnot_some1 : ∀ x : I, σ x ≠ some ⟨1, by omega⟩ := fun x heq ↦ by
      have hxA := hσA x; rw [heq, Matroid.kinserTransversalFamily_def] at hxA
      simp only [↓reduceIte] at hxA; exact (hI.subset x.2).2 hxA
    have hle := Fintype.card_le_of_injective (fun x : I ↦
        (⟨σ x, Finset.mem_erase.mpr ⟨hnot_some1 x, Finset.mem_univ _⟩⟩ :
          (Finset.univ.erase (some ⟨1, by omega⟩ : Option (Fin r)))))
      fun _ _ h ↦ hσ (Subtype.mk.inj h)
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_option, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, hIc] at hle; omega
  have hcocirc : M.IsCocircuit K := by
    rw [Matroid.isCocircuit_iff_minimal_compl_nonspanning']
    refine ⟨⟨hnot_span, Matroid.kinserTransversalMatroid_ground r ▸ Set.subset_univ _⟩,
      fun X ⟨hXnsp, _⟩ hXK ↦ by_contra fun hKX ↦ ?_⟩
    obtain ⟨z, hzK, hzX⟩ := Set.not_subset.mp hKX
    obtain ⟨B, hB, _, hBK⟩ := kinserTransversalMatroid_witness_base hr z hzK
    refine hXnsp (hB.spanning.superset fun b hb ↦
      ⟨Matroid.kinserTransversalMatroid_ground r ▸ Set.mem_univ _, fun hbX ↦ ?_⟩)
    have hbz : b ∈ ({z} : Set (Matroid.kinserElem r)) := hBK ▸ ⟨hb, hXK hbX⟩
    exact hzX (Set.mem_singleton_iff.mp hbz ▸ hbX)
  refine ⟨hcocirc, hK_card, fun e he f hf hef ↦ ?_⟩
  have hKef : K = {e, f} := Set.Subset.antisymm
    (fun x hx ↦ by
      rcases (hK_eq ▸ hx : x ∈ ({e₀, e₁} : Set _)) with rfl | rfl <;>
        rcases (hK_eq ▸ he : e ∈ ({e₀, e₁} : Set _)) with rfl | rfl <;>
          rcases (hK_eq ▸ hf : f ∈ ({e₀, e₁} : Set _)) with rfl | rfl <;>
            simp_all)
    (Set.pair_subset he hf)
  exact (Matroid.parallel_iff_isCircuit_of_ne hef).mpr (hKef ▸ hcocirc.isCircuit)

/-- `final2.tex:489`: `kinserTransversalMatroid r` is representable over any infinite field `K`. -/
theorem kinserTransversalMatroid_isRepresentableOver {K : Type*} [Field K] [Infinite K]
    (r : ℕ) : (Matroid.kinserTransversalMatroid r).IsRepresentableOver K := by
  rw [Matroid.kinserTransversalMatroid_def]
  exact Matroid.transversalMatroid_isRepresentableOver Set.finite_univ _

/-- `final2.tex:485`: for every `r`, `kinserMatroid r` is representable over any infinite field
`K`. -/
theorem kinserMatroid_isRepresentableOver {K : Type*} [Field K] [Infinite K] (r : ℕ) :
    (Matroid.kinserMatroid r).IsRepresentableOver K :=
  Matroid.kinserMatroid_isRepresentableOver r

/-- `final2.tex:493`: for `4 ≤ r` and `i.1 ≠ 1`, `kinserPart r 1 ∪ kinserPart r i` is a
circuit–hyperplane of `kinserMatroid r`. -/
theorem kinserMatroid_isCircuitHyperplane_pair {r : ℕ} (hr : 4 ≤ r) {i : Fin r}
    (hi : i.1 ≠ 1) :
    (Matroid.kinserMatroid r).IsCircuitHyperplane
      (Matroid.kinserPart r ⟨1, by omega⟩ ∪ Matroid.kinserPart r i) :=
  Matroid.kinserMatroid_isCircuitHyperplane_pair hr hi

/-- Lemma 3.7 (`final2.tex:501-504`): for `4 ≤ r`, `kinserMatroidRelax r` does not
belong to `\mathcal{K}_r`. -/
theorem kinserMatroidRelax_not_isInKinserClass {r : ℕ} (hr : 4 ≤ r) :
    ¬ (Matroid.kinserMatroidRelax r).IsInKinserClass r :=
  Matroid.kinserMatroidRelax_not_isInKinserClass hr

/-- Lemma 3.7 (`final2.tex:501-504`): for `4 ≤ r`, `kinserMatroidRelax r` is not
linearly representable over any division ring `K`. -/
theorem kinserMatroidRelax_not_isRepresentableOver {K : Type*} [DivisionRing K]
    {r : ℕ} (hr : 4 ≤ r) : ¬ (Matroid.kinserMatroidRelax r).IsRepresentableOver K :=
  Matroid.kinserMatroidRelax_not_isRepresentableOver hr

/-- Lemma 3.8 (`final2.tex:508-511`): for `4 ≤ r` and `i.1 ∉ {0, 1}`,
`kinserMatroidDoubleRelax r i` is representable over every infinite field `K`. -/
theorem kinserMatroidDoubleRelax_isRepresentableOver {K : Type*} [Field K] [Infinite K]
    {r : ℕ} (hr : 4 ≤ r) {i : Fin r} (hi0 : i.1 ≠ 0) (hi1 : i.1 ≠ 1) :
    (Matroid.kinserMatroidDoubleRelax r i).IsRepresentableOver K :=
  Matroid.kinserMatroidDoubleRelax_isRepresentableOver hr hi0 hi1

end Chapter3KinserMatroids

/-! ### Chapter 3, Sections 3–4: Minor Closure, Reductions, and Direct Sums
(`final2.tex:513-616`) -/

section Chapter3MinorsAndSums

variable {α : Type*}

/-- Deletion closure of `\mathcal{K}_n` (`final2.tex:533`). -/
theorem IsInKinserClass.delete {M : Matroid α} {n : ℕ} (hM : M.IsInKinserClass n)
    (D : Set α) : (M ＼ D).IsInKinserClass n := by
  have hn : 4 ≤ n := hM.four_le
  rw [Matroid.isInKinserClass_iff, and_iff_right hn]
  intro X
  rw [Matroid.kinserLHS_def _ hn, Matroid.kinserRHS_def _ hn]
  simp only [M.delete_rk_eq, Set.union_sdiff_distrib]
  have hspec := ((Matroid.isInKinserClass_iff M n).mp hM).2 (fun i ↦ X i \ D)
  rwa [Matroid.kinserLHS_def M hn, Matroid.kinserRHS_def M hn] at hspec

/-- Single-element deletion closure of `\mathcal{K}_n` (`final2.tex:533`). -/
theorem IsInKinserClass.deleteElem {M : Matroid α} {n : ℕ} (hM : M.IsInKinserClass n)
    (e : α) : (M ＼ {e}).IsInKinserClass n :=
  IsInKinserClass.delete hM {e}

/-- Single-element contraction closure of `\mathcal{K}_n` (`final2.tex:520-532`), distinguishing
the `M.rk {e} = 0` (`M.IsLoop e` or `e ∉ M.E`) case from the non-loop case via
`X' i := insert e (X i)`. -/
theorem IsInKinserClass.contractElem {M : Matroid α} [M.RankFinite] {n : ℕ}
    (hM : M.IsInKinserClass n) (e : α) : (M ／ {e}).IsInKinserClass n := by
  have hn : 4 ≤ n := hM.four_le
  rw [Matroid.isInKinserClass_iff, and_iff_right hn]
  intro X
  by_cases hre : M.rk {e} = 0
  · have hrk : ∀ S : Set α, (M ／ {e}).rk S = M.rk S := fun S ↦ by
      have hadd := contractElem_rk_add_rk_eq M e S
      have hsub := M.rk_submod S {e}
      have hle : M.rk S ≤ M.rk (insert e S) := M.rk_mono (Set.subset_insert e S)
      rw [Set.union_singleton] at hsub
      omega
    rw [Matroid.kinserLHS_def _ hn, Matroid.kinserRHS_def _ hn]
    simp_rw [hrk]
    have hspec := ((Matroid.isInKinserClass_iff M n).mp hM).2 X
    rwa [Matroid.kinserLHS_def M hn, Matroid.kinserRHS_def M hn] at hspec
  · have hrk_e : M.rk {e} = 1 := by
      have hle : M.rk {e} ≤ ({e} : Set α).ncard := M.rk_le_ncard (Set.finite_singleton e)
      rw [Set.ncard_singleton] at hle
      omega
    let X' : Fin n → Set α := fun i ↦ insert e (X i)
    have hrk : ∀ S : Set α, M.rk (insert e S) = (M ／ {e}).rk S + 1 := fun S ↦ by
      have hadd := contractElem_rk_add_rk_eq M e S; omega
    have hu2 : ∀ A B : Set α, insert e A ∪ insert e B = insert e (A ∪ B) := fun A B ↦ by
      ext z; simp; tauto
    have hspec := ((Matroid.isInKinserClass_iff M n).mp hM).2 X'
    rw [Matroid.kinserLHS_def M hn, Matroid.kinserRHS_def M hn] at hspec
    simp only [X', hu2, hrk, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      mul_one] at hspec
    rw [Matroid.kinserLHS_def _ hn, Matroid.kinserRHS_def _ hn]
    omega

/-- Arbitrary-set contraction closure of `\mathcal{K}_n` under `[M.RankFinite]`. -/
theorem IsInKinserClass.contract {M : Matroid α} [M.RankFinite] {n : ℕ}
    (hM : M.IsInKinserClass n) (C : Set α) : (M ／ C).IsInKinserClass n := by
  have hn : 4 ≤ n := hM.four_le
  rw [Matroid.isInKinserClass_iff, and_iff_right hn]
  intro X
  let c := M.rk C
  let X' : Fin n → Set α := fun i ↦ X i ∪ C
  have hrk : ∀ S : Set α, M.rk (S ∪ C) = (M ／ C).rk S + c := fun S ↦
    (M.contract_rk_add_rk_eq C S).symm
  have hu2 : ∀ A B : Set α, (A ∪ C) ∪ (B ∪ C) = (A ∪ B) ∪ C := fun A B ↦ by tauto_set
  have hspec := ((Matroid.isInKinserClass_iff M n).mp hM).2 X'
  rw [Matroid.kinserLHS_def M hn, Matroid.kinserRHS_def M hn] at hspec
  simp only [X', hu2, hrk, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hspec
  rw [Matroid.kinserLHS_def _ hn, Matroid.kinserRHS_def _ hn]
  omega

/-- Lemma 3.9 (`final2.tex:515-534`): minor closure of `\mathcal{K}_n` on finite-rank
matroids. -/
theorem IsInKinserClass.minor {M N : Matroid α} [M.RankFinite] {n : ℕ}
    (hM : M.IsInKinserClass n) (hNM : N ≤m M) : N.IsInKinserClass n := by
  obtain ⟨C, D, rfl⟩ := hNM
  exact IsInKinserClass.delete (IsInKinserClass.contract hM C) D

/-- Lemma 3.9 (`final2.tex:515-534`): finite matroids in `\mathcal{K}_n` form a
minor-closed class (`Matroid.IsMinorClosedClass`). -/
theorem isMinorClosedClass_finiteKinserClass (n : ℕ) :
    Matroid.IsMinorClosedClass (fun {γ} (M : Matroid γ) ↦ M.Finite ∧ M.IsInKinserClass n) := by
  rintro γ δ M N hMN ⟨hMfin, hMK⟩
  obtain ⟨M', hM'M, hM'N⟩ := Matroid.hasIsoMinor_iff.mp hMN
  have hM'fin : M'.Finite := ⟨M.ground_finite.subset hM'M.subset⟩
  obtain ⟨e⟩ := hM'N
  have hNfin : N.Finite := by
    refine ⟨Set.finite_coe_iff.mp ?_⟩
    have : Finite M'.E := hM'fin.ground_finite
    exact Finite.of_equiv M'.E e.toEquiv
  exact ⟨hNfin, (e.isInKinserClass_iff n).mp (IsInKinserClass.minor hMK hM'M)⟩

/-- Lemma 3.10 (`final2.tex:536-549`): any bad family `X` for Kinser inequality `n` in
`M` can be replaced by a family `I` of independent sets (`I i ⊆ X i` a basis of `X i`). -/
theorem exists_badFamily_indep (M : Matroid α) {n : ℕ} (hn : 4 ≤ n)
    {X : Fin n → Set α} (hX : ∀ i, X i ⊆ M.E) (hbad : M.kinserRHS n X < M.kinserLHS n X) :
    ∃ I : Fin n → Set α, (∀ i, M.Indep (I i)) ∧ (∀ i, I i ⊆ X i) ∧
      M.kinserRHS n I < M.kinserLHS n I := by
  classical
  choose I hI using fun i ↦ M.exists_isBasis (X i) (hX i)
  have hrk1 : ∀ i, M.rk (I i) = M.rk (X i) := fun i ↦ by
    rw [← M.rk_closure_eq (I i), (hI i).closure_eq_closure, M.rk_closure_eq]
  have hrk2 : ∀ i j, M.rk (I i ∪ I j) = M.rk (X i ∪ X j) := fun i j ↦ by
    rw [← M.rk_closure_eq (I i ∪ I j), M.closure_union_congr_left (hI i).closure_eq_closure,
      M.closure_union_congr_right (hI j).closure_eq_closure, M.rk_closure_eq]
  have hrk3 : ∀ i j k, M.rk (I i ∪ I j ∪ I k) = M.rk (X i ∪ X j ∪ X k) := fun i j k ↦ by
    rw [← M.rk_closure_eq (I i ∪ I j ∪ I k),
      M.closure_union_congr_left (M.closure_union_congr_left (hI i).closure_eq_closure),
      M.closure_union_congr_left (M.closure_union_congr_right (hI j).closure_eq_closure),
      M.closure_union_congr_right (hI k).closure_eq_closure, M.rk_closure_eq]
  refine ⟨I, fun i ↦ (hI i).indep, fun i ↦ (hI i).subset, ?_⟩
  rw [Matroid.kinserRHS_def M hn, Matroid.kinserLHS_def M hn] at hbad ⊢
  simpa only [hrk1, hrk2, hrk3] using hbad

/-- Lemma 3.11 (`final2.tex:551-566`): any bad family `X` for Kinser inequality `n` in
`M` can be replaced by a family `F` of flats (`F i = M.closure (X i)`). -/
theorem exists_badFamily_isFlat (M : Matroid α) {n : ℕ} (hn : 4 ≤ n)
    {X : Fin n → Set α} (hbad : M.kinserRHS n X < M.kinserLHS n X) :
    ∃ F : Fin n → Set α, (∀ i, M.IsFlat (F i)) ∧ (∀ i, X i ∩ M.E ⊆ F i) ∧
      M.kinserRHS n F < M.kinserLHS n F := by
  let F : Fin n → Set α := fun i ↦ M.closure (X i)
  have hrk1 : ∀ i, M.rk (F i) = M.rk (X i) := fun i ↦ M.rk_closure_eq (X i)
  have hrk2 : ∀ i j, M.rk (F i ∪ F j) = M.rk (X i ∪ X j) := fun i j ↦ by
    rw [← M.rk_closure_eq (F i ∪ F j), M.closure_union_congr_left (M.closure_closure (X i)),
      M.closure_union_congr_right (M.closure_closure (X j)), M.rk_closure_eq]
  have hrk3 : ∀ i j k, M.rk (F i ∪ F j ∪ F k) = M.rk (X i ∪ X j ∪ X k) := fun i j k ↦ by
    rw [← M.rk_closure_eq (F i ∪ F j ∪ F k),
      M.closure_union_congr_left (M.closure_union_congr_left (M.closure_closure (X i))),
      M.closure_union_congr_left (M.closure_union_congr_right (M.closure_closure (X j))),
      M.closure_union_congr_right (M.closure_closure (X k)), M.rk_closure_eq]
  refine ⟨F, fun i ↦ M.isFlat_closure (X i), fun i ↦ M.inter_ground_subset_closure (X i), ?_⟩
  rw [Matroid.kinserRHS_def M hn, Matroid.kinserLHS_def M hn] at hbad ⊢
  simpa only [hrk1, hrk2, hrk3] using hbad

/-- Direct-sum rank formula (Definition 3.12, `final2.tex:570-573`):
`(M₁ ⊕ M₂).rk X = M₁.rk (X ∩ M₁.E) + M₂.rk (X ∩ M₂.E)`. -/
theorem disjointSum_rk_eq (M₁ M₂ : Matroid α) [M₁.RankFinite] [M₂.RankFinite]
    (h : Disjoint M₁.E M₂.E) (X : Set α) :
    (M₁.disjointSum M₂ h).rk X = M₁.rk (X ∩ M₁.E) + M₂.rk (X ∩ M₂.E) := by
  rw [Matroid.disjointSum_rk h (M₁.isRkFinite_set X) (M₂.isRkFinite_set X),
    M₁.rk_inter_ground, M₂.rk_inter_ground]

/-- Lemma 3.13 (`final2.tex:575-616`): `\mathcal{K}_n` is closed under disjoint
direct sums of finite-rank matroids. -/
theorem isInKinserClass_disjointSum {M₁ M₂ : Matroid α} [M₁.RankFinite] [M₂.RankFinite]
    (h : Disjoint M₁.E M₂.E) {n : ℕ} (h₁ : M₁.IsInKinserClass n) (h₂ : M₂.IsInKinserClass n) :
    (M₁.disjointSum M₂ h).IsInKinserClass n := by
  have hn : 4 ≤ n := h₁.four_le
  rw [Matroid.isInKinserClass_iff, and_iff_right hn]
  intro X
  have hrk : ∀ S : Set α, (M₁.disjointSum M₂ h).rk S = M₁.rk S + M₂.rk S := fun S ↦
    Matroid.disjointSum_rk h (M₁.isRkFinite_set S) (M₂.isRkFinite_set S)
  have hlhs : (M₁.disjointSum M₂ h).kinserLHS n X = M₁.kinserLHS n X + M₂.kinserLHS n X := by
    rw [Matroid.kinserLHS_def _ hn, Matroid.kinserLHS_def M₁ hn, Matroid.kinserLHS_def M₂ hn]
    simp only [hrk, Finset.sum_add_distrib]; omega
  have hrhs : (M₁.disjointSum M₂ h).kinserRHS n X = M₁.kinserRHS n X + M₂.kinserRHS n X := by
    rw [Matroid.kinserRHS_def _ hn, Matroid.kinserRHS_def M₁ hn, Matroid.kinserRHS_def M₂ hn]
    simp only [hrk, Finset.sum_add_distrib]; omega
  rw [hlhs, hrhs]
  exact Nat.add_le_add (((Matroid.isInKinserClass_iff M₁ n).mp h₁).2 X)
    (((Matroid.isInKinserClass_iff M₂ n).mp h₂).2 X)

/-- Direct-sum closure of `\mathcal{K}_\infty` (`final2.tex:629`). -/
theorem isInKinserClassInf_disjointSum {M₁ M₂ : Matroid α} [M₁.RankFinite] [M₂.RankFinite]
    (h : Disjoint M₁.E M₂.E) (h₁ : M₁.IsInKinserClassInf) (h₂ : M₂.IsInKinserClassInf) :
    (M₁.disjointSum M₂ h).IsInKinserClassInf := by
  rw [Matroid.isInKinserClassInf_iff] at h₁ h₂ ⊢
  exact fun _ hn ↦ isInKinserClass_disjointSum h (h₁ hn) (h₂ hn)

end Chapter3MinorsAndSums

/-! ### Chapter 4: The Kinser Hierarchy and `\mathcal{K}_4 = \mathcal{K}_4^*`
(`final2.tex:619-930`) -/

section Chapter4HierarchyAndDuality

variable {α : Type*}

/-- Oxley Prop. 6.4.8 (`final2.tex:636`): the Fano matroid `F_7` is representable over a field
`K` if and only if `K` has characteristic `2` (`(2 : K) = 0`). -/
theorem fanoMatroid_isRepresentableOver_iff {K : Type*} [Field K] :
    Matroid.fanoMatroid.IsRepresentableOver K ↔ (2 : K) = 0 :=
  Matroid.fanoMatroid_isRepresentableOver_iff

/-- Oxley Prop. 6.4.8 (`final2.tex:636`): the Non-Fano matroid `F_7^-` is representable over a
field `K` if and only if `char K ≠ 2` (`(2 : K) ≠ 0`). -/
theorem nonFanoMatroid_isRepresentableOver_iff {K : Type*} [Field K] :
    Matroid.nonFanoMatroid.IsRepresentableOver K ↔ (2 : K) ≠ 0 :=
  Matroid.nonFanoMatroid_isRepresentableOver_iff

private noncomputable def mapEmbeddingIso {β γ : Type*} (M : Matroid β) (f : β ↪ γ) :
    M.Iso (M.mapEmbedding f) :=
  let hmem : ∀ y : (M.mapEmbedding f).E, ∃ a ∈ M.E, f a = y.1 := fun y ↦ by
    simpa [Matroid.mapEmbedding_ground_eq] using y.2
  let g : M.E ≃ (M.mapEmbedding f).E :=
    { toFun := fun x ↦ ⟨f x.1, by rw [Matroid.mapEmbedding_ground_eq]; exact ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨(hmem y).choose, (hmem y).choose_spec.1⟩
      left_inv := fun x ↦ Subtype.ext <| f.injective (hmem _).choose_spec.2
      right_inv := fun y ↦ Subtype.ext (hmem y).choose_spec.2 }
  Matroid.Iso.ofForallIndep g fun I ↦ by
    have himg : ((↑) '' (g '' I) : Set γ) = f '' ((↑) '' I) := by
      ext b; constructor
      · rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩; exact ⟨x.1, ⟨x, hxI, rfl⟩, rfl⟩
      · rintro ⟨a, ⟨⟨a', haM⟩, haI, rfl⟩, rfl⟩
        exact ⟨⟨f a', by rw [Matroid.mapEmbedding_ground_eq]; exact ⟨a', haM, rfl⟩⟩,
          ⟨⟨a', haM⟩, haI, rfl⟩, rfl⟩
    rw [himg, Matroid.mapEmbedding_indep_iff, f.injective.preimage_image]
    exact iff_self_and.mpr fun _ ↦ Set.image_subset_range f _

private lemma disjointSum_delete_right (M₁ M₂ : Matroid α)
    (h : Disjoint M₁.E M₂.E) : (M₁.disjointSum M₂ h) ＼ M₂.E = M₁ := by
  refine Matroid.ext_indep ?_ fun I hIE ↦ ?_
  · rw [Matroid.delete_ground, Matroid.disjointSum_ground_eq, Set.union_sdiff_distrib,
      Set.sdiff_self, Set.union_empty, h.sdiff_eq_left]
  · rw [Matroid.delete_ground, Matroid.disjointSum_ground_eq, Set.union_sdiff_distrib,
      Set.sdiff_self, Set.union_empty, h.sdiff_eq_left] at hIE
    rw [Matroid.delete_indep_iff, Matroid.disjointSum_indep_iff,
      Set.inter_eq_self_of_subset_left hIE, (h.mono_left hIE).inter_eq]
    exact ⟨fun ⟨⟨hI, _⟩, _⟩ ↦ hI,
      fun hI ↦ ⟨⟨hI, M₂.empty_indep, hIE.trans Set.subset_union_left⟩, h.mono_left hIE⟩⟩

private lemma disjointSum_delete_left (M₁ M₂ : Matroid α)
    (h : Disjoint M₁.E M₂.E) : (M₁.disjointSum M₂ h) ＼ M₁.E = M₂ := by
  rw [Matroid.disjointSum_comm]
  exact disjointSum_delete_right M₂ M₁ h.symm

/-- Left summand embedding `fanoMatroid` into `Fin 7 ⊕ Fin 7` for `F_7 ⊕ F_7^-`. -/
noncomputable def fanoLeft : Matroid (Fin 7 ⊕ Fin 7) :=
  Matroid.fanoMatroid.mapEmbedding Function.Embedding.inl

/-- Right summand embedding `nonFanoMatroid` into `Fin 7 ⊕ Fin 7` for `F_7 ⊕ F_7^-`. -/
noncomputable def nonFanoRight : Matroid (Fin 7 ⊕ Fin 7) :=
  Matroid.nonFanoMatroid.mapEmbedding Function.Embedding.inr

private lemma disjoint_fanoLeft_nonFanoRight : Disjoint fanoLeft.E nonFanoRight.E := by
  rw [fanoLeft, nonFanoRight, Matroid.mapEmbedding_ground_eq, Matroid.mapEmbedding_ground_eq]
  exact Set.disjoint_left.mpr fun _ ⟨_, _, ha⟩ ⟨_, _, hb⟩ ↦ by
    change Sum.inl _ = _ at ha; change Sum.inr _ = _ at hb; rw [← ha] at hb; cases hb

/-- Direct sum `F_7 ⊕ F_7^-` on `Fin 7 ⊕ Fin 7` (`final2.tex:631-637`). -/
noncomputable def fanoDisjointSumNonFano : Matroid (Fin 7 ⊕ Fin 7) :=
  fanoLeft.disjointSum nonFanoRight disjoint_fanoLeft_nonFanoRight

/-- Lemma 4.1 (`final2.tex:623-637`): representable matroids are properly
contained in `\mathcal{K}_\infty`, witnessed by `F_7 ⊕ F_7^-` (`fanoDisjointSumNonFano`), which
is finite and lies in `\mathcal{K}_\infty` yet is not linearly representable over any field `K`. -/
theorem fanoDisjointSumNonFano_props :
    fanoDisjointSumNonFano.Finite ∧ fanoDisjointSumNonFano.IsInKinserClassInf ∧
      ∀ (K : Type*) [Field K], ¬ fanoDisjointSumNonFano.IsRepresentableOver K := by
  have hfin : fanoDisjointSumNonFano.Finite := ⟨Set.toFinite _⟩
  have hL_iso : Matroid.fanoMatroid.IsIso fanoLeft :=
    ⟨mapEmbeddingIso Matroid.fanoMatroid Function.Embedding.inl⟩
  have hR_iso : Matroid.nonFanoMatroid.IsIso nonFanoRight :=
    ⟨mapEmbeddingIso Matroid.nonFanoMatroid Function.Embedding.inr⟩
  have hL_kin : fanoLeft.IsInKinserClassInf :=
    hL_iso.isInKinserClassInf_iff.mp
      (matroid_isRepresentableOver_isInKinserClassInf Matroid.isBinary_fanoMatroid)
  have hR_kin : nonFanoRight.IsInKinserClassInf :=
    hR_iso.isInKinserClassInf_iff.mp (matroid_isRepresentableOver_isInKinserClassInf
      (nonFanoMatroid_isRepresentableOver_iff.mpr (by decide : (2 : ZMod 3) ≠ 0)))
  have _ : fanoLeft.RankFinite := inferInstance
  have _ : nonFanoRight.RankFinite := inferInstance
  refine ⟨hfin, isInKinserClassInf_disjointSum disjoint_fanoLeft_nonFanoRight hL_kin hR_kin,
    fun K _ hrep ↦ ?_⟩
  have hL_rep : Matroid.fanoMatroid.IsRepresentableOver K := by
    refine hL_iso.isRepresentableOver_iff.mpr ?_
    rw [← disjointSum_delete_right fanoLeft nonFanoRight disjoint_fanoLeft_nonFanoRight]
    exact hrep.delete _
  have hR_rep : Matroid.nonFanoMatroid.IsRepresentableOver K := by
    refine hR_iso.isRepresentableOver_iff.mpr ?_
    rw [← disjointSum_delete_left fanoLeft nonFanoRight disjoint_fanoLeft_nonFanoRight]
    exact hrep.delete _
  exact (nonFanoMatroid_isRepresentableOver_iff.mp hR_rep)
    (fanoMatroid_isRepresentableOver_iff.mp hL_rep)

/-- Lemma 4.2 (`final2.tex:639-672`): `\mathcal{K}_n ⊇ \mathcal{K}_{n+1}` for all
`4 ≤ n`, proved by setting `X_{n+1} = X_n`. -/
theorem isInKinserClass_of_succ {M : Matroid α} {n : ℕ} (hn : 4 ≤ n)
    (hM : M.IsInKinserClass (n + 1)) : M.IsInKinserClass n := by
  rw [Matroid.isInKinserClass_iff, and_iff_right hn]
  intro X
  let last : Fin n := ⟨n - 1, by omega⟩
  let X' : Fin (n + 1) → Set α := fun i ↦ if h : i.1 < n then X ⟨i.1, h⟩ else X last
  have hspec := ((Matroid.isInKinserClass_iff M (n + 1)).mp hM).2 X'
  rw [Matroid.kinserLHS_def M (by omega), Matroid.kinserRHS_def M (by omega)] at hspec
  let finN : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  let emb : Fin n ↪ Fin (n + 1) := Fin.castLEEmb (Nat.le_succ n)
  have h_eq : ∀ {m : ℕ} (hm : m ≤ n),
      (Finset.univ.filter fun i : Fin (n + 1) ↦ m ≤ i.1).erase finN =
        (Finset.univ.filter fun i : Fin n ↦ m ≤ i.1).map emb := fun hm ↦ by
    ext ⟨k, hk⟩
    simp only [finN, Finset.mem_erase, ne_eq, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, emb, Fin.castLEEmb_apply, Fin.ext_iff, Fin.val_castLE]
    exact ⟨fun ⟨hkne, hkm⟩ ↦ ⟨⟨k, by omega⟩, hkm, rfl⟩,
      fun ⟨⟨i, hi⟩, him, hik⟩ ↦ ⟨by omega, by omega⟩⟩
  have hX'_lt : ∀ i : Fin n, X' (emb i) = X i := fun i ↦ by
    simp only [X', emb, Fin.castLEEmb_apply, Fin.val_castLE, i.isLt, ↓reduceDIte]
  have hX'_last : X' finN = X last := by
    dsimp [X', finN]; simp only [Nat.lt_irrefl n, ↓reduceDIte]
  have hsum_split : ∀ (m : ℕ) (hm : m ≤ n) (f : Fin (n + 1) → ℕ),
      (∑ i : Fin (n + 1) with m ≤ i.1, f i) =
        (∑ i : Fin n with m ≤ i.1, f (emb i)) + f finN := fun m hm f ↦ by
    rw [← Finset.add_sum_erase _ f (a := finN) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩),
      h_eq hm, Finset.sum_map, add_comm]
  have hidx0 : (⟨0, by omega⟩ : Fin (n + 1)) = emb ⟨0, by omega⟩ := Fin.ext rfl
  have hidx1 : (⟨1, by omega⟩ : Fin (n + 1)) = emb ⟨1, by omega⟩ := Fin.ext rfl
  have hidx2 : (⟨2, by omega⟩ : Fin (n + 1)) = emb ⟨2, by omega⟩ := Fin.ext rfl
  have hidxn : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = finN := Fin.ext (by simp [finN])
  have hidxp : ∀ i : Fin n,
      (⟨(emb i).1 - 1, by omega⟩ : Fin (n + 1)) = emb ⟨i.1 - 1, by omega⟩ := fun _ ↦ Fin.ext rfl
  have hidxpN : (⟨finN.1 - 1, by omega⟩ : Fin (n + 1)) = emb last := Fin.ext rfl
  rw [hsum_split 2 (by omega), hsum_split 3 (by omega), hsum_split 2 (by omega),
    hsum_split 3 (by omega)] at hspec
  simp only [hidx0, hidx1, hidx2, hidxn, hidxp, hidxpN, hX'_lt, hX'_last,
    Set.union_assoc, Set.union_self] at hspec
  rw [Matroid.kinserLHS_def M hn, Matroid.kinserRHS_def M hn]
  simp only [Set.union_assoc]
  dsimp [last] at hspec
  omega

/-- Descending chain `\mathcal{K}_m ⊇ \mathcal{K}_n` for `4 ≤ m ≤ n` (`final2.tex:639`). -/
theorem isInKinserClass_of_le {M : Matroid α} {m n : ℕ} (hm : 4 ≤ m) (hmn : m ≤ n)
    (hM : M.IsInKinserClass n) : M.IsInKinserClass m := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact hM
    · exact ih (by omega) (isInKinserClass_of_succ (by omega) hM)

private lemma relax_rk_eq_self_of_ne {M : Matroid α} [M.RankFinite] {H S : Set α}
    (hH : M.IsCircuitHyperplane H) (hSE : S ⊆ M.E) (hne : S ≠ H) :
    (M.relax H).rk S = M.rk S := by
  have _ : (M.relax H).RankFinite := hH.relax_rankFinite
  have hle_rel : M.rk S ≤ (M.relax H).rk S := by
    obtain ⟨I, hI⟩ := M.exists_isBasis S hSE
    have hI' : (M.relax H).Indep I := hH.relax_indep_iff.mpr (Or.inl hI.indep)
    exact hI.rk_eq_ncard ▸ hI'.rk_eq_ncard ▸ (M.relax H).rk_mono hI.subset
  refine le_antisymm ?_ hle_rel
  by_cases hHS : H ⊆ S
  · obtain ⟨x, hxS, hxH⟩ := Set.exists_of_ssubset (ssubset_of_subset_of_ne hHS hne.symm)
    have hsp : M.Spanning S := by
      rw [Matroid.spanning_iff_closure_eq hSE]
      exact (M.closure_subset_ground S).antisymm <|
        (hH.isHyperplane.closure_insert_eq_ground ⟨hSE hxS, hxH⟩).symm.subset.trans
          (M.closure_mono (Set.insert_subset hxS hHS))
    have hM_rk : M.rk S = M.rank := (spanning_iff_rk_eq_rank M hSE).mp hsp
    exact ((M.relax H).rk_le_rank S).trans_eq (hH.relax_rank.trans hM_rk.symm)
  · obtain ⟨I, hI⟩ := (M.relax H).exists_isBasis S (Matroid.relax_ground M H ▸ hSE)
    have hIM : M.Indep I := (hH.relax_indep_iff.mp hI.indep).resolve_right
      fun heq ↦ hHS (heq ▸ hI.subset)
    exact hI.rk_eq_ncard ▸ hIM.rk_eq_ncard ▸ M.rk_mono hI.subset

private lemma relax_rk_le {M : Matroid α} [M.RankFinite] {H S : Set α}
    (hH : M.IsCircuitHyperplane H) (hSE : S ⊆ M.E) :
    M.rk S ≤ (M.relax H).rk S := by
  by_cases hSH : S = H
  · subst hSH
    have _ : (M.relax S).RankFinite := hH.relax_rankFinite
    have h1 := isCircuitHyperplane_rk_add_one hH
    have h2 := (relax_rank_properties hH).2.2
    omega
  · exact (relax_rk_eq_self_of_ne hH hSE hSH).ge

private lemma exists_rhs_adj_of_lt {M N : Matroid α} {m : ℕ} (hm : 4 ≤ m)
    {X : Fin m → Set α} {H : Set α} (hneq : ∀ S, N.rk S ≠ M.rk S → S = H)
    (hlt : M.kinserRHS m X < N.kinserRHS m X) :
    ∃ a b : Fin m, (kinserGraph m).Adj a b ∧ X a ∪ X b = H := by
  rw [Matroid.kinserRHS_def M hm, Matroid.kinserRHS_def N hm] at hlt
  by_contra hno
  push Not at hno
  have heq : ∀ a b : Fin m, (kinserGraph m).Adj a b → N.rk (X a ∪ X b) = M.rk (X a ∪ X b) :=
    fun a b hab ↦ by_contra fun hne ↦ hno a b hab (hneq _ hne)
  have h02 := heq ⟨0, by omega⟩ ⟨2, by omega⟩
    ((kinserGraph_adj_iff m _ _).mpr ⟨hm, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩)
  have h0m := heq ⟨0, by omega⟩ ⟨m - 1, by omega⟩
    ((kinserGraph_adj_iff m _ _).mpr ⟨hm, Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)
  have hs1 : (∑ i : Fin m with 2 ≤ i.1, N.rk (X ⟨1, by omega⟩ ∪ X i)) =
      ∑ i : Fin m with 2 ≤ i.1, M.rk (X ⟨1, by omega⟩ ∪ X i) :=
    Finset.sum_congr rfl fun i hi ↦ heq _ _ ((kinserGraph_adj_iff m _ _).mpr
      ⟨hm, Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, (Finset.mem_filter.mp hi).2⟩)))⟩)
  have hs2 : (∑ i : Fin m with 3 ≤ i.1, N.rk (X ⟨i.1 - 1, by omega⟩ ∪ X i)) =
      ∑ i : Fin m with 3 ≤ i.1, M.rk (X ⟨i.1 - 1, by omega⟩ ∪ X i) :=
    Finset.sum_congr rfl fun i hi ↦ heq _ _ ((kinserGraph_adj_iff m _ _).mpr
      ⟨hm, Or.inl (Or.inr (Or.inr (Or.inr
        ⟨by dsimp; have := (Finset.mem_filter.mp hi).2; omega,
         by dsimp; have := (Finset.mem_filter.mp hi).2; omega⟩)))⟩)
  omega

private lemma exists_lhs_index_inter_of_lt {M N : Matroid α} {m : ℕ} (hm : 4 ≤ m)
    {X : Fin m → Set α} {H T : Set α} (hTne : T.Nonempty) (hTH : T ⊆ H)
    (hneq : ∀ S, N.rk S ≠ M.rk S → S = H) (hlt : M.kinserLHS m X < N.kinserLHS m X) :
    ∃ v : Fin m, (X v ∩ T).Nonempty := by
  rw [Matroid.kinserLHS_def M hm, Matroid.kinserLHS_def N hm] at hlt
  by_contra hno
  have hdisj : ∀ v : Fin m, ∀ t ∈ T, t ∉ X v := fun v t ht htv ↦ hno ⟨v, ⟨t, htv, ht⟩⟩
  have hS_ne : ∀ S : Set α, (∀ t ∈ T, t ∉ S) → N.rk S = M.rk S := fun S hS ↦ by_contra fun hne ↦ by
    obtain ⟨t, htT⟩ := hTne
    exact hS t htT ((hneq S hne) ▸ hTH htT)
  have hs2 : (∑ i : Fin m with 2 ≤ i.1, N.rk (X i)) = ∑ i : Fin m with 2 ≤ i.1, M.rk (X i) :=
    Finset.sum_congr rfl fun i _ ↦ hS_ne _ (hdisj i)
  have h01 := hS_ne (X ⟨0, by omega⟩ ∪ X ⟨1, by omega⟩)
    fun t ht hmem ↦ hmem.elim (hdisj _ t ht) (hdisj _ t ht)
  have h02m := hS_ne (X ⟨0, by omega⟩ ∪ X ⟨2, by omega⟩ ∪ X ⟨m - 1, by omega⟩)
    fun t ht hmem ↦ by rcases hmem with (h | h) | h <;> exact hdisj _ t ht h
  have hs3 : (∑ i : Fin m with 3 ≤ i.1, N.rk (X ⟨1, by omega⟩ ∪ X ⟨i.1 - 1, by omega⟩ ∪ X i)) =
      ∑ i : Fin m with 3 ≤ i.1, M.rk (X ⟨1, by omega⟩ ∪ X ⟨i.1 - 1, by omega⟩ ∪ X i) :=
    Finset.sum_congr rfl fun i _ ↦ hS_ne _ fun t ht hmem ↦ by
      rcases hmem with (h | h) | h <;> exact hdisj _ t ht h
  omega

/-- First half of Lemma 4.3 (`final2.tex:712-732`): for `n ≥ 5`, `kinserMatroidRelax n`
belongs to `\mathcal{K}_{n-1}`, proved via the paper's `G'` graph-cycle / length-3 path
contradiction. -/
theorem kinserMatroidRelax_isInKinserClass_pred {n : ℕ} (hn : 5 ≤ n) :
    (Matroid.kinserMatroidRelax n).IsInKinserClass (n - 1) := by
  classical
  let M := Matroid.kinserMatroid n
  let MR := Matroid.kinserMatroidRelax n
  let V := Matroid.kinserPart n
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let H₀ : Set (Matroid.kinserElem n) := V v0 ∪ V v1
  have hM_chp0 : M.IsCircuitHyperplane H₀ := by
    simpa only [H₀, Set.union_comm] using
      Matroid.kinserMatroid_isCircuitHyperplane_pair (r := n) (by omega) (i := v0) (by simp [v0])
  have hMR_eq : MR = M.relax H₀ := by
    dsimp [MR, M]; rw [Matroid.kinserMatroidRelax_def]; split_ifs <;> [rfl; omega]
  have _ : MR.RankFinite := hMR_eq ▸ hM_chp0.relax_rankFinite
  have hV_disj : ∀ {a b : Fin n}, a ≠ b → Disjoint (V a) (V b) := fun {a b} hab ↦
    Set.disjoint_left.mpr fun x hxa hxb ↦ by
      dsimp [V] at hxa hxb; rw [Matroid.kinserPart_def] at hxa hxb
      exact hab (hxa.symm.trans hxb)
  have hV_nonempty : ∀ a : Fin n, a.1 ≠ 1 → (V a).Nonempty := fun a ha ↦
    ⟨(⟨a, ⟨0, by split_ifs <;> omega⟩⟩ : Matroid.kinserElem n),
      by dsimp [V]; rw [Matroid.kinserPart_def]; rfl⟩
  by_contra hnot
  obtain ⟨X, _, _, hbad⟩ := (not_isInKinserClass_iff_exists_isBadFamily MR (by omega)).mp hnot
  have hM_ineq : M.kinserLHS (n - 1) X ≤ M.kinserRHS (n - 1) X :=
    ((Matroid.isInKinserClass_iff M (n - 1)).mp (matroid_isRepresentableOver_isInKinserClass
      (Matroid.kinserMatroid_isRepresentableOver (K := ℚ) n) (by omega))).2 X
  have hMR_ge_M : ∀ S, M.rk S ≤ MR.rk S := fun S ↦
    hMR_eq ▸ relax_rk_le hM_chp0 (Matroid.kinserMatroid_ground n ▸ Set.subset_univ S)
  have hRHS_M_le : M.kinserRHS (n - 1) X ≤ MR.kinserRHS (n - 1) X := by
    rw [Matroid.kinserRHS_def M (by omega), Matroid.kinserRHS_def MR (by omega)]
    exact add_le_add (add_le_add (add_le_add (hMR_ge_M _) (hMR_ge_M _))
      (Finset.sum_le_sum fun _ _ ↦ hMR_ge_M _)) (Finset.sum_le_sum fun _ _ ↦ hMR_ge_M _)
  obtain ⟨v₀, x₀, hx₀X, hx₀V0⟩ := exists_lhs_index_inter_of_lt (by omega)
    (hV_nonempty v0 (by simp [v0])) Set.subset_union_left
    (fun S hneq ↦ by_contra fun hne ↦ hneq (hMR_eq ▸
      relax_rk_eq_self_of_ne hM_chp0 (Matroid.kinserMatroid_ground n ▸ Set.subset_univ S) hne))
    (show M.kinserLHS (n - 1) X < MR.kinserLHS (n - 1) X by omega)
  have hedge_j : ∀ j : Fin n, 2 ≤ j.1 →
      ∃ a b : Fin (n - 1), (kinserGraph (n - 1)).Adj a b ∧ X a ∪ X b = V v1 ∪ V j := by
    intro j hj
    let Hj : Set (Matroid.kinserElem n) := V v1 ∪ V j
    let MD := Matroid.kinserMatroidDoubleRelax n j
    have hMR_chpj : MR.IsCircuitHyperplane Hj :=
      Matroid.kinserMatroidRelax_isCircuitHyperplane_pair (by omega) (by omega) (by omega)
    have hMD_eq : MD = MR.relax Hj := by
      dsimp [MD, MR]; rw [Matroid.kinserMatroidDoubleRelax_def]; split_ifs <;> [rfl; omega]
    have hMD_ineq : MD.kinserLHS (n - 1) X ≤ MD.kinserRHS (n - 1) X :=
      ((Matroid.isInKinserClass_iff MD (n - 1)).mp (matroid_isRepresentableOver_isInKinserClass
        (Matroid.kinserMatroidDoubleRelax_isRepresentableOver (K := ℚ)
          (by omega) (by omega) (by omega)) (by omega))).2 X
    have hMD_ge_MR : ∀ S, MR.rk S ≤ MD.rk S := fun S ↦
      hMD_eq ▸ relax_rk_le hMR_chpj (Matroid.kinserMatroidRelax_ground n ▸ Set.subset_univ S)
    have hLHS_MR_le : MR.kinserLHS (n - 1) X ≤ MD.kinserLHS (n - 1) X := by
      rw [Matroid.kinserLHS_def MR (by omega), Matroid.kinserLHS_def MD (by omega)]
      exact add_le_add (add_le_add (add_le_add (Finset.sum_le_sum fun _ _ ↦ hMD_ge_MR _)
        (hMD_ge_MR _)) (hMD_ge_MR _)) (Finset.sum_le_sum fun _ _ ↦ hMD_ge_MR _)
    exact exists_rhs_adj_of_lt (by omega)
      (fun S hneq ↦ by_contra fun hne ↦ hneq (hMD_eq ▸ relax_rk_eq_self_of_ne hMR_chpj
        (Matroid.kinserMatroidRelax_ground n ▸ Set.subset_univ S) hne))
      (show MR.kinserRHS (n - 1) X < MD.kinserRHS (n - 1) X by omega)
  choose ea eb hG_adj hG_union using hedge_j
  let J : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ 2 ≤ j.1
  have hx0_out : ∀ {j : Fin n}, 2 ≤ j.1 → x₀ ∉ V v1 ∪ V j := fun {j} hj hx ↦ by
    rcases hx with h1 | hj'
    · exact Set.disjoint_left.mp (hV_disj (by simp [Fin.ext_iff, v0, v1])) hx₀V0 h1
    · exact Set.disjoint_left.mp (hV_disj (by simp [Fin.ext_iff, v0]; omega)) hx₀V0 hj'
  have hno_v0 : ∀ j (hj : j ∈ J), ea j (Finset.mem_filter.mp hj).2 ≠ v₀ ∧
      eb j (Finset.mem_filter.mp hj).2 ≠ v₀ := fun j hj ↦
    let hj2 := (Finset.mem_filter.mp hj).2
    ⟨fun h ↦ hx0_out hj2 (hG_union j hj2 ▸ Or.inl (h ▸ hx₀X)),
     fun h ↦ hx0_out hj2 (hG_union j hj2 ▸ Or.inr (h ▸ hx₀X))⟩
  let V' := {v : Fin (n - 1) // v ≠ v₀}
  let mkE : ∀ j ∈ J, Sym2 V' := fun j hj ↦
    s(⟨ea j (Finset.mem_filter.mp hj).2, (hno_v0 j hj).1⟩,
      ⟨eb j (Finset.mem_filter.mp hj).2, (hno_v0 j hj).2⟩)
  let E' : Finset (Sym2 V') := J.attach.image fun j ↦ mkE j.1 j.2
  let G' : SimpleGraph V' :=
    { Adj := fun u v ↦ u ≠ v ∧ s(u, v) ∈ E'
      symm := ⟨fun _ _ ⟨hne, hmem⟩ ↦ ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hG'_edge : ∀ e ∈ E', ¬ e.IsDiag := fun e he ↦ by
    obtain ⟨⟨j, hj⟩, _, rfl⟩ := Finset.mem_image.mp he
    rw [Sym2.mk_isDiag_iff]
    exact fun heq ↦ (hG_adj j (Finset.mem_filter.mp hj).2).ne (congrArg Subtype.val heq)
  have hG'_edgeSet : G'.edgeSet = (E' : Set (Sym2 V')) := by
    ext e; induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, Finset.mem_coe, G']
      exact ⟨fun ⟨_, h⟩ ↦ h,
        fun h ↦ ⟨fun heq ↦ hG'_edge s(u, v) h (Sym2.mk_isDiag_iff.mpr heq), h⟩⟩
  have hmkE_inj : ∀ j₁ (hj₁ : j₁ ∈ J) j₂ (hj₂ : j₂ ∈ J), mkE j₁ hj₁ = mkE j₂ hj₂ → j₁ = j₂ :=
    fun j₁ hj₁ j₂ hj₂ heq ↦ by
      have hunion : V v1 ∪ V j₁ = V v1 ∪ V j₂ := by
        rw [← hG_union j₁ (Finset.mem_filter.mp hj₁).2, ← hG_union j₂ (Finset.mem_filter.mp hj₂).2]
        rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [Subtype.mk.injEq] at ha hb; rw [ha, hb]
        · rw [Subtype.mk.injEq] at ha hb; rw [ha, hb, Set.union_comm]
      have h12 : 2 ≤ j₁.1 := (Finset.mem_filter.mp hj₁).2
      obtain ⟨y, hy⟩ := hV_nonempty j₁ (by omega)
      rcases (hunion ▸ Or.inr hy : y ∈ V v1 ∪ V j₂) with hy1 | hy2
      · exact absurd hy1 (Set.disjoint_left.mp (hV_disj (by simp [Fin.ext_iff, v1]; omega)) hy)
      · dsimp [V] at hy hy2; rw [Matroid.kinserPart_def] at hy hy2; exact hy.symm.trans hy2
  have hE'_card : E'.card = n - 2 := by
    rw [Finset.card_image_of_injOn fun j₁ _ j₂ _ h ↦ Subtype.ext (hmkE_inj j₁.1 j₁.2 j₂.1 j₂.2 h),
      Finset.card_attach]
    exact fin_filter_ge_card (by omega : 2 ≤ n)
  have hV'_card : Nat.card V' = n - 2 := by
    rw [Nat.card_eq_fintype_card, show Fintype.card V' = (Finset.univ.erase v₀).card from
      Fintype.card_of_subtype (Finset.univ.erase v₀) fun x ↦ by simp,
      Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin]
    omega
  have _ : Nonempty V' := (Nat.card_pos_iff.mp (by rw [hV'_card]; omega)).1
  have hle_edge : Nat.card V' ≤ G'.edgeSet.ncard := by
    rw [hG'_edgeSet, Set.ncard_coe_finset, hE'_card, hV'_card]
  obtain ⟨v, c, hc⟩ := SimpleGraph.exists_isCycle_of_card_le hle_edge
  have hlen : 3 ≤ c.length := hc.three_le_length
  rcases c with _ | ⟨h01, c1⟩; · simp at hlen
  rcases c1 with _ | ⟨h12, c2⟩; · simp at hlen
  rcases c2 with _ | ⟨h23, c3⟩; · simp at hlen
  rename_i b d e
  have hnodup := hc.isTrail.edges_nodup
  simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons, not_or] at hnodup
  obtain ⟨⟨j₁, hj₁⟩, _, hj₁_eq⟩ := Finset.mem_image.mp h01.2
  obtain ⟨⟨j₂, hj₂⟩, _, hj₂_eq⟩ := Finset.mem_image.mp h12.2
  obtain ⟨⟨j₃, hj₃⟩, _, hj₃_eq⟩ := Finset.mem_image.mp h23.2
  have hj12 : j₁ ≠ j₂ := fun h ↦ hnodup.1.1 (hj₁_eq.symm.trans (hj₂_eq.symm ▸ by subst h; rfl))
  have hj23 : j₂ ≠ j₃ := fun h ↦ hnodup.2.1.1 (hj₂_eq.symm.trans (hj₃_eq.symm ▸ by subst h; rfl))
  have hunion_edge : ∀ {u w : V'} {j : Fin n} (hj : j ∈ J),
      mkE j hj = s(u, w) → X u.1 ∪ X w.1 = V v1 ∪ V j := fun {u w j} hj heq ↦ by
    rcases u with ⟨u, hu⟩; rcases w with ⟨w, hw⟩
    rw [← hG_union j (Finset.mem_filter.mp hj).2]
    rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [Subtype.mk.injEq] at ha hb; rw [ha, hb]
    · rw [Subtype.mk.injEq] at ha hb; rw [ha, hb, Set.union_comm]
  have hsub_mid : ∀ {x y z : V'} {ja jb : Fin n}, ja ≠ jb →
      X x.1 ∪ X y.1 = V v1 ∪ V ja → X y.1 ∪ X z.1 = V v1 ∪ V jb → X y.1 ⊆ V v1 :=
    fun {_ _ _ ja jb} hne hxy hyz t hx ↦ (hxy ▸ Or.inr hx : t ∈ V v1 ∪ V ja).elim id fun ha ↦
      (hyz ▸ Or.inl hx : t ∈ V v1 ∪ V jb).elim id fun hb ↦
        (Set.disjoint_left.mp (hV_disj hne) ha hb).elim
  have hj₂_2 : 2 ≤ j₂.1 := (Finset.mem_filter.mp hj₂).2
  obtain ⟨y, hy⟩ := hV_nonempty j₂ (by omega)
  exact Set.disjoint_left.mp (hV_disj (by simp [Fin.ext_iff, v1]; omega)) hy
    (Set.union_subset
      (hsub_mid hj12 (hunion_edge hj₁ hj₁_eq) (hunion_edge hj₂ hj₂_eq))
      (hsub_mid hj23 (hunion_edge hj₂ hj₂_eq) (hunion_edge hj₃ hj₃_eq))
      ((hunion_edge hj₂ hj₂_eq).symm ▸ Or.inr hy))

/-- Lemma 4.3 (`final2.tex:684-732`): for `n ≥ 5`, `kinserMatroidRelax n` separates
`\mathcal{K}_{n-1}` from `\mathcal{K}_n`. -/
theorem kinserMatroidRelax_in_gap {n : ℕ} (hn : 5 ≤ n) :
    (Matroid.kinserMatroidRelax n).IsInKinserClass (n - 1) ∧
      ¬ (Matroid.kinserMatroidRelax n).IsInKinserClass n :=
  ⟨kinserMatroidRelax_isInKinserClass_pred hn,
    kinserMatroidRelax_not_isInKinserClass (by omega)⟩

/-- Lemma `final2.tex:744-756`: if `M` is a finite excluded minor for `\mathcal{K}_4` and
`X : Fin 4 → Set α` is a bad family for `M` (`X i ⊆ M.E`), then `X` partitions `M.E`. -/
theorem excludedMinor_kinserFour_partition {M : Matroid α} [M.Finite]
    (hExcl : Matroid.IsExcludedMinorOf
      (fun {γ} (N : Matroid γ) ↦ N.Finite ∧ N.IsInKinserClass 4) M)
    {X : Fin 4 → Set α} (hX : ∀ i, X i ⊆ M.E) (hbad : M.kinserRHS 4 X < M.kinserLHS 4 X) :
    Pairwise (Function.onFun Disjoint X) ∧ ⋃ i, X i = M.E := by
  have hcov : ⋃ i, X i = M.E := by
    refine Set.Subset.antisymm (Set.iUnion_subset hX) fun e heM ↦ by_contra fun heU ↦ ?_
    have hnot : ∀ i, e ∉ X i := fun i hi ↦ heU (Set.mem_iUnion.mpr ⟨i, hi⟩)
    have hdel_minor : M ＼ {e} ≤m M := by simpa using Matroid.contract_delete_isMinor M ∅ {e}
    have hdel_ne : M ＼ {e} ≠ M := fun heq ↦
      (by simpa [heq] using heM : e ∈ (M ＼ {e}).E).2 rfl
    have hrk : ∀ S : Set α, e ∉ S → (M ＼ {e}).rk S = M.rk S := fun S heS ↦ by
      rw [M.delete_rk_eq, Set.sdiff_singleton_eq_self heS]
    have h1 i := hrk (X i) (hnot i)
    have h2 i j := hrk (X i ∪ X j) fun h ↦ h.elim (hnot i) (hnot j)
    have h3 i j k := hrk (X i ∪ X j ∪ X k) (by rintro ((h | h) | h) <;> exact hnot _ h)
    have hineq := ((Matroid.isInKinserClass_iff (M ＼ {e}) 4).mp (hExcl.2 hdel_minor hdel_ne).2).2 X
    rw [Matroid.kinserRHS_four_eq, Matroid.kinserLHS_four_eq] at hbad hineq
    simp only [h1, h2, h3] at hineq
    omega
  refine ⟨fun i j hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦ ?_, hcov⟩
  have hxM : x ∈ M.E := hX i hxi
  let M' := M ／ {x}
  let X' : Fin 4 → Set α := fun k ↦ X k \ {x}
  have hcon_minor : M' ≤m M := by simpa [M'] using Matroid.contract_delete_isMinor M {x} ∅
  have hcon_ne : M' ≠ M := fun heq ↦ (by simpa [M', heq] using hxM : x ∈ (M ／ {x}).E).2 rfl
  have hineq' : M'.kinserLHS 4 X' ≤ M'.kinserRHS 4 X' :=
    ((Matroid.isInKinserClass_iff M' 4).mp (hExcl.2 hcon_minor hcon_ne).2).2 X'
  have hu2 : ∀ A B : Set α, (A \ {x}) ∪ (B \ {x}) = (A ∪ B) \ {x} := fun A B ↦ by tauto_set
  rw [Matroid.kinserLHS_four_eq, Matroid.kinserRHS_four_eq] at hineq' hbad
  simp only [X', hu2] at hineq'
  have hbounds : ∀ S : Set α, M.rk S ≤ M.rk (insert x (S \ {x})) ∧
      M.rk (insert x (S \ {x})) ≤ M.rk (insert x S) ∧ M.rk (insert x S) ≤ M.rk S + M.rk {x} :=
    fun S ↦ ⟨M.rk_mono fun z hz ↦ by by_cases hzx : z = x <;> simp [hz, hzx],
      M.rk_mono (Set.insert_subset_insert Set.sdiff_subset), by
        have := M.rk_submod S {x}; rw [Set.union_singleton] at this; omega⟩
  by_cases hrx : M.rk {x} = 0
  · have hrk : ∀ S : Set α, M'.rk (S \ {x}) = M.rk S := fun S ↦ by
      have hadd := contractElem_rk_add_rk_eq M x (S \ {x})
      have := hbounds S; have := M.rk_mono (Set.subset_insert x S)
      change M'.rk (S \ {x}) + M.rk {x} = M.rk (insert x (S \ {x})) at hadd; omega
    simp only [hrk] at hineq'; omega
  · have hrx1 : M.rk {x} = 1 := by
      have hle := M.rk_le_ncard (Set.finite_singleton x); rw [Set.ncard_singleton] at hle; omega
    have hstep : ∀ S : Set α, M'.rk (S \ {x}) ≤ M.rk S ∧ M.rk S ≤ M'.rk (S \ {x}) + 1 :=
      fun S ↦ by
        have hadd := contractElem_rk_add_rk_eq M x (S \ {x}); have := hbounds S
        change M'.rk (S \ {x}) + M.rk {x} = M.rk (insert x (S \ {x})) at hadd; omega
    have hmem_drop : ∀ S : Set α, x ∈ S → M'.rk (S \ {x}) + 1 = M.rk S := fun S hxS ↦ by
      have hadd := contractElem_rk_add_rk_eq M x (S \ {x})
      rw [Set.insert_sdiff_self_of_mem hxS] at hadd
      change M'.rk (S \ {x}) + M.rk {x} = M.rk S at hadd; omega
    have hnot_st : ∀ a b : Fin 4, (a = i ∨ b = i ∨ a = j ∨ b = j) →
        M'.rk ((X a ∪ X b) \ {x}) + 1 = M.rk (X a ∪ X b) := fun a b hab ↦
      hmem_drop _ (by
        rcases hab with rfl | rfl | rfl | rfl
        exacts [Or.inl hxi, Or.inr hxi, Or.inl hxj, Or.inr hxj])
    have hstab_imp : ∀ a b : Fin 4, (a = 2 ∨ a = 3 ∨ b = 2 ∨ b = 3) →
        M'.rk ((X a ∪ X b) \ {x}) = M.rk (X a ∪ X b) →
        M'.rk (X 2 \ {x}) = M.rk (X 2) ∨ M'.rk (X 3 \ {x}) = M.rk (X 3) := by
      intro a b hab heq
      have hxcl : x ∉ M.closure (X a ∪ X b) := fun hxcl ↦ by
        have hadd := contractElem_rk_add_rk_eq M x ((X a ∪ X b) \ {x})
        by_cases hxab : x ∈ X a ∪ X b
        · have := hmem_drop _ hxab; omega
        · rw [Set.sdiff_singleton_eq_self hxab] at hadd heq
          have hrk_eq := (M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set _) hxM).mp hxcl
          change M'.rk (X a ∪ X b) + M.rk {x} = M.rk (insert x (X a ∪ X b)) at hadd; omega
      have hsub_cl : ∀ p : Fin 4, X p ⊆ X a ∪ X b → M'.rk (X p \ {x}) = M.rk (X p) :=
        fun p hsub ↦ by
          have hxp_ncl : x ∉ M.closure (X p) := fun h ↦ hxcl (M.closure_mono hsub h)
          have hxp : x ∉ X p := fun h ↦ hxp_ncl (M.subset_closure (X p) (hX p) h)
          have hadd := contractElem_rk_add_rk_eq M x (X p \ {x})
          rw [Set.sdiff_singleton_eq_self hxp] at hadd ⊢
          have hne : M.rk (insert x (X p)) ≠ M.rk (X p) := fun he ↦
            hxp_ncl ((M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set _) hxM).mpr he)
          have := M.rk_mono (Set.subset_insert x (X p))
          have := M.rk_insert_le (M.isRkFinite_set (X p)) x
          change M'.rk (X p) + M.rk {x} = M.rk (insert x (X p)) at hadd; omega
      rcases hab with rfl | rfl | rfl | rfl
      exacts [Or.inl (hsub_cl 2 Set.subset_union_left), Or.inr (hsub_cl 3 Set.subset_union_left),
        Or.inl (hsub_cl 2 Set.subset_union_right), Or.inr (hsub_cl 3 Set.subset_union_right)]
    have := hstep (X 2); have := hstep (X 3); have := hstep (X 0 ∪ X 1)
    have := hstep (X 0 ∪ X 2 ∪ X 3); have := hstep (X 1 ∪ X 2 ∪ X 3)
    have hkill : ∀ a b : Fin 4, a < b → (a = 2 ∨ a = 3 ∨ b = 2 ∨ b = 3) →
        M'.rk ((X a ∪ X b) \ {x}) = M.rk (X a ∪ X b) → False := by
      intro a b hab h23 hstab
      have hai : a ≠ i := fun h ↦ by have := hnot_st a b (Or.inl h); omega
      have hbi : b ≠ i := fun h ↦ by have := hnot_st a b (Or.inr (Or.inl h)); omega
      have haj : a ≠ j := fun h ↦ by have := hnot_st a b (Or.inr (Or.inr (Or.inl h))); omega
      have hbj : b ≠ j := fun h ↦ by have := hnot_st a b (Or.inr (Or.inr (Or.inr h))); omega
      let d : Fin 4 → Fin 4 → ℕ := fun p q ↦ if p = a ∧ q = b then 0 else 1
      have hd_drop : ∀ p q : Fin 4, p < q → M'.rk ((X p ∪ X q) \ {x}) + d p q = M.rk (X p ∪ X q) :=
        fun p q hpq ↦ by
          by_cases heq : p = a ∧ q = b
          · rw [heq.1, heq.2]; simpa [d] using hstab
          · have hmem : p = i ∨ q = i ∨ p = j ∨ q = j := by_contra fun hno ↦ by
              have : p.1 ≠ i.1 := fun h ↦ hno (Or.inl (Fin.ext h))
              have : q.1 ≠ i.1 := fun h ↦ hno (Or.inr (Or.inl (Fin.ext h)))
              have : p.1 ≠ j.1 := fun h ↦ hno (Or.inr (Or.inr (Or.inl (Fin.ext h))))
              have : q.1 ≠ j.1 := fun h ↦ hno (Or.inr (Or.inr (Or.inr (Fin.ext h))))
              have := p.2; have := q.2; have := a.2; have := b.2; have := i.2; have := j.2
              have := Fin.val_ne_of_ne hij; have := Fin.val_ne_of_ne hai
              have := Fin.val_ne_of_ne hbi; have := Fin.val_ne_of_ne haj
              have := Fin.val_ne_of_ne hbj; have : p.1 < q.1 := hpq; have : a.1 < b.1 := hab
              exact heq ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
            simpa [d, heq] using hnot_st p q hmem
      have d02 := hd_drop 0 2 (by decide); have d03 := hd_drop 0 3 (by decide)
      have d12 := hd_drop 1 2 (by decide); have d13 := hd_drop 1 3 (by decide)
      have d23 := hd_drop 2 3 (by decide)
      have hdsum : d 0 2 + d 0 3 + (d 1 2 + d 1 3) + d 2 3 = 4 := by
        fin_cases a <;> fin_cases b <;> simp_all [d]
      rcases hstab_imp a b h23 hstab with h2 | h3 <;> omega
    have hne : ∀ a b : Fin 4, a < b → (a = 2 ∨ a = 3 ∨ b = 2 ∨ b = 3) →
        M'.rk ((X a ∪ X b) \ {x}) + 1 = M.rk (X a ∪ X b) := fun a b hab h23 ↦
      have := hstep (X a ∪ X b); by_contra fun h ↦ hkill a b hab h23 (by omega)
    have := hne 0 2 (by decide) (Or.inr (Or.inr (Or.inl rfl)))
    have := hne 0 3 (by decide) (Or.inr (Or.inr (Or.inr rfl)))
    have := hne 1 2 (by decide) (Or.inr (Or.inr (Or.inl rfl)))
    have := hne 1 3 (by decide) (Or.inr (Or.inr (Or.inr rfl)))
    have := hne 2 3 (by decide) (Or.inl rfl)
    omega

private lemma isMinor_dual_of_isMinor {M N : Matroid α} (hNM : N ≤m M) :
    N✶ ≤m M✶ := by
  obtain ⟨C, D, _, _, hCD, rfl⟩ := hNM.exists_eq_contract_delete_disjoint
  rw [Matroid.contract_delete_comm M hCD, Matroid.dual_delete_contract]
  exact Matroid.contract_delete_isMinor M✶ D C

private lemma partition_compl_eq {E : Set α} {X : Fin 4 → Set α}
    (hXE : ∀ i, X i ⊆ E) (hdisj : Pairwise (Function.onFun Disjoint X)) (hcov : ⋃ i, X i = E)
    {a b c d : Fin 4} (hd : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    E \ (X a ∪ X b ∪ X c) = X d ∧ X a ∪ X b = E \ (X c ∪ X d) ∧
      X a ∪ X b ∪ X c = E \ X d := by
  rcases hd with ⟨hab, hac, had, hbc, hbd, hcd⟩
  have huniv : X a ∪ X b ∪ X c ∪ X d = E :=
    Set.Subset.antisymm (Set.union_subset (Set.union_subset (Set.union_subset (hXE a) (hXE b))
      (hXE c)) (hXE d)) fun z hz ↦ by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov ▸ hz)
      have hidx : i.1 = a.1 ∨ i.1 = b.1 ∨ i.1 = c.1 ∨ i.1 = d.1 := by
        have := Fin.val_ne_of_ne hab; have := Fin.val_ne_of_ne hac; have := Fin.val_ne_of_ne had
        have := Fin.val_ne_of_ne hbc; have := Fin.val_ne_of_ne hbd; have := Fin.val_ne_of_ne hcd
        have := i.2; have := a.2; have := b.2; have := c.2; have := d.2; omega
      rcases hidx with h | h | h | h
      exacts [Or.inl (Or.inl (Or.inl (Fin.ext h ▸ hi))), Or.inl (Or.inl (Or.inr (Fin.ext h ▸ hi))),
        Or.inl (Or.inr (Fin.ext h ▸ hi)), Or.inr (Fin.ext h ▸ hi)]
  have h3d : Disjoint (X a ∪ X b ∪ X c) (X d) :=
    Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨hdisj had, hdisj hbd⟩, hdisj hcd⟩
  have h22 : Disjoint (X a ∪ X b) (X c ∪ X d) :=
    Set.disjoint_union_left.mpr ⟨Set.disjoint_union_right.mpr ⟨hdisj hac, hdisj had⟩,
      Set.disjoint_union_right.mpr ⟨hdisj hbc, hdisj hbd⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← huniv, Set.union_sdiff_cancel_left h3d.inter_eq.subset]
  · rw [← huniv, Set.union_assoc (X a ∪ X b), Set.union_sdiff_cancel_right h22.inter_eq.subset]
  · rw [← huniv, Set.union_sdiff_cancel_right h3d.inter_eq.subset]

private lemma isInKinserClass_four_dual_of_finite {M : Matroid α} [M.Finite]
    (hM : M.IsInKinserClass 4) : M✶.IsInKinserClass 4 := by
  by_contra hnot
  obtain ⟨N', hN'M, hN'excl⟩ :=
    (Matroid.IsMinorClosedClass.exists_isExcludedMinorOf_of_not
      (isMinorClosedClass_finiteKinserClass 4) (M := M✶)).mp fun h ↦ hnot h.2
  let N := N'✶
  have hNM : N ≤m M := by have := isMinor_dual_of_isMinor hN'M; rwa [Matroid.dual_dual] at this
  have _ : N.Finite := ⟨M.ground_finite.subset hNM.subset⟩
  have _ : N'.Finite := ⟨by simpa [N] using N.ground_finite⟩
  have hN_kin : N.IsInKinserClass 4 := IsInKinserClass.minor hM hNM
  obtain ⟨X, _, hX, hbad⟩ :=
    (not_isInKinserClass_iff_exists_isBadFamily N' le_rfl).mp fun h ↦ hN'excl.1 ⟨inferInstance, h⟩
  obtain ⟨hdisj, hcov⟩ := excludedMinor_kinserFour_partition hN'excl hX hbad
  have hXE : ∀ i, X i ⊆ N.E := fun i ↦ by simpa [N] using hX i
  have hcovN : ⋃ i, X i = N.E := by simpa [N] using hcov
  have hdual_rk : ∀ S ⊆ N.E, N'.rk S + N.rank = N.rk (N.E \ S) + S.ncard := fun S hSE ↦ by
    simpa [N] using N.dual_rk_add_rank hSE
  have hXfin : ∀ i, (X i).Finite := fun i ↦ N.set_finite (X i) (hXE i)
  have hcard2 : ∀ {i j : Fin 4}, i ≠ j → (X i ∪ X j).ncard = (X i).ncard + (X j).ncard :=
    fun hij ↦ Set.ncard_union_eq (hdisj hij) (hXfin _) (hXfin _)
  have hcard3 : ∀ {i j k : Fin 4}, i ≠ j → i ≠ k → j ≠ k →
      (X i ∪ X j ∪ X k).ncard = (X i).ncard + (X j).ncard + (X k).ncard := fun hij hik hjk ↦ by
    rw [Set.ncard_union_eq (Set.disjoint_union_left.mpr ⟨hdisj hik, hdisj hjk⟩)
      ((hXfin _).union (hXfin _)) (hXfin _), hcard2 hij]
  rw [Matroid.kinserRHS_four_eq, Matroid.kinserLHS_four_eq] at hbad
  have hadd5 :
      N'.rk (X 0 ∪ X 2) + N.rank + (N'.rk (X 0 ∪ X 3) + N.rank) +
          ((N'.rk (X 1 ∪ X 2) + N.rank) + (N'.rk (X 1 ∪ X 3) + N.rank)) +
          (N'.rk (X 2 ∪ X 3) + N.rank) <
        (N'.rk (X 2) + N.rank) + (N'.rk (X 3) + N.rank) + (N'.rk (X 0 ∪ X 1) + N.rank) +
          (N'.rk (X 0 ∪ X 2 ∪ X 3) + N.rank) + (N'.rk (X 1 ∪ X 2 ∪ X 3) + N.rank) := by omega
  rw [hdual_rk _ (Set.union_subset (hXE 0) (hXE 2)), hdual_rk _ (Set.union_subset (hXE 0) (hXE 3)),
    hdual_rk _ (Set.union_subset (hXE 1) (hXE 2)), hdual_rk _ (Set.union_subset (hXE 1) (hXE 3)),
    hdual_rk _ (Set.union_subset (hXE 2) (hXE 3)), hdual_rk _ (hXE 2), hdual_rk _ (hXE 3),
    hdual_rk _ (Set.union_subset (hXE 0) (hXE 1)),
    hdual_rk _ (Set.union_subset (Set.union_subset (hXE 0) (hXE 2)) (hXE 3)),
    hdual_rk _ (Set.union_subset (Set.union_subset (hXE 1) (hXE 2)) (hXE 3)),
    hcard2 (by decide), hcard2 (by decide), hcard2 (by decide), hcard2 (by decide),
    hcard2 (by decide), hcard2 (by decide),
    hcard3 (by decide) (by decide) (by decide), hcard3 (by decide) (by decide) (by decide)] at hadd5
  let pc := fun a b c d hd ↦
    partition_compl_eq hXE hdisj hcovN (a := a) (b := b) (c := c) (d := d) hd
  have c3102 := pc 3 1 0 2 (by decide); have c2103 := pc 2 1 0 3 (by decide)
  have c3012 := pc 3 0 1 2 (by decide); have c2013 := pc 2 0 1 3 (by decide)
  have c1023 := pc 1 0 2 3 (by decide); have c3201 := pc 3 2 0 1 (by decide)
  have c0231 := pc 0 2 3 1 (by decide); have c1230 := pc 1 2 3 0 (by decide)
  rw [c0231.1, c1230.1] at hadd5
  let Y : Fin 4 → Set α := ![X 3, X 2, X 1, X 0]
  have hbadY : N.kinserRHS 4 Y < N.kinserLHS 4 Y := by
    rw [Matroid.kinserRHS_four_eq, Matroid.kinserLHS_four_eq]
    change N.rk (X 3 ∪ X 1) + N.rk (X 3 ∪ X 0) + (N.rk (X 2 ∪ X 1) + N.rk (X 2 ∪ X 0)) +
        N.rk (X 1 ∪ X 0) <
      N.rk (X 1) + N.rk (X 0) + N.rk (X 3 ∪ X 2) + N.rk (X 3 ∪ X 1 ∪ X 0) +
        N.rk (X 2 ∪ X 1 ∪ X 0)
    rw [c3102.2.2, c2103.2.2, c3102.2.1, c3012.2.1, c2103.2.1, c2013.2.1, c1023.2.1, c3201.2.1]
    omega
  have hineqN := ((Matroid.isInKinserClass_iff N 4).mp hN_kin).2 Y
  omega

/-- Lemma 4.5 (`final2.tex:758-858`): for every finite matroid `M`,
`M ∈ \mathcal{K}_4 ↔ M ∈ \mathcal{K}_4^*`. -/
theorem kinserFour_dual_iff (M : Matroid α) [M.Finite] :
    M.IsInKinserClass 4 ↔ M.IsInDualKinserClass 4 := by
  rw [Matroid.isInDualKinserClass_iff]
  refine ⟨isInKinserClass_four_dual_of_finite, fun h ↦ ?_⟩
  simpa using isInKinserClass_four_dual_of_finite h

/-- Finite matroids in `\mathcal{K}_4` form a dual-closed class (`final2.tex:758-858`). -/
theorem isDualClosedClass_finiteKinserFour :
    Matroid.IsDualClosedClass (fun {γ} (M : Matroid γ) ↦ M.Finite ∧ M.IsInKinserClass 4) := by
  rintro γ M hMfin ⟨_, hMK⟩
  exact ⟨inferInstance, (Matroid.isInDualKinserClass_iff M 4).mp ((kinserFour_dual_iff M).mp hMK)⟩

end Chapter4HierarchyAndDuality

end Papers.arxiv_1401_0500
