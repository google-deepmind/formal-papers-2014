module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok and Susanth C, "Contemplating some
   invariants of the Jaco Graph, $J_n(1), n \in \Bbb N$", arXiv:1410.8328 (v1),
   https://arxiv.org/abs/1410.8328. Original paper copyright (c) 2014 Johan Kok and Susanth C,
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1410_8328.JacoMurtage

/-!
# Leaf Existence and Bondage Number of Jaco Graphs $J_n(1)$

This module formalizes the leaf-existence and bondage-number analysis of Subsection 2.4 of Johan
Kok and Susanth C, *"Contemplating some invariants of the Jaco Graph,
$J_n(1), n \in \mathbb{N}$"*, `arXiv:1410.8328v1` (`main.tex`,
line 137), establishing leaf existence for $2 \le n$, the sharp universal bounds
$1 \le b(J_n(1)) \le 2$, the exact identity $b(J_n(1)) = 1$ whenever $m(J_n(1)) \ne 1$, and the
counterexamples $b(J_4(1)) = b(J_5(1)) = 2$.

## Main declarations

- **Leaf existence and universal bondage bounds on $J_n(1)$**:
  `Papers.arxiv_1410_8328.exists_degree_eq_one_jacoGraph`,
  `Papers.arxiv_1410_8328.bondageNumber_jacoGraph_bounds`,
  `Papers.arxiv_1410_8328.bondageNumber_jacoGraph_eq_one_of_murtageNumber_ne_one`.
- **Small-$n$ bondage numbers and counterexamples**:
  `Papers.arxiv_1410_8328.bondageNumber_jacoGraph_two_three_six_to_eleven`,
  `Papers.arxiv_1410_8328.bondageNumber_jacoGraph_four`,
  `Papers.arxiv_1410_8328.bondageNumber_jacoGraph_five`,
  `Papers.arxiv_1410_8328.not_literal_bondageNumber_jacoGraph_eq_one`.

## Source correspondence

- `main.tex` (`arXiv:1410.8328v1`):
  - Subsection 2.4, line 137 (leaf existence for $2 \le n$ and bondage number $b(J_n(1))$):
    `Papers.arxiv_1410_8328.exists_degree_eq_one_jacoGraph`,
    `Papers.arxiv_1410_8328.bondageNumber_jacoGraph_bounds`,
    `Papers.arxiv_1410_8328.bondageNumber_jacoGraph_eq_one_of_murtageNumber_ne_one`,
    `Papers.arxiv_1410_8328.bondageNumber_jacoGraph_two_three_six_to_eleven`,
    `Papers.arxiv_1410_8328.bondageNumber_jacoGraph_four`,
    `Papers.arxiv_1410_8328.bondageNumber_jacoGraph_five`,
    `Papers.arxiv_1410_8328.not_literal_bondageNumber_jacoGraph_eq_one`.

## Formalization notes

- **Bondage number of $J_n(1)$ (`main.tex`, line 137)**: Having a leaf implies $b(G) \le 2$ rather
  than $b(G) = 1$; in particular $b(J_4(1)) = b(J_5(1)) = 2 \ne 1$
  (`Papers.arxiv_1410_8328.bondageNumber_jacoGraph_four`,
  `Papers.arxiv_1410_8328.bondageNumber_jacoGraph_five`,
  `Papers.arxiv_1410_8328.not_literal_bondageNumber_jacoGraph_eq_one`), while universally
  $1 \le b(J_n(1)) \le 2$ for $2 \le n$
  (`Papers.arxiv_1410_8328.bondageNumber_jacoGraph_bounds`) and $b(J_n(1)) = 1$ whenever
  $m(J_n(1)) \ne 1$
  (`Papers.arxiv_1410_8328.bondageNumber_jacoGraph_eq_one_of_murtageNumber_ne_one`).
-/

public section

namespace Papers.arxiv_1410_8328

open Digraph SimpleGraph

/-! ### 1. Leaf Existence and Universal Bondage Bounds on $J_n(1)$ -/

/-- Every finite Jaco graph `jacoGraph n` on `2 ≤ n` vertices has at least one leaf (a vertex of
degree `1`, namely $v_1$). -/
theorem exists_degree_eq_one_jacoGraph {n : ℕ} (hn : 2 ≤ n) :
    ∃ v : Fin n, (jacoGraph n).degree v = 1 :=
  ⟨⟨0, by omega⟩, degree_jacoGraph_zero hn⟩

/-- Sharp universal bounds on the bondage number of finite Jaco graphs: for every `2 ≤ n`,
`1 ≤ bondageNumber (jacoGraph n) ∧ bondageNumber (jacoGraph n) ≤ 2`. -/
theorem bondageNumber_jacoGraph_bounds {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ bondageNumber (jacoGraph n) ∧ bondageNumber (jacoGraph n) ≤ 2 := by
  have hadj01 : (jacoGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
    jacoGraph_adj_succ (i := 0) (by omega)
  refine ⟨one_le_bondageNumber_of_edgeSet_nonempty ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩),
    (jacoGraph n).mem_edgeSet.mpr hadj01⟩, ?_⟩
  by_cases hn2 : n = 2
  · subst hn2
    let E : Finset (Sym2 (Fin 2)) := {s(0, 1)}
    refine (bondageNumber_le_card_of_deleteEdges_lt (E := E) ?_).trans
      (by simp [E])
    rw [dominationNumber_jacoGraph_two]
    let H := (jacoGraph 2).deleteEdges (E : Set (Sym2 (Fin 2)))
    obtain ⟨D, hD, hcard⟩ := H.exists_isDominatingSet_card_eq_dominationNumber
    have huniv : D = Finset.univ := Finset.eq_univ_iff_forall.mpr fun u ↦ by
      by_contra huD
      obtain ⟨w, _, hadj⟩ := hD u huD
      rw [deleteEdges_adj] at hadj
      have hne_uw := hadj.1.ne
      have hnot := hadj.2
      fin_cases u <;> fin_cases w <;> simp [E] at hne_uw hnot
    rw [← hcard, huniv]; decide
  · have hn3 : 3 ≤ n := by omega
    let v₀ : Fin n := ⟨0, by omega⟩
    let v₁ : Fin n := ⟨1, by omega⟩
    let v₂ : Fin n := ⟨2, by omega⟩
    let E : Finset (Sym2 (Fin n)) := {s(v₀, v₁), s(v₁, v₂)}
    have hEcard : E.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    refine (bondageNumber_le_card_of_deleteEdges_lt (E := E) ?_).trans hEcard
    let H := (jacoGraph n).deleteEdges (E : Set (Sym2 (Fin n)))
    have hiso₀ : ∀ z : Fin n, ¬ H.Adj v₀ z := fun z hz ↦ by
      rw [deleteEdges_adj] at hz
      have hz1 := (jacoGraph_adj_zero_iff hn z).mp hz.1
      exact hz.2 (by simp [E, hz1, v₀, v₁])
    have hiso₁ : ∀ z : Fin n, ¬ H.Adj v₁ z := fun z hz ↦ by
      rw [deleteEdges_adj] at hz
      rcases (jacoGraph_adj_one_iff hn3 z).mp hz.1 with hz0 | hz2
      · exact hz.2 (by simp [E, hz0, v₀, v₁, Sym2.eq_swap])
      · exact hz.2 (by simp [E, hz2, v₁, v₂])
    obtain ⟨D, hD, hcard⟩ := H.exists_isDominatingSet_card_eq_dominationNumber
    have hv₀D : v₀ ∈ D := by_contra fun hnot ↦
      let ⟨w, _, hadj⟩ := hD v₀ hnot; hiso₀ w hadj
    have hv₁D : v₁ ∈ D := by_contra fun hnot ↦
      let ⟨w, _, hadj⟩ := hD v₁ hnot; hiso₁ w hadj
    let D' : Finset (Fin n) := D.erase v₀
    have hdom' : (jacoGraph n).IsDominatingSet (D' : Set (Fin n)) := fun y hy ↦ by
      by_cases hy0 : y = v₀
      · subst hy0
        exact ⟨v₁, Finset.mem_erase.mpr ⟨by simp [v₀, v₁, Fin.ext_iff], hv₁D⟩, hadj01⟩
      · have hynotD : y ∉ D := fun hyD ↦
          hy (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hy0, hyD⟩))
        obtain ⟨w, hwD, hadjH⟩ := hD y hynotD
        have hw0 : w ≠ v₀ := fun hw ↦ hiso₀ y (hw ▸ hadjH.symm)
        exact ⟨w, Finset.mem_erase.mpr ⟨hw0, hwD⟩, (jacoGraph n).deleteEdges_le _ hadjH⟩
    have hle : (jacoGraph n).dominationNumber ≤ D'.card :=
      (jacoGraph n).dominationNumber_le_of_isDominatingSet hdom'
    have hcard' : D'.card + 1 = D.card := Finset.card_erase_add_one hv₀D
    have hDcard :
        D.card = ((jacoGraph n).deleteEdges (E : Set (Sym2 (Fin n)))).dominationNumber :=
      hcard
    omega

/-- Whenever `murtageNumber (jacoGraph n) ≠ 1` (`2 ≤ n`), deleting the single leaf edge
$v_1 v_2$ strictly increases the domination number, so `bondageNumber (jacoGraph n) = 1`. -/
theorem bondageNumber_jacoGraph_eq_one_of_murtageNumber_ne_one {n : ℕ} (hn : 2 ≤ n)
    (hm : murtageNumber (jacoGraph n) ≠ 1) :
    bondageNumber (jacoGraph n) = 1 := by
  refine le_antisymm ?_ (bondageNumber_jacoGraph_bounds hn).1
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  let E : Finset (Sym2 (Fin n)) := {s(v₀, v₁)}
  refine (bondageNumber_le_card_of_deleteEdges_lt (E := E) ?_).trans_eq (Finset.card_singleton _)
  let H := (jacoGraph n).deleteEdges (E : Set (Sym2 (Fin n)))
  have hiso₀ : ∀ z : Fin n, ¬ H.Adj v₀ z := fun z hz ↦ by
    rw [deleteEdges_adj] at hz
    have hz1 := (jacoGraph_adj_zero_iff hn z).mp hz.1
    exact hz.2 (by simp [E, hz1, v₀, v₁])
  by_contra! hle_dom
  obtain ⟨D, hD, hcard⟩ := H.exists_isDominatingSet_card_eq_dominationNumber
  have hv₀D : v₀ ∈ D := by_contra fun hnot ↦
    let ⟨w, _, hadj⟩ := hD v₀ hnot; hiso₀ w hadj
  have hD_ge : (jacoGraph n).dominationNumber ≤ D.card :=
    (dominationNumber_anti ((jacoGraph n).deleteEdges_le _)).trans_eq hcard.symm
  have hD_eq : D.card = (jacoGraph n).dominationNumber :=
    le_antisymm (hcard.trans_le hle_dom) hD_ge
  let S : Finset (Fin n) := D.erase v₀
  have hsub : Finset.univ \ (jacoGraph n).finsetClosedNeighborFinset S ⊆ {v₀} := by
    intro y hy
    have hnot : y ∉ (jacoGraph n).finsetClosedNeighborFinset S := (Finset.mem_sdiff.mp hy).2
    rw [Finset.mem_singleton]
    by_contra hy0
    apply hnot
    rw [mem_finsetClosedNeighborFinset]
    by_cases hyD : y ∈ D
    · exact .inl (Finset.mem_erase.mpr ⟨hy0, hyD⟩)
    · obtain ⟨w, hwD, hadjH⟩ := hD y hyD
      have hw0 : w ≠ v₀ := fun hw ↦ hiso₀ y (hw ▸ hadjH.symm)
      have hadjH' : ((jacoGraph n).deleteEdges (E : Set (Sym2 (Fin n)))).Adj w y := hadjH.symm
      exact .inr ⟨w, Finset.mem_erase.mpr ⟨hw0, hwD⟩, (jacoGraph n).deleteEdges_le _ hadjH'⟩
  by_cases hγ1 : (jacoGraph n).dominationNumber ≤ 1
  · have hS0 : S = ∅ := Finset.card_eq_zero.mp (by
      rw [Finset.card_erase_of_mem hv₀D]; omega)
    have hv₁_mem : v₁ ∈ Finset.univ \ (jacoGraph n).finsetClosedNeighborFinset S := by
      simp [hS0]
    have hv₁_eq : v₁ = v₀ := Finset.mem_singleton.mp (hsub hv₁_mem)
    simp [v₀, v₁, Fin.ext_iff] at hv₁_eq
  · have hScard : S.card = (jacoGraph n).dominationNumber - 1 := by
      rw [Finset.card_erase_of_mem hv₀D, hD_eq]
    have hm1 : 1 ≤ murtageNumber (jacoGraph n) := (one_le_murtageNumber_iff _).mpr (by omega)
    have hm_le : murtageNumber (jacoGraph n) ≤ 1 :=
      (murtageNumber_le_card_sdiff_closedNeighborFinset (G := jacoGraph n)
        (Finset.card_pos.mp (by omega : 0 < S.card)) (by omega)).trans
        ((Finset.card_le_card hsub).trans_eq (Finset.card_singleton _))
    exact hm (le_antisymm hm_le hm1)

/-! ### 2. Small-$n$ Bondage Numbers and Counterexamples -/

/-- Exact bondage number `1` on `jacoGraph n` for `n ∈ {2, 3, 6, 7, 8, 9, 10, 11}`. -/
theorem bondageNumber_jacoGraph_two_three_six_to_eleven :
    bondageNumber (jacoGraph 2) = 1 ∧ bondageNumber (jacoGraph 3) = 1 ∧
    bondageNumber (jacoGraph 6) = 1 ∧ bondageNumber (jacoGraph 7) = 1 ∧
    bondageNumber (jacoGraph 8) = 1 ∧ bondageNumber (jacoGraph 9) = 1 ∧
    bondageNumber (jacoGraph 10) = 1 ∧ bondageNumber (jacoGraph 11) = 1 :=
  ⟨bondageNumber_jacoGraph_eq_one_of_murtageNumber_ne_one le_rfl (by simp),
    bondageNumber_jacoGraph_eq_one_of_murtageNumber_ne_one (by decide) (by simp),
    bondageNumber_jacoGraph_eq_one_of_murtageNumber_ne_one (by decide) (by simp),
    bondageNumber_jacoGraph_eq_one_of_murtageNumber_ne_one (by decide) (by simp),
    bondageNumber_jacoGraph_eq_one_of_murtageNumber_ne_one (by decide) (by simp),
    bondageNumber_jacoGraph_eq_one_of_murtageNumber_ne_one (by decide) (by simp),
    bondageNumber_jacoGraph_eq_one_of_murtageNumber_ne_one (by decide) (by simp),
    bondageNumber_jacoGraph_eq_one_of_murtageNumber_ne_one (by decide) (by simp)⟩

/-- The bondage number of `jacoGraph 4` is `2`. -/
@[simp]
theorem bondageNumber_jacoGraph_four : bondageNumber (jacoGraph 4) = 2 := by
  have hb := bondageNumber_jacoGraph_bounds (n := 4) (by decide)
  refine le_antisymm hb.2 ?_
  by_contra! hlt
  have hb1 : bondageNumber (jacoGraph 4) = 1 := by omega
  have hne_edge : ((jacoGraph 4).edgeSet).Nonempty :=
    ⟨s(0, 1), (jacoGraph 4).mem_edgeSet.mpr (jacoGraph_adj_succ (i := 0) (by decide))⟩
  obtain ⟨H, _, hcard, hdom_lt⟩ :=
    exists_le_ncard_sdiff_eq_bondageNumber (G := jacoGraph 4) hne_edge
  rw [hb1] at hcard
  obtain ⟨e, he⟩ := Set.ncard_eq_one.mp hcard
  have hH_ge : (jacoGraph 4).deleteEdges {e} ≤ H := fun u v hadj ↦ by
    rw [deleteEdges_adj, Set.mem_singleton_iff] at hadj
    by_contra hnH
    have hmem : s(u, v) ∈ (jacoGraph 4).edgeSet \ H.edgeSet :=
      ⟨(jacoGraph 4).mem_edgeSet.mpr hadj.1, fun h ↦ hnH (H.mem_edgeSet.mp h)⟩
    rw [he] at hmem
    exact hadj.2 hmem
  have hle2 : ((jacoGraph 4).deleteEdges {e}).dominationNumber ≤ 2 := by
    induction e with | h a b =>
    by_cases he23 : s(a, b) = s((2 : Fin 4), 3)
    · refine (dominationNumber_le_of_isDominatingSet (S := ({1, 3} : Finset (Fin 4)))
        fun u hu ↦ ?_).trans_eq (by decide)
      fin_cases u
      · exact ⟨1, by simp, deleteEdges_adj.mpr
          ⟨jacoGraph_adj_succ (i := 0) (by decide), by rw [he23]; decide⟩⟩
      · exact absurd (by simp) hu
      · exact ⟨1, by simp, deleteEdges_adj.mpr
          ⟨(jacoGraph_adj_succ (i := 1) (by decide)).symm, by rw [he23]; decide⟩⟩
      · exact absurd (by simp) hu
    · refine (dominationNumber_le_of_isDominatingSet (S := ({0, 2} : Finset (Fin 4)))
        fun u hu ↦ ?_).trans_eq (by decide)
      fin_cases u
      · exact absurd (by simp) hu
      · by_cases he01 : s(a, b) = s((0 : Fin 4), 1)
        · exact ⟨2, by simp, deleteEdges_adj.mpr
            ⟨jacoGraph_adj_succ (i := 1) (by decide), by rw [he01]; decide⟩⟩
        · exact ⟨0, by simp, deleteEdges_adj.mpr
            ⟨(jacoGraph_adj_succ (i := 0) (by decide)).symm,
              fun h ↦ he01 (h.symm.trans Sym2.eq_swap)⟩⟩
      · exact absurd (by simp) hu
      · exact ⟨2, by simp, deleteEdges_adj.mpr
          ⟨(jacoGraph_adj_succ (i := 2) (by decide)).symm,
            fun h ↦ he23 (h.symm.trans Sym2.eq_swap)⟩⟩
  have := hdom_lt.trans_le ((dominationNumber_anti hH_ge).trans hle2)
  rw [dominationNumber_jacoGraph_four] at this
  omega

/-- The bondage number of `jacoGraph 5` is `2`. -/
@[simp]
theorem bondageNumber_jacoGraph_five : bondageNumber (jacoGraph 5) = 2 := by
  have hb := bondageNumber_jacoGraph_bounds (n := 5) (by decide)
  refine le_antisymm hb.2 ?_
  by_contra! hlt
  have hb1 : bondageNumber (jacoGraph 5) = 1 := by omega
  have hne_edge : ((jacoGraph 5).edgeSet).Nonempty :=
    ⟨s(0, 1), (jacoGraph 5).mem_edgeSet.mpr (jacoGraph_adj_succ (i := 0) (by decide))⟩
  obtain ⟨H, _, hcard, hdom_lt⟩ :=
    exists_le_ncard_sdiff_eq_bondageNumber (G := jacoGraph 5) hne_edge
  rw [hb1] at hcard
  obtain ⟨e, he⟩ := Set.ncard_eq_one.mp hcard
  have hH_ge : (jacoGraph 5).deleteEdges {e} ≤ H := fun u v hadj ↦ by
    rw [deleteEdges_adj, Set.mem_singleton_iff] at hadj
    by_contra hnH
    have hmem : s(u, v) ∈ (jacoGraph 5).edgeSet \ H.edgeSet :=
      ⟨(jacoGraph 5).mem_edgeSet.mpr hadj.1, fun h ↦ hnH (H.mem_edgeSet.mp h)⟩
    rw [he] at hmem
    exact hadj.2 hmem
  have hadj24 : (jacoGraph 5).Adj 2 4 := jacoGraph_adj_nat.mpr ⟨by decide, by
    change (2 + 1) - jacoInDegree (2 + 1) ≤ 4 + 1 ∧ 4 + 1 ≤ jacoReach (2 + 1)
    simp⟩
  have hle2 : ((jacoGraph 5).deleteEdges {e}).dominationNumber ≤ 2 := by
    induction e with | h a b =>
    by_cases he2 : s(a, b) = s((2 : Fin 5), 3) ∨ s(a, b) = s((2 : Fin 5), 4)
    · refine (dominationNumber_le_of_isDominatingSet (S := ({1, 3} : Finset (Fin 5)))
        fun u hu ↦ ?_).trans_eq (by decide)
      fin_cases u
      · exact ⟨1, by simp, deleteEdges_adj.mpr
          ⟨jacoGraph_adj_succ (i := 0) (by decide),
            by rcases he2 with h | h <;> rw [h] <;> decide⟩⟩
      · exact absurd (by simp) hu
      · exact ⟨1, by simp, deleteEdges_adj.mpr
          ⟨(jacoGraph_adj_succ (i := 1) (by decide)).symm,
            by rcases he2 with h | h <;> rw [h] <;> decide⟩⟩
      · exact absurd (by simp) hu
      · exact ⟨3, by simp, deleteEdges_adj.mpr
          ⟨(jacoGraph_adj_succ (i := 3) (by decide)).symm,
            by rcases he2 with h | h <;> rw [h] <;> decide⟩⟩
    · push Not at he2
      refine (dominationNumber_le_of_isDominatingSet (S := ({0, 2} : Finset (Fin 5)))
        fun u hu ↦ ?_).trans_eq (by decide)
      fin_cases u
      · exact absurd (by simp) hu
      · by_cases he01 : s(a, b) = s((0 : Fin 5), 1)
        · exact ⟨2, by simp, deleteEdges_adj.mpr
            ⟨jacoGraph_adj_succ (i := 1) (by decide), by rw [he01]; decide⟩⟩
        · exact ⟨0, by simp, deleteEdges_adj.mpr
            ⟨(jacoGraph_adj_succ (i := 0) (by decide)).symm,
              fun h ↦ he01 (h.symm.trans Sym2.eq_swap)⟩⟩
      · exact absurd (by simp) hu
      · exact ⟨2, by simp, deleteEdges_adj.mpr
          ⟨(jacoGraph_adj_succ (i := 2) (by decide)).symm,
            fun h ↦ he2.1 (h.symm.trans Sym2.eq_swap)⟩⟩
      · exact ⟨2, by simp, deleteEdges_adj.mpr
          ⟨hadj24.symm, fun h ↦ he2.2 (h.symm.trans Sym2.eq_swap)⟩⟩
  have := hdom_lt.trans_le ((dominationNumber_anti hH_ge).trans hle2)
  rw [dominationNumber_jacoGraph_five] at this
  omega

/-- Explicit refutation of the literal claim `b(J_n(1)) = 1` for all `2 ≤ n` (`main.tex`,
line 137): `bondageNumber (jacoGraph 4) = 2 ≠ 1` (and likewise at `n = 5`). -/
theorem not_literal_bondageNumber_jacoGraph_eq_one :
    ¬ (∀ n : ℕ, 2 ≤ n → bondageNumber (jacoGraph n) = 1) := by
  intro h
  have h4 := h 4 (by decide)
  rw [bondageNumber_jacoGraph_four] at h4
  omega

end Papers.arxiv_1410_8328
