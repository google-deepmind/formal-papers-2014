module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petros A. Petrosyan, "Sequential
   edge-coloring on the subset of vertices of almost regular graphs", arXiv:1401.0836v1,
   https://arxiv.org/abs/1401.0836v1. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1401_0836.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs

import PaperLib.Combinatorics.EdgeColoring.KernelListColoring

/-!
# Sequential Edge-Coloring and Edge-Chromatic Sums of Almost Regular Graphs

This module proves the main theorem and corollaries of Petrosyan's note (`arXiv:1401.0836v1`):

- **Theorem 3** (`exists_isSequentialEdgeColoring_almostRegular`): if `G` is a finite simple graph
  with `G.maxDegree - G.minDegree ≤ 1` and `G.lineGraph.chromaticNumber = G.maxDegree = r`
  (`3 ≤ r`), then `G` admits an `R`-sequential `r`-coloring with
  `|R| ≥ ⌈((r - 1) * n_r + n) / r⌉`, where `n = Fintype.card V` and
  `n_r = {v : V | G.degree v = r}.ncard`.
- **Theorem 2 / Corollary 1** (`exists_isSequentialEdgeColoring_biregular_bipartite`): every
  finite `(r - 1, r)`-biregular bipartite simple graph (`3 ≤ r`) on a nonempty vertex set admits an
  `R`-sequential `r`-coloring with `|R| ≥ ⌈r * n / (2 * r - 1)⌉`.
- **Corollary 2** (`edgeChromaticSum_le_almostRegular`): under the hypotheses of Theorem 3,
  `edgeChromaticSum G ≤ ⌊(2 * n_r * (2 * r - 1) + n * (r - 1) * (r^2 + 2 * r - 2)) / (4 * r)⌋`.

## Main declarations

- `Papers.arxiv_1401_0836.exists_isSequentialEdgeColoring_almostRegular`: Theorem 3.
- `Papers.arxiv_1401_0836.exists_isSequentialEdgeColoring_biregular_bipartite`: Theorem 2 and
  Corollary 1 (using West's nonempty vertex-set graph convention).
- `Papers.arxiv_1401_0836.edgeChromaticSum_le_almostRegular`: Corollary 2.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1401.0836v1`), Theorem 2
(Section 1, lines 82--85; citing Kamalian 2011), Theorem 3 (Section 2, lines 96--152),
Corollary 1 (Section 2, lines 154--157), and Corollary 2 (Section 2, lines 159--183).
-/

public section

open Finset

namespace Papers.arxiv_1401_0836

section Helpers

private lemma two_mul_sum_Icc (n : ℕ) :
    2 * ∑ c ∈ Finset.Icc 1 n, c = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext c
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnot, mul_add, ih]
    ring

private lemma pigeonhole_sum_Icc {V : Type*} (f : ℕ → Finset V) (r M : ℕ) (hr : 1 ≤ r)
    (hsum : ∑ i ∈ Finset.Icc 1 r, (f i).card = M) :
    ∃ i ∈ Finset.Icc 1 r, M ≤ r * (f i).card := by
  by_contra hlt
  push Not at hlt
  have hne : (Finset.Icc 1 r).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hr⟩⟩
  have hstrict :
      ∑ i ∈ Finset.Icc 1 r, r * (f i).card < ∑ _i ∈ Finset.Icc 1 r, M :=
    Finset.sum_lt_sum_of_nonempty hne hlt
  have hlhs : ∑ i ∈ Finset.Icc 1 r, r * (f i).card = r * M := by
    rw [← Finset.mul_sum, hsum]
  have hrhs : ∑ _i ∈ Finset.Icc 1 r, M = r * M := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
  omega

private lemma swap_image_Icc {r i₀ : ℕ} (hi₀ : i₀ ∈ Set.Icc 1 r) (hr : 1 ≤ r) :
    Equiv.swap i₀ r '' Set.Icc 1 r = Set.Icc 1 r := by
  ext c
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Equiv.swap_apply_def]
    split_ifs
    · exact ⟨hr, le_rfl⟩
    · exact hi₀
    · exact hx
  · intro hc
    refine ⟨Equiv.swap i₀ r c, ?_, Equiv.swap_apply_self _ _ _⟩
    rw [Equiv.swap_apply_def]
    split_ifs
    · exact ⟨hr, le_rfl⟩
    · exact hi₀
    · exact hc

private lemma swap_image_Icc_sdiff {r i₀ : ℕ} (hi₀ : i₀ ∈ Set.Icc 1 r) (hr : 1 ≤ r) :
    Equiv.swap i₀ r '' (Set.Icc 1 r \ {i₀}) = Set.Icc 1 (r - 1) := by
  have hmem : ∀ x ∈ Set.Icc 1 r \ ({i₀} : Set ℕ), x ≠ i₀ := by
    intro x hx hxi
    exact hx.2 (Set.mem_singleton_iff.mpr hxi)
  ext c
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxne : x ≠ i₀ := hmem x hx
    have hxr : Equiv.swap i₀ r x ≠ r := by
      intro h
      have : x = Equiv.swap i₀ r r := by
        simpa using congrArg (Equiv.swap i₀ r) h
      rw [Equiv.swap_apply_right] at this
      exact hxne this
    have hmemIcc : Equiv.swap i₀ r x ∈ Set.Icc 1 r := by
      rw [← swap_image_Icc hi₀ hr]
      exact ⟨x, hx.1, rfl⟩
    simp only [Set.mem_Icc] at hmemIcc ⊢
    omega
  · intro hc
    have hcIcc : c ∈ Set.Icc 1 r := ⟨hc.1, hc.2.trans (Nat.sub_le r 1)⟩
    have hcr : c ≠ r := by
      simp only [Set.mem_Icc] at hc
      omega
    refine ⟨Equiv.swap i₀ r c, ⟨?_, ?_⟩, Equiv.swap_apply_self _ _ _⟩
    · rw [← swap_image_Icc hi₀ hr]
      exact ⟨c, hcIcc, rfl⟩
    · intro h
      have h' : Equiv.swap i₀ r c = i₀ := h
      have hc' : c = Equiv.swap i₀ r i₀ := by
        simpa using congrArg (Equiv.swap i₀ r) h'
      rw [Equiv.swap_apply_left] at hc'
      exact hcr hc'

private lemma incidentColorSet_compRight {V : Type*} {G : SimpleGraph V}
    (C : G.EdgeLabeling ℕ) (f : ℕ → ℕ) (v : V) :
    (C.compRight f).incidentColorSet v = f '' C.incidentColorSet v := by
  ext c
  simp only [SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff, Set.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨C.get v w hw, ⟨w, hw, rfl⟩, rfl⟩
  · rintro ⟨c₀, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, rfl⟩

end Helpers

section MainTheorems

/-- **Theorem 3 (Petrosyan).** If `G` is a finite simple graph with
`G.maxDegree - G.minDegree ≤ 1`, `G.lineGraph.chromaticNumber = G.maxDegree`, and
`G.maxDegree = r` (`3 ≤ r`), then `G` admits an `R`-sequential `r`-coloring for a vertex subset
`R : Set V` satisfying
`⌈(((r - 1) * {v : V | G.degree v = r}.ncard + Fintype.card V : ℕ) : ℝ) / (r : ℝ)⌉₊ ≤ R.ncard`.
-/
theorem exists_isSequentialEdgeColoring_almostRegular
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hr : 3 ≤ r) (hdiff : G.maxDegree - G.minDegree ≤ 1)
    (hχ : G.lineGraph.chromaticNumber = G.maxDegree) (hmax : G.maxDegree = r) :
    ∃ (R : Set V) (C : G.EdgeLabeling ℕ),
      IsSequentialEdgeColoring G r R C ∧
        ⌈(((r - 1) * {v : V | G.degree v = r}.ncard + Fintype.card V : ℕ) : ℝ) /
          (r : ℝ)⌉₊ ≤ R.ncard := by
  classical
  have hV_ne : Nonempty V := by
    by_contra hEmpty
    rw [not_nonempty_iff] at hEmpty
    have h0 : G.maxDegree = 0 := G.maxDegree_of_subsingleton
    omega
  have hdeg_bounds : ∀ v : V, G.degree v = r ∨ G.degree v = r - 1 := by
    intro v
    have hlo : G.minDegree ≤ G.degree v := G.minDegree_le_degree v
    have hhi : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
    omega
  have hcol : G.lineGraph.Colorable r := by
    refine (SimpleGraph.chromaticNumber_le_iff_colorable (n := r)).mp ?_
    rw [hχ, hmax]
  obtain ⟨c₀, hc₀⟩ := SimpleGraph.colorable_lineGraph_iff_exists_isProperEdgeColoring.mp hcol
  let fShift : Fin r → ℕ := fun x ↦ x.val + 1
  have hfShift : Function.Injective fShift := fun a b hab ↦ Fin.ext (Nat.add_right_cancel hab)
  let α : G.EdgeLabeling ℕ := c₀.compRight fShift
  have hα_prop : G.IsProperEdgeColoring α := hc₀.compRight_of_injective hfShift
  have hα_mem_Icc : ∀ e : G.edgeSet, α e ∈ Set.Icc 1 r := by
    intro e
    simp only [Set.mem_Icc, α, SimpleGraph.EdgeLabeling.compRight_apply, fShift]
    exact ⟨Nat.le_add_left 1 _, (c₀ e).isLt⟩
  have hα_sub_Icc : ∀ v : V, α.incidentColorSet v ⊆ Set.Icc 1 r := by
    intro v c hc
    obtain ⟨w, hw, rfl⟩ := SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff.mp hc
    exact hα_mem_Icc ⟨s(v, w), hw⟩
  have hα_full : ∀ v : V, G.degree v = r → α.incidentColorSet v = Set.Icc 1 r := by
    intro v hdv
    have hcard : ((Finset.Icc 1 r : Finset ℕ) : Set ℕ).ncard ≤ (α.incidentColorSet v).ncard := by
      rw [Set.ncard_coe_finset, Nat.card_Icc, hα_prop.ncard_incidentColorSet_eq_degree v, hdv]
      omega
    have heq := Set.eq_of_subset_of_ncard_le (by simpa using hα_sub_Icc v) hcard
      (Finset.finite_toSet _)
    simpa only [Finset.coe_Icc] using heq
  have hα_range : Set.range α = Set.Icc 1 r := by
    refine Set.Subset.antisymm (by rintro _ ⟨e, rfl⟩; exact hα_mem_Icc e) ?_
    obtain ⟨v₀, hv₀⟩ := G.exists_maximal_degree_vertex
    have hdv₀ : G.degree v₀ = r := hv₀.symm.trans hmax
    intro k hk
    rw [← hα_full v₀ hdv₀] at hk
    obtain ⟨w, hw, rfl⟩ := SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff.mp hk
    exact ⟨⟨s(v₀, w), hw⟩, rfl⟩
  let Vr : Finset V := Finset.univ.filter fun v ↦ G.degree v = r
  have hVr_coe : (Vr : Set V) = {v : V | G.degree v = r} := by
    ext v; simp [Vr]
  have hVr_card : Vr.card = {v : V | G.degree v = r}.ncard := by
    rw [← hVr_coe, Set.ncard_coe_finset]
  let Vα : ℕ → Finset V := fun i ↦ Finset.univ.filter fun v ↦ i ∉ α.incidentColorSet v
  have hVα_not_Vr : ∀ {i : ℕ} {v : V}, i ∈ Finset.Icc 1 r → v ∈ Vα i → v ∉ Vr := by
    intro i v hi hv hvr
    have hdv : G.degree v = r := (Finset.mem_filter.mp hvr).2
    have hnot : i ∉ α.incidentColorSet v := (Finset.mem_filter.mp hv).2
    rw [hα_full v hdv] at hnot
    exact hnot (Finset.mem_Icc.mp hi)
  have hVα_inc :
      ∀ {i : ℕ} {v : V}, i ∈ Finset.Icc 1 r → v ∈ Vα i →
        α.incidentColorSet v = Set.Icc 1 r \ {i} := by
    intro i v hi hv
    have hvnot : v ∉ Vr := hVα_not_Vr hi hv
    have hdv : G.degree v = r - 1 := by
      rcases hdeg_bounds v with h | h
      · exact False.elim (hvnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩))
      · exact h
    have hsub : α.incidentColorSet v ⊆ ((Finset.Icc 1 r \ {i} : Finset ℕ) : Set ℕ) := by
      intro c hc
      rw [Finset.coe_sdiff, Finset.coe_singleton, Set.mem_sdiff, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · simpa [Finset.coe_Icc] using hα_sub_Icc v hc
      · rintro rfl
        exact (Finset.mem_filter.mp hv).2 hc
    have hcard :
        ((Finset.Icc 1 r \ {i} : Finset ℕ) : Set ℕ).ncard ≤ (α.incidentColorSet v).ncard := by
      rw [Set.ncard_coe_finset, Finset.card_sdiff,
        Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hi),
        Nat.card_Icc, Finset.card_singleton, hα_prop.ncard_incidentColorSet_eq_degree v, hdv]
      omega
    have heq := Set.eq_of_subset_of_ncard_le hsub hcard (Finset.finite_toSet _)
    simpa only [Finset.coe_sdiff, Finset.coe_Icc, Finset.coe_singleton] using heq
  have hVα_disj :
      (Finset.Icc 1 r : Set ℕ).PairwiseDisjoint Vα := by
    intro i hi j hj hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hvi hvj
    have hinc := hVα_inc (Finset.mem_coe.mp hi) hvi
    have hnotj : j ∉ α.incidentColorSet v := (Finset.mem_filter.mp hvj).2
    rw [hinc] at hnotj
    exact hnotj ⟨Finset.mem_Icc.mp (Finset.mem_coe.mp hj), hij.symm⟩
  have hVα_biUnion : (Finset.Icc 1 r).biUnion Vα = Finset.univ \ Vr := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ, true_and, Vα, Vr,
      Finset.mem_filter]
    constructor
    · rintro ⟨i, hi, hnot⟩
      intro hdv
      rw [hα_full v hdv] at hnot
      exact hnot (Finset.mem_Icc.mp hi)
    · intro hne
      have hdv : G.degree v = r - 1 := by
        rcases hdeg_bounds v with h | h
        · exact False.elim (hne h)
        · exact h
      have hdiff_pos :
          0 < (Finset.Icc 1 r \ (α.finite_incidentColorSet_of_finite v).toFinset).card := by
        have hsub : (α.finite_incidentColorSet_of_finite v).toFinset ⊆ Finset.Icc 1 r := by
          intro c hc
          rw [Set.Finite.mem_toFinset] at hc
          exact Finset.mem_Icc.mpr (hα_sub_Icc v hc)
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Nat.card_Icc,
          ← Set.ncard_coe_finset, Set.Finite.coe_toFinset,
          hα_prop.ncard_incidentColorSet_eq_degree v, hdv]
        omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hdiff_pos
      rw [Finset.mem_sdiff, Set.Finite.mem_toFinset] at hi
      exact ⟨i, hi.1, hi.2⟩
  have hsum_Vα : ∑ i ∈ Finset.Icc 1 r, (Vα i).card = Fintype.card V - Vr.card := by
    rw [← Finset.card_biUnion hVα_disj, hVα_biUnion, Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Finset.subset_univ Vr), Finset.card_univ]
  obtain ⟨i₀, hi₀_fin, hi₀_bound⟩ :=
    pigeonhole_sum_Icc Vα r (Fintype.card V - Vr.card) (by omega) hsum_Vα
  have hi₀_set : i₀ ∈ Set.Icc 1 r := Finset.mem_Icc.mp hi₀_fin
  let R : Set V := (Vr : Set V) ∪ (Vα i₀ : Set V)
  let C : G.EdgeLabeling ℕ := α.compRight (Equiv.swap i₀ r)
  have hC_prop : G.IsProperEdgeColoring C :=
    hα_prop.compRight_of_injective (Equiv.swap i₀ r).injective
  have hC_range : Set.range C = Set.Icc 1 r := by
    have hrg : Set.range C = Equiv.swap i₀ r '' Set.range α := by
      ext c
      simp only [Set.mem_image, C]
      constructor
      · rintro ⟨e, rfl⟩
        exact ⟨α e, ⟨e, rfl⟩, rfl⟩
      · rintro ⟨a, ⟨e, rfl⟩, rfl⟩
        exact ⟨e, rfl⟩
    rw [hrg, hα_range, swap_image_Icc hi₀_set (by omega)]
  have hC_seq : ∀ v ∈ R, C.incidentColorSet v = Set.Icc 1 (G.degree v) := by
    intro v hv
    rw [incidentColorSet_compRight]
    rcases hv with hvVr | hvVα
    · have hvVr' : v ∈ Vr := Finset.mem_coe.mp hvVr
      have hdv : G.degree v = r := (Finset.mem_filter.mp hvVr').2
      rw [hdv, hα_full v hdv, swap_image_Icc hi₀_set (by omega)]
    · have hvVα' : v ∈ Vα i₀ := Finset.mem_coe.mp hvVα
      have hvnot : v ∉ Vr := hVα_not_Vr hi₀_fin hvVα'
      have hdv : G.degree v = r - 1 := by
        rcases hdeg_bounds v with h | h
        · exact False.elim (hvnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩))
        · exact h
      rw [hdv, hVα_inc hi₀_fin hvVα', swap_image_Icc_sdiff hi₀_set (by omega)]
  have hdisj_R : Disjoint Vr (Vα i₀) := by
    rw [Finset.disjoint_left]
    intro v hvVr hvVα
    exact hVα_not_Vr hi₀_fin hvVα hvVr
  have hR_card : R.ncard = Vr.card + (Vα i₀).card := by
    have hR_coe : R = ((Vr ∪ Vα i₀ : Finset V) : Set V) := by
      simp [R, Finset.coe_union]
    rw [hR_coe, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj_R]
  have hVr_le : Vr.card ≤ Fintype.card V := by
    simpa [Finset.card_univ] using Finset.card_le_univ Vr
  have hnat_bound : (r - 1) * {v : V | G.degree v = r}.ncard + Fintype.card V ≤ r * R.ncard := by
    rw [← hVr_card, hR_card]
    zify [show 1 ≤ r by omega, hVr_le] at hi₀_bound ⊢
    nlinarith
  refine ⟨R, C, isSequentialEdgeColoring_iff.mpr ⟨hC_prop, hC_range, hC_seq⟩, ?_⟩
  refine Nat.ceil_le.mpr ?_
  rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega)), mul_comm (R.ncard : ℝ) (r : ℝ)]
  exact_mod_cast hnat_bound

/-- **Theorem 2 (Kamalian 2011) and Corollary 1 (Petrosyan).** Every finite `(r - 1, r)`-biregular
bipartite simple graph `G` (`3 ≤ r`) on a nonempty vertex set `V` (following West's nonempty
vertex-set graph convention) admits an `R`-sequential `r`-coloring with
`⌈(r * Fintype.card V : ℝ) / (2 * r - 1)⌉₊ ≤ R.ncard`. -/
theorem exists_isSequentialEdgeColoring_biregular_bipartite
    {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hr : 3 ≤ r) (hbip : IsBiregularBipartite G (r - 1) r) :
    ∃ (R : Set V) (C : G.EdgeLabeling ℕ),
      IsSequentialEdgeColoring G r R C ∧
        ⌈((r * Fintype.card V : ℕ) : ℝ) / ((2 * r - 1 : ℕ) : ℝ)⌉₊ ≤ R.ncard := by
  classical
  obtain ⟨X, Y, hXY, huniv, hX, hY⟩ := isBiregularBipartite_iff.mp hbip
  have hpart : ∀ v : V, v ∈ X ∨ v ∈ Y := fun v ↦ by
    have : v ∈ X ∪ Y := huniv ▸ Set.mem_univ v
    exact this
  have hY_ne : Y.Nonempty := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    rcases hpart v₀ with hvX | hvY
    · have hpos : 0 < G.degree v₀ := by rw [hX v₀ hvX]; omega
      obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v₀).mp hpos
      exact ⟨w, hXY.mem_of_mem_adj hvX hw⟩
    · exact ⟨v₀, hvY⟩
  have hmax : G.maxDegree = r := by
    refine le_antisymm (G.maxDegree_le_of_forall_degree_le r fun v ↦ ?_) ?_
    · rcases hpart v with hvX | hvY
      · rw [hX v hvX]; omega
      · rw [hY v hvY]
    · obtain ⟨y₀, hy₀⟩ := hY_ne
      rw [← hY y₀ hy₀]
      exact G.degree_le_maxDegree y₀
  have hmin : r - 1 ≤ G.minDegree := by
    refine G.le_minDegree_of_forall_le_degree (r - 1) fun v ↦ ?_
    rcases hpart v with hvX | hvY
    · rw [hX v hvX]
    · rw [hY v hvY]; omega
  have hdiff : G.maxDegree - G.minDegree ≤ 1 := by omega
  have hχ : G.lineGraph.chromaticNumber = G.maxDegree :=
    hbip.isBipartite.chromaticNumber_lineGraph_eq_maxDegree
  obtain ⟨R, C, hC, hR_bound⟩ := exists_isSequentialEdgeColoring_almostRegular hr hdiff hχ hmax
  have hVr_eq : {v : V | G.degree v = r} = Y := by
    ext v
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hdv
      rcases hpart v with hvX | hvY
      · have := hX v hvX; omega
      · exact hvY
    · exact hY v
  let Xfin : Finset V := X.toFinset
  let Yfin : Finset V := Y.toFinset
  have hdisj_fin : Disjoint Xfin Yfin := by
    rw [Finset.disjoint_left]
    intro v hvX hvY
    exact Set.disjoint_left.mp hXY.disjoint (Set.mem_toFinset.mp hvX) (Set.mem_toFinset.mp hvY)
  have huniv_fin : Xfin ∪ Yfin = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, Xfin, Yfin, Set.mem_toFinset]
    exact hpart v
  have hcard_sum : Xfin.card + Yfin.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj_fin, huniv_fin, Finset.card_univ]
  have hXY_fin : G.IsBipartiteWith Xfin Yfin := by
    refine ⟨by simpa [Xfin, Yfin] using hXY.disjoint, fun v w hvw ↦ ?_⟩
    simpa [Xfin, Yfin] using hXY.mem_of_adj hvw
  have hdeg_sum : ∑ x ∈ Xfin, G.degree x = ∑ y ∈ Yfin, G.degree y :=
    SimpleGraph.isBipartiteWith_sum_degrees_eq hXY_fin
  have hX_sum : ∑ x ∈ Xfin, G.degree x = Xfin.card * (r - 1) := by
    rw [Finset.sum_congr rfl fun x hx ↦ hX x (Set.mem_toFinset.mp hx), Finset.sum_const,
      smul_eq_mul]
  have hY_sum : ∑ y ∈ Yfin, G.degree y = Yfin.card * r := by
    rw [Finset.sum_congr rfl fun y hy ↦ hY y (Set.mem_toFinset.mp hy), Finset.sum_const,
      smul_eq_mul]
  have hnr_card : {v : V | G.degree v = r}.ncard = Yfin.card := by
    rw [hVr_eq, ← Set.ncard_coe_finset]
    simp [Yfin]
  have hdouble : (2 * r - 1) * Yfin.card = (r - 1) * Fintype.card V := by
    have hmul : Xfin.card * (r - 1) = Yfin.card * r := by
      rw [← hX_sum, ← hY_sum, hdeg_sum]
    zify [show 1 ≤ r by omega, show 1 ≤ 2 * r by omega] at hmul hcard_sum ⊢
    nlinarith
  have hR_nat : (r - 1) * Yfin.card + Fintype.card V ≤ r * R.ncard := by
    rw [← hnr_card]
    have hceil := Nat.ceil_le.mp hR_bound
    rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega)), mul_comm (R.ncard : ℝ) (r : ℝ)] at hceil
    exact_mod_cast hceil
  have hfinal_mul : r * (r * Fintype.card V) ≤ r * ((2 * r - 1) * R.ncard) := by
    zify [show 1 ≤ r by omega, show 1 ≤ 2 * r by omega] at hdouble hR_nat ⊢
    nlinarith
  have hfinal : r * Fintype.card V ≤ (2 * r - 1) * R.ncard :=
    Nat.le_of_mul_le_mul_left hfinal_mul (by omega)
  refine ⟨R, C, hC, Nat.ceil_le.mpr ?_⟩
  rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega)),
    mul_comm (R.ncard : ℝ) (((2 * r - 1 : ℕ) : ℝ))]
  exact_mod_cast hfinal

/-- **Corollary 2 (Petrosyan).** Under the hypotheses of Theorem 3
(`G.maxDegree - G.minDegree ≤ 1`, `G.lineGraph.chromaticNumber = G.maxDegree`, and
`G.maxDegree = r` with `3 ≤ r`), the edge-chromatic sum `Σ'(G)` satisfies
`edgeChromaticSum G ≤ ⌊(2 * n_r * (2 * r - 1) + n * (r - 1) * (r^2 + 2 * r - 2)) / (4 * r)⌋`,
where `n = Fintype.card V` and `n_r = {v : V | G.degree v = r}.ncard`. -/
theorem edgeChromaticSum_le_almostRegular
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hr : 3 ≤ r) (hdiff : G.maxDegree - G.minDegree ≤ 1)
    (hχ : G.lineGraph.chromaticNumber = G.maxDegree) (hmax : G.maxDegree = r) :
    edgeChromaticSum G ≤
      ⌊((2 * {v : V | G.degree v = r}.ncard * (2 * r - 1) +
          Fintype.card V * (r - 1) * (r ^ 2 + 2 * r - 2) : ℕ) : ℝ) / (4 * r : ℝ)⌋₊ := by
  classical
  obtain ⟨R, C, hC, hR_bound⟩ := exists_isSequentialEdgeColoring_almostRegular hr hdiff hχ hmax
  have hdeg_bounds : ∀ v : V, G.degree v = r ∨ G.degree v = r - 1 := by
    intro v
    have hlo : G.minDegree ≤ G.degree v := G.minDegree_le_degree v
    have hhi : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
    omega
  let S : V → Finset ℕ := fun v ↦ (C.finite_incidentColorSet_of_finite v).toFinset
  have hS_sub : ∀ v : V, S v ⊆ Finset.Icc 1 r := by
    intro v c hc
    dsimp only [S] at hc
    rw [Set.Finite.mem_toFinset, SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff] at hc
    obtain ⟨w, hw, rfl⟩ := hc
    have hmem : C.get v w hw ∈ Set.Icc 1 r := by
      rw [← hC.range_eq]
      exact ⟨⟨s(v, w), hw⟩, rfl⟩
    exact Finset.mem_Icc.mpr hmem
  have hS_card : ∀ v : V, (S v).card = G.degree v := by
    intro v
    dsimp only [S]
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact hC.isProperEdgeColoring.ncard_incidentColorSet_eq_degree v
  let Vr : Finset V := Finset.univ.filter fun v ↦ G.degree v = r
  have hVr_coe : (Vr : Set V) = {v : V | G.degree v = r} := by
    ext v; simp [Vr]
  have hVr_card : Vr.card = {v : V | G.degree v = r}.ncard := by
    rw [← hVr_coe, Set.ncard_coe_finset]
  let Rfin : Finset V := R.toFinite.toFinset
  let R2 : Finset V := Rfin \ Vr
  let R3 : Finset V := Finset.univ \ (Vr ∪ Rfin)
  have hsum_Vr : ∀ v ∈ Vr, 2 * ∑ c ∈ S v, c = r * (r + 1) := by
    intro v hv
    have hdv : G.degree v = r := (Finset.mem_filter.mp hv).2
    have hle : (Finset.Icc 1 r).card ≤ (S v).card := by
      rw [Nat.card_Icc, hS_card v, hdv]
      omega
    have heq : S v = Finset.Icc 1 r := Finset.eq_of_subset_of_card_le (hS_sub v) hle
    rw [heq, two_mul_sum_Icc r]
  have hsum_R2 : ∀ v ∈ R2, 2 * ∑ c ∈ S v, c = (r - 1) * r := by
    intro v hv
    rw [Finset.mem_sdiff, Set.Finite.mem_toFinset] at hv
    have hdv : G.degree v = r - 1 := by
      rcases hdeg_bounds v with h | h
      · exact False.elim (hv.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩))
      · exact h
    have hcoe : ((S v : Finset ℕ) : Set ℕ) = (Finset.Icc 1 (r - 1) : Set ℕ) := by
      dsimp only [S]
      rw [Set.Finite.coe_toFinset, hC.incidentColorSet_eq hv.1, hdv, Finset.coe_Icc]
    have heq : S v = Finset.Icc 1 (r - 1) := Finset.coe_injective hcoe
    rw [heq, two_mul_sum_Icc (r - 1), Nat.sub_add_cancel (by omega)]
  have hsum_R3 : ∀ v ∈ R3, 2 * ∑ c ∈ S v, c ≤ (r + 2) * (r - 1) := by
    intro v hv
    rw [Finset.mem_sdiff, Finset.mem_union] at hv
    have hdv : G.degree v = r - 1 := by
      rcases hdeg_bounds v with h | h
      · exact False.elim (hv.2 (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)))
      · exact h
    have hcomp_card : (Finset.Icc 1 r \ S v).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hS_sub v), Nat.card_Icc, hS_card v, hdv]
      omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcomp_card
    have hx_mem : x ∈ Finset.Icc 1 r := by
      have : x ∈ Finset.Icc 1 r \ S v := by rw [hx]; exact Finset.mem_singleton_self x
      exact (Finset.mem_sdiff.mp this).1
    have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx_mem).1
    have hsplit : ∑ c ∈ Finset.Icc 1 r \ S v, c + ∑ c ∈ S v, c = ∑ c ∈ Finset.Icc 1 r, c :=
      Finset.sum_sdiff (hS_sub v)
    rw [hx, Finset.sum_singleton] at hsplit
    have htwo : 2 * x + 2 * ∑ c ∈ S v, c = r * (r + 1) := by
      rw [← mul_add, hsplit, two_mul_sum_Icc r]
    zify [show 1 ≤ r by omega] at hx1 htwo ⊢
    nlinarith
  have hdisj_Vr_R2 : Disjoint Vr R2 := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Finset.mem_sdiff.mp hv2).2 hv1
  have hdisj_VrR2_R3 : Disjoint (Vr ∪ R2) R3 := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [Finset.mem_sdiff] at hv2
    refine hv2.2 ?_
    rcases Finset.mem_union.mp hv1 with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp h).1
  have huniv_eq : Vr ∪ R2 ∪ R3 = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, R2, R3, Finset.mem_sdiff]
    tauto
  have h4C :
      4 * edgeColoringSum G C ≤
        Vr.card * (r * (r + 1)) + R2.card * ((r - 1) * r) + R3.card * ((r + 2) * (r - 1)) := by
    have h2 : 2 * edgeColoringSum G C = ∑ v : V, ∑ c ∈ S v, c :=
      two_mul_edgeColoringSum_eq_sum_incidentColorSet hC.isProperEdgeColoring
    have hA : ∑ v ∈ Vr, 2 * ∑ c ∈ S v, c ≤ ∑ _v ∈ Vr, r * (r + 1) :=
      Finset.sum_le_sum fun v hv ↦ (hsum_Vr v hv).le
    have hB : ∑ v ∈ R2, 2 * ∑ c ∈ S v, c ≤ ∑ _v ∈ R2, (r - 1) * r :=
      Finset.sum_le_sum fun v hv ↦ (hsum_R2 v hv).le
    have hC_sum : ∑ v ∈ R3, 2 * ∑ c ∈ S v, c ≤ ∑ _v ∈ R3, (r + 2) * (r - 1) :=
      Finset.sum_le_sum fun v hv ↦ hsum_R3 v hv
    calc
      4 * edgeColoringSum G C = 2 * (2 * edgeColoringSum G C) := by ring
      _ = ∑ v : V, 2 * ∑ c ∈ S v, c := by rw [h2, Finset.mul_sum]
      _ = ∑ v ∈ Vr, 2 * ∑ c ∈ S v, c + ∑ v ∈ R2, 2 * ∑ c ∈ S v, c +
            ∑ v ∈ R3, 2 * ∑ c ∈ S v, c := by
          rw [← Finset.sum_union hdisj_Vr_R2, ← Finset.sum_union hdisj_VrR2_R3, huniv_eq]
      _ ≤ ∑ _v ∈ Vr, r * (r + 1) + ∑ _v ∈ R2, (r - 1) * r +
            ∑ _v ∈ R3, (r + 2) * (r - 1) :=
          add_le_add (add_le_add hA hB) hC_sum
      _ = Vr.card * (r * (r + 1)) + R2.card * ((r - 1) * r) +
            R3.card * ((r + 2) * (r - 1)) := by
          simp [Finset.sum_const, smul_eq_mul]
  have hpart_card : Vr.card + R2.card + R3.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj_Vr_R2,
      ← Finset.card_union_of_disjoint hdisj_VrR2_R3, huniv_eq, Finset.card_univ]
  have hR_le : R.ncard ≤ Vr.card + R2.card := by
    have hR_eq : R.ncard = Rfin.card := by
      rw [← Set.ncard_coe_finset]
      simp [Rfin]
    have hsub : Rfin ⊆ Vr ∪ R2 := by
      intro v hv
      simp only [Finset.mem_union, R2, Finset.mem_sdiff]
      tauto
    exact hR_eq ▸ (Finset.card_le_card hsub).trans (Finset.card_union_le Vr R2)
  have hR_nat : (r - 1) * Vr.card + Fintype.card V ≤ r * R.ncard := by
    rw [hVr_card]
    have hceil := Nat.ceil_le.mp hR_bound
    rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega)), mul_comm (R.ncard : ℝ) (r : ℝ)] at hceil
    exact_mod_cast hceil
  have hr2_bound : R2.card + R3.card ≤ r * R2.card := by
    zify [show 1 ≤ r by omega] at hpart_card hR_le hR_nat ⊢
    nlinarith
  have h4r_C :
      4 * r * edgeColoringSum G C ≤
        2 * Vr.card * (2 * r - 1) + Fintype.card V * (r - 1) * (r ^ 2 + 2 * r - 2) := by
    have hr1 : 1 ≤ r := by omega
    have hr2 : 1 ≤ 2 * r := by omega
    have hr3 : 2 ≤ r ^ 2 + 2 * r := by nlinarith
    zify [hr1, hr2, hr3] at h4C hpart_card hr2_bound ⊢
    rw [← hpart_card]
    have hmul : 4 * (r : ℤ) * (edgeColoringSum G C : ℤ) ≤
        (r : ℤ) * ((Vr.card : ℤ) * ((r : ℤ) * ((r : ℤ) + 1)) +
          (R2.card : ℤ) * (((r : ℤ) - 1) * (r : ℤ)) +
          (R3.card : ℤ) * (((r : ℤ) + 2) * ((r : ℤ) - 1))) := by
      have h := mul_le_mul_of_nonneg_left h4C (Nat.cast_nonneg r)
      linarith
    have hrem : 0 ≤ 2 * ((r : ℤ) - 1) * ((r : ℤ) * R2.card - (R2.card + R3.card)) := by
      nlinarith
    have hid :
        2 * (Vr.card : ℤ) * (2 * (r : ℤ) - 1) +
            ((Vr.card : ℤ) + R2.card + R3.card) * ((r : ℤ) - 1) * ((r : ℤ) ^ 2 + 2 * r - 2) -
            2 * ((r : ℤ) - 1) * ((r : ℤ) * R2.card - (R2.card + R3.card)) =
          (r : ℤ) * ((Vr.card : ℤ) * ((r : ℤ) * ((r : ℤ) + 1)) +
            (R2.card : ℤ) * (((r : ℤ) - 1) * (r : ℤ)) +
            (R3.card : ℤ) * (((r : ℤ) + 2) * ((r : ℤ) - 1))) := by
      ring
    linarith
  have h4r_G :
      4 * r * edgeChromaticSum G ≤
        2 * {v : V | G.degree v = r}.ncard * (2 * r - 1) +
          Fintype.card V * (r - 1) * (r ^ 2 + 2 * r - 2) := by
    rw [← hVr_card]
    exact (Nat.mul_le_mul_left (4 * r) (edgeChromaticSum_le_of_isSequentialEdgeColoring hC)).trans
      h4r_C
  refine Nat.le_floor ?_
  have h4r_pos : (0 : ℝ) < (4 * r : ℝ) := by
    have : (0 : ℝ) < r := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hr)
    positivity
  rw [le_div_iff₀ h4r_pos]
  have hcast :
      ((edgeChromaticSum G : ℝ) * ((4 * r : ℕ) : ℝ)) ≤
        ((2 * {v : V | G.degree v = r}.ncard * (2 * r - 1) +
            Fintype.card V * (r - 1) * (r ^ 2 + 2 * r - 2) : ℕ) : ℝ) := by
    exact_mod_cast (by linarith [h4r_G] :
      edgeChromaticSum G * (4 * r) ≤
        2 * {v : V | G.degree v = r}.ncard * (2 * r - 1) +
          Fintype.card V * (r - 1) * (r ^ 2 + 2 * r - 2))
  simpa [mul_assoc] using hcast

end MainTheorems

section Witnesses

private lemma neighborFinset_k23_inl
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj] (a : Fin 2) :
    (completeBipartiteGraph (Fin 2) (Fin 3)).neighborFinset (Sum.inl a) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
  ext w
  cases w <;> simp [completeBipartiteGraph_adj]

private lemma neighborFinset_k23_inr
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj] (b : Fin 3) :
    (completeBipartiteGraph (Fin 2) (Fin 3)).neighborFinset (Sum.inr b) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
  ext w
  cases w <;> simp [completeBipartiteGraph_adj]

/-- Non-regular `(2, 3)`-biregular bipartite witness: `completeBipartiteGraph (Fin 2) (Fin 3)`
(`K_{2,3}`) is `(2, 3)`-biregular bipartite. -/
theorem isBiregularBipartite_completeBipartite_fin_two_three :
    let _ : DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj := Classical.decRel _
    IsBiregularBipartite (completeBipartiteGraph (Fin 2) (Fin 3)) 2 3 := by
  classical
  let _ : DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj := Classical.decRel _
  rw [isBiregularBipartite_iff]
  refine ⟨Set.range Sum.inr, Set.range Sum.inl,
    (SimpleGraph.IsBipartiteWith.completeBipartiteGraph (Fin 2) (Fin 3)).symm, ?_, ?_, ?_⟩
  · ext v
    cases v <;> simp
  · rintro _ ⟨b, rfl⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_k23_inr b, Finset.card_map,
      Finset.card_univ, Fintype.card_fin]
  · rintro _ ⟨a, rfl⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_k23_inl a, Finset.card_map,
      Finset.card_univ, Fintype.card_fin]

/-- Intended-domain non-vacuity check for Theorem 2 / Corollary 1 on the non-regular
`(2, 3)`-biregular bipartite graph `K_{2,3}` (`r = 3`, `n = 5`): admits an `R`-sequential
`3`-coloring with `3 ≤ R.ncard`. -/
theorem exists_isSequentialEdgeColoring_completeBipartite_fin_two_three_biregular :
    let _ : DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj := Classical.decRel _
    ∃ (R : Set (Fin 2 ⊕ Fin 3))
      (C : (completeBipartiteGraph (Fin 2) (Fin 3)).EdgeLabeling ℕ),
      IsSequentialEdgeColoring (completeBipartiteGraph (Fin 2) (Fin 3)) 3 R C ∧
        3 ≤ R.ncard := by
  classical
  let _ : DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj := Classical.decRel _
  obtain ⟨R, C, hC, hbound⟩ := exists_isSequentialEdgeColoring_biregular_bipartite
    (G := completeBipartiteGraph (Fin 2) (Fin 3)) (r := 3) (by decide)
    isBiregularBipartite_completeBipartite_fin_two_three
  have hceil : (3 : ℕ) ≤
      ⌈((3 * Fintype.card (Fin 2 ⊕ Fin 3) : ℕ) : ℝ) / ((2 * 3 - 1 : ℕ) : ℝ)⌉₊ := by
    have hcard : Fintype.card (Fin 2 ⊕ Fin 3) = 5 := by decide
    rw [hcard]
    norm_num
  exact ⟨R, C, hC, hceil.trans hbound⟩

/-- Intended-domain non-vacuity check for Theorem 3 and Corollary 2 on the non-bipartite
`3`-regular graph `K_4` (`⊤ : SimpleGraph (Fin 4)`): satisfies `Δ - δ = 0 ≤ 1`,
`χ'(K_4) = Δ(K_4) = 3`, admits a `Set.univ`-sequential `3`-coloring (`4 ≤ R.ncard`), and
satisfies `edgeChromaticSum (⊤ : SimpleGraph (Fin 4)) ≤ 12`. -/
theorem exists_isSequentialEdgeColoring_and_edgeChromaticSum_top_fin_four :
    (∃ (R : Set (Fin 4)) (C : (⊤ : SimpleGraph (Fin 4)).EdgeLabeling ℕ),
        IsSequentialEdgeColoring (⊤ : SimpleGraph (Fin 4)) 3 R C ∧ 4 ≤ R.ncard) ∧
      edgeChromaticSum (⊤ : SimpleGraph (Fin 4)) ≤ 12 := by
  have hmax : (⊤ : SimpleGraph (Fin 4)).maxDegree = 3 := by
    rw [SimpleGraph.maxDegree_top]
    decide
  have hmin : (⊤ : SimpleGraph (Fin 4)).minDegree = 3 := by
    rw [SimpleGraph.minDegree_top]
    decide
  have hdiff : (⊤ : SimpleGraph (Fin 4)).maxDegree - (⊤ : SimpleGraph (Fin 4)).minDegree ≤ 1 := by
    rw [hmax, hmin]
    decide
  have hχ : (⊤ : SimpleGraph (Fin 4)).lineGraph.chromaticNumber =
      (⊤ : SimpleGraph (Fin 4)).maxDegree := by
    rw [SimpleGraph.chromaticNumber_lineGraph_top_fin_four, hmax]
    rfl
  have hnr : {v : Fin 4 | (⊤ : SimpleGraph (Fin 4)).degree v = 3}.ncard = 4 := by
    have hset : {v : Fin 4 | (⊤ : SimpleGraph (Fin 4)).degree v = 3} = Set.univ := by
      ext v
      simp [SimpleGraph.complete_graph_degree]
    rw [hset, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcard : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  constructor
  · obtain ⟨R, C, hC, hbound⟩ :=
      exists_isSequentialEdgeColoring_almostRegular (G := (⊤ : SimpleGraph (Fin 4))) (r := 3)
        (by decide) hdiff hχ hmax
    rw [hnr, hcard] at hbound
    have h4 : (4 : ℕ) ≤ ⌈(((3 - 1) * 4 + 4 : ℕ) : ℝ) / (3 : ℝ)⌉₊ := by
      norm_num
    exact ⟨R, C, hC, h4.trans hbound⟩
  · have hsum :=
      edgeChromaticSum_le_almostRegular (G := (⊤ : SimpleGraph (Fin 4))) (r := 3)
        (by decide) hdiff hχ hmax
    rw [hnr, hcard] at hsum
    have h12 :
        ⌊((2 * 4 * (2 * 3 - 1) + 4 * (3 - 1) * (3 ^ 2 + 2 * 3 - 2) : ℕ) : ℝ) /
          (4 * 3 : ℝ)⌋₊ = 12 := by
      norm_num
    exact hsum.trans_eq h12

end Witnesses

end Papers.arxiv_1401_0836
