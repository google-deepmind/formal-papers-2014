module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, Susanth C, "Introduction to the
   McPherson number, $\Upsilon(G)$ of a simple connected graph", arXiv:1410.8637 (v1),
   https://arxiv.org/abs/1410.8637. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1410_8637.BasicTheory
public import Papers.arxiv_1410_8637.JacoDefs

/-!
# McPherson Numbers of Finite Jaco Graphs ($J_n(1)$)

Formalization of the prime Jaconian vertex, the Hope graph $\mathbb{H}_n(1)$, Theorem 2.3
closed-form formulas for $\Upsilon(J_n(1))$, Table 1 (`3 <= i <= 15`), and the Section 2.1
out-degree vs. McPherson-number uniqueness equivalence from Johan Kok and Susanth C,
*Introduction to the McPherson number, $\Upsilon(G)$ of a simple connected graph*
(`arXiv:1410.8637`).

## Main declarations

All declarations live inside `namespace Papers.arxiv_1410_8637.McPherson`:
- **Prime Jaconian vertex, Hope graph $\mathbb{H}_n(1)$, and Theorem 2.3**:
  - `primeJaconian`, `primeJaconian_def`, `primeJaconian_spec`
  - `hopeGraph`, `hopeGraph_def`, `hopeGraph_adj`, `hopeGraph_iso_top`,
    `hopeGraph_insert_primeJaconian_iso_top`, `hopeGraph_card`,
    `hopeGraph_insert_primeJaconian_card`, `hopeGraph_isMaxClique_of_adj`,
    `hopeGraph_isMaxClique_of_not_adj`
  - `jacoGraph_tail_isClique`, `jacoGraph_cliqueNum`,
    `jacoGraph_mcPhersonNum_eq_jacoOutDeg_sub_one`, `jacoGraph_mcPhersonNum_eq_least_adj_last`,
    `jacoGraph_mcPhersonNum_le_two`, `jacoOutDeg_eq_primeJaconian`, `primeJaconianVertex`,
    `primeJaconianVertex_def`, `primeJaconianVertex_val`, `jacoGraph_mcPhersonNum_primeJaconian`,
    `jacoGraph_mcPhersonNum`
- **Table 1 (`3 <= i <= 15`) and Line 119 / Line 173 uniqueness equivalence**:
  - `jacoTable1RowProp`, `jacoTable1RowProp_def`, `jacoTable1RowProp_iff`, `jacoTable1_all`,
    `jacoTable1_row`
  - `two_le_jacoOutDeg`, `jacoOutDeg_unique_iff_mcPhersonNum_unique`,
    `jacoOutDeg_unique_ge_three_iff_mcPhersonNum_unique`,
    `jacoInf_outDegree_unique_iff_mcPhersonNum_unique`

## Source correspondence

References to `main.tex` (`arXiv:1410.8637v1`, 2014-10-31):
- Section 2.1, Theorem 2.3 and Hope graph $\mathbb{H}_n(1)$ (lines 71–85):
  `primeJaconian`, `hopeGraph`, `hopeGraph_iso_top`, `hopeGraph_insert_primeJaconian_iso_top`,
  `jacoGraph_mcPhersonNum_eq_least_adj_last`, `jacoGraph_mcPhersonNum_primeJaconian`,
  `jacoGraph_mcPhersonNum_eq_jacoOutDeg_sub_one`.
- Section 2.1, Table 1 (lines 86–118): `jacoTable1RowProp`, `jacoTable1_all`, `jacoTable1_row`.
- Section 2.1, Line 119 / Line 173 Conjecture:
  `jacoOutDeg_unique_iff_mcPhersonNum_unique`, `jacoOutDeg_unique_ge_three_iff_mcPhersonNum_unique`.
-/

@[expose] public section

namespace Papers.arxiv_1410_8637

open Finset

namespace McPherson

section JacoMcPherson

/-- The 1-indexed prime Jaconian index of `J_n(1)` (for `n ≥ 2`): the largest `j ∈ [1, n)` such
that `jacoBound j ≤ n` (equivalently `j + d^+(v_j) ≤ n`), so `{v_{j+1}, ..., v_n}` is the Hope
graph `H_n(1)`. -/
def primeJaconian (n : ℕ) : ℕ :=
  #{j ∈ Finset.Ico 1 n | jacoBound j ≤ n}

/-- Definitional unfolding of `McPherson.primeJaconian`. -/
lemma primeJaconian_def (n : ℕ) :
    primeJaconian n = #{j ∈ Finset.Ico 1 n | jacoBound j ≤ n} := rfl

/-- Characterization of `primeJaconian n` for `n ≥ 2`: it satisfies `1 ≤ j < n`,
`jacoBound j ≤ n`, and every `i < n` with `jacoBound i ≤ n` has `i ≤ j`. -/
theorem primeJaconian_spec {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ primeJaconian n ∧ primeJaconian n < n ∧ jacoBound (primeJaconian n) ≤ n ∧
      ∀ i, 1 ≤ i → i < n → jacoBound i ≤ n → i ≤ primeJaconian n := by
  let S := Finset.filter (fun j ↦ jacoBound j ≤ n) (Finset.Ico 1 n)
  have h1_mem : 1 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Ico, jacoBound_one]; omega
  have hS_eq : S = Finset.Ico 1 (primeJaconian n + 1) := by
    have hdown : ∀ a b, 1 ≤ a → a ≤ b → b ∈ S → a ∈ S := by
      intro a b ha hab hb
      simp only [S, Finset.mem_filter, Finset.mem_Ico] at hb ⊢
      exact ⟨⟨ha, by omega⟩, (jacoBound_mono hab).trans hb.2⟩
    have hm : ∃ M : ℕ, 1 ≤ M ∧ S = Finset.Ico 1 (M + 1) := by
      let mx := S.max' ⟨1, h1_mem⟩
      have hmx_mem : mx ∈ S := Finset.max'_mem S ⟨1, h1_mem⟩
      have hmx1 : 1 ≤ mx := (Finset.mem_Ico.mp (Finset.mem_filter.mp hmx_mem).1).1
      refine ⟨mx, hmx1, ?_⟩
      ext i; simp only [Finset.mem_Ico]
      refine ⟨fun hi ↦ ?_, fun ⟨hi1, himx⟩ ↦ hdown i mx hi1 (by omega) hmx_mem⟩
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).1
      have hle := Finset.le_max' S i hi
      omega
    rcases hm with ⟨M, hM1, hSM⟩
    have hp : primeJaconian n = M := by
      change #S = M; rw [hSM, Nat.card_Ico]; omega
    exact hSM.trans (by rw [hp])
  have hp_mem : primeJaconian n ∈ S := by
    rw [hS_eq, Finset.mem_Ico]
    have hcard : 1 ≤ #S := Finset.card_pos.mpr ⟨1, h1_mem⟩
    change 1 ≤ primeJaconian n at hcard; omega
  have hp_info := Finset.mem_Ico.mp (Finset.mem_filter.mp hp_mem).1
  refine ⟨hp_info.1, hp_info.2, (Finset.mem_filter.mp hp_mem).2, fun i hi1 hin hib ↦ ?_⟩
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi1, hin⟩, hib⟩
  rw [hS_eq, Finset.mem_Ico] at hiS; omega

/-- The `0`-indexed prime Jaconian vertex `⟨primeJaconian n - 1, _⟩ : Fin n` of `J_n(1)` for
`n ≥ 2`. -/
def primeJaconianVertex (n : ℕ) (hn : 2 ≤ n) : Fin n :=
  ⟨primeJaconian n - 1, Nat.sub_lt_of_lt (primeJaconian_spec hn).2.1⟩

/-- Definitional unfolding of `McPherson.primeJaconianVertex`. -/
lemma primeJaconianVertex_def (n : ℕ) (hn : 2 ≤ n) :
    primeJaconianVertex n hn =
      ⟨primeJaconian n - 1, Nat.sub_lt_of_lt (primeJaconian_spec hn).2.1⟩ := rfl

@[simp]
theorem primeJaconianVertex_val (n : ℕ) (hn : 2 ≤ n) :
    (primeJaconianVertex n hn).1 = primeJaconian n - 1 := rfl

/-- The Hope graph `H_n(1)`: the induced subgraph of `(jacoGraph n).toSimpleGraphInclusive` on
`{u : Fin n // primeJaconian n ≤ u.1}` (1-indexed vertices `v_{j+1}, ..., v_n` where
`j = primeJaconian n`). -/
def hopeGraph (n : ℕ) : SimpleGraph {u : Fin n // primeJaconian n ≤ u.1} :=
  (jacoGraph n).toSimpleGraphInclusive.induce {u : Fin n | primeJaconian n ≤ u.1}

/-- Definitional unfolding of `McPherson.hopeGraph`. -/
lemma hopeGraph_def (n : ℕ) :
    hopeGraph n =
      (jacoGraph n).toSimpleGraphInclusive.induce {u : Fin n | primeJaconian n ≤ u.1} := rfl

/-- Adjacency characterization for `McPherson.hopeGraph`. -/
@[simp]
theorem hopeGraph_adj {n : ℕ} (u v : {u : Fin n // primeJaconian n ≤ u.1}) :
    (hopeGraph n).Adj u v ↔ (jacoGraph n).toSimpleGraphInclusive.Adj u.1 v.1 := .rfl

/-- For every `n : ℕ`, the Hope graph `H_n(1)` is isomorphic to the complete graph `⊤` on
`{u : Fin n // primeJaconian n ≤ u.1}` (`main.tex` lines 83–84). -/
def hopeGraph_iso_top (n : ℕ) :
    hopeGraph n ≃g (⊤ : SimpleGraph {u : Fin n // primeJaconian n ≤ u.1}) := by
  have htop : hopeGraph n = ⊤ := by
    rw [_root_.SimpleGraph.eq_top_iff_forall_ne_adj]
    intro u v hne
    rcases Nat.lt_or_ge n 2 with hnlt | hn2
    · interval_cases n
      · exact Fin.elim0 u.1
      · exact (hne (Subtype.ext (Subsingleton.elim u.1 v.1))).elim
    · obtain ⟨hj1, hjn, _, hmax⟩ := primeJaconian_spec hn2
      have hn_le_jb : n ≤ jacoBound (primeJaconian n + 1) := by
        by_cases hj1n : primeJaconian n + 1 < n
        · by_contra! hlt
          have := hmax (primeJaconian n + 1) (by omega) hj1n hlt.le; omega
        · have heq : primeJaconian n + 1 = n := by omega
          rw [heq]; have := succ_le_jacoBound (by omega : 1 ≤ n); omega
      rw [hopeGraph_adj, jacoGraph_underlying_adj]
      refine ⟨fun h ↦ hne (Subtype.ext h), ?_⟩
      have hu : primeJaconian n ≤ u.1.1 := u.2
      have hv : primeJaconian n ≤ v.1.1 := v.2
      have hu2 := u.1.2; have hv2 := v.1.2
      have hmono := jacoBound_mono (by omega : primeJaconian n + 1 ≤ min u.1.1 v.1.1 + 1)
      omega
  exact ⟨Equiv.refl _, by rw [htop]; exact .rfl⟩

/-- When `2 ≤ n` and `(v_j, v_n)` is an arc in `J_n(1)` (`j = primeJaconian n`), adjoining `v_j`
to `H_n(1)` yields the induced subgraph on `{u : Fin n // primeJaconian n - 1 ≤ u.1}`, which is
isomorphic to the complete graph `⊤` (`main.tex` line 83). -/
def hopeGraph_insert_primeJaconian_iso_top {n : ℕ} (hn : 2 ≤ n)
    (hadj : (jacoGraph n).Adj (primeJaconianVertex n hn)
      ⟨n - 1, Nat.sub_lt (Nat.le_of_succ_le hn) zero_lt_one⟩) :
    (jacoGraph n).toSimpleGraphInclusive.induce {u : Fin n | primeJaconian n - 1 ≤ u.1} ≃g
      (⊤ : SimpleGraph {u : Fin n // primeJaconian n - 1 ≤ u.1}) := by
  have htop :
      (jacoGraph n).toSimpleGraphInclusive.induce {u : Fin n | primeJaconian n - 1 ≤ u.1} = ⊤ := by
    rw [_root_.SimpleGraph.eq_top_iff_forall_ne_adj]
    intro u v hne
    obtain ⟨hj1, hjn, _, _⟩ := primeJaconian_spec hn
    simp only [jacoGraph_adj, primeJaconianVertex_val] at hadj
    have hjb : n ≤ jacoBound (primeJaconian n) := by
      have h2 := hadj.2
      rwa [Nat.sub_add_cancel hj1, Nat.sub_add_cancel (by omega : 1 ≤ n)] at h2
    rw [_root_.SimpleGraph.induce_adj, jacoGraph_underlying_adj]
    refine ⟨fun h ↦ hne (Subtype.ext h), ?_⟩
    have hu : primeJaconian n - 1 ≤ u.1.1 := u.2
    have hv : primeJaconian n - 1 ≤ v.1.1 := v.2
    have hu2 := u.1.2; have hv2 := v.1.2
    have hmono := jacoBound_mono (by omega : primeJaconian n ≤ min u.1.1 v.1.1 + 1)
    exact (by omega : max u.1.1 v.1.1 + 1 ≤ n).trans (hjb.trans hmono)
  exact ⟨Equiv.refl _, by rw [htop]; exact .rfl⟩

private theorem card_fin_ge (n a : ℕ) :
    #(Finset.univ.filter fun u : Fin n ↦ a ≤ u.1) = n - a := by
  let f : {x : ℕ // x ∈ Finset.Ico a n} → Fin n :=
    fun x ↦ ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩
  have hfinj : Function.Injective f := fun x y h ↦ Subtype.ext (congrArg Fin.val h)
  let S : Finset (Fin n) := (Finset.Ico a n).attach.image f
  have hbij : S = Finset.univ.filter fun u : Fin n ↦ a ≤ u.1 := by
    ext u
    simp only [S, Finset.mem_image, Finset.mem_attach, true_and, Finset.mem_filter,
      Finset.mem_univ]
    exact ⟨by rintro ⟨⟨y, hy⟩, rfl⟩; exact (Finset.mem_Ico.mp hy).1,
      fun hu ↦ ⟨⟨u.1, Finset.mem_Ico.mpr ⟨hu, u.2⟩⟩, Fin.ext rfl⟩⟩
  rw [← hbij, Finset.card_image_of_injective _ hfinj, Finset.card_attach, Nat.card_Ico]

/-- Cardinality of the vertex set `{u : Fin n // primeJaconian n ≤ u.1}` of the Hope graph
`H_n(1)`. -/
theorem hopeGraph_card (n : ℕ) :
    Fintype.card {u : Fin n // primeJaconian n ≤ u.1} = n - primeJaconian n := by
  rw [Fintype.card_subtype, card_fin_ge]

/-- Cardinality of `{u : Fin n // primeJaconian n - 1 ≤ u.1}` for `n ≥ 2`. -/
theorem hopeGraph_insert_primeJaconian_card {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card {u : Fin n // primeJaconian n - 1 ≤ u.1} = (n - primeJaconian n) + 1 := by
  obtain ⟨hj1, hjn, _, _⟩ := primeJaconian_spec hn
  rw [Fintype.card_subtype, card_fin_ge]
  omega

private theorem jacoGraph_cliqueNum_le {n : ℕ} (hn : 1 ≤ n) :
    (jacoGraph n).toSimpleGraphInclusive.cliqueNum ≤ jacoInDeg n + 1 := by
  obtain ⟨s, hs⟩ := (jacoGraph n).toSimpleGraphInclusive.exists_isNClique_cliqueNum
  have hs_ne : s.Nonempty := by
    have hsgl : (jacoGraph n).toSimpleGraphInclusive.IsClique ({⟨0, hn⟩} : Finset (Fin n)) := by
      simp
    have h1 : 1 ≤ (jacoGraph n).toSimpleGraphInclusive.cliqueNum := by
      simpa using hsgl.card_le_cliqueNum
    exact Finset.card_pos.mp (hs.card_eq.symm ▸ h1)
  let m := s.min' hs_ne; let M := s.max' hs_ne
  have hm_le_M : m.1 ≤ M.1 := Finset.min'_le s M (Finset.max'_mem s hs_ne)
  have hsub : s ⊆ (Finset.Icc m.1 M.1).attach.image
      (fun x ↦ (⟨x.1, by have hx := Finset.mem_Icc.mp x.2; omega⟩ : Fin n)) := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Icc]
    exact ⟨x.1, ⟨Finset.min'_le s x hx, Finset.le_max' s x hx⟩, Fin.ext rfl⟩
  have hcard_le : s.card ≤ M.1 + 1 - m.1 := by
    calc s.card ≤ #((Finset.Icc m.1 M.1).attach.image
            (fun x ↦ (⟨x.1, by have hx := Finset.mem_Icc.mp x.2; omega⟩ : Fin n))) :=
          Finset.card_le_card hsub
      _ = M.1 + 1 - m.1 := by
          rw [Finset.card_image_of_injective _ (fun a b h ↦ by ext; exact congrArg Fin.val h),
            Finset.card_attach, Nat.card_Icc]
  rcases eq_or_lt_of_le hm_le_M with heq | hlt
  · have hpos := Finset.card_pos.mpr hs_ne; rw [← hs.card_eq]; omega
  · have hadj := hs.isClique (Finset.min'_mem s hs_ne) (Finset.max'_mem s hs_ne)
      (Fin.ne_of_val_ne hlt.ne)
    rw [jacoGraph_underlying_adj, Nat.min_eq_left hm_le_M, Nat.max_eq_right hm_le_M] at hadj
    have hin1 : jacoOutDeg (M.1 + 1) ≤ m.1 + 1 :=
      (le_jacoBound_iff (by omega) (by omega)).mp hadj.2
    rw [jacoOutDeg_def] at hin1
    have hltM := jacoInDeg_lt (by omega : 1 ≤ M.1 + 1)
    have hin_mono : jacoInDeg (M.1 + 1) ≤ jacoInDeg n := jacoInDeg_mono M.2
    rw [← hs.card_eq]; omega

/-- When `2 ≤ n` and `(v_j, v_n)` is an arc in `J_n(1)` (`j = primeJaconian n`),
`{u : Fin n // primeJaconian n - 1 ≤ u.1}` forms a maximum clique in
`(jacoGraph n).toSimpleGraphInclusive`. -/
theorem hopeGraph_isMaxClique_of_adj {n : ℕ} (hn : 2 ≤ n)
    (hadj : (jacoGraph n).Adj (primeJaconianVertex n hn)
      ⟨n - 1, Nat.sub_lt (Nat.le_of_succ_le hn) zero_lt_one⟩) :
    (jacoGraph n).toSimpleGraphInclusive.IsNClique
      (jacoGraph n).toSimpleGraphInclusive.cliqueNum
      (Finset.univ.filter fun u : Fin n ↦ primeJaconian n - 1 ≤ u.1) := by
  let S : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ primeJaconian n - 1 ≤ u.1
  have hclique : (jacoGraph n).toSimpleGraphInclusive.IsClique (S : Set (Fin n)) := by
    intro u hu v hv hne
    have hu' : primeJaconian n - 1 ≤ u.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
    have hv' : primeJaconian n - 1 ≤ v.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
    let f := hopeGraph_insert_primeJaconian_iso_top hn hadj
    have hne' : f ⟨u, hu'⟩ ≠ f ⟨v, hv'⟩ := fun h ↦ hne (congrArg Subtype.val (f.injective h))
    exact (f.map_adj_iff).mp ((_root_.SimpleGraph.top_adj _ _).mpr hne')
  obtain ⟨hj1, hjn, hjb_le, _⟩ := primeJaconian_spec hn
  have hcard : S.card = (n - primeJaconian n) + 1 := by
    change #(Finset.univ.filter fun u : Fin n ↦ primeJaconian n - 1 ≤ u.1) =
      (n - primeJaconian n) + 1
    rw [card_fin_ge]; omega
  have hle_cn : (n - primeJaconian n) + 1 ≤ (jacoGraph n).toSimpleGraphInclusive.cliqueNum :=
    hcard ▸ hclique.card_le_cliqueNum
  have hjb : n ≤ jacoBound (primeJaconian n) := by
    simp only [jacoGraph_adj, primeJaconianVertex_val] at hadj
    have h2 := hadj.2
    rwa [Nat.sub_add_cancel hj1, Nat.sub_add_cancel (by omega : 1 ≤ n)] at h2
  have hp_le_out : primeJaconian n ≤ jacoOutDeg n := by
    by_contra! hlt
    have hb_le :=
      (le_jacoBound_iff (jacoOutDeg_pos (by omega : 1 ≤ n)) (by omega : 1 ≤ n)).mpr le_rfl
    have hstr := jacoBound_strictMono hlt
    omega
  rw [jacoOutDeg_def] at hp_le_out
  have hlt_in := jacoInDeg_lt (by omega : 1 ≤ n)
  have hcn_le : (jacoGraph n).toSimpleGraphInclusive.cliqueNum ≤ (n - primeJaconian n) + 1 :=
    (jacoGraph_cliqueNum_le (by omega : 1 ≤ n)).trans (by omega)
  exact ⟨hclique, hcard.trans (by omega)⟩

/-- When `2 ≤ n` and `(v_j, v_n)` is not an arc in `J_n(1)` (`j = primeJaconian n`), the Hope
graph `H_n(1)` vertex set `{u : Fin n // primeJaconian n ≤ u.1}` forms a maximum clique in
`(jacoGraph n).toSimpleGraphInclusive`. -/
theorem hopeGraph_isMaxClique_of_not_adj {n : ℕ} (hn : 2 ≤ n)
    (hnadj : ¬ (jacoGraph n).Adj (primeJaconianVertex n hn)
      ⟨n - 1, Nat.sub_lt (Nat.le_of_succ_le hn) zero_lt_one⟩) :
    (jacoGraph n).toSimpleGraphInclusive.IsNClique
      (jacoGraph n).toSimpleGraphInclusive.cliqueNum
      (Finset.univ.filter fun u : Fin n ↦ primeJaconian n ≤ u.1) := by
  let S : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ primeJaconian n ≤ u.1
  have hclique : (jacoGraph n).toSimpleGraphInclusive.IsClique (S : Set (Fin n)) := by
    intro u hu v hv hne
    have hu' : primeJaconian n ≤ u.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
    have hv' : primeJaconian n ≤ v.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
    let f := hopeGraph_iso_top n
    have hne' : f ⟨u, hu'⟩ ≠ f ⟨v, hv'⟩ := fun h ↦ hne (congrArg Subtype.val (f.injective h))
    exact (hopeGraph_adj _ _).mp ((f.map_adj_iff).mp ((_root_.SimpleGraph.top_adj _ _).mpr hne'))
  obtain ⟨hj1, _, _, _⟩ := primeJaconian_spec hn
  have hcard : S.card = n - primeJaconian n := card_fin_ge n (primeJaconian n)
  have hle_cn : n - primeJaconian n ≤ (jacoGraph n).toSimpleGraphInclusive.cliqueNum :=
    hcard ▸ hclique.card_le_cliqueNum
  have hnot_jb : ¬ n ≤ jacoBound (primeJaconian n) := by
    intro hle
    apply hnadj
    simp only [jacoGraph_adj, primeJaconianVertex_val]
    refine ⟨by omega, ?_⟩
    rwa [Nat.sub_add_cancel hj1, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hnot_out : ¬ jacoOutDeg n ≤ primeJaconian n :=
    fun hle ↦ hnot_jb ((le_jacoBound_iff hj1 (by omega : 1 ≤ n)).mpr hle)
  rw [jacoOutDeg_def] at hnot_out
  have hlt_in := jacoInDeg_lt (by omega : 1 ≤ n)
  have hcn_le : (jacoGraph n).toSimpleGraphInclusive.cliqueNum ≤ n - primeJaconian n :=
    (jacoGraph_cliqueNum_le (by omega : 1 ≤ n)).trans (by omega)
  exact ⟨hclique, hcard.trans (by omega)⟩

/-- Auxiliary lower-endpoint bound: for `n ≥ 1`, `{v_{jacoOutDeg n}, ..., v_n}` (0-indexed
`{jacoOutDeg n - 1, ..., n - 1}`) is a clique in `(jacoGraph n).toSimpleGraphInclusive`. -/
theorem jacoGraph_tail_isClique {n : ℕ} (hn : 1 ≤ n) :
    (jacoGraph n).toSimpleGraphInclusive.IsClique
      (((Finset.Ico (jacoOutDeg n - 1) n).attach.image
        (fun x ↦ (⟨x.1, (Finset.mem_Ico.mp x.2).2⟩ : Fin n)) : Finset (Fin n)) : Set (Fin n)) := by
  intro x hx y hy hne
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and,
    Subtype.exists, Finset.mem_Ico] at hx hy
  rcases hx with ⟨ax, ⟨hx1, _⟩, rfl⟩; rcases hy with ⟨ay, ⟨hy1, _⟩, rfl⟩
  rw [jacoGraph_underlying_adj]
  refine ⟨hne, ?_⟩
  have hp := jacoOutDeg_pos hn
  exact (by omega : max ax ay + 1 ≤ n).trans
    ((le_jacoBound_iff (by omega : 1 ≤ min ax ay + 1) hn).mpr (by omega : jacoOutDeg n ≤ _))

/-- The clique number of `(jacoGraph n).toSimpleGraphInclusive` for `n ≥ 1` is
`jacoInDeg n + 1 = n + 1 - jacoOutDeg n`. -/
theorem jacoGraph_cliqueNum {n : ℕ} (hn : 1 ≤ n) :
    (jacoGraph n).toSimpleGraphInclusive.cliqueNum = jacoInDeg n + 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := (jacoGraph n).toSimpleGraphInclusive.exists_isNClique_cliqueNum
    have hs_ne : s.Nonempty := by
      have hsgl : (jacoGraph n).toSimpleGraphInclusive.IsClique ({⟨0, hn⟩} : Finset (Fin n)) := by
        simp
      have h1 : 1 ≤ (jacoGraph n).toSimpleGraphInclusive.cliqueNum := by
        simpa using hsgl.card_le_cliqueNum
      exact Finset.card_pos.mp (hs.card_eq.symm ▸ h1)
    let m := s.min' hs_ne; let M := s.max' hs_ne
    have hm_le_M : m.1 ≤ M.1 := Finset.min'_le s M (Finset.max'_mem s hs_ne)
    have hsub : s ⊆ (Finset.Icc m.1 M.1).attach.image
        (fun x ↦ (⟨x.1, by have hx := Finset.mem_Icc.mp x.2; omega⟩ : Fin n)) := by
      intro x hx
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Icc]
      exact ⟨x.1, ⟨Finset.min'_le s x hx, Finset.le_max' s x hx⟩, Fin.ext rfl⟩
    have hcard_le : s.card ≤ M.1 + 1 - m.1 := by
      calc s.card ≤ #((Finset.Icc m.1 M.1).attach.image
              (fun x ↦ (⟨x.1, by have hx := Finset.mem_Icc.mp x.2; omega⟩ : Fin n))) :=
            Finset.card_le_card hsub
        _ = M.1 + 1 - m.1 := by
            rw [Finset.card_image_of_injective _ (fun a b h ↦ by ext; exact congrArg Fin.val h),
              Finset.card_attach, Nat.card_Icc]
    rcases eq_or_lt_of_le hm_le_M with heq | hlt
    · have hpos := Finset.card_pos.mpr hs_ne; rw [← hs.card_eq]; omega
    · have hadj := hs.isClique (Finset.min'_mem s hs_ne) (Finset.max'_mem s hs_ne)
        (Fin.ne_of_val_ne hlt.ne)
      rw [jacoGraph_underlying_adj, Nat.min_eq_left hm_le_M, Nat.max_eq_right hm_le_M] at hadj
      have hin1 : jacoOutDeg (M.1 + 1) ≤ m.1 + 1 :=
        (le_jacoBound_iff (by omega) (by omega)).mp hadj.2
      rw [jacoOutDeg_def] at hin1
      have hltM := jacoInDeg_lt (by omega : 1 ≤ M.1 + 1)
      have hin_mono : jacoInDeg (M.1 + 1) ≤ jacoInDeg n := jacoInDeg_mono M.2
      rw [← hs.card_eq]; omega
  · have hc := (jacoGraph_tail_isClique hn).card_le_cliqueNum
    have hcard_tail : #((Finset.Ico (jacoOutDeg n - 1) n).attach.image
        (fun x ↦ (⟨x.1, (Finset.mem_Ico.mp x.2).2⟩ : Fin n))) = jacoInDeg n + 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ by ext; exact congrArg Fin.val h),
        Finset.card_attach, Nat.card_Ico, jacoOutDeg_def]
      have hlt := jacoInDeg_lt hn; omega
    rwa [hcard_tail] at hc

/-- Closed-form identity for the McPherson number of every finite Jaco graph `J_n(1)` (`n ≥ 1`):
`Υ(J_n(1)) = jacoOutDeg n - 1 = d^+(v_n) - 1`. -/
theorem jacoGraph_mcPhersonNum_eq_jacoOutDeg_sub_one {n : ℕ} (hn : 1 ≤ n) :
    Digraph.mcPhersonNum (jacoGraph n) = jacoOutDeg n - 1 := by
  rw [Digraph.mcPhersonNum_eq_toSimpleGraphInclusive,
    SimpleGraph.mcPhersonNum_eq_card_sub_cliqueNum,
    jacoGraph_cliqueNum hn, Fintype.card_fin, jacoOutDeg_def]
  have hlt := jacoInDeg_lt hn; omega

/-- Lowest-indexed neighbor characterization for `J_n(1)` (`n ≥ 2`): if `vi : Fin n` (`1`-indexed
`v_{vi.1 + 1}`) is the lowest-indexed vertex with an arc to `vn = ⟨n - 1, _⟩`, then
`Υ(J_n(1)) = vi.1 = (vi.1 + 1) - 1`. -/
theorem jacoGraph_mcPhersonNum_eq_least_adj_last {n : ℕ} (hn : 2 ≤ n) {vi : Fin n}
    (hadj : (jacoGraph n).Adj vi ⟨n - 1, Nat.sub_lt (Nat.le_of_succ_le hn) zero_lt_one⟩)
    (hmin : ∀ w : Fin n,
      (jacoGraph n).Adj w ⟨n - 1, Nat.sub_lt (Nat.le_of_succ_le hn) zero_lt_one⟩ → vi ≤ w) :
    Digraph.mcPhersonNum (jacoGraph n) = vi.1 := by
  have hn1 : 1 ≤ n := Nat.le_of_succ_le hn
  rw [jacoGraph_mcPhersonNum_eq_jacoOutDeg_sub_one hn1]
  rw [jacoGraph_adj] at hadj
  have hge : jacoOutDeg n ≤ vi.1 + 1 :=
    (le_jacoBound_iff (by omega) hn1).mp (by simpa [Nat.sub_add_cancel hn1] using hadj.2)
  have hp := jacoOutDeg_pos hn1; have hlt_in := jacoInDeg_lt hn1
  have hd_pos : 1 ≤ jacoInDeg n :=
    (jacoInDeg_eval (by omega : 2 ≤ 15) rfl : jacoInDeg 2 = 1) ▸ jacoInDeg_mono hn
  let w0 : Fin n := ⟨jacoOutDeg n - 1, by rw [jacoOutDeg_def]; omega⟩
  have hw0_adj : (jacoGraph n).Adj w0 ⟨n - 1, Nat.sub_lt hn1 zero_lt_one⟩ := by
    rw [jacoGraph_adj]; refine ⟨by dsimp [w0]; rw [jacoOutDeg_def]; omega, ?_⟩
    dsimp [w0]; rw [Nat.sub_add_cancel hn1, Nat.sub_add_cancel hp]
    exact (le_jacoBound_iff hp hn1).mpr le_rfl
  have hle : vi.1 ≤ jacoOutDeg n - 1 := hmin w0 hw0_adj
  omega

/-- The McPherson number of `J_n(1)` for `n = 0, 1, 2` vanishes. -/
theorem jacoGraph_mcPhersonNum_le_two {n : ℕ} (hn : n ≤ 2) :
    Digraph.mcPhersonNum (jacoGraph n) = 0 := by
  interval_cases n
  · rw [Digraph.mcPhersonNum_eq_toSimpleGraphInclusive,
      SimpleGraph.mcPhersonNum_eq_card_sub_cliqueNum, Fintype.card_fin]; simp
  · rw [jacoGraph_mcPhersonNum_eq_jacoOutDeg_sub_one (by omega), jacoOutDeg_one]
  · have hd2 : jacoInDeg 2 = 1 := jacoInDeg_eval (by omega) rfl
    rw [jacoGraph_mcPhersonNum_eq_jacoOutDeg_sub_one (by omega), jacoOutDeg_def, hd2]

/-- Relation between `jacoOutDeg n` and `primeJaconian n` for `n ≥ 2`:
`jacoOutDeg n = primeJaconian n` if `n ≤ jacoBound (primeJaconian n)`, and `primeJaconian n + 1`
otherwise. -/
theorem jacoOutDeg_eq_primeJaconian {n : ℕ} (hn : 2 ≤ n) :
    let j := primeJaconian n
    jacoOutDeg n = if n ≤ jacoBound j then j else j + 1 := by
  dsimp only
  obtain ⟨hj1, hjn, _, hmax⟩ := primeJaconian_spec hn
  split_ifs with he
  · have hle := (le_jacoBound_iff hj1 (by omega : 1 ≤ n)).mp he
    have hge : primeJaconian n ≤ jacoOutDeg n := by
      by_contra! hlt
      have hb_le :=
        (le_jacoBound_iff (jacoOutDeg_pos (by omega : 1 ≤ n)) (by omega : 1 ≤ n)).mpr le_rfl
      have hstr := jacoBound_strictMono hlt; omega
    omega
  · have hnot_le : ¬ jacoOutDeg n ≤ primeJaconian n :=
      fun hle ↦ he ((le_jacoBound_iff hj1 (by omega : 1 ≤ n)).mpr hle)
    have hle : jacoOutDeg n ≤ primeJaconian n + 1 := by
      by_cases hj1n : primeJaconian n + 1 < n
      · have hgt_b : n < jacoBound (primeJaconian n + 1) := by
          by_contra! hle_b
          have := hmax (primeJaconian n + 1) (by omega) hj1n hle_b; omega
        exact (le_jacoBound_iff (by omega : 1 ≤ primeJaconian n + 1)
          (by omega : 1 ≤ n)).mp hgt_b.le
      · have h_eq : primeJaconian n + 1 = n := by omega
        rw [h_eq, jacoOutDeg_def]; omega
    omega

/-- **Theorem 2.3**: closed-form formula for the McPherson number of `J_n(1)` (`n ≥ 3`) in terms
of the prime Jaconian vertex `v_j` (`0`-indexed `primeJaconianVertex n`): `Υ(J_n(1)) = j - 1` if
`(v_j, v_n)` is an arc in `J_n(1)`, and `Υ(J_n(1)) = j` otherwise. -/
theorem jacoGraph_mcPhersonNum_primeJaconian {n : ℕ} (hn : 3 ≤ n) :
    let j := primeJaconian n
    let vj : Fin n := primeJaconianVertex n (Nat.le_of_succ_le hn)
    let vn : Fin n := ⟨n - 1, Nat.sub_lt (Nat.le_of_succ_le (Nat.le_of_succ_le hn)) zero_lt_one⟩
    Digraph.mcPhersonNum (jacoGraph n) = if (jacoGraph n).Adj vj vn then j - 1 else j := by
  dsimp only
  obtain ⟨hj1, hjn, _, _⟩ := primeJaconian_spec (by omega : 2 ≤ n)
  have hadj_iff :
      (jacoGraph n).Adj (primeJaconianVertex n (Nat.le_of_succ_le hn))
          ⟨n - 1, Nat.sub_lt (Nat.le_of_succ_le (Nat.le_of_succ_le hn)) zero_lt_one⟩ ↔
        n ≤ jacoBound (primeJaconian n) := by
    simp only [jacoGraph_adj, primeJaconianVertex_val]
    rw [Nat.sub_add_cancel hj1, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    exact and_iff_right (by omega)
  rw [jacoGraph_mcPhersonNum_eq_jacoOutDeg_sub_one (by omega : 1 ≤ n),
    jacoOutDeg_eq_primeJaconian (by omega : 2 ≤ n)]
  simp only [hadj_iff]; split_ifs <;> omega

/-- Arithmetic form of `jacoGraph_mcPhersonNum_primeJaconian` valid for `n ≥ 2`. -/
theorem jacoGraph_mcPhersonNum {n : ℕ} (hn : 2 ≤ n) :
    let j := primeJaconian n
    Digraph.mcPhersonNum (jacoGraph n) = if n ≤ jacoBound j then j - 1 else j := by
  dsimp only
  rw [jacoGraph_mcPhersonNum_eq_jacoOutDeg_sub_one (by omega : 1 ≤ n),
    jacoOutDeg_eq_primeJaconian hn]
  split_ifs <;> omega

end JacoMcPherson

section Table1

/-- Predicate verifying a quintuple `(i, dm, dp, pj, ups)` against the invariants
`(jacoInDeg i, jacoOutDeg i, primeJaconian i, Digraph.mcPhersonNum (jacoGraph i))`
of `J_i(1)`. -/
def jacoTable1RowProp (i dm dp pj ups : ℕ) : Prop :=
  jacoInDeg i = dm ∧ jacoOutDeg i = dp ∧ primeJaconian i = pj ∧
    Digraph.mcPhersonNum (jacoGraph i) = ups

/-- Definitional unfolding of `McPherson.jacoTable1RowProp`. -/
lemma jacoTable1RowProp_def (i dm dp pj ups : ℕ) :
    jacoTable1RowProp i dm dp pj ups =
      (jacoInDeg i = dm ∧ jacoOutDeg i = dp ∧ primeJaconian i = pj ∧
        Digraph.mcPhersonNum (jacoGraph i) = ups) := rfl

/-- Equivalence unfolding `McPherson.jacoTable1RowProp`. -/
theorem jacoTable1RowProp_iff (i dm dp pj ups : ℕ) :
    jacoTable1RowProp i dm dp pj ups ↔
      jacoInDeg i = dm ∧ jacoOutDeg i = dp ∧ primeJaconian i = pj ∧
        Digraph.mcPhersonNum (jacoGraph i) = ups := .rfl

private theorem jacoTable1RowProp_of_vals {i dm dp pj ups : ℕ} (hi1 : 1 ≤ i)
    (h1 : jacoInDeg i = dm) (h2 : jacoOutDeg i = dp) (h3 : primeJaconian i = pj)
    (h4 : dp - 1 = ups) : jacoTable1RowProp i dm dp pj ups := by
  refine ⟨h1, h2, h3, ?_⟩
  rw [jacoGraph_mcPhersonNum_eq_jacoOutDeg_sub_one hi1, h2, h4]

private theorem primeJaconian_eq_of_bounds {n j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hjn : j < n)
    (hle : jacoBound j ≤ n) (hgt : j + 1 < n → n < jacoBound (j + 1)) :
    primeJaconian n = j := by
  obtain ⟨_, _, _, hmax⟩ := primeJaconian_spec hn
  have hj_le : j ≤ primeJaconian n := hmax j hj1 hjn hle
  have hp_le : primeJaconian n ≤ j := by
    by_contra! hp_gt
    have hbd1 : jacoBound (j + 1) ≤ jacoBound (primeJaconian n) := jacoBound_mono (by omega)
    have := hgt (by omega : j + 1 < n); omega
  omega

/-- Verification of the invariants `(d^-(v_i), d^+(v_i), primeJaconian i, Υ(J_i(1)))` for all
`3 ≤ i ≤ 15` (Table 1). -/
theorem jacoTable1_all :
    jacoTable1RowProp 3 1 2 2 1 ∧ jacoTable1RowProp 4 1 3 2 2 ∧
    jacoTable1RowProp 5 2 3 3 2 ∧ jacoTable1RowProp 6 2 4 3 3 ∧
    jacoTable1RowProp 7 3 4 4 3 ∧ jacoTable1RowProp 8 3 5 5 4 ∧
    jacoTable1RowProp 9 3 6 5 5 ∧ jacoTable1RowProp 10 4 6 6 5 ∧
    jacoTable1RowProp 11 4 7 7 6 ∧ jacoTable1RowProp 12 4 8 7 7 ∧
    jacoTable1RowProp 13 5 8 8 7 ∧ jacoTable1RowProp 14 5 9 8 8 ∧
    jacoTable1RowProp 15 6 9 9 8 := by
  have hd2 : jacoInDeg 2 = 1 := jacoInDeg_eval (by omega) rfl
  have hd3 : jacoInDeg 3 = 1 := jacoInDeg_eval (by omega) rfl
  have hd4 : jacoInDeg 4 = 1 := jacoInDeg_eval (by omega) rfl
  have hd5 : jacoInDeg 5 = 2 := jacoInDeg_eval (by omega) rfl
  have hd6 : jacoInDeg 6 = 2 := jacoInDeg_eval (by omega) rfl
  have hd7 : jacoInDeg 7 = 3 := jacoInDeg_eval (by omega) rfl
  have hd8 : jacoInDeg 8 = 3 := jacoInDeg_eval (by omega) rfl
  have hd9 : jacoInDeg 9 = 3 := jacoInDeg_eval (by omega) rfl
  have hd10 : jacoInDeg 10 = 4 := jacoInDeg_eval (by omega) rfl
  have hd11 : jacoInDeg 11 = 4 := jacoInDeg_eval (by omega) rfl
  have hd12 : jacoInDeg 12 = 4 := jacoInDeg_eval (by omega) rfl
  have hd13 : jacoInDeg 13 = 5 := jacoInDeg_eval (by omega) rfl
  have hd14 : jacoInDeg 14 = 5 := jacoInDeg_eval (by omega) rfl
  have hd15 : jacoInDeg 15 = 6 := jacoInDeg_eval (by omega) rfl
  have hb2 : jacoBound 2 = 3 := by simp [jacoBound_def, hd2]
  have hb3 : jacoBound 3 = 5 := by simp [jacoBound_def, hd3]
  have hb4 : jacoBound 4 = 7 := by simp [jacoBound_def, hd4]
  have hb5 : jacoBound 5 = 8 := by simp [jacoBound_def, hd5]
  have hb6 : jacoBound 6 = 10 := by simp [jacoBound_def, hd6]
  have hb7 : jacoBound 7 = 11 := by simp [jacoBound_def, hd7]
  have hb8 : jacoBound 8 = 13 := by simp [jacoBound_def, hd8]
  have hb9 : jacoBound 9 = 15 := by simp [jacoBound_def, hd9]
  have hb10 : jacoBound 10 = 16 := by simp [jacoBound_def, hd10]
  have mkRow (i dm dp pj ups : ℕ) (hi2 : 2 ≤ i) (hj1 : 1 ≤ pj) (hjn : pj < i)
      (h1 : jacoInDeg i = dm) (h2 : jacoOutDeg i = dp) (hle : jacoBound pj ≤ i)
      (hgt : pj + 1 < i → i < jacoBound (pj + 1)) (h4 : dp - 1 = ups) :
      jacoTable1RowProp i dm dp pj ups :=
    jacoTable1RowProp_of_vals (by omega) h1 h2
      (primeJaconian_eq_of_bounds hi2 hj1 hjn hle hgt) h4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mkRow 3 1 2 2 1 (by omega) (by omega) (by omega) hd3 (by simp [jacoOutDeg_def, hd3])
      (by rw [hb2]) (fun h ↦ by omega) rfl
  · exact mkRow 4 1 3 2 2 (by omega) (by omega) (by omega) hd4 (by simp [jacoOutDeg_def, hd4])
      (by rw [hb2]; omega) (fun _ ↦ by rw [hb3]; omega) rfl
  · exact mkRow 5 2 3 3 2 (by omega) (by omega) (by omega) hd5 (by simp [jacoOutDeg_def, hd5])
      (by rw [hb3]) (fun _ ↦ by rw [hb4]; omega) rfl
  · exact mkRow 6 2 4 3 3 (by omega) (by omega) (by omega) hd6 (by simp [jacoOutDeg_def, hd6])
      (by rw [hb3]; omega) (fun _ ↦ by rw [hb4]; omega) rfl
  · exact mkRow 7 3 4 4 3 (by omega) (by omega) (by omega) hd7 (by simp [jacoOutDeg_def, hd7])
      (by rw [hb4]) (fun _ ↦ by rw [hb5]; omega) rfl
  · exact mkRow 8 3 5 5 4 (by omega) (by omega) (by omega) hd8 (by simp [jacoOutDeg_def, hd8])
      (by rw [hb5]) (fun _ ↦ by rw [hb6]; omega) rfl
  · exact mkRow 9 3 6 5 5 (by omega) (by omega) (by omega) hd9 (by simp [jacoOutDeg_def, hd9])
      (by rw [hb5]; omega) (fun _ ↦ by rw [hb6]; omega) rfl
  · exact mkRow 10 4 6 6 5 (by omega) (by omega) (by omega) hd10 (by simp [jacoOutDeg_def, hd10])
      (by rw [hb6]) (fun _ ↦ by rw [hb7]; omega) rfl
  · exact mkRow 11 4 7 7 6 (by omega) (by omega) (by omega) hd11 (by simp [jacoOutDeg_def, hd11])
      (by rw [hb7]) (fun _ ↦ by rw [hb8]; omega) rfl
  · exact mkRow 12 4 8 7 7 (by omega) (by omega) (by omega) hd12 (by simp [jacoOutDeg_def, hd12])
      (by rw [hb7]; omega) (fun _ ↦ by rw [hb8]; omega) rfl
  · exact mkRow 13 5 8 8 7 (by omega) (by omega) (by omega) hd13 (by simp [jacoOutDeg_def, hd13])
      (by rw [hb8]) (fun _ ↦ by rw [hb9]; omega) rfl
  · exact mkRow 14 5 9 8 8 (by omega) (by omega) (by omega) hd14 (by simp [jacoOutDeg_def, hd14])
      (by rw [hb8]; omega) (fun _ ↦ by rw [hb9]; omega) rfl
  · exact mkRow 15 6 9 9 8 (by omega) (by omega) (by omega) hd15 (by simp [jacoOutDeg_def, hd15])
      (by rw [hb9]) (fun _ ↦ by rw [hb10]; omega) rfl

/-- Membership-based Jaco invariant verification covering `3 ≤ i ≤ 15` (Table 1). -/
theorem jacoTable1_row (i dm dp pj ups : ℕ)
    (h : (i, dm, dp, pj, ups) ∈
      [(3, 1, 2, 2, 1), (4, 1, 3, 2, 2), (5, 2, 3, 3, 2), (6, 2, 4, 3, 3),
       (7, 3, 4, 4, 3), (8, 3, 5, 5, 4), (9, 3, 6, 5, 5), (10, 4, 6, 6, 5),
       (11, 4, 7, 7, 6), (12, 4, 8, 7, 7), (13, 5, 8, 8, 7), (14, 5, 9, 8, 8),
       (15, 6, 9, 9, 8)]) :
    jacoTable1RowProp i dm dp pj ups := by
  obtain ⟨r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩ := jacoTable1_all
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> assumption

end Table1

section ConjectureProof

/-- For `n ≥ 3`, `2 ≤ jacoOutDeg n`. -/
theorem two_le_jacoOutDeg {n : ℕ} (hn : 3 ≤ n) : 2 ≤ jacoOutDeg n := by
  have hd3 : jacoInDeg 3 = 1 := jacoInDeg_eval (by omega) rfl
  have h3 : jacoOutDeg 3 = 2 := by simp [jacoOutDeg_def, hd3]
  exact h3 ▸ jacoOutDeg_mono hn

/-- For every `n ≥ 3`, the out-degree `d^+(v_n) = jacoOutDeg n` is unique (non-repetitive across
all `m ≥ 1`) iff `Υ(J_n(1))` is unique (non-repetitive across all `m ≥ 1`). -/
theorem jacoOutDeg_unique_iff_mcPhersonNum_unique {n : ℕ} (hn : 3 ≤ n) :
    (∀ m : ℕ, 1 ≤ m → jacoOutDeg m = jacoOutDeg n → m = n) ↔
      (∀ m : ℕ, 1 ≤ m →
        Digraph.mcPhersonNum (jacoGraph m) = Digraph.mcPhersonNum (jacoGraph n) → m = n) := by
  have h2_n : 2 ≤ jacoOutDeg n := two_le_jacoOutDeg hn
  have hm_ge3 : ∀ m : ℕ, 1 ≤ m →
      Digraph.mcPhersonNum (jacoGraph m) = Digraph.mcPhersonNum (jacoGraph n) → 3 ≤ m := by
    intro m hm h_eq
    by_contra! hm_lt
    rw [jacoGraph_mcPhersonNum_le_two (by omega : m ≤ 2),
      jacoGraph_mcPhersonNum_eq_jacoOutDeg_sub_one (by omega : 1 ≤ n)] at h_eq
    omega
  constructor
  · intro h_uniq m hm h_eq
    have hm3 := hm_ge3 m hm h_eq
    rw [jacoGraph_mcPhersonNum_eq_jacoOutDeg_sub_one (by omega : 1 ≤ m),
      jacoGraph_mcPhersonNum_eq_jacoOutDeg_sub_one (by omega : 1 ≤ n)] at h_eq
    have h2_m := two_le_jacoOutDeg hm3
    exact h_uniq m hm (by omega)
  · intro h_uniq m hm h_eq
    have hm3 : 3 ≤ m := by
      by_contra! hm_lt
      interval_cases m
      · have h1 := jacoOutDeg_one; omega
      · have hd2 : jacoInDeg 2 = 1 := jacoInDeg_eval (by omega) rfl
        have h2 : jacoOutDeg 2 = 1 := by simp [jacoOutDeg_def, hd2]
        omega
    refine h_uniq m hm ?_
    rw [jacoGraph_mcPhersonNum_eq_jacoOutDeg_sub_one (by omega : 1 ≤ m),
      jacoGraph_mcPhersonNum_eq_jacoOutDeg_sub_one (by omega : 1 ≤ n), h_eq]

/-- For every `n ≥ 3`, out-degree uniqueness across `m ≥ 3` holds iff McPherson-number
uniqueness of `J_n(1)` holds across `m ≥ 3`. -/
theorem jacoOutDeg_unique_ge_three_iff_mcPhersonNum_unique {n : ℕ} (hn : 3 ≤ n) :
    (∀ m : ℕ, 3 ≤ m → jacoOutDeg m = jacoOutDeg n → m = n) ↔
      (∀ m : ℕ, 3 ≤ m →
        Digraph.mcPhersonNum (jacoGraph m) = Digraph.mcPhersonNum (jacoGraph n) → m = n) := by
  constructor
  · intro h m hm h_eq
    rw [jacoGraph_mcPhersonNum_eq_jacoOutDeg_sub_one (by omega : 1 ≤ m),
      jacoGraph_mcPhersonNum_eq_jacoOutDeg_sub_one (by omega : 1 ≤ n)] at h_eq
    have h2m := two_le_jacoOutDeg hm
    have h2n := two_le_jacoOutDeg hn
    exact h m hm (by omega)
  · intro h m hm h_eq
    refine h m hm ?_
    rw [jacoGraph_mcPhersonNum_eq_jacoOutDeg_sub_one (by omega : 1 ≤ m),
      jacoGraph_mcPhersonNum_eq_jacoOutDeg_sub_one (by omega : 1 ≤ n), h_eq]

/-- For every `n ≥ 3` in `ℕ+`, uniqueness of the out-degree `(jacoInf.outNeighborSet n).ncard`
in `J_∞(1)` holds iff uniqueness of the McPherson number `Digraph.mcPhersonNum (jacoGraph n.1)`
holds across all `m : ℕ+`. -/
theorem jacoInf_outDegree_unique_iff_mcPhersonNum_unique {n : ℕ+} (hn : 3 ≤ n.1) :
    (∀ m : ℕ+, (jacoInf.outNeighborSet m).ncard = (jacoInf.outNeighborSet n).ncard → m = n) ↔
      (∀ m : ℕ+,
        Digraph.mcPhersonNum (jacoGraph m.1) = Digraph.mcPhersonNum (jacoGraph n.1) → m = n) := by
  simp_rw [jacoInf_outDegree]
  have hiff := jacoOutDeg_unique_iff_mcPhersonNum_unique hn
  constructor
  · intro h
    have h1 : ∀ m : ℕ, 1 ≤ m → jacoOutDeg m = jacoOutDeg n.1 → m = n.1 :=
      fun m hm heq ↦ congrArg PNat.val (h ⟨m, hm⟩ heq)
    intro m heq
    exact Subtype.ext (hiff.mp h1 m.1 m.2 heq)
  · intro h
    have h1 : ∀ m : ℕ, 1 ≤ m →
        Digraph.mcPhersonNum (jacoGraph m) = Digraph.mcPhersonNum (jacoGraph n.1) → m = n.1 :=
      fun m hm heq ↦ congrArg PNat.val (h ⟨m, hm⟩ heq)
    intro m heq
    exact Subtype.ext (hiff.mpr h1 m.1 m.2 heq)

end ConjectureProof

end McPherson

end Papers.arxiv_1410_8637
