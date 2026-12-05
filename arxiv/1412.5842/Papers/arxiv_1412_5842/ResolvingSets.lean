module

public import Papers.arxiv_1412_5842.DominationBounds

/-!
# Directed Resolving Sets and Metric Dimension on Directed De Bruijn Graphs

This module formalizes Section 4.2 (`\label{Resolving}`, lines 524–580) of Debra Boutin, Victoria
Horan Goliber, and Mikko Pelto, *Identifying Codes on Directed De Bruijn Graphs*,
`arXiv:1412.5842v3`, directly on `deBruijnDigraph`:

1. **Figure 3**:
   - `{001, 010, 101, 110}` is a minimum directed resolving set of size `4` in
     `deBruijnDigraph (Fin 2) 3` (`isDirectedResolvingSet_fig3FinTwoThree`).
2. **Directed metric dimension (Theorem 4.6)**:
   - For every finite alphabet `α` and `1 ≤ n`,
     `(deBruijnDigraph α n).directedMetricDim = Fintype.card α ^ (n - 1) * (Fintype.card α - 1)`
     (`directedMetricDim_deBruijnDigraph`), realized by `{x | x[n - 1] ≠ a₀}` (`a₀ : α`).
3. **Counterexample to unrestricted Corollary 4.7 (`2t ≤ n`)**:
   - At `(d, t, n) = (2, 1, 2)`, `(deBruijnDigraph (Fin 2) 2).identCodeNum 1 = 3 ≠ 2 =
     (deBruijnDigraph (Fin 2) 2).directedMetricDim`
     (`identCodeNum_ne_directedMetricDim_fin_two_two`). The sharp repaired Corollary 4.7 for all
     `(d, t, n) ≠ (2, 1, 2)` (`1 ≤ t`, `2 * t ≤ n`, `2 ≤ d`) is proved in
     `IdentifiabilityClassification.lean`.

## Main declarations

- `fig3ResSetFinTwoThree`, `isDirectedResolvingSet_fig3FinTwoThree`
- `deBruijnResolvingSet`, `mem_deBruijnResolvingSet_iff`, `card_deBruijnResolvingSet`,
  `isDirectedResolvingSet_deBruijnResolvingSet`, `directedMetricDim_deBruijnDigraph`
- `identCodeNum_ne_directedMetricDim_fin_two_two`

## Source correspondence

- `DirIDCodes_VHG_20170612.tex`:
  - Figure 3 (`\label{exResSet}`, lines 532–569): `fig3ResSetFinTwoThree`,
    `isDirectedResolvingSet_fig3FinTwoThree`.
  - Theorem 4.6 (`\label{thm:dirmetdim}`, lines 573–575): `deBruijnResolvingSet`,
    `isDirectedResolvingSet_deBruijnResolvingSet`, `directedMetricDim_deBruijnDigraph`.
  - Corollary 4.7 counterexample at `(d, t, n) = (2, 1, 2)` (line 579):
    `identCodeNum_ne_directedMetricDim_fin_two_two`.

## Formalization notes

- Corollary 4.7 (line 579) states that the directed metric dimension of `B(d, n)` equals the
  minimum size of a `t`-identifying code whenever `2t ≤ n` (assuming implicitly `t ≥ 1`, `d ≥ 2`).
  At `(d, t, n) = (2, 1, 2)`, `2t = 2 ≤ n` holds, yet `directedMetricDim = 2` while every
  `1`-identifying code of `B(2, 2)` has size at least `3` (`identCodeNum 1 = 3`, because no
  2-subset of `B(2, 2)` has `2^2 = 4` distinct nonempty `1`-identifying subsets; witnessed by
  `identCodeNum_ne_directedMetricDim_fin_two_two`). Also note a minor typo in the last sentence of
  the proof of Theorem 4.6 (line 575): the resolving set complementary to `{w ⊕ 0}` of size
  `d^{n-1}(d - 1)` is `{w ⊕ a | a ≠ 0}`, not `{w ⊕ 0}` (which has size `d^{n-1}` when `d ≥ 3`).
  See `Papers/arxiv_1412_5842/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_1412_5842

open Finset Function Set

section ResolvingSets

/-- Figure 3 directed resolving set `{001, 010, 101, 110}` in
`deBruijnDigraph (Fin 2) 3`. -/
def fig3ResSetFinTwoThree : Finset (DeBruijnVertex (Fin 2) 3) :=
  {DeBruijnVertex.mk [0, 0, 1] rfl,
   DeBruijnVertex.mk [0, 1, 0] rfl,
   DeBruijnVertex.mk [1, 0, 1] rfl,
   DeBruijnVertex.mk [1, 1, 0] rfl}

private def minDistThree (s u : DeBruijnVertex (Fin 2) 3) : ℕ :=
  if s.val = u.val then 0
  else if s.val.drop 1 = u.val.take 2 then 1
  else if s.val.drop 2 = u.val.take 1 then 2
  else 3

private lemma edist_deBruijn_fin_two_three_eq_minDistThree (s u : DeBruijnVertex (Fin 2) 3) :
    (deBruijnDigraph (Fin 2) 3).edist s u = (minDistThree s u : ℕ∞) := by
  have hsc := isStronglyConnected_deBruijnDigraph (α := Fin 2) 3
  rw [← hsc.natCast_dist_eq_edist s u]
  congr 1
  have hle_le (k : ℕ) (hk : k ≤ 3) :
      (deBruijnDigraph (Fin 2) 3).dist s u ≤ k ↔
        ∃ t ≤ k, s.val.drop t = u.val.take (3 - t) := by
    rw [← Nat.cast_le (α := ℕ∞), hsc.natCast_dist_eq_edist, ← Digraph.mem_inBall_iff,
      mem_inBall_deBruijn_iff hk]
  have hle3 : (deBruijnDigraph (Fin 2) 3).dist s u ≤ 3 := by
    rw [← Nat.cast_le (α := ℕ∞), hsc.natCast_dist_eq_edist]
    exact deBruijn_edist_le_dim 3 s u
  by_cases h0 : s.val = u.val
  · have hsu : s = u := DeBruijnVertex.ext h0
    subst hsu
    simp [minDistThree]
  · have hpos : 1 ≤ (deBruijnDigraph (Fin 2) 3).dist s u :=
      hsc.dist_pos_of_ne (fun h ↦ h0 (congrArg DeBruijnVertex.val h))
    have hd0 : ¬ s.val.drop 0 = u.val.take (3 - 0) := by
      simpa [List.take_of_length_le u.length_val.le] using h0
    by_cases h1 : s.val.drop 1 = u.val.take 2
    · have hle1 : (deBruijnDigraph (Fin 2) 3).dist s u ≤ 1 :=
        (hle_le 1 (by decide)).mpr ⟨1, le_rfl, h1⟩
      rw [minDistThree]; split_ifs; omega
    · have hn1 : ¬ (deBruijnDigraph (Fin 2) 3).dist s u ≤ 1 := by
        rw [hle_le 1 (by decide)]
        rintro ⟨t, ht, hdrop⟩
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
        · exact hd0 hdrop
        · exact h1 hdrop
      by_cases h2 : s.val.drop 2 = u.val.take 1
      · have hle2 : (deBruijnDigraph (Fin 2) 3).dist s u ≤ 2 :=
          (hle_le 2 (by decide)).mpr ⟨2, le_rfl, h2⟩
        rw [minDistThree]; split_ifs; omega
      · have hn2 : ¬ (deBruijnDigraph (Fin 2) 3).dist s u ≤ 2 := by
          rw [hle_le 2 (by decide)]
          rintro ⟨t, ht, hdrop⟩
          have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
          rcases ht_cases with rfl | rfl | rfl
          · exact hd0 hdrop
          · exact h1 hdrop
          · exact h2 hdrop
        rw [minDistThree]; split_ifs; omega

/-- **Figure 3**: `{001, 010, 101, 110}` has cardinality `4` and is a
directed resolving set of `deBruijnDigraph (Fin 2) 3`. -/
theorem isDirectedResolvingSet_fig3FinTwoThree :
    fig3ResSetFinTwoThree.card = 4 ∧
      (deBruijnDigraph (Fin 2) 3).IsDirectedResolvingSet
        (fig3ResSetFinTwoThree : Set (DeBruijnVertex (Fin 2) 3)) := by
  refine ⟨by decide, fun u v huv ↦ ?_⟩
  have hsep : ∀ u v : DeBruijnVertex (Fin 2) 3, u ≠ v →
      ∃ s ∈ fig3ResSetFinTwoThree, minDistThree s u ≠ minDistThree s v := by decide
  obtain ⟨s, hs, hne⟩ := hsep u v huv
  refine ⟨s, Finset.mem_coe.mpr hs, ?_⟩
  rw [edist_deBruijn_fin_two_three_eq_minDistThree, edist_deBruijn_fin_two_three_eq_minDistThree]
  exact Nat.cast_injective.ne hne

/-- The canonical minimum directed resolving set `{x | x[n - 1] ≠ a₀}` in `deBruijnDigraph α n`
(`1 ≤ n`, `a₀ : α`) from Theorem 4.6. -/
def deBruijnResolvingSet (α : Type*) [Fintype α] [DecidableEq α] (n : ℕ) (a₀ : α) :
    Finset (DeBruijnVertex α n) :=
  if hn : 1 ≤ n then
    Finset.univ.filter fun x : DeBruijnVertex α n ↦
      x.val[n - 1]'(by rw [x.length_val]; omega) ≠ a₀
  else ∅

@[simp]
theorem mem_deBruijnResolvingSet_iff {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (hn : 1 ≤ n) (a₀ : α) {x : DeBruijnVertex α n} :
    x ∈ deBruijnResolvingSet α n a₀ ↔
      x.val[n - 1]'(by rw [x.length_val]; omega) ≠ a₀ := by
  simp [deBruijnResolvingSet, hn]

/-- The canonical directed resolving set `deBruijnResolvingSet α n a₀` (`1 ≤ n`) has cardinality
`Fintype.card α ^ (n - 1) * (Fintype.card α - 1)`. -/
theorem card_deBruijnResolvingSet {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (hn : 1 ≤ n) (a₀ : α) :
    (deBruijnResolvingSet α n a₀).card = Fintype.card α ^ (n - 1) * (Fintype.card α - 1) := by
  let dom : Finset (DeBruijnVertex α (n - 1) × α) :=
    Finset.univ ×ˢ (Finset.univ.erase a₀)
  have hdom_card : dom.card = Fintype.card α ^ (n - 1) * (Fintype.card α - 1) := by
    simp [dom, DeBruijnVertex.card, Finset.card_erase_of_mem (Finset.mem_univ a₀)]
  rw [← hdom_card]
  refine (Finset.card_bij (fun p _ ↦
      (DeBruijnVertex.mk (p.1.val ++ [p.2])
        (by simp [p.1.length_val]; omega) : DeBruijnVertex α n)) ?_ ?_ ?_).symm
  · intro p hp
    simp only [dom, Finset.mem_product, Finset.mem_univ, Finset.mem_erase, true_and,
      and_true] at hp
    rw [mem_deBruijnResolvingSet_iff hn]
    simp only [DeBruijnVertex.val_mk]
    rw [List.getElem_append_right (by rw [p.1.length_val])]
    simpa [p.1.length_val] using hp
  · intro p₁ _ p₂ _ heq
    have hval := congrArg DeBruijnVertex.val heq
    simp only [DeBruijnVertex.val_mk] at hval
    obtain ⟨hw, htail⟩ := List.append_inj hval (p₁.1.length_val.trans p₂.1.length_val.symm)
    simp only [List.singleton_inj] at htail
    exact Prod.ext (DeBruijnVertex.ext hw) htail
  · intro x hx
    rw [mem_deBruijnResolvingSet_iff hn] at hx
    let w : DeBruijnVertex α (n - 1) :=
      DeBruijnVertex.mk (x.val.take (n - 1)) (by simp [x.length_val])
    let b := x.val[n - 1]'(by rw [x.length_val]; omega)
    refine ⟨(w, b), by simp [dom, b, hx], ?_⟩
    apply DeBruijnVertex.ext
    simp only [DeBruijnVertex.val_mk, w]
    have hdrop : x.val.drop (n - 1) = [b] := by
      rw [List.drop_eq_getElem_cons (by rw [x.length_val]; omega),
        List.drop_eq_nil_of_le (by rw [x.length_val]; omega)]
    rw [← hdrop, List.take_append_drop]

private lemma resolving_witness_of_ne {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (hn : 1 ≤ n) (hd : 2 ≤ Fintype.card α) (a₀ : α)
    {x y : DeBruijnVertex α n} {k : ℕ} (hk : k < n)
    (hxk_ne_y : x.val[k]'(by rw [x.length_val]; exact hk) ≠
      y.val[k]'(by rw [y.length_val]; exact hk))
    (hxk_ne_a₀ : x.val[k]'(by rw [x.length_val]; exact hk) ≠ a₀) :
    ∃ s ∈ deBruijnResolvingSet α n a₀,
      (deBruijnDigraph α n).edist s x ≠ (deBruijnDigraph α n).edist s y := by
  have hc_nonempty : (Finset.univ.erase (y.val[0]'(by rw [y.length_val]; omega))).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  obtain ⟨c, hc⟩ := hc_nonempty
  have hc_ne : c ≠ y.val[0]'(by rw [y.length_val]; omega) := (Finset.mem_erase.mp hc).1
  let s : DeBruijnVertex α n :=
    DeBruijnVertex.mk (List.replicate (n - 1 - k) c ++ x.val.take (k + 1))
      (by simp [x.length_val]; omega)
  have hget_last : s.val[n - 1]'(by rw [s.length_val]; omega) =
      x.val[k]'(by rw [x.length_val]; exact hk) := by
    have hlen_rep : (List.replicate (n - 1 - k) c).length ≤ n - 1 := by
      rw [List.length_replicate]; omega
    simp only [s, DeBruijnVertex.val_mk]
    rw [List.getElem_append_right hlen_rep]
    simp only [List.length_replicate, show n - 1 - (n - 1 - k) = k by omega, List.getElem_take]
  have hs_mem : s ∈ deBruijnResolvingSet α n a₀ := by
    rw [mem_deBruijnResolvingSet_iff hn, hget_last]; exact hxk_ne_a₀
  have hs_drop : s.val.drop (n - 1 - k) = x.val.take (n - (n - 1 - k)) := by
    simp only [s, DeBruijnVertex.val_mk, List.drop_left' List.length_replicate,
      show n - (n - 1 - k) = k + 1 by omega]
  obtain ⟨p, hp⟩ := (deBruijn_exists_walk_length_iff (by omega : n - 1 - k ≤ n) s x).mpr hs_drop
  have hx_dist : (deBruijnDigraph α n).edist s x ≤ (n - 1 - k : ℕ) :=
    (Digraph.edist_le_length p).trans (Nat.cast_le.mpr hp.le)
  have hy_dist : ((n - 1 - k : ℕ) : ℕ∞) < (deBruijnDigraph α n).edist s y := by
    by_contra hle; push Not at hle
    obtain ⟨q, hq⟩ := Digraph.edist_le_iff_exists_arrowWalk.mp hle
    have hdrop_y := (deBruijn_exists_walk_length_iff (by omega : q.length ≤ n) s y).mp ⟨q, rfl⟩
    rcases lt_or_eq_of_le hq with hm_lt | hm_eq
    · have hopt := congrArg (fun l : List α ↦ l[0]?) hdrop_y
      simp only [List.getElem?_eq_getElem (by rw [List.length_drop, s.length_val]; omega :
          0 < (s.val.drop q.length).length),
        List.getElem?_eq_getElem (by rw [List.length_take, y.length_val]; omega :
          0 < (y.val.take (n - q.length)).length),
        List.getElem_drop, add_zero, List.getElem_take, Option.some.injEq] at hopt
      have hlhs : s.val[q.length]'(by rw [s.length_val]; omega) = c := by
        have hq_rep : q.length < (List.replicate (n - 1 - k) c).length := by
          rw [List.length_replicate]; exact hm_lt
        simp only [s, DeBruijnVertex.val_mk]
        rw [List.getElem_append_left hq_rep, List.getElem_replicate]
      exact hc_ne (hlhs.symm.trans hopt)
    · have htake_eq : x.val.take (k + 1) = y.val.take (k + 1) := by
        have hs_drop' : s.val.drop q.length = x.val.take (k + 1) := by
          rw [hm_eq]; simp only [s, DeBruijnVertex.val_mk, List.drop_left' List.length_replicate]
        rw [← hs_drop', hdrop_y, show n - q.length = k + 1 by omega]
      have hopt := congrArg (fun l : List α ↦ l[k]?) htake_eq
      simp only [List.getElem?_eq_getElem (by rw [List.length_take, x.length_val]; omega :
          k < (x.val.take (k + 1)).length),
        List.getElem?_eq_getElem (by rw [List.length_take, y.length_val]; omega :
          k < (y.val.take (k + 1)).length),
        List.getElem_take, Option.some.injEq] at hopt
      exact hxk_ne_y hopt
  exact ⟨s, hs_mem, ne_of_lt (hx_dist.trans_lt hy_dist)⟩

/-- **Theorem 4.6 (`\label{thm:dirmetdim}`, resolving set)**: for every finite alphabet `α`,
dimension `1 ≤ n`, and `a₀ : α`, `deBruijnResolvingSet α n a₀ = {x | x[n - 1] ≠ a₀}` is a directed
resolving set of `deBruijnDigraph α n`. -/
theorem isDirectedResolvingSet_deBruijnResolvingSet {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (hn : 1 ≤ n) (a₀ : α) :
    (deBruijnDigraph α n).IsDirectedResolvingSet
      (deBruijnResolvingSet α n a₀ : Set (DeBruijnVertex α n)) := by
  intro u v huv
  by_cases hd : Fintype.card α ≤ 1
  · have hsub : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp hd
    exact False.elim (huv (DeBruijnVertex.ext (List.ext_getElem
      (u.length_val.trans v.length_val.symm) fun _ _ _ ↦ Subsingleton.elim _ _)))
  · have hd2 : 2 ≤ Fintype.card α := by omega
    let P (i : ℕ) : Prop :=
      ∃ hi : i < n, u.val[i]'(by rw [u.length_val]; exact hi) ≠
        v.val[i]'(by rw [v.length_val]; exact hi)
    have hexP : ∃ i, P i := by
      by_contra hnone; dsimp only [P] at hnone; push Not at hnone
      apply huv; apply DeBruijnVertex.ext
      refine List.ext_getElem (u.length_val.trans v.length_val.symm) fun i hi _ ↦ ?_
      rw [u.length_val] at hi; exact hnone i hi
    let k := Nat.find hexP
    obtain ⟨hk_lt, hk_ne⟩ := Nat.find_spec hexP
    by_cases huk : u.val[k]'(by rw [u.length_val]; exact hk_lt) = a₀
    · have hvk_ne : v.val[k]'(by rw [v.length_val]; exact hk_lt) ≠ a₀ := fun hvk ↦
        hk_ne (huk.trans hvk.symm)
      obtain ⟨s, hs, hne⟩ := resolving_witness_of_ne hn hd2 a₀ hk_lt (Ne.symm hk_ne) hvk_ne
      exact ⟨s, Finset.mem_coe.mpr hs, Ne.symm hne⟩
    · obtain ⟨s, hs, hne⟩ := resolving_witness_of_ne hn hd2 a₀ hk_lt hk_ne huk
      exact ⟨s, Finset.mem_coe.mpr hs, hne⟩

/-- **Theorem 4.6 (`\label{thm:dirmetdim}`, exact directed metric dimension)**: for every finite
alphabet `α` and dimension `1 ≤ n`,
`(deBruijnDigraph α n).directedMetricDim = Fintype.card α ^ (n - 1) * (Fintype.card α - 1)`. -/
theorem directedMetricDim_deBruijnDigraph {α : Type*} [Fintype α] {n : ℕ} (hn : 1 ≤ n) :
    (deBruijnDigraph α n).directedMetricDim = Fintype.card α ^ (n - 1) * (Fintype.card α - 1) := by
  classical
  refine le_antisymm ?_ ?_
  · rcases isEmpty_or_nonempty α with hE | hne
    · have h0 : Fintype.card α = 0 := Fintype.card_eq_zero
      rw [h0, zero_tsub, mul_zero]
      have hV_empty : IsEmpty (DeBruijnVertex α n) :=
        ⟨fun x ↦ hE.false (x.val[0]'(by rw [x.length_val]; omega))⟩
      refine (Digraph.directedMetricDim_le_of_isDirectedResolvingSet (S := ∅)
        fun u _ _ ↦ hV_empty.elim u).trans_eq Finset.card_empty
    · obtain ⟨a₀⟩ := hne
      have hres := isDirectedResolvingSet_deBruijnResolvingSet (α := α) hn a₀
      have hcard := card_deBruijnResolvingSet (α := α) hn a₀
      exact (Digraph.directedMetricDim_le_of_isDirectedResolvingSet hres).trans_eq hcard
  · refine Digraph.le_directedMetricDim_of_forall_le fun S hS ↦ ?_
    refine deBruijn_card_le_of_prefix_at_most_one_omitted hn fun w a b haS hbS ↦ ?_
    let x : DeBruijnVertex α n := DeBruijnVertex.mk (w.val ++ [a]) (by simp [w.length_val]; omega)
    let y : DeBruijnVertex α n := DeBruijnVertex.mk (w.val ++ [b]) (by simp [w.length_val]; omega)
    have hpref : deBruijnPrefix x = deBruijnPrefix y := by
      apply DeBruijnVertex.ext
      simp only [val_deBruijnPrefix, x, y, DeBruijnVertex.val_mk,
        List.take_left' w.length_val]
    have heq_xy : x = y := by
      rw [Digraph.isDirectedResolvingSet_iff] at hS
      refine hS fun s hs ↦ ?_
      have hs_mem : s ∈ S := Finset.mem_coe.mp hs
      have hsx : s ≠ x := fun h ↦ by rw [h] at hs_mem; exact haS hs_mem
      have hsy : s ≠ y := fun h ↦ by rw [h] at hs_mem; exact hbS hs_mem
      exact deBruijn_edist_eq_of_prefix_eq hpref hsx hsy
    have hval := congrArg DeBruijnVertex.val heq_xy
    simp only [x, y, DeBruijnVertex.val_mk] at hval
    simpa using (List.append_inj hval rfl).2

/-- **Counterexample to Corollary 4.7 (`2 * t ≤ n`)**: at `(d, t, n) = (2, 1, 2)`, `2 * 1 ≤ 2`,
yet `(deBruijnDigraph (Fin 2) 2).identCodeNum 1 = 3 ≠ 2 =
(deBruijnDigraph (Fin 2) 2).directedMetricDim`. -/
theorem identCodeNum_ne_directedMetricDim_fin_two_two :
    (deBruijnDigraph (Fin 2) 2).identCodeNum 1 = 3 ∧
      (deBruijnDigraph (Fin 2) 2).directedMetricDim = 2 ∧
      (deBruijnDigraph (Fin 2) 2).identCodeNum 1 ≠
        (deBruijnDigraph (Fin 2) 2).directedMetricDim := by
  let S₃ : Finset (DeBruijnVertex (Fin 2) 2) :=
    {DeBruijnVertex.mk [0, 0] rfl, DeBruijnVertex.mk [0, 1] rfl,
     DeBruijnVertex.mk [1, 0] rfl}
  have hed1 (a b : DeBruijnVertex (Fin 2) 2) :
      (deBruijnDigraph (Fin 2) 2).edist a b ≤ (1 : ℕ) ↔ a = b ∨ DeBruijnAdj a b := by
    rw [← Digraph.mem_inBall_iff, Digraph.inBall_one, Digraph.mem_closedInNeighborhood_iff,
      deBruijnDigraph_adj]
  have hS₃_code : (deBruijnDigraph (Fin 2) 2).IsIdentifyingCode 1 (S₃ : Set _) := by
    have hdec_dom : ∀ v : DeBruijnVertex (Fin 2) 2, ∃ u ∈ S₃, u = v ∨ DeBruijnAdj u v := by
      decide
    have hdec_sep : ∀ u v : DeBruijnVertex (Fin 2) 2,
        (∀ s ∈ S₃, (s = u ∨ DeBruijnAdj s u) ↔ (s = v ∨ DeBruijnAdj s v)) → u = v := by
      decide
    refine ⟨fun v ↦ ?_, fun u v huv ↦ hdec_sep u v fun s hs ↦ ?_⟩
    · obtain ⟨u, huS, huv⟩ := hdec_dom v
      refine ⟨u, ?_, Finset.mem_coe.mpr huS⟩
      rw [Digraph.inBall_one, Digraph.mem_closedInNeighborhood_iff]; exact huv
    · have hmem := congrArg (s ∈ ·) huv
      simp only [Digraph.mem_identifyingSet_iff, Finset.mem_coe, hed1] at hmem
      exact ⟨fun h ↦ (hmem.mp ⟨h, hs⟩).1, fun h ↦ (hmem.mpr ⟨h, hs⟩).1⟩
  have hid_eq : (deBruijnDigraph (Fin 2) 2).identCodeNum 1 = 3 := by
    refine le_antisymm
      ((Digraph.identCodeNum_le_of_isIdentifyingCode hS₃_code).trans_eq (by decide)) ?_
    refine Digraph.IsIdentifiable.le_identCodeNum_of_forall_le ⟨_, hS₃_code⟩ fun S hS ↦ ?_
    let idFin (v : DeBruijnVertex (Fin 2) 2) : Finset (DeBruijnVertex (Fin 2) 2) :=
      S.filter fun s ↦ s = v ∨ DeBruijnAdj s v
    have hid_mem : ∀ v ∈ (Finset.univ : Finset (DeBruijnVertex (Fin 2) 2)),
        idFin v ∈ S.powerset.erase ∅ := by
      intro v _
      rw [Finset.mem_erase, Finset.mem_powerset]
      refine ⟨?_, Finset.filter_subset _ _⟩
      obtain ⟨s, hsv, hsS⟩ := hS.1 v
      rw [Digraph.inBall_one, Digraph.mem_closedInNeighborhood_iff, deBruijnDigraph_adj] at hsv
      exact Finset.Nonempty.ne_empty ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hsS, hsv⟩⟩
    have hid_inj : Set.InjOn idFin (Finset.univ : Finset (DeBruijnVertex (Fin 2) 2)) := by
      intro u _ v _ heq
      refine hS.2 ?_; ext s
      have hmem := congrArg (s ∈ ·) heq
      simp only [idFin, Finset.mem_filter, Digraph.mem_identifyingSet_iff, Finset.mem_coe,
        hed1] at hmem ⊢
      exact ⟨fun ⟨hsu, hsS⟩ ↦ ⟨(hmem.mp ⟨hsS, hsu⟩).2, hsS⟩,
        fun ⟨hsv, hsS⟩ ↦ ⟨(hmem.mpr ⟨hsS, hsv⟩).2, hsS⟩⟩
    have hcard_le := Finset.card_le_card_of_injOn idFin hid_mem hid_inj
    have hpow_card : (S.powerset.erase ∅).card = 2 ^ S.card - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_powerset.mpr (Finset.empty_subset S)),
        Finset.card_powerset]
    have huniv_card : (Finset.univ : Finset (DeBruijnVertex (Fin 2) 2)).card = 4 := by
      simp [DeBruijnVertex.card]
    rw [huniv_card, hpow_card] at hcard_le
    have hpow_ge : 5 ≤ 2 ^ S.card := by omega
    by_contra hlt
    have hS_le : S.card ≤ 2 := by omega
    have hpow_le : 2 ^ S.card ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hS_le
    omega
  have hmd_eq : (deBruijnDigraph (Fin 2) 2).directedMetricDim = 2 := by
    rw [directedMetricDim_deBruijnDigraph (by decide : 1 ≤ 2)]; decide
  exact ⟨hid_eq, hmd_eq, by omega⟩

end ResolvingSets

end Papers.arxiv_1412_5842
