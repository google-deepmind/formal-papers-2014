module

public import Papers.arxiv_1412_5842.DeBruijnBasics

/-!
# Lower Bound, Non-Existence of `t`-Identifying Codes, and `B(2, 3)` Examples

This module formalizes the universal prefix-fiber lower bound for `t`-identifying codes, the
non-existence theorem for `n ≤ 2t - 2` via `t`-twins, and the concrete `B(2, 3)` examples from
Figure 2 of Debra Boutin, Victoria Horan Goliber, and Mikko Pelto, *Identifying Codes on
Directed De Bruijn Graphs*, `arXiv:1412.5842v3`:

1. **Prefix-fiber counting bound (Theorem 3.5)**:
   - Every subset `S` separating all distinct vertices with the same prefix (`w ⊕ a` vs `w ⊕ b`)
     must contain at least `d - 1` extensions of every prefix `w ∈ α^{n-1}`, giving
     `d ^ (n - 1) * (d - 1) ≤ S.card` for every `t`-identifying code `S` (`1 ≤ n`) and
     `d ^ (n - 1) * (d - 1) ≤ (deBruijnDigraph α n).identCodeNum t` whenever `deBruijnDigraph α n`
     is `t`-identifiable.
2. **Non-existence of `t`-identifying codes when `n ≤ 2t - 2` (Theorem 3.10)**:
   - For any alphabet `α` with `[Nontrivial α]`, `1 ≤ n`, and `n + 2 ≤ 2 * t`, `deBruijnDigraph α n`
     has distinct `t`-twins sharing the same closed `t`-in-ball and therefore admits no
     `t`-identifying code (`not_isIdentifiable_deBruijnDigraph_of_le_two_mul_sub_two`).
3. **Figure 2 in `B(2, 3)`**:
   - `{001, 011, 100, 110}` is an optimal `1`-identifying code of size `4 = 2^2 * (2 - 1)` in
     `deBruijnDigraph (Fin 2) 3`.
   - Every `2`-identifying code of `deBruijnDigraph (Fin 2) 3` omits at most one of `{000, 111}`,
     giving `(deBruijnDigraph (Fin 2) 3).identCodeNum 2 = 7`.
   - `deBruijnDigraph (Fin 2) 3` has no `t`-identifying code for `t ≥ 3`.

## Main declarations

- `deBruijn_card_le_of_prefix_at_most_one_omitted`
- `deBruijn_card_isIdentifyingCode_ge`, `deBruijn_le_identCodeNum`
- `exists_deBruijn_inBall_eq_of_le_two_mul_sub_two`,
  `not_isIdentifiable_deBruijnDigraph_of_le_two_mul_sub_two`
- `fig2CodeFinTwoThree`, `isIdentifyingCode_fig2CodeFinTwoThree`,
  `identCodeNum_one_deBruijn_fin_two_three`, `identCodeNum_two_deBruijn_fin_two_three`,
  `not_isIdentifiable_deBruijn_fin_two_three_of_ge_three`

## Source correspondence

- `DirIDCodes_VHG_20170612.tex`:
  - Figure 2 (`\label{exIdCode}`, lines 206–243, 255): `fig2CodeFinTwoThree`,
    `isIdentifyingCode_fig2CodeFinTwoThree`, `identCodeNum_one_deBruijn_fin_two_three`,
    `identCodeNum_two_deBruijn_fin_two_three`,
    `not_isIdentifiable_deBruijn_fin_two_three_of_ge_three`.
  - Theorem 3.5 (`\label{DirIC}`, lines 249–253): `deBruijn_card_isIdentifyingCode_ge`,
    `deBruijn_le_identCodeNum`.
  - Theorem 3.10 (`\label{MPT12}`, lines 413–418):
    `exists_deBruijn_inBall_eq_of_le_two_mul_sub_two`,
    `not_isIdentifiable_deBruijnDigraph_of_le_two_mul_sub_two`.
-/

@[expose] public section

namespace Papers.arxiv_1412_5842

open Finset Function Set

section PrefixFiberLowerBound

variable {α : Type*} [Fintype α]

/-- **Prefix-fiber counting lemma**: if `1 ≤ n` and `S : Finset (DeBruijnVertex α n)` omits at
most one right-extension `deBruijnSnoc w a` for every prefix `w : DeBruijnVertex α (n - 1)`, then
`Fintype.card α ^ (n - 1) * (Fintype.card α - 1) ≤ S.card`. -/
theorem deBruijn_card_le_of_prefix_at_most_one_omitted {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (DeBruijnVertex α n)}
    (hpref : ∀ (w : DeBruijnVertex α (n - 1)) (a b : α),
      DeBruijnVertex.mk (w.val ++ [a]) (by simp [w.length_val]; omega) ∉ S →
      DeBruijnVertex.mk (w.val ++ [b]) (by simp [w.length_val]; omega) ∉ S → a = b) :
    Fintype.card α ^ (n - 1) * (Fintype.card α - 1) ≤ S.card := by
  classical
  let extV (w : DeBruijnVertex α (n - 1)) (a : α) : DeBruijnVertex α n :=
    DeBruijnVertex.mk (w.val ++ [a]) (by simp [w.length_val]; omega)
  have hext_inj (w : DeBruijnVertex α (n - 1)) : Function.Injective (extV w) := by
    intro a b hab
    have hval := congrArg DeBruijnVertex.val hab
    simpa [extV] using hval
  have hdisj : ((Finset.univ : Finset (DeBruijnVertex α (n - 1))) : Set _).PairwiseDisjoint
      (fun w ↦ Finset.univ.image (extV w) ∩ S) := by
    intro w₁ _ w₂ _ hw_ne
    refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ hw_ne ?_
    obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hu₁).1
    obtain ⟨a₂, _, h2⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hu₂).1
    have hval := congrArg (fun v ↦ v.val.take (n - 1)) h2
    simp only [extV, DeBruijnVertex.val_mk, List.take_left' w₁.length_val,
      List.take_left' w₂.length_val] at hval
    exact DeBruijnVertex.ext hval.symm
  have hfiber_card (w : DeBruijnVertex α (n - 1)) :
      Fintype.card α - 1 ≤ (Finset.univ.image (extV w) ∩ S).card := by
    have hpart : (Finset.univ.image (extV w)).card =
        (Finset.univ.image (extV w) ∩ S).card +
          (Finset.univ.image (extV w) \ S).card := by
      have hsub : Finset.univ.image (extV w) ∩ S ⊆ Finset.univ.image (extV w) :=
        Finset.inter_subset_left
      have hsdiff : Finset.univ.image (extV w) \ (Finset.univ.image (extV w) ∩ S) =
          Finset.univ.image (extV w) \ S := by
        ext u; simp
      have hc := Finset.card_sdiff_add_card_eq_card hsub
      rw [hsdiff, add_comm] at hc
      exact hc.symm
    have himg : (Finset.univ.image (extV w)).card = Fintype.card α := by
      rw [Finset.card_image_of_injective _ (hext_inj w), Finset.card_univ]
    have hcompl_le : (Finset.univ.image (extV w) \ S).card ≤ 1 := by
      rw [Finset.card_le_one_iff]
      intro u₁ u₂ hu₁ hu₂
      obtain ⟨h1_img, h1_not⟩ := Finset.mem_sdiff.mp hu₁
      obtain ⟨h2_img, h2_not⟩ := Finset.mem_sdiff.mp hu₂
      obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp h1_img
      obtain ⟨a₂, _, rfl⟩ := Finset.mem_image.mp h2_img
      exact congrArg (extV w) (hpref w a₁ a₂ h1_not h2_not)
    omega
  have hbiUnion_sub :
      Finset.univ.biUnion (fun w ↦ Finset.univ.image (extV w) ∩ S) ⊆ S := by
    intro u hu
    obtain ⟨w, _, hmem⟩ := Finset.mem_biUnion.mp hu
    exact (Finset.mem_inter.mp hmem).2
  calc Fintype.card α ^ (n - 1) * (Fintype.card α - 1)
      = ∑ _w : DeBruijnVertex α (n - 1), (Fintype.card α - 1) := by
          rw [Finset.sum_const, Finset.card_univ, DeBruijnVertex.card, smul_eq_mul]
    _ ≤ ∑ w : DeBruijnVertex α (n - 1), (Finset.univ.image (extV w) ∩ S).card :=
          Finset.sum_le_sum fun w _ ↦ hfiber_card w
    _ = (Finset.univ.biUnion (fun w ↦ Finset.univ.image (extV w) ∩ S)).card :=
          (Finset.card_biUnion hdisj).symm
    _ ≤ S.card := Finset.card_le_card hbiUnion_sub

/-- **Theorem 3.5**: for `1 ≤ n` and any radius `t : ℕ`, every finite
`t`-identifying code `S` of `deBruijnDigraph α n` has cardinality at least
`Fintype.card α ^ (n - 1) * (Fintype.card α - 1)`. -/
theorem deBruijn_card_isIdentifyingCode_ge {n t : ℕ} (hn : 1 ≤ n)
    {S : Finset (DeBruijnVertex α n)}
    (hS : (deBruijnDigraph α n).IsIdentifyingCode t (S : Set (DeBruijnVertex α n))) :
    Fintype.card α ^ (n - 1) * (Fintype.card α - 1) ≤ S.card := by
  refine deBruijn_card_le_of_prefix_at_most_one_omitted hn fun w a b ha hb ↦ ?_
  let x : DeBruijnVertex α n := DeBruijnVertex.mk (w.val ++ [a]) (by simp [w.length_val]; omega)
  let y : DeBruijnVertex α n := DeBruijnVertex.mk (w.val ++ [b]) (by simp [w.length_val]; omega)
  have hxS : x ∉ S := ha
  have hyS : y ∉ S := hb
  have hpref : deBruijnPrefix x = deBruijnPrefix y := by
    ext1
    simp [x, y, val_deBruijnPrefix, List.take_left' w.length_val]
  have hsdiff := deBruijn_inBall_sdiff_pair_eq_of_prefix_eq hpref t
  have hid_eq : (deBruijnDigraph α n).identifyingSet t (S : Set _) x =
      (deBruijnDigraph α n).identifyingSet t (S : Set _) y := by
    ext u
    simp only [Digraph.mem_identifyingSet_iff, Finset.mem_coe]
    constructor
    · rintro ⟨hd, huS⟩
      have hux : u ≠ x := fun h ↦ hxS (h ▸ huS)
      have huy : u ≠ y := fun h ↦ hyS (h ▸ huS)
      have hmem : u ∈ (deBruijnDigraph α n).inBall t x \ ({x, y} : Set _) :=
        ⟨hd, by simp [hux, huy]⟩
      rw [hsdiff] at hmem
      exact ⟨hmem.1, huS⟩
    · rintro ⟨hd, huS⟩
      have hux : u ≠ x := fun h ↦ hxS (h ▸ huS)
      have huy : u ≠ y := fun h ↦ hyS (h ▸ huS)
      have hmem : u ∈ (deBruijnDigraph α n).inBall t y \ ({x, y} : Set _) :=
        ⟨hd, by simp [hux, huy]⟩
      rw [← hsdiff] at hmem
      exact ⟨hmem.1, huS⟩
  have hxy : x = y := hS.2 hid_eq
  have hval := congrArg DeBruijnVertex.val hxy
  simpa [x, y] using hval

/-- **Theorem 3.5 (`\label{DirIC}`, `identCodeNum` form)**: if `1 ≤ n` and `deBruijnDigraph α n`
is `t`-identifiable, then its minimum `t`-identifying code size satisfies
`Fintype.card α ^ (n - 1) * (Fintype.card α - 1) ≤ (deBruijnDigraph α n).identCodeNum t`. -/
theorem deBruijn_le_identCodeNum {n t : ℕ} (hn : 1 ≤ n)
    (hD : (deBruijnDigraph α n).IsIdentifiable t) :
    Fintype.card α ^ (n - 1) * (Fintype.card α - 1) ≤ (deBruijnDigraph α n).identCodeNum t :=
  hD.le_identCodeNum_of_forall_le fun _ hS ↦ deBruijn_card_isIdentifyingCode_ge hn hS

end PrefixFiberLowerBound

section ImpossibleLargeRadius

variable {α : Type*}

/-- **Explicit `t`-twins for `n ≤ 2t - 2` (proof of Theorem 3.10)**: over any
alphabet `α` with `[Nontrivial α]`, whenever `1 ≤ n` and `n + 2 ≤ 2 * t`, there exist distinct
vertices `u ≠ v` in `DeBruijnVertex α n` having identical closed `t`-in-balls
`(deBruijnDigraph α n).inBall t u = (deBruijnDigraph α n).inBall t v`. -/
theorem exists_deBruijn_inBall_eq_of_le_two_mul_sub_two [Nontrivial α] {n t : ℕ}
    (hn : 1 ≤ n) (hnt : n + 2 ≤ 2 * t) :
    ∃ u v : DeBruijnVertex α n, u ≠ v ∧
      (deBruijnDigraph α n).inBall t u = (deBruijnDigraph α n).inBall t v := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  by_cases htn : n ≤ t
  · let u : DeBruijnVertex α n :=
      DeBruijnVertex.mk (List.replicate (n - 1) a ++ [b]) (by simp; omega)
    let v : DeBruijnVertex α n :=
      DeBruijnVertex.mk (List.replicate (n - 1) a ++ [a]) (by simp; omega)
    have huv : u ≠ v := by
      intro heq
      have hval := congrArg DeBruijnVertex.val heq
      simp only [u, v, DeBruijnVertex.val_mk, List.append_cancel_left_eq, List.cons.injEq,
        and_true] at hval
      exact hab hval.symm
    refine ⟨u, v, huv, ?_⟩
    ext w
    simp only [Digraph.mem_inBall_iff]
    exact ⟨fun _ ↦ (deBruijn_edist_le_dim n w v).trans (Nat.cast_le.mpr htn),
      fun _ ↦ (deBruijn_edist_le_dim n w u).trans (Nat.cast_le.mpr htn)⟩
  · have ht_lt_n : t < n := Nat.lt_of_not_ge htn
    have ht2 : 2 ≤ t := by omega
    have hsub_len : n - t ≤ t - 2 := by omega
    let pref : List α := List.replicate (n - t) a ++ ([b] ++ List.replicate (t - 2) a)
    have hpref_len : pref.length = n - 1 := by
      simp only [pref, List.length_append, List.length_replicate, List.length_singleton]
      omega
    let u : DeBruijnVertex α n :=
      DeBruijnVertex.mk (pref ++ [b])
        (by simp only [List.length_append, List.length_singleton, hpref_len]; omega)
    let v : DeBruijnVertex α n :=
      DeBruijnVertex.mk (pref ++ [a])
        (by simp only [List.length_append, List.length_singleton, hpref_len]; omega)
    have huv : u ≠ v := by
      intro heq
      have hval := congrArg DeBruijnVertex.val heq
      simp only [u, v, DeBruijnVertex.val_mk, List.append_cancel_left_eq, List.cons.injEq,
        and_true] at hval
      exact hab hval.symm
    have hsame_pref : deBruijnPrefix u = deBruijnPrefix v := by
      ext1
      simp [u, v, val_deBruijnPrefix, List.take_left' hpref_len]
    have hsdiff := deBruijn_inBall_sdiff_pair_eq_of_prefix_eq hsame_pref t
    have hu_in_v : u ∈ (deBruijnDigraph α n).inBall t v := by
      rw [mem_inBall_deBruijn_iff ht_lt_n.le]
      refine ⟨t - 1, by omega, ?_⟩
      have hrem : n - (t - 1) = n - t + 1 := by omega
      rw [hrem]
      have hu_eq : u.val =
          (List.replicate (n - t) a ++ ([b] ++ List.replicate (t - 2 - (n - t)) a)) ++
            (List.replicate (n - t) a ++ [b]) := by
        simp only [u, pref, DeBruijnVertex.val_mk]
        have hrep : List.replicate (t - 2) a =
            List.replicate (t - 2 - (n - t)) a ++ List.replicate (n - t) a := by
          rw [← List.replicate_add, Nat.sub_add_cancel hsub_len]
        rw [hrep]
        simp only [List.append_assoc]
      have hl_len :
          (List.replicate (n - t) a ++ ([b] ++ List.replicate (t - 2 - (n - t)) a)).length =
            t - 1 := by
        simp only [List.length_append, List.length_replicate, List.length_singleton]
        omega
      have hu_drop : u.val.drop (t - 1) = List.replicate (n - t) a ++ [b] := by
        rw [hu_eq, List.drop_left' hl_len]
      have hv_take : v.val.take (n - t + 1) = List.replicate (n - t) a ++ [b] := by
        have hv_eq : v.val = (List.replicate (n - t) a ++ [b]) ++
            (List.replicate (t - 2) a ++ [a]) := by
          simp only [v, pref, DeBruijnVertex.val_mk, List.append_assoc]
        rw [hv_eq]
        exact List.take_left' (by simp)
      exact hu_drop.trans hv_take.symm
    have hv_in_u : v ∈ (deBruijnDigraph α n).inBall t u := by
      rw [mem_inBall_deBruijn_iff ht_lt_n.le]
      refine ⟨t, le_rfl, ?_⟩
      have hv_eq : v.val =
          (List.replicate (n - t) a ++ ([b] ++ List.replicate (t - 2 - (n - t - 1)) a)) ++
            List.replicate (n - t) a := by
        simp only [v, pref, DeBruijnVertex.val_mk]
        have hsub1 : n - t - 1 ≤ t - 2 := by omega
        have hrep1 : List.replicate (t - 2) a =
            List.replicate (t - 2 - (n - t - 1)) a ++ List.replicate (n - t - 1) a := by
          rw [← List.replicate_add, Nat.sub_add_cancel hsub1]
        have hrep2 : List.replicate (n - t - 1) a ++ [a] = List.replicate (n - t) a := by
          conv_rhs => rw [show n - t = (n - t - 1) + 1 by omega, List.replicate_add,
            List.replicate_one]
        rw [hrep1]
        simp only [List.append_assoc]
        rw [hrep2]
      have hl_len :
          (List.replicate (n - t) a ++ ([b] ++ List.replicate (t - 2 - (n - t - 1)) a)).length =
            t := by
        simp only [List.length_append, List.length_replicate, List.length_singleton]
        omega
      have hv_drop : v.val.drop t = List.replicate (n - t) a := by
        rw [hv_eq, List.drop_left' hl_len]
      have hu_take : u.val.take (n - t) = List.replicate (n - t) a := by
        have hu_eq : u.val = List.replicate (n - t) a ++
            ([b] ++ List.replicate (t - 2) a ++ [b]) := by
          simp only [u, pref, DeBruijnVertex.val_mk, List.append_assoc]
        rw [hu_eq]
        exact List.take_left' (by simp)
      exact hv_drop.trans hu_take.symm
    refine ⟨u, v, huv, ?_⟩
    ext w
    by_cases hwu : w = u
    · subst hwu
      exact ⟨fun _ ↦ hu_in_v, fun _ ↦ (deBruijnDigraph α n).self_mem_inBall t u⟩
    · by_cases hwv : w = v
      · subst hwv
        exact ⟨fun _ ↦ (deBruijnDigraph α n).self_mem_inBall t v, fun _ ↦ hv_in_u⟩
      · constructor <;> intro hw
        · have hmem : w ∈ (deBruijnDigraph α n).inBall t u \ ({u, v} : Set _) :=
            ⟨hw, by simp [hwu, hwv]⟩
          rw [hsdiff] at hmem
          exact hmem.1
        · have hmem : w ∈ (deBruijnDigraph α n).inBall t v \ ({u, v} : Set _) :=
            ⟨hw, by simp [hwu, hwv]⟩
          rw [← hsdiff] at hmem
          exact hmem.1

/-- **Theorem 3.10**: over any alphabet `α` with `[Nontrivial α]`, whenever
`1 ≤ n` and `n + 2 ≤ 2 * t` (i.e. `n ≤ 2t - 2`), `deBruijnDigraph α n` has no `t`-identifying
code. -/
theorem not_isIdentifiable_deBruijnDigraph_of_le_two_mul_sub_two [Nontrivial α] {n t : ℕ}
    (hn : 1 ≤ n) (hnt : n + 2 ≤ 2 * t) :
    ¬ (deBruijnDigraph α n).IsIdentifiable t := by
  rw [Digraph.isIdentifiable_iff_forall_inBall_eq_imp_eq]
  intro h
  obtain ⟨u, v, huv, hball⟩ := exists_deBruijn_inBall_eq_of_le_two_mul_sub_two (α := α) hn hnt
  exact huv (h hball)

end ImpossibleLargeRadius

section FigureTwoExamples

/-- The 4-vertex set `{001, 011, 100, 110}` depicted in Figure 2 of
`deBruijnDigraph (Fin 2) 3`. -/
def fig2CodeFinTwoThree : Finset (DeBruijnVertex (Fin 2) 3) :=
  {DeBruijnVertex.mk [0, 0, 1] rfl,
   DeBruijnVertex.mk [0, 1, 1] rfl,
   DeBruijnVertex.mk [1, 0, 0] rfl,
   DeBruijnVertex.mk [1, 1, 0] rfl}

private def inBallTwoPred (s u : DeBruijnVertex (Fin 2) 3) : Bool :=
  decide (s.val = u.val ∨ s.val.drop 1 = u.val.take 2 ∨ s.val.drop 2 = u.val.take 1)

private lemma inBallTwoPred_iff (s u : DeBruijnVertex (Fin 2) 3) :
    inBallTwoPred s u = true ↔ s ∈ (deBruijnDigraph (Fin 2) 3).inBall 2 u := by
  simp only [inBallTwoPred, decide_eq_true_eq]
  rw [mem_inBall_deBruijn_iff (by decide : 2 ≤ 3)]
  constructor
  · rintro (h0 | h1 | h2)
    · exact ⟨0, by decide, by simp [h0, List.take_of_length_le (by rw [u.length_val])]⟩
    · exact ⟨1, by decide, h1⟩
    · exact ⟨2, by decide, h2⟩
  · rintro ⟨k, hk, heq⟩
    interval_cases k
    · exact Or.inl (by simpa [List.take_of_length_le (by rw [u.length_val])] using heq)
    · exact Or.inr (Or.inl heq)
    · exact Or.inr (Or.inr heq)

/-- **Figure 2 (`\label{exIdCode}`, `1`-identifying code)**: `fig2CodeFinTwoThree` has cardinality
`4` and is a `1`-identifying code of `deBruijnDigraph (Fin 2) 3`. -/
theorem isIdentifyingCode_fig2CodeFinTwoThree :
    fig2CodeFinTwoThree.card = 4 ∧
      (deBruijnDigraph (Fin 2) 3).IsIdentifyingCode 1
        (fig2CodeFinTwoThree : Set (DeBruijnVertex (Fin 2) 3)) := by
  have hcard : fig2CodeFinTwoThree.card = 4 := by decide
  have hdec_dom : ∀ v : DeBruijnVertex (Fin 2) 3,
      ∃ u ∈ fig2CodeFinTwoThree, u = v ∨ DeBruijnAdj u v := by decide
  have hdec_sep : ∀ u v : DeBruijnVertex (Fin 2) 3,
      (∀ s ∈ fig2CodeFinTwoThree,
        (s = u ∨ DeBruijnAdj s u) ↔ (s = v ∨ DeBruijnAdj s v)) → u = v := by decide
  refine ⟨hcard, fun v ↦ ?_, fun u v heq ↦ hdec_sep u v fun s hs ↦ ?_⟩
  · obtain ⟨u, huS, huv⟩ := hdec_dom v
    refine ⟨u, ?_, Finset.mem_coe.mpr huS⟩
    rw [Digraph.inBall_one, Digraph.mem_closedInNeighborhood_iff]
    exact huv
  · have hiff := Set.ext_iff.mp heq s
    simp only [Digraph.identifyingSet_def, Set.mem_inter_iff, Digraph.inBall_one,
      Digraph.mem_closedInNeighborhood_iff, Finset.mem_coe, deBruijnDigraph_adj] at hiff
    exact ⟨fun hsu ↦ (hiff.mp ⟨hsu, hs⟩).1, fun hsv ↦ (hiff.mpr ⟨hsv, hs⟩).1⟩

/-- **Figure 2 (`\label{exIdCode}`, optimal `1`-identifying code size)**:
`(deBruijnDigraph (Fin 2) 3).identCodeNum 1 = 4`. -/
theorem identCodeNum_one_deBruijn_fin_two_three :
    (deBruijnDigraph (Fin 2) 3).identCodeNum 1 = 4 := by
  obtain ⟨hcard, hcode⟩ := isIdentifyingCode_fig2CodeFinTwoThree
  have hle : (deBruijnDigraph (Fin 2) 3).identCodeNum 1 ≤ 4 :=
    (Digraph.identCodeNum_le_of_isIdentifyingCode hcode).trans_eq hcard
  have hge : 4 ≤ (deBruijnDigraph (Fin 2) 3).identCodeNum 1 := by
    have hlow := deBruijn_le_identCodeNum (α := Fin 2) (n := 3) (t := 1) (by decide) ⟨_, hcode⟩
    simpa using hlow
  exact le_antisymm hle hge

/-- **Figure 2 (`\label{exIdCode}`, required vertices for `2`-identifying codes in `B(2, 3)`)**:
every `2`-identifying code `S` of `deBruijnDigraph (Fin 2) 3` contains all six non-constant
strings and at least one of `{000, 111}`. -/
theorem isIdentifyingCode_two_deBruijn_fin_two_three_mem
    {S : Set (DeBruijnVertex (Fin 2) 3)}
    (hS : (deBruijnDigraph (Fin 2) 3).IsIdentifyingCode 2 S) :
    (∀ x : DeBruijnVertex (Fin 2) 3,
      x.val ≠ [0, 0, 0] → x.val ≠ [1, 1, 1] → x ∈ S) ∧
      (DeBruijnVertex.mk [0, 0, 0] rfl ∈ S ∨
        DeBruijnVertex.mk [1, 1, 1] rfl ∈ S) := by
  have hsep : ∀ u v : DeBruijnVertex (Fin 2) 3, u ≠ v →
      ∃ s ∈ S, inBallTwoPred s u ≠ inBallTwoPred s v := by
    intro u v huv
    by_contra hall
    push Not at hall
    refine huv (hS.2 ?_)
    ext s
    simp only [Digraph.identifyingSet_def, Set.mem_inter_iff, ← inBallTwoPred_iff]
    refine ⟨fun ⟨hu, hs⟩ ↦ ⟨(hall s hs) ▸ hu, hs⟩, fun ⟨hv, hs⟩ ↦ ⟨(hall s hs).symm ▸ hv, hs⟩⟩
  let v000 : DeBruijnVertex (Fin 2) 3 := DeBruijnVertex.mk [0, 0, 0] rfl
  let v001 : DeBruijnVertex (Fin 2) 3 := DeBruijnVertex.mk [0, 0, 1] rfl
  let v010 : DeBruijnVertex (Fin 2) 3 := DeBruijnVertex.mk [0, 1, 0] rfl
  let v011 : DeBruijnVertex (Fin 2) 3 := DeBruijnVertex.mk [0, 1, 1] rfl
  let v100 : DeBruijnVertex (Fin 2) 3 := DeBruijnVertex.mk [1, 0, 0] rfl
  let v101 : DeBruijnVertex (Fin 2) 3 := DeBruijnVertex.mk [1, 0, 1] rfl
  let v110 : DeBruijnVertex (Fin 2) 3 := DeBruijnVertex.mk [1, 1, 0] rfl
  let v111 : DeBruijnVertex (Fin 2) 3 := DeBruijnVertex.mk [1, 1, 1] rfl
  have hc_001 : ∀ s, inBallTwoPred s v000 ≠ inBallTwoPred s v001 → s = v001 := by decide
  have hc_110 : ∀ s, inBallTwoPred s v111 ≠ inBallTwoPred s v110 → s = v110 := by decide
  have hc_101 : ∀ s, inBallTwoPred s v001 ≠ inBallTwoPred s v010 → s = v101 := by decide
  have hc_010 : ∀ s, inBallTwoPred s v110 ≠ inBallTwoPred s v101 → s = v010 := by decide
  have hc_011 : ∀ s, inBallTwoPred s v010 ≠ inBallTwoPred s v011 → s = v011 := by decide
  have hc_100 : ∀ s, inBallTwoPred s v101 ≠ inBallTwoPred s v100 → s = v100 := by decide
  have hc_ext : ∀ s, inBallTwoPred s v011 ≠ inBallTwoPred s v100 → s = v000 ∨ s = v111 := by
    decide
  have h001 : v001 ∈ S := by
    obtain ⟨s, hs, hrel⟩ := hsep v000 v001 (by decide); exact (hc_001 s hrel) ▸ hs
  have h110 : v110 ∈ S := by
    obtain ⟨s, hs, hrel⟩ := hsep v111 v110 (by decide); exact (hc_110 s hrel) ▸ hs
  have h101 : v101 ∈ S := by
    obtain ⟨s, hs, hrel⟩ := hsep v001 v010 (by decide); exact (hc_101 s hrel) ▸ hs
  have h010 : v010 ∈ S := by
    obtain ⟨s, hs, hrel⟩ := hsep v110 v101 (by decide); exact (hc_010 s hrel) ▸ hs
  have h011 : v011 ∈ S := by
    obtain ⟨s, hs, hrel⟩ := hsep v010 v011 (by decide); exact (hc_011 s hrel) ▸ hs
  have h100 : v100 ∈ S := by
    obtain ⟨s, hs, hrel⟩ := hsep v101 v100 (by decide); exact (hc_100 s hrel) ▸ hs
  have hcases : ∀ x : DeBruijnVertex (Fin 2) 3,
      x.val ≠ [0, 0, 0] → x.val ≠ [1, 1, 1] →
        x = v001 ∨ x = v010 ∨ x = v011 ∨ x = v100 ∨ x = v101 ∨ x = v110 := by
    decide
  refine ⟨fun x hx0 hx1 ↦ ?_, ?_⟩
  · rcases hcases x hx0 hx1 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h001
    · exact h010
    · exact h011
    · exact h100
    · exact h101
    · exact h110
  · obtain ⟨s, hs, hrel⟩ := hsep v011 v100 (by decide)
    rcases hc_ext s hrel with rfl | rfl
    · exact Or.inl hs
    · exact Or.inr hs

/-- **Figure 2 (`\label{exIdCode}` and p. 6 remark, `2`-identifying code size in `B(2, 3)`)**:
`(deBruijnDigraph (Fin 2) 3).identCodeNum 2 = 7`. -/
theorem identCodeNum_two_deBruijn_fin_two_three :
    (deBruijnDigraph (Fin 2) 3).identCodeNum 2 = 7 := by
  let v000 : DeBruijnVertex (Fin 2) 3 := DeBruijnVertex.mk [0, 0, 0] rfl
  let S7 : Finset (DeBruijnVertex (Fin 2) 3) := Finset.univ.erase v000
  have hdec_dom : ∀ v : DeBruijnVertex (Fin 2) 3, ∃ s ∈ S7, inBallTwoPred s v = true := by decide
  have hdec_sep : ∀ u v : DeBruijnVertex (Fin 2) 3,
      (∀ s ∈ S7, inBallTwoPred s u = inBallTwoPred s v) → u = v := by decide
  have hS7_code : (deBruijnDigraph (Fin 2) 3).IsIdentifyingCode 2 (S7 : Set _) := by
    refine ⟨fun v ↦ ?_, fun u v heq ↦ hdec_sep u v fun s hs ↦ ?_⟩
    · obtain ⟨s, hs, hrel⟩ := hdec_dom v
      exact ⟨s, (inBallTwoPred_iff s v).mp hrel, Finset.mem_coe.mpr hs⟩
    · apply Bool.eq_iff_iff.mpr
      rw [inBallTwoPred_iff, inBallTwoPred_iff]
      have hiff := Set.ext_iff.mp heq s
      simp only [Digraph.identifyingSet_def, Set.mem_inter_iff, Finset.mem_coe] at hiff
      exact ⟨fun hu ↦ (hiff.mp ⟨hu, hs⟩).1, fun hv ↦ (hiff.mpr ⟨hv, hs⟩).1⟩
  have hS7_card : S7.card = 7 := by decide
  have hle7 : (deBruijnDigraph (Fin 2) 3).identCodeNum 2 ≤ 7 :=
    (Digraph.identCodeNum_le_of_isIdentifyingCode hS7_code).trans_eq hS7_card
  have hge7 : 7 ≤ (deBruijnDigraph (Fin 2) 3).identCodeNum 2 := by
    refine Digraph.IsIdentifiable.le_identCodeNum_of_forall_le ⟨_, hS7_code⟩ fun S hS ↦ ?_
    obtain ⟨hnonconst, h01⟩ := isIdentifyingCode_two_deBruijn_fin_two_three_mem hS
    let base6 : Finset (DeBruijnVertex (Fin 2) 3) :=
      {DeBruijnVertex.mk [0, 0, 1] rfl, DeBruijnVertex.mk [0, 1, 0] rfl,
       DeBruijnVertex.mk [0, 1, 1] rfl, DeBruijnVertex.mk [1, 0, 0] rfl,
       DeBruijnVertex.mk [1, 0, 1] rfl, DeBruijnVertex.mk [1, 1, 0] rfl}
    have hbase6_sub : base6 ⊆ S := by
      intro x hx
      have hne01 : x.val ≠ [0, 0, 0] ∧ x.val ≠ [1, 1, 1] := by
        fin_cases hx <;> decide
      exact Finset.mem_coe.mp (hnonconst x hne01.1 hne01.2)
    rcases h01 with h000 | h111
    · have hsub : insert v000 base6 ⊆ S := Finset.insert_subset h000 hbase6_sub
      have hc : (insert v000 base6).card = 7 := by decide
      exact hc ▸ Finset.card_le_card hsub
    · let v111 : DeBruijnVertex (Fin 2) 3 := DeBruijnVertex.mk [1, 1, 1] rfl
      have hsub : insert v111 base6 ⊆ S := Finset.insert_subset h111 hbase6_sub
      have hc : (insert v111 base6).card = 7 := by decide
      exact hc ▸ Finset.card_le_card hsub
  exact le_antisymm hle7 hge7

/-- **Figure 2 (`\label{exIdCode}`, `t ≥ 3`)**: `deBruijnDigraph (Fin 2) 3` has no `t`-identifying
code for any `t ≥ 3`. -/
theorem not_isIdentifiable_deBruijn_fin_two_three_of_ge_three {t : ℕ} (ht : 3 ≤ t) :
    ¬ (deBruijnDigraph (Fin 2) 3).IsIdentifiable t :=
  not_isIdentifiable_deBruijnDigraph_of_le_two_mul_sub_two (by decide) (by omega)

end FigureTwoExamples

end Papers.arxiv_1412_5842
