module

public import Papers.arxiv_1412_5842.ResolvingSets
public import Papers.arxiv_1412_5842.TIdentifyingVariations

/-!
# Full `t`-Identifiability Classification and Sharp Corollary 4.7

This module completes the `t`-identifiability characterization of `deBruijnDigraph α n` (Abstract
and Section 1) and the sharp repaired Corollary 4.7 of Debra Boutin, Victoria Horan Goliber, and
Mikko Pelto, *Identifying Codes on Directed De Bruijn Graphs*, `arXiv:1412.5842v3`:

1. **Full `t`-identifiability characterization (Abstract and Section 1)**:
   - `not_isIdentifiable_deBruijn_dim_one`: for `[Nontrivial α]`, `deBruijnDigraph α 1` is not
     `1`-identifiable (complete looped digraph).
   - `isIdentifiable_deBruijn_two_three`: for `2 ≤ Fintype.card α`, `deBruijnDigraph α 3` is
     `2`-identifiable.
   - `isIdentifiable_deBruijn_of_two_mul_sub_one_le`: for `2 ≤ Fintype.card α`, `1 ≤ t`,
     `2 * t - 1 ≤ n`, and `(n, t) ≠ (1, 1)`, `deBruijnDigraph α n` is `t`-identifiable.
2. **Sharp Corollary 4.7 (`identCodeNum_eq_directedMetricDim_of_ne_fin_two_two`)**:
   - For `2 ≤ Fintype.card α`, `1 ≤ t`, `2 * t ≤ n`, and `(Fintype.card α, t, n) ≠ (2, 1, 2)`,
     `(deBruijnDigraph α n).identCodeNum t = (deBruijnDigraph α n).directedMetricDim`.

## Main declarations

- `not_isIdentifiable_deBruijn_dim_one`
- `isIdentifiable_deBruijn_two_three`
- `isIdentifiable_deBruijn_of_two_mul_sub_one_le`
- `identCodeNum_eq_directedMetricDim_of_ne_fin_two_two`

## Source correspondence

- `DirIDCodes_VHG_20170612.tex`:
  - Abstract and Section 1 (lines 61, 99): `not_isIdentifiable_deBruijn_dim_one`,
    `isIdentifiable_deBruijn_two_three`, `isIdentifiable_deBruijn_of_two_mul_sub_one_le`.
  - Corollary 4.7 (line 579): `identCodeNum_eq_directedMetricDim_of_ne_fin_two_two`.

## Formalization notes

- Abstract and Section 1 (lines 61, 99) state that `B(d, n)` is `t`-identifiable for all
  `n ≥ 2t - 1`. At `(n, t) = (1, 1)`, `2t - 1 = 1 ≤ n`, yet `B(d, 1)` is the complete looped
  digraph and is not `1`-identifiable for `d ≥ 2` (`not_isIdentifiable_deBruijn_dim_one`).
- Corollary 4.7 (line 579) states `identCodeNum t = directedMetricDim` whenever `2t ≤ n`; at
  `(d, t, n) = (2, 1, 2)`, `identCodeNum 1 = 3 ≠ 2 = directedMetricDim`
  (`identCodeNum_ne_directedMetricDim_fin_two_two` in `ResolvingSets.lean`).
  `identCodeNum_eq_directedMetricDim_of_ne_fin_two_two` establishes equality for all remaining
  `(d, t, n)` with `d ≥ 2`, `t ≥ 1`, `2t ≤ n`. See `Papers/arxiv_1412_5842/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_1412_5842

open Finset Function Set
open scoped Papers.arxiv_1412_5842

section FullClassification

/-- For any nontrivial alphabet `α` (`2 ≤ Fintype.card α`), `deBruijnDigraph α 1` is not
`1`-identifiable (complete looped digraph). -/
theorem not_isIdentifiable_deBruijn_dim_one {α : Type*} [Nontrivial α] :
    ¬ (deBruijnDigraph α 1).IsIdentifiable 1 := by
  rintro ⟨S, hS⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let x : DeBruijnVertex α 1 := DeBruijnVertex.mk [a] rfl
  let y : DeBruijnVertex α 1 := DeBruijnVertex.mk [b] rfl
  have hxy : x ≠ y := by
    intro h
    exact hab (congrArg (fun z : DeBruijnVertex α 1 ↦ z.val[0]'(by rw [z.length_val]; decide)) h)
  have hball_univ (z : DeBruijnVertex α 1) : (deBruijnDigraph α 1).inBall 1 z = Set.univ := by
    ext u
    simp only [Set.mem_univ, iff_true, mem_inBall_deBruijn_iff le_rfl]
    refine ⟨1, le_rfl, ?_⟩
    have hu1 : u.val.length = 1 := u.length_val
    simp [List.drop_eq_nil_of_le hu1.le]
  have heq : (deBruijnDigraph α 1).identifyingSet 1 S x =
      (deBruijnDigraph α 1).identifyingSet 1 S y := by
    simp only [Digraph.identifyingSet_def, hball_univ]
  exact hxy (hS.2 heq)

/-- For `2 ≤ Fintype.card α`, `deBruijnDigraph α 3` is `2`-identifiable (verified on `Set.univ`). -/
theorem isIdentifiable_deBruijn_two_three {α : Type*} [Fintype α]
    (hd : 2 ≤ Fintype.card α) :
    (deBruijnDigraph α 3).IsIdentifiable 2 := by
  classical
  refine ⟨Set.univ, fun x ↦ ⟨x, (deBruijnDigraph α 3).self_mem_inBall 2 x, Set.mem_univ _⟩,
    fun x y heq ↦ ?_⟩
  simp only [Digraph.identifyingSet_def, Set.inter_univ] at heq
  have hex_ne (a : α) : ∃ c : α, c ≠ a := by
    have hc : 0 < (Finset.univ.erase a).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]; omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hc
    exact ⟨c, (Finset.mem_erase.mp hc).1⟩
  have hball_iff (u v : DeBruijnVertex α 3) :
      u ∈ (deBruijnDigraph α 3).inBall 2 v ↔
        u = v ∨ u.val.drop 1 = v.val.take 2 ∨ u.val.drop 2 = v.val.take 1 := by
    rw [mem_inBall_deBruijn_iff (by decide : 2 ≤ 3)]
    constructor
    · rintro ⟨s, hs, hs_eq⟩
      rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
      · left; ext1
        rw [List.drop_zero, List.take_of_length_le v.length_val.le] at hs_eq
        exact hs_eq
      · right; left; exact hs_eq
      · right; right; exact hs_eq
    · rintro (rfl | h1 | h2)
      · exact ⟨0, by decide, by simp [u.length_val]⟩
      · exact ⟨1, by decide, h1⟩
      · exact ⟨2, by decide, h2⟩
  have hx0_eq_y0 : x.val[0]'(by rw [x.length_val]; decide) =
      y.val[0]'(by rw [y.length_val]; decide) := by
    obtain ⟨c, hc⟩ := hex_ne (y.val[0]'(by rw [y.length_val]; decide))
    let u : DeBruijnVertex α 3 :=
      DeBruijnVertex.mk [c, c, x.val[0]'(by rw [x.length_val]; decide)] rfl
    have hu_x : u ∈ (deBruijnDigraph α 3).inBall 2 x := by
      rw [hball_iff]
      right; right
      refine List.ext_getElem (by simp [u, x.length_val]) fun i hi _ ↦ ?_
      rcases i with _ | i
      · simp [u, List.getElem_take]
      · simp [u] at hi
    have hu_y : u ∈ (deBruijnDigraph α 3).inBall 2 y := heq ▸ hu_x
    rw [hball_iff] at hu_y
    rcases hu_y with hu_eq | h1 | h2
    · exact absurd (congrArg (fun z ↦ z.val[0]'(by rw [z.length_val]; decide)) hu_eq) hc
    · have h0 := congrArg (fun l : List α ↦ l[0]?) h1
      simp only [u, DeBruijnVertex.val_mk, List.drop_succ_cons, List.drop_zero] at h0
      have hget : (y.val.take 2)[0]? = some (y.val[0]'(by rw [y.length_val]; decide)) := by
        rw [List.getElem?_eq_getElem (by rw [List.length_take, y.length_val]; decide),
          List.getElem_take]
      rw [hget] at h0
      exact absurd (Option.some.inj h0) hc
    · have h0 := congrArg (fun l : List α ↦ l[0]?) h2
      simp only [u, DeBruijnVertex.val_mk, List.drop_succ_cons, List.drop_zero] at h0
      have hget : (y.val.take 1)[0]? = some (y.val[0]'(by rw [y.length_val]; decide)) := by
        rw [List.getElem?_eq_getElem (by rw [List.length_take, y.length_val]; decide),
          List.getElem_take]
      rw [hget] at h0
      exact Option.some.inj h0
  have hx1_eq_y1 : x.val[1]'(by rw [x.length_val]; decide) =
      y.val[1]'(by rw [y.length_val]; decide) := by
    have hstep (z₁ z₂ : DeBruijnVertex α 3)
        (hz0 : z₁.val[0]'(by rw [z₁.length_val]; decide) =
          z₂.val[0]'(by rw [z₂.length_val]; decide))
        (hz_ball : (deBruijnDigraph α 3).inBall 2 z₁ = (deBruijnDigraph α 3).inBall 2 z₂)
        (hz1_ne : z₁.val[1]'(by rw [z₁.length_val]; decide) ≠
          z₁.val[0]'(by rw [z₁.length_val]; decide)) :
        z₁.val[1]'(by rw [z₁.length_val]; decide) =
          z₂.val[1]'(by rw [z₂.length_val]; decide) := by
      obtain ⟨c, hc⟩ := hex_ne (z₂.val[0]'(by rw [z₂.length_val]; decide))
      let u : DeBruijnVertex α 3 :=
        DeBruijnVertex.mk [c, z₁.val[0]'(by rw [z₁.length_val]; decide),
          z₁.val[1]'(by rw [z₁.length_val]; decide)] rfl
      have hu_z1 : u ∈ (deBruijnDigraph α 3).inBall 2 z₁ := by
        rw [hball_iff]
        right; left
        refine List.ext_getElem (by simp [u, z₁.length_val]) fun i hi _ ↦ ?_
        rcases i with _ | _ | i
        · simp [u, List.getElem_take]
        · simp [u, List.getElem_take]
        · simp [u] at hi
      have hu_z2 : u ∈ (deBruijnDigraph α 3).inBall 2 z₂ := hz_ball ▸ hu_z1
      rw [hball_iff] at hu_z2
      rcases hu_z2 with hu_eq | h1 | h2
      · exact absurd (congrArg (fun z ↦ z.val[0]'(by rw [z.length_val]; decide)) hu_eq) hc
      · have h1' := congrArg (fun l : List α ↦ l[1]?) h1
        simp only [u, DeBruijnVertex.val_mk, List.drop_succ_cons, List.drop_zero] at h1'
        have hget : (z₂.val.take 2)[1]? = some (z₂.val[1]'(by rw [z₂.length_val]; decide)) := by
          rw [List.getElem?_eq_getElem (by rw [List.length_take, z₂.length_val]; decide),
            List.getElem_take]
        rw [hget] at h1'
        exact Option.some.inj h1'
      · have h0 := congrArg (fun l : List α ↦ l[0]?) h2
        simp only [u, DeBruijnVertex.val_mk, List.drop_succ_cons, List.drop_zero] at h0
        have hget : (z₂.val.take 1)[0]? = some (z₂.val[0]'(by rw [z₂.length_val]; decide)) := by
          rw [List.getElem?_eq_getElem (by rw [List.length_take, z₂.length_val]; decide),
            List.getElem_take]
        rw [hget] at h0
        exact absurd ((Option.some.inj h0).trans hz0.symm) hz1_ne
    by_cases hx01 : x.val[1]'(by rw [x.length_val]; decide) =
        x.val[0]'(by rw [x.length_val]; decide)
    · by_cases hy01 : y.val[1]'(by rw [y.length_val]; decide) =
          y.val[0]'(by rw [y.length_val]; decide)
      · exact hx01.trans (hx0_eq_y0.trans hy01.symm)
      · exact (hstep y x hx0_eq_y0.symm heq.symm hy01).symm
    · exact hstep x y hx0_eq_y0 heq hx01
  have hx2_eq_y2 : x.val[2]'(by rw [x.length_val]; decide) =
      y.val[2]'(by rw [y.length_val]; decide) := by
    by_contra hx2_ne
    have hxy : x ≠ y := fun h ↦ by subst h; exact hx2_ne rfl
    have hx_y : x ∈ (deBruijnDigraph α 3).inBall 2 y :=
      heq ▸ (deBruijnDigraph α 3).self_mem_inBall 2 x
    have hy_x : y ∈ (deBruijnDigraph α 3).inBall 2 x :=
      heq.symm ▸ (deBruijnDigraph α 3).self_mem_inBall 2 y
    rw [hball_iff] at hx_y hy_x
    by_cases hx01 : x.val[0]'(by rw [x.length_val]; decide) =
        x.val[1]'(by rw [x.length_val]; decide)
    · rcases hy_x with hy_eq | h1 | h2
      · exact hxy hy_eq.symm
      · have h1' := congrArg (fun l : List α ↦ l[1]?) h1
        have hgety : (y.val.drop 1)[1]? = some (y.val[2]'(by rw [y.length_val]; decide)) := by
          rw [List.getElem?_eq_getElem (by rw [List.length_drop, y.length_val]; decide),
            List.getElem_drop]
        have hgetx : (x.val.take 2)[1]? = some (x.val[1]'(by rw [x.length_val]; decide)) := by
          rw [List.getElem?_eq_getElem (by rw [List.length_take, x.length_val]; decide),
            List.getElem_take]
        rw [hgety, hgetx] at h1'
        have hy2 : y.val[2]'(by rw [y.length_val]; decide) =
            x.val[1]'(by rw [x.length_val]; decide) := Option.some.inj h1'
        rcases hx_y with hx_eq | hx1 | hx2
        · exact hxy hx_eq
        · have hx1' := congrArg (fun l : List α ↦ l[1]?) hx1
          have hgetx1 : (x.val.drop 1)[1]? = some (x.val[2]'(by rw [x.length_val]; decide)) := by
            rw [List.getElem?_eq_getElem (by rw [List.length_drop, x.length_val]; decide),
              List.getElem_drop]
          have hgety1 : (y.val.take 2)[1]? = some (y.val[1]'(by rw [y.length_val]; decide)) := by
            rw [List.getElem?_eq_getElem (by rw [List.length_take, y.length_val]; decide),
              List.getElem_take]
          rw [hgetx1, hgety1] at hx1'
          exact hx2_ne ((Option.some.inj hx1').trans (hx1_eq_y1.symm.trans hy2.symm))
        · have hx0' := congrArg (fun l : List α ↦ l[0]?) hx2
          have hgetx2 : (x.val.drop 2)[0]? = some (x.val[2]'(by rw [x.length_val]; decide)) := by
            rw [List.getElem?_eq_getElem (by rw [List.length_drop, x.length_val]; decide),
              List.getElem_drop]
          have hgety0 : (y.val.take 1)[0]? = some (y.val[0]'(by rw [y.length_val]; decide)) := by
            rw [List.getElem?_eq_getElem (by rw [List.length_take, y.length_val]; decide),
              List.getElem_take]
          rw [hgetx2, hgety0] at hx0'
          exact hx2_ne ((Option.some.inj hx0').trans (hx0_eq_y0.symm.trans (hx01.trans hy2.symm)))
      · have h0' := congrArg (fun l : List α ↦ l[0]?) h2
        have hgety2 : (y.val.drop 2)[0]? = some (y.val[2]'(by rw [y.length_val]; decide)) := by
          rw [List.getElem?_eq_getElem (by rw [List.length_drop, y.length_val]; decide),
            List.getElem_drop]
        have hgetx0 : (x.val.take 1)[0]? = some (x.val[0]'(by rw [x.length_val]; decide)) := by
          rw [List.getElem?_eq_getElem (by rw [List.length_take, x.length_val]; decide),
            List.getElem_take]
        rw [hgety2, hgetx0] at h0'
        have hy2 : y.val[2]'(by rw [y.length_val]; decide) =
            x.val[0]'(by rw [x.length_val]; decide) := Option.some.inj h0'
        rcases hx_y with hx_eq | hx1 | hx2
        · exact hxy hx_eq
        · have hx1' := congrArg (fun l : List α ↦ l[1]?) hx1
          have hgetx1 : (x.val.drop 1)[1]? = some (x.val[2]'(by rw [x.length_val]; decide)) := by
            rw [List.getElem?_eq_getElem (by rw [List.length_drop, x.length_val]; decide),
              List.getElem_drop]
          have hgety1 : (y.val.take 2)[1]? = some (y.val[1]'(by rw [y.length_val]; decide)) := by
            rw [List.getElem?_eq_getElem (by rw [List.length_take, y.length_val]; decide),
              List.getElem_take]
          rw [hgetx1, hgety1] at hx1'
          exact hx2_ne
            ((Option.some.inj hx1').trans (hx1_eq_y1.symm.trans (hx01.symm.trans hy2.symm)))
        · have hx0' := congrArg (fun l : List α ↦ l[0]?) hx2
          have hgetx2 : (x.val.drop 2)[0]? = some (x.val[2]'(by rw [x.length_val]; decide)) := by
            rw [List.getElem?_eq_getElem (by rw [List.length_drop, x.length_val]; decide),
              List.getElem_drop]
          have hgety0 : (y.val.take 1)[0]? = some (y.val[0]'(by rw [y.length_val]; decide)) := by
            rw [List.getElem?_eq_getElem (by rw [List.length_take, y.length_val]; decide),
              List.getElem_take]
          rw [hgetx2, hgety0] at hx0'
          exact hx2_ne ((Option.some.inj hx0').trans (hx0_eq_y0.symm.trans hy2.symm))
    · have hnot1_x : x.val.drop 1 ≠ y.val.take 2 := by
        intro h1
        have h0' := congrArg (fun l : List α ↦ l[0]?) h1
        have hgetx1 : (x.val.drop 1)[0]? = some (x.val[1]'(by rw [x.length_val]; decide)) := by
          rw [List.getElem?_eq_getElem (by rw [List.length_drop, x.length_val]; decide),
            List.getElem_drop]
        have hgety0 : (y.val.take 2)[0]? = some (y.val[0]'(by rw [y.length_val]; decide)) := by
          rw [List.getElem?_eq_getElem (by rw [List.length_take, y.length_val]; decide),
            List.getElem_take]
        rw [hgetx1, hgety0] at h0'
        exact hx01 (hx0_eq_y0.trans (Option.some.inj h0').symm)
      have hnot1_y : y.val.drop 1 ≠ x.val.take 2 := by
        intro h1
        have h0' := congrArg (fun l : List α ↦ l[0]?) h1
        have hgety1 : (y.val.drop 1)[0]? = some (y.val[1]'(by rw [y.length_val]; decide)) := by
          rw [List.getElem?_eq_getElem (by rw [List.length_drop, y.length_val]; decide),
            List.getElem_drop]
        have hgetx0 : (x.val.take 2)[0]? = some (x.val[0]'(by rw [x.length_val]; decide)) := by
          rw [List.getElem?_eq_getElem (by rw [List.length_take, x.length_val]; decide),
            List.getElem_take]
        rw [hgety1, hgetx0] at h0'
        exact hx01 ((Option.some.inj h0').symm.trans (hx1_eq_y1.symm))
      have hx2_eq_x0 : x.val[2]'(by rw [x.length_val]; decide) =
          x.val[0]'(by rw [x.length_val]; decide) := by
        rcases hx_y with h | h | h
        · exact absurd h hxy
        · exact absurd h hnot1_x
        · have h0' := congrArg (fun l : List α ↦ l[0]?) h
          have hgetx2 : (x.val.drop 2)[0]? = some (x.val[2]'(by rw [x.length_val]; decide)) := by
            rw [List.getElem?_eq_getElem (by rw [List.length_drop, x.length_val]; decide),
              List.getElem_drop]
          have hgety0 : (y.val.take 1)[0]? = some (y.val[0]'(by rw [y.length_val]; decide)) := by
            rw [List.getElem?_eq_getElem (by rw [List.length_take, y.length_val]; decide),
              List.getElem_take]
          rw [hgetx2, hgety0] at h0'
          exact (Option.some.inj h0').trans hx0_eq_y0.symm
      have hy2_eq_x0 : y.val[2]'(by rw [y.length_val]; decide) =
          x.val[0]'(by rw [x.length_val]; decide) := by
        rcases hy_x with h | h | h
        · exact absurd h.symm hxy
        · exact absurd h hnot1_y
        · have h0' := congrArg (fun l : List α ↦ l[0]?) h
          have hgety2 : (y.val.drop 2)[0]? = some (y.val[2]'(by rw [y.length_val]; decide)) := by
            rw [List.getElem?_eq_getElem (by rw [List.length_drop, y.length_val]; decide),
              List.getElem_drop]
          have hgetx0 : (x.val.take 1)[0]? = some (x.val[0]'(by rw [x.length_val]; decide)) := by
            rw [List.getElem?_eq_getElem (by rw [List.length_take, x.length_val]; decide),
              List.getElem_take]
          rw [hgety2, hgetx0] at h0'
          exact Option.some.inj h0'
      exact hx2_ne (hx2_eq_x0.trans hy2_eq_x0.symm)
  ext1
  refine List.ext_getElem (x.length_val.trans y.length_val.symm) fun i hi _ ↦ ?_
  rw [x.length_val] at hi
  rcases i with _ | _ | _ | i
  · exact hx0_eq_y0
  · exact hx1_eq_y1
  · exact hx2_eq_y2
  · omega

/-- **Full `t`-identifiability characterization (Abstract and Section 1)**: for every finite
alphabet `α` with `2 ≤ Fintype.card α`, `1 ≤ t`, and `2 * t - 1 ≤ n` with `(n, t) ≠ (1, 1)`,
`deBruijnDigraph α n` is `t`-identifiable. -/
theorem isIdentifiable_deBruijn_of_two_mul_sub_one_le {α : Type*} [Fintype α] {n t : ℕ}
    (hd : 2 ≤ Fintype.card α) (ht : 1 ≤ t) (hnt : 2 * t - 1 ≤ n) (hne : (n, t) ≠ (1, 1)) :
    (deBruijnDigraph α n).IsIdentifiable t := by
  classical
  by_cases ht1 : t = 1
  · subst ht1
    have hn2 : 2 ≤ n := by
      by_contra hlt
      exact hne (Prod.ext (by omega) rfl)
    by_cases hn3 : 3 ≤ n
    · have : NeZero (Fintype.card α) := ⟨by omega⟩
      let d := Fintype.card α
      let e : α ≃ ZMod d := Fintype.equivOfCardEq (ZMod.card d).symm
      let iso := deBruijnIsoOfEquiv e n
      have hcode := isIdentifyingCode_oneIdentVariantCode (α := ZMod d) hn3
        (by simpa [d, ZMod.card] using hd)
      exact (iso.isIdentifiable_iff 1).mpr ⟨_, hcode⟩
    · have hn_eq : n = 2 := by omega
      subst hn_eq
      by_cases hd2 : Fintype.card α = 2
      · let e : α ≃ Fin 2 := Fintype.equivOfCardEq (by simpa using hd2)
        let iso := deBruijnIsoOfEquiv e 2
        have hident : (deBruijnDigraph (Fin 2) 2).IsIdentifiable 1 := by
          let S₃ : Finset (DeBruijnVertex (Fin 2) 2) :=
            {DeBruijnVertex.mk [0, 0] rfl, DeBruijnVertex.mk [0, 1] rfl,
             DeBruijnVertex.mk [1, 0] rfl}
          have hed1 (a b : DeBruijnVertex (Fin 2) 2) :
              (deBruijnDigraph (Fin 2) 2).edist a b ≤ (1 : ℕ) ↔ a = b ∨ DeBruijnAdj a b := by
            rw [← Digraph.mem_inBall_iff, Digraph.inBall_one,
              Digraph.mem_closedInNeighborhood_iff, deBruijnDigraph_adj]
          have hdec_dom : ∀ v : DeBruijnVertex (Fin 2) 2,
              ∃ u ∈ S₃, u = v ∨ DeBruijnAdj u v := by decide
          have hdec_sep : ∀ u v : DeBruijnVertex (Fin 2) 2,
              (∀ s ∈ S₃, (s = u ∨ DeBruijnAdj s u) ↔ (s = v ∨ DeBruijnAdj s v)) → u = v := by
            decide
          refine ⟨(S₃ : Set _), fun v ↦ ?_, fun u v huv ↦ hdec_sep u v fun s hs ↦ ?_⟩
          · obtain ⟨u, huS, huv⟩ := hdec_dom v
            refine ⟨u, ?_, Finset.mem_coe.mpr huS⟩
            rw [Digraph.inBall_one, Digraph.mem_closedInNeighborhood_iff]; exact huv
          · have hmem := congrArg (s ∈ ·) huv
            simp only [Digraph.mem_identifyingSet_iff, Finset.mem_coe, hed1] at hmem
            exact ⟨fun h ↦ (hmem.mp ⟨h, hs⟩).1, fun h ↦ (hmem.mpr ⟨h, hs⟩).1⟩
        exact (iso.isIdentifiable_iff 1).mpr hident
      · exact ⟨_, isIdentifyingCode_simpleOneIdentCode le_rfl hd (Or.inr (by omega))⟩
  · have ht2 : 2 ≤ t := by omega
    by_cases hn_eq : n = 2 * t - 1
    · subst hn_eq
      by_cases ht2_eq : t = 2
      · subst ht2_eq
        exact isIdentifiable_deBruijn_two_three hd
      · exact isIdentifiable_deBruijn_of_two_mul_sub_one (by omega) hd
    · have h2t_le : 2 * t ≤ n := by omega
      by_cases hn5 : 5 ≤ n
      · exact isIdentifiable_deBruijn_of_five_le_of_two_mul_le hn5 ht2 h2t_le hd
      · have ht_eq : t = 2 := by omega
        have hn_eq4 : n = 4 := by omega
        subst ht_eq hn_eq4
        exact ⟨_, isIdentifyingCode_evenTwoIdentCode le_rfl ⟨2, rfl⟩ hd⟩

/-- **Sharp Corollary 4.7**: for every finite alphabet `α` with `2 ≤ Fintype.card α`, `1 ≤ t`,
`2 * t ≤ n`, and `(Fintype.card α, t, n) ≠ (2, 1, 2)`, the `t`-identifying number of
`deBruijnDigraph α n` equals its directed metric dimension
(`Fintype.card α ^ (n - 1) * (Fintype.card α - 1)`). -/
theorem identCodeNum_eq_directedMetricDim_of_ne_fin_two_two {α : Type*} [Fintype α] {n t : ℕ}
    (hd : 2 ≤ Fintype.card α) (ht : 1 ≤ t) (hnt : 2 * t ≤ n)
    (hne : (Fintype.card α, t, n) ≠ (2, 1, 2)) :
    (deBruijnDigraph α n).identCodeNum t = (deBruijnDigraph α n).directedMetricDim := by
  rw [directedMetricDim_deBruijnDigraph (by omega : 1 ≤ n)]
  by_cases ht1 : t = 1
  · subst ht1
    by_cases hn3 : 3 ≤ n
    · exact identCodeNum_one_deBruijn_eq_of_three_le hn3 hd
    · have hn2 : n = 2 := by omega
      subst hn2
      have hd3 : 2 < Fintype.card α := by
        by_contra hle
        exact hne (Prod.ext (by omega) (Prod.ext rfl rfl))
      exact identCodeNum_one_eq_of_odd_or_card_gt_two le_rfl hd (Or.inr hd3)
  · have ht2 : 2 ≤ t := by omega
    by_cases hn5 : 5 ≤ n
    · exact identCodeNum_deBruijn_eq_of_five_le_of_two_mul_le hn5 ht2 hnt hd
    · have ht_eq : t = 2 := by omega
      have hn_eq : n = 4 := by omega
      subst ht_eq hn_eq
      exact identCodeNum_two_eq_of_even le_rfl ⟨2, rfl⟩ hd

end FullClassification

end Papers.arxiv_1412_5842
