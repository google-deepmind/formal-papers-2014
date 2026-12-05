module

public import PaperLib.Combinatorics.Digraph.Determining
public import PaperLib.Combinatorics.Digraph.IdentifyingCode
public import PaperLib.Combinatorics.Words.DeBruijn
public import PaperLib.Combinatorics.Words.Periodicity

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic

/-!
# Directed De Bruijn Words, String Perturbations, and Distance Lemmas

This module formalizes Sections 1 and 2 and the foundational distance lemmas of Section 3 of
Debra Boutin, Victoria Horan Goliber, and Mikko Pelto, *Identifying Codes on Directed De Bruijn
Graphs*, `arXiv:1412.5842v3`, directly on the canonical directed de Bruijn digraph
`deBruijnDigraph α n` (`Digraph (DeBruijnVertex α n)`):

1. **Subset relationships (Figure 1)**:
   - Every `t`-identifying code is a `t`-dominating set
     (`Digraph.IsIdentifyingCode.isDistDominatingSet`) and a determining set
     (`isDeterminingSet_of_isIdentifyingCode`).
   - Every directed resolving set is a determining set
     (`isDeterminingSet_of_isDirectedResolvingSet`).
2. **Word and vertex operations (Section 2)**:
   - Setwise word concatenation `setWordConcat` (`S ⊕ T`), vertex prefix `deBruijnPrefix`
     (`x⁻`), vertex suffix `deBruijnSuffix` (`x⁺`), contiguous 0-indexed factor `wordSlice`
     (`w[a..b]`), single-coordinate modular shift `listShiftAt` and `deBruijnShiftAt`
     (`w^{(t, m)}`), and paper-level periodicity wrappers matching Section 2's strict, almost,
     minimal, and almost-minimal periodicity definitions.
   - Paper-specialized string lemmas.
3. **Walks, directed distance, and prefix-twin neighborhoods in `B(α, n)` (Section 3)**:
   - Exact characterization of existence of a directed walk of length `t ≤ n` from `x` to `y` in
     `deBruijnDigraph α n` by `x.val.drop t = y.val.take (n - t)`
     (`deBruijn_exists_walk_length_iff`), strong connectedness of `deBruijnDigraph α n`, and
     bounded walk characterization of `inBall t` (`mem_inBall_deBruijn_iff`).
   - Sharp prefix-sharing neighborhood equality `B_t^-(x) \ {x, y} = B_t^-(y) \ {x, y}` and
     `edist u x = edist u y` (`dist u x = dist u y`) for all `u ∉ ({x, y} : Set _)` whenever
     `deBruijnPrefix x = deBruijnPrefix y`, together with a concrete counterexample
     `not_samenbrhd_sdiff_singleton_fin_two` refuting the literal set difference
     `B_t^-(x) \ {x} = B_t^-(y) \ {y}` at `(d, n, t) = (2, 2, 1)`, `x = [0, 0]`, `y = [0, 1]`.

## Main declarations

- `isDeterminingSet_of_isIdentifyingCode`, `isDeterminingSet_of_isDirectedResolvingSet`
- `setWordConcat`, `deBruijnPrefix`, `deBruijnSuffix`, `deBruijnSnoc`, `deBruijnCons`,
  `wordSlice`, `listShiftAt`, `deBruijnShiftAt`
- `fineWilf_strict_of_periods`, `berstelBoasson_listShiftAt`, `not_isMinimalPeriodic_listShiftAt`,
  `not_hasWordPeriod_wordSlice_listShiftAt`, `dvd_and_hasWordPeriod_append_of_listShiftAt_wordSlice`
- `deBruijn_exists_walk_length_iff`, `isStronglyConnected_deBruijnDigraph`,
  `mem_inBall_deBruijn_iff`, `deBruijn_edist_eq_of_prefix_eq`, `deBruijn_dist_eq_of_prefix_eq`,
  `deBruijn_inBall_sdiff_pair_eq_of_prefix_eq`, `not_samenbrhd_sdiff_singleton_fin_two`

## Source correspondence

- `DirIDCodes_VHG_20170612.tex`:
  - Figure 1 (`\label{relatives}`, lines 75–95): `Digraph.IsIdentifyingCode.isDistDominatingSet`,
    `isDeterminingSet_of_isIdentifyingCode`, `isDeterminingSet_of_isDirectedResolvingSet`.
  - Section 2 definitions (lines 104–132): `DeBruijnVertex`, `deBruijnDigraph`, `setWordConcat`,
    `deBruijnPrefix`, `deBruijnSuffix`, `wordSlice`, `listShiftAt`, `deBruijnShiftAt`,
    `List.HasStrictPeriod`, `List.HasAlmostPeriod`, `List.IsMinimalPeriodic`,
    `List.IsAlmostMinimalPeriodic`.
  - Lemma 2.6 (`\label{MPL1}`, lines 136–138): `fineWilf_strict_of_periods`.
  - Lemma 2.7 (`\label{MPL2}`, lines 140–142): `berstelBoasson_listShiftAt`.
  - Lemma 2.8 (`\label{MPL3}`, lines 146–157): `not_isMinimalPeriodic_listShiftAt`.
  - Lemma 2.9 (`\label{L2.16}`, lines 161–166): `not_hasWordPeriod_wordSlice_listShiftAt`.
  - Lemma 2.10 (`\label{L8}`, lines 170–177):
    `dvd_and_hasWordPeriod_append_of_listShiftAt_wordSlice`.
  - Lemma 3.2 (`\label{lem:distance}`, line 193): `deBruijn_exists_walk_length_iff`,
    `mem_inBall_deBruijn_iff`.
  - Lemma 3.3 (`\label{lem:samenbrhd}`, line 195): `deBruijn_edist_eq_of_prefix_eq`,
    `deBruijn_dist_eq_of_prefix_eq`, `deBruijn_inBall_sdiff_pair_eq_of_prefix_eq`, and
    counterexample `not_samenbrhd_sdiff_singleton_fin_two`.

## Formalization notes

- Lemma 3.3 (`\label{lem:samenbrhd}`, line 195) writes `B_t^-(v) \ {v} = B_t^-(w) \ {w}` from
  `∀ u ∉ {v, w}, d(u, v) = d(u, w)`. When one of `v, w` has a directed path of length `≤ t` to the
  other (for instance `d = 2, n = 2, t = 1, x = 00, y = 01`, where `00 → 01` has length `1` while
  `d(01, 00) = 2`), `x ∈ B_t^-(y) \ {y}` whereas `x ∉ B_t^-(x) \ {x}`. Witnessed by
  `not_samenbrhd_sdiff_singleton_fin_two` and formalized with pair exclusion
  `B_t^-(x) \ {x, y} = B_t^-(y) \ {x, y}` (`deBruijn_inBall_sdiff_pair_eq_of_prefix_eq`), which is
  all that Theorem 3.5 and Theorem 4.6 require.
  See `Papers/arxiv_1412_5842/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_1412_5842

open Function Set

section SubsetRelationships

variable {V : Type*}

/-- Every `t`-identifying code of a digraph `D` is also a determining set of `D`
(Figure 1). -/
theorem isDeterminingSet_of_isIdentifyingCode {D : Digraph V} {t : ℕ} {S : Set V}
    (hS : D.IsIdentifyingCode t S) : D.IsDeterminingSet S :=
  Digraph.IsDeterminingSet.of_forall_inBall_inter_eq (t := t) fun _ _ heq ↦ hS.2 heq

/-- Every directed resolving set of a digraph `D` is also a determining set of `D`
(Figure 1). -/
theorem isDeterminingSet_of_isDirectedResolvingSet {D : Digraph V} {S : Set V}
    (hS : D.IsDirectedResolvingSet S) : D.IsDeterminingSet S :=
  Digraph.IsDeterminingSet.of_forall_edist_eq ((D.isDirectedResolvingSet_iff S).mp hS)

end SubsetRelationships

section SetWordConcat

/-- Setwise concatenation `S ⊕ T = {x ++ y | x ∈ S ∧ y ∈ T}` of sets of words over `α`. -/
def setWordConcat {α : Type*} (S T : Set (List α)) : Set (List α) :=
  Set.image2 (· ++ ·) S T

/-- Definitional unfolding of `setWordConcat`. -/
lemma setWordConcat_def {α : Type*} (S T : Set (List α)) :
    setWordConcat S T = Set.image2 (· ++ ·) S T := rfl

/-- Membership characterization for `setWordConcat`. -/
@[simp, grind =]
theorem mem_setWordConcat_iff {α : Type*} {S T : Set (List α)} {w : List α} :
    w ∈ setWordConcat S T ↔ ∃ x ∈ S, ∃ y ∈ T, x ++ y = w := Set.mem_image2

end SetWordConcat

section WordSlicesAndShifts

variable {α : Type*}

/-- The contiguous 0-indexed closed factor `w[a..b] = (w.drop a).take (b - a + 1)` corresponding
to the 1-indexed paper slice `w(a+1 : b+1)`. -/
def wordSlice (w : List α) (a b : ℕ) : List α :=
  (w.drop a).take (b - a + 1)

/-- Definitional unfolding of `wordSlice`. -/
lemma wordSlice_def (w : List α) (a b : ℕ) :
    wordSlice w a b = (w.drop a).take (b - a + 1) := rfl

/-- Length of `wordSlice w a b` when `a ≤ b < w.length`. -/
@[simp]
theorem length_wordSlice {w : List α} {a b : ℕ} (hab : a ≤ b) (hb : b < w.length) :
    (wordSlice w a b).length = b - a + 1 := by
  rw [wordSlice_def, List.length_take, List.length_drop]
  omega

/-- Indexing into `wordSlice w a b`. -/
@[simp]
theorem getElem_wordSlice (w : List α) (a b i : ℕ) (hi : i < (wordSlice w a b).length) :
    (wordSlice w a b)[i]'hi = w[a + i]'(by
      rw [wordSlice_def, List.length_take, List.length_drop] at hi; omega) := by
  simp only [wordSlice_def, List.getElem_take, List.getElem_drop]

/-- Single-letter additive perturbation `listShiftAt w k m`: adds `m` to entry `k` (0-indexed)
when `k < w.length`, leaving all other coordinates unchanged. Over `Fin d` (or `ZMod d`), this
realizes the paper's `w^{(k+1, m)}`. -/
def listShiftAt [Add α] (w : List α) (k : ℕ) (m : α) : List α :=
  if hk : k < w.length then w.set k (w[k]'hk + m) else w

/-- Definitional unfolding of `listShiftAt`. -/
lemma listShiftAt_def [Add α] (w : List α) (k : ℕ) (m : α) :
    listShiftAt w k m = if hk : k < w.length then w.set k (w[k]'hk + m) else w := rfl

/-- `listShiftAt` preserves word length. -/
@[simp]
theorem length_listShiftAt [Add α] (w : List α) (k : ℕ) (m : α) :
    (listShiftAt w k m).length = w.length := by
  rw [listShiftAt_def]
  split_ifs <;> simp

/-- When `k < w.length`, `listShiftAt w k m = w.set k (w[k] + m)`. -/
theorem listShiftAt_eq_set [Add α] {w : List α} {k : ℕ} (hk : k < w.length) (m : α) :
    listShiftAt w k m = w.set k (w[k]'hk + m) := by
  simp [listShiftAt_def, hk]

/-- Entry of `listShiftAt w k m` at index `k`. -/
@[simp]
theorem getElem_listShiftAt_self [Add α] {w : List α} {k : ℕ} (hk : k < w.length) (m : α) :
    (listShiftAt w k m)[k]'(by rw [length_listShiftAt]; exact hk) = w[k]'hk + m := by
  simp only [listShiftAt_eq_set hk, List.getElem_set_self]

/-- Entry of `listShiftAt w k m` away from index `k`. -/
theorem getElem_listShiftAt_ne [Add α] {w : List α} {k i : ℕ} (hi : i < w.length) (hne : i ≠ k)
    (m : α) :
    (listShiftAt w k m)[i]'(by rw [length_listShiftAt]; exact hi) = w[i]'hi := by
  by_cases hk : k < w.length
  · simp only [listShiftAt_eq_set hk]
    exact List.getElem_set_ne (Ne.symm hne) (by rw [List.length_set]; exact hi)
  · simp [listShiftAt_def, hk]

/-- Shifting by `0` in an `AddZeroClass` is the identity. -/
@[simp]
theorem listShiftAt_zero [AddZeroClass α] (w : List α) (k : ℕ) : listShiftAt w k 0 = w := by
  by_cases hk : k < w.length
  · rw [listShiftAt_eq_set hk, add_zero]
    apply List.ext_getElem List.length_set
    intro i hi _
    by_cases hik : i = k
    · subst hik; simp
    · exact List.getElem_set_ne (Ne.symm hik) _
  · simp [listShiftAt_def, hk]

/-- Composing two `listShiftAt` perturbations at the same index `k` adds the shifts. -/
theorem listShiftAt_listShiftAt [AddSemigroup α] (w : List α) (k : ℕ) (m₁ m₂ : α) :
    listShiftAt (listShiftAt w k m₁) k m₂ = listShiftAt w k (m₁ + m₂) := by
  by_cases hk : k < w.length
  · have hk' : k < (listShiftAt w k m₁).length := by rw [length_listShiftAt]; exact hk
    rw [listShiftAt_eq_set hk', getElem_listShiftAt_self hk, listShiftAt_eq_set hk,
      listShiftAt_eq_set hk, List.set_set, add_assoc]
  · simp [listShiftAt_def, hk]

/-- Over an additive group, every `w.set k a` (`k < w.length`) equals
`listShiftAt w k (-w[k] + a)`. -/
theorem set_eq_listShiftAt_sub [AddGroup α] {w : List α} {k : ℕ} (hk : k < w.length) (a : α) :
    w.set k a = listShiftAt w k (-w[k]'hk + a) := by
  rw [listShiftAt_eq_set hk, add_neg_cancel_left]

/-- **Lemma 2.6**: if `l₂ < l₁`, `l₁ + l₂ - Nat.gcd l₁ l₂ ≤ w.length`, and `w`
has strict or almost periods `l₁` and `l₂`, then `w` has strict period `Nat.gcd l₁ l₂`. -/
theorem fineWilf_strict_of_periods {l₁ l₂ : ℕ} {w : List α} (hlt : l₂ < l₁)
    (hlen : l₁ + l₂ - Nat.gcd l₁ l₂ ≤ w.length)
    (hw₁ : w.HasStrictPeriod l₁ ∨ w.HasAlmostPeriod l₁)
    (hw₂ : w.HasStrictPeriod l₂ ∨ w.HasAlmostPeriod l₂) :
    w.HasStrictPeriod (Nat.gcd l₁ l₂) := by
  have hl₂ : 0 < l₂ := hw₂.elim (fun h ↦ h.1) (fun h ↦ h.1)
  have hp₁ : w.HasWordPeriod l₁ := hw₁.elim (fun h ↦ h.2.2) (fun h ↦ h.2.2)
  have hp₂ : w.HasWordPeriod l₂ := hw₂.elim (fun h ↦ h.2.2) (fun h ↦ h.2.2)
  exact hp₁.gcd_strict hl₂ hlt hp₂ hlen

/-- **Lemma 2.7 (`\label{MPL2}`, Berstel–Boasson in `listShiftAt` form)**: over an additive
group `α`, if `l₂ ≤ l₁`, `l₁ + l₂ ≤ w.length`, `w` has strict or almost period `l₁`,
`k < w.length`, and `listShiftAt w k m` has strict period `l₂`, then there exists `m' : α` such
that `listShiftAt w k m'` has strict period `Nat.gcd l₁ l₂`. -/
theorem berstelBoasson_listShiftAt [AddGroup α] {l₁ l₂ : ℕ} {w : List α}
    (hle : l₂ ≤ l₁) (hlen : l₁ + l₂ ≤ w.length)
    (hw₁ : w.HasStrictPeriod l₁ ∨ w.HasAlmostPeriod l₁) {k : ℕ} (hk : k < w.length) {m : α}
    (hw₂ : (listShiftAt w k m).HasStrictPeriod l₂) :
    ∃ m' : α, (listShiftAt w k m').HasStrictPeriod (Nat.gcd l₁ l₂) := by
  have hl₂ : 0 < l₂ := hw₂.1
  have hp₁ : w.HasWordPeriod l₁ := hw₁.elim (fun h ↦ h.2.2) (fun h ↦ h.2.2)
  rcases eq_or_lt_of_le hle with rfl | hlt
  · refine ⟨0, ?_⟩
    rw [Nat.gcd_self, listShiftAt_zero]
    exact ⟨hl₂, by omega, hp₁⟩
  · refine ⟨m, ?_⟩
    rw [listShiftAt_eq_set hk] at hw₂ ⊢
    exact hp₁.hasStrictPeriod_gcd_set_of_lt hl₂ hlt hlen hk hw₂.2.2

/-- **Lemma 2.8**: over an additive group `α`, if `w` is minimally `l₁`-periodic
or almost minimally `l₁`-periodic, `m ≠ 0`, `k < w.length` with `k + l₁ < w.length ∨ l₁ ≤ k`,
`0 < l₂`, `l₂ ≤ l₁`, and `l₁ + l₂ ≤ w.length`, then `listShiftAt w k m` is not minimally
`l₂`-periodic. -/
theorem not_isMinimalPeriodic_listShiftAt [AddGroup α] {l₁ l₂ : ℕ} {w : List α}
    (hw : w.IsMinimalPeriodic l₁ ∨ w.IsAlmostMinimalPeriodic l₁)
    {k : ℕ} (hk : k < w.length) (hk_side : k + l₁ < w.length ∨ l₁ ≤ k)
    {m : α} (hm : m ≠ 0) (hl₂ : 0 < l₂)
    (hle : l₂ ≤ l₁) (hlen : l₁ + l₂ ≤ w.length) :
    ¬ (listShiftAt w k m).IsMinimalPeriodic l₂ := by
  rw [listShiftAt_eq_set hk]
  have hne : w[k]'hk + m ≠ w[k]'hk := fun heq ↦ hm (add_left_cancel (heq.trans (add_zero _).symm))
  exact List.not_isMinimalPeriodic_set_of_ne hw hk hk_side hne hl₂ hle hlen

/-- **Lemma 2.9**: over an additive group `α`, if `w` has strict period `l₁`,
`m ≠ 0`, `i ≤ k ≤ j < w.length` with `i + l₁ ≤ k ∨ k + l₁ ≤ j`, and `0 < l₂ ≤ l₁` with
`l₁ + l₂ ≤ j - i + 1`, then `wordSlice (listShiftAt w k m) i j` does not have word period `l₂`. -/
theorem not_hasWordPeriod_wordSlice_listShiftAt [AddGroup α] {l₁ l₂ : ℕ} {w : List α}
    (hw : w.HasStrictPeriod l₁)
    {i j k : ℕ} (hik : i ≤ k) (hkj : k ≤ j) (hj : j < w.length)
    (hk_side : i + l₁ ≤ k ∨ k + l₁ ≤ j) {m : α} (hm : m ≠ 0)
    (hl₂ : 0 < l₂) (hle : l₂ ≤ l₁) (hlen : l₁ + l₂ ≤ j - i + 1) :
    ¬ (wordSlice (listShiftAt w k m) i j).HasWordPeriod l₂ := by
  have hk : k < w.length := by omega
  rw [wordSlice_def, listShiftAt_eq_set hk]
  have hne : w[k]'hk + m ≠ w[k]'hk := fun heq ↦ hm (add_left_cancel (heq.trans (add_zero _).symm))
  exact hw.2.2.not_hasWordPeriod_slice_set hw.1 hik hkj hj hk_side hne hl₂ hle hlen

private lemma dvd_and_hasWordPeriod_append_of_set_slice {t l : ℕ} {u : List α}
    (ht : 0 < t) (hl0 : 0 < l) (hlt : l < t) (hul : u.length = 2 * t)
    (hu : u.HasWordPeriod t) (a : α)
    (hmin : (((u.set (t - 1) a).drop (t - l)).take (t + l - 1)).IsMinimalPeriodic l) :
    l ∣ t ∧
      ((((u.set (t - 1) a).drop (t - l)).take (t + l - 1)) ++ [a]).HasWordPeriod l := by
  let u' := ((u.set (t - 1) a).drop (t - l)).take (t + l - 1)
  have hu'_len : u'.length = t + l - 1 := by
    rw [List.length_take, List.length_drop, List.length_set, hul]; omega
  let U := (u.set (t - 1) a).set (2 * t - 1) a
  have hU_len : U.length = 2 * t := by simp [U, List.length_set, hul]
  have hU_per : U.HasWordPeriod t := by
    rw [List.hasWordPeriod_iff]
    intro i hi
    rw [hU_len] at hi
    by_cases hi_t : i = t - 1
    · subst hi_t
      have hidx : (t - 1) + t = 2 * t - 1 := by omega
      have h1 : U[(t - 1) + t]'(by rw [hU_len]; exact hi) = a := by
        simp only [hidx]
        exact List.getElem_set_self (by rw [hU_len]; omega)
      have h2 : U[t - 1]'(by rw [hU_len]; omega) = a := by
        have hne : 2 * t - 1 ≠ t - 1 := by omega
        have ha1 : U[t - 1]'(by rw [hU_len]; omega) =
            (u.set (t - 1) a)[t - 1]'(by rw [List.length_set, hul]; omega) :=
          List.getElem_set_ne hne (by rw [hU_len]; omega)
        have ha2 : (u.set (t - 1) a)[t - 1]'(by rw [List.length_set, hul]; omega) = a :=
          List.getElem_set_self (by rw [List.length_set, hul]; omega)
        exact ha1.trans ha2
      exact h1.trans h2.symm
    · have hi_ne1 : t - 1 ≠ i := Ne.symm hi_t
      have hi_ne2 : 2 * t - 1 ≠ i := by omega
      have hit_ne1 : t - 1 ≠ i + t := by omega
      have hit_ne2 : 2 * t - 1 ≠ i + t := by omega
      have hs_left : U[i + t]'(by rw [hU_len]; exact hi) = u[i + t]'(by omega) := by
        have h1 : U[i + t]'(by rw [hU_len]; exact hi) =
            (u.set (t - 1) a)[i + t]'(by rw [List.length_set, hul]; omega) :=
          List.getElem_set_ne hit_ne2 (by rw [hU_len]; exact hi)
        have h2 : (u.set (t - 1) a)[i + t]'(by rw [List.length_set, hul]; omega) =
            u[i + t]'(by omega) :=
          List.getElem_set_ne hit_ne1 (by rw [List.length_set, hul]; omega)
        exact h1.trans h2
      have hs_right : U[i]'(by rw [hU_len]; omega) = u[i]'(by omega) := by
        have h1 : U[i]'(by rw [hU_len]; omega) =
            (u.set (t - 1) a)[i]'(by rw [List.length_set, hul]; omega) :=
          List.getElem_set_ne hi_ne2 (by rw [hU_len]; omega)
        have h2 : (u.set (t - 1) a)[i]'(by rw [List.length_set, hul]; omega) = u[i]'(by omega) :=
          List.getElem_set_ne hi_ne1 (by rw [List.length_set, hul]; omega)
        exact h1.trans h2
      exact hs_left.trans (((List.hasWordPeriod_iff.mp hu) i (by omega)).trans hs_right.symm)
  have hu'_eq_U : u' = (U.drop (t - l)).take (t + l - 1) := by
    refine List.ext_getElem ?_ fun j hj1 hj2 ↦ ?_
    · rw [hu'_len, List.length_take, List.length_drop, hU_len]; omega
    · rw [hu'_len] at hj1
      simp only [u', U, List.getElem_take, List.getElem_drop]
      have hne : 2 * t - 1 ≠ (t - l) + j := by omega
      exact (List.getElem_set_ne hne (by rw [List.length_set, List.length_set, hul]; omega)).symm
  have hu'_per_t : u'.HasWordPeriod t := by
    rw [hu'_eq_U]
    exact (hU_per.drop (t - l)).take (t + l - 1)
  have hu'_per_l : u'.HasWordPeriod l := hmin.hasWordPeriod
  have hg_pos : 0 < Nat.gcd t l := Nat.gcd_pos_of_pos_left l ht
  have hlen_fw : t + l - Nat.gcd t l ≤ u'.length := by
    rw [hu'_len]; omega
  have hu'_gcd : u'.HasWordPeriod (Nat.gcd t l) := hu'_per_t.gcd ht hl0 hu'_per_l hlen_fw
  have hg_le : Nat.gcd t l ≤ l := Nat.le_of_dvd hl0 (Nat.gcd_dvd_right t l)
  have hdvd : l ∣ t := by
    by_cases hlt_g : Nat.gcd t l < l
    · exact absurd hu'_gcd (hmin.2 (Nat.gcd t l) hg_pos hlt_g)
    · have heq : Nat.gcd t l = l := le_antisymm hg_le (Nat.le_of_not_lt hlt_g)
      rw [← heq]
      exact Nat.gcd_dvd_left t l
  refine ⟨hdvd, ?_⟩
  rw [List.hasWordPeriod_iff]
  intro j hj
  rw [List.length_append, List.length_singleton, hu'_len] at hj
  by_cases hj_last : j + l < u'.length
  · have hj_lt : j < u'.length := by rw [hu'_len] at hj_last ⊢; omega
    rw [List.getElem_append_left hj_last, List.getElem_append_left hj_lt]
    exact (List.hasWordPeriod_iff.mp hu'_per_l) j hj_last
  · have hj_eq : j = t - 1 := by rw [hu'_len] at hj_last; omega
    subst hj_eq
    have hjt_lt : t - 1 < u'.length := by rw [hu'_len]; omega
    have hlen_le : u'.length ≤ t - 1 + l := by rw [hu'_len]; omega
    rw [List.getElem_append_left hjt_lt, List.getElem_append_right hlen_le]
    simp only [hu'_len, show t - 1 + l - (t + l - 1) = 0 by omega, List.getElem_cons_zero]
    have hl_lt_u' : l - 1 < u'.length := by rw [hu'_len]; omega
    have hmod : (t - 1) % l = (l - 1) % l := by
      obtain ⟨q, hq⟩ := hdvd
      have hq1 : 1 ≤ q := by rcases q with _ | q <;> [omega; omega]
      have hsub : t - 1 = (l - 1) + (q - 1) * l := by
        rw [hq, mul_comm l q, Nat.sub_one_mul]
        have hle_q : l ≤ q * l := Nat.le_mul_of_pos_left l hq1
        omega
      rw [hsub, Nat.add_mul_mod_self_right]
    have hu'_mod1 := hu'_per_l.getElem_eq_getElem_mod hl0 (t - 1) hjt_lt
    have hu'_mod2 := hu'_per_l.getElem_eq_getElem_mod hl0 (l - 1) hl_lt_u'
    have hu'_l : u'[l - 1]'hl_lt_u' = a := by
      simp only [u', List.getElem_take, List.getElem_drop]
      have hidx : (t - l) + (l - 1) = t - 1 := by omega
      simp only [hidx]
      exact List.getElem_set_self (by rw [List.length_set, hul]; omega)
    have hidx_eq : u'[(t - 1) % l]'(lt_of_le_of_lt (Nat.mod_le (t - 1) l) hjt_lt) =
        u'[(l - 1) % l]'(lt_of_le_of_lt (Nat.mod_le (l - 1) l) hl_lt_u') := by
      congr 1
    exact (hu'_mod1.trans (hidx_eq.trans hu'_mod2.symm)).trans hu'_l |>.symm

/-- **Lemma 2.10**: if `u` has length `2 * t` and strict period `t`, `0 < l < t`,
and `u' := wordSlice (listShiftAt u (t - 1) m) (t - l) (2 * t - 2)` is minimally `l`-periodic,
then `l ∣ t` and `u' ++ [u[2 * t - 1] + m]` has strict period `l`. -/
theorem dvd_and_hasWordPeriod_append_of_listShiftAt_wordSlice [Add α] {t l : ℕ} {u : List α}
    (hl0 : 0 < l) (hlt : l < t) (hul : u.length = 2 * t)
    (hu : u.HasStrictPeriod t) (m : α)
    (hmin : (wordSlice (listShiftAt u (t - 1) m) (t - l) (2 * t - 2)).IsMinimalPeriodic l) :
    l ∣ t ∧
      ((wordSlice (listShiftAt u (t - 1) m) (t - l) (2 * t - 2)) ++
        [u[2 * t - 1]'(by omega) + m]).HasStrictPeriod l := by
  have ht : 0 < t := by omega
  have ht_lt : t - 1 < u.length := by omega
  have heq_end : u[2 * t - 1]'(by omega) = u[t - 1]'ht_lt := by
    have hidx : (t - 1) + t = 2 * t - 1 := by omega
    simpa only [hidx] using (List.hasWordPeriod_iff.mp hu.2.2) (t - 1) (by omega)
  have hslice_eq : wordSlice (listShiftAt u (t - 1) m) (t - l) (2 * t - 2) =
      ((u.set (t - 1) (u[t - 1]'ht_lt + m)).drop (t - l)).take (t + l - 1) := by
    rw [wordSlice_def, listShiftAt_eq_set ht_lt]
    congr 1
    omega
  rw [hslice_eq] at hmin
  obtain ⟨hdvd, hper⟩ := dvd_and_hasWordPeriod_append_of_set_slice ht hl0 hlt hul hu.2.2
    (u[t - 1]'ht_lt + m) hmin
  refine ⟨hdvd, hl0, ?_, ?_⟩
  · rw [List.length_append, List.length_singleton, hslice_eq, List.length_take, List.length_drop,
      List.length_set, hul]
    omega
  · rwa [hslice_eq, heq_end]

end WordSlicesAndShifts

section DeBruijnWordOpsAndDistances

variable {α : Type*}

/-- The length-`(n - 1)` prefix `x⁻` of a de Bruijn vertex `x : DeBruijnVertex α n`. -/
def deBruijnPrefix {n : ℕ} (x : DeBruijnVertex α n) : DeBruijnVertex α (n - 1) :=
  DeBruijnVertex.mk (x.val.take (n - 1)) (by rw [List.length_take, x.length_val]; omega)

@[simp, grind =]
theorem val_deBruijnPrefix {n : ℕ} (x : DeBruijnVertex α n) :
    (deBruijnPrefix x).val = x.val.take (n - 1) := rfl

/-- The length-`(n - 1)` suffix `x⁺` of a de Bruijn vertex `x : DeBruijnVertex α n`. -/
def deBruijnSuffix {n : ℕ} (x : DeBruijnVertex α n) : DeBruijnVertex α (n - 1) :=
  DeBruijnVertex.mk (x.val.drop 1) (by rw [List.length_drop, x.length_val])

@[simp, grind =]
theorem val_deBruijnSuffix {n : ℕ} (x : DeBruijnVertex α n) :
    (deBruijnSuffix x).val = x.val.drop 1 := rfl

/-- Appending a single letter `a : α` to the right of `w : DeBruijnVertex α n` (`w ⊕ a`). -/
def deBruijnSnoc {n : ℕ} (w : DeBruijnVertex α n) (a : α) : DeBruijnVertex α (n + 1) :=
  DeBruijnVertex.mk (w.val ++ [a]) (by simp [w.length_val])

@[simp, grind =]
theorem val_deBruijnSnoc {n : ℕ} (w : DeBruijnVertex α n) (a : α) :
    (deBruijnSnoc w a).val = w.val ++ [a] := rfl

/-- Prepending a single letter `a : α` to the left of `w : DeBruijnVertex α n` (`a ⊕ w`). -/
def deBruijnCons {n : ℕ} (a : α) (w : DeBruijnVertex α n) : DeBruijnVertex α (n + 1) :=
  DeBruijnVertex.mk (a :: w.val) (by simp [w.length_val])

@[simp, grind =]
theorem val_deBruijnCons {n : ℕ} (a : α) (w : DeBruijnVertex α n) :
    (deBruijnCons a w).val = a :: w.val := rfl

@[simp]
theorem deBruijnPrefix_snoc {n : ℕ} (w : DeBruijnVertex α n) (a : α) :
    deBruijnPrefix (deBruijnSnoc w a) = w := by
  ext1
  simp [val_deBruijnPrefix, val_deBruijnSnoc, List.take_left' w.length_val]

@[simp]
theorem deBruijnSuffix_cons {n : ℕ} (a : α) (w : DeBruijnVertex α n) :
    deBruijnSuffix (deBruijnCons a w) = w := by
  ext1
  simp [val_deBruijnSuffix, val_deBruijnCons]

/-- Every vertex `x : DeBruijnVertex α (n + 1)` decomposes uniquely as
`deBruijnSnoc (deBruijnPrefix x) a` where `a` is its last letter. -/
theorem deBruijnEq_snoc_prefix {n : ℕ} (x : DeBruijnVertex α (n + 1)) :
    x = deBruijnSnoc (deBruijnPrefix x) (x.val[n]'(by rw [x.length_val]; omega)) := by
  ext1
  simp only [val_deBruijnSnoc, val_deBruijnPrefix, Nat.add_sub_cancel]
  have hsplit := (List.take_append_drop n x.val).symm
  have hdrop : x.val.drop n = [x.val[n]'(by rw [x.length_val]; omega)] := by
    rw [List.drop_eq_getElem_cons (by rw [x.length_val]; omega)]
    have hnil : x.val.drop (n + 1) = [] := List.drop_eq_nil_of_le (by rw [x.length_val])
    rw [hnil]
  exact hsplit.trans (congrArg (x.val.take n ++ ·) hdrop)

/-- Single-coordinate perturbation `x^{(k+1, m)}` on `DeBruijnVertex α n` (`0`-indexed `k`). -/
def deBruijnShiftAt [Add α] {n : ℕ} (x : DeBruijnVertex α n) (k : ℕ) (m : α) :
    DeBruijnVertex α n :=
  DeBruijnVertex.mk (listShiftAt x.val k m) (by rw [length_listShiftAt, x.length_val])

@[simp, grind =]
theorem val_deBruijnShiftAt [Add α] {n : ℕ} (x : DeBruijnVertex α n) (k : ℕ) (m : α) :
    (deBruijnShiftAt x k m).val = listShiftAt x.val k m := rfl

private lemma arrowWalk_to_isDeBruijnWalk {n : ℕ} :
    ∀ {u v : DeBruijnVertex α n} (p : TauCeti.ArrowWalk (deBruijnDigraph α n).AdjHom u v),
      ∃ W : List (DeBruijnVertex α n),
        IsDeBruijnWalk p.length W ∧ W.head? = some u ∧ W.getLast? = some v
  | u, _, .nil _ => ⟨[u], ⟨rfl, List.IsChain.singleton u⟩, rfl, rfl⟩
  | u, _, @Quiver.Path.cons _ _ _ v w q e => by
    obtain ⟨W, ⟨hlen, hchain⟩, hhead, hlast⟩ := arrowWalk_to_isDeBruijnWalk q
    have hW_ne : W ≠ [] := by intro h; simp [h] at hhead
    refine ⟨W ++ [w], ⟨?_, ?_⟩, ?_, List.getLast?_concat⟩
    · simp only [List.length_append, List.length_singleton]
      exact congrArg (· + 1) hlen
    · rw [List.isChain_append]
      refine ⟨hchain, List.IsChain.singleton w, fun x hx y hy ↦ ?_⟩
      rw [Option.mem_def] at hx hy
      have hxv : x = v := Option.some.inj (hx.symm.trans hlast)
      have hyw : y = w := by simpa using hy.symm
      subst hxv hyw
      exact e.down
    · rwa [List.head?_append_of_ne_nil _ hW_ne]

private lemma isDeBruijnWalk_to_arrowWalk {n : ℕ} :
    ∀ {m : ℕ} (W : List (DeBruijnVertex α n)),
      IsDeBruijnWalk m W →
      ∀ {u v : DeBruijnVertex α n}, W.head? = some u → W.getLast? = some v →
        ∃ p : TauCeti.ArrowWalk (deBruijnDigraph α n).AdjHom u v, p.length = m
  | 0, W, ⟨hlen, _⟩, u, v, hhead, hlast => by
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead hlast
    exact ⟨TauCeti.ArrowWalk.nil x, rfl⟩
  | m + 1, W, ⟨hlen, hchain⟩, u, v, hhead, hlast => by
    have hW_ne : W ≠ [] := by intro h; simp [h] at hlen
    have hW'_len : W.dropLast.length = m + 1 := by
      rw [List.length_dropLast]; omega
    have hW'_ne : W.dropLast ≠ [] := by intro h; simp [h] at hW'_len
    have hlast_val : W.getLast hW_ne = v :=
      Option.some.inj ((List.getLast?_eq_some_getLast hW_ne).symm.trans hlast)
    have hsplit : W = W.dropLast ++ [v] := by
      rw [← hlast_val, List.dropLast_append_getLast hW_ne]
    rw [hsplit] at hchain hhead
    rw [List.isChain_append] at hchain
    obtain ⟨hchain', _, hlink⟩ := hchain
    let y := W.dropLast.getLast hW'_ne
    have hy_last : W.dropLast.getLast? = some y := List.getLast?_eq_some_getLast hW'_ne
    have hyv : DeBruijnAdj y v := hlink y hy_last v rfl
    have hhead' : W.dropLast.head? = some u := by
      rwa [List.head?_append_of_ne_nil _ hW'_ne] at hhead
    obtain ⟨q, hq_len⟩ := isDeBruijnWalk_to_arrowWalk W.dropLast ⟨hW'_len, hchain'⟩ hhead' hy_last
    exact ⟨q.cons ⟨hyv⟩, congrArg (· + 1) hq_len⟩

/-- **Sliding-window walk existence in `deBruijnDigraph α n`**: for `1 ≤ n` and any `m : ℕ`,
there is a directed walk of exact length `m` from `x` to `y` in `deBruijnDigraph α n` if and only
if there exists a word `w : List α` of length `n + m` with prefix `x.val` and suffix `y.val`. -/
theorem deBruijn_exists_walk_iff_exists_word {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    (x y : DeBruijnVertex α n) :
    (∃ p : TauCeti.ArrowWalk (deBruijnDigraph α n).AdjHom x y, p.length = m) ↔
      ∃ w : List α, w.length = n + m ∧ w.take n = x.val ∧ w.drop m = y.val := by
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨W, hW, hhead, hlast⟩ := arrowWalk_to_isDeBruijnWalk p
    let w := (List.deBruijnWalkEquiv α hn p.length).symm ⟨W, hW⟩
    refine ⟨w.1, w.2, ?_, ?_⟩
    · have h0 := List.drop_take_deBruijnVerticesToWord hn W hW.2 0 (by rw [hW.1]; omega)
      simp only [List.drop_zero] at h0
      have hW0 : W[0]'(by rw [hW.1]; omega) = x := by
        rcases W with _ | ⟨u, rest⟩
        · simp at hhead
        · simp only [List.head?_cons, Option.some.injEq] at hhead
          simp [hhead]
      simpa [w, List.deBruijnWalkEquiv_symm_apply_val, hW0] using h0
    · have hm := List.drop_take_deBruijnVerticesToWord hn W hW.2 p.length (by rw [hW.1]; omega)
      have hw_len : w.1.length = n + p.length := w.2
      have htake_all : (w.1.drop p.length).take n = w.1.drop p.length :=
        List.take_of_length_le (by rw [List.length_drop, hw_len]; omega)
      have hne : W ≠ [] := by intro h; simp [h] at hhead
      have hget : W.getLast hne = W[W.length - 1]'(by rw [hW.1]; omega) :=
        List.getLast_eq_getElem hne
      have hidx : W.length - 1 = p.length := by rw [hW.1]; omega
      have hy : W.getLast hne = y :=
        Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hlast)
      have hWm : W[p.length]'(by rw [hW.1]; omega) = y := by
        have hget' : W[W.length - 1]'(by rw [hW.1]; omega) =
            W[p.length]'(by rw [hW.1]; omega) := by
          congr 1
        exact hget'.symm.trans (hget.symm.trans hy)
      have hm' : (w.1.drop p.length).take n =
          DeBruijnVertex.val (W[p.length]'(by rw [hW.1]; omega)) := by
        simpa only [w, List.deBruijnWalkEquiv_symm_apply_val] using hm
      exact htake_all.symm.trans (hm'.trans (congrArg DeBruijnVertex.val hWm))
  · rintro ⟨w, hw_len, htake, hdrop⟩
    let W := List.deBruijnWalkEquiv α hn m ⟨w, hw_len⟩
    have hW_len : W.1.length = m + 1 := W.2.1
    have hhead : W.1.head? = some x := by
      have hne : W.1 ≠ [] := by intro h; simp [h] at hW_len
      rw [List.head?_eq_some_head hne, Option.some.injEq, List.head_eq_getElem_zero hne]
      ext1
      simpa [W, List.deBruijnWalkEquiv_apply_val] using htake
    have hlast : W.1.getLast? = some y := by
      have hne : W.1 ≠ [] := by intro h; simp [h] at hW_len
      rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem hne]
      ext1
      have hget : (W.1[W.1.length - 1]'(by omega)).val = (w.drop (W.1.length - 1)).take n := by
        simp only [W, List.deBruijnWalkEquiv_apply_val, List.getElem_wordToDeBruijnVertices]
      have hidx : W.1.length - 1 = m := by omega
      rw [hget, hidx, List.take_of_length_le (by rw [List.length_drop, hw_len]; omega)]
      exact hdrop
    exact isDeBruijnWalk_to_arrowWalk W.1 W.2 hhead hlast

/-- **Lemma 3.2**: in `deBruijnDigraph α n`, for every `t ≤ n`, there is
a directed walk of length `t` from `x` to `y` if and only if the rightmost `n - t` letters of `x`
equal the leftmost `n - t` letters of `y` (`x.val.drop t = y.val.take (n - t)`). -/
theorem deBruijn_exists_walk_length_iff {n t : ℕ} (ht : t ≤ n)
    (x y : DeBruijnVertex α n) :
    (∃ p : TauCeti.ArrowWalk (deBruijnDigraph α n).AdjHom x y, p.length = t) ↔
      x.val.drop t = y.val.take (n - t) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have ht0 : t = 0 := by omega
    subst ht0
    have hx0 : x.val = [] := List.eq_nil_of_length_eq_zero x.length_val
    have hy0 : y.val = [] := List.eq_nil_of_length_eq_zero y.length_val
    have hxy : x = y := DeBruijnVertex.ext (hx0.trans hy0.symm)
    subst hxy
    exact ⟨fun _ ↦ by simp [hx0], fun _ ↦ ⟨TauCeti.ArrowWalk.nil x, rfl⟩⟩
  · rw [deBruijn_exists_walk_iff_exists_word hn_pos t x y]
    constructor
    · rintro ⟨w, hw_len, htake, hdrop⟩
      calc x.val.drop t = (w.take n).drop t := by rw [← htake]
        _ = (w.drop t).take (n - t) := List.drop_take
        _ = y.val.take (n - t) := by rw [hdrop]
    · intro hoverlap
      refine ⟨x.val ++ y.val.drop (n - t), ?_, ?_, ?_⟩
      · simp only [List.length_append, x.length_val, List.length_drop, y.length_val]
        omega
      · exact List.take_left' x.length_val
      · have hx_split : x.val = x.val.take t ++ x.val.drop t :=
          (List.take_append_drop t x.val).symm
        have hy_split : y.val = y.val.take (n - t) ++ y.val.drop (n - t) :=
          (List.take_append_drop (n - t) y.val).symm
        have hxt_len : (x.val.take t).length = t :=
          List.length_take_of_le (by rw [x.length_val]; exact ht)
        calc (x.val ++ y.val.drop (n - t)).drop t
            = (x.val.take t ++ (x.val.drop t ++ y.val.drop (n - t))).drop t := by
              conv_lhs => rw [hx_split, List.append_assoc]
          _ = x.val.drop t ++ y.val.drop (n - t) := List.drop_left' hxt_len
          _ = y.val.take (n - t) ++ y.val.drop (n - t) := by rw [hoverlap]
          _ = y.val := hy_split.symm

/-- Every directed de Bruijn digraph `deBruijnDigraph α n` is strongly connected, with directed
diameter at most `n` (`∀ x y, edist x y ≤ n`). -/
theorem deBruijn_edist_le_dim (n : ℕ) (x y : DeBruijnVertex α n) :
    (deBruijnDigraph α n).edist x y ≤ n := by
  have hwalk : ∃ p : TauCeti.ArrowWalk (deBruijnDigraph α n).AdjHom x y, p.length = n := by
    rw [deBruijn_exists_walk_length_iff le_rfl]
    simp [x.length_val]
  obtain ⟨p, hp⟩ := hwalk
  exact (Digraph.edist_le_length p).trans_eq (congrArg Nat.cast hp)

/-- Every directed de Bruijn digraph `deBruijnDigraph α n` is strongly connected. -/
theorem isStronglyConnected_deBruijnDigraph (n : ℕ) :
    (deBruijnDigraph α n).IsStronglyConnected := fun x y ↦
  Digraph.edist_ne_top_iff_reflTransGen.mp
    (ne_top_of_le_ne_top (ENat.natCast_ne_top n) (deBruijn_edist_le_dim n x y))

/-- Membership characterization for closed `t`-in-balls (`t ≤ n`) in `deBruijnDigraph α n`:
`u ∈ (deBruijnDigraph α n).inBall t v` iff `u.val.drop s = v.val.take (n - s)` for some `s ≤ t`. -/
theorem mem_inBall_deBruijn_iff {n t : ℕ} (ht : t ≤ n) (u v : DeBruijnVertex α n) :
    u ∈ (deBruijnDigraph α n).inBall t v ↔
      ∃ s ≤ t, u.val.drop s = v.val.take (n - s) := by
  rw [Digraph.mem_inBall_iff, Digraph.edist_le_iff_exists_arrowWalk]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p.length, hp, (deBruijn_exists_walk_length_iff (hp.trans ht) u v).mp ⟨p, rfl⟩⟩
  · rintro ⟨s, hst, hs⟩
    obtain ⟨p, hp⟩ := (deBruijn_exists_walk_length_iff (hst.trans ht) u v).mpr hs
    exact ⟨p, hp.le.trans hst⟩

/-- **Lemma 3.3 (`\label{lem:samenbrhd}`, distance equality)**: in `deBruijnDigraph α n`, if
`x` and `y` have the same prefix (`deBruijnPrefix x = deBruijnPrefix y`), then for every vertex
`u` with `u ≠ x` and `u ≠ y`, `(deBruijnDigraph α n).edist u x = (deBruijnDigraph α n).edist u y`.
-/
theorem deBruijn_edist_eq_of_prefix_eq {n : ℕ} {x y : DeBruijnVertex α n}
    (hpref : deBruijnPrefix x = deBruijnPrefix y) {u : DeBruijnVertex α n}
    (hux : u ≠ x) (huy : u ≠ y) :
    (deBruijnDigraph α n).edist u x = (deBruijnDigraph α n).edist u y := by
  have hpref_val : x.val.take (n - 1) = y.val.take (n - 1) := congrArg DeBruijnVertex.val hpref
  have hle : ∀ {a b : DeBruijnVertex α n},
      a.val.take (n - 1) = b.val.take (n - 1) → u ≠ a →
      (deBruijnDigraph α n).edist u b ≤ (deBruijnDigraph α n).edist u a := by
    intro a b hab hua
    have hfin : (deBruijnDigraph α n).edist u a ≤ n := deBruijn_edist_le_dim n u a
    lift (deBruijnDigraph α n).edist u a to ℕ using
      ne_top_of_le_ne_top (ENat.natCast_ne_top n) hfin with s hs
    have hs_le : s ≤ n := Nat.cast_le.mp hfin
    obtain ⟨p, hp⟩ := (Digraph.edist_le_iff_exists_arrowWalk (n := s)).mp hs.symm.le
    have hp_pos : 1 ≤ p.length := by
      by_contra h0
      have hp0 : p.length = 0 := by omega
      exact hua (@Quiver.Path.eq_of_length_zero _ ⟨(deBruijnDigraph α n).AdjHom⟩ u a p hp0)
    have hoverlap_a : u.val.drop p.length = a.val.take (n - p.length) :=
      (deBruijn_exists_walk_length_iff (hp.trans hs_le) u a).mp ⟨p, rfl⟩
    have hoverlap_b : u.val.drop p.length = b.val.take (n - p.length) := by
      rw [hoverlap_a]
      have hmin : n - p.length ≤ n - 1 := by omega
      calc a.val.take (n - p.length) = (a.val.take (n - 1)).take (n - p.length) := by
            rw [List.take_take, Nat.min_eq_left hmin]
        _ = (b.val.take (n - 1)).take (n - p.length) := by rw [hab]
        _ = b.val.take (n - p.length) := by rw [List.take_take, Nat.min_eq_left hmin]
    obtain ⟨q, hq⟩ := (deBruijn_exists_walk_length_iff (hp.trans hs_le) u b).mpr hoverlap_b
    exact (Digraph.edist_le_length q).trans (Nat.cast_le.mpr (hq.le.trans hp))
  exact le_antisymm (hle hpref_val.symm huy) (hle hpref_val hux)

/-- Finite-distance form of Lemma 3.3. -/
theorem deBruijn_dist_eq_of_prefix_eq {n : ℕ} {x y : DeBruijnVertex α n}
    (hpref : deBruijnPrefix x = deBruijnPrefix y) {u : DeBruijnVertex α n}
    (hux : u ≠ x) (huy : u ≠ y) :
    (deBruijnDigraph α n).dist u x = (deBruijnDigraph α n).dist u y := by
  have hsc := isStronglyConnected_deBruijnDigraph (α := α) n
  exact Nat.cast_injective (R := ℕ∞)
    ((hsc.natCast_dist_eq_edist u x).trans
      ((deBruijn_edist_eq_of_prefix_eq hpref hux huy).trans
        (hsc.natCast_dist_eq_edist u y).symm))

/-- **Lemma 3.3 (`\label{lem:samenbrhd}`, sharp repaired neighborhood form)**: in
`deBruijnDigraph α n`, if `deBruijnPrefix x = deBruijnPrefix y`, then for every radius `t : ℕ`,
`B_t^-(x) \ {x, y} = B_t^-(y) \ {x, y}`. -/
theorem deBruijn_inBall_sdiff_pair_eq_of_prefix_eq {n : ℕ} {x y : DeBruijnVertex α n}
    (hpref : deBruijnPrefix x = deBruijnPrefix y) (t : ℕ) :
    (deBruijnDigraph α n).inBall t x \ ({x, y} : Set (DeBruijnVertex α n)) =
      (deBruijnDigraph α n).inBall t y \ ({x, y} : Set (DeBruijnVertex α n)) := by
  ext u
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or,
    Digraph.mem_inBall_iff]
  refine ⟨fun ⟨hd, hux, huy⟩ ↦ ⟨?_, hux, huy⟩, fun ⟨hd, hux, huy⟩ ↦ ⟨?_, hux, huy⟩⟩
  · rwa [← deBruijn_edist_eq_of_prefix_eq hpref hux huy]
  · rwa [deBruijn_edist_eq_of_prefix_eq hpref hux huy]

/-- **Counterexample to the literal `B_t^-(x) \ {x} = B_t^-(y) \ {y}` clause of Lemma 3.3**: in
`deBruijnDigraph (Fin 2) 2` at radius `t = 1`, `x = [0, 0]` and
`y = [0, 1]` are distinct vertices sharing prefix `[0]`, yet `x ∈ B_1^-(y) \ {y}` while
`x ∉ B_1^-(x) \ {x}`. -/
theorem not_samenbrhd_sdiff_singleton_fin_two :
    let x : DeBruijnVertex (Fin 2) 2 := DeBruijnVertex.mk [0, 0] rfl
    let y : DeBruijnVertex (Fin 2) 2 := DeBruijnVertex.mk [0, 1] rfl
    x ≠ y ∧ deBruijnPrefix x = deBruijnPrefix y ∧ 1 ≤ 2 ∧
      (deBruijnDigraph (Fin 2) 2).inBall 1 x \ {x} ≠
        (deBruijnDigraph (Fin 2) 2).inBall 1 y \ {y} := by
  intro x y
  refine ⟨by decide, by decide, by decide, fun heq ↦ ?_⟩
  have hxy_adj : (deBruijnDigraph (Fin 2) 2).Adj x y := ⟨[0], 0, 1, rfl, rfl⟩
  have hx_mem_y : x ∈ (deBruijnDigraph (Fin 2) 2).inBall 1 y \ {y} := by
    refine ⟨?_, by decide⟩
    rw [Digraph.inBall_one, Digraph.mem_closedInNeighborhood_iff]
    exact Or.inr hxy_adj
  rw [← heq] at hx_mem_y
  exact hx_mem_y.2 rfl

end DeBruijnWordOpsAndDistances

end Papers.arxiv_1412_5842
