module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingyao Xiong, Jonathan I. Hall, Hung-ping
   Tsao, "Combinatorial Interpretation of General Eulerian Numbers", arXiv:1406.7317 (v1),
   https://arxiv.org/abs/1406.7317v1, DOI: https://doi.org/10.1155/2014/870596. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1406_7317.BarArrangements

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

/-!
# Main Combinatorial Interpretation and Symmetries of `eulerianCoeff`

This module completes Section 2 of *Combinatorial Interpretation of General Eulerian Numbers*
(`arXiv:1406.7317v1`), proving the Principle of Inclusion and Exclusion interpretation of
$c_{n,k}(j)$ as well as the level-set involution, total sum, and symmetry identities.

## Main declarations

* `hasExtraBarAt`, `hasExtraBarAt_comp_of_lt`: the PIE gap-bar excess predicate and its
  equivalence with `IsGapExtraneousBar` on all interior gaps `p.val < n`.
* `eulerianCoeff_eq_card_weakExcFinset`: for `1 ≤ n` and `j ≤ n`,
  `eulerianCoeff n k j = |{π ∈ weakExcFinset n (k + 1) | j < posOfMax π}| +
  |{π ∈ weakExcFinset n k | posOfMax π ≤ j}|`.
* `revComplementInvolution`: the involution $f^{-1} \circ g \circ f$ on `Perm (Fin n)` where
  $g(w) = \mathrm{revPerm} \cdot w$.
* `card_weakExcFinset_filter_posOfMax_eq`: for `1 ≤ n`, `1 ≤ k ≤ n`, `1 ≤ j ≤ n`,
  `|{π ∈ W_{n,k} | Q_n(π) = j}| = |{π ∈ W_{n,n+1-k} | Q_n(π) = n+1-j}|`.
* `sum_eulerianCoeff_eq_factorial`: `∑ k ∈ Finset.range (n + 1), eulerianCoeff n k j = n!`.
* `eulerianCoeff_symm`: `eulerianCoeff n k j = eulerianCoeff n (n - k) (n - j)` for `1 ≤ n`,
  `k ≤ n`, `j ≤ n`.
* `eulerianCoeff_symm_sum`: explicit alternating binomial sum form of `eulerianCoeff_symm`.

## Source correspondence

- `main.tex` (`arXiv:1406.7317v1`):
  - Theorem 2.4 (`main.tex:169-216`): `hasExtraBarAt_comp_of_lt`,
    `eulerianCoeff_eq_card_weakExcFinset`.
  - Theorem 2.5 (`main.tex:221-227`, `248-261`): `sum_eulerianCoeff_eq_factorial`,
    `eulerianCoeff_symm`.
  - Lemma 2.6 (`main.tex:230-243`): `revComplementInvolution`,
    `card_weakExcFinset_filter_posOfMax_eq`.
  - Remark (`main.tex:263-275`): `eulerianCoeff_symm_sum`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_1406_7317

open Equiv (Perm)
open Equiv.Perm

/-! ### PIE enumeration on valid gap-bar configurations -/

private lemma val_sum {n k j : ℕ} {w : Perm (Fin n)} {g : Fin (n + 1) → Fin (k + 1)}
    (h : IsValidGapBars n k j w g) : ∑ p : Fin (n + 1), (g p).val = k :=
  ((isValidGapBars_iff n k j w g).mp h).1

private lemma val_ascent {n k j : ℕ} {w : Perm (Fin n)} {g : Fin (n + 1) → Fin (k + 1)}
    (h : IsValidGapBars n k j w g) (p : Fin (n + 1)) (hp : isAscentGap w p) : 1 ≤ (g p).val :=
  ((isValidGapBars_iff n k j w g).mp h).2.1 p hp

private lemma val_avoid {n k j : ℕ} {w : Perm (Fin n)} {g : Fin (n + 1) → Fin (k + 1)}
    (h : IsValidGapBars n k j w g) (x : Fin n) (hx : x.val < j) :
    1 ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin (n + 1) ↦ (w⁻¹ x).val < p.val), (g p).val :=
  ((isValidGapBars_iff n k j w g).mp h).2.2 x hx

private lemma val_mk {n k j : ℕ} {w : Perm (Fin n)} {g : Fin (n + 1) → Fin (k + 1)}
    (h1 : ∑ p : Fin (n + 1), (g p).val = k)
    (h2 : ∀ p : Fin (n + 1), isAscentGap w p → 1 ≤ (g p).val)
    (h3 : ∀ x : Fin n, x.val < j →
      1 ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin (n + 1) ↦ (w⁻¹ x).val < p.val), (g p).val) :
    IsValidGapBars n k j w g :=
  (isValidGapBars_iff n k j w g).mpr ⟨h1, h2, h3⟩

private lemma card_compAvoid (n k j : ℕ) (hj : j ≤ n) :
    Fintype.card { c : Fin n → Fin (k + 1) // ∀ x : Fin n, x.val < j → (c x).val < k } =
      (k + 1) ^ (n - j) * k ^ j := by
  let P : Fin n → Prop := fun x ↦ x.val < j
  let e : { c : Fin n → Fin (k + 1) // ∀ x : Fin n, P x → (c x).val < k } ≃
      ({ x : Fin n // P x } → Fin k) × ({ x : Fin n // ¬ P x } → Fin (k + 1)) :=
    { toFun := fun c ↦ (fun x ↦ ⟨(c.1 x.1).val, c.2 x.1 x.2⟩, fun x ↦ c.1 x.1)
      invFun := fun fg ↦
        ⟨fun x ↦ if h : P x then Fin.castLE (Nat.le_succ k) (fg.1 ⟨x, h⟩) else fg.2 ⟨x, h⟩,
         fun x hx ↦ by
           simp only [hx, ↓reduceDIte, Fin.val_castLE]
           exact (fg.1 ⟨x, hx⟩).isLt⟩
      left_inv := fun c ↦ Subtype.ext (funext fun x ↦ by
        by_cases hx : P x <;> simp [hx])
      right_inv := fun fg ↦ Prod.ext
        (funext fun x ↦ Fin.ext (by simp [x.2]))
        (funext fun x ↦ Fin.ext (by simp [x.2])) }
  let e1 : { x : Fin n // P x } ≃ Fin j :=
    { toFun := fun x ↦ ⟨x.1.val, x.2⟩
      invFun := fun u ↦ ⟨⟨u.val, lt_of_lt_of_le u.isLt hj⟩, u.isLt⟩
      left_inv := fun x ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun u ↦ Fin.ext rfl }
  let e2 : { x : Fin n // ¬ P x } ≃ Fin (n - j) :=
    { toFun := fun x ↦ ⟨x.1.val - j, by have := x.1.isLt; omega⟩
      invFun := fun u ↦ ⟨⟨j + u.val, by omega⟩, by simp [P]⟩
      left_inv := fun x ↦ Subtype.ext (Fin.ext (by
        have h : j ≤ x.1.val := not_lt.mp x.2
        exact Nat.add_sub_cancel' h))
      right_inv := fun u ↦ Fin.ext (by simp) }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_congr e1, Fintype.card_congr e2, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- The inclusion-exclusion excess-bar predicate at gap `p : Fin (n + 1)` for a gap-bar
configuration `(w, g)`: at interior gaps (`p.val < n`) it asks for at least `2` bars at an ascent
gap or at least `1` bar at a non-ascent gap; at the terminal gap `Fin.last n` it asks for a
removable terminal bar that keeps every `x < j` out of the new last compartment. -/
def hasExtraBarAt {n k : ℕ} (j : ℕ) (w : Perm (Fin n))
    (g : Fin (n + 1) → Fin (k + 1)) (p : Fin (n + 1)) : Prop :=
  if p.val < n then
    if isAscentGap w p then 2 ≤ (g p).val else 1 ≤ (g p).val
  else
    1 ≤ (g p).val ∧
      ∀ x : Fin n, x.val < j →
        2 ≤ ∑ q ∈ Finset.univ.filter (fun q : Fin (n + 1) ↦ (w⁻¹ x).val < q.val), (g q).val

/-- Definitional characterization of `hasExtraBarAt`. -/
theorem hasExtraBarAt_def {n k : ℕ} (j : ℕ) (w : Perm (Fin n))
    (g : Fin (n + 1) → Fin (k + 1)) (p : Fin (n + 1)) :
    hasExtraBarAt j w g p ↔
      if p.val < n then
        if isAscentGap w p then 2 ≤ (g p).val else 1 ≤ (g p).val
      else
        1 ≤ (g p).val ∧
          ∀ x : Fin n, x.val < j →
            2 ≤ ∑ q ∈ Finset.univ.filter (fun q : Fin (n + 1) ↦ (w⁻¹ x).val < q.val),
              (g q).val := by
  rw [hasExtraBarAt]

/-- For every interior gap `p.val < n`, the PIE predicate `hasExtraBarAt` on a compartment
arrangement `(permOfComp c, gapBarsOfComp c)` holds iff gap `p` contains a gap-extraneous bar
(`IsGapExtraneousBar`). -/
theorem hasExtraBarAt_comp_of_lt {n k j : ℕ} (c : Fin n → Fin (k + 1)) {p : Fin (n + 1)}
    (hp : p.val < n) :
    hasExtraBarAt j (permOfComp c) (gapBarsOfComp c) p ↔
      ∃ b : Fin k, barPos c b = p.val ∧ IsGapExtraneousBar c b := by
  rw [hasExtraBarAt_def, exists_isGapExtraneousBar_at_gap_iff]
  simp only [hp, ↓reduceIte]

/-- Surviving interior gaps (`∀ p, p.val < n → ¬ hasExtraBarAt ...`) correspond precisely to
compartment arrangements whose gap-extraneous bars all lie at `barPos c b = n`. -/
theorem forall_not_hasExtraBarAt_interior_iff {n k j : ℕ} (c : Fin n → Fin (k + 1)) :
    (∀ p : Fin (n + 1), p.val < n → ¬ hasExtraBarAt j (permOfComp c) (gapBarsOfComp c) p) ↔
      ∀ b : Fin k, IsGapExtraneousBar c b → barPos c b = n := by
  constructor
  · intro h b hb
    have hle : barPos c b ≤ n := barPos_le c b
    by_contra hne
    have hlt : barPos c b < n := lt_of_le_of_ne hle hne
    let p : Fin (n + 1) := ⟨barPos c b, Nat.lt_succ_of_le hle⟩
    exact h p hlt ((hasExtraBarAt_comp_of_lt c hlt).mpr ⟨b, rfl, hb⟩)
  · intro h p hp hex
    obtain ⟨b, hbp, hb⟩ := (hasExtraBarAt_comp_of_lt c hp).mp hex
    have hbn := h b hb
    omega

private instance instDecidablePredHasExtraBarAt {n k : ℕ} (j : ℕ) (w : Perm (Fin n))
    (g : Fin (n + 1) → Fin (k + 1)) : DecidablePred (hasExtraBarAt j w g) := fun p ↦
  @decidable_of_iff _ _ (hasExtraBarAt_def j w g p).symm
    (inferInstanceAs (Decidable (if p.val < n then _ else _)))

private lemma le_g_of_hasExtraBarAt {n k j : ℕ} {w : Perm (Fin n)}
    {g : Fin (n + 1) → Fin (k + 1)} {p : Fin (n + 1)} (hp : hasExtraBarAt j w g p) :
    1 ≤ (g p).val := by
  rw [hasExtraBarAt] at hp
  split_ifs at hp with hlt hasc
  · omega
  · exact hp
  · exact hp.1

private lemma le_of_no_ascentGap_after {n : ℕ} (hn : 1 ≤ n) (w : Perm (Fin n)) (i : Fin n)
    (hno : ∀ q : Fin (n + 1), i.val < q.val → q.val < n → ¬ isAscentGap w q) :
    w ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ ≤ w i := by
  have hstep : ∀ d : ℕ, (hd : i.val + d < n) → w ⟨i.val + d, hd⟩ ≤ w i := by
    intro d
    induction d with
    | zero =>
      intro hd
      have heq : (⟨i.val + 0, hd⟩ : Fin n) = i := Fin.ext (by simp)
      rw [heq]
    | succ d ih =>
      intro hd
      have hprev : i.val + d < n := by omega
      let q : Fin (n + 1) := ⟨i.val + d + 1, by omega⟩
      have hnot_asc : ¬ isAscentGap w q :=
        hno q (show i.val < i.val + d + 1 by omega) hd
      have hlt_step : w ⟨i.val + d + 1, hd⟩ < w ⟨i.val + d, hprev⟩ := by
        by_contra hnot
        have hle_step := not_lt.mp hnot
        have hne_step : (⟨i.val + d, hprev⟩ : Fin n) ≠ ⟨i.val + d + 1, hd⟩ := by
          intro he
          have hv := congrArg Fin.val he
          simp at hv
        have hlt_w : w ⟨i.val + d, hprev⟩ < w ⟨i.val + d + 1, hd⟩ :=
          lt_of_le_of_ne hle_step (fun he ↦ hne_step (w.injective he))
        apply hnot_asc
        have hq_lt : q.val < n := hd
        exact (isAscentGap_iff_lt w (Nat.succ_pos _) hq_lt).mpr
          (by convert hlt_w using 2; exact Fin.ext (Nat.add_sub_cancel _ 1))
      have hfin : (⟨i.val + (d + 1), hd⟩ : Fin n) = ⟨i.val + d + 1, hd⟩ :=
        Fin.ext (Nat.add_assoc _ _ _).symm
      rw [hfin]
      exact hlt_step.le.trans (ih hprev)
  have hdiff : i.val + (n - 1 - i.val) = n - 1 := Nat.add_sub_cancel' (by have := i.isLt; omega)
  have hle := hstep (n - 1 - i.val) (by omega)
  have heq : (⟨i.val + (n - 1 - i.val), by omega⟩ : Fin n) =
      ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := Fin.ext hdiff
  rwa [← heq]

private lemma subset_strict_sum_lt {n k j : ℕ} {w : Perm (Fin n)}
    {g : Fin (n + 1) → Fin (k + 1)} (hval : IsValidGapBars n k j w g)
    (S : Finset (Fin (n + 1))) (hS : ∀ p ∈ S, hasExtraBarAt j w g p)
    {x : Fin n} (hx : x.val < j) :
    (S ∩ Finset.univ.filter (fun q : Fin (n + 1) ↦ (w⁻¹ x).val < q.val)).card <
      ∑ q ∈ Finset.univ.filter (fun q : Fin (n + 1) ↦ (w⁻¹ x).val < q.val), (g q).val := by
  let T := Finset.univ.filter (fun q : Fin (n + 1) ↦ (w⁻¹ x).val < q.val)
  have hcard_le : (S ∩ T).card ≤ ∑ q ∈ S ∩ T, (g q).val := by
    calc (S ∩ T).card = ∑ _ ∈ S ∩ T, 1 := by simp
      _ ≤ ∑ q ∈ S ∩ T, (g q).val := Finset.sum_le_sum fun q hq ↦
          le_g_of_hasExtraBarAt (hS q (Finset.mem_inter.mp hq).1)
  have hsub_le : ∑ q ∈ S ∩ T, (g q).val ≤ ∑ q ∈ T, (g q).val :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ ↦ Nat.zero_le _)
  have hle : (S ∩ T).card ≤ ∑ q ∈ T, (g q).val := hcard_le.trans hsub_le
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    have hn : 1 ≤ n := Nat.succ_le_of_lt x.pos
    have hsplit_T : (∑ q ∈ S ∩ T, (g q).val) + ∑ q ∈ T \ S, (g q).val = ∑ q ∈ T, (g q).val := by
      have hdisj : Disjoint (S ∩ T) (T \ S) :=
        Finset.disjoint_sdiff.mono_left Finset.inter_subset_left
      have hunion : (S ∩ T) ∪ (T \ S) = T := by
        ext q
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      rw [← Finset.sum_union hdisj, hunion]
    have hsum_diff0 : ∑ q ∈ T \ S, (g q).val = 0 := by omega
    have hzero_out : ∀ q ∈ T \ S, (g q).val = 0 := fun q hq ↦
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hq).trans
        hsum_diff0.le)
    have hone_in : ∀ q ∈ S ∩ T, (g q).val = 1 := by
      intro q hq
      by_contra hne
      have hge1 := le_g_of_hasExtraBarAt (hS q (Finset.mem_inter.mp hq).1)
      have hge2 : 2 ≤ (g q).val := by omega
      have hrest : (S ∩ T).card - 1 ≤ ∑ r ∈ (S ∩ T).erase q, (g r).val := by
        calc (S ∩ T).card - 1 = ((S ∩ T).erase q).card := (Finset.card_erase_of_mem hq).symm
          _ = ∑ _ ∈ (S ∩ T).erase q, 1 := by simp
          _ ≤ ∑ r ∈ (S ∩ T).erase q, (g r).val := Finset.sum_le_sum fun r hr ↦
              le_g_of_hasExtraBarAt (hS r (Finset.mem_inter.mp (Finset.mem_of_mem_erase hr)).1)
      have hsum_add := Finset.add_sum_erase (S ∩ T) (fun r ↦ (g r).val) hq
      omega
    have hno : ∀ q : Fin (n + 1), (w⁻¹ x).val < q.val → q.val < n → ¬ isAscentGap w q := by
      intro q hq1 hq2 hasc
      have hqT : q ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq1⟩
      by_cases hqS : q ∈ S
      · have hex := hS q hqS
        rw [hasExtraBarAt] at hex
        simp only [hq2, hasc, ↓reduceIte] at hex
        have h1 := hone_in q (Finset.mem_inter.mpr ⟨hqS, hqT⟩)
        omega
      · have h1 := val_ascent hval q hasc
        have h0 := hzero_out q (Finset.mem_sdiff.mpr ⟨hqT, hqS⟩)
        omega
    let y : Fin n := w ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
    have hy_le : y ≤ x := by
      have hle' := le_of_no_ascentGap_after hn w (w⁻¹ x) hno
      have hwx : w (w⁻¹ x) = x := by rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
      rwa [hwx] at hle'
    have hy_lt : y.val < j := lt_of_le_of_lt (Fin.le_def.mp hy_le) hx
    have hinv_y : w⁻¹ y = ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := by
      rw [Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
    have hlast_T : Fin.last n ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
    have hfilt_last : Finset.univ.filter (fun q : Fin (n + 1) ↦ (w⁻¹ y).val < q.val) =
        {Fin.last n} := by
      ext q
      rw [hinv_y, Finset.mem_filter, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, Fin.ext_iff, Fin.val_last]
      have hqn := q.isLt
      omega
    by_cases hlastS : Fin.last n ∈ S
    · have hex := hS (Fin.last n) hlastS
      rw [hasExtraBarAt] at hex
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte] at hex
      have hsum_y := hex.2 y hy_lt
      rw [hfilt_last, Finset.sum_singleton] at hsum_y
      have h1 := hone_in (Fin.last n) (Finset.mem_inter.mpr ⟨hlastS, hlast_T⟩)
      omega
    · have hsum_y := val_avoid hval y hy_lt
      rw [hfilt_last, Finset.sum_singleton] at hsum_y
      have h0 := hzero_out (Fin.last n) (Finset.mem_sdiff.mpr ⟨hlast_T, hlastS⟩)
      omega

private lemma card_subsetExtra {n k j : ℕ} (hj : j ≤ n) (S : Finset (Fin (n + 1))) :
    Fintype.card
        { p : { u : Perm (Fin n) × (Fin (n + 1) → Fin (k + 1)) // IsValidGapBars n k j u.1 u.2 } //
          ∀ q ∈ S, hasExtraBarAt j p.1.1 p.1.2 q } =
      if S.card ≤ k then (k + 1 - S.card) ^ (n - j) * (k - S.card) ^ j else 0 := by
  split_ifs with hS_le
  · let e1 :
        { p : { u : Perm (Fin n) × (Fin (n + 1) → Fin (k + 1)) // IsValidGapBars n k j u.1 u.2 } //
          ∀ q ∈ S, hasExtraBarAt j p.1.1 p.1.2 q } ≃
          { u : Perm (Fin n) × (Fin (n + 1) → Fin (k - S.card + 1)) //
            IsValidGapBars n (k - S.card) j u.1 u.2 } :=
      { toFun := fun p ↦
          let w := p.1.1.1
          let g := p.1.1.2
          have hS_sum : (∑ q : Fin (n + 1), if q ∈ S then (g q).val - 1 else (g q).val) =
              k - S.card := by
            have hadd : (∑ q : Fin (n + 1), if q ∈ S then (g q).val - 1 else (g q).val) + S.card =
                ∑ q : Fin (n + 1), (g q).val := by
              calc (∑ q : Fin (n + 1), if q ∈ S then (g q).val - 1 else (g q).val) + S.card
                  = (∑ q : Fin (n + 1), if q ∈ S then (g q).val - 1 else (g q).val) +
                      ∑ q : Fin (n + 1), if q ∈ S then 1 else 0 := by simp
                _ = ∑ q : Fin (n + 1),
                      ((if q ∈ S then (g q).val - 1 else (g q).val) +
                        if q ∈ S then 1 else 0) := by rw [← Finset.sum_add_distrib]
                _ = ∑ q : Fin (n + 1), (g q).val := by
                    refine Finset.sum_congr rfl fun q _ ↦ ?_
                    by_cases hq : q ∈ S
                    · have h1 : 1 ≤ (g q).val := le_g_of_hasExtraBarAt (p.2 q hq)
                      simp only [hq, ↓reduceIte]
                      omega
                    · simp [hq]
            have hsum_k : ∑ q : Fin (n + 1), (g q).val = k := val_sum p.1.2
            omega
          let g' : Fin (n + 1) → Fin (k - S.card + 1) := fun q ↦
            ⟨if q ∈ S then (g q).val - 1 else (g q).val, Nat.lt_succ_of_le
              ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q)).trans_eq
                hS_sum)⟩
          have hg'_val : IsValidGapBars n (k - S.card) j w g' := by
            refine val_mk hS_sum ?_ ?_
            · intro q hq
              by_cases hqS : q ∈ S
              · have hex : hasExtraBarAt j w g q := p.2 q hqS
                have hqn : q.val < n := by
                  rw [isAscentGap_def] at hq
                  exact hq.2.1
                rw [hasExtraBarAt] at hex
                simp only [hqn, hq, ↓reduceIte] at hex
                change 1 ≤ if q ∈ S then (g q).val - 1 else (g q).val
                simp only [hqS, ↓reduceIte]
                omega
              · have h1 : 1 ≤ (g q).val := val_ascent p.1.2 q hq
                change 1 ≤ if q ∈ S then (g q).val - 1 else (g q).val
                simp only [hqS, ↓reduceIte]
                exact h1
            · intro x hx
              let T := Finset.univ.filter (fun q : Fin (n + 1) ↦ (w⁻¹ x).val < q.val)
              have hlt : (S ∩ T).card < ∑ q ∈ T, (g q).val :=
                subset_strict_sum_lt p.1.2 S p.2 hx
              have hadd : (∑ q ∈ T, (g' q).val) + (S ∩ T).card = ∑ q ∈ T, (g q).val := by
                have hsc : (S ∩ T).card = ∑ q ∈ T, if q ∈ S then 1 else 0 := by
                  rw [← Finset.sum_filter]
                  have hfilt : T.filter (fun q ↦ q ∈ S) = S ∩ T := by
                    ext q; simp [and_comm]
                  simp [hfilt]
                rw [hsc, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun q _ ↦ ?_
                by_cases hqS : q ∈ S
                · have h1 : 1 ≤ (g q).val := le_g_of_hasExtraBarAt (p.2 q hqS)
                  change ((if q ∈ S then (g q).val - 1 else (g q).val) +
                    if q ∈ S then 1 else 0) = (g q).val
                  simp only [hqS, ↓reduceIte]
                  omega
                · change ((if q ∈ S then (g q).val - 1 else (g q).val) +
                    if q ∈ S then 1 else 0) = (g q).val
                  simp [hqS]
              change 1 ≤ ∑ q ∈ T, (g' q).val
              omega
          ⟨(w, g'), hg'_val⟩
        invFun := fun u ↦
          let w := u.1.1
          let g' := u.1.2
          let g : Fin (n + 1) → Fin (k + 1) := fun q ↦
            ⟨if q ∈ S then (g' q).val + 1 else (g' q).val, by
              have hle_sum : (g' q).val ≤ k - S.card :=
                (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q)).trans_eq
                  (val_sum u.2)
              by_cases hqS : q ∈ S
              · have hne : S.Nonempty := ⟨q, hqS⟩
                have hpos := Finset.Nonempty.card_pos hne
                simp only [hqS, ↓reduceIte]
                omega
              · simp only [hqS, ↓reduceIte]
                omega⟩
          have hg_val : IsValidGapBars n k j w g := by
            refine val_mk ?_ ?_ ?_
            · have hsum_g' : ∑ q : Fin (n + 1), (g' q).val = k - S.card := val_sum u.2
              calc (∑ q : Fin (n + 1), (g q).val)
                  = ∑ q : Fin (n + 1), ((g' q).val + if q ∈ S then 1 else 0) :=
                      Finset.sum_congr rfl fun q _ ↦ by by_cases hqS : q ∈ S <;> simp [g, hqS]
                _ = (∑ q : Fin (n + 1), (g' q).val) + ∑ q : Fin (n + 1), if q ∈ S then 1 else 0 :=
                      Finset.sum_add_distrib
                _ = (k - S.card) + S.card := by simp [hsum_g']
                _ = k := Nat.sub_add_cancel hS_le
            · intro q hq
              have h1 : 1 ≤ (g' q).val := val_ascent u.2 q hq
              dsimp only [g]
              split_ifs
              · omega
              · exact h1
            · intro x hx
              have h1 := val_avoid u.2 x hx
              have hle : (∑ q ∈ Finset.univ.filter (fun q : Fin (n + 1) ↦ (w⁻¹ x).val < q.val),
                  (g' q).val) ≤
                  ∑ q ∈ Finset.univ.filter (fun q : Fin (n + 1) ↦ (w⁻¹ x).val < q.val),
                    (g q).val :=
                Finset.sum_le_sum fun q _ ↦ by by_cases hqS : q ∈ S <;> simp [g, hqS]
              exact h1.trans hle
          have hex : ∀ q ∈ S, hasExtraBarAt j w g q := by
            intro q hqS
            rw [hasExtraBarAt]
            split_ifs with hqn hasc
            · have h1 : 1 ≤ (g' q).val := val_ascent u.2 q hasc
              change 2 ≤ if q ∈ S then (g' q).val + 1 else (g' q).val
              simp only [hqS, ↓reduceIte]
              omega
            · change 1 ≤ if q ∈ S then (g' q).val + 1 else (g' q).val
              simp only [hqS, ↓reduceIte]
              omega
            · refine ⟨by simp [g, hqS], fun x hx ↦ ?_⟩
              have hq_last : q = Fin.last n := Fin.ext (by
                rw [Fin.val_last]
                have := q.isLt
                omega)
              let T := Finset.univ.filter (fun r : Fin (n + 1) ↦ (w⁻¹ x).val < r.val)
              have hqT : q ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ q, by
                rw [hq_last, Fin.val_last]
                exact (w⁻¹ x).isLt⟩
              have h1 : 1 ≤ ∑ r ∈ T, (g' r).val := val_avoid u.2 x hx
              have hstep : (∑ r ∈ T, (g' r).val) + 1 ≤ ∑ r ∈ T, (g r).val := by
                have hdiff := Finset.add_sum_erase T (fun r ↦ (g r).val) hqT
                have hdiff' := Finset.add_sum_erase T (fun r ↦ (g' r).val) hqT
                have hrest : ∑ r ∈ T.erase q, (g' r).val ≤ ∑ r ∈ T.erase q, (g r).val :=
                  Finset.sum_le_sum fun r _ ↦ by by_cases hrS : r ∈ S <;> simp [g, hrS]
                have hq_eq : (g q).val = (g' q).val + 1 := by simp [g, hqS]
                omega
              change 2 ≤ ∑ r ∈ T, (g r).val
              omega
          ⟨⟨(w, g), hg_val⟩, hex⟩
        left_inv := fun p ↦ Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun q ↦ Fin.ext (by
          by_cases hqS : q ∈ S
          · have h1 := le_g_of_hasExtraBarAt (p.2 q hqS)
            simp only [hqS, ↓reduceIte]
            omega
          · simp [hqS]))))
        right_inv := fun u ↦ Subtype.ext (Prod.ext rfl (funext fun q ↦ Fin.ext (by
          by_cases hqS : q ∈ S <;> simp [hqS]))) }
    rw [Fintype.card_congr e1, ← Fintype.card_congr (compAvoidEquivGapBars n (k - S.card) j),
      card_compAvoid n (k - S.card) j hj]
    have hadd : k - S.card + 1 = k + 1 - S.card := by omega
    rw [hadd]
  · rw [Fintype.card_eq_zero_iff]
    refine ⟨fun p ↦ ?_⟩
    have hcard : S.card ≤ ∑ q ∈ S, (p.1.1.2 q).val := by
      calc S.card = ∑ _ ∈ S, 1 := by simp
        _ ≤ ∑ q ∈ S, (p.1.1.2 q).val := Finset.sum_le_sum fun q hq ↦
            le_g_of_hasExtraBarAt (p.2 q hq)
    have hle : ∑ q ∈ S, (p.1.1.2 q).val ≤ k :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun _ _ _ ↦ Nat.zero_le _)).trans_eq (val_sum p.1.2)
    omega

private def survivalEquiv {n k j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) :
    { p : { u : Perm (Fin n) × (Fin (n + 1) → Fin (k + 1)) // IsValidGapBars n k j u.1 u.2 } //
      ∀ q : Fin (n + 1), ¬ hasExtraBarAt j p.1.1 p.1.2 q } ≃
      { π : Perm (Fin n) // π ∈ weakExcFinset n (k + 1) ∧ j < posOfMax π } ⊕
        { π : Perm (Fin n) // π ∈ weakExcFinset n k ∧ posOfMax π ≤ j } := by
  have hsum_interior : ∀ (w : Perm (Fin n)) (g : Fin (n + 1) → Fin (k + 1)),
      IsValidGapBars n k j w g →
      (∀ q : Fin (n + 1), q.val < n → ¬ hasExtraBarAt j w g q) →
      (∑ q : Fin (n + 1), (g q).val) = w.ascentCount + (g (Fin.last n)).val := by
    intro w g hval hno
    have hsplit : (∑ q : Fin (n + 1), (g q).val) =
        (∑ q ∈ Finset.univ.filter (fun q : Fin (n + 1) ↦ q.val < n), (g q).val) +
          (g (Fin.last n)).val := by
      have hlast_not : Fin.last n ∉
          Finset.univ.filter (fun q : Fin (n + 1) ↦ q.val < n) := by simp
      have huniv : (Finset.univ : Finset (Fin (n + 1))) =
          insert (Fin.last n) (Finset.univ.filter (fun q : Fin (n + 1) ↦ q.val < n)) := by
        ext q
        have hq_le : q.val ≤ n := Nat.lt_succ_iff.mp q.isLt
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff,
          Fin.val_last, true_iff]
        rcases Nat.lt_or_eq_of_le hq_le with h | h
        · exact Or.inr h
        · exact Or.inl h
      calc (∑ q : Fin (n + 1), (g q).val)
          = ∑ q ∈ insert (Fin.last n) (Finset.univ.filter (fun q : Fin (n + 1) ↦ q.val < n)),
              (g q).val := by rw [← huniv]
        _ = (∑ q ∈ Finset.univ.filter (fun q : Fin (n + 1) ↦ q.val < n), (g q).val) +
              (g (Fin.last n)).val := by
            rw [Finset.sum_insert hlast_not, add_comm]
    have hgq : ∀ q : Fin (n + 1), q.val < n →
        (g q).val = if isAscentGap w q then 1 else 0 := by
      intro q hqn
      have hnq := hno q hqn
      rw [hasExtraBarAt] at hnq
      simp only [hqn, ↓reduceIte] at hnq
      by_cases hasc : isAscentGap w q
      · have h1 := val_ascent hval q hasc
        simp only [hasc, ↓reduceIte] at hnq ⊢
        omega
      · simp only [hasc, ↓reduceIte] at hnq ⊢
        omega
    have hasc_sum :
        (∑ q ∈ Finset.univ.filter (fun q : Fin (n + 1) ↦ q.val < n), (g q).val) =
          w.ascentCount := by
      calc (∑ q ∈ Finset.univ.filter (fun q : Fin (n + 1) ↦ q.val < n), (g q).val)
          = ∑ q ∈ Finset.univ.filter (fun q : Fin (n + 1) ↦ q.val < n),
              if isAscentGap w q then 1 else 0 :=
            Finset.sum_congr rfl fun q hq ↦ hgq q (Finset.mem_filter.mp hq).2
        _ = (Finset.univ.filter fun q : Fin (n + 1) ↦ q.val < n ∧ isAscentGap w q).card := by
            rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            by_cases h1 : q.val < n <;> by_cases h2 : isAscentGap w q <;> simp [h1, h2]
        _ = w.ascentCount := by
            rw [ascentCount_def]
            refine Finset.card_bij (fun q hq ↦
                (⟨q.val - 1, by
                  have h1 := (Finset.mem_filter.mp hq).2.1
                  have h2 := (Finset.mem_filter.mp hq).2.2
                  rw [isAscentGap_def] at h2
                  omega⟩ : Fin n)) ?_ ?_ ?_
            · intro q hq
              have h2 := (Finset.mem_filter.mp hq).2.2
              rw [isAscentGap_def] at h2
              rcases h2 with ⟨_, _, hm⟩
              exact hm
            · intro q₁ hq₁ q₂ hq₂ heq
              have h1 := (Finset.mem_filter.mp hq₁).2.2
              have h2 := (Finset.mem_filter.mp hq₂).2.2
              rw [isAscentGap_def] at h1 h2
              have hpos₁ : 0 < q₁.val := h1.1
              have hpos₂ : 0 < q₂.val := h2.1
              have hv := congrArg Fin.val heq
              change q₁.val - 1 = q₂.val - 1 at hv
              exact Fin.ext (by omega)
            · intro i hi
              obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
              have hi_lt : i.val + 1 < n := by
                subst hm
                have hne : i ≠ Fin.last m := fun h ↦ not_mem_ascentSet_last w (h ▸ hi)
                have hval_lt : i.val < m := Fin.lt_last_iff_ne_last.mpr hne
                omega
              refine ⟨⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩, ?_, Fin.ext (by simp)⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_lt,
                (isAscentGap_succ w i hi_lt).mpr hi⟩
    rw [hsplit, hasc_sum]
  exact
    { toFun := fun p ↦
        let w := p.1.1.1
        let g := p.1.1.2
        let π := (fundamentalBijection n).symm w
        have hlast_le1 : (g (Fin.last n)).val ≤ 1 := by
          by_contra hgt
          have hno : ¬ hasExtraBarAt j w g (Fin.last n) := p.2 (Fin.last n)
          rw [hasExtraBarAt] at hno
          simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte] at hno
          push Not at hno
          have hlast_ge1 : 1 ≤ (g (Fin.last n)).val := by omega
          obtain ⟨x, _, hlt_sum⟩ := hno hlast_ge1
          have hlast_mem : Fin.last n ∈
              Finset.univ.filter (fun q : Fin (n + 1) ↦ (w⁻¹ x).val < q.val) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
          have hle_sum := Finset.single_le_sum (f := fun q : Fin (n + 1) ↦ (g q).val)
            (fun _ _ ↦ Nat.zero_le _) hlast_mem
          change ∑ q ∈ Finset.univ.filter (fun q : Fin (n + 1) ↦ (w⁻¹ x).val < q.val),
            (g q).val < 2 at hlt_sum
          omega
        have hsum_w : w.ascentCount + (g (Fin.last n)).val = k :=
          (hsum_interior w g p.1.2 (fun q _ ↦ p.2 q)).symm.trans (val_sum p.1.2)
        if hz : (g (Fin.last n)).val = 0 then
          Sum.inl ⟨π, by
            have hwe : π.weakExcedanceCount = k + 1 := by
              rw [show π = (fundamentalBijection n).symm w from rfl,
                fundamentalBijection_symm_apply, weakExcedanceCount_fundamentalInvFun hn]
              omega
            have hpos_gt : j < posOfMax π := by
              by_contra hnot
              have hle_j : posOfMax π ≤ j := not_lt.mp hnot
              let x := w ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
              have hx_lt : x.val < j := by
                have hpm := posOfMax_fundamentalInvFun hn w
                rw [← fundamentalBijection_symm_apply] at hpm
                change posOfMax π = x.val + 1 at hpm
                omega
              have hinv_x : w⁻¹ x = ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := by
                rw [Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
              have hfilt : Finset.univ.filter (fun q : Fin (n + 1) ↦ (w⁻¹ x).val < q.val) =
                  {Fin.last n} := by
                ext q
                rw [hinv_x, Finset.mem_filter, Finset.mem_singleton]
                simp only [Finset.mem_univ, true_and, Fin.ext_iff, Fin.val_last]
                have := q.isLt
                omega
              have h1 : 1 ≤ ∑ q ∈ Finset.univ.filter (fun q : Fin (n + 1) ↦ (w⁻¹ x).val < q.val),
                  (g q).val := val_avoid p.1.2 x hx_lt
              rw [hfilt, Finset.sum_singleton] at h1
              omega
            exact ⟨mem_weakExcFinset_iff.mpr hwe, hpos_gt⟩⟩
        else
          Sum.inr ⟨π, by
            have hlast_one : (g (Fin.last n)).val = 1 := by omega
            have hwe : π.weakExcedanceCount = k := by
              rw [show π = (fundamentalBijection n).symm w from rfl,
                fundamentalBijection_symm_apply, weakExcedanceCount_fundamentalInvFun hn]
              omega
            have hpos_le : posOfMax π ≤ j := by
              have hno : ¬ hasExtraBarAt j w g (Fin.last n) := p.2 (Fin.last n)
              rw [hasExtraBarAt] at hno
              simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte] at hno
              push Not at hno
              have hlast_ge1 : 1 ≤ (g (Fin.last n)).val := by omega
              obtain ⟨x, hx_lt, hsum_lt2⟩ := hno hlast_ge1
              let T := Finset.univ.filter (fun q : Fin (n + 1) ↦ (w⁻¹ x).val < q.val)
              have hno_asc : ∀ q : Fin (n + 1),
                  (w⁻¹ x).val < q.val → q.val < n → ¬ isAscentGap w q := by
                intro q hq1 hq2 hasc
                have hqT : q ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq1⟩
                have hq_ne : q ≠ Fin.last n := Fin.ext_iff.not.mpr (by simp; omega)
                have h1q : 1 ≤ (g q).val := val_ascent p.1.2 q hasc
                have hsum2 : (g q).val + (g (Fin.last n)).val ≤ ∑ r ∈ T, (g r).val := by
                  have hlastT : Fin.last n ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
                  have hsub : {q, Fin.last n} ⊆ T := by
                    intro r hr
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
                    rcases hr with rfl | rfl <;> assumption
                  have hle_sum := Finset.sum_le_sum_of_subset_of_nonneg
                    (f := fun r ↦ (g r).val) hsub (fun _ _ _ ↦ Nat.zero_le _)
                  rw [Finset.sum_pair hq_ne] at hle_sum
                  exact hle_sum
                change ∑ r ∈ T, (g r).val < 2 at hsum_lt2
                omega
              have hle_w := le_of_no_ascentGap_after hn w (w⁻¹ x) hno_asc
              have hwx : w (w⁻¹ x) = x := by rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
              rw [hwx] at hle_w
              have hpm := posOfMax_fundamentalInvFun hn w
              rw [← fundamentalBijection_symm_apply] at hpm
              change posOfMax π = (w ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩).val + 1 at hpm
              have hle_nat := Fin.le_def.mp hle_w
              omega
            exact ⟨mem_weakExcFinset_iff.mpr hwe, hpos_le⟩⟩
      invFun := fun s ↦ match s with
        | Sum.inl π =>
          let w := fundamentalBijection n π.1
          have hw_asc : w.ascentCount = k := by
            have hw := weakExcedanceCount_eq_ascentCount_fundamentalBijection_add_one hn π.1
            have hmem := mem_weakExcFinset_iff.mp π.2.1
            change π.1.weakExcedanceCount = w.ascentCount + 1 at hw
            omega
          let g : Fin (n + 1) → Fin (k + 1) := fun q ↦
            ⟨if isAscentGap w q then 1 else 0, by
              by_cases hasc : isAscentGap w q
              · have hpos : 1 ≤ w.ascentCount := by
                  rw [isAscentGap_def] at hasc
                  exact Finset.card_pos.mpr ⟨_, hasc.2.2⟩
                simp only [hasc, ↓reduceIte]
                omega
              · simp [hasc]⟩
          have hasc_sum : ∑ q : Fin (n + 1), (g q).val = w.ascentCount := by
            have hcard :
                (Finset.univ.filter fun q : Fin (n + 1) ↦ isAscentGap w q).card =
                  w.ascentCount := by
              rw [ascentCount_def]
              refine Finset.card_bij (fun q hq ↦
                  (⟨q.val - 1, by
                    have h := (Finset.mem_filter.mp hq).2
                    rw [isAscentGap_def] at h
                    omega⟩ : Fin n)) ?_ ?_ ?_
              · intro q hq
                have h := (Finset.mem_filter.mp hq).2
                rw [isAscentGap_def] at h
                exact h.2.2
              · intro q₁ hq₁ q₂ hq₂ heq
                have h1 := (Finset.mem_filter.mp hq₁).2
                have h2 := (Finset.mem_filter.mp hq₂).2
                rw [isAscentGap_def] at h1 h2
                have hv := congrArg Fin.val heq
                change q₁.val - 1 = q₂.val - 1 at hv
                exact Fin.ext (by have := h1.1; have := h2.1; omega)
              · intro i hi
                obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
                have hi_lt : i.val + 1 < n := by
                  subst hm
                  have hne : i ≠ Fin.last m := fun h ↦ not_mem_ascentSet_last w (h ▸ hi)
                  have hval_lt : i.val < m := Fin.lt_last_iff_ne_last.mpr hne
                  omega
                refine ⟨⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩, ?_, Fin.ext (by simp)⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isAscentGap_succ w i hi_lt).mpr hi⟩
            rw [← hcard, Finset.card_eq_sum_ones, Finset.sum_filter]
          have hg_val : IsValidGapBars n k j w g := by
            refine val_mk ?_ ?_ ?_
            · rw [hasc_sum, hw_asc]
            · intro q hq
              simp [g, hq]
            · intro x _
              by_contra hnot
              have hsum0 :
                  ∑ q ∈ Finset.univ.filter (fun q : Fin (n + 1) ↦ (w⁻¹ x).val < q.val),
                    (g q).val = 0 := by
                omega
              have hno_asc : ∀ q : Fin (n + 1),
                  (w⁻¹ x).val < q.val → q.val < n → ¬ isAscentGap w q := by
                intro q hq1 _ hasc
                have hqT : q ∈ Finset.univ.filter (fun r : Fin (n + 1) ↦ (w⁻¹ x).val < r.val) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq1⟩
                have hle := Finset.single_le_sum (f := fun r : Fin (n + 1) ↦ (g r).val)
                  (fun _ _ ↦ Nat.zero_le _) hqT
                have hgq_one : (g q).val = 1 := by simp [g, hasc]
                omega
              have hle_w := le_of_no_ascentGap_after hn w (w⁻¹ x) hno_asc
              have hwx : w (w⁻¹ x) = x := by rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
              rw [hwx] at hle_w
              have hpm := posOfMax_eq_fundamentalBijection_last hn π.1
              change posOfMax π.1 = (w ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩).val + 1 at hpm
              have hle_nat := Fin.le_def.mp hle_w
              have hlt_j := π.2.2
              omega
          have hno : ∀ q : Fin (n + 1), ¬ hasExtraBarAt j w g q := by
            intro q
            rw [hasExtraBarAt]
            split_ifs with hqn hasc
            · have hq1 : (g q).val = 1 := by simp [g, hasc]
              omega
            · have hq0 : (g q).val = 0 := by simp [g, hasc]
              omega
            · have hnot_asc : ¬ isAscentGap w q :=
                not_isAscentGap_of_zero_or_last w (Or.inr (by have := q.isLt; omega))
              have hq0 : (g q).val = 0 := by simp [g, hnot_asc]
              omega
          ⟨⟨(w, g), hg_val⟩, hno⟩
        | Sum.inr π =>
          let w := fundamentalBijection n π.1
          have hk_pos : 1 ≤ k := by
            have h1 := (one_le_weakExcedanceCount_and_le hn π.1).1
            have hmem := mem_weakExcFinset_iff.mp π.2.1
            omega
          let g : Fin (n + 1) → Fin (k + 1) := fun q ↦
            ⟨if q = Fin.last n ∨ isAscentGap w q then 1 else 0, by split_ifs <;> omega⟩
          have hsum_g : ∑ q : Fin (n + 1), (g q).val = w.ascentCount + 1 := by
            have hlast_not : ¬ isAscentGap w (Fin.last n) :=
              not_isAscentGap_of_zero_or_last w (Or.inr (Fin.val_last n))
            have hcard :
                (Finset.univ.filter fun q : Fin (n + 1) ↦ isAscentGap w q).card =
                  w.ascentCount := by
              rw [ascentCount_def]
              refine Finset.card_bij (fun q hq ↦
                  (⟨q.val - 1, by
                    have h := (Finset.mem_filter.mp hq).2
                    rw [isAscentGap_def] at h
                    omega⟩ : Fin n)) ?_ ?_ ?_
              · intro q hq
                have h := (Finset.mem_filter.mp hq).2
                rw [isAscentGap_def] at h
                exact h.2.2
              · intro q₁ hq₁ q₂ hq₂ heq
                have h1 := (Finset.mem_filter.mp hq₁).2
                have h2 := (Finset.mem_filter.mp hq₂).2
                rw [isAscentGap_def] at h1 h2
                have hv := congrArg Fin.val heq
                change q₁.val - 1 = q₂.val - 1 at hv
                exact Fin.ext (by have := h1.1; have := h2.1; omega)
              · intro i hi
                obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
                have hi_lt : i.val + 1 < n := by
                  subst hm
                  have hne : i ≠ Fin.last m := fun h ↦ not_mem_ascentSet_last w (h ▸ hi)
                  have hval_lt : i.val < m := Fin.lt_last_iff_ne_last.mpr hne
                  omega
                refine ⟨⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩, ?_, Fin.ext (by simp)⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isAscentGap_succ w i hi_lt).mpr hi⟩
            have hsplit_g : (∑ q : Fin (n + 1), (g q).val) =
                (∑ q : Fin (n + 1), if isAscentGap w q then 1 else 0) + 1 := by
              have hlast_mem : Fin.last n ∈ (Finset.univ : Finset (Fin (n + 1))) :=
                Finset.mem_univ _
              rw [← Finset.add_sum_erase _ _ hlast_mem, ← Finset.add_sum_erase _ _ hlast_mem]
              have hleft : (g (Fin.last n)).val = 1 := by simp [g]
              have hright : (if isAscentGap w (Fin.last n) then 1 else 0) = 0 := by simp [hlast_not]
              rw [hleft, hright, zero_add, add_comm 1 _]
              congr 1
              refine Finset.sum_congr rfl fun q hq ↦ ?_
              have hq_ne : q ≠ Fin.last n := Finset.ne_of_mem_erase hq
              simp [g, hq_ne]
            rw [hsplit_g, ← hcard, Finset.card_eq_sum_ones, Finset.sum_filter]
          have hg_val : IsValidGapBars n k j w g := by
            refine val_mk ?_ ?_ ?_
            · have hw := weakExcedanceCount_eq_ascentCount_fundamentalBijection_add_one hn π.1
              have hmem := mem_weakExcFinset_iff.mp π.2.1
              change π.1.weakExcedanceCount = w.ascentCount + 1 at hw
              rw [hsum_g]
              omega
            · intro q hq
              simp [g, hq]
            · intro x _
              have hlast_mem : Fin.last n ∈
                  Finset.univ.filter (fun q : Fin (n + 1) ↦ (w⁻¹ x).val < q.val) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
              have h1 : 1 ≤ (g (Fin.last n)).val := by simp [g]
              exact h1.trans (Finset.single_le_sum (f := fun q : Fin (n + 1) ↦ (g q).val)
                (fun _ _ ↦ Nat.zero_le _) hlast_mem)
          have hno : ∀ q : Fin (n + 1), ¬ hasExtraBarAt j w g q := by
            intro q
            rw [hasExtraBarAt]
            split_ifs with hqn hasc
            · have hq_ne : q ≠ Fin.last n := Fin.ext_iff.not.mpr (by simp; omega)
              have hq1 : (g q).val = 1 := by simp [g, hq_ne, hasc]
              omega
            · have hq_ne : q ≠ Fin.last n := Fin.ext_iff.not.mpr (by simp; omega)
              have hq0 : (g q).val = 0 := by simp [g, hq_ne, hasc]
              omega
            · push Not
              intro _
              let x : Fin n := w ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
              have hpm := posOfMax_eq_fundamentalBijection_last hn π.1
              change posOfMax π.1 = x.val + 1 at hpm
              have hx_lt : x.val < j := by have := π.2.2; omega
              have hinv_x : w⁻¹ x = ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := by
                rw [Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
              have hfilt : Finset.univ.filter (fun r : Fin (n + 1) ↦ (w⁻¹ x).val < r.val) =
                  {Fin.last n} := by
                ext r
                rw [hinv_x, Finset.mem_filter, Finset.mem_singleton]
                simp only [Finset.mem_univ, true_and, Fin.ext_iff, Fin.val_last]
                have := r.isLt
                omega
              refine ⟨x, hx_lt, ?_⟩
              rw [hfilt, Finset.sum_singleton]
              simp only [g, true_or, ↓reduceIte]
              omega
          ⟨⟨(w, g), hg_val⟩, hno⟩
      left_inv := fun p ↦ by
        let w := p.1.1.1
        let g := p.1.1.2
        have hnot_asc_last : ¬ isAscentGap w (Fin.last n) :=
          not_isAscentGap_of_zero_or_last w (Or.inr (Fin.val_last n))
        have hg_lt : ∀ q : Fin (n + 1), q.val < n →
            (g q).val = if isAscentGap w q then 1 else 0 := by
          intro q hqn
          have hno : ¬ hasExtraBarAt j w g q := p.2 q
          rw [hasExtraBarAt] at hno
          simp only [hqn, ↓reduceIte] at hno
          by_cases hasc : isAscentGap w q
          · have h1 : 1 ≤ (g q).val := val_ascent p.1.2 q hasc
            simp only [hasc, ↓reduceIte] at hno ⊢
            omega
          · simp only [hasc, ↓reduceIte] at hno ⊢
            omega
        have hlast_le1 : (g (Fin.last n)).val ≤ 1 := by
          by_contra hgt
          have hno : ¬ hasExtraBarAt j w g (Fin.last n) := p.2 (Fin.last n)
          rw [hasExtraBarAt] at hno
          simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte] at hno
          push Not at hno
          have hlast_ge1 : 1 ≤ (g (Fin.last n)).val := by omega
          obtain ⟨x, _, hlt⟩ := hno hlast_ge1
          have hlast_mem : Fin.last n ∈
              Finset.univ.filter (fun q : Fin (n + 1) ↦ (w⁻¹ x).val < q.val) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
          have hle_sum := Finset.single_le_sum (f := fun q : Fin (n + 1) ↦ (g q).val)
            (fun _ _ ↦ Nat.zero_le _) hlast_mem
          change ∑ q ∈ Finset.univ.filter (fun q : Fin (n + 1) ↦ (w⁻¹ x).val < q.val),
            (g q).val < 2 at hlt
          omega
        dsimp only
        by_cases hz : (p.1.1.2 (Fin.last n)).val = 0
        · simp only [hz, ↓reduceDIte]
          refine Subtype.ext (Subtype.ext (Prod.ext ?_ (funext fun q ↦ Fin.ext ?_)))
          · exact Equiv.apply_symm_apply (fundamentalBijection n) w
          · dsimp only
            rw [Equiv.apply_symm_apply (fundamentalBijection n) w]
            by_cases hqn : q.val < n
            · exact (hg_lt q hqn).symm
            · have hql : q = Fin.last n := Fin.ext (by
                rw [Fin.val_last]
                have := q.isLt
                omega)
              have hgz : (g (Fin.last n)).val = 0 := hz
              rw [hql, hgz]
              simp [hnot_asc_last]
        · simp only [hz, ↓reduceDIte]
          refine Subtype.ext (Subtype.ext (Prod.ext ?_ (funext fun q ↦ Fin.ext ?_)))
          · exact Equiv.apply_symm_apply (fundamentalBijection n) w
          · dsimp only
            rw [Equiv.apply_symm_apply (fundamentalBijection n) w]
            by_cases hqn : q.val < n
            · have hqne : q ≠ Fin.last n := Fin.ext_iff.not.mpr (by simp; omega)
              simp only [hqne, false_or]
              exact (hg_lt q hqn).symm
            · have hql : q = Fin.last n := Fin.ext (by
                rw [Fin.val_last]
                have := q.isLt
                omega)
              have hgz : (g (Fin.last n)).val ≠ 0 := hz
              have hlast1 : (g (Fin.last n)).val = 1 := by omega
              rw [hql, hlast1]
              simp
      right_inv := fun s ↦ by
        rcases s with π | π
        · dsimp only
          have hnot_asc : ¬ isAscentGap (fundamentalBijection n π.1) (Fin.last n) :=
            not_isAscentGap_of_zero_or_last _ (Or.inr (Fin.val_last n))
          simp only [hnot_asc, ↓reduceIte, ↓reduceDIte]
          exact congrArg Sum.inl
            (Subtype.ext (Equiv.symm_apply_apply (fundamentalBijection n) π.1))
        · dsimp only
          simp only []
          exact congrArg Sum.inr
            (Subtype.ext (Equiv.symm_apply_apply (fundamentalBijection n) π.1)) }

/-- Theorem 2.4 (`main.tex:169-216`, Eq. (8)–(10)): combinatorial interpretation of
`eulerianCoeff n k j`: for `1 ≤ n`, `j ≤ n`, and `k : ℕ`,
`eulerianCoeff n k j = |{π ∈ W_{n,k+1} | j < Q_n(π)}| + |{π ∈ W_{n,k} | Q_n(π) ≤ j}|`. -/
theorem eulerianCoeff_eq_card_weakExcFinset {n k j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) :
    eulerianCoeff n k j =
      (((weakExcFinset n (k + 1)).filter fun π ↦ j < posOfMax π).card : ℤ) +
        (((weakExcFinset n k).filter fun π ↦ posOfMax π ≤ j).card : ℤ) := by
  let U := { u : Perm (Fin n) × (Fin (n + 1) → Fin (k + 1)) // IsValidGapBars n k j u.1 u.2 }
  let P : Fin (n + 1) → U → Prop := fun p u ↦ hasExtraBarAt j u.1.1 u.1.2 p
  have hsurv :
      (∑ u : U, ∏ p : Fin (n + 1), ((if P p u then (-1 : ℤ) else 0) + 1)) =
        (((weakExcFinset n (k + 1)).filter fun π ↦ j < posOfMax π).card : ℤ) +
          (((weakExcFinset n k).filter fun π ↦ posOfMax π ≤ j).card : ℤ) := by
    have hterm : ∀ u : U,
        (∏ p : Fin (n + 1), ((if P p u then (-1 : ℤ) else 0) + 1)) =
          if ∀ p : Fin (n + 1), ¬ P p u then 1 else 0 := by
      intro u
      split_ifs with hu
      · exact Finset.prod_eq_one fun p _ ↦ by simp only [hu p, ↓reduceIte, zero_add]
      · push Not at hu
        obtain ⟨p₀, hp₀⟩ := hu
        exact Finset.prod_eq_zero (Finset.mem_univ p₀) (by simp [hp₀])
    simp_rw [hterm]
    have hcard_surv :
        (∑ u : U, if ∀ p : Fin (n + 1), ¬ P p u then (1 : ℤ) else 0) =
          (Fintype.card { u : U // ∀ p : Fin (n + 1), ¬ P p u } : ℤ) := by
      have hcast : (∑ u : U, if ∀ p : Fin (n + 1), ¬ P p u then (1 : ℤ) else 0) =
          ((∑ u : U, if ∀ p : Fin (n + 1), ¬ P p u then (1 : ℕ) else 0 : ℕ) : ℤ) := by
        push_cast
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases hu : ∀ p : Fin (n + 1), ¬ P p u <;> simp [hu]
      rw [hcast, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
        Fintype.card_subtype]
    rw [hcard_surv, Fintype.card_congr (survivalEquiv hn hj), Fintype.card_sum]
    push_cast
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have hf1 : (Finset.univ.filter fun π : Perm (Fin n) ↦
        π ∈ weakExcFinset n (k + 1) ∧ j < posOfMax π) =
        (weakExcFinset n (k + 1)).filter fun π ↦ j < posOfMax π := by
      ext π; simp
    have hf2 : (Finset.univ.filter fun π : Perm (Fin n) ↦
        π ∈ weakExcFinset n k ∧ posOfMax π ≤ j) =
        (weakExcFinset n k).filter fun π ↦ posOfMax π ≤ j := by
      ext π; simp
    rw [hf1, hf2]
  have hpie :
      (∑ u : U, ∏ p : Fin (n + 1), ((if P p u then (-1 : ℤ) else 0) + 1)) =
        eulerianCoeff n k j := by
    have hexpand : ∀ u : U,
        (∏ p : Fin (n + 1), ((if P p u then (-1 : ℤ) else 0) + 1)) =
          ∑ S ∈ (Finset.univ : Finset (Fin (n + 1))).powerset,
            if ∀ p ∈ S, P p u then (-1 : ℤ) ^ S.card else 0 := by
      intro u
      rw [Finset.prod_add_one]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      split_ifs with hS
      · calc (∏ p ∈ S, if P p u then (-1 : ℤ) else 0)
            = ∏ _ ∈ S, (-1 : ℤ) := Finset.prod_congr rfl fun p hp ↦ by
                simp only [hS p hp, ↓reduceIte]
          _ = (-1 : ℤ) ^ S.card := by simp
      · push Not at hS
        obtain ⟨p₀, hp₀S, hp₀⟩ := hS
        exact Finset.prod_eq_zero hp₀S (by simp [hp₀])
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hsubset_term : ∀ S ∈ (Finset.univ : Finset (Fin (n + 1))).powerset,
        (∑ u : U, if ∀ p ∈ S, P p u then (-1 : ℤ) ^ S.card else 0) =
          (-1 : ℤ) ^ S.card * (Fintype.card { u : U // ∀ p ∈ S, P p u } : ℤ) := by
      intro S _
      have hconst : ∀ u : U, (if ∀ p ∈ S, P p u then (-1 : ℤ) ^ S.card else 0) =
          (-1 : ℤ) ^ S.card * if ∀ p ∈ S, P p u then 1 else 0 := by
        intro u
        by_cases hu : ∀ p ∈ S, P p u <;> simp [hu]
      simp_rw [hconst, ← Finset.mul_sum]
      congr 1
      have hcast : (∑ u : U, if ∀ p ∈ S, P p u then (1 : ℤ) else 0) =
          ((∑ u : U, if ∀ p ∈ S, P p u then (1 : ℕ) else 0 : ℕ) : ℤ) := by
        push_cast
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases hu : ∀ p ∈ S, P p u <;> simp [hu]
      rw [hcast, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
        Fintype.card_subtype]
    rw [Finset.sum_congr rfl hsubset_term]
    have hsplit_card :
        (∑ S ∈ (Finset.univ : Finset (Fin (n + 1))).powerset,
            (-1 : ℤ) ^ S.card * (Fintype.card { u : U // ∀ p ∈ S, P p u } : ℤ)) =
          ∑ i ∈ Finset.range (n + 2),
            ∑ S ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard i,
              (-1 : ℤ) ^ S.card * (Fintype.card { u : U // ∀ p ∈ S, P p u } : ℤ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin (n + 1))).powerset)
          (t := Finset.range (n + 2)) (g := Finset.card)
          (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by
            simpa using Finset.card_le_univ S)))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext S
      simp [Finset.mem_powersetCard]
    rw [hsplit_card]
    have hby_i :
        (∑ i ∈ Finset.range (n + 2),
            ∑ S ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard i,
              (-1 : ℤ) ^ S.card * (Fintype.card { u : U // ∀ p ∈ S, P p u } : ℤ)) =
          ∑ i ∈ Finset.range (n + 2),
            if i ≤ k then
              (-1 : ℤ) ^ i * ((k + 1 - i : ℕ) : ℤ) ^ (n - j) * ((k - i : ℕ) : ℤ) ^ j *
                ((n + 1).choose i : ℤ)
            else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hS_const : ∀ S ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard i,
          (-1 : ℤ) ^ S.card * (Fintype.card { u : U // ∀ p ∈ S, P p u } : ℤ) =
            if i ≤ k then
              (-1 : ℤ) ^ i * ((k + 1 - i : ℕ) : ℤ) ^ (n - j) * ((k - i : ℕ) : ℤ) ^ j
            else 0 := by
        intro S hS
        have hScard : S.card = i := (Finset.mem_powersetCard.mp hS).2
        rw [card_subsetExtra hj S, hScard]
        by_cases hik : i ≤ k
        · simp only [hik, ↓reduceIte]
          push_cast
          ring
        · simp [hik]
      rw [Finset.sum_congr rfl hS_const, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_fin, nsmul_eq_mul]
      by_cases hik : i ≤ k
      · simp only [hik, ↓reduceIte]
        ring
      · simp [hik]
    rw [hby_i, eulerianCoeff_def]
    have hmin1 :
        (∑ i ∈ Finset.range (n + 2),
            if i ≤ k then
              (-1 : ℤ) ^ i * ((k + 1 - i : ℕ) : ℤ) ^ (n - j) * ((k - i : ℕ) : ℤ) ^ j *
                ((n + 1).choose i : ℤ)
            else 0) =
          ∑ i ∈ Finset.range (min (k + 1) (n + 2)),
            (-1 : ℤ) ^ i * ((k + 1 - i : ℕ) : ℤ) ^ (n - j) * ((k - i : ℕ) : ℤ) ^ j *
              ((n + 1).choose i : ℤ) := by
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range (n + 2)).filter (fun i ↦ i ≤ k) =
          Finset.range (min (k + 1) (n + 2)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
        omega
      rw [hfilt]
    have hmin2 :
        (∑ i ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ i * ((k + 1 - i : ℕ) : ℤ) ^ (n - j) * ((k - i : ℕ) : ℤ) ^ j *
              ((n + 1).choose i : ℤ)) =
          ∑ i ∈ Finset.range (min (k + 1) (n + 2)),
            (-1 : ℤ) ^ i * ((k + 1 - i : ℕ) : ℤ) ^ (n - j) * ((k - i : ℕ) : ℤ) ^ j *
              ((n + 1).choose i : ℤ) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (min_le_left _ _)) fun i hi1 hi2 ↦ ?_
      rw [Finset.mem_range] at hi1 hi2
      have hgt : n + 1 < i := by omega
      simp [Nat.choose_eq_zero_of_lt hgt]
    rw [hmin1, ← hmin2]
  exact hpie.symm.trans hsurv

/-! ### Level-set involution, total sum, and symmetry -/

/-- The involution $f^{-1} \circ g \circ f$ on `Perm (Fin n)` given by
$g(w) = \mathrm{revPerm} \cdot w$ (`p ↦ n + 1 - p` in $1$-based indexing). -/
def revComplementInvolution (n : ℕ) (π : Perm (Fin n)) : Perm (Fin n) :=
  (fundamentalBijection n).symm (Fin.revPerm * fundamentalBijection n π)

/-- Definitional expansion of `revComplementInvolution`. -/
theorem revComplementInvolution_def (n : ℕ) (π : Perm (Fin n)) :
    revComplementInvolution n π =
      (fundamentalBijection n).symm (Fin.revPerm * fundamentalBijection n π) := by
  rw [revComplementInvolution]

/-- `revComplementInvolution n` is an involution. -/
theorem revComplementInvolution_involutive (n : ℕ) :
    Function.Involutive (revComplementInvolution n) := by
  intro π
  rw [revComplementInvolution_def, revComplementInvolution_def, Equiv.apply_symm_apply,
    ← mul_assoc]
  have hrev2 : (Fin.revPerm : Perm (Fin n)) * Fin.revPerm = 1 := by
    ext x
    simp
  rw [hrev2, one_mul, Equiv.symm_apply_apply]

/-- `revComplementInvolution n` sends `weakExcedanceCount` to `n + 1 - weakExcedanceCount` for
`1 ≤ n`. -/
theorem weakExcedanceCount_revComplementInvolution {n : ℕ} (hn : 1 ≤ n) (π : Perm (Fin n)) :
    (revComplementInvolution n π).weakExcedanceCount = n + 1 - π.weakExcedanceCount := by
  rw [revComplementInvolution_def, fundamentalBijection_symm_apply,
    weakExcedanceCount_fundamentalInvFun hn, ascentCount_revPerm_mul]
  have hsum := (fundamentalBijection n π).descentCount_add_ascentCount
  have hw := weakExcedanceCount_eq_ascentCount_fundamentalBijection_add_one hn π
  have hbounds := one_le_weakExcedanceCount_and_le hn π
  omega

/-- `revComplementInvolution n` sends `posOfMax` to `n + 1 - posOfMax` for `1 ≤ n`. -/
theorem posOfMax_revComplementInvolution {n : ℕ} (hn : 1 ≤ n) (π : Perm (Fin n)) :
    posOfMax (revComplementInvolution n π) = n + 1 - posOfMax π := by
  rw [revComplementInvolution_def, fundamentalBijection_symm_apply, posOfMax_fundamentalInvFun hn]
  have hpm := posOfMax_eq_fundamentalBijection_last hn π
  have hmul : ((Fin.revPerm * fundamentalBijection n π : Perm (Fin n))
      ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩).val =
      n - ((fundamentalBijection n π ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩).val + 1) := by
    rw [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
  have hlt := (fundamentalBijection n π ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩).isLt
  rw [hmul, hpm]
  omega

/-- Lemma 2.6 (`main.tex:230-236`): for `1 ≤ n`, `1 ≤ k ≤ n`, and `1 ≤ j ≤ n`, the involution
`revComplementInvolution n` bijects `{π ∈ W_{n,k} | Q_n(π) = j}` onto
`{π ∈ W_{n,n+1-k} | Q_n(π) = n+1-j}`. -/
theorem card_weakExcFinset_filter_posOfMax_eq {n k j : ℕ} (hn : 1 ≤ n)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    ((weakExcFinset n k).filter fun π ↦ posOfMax π = j).card =
      ((weakExcFinset n (n + 1 - k)).filter fun π ↦ posOfMax π = n + 1 - j).card := by
  refine Finset.card_bij (fun π _ ↦ revComplementInvolution n π) ?_ ?_ ?_
  · intro π hπ
    rw [Finset.mem_filter, mem_weakExcFinset_iff] at hπ ⊢
    rw [weakExcedanceCount_revComplementInvolution hn π, posOfMax_revComplementInvolution hn π,
      hπ.1, hπ.2]
    exact ⟨rfl, rfl⟩
  · intro π₁ _ π₂ _ heq
    exact (revComplementInvolution_involutive n).injective heq
  · intro τ hτ
    rw [Finset.mem_filter, mem_weakExcFinset_iff] at hτ
    refine ⟨revComplementInvolution n τ, ?_, revComplementInvolution_involutive n τ⟩
    rw [Finset.mem_filter, mem_weakExcFinset_iff]
    rw [weakExcedanceCount_revComplementInvolution hn τ, posOfMax_revComplementInvolution hn τ,
      hτ.1, hτ.2]
    exact ⟨by omega, by omega⟩

private lemma card_weakExcFinset_filter_posOfMax_eq_of_le {n k j : ℕ} (hn : 1 ≤ n)
    (hk : k ≤ n + 1) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    ((weakExcFinset n k).filter fun π ↦ posOfMax π = j).card =
      ((weakExcFinset n (n + 1 - k)).filter fun π ↦ posOfMax π = n + 1 - j).card := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · have hleft : (weakExcFinset n 0).filter (fun π ↦ posOfMax π = j) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro π hπ
      have h1 := (one_le_weakExcedanceCount_and_le hn π).1
      rw [Finset.mem_filter, mem_weakExcFinset_iff] at hπ
      omega
    have hright : (weakExcFinset n (n + 1 - 0)).filter (fun π ↦ posOfMax π = n + 1 - j) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro π hπ
      have h2 := (one_le_weakExcedanceCount_and_le hn π).2
      rw [Finset.mem_filter, mem_weakExcFinset_iff] at hπ
      omega
    rw [hleft, hright]
  · by_cases hkn : k ≤ n
    · exact card_weakExcFinset_filter_posOfMax_eq hn hk1 hkn hj1 hjn
    · have hkeq : k = n + 1 := by omega
      subst hkeq
      have hleft : (weakExcFinset n (n + 1)).filter (fun π ↦ posOfMax π = j) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro π hπ
        have h2 := (one_le_weakExcedanceCount_and_le hn π).2
        rw [Finset.mem_filter, mem_weakExcFinset_iff] at hπ
        omega
      have hright :
          (weakExcFinset n (n + 1 - (n + 1))).filter (fun π ↦ posOfMax π = n + 1 - j) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro π hπ
        have h1 := (one_le_weakExcedanceCount_and_le hn π).1
        rw [Finset.mem_filter, mem_weakExcFinset_iff] at hπ
        omega
      rw [hleft, hright]

/-- Theorem 2.5 (part 1, `main.tex:221-227`): factorial row-sum identity
`∑ k ∈ Finset.range (n + 1), eulerianCoeff n k j = (n.factorial : ℤ)` for `1 ≤ n` and `j ≤ n`.
-/
theorem sum_eulerianCoeff_eq_factorial {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) :
    ∑ k ∈ Finset.range (n + 1), eulerianCoeff n k j = (n.factorial : ℤ) := by
  have hstep : ∀ k ∈ Finset.range (n + 1),
      eulerianCoeff n k j =
        (((weakExcFinset n (k + 1)).filter fun π ↦ j < posOfMax π).card : ℤ) +
          (((weakExcFinset n k).filter fun π ↦ posOfMax π ≤ j).card : ℤ) :=
    fun k _ ↦ eulerianCoeff_eq_card_weakExcFinset hn hj
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
  have hshift :
      (∑ k ∈ Finset.range (n + 1),
          (((weakExcFinset n (k + 1)).filter fun π ↦ j < posOfMax π).card : ℤ)) =
        ∑ k ∈ Finset.range (n + 2),
          (((weakExcFinset n k).filter fun π ↦ j < posOfMax π).card : ℤ) := by
    rw [Finset.sum_range_succ' (fun k ↦
      (((weakExcFinset n k).filter fun π ↦ j < posOfMax π).card : ℤ)) (n + 1)]
    have hz : ((weakExcFinset n 0).filter fun π ↦ j < posOfMax π).card = 0 :=
      Nat.eq_zero_of_le_zero
        ((Finset.card_filter_le _ _).trans_eq (card_weakExcFinset_zero_right hn))
    simp [hz]
  have hextend :
      (∑ k ∈ Finset.range (n + 1),
          (((weakExcFinset n k).filter fun π ↦ posOfMax π ≤ j).card : ℤ)) =
        ∑ k ∈ Finset.range (n + 2),
          (((weakExcFinset n k).filter fun π ↦ posOfMax π ≤ j).card : ℤ) := by
    rw [Finset.sum_range_succ (fun k ↦
      (((weakExcFinset n k).filter fun π ↦ posOfMax π ≤ j).card : ℤ)) (n + 1)]
    have hgt : ((weakExcFinset n (n + 1)).filter fun π ↦ posOfMax π ≤ j).card = 0 :=
      Nat.eq_zero_of_le_zero ((Finset.card_filter_le _ _).trans_eq
        (card_weakExcFinset_of_gt hn (Nat.lt_succ_self n)))
    simp [hgt]
  rw [hshift, hextend, ← Finset.sum_add_distrib]
  have hcomb : ∀ k : ℕ,
      (((weakExcFinset n k).filter fun π ↦ j < posOfMax π).card : ℤ) +
          (((weakExcFinset n k).filter fun π ↦ posOfMax π ≤ j).card : ℤ) =
        ((weakExcFinset n k).card : ℤ) := by
    intro k
    have hnot : (weakExcFinset n k).filter (fun π ↦ ¬ j < posOfMax π) =
        (weakExcFinset n k).filter (fun π ↦ posOfMax π ≤ j) := by
      ext π; simp [not_lt]
    have hsum := Finset.card_filter_add_card_filter_not (fun π ↦ j < posOfMax π)
      (s := weakExcFinset n k)
    rw [hnot] at hsum
    exact_mod_cast hsum
  simp_rw [hcomb, ← Nat.cast_sum]
  have hpart :
      ∑ k ∈ Finset.range (n + 2), (weakExcFinset n k).card =
        Fintype.card (Perm (Fin n)) := by
    symm
    rw [← Finset.card_univ]
    refine Finset.card_eq_sum_card_fiberwise (f := fun π : Perm (Fin n) ↦ π.weakExcedanceCount)
      (t := Finset.range (n + 2)) ?_
    intro π _
    rw [Finset.mem_coe, Finset.mem_range]
    have hle := (one_le_weakExcedanceCount_and_le hn π).2
    dsimp only
    omega
  rw [hpart, Fintype.card_perm, Fintype.card_fin]

private lemma card_filter_gt_eq_sum_Ioc {n k j : ℕ} (hn : 1 ≤ n) :
    ((weakExcFinset n k).filter fun π ↦ j < posOfMax π).card =
      ∑ m ∈ Finset.Ioc j n, ((weakExcFinset n k).filter fun π ↦ posOfMax π = m).card := by
  have hpart : (weakExcFinset n k).filter (fun π ↦ j < posOfMax π) =
      (Finset.Ioc j n).biUnion fun m ↦ (weakExcFinset n k).filter fun π ↦ posOfMax π = m := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Ioc]
    constructor
    · rintro ⟨hπ, hgt⟩
      exact ⟨posOfMax π, ⟨hgt, posOfMax_le hn π⟩, hπ, rfl⟩
    · rintro ⟨m, ⟨hm1, _⟩, hπ, rfl⟩
      exact ⟨hπ, hm1⟩
  rw [hpart, Finset.card_biUnion]
  intro m₁ _ m₂ _ hne
  refine Finset.disjoint_left.mpr fun π h1 h2 ↦ ?_
  have hm₁ := (Finset.mem_filter.mp h1).2
  have hm₂ := (Finset.mem_filter.mp h2).2
  exact hne (hm₁.symm.trans hm₂)

private lemma card_filter_le_eq_sum_Icc {n k j : ℕ} (hn : 1 ≤ n) :
    ((weakExcFinset n k).filter fun π ↦ posOfMax π ≤ j).card =
      ∑ m ∈ Finset.Icc 1 j, ((weakExcFinset n k).filter fun π ↦ posOfMax π = m).card := by
  have hpart : (weakExcFinset n k).filter (fun π ↦ posOfMax π ≤ j) =
      (Finset.Icc 1 j).biUnion fun m ↦ (weakExcFinset n k).filter fun π ↦ posOfMax π = m := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨hπ, hle⟩
      exact ⟨posOfMax π, ⟨one_le_posOfMax hn π, hle⟩, hπ, rfl⟩
    · rintro ⟨m, ⟨_, hm2⟩, hπ, rfl⟩
      exact ⟨hπ, hm2⟩
  rw [hpart, Finset.card_biUnion]
  intro m₁ _ m₂ _ hne
  refine Finset.disjoint_left.mpr fun π h1 h2 ↦ ?_
  have hm₁ := (Finset.mem_filter.mp h1).2
  have hm₂ := (Finset.mem_filter.mp h2).2
  exact hne (hm₁.symm.trans hm₂)

/-- Theorem 2.5 (part 2, `main.tex:221-227`): reflection symmetry
`eulerianCoeff n k j = eulerianCoeff n (n - k) (n - j)` for `1 ≤ n`, `k ≤ n`, and `j ≤ n`. -/
theorem eulerianCoeff_symm {n k j : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) (hj : j ≤ n) :
    eulerianCoeff n k j = eulerianCoeff n (n - k) (n - j) := by
  rw [eulerianCoeff_eq_card_weakExcFinset hn hj,
    eulerianCoeff_eq_card_weakExcFinset hn (Nat.sub_le n j),
    card_filter_gt_eq_sum_Ioc hn, card_filter_le_eq_sum_Icc hn,
    card_filter_gt_eq_sum_Ioc hn, card_filter_le_eq_sum_Icc hn]
  have h1 :
      ∑ m ∈ Finset.Ioc j n, ((weakExcFinset n (k + 1)).filter fun π ↦ posOfMax π = m).card =
        ∑ m ∈ Finset.Icc 1 (n - j),
          ((weakExcFinset n (n - k)).filter fun π ↦ posOfMax π = m).card := by
    refine Finset.sum_bij (fun m _ ↦ n + 1 - m) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Ioc] at hm
      rw [Finset.mem_Icc]
      omega
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.mem_Ioc] at hm₁ hm₂
      omega
    · intro m hm
      rw [Finset.mem_Icc] at hm
      refine ⟨n + 1 - m, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm
      rw [Finset.mem_Ioc] at hm
      have heq := card_weakExcFinset_filter_posOfMax_eq_of_le hn (by omega : k + 1 ≤ n + 1)
        (by omega : 1 ≤ m) hm.2
      have hksub : n + 1 - (k + 1) = n - k := by omega
      rwa [hksub] at heq
  have h2 :
      ∑ m ∈ Finset.Icc 1 j, ((weakExcFinset n k).filter fun π ↦ posOfMax π = m).card =
        ∑ m ∈ Finset.Ioc (n - j) n,
          ((weakExcFinset n (n - k + 1)).filter fun π ↦ posOfMax π = m).card := by
    refine Finset.sum_bij (fun m _ ↦ n + 1 - m) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_Ioc]
      omega
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.mem_Icc] at hm₁ hm₂
      omega
    · intro m hm
      rw [Finset.mem_Ioc] at hm
      refine ⟨n + 1 - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm
      rw [Finset.mem_Icc] at hm
      have heq := card_weakExcFinset_filter_posOfMax_eq_of_le hn (by omega : k ≤ n + 1)
        hm.1 (by omega : m ≤ n)
      have hksub : n + 1 - k = n - k + 1 := by omega
      rwa [hksub] at heq
  rw [h1, h2]
  push_cast
  ring

/-- Section 2 Remark (`main.tex:263-275`, Eq. (7)): explicit alternating binomial sum symmetry
for `eulerianCoeff n k j` when `1 ≤ n`, `k ≤ n`, and `j ≤ n`. -/
theorem eulerianCoeff_symm_sum {n k j : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) (hj : j ≤ n) :
    ∑ i ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ i * ((k + 1 - i : ℕ) : ℤ) ^ (n - j) * ((k - i : ℕ) : ℤ) ^ j *
          ((n + 1).choose i : ℤ) =
      ∑ l ∈ Finset.range (n - k + 1),
        (-1 : ℤ) ^ l * ((n + 1 - k - l : ℕ) : ℤ) ^ j * ((n - k - l : ℕ) : ℤ) ^ (n - j) *
          ((n + 1).choose l : ℤ) := by
  have h := eulerianCoeff_symm hn hk hj
  rw [eulerianCoeff_def, eulerianCoeff_def] at h
  have hsub1 : n - (n - j) = j := Nat.sub_sub_self hj
  have hsub2 : ∀ l : ℕ, n - k + 1 - l = n + 1 - k - l := fun l ↦ by omega
  rw [hsub1] at h
  simp_rw [hsub2] at h
  exact h

/-- Concrete evaluation on `Fin 3` (`n = 3, k = 1, j = 1`), verifying the main coefficient
decomposition, level-set involution cardinality, row sum `3! = 6`, and reflection symmetry. -/
theorem mainTheorem_witness_fin3 :
    eulerianCoeff 3 1 1 =
        (((weakExcFinset 3 2).filter fun π ↦ 1 < posOfMax π).card : ℤ) +
          (((weakExcFinset 3 1).filter fun π ↦ posOfMax π ≤ 1).card : ℤ) ∧
      ((weakExcFinset 3 2).filter fun π ↦ posOfMax π = 1).card =
        ((weakExcFinset 3 2).filter fun π ↦ posOfMax π = 3).card ∧
      ∑ k ∈ Finset.range 4, eulerianCoeff 3 k 1 = 6 ∧
      eulerianCoeff 3 1 1 = eulerianCoeff 3 2 2 := by
  decide

end Papers.arxiv_1406_7317
