module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto B. Corcino, Richell O. Celeste,
   Ken Joffaniel M. Gonzales, "Generalized $q$-Stirling numbers and normal ordering",
   arXiv:1407.3343v7, https://arxiv.org/abs/1407.3343v7. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1407_3343.StaircaseDecomposition

import Mathlib.Order.Hom.Set
import Mathlib.Tactic

/-!
# Staircase Rook Factorizations and Generalized $q$-Bell Addition Identities

This module formalizes the classical Bell reduction, the shifted-staircase and staircase
column-decomposition fiber sums, and the recurrence and addition identities for generalized
$q$-Stirling numbers of the second kind and generalized $q$-Bell numbers from Section 4 of
Corcino, Celeste, and Gonzales (`arXiv:1407.3343v7`), proved under standard Lean axioms.

## Main declarations

- `genQStirlingSecond_zero_one_one`, `genQBellPoly_zero_one_one_eq_sum_stirlingSecond`,
  `genQBell_zero_one_one_eq_bell`: reduction at $(s, h, q) = (0, 1, 1)$ to `Nat.stirlingSecond`
  and `Nat.bell`.
- `sum_weight_shiftedStaircaseColDecomp_subset`, `sum_weight_shiftedStaircaseColDecomp_eq`,
  `rookNumber_shiftedStaircase_eq_sum`: shifted-staircase fiber-sum and partition identity.
- `sum_weight_staircaseColDecomp_eq`, `genQStirlingSecond_ssum`, `genQBell_bsum`,
  `genQBell_one_bsum`, `genQBell_bsum_zero_counterexample`: staircase fiber-sum on $J_n$,
  recurrences for $S_{s,h,q}[n, k]$ and $B_{s,h,q}[n]$, $q = 1$ case, and $n = 0$ counterexample.
- `rookNumber_staircase_add_eq_sum`, `genQStirlingSecond_add_left`,
  `genQStirlingSecond_add_left_of_le`, `genQStirlingSecond_add_left_signed`, `genQBell_add`,
  `genQBell_add_signed`, `genQBell_one_add`,
  `genQBell_one_add_classical_stirling_counterexample`, `bell_add_spivey`: column-split rook
  identity on $J_{n + m}$, addition identities, $q = 1$ case, and Spivey's Bell formula.

## Source correspondence

- `main.tex` (`arXiv:1407.3343v7`): Section 4, lines 409--410,
  437--478 (Eqs. (32)--(34), Theorem 16 Eqs. (35)--(36)), and 511--523 (Theorem 18
  Eqs. (37)--(38)).

## Formalization Notes

- In Theorem 16 (`main.tex:454-460`, `arXiv:1407.3343v7`), Eq. (35) requires $1 \le n, 1 \le k$
  and Eq. (36) requires $1 \le n$: at $n = 0$, $S_{s,h,q}[0, 0] = B_{s,h,q}[0] = 1$ while
  $r \le n - 1$ is empty (`genQBell_bsum_zero_counterexample`).
- In Eq. (33) (`main.tex:440`, `arXiv:1407.3343v7`), $S(m, j)$ omits the $(s, h)$ subscript
  (`S_{s,h}(m, j)`, matching `S_{s,h,q}[m, j]` in Eq. (38) at $q = 1$); using
  `Nat.stirlingSecond m j` fails at $(s, h) = (2, 1)$, $(n, m) = (0, 3)$ where $7 \ne 5$
  (`genQBell_one_add_classical_stirling_counterexample`).
-/

public section

namespace Papers.arxiv_1407_3343

section SubcellHelpers

private lemma staircaseBoard_colHeight (n : ℕ) (c : Fin (staircaseBoard n).numCols) :
    (staircaseBoard n).colHeight c = n - 1 - c.val := rfl

private lemma shiftedStaircaseBoard_colHeight (n α : ℕ)
    (c : Fin (shiftedStaircaseBoard n α).numCols) :
    (shiftedStaircaseBoard n α).colHeight c = n - 1 - c.val + α := rfl

private abbrev subcellCap (B : FerrersBoard) (s : ℕ)
    (S : Finset (Fin B.numCols)) (c : Fin B.numCols) : ℕ :=
  B.colHeight c + (S.filter (c < ·)).card * s - (S.filter (c < ·)).card

private lemma rookNumber_eq_subcell_sum {R : Type*} [CommRing R]
    (B : FerrersBoard) (s : ℕ) (h q : R) (k : ℕ) :
    rookNumber B s h q k = ∑ S ∈ (Finset.univ : Finset (Finset (Fin B.numCols))).filter
        (fun S ↦ (∀ c ∈ S, 0 < B.colHeight c) ∧ S.card = k),
      h ^ k * (∏ c ∈ Finset.univ \ S, q ^ subcellCap B s S c) *
        ∏ c ∈ S, QAnalogue.qInt q (subcellCap B s S c) := by
  let term (S : Finset (Fin B.numCols)) : R :=
    h ^ k * (∏ c ∈ Finset.univ \ S, q ^ subcellCap B s S c) *
      ∏ c ∈ S, QAnalogue.qInt q (subcellCap B s S c)
  rw [rookNumber_eq_sum_weight, Finset.sum_filter, Fintype.sum_equiv (placementSubcellEquiv B s) _
    (fun x ↦ if x.1.1.card = k then h ^ k * ∏ c : Fin B.numCols,
      q ^ (if hc : c ∈ x.1.1 then (x.2 ⟨c, hc⟩).val else subcellCap B s x.1.1 c) else 0)
    (fun φ ↦ by
      rw [card_placementSubcellEquiv_fst]; split_ifs with hk
      · rw [← hk, weight_eq_pow_numRooks_mul_prod]; congr 1
        refine Finset.prod_congr rfl fun c _ ↦ ?_; split_ifs with hc
        · rw [placementSubcellEquiv_snd_val]
        · rw [uncanceledSubcells_of_notMem_placementSubcellEquiv φ hc]
      · rfl), Fintype.sum_sigma]
  trans ∑ S : {S : Finset (Fin B.numCols) // ∀ c ∈ S, 0 < B.colHeight c},
      if S.1.card = k then term S.1 else 0
  · refine Finset.sum_congr rfl fun ⟨S, _⟩ _ ↦ ?_; dsimp only; split_ifs with hk
    · have hsplit : ∀ u : (∀ c : S, Fin (subcellCap B s S c.1)),
          (∏ c : Fin B.numCols, q ^ (if hc : c ∈ S then (u ⟨c, hc⟩).val
            else subcellCap B s S c)) =
          (∏ c ∈ Finset.univ \ S, q ^ subcellCap B s S c) * ∏ c : S, q ^ (u c).val := fun u ↦ by
        rw [← Finset.prod_sdiff (Finset.subset_univ S), ← Finset.prod_coe_sort S]
        exact congrArg₂ (· * ·)
          (Finset.prod_congr rfl fun c hc ↦ by simp [(Finset.mem_sdiff.mp hc).2])
          (Finset.prod_congr rfl fun c _ ↦ by simp [c.2])
      simp_rw [hsplit, ← mul_assoc, ← Finset.mul_sum]; dsimp only [term]; congr 1
      rw [← Fintype.prod_sum (fun (c : S) (i : Fin _) ↦ q ^ i.val), ← Finset.prod_coe_sort S]
      exact Finset.prod_congr rfl fun c _ ↦ by
        rw [Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ q ^ m), QAnalogue.qInt_def]
    · simp
  · rw [← Finset.sum_subtype ((Finset.univ : Finset (Finset (Fin B.numCols))).filter
        fun S ↦ ∀ c ∈ S, 0 < B.colHeight c) (fun _ ↦ by simp)
        (fun S ↦ if S.card = k then term S else 0), ← Finset.sum_filter, Finset.filter_filter]

private lemma filter_map_emb {α β : Type*} (S : Finset α) (e : α ↪ β) (P : β → Prop)
    (Q : α → Prop) [DecidablePred P] [DecidablePred Q] (h : ∀ a, P (e a) ↔ Q a) :
    (S.map e).filter P = (S.filter Q).map e := by
  ext x; simp only [Finset.mem_filter, Finset.mem_map]
  exact ⟨by rintro ⟨⟨a, ha, rfl⟩, hp⟩; exact ⟨a, ⟨ha, (h a).mp hp⟩, rfl⟩,
    by rintro ⟨a, ⟨ha, hq⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, (h a).mpr hq⟩⟩

private lemma card_filter_lt_fin {m : ℕ} (i : Fin m) :
    (Finset.univ.filter (i < ·)).card = m - 1 - i.val := by
  rw [← show (Finset.Ico (i.val + 1) m).card = m - 1 - i.val by
    rw [Nat.card_Ico, Nat.sub_sub, add_comm]]; exact Finset.card_bij (fun j _ ↦ j.val)
    (fun j hj ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun x hx ↦ ⟨⟨x, (Finset.mem_Ico.mp hx).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hx).1⟩, rfl⟩)

private lemma card_filter_gt_fin {m : ℕ} (i : Fin m) :
    (Finset.univ.filter (· < i)).card = i.val := by
  rw [← Finset.card_range i.val]; exact Finset.card_bij (fun j _ ↦ j.val)
    (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2) (fun _ _ _ _ h ↦ Fin.ext h)
    fun x hx ↦ ⟨⟨x, lt_trans (Finset.mem_range.mp hx) i.isLt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩

private lemma sum_fin_pow_lt {R : Type*} [CommRing R] (q : R) {N M : ℕ} (hMN : M ≤ N) :
    (∑ u : Fin N, if u.val < M then q ^ u.val else 0) = QAnalogue.qInt q M := by
  rw [Fin.sum_univ_eq_sum_range (fun u ↦ if u < M then q ^ u else 0), QAnalogue.qInt_def,
    ← Finset.sum_subset (Finset.range_mono hMN) fun x _ hx ↦ by simp [Finset.mem_range.mpr.mt hx]]
  exact Finset.sum_congr rfl fun x hx ↦ by simp [Finset.mem_range.mp hx]

private lemma sum_fin_pow_ge {R : Type*} [CommRing R] (q : R) {N M D : ℕ} (hN : N = M + D) :
    (∑ u : Fin N, if M ≤ u.val then q ^ u.val else 0) = q ^ M * QAnalogue.qInt q D := by
  subst hN; rw [Fin.sum_univ_eq_sum_range (fun u ↦ if M ≤ u then q ^ u else 0),
    Finset.sum_range_add, Finset.sum_eq_zero (fun x hx ↦ by
      simp [not_le_of_gt (Finset.mem_range.mp hx)]), zero_add, QAnalogue.qInt_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by simp [pow_add]

private lemma map_univ_orderEmbOfFin {α : Type*} [LinearOrder α] (C : Finset α) {m : ℕ}
    (hC : C.card = m) : Finset.univ.map (C.orderEmbOfFin hC).toEmbedding = C := by
  ext x; have hr := Set.ext_iff.mp (C.range_orderEmbOfFin hC) x
  simp only [Set.mem_range, Finset.mem_coe] at hr; simp [← hr]

private lemma card_filter_orderEmb_lt {n m : ℕ} (C : Finset (Fin n)) (hC : C.card = m)
    (a : Fin m) : (C.filter (C.orderEmbOfFin hC a < ·)).card = m - 1 - a.val := by
  rw [← congrArg (·.filter (C.orderEmbOfFin hC a < ·)) (map_univ_orderEmbOfFin C hC),
    filter_map_emb _ _ (C.orderEmbOfFin hC a < ·) (a < ·)
      fun _ ↦ (C.orderEmbOfFin hC).lt_iff_lt, Finset.card_map, card_filter_lt_fin]

private lemma card_filter_lt_orderEmb {n m : ℕ} (C : Finset (Fin n)) (hC : C.card = m)
    (a : Fin m) : (C.filter (· < C.orderEmbOfFin hC a)).card = a.val := by
  rw [← congrArg (·.filter (· < C.orderEmbOfFin hC a)) (map_univ_orderEmbOfFin C hC),
    filter_map_emb _ _ (· < C.orderEmbOfFin hC a) (· < a)
      fun _ ↦ (C.orderEmbOfFin hC).lt_iff_lt, Finset.card_map, card_filter_gt_fin]

private lemma card_filter_sdiff_add {α : Type*} [DecidableEq α] {A B : Finset α} (hAB : A ⊆ B)
    (P : α → Prop) [DecidablePred P] :
    (B.filter P).card = (A.filter P).card + ((B \ A).filter P).card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1)]
  congr 1; ext x; by_cases hx : x ∈ A <;> simp [hx, show x ∈ A → x ∈ B from fun h ↦ hAB h]

private lemma prod_qInt_colSet {R : Type*} [CommRing R] (q : R) (α s : ℕ)
    {n m : ℕ} (C : Finset (Fin n)) (hC : C.card = m) :
    (∏ c ∈ C, QAnalogue.qInt q (α + s * (C.filter (c < ·)).card)) =
      ∏ i ∈ Finset.range m, QAnalogue.qInt q (α + s * i) := by
  conv_lhs => arg 1; rw [← map_univ_orderEmbOfFin C hC]
  rw [Finset.prod_map]; simp_rw [RelEmbedding.coe_toEmbedding, card_filter_orderEmb_lt C hC]
  rw [← Equiv.prod_comp Fin.revPerm (fun a : Fin m ↦ QAnalogue.qInt q (α + s * (m - 1 - a.val)))]
  simp_rw [show ∀ a : Fin m, m - 1 - (Fin.revPerm a).val = a.val from fun a ↦ by
    rw [Fin.revPerm_apply, Fin.val_rev]; omega]
  exact Fin.prod_univ_eq_prod_range (fun i ↦ QAnalogue.qInt q (α + s * i)) m

private lemma sum_pow_sdiff_filter_card {R : Type*} [CommRing R] (q : R) (s : ℕ) {n r : ℕ}
    (hr : r ≤ n) :
    (∑ C ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun C ↦ C.card = n - r),
      (q ^ s) ^ (∑ i ∈ Finset.univ \ C, (C.filter (i < ·)).card)) =
      QAnalogue.qBinom (q ^ s) n r := by
  rw [← genStirlingA_zero_left_pow (q ^ s) n r,
    genStirlingA_eq_sum_strictMono 0 (fun t ↦ (q ^ s) ^ t) hr]
  refine Finset.sum_nbij' (fun C ↦ if hC : C.card = n - r then C.orderEmbOfFin hC
      else Fin.castLEOrderEmb (Nat.sub_le n r)) (fun g ↦ Finset.univ.map g.toEmbedding)
    (fun _ _ ↦ Finset.mem_univ _) (fun g _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
    (fun C hC ↦ by have hc := (Finset.mem_filter.mp hC).2; simp [hc, map_univ_orderEmbOfFin C hc])
    (fun g _ ↦ by
      have hc : (Finset.univ.map g.toEmbedding).card = n - r := by simp
      simp only [hc, ↓reduceDIte]
      exact RelEmbedding.ext fun a ↦ (congrFun (Finset.orderEmbOfFin_unique hc
        (fun x ↦ Finset.mem_map_of_mem g.toEmbedding (Finset.mem_univ x)) g.strictMono) a).symm)
    fun C hC ↦ ?_
  have hc : C.card = n - r := (Finset.mem_filter.mp hC).2
  simp only [hc, ↓reduceDIte, Pi.zero_apply, zero_add]
  have hswap : (∑ i ∈ Finset.univ \ C, (C.filter (i < ·)).card) =
      ∑ a : Fin (n - r), ((Finset.univ \ C).filter (· < C.orderEmbOfFin hc a)).card := by
    rw [show (∑ i ∈ Finset.univ \ C, (C.filter (i < ·)).card) =
        ∑ j ∈ C, ((Finset.univ \ C).filter (· < j)).card from by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm]
    conv_lhs => arg 1; rw [← map_univ_orderEmbOfFin C hc]
    rw [Finset.sum_map]; rfl
  rw [hswap, ← Finset.prod_pow_eq_pow_sum]; refine Finset.prod_congr rfl fun a _ ↦ ?_
  have h1 := card_filter_sdiff_add (Finset.subset_univ C) (· < C.orderEmbOfFin hc a)
  rw [card_filter_gt_fin (C.orderEmbOfFin hc a), card_filter_lt_orderEmb C hc a] at h1
  congr 1; omega

private lemma shiftedStaircase_capacity_split {n : ℕ} {C S : Finset (Fin n)} (hCS : C ⊆ S)
    (α s : ℕ) (i : Fin n) :
    (n - 1 - i.val + α) + (S.filter (i < ·)).card * s - (S.filter (i < ·)).card =
      (α + s * (C.filter (i < ·)).card) + (((Finset.univ \ C).filter (i < ·)).card +
        ((S \ C).filter (i < ·)).card * s - ((S \ C).filter (i < ·)).card) := by
  have hc1 := card_filter_sdiff_add (Finset.subset_univ C) (i < ·)
  rw [card_filter_lt_fin i] at hc1; have hc2 := card_filter_sdiff_add hCS (i < ·)
  have hle : ((S \ C).filter (i < ·)).card ≤ ((Finset.univ \ C).filter (i < ·)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ fun x hx ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩)
  rw [hc2, add_mul, mul_comm (C.filter (i < ·)).card s]; omega

private lemma prod_ite_forall_eq {ι R : Type*} [Fintype ι] [CommRing R]
    (P : ι → Prop) [∀ i, Decidable (P i)] (f : ι → R) :
    (if ∀ i, P i then ∏ i, f i else 0) = ∏ i, (if P i then f i else 0) := by
  classical
  by_cases h : ∀ i, P i
  · simp [h]
  · rw [ite_eq_right_iff.mpr fun ha ↦ absurd ha h]; push Not at h; obtain ⟨i₀, hi₀⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm

end SubcellHelpers

section ShiftedStaircaseFiber

/-- Fiber-sum identity over all row-creation placements on `shiftedStaircaseBoard n α` with `k`
rooks and fixed shifted-staircase decomposition subset `C ⊆ Fin n` of cardinality `n - r`. -/
theorem sum_weight_shiftedStaircaseColDecomp_subset {R : Type*} [CommRing R]
    (n α s : ℕ) (h q : R) (k : ℕ) {r : ℕ} (hr : r ≤ n) {C : Finset (Fin n)}
    (hC : C.card = n - r) :
    (∑ φ ∈ Finset.univ.filter (fun φ : RowCreationPlacement (shiftedStaircaseBoard n α) s ↦
        φ.numRooks = k ∧ shiftedStaircaseColDecomp φ = C), φ.weight h q) = if n - r ≤ k then
      h ^ (n - r) * q ^ (r * α) * (q ^ s) ^ (∑ i ∈ Finset.univ \ C, (C.filter (i < ·)).card) *
        rookNumber (staircaseBoard r) s h q (k - (n - r)) *
        ∏ i ∈ Finset.range (n - r), QAnalogue.qInt q (α + s * i) else 0 := by
  classical
  let B := shiftedStaircaseBoard n α; let CB : Finset (Fin B.numCols) := C
  let EB : Finset (Fin B.numCols) := Finset.univ \ CB
  let resB (c : Fin B.numCols) : ℕ := α + s * (CB.filter (c < ·)).card
  let remCap (S : Finset (Fin B.numCols)) (c : Fin B.numCols) : ℕ :=
    (EB.filter (c < ·)).card + ((S \ CB).filter (c < ·)).card * s - ((S \ CB).filter (c < ·)).card
  have hcap_split : ∀ {S : Finset (Fin B.numCols)}, CB ⊆ S → ∀ c : Fin B.numCols,
      subcellCap B s S c = resB c + remCap S c := fun {S} hCS c ↦
    shiftedStaircase_capacity_split (C := C) (S := S) hCS α s ⟨c.val, c.isLt⟩
  split_ifs with hk
  · by_cases hα0 : α = 0 ∧ 0 < n - r
    · obtain ⟨rfl, hpos⟩ := hα0; have hCne : C.Nonempty := Finset.card_pos.mp (hC ▸ hpos)
      have hcmax : (C.filter (C.max' hCne < ·)).card = 0 := Finset.card_eq_zero.mpr
        (Finset.filter_eq_empty_iff.mpr fun j hj hlt ↦ not_le_of_gt hlt (Finset.le_max' C j hj))
      rw [Finset.filter_eq_empty_iff.mpr fun φ _ ⟨_, hdecomp⟩ ↦ by
        have hlt := ((isShiftedStaircaseColDecomp_iff φ C).mp
          ((shiftedStaircaseColDecomp_eq_iff φ C).mp hdecomp)).1 (C.max' hCne)
            (Finset.max'_mem C hCne) |>.2
        rw [hcmax, mul_zero, add_zero] at hlt; exact Nat.not_lt_zero _ hlt,
        Finset.sum_empty, Finset.prod_eq_zero (Finset.mem_range.mpr hpos) (by simp), mul_zero]
    · have hCB : CB.card = n - r := hC
      have hC_pos : ∀ c ∈ CB, 0 < B.colHeight c := fun c hc ↦ by
        rw [shiftedStaircaseBoard_colHeight]; rcases Nat.eq_zero_or_pos α with rfl | _
        · exact absurd hc (Finset.card_eq_zero.mp (hCB.trans (by omega)) ▸ Finset.notMem_empty c)
        · omega
      let termS (S : Finset (Fin B.numCols)) : R :=
        h ^ k * (∏ c ∈ Finset.univ \ S, q ^ subcellCap B s S c) *
          (∏ c ∈ CB, QAnalogue.qInt q (resB c)) *
          ∏ c ∈ S \ CB, (q ^ resB c * QAnalogue.qInt q (remCap S c))
      rw [Finset.sum_filter, Fintype.sum_equiv (placementSubcellEquiv B s) _
        (fun x ↦ if x.1.1.card = k ∧ CB ⊆ x.1.1 ∧ (∀ c : x.1.1,
            if c.1 ∈ CB then (x.2 c).val < resB c.1 else resB c.1 ≤ (x.2 c).val) then
            h ^ k * (∏ c ∈ Finset.univ \ x.1.1, q ^ subcellCap B s x.1.1 c) *
              ∏ c : x.1.1, q ^ (x.2 c).val else 0) (fun φ ↦ by
          let x := placementSubcellEquiv B s φ
          have hiff : (φ.numRooks = k ∧ shiftedStaircaseColDecomp φ = C) ↔
              (x.1.1.card = k ∧ CB ⊆ x.1.1 ∧ ∀ c : x.1.1,
                if c.1 ∈ CB then (x.2 c).val < resB c.1 else resB c.1 ≤ (x.2 c).val) := by
            rw [← card_placementSubcellEquiv_fst φ, shiftedStaircaseColDecomp_eq_iff,
              isShiftedStaircaseColDecomp_iff]
            refine and_congr_right fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨fun c hc ↦ ?_, fun ⟨c, hcS⟩ ↦ ?_⟩,
              fun ⟨hCS, hall⟩ ↦ ⟨fun i hi ↦ ?_, fun i hiC ↦ ?_⟩⟩
            · rw [placementSubcellEquiv_fst φ]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, (h1 ⟨c.val, c.isLt⟩ hc).1⟩
            · split_ifs with hcC <;> rw [placementSubcellEquiv_snd_val]
              · exact (h1 ⟨c.val, c.isLt⟩ hcC).2
              · exact h2 ⟨c.val, c.isLt⟩ hcC
            · let c : Fin B.numCols := ⟨i.val, i.isLt⟩; have hcS : c ∈ x.1.1 := hCS hi
              have hm := hcS; rw [placementSubcellEquiv_fst, Finset.mem_filter] at hm
              have hsp := hall ⟨c, hcS⟩
              rw [ite_eq_left_iff.mpr fun h ↦ absurd (show c ∈ CB from hi) h,
                placementSubcellEquiv_snd_val] at hsp; exact ⟨hm.2, hsp⟩
            · let c : Fin B.numCols := ⟨i.val, i.isLt⟩; have hcCB : c ∉ CB := hiC
              by_cases hcS : c ∈ x.1.1
              · have hsp := hall ⟨c, hcS⟩; rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hcCB,
                  placementSubcellEquiv_snd_val] at hsp
              · change resB c ≤ uncanceledSubcells φ c
                rw [uncanceledSubcells_of_notMem_placementSubcellEquiv φ hcS]
                change resB c ≤ subcellCap B s x.1.1 c
                rw [hcap_split hCS c]; exact Nat.le_add_right _ _
          by_cases hcond : φ.numRooks = k ∧ shiftedStaircaseColDecomp φ = C
          · have hcond' := hiff.mp hcond; rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h,
              ite_eq_left_iff.mpr fun h ↦ absurd hcond' h,
              weight_eq_pow_numRooks_mul_prod, hcond.1, mul_assoc]; congr 1
            rw [← Finset.prod_sdiff (Finset.subset_univ x.1.1), ← Finset.prod_coe_sort x.1.1]
            exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun c hc ↦ by
                rw [uncanceledSubcells_of_notMem_placementSubcellEquiv φ
                  (Finset.mem_sdiff.mp hc).2])
              (Finset.prod_congr rfl fun c _ ↦ by rw [placementSubcellEquiv_snd_val])
          · have hcond' : ¬ (x.1.1.card = k ∧ CB ⊆ x.1.1 ∧ _) := fun hc ↦ hcond (hiff.mpr hc)
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond,
              ite_eq_right_iff.mpr fun h ↦ absurd h hcond']), Fintype.sum_sigma]
      trans ∑ S ∈ (Finset.univ : Finset (Finset (Fin B.numCols))).filter
          (fun S ↦ (∀ c ∈ S, 0 < B.colHeight c) ∧ (S.card = k ∧ CB ⊆ S)), termS S
      · trans ∑ S : {S : Finset (Fin B.numCols) // ∀ c ∈ S, 0 < B.colHeight c},
            if S.1.card = k ∧ CB ⊆ S.1 then termS S.1 else 0
        · refine Finset.sum_congr rfl fun ⟨S, _⟩ _ ↦ ?_; dsimp only; split_ifs with hSC
          · obtain ⟨hkS, hCS⟩ := hSC
            have hsimp : ∀ u : (∀ c : S, Fin (subcellCap B s S c.1)), (if S.card = k ∧ CB ⊆ S ∧
                  ∀ c : S, if c.1 ∈ CB then (u c).val < resB c.1 else resB c.1 ≤ (u c).val
                then h ^ k * (∏ c ∈ Finset.univ \ S, q ^ subcellCap B s S c) *
                  ∏ c : S, q ^ (u c).val else 0) =
                (h ^ k * ∏ c ∈ Finset.univ \ S, q ^ subcellCap B s S c) * ∏ c : S,
                  if (if c.1 ∈ CB then (u c).val < resB c.1 else resB c.1 ≤ (u c).val)
                  then q ^ (u c).val else 0 := fun u ↦ by
              simp only [hkS, hCS, true_and]; rw [← prod_ite_forall_eq]; split_ifs <;> simp
            simp_rw [hsimp, ← Finset.mul_sum, ← Fintype.prod_sum (fun (c : S) (u : Fin _) ↦
              if (if c.1 ∈ CB then u.val < resB c.1 else resB c.1 ≤ u.val)
              then q ^ u.val else 0)]
            rw [Finset.prod_coe_sort S (fun c ↦ ∑ u : Fin (subcellCap B s S c),
                if (if c ∈ CB then u.val < resB c else resB c ≤ u.val) then q ^ u.val else 0),
              ← Finset.prod_sdiff hCS]
            dsimp only [termS]; rw [mul_assoc (_ * _), mul_comm (∏ c ∈ S \ CB, _)]; congr 2
            · exact Finset.prod_congr rfl fun c hc ↦ by
                simp only [hc, ↓reduceIte]
                exact sum_fin_pow_lt q (by rw [hcap_split hCS c]; exact Nat.le_add_right _ _)
            · exact Finset.prod_congr rfl fun c hc ↦ by
                simp only [(Finset.mem_sdiff.mp hc).2, ↓reduceIte]
                exact sum_fin_pow_ge q (hcap_split hCS c)
          · exact Finset.sum_eq_zero fun _ _ ↦
              ite_eq_right_iff.mpr fun ⟨h1, h2, _⟩ ↦ absurd ⟨h1, h2⟩ hSC
        · rw [← Finset.sum_subtype ((Finset.univ : Finset (Finset (Fin B.numCols))).filter
              fun S ↦ ∀ c ∈ S, 0 < B.colHeight c) (fun _ ↦ by simp)
              (fun S ↦ if S.card = k ∧ CB ⊆ S then termS S else 0),
            ← Finset.sum_filter, Finset.filter_filter]
      · let R' := staircaseBoard r; have hEB_r : EB.card = r := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ CB), Finset.card_univ,
            Fintype.card_fin, hCB]; change n - (n - r) = r; omega
        have hEB_card : EB.card = R'.numCols := hEB_r
        let eB : Fin R'.numCols ↪o Fin B.numCols := EB.orderEmbOfFin hEB_card
        have hEB_prod : (∏ c ∈ EB, q ^ resB c) =
            q ^ (r * α) * (q ^ s) ^ (∑ i ∈ Finset.univ \ C, (C.filter (i < ·)).card) := by
          dsimp only [resB]; simp_rw [pow_add, Finset.prod_mul_distrib, Finset.prod_const, hEB_r,
            ← pow_mul, mul_comm α r, pow_mul, Finset.prod_pow_eq_pow_sum]; rfl
        let subF (S : Finset (Fin B.numCols)) : R :=
          h ^ (k - (n - r)) * (∏ c ∈ EB \ (S \ CB), q ^ remCap S c) *
            ∏ c ∈ S \ CB, QAnalogue.qInt q (remCap S c)
        rw [Finset.sum_congr rfl (fun S hS ↦ show termS S = (h ^ (n - r) * q ^ (r * α) *
              (q ^ s) ^ (∑ i ∈ Finset.univ \ C, (C.filter (i < ·)).card) *
              (∏ i ∈ Finset.range (n - r), QAnalogue.qInt q (α + s * i))) * subF S from by
            obtain ⟨_, _, _, hCS⟩ := Finset.mem_filter.mp hS
            have hsdiff_eq : Finset.univ \ S = EB \ (S \ CB) := by
              ext c; by_cases hcC : c ∈ CB <;>
                simp [EB, hcC, show c ∈ CB → c ∈ S from fun h ↦ hCS h]
            have hsplit_sdiff : (∏ c ∈ Finset.univ \ S, q ^ subcellCap B s S c) =
                (∏ c ∈ EB \ (S \ CB), q ^ resB c) * ∏ c ∈ EB \ (S \ CB), q ^ remCap S c := by
              rw [hsdiff_eq, ← Finset.prod_mul_distrib]
              exact Finset.prod_congr rfl fun c _ ↦ by rw [← pow_add, hcap_split hCS c]
            have hEB_fac : (∏ c ∈ EB \ (S \ CB), q ^ resB c) * (∏ c ∈ S \ CB, q ^ resB c) =
                ∏ c ∈ EB, q ^ resB c := Finset.prod_sdiff fun c hc ↦
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, (Finset.mem_sdiff.mp hc).2⟩
            rw [hEB_prod] at hEB_fac; dsimp only [termS]
            rw [hsplit_sdiff, Finset.prod_mul_distrib, prod_qInt_colSet q α s CB hCB,
              show h ^ k = h ^ (n - r) * h ^ (k - (n - r)) by rw [← pow_add]; congr 1; omega,
              show (h ^ (n - r) * h ^ (k - (n - r))) *
                  ((∏ c ∈ EB \ (S \ CB), q ^ resB c) * ∏ c ∈ EB \ (S \ CB), q ^ remCap S c) *
                  (∏ i ∈ Finset.range (n - r), QAnalogue.qInt q (α + s * i)) *
                  ((∏ c ∈ S \ CB, q ^ resB c) * ∏ c ∈ S \ CB, QAnalogue.qInt q (remCap S c)) =
                h ^ (n - r) * ((∏ c ∈ EB \ (S \ CB), q ^ resB c) * ∏ c ∈ S \ CB, q ^ resB c) *
                  (∏ i ∈ Finset.range (n - r), QAnalogue.qInt q (α + s * i)) * subF S by
                dsimp only [subF]; ring, hEB_fac]; ring), ← Finset.mul_sum]
        suffices hrem : (∑ S ∈ (Finset.univ : Finset (Finset (Fin B.numCols))).filter
              (fun S ↦ (∀ c ∈ S, 0 < B.colHeight c) ∧ (S.card = k ∧ CB ⊆ S)), subF S) =
            rookNumber R' s h q (k - (n - r)) by rw [hrem]; ring
        have hrem_eq : (∑ S ∈ (Finset.univ : Finset (Finset (Fin B.numCols))).filter
              (fun S ↦ (∀ c ∈ S, 0 < B.colHeight c) ∧ (S.card = k ∧ CB ⊆ S)), subF S) =
            ∑ S ∈ (Finset.univ : Finset (Finset (Fin B.numCols))).filter
              (fun S ↦ (∀ c ∈ S \ CB, 0 < (EB.filter (c < ·)).card) ∧ (S.card = k ∧ CB ⊆ S)),
              subF S := by
          symm; refine Finset.sum_subset (fun S hS ↦ ?_) (fun S hS1 hS2 ↦ ?_)
          · obtain ⟨_, hposE, hkS, hCS⟩ := Finset.mem_filter.mp hS
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ S, fun c hc ↦ ?_, hkS, hCS⟩
            by_cases hcC : c ∈ CB
            · exact hC_pos c hcC
            · obtain ⟨c', hc'⟩ := Finset.card_pos.mp (hposE c (Finset.mem_sdiff.mpr ⟨hc, hcC⟩))
              have : c.val < c'.val := (Finset.mem_filter.mp hc').2
              have : c'.val < n := c'.isLt; rw [shiftedStaircaseBoard_colHeight]; omega
          · obtain ⟨_, _, hkS, hCS⟩ := Finset.mem_filter.mp hS1
            have hnot : ¬ ∀ c ∈ S \ CB, 0 < (EB.filter (c < ·)).card :=
              fun hp ↦ hS2 (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hp, hkS, hCS⟩)
            push Not at hnot; obtain ⟨c₀, hc₀, hle0⟩ := hnot
            have h0 : (EB.filter (c₀ < ·)).card = 0 := Nat.eq_zero_of_le_zero hle0
            have hsub0 : ((S \ CB).filter (c₀ < ·)).card = 0 :=
              Nat.eq_zero_of_le_zero (h0 ▸ Finset.card_le_card (Finset.filter_subset_filter _
                fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩))
            dsimp only [subF, remCap]
            rw [Finset.prod_eq_zero hc₀ (by rw [h0, hsub0]; simp), mul_zero]
        rw [rookNumber_eq_subcell_sum R' s h q (k - (n - r)), hrem_eq]
        have heB_mem : ∀ c ∈ EB, ∃ p, eB p = c := fun c hc ↦
          Finset.mem_map.mp (map_univ_orderEmbOfFin EB hEB_card ▸ hc) |> fun ⟨p, _, hp⟩ ↦ ⟨p, hp⟩
        have hmap_S' : ∀ S : Finset (Fin B.numCols),
            (Finset.univ.filter fun p : Fin R'.numCols ↦ eB p ∈ S).map eB.toEmbedding = S \ CB :=
          fun S ↦ by
            ext c; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              RelEmbedding.coe_toEmbedding, Finset.mem_sdiff]
            exact ⟨by rintro ⟨p, hpS, rfl⟩; exact ⟨hpS,
              (Finset.mem_sdiff.mp (EB.orderEmbOfFin_mem hEB_card p)).2⟩, fun ⟨hcS, hcC⟩ ↦ by
              obtain ⟨p, rfl⟩ := heB_mem c (Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcC⟩)
              exact ⟨p, hcS, rfl⟩⟩
        refine Finset.sum_nbij' (fun S ↦ Finset.univ.filter fun p : Fin R'.numCols ↦ eB p ∈ S)
          (fun S' ↦ CB ∪ S'.map eB.toEmbedding) ?_ ?_ ?_ ?_ ?_
        · intro S hS; obtain ⟨_, hposE, hkS, hCS⟩ := Finset.mem_filter.mp hS
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun p hp ↦ ?_, ?_⟩⟩
          · have hpos := hposE (eB p) (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hp).2,
              (Finset.mem_sdiff.mp (EB.orderEmbOfFin_mem hEB_card p)).2⟩)
            rwa [card_filter_orderEmb_lt EB hEB_card p] at hpos
          · rw [← Finset.card_map eB.toEmbedding, hmap_S' S, Finset.card_sdiff_of_subset hCS,
              hkS, hCB]
        · intro S' hS'; obtain ⟨_, hpos', hk'⟩ := Finset.mem_filter.mp hS'
          have hdisj : Disjoint CB (S'.map eB.toEmbedding) :=
            Finset.disjoint_left.mpr fun c hcC hcM ↦ by
              obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hcM
              exact (Finset.mem_sdiff.mp (EB.orderEmbOfFin_mem hEB_card p)).2 hcC
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c hc ↦ ?_, ?_,
            Finset.subset_union_left⟩
          · rw [Finset.union_sdiff_cancel_left hdisj] at hc
            obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hc
            change 0 < (EB.filter (eB p < ·)).card
            rw [card_filter_orderEmb_lt EB hEB_card p]; exact hpos' p hp
          · rw [Finset.card_union_of_disjoint hdisj, hCB, Finset.card_map, hk']; omega
        · intro S hS; obtain ⟨_, _, _, hCS⟩ := Finset.mem_filter.mp hS; ext c
          simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
            true_and, RelEmbedding.coe_toEmbedding]
          exact ⟨fun h ↦ h.elim (fun hc ↦ hCS hc) (by rintro ⟨p, hpS, rfl⟩; exact hpS),
            fun hcS ↦ by
              by_cases hcC : c ∈ CB
              · exact Or.inl hcC
              · obtain ⟨p, rfl⟩ := heB_mem c (Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcC⟩)
                exact Or.inr ⟨p, hcS, rfl⟩⟩
        · intro S' _; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_union, Finset.mem_map, RelEmbedding.coe_toEmbedding]
          exact ⟨fun h ↦ h.elim (fun hcC ↦ absurd hcC
            (Finset.mem_sdiff.mp (EB.orderEmbOfFin_mem hEB_card p)).2)
            fun ⟨p', hp', heq⟩ ↦ eB.injective heq ▸ hp', fun hp ↦ Or.inr ⟨p, hp, rfl⟩⟩
        · intro S _; dsimp only [subF, remCap]
          let S' := Finset.univ.filter fun p : Fin R'.numCols ↦ eB p ∈ S
          have hmap_sdiff : (Finset.univ \ S').map eB.toEmbedding = EB \ (S \ CB) := by
            ext c; simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and,
              RelEmbedding.coe_toEmbedding, ← hmap_S' S, S']
            exact ⟨by rintro ⟨p, hp, rfl⟩; exact ⟨EB.orderEmbOfFin_mem hEB_card p,
              fun ⟨p', hp', heq⟩ ↦ hp (eB.injective heq ▸ hp')⟩, fun ⟨hcEB, hnot⟩ ↦ by
              obtain ⟨p, rfl⟩ := heB_mem c hcEB; exact ⟨p, fun hp ↦ hnot ⟨p, hp, rfl⟩, rfl⟩⟩
          have hterm_eq : ∀ p : Fin R'.numCols, (EB.filter (eB p < ·)).card +
              ((S \ CB).filter (eB p < ·)).card * s - ((S \ CB).filter (eB p < ·)).card =
              subcellCap R' s S' p := fun p ↦ by
            rw [card_filter_orderEmb_lt EB hEB_card, ← hmap_S' S,
              filter_map_emb _ _ (eB p < ·) (p < ·) fun _ ↦ eB.lt_iff_lt, Finset.card_map]; rfl
          refine congrArg₂ (· * ·) (congrArg _ ?_) ?_
          · conv_lhs => arg 1; rw [← hmap_sdiff]
            rw [Finset.prod_map]; exact Finset.prod_congr rfl fun p _ ↦ by
              dsimp only [RelEmbedding.coe_toEmbedding]; rw [hterm_eq p]
          · conv_lhs => arg 1; rw [← hmap_S' S]
            rw [Finset.prod_map]; exact Finset.prod_congr rfl fun p _ ↦ by
              dsimp only [RelEmbedding.coe_toEmbedding]; rw [hterm_eq p]
  · rw [Finset.filter_eq_empty_iff.mpr fun φ _ ⟨hnum_eq, hdecomp⟩ ↦ hk (by
      rw [← hC, ← hnum_eq, ← card_placementSubcellEquiv_fst φ]
      refine Finset.card_le_card fun c hc ↦ ?_
      have his := ((isShiftedStaircaseColDecomp_iff φ C).mp
        ((shiftedStaircaseColDecomp_eq_iff φ C).mp hdecomp)).1 ⟨c.val, c.isLt⟩ hc |>.1
      rw [placementSubcellEquiv_fst]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, his⟩),
      Finset.sum_empty]

/-- Fiber-sum identity over all row-creation placements on `shiftedStaircaseBoard n α` with `k`
rooks whose shifted-staircase column decomposition subset has cardinality `n - r` (`r ≤ n`). -/
theorem sum_weight_shiftedStaircaseColDecomp_eq {R : Type*} [CommRing R]
    (n α s : ℕ) (h q : R) (k : ℕ) {r : ℕ} (hr : r ≤ n) :
    (∑ φ ∈ Finset.univ.filter (fun φ : RowCreationPlacement (shiftedStaircaseBoard n α) s ↦
        φ.numRooks = k ∧ (shiftedStaircaseColDecomp φ).card = n - r), φ.weight h q) =
      if n - r ≤ k then
        h ^ (n - r) * q ^ (r * α) * QAnalogue.qBinom (q ^ s) n r *
          rookNumber (staircaseBoard r) s h q (k - (n - r)) *
          ∏ i ∈ Finset.range (n - r), QAnalogue.qInt q (α + s * i)
      else 0 := by
  classical
  have hpart : (∑ φ ∈ Finset.univ.filter
      (fun φ : RowCreationPlacement (shiftedStaircaseBoard n α) s ↦
        φ.numRooks = k ∧ (shiftedStaircaseColDecomp φ).card = n - r), φ.weight h q) =
      ∑ C ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun C ↦ C.card = n - r),
        ∑ φ ∈ Finset.univ.filter (fun φ : RowCreationPlacement (shiftedStaircaseBoard n α) s ↦
          φ.numRooks = k ∧ shiftedStaircaseColDecomp φ = C), φ.weight h q := by
    rw [← Finset.sum_biUnion]
    · exact Finset.sum_congr (by ext φ; simp [and_comm]) fun _ _ ↦ rfl
    · exact fun C₁ _ C₂ _ hne ↦ Finset.disjoint_left.mpr fun φ h1 h2 ↦
        hne (((Finset.mem_filter.mp h1).2.2).symm.trans (Finset.mem_filter.mp h2).2.2)
  rw [hpart]; split_ifs with hk
  · rw [Finset.sum_congr rfl fun C hC ↦ by
      rw [sum_weight_shiftedStaircaseColDecomp_subset n α s h q k hr (Finset.mem_filter.mp hC).2,
        ite_eq_left_iff.mpr fun h ↦ absurd hk h]]
    trans (h ^ (n - r) * q ^ (r * α) * rookNumber (staircaseBoard r) s h q (k - (n - r)) *
        ∏ i ∈ Finset.range (n - r), QAnalogue.qInt q (α + s * i)) *
        ∑ C ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun C ↦ C.card = n - r),
          (q ^ s) ^ (∑ i ∈ Finset.univ \ C, (C.filter (i < ·)).card)
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [sum_pow_sdiff_filter_card q s hr]; ring
  · exact Finset.sum_eq_zero fun C hC ↦ by
      rw [sum_weight_shiftedStaircaseColDecomp_subset n α s h q k hr (Finset.mem_filter.mp hC).2,
        ite_eq_right_iff.mpr fun h ↦ absurd h hk]

/-- Partition identity for row-creation rook numbers on the shifted staircase board
`shiftedStaircaseBoard n α` over any commutative ring `R` and all parameters `n α s k : ℕ`. -/
theorem rookNumber_shiftedStaircase_eq_sum {R : Type*} [CommRing R]
    (n α s : ℕ) (h q : R) (k : ℕ) :
    rookNumber (shiftedStaircaseBoard n α) s h q k = ∑ r ∈ Finset.Icc (n - k) n,
      h ^ (n - r) * q ^ (r * α) * QAnalogue.qBinom (q ^ s) n r *
        rookNumber (staircaseBoard r) s h q (k - (n - r)) *
        ∏ i ∈ Finset.range (n - r), QAnalogue.qInt q (α + s * i) := by
  classical
  rcases lt_or_ge n k with hnk | hkn
  · rw [rookNumber_eq_zero_of_numCols_lt _ _ _ _ hnk]; symm
    refine Finset.sum_eq_zero fun r hr ↦ ?_; have hrn : r ≤ n := (Finset.mem_Icc.mp hr).2
    rw [rookNumber_eq_zero_of_numCols_lt (staircaseBoard r) s h q (by change r < _; omega)]; ring
  · rw [rookNumber_eq_sum_weight]; trans ∑ r ∈ Finset.Icc (n - k) n, ∑ φ ∈ Finset.univ.filter
        (fun φ : RowCreationPlacement (shiftedStaircaseBoard n α) s ↦
          φ.numRooks = k ∧ (shiftedStaircaseColDecomp φ).card = n - r), φ.weight h q
    · rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr (Finset.ext fun φ ↦ ?_) fun _ _ ↦ rfl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_biUnion, Finset.mem_Icc]; refine ⟨fun hkφ ↦ ?_, fun ⟨_, _, hkφ, _⟩ ↦ hkφ⟩
        have hle_n : (shiftedStaircaseColDecomp φ).card ≤ n :=
          (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
        have hle_k : (shiftedStaircaseColDecomp φ).card ≤ k := by
          rw [← hkφ, ← card_placementSubcellEquiv_fst φ]; refine Finset.card_le_card fun i hi ↦ ?_
          rw [placementSubcellEquiv_fst]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ((isShiftedStaircaseColDecomp_iff φ _).mp
              ((shiftedStaircaseColDecomp_eq_iff φ _).mp rfl)).1 i hi |>.1⟩
        exact ⟨n - (shiftedStaircaseColDecomp φ).card, ⟨by omega, by omega⟩, hkφ, by omega⟩
      · intro r₁ hr₁ r₂ hr₂ hne
        have h1 : r₁ ≤ n := (Finset.mem_Icc.mp hr₁).2
        have h2 : r₂ ≤ n := (Finset.mem_Icc.mp hr₂).2
        exact Finset.disjoint_left.mpr fun φ hm1 hm2 ↦ hne (by
          have := (Finset.mem_filter.mp hm1).2.2; have := (Finset.mem_filter.mp hm2).2.2; omega)
    · refine Finset.sum_congr rfl fun r hr ↦ ?_; obtain ⟨_, hr2⟩ := Finset.mem_Icc.mp hr
      rw [sum_weight_shiftedStaircaseColDecomp_eq n α s h q k hr2,
        ite_eq_left_iff.mpr fun h ↦ absurd (by omega : n - r ≤ k) h]

end ShiftedStaircaseFiber

section FirstIdentity

private abbrev SubcellSigma (B : FerrersBoard) (s : ℕ) : Type :=
  Σ S : {S : Finset (Fin B.numCols) // ∀ c ∈ S, 0 < B.colHeight c}, ∀ c : S.1,
    Fin (subcellCap B s S.1 c.1)

private lemma subcellSigma_mk_eq {α : Type*} {P : Finset α → Prop} {F : Finset α → α → ℕ}
    {s₁ s₂ : {S : Finset α // P S}} {u₁ : ∀ c : s₁.1, Fin (F s₁.1 c.1)}
    {u₂ : ∀ c : s₂.1, Fin (F s₂.1 c.1)} (hS : s₁.1 = s₂.1)
    (hu : ∀ (c : α) (hc₁ : c ∈ s₁.1) (hc₂ : c ∈ s₂.1), (u₁ ⟨c, hc₁⟩).val = (u₂ ⟨c, hc₂⟩).val) :
    (⟨s₁, u₁⟩ : Σ S : {S // P S}, ∀ c : S.1, Fin (F S.1 c.1)) = ⟨s₂, u₂⟩ := by
  rcases s₁ with ⟨S₁, p₁⟩; rcases s₂ with ⟨S₂, p₂⟩
  dsimp only at hS hu; subst hS; cases Subsingleton.elim p₁ p₂
  congr 1; funext c; exact Fin.ext (hu c.1 c.2 c.2)

private abbrev staircaseSuccEmb (m : ℕ) :
    Fin (shiftedStaircaseBoard m 1).numCols ↪ Fin (staircaseBoard (m + 1)).numCols :=
  ⟨fun c ↦ ⟨c.val, lt_trans (by change c.val < m; exact c.isLt) (Nat.lt_succ_self m)⟩,
    fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩

private lemma staircaseSuccEmb_cap (m s : ℕ)
    (S₀ : Finset (Fin (shiftedStaircaseBoard m 1).numCols))
    (c : Fin (shiftedStaircaseBoard m 1).numCols) :
    subcellCap (staircaseBoard (m + 1)) s (S₀.map (staircaseSuccEmb m))
        (staircaseSuccEmb m c) = subcellCap (shiftedStaircaseBoard m 1) s S₀ c := by
  have hc_lt : c.val < m := c.isLt
  rw [subcellCap, subcellCap, filter_map_emb _ _ (staircaseSuccEmb m c < ·) (c < ·)
    fun _ ↦ Fin.lt_def, Finset.card_map, staircaseBoard_colHeight,
    shiftedStaircaseBoard_colHeight]
  change (m + 1 - 1 - c.val) + _ - _ = (m - 1 - c.val + 1) + _ - _; omega

private lemma staircaseSuccEmb_map_of_pos (m : ℕ)
    {S : Finset (Fin (staircaseBoard (m + 1)).numCols)}
    (hS : ∀ c ∈ S, 0 < (staircaseBoard (m + 1)).colHeight c) :
    (Finset.univ.filter fun c ↦ staircaseSuccEmb m c ∈ S).map (staircaseSuccEmb m) = S := by
  ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨by rintro ⟨c, hc, rfl⟩; exact hc, fun hx ↦ ?_⟩
  have hxpos := hS x hx; rw [staircaseBoard_colHeight] at hxpos
  exact ⟨⟨x.val, by change x.val < m; omega⟩, hx, Fin.ext rfl⟩

private def subcellStaircaseSuccToFun (m s : ℕ)
    (x : SubcellSigma (staircaseBoard (m + 1)) s) : SubcellSigma (shiftedStaircaseBoard m 1) s :=
  ⟨⟨Finset.univ.filter fun c ↦ staircaseSuccEmb m c ∈ x.1.1,
    fun c _ ↦ by rw [shiftedStaircaseBoard_colHeight]; omega⟩,
    fun ⟨c, hc⟩ ↦ (x.2 ⟨staircaseSuccEmb m c, (Finset.mem_filter.mp hc).2⟩).cast
      ((congrArg (subcellCap (staircaseBoard (m + 1)) s · (staircaseSuccEmb m c))
        (staircaseSuccEmb_map_of_pos m x.1.2).symm).trans (staircaseSuccEmb_cap m s _ c))⟩

private def subcellStaircaseSuccInvFun (m s : ℕ)
    (y : SubcellSigma (shiftedStaircaseBoard m 1) s) : SubcellSigma (staircaseBoard (m + 1)) s :=
  ⟨⟨y.1.1.map (staircaseSuccEmb m), fun z hz ↦ by
    obtain ⟨c, _, rfl⟩ := Finset.mem_map.mp hz; have : c.val < m := c.isLt
    rw [staircaseBoard_colHeight]; change 0 < m + 1 - 1 - c.val; omega⟩, fun ⟨z, hz⟩ ↦
    let c : Fin (shiftedStaircaseBoard m 1).numCols :=
      ⟨z.val, by obtain ⟨c', _, rfl⟩ := Finset.mem_map.mp hz; exact c'.isLt⟩
    have hcS₀ : c ∈ y.1.1 := by
      obtain ⟨c', hc', heq⟩ := Finset.mem_map.mp hz
      exact (staircaseSuccEmb m).injective
        (heq.trans (Fin.ext rfl : z = staircaseSuccEmb m c)) ▸ hc'
    (y.2 ⟨c, hcS₀⟩).cast ((staircaseSuccEmb_cap m s y.1.1 c).symm.trans (congrArg
      (subcellCap (staircaseBoard (m + 1)) s (y.1.1.map (staircaseSuccEmb m)) ·)
      (Fin.ext rfl : staircaseSuccEmb m c = z)))⟩

private noncomputable def subcellStaircaseSuccEquiv (m s : ℕ) :
    SubcellSigma (staircaseBoard (m + 1)) s ≃ SubcellSigma (shiftedStaircaseBoard m 1) s where
  toFun := subcellStaircaseSuccToFun m s; invFun := subcellStaircaseSuccInvFun m s
  left_inv x := by
    rcases x with ⟨s₂, u₂⟩
    refine subcellSigma_mk_eq (staircaseSuccEmb_map_of_pos m s₂.2) fun z hz₁ _ ↦ ?_
    obtain ⟨c, _, rfl⟩ := Finset.mem_map.mp hz₁; rfl
  right_inv y := by
    rcases y with ⟨s₂, u₂⟩; refine subcellSigma_mk_eq ?_ (fun _ _ _ ↦ rfl)
    ext c; simp only [subcellStaircaseSuccInvFun, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map]
    exact ⟨by rintro ⟨c', hc', heq⟩; rwa [← (staircaseSuccEmb m).injective heq],
      fun hc ↦ ⟨c, hc, rfl⟩⟩

private noncomputable def staircaseSuccEquiv (m s : ℕ) :
    RowCreationPlacement (staircaseBoard (m + 1)) s ≃
      RowCreationPlacement (shiftedStaircaseBoard m 1) s :=
  (placementSubcellEquiv (staircaseBoard (m + 1)) s).trans ((subcellStaircaseSuccEquiv m s).trans
    (placementSubcellEquiv (shiftedStaircaseBoard m 1) s).symm)

private lemma staircaseSuccEquiv_props {R : Type*} [CommRing R] (m s : ℕ) (h q : R)
    (φ : RowCreationPlacement (staircaseBoard (m + 1)) s) :
    (staircaseSuccEquiv m s φ).numRooks = φ.numRooks ∧
    shiftedStaircaseColDecomp (staircaseSuccEquiv m s φ) = staircaseColDecomp φ ∧
    (staircaseSuccEquiv m s φ).weight h q = φ.weight h q := by
  let ψ := staircaseSuccEquiv m s φ; let x := placementSubcellEquiv (staircaseBoard (m + 1)) s φ
  let y := placementSubcellEquiv (shiftedStaircaseBoard m 1) s ψ
  have happ : y = subcellStaircaseSuccEquiv m s x :=
    Equiv.apply_symm_apply (placementSubcellEquiv (shiftedStaircaseBoard m 1) s) _
  let emb := staircaseSuccEmb m
  have hyS : y.1.1 = Finset.univ.filter fun c ↦ emb c ∈ x.1.1 := congrArg (fun z ↦ z.1.1) happ
  have hmap_x : y.1.1.map emb = x.1.1 := by rw [hyS]; exact staircaseSuccEmb_map_of_pos m x.1.2
  have hnum : ψ.numRooks = φ.numRooks := by
    rw [← card_placementSubcellEquiv_fst ψ, ← card_placementSubcellEquiv_fst φ, ← hmap_x,
      Finset.card_map]
  have hisSome : ∀ i : Fin m, (ψ.rowChoice ⟨i.val, i.isLt⟩).isSome =
      (φ.rowChoice ⟨i.val, lt_trans i.isLt (Nat.lt_succ_self m)⟩).isSome := fun i ↦ by
    let c₀ : Fin (shiftedStaircaseBoard m 1).numCols := ⟨i.val, i.isLt⟩
    have hm1 := Finset.ext_iff.mp (placementSubcellEquiv_fst ψ) c₀
    have hm2 := Finset.ext_iff.mp (placementSubcellEquiv_fst φ) (emb c₀)
    have hmem : c₀ ∈ y.1.1 ↔ emb c₀ ∈ x.1.1 := by rw [hyS]; simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm1 hm2
    have hiff := hm1.symm.trans (hmem.trans hm2)
    cases b1 : (ψ.rowChoice c₀).isSome <;> cases b2 : (φ.rowChoice (emb c₀)).isSome <;> simp_all
  have hunc : ∀ c₀ : Fin (shiftedStaircaseBoard m 1).numCols,
      uncanceledSubcells ψ c₀ = uncanceledSubcells φ (emb c₀) := fun c₀ ↦ by
    by_cases hc₀ : c₀ ∈ y.1.1
    · have hc₀' := hc₀; rw [hyS] at hc₀'
      have hemb : emb c₀ ∈ x.1.1 := (Finset.mem_filter.mp hc₀').2
      rw [← placementSubcellEquiv_snd_val ψ ⟨c₀, hc₀⟩,
        ← placementSubcellEquiv_snd_val φ ⟨emb c₀, hemb⟩]
      have hsnd : ∀ {a b : SubcellSigma (shiftedStaircaseBoard m 1) s} (hab : a = b)
          (hc₁ : c₀ ∈ a.1.1), (a.2 ⟨c₀, hc₁⟩).val =
          (b.2 ⟨c₀, (congrArg (fun z ↦ z.1.1) hab) ▸ hc₁⟩).val := fun hab hc₁ ↦ by subst hab; rfl
      refine (hsnd happ hc₀).trans ?_
      change ((subcellStaircaseSuccToFun m s x).2 ⟨c₀, _⟩).val = _; rfl
    · have hemb : emb c₀ ∉ x.1.1 := fun hm ↦ hc₀ (by rw [hyS]; simp [hm])
      rw [uncanceledSubcells_of_notMem_placementSubcellEquiv ψ hc₀,
        uncanceledSubcells_of_notMem_placementSubcellEquiv φ hemb]
      change subcellCap (shiftedStaircaseBoard m 1) s y.1.1 c₀ =
        subcellCap (staircaseBoard (m + 1)) s x.1.1 (emb c₀)
      rw [← staircaseSuccEmb_cap m s y.1.1 c₀, hmap_x]
  refine ⟨hnum, ?_, ?_⟩
  · rw [shiftedStaircaseColDecomp_eq_iff, isShiftedStaircaseColDecomp_iff]
    have hspec :=
      (isStaircaseColDecomp_iff φ (staircaseColDecomp φ)).mp (staircaseColDecomp_spec φ)
    exact ⟨fun i hi ↦ by rw [hisSome i, hunc ⟨i.val, i.isLt⟩]; exact hspec.1 i hi,
      fun i hi ↦ by rw [hunc ⟨i.val, i.isLt⟩]; exact hspec.2 i hi⟩
  · rw [weight_eq_pow_numRooks_mul_prod ψ h q, weight_eq_pow_numRooks_mul_prod φ h q, hnum]
    congr 1; let cm : Fin (staircaseBoard (m + 1)).numCols := ⟨m, Nat.lt_succ_self m⟩
    have hlast_not : cm ∉ x.1.1 := fun hm ↦ by
      have hp := x.1.2 _ hm; rw [staircaseBoard_colHeight] at hp; simp [cm] at hp
    have hlast_filt : (x.1.1.filter (cm < ·)).card = 0 := Finset.card_eq_zero.mpr
      (Finset.filter_eq_empty_iff.mpr fun c _ hlt ↦ by
        have : m < c.val := hlt; have : c.val < m + 1 := c.isLt; omega)
    have hlast0 : uncanceledSubcells φ cm = 0 := by
      rw [uncanceledSubcells_of_notMem_placementSubcellEquiv φ hlast_not]
      change subcellCap (staircaseBoard (m + 1)) s x.1.1 cm = 0
      rw [subcellCap, staircaseBoard_colHeight, hlast_filt]; simp [cm]
    have hp1 : (∏ c : Fin (shiftedStaircaseBoard m 1).numCols, q ^ uncanceledSubcells ψ c) =
        ∏ i : Fin m, q ^ uncanceledSubcells φ ⟨i.castSucc.val, i.castSucc.isLt⟩ :=
      Fintype.prod_equiv (finCongr rfl) _ _ fun i ↦ by rw [hunc ⟨i.val, i.isLt⟩]; rfl
    have hp2 : (∏ c : Fin (staircaseBoard (m + 1)).numCols, q ^ uncanceledSubcells φ c) =
        ∏ i : Fin (m + 1), q ^ uncanceledSubcells φ ⟨i.val, i.isLt⟩ :=
      Fintype.prod_equiv (finCongr rfl) _ _ fun _ ↦ rfl
    rw [hp1, hp2, Fin.prod_univ_castSucc]; change _ = _ * q ^ uncanceledSubcells φ cm
    simp [hlast0]

private lemma rookNumber_staircase_succ_eq_shiftedStaircase {R : Type*} [CommRing R]
    (m s : ℕ) (h q : R) (k : ℕ) :
    rookNumber (staircaseBoard (m + 1)) s h q k =
      rookNumber (shiftedStaircaseBoard m 1) s h q k := by
  rw [rookNumber_eq_sum_weight, rookNumber_eq_sum_weight, Finset.sum_filter, Finset.sum_filter]
  exact Fintype.sum_equiv (staircaseSuccEquiv m s) _ _ fun φ ↦ by
    obtain ⟨h1, _, h3⟩ := staircaseSuccEquiv_props m s h q φ; rw [← h1, h3]

/-- Fiber-sum identity for the staircase column decomposition on `staircaseBoard n` (`1 ≤ n`,
`1 ≤ k ≤ n`, `r ≤ n - 1`). -/
theorem sum_weight_staircaseColDecomp_eq {R : Type*} [CommRing R]
    (s : ℕ) (h q : R) {n k r : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) (hr : r ≤ n - 1) :
    (∑ φ ∈ Finset.univ.filter (fun φ : RowCreationPlacement (staircaseBoard n) s ↦
        φ.numRooks = n - k ∧ (staircaseColDecomp φ).card = n - r - 1), φ.weight h q) =
      h ^ (n - r - 1) * q ^ r * QAnalogue.qBinom (q ^ s) (n - 1) r *
        genQStirlingSecond s h q r (k - 1) *
        ∏ i ∈ Finset.range (n - r - 1), QAnalogue.qInt q (1 + s * i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp only [Nat.add_sub_cancel] at hr ⊢
  rw [show m + 1 - r - 1 = m - r by omega, Finset.sum_filter,
    Fintype.sum_equiv (staircaseSuccEquiv m s) _
      (fun ψ ↦ if ψ.numRooks = m + 1 - k ∧ (shiftedStaircaseColDecomp ψ).card = m - r
        then ψ.weight h q else 0)
      (fun φ ↦ by obtain ⟨h1, h2, h3⟩ := staircaseSuccEquiv_props m s h q φ; rw [h1, h2, h3]),
    ← Finset.sum_filter, sum_weight_shiftedStaircaseColDecomp_eq m 1 s h q (m + 1 - k) hr]
  rcases le_or_gt (k - 1) r with hkr | hrk
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : m - r ≤ m + 1 - k) h, mul_one,
      show m + 1 - k - (m - r) = r - (k - 1) by omega,
      ← genQStirlingSecond_eq_staircase_rookNumber s h q hkr]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : ¬ (m - r ≤ m + 1 - k)),
      genQStirlingSecond_of_lt s h q hrk]; ring

/-- Staircase recurrence for generalized $q$-Stirling numbers of the second kind (`1 ≤ n`,
`1 ≤ k`). -/
theorem genQStirlingSecond_ssum {R : Type*} [CommRing R]
    (s : ℕ) (h q : R) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    genQStirlingSecond s h q n k = ∑ r ∈ Finset.Icc (k - 1) (n - 1),
      h ^ (n - r - 1) * q ^ r * QAnalogue.qBinom (q ^ s) (n - 1) r *
        genQStirlingSecond s h q r (k - 1) *
        ∏ i ∈ Finset.range (n - r - 1), QAnalogue.qInt q (1 + s * i) := by
  rcases lt_or_ge n k with hnk | hkn
  · rw [genQStirlingSecond_of_lt s h q hnk,
      Finset.Icc_eq_empty (by omega : ¬ (k - 1 ≤ n - 1)), Finset.sum_empty]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [genQStirlingSecond_eq_staircase_rookNumber s h q hkn,
      rookNumber_staircase_succ_eq_shiftedStaircase,
      rookNumber_shiftedStaircase_eq_sum m 1 s h q (m + 1 - k)]
    simp only [Nat.add_sub_cancel, show m - (m + 1 - k) = k - 1 by omega]
    refine Finset.sum_congr rfl fun r hr ↦ ?_; obtain ⟨hr1, _⟩ := Finset.mem_Icc.mp hr
    rw [show m + 1 - r - 1 = m - r by omega, mul_one,
      show m + 1 - k - (m - r) = r - (k - 1) by omega,
      ← genQStirlingSecond_eq_staircase_rookNumber s h q hr1]

/-- Staircase recurrence for generalized $q$-Bell numbers (`1 ≤ n`). -/
theorem genQBell_bsum {R : Type*} [CommRing R] (s : ℕ) (h q : R) {n : ℕ} (hn : 1 ≤ n) :
    genQBell s h q n = ∑ r ∈ Finset.range n,
      h ^ (n - r - 1) * q ^ r * QAnalogue.qBinom (q ^ s) (n - 1) r * genQBell s h q r *
        ∏ i ∈ Finset.range (n - r - 1), QAnalogue.qInt q (1 + s * i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [genQBell_succ_eq_sum_Icc]
  have hswap : (∑ k ∈ Finset.Icc 1 (m + 1), genQStirlingSecond s h q (m + 1) k) =
      ∑ k ∈ Finset.Icc 1 (m + 1), ∑ r ∈ Finset.range (m + 1),
        h ^ (m - r) * q ^ r * QAnalogue.qBinom (q ^ s) m r * genQStirlingSecond s h q r (k - 1) *
          ∏ i ∈ Finset.range (m - r), QAnalogue.qInt q (1 + s * i) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [genQStirlingSecond_ssum s h q (Nat.succ_pos m) (Finset.mem_Icc.mp hk).1]
    simp only [Nat.sub_right_comm _ _ 1]
    refine Finset.sum_subset (fun r hr ↦ Finset.mem_range.mpr
      (by have := (Finset.mem_Icc.mp hr).2; omega)) fun r hr hnot ↦ ?_
    have := Finset.mem_range.mp hr; rw [Finset.mem_Icc] at hnot
    rw [genQStirlingSecond_of_lt s h q (by omega : r < k - 1)]; ring
  rw [hswap, Finset.sum_comm]; simp only [Nat.sub_right_comm _ _ 1, Nat.add_sub_cancel_right]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hsum_k : (∑ k ∈ Finset.Icc 1 (m + 1), genQStirlingSecond s h q r (k - 1)) =
      genQBell s h q r := by
    trans ∑ j ∈ Finset.range (m + 1), genQStirlingSecond s h q r j
    · exact Finset.sum_nbij (fun k ↦ k - 1)
        (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
        (fun a ha b hb heq ↦ by
          have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; dsimp only at heq; omega)
        (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega,
          by have := Finset.mem_range.mp hj; omega⟩, rfl⟩) (fun _ _ ↦ rfl)
    · rw [genQBell_eq_sum]; symm
      exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hrm)) fun j hj hnot ↦
        genQStirlingSecond_of_lt s h q (by
          have := Finset.mem_range.mp hj; have := Finset.mem_range.mpr.mt hnot; omega)
  rw [← hsum_k, Finset.mul_sum, Finset.sum_mul]

/-- Specialization of `genQBell_bsum` at `q = 1` (`1 ≤ n`). -/
theorem genQBell_one_bsum {R : Type*} [CommRing R] (s : ℕ) (h : R) {n : ℕ} (hn : 1 ≤ n) :
    genQBell s h 1 n = ∑ r ∈ Finset.range n,
      h ^ (n - r - 1) * ((n - 1).choose r : R) * genQBell s h 1 r *
        ∏ i ∈ Finset.range (n - r - 1), (1 + (s : R) * (i : R)) := by
  rw [genQBell_bsum s h 1 hn]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [one_pow, mul_one, QAnalogue.qBinom_one_left, QAnalogue.qInt_one_left,
    Nat.cast_add, Nat.cast_one, Nat.cast_mul]

/-- Sharpness of the `1 ≤ n` hypothesis in `genQBell_bsum`: at `n = 0`, `genQBell s 1 1 0 = 1`,
whereas the sum over `Finset.range 0` is `0`. -/
theorem genQBell_bsum_zero_counterexample (s : ℕ) :
    genQBell s (1 : ℤ) (1 : ℤ) 0 ≠ ∑ r ∈ Finset.range 0,
      (1 : ℤ) ^ (0 - r - 1) * (1 : ℤ) ^ r * QAnalogue.qBinom ((1 : ℤ) ^ s) (0 - 1) r *
        genQBell s (1 : ℤ) (1 : ℤ) r *
        ∏ i ∈ Finset.range (0 - r - 1), QAnalogue.qInt (1 : ℤ) (1 + s * i) := by simp

end FirstIdentity

section ClassicalBell

/-- At `(s, h, q) = (0, 1, 1)`, `genQStirlingSecond` reduces to `Nat.stirlingSecond`. -/
@[grind =] theorem genQStirlingSecond_zero_one_one {R : Type*} [Semiring R] (n k : ℕ) :
    genQStirlingSecond 0 (1 : R) (1 : R) n k = (Nat.stirlingSecond n k : R) := by
  rw [genQStirlingSecond_zero_left_one_eq_qStirlingSecond, QAnalogue.qStirlingSecond_one_left]

/-- At `(s, h, q) = (0, 1, 1)`, `genQBellPoly` reduces to $\sum_{k = 0}^n S(n, k) x^k$. -/
theorem genQBellPoly_zero_one_one_eq_sum_stirlingSecond {R : Type*} [Semiring R] (n : ℕ) (x : R) :
    genQBellPoly 0 (1 : R) (1 : R) n x =
      ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : R) * x ^ k := by
  simp [genQBellPoly_def]

private lemma sum_stirlingSecond_eq_bell (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecond n k = Nat.bell n := by
  suffices hz : ∀ m : ℕ, genQBell 0 (1 : ℤ) (1 : ℤ) m = (Nat.bell m : ℤ) by
    have h1 := hz n; rw [genQBell_eq_sum] at h1
    simp only [genQStirlingSecond_zero_one_one, ← Nat.cast_sum] at h1; exact Int.ofNat_inj.mp h1
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | m
    · simp
    · rw [genQBell_bsum 0 (1 : ℤ) (1 : ℤ) (Nat.succ_pos m), Nat.bell_succ m, Nat.cast_sum]
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, one_pow, one_mul, zero_mul, add_zero,
        QAnalogue.qBinom_one_left, QAnalogue.qInt_one_right, Finset.prod_const_one, mul_one,
        Nat.cast_mul]; exact Finset.sum_nbij (fun r ↦ m - r)
        (fun r hr ↦ Finset.mem_Iic.mpr (by have := Finset.mem_range.mp hr; omega))
        (fun a ha b hb heq ↦ by
          have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb
          dsimp only at heq; omega)
        (fun i hi ↦ ⟨m - i, Finset.mem_range.mpr (by have := Finset.mem_Iic.mp hi; omega),
          by have := Finset.mem_Iic.mp hi; dsimp only; omega⟩) fun r hr ↦ by
          have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          rw [ih r (Nat.lt_succ_of_le hrm), show m - (m - r) = r by omega, Nat.choose_symm hrm]

/-- At `(s, h, q) = (0, 1, 1)`, `genQBell` reduces to the classical Bell number `Nat.bell`. -/
@[simp, grind =] theorem genQBell_zero_one_one_eq_bell {R : Type*} [Semiring R] (n : ℕ) :
    genQBell 0 (1 : R) (1 : R) n = (Nat.bell n : R) := by
  rw [genQBell_eq_sum]; simp_rw [genQStirlingSecond_zero_one_one]
  rw [← Nat.cast_sum, sum_stirlingSecond_eq_bell]

end ClassicalBell

section SecondIdentity

private lemma rookNumber_shiftedStaircase_zero {R : Type*} [CommRing R] (α s : ℕ) (h q : R)
    (d : ℕ) : rookNumber (shiftedStaircaseBoard 0 α) s h q d = if d = 0 then 1 else 0 := by
  rcases d with _ | d
  · have h0 : rookNumber (staircaseBoard 0) s h q 0 = 1 := by
      simpa using (genQStirlingSecond_eq_staircase_rookNumber s h q (le_refl 0)).symm
    rw [rookNumber_shiftedStaircase_eq_sum 0 α s h q 0]; simp [h0]
  · simp [rookNumber_eq_zero_of_numCols_lt (shiftedStaircaseBoard 0 α) s h q (Nat.succ_pos d)]

private lemma staircaseBoard_succ_eq_cons (N : ℕ) :
    staircaseBoard (N + 1) = FerrersBoard.cons N (staircaseBoard N)
      (fun _ ↦ by simp [staircaseBoard]; omega) :=
  FerrersBoard.ext_of_eq rfl (Fin.cases rfl fun c ↦ by
    change N + 1 - 1 - (c.val + 1) = N - 1 - c.val; omega)

private lemma shiftedStaircaseBoard_succ_eq_cons (n α : ℕ) :
    shiftedStaircaseBoard (n + 1) α = FerrersBoard.cons (n + α) (shiftedStaircaseBoard n α)
      (fun _ ↦ by simp [shiftedStaircaseBoard]; omega) :=
  FerrersBoard.ext_of_eq rfl (Fin.cases rfl fun c ↦ by
    change (n + 1 - 1 - (c.val + 1)) + α = (n - 1 - c.val) + α; omega)

private lemma rookNumber_staircase_add_eq_sum_range {R : Type*} [CommRing R] (n m s : ℕ) (h q : R)
    (t : ℕ) : rookNumber (staircaseBoard (n + m)) s h q t =
      ∑ p ∈ Finset.range (m + 1), if p ≤ t then rookNumber (staircaseBoard m) s h q p *
        rookNumber (shiftedStaircaseBoard n ((m - p) + s * p)) s h q (t - p) else 0 := by
  induction n generalizing t with
  | zero =>
    rw [Nat.zero_add]; rcases le_or_gt t m with htm | hmt
    · symm; refine (Finset.sum_eq_single t (fun p _ hne ↦ by
          split_ifs with hpt
          · simp [rookNumber_shiftedStaircase_zero, show t - p ≠ 0 by omega]
          · rfl)
        (fun ht ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le htm)) ht)).trans (by
          simp [rookNumber_shiftedStaircase_zero])
    · rw [rookNumber_eq_zero_of_numCols_lt (staircaseBoard m) s h q hmt]; symm
      exact Finset.sum_eq_zero fun p hp ↦ by
        have hpm : p ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        split_ifs with hpt
        · simp [rookNumber_shiftedStaircase_zero, show t - p ≠ 0 by omega]
        · rfl
  | succ n ih =>
    rw [Nat.succ_add, staircaseBoard_succ_eq_cons (n + m)]
    rcases t with _ | k
    · rw [rookNumber_cons_zero, ih 0]; symm
      rw [Finset.sum_eq_single 0 (fun _ _ hp0 ↦ by simp [hp0]) (by simp),
        Finset.sum_eq_single 0 (fun _ _ hp0 ↦ by simp [hp0]) (by simp)]
      simp only [le_refl, ↓reduceIte, Nat.sub_zero, mul_zero, add_zero,
        shiftedStaircaseBoard_succ_eq_cons n m, rookNumber_cons_zero]; ring
    · rw [rookNumber_cons_succ, ih (k + 1), ih k, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpm : p ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      rcases lt_trichotomy p (k + 1) with hlt | heq | hgt
      · have hpk : p ≤ k := Nat.lt_succ_iff.mp hlt
        simp only [le_of_lt hlt, hpk, ↓reduceIte, show k + 1 - p = (k - p) + 1 by omega]
        rw [shiftedStaircaseBoard_succ_eq_cons n (m - p + s * p), rookNumber_cons_succ]
        have hstep : ∀ d, n + m + (p + d) * s - (p + d) =
            n + (m - p + s * p) + d * s - d := fun d ↦ by
          have : (p + d) * s = s * p + d * s := by rw [add_mul, mul_comm p s]
          omega
        have he1 := congrArg (fun x ↦ q ^ x *
          rookNumber (shiftedStaircaseBoard n (m - p + s * p)) s h q (k - p + 1))
          (hstep (k - p + 1))
        have he2 := congrArg (fun x ↦ QAnalogue.qInt q x *
          rookNumber (shiftedStaircaseBoard n (m - p + s * p)) s h q (k - p)) (hstep (k - p))
        rw [show p + (k - p + 1) = k + 1 by omega] at he1
        rw [show p + (k - p) = k by omega] at he2
        linear_combination rookNumber (staircaseBoard m) s h q p * he1 +
          h * rookNumber (staircaseBoard m) s h q p * he2
      · subst heq; simp only [le_refl, ↓reduceIte, show ¬ (k + 1 ≤ k) by omega, mul_zero,
          add_zero, Nat.sub_self]
        rw [shiftedStaircaseBoard_succ_eq_cons n (m - (k + 1) + s * (k + 1)),
          rookNumber_cons_zero, show n + m + (k + 1) * s - (k + 1) =
            n + (m - (k + 1) + s * (k + 1)) by rw [mul_comm (k + 1) s]; omega]; ring
      · simp [not_le_of_gt hgt, show ¬ (p ≤ k) by omega]

/-- Column-split identity for row-creation rook numbers on `staircaseBoard (n + m)`, splitting a
placement of `t` rooks into `p` rooks in the rightmost `m` columns (`staircaseBoard m`) and
`t - p` rooks in the leftmost `n` columns (`shiftedStaircaseBoard n ((m - p) + s * p)`). -/
theorem rookNumber_staircase_add_eq_sum {R : Type*} [CommRing R] (n m s : ℕ) (h q : R) (t : ℕ) :
    rookNumber (staircaseBoard (n + m)) s h q t =
      ∑ p ∈ Finset.range (min m t + 1), rookNumber (staircaseBoard m) s h q p *
        rookNumber (shiftedStaircaseBoard n ((m - p) + s * p)) s h q (t - p) := by
  rw [rookNumber_staircase_add_eq_sum_range]; symm
  refine (Finset.sum_congr rfl fun p hp ↦ ?_).trans (Finset.sum_subset
    (Finset.range_mono (Nat.succ_le_succ (Nat.min_le_left m t))) fun p hp hnot ↦ ?_)
  · simp [(Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)).trans (Nat.min_le_right m t)]
  · have := Finset.mem_range.mp hp; have := Finset.mem_range.mpr.mt hnot
    simp [show ¬ p ≤ t by omega]

/-- Addition identity for generalized $q$-Stirling numbers of the second kind over any commutative
ring `R` and all `s n m k : ℕ`. -/
theorem genQStirlingSecond_add_left {R : Type*} [CommRing R] (s : ℕ) (h q : R) (n m k : ℕ) :
    genQStirlingSecond s h q (n + m) k =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        h ^ (n - r) * q ^ (r * (j + s * (m - j))) * QAnalogue.qBinom (q ^ s) n r *
          genQStirlingSecond s h q m j *
          (if j ≤ k then genQStirlingSecond s h q r (k - j) else 0) *
          ∏ i ∈ Finset.range (n - r), QAnalogue.qInt q (j + s * (m - j) + s * i) := by
  rcases lt_or_ge (n + m) k with hlt | hle
  · rw [genQStirlingSecond_of_lt s h q hlt]; symm
    refine Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    have := Finset.mem_range.mp hr; have := Finset.mem_range.mp hj; split_ifs with hjk
    · rw [genQStirlingSecond_of_lt s h q (by omega : r < k - j)]; ring
    · ring
  · rw [genQStirlingSecond_eq_staircase_rookNumber s h q hle,
      rookNumber_staircase_add_eq_sum_range, Finset.sum_comm]
    trans ∑ j ∈ Finset.range (m + 1),
      if m - j ≤ n + m - k then rookNumber (staircaseBoard m) s h q (m - j) *
        rookNumber (shiftedStaircaseBoard n (j + s * (m - j))) s h q (n + m - k - (m - j)) else 0
    · exact Finset.sum_nbij (fun p ↦ m - p)
        (fun p hp ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hp; omega))
        (fun a ha b hb heq ↦ by
          have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb
          dsimp only at heq; omega)
        (fun j hj ↦ ⟨m - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
          by have := Finset.mem_range.mp hj; dsimp only; omega⟩)
        fun p hp ↦ by rw [show m - (m - p) = p by have := Finset.mem_range.mp hp; omega]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [← genQStirlingSecond_eq_staircase_rookNumber s h q hjm]
      rcases lt_or_ge k j with hkj | hjk
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : m - j ≤ n + m - k) h,
          rookNumber_eq_zero_of_numCols_lt (shiftedStaircaseBoard n (j + s * (m - j))) s h q
            (by change n < _; omega), mul_zero]; symm
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hkj)]; ring
      · simp only [hjk, ↓reduceIte]; rcases lt_or_ge n (k - j) with hnkj | hkjn
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : ¬ m - j ≤ n + m - k)]; symm
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          rw [genQStirlingSecond_of_lt s h q
            (by have := Finset.mem_range.mp hr; omega : r < k - j)]; ring
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : m - j ≤ n + m - k) h,
            show n + m - k - (m - j) = n - (k - j) by omega,
            rookNumber_shiftedStaircase_eq_sum n (j + s * (m - j)) s h q (n - (k - j)),
            Finset.mul_sum, show n - (n - (k - j)) = k - j by omega]
          refine (Finset.sum_congr rfl fun r hr ↦ ?_).trans
            (Finset.sum_subset (fun r hr ↦ Finset.mem_range.mpr (by
              have := (Finset.mem_Icc.mp hr).2; omega)) fun r hr hnot ↦ ?_)
          · obtain ⟨hr1, _⟩ := Finset.mem_Icc.mp hr
            rw [show n - (k - j) - (n - r) = r - (k - j) by omega,
              ← genQStirlingSecond_eq_staircase_rookNumber s h q hr1]; ring
          · have := Finset.mem_range.mp hr; rw [Finset.mem_Icc] at hnot
            rw [genQStirlingSecond_of_lt s h q (by omega : r < k - j)]; ring

/-- Unconditional summand form of `genQStirlingSecond_add_left` when `m ≤ k`. -/
theorem genQStirlingSecond_add_left_of_le {R : Type*} [CommRing R] (s : ℕ) (h q : R) (n : ℕ)
    {m k : ℕ} (hmk : m ≤ k) : genQStirlingSecond s h q (n + m) k =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        h ^ (n - r) * q ^ (r * (j + s * (m - j))) * QAnalogue.qBinom (q ^ s) n r *
          genQStirlingSecond s h q m j * genQStirlingSecond s h q r (k - j) *
          ∏ i ∈ Finset.range (n - r), QAnalogue.qInt q (j + s * (m - j) + s * i) := by
  rw [genQStirlingSecond_add_left]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j hj ↦ by
    simp [(Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hmk]

private lemma signed_term_eq {R : Type*} [CommRing R] (s n m r j : ℕ) (hjm : j ≤ m)
    (q : Rˣ) (A B : R) : ((q : R) ^ (r * (j + s * (m - j)))) * A * B *
        ∏ i ∈ Finset.range (n - r), QAnalogue.qInt (q : R) (j + s * (m - j) + s * i) =
      ((q ^ ((r : ℤ) * ((j : ℤ) * (1 - (s : ℤ)) + (s : ℤ) * (m : ℤ))) : Rˣ) : R) * A * B *
        ∏ i ∈ Finset.range (n - r), QAnalogue.signedQInt q
          ((j : ℤ) * (1 - (s : ℤ)) + (s : ℤ) * (m : ℤ) + (s : ℤ) * (i : ℤ)) := by
  have hs : (j : ℤ) * (1 - (s : ℤ)) + (s : ℤ) * (m : ℤ) = ((j + s * (m - j) : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hjm]; ring
  rw [hs, ← Nat.cast_mul, zpow_natCast, Units.val_pow_eq_pow_val]
  refine congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
  rw [← Nat.cast_mul, ← Nat.cast_add, QAnalogue.signedQInt_natCast]

/-- Unit-base signed-$q$-integer form of `genQStirlingSecond_add_left` with literal
`j(1 - s) + sm + si` arguments. -/
theorem genQStirlingSecond_add_left_signed {R : Type*} [CommRing R] (s : ℕ) (h : R) (q : Rˣ)
    (n m k : ℕ) : genQStirlingSecond s h (q : R) (n + m) k =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1), h ^ (n - r) *
          ((q ^ ((r : ℤ) * ((j : ℤ) * (1 - (s : ℤ)) + (s : ℤ) * (m : ℤ))) : Rˣ) : R) *
          QAnalogue.qBinom ((q : R) ^ s) n r * genQStirlingSecond s h (q : R) m j *
          (if j ≤ k then genQStirlingSecond s h (q : R) r (k - j) else 0) *
          ∏ i ∈ Finset.range (n - r), QAnalogue.signedQInt q
            ((j : ℤ) * (1 - (s : ℤ)) + (s : ℤ) * (m : ℤ) + (s : ℤ) * (i : ℤ)) := by
  rw [genQStirlingSecond_add_left]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  simpa only [mul_assoc] using congrArg (h ^ (n - r) * ·)
    (signed_term_eq s n m r j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) q
      (QAnalogue.qBinom ((q : R) ^ s) n r * genQStirlingSecond s h (q : R) m j)
      (if j ≤ k then genQStirlingSecond s h (q : R) r (k - j) else 0))

/-- Addition identity for generalized $q$-Bell numbers over any commutative ring `R` and all
`s n m : ℕ`. -/
theorem genQBell_add {R : Type*} [CommRing R] (s : ℕ) (h q : R) (n m : ℕ) :
    genQBell s h q (n + m) = ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
      h ^ (n - r) * q ^ (r * (j + s * (m - j))) * QAnalogue.qBinom (q ^ s) n r *
        genQStirlingSecond s h q m j * genQBell s h q r *
        ∏ i ∈ Finset.range (n - r), QAnalogue.qInt q (j + s * (m - j) + s * i) := by
  rw [genQBell_eq_sum]; simp_rw [genQStirlingSecond_add_left]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsum_k : (∑ k ∈ Finset.range (n + m + 1),
      if j ≤ k then genQStirlingSecond s h q r (k - j) else 0) = genQBell s h q r := by
    rw [show n + m + 1 = j + (n + m + 1 - j) by omega, Finset.sum_range_add,
      Finset.sum_eq_zero (fun k hk ↦ by simp [not_le_of_gt (Finset.mem_range.mp hk)]), zero_add,
      show (∑ x ∈ Finset.range (n + m + 1 - j),
          if j ≤ j + x then genQStirlingSecond s h q r (j + x - j) else 0) =
        ∑ x ∈ Finset.range (n + m + 1 - j), genQStirlingSecond s h q r x from
        Finset.sum_congr rfl fun x _ ↦ by simp, genQBell_eq_sum]; symm
    exact Finset.sum_subset (Finset.range_mono (by omega : r + 1 ≤ n + m + 1 - j)) fun x hx hnot ↦
      genQStirlingSecond_of_lt s h q (by
        have := Finset.mem_range.mp hx; have := Finset.mem_range.mpr.mt hnot; omega)
  rw [← hsum_k, Finset.mul_sum, Finset.sum_mul]

/-- Unit-base signed-$q$-integer form of `genQBell_add` with literal `j(1 - s) + sm + si`
arguments. -/
theorem genQBell_add_signed {R : Type*} [CommRing R] (s : ℕ) (h : R) (q : Rˣ) (n m : ℕ) :
    genQBell s h (q : R) (n + m) = ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
      h ^ (n - r) *
        ((q ^ ((r : ℤ) * ((j : ℤ) * (1 - (s : ℤ)) + (s : ℤ) * (m : ℤ))) : Rˣ) : R) *
        QAnalogue.qBinom ((q : R) ^ s) n r * genQStirlingSecond s h (q : R) m j *
        genQBell s h (q : R) r * ∏ i ∈ Finset.range (n - r), QAnalogue.signedQInt q
          ((j : ℤ) * (1 - (s : ℤ)) + (s : ℤ) * (m : ℤ) + (s : ℤ) * (i : ℤ)) := by
  rw [genQBell_add]; refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  simpa only [mul_assoc] using congrArg (h ^ (n - r) * ·)
    (signed_term_eq s n m r j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) q
      (QAnalogue.qBinom ((q : R) ^ s) n r * genQStirlingSecond s h (q : R) m j)
      (genQBell s h (q : R) r))

/-- Specialization of `genQBell_add` at `q = 1`. -/
theorem genQBell_one_add {R : Type*} [CommRing R] (s : ℕ) (h : R) (n m : ℕ) :
    genQBell s h 1 (n + m) = ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
      h ^ (n - r) * (n.choose r : R) * genQStirlingSecond s h 1 m j * genQBell s h 1 r *
        ∏ i ∈ Finset.range (n - r),
          ((j : R) * (1 - (s : R)) + (s : R) * (m : R) + (s : R) * (i : R)) := by
  rw [genQBell_add]; refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [one_pow, mul_one, QAnalogue.qBinom_one_left, QAnalogue.qInt_one_left]
  exact congrArg _ (Finset.prod_congr rfl fun i _ ↦ by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hjm]; ring)

/-- Witness that replacing `genQStirlingSecond s h 1 m j` by `Nat.stirlingSecond m j` in
`genQBell_one_add` fails at `(s, h) = (2, 1)` and `(n, m) = (0, 3)` (`7 ≠ 5`). -/
theorem genQBell_one_add_classical_stirling_counterexample :
    genQBell 2 (1 : ℤ) (1 : ℤ) (0 + 3) ≠
      ∑ r ∈ Finset.range (0 + 1), ∑ j ∈ Finset.range (3 + 1),
        (1 : ℤ) ^ (0 - r) * (Nat.choose 0 r : ℤ) * (Nat.stirlingSecond 3 j : ℤ) *
          genQBell 2 (1 : ℤ) (1 : ℤ) r * ∏ i ∈ Finset.range (0 - r),
            ((j : ℤ) * (1 - (2 : ℤ)) + (2 : ℤ) * (3 : ℤ) + (2 : ℤ) * (i : ℤ)) := by
  have hb1 : genQBell 2 (1 : ℤ) (1 : ℤ) 1 = 1 := by
    rw [genQBell_one_bsum 2 (1 : ℤ) (by decide)]; norm_num
  have hb2 : genQBell 2 (1 : ℤ) (1 : ℤ) 2 = 2 := by
    rw [genQBell_one_bsum 2 (1 : ℤ) (by decide), Finset.sum_range_succ, Finset.sum_range_succ]
    norm_num [hb1]
  have hb3 : genQBell 2 (1 : ℤ) (1 : ℤ) 3 = 7 := by
    rw [genQBell_one_bsum 2 (1 : ℤ) (by decide), Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ]; norm_num [hb1, hb2, Finset.prod_range_succ]
  have hrhs : (∑ r ∈ Finset.range (0 + 1), ∑ j ∈ Finset.range (3 + 1),
        (1 : ℤ) ^ (0 - r) * (Nat.choose 0 r : ℤ) * (Nat.stirlingSecond 3 j : ℤ) *
          genQBell 2 (1 : ℤ) (1 : ℤ) r * ∏ i ∈ Finset.range (0 - r),
            ((j : ℤ) * (1 - (2 : ℤ)) + (2 : ℤ) * (3 : ℤ) + (2 : ℤ) * (i : ℤ))) = 5 := by
    rw [Finset.sum_range_one]; simp only [Nat.sub_zero, pow_zero, Nat.choose_self, Nat.cast_one,
      one_mul, genQBell_eq_sum, zero_add, Finset.sum_range_one, genQStirlingSecond_zero_zero,
      Finset.range_zero, Finset.prod_empty, mul_one]; decide
  rw [Nat.zero_add, hb3, hrhs]; decide

/-- Spivey's addition identity for classical Bell numbers `Nat.bell (n + m)`. -/
theorem bell_add_spivey (n m : ℕ) : Nat.bell (n + m) =
    ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
      n.choose r * Nat.stirlingSecond m j * Nat.bell r * j ^ (n - r) := by
  have h1 := genQBell_one_add 0 (1 : ℤ) n m; simp only [genQBell_zero_one_one_eq_bell,
    genQStirlingSecond_zero_one_one, one_pow, one_mul, Nat.cast_zero, sub_zero, mul_one,
    zero_mul, add_zero, Finset.prod_const, Finset.card_range] at h1
  exact Int.ofNat_inj.mp (h1.trans (by push_cast; rfl))

end SecondIdentity

end Papers.arxiv_1407_3343

end
