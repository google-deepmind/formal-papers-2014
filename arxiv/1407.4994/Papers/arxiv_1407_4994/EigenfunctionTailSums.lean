module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kıraç, "On the asymptotically
   simplicity of periodic eigenvalues and Titchmarsh's formula", arXiv:1407.4994 (v2),
   https://arxiv.org/abs/1407.4994. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.ZetaValues

/-!
# Reciprocal Product Tail Bounds (`arXiv:1407.4994v2`)

This module proves summability and explicit asymptotic bounds for the reciprocal-product sums
`∑_{m₁ ≠ 0, N} |m₁ (N - m₁)|⁻¹` and `∑_{m₁ ≠ 0, N} |m₁ (N - m₁)|⁻²` appearing in Section 2 of
`arXiv:1407.4994v2`, under standard Lean axioms.

## Main declarations

- `summable_inv_mul_sub`, `sum_inv_mul_sub_le`: summability and `(8 ln |N|) / |N|` bound.
- `summable_inv_mul_sub_sq`, `sum_inv_mul_sub_sq_le`: square-summability and `π² / |N|²` bound.

## Source correspondence

- `main.tex` (`arXiv:1407.4994v2`): Section 2, Eq. (2.10).
-/

public section

open Filter Set
open scoped Real Topology

namespace Papers.arxiv_1407_4994

/-! ### Reciprocal Product Tail Bounds (Eq. (2.10)) -/

section TailSums

private noncomputable def invMulSubTerm (N m₁ : ℤ) : ℝ :=
  if m₁ ≠ 0 ∧ m₁ ≠ N then |(m₁ : ℝ) * ((N : ℝ) - m₁)|⁻¹ else 0

private lemma invMulSubTerm_of_ne {N m₁ : ℤ} (h0 : m₁ ≠ 0) (hN : m₁ ≠ N) :
    invMulSubTerm N m₁ = |(m₁ : ℝ) * ((N : ℝ) - m₁)|⁻¹ := by
  dsimp only [invMulSubTerm]
  split_ifs with h
  · rfl
  · exact absurd ⟨h0, hN⟩ h

private lemma invMulSubTerm_neg (N m₁ : ℤ) :
    invMulSubTerm (-N) (-m₁) = invMulSubTerm N m₁ := by
  dsimp only [invMulSubTerm]
  split_ifs with h1 h2
  · congr 1; push_cast
    rw [show -(m₁ : ℝ) * (-(N : ℝ) - -(m₁ : ℝ)) = (m₁ : ℝ) * ((N : ℝ) - m₁) by ring]
  · exact absurd (by omega) h2
  · exact absurd (by omega) h1
  · rfl

private lemma invMulSubTerm_neg_symm (N m₁ : ℤ) :
    invMulSubTerm N (-m₁) = invMulSubTerm (-N) m₁ := by
  simpa using (invMulSubTerm_neg N (-m₁)).symm

private lemma invMulSubTerm_neg_nat {N k : ℕ} (hk : 1 ≤ k) :
    invMulSubTerm (N : ℤ) (-(k : ℤ)) = ((k : ℝ) * ((N : ℝ) + k))⁻¹ := by
  rw [invMulSubTerm_of_ne (by omega) (by omega)]
  have hpos : 0 < (k : ℝ) * ((N : ℝ) + k) := by positivity
  push_cast
  rw [show -(k : ℝ) * ((N : ℝ) - -(k : ℝ)) = -((k : ℝ) * ((N : ℝ) + k)) by ring,
    abs_neg, abs_of_pos hpos]

private lemma invMulSubTerm_add_nat {N k : ℕ} (hk : 1 ≤ k) :
    invMulSubTerm (N : ℤ) ((N : ℤ) + k) = ((k : ℝ) * ((N : ℝ) + k))⁻¹ := by
  rw [invMulSubTerm_of_ne (by omega) (by omega)]
  have hpos : 0 < (k : ℝ) * ((N : ℝ) + k) := by positivity
  push_cast
  rw [show ((N : ℝ) + k) * ((N : ℝ) - ((N : ℝ) + k)) = -((k : ℝ) * ((N : ℝ) + k)) by ring,
    abs_neg, abs_of_pos hpos]

private lemma invMulSubTerm_cast_nat {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N - 1) :
    invMulSubTerm (N : ℤ) (k : ℤ) = ((k : ℝ) * ((N : ℝ) - k))⁻¹ := by
  rw [invMulSubTerm_of_ne (by omega) (by omega)]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hnk_pos : (0 : ℝ) < (N : ℝ) - k := by
    have : (k : ℝ) < N := Nat.cast_lt.mpr (by omega); linarith
  push_cast; rw [abs_of_pos (mul_pos hk_pos hnk_pos)]

private lemma summable_tsum_split_nat (N : ℕ) {f : ℤ → ℝ} {g : ℕ → ℝ}
    (hf0 : f 0 = 0) (hfN : f (N : ℤ) = 0) (hg0 : g 0 = 0)
    (hneg : ∀ k : ℕ, 1 ≤ k → f (-(k : ℤ)) = g k)
    (hpos : ∀ k : ℕ, 1 ≤ k → f ((N : ℤ) + k) = g k) (hg : Summable g) :
    Summable f ∧ (∑' m : ℤ, f m) =
      2 * (∑' k : ℕ, g k) + ∑ k ∈ Finset.Icc 1 (N - 1), f (k : ℤ) := by
  let A : ℤ → ℝ := fun m ↦ if m < 0 then f m else 0
  let B : ℤ → ℝ := fun m ↦ if 0 < m ∧ m < (N : ℤ) then f m else 0
  let C : ℤ → ℝ := fun m ↦ if (N : ℤ) < m then f m else 0
  have hsplit : f = fun m ↦ A m + B m + C m := by
    ext m; rcases lt_trichotomy m 0 with hm | rfl | hm
    · simp [A, B, C, hm, show ¬ (0 < m ∧ m < (N : ℤ)) by omega, show ¬ ((N : ℤ) < m) by omega]
    · simp [A, B, C, hf0, show ¬ ((N : ℤ) < 0) by omega]
    · rcases lt_trichotomy m (N : ℤ) with hmN | rfl | hmN
      · simp [A, B, C, hm, hmN, show ¬ (m < 0) by omega, show ¬ ((N : ℤ) < m) by omega]
      · simp [A, B, C, hfN, show ¬ ((N : ℤ) < 0) by omega]
      · simp [A, B, C, hmN, show ¬ (m < 0) by omega, show ¬ (0 < m ∧ m < (N : ℤ)) by omega]
  have hA_inj : Function.Injective (fun k : ℕ ↦ -(k : ℤ)) :=
    fun _ _ h ↦ Nat.cast_injective (neg_inj.mp h)
  have hA_zero : ∀ m ∉ Set.range (fun k : ℕ ↦ -(k : ℤ)), A m = 0 := fun m hm ↦ by
    have hpos_m : 0 < m := by
      by_contra hle; apply hm; refine ⟨m.natAbs, ?_⟩
      dsimp only; rw [Int.ofNat_natAbs_of_nonpos (not_lt.mp hle), neg_neg]
    simp [A, not_lt.mpr hpos_m.le]
  have hA_comp : A ∘ (fun k : ℕ ↦ -(k : ℤ)) = g := funext fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [A, hg0]
    · dsimp only [Function.comp_apply, A]; split_ifs with h
      · exact hneg k hk
      · exfalso; omega
  have hA_has : HasSum A (∑' k : ℕ, g k) :=
    (hA_inj.hasSum_iff hA_zero).mp (hA_comp ▸ hg.hasSum)
  have hC_inj : Function.Injective (fun k : ℕ ↦ (N : ℤ) + (k : ℤ)) :=
    fun _ _ h ↦ Nat.cast_injective (add_left_cancel h)
  have hC_zero : ∀ m ∉ Set.range (fun k : ℕ ↦ (N : ℤ) + (k : ℤ)), C m = 0 := fun m hm ↦ by
    have hlt_m : m < (N : ℤ) := by
      by_contra hge; apply hm; refine ⟨(m - N).toNat, ?_⟩
      dsimp only; have := Int.toNat_of_nonneg (sub_nonneg.mpr (not_lt.mp hge)); linarith
    simp [C, not_lt.mpr hlt_m.le]
  have hC_comp : C ∘ (fun k : ℕ ↦ (N : ℤ) + (k : ℤ)) = g := funext fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [C, hg0]
    · dsimp only [Function.comp_apply, C]; split_ifs with h
      · exact hpos k hk
      · exfalso; omega
  have hC_has : HasSum C (∑' k : ℕ, g k) :=
    (hC_inj.hasSum_iff hC_zero).mp (hC_comp ▸ hg.hasSum)
  have hB_fin : ∀ m ∉ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), B m = 0 := fun m hm ↦ by
    rw [Finset.mem_Icc] at hm; simp [B, show ¬ (0 < m ∧ m < (N : ℤ)) by omega]
  have hB_sum : Summable B := summable_of_ne_finset_zero hB_fin
  have hB_tsum : ∑' m : ℤ, B m = ∑ k ∈ Finset.Icc 1 (N - 1), f (k : ℤ) := by
    rw [tsum_eq_sum hB_fin]
    refine (Finset.sum_bij (fun (k : ℕ) _ ↦ (k : ℤ))
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
      (fun _ _ _ _ h ↦ Nat.cast_injective h)
      (fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        exact ⟨j.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        dsimp only [B]; split_ifs with h
        · rfl
        · exfalso; omega)).symm
  refine ⟨hsplit ▸ (hA_has.summable.add hB_sum).add hC_has.summable, ?_⟩
  conv_lhs => rw [hsplit]
  rw [Summable.tsum_add (hA_has.summable.add hB_sum) hC_has.summable,
    Summable.tsum_add hA_has.summable hB_sum, hA_has.tsum_eq, hC_has.tsum_eq, hB_tsum]
  ring

private lemma invMulSub_nat_tail_le (N : ℕ) (hN : 1 ≤ N) :
    Summable (fun k : ℕ ↦ if 1 ≤ k then ((k : ℝ) * ((N : ℝ) + k))⁻¹ else 0) ∧
      (∑' k : ℕ, if 1 ≤ k then ((k : ℝ) * ((N : ℝ) + k))⁻¹ else 0) ≤
        (harmonic N : ℝ) / N := by
  let g : ℕ → ℝ := fun k ↦ if 1 ≤ k then ((k : ℝ) * ((N : ℝ) + k))⁻¹ else 0
  have hg_nn : ∀ k, 0 ≤ g k := fun k ↦ by dsimp [g]; split_ifs <;> positivity
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hfin : ∀ s : Finset ℕ, ∑ k ∈ s, g k ≤ (harmonic N : ℝ) / N := fun s ↦ by
    let M : ℕ := max N (s.sup id)
    have hNM : N ≤ M := le_max_left _ _
    have hs_sub : s ⊆ insert 0 (Finset.Icc 1 M) := fun k hk ↦ by
      have hkM : k ≤ M := le_trans (Finset.le_sup (f := id) hk) (le_max_right _ _)
      rw [Finset.mem_insert, Finset.mem_Icc]; omega
    have hle1 : ∑ k ∈ s, g k ≤ ∑ k ∈ Finset.Icc 1 M, g k :=
      (Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun k _ _ ↦ hg_nn k).trans_eq
        (by rw [Finset.sum_insert (by simp), show g 0 = 0 by simp [g], zero_add])
    have hmul : (N : ℝ) * ∑ k ∈ Finset.Icc 1 M, g k ≤ (harmonic N : ℝ) := by
      have hpart : ∀ k ∈ Finset.Icc 1 M,
          (N : ℝ) * g k = (k : ℝ)⁻¹ - ((k + N : ℕ) : ℝ)⁻¹ := fun k hk ↦ by
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
        have hkn_pos : (0 : ℝ) < (k : ℝ) + N := by positivity
        simp only [g, hk1, ↓reduceIte, Nat.cast_add]
        field_simp [hN_pos.ne', hk_pos.ne', hkn_pos.ne']; ring
      rw [Finset.mul_sum, Finset.sum_congr rfl hpart, Finset.sum_sub_distrib]
      have hbij : ∑ k ∈ Finset.Icc 1 M, ((k + N : ℕ) : ℝ)⁻¹ =
          ∑ j ∈ Finset.Icc (N + 1) (M + N), (j : ℝ)⁻¹ :=
        Finset.sum_bij (fun k _ ↦ k + N) (fun k hk ↦ by simp at hk ⊢; omega)
          (fun _ _ _ _ h ↦ by omega)
          (fun j hj ↦ ⟨j - N, by simp at hj ⊢; omega, by simp at hj; omega⟩) (fun _ _ ↦ rfl)
      have hunion : Finset.Icc 1 M = Finset.Icc 1 N ∪ Finset.Icc (N + 1) M := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) M) :=
        Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by simp only [Finset.mem_Icc] at hk1 hk2; omega
      have hle2 : ∑ j ∈ Finset.Icc (N + 1) M, (j : ℝ)⁻¹ ≤
          ∑ j ∈ Finset.Icc (N + 1) (M + N), (j : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by simp at hj ⊢; omega)
          fun _ _ _ ↦ by positivity
      have hhar : ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ = (harmonic N : ℝ) := by
        rw [harmonic_eq_sum_Icc, Rat.cast_sum]; simp_rw [Rat.cast_inv, Rat.cast_natCast]
      rw [hbij, hunion, Finset.sum_union hdisj, hhar]; linarith
    exact le_trans hle1 ((le_div_iff₀ hN_pos).mpr (by linarith))
  exact ⟨summable_of_sum_le hg_nn hfin, Real.tsum_le_of_sum_le hg_nn hfin⟩

private lemma invMulSub_nat_le (N : ℕ) (hN : 1 ≤ N) :
    Summable (invMulSubTerm (N : ℤ)) ∧
      (∑' m₁ : ℤ, invMulSubTerm (N : ℤ) m₁) ≤ 4 * (harmonic N : ℝ) / N := by
  obtain ⟨ht_sum, ht_le⟩ := invMulSub_nat_tail_le N hN
  let g : ℕ → ℝ := fun k ↦ if 1 ≤ k then ((k : ℝ) * ((N : ℝ) + k))⁻¹ else 0
  have hsplit := summable_tsum_split_nat N (f := invMulSubTerm (N : ℤ)) (g := g)
    (by simp [invMulSubTerm]) (by simp [invMulSubTerm]) (by simp [g])
    (fun k hk ↦ by rw [invMulSubTerm_neg_nat hk]; simp [g, hk])
    (fun k hk ↦ by rw [invMulSubTerm_add_nat hk]; simp [g, hk]) ht_sum
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hmid : ∑ k ∈ Finset.Icc 1 (N - 1), invMulSubTerm (N : ℤ) (k : ℤ) ≤
      2 * (harmonic N : ℝ) / N := by
    have hmul : (N : ℝ) * ∑ k ∈ Finset.Icc 1 (N - 1), invMulSubTerm (N : ℤ) (k : ℤ) ≤
        2 * (harmonic N : ℝ) := by
      have hpart : ∀ k ∈ Finset.Icc 1 (N - 1),
          (N : ℝ) * invMulSubTerm (N : ℤ) (k : ℤ) = (k : ℝ)⁻¹ + ((N - k : ℕ) : ℝ)⁻¹ := by
        intro k hk; obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
        rw [invMulSubTerm_cast_nat hk1 hkN]
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
        have hnk_pos : (0 : ℝ) < (N : ℝ) - k := by
          have : (k : ℝ) < N := Nat.cast_lt.mpr (by omega); linarith
        rw [Nat.cast_sub (by omega : k ≤ N)]
        field_simp [hN_pos.ne', hk_pos.ne', hnk_pos.ne']; ring
      rw [Finset.mul_sum, Finset.sum_congr rfl hpart, Finset.sum_add_distrib]
      have hbij : ∑ k ∈ Finset.Icc 1 (N - 1), ((N - k : ℕ) : ℝ)⁻¹ =
          ∑ k ∈ Finset.Icc 1 (N - 1), (k : ℝ)⁻¹ :=
        Finset.sum_bij (fun k _ ↦ N - k) (fun k hk ↦ by simp at hk ⊢; omega)
          (fun k₁ hk₁ k₂ hk₂ h ↦ by simp at hk₁ hk₂; omega)
          (fun j hj ↦ ⟨N - j, by simp at hj ⊢; omega, by simp at hj; omega⟩) (fun _ _ ↦ rfl)
      have hhar : ∑ k ∈ Finset.Icc 1 (N - 1), (k : ℝ)⁻¹ ≤ (harmonic N : ℝ) := by
        rw [harmonic_eq_sum_Icc, Rat.cast_sum]; simp_rw [Rat.cast_inv, Rat.cast_natCast]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by simp at hk ⊢; omega)
          fun _ _ _ ↦ by positivity
      rw [hbij, ← two_mul]; linarith
    exact (le_div_iff₀ hN_pos).mpr (by linarith)
  refine ⟨hsplit.1, ?_⟩; rw [hsplit.2]
  have halg : 2 * ((harmonic N : ℝ) / N) + 2 * (harmonic N : ℝ) / N =
      4 * (harmonic N : ℝ) / N := by ring
  linarith [ht_le, hmid, halg]

/-- Summability of `1 / |m₁ * (N - m₁)|` over `m₁ ≠ 0, N` (Eq. (2.10)). -/
theorem summable_inv_mul_sub {N : ℤ} (hN : N ≠ 0) :
    Summable (fun m₁ : ℤ ↦ if m₁ ≠ 0 ∧ m₁ ≠ N then
      |(m₁ : ℝ) * ((N : ℝ) - m₁)|⁻¹ else 0) := by
  have hnat := (invMulSub_nat_le N.natAbs (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hN))).1
  rcases le_or_gt 0 N with hge | hlt
  · rw [Int.natAbs_of_nonneg hge] at hnat; exact hnat
  · rw [Int.ofNat_natAbs_of_nonpos hlt.le] at hnat
    exact ((Equiv.neg ℤ).summable_iff.mpr hnat).congr fun m₁ ↦ invMulSubTerm_neg N m₁

/-- Upper bound Eq. (2.10): for `3 ≤ |N|`,
`∑' m₁, (if m₁ ≠ 0 ∧ m₁ ≠ N then |(m₁ : ℝ) * (N - m₁)|⁻¹ else 0) ≤ 8 * Real.log |N| / |N|`. -/
theorem sum_inv_mul_sub_le {N : ℤ} (hN : 3 ≤ N.natAbs) :
    (∑' m₁ : ℤ, if m₁ ≠ 0 ∧ m₁ ≠ N then |(m₁ : ℝ) * ((N : ℝ) - m₁)|⁻¹ else 0) ≤
      8 * Real.log N.natAbs / N.natAbs := by
  have hnat := (invMulSub_nat_le N.natAbs (by omega)).2
  have hsum_le : (∑' m₁ : ℤ, invMulSubTerm N m₁) ≤ 4 * (harmonic N.natAbs : ℝ) / N.natAbs := by
    rcases le_or_gt 0 N with hge | hlt
    · rwa [← Int.natAbs_of_nonneg hge]
    · rw [Int.ofNat_natAbs_of_nonpos hlt.le] at hnat
      have hts : (∑' m₁ : ℤ, invMulSubTerm N m₁) = ∑' m₁ : ℤ, invMulSubTerm (-N) m₁ := by
        rw [← (Equiv.neg ℤ).tsum_eq]
        exact tsum_congr fun m₁ ↦ by
          simp only [Equiv.neg_apply]; exact invMulSubTerm_neg_symm N m₁
      rwa [hts]
  have hhar_le : (harmonic N.natAbs : ℝ) ≤ 1 + Real.log N.natAbs :=
    harmonic_le_one_add_log N.natAbs
  have hlog3 : 1 < Real.log 3 := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
  have hlogN : 1 ≤ Real.log N.natAbs :=
    hlog3.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
  have hhar_2log : (harmonic N.natAbs : ℝ) ≤ 2 * Real.log N.natAbs := by linarith
  have hN_pos : (0 : ℝ) < N.natAbs := Nat.cast_pos.mpr (by omega)
  calc (∑' m₁ : ℤ, if m₁ ≠ 0 ∧ m₁ ≠ N then |(m₁ : ℝ) * ((N : ℝ) - m₁)|⁻¹ else 0)
      = ∑' m₁ : ℤ, invMulSubTerm N m₁ := rfl
    _ ≤ 4 * (harmonic N.natAbs : ℝ) / N.natAbs := hsum_le
    _ ≤ 4 * (2 * Real.log N.natAbs) / N.natAbs := by gcongr
    _ = 8 * Real.log N.natAbs / N.natAbs := by ring

private lemma invMulSubSq_nat_tail_le (N : ℕ) (hN : 1 ≤ N) :
    Summable (fun k : ℕ ↦ if 1 ≤ k then (((k : ℝ) * ((N : ℝ) + k))⁻¹) ^ 2 else 0) ∧
      (∑' k : ℕ, if 1 ≤ k then (((k : ℝ) * ((N : ℝ) + k))⁻¹) ^ 2 else 0) ≤
        Real.pi ^ 2 / 6 / (N : ℝ) ^ 2 := by
  let g : ℕ → ℝ := fun k ↦ if 1 ≤ k then (((k : ℝ) * ((N : ℝ) + k))⁻¹) ^ 2 else 0
  have hz := hasSum_zeta_two.mul_left ((N : ℝ) ^ 2)⁻¹
  have hle : ∀ k : ℕ, g k ≤ ((N : ℝ) ^ 2)⁻¹ * ((1 : ℝ) / (k : ℝ) ^ 2) := fun k ↦ by
    dsimp only [g]; split_ifs with hk
    · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hinv := inv_anti₀ (mul_pos hk_pos hN_pos)
        (mul_le_mul_of_nonneg_left (by linarith : (N : ℝ) ≤ N + k) hk_pos.le)
      calc (((k : ℝ) * ((N : ℝ) + k))⁻¹) ^ 2 ≤ (((k : ℝ) * N)⁻¹) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hinv 2
        _ = ((N : ℝ) ^ 2)⁻¹ * (1 / (k : ℝ) ^ 2) := by ring
    · positivity
  have hg_sum : Summable g := hz.summable.of_nonneg_of_le
    (fun k ↦ by dsimp [g]; split_ifs <;> positivity) hle
  refine ⟨hg_sum, ?_⟩
  have hts := hg_sum.tsum_le_tsum hle hz.summable; rw [hz.tsum_eq] at hts
  linarith [show ((N : ℝ) ^ 2)⁻¹ * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / 6 / (N : ℝ) ^ 2 by ring]

private lemma invMulSubSq_nat_le (N : ℕ) (hN : 1 ≤ N) :
    Summable (fun m₁ : ℤ ↦ invMulSubTerm (N : ℤ) m₁ ^ 2) ∧
      (∑' m₁ : ℤ, invMulSubTerm (N : ℤ) m₁ ^ 2) ≤ Real.pi ^ 2 / (N : ℝ) ^ 2 := by
  obtain ⟨ht_sum, ht_le⟩ := invMulSubSq_nat_tail_le N hN
  let g : ℕ → ℝ := fun k ↦ if 1 ≤ k then (((k : ℝ) * ((N : ℝ) + k))⁻¹) ^ 2 else 0
  have hsplit := summable_tsum_split_nat N (f := fun m₁ : ℤ ↦ invMulSubTerm (N : ℤ) m₁ ^ 2)
    (g := g) (by simp [invMulSubTerm]) (by simp [invMulSubTerm]) (by simp [g])
    (fun k hk ↦ by rw [invMulSubTerm_neg_nat hk]; simp [g, hk])
    (fun k hk ↦ by rw [invMulSubTerm_add_nat hk]; simp [g, hk]) ht_sum
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hmid : ∑ k ∈ Finset.Icc 1 (N - 1), invMulSubTerm (N : ℤ) (k : ℤ) ^ 2 ≤
      4 * Real.pi ^ 2 / 6 / (N : ℝ) ^ 2 := by
    have hterm : ∀ k ∈ Finset.Icc 1 (N - 1), invMulSubTerm (N : ℤ) (k : ℤ) ^ 2 ≤
        ((N : ℝ) ^ 2)⁻¹ * 2 * ((1 : ℝ) / (k : ℝ) ^ 2 + (1 : ℝ) / ((N - k : ℕ) : ℝ) ^ 2) := by
      intro k hk; obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
      rw [invMulSubTerm_cast_nat hk1 hkN]
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hnk_pos : (0 : ℝ) < (N : ℝ) - k := by
        have : (k : ℝ) < N := Nat.cast_lt.mpr (by omega); linarith
      have heq : ((k : ℝ) * ((N : ℝ) - k))⁻¹ =
          (N : ℝ)⁻¹ * ((k : ℝ)⁻¹ + ((N - k : ℕ) : ℝ)⁻¹) := by
        rw [Nat.cast_sub (by omega : k ≤ N)]
        field_simp [hN_pos.ne', hk_pos.ne', hnk_pos.ne']; ring
      have h2 : ((k : ℝ)⁻¹ + ((N - k : ℕ) : ℝ)⁻¹) ^ 2 ≤
          2 * ((1 : ℝ) / (k : ℝ) ^ 2 + (1 : ℝ) / ((N - k : ℕ) : ℝ) ^ 2) := by
        have hsq : 0 ≤ ((k : ℝ)⁻¹ - ((N - k : ℕ) : ℝ)⁻¹) ^ 2 := sq_nonneg _
        rw [one_div, one_div, ← inv_pow, ← inv_pow]; linarith [hsq]
      rw [heq, mul_pow, inv_pow]; nlinarith [show (0 : ℝ) ≤ ((N : ℝ) ^ 2)⁻¹ by positivity]
    have hsum1 := (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
    have hbij : ∑ k ∈ Finset.Icc 1 (N - 1), (1 : ℝ) / ((N - k : ℕ) : ℝ) ^ 2 =
        ∑ k ∈ Finset.Icc 1 (N - 1), (1 : ℝ) / (k : ℝ) ^ 2 :=
      Finset.sum_bij (fun k _ ↦ N - k) (fun k hk ↦ by simp at hk ⊢; omega)
        (fun k₁ hk₁ k₂ hk₂ h ↦ by simp at hk₁ hk₂; omega)
        (fun j hj ↦ ⟨N - j, by simp at hj ⊢; omega, by simp at hj; omega⟩) (fun _ _ ↦ rfl)
    rw [Finset.sum_add_distrib, hbij, ← two_mul] at hsum1
    have hz_le : ∑ k ∈ Finset.Icc 1 (N - 1), (1 : ℝ) / (k : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 := by
      rw [← hasSum_zeta_two.tsum_eq]
      exact hasSum_zeta_two.summable.sum_le_tsum (Finset.Icc 1 (N - 1)) fun _ _ ↦ by positivity
    have hmul_le := mul_le_mul_of_nonneg_left hz_le (by positivity : 0 ≤ ((N : ℝ) ^ 2)⁻¹ * 2 * 2)
    have h4 : ((N : ℝ) ^ 2)⁻¹ * 2 * 2 * (Real.pi ^ 2 / 6) = 4 * Real.pi ^ 2 / 6 / (N : ℝ) ^ 2 := by
      ring
    linarith [hsum1, hmul_le, h4]
  refine ⟨hsplit.1, ?_⟩; rw [hsplit.2]
  have halg : 2 * (Real.pi ^ 2 / 6 / (N : ℝ) ^ 2) + 4 * Real.pi ^ 2 / 6 / (N : ℝ) ^ 2 =
      Real.pi ^ 2 / (N : ℝ) ^ 2 := by ring
  linarith [ht_le, hmid, halg]

/-- Square-summability of `1 / |m₁ * (N - m₁)|` over `m₁ ≠ 0, N`. -/
theorem summable_inv_mul_sub_sq {N : ℤ} (hN : N ≠ 0) :
    Summable (fun m₁ : ℤ ↦ (if m₁ ≠ 0 ∧ m₁ ≠ N then
      |(m₁ : ℝ) * ((N : ℝ) - m₁)|⁻¹ else 0) ^ 2) := by
  have hnat := (invMulSubSq_nat_le N.natAbs (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hN))).1
  rcases le_or_gt 0 N with hge | hlt
  · rw [Int.natAbs_of_nonneg hge] at hnat; exact hnat
  · rw [Int.ofNat_natAbs_of_nonpos hlt.le] at hnat
    exact ((Equiv.neg ℤ).summable_iff.mpr hnat).congr fun m₁ ↦ by
      simp only [Function.comp_apply, Equiv.neg_apply, invMulSubTerm_neg]; rfl

/-- Square-sum upper bound:
`∑' m₁, (if m₁ ≠ 0 ∧ m₁ ≠ N then |(m₁ : ℝ) * (N - m₁)|⁻¹ ^ 2 else 0) ≤ π^2 / |N|^2`. -/
theorem sum_inv_mul_sub_sq_le {N : ℤ} (hN : N ≠ 0) :
    (∑' m₁ : ℤ, if m₁ ≠ 0 ∧ m₁ ≠ N then
      |(m₁ : ℝ) * ((N : ℝ) - m₁)|⁻¹ ^ 2 else 0) ≤ Real.pi ^ 2 / (N.natAbs : ℝ) ^ 2 := by
  have hnat := (invMulSubSq_nat_le N.natAbs (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hN))).2
  have heq_sq : (fun m₁ : ℤ ↦ if m₁ ≠ 0 ∧ m₁ ≠ N then
      |(m₁ : ℝ) * ((N : ℝ) - m₁)|⁻¹ ^ 2 else 0) = fun m₁ : ℤ ↦ invMulSubTerm N m₁ ^ 2 := by
    ext m₁; dsimp only [invMulSubTerm]; split_ifs <;> simp
  rw [heq_sq]
  rcases le_or_gt 0 N with hge | hlt
  · rwa [← Int.natAbs_of_nonneg hge]
  · rw [Int.ofNat_natAbs_of_nonpos hlt.le] at hnat
    have hts : (∑' m₁ : ℤ, invMulSubTerm N m₁ ^ 2) = ∑' m₁ : ℤ, invMulSubTerm (-N) m₁ ^ 2 := by
      rw [← (Equiv.neg ℤ).tsum_eq]
      exact tsum_congr fun m₁ ↦ by simp only [Equiv.neg_apply]; rw [invMulSubTerm_neg_symm N m₁]
    rwa [hts]

end TailSums

end Papers.arxiv_1407_4994
