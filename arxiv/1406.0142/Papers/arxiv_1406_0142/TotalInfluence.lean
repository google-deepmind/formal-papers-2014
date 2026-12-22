module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, "Orthogonal basis for
   functions over a slice of the Boolean hypercube", arXiv:1406.0142 (v2),
   https://arxiv.org/abs/1406.0142, DOI: https://doi.org/10.37236/4567. Original paper copyright
   (c) 2014 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_1406_0142.Basic
public import Papers.arxiv_1406_0142.Dimension
public import Papers.arxiv_1406_0142.Influence
public import Papers.arxiv_1406_0142.InfluenceBounds
public import Papers.arxiv_1406_0142.InfluenceTransposition
public import Papers.arxiv_1406_0142.Norms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1406_0142.Orthogonal
import Papers.arxiv_1406_0142.TopSets

/-!
# Gelfand–Tsetlin Eigenvalues, Total Influence Formula, and Poincaré Inequality (§5)

This module proves Lemmas 5.4, 5.5, and 5.6 of Filmus (2014):

* **Lemma 5.4** (`sum_transpositions_lt_chiB`, `sum_transpositions_lt`):
  `∑_{i < m} f^{(i m)} = ∑_B λ_m(B) \hat{f}(B) χ_B`;
* **Lemma 5.5** (`sum_transpositions_le`, `partialTotalInfluence_eq`, `totalInfluence_eq`):
  `∑_{i < j < m} f^{(i j)} = ∑_B τ_m(B) \hat{f}(B) χ_B`, and explicit spectral formulas for
  `Inf^m[f]` and `Inf[f]`;
* **Lemma 5.6** (`poincare_inequality`): `Var[f] ≤ Inf[f] ≤ d · Var[f]`.
-/

public section

open MvPolynomial Equiv Finset

namespace Papers.arxiv_1406_0142

variable {n : ℕ}

/-! ## Lemma 5.4: Gelfand–Tsetlin eigenvalues `λ_m(B)` -/

/-- The Young–Jucys–Murphy eigenvalue `λ_m(B)` (0-indexed `m < n`, corresponding to `m+1` in the
paper): `i - 1` if `B i = m`, and `m - #{i | B i < m}` if `m ∉ range B`. -/
noncomputable def lambdaB (n m : ℕ) {d : ℕ} (B : Fin d → Fin n) : ℝ :=
  if h : ∃ i : Fin d, (B i : ℕ) = m then
    ((Classical.choose h).1 : ℝ) - 1
  else
    (m : ℝ) - (#(Finset.univ.filter fun i : Fin d ↦ (B i : ℕ) < m) : ℝ)

theorem lambdaB_zero {d : ℕ} {B : Fin d → Fin n} (hB : IsTopSet B) :
    lambdaB n 0 B = 0 := by
  have hnot : ¬∃ i : Fin d, (B i : ℕ) = 0 := by
    rintro ⟨i, hi⟩
    have := (isTopSet_iff.mp hB).2 i
    omega
  rw [lambdaB, dite_eq_right_of_eq_false (eq_false hnot)]
  have hempty : (Finset.univ.filter fun i : Fin d ↦ (B i : ℕ) < 0) = ∅ := by
    ext i; simp
  rw [hempty]
  simp

private theorem lambdaB_succ_of_not_mem_both {d m : ℕ} {B : Fin d → Fin n}
    (h1 : ∀ i : Fin d, (B i : ℕ) ≠ m) (h2 : ∀ i : Fin d, (B i : ℕ) ≠ m + 1) :
    lambdaB n (m + 1) B = lambdaB n m B + 1 := by
  have hn1 : ¬∃ i : Fin d, (B i : ℕ) = m := fun ⟨i, hi⟩ ↦ h1 i hi
  have hn2 : ¬∃ i : Fin d, (B i : ℕ) = m + 1 := fun ⟨i, hi⟩ ↦ h2 i hi
  rw [lambdaB, dite_eq_right_of_eq_false (eq_false hn2),
    lambdaB, dite_eq_right_of_eq_false (eq_false hn1)]
  have hfilt : (Finset.univ.filter fun i : Fin d ↦ (B i : ℕ) < m + 1) =
      Finset.univ.filter fun i : Fin d ↦ (B i : ℕ) < m := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := h1 i
    omega
  rw [hfilt]
  push_cast
  ring

private theorem lambdaB_succ_of_mem_both {d m : ℕ} {B : Fin d → Fin n} (hBmono : StrictMono B)
    {i j : Fin d} (hi : (B i : ℕ) = m) (hj : (B j : ℕ) = m + 1) :
    lambdaB n (m + 1) B = lambdaB n m B + 1 := by
  have hex1 : ∃ k : Fin d, (B k : ℕ) = m := ⟨i, hi⟩
  have hex2 : ∃ k : Fin d, (B k : ℕ) = m + 1 := ⟨j, hj⟩
  have hc1 : Classical.choose hex1 = i :=
    hBmono.injective (Fin.ext ((Classical.choose_spec hex1).trans hi.symm))
  have hc2 : Classical.choose hex2 = j :=
    hBmono.injective (Fin.ext ((Classical.choose_spec hex2).trans hj.symm))
  have hji : j.1 = i.1 + 1 := by
    have hlt : i < j := hBmono.lt_iff_lt.mp (by rw [Fin.lt_def, hi, hj]; omega)
    by_contra hne
    have hbetween : i.1 + 1 < j.1 := by omega
    let k : Fin d := ⟨i.1 + 1, by omega⟩
    have h1 : B i < B k := hBmono (by simp [k, Fin.lt_def])
    have h2 : B k < B j := hBmono (by simp [k, Fin.lt_def]; omega)
    have h1' : m < (B k : ℕ) := by rw [← hi]; exact h1
    have h2' : (B k : ℕ) < m + 1 := by rw [← hj]; exact h2
    omega
  rw [lambdaB, dite_eq_left_of_eq_true (eq_true hex2),
    lambdaB, dite_eq_left_of_eq_true (eq_true hex1), hc1, hc2, hji]
  push_cast
  ring

private theorem lambdaB_of_mem {d m : ℕ} {B : Fin d → Fin n} (hBmono : StrictMono B)
    {i : Fin d} (hi : (B i : ℕ) = m) :
    lambdaB n m B = (i.1 : ℝ) - 1 := by
  have hex : ∃ k : Fin d, (B k : ℕ) = m := ⟨i, hi⟩
  have hc : Classical.choose hex = i :=
    hBmono.injective (Fin.ext ((Classical.choose_spec hex).trans hi.symm))
  rw [lambdaB, dite_eq_left_of_eq_true (eq_true hex), hc]

private theorem lambdaB_of_not_mem_at {d m : ℕ} {B : Fin d → Fin n} (hBmono : StrictMono B)
    (_hm : m < n) {i : Fin d} (hi : (B i : ℕ) = m + 1) (hnot : ∀ k : Fin d, (B k : ℕ) ≠ m) :
    lambdaB n m B = (m : ℝ) - (i.1 : ℝ) := by
  have hn : ¬∃ k : Fin d, (B k : ℕ) = m := fun ⟨k, hk⟩ ↦ hnot k hk
  rw [lambdaB, dite_eq_right_of_eq_false (eq_false hn)]
  have hfilt : (Finset.univ.filter fun k : Fin d ↦ (B k : ℕ) < m) = Finset.Iio i := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    constructor
    · intro hk
      by_contra hle
      have hge : B i ≤ B k := hBmono.monotone (not_lt.mp hle)
      have : m + 1 ≤ (B k : ℕ) := by rw [← hi]; exact hge
      omega
    · intro hk
      have hlt : B k < B i := hBmono hk
      have hlt' : (B k : ℕ) < m + 1 := by rw [← hi]; exact hlt
      have hne := hnot k
      omega
  rw [hfilt, Fin.card_Iio]

private theorem lambdaB_succ_of_mem_left {d m : ℕ} {B : Fin d → Fin n} (hBmono : StrictMono B)
    {i : Fin d} (hi : (B i : ℕ) = m) (hnot : ∀ k : Fin d, (B k : ℕ) ≠ m + 1) :
    lambdaB n (m + 1) B = (m : ℝ) - (i.1 : ℝ) := by
  have hn : ¬∃ k : Fin d, (B k : ℕ) = m + 1 := fun ⟨k, hk⟩ ↦ hnot k hk
  rw [lambdaB, dite_eq_right_of_eq_false (eq_false hn)]
  have hfilt : (Finset.univ.filter fun k : Fin d ↦ (B k : ℕ) < m + 1) = Finset.Iic i := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
    constructor
    · intro hk
      by_contra hgt
      have hlt : B i < B k := hBmono (not_le.mp hgt)
      have : m < (B k : ℕ) := by rw [← hi]; exact hlt
      omega
    · intro hk
      have hle : B k ≤ B i := hBmono.monotone hk
      have : (B k : ℕ) ≤ m := by rw [← hi]; exact hle
      omega
  rw [hfilt, Fin.card_Iic]
  push_cast
  ring

private theorem swap_conj_swap {m : ℕ} (hm : m + 1 < n) (i : Fin m) :
    Equiv.swap (⟨i.1, by omega⟩ : Fin n) ⟨m + 1, hm⟩ =
      Equiv.swap (⟨m, by omega⟩ : Fin n) ⟨m + 1, hm⟩ *
        Equiv.swap (⟨i.1, by omega⟩ : Fin n) ⟨m, by omega⟩ *
        Equiv.swap (⟨m, by omega⟩ : Fin n) ⟨m + 1, hm⟩ := by
  ext x
  simp only [Equiv.Perm.mul_apply]
  have hi_ne_m : (⟨i.1, by omega⟩ : Fin n) ≠ ⟨m, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hi_ne_m1 : (⟨i.1, by omega⟩ : Fin n) ≠ ⟨m + 1, hm⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hm_ne_m1 : (⟨m, by omega⟩ : Fin n) ≠ ⟨m + 1, hm⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  by_cases h1 : x = ⟨i.1, by omega⟩
  · subst h1
    simp [Equiv.swap_apply_of_ne_of_ne hi_ne_m hi_ne_m1]
  · by_cases h2 : x = ⟨m, by omega⟩
    · subst h2
      rw [Equiv.swap_apply_of_ne_of_ne hi_ne_m.symm hm_ne_m1, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hi_ne_m1.symm hm_ne_m1.symm, Equiv.swap_apply_right]
    · by_cases h3 : x = ⟨m + 1, hm⟩
      · subst h3
        simp [Equiv.swap_apply_of_ne_of_ne hi_ne_m hi_ne_m1]
      · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1 h3,
          Equiv.swap_apply_of_ne_of_ne h2 h3]

/-- **Lemma 5.4 (basis version).** For every top set `B` and `m < n`,
`∑_{i < m} χ_B^{(i m)} = λ_m(B) • χ_B`. -/
theorem sum_transpositions_lt_chiB (m : ℕ) : ∀ (hm : m < n) {d : ℕ} (B : Fin d → Fin n),
    IsTopSet B →
    ∑ i : Fin m, rename (Equiv.swap (⟨i.1, by omega⟩ : Fin n) ⟨m, hm⟩)
        (chiB B : MvPolynomial (Fin n) ℝ) =
      lambdaB n m B • (chiB B : MvPolynomial (Fin n) ℝ) := by
  induction m with
  | zero =>
    intro hm d B hB
    simp [lambdaB_zero hB]
  | succ m ih =>
    intro hm d B hB
    have hm' : m < n := by omega
    let xm : Fin n := ⟨m, hm'⟩
    let xm1 : Fin n := ⟨m + 1, hm⟩
    let π := Equiv.swap xm xm1
    have hsplit : ∑ i : Fin (m + 1), rename (Equiv.swap (⟨i.1, by omega⟩ : Fin n) xm1)
          (chiB B : MvPolynomial (Fin n) ℝ) =
        rename π (∑ i : Fin m, rename (Equiv.swap (⟨i.1, by omega⟩ : Fin n) xm)
          (rename π (chiB B : MvPolynomial (Fin n) ℝ))) +
        rename π (chiB B : MvPolynomial (Fin n) ℝ) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      congr 1
      · rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [rename_rename, rename_rename]
        congr 1
        rw [swap_conj_swap hm i]; rfl
    rw [hsplit]
    by_cases hmem_m : xm ∈ Set.range B <;> by_cases hmem_m1 : xm1 ∈ Set.range B
    · have hren : rename π (chiB B : MvPolynomial (Fin n) ℝ) = chiB B :=
        rename_swap_chiB_of_mem_both hm (isTopSet_iff.mp hB).1 hmem_m hmem_m1
      rw [hren, ih hm' B hB, map_smul, hren]
      obtain ⟨i, hi⟩ := hmem_m
      obtain ⟨j, hj⟩ := hmem_m1
      have hlam := lambdaB_succ_of_mem_both (isTopSet_iff.mp hB).1
        (congrArg Fin.val hi) (congrArg Fin.val hj)
      rw [hlam, add_smul, one_smul]
    · obtain ⟨i, hi⟩ := hmem_m
      have hB' : IsTopSet (π ∘ B) := isTopSet_swap_of_mem_left hm hB i hi hmem_m1
      have hren := rename_swap_chiB_of_mem_left hm hB i hi hmem_m1
      dsimp only at hren
      let B' := π ∘ B
      let d_val : ℝ := ((m + 1 - 2 * i.1 : ℤ) : ℝ)
      let num : ℝ := ((m - 2 * i.1 : ℤ) : ℝ)
      let num' : ℝ := ((m + 2 - 2 * i.1 : ℤ) : ℝ)
      have hB'i : B' i = xm1 := by
        dsimp only [B', π, Function.comp_apply]; rw [hi]; simp
      have hnot_B'_m : xm ∉ Set.range B' := by
        rintro ⟨k, hk⟩
        dsimp only [B', π, Function.comp_apply] at hk
        have hk' : B k = xm1 := by have := congrArg π hk; simpa [π] using this
        exact hmem_m1 ⟨k, hk'⟩
      have hren' := rename_swap_chiB_of_mem_right hm hB' i hB'i hnot_B'_m
      dsimp only at hren'
      have hB'eq : π ∘ B' = B := by funext k; simp [B', π]
      rw [hB'eq] at hren'
      have ihB := ih hm' B hB
      have ihB' := ih hm' B' hB'
      have hlamB := lambdaB_of_mem (isTopSet_iff.mp hB).1 (congrArg Fin.val hi)
      have hlamB' := lambdaB_of_not_mem_at (isTopSet_iff.mp hB').1 hm'
        (congrArg Fin.val hB'i) (fun k h ↦ hnot_B'_m ⟨k, Fin.ext h⟩)
      have hlam_succ := lambdaB_succ_of_mem_left (isTopSet_iff.mp hB).1
        (congrArg Fin.val hi) (fun k h ↦ hmem_m1 ⟨k, Fin.ext h⟩)
      have hd0 : d_val ≠ 0 := by
        have : 2 * i.1 + 1 ≤ m := by
          have := (isTopSet_iff.mp hB).2 i; rw [hi] at this; exact this
        have hpos : (0 : ℤ) < m + 1 - 2 * i.1 := by omega
        dsimp only [d_val]
        exact_mod_cast hpos.ne'
      rw [hren]
      simp only [map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
      rw [ihB, ihB', hlamB, hlamB', hlam_succ]
      simp only [map_smul]
      rw [hren, hren']
      set u : ℝ := (i.1 : ℝ) - 1
      set v : ℝ := (m : ℝ) - (i.1 : ℝ)
      have hvu : v - u = d_val := by
        dsimp only [u, v, d_val]; push_cast; ring
      have hden_eq : ((m + 1 - 2 * i.1 : ℤ) : ℝ) = d_val := rfl
      have hnum_eq : ((m - 2 * i.1 : ℤ) : ℝ) = d_val - 1 := by
        dsimp only [d_val]; push_cast; ring
      have hnum'_eq : ((m + 2 - 2 * i.1 : ℤ) : ℝ) = d_val + 1 := by
        dsimp only [d_val]; push_cast; ring
      rw [hden_eq, hnum_eq, hnum'_eq]
      change (1 / d_val) • u • ((1 / d_val) • chiB B + ((d_val - 1) / d_val) • chiB B') +
          ((d_val - 1) / d_val) • v •
            (-(1 / d_val) • chiB B' + ((d_val + 1) / d_val) • chiB B) +
          ((1 / d_val) • chiB B + ((d_val - 1) / d_val) • chiB B') = v • chiB B
      have hB_coeff : (1 / d_val) * (u * (1 / d_val)) +
          ((d_val - 1) / d_val) * (v * ((d_val + 1) / d_val)) + (1 / d_val) = v := by
        have : u = v - d_val := by linarith
        rw [this]; field_simp; ring
      have hB'_coeff : (1 / d_val) * (u * ((d_val - 1) / d_val)) +
          ((d_val - 1) / d_val) * (v * -(1 / d_val)) + ((d_val - 1) / d_val) = 0 := by
        have : u = v - d_val := by linarith
        rw [this]; field_simp; ring
      simp only [smul_add, smul_smul]
      calc (((1 / d_val * (u * (1 / d_val))) • (chiB B : MvPolynomial (Fin n) ℝ) +
              (1 / d_val * (u * ((d_val - 1) / d_val))) • (chiB B' : MvPolynomial (Fin n) ℝ)) +
            (((d_val - 1) / d_val * (v * -(1 / d_val))) • (chiB B' : MvPolynomial (Fin n) ℝ) +
              ((d_val - 1) / d_val * (v * ((d_val + 1) / d_val))) •
                (chiB B : MvPolynomial (Fin n) ℝ))) +
            ((1 / d_val) • (chiB B : MvPolynomial (Fin n) ℝ) +
              ((d_val - 1) / d_val) • (chiB B' : MvPolynomial (Fin n) ℝ))
          = (1 / d_val * (u * (1 / d_val)) +
              (d_val - 1) / d_val * (v * ((d_val + 1) / d_val)) + 1 / d_val) •
              (chiB B : MvPolynomial (Fin n) ℝ) +
            (1 / d_val * (u * ((d_val - 1) / d_val)) +
              (d_val - 1) / d_val * (v * -(1 / d_val)) + (d_val - 1) / d_val) •
              (chiB B' : MvPolynomial (Fin n) ℝ) := by
            simp only [add_smul]; abel
        _ = v • (chiB B : MvPolynomial (Fin n) ℝ) +
              (0 : ℝ) • (chiB B' : MvPolynomial (Fin n) ℝ) := by
            rw [hB_coeff, hB'_coeff]
        _ = v • (chiB B : MvPolynomial (Fin n) ℝ) := by simp
    · obtain ⟨i, hi⟩ := hmem_m1
      have hren := rename_swap_chiB_of_mem_right hm hB i hi hmem_m
      dsimp only at hren
      let B' := π ∘ B
      let d_val : ℝ := ((m + 1 - 2 * i.1 : ℤ) : ℝ)
      let num : ℝ := ((m - 2 * i.1 : ℤ) : ℝ)
      let num' : ℝ := ((m + 2 - 2 * i.1 : ℤ) : ℝ)
      have hB'mono : StrictMono B' := by
        intro j k hjk
        have hlt := (isTopSet_iff.mp hB).1 hjk
        by_cases hji : j = i
        · have hBk0 : B k ≠ xm := fun h ↦ hmem_m ⟨k, h⟩
          have hBk1 : B k ≠ xm1 := fun h ↦ by
            have := hlt; rw [hji, hi, h] at this; exact lt_irrefl _ this
          dsimp only [B', Function.comp_apply]
          rw [hji, hi, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hBk0 hBk1]
          have : xm1 < B k := by rw [← hi, ← hji]; exact hlt
          exact lt_trans (by simp [xm, xm1]) this
        · by_cases hki : k = i
          · have hBj0 : B j ≠ xm := fun h ↦ hmem_m ⟨j, h⟩
            have hBj1 : B j ≠ xm1 := fun h ↦ by
              have := hlt; rw [hki, hi, h] at this; exact lt_irrefl _ this
            dsimp only [B', Function.comp_apply]
            rw [hki, hi, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hBj0 hBj1]
            have hBj_lt : B j < xm1 := by rw [← hi, ← hki]; exact hlt
            exact lt_of_le_of_ne (Nat.le_of_lt_succ (Fin.lt_def.mp hBj_lt)) hBj0
          · have hBj0 : B j ≠ xm := fun h ↦ hmem_m ⟨j, h⟩
            have hBj1 : B j ≠ xm1 := fun h ↦
              hji ((isTopSet_iff.mp hB).1.injective (h.trans hi.symm))
            have hBk0 : B k ≠ xm := fun h ↦ hmem_m ⟨k, h⟩
            have hBk1 : B k ≠ xm1 := fun h ↦
              hki ((isTopSet_iff.mp hB).1.injective (h.trans hi.symm))
            dsimp only [B', Function.comp_apply]
            rw [Equiv.swap_apply_of_ne_of_ne hBj0 hBj1, Equiv.swap_apply_of_ne_of_ne hBk0 hBk1]
            exact hlt
      have hB'i : B' i = xm := by
        dsimp only [B', π, Function.comp_apply]; rw [hi, Equiv.swap_apply_right]
      have hnot_B'_m1 : xm1 ∉ Set.range B' := by
        rintro ⟨k, hk⟩
        dsimp only [B', π, Function.comp_apply] at hk
        have hk' : B k = xm := by have := congrArg π hk; simpa [π] using this
        exact hmem_m ⟨k, hk'⟩
      have hlamB := lambdaB_of_not_mem_at (isTopSet_iff.mp hB).1 hm'
        (congrArg Fin.val hi) (fun k h ↦ hmem_m ⟨k, Fin.ext h⟩)
      have hlam_succ := lambdaB_of_mem (isTopSet_iff.mp hB).1 (congrArg Fin.val hi)
      have hBtop_i : 2 * i.1 ≤ m := by
        have := (isTopSet_iff.mp hB).2 i; rw [hi] at this; dsimp only [xm1] at this; omega
      have hd0 : d_val ≠ 0 := by
        have hpos : (0 : ℤ) < m + 1 - 2 * i.1 := by omega
        dsimp only [d_val]
        exact_mod_cast hpos.ne'
      by_cases hm_eq : m = 2 * i.1
      · have hnot_top : ¬ IsTopSet B' := by
          intro htop
          have := (isTopSet_iff.mp htop).2 i
          rw [hB'i] at this
          dsimp only [xm] at this
          omega
        have hchiB'0 : (chiB B' : MvPolynomial (Fin n) ℝ) = 0 :=
          chiB_eq_zero_of_not_isTopSet hB'mono hnot_top
        have hd1 : d_val = 1 := by
          have h1 : (m : ℤ) + 1 - 2 * i.1 = 1 := by omega
          dsimp only [d_val]
          exact_mod_cast h1
        have hd1' : ((m + 1 - 2 * i.1 : ℤ) : ℝ) = 1 := hd1
        have hren1 : rename π (chiB B : MvPolynomial (Fin n) ℝ) = -chiB B := by
          rw [hren, hchiB'0, smul_zero, add_zero, hd1', div_one, neg_one_smul]
        rw [hren1]
        simp only [map_neg, Finset.sum_neg_distrib]
        rw [ih hm' B hB, hlamB, hlam_succ, map_smul, hren1, smul_neg, neg_neg]
        have hvu1 : (m : ℝ) - (i.1 : ℝ) - 1 = (i.1 : ℝ) - 1 := by
          have : (m : ℝ) = 2 * (i.1 : ℝ) := by exact_mod_cast hm_eq
          linarith
        rw [← hvu1]
        simp only [sub_smul, one_smul]
        abel
      · have hB'top : IsTopSet B' := isTopSet_iff.mpr ⟨hB'mono, fun k ↦ by
          by_cases hki : k = i
          · rw [hki, hB'i]; dsimp only [xm]; omega
          · have hBk0 : B k ≠ xm := fun h ↦ hmem_m ⟨k, h⟩
            have hBk1 : B k ≠ xm1 := fun h ↦
              hki ((isTopSet_iff.mp hB).1.injective (h.trans hi.symm))
            dsimp only [B', Function.comp_apply]
            rw [Equiv.swap_apply_of_ne_of_ne hBk0 hBk1]
            exact (isTopSet_iff.mp hB).2 k⟩
        have hren' := rename_swap_chiB_of_mem_left hm hB'top i hB'i hnot_B'_m1
        dsimp only at hren'
        have hBeq : π ∘ B' = B := by funext k; simp [B', π]
        rw [hBeq] at hren'
        have ihB := ih hm' B hB
        have ihB' := ih hm' B' hB'top
        have hlamB' := lambdaB_of_mem hB'mono (congrArg Fin.val hB'i)
        rw [hren]
        simp only [map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
        rw [ihB, ihB', hlamB, hlamB', hlam_succ]
        simp only [map_smul]
        rw [hren, hren']
        set u : ℝ := (i.1 : ℝ) - 1
        set v : ℝ := (m : ℝ) - (i.1 : ℝ)
        have hvu : v - u = d_val := by
          dsimp only [u, v, d_val]; push_cast; ring
        have hden_eq : ((m + 1 - 2 * i.1 : ℤ) : ℝ) = d_val := rfl
        have hnum_eq : ((m - 2 * i.1 : ℤ) : ℝ) = d_val - 1 := by
          dsimp only [d_val]; push_cast; ring
        have hnum'_eq : ((m + 2 - 2 * i.1 : ℤ) : ℝ) = d_val + 1 := by
          dsimp only [d_val]; push_cast; ring
        rw [hden_eq, hnum_eq, hnum'_eq]
        change -(1 / d_val) • v •
              (-(1 / d_val) • chiB B + ((d_val + 1) / d_val) • chiB B') +
            ((d_val + 1) / d_val) • u •
              ((1 / d_val) • chiB B' + ((d_val - 1) / d_val) • chiB B) +
            (-(1 / d_val) • chiB B + ((d_val + 1) / d_val) • chiB B') = u • chiB B
        have hB_coeff : -(1 / d_val) * (v * -(1 / d_val)) +
            ((d_val + 1) / d_val) * (u * ((d_val - 1) / d_val)) + -(1 / d_val) = u := by
          have : v = u + d_val := by linarith
          rw [this]; field_simp; ring
        have hB'_coeff : -(1 / d_val) * (v * ((d_val + 1) / d_val)) +
            ((d_val + 1) / d_val) * (u * (1 / d_val)) + ((d_val + 1) / d_val) = 0 := by
          have : v = u + d_val := by linarith
          rw [this]; field_simp; ring
        simp only [smul_add, smul_smul]
        calc (((-(1 / d_val) * (v * -(1 / d_val))) • (chiB B : MvPolynomial (Fin n) ℝ) +
                (-(1 / d_val) * (v * ((d_val + 1) / d_val))) • (chiB B' : MvPolynomial (Fin n) ℝ)) +
              (((d_val + 1) / d_val * (u * (1 / d_val))) • (chiB B' : MvPolynomial (Fin n) ℝ) +
                ((d_val + 1) / d_val * (u * ((d_val - 1) / d_val))) •
                  (chiB B : MvPolynomial (Fin n) ℝ))) +
              (-(1 / d_val) • (chiB B : MvPolynomial (Fin n) ℝ) +
                ((d_val + 1) / d_val) • (chiB B' : MvPolynomial (Fin n) ℝ))
            = (-(1 / d_val) * (v * -(1 / d_val)) +
                (d_val + 1) / d_val * (u * ((d_val - 1) / d_val)) + -(1 / d_val)) •
                (chiB B : MvPolynomial (Fin n) ℝ) +
              (-(1 / d_val) * (v * ((d_val + 1) / d_val)) +
                (d_val + 1) / d_val * (u * (1 / d_val)) + (d_val + 1) / d_val) •
                (chiB B' : MvPolynomial (Fin n) ℝ) := by
              simp only [add_smul]; abel
          _ = u • (chiB B : MvPolynomial (Fin n) ℝ) +
                (0 : ℝ) • (chiB B' : MvPolynomial (Fin n) ℝ) := by
              rw [hB_coeff, hB'_coeff]
          _ = u • (chiB B : MvPolynomial (Fin n) ℝ) := by simp
    · have hren : rename π (chiB B : MvPolynomial (Fin n) ℝ) = chiB B :=
        rename_swap_chiB_of_not_mem hm hmem_m hmem_m1
      rw [hren, ih hm' B hB, map_smul, hren]
      have hlam := lambdaB_succ_of_not_mem_both
        (fun k h ↦ hmem_m ⟨k, Fin.ext h⟩) (fun k h ↦ hmem_m1 ⟨k, Fin.ext h⟩)
      rw [hlam, add_smul, one_smul]

/-- **Lemma 5.4** (`lem:transposition-sum`). For `f ∈ harmonicSubspace n` and `m < n`,
`∑_{i < m} f^{(i m)} = ∑_B λ_m(B) \hat{f}(B) χ_B`. -/
theorem sum_transpositions_lt {m : ℕ} (hm : m < n) {f : MvPolynomial (Fin n) ℝ}
    (hf : f ∈ harmonicSubspace n) :
    ∑ i : Fin m, rename (Equiv.swap (⟨i.1, by omega⟩ : Fin n) ⟨m, hm⟩) f =
      ∑ d ∈ Finset.range (n / 2 + 1),
        ∑ B : {B : Fin d → Fin n // IsTopSet B},
          (lambdaB n m B.1 * youngFourierCoeff f B) • (chiB B.1 : MvPolynomial (Fin n) ℝ) := by
  conv_lhs =>
    arg 2; ext i; arg 2; rw [youngFourier_expansion hf]
  simp only [map_sum, map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  simp only [← Finset.smul_sum]
  rw [sum_transpositions_lt_chiB m hm B.1 B.2, smul_smul, mul_comm]

/-! ## Lemma 5.5: Total influence formula -/

/-- The eigenvalue `τ_m(B) = m(m-1)/2 - |B ∩ [m]| (m + 1 - |B ∩ [m]|)` of
`∑_{i < j < m} f^{(i j)}` on `χ_B` (Lemma 5.5). -/
noncomputable def tauB (n M : ℕ) {d : ℕ} (B : Fin d → Fin n) : ℝ :=
  let c : ℝ := (#(Finset.univ.filter fun i : Fin d ↦ (B i : ℕ) < M) : ℝ)
  (M : ℝ) * ((M : ℝ) - 1) / 2 - c * ((M : ℝ) + 1 - c)

private theorem tauB_succ {d M : ℕ} {B : Fin d → Fin n} (hBmono : StrictMono B) :
    tauB n M B + lambdaB n M B = tauB n (M + 1) B := by
  by_cases hex : ∃ i : Fin d, (B i : ℕ) = M
  · obtain ⟨i, hi⟩ := hex
    have hlam := lambdaB_of_mem hBmono hi
    have hf1 : (Finset.univ.filter fun k : Fin d ↦ (B k : ℕ) < M) = Finset.Iio i := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
      constructor
      · intro hk; by_contra hle
        have : M ≤ (B k : ℕ) := by rw [← hi]; exact hBmono.monotone (not_lt.mp hle)
        omega
      · intro hk; have hlt : B k < B i := hBmono hk; rw [← hi]; exact hlt
    have hf2 : (Finset.univ.filter fun k : Fin d ↦ (B k : ℕ) < M + 1) = Finset.Iic i := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
      constructor
      · intro hk; by_contra hgt
        have : M < (B k : ℕ) := by rw [← hi]; exact hBmono (not_le.mp hgt)
        omega
      · intro hk; have hle : B k ≤ B i := hBmono.monotone hk
        have : (B k : ℕ) ≤ M := by rw [← hi]; exact hle
        omega
    rw [tauB, tauB, hlam, hf1, hf2, Fin.card_Iio, Fin.card_Iic]
    push_cast
    ring
  · have hnot : ∀ i : Fin d, (B i : ℕ) ≠ M := fun i hi ↦ hex ⟨i, hi⟩
    have hf_eq : (Finset.univ.filter fun k : Fin d ↦ (B k : ℕ) < M + 1) =
        Finset.univ.filter fun k : Fin d ↦ (B k : ℕ) < M := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := hnot k; omega
    rw [tauB, tauB, lambdaB, dite_eq_right_of_eq_false (eq_false hex), hf_eq]
    push_cast
    ring

/-- **Lemma 5.5 (basis version).** For every top set `B` and `M ≤ n`,
`∑_{i < j < M} χ_B^{(i j)} = τ_M(B) • χ_B`. -/
theorem sum_transpositions_le_chiB (M : ℕ) : ∀ (hM : M ≤ n) {d : ℕ} (B : Fin d → Fin n),
    IsTopSet B →
    ∑ m : Fin M, ∑ i : Fin m.1,
        rename (Equiv.swap (⟨i.1, by omega⟩ : Fin n) ⟨m.1, by omega⟩)
          (chiB B : MvPolynomial (Fin n) ℝ) =
      tauB n M B • (chiB B : MvPolynomial (Fin n) ℝ) := by
  induction M with
  | zero =>
    intro hM d B _
    simp [tauB]
  | succ M ih =>
    intro hM d B hB
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (by omega) B hB, sum_transpositions_lt_chiB M (by omega) B hB, ← add_smul,
      tauB_succ (isTopSet_iff.mp hB).1]

/-- **Lemma 5.5 (operator identity).** For `f ∈ harmonicSubspace n` and `M ≤ n`,
`∑_{i < j < M} f^{(i j)} = ∑_B τ_M(B) \hat{f}(B) χ_B`. -/
theorem sum_transpositions_le {M : ℕ} (hM : M ≤ n) {f : MvPolynomial (Fin n) ℝ}
    (hf : f ∈ harmonicSubspace n) :
    ∑ m : Fin M, ∑ i : Fin m.1,
        rename (Equiv.swap (⟨i.1, by omega⟩ : Fin n) ⟨m.1, by omega⟩) f =
      ∑ d ∈ Finset.range (n / 2 + 1),
        ∑ B : {B : Fin d → Fin n // IsTopSet B},
          (tauB n M B.1 * youngFourierCoeff f B) • (chiB B.1 : MvPolynomial (Fin n) ℝ) := by
  conv_lhs =>
    arg 2; ext m; arg 2; ext i; arg 2; rw [youngFourier_expansion hf]
  simp only [map_sum, map_smul]
  have hswap0 : ∑ m : Fin M, ∑ i : Fin m.1, ∑ d ∈ Finset.range (n / 2 + 1),
        ∑ B : {B : Fin d → Fin n // IsTopSet B},
          youngFourierCoeff f B •
            rename (Equiv.swap (⟨i.1, by omega⟩ : Fin n) ⟨m.1, by omega⟩)
              (chiB B.1 : MvPolynomial (Fin n) ℝ) =
      ∑ m : Fin M, ∑ d ∈ Finset.range (n / 2 + 1), ∑ i : Fin m.1,
        ∑ B : {B : Fin d → Fin n // IsTopSet B},
          youngFourierCoeff f B •
            rename (Equiv.swap (⟨i.1, by omega⟩ : Fin n) ⟨m.1, by omega⟩)
              (chiB B.1 : MvPolynomial (Fin n) ℝ) :=
    Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
  rw [hswap0, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hswap1 : ∑ m : Fin M, ∑ i : Fin m.1, ∑ B : {B : Fin d → Fin n // IsTopSet B},
        youngFourierCoeff f B •
          rename (Equiv.swap (⟨i.1, by omega⟩ : Fin n) ⟨m.1, by omega⟩)
            (chiB B.1 : MvPolynomial (Fin n) ℝ) =
      ∑ m : Fin M, ∑ B : {B : Fin d → Fin n // IsTopSet B}, ∑ i : Fin m.1,
        youngFourierCoeff f B •
          rename (Equiv.swap (⟨i.1, by omega⟩ : Fin n) ⟨m.1, by omega⟩)
            (chiB B.1 : MvPolynomial (Fin n) ℝ) :=
    Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
  rw [hswap1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  simp only [← Finset.smul_sum]
  rw [sum_transpositions_le_chiB M hM B.1 B.2, smul_smul, mul_comm]

private theorem partialTotalInfluence_sum_eq {E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ}
    (M : ℕ) (hM : M ≤ n) (hM0 : 0 < M) (f : MvPolynomial (Fin n) ℝ) :
    partialTotalInfluence E M f =
      (∑ m : Fin M, ∑ i : Fin m.1,
        influence E ⟨i.1, by omega⟩ ⟨m.1, by omega⟩ f) / M := by
  dsimp only [partialTotalInfluence]
  simp only [hM0.ne', ↓reduceIte]
  congr 1
  have h1 : (∑ i : Fin n, ∑ j : Fin n,
      if (i : ℕ) < (j : ℕ) ∧ (j : ℕ) < M then influence E i j f else 0) =
      ∑ j : Fin n, if (j : ℕ) < M then
        ∑ i : Fin n, if (i : ℕ) < (j : ℕ) then influence E i j f else 0 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : (j : ℕ) < M
    · simp only [hj, and_true, ↓reduceIte]
    · simp only [hj, and_false, ↓reduceIte, Finset.sum_const_zero]
  rw [h1]
  have h2 : (∑ j : Fin n, if (j : ℕ) < M then
        ∑ i : Fin n, if (i : ℕ) < (j : ℕ) then influence E i j f else 0 else 0) =
      ∑ m : Fin M, ∑ i : Fin m.1, influence E ⟨i.1, by omega⟩ ⟨m.1, by omega⟩ f := by
    rw [← Finset.sum_filter (p := fun j : Fin n ↦ (j : ℕ) < M)]
    symm
    refine Finset.sum_bij (fun m _ ↦ ⟨m.1, by omega⟩) ?_ ?_ ?_ ?_
    · intro m _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩
    · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
    · intro j hj
      exact ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro m _
      rw [← Finset.sum_filter (p := fun i : Fin n ↦ (i : ℕ) < m.1)]
      exact Finset.sum_bij
        (fun (i : Fin m.1) _ ↦ (⟨i.1, lt_trans i.2 (lt_of_lt_of_le m.2 hM)⟩ : Fin n))
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
  rw [h2]

/-- **Lemma 5.5 (`Inf^m[f]`).** For `f ∈ harmonicSubspace n`, `1 ≤ M ≤ n`, and any exchangeable
expectation `E`,
`Inf^M[f] = ∑_B (|B ∩ [M]| (M + 1 - |B ∩ [M]|) / M) \hat{f}(B)² c_B E[χ_{|B|}²]`. -/
theorem partialTotalInfluence_eq {E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} (hE : IsExchangeable E)
    {M : ℕ} (hM : M ≤ n) (hM0 : 0 < M) {f : MvPolynomial (Fin n) ℝ}
    (hf : f ∈ harmonicSubspace n) :
    partialTotalInfluence E M f =
      ∑ d : Fin (n / 2 + 1),
        ∑ B : {B : Fin d.1 → Fin n // IsTopSet B},
          ((#(Finset.univ.filter fun i : Fin d.1 ↦ (B.1 i : ℕ) < M) : ℝ) *
            ((M : ℝ) + 1 - (#(Finset.univ.filter fun i : Fin d.1 ↦ (B.1 i : ℕ) < M) : ℝ)) /
            (M : ℝ)) *
          (youngFourierCoeff f B) ^ 2 * (cB B.1 : ℝ) *
          E ((chiB (stdTop (show 2 * d.1 ≤ n by omega))) ^ 2) := by
  rw [partialTotalInfluence_sum_eq M hM hM0 f]
  have hsum_inf : ∑ m : Fin M, ∑ i : Fin m.1, influence E ⟨i.1, by omega⟩ ⟨m.1, by omega⟩ f =
      ((M : ℝ) * ((M : ℝ) - 1) / 2) * E (f ^ 2) -
        E (f * ∑ m : Fin M, ∑ i : Fin m.1,
          rename (Equiv.swap (⟨i.1, by omega⟩ : Fin n) ⟨m.1, by omega⟩) f) := by
    have hcard : (∑ m : Fin M, ∑ _i : Fin m.1, (1 : ℝ)) = (M : ℝ) * ((M : ℝ) - 1) / 2 := by
      clear hE hf f hM hM0
      induction M with
      | zero => simp
      | succ k ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        push_cast; ring
    simp_rw [hE.influence_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hconst : (∑ m : Fin M, (m.1 : ℝ) * E (f ^ 2)) =
        ((M : ℝ) * ((M : ℝ) - 1) / 2) * E (f ^ 2) := by
      have h1 : (∑ m : Fin M, (m.1 : ℝ)) = (M : ℝ) * ((M : ℝ) - 1) / 2 := by
        simpa [Finset.sum_const, nsmul_eq_mul] using hcard
      rw [← Finset.sum_mul, h1]
    rw [hconst, Finset.mul_sum, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum, map_sum]
  rw [hsum_inf, sum_transpositions_le hM hf, hE.norm_sq_eq_sum_youngFourierCoeff hf]
  conv_lhs =>
    arg 1; arg 2
    rw [Finset.mul_sum, map_sum]
    rw [← Fin.sum_univ_eq_sum_range (fun d ↦
      E (f * ∑ B : {B : Fin d → Fin n // IsTopSet B},
        (tauB n M B.1 * youngFourierCoeff f B) • (chiB B.1 : MvPolynomial (Fin n) ℝ)))]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.mul_sum, map_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [mul_smul_comm, map_smul, smul_eq_mul, hE.mul_chiB_eq hf B (by omega),
    hE.chiB_sq_norm B.2 (by omega)]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM0.ne'
  rw [tauB, ← div_eq_mul_inv]
  field_simp
  ring

/-- **Lemma 5.5 (`Inf[f]`).** For `f ∈ harmonicSubspace n` (`n ≥ 1`) and any exchangeable
expectation `E`,
`Inf[f] = ∑_B (|B| (n + 1 - |B|) / n) \hat{f}(B)² c_B E[χ_{|B|}²]`. -/
theorem totalInfluence_eq {E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} (hE : IsExchangeable E)
    (hn : 0 < n) {f : MvPolynomial (Fin n) ℝ} (hf : f ∈ harmonicSubspace n) :
    totalInfluence E f =
      ∑ d : Fin (n / 2 + 1),
        ∑ B : {B : Fin d.1 → Fin n // IsTopSet B},
          ((d.1 : ℝ) * ((n : ℝ) + 1 - (d.1 : ℝ)) / (n : ℝ)) *
          (youngFourierCoeff f B) ^ 2 * (cB B.1 : ℝ) *
          E ((chiB (stdTop (show 2 * d.1 ≤ n by omega))) ^ 2) := by
  unfold totalInfluence
  rw [partialTotalInfluence_eq hE le_rfl hn hf]
  refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
  have hfilt : (Finset.univ.filter fun i : Fin d.1 ↦ (B.1 i : ℕ) < n) = Finset.univ := by
    ext i; simp
  rw [hfilt, Finset.card_univ, Fintype.card_fin]

/-! ## Lemma 5.6: Poincaré inequality -/

/-- **Lemma 5.6 (`lem:poincare`).** For `f ∈ harmonicSubspace n` of degree at most `d₀`
(`n ≥ 1`) and any exchangeable expectation `E`,
`Var[f] ≤ Inf[f] ≤ d₀ · Var[f]`. -/
theorem poincare_inequality {E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} (hE : IsExchangeable E)
    (hn : 0 < n) {d₀ : ℕ} {f : MvPolynomial (Fin n) ℝ} (hf : f ∈ harmonicSubspace n)
    (hdeg : f.totalDegree ≤ d₀) :
    E ((f - C (E f)) ^ 2) ≤ totalInfluence E f ∧
      totalInfluence E f ≤ (d₀ : ℝ) * E ((f - C (E f)) ^ 2) := by
  rw [hE.variance_eq_sum_youngFourierCoeff hf, totalInfluence_eq hE hn hf, Finset.mul_sum]
  have hdeg_zero : ∀ (d : Fin (n / 2 + 1)) (B : {B : Fin d.1 → Fin n // IsTopSet B}),
      d₀ < d.1 → (youngFourierCoeff f B) ^ 2 * (cB B.1 : ℝ) *
        E ((chiB (stdTop (show 2 * d.1 ≤ n by omega))) ^ 2) = 0 := by
    intro d B hd
    have h2d : 2 * d.1 ≤ n := by omega
    by_cases hE0 : E ((chiB B.1 : MvPolynomial (Fin n) ℝ) ^ 2) = 0
    · rw [hE.chiB_sq_norm B.2 h2d] at hE0
      have hcB0 : (cB B.1 : ℝ) ≠ 0 :=
        (Rat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_cB B.2))).ne'
      have hstd0 : E ((chiB (stdTop h2d)) ^ 2) = 0 :=
        (mul_eq_zero.mp hE0).resolve_left hcB0
      simp [hstd0]
    · have hcoeff := hE.youngFourierCoeff_eq hf B h2d hE0
      have hf_decomp : f = ∑ k ∈ Finset.range (d₀ + 1), homogeneousComponent k f := by
        conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent f]
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hkn ↦ ?_
        rw [Finset.mem_range] at hk hkn
        have hgt : f.totalDegree < k := by omega
        exact homogeneousComponent_eq_zero k f hgt
      have hmul0 : E (f * chiB B.1) = 0 := by
        rw [hf_decomp, Finset.sum_mul, map_sum]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk_le : k ≤ d₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hk_mem := homogeneousComponent_mem_harmonicHomogeneousSubspace hf k
        have hB_mem : (chiB B.1 : MvPolynomial (Fin n) ℝ) ∈ harmonicHomogeneousSubspace n d.1 :=
          mem_harmonicHomogeneousSubspace.mpr (isHarmonic_chiB B.2)
        exact hE.harmonic_orthogonal_of_ne_deg hk_mem hB_mem (by omega)
      rw [hmul0, zero_div] at hcoeff
      simp [hcoeff]
  constructor
  · refine Finset.sum_le_sum fun d _ ↦ ?_
    by_cases hd0 : d.1 = 0
    · simp only [hd0, ↓reduceIte, Nat.cast_zero, zero_mul, zero_div, Finset.sum_const_zero]
      exact le_rfl
    · simp only [hd0, ↓reduceIte, Finset.sum_mul]
      refine Finset.sum_le_sum fun B _ ↦ ?_
      have hterm_nn : 0 ≤ (youngFourierCoeff f B) ^ 2 * (cB B.1 : ℝ) *
          E ((chiB (stdTop (show 2 * d.1 ≤ n by omega))) ^ 2) := by
        have hcB : (0 : ℝ) ≤ cB B.1 := Rat.cast_nonneg.mpr (le_trans zero_le_one (one_le_cB B.2))
        have hEsq := hE.sq_nonneg (chiB (stdTop (show 2 * d.1 ≤ n by omega)))
        positivity
      have hfac_ge : (1 : ℝ) ≤ (d.1 : ℝ) * ((n : ℝ) + 1 - (d.1 : ℝ)) / (n : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr hn), one_mul]
        have h1 : (1 : ℝ) ≤ d.1 := by exact_mod_cast Nat.pos_of_ne_zero hd0
        have h2 : (d.1 : ℝ) ≤ n := by exact_mod_cast (by have := d.2; omega : d.1 ≤ n)
        nlinarith
      calc (youngFourierCoeff f B) ^ 2 * (cB B.1 : ℝ) *
              E ((chiB (stdTop (show 2 * d.1 ≤ n by omega))) ^ 2)
          = 1 * ((youngFourierCoeff f B) ^ 2 * (cB B.1 : ℝ) *
              E ((chiB (stdTop (show 2 * d.1 ≤ n by omega))) ^ 2)) := (one_mul _).symm
        _ ≤ ((d.1 : ℝ) * ((n : ℝ) + 1 - (d.1 : ℝ)) / (n : ℝ)) *
              ((youngFourierCoeff f B) ^ 2 * (cB B.1 : ℝ) *
                E ((chiB (stdTop (show 2 * d.1 ≤ n by omega))) ^ 2)) := by
            gcongr
        _ = _ := by ring
  · refine Finset.sum_le_sum fun d _ ↦ ?_
    by_cases hd0 : d.1 = 0
    · simp only [hd0, ↓reduceIte, Nat.cast_zero, zero_mul, zero_div, Finset.sum_const_zero,
        mul_zero, le_rfl]
    · simp only [hd0, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun B _ ↦ ?_
      by_cases hdd₀ : d₀ < d.1
      · have h0 := hdeg_zero d B hdd₀
        have h0' : ((d.1 : ℝ) * ((n : ℝ) + 1 - (d.1 : ℝ)) / (n : ℝ)) *
            (youngFourierCoeff f B) ^ 2 * (cB B.1 : ℝ) *
            E ((chiB (stdTop (show 2 * d.1 ≤ n by omega))) ^ 2) = 0 := by
          calc ((d.1 : ℝ) * ((n : ℝ) + 1 - (d.1 : ℝ)) / (n : ℝ)) *
                (youngFourierCoeff f B) ^ 2 * (cB B.1 : ℝ) *
                E ((chiB (stdTop (show 2 * d.1 ≤ n by omega))) ^ 2)
              = ((d.1 : ℝ) * ((n : ℝ) + 1 - (d.1 : ℝ)) / (n : ℝ)) *
                  ((youngFourierCoeff f B) ^ 2 * (cB B.1 : ℝ) *
                    E ((chiB (stdTop (show 2 * d.1 ≤ n by omega))) ^ 2)) := by ring
            _ = 0 := by rw [h0, mul_zero]
        have h0'' : (d₀ : ℝ) *
            ((youngFourierCoeff f B) ^ 2 * (cB B.1 : ℝ) *
              E ((chiB (stdTop (show 2 * d.1 ≤ n by omega))) ^ 2)) = 0 := by
          rw [h0, mul_zero]
        rw [h0', h0'']
      · have hdd₀' : d.1 ≤ d₀ := Nat.le_of_not_lt hdd₀
        have hterm_nn : 0 ≤ (youngFourierCoeff f B) ^ 2 * (cB B.1 : ℝ) *
            E ((chiB (stdTop (show 2 * d.1 ≤ n by omega))) ^ 2) := by
          have hcB : (0 : ℝ) ≤ cB B.1 := Rat.cast_nonneg.mpr (le_trans zero_le_one (one_le_cB B.2))
          have hEsq := hE.sq_nonneg (chiB (stdTop (show 2 * d.1 ≤ n by omega)))
          positivity
        have hfac_le : (d.1 : ℝ) * ((n : ℝ) + 1 - (d.1 : ℝ)) / (n : ℝ) ≤ (d₀ : ℝ) := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]
          have h1 : (1 : ℝ) ≤ d.1 := by exact_mod_cast Nat.pos_of_ne_zero hd0
          have h2 : (d.1 : ℝ) ≤ d₀ := by exact_mod_cast hdd₀'
          have hn_pos : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          nlinarith
        calc ((d.1 : ℝ) * ((n : ℝ) + 1 - (d.1 : ℝ)) / (n : ℝ)) *
                (youngFourierCoeff f B) ^ 2 * (cB B.1 : ℝ) *
                E ((chiB (stdTop (show 2 * d.1 ≤ n by omega))) ^ 2)
            = ((d.1 : ℝ) * ((n : ℝ) + 1 - (d.1 : ℝ)) / (n : ℝ)) *
                ((youngFourierCoeff f B) ^ 2 * (cB B.1 : ℝ) *
                  E ((chiB (stdTop (show 2 * d.1 ≤ n by omega))) ^ 2)) := by ring
          _ ≤ (d₀ : ℝ) * ((youngFourierCoeff f B) ^ 2 * (cB B.1 : ℝ) *
                E ((chiB (stdTop (show 2 * d.1 ≤ n by omega))) ^ 2)) := by
              gcongr
          _ = _ := by ring

end Papers.arxiv_1406_0142
