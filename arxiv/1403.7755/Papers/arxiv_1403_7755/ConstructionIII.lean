module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqi Wang, Shixin Zhu, "On the Construction
   of Optimal Asymmetric Quantum Codes", arXiv:1403.7755 (v1), https://arxiv.org/abs/1403.7755.
   Original paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.SplittingField.Construction
public import Papers.arxiv_1403_7755.AsymmetricQuantumCSS
public import Papers.arxiv_1403_7755.ConstacyclicHermitian

import Mathlib.Data.Nat.ModEq
import Mathlib.FieldTheory.Separable

/-!
# Construction III: Optimal Asymmetric Quantum Codes of Length `(q ^ 2 + 1) / 5`

This module formalizes Section 4.3 (`main.tex:310-373`) of Liqi Wang and Shixin Zhu, *On the
Construction of Optimal Asymmetric Quantum Codes* (`arXiv:1403.7755v1`), constructing the fifth
and sixth families of optimal asymmetric quantum codes over `𝔽_{q^2}` of length
`n = (q ^ 2 + 1) / 5` from `ω^{q - 1}`-constacyclic codes:

1. **Cyclotomic cosets modulo `(q + 1) * n` (`Lemma 4.12`, `main.tex:314-318`)**:
   for `Odd q` with `5 ∣ q ^ 2 + 1` (`5 ≤ q`), `n = (q ^ 2 + 1) / 5`, and `k = (q ^ 2 + 1) / 2`,
   `cyclotomicCoset q ((q + 1) * n) k = {k}`,
   `cyclotomicCoset q ((q + 1) * n) (k + n * (q + 1) / 2) = {k + n * (q + 1) / 2}`, and for
   `1 ≤ j ≤ n / 2 - 1`, the `q ^ 2`-cyclotomic coset of `k - (q + 1) * j` modulo `(q + 1) * n`
   is `{k - (q + 1) * j, k + (q + 1) * j}` (`lemma_4_12_singleton_k`, `lemma_4_12_singleton_mid`,
   `lemma_4_12_pair`, `lemma_4_12_pair_of_le`), together with the defining-set characterization
   `definingSetIII` and its cardinality, `Ω`-containment, and cyclotomic-coset closure.
2. **Extension-field root-of-unity realization
   (`exists_extension_primitiveRoot_for_constacyclic`)**:
   for any finite field `F` of cardinality `q ^ 2` (`Odd q`, `5 ∣ q ^ 2 + 1`), there exist
   `η : Fˣ` with `(η : F) ^ (q + 1) = 1` and a primitive `(q + 1) * n`-th root of unity `δ` in
   `Polynomial.SplittingField (X ^ (q ^ 4) - X : F[X])` with `δ ^ n = algebraMap F _ (η : F)`.
3. **Hermitian dual containment (`Lemma 4.13`, `main.tex:320`, and dual containment for
   `Theorem 4.15`, `main.tex:330`)**:
   `disjoint_negQImage_definingSetIII`, `lemma_4_13`, and `lemma_4_15_dual`.
4. **Main constructions (`Theorems 4.14–4.15`, `main.tex:322, 330`, and Remark, `main.tex:332`)**:
   for `q = 20 * m + 3` or `20 * m + 7` (`1 ≤ m`, `0 ≤ t ≤ s ≤ (q + 1) / 4`) and for
   `q = 20 * m - 3` or `20 * m - 7` (`1 ≤ m`, `0 ≤ t ≤ s ≤ (q - 1) / 4`), existence of optimal
   `[[n, n - 2 * (s + t + 1), (2 * s + 2) / (2 * t + 2)]]_{q^2}` asymmetric quantum codes
   attaining the asymmetric quantum Singleton bound (`theorem_4_14`, `theorem_4_15`).
5. **Explicit examples (`Examples 4.16–4.17`, `main.tex:334-372`, Tables 5 & 6)**:
   - `example_4_16_table5` (`q = 23`, `n = 106`, `q ^ 2 = 529`): explicit defining sets `{265}`
     and `{121, 145, 169, 193, 217, 241, 265, 289, 313, 337, 361, 385, 409}`, classical MDS
     codes `[106, 105, 2]_{529}` and `[106, 93, 14]_{529}`, optimal `[[106, 92, 14 / 2]]_{529}`
     code, and all 28 parameter triples in Table 5.
   - `example_4_17_table6` (`q = 17`, `n = 58`, `q ^ 2 = 289`): explicit defining sets `{145}`
     and `{73, 91, 109, 127, 145, 163, 181, 199, 217}`, classical MDS codes `[58, 57, 2]_{289}`
     and `[58, 49, 10]_{289}`, optimal `[[58, 48, 10 / 2]]_{289}` code, and all 15 parameter
     triples in Table 6.

## Main declarations

* `Papers.«arxiv-1403.7755».definingSetIII`,
  `Papers.«arxiv-1403.7755».lemma_4_12_singleton_k`,
  `Papers.«arxiv-1403.7755».lemma_4_12_singleton_mid`,
  `Papers.«arxiv-1403.7755».lemma_4_12_pair_of_le`,
  `Papers.«arxiv-1403.7755».lemma_4_12_pair`,
  `Papers.«arxiv-1403.7755».definingSetIII_eq_image`,
  `Papers.«arxiv-1403.7755».card_definingSetIII`,
  `Papers.«arxiv-1403.7755».definingSetIII_subset_omegaFinset`,
  `Papers.«arxiv-1403.7755».cyclotomicCoset_subset_definingSetIII`: Lemma 4.12 and defining-set API.
* `Papers.«arxiv-1403.7755».exists_extension_primitiveRoot_for_constacyclic`: splitting-field
  primitive `(q + 1) * n`-th root of unity realization.
* `Papers.«arxiv-1403.7755».disjoint_negQImage_definingSetIII`,
  `Papers.«arxiv-1403.7755».lemma_4_13`,
  `Papers.«arxiv-1403.7755».lemma_4_15_dual`: Lemma 4.13 and Hermitian dual containment.
* `Papers.«arxiv-1403.7755».theorem_4_14`,
  `Papers.«arxiv-1403.7755».theorem_4_15`: Theorems 4.14 and 4.15 (and Remark).
* `Papers.«arxiv-1403.7755».table5Parameters`,
  `Papers.«arxiv-1403.7755».example_4_16_table5`,
  `Papers.«arxiv-1403.7755».table6Parameters`,
  `Papers.«arxiv-1403.7755».example_4_17_table6`: Examples 4.16 and 4.17 (Tables 5 and 6).

## Source correspondence

* `main.tex` (`arXiv:1403.7755v1`), Section 4.3 (`main.tex:310-373`).
-/

public section

namespace Papers.arxiv_1403_7755

open Polynomial TauCeti

/-! ### 1. Arithmetic of `n = (q ^ 2 + 1) / 5`, `k = (q ^ 2 + 1) / 2`, and Lemma 4.12 -/

section CyclotomicCosetsIII

private lemma ten_dvd_sq_add_one {q : ℕ} (hq_odd : Odd q) (h5 : 5 ∣ q ^ 2 + 1) :
    10 ∣ q ^ 2 + 1 := by
  obtain ⟨a, rfl⟩ := hq_odd
  have h2 : 2 ∣ (2 * a + 1) ^ 2 + 1 := ⟨2 * a ^ 2 + 2 * a + 1, by ring⟩
  exact (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 5) h2 h5)

private lemma mul_n_eq_and_mul_k_eq {q : ℕ} (hq_odd : Odd q) (h5 : 5 ∣ q ^ 2 + 1) :
    5 * ((q ^ 2 + 1) / 5) = q ^ 2 + 1 ∧ 2 * ((q ^ 2 + 1) / 2) = q ^ 2 + 1 := by
  have h10 := ten_dvd_sq_add_one hq_odd h5
  exact ⟨Nat.mul_div_cancel' h5, Nat.mul_div_cancel' (dvd_trans ⟨5, rfl⟩ h10)⟩

private lemma k_eq_one_add_mul {q : ℕ} (hq_odd : Odd q) :
    (q ^ 2 + 1) / 2 = 1 + (q + 1) * ((q - 1) / 2) := by
  obtain ⟨a, rfl⟩ := hq_odd
  have hhalf : (2 * a + 1 - 1) / 2 = a := by omega
  have hsq : (2 * a + 1) ^ 2 + 1 = 2 * (2 * a ^ 2 + 2 * a + 1) := by ring
  rw [hhalf, hsq, Nat.mul_div_right _ (by decide : 0 < 2)]
  ring

private lemma even_n_of_odd_q {q : ℕ} (hq_odd : Odd q) (h5 : 5 ∣ q ^ 2 + 1) :
    2 ∣ (q ^ 2 + 1) / 5 := by
  obtain ⟨h5n, h2k⟩ := mul_n_eq_and_mul_k_eq hq_odd h5
  have h2 : 2 ∣ 5 * ((q ^ 2 + 1) / 5) := ⟨(q ^ 2 + 1) / 2, by omega⟩
  exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 5) h2)

private lemma n_pos_of_odd_q {q : ℕ} (hq_odd : Odd q) (h5 : 5 ∣ q ^ 2 + 1) :
    0 < (q ^ 2 + 1) / 5 := by
  obtain ⟨h5n, _⟩ := mul_n_eq_and_mul_k_eq hq_odd h5
  omega

private lemma coprime_q_n {q : ℕ} (hq_odd : Odd q) (h5 : 5 ∣ q ^ 2 + 1) :
    Nat.Coprime q ((q ^ 2 + 1) / 5) := by
  obtain ⟨h5n, _⟩ := mul_n_eq_and_mul_k_eq hq_odd h5
  refine Nat.coprime_of_dvd' fun p _ hpq hpn ↦ ?_
  have hpq2 : p ∣ q ^ 2 := dvd_pow hpq (by decide : 2 ≠ 0)
  have hp5n : p ∣ q ^ 2 + 1 := h5n ▸ dvd_mul_of_dvd_right hpn 5
  exact (Nat.dvd_add_right hpq2).mp hp5n

private lemma k_mem_omegaFinsetIII {q : ℕ} (hq_odd : Odd q) (h5 : 5 ∣ q ^ 2 + 1) :
    (q ^ 2 + 1) / 2 ∈ omegaFinset (q + 1) ((q ^ 2 + 1) / 5) := by
  obtain ⟨h5n, _⟩ := mul_n_eq_and_mul_k_eq hq_odd h5
  rw [mem_omegaFinset]
  refine ⟨(q - 1) / 2, ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := hq_odd
    have hhalf : (2 * a + 1 - 1) / 2 = a := by omega
    nlinarith [sq_nonneg a]
  · rw [mul_comm, ← k_eq_one_add_mul hq_odd]

private lemma mod_eq_of_int_dvd {a b m : ℕ} (hb : b < m)
    (hdvd : (m : ℤ) ∣ (a : ℤ) - (b : ℤ)) : a % m = b := by
  have hmodZ : (a : ℤ) % (m : ℤ) = (b : ℤ) % (m : ℤ) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
  have hnat : a % m = b % m := by exact_mod_cast hmodZ
  rwa [Nat.mod_eq_of_lt hb] at hnat

private lemma shift_mul_sq_congr {q : ℕ} (hq_odd : Odd q) (h5 : 5 ∣ q ^ 2 + 1) (d : ℤ) :
    let n : ℕ := (q ^ 2 + 1) / 5
    let k : ℕ := (q ^ 2 + 1) / 2
    (((q + 1) * n : ℕ) : ℤ) ∣
      (((k : ℤ) + ((q : ℤ) + 1) * d) * (q : ℤ) ^ 2 - ((k : ℤ) - ((q : ℤ) + 1) * d)) := by
  intro n k
  obtain ⟨h5n, h2k⟩ := mul_n_eq_and_mul_k_eq hq_odd h5
  have h5nZ : 5 * (n : ℤ) = (q : ℤ) ^ 2 + 1 := by exact_mod_cast h5n
  have h2kZ : 2 * (k : ℤ) = (q : ℤ) ^ 2 + 1 := by exact_mod_cast h2k
  obtain ⟨a, rfl⟩ := hq_odd
  push_cast at h5nZ h2kZ
  have h2kZ' : 2 * (k : ℤ) = 5 * (n : ℤ) := by omega
  refine ⟨5 * (a : ℤ) + 5 * d, ?_⟩
  push_cast
  linear_combination 2 * (a : ℤ) * ((a : ℤ) + 1) * h2kZ' - 2 * ((a : ℤ) + 1) * d * h5nZ

private lemma cyclotomicCoset_eq_pair_of_swap {q m x y : ℕ} (hm : 2 ≤ m)
    (hx : x < m) (hy : y < m) (hxy : x ≠ y)
    (hstep1 : (x * q ^ 2) % m = y) (hstep2 : (y * q ^ 2) % m = x) :
    cyclotomicCoset q m x = {x, y} := by
  have hpow : ∀ t : ℕ, (x * (q ^ 2) ^ t) % m = if Even t then x else y := by
    intro t
    induction t with
    | zero => simp [Nat.mod_eq_of_lt hx]
    | succ t ih =>
      rw [pow_succ, ← mul_assoc, ← Nat.mod_mul_mod, ih]
      by_cases hev : Even t
      · have hodd : ¬ Even (t + 1) := by simpa [Nat.even_add_one] using hev
        simp [hev, hodd, hstep1]
      · have hev' : Even (t + 1) := by simpa [Nat.even_add_one] using hev
        simp [hev, hev', hstep2]
  ext z
  simp only [mem_cyclotomicCoset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨t, -, rfl⟩
    rw [hpow t]
    split_ifs <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, by omega, by simp [Nat.mod_eq_of_lt hx]⟩
    · refine ⟨1, by omega, ?_⟩
      simpa using hstep1

/-- **Lemma 4.12 (1), first part (`main.tex:316`)**: for `Odd q` with `5 ∣ q ^ 2 + 1`,
`n = (q ^ 2 + 1) / 5`, and `k = (q ^ 2 + 1) / 2`, the `q ^ 2`-cyclotomic coset of `k` modulo
`(q + 1) * n` is `{k}`. -/
theorem lemma_4_12_singleton_k {q : ℕ} (hq_odd : Odd q) (h5 : 5 ∣ q ^ 2 + 1) :
    let n := (q ^ 2 + 1) / 5
    let k := (q ^ 2 + 1) / 2
    cyclotomicCoset q ((q + 1) * n) k = {k} := by
  intro n k
  have hq1 : 1 ≤ q := hq_odd.pos
  have hk_om := k_mem_omegaFinsetIII hq_odd h5
  have hk_lt : k < (q + 1) * n := lt_mul_of_mem_omegaFinset (by omega) hk_om
  have hdvd := shift_mul_sq_congr hq_odd h5 0
  dsimp only at hdvd
  simp only [mul_zero, add_zero, sub_zero] at hdvd
  have hfix : (k * q ^ 2) % ((q + 1) * n) = k := by
    refine mod_eq_of_int_dvd hk_lt ?_
    simpa only [Nat.cast_mul, Nat.cast_pow] using hdvd
  exact cyclotomicCoset_eq_singleton_of_fixed hk_lt hfix

/-- **Lemma 4.12 (1), second part (`main.tex:316`)**: for `Odd q` with `5 ∣ q ^ 2 + 1` and `5 ≤ q`,
`n = (q ^ 2 + 1) / 5`, and `k = (q ^ 2 + 1) / 2`, the `q ^ 2`-cyclotomic coset of
`k + n * (q + 1) / 2` modulo `(q + 1) * n` is `{k + n * (q + 1) / 2}`. -/
theorem lemma_4_12_singleton_mid {q : ℕ} (hq_odd : Odd q) (h5 : 5 ∣ q ^ 2 + 1) (hq5 : 5 ≤ q) :
    let n := (q ^ 2 + 1) / 5
    let k := (q ^ 2 + 1) / 2
    cyclotomicCoset q ((q + 1) * n) (k + n * (q + 1) / 2) = {k + n * (q + 1) / 2} := by
  intro n k
  obtain ⟨h5n, _⟩ := mul_n_eq_and_mul_k_eq hq_odd h5
  obtain ⟨h, hh⟩ := even_n_of_odd_q hq_odd h5
  have hn_eq : n = 2 * h := hh
  have hk_eq : k = 1 + (q + 1) * ((q - 1) / 2) := k_eq_one_add_mul hq_odd
  have hmid_eq : n * (q + 1) / 2 = (q + 1) * h := by
    have : n * (q + 1) = 2 * ((q + 1) * h) := by
      calc n * (q + 1) = (2 * h) * (q + 1) := by rw [hn_eq]
        _ = 2 * ((q + 1) * h) := by ring
    omega
  have hlt_mid : k + n * (q + 1) / 2 < (q + 1) * n := by
    rw [hmid_eq, hk_eq]
    have h5n' : 5 * n = q ^ 2 + 1 := h5n
    have hq_sq : 5 * (q - 1) < q ^ 2 + 1 := by
      zify [show 1 ≤ q by omega]
      nlinarith [sq_nonneg ((q : ℤ) - 3)]
    have hhalf_le : 2 * ((q - 1) / 2) ≤ q - 1 := Nat.mul_div_le (q - 1) 2
    have hhalf : (q - 1) / 2 + h < n := by omega
    calc 1 + (q + 1) * ((q - 1) / 2) + (q + 1) * h
        = 1 + (q + 1) * ((q - 1) / 2 + h) := by ring
      _ < (q + 1) + (q + 1) * ((q - 1) / 2 + h) := by omega
      _ = (q + 1) * ((q - 1) / 2 + h + 1) := by ring
      _ ≤ (q + 1) * n := Nat.mul_le_mul_left (q + 1) hhalf
  have hdvd1 := shift_mul_sq_congr hq_odd h5 (h : ℤ)
  dsimp only at hdvd1
  have hfix : ((k + n * (q + 1) / 2) * q ^ 2) % ((q + 1) * n) = k + n * (q + 1) / 2 := by
    refine mod_eq_of_int_dvd hlt_mid ?_
    obtain ⟨u, hu⟩ := hdvd1
    refine ⟨u - 1, ?_⟩
    have hmidZ : ((k + n * (q + 1) / 2 : ℕ) : ℤ) = (k : ℤ) + ((q : ℤ) + 1) * (h : ℤ) := by
      rw [Nat.cast_add, hmid_eq, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hnZ : (n : ℤ) = 2 * (h : ℤ) := by exact_mod_cast hn_eq
    rw [Nat.cast_mul, Nat.cast_pow, hmidZ]
    dsimp only [n, k] at hu ⊢
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hu ⊢
    linear_combination hu + ((q : ℤ) + 1) * hnZ
  exact cyclotomicCoset_eq_singleton_of_fixed hlt_mid hfix

/-- **Lemma 4.12 (2) (`main.tex:317`)** for `1 ≤ j ≤ (q - 1) / 2` (so `k - (q + 1) * j ≥ 1`):
`cyclotomicCoset q ((q + 1) * n) (k - (q + 1) * j) = {k - (q + 1) * j, k + (q + 1) * j}`. -/
theorem lemma_4_12_pair_of_le {q j : ℕ} (hq_odd : Odd q) (h5 : 5 ∣ q ^ 2 + 1) (hq5 : 5 ≤ q)
    (hj1 : 1 ≤ j) (hj2 : j ≤ (q - 1) / 2) :
    let n := (q ^ 2 + 1) / 5
    let k := (q ^ 2 + 1) / 2
    cyclotomicCoset q ((q + 1) * n) (k - (q + 1) * j) = {k - (q + 1) * j, k + (q + 1) * j} := by
  intro n k
  obtain ⟨h5n, _⟩ := mul_n_eq_and_mul_k_eq hq_odd h5
  have h5n' : 5 * n = q ^ 2 + 1 := h5n
  have hk_eq : k = 1 + (q + 1) * ((q - 1) / 2) := k_eq_one_add_mul hq_odd
  have hsub_le : (q + 1) * j ≤ k := by
    rw [hk_eq]
    have hmul : (q + 1) * j ≤ (q + 1) * ((q - 1) / 2) := Nat.mul_le_mul_left (q + 1) hj2
    omega
  have hlt1 : k - (q + 1) * j < (q + 1) * n := by
    have hk_lt : k < (q + 1) * n :=
      lt_mul_of_mem_omegaFinset (by omega) (k_mem_omegaFinsetIII hq_odd h5)
    omega
  have hlt2 : k + (q + 1) * j < (q + 1) * n := by
    rw [hk_eq]
    have hq_sq : 5 * (q - 1) < q ^ 2 + 1 := by
      zify [show 1 ≤ q by omega]
      nlinarith [sq_nonneg ((q : ℤ) - 3)]
    have hhalf_le : 2 * ((q - 1) / 2) ≤ q - 1 := Nat.mul_div_le (q - 1) 2
    have hsum_lt : (q - 1) / 2 + j < n := by omega
    calc 1 + (q + 1) * ((q - 1) / 2) + (q + 1) * j
        = 1 + (q + 1) * ((q - 1) / 2 + j) := by ring
      _ < (q + 1) + (q + 1) * ((q - 1) / 2 + j) := by omega
      _ = (q + 1) * ((q - 1) / 2 + j + 1) := by ring
      _ ≤ (q + 1) * n := Nat.mul_le_mul_left (q + 1) hsum_lt
  have hpos_step : 0 < (q + 1) * j := Nat.mul_pos (by omega) hj1
  have hne : k - (q + 1) * j ≠ k + (q + 1) * j := by omega
  have hdvd_neg := shift_mul_sq_congr hq_odd h5 (-(j : ℤ))
  have hdvd_pos := shift_mul_sq_congr hq_odd h5 (j : ℤ)
  dsimp only at hdvd_neg hdvd_pos
  have hcast_sub : ((k - (q + 1) * j : ℕ) : ℤ) = (k : ℤ) - ((q : ℤ) + 1) * (j : ℤ) := by
    rw [Nat.cast_sub hsub_le, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hstep1 : ((k - (q + 1) * j) * q ^ 2) % ((q + 1) * n) = k + (q + 1) * j := by
    refine mod_eq_of_int_dvd hlt2 ?_
    obtain ⟨u, hu⟩ := hdvd_neg
    refine ⟨u, ?_⟩
    rw [Nat.cast_mul, Nat.cast_pow, hcast_sub]
    dsimp only [n, k] at hu ⊢
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hu ⊢
    linear_combination hu
  have hstep2 : ((k + (q + 1) * j) * q ^ 2) % ((q + 1) * n) = k - (q + 1) * j := by
    refine mod_eq_of_int_dvd hlt1 ?_
    obtain ⟨u, hu⟩ := hdvd_pos
    refine ⟨u, ?_⟩
    rw [Nat.cast_mul, Nat.cast_pow, hcast_sub]
    dsimp only [n, k] at hu ⊢
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hu ⊢
    linear_combination hu
  exact cyclotomicCoset_eq_pair_of_swap (by omega) hlt1 hlt2 hne hstep1 hstep2

/-- **Lemma 4.12 (2) (`main.tex:317`)** across the full range `1 ≤ j ≤ n / 2 - 1` (with
`k - (q + 1) * j` reduced modulo `(q + 1) * n` into `{0, ..., (q + 1) * n - 1}`). -/
theorem lemma_4_12_pair {q j : ℕ} (hq_odd : Odd q) (h5 : 5 ∣ q ^ 2 + 1) (hq5 : 5 ≤ q)
    (hj1 : 1 ≤ j) (hj2 : j ≤ ((q ^ 2 + 1) / 5) / 2 - 1) :
    let n : ℕ := (q ^ 2 + 1) / 5
    let k : ℕ := (q ^ 2 + 1) / 2
    let a : ℕ := (((k : ℤ) - ((q + 1) * j : ℤ)) % (((q + 1) * n : ℕ) : ℤ)).toNat
    cyclotomicCoset q ((q + 1) * n) a = {a, k + (q + 1) * j} := by
  intro n k a
  obtain ⟨h5n, _⟩ := mul_n_eq_and_mul_k_eq hq_odd h5
  have h5n' : 5 * n = q ^ 2 + 1 := h5n
  have hn_pos : 0 < n := n_pos_of_odd_q hq_odd h5
  have hk_eq : k = 1 + (q + 1) * ((q - 1) / 2) := k_eq_one_add_mul hq_odd
  obtain ⟨h, hh⟩ := even_n_of_odd_q hq_odd h5
  have hn_eq : n = 2 * h := hh
  have hm_pos : (0 : ℤ) < (((q + 1) * n : ℕ) : ℤ) := by positivity
  have ha_nonneg : 0 ≤ ((k : ℤ) - ((q + 1) * j : ℤ)) % (((q + 1) * n : ℕ) : ℤ) :=
    Int.emod_nonneg _ hm_pos.ne'
  have ha_cast : (a : ℤ) = ((k : ℤ) - ((q + 1) * j : ℤ)) % (((q + 1) * n : ℕ) : ℤ) :=
    Int.toNat_of_nonneg ha_nonneg
  have hlt1 : a < (q + 1) * n := by
    zify
    rw [ha_cast]
    exact Int.emod_lt_of_pos _ hm_pos
  have hlt2 : k + (q + 1) * j < (q + 1) * n := by
    rw [hk_eq]
    have hq_sq : 5 * (q - 1) < q ^ 2 + 1 := by
      zify [show 1 ≤ q by omega]
      nlinarith [sq_nonneg ((q : ℤ) - 3)]
    have hq_lt_n : q - 1 < n := by omega
    have hhalf_q : (q - 1) / 2 ≤ h - 1 := by omega
    have hj_h : j ≤ h - 1 := by omega
    have hsum_lt : (q - 1) / 2 + j < n := by omega
    calc 1 + (q + 1) * ((q - 1) / 2) + (q + 1) * j
        = 1 + (q + 1) * ((q - 1) / 2 + j) := by ring
      _ < (q + 1) + (q + 1) * ((q - 1) / 2 + j) := by omega
      _ = (q + 1) * ((q - 1) / 2 + j + 1) := by ring
      _ ≤ (q + 1) * n := Nat.mul_le_mul_left (q + 1) hsum_lt
  have hne : a ≠ k + (q + 1) * j := by
    intro heq
    have heqZ : ((k : ℤ) - ((q + 1) * j : ℤ)) % (((q + 1) * n : ℕ) : ℤ) =
        ((k + (q + 1) * j : ℕ) : ℤ) % (((q + 1) * n : ℕ) : ℤ) := by
      rw [← ha_cast, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt2), heq]
    have hdvd : (((q + 1) * n : ℕ) : ℤ) ∣
        ((k : ℤ) - ((q + 1) * j : ℤ)) - ((k + (q + 1) * j : ℕ) : ℤ) :=
      Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp heqZ)
    obtain ⟨u, hu⟩ := hdvd
    have hdiff : ((k : ℤ) - ((q + 1) * j : ℤ)) - ((k + (q + 1) * j : ℕ) : ℤ) =
        -((q : ℤ) + 1) * (2 * (j : ℤ)) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      ring
    rw [hdiff] at hu
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hu
    have h2j : (n : ℤ) * (-u) = 2 * (j : ℤ) := by nlinarith
    have hj_pos : (0 : ℤ) < 2 * (j : ℤ) := by positivity
    have hj_lt_n : 2 * (j : ℤ) < (n : ℤ) := by
      have : j ≤ h - 1 := by omega
      have : 1 ≤ h := by omega
      omega
    have hu_pos : 0 < -u := by nlinarith
    nlinarith
  have hdvd_neg := shift_mul_sq_congr hq_odd h5 (-(j : ℤ))
  have hdvd_pos := shift_mul_sq_congr hq_odd h5 (j : ℤ)
  dsimp only at hdvd_neg hdvd_pos
  have hsub_mod : (((q + 1) * n : ℕ) : ℤ) ∣
      (a : ℤ) - ((k : ℤ) - ((q + 1) * j : ℤ)) := by
    have hmod_eq : (a : ℤ) % (((q + 1) * n : ℕ) : ℤ) =
        ((k : ℤ) - ((q + 1) * j : ℤ)) % (((q + 1) * n : ℕ) : ℤ) := by
      rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt1), ha_cast]
    exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod_eq)
  have hstep1 : (a * q ^ 2) % ((q + 1) * n) = k + (q + 1) * j := by
    refine mod_eq_of_int_dvd hlt2 ?_
    obtain ⟨v, hv⟩ := hsub_mod
    obtain ⟨u, hu⟩ := hdvd_neg
    refine ⟨u + v * (q : ℤ) ^ 2, ?_⟩
    dsimp only [n, k] at hu hv ⊢
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one] at hu hv ⊢
    linear_combination hu + hv * (q : ℤ) ^ 2
  have hstep2 : ((k + (q + 1) * j) * q ^ 2) % ((q + 1) * n) = a := by
    refine mod_eq_of_int_dvd hlt1 ?_
    obtain ⟨v, hv⟩ := hsub_mod
    obtain ⟨u, hu⟩ := hdvd_pos
    refine ⟨u - v, ?_⟩
    dsimp only [n, k] at hu hv ⊢
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one] at hu hv ⊢
    linear_combination hu - hv
  exact cyclotomicCoset_eq_pair_of_swap (by omega) hlt1 hlt2 hne hstep1 hstep2

/-- The defining set `Z = ⋃_{j = 0}^{δ} C_{k - (q + 1) j}` modulo `(q + 1) * n` for Construction III
(`main.tex:320, 324`), where `n = (q ^ 2 + 1) / 5` and `k = (q ^ 2 + 1) / 2`. -/
def definingSetIII (q δ : ℕ) : Finset ℕ :=
  let n := (q ^ 2 + 1) / 5
  let k := (q ^ 2 + 1) / 2
  (Finset.range (δ + 1)).biUnion (fun j ↦ cyclotomicCoset q ((q + 1) * n) (k - (q + 1) * j))

/-- Definitional characterization of `definingSetIII`. -/
theorem definingSetIII_def (q δ : ℕ) :
    definingSetIII q δ =
      let n := (q ^ 2 + 1) / 5
      let k := (q ^ 2 + 1) / 2
      (Finset.range (δ + 1)).biUnion
        (fun j ↦ cyclotomicCoset q ((q + 1) * n) (k - (q + 1) * j)) := by
  rfl

/-- Explicit arithmetic-progression formula for `definingSetIII q δ` (`main.tex:324`):
`definingSetIII q δ = { (k - (q + 1) * δ) + (q + 1) * u | 0 ≤ u ≤ 2 * δ }`. -/
theorem definingSetIII_eq_image {q δ : ℕ} (hq_odd : Odd q) (h5 : 5 ∣ q ^ 2 + 1) (hq5 : 5 ≤ q)
    (hδ : δ ≤ (q - 1) / 2) :
    let k := (q ^ 2 + 1) / 2
    definingSetIII q δ =
      (Finset.range (2 * δ + 1)).image (fun u ↦ (k - (q + 1) * δ) + (q + 1) * u) := by
  intro k
  have hk_eq : k = 1 + (q + 1) * ((q - 1) / 2) := k_eq_one_add_mul hq_odd
  have hsub_δ : (q + 1) * δ ≤ k := by
    rw [hk_eq]
    have : (q + 1) * δ ≤ (q + 1) * ((q - 1) / 2) := Nat.mul_le_mul_left (q + 1) hδ
    omega
  ext z
  simp only [definingSetIII, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, hz⟩
    have hj_le : j ≤ δ := Nat.lt_succ_iff.mp hj
    have hsub_j : (q + 1) * j ≤ k := le_trans (Nat.mul_le_mul_left (q + 1) hj_le) hsub_δ
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · rw [mul_zero, Nat.sub_zero, lemma_4_12_singleton_k hq_odd h5, Finset.mem_singleton] at hz
      refine ⟨δ, by omega, ?_⟩
      omega
    · rw [lemma_4_12_pair_of_le hq_odd h5 hq5 hj_pos (le_trans hj_le hδ),
        Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · refine ⟨δ - j, by omega, ?_⟩
        have hmul : (q + 1) * (δ - j) + (q + 1) * j = (q + 1) * δ := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hj_le]
        omega
      · refine ⟨δ + j, by omega, ?_⟩
        have hmul : (q + 1) * (δ + j) = (q + 1) * δ + (q + 1) * j := Nat.mul_add _ _ _
        omega
  · rintro ⟨u, hu, rfl⟩
    by_cases hud : u ≤ δ
    · let j := δ - u
      refine ⟨j, by omega, ?_⟩
      have heq_val : (k - (q + 1) * δ) + (q + 1) * u = k - (q + 1) * j := by
        have hmul : (q + 1) * u + (q + 1) * j = (q + 1) * δ := by
          dsimp only [j]
          rw [← Nat.mul_add, Nat.add_sub_of_le hud]
        omega
      rw [heq_val]
      rcases Nat.eq_zero_or_pos j with hj0 | hj_pos
      · rw [hj0, mul_zero, Nat.sub_zero, lemma_4_12_singleton_k hq_odd h5, Finset.mem_singleton]
      · rw [lemma_4_12_pair_of_le hq_odd h5 hq5 hj_pos (by omega)]
        dsimp only [k]
        simp
    · let j := u - δ
      refine ⟨j, by omega, ?_⟩
      have hj_pos : 1 ≤ j := by omega
      have heq_val : (k - (q + 1) * δ) + (q + 1) * u = k + (q + 1) * j := by
        have hmul : (q + 1) * u = (q + 1) * δ + (q + 1) * j := by
          dsimp only [j]
          rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
        omega
      rw [heq_val, lemma_4_12_pair_of_le hq_odd h5 hq5 hj_pos (by omega)]
      dsimp only [k]
      simp

/-- Cardinality of `definingSetIII q δ` is `2 * δ + 1` (`main.tex:324`). -/
theorem card_definingSetIII {q δ : ℕ} (hq_odd : Odd q) (h5 : 5 ∣ q ^ 2 + 1) (hq5 : 5 ≤ q)
    (hδ : δ ≤ (q - 1) / 2) :
    (definingSetIII q δ).card = 2 * δ + 1 := by
  rw [definingSetIII_eq_image hq_odd h5 hq5 hδ, Finset.card_image_of_injective]
  · exact Finset.card_range (2 * δ + 1)
  · intro u₁ u₂ h
    dsimp only at h
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q + 1) (Nat.add_left_cancel h)

/-- Every element of `definingSetIII q δ` lies in `omegaFinset (q + 1) ((q ^ 2 + 1) / 5)`. -/
theorem definingSetIII_subset_omegaFinset {q δ : ℕ} (hq_odd : Odd q) (h5 : 5 ∣ q ^ 2 + 1)
    (hq5 : 5 ≤ q) (hδ : δ ≤ (q - 1) / 2) :
    definingSetIII q δ ⊆ omegaFinset (q + 1) ((q ^ 2 + 1) / 5) := by
  obtain ⟨h5n, _⟩ := mul_n_eq_and_mul_k_eq hq_odd h5
  rw [definingSetIII_eq_image hq_odd h5 hq5 hδ]
  intro z hz
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
  rw [Finset.mem_range] at hu
  rw [mem_omegaFinset]
  have hhalf_le : 2 * ((q - 1) / 2) ≤ q - 1 := Nat.mul_div_le (q - 1) 2
  refine ⟨(q - 1) / 2 - δ + u, ?_, ?_⟩
  · have hq_sq : 5 * (q - 1) < q ^ 2 + 1 := by
      zify [show 1 ≤ q by omega]
      nlinarith [sq_nonneg ((q : ℤ) - 3)]
    have hq_lt_n : q - 1 < (q ^ 2 + 1) / 5 := by omega
    omega
  · rw [k_eq_one_add_mul hq_odd, Nat.mul_comm ((q - 1) / 2 - δ + u)]
    have hmul1 : (q + 1) * δ ≤ (q + 1) * ((q - 1) / 2) := Nat.mul_le_mul_left (q + 1) hδ
    have hmul2 : (q + 1) * ((q - 1) / 2 - δ) + (q + 1) * δ = (q + 1) * ((q - 1) / 2) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hδ]
    have hmul3 : (q + 1) * ((q - 1) / 2 - δ + u) =
        (q + 1) * ((q - 1) / 2 - δ) + (q + 1) * u := Nat.mul_add _ _ _
    have hsub_le : (q + 1) * δ ≤ 1 + (q + 1) * ((q - 1) / 2) := by omega
    omega

/-- `definingSetIII q δ` is closed under `q ^ 2`-cyclotomic cosets modulo `(q + 1) * n`. -/
theorem cyclotomicCoset_subset_definingSetIII {q δ : ℕ} (hq_odd : Odd q) (h5 : 5 ∣ q ^ 2 + 1)
    (hq5 : 5 ≤ q) (hδ : δ ≤ (q - 1) / 2) {z : ℕ} (hz : z ∈ definingSetIII q δ) :
    cyclotomicCoset q ((q + 1) * ((q ^ 2 + 1) / 5)) z ⊆ definingSetIII q δ := by
  have hz_om := definingSetIII_subset_omegaFinset hq_odd h5 hq5 hδ hz
  have hn_pos := n_pos_of_odd_q hq_odd h5
  have hq2_mod : q ^ 2 % (q + 1) = 1 := by
    have hmeq : q ^ 2 ≡ 1 [MOD q + 1] := by
      rw [Nat.modEq_iff_dvd]
      refine ⟨-(((q : ℤ) - 1)), ?_⟩
      push_cast
      ring
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < q + 1)] at hmeq
  have hcos_om := cyclotomicCoset_subset_omegaFinset (by omega : 2 ≤ q + 1) hn_pos hq2_mod hz_om
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp
    ((definingSetIII_eq_image hq_odd h5 hq5 hδ) ▸ hz)
  rw [Finset.mem_range] at hu
  have hsub_δ : (q + 1) * δ ≤ (q ^ 2 + 1) / 2 := by
    rw [k_eq_one_add_mul hq_odd]
    exact le_trans (Nat.mul_le_mul_left (q + 1) hδ) (by omega)
  by_cases hud : u = δ
  · subst hud
    have heq_k : ((q ^ 2 + 1) / 2 - (q + 1) * u) + (q + 1) * u = (q ^ 2 + 1) / 2 :=
      Nat.sub_add_cancel hsub_δ
    rw [heq_k] at hz ⊢
    rw [lemma_4_12_singleton_k hq_odd h5, Finset.singleton_subset_iff]
    exact hz
  · have hlt_pair : ((q ^ 2 + 1) / 2 - (q + 1) * δ) + (q + 1) * u <
        (q + 1) * ((q ^ 2 + 1) / 5) :=
      lt_mul_of_mem_omegaFinset (by omega) hz_om
    have hd_lt_or_gt : u < δ ∨ δ < u := lt_or_gt_of_ne hud
    rcases hd_lt_or_gt with hlt_u | hgt_u
    · let j := δ - u
      have hj1 : 1 ≤ j := by omega
      have hj2 : j ≤ (q - 1) / 2 := by omega
      have heq_l : ((q ^ 2 + 1) / 2 - (q + 1) * δ) + (q + 1) * u =
          (q ^ 2 + 1) / 2 - (q + 1) * j := by
        have hmul : (q + 1) * u + (q + 1) * j = (q + 1) * δ := by
          dsimp only [j]
          rw [← Nat.mul_add, Nat.add_sub_of_le hlt_u.le]
        omega
      rw [heq_l] at hz ⊢
      rw [lemma_4_12_pair_of_le hq_odd h5 hq5 hj1 hj2]
      intro w hw
      rw [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hz
      · have heq_r2 : (q ^ 2 + 1) / 2 + (q + 1) * j =
            ((q ^ 2 + 1) / 2 - (q + 1) * δ) + (q + 1) * (δ + j) := by
          have hmul : (q + 1) * (δ + j) = (q + 1) * δ + (q + 1) * j := Nat.mul_add _ _ _
          omega
        rw [heq_r2, definingSetIII_eq_image hq_odd h5 hq5 hδ]
        exact Finset.mem_image.mpr ⟨δ + j, Finset.mem_range.mpr (by omega), rfl⟩
    · let j := u - δ
      have hj1 : 1 ≤ j := by omega
      have hj2 : j ≤ (q - 1) / 2 := by omega
      have heq_r : ((q ^ 2 + 1) / 2 - (q + 1) * δ) + (q + 1) * u =
          (q ^ 2 + 1) / 2 + (q + 1) * j := by
        have hmul : (q + 1) * u = (q + 1) * δ + (q + 1) * j := by
          dsimp only [j]
          rw [← Nat.mul_add, Nat.add_sub_of_le hgt_u.le]
        omega
      have hpair := lemma_4_12_pair_of_le hq_odd h5 hq5 hj1 hj2
      dsimp only at hpair
      have hsym_mem : (q ^ 2 + 1) / 2 + (q + 1) * j ∈
          cyclotomicCoset q ((q + 1) * ((q ^ 2 + 1) / 5))
            ((q ^ 2 + 1) / 2 - (q + 1) * j) := by
        rw [hpair]
        simp
      have hsub_cos :
          cyclotomicCoset q ((q + 1) * ((q ^ 2 + 1) / 5))
            ((q ^ 2 + 1) / 2 + (q + 1) * j) ⊆
          cyclotomicCoset q ((q + 1) * ((q ^ 2 + 1) / 5))
            ((q ^ 2 + 1) / 2 - (q + 1) * j) := by
        intro w hw
        obtain ⟨t₁, -, ht₁⟩ := mem_cyclotomicCoset.mp hsym_mem
        obtain ⟨t₂, -, rfl⟩ := mem_cyclotomicCoset.mp hw
        rw [← ht₁]
        have hm_pos : 0 < (q + 1) * ((q ^ 2 + 1) / 5) := Nat.mul_pos (by omega) hn_pos
        have hcop_sq : Nat.Coprime (q ^ 2) ((q + 1) * ((q ^ 2 + 1) / 5)) := by
          refine Nat.Coprime.pow_left 2 (Nat.Coprime.mul_right ?_ (coprime_q_n hq_odd h5))
          exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right q)
        have hiter : ∀ s : ℕ, (((q ^ 2 + 1) / 2 - (q + 1) * j) * (q ^ 2) ^ s) %
            ((q + 1) * ((q ^ 2 + 1) / 5)) ∈
            cyclotomicCoset q ((q + 1) * ((q ^ 2 + 1) / 5))
              ((q ^ 2 + 1) / 2 - (q + 1) * j) := by
          intro s
          induction s with
          | zero =>
            have hlt_sub : (q ^ 2 + 1) / 2 - (q + 1) * j < (q + 1) * ((q ^ 2 + 1) / 5) := by
              have hlt_k := lt_mul_of_mem_omegaFinset (by omega) (k_mem_omegaFinsetIII hq_odd h5)
              omega
            simp [Nat.mod_eq_of_lt hlt_sub]
          | succ s ih =>
            rw [pow_succ (q ^ 2) s, ← mul_assoc, ← Nat.mod_mul_mod]
            exact mul_sq_mod_mem_cyclotomicCoset hm_pos hcop_sq ih
        have hcomb : ((((q ^ 2 + 1) / 2 - (q + 1) * j) * (q ^ 2) ^ t₁) %
            ((q + 1) * ((q ^ 2 + 1) / 5)) * (q ^ 2) ^ t₂) %
            ((q + 1) * ((q ^ 2 + 1) / 5)) =
            (((q ^ 2 + 1) / 2 - (q + 1) * j) * (q ^ 2) ^ (t₁ + t₂)) %
            ((q + 1) * ((q ^ 2 + 1) / 5)) := by
          rw [Nat.mod_mul_mod, mul_assoc, ← pow_add]
        rw [hcomb]
        exact hiter (t₁ + t₂)
      rw [heq_r] at hz ⊢
      refine hsub_cos.trans ?_
      rw [hpair]
      intro w hw
      rw [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · have heq_l2 : (q ^ 2 + 1) / 2 - (q + 1) * j =
            ((q ^ 2 + 1) / 2 - (q + 1) * δ) + (q + 1) * (δ - j) := by
          have hmul : (q + 1) * (δ - j) + (q + 1) * j = (q + 1) * δ := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          omega
        rw [heq_l2, definingSetIII_eq_image hq_odd h5 hq5 hδ]
        exact Finset.mem_image.mpr ⟨δ - j, Finset.mem_range.mpr (by omega), rfl⟩
      · exact hz

private lemma mem_definingSetIII_iff {q δ z : ℕ} (hq_odd : Odd q) (h5 : 5 ∣ q ^ 2 + 1)
    (hq5 : 5 ≤ q) (hδ : δ ≤ (q - 1) / 2) :
    z ∈ definingSetIII q δ ↔
      ∃ d : ℤ, |d| ≤ (δ : ℤ) ∧
        (z : ℤ) = (((q ^ 2 + 1) / 2 : ℕ) : ℤ) + ((q : ℤ) + 1) * d := by
  rw [definingSetIII_eq_image hq_odd h5 hq5 hδ, Finset.mem_image]
  have hsub_δ : (q + 1) * δ ≤ (q ^ 2 + 1) / 2 := by
    rw [k_eq_one_add_mul hq_odd]
    exact le_trans (Nat.mul_le_mul_left (q + 1) hδ) (by omega)
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [Finset.mem_range] at hu
    refine ⟨(u : ℤ) - (δ : ℤ), ?_, ?_⟩
    · rw [abs_le]
      constructor <;> omega
    · rw [Nat.cast_add, Nat.cast_sub hsub_δ]
      push_cast
      ring
  · rintro ⟨d, hd, hz⟩
    rw [abs_le] at hd
    let u : ℕ := (d + (δ : ℤ)).toNat
    have hu_cast : (u : ℤ) = d + (δ : ℤ) := Int.toNat_of_nonneg (by omega)
    refine ⟨u, Finset.mem_range.mpr (by omega), ?_⟩
    have h1 : (((q ^ 2 + 1) / 2 - (q + 1) * δ + (q + 1) * u : ℕ) : ℤ) = (z : ℤ) := by
      rw [Nat.cast_add, Nat.cast_sub hsub_δ, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, hu_cast]
      linear_combination -hz
    exact Nat.cast_injective h1

end CyclotomicCosetsIII

/-! ### 2. Primitive `(q + 1) * n`-th root of unity in `SplittingField (X ^ (q ^ 4) - X)` -/

section ExtensionPrimitiveRoot

/-- For any finite field `F` of cardinality `q ^ 2` (`Odd q`, `5 ∣ q ^ 2 + 1`), there exist
`η : Fˣ` with `(η : F) ^ (q + 1) = 1` and a primitive `(q + 1) * n`-th root of unity `δ` in
`Polynomial.SplittingField (X ^ (q ^ 4) - X : F[X])` (`n = (q ^ 2 + 1) / 5`) satisfying
`δ ^ n = algebraMap F _ (η : F)`. -/
theorem exists_extension_primitiveRoot_for_constacyclic {F : Type*} [Field F] [Finite F]
    {q : ℕ} (hq : Nat.card F = q ^ 2) (hq_odd : Odd q) (h5 : 5 ∣ q ^ 2 + 1) :
    let n := (q ^ 2 + 1) / 5
    let r := q + 1
    ∃ (η : Fˣ) (δ : Polynomial.SplittingField (X ^ (q ^ 4) - X : F[X])),
      (η : F) ^ (q + 1) = 1 ∧ IsPrimitiveRoot δ (r * n) ∧ δ ^ n = algebraMap F _ (η : F) := by
  intro n r
  classical
  have : Fintype F := Fintype.ofFinite F
  let K := Polynomial.SplittingField (X ^ (q ^ 4) - X : F[X])
  have : Finite K := Module.finite_of_finite F
  have hq_gt1 : 1 < q := FiniteField.one_lt_of_natCard_eq_sq hq
  have hq2_gt1 : 1 < q ^ 2 := Nat.one_lt_pow (by decide : 2 ≠ 0) hq_gt1
  have hq4_gt1 : 1 < q ^ 4 := Nat.one_lt_pow (by decide : 4 ≠ 0) hq_gt1
  obtain ⟨h5n, _⟩ := mul_n_eq_and_mul_k_eq hq_odd h5
  have hn_pos : 0 < n := by omega
  have hr_pos : 0 < r := by omega
  have hrn_pos : 0 < r * n := Nat.mul_pos hr_pos hn_pos
  obtain ⟨k_ch, hp_ch, hcard_ch⟩ := FiniteField.card F (ringChar F)
  let p := ringChar F
  have hp : p.Prime := hp_ch
  have hp_fact : Fact p.Prime := ⟨hp⟩
  have hcard_F : Nat.card F = p ^ (k_ch : ℕ) := Nat.card_eq_fintype_card.trans hcard_ch
  have hcharK : CharP K p :=
    charP_of_injective_algebraMap (RingHom.injective (algebraMap F K)) p
  have hq4_pow : q ^ 4 = p ^ (2 * (k_ch : ℕ)) := by
    calc q ^ 4 = (q ^ 2) ^ 2 := by ring
      _ = (Nat.card F) ^ 2 := by rw [hq]
      _ = (p ^ (k_ch : ℕ)) ^ 2 := by rw [hcard_F]
      _ = p ^ (2 * (k_ch : ℕ)) := by rw [← pow_mul, mul_comm]
  have hq4_ne : q ^ 4 ≠ 0 := by positivity
  let S : Subfield K :=
    { carrier := {x : K | x ^ (q ^ 4) = x}
      mul_mem' := fun {a b} ha hb ↦ by
        change (a * b) ^ (q ^ 4) = a * b
        rw [mul_pow, ha, hb]
      one_mem' := one_pow (q ^ 4)
      add_mem' := fun {a b} ha hb ↦ by
        change (a + b) ^ (q ^ 4) = a + b
        calc (a + b) ^ (q ^ 4) = (a + b) ^ (p ^ (2 * (k_ch : ℕ))) :=
              congrArg ((a + b) ^ ·) hq4_pow
          _ = a ^ (p ^ (2 * (k_ch : ℕ))) + b ^ (p ^ (2 * (k_ch : ℕ))) :=
              add_pow_char_pow _ _ _ _
          _ = a ^ (q ^ 4) + b ^ (q ^ 4) := by
              rw [← congrArg (a ^ ·) hq4_pow, ← congrArg (b ^ ·) hq4_pow]
          _ = a + b := by rw [ha, hb]
      zero_mem' := zero_pow hq4_ne
      neg_mem' := fun {a} ha ↦ by
        change (-a) ^ (q ^ 4) = -a
        rw [hq_odd.pow.neg_pow, ha]
      inv_mem' := fun {a} ha ↦ by
        change (a⁻¹) ^ (q ^ 4) = a⁻¹
        rw [inv_pow, ha] }
  let P : F[X] := X ^ (q ^ 4) - X
  let PK : K[X] := P.map (algebraMap F K)
  have hPK_eq : PK = X ^ (q ^ 4) - X := by
    dsimp only [PK, P]
    simp
  have hPK_deg : PK.natDegree = q ^ 4 := by
    rw [hPK_eq, natDegree_sub_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow (q ^ 4)
    · rw [natDegree_X_pow, natDegree_X]
      exact hq4_gt1
  have hPK_ne : PK ≠ 0 := by
    intro h0
    have hd := congrArg Polynomial.natDegree h0
    rw [hPK_deg, natDegree_zero] at hd
    omega
  have hPK_deriv : PK.derivative = -1 := by
    rw [hPK_eq, derivative_sub, derivative_X_pow, derivative_X]
    have hcast0 : ((q ^ 4 : ℕ) : K) = 0 := by
      rw [CharP.cast_eq_zero_iff K p, hq4_pow]
      exact dvd_pow_self p (by
        intro h0
        have hq4_1 : q ^ 4 = 1 := by rw [hq4_pow, h0, pow_zero]
        omega)
    rw [hcast0, C_0, zero_mul, zero_sub]
  have hPK_sep : PK.Separable := by
    rw [Polynomial.separable_def]
    exact ⟨0, -1, by simp [hPK_deriv]⟩
  have hPK_splits : PK.Splits := Polynomial.SplittingField.splits P
  have hroots_card : PK.roots.card = q ^ 4 := by
    rw [Polynomial.splits_iff_card_roots.mp hPK_splits, hPK_deg]
  have hroots_nodup : PK.roots.Nodup := Polynomial.nodup_roots hPK_sep
  have hroots_toFinset_card : PK.roots.toFinset.card = q ^ 4 := by
    rw [Multiset.toFinset_card_of_nodup hroots_nodup, hroots_card]
  have hroots_mem_S : ∀ x ∈ PK.roots.toFinset, x ∈ S := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots hPK_ne, IsRoot.def, hPK_eq, eval_sub, eval_pow,
      eval_X, sub_eq_zero] at hx
    exact hx
  let subFin : Finset S := PK.roots.toFinset.attach.map
    ⟨fun x ↦ ⟨x.1, hroots_mem_S x.1 x.2⟩, fun a b h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hsubFin_card : subFin.card = q ^ 4 := by
    rw [Finset.card_map, Finset.card_attach, hroots_toFinset_card]
  have : Fintype S := Fintype.ofFinite S
  have hS_le : q ^ 4 ≤ Nat.card S := by
    calc q ^ 4 = subFin.card := hsubFin_card.symm
      _ ≤ Fintype.card S := Finset.card_le_univ subFin
      _ = Nat.card S := Nat.card_eq_fintype_card.symm
  have hS_ge : Nat.card S ≤ q ^ 4 := by
    let emb : S → PK.roots.toFinset := fun x ↦ ⟨x.1, by
      rw [Multiset.mem_toFinset, mem_roots hPK_ne, IsRoot.def, hPK_eq, eval_sub, eval_pow,
        eval_X, sub_eq_zero]
      exact x.2⟩
    have hemb_inj : Function.Injective emb := fun a b h ↦ Subtype.ext (Subtype.mk.inj h)
    calc Nat.card S = Fintype.card S := Nat.card_eq_fintype_card
      _ ≤ Fintype.card PK.roots.toFinset := Fintype.card_le_of_injective emb hemb_inj
      _ = PK.roots.toFinset.card := Fintype.card_coe _
      _ = q ^ 4 := hroots_toFinset_card
  have hS_card : Nat.card S = q ^ 4 := le_antisymm hS_ge hS_le
  have hSu_card : Nat.card Sˣ = q ^ 4 - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hS_card]
  have hdvd_Ku : q ^ 4 - 1 ∣ Nat.card Kˣ := by
    let f : Sˣ →* Kˣ := Units.map S.subtype.toMonoidHom
    have hf_inj : Function.Injective f := Units.map_injective S.subtype_injective
    have hrange_card : Nat.card f.range = q ^ 4 - 1 := by
      rw [← hSu_card]
      exact Nat.card_congr (Equiv.ofInjective f hf_inj).symm
    rw [← hrange_card]
    exact Subgroup.card_subgroup_dvd_card f.range
  let N := Nat.card Kˣ
  obtain ⟨gK, hgK⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord_gK : orderOf gK = N := orderOf_eq_card_of_forall_mem_zpowers hgK
  have hq4_sub1_pos : 0 < q ^ 4 - 1 := by omega
  have hN_pos : 0 < N := Nat.card_pos
  have hdiv_pos : 0 < N / (q ^ 4 - 1) :=
    Nat.div_pos (Nat.le_of_dvd hN_pos hdvd_Ku) hq4_sub1_pos
  let α : Kˣ := gK ^ (N / (q ^ 4 - 1))
  have hord_α : orderOf α = q ^ 4 - 1 := by
    dsimp only [α]
    rw [orderOf_pow' gK hdiv_pos.ne', hord_gK,
      Nat.gcd_eq_right (Nat.div_dvd_of_dvd hdvd_Ku), Nat.div_div_self hdvd_Ku hN_pos.ne']
  have hq4_fac : q ^ 4 - 1 = (5 * (q - 1)) * (r * n) := by
    have h1 : q ^ 2 - 1 = (q - 1) * (q + 1) := by
      zify [hq_gt1.le, hq2_gt1.le]
      ring
    have h2 : q ^ 4 - 1 = (q ^ 2 - 1) * (q ^ 2 + 1) := by
      zify [hq2_gt1.le, hq4_gt1.le]
      ring
    rw [h2, h1, ← h5n]
    dsimp only [r]
    ring
  let δ₀_u : Kˣ := α ^ (5 * (q - 1))
  have hord_δ₀ : orderOf δ₀_u = r * n := by
    dsimp only [δ₀_u]
    rw [orderOf_pow' α (by omega), hord_α, hq4_fac,
      Nat.gcd_eq_right (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by omega)]
  have hprim_δ₀ : IsPrimitiveRoot (δ₀_u : K) (r * n) := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨?_, fun l hl ↦ ?_⟩
    · have h1 : δ₀_u ^ (r * n) = 1 := hord_δ₀ ▸ pow_orderOf_eq_one δ₀_u
      exact congrArg Units.val h1
    · have h1 : δ₀_u ^ l = 1 := Units.ext hl
      rw [← hord_δ₀]
      exact orderOf_dvd_of_pow_eq_one h1
  let NF := Nat.card Fˣ
  have hNF_eq : NF = (q - 1) * (q + 1) := by
    have hcard_Fu : NF = q ^ 2 - 1 := by
      dsimp only [NF]
      rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hq]
    rw [hcard_Fu]
    zify [hq_gt1.le, hq2_gt1.le]
    ring
  obtain ⟨gF, hgF⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord_gF : orderOf gF = NF := orderOf_eq_card_of_forall_mem_zpowers hgF
  let η : Fˣ := gF ^ (q - 1)
  have hord_η : orderOf η = q + 1 := by
    dsimp only [η]
    rw [orderOf_pow' gF (by omega), hord_gF, hNF_eq,
      Nat.gcd_eq_right (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by omega)]
  have hη_norm : (η : F) ^ (q + 1) = 1 := by
    have h1 : η ^ (q + 1) = 1 := hord_η ▸ pow_orderOf_eq_one η
    exact congrArg Units.val h1
  let u : Kˣ := Units.map (algebraMap F K).toMonoidHom η
  let v : Kˣ := δ₀_u ^ n
  have hord_u : orderOf u = q + 1 := by
    rw [orderOf_injective _ (Units.map_injective (RingHom.injective (algebraMap F K))) η, hord_η]
  have hord_v : orderOf v = q + 1 := by
    dsimp only [v]
    rw [orderOf_pow' δ₀_u hn_pos.ne', hord_δ₀, mul_comm r n,
      Nat.gcd_eq_right (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hn_pos]
  have hex_pow : ∀ w : Kˣ, ∃ c : ℕ, gK ^ c = w := by
    intro w
    obtain ⟨cz, hcz⟩ := Subgroup.mem_zpowers_iff.mp (hgK w)
    refine ⟨(cz % (N : ℤ)).toNat, ?_⟩
    have hcast : (((cz % (N : ℤ)).toNat : ℕ) : ℤ) = cz % (N : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
    rw [← zpow_natCast, hcast, ← hcz]
    have hcz_eq : cz = (N : ℤ) * (cz / (N : ℤ)) + cz % (N : ℤ) :=
      (Int.mul_ediv_add_emod cz (N : ℤ)).symm
    calc gK ^ (cz % (N : ℤ)) = gK ^ (cz - (N : ℤ) * (cz / (N : ℤ))) := by congr 1; linarith
      _ = gK ^ cz * ((gK ^ (N : ℤ)) ^ (cz / (N : ℤ)))⁻¹ := by rw [zpow_sub, zpow_mul]
      _ = gK ^ cz := by
        rw [zpow_natCast, ← hord_gK, pow_orderOf_eq_one, one_zpow, inv_one, mul_one]
  obtain ⟨a, ha⟩ := hex_pow v
  obtain ⟨b, hb⟩ := hex_pow u
  have hgcd_eq : N / Nat.gcd N a = q + 1 := by
    rw [← hord_v, ← ha, orderOf_pow gK, hord_gK]
  have hmul_gcd : Nat.gcd N a * (q + 1) = N := by
    have := Nat.div_mul_cancel (Nat.gcd_dvd_left N a)
    rw [hgcd_eq, mul_comm] at this
    exact this
  have hu_pow : u ^ (q + 1) = 1 := hord_u ▸ pow_orderOf_eq_one u
  have hN_dvd_b : N ∣ b * (q + 1) := by
    rw [← hord_gK]
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul, hb, hu_pow]
  have hgcd_dvd_b : Nat.gcd N a ∣ b := by
    rw [← hmul_gcd] at hN_dvd_b
    exact (Nat.mul_dvd_mul_iff_right hr_pos).mp hN_dvd_b
  obtain ⟨kb, hkb⟩ := hgcd_dvd_b
  have hbez := Nat.gcd_eq_gcd_ab N a
  let c : ℕ := ((Nat.gcdB N a * (kb : ℤ)) % ((q + 1 : ℕ) : ℤ)).toNat
  have hc_nonneg : 0 ≤ (Nat.gcdB N a * (kb : ℤ)) % ((q + 1 : ℕ) : ℤ) :=
    Int.emod_nonneg _ (by positivity)
  have hc_cast : (c : ℤ) = (Nat.gcdB N a * (kb : ℤ)) % ((q + 1 : ℕ) : ℤ) :=
    Int.toNat_of_nonneg hc_nonneg
  have hv_pow_c : v ^ c = u := by
    rw [← ha, ← hb, ← pow_mul, ← zpow_natCast gK (a * c), ← zpow_natCast gK b]
    have hdvd_diff : (N : ℤ) ∣ ((a : ℤ) * (c : ℤ) - (b : ℤ)) := by
      let mc := (Nat.gcdB N a * (kb : ℤ)) / ((q + 1 : ℕ) : ℤ)
      have hmc : ((q + 1 : ℕ) : ℤ) * mc + (c : ℤ) = Nat.gcdB N a * (kb : ℤ) := by
        rw [hc_cast]
        exact Int.mul_ediv_add_emod _ _
      have hac_eq : (a : ℤ) * (c : ℤ) =
          (a : ℤ) * Nat.gcdB N a * (kb : ℤ) - ((a : ℤ) * ((q + 1 : ℕ) : ℤ)) * mc := by
        linear_combination (a : ℤ) * hmc
      have hN_dvd_aq : (N : ℤ) ∣ (a : ℤ) * ((q + 1 : ℕ) : ℤ) := by
        exact_mod_cast (by
          rw [← hmul_gcd]
          exact Nat.mul_dvd_mul_right (Nat.gcd_dvd_right N a) (q + 1))
      obtain ⟨qa, hqa⟩ := hN_dvd_aq
      refine ⟨-Nat.gcdA N a * (kb : ℤ) - qa * mc, ?_⟩
      have hbZ : (b : ℤ) = (Nat.gcd N a : ℤ) * (kb : ℤ) := by exact_mod_cast hkb
      linear_combination hac_eq - hbZ - (kb : ℤ) * hbez - mc * hqa
    obtain ⟨md, hmd⟩ := hdvd_diff
    have hdiff_eq : ((a * c : ℕ) : ℤ) = (b : ℤ) + (N : ℤ) * md := by
      push_cast
      linear_combination hmd
    rw [hdiff_eq, zpow_add, zpow_mul, zpow_natCast, ← hord_gK, zpow_natCast, pow_orderOf_eq_one,
      one_zpow, mul_one]
  have hcop_c : Nat.Coprime c (q + 1) := by
    have hord_vc : orderOf (v ^ c) = q + 1 := hv_pow_c.symm ▸ hord_u
    rw [orderOf_pow v, hord_v] at hord_vc
    have hgcd1 : Nat.gcd (q + 1) c = 1 := by
      have hmul_g := Nat.div_mul_cancel (Nat.gcd_dvd_left (q + 1) c)
      rw [hord_vc] at hmul_g
      exact Nat.eq_of_mul_eq_mul_left hr_pos (hmul_g.trans (mul_one (q + 1)).symm)
    exact (Nat.coprime_iff_gcd_eq_one.mpr hgcd1).symm
  let M : ℕ := ∏ p ∈ n.primeFactors.filter (fun p ↦ ¬ p ∣ q + 1), p
  have hcop_rM : Nat.Coprime (q + 1) M := by
    refine Nat.Coprime.prod_right fun p hp ↦ ?_
    rw [Finset.mem_filter, Nat.mem_primeFactors] at hp
    exact ((hp.1.1.coprime_iff_not_dvd).mpr hp.2).symm
  obtain ⟨x, hx_mod_r, hx_mod_M⟩ := Nat.chineseRemainder hcop_rM c 1
  have hcop_x : Nat.Coprime x (r * n) := by
    have hdvd_c_contr : ∀ {l : ℕ}, l.Prime → l ∣ x → l ∣ q + 1 → False := by
      intro l hlp hlx hlr
      have hlc : l ∣ c := Nat.modEq_zero_iff_dvd.mp
        ((hx_mod_r.of_dvd hlr).symm.trans (Nat.modEq_zero_iff_dvd.mpr hlx))
      exact hlp.not_dvd_one (hcop_c.gcd_eq_one ▸ Nat.dvd_gcd hlc hlr)
    refine Nat.coprime_of_dvd' fun l hl hlx hlrn ↦ ?_
    rcases hl.dvd_mul.mp hlrn with hlr | hln
    · exact False.elim (hdvd_c_contr hl hlx hlr)
    · by_cases hlr : l ∣ q + 1
      · exact False.elim (hdvd_c_contr hl hlx hlr)
      · have hl_mem : l ∈ n.primeFactors.filter (fun p ↦ ¬ p ∣ q + 1) :=
          Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hl, hln, hn_pos.ne'⟩, hlr⟩
        have hlM : l ∣ M := Finset.dvd_prod_of_mem _ hl_mem
        have hl1 : l ∣ 1 := Nat.modEq_zero_iff_dvd.mp
          ((hx_mod_M.of_dvd hlM).symm.trans (Nat.modEq_zero_iff_dvd.mpr hlx))
        exact False.elim (hl.not_dvd_one hl1)
  refine ⟨η, (δ₀_u : K) ^ x, hη_norm, hprim_δ₀.pow_of_coprime x hcop_x, ?_⟩
  have hv_pow_x : v ^ x = v ^ c := by
    rw [← hord_v] at hx_mod_r
    exact pow_eq_pow_of_modEq hx_mod_r (pow_orderOf_eq_one v)
  calc ((δ₀_u : K) ^ x) ^ n = ((δ₀_u : K) ^ n) ^ x := by rw [← pow_mul, mul_comm x n, pow_mul]
    _ = ((v ^ x : Kˣ) : K) := by
        dsimp only [v]
        rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val]
    _ = ((v ^ c : Kˣ) : K) := by rw [hv_pow_x]
    _ = ((u : Kˣ) : K) := by rw [hv_pow_c]
    _ = algebraMap F K (η : F) := rfl

end ExtensionPrimitiveRoot

/-! ### 3. Hermitian dual containment (Lemma 4.13 and dual containment for Theorem 4.15) -/

section DualContainmentIII

/-- Unified arithmetic disjointness for Construction III (`main.tex:320, 330`):
for `Odd q`, `5 ∣ q ^ 2 + 1`, `13 ≤ q`, `n = (q ^ 2 + 1) / 5`, and `δ₀ ≤ (q + 1) / 4`,
`definingSetIII q δ₀` is disjoint from its image under `negQMod q ((q + 1) * n)`. -/
theorem disjoint_negQImage_definingSetIII {q δ₀ : ℕ} (hq_odd : Odd q) (h5 : 5 ∣ q ^ 2 + 1)
    (hq13 : 13 ≤ q) (hδ₀ : δ₀ ≤ (q + 1) / 4) :
    let n := (q ^ 2 + 1) / 5
    Disjoint (definingSetIII q δ₀)
      ((definingSetIII q δ₀).image (negQMod q ((q + 1) * n))) := by
  intro n
  have hδ₀_le : δ₀ ≤ (q - 1) / 2 := by omega
  obtain ⟨h5n, h2k⟩ := mul_n_eq_and_mul_k_eq hq_odd h5
  have hn_pos : 0 < n := by omega
  have hrn_pos : 0 < (q + 1) * n := Nat.mul_pos (by omega) hn_pos
  rw [Finset.disjoint_left]
  intro y hy hmem_img
  obtain ⟨x, hx, hneg_eq⟩ := Finset.mem_image.mp hmem_img
  obtain ⟨d₁, hd₁, hx_eq⟩ := (mem_definingSetIII_iff hq_odd h5 (by omega) hδ₀_le).mp hx
  obtain ⟨d₂, hd₂, hy_eq⟩ := (mem_definingSetIII_iff hq_odd h5 (by omega) hδ₀_le).mp hy
  obtain ⟨_, hmod0⟩ := negQMod_lt_and_add_mod (q := q) (z := x) hrn_pos
  rw [hneg_eq] at hmod0
  have hdvd_rn : (((q + 1) * n : ℕ) : ℤ) ∣ (y : ℤ) + (q : ℤ) * (x : ℤ) := by
    exact_mod_cast Nat.dvd_of_mod_eq_zero hmod0
  have hsum_fac : (y : ℤ) + (q : ℤ) * (x : ℤ) =
      ((q : ℤ) + 1) * ((((q ^ 2 + 1) / 2 : ℕ) : ℤ) + d₂ + (q : ℤ) * d₁) := by
    rw [hy_eq, hx_eq]
    ring
  rw [hsum_fac] at hdvd_rn
  have hdvd_n : (n : ℤ) ∣ ((((q ^ 2 + 1) / 2 : ℕ) : ℤ) + d₂ + (q : ℤ) * d₁) := by
    obtain ⟨u, hu⟩ := hdvd_rn
    refine ⟨u, ?_⟩
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hu
    have hq1_ne : (q : ℤ) + 1 ≠ 0 := by positivity
    exact mul_left_cancel₀ hq1_ne (by linear_combination hu)
  obtain ⟨u, hu⟩ := hdvd_n
  have h5nZ : 5 * (n : ℤ) = (q : ℤ) ^ 2 + 1 := by exact_mod_cast h5n
  have h2kZ : 2 * (((q ^ 2 + 1) / 2 : ℕ) : ℤ) = (q : ℤ) ^ 2 + 1 := by exact_mod_cast h2k
  let m : ℤ := 2 * u - 5
  have hm_rel : 2 * (d₂ + (q : ℤ) * d₁) = (n : ℤ) * m := by
    dsimp only [m]
    linear_combination 2 * hu - h2kZ + h5nZ
  rw [abs_le] at hd₁ hd₂
  have h4δ : 4 * (δ₀ : ℤ) ≤ (q : ℤ) + 1 := by omega
  have hbound_num : |2 * (d₂ + (q : ℤ) * d₁)| < 3 * (n : ℤ) := by
    rw [abs_lt]
    constructor <;> nlinarith
  have hm_bounds : -3 < m ∧ m < 3 := by
    rw [hm_rel, abs_lt] at hbound_num
    constructor <;> nlinarith
  have hm_odd : m % 2 ≠ 0 := by
    dsimp only [m]
    omega
  have hm_pm : m = 1 ∨ m = -1 := by omega
  have h10_rel : (q : ℤ) * (10 * d₁ - (q : ℤ) * m) = m - 10 * d₂ := by
    dsimp only [m] at hm_rel ⊢
    linear_combination 5 * hm_rel + (2 * u - 5) * h5nZ
  have hdvd_q : (q : ℤ) ∣ m - 10 * d₂ := ⟨10 * d₁ - (q : ℤ) * m, h10_rel.symm⟩
  obtain ⟨ε, hε⟩ := hdvd_q
  have hbound_ε : |m - 10 * d₂| < 3 * (q : ℤ) := by
    rw [abs_lt]
    rcases hm_pm with hm1 | hm1 <;> (rw [hm1]; omega)
  have hε_bounds : -3 < ε ∧ ε < 3 := by
    rw [hε, abs_lt] at hbound_ε
    have hq_nonneg : (0 : ℤ) ≤ (q : ℤ) := by omega
    have hlt1 : (q : ℤ) * (-3) < (q : ℤ) * ε := by linarith [hbound_ε.1]
    have hlt2 : (q : ℤ) * ε < (q : ℤ) * 3 := by linarith [hbound_ε.2]
    exact ⟨lt_of_mul_lt_mul_left hlt1 hq_nonneg, lt_of_mul_lt_mul_left hlt2 hq_nonneg⟩
  have hε_pm : ε = 1 ∨ ε = -1 := by
    have hε_cases : ε = -2 ∨ ε = -1 ∨ ε = 0 ∨ ε = 1 ∨ ε = 2 := by omega
    rcases hε_cases with rfl | rfl | rfl | rfl | rfl
    · exfalso; rcases hm_pm with hm1 | hm1 <;> (rw [hm1] at hε; omega)
    · exact Or.inr rfl
    · exfalso; rcases hm_pm with hm1 | hm1 <;> (rw [hm1] at hε; omega)
    · exact Or.inl rfl
    · exfalso; rcases hm_pm with hm1 | hm1 <;> (rw [hm1] at hε; omega)
  obtain ⟨a, rfl⟩ := hq_odd
  have h10_d1 : 10 * d₁ = ((2 * a + 1 : ℕ) : ℤ) * m + ε := by
    have hq_ne : ((2 * a + 1 : ℕ) : ℤ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hq_ne
    linear_combination h10_rel + hε
  rcases hm_pm with hm1 | hm1 <;> rcases hε_pm with rfl | rfl <;>
    (rw [hm1] at hε h10_d1; push_cast at hε h10_d1; omega)

private lemma form_plus_props {q : ℕ}
    (hq_form : (∃ m : ℕ, 1 ≤ m ∧ q = 20 * m + 3) ∨ (∃ m : ℕ, 1 ≤ m ∧ q = 20 * m + 7)) :
    Odd q ∧ 5 ∣ q ^ 2 + 1 ∧ 13 ≤ q := by
  rcases hq_form with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
  · refine ⟨⟨10 * m + 1, by omega⟩, ⟨80 * m ^ 2 + 24 * m + 2, by ring⟩, by omega⟩
  · refine ⟨⟨10 * m + 3, by omega⟩, ⟨80 * m ^ 2 + 56 * m + 10, by ring⟩, by omega⟩

private lemma form_minus_props {q : ℕ}
    (hq_form : (∃ m : ℕ, 1 ≤ m ∧ q = 20 * m - 3) ∨ (∃ m : ℕ, 1 ≤ m ∧ q = 20 * m - 7)) :
    Odd q ∧ 5 ∣ q ^ 2 + 1 ∧ 13 ≤ q := by
  rcases hq_form with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
  · refine ⟨⟨10 * m - 2, by omega⟩, ?_, by omega⟩
    refine ⟨80 * m ^ 2 - 24 * m + 2, ?_⟩
    zify [show 3 ≤ 20 * m by omega, show 24 * m ≤ 80 * m ^ 2 by nlinarith]
    ring
  · refine ⟨⟨10 * m - 4, by omega⟩, ?_, by omega⟩
    refine ⟨80 * m ^ 2 - 56 * m + 10, ?_⟩
    zify [show 7 ≤ 20 * m by omega, show 56 * m ≤ 80 * m ^ 2 by nlinarith]
    ring

/-- **Lemma 4.13 (`main.tex:320`)**: for `q = 20 * m + 3` or `q = 20 * m + 7` (`1 ≤ m`),
`n = (q ^ 2 + 1) / 5`, `r = q + 1`, and `0 ≤ δ₀ ≤ (q + 1) / 4`, every `η`-constacyclic code over `F`
(`Nat.card F = q ^ 2`, `(η : F) ^ (q + 1) = 1`) with defining set `definingSetIII q δ₀` contains
its Hermitian dual. -/
theorem lemma_4_13 {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    {q δ₀ : ℕ}
    (hq_form : (∃ m : ℕ, 1 ≤ m ∧ q = 20 * m + 3) ∨ (∃ m : ℕ, 1 ≤ m ∧ q = 20 * m + 7))
    (hq : Nat.card F = q ^ 2) (hδ₀ : δ₀ ≤ (q + 1) / 4)
    {η : Fˣ} (hη_norm : (η : F) ^ (q + 1) = 1)
    {δ : K} (hδ : IsPrimitiveRoot δ ((q + 1) * ((q ^ 2 + 1) / 5)))
    (hη : δ ^ ((q ^ 2 + 1) / 5) = algebraMap F K (η : F))
    {g : F[X]} (hg_monic : g.Monic) (hg_dvd : g ∣ X ^ ((q ^ 2 + 1) / 5) - C (η : F))
    (hg_def : definingSet (q + 1) ((q ^ 2 + 1) / 5) δ g = definingSetIII q δ₀) :
    let n := (q ^ 2 + 1) / 5
    Submodule.hermitianDual q hq (cyclicCodeOfGenPoly n g) ≤ cyclicCodeOfGenPoly n g := by
  intro n
  obtain ⟨hq_odd, h5, hq13⟩ := form_plus_props hq_form
  have hn_pos := n_pos_of_odd_q hq_odd h5
  have : NeZero n := ⟨hn_pos.ne'⟩
  rw [hermitianDual_le_iff_disjoint_negQImage hq (by omega) (coprime_q_n hq_odd h5)
    hη_norm hδ hη hg_monic hg_dvd, hg_def]
  exact disjoint_negQImage_definingSetIII hq_odd h5 hq13 hδ₀

/-- **Dual containment for Theorem 4.15 (`main.tex:330`)**: for `q = 20 * m - 3` or
`q = 20 * m - 7` (`1 ≤ m`), `n = (q ^ 2 + 1) / 5`, `r = q + 1`, and `0 ≤ δ₀ ≤ (q - 1) / 4`, every
`η`-constacyclic code over `F` (`Nat.card F = q ^ 2`, `(η : F) ^ (q + 1) = 1`) with defining set
`definingSetIII q δ₀` contains its Hermitian dual. -/
theorem lemma_4_15_dual {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    {q δ₀ : ℕ}
    (hq_form : (∃ m : ℕ, 1 ≤ m ∧ q = 20 * m - 3) ∨ (∃ m : ℕ, 1 ≤ m ∧ q = 20 * m - 7))
    (hq : Nat.card F = q ^ 2) (hδ₀ : δ₀ ≤ (q - 1) / 4)
    {η : Fˣ} (hη_norm : (η : F) ^ (q + 1) = 1)
    {δ : K} (hδ : IsPrimitiveRoot δ ((q + 1) * ((q ^ 2 + 1) / 5)))
    (hη : δ ^ ((q ^ 2 + 1) / 5) = algebraMap F K (η : F))
    {g : F[X]} (hg_monic : g.Monic) (hg_dvd : g ∣ X ^ ((q ^ 2 + 1) / 5) - C (η : F))
    (hg_def : definingSet (q + 1) ((q ^ 2 + 1) / 5) δ g = definingSetIII q δ₀) :
    let n := (q ^ 2 + 1) / 5
    Submodule.hermitianDual q hq (cyclicCodeOfGenPoly n g) ≤ cyclicCodeOfGenPoly n g := by
  intro n
  obtain ⟨hq_odd, h5, hq13⟩ := form_minus_props hq_form
  have hn_pos := n_pos_of_odd_q hq_odd h5
  have : NeZero n := ⟨hn_pos.ne'⟩
  rw [hermitianDual_le_iff_disjoint_negQImage hq (by omega) (coprime_q_n hq_odd h5)
    hη_norm hδ hη hg_monic hg_dvd, hg_def]
  exact disjoint_negQImage_definingSetIII hq_odd h5 hq13 (by omega)

end DualContainmentIII

/-! ### 4. Main constructions (Theorems 4.14 and 4.15, and Remark) -/

section MainTheoremsIII

private lemma exists_mds_constacyclic_pair_III {F : Type*} [Field F] [Finite F] [DecidableEq F]
    {q s t : ℕ} (hq : Nat.card F = q ^ 2) (hq_odd : Odd q) (h5 : 5 ∣ q ^ 2 + 1) (hq13 : 13 ≤ q)
    (hs : s ≤ (q + 1) / 4) (hts : t ≤ s) :
    let n := (q ^ 2 + 1) / 5
    ∃ (η : Fˣ) (g₁ g₂ : F[X]),
      (η : F) ^ (q + 1) = 1 ∧
      g₁.Monic ∧ g₁ ∣ X ^ n - C (η : F) ∧
      g₂.Monic ∧ g₂ ∣ X ^ n - C (η : F) ∧
      Module.finrank F (cyclicCodeOfGenPoly n g₁) = n - (2 * s + 1) ∧
      (cyclicCodeOfGenPoly n g₁ : Set (Fin n → F)).hammingMinDist = 2 * s + 2 ∧
      IsMDS (cyclicCodeOfGenPoly n g₁) ∧
      Module.finrank F (cyclicCodeOfGenPoly n g₂) = n - (2 * t + 1) ∧
      (cyclicCodeOfGenPoly n g₂ : Set (Fin n → F)).hammingMinDist = 2 * t + 2 ∧
      IsMDS (cyclicCodeOfGenPoly n g₂) ∧
      Submodule.hermitianDual q hq (cyclicCodeOfGenPoly n g₂) < cyclicCodeOfGenPoly n g₁ := by
  intro n
  let r := q + 1
  let k := (q ^ 2 + 1) / 2
  obtain ⟨h5n, _⟩ := mul_n_eq_and_mul_k_eq hq_odd h5
  have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hr_ge : 2 ≤ r := by omega
  have hcop_rn : Nat.Coprime q (r * n) := by
    refine Nat.Coprime.mul_right ?_ (coprime_q_n hq_odd h5)
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right q)
  obtain ⟨η, δ, hη_norm, hδ, hη⟩ :=
    exists_extension_primitiveRoot_for_constacyclic hq hq_odd h5
  have hs_le_half : s ≤ (q - 1) / 2 := by omega
  have ht_le_half : t ≤ (q - 1) / 2 := by omega
  obtain ⟨g₁, hg₁_monic, hg₁_dvd, hg₁_def⟩ :=
    exists_monic_dvd_definingSet_eq hq hr_ge hn_pos hcop_rn hδ hη
      (definingSetIII_subset_omegaFinset hq_odd h5 (by omega) hs_le_half)
      (fun _ hz ↦ cyclotomicCoset_subset_definingSetIII hq_odd h5 (by omega) hs_le_half hz)
  obtain ⟨g₂, hg₂_monic, hg₂_dvd, hg₂_def⟩ :=
    exists_monic_dvd_definingSet_eq hq hr_ge hn_pos hcop_rn hδ hη
      (definingSetIII_subset_omegaFinset hq_odd h5 (by omega) ht_le_half)
      (fun _ hz ↦ cyclotomicCoset_subset_definingSetIII hq_odd h5 (by omega) ht_le_half hz)
  let C₁ := cyclicCodeOfGenPoly n g₁
  let C₂ := cyclicCodeOfGenPoly n g₂
  have hdim₁ : Module.finrank F C₁ = n - (2 * s + 1) := by
    dsimp only [C₁]
    rw [finrank_cyclicCodeOfGenPoly_eq_sub_card_definingSet (by omega) hδ hη hg₁_monic hg₁_dvd,
      hg₁_def, card_definingSetIII hq_odd h5 (by omega) hs_le_half]
  have hdim₂ : Module.finrank F C₂ = n - (2 * t + 1) := by
    dsimp only [C₂]
    rw [finrank_cyclicCodeOfGenPoly_eq_sub_card_definingSet (by omega) hδ hη hg₂_monic hg₂_dvd,
      hg₂_def, card_definingSetIII hq_odd h5 (by omega) ht_le_half]
  have h5n' : 5 * n = q ^ 2 + 1 := h5n
  have h4s : 4 * s ≤ q + 1 := by omega
  have hsum_lt_n : 2 * (s + t + 1) < n := by nlinarith [sq_nonneg (q - 5)]
  have hne₁ : C₁ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim₁
    omega
  have hne₂ : C₂ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim₂
    omega
  have hbch₁ : 2 * s + 2 ≤ (C₁ : Set (Fin n → F)).hammingMinDist := by
    refine constacyclic_bch_bound (b := k - (q + 1) * s) (by omega) hδ (by omega) hne₁ ?_
    intro i hi
    rw [Finset.mem_range] at hi
    have hmem : (k - (q + 1) * s) + i * (q + 1) ∈ definingSetIII q s := by
      rw [definingSetIII_eq_image hq_odd h5 (by omega) hs_le_half, Finset.mem_image]
      refine ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
      dsimp only [k]
      ring
    rw [← hg₁_def, mem_definingSet] at hmem
    have hmod_lt : (k - (q + 1) * s) + i * (q + 1) < r * n :=
      lt_mul_of_mem_omegaFinset hr_ge hmem.1
    rw [Nat.mod_eq_of_lt hmod_lt]
    exact hmem.2
  have hbch₂ : 2 * t + 2 ≤ (C₂ : Set (Fin n → F)).hammingMinDist := by
    refine constacyclic_bch_bound (b := k - (q + 1) * t) (by omega) hδ (by omega) hne₂ ?_
    intro i hi
    rw [Finset.mem_range] at hi
    have hmem : (k - (q + 1) * t) + i * (q + 1) ∈ definingSetIII q t := by
      rw [definingSetIII_eq_image hq_odd h5 (by omega) ht_le_half, Finset.mem_image]
      refine ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
      dsimp only [k]
      ring
    rw [← hg₂_def, mem_definingSet] at hmem
    have hmod_lt : (k - (q + 1) * t) + i * (q + 1) < r * n :=
      lt_mul_of_mem_omegaFinset hr_ge hmem.1
    rw [Nat.mod_eq_of_lt hmod_lt]
    exact hmem.2
  obtain ⟨_, hd₁⟩ := hammingMinDist_eq_of_finrank_eq_sub (by omega : 2 * s + 1 < n) hdim₁ hbch₁
  obtain ⟨_, hd₂⟩ := hammingMinDist_eq_of_finrank_eq_sub (by omega : 2 * t + 1 < n) hdim₂ hbch₂
  have hmds₁ : IsMDS C₁ := by
    rw [isMDS_iff_of_ne_bot hne₁, Fintype.card_fin, hdim₁, hd₁]
    omega
  have hmds₂ : IsMDS C₂ := by
    rw [isMDS_iff_of_ne_bot hne₂, Fintype.card_fin, hdim₂, hd₂]
    omega
  have hdual₁ : Submodule.hermitianDual q hq C₁ ≤ C₁ := by
    dsimp only [C₁]
    rw [hermitianDual_le_iff_disjoint_negQImage hq hr_ge (coprime_q_n hq_odd h5)
      hη_norm hδ hη hg₁_monic hg₁_dvd, hg₁_def]
    exact disjoint_negQImage_definingSetIII hq_odd h5 hq13 hs
  have hsub_Z : definingSet r n δ g₂ ⊆ definingSet r n δ g₁ := by
    rw [hg₁_def, hg₂_def]
    intro z hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp
      ((definingSetIII_eq_image hq_odd h5 (by omega) ht_le_half) ▸ hz)
    rw [Finset.mem_range] at hu
    rw [definingSetIII_eq_image hq_odd h5 (by omega) hs_le_half, Finset.mem_image]
    refine ⟨u + (s - t), Finset.mem_range.mpr (by omega), ?_⟩
    have hsub_s : (q + 1) * s ≤ (q ^ 2 + 1) / 2 := by
      rw [k_eq_one_add_mul hq_odd]
      exact le_trans (Nat.mul_le_mul_left (q + 1) hs_le_half) (by omega)
    have hmul1 : (q + 1) * t + (q + 1) * (s - t) = (q + 1) * s := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hts]
    have hmul2 : (q + 1) * (u + (s - t)) = (q + 1) * u + (q + 1) * (s - t) := Nat.mul_add _ _ _
    omega
  have hC₁_le_C₂ : C₁ ≤ C₂ :=
    (cyclicCodeOfGenPoly_le_iff_definingSet_subset (by omega) hδ hη hg₁_monic hg₁_dvd
      hg₂_monic hg₂_dvd).mpr hsub_Z
  have hdual₁_le_C₂ : Submodule.hermitianDual q hq C₁ ≤ C₂ := le_trans hdual₁ hC₁_le_C₂
  have hdual₁_lt_C₂ : Submodule.hermitianDual q hq C₁ < C₂ :=
    (hermitianDual_lt_iff_finrank q hq hdual₁_le_C₂).mpr (by omega)
  have hdual₂_lt_C₁ : Submodule.hermitianDual q hq C₂ < C₁ :=
    hermitianDual_swap_lt q hq hdual₁_lt_C₂
  exact ⟨η, g₁, g₂, hη_norm, hg₁_monic, hg₁_dvd, hg₂_monic, hg₂_dvd,
    hdim₁, hd₁, hmds₁, hdim₂, hd₂, hmds₂, hdual₂_lt_C₁⟩

private lemma exists_optimal_aqecc_III {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] [DecidableEq F]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {q s t : ℕ} (hq : Nat.card F = q ^ 2) (hq_odd : Odd q) (h5 : 5 ∣ q ^ 2 + 1) (hq13 : 13 ≤ q)
    (hs : s ≤ (q + 1) / 4) (hts : t ≤ s) :
    let n := (q ^ 2 + 1) / 5
    ∃ Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p)),
      IsAsymmetricQuantumCode α β n (n - 2 * (s + t + 1)) (2 * s + 2) (2 * t + 2) Q ∧
      IsOptimalAsymmetricQuantumCode n (n - 2 * (s + t + 1)) (2 * s + 2) (2 * t + 2) := by
  intro n
  obtain ⟨h5n, _⟩ := mul_n_eq_and_mul_k_eq hq_odd h5
  have h5n' : 5 * n = q ^ 2 + 1 := h5n
  have h4s : 4 * s ≤ q + 1 := by omega
  have hsum_lt_n : 2 * (s + t + 1) < n := by nlinarith [sq_nonneg (q - 5)]
  obtain ⟨_, g₁, g₂, _, _, _, _, _, hdim₁, hd₁, _, hdim₂, hd₂, _, hlt⟩ :=
    exists_mds_constacyclic_pair_III hq hq_odd h5 hq13 hs hts
  let C₁ := cyclicCodeOfGenPoly n g₁
  let C₂ := cyclicCodeOfGenPoly n g₂
  have hd₁_eq : (C₁ : Set (Fin n → F)).hammingMinDist = n - Module.finrank F C₁ + 1 := by
    rw [hd₁, hdim₁]
    omega
  have hd₂_eq : (C₂ : Set (Fin n → F)).hammingMinDist = n - Module.finrank F C₂ + 1 := by
    rw [hd₂, hdim₂]
    omega
  obtain ⟨hdz, hdx, hopt⟩ := hermitianCSS_mds_exact_parameters q hq hlt.le hd₂_eq hd₁_eq
  have hdz_val : asymDistZ q hq C₂ C₁ = 2 * s + 2 := by
    rw [hdz, hdim₁]
    omega
  have hdx_val : asymDistX q hq C₂ C₁ = 2 * t + 2 := by
    rw [hdx, hdim₂]
    omega
  have hk_val : Module.finrank F C₁ + Module.finrank F C₂ - n = n - 2 * (s + t + 1) := by
    rw [hdim₁, hdim₂]
    omega
  rw [hdz_val, hdx_val, hk_val] at hopt
  refine ⟨hermitianCSSCodeSubspace α β q hq C₂ C₁, ?_, hopt⟩
  have hcode := hermitianCSS_isAsymmetricQuantumCode hαβ hq hlt.le
  rwa [hdz_val, hdx_val, hk_val] at hcode

/-- **Theorem 4.14 (`main.tex:322`) and Remark (`main.tex:332`)**: for `q = 20 * m + 3` or
`q = 20 * m + 7` (`1 ≤ m`), `n = (q ^ 2 + 1) / 5`, and `0 ≤ t ≤ s ≤ (q + 1) / 4`, there exists an
optimal asymmetric quantum code `[[n, n - 2 * (s + t + 1), (2 * s + 2) / (2 * t + 2)]]_{q^2}`
attaining the asymmetric quantum Singleton bound. -/
theorem theorem_4_14 {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] [DecidableEq F]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {q s t : ℕ}
    (hq_form : (∃ m : ℕ, 1 ≤ m ∧ q = 20 * m + 3) ∨ (∃ m : ℕ, 1 ≤ m ∧ q = 20 * m + 7))
    (hq_odd : Odd q) (hq : Nat.card F = q ^ 2) (hs : s ≤ (q + 1) / 4) (hts : t ≤ s) :
    let n := (q ^ 2 + 1) / 5
    ∃ Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p)),
      IsAsymmetricQuantumCode α β n (n - 2 * (s + t + 1)) (2 * s + 2) (2 * t + 2) Q ∧
      IsOptimalAsymmetricQuantumCode n (n - 2 * (s + t + 1)) (2 * s + 2) (2 * t + 2) := by
  obtain ⟨_, h5, hq13⟩ := form_plus_props hq_form
  exact exists_optimal_aqecc_III hαβ hq hq_odd h5 hq13 hs hts

/-- **Theorem 4.15 (`main.tex:330`) and Remark (`main.tex:332`)**: for `q = 20 * m - 3` or
`q = 20 * m - 7` (`1 ≤ m`), `n = (q ^ 2 + 1) / 5`, and `0 ≤ t ≤ s ≤ (q - 1) / 4`, there exists an
optimal asymmetric quantum code `[[n, n - 2 * (s + t + 1), (2 * s + 2) / (2 * t + 2)]]_{q^2}`
attaining the asymmetric quantum Singleton bound. -/
theorem theorem_4_15 {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] [DecidableEq F]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {q s t : ℕ}
    (hq_form : (∃ m : ℕ, 1 ≤ m ∧ q = 20 * m - 3) ∨ (∃ m : ℕ, 1 ≤ m ∧ q = 20 * m - 7))
    (hq_odd : Odd q) (hq : Nat.card F = q ^ 2) (hs : s ≤ (q - 1) / 4) (hts : t ≤ s) :
    let n := (q ^ 2 + 1) / 5
    ∃ Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p)),
      IsAsymmetricQuantumCode α β n (n - 2 * (s + t + 1)) (2 * s + 2) (2 * t + 2) Q ∧
      IsOptimalAsymmetricQuantumCode n (n - 2 * (s + t + 1)) (2 * s + 2) (2 * t + 2) := by
  obtain ⟨_, h5, hq13⟩ := form_minus_props hq_form
  exact exists_optimal_aqecc_III hαβ hq hq_odd h5 hq13 (by omega) hts

end MainTheoremsIII

/-! ### 5. Explicit examples (Examples 4.16 and 4.17, Tables 5 and 6) -/

section ExamplesIII

/-- The 28 asymmetric quantum code parameter triples `(k, d_z, d_x)` for
`[[106, k, d_z / d_x]]_{529}` listed in Table 5 (`Example 4.16`, `main.tex:343-349`). -/
def table5Parameters : List (ℕ × ℕ × ℕ) :=
  [ (104, 2, 2), (102, 4, 2), (100, 6, 2), (98, 8, 2), (96, 10, 2), (94, 12, 2), (92, 14, 2),
    (100, 4, 4), (98, 6, 4), (96, 8, 4), (94, 10, 4), (92, 12, 4), (90, 14, 4), (96, 6, 6),
    (94, 8, 6), (92, 10, 6), (90, 12, 6), (88, 14, 6), (92, 8, 8), (90, 10, 8), (88, 12, 8),
    (86, 14, 8), (88, 10, 10), (86, 12, 10), (84, 14, 10), (84, 12, 12), (82, 14, 12),
    (80, 14, 14) ]

/-- Definitional characterization of `table5Parameters`. -/
theorem table5Parameters_def :
    table5Parameters =
      [ (104, 2, 2), (102, 4, 2), (100, 6, 2), (98, 8, 2), (96, 10, 2), (94, 12, 2), (92, 14, 2),
        (100, 4, 4), (98, 6, 4), (96, 8, 4), (94, 10, 4), (92, 12, 4), (90, 14, 4), (96, 6, 6),
        (94, 8, 6), (92, 10, 6), (90, 12, 6), (88, 14, 6), (92, 8, 8), (90, 10, 8), (88, 12, 8),
        (86, 14, 8), (88, 10, 10), (86, 12, 10), (84, 14, 10), (84, 12, 12), (82, 14, 12),
        (80, 14, 14) ] := by
  rfl

/-- **Example 4.16 and Table 5 (`main.tex:334-353`)**: for `q = 23` (`n = 106`, `q ^ 2 = 529`),
verifies the explicit defining sets `{265}` and
`{121, 145, 169, 193, 217, 241, 265, 289, 313, 337, 361, 385, 409}`, the classical MDS codes
`[106, 105, 2]_{529}` and `[106, 93, 14]_{529}`, the optimal `[[106, 92, 14 / 2]]_{529}` code, and
all 28 optimal asymmetric quantum code parameter triples in Table 5. -/
theorem example_4_16_table5 {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] [DecidableEq F]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    (hq : Nat.card F = 529) :
    definingSetIII 23 0 = {265} ∧
    definingSetIII 23 6 = {121, 145, 169, 193, 217, 241, 265, 289, 313, 337, 361, 385, 409} ∧
    (∃ (η : Fˣ) (g₁ g₂ : F[X]),
      (η : F) ^ 24 = 1 ∧
      g₁.Monic ∧ g₁ ∣ X ^ 106 - C (η : F) ∧
      g₂.Monic ∧ g₂ ∣ X ^ 106 - C (η : F) ∧
      Module.finrank F (cyclicCodeOfGenPoly 106 g₁) = 105 ∧
      (cyclicCodeOfGenPoly 106 g₁ : Set (Fin 106 → F)).hammingMinDist = 2 ∧
      IsMDS (cyclicCodeOfGenPoly 106 g₁) ∧
      Module.finrank F (cyclicCodeOfGenPoly 106 g₂) = 93 ∧
      (cyclicCodeOfGenPoly 106 g₂ : Set (Fin 106 → F)).hammingMinDist = 14 ∧
      IsMDS (cyclicCodeOfGenPoly 106 g₂)) ∧
    (∃ Q : Submodule ℂ (EuclideanSpace ℂ (Fin 106 → I → ZMod p)),
      IsAsymmetricQuantumCode α β 106 92 14 2 Q ∧
      IsOptimalAsymmetricQuantumCode 106 92 14 2) ∧
    (∀ s t : ℕ, s ≤ 6 → t ≤ s →
      ∃ Q : Submodule ℂ (EuclideanSpace ℂ (Fin 106 → I → ZMod p)),
        IsAsymmetricQuantumCode α β 106 (106 - 2 * (s + t + 1)) (2 * s + 2) (2 * t + 2) Q ∧
        IsOptimalAsymmetricQuantumCode 106 (106 - 2 * (s + t + 1)) (2 * s + 2) (2 * t + 2)) ∧
    table5Parameters.length = 28 ∧
    ∀ param ∈ table5Parameters,
      ∃ Q : Submodule ℂ (EuclideanSpace ℂ (Fin 106 → I → ZMod p)),
        IsAsymmetricQuantumCode α β 106 param.1 param.2.1 param.2.2 Q ∧
        IsOptimalAsymmetricQuantumCode 106 param.1 param.2.1 param.2.2 := by
  have hq23 : Nat.card F = 23 ^ 2 := by norm_num [hq]
  have hform23 : (∃ m : ℕ, 1 ≤ m ∧ (23 : ℕ) = 20 * m + 3) ∨
      (∃ m : ℕ, 1 ≤ m ∧ (23 : ℕ) = 20 * m + 7) := Or.inl ⟨1, le_rfl, rfl⟩
  have hodd23 : Odd (23 : ℕ) := ⟨11, rfl⟩
  have h5_23 : 5 ∣ (23 : ℕ) ^ 2 + 1 := ⟨106, rfl⟩
  have hdef23_0 : definingSetIII 23 0 = {265} := by
    rw [definingSetIII_eq_image hodd23 h5_23 (by decide) (by decide)]
    decide
  have hdef23_6 : definingSetIII 23 6 =
      {121, 145, 169, 193, 217, 241, 265, 289, 313, 337, 361, 385, 409} := by
    rw [definingSetIII_eq_image hodd23 h5_23 (by decide) (by decide)]
    decide
  have hall : ∀ s t : ℕ, s ≤ 6 → t ≤ s →
      ∃ Q : Submodule ℂ (EuclideanSpace ℂ (Fin 106 → I → ZMod p)),
        IsAsymmetricQuantumCode α β 106 (106 - 2 * (s + t + 1)) (2 * s + 2) (2 * t + 2) Q ∧
        IsOptimalAsymmetricQuantumCode 106 (106 - 2 * (s + t + 1)) (2 * s + 2) (2 * t + 2) := by
    intro s t hs hts
    simpa using theorem_4_14 hαβ hform23 hodd23 hq23 hs hts
  refine ⟨hdef23_0, hdef23_6, ?_, hall 6 0 (by decide) (by decide), hall, by decide, ?_⟩
  · obtain ⟨η, g₂, g₁, hη, hg₂_m, hg₂_d, hg₁_m, hg₁_d, hdim₂, hd₂, hmds₂, hdim₁, hd₁, hmds₁, _⟩ :=
      exists_mds_constacyclic_pair_III hq23 hodd23 h5_23 (by decide) (s := 6) (t := 0)
        (by decide) (by decide)
    exact ⟨η, g₁, g₂, hη, hg₁_m, hg₁_d, hg₂_m, hg₂_d, hdim₁, hd₁, hmds₁, hdim₂, hd₂, hmds₂⟩
  · intro param hparam
    have hex : ∃ s ≤ 6, ∃ t ≤ s,
        param = (106 - 2 * (s + t + 1), 2 * s + 2, 2 * t + 2) := by
      revert param hparam
      decide
    obtain ⟨s, hs, t, hts, rfl⟩ := hex
    exact hall s t hs hts

/-- The 15 asymmetric quantum code parameter triples `(k, d_z, d_x)` for
`[[58, k, d_z / d_x]]_{289}` listed in Table 6 (`Example 4.17`, `main.tex:364-368`). -/
def table6Parameters : List (ℕ × ℕ × ℕ) :=
  [ (56, 2, 2), (54, 4, 2), (52, 6, 2), (50, 8, 2), (48, 10, 2),
    (52, 4, 4), (50, 6, 4), (48, 8, 4), (46, 10, 4), (48, 6, 6),
    (46, 8, 6), (44, 10, 6), (44, 8, 8), (42, 10, 8), (40, 10, 10) ]

/-- Definitional characterization of `table6Parameters`. -/
theorem table6Parameters_def :
    table6Parameters =
      [ (56, 2, 2), (54, 4, 2), (52, 6, 2), (50, 8, 2), (48, 10, 2),
        (52, 4, 4), (50, 6, 4), (48, 8, 4), (46, 10, 4), (48, 6, 6),
        (46, 8, 6), (44, 10, 6), (44, 8, 8), (42, 10, 8), (40, 10, 10) ] := by
  rfl

/-- **Example 4.17 and Table 6 (`main.tex:355-372`)**: for `q = 17` (`n = 58`, `q ^ 2 = 289`),
verifies the explicit defining sets `{145}` and
`{73, 91, 109, 127, 145, 163, 181, 199, 217}`, the classical MDS codes `[58, 57, 2]_{289}` and
`[58, 49, 10]_{289}`, the optimal `[[58, 48, 10 / 2]]_{289}` code, and all 15 optimal asymmetric
quantum code parameter triples in Table 6. -/
theorem example_4_17_table6 {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] [DecidableEq F]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    (hq : Nat.card F = 289) :
    definingSetIII 17 0 = {145} ∧
    definingSetIII 17 4 = {73, 91, 109, 127, 145, 163, 181, 199, 217} ∧
    (∃ (η : Fˣ) (g₁ g₂ : F[X]),
      (η : F) ^ 18 = 1 ∧
      g₁.Monic ∧ g₁ ∣ X ^ 58 - C (η : F) ∧
      g₂.Monic ∧ g₂ ∣ X ^ 58 - C (η : F) ∧
      Module.finrank F (cyclicCodeOfGenPoly 58 g₁) = 57 ∧
      (cyclicCodeOfGenPoly 58 g₁ : Set (Fin 58 → F)).hammingMinDist = 2 ∧
      IsMDS (cyclicCodeOfGenPoly 58 g₁) ∧
      Module.finrank F (cyclicCodeOfGenPoly 58 g₂) = 49 ∧
      (cyclicCodeOfGenPoly 58 g₂ : Set (Fin 58 → F)).hammingMinDist = 10 ∧
      IsMDS (cyclicCodeOfGenPoly 58 g₂)) ∧
    (∃ Q : Submodule ℂ (EuclideanSpace ℂ (Fin 58 → I → ZMod p)),
      IsAsymmetricQuantumCode α β 58 48 10 2 Q ∧
      IsOptimalAsymmetricQuantumCode 58 48 10 2) ∧
    (∀ s t : ℕ, s ≤ 4 → t ≤ s →
      ∃ Q : Submodule ℂ (EuclideanSpace ℂ (Fin 58 → I → ZMod p)),
        IsAsymmetricQuantumCode α β 58 (58 - 2 * (s + t + 1)) (2 * s + 2) (2 * t + 2) Q ∧
        IsOptimalAsymmetricQuantumCode 58 (58 - 2 * (s + t + 1)) (2 * s + 2) (2 * t + 2)) ∧
    table6Parameters.length = 15 ∧
    ∀ param ∈ table6Parameters,
      ∃ Q : Submodule ℂ (EuclideanSpace ℂ (Fin 58 → I → ZMod p)),
        IsAsymmetricQuantumCode α β 58 param.1 param.2.1 param.2.2 Q ∧
        IsOptimalAsymmetricQuantumCode 58 param.1 param.2.1 param.2.2 := by
  have hq17 : Nat.card F = 17 ^ 2 := by norm_num [hq]
  have hform17 : (∃ m : ℕ, 1 ≤ m ∧ (17 : ℕ) = 20 * m - 3) ∨
      (∃ m : ℕ, 1 ≤ m ∧ (17 : ℕ) = 20 * m - 7) := Or.inl ⟨1, le_rfl, rfl⟩
  have hodd17 : Odd (17 : ℕ) := ⟨8, rfl⟩
  have h5_17 : 5 ∣ (17 : ℕ) ^ 2 + 1 := ⟨58, rfl⟩
  have hdef17_0 : definingSetIII 17 0 = {145} := by
    rw [definingSetIII_eq_image hodd17 h5_17 (by decide) (by decide)]; decide
  have hdef17_4 : definingSetIII 17 4 = {73, 91, 109, 127, 145, 163, 181, 199, 217} := by
    rw [definingSetIII_eq_image hodd17 h5_17 (by decide) (by decide)]; decide
  have hall : ∀ s t : ℕ, s ≤ 4 → t ≤ s →
      ∃ Q : Submodule ℂ (EuclideanSpace ℂ (Fin 58 → I → ZMod p)),
        IsAsymmetricQuantumCode α β 58 (58 - 2 * (s + t + 1)) (2 * s + 2) (2 * t + 2) Q ∧
        IsOptimalAsymmetricQuantumCode 58 (58 - 2 * (s + t + 1)) (2 * s + 2) (2 * t + 2) :=
    fun s t hs hts ↦ by simpa using theorem_4_15 hαβ hform17 hodd17 hq17 hs hts
  refine ⟨hdef17_0, hdef17_4, ?_, hall 4 0 (by decide) (by decide), hall, by decide, ?_⟩
  · obtain ⟨η, g₂, g₁, hη, hg₂_m, hg₂_d, hg₁_m, hg₁_d, hdim₂, hd₂, hmds₂, hdim₁, hd₁, hmds₁, _⟩ :=
      exists_mds_constacyclic_pair_III hq17 hodd17 h5_17 (by decide) (s := 4) (t := 0)
        (by decide) (by decide)
    exact ⟨η, g₁, g₂, hη, hg₁_m, hg₁_d, hg₂_m, hg₂_d, hdim₁, hd₁, hmds₁, hdim₂, hd₂, hmds₂⟩
  · intro param hparam
    have hex : ∃ s ≤ 4, ∃ t ≤ s, param = (58 - 2 * (s + t + 1), 2 * s + 2, 2 * t + 2) := by
      revert param hparam; decide
    obtain ⟨s, hs, t, hts, rfl⟩ := hex
    exact hall s t hs hts

end ExamplesIII

end Papers.arxiv_1403_7755
