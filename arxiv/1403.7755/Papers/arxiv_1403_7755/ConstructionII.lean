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

public import Papers.arxiv_1403_7755.AsymmetricQuantumCSS
public import Papers.arxiv_1403_7755.ConstacyclicHermitian

/-!
# Construction II: Optimal Asymmetric Quantum Codes from Negacyclic Codes

This module formalizes Section 4.2 (`main.tex:245-309`) of Liqi Wang and Shixin Zhu, *On the
Construction of Optimal Asymmetric Quantum Codes* (`arXiv:1403.7755v1`), constructing two infinite
families of optimal `q ^ 2`-ary asymmetric quantum codes from negacyclic codes (`η = -1`, `r = 2`)
over `𝔽_{q^2}`:

1. **Negacyclic defining sets `definingSetII` (`main.tex:248-250`)**:
   `definingSetII δ₀ = {1 + 2 * i | 0 ≤ i < δ₀}` (`= ⋃_{j=1}^{δ₀} C_{2j-1}`), where each
   `q ^ 2`-cyclotomic coset modulo `2 * n` is a singleton `{2 * j - 1}` whenever
   `2 * n ∣ q ^ 2 - 1`.
2. **First negacyclic family (`Lemma 4.6` and `Theorem 4.7`, `main.tex:250-256`)**:
   for odd `q`, an odd divisor `l ∣ q - 1`, length `n = l * (q + 1)`, and
   `1 ≤ t ≤ s ≤ (q - 1) / 2 + l`, negacyclic codes with defining sets `definingSetII s` and
   `definingSetII t` contain their Hermitian duals (`lemma_4_6`) and produce optimal asymmetric
   quantum codes with parameters `[[n, n - s - t, (s + 1) / (t + 1)]]_{q^2}` (`theorem_4_7`).
3. **Second negacyclic family (`Lemma 4.8`, `Theorem 4.9`, and `Remark`, `main.tex:258-266`)**:
   for `q ≡ 1 (mod 4)`, an odd divisor `l ∣ q - 1`, length `n = 2 * l * (q + 1)`, and
   `1 ≤ t ≤ s ≤ (q - 1) / 2 + 2 * l`, negacyclic codes with defining sets `definingSetII s` and
   `definingSetII t` contain their Hermitian duals (`lemma_4_8`) and produce optimal asymmetric
   quantum codes with parameters `[[n, n - s - t, (s + 1) / (t + 1)]]_{q^2}` attaining the
   asymmetric quantum Singleton bound `k + d_z + d_x = n + 2` (`theorem_4_9`).
4. **Concrete parameter tables (`Example 4.10` / Table 3 and `Example 4.11` / Table 4,
   `main.tex:268-308`)**:
   full verification of all 21 optimal parameter triples in Table 3 (`q = 7, l = 3, n = 24`) and all
   21 optimal parameter triples in Table 4 (`q = 9, l = 1, n = 20`).

## Main declarations

* `Papers.«arxiv-1403.7755».definingSetII`: odd-exponent defining set `{1 + 2 * i | 0 ≤ i < δ₀}`.
* `Papers.«arxiv-1403.7755».lemma_4_6`: Hermitian dual containment for `n = l * (q + 1)`
  (`Lemma 4.6`).
* `Papers.«arxiv-1403.7755».theorem_4_7`: optimal
  `[[l * (q + 1), n - s - t, (s + 1) / (t + 1)]]_{q^2}` asymmetric quantum codes (`Theorem 4.7`).
* `Papers.«arxiv-1403.7755».lemma_4_8`: Hermitian dual containment for `n = 2 * l * (q + 1)` with
  `q ≡ 1 (mod 4)` (`Lemma 4.8`).
* `Papers.«arxiv-1403.7755».theorem_4_9`: optimal
  `[[2 * l * (q + 1), n - s - t, (s + 1) / (t + 1)]]_{q^2}` asymmetric quantum codes
  (`Theorem 4.9` and `Remark`).
* `Papers.«arxiv-1403.7755».table3Parameters`, `Papers.«arxiv-1403.7755».example_4_10_table3`:
  all 21 optimal codes in Table 3 (`Example 4.10`).
* `Papers.«arxiv-1403.7755».table4Parameters`, `Papers.«arxiv-1403.7755».example_4_11_table4`:
  all 21 optimal codes in Table 4 (`Example 4.11`).

## Source correspondence

* `main.tex` (`arXiv:1403.7755v1`), Section 4.2:
  * Defining set `Z = ⋃_{j=1}^δ C_{2j-1}` (`main.tex:248-250`): `definingSetII`.
  * Lemma 4.6 (`main.tex:250`): `lemma_4_6`.
  * Theorem 4.7 (`main.tex:252-256`): `theorem_4_7`.
  * Lemma 4.8 (`main.tex:258`): `lemma_4_8`.
  * Theorem 4.9 and Remark (`main.tex:260-266`): `theorem_4_9`.
  * Example 4.10 and Table 3 (`main.tex:268-287`): `table3Parameters`, `example_4_10_table3`.
  * Example 4.11 and Table 4 (`main.tex:289-308`): `table4Parameters`, `example_4_11_table4`.
  * Note: `theorem_4_9` uses the theorem's valid bound `s ≤ (q - 1) / 2 + 2 * l`
    (`main.tex:258, 260, 262`) rather than the misprinted `s ≤ (q - 1) / 2 + l` in `main.tex:264`;
    see `Papers/arxiv-1403.7755/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1403_7755

open Polynomial TauCeti InformationTheory.Coding

/-! ### 1. Defining set `definingSetII` and negacyclic arithmetic helpers -/

section NegacyclicHelpers

/-- Defining set `Z = {1 + 2 * i | 0 ≤ i < δ₀}` (`= ⋃_{j=1}^{δ₀} {2 * j - 1}`) for negacyclic
codes in Construction II (`main.tex:250, 258`). -/
def definingSetII (δ₀ : ℕ) : Finset ℕ :=
  (Finset.range δ₀).image (fun i ↦ 1 + 2 * i)

/-- Definitional characterization of `definingSetII`. -/
theorem definingSetII_def (δ₀ : ℕ) :
    definingSetII δ₀ = (Finset.range δ₀).image (fun i ↦ 1 + 2 * i) := by
  rfl

/-- Membership in `definingSetII δ₀`. -/
@[simp]
theorem mem_definingSetII {δ₀ j : ℕ} :
    j ∈ definingSetII δ₀ ↔ ∃ i < δ₀, 1 + 2 * i = j := by
  simp [definingSetII]

/-- Cardinality of `definingSetII δ₀` equals `δ₀`. -/
@[simp]
theorem card_definingSetII (δ₀ : ℕ) :
    (definingSetII δ₀).card = δ₀ := by
  rw [definingSetII, Finset.card_image_of_injective]
  · exact Finset.card_range δ₀
  · intro i₁ i₂ h
    dsimp only at h
    omega

/-- Monotonicity of `definingSetII`. -/
theorem definingSetII_mono {δ₁ δ₂ : ℕ} (h : δ₁ ≤ δ₂) :
    definingSetII δ₁ ⊆ definingSetII δ₂ := by
  intro j hj
  obtain ⟨i, hi, rfl⟩ := mem_definingSetII.mp hj
  exact mem_definingSetII.mpr ⟨i, lt_of_lt_of_le hi h, rfl⟩

/-- For `δ₀ ≤ n`, `definingSetII δ₀` is contained in `omegaFinset 2 n`. -/
theorem definingSetII_subset_omegaFinset {n δ₀ : ℕ} (hδ₀ : δ₀ ≤ n) :
    definingSetII δ₀ ⊆ omegaFinset 2 n := by
  intro j hj
  obtain ⟨i, hi, rfl⟩ := mem_definingSetII.mp hj
  exact mem_omegaFinset.mpr ⟨i, lt_of_lt_of_le hi hδ₀, by ring⟩

private lemma coprime_of_two_mul_dvd_sq_sub_one {q n : ℕ} (hq1 : 1 ≤ q)
    (hdvd : 2 * n ∣ q ^ 2 - 1) :
    Nat.Coprime q n := by
  refine Nat.coprime_of_dvd' fun p _ hpq hpn ↦ ?_
  have hpn2 : p ∣ q ^ 2 - 1 := dvd_trans hpn (dvd_trans (dvd_mul_left n 2) hdvd)
  have hpq2 : p ∣ q ^ 2 := dvd_pow hpq two_ne_zero
  have hle : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q hq1
  have hsub : q ^ 2 - (q ^ 2 - 1) = 1 := Nat.sub_sub_self hle
  rw [← hsub]
  exact Nat.dvd_sub hpq2 hpn2

private lemma neg_one_pow_succ_eq_one {F : Type*} [Ring F] {q : ℕ} (hq_odd : Odd q) :
    ((-1 : F) ^ (q + 1)) = 1 := by
  obtain ⟨m, rfl⟩ := hq_odd
  have hexp : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
  rw [hexp, pow_mul]
  norm_num

private lemma cyclotomicCoset_eq_singleton_of_two_mul_dvd {q n j : ℕ}
    (hq1 : 1 ≤ q) (hj : j < 2 * n) (hdvd : 2 * n ∣ q ^ 2 - 1) :
    cyclotomicCoset q (2 * n) j = {j} := by
  refine cyclotomicCoset_eq_singleton_of_fixed hj ?_
  have hq_pos : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q hq1
  obtain ⟨c, hc⟩ := hdvd
  have hsplit : j * q ^ 2 = j + (2 * n) * (j * c) := by
    calc j * q ^ 2 = j * (1 + (q ^ 2 - 1)) := by rw [Nat.add_sub_cancel' hq_pos]
      _ = j + (2 * n) * (j * c) := by rw [hc]; ring
  rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

private lemma exists_primitiveRoot_two_mul_pow_eq_neg_one {F : Type*} [Field F] [Finite F]
    {q n : ℕ} (hq : Nat.card F = q ^ 2) (hn : 0 < n) (hdvd : 2 * n ∣ q ^ 2 - 1) :
    ∃ δ : F, IsPrimitiveRoot δ (2 * n) ∧ δ ^ n = (-1 : F) := by
  classical
  let _ := Fintype.ofFinite F
  have hq1 : 1 < q := FiniteField.one_lt_of_natCard_eq_sq hq
  have hq_sq1 : 1 < q ^ 2 := one_lt_pow₀ hq1 two_ne_zero
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hu_ord : orderOf u = q ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card, Fintype.card_units,
      ← Nat.card_eq_fintype_card, hq]
  have hu_prim_u : IsPrimitiveRoot u (q ^ 2 - 1) := hu_ord ▸ IsPrimitiveRoot.orderOf u
  have hu_prim : IsPrimitiveRoot (u : F) (q ^ 2 - 1) :=
    IsPrimitiveRoot.coe_units_iff.mpr hu_prim_u
  obtain ⟨c, hc⟩ := hdvd
  have hc_pos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with rfl | hc_pos
    · omega
    · exact hc_pos
  have hu_prim' : IsPrimitiveRoot (u : F) (c * (2 * n)) := by
    rw [mul_comm, ← hc]
    exact hu_prim
  let δ : F := (u : F) ^ c
  have hδ : IsPrimitiveRoot δ (2 * n) :=
    hu_prim'.pow (Nat.mul_pos hc_pos (by omega)) rfl
  refine ⟨δ, hδ, ?_⟩
  have hsq : (δ ^ n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm n 2]
    exact hδ.pow_eq_one
  have hfac : (δ ^ n - 1) * (δ ^ n + 1) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hfac with hsub | hadd
  · exfalso
    have h1 : δ ^ n = 1 := sub_eq_zero.mp hsub
    have hdvd_n : 2 * n ∣ n := hδ.dvd_of_pow_eq_one n h1
    have hle := Nat.le_of_dvd hn hdvd_n
    omega
  · exact eq_neg_of_add_eq_zero_left hadd

private lemma two_mul_dvd_sq_sub_one_of_odd_dvd {q l : ℕ}
    (hq_odd : Odd q) (hl_odd : Odd l) (hl_dvd : l ∣ q - 1) :
    2 * (l * (q + 1)) ∣ q ^ 2 - 1 := by
  have h2_dvd : 2 ∣ q - 1 := by
    obtain ⟨m, rfl⟩ := hq_odd
    exact ⟨m, by omega⟩
  have hcop : Nat.Coprime 2 l := (hl_odd.coprime_two_right).symm
  have h2l_dvd : 2 * l ∣ q - 1 := hcop.mul_dvd_of_dvd_of_dvd h2_dvd hl_dvd
  have hmul_sq : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    simpa [one_pow, mul_comm] using Nat.sq_sub_sq q 1
  have heq : 2 * (l * (q + 1)) = (2 * l) * (q + 1) := by ring
  rw [heq, hmul_sq]
  exact Nat.mul_dvd_mul_right h2l_dvd (q + 1)

private lemma four_mul_dvd_sq_sub_one_of_mod_four {q l : ℕ}
    (hq_mod4 : q % 4 = 1) (hl_odd : Odd l) (hl_dvd : l ∣ q - 1) :
    2 * (2 * l * (q + 1)) ∣ q ^ 2 - 1 := by
  have h4_dvd : 4 ∣ q - 1 := ⟨(q - 1) / 4, by omega⟩
  have hcop : Nat.Coprime 4 l := by
    have h2 : Nat.Coprime 2 l := (hl_odd.coprime_two_right).symm
    simpa using h2.pow_left 2
  have h4l_dvd : 4 * l ∣ q - 1 := hcop.mul_dvd_of_dvd_of_dvd h4_dvd hl_dvd
  have hmul_sq : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    simpa [one_pow, mul_comm] using Nat.sq_sub_sq q 1
  have heq : 2 * (2 * l * (q + 1)) = (4 * l) * (q + 1) := by ring
  rw [heq, hmul_sq]
  exact Nat.mul_dvd_mul_right h4l_dvd (q + 1)

end NegacyclicHelpers

/-! ### 2. Lemma 4.6 and Lemma 4.8 (Hermitian dual containment) -/

section DualContainment

private lemma negacyclic_no_collision_odd {a l k i j : ℕ}
    (hl : 1 ≤ l) (ha : 1 ≤ a) (hk : 1 ≤ k)
    (hi : i + 1 ≤ (a + 1) * l) (hj : j + 1 ≤ (a + 1) * l)
    (heq : (1 + 2 * j) + (2 * a * l + 1) * (1 + 2 * i) =
      (2 * l * (2 * a * l + 2)) * k) : False := by
  have hiZ : (i : ℤ) ≤ (a : ℤ) * (l : ℤ) + (l : ℤ) - 1 := by
    zify at hi
    linarith
  have hjZ : (j : ℤ) ≤ (a : ℤ) * (l : ℤ) + (l : ℤ) - 1 := by
    zify at hj
    linarith
  have haZ : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
  have hlZ : (1 : ℤ) ≤ (l : ℤ) := by exact_mod_cast hl
  have hkZ : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  have heqZ : (1 + 2 * (j : ℤ)) + (2 * (a : ℤ) * (l : ℤ) + 1) * (1 + 2 * (i : ℤ)) =
      (2 * (l : ℤ) * (2 * (a : ℤ) * (l : ℤ) + 2)) * (k : ℤ) := by
    exact_mod_cast heq
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = (a : ℤ) * (l : ℤ) + 1 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = 2 * (k : ℤ) * (l : ℤ) - 1 - 2 * (i : ℤ) := ⟨_, rfl⟩
  have hdiff : (j : ℤ) - (i : ℤ) = d * m := by
    have h1 : 2 * ((j : ℤ) - (i : ℤ)) = 2 * (d * m) := by
      rw [hm, hd]
      linear_combination heqZ
    linarith
  have hm_ge : (2 : ℤ) ≤ m := by nlinarith
  have hd_odd : d % 2 ≠ 0 := by
    have : d = 2 * ((k : ℤ) * (l : ℤ) - (i : ℤ)) - 1 := by linarith
    omega
  by_cases hd_pos : 1 ≤ d
  · by_cases hd1 : d = 1
    · have hi_eq : (i : ℤ) = (k : ℤ) * (l : ℤ) - 1 := by linarith
      have hkl_ge : (l : ℤ) ≤ (k : ℤ) * (l : ℤ) := by nlinarith
      rw [hd1, one_mul, hm] at hdiff
      linarith
    · have hd3 : 3 ≤ d := by omega
      have hdm : 3 * m ≤ d * m := by nlinarith
      nlinarith
  · have hd_neg : d ≤ -1 := by omega
    by_cases hdm1 : d = -1
    · have hi_eq : (i : ℤ) = (k : ℤ) * (l : ℤ) := by linarith
      have hj_eq : (j : ℤ) = ((k : ℤ) - (a : ℤ)) * (l : ℤ) - 1 := by
        rw [hdm1] at hdiff
        linarith
      have hka_pos : 1 ≤ (k : ℤ) - (a : ℤ) := by
        by_contra hle0
        have : ((k : ℤ) - (a : ℤ)) * (l : ℤ) ≤ 0 := by nlinarith
        linarith
      nlinarith
    · have hdm3 : d ≤ -3 := by omega
      have hdm : d * m ≤ -3 * m := by nlinarith
      nlinarith

private lemma negacyclic_no_collision_mod_four {a l k i j : ℕ}
    (hl : 1 ≤ l) (ha : 1 ≤ a) (hk : 1 ≤ k)
    (hi : i + 1 ≤ 2 * (a + 1) * l) (hj : j + 1 ≤ 2 * (a + 1) * l)
    (heq : (1 + 2 * j) + (4 * a * l + 1) * (1 + 2 * i) =
      (2 * (2 * l * (4 * a * l + 2))) * k) : False := by
  have hiZ : (i : ℤ) ≤ 2 * (a : ℤ) * (l : ℤ) + 2 * (l : ℤ) - 1 := by
    zify at hi
    linarith
  have hjZ : (j : ℤ) ≤ 2 * (a : ℤ) * (l : ℤ) + 2 * (l : ℤ) - 1 := by
    zify at hj
    linarith
  have haZ : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
  have hlZ : (1 : ℤ) ≤ (l : ℤ) := by exact_mod_cast hl
  have hkZ : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  have heqZ : (1 + 2 * (j : ℤ)) + (4 * (a : ℤ) * (l : ℤ) + 1) * (1 + 2 * (i : ℤ)) =
      (2 * (2 * (l : ℤ) * (4 * (a : ℤ) * (l : ℤ) + 2))) * (k : ℤ) := by
    exact_mod_cast heq
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = 2 * (a : ℤ) * (l : ℤ) + 1 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = 4 * (k : ℤ) * (l : ℤ) - 1 - 2 * (i : ℤ) := ⟨_, rfl⟩
  have hdiff : (j : ℤ) - (i : ℤ) = d * m := by
    have h1 : 2 * ((j : ℤ) - (i : ℤ)) = 2 * (d * m) := by
      rw [hm, hd]
      linear_combination heqZ
    linarith
  have hm_ge : (3 : ℤ) ≤ m := by nlinarith
  have hd_odd : d % 2 ≠ 0 := by
    have : d = 2 * (2 * (k : ℤ) * (l : ℤ) - (i : ℤ)) - 1 := by linarith
    omega
  by_cases hd_pos : 1 ≤ d
  · by_cases hd1 : d = 1
    · have hi_eq : (i : ℤ) = 2 * (k : ℤ) * (l : ℤ) - 1 := by linarith
      have hkl_ge : 2 * (l : ℤ) ≤ 2 * (k : ℤ) * (l : ℤ) := by nlinarith
      rw [hd1, one_mul, hm] at hdiff
      linarith
    · have hd3 : 3 ≤ d := by omega
      have hdm : 3 * m ≤ d * m := by nlinarith
      nlinarith
  · have hd_neg : d ≤ -1 := by omega
    by_cases hdm1 : d = -1
    · have hi_eq : (i : ℤ) = 2 * (k : ℤ) * (l : ℤ) := by linarith
      have hj_eq : (j : ℤ) = 2 * ((k : ℤ) - (a : ℤ)) * (l : ℤ) - 1 := by
        rw [hdm1] at hdiff
        linarith
      have hka_pos : 1 ≤ (k : ℤ) - (a : ℤ) := by
        by_contra hle0
        have : 2 * ((k : ℤ) - (a : ℤ)) * (l : ℤ) ≤ 0 := by nlinarith
        linarith
      nlinarith
    · have hdm3 : d ≤ -3 := by omega
      have hdm : d * m ≤ -3 * m := by nlinarith
      nlinarith

variable {F : Type*} [Field F] [Finite F]

/-- **Lemma 4.6 (`main.tex:250`)**: for odd `q`, an odd divisor `l ∣ q - 1`, `n = l * (q + 1)`, and
`1 ≤ δ₀ ≤ (q - 1) / 2 + l`, any `q ^ 2`-ary negacyclic code `C = cyclicCodeOfGenPoly n g` with
defining set `definingSet 2 n δ g = definingSetII δ₀` contains its Hermitian dual
`Submodule.hermitianDual q hq C ≤ C`. -/
theorem lemma_4_6 {q l n δ₀ : ℕ} (hq : Nat.card F = q ^ 2) (hq_odd : Odd q)
    (hl_odd : Odd l) (hl_dvd : l ∣ q - 1) (hn_eq : n = l * (q + 1))
    (_hδ₀_pos : 1 ≤ δ₀) (hδ₀_le : δ₀ ≤ (q - 1) / 2 + l)
    {δ : F} (hδ : IsPrimitiveRoot δ (2 * n)) (hδ_pow : δ ^ n = (-1 : F))
    {g : F[X]} (hg_monic : g.Monic) (hg_dvd : g ∣ X ^ n - C (-1 : F))
    (hg_def : definingSet 2 n δ g = definingSetII δ₀) :
    Submodule.hermitianDual q hq (cyclicCodeOfGenPoly n g) ≤ cyclicCodeOfGenPoly n g := by
  have hq1 : 1 < q := FiniteField.one_lt_of_natCard_eq_sq hq
  have hl_pos : 1 ≤ l := by
    obtain ⟨m, rfl⟩ := hl_odd
    omega
  have hn_pos : 0 < n := by
    rw [hn_eq]
    exact Nat.mul_pos hl_pos (by omega)
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hdvd_sq : 2 * n ∣ q ^ 2 - 1 := by
    rw [hn_eq]
    exact two_mul_dvd_sq_sub_one_of_odd_dvd hq_odd hl_odd hl_dvd
  have hcop_n : Nat.Coprime q n := coprime_of_two_mul_dvd_sq_sub_one hq1.le hdvd_sq
  have hneg1_norm : (((-1 : Fˣ) : F) ^ (q + 1)) = 1 := neg_one_pow_succ_eq_one hq_odd
  have hδ_eta : δ ^ n = algebraMap F F ((-1 : Fˣ) : F) := by
    simpa using hδ_pow
  have hg_dvd' : g ∣ X ^ n - C ((-1 : Fˣ) : F) := by
    simpa using hg_dvd
  rw [hermitianDual_le_iff_disjoint_negQImage hq (le_refl 2) hcop_n hneg1_norm hδ hδ_eta
    hg_monic hg_dvd', hg_def, Finset.disjoint_left]
  intro w hw_j hw_img
  obtain ⟨j, hj_lt, rfl⟩ := mem_definingSetII.mp hw_j
  obtain ⟨z, hz_i, hneg_eq⟩ := Finset.mem_image.mp hw_img
  obtain ⟨i, hi_lt, rfl⟩ := mem_definingSetII.mp hz_i
  obtain ⟨_, hmod0⟩ := negQMod_lt_and_add_mod (q := q) (z := 1 + 2 * i) (by omega : 0 < 2 * n)
  rw [hneg_eq] at hmod0
  obtain ⟨k, hk_eq⟩ := Nat.dvd_of_mod_eq_zero hmod0
  have hk_pos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · omega
    · exact hk_pos
  have h2l_dvd : 2 * l ∣ q - 1 := by
    have h2_dvd : 2 ∣ q - 1 := by
      obtain ⟨m, rfl⟩ := hq_odd
      exact ⟨m, by omega⟩
    exact ((hl_odd.coprime_two_right).symm).mul_dvd_of_dvd_of_dvd h2_dvd hl_dvd
  obtain ⟨a, ha_eq⟩ := h2l_dvd
  have ha_pos : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with rfl | ha_pos
    · omega
    · exact ha_pos
  have hdiv : (q - 1) / 2 = a * l := by
    have ha_eq' : q - 1 = 2 * (a * l) := by linarith [ha_eq]
    rw [ha_eq']
    exact Nat.mul_div_cancel_left (a * l) (by omega)
  have hbound_al : δ₀ ≤ (a + 1) * l := by
    have : (a + 1) * l = a * l + l := by ring
    omega
  have hq_nat : q = 2 * a * l + 1 := by
    have : q - 1 = 2 * a * l := by linarith [ha_eq]
    omega
  have hmain : (1 + 2 * j) + (2 * a * l + 1) * (1 + 2 * i) =
      (2 * l * (2 * a * l + 2)) * k := by
    have hn_nat : 2 * n = 2 * l * (2 * a * l + 2) := by
      rw [hn_eq, hq_nat]
      ring
    rw [← hq_nat, ← hn_nat]
    exact hk_eq
  exact negacyclic_no_collision_odd hl_pos ha_pos hk_pos
    (by omega) (by omega) hmain

/-- **Lemma 4.8 (`main.tex:258`)**: for `q ≡ 1 (mod 4)`, an odd divisor `l ∣ q - 1`,
`n = 2 * l * (q + 1)`, and `1 ≤ δ₀ ≤ (q - 1) / 2 + 2 * l`, any `q ^ 2`-ary negacyclic code
`C = cyclicCodeOfGenPoly n g` with defining set `definingSet 2 n δ g = definingSetII δ₀` contains
its Hermitian dual `Submodule.hermitianDual q hq C ≤ C`. -/
theorem lemma_4_8 {q l n δ₀ : ℕ} (hq : Nat.card F = q ^ 2) (hq_mod4 : q % 4 = 1)
    (hl_odd : Odd l) (hl_dvd : l ∣ q - 1) (hn_eq : n = 2 * l * (q + 1))
    (_hδ₀_pos : 1 ≤ δ₀) (hδ₀_le : δ₀ ≤ (q - 1) / 2 + 2 * l)
    {δ : F} (hδ : IsPrimitiveRoot δ (2 * n)) (hδ_pow : δ ^ n = (-1 : F))
    {g : F[X]} (hg_monic : g.Monic) (hg_dvd : g ∣ X ^ n - C (-1 : F))
    (hg_def : definingSet 2 n δ g = definingSetII δ₀) :
    Submodule.hermitianDual q hq (cyclicCodeOfGenPoly n g) ≤ cyclicCodeOfGenPoly n g := by
  have hq1 : 1 < q := FiniteField.one_lt_of_natCard_eq_sq hq
  have hq_odd : Odd q := ⟨q / 2, by omega⟩
  have hl_pos : 1 ≤ l := by
    obtain ⟨m, rfl⟩ := hl_odd
    omega
  have hn_pos : 0 < n := by
    rw [hn_eq]
    exact Nat.mul_pos (Nat.mul_pos (by omega) hl_pos) (by omega)
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hdvd_sq : 2 * n ∣ q ^ 2 - 1 := by
    rw [hn_eq]
    exact four_mul_dvd_sq_sub_one_of_mod_four hq_mod4 hl_odd hl_dvd
  have hcop_n : Nat.Coprime q n := coprime_of_two_mul_dvd_sq_sub_one hq1.le hdvd_sq
  have hneg1_norm : (((-1 : Fˣ) : F) ^ (q + 1)) = 1 := neg_one_pow_succ_eq_one hq_odd
  have hδ_eta : δ ^ n = algebraMap F F ((-1 : Fˣ) : F) := by
    simpa using hδ_pow
  have hg_dvd' : g ∣ X ^ n - C ((-1 : Fˣ) : F) := by
    simpa using hg_dvd
  rw [hermitianDual_le_iff_disjoint_negQImage hq (le_refl 2) hcop_n hneg1_norm hδ hδ_eta
    hg_monic hg_dvd', hg_def, Finset.disjoint_left]
  intro w hw_j hw_img
  obtain ⟨j, hj_lt, rfl⟩ := mem_definingSetII.mp hw_j
  obtain ⟨z, hz_i, hneg_eq⟩ := Finset.mem_image.mp hw_img
  obtain ⟨i, hi_lt, rfl⟩ := mem_definingSetII.mp hz_i
  obtain ⟨_, hmod0⟩ := negQMod_lt_and_add_mod (q := q) (z := 1 + 2 * i) (by omega : 0 < 2 * n)
  rw [hneg_eq] at hmod0
  obtain ⟨k, hk_eq⟩ := Nat.dvd_of_mod_eq_zero hmod0
  have hk_pos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · omega
    · exact hk_pos
  have h4l_dvd : 4 * l ∣ q - 1 := by
    have h4_dvd : 4 ∣ q - 1 := ⟨(q - 1) / 4, by omega⟩
    have hcop : Nat.Coprime 4 l := by
      have h2 : Nat.Coprime 2 l := (hl_odd.coprime_two_right).symm
      simpa using h2.pow_left 2
    exact hcop.mul_dvd_of_dvd_of_dvd h4_dvd hl_dvd
  obtain ⟨a, ha_eq⟩ := h4l_dvd
  have ha_pos : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with rfl | ha_pos
    · omega
    · exact ha_pos
  have hdiv : (q - 1) / 2 = 2 * a * l := by
    have ha_eq' : q - 1 = 2 * (2 * a * l) := by linarith [ha_eq]
    rw [ha_eq']
    exact Nat.mul_div_cancel_left (2 * a * l) (by omega)
  have hbound_al : δ₀ ≤ 2 * (a + 1) * l := by
    have : 2 * (a + 1) * l = 2 * a * l + 2 * l := by ring
    omega
  have hq_nat : q = 4 * a * l + 1 := by
    have : q - 1 = 4 * a * l := by linarith [ha_eq]
    omega
  have hmain : (1 + 2 * j) + (4 * a * l + 1) * (1 + 2 * i) =
      (2 * (2 * l * (4 * a * l + 2))) * k := by
    have hn_nat : 2 * n = 2 * (2 * l * (4 * a * l + 2)) := by
      rw [hn_eq, hq_nat]
    rw [← hq_nat, ← hn_nat]
    exact hk_eq
  exact negacyclic_no_collision_mod_four hl_pos ha_pos hk_pos
    (by omega) (by omega) hmain

end DualContainment

/-! ### 3. Theorems 4.7 and 4.9 (Optimal asymmetric quantum code families) -/

section MainTheorems

variable {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F] [DecidableEq F]
  [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]

private lemma exists_optimal_negacyclic_asymmetric_code
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {q n s t : ℕ} (hq : Nat.card F = q ^ 2) (hq_odd : Odd q)
    (hn_pos : 0 < n) (hdvd_sq : 2 * n ∣ q ^ 2 - 1)
    (ht : 1 ≤ t) (hts : t ≤ s) (hs_lt_n : s < n) (hst_le_n : s + t ≤ n)
    (hself_s : ∀ {δ : F} {g : F[X]}, IsPrimitiveRoot δ (2 * n) → δ ^ n = (-1 : F) →
      g.Monic → g ∣ X ^ n - C (-1 : F) → definingSet 2 n δ g = definingSetII s →
      Submodule.hermitianDual q hq (cyclicCodeOfGenPoly n g) ≤ cyclicCodeOfGenPoly n g)
    (_hself_t : ∀ {δ : F} {g : F[X]}, IsPrimitiveRoot δ (2 * n) → δ ^ n = (-1 : F) →
      g.Monic → g ∣ X ^ n - C (-1 : F) → definingSet 2 n δ g = definingSetII t →
      Submodule.hermitianDual q hq (cyclicCodeOfGenPoly n g) ≤ cyclicCodeOfGenPoly n g) :
    ∃ Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p)),
      IsAsymmetricQuantumCode α β n (n - s - t) (s + 1) (t + 1) Q ∧
        IsOptimalAsymmetricQuantumCode n (n - s - t) (s + 1) (t + 1) := by
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hq1 : 1 < q := FiniteField.one_lt_of_natCard_eq_sq hq
  have hcop_n : Nat.Coprime q n := coprime_of_two_mul_dvd_sq_sub_one hq1.le hdvd_sq
  have hcop_2n : Nat.Coprime q (2 * n) := (hq_odd.coprime_two_right).mul_right hcop_n
  obtain ⟨δ, hδ, hδ_pow⟩ := exists_primitiveRoot_two_mul_pow_eq_neg_one (F := F) hq hn_pos hdvd_sq
  have hδ_eta : δ ^ n = algebraMap F F ((-1 : Fˣ) : F) := by
    simpa using hδ_pow
  have hclosed : ∀ δ₀ ≤ n, ∀ j ∈ definingSetII δ₀,
      cyclotomicCoset q (2 * n) j ⊆ definingSetII δ₀ := by
    intro δ₀ hδ₀ j hj
    have hj_lt : j < 2 * n :=
      lt_mul_of_mem_omegaFinset (le_refl 2) (definingSetII_subset_omegaFinset hδ₀ hj)
    rw [cyclotomicCoset_eq_singleton_of_two_mul_dvd hq1.le hj_lt hdvd_sq]
    exact Finset.singleton_subset_iff.mpr hj
  obtain ⟨g_s, hg_s_monic, hg_s_dvd, hg_s_def⟩ :=
    exists_monic_dvd_definingSet_eq (K := F) hq (le_refl 2) hn_pos hcop_2n hδ hδ_eta
      (definingSetII_subset_omegaFinset hs_lt_n.le) (hclosed s hs_lt_n.le)
  obtain ⟨g_t, hg_t_monic, hg_t_dvd, hg_t_def⟩ :=
    exists_monic_dvd_definingSet_eq (K := F) hq (le_refl 2) hn_pos hcop_2n hδ hδ_eta
      (definingSetII_subset_omegaFinset (le_trans hts hs_lt_n.le))
      (hclosed t (le_trans hts hs_lt_n.le))
  let C_s : LinearCode F (Fin n) := cyclicCodeOfGenPoly n g_s
  let C_t : LinearCode F (Fin n) := cyclicCodeOfGenPoly n g_t
  have hdim_s : Module.finrank F C_s = n - s := by
    rw [finrank_cyclicCodeOfGenPoly_eq_sub_card_definingSet (K := F) (by omega) hδ hδ_eta
      hg_s_monic hg_s_dvd, hg_s_def, card_definingSetII]
  have hdim_t : Module.finrank F C_t = n - t := by
    rw [finrank_cyclicCodeOfGenPoly_eq_sub_card_definingSet (K := F) (by omega) hδ hδ_eta
      hg_t_monic hg_t_dvd, hg_t_def, card_definingSetII]
  have hCs_ne : C_s ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim_s
    omega
  have hCt_ne : C_t ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim_t
    omega
  have hbch_s : s + 1 ≤ (C_s : Set (Fin n → F)).hammingMinDist := by
    refine constacyclic_bch_bound_one (K := F) (by omega) hδ (by omega : 2 ≤ s + 1) hCs_ne ?_
    intro i hi
    have hi_lt : i < s := by
      rw [Finset.mem_range] at hi
      omega
    have hmem : 1 + i * 2 ∈ definingSet 2 n δ g_s := by
      rw [hg_s_def, mem_definingSetII]
      exact ⟨i, hi_lt, by ring⟩
    exact (mem_definingSet.mp hmem).2
  have hbch_t : t + 1 ≤ (C_t : Set (Fin n → F)).hammingMinDist := by
    refine constacyclic_bch_bound_one (K := F) (by omega) hδ (by omega : 2 ≤ t + 1) hCt_ne ?_
    intro i hi
    have hi_lt : i < t := by
      rw [Finset.mem_range] at hi
      omega
    have hmem : 1 + i * 2 ∈ definingSet 2 n δ g_t := by
      rw [hg_t_def, mem_definingSetII]
      exact ⟨i, hi_lt, by ring⟩
    exact (mem_definingSet.mp hmem).2
  have hd_s : (C_s : Set (Fin n → F)).hammingMinDist = s + 1 :=
    (hammingMinDist_eq_of_finrank_eq_sub hs_lt_n hdim_s hbch_s).2
  have hd_t : (C_t : Set (Fin n → F)).hammingMinDist = t + 1 :=
    (hammingMinDist_eq_of_finrank_eq_sub (lt_of_le_of_lt hts hs_lt_n) hdim_t hbch_t).2
  have hCs_le_Ct : C_s ≤ C_t := by
    rw [cyclicCodeOfGenPoly_le_iff_definingSet_subset (K := F) (by omega) hδ hδ_eta
      hg_s_monic hg_s_dvd hg_t_monic hg_t_dvd, hg_s_def, hg_t_def]
    exact definingSetII_mono hts
  have hdual_s : Submodule.hermitianDual q hq C_s ≤ C_s :=
    hself_s hδ hδ_pow hg_s_monic (by simpa using hg_s_dvd) hg_s_def
  have hle : Submodule.hermitianDual q hq C_t ≤ C_s := by
    have h1 : Submodule.hermitianDual q hq C_s ≤ C_t := le_trans hdual_s hCs_le_Ct
    have h2 := Submodule.hermitianDual_antitone hq h1
    rwa [Submodule.hermitianDual_hermitianDual] at h2
  refine ⟨hermitianCSSCodeSubspace α β q hq C_t C_s, ?_, ?_⟩
  · rcases Nat.lt_or_eq_of_le hst_le_n with hst_lt | hst_eq
    · have hgt_fr : n < Module.finrank F C_t + Module.finrank F C_s := by omega
      have hlt : Submodule.hermitianDual q hq C_t < C_s :=
        (hermitianDual_lt_iff_finrank q hq hle).mpr hgt_fr
      have hcode := hermitianCSS_isAsymmetricQuantumCode hαβ hq hlt
      have hd_t' : (C_t : Set (Fin n → F)).hammingMinDist = n - Module.finrank F C_t + 1 := by
        omega
      have hd_s' : (C_s : Set (Fin n → F)).hammingMinDist = n - Module.finrank F C_s + 1 := by
        omega
      obtain ⟨hdz, hdx, _⟩ := hermitianCSS_mds_exact_parameters q hq hlt hd_t' hd_s'
      have hk_eq : Module.finrank F C_s + Module.finrank F C_t - n = n - s - t := by omega
      have hdz' : asymDistZ q hq C_t C_s = s + 1 := by omega
      have hdx' : asymDistX q hq C_t C_s = t + 1 := by omega
      rwa [hk_eq, hdz', hdx'] at hcode
    · let _ := Fintype.ofFinite F
      have hsub : C_s.euclideanDual ≤ frobTwistCode q hq C_t :=
        (hermitianDual_le_iff_euclideanDual_le_frobTwistCode q hq).mp hle
      have hfrQ : Module.finrank ℂ (hermitianCSSCodeSubspace α β q hq C_t C_s) =
          (Nat.card F) ^ (n - s - t) := by
        rw [hermitianCSSCodeSubspace_def, finrank_cssCodeSubspace hαβ hsub,
          Nat.card_eq_fintype_card, finrank_frobTwistCode, Fintype.card_fin, hdim_t, hdim_s]
        congr 1
        omega
      have hk0 : n - s - t = 0 := by omega
      have hfrQ1 : Module.finrank ℂ (hermitianCSSCodeSubspace α β q hq C_t C_s) = 1 := by
        rw [hfrQ, hk0, pow_zero]
      rw [isAsymmetricQuantumCode_def]
      refine ⟨by omega, by omega, hfrQ, fun a b _ _ ↦ ?_⟩
      obtain ⟨⟨ψ₀, hψ₀Q⟩, hψ₀_ne, hspan⟩ := finrank_eq_one_iff'.mp hfrQ1
      have hψ₀0 : ψ₀ ≠ 0 := fun h0 ↦ hψ₀_ne (Subtype.ext h0)
      have hinner_ne : inner ℂ ψ₀ ψ₀ ≠ 0 := inner_self_ne_zero.mpr hψ₀0
      let T := Matrix.toEuclideanLin (Matrix.quditPauli α β a b)
      refine ⟨inner ℂ ψ₀ (T ψ₀) / inner ℂ ψ₀ ψ₀, fun ψ₁ hψ₁ ψ₂ hψ₂ ↦ ?_⟩
      obtain ⟨z₁, hz₁⟩ := hspan ⟨ψ₁, hψ₁⟩
      obtain ⟨z₂, hz₂⟩ := hspan ⟨ψ₂, hψ₂⟩
      have h1 : ψ₁ = z₁ • ψ₀ := congrArg Subtype.val hz₁.symm
      have h2 : ψ₂ = z₂ • ψ₀ := congrArg Subtype.val hz₂.symm
      rw [h1, h2, map_smul, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right]
      calc starRingEnd ℂ z₁ * (z₂ * inner ℂ ψ₀ (T ψ₀))
          = starRingEnd ℂ z₁ * (z₂ * ((inner ℂ ψ₀ (T ψ₀) / inner ℂ ψ₀ ψ₀) * inner ℂ ψ₀ ψ₀)) := by
              rw [div_mul_cancel₀ _ hinner_ne]
        _ = (inner ℂ ψ₀ (T ψ₀) / inner ℂ ψ₀ ψ₀) *
              (starRingEnd ℂ z₁ * (z₂ * inner ℂ ψ₀ ψ₀)) := by ring
  · rw [isOptimalAsymmetricQuantumCode_def]
    omega

/-- **Theorem 4.7 (`main.tex:252-256`)**: for odd `q`, an odd divisor `l ∣ q - 1`, length
`n = l * (q + 1)`, and `1 ≤ t ≤ s ≤ (q - 1) / 2 + l`, there exists an optimal `q ^ 2`-ary
asymmetric quantum code with parameters `[[n, n - s - t, (s + 1) / (t + 1)]]_{q^2}`. -/
theorem theorem_4_7
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {q l s t : ℕ} (hq_odd : Odd q) (hq : Nat.card F = q ^ 2)
    (hl_odd : Odd l) (hl_dvd : l ∣ q - 1)
    (ht : 1 ≤ t) (hts : t ≤ s) (hs : s ≤ (q - 1) / 2 + l) :
    let n := l * (q + 1)
    ∃ Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p)),
      IsAsymmetricQuantumCode α β n (n - s - t) (s + 1) (t + 1) Q ∧
        IsOptimalAsymmetricQuantumCode n (n - s - t) (s + 1) (t + 1) := by
  dsimp only
  set n := l * (q + 1)
  have hq1 : 1 < q := FiniteField.one_lt_of_natCard_eq_sq hq
  have hl_pos : 1 ≤ l := by
    obtain ⟨m, rfl⟩ := hl_odd
    omega
  have hn_pos : 0 < n := Nat.mul_pos hl_pos (by omega)
  have hdvd_sq : 2 * n ∣ q ^ 2 - 1 :=
    two_mul_dvd_sq_sub_one_of_odd_dvd hq_odd hl_odd hl_dvd
  have h2m : ∃ m : ℕ, 1 ≤ m ∧ q - 1 = 2 * m := by
    obtain ⟨m, rfl⟩ := hq_odd
    exact ⟨m, by omega, by omega⟩
  obtain ⟨m, hm1, hqm⟩ := h2m
  have hhalf : (q - 1) / 2 = m := by omega
  have hs_lt_n : s < n := by
    have h1 : m ≤ m * l := Nat.le_mul_of_pos_right m hl_pos
    have h2 : n = 2 * (m * l) + 2 * l := by
      dsimp only [n]
      have : q + 1 = 2 * m + 2 := by omega
      rw [this]
      ring
    omega
  have hst_le_n : s + t ≤ n := by
    have h1 : m ≤ m * l := Nat.le_mul_of_pos_right m hl_pos
    have h2 : n = 2 * (m * l) + 2 * l := by
      dsimp only [n]
      have : q + 1 = 2 * m + 2 := by omega
      rw [this]
      ring
    omega
  exact exists_optimal_negacyclic_asymmetric_code hαβ hq hq_odd hn_pos hdvd_sq ht hts
    hs_lt_n hst_le_n
    (fun hδ hδ_pow hg_monic hg_dvd hg_def ↦
      lemma_4_6 hq hq_odd hl_odd hl_dvd rfl (by omega) hs hδ hδ_pow hg_monic hg_dvd hg_def)
    (fun hδ hδ_pow hg_monic hg_dvd hg_def ↦
      lemma_4_6 hq hq_odd hl_odd hl_dvd rfl ht (le_trans hts hs) hδ hδ_pow hg_monic hg_dvd hg_def)

/-- **Theorem 4.9 and Remark (`main.tex:260-266`)**: for `q ≡ 1 (mod 4)`, an odd divisor
`l ∣ q - 1`, length `n = 2 * l * (q + 1)`, and `1 ≤ t ≤ s ≤ (q - 1) / 2 + 2 * l`, there exists
an optimal `q ^ 2`-ary asymmetric quantum code with parameters
`[[n, n - s - t, (s + 1) / (t + 1)]]_{q^2}` attaining the asymmetric quantum Singleton bound
`k + d_z + d_x = n + 2`. -/
theorem theorem_4_9
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {q l s t : ℕ} (hq_mod4 : q % 4 = 1) (hq : Nat.card F = q ^ 2)
    (hl_odd : Odd l) (hl_dvd : l ∣ q - 1)
    (ht : 1 ≤ t) (hts : t ≤ s) (hs : s ≤ (q - 1) / 2 + 2 * l) :
    let n := 2 * l * (q + 1)
    ∃ Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p)),
      IsAsymmetricQuantumCode α β n (n - s - t) (s + 1) (t + 1) Q ∧
        IsOptimalAsymmetricQuantumCode n (n - s - t) (s + 1) (t + 1) := by
  dsimp only
  set n := 2 * l * (q + 1)
  have hq1 : 1 < q := FiniteField.one_lt_of_natCard_eq_sq hq
  have hq_odd : Odd q := ⟨q / 2, by omega⟩
  have hl_pos : 1 ≤ l := by
    obtain ⟨m, rfl⟩ := hl_odd
    omega
  have hn_pos : 0 < n := Nat.mul_pos (Nat.mul_pos (by omega) hl_pos) (by omega)
  have hdvd_sq : 2 * n ∣ q ^ 2 - 1 :=
    four_mul_dvd_sq_sub_one_of_mod_four hq_mod4 hl_odd hl_dvd
  have h2m : ∃ m : ℕ, 2 ≤ m ∧ q - 1 = 2 * m := ⟨(q - 1) / 2, by omega, by omega⟩
  obtain ⟨m, hm2, hqm⟩ := h2m
  have hhalf : (q - 1) / 2 = m := by omega
  have hs_lt_n : s < n := by
    have h1 : m ≤ m * l := Nat.le_mul_of_pos_right m hl_pos
    have h2 : n = 4 * (m * l) + 4 * l := by
      dsimp only [n]
      have : q + 1 = 2 * m + 2 := by omega
      rw [this]
      ring
    omega
  have hst_le_n : s + t ≤ n := by
    have h1 : m ≤ m * l := Nat.le_mul_of_pos_right m hl_pos
    have h2 : n = 4 * (m * l) + 4 * l := by
      dsimp only [n]
      have : q + 1 = 2 * m + 2 := by omega
      rw [this]
      ring
    omega
  exact exists_optimal_negacyclic_asymmetric_code hαβ hq hq_odd hn_pos hdvd_sq ht hts
    hs_lt_n hst_le_n
    (fun hδ hδ_pow hg_monic hg_dvd hg_def ↦
      lemma_4_8 hq hq_mod4 hl_odd hl_dvd rfl (by omega) hs hδ hδ_pow hg_monic hg_dvd hg_def)
    (fun hδ hδ_pow hg_monic hg_dvd hg_def ↦
      lemma_4_8 hq hq_mod4 hl_odd hl_dvd rfl ht (le_trans hts hs) hδ hδ_pow hg_monic hg_dvd hg_def)

end MainTheorems

/-! ### 4. Examples 4.10 and 4.11 (Tables 3 and 4) -/

section Examples

/-- The 21 optimal asymmetric quantum code parameter tuples `(n, k, d_z, d_x)` in Table 3 of
Example 4.10 (`q = 7, l = 3, n = 24`, `main.tex:268-287`). -/
def table3Parameters : List (ℕ × ℕ × ℕ × ℕ) :=
  [(24, 22, 2, 2), (24, 21, 3, 2), (24, 20, 4, 2), (24, 19, 5, 2),
   (24, 18, 6, 2), (24, 17, 7, 2), (24, 20, 3, 3), (24, 19, 4, 3),
   (24, 18, 5, 3), (24, 17, 6, 3), (24, 16, 7, 3), (24, 18, 4, 4),
   (24, 17, 5, 4), (24, 16, 6, 4), (24, 15, 7, 4), (24, 16, 5, 5),
   (24, 15, 6, 5), (24, 14, 7, 5), (24, 14, 6, 6), (24, 13, 7, 6),
   (24, 12, 7, 7)]

/-- Definitional characterization of `table3Parameters`. -/
theorem table3Parameters_def :
    table3Parameters =
      [(24, 22, 2, 2), (24, 21, 3, 2), (24, 20, 4, 2), (24, 19, 5, 2),
       (24, 18, 6, 2), (24, 17, 7, 2), (24, 20, 3, 3), (24, 19, 4, 3),
       (24, 18, 5, 3), (24, 17, 6, 3), (24, 16, 7, 3), (24, 18, 4, 4),
       (24, 17, 5, 4), (24, 16, 6, 4), (24, 15, 7, 4), (24, 16, 5, 5),
       (24, 15, 6, 5), (24, 14, 7, 5), (24, 14, 6, 6), (24, 13, 7, 6),
       (24, 12, 7, 7)] := by
  rfl

/-- **Example 4.10 (`main.tex:268-287`, Table 3)**: for `q = 7`, `l = 3`, and `n = 24`, every
`(s, t)` with `1 ≤ t ≤ s ≤ 6` produces an optimal `[[24, 24 - s - t, (s + 1) / (t + 1)]]_{49}`
asymmetric quantum code via `theorem_4_7`, realizing all 21 parameter triples in Table 3. -/
theorem example_4_10_table3 {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F]
    [DecidableEq F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    (hq : Nat.card F = 49) :
    table3Parameters.length = 21 ∧
      (∀ param ∈ table3Parameters,
        ∃ s t : ℕ, 1 ≤ t ∧ t ≤ s ∧ s ≤ 6 ∧
          param = (24, 24 - s - t, s + 1, t + 1)) ∧
      (∀ {s t : ℕ}, 1 ≤ t → t ≤ s → s ≤ 6 →
        ∃ Q : Submodule ℂ (EuclideanSpace ℂ (Fin 24 → I → ZMod p)),
          IsAsymmetricQuantumCode α β 24 (24 - s - t) (s + 1) (t + 1) Q ∧
            IsOptimalAsymmetricQuantumCode 24 (24 - s - t) (s + 1) (t + 1)) ∧
      (∀ param ∈ table3Parameters,
        ∃ Q : Submodule ℂ (EuclideanSpace ℂ (Fin param.1 → I → ZMod p)),
          IsAsymmetricQuantumCode α β param.1 param.2.1 param.2.2.1 param.2.2.2 Q ∧
            IsOptimalAsymmetricQuantumCode param.1 param.2.1 param.2.2.1 param.2.2.2) := by
  have hq7 : Nat.card F = 7 ^ 2 := by
    rw [hq]
    norm_num
  have hgen : ∀ {s t : ℕ}, 1 ≤ t → t ≤ s → s ≤ 6 →
      ∃ Q : Submodule ℂ (EuclideanSpace ℂ (Fin 24 → I → ZMod p)),
        IsAsymmetricQuantumCode α β 24 (24 - s - t) (s + 1) (t + 1) Q ∧
          IsOptimalAsymmetricQuantumCode 24 (24 - s - t) (s + 1) (t + 1) := by
    intro s t ht hts hs
    exact theorem_4_7 hαβ (by decide : Odd 7) hq7 (by decide : Odd 3) (by decide : 3 ∣ 7 - 1)
      ht hts (by omega)
  have hmem_fin : ∀ param ∈ table3Parameters,
      ∃ s ∈ Finset.Icc 1 6, ∃ t ∈ Finset.Icc 1 6,
        t ≤ s ∧ param = (24, 24 - s - t, s + 1, t + 1) := by
    decide
  have hmem : ∀ param ∈ table3Parameters,
      ∃ s t : ℕ, 1 ≤ t ∧ t ≤ s ∧ s ≤ 6 ∧ param = (24, 24 - s - t, s + 1, t + 1) := by
    intro param hp
    obtain ⟨s, hs, t, ht, hts, heq⟩ := hmem_fin param hp
    rw [Finset.mem_Icc] at hs ht
    exact ⟨s, t, ht.1, hts, hs.2, heq⟩
  refine ⟨by decide, hmem, @hgen, fun param hp ↦ ?_⟩
  obtain ⟨s, t, ht, hts, hs, rfl⟩ := hmem param hp
  exact hgen ht hts hs

/-- The 21 optimal asymmetric quantum code parameter tuples `(n, k, d_z, d_x)` in Table 4 of
Example 4.11 (`q = 9, l = 1, n = 20`, `main.tex:289-308`). -/
def table4Parameters : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 2, 2), (20, 17, 3, 2), (20, 16, 4, 2), (20, 15, 5, 2),
   (20, 14, 6, 2), (20, 13, 7, 2), (20, 16, 3, 3), (20, 15, 4, 3),
   (20, 14, 5, 3), (20, 13, 6, 3), (20, 12, 7, 3), (20, 14, 4, 4),
   (20, 13, 5, 4), (20, 12, 6, 4), (20, 11, 7, 4), (20, 12, 5, 5),
   (20, 11, 6, 5), (20, 10, 7, 5), (20, 10, 6, 6), (20, 9, 7, 6),
   (20, 8, 7, 7)]

/-- Definitional characterization of `table4Parameters`. -/
theorem table4Parameters_def :
    table4Parameters =
      [(20, 18, 2, 2), (20, 17, 3, 2), (20, 16, 4, 2), (20, 15, 5, 2),
       (20, 14, 6, 2), (20, 13, 7, 2), (20, 16, 3, 3), (20, 15, 4, 3),
       (20, 14, 5, 3), (20, 13, 6, 3), (20, 12, 7, 3), (20, 14, 4, 4),
       (20, 13, 5, 4), (20, 12, 6, 4), (20, 11, 7, 4), (20, 12, 5, 5),
       (20, 11, 6, 5), (20, 10, 7, 5), (20, 10, 6, 6), (20, 9, 7, 6),
       (20, 8, 7, 7)] := by
  rfl

/-- **Example 4.11 (`main.tex:289-308`, Table 4)**: for `q = 9`, `l = 1`, and `n = 20`, every
`(s, t)` with `1 ≤ t ≤ s ≤ 6` produces an optimal `[[20, 20 - s - t, (s + 1) / (t + 1)]]_{81}`
asymmetric quantum code via `theorem_4_9`, realizing all 21 parameter triples in Table 4. -/
theorem example_4_11_table4 {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F]
    [DecidableEq F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    (hq : Nat.card F = 81) :
    table4Parameters.length = 21 ∧
      (∀ param ∈ table4Parameters,
        ∃ s t : ℕ, 1 ≤ t ∧ t ≤ s ∧ s ≤ 6 ∧
          param = (20, 20 - s - t, s + 1, t + 1)) ∧
      (∀ {s t : ℕ}, 1 ≤ t → t ≤ s → s ≤ 6 →
        ∃ Q : Submodule ℂ (EuclideanSpace ℂ (Fin 20 → I → ZMod p)),
          IsAsymmetricQuantumCode α β 20 (20 - s - t) (s + 1) (t + 1) Q ∧
            IsOptimalAsymmetricQuantumCode 20 (20 - s - t) (s + 1) (t + 1)) ∧
      (∀ param ∈ table4Parameters,
        ∃ Q : Submodule ℂ (EuclideanSpace ℂ (Fin param.1 → I → ZMod p)),
          IsAsymmetricQuantumCode α β param.1 param.2.1 param.2.2.1 param.2.2.2 Q ∧
            IsOptimalAsymmetricQuantumCode param.1 param.2.1 param.2.2.1 param.2.2.2) := by
  have hq9 : Nat.card F = 9 ^ 2 := by
    rw [hq]
    norm_num
  have hgen : ∀ {s t : ℕ}, 1 ≤ t → t ≤ s → s ≤ 6 →
      ∃ Q : Submodule ℂ (EuclideanSpace ℂ (Fin 20 → I → ZMod p)),
        IsAsymmetricQuantumCode α β 20 (20 - s - t) (s + 1) (t + 1) Q ∧
          IsOptimalAsymmetricQuantumCode 20 (20 - s - t) (s + 1) (t + 1) := by
    intro s t ht hts hs
    exact theorem_4_9 hαβ (by decide : 9 % 4 = 1) hq9 (by decide : Odd 1) (by decide : 1 ∣ 9 - 1)
      ht hts (by omega)
  have hmem_fin : ∀ param ∈ table4Parameters,
      ∃ s ∈ Finset.Icc 1 6, ∃ t ∈ Finset.Icc 1 6,
        t ≤ s ∧ param = (20, 20 - s - t, s + 1, t + 1) := by
    decide
  have hmem : ∀ param ∈ table4Parameters,
      ∃ s t : ℕ, 1 ≤ t ∧ t ≤ s ∧ s ≤ 6 ∧ param = (20, 20 - s - t, s + 1, t + 1) := by
    intro param hp
    obtain ⟨s, hs, t, ht, hts, heq⟩ := hmem_fin param hp
    rw [Finset.mem_Icc] at hs ht
    exact ⟨s, t, ht.1, hts, hs.2, heq⟩
  refine ⟨by decide, hmem, @hgen, fun param hp ↦ ?_⟩
  obtain ⟨s, t, ht, hts, hs, rfl⟩ := hmem param hp
  exact hgen ht hts hs

end Examples

end Papers.arxiv_1403_7755
