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

public import PaperLib.InformationTheory.Coding.ConstacyclicCode
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Constacyclic Generator Polynomials, Root Index Sets, Cyclotomic Cosets, and Defining Sets

This module formalizes the polynomial-ideal generator characterization of constacyclic codes and the
combinatorial root-exponent definitions from Section 2 (`main.tex:90-120`) of Liqi Wang and Shixin
Zhu, *On the Construction of Optimal Asymmetric Quantum Codes* (`arXiv:1403.7755v1`), built directly
on `TauCeti.LinearCode`, `TauCeti.cyclicCodeOfGenPoly`, and `TauCeti.IsConstacyclicCode`:

1. **Generator polynomial characterization of constacyclic codes**
   (`exists_monic_dvd_eq_of_isConstacyclicCode`): over any field `F`, every nonzero
   `η`-constacyclic code `L : LinearCode F (Fin n)` (`n ≠ 0`) equals `cyclicCodeOfGenPoly n g` for
   a monic divisor `g ∣ X ^ n - C (η : F)` with `g.natDegree < n`.
2. **Root index set `Ω`, `q ^ 2`-cyclotomic cosets, `-q` negation modulo `m`, and defining sets**:
   `omegaFinset r n = {1 + i * r | 0 ≤ i < n}`, `cyclotomicCoset q m j`, `negQMod q m z`, and
   `definingSet r n δ g = {j ∈ omegaFinset r n | g(δ ^ j) = 0}`, together with their `@[simp]` and
   structural API lemmas.

## Main declarations

* `Papers.«arxiv-1403.7755».exists_monic_dvd_eq_of_isConstacyclicCode`: generator polynomial
  existence for nonzero constacyclic codes.
* `Papers.«arxiv-1403.7755».omegaFinset`, `Papers.«arxiv-1403.7755».cyclotomicCoset`,
  `Papers.«arxiv-1403.7755».negQMod`, `Papers.«arxiv-1403.7755».definingSet`: root-exponent index
  set `Ω`, `q ^ 2`-cyclotomic cosets modulo `m`, `-q` negation modulo `m`, and defining sets.

## Source correspondence

* `main.tex` (`arXiv:1403.7755v1`), Section 2:
  * Generator polynomials of constacyclic codes (`main.tex:93-109`):
    `exists_monic_dvd_eq_of_isConstacyclicCode`.
  * Index set `Ω`, cyclotomic cosets `C_j`, `-q * z mod r * n`, and defining set `Z`
    (`main.tex:117-119`): `omegaFinset`, `cyclotomicCoset`, `negQMod`, `definingSet`.
-/

public section

namespace Papers.arxiv_1403_7755

open Polynomial TauCeti

/-! ### 1. Generator polynomial characterization of constacyclic codes -/

section GeneratorPolynomial

variable {F : Type*} [Field F]

private lemma polynomial_mod_eq_of_natDegree_lt {p : F[X]} {n : ℕ} [NeZero n] (η : F)
    (hp : p.natDegree < n) : p % (X ^ n - C η) = p := by
  have hmon : (X ^ n - C η).Monic := monic_X_pow_sub_C η (NeZero.ne n)
  rw [Polynomial.mod_eq_self_iff hmon.ne_zero]
  by_cases hp0 : p = 0
  · rw [hp0, degree_zero, degree_eq_natDegree hmon.ne_zero, natDegree_X_pow_sub_C]
    exact WithBot.bot_lt_coe n
  · rw [degree_eq_natDegree hp0, degree_eq_natDegree hmon.ne_zero, natDegree_X_pow_sub_C,
      Nat.cast_lt]
    exact hp

private lemma polynomial_natDegree_mod_lt {p : F[X]} {n : ℕ} [NeZero n] (η : F) :
    (p % (X ^ n - C η)).natDegree < n := by
  have hmon : (X ^ n - C η).Monic := monic_X_pow_sub_C η (NeZero.ne n)
  have hlt := Polynomial.degree_mod_lt p hmon.ne_zero
  rw [degree_eq_natDegree hmon.ne_zero, natDegree_X_pow_sub_C] at hlt
  by_cases hr0 : p % (X ^ n - C η) = 0
  · simp [hr0, NeZero.pos n]
  · rw [degree_eq_natDegree hr0, Nat.cast_lt] at hlt
    exact hlt

private lemma polynomial_mod_eq_iff_dvd_sub {a b d : F[X]} (hd : d ≠ 0) :
    a % d = b % d ↔ d ∣ (a - b) := by
  constructor
  · intro h
    have ha := EuclideanDomain.div_add_mod a d
    have hb := EuclideanDomain.div_add_mod b d
    refine ⟨a / d - b / d, ?_⟩
    linear_combination ha.symm - hb.symm + h
  · rintro ⟨q, hq⟩
    have ha : a = d * (a / d) + a % d := (EuclideanDomain.div_add_mod a d).symm
    have hb : b = d * (b / d) + b % d := (EuclideanDomain.div_add_mod b d).symm
    have hrem : a % d - b % d = d * (q - a / d + b / d) := by
      linear_combination hq - ha + hb
    by_contra hne
    have hsub0 : a % d - b % d ≠ 0 := sub_ne_zero.mpr hne
    have hq0 : q - a / d + b / d ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hrem
      exact hsub0 hrem
    have hdeg_lt : (a % d - b % d).degree < d.degree :=
      lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
        (max_lt (Polynomial.degree_mod_lt a hd) (Polynomial.degree_mod_lt b hd))
    have hdeg_ge : d.degree ≤ (d * (q - a / d + b / d)).degree :=
      Polynomial.degree_le_mul_left d hq0
    rw [hrem] at hdeg_lt
    exact not_lt_of_ge hdeg_ge hdeg_lt

/-- Every nonzero `η`-constacyclic code `L : LinearCode F (Fin n)` (`n ≠ 0`) is generated by a
monic divisor `g` of `X ^ n - C (η : F)` with `g.natDegree < n`. -/
theorem exists_monic_dvd_eq_of_isConstacyclicCode {n : ℕ} [NeZero n] {η : Fˣ}
    {L : LinearCode F (Fin n)} (hL : IsConstacyclicCode η L) (hne : L ≠ ⊥) :
    ∃ g : F[X], g.Monic ∧ g ∣ X ^ n - C (η : F) ∧ g.natDegree < n ∧
      L = cyclicCodeOfGenPoly n g := by
  classical
  have hpos : 0 < n := NeZero.pos n
  have hXn_monic : (X ^ n - C (η : F)).Monic := monic_X_pow_sub_C _ (NeZero.ne n)
  let P : Set F[X] := {f : F[X] | f ≠ 0 ∧ f.natDegree < n ∧ polyToCodeword n f ∈ L}
  have hP_ne : P.Nonempty := by
    obtain ⟨v, hvL, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    refine ⟨codewordToPoly v, ?_, natDegree_codewordToPoly_lt v, ?_⟩
    · intro h0
      exact hv0 (codewordToPoly_injective (h0.trans (map_zero codewordToPoly).symm))
    · rwa [polyToCodeword_codewordToPoly]
  let S : Set ℕ := Polynomial.natDegree '' P
  have hS_ne : S.Nonempty := hP_ne.image _
  obtain ⟨g₀, hg₀P, hg₀_deg⟩ := Nat.sInf_mem hS_ne
  rcases hg₀P with ⟨hg₀_ne, hg₀_lt, hg₀_mem⟩
  set g : F[X] := C g₀.leadingCoeff⁻¹ * g₀ with hg_def_eq
  have hg_monic : g.Monic := by
    simpa [hg_def_eq, mul_comm] using monic_mul_leadingCoeff_inv hg₀_ne
  have hg_ne : g ≠ 0 := hg_monic.ne_zero
  have hg_deg : g.natDegree = g₀.natDegree := by
    have hinv_ne : g₀.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hg₀_ne)
    rw [hg_def_eq]
    exact natDegree_C_mul hinv_ne
  have hg_lt : g.natDegree < n := hg_deg ▸ hg₀_lt
  have hg_mem : polyToCodeword n g ∈ L := by
    have hsmul : polyToCodeword n g = g₀.leadingCoeff⁻¹ • polyToCodeword n g₀ := by
      rw [hg_def_eq, C_mul', map_smul]
    rw [hsmul]
    exact L.smul_mem _ hg₀_mem
  have hshift_mem : ∀ (k : ℕ) (f : F[X]), f.natDegree < n → polyToCodeword n f ∈ L →
      polyToCodeword n ((X ^ k * f) % (X ^ n - C (η : F))) ∈ L := by
    intro k
    induction k with
    | zero =>
      intro f hf_lt hf_mem
      rw [pow_zero, one_mul, polynomial_mod_eq_of_natDegree_lt (η : F) hf_lt]
      exact hf_mem
    | succ k ih =>
      intro f hf_lt hf_mem
      set r := (X ^ k * f) % (X ^ n - C (η : F))
      have hr_mem : polyToCodeword n r ∈ L := ih f hf_lt hf_mem
      have hr_deg : r.natDegree < n := polynomial_natDegree_mod_lt (η : F)
      have hdeg_diff : (X * r - C (r.coeff (n - 1)) * (X ^ n - C (η : F))).natDegree < n := by
        have hle_pred : (X * r - C (r.coeff (n - 1)) * (X ^ n - C (η : F))).natDegree ≤ n - 1 := by
          rw [natDegree_le_iff_coeff_eq_zero]
          intro m hm
          cases m with
          | zero => omega
          | succ d =>
            rw [coeff_sub, coeff_X_mul, coeff_C_mul, coeff_sub, coeff_X_pow, coeff_C]
            rcases eq_or_ne (d + 1) n with heq | hmn
            · have hd : d = n - 1 := by omega
              rw [heq, ite_eq_left rfl, ite_eq_right (NeZero.ne n), sub_zero, mul_one, hd, sub_self]
            · have hd_ge : n ≤ d := by omega
              have hrc : r.coeff d = 0 :=
                coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hr_deg hd_ge)
              rw [hrc, ite_eq_right hmn, ite_eq_right (Nat.succ_ne_zero d), sub_self, mul_zero,
                sub_zero]
        omega
      have hmod_step : (X ^ (k + 1) * f) % (X ^ n - C (η : F)) =
          X * r - C (r.coeff (n - 1)) * (X ^ n - C (η : F)) := by
        rw [← polynomial_mod_eq_of_natDegree_lt (η : F) hdeg_diff,
          polynomial_mod_eq_iff_dvd_sub hXn_monic.ne_zero]
        refine ⟨X * ((X ^ k * f) / (X ^ n - C (η : F))) + C (r.coeff (n - 1)), ?_⟩
        have hdiv := EuclideanDomain.div_add_mod (X ^ k * f) (X ^ n - C (η : F))
        change (X ^ n - C (η : F)) * ((X ^ k * f) / (X ^ n - C (η : F))) + r = X ^ k * f at hdiv
        rw [pow_succ']
        linear_combination X * hdiv.symm
      rw [hmod_step]
      have hcw_eq : polyToCodeword n (X * r - C (r.coeff (n - 1)) * (X ^ n - C (η : F))) =
          constacyclicShift F n η (polyToCodeword n r) := by
        apply codewordToPoly_injective
        rw [codewordToPoly_constacyclicShift,
          codewordToPoly_polyToCodeword_of_natDegree_lt hr_deg,
          codewordToPoly_polyToCodeword_of_natDegree_lt hdeg_diff,
          polyToCodeword_apply]
      rw [hcw_eq]
      exact hL _ hr_mem
  have hmul_mem : ∀ q : F[X], polyToCodeword n ((q * g) % (X ^ n - C (η : F))) ∈ L := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      rw [add_mul, Polynomial.add_mod, map_add]
      exact L.add_mem ih₁ ih₂
    | monomial k a =>
      have hmon_eq : monomial k a * g = C a * (X ^ k * g) := by
        rw [← C_mul_X_pow_eq_monomial]; ring
      have hdeg_r : ((X ^ k * g) % (X ^ n - C (η : F))).natDegree < n :=
        polynomial_natDegree_mod_lt (η : F)
      have hdeg_Cr : (C a * ((X ^ k * g) % (X ^ n - C (η : F)))).natDegree < n :=
        lt_of_le_of_lt (natDegree_C_mul_le a _) hdeg_r
      have hmod_eq : (monomial k a * g) % (X ^ n - C (η : F)) =
          C a * ((X ^ k * g) % (X ^ n - C (η : F))) := by
        rw [← polynomial_mod_eq_of_natDegree_lt (η : F) hdeg_Cr,
          polynomial_mod_eq_iff_dvd_sub hXn_monic.ne_zero]
        refine ⟨C a * ((X ^ k * g) / (X ^ n - C (η : F))), ?_⟩
        have hdiv := EuclideanDomain.div_add_mod (X ^ k * g) (X ^ n - C (η : F))
        rw [hmon_eq]
        linear_combination C a * hdiv.symm
      rw [hmod_eq, C_mul', map_smul]
      exact L.smul_mem a (hshift_mem k g hg_lt hg_mem)
  have hdvd_of_mem : ∀ f : F[X], f.natDegree < n → polyToCodeword n f ∈ L → g ∣ f := by
    intro f hf_lt hf_mem
    have hrem_mem : polyToCodeword n (f % g) ∈ L := by
      have hdiv_eq : g * (f / g) + f % g = f := EuclideanDomain.div_add_mod f g
      have hdiv : f % g = f - g * (f / g) := eq_sub_of_add_eq' hdiv_eq
      have hmod_eq : ((f / g) * g) % (X ^ n - C (η : F)) = (f / g) * g := by
        apply polynomial_mod_eq_of_natDegree_lt (η : F)
        by_cases hq0 : f / g = 0
        · simp [hq0, hpos]
        · have hdeg_prod : (g * (f / g)).degree =
              (g.natDegree : WithBot ℕ) + ((f / g).natDegree : WithBot ℕ) := by
            rw [degree_eq_natDegree (mul_ne_zero hg_ne hq0), natDegree_mul hg_ne hq0,
              Nat.cast_add]
          have hdeg_lt_rem : (f % g).degree < (g * (f / g)).degree := by
            refine lt_of_lt_of_le (Polynomial.degree_mod_lt f hg_ne) ?_
            rw [hdeg_prod, degree_eq_natDegree hg_ne]
            exact WithBot.coe_le_coe.mpr (Nat.le_add_right _ _)
          have hdeg_f : f.degree = ((f / g) * g).degree := by
            calc f.degree = (g * (f / g) + f % g).degree := congrArg Polynomial.degree hdiv_eq.symm
              _ = (g * (f / g)).degree := degree_add_eq_left_of_degree_lt hdeg_lt_rem
              _ = ((f / g) * g).degree := by rw [mul_comm]
          have hfg_le : ((f / g) * g).natDegree ≤ f.natDegree :=
            natDegree_le_of_degree_le (by rw [← hdeg_f]; exact degree_le_natDegree)
          exact lt_of_le_of_lt hfg_le hf_lt
      have hlin : polyToCodeword n (f % g) =
          polyToCodeword n f - polyToCodeword n (((f / g) * g) % (X ^ n - C (η : F))) := by
        rw [hmod_eq, hdiv, mul_comm g (f / g), map_sub]
      rw [hlin]
      exact L.sub_mem hf_mem (hmul_mem (f / g))
    by_contra hndvd
    have hr0 : f % g ≠ 0 := by
      intro h0
      apply hndvd
      refine ⟨f / g, ?_⟩
      have h := EuclideanDomain.div_add_mod f g
      rw [h0, add_zero] at h
      exact h.symm
    have hdeg_g_pos : 0 < g.natDegree := by
      rcases Nat.eq_zero_or_pos g.natDegree with hg0_deg' | hpos_g
      · exfalso
        have hg1 : g = 1 := Polynomial.eq_one_of_monic_natDegree_zero hg_monic hg0_deg'
        exact hndvd (hg1 ▸ one_dvd f)
      · exact hpos_g
    have hr_lt_g : (f % g).natDegree < g.natDegree :=
      Polynomial.natDegree_mod_lt f hdeg_g_pos.ne'
    have hr_lt : (f % g).natDegree < n := lt_trans hr_lt_g hg_lt
    have hle_min : g₀.natDegree ≤ (f % g).natDegree :=
      hg₀_deg ▸ Nat.sInf_le ⟨f % g, ⟨hr0, hr_lt, hrem_mem⟩, rfl⟩
    omega
  refine ⟨g, hg_monic, ?_, hg_lt, ?_⟩
  · rcases Nat.eq_zero_or_pos g.natDegree with hg0_deg' | hdeg_g_pos
    · have hg1 : g = 1 := Polynomial.eq_one_of_monic_natDegree_zero hg_monic hg0_deg'
      exact hg1 ▸ one_dvd _
    · have hr_lt_g : ((X ^ n - C (η : F)) % g).natDegree < g.natDegree :=
        Polynomial.natDegree_mod_lt _ hdeg_g_pos.ne'
      have hr_lt_n : ((X ^ n - C (η : F)) % g).natDegree < n := lt_trans hr_lt_g hg_lt
      have hrem_eq : (X ^ n - C (η : F)) % g =
          -((((X ^ n - C (η : F)) / g) * g) % (X ^ n - C (η : F))) := by
        have hneg_lt : (-((X ^ n - C (η : F)) % g)).natDegree < n := by
          simpa using hr_lt_n
        have hmod_neg : (((X ^ n - C (η : F)) / g) * g) % (X ^ n - C (η : F)) =
            -((X ^ n - C (η : F)) % g) := by
          rw [← polynomial_mod_eq_of_natDegree_lt (η : F) hneg_lt,
            polynomial_mod_eq_iff_dvd_sub hXn_monic.ne_zero]
          refine ⟨1, ?_⟩
          have hdiv := EuclideanDomain.div_add_mod (X ^ n - C (η : F)) g
          linear_combination hdiv
        rw [hmod_neg, neg_neg]
      have hrem_mem : polyToCodeword n ((X ^ n - C (η : F)) % g) ∈ L := by
        rw [hrem_eq, map_neg]
        exact L.neg_mem (hmul_mem ((X ^ n - C (η : F)) / g))
      have hdvd_rem : g ∣ (X ^ n - C (η : F)) % g := hdvd_of_mem _ hr_lt_n hrem_mem
      have hr0 : (X ^ n - C (η : F)) % g = 0 := by
        by_contra hne0
        exact not_lt_of_ge (Polynomial.natDegree_le_of_dvd hdvd_rem hne0) hr_lt_g
      refine ⟨(X ^ n - C (η : F)) / g, ?_⟩
      have h := EuclideanDomain.div_add_mod (X ^ n - C (η : F)) g
      rw [hr0, add_zero] at h
      exact h.symm
  · ext v
    rw [mem_cyclicCodeOfGenPoly]
    constructor
    · intro hv
      refine hdvd_of_mem (codewordToPoly v) (natDegree_codewordToPoly_lt v) ?_
      rwa [polyToCodeword_codewordToPoly]
    · rintro ⟨q, hq⟩
      have hmod : ((q * g) % (X ^ n - C (η : F))) = codewordToPoly v := by
        rw [mul_comm, ← hq]
        exact polynomial_mod_eq_of_natDegree_lt (η : F) (natDegree_codewordToPoly_lt v)
      have hm := hmul_mem q
      rwa [hmod, polyToCodeword_codewordToPoly] at hm

end GeneratorPolynomial

/-! ### 2. Index set `Ω`, cyclotomic cosets, `-q` negation, and defining sets -/

section DefiningSetDefs

/-- The index set `Ω(r, n) = {1 + i * r | 0 ≤ i < n}` of exponents of the roots `δ ^ (1 + i * r)`
of `X ^ n - η`. -/
def omegaFinset (r n : ℕ) : Finset ℕ :=
  (Finset.range n).image (fun i ↦ 1 + i * r)

/-- Definitional characterization of `omegaFinset`. -/
theorem omegaFinset_def (r n : ℕ) :
    omegaFinset r n = (Finset.range n).image (fun i ↦ 1 + i * r) := by rfl

/-- Membership in `omegaFinset r n`. -/
@[simp]
theorem mem_omegaFinset {r n j : ℕ} :
    j ∈ omegaFinset r n ↔ ∃ i < n, 1 + i * r = j := by
  simp [omegaFinset]

/-- When `0 < r`, `omegaFinset r n` has cardinality `n`. -/
theorem card_omegaFinset {r : ℕ} (hr : 0 < r) (n : ℕ) :
    (omegaFinset r n).card = n := by
  rw [omegaFinset, Finset.card_image_of_injective]
  · exact Finset.card_range n
  · intro i₁ i₂ h
    dsimp only at h
    have hmul : i₁ * r = i₂ * r := Nat.add_left_cancel h
    exact Nat.eq_of_mul_eq_mul_right hr hmul

/-- Every element of `omegaFinset r n` (`2 ≤ r`) is strictly less than `r * n`. -/
theorem lt_mul_of_mem_omegaFinset {r n j : ℕ} (hr : 2 ≤ r) (hj : j ∈ omegaFinset r n) :
    j < r * n := by
  obtain ⟨i, hi, rfl⟩ := mem_omegaFinset.mp hj
  calc 1 + i * r < r + i * r := Nat.add_lt_add_right hr (i * r)
    _ = (i + 1) * r := by ring
    _ ≤ n * r := Nat.mul_le_mul_right r hi
    _ = r * n := mul_comm n r

/-- For `j ∈ omegaFinset r n` (`2 ≤ r`), `j % (r * n) = j`. -/
theorem mod_eq_of_mem_omegaFinset {r n j : ℕ} (hr : 2 ≤ r) (hj : j ∈ omegaFinset r n) :
    j % (r * n) = j :=
  Nat.mod_eq_of_lt (lt_mul_of_mem_omegaFinset hr hj)

/-- Every element of `omegaFinset r n` (`2 ≤ r`) leaves remainder `1` modulo `r`. -/
theorem mod_r_of_mem_omegaFinset {r n j : ℕ} (hr : 2 ≤ r) (hj : j ∈ omegaFinset r n) :
    j % r = 1 := by
  obtain ⟨i, -, rfl⟩ := mem_omegaFinset.mp hj
  rw [Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt hr

/-- Characterization of `omegaFinset r n` (`2 ≤ r`): `j ∈ omegaFinset r n ↔ j < r * n ∧ j % r = 1`.
-/
theorem mem_omegaFinset_iff_lt_and_mod {r n j : ℕ} (hr : 2 ≤ r) :
    j ∈ omegaFinset r n ↔ j < r * n ∧ j % r = 1 := by
  refine ⟨fun hj ↦ ⟨lt_mul_of_mem_omegaFinset hr hj, mod_r_of_mem_omegaFinset hr hj⟩, ?_⟩
  rintro ⟨hlt, hmod⟩
  rw [mem_omegaFinset]
  refine ⟨j / r, ?_, ?_⟩
  · by_contra hge
    have hle : r * n ≤ r * (j / r) := Nat.mul_le_mul_left r (Nat.le_of_not_lt hge)
    have hdiv := Nat.div_add_mod j r
    omega
  · have hdiv := Nat.div_add_mod j r
    rw [hmod, mul_comm] at hdiv
    omega

/-- The `q ^ 2`-cyclotomic coset of `j` modulo `m`, `{ (j * (q ^ 2) ^ t) % m | 0 ≤ t < max m 1 }`.
-/
def cyclotomicCoset (q m j : ℕ) : Finset ℕ :=
  (Finset.range (max m 1)).image (fun t ↦ (j * (q ^ 2) ^ t) % m)

/-- Definitional characterization of `cyclotomicCoset`. -/
theorem cyclotomicCoset_def (q m j : ℕ) :
    cyclotomicCoset q m j = (Finset.range (max m 1)).image (fun t ↦ (j * (q ^ 2) ^ t) % m) := by
  rfl

/-- Membership in `cyclotomicCoset q m j`. -/
@[simp]
theorem mem_cyclotomicCoset {q m j x : ℕ} :
    x ∈ cyclotomicCoset q m j ↔ ∃ t < max m 1, (j * (q ^ 2) ^ t) % m = x := by
  simp [cyclotomicCoset]

/-- For `j < m`, `j` belongs to its own `q ^ 2`-cyclotomic coset modulo `m`. -/
theorem self_mem_cyclotomicCoset {q m j : ℕ} (hj : j < m) :
    j ∈ cyclotomicCoset q m j := by
  rw [mem_cyclotomicCoset]
  refine ⟨0, by omega, ?_⟩
  simp [Nat.mod_eq_of_lt hj]

/-- If `Nat.Coprime (q ^ 2) m` (`0 < m`), `cyclotomicCoset q m j` is closed under multiplication by
`q ^ 2` modulo `m`. -/
theorem mul_sq_mod_mem_cyclotomicCoset {q m j x : ℕ} (hm : 0 < m) (hcop : Nat.Coprime (q ^ 2) m)
    (hx : x ∈ cyclotomicCoset q m j) :
    (x * q ^ 2) % m ∈ cyclotomicCoset q m j := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [mem_cyclotomicCoset] at hx ⊢
  obtain ⟨t, ht, rfl⟩ := hx
  have hmax : max m 1 = m := max_eq_left hm
  rw [hmax] at ht ⊢
  have hstep : ((j * (q ^ 2) ^ t) % m * q ^ 2) % m = (j * (q ^ 2) ^ (t + 1)) % m := by
    rw [Nat.mod_mul_mod, mul_assoc, ← pow_succ]
  rw [hstep]
  by_cases ht1 : t + 1 < m
  · exact ⟨t + 1, ht1, rfl⟩
  · have htm : t + 1 = m := by omega
    rw [htm]
    let u : (ZMod m)ˣ := ZMod.unitOfCoprime (q ^ 2) hcop
    have hcard_dvd : orderOf u ∣ Fintype.card (ZMod m)ˣ := orderOf_dvd_card
    have hlt_card : Fintype.card (ZMod m)ˣ ≤ m := by
      calc Fintype.card (ZMod m)ˣ ≤ Fintype.card (ZMod m) :=
            Fintype.card_le_of_injective Units.val (fun _ _ ↦ Units.ext)
        _ = m := ZMod.card m
    have hord_pos : 0 < orderOf u := orderOf_pos u
    have hord_le : orderOf u ≤ m := le_trans (Nat.le_of_dvd Fintype.card_pos hcard_dvd) hlt_card
    have hu_pow : (((q ^ 2 : ℕ) : ZMod m) ^ orderOf u) = 1 := by
      have h1 : (u ^ orderOf u : (ZMod m)ˣ) = 1 := pow_orderOf_eq_one u
      have hval := congrArg (Units.val : (ZMod m)ˣ → ZMod m) h1
      rwa [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at hval
    have hmod1 : (q ^ 2) ^ orderOf u % m = 1 % m := by
      have hu_cast : (((q ^ 2) ^ orderOf u : ℕ) : ZMod m) = 1 := by
        rwa [Nat.cast_pow]
      have hval := congrArg ZMod.val hu_cast
      rwa [ZMod.val_natCast, ZMod.val_one_eq_one_mod] at hval
    refine ⟨m - orderOf u, by omega, ?_⟩
    have hm_split : (q ^ 2) ^ m = (q ^ 2) ^ (m - orderOf u) * (q ^ 2) ^ orderOf u := by
      rw [← pow_add, Nat.sub_add_cancel hord_le]
    calc (j * (q ^ 2) ^ (m - orderOf u)) % m
        = (j * (q ^ 2) ^ (m - orderOf u) * 1) % m := by rw [mul_one]
      _ = (j * (q ^ 2) ^ (m - orderOf u) * (1 % m)) % m := by rw [Nat.mul_mod_mod]
      _ = (j * (q ^ 2) ^ (m - orderOf u) * ((q ^ 2) ^ orderOf u % m)) % m := by rw [hmod1]
      _ = (j * ((q ^ 2) ^ (m - orderOf u) * (q ^ 2) ^ orderOf u)) % m := by
          rw [Nat.mul_mod_mod, mul_assoc]
      _ = (j * (q ^ 2) ^ m) % m := by rw [hm_split]

/-- When `2 ≤ r`, `0 < n`, and `q ^ 2 % r = 1`, every `q ^ 2`-cyclotomic coset modulo `r * n` of an
element `j ∈ omegaFinset r n` is contained in `omegaFinset r n`. -/
theorem cyclotomicCoset_subset_omegaFinset {q r n j : ℕ} (hr : 2 ≤ r) (hn : 0 < n)
    (hmod : q ^ 2 % r = 1) (hj : j ∈ omegaFinset r n) :
    cyclotomicCoset q (r * n) j ⊆ omegaFinset r n := by
  intro x hx
  obtain ⟨t, -, rfl⟩ := mem_cyclotomicCoset.mp hx
  rw [mem_omegaFinset_iff_lt_and_mod hr]
  refine ⟨Nat.mod_lt _ (Nat.mul_pos (by omega) hn), ?_⟩
  have hpow_mod : (q ^ 2) ^ t % r = 1 := by
    have hmeq : q ^ 2 ≡ 1 [MOD r] := by rw [Nat.ModEq, hmod, Nat.mod_eq_of_lt hr]
    have hpt := hmeq.pow t
    rw [one_pow, Nat.ModEq, Nat.mod_eq_of_lt hr] at hpt
    exact hpt
  have hjmod : j % r = 1 := mod_r_of_mem_omegaFinset hr hj
  have hdvd : r ∣ r * n := dvd_mul_right r n
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mul_mod, hjmod, hpow_mod, one_mul, Nat.mod_eq_of_lt hr]

/-- When `(j * q ^ 2) % m = j` and `j < m`, the `q ^ 2`-cyclotomic coset of `j` modulo `m` is the
singleton `{j}`. -/
theorem cyclotomicCoset_eq_singleton_of_fixed {q m j : ℕ} (hj : j < m)
    (hfix : (j * q ^ 2) % m = j) :
    cyclotomicCoset q m j = {j} := by
  ext x
  rw [Finset.mem_singleton]
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx.symm ▸ self_mem_cyclotomicCoset hj⟩
  obtain ⟨t, -, heq⟩ := mem_cyclotomicCoset.mp hx
  rw [← heq]
  clear hx heq
  induction t with
  | zero => simp [Nat.mod_eq_of_lt hj]
  | succ t ih =>
    rw [pow_succ, ← mul_assoc, ← Nat.mod_mul_mod, ih, hfix]

/-- Negation-times-`q` modulo `m`, sending `z` to `((- (q * z : ℤ)) % m).toNat`, matching
`(-q * z) mod (r * n)` in Hermitian dual defining sets. -/
def negQMod (q m z : ℕ) : ℕ :=
  ((-(q * z : ℤ)) % (m : ℤ)).toNat

/-- Definitional characterization of `negQMod`. -/
theorem negQMod_def (q m z : ℕ) :
    negQMod q m z = ((-(q * z : ℤ)) % (m : ℤ)).toNat := by rfl

/-- When `0 < m`, `negQMod q m z < m` and `(negQMod q m z + q * z) % m = 0`. -/
theorem negQMod_lt_and_add_mod {q m z : ℕ} (hm : 0 < m) :
    negQMod q m z < m ∧ (negQMod q m z + q * z) % m = 0 := by
  have hmZ : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm
  have hnonneg : 0 ≤ (-(q * z : ℤ)) % (m : ℤ) := Int.emod_nonneg _ hmZ.ne'
  have hltZ : (-(q * z : ℤ)) % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos _ hmZ
  have hcast : (negQMod q m z : ℤ) = (-(q * z : ℤ)) % (m : ℤ) := by
    rw [negQMod, Int.toNat_of_nonneg hnonneg]
  refine ⟨?_, ?_⟩
  · zify
    rwa [hcast]
  · have hsumZ : ((negQMod q m z + q * z : ℕ) : ℤ) % (m : ℤ) = 0 := by
      push_cast
      rw [hcast, Int.add_emod, Int.emod_emod, ← Int.add_emod]
      simp
    exact_mod_cast hsumZ

/-- Explicit formula for `negQMod q m z` via `k * m - q * z` whenever `u < m` and
`u + q * z = k * m`. -/
theorem negQMod_eq_of_add_mul {q m z u k : ℕ} (hu : u < m) (heq : u + q * z = k * m) :
    negQMod q m z = u := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le u) hu
  obtain ⟨hlt, hmod0⟩ := negQMod_lt_and_add_mod (q := q) (z := z) hm
  have h1 : (negQMod q m z + q * z) % m = (u + q * z) % m := by
    rw [hmod0, heq, Nat.mul_mod_left]
  have hmeq : negQMod q m z ≡ u [MOD m] := Nat.ModEq.add_right_cancel' (q * z) h1
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hu] at hmeq

/-- The defining set `Z = {j ∈ Ω(r, n) | g(δ ^ j) = 0}` of a polynomial `g ∈ F[X]` with respect to
a root `δ ∈ K`. -/
noncomputable def definingSet {F K : Type*} [CommSemiring F] [CommSemiring K] [Algebra F K]
    (r n : ℕ) (δ : K) (g : F[X]) : Finset ℕ := by
  classical
  exact (omegaFinset r n).filter (fun j ↦ aeval (δ ^ j) g = 0)

/-- Definitional characterization of `definingSet`. -/
theorem definingSet_def {F K : Type*} [CommSemiring F] [CommSemiring K] [Algebra F K]
    [DecidableEq K] (r n : ℕ) (δ : K) (g : F[X]) :
    definingSet r n δ g = (omegaFinset r n).filter (fun j ↦ aeval (δ ^ j) g = 0) := by
  classical
  unfold definingSet
  congr

/-- Membership in `definingSet r n δ g`. -/
@[simp]
theorem mem_definingSet {F K : Type*} [CommSemiring F] [CommSemiring K] [Algebra F K]
    {r n : ℕ} {δ : K} {g : F[X]} {j : ℕ} :
    j ∈ definingSet r n δ g ↔ j ∈ omegaFinset r n ∧ aeval (δ ^ j) g = 0 := by
  classical
  unfold definingSet
  simp

/-- Every defining set is contained in `omegaFinset r n`. -/
theorem definingSet_subset_omegaFinset {F K : Type*} [CommSemiring F] [CommSemiring K] [Algebra F K]
    (r n : ℕ) (δ : K) (g : F[X]) :
    definingSet r n δ g ⊆ omegaFinset r n := by
  intro j hj
  exact (mem_definingSet.mp hj).1

end DefiningSetDefs

end Papers.arxiv_1403_7755
