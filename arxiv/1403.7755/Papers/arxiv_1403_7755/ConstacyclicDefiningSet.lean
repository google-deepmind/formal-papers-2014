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

public import PaperLib.InformationTheory.Coding.HermitianDual
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_1403_7755.ConstacyclicGenPoly

/-!
# Root Factorization of `X ^ n - η`, Dimension via Defining Sets, and Cyclotomic Realization

This module formalizes the root-factorization, dimension, and cyclotomic-coset realization theorems
for constacyclic codes from Section 2 (`main.tex:117-120`) of Liqi Wang and Shixin Zhu, *On the
Construction of Optimal Asymmetric Quantum Codes* (`arXiv:1403.7755v1`), building on
`Papers.«arxiv-1403.7755».ConstacyclicGenPoly`:

1. **Roots of `X ^ n - η` and defining-set factorization**: when `δ` is a primitive `r * n`-th root
   of unity in an extension field `K` of `F` satisfying `δ ^ n = algebraMap F K η` (so `ξ = δ ^ r`
   is a primitive `n`-th root of unity), `X ^ n - C (algebraMap F K η)` factors into distinct linear
   factors over `omegaFinset r n` (`X_pow_sub_C_eq_prod_omegaFinset`), every monic divisor
   `g ∣ X ^ n - C η` lifts to `∏ j ∈ definingSet r n δ g, (X - C (δ ^ j))`
   (`map_eq_prod_definingSet_of_monic_dvd`), and `Module.finrank F (cyclicCodeOfGenPoly n g) =
   n - (definingSet r n δ g).card` (`finrank_cyclicCodeOfGenPoly_eq_sub_card_definingSet`).
2. **Cyclotomic closure and realization over `𝔽_{q^2}`**: over a finite field `F` with
   `Nat.card F = q ^ 2`, every defining set is closed under `q ^ 2`-cyclotomic cosets modulo `r * n`
   (`cyclotomicCoset_subset_definingSet`), and every `q ^ 2`-cyclotomic-coset-closed subset
   `Z ⊆ omegaFinset r n` arises as `definingSet r n δ g` for a monic divisor `g ∣ X ^ n - C η`
   (`exists_monic_dvd_definingSet_eq`).

## Main declarations

* `Papers.«arxiv-1403.7755».isPrimitiveRoot_pow_of_mul`,
  `Papers.«arxiv-1403.7755».injOn_pow_omegaFinset`,
  `Papers.«arxiv-1403.7755».X_pow_sub_C_eq_prod_omegaFinset`: root factorization of `X ^ n - η`.
* `Papers.«arxiv-1403.7755».map_eq_prod_definingSet_of_monic_dvd`,
  `Papers.«arxiv-1403.7755».natDegree_eq_card_definingSet`,
  `Papers.«arxiv-1403.7755».finrank_cyclicCodeOfGenPoly_eq_sub_card_definingSet`: exact dimension
  `n - (definingSet r n δ g).card`.
* `Papers.«arxiv-1403.7755».aeval_pow_card_sq_eq`,
  `Papers.«arxiv-1403.7755».cyclotomicCoset_subset_definingSet`,
  `Papers.«arxiv-1403.7755».exists_monic_dvd_definingSet_eq`: cyclotomic-coset closure and
  realization of defining sets over `𝔽_{q^2}`.

## Source correspondence

* `main.tex` (`arXiv:1403.7755v1`), Section 2 (`main.tex:117-120`).
-/

public section

namespace Papers.arxiv_1403_7755

open Polynomial TauCeti

section FactorizationAndCyclotomicClosure

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

private lemma isCoprime_X_sub_C_of_ne {a b : K} (hab : a ≠ b) :
    IsCoprime (X - C a : K[X]) (X - C b) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  refine ⟨C (b - a)⁻¹, -C (b - a)⁻¹, ?_⟩
  calc C (b - a)⁻¹ * (X - C a) + -C (b - a)⁻¹ * (X - C b)
      = C (b - a)⁻¹ * ((X - C a) - (X - C b)) := by ring
    _ = C (b - a)⁻¹ * C (b - a) := by rw [sub_sub_sub_cancel_left, ← C_sub]
    _ = C ((b - a)⁻¹ * (b - a)) := by rw [← C_mul]
    _ = 1 := by rw [inv_mul_cancel₀ hba, C_1]

/-- If `δ` is a primitive `r * n`-th root of unity in `K` (`0 < r`, `0 < n`), then `ξ = δ ^ r` is a
primitive `n`-th root of unity. -/
theorem isPrimitiveRoot_pow_of_mul {r n : ℕ} (hr : 0 < r) (hn : 0 < n) {δ : K}
    (hδ : IsPrimitiveRoot δ (r * n)) :
    IsPrimitiveRoot (δ ^ r) n :=
  hδ.pow (Nat.mul_pos hr hn) rfl

/-- Distinct elements of `omegaFinset r n` give distinct powers `δ ^ j` of a primitive `r * n`-th
root of unity `δ` (`0 < r`). -/
theorem injOn_pow_omegaFinset {r n : ℕ} (hr : 0 < r) {δ : K}
    (hδ : IsPrimitiveRoot δ (r * n)) :
    Set.InjOn (fun j ↦ δ ^ j) (omegaFinset r n : Set ℕ) := by
  intro j₁ hj₁ j₂ hj₂ heq
  rw [Finset.mem_coe, mem_omegaFinset] at hj₁ hj₂
  obtain ⟨i₁, hi₁, rfl⟩ := hj₁
  obtain ⟨i₂, hi₂, rfl⟩ := hj₂
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le i₁) hi₁
  have hξ : IsPrimitiveRoot (δ ^ r) n := isPrimitiveRoot_pow_of_mul hr hn hδ
  have hδ0 : δ ≠ 0 := hδ.ne_zero (Nat.mul_pos hr hn).ne'
  have hmul : δ * (δ ^ r) ^ i₁ = δ * (δ ^ r) ^ i₂ := by
    calc δ * (δ ^ r) ^ i₁ = δ ^ 1 * δ ^ (i₁ * r) := by rw [pow_one, ← pow_mul, mul_comm r i₁]
      _ = δ ^ (1 + i₁ * r) := (pow_add _ _ _).symm
      _ = δ ^ (1 + i₂ * r) := heq
      _ = δ ^ 1 * δ ^ (i₂ * r) := pow_add _ _ _
      _ = δ * (δ ^ r) ^ i₂ := by rw [pow_one, ← pow_mul, mul_comm r i₂]
  have hpow_eq : (δ ^ r) ^ i₁ = (δ ^ r) ^ i₂ := mul_left_cancel₀ hδ0 hmul
  rw [hξ.pow_inj hi₁ hi₂ hpow_eq]

/-- **Factorization of `X ^ n - η` over `Ω(r, n)`** (`main.tex:117`): if `δ` is a primitive
`r * n`-th root of unity in `K` (`0 < r`, `0 < n`) with `δ ^ n = algebraMap F K η`, then
`X ^ n - C (algebraMap F K η) = ∏ j ∈ omegaFinset r n, (X - C (δ ^ j))`. -/
theorem X_pow_sub_C_eq_prod_omegaFinset {r n : ℕ} (hr : 0 < r) (hn : 0 < n) {η : F} {δ : K}
    (hδ : IsPrimitiveRoot δ (r * n)) (hη : δ ^ n = algebraMap F K η) :
    (X ^ n - C (algebraMap F K η) : K[X]) = ∏ j ∈ omegaFinset r n, (X - C (δ ^ j)) := by
  let P : K[X] := ∏ j ∈ omegaFinset r n, (X - C (δ ^ j))
  have hP_monic : P.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hP_deg : P.natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, card_omegaFinset hr n]
  have hXn_monic : (X ^ n - C (algebraMap F K η) : K[X]).Monic :=
    monic_X_pow_sub_C _ hn.ne'
  have hXn_deg : (X ^ n - C (algebraMap F K η) : K[X]).natDegree = n :=
    natDegree_X_pow_sub_C (a := algebraMap F K η)
  have hdvd : P ∣ (X ^ n - C (algebraMap F K η) : K[X]) := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro j₁ hj₁ j₂ hj₂ hne
      exact isCoprime_X_sub_C_of_ne fun heq ↦ hne (injOn_pow_omegaFinset hr hδ hj₁ hj₂ heq)
    · intro j hj
      rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C]
      obtain ⟨i, -, rfl⟩ := mem_omegaFinset.mp hj
      have h1 : (δ ^ (1 + i * r)) ^ n = δ ^ n * ((δ ^ (r * n)) ^ i) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        ring
      rw [h1, hδ.pow_eq_one, one_pow, mul_one, hη, sub_self]
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    exact hXn_monic.ne_zero hq
  have hq_monic : q.Monic := by
    have hm : (P * q).Monic := hq ▸ hXn_monic
    exact hP_monic.of_mul_monic_left hm
  have hq_deg : q.natDegree = 0 := by
    have hd := congrArg Polynomial.natDegree hq
    rw [hXn_deg, natDegree_mul hP_monic.ne_zero hq0, hP_deg] at hd
    omega
  have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg
  rw [hq, hq1, mul_one]

/-- Every monic divisor `g ∣ X ^ n - C η` lifts in `K[X]` to the product of `(X - C (δ ^ j))` over
its defining set `definingSet r n δ g`. -/
theorem map_eq_prod_definingSet_of_monic_dvd {r n : ℕ} (hr : 0 < r) (hn : 0 < n) {η : F} {δ : K}
    (hδ : IsPrimitiveRoot δ (r * n)) (hη : δ ^ n = algebraMap F K η) {g : F[X]}
    (hg_monic : g.Monic) (hg_dvd : g ∣ X ^ n - C η) :
    g.map (algebraMap F K) = ∏ j ∈ definingSet r n δ g, (X - C (δ ^ j)) := by
  classical
  obtain ⟨h, hh⟩ := hg_dvd
  have hmap_eq : g.map (algebraMap F K) * h.map (algebraMap F K) =
      ∏ j ∈ omegaFinset r n, (X - C (δ ^ j)) := by
    have hm := congrArg (Polynomial.map (algebraMap F K)) hh
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_mul] at hm
    exact hm.symm.trans (X_pow_sub_C_eq_prod_omegaFinset hr hn hδ hη)
  let Pg : K[X] := ∏ j ∈ definingSet r n δ g, (X - C (δ ^ j))
  let Ph : K[X] := ∏ j ∈ (omegaFinset r n) \ (definingSet r n δ g), (X - C (δ ^ j))
  have hPg_monic : Pg.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hPg_dvd : Pg ∣ g.map (algebraMap F K) := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro j₁ hj₁ j₂ hj₂ hne
      exact isCoprime_X_sub_C_of_ne fun heq ↦
        hne (injOn_pow_omegaFinset hr hδ
          (definingSet_subset_omegaFinset r n δ g hj₁)
          (definingSet_subset_omegaFinset r n δ g hj₂) heq)
    · intro j hj
      rw [dvd_iff_isRoot, IsRoot.def, eval_map, ← aeval_def]
      exact (mem_definingSet.mp hj).2
  have hPh_dvd : Ph ∣ h.map (algebraMap F K) := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro j₁ hj₁ j₂ hj₂ hne
      exact isCoprime_X_sub_C_of_ne fun heq ↦
        hne (injOn_pow_omegaFinset hr hδ
          (Finset.sdiff_subset hj₁) (Finset.sdiff_subset hj₂) heq)
    · intro j hj
      rw [Finset.mem_sdiff, mem_definingSet] at hj
      have hj_omega : j ∈ omegaFinset r n := hj.1
      have hj_not_g : aeval (δ ^ j) g ≠ 0 := fun h0 ↦ hj.2 ⟨hj_omega, h0⟩
      have hprod_eval := congrArg (Polynomial.eval (δ ^ j)) hmap_eq
      rw [eval_mul, eval_prod, Finset.prod_eq_zero hj_omega (by simp), eval_map, ← aeval_def,
        eval_map, ← aeval_def] at hprod_eval
      rw [dvd_iff_isRoot, IsRoot.def, eval_map, ← aeval_def]
      exact (mul_eq_zero.mp hprod_eval).resolve_left hj_not_g
  obtain ⟨ug, hug⟩ := hPg_dvd
  obtain ⟨uh, huh⟩ := hPh_dvd
  have hprod_split : Pg * Ph = ∏ j ∈ omegaFinset r n, (X - C (δ ^ j)) := by
    dsimp only [Pg, Ph]
    rw [mul_comm]
    exact Finset.prod_sdiff (definingSet_subset_omegaFinset r n δ g)
  have hP_ne : (∏ j ∈ omegaFinset r n, (X - C (δ ^ j)) : K[X]) ≠ 0 :=
    (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _).ne_zero
  have hug_uh : (∏ j ∈ omegaFinset r n, (X - C (δ ^ j))) * (ug * uh) =
      (∏ j ∈ omegaFinset r n, (X - C (δ ^ j))) * 1 := by
    calc (∏ j ∈ omegaFinset r n, (X - C (δ ^ j))) * (ug * uh)
        = (Pg * Ph) * (ug * uh) := by rw [hprod_split]
      _ = (Pg * ug) * (Ph * uh) := by ring
      _ = g.map (algebraMap F K) * h.map (algebraMap F K) := by rw [hug, huh]
      _ = (∏ j ∈ omegaFinset r n, (X - C (δ ^ j))) * 1 := by rw [hmap_eq, mul_one]
  have hu1 : ug * uh = 1 := mul_left_cancel₀ hP_ne hug_uh
  have hm_prod : (Pg * ug).Monic := hug ▸ hg_monic.map (algebraMap F K)
  have hug_monic : ug.Monic := hPg_monic.of_mul_monic_left hm_prod
  have hug_deg0 : ug.natDegree = 0 := by
    have hd := congrArg Polynomial.natDegree hu1
    rw [natDegree_mul (left_ne_zero_of_mul_eq_one hu1) (right_ne_zero_of_mul_eq_one hu1),
      natDegree_one] at hd
    omega
  have hug1 : ug = 1 := Polynomial.eq_one_of_monic_natDegree_zero hug_monic hug_deg0
  rw [hug, hug1, mul_one]

/-- Degree of a monic divisor `g ∣ X ^ n - C η` equals `(definingSet r n δ g).card`. -/
theorem natDegree_eq_card_definingSet {r n : ℕ} (hr : 0 < r) (hn : 0 < n) {η : F} {δ : K}
    (hδ : IsPrimitiveRoot δ (r * n)) (hη : δ ^ n = algebraMap F K η) {g : F[X]}
    (hg_monic : g.Monic) (hg_dvd : g ∣ X ^ n - C η) :
    g.natDegree = (definingSet r n δ g).card := by
  have hmap := map_eq_prod_definingSet_of_monic_dvd hr hn hδ hη hg_monic hg_dvd
  rw [← Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap F K)) g, hmap,
    natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]

/-- **Dimension formula via defining sets** (`main.tex:119`): if `g` is a monic divisor of
`X ^ n - C η`, then `Module.finrank F (cyclicCodeOfGenPoly n g) = n - (definingSet r n δ g).card`.
-/
theorem finrank_cyclicCodeOfGenPoly_eq_sub_card_definingSet {r n : ℕ} [NeZero n] (hr : 0 < r)
    {η : F} {δ : K} (hδ : IsPrimitiveRoot δ (r * n)) (hη : δ ^ n = algebraMap F K η) {g : F[X]}
    (hg_monic : g.Monic) (hg_dvd : g ∣ X ^ n - C η) :
    Module.finrank F (cyclicCodeOfGenPoly n g) = n - (definingSet r n δ g).card := by
  rw [finrank_cyclicCodeOfGenPoly_of_dvd_X_pow_sub_C hg_dvd,
    natDegree_eq_card_definingSet hr (NeZero.pos n) hδ hη hg_monic hg_dvd]

/-- Over a finite field `F` of cardinality `q ^ 2`, any polynomial `g ∈ F[X]` satisfies
`aeval (x ^ (q ^ 2)) g = (aeval x g) ^ (q ^ 2)` in any extension field `K`. -/
theorem aeval_pow_card_sq_eq {q : ℕ} [Finite F] (hq : Nat.card F = q ^ 2) (g : F[X]) (x : K) :
    aeval (x ^ (q ^ 2)) g = (aeval x g) ^ (q ^ 2) := by
  let _ := Fintype.ofFinite F
  obtain ⟨k, hp, hcard⟩ := FiniteField.card F (ringChar F)
  have hcard' : q ^ 2 = ringChar F ^ (k : ℕ) :=
    hq.symm.trans (Nat.card_eq_fintype_card.trans hcard)
  have : Fact (ringChar F).Prime := ⟨hp⟩
  have : CharP K (ringChar F) :=
    charP_of_injective_algebraMap (RingHom.injective (algebraMap F K)) (ringChar F)
  induction g using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, map_add, ih₁, ih₂, hcard', add_pow_char_pow]
  | monomial m a =>
    have ha_pow : a ^ (q ^ 2) = a := by
      rw [← hq, Nat.card_eq_fintype_card]
      exact FiniteField.pow_card a
    rw [aeval_monomial, aeval_monomial, mul_pow, ← map_pow, ha_pow, ← pow_mul, ← pow_mul,
      mul_comm (q ^ 2) m]

/-- The defining set of any polynomial `g ∈ F[X]` (`Nat.card F = q ^ 2`) is closed under
`q ^ 2`-cyclotomic cosets modulo `r * n` (`2 ≤ r`, `q ^ 2 % r = 1`). -/
theorem cyclotomicCoset_subset_definingSet {q r n : ℕ} [Finite F] (hq : Nat.card F = q ^ 2)
    (hr : 2 ≤ r) (hn : 0 < n) (hmod : q ^ 2 % r = 1) {δ : K} (hδ : IsPrimitiveRoot δ (r * n))
    (g : F[X]) {j : ℕ} (hj : j ∈ definingSet r n δ g) :
    cyclotomicCoset q (r * n) j ⊆ definingSet r n δ g := by
  obtain ⟨hj_om, hj_root⟩ := mem_definingSet.mp hj
  intro x hx
  refine mem_definingSet.mpr ⟨cyclotomicCoset_subset_omegaFinset hr hn hmod hj_om hx, ?_⟩
  obtain ⟨t, -, heq⟩ := mem_cyclotomicCoset.mp hx
  rw [← heq]
  clear hx heq
  rw [pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hδ.pow_eq_one]
  induction t with
  | zero => simpa using hj_root
  | succ t ih =>
    rw [pow_succ, ← mul_assoc, pow_mul, aeval_pow_card_sq_eq hq, ih,
      zero_pow (pow_ne_zero 2 (FiniteField.ne_zero_of_natCard_eq_sq hq))]

/-- **Existence of generator polynomial for any `q ^ 2`-cyclotomic-coset-closed subset `Z ⊆ Ω`**
(`main.tex:119`): if `F` has cardinality `q ^ 2`, `2 ≤ r`, `0 < n`, `Nat.Coprime q (r * n)`,
`δ` is a primitive `r * n`-th root of unity in `K` with `δ ^ n = algebraMap F K η`, and
`Z ⊆ omegaFinset r n` is closed under `q ^ 2`-cyclotomic cosets modulo `r * n`, then there exists a
monic divisor `g ∣ X ^ n - C η` in `F[X]` with `definingSet r n δ g = Z`. -/
theorem exists_monic_dvd_definingSet_eq {q r n : ℕ} [Finite F] (hq : Nat.card F = q ^ 2)
    (hr : 2 ≤ r) (hn : 0 < n) (hcop : Nat.Coprime q (r * n)) {η : F} {δ : K}
    (hδ : IsPrimitiveRoot δ (r * n)) (hη : δ ^ n = algebraMap F K η) {Z : Finset ℕ}
    (hZ_sub : Z ⊆ omegaFinset r n)
    (hZ_closed : ∀ j ∈ Z, cyclotomicCoset q (r * n) j ⊆ Z) :
    ∃ g : F[X], g.Monic ∧ g ∣ X ^ n - C η ∧ definingSet r n δ g = Z := by
  classical
  let _ := Fintype.ofFinite F
  obtain ⟨k_ch, hp, hcard⟩ := FiniteField.card F (ringChar F)
  have hcard' : q ^ 2 = ringChar F ^ (k_ch : ℕ) :=
    hq.symm.trans (Nat.card_eq_fintype_card.trans hcard)
  have : Fact (ringChar F).Prime := ⟨hp⟩
  have : CharP K (ringChar F) :=
    charP_of_injective_algebraMap (RingHom.injective (algebraMap F K)) (ringChar F)
  let G : K[X] := ∏ j ∈ Z, (X - C (δ ^ j))
  have hG_monic : G.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hcop_sq : Nat.Coprime (q ^ 2) (r * n) := hcop.pow_left 2
  let f : ℕ → ℕ := fun j ↦ (j * q ^ 2) % (r * n)
  have hf_maps : Set.MapsTo f (Z : Set ℕ) (Z : Set ℕ) := by
    intro j hj
    have hj_lt : j < r * n := lt_mul_of_mem_omegaFinset hr (hZ_sub hj)
    exact hZ_closed j hj (mul_sq_mod_mem_cyclotomicCoset (Nat.mul_pos (by omega) hn) hcop_sq
      (self_mem_cyclotomicCoset hj_lt))
  have hf_inj : Set.InjOn f (Z : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have hlt₁ : j₁ < r * n := lt_mul_of_mem_omegaFinset hr (hZ_sub hj₁)
    have hlt₂ : j₂ < r * n := lt_mul_of_mem_omegaFinset hr (hZ_sub hj₂)
    have hmeq : j₁ * q ^ 2 ≡ j₂ * q ^ 2 [MOD r * n] := heq
    have hmeq' : j₁ ≡ j₂ [MOD r * n] := Nat.ModEq.cancel_right_of_coprime hcop_sq.symm hmeq
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hmeq'
  have hf_bij : Set.BijOn f (Z : Set ℕ) (Z : Set ℕ) :=
    ⟨hf_maps, hf_inj, Finset.surjOn_of_injOn_of_card_le f hf_maps hf_inj le_rfl⟩
  have hcoeff_pow : ∀ m : ℕ, (G.coeff m) ^ (q ^ 2) = G.coeff m := by
    let σ : K →+* K := iterateFrobenius K (ringChar F) (k_ch : ℕ)
    have hσ_apply : ∀ x : K, σ x = x ^ (q ^ 2) := fun x ↦ by
      rw [hcard']
      exact iterateFrobenius_def (R := K) (p := ringChar F) (n := (k_ch : ℕ)) x
    have hmapG : G.map σ = G := by
      dsimp only [G]
      rw [Polynomial.map_prod]
      have hterm : ∀ j ∈ Z, (X - C (δ ^ j) : K[X]).map σ = X - C (δ ^ (f j)) := by
        intro j _
        rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hσ_apply, ← pow_mul]
        congr 2
        exact (pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hδ.pow_eq_one).symm
      rw [Finset.prod_congr rfl hterm]
      exact Finset.prod_bij (fun j _ ↦ f j) (fun j hj ↦ hf_maps hj)
        (fun j₁ hj₁ j₂ hj₂ h ↦ hf_inj hj₁ hj₂ h)
        (fun y hy ↦ by
          obtain ⟨x, hx, rfl⟩ := hf_bij.2.2 hy
          exact ⟨x, hx, rfl⟩)
        (fun _ _ ↦ rfl)
    intro m
    have hc := congrArg (fun p : K[X] ↦ p.coeff m) hmapG
    rwa [Polynomial.coeff_map, hσ_apply] at hc
  have hmem_range : ∀ x : K, x ^ (q ^ 2) = x → x ∈ Set.range (algebraMap F K) := by
    intro x hx
    let S : Finset K := Finset.univ.image (algebraMap F K)
    have hS_card : S.card = q ^ 2 := by
      rw [Finset.card_image_of_injective _ (RingHom.injective (algebraMap F K)), Finset.card_univ,
        ← Nat.card_eq_fintype_card, hq]
    let R_poly : K[X] := X ^ (q ^ 2) - X
    have hR_deg : R_poly.natDegree = q ^ 2 := by
      have hq1 : 1 < q ^ 2 := by
        have := FiniteField.one_lt_of_natCard_eq_sq hq
        nlinarith
      dsimp [R_poly]
      rw [natDegree_sub_eq_left_of_natDegree_lt]
      · exact natDegree_X_pow (q ^ 2)
      · rw [natDegree_X_pow, natDegree_X]
        exact hq1
    have hR_ne : R_poly ≠ 0 := by
      have hq_pos := FiniteField.one_lt_of_natCard_eq_sq hq
      intro h0
      have hd := congrArg Polynomial.natDegree h0
      rw [hR_deg, natDegree_zero] at hd
      nlinarith
    have hS_sub : S ⊆ R_poly.roots.toFinset := by
      intro y hy
      rw [Multiset.mem_toFinset, mem_roots hR_ne, IsRoot.def]
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
      dsimp [R_poly]
      rw [eval_sub, eval_pow, eval_X, ← map_pow]
      have ha : a ^ (q ^ 2) = a := by
        rw [← hq, Nat.card_eq_fintype_card]
        exact FiniteField.pow_card a
      rw [ha, sub_self]
    have hcard_roots : R_poly.roots.toFinset.card ≤ q ^ 2 :=
      le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' R_poly) hR_deg.le)
    have hS_eq : S = R_poly.roots.toFinset :=
      Finset.eq_of_subset_of_card_le hS_sub (by omega)
    have hx_root : x ∈ R_poly.roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hR_ne, IsRoot.def]
      dsimp [R_poly]
      rw [eval_sub, eval_pow, eval_X, hx, sub_self]
    rw [← hS_eq] at hx_root
    obtain ⟨a, -, ha_eq⟩ := Finset.mem_image.mp hx_root
    exact ⟨a, ha_eq⟩
  let g_coeff : ℕ → F := fun m ↦
    if hm : m ≤ G.natDegree then (hmem_range (G.coeff m) (hcoeff_pow m)).choose else 0
  let g : F[X] := ∑ m ∈ Finset.range (G.natDegree + 1), monomial m (g_coeff m)
  have hg_map : g.map (algebraMap F K) = G := by
    ext m
    rw [Polynomial.coeff_map]
    change algebraMap F K ((Polynomial.lcoeff F m)
      (∑ b ∈ Finset.range (G.natDegree + 1), monomial b (g_coeff b))) = G.coeff m
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, coeff_monomial]
    by_cases hm : m ≤ G.natDegree
    · rw [Finset.sum_eq_single m]
      · rw [Finsupp.single_eq_same]
        dsimp only [g_coeff]
        rw [dite_eq_left hm]
        exact (hmem_range (G.coeff m) (hcoeff_pow m)).choose_spec
      · intro b _ hbm
        simp [hbm]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hnot
    · rw [Finset.sum_eq_zero, map_zero]
      · symm
        exact coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hm)
      · intro b hb
        have hb_le : b ≤ G.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
        have hbm : b ≠ m := by omega
        simp [hbm]
  have hg_monic : g.Monic := by
    have hdeg_map :=
      Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap F K)) g
    rw [Polynomial.Monic, Polynomial.leadingCoeff, ← hdeg_map]
    apply RingHom.injective (algebraMap F K)
    rw [map_one, ← Polynomial.coeff_map, hg_map]
    exact hG_monic.leadingCoeff
  have hG_dvd : G ∣ (X ^ n - C (algebraMap F K η) : K[X]) := by
    rw [X_pow_sub_C_eq_prod_omegaFinset (by omega) hn hδ hη]
    exact Finset.prod_dvd_prod_of_subset Z (omegaFinset r n) (fun j ↦ X - C (δ ^ j)) hZ_sub
  have hg_dvd : g ∣ X ^ n - C η := by
    rw [← Polynomial.map_dvd_map' (algebraMap F K), hg_map]
    simpa using hG_dvd
  refine ⟨g, hg_monic, hg_dvd, ?_⟩
  ext j
  rw [mem_definingSet]
  constructor
  · rintro ⟨_, hroot⟩
    rw [aeval_def, ← eval_map, hg_map, eval_prod, Finset.prod_eq_zero_iff] at hroot
    obtain ⟨z, hzZ, hz0⟩ := hroot
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hz0
    have heq := injOn_pow_omegaFinset (by omega) hδ ‹j ∈ omegaFinset r n› (hZ_sub hzZ) hz0
    rwa [heq]
  · intro hjZ
    refine ⟨hZ_sub hjZ, ?_⟩
    rw [aeval_def, ← eval_map, hg_map, eval_prod]
    exact Finset.prod_eq_zero hjZ (by simp)

end FactorizationAndCyclotomicClosure

end Papers.arxiv_1403_7755
