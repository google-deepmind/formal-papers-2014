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

public import PaperLib.InformationTheory.Coding.BCHBound
public import PaperLib.InformationTheory.Coding.SingletonBound
public import Papers.arxiv_1403_7755.ConstacyclicDefiningSet

/-!
# Constacyclic BCH Bound, Singleton Bound, Inclusion Reversal, and Hermitian Dual Defining Sets

This module formalizes the remaining Section 2 results (`main.tex:119-130`) of Liqi Wang and
Shixin Zhu, *On the Construction of Optimal Asymmetric Quantum Codes* (`arXiv:1403.7755v1`),
building on `Papers.«arxiv-1403.7755».ConstacyclicDefiningSet`:

1. **BCH bound, Singleton bound, and inclusion reversal**:
   * `constacyclic_bch_bound` (Theorem 2.1): if `g` vanishes at `δ ^ ((b + i * r) % (r * n))` for
     `0 ≤ i < d - 1` (`2 ≤ d`) and `cyclicCodeOfGenPoly n g ≠ ⊥`, then
     `d ≤ (cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist` (with `b = 1` Corollary
     `constacyclic_bch_bound_one`).
   * `linearCode_singleton_bound` (Proposition 2.2): `Module.finrank F L +
     (L : Set (Fin n → F)).hammingMinDist ≤ n + 1` for `L ≠ ⊥`, plus
     `hammingMinDist_eq_of_finrank_eq_sub` deducing exact MDS parameters `[n, n - m, m + 1]`
     whenever the BCH lower bound reaches `m + 1`.
   * `cyclicCodeOfGenPoly_le_iff_definingSet_subset` (Lemma 2.3): for monic divisors
     `g₁, g₂ ∣ X ^ n - C η`, `cyclicCodeOfGenPoly n g₁ ≤ cyclicCodeOfGenPoly n g₂ ↔
     definingSet r n δ g₂ ⊆ definingSet r n δ g₁`.
2. **Hermitian dual generator polynomial and defining set**: over a finite field `F` with
   `Nat.card F = q ^ 2`, `Nat.Coprime q n`, and `(η : F) ^ (q + 1) = 1`,
   `Submodule.hermitianDual q hq (cyclicCodeOfGenPoly n g)` equals `cyclicCodeOfGenPoly n gᴴ` for a
   monic divisor `gᴴ ∣ X ^ n - C (η : F)` with defining set
   `{z ∈ omegaFinset r n | negQMod q (r * n) z ∉ definingSet r n δ g}`, and `L` contains its
   Hermitian dual (`Submodule.hermitianDual q hq L ≤ L`) iff `definingSet r n δ g` is disjoint from
   its `negQMod q (r * n)` image.

## Main declarations

* `Papers.«arxiv-1403.7755».constacyclic_bch_bound`,
  `Papers.«arxiv-1403.7755».constacyclic_bch_bound_one`: BCH bound for constacyclic codes
  (Theorem 2.1).
* `Papers.«arxiv-1403.7755».linearCode_singleton_bound`: Singleton bound (Proposition 2.2).
* `Papers.«arxiv-1403.7755».hammingMinDist_eq_of_finrank_eq_sub`: exact MDS minimum distance from
  matching BCH and Singleton bounds.
* `Papers.«arxiv-1403.7755».cyclicCodeOfGenPoly_le_iff_definingSet_subset`: inclusion reversal
  (Lemma 2.3).
* `Papers.«arxiv-1403.7755».hermitianInner_constacyclicShift`,
  `Papers.«arxiv-1403.7755».isConstacyclicCode_hermitianDual`,
  `Papers.«arxiv-1403.7755».exists_monic_dvd_hermitianDual_definingSet_eq`,
  `Papers.«arxiv-1403.7755».hermitianDual_le_iff_disjoint_negQImage`: Hermitian dual preservation,
  defining set formula, and dual-containment criterion.

## Source correspondence

* `main.tex` (`arXiv:1403.7755v1`), Section 2:
  * Theorem 2.1 (`main.tex:123`): `constacyclic_bch_bound`, `constacyclic_bch_bound_one`.
  * Proposition 2.2 (`main.tex:125`): `linearCode_singleton_bound`.
  * Lemma 2.3 (`main.tex:127`): `cyclicCodeOfGenPoly_le_iff_definingSet_subset`.
  * Hermitian dual defining set (`main.tex:119`):
    `exists_monic_dvd_hermitianDual_definingSet_eq`, `hermitianDual_le_iff_disjoint_negQImage`.
-/

public section

namespace Papers.arxiv_1403_7755

open Polynomial TauCeti

/-! ### 1. BCH bound, Singleton bound, and inclusion reversal (Section 2 theorems) -/

section Section2Theorems

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- **Theorem 2.1 (General BCH bound for constacyclic codes)**: let `δ` be a primitive `r * n`-th
root of unity in an extension field `K` of `F` (`0 < r`, `n ≠ 0`), `2 ≤ d`, and
`cyclicCodeOfGenPoly n g ≠ ⊥`. If `g` vanishes at `δ ^ ((b + i * r) % (r * n))` for all
`0 ≤ i < d - 1`, then `d ≤ (cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist`. -/
theorem constacyclic_bch_bound [DecidableEq F] {r n : ℕ} [NeZero n] (hr : 0 < r) {δ : K}
    (hδ : IsPrimitiveRoot δ (r * n)) {b d : ℕ} (hd : 2 ≤ d) {g : F[X]}
    (hne : cyclicCodeOfGenPoly n g ≠ ⊥)
    (hroots : ∀ i ∈ Finset.range (d - 1), aeval (δ ^ ((b + i * r) % (r * n))) g = 0) :
    d ≤ (cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist := by
  classical
  have hn : 0 < n := NeZero.pos n
  have hξ : IsPrimitiveRoot (δ ^ r) n := isPrimitiveRoot_pow_of_mul hr hn hδ
  have hne' : (cyclicCodeOfGenPoly n g).toAddSubgroup ≠ ⊥ := fun hbot ↦
    hne (Submodule.ext fun v ↦
      by simpa [Submodule.mem_toAddSubgroup] using SetLike.ext_iff.mp hbot v)
  refine (Set.le_hammingMinDist_iff_hammingNorm hne').mpr fun v hv hv0 ↦ ?_
  obtain ⟨q, hq⟩ := mem_cyclicCodeOfGenPoly.mp hv
  let v' : Fin n → K := fun idx ↦ algebraMap F K (v idx) * δ ^ (b * (idx : ℕ))
  have hδ0 : δ ≠ 0 := hδ.ne_zero (Nat.mul_pos hr hn).ne'
  have hsupp : ∀ idx : Fin n, v' idx = 0 ↔ v idx = 0 := by
    intro idx
    dsimp [v']
    rw [mul_eq_zero, or_iff_left (pow_ne_zero _ hδ0)]
    exact map_eq_zero_iff (algebraMap F K) (RingHom.injective (algebraMap F K))
  have hv'0 : v' ≠ 0 := by
    intro h0
    apply hv0
    ext idx
    exact (hsupp idx).mp (congrFun h0 idx)
  have hwt_eq : hammingNorm v' = hammingNorm v := by
    simp only [hammingNorm]
    congr 1
    ext idx
    simp [hsupp idx]
  have hv'_roots : ∀ i ∈ Finset.range (d - 1),
      aeval ((δ ^ r) ^ (0 + i)) (codewordToPoly v') = 0 := by
    intro i hi
    rw [zero_add, aeval_def, Algebra.algebraMap_self, ← eval, eval_codewordToPoly]
    have hr_root := hroots i hi
    have hpow_mod : δ ^ ((b + i * r) % (r * n)) = δ ^ (b + i * r) :=
      pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hδ.pow_eq_one
    rw [hpow_mod] at hr_root
    have hv_eval : aeval (δ ^ (b + i * r)) (codewordToPoly v) = 0 := by
      rw [hq, map_mul, hr_root, zero_mul]
    rw [aeval_codewordToPoly] at hv_eval
    convert hv_eval using 1
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    dsimp [v']
    rw [← pow_mul, ← pow_mul, mul_assoc, ← pow_add, ← pow_mul]
    congr 2
    ring
  have hbound := add_one_le_hammingNorm_of_aeval_primitiveRoot_pow_eq_zero hξ hv'0 hv'_roots
  rw [hwt_eq] at hbound
  omega

/-- **Theorem 2.1 (`main.tex:123`, `b = 1` specialization)**: if `g` vanishes at `δ ^ (1 + i * r)`
for `0 ≤ i ≤ d - 2` (`2 ≤ d`) and `cyclicCodeOfGenPoly n g ≠ ⊥`, then the minimum Hamming distance
of `cyclicCodeOfGenPoly n g` is at least `d`. -/
theorem constacyclic_bch_bound_one [DecidableEq F] {r n : ℕ} [NeZero n] (hr : 0 < r) {δ : K}
    (hδ : IsPrimitiveRoot δ (r * n)) {d : ℕ} (hd : 2 ≤ d) {g : F[X]}
    (hne : cyclicCodeOfGenPoly n g ≠ ⊥)
    (hroots : ∀ i ∈ Finset.range (d - 1), aeval (δ ^ (1 + i * r)) g = 0) :
    d ≤ (cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist := by
  refine constacyclic_bch_bound (b := 1) hr hδ hd hne fun i hi ↦ ?_
  rw [pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hδ.pow_eq_one]
  exact hroots i hi

omit [Field K] [Algebra F K] in
/-- **Proposition 2.2 (Singleton bound, `main.tex:125`)**: for every nonzero `[n, k, d]` linear
code `L : LinearCode F (Fin n)`, `Module.finrank F L ≤ n - d + 1` (stated subtraction-safely as
`Module.finrank F L + (L : Set (Fin n → F)).hammingMinDist ≤ n + 1`). -/
theorem linearCode_singleton_bound [DecidableEq F] {n : ℕ} {L : LinearCode F (Fin n)}
    (hL : L ≠ ⊥) :
    Module.finrank F L + (L : Set (Fin n → F)).hammingMinDist ≤ n + 1 := by
  simpa using finrank_add_hammingMinDist_le_card_add_one hL

omit [Field K] [Algebra F K] in
/-- Combining the BCH lower bound `m + 1 ≤ d` with the Singleton upper bound yields exact minimum
distance `d = m + 1` whenever `Module.finrank F L = n - m` and `m < n`. -/
theorem hammingMinDist_eq_of_finrank_eq_sub [DecidableEq F] {n m : ℕ} {L : LinearCode F (Fin n)}
    (hm : m < n) (hdim : Module.finrank F L = n - m)
    (hbch : m + 1 ≤ (L : Set (Fin n → F)).hammingMinDist) :
    L ≠ ⊥ ∧ (L : Set (Fin n → F)).hammingMinDist = m + 1 := by
  have hne : L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  have hsing := linearCode_singleton_bound hne
  rw [hdim] at hsing
  exact ⟨hne, by omega⟩

/-- **Lemma 2.3 (`main.tex:127`)**: for monic divisors `g₁, g₂ ∣ X ^ n - C η`,
`cyclicCodeOfGenPoly n g₁ ≤ cyclicCodeOfGenPoly n g₂ ↔
definingSet r n δ g₂ ⊆ definingSet r n δ g₁`. -/
theorem cyclicCodeOfGenPoly_le_iff_definingSet_subset {r n : ℕ} [NeZero n] (hr : 0 < r) {η : F}
    {δ : K} (hδ : IsPrimitiveRoot δ (r * n)) (hη : δ ^ n = algebraMap F K η) {g₁ g₂ : F[X]}
    (hg₁_monic : g₁.Monic) (hg₁_dvd : g₁ ∣ X ^ n - C η)
    (hg₂_monic : g₂.Monic) (hg₂_dvd : g₂ ∣ X ^ n - C η) :
    cyclicCodeOfGenPoly n g₁ ≤ cyclicCodeOfGenPoly n g₂ ↔
      definingSet r n δ g₂ ⊆ definingSet r n δ g₁ := by
  have hn : 0 < n := NeZero.pos n
  have hdvd_iff : g₂ ∣ g₁ ↔ definingSet r n δ g₂ ⊆ definingSet r n δ g₁ := by
    rw [← Polynomial.map_dvd_map' (algebraMap F K),
      map_eq_prod_definingSet_of_monic_dvd hr hn hδ hη hg₁_monic hg₁_dvd,
      map_eq_prod_definingSet_of_monic_dvd hr hn hδ hη hg₂_monic hg₂_dvd]
    constructor
    · intro hdvd j hj
      have hev : (∏ z ∈ definingSet r n δ g₂, (X - C (δ ^ z) : K[X])).eval (δ ^ j) = 0 := by
        rw [eval_prod]
        exact Finset.prod_eq_zero hj (by simp)
      obtain ⟨q, hq⟩ := hdvd
      have hev1 := congrArg (Polynomial.eval (δ ^ j)) hq
      rw [eval_mul, hev, zero_mul, eval_prod, Finset.prod_eq_zero_iff] at hev1
      obtain ⟨z, hz, hz0⟩ := hev1
      rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hz0
      have heq := injOn_pow_omegaFinset hr hδ
        (definingSet_subset_omegaFinset r n δ g₂ hj)
        (definingSet_subset_omegaFinset r n δ g₁ hz) hz0
      rwa [heq]
    · intro hsub
      exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  rw [← hdvd_iff]
  refine ⟨?_, fun hdvd ↦ cyclicCodeOfGenPoly_antitone hdvd⟩
  intro hle
  by_cases hg₁_lt : g₁.natDegree < n
  · have hmem₁ : polyToCodeword n g₁ ∈ cyclicCodeOfGenPoly n g₁ := by
      rw [mem_cyclicCodeOfGenPoly, codewordToPoly_polyToCodeword_of_natDegree_lt hg₁_lt]
    have hmem₂ := hle hmem₁
    rwa [mem_cyclicCodeOfGenPoly, codewordToPoly_polyToCodeword_of_natDegree_lt hg₁_lt] at hmem₂
  · have hg₁_le : g₁.natDegree ≤ n := natDegree_le_of_dvd_X_pow_sub_C hg₁_dvd
    have hg₁_deg_eq : g₁.natDegree = n := by omega
    obtain ⟨u, hu⟩ := hg₁_dvd
    have hu0 : u ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hu
      exact (monic_X_pow_sub_C η hn.ne').ne_zero hu
    have hm_prod : (g₁ * u).Monic := hu ▸ monic_X_pow_sub_C η hn.ne'
    have hu_monic : u.Monic := hg₁_monic.of_mul_monic_left hm_prod
    have hu_deg : u.natDegree = 0 := by
      have hd := congrArg Polynomial.natDegree hu
      rw [natDegree_X_pow_sub_C, natDegree_mul hg₁_monic.ne_zero hu0, hg₁_deg_eq] at hd
      omega
    have hu1 : u = 1 := Polynomial.eq_one_of_monic_natDegree_zero hu_monic hu_deg
    have hg₁_eq : g₁ = X ^ n - C η := by rw [hu, hu1, mul_one]
    rwa [hg₁_eq]

end Section2Theorems

/-! ### 2. Hermitian dual of a constacyclic code and dual-containment criterion -/

section HermitianDualConstacyclic

variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]

omit [Finite F] [Field K] [Algebra F K] in
/-- When `(η : F) ^ (q + 1) = 1`, the `η`-constacyclic shift preserves
`CodingTheory.hermitianInner q`. -/
theorem hermitianInner_constacyclicShift {q n : ℕ} {η : Fˣ}
    (hη_norm : (η : F) ^ (q + 1) = 1) (x y : Fin n → F) :
    CodingTheory.hermitianInner q (constacyclicShift F n η x) (constacyclicShift F n η y) =
      CodingTheory.hermitianInner q x y := by
  cases n with
  | zero => simp [CodingTheory.hermitianInner_def]
  | succ m =>
    rw [CodingTheory.hermitianInner_def, CodingTheory.hermitianInner_def]
    have hperm : ∑ i : Fin (m + 1),
        (constacyclicShift F (m + 1) η x i) ^ q * constacyclicShift F (m + 1) η y i =
        ∑ j : Fin (m + 1),
          (constacyclicShift F (m + 1) η x (cyclicShiftPerm (m + 1) j)) ^ q *
            constacyclicShift F (m + 1) η y (cyclicShiftPerm (m + 1) j) :=
      (Equiv.sum_comp (cyclicShiftPerm (m + 1)) _).symm
    rw [hperm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [constacyclicShift_apply, constacyclicShift_apply, Equiv.symm_apply_apply]
    split_ifs with hj0
    · rw [mul_pow]
      calc (x j ^ q * (η : F) ^ q) * (y j * (η : F))
          = (x j ^ q * y j) * (η : F) ^ (q + 1) := by rw [pow_succ]; ring
        _ = x j ^ q * y j := by rw [hη_norm, mul_one]
    · rfl

omit [Field K] [Algebra F K] in
/-- When `(η : F) ^ (q + 1) = 1`, the Hermitian dual of an `η`-constacyclic code is again
`η`-constacyclic. -/
theorem isConstacyclicCode_hermitianDual {q n : ℕ} (hq : Nat.card F = q ^ 2) {η : Fˣ}
    (hη_norm : (η : F) ^ (q + 1) = 1) {L : LinearCode F (Fin n)} (hL : IsConstacyclicCode η L) :
    IsConstacyclicCode η (Submodule.hermitianDual q hq L) := by
  have hsurj : ∀ x ∈ L, ∃ u ∈ L, constacyclicShift F n η u = x := by
    have hlin_inj : Function.Injective (constacyclicShift F n η) :=
      (constacyclicShiftEquiv F n η).injective
    let fL : L →ₗ[F] L := (constacyclicShift F n η).restrict fun u hu ↦ hL u hu
    have hfL_inj : Function.Injective fL := fun u₁ u₂ h ↦
      Subtype.ext (hlin_inj (congrArg Subtype.val h))
    have hfL_surj : Function.Surjective fL := LinearMap.surjective_of_injective hfL_inj
    intro x hx
    obtain ⟨⟨u, hu⟩, heq⟩ := hfL_surj ⟨x, hx⟩
    exact ⟨u, hu, congrArg Subtype.val heq⟩
  intro y hy
  rw [Submodule.mem_hermitianDual] at hy ⊢
  intro x hx
  obtain ⟨u, hu, rfl⟩ := hsurj x hx
  rw [hermitianInner_constacyclicShift hη_norm]
  exact hy u hu

/-- **Hermitian dual defining set (`main.tex:119`)**: over a finite field `F` of cardinality `q ^ 2`
with `(η : F) ^ (q + 1) = 1`, for any monic divisor `g ∣ X ^ n - C (η : F)` (`2 ≤ r`, `n ≠ 0`) with
`Nat.Coprime q n`, `Submodule.hermitianDual q hq (cyclicCodeOfGenPoly n g)` equals
`cyclicCodeOfGenPoly n gᴴ` for a monic divisor `gᴴ ∣ X ^ n - C (η : F)` with defining set
`{z ∈ omegaFinset r n | negQMod q (r * n) z ∉ definingSet r n δ g}`. -/
theorem exists_monic_dvd_hermitianDual_definingSet_eq {q r n : ℕ} [NeZero n]
    (hq : Nat.card F = q ^ 2) (hr : 2 ≤ r) (hcop_n : Nat.Coprime q n) {η : Fˣ}
    (hη_norm : (η : F) ^ (q + 1) = 1) {δ : K} (hδ : IsPrimitiveRoot δ (r * n))
    (hη : δ ^ n = algebraMap F K (η : F)) {g : F[X]} (hg_monic : g.Monic)
    (hg_dvd : g ∣ X ^ n - C (η : F)) :
    ∃ gH : F[X], gH.Monic ∧ gH ∣ X ^ n - C (η : F) ∧
      Submodule.hermitianDual q hq (cyclicCodeOfGenPoly n g) = cyclicCodeOfGenPoly n gH ∧
      definingSet r n δ gH =
        (omegaFinset r n).filter (fun z ↦ negQMod q (r * n) z ∉ definingSet r n δ g) := by
  classical
  have hn : 0 < n := NeZero.pos n
  have hrn : 0 < r * n := Nat.mul_pos (by omega) hn
  have : NeZero (r * n) := ⟨hrn.ne'⟩
  let _ := Fintype.ofFinite F
  obtain ⟨k_ch, hp_ch, hcard_ch⟩ := FiniteField.card F (ringChar F)
  have hcard_F_ch : Nat.card F = ringChar F ^ (k_ch : ℕ) :=
    Nat.card_eq_fintype_card.trans hcard_ch
  have hdvd_q_ch : q ∣ ringChar F ^ (k_ch : ℕ) := ⟨q, by rw [← hcard_F_ch, hq, sq]⟩
  obtain ⟨m_exp, _, hq_eq⟩ := (Nat.dvd_prime_pow hp_ch).mp hdvd_q_ch
  have hm0 : 0 < m_exp := by
    rcases Nat.eq_zero_or_pos m_exp with rfl | hm0
    · have h1 := FiniteField.one_lt_of_natCard_eq_sq hq
      simp [hq_eq] at h1
    · exact hm0
  let p := ringChar F
  have hp : p.Prime := hp_ch
  have hp_fact : Fact p.Prime := ⟨hp⟩
  have hcharK : CharP K p :=
    charP_of_injective_algebraMap (RingHom.injective (algebraMap F K)) p
  let σK : K →+* K := iterateFrobenius K p m_exp
  have hσK_apply : ∀ x : K, σK x = x ^ q := fun x ↦ by
    rw [hq_eq]
    exact iterateFrobenius_def (R := K) (p := p) (n := m_exp) x
  have hη_q_add : δ ^ (n * (q + 1)) = 1 := by
    rw [pow_mul, hη, ← map_pow, hη_norm, map_one]
  have hr_dvd_q1 : r ∣ q + 1 := by
    have hdvd : r * n ∣ n * (q + 1) := hδ.dvd_of_pow_eq_one _ hη_q_add
    rw [mul_comm r n] at hdvd
    exact (Nat.mul_dvd_mul_iff_left hn).mp hdvd
  have hcop_r : Nat.Coprime q r := by
    refine Nat.coprime_of_dvd' fun l _ hql hrl ↦ ?_
    exact (Nat.dvd_add_right hql).mp (dvd_trans hrl hr_dvd_q1)
  have hcop_rn : Nat.Coprime q (r * n) := hcop_r.mul_right hcop_n
  have hq2_mod_r : q ^ 2 % r = 1 := by
    obtain ⟨c, hc⟩ := hr_dvd_q1
    have hmeq : q ^ 2 ≡ 1 [MOD r] := by
      rw [Nat.modEq_iff_dvd]
      refine ⟨-((c : ℤ) * ((q : ℤ) - 1)), ?_⟩
      have hcZ : (q : ℤ) + 1 = (r : ℤ) * (c : ℤ) := by exact_mod_cast hc
      push_cast
      linear_combination ((q : ℤ) - 1) * (-hcZ)
    rw [Nat.ModEq, Nat.mod_eq_of_lt hr] at hmeq
    exact hmeq
  have hnegQ_mem_omega : ∀ z ∈ omegaFinset r n, negQMod q (r * n) z ∈ omegaFinset r n := by
    intro z hz
    obtain ⟨hlt, hmod0⟩ := negQMod_lt_and_add_mod (q := q) (z := z) hrn
    rw [mem_omegaFinset_iff_lt_and_mod hr]
    refine ⟨hlt, ?_⟩
    have hz_mod : z % r = 1 := mod_r_of_mem_omegaFinset hr hz
    have hsum_r : (negQMod q (r * n) z + q * z) % r = 0 := by
      have hdvd_rn : r ∣ r * n := dvd_mul_right r n
      rw [← Nat.mod_mod_of_dvd _ hdvd_rn, hmod0, Nat.zero_mod]
    have hsum_r1 : (negQMod q (r * n) z + (q + 1) * z) % r = z % r := by
      have hsplit : negQMod q (r * n) z + (q + 1) * z =
          (negQMod q (r * n) z + q * z) + z := by ring
      rw [hsplit, Nat.add_mod, hsum_r, zero_add, Nat.mod_mod]
    obtain ⟨c, hc⟩ := hr_dvd_q1
    have hmul_r : ((q + 1) * z) % r = 0 := by
      rw [hc, mul_assoc, Nat.mul_mod_right]
    rw [Nat.add_mod, hmul_r, add_zero, Nat.mod_mod] at hsum_r1
    exact hsum_r1.trans hz_mod
  have hnegQ_inj : Set.InjOn (negQMod q (r * n)) (omegaFinset r n : Set ℕ) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hlt₁ : z₁ < r * n := lt_mul_of_mem_omegaFinset hr hz₁
    have hlt₂ : z₂ < r * n := lt_mul_of_mem_omegaFinset hr hz₂
    obtain ⟨_, hmod₁⟩ := negQMod_lt_and_add_mod (q := q) (z := z₁) hrn
    obtain ⟨_, hmod₂⟩ := negQMod_lt_and_add_mod (q := q) (z := z₂) hrn
    have h1 : (negQMod q (r * n) z₁ + q * z₁) % (r * n) =
        (negQMod q (r * n) z₁ + q * z₂) % (r * n) := by
      rw [hmod₁, heq, hmod₂]
    have hmeq : q * z₁ ≡ q * z₂ [MOD r * n] :=
      Nat.ModEq.add_left_cancel' (negQMod q (r * n) z₁) h1
    have hmeq' : z₁ ≡ z₂ [MOD r * n] := Nat.ModEq.cancel_left_of_coprime hcop_rn.symm hmeq
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hmeq'
  set ZH : Finset ℕ :=
    (omegaFinset r n).filter (fun z ↦ negQMod q (r * n) z ∉ definingSet r n δ g)
  have hZH_sub : ZH ⊆ omegaFinset r n := Finset.filter_subset _ _
  have hZH_closed : ∀ z ∈ ZH, cyclotomicCoset q (r * n) z ⊆ ZH := by
    intro z hz x hx
    obtain ⟨hz_om, hz_not⟩ := Finset.mem_filter.mp hz
    have hx_om : x ∈ omegaFinset r n :=
      cyclotomicCoset_subset_omegaFinset hr hn hq2_mod_r hz_om hx
    refine Finset.mem_filter.mpr ⟨hx_om, fun hx_in ↦ hz_not ?_⟩
    rw [cyclotomicCoset_def, Finset.mem_image] at hx
    obtain ⟨t, -, rfl⟩ := hx
    have hcomm : negQMod q (r * n) ((z * (q ^ 2) ^ t) % (r * n)) =
        (negQMod q (r * n) z * (q ^ 2) ^ t) % (r * n) := by
      obtain ⟨hlt_lhs, hmod_lhs⟩ :=
        negQMod_lt_and_add_mod (q := q) (z := (z * (q ^ 2) ^ t) % (r * n)) hrn
      obtain ⟨_, hmod_z⟩ := negQMod_lt_and_add_mod (q := q) (z := z) hrn
      have hmod_rhs : ((negQMod q (r * n) z * (q ^ 2) ^ t) % (r * n) +
          q * ((z * (q ^ 2) ^ t) % (r * n))) % (r * n) = 0 := by
        have hcalc : (negQMod q (r * n) z * (q ^ 2) ^ t) % (r * n) +
            q * ((z * (q ^ 2) ^ t) % (r * n)) ≡
            (negQMod q (r * n) z + q * z) * (q ^ 2) ^ t [MOD r * n] := by
          calc (negQMod q (r * n) z * (q ^ 2) ^ t) % (r * n) +
                q * ((z * (q ^ 2) ^ t) % (r * n))
              ≡ negQMod q (r * n) z * (q ^ 2) ^ t +
                q * (z * (q ^ 2) ^ t) [MOD r * n] :=
                (Nat.mod_modEq _ _).add (Nat.ModEq.mul_left q (Nat.mod_modEq _ _))
            _ = (negQMod q (r * n) z + q * z) * (q ^ 2) ^ t := by ring
        rw [Nat.ModEq] at hcalc
        rw [hcalc, Nat.mul_mod, hmod_z, zero_mul, Nat.zero_mod]
      have heq_mod : (negQMod q (r * n) ((z * (q ^ 2) ^ t) % (r * n)) +
          q * ((z * (q ^ 2) ^ t) % (r * n))) % (r * n) =
          ((negQMod q (r * n) z * (q ^ 2) ^ t) % (r * n) +
          q * ((z * (q ^ 2) ^ t) % (r * n))) % (r * n) := by
        rw [hmod_lhs, hmod_rhs]
      have hmeq := Nat.ModEq.add_right_cancel' (q * ((z * (q ^ 2) ^ t) % (r * n))) heq_mod
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hlt_lhs, Nat.mod_mod] at hmeq
    rw [hcomm] at hx_in
    let u_unit : (ZMod (r * n))ˣ := ZMod.unitOfCoprime (q ^ 2) (hcop_rn.pow_left 2)
    have hpow_one : (((q ^ 2 : ℕ) : ZMod (r * n)) ^ orderOf u_unit) = 1 := by
      have h1 : (u_unit ^ orderOf u_unit : (ZMod (r * n))ˣ) = 1 := pow_orderOf_eq_one u_unit
      have hval := congrArg (Units.val : (ZMod (r * n))ˣ → ZMod (r * n)) h1
      rwa [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at hval
    have hord_pos : 0 < orderOf u_unit := orderOf_pos u_unit
    set rem_t := t % orderOf u_unit
    have hrem_lt : rem_t < orderOf u_unit := Nat.mod_lt _ hord_pos
    let s_exp : ℕ := if rem_t = 0 then 0 else orderOf u_unit - rem_t
    have hsum_ord : orderOf u_unit ∣ t + s_exp := by
      dsimp only [s_exp]
      split_ifs with h0
      · rw [add_zero]
        exact Nat.dvd_of_mod_eq_zero h0
      · have hpos_rem : 0 < rem_t := Nat.pos_of_ne_zero h0
        have hdiv := Nat.div_add_mod t (orderOf u_unit)
        change orderOf u_unit * (t / orderOf u_unit) + rem_t = t at hdiv
        refine ⟨t / orderOf u_unit + 1, ?_⟩
        calc t + (orderOf u_unit - rem_t)
            = orderOf u_unit * (t / orderOf u_unit) + (rem_t + (orderOf u_unit - rem_t)) := by
                linarith
          _ = orderOf u_unit * (t / orderOf u_unit) + orderOf u_unit := by
                rw [Nat.add_sub_of_le hrem_lt.le]
          _ = orderOf u_unit * (t / orderOf u_unit + 1) := by ring
    obtain ⟨m_mul, hm_mul⟩ := hsum_ord
    have hpow_id : (q ^ 2) ^ (t + s_exp) % (r * n) = 1 % (r * n) := by
      have hzmod : (((q ^ 2) ^ (t + s_exp) : ℕ) : ZMod (r * n)) = 1 := by
        rw [Nat.cast_pow, hm_mul, pow_mul, hpow_one, one_pow]
      have hval := congrArg ZMod.val hzmod
      rwa [ZMod.val_natCast, ZMod.val_one_eq_one_mod] at hval
    have hiter : ∀ (k : ℕ) (w : ℕ), w ∈ definingSet r n δ g →
        (w * (q ^ 2) ^ k) % (r * n) ∈ definingSet r n δ g := by
      intro k
      induction k with
      | zero =>
        intro w hw
        have hw_lt : w < r * n :=
          lt_mul_of_mem_omegaFinset hr (definingSet_subset_omegaFinset r n δ g hw)
        simpa [Nat.mod_eq_of_lt hw_lt] using hw
      | succ k ih =>
        intro w hw
        have hwk := ih w hw
        have hstep_mod : (w * (q ^ 2) ^ (k + 1)) % (r * n) =
            ((w * (q ^ 2) ^ k) % (r * n) * q ^ 2) % (r * n) := by
          rw [pow_succ, ← mul_assoc, Nat.mod_mul_mod]
        rw [hstep_mod]
        exact cyclotomicCoset_subset_definingSet hq hr hn hq2_mod_r hδ g hwk
          (mul_sq_mod_mem_cyclotomicCoset hrn (hcop_rn.pow_left 2)
            (self_mem_cyclotomicCoset (lt_mul_of_mem_omegaFinset hr
              (definingSet_subset_omegaFinset r n δ g hwk))))
    have hback_mem := hiter s_exp _ hx_in
    have hback_eq : (((negQMod q (r * n) z * (q ^ 2) ^ t) % (r * n)) * (q ^ 2) ^ s_exp) %
        (r * n) = negQMod q (r * n) z := by
      have hlt_neg : negQMod q (r * n) z < r * n :=
        lt_mul_of_mem_omegaFinset hr (hnegQ_mem_omega z hz_om)
      rw [Nat.mod_mul_mod, mul_assoc, ← pow_add, Nat.mul_mod, hpow_id, ← Nat.mul_mod, mul_one,
        Nat.mod_eq_of_lt hlt_neg]
    rwa [hback_eq] at hback_mem
  obtain ⟨gH, hgH_monic, hgH_dvd, hgH_def⟩ :=
    exists_monic_dvd_definingSet_eq hq hr hn hcop_rn hδ hη hZH_sub hZH_closed
  refine ⟨gH, hgH_monic, hgH_dvd, ?_, hgH_def⟩
  have hle : cyclicCodeOfGenPoly n gH ≤
      Submodule.hermitianDual q hq (cyclicCodeOfGenPoly n g) := by
    intro y hy
    rw [Submodule.mem_hermitianDual]
    intro x hx
    apply RingHom.injective (algebraMap F K)
    rw [map_zero, CodingTheory.hermitianInner_def, map_sum]
    have hn_K_ne : (n : K) ≠ 0 := by
      intro hn0
      have hp_dvd_n : p ∣ n := (CharP.cast_eq_zero_iff K p n).mp hn0
      have hp_dvd_q : p ∣ q := by
        rw [hq_eq]
        exact dvd_pow_self p hm0.ne'
      have hp1 : p ∣ 1 := by
        rw [← hcop_n.gcd_eq_one]
        exact Nat.dvd_gcd hp_dvd_q hp_dvd_n
      exact hp.not_dvd_one hp1
    have hζ : IsPrimitiveRoot (δ ^ (r * q)) n := by
      rw [pow_mul]
      exact (isPrimitiveRoot_pow_of_mul (by omega) hn hδ).pow_of_coprime q hcop_n
    have hδ0 : δ ≠ 0 := hδ.ne_zero hrn.ne'
    let term : ℕ → K := fun z ↦
      (aeval (δ ^ z) (codewordToPoly y)) ^ q *
        aeval (δ ^ (negQMod q (r * n) z)) (codewordToPoly x)
    have hS_zero : ∑ z ∈ omegaFinset r n, term z = 0 := by
      refine Finset.sum_eq_zero fun z hz ↦ ?_
      dsimp only [term]
      by_cases hw_mem : negQMod q (r * n) z ∈ definingSet r n δ g
      · obtain ⟨qx, hqx⟩ := mem_cyclicCodeOfGenPoly.mp hx
        have hx0 : aeval (δ ^ (negQMod q (r * n) z)) (codewordToPoly x) = 0 := by
          rw [hqx, map_mul, (mem_definingSet.mp hw_mem).2, zero_mul]
        rw [hx0, mul_zero]
      · have hz_ZH : z ∈ definingSet r n δ gH := by
          rw [hgH_def]
          exact Finset.mem_filter.mpr ⟨hz, hw_mem⟩
        obtain ⟨qy, hqy⟩ := mem_cyclicCodeOfGenPoly.mp hy
        have hy0 : aeval (δ ^ z) (codewordToPoly y) = 0 := by
          rw [hqy, map_mul, (mem_definingSet.mp hz_ZH).2, zero_mul]
        rw [hy0, zero_pow (FiniteField.ne_zero_of_natCard_eq_sq hq), zero_mul]
    have hδ_negQ : ∀ z : ℕ, δ ^ (negQMod q (r * n) z) = (δ ^ (q * z))⁻¹ := by
      intro z
      obtain ⟨_, hmod0⟩ := negQMod_lt_and_add_mod (q := q) (z := z) hrn
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_add]
      have h1 := pow_eq_pow_of_modEq (Nat.mod_modEq (negQMod q (r * n) z + q * z) (r * n))
        hδ.pow_eq_one
      rw [hmod0, pow_zero] at h1
      exact h1.symm
    have hS_expand : ∑ z ∈ omegaFinset r n, term z =
        (n : K) * ∑ k : Fin n, algebraMap F K (y k ^ q * x k) := by
      have himg : ∑ z ∈ omegaFinset r n, term z = ∑ i ∈ Finset.range n, term (1 + i * r) := by
        rw [omegaFinset_def, Finset.sum_image]
        intro i₁ _ i₂ _ h
        dsimp only at h
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < r) (Nat.add_left_cancel h)
      rw [himg]
      have hexp_term : ∀ i : ℕ, term (1 + i * r) =
          ∑ k : Fin n, ∑ l : Fin n,
            algebraMap F K (y k ^ q * x l) *
              ((δ ^ (q * (1 + i * r))) ^ (k : ℕ) * ((δ ^ (q * (1 + i * r)))⁻¹) ^ (l : ℕ)) := by
        intro i
        dsimp only [term]
        rw [hδ_negQ, ← hσK_apply, aeval_codewordToPoly, aeval_codewordToPoly, map_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [map_mul, hσK_apply, hσK_apply, ← map_pow, map_mul, ← pow_mul, ← pow_mul]
        have hpow_eq : δ ^ ((1 + i * r) * ((k : ℕ) * q)) = (δ ^ (q * (1 + i * r))) ^ (k : ℕ) := by
          rw [← pow_mul]
          congr 1
          ring
        rw [hpow_eq]
        ring
      simp_rw [hexp_term]
      rw [Finset.sum_comm]
      have hswap2 : ∑ k : Fin n, ∑ i ∈ Finset.range n, ∑ l : Fin n,
          algebraMap F K (y k ^ q * x l) *
            ((δ ^ (q * (1 + i * r))) ^ (k : ℕ) * ((δ ^ (q * (1 + i * r)))⁻¹) ^ (l : ℕ)) =
          ∑ k : Fin n, ∑ l : Fin n, algebraMap F K (y k ^ q * x l) *
            (∑ i ∈ Finset.range n,
              ((δ ^ (q * (1 + i * r))) ^ (k : ℕ) * ((δ ^ (q * (1 + i * r)))⁻¹) ^ (l : ℕ))) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.mul_sum]
      rw [hswap2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k]
      · have hdiag : ∀ i ∈ Finset.range n,
            (δ ^ (q * (1 + i * r))) ^ (k : ℕ) * ((δ ^ (q * (1 + i * r)))⁻¹) ^ (k : ℕ) = 1 := by
          intro i _
          rw [inv_pow]
          exact mul_inv_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hδ0))
        rw [Finset.sum_congr rfl hdiag, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_one, mul_comm]
      · intro l _ hlk
        have hortho : ∑ i ∈ Finset.range n,
            ((δ ^ (q * (1 + i * r))) ^ (k : ℕ) * ((δ ^ (q * (1 + i * r)))⁻¹) ^ (l : ℕ)) = 0 := by
          let ρ : K := (δ ^ (r * q)) ^ (k : ℕ) * ((δ ^ (r * q)) ^ (l : ℕ))⁻¹
          have hterm_ρ : ∀ i : ℕ,
              (δ ^ (q * (1 + i * r))) ^ (k : ℕ) * ((δ ^ (q * (1 + i * r)))⁻¹) ^ (l : ℕ) =
              ((δ ^ q) ^ (k : ℕ) * ((δ ^ q) ^ (l : ℕ))⁻¹) * ρ ^ i := by
            intro i
            dsimp only [ρ]
            have hsplit : δ ^ (q * (1 + i * r)) = δ ^ q * (δ ^ (r * q)) ^ i := by
              rw [← pow_mul, ← pow_add]
              congr 1
              ring
            have hcomm_k : ((δ ^ (r * q)) ^ i) ^ (k : ℕ) = ((δ ^ (r * q)) ^ (k : ℕ)) ^ i := by
              rw [← pow_mul, mul_comm i (k : ℕ), pow_mul]
            have hcomm_l : ((δ ^ (r * q)) ^ i) ^ (l : ℕ) = ((δ ^ (r * q)) ^ (l : ℕ)) ^ i := by
              rw [← pow_mul, mul_comm i (l : ℕ), pow_mul]
            rw [hsplit, mul_pow, mul_inv, mul_pow, inv_pow, inv_pow, hcomm_k, hcomm_l, mul_pow,
              inv_pow]
            ring
          simp_rw [hterm_ρ, ← Finset.mul_sum]
          suffices hgeom : ∑ i ∈ Finset.range n, ρ ^ i = 0 by
            rw [hgeom, mul_zero]
          have hρ_ne_one : ρ ≠ 1 := by
            intro h1
            dsimp only [ρ] at h1
            have hl_ne : (δ ^ (r * q)) ^ (l : ℕ) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hδ0)
            have hpow_eq : (δ ^ (r * q)) ^ (k : ℕ) = (δ ^ (r * q)) ^ (l : ℕ) :=
              (mul_inv_eq_one₀ hl_ne).mp h1
            exact hlk (Fin.ext (hζ.pow_inj l.2 k.2 hpow_eq.symm))
          have hρ_pow_n : ρ ^ n = 1 := by
            dsimp only [ρ]
            rw [mul_pow, inv_pow, ← pow_mul, mul_comm (k : ℕ) n, pow_mul, hζ.pow_eq_one, one_pow,
              ← pow_mul, mul_comm (l : ℕ) n, pow_mul, hζ.pow_eq_one, one_pow, inv_one, mul_one]
          have hgeom_id : (ρ - 1) * ∑ i ∈ Finset.range n, ρ ^ i = ρ ^ n - 1 :=
            mul_geom_sum ρ n
          rw [hρ_pow_n, sub_self] at hgeom_id
          exact (mul_eq_zero.mp hgeom_id).resolve_left (sub_ne_zero.mpr hρ_ne_one)
        rw [hortho, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_univ k) hnot
    rw [hS_expand] at hS_zero
    exact (mul_eq_zero.mp hS_zero).resolve_left hn_K_ne
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have hdim_sum := Submodule.finrank_add_finrank_hermitianDual hq (cyclicCodeOfGenPoly n g)
  rw [Fintype.card_fin,
    finrank_cyclicCodeOfGenPoly_eq_sub_card_definingSet (by omega) hδ hη hg_monic
      hg_dvd] at hdim_sum
  rw [finrank_cyclicCodeOfGenPoly_eq_sub_card_definingSet (by omega) hδ hη hgH_monic hgH_dvd,
    hgH_def]
  have hbij_omega : Set.BijOn (negQMod q (r * n)) (omegaFinset r n : Set ℕ)
      (omegaFinset r n : Set ℕ) :=
    ⟨fun z hz ↦ hnegQ_mem_omega z hz, hnegQ_inj,
      Finset.surjOn_of_injOn_of_card_le (negQMod q (r * n))
        (fun z hz ↦ hnegQ_mem_omega z hz) hnegQ_inj le_rfl⟩
  let Z := definingSet r n δ g
  have hZ_sub_om : Z ⊆ omegaFinset r n := definingSet_subset_omegaFinset r n δ g
  let preZ := (omegaFinset r n).filter (fun z ↦ negQMod q (r * n) z ∈ Z)
  have hpart : preZ.card + ((omegaFinset r n).filter (fun z ↦ negQMod q (r * n) z ∉ Z)).card =
      (omegaFinset r n).card := by
    have hcomp : (omegaFinset r n) \ preZ =
        (omegaFinset r n).filter (fun z ↦ negQMod q (r * n) z ∉ Z) := by
      ext z
      simp only [preZ, Finset.mem_sdiff, Finset.mem_filter]
      tauto
    rw [← hcomp, add_comm]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hpreZ_card : preZ.card = Z.card := by
    refine Finset.card_bij (fun z _ ↦ negQMod q (r * n) z)
      (fun z hz ↦ (Finset.mem_filter.mp hz).2)
      (fun z₁ hz₁ z₂ hz₂ h ↦
        hnegQ_inj (Finset.mem_filter.mp hz₁).1 (Finset.mem_filter.mp hz₂).1 h)
      (fun w hw ↦ ?_)
    obtain ⟨z, hz_om, rfl⟩ := hbij_omega.2.2 (hZ_sub_om hw)
    exact ⟨z, Finset.mem_filter.mpr ⟨hz_om, hw⟩, rfl⟩
  have hom_card : (omegaFinset r n).card = n := card_omegaFinset (by omega) n
  have hZ_le : Z.card ≤ n := hom_card ▸ Finset.card_le_card hZ_sub_om
  change preZ.card + ZH.card = (omegaFinset r n).card at hpart
  rw [hom_card, hpreZ_card] at hpart
  change n - Z.card + Module.finrank F
    (Submodule.hermitianDual q hq (cyclicCodeOfGenPoly n g)) = n at hdim_sum
  omega

/-- **Hermitian dual-containment criterion via defining sets** (`main.tex:119, 129`): over a finite
field `F` of cardinality `q ^ 2` with `(η : F) ^ (q + 1) = 1`, `2 ≤ r`, `n ≠ 0`, and
`Nat.Coprime q n`, a constacyclic code `L = cyclicCodeOfGenPoly n g` (`g` monic,
`g ∣ X ^ n - C (η : F)`) contains its Hermitian dual (`Submodule.hermitianDual q hq L ≤ L`) if and
only if `definingSet r n δ g` is disjoint from `(definingSet r n δ g).image (negQMod q (r * n))`
(equivalently, `∀ z ∈ definingSet r n δ g, negQMod q (r * n) z ∉ definingSet r n δ g`). -/
theorem hermitianDual_le_iff_disjoint_negQImage {q r n : ℕ} [NeZero n]
    (hq : Nat.card F = q ^ 2) (hr : 2 ≤ r) (hcop_n : Nat.Coprime q n) {η : Fˣ}
    (hη_norm : (η : F) ^ (q + 1) = 1) {δ : K} (hδ : IsPrimitiveRoot δ (r * n))
    (hη : δ ^ n = algebraMap F K (η : F)) {g : F[X]} (hg_monic : g.Monic)
    (hg_dvd : g ∣ X ^ n - C (η : F)) :
    Submodule.hermitianDual q hq (cyclicCodeOfGenPoly n g) ≤ cyclicCodeOfGenPoly n g ↔
      Disjoint (definingSet r n δ g) ((definingSet r n δ g).image (negQMod q (r * n))) := by
  obtain ⟨gH, hgH_monic, hgH_dvd, hdual_eq, hgH_def⟩ :=
    exists_monic_dvd_hermitianDual_definingSet_eq hq hr hcop_n hη_norm hδ hη hg_monic hg_dvd
  rw [hdual_eq,
    cyclicCodeOfGenPoly_le_iff_definingSet_subset (by omega) hδ hη hgH_monic hgH_dvd hg_monic
      hg_dvd,
    hgH_def]
  constructor
  · intro hsub
    rw [Finset.disjoint_left]
    intro w hw hmem_img
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hmem_img
    have hz_filt := hsub hz
    exact (Finset.mem_filter.mp hz_filt).2 hw
  · intro hdisj z hz
    refine Finset.mem_filter.mpr ⟨definingSet_subset_omegaFinset r n δ g hz, fun hw ↦ ?_⟩
    exact Finset.disjoint_left.mp hdisj hw (Finset.mem_image_of_mem _ hz)

end HermitianDualConstacyclic

end Papers.arxiv_1403_7755
