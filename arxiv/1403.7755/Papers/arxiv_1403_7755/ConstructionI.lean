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
# Construction I: Optimal Asymmetric Quantum Codes from Constacyclic Codes of Length `λ(q - 1)`

This module formalizes Section 4.1 (`main.tex:176-243`) of Liqi Wang and Shixin Zhu, *On the
Construction of Optimal Asymmetric Quantum Codes* (`arXiv:1403.7755v1`), constructing two infinite
families of optimal `[[n, n - s - t, (s + 1)/(t + 1)]]_{q^2}` asymmetric quantum codes from
`η`-constacyclic codes of length `n = λ(q - 1)` (`λ = (q + 1) / r`, `r` an even divisor of
`q + 1`):

1. **Finite-field primitive root helper and MDS-pair Hermitian CSS constructor**:
   * `exists_primitiveRoot_of_dvd_natCard_sub_one`: existence of a primitive `m`-th root of unity
     in any finite field `F` when `0 < m` and `m ∣ Nat.card F - 1`.
   * `hermitianCSS_mds_code_of_le`: extends `hermitianCSS_mds_exact_parameters` to the full
     range `Submodule.hermitianDual q hq C₁ ≤ C₂` (including the `k = 0` self-dual boundary
     `Submodule.hermitianDual q hq C₁ = C₂` when `s + t = n`).
2. **Defining set `Z₁(r, δ₀)` and Hermitian dual containment (`Lemma 4.1`, `main.tex:180-184`)**:
   * `definingSetI r δ₀ = {1 + i * r | 0 ≤ i < δ₀}`, equal to the disjoint union of singleton
     `q ^ 2`-cyclotomic cosets modulo `r * n` (`definingSetI_eq_biUnion_cyclotomicCoset`).
   * `lemma_4_1_part1` (`r = 2`, `1 ≤ δ₀ ≤ q - 1`) and `lemma_4_1_part2` (`r ≠ 2` even,
     `r ∣ q + 1`, `1 ≤ δ₀ ≤ (q - 1) / 2`): `Submodule.hermitianDual q hq C ≤ C`.
3. **Optimal asymmetric quantum code families (`Theorems 4.2–4.3`, `main.tex:188-202`) and
   explicit parameter tables (`Examples 4.4–4.5`, Tables 1–2, `main.tex:203-243`)**:
   * `theorem_4_2`: `[[n, n - s - t, (s + 1)/(t + 1)]]_{q^2}` for `n = (q ^ 2 - 1) / 2` and
     `1 ≤ t ≤ s ≤ q - 1`.
   * `theorem_4_3`: `[[n, n - s - t, (s + 1)/(t + 1)]]_{q^2}` for `n = ((q + 1) / r) * (q - 1)`
     (`r ≠ 2` even divisor of `q + 1`) and `1 ≤ t ≤ s ≤ (q - 1) / 2`.
   * `example_4_4_table1` (`q = 9, n = 40`, all 36 parameter triples in Table 1) and
     `example_4_5_table2` (`q = 11, r = 4, λ = 3, n = 30`, all 15 parameter triples in Table 2).

## Main declarations

* `Papers.«arxiv-1403.7755».exists_primitiveRoot_of_dvd_natCard_sub_one`,
  `Papers.«arxiv-1403.7755».hermitianCSS_mds_code_of_le`: reusable primitive-root and MDS-pair CSS
  helpers (covering `Submodule.hermitianDual q hq C₁ ≤ C₂`).
* `Papers.«arxiv-1403.7755».definingSetI`,
  `Papers.«arxiv-1403.7755».cyclotomicCoset_singleton_of_dvd_add_one`,
  `Papers.«arxiv-1403.7755».definingSetI_eq_biUnion_cyclotomicCoset`,
  `Papers.«arxiv-1403.7755».lemma_4_1_part1`,
  `Papers.«arxiv-1403.7755».lemma_4_1_part2`: defining set `Z₁` and Lemma 4.1.
* `Papers.«arxiv-1403.7755».theorem_4_2`, `Papers.«arxiv-1403.7755».theorem_4_3`: Theorems 4.2
  and 4.3.
* `Papers.«arxiv-1403.7755».table1Parameters`, `Papers.«arxiv-1403.7755».example_4_4_table1`,
  `Papers.«arxiv-1403.7755».table2Parameters`, `Papers.«arxiv-1403.7755».example_4_5_table2`:
  Examples 4.4 and 4.5 (Tables 1 and 2).

## Source correspondence

* `main.tex` (`arXiv:1403.7755v1`), Section 4.1:
  * Lemma 4.1 (`main.tex:180-184`): `definingSetI`, `lemma_4_1_part1`, `lemma_4_1_part2`.
  * Theorem 4.2 (`main.tex:188-193`): `theorem_4_2`.
  * Theorem 4.3 (`main.tex:197-202`): `theorem_4_3`.
  * Example 4.4 and Table 1 (`main.tex:203-224`): `table1Parameters`, `example_4_4_table1`.
  * Example 4.5 and Table 2 (`main.tex:226-243`): `table2Parameters`, `example_4_5_table2`.
-/

public section

namespace Papers.arxiv_1403_7755

open Polynomial TauCeti InformationTheory.Coding

/-! ### 1. Finite-field primitive roots and MDS-pair Hermitian CSS constructor -/

section SharedHelpers

/-- In any finite field `F`, every divisor `m ∣ Nat.card F - 1` admits a primitive `m`-th root of
unity `δ : F`. -/
theorem exists_primitiveRoot_of_dvd_natCard_sub_one {F : Type*} [Field F] [Finite F] {m : ℕ}
    (hm_dvd : m ∣ Nat.card F - 1) :
    ∃ δ : F, IsPrimitiveRoot δ m := by
  let _ := Fintype.ofFinite F
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord_g : orderOf g = Nat.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units]
  obtain ⟨k, hk⟩ := hm_dvd
  have hcard1 : 1 < Nat.card F := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hk_ne : k ≠ 0 := by
    intro hk0
    rw [hk0, mul_zero] at hk
    omega
  refine ⟨((g ^ k : Fˣ) : F), IsPrimitiveRoot.coe_units_iff.mpr ?_⟩
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨?_, fun l hl ↦ ?_⟩
  · rw [← pow_mul, mul_comm k m, ← hk, ← hord_g, pow_orderOf_eq_one]
  · rw [← pow_mul, orderOf_dvd_iff_pow_eq_one.symm, hord_g, hk] at hl
    exact Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_ne_zero hk_ne) (mul_comm k l ▸ hl)

private lemma knill_laflamme_of_finrank_eq_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (Q : Submodule ℂ H) (hQ : Module.finrank ℂ Q = 1)
    (T : H →ₗ[ℂ] H) :
    ∃ c : ℂ, ∀ ψ₁ ∈ Q, ∀ ψ₂ ∈ Q, inner ℂ ψ₁ (T ψ₂) = c * inner ℂ ψ₁ ψ₂ := by
  have hne : Q ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hQ
    omega
  obtain ⟨ψ₀, hψ₀, hψ₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hfinQ : FiniteDimensional ℂ Q := Module.finite_of_finrank_pos (by omega)
  have hspan : Submodule.span ℂ ({⟨ψ₀, hψ₀⟩} : Set Q) = ⊤ := by
    refine Submodule.eq_of_le_of_finrank_eq le_top ?_
    rw [finrank_top, finrank_span_singleton (Subtype.coe_ne_coe.mp hψ₀_ne), hQ]
  have hmem_span : ∀ ψ ∈ Q, ∃ a : ℂ, ψ = a • ψ₀ := by
    intro ψ hψ
    have hmem : (⟨ψ, hψ⟩ : Q) ∈ Submodule.span ℂ ({⟨ψ₀, hψ₀⟩} : Set Q) := by
      rw [hspan]
      exact Submodule.mem_top
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    exact ⟨a, (congrArg Subtype.val ha).symm⟩
  have hinner0 : inner ℂ ψ₀ ψ₀ ≠ 0 := inner_self_ne_zero.mpr hψ₀_ne
  refine ⟨inner ℂ ψ₀ (T ψ₀) / inner ℂ ψ₀ ψ₀, fun ψ₁ hψ₁ ψ₂ hψ₂ ↦ ?_⟩
  obtain ⟨a₁, rfl⟩ := hmem_span ψ₁ hψ₁
  obtain ⟨a₂, rfl⟩ := hmem_span ψ₂ hψ₂
  rw [map_smul, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
  calc starRingEnd ℂ a₁ * (a₂ * inner ℂ ψ₀ (T ψ₀))
      = starRingEnd ℂ a₁ * (a₂ * ((inner ℂ ψ₀ (T ψ₀) / inner ℂ ψ₀ ψ₀) * inner ℂ ψ₀ ψ₀)) := by
          rw [div_mul_cancel₀ _ hinner0]
    _ = inner ℂ ψ₀ (T ψ₀) / inner ℂ ψ₀ ψ₀ * (starRingEnd ℂ a₁ * (a₂ * inner ℂ ψ₀ ψ₀)) := by
          ring

/-- **MDS-pair Hermitian CSS existence (`Theorems 3.2–3.3`, `main.tex:164, 168`)**:
if `C₁, C₂ : LinearCode F (Fin n)` are classical `[n, n - s, s + 1]_{q^2}` and
`[n, n - t, t + 1]_{q^2}` MDS codes with `Submodule.hermitianDual q hq C₁ ≤ C₂` and `s + t ≤ n`,
then there exists an optimal `[[n, n - s - t, (s + 1)/(t + 1)]]_{q^2}` asymmetric quantum code
(covering both `Submodule.hermitianDual q hq C₁ < C₂` and the `k = 0` boundary
`Submodule.hermitianDual q hq C₁ = C₂`). -/
theorem hermitianCSS_mds_code_of_le {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F]
    [DecidableEq F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {q n s t : ℕ} (hq : Nat.card F = q ^ 2) {C₁ C₂ : LinearCode F (Fin n)}
    (hle : Submodule.hermitianDual q hq C₁ ≤ C₂)
    (hdim₁ : Module.finrank F C₁ = n - s) (hdim₂ : Module.finrank F C₂ = n - t)
    (hst : s + t ≤ n)
    (hd₁ : Set.hammingMinDist (C₁ : Set (Fin n → F)) = s + 1)
    (hd₂ : Set.hammingMinDist (C₂ : Set (Fin n → F)) = t + 1) :
    ∃ Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p)),
      IsAsymmetricQuantumCode α β n (n - s - t) (s + 1) (t + 1) Q ∧
      IsOptimalAsymmetricQuantumCode n (n - s - t) (s + 1) (t + 1) := by
  have hopt : IsOptimalAsymmetricQuantumCode n (n - s - t) (s + 1) (t + 1) := by
    rw [isOptimalAsymmetricQuantumCode_def]
    omega
  have hle_swap : Submodule.hermitianDual q hq C₂ ≤ C₁ := by
    have h := Submodule.hermitianDual_antitone hq hle
    rwa [Submodule.hermitianDual_hermitianDual] at h
  by_cases hlt_sum : s + t < n
  · refine ⟨hermitianCSSCodeSubspace α β q hq C₂ C₁, ?_, hopt⟩
    have hlt : Submodule.hermitianDual q hq C₂ < C₁ :=
      (hermitianDual_lt_iff_finrank q hq hle_swap).mpr (by omega)
    have hd₁' : Set.hammingMinDist (C₁ : Set (Fin n → F)) = n - Module.finrank F C₁ + 1 := by
      omega
    have hd₂' : Set.hammingMinDist (C₂ : Set (Fin n → F)) = n - Module.finrank F C₂ + 1 := by
      omega
    have hmds := hermitianCSS_mds_exact_parameters q hq hlt hd₂' hd₁'
    have hcode := hermitianCSS_isAsymmetricQuantumCode hαβ hq hlt
    have hdz_eq : asymDistZ q hq C₂ C₁ = s + 1 := by omega
    have hdx_eq : asymDistX q hq C₂ C₁ = t + 1 := by omega
    convert hcode using 1
    · omega
    · exact hdz_eq.symm
    · exact hdx_eq.symm
  · refine ⟨cssCodeSubspace α β (frobTwistCode q hq C₂) C₁, ?_, hopt⟩
    have hsum_eq : s + t = n := by omega
    have hk0 : n - s - t = 0 := by omega
    let _ := Fintype.ofFinite F
    have hsub : C₁.euclideanDual ≤ frobTwistCode q hq C₂ :=
      (hermitianDual_le_iff_euclideanDual_le_frobTwistCode q hq).mp hle_swap
    have hfr1 : Module.finrank ℂ (cssCodeSubspace α β (frobTwistCode q hq C₂) C₁) = 1 := by
      rw [finrank_cssCodeSubspace hαβ hsub, finrank_frobTwistCode, Fintype.card_fin]
      have hexp0 : Module.finrank F C₂ + Module.finrank F C₁ - n = 0 := by omega
      rw [hexp0, pow_zero]
    rw [hk0, isAsymmetricQuantumCode_def]
    refine ⟨by omega, by omega, ?_, fun a b _ _ ↦ ?_⟩
    · rw [hfr1, pow_zero]
    · exact knill_laflamme_of_finrank_eq_one _ hfr1
        (Matrix.toEuclideanLin (Matrix.quditPauli α β a b))

end SharedHelpers

/-! ### 2. Defining set `Z₁(r, δ₀)` and Lemma 4.1 (`main.tex:180-184`) -/

section Lemma4_1

/-- The defining set `Z₁(r, δ₀) = {1 + i * r | 0 ≤ i < δ₀}` used in Construction I
(`main.tex:180`). -/
def definingSetI (r δ₀ : ℕ) : Finset ℕ :=
  (Finset.range δ₀).image (fun i ↦ 1 + i * r)

/-- Definitional expansion of `definingSetI`. -/
theorem definingSetI_def (r δ₀ : ℕ) :
    definingSetI r δ₀ = (Finset.range δ₀).image (fun i ↦ 1 + i * r) := by
  rfl

/-- Membership in `definingSetI r δ₀`. -/
@[simp]
theorem mem_definingSetI {r δ₀ j : ℕ} :
    j ∈ definingSetI r δ₀ ↔ ∃ i < δ₀, 1 + i * r = j := by
  simp [definingSetI]

/-- When `0 < r`, `definingSetI r δ₀` has cardinality `δ₀`. -/
theorem card_definingSetI {r : ℕ} (hr : 0 < r) (δ₀ : ℕ) :
    (definingSetI r δ₀).card = δ₀ := by
  rw [definingSetI, Finset.card_image_of_injective]
  · exact Finset.card_range δ₀
  · intro i₁ i₂ h
    dsimp only at h
    exact Nat.eq_of_mul_eq_mul_right hr (Nat.add_left_cancel h)

/-- When `δ₀ ≤ n`, `definingSetI r δ₀` is contained in `omegaFinset r n`. -/
theorem definingSetI_subset_omegaFinset {r n δ₀ : ℕ} (hδ₀ : δ₀ ≤ n) :
    definingSetI r δ₀ ⊆ omegaFinset r n := by
  intro j hj
  obtain ⟨i, hi, rfl⟩ := mem_definingSetI.mp hj
  exact mem_omegaFinset.mpr ⟨i, lt_of_lt_of_le hi hδ₀, rfl⟩

/-- Monotonicity of `definingSetI r δ₀` in `δ₀`. -/
theorem definingSetI_mono {r δ₁ δ₂ : ℕ} (h : δ₁ ≤ δ₂) :
    definingSetI r δ₁ ⊆ definingSetI r δ₂ := by
  intro j hj
  obtain ⟨i, hi, rfl⟩ := mem_definingSetI.mp hj
  exact mem_definingSetI.mpr ⟨i, lt_of_lt_of_le hi h, rfl⟩

/-- When `r ∣ q + 1`, `Even r`, `Odd q`, and `n = ((q + 1) / r) * (q - 1)`, every
`q ^ 2`-cyclotomic coset modulo `r * n` of `1 + i * r` (`i < n`) is the singleton `{1 + i * r}`
(`main.tex:178`). -/
theorem cyclotomicCoset_singleton_of_dvd_add_one {q r i : ℕ} (hq_odd : Odd q) (hr_even : Even r)
    (hr_dvd : r ∣ q + 1) (hi : i < ((q + 1) / r) * (q - 1)) :
    cyclotomicCoset q (r * (((q + 1) / r) * (q - 1))) (1 + i * r) = {1 + i * r} := by
  have hr_pos : 0 < r := by
    rcases hr_even with ⟨u, rfl⟩
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · simp at hr_dvd
    · omega
  have hr2 : 2 ≤ r := by
    rcases hr_even with ⟨u, rfl⟩
    omega
  set n := ((q + 1) / r) * (q - 1)
  have hlt : 1 + i * r < r * n :=
    lt_mul_of_mem_omegaFinset hr2 (mem_omegaFinset.mpr ⟨i, hi, rfl⟩)
  have hq_ge1 : 1 ≤ q := by
    rcases hq_odd with ⟨k, rfl⟩
    omega
  have hrn_eq : r * n = q ^ 2 - 1 := by
    have hmul : r * ((q + 1) / r) = q + 1 := Nat.mul_div_cancel' hr_dvd
    calc r * n = (r * ((q + 1) / r)) * (q - 1) := by dsimp [n]; ring
      _ = (q + 1) * (q - 1) := by rw [hmul]
      _ = q ^ 2 - 1 := by
          zify [hq_ge1, show 1 ≤ q ^ 2 by nlinarith]
          ring
  have hfix : ((1 + i * r) * q ^ 2) % (r * n) = 1 + i * r := by
    have hsplit : (1 + i * r) * q ^ 2 = (1 + i * r) + (1 + i * r) * (r * n) := by
      rw [hrn_eq]
      zify [show 1 ≤ q ^ 2 by nlinarith]
      ring
    rw [hsplit, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  exact cyclotomicCoset_eq_singleton_of_fixed hlt hfix

/-- When `r ∣ q + 1`, `Even r`, `Odd q`, `n = ((q + 1) / r) * (q - 1)`, and `δ₀ ≤ n`,
`definingSetI r δ₀` coincides with the union `⋃_{j=1}^{δ₀} C_{1 + r(j-1)}` (`main.tex:180`). -/
theorem definingSetI_eq_biUnion_cyclotomicCoset {q r δ₀ : ℕ} (hq_odd : Odd q) (hr_even : Even r)
    (hr_dvd : r ∣ q + 1) (hδ₀ : δ₀ ≤ ((q + 1) / r) * (q - 1)) :
    definingSetI r δ₀ =
      (Finset.range δ₀).biUnion
        (fun i ↦ cyclotomicCoset q (r * (((q + 1) / r) * (q - 1))) (1 + i * r)) := by
  ext x
  simp only [mem_definingSetI, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i, hi, ?_⟩
    rw [cyclotomicCoset_singleton_of_dvd_add_one hq_odd hr_even hr_dvd (lt_of_lt_of_le hi hδ₀),
      Finset.mem_singleton]
  · rintro ⟨i, hi, hx⟩
    rw [cyclotomicCoset_singleton_of_dvd_add_one hq_odd hr_even hr_dvd (lt_of_lt_of_le hi hδ₀),
      Finset.mem_singleton] at hx
    exact ⟨i, hi, hx.symm⟩

private lemma coprime_of_mul_eq_sq_sub_one {q r n : ℕ} (hq : 1 < q) (h : r * n = q ^ 2 - 1) :
    Nat.Coprime q n := by
  refine Nat.coprime_of_dvd' fun d _ hdq hdn ↦ ?_
  have hd_q2 : d ∣ q ^ 2 := dvd_trans hdq (dvd_pow_self q two_ne_zero)
  have hd_rn : d ∣ r * n := dvd_mul_of_dvd_right hdn r
  rw [h] at hd_rn
  have h1 : q ^ 2 - (q ^ 2 - 1) = 1 := by
    have : 1 ≤ q ^ 2 := by nlinarith
    omega
  rw [← h1]
  exact Nat.dvd_sub hd_q2 hd_rn

/-- **Lemma 4.1, Part 1 (`main.tex:182`)**: for `Odd q`, `n = (q ^ 2 - 1) / 2` (`r = 2`), and
`1 ≤ δ₀ ≤ q - 1`, any `η`-constacyclic code over `𝔽_{q^2}` with defining set
`Z₁(2, δ₀) = {1, 3, ..., 2 * δ₀ - 1}` contains its Hermitian dual (`C^{⊥_H} ≤ C`). -/
theorem lemma_4_1_part1 {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    {q δ₀ : ℕ} (hq_odd : Odd q) (hq : Nat.card F = q ^ 2)
    (hδ₀_pos : 1 ≤ δ₀) (hδ₀_le : δ₀ ≤ q - 1) {η : Fˣ}
    (hη_norm : (η : F) ^ (q + 1) = 1) {δ : K}
    (hδ : IsPrimitiveRoot δ (2 * ((q ^ 2 - 1) / 2)))
    (hη : δ ^ ((q ^ 2 - 1) / 2) = algebraMap F K (η : F)) {g : F[X]}
    (hg_monic : g.Monic) (hg_dvd : g ∣ X ^ ((q ^ 2 - 1) / 2) - C (η : F))
    (hg_def : definingSet 2 ((q ^ 2 - 1) / 2) δ g = definingSetI 2 δ₀) :
    Submodule.hermitianDual q hq (cyclicCodeOfGenPoly ((q ^ 2 - 1) / 2) g) ≤
      cyclicCodeOfGenPoly ((q ^ 2 - 1) / 2) g := by
  set n := (q ^ 2 - 1) / 2
  have hq_ge3 : 3 ≤ q := by
    rcases hq_odd with ⟨u, rfl⟩
    omega
  have hq2_ge9 : 9 ≤ q ^ 2 := by nlinarith
  have h2n_eq : 2 * n = q ^ 2 - 1 := by
    rcases hq_odd with ⟨u, rfl⟩
    have hsq : (2 * u + 1) ^ 2 - 1 = 2 * (2 * u * (u + 1)) := by
      zify [show 1 ≤ (2 * u + 1) ^ 2 by nlinarith]
      ring
    dsimp [n]
    omega
  have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hcop : Nat.Coprime q n := coprime_of_mul_eq_sq_sub_one (by omega) h2n_eq
  rw [hermitianDual_le_iff_disjoint_negQImage hq le_rfl hcop hη_norm hδ hη hg_monic hg_dvd,
    hg_def, Finset.disjoint_left]
  intro w hw hmem_img
  obtain ⟨z, hz, hneg_eq⟩ := Finset.mem_image.mp hmem_img
  obtain ⟨j, hj, rfl⟩ := mem_definingSetI.mp hw
  obtain ⟨i, hi, rfl⟩ := mem_definingSetI.mp hz
  obtain ⟨_, hmod0⟩ := negQMod_lt_and_add_mod (q := q) (m := 2 * n) (z := 1 + i * 2) (by omega)
  rw [hneg_eq] at hmod0
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod0
  have hi_le : i ≤ q - 2 := by omega
  have hj_le : j ≤ q - 2 := by omega
  have hk_ne0 : k ≠ 0 := by
    intro hk0
    rw [hk0, mul_zero] at hk
    omega
  have hk_lt2 : k < 2 := by
    by_contra hk_ge2
    have hqi : q * i ≤ q * (q - 2) := Nat.mul_le_mul_left q hi_le
    have hk2 : 2 * (2 * n) ≤ 2 * n * k := by
      have : 2 * n * 2 ≤ 2 * n * k := Nat.mul_le_mul_left (2 * n) (by omega)
      omega
    zify [show 2 ≤ q by omega, show 1 ≤ q ^ 2 by omega] at hi_le hj_le h2n_eq hqi hk hk2
    linarith
  have hk1 : k = 1 := by omega
  rw [hk1, mul_one, h2n_eq] at hk
  rcases hq_odd with ⟨u, rfl⟩
  rcases le_or_gt i (u - 1) with hiu | hiu
  · have hqi : (2 * u + 1) * i ≤ (2 * u + 1) * (u - 1) := Nat.mul_le_mul_left _ hiu
    zify [show 1 ≤ u by omega, show 2 ≤ 2 * u + 1 by omega, show 1 ≤ (2 * u + 1) ^ 2 by omega]
      at hj_le hk hqi
    linarith
  · have hqi : (2 * u + 1) * u ≤ (2 * u + 1) * i := Nat.mul_le_mul_left _ (by omega)
    zify [show 1 ≤ (2 * u + 1) ^ 2 by omega] at hk hqi
    linarith

/-- **Lemma 4.1, Part 2 (`main.tex:183`)**: for `Odd q`, `Even r` with `r ≠ 2` and `r ∣ q + 1`,
`λ = (q + 1) / r`, `n = λ * (q - 1)`, and `1 ≤ δ₀ ≤ (q - 1) / 2`, any `η`-constacyclic code over
`𝔽_{q^2}` with defining set `Z₁(r, δ₀) = {1 + i * r | 0 ≤ i < δ₀}` contains its Hermitian dual
(`C^{⊥_H} ≤ C`). -/
theorem lemma_4_1_part2 {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    {q r δ₀ : ℕ} (hq_odd : Odd q) (hq : Nat.card F = q ^ 2)
    (hr_even : Even r) (hr_ne : r ≠ 2) (hr_dvd : r ∣ q + 1)
    (hδ₀_pos : 1 ≤ δ₀) (hδ₀_le : δ₀ ≤ (q - 1) / 2) {η : Fˣ}
    (hη_norm : (η : F) ^ (q + 1) = 1) {δ : K}
    (hδ : IsPrimitiveRoot δ (r * (((q + 1) / r) * (q - 1))))
    (hη : δ ^ (((q + 1) / r) * (q - 1)) = algebraMap F K (η : F)) {g : F[X]}
    (hg_monic : g.Monic) (hg_dvd : g ∣ X ^ (((q + 1) / r) * (q - 1)) - C (η : F))
    (hg_def : definingSet r (((q + 1) / r) * (q - 1)) δ g = definingSetI r δ₀) :
    Submodule.hermitianDual q hq (cyclicCodeOfGenPoly (((q + 1) / r) * (q - 1)) g) ≤
      cyclicCodeOfGenPoly (((q + 1) / r) * (q - 1)) g := by
  set lam := (q + 1) / r
  set n := lam * (q - 1)
  obtain ⟨u, rfl⟩ := hr_even
  have hu_ne0 : u ≠ 0 := by
    rintro rfl
    simp at hr_dvd
  have hu_ge2 : 2 ≤ u := by omega
  have hrlam : (u + u) * lam = q + 1 := Nat.mul_div_cancel' hr_dvd
  have hlam_pos : 1 ≤ lam := by
    rcases Nat.eq_zero_or_pos lam with h0 | hpos
    · rw [h0, mul_zero] at hrlam
      omega
    · exact hpos
  have hq_ge3 : 3 ≤ q := by
    rcases hq_odd with ⟨m, rfl⟩
    omega
  have hn_pos : 0 < n := Nat.mul_pos hlam_pos (by omega)
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hrn_eq : (u + u) * n = q ^ 2 - 1 := by
    calc (u + u) * n = ((u + u) * lam) * (q - 1) := by dsimp [n]; ring
      _ = (q + 1) * (q - 1) := by rw [hrlam]
      _ = q ^ 2 - 1 := by
          zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
          ring
  have hcop : Nat.Coprime q n := coprime_of_mul_eq_sq_sub_one (by omega) hrn_eq
  rw [hermitianDual_le_iff_disjoint_negQImage hq (by omega) hcop hη_norm hδ hη hg_monic hg_dvd,
    hg_def, Finset.disjoint_left]
  intro w hw hmem_img
  obtain ⟨z, hz, hneg_eq⟩ := Finset.mem_image.mp hmem_img
  obtain ⟨j, hj, rfl⟩ := mem_definingSetI.mp hw
  obtain ⟨i, hi, rfl⟩ := mem_definingSetI.mp hz
  obtain ⟨_, hmod0⟩ := negQMod_lt_and_add_mod (q := q) (m := (u + u) * n) (z := 1 + i * (u + u))
    (Nat.mul_pos (by omega) hn_pos)
  rw [hneg_eq] at hmod0
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod0
  have h2i_le : 2 * i ≤ q - 3 := by omega
  have h2j_le : 2 * j ≤ q - 3 := by omega
  have hdiv_r : lam + j + q * i = k * lam * (q - 1) := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < u + u)
    calc (u + u) * (lam + j + q * i)
        = ((u + u) * lam + 1 + j * (u + u)) + q * (1 + i * (u + u)) - (q + 1) := by
          zify [show q + 1 ≤ ((u + u) * lam + 1 + j * (u + u)) + q * (1 + i * (u + u)) by omega]
          ring
      _ = (1 + j * (u + u)) + q * (1 + i * (u + u)) := by rw [hrlam]; omega
      _ = (u + u) * n * k := hk
      _ = (u + u) * (k * lam * (q - 1)) := by dsimp [n]; ring
  have hq1_mul : (q - 1) * i + (lam + j + i) = (q - 1) * (k * lam) := by
    have hqi : q * i = (q - 1) * i + i := by
      zify [show 1 ≤ q by omega]
      ring
    linarith
  have hi_le_klam : i ≤ k * lam := by
    have hle_mul : (q - 1) * i ≤ (q - 1) * (k * lam) := by omega
    exact Nat.le_of_mul_le_mul_left hle_mul (by omega)
  have hsum_eq : lam + j + i = (q - 1) * (k * lam - i) := by
    zify [show 1 ≤ q by omega, hi_le_klam] at hq1_mul ⊢
    linear_combination hq1_mul
  have hquot_ge1 : 1 ≤ k * lam - i := by
    by_contra h0
    have hq0 : k * lam - i = 0 := by omega
    rw [hq0, mul_zero] at hsum_eq
    omega
  have hquot_lt2 : k * lam - i < 2 := by
    by_contra hge2
    have h4lam : 4 * lam ≤ q + 1 := by nlinarith
    have h1 : lam + j + i < 2 * (q - 1) := by omega
    nlinarith
  have hquot1 : k * lam - i = 1 := by omega
  rw [hquot1, mul_one] at hsum_eq
  have hi_succ : i + 1 = k * lam := by omega
  have hij_sum : (i + 1) + (j + 1) = (2 * u - 1) * lam := by
    zify [show 1 ≤ 2 * u by omega, show 1 ≤ q by omega] at hsum_eq hrlam ⊢
    linear_combination hsum_eq - hrlam
  have hk_le : k ≤ 2 * u - 1 := by
    have hmul_le : k * lam ≤ (2 * u - 1) * lam := by omega
    exact Nat.le_of_mul_le_mul_right hmul_le hlam_pos
  have hj_succ : j + 1 = (2 * u - 1 - k) * lam := by
    have hsub : (2 * u - 1 - k) * lam = (2 * u - 1) * lam - k * lam := Nat.sub_mul _ _ _
    omega
  have h2ulam : 2 * (u * lam) = q + 1 := by
    linarith [show (u + u) * lam = 2 * (u * lam) by ring]
  rcases le_or_gt u k with huk | huk
  · have hmul : u * lam ≤ i + 1 := hi_succ ▸ Nat.mul_le_mul_right lam huk
    omega
  · have hmul : u * lam ≤ j + 1 := by
      rw [hj_succ]
      exact Nat.mul_le_mul_right lam (by omega)
    omega

end Lemma4_1

/-! ### 3. Construction I main theorems (`Theorems 4.2–4.3`, `main.tex:188-202`) -/

section MainTheorems

/-- **Theorem 4.2 (`main.tex:188`)**: for every odd prime power `q` and `n = (q ^ 2 - 1) / 2`,
negacyclic codes over `𝔽_{q^2}` with defining sets `Z₁(2, s)` and `Z₁(2, t)` (`1 ≤ t ≤ s ≤ q - 1`)
yield an optimal `[[n, n - s - t, (s + 1)/(t + 1)]]_{q^2}` asymmetric quantum code. -/
theorem theorem_4_2 {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F] [DecidableEq F]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {q s t : ℕ} (hq_odd : Odd q) (hq : Nat.card F = q ^ 2)
    (ht : 1 ≤ t) (hts : t ≤ s) (hs : s ≤ q - 1) :
    ∃ Q : Submodule ℂ (EuclideanSpace ℂ (Fin ((q ^ 2 - 1) / 2) → I → ZMod p)),
      IsAsymmetricQuantumCode α β ((q ^ 2 - 1) / 2) ((q ^ 2 - 1) / 2 - s - t)
        (s + 1) (t + 1) Q ∧
      IsOptimalAsymmetricQuantumCode ((q ^ 2 - 1) / 2) ((q ^ 2 - 1) / 2 - s - t)
        (s + 1) (t + 1) := by
  set n := (q ^ 2 - 1) / 2
  have hq_ge3 : 3 ≤ q := by
    have h1 := FiniteField.one_lt_of_natCard_eq_sq hq
    rcases hq_odd with ⟨u, rfl⟩
    omega
  have hq2_ge9 : 9 ≤ q ^ 2 := by nlinarith
  have h2n_eq : 2 * n = q ^ 2 - 1 := by
    rcases hq_odd with ⟨u, rfl⟩
    have hsq : (2 * u + 1) ^ 2 - 1 = 2 * (2 * u * (u + 1)) := by
      zify [show 1 ≤ (2 * u + 1) ^ 2 by nlinarith]
      ring
    dsimp [n]
    omega
  have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨hn_pos.ne'⟩
  have h4q1 : 4 * (q - 1) ≤ 2 * n := by
    zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by omega] at h2n_eq ⊢
    nlinarith
  have hq1_le_n : q - 1 ≤ n := by omega
  have hst_le_n : s + t ≤ n := by omega
  obtain ⟨δ, hδ⟩ := exists_primitiveRoot_of_dvd_natCard_sub_one (F := F) (m := 2 * n)
    ⟨1, by rw [hq, h2n_eq, mul_one]⟩
  have hδ0 : δ ≠ 0 := hδ.ne_zero (by omega)
  let η : Fˣ := Units.mk0 (δ ^ n) (pow_ne_zero n hδ0)
  have hη : δ ^ n = algebraMap F F (η : F) := rfl
  have hη_norm : (η : F) ^ (q + 1) = 1 := by
    change (δ ^ n) ^ (q + 1) = 1
    rw [← pow_mul]
    obtain ⟨u, rfl⟩ := hq_odd
    have hmul : n * (2 * u + 1 + 1) = (2 * n) * (u + 1) := by ring
    rw [hmul, pow_mul, hδ.pow_eq_one, one_pow]
  have hcop_2n : Nat.Coprime q (2 * n) :=
    (Nat.coprime_two_right.mpr hq_odd).mul_right (coprime_of_mul_eq_sq_sub_one (by omega) h2n_eq)
  have hclosed :
      ∀ δ₀ ≤ n, ∀ j ∈ definingSetI 2 δ₀, cyclotomicCoset q (2 * n) j ⊆ definingSetI 2 δ₀ := by
    intro δ₀ hδ₀ j hj
    obtain ⟨i, hi, rfl⟩ := mem_definingSetI.mp hj
    have hlam_eq : ((q + 1) / 2) * (q - 1) = n := by
      obtain ⟨u, rfl⟩ := hq_odd
      have hdiv2 : (2 * u + 1 + 1) / 2 = u + 1 := by omega
      rw [hdiv2]
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2)
      rw [h2n_eq]
      zify [show 1 ≤ 2 * u + 1 by omega, show 1 ≤ (2 * u + 1) ^ 2 by nlinarith]
      ring
    have hcos := cyclotomicCoset_singleton_of_dvd_add_one hq_odd even_two
      (even_iff_two_dvd.mp (hq_odd.add_odd odd_one)) (hlam_eq.symm ▸ lt_of_lt_of_le hi hδ₀)
    rw [hlam_eq] at hcos
    rw [hcos, Finset.singleton_subset_iff]
    exact mem_definingSetI.mpr ⟨i, hi, rfl⟩
  obtain ⟨g₂, hg₂_monic, hg₂_dvd, hg₂_def⟩ :=
    exists_monic_dvd_definingSet_eq hq le_rfl hn_pos hcop_2n hδ hη
      (definingSetI_subset_omegaFinset (le_trans (le_trans hts hs) hq1_le_n))
      (hclosed t (le_trans (le_trans hts hs) hq1_le_n))
  obtain ⟨g₁, hg₁_monic, hg₁_dvd, hg₁_def⟩ :=
    exists_monic_dvd_definingSet_eq hq le_rfl hn_pos hcop_2n hδ hη
      (definingSetI_subset_omegaFinset (le_trans hs hq1_le_n))
      (hclosed s (le_trans hs hq1_le_n))
  let C₂ : LinearCode F (Fin n) := cyclicCodeOfGenPoly n g₂
  let C₁ : LinearCode F (Fin n) := cyclicCodeOfGenPoly n g₁
  have hdim₂ : Module.finrank F C₂ = n - t := by
    rw [finrank_cyclicCodeOfGenPoly_eq_sub_card_definingSet (by omega) hδ hη hg₂_monic hg₂_dvd,
      hg₂_def, card_definingSetI (by omega)]
  have hdim₁ : Module.finrank F C₁ = n - s := by
    rw [finrank_cyclicCodeOfGenPoly_eq_sub_card_definingSet (by omega) hδ hη hg₁_monic hg₁_dvd,
      hg₁_def, card_definingSetI (by omega)]
  have hd₂ : Set.hammingMinDist (C₂ : Set (Fin n → F)) = t + 1 := by
    refine (hammingMinDist_eq_of_finrank_eq_sub (show t < n by omega) hdim₂ ?_).2
    have hne₂ : C₂ ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hdim₂
      omega
    refine constacyclic_bch_bound_one (by omega) hδ (show 2 ≤ t + 1 by omega) hne₂ fun i hi ↦ ?_
    have hi_lt : i < t := by simpa using hi
    have hmem : 1 + i * 2 ∈ definingSet 2 n δ g₂ := by
      rw [hg₂_def]
      exact mem_definingSetI.mpr ⟨i, hi_lt, rfl⟩
    exact (mem_definingSet.mp hmem).2
  have hd₁ : Set.hammingMinDist (C₁ : Set (Fin n → F)) = s + 1 := by
    refine (hammingMinDist_eq_of_finrank_eq_sub (show s < n by omega) hdim₁ ?_).2
    have hne₁ : C₁ ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hdim₁
      omega
    refine constacyclic_bch_bound_one (by omega) hδ (show 2 ≤ s + 1 by omega) hne₁ fun i hi ↦ ?_
    have hi_lt : i < s := by simpa using hi
    have hmem : 1 + i * 2 ∈ definingSet 2 n δ g₁ := by
      rw [hg₁_def]
      exact mem_definingSetI.mpr ⟨i, hi_lt, rfl⟩
    exact (mem_definingSet.mp hmem).2
  have hdual₁ : Submodule.hermitianDual q hq C₁ ≤ C₁ :=
    lemma_4_1_part1 hq_odd hq (by omega) hs hη_norm hδ hη hg₁_monic hg₁_dvd hg₁_def
  have hC₁_le_C₂ : C₁ ≤ C₂ := by
    rw [cyclicCodeOfGenPoly_le_iff_definingSet_subset (by omega) hδ hη hg₁_monic hg₁_dvd hg₂_monic
      hg₂_dvd, hg₁_def, hg₂_def]
    exact definingSetI_mono hts
  exact hermitianCSS_mds_code_of_le hαβ hq (hdual₁.trans hC₁_le_C₂) hdim₁ hdim₂ hst_le_n hd₁ hd₂

/-- **Theorem 4.3 (`main.tex:197`)**: for every odd prime power `q`, even divisor `r ≠ 2` of
`q + 1`, `λ = (q + 1) / r`, and `n = λ * (q - 1)`, `η`-constacyclic codes over `𝔽_{q^2}` with
defining sets `Z₁(r, s)` and `Z₁(r, t)` (`1 ≤ t ≤ s ≤ (q - 1) / 2`) yield an optimal
`[[n, n - s - t, (s + 1)/(t + 1)]]_{q^2}` asymmetric quantum code. -/
theorem theorem_4_3 {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F] [DecidableEq F]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {q r s t : ℕ} (hq_odd : Odd q) (hq : Nat.card F = q ^ 2)
    (hr_even : Even r) (hr_ne : r ≠ 2) (hr_dvd : r ∣ q + 1)
    (ht : 1 ≤ t) (hts : t ≤ s) (hs : s ≤ (q - 1) / 2) :
    ∃ Q : Submodule ℂ (EuclideanSpace ℂ (Fin (((q + 1) / r) * (q - 1)) → I → ZMod p)),
      IsAsymmetricQuantumCode α β (((q + 1) / r) * (q - 1))
        (((q + 1) / r) * (q - 1) - s - t) (s + 1) (t + 1) Q ∧
      IsOptimalAsymmetricQuantumCode (((q + 1) / r) * (q - 1))
        (((q + 1) / r) * (q - 1) - s - t) (s + 1) (t + 1) := by
  set lam := (q + 1) / r
  set n := lam * (q - 1)
  have hr_ge4 : 4 ≤ r := by
    rcases hr_even with ⟨u, rfl⟩
    have hu_ne0 : u ≠ 0 := by
      rintro rfl
      simp at hr_dvd
    omega
  have hrlam : r * lam = q + 1 := Nat.mul_div_cancel' hr_dvd
  have hlam_pos : 1 ≤ lam := by
    rcases Nat.eq_zero_or_pos lam with h0 | hpos
    · rw [h0, mul_zero] at hrlam
      omega
    · exact hpos
  have hq_ge3 : 3 ≤ q := by nlinarith
  have hn_pos : 0 < n := Nat.mul_pos hlam_pos (by omega)
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hrn_eq : r * n = q ^ 2 - 1 := by
    calc r * n = (r * lam) * (q - 1) := by dsimp [n]; ring
      _ = (q + 1) * (q - 1) := by rw [hrlam]
      _ = q ^ 2 - 1 := by
          zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
          ring
  have hq1_le_n : q - 1 ≤ n := by
    have : 1 * (q - 1) ≤ lam * (q - 1) := Nat.mul_le_mul_right (q - 1) hlam_pos
    simpa [n] using this
  have hst_le_n : s + t ≤ n := by omega
  obtain ⟨δ, hδ⟩ := exists_primitiveRoot_of_dvd_natCard_sub_one (F := F) (m := r * n)
    ⟨1, by rw [hq, hrn_eq, mul_one]⟩
  have hδ0 : δ ≠ 0 := hδ.ne_zero (Nat.mul_pos (by omega) hn_pos).ne'
  let η : Fˣ := Units.mk0 (δ ^ n) (pow_ne_zero n hδ0)
  have hη : δ ^ n = algebraMap F F (η : F) := rfl
  have hη_norm : (η : F) ^ (q + 1) = 1 := by
    change (δ ^ n) ^ (q + 1) = 1
    rw [← pow_mul, ← hrlam]
    have hmul : n * (r * lam) = (r * n) * lam := by ring
    rw [hmul, pow_mul, hδ.pow_eq_one, one_pow]
  have hcop_rn : Nat.Coprime q (r * n) := by
    have hcop_r : Nat.Coprime q r := by
      refine Nat.coprime_of_dvd' fun d _ hdq hdr ↦ ?_
      exact (Nat.dvd_add_right hdq).mp (dvd_trans hdr hr_dvd)
    exact hcop_r.mul_right (coprime_of_mul_eq_sq_sub_one (by omega) hrn_eq)
  have hclosed :
      ∀ δ₀ ≤ n, ∀ j ∈ definingSetI r δ₀, cyclotomicCoset q (r * n) j ⊆ definingSetI r δ₀ := by
    intro δ₀ hδ₀ j hj
    obtain ⟨i, hi, rfl⟩ := mem_definingSetI.mp hj
    have hcos := cyclotomicCoset_singleton_of_dvd_add_one hq_odd hr_even hr_dvd
      (lt_of_lt_of_le hi hδ₀)
    rw [hcos, Finset.singleton_subset_iff]
    exact mem_definingSetI.mpr ⟨i, hi, rfl⟩
  obtain ⟨g₂, hg₂_monic, hg₂_dvd, hg₂_def⟩ :=
    exists_monic_dvd_definingSet_eq hq (by omega) hn_pos hcop_rn hδ hη
      (definingSetI_subset_omegaFinset (by omega))
      (hclosed t (by omega))
  obtain ⟨g₁, hg₁_monic, hg₁_dvd, hg₁_def⟩ :=
    exists_monic_dvd_definingSet_eq hq (by omega) hn_pos hcop_rn hδ hη
      (definingSetI_subset_omegaFinset (by omega))
      (hclosed s (by omega))
  let C₂ : LinearCode F (Fin n) := cyclicCodeOfGenPoly n g₂
  let C₁ : LinearCode F (Fin n) := cyclicCodeOfGenPoly n g₁
  have hdim₂ : Module.finrank F C₂ = n - t := by
    rw [finrank_cyclicCodeOfGenPoly_eq_sub_card_definingSet (by omega) hδ hη hg₂_monic hg₂_dvd,
      hg₂_def, card_definingSetI (by omega)]
  have hdim₁ : Module.finrank F C₁ = n - s := by
    rw [finrank_cyclicCodeOfGenPoly_eq_sub_card_definingSet (by omega) hδ hη hg₁_monic hg₁_dvd,
      hg₁_def, card_definingSetI (by omega)]
  have hd₂ : Set.hammingMinDist (C₂ : Set (Fin n → F)) = t + 1 := by
    refine (hammingMinDist_eq_of_finrank_eq_sub (show t < n by omega) hdim₂ ?_).2
    have hne₂ : C₂ ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hdim₂
      omega
    refine constacyclic_bch_bound_one (by omega) hδ (show 2 ≤ t + 1 by omega) hne₂ fun i hi ↦ ?_
    have hi_lt : i < t := by simpa using hi
    have hmem : 1 + i * r ∈ definingSet r n δ g₂ := by
      rw [hg₂_def]
      exact mem_definingSetI.mpr ⟨i, hi_lt, rfl⟩
    exact (mem_definingSet.mp hmem).2
  have hd₁ : Set.hammingMinDist (C₁ : Set (Fin n → F)) = s + 1 := by
    refine (hammingMinDist_eq_of_finrank_eq_sub (show s < n by omega) hdim₁ ?_).2
    have hne₁ : C₁ ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hdim₁
      omega
    refine constacyclic_bch_bound_one (by omega) hδ (show 2 ≤ s + 1 by omega) hne₁ fun i hi ↦ ?_
    have hi_lt : i < s := by simpa using hi
    have hmem : 1 + i * r ∈ definingSet r n δ g₁ := by
      rw [hg₁_def]
      exact mem_definingSetI.mpr ⟨i, hi_lt, rfl⟩
    exact (mem_definingSet.mp hmem).2
  have hdual₁ : Submodule.hermitianDual q hq C₁ ≤ C₁ :=
    lemma_4_1_part2 hq_odd hq hr_even hr_ne hr_dvd (by omega) hs hη_norm hδ hη hg₁_monic hg₁_dvd
      hg₁_def
  have hC₁_le_C₂ : C₁ ≤ C₂ := by
    rw [cyclicCodeOfGenPoly_le_iff_definingSet_subset (by omega) hδ hη hg₁_monic hg₁_dvd hg₂_monic
      hg₂_dvd, hg₁_def, hg₂_def]
    exact definingSetI_mono hts
  exact hermitianCSS_mds_code_of_le hαβ hq (hdual₁.trans hC₁_le_C₂) hdim₁ hdim₂ hst_le_n hd₁ hd₂

end MainTheorems

/-! ### 4. Examples 4.4 and 4.5: Tables 1 and 2 (`main.tex:203-243`) -/

section Examples

/-- The 36 parameter quadruples `(n, k, d_z, d_x)` of `[[n, k, d_z/d_x]]_{81}` asymmetric quantum
codes in Table 1 (`Example 4.4`, `main.tex:208-223`, `q = 9`, `n = 40`). -/
def table1Parameters : List (ℕ × ℕ × ℕ × ℕ) :=
  [ (40, 38, 2, 2), (40, 37, 3, 2), (40, 36, 4, 2), (40, 35, 5, 2), (40, 34, 6, 2),
    (40, 33, 7, 2), (40, 32, 8, 2), (40, 31, 9, 2), (40, 36, 3, 3),
    (40, 35, 4, 3), (40, 34, 5, 3), (40, 33, 6, 3), (40, 32, 7, 3), (40, 31, 8, 3),
    (40, 30, 9, 3), (40, 34, 4, 4), (40, 33, 5, 4), (40, 32, 6, 4),
    (40, 31, 7, 4), (40, 30, 8, 4), (40, 29, 9, 4), (40, 32, 5, 5), (40, 31, 6, 5),
    (40, 30, 7, 5), (40, 29, 8, 5), (40, 28, 9, 5), (40, 30, 6, 6),
    (40, 29, 7, 6), (40, 28, 8, 6), (40, 27, 9, 6), (40, 28, 7, 7), (40, 27, 8, 7),
    (40, 26, 9, 7), (40, 26, 8, 8), (40, 25, 9, 8), (40, 24, 9, 9) ]

/-- Definitional expansion of `table1Parameters`. -/
theorem table1Parameters_def :
    table1Parameters =
      [ (40, 38, 2, 2), (40, 37, 3, 2), (40, 36, 4, 2), (40, 35, 5, 2), (40, 34, 6, 2),
        (40, 33, 7, 2), (40, 32, 8, 2), (40, 31, 9, 2), (40, 36, 3, 3),
        (40, 35, 4, 3), (40, 34, 5, 3), (40, 33, 6, 3), (40, 32, 7, 3), (40, 31, 8, 3),
        (40, 30, 9, 3), (40, 34, 4, 4), (40, 33, 5, 4), (40, 32, 6, 4),
        (40, 31, 7, 4), (40, 30, 8, 4), (40, 29, 9, 4), (40, 32, 5, 5), (40, 31, 6, 5),
        (40, 30, 7, 5), (40, 29, 8, 5), (40, 28, 9, 5), (40, 30, 6, 6),
        (40, 29, 7, 6), (40, 28, 8, 6), (40, 27, 9, 6), (40, 28, 7, 7), (40, 27, 8, 7),
        (40, 26, 9, 7), (40, 26, 8, 8), (40, 25, 9, 8), (40, 24, 9, 9) ] := by
  rfl

/-- **Example 4.4 (`main.tex:203-224`, Table 1)**: for `q = 9` (`|F| = 81`, `n = 40`), every pair
`(s, t)` with `1 ≤ t ≤ s ≤ 8` produces an optimal `[[40, 40 - s - t, (s + 1)/(t + 1)]]_{81}`
asymmetric quantum code, and all 36 parameter triples in `table1Parameters` arise in this way. -/
theorem example_4_4_table1 {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F]
    [DecidableEq F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    (hq : Nat.card F = 81) :
    (∀ s t : ℕ, 1 ≤ t → t ≤ s → s ≤ 8 →
      ∃ Q : Submodule ℂ (EuclideanSpace ℂ (Fin 40 → I → ZMod p)),
        IsAsymmetricQuantumCode α β 40 (40 - s - t) (s + 1) (t + 1) Q ∧
        IsOptimalAsymmetricQuantumCode 40 (40 - s - t) (s + 1) (t + 1)) ∧
    (∀ params ∈ table1Parameters,
      ∃ s ∈ Finset.Icc 1 8, ∃ t ∈ Finset.Icc 1 s,
        params = (40, 40 - s - t, s + 1, t + 1)) := by
  refine ⟨fun s t ht hts hs ↦ ?_, by decide⟩
  exact theorem_4_2 hαβ (q := 9) (by decide) (by omega) ht hts (by omega)

/-- The 15 parameter quadruples `(n, k, d_z, d_x)` of `[[n, k, d_z/d_x]]_{121}` asymmetric quantum
codes in Table 2 (`Example 4.5`, `main.tex:231-242`, `q = 11`, `r = 4`, `λ = 3`, `n = 30`). -/
def table2Parameters : List (ℕ × ℕ × ℕ × ℕ) :=
  [ (30, 28, 2, 2), (30, 27, 3, 2), (30, 26, 4, 2), (30, 25, 5, 2), (30, 24, 6, 2),
    (30, 26, 3, 3), (30, 25, 4, 3), (30, 24, 5, 3), (30, 23, 6, 3), (30, 24, 4, 4),
    (30, 23, 5, 4), (30, 22, 6, 4), (30, 22, 5, 5), (30, 21, 6, 5), (30, 20, 6, 6) ]

/-- Definitional expansion of `table2Parameters`. -/
theorem table2Parameters_def :
    table2Parameters =
      [ (30, 28, 2, 2), (30, 27, 3, 2), (30, 26, 4, 2), (30, 25, 5, 2), (30, 24, 6, 2),
        (30, 26, 3, 3), (30, 25, 4, 3), (30, 24, 5, 3), (30, 23, 6, 3), (30, 24, 4, 4),
        (30, 23, 5, 4), (30, 22, 6, 4), (30, 22, 5, 5), (30, 21, 6, 5), (30, 20, 6, 6) ] := by
  rfl

/-- **Example 4.5 (`main.tex:226-243`, Table 2)**: for `q = 11`, `r = 4`, `λ = 3` (`|F| = 121`,
`n = 30`), every pair `(s, t)` with `1 ≤ t ≤ s ≤ 5` produces an optimal
`[[30, 30 - s - t, (s + 1)/(t + 1)]]_{121}` asymmetric quantum code, and all 15 parameter triples
in `table2Parameters` arise in this way. -/
theorem example_4_5_table2 {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F]
    [DecidableEq F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    (hq : Nat.card F = 121) :
    (∀ s t : ℕ, 1 ≤ t → t ≤ s → s ≤ 5 →
      ∃ Q : Submodule ℂ (EuclideanSpace ℂ (Fin 30 → I → ZMod p)),
        IsAsymmetricQuantumCode α β 30 (30 - s - t) (s + 1) (t + 1) Q ∧
        IsOptimalAsymmetricQuantumCode 30 (30 - s - t) (s + 1) (t + 1)) ∧
    (∀ params ∈ table2Parameters,
      ∃ s ∈ Finset.Icc 1 5, ∃ t ∈ Finset.Icc 1 s,
        params = (30, 30 - s - t, s + 1, t + 1)) := by
  refine ⟨fun s t ht hts hs ↦ ?_, by decide⟩
  exact theorem_4_3 hαβ (q := 11) (r := 4) (by decide) (by omega) (by decide) (by decide)
    (by decide) ht hts (by omega)

end Examples

end Papers.arxiv_1403_7755
