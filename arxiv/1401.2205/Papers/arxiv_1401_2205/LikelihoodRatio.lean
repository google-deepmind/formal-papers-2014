module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Berthet, "Optimal Testing for
   Planted Satisfiability Problems", arXiv:1401.2205 (v3), https://arxiv.org/abs/1401.2205.
   Original paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1401_2205.Defs
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
public import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Likelihood Ratio, Neyman--Pearson Identity, and Total Variation Bounds

This module formalizes the exact likelihood-ratio and total-variation identities from Quentin
Berthet, *Optimal Testing for Planted Satisfiability Problems* (`arXiv:1401.2205v3`, Sections 1,
2.1, and 4):

1. Exact point masses of $\mathbf{P}_{\mathrm{unif}}$, $\mathbf{P}_{x^*}$, and
   $\mathbf{P}_{\mathrm{planted}}$ on $\mathcal{F}_{n,m}^k$, together with the closed-form
   expectation $\mathbb{E}_{\mathrm{unif}}[Z] = 2^n (1 - 2^{-k})^m$.
2. Exact likelihood-ratio identity
   $\mathbf{P}_{\mathrm{planted}}(\phi) / \mathbf{P}_{\mathrm{unif}}(\phi) =
   Z(\phi) / \mathbb{E}_{\mathrm{unif}}[Z]$.
3. Exact Neyman--Pearson error sum for the likelihood-ratio test $\Psi_{\mathrm{LR}}$:
   $\mathbf{P}_{\mathrm{unif}}(\Psi_{\mathrm{LR}}(\phi) = 1) +
   \mathbf{P}_{\mathrm{planted}}(\Psi_{\mathrm{LR}}(\phi) = 0) =
   1 - d_{\mathrm{TV}}(\mathbf{P}_{\mathrm{unif}}, \mathbf{P}_{\mathrm{planted}})$,
   where $d_{\mathrm{TV}} = \frac{1}{2}\,\mathrm{tvDist}$ in Mathlib's $\ell^1$ normalization,
   together with the positive-part representation
   $d_{\mathrm{TV}}(\mathbf{P}_{\mathrm{unif}}, \mathbf{P}_{\mathrm{planted}}) =
   \mathbb{E}_{\mathrm{unif}}[(1 - Z(\phi)/\mathbb{E}_{\mathrm{unif}}[Z])_+]$.
4. Data-processing monotonicity of total variation distance in the clause count $m$, and total
   variation optimality of $\mathbf{P}_{\mathrm{SAT}}$ among all distributions supported on
   $\mathsf{SAT}$ (Section 4).

## Main declarations

* `Papers.«arxiv-1401.2205».unifDist_real_singleton`,
  `Papers.«arxiv-1401.2205».plantedGiven_real_singleton`,
  `Papers.«arxiv-1401.2205».plantedDist_real_singleton`:
  exact point-mass formulas under $\mathbf{P}_{\mathrm{unif}}$, $\mathbf{P}_{x^*}$, and
  $\mathbf{P}_{\mathrm{planted}}$.
* `Papers.«arxiv-1401.2205».integral_satCount_unifDist`:
  exact expectation $\mathbb{E}_{\mathrm{unif}}[Z] = 2^n (1 - 2^{-k})^m$.
* `Papers.«arxiv-1401.2205».plantedDist_div_unifDist_eq`,
  `Papers.«arxiv-1401.2205».plantedDist_real_singleton_eq_mul_unifDist`:
  likelihood-ratio identity $\mathbf{P}_{\mathrm{planted}}(\phi) / \mathbf{P}_{\mathrm{unif}}(\phi)
  = Z(\phi) / \mathbb{E}_{\mathrm{unif}}[Z]$.
* `Papers.«arxiv-1401.2205».unifDist_lrTest_add_plantedDist_lrTest`,
  `Papers.«arxiv-1401.2205».half_tvDist_unifDist_plantedDist_eq_integral_pos`,
  `Papers.«arxiv-1401.2205».half_tvDist_unifDist_plantedDist_ge_of_tail`,
  `Papers.«arxiv-1401.2205».testRisk_lrTest_le_one_sub_half_tvDist`:
  Neyman--Pearson error identity and divergence-event TV lower bound.
* `Papers.«arxiv-1401.2205».tvDist_unifDist_plantedDist_mono_clauses`:
  monotonicity of total variation distance in the clause count $m$.
* `Papers.«arxiv-1401.2205».plantedDist_satTest_eq_zero`,
  `Papers.«arxiv-1401.2205».testRisk_satTest_eq`,
  `Papers.«arxiv-1401.2205».half_tvDist_unifDist_uniformSatDist`,
  `Papers.«arxiv-1401.2205».uniformSatDist_minimizes_tvDist_among_sat_supported`:
  error of $\Psi_{\mathrm{SAT}}$ and TV optimality of $\mathbf{P}_{\mathrm{SAT}}$ on $\mathsf{SAT}$.

## Source correspondence

From `Ber14_arxiv_v3.tex` (`arXiv:1401.2205v3`):

* Section 1 (lines 302–317): `plantedDist_satTest_eq_zero`, `testRisk_satTest_eq`.
* Section 2.1, Theorem 2.1 proof (lines 345–379): `unifDist_real_singleton`,
  `plantedGiven_real_singleton`, `plantedDist_real_singleton`, `integral_satCount_unifDist`,
  `plantedDist_div_unifDist_eq`, `unifDist_lrTest_add_plantedDist_lrTest`,
  `half_tvDist_unifDist_plantedDist_eq_integral_pos`,
  `half_tvDist_unifDist_plantedDist_ge_of_tail`, `tvDist_unifDist_plantedDist_mono_clauses`.
* Section 4 (lines 553–555): `half_tvDist_unifDist_uniformSatDist`,
  `uniformSatDist_minimizes_tvDist_among_sat_supported`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_1401_2205

/-! ### Finite-Space Probability Helpers -/

section FiniteHelpers

/-- Exact formula for `(uniformOn s).real t` when `s` is finite. -/
private theorem uniformOn_real_eq {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {s : Set α} (hs : s.Finite) (t : Set α) :
    (uniformOn s).real t = ((s ∩ t).ncard : ℝ) / (s.ncard : ℝ) := by
  rw [Set.ncard_eq_toFinset_card _ (hs.inter_of_left t), Set.ncard_eq_toFinset_card _ hs]
  simp [Measure.real_def, uniformOn, cond_apply hs.measurableSet,
    Measure.count_apply_finite _ (hs.inter_of_left t),
    Measure.count_apply_finite _ hs, div_eq_inv_mul]

/-- Helper expressing `μ.real {x | p x = true}` as a filtered `Finset.univ` sum on a `Fintype`. -/
private theorem measureReal_setOf_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (p : α → Bool) :
    μ.real {x | p x = true} = ∑ x : α, if p x = true then μ.real {x} else 0 := by
  have hfin :
      ((Finset.univ.filter fun x : α ↦ p x = true) : Set α) = {x | p x = true} := by
    ext x; simp
  rw [← Finset.sum_filter, sum_measureReal_singleton, hfin]

/-- Complement probability identity `μ.real sᶜ = 1 - μ.real s` on a finite probability space. -/
private theorem measureReal_compl_eq_one_sub {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] (s : Set α) :
    μ.real sᶜ = 1 - μ.real s := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hs : μ.real s = ∑ x : α, if x ∈ s then μ.real {x} else 0 := by
    have hfin : ((Finset.univ.filter fun x : α ↦ x ∈ s) : Set α) = s := by
      ext x; simp
    rw [← Finset.sum_filter, sum_measureReal_singleton, hfin]
  have hsc : μ.real sᶜ = ∑ x : α, if x ∈ s then 0 else μ.real {x} := by
    have hfin : ((Finset.univ.filter fun x : α ↦ x ∉ s) : Set α) = sᶜ := by
      ext x; simp
    have hite :
        (∑ x : α, if x ∈ s then 0 else μ.real {x}) =
          ∑ x : α, if x ∉ s then μ.real {x} else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> simp
    rw [hite, ← Finset.sum_filter, sum_measureReal_singleton, hfin]
  have hsum_all : ∑ x : α, μ.real {x} = 1 := by
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  have hsplit :
      (∑ x : α, if x ∈ s then μ.real {x} else 0) +
        (∑ x : α, if x ∈ s then 0 else μ.real {x}) =
      ∑ x : α, μ.real {x} := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> ring
  linarith

/-- Eventwise differences between probability measures are bounded by `(1 / 2) * tvDist`:
`|μ.real s - ν.real s| ≤ (1 / 2) * tvDist μ ν`. -/
private theorem abs_measureReal_sub_le_half_tvDist {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set α} (hs : MeasurableSet s) :
    |μ.real s - ν.real s| ≤ (1 / 2) * MeasureTheory.tvDist μ ν := by
  have hbound :
      ∀ (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
        (A : Set α) (hA : MeasurableSet A),
        P.real A - Q.real A ≤ (1 / 2) * MeasureTheory.tvDist P Q := by
    intro P Q _ _ A hA
    have hetv := MeasureTheory.etvDist_eq_two_mul_iSup_sub (by simp : P Set.univ = Q Set.univ)
    have hle_sup : P A - Q A ≤ ⨆ (B : Set α) (_ : MeasurableSet B), P B - Q B :=
      le_iSup_of_le A (le_iSup_of_le hA le_rfl)
    have h2 : 2 * (P A - Q A) ≤ MeasureTheory.etvDist P Q := by
      rw [hetv]
      exact mul_le_mul_of_nonneg_left hle_sup (by positivity)
    have h2r : 2 * (P A - Q A).toReal ≤ MeasureTheory.tvDist P Q := by
      have hto := ENNReal.toReal_mono (MeasureTheory.etvDist_ne_top P Q) h2
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← MeasureTheory.tvDist] at hto
    have hsub : P.real A - Q.real A ≤ (P A - Q A).toReal := by
      rcases le_total (P A) (Q A) with hle | hge
      · rw [tsub_eq_zero_of_le hle, ENNReal.toReal_zero]
        have : P.real A ≤ Q.real A := ENNReal.toReal_mono (measure_ne_top Q A) hle
        linarith
      · rw [ENNReal.toReal_sub_of_le hge (measure_ne_top P A), Measure.real_def, Measure.real_def]
    linarith
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h2 := hbound ν μ s hs
    rw [MeasureTheory.tvDist_comm ν μ] at h2
    linarith
  · exact hbound μ ν s hs

/-- Evaluating a finite sum of measures on a measurable set distributes over the sum. -/
private theorem finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (E : Set α) :
    (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, add_apply, ih]

end FiniteHelpers

/-! ### Exact Point Masses and Expectation of $Z$ -/

section PointMasses

/-- Exact point mass of `unifDist n m k` at any formula `φ : KFormula n m k`. -/
theorem unifDist_real_singleton {n m k : ℕ} (hkn : k ≤ n) (φ : KFormula n m k) :
    (unifDist n m k).real {φ} =
      (((2 : ℝ) ^ k * (n.descFactorial k : ℝ)) ^ m)⁻¹ := by
  let _ : Nonempty (KFormula n m k) := nonempty_kFormula hkn
  rw [unifDist_def, Measure.real_def, uniformOn_univ,
    Measure.count_singleton' (measurableSet_singleton φ),
    Fintype.card_eq_nat_card, Nat.card_eq_fintype_card, card_kFormula, one_div,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  push_cast
  rfl

/-- Positivity of the singleton mass `(unifDist n m k).real {φ}` when `k ≤ n`. -/
theorem unifDist_real_singleton_pos {n m k : ℕ} (hkn : k ≤ n) (φ : KFormula n m k) :
    0 < (unifDist n m k).real {φ} := by
  rw [unifDist_real_singleton hkn φ]
  have hdesc : 0 < (n.descFactorial k : ℝ) := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hkn)
  positivity

/-- Exact point mass of `plantedGiven n m k x` at any formula `φ : KFormula n m k`. -/
theorem plantedGiven_real_singleton {n m k : ℕ} (hk : 1 ≤ k)
    (x : Fin n → Bool) (φ : KFormula n m k) :
    (plantedGiven n m k x).real {φ} =
      if φ.eval x = true then
        ((((2 : ℝ) ^ k - 1) * (n.descFactorial k : ℝ)) ^ m)⁻¹
      else 0 := by
  have hk1 : 1 ≤ k := hk
  have h1le : (1 : ℕ) ≤ 2 ^ k := Nat.one_le_two_pow
  rw [plantedGiven_def, uniformOn_real_eq (Set.toFinite _)]
  have hcard :
      ({ψ : KFormula n m k | ψ.eval x = true}).ncard =
        ((2 ^ k - 1) * n.descFactorial k) ^ m := by
    rw [← card_kFormula_satisfied n m k x, ← Set.ncard_coe_finset]
    congr 1; ext ψ; simp
  by_cases hφ : φ.eval x = true
  · have hinter : {ψ : KFormula n m k | ψ.eval x = true} ∩ {φ} = {φ} := by
      ext ψ
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        and_iff_right_iff_imp]
      rintro rfl
      exact hφ
    rw [hinter, Set.ncard_singleton, hcard]
    split_ifs
    simp only [Nat.cast_one, one_div]
    push_cast [Nat.cast_sub h1le]
    rfl
  · have hinter : {ψ : KFormula n m k | ψ.eval x = true} ∩ {φ} = ∅ := by
      ext ψ
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro hψ rfl
      exact hφ hψ
    rw [hinter, Set.ncard_empty]
    split_ifs
    simp

/-- Exact point mass of `plantedDist n m k` at any formula `φ : KFormula n m k`:
$\mathbf{P}_{\mathrm{planted}}(\phi) =
\frac{Z(\phi)}{2^n ((2^k - 1) n^{\underline{k}})^m}$. -/
theorem plantedDist_real_singleton {n m k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (φ : KFormula n m k) :
    (plantedDist n m k).real {φ} =
      (φ.satCount : ℝ) *
        (((2 : ℝ) ^ n * (((2 : ℝ) ^ k - 1) * (n.descFactorial k : ℝ)) ^ m)⁻¹) := by
  have hfin : ∀ x : Fin n → Bool, plantedGiven n m k x {φ} ≠ ⊤ := fun x ↦ by
    let _ := isProbabilityMeasure_plantedGiven (m := m) hk hkn x
    exact measure_ne_top _ _
  have hsat :
      (Finset.univ.filter fun x : Fin n → Bool ↦ φ.eval x = true).card = φ.satCount := rfl
  rw [plantedDist_def, Measure.real_def, FunLike.coe_smul, Pi.smul_apply,
    finset_sum_measure_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_sum (fun x _ ↦ hfin x)]
  simp only [← Measure.real_def, plantedGiven_real_singleton hk, Finset.sum_ite,
    Finset.sum_const, nsmul_eq_mul, hsat]
  ring

/-- Closed-form expectation of the number of satisfying assignments under
$\mathbf{P}_{\mathrm{unif}}$: $\mathbb{E}_{\mathrm{unif}}[Z] = 2^n (1 - 2^{-k})^m$. -/
theorem integral_satCount_unifDist {n m k : ℕ} (hkn : k ≤ n) :
    ∫ φ, (φ.satCount : ℝ) ∂(unifDist n m k) = expectedSatCountUnif n m k := by
  let _ := isProbabilityMeasure_unifDist (m := m) hkn
  rw [integral_fintype]
  swap
  · exact Integrable.of_finite
  have hsum_fn :
      ∀ φ : KFormula n m k,
        (φ.satCount : ℝ) = ∑ x : Fin n → Bool, if φ.eval x = true then (1 : ℝ) else 0 := by
    intro φ
    rw [KFormula.satCount_def, KFormula.satSet_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hsum_fn, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm :
      ∀ x : Fin n → Bool,
        (∑ φ : KFormula n m k,
          (unifDist n m k).real {φ} * if φ.eval x = true then (1 : ℝ) else 0) =
          (1 - (2 : ℝ)⁻¹ ^ k) ^ m := by
    intro x
    have hite :
        (∑ φ : KFormula n m k,
          (unifDist n m k).real {φ} * if φ.eval x = true then (1 : ℝ) else 0) =
        ∑ φ : KFormula n m k, if φ.eval x = true then (unifDist n m k).real {φ} else 0 := by
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      split_ifs <;> simp
    rw [hite]
    have hfin :
        ((Finset.univ.filter fun φ : KFormula n m k ↦ φ.eval x = true) : Set (KFormula n m k)) =
          {φ : KFormula n m k | φ.eval x = true} := by
      ext φ; simp
    rw [← Finset.sum_filter, sum_measureReal_singleton, hfin, unifDist_def,
      uniformOn_real_eq Set.finite_univ]
    have hinter : (Set.univ : Set (KFormula n m k)) ∩ {φ | φ.eval x = true} =
        {φ | φ.eval x = true} := Set.univ_inter _
    have huniv_card :
        (Set.univ : Set (KFormula n m k)).ncard = (2 ^ k * n.descFactorial k) ^ m := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, card_kFormula]
    have hsat_card : ({φ : KFormula n m k | φ.eval x = true}).ncard =
        ((2 ^ k - 1) * n.descFactorial k) ^ m := by
      rw [← card_kFormula_satisfied n m k x, ← Set.ncard_coe_finset]
      congr 1; ext φ; simp
    have h1le : (1 : ℕ) ≤ 2 ^ k := Nat.one_le_two_pow
    rw [hinter, huniv_card, hsat_card, Nat.cast_pow, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub h1le, ← div_pow]
    congr 1
    have hdesc_ne : (n.descFactorial k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hkn).ne'
    have h2k_ne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    rw [inv_pow]
    push_cast
    field_simp [hdesc_ne, h2k_ne]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, expectedSatCountUnif_def]

end PointMasses

/-! ### Likelihood Ratio and Neyman--Pearson Total Variation Identities -/

section LikelihoodRatioAndTV

/-- Exact likelihood-ratio identity on $\mathcal{F}_{n,m}^k$:
$\frac{\mathbf{P}_{\mathrm{planted}}(\phi)}{\mathbf{P}_{\mathrm{unif}}(\phi)} =
\frac{Z(\phi)}{\mathbb{E}_{\mathrm{unif}}[Z]}$. -/
theorem plantedDist_div_unifDist_eq {n m k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (φ : KFormula n m k) :
    (plantedDist n m k).real {φ} / (unifDist n m k).real {φ} =
      (φ.satCount : ℝ) / expectedSatCountUnif n m k := by
  rw [plantedDist_real_singleton hk hkn φ, unifDist_real_singleton hkn φ, expectedSatCountUnif_def]
  have hdesc_ne : (n.descFactorial k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hkn).ne'
  have h2k_ne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have h2k1_ne : (2 : ℝ) ^ k - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    linarith
  have h2n_ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hrew : (1 : ℝ) - (2 : ℝ)⁻¹ ^ k = ((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ k := by
    rw [inv_pow]
    field_simp [h2k_ne]
  rw [hrew, div_pow, mul_pow, mul_pow]
  field_simp [hdesc_ne, h2k_ne, h2k1_ne, h2n_ne]

/-- Multiplicative form of the likelihood-ratio identity:
$\mathbf{P}_{\mathrm{planted}}(\phi) =
\frac{Z(\phi)}{\mathbb{E}_{\mathrm{unif}}[Z]}\,\mathbf{P}_{\mathrm{unif}}(\phi)$. -/
theorem plantedDist_real_singleton_eq_mul_unifDist {n m k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (φ : KFormula n m k) :
    (plantedDist n m k).real {φ} =
      ((φ.satCount : ℝ) / expectedSatCountUnif n m k) * (unifDist n m k).real {φ} := by
  have hpos := (unifDist_real_singleton_pos (m := m) hkn φ).ne'
  rw [← plantedDist_div_unifDist_eq hk hkn φ, div_mul_cancel₀ _ hpos]

/-- Exact Neyman--Pearson error identity for $\Psi_{\mathrm{LR}}$:
$\mathbf{P}_{\mathrm{unif}}(\Psi_{\mathrm{LR}}(\phi) = 1) +
\mathbf{P}_{\mathrm{planted}}(\Psi_{\mathrm{LR}}(\phi) = 0) =
1 - d_{\mathrm{TV}}(\mathbf{P}_{\mathrm{unif}}, \mathbf{P}_{\mathrm{planted}})$. -/
theorem unifDist_lrTest_add_plantedDist_lrTest {n m k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (unifDist n m k).real {φ | lrTest n m k φ = true} +
      (plantedDist n m k).real {φ | lrTest n m k φ = false} =
    1 - (1 / 2) * MeasureTheory.tvDist (unifDist n m k) (plantedDist n m k) := by
  let _ := isProbabilityMeasure_unifDist (m := m) hkn
  let _ := isProbabilityMeasure_plantedDist (m := m) hk hkn
  have hEpos := expectedSatCountUnif_pos n m hk
  have htv :
      MeasureTheory.tvDist (unifDist n m k) (plantedDist n m k) =
        ∑ φ : KFormula n m k, |(unifDist n m k).real {φ} - (plantedDist n m k).real {φ}| := by
    rw [MeasureTheory.tvDist_eq_tsum_abs_singleton, tsum_fintype]
  have hsum_unif : ∑ φ : KFormula n m k, (unifDist n m k).real {φ} = 1 := by
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  have hsum_planted : ∑ φ : KFormula n m k, (plantedDist n m k).real {φ} = 1 := by
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  have hsum_diff :
      ∑ φ : KFormula n m k, ((unifDist n m k).real {φ} - (plantedDist n m k).real {φ}) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_unif, hsum_planted, sub_self]
  have h_abs_split :
      (1 / 2) * ∑ φ : KFormula n m k,
        |(unifDist n m k).real {φ} - (plantedDist n m k).real {φ}| =
      ∑ φ : KFormula n m k,
        if lrTest n m k φ = false then
          (unifDist n m k).real {φ} - (plantedDist n m k).real {φ}
        else 0 := by
    have h2 :
        ∑ φ : KFormula n m k, |(unifDist n m k).real {φ} - (plantedDist n m k).real {φ}| =
          2 * ∑ φ : KFormula n m k,
            if lrTest n m k φ = false then
              (unifDist n m k).real {φ} - (plantedDist n m k).real {φ}
            else 0 := by
      have hterm :
          ∀ φ : KFormula n m k,
            |(unifDist n m k).real {φ} - (plantedDist n m k).real {φ}| =
              2 * (if lrTest n m k φ = false then
                (unifDist n m k).real {φ} - (plantedDist n m k).real {φ}
              else 0) -
              ((unifDist n m k).real {φ} - (plantedDist n m k).real {φ}) := by
        intro φ
        rw [plantedDist_real_singleton_eq_mul_unifDist hk hkn φ, lrTest_def]
        have hu : 0 ≤ (unifDist n m k).real {φ} := measureReal_nonneg
        by_cases hgt : expectedSatCountUnif n m k < (φ.satCount : ℝ)
        · have hle : (unifDist n m k).real {φ} ≤
              ((φ.satCount : ℝ) / expectedSatCountUnif n m k) * (unifDist n m k).real {φ} := by
            have h1 : (1 : ℝ) ≤ (φ.satCount : ℝ) / expectedSatCountUnif n m k :=
              (one_le_div hEpos).mpr hgt.le
            nlinarith
          simp [hgt, abs_of_nonpos (sub_nonpos.mpr hle)]
        · have hge : ((φ.satCount : ℝ) / expectedSatCountUnif n m k) * (unifDist n m k).real {φ} ≤
              (unifDist n m k).real {φ} := by
            have h1 : (φ.satCount : ℝ) / expectedSatCountUnif n m k ≤ 1 :=
              (div_le_one hEpos).mpr (not_lt.mp hgt)
            nlinarith
          simp only [hgt, decide_false, ↓reduceIte, abs_of_nonneg (sub_nonneg.mpr hge)]
          ring
      rw [Finset.sum_congr rfl fun φ _ ↦ hterm φ, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hsum_diff, sub_zero]
    linarith
  have h_set_unif :
      (unifDist n m k).real {φ | lrTest n m k φ = true} =
        1 - ∑ φ : KFormula n m k,
          if lrTest n m k φ = false then (unifDist n m k).real {φ} else 0 := by
    have hcompl :
        {φ : KFormula n m k | lrTest n m k φ = true} =
          {φ : KFormula n m k | lrTest n m k φ = false}ᶜ := by
      ext φ; simp
    rw [hcompl, measureReal_compl_eq_one_sub]
    have hsub := measureReal_setOf_eq_sum (unifDist n m k) (fun φ ↦ !lrTest n m k φ)
    simp only [Bool.not_eq_true'] at hsub
    rw [hsub]
  have h_set_planted :
      (plantedDist n m k).real {φ | lrTest n m k φ = false} =
        ∑ φ : KFormula n m k,
          if lrTest n m k φ = false then (plantedDist n m k).real {φ} else 0 := by
    have hsub := measureReal_setOf_eq_sum (plantedDist n m k) (fun φ ↦ !lrTest n m k φ)
    simp only [Bool.not_eq_true'] at hsub
    exact hsub
  rw [htv, h_abs_split, h_set_unif, h_set_planted]
  have hcombine :
      (∑ φ : KFormula n m k,
        if lrTest n m k φ = false then
          (unifDist n m k).real {φ} - (plantedDist n m k).real {φ}
        else 0) =
      (∑ φ : KFormula n m k,
        if lrTest n m k φ = false then (unifDist n m k).real {φ} else 0) -
      (∑ φ : KFormula n m k,
        if lrTest n m k φ = false then (plantedDist n m k).real {φ} else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    split_ifs <;> ring
  linarith

/-- Positive-part integral representation of total variation distance:
$d_{\mathrm{TV}}(\mathbf{P}_{\mathrm{unif}}, \mathbf{P}_{\mathrm{planted}}) =
\mathbb{E}_{\mathrm{unif}}\left[\left(1 - \frac{Z(\phi)}{\mathbb{E}_{\mathrm{unif}}[Z]}
\right)_+\right]$. -/
theorem half_tvDist_unifDist_plantedDist_eq_integral_pos {n m k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (1 / 2) * MeasureTheory.tvDist (unifDist n m k) (plantedDist n m k) =
      ∫ φ, max (1 - (φ.satCount : ℝ) / expectedSatCountUnif n m k) 0 ∂(unifDist n m k) := by
  let _ := isProbabilityMeasure_unifDist (m := m) hkn
  let _ := isProbabilityMeasure_plantedDist (m := m) hk hkn
  have hEpos := expectedSatCountUnif_pos n m hk
  have h1 := unifDist_lrTest_add_plantedDist_lrTest (n := n) (m := m) (k := k) hk hkn
  have h_set_unif :
      (unifDist n m k).real {φ | lrTest n m k φ = true} =
        1 - ∑ φ : KFormula n m k,
          if lrTest n m k φ = false then (unifDist n m k).real {φ} else 0 := by
    have hcompl :
        {φ : KFormula n m k | lrTest n m k φ = true} =
          {φ : KFormula n m k | lrTest n m k φ = false}ᶜ := by
      ext φ; simp
    rw [hcompl, measureReal_compl_eq_one_sub]
    have hsub := measureReal_setOf_eq_sum (unifDist n m k) (fun φ ↦ !lrTest n m k φ)
    simp only [Bool.not_eq_true'] at hsub
    rw [hsub]
  have h_set_planted :
      (plantedDist n m k).real {φ | lrTest n m k φ = false} =
        ∑ φ : KFormula n m k,
          if lrTest n m k φ = false then (plantedDist n m k).real {φ} else 0 := by
    have hsub := measureReal_setOf_eq_sum (plantedDist n m k) (fun φ ↦ !lrTest n m k φ)
    simp only [Bool.not_eq_true'] at hsub
    exact hsub
  rw [integral_fintype]
  swap
  · exact Integrable.of_finite
  simp_rw [smul_eq_mul]
  have hsum_eq :
      ∑ φ : KFormula n m k,
        (unifDist n m k).real {φ} *
          max (1 - (φ.satCount : ℝ) / expectedSatCountUnif n m k) 0 =
      ∑ φ : KFormula n m k,
        if lrTest n m k φ = false then
          (unifDist n m k).real {φ} - (plantedDist n m k).real {φ}
        else 0 := by
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [plantedDist_real_singleton_eq_mul_unifDist hk hkn φ, lrTest_def]
    by_cases hgt : expectedSatCountUnif n m k < (φ.satCount : ℝ)
    · have hle : 1 - (φ.satCount : ℝ) / expectedSatCountUnif n m k ≤ 0 := by
        have : (1 : ℝ) ≤ (φ.satCount : ℝ) / expectedSatCountUnif n m k :=
          (one_le_div hEpos).mpr hgt.le
        linarith
      simp [hgt, max_eq_right hle]
    · have hge : 0 ≤ 1 - (φ.satCount : ℝ) / expectedSatCountUnif n m k := by
        have : (φ.satCount : ℝ) / expectedSatCountUnif n m k ≤ 1 :=
          (div_le_one hEpos).mpr (not_lt.mp hgt)
        linarith
      simp only [hgt, decide_false, ↓reduceIte, max_eq_left hge]
      ring
  have hcombine :
      (∑ φ : KFormula n m k,
        if lrTest n m k φ = false then
          (unifDist n m k).real {φ} - (plantedDist n m k).real {φ}
        else 0) =
      (∑ φ : KFormula n m k,
        if lrTest n m k φ = false then (unifDist n m k).real {φ} else 0) -
      (∑ φ : KFormula n m k,
        if lrTest n m k φ = false then (plantedDist n m k).real {φ} else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    split_ifs <;> ring
  linarith

/-- Lower bound on total variation distance from a left-tail deviation event for $Z(\phi)$:
for any $\eta \in \mathbb{R}$,
$(1 - \eta)\,\mathbf{P}_{\mathrm{unif}}(Z(\phi) < \eta\,\mathbb{E}_{\mathrm{unif}}[Z]) \le
d_{\mathrm{TV}}(\mathbf{P}_{\mathrm{unif}}, \mathbf{P}_{\mathrm{planted}})$. -/
theorem half_tvDist_unifDist_plantedDist_ge_of_tail {n m k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (η : ℝ) :
    (1 - η) * (unifDist n m k).real
      {φ : KFormula n m k | (φ.satCount : ℝ) < η * expectedSatCountUnif n m k} ≤
      (1 / 2) * MeasureTheory.tvDist (unifDist n m k) (plantedDist n m k) := by
  let _ := isProbabilityMeasure_unifDist (m := m) hkn
  have hEpos := expectedSatCountUnif_pos n m hk
  rw [half_tvDist_unifDist_plantedDist_eq_integral_pos hk hkn]
  let S : Set (KFormula n m k) :=
    {φ | (φ.satCount : ℝ) < η * expectedSatCountUnif n m k}
  have h_ind :
      ∀ φ : KFormula n m k,
        S.indicator (fun _ ↦ 1 - η) φ ≤
          max (1 - (φ.satCount : ℝ) / expectedSatCountUnif n m k) 0 := by
    intro φ
    by_cases hφ : φ ∈ S
    · rw [Set.indicator_of_mem hφ]
      have hdiv : (φ.satCount : ℝ) / expectedSatCountUnif n m k ≤ η :=
        (div_le_iff₀ hEpos).mpr hφ.le
      exact le_trans (by linarith) (le_max_left _ _)
    · rw [Set.indicator_of_notMem hφ]
      exact le_max_right _ _
  calc
    (1 - η) * (unifDist n m k).real S
        = ∫ φ, S.indicator (fun _ ↦ 1 - η) φ ∂(unifDist n m k) := by
          rw [integral_indicator_const _ (Set.toFinite S).measurableSet, smul_eq_mul, mul_comm]
    _ ≤ ∫ φ, max (1 - (φ.satCount : ℝ) / expectedSatCountUnif n m k) 0 ∂(unifDist n m k) :=
          integral_mono Integrable.of_finite Integrable.of_finite h_ind

/-- Upper bound on the minimax risk of $\Psi_{\mathrm{LR}}$ in terms of total variation distance:
$\mathrm{testRisk}(\Psi_{\mathrm{LR}}) \le
1 - d_{\mathrm{TV}}(\mathbf{P}_{\mathrm{unif}}, \mathbf{P}_{\mathrm{planted}})$. -/
theorem testRisk_lrTest_le_one_sub_half_tvDist {n m k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    testRisk n m k (lrTest n m k) ≤
      1 - (1 / 2) * MeasureTheory.tvDist (unifDist n m k) (plantedDist n m k) := by
  rw [testRisk_def, ← unifDist_lrTest_add_plantedDist_lrTest hk hkn]
  have h1 : 0 ≤ (unifDist n m k).real {φ | lrTest n m k φ = true} := measureReal_nonneg
  have h2 : 0 ≤ (plantedDist n m k).real {φ | lrTest n m k φ = false} := measureReal_nonneg
  exact max_le (by linarith) (by linarith)

end LikelihoodRatioAndTV

/-! ### Monotonicity of Total Variation in Sample Size and Alternative Planting -/

section MonotonicityAndSatDist

/-- Prefix projection from `m` clauses to `m₀` clauses when `m₀ ≤ m`. -/
private def prefixFormula {n m m₀ k : ℕ} (hm : m₀ ≤ m) (φ : KFormula n m k) : KFormula n m₀ k :=
  fun i ↦ φ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩

/-- Pushing forward `unifDist n m k` by `prefixFormula hm` recovers `unifDist n m₀ k`. -/
private theorem map_prefixFormula_unifDist {n m m₀ k : ℕ} (hkn : k ≤ n) (hm : m₀ ≤ m) :
    (unifDist n m k).map (prefixFormula hm) = unifDist n m₀ k := by
  classical
  let _ : Nonempty (KFormula n m k) := nonempty_kFormula hkn
  let _ : Nonempty (KFormula n m₀ k) := nonempty_kFormula hkn
  ext s hs
  rw [Measure.map_apply (measurable_of_finite _) hs, unifDist_def, unifDist_def,
    uniformOn_univ, uniformOn_univ, Measure.count_apply_finite _ (Set.toFinite _),
    Measure.count_apply_finite _ (Set.toFinite _)]
  have hfib :
      ∀ ψ : KFormula n m₀ k,
        (Finset.univ.filter fun φ : KFormula n m k ↦ prefixFormula hm φ = ψ).card =
          (2 ^ k * n.descFactorial k) ^ (m - m₀) := by
    intro ψ
    let e : {φ : KFormula n m k // prefixFormula hm φ = ψ} ≃
        (Fin (m - m₀) → OrderedKClause n k) :=
      { toFun := fun φ ↦ fun j ↦ φ.1 ⟨m₀ + j.val, by omega⟩
        invFun := fun tail ↦
          ⟨fun i ↦ if hi : i.val < m₀ then ψ ⟨i.val, hi⟩ else tail ⟨i.val - m₀, by omega⟩, by
            funext i
            have hi : i.val < m₀ := i.isLt
            simp [prefixFormula, hi]⟩
        left_inv := fun φ ↦ by
          apply Subtype.ext
          funext i
          by_cases hi : i.val < m₀
          · simp only [hi, ↓reduceDIte]
            exact (congrFun φ.2 ⟨i.val, hi⟩).symm
          · simp only [hi, ↓reduceDIte]
            have hidx : (⟨m₀ + (i.val - m₀), by omega⟩ : Fin m) = i :=
              Fin.ext (by dsimp; omega)
            rw [hidx]
        right_inv := fun tail ↦ by
          funext j
          have hnot : ¬ (m₀ + j.val < m₀) := by omega
          simp only [hnot, ↓reduceDIte]
          have hidx : (⟨m₀ + j.val - m₀, by omega⟩ : Fin (m - m₀)) = j :=
            Fin.ext (by dsimp; omega)
          rw [hidx] }
    have hsub :
        (Finset.univ.filter fun φ : KFormula n m k ↦ prefixFormula hm φ = ψ).card =
          Fintype.card {φ : KFormula n m k // prefixFormula hm φ = ψ} := by
      rw [Fintype.card_subtype]
    rw [hsub, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, card_orderedKClause]
  have hpre :
      (Set.toFinite (prefixFormula hm ⁻¹' s)).toFinset.card =
        (Set.toFinite s).toFinset.card * (2 ^ k * n.descFactorial k) ^ (m - m₀) := by
    have hbi :
        (Set.toFinite (prefixFormula hm ⁻¹' s)).toFinset =
          (Set.toFinite s).toFinset.biUnion
            (fun ψ ↦ Finset.univ.filter fun φ ↦ prefixFormula hm φ = ψ) := by
      ext φ
      simp
    rw [hbi, Finset.card_biUnion]
    · simp [hfib]
    · intro ψ₁ _ ψ₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro φ h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  rw [hpre, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, card_kFormula, card_kFormula]
  have hpow_split :
      (2 ^ k * n.descFactorial k) ^ m =
        (2 ^ k * n.descFactorial k) ^ m₀ * (2 ^ k * n.descFactorial k) ^ (m - m₀) := by
    rw [← pow_add]
    congr 1
    omega
  have hne0 : (((2 ^ k * n.descFactorial k) ^ (m - m₀) : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr
      (Nat.pow_pos (Nat.mul_pos (Nat.two_pow_pos k) (Nat.descFactorial_pos.mpr hkn))).ne'
  rw [hpow_split, Nat.cast_mul, Nat.cast_mul]
  exact ENNReal.mul_div_mul_right _ _ hne0 (ENNReal.natCast_ne_top _)

/-- Pushing forward `plantedGiven n m k x` by `prefixFormula hm` recovers
`plantedGiven n m₀ k x`. -/
private theorem map_prefixFormula_plantedGiven {n m m₀ k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hm : m₀ ≤ m) (x : Fin n → Bool) :
    (plantedGiven n m k x).map (prefixFormula hm) = plantedGiven n m₀ k x := by
  classical
  ext s hs
  simp only [Measure.map_apply (measurable_of_finite _) hs, plantedGiven_def, uniformOn,
    cond_apply (Set.toFinite _).measurableSet,
    Measure.count_apply_finite _ ((Set.toFinite _).inter_of_left _),
    Measure.count_apply_finite _ (Set.toFinite _)]
  have h2k : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hfib :
      ∀ ψ : KFormula n m₀ k, ψ.eval x = true →
        (Finset.univ.filter fun φ : KFormula n m k ↦
          φ.eval x = true ∧ prefixFormula hm φ = ψ).card =
          ((2 ^ k - 1) * n.descFactorial k) ^ (m - m₀) := by
    intro ψ hψ
    let SatC := {c : OrderedKClause n k // c.eval x = true}
    let e : {φ : KFormula n m k // φ.eval x = true ∧ prefixFormula hm φ = ψ} ≃
        (Fin (m - m₀) → SatC) :=
      { toFun := fun φ ↦ fun j ↦
          ⟨φ.1 ⟨m₀ + j.val, by omega⟩, (KFormula.eval_eq_true_iff _ _).mp φ.2.1 _⟩
        invFun := fun tail ↦
          ⟨fun i ↦ if hi : i.val < m₀ then ψ ⟨i.val, hi⟩ else (tail ⟨i.val - m₀, by omega⟩).1,
            ⟨(KFormula.eval_eq_true_iff _ _).mpr fun i ↦ by
              by_cases hi : i.val < m₀
              · simp only [hi, ↓reduceDIte]
                exact (KFormula.eval_eq_true_iff _ _).mp hψ ⟨i.val, hi⟩
              · simp only [hi, ↓reduceDIte]
                exact (tail ⟨i.val - m₀, by omega⟩).2,
              by
                funext i
                have hi : i.val < m₀ := i.isLt
                simp [prefixFormula, hi]⟩⟩
        left_inv := fun φ ↦ by
          apply Subtype.ext
          funext i
          by_cases hi : i.val < m₀
          · simp only [hi, ↓reduceDIte]
            exact (congrFun φ.2.2 ⟨i.val, hi⟩).symm
          · simp only [hi, ↓reduceDIte]
            have hidx : (⟨m₀ + (i.val - m₀), by omega⟩ : Fin m) = i :=
              Fin.ext (by dsimp; omega)
            rw [hidx]
        right_inv := fun tail ↦ by
          funext j
          apply Subtype.ext
          have hnot : ¬ (m₀ + j.val < m₀) := by omega
          simp only [hnot, ↓reduceDIte]
          have hidx : (⟨m₀ + j.val - m₀, by omega⟩ : Fin (m - m₀)) = j :=
            Fin.ext (by dsimp; omega)
          rw [hidx] }
    have hsub :
        (Finset.univ.filter fun φ : KFormula n m k ↦
          φ.eval x = true ∧ prefixFormula hm φ = ψ).card =
          Fintype.card {φ : KFormula n m k // φ.eval x = true ∧ prefixFormula hm φ = ψ} := by
      rw [Fintype.card_subtype]
    have hSatC : Fintype.card SatC = (2 ^ k - 1) * n.descFactorial k := by
      rw [Fintype.card_subtype, card_orderedKClause_satisfied]
    rw [hsub, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, hSatC]
  have hpre :
      (Set.toFinite ({φ : KFormula n m k | φ.eval x = true} ∩
          (prefixFormula hm ⁻¹' s))).toFinset.card =
        (Set.toFinite ({ψ : KFormula n m₀ k | ψ.eval x = true} ∩ s)).toFinset.card *
          ((2 ^ k - 1) * n.descFactorial k) ^ (m - m₀) := by
    have hbi :
        (Set.toFinite ({φ : KFormula n m k | φ.eval x = true} ∩
            (prefixFormula hm ⁻¹' s))).toFinset =
          (Set.toFinite ({ψ : KFormula n m₀ k | ψ.eval x = true} ∩ s)).toFinset.biUnion
            (fun ψ ↦ Finset.univ.filter fun φ ↦ φ.eval x = true ∧ prefixFormula hm φ = ψ) := by
      ext φ
      simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
        Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hφ, hsφ⟩ ↦ ⟨prefixFormula hm φ, ⟨?_, hsφ⟩, hφ, rfl⟩,
        fun ⟨ψ, ⟨_, hsψ⟩, hφ, hproj⟩ ↦ ⟨hφ, hproj ▸ hsψ⟩⟩
      rw [KFormula.eval_eq_true_iff] at hφ ⊢
      intro i
      exact hφ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩
    rw [hbi, Finset.card_biUnion]
    · have hsum :
          ∀ ψ ∈ (Set.toFinite ({ψ : KFormula n m₀ k | ψ.eval x = true} ∩ s)).toFinset,
            (Finset.univ.filter fun φ : KFormula n m k ↦
              φ.eval x = true ∧ prefixFormula hm φ = ψ).card =
              ((2 ^ k - 1) * n.descFactorial k) ^ (m - m₀) := by
        intro ψ hψ
        rw [Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_ofPred_eq] at hψ
        exact hfib ψ hψ.1
      rw [Finset.sum_congr rfl hsum, Finset.sum_const, smul_eq_mul]
    · intro ψ₁ _ ψ₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro φ h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  have htot_m : (Set.toFinite {φ : KFormula n m k | φ.eval x = true}).toFinset.card =
      ((2 ^ k - 1) * n.descFactorial k) ^ m := by
    rw [← card_kFormula_satisfied n m k x]
    congr 1; ext φ; simp
  have htot_m₀ : (Set.toFinite {ψ : KFormula n m₀ k | ψ.eval x = true}).toFinset.card =
      ((2 ^ k - 1) * n.descFactorial k) ^ m₀ := by
    rw [← card_kFormula_satisfied n m₀ k x]
    congr 1; ext ψ; simp
  rw [hpre, htot_m, htot_m₀]
  have hpow_split :
      ((2 ^ k - 1) * n.descFactorial k) ^ m =
        ((2 ^ k - 1) * n.descFactorial k) ^ m₀ *
          ((2 ^ k - 1) * n.descFactorial k) ^ (m - m₀) := by
    rw [← pow_add]; congr 1; omega
  have hne0 : ((((2 ^ k - 1) * n.descFactorial k) ^ (m - m₀) : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr
      (Nat.pow_pos (Nat.mul_pos (by omega) (Nat.descFactorial_pos.mpr hkn))).ne'
  rw [hpow_split, Nat.cast_mul, Nat.cast_mul, ← ENNReal.div_eq_inv_mul, ← ENNReal.div_eq_inv_mul]
  exact ENNReal.mul_div_mul_right _ _ hne0 (ENNReal.natCast_ne_top _)

/-- Pushing forward `plantedDist n m k` by `prefixFormula hm` recovers `plantedDist n m₀ k`. -/
private theorem map_prefixFormula_plantedDist {n m m₀ k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hm : m₀ ≤ m) :
    (plantedDist n m k).map (prefixFormula hm) = plantedDist n m₀ k := by
  ext s hs
  rw [Measure.map_apply (measurable_of_finite _) hs, plantedDist_def, plantedDist_def,
    FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply,
    finset_sum_measure_apply, finset_sum_measure_apply]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Measure.map_apply (measurable_of_finite _) hs,
    map_prefixFormula_plantedGiven hk hkn hm x]

/-- Data-processing inequality for total variation distance on finite spaces:
$\mathrm{tvDist}(f_* \mu, f_* \nu) \le \mathrm{tvDist}(\mu, \nu)$. -/
private theorem tvDist_map_le {α β : Type*} [Finite α] [Finite β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (f : α → β) :
    MeasureTheory.tvDist (μ.map f) (ν.map f) ≤ MeasureTheory.tvDist μ ν := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  have hm : Measurable f := measurable_of_finite f
  rw [MeasureTheory.tvDist_eq_tsum_abs_singleton, MeasureTheory.tvDist_eq_tsum_abs_singleton,
    tsum_fintype, tsum_fintype]
  have hterm :
      ∀ y : β,
        |(μ.map f).real {y} - (ν.map f).real {y}| ≤
          ∑ x ∈ Finset.univ.filter (fun x : α ↦ f x = y), |μ.real {x} - ν.real {x}| := by
    intro y
    rw [Measure.real_def, Measure.real_def, Measure.map_apply hm (MeasurableSet.singleton y),
      Measure.map_apply hm (MeasurableSet.singleton y)]
    have hpre :
        (f ⁻¹' {y}) = ((Finset.univ.filter fun x : α ↦ f x = y) : Set α) := by
      ext x; simp
    rw [hpre, ← Measure.real_def, ← Measure.real_def, ← sum_measureReal_singleton,
      ← sum_measureReal_singleton, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  calc
    ∑ y : β, |(μ.map f).real {y} - (ν.map f).real {y}|
        ≤ ∑ y : β, ∑ x ∈ Finset.univ.filter (fun x : α ↦ f x = y),
            |μ.real {x} - ν.real {x}| := Finset.sum_le_sum fun y _ ↦ hterm y
    _ = ∑ x : α, |μ.real {x} - ν.real {x}| :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

/-- Total variation distance between $\mathbf{P}_{\mathrm{unif}}$ and
$\mathbf{P}_{\mathrm{planted}}$ is monotone in the number of clauses $m$. -/
theorem tvDist_unifDist_plantedDist_mono_clauses {n m₀ m k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hm : m₀ ≤ m) :
    MeasureTheory.tvDist (unifDist n m₀ k) (plantedDist n m₀ k) ≤
      MeasureTheory.tvDist (unifDist n m k) (plantedDist n m k) := by
  let _ := isProbabilityMeasure_unifDist (m := m) hkn
  let _ := isProbabilityMeasure_plantedDist (m := m) hk hkn
  rw [← map_prefixFormula_unifDist hkn hm, ← map_prefixFormula_plantedDist hk hkn hm]
  exact tvDist_map_le (unifDist n m k) (plantedDist n m k) (prefixFormula hm)

/-- Under $\mathbf{P}_{\mathrm{planted}}$, every formula is satisfiable, so the satisfiability
test $\Psi_{\mathrm{SAT}}$ has zero type-II error. -/
theorem plantedDist_satTest_eq_zero {n m k : ℕ} :
    (plantedDist n m k).real {φ | satTest n m k φ = false} = 0 := by
  have hgiven :
      ∀ x : Fin n → Bool,
        plantedGiven n m k x {φ : KFormula n m k | satTest n m k φ = false} = 0 := by
    intro x
    rw [plantedGiven_def, uniformOn_eq_zero_iff (Set.toFinite _)]
    ext φ
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_and, satTest_def, decide_eq_false_iff_not]
    intro hφ hnot
    exact hnot ⟨x, hφ⟩
  rw [plantedDist_def, Measure.real_def]
  simp [hgiven]

/-- The minimax risk of $\Psi_{\mathrm{SAT}}$ equals $\mathbf{P}_{\mathrm{unif}}(\phi \in
\mathsf{SAT})$. -/
theorem testRisk_satTest_eq {n m k : ℕ} :
    testRisk n m k (satTest n m k) =
      (unifDist n m k).real {φ : KFormula n m k | φ.IsSat} := by
  rw [testRisk_def, plantedDist_satTest_eq_zero]
  have hset : {φ : KFormula n m k | satTest n m k φ = true} = {φ | φ.IsSat} := by
    ext φ
    simp [satTest_def]
  rw [hset]
  exact max_eq_left measureReal_nonneg

/-- For $\mathbf{P}_{\mathrm{SAT}} = \mathbf{P}_{\mathrm{unif}}(\cdot \mid \phi \in
\mathsf{SAT})$, the total variation distance to $\mathbf{P}_{\mathrm{unif}}$ equals
$\mathbf{P}_{\mathrm{unif}}(\phi \notin \mathsf{SAT})$ (Section 4). -/
theorem half_tvDist_unifDist_uniformSatDist {n m k : ℕ} (hkn : k ≤ n)
    (hsat : {φ : KFormula n m k | φ.IsSat}.Nonempty) :
    (1 / 2) * MeasureTheory.tvDist (unifDist n m k) (uniformSatDist n m k) =
      (unifDist n m k).real {φ : KFormula n m k | ¬ φ.IsSat} := by
  classical
  let _ := isProbabilityMeasure_unifDist (m := m) hkn
  let _ : IsProbabilityMeasure (uniformSatDist n m k) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) hsat
  have hcompl :
      {φ : KFormula n m k | ¬ φ.IsSat} = {φ : KFormula n m k | φ.IsSat}ᶜ := rfl
  have hpos_sat : 0 < ({φ : KFormula n m k | φ.IsSat}).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr hsat
  have hsat_le_univ :
      ({φ : KFormula n m k | φ.IsSat}).ncard ≤ (Set.univ : Set (KFormula n m k)).ncard :=
    Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
  have htv :
      MeasureTheory.tvDist (unifDist n m k) (uniformSatDist n m k) =
        ∑ φ : KFormula n m k,
          |(unifDist n m k).real {φ} - (uniformSatDist n m k).real {φ}| := by
    rw [MeasureTheory.tvDist_eq_tsum_abs_singleton, tsum_fintype]
  have hsum_sat : ∑ φ : KFormula n m k, (uniformSatDist n m k).real {φ} = 1 := by
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  rw [htv]
  have hsplit :
      ∑ φ : KFormula n m k,
        |(unifDist n m k).real {φ} - (uniformSatDist n m k).real {φ}| =
      2 * (unifDist n m k).real {φ | ¬ φ.IsSat} := by
    have hterm :
        ∀ φ : KFormula n m k,
          |(unifDist n m k).real {φ} - (uniformSatDist n m k).real {φ}| =
            if φ.IsSat then
              ((uniformSatDist n m k).real {φ} - (unifDist n m k).real {φ})
            else
              (unifDist n m k).real {φ} := by
      intro φ
      rw [unifDist_def, uniformSatDist_def, Measure.real_def, Measure.real_def,
        uniformOn_univ, Measure.count_singleton' (measurableSet_singleton φ), ← Measure.real_def,
        uniformOn_real_eq (Set.toFinite _)]
      by_cases hφ : φ.IsSat
      · have hinter : {ψ : KFormula n m k | ψ.IsSat} ∩ {φ} = {φ} := by
          ext ψ
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
            and_iff_right_iff_imp]
          rintro rfl
          exact hφ
        rw [hinter, Set.ncard_singleton]
        split_ifs
        simp only [Nat.cast_one, one_div, ENNReal.toReal_inv, ENNReal.toReal_natCast]
        have hle :
            ((Fintype.card (KFormula n m k) : ℝ))⁻¹ ≤
              ((({ψ : KFormula n m k | ψ.IsSat}).ncard : ℝ))⁻¹ := by
          refine inv_anti₀ (Nat.cast_pos.mpr hpos_sat) ?_
          rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
          exact Nat.cast_le.mpr hsat_le_univ
        exact (abs_of_nonpos (sub_nonpos.mpr hle)).trans (neg_sub _ _)
      · have hinter : {ψ : KFormula n m k | ψ.IsSat} ∩ {φ} = ∅ := by
          ext ψ
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false, not_and]
          rintro hψ rfl
          exact hφ hψ
        rw [hinter, Set.ncard_empty]
        split_ifs
        simp only [Nat.cast_zero, zero_div, sub_zero]
        exact abs_of_nonneg ENNReal.toReal_nonneg
    rw [Finset.sum_congr rfl fun φ _ ↦ hterm φ]
    have h_unsat_sum :
        (∑ φ : KFormula n m k, if φ.IsSat then (0 : ℝ) else (unifDist n m k).real {φ}) =
          (unifDist n m k).real {φ | ¬ φ.IsSat} := by
      have hfin :
          ((Finset.univ.filter fun φ : KFormula n m k ↦ ¬ φ.IsSat) : Set (KFormula n m k)) =
            {φ : KFormula n m k | ¬ φ.IsSat} := by
        ext φ; simp
      have hite :
          (∑ φ : KFormula n m k, if φ.IsSat then (0 : ℝ) else (unifDist n m k).real {φ}) =
            ∑ φ : KFormula n m k, if ¬ φ.IsSat then (unifDist n m k).real {φ} else (0 : ℝ) := by
        refine Finset.sum_congr rfl fun φ _ ↦ ?_
        split_ifs <;> simp
      rw [hite, ← Finset.sum_filter, sum_measureReal_singleton, hfin]
    have h_sat_sum :
        (∑ φ : KFormula n m k,
          if φ.IsSat then (uniformSatDist n m k).real {φ} else (0 : ℝ)) = 1 := by
      have hzero :
          ∀ φ : KFormula n m k, ¬ φ.IsSat → (uniformSatDist n m k).real {φ} = 0 := by
        intro φ hφ
        have hmeas : uniformSatDist n m k {φ} = 0 := by
          rw [uniformSatDist_def, uniformOn_eq_zero_iff (Set.toFinite _)]
          ext ψ
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false, not_and]
          rintro hψ rfl
          exact hφ hψ
        rw [Measure.real_def, hmeas, ENNReal.toReal_zero]
      calc
        (∑ φ : KFormula n m k, if φ.IsSat then (uniformSatDist n m k).real {φ} else (0 : ℝ))
            = ∑ φ : KFormula n m k, (uniformSatDist n m k).real {φ} := by
              refine Finset.sum_congr rfl fun φ _ ↦ ?_
              split_ifs with hφ
              · rfl
              · exact (hzero φ hφ).symm
        _ = 1 := hsum_sat
    have h_sat_unif_sum :
        (∑ φ : KFormula n m k, if φ.IsSat then (unifDist n m k).real {φ} else (0 : ℝ)) =
          1 - (unifDist n m k).real {φ | ¬ φ.IsSat} := by
      rw [hcompl, measureReal_compl_eq_one_sub, sub_sub_cancel]
      have hfin :
          ((Finset.univ.filter fun φ : KFormula n m k ↦ φ.IsSat) : Set (KFormula n m k)) =
            {φ : KFormula n m k | φ.IsSat} := by
        ext φ; simp
      rw [← Finset.sum_filter, sum_measureReal_singleton, hfin]
    have hsplit_ite :
        (∑ φ : KFormula n m k,
          if φ.IsSat then
            ((uniformSatDist n m k).real {φ} - (unifDist n m k).real {φ})
          else
            (unifDist n m k).real {φ}) =
        (∑ φ : KFormula n m k, if φ.IsSat then (uniformSatDist n m k).real {φ} else (0 : ℝ)) -
        (∑ φ : KFormula n m k, if φ.IsSat then (unifDist n m k).real {φ} else (0 : ℝ)) +
        (∑ φ : KFormula n m k, if φ.IsSat then (0 : ℝ) else (unifDist n m k).real {φ}) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      split_ifs <;> ring
    rw [hsplit_ite, h_sat_sum, h_sat_unif_sum, h_unsat_sum]
    ring
  linarith

/-- Among all probability distributions $P_1$ supported on $\mathsf{SAT}$, the uniform
distribution $\mathbf{P}_{\mathrm{SAT}}$ minimizes the total variation distance to
$\mathbf{P}_{\mathrm{unif}}$ (Section 4). -/
theorem uniformSatDist_minimizes_tvDist_among_sat_supported {n m k : ℕ} (hkn : k ≤ n)
    (hsat : {φ : KFormula n m k | φ.IsSat}.Nonempty)
    (P₁ : Measure (KFormula n m k)) [IsProbabilityMeasure P₁]
    (hsupp : P₁ {φ : KFormula n m k | ¬ φ.IsSat} = 0) :
    (1 / 2) * MeasureTheory.tvDist (unifDist n m k) (uniformSatDist n m k) ≤
      (1 / 2) * MeasureTheory.tvDist (unifDist n m k) P₁ := by
  let _ := isProbabilityMeasure_unifDist (m := m) hkn
  rw [half_tvDist_unifDist_uniformSatDist hkn hsat]
  have hP1 : P₁.real {φ : KFormula n m k | ¬ φ.IsSat} = 0 := by
    rw [Measure.real_def, hsupp, ENNReal.toReal_zero]
  have habs :=
    abs_measureReal_sub_le_half_tvDist (μ := unifDist n m k) (ν := P₁)
      (Set.toFinite {φ : KFormula n m k | ¬ φ.IsSat}).measurableSet
  rw [hP1, sub_zero, abs_of_nonneg measureReal_nonneg] at habs
  exact habs

end MonotonicityAndSatDist

end Papers.arxiv_1401_2205
