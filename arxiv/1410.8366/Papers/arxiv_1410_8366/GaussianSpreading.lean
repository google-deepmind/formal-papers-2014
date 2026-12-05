module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Ali Sedaghat, Ralf Müller, Farokh
   Marvasti, "On Optimum Asymptotic Multiuser Efficiency of Randomly Spread CDMA",
   arXiv:1410.8366 (v1), https://arxiv.org/abs/1410.8366. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1410_8366.BinarySpreading
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Gaussian Random Spreading (Section II-B, Theorem 3)

This module formalizes Section II-B of Sedaghat, Müller, and Marvasti (`arXiv:1410.8366v1`):
under i.i.d. `𝒩(0, 1 / N)` spreading, for any error vector `x ∈ {-1, 0, 1}^K` of weight `j ≥ 1`,
each chip output `u_ℓ(x)` has law `𝒩(0, j / N)` (Eq. (49)), `(N / j) xᵀ R x` has law
`χ²_N` (`TauCeti.Probability.chiSquaredMeasure N`, Eq. (50)), the lower and upper tails of
`χ²_N` satisfy Cramér–Chernoff bounds `(c e^(1 - c))^(N / 2)` (supporting Eq. (53)), and the
optimum asymptotic multiuser efficiency converges to `1` almost surely whenever
`K / (N log_3 K)` is kept bounded away from `1 / 2` (Theorem 3).

## Main declarations

* `map_sum_pi_gaussianReal`: `j`-fold sum of i.i.d. `𝒩(0, v)` variables has law `𝒩(0, j v)`.
* `hasLaw_mulVec_gaussianSpreading`: Eq. (49), `(H ω).mulVec x` has i.i.d. `𝒩(0, j / N)`
  coordinates.
* `hasLaw_scaled_errorEnergy_chiSquared`: Eq. (50), `(N / j) * errorEnergy (H ω) x` has law
  `chiSquaredMeasure N`.
* `chiSquared_lower_tail_le`, `chiSquared_upper_tail_le`: Cramér–Chernoff tail bounds for
  `chiSquaredMeasure N` via `mgf_id_chiSquaredMeasure`.
* `theorem_3`: Theorem 3, almost-sure convergence `η(H_K) → 1` under i.i.d. Gaussian spreading
  when `ζ < 1 / 2`.
-/

@[expose] public section

namespace Papers.arxiv_1410_8366

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

/-! ### Gaussian row-sum law and `χ²_N` quadratic-form law Eqs. (49)–(50) -/

/-- Sum of `j` i.i.d. `𝒩(0, v)` coordinates has law `𝒩(0, j * v)`. -/
theorem map_sum_pi_gaussianReal (j : ℕ) (v : ℝ≥0) :
    (Measure.pi fun _ : Fin j ↦ gaussianReal 0 v).map (fun row : Fin j → ℝ ↦ ∑ r : Fin j, row r) =
      gaussianReal 0 ((j : ℝ≥0) * v) := by
  let Pj : Measure (Fin j → ℝ) := Measure.pi fun _ : Fin j ↦ gaussianReal 0 v
  have hind : iIndepFun (fun (r : Fin j) (row : Fin j → ℝ) ↦ row r) Pj :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hcoord : ∀ r : Fin j, HasLaw (fun row : Fin j → ℝ ↦ row r) (gaussianReal 0 v) Pj := by
    intro r
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin j ↦ gaussianReal 0 v) r
    exact ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩
  have hfinset :
      ∀ s : Finset (Fin j),
        HasLaw (∑ r ∈ s, fun row : Fin j → ℝ ↦ row r)
          (gaussianReal 0 ((s.card : ℝ≥0) * v)) Pj := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul,
        gaussianReal_zero_var]
      refine ⟨aemeasurable_const, Measure.map_const _ (0 : ℝ) |>.trans ?_⟩
      simp
    | @insert r s hr ih =>
      have hind_pair :
          IndepFun (fun row : Fin j → ℝ ↦ row r) (∑ i ∈ s, fun row : Fin j → ℝ ↦ row i) Pj :=
        (hind.indepFun_finsetSum_of_notMem₀ (fun i ↦ (hcoord i).aemeasurable) hr).symm
      have hmap_add := gaussianReal_add_gaussianReal_of_indepFun hind_pair (hcoord r) ih
      rw [Finset.sum_insert hr, Finset.card_insert_of_notMem hr]
      refine ⟨(hcoord r).aemeasurable.add ih.aemeasurable, ?_⟩
      rw [hmap_add, zero_add]
      congr 1
      push_cast
      ring
  have huniv := (hfinset Finset.univ).map_eq
  have hfun :
      (∑ r ∈ Finset.univ, fun row : Fin j → ℝ ↦ row r) = fun row : Fin j → ℝ ↦ ∑ r, row r := by
    ext row
    simp
  rw [hfun, Finset.card_univ, Fintype.card_fin] at huniv
  exact huniv

/-- Eq. (49): Under i.i.d. `𝒩(0, 1 / N)` spreading, for `x ∈ ternaryVectorsOfWeight K j`,
`(H ω).mulVec x` has law `Measure.pi (fun _ : Fin N ↦ gaussianReal 0 (j / N))`. -/
theorem hasLaw_mulVec_gaussianSpreading {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N K j : ℕ} {H : Ω → Matrix (Fin N) (Fin K) ℝ}
    (hH : IsIIDGaussianSpreading P H)
    {x : Fin K → ℝ} (hx : x ∈ ternaryVectorsOfWeight K j) :
    HasLaw (fun ω ↦ (H ω).mulVec x)
      (Measure.pi fun _ : Fin N ↦
        gaussianReal 0 ((j : ℝ≥0) * NNReal.mk (1 / (N : ℝ)) (by positivity))) P := by
  have h1 := hasLaw_mulVec_eq_pi_rowSum hH.isIIDSymmetricSpreading hx
  rwa [map_sum_pi_gaussianReal] at h1

/-- Under i.i.d. `𝒩(0, 1 / N)` spreading, for `x ∈ ternaryVectorsOfWeight K j`,
`errorEnergy (H ω) x` has law `(chiSquaredMeasure N).map ((j / N) * ·)`. -/
theorem hasLaw_errorEnergy_gaussianSpreading {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N K j : ℕ} {H : Ω → Matrix (Fin N) (Fin K) ℝ}
    (hH : IsIIDGaussianSpreading P H)
    {x : Fin K → ℝ} (hx : x ∈ ternaryVectorsOfWeight K j) :
    HasLaw (fun ω ↦ errorEnergy (H ω) x)
      ((TauCeti.Probability.chiSquaredMeasure N).map (((j : ℝ) / (N : ℝ)) * ·)) P := by
  have hu := hasLaw_mulVec_gaussianSpreading hH hx
  let sqSum : (Fin N → ℝ) → ℝ := fun u ↦ ∑ ℓ : Fin N, (u ℓ) ^ 2
  have hsq_meas : Measurable sqSum :=
    Finset.measurable_sum Finset.univ fun ℓ _ ↦ (measurable_pi_apply ℓ).pow_const 2
  have hcomp : (fun ω ↦ errorEnergy (H ω) x) = sqSum ∘ (fun ω ↦ (H ω).mulVec x) := by
    ext ω
    simp [sqSum, errorEnergy_eq_sum_sq]
  refine ⟨?_, ?_⟩
  · rw [hcomp]
    exact hsq_meas.comp_aemeasurable hu.aemeasurable
  · rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hsq_meas.aemeasurable hu.aemeasurable,
      hu.map_eq]
    have hchi := TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin N)
      ((j : ℝ≥0) * NNReal.mk (1 / (N : ℝ)) (by positivity))
    rw [Fintype.card_fin] at hchi
    have hfn :
        (fun x : ℝ ↦ (((j : ℝ≥0) * NNReal.mk (1 / (N : ℝ)) (by positivity) : ℝ≥0) : ℝ) * x) =
          (((j : ℝ) / (N : ℝ)) * ·) := by
      ext x
      simp only [NNReal.coe_mul]
      change (j : ℝ) * (1 / (N : ℝ)) * x = (j : ℝ) / (N : ℝ) * x
      ring
    simpa only [sqSum, hfn] using hchi

/-- Eq. (50): When `1 ≤ N` and `1 ≤ j`, `(N / j) * errorEnergy (H ω) x` has exact law
`chiSquaredMeasure N`. -/
theorem hasLaw_scaled_errorEnergy_chiSquared {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N K j : ℕ} (hN : 1 ≤ N) (hj : 1 ≤ j) {H : Ω → Matrix (Fin N) (Fin K) ℝ}
    (hH : IsIIDGaussianSpreading P H)
    {x : Fin K → ℝ} (hx : x ∈ ternaryVectorsOfWeight K j) :
    HasLaw (fun ω ↦ ((N : ℝ) / (j : ℝ)) * errorEnergy (H ω) x)
      (TauCeti.Probability.chiSquaredMeasure N) P := by
  have he := hasLaw_errorEnergy_gaussianSpreading hH hx
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hj_ne : (j : ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
  refine ⟨(measurable_const_mul _).comp_aemeasurable he.aemeasurable, ?_⟩
  have hcomp :
      (fun ω ↦ ((N : ℝ) / (j : ℝ)) * errorEnergy (H ω) x) =
        (((N : ℝ) / (j : ℝ)) * ·) ∘ (fun ω ↦ errorEnergy (H ω) x) := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul _).aemeasurable
      he.aemeasurable,
    he.map_eq, Measure.map_map (measurable_const_mul _) (measurable_const_mul _)]
  have hid : ((((N : ℝ) / (j : ℝ)) * ·) ∘ (((j : ℝ) / (N : ℝ)) * ·)) = id := by
    ext z
    simp only [Function.comp_apply, id_eq]
    field_simp [hN_ne, hj_ne]
  rw [hid, Measure.map_id]

/-! ### Cramér–Chernoff lower and upper tail bounds for `chiSquaredMeasure N` -/

private theorem integrable_exp_mul_chiSquared (N : ℕ) {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun z : ℝ ↦ Real.exp (t * z)) (TauCeti.Probability.chiSquaredMeasure N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · have hmem : t ∈ integrableExpSet id (TauCeti.Probability.chiSquaredMeasure ((0 : ℕ) : ℝ)) := by
      rw [Nat.cast_zero, TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure_zero]
      exact Set.mem_univ t
    simpa [integrableExpSet] using hmem
  · have hN_real : (0 : ℝ) < N := by exact_mod_cast hN_pos
    have hmem : t ∈ integrableExpSet id (TauCeti.Probability.chiSquaredMeasure N) := by
      rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure hN_real]
      exact ht
    simpa [integrableExpSet] using hmem

/-- Cramér–Chernoff lower-tail bound for `χ²_N`: for any `c ∈ (0, 1]`,
`P(Z < N c) ≤ (c e^(1 - c))^(N / 2)`. -/
theorem chiSquared_lower_tail_le (N : ℕ) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    (TauCeti.Probability.chiSquaredMeasure N (Set.Iio ((N : ℝ) * c))).toReal ≤
      (c * Real.exp (1 - c)) ^ ((N : ℝ) / 2) := by
  let μN : Measure ℝ := TauCeti.Probability.chiSquaredMeasure N
  have _ : IsProbabilityMeasure μN :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg N)
  let t : ℝ := (1 - 1 / c) / 2
  have ht_nonpos : t ≤ 0 := by
    dsimp [t]
    have h1c : 1 ≤ 1 / c := one_le_one_div hc0 hc1
    linarith
  have ht_lt : t < 1 / 2 := by linarith
  have hint : Integrable (fun z : ℝ ↦ Real.exp (t * z)) μN :=
    integrable_exp_mul_chiSquared N ht_lt
  have hmgf : ∫ z : ℝ, Real.exp (t * z) ∂μN = c ^ ((N : ℝ) / 2) := by
    have hm := TauCeti.Probability.mgf_id_chiSquaredMeasure (Nat.cast_nonneg N)
      (by linarith : t < (2 : ℝ)⁻¹)
    simp only [mgf, id_eq] at hm
    rw [hm]
    have h12t : 1 - 2 * t = c⁻¹ := by
      dsimp [t]
      field_simp [hc0.ne']
      ring
    rw [h12t, Real.inv_rpow hc0.le, Real.rpow_neg (by positivity), inv_inv]
  have hdom_on :
      ∀ z ∈ Set.Iio ((N : ℝ) * c),
        (1 : ℝ) ≤ Real.exp (((N : ℝ) / 2) * (1 - c)) * Real.exp (t * z) := by
    intro z hz
    rw [← Real.exp_add, Real.one_le_exp_iff]
    have htz : t * ((N : ℝ) * c) ≤ t * z :=
      mul_le_mul_of_nonpos_left (Set.mem_Iio.mp hz).le ht_nonpos
    have h1 : ((N : ℝ) / 2) * (1 - c) + t * ((N : ℝ) * c) = 0 := by
      dsimp [t]
      field_simp [hc0.ne']
      ring
    linarith
  have hset_int :
      (μN (Set.Iio ((N : ℝ) * c))).toReal ≤
        Real.exp (((N : ℝ) / 2) * (1 - c)) * ∫ z : ℝ, Real.exp (t * z) ∂μN := by
    have hconst_int :
        ∫ _z in Set.Iio ((N : ℝ) * c), (1 : ℝ) ∂μN = (μN (Set.Iio ((N : ℝ) * c))).toReal := by
      simp [Measure.real]
    rw [← hconst_int]
    calc
      ∫ _z in Set.Iio ((N : ℝ) * c), (1 : ℝ) ∂μN ≤
          ∫ z in Set.Iio ((N : ℝ) * c),
            Real.exp (((N : ℝ) / 2) * (1 - c)) * Real.exp (t * z) ∂μN :=
        setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
          (hint.const_mul _).integrableOn measurableSet_Iio hdom_on
      _ ≤ ∫ z : ℝ, Real.exp (((N : ℝ) / 2) * (1 - c)) * Real.exp (t * z) ∂μN :=
        setIntegral_le_integral (hint.const_mul _)
          (Filter.Eventually.of_forall fun z ↦ by positivity)
      _ = Real.exp (((N : ℝ) / 2) * (1 - c)) * ∫ z : ℝ, Real.exp (t * z) ∂μN :=
        integral_const_mul _ _
  rw [hmgf] at hset_int
  refine hset_int.trans (le_of_eq ?_)
  rw [Real.mul_rpow hc0.le (Real.exp_pos _).le, ← Real.exp_mul, mul_comm (1 - c), mul_comm]

/-- Cramér–Chernoff upper-tail bound for `χ²_N`: for any `c ≥ 1`,
`P(Z > N c) ≤ (c e^(1 - c))^(N / 2)`. -/
theorem chiSquared_upper_tail_le (N : ℕ) {c : ℝ} (hc1 : 1 ≤ c) :
    (TauCeti.Probability.chiSquaredMeasure N (Set.Ioi ((N : ℝ) * c))).toReal ≤
      (c * Real.exp (1 - c)) ^ ((N : ℝ) / 2) := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc1
  let μN : Measure ℝ := TauCeti.Probability.chiSquaredMeasure N
  have _ : IsProbabilityMeasure μN :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg N)
  let t : ℝ := (1 - 1 / c) / 2
  have ht_nonneg : 0 ≤ t := by
    dsimp [t]
    have h1c : 1 / c ≤ 1 := div_le_one_of_le₀ hc1 hc0.le
    linarith
  have ht_lt : t < 1 / 2 := by
    dsimp [t]
    have hpos : 0 < 1 / c := by positivity
    linarith
  have hint : Integrable (fun z : ℝ ↦ Real.exp (t * z)) μN :=
    integrable_exp_mul_chiSquared N ht_lt
  have hmgf : ∫ z : ℝ, Real.exp (t * z) ∂μN = c ^ ((N : ℝ) / 2) := by
    have hm := TauCeti.Probability.mgf_id_chiSquaredMeasure (Nat.cast_nonneg N)
      (by linarith : t < (2 : ℝ)⁻¹)
    simp only [mgf, id_eq] at hm
    rw [hm]
    have h12t : 1 - 2 * t = c⁻¹ := by
      dsimp [t]
      field_simp [hc0.ne']
      ring
    rw [h12t, Real.inv_rpow hc0.le, Real.rpow_neg (by positivity), inv_inv]
  have hdom_on :
      ∀ z ∈ Set.Ioi ((N : ℝ) * c),
        (1 : ℝ) ≤ Real.exp (((N : ℝ) / 2) * (1 - c)) * Real.exp (t * z) := by
    intro z hz
    rw [← Real.exp_add, Real.one_le_exp_iff]
    have htz : t * ((N : ℝ) * c) ≤ t * z :=
      mul_le_mul_of_nonneg_left (Set.mem_Ioi.mp hz).le ht_nonneg
    have h1 : ((N : ℝ) / 2) * (1 - c) + t * ((N : ℝ) * c) = 0 := by
      dsimp [t]
      field_simp [hc0.ne']
      ring
    linarith
  have hset_int :
      (μN (Set.Ioi ((N : ℝ) * c))).toReal ≤
        Real.exp (((N : ℝ) / 2) * (1 - c)) * ∫ z : ℝ, Real.exp (t * z) ∂μN := by
    have hconst_int :
        ∫ _z in Set.Ioi ((N : ℝ) * c), (1 : ℝ) ∂μN = (μN (Set.Ioi ((N : ℝ) * c))).toReal := by
      simp [Measure.real]
    rw [← hconst_int]
    calc
      ∫ _z in Set.Ioi ((N : ℝ) * c), (1 : ℝ) ∂μN ≤
          ∫ z in Set.Ioi ((N : ℝ) * c),
            Real.exp (((N : ℝ) / 2) * (1 - c)) * Real.exp (t * z) ∂μN :=
        setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
          (hint.const_mul _).integrableOn measurableSet_Ioi hdom_on
      _ ≤ ∫ z : ℝ, Real.exp (((N : ℝ) / 2) * (1 - c)) * Real.exp (t * z) ∂μN :=
        setIntegral_le_integral (hint.const_mul _)
          (Filter.Eventually.of_forall fun z ↦ by positivity)
      _ = Real.exp (((N : ℝ) / 2) * (1 - c)) * ∫ z : ℝ, Real.exp (t * z) ∂μN :=
        integral_const_mul _ _
  rw [hmgf] at hset_int
  refine hset_int.trans (le_of_eq ?_)
  rw [Real.mul_rpow hc0.le (Real.exp_pos _).le, ← Real.exp_mul, mul_comm (1 - c), mul_comm]

/-! ### Theorem 3: Almost-sure convergence of `η` under Gaussian spreading -/

private theorem mul_exp_one_sub_lt_one {c : ℝ} (hc0 : 0 < c) (hc_ne : c ≠ 1) :
    c * Real.exp (1 - c) < 1 := by
  have hlog : Real.log c < c - 1 := Real.log_lt_sub_one_of_pos hc0 hc_ne
  have hexp := Real.exp_lt_exp.mpr hlog
  rw [Real.exp_log hc0] at hexp
  have hm := mul_lt_mul_of_pos_right hexp (Real.exp_pos (1 - c))
  rwa [← Real.exp_add, show c - 1 + (1 - c) = 0 by ring, Real.exp_zero] at hm

private theorem summable_prob_efficiency_lt_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {H : ∀ K : ℕ, Ω → Matrix (Fin (N K)) (Fin K) ℝ}
    (hH : ∀ K : ℕ, IsIIDGaussianSpreading P (H K))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hζ : ∃ ζ₀ < (1 : ℝ) / 2, ∀ᶠ K in atTop, loadingFactorLog3 K (N K) ≤ ζ₀) :
    (∑' K : ℕ, P {ω | optAsymptoticMultiuserEfficiency (H K ω) < 1 - ε}) ≠ ⊤ := by
  let _ : IsProbabilityMeasure P := (hH 0).1.isProbabilityMeasure
  let U : ℕ → ℝ := fun K ↦ (P {ω | optAsymptoticMultiuserEfficiency (H K ω) < 1 - ε}).toReal
  have hU0 : ∀ K, 0 ≤ U K := fun _ ↦ ENNReal.toReal_nonneg
  let ρ₁ : ℝ := Real.sqrt ((1 - ε) * Real.exp ε)
  have hρ₁0 : 0 ≤ ρ₁ := Real.sqrt_nonneg _
  have hρ₁1 : ρ₁ < 1 := by
    dsimp [ρ₁]
    calc
      Real.sqrt ((1 - ε) * Real.exp ε) < Real.sqrt 1 := by
        apply Real.sqrt_lt_sqrt (mul_nonneg (by linarith) (Real.exp_pos _).le)
        have hc := mul_exp_one_sub_lt_one (c := 1 - ε) (by linarith) (by linarith)
        simpa [sub_sub_cancel] using hc
      _ = 1 := Real.sqrt_one
  let ρ₂ : ℝ := Real.sqrt (Real.exp (1 / 2) / 2)
  have hρ₂0 : 0 ≤ ρ₂ := Real.sqrt_nonneg _
  have hρ₂1 : ρ₂ < 1 := by
    dsimp [ρ₂]
    calc
      Real.sqrt (Real.exp (1 / 2) / 2) < Real.sqrt 1 := by
        apply Real.sqrt_lt_sqrt (by positivity)
        have hc := mul_exp_one_sub_lt_one (c := 1 / 2) (by norm_num) (by norm_num)
        have heq : (1 / 2 : ℝ) * Real.exp (1 - 1 / 2) = Real.exp (1 / 2) / 2 := by
          norm_num
          ring
        linarith
      _ = 1 := Real.sqrt_one
  let C₂ : ℝ := Real.sqrt (Real.exp 1)
  have hC₂ : 0 < C₂ := by positivity
  have hN1 : ∀ᶠ K in atTop, 1 ≤ N K := hN.eventually (eventually_ge_atTop 1)
  have hU_ev :
      ∀ᶠ K in atTop,
        U K ≤ 2 * (K : ℝ) * ρ₁ ^ (N K) +
          ∑ m ∈ Finset.Icc 2 K,
            (K.choose m : ℝ) * (2 : ℝ) ^ m * 1 *
              min (ρ₂ ^ (N K)) ((C₂ * (m : ℝ) ^ (-((1 : ℝ) / 2))) ^ (N K)) := by
    filter_upwards [eventually_ge_atTop 1, hN1] with K hK1 hNK1
    simp only [mul_one]
    have hNK_pos : (0 : ℝ) < N K := by exact_mod_cast hNK1
    have hub_enn := measure_efficiency_lt_le_sum P hK1 (H K) (1 - ε)
    have hub_real :
        U K ≤ ∑ x ∈ nonzeroTernaryErrorVectors K,
          (P {ω | errorEnergy (H K ω) x < 1 - ε}).toReal := by
      calc
        U K ≤ (∑ x ∈ nonzeroTernaryErrorVectors K,
            P {ω | errorEnergy (H K ω) x < 1 - ε}).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _) hub_enn
        _ = ∑ x ∈ nonzeroTernaryErrorVectors K,
            (P {ω | errorEnergy (H K ω) x < 1 - ε}).toReal :=
          ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _
    rw [nonzeroTernaryErrorVectors_eq_biUnion_Icc K, Finset.sum_biUnion] at hub_real
    · have hins : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp)] at hub_real
      -- Weight `m = 1` bound
      have hm1_le :
          (∑ x ∈ ternaryVectorsOfWeight K 1, (P {ω | errorEnergy (H K ω) x < 1 - ε}).toReal) ≤
            2 * (K : ℝ) * ρ₁ ^ (N K) := by
        have hsingle1 :
            ∀ x ∈ ternaryVectorsOfWeight K 1,
              (P {ω | errorEnergy (H K ω) x < 1 - ε}).toReal ≤ ρ₁ ^ (N K) := by
          intro x hx
          have hlaw := hasLaw_scaled_errorEnergy_chiSquared hNK1 le_rfl (hH K) hx
          have hset :
              {ω | errorEnergy (H K ω) x < 1 - ε} =
                (fun ω ↦ ((N K : ℝ) / ((1 : ℕ) : ℝ)) * errorEnergy (H K ω) x) ⁻¹'
                  Set.Iio ((N K : ℝ) * (1 - ε)) := by
            ext ω
            simp only [Set.mem_ofPred, Set.mem_preimage, Set.mem_Iio, Nat.cast_one, div_one]
            exact ⟨fun h ↦ mul_lt_mul_of_pos_left h hNK_pos,
              fun h ↦ lt_of_mul_lt_mul_left h hNK_pos.le⟩
          rw [hset, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iio,
            hlaw.map_eq]
          have htail := chiSquared_lower_tail_le (N K) (c := 1 - ε) (by linarith) (by linarith)
          refine htail.trans (le_of_eq ?_)
          dsimp [ρ₁]
          rw [show (1 : ℝ) - (1 - ε) = ε by ring, Real.sqrt_eq_rpow,
            ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          ring_nf
        calc
          (∑ x ∈ ternaryVectorsOfWeight K 1, (P {ω | errorEnergy (H K ω) x < 1 - ε}).toReal) ≤
              ∑ _x ∈ ternaryVectorsOfWeight K 1, ρ₁ ^ (N K) := Finset.sum_le_sum hsingle1
          _ = 2 * (K : ℝ) * ρ₁ ^ (N K) := by
            rw [Finset.sum_const, card_ternaryVectorsOfWeight, Nat.choose_one_right, pow_one,
              nsmul_eq_mul]
            push_cast
            ring
      -- Weights `m ≥ 2` bound
      have hm2_le :
          ∀ m ∈ Finset.Icc 2 K,
            (∑ x ∈ ternaryVectorsOfWeight K m, (P {ω | errorEnergy (H K ω) x < 1 - ε}).toReal) ≤
              (K.choose m : ℝ) * (2 : ℝ) ^ m *
                min (ρ₂ ^ (N K)) ((C₂ * (m : ℝ) ^ (-((1 : ℝ) / 2))) ^ (N K)) := by
        intro m hm
        rcases Finset.mem_Icc.mp hm with ⟨hm2, _⟩
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
        have hsingle :
            ∀ x ∈ ternaryVectorsOfWeight K m,
              (P {ω | errorEnergy (H K ω) x < 1 - ε}).toReal ≤
                min (ρ₂ ^ (N K)) ((C₂ * (m : ℝ) ^ (-((1 : ℝ) / 2))) ^ (N K)) := by
          intro x hx
          have hmono :
              P {ω | errorEnergy (H K ω) x < 1 - ε} ≤ P {ω | errorEnergy (H K ω) x < 1} :=
            measure_mono fun ω (hlt : errorEnergy (H K ω) x < 1 - ε) ↦
              show errorEnergy (H K ω) x < 1 by linarith
          have hlaw := hasLaw_scaled_errorEnergy_chiSquared hNK1 (by omega) (hH K) hx
          have hset :
              {ω | errorEnergy (H K ω) x < 1} =
                (fun ω ↦ ((N K : ℝ) / (m : ℝ)) * errorEnergy (H K ω) x) ⁻¹'
                  Set.Iio ((N K : ℝ) * (1 / (m : ℝ))) := by
            ext ω
            change errorEnergy (H K ω) x < 1 ↔
              ((N K : ℝ) / (m : ℝ)) * errorEnergy (H K ω) x < (N K : ℝ) * (1 / (m : ℝ))
            have hdiv_pos : 0 < (N K : ℝ) / (m : ℝ) := div_pos hNK_pos hm_pos
            have hrhs : ((N K : ℝ) / (m : ℝ)) * 1 = (N K : ℝ) * (1 / (m : ℝ)) := by ring
            constructor
            · intro h
              have h1 := mul_lt_mul_of_pos_left h hdiv_pos
              rwa [hrhs] at h1
            · intro h
              rw [← hrhs] at h
              exact lt_of_mul_lt_mul_left h hdiv_pos.le
          have htoR := ENNReal.toReal_mono (measure_ne_top _ _) hmono
          rw [hset, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iio,
            hlaw.map_eq] at htoR
          have h1m_le1 : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ m))
            hm_pos.le
          have htail := chiSquared_lower_tail_le (N K) (c := 1 / (m : ℝ)) (by positivity) h1m_le1
          have hpow_eq :
              ((1 / (m : ℝ)) * Real.exp (1 - 1 / (m : ℝ))) ^ ((N K : ℝ) / 2) =
                (Real.sqrt (Real.exp (1 - 1 / (m : ℝ)) / (m : ℝ))) ^ (N K) := by
            rw [one_div_mul_eq_div, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
              ← Real.rpow_mul (by positivity)]
            ring_nf
          have hcher := htoR.trans (htail.trans (le_of_eq hpow_eq))
          refine hcher.trans (le_min ?_ ?_)
          · apply pow_le_pow_left₀ (by positivity)
            apply Real.sqrt_le_sqrt
            have hm2_real : (2 : ℝ) ≤ m := by exact_mod_cast hm2
            have hlog_ratio : Real.log (2 / (m : ℝ)) ≤ 2 / (m : ℝ) - 1 :=
              Real.log_le_sub_one_of_pos (by positivity)
            have h1m_half : 1 / (m : ℝ) ≤ 1 / 2 :=
              one_div_le_one_div_of_le (by norm_num) hm2_real
            have h2m : 2 / (m : ℝ) = 2 * (1 / (m : ℝ)) := by ring
            rw [Real.log_div (by norm_num) hm_pos.ne'] at hlog_ratio
            have hexp_le :
                Real.exp (1 - 1 / (m : ℝ) - Real.log m) ≤ Real.exp (1 / 2 - Real.log 2) :=
              Real.exp_le_exp.mpr (by linarith)
            rwa [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log hm_pos, ← div_eq_mul_inv,
              sub_eq_add_neg (1 / 2), Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num),
              ← div_eq_mul_inv] at hexp_le
          · apply pow_le_pow_left₀ (by positivity)
            have hexp_le1 : Real.exp (1 - 1 / (m : ℝ)) ≤ Real.exp 1 := by
              apply Real.exp_le_exp.mpr
              have hnn : 0 ≤ 1 / (m : ℝ) := by positivity
              linarith
            calc
              Real.sqrt (Real.exp (1 - 1 / (m : ℝ)) / (m : ℝ)) ≤
                  Real.sqrt (Real.exp 1 / (m : ℝ)) :=
                Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hexp_le1 hm_pos.le)
              _ = C₂ * (m : ℝ) ^ (-((1 : ℝ) / 2)) := by
                dsimp [C₂]
                rw [div_eq_mul_inv, Real.sqrt_mul (Real.exp_pos 1).le, Real.sqrt_inv]
                simp_rw [Real.sqrt_eq_rpow]
                rw [Real.rpow_neg hm_pos.le]
        calc
          (∑ x ∈ ternaryVectorsOfWeight K m, (P {ω | errorEnergy (H K ω) x < 1 - ε}).toReal) ≤
              ∑ _x ∈ ternaryVectorsOfWeight K m,
                min (ρ₂ ^ (N K)) ((C₂ * (m : ℝ) ^ (-((1 : ℝ) / 2))) ^ (N K)) :=
            Finset.sum_le_sum hsingle
          _ = (K.choose m : ℝ) * (2 : ℝ) ^ m *
              min (ρ₂ ^ (N K)) ((C₂ * (m : ℝ) ^ (-((1 : ℝ) / 2))) ^ (N K)) := by
            rw [Finset.sum_const, card_ternaryVectorsOfWeight, nsmul_eq_mul]
            push_cast
            ring
      exact hub_real.trans (add_le_add hm1_le (Finset.sum_le_sum hm2_le))
    · intro m₁ _ m₂ _ hne
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
      rw [← (mem_ternaryVectorsOfWeight.mp hx₁).2, (mem_ternaryVectorsOfWeight.mp hx₂).2]
  have hsum_real := summable_two_range_union_bound (α := 1) hN hζ hU0
    zero_le_two hρ₁0 hρ₁1 zero_le_one hρ₂0 hρ₂1 hC₂ hU_ev
  have heq_enn :
      (fun K : ℕ ↦ P {ω | optAsymptoticMultiuserEfficiency (H K ω) < 1 - ε}) =
        fun K : ℕ ↦ ENNReal.ofReal (U K) := by
    ext K
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [heq_enn, ← ENNReal.ofReal_tsum_of_nonneg hU0 hsum_real]
  exact ENNReal.ofReal_ne_top

private theorem summable_prob_efficiency_gt_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {H : ∀ K : ℕ, Ω → Matrix (Fin (N K)) (Fin K) ℝ}
    (hH : ∀ K : ℕ, IsIIDGaussianSpreading P (H K))
    {ε : ℝ} (hε0 : 0 < ε)
    (hζ : ∃ ζ₀ < (1 : ℝ) / 2, ∀ᶠ K in atTop, loadingFactorLog3 K (N K) ≤ ζ₀) :
    (∑' K : ℕ, P {ω | 1 + ε < optAsymptoticMultiuserEfficiency (H K ω)}) ≠ ⊤ := by
  let _ : IsProbabilityMeasure P := (hH 0).1.isProbabilityMeasure
  let U : ℕ → ℝ := fun K ↦ (P {ω | 1 + ε < optAsymptoticMultiuserEfficiency (H K ω)}).toReal
  have hU0 : ∀ K, 0 ≤ U K := fun _ ↦ ENNReal.toReal_nonneg
  let ρ₁ : ℝ := Real.sqrt ((1 + ε) * Real.exp (-ε))
  have hρ₁0 : 0 ≤ ρ₁ := Real.sqrt_nonneg _
  have hρ₁1 : ρ₁ < 1 := by
    dsimp [ρ₁]
    rw [← Real.sqrt_one]
    apply Real.sqrt_lt_sqrt (by positivity)
    have hc := mul_exp_one_sub_lt_one (c := 1 + ε) (by linarith) (by linarith)
    simpa [show 1 - (1 + ε) = -ε by ring] using hc
  have hN1 : ∀ᶠ K in atTop, 1 ≤ N K := hN.eventually (eventually_ge_atTop 1)
  have hU_ev :
      ∀ᶠ K in atTop,
        U K ≤ 1 * (K : ℝ) * ρ₁ ^ (N K) +
          ∑ m ∈ Finset.Icc 2 K,
            (K.choose m : ℝ) * (2 : ℝ) ^ m * 0 *
              min ((0 : ℝ) ^ (N K)) (((1 : ℝ) * (m : ℝ) ^ (-((1 : ℝ) / 2))) ^ (N K)) := by
    filter_upwards [eventually_ge_atTop 1, hN1] with K hK1 hNK1
    simp only [mul_zero, zero_mul, Finset.sum_const_zero, add_zero, one_mul]
    have hNK_pos : (0 : ℝ) < N K := by exact_mod_cast hNK1
    let e₀ : Fin K → ℝ := Pi.single ⟨0, hK1⟩ 1
    have he₀_nz : e₀ ∈ nonzeroTernaryErrorVectors K :=
      single_one_mem_nonzeroTernaryErrorVectors ⟨0, hK1⟩
    have he₀_wt : e₀ ∈ ternaryVectorsOfWeight K 1 :=
      single_one_mem_ternaryVectorsOfWeight ⟨0, hK1⟩
    have hsub :
        P {ω | 1 + ε < optAsymptoticMultiuserEfficiency (H K ω)} ≤
          P {ω | 1 + ε < errorEnergy (H K ω) e₀} :=
      measure_mono fun ω hgt ↦ lt_of_lt_of_le hgt
        (optAsymptoticMultiuserEfficiency_le_of_mem (H K ω) he₀_nz)
    have htoR := ENNReal.toReal_mono (measure_ne_top _ _) hsub
    have hlaw := hasLaw_scaled_errorEnergy_chiSquared hNK1 le_rfl (hH K) he₀_wt
    have hset :
        {ω | 1 + ε < errorEnergy (H K ω) e₀} =
          (fun ω ↦ ((N K : ℝ) / ((1 : ℕ) : ℝ)) * errorEnergy (H K ω) e₀) ⁻¹'
            Set.Ioi ((N K : ℝ) * (1 + ε)) := by
      ext ω
      simp only [Set.mem_ofPred, Set.mem_preimage, Set.mem_Ioi, Nat.cast_one, div_one]
      exact ⟨fun h ↦ mul_lt_mul_of_pos_left h hNK_pos,
        fun h ↦ lt_of_mul_lt_mul_left h hNK_pos.le⟩
    rw [hset, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ioi,
      hlaw.map_eq] at htoR
    have htail := chiSquared_upper_tail_le (N K) (c := 1 + ε) (by linarith)
    have hpow_eq :
        ((1 + ε) * Real.exp (1 - (1 + ε))) ^ ((N K : ℝ) / 2) = ρ₁ ^ (N K) := by
      dsimp [ρ₁]
      rw [show (1 : ℝ) - (1 + ε) = -ε by ring, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      ring_nf
    have h1K : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    calc
      U K ≤ ρ₁ ^ (N K) := htoR.trans (htail.trans (le_of_eq hpow_eq))
      _ = 1 * ρ₁ ^ (N K) := (one_mul _).symm
      _ ≤ (K : ℝ) * ρ₁ ^ (N K) := mul_le_mul_of_nonneg_right h1K (pow_nonneg hρ₁0 _)
  have hsum_real := summable_two_range_union_bound (α := 1) hN hζ hU0
    zero_le_one hρ₁0 hρ₁1 le_rfl le_rfl zero_lt_one zero_lt_one hU_ev
  have heq_enn :
      (fun K : ℕ ↦ P {ω | 1 + ε < optAsymptoticMultiuserEfficiency (H K ω)}) =
        fun K : ℕ ↦ ENNReal.ofReal (U K) := by
    ext K
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [heq_enn, ← ENNReal.ofReal_tsum_of_nonneg hU0 hsum_real]
  exact ENNReal.ofReal_ne_top

/-- Theorem 3: Under i.i.d. `𝒩(0, 1 / N(K))` Gaussian random spreading, as
`K, N(K) → ∞` while `ζ = K / (N(K) log_3 K)` is kept bounded away from `1 / 2`, the optimum
asymptotic multiuser efficiency converges to `1` almost surely. -/
theorem theorem_3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {H : ∀ K : ℕ, Ω → Matrix (Fin (N K)) (Fin K) ℝ}
    (hH : ∀ K : ℕ, IsIIDGaussianSpreading P (H K))
    (hζ : ∃ ζ₀ < (1 : ℝ) / 2, ∀ᶠ K in atTop, loadingFactorLog3 K (N K) ≤ ζ₀) :
    ∀ᵐ ω ∂P, Tendsto (fun K ↦ optAsymptoticMultiuserEfficiency (H K ω)) atTop (nhds 1) := by
  have hall :
      ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ᶠ K in atTop,
        |optAsymptoticMultiuserEfficiency (H K ω) - 1| ≤ 1 / ((n : ℝ) + 2) := by
    rw [ae_all_iff]
    intro n
    let ε : ℝ := 1 / ((n : ℝ) + 2)
    have hε0 : 0 < ε := by positivity
    have hε1 : ε < 1 := by
      dsimp [ε]
      rw [div_lt_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hbc_low := MeasureTheory.ae_eventually_notMem
      (summable_prob_efficiency_lt_gaussian hN hH hε0 hε1 hζ)
    have hbc_high := MeasureTheory.ae_eventually_notMem
      (summable_prob_efficiency_gt_gaussian hN hH hε0 hζ)
    filter_upwards [hbc_low, hbc_high] with ω hlow hhigh
    filter_upwards [hlow, hhigh] with K hk_low hk_high
    rw [abs_le]
    exact ⟨by linarith [not_lt.mp hk_low], by linarith [not_lt.mp hk_high]⟩
  filter_upwards [hall] with ω hω
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hlt : 1 / ((n : ℝ) + 2) < δ := by
    have hn_pos : 0 < (n : ℝ) + 2 := by positivity
    rw [div_lt_iff₀ hn_pos]
    have h1 := (div_lt_iff₀ hδ).mp hn
    nlinarith
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hω n)
  exact ⟨K₀, fun K hK ↦ lt_of_le_of_lt (by simpa [Real.dist_eq] using hK₀ K hK) hlt⟩

end Papers.arxiv_1410_8366
