module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Fakhri, B. Mojaveri, "Generalized
   Coherent States for the Spherical Harmonics $Y_{m}^{m}(\theta,\phi)$", arXiv:1404.5110v1,
   https://arxiv.org/abs/1404.5110, DOI: https://doi.org/10.1142/S0217751X10048226. Original
   paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_1404_5110.CoherentStatesSector

import PaperLib.Analysis.Polynomial.BernsteinEnvelope
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Normalized $k = 0$ Spherical Coherent States and Resolution of the Identity

Formalizes the second part of Section 3 (Equations (10)–(11)) of H. Fakhri and B. Mojaveri
(`arXiv:1404.5110v1`) for the $k = 0$ sector $\mathcal{H}_0$ of spherical harmonics
$Y_m^m(\theta, \phi)$, under standard Lean axioms:

* **Equation (10)**: Exact evaluation of the $k = 0$ norm-squared series $\frac{\sinh|z|}{|z|}$,
  unit normalization $\langle z \mid z\rangle = 1$ for all $z \in \mathbb{C}$, uniqueness of the
  positive normalization factor $N(|z|) = \sqrt{|z| / \sinh|z|}$, and closed-form wavefunction
  $|z\rangle = \sqrt{\frac{|z|}{4\pi\sinh|z|}} e^{-\frac{z}{2} e^{i\phi}\sin\theta}$ both
  pointwise and in $L^2(\Omega)$.
* **Equation (11)**: Strict positivity of $K(r) = \frac{\sinh r}{2\pi r} e^{-r}$, polar-coordinate
  integration for `radialComplexMeasure`, exact radial moment evaluation, Bargmann–Segal $L^2$
  integrability, and the full weak resolution of the identity
  $\int_{\mathbb{C}} |z\rangle\langle z|\,d\mu(|z|) = I_{\mathcal{H}_0}$ for all vectors in
  `coherentSubspace 0`, together with concrete non-vacuity checks.

## Main declarations

* `Papers.«arxiv-1404.5110».tsum_norm_sq_coherentSeriesCoeff_zero`,
  `Papers.«arxiv-1404.5110».inner_coherentStateZero_self`,
  `Papers.«arxiv-1404.5110».norm_coherentStateZero`,
  `Papers.«arxiv-1404.5110».inner_coherentStateKet_zero_eq_one_iff`,
  `Papers.«arxiv-1404.5110».coherentStateZeroWavefun_eq`,
  `Papers.«arxiv-1404.5110».toLp_coherentStateZeroExplicit`.
* `Papers.«arxiv-1404.5110».weightKernel_pos`,
  `Papers.«arxiv-1404.5110».integral_radialComplexMeasure_eq_polar`,
  `Papers.«arxiv-1404.5110».radial_moment_weightKernel`,
  `Papers.«arxiv-1404.5110».memLp_inner_coherentStateZero`,
  `Papers.«arxiv-1404.5110».integrable_inner_mul_inner_coherentStateZero`,
  `Papers.«arxiv-1404.5110».resolution_of_identity_coherentSubspaceZero`.

## Source correspondence

* `main.tex` (`arXiv:1404.5110v1`), Section 3 (lines 213–234).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_1404_5110

/-! ## Equation (10): Normalized $k = 0$ Coherent States $|z\rangle$ -/

private lemma sinh_pos_of_pos {r : ℝ} (hr : 0 < r) : 0 < Real.sinh r := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-r) < Real.exp r := Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- Simplified expansion coefficient $z^n / \sqrt{(2n + 1)!}$ for $k = 0$. -/
theorem coherentSeriesCoeff_zero_eq (z : ℂ) (n : ℕ) :
    coherentSeriesCoeff 0 z (sectorIndexEquiv 0 n) =
      z ^ n / (Real.sqrt ((2 * n + 1).factorial : ℝ) : ℂ) := by
  rw [coherentSeriesCoeff_index_eq, Nat.zero_add, Nat.cast_zero, sub_zero, zpow_natCast,
    div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]
  have hfac : (2 * (n : ℝ) + 2 * ((0 : ℕ) : ℝ) + 1) * ((2 * n).factorial : ℝ) =
      ((2 * n + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hfac]

private lemma tsum_pow_two_mul_add_one_div_factorial (r : ℝ) :
    (∑' n : ℕ, r ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) = Real.sinh r := by
  let f : ℕ → ℝ := fun k ↦ r ^ k / (k.factorial : ℝ) - (-r) ^ k / (k.factorial : ℝ)
  have hf_sum : Summable f :=
    (Real.summable_pow_div_factorial r).sub (Real.summable_pow_div_factorial (-r))
  have htsum_f : ∑' k : ℕ, f k = 2 * Real.sinh r := by
    rw [Summable.tsum_sub (Real.summable_pow_div_factorial r)
        (Real.summable_pow_div_factorial (-r)),
      ← funext_iff.mp NormedSpace.exp_eq_tsum_div r,
      ← funext_iff.mp NormedSpace.exp_eq_tsum_div (-r),
      ← Real.exp_eq_exp_ℝ, Real.sinh_eq]
    ring
  have heven : ∀ n : ℕ, f (2 * n) = 0 := fun n ↦ by simp [f, pow_mul]
  have hodd : ∀ n : ℕ, f (2 * n + 1) = 2 * (r ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) :=
    fun n ↦ by
      simp only [f, pow_succ, pow_mul]
      ring
  have heo := tsum_even_add_odd (hf_sum.comp_injective fun _ _ h ↦ by omega)
    (hf_sum.comp_injective fun _ _ h ↦ by omega)
  simp_rw [heven, hodd, tsum_zero, zero_add, tsum_mul_left, htsum_f] at heo
  linarith

/-- Evaluation of the unnormalized $k = 0$ coherent-state norm-squared series:
$\sum_{n = 0}^\infty \frac{|z|^{2n}}{(2n + 1)!} = \frac{\sinh|z|}{|z|}$ for $z \ne 0$, and $1$ at
$z = 0$. -/
theorem tsum_norm_sq_coherentSeriesCoeff_zero (z : ℂ) :
    (∑' n : ℕ, ‖coherentSeriesCoeff 0 z (sectorIndexEquiv 0 n)‖ ^ 2) =
      if z = 0 then 1 else Real.sinh ‖z‖ / ‖z‖ := by
  have hterm (n : ℕ) : ‖coherentSeriesCoeff 0 z (sectorIndexEquiv 0 n)‖ ^ 2 =
      ‖z‖ ^ (2 * n) / ((2 * n + 1).factorial : ℝ) := by
    rw [coherentSeriesCoeff_zero_eq, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (by positivity),
      ← pow_mul, mul_comm n 2]
  simp_rw [hterm]
  by_cases hz : z = 0
  · subst hz
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, norm_zero, tsum_eq_single 0]
    · simp
    · intro n hn
      have hne : 2 * n ≠ 0 := by omega
      simp [zero_pow hne]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz]
    have hr : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    apply mul_left_cancel₀ hr
    rw [← tsum_mul_left, mul_div_cancel₀ _ hr]
    have hmul : (fun n : ℕ ↦ ‖z‖ * (‖z‖ ^ (2 * n) / ((2 * n + 1).factorial : ℝ))) =
        fun n ↦ ‖z‖ ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
      ext n; rw [pow_succ']; ring
    rw [hmul, tsum_pow_two_mul_add_one_div_factorial]


/-- Inner product expansion of two $k = 0$ coherent states `coherentStateKet 0 N₁ z₁` and
`coherentStateKet 0 N₂ z₂`. -/
theorem inner_coherentStateKet_zero (N₁ N₂ : ℝ) (z₁ z₂ : ℂ) :
    ⟪coherentStateKet 0 N₁ z₁, coherentStateKet 0 N₂ z₂⟫_ℂ =
      (N₁ : ℂ) * (N₂ : ℂ) * ∑' n : ℕ,
        star (coherentSeriesCoeff 0 z₁ (sectorIndexEquiv 0 n)) *
          coherentSeriesCoeff 0 z₂ (sectorIndexEquiv 0 n) := by
  have hparseval := (sectorIndexEquiv 0).hasSum_iff.mpr
    ((sectorHilbertBasis 0).hasSum_inner_mul_inner
      (coherentStateKet 0 N₁ z₁) (coherentStateKet 0 N₂ z₂))
  have hterm : (fun n : ℕ ↦ ⟪coherentStateKet 0 N₁ z₁, sectorBasis 0 (sectorIndexEquiv 0 n)⟫_ℂ *
      ⟪sectorBasis 0 (sectorIndexEquiv 0 n), coherentStateKet 0 N₂ z₂⟫_ℂ) =
      fun n ↦ (N₁ : ℂ) * (N₂ : ℂ) *
        (star (coherentSeriesCoeff 0 z₁ (sectorIndexEquiv 0 n)) *
          coherentSeriesCoeff 0 z₂ (sectorIndexEquiv 0 n)) := by
    ext n
    rw [← inner_conj_symm (coherentStateKet 0 N₁ z₁), starRingEnd_apply,
      inner_sectorBasis_coherentStateKet 0 N₁ (Or.inr rfl),
      inner_sectorBasis_coherentStateKet 0 N₂ (Or.inr rfl), star_mul, Complex.star_def,
      Complex.conj_ofReal]
    ring
  simp only [sectorHilbertBasis_apply, Function.comp_def] at hparseval
  rw [hterm] at hparseval
  rw [← hparseval.tsum_eq, tsum_mul_left]

/-- Unit inner product $\langle z \mid z\rangle = 1$ for all $z \in \mathbb{C}$ (Section 3,
lines 215–218). -/
theorem inner_coherentStateZero_self (z : ℂ) :
    ⟪coherentStateZero z, coherentStateZero z⟫_ℂ = 1 := by
  rw [coherentStateZero_def, inner_coherentStateKet_zero]
  have hsq : (fun n : ℕ ↦ star (coherentSeriesCoeff 0 z (sectorIndexEquiv 0 n)) *
      coherentSeriesCoeff 0 z (sectorIndexEquiv 0 n)) =
      fun n ↦ ((‖coherentSeriesCoeff 0 z (sectorIndexEquiv 0 n)‖ ^ 2 : ℝ) : ℂ) := by
    ext n; rw [Complex.star_def, RCLike.conj_mul, Complex.ofReal_pow]; rfl
  rw [hsq, ← Complex.ofReal_tsum, tsum_norm_sq_coherentSeriesCoeff_zero]
  by_cases hz : z = 0
  · subst hz; simp
  · have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hsh_pos : 0 < Real.sinh ‖z‖ := sinh_pos_of_pos hr_pos
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz, normCoeffZero_of_ne_zero hr_pos.ne',
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by positivity),
      div_mul_div_cancel₀ hsh_pos.ne', div_self hr_pos.ne', Complex.ofReal_one]

/-- Unit norm $\||z\rangle\| = 1$ of `coherentStateZero z` for all $z \in \mathbb{C}$. -/
@[grind =]
theorem norm_coherentStateZero (z : ℂ) : ‖coherentStateZero z‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_coherentStateZero_self, RCLike.one_re, Real.sqrt_one]

/-- Unit $L^2(\Omega)$ norm of `coherentStateZero z` coerced to `Lp ℂ 2 solidAngleMeasure`. -/
@[simp, grind =]
theorem norm_coe_coherentStateZero (z : ℂ) :
    ‖(coherentStateZero z : Lp ℂ 2 solidAngleMeasure)‖ = 1 :=
  norm_coherentStateZero z

/-- Uniqueness of the nonnegative normalization coefficient $N(|z|) = \sqrt{|z| / \sinh|z|}$
satisfying $\langle z \mid z\rangle = 1$ for $z \ne 0$ (Section 3, lines 214–218). -/
theorem inner_coherentStateKet_zero_eq_one_iff {z : ℂ} (hz : z ≠ 0) {N : ℝ} (hN : 0 ≤ N) :
    ⟪coherentStateKet 0 N z, coherentStateKet 0 N z⟫_ℂ = 1 ↔
      N = Real.sqrt (‖z‖ / Real.sinh ‖z‖) := by
  have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsh_pos : 0 < Real.sinh ‖z‖ := sinh_pos_of_pos hr_pos
  rw [inner_coherentStateKet_zero]
  have hsq : (fun n : ℕ ↦ star (coherentSeriesCoeff 0 z (sectorIndexEquiv 0 n)) *
      coherentSeriesCoeff 0 z (sectorIndexEquiv 0 n)) =
      fun n ↦ ((‖coherentSeriesCoeff 0 z (sectorIndexEquiv 0 n)‖ ^ 2 : ℝ) : ℂ) := by
    ext n; rw [Complex.star_def, RCLike.conj_mul, Complex.ofReal_pow]; rfl
  rw [hsq, ← Complex.ofReal_tsum, tsum_norm_sq_coherentSeriesCoeff_zero,
    ite_eq_right_iff.mpr fun h ↦ absurd h hz, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_one, Complex.ofReal_inj, ← sq]
  constructor
  · intro h
    have hN2 : N ^ 2 = ‖z‖ / Real.sinh ‖z‖ := by
      field_simp [hr_pos.ne', hsh_pos.ne'] at h ⊢
      linarith
    rw [← Real.sqrt_sq hN, hN2]
  · rintro rfl
    rw [Real.sq_sqrt (by positivity), div_mul_div_cancel₀ hsh_pos.ne', div_self hr_pos.ne']

private lemma sphericalKetWavefun_self_eq (m : ℕ) {θ : ℝ} (hθ : θ ∈ Icc 0 π) (φ : ℝ) :
    sphericalKetWavefun m (m : ℤ) θ φ =
      (Real.sqrt ((2 * (m : ℝ) + 1) / (4 * π * ((2 * m).factorial : ℝ))) : ℂ) *
        ((((2 * m).factorial : ℝ) / ((2 : ℝ) ^ m * (m.factorial : ℝ)) : ℝ) : ℂ) *
        ((-1 : ℂ) ^ m * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) * (Real.sin θ : ℂ) ^ m) := by
  have hm : |(m : ℤ)| ≤ (m : ℤ) := by simp
  rw [sphericalKetWavefun_of_abs_le hm, Real.assocLegendre_cos m (m : ℤ) hθ]
  simp only [Nat.cast_nonneg, ↓reduceIte, Int.natAbs_natCast, sub_self, Int.toNat_zero,
    Nat.factorial_zero, Nat.cast_one]
  have h2m : ((m : ℤ) + (m : ℤ)).toNat = 2 * m := by omega
  rw [h2m]
  have hdeg : (Polynomial.derivative^[m] (Polynomial.legendre m)).natDegree = 0 :=
    Nat.eq_zero_of_le_zero (by
      have h := Polynomial.natDegree_iterate_derivative (Polynomial.legendre m) m
      rwa [Polynomial.natDegree_legendre, Nat.sub_self] at h)
  have hderiv_self : (Polynomial.derivative^[m] (Polynomial.legendre m)).eval (Real.cos θ) =
      ((2 * m).factorial : ℝ) / ((2 : ℝ) ^ m * (m.factorial : ℝ)) := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.coeff_iterate_derivative, zero_add,
      Polynomial.eval_C, show (Polynomial.legendre m).coeff m =
        (Polynomial.legendre m).leadingCoeff by
        rw [Polynomial.leadingCoeff, Polynomial.natDegree_legendre],
      Polynomial.leadingCoeff_legendre_real, Nat.descFactorial_self,
      Nat.choose_eq_factorial_div_factorial (by omega : m ≤ 2 * m), show 2 * m - m = m by omega,
      nsmul_eq_mul,
      Nat.cast_div (by simpa [show 2 * m - m = m by omega] using
        Nat.factorial_mul_factorial_dvd_factorial (by omega : m ≤ 2 * m)) (by positivity),
      Nat.cast_mul]
    have hfm : (m.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [hfm, h2]
  rw [hderiv_self, show (2 * (m : ℝ) + 1) / (4 * π) * (1 / ((2 * m).factorial : ℝ)) =
    (2 * (m : ℝ) + 1) / (4 * π * ((2 * m).factorial : ℝ)) by ring, Int.cast_natCast]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_natCast]
  ring

/-- Closed-form angular wavefunction of the normalized $k = 0$ coherent state
$|z\rangle = \sqrt{\frac{|z|}{4\pi\sinh|z|}} e^{-\frac{z}{2} e^{i\phi}\sin\theta}$ for $z \ne 0$
and $\theta \in [0, \pi]$ (Equation (10)). -/
theorem coherentStateZeroWavefun_eq {z : ℂ} (hz : z ≠ 0) {θ : ℝ} (hθ : θ ∈ Icc 0 π) (φ : ℝ) :
    coherentStateZeroWavefun z θ φ =
      (Real.sqrt (‖z‖ / (4 * π * Real.sinh ‖z‖)) : ℂ) *
        Complex.exp (-(z / 2) * Complex.exp (Complex.I * (φ : ℂ)) * (Real.sin θ : ℂ)) := by
  have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsh_pos : 0 < Real.sinh ‖z‖ := sinh_pos_of_pos hr_pos
  rw [coherentStateZeroWavefun_def, coherentStateWavefun_def, normCoeffZero_of_ne_zero hr_pos.ne',
    ← (sectorIndexEquiv 0).tsum_eq]
  have hterm (m : ℕ) : coherentSeriesCoeff 0 z (sectorIndexEquiv 0 m) *
      sphericalKetWavefun (2 * 0 + (sectorIndexEquiv 0 m).1).toNat
        (sectorIndexEquiv 0 m).1 θ φ =
      ((1 / Real.sqrt (4 * π) : ℝ) : ℂ) *
        ((-(z / 2) * Complex.exp (Complex.I * (φ : ℂ)) * (Real.sin θ : ℂ)) ^ m /
          (m.factorial : ℂ)) := by
    have hm_idx : (2 * (0 : ℤ) + (sectorIndexEquiv 0 m).1).toNat = m := by
      rw [sectorIndexEquiv_apply_coe]; omega
    rw [coherentSeriesCoeff_zero_eq, hm_idx, sectorIndexEquiv_apply_coe, Nat.cast_zero, sub_zero,
      sphericalKetWavefun_self_eq m hθ φ]
    have hsqrt_rel : 1 / Real.sqrt ((2 * m + 1).factorial : ℝ) *
        Real.sqrt ((2 * (m : ℝ) + 1) / (4 * π * ((2 * m).factorial : ℝ))) *
        ((2 * m).factorial : ℝ) = 1 / Real.sqrt (4 * π) := by
      have hfac : ((2 * m + 1).factorial : ℝ) =
          (2 * (m : ℝ) + 1) * ((2 * m).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hA : 0 < 2 * (m : ℝ) + 1 := by positivity
      have hB : 0 < ((2 * m).factorial : ℝ) := by positivity
      have hP : 0 < 4 * π := by positivity
      rw [hfac, Real.sqrt_mul hA.le, Real.sqrt_div hA.le, Real.sqrt_mul hP.le]
      have hsA : Real.sqrt (2 * (m : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
      have hsB : Real.sqrt ((2 * m).factorial : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hB).ne'
      have hsP : Real.sqrt (4 * π) ≠ 0 := (Real.sqrt_pos.mpr hP).ne'
      field_simp [hsA, hsB, hsP]
      exact (Real.sq_sqrt hB.le).symm
    have hsqrt_c := congrArg (Complex.ofReal : ℝ → ℂ) hsqrt_rel
    have hexp_m : Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) =
        Complex.exp (Complex.I * (φ : ℂ)) ^ m := by
      rw [show Complex.I * (m : ℂ) * (φ : ℂ) = (m : ℂ) * (Complex.I * (φ : ℂ)) by ring,
        Complex.exp_nat_mul]
    rw [hexp_m]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_one,
      Complex.ofReal_ofNat, Complex.ofReal_natCast] at hsqrt_c ⊢
    have hrad_ne : (Real.sqrt ((2 * m + 1).factorial : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have h2_ne : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    have hfm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    calc z ^ m / (Real.sqrt ((2 * m + 1).factorial : ℝ) : ℂ) *
          ((Real.sqrt ((2 * (m : ℝ) + 1) / (4 * π * ((2 * m).factorial : ℝ))) : ℂ) *
            (((2 * m).factorial : ℂ) / ((2 : ℂ) ^ m * (m.factorial : ℂ))) *
            ((-1 : ℂ) ^ m * Complex.exp (Complex.I * (φ : ℂ)) ^ m * (Real.sin θ : ℂ) ^ m))
        = (1 / (Real.sqrt ((2 * m + 1).factorial : ℝ) : ℂ) *
            (Real.sqrt ((2 * (m : ℝ) + 1) / (4 * π * ((2 * m).factorial : ℝ))) : ℂ) *
            ((2 * m).factorial : ℂ)) *
          ((-(z / 2) * Complex.exp (Complex.I * (φ : ℂ)) * (Real.sin θ : ℂ)) ^ m /
            (m.factorial : ℂ)) := by
          rw [mul_pow, mul_pow, neg_eq_neg_one_mul (z / 2), mul_pow, div_pow]
          field_simp [hrad_ne, h2_ne, hfm_ne]
      _ = (1 / (Real.sqrt (4 * π) : ℂ)) *
          ((-(z / 2) * Complex.exp (Complex.I * (φ : ℂ)) * (Real.sin θ : ℂ)) ^ m /
            (m.factorial : ℂ)) := by rw [hsqrt_c]
  have hfun_eq : (fun m : ℕ ↦ coherentSeriesCoeff 0 z (sectorIndexEquiv 0 m) *
      sphericalKetWavefun (2 * 0 + (sectorIndexEquiv 0 m).1).toNat
        (sectorIndexEquiv 0 m).1 θ φ) =
      fun m : ℕ ↦ ((1 / Real.sqrt (4 * π) : ℝ) : ℂ) *
        ((-(z / 2) * Complex.exp (Complex.I * (φ : ℂ)) * (Real.sin θ : ℂ)) ^ m /
          (m.factorial : ℂ)) := funext hterm
  simp only [Nat.cast_zero]
  rw [hfun_eq, tsum_mul_left, ← funext_iff.mp NormedSpace.exp_eq_tsum_div _, ← Complex.exp_eq_exp_ℂ]
  have hn_comb : Real.sqrt (‖z‖ / Real.sinh ‖z‖) * (1 / Real.sqrt (4 * π)) =
      Real.sqrt (‖z‖ / (4 * π * Real.sinh ‖z‖)) := by
    rw [one_div, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    congr 1; ring
  have hn_c := congrArg (Complex.ofReal : ℝ → ℂ) hn_comb
  rw [Complex.ofReal_mul] at hn_c
  rw [← mul_assoc, hn_c]

/-- Square-integrability of the explicit closed-form $k = 0$ coherent-state wavefunction of
Equation (10) on `solidAngleMeasure`. -/
theorem memLp_coherentStateZeroExplicit (z : ℂ) :
    MemLp (fun p : ℝ × ℝ ↦
      (Real.sqrt (‖z‖ / (4 * π * Real.sinh ‖z‖)) : ℂ) *
        Complex.exp (-(z / 2) * Complex.exp (Complex.I * (p.2 : ℂ)) * (Real.sin p.1 : ℂ)))
      2 solidAngleMeasure := by
  have hcont : Continuous fun p : ℝ × ℝ ↦
      (Real.sqrt (‖z‖ / (4 * π * Real.sinh ‖z‖)) : ℂ) *
        Complex.exp (-(z / 2) * Complex.exp (Complex.I * (p.2 : ℂ)) * (Real.sin p.1 : ℂ)) := by
    fun_prop
  refine MemLp.of_bound hcont.aestronglyMeasurable
    (Real.sqrt (‖z‖ / (4 * π * Real.sinh ‖z‖)) * Real.exp (‖z‖ / 2)) ?_
  filter_upwards [ae_mem_box_solidAngleMeasure] with p _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp]
  gcongr
  calc (-(z / 2) * Complex.exp (Complex.I * (p.2 : ℂ)) * (Real.sin p.1 : ℂ)).re
      ≤ ‖-(z / 2) * Complex.exp (Complex.I * (p.2 : ℂ)) * (Real.sin p.1 : ℂ)‖ :=
        Complex.re_le_norm _
    _ = (‖z‖ / 2) * |Real.sin p.1| := by
        rw [norm_mul, norm_mul, norm_neg, norm_div, Complex.norm_ofNat,
          show Complex.I * (p.2 : ℂ) = (p.2 : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖z‖ / 2 := mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one p.1)

/-- Exact $L^2(\Omega)$ identification of `(coherentStateZero z : Lp ℂ 2 solidAngleMeasure)` with
the explicit closed-form wavefunction of Equation (10) for $z \ne 0$. -/
theorem toLp_coherentStateZeroExplicit {z : ℂ} (hz : z ≠ 0) :
    (memLp_coherentStateZeroExplicit z).toLp
        (fun p : ℝ × ℝ ↦
          (Real.sqrt (‖z‖ / (4 * π * Real.sinh ‖z‖)) : ℂ) *
            Complex.exp (-(z / 2) * Complex.exp (Complex.I * (p.2 : ℂ)) * (Real.sin p.1 : ℂ))) =
      (coherentStateZero z : Lp ℂ 2 solidAngleMeasure) := by
  rw [coherentStateZero_def, ← toLp_coherentStateCompactWavefun 0 (normCoeffZero ‖z‖) hz]
  refine MemLp.toLp_congr _ _ ?_
  filter_upwards [ae_mem_box_solidAngleMeasure] with p hp
  rw [← coherentStateWavefun_eq_compact 0 (normCoeffZero ‖z‖) hz hp.1 p.2,
    ← coherentStateZeroWavefun_def, coherentStateZeroWavefun_eq hz ⟨hp.1.1.le, hp.1.2.le⟩ p.2]

/-! ## Equation (11): Positive Definite Measure, Radial Moments, and Resolution of the Identity -/

/-- Strict positivity of the radial weight kernel $K(r) = \frac{\sinh r}{2\pi r} e^{-r}$ on
$[0, \infty)$ (Section 3, line 233). -/
theorem weightKernel_pos {r : ℝ} (hr : 0 ≤ r) : 0 < weightKernel r := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · rw [weightKernel_zero]; positivity
  · rw [weightKernel_of_ne_zero hpos.ne']
    have hsh : 0 < Real.sinh r := sinh_pos_of_pos hpos
    positivity

/-- Strict positivity of $K(|z|)$ for all $z \in \mathbb{C}$. -/
theorem weightKernel_norm_pos (z : ℂ) : 0 < weightKernel ‖z‖ :=
  weightKernel_pos (norm_nonneg z)

private lemma measurable_weightKernel : Measurable weightKernel := by
  have heq : weightKernel = fun r : ℝ ↦
      if r = 0 then 1 / (2 * π) else Real.sinh r / (2 * π * r) * Real.exp (-r) :=
    funext weightKernel_def
  rw [heq]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

private lemma measurable_normCoeffZero : Measurable normCoeffZero := by
  have heq : normCoeffZero = fun r : ℝ ↦ if r = 0 then 1 else Real.sqrt (r / Real.sinh r) :=
    funext normCoeffZero_def
  rw [heq]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

private lemma polarCoord_symm_eq_mul_exp (r φ : ℝ) :
    Complex.polarCoord.symm (r, φ) = (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
  rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-- Polar-coordinate integration formula for `radialComplexMeasure K` (Section 3, line 219). -/
theorem integral_radialComplexMeasure_eq_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℝ → ℝ} (hKm : Measurable K) (hK : ∀ r : ℝ, 0 ≤ r → 0 ≤ K r) {F : ℂ → E}
    (hF : Integrable F (radialComplexMeasure K)) :
    ∫ z : ℂ, F z ∂radialComplexMeasure K =
      ∫ r in Ioi (0 : ℝ),
        r • (K r • ∫ φ in (0 : ℝ)..(2 * π), F ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) := by
  have hKnn : Measurable fun z : ℂ ↦ Real.toNNReal (K ‖z‖) :=
    (hKm.comp continuous_norm.measurable).real_toNNReal
  have hdens : (fun z : ℂ ↦ ENNReal.ofReal (K ‖z‖)) =
      fun z ↦ ((Real.toNNReal (K ‖z‖) : ℝ≥0) : ℝ≥0∞) := rfl
  rw [radialComplexMeasure_def, hdens] at hF ⊢
  have hF_vol : Integrable (fun z : ℂ ↦ K ‖z‖ • F z) volume := by
    have h1 := (integrable_withDensity_iff_integrable_coe_smul hKnn).mp hF
    refine h1.congr (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [Real.coe_toNNReal _ (hK ‖z‖ (norm_nonneg z))]
  rw [integral_withDensity_eq_integral_toReal_smul hKnn.coe_nnreal_ennreal
      (ae_of_all _ fun _ ↦ ENNReal.coe_lt_top)]
  have hcongr : (fun z : ℂ ↦ ((Real.toNNReal (K ‖z‖) : ℝ≥0∞).toReal) • F z) =
      fun z ↦ K ‖z‖ • F z := by
    ext z; simp [Real.coe_toNNReal _ (hK ‖z‖ (norm_nonneg z))]
  rw [hcongr, hF_vol.integral_eq_integral_circleMap 0]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hcm (φ : ℝ) : circleMap (0 : ℂ) r φ = (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
    simp [circleMap]
  have hnorm (φ : ℝ) : ‖(r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  simp_rw [hcm, hnorm, intervalIntegral.integral_smul]
  congr 2
  have hper : Function.Periodic (fun φ : ℝ ↦ F ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))
      (2 * π) := fun φ ↦ by
    have hexp_per : Complex.exp (((φ + 2 * π : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((φ : ℂ) * Complex.I) := by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      have h2pi : Complex.exp (((2 * π : ℝ) : ℂ) * Complex.I) = 1 := by
        push_cast; exact Complex.exp_two_pi_mul_I
      rw [h2pi, mul_one]
    change F ((r : ℂ) * Complex.exp (((φ + 2 * π : ℝ) : ℂ) * Complex.I)) =
      F ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
    rw [hexp_per]
  simpa [show (-π) + 2 * π = π by ring, zero_add] using hper.intervalIntegral_add_eq (-π) 0

private lemma lintegral_radialComplexMeasure_eq_polar {K : ℝ → ℝ} (hKm : Measurable K)
    {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z : ℂ, g z ∂radialComplexMeasure K =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * ENNReal.ofReal (K r) *
        ∫⁻ φ in Ioo (0 : ℝ) (2 * π), g ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) := by
  have hdm : Measurable fun z : ℂ ↦ ENNReal.ofReal (K ‖z‖) :=
    (hKm.comp continuous_norm.measurable).ennreal_ofReal
  rw [radialComplexMeasure_def, lintegral_withDensity_eq_lintegral_mul _ hdm hg,
    ← Complex.lintegral_comp_polarCoord_symm]
  have hmeas : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 •
      ((fun z : ℂ ↦ ENNReal.ofReal (K ‖z‖)) * g) (Complex.polarCoord.symm p) := by
    have hpc : Measurable (Complex.polarCoord.symm : ℝ × ℝ → ℂ) := by
      have heq_pc : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
          fun p : ℝ × ℝ ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) :=
        funext fun p ↦ polarCoord_symm_eq_mul_exp p.1 p.2
      rw [heq_pc]; fun_prop
    exact (continuous_fst.measurable.ennreal_ofReal).mul
      ((hdm.mul hg).comp hpc)
  have htgt : _root_.polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  rw [htgt, show volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) =
      (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-π) π)) by
      rw [Measure.volume_eq_prod, Measure.prod_restrict],
    lintegral_prod _ hmeas.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  have hnorm (φ : ℝ) : ‖(r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  have heq : (fun φ : ℝ ↦ ENNReal.ofReal r •
      ((fun z : ℂ ↦ ENNReal.ofReal (K ‖z‖)) * g) (Complex.polarCoord.symm (r, φ))) =
      fun φ : ℝ ↦ (ENNReal.ofReal r * ENNReal.ofReal (K r)) *
        g ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) := by
    ext φ
    simp only [Pi.mul_apply, smul_eq_mul, polarCoord_symm_eq_mul_exp, hnorm, mul_assoc]
  have hg_meas : Measurable fun φ : ℝ ↦ g ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) :=
    hg.comp (by fun_prop)
  rw [heq, lintegral_const_mul (ENNReal.ofReal r * ENNReal.ofReal (K r)) hg_meas]
  congr 1
  refine setLIntegral_Ioo_neg_pi_pi_eq_zero_two_pi fun φ ↦ ?_
  have hexp_per : Complex.exp (((φ + 2 * π : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((φ : ℂ) * Complex.I) := by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    have h2pi : Complex.exp (((2 * π : ℝ) : ℂ) * Complex.I) = 1 := by
      push_cast; exact Complex.exp_two_pi_mul_I
    rw [h2pi, mul_one]
  change g ((r : ℂ) * Complex.exp (((φ + 2 * π : ℝ) : ℂ) * Complex.I)) =
    g ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
  rw [hexp_per]

/-- Exact radial moment identity
$\frac{2\pi}{(2m + 1)!} \int_0^\infty r^{2m + 1} N^2(r) K(r)\,dr = 1$ for every $m \in \mathbb{N}$
(Equation (11), Section 3, lines 228–233). -/
theorem radial_moment_weightKernel (m : ℕ) :
    2 * π / ((2 * m + 1).factorial : ℝ) *
      ∫ r in Ioi (0 : ℝ), r ^ (2 * m + 1) * normCoeffZero r ^ 2 * weightKernel r = 1 := by
  have hcongr : ∀ r ∈ Ioi (0 : ℝ),
      r ^ (2 * m + 1) * normCoeffZero r ^ 2 * weightKernel r =
        (1 / (2 * π)) * (r ^ ((2 * m + 1 : ℕ) : ℝ) * Real.exp (-r ^ (1 : ℝ))) := by
    intro r (hr : 0 < r)
    have hsh : 0 < Real.sinh r := sinh_pos_of_pos hr
    rw [normCoeffZero_of_ne_zero hr.ne', weightKernel_of_ne_zero hr.ne',
      Real.sq_sqrt (by positivity), Real.rpow_natCast, Real.rpow_one]
    field_simp [hr.ne', hsh.ne', Real.pi_ne_zero]
  have hq : (-1 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_rpow_mul_exp_neg_rpow zero_lt_one hq,
    div_one, div_one, one_mul, Real.Gamma_nat_eq_factorial (2 * m + 1)]
  have hfac : ((2 * m + 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero, hfac]

private lemma integrableOn_radial_moment_weightKernel (m : ℕ) :
    IntegrableOn (fun r : ℝ ↦ r ^ (2 * m + 1) * normCoeffZero r ^ 2 * weightKernel r)
      (Ioi (0 : ℝ)) volume := by
  have hconv : IntegrableOn
      (fun x : ℝ ↦ 1 / (2 * π) * (Real.exp (-x) * x ^ (2 * (m : ℝ) + 2 - 1))) (Ioi 0) volume :=
    (Real.GammaIntegral_convergent (s := (2 * m + 2 : ℝ)) (by positivity)).const_mul (1 / (2 * π))
  refine hconv.congr_fun (fun r (hr : 0 < r) ↦ ?_) measurableSet_Ioi
  dsimp only
  have hsh : 0 < Real.sinh r := sinh_pos_of_pos hr
  rw [normCoeffZero_of_ne_zero hr.ne', weightKernel_of_ne_zero hr.ne',
    Real.sq_sqrt (by positivity),
    show (2 * (m : ℝ) + 2 - 1 : ℝ) = ((2 * m + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast]
  field_simp [hr.ne', hsh.ne', Real.pi_ne_zero]

private lemma inner_coherentStateZero_series (ψ : coherentSubspace 0) (z : ℂ) :
    HasSum (fun m : ℕ ↦ (normCoeffZero ‖z‖ : ℂ) *
      (star z ^ m / (Real.sqrt ((2 * m + 1).factorial : ℝ) : ℂ) *
        ⟪sectorBasis 0 (sectorIndexEquiv 0 m), ψ⟫_ℂ))
      ⟪coherentStateZero z, ψ⟫_ℂ := by
  have hparseval := (sectorIndexEquiv 0).hasSum_iff.mpr
    ((sectorHilbertBasis 0).hasSum_inner_mul_inner (coherentStateZero z) ψ)
  simp only [sectorHilbertBasis_apply, Function.comp_def] at hparseval
  refine hparseval.congr_fun fun m ↦ ?_
  rw [← inner_conj_symm (coherentStateZero z), starRingEnd_apply, coherentStateZero_def,
    inner_sectorBasis_coherentStateKet 0 (normCoeffZero ‖z‖) (Or.inr rfl),
    coherentSeriesCoeff_zero_eq, star_mul, star_div₀, star_pow, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_ofReal]
  ring

private lemma factorial_le_sqrt_two_mul_add_one_factorial (m : ℕ) :
    (m.factorial : ℝ) ≤ Real.sqrt ((2 * m + 1).factorial : ℝ) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hc := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
  rw [show 2 * m - m = m by omega] at hc
  have hsq : m.factorial * m.factorial ≤ (2 * m).factorial := by
    calc m.factorial * m.factorial = 1 * m.factorial * m.factorial := by ring
      _ ≤ (2 * m).choose m * m.factorial * m.factorial :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_pos (by omega)))
      _ = (2 * m).factorial := hc
  simpa [sq] using (Nat.cast_le (α := ℝ)).mpr (hsq.trans (Nat.factorial_le (by omega)))

private lemma measurable_inner_coherentStateZero (ψ : coherentSubspace 0) :
    Measurable (fun z : ℂ ↦ ⟪coherentStateZero z, ψ⟫_ℂ) := by
  have hm_N : Measurable (fun z : ℂ ↦ (normCoeffZero ‖z‖ : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (measurable_normCoeffZero.comp continuous_norm.measurable)
  have hcont_S : Continuous (fun z : ℂ ↦ ∑' m : ℕ,
      star z ^ m / (Real.sqrt ((2 * m + 1).factorial : ℝ) : ℂ) *
        ⟪sectorBasis 0 (sectorIndexEquiv 0 m), ψ⟫_ℂ) := by
    rw [continuous_iff_continuousAt]
    intro z₀
    let R : ℝ := ‖z₀‖ + 1
    refine (continuousOn_tsum (u := fun m : ℕ ↦ R ^ m / (m.factorial : ℝ) * ‖ψ‖)
      (fun m ↦ (by fun_prop : Continuous fun z : ℂ ↦
        star z ^ m / (Real.sqrt ((2 * m + 1).factorial : ℝ) : ℂ) *
          ⟪sectorBasis 0 (sectorIndexEquiv 0 m), ψ⟫_ℂ).continuousOn)
      ((Real.summable_pow_div_factorial R).mul_right ‖ψ‖) fun m z hz ↦ ?_).continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
    rw [norm_mul, norm_div, norm_pow, norm_star, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hzR : ‖z‖ ≤ R := by
      have h1 : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
      have h2 : ‖z‖ - ‖z₀‖ ≤ ‖z - z₀‖ := norm_sub_norm_le z z₀
      linarith
    have hcs : ‖⟪sectorBasis 0 (sectorIndexEquiv 0 m), ψ⟫_ℂ‖ ≤ ‖ψ‖ := by
      calc ‖⟪sectorBasis 0 (sectorIndexEquiv 0 m), ψ⟫_ℂ‖
          ≤ ‖sectorBasis 0 (sectorIndexEquiv 0 m)‖ * ‖ψ‖ := norm_inner_le_norm _ _
        _ = ‖ψ‖ := by rw [(orthonormal_sectorBasis 0).1 _, one_mul]
    have hfac := factorial_le_sqrt_two_mul_add_one_factorial m
    have _hfm : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    have hbound : ‖z‖ ^ m / Real.sqrt ((2 * m + 1).factorial : ℝ) *
          ‖⟪sectorBasis 0 (sectorIndexEquiv 0 m), ψ⟫_ℂ‖
        ≤ R ^ m / (m.factorial : ℝ) * ‖ψ‖ := by gcongr
    exact hbound
  have heq : (fun z : ℂ ↦ ⟪coherentStateZero z, ψ⟫_ℂ) =
      fun z : ℂ ↦ (normCoeffZero ‖z‖ : ℂ) * ∑' m : ℕ,
        star z ^ m / (Real.sqrt ((2 * m + 1).factorial : ℝ) : ℂ) *
          ⟪sectorBasis 0 (sectorIndexEquiv 0 m), ψ⟫_ℂ := by
    ext z
    rw [← tsum_mul_left, (inner_coherentStateZero_series ψ z).tsum_eq]
  rw [heq]
  exact hm_N.mul hcont_S.measurable

private lemma continuous_circle_inner_coherentStateZero (ψ : coherentSubspace 0) {r : ℝ}
    (hr : 0 < r) :
    Continuous (fun φ : ℝ ↦
      ⟪coherentStateZero ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)), ψ⟫_ℂ) := by
  have hnorm_z (φ : ℝ) : ‖(r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  have heq : (fun φ : ℝ ↦
      ⟪coherentStateZero ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)), ψ⟫_ℂ) =
      fun φ : ℝ ↦ (normCoeffZero r : ℂ) * ∑' m : ℕ,
        star ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) ^ m /
          (Real.sqrt ((2 * m + 1).factorial : ℝ) : ℂ) *
          ⟪sectorBasis 0 (sectorIndexEquiv 0 m), ψ⟫_ℂ := by
    ext φ
    rw [← (inner_coherentStateZero_series ψ _).tsum_eq, hnorm_z, ← tsum_mul_left]
  rw [heq]
  refine continuous_const.mul
    (continuous_tsum (fun m ↦ by fun_prop)
      ((Real.summable_pow_div_factorial r).mul_right ‖ψ‖) fun m φ ↦ ?_)
  rw [norm_mul, norm_div, norm_pow, norm_star, hnorm_z, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hcs : ‖⟪sectorBasis 0 (sectorIndexEquiv 0 m), ψ⟫_ℂ‖ ≤ ‖ψ‖ := by
    calc ‖⟪sectorBasis 0 (sectorIndexEquiv 0 m), ψ⟫_ℂ‖
        ≤ ‖sectorBasis 0 (sectorIndexEquiv 0 m)‖ * ‖ψ‖ := norm_inner_le_norm _ _
      _ = ‖ψ‖ := by rw [(orthonormal_sectorBasis 0).1 _, one_mul]
  have hfac := factorial_le_sqrt_two_mul_add_one_factorial m
  have _hfm : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  calc r ^ m / Real.sqrt ((2 * m + 1).factorial : ℝ) *
        ‖⟪sectorBasis 0 (sectorIndexEquiv 0 m), ψ⟫_ℂ‖
      ≤ r ^ m / (m.factorial : ℝ) * ‖ψ‖ := by gcongr

private lemma intervalIntegral_exp_sub_mul_I (m n : ℕ) :
    ∫ φ in (0 : ℝ)..(2 * π), Complex.exp ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I * (φ : ℂ)) =
      if m = n then (2 * π : ℂ) else 0 := by
  by_cases h : m = n
  · subst h
    simp [intervalIntegral.integral_const, Complex.real_smul]
  · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h]
    have hc : ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I) ≠ 0 := by
      refine mul_ne_zero ?_ Complex.I_ne_zero
      exact Int.cast_ne_zero.mpr (sub_ne_zero.mpr (by exact_mod_cast h))
    rw [integral_exp_mul_complex hc]
    have h2pi :
        Complex.exp ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I * ((2 * π : ℝ) : ℂ)) = 1 := by
      rw [show ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I * ((2 * π : ℝ) : ℂ)) =
        (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (2 * (π : ℂ) * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I _
    rw [h2pi, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]

private lemma angular_integral_coherentStateZero (ψ χ : coherentSubspace 0) {r : ℝ} (hr : 0 < r) :
    ∫ φ in (0 : ℝ)..(2 * π),
        ⟪ψ, coherentStateZero ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))⟫_ℂ *
          ⟪coherentStateZero ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)), χ⟫_ℂ =
      (2 * π : ℂ) * ((normCoeffZero r ^ 2 : ℝ) : ℂ) *
        ∑' m : ℕ, (⟪ψ, sectorBasis 0 (sectorIndexEquiv 0 m)⟫_ℂ *
          ⟪sectorBasis 0 (sectorIndexEquiv 0 m), χ⟫_ℂ) *
          (((r ^ (2 * m) / ((2 * m + 1).factorial : ℝ) : ℝ) : ℂ)) := by
  let a : ℕ → ℂ := fun m ↦ ⟪ψ, sectorBasis 0 (sectorIndexEquiv 0 m)⟫_ℂ
  let b : ℕ → ℂ := fun m ↦ ⟪sectorBasis 0 (sectorIndexEquiv 0 m), χ⟫_ℂ
  have hnorm_z (φ : ℝ) : ‖(r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  have hstar_z (φ : ℝ) : star ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) =
      (r : ℂ) * Complex.exp (-((φ : ℂ) * Complex.I)) := by
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I, mul_neg, mul_comm]
  have hterm_psi (φ : ℝ) :
      ⟪ψ, coherentStateZero ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))⟫_ℂ =
        (normCoeffZero r : ℂ) * ∑' m : ℕ,
          a m * (((r : ℂ) ^ m / (Real.sqrt ((2 * m + 1).factorial : ℝ) : ℂ)) *
            Complex.exp ((m : ℂ) * Complex.I * (φ : ℂ))) := by
    have h1 := Complex.conjCLE.toContinuousLinearMap.hasSum
      (inner_coherentStateZero_series ψ ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))
    have hL : (Complex.conjCLE.toContinuousLinearMap)
        ⟪coherentStateZero ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)), ψ⟫_ℂ =
        ⟪ψ, coherentStateZero ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))⟫_ℂ :=
      inner_conj_symm _ _
    rw [← hL, ← h1.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    change (starRingEnd ℂ) ((normCoeffZero ‖(r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ : ℂ) *
      (star ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) ^ m /
        (Real.sqrt ((2 * m + 1).factorial : ℝ) : ℂ) *
        ⟪sectorBasis 0 (sectorIndexEquiv 0 m), ψ⟫_ℂ)) = _
    rw [hnorm_z, map_mul, map_mul, map_div₀, map_pow, ← Complex.star_def, star_star,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal, inner_conj_symm, mul_pow,
      ← Complex.exp_nat_mul]
    simp only [a]; ring_nf
  have hterm_chi (φ : ℝ) :
      ⟪coherentStateZero ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)), χ⟫_ℂ =
        (normCoeffZero r : ℂ) * ∑' n : ℕ,
          b n * (((r : ℂ) ^ n / (Real.sqrt ((2 * n + 1).factorial : ℝ) : ℂ)) *
            Complex.exp (-(n : ℂ) * Complex.I * (φ : ℂ))) := by
    rw [← (inner_coherentStateZero_series χ _).tsum_eq, hnorm_z, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [hstar_z, mul_pow, ← Complex.exp_nat_mul]
    simp only [b]; ring_nf
  have ha_le (m : ℕ) : ‖a m‖ ≤ ‖ψ‖ := by
    calc ‖a m‖ ≤ ‖ψ‖ * ‖sectorBasis 0 (sectorIndexEquiv 0 m)‖ := norm_inner_le_norm _ _
      _ = ‖ψ‖ := by rw [(orthonormal_sectorBasis 0).1 _, mul_one]
  have hb_le (n : ℕ) : ‖b n‖ ≤ ‖χ‖ := by
    calc ‖b n‖ ≤ ‖sectorBasis 0 (sectorIndexEquiv 0 n)‖ * ‖χ‖ := norm_inner_le_norm _ _
      _ = ‖χ‖ := by rw [(orthonormal_sectorBasis 0).1 _, one_mul]
  have hfac_le := factorial_le_sqrt_two_mul_add_one_factorial
  have hnorm_a_term (m : ℕ) (φ : ℝ) :
      ‖a m * (((r : ℂ) ^ m / (Real.sqrt ((2 * m + 1).factorial : ℝ) : ℂ)) *
        Complex.exp ((m : ℂ) * Complex.I * (φ : ℂ)))‖ ≤
        ‖ψ‖ * (r ^ m / (m.factorial : ℝ)) := by
    have _hfm : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      show (m : ℂ) * Complex.I * (φ : ℂ) = (((m : ℝ) * φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    have ha := ha_le m; have hf := hfac_le m
    gcongr
  have hnorm_b_term (n : ℕ) (φ : ℝ) :
      ‖b n * (((r : ℂ) ^ n / (Real.sqrt ((2 * n + 1).factorial : ℝ) : ℂ)) *
        Complex.exp (-(n : ℂ) * Complex.I * (φ : ℂ)))‖ ≤
        ‖χ‖ * (r ^ n / (n.factorial : ℝ)) := by
    have _hfn : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      show -(n : ℂ) * Complex.I * (φ : ℂ) = ((-(n : ℝ) * φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    have hb := hb_le n; have hf := hfac_le n
    gcongr
  let F_m : ℕ → ℝ → ℂ := fun m φ ↦
    a m * (((r : ℂ) ^ m / (Real.sqrt ((2 * m + 1).factorial : ℝ) : ℂ)) *
      Complex.exp ((m : ℂ) * Complex.I * (φ : ℂ))) *
    (∑' n : ℕ, b n * (((r : ℂ) ^ n / (Real.sqrt ((2 * n + 1).factorial : ℝ) : ℂ)) *
      Complex.exp (-(n : ℂ) * Complex.I * (φ : ℂ))))
  have hsum_b_bound (φ : ℝ) :
      ‖∑' n : ℕ, b n * (((r : ℂ) ^ n / (Real.sqrt ((2 * n + 1).factorial : ℝ) : ℂ)) *
        Complex.exp (-(n : ℂ) * Complex.I * (φ : ℂ)))‖ ≤ ‖χ‖ * Real.exp r := by
    calc ‖∑' n : ℕ, _‖
        ≤ ∑' n : ℕ, ‖b n * (((r : ℂ) ^ n / (Real.sqrt ((2 * n + 1).factorial : ℝ) : ℂ)) *
            Complex.exp (-(n : ℂ) * Complex.I * (φ : ℂ)))‖ :=
          norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
            (fun n ↦ hnorm_b_term n φ) ((Real.summable_pow_div_factorial r).mul_left ‖χ‖))
      _ ≤ ∑' n : ℕ, ‖χ‖ * (r ^ n / (n.factorial : ℝ)) :=
          Summable.tsum_le_tsum (fun n ↦ hnorm_b_term n φ)
            (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hnorm_b_term n φ)
              ((Real.summable_pow_div_factorial r).mul_left ‖χ‖))
            ((Real.summable_pow_div_factorial r).mul_left ‖χ‖)
      _ = ‖χ‖ * Real.exp r := by
          rw [tsum_mul_left, ← funext_iff.mp NormedSpace.exp_eq_tsum_div r, ← Real.exp_eq_exp_ℝ]
  have hcont_b : Continuous fun φ : ℝ ↦
      ∑' n : ℕ, b n * (((r : ℂ) ^ n / (Real.sqrt ((2 * n + 1).factorial : ℝ) : ℂ)) *
        Complex.exp (-(n : ℂ) * Complex.I * (φ : ℂ))) :=
    continuous_tsum (fun n ↦ by fun_prop) ((Real.summable_pow_div_factorial r).mul_left ‖χ‖)
      hnorm_b_term
  have hprod_eq (φ : ℝ) :
      ⟪ψ, coherentStateZero ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))⟫_ℂ *
        ⟪coherentStateZero ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)), χ⟫_ℂ =
        ((normCoeffZero r ^ 2 : ℝ) : ℂ) * ∑' m : ℕ, F_m m φ := by
    rw [hterm_psi, hterm_chi, Complex.ofReal_pow, sq]
    simp only [F_m, tsum_mul_right]
    ring
  simp_rw [hprod_eq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
  have hcont_Fm (m : ℕ) : Continuous (F_m m) :=
    (by fun_prop : Continuous fun φ : ℝ ↦ a m *
      (((r : ℂ) ^ m / (Real.sqrt ((2 * m + 1).factorial : ℝ) : ℂ)) *
        Complex.exp ((m : ℂ) * Complex.I * (φ : ℂ)))).mul hcont_b
  rw [setIntegral_tsum_of_norm_le measurableSet_Ioc
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) hcont_Fm
    (((Real.summable_pow_div_factorial r).mul_left ‖ψ‖).mul_right (‖χ‖ * Real.exp r))
    (fun m φ _ ↦ by
      rw [norm_mul]
      exact mul_le_mul (hnorm_a_term m φ) (hsum_b_bound φ) (norm_nonneg _) (by positivity))]
  have hinner (m : ℕ) : ∫ φ in Ioc (0 : ℝ) (2 * π), F_m m φ =
      (2 * π : ℂ) * (a m * b m * (((r ^ (2 * m) / ((2 * m + 1).factorial : ℝ) : ℝ) : ℂ))) := by
    have hFm (φ : ℝ) : F_m m φ = ∑' n : ℕ,
        (a m * b n * ((r : ℂ) ^ m * (r : ℂ) ^ n /
          ((Real.sqrt ((2 * m + 1).factorial : ℝ) : ℂ) *
            (Real.sqrt ((2 * n + 1).factorial : ℝ) : ℂ)))) *
          Complex.exp ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I * (φ : ℂ)) := by
      simp only [F_m, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [show ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I * (φ : ℂ)) =
        (m : ℂ) * Complex.I * (φ : ℂ) + (-(n : ℂ) * Complex.I * (φ : ℂ)) by push_cast; ring,
        Complex.exp_add]
      ring
    simp_rw [hFm]
    rw [setIntegral_tsum_of_norm_le measurableSet_Ioc
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      (fun n ↦ by fun_prop)
      (((Real.summable_pow_div_factorial r).mul_left ‖χ‖).mul_left
        (‖ψ‖ * (r ^ m / (m.factorial : ℝ))))
      (fun n φ _ ↦ by
        have heq : (a m * b n * ((r : ℂ) ^ m * (r : ℂ) ^ n /
            ((Real.sqrt ((2 * m + 1).factorial : ℝ) : ℂ) *
              (Real.sqrt ((2 * n + 1).factorial : ℝ) : ℂ)))) *
            Complex.exp ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I * (φ : ℂ)) =
            (a m * (((r : ℂ) ^ m / (Real.sqrt ((2 * m + 1).factorial : ℝ) : ℂ)) *
              Complex.exp ((m : ℂ) * Complex.I * (φ : ℂ)))) *
            (b n * (((r : ℂ) ^ n / (Real.sqrt ((2 * n + 1).factorial : ℝ) : ℂ)) *
              Complex.exp (-(n : ℂ) * Complex.I * (φ : ℂ)))) := by
          rw [show ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I * (φ : ℂ)) =
            (m : ℂ) * Complex.I * (φ : ℂ) + (-(n : ℂ) * Complex.I * (φ : ℂ)) by push_cast; ring,
            Complex.exp_add]
          ring
        rw [heq, norm_mul]
        exact mul_le_mul (hnorm_a_term m φ) (hnorm_b_term n φ) (norm_nonneg _) (by positivity))]
    have hterm_int (n : ℕ) :
        ∫ φ in Ioc (0 : ℝ) (2 * π),
          (a m * b n * ((r : ℂ) ^ m * (r : ℂ) ^ n /
            ((Real.sqrt ((2 * m + 1).factorial : ℝ) : ℂ) *
              (Real.sqrt ((2 * n + 1).factorial : ℝ) : ℂ)))) *
            Complex.exp ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I * (φ : ℂ)) =
          if n = m then
            (2 * π : ℂ) * (a m * b m * (((r ^ (2 * m) / ((2 * m + 1).factorial : ℝ) : ℝ) : ℂ)))
          else 0 := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π),
        intervalIntegral_exp_sub_mul_I]
      by_cases hnm : n = m
      · subst hnm
        simp only [↓reduceIte]
        have hsq_c : (Real.sqrt ((2 * n + 1).factorial : ℝ) : ℂ) *
            (Real.sqrt ((2 * n + 1).factorial : ℝ) : ℂ) = ((2 * n + 1).factorial : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]
        rw [hsq_c, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast, two_mul,
          pow_add]
        ring
      · have hmn : m ≠ n := Ne.symm hnm
        simp [hnm, hmn]
    simp_rw [hterm_int]
    exact tsum_ite_eq m _
  simp_rw [hinner, tsum_mul_left]
  ring

/-- Bargmann–Segal $L^2$ isometry: for every $\psi \in \mathcal{H}_0$, the coherent-state overlap
$z \mapsto \langle z \mid \psi\rangle$ belongs to $L^2(\mathbb{C}, d\mu(|z|))$ with exact
squared $L^2$-norm $\|\psi\|^2$ (Section 3, Equation (11)). -/
theorem memLp_inner_coherentStateZero (ψ : coherentSubspace 0) :
    MemLp (fun z : ℂ ↦ ⟪coherentStateZero z, ψ⟫_ℂ) 2 coherentMeasure := by
  have hm := measurable_inner_coherentStateZero ψ
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  refine ⟨((hm.norm).pow_const 2).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, coherentMeasure_def]
  have hm_sq : Measurable fun z : ℂ ↦ ‖‖⟪coherentStateZero z, ψ⟫_ℂ‖ ^ 2‖ₑ :=
    ((hm.norm).pow_const 2).eNorm
  rw [lintegral_radialComplexMeasure_eq_polar measurable_weightKernel hm_sq]
  have hinner (r : ℝ) (hr : 0 < r) :
      ∫⁻ φ in Ioo (0 : ℝ) (2 * π),
          ‖‖⟪coherentStateZero ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)), ψ⟫_ℂ‖ ^ 2‖ₑ =
        ENNReal.ofReal (2 * π * normCoeffZero r ^ 2 *
          ∑' m : ℕ, ‖⟪sectorBasis 0 (sectorIndexEquiv 0 m), ψ⟫_ℂ‖ ^ 2 *
            (r ^ (2 * m) / ((2 * m + 1).factorial : ℝ))) := by
    have hcont_phi : Continuous fun φ : ℝ ↦
        ‖⟪coherentStateZero ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)), ψ⟫_ℂ‖ ^ 2 :=
      ((continuous_circle_inner_coherentStateZero ψ hr).norm).pow 2
    have hint_phi : IntegrableOn (fun φ : ℝ ↦
        ‖⟪coherentStateZero ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)), ψ⟫_ℂ‖ ^ 2)
        (Ioo (0 : ℝ) (2 * π)) volume :=
      (hcont_phi.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have heq_enorm : (fun φ : ℝ ↦
        ‖‖⟪coherentStateZero ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)), ψ⟫_ℂ‖ ^ 2‖ₑ) =
        fun φ : ℝ ↦ ENNReal.ofReal
          (‖⟪coherentStateZero ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)), ψ⟫_ℂ‖ ^ 2) := by
      ext φ; rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
    rw [heq_enorm, ← ofReal_integral_eq_lintegral_ofReal hint_phi (ae_of_all _ fun _ ↦ sq_nonneg _),
      setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
    congr 1
    have hang := congrArg Complex.re (angular_integral_coherentStateZero ψ ψ hr)
    have hL : (∫ φ in (0 : ℝ)..(2 * π),
        ⟪ψ, coherentStateZero ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))⟫_ℂ *
          ⟪coherentStateZero ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)), ψ⟫_ℂ).re =
        ∫ φ in (0 : ℝ)..(2 * π),
          ‖⟪coherentStateZero ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)), ψ⟫_ℂ‖ ^ 2 := by
      have hre : (fun φ : ℝ ↦
          ⟪ψ, coherentStateZero ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))⟫_ℂ *
            ⟪coherentStateZero ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)), ψ⟫_ℂ) =
          fun φ : ℝ ↦
            ((‖⟪coherentStateZero ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)), ψ⟫_ℂ‖ ^ 2
              : ℝ) : ℂ) := by
        ext φ
        rw [← inner_conj_symm ψ, RCLike.conj_mul, Complex.ofReal_pow]; rfl
      rw [hre, intervalIntegral.integral_ofReal, Complex.ofReal_re]
    have hR : ((2 * π : ℂ) * ((normCoeffZero r ^ 2 : ℝ) : ℂ) *
        ∑' m : ℕ, (⟪ψ, sectorBasis 0 (sectorIndexEquiv 0 m)⟫_ℂ *
          ⟪sectorBasis 0 (sectorIndexEquiv 0 m), ψ⟫_ℂ) *
          (((r ^ (2 * m) / ((2 * m + 1).factorial : ℝ) : ℝ) : ℂ))).re =
        2 * π * normCoeffZero r ^ 2 *
          ∑' m : ℕ, ‖⟪sectorBasis 0 (sectorIndexEquiv 0 m), ψ⟫_ℂ‖ ^ 2 *
            (r ^ (2 * m) / ((2 * m + 1).factorial : ℝ)) := by
      have hterm : (fun m : ℕ ↦ (⟪ψ, sectorBasis 0 (sectorIndexEquiv 0 m)⟫_ℂ *
          ⟪sectorBasis 0 (sectorIndexEquiv 0 m), ψ⟫_ℂ) *
          (((r ^ (2 * m) / ((2 * m + 1).factorial : ℝ) : ℝ) : ℂ))) =
          fun m ↦ ((‖⟪sectorBasis 0 (sectorIndexEquiv 0 m), ψ⟫_ℂ‖ ^ 2 *
            (r ^ (2 * m) / ((2 * m + 1).factorial : ℝ)) : ℝ) : ℂ) := by
        ext m
        rw [← inner_conj_symm ψ, RCLike.conj_mul, Complex.ofReal_mul, Complex.ofReal_pow]; rfl
      rw [hterm, ← Complex.ofReal_tsum, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [← hL, hang, hR]
  have hcongr_r : ∀ r ∈ Ioi (0 : ℝ),
      ENNReal.ofReal r * ENNReal.ofReal (weightKernel r) *
        (∫⁻ φ in Ioo (0 : ℝ) (2 * π),
          ‖‖⟪coherentStateZero ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)), ψ⟫_ℂ‖ ^ 2‖ₑ) =
        ∑' m : ℕ, ENNReal.ofReal (‖⟪sectorBasis 0 (sectorIndexEquiv 0 m), ψ⟫_ℂ‖ ^ 2 *
          (2 * π / ((2 * m + 1).factorial : ℝ) *
            (r ^ (2 * m + 1) * normCoeffZero r ^ 2 * weightKernel r))) := by
    intro r (hr : 0 < r)
    rw [hinner r hr]
    have hK_nn : 0 ≤ weightKernel r := (weightKernel_pos hr.le).le
    have hsum_term : Summable fun m : ℕ ↦
        ‖⟪sectorBasis 0 (sectorIndexEquiv 0 m), ψ⟫_ℂ‖ ^ 2 *
          (r ^ (2 * m) / ((2 * m + 1).factorial : ℝ)) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
        ((Real.summable_pow_div_factorial (r ^ 2)).mul_left (‖ψ‖ ^ 2))
      have hcs : ‖⟪sectorBasis 0 (sectorIndexEquiv 0 m), ψ⟫_ℂ‖ ≤ ‖ψ‖ := by
        calc ‖⟪sectorBasis 0 (sectorIndexEquiv 0 m), ψ⟫_ℂ‖
            ≤ ‖sectorBasis 0 (sectorIndexEquiv 0 m)‖ * ‖ψ‖ := norm_inner_le_norm _ _
          _ = ‖ψ‖ := by rw [(orthonormal_sectorBasis 0).1 _, one_mul]
      have hfac : (m.factorial : ℝ) ≤ ((2 * m + 1).factorial : ℝ) :=
        Nat.cast_le.mpr (Nat.factorial_le (by omega))
      have _hfm : (0 : ℝ) < (m.factorial : ℝ) := by positivity
      calc ‖⟪sectorBasis 0 (sectorIndexEquiv 0 m), ψ⟫_ℂ‖ ^ 2 *
            (r ^ (2 * m) / ((2 * m + 1).factorial : ℝ))
          ≤ ‖ψ‖ ^ 2 * (r ^ (2 * m) / (m.factorial : ℝ)) := by gcongr
        _ = ‖ψ‖ ^ 2 * ((r ^ 2) ^ m / (m.factorial : ℝ)) := by rw [← pow_mul]
    rw [← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (mul_nonneg hr.le hK_nn),
      ← mul_assoc (r * weightKernel r), ← tsum_mul_left,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsum_term.mul_left _)]
    refine tsum_congr fun m ↦ congrArg ENNReal.ofReal ?_
    rw [pow_succ]; ring
  have hm_term (m : ℕ) : AEMeasurable (fun r : ℝ ↦
      ENNReal.ofReal (‖⟪sectorBasis 0 (sectorIndexEquiv 0 m), ψ⟫_ℂ‖ ^ 2 *
        (2 * π / ((2 * m + 1).factorial : ℝ) *
          (r ^ (2 * m + 1) * normCoeffZero r ^ 2 * weightKernel r))))
      (volume.restrict (Ioi (0 : ℝ))) := by
    have hm1 : Measurable fun r : ℝ ↦
        ‖⟪sectorBasis 0 (sectorIndexEquiv 0 m), ψ⟫_ℂ‖ ^ 2 *
          (2 * π / ((2 * m + 1).factorial : ℝ) *
            (r ^ (2 * m + 1) * normCoeffZero r ^ 2 * weightKernel r)) :=
      measurable_const.mul (measurable_const.mul
        (((measurable_id.pow_const _).mul (measurable_normCoeffZero.pow_const 2)).mul
          measurable_weightKernel))
    exact hm1.ennreal_ofReal.aemeasurable
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr_r, lintegral_tsum hm_term]
  have hterm_lint (m : ℕ) :
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (‖⟪sectorBasis 0 (sectorIndexEquiv 0 m), ψ⟫_ℂ‖ ^ 2 *
          (2 * π / ((2 * m + 1).factorial : ℝ) *
            (r ^ (2 * m + 1) * normCoeffZero r ^ 2 * weightKernel r))) =
        ENNReal.ofReal (‖⟪sectorBasis 0 (sectorIndexEquiv 0 m), ψ⟫_ℂ‖ ^ 2) := by
    have hint_m : IntegrableOn (fun r : ℝ ↦
        ‖⟪sectorBasis 0 (sectorIndexEquiv 0 m), ψ⟫_ℂ‖ ^ 2 *
          (2 * π / ((2 * m + 1).factorial : ℝ) *
            (r ^ (2 * m + 1) * normCoeffZero r ^ 2 * weightKernel r))) (Ioi (0 : ℝ)) volume :=
      ((integrableOn_radial_moment_weightKernel m).const_mul _).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_m
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) ↦ by
          have hK := (weightKernel_pos hr.le).le
          positivity),
      integral_const_mul, integral_const_mul, radial_moment_weightKernel m, mul_one]
  simp_rw [hterm_lint]
  have hparseval_norm : Summable fun m : ℕ ↦ ‖⟪sectorBasis 0 (sectorIndexEquiv 0 m), ψ⟫_ℂ‖ ^ 2 := by
    have h := (sectorIndexEquiv 0).summable_iff.mpr
      ((sectorHilbertBasis 0).hasSum_inner_mul_inner ψ ψ).summable
    have hre := Complex.reCLM.summable h
    refine hre.congr fun m ↦ ?_
    change (⟪ψ, sectorHilbertBasis 0 (sectorIndexEquiv 0 m)⟫_ℂ *
      ⟪sectorHilbertBasis 0 (sectorIndexEquiv 0 m), ψ⟫_ℂ).re = _
    rw [sectorHilbertBasis_apply, ← inner_conj_symm ψ, RCLike.conj_mul]
    change (((‖⟪sectorBasis 0 (sectorIndexEquiv 0 m), ψ⟫_ℂ‖ : ℂ) ^ 2).re) = _
    rw [ ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hparseval_norm]
  exact ENNReal.ofReal_lt_top

/-- Integrability of the coherent-state matrix element
$z \mapsto \langle \psi \mid z\rangle \langle z \mid \chi\rangle$ with respect to `coherentMeasure`
for all $\psi, \chi \in \mathcal{H}_0$ (Equation (11)). -/
theorem integrable_inner_mul_inner_coherentStateZero (ψ χ : coherentSubspace 0) :
    Integrable (fun z : ℂ ↦ ⟪ψ, coherentStateZero z⟫_ℂ * ⟪coherentStateZero z, χ⟫_ℂ)
      coherentMeasure := by
  have h1 : MemLp (fun z : ℂ ↦ ⟪ψ, coherentStateZero z⟫_ℂ) 2 coherentMeasure := by
    have h := (memLp_inner_coherentStateZero ψ).continuousLinearMap_comp
      (Complex.conjCLE.toContinuousLinearMap)
    refine h.ae_eq (ae_of_all _ fun z ↦ ?_)
    exact inner_conj_symm ψ (coherentStateZero z)
  exact h1.integrable_mul (memLp_inner_coherentStateZero χ)

/-- Weak resolution of the identity on all of $\mathcal{H}_0$:
$$
  \int_{\mathbb{C}} \langle\psi\mid z\rangle\langle z\mid\chi\rangle\,d\mu(|z|)
  = 2\pi \sum_{m = 0}^\infty \frac{\langle\psi\mid m, m\rangle\langle m, m\mid\chi\rangle}{(2m+1)!}
    \int_0^\infty r^{2m+1} N^2(r) K(r)\,dr
  = \langle\psi\mid\chi\rangle
$$
for all $\psi, \chi \in \mathcal{H}_0$ (Equation (11), Section 3, lines 225–233). -/
theorem resolution_of_identity_coherentSubspaceZero (ψ χ : coherentSubspace 0) :
    ∫ z : ℂ, ⟪ψ, coherentStateZero z⟫_ℂ * ⟪coherentStateZero z, χ⟫_ℂ ∂coherentMeasure =
      (2 * π : ℂ) * ∑' m : ℕ,
        (⟪ψ, sectorBasis 0 (sectorIndexEquiv 0 m)⟫_ℂ *
          ⟪sectorBasis 0 (sectorIndexEquiv 0 m), χ⟫_ℂ) /
          ((2 * m + 1).factorial : ℂ) *
          ((∫ r in Ioi (0 : ℝ),
            r ^ (2 * m + 1) * normCoeffZero r ^ 2 * weightKernel r : ℝ) : ℂ) ∧
    ∫ z : ℂ, ⟪ψ, coherentStateZero z⟫_ℂ * ⟪coherentStateZero z, χ⟫_ℂ ∂coherentMeasure =
      ⟪ψ, χ⟫_ℂ := by
  have h1 : ∫ z : ℂ, ⟪ψ, coherentStateZero z⟫_ℂ * ⟪coherentStateZero z, χ⟫_ℂ ∂coherentMeasure =
      (2 * π : ℂ) * ∑' m : ℕ,
        (⟪ψ, sectorBasis 0 (sectorIndexEquiv 0 m)⟫_ℂ *
          ⟪sectorBasis 0 (sectorIndexEquiv 0 m), χ⟫_ℂ) /
          ((2 * m + 1).factorial : ℂ) *
          ((∫ r in Ioi (0 : ℝ),
            r ^ (2 * m + 1) * normCoeffZero r ^ 2 * weightKernel r : ℝ) : ℂ) := by
    have hint_rad : Integrable (fun z : ℂ ↦
        ⟪ψ, coherentStateZero z⟫_ℂ * ⟪coherentStateZero z, χ⟫_ℂ)
        (radialComplexMeasure weightKernel) := by
      rw [← coherentMeasure_def]
      exact integrable_inner_mul_inner_coherentStateZero ψ χ
    rw [coherentMeasure_def, integral_radialComplexMeasure_eq_polar measurable_weightKernel
      (fun r hr ↦ (weightKernel_pos hr).le) hint_rad]
    have hcongr_r : ∀ r ∈ Ioi (0 : ℝ),
        r • (weightKernel r • ∫ φ in (0 : ℝ)..(2 * π),
          ⟪ψ, coherentStateZero ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))⟫_ℂ *
            ⟪coherentStateZero ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)), χ⟫_ℂ) =
        ∑' m : ℕ, (2 * π : ℂ) *
          ((⟪ψ, sectorBasis 0 (sectorIndexEquiv 0 m)⟫_ℂ *
            ⟪sectorBasis 0 (sectorIndexEquiv 0 m), χ⟫_ℂ) / ((2 * m + 1).factorial : ℂ)) *
          ((r ^ (2 * m + 1) * normCoeffZero r ^ 2 * weightKernel r : ℝ) : ℂ) := by
      intro r (hr : 0 < r)
      rw [angular_integral_coherentStateZero ψ χ hr, Complex.real_smul, Complex.real_smul,
        ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
        Complex.ofReal_natCast, pow_succ]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr_r]
    let g : ℕ → ℝ → ℂ := fun m r ↦ (2 * π : ℂ) *
      ((⟪ψ, sectorBasis 0 (sectorIndexEquiv 0 m)⟫_ℂ *
        ⟪sectorBasis 0 (sectorIndexEquiv 0 m), χ⟫_ℂ) / ((2 * m + 1).factorial : ℂ)) *
      ((r ^ (2 * m + 1) * normCoeffZero r ^ 2 * weightKernel r : ℝ) : ℂ)
    have hgm (m : ℕ) : AEStronglyMeasurable (g m) (volume.restrict (Ioi (0 : ℝ))) :=
      (Measurable.mul measurable_const (Complex.continuous_ofReal.measurable.comp
        (((measurable_id.pow_const _).mul (measurable_normCoeffZero.pow_const 2)).mul
          measurable_weightKernel))).aestronglyMeasurable
    have hlint_m (m : ℕ) : ∫⁻ r in Ioi (0 : ℝ), ‖g m r‖ₑ =
        ENNReal.ofReal (‖⟪ψ, sectorBasis 0 (sectorIndexEquiv 0 m)⟫_ℂ‖ *
          ‖⟪sectorBasis 0 (sectorIndexEquiv 0 m), χ⟫_ℂ‖) := by
      have heq : ∀ r ∈ Ioi (0 : ℝ), ‖g m r‖ₑ = ENNReal.ofReal
          (‖⟪ψ, sectorBasis 0 (sectorIndexEquiv 0 m)⟫_ℂ‖ *
            ‖⟪sectorBasis 0 (sectorIndexEquiv 0 m), χ⟫_ℂ‖ *
            (2 * π / ((2 * m + 1).factorial : ℝ) *
              (r ^ (2 * m + 1) * normCoeffZero r ^ 2 * weightKernel r))) := fun r (hr : 0 < r) ↦ by
        have hK := (weightKernel_pos hr.le).le
        rw [← ofReal_norm]
        congr 1
        simp only [g, norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_real,
          Complex.norm_natCast, Real.norm_of_nonneg Real.pi_pos.le,
          Real.norm_of_nonneg (by positivity : 0 ≤ r ^ (2 * m + 1) * normCoeffZero r ^ 2 *
            weightKernel r)]
        ring
      rw [setLIntegral_congr_fun measurableSet_Ioi heq,
        ← ofReal_integral_eq_lintegral_ofReal
          (((integrableOn_radial_moment_weightKernel m).const_mul _).const_mul _)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) ↦ by
            have hK := (weightKernel_pos hr.le).le; positivity),
        integral_const_mul, integral_const_mul, radial_moment_weightKernel m, mul_one]
    have hfin_sum : (∑' m : ℕ, ∫⁻ r in Ioi (0 : ℝ), ‖g m r‖ₑ) ≠ ⊤ := by
      simp_rw [hlint_m]
      have hcs_sum : Summable fun m : ℕ ↦
          ‖⟪ψ, sectorBasis 0 (sectorIndexEquiv 0 m)⟫_ℂ‖ *
            ‖⟪sectorBasis 0 (sectorIndexEquiv 0 m), χ⟫_ℂ‖ := by
        have hp : Summable fun m : ℕ ↦ ‖⟪ψ, sectorBasis 0 (sectorIndexEquiv 0 m)⟫_ℂ‖ ^ 2 := by
          have h := Complex.reCLM.summable ((sectorIndexEquiv 0).summable_iff.mpr
            ((sectorHilbertBasis 0).hasSum_inner_mul_inner ψ ψ).summable)
          refine h.congr fun m ↦ ?_
          change (⟪ψ, sectorHilbertBasis 0 (sectorIndexEquiv 0 m)⟫_ℂ *
            ⟪sectorHilbertBasis 0 (sectorIndexEquiv 0 m), ψ⟫_ℂ).re = _
          rw [sectorHilbertBasis_apply, ← inner_conj_symm ψ, RCLike.conj_mul]
          change (((‖⟪sectorBasis 0 (sectorIndexEquiv 0 m), ψ⟫_ℂ‖ : ℂ) ^ 2).re) = _
          rw [← Complex.ofReal_pow, Complex.ofReal_re,
            norm_inner_symm (sectorBasis 0 (sectorIndexEquiv 0 m)) ψ, inner_conj_symm]
        have hq : Summable fun m : ℕ ↦ ‖⟪sectorBasis 0 (sectorIndexEquiv 0 m), χ⟫_ℂ‖ ^ 2 := by
          have h := Complex.reCLM.summable ((sectorIndexEquiv 0).summable_iff.mpr
            ((sectorHilbertBasis 0).hasSum_inner_mul_inner χ χ).summable)
          refine h.congr fun m ↦ ?_
          change (⟪χ, sectorHilbertBasis 0 (sectorIndexEquiv 0 m)⟫_ℂ *
            ⟪sectorHilbertBasis 0 (sectorIndexEquiv 0 m), χ⟫_ℂ).re = _
          rw [sectorHilbertBasis_apply, ← inner_conj_symm χ, RCLike.conj_mul]
          change (((‖⟪sectorBasis 0 (sectorIndexEquiv 0 m), χ⟫_ℂ‖ : ℂ) ^ 2).re) = _
          rw [← Complex.ofReal_pow, Complex.ofReal_re]
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
          ((hp.add hq).mul_left (1 / 2))
        nlinarith [sq_nonneg (‖⟪ψ, sectorBasis 0 (sectorIndexEquiv 0 m)⟫_ℂ‖ -
          ‖⟪sectorBasis 0 (sectorIndexEquiv 0 m), χ⟫_ℂ‖)]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hcs_sum]
      exact ENNReal.ofReal_ne_top
    rw [MeasureTheory.integral_tsum hgm hfin_sum, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    change ∫ r in Ioi (0 : ℝ), (2 * π : ℂ) *
        ((⟪ψ, sectorBasis 0 (sectorIndexEquiv 0 m)⟫_ℂ *
          ⟪sectorBasis 0 (sectorIndexEquiv 0 m), χ⟫_ℂ) / ((2 * m + 1).factorial : ℂ)) *
        Complex.ofRealCLM (r ^ (2 * m + 1) * normCoeffZero r ^ 2 * weightKernel r) = _
    rw [integral_const_mul,
      ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM
        (integrableOn_radial_moment_weightKernel m)]
    simp only [Complex.ofRealCLM_apply]
    ring
  refine ⟨h1, ?_⟩
  rw [h1, ← tsum_mul_left]
  have hterm (m : ℕ) :
      (2 * π : ℂ) * ((⟪ψ, sectorBasis 0 (sectorIndexEquiv 0 m)⟫_ℂ *
        ⟪sectorBasis 0 (sectorIndexEquiv 0 m), χ⟫_ℂ) / ((2 * m + 1).factorial : ℂ) *
        ((∫ r in Ioi (0 : ℝ), r ^ (2 * m + 1) * normCoeffZero r ^ 2 * weightKernel r : ℝ) : ℂ)) =
        ⟪ψ, sectorBasis 0 (sectorIndexEquiv 0 m)⟫_ℂ *
          ⟪sectorBasis 0 (sectorIndexEquiv 0 m), χ⟫_ℂ := by
    have hmom := congrArg (Complex.ofReal : ℝ → ℂ) (radial_moment_weightKernel m)
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.ofReal_natCast, Complex.ofReal_one] at hmom
    calc _ = (⟪ψ, sectorBasis 0 (sectorIndexEquiv 0 m)⟫_ℂ *
          ⟪sectorBasis 0 (sectorIndexEquiv 0 m), χ⟫_ℂ) *
          (2 * (π : ℂ) / ((2 * m + 1).factorial : ℂ) *
            ((∫ r in Ioi (0 : ℝ),
              r ^ (2 * m + 1) * normCoeffZero r ^ 2 * weightKernel r : ℝ) : ℂ)) := by ring
      _ = _ := by rw [hmom, mul_one]
  simp_rw [hterm]
  have hparseval := (sectorIndexEquiv 0).hasSum_iff.mpr
    ((sectorHilbertBasis 0).hasSum_inner_mul_inner ψ χ)
  simp only [Function.comp_def, sectorHilbertBasis_apply] at hparseval
  exact hparseval.tsum_eq

/-! ## Non-Vacuity Checks -/

/-- Non-vanishing of the normalized $k = 0$ coherent state $|z\rangle$ for all
$z \in \mathbb{C}$. -/
theorem coherentStateZero_ne_zero (z : ℂ) : coherentStateZero z ≠ 0 := by
  intro h
  have h1 := norm_coherentStateZero z
  rw [h, norm_zero] at h1
  norm_num at h1

/-- Explicit evaluation of the $k = 0$ coherent-state wavefunction at $z = 1$, $\theta = \pi / 2$,
$\phi = 0$: $|1\rangle(\pi / 2, 0) = \sqrt{\frac{1}{4\pi\sinh 1}} e^{-1/2}$. -/
theorem coherentStateZeroWavefun_one_pi_div_two_zero :
    coherentStateZeroWavefun 1 (π / 2) 0 =
      (Real.sqrt (1 / (4 * π * Real.sinh 1)) : ℂ) * Complex.exp (-(1 / 2 : ℂ)) := by
  rw [coherentStateZeroWavefun_eq one_ne_zero ⟨by positivity, by linarith [Real.pi_pos]⟩ 0]
  simp [Real.sin_pi_div_two]

end Papers.arxiv_1404_5110
