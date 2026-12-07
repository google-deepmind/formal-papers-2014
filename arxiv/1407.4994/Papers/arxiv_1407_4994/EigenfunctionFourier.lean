module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kıraç, "On the asymptotically
   simplicity of periodic eigenvalues and Titchmarsh's formula", arXiv:1407.4994 (v2),
   https://arxiv.org/abs/1407.4994. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1407_4994.Defs

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Fourier.AbsolutelyContinuous
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Eigenfunction Fourier Expansions and Spectral Separation (`arXiv:1407.4994v2`)

This module develops the unified signed-frequency `N : ℤ` (`N ≠ 0`) Fourier theory for normalized
twisted Hill eigenfunctions `(y, y')` on `[0, a]`, covering inner-product algebra, Parseval's
identity, orthogonality, non-resonant spectral separation Eq. (1.9), the spectral moment
identity Eq. (2.1), and the potential multiplication series Eq. (2.2), under standard Lean
axioms.

## Main declarations

- `innerOn_conj_symm`, `norm_innerOn_sq_le`, `norm_innerOn_le`, `isTwistedHillEigenpairOn_conj`,
  `innerOn_mul_conj_eq_zero`, `innerOn_halfModeOn_sub_two_mul`, `norm_eigenCoeff_le_one`,
  `hasSum_sq_eigenCoeff`: inner-product algebra, orthogonality, and Parseval identity.
- `abs_eigDiff_ge`, `abs_eigDiff_sub_ge`, `eigDiff_sub_ne_zero`,
  `abs_eigDiff_zero_lt_eigDiff_sub`, `norm_div_eigDiff_sub_le`: spectral separation bounds.
- `eigDiff_mul_eigenCoeff`: integration-by-parts spectral moment identity Eq. (2.1).
- `summable_norm_eigenCoeff`, `hasSum_eigenCoeff_mul_halfModeOn`,
  `innerOn_potential_mul_eq_tsum`: coefficient summability and Eq. (2.2).

## Source correspondence

- `main.tex` (`arXiv:1407.4994v2`): Sections 1–2 (Eq. (1.9),
  Eq. (2.1), Eq. (2.2)).
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate Real Topology

namespace Papers.arxiv_1407_4994

/-! ### 1. Inner Product Algebra, Orthogonality, and Parseval Identity -/

section InnerAndParseval

private lemma intervalIntegrable_star {a b : ℝ} {f : ℝ → ℂ}
    (hf : IntervalIntegrable f volume a b) : IntervalIntegrable (fun x ↦ star (f x)) volume a b :=
  ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp hf.1,
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hf.2⟩

private lemma intervalIntegral_star_eq (a b : ℝ) (f : ℝ → ℂ) :
    (∫ x in a..b, star (f x)) = star (∫ x in a..b, f x) := by
  by_cases hf : IntervalIntegrable f volume a b
  · exact Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hf
  · have hsf : ¬ IntervalIntegrable (fun x ↦ star (f x)) volume a b := fun hs ↦ hf <| by
      have heq : f = fun x ↦ Complex.conjCLE (star (f x)) := funext fun x ↦ by simp
      exact heq ▸ intervalIntegrable_star hs
    rw [intervalIntegral.integral_undef hf, intervalIntegral.integral_undef hsf, star_zero]

/-- Embedding a real interval-integrable potential `q` into `ℂ` preserves interval
integrability. -/
theorem intervalIntegrable_ofReal_pot {q : ℝ → ℝ} {a b : ℝ}
    (hq : IntervalIntegrable q volume a b) : IntervalIntegrable (fun x ↦ (q x : ℂ)) volume a b :=
  ⟨Complex.ofRealCLM.integrable_comp hq.1, Complex.ofRealCLM.integrable_comp hq.2⟩

/-- Conjugate symmetry of `innerOn`. -/
theorem innerOn_conj_symm (a : ℝ) (f g : ℝ → ℂ) : innerOn a g f = star (innerOn a f g) := by
  rw [innerOn_def, innerOn_def, star_mul, star_inv₀, mul_comm,
    show star (a : ℂ) = (a : ℂ) by rw [Complex.star_def, Complex.conj_ofReal],
    ← intervalIntegral_star_eq]
  congr 1; exact intervalIntegral.integral_congr fun x _ ↦ by rw [star_mul, star_star, mul_comm]

/-- Left scalar multiplication for `innerOn`. -/
theorem innerOn_const_mul_left (a : ℝ) (c : ℂ) (f g : ℝ → ℂ) :
    innerOn a (fun x ↦ c * f x) g = c * innerOn a f g := by
  rw [innerOn_def, innerOn_def, show (fun x ↦ c * f x * star (g x)) =
    fun x ↦ c * (f x * star (g x)) by ext x; ring, intervalIntegral.integral_const_mul]; ring

/-- Right conjugate-linear scalar multiplication for `innerOn`. -/
theorem innerOn_const_mul_right (a : ℝ) (c : ℂ) (f g : ℝ → ℂ) :
    innerOn a f (fun x ↦ c * g x) = star c * innerOn a f g := by
  rw [innerOn_conj_symm, innerOn_const_mul_left, star_mul, ← innerOn_conj_symm, mul_comm]

/-- Left additivity of `innerOn` for interval-integrable products. -/
theorem innerOn_add_left {a : ℝ} {f₁ f₂ g : ℝ → ℂ}
    (h₁ : IntervalIntegrable (fun x ↦ f₁ x * star (g x)) volume 0 a)
    (h₂ : IntervalIntegrable (fun x ↦ f₂ x * star (g x)) volume 0 a) :
    innerOn a (fun x ↦ f₁ x + f₂ x) g = innerOn a f₁ g + innerOn a f₂ g := by
  simp only [innerOn_def, add_mul, intervalIntegral.integral_add h₁ h₂, mul_add]

/-- Left subtraction for `innerOn` on interval-integrable products. -/
theorem innerOn_sub_left {a : ℝ} {f₁ f₂ g : ℝ → ℂ}
    (h₁ : IntervalIntegrable (fun x ↦ f₁ x * star (g x)) volume 0 a)
    (h₂ : IntervalIntegrable (fun x ↦ f₂ x * star (g x)) volume 0 a) :
    innerOn a (fun x ↦ f₁ x - f₂ x) g = innerOn a f₁ g - innerOn a f₂ g := by
  simp only [innerOn_def, sub_mul, intervalIntegral.integral_sub h₁ h₂, mul_sub]

/-- Right additivity of `innerOn` for interval-integrable products. -/
theorem innerOn_add_right {a : ℝ} {f g₁ g₂ : ℝ → ℂ}
    (h₁ : IntervalIntegrable (fun x ↦ f x * star (g₁ x)) volume 0 a)
    (h₂ : IntervalIntegrable (fun x ↦ f x * star (g₂ x)) volume 0 a) :
    innerOn a f (fun x ↦ g₁ x + g₂ x) = innerOn a f g₁ + innerOn a f g₂ := by
  rw [innerOn_conj_symm, innerOn_add_left, star_add, ← innerOn_conj_symm, ← innerOn_conj_symm]
  · exact (intervalIntegrable_star h₁).congr fun x _ ↦ by simp [star_mul]
  · exact (intervalIntegrable_star h₂).congr fun x _ ↦ by simp [star_mul]

/-- Right subtraction for `innerOn` on interval-integrable products. -/
theorem innerOn_sub_right {a : ℝ} {f g₁ g₂ : ℝ → ℂ}
    (h₁ : IntervalIntegrable (fun x ↦ f x * star (g₁ x)) volume 0 a)
    (h₂ : IntervalIntegrable (fun x ↦ f x * star (g₂ x)) volume 0 a) :
    innerOn a f (fun x ↦ g₁ x - g₂ x) = innerOn a f g₁ - innerOn a f g₂ := by
  rw [innerOn_conj_symm, innerOn_sub_left, star_sub, ← innerOn_conj_symm, ← innerOn_conj_symm]
  · exact (intervalIntegrable_star h₁).congr fun x _ ↦ by simp [star_mul]
  · exact (intervalIntegrable_star h₂).congr fun x _ ↦ by simp [star_mul]

/-- Left zero for `innerOn`. -/
@[simp]
theorem innerOn_zero_left (a : ℝ) (g : ℝ → ℂ) : innerOn a (fun _ ↦ 0) g = 0 := by
  simp [innerOn_def]

/-- Right zero for `innerOn`. -/
@[simp]
theorem innerOn_zero_right (a : ℝ) (f : ℝ → ℂ) : innerOn a f (fun _ ↦ 0) = 0 := by
  simp [innerOn_def]

/-- Real representation of `innerOn a f f`. -/
theorem innerOn_self_eq_real (a : ℝ) (f : ℝ → ℂ) :
    innerOn a f f = ((a⁻¹ * ∫ x in (0 : ℝ)..a, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
  rw [innerOn_def, show (fun x : ℝ ↦ f x * star (f x)) = fun x : ℝ ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ) by
    ext x; rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow],
    intervalIntegral.integral_ofReal]
  push_cast; rfl

/-- Real part of `innerOn a f f` equals the normalized `L²` integral. -/
theorem innerOn_self_re (a : ℝ) (f : ℝ → ℂ) :
    (innerOn a f f).re = a⁻¹ * ∫ x in (0 : ℝ)..a, ‖f x‖ ^ 2 := by
  rw [innerOn_self_eq_real, Complex.ofReal_re]

/-- Nonnegativity of `(innerOn a f f).re` when `0 ≤ a`. -/
theorem innerOn_self_nonneg {a : ℝ} (ha : 0 ≤ a) (f : ℝ → ℂ) : 0 ≤ (innerOn a f f).re := by
  rw [innerOn_self_re]
  exact mul_nonneg (inv_nonneg.mpr ha) (intervalIntegral.integral_nonneg ha fun _ _ ↦ sq_nonneg _)

/-- Cauchy–Schwarz inequality for `innerOn` on functions continuous on `[0, a]`. -/
theorem norm_innerOn_sq_le {a : ℝ} (ha : 0 < a) {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 a)) (hg : ContinuousOn g (Icc 0 a)) :
    ‖innerOn a f g‖ ^ 2 ≤ (innerOn a f f).re * (innerOn a g g).re := by
  have hf_lp : MemLp (fun x ↦ ‖f x‖) 2 (volume.restrict (Ioc 0 a)) :=
    (hf.norm.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self).mono_exponent le_top
  have hg_lp : MemLp (fun x ↦ ‖g x‖) 2 (volume.restrict (Ioc 0 a)) :=
    (hg.norm.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self).mono_exponent le_top
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf_lp hg_lp
  have hle : ‖innerOn a f g‖ ≤ a⁻¹ * ∫ x in Ioc 0 a, ‖f x‖ * ‖g x‖ := by
    rw [innerOn_def, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le,
      ← intervalIntegral.integral_of_le ha.le]
    refine mul_le_mul_of_nonneg_left
      ((intervalIntegral.norm_integral_le_integral_norm ha.le).trans_eq
        (intervalIntegral.integral_congr fun x _ ↦ by rw [norm_mul, norm_star]))
      (inv_nonneg.mpr ha.le)
  have hsq : ‖innerOn a f g‖ ^ 2 ≤ a⁻¹ ^ 2 * (∫ x in Ioc 0 a, ‖f x‖ * ‖g x‖) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [innerOn_self_re, innerOn_self_re, intervalIntegral.integral_of_le ha.le,
    intervalIntegral.integral_of_le ha.le]
  exact hsq.trans ((mul_le_mul_of_nonneg_left hcs (sq_nonneg a⁻¹)).trans_eq (by ring))

/-- Square-root form of Cauchy–Schwarz for `innerOn` on continuous functions on `[0, a]`. -/
theorem norm_innerOn_le {a : ℝ} (ha : 0 < a) {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 a)) (hg : ContinuousOn g (Icc 0 a)) :
    ‖innerOn a f g‖ ≤ Real.sqrt (innerOn a f f).re * Real.sqrt (innerOn a g g).re := by
  have h := Real.sqrt_le_sqrt (norm_innerOn_sq_le ha hf hg)
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (innerOn_self_nonneg ha.le f)] at h

/-- Complex conjugation preserves `[0, a]` twisted Hill eigenpairs at a real eigenvalue `lam`,
conjugating the Floquet multiplier `ε` to `star ε`. -/
theorem isTwistedHillEigenpairOn_conj {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    {lam : ℝ} {ε : ℂ} {y y' : ℝ → ℂ}
    (h : IsTwistedHillEigenpairOn a q (lam : ℂ) ε y y') :
    IsTwistedHillEigenpairOn a q (lam : ℂ) (star ε)
      (fun x ↦ star (y x)) (fun x ↦ star (y' x)) := by
  rw [isTwistedHillEigenpairOn_iff_scaled ha] at h ⊢
  simpa [Complex.star_def, Complex.conj_ofReal] using h.conj_complex

/-- Orthogonality without conjugation for `[0, a]` twisted eigenpairs at distinct real
eigenvalues with `ε₁ * ε₂ = 1`: `innerOn a y₁ (fun x ↦ star (y₂ x)) = 0`. -/
theorem innerOn_mul_conj_eq_zero {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) {lam₁ lam₂ : ℝ} {ε₁ ε₂ : ℂ}
    {y₁ y₁' y₂ y₂' : ℝ → ℂ}
    (hy₁ : IsTwistedHillEigenpairOn a q (lam₁ : ℂ) ε₁ y₁ y₁')
    (hy₂ : IsTwistedHillEigenpairOn a q (lam₂ : ℂ) ε₂ y₂ y₂') (hne : lam₁ ≠ lam₂)
    (hε : ε₁ * ε₂ = 1) : innerOn a y₁ (fun x ↦ star (y₂ x)) = 0 :=
  isTwistedHillEigenpairOn_integral_mul_star_eq_zero ha hq hy₁
    (isTwistedHillEigenpairOn_conj ha hy₂) hne (by simpa [star_star] using hε)

private lemma fourier_sub_zero (a : ℝ) (k : ℤ) (x : ℝ) :
    fourier k (x : AddCircle (a - 0)) = fourier k (x : AddCircle a) := by
  rw [fourier_coe_apply, fourier_coe_apply, sub_zero]

private lemma norm_fourier_coe (T : ℝ) (k : ℤ) (x : ℝ) : ‖fourier k (x : AddCircle T)‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

/-- Orthonormality of the shifted half-integer modes `halfModeOn a (N - 2 * k)`. -/
theorem innerOn_halfModeOn_sub_two_mul {a : ℝ} (ha : 0 < a) (N k₁ k₂ : ℤ) :
    innerOn a (halfModeOn a (N - 2 * k₁)) (halfModeOn a (N - 2 * k₂)) =
      if k₁ = k₂ then 1 else 0 := by
  rw [innerOn_def]
  have hprod : (fun x : ℝ ↦ halfModeOn a (N - 2 * k₁) x * star (halfModeOn a (N - 2 * k₂) x)) =
      fun x : ℝ ↦ fourier (k₂ - k₁) (x : AddCircle (a - 0)) := by
    ext x; rw [← halfModeOn_neg, ← halfModeOn_add,
      show N - 2 * k₁ + -(N - 2 * k₂) = 2 * (k₂ - k₁) by ring,
      halfModeOn_two_mul_eq_fourier ha.ne', fourier_sub_zero]
  have hfc := TauCeti.fourierCoeffOn_fourier (a := (0 : ℝ)) (b := a) ha (k₂ - k₁) 0
  rw [fourierCoeffOn_eq_integral] at hfc
  simp only [sub_zero, neg_zero, fourier_zero, one_smul, one_div, Complex.real_smul,
    Complex.ofReal_inv, Pi.single_apply] at hfc
  rw [hprod, hfc]
  by_cases h : k₁ = k₂
  · subst h; simp
  · have h0 : k₂ - k₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h); simp [h, h0.symm]

/-- Self-inner product of any half-mode `halfModeOn a M` on `[0, a]` equals `1`. -/
@[simp]
theorem innerOn_halfModeOn_self {a : ℝ} (ha : 0 < a) (M : ℤ) :
    innerOn a (halfModeOn a M) (halfModeOn a M) = 1 := by
  simpa using innerOn_halfModeOn_sub_two_mul ha M 0 0

/-- Orthogonality of `halfModeOn a N` and `halfModeOn a (-N)` for `N ≠ 0`. -/
theorem innerOn_halfModeOn_neg_eq_zero {a : ℝ} (ha : 0 < a) {N : ℤ} (hN : N ≠ 0) :
    innerOn a (halfModeOn a N) (halfModeOn a (-N)) = 0 := by
  have h := innerOn_halfModeOn_sub_two_mul ha N 0 N
  simp only [mul_zero, sub_zero, show N - 2 * N = -N by ring] at h
  split_ifs at h with h0
  · exact absurd h0.symm hN
  · exact h

/-- Negating the mode index maps `k = 0` to `k = N` (`v` coefficient). -/
@[simp]
theorem eigenCoeff_neg_zero (a : ℝ) (y : ℝ → ℂ) (N : ℤ) :
    eigenCoeff a y (-N) 0 = eigenCoeff a y N N := by
  rw [eigenCoeff_def, eigenCoeff_def, show (-N : ℤ) - 2 * 0 = N - 2 * N by ring]

/-- Negating the mode index maps `k = -N` to `k = 0` (`u` coefficient). -/
@[simp]
theorem eigenCoeff_neg_self (a : ℝ) (y : ℝ → ℂ) (N : ℤ) :
    eigenCoeff a y (-N) (-N) = eigenCoeff a y N 0 := by
  rw [eigenCoeff_def, eigenCoeff_def, show (-N : ℤ) - 2 * (-N) = N - 2 * 0 by ring]

/-- Continuity of the half-integer Fourier mode `halfModeOn a M`. -/
theorem continuous_halfModeOn (a : ℝ) (M : ℤ) : Continuous (halfModeOn a M) := by
  rw [show halfModeOn a M =
      fun x : ℝ ↦ Complex.exp (Complex.I * Real.pi * (M : ℂ) * ((x / a : ℝ) : ℂ)) by
    ext x; rw [halfModeOn_def, ODE.hillHalfMode_def]]
  exact Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.div_const a)))

/-- Normalized continuous functions satisfy `‖eigenCoeff a y N k‖ ≤ 1`. -/
theorem norm_eigenCoeff_le_one {a : ℝ} (ha : 0 < a) {y : ℝ → ℂ} (hy : ContinuousOn y (Icc 0 a))
    (hnorm : innerOn a y y = 1) (N k : ℤ) : ‖eigenCoeff a y N k‖ ≤ 1 := by
  rw [eigenCoeff_def]
  have h := norm_innerOn_le ha hy (continuous_halfModeOn a (N - 2 * k)).continuousOn
  rwa [hnorm, innerOn_halfModeOn_self ha, Complex.one_re, Real.sqrt_one, mul_one] at h

/-- Identification of `eigenCoeff a f N k` with the `(-k)`-th `fourierCoeffOn` of the twisted
function `x ↦ f x * star (halfModeOn a N x)`. -/
theorem eigenCoeff_eq_fourierCoeffOn {a : ℝ} (ha : 0 < a) (f : ℝ → ℂ) (N k : ℤ) :
    eigenCoeff a f N k = fourierCoeffOn ha (fun x ↦ f x * star (halfModeOn a N x)) (-k) := by
  rw [eigenCoeff_def, innerOn_def, fourierCoeffOn_eq_integral]
  simp only [sub_zero, one_div, Complex.real_smul, Complex.ofReal_inv, neg_neg, smul_eq_mul]
  congr 1; refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hphase : star (halfModeOn a (N - 2 * k) x) =
      fourier k (x : AddCircle a) * star (halfModeOn a N x) := by
    rw [← halfModeOn_two_mul_eq_fourier ha.ne', ← halfModeOn_neg, ← halfModeOn_neg,
      ← halfModeOn_add]
    congr 1; ring
  rw [fourier_sub_zero, hphase]; ring

/-- Parseval identity for `eigenCoeff a f N`: `∑_k ‖eigenCoeff a f N k‖^2 = (innerOn a f f).re`. -/
theorem hasSum_sq_eigenCoeff {a : ℝ} (ha : 0 < a) {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 a))
    (N : ℤ) : HasSum (fun k : ℤ ↦ ‖eigenCoeff a f N k‖ ^ 2) (innerOn a f f).re := by
  let twist : ℝ → ℂ := fun x ↦ f x * star (halfModeOn a N x)
  have htw_cont : ContinuousOn twist (Icc 0 a) :=
    hf.mul (continuous_star.comp (continuous_halfModeOn a N)).continuousOn
  have htw_l2 : MemLp twist 2 (volume.restrict (Ioc 0 a)) :=
    (htw_cont.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self).mono_exponent le_top
  have hp := hasSum_sq_fourierCoeffOn ha htw_l2
  rw [sub_zero, smul_eq_mul, show a⁻¹ * ∫ x in (0 : ℝ)..a, ‖twist x‖ ^ 2 = (innerOn a f f).re by
    rw [innerOn_self_re]; congr 1
    exact intervalIntegral.integral_congr fun x _ ↦ by simp [twist, norm_halfModeOn] ] at hp
  refine ((Equiv.neg ℤ).hasSum_iff.mpr hp).congr_fun fun k ↦ ?_
  simp only [Function.comp_apply, Equiv.neg_apply, eigenCoeff_eq_fourierCoeffOn ha f N k, twist]

end InnerAndParseval

/-! ### 2. Non-Resonant Spectral Separation (Eq. (1.9)) -/

section SpectralSeparation

private lemma abs_eigDiff_eq {a lam : ℝ} {M : ℤ} :
    ‖eigDiff a lam M‖ = |lam - ((M : ℝ) * Real.pi / a) ^ 2| := by
  rw [eigDiff_def, Complex.norm_real, Real.norm_eq_abs]

private lemma natAbs_cast_eq_abs (N : ℤ) : (N.natAbs : ℝ) = |(N : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs]
  rcases abs_cases N with ⟨h, hge⟩ | ⟨h, hlt⟩
  · rw [h, abs_of_nonneg (by exact_mod_cast hge)]
  · rw [h, Int.cast_neg, abs_of_neg (Int.cast_lt_zero.mpr hlt)]

private lemma natAbs_cast_of_nonneg {N : ℤ} (h : 0 ≤ N) : (N.natAbs : ℝ) = (N : ℝ) := by
  rw [natAbs_cast_eq_abs, abs_of_nonneg (by exact_mod_cast h)]

private lemma natAbs_cast_of_neg {N : ℤ} (h : N < 0) : (N.natAbs : ℝ) = -(N : ℝ) := by
  rw [natAbs_cast_eq_abs, abs_of_neg (Int.cast_lt_zero.mpr h)]

private lemma scaled_natAbs_sq_pi {a : ℝ} (ha : a ≠ 0) (N : ℤ) :
    ((N.natAbs : ℝ) * Real.pi) ^ 2 = a ^ 2 * ((N : ℝ) * Real.pi / a) ^ 2 := by
  have hnat : (N.natAbs : ℝ) ^ 2 = (N : ℝ) ^ 2 := by rw [natAbs_cast_eq_abs, sq_abs]
  rw [mul_pow, hnat]; field_simp [ha]

private lemma scaled_eigDiff_shift {a : ℝ} (ha : a ≠ 0) (N k : ℤ) (lam : ℝ) :
    let s : ℤ := if 0 ≤ N then 2 * k else -(2 * k)
    |a ^ 2 * lam - (((N.natAbs : ℝ) - s) * Real.pi) ^ 2| =
      a ^ 2 * ‖eigDiff a lam (N - 2 * k)‖ := by
  intro s; rw [abs_eigDiff_eq]
  have hsub_sq : (((N.natAbs : ℝ) - s) * Real.pi) ^ 2 = ((N : ℝ) - 2 * k) ^ 2 * Real.pi ^ 2 := by
    rcases le_or_gt 0 N with hge | hlt
    · simp [s, hge, natAbs_cast_of_nonneg hge]; ring
    · simp [s, not_le.mpr hlt, natAbs_cast_of_neg hlt]; ring
  rw [show a ^ 2 * lam - (((N.natAbs : ℝ) - s) * Real.pi) ^ 2 =
    a ^ 2 * (lam - ((((N - 2 * k : ℤ) : ℝ)) * Real.pi / a) ^ 2) by
    rw [hsub_sq]; push_cast; field_simp [ha], abs_mul, abs_of_pos (sq_pos_iff.mpr ha)]

private lemma abs_eigDiff_scaled_setup {a : ℝ} (ha : 0 < a) {N : ℤ} (hN : N ≠ 0) {lam c : ℝ}
    (hlam : |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ c) {k : ℤ} (hk0 : k ≠ 0) (hkN : k ≠ N) :
    1 ≤ N.natAbs ∧ |a ^ 2 * lam - ((N.natAbs : ℝ) * Real.pi) ^ 2| ≤ a ^ 2 * c ∧
      (let s : ℤ := if 0 ≤ N then 2 * k else -(2 * k)
       s ≠ 0 ∧ s ≠ 2 * N.natAbs ∧
       |(s : ℝ) * (2 * (N.natAbs : ℝ) - s)| = 2 * |(2 : ℝ) * k * ((N : ℝ) - k)| ∧
       |a ^ 2 * lam - (((N.natAbs : ℝ) - s) * Real.pi) ^ 2| =
         a ^ 2 * ‖eigDiff a lam (N - 2 * k)‖) := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  refine ⟨Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hN), ?_, by split_ifs <;> omega, ?_, ?_,
    scaled_eigDiff_shift ha.ne' N k lam⟩
  · rw [scaled_natAbs_sq_pi ha.ne' N, ← mul_sub, abs_mul, abs_of_pos ha2]
    exact mul_le_mul_of_nonneg_left hlam ha2.le
  · rcases le_or_gt 0 N with hge | hlt
    · simp only [hge, ↓reduceIte]; have : (N.natAbs : ℤ) = N := Int.natAbs_of_nonneg hge; omega
    · simp only [not_le.mpr hlt, ↓reduceIte]
      have : (N.natAbs : ℤ) = -N := Int.ofNat_natAbs_of_nonpos hlt.le; omega
  · rcases le_or_gt 0 N with hge0 | hlt0
    · simp only [hge0, ↓reduceIte, natAbs_cast_of_nonneg hge0, Int.cast_mul, Int.cast_ofNat]
      rw [show (2 * (k : ℝ)) * (2 * (N : ℝ) - 2 * (k : ℝ)) =
        2 * ((2 : ℝ) * k * ((N : ℝ) - k)) by ring, abs_mul, abs_of_pos zero_lt_two]
    · simp only [not_le.mpr hlt0, ↓reduceIte, natAbs_cast_of_neg hlt0, Int.cast_neg, Int.cast_mul,
        Int.cast_ofNat]
      rw [show (-(2 * (k : ℝ))) * (2 * -(N : ℝ) - -(2 * (k : ℝ))) =
        2 * ((2 : ℝ) * k * ((N : ℝ) - k)) by ring, abs_mul, abs_of_pos zero_lt_two]

/-- Non-resonant spectral denominator lower bound Eq. (1.9): for `k ≠ 0, N`,
`((π / a)^2 / 2) * |2 * k * (N - k)| ≤ ‖eigDiff a lam (N - 2 * k)‖`. -/
theorem abs_eigDiff_ge {a : ℝ} (ha : 0 < a) {N : ℤ} (hN : N ≠ 0) {lam c : ℝ} (hc : 0 ≤ c)
    (hlam : |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ c)
    (hc_bd : 2 * c ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1))
    {k : ℤ} (hk0 : k ≠ 0) (hkN : k ≠ N) :
    ((Real.pi / a) ^ 2 / 2) * |(2 : ℝ) * k * ((N : ℝ) - k)| ≤ ‖eigDiff a lam (N - 2 * k)‖ := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  obtain ⟨hN_pos, hlam_sc, hs0, hs2N, hs_lhs, hs_rhs⟩ :=
    abs_eigDiff_scaled_setup ha hN hlam hk0 hkN
  have hc_sc : 2 * (a ^ 2 * c) ≤ Real.pi ^ 2 * ((N.natAbs : ℝ) - 1) := by
    have hmul := mul_le_mul_of_nonneg_left hc_bd ha2.le
    calc 2 * (a ^ 2 * c) = a ^ 2 * (2 * c) := by ring
      _ ≤ a ^ 2 * ((Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1)) := hmul
      _ = Real.pi ^ 2 * ((N.natAbs : ℝ) - 1) := by field_simp [ha.ne']
  have hge := ODE.abs_sub_shift_sq_pi_ge hN_pos (mul_nonneg ha2.le hc) hlam_sc hc_sc hs0 hs2N
  rw [hs_lhs, hs_rhs] at hge
  have hdiv := div_le_div_of_nonneg_right hge ha2.le
  rw [mul_div_cancel_left₀ _ ha2.ne'] at hdiv
  refine le_trans ?_ hdiv
  rw [div_pow, show (Real.pi ^ 2 / a ^ 2 / 2) * |(2 : ℝ) * k * ((N : ℝ) - k)| =
    (Real.pi ^ 2 / 2 * |(2 : ℝ) * k * ((N : ℝ) - k)|) / a ^ 2 by ring]
  gcongr; linarith [abs_nonneg ((2 : ℝ) * k * ((N : ℝ) - k))]

/-- Linear spectral gap bound Eq. (1.9): `(π / a)^2 * (|N| - 1) ≤ ‖eigDiff a lam (N - 2k)‖`
for `k ≠ 0, N`. -/
theorem abs_eigDiff_sub_ge {a : ℝ} (ha : 0 < a) {N : ℤ} (hN : N ≠ 0) {lam c : ℝ} (hc : 0 ≤ c)
    (hlam : |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ c)
    (hc_bd : 2 * c ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1))
    {k : ℤ} (hk0 : k ≠ 0) (hkN : k ≠ N) :
    (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1) ≤ ‖eigDiff a lam (N - 2 * k)‖ := by
  have hge := abs_eigDiff_ge ha hN hc hlam hc_bd hk0 hkN
  have hN_pos : 1 ≤ N.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hN)
  have halg : ((N.natAbs : ℝ) - 1) ≤ |(k : ℝ) * ((N : ℝ) - k)| := by
    rcases le_or_gt 0 N with hge0 | hlt0
    · have : (N.natAbs : ℤ) = N := Int.natAbs_of_nonneg hge0
      have h1 := ODE.abs_mul_sub_ge_sub_one hN_pos hk0 (by omega : k ≠ (N.natAbs : ℤ))
      exact h1.trans_eq (by rw [natAbs_cast_of_nonneg hge0])
    · have : (N.natAbs : ℤ) = -N := Int.ofNat_natAbs_of_nonpos hlt0.le
      have h1 := ODE.abs_mul_sub_ge_sub_one hN_pos (neg_ne_zero.mpr hk0)
        (by omega : -k ≠ (N.natAbs : ℤ))
      exact h1.trans_eq (by rw [natAbs_cast_of_neg hlt0]; push_cast; congr 1; ring)
  have h2 : 2 * ((N.natAbs : ℝ) - 1) ≤ |(2 : ℝ) * k * ((N : ℝ) - k)| := by
    rw [show (2 : ℝ) * k * ((N : ℝ) - k) = 2 * ((k : ℝ) * ((N : ℝ) - k)) by ring, abs_mul,
      abs_of_pos zero_lt_two]; linarith
  calc (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1)
      = ((Real.pi / a) ^ 2 / 2) * (2 * ((N.natAbs : ℝ) - 1)) := by ring
    _ ≤ ((Real.pi / a) ^ 2 / 2) * |(2 : ℝ) * k * ((N : ℝ) - k)| := by gcongr
    _ ≤ ‖eigDiff a lam (N - 2 * k)‖ := hge

/-- Non-vanishing of non-resonant spectral denominators `eigDiff a lam (N - 2 * k)`. -/
theorem eigDiff_sub_ne_zero {a : ℝ} (ha : 0 < a) {N : ℤ} (hN : N ≠ 0) {lam c : ℝ} (hc : 0 ≤ c)
    (hlam : |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ c)
    (hc_bd : 2 * c ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1))
    {k : ℤ} (hk0 : k ≠ 0) (hkN : k ≠ N) :
    eigDiff a lam (N - 2 * k) ≠ 0 := by
  have hge := abs_eigDiff_ge ha hN hc hlam hc_bd hk0 hkN
  have hprod_ne : (2 : ℝ) * k * ((N : ℝ) - k) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hk0))
      (sub_ne_zero.mpr (by exact_mod_cast hkN.symm))
  have hpos : 0 < ((Real.pi / a) ^ 2 / 2) * |(2 : ℝ) * k * ((N : ℝ) - k)| :=
    mul_pos (div_pos (sq_pos_of_pos (div_pos Real.pi_pos ha)) zero_lt_two) (abs_pos.mpr hprod_ne)
  exact norm_ne_zero_iff.mp (lt_of_lt_of_le hpos hge).ne'

/-- Strict dominance of non-resonant spectral denominators over the diagonal eigenvalue shift. -/
theorem abs_eigDiff_zero_lt_eigDiff_sub {a : ℝ} (ha : 0 < a) {N : ℤ} (hN : N ≠ 0) {lam c : ℝ}
    (hc : 0 ≤ c) (hlam : |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ c)
    (hc_bd : 4 * c < (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1))
    {k : ℤ} (hk0 : k ≠ 0) (hkN : k ≠ N) :
    |lam - ((N : ℝ) * Real.pi / a) ^ 2| < ‖eigDiff a lam (N - 2 * k)‖ := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  obtain ⟨hN_pos, hlam_sc, hs0, hs2N, _, hs_rhs⟩ :=
    abs_eigDiff_scaled_setup ha hN hlam hk0 hkN
  have hc_sc : 4 * (a ^ 2 * c) < Real.pi ^ 2 * ((N.natAbs : ℝ) - 1) := by
    have hmul := mul_lt_mul_of_pos_left hc_bd ha2
    calc 4 * (a ^ 2 * c) = a ^ 2 * (4 * c) := by ring
      _ < a ^ 2 * ((Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1)) := hmul
      _ = Real.pi ^ 2 * ((N.natAbs : ℝ) - 1) := by field_simp [ha.ne']
  have hlt := ODE.abs_mul_sub_lt_abs_sub_shift_sq_pi hN_pos (mul_nonneg ha2.le hc)
    hlam_sc hc_sc hs0 hs2N
  have h_lhs : |a ^ 2 * lam - ((N.natAbs : ℝ) * Real.pi) ^ 2| =
      a ^ 2 * |lam - ((N : ℝ) * Real.pi / a) ^ 2| := by
    rw [scaled_natAbs_sq_pi ha.ne' N, ← mul_sub, abs_mul, abs_of_pos ha2]
  rw [h_lhs, hs_rhs] at hlt
  exact lt_of_mul_lt_mul_left hlt ha2.le

/-- Upper bound for dividing a complex quantity `z` by the non-resonant denominator
`eigDiff a lam (N - 2 * k)` when `k ≠ 0, N`. -/
theorem norm_div_eigDiff_sub_le {a : ℝ} (ha : 0 < a) {N : ℤ} (hN : N ≠ 0) {lam c : ℝ}
    (hc : 0 ≤ c) (hlam : |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ c)
    (hc_bd : 2 * c ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1)) {k : ℤ} (hk0 : k ≠ 0)
    (hkN : k ≠ N) (z : ℂ) :
    ‖z / eigDiff a lam (N - 2 * k)‖ ≤
      ‖z‖ * (a ^ 2 / Real.pi ^ 2) * |(k : ℝ) * ((N : ℝ) - k)|⁻¹ := by
  have hge := abs_eigDiff_ge ha hN hc hlam hc_bd hk0 hkN
  have hprod_ne : (k : ℝ) * ((N : ℝ) - k) ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hk0) (sub_ne_zero.mpr (by exact_mod_cast hkN.symm))
  have hge' : (Real.pi / a) ^ 2 * |(k : ℝ) * ((N : ℝ) - k)| ≤ ‖eigDiff a lam (N - 2 * k)‖ := by
    rwa [show ((Real.pi / a) ^ 2 / 2) * |(2 : ℝ) * k * ((N : ℝ) - k)| =
      (Real.pi / a) ^ 2 * |(k : ℝ) * ((N : ℝ) - k)| by
      rw [show (2 : ℝ) * k * ((N : ℝ) - k) = 2 * ((k : ℝ) * ((N : ℝ) - k)) by ring, abs_mul,
        abs_of_pos zero_lt_two]; ring] at hge
  have hden_pos : 0 < (Real.pi / a) ^ 2 * |(k : ℝ) * ((N : ℝ) - k)| :=
    mul_pos (sq_pos_of_pos (div_pos Real.pi_pos ha)) (abs_pos.mpr hprod_ne)
  rw [norm_div]
  exact (div_le_div_of_nonneg_left (norm_nonneg z) hden_pos hge').trans_eq
    (by field_simp [ha.ne', Real.pi_pos.ne'])

end SpectralSeparation

/-! ### 3. Spectral Moment Identity (Eq. (2.1)) -/

section MomentIdentity

/-- Parity invariance of `(-1 : ℂ) ^ (N - 2 * k) = (-1 : ℂ) ^ N`. -/
theorem neg_one_zpow_sub_two_mul (N k : ℤ) : (-1 : ℂ) ^ (N - 2 * k) = (-1 : ℂ) ^ N := by
  rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg, zpow_mul,
    show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, inv_one, mul_one]

/-- Reality of `(-1 : ℂ) ^ M` under complex conjugation. -/
theorem star_neg_one_zpow (M : ℤ) : star ((-1 : ℂ) ^ M) = (-1 : ℂ) ^ M := by
  rw [show (-1 : ℂ) ^ M = ((((-1 : ℝ) ^ M : ℝ)) : ℂ) by push_cast; rfl,
    Complex.star_def, Complex.conj_ofReal]

private lemma star_halfModeOn_eq_cexp (a : ℝ) (M : ℤ) (t : ℝ) :
    star (halfModeOn a M t) =
      Complex.exp (-(Complex.I * (Real.pi : ℂ) * (M : ℂ) / (a : ℂ)) * (t : ℂ)) := by
  rw [← halfModeOn_neg, halfModeOn_def, ODE.hillHalfMode_def]; congr 1; push_cast; ring

private lemma hasDerivAt_star_halfModeOn (a : ℝ) (M : ℤ) (x : ℝ) :
    HasDerivAt (fun t ↦ star (halfModeOn a M t))
      (-(Complex.I * (Real.pi : ℂ) * (M : ℂ) / (a : ℂ)) * star (halfModeOn a M x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦
      -(Complex.I * (Real.pi : ℂ) * (M : ℂ) / (a : ℂ)) * (t : ℂ))
      (-(Complex.I * (Real.pi : ℂ) * (M : ℂ) / (a : ℂ))) x :=
    (((hasDerivAt_id (x : ℂ)).comp_ofReal).const_mul
      (-(Complex.I * (Real.pi : ℂ) * (M : ℂ) / (a : ℂ)))).congr_deriv (mul_one _)
  refine (((Complex.hasDerivAt_exp _).comp x h1).congr_of_eventuallyEq
    (Eventually.of_forall (star_halfModeOn_eq_cexp a M))).congr_deriv ?_
  rw [star_halfModeOn_eq_cexp a M x, mul_comm]

private lemma ac_star_halfModeOn (a : ℝ) (M : ℤ) :
    AbsolutelyContinuousOnInterval (fun t ↦ star (halfModeOn a M t)) 0 a := by
  rw [show (fun t ↦ star (halfModeOn a M t)) =
      fun t : ℝ ↦ Complex.exp (-(Complex.I * (Real.pi : ℂ) * (M : ℂ) / (a : ℂ)) * (t : ℂ)) from
    funext (star_halfModeOn_eq_cexp a M)]
  exact ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp.contDiffOn
    (n := 1)).absolutelyContinuousOnInterval

private lemma innerOn_deriv_halfModeOn {a : ℝ} (ha : 0 < a) {f f' : ℝ → ℂ}
    (hf : AbsolutelyContinuousOnInterval f 0 a)
    (hff' : ∀ᵐ t, t ∈ uIoc 0 a → HasDerivAt f (f' t) t)
    {M : ℤ} (hbc : f a = (-1 : ℂ) ^ M * f 0) :
    innerOn a f' (halfModeOn a M) =
      (Complex.I * (Real.pi : ℂ) * (M : ℂ) / (a : ℂ)) * innerOn a f (halfModeOn a M) := by
  have hprod_ac : AbsolutelyContinuousOnInterval (fun t ↦ f t * star (halfModeOn a M t)) 0 a := by
    simpa only [smul_eq_mul] using hf.fun_smul (ac_star_halfModeOn a M)
  have hprod_d : ∀ᵐ t, t ∈ uIoc 0 a → HasDerivAt (fun s ↦ f s * star (halfModeOn a M s))
      (f' t * star (halfModeOn a M t) -
        (Complex.I * (Real.pi : ℂ) * (M : ℂ) / (a : ℂ)) * (f t * star (halfModeOn a M t))) t := by
    filter_upwards [hff'] with t ht hmem
    exact ((ht hmem).mul (hasDerivAt_star_halfModeOn a M t)).congr_deriv (by ring)
  have hftc := hprod_ac.integral_eq_sub_of_ae_hasDerivAt hprod_d
  have hbc_prod : f a * star (halfModeOn a M a) - f 0 * star (halfModeOn a M 0) = 0 := by
    rw [halfModeOn_eval_zero, star_one, mul_one, halfModeOn_eval_a ha.ne', star_neg_one_zpow,
      hbc, mul_right_comm ((-1 : ℂ) ^ M) (f 0), ← zpow_add₀ (by norm_num), ← two_mul, zpow_mul,
      show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul, sub_self]
  have hi1 : IntervalIntegrable (fun t ↦ f' t * star (halfModeOn a M t)) volume 0 a :=
    (hf.intervalIntegrable_of_ae_hasDerivAt hff').mul_continuousOn
      (continuous_star.comp (continuous_halfModeOn a M)).continuousOn
  have hi2 : IntervalIntegrable (fun t ↦ (Complex.I * (Real.pi : ℂ) * (M : ℂ) / (a : ℂ)) *
      (f t * star (halfModeOn a M t))) volume 0 a := by
    have hfc := hf.continuousOn; rw [uIcc_of_le ha.le] at hfc
    exact ((hfc.mul (continuous_star.comp (continuous_halfModeOn a M)).continuousOn
      ).intervalIntegrable_of_Icc ha.le).const_mul _
  rw [hbc_prod, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
    at hftc
  rw [innerOn_def, innerOn_def, sub_eq_zero.mp hftc]; ring

/-- Convert an almost-everywhere property on `Icc 0 a` into an almost-everywhere implication
on `uIoc 0 a` when `0 ≤ a`. -/
theorem ae_Icc_to_uIoc {a : ℝ} (ha : 0 ≤ a) {P : ℝ → Prop}
    (hp : ∀ᵐ t ∂volume.restrict (Icc 0 a), P t) : ∀ᵐ t, t ∈ uIoc 0 a → P t := by
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hp] with t ht hmem
  exact ht (Ioc_subset_Icc_self (uIoc_of_le ha ▸ hmem))

/-- Spectral moment identity Eq. (2.1):
`eigDiff a lam (N - 2 * k) * eigenCoeff a y N k = innerOn a (q * y) (halfModeOn a (N - 2 * k))`. -/
theorem eigDiff_mul_eigenCoeff {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (N : ℤ) (lam : ℝ) {y y' : ℝ → ℂ}
    (hy : IsTwistedHillEigenpairOn a q (lam : ℂ) ((-1 : ℂ) ^ N) y y') (k : ℤ) :
    eigDiff a lam (N - 2 * k) * eigenCoeff a y N k =
      innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a (N - 2 * k)) := by
  obtain ⟨_, hsol, hbc_y, hbc_y'⟩ := isTwistedHillEigenpairOn_iff.mp hy
  set M : ℤ := N - 2 * k
  have hM_pow : (-1 : ℂ) ^ N = (-1 : ℂ) ^ M := (neg_one_zpow_sub_two_mul N k).symm
  have h1 := innerOn_deriv_halfModeOn ha (hsol.absolutelyContinuousOnInterval hq)
    (ae_Icc_to_uIoc ha.le (hsol.ae_hasDerivAt hq)) (M := M) (by rwa [← hM_pow])
  have h2 := innerOn_deriv_halfModeOn ha (hsol.absolutelyContinuousOnInterval_deriv hq)
    (ae_Icc_to_uIoc ha.le (hsol.ae_hasDerivAt_deriv hq)) (M := M) (by rwa [← hM_pow])
  have hsplit : innerOn a (fun t ↦ ((q t : ℂ) - (lam : ℂ)) * y t) (halfModeOn a M) =
      innerOn a (fun t ↦ (q t : ℂ) * y t) (halfModeOn a M) -
        (lam : ℂ) * innerOn a y (halfModeOn a M) := by
    have hc : ContinuousOn (fun t ↦ y t * star (halfModeOn a M t)) (uIcc 0 a) := by
      rw [uIcc_of_le ha.le]
      exact hsol.continuousOn.mul (continuous_star.comp (continuous_halfModeOn a M)).continuousOn
    have hqy : IntervalIntegrable (fun t ↦ (q t : ℂ) * y t * star (halfModeOn a M t))
        volume 0 a :=
      ((intervalIntegrable_ofReal_pot hq).mul_continuousOn hc).congr fun _ _ ↦ by ring
    have hly : IntervalIntegrable (fun t ↦ (-(lam : ℂ) * y t) * star (halfModeOn a M t))
        volume 0 a :=
      ((continuousOn_const.mul hsol.continuousOn).mul
        (continuous_star.comp (continuous_halfModeOn a M)).continuousOn).intervalIntegrable_of_Icc
        ha.le
    rw [show (fun t ↦ ((q t : ℂ) - (lam : ℂ)) * y t) =
      fun t ↦ (q t : ℂ) * y t + -(lam : ℂ) * y t by ext t; ring,
      innerOn_add_left hqy hly, innerOn_const_mul_left]; ring
  rw [h1, hsplit] at h2
  have hα : (Complex.I * (Real.pi : ℂ) * (M : ℂ) / (a : ℂ)) *
      ((Complex.I * (Real.pi : ℂ) * (M : ℂ) / (a : ℂ)) * innerOn a y (halfModeOn a M)) =
      -((M : ℂ) * (Real.pi : ℂ) / (a : ℂ)) ^ 2 * innerOn a y (halfModeOn a M) := by
    linear_combination ((M : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2 / (a : ℂ) ^ 2 *
      innerOn a y (halfModeOn a M)) * Complex.I_sq
  rw [hα] at h2; rw [eigenCoeff_def, eigDiff_def]
  change (((lam - ((M : ℝ) * Real.pi / a) ^ 2 : ℝ) : ℂ)) * innerOn a y (halfModeOn a M) =
    innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a M)
  push_cast; linear_combination -h2

end MomentIdentity

/-! ### 4. Summability, Eigenfunction Series, and Potential Expansion (Eq. (2.2)) -/

section FourierExpansion

/-- Absolute summability of `eigenCoeff a y N` for a twisted Hill eigenpair when `q ∈ L¹[0, a]`. -/
theorem summable_norm_eigenCoeff {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (N : ℤ) (lam : ℝ) {y y' : ℝ → ℂ}
    (hy : IsTwistedHillEigenpairOn a q (lam : ℂ) ((-1 : ℂ) ^ N) y y') :
    Summable (fun k : ℤ ↦ ‖eigenCoeff a y N k‖) := by
  obtain ⟨_, hsol, hbc_y, _⟩ := isTwistedHillEigenpairOn_iff.mp hy
  have htw_ac : AbsolutelyContinuousOnInterval (fun x ↦ y x * star (halfModeOn a N x)) 0 a := by
    simpa only [smul_eq_mul] using
      (hsol.absolutelyContinuousOnInterval hq).fun_smul (ac_star_halfModeOn a N)
  have htw_d : ∀ᵐ t, t ∈ uIoc 0 a → HasDerivAt (fun x ↦ y x * star (halfModeOn a N x))
      ((y' t - (Complex.I * (Real.pi : ℂ) * (N : ℂ) / (a : ℂ)) * y t) *
        star (halfModeOn a N t)) t := by
    filter_upwards [ae_Icc_to_uIoc ha.le (hsol.ae_hasDerivAt hq)] with t ht hmem
    exact ((ht hmem).mul (hasDerivAt_star_halfModeOn a N t)).congr_deriv (by ring)
  have htw_bc : y 0 * star (halfModeOn a N 0) = y a * star (halfModeOn a N a) := by
    rw [halfModeOn_eval_zero, star_one, mul_one, halfModeOn_eval_a ha.ne', star_neg_one_zpow,
      hbc_y, mul_comm ((-1 : ℂ) ^ N) (y 0), mul_assoc,
      ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, zpow_mul,
      show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, mul_one]
  have htw'_cont : ContinuousOn
      (fun x ↦ (y' x - (Complex.I * (Real.pi : ℂ) * (N : ℂ) / (a : ℂ)) * y x) *
        star (halfModeOn a N x)) (Icc 0 a) :=
    (hsol.continuousOn_deriv.sub (continuousOn_const.mul hsol.continuousOn)).mul
      (continuous_star.comp (continuous_halfModeOn a N)).continuousOn
  have htw'_l2 : MemLp
      (fun x ↦ (y' x - (Complex.I * (Real.pi : ℂ) * (N : ℂ) / (a : ℂ)) * y x) *
        star (halfModeOn a N x)) 2 (volume.restrict (Ioc 0 a)) :=
    (htw'_cont.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self).mono_exponent le_top
  have hparseval :=
    TauCeti.hasSum_sq_frequency_mul_sq_fourierCoeffOn ha htw_ac htw_d htw_bc htw'_l2
  have hsum_w : Summable (fun k : ℤ ↦ (2 * Real.pi * (k : ℝ) / a) ^ 2 *
      ‖eigenCoeff a y N k‖ ^ 2) :=
    (((Equiv.neg ℤ).summable_iff).mpr hparseval.summable).congr fun k ↦ by
      simp only [Function.comp_apply, Equiv.neg_apply, Int.cast_neg, mul_neg, neg_div, neg_sq,
        eigenCoeff_eq_fourierCoeffOn ha y N k, sub_zero]
  have hc_pos : 0 < (2 * Real.pi / a) ^ 2 := by positivity
  have hsum_k2 : Summable (fun k : ℤ ↦ (k : ℝ) ^ 2 * ‖eigenCoeff a y N k‖ ^ 2) :=
    (hsum_w.mul_left ((2 * Real.pi / a) ^ 2)⁻¹).congr fun k ↦ by
      rw [show (2 * Real.pi * (k : ℝ) / a) ^ 2 = (2 * Real.pi / a) ^ 2 * (k : ℝ) ^ 2 by ring,
        mul_assoc, inv_mul_cancel_left₀ hc_pos.ne']
  have hsum_maj : Summable (fun k : ℤ ↦ (if k = 0 then ‖eigenCoeff a y N 0‖ else 0) +
      (1 / 2 : ℝ) * (1 / (k : ℝ) ^ 2 + (k : ℝ) ^ 2 * ‖eigenCoeff a y N k‖ ^ 2)) :=
    (hasSum_ite_eq (0 : ℤ) ‖eigenCoeff a y N 0‖).summable.add
      (((Real.summable_one_div_int_pow.mpr one_lt_two).add hsum_k2).mul_left (1 / 2))
  refine hsum_maj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ite_false, zero_add]
    have hkr : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have h2 : 0 ≤ (1 / |(k : ℝ)| - |(k : ℝ)| * ‖eigenCoeff a y N k‖) ^ 2 := sq_nonneg _
    have hprod : (1 / |(k : ℝ)|) * (|(k : ℝ)| * ‖eigenCoeff a y N k‖) = ‖eigenCoeff a y N k‖ := by
      field_simp [abs_ne_zero.mpr hkr]
    have hsq1 : (1 / |(k : ℝ)|) ^ 2 = 1 / (k : ℝ) ^ 2 := by rw [one_div_pow, sq_abs]
    have hsq2 :
        (|(k : ℝ)| * ‖eigenCoeff a y N k‖) ^ 2 = (k : ℝ) ^ 2 * ‖eigenCoeff a y N k‖ ^ 2 := by
      rw [mul_pow, sq_abs]
    linarith [hsq1, hsq2, hprod, h2]

private lemma fourierCoeffOn_tsum_fourier {a : ℝ} (ha : 0 < a) {c : ℤ → ℂ}
    (hc : Summable fun n : ℤ ↦ ‖c n‖) (m : ℤ) :
    fourierCoeffOn ha (fun x : ℝ ↦ ∑' n : ℤ, c n * fourier n (x : AddCircle a)) m = c m := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, one_div, Complex.real_smul, Complex.ofReal_inv, smul_eq_mul]
  have hsum_term : ∀ x : ℝ, Summable fun n : ℤ ↦ c n * fourier n (x : AddCircle a) := fun x ↦
    Summable.of_norm (by simp only [norm_mul, norm_fourier_coe, mul_one]; exact hc)
  have hF_int : ∀ n : ℤ, Integrable
      (fun x : ℝ ↦ fourier (-m) (x : AddCircle (a - 0)) * (c n * fourier n (x : AddCircle a)))
      (volume.restrict (Ioc 0 a)) := fun n ↦
    (Continuous.continuousOn (((fourier (-m)).continuous.comp (AddCircle.continuous_mk' _)).mul
      (continuous_const.mul ((fourier n).continuous.comp (AddCircle.continuous_mk' _))))
      ).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hF_sum : Summable fun n : ℤ ↦ ∫ x in Ioc 0 a,
      ‖fourier (-m) (x : AddCircle (a - 0)) * (c n * fourier n (x : AddCircle a))‖ := by
    refine (hc.mul_right a).congr fun n ↦ ?_
    rw [show (fun x : ℝ ↦
        ‖fourier (-m) (x : AddCircle (a - 0)) * (c n * fourier n (x : AddCircle a))‖) =
        fun _ ↦ ‖c n‖ by
      ext x; rw [norm_mul, norm_mul, norm_fourier_coe, norm_fourier_coe, one_mul, mul_one],
      ← intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_comm]
  have hts := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hg_eq : (fun x : ℝ ↦ fourier (-m) (x : AddCircle (a - 0)) *
        ∑' n : ℤ, c n * fourier n (x : AddCircle a)) =
      fun x : ℝ ↦ ∑' n : ℤ,
        fourier (-m) (x : AddCircle (a - 0)) * (c n * fourier n (x : AddCircle a)) := by
    ext x; exact ((hsum_term x).tsum_mul_left _).symm
  rw [hg_eq, intervalIntegral.integral_of_le ha.le, ← hts]
  have hterm : ∀ n : ℤ, (a : ℂ)⁻¹ * ∫ x in Ioc 0 a,
      fourier (-m) (x : AddCircle (a - 0)) * (c n * fourier n (x : AddCircle a)) =
      c n * (Pi.single n 1 : ℤ → ℂ) m := fun n ↦ by
    have hff := TauCeti.fourierCoeffOn_fourier (a := (0 : ℝ)) (b := a) ha n m
    rw [fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le ha.le] at hff
    simp only [sub_zero, one_div, Complex.real_smul, Complex.ofReal_inv, smul_eq_mul] at hff
    have hcongr : ∫ x in Ioc 0 a,
        fourier (-m) (x : AddCircle (a - 0)) * (c n * fourier n (x : AddCircle a)) =
        c n * ∫ x in Ioc 0 a,
          fourier (-m) (x : AddCircle (a - 0)) * fourier n (x : AddCircle (a - 0)) := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
      rw [← fourier_sub_zero a n x]; ring
    rw [hcongr, ← mul_assoc, mul_comm (a : ℂ)⁻¹ (c n), mul_assoc, hff]
  have hsum_int : Summable fun n : ℤ ↦
      ∫ x in Ioc 0 a, fourier (-m) (x : AddCircle (a - 0)) * (c n * fourier n (x : AddCircle a)) :=
    hF_sum.of_norm_bounded fun n ↦ norm_integral_le_integral_norm _
  rw [← hsum_int.tsum_mul_left]; simp_rw [hterm, Pi.single_apply]
  rw [show (fun n : ℤ ↦ c n * if m = n then (1 : ℂ) else 0) =
      fun n : ℤ ↦ if m = n then c m else 0 by ext n; by_cases h : m = n <;> simp [h]]
  exact (hasSum_ite_eq' m (c m)).tsum_eq

/-- Pointwise Fourier expansion `y x = ∑' k, eigenCoeff a y N k * halfModeOn a (N - 2k) x` on
`[0, a]`. -/
theorem hasSum_eigenCoeff_mul_halfModeOn {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (N : ℤ) (lam : ℝ) {y y' : ℝ → ℂ}
    (hy : IsTwistedHillEigenpairOn a q (lam : ℂ) ((-1 : ℂ) ^ N) y y') :
    ∀ x ∈ Icc 0 a, HasSum (fun k : ℤ ↦ eigenCoeff a y N k * halfModeOn a (N - 2 * k) x) (y x) := by
  obtain ⟨_, hsol, _, _⟩ := isTwistedHillEigenpairOn_iff.mp hy
  have hsum_norm := summable_norm_eigenCoeff ha hq N lam hy
  let f : ℝ → ℂ := fun x ↦ y x * star (halfModeOn a N x)
  have hf_cont : ContinuousOn f (uIcc 0 a) := by
    rw [uIcc_of_le ha.le]
    exact hsol.continuousOn.mul (continuous_star.comp (continuous_halfModeOn a N)).continuousOn
  have hf_sum : Summable (fun n : ℤ ↦ ‖fourierCoeffOn ha f n‖) :=
    ((Equiv.neg ℤ).summable_iff.mpr hsum_norm).congr fun n ↦ by
      simp only [Function.comp_apply, Equiv.neg_apply, eigenCoeff_eq_fourierCoeffOn ha y N (-n),
        neg_neg, f]
  let g : ℝ → ℂ := fun x ↦ ∑' n : ℤ, fourierCoeffOn ha f n * fourier n (x : AddCircle a)
  have hg_cont : Continuous g := continuous_tsum
    (fun n ↦ continuous_const.mul ((fourier n).continuous.comp (AddCircle.continuous_mk' a)))
    hf_sum fun n x ↦ by rw [norm_mul, norm_fourier_coe, mul_one]
  have heq_on := TauCeti.eqOn_Icc_of_fourierCoeffOn_eq ha hg_cont.continuousOn hf_cont
    (fourierCoeffOn_tsum_fourier ha hf_sum)
  intro x hx
  have hx_eq : y x = g x * halfModeOn a N x := by
    rw [heq_on hx]; dsimp only [f]
    rw [mul_assoc, ← halfModeOn_neg, ← halfModeOn_add, neg_add_cancel, halfModeOn_zero, mul_one]
  rw [hx_eq]
  have hsum_g : HasSum (fun n : ℤ ↦ fourierCoeffOn ha f n * fourier n (x : AddCircle a)) (g x) :=
    (Summable.of_norm (by simp only [norm_mul, norm_fourier_coe, mul_one]; exact hf_sum)).hasSum
  refine ((Equiv.neg ℤ).hasSum_iff.mpr (hsum_g.mul_right (halfModeOn a N x))).congr_fun fun k ↦ ?_
  simp only [Function.comp_apply, Equiv.neg_apply, f]
  rw [eigenCoeff_eq_fourierCoeffOn ha y N k, ← halfModeOn_two_mul_eq_fourier ha.ne',
    mul_assoc, ← halfModeOn_add, show 2 * -k + N = N - 2 * k by ring]

/-- Potential multiplication expansion Eq. (2.2) for `q ∈ L¹[0, a]`:
`HasSum (fun m₁ ↦ fourierCoeffQ a q m₁ * eigenCoeff a y N (r + m₁))
  (innerOn a (q * y) (halfModeOn a (N - 2 * r)))`. -/
theorem innerOn_potential_mul_eq_tsum {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (N : ℤ) (lam : ℝ) {y y' : ℝ → ℂ}
    (hy : IsTwistedHillEigenpairOn a q (lam : ℂ) ((-1 : ℂ) ^ N) y y') (r : ℤ) :
    HasSum (fun m₁ : ℤ ↦ fourierCoeffQ a q m₁ * eigenCoeff a y N (r + m₁))
      (innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a (N - 2 * r))) := by
  have hsum_c := summable_norm_eigenCoeff ha hq N lam hy
  have hy_exp := hasSum_eigenCoeff_mul_halfModeOn ha hq N lam hy
  let F : ℤ → ℝ → ℂ := fun k x ↦
    (q x : ℂ) * star (halfModeOn a (N - 2 * r) x) *
      (eigenCoeff a y N k * halfModeOn a (N - 2 * k) x)
  have hF_int : ∀ k : ℤ, Integrable (F k) (volume.restrict (Ioc 0 a)) := fun k ↦ by
    have hc : ContinuousOn (fun x ↦ star (halfModeOn a (N - 2 * r) x) *
        (eigenCoeff a y N k * halfModeOn a (N - 2 * k) x)) (uIcc 0 a) :=
      ((continuous_star.comp (continuous_halfModeOn a (N - 2 * r))).mul
        (continuous_const.mul (continuous_halfModeOn a (N - 2 * k)))).continuousOn
    exact ((intervalIntegrable_ofReal_pot hq).mul_continuousOn hc).1.congr
      (Eventually.of_forall fun x ↦ by dsimp [F]; ring)
  have hF_sum : Summable fun k : ℤ ↦ ∫ x in Ioc 0 a, ‖F k x‖ := by
    refine (hsum_c.mul_left (∫ x in Ioc 0 a, |q x|)).congr fun k ↦ ?_
    rw [show (fun x ↦ ‖F k x‖) = fun x ↦ |q x| * ‖eigenCoeff a y N k‖ by
      ext x; simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star,
        norm_halfModeOn, mul_one], integral_mul_const, mul_comm]
  have hts := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hint_eq : ∫ x in Ioc 0 a, (∑' k : ℤ, F k x) =
      ∫ x in (0 : ℝ)..a, (q x : ℂ) * y x * star (halfModeOn a (N - 2 * r) x) := by
    rw [intervalIntegral.integral_of_le ha.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    rw [((hy_exp x (Ioc_subset_Icc_self hx)).mul_left
      ((q x : ℂ) * star (halfModeOn a (N - 2 * r) x))).tsum_eq]; ring
  rw [hint_eq] at hts
  have hts_sc := hts.mul_left (a : ℂ)⁻¹; rw [← innerOn_def] at hts_sc
  refine ((Equiv.addLeft r).hasSum_iff.mpr hts_sc).congr_fun fun m₁ ↦ ?_
  simp only [Function.comp_apply, Equiv.coe_addLeft]
  have hprod : (fun x ↦ F (r + m₁) x) =
      fun x ↦ eigenCoeff a y N (r + m₁) * ((q x : ℂ) * star (fourier m₁ (x : AddCircle a))) := by
    ext x; dsimp only [F]
    have hphase : star (halfModeOn a (N - 2 * r) x) * halfModeOn a (N - 2 * (r + m₁)) x =
        star (fourier m₁ (x : AddCircle a)) := by
      rw [← halfModeOn_neg, ← halfModeOn_add,
        show -(N - 2 * r) + (N - 2 * (r + m₁)) = 2 * (-m₁) by ring,
        halfModeOn_two_mul_eq_fourier ha.ne', fourier_neg, Complex.star_def]
    rw [← hphase]; ring
  have hint_prod : ∫ x in Ioc 0 a, F (r + m₁) x = eigenCoeff a y N (r + m₁) *
      ∫ x in (0 : ℝ)..a, (q x : ℂ) * star (fourier m₁ (x : AddCircle a)) := by
    rw [setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ congrFun hprod x,
      integral_const_mul, ← intervalIntegral.integral_of_le ha.le]
  rw [hint_prod, fourierCoeffQ_def, innerOn_def]; ring

end FourierExpansion

end Papers.arxiv_1407_4994
