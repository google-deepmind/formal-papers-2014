module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kirac, "On the Riesz Basisness
   of Systems Composed of Root Functions of Periodic Boundary Value Problems", arXiv:1407.0216,
   https://arxiv.org/abs/1407.0216. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1407_0216.Oscillatory

import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Nonself-Adjoint Periodic and Antiperiodic Sturm–Liouville Operators: Model Convolution Sums

Sharp $O(\rho(K) / K)$ and $O(\rho(K) / K^2)$ oscillatory-modulus bounds for the model
second- and third-order Fourier convolution sums of Alp Arslan Kıraç, *On the Riesz Basisness
of Systems Composed of Root Functions of Periodic Boundary Value Problems* (`arXiv:1407.0216v1`,
https://arxiv.org/abs/1407.0216).

## Main declarations

* `SturmLiouville.a1ModelSum`, `SturmLiouville.b1ModelSum`, `SturmLiouville.b1NegModelSum`,
  `SturmLiouville.b2ModelSum`, `SturmLiouville.b2NegModelSum`,
  `SturmLiouville.summable_a1ModelSum`, `SturmLiouville.summable_b1ModelSum`,
  `SturmLiouville.summable_b1NegModelSum`, `SturmLiouville.summable_b2ModelSum`,
  `SturmLiouville.summable_b2NegModelSum`,
  `SturmLiouville.exists_norm_a1ModelSum_le`, `SturmLiouville.exists_norm_b1ModelSum_le`,
  `SturmLiouville.exists_norm_b1NegModelSum_le`, `SturmLiouville.exists_norm_b2ModelSum_le`,
  `SturmLiouville.exists_norm_b2NegModelSum_le`: model Fourier convolution series, summability,
  and oscillatory-modulus bounds.

## Source correspondence

* Model second- and third-order Fourier convolution bounds Eqs. (33)–(42) and
  Eqs. (46)–(48) (lines 357–410, 456–488):
  `SturmLiouville.a1ModelSum`, `SturmLiouville.b1ModelSum`, `SturmLiouville.b1NegModelSum`,
  `SturmLiouville.b2ModelSum`, `SturmLiouville.b2NegModelSum`,
  `SturmLiouville.exists_norm_a1ModelSum_le`, `SturmLiouville.exists_norm_b1ModelSum_le`,
  `SturmLiouville.exists_norm_b1NegModelSum_le`, `SturmLiouville.exists_norm_b2ModelSum_le`,
  `SturmLiouville.exists_norm_b2NegModelSum_le`.

## Formalization notes

* In Eq. (33) (`main.tex:362, 365` of `arXiv:1407.0216v1`), the integral
  $\int_0^1 (G(x, m) - G_0(m))^2 e^{i 2(4m)\pi x}\,dx$ is printed with a `+` sign rather than `-`
  and the unpaired $m_1 = -2m$ term $q_{-2m} q_{2m} / (-32\pi^2 m^2)$ is omitted;
  `SturmLiouville.a1ModelSum_eq_integral_add_negK` states the exact identity (see
  `## Formalization Notes` in `Papers/arxiv-1407.0216/README.md`).
-/

public section

noncomputable section

namespace Papers.arxiv_1407_0216.SturmLiouville

open Complex Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Real Topology

/-! ### Model Fourier convolution sums and oscillatory estimates -/

private lemma intervalIntegrable_of_integrableOn_unit {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : IntegrableOn f (Icc (0 : ℝ) 1) volume) :
    IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact hf.mono_set Ioc_subset_Icc_self

private lemma norm_cexp_two_pi_int_mul (n : ℤ) (x : ℝ) :
    ‖Complex.exp (Complex.I * 2 * (n : ℂ) * Real.pi * x)‖ = 1 := by
  have h : Complex.I * 2 * (n : ℂ) * Real.pi * x =
      ((2 * (n : ℝ) * Real.pi * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h]; exact Complex.norm_exp_ofReal_mul_I _

private lemma hasDerivAt_cexp_linear (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) (c * Complex.exp (c * (x : ℂ))) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
  rw [mul_comm c (Complex.exp (c * (x : ℂ)))]; exact hlin.cexp

private lemma ac_cexp_div (ω : ℂ) :
    AbsolutelyContinuousOnInterval (fun x : ℝ ↦ Complex.exp (ω * (x : ℂ)) / ω) 0 1 := by
  have hcoe : ContDiff ℝ 1 (fun x : ℝ ↦ (x : ℂ)) := Complex.ofRealCLM.contDiff
  have hcd : ContDiff ℝ 1 (fun x : ℝ ↦ Complex.exp (ω * (x : ℂ)) / ω) := by fun_prop
  exact hcd.contDiffOn.absolutelyContinuousOnInterval

private lemma hasDerivAt_cexp_div {ω : ℂ} (hω : ω ≠ 0) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (ω * (t : ℂ)) / ω) (Complex.exp (ω * (x : ℂ))) x := by
  convert (hasDerivAt_cexp_linear ω x).div_const ω using 1
  exact (mul_div_cancel_left₀ _ hω).symm

private lemma intervalIntegrable_oscillatory_unit {q : ℝ → ℂ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume) (n : ℤ) :
    IntervalIntegrable (fun t ↦ q t * Complex.exp (Complex.I * 2 * (n : ℂ) * Real.pi * t))
      volume 0 1 := by
  have hcoe : Continuous (fun t : ℝ ↦ (t : ℂ)) := Complex.continuous_ofReal
  exact (intervalIntegrable_of_integrableOn_unit hq).mul_continuousOn
    (Continuous.continuousOn (by fun_prop))

private lemma potentialFourierCoeff_const (c : ℂ) (m : ℤ) :
    potentialFourierCoeff (fun _ : ℝ ↦ c) m = if m = 0 then c else 0 := by
  rw [potentialFourierCoeff_def]
  have h := TauCeti.fourierCoeffOn_const_add_mul_fourier (a := (0 : ℝ)) (b := 1) zero_lt_one c 0 0 m
  simpa [Pi.single_apply, eq_comm] using h

/-- Model diagonal second-order Fourier sum
$\frac{1}{4\pi^2} \sum_{m_1 \ne 0, K} \frac{q_{m_1} q_{-m_1}}{m_1 (K - m_1)}$. -/
def a1ModelSum (q : ℝ → ℂ) (K : ℕ) : ℂ :=
  ∑' m₁ : ℤ, if m₁ = 0 ∨ m₁ = (K : ℤ) then 0 else
    potentialFourierCoeff q m₁ * potentialFourierCoeff q (-m₁) /
      (4 * (Real.pi : ℂ) ^ 2 * (m₁ : ℂ) * ((K : ℤ) - m₁ : ℂ))

theorem a1ModelSum_def (q : ℝ → ℂ) (K : ℕ) :
    a1ModelSum q K =
      ∑' m₁ : ℤ, if m₁ = 0 ∨ m₁ = (K : ℤ) then 0 else
        potentialFourierCoeff q m₁ * potentialFourierCoeff q (-m₁) /
          (4 * (Real.pi : ℂ) ^ 2 * (m₁ : ℂ) * ((K : ℤ) - m₁ : ℂ)) := by rfl

/-- Model off-diagonal second-order Fourier convolution sum at $+K$:
$\frac{1}{4\pi^2} \sum_{m_1 \ne 0, K} \frac{q_{m_1} q_{K - m_1}}{m_1 (K - m_1)}$. -/
def b1ModelSum (q : ℝ → ℂ) (K : ℕ) : ℂ :=
  ∑' m₁ : ℤ, if m₁ = 0 ∨ m₁ = (K : ℤ) then 0 else
    potentialFourierCoeff q m₁ * potentialFourierCoeff q ((K : ℤ) - m₁) /
      (4 * (Real.pi : ℂ) ^ 2 * (m₁ : ℂ) * ((K : ℤ) - m₁ : ℂ))

theorem b1ModelSum_def (q : ℝ → ℂ) (K : ℕ) :
    b1ModelSum q K =
      ∑' m₁ : ℤ, if m₁ = 0 ∨ m₁ = (K : ℤ) then 0 else
        potentialFourierCoeff q m₁ * potentialFourierCoeff q ((K : ℤ) - m₁) /
          (4 * (Real.pi : ℂ) ^ 2 * (m₁ : ℂ) * ((K : ℤ) - m₁ : ℂ)) := by rfl

/-- Model off-diagonal second-order Fourier convolution sum at $-K$:
$\frac{1}{4\pi^2} \sum_{m_1 \ne 0, -K} \frac{q_{m_1} q_{-K - m_1}}{m_1 (-K - m_1)}$. -/
def b1NegModelSum (q : ℝ → ℂ) (K : ℕ) : ℂ :=
  ∑' m₁ : ℤ, if m₁ = 0 ∨ m₁ = -(K : ℤ) then 0 else
    potentialFourierCoeff q m₁ * potentialFourierCoeff q (-(K : ℤ) - m₁) /
      (4 * (Real.pi : ℂ) ^ 2 * (m₁ : ℂ) * (-(K : ℤ) - m₁ : ℂ))

theorem b1NegModelSum_def (q : ℝ → ℂ) (K : ℕ) :
    b1NegModelSum q K =
      ∑' m₁ : ℤ, if m₁ = 0 ∨ m₁ = -(K : ℤ) then 0 else
        potentialFourierCoeff q m₁ * potentialFourierCoeff q (-(K : ℤ) - m₁) /
          (4 * (Real.pi : ℂ) ^ 2 * (m₁ : ℂ) * (-(K : ℤ) - m₁ : ℂ)) := by rfl

/-- Model off-diagonal third-order Fourier convolution sum at $+K$. -/
def b2ModelSum (q : ℝ → ℂ) (K : ℕ) : ℂ :=
  ∑' p : ℤ × ℤ,
    if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = (K : ℤ) ∨ p.1 + p.2 = 0 ∨ p.1 + p.2 = (K : ℤ) then 0 else
      potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
          potentialFourierCoeff q ((K : ℤ) - p.1 - p.2) /
        (16 * (Real.pi : ℂ) ^ 4 * (p.1 : ℂ) * ((K : ℤ) - p.1 : ℂ) *
          (p.1 + p.2 : ℂ) * ((K : ℤ) - p.1 - p.2 : ℂ))

theorem b2ModelSum_def (q : ℝ → ℂ) (K : ℕ) :
    b2ModelSum q K =
      ∑' p : ℤ × ℤ,
        if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = (K : ℤ) ∨ p.1 + p.2 = 0 ∨ p.1 + p.2 = (K : ℤ) then 0 else
          potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
              potentialFourierCoeff q ((K : ℤ) - p.1 - p.2) /
            (16 * (Real.pi : ℂ) ^ 4 * (p.1 : ℂ) * ((K : ℤ) - p.1 : ℂ) *
              (p.1 + p.2 : ℂ) * ((K : ℤ) - p.1 - p.2 : ℂ)) := by rfl

/-- Model off-diagonal third-order Fourier convolution sum at $-K$. -/
def b2NegModelSum (q : ℝ → ℂ) (K : ℕ) : ℂ :=
  ∑' p : ℤ × ℤ,
    if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = -(K : ℤ) ∨ p.1 + p.2 = 0 ∨ p.1 + p.2 = -(K : ℤ) then 0 else
      potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
          potentialFourierCoeff q (-(K : ℤ) - p.1 - p.2) /
        (16 * (Real.pi : ℂ) ^ 4 * (p.1 : ℂ) * (-(K : ℤ) - p.1 : ℂ) *
          (p.1 + p.2 : ℂ) * (-(K : ℤ) - p.1 - p.2 : ℂ))

theorem b2NegModelSum_def (q : ℝ → ℂ) (K : ℕ) :
    b2NegModelSum q K =
      ∑' p : ℤ × ℤ,
        if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = -(K : ℤ) ∨ p.1 + p.2 = 0 ∨ p.1 + p.2 = -(K : ℤ) then 0 else
          potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
              potentialFourierCoeff q (-(K : ℤ) - p.1 - p.2) /
            (16 * (Real.pi : ℂ) ^ 4 * (p.1 : ℂ) * (-(K : ℤ) - p.1 : ℂ) *
              (p.1 + p.2 : ℂ) * (-(K : ℤ) - p.1 - p.2 : ℂ)) := by rfl

private lemma norm_int_sub_complex (L m : ℤ) :
    ‖(L : ℂ) - (m : ℂ)‖ = ((|L - m| : ℤ) : ℝ) := by
  rw [← Int.cast_sub, Complex.norm_intCast, Int.cast_abs]

private lemma summable_oneDim_model {q : ℝ → ℂ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume) (L : ℤ) (idx : ℤ → ℤ) :
    Summable (fun m₁ : ℤ ↦
      if m₁ = 0 ∨ m₁ = L then (0 : ℂ) else
        potentialFourierCoeff q m₁ * potentialFourierCoeff q (idx m₁) /
          (4 * (Real.pi : ℂ) ^ 2 * (m₁ : ℂ) * (L - m₁ : ℂ))) := by
  refine Summable.of_norm_bounded ((summable_inv_natAbs_mul_sub L).mul_left
    (potentialFourierSup q ^ 2 / (4 * Real.pi ^ 2))) fun m₁ ↦ ?_
  split_ifs with h
  · simp
  · simp only [norm_div, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast, norm_int_sub_complex]
    have hnum : ‖potentialFourierCoeff q m₁‖ * ‖potentialFourierCoeff q (idx m₁)‖ ≤
        potentialFourierSup q ^ 2 := by
      rw [sq]
      exact mul_le_mul (norm_potentialFourierCoeff_le_sup hq m₁)
        (norm_potentialFourierCoeff_le_sup hq (idx m₁)) (norm_nonneg _)
        (potentialFourierSup_nonneg q)
    refine (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by ring)

/-- Summability of the summand of `a1ModelSum` for $q \in L^1([0, 1])$. -/
theorem summable_a1ModelSum {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) (K : ℕ) :
    Summable (fun m₁ : ℤ ↦
      if m₁ = 0 ∨ m₁ = (K : ℤ) then 0 else
        potentialFourierCoeff q m₁ * potentialFourierCoeff q (-m₁) /
          (4 * (Real.pi : ℂ) ^ 2 * (m₁ : ℂ) * ((K : ℤ) - m₁ : ℂ))) :=
  summable_oneDim_model hq (K : ℤ) Neg.neg

/-- Summability of the summand of `b1ModelSum` for $q \in L^1([0, 1])$. -/
theorem summable_b1ModelSum {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) (K : ℕ) :
    Summable (fun m₁ : ℤ ↦
      if m₁ = 0 ∨ m₁ = (K : ℤ) then 0 else
        potentialFourierCoeff q m₁ * potentialFourierCoeff q ((K : ℤ) - m₁) /
          (4 * (Real.pi : ℂ) ^ 2 * (m₁ : ℂ) * ((K : ℤ) - m₁ : ℂ))) :=
  summable_oneDim_model hq (K : ℤ) ((K : ℤ) - ·)

/-- Summability of the summand of `b1NegModelSum` for $q \in L^1([0, 1])$. -/
theorem summable_b1NegModelSum {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) (K : ℕ) :
    Summable (fun m₁ : ℤ ↦
      if m₁ = 0 ∨ m₁ = -(K : ℤ) then 0 else
        potentialFourierCoeff q m₁ * potentialFourierCoeff q (-(K : ℤ) - m₁) /
          (4 * (Real.pi : ℂ) ^ 2 * (m₁ : ℂ) * (-(K : ℤ) - m₁ : ℂ))) := by
  simpa only [Int.cast_neg] using summable_oneDim_model hq (-(K : ℤ)) (-(K : ℤ) - ·)

private lemma summable_twoDim_model {q : ℝ → ℂ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume) (L : ℤ) :
    Summable (fun p : ℤ × ℤ ↦
      if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = L ∨ p.1 + p.2 = 0 ∨ p.1 + p.2 = L then (0 : ℂ) else
        potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
            potentialFourierCoeff q (L - p.1 - p.2) /
          (16 * (Real.pi : ℂ) ^ 4 * (p.1 : ℂ) * (L - p.1 : ℂ) *
            (p.1 + p.2 : ℂ) * (L - p.1 - p.2 : ℂ))) := by
  let shear : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.1, p.2 - p.1), invFun := fun p ↦ (p.1, p.1 + p.2)
      left_inv := fun ⟨a, b⟩ ↦ by simp, right_inv := fun ⟨a, b⟩ ↦ by simp }
  rw [← shear.summable_iff]
  let g : ℤ → ℝ := fun m ↦ if m = 0 ∨ m = L then (0 : ℝ) else 1 / ((|m| : ℝ) * |L - m|)
  have hg_nonneg : ∀ m : ℤ, 0 ≤ g m := fun m ↦ by dsimp only [g]; split_ifs <;> positivity
  have hprod_sum : Summable (fun p : ℤ × ℤ ↦
      (potentialFourierSup q ^ 3 / (16 * Real.pi ^ 4)) * (g p.1 * g p.2)) :=
    ((summable_inv_natAbs_mul_sub L).mul_of_nonneg (summable_inv_natAbs_mul_sub L)
      hg_nonneg hg_nonneg).mul_left _
  refine Summable.of_norm_bounded hprod_sum fun ⟨a, s⟩ ↦ ?_
  dsimp only [Function.comp_def, shear, Equiv.coe_fn_mk]
  have hadd_c : (a : ℂ) + ((s - a : ℤ) : ℂ) = (s : ℂ) := by push_cast; ring
  have hsub_c : (L : ℂ) - (a : ℂ) - ((s - a : ℤ) : ℂ) = (L : ℂ) - (s : ℂ) := by push_cast; ring
  split_ifs with hcond
  · rw [norm_zero]
    exact mul_nonneg (div_nonneg (pow_nonneg (potentialFourierSup_nonneg q) 3) (by positivity))
      (mul_nonneg (hg_nonneg a) (hg_nonneg s))
  · push Not at hcond
    rcases hcond with ⟨ha0, _, haL, hs0', hsL'⟩
    have hs0 : s ≠ 0 := by omega
    have hsL : s ≠ L := by omega
    have hga : g a = 1 / (|(a : ℝ)| * ((|L - a| : ℤ) : ℝ)) := by simp [g, ha0, haL]
    have hgs : g s = 1 / (|(s : ℝ)| * ((|L - s| : ℤ) : ℝ)) := by simp [g, hs0, hsL]
    rw [hadd_c, hsub_c, hga, hgs]
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast, norm_int_sub_complex]
    have h12 : ‖potentialFourierCoeff q a‖ * ‖potentialFourierCoeff q (s - a)‖ ≤
        potentialFourierSup q * potentialFourierSup q :=
      mul_le_mul (norm_potentialFourierCoeff_le_sup hq a)
        (norm_potentialFourierCoeff_le_sup hq (s - a)) (norm_nonneg _)
        (potentialFourierSup_nonneg q)
    have hnum : ‖potentialFourierCoeff q a‖ * ‖potentialFourierCoeff q (s - a)‖ *
        ‖potentialFourierCoeff q (L - a - (s - a))‖ ≤ potentialFourierSup q ^ 3 :=
      (mul_le_mul h12 (norm_potentialFourierCoeff_le_sup hq (L - a - (s - a))) (norm_nonneg _)
        (mul_nonneg (potentialFourierSup_nonneg q) (potentialFourierSup_nonneg q))).trans_eq
        (by ring)
    refine (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by ring)

/-- Summability of the summand of `b2ModelSum` for $q \in L^1([0, 1])$. -/
theorem summable_b2ModelSum {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) (K : ℕ) :
    Summable (fun p : ℤ × ℤ ↦
      if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = (K : ℤ) ∨ p.1 + p.2 = 0 ∨ p.1 + p.2 = (K : ℤ) then 0 else
        potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
            potentialFourierCoeff q ((K : ℤ) - p.1 - p.2) /
          (16 * (Real.pi : ℂ) ^ 4 * (p.1 : ℂ) * ((K : ℤ) - p.1 : ℂ) *
            (p.1 + p.2 : ℂ) * ((K : ℤ) - p.1 - p.2 : ℂ))) :=
  summable_twoDim_model hq (K : ℤ)

/-- Summability of the summand of `b2NegModelSum` for $q \in L^1([0, 1])$. -/
theorem summable_b2NegModelSum {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) (K : ℕ) :
    Summable (fun p : ℤ × ℤ ↦
      if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = -(K : ℤ) ∨ p.1 + p.2 = 0 ∨ p.1 + p.2 = -(K : ℤ) then 0 else
        potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
            potentialFourierCoeff q (-(K : ℤ) - p.1 - p.2) /
          (16 * (Real.pi : ℂ) ^ 4 * (p.1 : ℂ) * (-(K : ℤ) - p.1 : ℂ) *
            (p.1 + p.2 : ℂ) * (-(K : ℤ) - p.1 - p.2 : ℂ))) := by
  simpa only [Int.cast_neg] using summable_twoDim_model hq (-(K : ℤ))

private def reflectPotential (q : ℝ → ℂ) (x : ℝ) : ℂ := q (1 - x)

private lemma integrableOn_reflectPotential {q : ℝ → ℂ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume) :
    IntegrableOn (reflectPotential q) (Icc (0 : ℝ) 1) volume := by
  have hint : IntervalIntegrable (reflectPotential q) volume 0 1 := by
    change IntervalIntegrable (fun x ↦ q (1 - x)) volume 0 1
    simpa only [sub_self, sub_zero] using
      ((intervalIntegrable_of_integrableOn_unit hq).comp_sub_left 1).symm
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hint
  rwa [IntegrableOn, ← restrict_Ioc_eq_restrict_Icc]

private lemma potentialFourierCoeff_reflectPotential (q : ℝ → ℂ) (n : ℤ) :
    potentialFourierCoeff (reflectPotential q) n = potentialFourierCoeff q (-n) := by
  rw [potentialFourierCoeff_eq_intervalIntegral, potentialFourierCoeff_eq_intervalIntegral]
  have hcongr : (∫ x in (0 : ℝ)..1,
      reflectPotential q x * Complex.exp (-Complex.I * 2 * (n : ℂ) * Real.pi * (x : ℂ))) =
      ∫ x in (0 : ℝ)..1, q (1 - x) *
        Complex.exp (-Complex.I * 2 * ((-n : ℤ) : ℂ) * Real.pi * ((1 - x : ℝ) : ℂ)) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp only [reflectPotential]; congr 1
    have hexp : -Complex.I * 2 * ((-n : ℤ) : ℂ) * Real.pi * ((1 - x : ℝ) : ℂ) =
        (n : ℂ) * (2 * Real.pi * Complex.I) + (-Complex.I * 2 * (n : ℂ) * Real.pi * (x : ℂ)) := by
      push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  rw [hcongr, intervalIntegral.integral_comp_sub_left
    (fun u ↦ q u * Complex.exp (-Complex.I * 2 * ((-n : ℤ) : ℂ) * Real.pi * (u : ℂ))) 1]
  simp

private lemma oscillatoryModulus_reflectPotential_le {q : ℝ → ℂ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume) (K : ℕ) :
    oscillatoryModulus (reflectPotential q) K ≤ 2 * oscillatoryModulus q K := by
  have hbranch : ∀ (n : ℤ),
      (∀ y ∈ Icc (0 : ℝ) 1, ‖oscillatoryIntegral q (-n) y‖ ≤ oscillatoryModulus q K) →
      sSup ((fun x ↦ ‖oscillatoryIntegral (reflectPotential q) n x‖) '' Icc (0 : ℝ) 1) ≤
        2 * oscillatoryModulus q K := fun n hqn ↦ by
    refine csSup_le ((nonempty_Icc.mpr zero_le_one).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    have hcomp : oscillatoryIntegral (reflectPotential q) n x =
        oscillatoryIntegral q (-n) 1 - oscillatoryIntegral q (-n) (1 - x) := by
      rw [oscillatoryIntegral_def]
      have hcongr : (∫ t in (0 : ℝ)..x,
          reflectPotential q t * Complex.exp (Complex.I * 2 * (n : ℂ) * Real.pi * (t : ℂ))) =
          ∫ t in (0 : ℝ)..x, q (1 - t) *
            Complex.exp (Complex.I * 2 * ((-n : ℤ) : ℂ) * Real.pi * ((1 - t : ℝ) : ℂ)) := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        dsimp only [reflectPotential]; congr 1
        have hexp : Complex.I * 2 * ((-n : ℤ) : ℂ) * Real.pi * ((1 - t : ℝ) : ℂ) =
            ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
              (Complex.I * 2 * (n : ℂ) * Real.pi * (t : ℂ)) := by push_cast; ring
        rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
      rw [hcongr, intervalIntegral.integral_comp_sub_left
        (fun u ↦ q u * Complex.exp (Complex.I * 2 * ((-n : ℤ) : ℂ) * Real.pi * (u : ℂ))) 1,
        sub_zero, oscillatoryIntegral_def, oscillatoryIntegral_def]
      have hsub1 : uIcc 0 (1 - x) ⊆ uIcc (0 : ℝ) 1 := by
        rw [uIcc_of_le (by linarith [hx.2]), uIcc_of_le zero_le_one]
        exact Icc_subset_Icc_right (by linarith [hx.1])
      have hsub2 : uIcc (1 - x) 1 ⊆ uIcc (0 : ℝ) 1 := by
        rw [uIcc_of_le (by linarith [hx.1]), uIcc_of_le zero_le_one]
        exact Icc_subset_Icc_left (by linarith [hx.2])
      exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_oscillatory_unit hq (-n)).mono_set hsub1)
        ((intervalIntegrable_oscillatory_unit hq (-n)).mono_set hsub2))
    rw [hcomp]
    have h1x : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    linarith [norm_sub_le (oscillatoryIntegral q (-n) 1) (oscillatoryIntegral q (-n) (1 - x)),
      hqn 1 (right_mem_Icc.mpr zero_le_one), hqn (1 - x) h1x]
  rw [oscillatoryModulus_def]
  exact max_le
    (hbranch (-(K : ℤ)) fun y hy ↦ by
      rw [neg_neg]; exact norm_oscillatoryIntegral_pos_le_oscillatoryModulus hq K hy)
    (hbranch (K : ℤ) fun y hy ↦ norm_oscillatoryIntegral_neg_le_oscillatoryModulus hq K hy)

private lemma b1NegModelSum_eq_reflect (q : ℝ → ℂ) (K : ℕ) :
    b1NegModelSum q K = b1ModelSum (reflectPotential q) K := by
  rw [b1NegModelSum_def, b1ModelSum_def, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun m₁ ↦ ?_
  simp only [Equiv.neg_apply]
  have hiff : (-m₁ = 0 ∨ -m₁ = -(K : ℤ)) ↔ (m₁ = 0 ∨ m₁ = (K : ℤ)) := by omega
  rw [if_congr hiff rfl rfl]
  split_ifs with h
  · rfl
  · have hidx : -(K : ℤ) - -m₁ = -((K : ℤ) - m₁) := by omega
    rw [hidx, potentialFourierCoeff_reflectPotential, potentialFourierCoeff_reflectPotential]
    push_cast; ring

private lemma b2NegModelSum_eq_reflect (q : ℝ → ℂ) (K : ℕ) :
    b2NegModelSum q K = b2ModelSum (reflectPotential q) K := by
  rw [b2NegModelSum_def, b2ModelSum_def, ← ((Equiv.neg ℤ).prodCongr (Equiv.neg ℤ)).tsum_eq]
  refine tsum_congr fun ⟨m₁, m₂⟩ ↦ ?_
  simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.neg_apply]
  have hiff : (-m₁ = 0 ∨ -m₂ = 0 ∨ -m₁ = -(K : ℤ) ∨ -m₁ + -m₂ = 0 ∨ -m₁ + -m₂ = -(K : ℤ)) ↔
      (m₁ = 0 ∨ m₂ = 0 ∨ m₁ = (K : ℤ) ∨ m₁ + m₂ = 0 ∨ m₁ + m₂ = (K : ℤ)) := by omega
  rw [if_congr hiff rfl rfl]
  split_ifs with h
  · rfl
  · have hidx : -(K : ℤ) - -m₁ - -m₂ = -((K : ℤ) - m₁ - m₂) := by omega
    rw [hidx, potentialFourierCoeff_reflectPotential, potentialFourierCoeff_reflectPotential,
      potentialFourierCoeff_reflectPotential]
    push_cast; ring

private lemma integral_mul_eq_tsum_potentialFourierCoeff {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    (∫ x in Icc (0 : ℝ) 1, f x * g x) =
      ∑' k : ℤ, potentialFourierCoeff f (-k) * potentialFourierCoeff g k := by
  obtain ⟨Cf, hCf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  obtain ⟨Cg, hCg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hf_lp : MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
    MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) Cf
      ((ae_restrict_mem measurableSet_Icc).mono hCf)
  have hg_lp : MemLp g 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
    MemLp.of_bound (hg.aestronglyMeasurable measurableSet_Icc) Cg
      ((ae_restrict_mem measurableSet_Icc).mono hCg)
  set F : HillSpace := hf_lp.toLp f
  set G : HillSpace := hg_lp.toLp g
  have hlhs : (∫ x in Icc (0 : ℝ) 1, f x * g x) = ⟪star F, G⟫_ℂ := by
    rw [← hillBilinear_eq_inner_star_left, hillBilinear_def]
    refine integral_congr_ae ?_
    filter_upwards [hf_lp.coeFn_toLp, hg_lp.coeFn_toLp] with x hfx hgx
    rw [hfx, hgx]
  rw [hlhs, ← (hillModeBasis 0).tsum_inner_mul_inner (star F) G]
  refine tsum_congr fun k ↦ ?_
  rw [hillModeBasis_apply, ← hillBilinear_eq_inner_star_left]
  have h1 : hillBilinear F (hillMode 0 k) = potentialFourierCoeff f (-k) := by
    rw [hillBilinear_def, potentialFourierCoeff_eq_setIntegral]
    refine integral_congr_ae ?_
    filter_upwards [hf_lp.coeFn_toLp, coeFn_hillMode 0 k] with x hfx hmx
    rw [hfx, hmx, hillModeFun_def]
    congr 2; push_cast; ring
  have h2 : ⟪hillMode 0 k, G⟫_ℂ = potentialFourierCoeff g k := by
    rw [inner_hillMode_left, potentialFourierCoeff_eq_setIntegral]
    refine integral_congr_ae ?_
    filter_upwards [hg_lp.coeFn_toLp] with x hgx
    rw [hgx]; congr 2; push_cast; ring
  rw [h1, h2]

/-- Periodic primitive $G(x, n) = \int_0^x q(t) e^{-i 2 n \pi t}\,dt - q_n x$
(`main.tex` Eq. (34)). -/
def oscPrim (q : ℝ → ℂ) (n : ℤ) (x : ℝ) : ℂ :=
  oscillatoryIntegral q (-n) x - potentialFourierCoeff q n * (x : ℂ)

/-- Mean-zero periodic primitive $G(x, n) - G_0(n)$ (`main.tex` Eq. (36)). -/
def oscPrimMeanZero (q : ℝ → ℂ) (n : ℤ) (x : ℝ) : ℂ :=
  oscPrim q n x - potentialFourierCoeff (oscPrim q n) 0

private lemma ac_oscPrim {q : ℝ → ℂ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume) (n : ℤ) :
    AbsolutelyContinuousOnInterval (oscPrim q n) 0 1 := by
  have hcoe : ContDiff ℝ 1 (fun x : ℝ ↦ (x : ℂ)) := Complex.ofRealCLM.contDiff
  have hlin : ContDiff ℝ 1 (fun x : ℝ ↦ potentialFourierCoeff q n * (x : ℂ)) := by fun_prop
  exact (absolutelyContinuousOnInterval_oscillatoryIntegral hq (-n)).sub
    hlin.contDiffOn.absolutelyContinuousOnInterval

private lemma ac_oscPrimMeanZero {q : ℝ → ℂ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume) (n : ℤ) :
    AbsolutelyContinuousOnInterval (oscPrimMeanZero q n) 0 1 :=
  (ac_oscPrim hq n).sub ((LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval)

private lemma continuousOn_oscPrimMeanZero {q : ℝ → ℂ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume) (n : ℤ) :
    ContinuousOn (oscPrimMeanZero q n) (Icc (0 : ℝ) 1) := by
  simpa only [uIcc_of_le zero_le_one] using (ac_oscPrimMeanZero hq n).continuousOn

private lemma oscPrim_zero (q : ℝ → ℂ) (n : ℤ) : oscPrim q n 0 = 0 := by simp [oscPrim]

private lemma oscPrim_one (q : ℝ → ℂ) (n : ℤ) : oscPrim q n 1 = 0 := by
  simp [oscPrim, oscillatoryIntegral_one_eq_potentialFourierCoeff]

private lemma oscPrimMeanZero_one_eq_zero_eval (q : ℝ → ℂ) (n : ℤ) :
    oscPrimMeanZero q n 1 = oscPrimMeanZero q n 0 := by
  simp [oscPrimMeanZero, oscPrim_zero, oscPrim_one]

private lemma ae_hasDerivAt_oscPrim {q : ℝ → ℂ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume) (n : ℤ) :
    ∀ᵐ x, x ∈ Icc (0 : ℝ) 1 →
      HasDerivAt (oscPrim q n)
        (q x * Complex.exp (-Complex.I * 2 * (n : ℂ) * Real.pi * x) -
          potentialFourierCoeff q n) x := by
  filter_upwards [ae_hasDerivAt_oscillatoryIntegral hq (-n)] with x hx hxIcc
  have hlin : HasDerivAt (fun t : ℝ ↦ potentialFourierCoeff q n * (t : ℂ))
      (potentialFourierCoeff q n) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (potentialFourierCoeff q n)
  have hexp : Complex.I * 2 * ((-n : ℤ) : ℂ) * Real.pi * x =
      -Complex.I * 2 * (n : ℂ) * Real.pi * x := by push_cast; ring
  have hsub := (hx hxIcc).sub hlin
  rw [hexp] at hsub
  exact hsub

private lemma ae_hasDerivAt_oscPrimMeanZero {q : ℝ → ℂ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume) (n : ℤ) :
    ∀ᵐ x, x ∈ Icc (0 : ℝ) 1 →
      HasDerivAt (oscPrimMeanZero q n)
        (q x * Complex.exp (-Complex.I * 2 * (n : ℂ) * Real.pi * x) -
          potentialFourierCoeff q n) x := by
  filter_upwards [ae_hasDerivAt_oscPrim hq n] with x hx hxIcc
  exact (hx hxIcc).sub_const (potentialFourierCoeff (oscPrim q n) 0)

private lemma potentialFourierCoeff_oscPrimMeanZero {q : ℝ → ℂ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume) (n k : ℤ) :
    potentialFourierCoeff (oscPrimMeanZero q n) k =
      if k = 0 then 0 else
        potentialFourierCoeff q (n + k) / (Complex.I * 2 * Real.pi * (k : ℂ)) := by
  have hcont_p : ContinuousOn (oscPrim q n) (Icc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one] using (ac_oscPrim hq n).continuousOn
  have hp_int : IntegrableOn (oscPrim q n) (Icc (0 : ℝ) 1) volume :=
    hcont_p.integrableOn_Icc
  have heq : oscPrimMeanZero q n = meanZeroPotential (oscPrim q n) :=
    funext fun x ↦ (meanZeroPotential_apply _ x).symm
  rw [heq]
  by_cases hk : k = 0
  · subst hk; simp [potentialFourierCoeff_meanZeroPotential_zero hp_int]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim,
      potentialFourierCoeff_meanZeroPotential_of_ne_zero hp_int hk,
      potentialFourierCoeff_eq_intervalIntegral]
    set ω : ℂ := -Complex.I * 2 * (k : ℂ) * Real.pi
    have hω_ne : ω ≠ 0 := by
      dsimp only [ω]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) two_ne_zero)
        (Int.cast_ne_zero.mpr hk)) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
    let E : ℝ → ℂ := fun x ↦ Complex.exp (ω * (x : ℂ)) / ω
    have hE_deriv : ∀ᵐ x, x ∈ uIoc (0 : ℝ) 1 → HasDerivAt E (Complex.exp (ω * (x : ℂ))) x :=
      Eventually.of_forall fun x _ ↦ hasDerivAt_cexp_div hω_ne x
    have hp_deriv : ∀ᵐ x, x ∈ uIoc (0 : ℝ) 1 →
        HasDerivAt (oscPrim q n)
          (q x * Complex.exp (-Complex.I * 2 * (n : ℂ) * Real.pi * x) -
            potentialFourierCoeff q n) x := by
      filter_upwards [ae_hasDerivAt_oscPrim hq n] with x hx hxu
      rw [uIoc_of_le zero_le_one] at hxu
      exact hx (Ioc_subset_Icc_self hxu)
    have hibp := (ac_oscPrim hq n).integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      (ac_cexp_div ω) hp_deriv hE_deriv
    rw [oscPrim_one, oscPrim_zero, zero_mul, zero_mul, sub_self, zero_sub] at hibp
    have hlhs : (∫ x in (0 : ℝ)..1,
        oscPrim q n x * Complex.exp (-Complex.I * 2 * (k : ℂ) * Real.pi * x)) =
        ∫ x in (0 : ℝ)..1, oscPrim q n x * Complex.exp (ω * (x : ℂ)) :=
      intervalIntegral.integral_congr fun x _ ↦ by dsimp only [ω]
    rw [hlhs, hibp]
    have hcoe : Continuous (fun x : ℝ ↦ (x : ℂ)) := Complex.continuous_ofReal
    have hexp_int0 : (∫ x in (0 : ℝ)..1, Complex.exp (ω * (x : ℂ))) = 0 := by
      have hc : Continuous (fun x : ℝ ↦ Complex.exp (ω * (x : ℂ))) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_cexp_div hω_ne x)
        (hc.intervalIntegrable 0 1)]
      dsimp only [E, ω]
      have h1 : (-Complex.I * 2 * (k : ℂ) * Real.pi) * ((1 : ℝ) : ℂ) =
          ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [h1, Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        sub_self]
    have hq_int : IntervalIntegrable
        (fun x ↦ q x * Complex.exp (-Complex.I * 2 * ((n + k : ℤ) : ℂ) * Real.pi * x))
        volume 0 1 := by
      refine (intervalIntegrable_congr fun x _ ↦ ?_).mp
        (intervalIntegrable_oscillatory_unit hq (-(n + k)))
      congr 2; push_cast; ring
    have hc_int : IntervalIntegrable
        (fun x ↦ potentialFourierCoeff q n * Complex.exp (ω * (x : ℂ))) volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have hcongr : (∫ x in (0 : ℝ)..1,
        (q x * Complex.exp (-Complex.I * 2 * (n : ℂ) * Real.pi * x) -
          potentialFourierCoeff q n) * E x) =
        ∫ x in (0 : ℝ)..1, (1 / ω) *
          (q x * Complex.exp (-Complex.I * 2 * ((n + k : ℤ) : ℂ) * Real.pi * x) -
            potentialFourierCoeff q n * Complex.exp (ω * (x : ℂ))) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp only [E, ω]
      have hexp : Complex.exp (-Complex.I * 2 * (n : ℂ) * Real.pi * (x : ℂ)) *
          Complex.exp ((-Complex.I * 2 * (k : ℂ) * Real.pi) * (x : ℂ)) =
          Complex.exp (-Complex.I * 2 * ((n + k : ℤ) : ℂ) * Real.pi * (x : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [← hexp]; ring
    rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hq_int hc_int,
      intervalIntegral.integral_const_mul, hexp_int0, mul_zero, sub_zero,
      ← potentialFourierCoeff_eq_intervalIntegral]
    dsimp only [ω]; field_simp [hω_ne]

private lemma norm_oscPrimMeanZero_zero_le {q : ℝ → ℂ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume)
    (hq₀ : potentialFourierCoeff q 0 = 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖oscPrimMeanZero q 0 x‖ ≤ 2 * ∫ t in Icc (0 : ℝ) 1, ‖q t‖ := by
  have hp_le : ∀ y ∈ Icc (0 : ℝ) 1, ‖oscPrim q 0 y‖ ≤ ∫ t in Icc (0 : ℝ) 1, ‖q t‖ := fun y hy ↦ by
    have heq : oscPrim q 0 y = oscillatoryIntegral q 0 y := by simp [oscPrim, hq₀]
    rw [heq, oscillatoryIntegral_def]
    have hnorm : ∀ t : ℝ,
        ‖q t * Complex.exp (Complex.I * 2 * ((0 : ℤ) : ℂ) * Real.pi * t)‖ = ‖q t‖ :=
      fun t ↦ by simp
    refine (intervalIntegral.norm_integral_le_integral_norm hy.1).trans ?_
    simp_rw [hnorm]
    refine (intervalIntegral.integral_mono_interval le_rfl hy.1 hy.2
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (intervalIntegrable_of_integrableOn_unit hq.norm)).trans_eq ?_
    rw [intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc]
  have hc_le : ‖potentialFourierCoeff (oscPrim q 0) 0‖ ≤ ∫ t in Icc (0 : ℝ) 1, ‖q t‖ := by
    rw [potentialFourierCoeff_def]
    exact TauCeti.norm_fourierCoeffOn_le zero_lt_one (fun y hy ↦ hp_le y (Ioc_subset_Icc_self hy)) 0
  dsimp only [oscPrimMeanZero]
  linarith [norm_sub_le (oscPrim q 0 x) (potentialFourierCoeff (oscPrim q 0) 0), hp_le x hx]

private lemma norm_oscPrimMeanZero_nat_le {q : ℝ → ℂ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume) (K : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖oscPrimMeanZero q (K : ℤ) x‖ ≤ 4 * oscillatoryModulus q K := by
  have hp_le : ∀ y ∈ Icc (0 : ℝ) 1, ‖oscPrim q (K : ℤ) y‖ ≤ 2 * oscillatoryModulus q K :=
    fun y hy ↦ by
      dsimp only [oscPrim]
      have h1 := norm_oscillatoryIntegral_neg_le_oscillatoryModulus hq K hy
      have h2 : ‖potentialFourierCoeff q (K : ℤ) * (y : ℂ)‖ ≤ oscillatoryModulus q K := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.1]
        exact (mul_le_mul (norm_potentialFourierCoeff_le_oscillatoryModulus hq K) hy.2 hy.1
          (oscillatoryModulus_nonneg q K)).trans_eq (mul_one _)
      linarith [norm_sub_le (oscillatoryIntegral q (-(K : ℤ)) y)
        (potentialFourierCoeff q (K : ℤ) * (y : ℂ))]
  have hc_le : ‖potentialFourierCoeff (oscPrim q (K : ℤ)) 0‖ ≤ 2 * oscillatoryModulus q K := by
    rw [potentialFourierCoeff_def]
    exact TauCeti.norm_fourierCoeffOn_le zero_lt_one
      (fun y hy ↦ hp_le y (Ioc_subset_Icc_self hy)) 0
  dsimp only [oscPrimMeanZero]
  linarith [norm_sub_le (oscPrim q (K : ℤ) x) (potentialFourierCoeff (oscPrim q (K : ℤ)) 0),
    hp_le x hx]

private lemma potentialFourierCoeff_mul_cexp (F : ℝ → ℂ) (N k : ℤ) :
    potentialFourierCoeff
        (fun x ↦ F x * Complex.exp (-Complex.I * 2 * (N : ℂ) * Real.pi * x)) k =
      potentialFourierCoeff F (N + k) := by
  rw [potentialFourierCoeff_eq_setIntegral, potentialFourierCoeff_eq_setIntegral]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
  rw [mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

private lemma ac_sq_unit {f : ℝ → ℂ} (hf : AbsolutelyContinuousOnInterval f 0 1) :
    AbsolutelyContinuousOnInterval (fun x ↦ f x ^ 2) 0 1 := by
  have h : AbsolutelyContinuousOnInterval (fun x ↦ f x • f x) 0 1 := hf.smul hf
  simpa only [sq, smul_eq_mul] using h

private lemma ae_hasDerivAt_sq_unit {f f' : ℝ → ℂ}
    (hd : ∀ᵐ x, x ∈ Icc (0 : ℝ) 1 → HasDerivAt f (f' x) x) :
    ∀ᵐ x, x ∈ uIoc (0 : ℝ) 1 → HasDerivAt (fun x ↦ f x ^ 2) (2 * f x * f' x) x := by
  filter_upwards [hd] with x hx hxu
  rw [uIoc_of_le zero_le_one] at hxu
  have h := hx (Ioc_subset_Icc_self hxu)
  convert h.mul h using 1
  · ext t; exact sq (f t)
  · ring

private lemma integral_sq_mul_cexp_ibp {f f' : ℝ → ℂ}
    (hf : AbsolutelyContinuousOnInterval f 0 1) (h01 : f 1 = f 0)
    (hd : ∀ᵐ x, x ∈ Icc (0 : ℝ) 1 → HasDerivAt f (f' x) x) {m : ℤ} (hm : m ≠ 0) :
    (∫ x in Icc (0 : ℝ) 1,
        f x ^ 2 * Complex.exp (Complex.I * 2 * (m : ℂ) * Real.pi * x)) =
      -(1 / (Complex.I * 2 * (m : ℂ) * Real.pi)) *
        ∫ x in (0 : ℝ)..1,
          (2 * f x * f' x) * Complex.exp (Complex.I * 2 * (m : ℂ) * Real.pi * x) := by
  set ω : ℂ := Complex.I * 2 * (m : ℂ) * Real.pi
  have hω_ne : ω ≠ 0 := by
    dsimp only [ω]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero two_ne_zero)
      (Int.cast_ne_zero.mpr hm)) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  let E : ℝ → ℂ := fun x ↦ Complex.exp (ω * (x : ℂ)) / ω
  have hE_ac : AbsolutelyContinuousOnInterval E 0 1 := ac_cexp_div ω
  have hE_deriv : ∀ᵐ x, x ∈ uIoc (0 : ℝ) 1 → HasDerivAt E (Complex.exp (ω * (x : ℂ))) x :=
    Eventually.of_forall fun x _ ↦ hasDerivAt_cexp_div hω_ne x
  have hE10 : E 1 = E 0 := by
    dsimp only [E, ω]
    have h1 : (Complex.I * 2 * (m : ℂ) * Real.pi) * ((1 : ℝ) : ℂ) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [h1, Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hibp := (ac_sq_unit hf).integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hE_ac
    (ae_hasDerivAt_sq_unit hd) hE_deriv
  rw [h01, hE10, sub_self, zero_sub] at hibp
  rw [← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le zero_le_one]
  have hlhs : (∫ x in (0 : ℝ)..1,
      f x ^ 2 * Complex.exp (Complex.I * 2 * (m : ℂ) * Real.pi * x)) =
      ∫ x in (0 : ℝ)..1, f x ^ 2 * Complex.exp (ω * (x : ℂ)) :=
    intervalIntegral.integral_congr fun x _ ↦ by dsimp only [ω]
  have hrhs : (∫ x in (0 : ℝ)..1, (2 * f x * f' x) * E x) =
      (1 / ω) * ∫ x in (0 : ℝ)..1,
        (2 * f x * f' x) * Complex.exp (Complex.I * 2 * (m : ℂ) * Real.pi * x) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by dsimp only [E, ω]; ring
  rw [hlhs, hibp, hrhs, neg_mul]

/-- Sharp $O(\mathrm{oscillatoryModulus}(q, K) / K)$ estimate for `b1ModelSum q K` when
$q \in L^1([0, 1])$ has mean $q_0 = 0$. -/
theorem exists_norm_b1ModelSum_le {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hq₀ : potentialFourierCoeff q 0 = 0) :
    ∃ C > 0, ∀ K : ℕ, 1 ≤ K →
      ‖b1ModelSum q K‖ ≤ C * oscillatoryModulus q K / (K : ℝ) := by
  let L : ℝ := ∫ t in Icc (0 : ℝ) 1, ‖q t‖
  have hL_nonneg : 0 ≤ L := integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨4 * L / Real.pi + 1, by positivity, fun K hK ↦ ?_⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  let F : ℝ → ℂ := oscPrimMeanZero q 0
  have hF_cont : ContinuousOn F (Icc (0 : ℝ) 1) := continuousOn_oscPrimMeanZero hq 0
  have hcoe : Continuous (fun x : ℝ ↦ (x : ℂ)) := Complex.continuous_ofReal
  have hg_cont : ContinuousOn
      (fun x ↦ F x * Complex.exp (-Complex.I * 2 * ((K : ℤ) : ℂ) * Real.pi * x))
      (Icc (0 : ℝ) 1) := hF_cont.mul (Continuous.continuousOn (by fun_prop))
  have hseries : (∫ x in Icc (0 : ℝ) 1,
      F x ^ 2 * Complex.exp (Complex.I * 2 * ((-(K : ℤ) : ℤ) : ℂ) * Real.pi * x)) =
      -b1ModelSum q K := by
    have hcongr : (∫ x in Icc (0 : ℝ) 1,
        F x ^ 2 * Complex.exp (Complex.I * 2 * ((-(K : ℤ) : ℤ) : ℂ) * Real.pi * x)) =
        ∫ x in Icc (0 : ℝ) 1,
          F x * (F x * Complex.exp (-Complex.I * 2 * ((K : ℤ) : ℂ) * Real.pi * x)) :=
      setIntegral_congr_fun measurableSet_Icc fun x _ ↦ by
        rw [sq, mul_assoc]; congr 3; push_cast; ring
    rw [hcongr, integral_mul_eq_tsum_potentialFourierCoeff hF_cont hg_cont]
    simp_rw [potentialFourierCoeff_mul_cexp]
    rw [← (Equiv.neg ℤ).tsum_eq, b1ModelSum_def, ← tsum_neg]
    refine tsum_congr fun m₁ ↦ ?_
    simp only [Equiv.neg_apply, neg_neg]
    have hsub : (K : ℤ) + -m₁ = (K : ℤ) - m₁ := by omega
    rw [hsub]
    dsimp only [F]
    rw [potentialFourierCoeff_oscPrimMeanZero hq 0 m₁,
      potentialFourierCoeff_oscPrimMeanZero hq 0 ((K : ℤ) - m₁)]
    by_cases hm : m₁ = 0 ∨ m₁ = (K : ℤ)
    · rcases hm with rfl | rfl <;> simp
    · push Not at hm
      have hKm : (K : ℤ) - m₁ ≠ 0 := sub_ne_zero.mpr hm.2.symm
      simp only [hm.1, hm.2, hKm, or_self, ↓reduceIte, zero_add, Int.cast_sub]
      have hm_c : (m₁ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm.1
      have hKm_c : ((K : ℤ) : ℂ) - (m₁ : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hm.2.symm)
      have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      field_simp [hm_c, hKm_c, hpi_c, Complex.I_ne_zero]
      rw [Complex.I_sq]; ring
  have hF_deriv : ∀ᵐ x, x ∈ Icc (0 : ℝ) 1 → HasDerivAt F (q x) x := by
    filter_upwards [ae_hasDerivAt_oscPrimMeanZero hq 0] with x hx hxIcc
    simpa [hq₀] using hx hxIcc
  have hibp1 := integral_sq_mul_cexp_ibp (ac_oscPrimMeanZero hq 0)
    (oscPrimMeanZero_one_eq_zero_eval q 0) hF_deriv
    (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr (by omega)) : -(K : ℤ) ≠ 0)
  have hibp2 : (∫ x in (0 : ℝ)..1,
      F x * (q x * Complex.exp (Complex.I * 2 * ((-(K : ℤ) : ℤ) : ℂ) * Real.pi * x))) =
      F 1 * oscillatoryIntegral q (-(K : ℤ)) 1 -
        ∫ x in (0 : ℝ)..1, q x * oscillatoryIntegral q (-(K : ℤ)) x := by
    have hFu : ∀ᵐ x, x ∈ uIoc (0 : ℝ) 1 → HasDerivAt F (q x) x := by
      filter_upwards [hF_deriv] with x hx hxu
      rw [uIoc_of_le zero_le_one] at hxu; exact hx (Ioc_subset_Icc_self hxu)
    have hWu : ∀ᵐ x, x ∈ uIoc (0 : ℝ) 1 →
        HasDerivAt (oscillatoryIntegral q (-(K : ℤ)))
          (q x * Complex.exp (Complex.I * 2 * ((-(K : ℤ) : ℤ) : ℂ) * Real.pi * x)) x := by
      filter_upwards [ae_hasDerivAt_oscillatoryIntegral hq (-(K : ℤ))] with x hx hxu
      rw [uIoc_of_le zero_le_one] at hxu; exact hx (Ioc_subset_Icc_self hxu)
    simpa only [oscillatoryIntegral_zero_right, mul_zero, sub_zero] using
      (ac_oscPrimMeanZero hq 0).integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
        (absolutelyContinuousOnInterval_oscillatoryIntegral hq (-(K : ℤ))) hFu hWu
  have hpull : (∫ x in (0 : ℝ)..1,
      (2 * F x * q x) * Complex.exp (Complex.I * 2 * ((-(K : ℤ) : ℤ) : ℂ) * Real.pi * x)) =
      2 * ∫ x in (0 : ℝ)..1,
        F x * (q x * Complex.exp (Complex.I * 2 * ((-(K : ℤ) : ℤ) : ℂ) * Real.pi * x)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have hint_norm : ‖∫ x in (0 : ℝ)..1, q x * oscillatoryIntegral q (-(K : ℤ)) x‖ ≤
      L * oscillatoryModulus q K := by
    rw [intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc]
    refine (norm_integral_le_of_norm_le (hq.norm.mul_const (oscillatoryModulus q K)) ?_).trans_eq
      (integral_mul_const _ _)
    exact (ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (norm_oscillatoryIntegral_neg_le_oscillatoryModulus hq K hx) (norm_nonneg _)
  have hF1_W1 : ‖F 1 * oscillatoryIntegral q (-(K : ℤ)) 1‖ ≤ 2 * L * oscillatoryModulus q K := by
    rw [norm_mul]
    exact mul_le_mul (norm_oscPrimMeanZero_zero_le hq hq₀ (right_mem_Icc.mpr zero_le_one))
      (norm_oscillatoryIntegral_neg_le_oscillatoryModulus hq K (right_mem_Icc.mpr zero_le_one))
      (norm_nonneg _) (by positivity)
  have hden_norm : ‖-(1 / (Complex.I * 2 * ((-(K : ℤ) : ℤ) : ℂ) * Real.pi))‖ =
      1 / (2 * Real.pi * (K : ℝ)) := by
    simp only [norm_neg, norm_div, norm_one, norm_mul, Complex.norm_I, Complex.norm_ofNat,
      Int.cast_neg, Int.cast_natCast, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]; ring
  have hb1_eq : ‖b1ModelSum q K‖ = (1 / (2 * Real.pi * (K : ℝ))) *
      (2 * ‖F 1 * oscillatoryIntegral q (-(K : ℤ)) 1 -
        ∫ x in (0 : ℝ)..1, q x * oscillatoryIntegral q (-(K : ℤ)) x‖) := by
    have h1 := congrArg Norm.norm hseries.symm
    rw [norm_neg] at h1
    rw [h1, hibp1, hpull, hibp2, norm_mul, hden_norm, norm_mul, Complex.norm_ofNat]
  rw [hb1_eq]
  have hsub_le : ‖F 1 * oscillatoryIntegral q (-(K : ℤ)) 1 -
      ∫ x in (0 : ℝ)..1, q x * oscillatoryIntegral q (-(K : ℤ)) x‖ ≤
      3 * L * oscillatoryModulus q K := by
    linarith [norm_sub_le (F 1 * oscillatoryIntegral q (-(K : ℤ)) 1)
      (∫ x in (0 : ℝ)..1, q x * oscillatoryIntegral q (-(K : ℤ)) x), hF1_W1, hint_norm]
  have hbnd3 : (1 / (2 * Real.pi * (K : ℝ))) *
      (2 * ‖F 1 * oscillatoryIntegral q (-(K : ℤ)) 1 -
        ∫ x in (0 : ℝ)..1, q x * oscillatoryIntegral q (-(K : ℤ)) x‖) ≤
      (3 * L / Real.pi) * oscillatoryModulus q K / (K : ℝ) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub_le zero_le_two)
      (by positivity)).trans_eq ?_
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hK0 : (K : ℝ) ≠ 0 := hK_pos.ne'
    field_simp
  refine hbnd3.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (oscillatoryModulus_nonneg q K)) hK_pos.le)
  have hle : 3 * L / Real.pi ≤ 4 * L / Real.pi := by gcongr; linarith
  linarith

/-- Sharp $O(\mathrm{oscillatoryModulus}(q, K) / K)$ estimate for `b1NegModelSum q K` when
$q \in L^1([0, 1])$ has mean $q_0 = 0$. -/
theorem exists_norm_b1NegModelSum_le {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hq₀ : potentialFourierCoeff q 0 = 0) :
    ∃ C > 0, ∀ K : ℕ, 1 ≤ K →
      ‖b1NegModelSum q K‖ ≤ C * oscillatoryModulus q K / (K : ℝ) := by
  have hq_r : IntegrableOn (reflectPotential q) (Icc (0 : ℝ) 1) volume :=
    integrableOn_reflectPotential hq
  have hq₀_r : potentialFourierCoeff (reflectPotential q) 0 = 0 := by
    rw [potentialFourierCoeff_reflectPotential, neg_zero, hq₀]
  obtain ⟨C₀, hC₀, hbnd⟩ := exists_norm_b1ModelSum_le hq_r hq₀_r
  refine ⟨2 * C₀, by positivity, fun K hK ↦ ?_⟩
  rw [b1NegModelSum_eq_reflect]
  have h1 : ‖b1ModelSum (reflectPotential q) K‖ ≤ C₀ * (2 * oscillatoryModulus q K) / (K : ℝ) :=
    (hbnd K hK).trans (by gcongr; exact oscillatoryModulus_reflectPotential_le hq K)
  exact h1.trans_eq (by ring)

/-- Exact integral representation of `a1ModelSum` (`main.tex` Eq. (33) repaired with the minus
sign on the integral and the $m_1 = -K$ boundary term). -/
theorem a1ModelSum_eq_integral_add_negK {q : ℝ → ℂ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume)
    (hq₀ : potentialFourierCoeff q 0 = 0) {K : ℕ} (hK : 1 ≤ K) :
    a1ModelSum q K =
      -(∫ x in Icc (0 : ℝ) 1,
        oscPrimMeanZero q (K : ℤ) x ^ 2 *
          Complex.exp (Complex.I * 2 * ((2 * (K : ℤ) : ℤ) : ℂ) * Real.pi * x)) +
        potentialFourierCoeff q (-(K : ℤ)) * potentialFourierCoeff q (K : ℤ) /
          (4 * (Real.pi : ℂ) ^ 2 * ((-(K : ℤ) : ℤ) : ℂ) * ((K : ℤ) - -(K : ℤ) : ℂ)) := by
  let u : ℤ → ℂ := fun m₁ ↦
    if m₁ = 0 ∨ m₁ = (K : ℤ) then 0 else
      potentialFourierCoeff q m₁ * potentialFourierCoeff q (-m₁) /
        (4 * (Real.pi : ℂ) ^ 2 * (m₁ : ℂ) * ((K : ℤ) - m₁ : ℂ))
  let v : ℤ → ℂ := fun m₁ ↦ if m₁ = -(K : ℤ) then 0 else u m₁
  have hsingle_sum : Summable (fun m₁ : ℤ ↦ if m₁ = -(K : ℤ) then u (-(K : ℤ)) else 0) :=
    summable_of_ne_finset_zero (s := {-(K : ℤ)}) fun m₁ hm₁ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_singleton.mpr h) hm₁
  have huv_eq : ∀ m₁ : ℤ, u m₁ = v m₁ + (if m₁ = -(K : ℤ) then u (-(K : ℤ)) else 0) := fun m₁ ↦ by
    dsimp only [v]; by_cases h : m₁ = -(K : ℤ) <;> simp [h]
  have hv_sum : Summable v := by
    have hv_eq : v = fun m₁ ↦ u m₁ - (if m₁ = -(K : ℤ) then u (-(K : ℤ)) else 0) := by
      ext m₁; rw [huv_eq]; ring
    rw [hv_eq]; exact (summable_a1ModelSum hq K).sub hsingle_sum
  have ha1_split : a1ModelSum q K = (∑' m₁ : ℤ, v m₁) + u (-(K : ℤ)) := by
    rw [a1ModelSum_def]
    change (∑' m₁ : ℤ, u m₁) = (∑' m₁ : ℤ, v m₁) + u (-(K : ℤ))
    rw [tsum_congr huv_eq, hv_sum.tsum_add hsingle_sum, tsum_ite_eq]
  have hu_negK_eq : u (-(K : ℤ)) =
      potentialFourierCoeff q (-(K : ℤ)) * potentialFourierCoeff q (K : ℤ) /
        (4 * (Real.pi : ℂ) ^ 2 * ((-(K : ℤ) : ℤ) : ℂ) * ((K : ℤ) - -(K : ℤ) : ℂ)) := by
    dsimp only [u]
    have hcond : ¬ (-(K : ℤ) = 0 ∨ -(K : ℤ) = (K : ℤ)) := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ (hcond h).elim, neg_neg]; push_cast; rfl
  rw [ha1_split, hu_negK_eq]; congr 1
  let F : ℝ → ℂ := oscPrimMeanZero q (K : ℤ)
  have hF_cont : ContinuousOn F (Icc (0 : ℝ) 1) := continuousOn_oscPrimMeanZero hq (K : ℤ)
  have hcoe : Continuous (fun x : ℝ ↦ (x : ℂ)) := Complex.continuous_ofReal
  have hg_cont : ContinuousOn
      (fun x ↦ F x * Complex.exp (-Complex.I * 2 * ((-2 * (K : ℤ) : ℤ) : ℂ) * Real.pi * x))
      (Icc (0 : ℝ) 1) := hF_cont.mul (Continuous.continuousOn (by fun_prop))
  have hint_eq : (∫ x in Icc (0 : ℝ) 1,
      F x ^ 2 * Complex.exp (Complex.I * 2 * ((2 * (K : ℤ) : ℤ) : ℂ) * Real.pi * x)) =
      ∑' m₁ : ℤ,
        potentialFourierCoeff F (m₁ - (K : ℤ)) * potentialFourierCoeff F (-m₁ - (K : ℤ)) := by
    have hcongr : (∫ x in Icc (0 : ℝ) 1,
        F x ^ 2 * Complex.exp (Complex.I * 2 * ((2 * (K : ℤ) : ℤ) : ℂ) * Real.pi * x)) =
        ∫ x in Icc (0 : ℝ) 1,
          F x * (F x *
            Complex.exp (-Complex.I * 2 * ((-2 * (K : ℤ) : ℤ) : ℂ) * Real.pi * x)) :=
      setIntegral_congr_fun measurableSet_Icc fun x _ ↦ by
        rw [sq, mul_assoc]; congr 3; push_cast; ring
    rw [hcongr, integral_mul_eq_tsum_potentialFourierCoeff hF_cont hg_cont]
    simp_rw [potentialFourierCoeff_mul_cexp]; rw [← (Equiv.subLeft (K : ℤ)).tsum_eq]
    refine tsum_congr fun m₁ ↦ ?_
    simp only [Equiv.subLeft_apply]
    rw [show -((K : ℤ) - m₁) = m₁ - (K : ℤ) by omega,
      show -2 * (K : ℤ) + ((K : ℤ) - m₁) = -m₁ - (K : ℤ) by omega]
  rw [hint_eq, ← tsum_neg]
  have hv_neg : Summable (fun m₁ : ℤ ↦ v (-m₁)) := (Equiv.neg ℤ).summable_iff.mpr hv_sum
  have hv_neg_eq : (∑' m₁ : ℤ, v (-m₁)) = ∑' m₁ : ℤ, v m₁ := (Equiv.neg ℤ).tsum_eq v
  refine mul_left_cancel₀ two_ne_zero ?_
  have hlhs : 2 * (∑' m₁ : ℤ, v m₁) = ∑' m₁ : ℤ, (v m₁ + v (-m₁)) := by
    rw [hv_sum.tsum_add hv_neg, hv_neg_eq]; ring
  rw [hlhs, ← tsum_mul_left]
  refine tsum_congr fun m₁ ↦ ?_
  dsimp only [F, v, u]
  rw [potentialFourierCoeff_oscPrimMeanZero hq (K : ℤ) (m₁ - (K : ℤ)),
    potentialFourierCoeff_oscPrimMeanZero hq (K : ℤ) (-m₁ - (K : ℤ))]
  by_cases hm : m₁ = 0 ∨ m₁ = (K : ℤ) ∨ m₁ = -(K : ℤ)
  · rcases hm with rfl | rfl | rfl
    · simp [show -(K : ℤ) ≠ 0 by omega, hq₀]
    · simp
    · simp
  · push Not at hm; rcases hm with ⟨hm0, hmK, hmnegK⟩
    have h1 : m₁ - (K : ℤ) ≠ 0 := sub_ne_zero.mpr hmK
    have h2 : -m₁ - (K : ℤ) ≠ 0 := by omega
    have hn0 : -m₁ ≠ 0 := neg_ne_zero.mpr hm0
    have hnK : -m₁ ≠ (K : ℤ) := by omega
    have hnnegK : -m₁ ≠ -(K : ℤ) := by omega
    simp only [hmnegK, hm0, hmK, hnnegK, hn0, hnK, h1, h2, or_self, ↓reduceIte, neg_neg]
    rw [show (K : ℤ) + (m₁ - (K : ℤ)) = m₁ by omega,
      show (K : ℤ) + (-m₁ - (K : ℤ)) = -m₁ by omega]; push_cast
    have hm_c : (m₁ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm0
    have hKm_c : (K : ℂ) - (m₁ : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hmK.symm
    have hKpm_c : (K : ℂ) + (m₁ : ℂ) ≠ 0 := by exact_mod_cast (show (K : ℤ) + m₁ ≠ 0 by omega)
    have hmK_c : (m₁ : ℂ) - (K : ℂ) ≠ 0 := by exact_mod_cast h1
    have hnmK_c : -(m₁ : ℂ) - (K : ℂ) ≠ 0 := by exact_mod_cast h2
    have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    field_simp [hm_c, hKm_c, hKpm_c, hmK_c, hnmK_c, hpi_c, Complex.I_ne_zero]
    rw [Complex.I_sq]; ring

/-- Sharp $O(\mathrm{oscillatoryModulus}(q, K) / K)$ estimate for `a1ModelSum q K` when
$q \in L^1([0, 1])$ has mean $q_0 = 0$. -/
theorem exists_norm_a1ModelSum_le {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hq₀ : potentialFourierCoeff q 0 = 0) :
    ∃ C > 0, ∀ K : ℕ, 1 ≤ K →
      ‖a1ModelSum q K‖ ≤ C * oscillatoryModulus q K / (K : ℝ) := by
  let L : ℝ := ∫ t in Icc (0 : ℝ) 1, ‖q t‖
  have hL_nonneg : 0 ≤ L := integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨5 * L / Real.pi + 1, by positivity, fun K hK ↦ ?_⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
  let F : ℝ → ℂ := oscPrimMeanZero q (K : ℤ)
  have hibp := integral_sq_mul_cexp_ibp (ac_oscPrimMeanZero hq (K : ℤ))
    (oscPrimMeanZero_one_eq_zero_eval q (K : ℤ)) (ae_hasDerivAt_oscPrimMeanZero hq (K : ℤ))
    (show (2 * (K : ℤ) : ℤ) ≠ 0 by omega)
  have hv_norm : ‖∫ x in Icc (0 : ℝ) 1,
      F x ^ 2 * Complex.exp (Complex.I * 2 * ((2 * (K : ℤ) : ℤ) : ℂ) * Real.pi * x)‖ ≤
      (4 * L / Real.pi) * oscillatoryModulus q K / (K : ℝ) := by
    rw [hibp, norm_mul]
    have hden : ‖-(1 / (Complex.I * 2 * ((2 * (K : ℤ) : ℤ) : ℂ) * Real.pi))‖ =
        1 / (4 * Real.pi * (K : ℝ)) := by
      simp only [norm_neg, norm_div, norm_one, norm_mul, Complex.norm_I, Complex.norm_ofNat,
        Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Complex.norm_natCast,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]; ring
    rw [hden, intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc]
    have hdom_int : IntegrableOn
        (fun x ↦ 8 * oscillatoryModulus q K * (‖q x‖ + L)) (Icc (0 : ℝ) 1) volume :=
      (hq.norm.add (integrableOn_const (hs := measure_Icc_lt_top.ne))).const_mul _
    have hint_le : ‖∫ x in Icc (0 : ℝ) 1,
        (2 * F x *
          (q x * Complex.exp (-Complex.I * 2 * ((K : ℤ) : ℂ) * Real.pi * x) -
            potentialFourierCoeff q (K : ℤ))) *
          Complex.exp (Complex.I * 2 * ((2 * (K : ℤ) : ℤ) : ℂ) * Real.pi * x)‖ ≤
        16 * L * oscillatoryModulus q K := by
      refine (norm_integral_le_of_norm_le hdom_int ?_).trans (by
        rw [integral_const_mul, integral_add hq.norm
          (integrableOn_const (hs := measure_Icc_lt_top.ne))]
        simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, subset_univ,
          inf_of_le_right, Real.volume_real_Icc, sub_zero, zero_le_one, sup_of_le_left,
          smul_eq_mul, one_mul]
        exact le_of_eq (by ring))
      refine (ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ ?_
      have hexp1 : ‖Complex.exp (-Complex.I * 2 * ((K : ℤ) : ℂ) * Real.pi * x)‖ = 1 := by
        rw [show -Complex.I * 2 * ((K : ℤ) : ℂ) * Real.pi * x =
            Complex.I * 2 * ((-(K : ℤ) : ℤ) : ℂ) * Real.pi * x by push_cast; ring,
          norm_cexp_two_pi_int_mul]
      rw [norm_mul, norm_cexp_two_pi_int_mul, mul_one, norm_mul, norm_mul, Complex.norm_ofNat]
      have hF_le : ‖F x‖ ≤ 4 * oscillatoryModulus q K := norm_oscPrimMeanZero_nat_le hq K hx
      have hderiv_le : ‖q x * Complex.exp (-Complex.I * 2 * ((K : ℤ) : ℂ) * Real.pi * x) -
          potentialFourierCoeff q (K : ℤ)‖ ≤ ‖q x‖ + L :=
        (norm_sub_le _ _).trans (by
          rw [norm_mul, hexp1, mul_one]; gcongr; exact norm_potentialFourierCoeff_le_l1 hq _)
      exact (mul_le_mul (show 2 * ‖F x‖ ≤ 2 * (4 * oscillatoryModulus q K) by linarith)
        hderiv_le (norm_nonneg _)
        (mul_nonneg zero_le_two (by
          exact mul_nonneg (by positivity) (oscillatoryModulus_nonneg q K)))).trans_eq (by ring)
    refine (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq ?_
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hK0 : (K : ℝ) ≠ 0 := hK_pos.ne'
    field_simp; ring
  have hu_negK : ‖potentialFourierCoeff q (-(K : ℤ)) * potentialFourierCoeff q (K : ℤ) /
      (4 * (Real.pi : ℂ) ^ 2 * ((-(K : ℤ) : ℤ) : ℂ) * ((K : ℤ) - -(K : ℤ) : ℂ))‖ ≤
      (L / Real.pi) * oscillatoryModulus q K / (K : ℝ) := by
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast]
    have hsub_norm : ‖((K : ℤ) : ℂ) - -((K : ℤ) : ℂ)‖ = 2 * (K : ℝ) := by
      have : ((K : ℤ) : ℂ) - -((K : ℤ) : ℂ) = ((2 * (K : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hm_abs : |((-(K : ℤ) : ℤ) : ℝ)| = (K : ℝ) := by
      push_cast; rw [abs_neg, abs_of_pos hK_pos]
    rw [hsub_norm, hm_abs]
    have hnum : ‖potentialFourierCoeff q (-(K : ℤ))‖ * ‖potentialFourierCoeff q (K : ℤ)‖ ≤
        L * oscillatoryModulus q K :=
      mul_le_mul (norm_potentialFourierCoeff_le_l1 hq _)
        (norm_potentialFourierCoeff_le_oscillatoryModulus hq K) (norm_nonneg _) hL_nonneg
    have hden_ge : Real.pi * (K : ℝ) ≤ 4 * Real.pi ^ 2 * (K : ℝ) * (2 * (K : ℝ)) := by
      have hpi1 : 1 ≤ Real.pi := by linarith [Real.two_le_pi]
      have h1 : Real.pi ≤ 8 * Real.pi ^ 2 * (K : ℝ) := by
        have hpi2 : Real.pi ≤ Real.pi ^ 2 := by nlinarith
        nlinarith
      nlinarith
    exact ((div_le_div_of_nonneg_right hnum (by positivity)).trans
      (div_le_div_of_nonneg_left (mul_nonneg hL_nonneg (oscillatoryModulus_nonneg q K))
        (by positivity) hden_ge)).trans_eq (by ring)
  rw [a1ModelSum_eq_integral_add_negK hq hq₀ hK]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  have h5 : ‖∫ x in Icc (0 : ℝ) 1,
      F x ^ 2 * Complex.exp (Complex.I * 2 * ((2 * (K : ℤ) : ℤ) : ℂ) * Real.pi * x)‖ +
      ‖potentialFourierCoeff q (-(K : ℤ)) * potentialFourierCoeff q (K : ℤ) /
        (4 * (Real.pi : ℂ) ^ 2 * ((-(K : ℤ) : ℤ) : ℂ) * ((K : ℤ) - -(K : ℤ) : ℂ))‖ ≤
      (5 * L / Real.pi) * oscillatoryModulus q K / (K : ℝ) :=
    (add_le_add hv_norm hu_negK).trans_eq (by ring)
  refine h5.trans (div_le_div_of_nonneg_right ?_ hK_pos.le)
  exact mul_le_mul_of_nonneg_right (by linarith) (oscillatoryModulus_nonneg q K)

private lemma fourierCoeffOn_tsum_hillModeFun {c : ℤ → ℂ}
    (hc : Summable (fun k : ℤ ↦ ‖c k‖)) (n : ℤ) :
    fourierCoeffOn zero_lt_one (fun x ↦ ∑' k : ℤ, c k * hillModeFun 0 k x) n = c n := by
  have hcoeff : ∀ g : ℝ → ℂ,
      fourierCoeffOn zero_lt_one g n =
        ∫ x in Ioc (0 : ℝ) 1, fourier (-n) (x : AddCircle ((1 : ℝ) - 0)) • g x := fun g ↦ by
    rw [fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le zero_le_one]
    have h1 : (1 : ℝ) / ((1 : ℝ) - 0) = 1 := by norm_num
    rw [h1, one_smul]
  rw [hcoeff]
  let F : ℤ → ℝ → ℂ := fun k x ↦
    fourier (-n) (x : AddCircle ((1 : ℝ) - 0)) • (c k * hillModeFun 0 k x)
  have hF_norm : ∀ (k : ℤ) (x : ℝ), ‖F k x‖ = ‖c k‖ := fun k x ↦ by
    dsimp only [F]
    rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul, norm_mul, norm_hillModeFun, mul_one]
  have hF_int : ∀ k : ℤ, Integrable (F k) (volume.restrict (Ioc (0 : ℝ) 1)) := fun k ↦
    ((((fourier (-n)).continuous.comp (AddCircle.continuous_mk' (1 - 0))).smul
      (continuous_const.mul (continuous_hillModeFun 0 k)))).integrableOn_Ioc
  have hF_sum : Summable (fun k : ℤ ↦ ∫ x in Ioc (0 : ℝ) 1, ‖F k x‖) := by
    have heq : (fun k : ℤ ↦ ∫ x in Ioc (0 : ℝ) 1, ‖F k x‖) = fun k ↦ ‖c k‖ := by
      ext k; simp_rw [hF_norm]; simp
    rwa [heq]
  have hpt : ∀ x : ℝ,
      fourier (-n) (x : AddCircle ((1 : ℝ) - 0)) • (∑' k : ℤ, c k * hillModeFun 0 k x) =
        ∑' k : ℤ, F k x := fun x ↦ by
    dsimp only [F]; simp_rw [smul_eq_mul]
    exact (tsum_mul_left (a := (fourier (-n) (x : AddCircle ((1 : ℝ) - 0)) : ℂ))
      (f := fun k : ℤ ↦ c k * hillModeFun 0 k x)).symm
  simp_rw [hpt]
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hterm : ∀ k : ℤ, (∫ x in Ioc (0 : ℝ) 1, F k x) = if k = n then c n else 0 := fun k ↦ by
    have hk_eq : (∫ x in Ioc (0 : ℝ) 1, F k x) =
        c k * fourierCoeffOn zero_lt_one
          (fun t : ℝ ↦ (fourier k (t : AddCircle ((1 : ℝ) - 0)) : ℂ)) n := by
      rw [hcoeff, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
      dsimp only [F]
      rw [smul_eq_mul, smul_eq_mul, fourier_coe_apply, fourier_coe_apply, hillModeFun_def]
      have hexp : Complex.I * ((2 * k + ((0 : ℕ) : ℤ) : ℤ) : ℂ) * Real.pi * (x : ℂ) =
          2 * ↑Real.pi * Complex.I * ↑k * ↑x / ↑((1 : ℝ) - 0) := by push_cast; ring
      rw [hexp]; ring
    rw [hk_eq, TauCeti.fourierCoeffOn_fourier zero_lt_one k n]
    by_cases hkn : k = n
    · subst hkn; simp
    · simp [hkn, Ne.symm hkn]
  simp_rw [hterm]
  exact tsum_ite_eq n (fun _ ↦ c n)

private def b2AuxFun (q : ℝ → ℂ) (K : ℕ) (x : ℝ) : ℂ :=
  oscPrimMeanZero q 0 x -
    (oscPrimMeanZero q (K : ℤ) x +
      potentialFourierCoeff q (K : ℤ) / (Complex.I * 2 * Real.pi * (K : ℂ))) *
      hillModeFun 0 (K : ℤ) x

private lemma fourierCoeffOn_b2AuxFun {q : ℝ → ℂ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume)
    (hq₀ : potentialFourierCoeff q 0 = 0) {K : ℕ} (hK : 1 ≤ K) (k : ℤ) :
    fourierCoeffOn zero_lt_one (b2AuxFun q K) k =
      if k = 0 ∨ k = (K : ℤ) then 0 else
        ((K : ℂ) / (Complex.I * 2 * Real.pi)) * potentialFourierCoeff q k /
          ((k : ℂ) * ((K : ℤ) - k : ℂ)) := by
  have hK0_nat : K ≠ 0 := by omega
  rw [← potentialFourierCoeff_def]
  let B : ℝ → ℂ := fun x ↦
    oscPrimMeanZero q (K : ℤ) x +
      potentialFourierCoeff q (K : ℤ) / (Complex.I * 2 * Real.pi * (K : ℂ))
  have hA_cont : ContinuousOn (oscPrimMeanZero q 0) (Icc (0 : ℝ) 1) :=
    continuousOn_oscPrimMeanZero hq 0
  have hB_cont : ContinuousOn B (Icc (0 : ℝ) 1) :=
    (continuousOn_oscPrimMeanZero hq (K : ℤ)).add continuousOn_const
  have hBm_int : IntegrableOn (fun x ↦ B x * hillModeFun 0 (K : ℤ) x) (Icc (0 : ℝ) 1) volume :=
    (hB_cont.mul (continuous_hillModeFun 0 (K : ℤ)).continuousOn).integrableOn_Icc
  change potentialFourierCoeff
    (fun x ↦ oscPrimMeanZero q 0 x - B x * hillModeFun 0 (K : ℤ) x) k = _
  rw [potentialFourierCoeff_sub hA_cont.integrableOn_Icc hBm_int]
  have hBm_coeff : potentialFourierCoeff (fun x ↦ B x * hillModeFun 0 (K : ℤ) x) k =
      potentialFourierCoeff B (k - (K : ℤ)) := by
    have heq : (fun x ↦ B x * hillModeFun 0 (K : ℤ) x) =
        fun x ↦ B x * Complex.exp (-Complex.I * 2 * ((-(K : ℤ) : ℤ) : ℂ) * Real.pi * x) := by
      ext x; rw [hillModeFun_def]; congr 2; push_cast; ring
    rw [heq, potentialFourierCoeff_mul_cexp]; congr 1; omega
  have hB_coeff : ∀ m : ℤ, potentialFourierCoeff B m =
      potentialFourierCoeff (oscPrimMeanZero q (K : ℤ)) m +
        (if m = 0 then potentialFourierCoeff q (K : ℤ) / (Complex.I * 2 * Real.pi * (K : ℂ))
          else 0) := fun m ↦ by
    dsimp only [B]
    rw [potentialFourierCoeff_add (continuousOn_oscPrimMeanZero hq (K : ℤ)).integrableOn_Icc
      (integrableOn_const (hs := measure_Icc_lt_top.ne)), potentialFourierCoeff_const]
  rw [hBm_coeff, hB_coeff, potentialFourierCoeff_oscPrimMeanZero hq 0 k,
    potentialFourierCoeff_oscPrimMeanZero hq (K : ℤ) (k - (K : ℤ))]
  by_cases hk : k = 0 ∨ k = (K : ℤ)
  · rcases hk with rfl | rfl <;> simp [hK0_nat, hq₀]
  · push Not at hk
    rcases hk with ⟨hk0, hkK⟩
    have hkm : k - (K : ℤ) ≠ 0 := sub_ne_zero.mpr hkK
    have haddk : (K : ℤ) + (k - (K : ℤ)) = k := by omega
    simp only [hk0, hkK, hkm, or_self, ↓reduceIte, zero_add, add_zero, haddk, Int.cast_sub,
      Int.cast_natCast]
    have hk_c : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk0
    have hkK_c : (k : ℂ) - (K : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hkK)
    have hKk_c : (K : ℂ) - (k : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hkK.symm)
    have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    field_simp [hk_c, hkK_c, hKk_c, hpi_c, Complex.I_ne_zero]
    ring

private lemma b2ModelSum_eq_reindexed {q : ℝ → ℂ}
    (hq₀ : potentialFourierCoeff q 0 = 0) (K : ℕ) :
    b2ModelSum q K =
      ∑' p : ℤ × ℤ,
        if (p.1 = 0 ∨ p.1 = (K : ℤ)) ∨ (p.2 = 0 ∨ p.2 = (K : ℤ)) then 0 else
          potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
              potentialFourierCoeff q ((K : ℤ) - p.1 - p.2) /
            (16 * (Real.pi : ℂ) ^ 4 * (p.1 : ℂ) * ((K : ℤ) - p.1 : ℂ) *
              (p.2 : ℂ) * ((K : ℤ) - p.2 : ℂ)) := by
  let inv : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.1, (K : ℤ) - p.1 - p.2)
      invFun := fun p ↦ (p.1, (K : ℤ) - p.1 - p.2)
      left_inv := fun ⟨a, b⟩ ↦ Prod.ext rfl (by dsimp; omega)
      right_inv := fun ⟨a, b⟩ ↦ Prod.ext rfl (by dsimp; omega) }
  rw [b2ModelSum_def, ← inv.tsum_eq]
  refine tsum_congr fun ⟨k₁, k₂⟩ ↦ ?_
  simp only [inv, Equiv.coe_fn_mk]
  by_cases hk : (k₁ = 0 ∨ k₁ = (K : ℤ)) ∨ (k₂ = 0 ∨ k₂ = (K : ℤ))
  · have hcond : k₁ = 0 ∨ (K : ℤ) - k₁ - k₂ = 0 ∨ k₁ = (K : ℤ) ∨
        k₁ + ((K : ℤ) - k₁ - k₂) = 0 ∨ k₁ + ((K : ℤ) - k₁ - k₂) = (K : ℤ) := by
      rcases hk with (rfl | rfl) | (rfl | rfl) <;> omega
    rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim, ite_eq_left_iff.mpr fun h ↦ (h hk).elim]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim]
    push Not at hk; rcases hk with ⟨⟨hk₁0, hk₁K⟩, ⟨hk₂0, hk₂K⟩⟩
    by_cases hm₂ : (K : ℤ) - k₁ - k₂ = 0
    · have hcond : k₁ = 0 ∨ (K : ℤ) - k₁ - k₂ = 0 ∨ k₁ = (K : ℤ) ∨
          k₁ + ((K : ℤ) - k₁ - k₂) = 0 ∨ k₁ + ((K : ℤ) - k₁ - k₂) = (K : ℤ) :=
        Or.inr (Or.inl hm₂)
      rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim, hm₂, hq₀]; simp
    · have hnot : ¬ (k₁ = 0 ∨ (K : ℤ) - k₁ - k₂ = 0 ∨ k₁ = (K : ℤ) ∨
          k₁ + ((K : ℤ) - k₁ - k₂) = 0 ∨ k₁ + ((K : ℤ) - k₁ - k₂) = (K : ℤ)) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
      have hidx : (K : ℤ) - k₁ - ((K : ℤ) - k₁ - k₂) = k₂ := by omega
      rw [hidx]; push_cast; ring

private lemma b2AuxFun_integral_eq {q : ℝ → ℂ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume)
    (hq₀ : potentialFourierCoeff q 0 = 0) {K : ℕ} (hK : 1 ≤ K) :
    (∫ x in Icc (0 : ℝ) 1,
        b2AuxFun q K x ^ 2 * q x *
          Complex.exp (-Complex.I * 2 * ((K : ℤ) : ℂ) * Real.pi * x)) =
      -(4 * (Real.pi : ℂ) ^ 2 * (K : ℂ) ^ 2) * b2ModelSum q K := by
  let c : ℤ → ℂ := fun k ↦
    if k = 0 ∨ k = (K : ℤ) then 0 else
      ((K : ℂ) / (Complex.I * 2 * Real.pi)) * potentialFourierCoeff q k /
        ((k : ℂ) * ((K : ℤ) - k : ℂ))
  have hc_sum : Summable (fun k : ℤ ↦ ‖c k‖) := by
    have hdom := (summable_inv_natAbs_mul_sub (K : ℤ)).mul_left
      ((K : ℝ) / (2 * Real.pi) * potentialFourierSup q)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hdom
    dsimp only [c]; split_ifs with hk
    · simp
    · simp only [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_I, one_mul,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_intCast, norm_int_sub_complex]
      have hq_le := norm_potentialFourierCoeff_le_sup hq k
      have hbound : (K : ℝ) / (2 * Real.pi) * ‖potentialFourierCoeff q k‖ /
          (|(k : ℝ)| * ((|(K : ℤ) - k| : ℤ) : ℝ)) ≤
          (K : ℝ) / (2 * Real.pi) * potentialFourierSup q /
            (|(k : ℝ)| * ((|(K : ℤ) - k| : ℤ) : ℝ)) := by gcongr
      exact hbound.trans_eq (by ring)
  have hH_cont : ContinuousOn (b2AuxFun q K) (Icc (0 : ℝ) 1) :=
    (continuousOn_oscPrimMeanZero hq 0).sub
      (((continuousOn_oscPrimMeanZero hq (K : ℤ)).add continuousOn_const).mul
        (continuous_hillModeFun 0 (K : ℤ)).continuousOn)
  let S : ℝ → ℂ := fun x ↦ ∑' k : ℤ, c k * hillModeFun 0 k x
  have hS_cont : Continuous S :=
    continuous_tsum (fun k ↦ continuous_const.mul (continuous_hillModeFun 0 k)) hc_sum
      fun k x ↦ by rw [norm_mul, norm_hillModeFun, mul_one]
  have hHS_eqOn : EqOn (b2AuxFun q K) S (Icc (0 : ℝ) 1) := by
    have hH_u : ContinuousOn (b2AuxFun q K) (uIcc (0 : ℝ) 1) := by rwa [uIcc_of_le zero_le_one]
    exact TauCeti.eqOn_Icc_of_fourierCoeffOn_eq zero_lt_one hH_u hS_cont.continuousOn fun n ↦ by
      rw [fourierCoeffOn_b2AuxFun hq hq₀ hK n, fourierCoeffOn_tsum_hillModeFun hc_sum n]
  let Φ : ℤ × ℤ → ℝ → ℂ := fun p x ↦
    c p.1 * c p.2 * hillModeFun 0 p.1 x * hillModeFun 0 p.2 x *
      q x * Complex.exp (-Complex.I * 2 * ((K : ℤ) : ℂ) * Real.pi * x)
  have hcoe : Continuous (fun x : ℝ ↦ (x : ℂ)) := Complex.continuous_ofReal
  have hΦ_int : ∀ p : ℤ × ℤ, Integrable (Φ p) (volume.restrict (Icc (0 : ℝ) 1)) := fun p ↦ by
    have hm1 := continuous_hillModeFun 0 p.1
    have hm2 := continuous_hillModeFun 0 p.2
    have hc_p : Continuous (fun x ↦ c p.1 * c p.2 * hillModeFun 0 p.1 x *
        hillModeFun 0 p.2 x * Complex.exp (-Complex.I * 2 * ((K : ℤ) : ℂ) * Real.pi * x)) := by
      fun_prop
    exact (hq.mul_continuousOn hc_p.continuousOn isCompact_Icc).congr_fun
      (fun x _ ↦ by dsimp only [Φ]; ring) measurableSet_Icc
  have hΦ_norm : ∀ (p : ℤ × ℤ) (x : ℝ), ‖Φ p x‖ = ‖c p.1‖ * ‖c p.2‖ * ‖q x‖ := fun p x ↦ by
    dsimp only [Φ]
    have hexp : ‖Complex.exp (-Complex.I * 2 * ((K : ℤ) : ℂ) * Real.pi * x)‖ = 1 := by
      have : -Complex.I * 2 * ((K : ℤ) : ℂ) * Real.pi * x =
          Complex.I * 2 * ((-(K : ℤ) : ℤ) : ℂ) * Real.pi * x := by push_cast; ring
      rw [this, norm_cexp_two_pi_int_mul]
    simp only [norm_mul, norm_hillModeFun, hexp, mul_one]
  have hΦ_sum : Summable (fun p : ℤ × ℤ ↦ ∫ x in Icc (0 : ℝ) 1, ‖Φ p x‖) := by
    let L : ℝ := ∫ t in Icc (0 : ℝ) 1, ‖q t‖
    have heq : (fun p : ℤ × ℤ ↦ ∫ x in Icc (0 : ℝ) 1, ‖Φ p x‖) =
        fun p : ℤ × ℤ ↦ L * (‖c p.1‖ * ‖c p.2‖) := by
      ext p; simp_rw [hΦ_norm, ← mul_assoc, integral_const_mul]; ring
    rw [heq]
    exact (hc_sum.mul_of_nonneg hc_sum (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).mul_left L
  have hcongr_H : (∫ x in Icc (0 : ℝ) 1,
      b2AuxFun q K x ^ 2 * q x * Complex.exp (-Complex.I * 2 * ((K : ℤ) : ℂ) * Real.pi * x)) =
      ∫ x in Icc (0 : ℝ) 1, ∑' p : ℤ × ℤ, Φ p x := by
    refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
    rw [hHS_eqOn hx]; dsimp only [S]
    have hsnorm : Summable (fun k : ℤ ↦ ‖c k * hillModeFun 0 k x‖) := by
      simpa only [norm_mul, norm_hillModeFun, mul_one] using hc_sum
    rw [sq, tsum_mul_tsum_of_summable_norm hsnorm hsnorm,
      mul_assoc (∑' p : ℤ × ℤ, _), ← tsum_mul_right]
    exact tsum_congr fun p ↦ by dsimp only [Φ]; ring
  rw [hcongr_H, ← integral_tsum_of_summable_integral_norm hΦ_int hΦ_sum,
    b2ModelSum_eq_reindexed hq₀ K, ← tsum_mul_left]
  refine tsum_congr fun ⟨k₁, k₂⟩ ↦ ?_
  have hΦ_eval : (∫ x in Icc (0 : ℝ) 1, Φ (k₁, k₂) x) =
      c k₁ * c k₂ * potentialFourierCoeff q ((K : ℤ) - k₁ - k₂) := by
    rw [potentialFourierCoeff_eq_setIntegral, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
    dsimp only [Φ]; rw [hillModeFun_def, hillModeFun_def]
    have hexp : Complex.exp (Complex.I * ((2 * k₁ + ((0 : ℕ) : ℤ) : ℤ) : ℂ) * Real.pi * x) *
        Complex.exp (Complex.I * ((2 * k₂ + ((0 : ℕ) : ℤ) : ℤ) : ℂ) * Real.pi * x) *
        Complex.exp (-Complex.I * 2 * ((K : ℤ) : ℂ) * Real.pi * x) =
        Complex.exp (-Complex.I * 2 * (((K : ℤ) - k₁ - k₂ : ℤ) : ℂ) * Real.pi * x) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [← hexp]; ring
  rw [hΦ_eval]; dsimp only [c]
  by_cases hk : (k₁ = 0 ∨ k₁ = (K : ℤ)) ∨ (k₂ = 0 ∨ k₂ = (K : ℤ))
  · rcases hk with hk₁ | hk₂
    · simp [hk₁]
    · simp [hk₂]
  · push Not at hk; rcases hk with ⟨⟨hk₁0, hk₁K⟩, ⟨hk₂0, hk₂K⟩⟩
    simp only [hk₁0, hk₁K, hk₂0, hk₂K, or_self, ↓reduceIte]
    have hk₁_c : (k₁ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk₁0
    have hk₂_c : (k₂ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk₂0
    have hKk₁_c : ((K : ℤ) : ℂ) - (k₁ : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hk₁K.symm)
    have hKk₂_c : ((K : ℤ) : ℂ) - (k₂ : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hk₂K.symm)
    have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    field_simp [hk₁_c, hk₂_c, hKk₁_c, hKk₂_c, hpi_c, Complex.I_ne_zero]
    rw [Complex.I_sq]; ring

private lemma norm_integral_oscPrimMeanZero_zero_sq_le {q : ℝ → ℂ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume)
    (hq₀ : potentialFourierCoeff q 0 = 0) (K : ℕ) :
    ‖∫ x in Icc (0 : ℝ) 1,
        oscPrimMeanZero q 0 x ^ 2 *
          (q x * Complex.exp (Complex.I * 2 * ((-(K : ℤ) : ℤ) : ℂ) * Real.pi * x))‖ ≤
      8 * (∫ t in Icc (0 : ℝ) 1, ‖q t‖) ^ 2 * oscillatoryModulus q K := by
  let L : ℝ := ∫ t in Icc (0 : ℝ) 1, ‖q t‖
  have hL_nonneg : 0 ≤ L := integral_nonneg fun _ ↦ norm_nonneg _
  let A : ℝ → ℂ := oscPrimMeanZero q 0
  rw [← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le zero_le_one]
  have hA_deriv : ∀ᵐ x, x ∈ Icc (0 : ℝ) 1 → HasDerivAt A (q x) x := by
    filter_upwards [ae_hasDerivAt_oscPrimMeanZero hq 0] with x hx hxIcc
    simpa [hq₀] using hx hxIcc
  have hW_deriv : ∀ᵐ x, x ∈ uIoc (0 : ℝ) 1 →
      HasDerivAt (oscillatoryIntegral q (-(K : ℤ)))
        (q x * Complex.exp (Complex.I * 2 * ((-(K : ℤ) : ℤ) : ℂ) * Real.pi * x)) x := by
    filter_upwards [ae_hasDerivAt_oscillatoryIntegral hq (-(K : ℤ))] with x hx hxu
    rw [uIoc_of_le zero_le_one] at hxu; exact hx (Ioc_subset_Icc_self hxu)
  have hibp :=
    (ac_sq_unit (ac_oscPrimMeanZero hq 0)).integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    (absolutelyContinuousOnInterval_oscillatoryIntegral hq (-(K : ℤ)))
    (ae_hasDerivAt_sq_unit hA_deriv) hW_deriv
  rw [oscillatoryIntegral_zero_right, mul_zero, sub_zero] at hibp
  change ‖∫ x in (0 : ℝ)..1,
    A x ^ 2 * (q x * Complex.exp (Complex.I * 2 * ((-(K : ℤ) : ℤ) : ℂ) * Real.pi * x))‖ ≤ _
  rw [hibp, intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc]
  have hb1a : ‖A 1 ^ 2 * oscillatoryIntegral q (-(K : ℤ)) 1‖ ≤
      4 * L ^ 2 * oscillatoryModulus q K := by
    rw [norm_mul, norm_pow]
    have hA1 := norm_oscPrimMeanZero_zero_le hq hq₀ (right_mem_Icc.mpr zero_le_one)
    exact mul_le_mul (by nlinarith [norm_nonneg (A 1)])
      (norm_oscillatoryIntegral_neg_le_oscillatoryModulus hq K (right_mem_Icc.mpr zero_le_one))
      (norm_nonneg _) (by positivity)
  have hb1b : ‖∫ x in Icc (0 : ℝ) 1,
      (2 * A x * q x) * oscillatoryIntegral q (-(K : ℤ)) x‖ ≤
      4 * L ^ 2 * oscillatoryModulus q K := by
    refine (norm_integral_le_of_norm_le
      (hq.norm.const_mul (4 * L * oscillatoryModulus q K)) ?_).trans
      (by rw [integral_const_mul]; exact le_of_eq (by ring))
    refine (ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    have hAx := norm_oscPrimMeanZero_zero_le hq hq₀ hx
    have hWx := norm_oscillatoryIntegral_neg_le_oscillatoryModulus hq K hx
    have h2AW := mul_le_mul (show 2 * ‖A x‖ ≤ 4 * L by linarith) hWx (norm_nonneg _) (by positivity)
    exact (mul_le_mul_of_nonneg_right h2AW (norm_nonneg _)).trans_eq' (by ring)
  linarith [norm_sub_le (A 1 ^ 2 * oscillatoryIntegral q (-(K : ℤ)) 1)
    (∫ x in Icc (0 : ℝ) 1, (2 * A x * q x) * oscillatoryIntegral q (-(K : ℤ)) x)]

private lemma b2AuxFun_integral_norm_le {q : ℝ → ℂ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume)
    (hq₀ : potentialFourierCoeff q 0 = 0) {K : ℕ} (hK : 1 ≤ K) :
    ‖∫ x in Icc (0 : ℝ) 1,
        b2AuxFun q K x ^ 2 * q x *
          Complex.exp (-Complex.I * 2 * ((K : ℤ) : ℂ) * Real.pi * x)‖ ≤
      53 * (∫ t in Icc (0 : ℝ) 1, ‖q t‖) ^ 2 * oscillatoryModulus q K := by
  let L : ℝ := ∫ t in Icc (0 : ℝ) 1, ‖q t‖
  have hL_nonneg : 0 ≤ L := integral_nonneg fun _ ↦ norm_nonneg _
  let A : ℝ → ℂ := oscPrimMeanZero q 0
  let B : ℝ → ℂ := fun x ↦
    oscPrimMeanZero q (K : ℤ) x +
      potentialFourierCoeff q (K : ℤ) / (Complex.I * 2 * Real.pi * (K : ℂ))
  have hA_cont : ContinuousOn A (Icc (0 : ℝ) 1) := continuousOn_oscPrimMeanZero hq 0
  have hB_cont : ContinuousOn B (Icc (0 : ℝ) 1) :=
    (continuousOn_oscPrimMeanZero hq (K : ℤ)).add continuousOn_const
  have hB_norm : ∀ x ∈ Icc (0 : ℝ) 1, ‖B x‖ ≤ 5 * oscillatoryModulus q K := fun x hx ↦ by
    dsimp only [B]
    have h1 := norm_oscPrimMeanZero_nat_le hq K hx
    have h2 : ‖potentialFourierCoeff q (K : ℤ) / (Complex.I * 2 * Real.pi * (K : ℂ))‖ ≤
        oscillatoryModulus q K := by
      rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_natCast]
      have hden_ge1 : 1 ≤ 2 * Real.pi * (K : ℝ) := by
        have : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
        nlinarith [Real.two_le_pi]
      exact (div_le_div₀ (oscillatoryModulus_nonneg q K)
        (norm_potentialFourierCoeff_le_oscillatoryModulus hq K) zero_lt_one hden_ge1).trans_eq
        (div_one _)
    linarith [norm_add_le (oscPrimMeanZero q (K : ℤ) x)
      (potentialFourierCoeff q (K : ℤ) / (Complex.I * 2 * Real.pi * (K : ℂ)))]
  let f1 : ℝ → ℂ := fun x ↦
    A x ^ 2 * (q x * Complex.exp (Complex.I * 2 * ((-(K : ℤ) : ℤ) : ℂ) * Real.pi * x))
  let f2 : ℝ → ℂ := fun x ↦ 2 * A x * B x * q x
  let f3 : ℝ → ℂ := fun x ↦
    B x ^ 2 * q x * Complex.exp (Complex.I * 2 * ((K : ℤ) : ℂ) * Real.pi * x)
  have hexpand : ∀ x : ℝ,
      b2AuxFun q K x ^ 2 * q x * Complex.exp (-Complex.I * 2 * ((K : ℤ) : ℂ) * Real.pi * x) =
        (f1 x - f2 x) + f3 x := fun x ↦ by
    change (A x - B x * hillModeFun 0 (K : ℤ) x) ^ 2 * q x *
      Complex.exp (-Complex.I * 2 * ((K : ℤ) : ℂ) * Real.pi * x) = (f1 x - f2 x) + f3 x
    dsimp only [f1, f2, f3]
    have he1 : hillModeFun 0 (K : ℤ) x *
        Complex.exp (-Complex.I * 2 * ((K : ℤ) : ℂ) * Real.pi * x) = 1 := by
      rw [hillModeFun_def, ← Complex.exp_add]
      have : Complex.I * ((2 * (K : ℤ) + ((0 : ℕ) : ℤ) : ℤ) : ℂ) * Real.pi * x +
          (-Complex.I * 2 * ((K : ℤ) : ℂ) * Real.pi * x) = 0 := by push_cast; ring
      rw [this, Complex.exp_zero]
    have hm_eq : hillModeFun 0 (K : ℤ) x =
        Complex.exp (Complex.I * 2 * ((K : ℤ) : ℂ) * Real.pi * x) := by
      rw [hillModeFun_def]; congr 1; push_cast; ring
    have he0 : Complex.exp (-Complex.I * 2 * ((K : ℤ) : ℂ) * Real.pi * x) =
        Complex.exp (Complex.I * 2 * ((-(K : ℤ) : ℤ) : ℂ) * Real.pi * x) := by
      congr 1; push_cast; ring
    have halg : (A x - B x * hillModeFun 0 (K : ℤ) x) ^ 2 * q x *
        Complex.exp (-Complex.I * 2 * ((K : ℤ) : ℂ) * Real.pi * x) =
        A x ^ 2 * (q x * Complex.exp (-Complex.I * 2 * ((K : ℤ) : ℂ) * Real.pi * x)) -
        2 * A x * B x * q x * (hillModeFun 0 (K : ℤ) x *
          Complex.exp (-Complex.I * 2 * ((K : ℤ) : ℂ) * Real.pi * x)) +
        B x ^ 2 * q x * hillModeFun 0 (K : ℤ) x * (hillModeFun 0 (K : ℤ) x *
          Complex.exp (-Complex.I * 2 * ((K : ℤ) : ℂ) * Real.pi * x)) := by ring
    rw [halg, he1, hm_eq, he0]; ring
  have hcoe : Continuous (fun x : ℝ ↦ (x : ℂ)) := Complex.continuous_ofReal
  have hexp_neg : Continuous (fun x : ℝ ↦
      Complex.exp (Complex.I * 2 * ((-(K : ℤ) : ℤ) : ℂ) * Real.pi * x)) := by fun_prop
  have hexp_pos : Continuous (fun x : ℝ ↦
      Complex.exp (Complex.I * 2 * ((K : ℤ) : ℂ) * Real.pi * x)) := by fun_prop
  have hf1_int : IntegrableOn f1 (Icc (0 : ℝ) 1) volume :=
    (hq.mul_continuousOn ((hA_cont.pow 2).mul hexp_neg.continuousOn) isCompact_Icc).congr_fun
      (fun x _ ↦ by dsimp only [f1, Pi.mul_apply, Pi.pow_apply]; ring) measurableSet_Icc
  have hf2_int : IntegrableOn f2 (Icc (0 : ℝ) 1) volume :=
    (hq.mul_continuousOn ((continuousOn_const.mul hA_cont).mul hB_cont)
      isCompact_Icc).congr_fun
      (fun x _ ↦ by change q x * ((2 * A x) * B x) = f2 x; dsimp only [f2]; ring)
      measurableSet_Icc
  have hf3_int : IntegrableOn f3 (Icc (0 : ℝ) 1) volume :=
    (hq.mul_continuousOn ((hB_cont.pow 2).mul hexp_pos.continuousOn) isCompact_Icc).congr_fun
      (fun x _ ↦ by dsimp only [f3, Pi.mul_apply, Pi.pow_apply]; ring) measurableSet_Icc
  have hsplit_int : (∫ x in Icc (0 : ℝ) 1,
      b2AuxFun q K x ^ 2 * q x * Complex.exp (-Complex.I * 2 * ((K : ℤ) : ℂ) * Real.pi * x)) =
      ((∫ x in Icc (0 : ℝ) 1, f1 x) - ∫ x in Icc (0 : ℝ) 1, f2 x) +
        ∫ x in Icc (0 : ℝ) 1, f3 x := by
    simp_rw [hexpand]
    have h12 : Integrable (fun x ↦ f1 x - f2 x) (volume.restrict (Icc (0 : ℝ) 1)) :=
      Integrable.sub hf1_int hf2_int
    rw [integral_add h12 hf3_int, integral_sub hf1_int hf2_int]
  have hbnd1 : ‖∫ x in Icc (0 : ℝ) 1, f1 x‖ ≤ 8 * L ^ 2 * oscillatoryModulus q K :=
    norm_integral_oscPrimMeanZero_zero_sq_le hq hq₀ K
  have hbnd2 : ‖∫ x in Icc (0 : ℝ) 1, f2 x‖ ≤ 20 * L ^ 2 * oscillatoryModulus q K := by
    refine (norm_integral_le_of_norm_le
      (hq.norm.const_mul (20 * L * oscillatoryModulus q K)) ?_).trans
      (by rw [integral_const_mul]; exact le_of_eq (by ring))
    refine (ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ ?_
    dsimp only [f2]; rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    have hAx := norm_oscPrimMeanZero_zero_le hq hq₀ hx
    have h2AB : 2 * ‖A x‖ * ‖B x‖ ≤ 20 * L * oscillatoryModulus q K :=
      (mul_le_mul (show 2 * ‖A x‖ ≤ 4 * L by linarith) (hB_norm x hx) (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    exact mul_le_mul_of_nonneg_right h2AB (norm_nonneg _)
  have hbnd3 : ‖∫ x in Icc (0 : ℝ) 1, f3 x‖ ≤ 25 * L ^ 2 * oscillatoryModulus q K := by
    refine (norm_integral_le_of_norm_le
      (hq.norm.const_mul (25 * L * oscillatoryModulus q K)) ?_).trans
      (by rw [integral_const_mul]; exact le_of_eq (by ring))
    refine (ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ ?_
    dsimp only [f3]; rw [norm_mul, norm_cexp_two_pi_int_mul, mul_one, norm_mul, norm_pow, sq]
    have hBx := hB_norm x hx
    have hBx_l1 : ‖B x‖ ≤ 5 * L :=
      hBx.trans (mul_le_mul_of_nonneg_left (oscillatoryModulus_le_l1 hq K) (by norm_num))
    have hB2 : ‖B x‖ * ‖B x‖ ≤ 25 * L * oscillatoryModulus q K :=
      (mul_le_mul hBx_l1 hBx (norm_nonneg _) (by positivity)).trans_eq (by ring)
    exact mul_le_mul_of_nonneg_right hB2 (norm_nonneg _)
  rw [hsplit_int]
  linarith [norm_add_le ((∫ x in Icc (0 : ℝ) 1, f1 x) - ∫ x in Icc (0 : ℝ) 1, f2 x)
    (∫ x in Icc (0 : ℝ) 1, f3 x),
    norm_sub_le (∫ x in Icc (0 : ℝ) 1, f1 x) (∫ x in Icc (0 : ℝ) 1, f2 x)]

/-- Sharp $O(\mathrm{oscillatoryModulus}(q, K) / K^2)$ estimate for `b2ModelSum q K` when
$q \in L^1([0, 1])$ has mean $q_0 = 0$. -/
theorem exists_norm_b2ModelSum_le {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hq₀ : potentialFourierCoeff q 0 = 0) :
    ∃ C > 0, ∀ K : ℕ, 1 ≤ K →
      ‖b2ModelSum q K‖ ≤ C * oscillatoryModulus q K / (K : ℝ) ^ 2 := by
  let L : ℝ := ∫ t in Icc (0 : ℝ) 1, ‖q t‖
  refine ⟨53 * L ^ 2 / (4 * Real.pi ^ 2) + 1, by positivity, fun K hK ↦ ?_⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hnorm_prod : (4 * Real.pi ^ 2 * (K : ℝ) ^ 2) * ‖b2ModelSum q K‖ =
      ‖∫ x in Icc (0 : ℝ) 1,
        b2AuxFun q K x ^ 2 * q x *
          Complex.exp (-Complex.I * 2 * ((K : ℤ) : ℂ) * Real.pi * x)‖ := by
    have h := congrArg Norm.norm (b2AuxFun_integral_eq hq hq₀ hK).symm
    simpa only [norm_mul, norm_neg, norm_pow, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_natCast] using h
  have hb2_le : ‖b2ModelSum q K‖ ≤
      (53 * L ^ 2 / (4 * Real.pi ^ 2)) * oscillatoryModulus q K / (K : ℝ) ^ 2 := by
    have h1 : ‖b2ModelSum q K‖ ≤
        (53 * L ^ 2 * oscillatoryModulus q K) / (4 * Real.pi ^ 2 * (K : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity), mul_comm, hnorm_prod]
      exact b2AuxFun_integral_norm_le hq hq₀ hK
    refine h1.trans_eq ?_
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hK0 : (K : ℝ) ≠ 0 := hK_pos.ne'
    field_simp
  exact hb2_le.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) (oscillatoryModulus_nonneg q K)) (by positivity))

/-- Sharp $O(\mathrm{oscillatoryModulus}(q, K) / K^2)$ estimate for `b2NegModelSum q K` when
$q \in L^1([0, 1])$ has mean $q_0 = 0$. -/
theorem exists_norm_b2NegModelSum_le {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hq₀ : potentialFourierCoeff q 0 = 0) :
    ∃ C > 0, ∀ K : ℕ, 1 ≤ K →
      ‖b2NegModelSum q K‖ ≤ C * oscillatoryModulus q K / (K : ℝ) ^ 2 := by
  have hq_r : IntegrableOn (reflectPotential q) (Icc (0 : ℝ) 1) volume :=
    integrableOn_reflectPotential hq
  have hq₀_r : potentialFourierCoeff (reflectPotential q) 0 = 0 := by
    rw [potentialFourierCoeff_reflectPotential, neg_zero, hq₀]
  obtain ⟨C₀, hC₀, hbnd⟩ := exists_norm_b2ModelSum_le hq_r hq₀_r
  refine ⟨2 * C₀, by positivity, fun K hK ↦ ?_⟩
  rw [b2NegModelSum_eq_reflect]
  have h1 : ‖b2ModelSum (reflectPotential q) K‖ ≤ C₀ * (2 * oscillatoryModulus q K) / (K : ℝ) ^ 2 :=
    (hbnd K hK).trans (by gcongr; exact oscillatoryModulus_reflectPotential_le hq K)
  exact h1.trans_eq (by ring)

end Papers.arxiv_1407_0216.SturmLiouville

end
