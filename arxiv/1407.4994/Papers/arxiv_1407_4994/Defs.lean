module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kıraç, "On the asymptotically
   simplicity of periodic eigenvalues and Titchmarsh's formula", arXiv:1407.4994 (v2),
   https://arxiv.org/abs/1407.4994. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Fourier.UniformRiemannLebesgue
public import PaperLib.Analysis.ODE.Hill.Asymptotics
public import PaperLib.Analysis.ODE.Hill.Basic
public import PaperLib.Analysis.ODE.Hill.Periodic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Definitions, Scaling Bridge, and Uniform Riemann–Lebesgue Corollary (`arXiv:1407.4994v2`)

This module sets up the `[0, a]` Hill problem `-y'' + q(x) y = λ y` (`a > 0`, `q ∈ L¹[0, a]`)
via canonical unit-interval scaling to `PaperLib.Analysis.ODE.Hill`, defines the `[0, a]`
normalized inner product, Fourier coefficients `c_k`, oscillation modulus `ρ(N)` (Eq. (1.4)),
hypotheses Eq. (1.5), Eq. (1.6), Eq. (1.7), and the perturbation series
`a, b, R, a', b', R'` (Eq. (2.5), Eq. (2.8)) and auxiliary antiderivatives `G^±, Q`.

## Main declarations

- `qScaled`, `hillPeriodicEigOn`, `hillAntiperiodicEigOn`, `hillGapLengthOn`,
  `IsTwistedHillEigenpairOn`: `[0, a]` Hill eigenvalues and eigenpairs scaled to `[0, 1]`.
- `innerOn`, `fourierCoeffQ`, `supFourierCoeffQ`, `halfModeOn`, `eigenCoeff`, `rhoOsc`:
  `[0, a]` Fourier setup and uniform oscillation modulus `ρ`.
- `tendsto_uniform_integral_fourier_atTop`, `tendsto_rhoOsc_cocompact`: Lemma 1 and `ρ(N) → 0`.
- `HasMainCondition`, `HasAntiperiodicMainCondition`, `AsympSim`, `HasConditionC1`,
  `HasConditionC2`: main asymptotic hypotheses.
- `eigDiff`, `auxG`, `auxGZero`, `auxQ`, `auxQZero`, `seriesCoeffA`, `seriesCoeffB`, `seriesRemR`,
  `seriesRemRPrimeLiteral`: spectral denominators, antiderivatives, and perturbation series.

## Source correspondence

- `main.tex` (`arXiv:1407.4994v2`): Sections 1–3,
  including Eq. (1.1), Eq. (1.2), Lemma 1, Eq. (1.4), Eq. (1.5), Eq. (1.6),
  Eq. (1.7), Eq. (2.5), Eq. (2.8), Eq. (2.7), Eq. (2.9), and Eq. (3.6).

## Formalization notes

- `seriesRemR` gives both Eq. (2.7) at `N = 2m+2` and repaired Eq. (2.9) at `N = -(2m+2)`;
  `seriesRemRPrimeLiteral` preserves literal Eq. (2.9) (`main.tex:258`) for refutation.
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate Real Topology

namespace Papers.arxiv_1407_4994

/-! ### 1. Potential Scaling and Hill Eigenvalues on `[0, a]` -/

section Scaling

/-- Unit-interval scaled potential `u ↦ a^2 * q (a * u)` matching `-y'' + q y = λ y` on `[0, a]`
with `-w'' + qScaled a q w = (a^2 λ) w` on `[0, 1]`. -/
noncomputable def qScaled (a : ℝ) (q : ℝ → ℝ) : ℝ → ℝ := fun u ↦ a ^ 2 * q (a * u)

theorem qScaled_def (a : ℝ) (q : ℝ → ℝ) : qScaled a q = fun u ↦ a ^ 2 * q (a * u) := by
  funext u
  rw [qScaled]

@[simp]
theorem qScaled_apply (a : ℝ) (q : ℝ → ℝ) (u : ℝ) : qScaled a q u = a ^ 2 * q (a * u) := by
  rw [qScaled]

/-- Periodic Hill eigenvalues `λ_n` of `-y'' + q y = λ y` on `[0, a]` (`n = 0, 1, 2, ...`). -/
noncomputable def hillPeriodicEigOn (a : ℝ) (q : ℝ → ℝ) (n : ℕ) : ℝ :=
  ODE.hillPeriodicEig (qScaled a q) n / a ^ 2

theorem hillPeriodicEigOn_def (a : ℝ) (q : ℝ → ℝ) (n : ℕ) :
    hillPeriodicEigOn a q n = ODE.hillPeriodicEig (qScaled a q) n / a ^ 2 := by
  rw [hillPeriodicEigOn]

/-- Antiperiodic Hill eigenvalues `μ_n` of `-y'' + q y = μ y` on `[0, a]` (`n = 0, 1, 2, ...`). -/
noncomputable def hillAntiperiodicEigOn (a : ℝ) (q : ℝ → ℝ) (n : ℕ) : ℝ :=
  ODE.hillAntiperiodicEig (qScaled a q) n / a ^ 2

theorem hillAntiperiodicEigOn_def (a : ℝ) (q : ℝ → ℝ) (n : ℕ) :
    hillAntiperiodicEigOn a q n = ODE.hillAntiperiodicEig (qScaled a q) n / a ^ 2 := by
  rw [hillAntiperiodicEigOn]

/-- Instability gap lengths `l_n` (`l_{2m+2} = λ_{2m+2} - λ_{2m+1}`,
`l_{2m+1} = μ_{2m+1} - μ_{2m}`) on `[0, a]`. -/
noncomputable def hillGapLengthOn (a : ℝ) (q : ℝ → ℝ) (n : ℕ) : ℝ :=
  ODE.hillGapLength (qScaled a q) n / a ^ 2

theorem hillGapLengthOn_def (a : ℝ) (q : ℝ → ℝ) (n : ℕ) :
    hillGapLengthOn a q n = ODE.hillGapLength (qScaled a q) n / a ^ 2 := by
  rw [hillGapLengthOn]

/-- Twisted Hill eigenpair `(y, y')` on `[0, a]` with spectral parameter `lam` and Floquet
multiplier `ε` (`y a = ε * y 0`, `y' a = ε * y' 0`). -/
def IsTwistedHillEigenpairOn (a : ℝ) (q : ℝ → ℝ) (lam ε : ℂ) (y y' : ℝ → ℂ) : Prop :=
  (∃ x ∈ Icc (0 : ℝ) a, y x ≠ 0) ∧ ODE.IsHillSolOn q lam y y' 0 a ∧
    y a = ε * y 0 ∧ y' a = ε * y' 0

theorem isTwistedHillEigenpairOn_def (a : ℝ) (q : ℝ → ℝ) (lam ε : ℂ) (y y' : ℝ → ℂ) :
    IsTwistedHillEigenpairOn a q lam ε y y' =
      ((∃ x ∈ Icc (0 : ℝ) a, y x ≠ 0) ∧ ODE.IsHillSolOn q lam y y' 0 a ∧
        y a = ε * y 0 ∧ y' a = ε * y' 0) := by
  rw [IsTwistedHillEigenpairOn]

theorem isTwistedHillEigenpairOn_iff {a : ℝ} {q : ℝ → ℝ} {lam ε : ℂ} {y y' : ℝ → ℂ} :
    IsTwistedHillEigenpairOn a q lam ε y y' ↔
      (∃ x ∈ Icc (0 : ℝ) a, y x ≠ 0) ∧ ODE.IsHillSolOn q lam y y' 0 a ∧
        y a = ε * y 0 ∧ y' a = ε * y' 0 := by
  rw [IsTwistedHillEigenpairOn]

theorem intervalIntegrable_qScaled {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) : IntervalIntegrable (qScaled a q) volume 0 1 := by
  have hcomp : IntervalIntegrable (fun u : ℝ ↦ q (a * u)) volume 0 1 := by
    have h1 := hq.comp_mul_left (c := a)
    rwa [zero_div, div_self ha.ne'] at h1
  simpa only [qScaled_def] using hcomp.const_mul (a ^ 2)

theorem integral_qScaled {a : ℝ} (ha : 0 < a) (q : ℝ → ℝ) :
    ∫ u in (0 : ℝ)..1, qScaled a q u = a * ∫ t in (0 : ℝ)..a, q t := by
  have hc : ∫ u in (0 : ℝ)..1, q (a * u) = a⁻¹ * ∫ t in (0 : ℝ)..a, q t := by
    have h := intervalIntegral.integral_comp_mul_left (f := q) (a := (0 : ℝ)) (b := 1) ha.ne'
    simpa [mul_zero, mul_one, smul_eq_mul] using h
  calc ∫ u in (0 : ℝ)..1, qScaled a q u
      = a ^ 2 * ∫ u in (0 : ℝ)..1, q (a * u) := intervalIntegral.integral_const_mul _ _
    _ = a ^ 2 * (a⁻¹ * ∫ t in (0 : ℝ)..a, q t) := by rw [hc]
    _ = a * ∫ t in (0 : ℝ)..a, q t := by field_simp [ha.ne']

theorem isHillSolOn_iff_qScaled {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ} {lam : ℂ} {y y' : ℝ → ℂ} :
    ODE.IsHillSolOn q lam y y' 0 a ↔
      ODE.IsHillSolOn (qScaled a q) ((a : ℂ) ^ 2 * lam)
        (fun u ↦ y (a * u)) (fun u ↦ (a : ℂ) * y' (a * u)) 0 1 := by
  have hint_const : ∀ (f : ℝ → ℂ) (x : ℝ),
      ∫ u in (0 : ℝ)..x, f (a * u) = (a : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(a * x), f t := fun f x ↦ by
    have h := intervalIntegral.integral_comp_mul_left (f := f) (a := (0 : ℝ)) (b := x) ha.ne'
    simpa [mul_zero, Complex.real_smul, Complex.ofReal_inv] using h
  constructor
  · intro h
    refine ⟨zero_le_one, ?_, ?_, fun u hu ↦ ?_⟩
    · have hmap : MapsTo (fun u : ℝ ↦ a * u) (Icc 0 1) (Icc 0 a) := fun u hu ↦
        ⟨mul_nonneg ha.le hu.1, by simpa using mul_le_mul_of_nonneg_left hu.2 ha.le⟩
      exact h.continuousOn.comp (continuous_const.mul continuous_id).continuousOn hmap
    · have hmap : MapsTo (fun u : ℝ ↦ a * u) (Icc 0 1) (Icc 0 a) := fun u hu ↦
        ⟨mul_nonneg ha.le hu.1, by simpa using mul_le_mul_of_nonneg_left hu.2 ha.le⟩
      exact continuousOn_const.mul
        (h.continuousOn_deriv.comp (continuous_const.mul continuous_id).continuousOn hmap)
    · have hau : a * u ∈ Icc 0 a :=
        ⟨mul_nonneg ha.le hu.1, by simpa using mul_le_mul_of_nonneg_left hu.2 ha.le⟩
      refine ⟨?_, ?_⟩
      · have heq := h.eq_add_integral hau
        have hi : ∫ s in (0 : ℝ)..u, (a : ℂ) * y' (a * s) =
            (a : ℂ) * ((a : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(a * u), y' t) := by
          rw [intervalIntegral.integral_const_mul, hint_const]
        rw [hi, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr ha.ne')]
        simpa [mul_zero] using heq
      · have heq := h.deriv_eq_add_integral hau
        have hi : ∫ s in (0 : ℝ)..u, ((qScaled a q s : ℂ) - (a : ℂ) ^ 2 * lam) * y (a * s) =
            (a : ℂ) ^ 2 * ∫ s in (0 : ℝ)..u, ((q (a * s) : ℂ) - lam) * y (a * s) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          simp only [qScaled_apply, Complex.ofReal_mul, Complex.ofReal_pow]
          ring
        rw [hi, hint_const (fun t ↦ ((q t : ℂ) - lam) * y t) u]
        have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
        calc (a : ℂ) * y' (a * u)
            = (a : ℂ) * (y' 0 + ∫ t in (0 : ℝ)..(a * u), ((q t : ℂ) - lam) * y t) := by
                rw [← heq]
          _ = (a : ℂ) * y' (a * 0) +
                (a : ℂ) ^ 2 * ((a : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(a * u),
                  ((q t : ℂ) - lam) * y t) := by
                rw [mul_zero]; field_simp [ha_c]
  · intro h
    refine ⟨ha.le, ?_, ?_, fun t ht ↦ ?_⟩
    · have hmap : MapsTo (fun t : ℝ ↦ t / a) (Icc 0 a) (Icc 0 1) := fun t ht ↦
        ⟨div_nonneg ht.1 ha.le, (div_le_one ha).mpr ht.2⟩
      have hcont := h.continuousOn.comp (continuous_id.div_const a).continuousOn hmap
      exact hcont.congr fun x _ ↦ by simp [mul_div_cancel₀ _ ha.ne']
    · have hmap : MapsTo (fun t : ℝ ↦ t / a) (Icc 0 a) (Icc 0 1) := fun t ht ↦
        ⟨div_nonneg ht.1 ha.le, (div_le_one ha).mpr ht.2⟩
      have hcont : ContinuousOn (fun x ↦ (a : ℂ)⁻¹ * ((a : ℂ) * y' (a * (x / a)))) (Icc 0 a) :=
        continuousOn_const.mul
          (h.continuousOn_deriv.comp (continuous_id.div_const a).continuousOn hmap)
      refine hcont.congr fun x _ ↦ ?_
      dsimp only
      rw [mul_div_cancel₀ _ ha.ne', inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr ha.ne')]
    · have hta : t / a ∈ Icc 0 1 := ⟨div_nonneg ht.1 ha.le, (div_le_one ha).mpr ht.2⟩
      have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
      refine ⟨?_, ?_⟩
      · have heq := h.eq_add_integral hta
        rw [mul_zero, mul_div_cancel₀ _ ha.ne'] at heq
        have hi := hint_const y' (t / a)
        rw [mul_div_cancel₀ _ ha.ne'] at hi
        rw [intervalIntegral.integral_const_mul, hi] at heq
        rw [mul_inv_cancel_left₀ ha_c] at heq
        exact heq
      · have heq := h.deriv_eq_add_integral hta
        rw [mul_zero, mul_div_cancel₀ _ ha.ne'] at heq
        have hi0 : ∫ s in (0 : ℝ)..(t / a), ((qScaled a q s : ℂ) - (a : ℂ) ^ 2 * lam) *
              y (a * s) = (a : ℂ) ^ 2 * ∫ s in (0 : ℝ)..(t / a),
                ((q (a * s) : ℂ) - lam) * y (a * s) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          simp only [qScaled_apply, Complex.ofReal_mul, Complex.ofReal_pow]
          ring
        have hi1 := hint_const (fun τ ↦ ((q τ : ℂ) - lam) * y τ) (t / a)
        rw [mul_div_cancel₀ _ ha.ne'] at hi1
        rw [hi0, hi1] at heq
        have hmul := congrArg (fun z : ℂ ↦ (a : ℂ)⁻¹ * z) heq
        field_simp [ha_c] at hmul ⊢
        exact hmul

theorem isTwistedHillEigenpairOn_iff_scaled {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    {lam ε : ℂ} {y y' : ℝ → ℂ} :
    IsTwistedHillEigenpairOn a q lam ε y y' ↔
      ODE.IsTwistedHillEigenpair (qScaled a q) ((a : ℂ) ^ 2 * lam) ε
        (fun u ↦ y (a * u)) (fun u ↦ (a : ℂ) * y' (a * u)) := by
  rw [isTwistedHillEigenpairOn_iff, ODE.isTwistedHillEigenpair_iff, isHillSolOn_iff_qScaled ha]
  have hex : (∃ x ∈ Icc (0 : ℝ) a, y x ≠ 0) ↔ ∃ u ∈ Icc (0 : ℝ) 1, y (a * u) ≠ 0 := by
    constructor
    · rintro ⟨x, hx, hne⟩
      exact ⟨x / a, ⟨div_nonneg hx.1 ha.le, (div_le_one ha).mpr hx.2⟩,
        by rwa [mul_div_cancel₀ _ ha.ne']⟩
    · rintro ⟨u, hu, hne⟩
      exact ⟨a * u, ⟨mul_nonneg ha.le hu.1, by simpa using mul_le_mul_of_nonneg_left hu.2 ha.le⟩,
        hne⟩
  have hbc : (y a = ε * y 0 ∧ y' a = ε * y' 0) ↔
      (y (a * 1) = ε * y (a * 0) ∧ (a : ℂ) * y' (a * 1) = ε * ((a : ℂ) * y' (a * 0))) := by
    have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    simp only [mul_one, mul_zero]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]; ring⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, mul_left_cancel₀ ha_c ?_⟩
      calc (a : ℂ) * y' a = ε * ((a : ℂ) * y' 0) := h2
        _ = (a : ℂ) * (ε * y' 0) := by ring
  rw [hex, hbc]

theorem hillPeriodicEigOn_odd_le_even {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (m : ℕ) :
    hillPeriodicEigOn a q (2 * m + 1) ≤ hillPeriodicEigOn a q (2 * m + 2) := by
  rw [hillPeriodicEigOn_def, hillPeriodicEigOn_def]
  exact div_le_div_of_nonneg_right
    (ODE.hillPeriodicEig_odd_le_even (intervalIntegrable_qScaled ha hq) m) (sq_nonneg a)

theorem hillAntiperiodicEigOn_even_le_odd {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (m : ℕ) :
    hillAntiperiodicEigOn a q (2 * m) ≤ hillAntiperiodicEigOn a q (2 * m + 1) := by
  rw [hillAntiperiodicEigOn_def, hillAntiperiodicEigOn_def]
  exact div_le_div_of_nonneg_right
    (ODE.hillAntiperiodicEig_even_le_odd (intervalIntegrable_qScaled ha hq) m) (sq_nonneg a)

theorem hillGapLengthOn_even (a : ℝ) (q : ℝ → ℝ) (m : ℕ) :
    hillGapLengthOn a q (2 * m + 2) =
      hillPeriodicEigOn a q (2 * m + 2) - hillPeriodicEigOn a q (2 * m + 1) := by
  simp [hillGapLengthOn_def, hillPeriodicEigOn_def, ODE.hillGapLength_even, sub_div]

theorem hillGapLengthOn_odd (a : ℝ) (q : ℝ → ℝ) (m : ℕ) :
    hillGapLengthOn a q (2 * m + 1) =
      hillAntiperiodicEigOn a q (2 * m + 1) - hillAntiperiodicEigOn a q (2 * m) := by
  simp [hillGapLengthOn_def, hillAntiperiodicEigOn_def, ODE.hillGapLength_odd, sub_div]

theorem hillGapLengthOn_nonneg (a : ℝ) (q : ℝ → ℝ) (n : ℕ) : 0 ≤ hillGapLengthOn a q n := by
  rw [hillGapLengthOn_def]
  exact div_nonneg (ODE.hillGapLength_nonneg _ _) (sq_nonneg a)

theorem hillPeriodicEigOn_odd_eq_even_iff_hillFundMat {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (m : ℕ) :
    hillPeriodicEigOn a q (2 * m + 1) = hillPeriodicEigOn a q (2 * m + 2) ↔
      ODE.hillFundMat (qScaled a q) (a ^ 2 * hillPeriodicEigOn a q (2 * m + 1)) 1 = 1 := by
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
  rw [hillPeriodicEigOn_def, hillPeriodicEigOn_def, div_eq_div_iff ha2 ha2,
    mul_div_cancel₀ _ ha2, mul_left_inj' ha2]
  exact ODE.hillPeriodicEig_odd_eq_even_iff_hillFundMat (intervalIntegrable_qScaled ha hq) m

theorem hillAntiperiodicEigOn_even_eq_odd_iff_hillFundMat {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (m : ℕ) :
    hillAntiperiodicEigOn a q (2 * m) = hillAntiperiodicEigOn a q (2 * m + 1) ↔
      ODE.hillFundMat (qScaled a q) (a ^ 2 * hillAntiperiodicEigOn a q (2 * m)) 1 = -1 := by
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
  rw [hillAntiperiodicEigOn_def, hillAntiperiodicEigOn_def, div_eq_div_iff ha2 ha2,
    mul_div_cancel₀ _ ha2, mul_left_inj' ha2]
  exact ODE.hillAntiperiodicEig_even_eq_odd_iff_hillFundMat (intervalIntegrable_qScaled ha hq) m

theorem tendsto_hillPeriodicEigOn_odd_sub_atTop {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0) :
    Tendsto (fun m : ℕ ↦ hillPeriodicEigOn a q (2 * m + 1) -
      ((((2 * m + 2 : ℕ) : ℝ) * Real.pi / a) ^ 2)) atTop (𝓝 0) := by
  have h1 := ODE.tendsto_hillPeriodicEig_odd_sub_atTop (intervalIntegrable_qScaled ha hq)
  simp only [integral_qScaled ha q, hq0, mul_zero, add_zero] at h1
  have h2 := (tendsto_const_nhds (x := (a ^ 2)⁻¹)).mul h1
  rw [mul_zero] at h2
  refine h2.congr fun m ↦ ?_
  rw [hillPeriodicEigOn_def]
  field_simp [ha.ne']

theorem tendsto_hillPeriodicEigOn_even_sub_atTop {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0) :
    Tendsto (fun m : ℕ ↦ hillPeriodicEigOn a q (2 * m + 2) -
      ((((2 * m + 2 : ℕ) : ℝ) * Real.pi / a) ^ 2)) atTop (𝓝 0) := by
  have h1 := ODE.tendsto_hillPeriodicEig_even_sub_atTop (intervalIntegrable_qScaled ha hq)
  simp only [integral_qScaled ha q, hq0, mul_zero, add_zero] at h1
  have h2 := (tendsto_const_nhds (x := (a ^ 2)⁻¹)).mul h1
  rw [mul_zero] at h2
  refine h2.congr fun m ↦ ?_
  rw [hillPeriodicEigOn_def]
  field_simp [ha.ne']

theorem tendsto_hillAntiperiodicEigOn_even_sub_atTop {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0) :
    Tendsto (fun m : ℕ ↦ hillAntiperiodicEigOn a q (2 * m) -
      ((((2 * m + 1 : ℕ) : ℝ) * Real.pi / a) ^ 2)) atTop (𝓝 0) := by
  have h1 := ODE.tendsto_hillAntiperiodicEig_even_sub_atTop (intervalIntegrable_qScaled ha hq)
  simp only [integral_qScaled ha q, hq0, mul_zero, add_zero] at h1
  have h2 := (tendsto_const_nhds (x := (a ^ 2)⁻¹)).mul h1
  rw [mul_zero] at h2
  refine h2.congr fun m ↦ ?_
  rw [hillAntiperiodicEigOn_def]
  field_simp [ha.ne']

theorem tendsto_hillAntiperiodicEigOn_odd_sub_atTop {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0) :
    Tendsto (fun m : ℕ ↦ hillAntiperiodicEigOn a q (2 * m + 1) -
      ((((2 * m + 1 : ℕ) : ℝ) * Real.pi / a) ^ 2)) atTop (𝓝 0) := by
  have h1 := ODE.tendsto_hillAntiperiodicEig_odd_sub_atTop (intervalIntegrable_qScaled ha hq)
  simp only [integral_qScaled ha q, hq0, mul_zero, add_zero] at h1
  have h2 := (tendsto_const_nhds (x := (a ^ 2)⁻¹)).mul h1
  rw [mul_zero] at h2
  refine h2.congr fun m ↦ ?_
  rw [hillAntiperiodicEigOn_def]
  field_simp [ha.ne']

end Scaling

/-! ### 2. Normalized Inner Product, Fourier Coefficients, and Half-Modes on `[0, a]` -/

section InnerAndFourier

private lemma intervalIntegral_star (a b : ℝ) (f : ℝ → ℂ) :
    (∫ x in a..b, star (f x)) = star (∫ x in a..b, f x) := by
  by_cases hf : IntervalIntegrable f volume a b
  · exact Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hf
  · have hsf : ¬ IntervalIntegrable (fun x ↦ star (f x)) volume a b := fun hs ↦ by
      have heq : f = fun x ↦ Complex.conjCLE (star (f x)) := funext fun x ↦ by
        simp only [Complex.conjCLE_apply, Complex.star_def, starRingEnd_self_apply]
      have hback := Complex.conjCLE.toContinuousLinearMap.integrable_comp hs.1
      have hback2 := Complex.conjCLE.toContinuousLinearMap.integrable_comp hs.2
      rw [heq] at hf
      exact hf ⟨hback, hback2⟩
    rw [intervalIntegral.integral_undef hf, intervalIntegral.integral_undef hsf, star_zero]

/-- Normalized `L²([0, a])` inner product `(f, g) = a⁻¹ ∫₀ᵃ f(x) conj(g(x)) dx`. -/
noncomputable def innerOn (a : ℝ) (f g : ℝ → ℂ) : ℂ :=
  (a : ℂ)⁻¹ * ∫ x in (0 : ℝ)..a, f x * star (g x)

theorem innerOn_def (a : ℝ) (f g : ℝ → ℂ) :
    innerOn a f g = (a : ℂ)⁻¹ * ∫ x in (0 : ℝ)..a, f x * star (g x) := by
  rw [innerOn]

/-- Fourier coefficient `c_k = (q, e^{i 2 k π x / a}) = a⁻¹ ∫₀ᵃ q(x) e^{-i 2 k π x / a} dx`. -/
noncomputable def fourierCoeffQ (a : ℝ) (q : ℝ → ℝ) (k : ℤ) : ℂ :=
  innerOn a (fun x ↦ (q x : ℂ)) (fun x ↦ fourier k (x : AddCircle a))

theorem fourierCoeffQ_def (a : ℝ) (q : ℝ → ℝ) (k : ℤ) :
    fourierCoeffQ a q k = innerOn a (fun x ↦ (q x : ℂ)) (fun x ↦ fourier k (x : AddCircle a)) := by
  rw [fourierCoeffQ]

theorem fourierCoeffQ_eq_fourierCoeffOn {a : ℝ} (ha : 0 < a) (q : ℝ → ℝ) (k : ℤ) :
    fourierCoeffQ a q k = fourierCoeffOn ha (fun x ↦ (q x : ℂ)) k := by
  rw [fourierCoeffQ_def, innerOn_def, fourierCoeffOn_eq_integral]
  simp only [sub_zero, one_div, Complex.real_smul, Complex.ofReal_inv]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [Complex.star_def, ← fourier_neg, fourier_coe_apply, fourier_coe_apply, sub_zero,
    smul_eq_mul, mul_comm]

@[simp]
theorem fourierCoeffQ_neg (a : ℝ) (q : ℝ → ℝ) (k : ℤ) :
    fourierCoeffQ a q (-k) = star (fourierCoeffQ a q k) := by
  rw [fourierCoeffQ_def, fourierCoeffQ_def, innerOn_def, innerOn_def, star_mul, mul_comm, star_inv₀]
  have ha_star : star (a : ℂ) = (a : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
  rw [ha_star, ← intervalIntegral_star]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal, fourier_neg,
    starRingEnd_self_apply, mul_comm]

@[simp]
theorem fourierCoeffQ_zero_of_integral_zero {a : ℝ} (q : ℝ → ℝ)
    (hq0 : ∫ t in (0 : ℝ)..a, q t = 0) : fourierCoeffQ a q 0 = 0 := by
  simp only [fourierCoeffQ_def, innerOn_def, fourier_zero, star_one, mul_one,
    intervalIntegral.integral_ofReal, hq0, Complex.ofReal_zero, mul_zero]

theorem norm_fourierCoeffQ_le {a : ℝ} (ha : 0 < a) (q : ℝ → ℝ) (k : ℤ) :
    ‖fourierCoeffQ a q k‖ ≤ a⁻¹ * ∫ x in (0 : ℝ)..a, |q x| := by
  rw [fourierCoeffQ_def, innerOn_def, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg ha.le]
  gcongr
  calc ‖∫ x in (0 : ℝ)..a, (q x : ℂ) * star (fourier k (x : AddCircle a))‖
      ≤ ∫ x in (0 : ℝ)..a, ‖(q x : ℂ) * star (fourier k (x : AddCircle a))‖ :=
        intervalIntegral.norm_integral_le_integral_norm ha.le
    _ = ∫ x in (0 : ℝ)..a, |q x| := intervalIntegral.integral_congr fun x _ ↦ by
        rw [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, fourier_apply,
          Circle.norm_coe, mul_one]

/-- Supremum `M = sup_{k ∈ ℤ} |c_k|` of Fourier coefficients (Eq. (2.3)). -/
noncomputable def supFourierCoeffQ (a : ℝ) (q : ℝ → ℝ) : ℝ :=
  sSup (Set.range fun k : ℤ ↦ ‖fourierCoeffQ a q k‖)

theorem supFourierCoeffQ_def (a : ℝ) (q : ℝ → ℝ) :
    supFourierCoeffQ a q = sSup (Set.range fun k : ℤ ↦ ‖fourierCoeffQ a q k‖) := by
  rw [supFourierCoeffQ]

theorem bddAbove_range_norm_fourierCoeffQ {a : ℝ} (ha : 0 < a) (q : ℝ → ℝ) :
    BddAbove (Set.range fun k : ℤ ↦ ‖fourierCoeffQ a q k‖) :=
  ⟨a⁻¹ * ∫ x in (0 : ℝ)..a, |q x|, by rintro _ ⟨k, rfl⟩; exact norm_fourierCoeffQ_le ha q k⟩

theorem norm_fourierCoeffQ_le_sup {a : ℝ} (ha : 0 < a) (q : ℝ → ℝ) (k : ℤ) :
    ‖fourierCoeffQ a q k‖ ≤ supFourierCoeffQ a q :=
  le_csSup (bddAbove_range_norm_fourierCoeffQ ha q) ⟨k, rfl⟩

theorem supFourierCoeffQ_nonneg (a : ℝ) (q : ℝ → ℝ) : 0 ≤ supFourierCoeffQ a q :=
  Real.sSup_nonneg (by rintro _ ⟨k, rfl⟩; exact norm_nonneg _)

/-- Half-integer Fourier mode `e^{i π N x / a}` on `[0, a]`. -/
noncomputable def halfModeOn (a : ℝ) (N : ℤ) (x : ℝ) : ℂ :=
  ODE.hillHalfMode N (x / a)

theorem halfModeOn_def (a : ℝ) (N : ℤ) (x : ℝ) :
    halfModeOn a N x = ODE.hillHalfMode N (x / a) := by
  rw [halfModeOn]

@[simp]
theorem halfModeOn_zero (a : ℝ) (x : ℝ) : halfModeOn a 0 x = 1 := by
  simp [halfModeOn_def]

@[simp]
theorem halfModeOn_neg (a : ℝ) (N : ℤ) (x : ℝ) :
    halfModeOn a (-N) x = star (halfModeOn a N x) := by
  simp [halfModeOn_def]

@[simp]
theorem norm_halfModeOn (a : ℝ) (N : ℤ) (x : ℝ) : ‖halfModeOn a N x‖ = 1 := by
  simp [halfModeOn_def]

@[simp]
theorem halfModeOn_eval_zero (a : ℝ) (N : ℤ) : halfModeOn a N 0 = 1 := by
  simp [halfModeOn_def]

@[simp]
theorem halfModeOn_eval_a {a : ℝ} (ha : a ≠ 0) (N : ℤ) :
    halfModeOn a N a = (-1 : ℂ) ^ N := by
  simp [halfModeOn_def, div_self ha]

theorem halfModeOn_add (a : ℝ) (M N : ℤ) (x : ℝ) :
    halfModeOn a (M + N) x = halfModeOn a M x * halfModeOn a N x := by
  simp [halfModeOn_def, ODE.hillHalfMode_add]

theorem halfModeOn_sub (a : ℝ) (M N : ℤ) (x : ℝ) :
    halfModeOn a (M - N) x = halfModeOn a M x * halfModeOn a (-N) x := by
  simp [halfModeOn_def, ODE.hillHalfMode_sub]

@[simp]
theorem halfModeOn_two_mul_eq_fourier {a : ℝ} (ha : a ≠ 0) (k : ℤ) (x : ℝ) :
    halfModeOn a (2 * k) x = fourier k (x : AddCircle a) := by
  rw [halfModeOn_def, ODE.hillHalfMode_def, fourier_coe_apply]
  congr 1
  push_cast
  field_simp [ha]

/-- Eigenfunction coefficient `(y, e^{i (N - 2k) π x / a})` (`k = 0` gives `u`,
`k = N` gives `v`). -/
noncomputable def eigenCoeff (a : ℝ) (y : ℝ → ℂ) (N k : ℤ) : ℂ :=
  innerOn a y (halfModeOn a (N - 2 * k))

theorem eigenCoeff_def (a : ℝ) (y : ℝ → ℂ) (N k : ℤ) :
    eigenCoeff a y N k = innerOn a y (halfModeOn a (N - 2 * k)) := by
  rw [eigenCoeff]

/-- Scaled normalized eigenfunction coefficient equals `[0, 1]` inner product. -/
theorem eigenCoeff_eq_scaled {a : ℝ} (ha : 0 < a) (y : ℝ → ℂ) (N k : ℤ) :
    eigenCoeff a y N k =
      ∫ u in (0 : ℝ)..1, y (a * u) * star (ODE.hillHalfMode (N - 2 * k) u) := by
  rw [eigenCoeff_def, innerOn_def]
  have hc := intervalIntegral.integral_comp_mul_left
    (f := fun x ↦ y x * star (halfModeOn a (N - 2 * k) x)) (a := (0 : ℝ)) (b := 1) ha.ne'
  simp only [mul_zero, mul_one, Complex.real_smul, Complex.ofReal_inv] at hc
  calc (a : ℂ)⁻¹ * ∫ x in (0 : ℝ)..a, y x * star (halfModeOn a (N - 2 * k) x)
      = ∫ u in (0 : ℝ)..1, y (a * u) * star (halfModeOn a (N - 2 * k) (a * u)) := by
          rw [hc]
    _ = ∫ u in (0 : ℝ)..1, y (a * u) * star (ODE.hillHalfMode (N - 2 * k) u) := by
          refine intervalIntegral.integral_congr fun u _ ↦ ?_
          rw [halfModeOn_def, mul_div_cancel_left₀ _ ha.ne']

theorem innerOn_self_eq_scaled {a : ℝ} (ha : 0 < a) (y : ℝ → ℂ) :
    innerOn a y y = ((∫ u in (0 : ℝ)..1, ‖y (a * u)‖ ^ 2 : ℝ) : ℂ) := by
  rw [innerOn_def]
  have hc := intervalIntegral.integral_comp_mul_left
    (f := fun x ↦ y x * star (y x)) (a := (0 : ℝ)) (b := 1) ha.ne'
  simp only [mul_zero, mul_one, Complex.real_smul, Complex.ofReal_inv] at hc
  rw [← hc]
  have heq : (fun u : ℝ ↦ y (a * u) * star (y (a * u))) =
      fun u : ℝ ↦ ((‖y (a * u)‖ ^ 2 : ℝ) : ℂ) := by
    ext u
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [heq, intervalIntegral.integral_ofReal]

/-- Existence of a `[0, a]`-normalized periodic eigenpair at `hillPeriodicEigOn a q n`. -/
theorem exists_normalized_periodic_eigenpairOn {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (n : ℕ) :
    ∃ y y', IsTwistedHillEigenpairOn a q (hillPeriodicEigOn a q n : ℂ) 1 y y' ∧
      innerOn a y y = 1 := by
  have hqs := intervalIntegrable_qScaled ha hq
  have hΔ := ODE.hillDiscriminant_hillPeriodicEig hqs n
  obtain ⟨w, w', hw, hwn⟩ := ODE.exists_normalized_periodic_eigenpair hqs hΔ
  let y : ℝ → ℂ := fun x ↦ w (x / a)
  let y' : ℝ → ℂ := fun x ↦ (a : ℂ)⁻¹ * w' (x / a)
  refine ⟨y, y', ?_, ?_⟩
  · rw [isTwistedHillEigenpairOn_iff_scaled ha]
    have hy : (fun u ↦ y (a * u)) = w := funext fun u ↦ by
      simp [y, mul_div_cancel_left₀ _ ha.ne']
    have hy' : (fun u ↦ (a : ℂ) * y' (a * u)) = w' := funext fun u ↦ by
      simp [y', mul_div_cancel_left₀ _ ha.ne', Complex.ofReal_ne_zero.mpr ha.ne']
    have hlam : ((a : ℂ) ^ 2 * (hillPeriodicEigOn a q n : ℂ)) =
        (ODE.hillPeriodicEig (qScaled a q) n : ℂ) := by
      rw [hillPeriodicEigOn_def]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr ha.ne']
    rwa [hy, hy', hlam]
  · rw [innerOn_self_eq_scaled ha]
    have hy : (fun u ↦ ‖y (a * u)‖ ^ 2) = fun u ↦ ‖w u‖ ^ 2 := funext fun u ↦ by
      simp [y, mul_div_cancel_left₀ _ ha.ne']
    rw [hy, hwn, Complex.ofReal_one]

/-- Existence of a `[0, a]`-normalized antiperiodic eigenpair at `hillAntiperiodicEigOn a q n`. -/
theorem exists_normalized_antiperiodic_eigenpairOn {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (n : ℕ) :
    ∃ y y', IsTwistedHillEigenpairOn a q (hillAntiperiodicEigOn a q n : ℂ) (-1) y y' ∧
      innerOn a y y = 1 := by
  have hqs := intervalIntegrable_qScaled ha hq
  have hΔ := ODE.hillDiscriminant_hillAntiperiodicEig hqs n
  obtain ⟨w, w', hw, hwn⟩ := ODE.exists_normalized_antiperiodic_eigenpair hqs hΔ
  let y : ℝ → ℂ := fun x ↦ w (x / a)
  let y' : ℝ → ℂ := fun x ↦ (a : ℂ)⁻¹ * w' (x / a)
  refine ⟨y, y', ?_, ?_⟩
  · rw [isTwistedHillEigenpairOn_iff_scaled ha]
    have hy : (fun u ↦ y (a * u)) = w := funext fun u ↦ by
      simp [y, mul_div_cancel_left₀ _ ha.ne']
    have hy' : (fun u ↦ (a : ℂ) * y' (a * u)) = w' := funext fun u ↦ by
      simp [y', mul_div_cancel_left₀ _ ha.ne', Complex.ofReal_ne_zero.mpr ha.ne']
    have hlam : ((a : ℂ) ^ 2 * (hillAntiperiodicEigOn a q n : ℂ)) =
        (ODE.hillAntiperiodicEig (qScaled a q) n : ℂ) := by
      rw [hillAntiperiodicEigOn_def]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr ha.ne']
    rwa [hy, hy', hlam]
  · rw [innerOn_self_eq_scaled ha]
    have hy : (fun u ↦ ‖y (a * u)‖ ^ 2) = fun u ↦ ‖w u‖ ^ 2 := funext fun u ↦ by
      simp [y, mul_div_cancel_left₀ _ ha.ne']
    rw [hy, hwn, Complex.ofReal_one]

private lemma exists_two_orthonormal_twistedOn_iff {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (lam : ℝ) (ε : ℂ) :
    (∃ w₁ w₁' w₂ w₂',
        ODE.IsTwistedHillEigenpair (qScaled a q) (a ^ 2 * lam) ε w₁ w₁' ∧
        ODE.IsTwistedHillEigenpair (qScaled a q) (a ^ 2 * lam) ε w₂ w₂' ∧
        ∫ u in (0 : ℝ)..1, ‖w₁ u‖ ^ 2 = 1 ∧
        ∫ u in (0 : ℝ)..1, ‖w₂ u‖ ^ 2 = 1 ∧
        ∫ u in (0 : ℝ)..1, w₁ u * star (w₂ u) = 0) ↔
      (∃ y₁ y₁' y₂ y₂',
        IsTwistedHillEigenpairOn a q (lam : ℂ) ε y₁ y₁' ∧
        IsTwistedHillEigenpairOn a q (lam : ℂ) ε y₂ y₂' ∧
        innerOn a y₁ y₁ = 1 ∧ innerOn a y₂ y₂ = 1 ∧ innerOn a y₁ y₂ = 0) := by
  constructor
  · rintro ⟨w₁, w₁', w₂, w₂', hw₁, hw₂, hn₁, hn₂, horth⟩
    let y₁ : ℝ → ℂ := fun x ↦ w₁ (x / a)
    let y₁' : ℝ → ℂ := fun x ↦ (a : ℂ)⁻¹ * w₁' (x / a)
    let y₂ : ℝ → ℂ := fun x ↦ w₂ (x / a)
    let y₂' : ℝ → ℂ := fun x ↦ (a : ℂ)⁻¹ * w₂' (x / a)
    have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    refine ⟨y₁, y₁', y₂, y₂', ?_, ?_, ?_, ?_, ?_⟩
    · rw [isTwistedHillEigenpairOn_iff_scaled ha]
      have h1 : (fun u ↦ y₁ (a * u)) = w₁ := funext fun u ↦ by
        simp [y₁, mul_div_cancel_left₀ _ ha.ne']
      have h1' : (fun u ↦ (a : ℂ) * y₁' (a * u)) = w₁' := funext fun u ↦ by
        simp [y₁', mul_div_cancel_left₀ _ ha.ne', ha_c]
      simpa [h1, h1', Complex.ofReal_mul, Complex.ofReal_pow] using hw₁
    · rw [isTwistedHillEigenpairOn_iff_scaled ha]
      have h2 : (fun u ↦ y₂ (a * u)) = w₂ := funext fun u ↦ by
        simp [y₂, mul_div_cancel_left₀ _ ha.ne']
      have h2' : (fun u ↦ (a : ℂ) * y₂' (a * u)) = w₂' := funext fun u ↦ by
        simp [y₂', mul_div_cancel_left₀ _ ha.ne', ha_c]
      simpa [h2, h2', Complex.ofReal_mul, Complex.ofReal_pow] using hw₂
    · rw [innerOn_self_eq_scaled ha]
      simp [y₁, mul_div_cancel_left₀ _ ha.ne', hn₁]
    · rw [innerOn_self_eq_scaled ha]
      simp [y₂, mul_div_cancel_left₀ _ ha.ne', hn₂]
    · rw [innerOn_def]
      have hc := intervalIntegral.integral_comp_mul_left
        (f := fun x ↦ y₁ x * star (y₂ x)) (a := (0 : ℝ)) (b := 1) ha.ne'
      simp only [mul_zero, mul_one, Complex.real_smul, Complex.ofReal_inv] at hc
      rw [← hc]
      simpa [y₁, y₂, mul_div_cancel_left₀ _ ha.ne', Complex.star_def] using horth
  · rintro ⟨y₁, y₁', y₂, y₂', hy₁, hy₂, hn₁, hn₂, horth⟩
    rw [isTwistedHillEigenpairOn_iff_scaled ha] at hy₁ hy₂
    refine ⟨fun u ↦ y₁ (a * u), fun u ↦ (a : ℂ) * y₁' (a * u),
      fun u ↦ y₂ (a * u), fun u ↦ (a : ℂ) * y₂' (a * u), ?_, ?_, ?_, ?_, ?_⟩
    · simpa [Complex.ofReal_mul, Complex.ofReal_pow] using hy₁
    · simpa [Complex.ofReal_mul, Complex.ofReal_pow] using hy₂
    · rw [innerOn_self_eq_scaled ha] at hn₁
      exact Complex.ofReal_injective (by simpa using hn₁)
    · rw [innerOn_self_eq_scaled ha] at hn₂
      exact Complex.ofReal_injective (by simpa using hn₂)
    · rw [innerOn_def] at horth
      have hc := intervalIntegral.integral_comp_mul_left
        (f := fun x ↦ y₁ x * star (y₂ x)) (a := (0 : ℝ)) (b := 1) ha.ne'
      simp only [mul_zero, mul_one, Complex.real_smul, Complex.ofReal_inv] at hc
      rwa [← hc] at horth

private lemma isPeriodicHillEigenpair_iff_twisted {q : ℝ → ℝ} {lam : ℂ} {y y' : ℝ → ℂ} :
    ODE.IsPeriodicHillEigenpair q lam y y' ↔ ODE.IsTwistedHillEigenpair q lam 1 y y' := by
  rw [ODE.isPeriodicHillEigenpair_iff, ODE.isTwistedHillEigenpair_iff, one_mul, one_mul]

private lemma isAntiperiodicHillEigenpair_iff_twisted {q : ℝ → ℝ} {lam : ℂ} {y y' : ℝ → ℂ} :
    ODE.IsAntiperiodicHillEigenpair q lam y y' ↔ ODE.IsTwistedHillEigenpair q lam (-1) y y' := by
  rw [ODE.isAntiperiodicHillEigenpair_iff, ODE.isTwistedHillEigenpair_iff, neg_one_mul, neg_one_mul]

/-- Monodromy `hillFundMat ... 1 = 1` iff two `[0, a]`-orthonormal periodic eigenpairs exist. -/
theorem exists_two_orthonormal_periodic_eigenpairsOn_iff {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (lam : ℝ) :
    ODE.hillFundMat (qScaled a q) (a ^ 2 * lam) 1 = 1 ↔
      ∃ y₁ y₁' y₂ y₂',
        IsTwistedHillEigenpairOn a q (lam : ℂ) 1 y₁ y₁' ∧
        IsTwistedHillEigenpairOn a q (lam : ℂ) 1 y₂ y₂' ∧
        innerOn a y₁ y₁ = 1 ∧ innerOn a y₂ y₂ = 1 ∧ innerOn a y₁ y₂ = 0 := by
  rw [ODE.exists_two_orthonormal_periodic_eigenpairs_iff (intervalIntegrable_qScaled ha hq)
    (a ^ 2 * lam)]
  simp only [isPeriodicHillEigenpair_iff_twisted, Complex.ofReal_mul, Complex.ofReal_pow]
  exact exists_two_orthonormal_twistedOn_iff ha lam 1

/-- Monodromy `hillFundMat ... 1 = -1` iff two `[0, a]`-orthonormal antiperiodic eigenpairs
exist. -/
theorem exists_two_orthonormal_antiperiodic_eigenpairsOn_iff {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (lam : ℝ) :
    ODE.hillFundMat (qScaled a q) (a ^ 2 * lam) 1 = -1 ↔
      ∃ y₁ y₁' y₂ y₂',
        IsTwistedHillEigenpairOn a q (lam : ℂ) (-1) y₁ y₁' ∧
        IsTwistedHillEigenpairOn a q (lam : ℂ) (-1) y₂ y₂' ∧
        innerOn a y₁ y₁ = 1 ∧ innerOn a y₂ y₂ = 1 ∧ innerOn a y₁ y₂ = 0 := by
  rw [ODE.exists_two_orthonormal_antiperiodic_eigenpairs_iff (intervalIntegrable_qScaled ha hq)
    (a ^ 2 * lam)]
  simp only [isAntiperiodicHillEigenpair_iff_twisted, Complex.ofReal_mul, Complex.ofReal_pow]
  exact exists_two_orthonormal_twistedOn_iff ha lam (-1)

/-- Orthogonality of `[0, a]` twisted eigenpairs at distinct real eigenvalues with
`ε₁ * star ε₂ = 1`. -/
theorem isTwistedHillEigenpairOn_integral_mul_star_eq_zero {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) {lam₁ lam₂ : ℝ} {ε₁ ε₂ : ℂ}
    {y₁ y₁' y₂ y₂' : ℝ → ℂ} (h₁ : IsTwistedHillEigenpairOn a q (lam₁ : ℂ) ε₁ y₁ y₁')
    (h₂ : IsTwistedHillEigenpairOn a q (lam₂ : ℂ) ε₂ y₂ y₂') (hne : lam₁ ≠ lam₂)
    (hε : ε₁ * star ε₂ = 1) : innerOn a y₁ y₂ = 0 := by
  rw [isTwistedHillEigenpairOn_iff_scaled ha] at h₁ h₂
  have hqs := intervalIntegrable_qScaled ha hq
  have hne' : a ^ 2 * lam₁ ≠ a ^ 2 * lam₂ := fun heq ↦
    hne (mul_left_cancel₀ (pow_ne_zero 2 ha.ne') heq)
  have horth := ODE.IsTwistedHillEigenpair.integral_mul_star_eq_zero
    (by simpa [Complex.ofReal_mul, Complex.ofReal_pow] using h₁)
    (by simpa [Complex.ofReal_mul, Complex.ofReal_pow] using h₂) hqs hne' hε
  rw [innerOn_def]
  have hc := intervalIntegral.integral_comp_mul_left
    (f := fun x ↦ y₁ x * star (y₂ x)) (a := (0 : ℝ)) (b := 1) ha.ne'
  simp only [mul_zero, mul_one, Complex.real_smul, Complex.ofReal_inv] at hc
  rw [← hc, horth]

end InnerAndFourier

/-! ### 3. Oscillation Modulus `ρ`, Uniform Riemann–Lebesgue (Lemma 1), and Hypotheses -/

section RhoAndConditions

/-- Uniform Fourier oscillation modulus `ρ(N) = sup_{0 ≤ x ≤ a} |∫₀ˣ q(t) e^{-i 2 N π t / a} dt|`
(Eq. (1.4), `main.tex:145–148`). -/
noncomputable def rhoOsc (a : ℝ) (q : ℝ → ℝ) (N : ℕ) : ℝ :=
  sSup ((fun x : ℝ ↦ ‖∫ t in (0 : ℝ)..x,
    (q t : ℂ) * star (fourier (N : ℤ) (t : AddCircle a))‖) '' Icc 0 a)

theorem rhoOsc_def (a : ℝ) (q : ℝ → ℝ) (N : ℕ) :
    rhoOsc a q N = sSup ((fun x : ℝ ↦ ‖∫ t in (0 : ℝ)..x,
      (q t : ℂ) * star (fourier (N : ℤ) (t : AddCircle a))‖) '' Icc 0 a) := by
  rw [rhoOsc]

theorem rhoOsc_nonneg (a : ℝ) (q : ℝ → ℝ) (N : ℕ) : 0 ≤ rhoOsc a q N := by
  rw [rhoOsc_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _

theorem rhoOsc_eq_pos_sign (a : ℝ) (q : ℝ → ℝ) (N : ℕ) :
    rhoOsc a q N = sSup ((fun x : ℝ ↦ ‖∫ t in (0 : ℝ)..x,
      (q t : ℂ) * fourier (N : ℤ) (t : AddCircle a)‖) '' Icc 0 a) := by
  rw [rhoOsc_def]
  congr 1
  ext y
  simp only [mem_image]
  constructor <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩
  · rw [← Complex.norm_conj, ← Complex.star_def, ← intervalIntegral_star]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp
  · rw [← Complex.norm_conj, ← Complex.star_def, ← intervalIntegral_star]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp

theorem bddAbove_rhoOsc_image {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (N : ℕ) :
    BddAbove ((fun x : ℝ ↦ ‖∫ t in (0 : ℝ)..x,
      (q t : ℂ) * star (fourier (N : ℤ) (t : AddCircle a))‖) '' Icc 0 a) := by
  refine ⟨∫ t in (0 : ℝ)..a, |q t|, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hsub : Ioc 0 x ⊆ Ioc 0 a := Ioc_subset_Ioc_right hx.2
  calc ‖∫ t in (0 : ℝ)..x, (q t : ℂ) * star (fourier (N : ℤ) (t : AddCircle a))‖
      ≤ ∫ t in (0 : ℝ)..x, ‖(q t : ℂ) * star (fourier (N : ℤ) (t : AddCircle a))‖ :=
        intervalIntegral.norm_integral_le_integral_norm hx.1
    _ = ∫ t in (0 : ℝ)..x, |q t| := intervalIntegral.integral_congr fun t _ ↦ by
        rw [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, fourier_apply,
          Circle.norm_coe, mul_one]
    _ ≤ ∫ t in (0 : ℝ)..a, |q t| := by
        rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le ha.le]
        exact setIntegral_mono_set hq.abs.1 (ae_of_all _ fun t ↦ abs_nonneg _)
          hsub.eventuallySubset

theorem norm_integral_fourier_le_rhoOsc {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (N : ℕ) {x : ℝ} (hx : x ∈ Icc 0 a) :
    ‖∫ t in (0 : ℝ)..x, (q t : ℂ) * star (fourier (N : ℤ) (t : AddCircle a))‖ ≤ rhoOsc a q N := by
  rw [rhoOsc_def]
  exact le_csSup (bddAbove_rhoOsc_image ha hq N) ⟨x, hx, rfl⟩

theorem norm_integral_fourier_pos_le_rhoOsc {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (N : ℕ) {x : ℝ} (hx : x ∈ Icc 0 a) :
    ‖∫ t in (0 : ℝ)..x, (q t : ℂ) * fourier (N : ℤ) (t : AddCircle a)‖ ≤ rhoOsc a q N := by
  have h1 := norm_integral_fourier_le_rhoOsc ha hq N hx
  have hnorm : ‖∫ t in (0 : ℝ)..x, (q t : ℂ) * fourier (N : ℤ) (t : AddCircle a)‖ =
      ‖∫ t in (0 : ℝ)..x, (q t : ℂ) * star (fourier (N : ℤ) (t : AddCircle a))‖ := by
    rw [← Complex.norm_conj, ← Complex.star_def, ← intervalIntegral_star]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp
  rwa [hnorm]

theorem norm_fourierCoeffQ_le_rhoOsc {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (N : ℕ) :
    ‖fourierCoeffQ a q (N : ℤ)‖ ≤ a⁻¹ * rhoOsc a q N := by
  rw [fourierCoeffQ_def, innerOn_def, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg ha.le]
  exact mul_le_mul_of_nonneg_left
    (norm_integral_fourier_le_rhoOsc ha hq N (right_mem_Icc.mpr ha.le)) (inv_nonneg.mpr ha.le)

theorem norm_fourierCoeffQ_neg_le_rhoOsc {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (N : ℕ) :
    ‖fourierCoeffQ a q (-(N : ℤ))‖ ≤ a⁻¹ * rhoOsc a q N := by
  rw [fourierCoeffQ_neg, norm_star]
  exact norm_fourierCoeffQ_le_rhoOsc ha hq N

/-- **Lemma 1 (`main.tex:140–142`) and Eq. (1.4) (`main.tex:145–148`)**: uniform Riemann–Lebesgue
vanishing on `[0, a]` and `ρ(N) → 0`. -/
theorem tendsto_uniform_integral_fourier_atTop {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) :
    ∀ ε > 0, ∀ᶠ m : ℤ in cocompact ℤ, ∀ x ∈ Icc 0 a,
      ‖∫ t in (0 : ℝ)..x, (q t : ℂ) * fourier m (t : AddCircle a)‖ < ε := by
  have hqc : IntervalIntegrable (fun t ↦ (q t : ℂ)) volume 0 a :=
    ⟨Complex.ofRealCLM.integrable_comp hq.1, Complex.ofRealCLM.integrable_comp hq.2⟩
  have hrl := MeasureTheory.tendsto_uniform_intervalIntegral_fourier_cocompact (a := 0) (b := a)
    ha hqc
  intro ε hε
  filter_upwards [hrl ε hε] with m hm x hx
  have heq : (∫ t in (0 : ℝ)..x, (q t : ℂ) * fourier m (t : AddCircle a)) =
      ∫ t in (0 : ℝ)..x, fourier m (t : AddCircle (a - 0)) • (q t : ℂ) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [fourier_coe_apply, fourier_coe_apply]
    simp only [smul_eq_mul, mul_comm, sub_zero]
  rw [heq]
  exact hm x hx

theorem tendsto_rhoOsc_cocompact {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) :
    Tendsto (fun N : ℕ ↦ rhoOsc a q N) atTop (𝓝 0) := by
  have hqc : IntervalIntegrable (fun t ↦ (q t : ℂ)) volume 0 a :=
    ⟨Complex.ofRealCLM.integrable_comp hq.1, Complex.ofRealCLM.integrable_comp hq.2⟩
  have hs := MeasureTheory.tendsto_sSup_norm_intervalIntegral_fourier_cocompact (a := 0) (b := a)
    ha hqc
  have hnat : Tendsto (fun N : ℕ ↦ (N : ℤ)) atTop (cocompact ℤ) := by
    rw [hasBasis_cocompact.tendsto_right_iff]
    intro K hK
    have hK_bdd : BddAbove K := hK.finite_of_discrete.bddAbove
    obtain ⟨M, hM⟩ := hK_bdd
    rw [eventually_atTop]
    refine ⟨(M + 1).toNat, fun N hN hmem ↦ ?_⟩
    have h1 := hM hmem
    omega
  refine (hs.comp hnat).congr fun N ↦ ?_
  rw [Function.comp_apply, rhoOsc_eq_pos_sign]
  congr 1
  ext y
  simp only [mem_image]
  constructor <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩ <;>
    · congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [fourier_coe_apply, fourier_coe_apply]
      simp only [smul_eq_mul, mul_comm, sub_zero]

theorem tendsto_rhoOsc_periodic_atTop {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) :
    Tendsto (fun m : ℕ ↦ rhoOsc a q (2 * m + 2)) atTop (𝓝 0) :=
  (tendsto_rhoOsc_cocompact ha hq).comp (tendsto_atTop_atTop.mpr fun K ↦ ⟨K, fun _ hm ↦ by omega⟩)

theorem tendsto_rhoOsc_antiperiodic_atTop {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) :
    Tendsto (fun m : ℕ ↦ rhoOsc a q (2 * m + 1)) atTop (𝓝 0) :=
  (tendsto_rhoOsc_cocompact ha hq).comp (tendsto_atTop_atTop.mpr fun K ↦ ⟨K, fun _ hm ↦ by omega⟩)

/-- Main asymptotic hypothesis Eq. (1.5) (`main.tex:155`):
`c_{2m+2} ≠ 0` eventually and `ρ(m) / (m * c_{2m+2}) → 0`. -/
def HasMainCondition (a : ℝ) (q : ℝ → ℝ) : Prop :=
  (∀ᶠ m : ℕ in atTop, fourierCoeffQ a q (2 * m + 2 : ℤ) ≠ 0) ∧
    Tendsto (fun m : ℕ ↦ (rhoOsc a q (2 * m + 2) : ℂ) /
      ((m : ℂ) * fourierCoeffQ a q (2 * m + 2 : ℤ))) atTop (𝓝 0)

theorem hasMainCondition_def (a : ℝ) (q : ℝ → ℝ) :
    HasMainCondition a q =
      ((∀ᶠ m : ℕ in atTop, fourierCoeffQ a q (2 * m + 2 : ℤ) ≠ 0) ∧
        Tendsto (fun m : ℕ ↦ (rhoOsc a q (2 * m + 2) : ℂ) /
          ((m : ℂ) * fourierCoeffQ a q (2 * m + 2 : ℤ))) atTop (𝓝 0)) := by
  rw [HasMainCondition]

theorem hasMainCondition_iff_norm {a : ℝ} {q : ℝ → ℝ} :
    HasMainCondition a q ↔
      (∀ᶠ m : ℕ in atTop, fourierCoeffQ a q (2 * m + 2 : ℤ) ≠ 0) ∧
        Tendsto (fun m : ℕ ↦ rhoOsc a q (2 * m + 2) /
          ((m : ℝ) * ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖)) atTop (𝓝 0) := by
  rw [hasMainCondition_def]
  refine and_congr_right fun _ ↦ ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_congr fun m ↦ ?_
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (rhoOsc_nonneg a q _), norm_mul,
    Complex.norm_natCast]

/-- Antiperiodic counterpart of Eq. (1.5) (`Remark 1`, `main.tex:557`). -/
def HasAntiperiodicMainCondition (a : ℝ) (q : ℝ → ℝ) : Prop :=
  (∀ᶠ m : ℕ in atTop, fourierCoeffQ a q (2 * m + 1 : ℤ) ≠ 0) ∧
    Tendsto (fun m : ℕ ↦ (rhoOsc a q (2 * m + 1) : ℂ) /
      ((m : ℂ) * fourierCoeffQ a q (2 * m + 1 : ℤ))) atTop (𝓝 0)

theorem hasAntiperiodicMainCondition_def (a : ℝ) (q : ℝ → ℝ) :
    HasAntiperiodicMainCondition a q =
      ((∀ᶠ m : ℕ in atTop, fourierCoeffQ a q (2 * m + 1 : ℤ) ≠ 0) ∧
        Tendsto (fun m : ℕ ↦ (rhoOsc a q (2 * m + 1) : ℂ) /
          ((m : ℂ) * fourierCoeffQ a q (2 * m + 1 : ℤ))) atTop (𝓝 0)) := by
  rw [HasAntiperiodicMainCondition]

/-- Asymptotic comparability `u_m ~ v_m` (`main.tex:163`): `c₁ < |u_m / v_m| < c₂` eventually. -/
def AsympSim (u v : ℕ → ℂ) : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧ (∀ᶠ m : ℕ in atTop, v m ≠ 0) ∧
    ∀ᶠ m : ℕ in atTop, c₁ < ‖u m‖ / ‖v m‖ ∧ ‖u m‖ / ‖v m‖ < c₂

theorem asympSim_def (u v : ℕ → ℂ) :
    AsympSim u v = (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧ (∀ᶠ m : ℕ in atTop, v m ≠ 0) ∧
      ∀ᶠ m : ℕ in atTop, c₁ < ‖u m‖ / ‖v m‖ ∧ ‖u m‖ / ‖v m‖ < c₂) := by
  rw [AsympSim]

/-- Condition Eq. (1.6) (`main.tex:161`): `c_{2m+2} ~ ρ(m)`. -/
def HasConditionC1 (a : ℝ) (q : ℝ → ℝ) : Prop :=
  AsympSim (fun m : ℕ ↦ fourierCoeffQ a q (2 * m + 2 : ℤ))
    (fun m : ℕ ↦ (rhoOsc a q (2 * m + 2) : ℂ))

theorem hasConditionC1_def (a : ℝ) (q : ℝ → ℝ) :
    HasConditionC1 a q = AsympSim (fun m : ℕ ↦ fourierCoeffQ a q (2 * m + 2 : ℤ))
      (fun m : ℕ ↦ (rhoOsc a q (2 * m + 2) : ℂ)) := by
  rw [HasConditionC1]

/-- Condition Eq. (1.7) (`main.tex:166`): `|c_{2m+2}| > ε m⁻¹` for some `ε > 0`. -/
def HasConditionC2 (a : ℝ) (q : ℝ → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in atTop, ε * (m : ℝ)⁻¹ < ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖

theorem hasConditionC2_def (a : ℝ) (q : ℝ → ℝ) :
    HasConditionC2 a q = (∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ m : ℕ in atTop, ε * (m : ℝ)⁻¹ < ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖) := by
  rw [HasConditionC2]

theorem HasConditionC1.hasMainCondition {a : ℝ} {q : ℝ → ℝ} (h : HasConditionC1 a q) :
    HasMainCondition a q := by
  rw [hasConditionC1_def, asympSim_def] at h
  obtain ⟨c₁, c₂, hc₁, _, hv, hbd⟩ := h
  rw [hasMainCondition_iff_norm]
  refine ⟨?_, ?_⟩
  · filter_upwards [hv, hbd] with m hm hm_bd
    have hr_pos : 0 < rhoOsc a q (2 * m + 2) := by
      have hne : rhoOsc a q (2 * m + 2) ≠ 0 := by simpa [Complex.ofReal_eq_zero] using hm
      exact lt_of_le_of_ne (rhoOsc_nonneg a q _) hne.symm
    have hnum_pos : 0 < ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖ / rhoOsc a q (2 * m + 2) := by
      have hnorm_v : ‖(rhoOsc a q (2 * m + 2) : ℂ)‖ = rhoOsc a q (2 * m + 2) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (rhoOsc_nonneg a q _)]
      rw [← hnorm_v]
      exact hc₁.trans hm_bd.1
    exact norm_ne_zero_iff.mp (mul_pos hnum_pos hr_pos |>.trans_eq
      (div_mul_cancel₀ _ hr_pos.ne')).ne'
  · refine squeeze_zero' (Eventually.of_forall fun m ↦
        div_nonneg (rhoOsc_nonneg _ _ _) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))) ?_
      ((tendsto_const_nhds (x := c₁⁻¹)).div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [hv, hbd, eventually_gt_atTop 0] with m hm hm_bd hm0
    have hnorm_v : ‖(rhoOsc a q (2 * m + 2) : ℂ)‖ = rhoOsc a q (2 * m + 2) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (rhoOsc_nonneg a q _)]
    rw [hnorm_v] at hm_bd
    have hr_pos : 0 < rhoOsc a q (2 * m + 2) := by
      have hne : rhoOsc a q (2 * m + 2) ≠ 0 := by simpa [Complex.ofReal_eq_zero] using hm
      exact lt_of_le_of_ne (rhoOsc_nonneg a q _) hne.symm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
    have hfc_pos : c₁ * rhoOsc a q (2 * m + 2) < ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖ :=
      (lt_div_iff₀ hr_pos).mp hm_bd.1
    rw [div_le_div_iff₀ (mul_pos hm_pos (lt_trans (mul_pos hc₁ hr_pos) hfc_pos)) hm_pos]
    calc rhoOsc a q (2 * m + 2) * (m : ℝ)
        ≤ (‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖ / c₁) * (m : ℝ) := by
          gcongr; exact ((lt_div_iff₀ hc₁).mpr (by linarith)).le
      _ = c₁⁻¹ * ((m : ℝ) * ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖) := by ring

theorem HasConditionC2.hasMainCondition {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (h : HasConditionC2 a q) :
    HasMainCondition a q := by
  rw [hasConditionC2_def] at h
  obtain ⟨ε, hε, hbd⟩ := h
  rw [hasMainCondition_iff_norm]
  refine ⟨?_, ?_⟩
  · filter_upwards [hbd, eventually_gt_atTop 0] with m hm hm0
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
    exact norm_ne_zero_iff.mp ((mul_pos hε (inv_pos.mpr hm_pos)).trans hm).ne'
  · refine squeeze_zero' (Eventually.of_forall fun m ↦
        div_nonneg (rhoOsc_nonneg _ _ _) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))) ?_
      (by simpa only [zero_div] using (tendsto_rhoOsc_periodic_atTop ha hq).div_const ε)
    filter_upwards [hbd, eventually_gt_atTop 0] with m hm hm0
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
    have hmul : ε < (m : ℝ) * ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖ := by
      have := mul_lt_mul_of_pos_left hm hm_pos
      rwa [mul_left_comm, mul_inv_cancel₀ hm_pos.ne', mul_one] at this
    exact div_le_div_of_nonneg_left (rhoOsc_nonneg a q _) hε hmul.le

end RhoAndConditions

/-! ### 4. Spectral Denominators, Auxiliary Antiderivatives, and Perturbation Series -/

section SeriesDefs

/-- Spectral denominator `λ - (M π / a)²` (`Λ_{m,j,k}` in Eq. (2.1)). -/
noncomputable def eigDiff (a : ℝ) (lam : ℝ) (M : ℤ) : ℂ :=
  ((lam - (((M : ℝ) * Real.pi / a) ^ 2) : ℝ) : ℂ)

theorem eigDiff_def (a : ℝ) (lam : ℝ) (M : ℤ) :
    eigDiff a lam M = ((lam - (((M : ℝ) * Real.pi / a) ^ 2) : ℝ) : ℂ) := by
  rw [eigDiff]

@[simp]
theorem eigDiff_neg (a : ℝ) (lam : ℝ) (M : ℤ) : eigDiff a lam (-M) = eigDiff a lam M := by
  simp only [eigDiff_def, Int.cast_neg]
  congr 1; ring

/-- Auxiliary antiderivative `G(a, q, N, x) = a⁻¹ ∫₀ˣ q(t) e^{-i 2 N π t / a} dt - a⁻¹ c_N x`.
Specializing `N = 2m+2` gives `G⁺(x, m)` and `N = -(2m+2)` gives `G⁻(x, m)` (Eq. (3.6)). -/
noncomputable def auxG (a : ℝ) (q : ℝ → ℝ) (N : ℤ) (x : ℝ) : ℂ :=
  (a : ℂ)⁻¹ * (∫ t in (0 : ℝ)..x, (q t : ℂ) * star (fourier N (t : AddCircle a))) -
    (a : ℂ)⁻¹ * fourierCoeffQ a q N * (x : ℂ)

theorem auxG_def (a : ℝ) (q : ℝ → ℝ) (N : ℤ) (x : ℝ) :
    auxG a q N x =
      (a : ℂ)⁻¹ * (∫ t in (0 : ℝ)..x, (q t : ℂ) * star (fourier N (t : AddCircle a))) -
        (a : ℂ)⁻¹ * fourierCoeffQ a q N * (x : ℂ) := by
  rw [auxG]

@[simp]
theorem auxG_zero (a : ℝ) (q : ℝ → ℝ) (N : ℤ) : auxG a q N 0 = 0 := by
  simp [auxG_def]

@[simp]
theorem auxG_eval_a {a : ℝ} (ha : a ≠ 0) (q : ℝ → ℝ) (N : ℤ) : auxG a q N a = 0 := by
  rw [auxG_def, fourierCoeffQ_def, innerOn_def]
  have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  calc (a : ℂ)⁻¹ * (∫ t in (0 : ℝ)..a, (q t : ℂ) * star (fourier N (t : AddCircle a))) -
        (a : ℂ)⁻¹ * ((a : ℂ)⁻¹ * ∫ x in (0 : ℝ)..a,
          (q x : ℂ) * star (fourier N (x : AddCircle a))) * (a : ℂ)
      = 0 := by field_simp [ha_c]; ring

/-- Mean value `G₀(a, q, N) = a⁻¹ ∫₀ᵃ G(a, q, N, x) dx`. -/
noncomputable def auxGZero (a : ℝ) (q : ℝ → ℝ) (N : ℤ) : ℂ :=
  (a : ℂ)⁻¹ * ∫ x in (0 : ℝ)..a, auxG a q N x

theorem auxGZero_def (a : ℝ) (q : ℝ → ℝ) (N : ℤ) :
    auxGZero a q N = (a : ℂ)⁻¹ * ∫ x in (0 : ℝ)..a, auxG a q N x := by
  rw [auxGZero]

/-- Cumulative potential `Q(a, q, x) = a⁻¹ ∫₀ˣ q(t) dt` (`main.tex:357`). -/
noncomputable def auxQ (a : ℝ) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  a⁻¹ * ∫ t in (0 : ℝ)..x, q t

theorem auxQ_def (a : ℝ) (q : ℝ → ℝ) (x : ℝ) : auxQ a q x = a⁻¹ * ∫ t in (0 : ℝ)..x, q t := by
  rw [auxQ]

@[simp]
theorem auxQ_zero (a : ℝ) (q : ℝ → ℝ) : auxQ a q 0 = 0 := by
  simp [auxQ_def]

@[simp]
theorem auxQ_eval_a_of_integral_zero (a : ℝ) {q : ℝ → ℝ}
    (hq0 : ∫ t in (0 : ℝ)..a, q t = 0) : auxQ a q a = 0 := by
  simp [auxQ_def, hq0]

/-- Mean value `Q₀(a, q) = a⁻¹ ∫₀ᵃ Q(a, q, x) dx`. -/
noncomputable def auxQZero (a : ℝ) (q : ℝ → ℝ) : ℝ :=
  a⁻¹ * ∫ x in (0 : ℝ)..a, auxQ a q x

theorem auxQZero_def (a : ℝ) (q : ℝ → ℝ) :
    auxQZero a q = a⁻¹ * ∫ x in (0 : ℝ)..a, auxQ a q x := by
  rw [auxQZero]

/-- Perturbation series `a(λ, N) = ∑_{m₁ ≠ 0, N} c_{m₁} c_{-m₁} / Λ(N - 2 m₁)`
(`a(λ)` for `N = 2m+2`, `a'(λ)` for `N = -(2m+2)`). -/
noncomputable def seriesCoeffA (a : ℝ) (q : ℝ → ℝ) (lam : ℝ) (N : ℤ) : ℂ :=
  ∑' m₁ : ℤ, if m₁ ≠ 0 ∧ m₁ ≠ N then
    fourierCoeffQ a q m₁ * fourierCoeffQ a q (-m₁) / eigDiff a lam (N - 2 * m₁) else 0

/-- Perturbation series `b(λ, N) = ∑_{m₁ ≠ 0, N} c_{m₁} c_{N - m₁} / Λ(N - 2 m₁)`
(`b(λ)` for `N = 2m+2`, `b'(λ)` for `N = -(2m+2)`). -/
noncomputable def seriesCoeffB (a : ℝ) (q : ℝ → ℝ) (lam : ℝ) (N : ℤ) : ℂ :=
  ∑' m₁ : ℤ, if m₁ ≠ 0 ∧ m₁ ≠ N then
    fourierCoeffQ a q m₁ * fourierCoeffQ a q (N - m₁) / eigDiff a lam (N - 2 * m₁) else 0

/-- Second-iterate remainder series `R(a, q, y, lam, N)` (Eq. (2.7) for `N = 2m+2`, and repaired
Eq. (2.9) with `-i` exponent for `N = -(2m+2)`). -/
noncomputable def seriesRemR (a : ℝ) (q : ℝ → ℝ) (y : ℝ → ℂ) (lam : ℝ) (N : ℤ) : ℂ :=
  ∑' p : ℤ × ℤ,
    if p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 ≠ N ∧ p.1 + p.2 ≠ N then
      fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 *
          innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a (N - 2 * (p.1 + p.2))) /
        (eigDiff a lam (N - 2 * p.1) * eigDiff a lam (N - 2 * (p.1 + p.2)))
    else 0

/-- Literal printed Eq. (2.9) series from `main.tex:258` with the erroneous `+i` inner-product
sign `(q y, e^{i (2(m + m₁ + m₂) + 2) π x / a})` (`halfModeOn a (N + 2 * (p.1 + p.2))`). -/
noncomputable def seriesRemRPrimeLiteral (a : ℝ) (q : ℝ → ℝ) (y : ℝ → ℂ) (lam : ℝ) (N : ℤ) : ℂ :=
  ∑' p : ℤ × ℤ,
    if p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 ≠ -N ∧ p.1 + p.2 ≠ -N then
      fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 *
          innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a (N + 2 * (p.1 + p.2))) /
        (eigDiff a lam (N + 2 * p.1) * eigDiff a lam (N + 2 * (p.1 + p.2)))
    else 0

theorem seriesCoeffA_def (a : ℝ) (q : ℝ → ℝ) (lam : ℝ) (N : ℤ) :
    seriesCoeffA a q lam N = ∑' m₁ : ℤ, if m₁ ≠ 0 ∧ m₁ ≠ N then
      fourierCoeffQ a q m₁ * fourierCoeffQ a q (-m₁) / eigDiff a lam (N - 2 * m₁) else 0 := by
  rw [seriesCoeffA]

theorem seriesCoeffB_def (a : ℝ) (q : ℝ → ℝ) (lam : ℝ) (N : ℤ) :
    seriesCoeffB a q lam N = ∑' m₁ : ℤ, if m₁ ≠ 0 ∧ m₁ ≠ N then
      fourierCoeffQ a q m₁ * fourierCoeffQ a q (N - m₁) / eigDiff a lam (N - 2 * m₁) else 0 := by
  rw [seriesCoeffB]

theorem seriesRemR_def (a : ℝ) (q : ℝ → ℝ) (y : ℝ → ℂ) (lam : ℝ) (N : ℤ) :
    seriesRemR a q y lam N = ∑' p : ℤ × ℤ,
      if p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 ≠ N ∧ p.1 + p.2 ≠ N then
        fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 *
            innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a (N - 2 * (p.1 + p.2))) /
          (eigDiff a lam (N - 2 * p.1) * eigDiff a lam (N - 2 * (p.1 + p.2)))
      else 0 := by
  rw [seriesRemR]

theorem seriesRemRPrimeLiteral_def (a : ℝ) (q : ℝ → ℝ) (y : ℝ → ℂ) (lam : ℝ) (N : ℤ) :
    seriesRemRPrimeLiteral a q y lam N = ∑' p : ℤ × ℤ,
      if p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 ≠ -N ∧ p.1 + p.2 ≠ -N then
        fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 *
            innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a (N + 2 * (p.1 + p.2))) /
          (eigDiff a lam (N + 2 * p.1) * eigDiff a lam (N + 2 * (p.1 + p.2)))
      else 0 := by
  rw [seriesRemRPrimeLiteral]

/-- Symmetry `a(λ, -N) = a(λ, N)` (`main.tex:389`). -/
theorem seriesCoeffA_neg (a : ℝ) (q : ℝ → ℝ) (lam : ℝ) (N : ℤ) :
    seriesCoeffA a q lam (-N) = seriesCoeffA a q lam N := by
  simp only [seriesCoeffA_def]
  rw [← Equiv.tsum_eq (Equiv.neg ℤ)]
  refine tsum_congr fun m₁ ↦ ?_
  simp only [Equiv.neg_apply, neg_ne_zero, ne_eq, neg_inj, neg_neg]
  split_ifs with h
  · simp only [mul_comm (fourierCoeffQ a q (-m₁)) (fourierCoeffQ a q m₁)]
    congr 1
    rw [← eigDiff_neg]
    congr 1
    ring
  · rfl

end SeriesDefs

end Papers.arxiv_1407_4994
