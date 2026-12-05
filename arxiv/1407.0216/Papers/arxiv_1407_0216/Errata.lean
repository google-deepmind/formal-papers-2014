module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kirac, "On the Riesz Basisness
   of Systems Composed of Root Functions of Periodic Boundary Value Problems", arXiv:1407.0216,
   https://arxiv.org/abs/1407.0216. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1407_0216.ConvolutionSums
public import Papers.arxiv_1407_0216.FourierIteration

import Mathlib.Analysis.Calculus.SmoothSeries
import Papers.arxiv_1407_0216.FourierAsymptotics
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Compiled Errata Counterexamples (`arXiv:1407.0216v1`)

Compiling counterexamples on genuine $L^1([0, 1]; \mathbb{C})$ potentials and Carathéodory
Sturm–Liouville domains refuting the three printed algebraic/sign errata in Alp Arslan Kıraç,
*On the Riesz Basisness of Systems Composed of Root Functions of Periodic Boundary Value Problems*
(`arXiv:1407.0216v1`, https://arxiv.org/abs/1407.0216; see `## Formalization Notes` in
`Papers/arxiv-1407.0216/README.md`):

1. Eq. (25) (`main.tex:296`): printed coefficient $q_{2m}$ instead of $q_{-2m}$ on the
   right-hand side, refuted on $q(x) = x - 1/2$ (`erratumM414Potential`).
2. `R'_1(m)` (`main.tex:308`) and Eq. (27) (`main.tex:311`): printed $+i 2(m + \cdots)\pi x$
   instead of $-i 2(m + \cdots)\pi x$ inside the inner-product mode, refuted for every $m \ge 1$ on
   an explicit normalized periodic eigenpair of $q(x) = e^{i 2\pi x}$
   (`erratumUpperExpPotential`).
3. Eq. (33) (`main.tex:362, 365`): printed `+` sign instead of `-` in front of
   $\int_0^1 (G(x, m) - G_0(m))^2 e^{i 2(4m)\pi x}\,dx$ and omitted $m_1 = -2m$ boundary term,
   refuted on $q(x) = 2\cos(2\pi x)$ (`erratumTwoCosPotential`) and $q(x) = x - 1/2$.
-/

public section

noncomputable section

namespace Papers.arxiv_1407_0216.SturmLiouville

open Complex Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Real Topology

private lemma hasDerivAt_ofReal_complex (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := by
  simpa using (hasDerivAt_id x).ofReal_comp

/-! ### Erratum 1: Printed $q_{2m}$ instead of $q_{-2m}$ in Eq. (25) (`main.tex:296`) -/

/-- Mean-zero ramp potential $q(x) = x - 1/2 \in L^1([0, 1]; \mathbb{C})$. -/
def erratumM414Potential (x : ℝ) : ℂ := (x : ℂ) - 1 / 2

theorem integrableOn_erratumM414Potential :
    IntegrableOn erratumM414Potential (Set.Icc (0 : ℝ) 1) volume := by
  have hcont : Continuous erratumM414Potential := by unfold erratumM414Potential; fun_prop
  exact hcont.integrableOn_Icc

theorem potentialFourierCoeff_erratumM414Potential_zero :
    potentialFourierCoeff erratumM414Potential 0 = 0 := by
  rw [potentialFourierCoeff_eq_intervalIntegral]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ ((t : ℂ) ^ 2 - (t : ℂ)) / 2)
        (erratumM414Potential x *
          Complex.exp (-Complex.I * 2 * ((0 : ℤ) : ℂ) * Real.pi * x)) x := by
    intro x _
    have hx := hasDerivAt_ofReal_complex x
    have h1 := (hx.mul hx).sub hx
    convert h1.div_const (2 : ℂ) using 1
    · ext t; dsimp; ring
    · unfold erratumM414Potential; norm_num; ring
  have hint : IntervalIntegrable
      (fun x : ℝ ↦ erratumM414Potential x *
        Complex.exp (-Complex.I * 2 * ((0 : ℤ) : ℂ) * Real.pi * x)) volume 0 1 := by
    have hc : Continuous (fun x : ℝ ↦ erratumM414Potential x *
        Complex.exp (-Complex.I * 2 * ((0 : ℤ) : ℂ) * Real.pi * x)) := by
      unfold erratumM414Potential; fun_prop
    exact hc.intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

theorem potentialFourierCoeff_erratumM414Potential_ne_zero {k : ℤ} (hk : k ≠ 0) :
    potentialFourierCoeff erratumM414Potential k =
      Complex.I / (2 * Real.pi * (k : ℂ)) := by
  rw [potentialFourierCoeff_eq_intervalIntegral]
  set ω : ℂ := -Complex.I * 2 * (k : ℂ) * Real.pi
  have hω_ne : ω ≠ 0 := by
    dsimp only [ω]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) two_ne_zero)
      (Int.cast_ne_zero.mpr hk)) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  let u : ℝ → ℂ := erratumM414Potential
  let u' : ℝ → ℂ := fun _ ↦ 1
  let v : ℝ → ℂ := fun x ↦ Complex.exp (ω * (x : ℂ)) / ω
  let v' : ℝ → ℂ := fun x ↦ Complex.exp (ω * (x : ℂ))
  have hu : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt u (u' x) x := fun x _ ↦
    ((hasDerivAt_ofReal_complex x).sub_const ((1 : ℂ) / 2)).congr_deriv (by ring)
  have hv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt v (v' x) x := fun x _ ↦ by
    have h1 := ((hasDerivAt_ofReal_complex x).const_mul ω).cexp.div_const ω
    convert h1 using 1
    dsimp [v']; field_simp [hω_ne]
  have hu_int : IntervalIntegrable u' volume 0 1 := intervalIntegrable_const
  have hv_int : IntervalIntegrable v' volume 0 1 :=
    (Continuous.intervalIntegrable (by dsimp [v']; fun_prop) 0 1)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu_int hv_int
  have hcongr : (∫ x in (0 : ℝ)..1,
      erratumM414Potential x * Complex.exp (-Complex.I * 2 * (k : ℂ) * Real.pi * x)) =
      ∫ x in (0 : ℝ)..1, u x * v' x :=
    intervalIntegral.integral_congr fun x _ ↦ by dsimp [u, v', ω]
  have hv_int0 : (∫ x in (0 : ℝ)..1, u' x * v x) = 0 := by
    have h1 : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ v t / ω) (u' x * v x) x :=
      fun x hx ↦ by simpa [u', v, v', div_div] using (hv x hx).div_const ω
    have hv_cont : Continuous v := by dsimp [v]; fun_prop
    have hprod_int : IntervalIntegrable (fun x ↦ u' x * v x) volume 0 1 :=
      hu_int.mul_continuousOn hv_cont.continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1 hprod_int]
    have hexp1 : ω * 1 = ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp only [ω]; push_cast; ring
    dsimp [v]
    rw [hexp1, Complex.exp_int_mul_two_pi_mul_I, mul_zero, Complex.exp_zero, sub_self]
  rw [hcongr, hibp, hv_int0, sub_zero]
  have hexp1 : ω * 1 = ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    dsimp only [ω]; push_cast; ring
  dsimp [u, v, erratumM414Potential]
  rw [hexp1, Complex.exp_int_mul_two_pi_mul_I, mul_zero, Complex.exp_zero]
  have hsub : ((1 : ℂ) - 1 / 2) * (1 / ω) - ((0 : ℂ) - 1 / 2) * (1 / ω) = 1 / ω := by ring
  rw [hsub]
  dsimp only [ω]
  field_simp [hω_ne, Real.pi_pos.ne', Int.cast_ne_zero.mpr hk]
  rw [Complex.I_sq]

/-- **Counterexample to printed Eq. (25) (`arXiv:1407.0216v1`, `main.tex:296`)**:
for $q(x) = x - 1/2$, $q_{2m} = i/(4\pi m) \ne -i/(4\pi m) = q_{-2m}$ for all $m \ge 1$, and for all
sufficiently large $m$ the printed Eq. (25) relation with $q_{2m}$ on the right-hand side is
false on every normalized periodic eigenpair $(z, \Psi)$ of `hillOperator q ((-1) ^ 0)` near
$(2m\pi)^2$. -/
theorem erratum_m414_counterexample :
    (∀ m : ℕ, 1 ≤ m →
      potentialFourierCoeff erratumM414Potential (2 * (m : ℤ)) ≠
        potentialFourierCoeff erratumM414Potential (-(2 * (m : ℤ)))) ∧
    ∀ᶠ m : ℕ in Filter.atTop, ∀ (z : ℂ)
      (Ψ : (hillOperator erratumM414Potential ((-1 : ℂ) ^ (0 : ℕ))).domain),
      ‖z - unperturbedEigenvalue 0 (m : ℤ)‖ ≤ 1 →
      hillOperator erratumM414Potential ((-1 : ℂ) ^ (0 : ℕ)) Ψ = z • (Ψ : HillSpace) →
      ‖(Ψ : HillSpace)‖ = 1 →
      (eigenvalueShift 0 z (m : ℤ) -
          a1PrimeSum 0 erratumM414Potential z m -
          a2PrimeSum 0 erratumM414Potential z m) *
          ⟪hillMode 0 (-(m : ℤ)), (Ψ : HillSpace)⟫_ℂ ≠
        (potentialFourierCoeff erratumM414Potential (2 * (m : ℤ)) +
            b1PrimeSum 0 erratumM414Potential z m +
            b2PrimeSum 0 erratumM414Potential z m) *
            ⟪hillMode 0 (m : ℤ), (Ψ : HillSpace)⟫_ℂ +
          r2PrimeRem 0 z Ψ m := by
  have hq := integrableOn_erratumM414Potential
  have hq₀ := potentialFourierCoeff_erratumM414Potential_zero
  have hcoeff_ne : ∀ m : ℕ, 1 ≤ m →
      potentialFourierCoeff erratumM414Potential (2 * (m : ℤ)) ≠
        potentialFourierCoeff erratumM414Potential (-(2 * (m : ℤ))) := by
    intro m hm h
    have hm_ne : (2 * (m : ℤ)) ≠ 0 := by omega
    have hmn_ne : (-(2 * (m : ℤ))) ≠ 0 := by omega
    rw [potentialFourierCoeff_erratumM414Potential_ne_zero hm_ne,
      potentialFourierCoeff_erratumM414Potential_ne_zero hmn_ne] at h
    have hm_c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hmul := congrArg (· * (4 * (Real.pi : ℂ) * (m : ℂ))) h
    have hlhs : Complex.I / (2 * Real.pi * ((2 * (m : ℤ) : ℤ) : ℂ)) *
        (4 * Real.pi * (m : ℂ)) = Complex.I := by
      push_cast; field_simp [hpi, hm_c]; ring
    have hrhs : Complex.I / (2 * Real.pi * ((-(2 * (m : ℤ)) : ℤ) : ℂ)) *
        (4 * Real.pi * (m : ℂ)) = -Complex.I := by
      push_cast; field_simp [hpi, hm_c]; ring
    rw [hlhs, hrhs] at hmul
    have hI : (2 : ℂ) * Complex.I = 0 := by linear_combination hmul
    exact mul_ne_zero two_ne_zero Complex.I_ne_zero hI
  refine ⟨hcoeff_ne, ?_⟩
  obtain ⟨N_dec, C_dec, hC_dec, _, hdec⟩ := exists_eigenfunction_mode_decomposition 0 hq 1
  obtain ⟨N_q, C_q, hC_q, _, hquad⟩ := exists_norm_fourier_quadratic_rel_le 0 hq 1
  obtain ⟨N_sep, _, hsep_all⟩ := exists_eigenvalueShift_separation 0 1
  obtain ⟨N_rho, hN_rho⟩ := Metric.tendsto_atTop.mp (tendsto_periodicRho_zero hq)
    (1 / (16 * Real.pi * C_q)) (by positivity)
  let N_all : ℕ :=
    max (max N_dec N_q) (max N_sep (max N_rho (Nat.ceil (4 * C_dec) + 4)))
  rw [Filter.eventually_atTop]
  refine ⟨N_all, fun m hm z Ψ hz hΨ hnorm hprinted ↦ ?_⟩
  dsimp only [N_all] at hm
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hsep : ∀ k : ℤ, k ≠ 0 → k ≠ -(2 * (m : ℤ) + (0 : ℕ)) →
      2 * Real.pi ^ 2 * ((|k| : ℝ) * |(2 * (m : ℤ) + (0 : ℕ)) + k|) ≤
        ‖eigenvalueShift 0 z ((m : ℤ) + k)‖ ∧
      eigenvalueShift 0 z ((m : ℤ) + k) ≠ 0 := by
    intro k hk0 hkL
    obtain ⟨_, hsep_neg⟩ := hsep_all m (by omega) z hz
    obtain ⟨hneg, hneg_ne⟩ := hsep_neg k hk0 (by simpa using hkL)
    exact ⟨hneg, hneg_ne⟩
  have hvalid := fourier_iteration_second_neg hq hq₀ hΨ hm1 hsep
  simp only [Nat.cast_zero, add_zero, sub_zero] at hvalid
  have hdiff : (potentialFourierCoeff erratumM414Potential (2 * (m : ℤ)) -
      potentialFourierCoeff erratumM414Potential (-(2 * (m : ℤ)))) *
      ⟪hillMode 0 (m : ℤ), (Ψ : HillSpace)⟫_ℂ = 0 := by
    linear_combination hvalid - hprinted
  have hu_zero : ⟪hillMode 0 (m : ℤ), (Ψ : HillSpace)⟫_ℂ = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (hcoeff_ne m hm1))
  obtain ⟨_, _, _, hsq_diff⟩ := hdec m (by omega) z hz Ψ hΨ hnorm
  rw [hu_zero] at hsq_diff
  simp only [Nat.cast_zero, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add] at hsq_diff
  have hv_sq : 1 / 2 ≤ ‖⟪hillMode 0 (-(m : ℤ)), (Ψ : HillSpace)⟫_ℂ‖ ^ 2 := by
    have h1 := (abs_le.mp hsq_diff).1
    have h2 : C_dec / (m : ℝ) ^ 2 ≤ 1 / 4 := by
      have hm_ge : 4 * C_dec ≤ (m : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
      have hm2 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hquad_m := hquad m (by omega) z hz Ψ hΨ hnorm
  rw [hu_zero] at hquad_m
  simp only [Nat.cast_zero, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, norm_mul, norm_pow] at hquad_m
  have hq2m_norm : ‖potentialFourierCoeff erratumM414Potential (2 * (m : ℤ))‖ =
      1 / (4 * Real.pi * (m : ℝ)) := by
    rw [potentialFourierCoeff_erratumM414Potential_ne_zero (by omega), norm_div, Complex.norm_I,
      norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast,
      abs_of_pos (show (0 : ℝ) < ((2 * (m : ℤ) : ℤ) : ℝ) by
        exact_mod_cast (show (0 : ℤ) < 2 * (m : ℤ) by omega))]
    push_cast; ring
  have hrho_lt : oscillatoryModulus erratumM414Potential (2 * m) <
      1 / (16 * Real.pi * C_q) := by
    have h := hN_rho m (by omega)
    rw [periodicRho_def, Real.dist_eq, sub_zero,
      abs_of_nonneg (oscillatoryModulus_nonneg _ _)] at h
    exact h
  have hlow : 1 / (8 * Real.pi * (m : ℝ)) ≤
      ‖potentialFourierCoeff erratumM414Potential (2 * (m : ℤ))‖ *
        ‖⟪hillMode 0 (-(m : ℤ)), (Ψ : HillSpace)⟫_ℂ‖ ^ 2 := by
    rw [hq2m_norm]
    have h1 := mul_le_mul_of_nonneg_left hv_sq (show 0 ≤ 1 / (4 * Real.pi * (m : ℝ)) by positivity)
    exact (by ring : 1 / (8 * Real.pi * (m : ℝ)) = 1 / (4 * Real.pi * (m : ℝ)) * (1 / 2)).trans_le
      h1
  have hhigh : C_q * oscillatoryModulus erratumM414Potential (2 * m) / (m : ℝ) <
      1 / (16 * Real.pi * (m : ℝ)) := by
    have h1 : C_q * oscillatoryModulus erratumM414Potential (2 * m) <
        C_q * (1 / (16 * Real.pi * C_q)) := mul_lt_mul_of_pos_left hrho_lt hC_q
    have h2 : C_q * (1 / (16 * Real.pi * C_q)) = 1 / (16 * Real.pi) := by
      field_simp [hC_q.ne', Real.pi_pos.ne']
    rw [h2] at h1
    rw [div_lt_div_iff₀ hm_pos (by positivity)]
    have h3 : (1 / (16 * Real.pi)) * (16 * Real.pi * (m : ℝ)) = 1 * (m : ℝ) := by
      field_simp [Real.pi_pos.ne']
    have h4 := mul_lt_mul_of_pos_right h1 (show 0 < 16 * Real.pi * (m : ℝ) by positivity)
    linarith
  have hlt_both : 1 / (8 * Real.pi * (m : ℝ)) < 1 / (16 * Real.pi * (m : ℝ)) :=
    (hlow.trans hquad_m).trans_lt hhigh
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hlt_both
  nlinarith [Real.pi_pos]

/-! ### Erratum 2: Printed `+i 2(m + \cdots)\pi x` instead of `-i 2(m + \cdots)\pi x` in
$R'_1(m)$ (`main.tex:308`) and Eq. (27) (`main.tex:311`) -/

/-- Upper-triangular Volterra potential $q(x) = e^{i 2\pi x} \in L^1([0, 1]; \mathbb{C})$. -/
def erratumUpperExpPotential (x : ℝ) : ℂ := Complex.exp (Complex.I * 2 * Real.pi * x)

/-- Printed first-order remainder $R'_1(m)$ (`main.tex:308`, $\nu = 0$) using $+i 2(m+m_1+m_2)\pi x$
(mode `+(m : ℤ) + p.1 + p.2`) instead of $-i 2(m+m_1+m_2)\pi x$. -/
def printedR1PrimeRem {q : ℝ → ℂ} {ε : ℂ} (z : ℂ)
    (Ψ : (hillOperator q ε).domain) (m : ℕ) : ℂ :=
  ∑' p : ℤ × ℤ,
    if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = -(2 * (m : ℤ)) ∨
        p.1 + p.2 = 0 ∨ p.1 + p.2 = -(2 * (m : ℤ)) then 0 else
      potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
          potentialModeInner 0 Ψ ((m : ℤ) + p.1 + p.2) /
        (eigenvalueShift 0 z ((m : ℤ) + p.1) * eigenvalueShift 0 z ((m : ℤ) + p.1 + p.2))

/-- Printed second-order remainder $R'_2(m)$ (Eq. (27), `main.tex:311`, $\nu = 0$) using
$+i 2(m+m_1+m_2+m_3)\pi x$ (mode `+(m : ℤ) + t.1 + t.2.1 + t.2.2`). -/
def printedR2PrimeRem {q : ℝ → ℂ} {ε : ℂ} (z : ℂ)
    (Ψ : (hillOperator q ε).domain) (m : ℕ) : ℂ :=
  ∑' t : ℤ × ℤ × ℤ,
    if t.1 = 0 ∨ t.2.1 = 0 ∨ t.2.2 = 0 ∨
        t.1 = -(2 * (m : ℤ)) ∨
        t.1 + t.2.1 = 0 ∨ t.1 + t.2.1 = -(2 * (m : ℤ)) ∨
        t.1 + t.2.1 + t.2.2 = 0 ∨ t.1 + t.2.1 + t.2.2 = -(2 * (m : ℤ)) then 0 else
      potentialFourierCoeff q t.1 * potentialFourierCoeff q t.2.1 * potentialFourierCoeff q t.2.2 *
          potentialModeInner 0 Ψ ((m : ℤ) + t.1 + t.2.1 + t.2.2) /
        (eigenvalueShift 0 z ((m : ℤ) + t.1) * eigenvalueShift 0 z ((m : ℤ) + t.1 + t.2.1) *
          eigenvalueShift 0 z ((m : ℤ) + t.1 + t.2.1 + t.2.2))

theorem integrableOn_erratumUpperExpPotential :
    IntegrableOn erratumUpperExpPotential (Set.Icc (0 : ℝ) 1) volume := by
  have hcont : Continuous erratumUpperExpPotential := by unfold erratumUpperExpPotential; fun_prop
  exact hcont.integrableOn_Icc

theorem potentialFourierCoeff_erratumUpperExpPotential (k : ℤ) :
    potentialFourierCoeff erratumUpperExpPotential k = if k = 1 then 1 else 0 := by
  rw [potentialFourierCoeff_def]
  have h := TauCeti.fourierCoeffOn_const_add_mul_fourier (a := (0 : ℝ)) (b := 1) zero_lt_one 0 1 1 k
  have hcongr : (fun x : ℝ ↦
      (0 : ℂ) + (1 : ℂ) * fourier (T := (1 : ℝ) - 0) 1 (x : AddCircle ((1 : ℝ) - 0))) =
      erratumUpperExpPotential := by
    ext x
    simp only [zero_add, one_mul, fourier_coe_apply, sub_zero, ofReal_one, div_one,
      erratumUpperExpPotential]
    congr 1; push_cast; ring
  rw [hcongr] at h
  simpa [Pi.single_apply, eq_comm] using h

/-- Taylor/Volterra recursion coefficients for the exact periodic eigenfunction of
$q(x) = e^{2\pi i x}$ at eigenvalue $(2m\pi)^2$. -/
noncomputable def volterraCoeff (m : ℕ) : ℕ → ℂ
  | 0 => 1
  | n + 1 =>
      volterraCoeff m n /
        (unperturbedEigenvalue 0 (m : ℤ) - unperturbedEigenvalue 0 ((m + n + 1 : ℕ) : ℤ))

/-- Complex frequency $2\pi i (m + n)$ of the $n$-th Volterra mode. -/
noncomputable def volterraOmega (m n : ℕ) : ℂ :=
  Complex.I * 2 * ((m + n : ℕ) : ℂ) * Real.pi

/-- Exact periodic eigenfunction $\sum_{n=0}^{\infty} c_{m,n} e^{2\pi i (m+n) x}$ of
$-y'' + e^{2\pi i x} y = (2m\pi)^2 y$. -/
noncomputable def volterraY (m : ℕ) (x : ℝ) : ℂ :=
  ∑' n : ℕ, volterraCoeff m n * Complex.exp (volterraOmega m n * (x : ℂ))

/-- First $x$-derivative series of `volterraY`. -/
noncomputable def volterraY1 (m : ℕ) (x : ℝ) : ℂ :=
  ∑' n : ℕ, volterraCoeff m n * volterraOmega m n * Complex.exp (volterraOmega m n * (x : ℂ))

/-- Second $x$-derivative series of `volterraY`. -/
noncomputable def volterraY2 (m : ℕ) (x : ℝ) : ℂ :=
  ∑' n : ℕ, volterraCoeff m n * (volterraOmega m n) ^ 2 *
    Complex.exp (volterraOmega m n * (x : ℂ))

/-- Integrand term $c_{m,n} e^{2\pi i (m + n - k) x}$ for the $k$-th Fourier coefficient of
`volterraY`. -/
noncomputable def volterraTerm (m n : ℕ) (k : ℤ) (x : ℝ) : ℂ :=
  volterraCoeff m n *
    Complex.exp (Complex.I * 2 * (((m + n : ℕ) : ℤ) - k : ℂ) * Real.pi * x)

private lemma unperturbedEigenvalue_sub_shift_eq (m n : ℕ) :
    unperturbedEigenvalue 0 (m : ℤ) - unperturbedEigenvalue 0 ((m + n + 1 : ℕ) : ℤ) =
      -4 * (Real.pi : ℂ) ^ 2 * ((n + 1 : ℕ) : ℂ) * ((2 * m + n + 1 : ℕ) : ℂ) := by
  simp only [unperturbedEigenvalue_def, Nat.cast_zero, add_zero, Int.cast_natCast, Int.cast_mul,
    Int.cast_add, Int.cast_ofNat, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

private lemma unperturbedEigenvalue_sub_shift_ne_zero (m n : ℕ) :
    unperturbedEigenvalue 0 (m : ℤ) - unperturbedEigenvalue 0 ((m + n + 1 : ℕ) : ℤ) ≠ 0 := by
  rw [unperturbedEigenvalue_sub_shift_eq]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn2 : ((2 * m + n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hpi)) hn1) hn2

private lemma norm_unperturbedEigenvalue_sub_shift_ge {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (10 : ℝ) ≤
      ‖unperturbedEigenvalue 0 (m : ℤ) - unperturbedEigenvalue 0 ((m + n + 1 : ℕ) : ℤ)‖ := by
  rw [unperturbedEigenvalue_sub_shift_eq]
  simp only [norm_mul, norm_neg, norm_ofNat, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_natCast]
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hpi2 : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
  have hn2 : (3 : ℝ) ≤ ((2 * m + n + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 3 ≤ 2 * m + n + 1 by omega)
  have hab : (3 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ((2 * m + n + 1 : ℕ) : ℝ) := by nlinarith
  have h4pi : (16 : ℝ) ≤ 4 * Real.pi ^ 2 := by linarith
  have hprod : (48 : ℝ) ≤ (4 * Real.pi ^ 2) *
      (((n + 1 : ℕ) : ℝ) * ((2 * m + n + 1 : ℕ) : ℝ)) := by nlinarith
  linarith

private lemma volterraCoeff_ne_zero (m n : ℕ) : volterraCoeff m n ≠ 0 := by
  induction n with
  | zero => simp [volterraCoeff]
  | succ n ih =>
    simp only [volterraCoeff]
    exact div_ne_zero ih (unperturbedEigenvalue_sub_shift_ne_zero m n)

private lemma norm_volterraCoeff_le {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ‖volterraCoeff m n‖ ≤ (1 / 10 : ℝ) ^ n := by
  induction n with
  | zero => simp [volterraCoeff]
  | succ n ih =>
    simp only [volterraCoeff, norm_div]
    have hden := norm_unperturbedEigenvalue_sub_shift_ge hm n
    calc
      ‖volterraCoeff m n‖ /
          ‖unperturbedEigenvalue 0 (m : ℤ) - unperturbedEigenvalue 0 ((m + n + 1 : ℕ) : ℤ)‖
          ≤ (1 / 10 : ℝ) ^ n / 10 :=
            div_le_div₀ (by positivity) ih (by norm_num) hden
      _ = (1 / 10 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring

private lemma summable_nat_pow_mul_volterraCoeff {m : ℕ} (hm : 1 ≤ m) (p : ℕ) :
    Summable (fun n : ℕ ↦ ((n : ℝ) ^ p) * ‖volterraCoeff m n‖) := by
  have hgeo : Summable (fun n : ℕ ↦ ((n : ℝ) ^ p) * (1 / 10 : ℝ) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one p (by norm_num)
  exact Summable.of_nonneg_of_le (fun n ↦ by positivity)
    (fun n ↦ mul_le_mul_of_nonneg_left (norm_volterraCoeff_le hm n) (by positivity)) hgeo

private lemma summable_volterra_deriv_bound {m : ℕ} (hm : 1 ≤ m) (d : ℕ) :
    Summable (fun n : ℕ ↦
      (2 * ((m + n : ℕ) : ℝ) * Real.pi) ^ d * ‖volterraCoeff m n‖) := by
  have hdom : ∀ n : ℕ,
      (2 * ((m + n : ℕ) : ℝ) * Real.pi) ^ d * ‖volterraCoeff m n‖ ≤
        (2 * ((m + 1 : ℕ) : ℝ) * Real.pi) ^ d * ((n + 1 : ℝ) ^ d * ‖volterraCoeff m n‖) := by
    intro n
    have hcast : ((m + n : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (n + 1 : ℝ) := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
    have hbase : 2 * ((m + n : ℕ) : ℝ) * Real.pi ≤
        (2 * ((m + 1 : ℕ) : ℝ) * Real.pi) * (n + 1 : ℝ) := by
      calc
        2 * ((m + n : ℕ) : ℝ) * Real.pi
            ≤ 2 * (((m + 1 : ℕ) : ℝ) * (n + 1 : ℝ)) * Real.pi := by gcongr
        _ = (2 * ((m + 1 : ℕ) : ℝ) * Real.pi) * (n + 1 : ℝ) := by ring
    have hle : (2 * ((m + n : ℕ) : ℝ) * Real.pi) ^ d ≤
        ((2 * ((m + 1 : ℕ) : ℝ) * Real.pi) * (n + 1 : ℝ)) ^ d := by gcongr
    calc
      (2 * ((m + n : ℕ) : ℝ) * Real.pi) ^ d * ‖volterraCoeff m n‖
          ≤ ((2 * ((m + 1 : ℕ) : ℝ) * Real.pi) * (n + 1 : ℝ)) ^ d * ‖volterraCoeff m n‖ :=
            mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      _ = (2 * ((m + 1 : ℕ) : ℝ) * Real.pi) ^ d * ((n + 1 : ℝ) ^ d * ‖volterraCoeff m n‖) := by
            rw [mul_pow]; ring
  have hshift : Summable (fun n : ℕ ↦ (n + 1 : ℝ) ^ d * ‖volterraCoeff m n‖) := by
    rw [← summable_nat_add_iff 1]
    have h1 : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ d * ‖volterraCoeff m (n + 1)‖) :=
      (summable_nat_pow_mul_volterraCoeff hm d).comp_injective (add_left_injective 1)
    refine Summable.of_norm_bounded (h1.mul_left ((2 : ℝ) ^ d)) fun n ↦ ?_
    rw [Real.norm_of_nonneg (by positivity)]
    have hle1 : (((n + 1 : ℕ) : ℝ) + 1) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    calc
      (((n + 1 : ℕ) : ℝ) + 1) ^ d * ‖volterraCoeff m (n + 1)‖
          ≤ (2 * ((n + 1 : ℕ) : ℝ)) ^ d * ‖volterraCoeff m (n + 1)‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle1 d) (norm_nonneg _)
      _ = (2 : ℝ) ^ d * (((n + 1 : ℕ) : ℝ) ^ d * ‖volterraCoeff m (n + 1)‖) := by
            rw [mul_pow]; ring
  exact Summable.of_norm_bounded (hshift.mul_left _) fun n ↦ by
    rw [Real.norm_of_nonneg (by positivity)]
    exact hdom n

lemma norm_exp_volterraOmega_mul (m n : ℕ) (x : ℝ) :
    ‖Complex.exp (volterraOmega m n * (x : ℂ))‖ = 1 := by
  have h : volterraOmega m n * (x : ℂ) =
      ((2 * ((m + n : ℕ) : ℝ) * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    unfold volterraOmega; push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

lemma inner_hillMode_volterraY {m : ℕ} (hm : 1 ≤ m) (yLp : HillSpace)
    (hyLp : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), yLp x = volterraY m x) (k : ℤ) :
    ⟪hillMode 0 k, yLp⟫_ℂ = ∑' n : ℕ, if k = ((m + n : ℕ) : ℤ) then volterraCoeff m n else 0 := by
  have hsum0 : Summable (fun n : ℕ ↦ ‖volterraCoeff m n‖) := by
    simpa using summable_volterra_deriv_bound hm 0
  rw [inner_hillMode_left]
  simp only [Nat.cast_zero, add_zero, Int.cast_mul, Int.cast_ofNat]
  have hcongr : (∫ x in Set.Icc (0 : ℝ) 1,
      yLp x * Complex.exp (-Complex.I * (2 * (k : ℂ)) * Real.pi * x)) =
      ∫ x in Set.Icc (0 : ℝ) 1, ∑' n : ℕ, volterraTerm m n k x := by
    refine integral_congr_ae ?_
    filter_upwards [hyLp] with x hyx
    rw [hyx]
    unfold volterraY volterraTerm
    have hsum_x : Summable (fun n : ℕ ↦
        volterraCoeff m n * Complex.exp (volterraOmega m n * (x : ℂ))) :=
      Summable.of_norm_bounded hsum0 fun n ↦ by
        rw [norm_mul, norm_exp_volterraOmega_mul, mul_one]
    rw [← hsum_x.tsum_mul_right]
    refine tsum_congr fun n ↦ ?_
    unfold volterraOmega
    rw [mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hterm_norm : ∀ (n : ℕ) (x : ℝ), ‖volterraTerm m n k x‖ = ‖volterraCoeff m n‖ :=
    fun n x ↦ by
      unfold volterraTerm
      have h : Complex.I * 2 * (((m + n : ℕ) : ℤ) - k : ℂ) * Real.pi * (x : ℂ) =
          ((2 * ((((m + n : ℕ) : ℤ) - k : ℤ) : ℝ) * Real.pi * x : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [norm_mul, h, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hterm_int : ∀ n : ℕ,
      Integrable (volterraTerm m n k) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    intro n
    have hc : Continuous (volterraTerm m n k) := by unfold volterraTerm; fun_prop
    exact hc.integrableOn_Icc
  have hterm_sum : Summable (fun n : ℕ ↦
      ∫ x in Set.Icc (0 : ℝ) 1, ‖volterraTerm m n k x‖) := by
    have hvol : volume.real (Set.Icc (0 : ℝ) 1) = 1 := by
      simp [Measure.real, Real.volume_Icc]
    refine Summable.of_norm_bounded hsum0 fun n ↦ ?_
    simp_rw [hterm_norm]
    rw [setIntegral_const, hvol, one_smul, Real.norm_of_nonneg (norm_nonneg _)]
  have htsum_int : (∫ x in Set.Icc (0 : ℝ) 1, ∑' n : ℕ, volterraTerm m n k x) =
      ∑' n : ℕ, ∫ x in Set.Icc (0 : ℝ) 1, volterraTerm m n k x :=
    (hasSum_integral_of_summable_integral_norm hterm_int hterm_sum).tsum_eq.symm
  rw [hcongr, htsum_int]
  refine tsum_congr fun n ↦ ?_
  have hterm := TauCeti.fourierCoeffOn_const_add_mul_fourier (a := (0 : ℝ)) (b := 1) zero_lt_one
    0 1 ((m + n : ℕ) : ℤ) k
  have hsub : (∫ x in Set.Icc (0 : ℝ) 1, volterraTerm m n k x) =
      volterraCoeff m n *
        fourierCoeffOn (a := (0 : ℝ)) (b := 1) zero_lt_one
          (fun x : ℝ ↦ (0 : ℂ) + (1 : ℂ) *
            fourier (T := (1 : ℝ) - 0) ((m + n : ℕ) : ℤ)
              (x : AddCircle ((1 : ℝ) - 0))) k := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      fourierCoeffOn_eq_integral]
    simp only [sub_zero, div_one, one_smul]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    unfold volterraTerm
    simp only [zero_add, one_mul, fourier_coe_apply, sub_zero, ofReal_one, div_one, smul_eq_mul]
    rw [← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hsub, hterm]
  simp [Pi.single_apply]

/-- **Counterexample to printed $R'_1(m)$ (`main.tex:308`) and Eq. (27) (`main.tex:311`) of
`arXiv:1407.0216v1`**: for $q(x) = e^{i 2\pi x}$ and every $m \ge 1$, there exists a genuine
normalized periodic eigenpair $(z, \Psi)$ of `hillOperator q ((-1) ^ 0)` with $z = (2m\pi)^2$ for
which $v = 0$, $q_{-2m} = a'_1 = a'_2 = b'_1 = b'_2 = 0$, and the true remainders `r1PrimeRem` and
`r2PrimeRem` vanish, whereas the printed remainders `printedR1PrimeRem` and `printedR2PrimeRem`
(with $+i 2(m + \cdots)\pi x$) are nonzero, falsifying printed Eqs. (24) and (25). -/
theorem erratum_r1Prime_r2Prime_counterexample (m : ℕ) (hm : 1 ≤ m) :
    ∃ (z : ℂ) (Ψ : (hillOperator erratumUpperExpPotential ((-1 : ℂ) ^ (0 : ℕ))).domain),
      z = unperturbedEigenvalue 0 (m : ℤ) ∧
      hillOperator erratumUpperExpPotential ((-1 : ℂ) ^ (0 : ℕ)) Ψ = z • (Ψ : HillSpace) ∧
      ‖(Ψ : HillSpace)‖ = 1 ∧
      ⟪hillMode 0 (-(m : ℤ)), (Ψ : HillSpace)⟫_ℂ = 0 ∧
      r1PrimeRem 0 z Ψ m = 0 ∧
      r2PrimeRem 0 z Ψ m = 0 ∧
      printedR1PrimeRem z Ψ m ≠ 0 ∧
      printedR2PrimeRem z Ψ m ≠ 0 := by
  let z : ℂ := unperturbedEigenvalue 0 (m : ℤ)
  have hnorm_ω : ∀ n : ℕ, ‖volterraOmega m n‖ = 2 * ((m + n : ℕ) : ℝ) * Real.pi := fun n ↦ by
    unfold volterraOmega
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_ofNat, Complex.norm_natCast,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hsum0 : Summable (fun n : ℕ ↦ ‖volterraCoeff m n‖) := by
    simpa using summable_volterra_deriv_bound hm 0
  have hsum1 : Summable (fun n : ℕ ↦ ‖volterraCoeff m n * volterraOmega m n‖) := by
    simpa [norm_mul, hnorm_ω, mul_comm] using summable_volterra_deriv_bound hm 1
  have hsum2 : Summable (fun n : ℕ ↦ ‖volterraCoeff m n * (volterraOmega m n) ^ 2‖) := by
    simpa [norm_mul, norm_pow, hnorm_ω, mul_comm] using summable_volterra_deriv_bound hm 2
  have hsum0_at0 :
      Summable (fun n : ℕ ↦ volterraCoeff m n * Complex.exp (volterraOmega m n * ((0 : ℝ) : ℂ))) :=
    Summable.of_norm_bounded hsum0 fun n ↦ by
      rw [norm_mul, norm_exp_volterraOmega_mul, mul_one]
  have hsum1_at0 : Summable (fun n : ℕ ↦
      volterraCoeff m n * volterraOmega m n * Complex.exp (volterraOmega m n * ((0 : ℝ) : ℂ))) :=
    Summable.of_norm_bounded hsum1 fun n ↦ by
      rw [norm_mul, norm_exp_volterraOmega_mul, mul_one]
  have hy_deriv : ∀ x : ℝ, HasDerivAt (volterraY m) (volterraY1 m x) x := by
    intro x
    unfold volterraY volterraY1
    exact hasDerivAt_tsum (𝕜 := ℝ)
      (g' := fun n (x' : ℝ) ↦ volterraCoeff m n * volterraOmega m n *
        Complex.exp (volterraOmega m n * (x' : ℂ)))
      hsum1
      (fun n (x' : ℝ) ↦
        (((hasDerivAt_ofReal_complex x').const_mul (volterraOmega m n)).cexp.const_mul
          (volterraCoeff m n)).congr_deriv (by ring))
      (fun n (x' : ℝ) ↦ by rw [norm_mul, norm_exp_volterraOmega_mul, mul_one])
      hsum0_at0 x
  have hy₁_deriv : ∀ x : ℝ, HasDerivAt (volterraY1 m) (volterraY2 m x) x := by
    intro x
    unfold volterraY1 volterraY2
    exact hasDerivAt_tsum (𝕜 := ℝ)
      (g' := fun n (x' : ℝ) ↦ volterraCoeff m n * (volterraOmega m n) ^ 2 *
        Complex.exp (volterraOmega m n * (x' : ℂ)))
      hsum2
      (fun n (x' : ℝ) ↦
        (((hasDerivAt_ofReal_complex x').const_mul (volterraOmega m n)).cexp.const_mul
          (volterraCoeff m n * volterraOmega m n)).congr_deriv (by ring))
      (fun n (x' : ℝ) ↦ by rw [norm_mul, norm_exp_volterraOmega_mul, mul_one])
      hsum1_at0 x
  have hy_cont : Continuous (volterraY m) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hy_deriv x).continuousAt
  have hy₁_cont : Continuous (volterraY1 m) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hy₁_deriv x).continuousAt
  have hy₂_cont : Continuous (volterraY2 m) := by
    refine continuous_tsum
      (fun n ↦ (Complex.continuous_ofReal.const_mul (volterraOmega m n)).cexp.const_mul
        (volterraCoeff m n * (volterraOmega m n) ^ 2)) hsum2
      (fun n x ↦ by rw [norm_mul, norm_exp_volterraOmega_mul]; exact (mul_one _).le)
  have hy_ac : AbsolutelyContinuousOnInterval (volterraY m) 0 1 := by
    obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hy₁_cont.continuousOn
    refine ((convex_uIcc (0 : ℝ) 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := volterraY1 m) (C := ⟨max C 0, le_max_right _ _⟩)
      (fun x _ ↦ (hy_deriv x).hasDerivWithinAt)
      (fun x hx ↦ ?_)).absolutelyContinuousOnInterval
    exact Subtype.mk_le_mk.mpr ((hC x hx).trans (le_max_left _ _))
  have hy₁_ac : AbsolutelyContinuousOnInterval (volterraY1 m) 0 1 := by
    obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hy₂_cont.continuousOn
    refine ((convex_uIcc (0 : ℝ) 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := volterraY2 m) (C := ⟨max C 0, le_max_right _ _⟩)
      (fun x _ ↦ (hy₁_deriv x).hasDerivWithinAt)
      (fun x hx ↦ ?_)).absolutelyContinuousOnInterval
    exact Subtype.mk_le_mk.mpr ((hC x hx).trans (le_max_left _ _))
  have hy_per : volterraY m 1 = volterraY m 0 := by
    unfold volterraY
    refine tsum_congr fun n ↦ ?_
    have hexp1 : volterraOmega m n * ((1 : ℝ) : ℂ) =
        (((m + n : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      unfold volterraOmega; push_cast; ring
    rw [hexp1, Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hy₁_per : volterraY1 m 1 = volterraY1 m 0 := by
    unfold volterraY1
    refine tsum_congr fun n ↦ ?_
    have hexp1 : volterraOmega m n * ((1 : ℝ) : ℂ) =
        (((m + n : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      unfold volterraOmega; push_cast; ring
    rw [hexp1, Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hy_ode : ∀ x : ℝ, volterraY2 m x = (erratumUpperExpPotential x - z) * volterraY m x := by
    intro x
    have hω_sq : ∀ n : ℕ,
        -(volterraOmega m n) ^ 2 = unperturbedEigenvalue 0 ((m + n : ℕ) : ℤ) := fun n ↦ by
      unfold volterraOmega
      rw [unperturbedEigenvalue_def]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      simp only [Nat.cast_zero, add_zero, Nat.cast_add, Int.cast_add, Int.cast_natCast,
        Int.cast_mul, Int.cast_ofNat]
      linear_combination -(4 : ℂ) * (((m : ℂ) + (n : ℂ)) ^ 2) * ((Real.pi : ℂ) ^ 2) * hI2
    have hsum_y : Summable (fun n : ℕ ↦
        volterraCoeff m n * Complex.exp (volterraOmega m n * (x : ℂ))) :=
      Summable.of_norm_bounded hsum0 fun n ↦ by
        rw [norm_mul, norm_exp_volterraOmega_mul, mul_one]
    have hsum_y₂ : Summable (fun n : ℕ ↦
        volterraCoeff m n * (volterraOmega m n) ^ 2 * Complex.exp (volterraOmega m n * (x : ℂ))) :=
      Summable.of_norm_bounded hsum2 fun n ↦ by
        rw [norm_mul, norm_exp_volterraOmega_mul, mul_one]
    have hzy : z * volterraY m x + volterraY2 m x =
        ∑' n : ℕ, volterraCoeff m n *
          (z - unperturbedEigenvalue 0 ((m + n : ℕ) : ℤ)) *
          Complex.exp (volterraOmega m n * (x : ℂ)) := by
      unfold volterraY volterraY2
      rw [← hsum_y.tsum_mul_left, ← (hsum_y.mul_left z).tsum_add hsum_y₂]
      refine tsum_congr fun n ↦ ?_
      have h1 := hω_sq n
      linear_combination -(volterraCoeff m n * Complex.exp (volterraOmega m n * (x : ℂ))) * h1
    have h0_term :
        volterraCoeff m 0 * (z - unperturbedEigenvalue 0 ((m + 0 : ℕ) : ℤ)) *
          Complex.exp (volterraOmega m 0 * (x : ℂ)) = 0 := by
      simp [z]
    have hsum_shift : Summable (fun n : ℕ ↦
        volterraCoeff m n * (z - unperturbedEigenvalue 0 ((m + n : ℕ) : ℤ)) *
          Complex.exp (volterraOmega m n * (x : ℂ))) := by
      have hsub := (hsum_y.mul_left z).add hsum_y₂
      refine hsub.congr fun n ↦ ?_
      have h1 := hω_sq n
      linear_combination -(volterraCoeff m n * Complex.exp (volterraOmega m n * (x : ℂ))) * h1
    rw [hsum_shift.tsum_eq_zero_add, h0_term, zero_add] at hzy
    have hqy : erratumUpperExpPotential x * volterraY m x =
        ∑' n : ℕ, volterraCoeff m (n + 1) *
          (z - unperturbedEigenvalue 0 ((m + (n + 1) : ℕ) : ℤ)) *
          Complex.exp (volterraOmega m (n + 1) * (x : ℂ)) := by
      unfold volterraY
      rw [← hsum_y.tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      have hrec : volterraCoeff m (n + 1) *
          (z - unperturbedEigenvalue 0 ((m + (n + 1) : ℕ) : ℤ)) = volterraCoeff m n := by
        simp only [volterraCoeff, z]
        exact div_mul_cancel₀ _ (unperturbedEigenvalue_sub_shift_ne_zero m n)
      have hexp_add : erratumUpperExpPotential x * Complex.exp (volterraOmega m n * (x : ℂ)) =
          Complex.exp (volterraOmega m (n + 1) * (x : ℂ)) := by
        unfold erratumUpperExpPotential volterraOmega
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      calc
        erratumUpperExpPotential x *
            (volterraCoeff m n * Complex.exp (volterraOmega m n * (x : ℂ)))
            = volterraCoeff m n *
                (erratumUpperExpPotential x * Complex.exp (volterraOmega m n * (x : ℂ))) := by
                ring
        _ = (volterraCoeff m (n + 1) *
              (z - unperturbedEigenvalue 0 ((m + (n + 1) : ℕ) : ℤ))) *
              Complex.exp (volterraOmega m (n + 1) * (x : ℂ)) := by rw [hrec, hexp_add]
    linear_combination hzy - hqy
  have hy_memLp : MemLp (volterraY m) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont.continuousOn
    refine MemLp.of_bound hy_cont.aestronglyMeasurable C ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun x hx ↦ hC x hx
  let yLp : HillSpace := MemLp.toLp (volterraY m) hy_memLp
  have hpair : IsHillCaratheodoryPair erratumUpperExpPotential ((-1 : ℂ) ^ (0 : ℕ)) yLp
      (z • yLp) := by
    rw [pow_zero, isHillCaratheodoryPair_iff]
    refine ⟨volterraY m, volterraY1 m, MemLp.coeFn_toLp hy_memLp, hy_ac, hy₁_ac,
      Eventually.of_forall fun x _ ↦ hy_deriv x, ?_, by simpa using hy_per,
      by simpa using hy₁_per⟩
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (Lp.coeFn_smul z yLp),
      (ae_restrict_iff' measurableSet_Icc).mp (MemLp.coeFn_toLp hy_memLp)] with
      x hsmul hyx hxIoc
    have hxIcc := Ioc_subset_Icc_self hxIoc
    convert hy₁_deriv x using 1
    rw [hy_ode x, hsmul hxIcc, Pi.smul_apply, hyx hxIcc, smul_eq_mul]
    ring
  have hdom : yLp ∈ (hillOperator erratumUpperExpPotential ((-1 : ℂ) ^ (0 : ℕ))).domain := by
    rw [mem_hillOperator_domain_iff]
    exact ⟨z • yLp, hpair⟩
  have heig_raw :
      hillOperator erratumUpperExpPotential ((-1 : ℂ) ^ (0 : ℕ)) ⟨yLp, hdom⟩ = z • yLp :=
    (hillOperator_apply_iff _ _).mpr hpair
  have hinner_yLp : ∀ k : ℤ,
      ⟪hillMode 0 k, yLp⟫_ℂ = ∑' n : ℕ, if k = ((m + n : ℕ) : ℤ) then volterraCoeff m n else 0 :=
    inner_hillMode_volterraY hm yLp (MemLp.coeFn_toLp hy_memLp)
  have hinner_m : ⟪hillMode 0 (m : ℤ), yLp⟫_ℂ = 1 := by
    rw [hinner_yLp, tsum_eq_single 0]
    · simp [volterraCoeff]
    · intro n hn; rw [ite_eq_right]; omega
  have hyLp_ne : yLp ≠ 0 := fun h0 ↦ by
    rw [h0, inner_zero_right] at hinner_m; exact zero_ne_one hinner_m
  have hnorm_pos : 0 < ‖yLp‖ := norm_pos_iff.mpr hyLp_ne
  let s : ℂ := (‖yLp‖ : ℂ)⁻¹
  let Ψ : (hillOperator erratumUpperExpPotential ((-1 : ℂ) ^ (0 : ℕ))).domain := s • ⟨yLp, hdom⟩
  have heig_Ψ :
      hillOperator erratumUpperExpPotential ((-1 : ℂ) ^ (0 : ℕ)) Ψ = z • (Ψ : HillSpace) := by
    change (hillOperator erratumUpperExpPotential ((-1 : ℂ) ^ (0 : ℕ))).toFun (s • ⟨yLp, hdom⟩) =
      z • (s • yLp)
    rw [map_smul]
    change s • hillOperator erratumUpperExpPotential ((-1 : ℂ) ^ (0 : ℕ)) ⟨yLp, hdom⟩ =
      z • (s • yLp)
    rw [heig_raw, smul_smul, smul_smul, mul_comm]
  refine ⟨z, Ψ, rfl, heig_Ψ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ‖s • yLp‖ = 1
    simp only [s, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hnorm_pos.le, inv_mul_cancel₀ hnorm_pos.ne']
  · change ⟪hillMode 0 (-(m : ℤ)), s • yLp⟫_ℂ = 0
    have hzero : ∀ n : ℕ,
        (if -(m : ℤ) = ((m + n : ℕ) : ℤ) then volterraCoeff m n else 0) = 0 := fun n ↦ by
      rw [ite_eq_right]
      intro h
      have h0 : ((m + n : ℕ) : ℤ) + (m : ℤ) = 0 := by rw [← h]; ring
      have hnat : m + n + m = 0 := by exact_mod_cast h0
      omega
    simp only [inner_smul_right, hinner_yLp]
    simp_rw [hzero]
    rw [tsum_zero, mul_zero]
  · have hzero : ∀ p : ℤ × ℤ,
        (if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = -(2 * (m : ℤ) + (0 : ℕ)) ∨
            p.1 + p.2 = 0 ∨ p.1 + p.2 = -(2 * (m : ℤ) + (0 : ℕ)) then 0 else
          potentialFourierCoeff erratumUpperExpPotential p.1 *
              potentialFourierCoeff erratumUpperExpPotential p.2 *
              potentialModeInner 0 Ψ (-(m : ℤ) - (0 : ℕ) - p.1 - p.2) /
            (eigenvalueShift 0 z ((m : ℤ) + p.1) *
              eigenvalueShift 0 z ((m : ℤ) + p.1 + p.2))) = 0 := by
      intro p
      split_ifs with hcond
      · rfl
      · by_cases hp : p = (1, 1)
        · subst hp
          have hpm : potentialModeInner 0 Ψ (-(m : ℤ) - (0 : ℕ) - 1 - 1) = 0 := by
            rw [← eigenvalueShift_mul_inner_hillMode integrableOn_erratumUpperExpPotential heig_Ψ
              (-(m : ℤ) - (0 : ℕ) - 1 - 1)]
            have hz0 : ∀ n : ℕ,
                (if -(m : ℤ) - (0 : ℕ) - 1 - 1 = ((m + n : ℕ) : ℤ) then volterraCoeff m n else 0) =
                  0 := fun n ↦ by
              rw [ite_eq_right]
              intro h
              have h0 : ((m + n : ℕ) : ℤ) + (m : ℤ) + 2 = 0 := by
                rw [← h]; simp only [Nat.cast_zero]; ring
              have hnat : m + n + m + 2 = 0 := by exact_mod_cast h0
              omega
            have h0 : ⟪hillMode 0 (-(m : ℤ) - (0 : ℕ) - 1 - 1), (Ψ : HillSpace)⟫_ℂ = 0 := by
              change ⟪hillMode 0 (-(m : ℤ) - (0 : ℕ) - 1 - 1), s • yLp⟫_ℂ = 0
              simp only [inner_smul_right, hinner_yLp]
              simp_rw [hz0]
              rw [tsum_zero, mul_zero]
            rw [h0, mul_zero]
          rw [hpm]; ring
        · have hq0 : potentialFourierCoeff erratumUpperExpPotential p.1 *
              potentialFourierCoeff erratumUpperExpPotential p.2 = 0 := by
            rw [potentialFourierCoeff_erratumUpperExpPotential,
              potentialFourierCoeff_erratumUpperExpPotential]
            split_ifs with h1 h2
            · exact (hp (Prod.ext h1 h2)).elim
            · simp
            · simp
            · simp
          rw [hq0]; ring
    rw [r1PrimeRem_def]
    simp_rw [hzero]
    exact tsum_zero
  · have hzero : ∀ t : ℤ × ℤ × ℤ,
        (if t.1 = 0 ∨ t.2.1 = 0 ∨ t.2.2 = 0 ∨
            t.1 = -(2 * (m : ℤ) + (0 : ℕ)) ∨
            t.1 + t.2.1 = 0 ∨ t.1 + t.2.1 = -(2 * (m : ℤ) + (0 : ℕ)) ∨
            t.1 + t.2.1 + t.2.2 = 0 ∨ t.1 + t.2.1 + t.2.2 = -(2 * (m : ℤ) + (0 : ℕ)) then 0 else
          potentialFourierCoeff erratumUpperExpPotential t.1 *
              potentialFourierCoeff erratumUpperExpPotential t.2.1 *
              potentialFourierCoeff erratumUpperExpPotential t.2.2 *
              potentialModeInner 0 Ψ (-(m : ℤ) - (0 : ℕ) - t.1 - t.2.1 - t.2.2) /
            (eigenvalueShift 0 z ((m : ℤ) + t.1) * eigenvalueShift 0 z ((m : ℤ) + t.1 + t.2.1) *
              eigenvalueShift 0 z ((m : ℤ) + t.1 + t.2.1 + t.2.2))) = 0 := by
      intro t
      split_ifs with hcond
      · rfl
      · by_cases ht : t = (1, 1, 1)
        · subst ht
          have htm : potentialModeInner 0 Ψ (-(m : ℤ) - (0 : ℕ) - 1 - 1 - 1) = 0 := by
            rw [← eigenvalueShift_mul_inner_hillMode integrableOn_erratumUpperExpPotential heig_Ψ
              (-(m : ℤ) - (0 : ℕ) - 1 - 1 - 1)]
            have hz0 : ∀ n : ℕ,
                (if -(m : ℤ) - (0 : ℕ) - 1 - 1 - 1 = ((m + n : ℕ) : ℤ) then
                  volterraCoeff m n else 0) = 0 := fun n ↦ by
              rw [ite_eq_right]
              intro h
              have h0 : ((m + n : ℕ) : ℤ) + (m : ℤ) + 3 = 0 := by
                rw [← h]; simp only [Nat.cast_zero]; ring
              have hnat : m + n + m + 3 = 0 := by exact_mod_cast h0
              omega
            have h0 : ⟪hillMode 0 (-(m : ℤ) - (0 : ℕ) - 1 - 1 - 1), (Ψ : HillSpace)⟫_ℂ = 0 := by
              change ⟪hillMode 0 (-(m : ℤ) - (0 : ℕ) - 1 - 1 - 1), s • yLp⟫_ℂ = 0
              simp only [inner_smul_right, hinner_yLp]
              simp_rw [hz0]
              rw [tsum_zero, mul_zero]
            rw [h0, mul_zero]
          rw [htm]; ring
        · have hq0 : potentialFourierCoeff erratumUpperExpPotential t.1 *
              potentialFourierCoeff erratumUpperExpPotential t.2.1 *
              potentialFourierCoeff erratumUpperExpPotential t.2.2 = 0 := by
            rw [potentialFourierCoeff_erratumUpperExpPotential,
              potentialFourierCoeff_erratumUpperExpPotential,
              potentialFourierCoeff_erratumUpperExpPotential]
            split_ifs with h1 h2 h3
            · exact (ht (Prod.ext h1 (Prod.ext h2 h3))).elim
            · simp
            · simp
            · simp
            · simp
            · simp
            · simp
            · simp
          rw [hq0]; ring
    rw [r2PrimeRem_def]
    simp_rw [hzero]
    exact tsum_zero
  · rw [printedR1PrimeRem, tsum_eq_single (1, 1)]
    · have hcond : ¬ ((1 : ℤ) = 0 ∨ (1 : ℤ) = 0 ∨ (1 : ℤ) = -(2 * (m : ℤ)) ∨
          (1 : ℤ) + 1 = 0 ∨ (1 : ℤ) + 1 = -(2 * (m : ℤ))) := by omega
      rw [ite_eq_right (fun h ↦ (hcond h).elim)]
      simp only [potentialFourierCoeff_erratumUpperExpPotential, ↓reduceIte, one_mul]
      rw [← eigenvalueShift_mul_inner_hillMode integrableOn_erratumUpperExpPotential heig_Ψ
        ((m : ℤ) + 1 + 1)]
      have hshift2 : eigenvalueShift 0 z ((m : ℤ) + 1 + 1) ≠ 0 := by
        rw [eigenvalueShift_def]; dsimp only [z]
        have h1 : (m : ℤ) + 1 + 1 = ((m + 1 + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [h1]; exact unperturbedEigenvalue_sub_shift_ne_zero m 1
      have hshift1 : eigenvalueShift 0 z ((m : ℤ) + 1) ≠ 0 := by
        rw [eigenvalueShift_def]; dsimp only [z]
        have h1 : (m : ℤ) + 1 = ((m + 0 + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [h1]; exact unperturbedEigenvalue_sub_shift_ne_zero m 0
      have hinner2 : ⟪hillMode 0 ((m : ℤ) + 1 + 1), (Ψ : HillSpace)⟫_ℂ ≠ 0 := by
        change ⟪hillMode 0 ((m : ℤ) + 1 + 1), s • yLp⟫_ℂ ≠ 0
        rw [inner_smul_right, hinner_yLp, tsum_eq_single 2]
        · rw [ite_eq_left (by push_cast; ring)]
          exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hnorm_pos.ne'))
            (volterraCoeff_ne_zero m 2)
        · intro n hn; rw [ite_eq_right]; omega
      exact div_ne_zero (mul_ne_zero hshift2 hinner2) (mul_ne_zero hshift1 hshift2)
    · intro p hp
      split_ifs with hcond
      · rfl
      · have hq0 : potentialFourierCoeff erratumUpperExpPotential p.1 *
            potentialFourierCoeff erratumUpperExpPotential p.2 = 0 := by
          rw [potentialFourierCoeff_erratumUpperExpPotential,
            potentialFourierCoeff_erratumUpperExpPotential]
          split_ifs with h1 h2
          · exact (hp (Prod.ext h1 h2)).elim
          · simp
          · simp
          · simp
        rw [hq0]; ring
  · rw [printedR2PrimeRem, tsum_eq_single (1, 1, 1)]
    · have hcond : ¬ ((1 : ℤ) = 0 ∨ (1 : ℤ) = 0 ∨ (1 : ℤ) = 0 ∨
          (1 : ℤ) = -(2 * (m : ℤ)) ∨
          (1 : ℤ) + 1 = 0 ∨ (1 : ℤ) + 1 = -(2 * (m : ℤ)) ∨
          (1 : ℤ) + 1 + 1 = 0 ∨ (1 : ℤ) + 1 + 1 = -(2 * (m : ℤ))) := by omega
      rw [ite_eq_right (fun h ↦ (hcond h).elim)]
      simp only [potentialFourierCoeff_erratumUpperExpPotential, ↓reduceIte, one_mul]
      rw [← eigenvalueShift_mul_inner_hillMode integrableOn_erratumUpperExpPotential heig_Ψ
        ((m : ℤ) + 1 + 1 + 1)]
      have hshift3 : eigenvalueShift 0 z ((m : ℤ) + 1 + 1 + 1) ≠ 0 := by
        rw [eigenvalueShift_def]; dsimp only [z]
        have h1 : (m : ℤ) + 1 + 1 + 1 = ((m + 2 + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [h1]; exact unperturbedEigenvalue_sub_shift_ne_zero m 2
      have hshift2 : eigenvalueShift 0 z ((m : ℤ) + 1 + 1) ≠ 0 := by
        rw [eigenvalueShift_def]; dsimp only [z]
        have h1 : (m : ℤ) + 1 + 1 = ((m + 1 + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [h1]; exact unperturbedEigenvalue_sub_shift_ne_zero m 1
      have hshift1 : eigenvalueShift 0 z ((m : ℤ) + 1) ≠ 0 := by
        rw [eigenvalueShift_def]; dsimp only [z]
        have h1 : (m : ℤ) + 1 = ((m + 0 + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [h1]; exact unperturbedEigenvalue_sub_shift_ne_zero m 0
      have hinner3 : ⟪hillMode 0 ((m : ℤ) + 1 + 1 + 1), (Ψ : HillSpace)⟫_ℂ ≠ 0 := by
        change ⟪hillMode 0 ((m : ℤ) + 1 + 1 + 1), s • yLp⟫_ℂ ≠ 0
        rw [inner_smul_right, hinner_yLp, tsum_eq_single 3]
        · rw [ite_eq_left (by push_cast; ring)]
          exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hnorm_pos.ne'))
            (volterraCoeff_ne_zero m 3)
        · intro n hn; rw [ite_eq_right]; omega
      exact div_ne_zero (mul_ne_zero hshift3 hinner3)
        (mul_ne_zero (mul_ne_zero hshift1 hshift2) hshift3)
    · intro t ht
      split_ifs with hcond
      · rfl
      · have hq0 : potentialFourierCoeff erratumUpperExpPotential t.1 *
            potentialFourierCoeff erratumUpperExpPotential t.2.1 *
            potentialFourierCoeff erratumUpperExpPotential t.2.2 = 0 := by
          rw [potentialFourierCoeff_erratumUpperExpPotential,
            potentialFourierCoeff_erratumUpperExpPotential,
            potentialFourierCoeff_erratumUpperExpPotential]
          split_ifs with h1 h2 h3
          · exact (ht (Prod.ext h1 (Prod.ext h2 h3))).elim
          · simp
          · simp
          · simp
          · simp
          · simp
          · simp
          · simp
        rw [hq0]; ring

/-! ### Erratum 3: Sign error and omitted $m_1 = -2m$ term in Eq. (33) (`main.tex:362, 365`) -/

/-- Cosine potential $q(x) = 2\cos(2\pi x) = e^{i 2\pi x} + e^{-i 2\pi x} \in L^1([0, 1];
\mathbb{C})$. -/
def erratumTwoCosPotential (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * 2 * Real.pi * x) + Complex.exp (-Complex.I * 2 * Real.pi * x)

/-- Printed integral in Eq. (33) (`main.tex:365`) without the minus sign and without the
$m_1 = -2m$ term. -/
def printedD3Integral (q : ℝ → ℂ) (m : ℕ) : ℂ :=
  ∫ x in Set.Icc (0 : ℝ) 1,
    oscPrimMeanZero q (2 * (m : ℤ)) x ^ 2 *
      Complex.exp (Complex.I * 2 * ((4 * (m : ℤ) : ℤ) : ℂ) * Real.pi * x)

theorem integrableOn_erratumTwoCosPotential :
    IntegrableOn erratumTwoCosPotential (Set.Icc (0 : ℝ) 1) volume := by
  have hcont : Continuous erratumTwoCosPotential := by unfold erratumTwoCosPotential; fun_prop
  exact hcont.integrableOn_Icc

theorem potentialFourierCoeff_erratumTwoCosPotential (k : ℤ) :
    potentialFourierCoeff erratumTwoCosPotential k =
      (if k = 1 then 1 else 0) + (if k = -1 then 1 else 0) := by
  rw [potentialFourierCoeff_def]
  have hpos :=
    TauCeti.fourierCoeffOn_const_add_mul_fourier (a := (0 : ℝ)) (b := 1) zero_lt_one 0 1 1 k
  have hneg :=
    TauCeti.fourierCoeffOn_const_add_mul_fourier (a := (0 : ℝ)) (b := 1) zero_lt_one 0 1 (-1) k
  have hp : (fun x : ℝ ↦
      (0 : ℂ) + (1 : ℂ) * fourier (T := (1 : ℝ) - 0) 1 (x : AddCircle ((1 : ℝ) - 0))) =
      fun x : ℝ ↦ Complex.exp (Complex.I * 2 * Real.pi * x) := by
    ext x
    simp only [zero_add, one_mul, fourier_coe_apply, sub_zero, ofReal_one, div_one]
    congr 1; push_cast; ring
  have hn : (fun x : ℝ ↦
      (0 : ℂ) + (1 : ℂ) * fourier (T := (1 : ℝ) - 0) (-1)
        (x : AddCircle ((1 : ℝ) - 0))) =
      fun x : ℝ ↦ Complex.exp (-Complex.I * 2 * Real.pi * x) := by
    ext x
    simp only [zero_add, one_mul, fourier_coe_apply, sub_zero, ofReal_one, div_one]
    congr 1; push_cast; ring
  rw [hp] at hpos; rw [hn] at hneg
  have hadd : fourierCoeffOn (a := (0 : ℝ)) (b := 1) zero_lt_one erratumTwoCosPotential k =
      fourierCoeffOn (a := (0 : ℝ)) (b := 1) zero_lt_one
        (fun x : ℝ ↦ Complex.exp (Complex.I * 2 * Real.pi * x)) k +
      fourierCoeffOn (a := (0 : ℝ)) (b := 1) zero_lt_one
        (fun x : ℝ ↦ Complex.exp (-Complex.I * 2 * Real.pi * x)) k := by
    simp only [fourierCoeffOn_eq_integral, erratumTwoCosPotential, smul_add, sub_zero, div_one,
      one_smul]
    have hc1 : Continuous (fun x : ℝ ↦
        fourier (T := (1 : ℝ) - 0) (-k) (x : AddCircle ((1 : ℝ) - 0)) •
          Complex.exp (Complex.I * 2 * Real.pi * x)) := by fun_prop
    have hc2 : Continuous (fun x : ℝ ↦
        fourier (T := (1 : ℝ) - 0) (-k) (x : AddCircle ((1 : ℝ) - 0)) •
          Complex.exp (-Complex.I * 2 * Real.pi * x)) := by fun_prop
    exact intervalIntegral.integral_add
      (hc1.intervalIntegrable (μ := volume) 0 1)
      (hc2.intervalIntegrable (μ := volume) 0 1)
  rw [hadd, hpos, hneg]
  simp [Pi.single_apply]

/-- **Counterexample to printed Eq. (33) (`arXiv:1407.0216v1`, `main.tex:362, 365`)**:
for $q(x) = 2\cos(2\pi x)$ and every $m \ge 2$, `a1ModelSum q (2 * m) = 1 / (2 \pi^2 (4 m^2 - 1))`
whereas the printed integral `printedD3Integral q m = -1 / (2 \pi^2 (4 m^2 - 1))` has the exact
opposite sign; moreover, on $q(x) = x - 1/2$, the $m_1 = -2m$ term omitted at `main.tex:362, 365`
equals $-1 / (512 \pi^4 m^4) \ne 0$. -/
theorem erratum_d3_counterexample (m : ℕ) (hm : 2 ≤ m) :
    a1ModelSum erratumTwoCosPotential (2 * m) =
      1 / (2 * (Real.pi : ℂ) ^ 2 * (4 * (m : ℂ) ^ 2 - 1)) ∧
    printedD3Integral erratumTwoCosPotential m =
      -(1 / (2 * (Real.pi : ℂ) ^ 2 * (4 * (m : ℂ) ^ 2 - 1))) ∧
    a1ModelSum erratumTwoCosPotential (2 * m) ≠ printedD3Integral erratumTwoCosPotential m ∧
    potentialFourierCoeff erratumM414Potential (-(2 * (m : ℤ))) *
        potentialFourierCoeff erratumM414Potential (2 * (m : ℤ)) /
      (4 * (Real.pi : ℂ) ^ 2 * ((-(2 * (m : ℤ)) : ℤ) : ℂ) *
        ((2 * (m : ℤ) : ℤ) - -(2 * (m : ℤ)) : ℂ)) =
      -(1 / (512 * (Real.pi : ℂ) ^ 4 * (m : ℂ) ^ 4)) ∧
    potentialFourierCoeff erratumM414Potential (-(2 * (m : ℤ))) *
        potentialFourierCoeff erratumM414Potential (2 * (m : ℤ)) /
      (4 * (Real.pi : ℂ) ^ 2 * ((-(2 * (m : ℤ)) : ℤ) : ℂ) *
        ((2 * (m : ℤ) : ℤ) - -(2 * (m : ℤ)) : ℂ)) ≠ 0 := by
  have ha1 : a1ModelSum erratumTwoCosPotential (2 * m) =
      1 / (2 * (Real.pi : ℂ) ^ 2 * (4 * (m : ℂ) ^ 2 - 1)) := by
    rw [a1ModelSum_def]
    let f : ℤ → ℂ := fun m₁ ↦
      if m₁ = 0 ∨ m₁ = ((2 * m : ℕ) : ℤ) then 0 else
        potentialFourierCoeff erratumTwoCosPotential m₁ *
            potentialFourierCoeff erratumTwoCosPotential (-m₁) /
          (4 * (Real.pi : ℂ) ^ 2 * (m₁ : ℂ) * (((2 * m : ℕ) : ℤ) - m₁ : ℂ))
    change ∑' m₁ : ℤ, f m₁ = _
    have hsupp : ∀ m₁ : ℤ, m₁ ∉ ({(1 : ℤ), (-1 : ℤ)} : Finset ℤ) → f m₁ = 0 := by
      intro m₁ hm₁
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm₁
      dsimp only [f]
      split_ifs with h0
      · rfl
      · rw [potentialFourierCoeff_erratumTwoCosPotential,
          ite_eq_right (fun h ↦ (hm₁.1 h).elim),
          ite_eq_right (fun h ↦ (hm₁.2 h).elim), add_zero, zero_mul, zero_div]
    rw [tsum_eq_sum hsupp, Finset.sum_pair (by decide)]
    have hc1 : ¬ ((1 : ℤ) = 0 ∨ (1 : ℤ) = ((2 * m : ℕ) : ℤ)) := by omega
    have hcm1 : ¬ ((-1 : ℤ) = 0 ∨ (-1 : ℤ) = ((2 * m : ℕ) : ℤ)) := by omega
    dsimp only [f]
    rw [ite_eq_right (fun h ↦ (hc1 h).elim), ite_eq_right (fun h ↦ (hcm1 h).elim)]
    have h1 : (2 * (m : ℂ) - 1) = -1 + (m : ℂ) * 2 := by ring
    have h2 : (2 * (m : ℂ) + 1) = 1 + (m : ℂ) * 2 := by ring
    have h4 : (4 * (m : ℂ) ^ 2 - 1) = -1 + (m : ℂ) ^ 2 * 4 := by ring
    suffices hsum :
        (Real.pi : ℂ)⁻¹ ^ 2 * (-1 + (m : ℂ) * 2)⁻¹ * (1 / 4) +
          (Real.pi : ℂ)⁻¹ ^ 2 * (1 + (m : ℂ) * 2)⁻¹ * (-1 / 4) =
        (Real.pi : ℂ)⁻¹ ^ 2 * (-1 + (m : ℂ) ^ 2 * 4)⁻¹ * (1 / 2) by
      convert hsum using 2 <;>
        (simp [potentialFourierCoeff_erratumTwoCosPotential, h1, h2, h4]; ring)
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hm1 : (2 * (m : ℂ) - 1) ≠ 0 := by
      intro h; have hre := congrArg Complex.re h; simp at hre
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hm2 : (2 * (m : ℂ) + 1) ≠ 0 := by
      intro h; have hre := congrArg Complex.re h; simp at hre
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hm4 : (4 * (m : ℂ) ^ 2 - 1) ≠ 0 := by
      have hid : (4 * (m : ℂ) ^ 2 - 1) = (2 * (m : ℂ) - 1) * (2 * (m : ℂ) + 1) := by ring
      rw [hid]; exact mul_ne_zero hm1 hm2
    have hm4' : (-1 + (m : ℂ) ^ 2 * 4) ≠ 0 := by convert hm4 using 1; ring
    have ha : (-1 + (m : ℂ) * 2) ≠ 0 := by convert hm1 using 1; ring
    have hb : (1 + (m : ℂ) * 2) ≠ 0 := by convert hm2 using 1; ring
    have hprod : (-1 + (m : ℂ) * 2)⁻¹ * (1 + (m : ℂ) * 2)⁻¹ = (-1 + (m : ℂ) ^ 2 * 4)⁻¹ := by
      rw [← mul_inv]; congr 1; ring
    have hfrac : (-1 + (m : ℂ) * 2)⁻¹ - (1 + (m : ℂ) * 2)⁻¹ =
        2 * (-1 + (m : ℂ) ^ 2 * 4)⁻¹ := by
      have ha1 := mul_inv_cancel₀ ha
      have hb1 := mul_inv_cancel₀ hb
      linear_combination
        (1 + (m : ℂ) * 2)⁻¹ * ha1 - (-1 + (m : ℂ) * 2)⁻¹ * hb1 + 2 * hprod
    linear_combination ((Real.pi : ℂ)⁻¹ ^ 2 * (1 / 4 : ℂ)) * hfrac
  have hq₀ : potentialFourierCoeff erratumTwoCosPotential 0 = 0 := by
    rw [potentialFourierCoeff_erratumTwoCosPotential]; simp
  have hid := a1ModelSum_eq_integral_add_negK integrableOn_erratumTwoCosPotential hq₀
    (K := 2 * m) (by omega)
  have hqneg : potentialFourierCoeff erratumTwoCosPotential (-((2 * m : ℕ) : ℤ)) = 0 := by
    rw [potentialFourierCoeff_erratumTwoCosPotential, ite_eq_right, ite_eq_right, add_zero] <;>
      omega
  have hint_eq : printedD3Integral erratumTwoCosPotential m =
      -(1 / (2 * (Real.pi : ℂ) ^ 2 * (4 * (m : ℂ) ^ 2 - 1))) := by
    have hcongr : printedD3Integral erratumTwoCosPotential m =
        ∫ x in Set.Icc (0 : ℝ) 1,
          oscPrimMeanZero erratumTwoCosPotential ((2 * m : ℕ) : ℤ) x ^ 2 *
            Complex.exp (Complex.I * 2 * ((2 * ((2 * m : ℕ) : ℤ) : ℤ) : ℂ) * Real.pi * x) := by
      dsimp only [printedD3Integral]
      refine setIntegral_congr_ae measurableSet_Icc (Eventually.of_forall fun x _ ↦ ?_)
      congr 2
      · push_cast; ring
    rw [hcongr]
    rw [hqneg, zero_mul, zero_div, add_zero] at hid
    linear_combination hid - ha1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hm_c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hval :
      potentialFourierCoeff erratumM414Potential (-(2 * (m : ℤ))) *
          potentialFourierCoeff erratumM414Potential (2 * (m : ℤ)) /
        (4 * (Real.pi : ℂ) ^ 2 * ((-(2 * (m : ℤ)) : ℤ) : ℂ) *
          ((2 * (m : ℤ) : ℤ) - -(2 * (m : ℤ)) : ℂ)) =
        -(1 / (512 * (Real.pi : ℂ) ^ 4 * (m : ℂ) ^ 4)) := by
    rw [potentialFourierCoeff_erratumM414Potential_ne_zero (by omega),
      potentialFourierCoeff_erratumM414Potential_ne_zero (by omega)]
    push_cast
    field_simp [hpi, hm_c]
    rw [Complex.I_sq]
    ring
  refine ⟨ha1, hint_eq, ?_, hval, ?_⟩
  · rw [ha1, hint_eq]
    intro h
    have h2 : 2 * (1 / (2 * (Real.pi : ℂ) ^ 2 * (4 * (m : ℂ) ^ 2 - 1))) = 0 := by
      linear_combination h
    have hm4 : (4 * (m : ℂ) ^ 2 - 1) ≠ 0 := by
      intro h0; have hre := congrArg Complex.re h0; simp [sq] at hre
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    exact div_ne_zero two_ne_zero
      (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hpi)) hm4)
      (by simpa [mul_div_assoc'] using h2)
  · rw [hval]
    exact neg_ne_zero.mpr
      (div_ne_zero one_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hpi))
        (pow_ne_zero 4 hm_c)))

end Papers.arxiv_1407_0216.SturmLiouville
