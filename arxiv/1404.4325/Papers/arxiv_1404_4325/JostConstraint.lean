module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei B. Rutkevich, "On the spectrum of
   the discrete $1d$ Schr\"odinger operator with an arbitrary even potential", arXiv:1404.4325
   (v1), https://arxiv.org/abs/1404.4325. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Papers.arxiv_1404_4325.LargeMAsymptotics

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Jost Contour Constraint (Eq. (4.2))

Complex Jost-function contour integral representation and proof of equivalence between
Rutkevich's spectral-phase constraint Eq. (4.1) and the unit-circle logarithmic contour
constraint Eq. (4.2), together with its `Complex.log` specialization under positive real
part on $|z| = 1$, under standard Lean axioms.

## Main declarations

- `jostContourTerm`, `jostContourTerm_def`,
  `jostContourTerm_eq_integral_scatteringPhase_mul_deriv_logAmp`: complex contour integral
  $\frac{1}{2\pi\mathrm{i}}\oint_{|z|=1}
  \ln[\hat{F}(z^{-1})]\frac{\hat{F}'(z)}{\hat{F}(z)}\,\mathrm{d}z$.
- `spectralConstraint_eq_neg_pi_div_two_mul_jost`, `spectralConstraint_iff_jostConstraint`:
  exact equivalence between Eq. (4.1) and Eq. (4.2).
- `jostPoly_log_contour_constraint`, `jostPoly_complexLog_contour_constraint`: Jost-function
  contour constraint Eq. (4.2).

## Source correspondence

Corresponds to Section 4 (Eq. (4.2), lines 421–426) of
`main.tex` (`arXiv:1404.4325v1`).
-/

public section

noncomputable section

open scoped BigOperators Topology Interval
open Filter MeasureTheory

namespace Papers.arxiv_1404_4325

/-- Complex Jost-function contour integral
$\frac{1}{2\pi\mathrm{i}}\oint_{|z|=1} \ln[\hat{F}(z^{-1})]
\frac{\hat{F}'(z)}{\hat{F}(z)}\,\mathrm{d}z$ appearing in Eq. (4.2). -/
def jostContourTerm (v : ℕ → ℝ) (J : ℕ) : ℂ :=
  (∮ z in C(0, 1), jostLog v J z⁻¹ *
    (Polynomial.aeval z (Polynomial.derivative (jostPoly v J)) /
      Polynomial.aeval z (jostPoly v J))) / (2 * Real.pi * Complex.I)

/-- Definitional formula for `jostContourTerm`. -/
theorem jostContourTerm_def (v : ℕ → ℝ) (J : ℕ) :
    jostContourTerm v J = (∮ z in C(0, 1), jostLog v J z⁻¹ *
      (Polynomial.aeval z (Polynomial.derivative (jostPoly v J)) /
        Polynomial.aeval z (jostPoly v J))) / (2 * Real.pi * Complex.I) := by rfl

private lemma jostLog_exp_polar_aux {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J)
    (p : ℝ) :
    jostLog v J (Complex.exp (Complex.I * (p : ℂ))) =
        (scatteringLogAmp v J p : ℂ) - Complex.I * (scatteringPhase v J p : ℂ) ∧
      jostLog v J (Complex.exp (Complex.I * (p : ℂ)))⁻¹ =
        (scatteringLogAmp v J p : ℂ) + Complex.I * (scatteringPhase v J p : ℂ) := by
  let z := Complex.exp (Complex.I * (p : ℂ))
  have hz1 : ‖z‖ ≤ 1 := by dsimp [z]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have h1 : jostLog v J z =
      (scatteringLogAmp v J p : ℂ) - Complex.I * (scatteringPhase v J p : ℂ) := by
    rw [scatteringLogAmp_def, scatteringPhase_def]; dsimp only
    conv_lhs => rw [← Complex.re_add_im (jostLog v J z)]
    push_cast; ring
  have hinv : z⁻¹ = starRingEnd ℂ z := by
    dsimp [z]
    rw [← Complex.exp_neg, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    congr 1; ring
  have h2 : jostLog v J z⁻¹ =
      (scatteringLogAmp v J p : ℂ) + Complex.I * (scatteringPhase v J p : ℂ) := by
    rw [hinv, jostLog_star hv hz1, h1]
    simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  exact ⟨h1, h2⟩

private lemma exp_mul_logDeriv_jostPoly_eq {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) (p : ℝ) :
    let z := Complex.exp (Complex.I * (p : ℂ))
    z * (Polynomial.aeval z (Polynomial.derivative (jostPoly v J)) /
        Polynomial.aeval z (jostPoly v J)) =
      -((deriv (scatteringPhase v J) p : ℝ) : ℂ) -
        Complex.I * ((deriv (scatteringLogAmp v J) p : ℝ) : ℂ) := by
  intro z
  have hz1 : ‖z‖ ≤ 1 := by dsimp [z]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hexp1 : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) (Complex.I * z) p := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I p := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := p)).const_mul Complex.I
    exact h1.cexp.congr_deriv (by dsimp [z]; ring)
  have hc : HasDerivAt (fun t : ℝ ↦ jostLog v J (Complex.exp (Complex.I * (t : ℂ))))
      (Complex.I * (z * (Polynomial.aeval z (Polynomial.derivative (jostPoly v J)) /
        Polynomial.aeval z (jostPoly v J)))) p := by
    refine ((hasDerivAt_jostLog hv hz1).scomp p hexp1).congr_deriv ?_
    simp [z, smul_eq_mul, mul_assoc]
  have hσ := ((contDiff_scatteringLogAmp hv).differentiable (by simp) p).hasDerivAt
  have hη := ((contDiff_scatteringPhase hv).differentiable (by simp) p).hasDerivAt
  have hp : HasDerivAt (fun t : ℝ ↦ jostLog v J (Complex.exp (Complex.I * (t : ℂ))))
      (((deriv (scatteringLogAmp v J) p : ℝ) : ℂ) -
        Complex.I * ((deriv (scatteringPhase v J) p : ℝ) : ℂ)) p := by
    refine (hσ.ofReal_comp.sub (hη.ofReal_comp.const_mul Complex.I)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ (jostLog_exp_polar_aux hv t).1)
  have heq := hc.unique hp
  have hmul := congrArg (-Complex.I * ·) heq
  have hL : -Complex.I * (Complex.I * (z *
      (Polynomial.aeval z (Polynomial.derivative (jostPoly v J)) /
        Polynomial.aeval z (jostPoly v J)))) =
      z * (Polynomial.aeval z (Polynomial.derivative (jostPoly v J)) /
        Polynomial.aeval z (jostPoly v J)) := by
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  rw [hL] at hmul
  rw [hmul]
  calc -Complex.I * (((deriv (scatteringLogAmp v J) p : ℝ) : ℂ) -
        Complex.I * ((deriv (scatteringPhase v J) p : ℝ) : ℂ))
      = -Complex.I * ((deriv (scatteringLogAmp v J) p : ℝ) : ℂ) +
          (Complex.I * Complex.I) * ((deriv (scatteringPhase v J) p : ℝ) : ℂ) := by ring
    _ = -((deriv (scatteringPhase v J) p : ℝ) : ℂ) -
          Complex.I * ((deriv (scatteringLogAmp v J) p : ℝ) : ℂ) := by
        rw [Complex.I_mul_I]; ring

/-- Evaluation of the contour integral `jostContourTerm v J` as a real integral over $[0, \pi]$:
`jostContourTerm v J = (2 / π) * ∫ k in 0..π, η(k) σ'(k)`. -/
theorem jostContourTerm_eq_integral_scatteringPhase_mul_deriv_logAmp {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) :
    jostContourTerm v J = (((2 / Real.pi) *
      ∫ k in (0 : ℝ)..Real.pi,
        scatteringPhase v J k * deriv (scatteringLogAmp v J) k : ℝ) : ℂ) := by
  let σ := scatteringLogAmp v J
  let η := scatteringPhase v J
  have hσ_cd : ContDiff ℝ (⊤ : ℕ∞) σ := contDiff_scatteringLogAmp hv
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η := contDiff_scatteringPhase hv
  have hσ' : Continuous (deriv σ) := ((contDiff_infty_iff_deriv.mp hσ_cd).2).continuous
  have hη' : Continuous (deriv η) := ((contDiff_infty_iff_deriv.mp hη_cd).2).continuous
  have hσ_cont : Continuous σ := hσ_cd.continuous
  have hη_cont : Continuous η := hη_cd.continuous
  let gRe : ℝ → ℝ := fun q ↦ -(σ q * deriv η q) + η q * deriv σ q
  let gIm : ℝ → ℝ := fun q ↦ -(σ q * deriv σ q + η q * deriv η q)
  have hgRe_cont : Continuous gRe :=
    ((hσ_cont.mul hη').neg).add (hη_cont.mul hσ')
  have hgIm_cont : Continuous gIm :=
    ((hσ_cont.mul hσ').add (hη_cont.mul hη')).neg
  have hcircle : ∮ z in C(0, 1), jostLog v J z⁻¹ *
      (Polynomial.aeval z (Polynomial.derivative (jostPoly v J)) /
        Polynomial.aeval z (jostPoly v J)) =
      Complex.I * ∫ q in (0 : ℝ)..(2 * Real.pi),
        ((gRe q : ℂ) + Complex.I * (gIm q : ℂ)) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun q _ ↦ ?_
    simp only [deriv_circleMap, smul_eq_mul, circleMap_zero, Complex.ofReal_one, one_mul,
      mul_comm (q : ℂ) Complex.I]
    let z := Complex.exp (Complex.I * (q : ℂ))
    change (z * Complex.I) * (jostLog v J z⁻¹ *
        (Polynomial.aeval z (Polynomial.derivative (jostPoly v J)) /
          Polynomial.aeval z (jostPoly v J))) =
      Complex.I * ((gRe q : ℂ) + Complex.I * (gIm q : ℂ))
    rw [show (z * Complex.I) * (jostLog v J z⁻¹ *
        (Polynomial.aeval z (Polynomial.derivative (jostPoly v J)) /
          Polynomial.aeval z (jostPoly v J))) =
        Complex.I * (jostLog v J z⁻¹ * (z *
          (Polynomial.aeval z (Polynomial.derivative (jostPoly v J)) /
            Polynomial.aeval z (jostPoly v J)))) by ring,
      (jostLog_exp_polar_aux hv q).2, exp_mul_logDeriv_jostPoly_eq hv q]
    dsimp only [gRe, gIm, σ, η]
    simp only [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul]
    rw [show Complex.I * (((scatteringLogAmp v J q : ℂ) + Complex.I * (scatteringPhase v J q : ℂ)) *
          (-((deriv (scatteringPhase v J) q : ℝ) : ℂ) -
            Complex.I * ((deriv (scatteringLogAmp v J) q : ℝ) : ℂ))) =
        Complex.I * (-((scatteringLogAmp v J q : ℂ) * ((deriv (scatteringPhase v J) q : ℝ) : ℂ)) -
          (Complex.I * Complex.I) * ((scatteringPhase v J q : ℂ) *
            ((deriv (scatteringLogAmp v J) q : ℝ) : ℂ)) +
          Complex.I * (-((scatteringLogAmp v J q : ℂ) *
            ((deriv (scatteringLogAmp v J) q : ℝ) : ℂ)) -
            (scatteringPhase v J q : ℂ) * ((deriv (scatteringPhase v J) q : ℝ) : ℂ))) by ring,
      Complex.I_mul_I]
    ring
  have hIm_zero : ∫ q in (0 : ℝ)..(2 * Real.pi), gIm q = 0 := by
    let F : ℝ → ℝ := fun q ↦ -(1 / 2 : ℝ) * (σ q ^ 2 + η q ^ 2)
    have hF_deriv : ∀ q ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt F (gIm q) q := fun q _ ↦ by
      have hdσ := (hσ_cd.differentiable (by simp) q).hasDerivAt
      have hdη := (hη_cd.differentiable (by simp) q).hasDerivAt
      refine ((((hdσ.pow 2).add (hdη.pow 2)).const_mul (-(1 / 2 : ℝ))).congr_deriv ?_)
      dsimp only [gIm]; ring
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (hgIm_cont.intervalIntegrable 0 (2 * Real.pi))
    have hF_per : F (2 * Real.pi) = F 0 := by
      dsimp only [F, σ, η]
      rw [show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, scatteringLogAmp_periodic,
        scatteringPhase_periodic]
    linarith
  have hIBP : ∫ q in (0 : ℝ)..(2 * Real.pi), σ q * deriv η q =
      -∫ q in (0 : ℝ)..(2 * Real.pi), η q * deriv σ q := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := σ) (u' := deriv σ) (v := η) (v' := deriv η)
      (fun q _ ↦ (hσ_cd.differentiable (by simp) q).hasDerivAt)
      (fun q _ ↦ (hη_cd.differentiable (by simp) q).hasDerivAt)
      (hσ'.intervalIntegrable 0 (2 * Real.pi))
      (hη'.intervalIntegrable 0 (2 * Real.pi))
    have hη0 : η 0 = 0 := scatteringPhase_zero hv
    have hη2π : η (2 * Real.pi) = 0 := by
      dsimp only [η]
      rw [show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, scatteringPhase_periodic,
        scatteringPhase_zero hv]
    rw [hη2π, hη0, mul_zero, mul_zero, sub_self, zero_sub] at h
    rw [h]
    refine neg_inj.mpr (intervalIntegral.integral_congr fun q _ ↦ by ring)
  have hsym : ∀ q : ℝ, η (2 * Real.pi - q) * deriv σ (2 * Real.pi - q) = η q * deriv σ q := by
    intro q
    have hη_sym : η (2 * Real.pi - q) = -η q := by
      dsimp only [η]
      rw [show 2 * Real.pi - q = (-q) + 2 * Real.pi by ring, scatteringPhase_periodic,
        scatteringPhase_neg hv]
    have hσ_eq : (fun t : ℝ ↦ σ (2 * Real.pi - t)) = σ := funext fun t ↦ by
      dsimp only [σ]
      rw [show 2 * Real.pi - t = (-t) + 2 * Real.pi by ring, scatteringLogAmp_periodic,
        scatteringLogAmp_neg hv]
    have hd1 : HasDerivAt (fun t : ℝ ↦ σ (2 * Real.pi - t)) (deriv σ q) q := by
      simpa only [hσ_eq] using (hσ_cd.differentiable (by simp) q).hasDerivAt
    have hd2 : HasDerivAt (fun t : ℝ ↦ σ (2 * Real.pi - t)) (-deriv σ (2 * Real.pi - q)) q := by
      have hlin : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi - t) (-1 : ℝ) q := by
        simpa using (hasDerivAt_id' q).const_sub (2 * Real.pi)
      have hcomp := (hσ_cd.differentiable (by simp) (2 * Real.pi - q)).hasDerivAt.comp q hlin
      simpa only [Function.comp_def, mul_neg, mul_one] using hcomp
    have hσ'_sym : deriv σ (2 * Real.pi - q) = -deriv σ q := by linarith [hd1.unique hd2]
    rw [hη_sym, hσ'_sym]; ring
  have hfold : ∫ q in (0 : ℝ)..(2 * Real.pi), η q * deriv σ q =
      2 * ∫ k in (0 : ℝ)..Real.pi, η k * deriv σ k := by
    have hi1 : IntervalIntegrable (fun q ↦ η q * deriv σ q) volume 0 Real.pi :=
      (hη_cont.mul hσ').intervalIntegrable 0 Real.pi
    have hi2 : IntervalIntegrable (fun q ↦ η q * deriv σ q) volume Real.pi (2 * Real.pi) :=
      (hη_cont.mul hσ').intervalIntegrable Real.pi (2 * Real.pi)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have h2nd : ∫ q in Real.pi..(2 * Real.pi), η q * deriv σ q =
        ∫ q in (0 : ℝ)..Real.pi, η q * deriv σ q := by
      have hsub := intervalIntegral.integral_comp_sub_left (fun q ↦ η q * deriv σ q) (2 * Real.pi)
        (a := Real.pi) (b := 2 * Real.pi)
      have hcongr : ∫ q in Real.pi..(2 * Real.pi), η (2 * Real.pi - q) * deriv σ (2 * Real.pi - q) =
          ∫ q in Real.pi..(2 * Real.pi), η q * deriv σ q :=
        intervalIntegral.integral_congr fun q _ ↦ hsym q
      rw [show 2 * Real.pi - 2 * Real.pi = (0 : ℝ) by ring,
        show 2 * Real.pi - Real.pi = Real.pi by ring, hcongr] at hsub
      exact hsub
    rw [h2nd, two_mul]
  have hRe_eq : ∫ q in (0 : ℝ)..(2 * Real.pi), gRe q =
      4 * ∫ k in (0 : ℝ)..Real.pi, η k * deriv σ k := by
    have h1 : IntervalIntegrable (fun q ↦ -(σ q * deriv η q)) volume 0 (2 * Real.pi) :=
      (hσ_cont.mul hη').neg.intervalIntegrable 0 (2 * Real.pi)
    have h2 : IntervalIntegrable (fun q ↦ η q * deriv σ q) volume 0 (2 * Real.pi) :=
      (hη_cont.mul hσ').intervalIntegrable 0 (2 * Real.pi)
    change ∫ q in (0 : ℝ)..(2 * Real.pi), (-(σ q * deriv η q) + η q * deriv σ q) = _
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_neg, hIBP, neg_neg, hfold]
    ring
  have hInt_C : ∫ q in (0 : ℝ)..(2 * Real.pi), ((gRe q : ℂ) + Complex.I * (gIm q : ℂ)) =
      (((4 * ∫ k in (0 : ℝ)..Real.pi, η k * deriv σ k : ℝ) : ℂ)) := by
    have hiRe : IntervalIntegrable (fun q ↦ (gRe q : ℂ)) volume 0 (2 * Real.pi) :=
      (Complex.continuous_ofReal.comp hgRe_cont).intervalIntegrable 0 (2 * Real.pi)
    have hiIm : IntervalIntegrable (fun q ↦ Complex.I * (gIm q : ℂ)) volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Complex.continuous_ofReal.comp hgIm_cont)).intervalIntegrable
        0 (2 * Real.pi)
    rw [intervalIntegral.integral_add hiRe hiIm, intervalIntegral.integral_const_mul]
    have hofRe := Complex.ofRealCLM.intervalIntegral_comp_comm
      (hgRe_cont.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    have hofIm := Complex.ofRealCLM.intervalIntegral_comp_comm
      (hgIm_cont.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    change (∫ q in (0 : ℝ)..(2 * Real.pi), Complex.ofRealCLM (gRe q)) +
        Complex.I * (∫ q in (0 : ℝ)..(2 * Real.pi), Complex.ofRealCLM (gIm q)) = _
    rw [hofRe, hofIm]
    simp only [Complex.ofRealCLM_apply, hIm_zero, Complex.ofReal_zero, mul_zero, add_zero, hRe_eq]
  rw [jostContourTerm_def, hcircle, hInt_C]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi, Complex.I_ne_zero]
  ring

/-- Proportionality between the spectral-phase integral constraint Eq. (4.1) and the real
Jost contour constraint Eq. (4.2):
$\mathrm{LHS}(\text{EQ}) = -\frac{\pi}{2}\bigl(\ln \hat{F}(1) + \ln \hat{F}(-1) +
\mathrm{Re}(\mathrm{jostContourTerm})\bigr)$, with $\mathrm{Im}(\mathrm{jostContourTerm}) = 0$. -/
theorem spectralConstraint_eq_neg_pi_div_two_mul_jost {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) :
    (∫ lam in (0 : ℝ)..4,
        spectralPhase v J lam * (lam - 2) / (lam * (lam - 4))) +
      (1 / Real.pi) * ∫ lam₁ in (0 : ℝ)..4,
        spectralPhase v J lam₁ * spectralPhaseDerivPV v J lam₁ =
      -(Real.pi / 2) * (Real.log ((jostPoly v J).eval 1) + Real.log ((jostPoly v J).eval (-1)) +
        (jostContourTerm v J).re) := by
  obtain ⟨_, hI0, hI4⟩ := integrableOn_spectralPhase_div_endpoints hv
  have hsum_ep : spectralPV v J 0 + spectralPV v J 4 =
      2 * ∫ lam in (0 : ℝ)..4, spectralPhase v J lam * (lam - 2) / (lam * (lam - 4)) := by
    rw [spectralPV_zero_eq hv, spectralPV_four_eq hv, ← intervalIntegral.integral_add hI0 hI4,
      ← intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num)]
    refine integral_congr_ae ?_
    have hae : ∀ᵐ lam : ℝ ∂volume, lam ∈ ({(0 : ℝ), 4} : Set ℝ)ᶜ :=
      compl_mem_ae_iff.mpr (((Set.finite_singleton (4 : ℝ)).insert 0).measure_zero volume)
    refine ae_restrict_of_ae (hae.mono fun lam hlam ↦ ?_)
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hlam
    have h4 : lam - 4 ≠ 0 := sub_ne_zero.mpr hlam.2
    dsimp only; field_simp [hlam.1, h4]; ring
  have h1 : ∫ lam in (0 : ℝ)..4, spectralPhase v J lam * (lam - 2) / (lam * (lam - 4)) =
      -(Real.pi / 2) * (Real.log ((jostPoly v J).eval 1) +
        Real.log ((jostPoly v J).eval (-1))) := by
    rw [spectralPV_zero_eq_neg_pi_log hv, spectralPV_four_eq_neg_pi_log hv] at hsum_ep
    linarith
  have hPV := integral_spectralPhase_mul_deriv_PV_eq hv
  have hjost := jostContourTerm_eq_integral_scatteringPhase_mul_deriv_logAmp hv
  have hre : (jostContourTerm v J).re = (2 / Real.pi) *
      ∫ k in (0 : ℝ)..Real.pi, scatteringPhase v J k * deriv (scatteringLogAmp v J) k := by
    rw [hjost, Complex.ofReal_re]
  have h2 : (1 / Real.pi) * ∫ lam₁ in (0 : ℝ)..4,
        spectralPhase v J lam₁ * spectralPhaseDerivPV v J lam₁ =
      -(Real.pi / 2) * (jostContourTerm v J).re := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hPV' := congrArg (· * Real.pi) hPV
    rw [hre]
    field_simp [hpi] at hPV' ⊢
    linarith
  linarith

/-- Equivalence between the spectral-phase integral constraint Eq. (4.1) and the Jost contour
constraint Eq. (4.2). -/
theorem spectralConstraint_iff_jostConstraint {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) :
    ((∫ lam in (0 : ℝ)..4,
        spectralPhase v J lam * (lam - 2) / (lam * (lam - 4))) +
      (1 / Real.pi) * ∫ lam₁ in (0 : ℝ)..4,
        spectralPhase v J lam₁ * spectralPhaseDerivPV v J lam₁ = 0) ↔
      ((Real.log ((jostPoly v J).eval 1) : ℂ) + (Real.log ((jostPoly v J).eval (-1)) : ℂ) +
        jostContourTerm v J = 0) := by
  rw [spectralConstraint_eq_neg_pi_div_two_mul_jost hv]
  have hjost := jostContourTerm_eq_integral_scatteringPhase_mul_deriv_logAmp hv
  have him : (jostContourTerm v J).im = 0 := by rw [hjost, Complex.ofReal_im]
  have hpi : -(Real.pi / 2) ≠ 0 := by linarith [Real.pi_pos]
  constructor
  · intro h
    have hre0 : Real.log ((jostPoly v J).eval 1) + Real.log ((jostPoly v J).eval (-1)) +
        (jostContourTerm v J).re = 0 := (mul_eq_zero.mp h).resolve_left hpi
    apply Complex.ext
    · simpa using hre0
    · simpa using him
  · intro h
    have hre0 := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre0
    rw [hre0, mul_zero]

/-- **Main Jost-function contour constraint (Eq. (4.2))** for every admissible compactly
supported half-line potential $(v, J)$:
$\ln \hat{F}(1) + \ln \hat{F}(-1) + \frac{1}{2\pi\mathrm{i}}\oint_{|z|=1}
\ln[\hat{F}(z^{-1})]\frac{\hat{F}'(z)}{\hat{F}(z)}\,\mathrm{d}z = 0$. -/
theorem jostPoly_log_contour_constraint {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) :
    (Real.log ((jostPoly v J).eval 1) : ℂ) + (Real.log ((jostPoly v J).eval (-1)) : ℂ) +
      jostContourTerm v J = 0 :=
  (spectralConstraint_iff_jostConstraint hv).mp (spectralPhase_integral_constraint hv)

private lemma jostLog_eq_complexLog_of_re_pos {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J)
    (hre : ∀ z : ℂ, ‖z‖ = 1 → 0 < (Polynomial.aeval z (jostPoly v J)).re)
    {z : ℂ} (hz : ‖z‖ = 1) :
    jostLog v J z = Complex.log (Polynomial.aeval z (jostPoly v J)) := by
  let F : ℂ → ℂ := fun w ↦ Polynomial.aeval w (jostPoly v J)
  let F' : ℂ → ℂ := fun w ↦ Polynomial.aeval w (Polynomial.derivative (jostPoly v J))
  let d : ℝ → ℂ := fun q ↦ jostLog v J (Complex.exp (Complex.I * (q : ℂ))) -
    Complex.log (F (Complex.exp (Complex.I * (q : ℂ))))
  have hF_deriv : ∀ w : ℂ, HasDerivAt F (F' w) w := fun w ↦ by
    have heq : F = fun t : ℂ ↦ ((jostPoly v J).map (algebraMap ℝ ℂ)).eval t :=
      funext fun t ↦ (Polynomial.eval_map (algebraMap ℝ ℂ) t).symm
    have heq' : F' w = ((jostPoly v J).map (algebraMap ℝ ℂ)).derivative.eval w := by
      dsimp only [F']
      rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.aeval_def]
    rw [heq, heq']
    exact Polynomial.hasDerivAt _ w
  have hd_zero : ∀ q : ℝ, HasDerivAt d 0 q := fun q ↦ by
    let w := Complex.exp (Complex.I * (q : ℂ))
    have hw_norm : ‖w‖ = 1 := by dsimp [w]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hw_re : 0 < (F w).re := hre w hw_norm
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) (Complex.I * w) q := by
      have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I q := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := q)).const_mul Complex.I
      exact h1.cexp.congr_deriv (by dsimp [w]; ring)
    have hd1 : HasDerivAt (fun t : ℝ ↦ jostLog v J (Complex.exp (Complex.I * (t : ℂ))))
        ((Complex.I * w) * (F' w / F w)) q := by
      simpa only [Function.comp_def, smul_eq_mul] using
        (hasDerivAt_jostLog hv hw_norm.le).scomp q hexp
    have hd2 : HasDerivAt (fun t : ℝ ↦ Complex.log (F (Complex.exp (Complex.I * (t : ℂ)))))
        ((F w)⁻¹ * ((Complex.I * w) * F' w)) q := by
      have hFw : HasDerivAt (fun t : ℝ ↦ F (Complex.exp (Complex.I * (t : ℂ))))
          ((Complex.I * w) * F' w) q := by
        simpa only [Function.comp_def, smul_eq_mul] using (hF_deriv w).scomp q hexp
      exact (Complex.hasDerivAt_log (Or.inl hw_re)).comp q hFw
    refine (hd1.sub hd2).congr_deriv ?_
    ring
  have hd_const : ∀ q : ℝ, d q = d 0 := fun q ↦ by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd_zero t)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℂ)) volume 0 q)
    simp only [intervalIntegral.integral_zero] at hFTC
    exact (sub_eq_zero.mp hFTC.symm)
  have hd0 : d 0 = 0 := by
    dsimp only [d, F]
    rw [show Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) = (1 : ℂ) by simp]
    have hlog1 := jostLog_ofReal_eq_log hv (by norm_num : |(1 : ℝ)| ≤ 1)
    have haeval1 : Polynomial.aeval ((1 : ℝ) : ℂ) (jostPoly v J) =
        (((jostPoly v J).eval 1 : ℝ) : ℂ) := by
      rw [show ((1 : ℝ) : ℂ) = algebraMap ℝ ℂ 1 from rfl,
        Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, Complex.coe_algebraMap]
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp, hlog1.2, haeval1,
      Complex.ofReal_log hlog1.1.le, sub_self]
  have hz_eq : Complex.exp (Complex.I * (Complex.arg z : ℂ)) = z := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul, mul_comm (Complex.arg z : ℂ) Complex.I] at h
    exact h
  have harg := hd_const (Complex.arg z)
  rw [hd0] at harg
  dsimp only [d, F] at harg
  rw [hz_eq] at harg
  exact sub_eq_zero.mp harg

/-- Specialization of Eq. (4.2) to `Complex.log` whenever $\mathrm{Re}\,\hat{F}(z) > 0$ on
the unit circle $|z| = 1$. -/
theorem jostPoly_complexLog_contour_constraint {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J)
    (hre : ∀ z : ℂ, ‖z‖ = 1 → 0 < (Polynomial.aeval z (jostPoly v J)).re) :
    Complex.log (((jostPoly v J).eval 1 : ℝ) : ℂ) +
        Complex.log (((jostPoly v J).eval (-1) : ℝ) : ℂ) +
      (∮ z in C(0, 1), Complex.log (Polynomial.aeval z⁻¹ (jostPoly v J)) *
        (Polynomial.aeval z (Polynomial.derivative (jostPoly v J)) /
          Polynomial.aeval z (jostPoly v J))) / (2 * Real.pi * Complex.I) = 0 := by
  have h1 : 0 < (jostPoly v J).eval 1 :=
    (jostLog_ofReal_eq_log hv (by norm_num : |(1 : ℝ)| ≤ 1)).1
  have hm1 : 0 < (jostPoly v J).eval (-1) :=
    (jostLog_ofReal_eq_log hv (by norm_num : |(-1 : ℝ)| ≤ 1)).1
  have hcircle : (∮ z in C(0, 1), Complex.log (Polynomial.aeval z⁻¹ (jostPoly v J)) *
      (Polynomial.aeval z (Polynomial.derivative (jostPoly v J)) /
        Polynomial.aeval z (jostPoly v J))) / (2 * Real.pi * Complex.I) =
      jostContourTerm v J := by
    rw [jostContourTerm_def]
    congr 1
    rw [circleIntegral, circleIntegral]
    refine intervalIntegral.integral_congr fun q _ ↦ ?_
    have hz_inv_norm : ‖(circleMap 0 1 q)⁻¹‖ = 1 := by
      simp [circleMap, Complex.norm_exp_ofReal_mul_I]
    rw [jostLog_eq_complexLog_of_re_pos hv hre hz_inv_norm]
  rw [hcircle, ← Complex.ofReal_log h1.le, ← Complex.ofReal_log hm1.le]
  exact jostPoly_log_contour_constraint hv

end Papers.arxiv_1404_4325
