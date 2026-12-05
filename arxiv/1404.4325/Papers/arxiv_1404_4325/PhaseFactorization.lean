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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1404_4325.PrincipalValueCauchy
public import Papers.arxiv_1404_4325.ScatteringPhase

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Smooth Dispersion Factorization of the Scattering Phase and Endpoint Integrability

Smooth $\omega$-factorization of the scattering phase $\eta(q) = \sin q\,\psi(\omega(q))$,
dispersion-weighted phase products $\Phi(\lambda) = \frac{1}{2}\lambda(4 - \lambda)\psi(\lambda)$
and $\Phi_2(\lambda)$, change-of-variables integration on $[0, 4]$ via $\lambda = \omega(q)$,
quadratic vanishing bounds, and endpoint integrability of $\delta(\lambda)/\lambda$ and
$\delta(\lambda)/(\lambda - 4)$, proved under standard Lean axioms.

## Main declarations

- `intervalIntegrable_comp_realDispersion_iff`, `integral_realDispersion_change`:
  change-of-variables $\lambda = \omega(q)$ on $[0, 4]$.
- `jostOmegaFactor`, `contDiff_jostOmegaFactor`, `scatteringPhase_eq_sin_mul`: smooth
  homotopy factorization $\eta(q) = \sin q\,\psi(\omega(q))$.
- `dispersionPhaseProd`, `contDiff_dispersionPhaseProd`,
  `deriv_realDispersion_mul_scatteringPhase`, `dispersionPhaseProd_realDispersion_div_four_sub`:
  smooth product $\Phi(\lambda)$ with $2\sin q \cdot \eta(q) = \Phi(\omega(q))$.
- `dispersionPhaseSqDeriv`, `contDiff_dispersionPhaseSqDeriv`,
  `deriv_realDispersion_mul_scatteringPhase_sq`, `abs_dispersionPhaseSqDeriv_realDispersion_le`:
  smooth derivative function $\Phi_2(\lambda)$ with $(\omega'\eta^2)' = \Phi_2(\omega)$ and
  $O(\sin^2 q)$ bound.
- `integrableOn_spectralPhase_div_endpoints`: endpoint integrability of
  $\delta(\lambda)(\lambda - 2)/(\lambda(\lambda - 4))$, $\delta(\lambda)/\lambda$, and
  $\delta(\lambda)/(\lambda - 4)$ on $[0, 4]$.

## Source correspondence

Corresponds to Section 4 (Eqs. (4.1), (4.12), (4.15), lines 416–610) of
`main.tex` (`arXiv:1404.4325v1`).
-/

public section

noncomputable section

open scoped BigOperators Topology Interval
open Filter MeasureTheory

namespace Papers.arxiv_1404_4325

private lemma sin_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) : 0 < Real.sin x :=
  Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2

/-- Change-of-variables integrability criterion for $\lambda = \omega(q)$ on $[0, 4]$. -/
theorem intervalIntegrable_comp_realDispersion_iff (g : ℝ → ℝ) :
    IntervalIntegrable g volume 0 4 ↔
      IntervalIntegrable (fun q ↦ (2 * Real.sin q) * g (realDispersion q)) volume 0 Real.pi := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num),
    intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le,
    integrableOn_congr_set_ae Ioc_ae_eq_Icc, integrableOn_congr_set_ae Ioc_ae_eq_Icc]
  have hiff := integrableOn_Icc_deriv_smul_iff_of_deriv_nonneg
    (f := realDispersion) (f' := fun q ↦ 2 * Real.sin q) (g := g) (a := 0) (b := Real.pi)
    continuous_realDispersion.continuousOn (fun q _ ↦ hasDerivAt_realDispersion q)
    (fun q hq ↦ by linarith [sin_pos_of_mem_Ioo hq]) Real.pi_pos.le
  rw [realDispersion_zero, realDispersion_pi] at hiff; simpa only [smul_eq_mul] using hiff.symm

/-- Change-of-variables integral formula $\int_0^4 g(\lambda)\,\mathrm{d}\lambda =
\int_0^\pi 2\sin q \cdot g(\omega(q))\,\mathrm{d}q$. -/
theorem integral_realDispersion_change (g : ℝ → ℝ) :
    ∫ lam in (0 : ℝ)..4, g lam =
      ∫ q in (0 : ℝ)..Real.pi, (2 * Real.sin q) * g (realDispersion q) := by
  rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le Real.pi_pos.le,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  have h := integral_Icc_deriv_smul_of_deriv_nonneg
    (f := realDispersion) (f' := fun q ↦ 2 * Real.sin q) (g := g) (a := 0) (b := Real.pi)
    continuous_realDispersion.continuousOn (fun q _ ↦ hasDerivAt_realDispersion q)
    (fun q hq ↦ by linarith [sin_pos_of_mem_Ioo hq]) Real.pi_pos.le
  rw [realDispersion_zero, realDispersion_pi] at h; simpa only [smul_eq_mul] using h.symm

private lemma multiset_prod_pos_le_mem {s : Multiset ℝ} (hs : ∀ x ∈ s, x ∈ Set.Ioc (0 : ℝ) 1) :
    0 < s.prod ∧ s.prod ≤ 1 ∧ ∀ x ∈ s, s.prod ≤ x := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha := hs a (Multiset.mem_cons_self _ _)
    obtain ⟨hp, hle1, hmem⟩ := ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.prod_cons]
    refine ⟨mul_pos ha.1 hp, by nlinarith [ha.1, ha.2, hp, hle1], fun x hx ↦ ?_⟩
    rcases Multiset.mem_cons.mp hx with rfl | hxt
    · exact mul_le_of_le_one_right ha.1.le hle1
    · exact (mul_le_of_le_one_left hp.le ha.2).trans (hmem x hxt)

private def jostOmegaDelta (v : ℕ → ℝ) (J : ℕ) : ℝ :=
  1 / 2 * (((jostPoly v J).map (algebraMap ℝ ℂ)).roots.map
    (fun a ↦ min 1 ((1 - ‖a‖⁻¹) ^ 2))).prod

private lemma jostOmegaDelta_pos {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) :
    0 < jostOmegaDelta v J := by
  have hs : ∀ x ∈ (((jostPoly v J).map (algebraMap ℝ ℂ)).roots.map
      (fun b ↦ min 1 ((1 - ‖b‖⁻¹) ^ 2))), x ∈ Set.Ioc (0 : ℝ) 1 := fun x hx ↦ by
    rcases Multiset.mem_map.mp hx with ⟨b, hb, rfl⟩
    exact ⟨lt_min zero_lt_one (sq_pos_of_pos (sub_pos.mpr
      (inv_lt_one_of_one_lt₀ (one_lt_norm_of_mem_roots_jostPoly hv hb)))), min_le_left _ _⟩
  exact mul_pos (by norm_num) (multiset_prod_pos_le_mem hs).1

private lemma jostOmegaDenom_norm_ge {a : ℂ} (ha : 1 < ‖a‖) {lam₀ : ℝ}
    (hlam₀ : lam₀ ∈ Set.Icc (0 : ℝ) 4) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - ‖a‖⁻¹) ^ 2 ≤
      ‖1 - (t : ℂ) * a⁻¹ * (2 - (lam₀ : ℂ)) + (t : ℂ) ^ 2 * a⁻¹ ^ 2‖ := by
  let θ : ℝ := Real.arccos (1 - lam₀ / 2)
  let e₁ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  let e₂ : ℂ := Complex.exp (-(Complex.I * (θ : ℂ)))
  have hsum : e₁ + e₂ = 2 - (lam₀ : ℂ) := by
    rw [show e₁ + e₂ = 2 * (Real.cos θ : ℂ) by
        dsimp [e₁, e₂]; rw [Complex.ofReal_cos, Complex.cos,
          show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
          show -((θ : ℂ) * Complex.I) = (-((θ : ℂ))) * Complex.I by ring]
        ring,
      Real.cos_arccos (by linarith [hlam₀.2]) (by linarith [hlam₀.1])]
    push_cast; ring
  have hprod_exp : e₁ * e₂ = 1 := by dsimp [e₁, e₂]; rw [← Complex.exp_add]; simp
  have hfac : 1 - (t : ℂ) * a⁻¹ * (2 - (lam₀ : ℂ)) + (t : ℂ) ^ 2 * a⁻¹ ^ 2 =
      (1 - (t : ℂ) * e₁ * a⁻¹) * (1 - (t : ℂ) * e₂ * a⁻¹) := by
    calc 1 - (t : ℂ) * a⁻¹ * (2 - (lam₀ : ℂ)) + (t : ℂ) ^ 2 * a⁻¹ ^ 2
        = 1 - (t : ℂ) * a⁻¹ * (e₁ + e₂) + (t : ℂ) ^ 2 * a⁻¹ ^ 2 * (e₁ * e₂) := by
          rw [hsum, hprod_exp, mul_one]
      _ = (1 - (t : ℂ) * e₁ * a⁻¹) * (1 - (t : ℂ) * e₂ * a⁻¹) := by ring
  have hnorm_fac : ∀ s : ℝ, 1 - ‖a‖⁻¹ ≤
      ‖1 - (t : ℂ) * Complex.exp (Complex.I * (s : ℂ)) * a⁻¹‖ := fun s ↦ by
    have htri := norm_add_le
      (1 - (t : ℂ) * Complex.exp (Complex.I * (s : ℂ)) * a⁻¹)
      ((t : ℂ) * Complex.exp (Complex.I * (s : ℂ)) * a⁻¹)
    rw [sub_add_cancel, norm_one] at htri
    have hbound : ‖(t : ℂ) * Complex.exp (Complex.I * (s : ℂ)) * a⁻¹‖ ≤ ‖a‖⁻¹ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1,
        mul_comm Complex.I (s : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one, norm_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (by linarith)) ht.2
    linarith
  have hnn : 0 ≤ 1 - ‖a‖⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ ha.le)
  rw [hfac, norm_mul, show e₂ = Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) by
    dsimp [e₂]; push_cast; ring_nf, sq]
  exact mul_le_mul (hnorm_fac θ) (hnorm_fac (-θ)) hnn (norm_nonneg _)

private lemma jostOmegaDenom_ne_zero {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J)
    {a : ℂ} (ha : a ∈ ((jostPoly v J).map (algebraMap ℝ ℂ)).roots) {lam t : ℝ}
    (hlam : lam ∈ Set.Ioo (-(jostOmegaDelta v J)) (4 + jostOmegaDelta v J))
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    1 - (t : ℂ) * a⁻¹ * (2 - (lam : ℂ)) + (t : ℂ) ^ 2 * a⁻¹ ^ 2 ≠ 0 := by
  let roots := ((jostPoly v J).map (algebraMap ℝ ℂ)).roots
  let δ := jostOmegaDelta v J; have hδ_pos := jostOmegaDelta_pos hv
  have ha1 := one_lt_norm_of_mem_roots_jostPoly hv ha
  have hs : ∀ x ∈ roots.map (fun b ↦ min 1 ((1 - ‖b‖⁻¹) ^ 2)),
      x ∈ Set.Ioc (0 : ℝ) 1 := fun x hx ↦ by
    rcases Multiset.mem_map.mp hx with ⟨b, hb, rfl⟩
    exact ⟨lt_min zero_lt_one (sq_pos_of_pos (sub_pos.mpr
      (inv_lt_one_of_one_lt₀ (one_lt_norm_of_mem_roots_jostPoly hv hb)))), min_le_left _ _⟩
  have hδ_le : δ ≤ 1 / 2 * (1 - ‖a‖⁻¹) ^ 2 := mul_le_mul_of_nonneg_left
    (((multiset_prod_pos_le_mem hs).2.2 _ (Multiset.mem_map.mpr ⟨a, ha, rfl⟩)).trans
      (min_le_right _ _)) (by norm_num)
  let lam₀ : ℝ := max 0 (min 4 lam)
  have hlam₀ : lam₀ ∈ Set.Icc (0 : ℝ) 4 := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hdist : |lam - lam₀| < δ := by
    rcases le_total lam 0 with h0 | h0
    · rw [show lam₀ = 0 from max_eq_left (min_le_of_right_le h0), sub_zero, abs_of_nonpos h0]
      linarith [hlam.1]
    · rcases le_total lam 4 with h4 | h4
      · rw [show lam₀ = lam by dsimp [lam₀]; rw [min_eq_right h4, max_eq_right h0],
          sub_self, abs_zero]; exact hδ_pos
      · rw [show lam₀ = 4 by dsimp [lam₀]; rw [min_eq_left h4, max_eq_right (by norm_num)],
          abs_of_nonneg (by linarith)]; linarith [hlam.2]
  have hlt_δ : ‖(t : ℂ) * a⁻¹ * ((lam : ℂ) - (lam₀ : ℂ))‖ < δ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, norm_inv,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h1 : t * ‖a‖⁻¹ ≤ 1 := by
      nlinarith [ht.1, ht.2, inv_nonneg.mpr (by linarith : 0 ≤ ‖a‖), inv_le_one_of_one_le₀ ha1.le]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans_lt hdist
  have hbase := jostOmegaDenom_norm_ge ha1 hlam₀ ht
  intro h0
  have hnorm0 : ‖1 - (t : ℂ) * a⁻¹ * (2 - (lam₀ : ℂ)) + (t : ℂ) ^ 2 * a⁻¹ ^ 2‖ =
      ‖(t : ℂ) * a⁻¹ * ((lam : ℂ) - (lam₀ : ℂ))‖ := by
    rw [show 1 - (t : ℂ) * a⁻¹ * (2 - (lam : ℂ)) + (t : ℂ) ^ 2 * a⁻¹ ^ 2 =
      (1 - (t : ℂ) * a⁻¹ * (2 - (lam₀ : ℂ)) + (t : ℂ) ^ 2 * a⁻¹ ^ 2) +
        (t : ℂ) * a⁻¹ * ((lam : ℂ) - (lam₀ : ℂ)) by ring] at h0
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
  have hpos_sq : 0 < (1 - ‖a‖⁻¹) ^ 2 := sq_pos_of_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ ha1))
  linarith

/-- Smooth $\omega$-factor $\psi(\lambda)$ such that $\eta(q) = \sin(q)\,\psi(\omega(q))$ on
$\mathbb{R}$ when `IsAdmissiblePotential v J`. -/
def jostOmegaFactor (v : ℕ → ℝ) (J : ℕ) (lam : ℝ) : ℝ := by
  classical
  exact if _ : IsAdmissiblePotential v J then
    let roots := ((jostPoly v J).map (algebraMap ℝ ℂ)).roots
    let δ := jostOmegaDelta v J
    let χ := Real.smoothTransition ((lam + δ / 2) / (δ / 2)) *
      Real.smoothTransition ((4 + δ / 2 - lam) / (δ / 2))
    χ * (roots.map fun a ↦ ∫ t in (0 : ℝ)..1,
      (a⁻¹ / (1 - (t : ℂ) * a⁻¹ * (2 - (lam : ℂ)) + (t : ℂ) ^ 2 * a⁻¹ ^ 2)).re).sum
  else 0

private lemma contDiffOn_multiset_sum {f : ℂ → ℝ → ℝ} {s : Multiset ℂ} {U : Set ℝ}
    (hs : ∀ a ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (f a) U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ (s.map fun a ↦ f a x).sum) U := by
  induction s using Multiset.induction_on with
  | empty => simpa using contDiffOn_const
  | cons a t ih =>
    simpa only [Multiset.map_cons, Multiset.sum_cons] using
      (hs a (Multiset.mem_cons_self _ _)).add (ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb))

/-- Smoothness ($C^\infty$) of `jostOmegaFactor v J` on all of $\mathbb{R}$. -/
theorem contDiff_jostOmegaFactor (v : ℕ → ℝ) (J : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (jostOmegaFactor v J) := by
  classical
  by_cases hv : IsAdmissiblePotential v J
  · let roots := ((jostPoly v J).map (algebraMap ℝ ℂ)).roots
    let δ := jostOmegaDelta v J; have hδ_pos := jostOmegaDelta_pos hv
    let χ : ℝ → ℝ := fun lam ↦ Real.smoothTransition ((lam + δ / 2) / (δ / 2)) *
      Real.smoothTransition ((4 + δ / 2 - lam) / (δ / 2))
    have hχ : ContDiff ℝ (⊤ : ℕ∞) χ :=
      (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)).mul
        (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
    let S : ℝ → ℝ := fun lam ↦ (roots.map fun a ↦ ∫ t in (0 : ℝ)..1,
      (a⁻¹ / (1 - (t : ℂ) * a⁻¹ * (2 - (lam : ℂ)) + (t : ℂ) ^ 2 * a⁻¹ ^ 2)).re).sum
    have hS : ContDiffOn ℝ (⊤ : ℕ∞) S (Set.Ioo (-δ) (4 + δ)) := by
      refine contDiffOn_multiset_sum fun a ha ↦ ?_
      let D : ℝ × ℝ → ℂ := fun p ↦
        1 - (p.2 : ℂ) * a⁻¹ * (2 - (p.1 : ℂ)) + (p.2 : ℂ) ^ 2 * a⁻¹ ^ 2
      have hc1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ (p.1 : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp contDiff_fst
      have hc2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ (p.2 : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp contDiff_snd
      have hD : ContDiff ℝ (⊤ : ℕ∞) D :=
        ((contDiff_const.sub ((hc2.mul contDiff_const).mul (contDiff_const.sub hc1))).add
          ((hc2.pow 2).mul contDiff_const))
      have hF : ContDiffOn ℝ (⊤ : ℕ∞) (fun p ↦ (a⁻¹ * (D p)⁻¹).re) (D ⁻¹' {0}ᶜ) :=
        Complex.reCLM.contDiff.comp_contDiffOn
          (contDiffOn_const.mul (hD.contDiffOn.inv fun _ hp ↦ hp))
      refine (TauCeti.contDiffOn_integral_smul_of_contDiffOn
        (g := fun _ : unitInterval ↦ (1 : ℝ)) (ι := (Subtype.val : unitInterval → ℝ))
        (integrable_const (1 : ℝ) : Integrable _ (volume : Measure unitInterval))
        continuous_subtype_val (isOpen_compl_singleton.preimage hD.continuous)
        hF fun lam hlam t ↦ jostOmegaDenom_ne_zero hv ha hlam t.2).congr fun lam _ ↦ ?_
      simp only [one_smul, TauCeti.intervalIntegral_eq_integral_unitInterval, div_eq_mul_inv]; rfl
    have hfun : jostOmegaFactor v J = fun lam ↦ χ lam * S lam := by
      ext lam; rw [jostOmegaFactor, dite_eq_left_iff.mpr fun h ↦ absurd hv h]
    rw [hfun, contDiff_iff_contDiffAt]; intro lam₀
    rcases lt_or_ge lam₀ (-δ / 2) with hlt | hge
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Iio.mem_nhds hlt] with lam hlam
      have h0 : Real.smoothTransition ((lam + δ / 2) / (δ / 2)) = 0 :=
        Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith [Set.mem_Iio.mp hlam]) (by positivity))
      dsimp only [χ]; rw [h0, zero_mul, zero_mul]
    · rcases lt_or_ge (4 + δ / 2) lam₀ with hgt | hle
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with lam hlam
        have h0 : Real.smoothTransition ((4 + δ / 2 - lam) / (δ / 2)) = 0 :=
          Real.smoothTransition.zero_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (by linarith [Set.mem_Ioi.mp hlam]) (by positivity))
        dsimp only [χ]; rw [h0, mul_zero, zero_mul]
      · exact (hχ.contDiffOn.mul hS).contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
  · have hfun : jostOmegaFactor v J = fun _ ↦ 0 := by
      ext lam; rw [jostOmegaFactor, dite_eq_right_iff.mpr fun h ↦ absurd h hv]
    rw [hfun]; exact contDiff_const

private lemma one_sub_ofReal_mul_re_pos {w : ℂ} (hw : ‖w‖ < 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < (1 - (t : ℂ) * w).re := by
  have htw : ‖(t : ℂ) * w‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hw
  have := Complex.re_le_norm ((t : ℂ) * w)
  simp only [Complex.sub_re, Complex.one_re]; linarith

private lemma log_one_sub_eq_integral {w : ℂ} (hw : ‖w‖ < 1) :
    Complex.log (1 - w) = ∫ t in (0 : ℝ)..1, -w / (1 - (t : ℂ) * w) := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Complex.log (1 - (s : ℂ) * w)) (-w / (1 - (t : ℂ) * w)) t :=
    fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 - (s : ℂ) * w) (-w) t := by
        simpa only [Complex.ofReal_one, one_mul] using
          ((hasDerivAt_id' t).ofReal_comp.mul_const w).const_sub (1 : ℂ)
      have hcomp := (Complex.hasDerivAt_log (Or.inl (one_sub_ofReal_mul_re_pos hw ht))).scomp t hlin
      refine hcomp.congr_deriv ?_
      rw [smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hint : IntervalIntegrable (fun t : ℝ ↦ -w / (1 - (t : ℂ) * w)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le zero_le_one]; intro t ht
    refine (ContinuousAt.div continuousAt_const (by fun_prop) fun h0 ↦ ?_).continuousWithinAt
    have hre := one_sub_ofReal_mul_re_pos hw ht; rw [h0, Complex.zero_re] at hre; linarith
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, sub_zero,
    Complex.log_one] at hftc
  exact hftc.symm

section PhaseFactorization
variable {v : ℕ → ℝ} {J : ℕ}

/-- Smooth $\omega$-factorization $\eta(q) = \sin(q)\,\psi(\omega(q))$ on all of $\mathbb{R}$. -/
theorem scatteringPhase_eq_sin_mul (hv : IsAdmissiblePotential v J) (q : ℝ) :
    scatteringPhase v J q = Real.sin q * jostOmegaFactor v J (realDispersion q) := by
  classical
  let roots := ((jostPoly v J).map (algebraMap ℝ ℂ)).roots
  let δ := jostOmegaDelta v J; have hδ_pos := jostOmegaDelta_pos hv
  have hω := realDispersion_mem_Icc q
  have hω_Ioo : realDispersion q ∈ Set.Ioo (-δ) (4 + δ) := ⟨by linarith [hω.1], by linarith [hω.2]⟩
  have hχ1 : Real.smoothTransition ((realDispersion q + δ / 2) / (δ / 2)) *
      Real.smoothTransition ((4 + δ / 2 - realDispersion q) / (δ / 2)) = 1 := by
    have h1x : 1 ≤ (realDispersion q + δ / 2) / (δ / 2) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith [hω.1])
    have h2x : 1 ≤ (4 + δ / 2 - realDispersion q) / (δ / 2) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith [hω.2])
    rw [Real.smoothTransition.one_of_one_le h1x, Real.smoothTransition.one_of_one_le h2x, mul_one]
  let z : ℂ := Complex.exp (Complex.I * (q : ℂ))
  have hz_norm : ‖z‖ = 1 := by dsimp [z]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
  have hz_inv : z⁻¹ = starRingEnd ℂ z := (eq_inv_of_mul_eq_one_right
    (by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_norm]; norm_num)).symm
  have hterm : ∀ a ∈ roots, Complex.log (1 - z / a) - Complex.log (1 - z⁻¹ / a) =
      (-2 * Complex.I * (Real.sin q : ℂ)) * ∫ t in (0 : ℝ)..1,
        a⁻¹ / (1 - (t : ℂ) * a⁻¹ * (2 - (realDispersion q : ℂ)) + (t : ℂ) ^ 2 * a⁻¹ ^ 2) := by
    intro a ha; have ha1 := one_lt_norm_of_mem_roots_jostPoly hv ha
    have ha0 : a ≠ 0 := fun h ↦ by rw [h, norm_zero] at ha1; norm_num at ha1
    have hw1 : ‖z / a‖ < 1 := by rw [norm_div, hz_norm]; exact (div_lt_one (by linarith)).mpr ha1
    have hw2 : ‖z⁻¹ / a‖ < 1 := by
      rw [norm_div, norm_inv, hz_norm, inv_one]; exact (div_lt_one (by linarith)).mpr ha1
    rw [log_one_sub_eq_integral hw1, log_one_sub_eq_integral hw2]
    have hint : ∀ w : ℂ, ‖w‖ < 1 →
        IntervalIntegrable (fun t : ℝ ↦ -w / (1 - (t : ℂ) * w)) volume 0 1 := fun w hw ↦ by
      refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le zero_le_one]; intro t ht
      refine (ContinuousAt.div continuousAt_const (by fun_prop) fun h0 ↦ ?_).continuousWithinAt
      have hre := one_sub_ofReal_mul_re_pos hw ht; rw [h0, Complex.zero_re] at hre; linarith
    rw [← intervalIntegral.integral_sub (hint _ hw1) (hint _ hw2),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_; rw [Set.uIcc_of_le zero_le_one] at ht
    have hz_add : z + z⁻¹ = 2 - (realDispersion q : ℂ) := by
      rw [← dispersion_exp_I_mul q, dispersion_def]; change z + z⁻¹ = 2 - (2 - z - z⁻¹); ring
    have hz_sub : z⁻¹ - z = -2 * Complex.I * (Real.sin q : ℂ) := by
      have hs : (Real.sin q : ℂ) = (z - z⁻¹) / (2 * Complex.I) := by
        rw [Complex.ofReal_sin, Complex.sin,
          show -(q : ℂ) * Complex.I = -(Complex.I * (q : ℂ)) by ring, Complex.exp_neg,
          show (q : ℂ) * Complex.I = Complex.I * (q : ℂ) by ring]
        change (z⁻¹ - z) * Complex.I / 2 = (z - z⁻¹) / (2 * Complex.I)
        field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
      rw [hs]; field_simp [Complex.I_ne_zero]; ring
    have hd1 : 1 - (t : ℂ) * (z / a) ≠ 0 := fun h0 ↦ by
      have hre := one_sub_ofReal_mul_re_pos hw1 ht; rw [h0, Complex.zero_re] at hre; linarith
    have hd2 : 1 - (t : ℂ) * (z⁻¹ / a) ≠ 0 := fun h0 ↦ by
      have hre := one_sub_ofReal_mul_re_pos hw2 ht; rw [h0, Complex.zero_re] at hre; linarith
    have hprod_d : (1 - (t : ℂ) * (z / a)) * (1 - (t : ℂ) * (z⁻¹ / a)) =
        1 - (t : ℂ) * a⁻¹ * (2 - (realDispersion q : ℂ)) + (t : ℂ) ^ 2 * a⁻¹ ^ 2 := by
      have h1 : z / a + z⁻¹ / a = a⁻¹ * (2 - (realDispersion q : ℂ)) := by
        rw [← add_div, hz_add, div_eq_mul_inv, mul_comm]
      have h2 : (z / a) * (z⁻¹ / a) = a⁻¹ ^ 2 := by field_simp [hz_ne, ha0]
      linear_combination -(t : ℂ) * h1 + (t : ℂ) ^ 2 * h2
    have hnum_d : -(z / a) * (1 - (t : ℂ) * (z⁻¹ / a)) + (z⁻¹ / a) * (1 - (t : ℂ) * (z / a)) =
        (-2 * Complex.I * (Real.sin q : ℂ)) * a⁻¹ := by
      rw [show -(z / a) * (1 - (t : ℂ) * (z⁻¹ / a)) + (z⁻¹ / a) * (1 - (t : ℂ) * (z / a)) =
        (z⁻¹ - z) * a⁻¹ by simp only [div_eq_mul_inv]; ring, hz_sub]
    rw [div_sub_div _ _ hd1 hd2, hprod_d,
      show -(z / a) * (1 - (t : ℂ) * (z⁻¹ / a)) - (1 - (t : ℂ) * (z / a)) * -(z⁻¹ / a) =
        -(z / a) * (1 - (t : ℂ) * (z⁻¹ / a)) + (z⁻¹ / a) * (1 - (t : ℂ) * (z / a)) by ring,
      hnum_d]; ring
  have hlog_sub : jostLog v J z - jostLog v J z⁻¹ =
      (-2 * Complex.I) * (scatteringPhase v J q : ℂ) := by
    rw [hz_inv, jostLog_star hv (by rw [hz_norm]), scatteringPhase_def]
    have hre_im : jostLog v J z - starRingEnd ℂ (jostLog v J z) =
        2 * Complex.I * ((jostLog v J z).im : ℂ) := by
      apply Complex.ext
      · simp
      · simp [Complex.sub_im, Complex.conj_im]; ring
    rw [hre_im]; push_cast; ring
  have hgen : ∀ s : Multiset ℂ, (∀ a ∈ s, a ∈ roots) →
      (s.map fun a ↦ Complex.log (1 - z / a)).sum -
        (s.map fun a ↦ Complex.log (1 - z⁻¹ / a)).sum =
      (-2 * Complex.I * (Real.sin q : ℂ)) * (s.map fun a ↦ ∫ t in (0 : ℝ)..1,
        a⁻¹ / (1 - (t : ℂ) * a⁻¹ * (2 - (realDispersion q : ℂ)) +
          (t : ℂ) ^ 2 * a⁻¹ ^ 2)).sum := fun s hs ↦ by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      have ih' := ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)
      have ha := hterm a (hs a (Multiset.mem_cons_self _ _))
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons,
        Multiset.map_cons, Multiset.sum_cons]
      linear_combination ha + ih'
  have hsum : jostLog v J z - jostLog v J z⁻¹ =
      (-2 * Complex.I * (Real.sin q : ℂ)) * (roots.map fun a ↦ ∫ t in (0 : ℝ)..1,
        a⁻¹ / (1 - (t : ℂ) * a⁻¹ * (2 - (realDispersion q : ℂ)) +
          (t : ℂ) ^ 2 * a⁻¹ ^ 2)).sum := by
    simp only [jostLog_def]; exact hgen roots fun _ h ↦ h
  rw [hlog_sub] at hsum
  have hneI : (-2 * Complex.I : ℂ) ≠ 0 := by norm_num [Complex.I_ne_zero]
  have hmul : (scatteringPhase v J q : ℂ) =
      (Real.sin q : ℂ) * (roots.map fun a ↦ ∫ t in (0 : ℝ)..1,
        a⁻¹ / (1 - (t : ℂ) * a⁻¹ * (2 - (realDispersion q : ℂ)) +
          (t : ℂ) ^ 2 * a⁻¹ ^ 2)).sum :=
    mul_left_cancel₀ hneI (by rw [hsum]; ring)
  have hre := congrArg Complex.re hmul
  rw [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hre
  have hre_sum : ∀ s : Multiset ℂ, (∀ a ∈ s, a ∈ roots) →
      (s.map fun a ↦ ∫ t in (0 : ℝ)..1,
        a⁻¹ / (1 - (t : ℂ) * a⁻¹ * (2 - (realDispersion q : ℂ)) +
          (t : ℂ) ^ 2 * a⁻¹ ^ 2)).sum.re =
      (s.map fun a ↦ ∫ t in (0 : ℝ)..1,
        (a⁻¹ / (1 - (t : ℂ) * a⁻¹ * (2 - (realDispersion q : ℂ)) +
          (t : ℂ) ^ 2 * a⁻¹ ^ 2)).re).sum := fun s hs ↦ by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      have hint : IntervalIntegrable (fun t : ℝ ↦
          a⁻¹ / (1 - (t : ℂ) * a⁻¹ * (2 - (realDispersion q : ℂ)) + (t : ℂ) ^ 2 * a⁻¹ ^ 2))
          volume 0 1 := by
        refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le zero_le_one]; intro t ht
        have hcont_den : Continuous fun t : ℝ ↦
            1 - (t : ℂ) * a⁻¹ * (2 - (realDispersion q : ℂ)) + (t : ℂ) ^ 2 * a⁻¹ ^ 2 := by
          fun_prop
        have hne_den := jostOmegaDenom_ne_zero hv (hs a (Multiset.mem_cons_self _ _)) hω_Ioo ht
        exact (continuousAt_const.div hcont_den.continuousAt hne_den).continuousWithinAt
      rw [Multiset.map_cons, Multiset.sum_cons, Complex.add_re,
        ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb), Multiset.map_cons, Multiset.sum_cons,
        ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint]; rfl
  rw [hre_sum roots fun _ h ↦ h] at hre
  rw [hre, jostOmegaFactor, dite_eq_left_iff.mpr fun h ↦ absurd hv h]; dsimp only
  rw [hχ1, one_mul]

/-- Smooth dispersion-weighted phase function
$\Phi(\lambda) = \frac{1}{2}\lambda(4 - \lambda)\psi(\lambda)$. -/
def dispersionPhaseProd (v : ℕ → ℝ) (J : ℕ) (lam : ℝ) : ℝ :=
  (1 / 2) * lam * (4 - lam) * jostOmegaFactor v J lam

/-- Definitional formula for `dispersionPhaseProd`. -/
theorem dispersionPhaseProd_def (v : ℕ → ℝ) (J : ℕ) :
    dispersionPhaseProd v J = fun lam : ℝ ↦ (1 / 2) * lam * (4 - lam) * jostOmegaFactor v J lam :=
  by rfl

/-- Evaluation formula for `dispersionPhaseProd`. -/
@[simp, grind =]
theorem dispersionPhaseProd_apply (v : ℕ → ℝ) (J : ℕ) (lam : ℝ) :
    dispersionPhaseProd v J lam = (1 / 2) * lam * (4 - lam) * jostOmegaFactor v J lam := by rfl

/-- Smoothness ($C^\infty$) of `dispersionPhaseProd v J`. -/
theorem contDiff_dispersionPhaseProd (v : ℕ → ℝ) (J : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (dispersionPhaseProd v J) := by
  rw [dispersionPhaseProd_def]
  exact (((contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id)).mul
    (contDiff_jostOmegaFactor v J))

theorem dispersionPhaseProd_zero (v : ℕ → ℝ) (J : ℕ) :
    dispersionPhaseProd v J 0 = 0 := by simp [dispersionPhaseProd_apply]

theorem dispersionPhaseProd_four (v : ℕ → ℝ) (J : ℕ) :
    dispersionPhaseProd v J 4 = 0 := by simp [dispersionPhaseProd_apply]

private lemma half_realDispersion_mul_four_sub (q : ℝ) :
    (1 / 2 : ℝ) * realDispersion q * (4 - realDispersion q) = 2 * Real.sin q ^ 2 := by
  rw [realDispersion_def]; linarith [Real.cos_sq_add_sin_sq q]

/-- Exact polynomial identity $2\sin q \cdot \eta(q) = \Phi(\omega(q))$ on $\mathbb{R}$. -/
theorem deriv_realDispersion_mul_scatteringPhase (hv : IsAdmissiblePotential v J) (q : ℝ) :
    2 * Real.sin q * scatteringPhase v J q = dispersionPhaseProd v J (realDispersion q) := by
  rw [scatteringPhase_eq_sin_mul hv q, dispersionPhaseProd_apply,
    show 2 * Real.sin q * (Real.sin q * jostOmegaFactor v J (realDispersion q)) =
      (2 * Real.sin q ^ 2) * jostOmegaFactor v J (realDispersion q) by ring,
    ← half_realDispersion_mul_four_sub q]

/-- Ratio $\Phi(\omega(q)) / (4 - \omega(q)) = \frac{1}{2}\omega(q)\psi(\omega(q))$ for
$q \in [0, \pi)$. -/
theorem dispersionPhaseProd_realDispersion_div_four_sub (v : ℕ → ℝ) (J : ℕ)
    {q : ℝ} (hq : q ∈ Set.Ico 0 Real.pi) :
    dispersionPhaseProd v J (realDispersion q) / (4 - realDispersion q) =
      (1 / 2) * realDispersion q * jostOmegaFactor v J (realDispersion q) := by
  have hlt : realDispersion q < 4 := by
    simpa [realDispersion_pi] using
      strictMonoOn_realDispersion ⟨hq.1, hq.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hq.2
  rw [dispersionPhaseProd_apply]; field_simp [sub_ne_zero.mpr hlt.ne']

/-- Smooth dispersion-weighted phase-squared derivative
$\Phi_2(\lambda) = \frac{3}{2}\lambda(4 - \lambda)(1 - \lambda/2)\psi(\lambda)^2 +
\frac{1}{2}\lambda^2(4 - \lambda)^2\psi(\lambda)\psi'(\lambda)$. -/
def dispersionPhaseSqDeriv (v : ℕ → ℝ) (J : ℕ) (lam : ℝ) : ℝ :=
  (3 / 2) * lam * (4 - lam) * (1 - lam / 2) * jostOmegaFactor v J lam ^ 2 +
    (1 / 2) * lam ^ 2 * (4 - lam) ^ 2 *
      jostOmegaFactor v J lam * deriv (jostOmegaFactor v J) lam

/-- Definitional formula for `dispersionPhaseSqDeriv`. -/
theorem dispersionPhaseSqDeriv_def (v : ℕ → ℝ) (J : ℕ) :
    dispersionPhaseSqDeriv v J = fun lam : ℝ ↦
      (3 / 2) * lam * (4 - lam) * (1 - lam / 2) * jostOmegaFactor v J lam ^ 2 +
        (1 / 2) * lam ^ 2 * (4 - lam) ^ 2 *
          jostOmegaFactor v J lam * deriv (jostOmegaFactor v J) lam := by rfl

/-- Evaluation formula for `dispersionPhaseSqDeriv`. -/
@[simp, grind =]
theorem dispersionPhaseSqDeriv_apply (v : ℕ → ℝ) (J : ℕ) (lam : ℝ) :
    dispersionPhaseSqDeriv v J lam =
      (3 / 2) * lam * (4 - lam) * (1 - lam / 2) * jostOmegaFactor v J lam ^ 2 +
        (1 / 2) * lam ^ 2 * (4 - lam) ^ 2 *
          jostOmegaFactor v J lam * deriv (jostOmegaFactor v J) lam := by rfl

/-- Smoothness ($C^\infty$) of `dispersionPhaseSqDeriv v J`. -/
theorem contDiff_dispersionPhaseSqDeriv (v : ℕ → ℝ) (J : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (dispersionPhaseSqDeriv v J) := by
  have hψ := contDiff_jostOmegaFactor v J
  have hψ' : ContDiff ℝ (⊤ : ℕ∞) (deriv (jostOmegaFactor v J)) := by
    simpa using (ContDiff.iterate_deriv 1 (by simpa using hψ))
  rw [dispersionPhaseSqDeriv_def]
  exact (((((contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id)).mul
    (contDiff_const.sub (contDiff_id.div_const 2))).mul (hψ.pow 2)).add
    (((((contDiff_const.mul (contDiff_id.pow 2)).mul
      ((contDiff_const.sub contDiff_id).pow 2)).mul hψ).mul hψ')))

theorem dispersionPhaseSqDeriv_zero (v : ℕ → ℝ) (J : ℕ) :
    dispersionPhaseSqDeriv v J 0 = 0 := by simp [dispersionPhaseSqDeriv_apply]

theorem dispersionPhaseSqDeriv_four (v : ℕ → ℝ) (J : ℕ) :
    dispersionPhaseSqDeriv v J 4 = 0 := by simp [dispersionPhaseSqDeriv_apply]

/-- Derivative identity $(\omega'\,\eta^2)'(q) = \Phi_2(\omega(q))$ on $\mathbb{R}$. -/
theorem deriv_realDispersion_mul_scatteringPhase_sq (hv : IsAdmissiblePotential v J) (q : ℝ) :
    deriv (fun t ↦ 2 * Real.sin t * scatteringPhase v J t ^ 2) q =
      dispersionPhaseSqDeriv v J (realDispersion q) := by
  have hfun : (fun t ↦ 2 * Real.sin t * scatteringPhase v J t ^ 2) =
      fun t ↦ 2 * Real.sin t ^ 3 * jostOmegaFactor v J (realDispersion t) ^ 2 := by
    ext t; rw [scatteringPhase_eq_sin_mul hv t]; ring
  rw [hfun]
  have hd_sin3 : HasDerivAt (fun t : ℝ ↦ 2 * Real.sin t ^ 3)
      (6 * Real.sin q ^ 2 * Real.cos q) q := by
    convert (((Real.hasDerivAt_sin q).pow 3).const_mul 2) using 1; ring
  have hd_ψ : HasDerivAt (jostOmegaFactor v J) (deriv (jostOmegaFactor v J) (realDispersion q))
      (realDispersion q) := ((contDiff_jostOmegaFactor v J).differentiable (by simp) _).hasDerivAt
  have hd_tot : HasDerivAt (fun t ↦ 2 * Real.sin t ^ 3 * jostOmegaFactor v J (realDispersion t) ^ 2)
      (6 * Real.sin q ^ 2 * Real.cos q * jostOmegaFactor v J (realDispersion q) ^ 2 +
        2 * Real.sin q ^ 3 * (2 * jostOmegaFactor v J (realDispersion q) ^ (2 - 1) *
          (deriv (jostOmegaFactor v J) (realDispersion q) * (2 * Real.sin q)))) q :=
    hd_sin3.mul ((hd_ψ.comp q (hasDerivAt_realDispersion q)).pow 2)
  rw [hd_tot.deriv, dispersionPhaseSqDeriv_apply]
  have hcos : 1 - realDispersion q / 2 = Real.cos q := by rw [realDispersion_def]; ring
  have hfac := half_realDispersion_mul_four_sub q
  have hfac2 : (1 / 2 : ℝ) * realDispersion q ^ 2 * (4 - realDispersion q) ^ 2 =
      8 * Real.sin q ^ 4 := by
    calc (1 / 2 : ℝ) * realDispersion q ^ 2 * (4 - realDispersion q) ^ 2
          = 2 * ((1 / 2 : ℝ) * realDispersion q * (4 - realDispersion q)) ^ 2 := by ring
      _ = 2 * (2 * Real.sin q ^ 2) ^ 2 := by rw [hfac]
      _ = 8 * Real.sin q ^ 4 := by ring
  rw [hcos, show (3 / 2 : ℝ) * realDispersion q * (4 - realDispersion q) =
      6 * Real.sin q ^ 2 by linarith [hfac], hfac2]; ring

/-- Quadratic vanishing bound $|\Phi_2(\omega(q))| \le C \sin^2 q$ on $\mathbb{R}$. -/
theorem abs_dispersionPhaseSqDeriv_realDispersion_le (v : ℕ → ℝ) (J : ℕ) :
    ∃ C : ℝ, ∀ q : ℝ, |dispersionPhaseSqDeriv v J (realDispersion q)| ≤ C * Real.sin q ^ 2 := by
  have hψ := contDiff_jostOmegaFactor v J
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hψ.continuous.continuousOn (s := Set.Icc (0 : ℝ) 4))
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hψ.continuous_deriv (by simp)).continuousOn (s := Set.Icc (0 : ℝ) 4))
  let M₁ := max C₁ 0; let M₂ := max C₂ 0
  refine ⟨6 * M₁ ^ 2 + 8 * M₁ * M₂, fun q ↦ ?_⟩
  have hω := realDispersion_mem_Icc q
  have hb₁ : |jostOmegaFactor v J (realDispersion q)| ≤ M₁ := (hC₁ _ hω).trans (le_max_left _ _)
  have hb₂ : |deriv (jostOmegaFactor v J) (realDispersion q)| ≤ M₂ :=
    (hC₂ _ hω).trans (le_max_left _ _)
  have hfac := half_realDispersion_mul_four_sub q
  have hcos : 1 - realDispersion q / 2 = Real.cos q := by rw [realDispersion_def]; ring
  rw [dispersionPhaseSqDeriv_apply, hcos, show (3 / 2 : ℝ) * realDispersion q *
      (4 - realDispersion q) * Real.cos q * jostOmegaFactor v J (realDispersion q) ^ 2 +
      (1 / 2) * realDispersion q ^ 2 * (4 - realDispersion q) ^ 2 *
        jostOmegaFactor v J (realDispersion q) * deriv (jostOmegaFactor v J) (realDispersion q) =
      Real.sin q ^ 2 * (6 * Real.cos q * jostOmegaFactor v J (realDispersion q) ^ 2 +
        8 * Real.sin q ^ 2 * jostOmegaFactor v J (realDispersion q) *
          deriv (jostOmegaFactor v J) (realDispersion q)) by
      have h1 : (3 / 2 : ℝ) * realDispersion q * (4 - realDispersion q) = 6 * Real.sin q ^ 2 := by
        linarith [hfac]
      have h2 : (1 / 2 : ℝ) * realDispersion q ^ 2 * (4 - realDispersion q) ^ 2 =
          8 * Real.sin q ^ 4 := by
        calc (1 / 2 : ℝ) * realDispersion q ^ 2 * (4 - realDispersion q) ^ 2
              = 2 * ((1 / 2 : ℝ) * realDispersion q * (4 - realDispersion q)) ^ 2 := by ring
          _ = 2 * (2 * Real.sin q ^ 2) ^ 2 := by rw [hfac]
          _ = 8 * Real.sin q ^ 4 := by ring
      rw [h1, h2]; ring, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm (Real.sin q ^ 2)]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hsin2 := Real.sin_sq_le_one q; have hcos1 := Real.abs_cos_le_one q
  have hb1sq : jostOmegaFactor v J (realDispersion q) ^ 2 ≤ M₁ ^ 2 := by nlinarith [abs_le.mp hb₁]
  have hbprod := mul_le_mul hb₁ hb₂ (abs_nonneg _) (le_max_right _ _)
  calc |6 * Real.cos q * jostOmegaFactor v J (realDispersion q) ^ 2 +
        8 * Real.sin q ^ 2 * jostOmegaFactor v J (realDispersion q) *
          deriv (jostOmegaFactor v J) (realDispersion q)|
      ≤ 6 * |Real.cos q| * jostOmegaFactor v J (realDispersion q) ^ 2 +
          8 * Real.sin q ^ 2 * (|jostOmegaFactor v J (realDispersion q)| *
            |deriv (jostOmegaFactor v J) (realDispersion q)|) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_sq]; rfl
        · simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
            abs_of_nonneg (sq_nonneg (Real.sin q)), mul_assoc]; rfl
    _ ≤ 6 * 1 * M₁ ^ 2 + 8 * 1 * (M₁ * M₂) := by gcongr
    _ = 6 * M₁ ^ 2 + 8 * M₁ * M₂ := by ring

private lemma intervalIntegrable_Ioo_congr_continuous {f g : ℝ → ℝ} (hg : Continuous g)
    (hfg : ∀ q ∈ Set.Ioo (0 : ℝ) Real.pi, f q = g q) :
    IntervalIntegrable f volume 0 Real.pi := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le,
    ← integrableOn_congr_set_ae Ioo_ae_eq_Ioc]
  exact (hg.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
    (fun q hq ↦ (hfg q hq).symm) measurableSet_Ioo

/-- Integrability of $\delta(\lambda)(\lambda - 2)/(\lambda(\lambda - 4))$,
$\delta(\lambda)/\lambda$, and $\delta(\lambda)/(\lambda - 4)$ on $[0, 4]$. -/
theorem integrableOn_spectralPhase_div_endpoints (hv : IsAdmissiblePotential v J) :
    IntervalIntegrable (fun lam ↦ spectralPhase v J lam * (lam - 2) / (lam * (lam - 4)))
        volume 0 4 ∧
      IntervalIntegrable (fun lam ↦ spectralPhase v J lam / lam) volume 0 4 ∧
      IntervalIntegrable (fun lam ↦ spectralPhase v J lam / (lam - 4)) volume 0 4 := by
  have hψ := (contDiff_jostOmegaFactor v J).continuous
  have h_ω_ne : ∀ q ∈ Set.Ioo (0 : ℝ) Real.pi,
      realDispersion q ≠ 0 ∧ 4 - realDispersion q ≠ 0 := fun q hq ↦ by
    have h1 := strictMonoOn_realDispersion ⟨le_rfl, Real.pi_pos.le⟩ ⟨hq.1.le, hq.2.le⟩ hq.1
    have h2 := strictMonoOn_realDispersion ⟨hq.1.le, hq.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hq.2
    rw [realDispersion_zero] at h1; rw [realDispersion_pi] at h2
    exact ⟨h1.ne', sub_ne_zero.mpr h2.ne.symm⟩
  have h_num : ∀ q ∈ Set.Ioo (0 : ℝ) Real.pi,
      2 * Real.sin q * spectralPhase v J (realDispersion q) =
        (1 / 2) * realDispersion q * (4 - realDispersion q) *
          jostOmegaFactor v J (realDispersion q) := fun q hq ↦ by
    rw [spectralPhase_realDispersion v J ⟨hq.1.le, hq.2.le⟩,
      deriv_realDispersion_mul_scatteringPhase hv q, dispersionPhaseProd_apply]
  have hB : IntervalIntegrable (fun lam ↦ spectralPhase v J lam / lam) volume 0 4 := by
    rw [intervalIntegrable_comp_realDispersion_iff]
    refine intervalIntegrable_Ioo_congr_continuous
        (by fun_prop : Continuous fun q ↦
          ((4 - realDispersion q) / 2) * jostOmegaFactor v J (realDispersion q)) fun q hq ↦ ?_
    obtain ⟨hω0, _⟩ := h_ω_ne q hq; rw [← mul_div_assoc, h_num q hq]; field_simp [hω0]
  have hC : IntervalIntegrable (fun lam ↦ spectralPhase v J lam / (lam - 4)) volume 0 4 := by
    rw [intervalIntegrable_comp_realDispersion_iff]
    refine intervalIntegrable_Ioo_congr_continuous
        (by fun_prop : Continuous fun q ↦
          (-(realDispersion q / 2)) * jostOmegaFactor v J (realDispersion q)) fun q hq ↦ ?_
    obtain ⟨_, h4ω⟩ := h_ω_ne q hq
    have hsub : realDispersion q - 4 ≠ 0 := fun h ↦ h4ω (by linarith)
    rw [← mul_div_assoc, h_num q hq]; field_simp [hsub]; ring
  have hA : IntervalIntegrable
      (fun lam ↦ spectralPhase v J lam * (lam - 2) / (lam * (lam - 4))) volume 0 4 := by
    refine ((hB.add hC).const_mul (1 / 2 : ℝ)).congr_ae ?_
    have hae : ∀ᵐ lam ∂volume, lam ∈ ({(0 : ℝ), 4} : Set ℝ)ᶜ :=
      compl_mem_ae_iff.mpr (((Set.finite_singleton (4 : ℝ)).insert 0).measure_zero volume)
    refine ae_restrict_of_ae (hae.mono fun lam hlam ↦ ?_)
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hlam
    have h4 : lam - 4 ≠ 0 := sub_ne_zero.mpr hlam.2
    dsimp only; field_simp [hlam.1, h4]; ring
  exact ⟨hA, hB, hC⟩

end PhaseFactorization

end Papers.arxiv_1404_4325
