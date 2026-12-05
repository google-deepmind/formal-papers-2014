module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Harremoës, "Mutual information of
   Contingency Tables and Related Inequalities", arXiv:1402.0092 (v1),
   https://arxiv.org/abs/1402.0092. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_1402_0092.Defs
public import TauCeti.Probability.GeneratingFunction

import PaperLib.InformationTheory.FisherInformation.ExponentialFamily
import PaperLib.Probability.Concentration.Hypergeometric.Median
import PaperLib.Probability.Distributions.BinomialMedian
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Exponential Families and Poisson Binomial Median Inequalities

Formalization of Section 4 (Lemma 6) and the Poisson binomial results in the Appendix
(Proposition 15 and Theorem 16) of Peter Harremoës, "Mutual information of Contingency Tables and
Related Inequalities" (`arXiv:1402.0092v1`, 2014).

## Main declarations

- `toReal_klDiv_expFamilyMember_zero`: Kullback–Leibler divergence identity
  `D(P_β ‖ P₀) = E_{P_β}[X] * β - ψ(β)` for a 1-dimensional natural exponential family.
- `hasDerivAt_Phi_expFamilySignedLogLik`: Lemma 6, differentiating `μ₀ ↦ Φ(G(μ))` with respect to
  the null mean `μ₀`.
- `pgf_poissonBinomialMeasure_eq`: probability generating function of a Poisson binomial
  distribution.
- `tiltUnitInterval`, `tilted_poissonBinomialMeasure_eq`: Proposition 15, showing that exponential
  tilting preserves the class of Poisson binomial distributions with updated success
  probabilities `exp(β) p_i / (1 + (exp(β) - 1) p_i)`.
- `poissonBinomialMeasure_real_Iio_pair`, `poissonBinomial_Iio_le_binomial_Iio`,
  `poissonBinomial_median_strict`: Bernoulli-pair majorization and Theorem 16, establishing
  `P(S < m) < 1 / 2 < P(S ≤ m)` when `E[S] = m ∈ ℕ`.

## Source correspondence

- Section 4 (`mutualarXiv.tex`, lines 506–508): `toReal_klDiv_expFamilyMember_zero`.
- Section 4 & Appendix (`mutualarXiv.tex`, lines 536–543 & 927–946):
  `hasDerivAt_Phi_expFamilySignedLogLik` (Lemma 6).
- Appendix (`mutualarXiv.tex`, lines 1116–1152): `pgf_poissonBinomialMeasure_eq`,
  `tiltUnitInterval`, `tilted_poissonBinomialMeasure_eq` (Proposition 15).
- Appendix (`mutualarXiv.tex`, lines 1156–1174): `poissonBinomialMeasure_real_Iio_pair`,
  `poissonBinomial_Iio_le_binomial_Iio`, `poissonBinomial_median_strict` (Theorem 16).
-/

open scoped ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set TauCeti.Probability

namespace Papers.arxiv_1402_0092

public section

/-! ### Exponential Family KL Divergence and Derivative of `Φ(G)` (Lemma 6) -/

/-- Kullback–Leibler divergence between an exponential-family member `P_β` and the base
probability measure `P₀`: `D(P_β ‖ P₀) = (∫ x, x ∂P_β) * β - cgf id P₀ β`. -/
theorem toReal_klDiv_expFamilyMember_zero {P₀ : Measure ℝ} [IsProbabilityMeasure P₀] {β : ℝ}
    (hβ : β ∈ interior (integrableExpSet id P₀)) :
    (InformationTheory.klDiv (expFamilyMember P₀ β) P₀).toReal =
      (∫ x, x ∂(expFamilyMember P₀ β)) * β - cgf id P₀ β := by
  set P₁ : Measure ℝ := expFamilyMember P₀ β
  have hP₁_def : P₁ = P₀.tilted (fun x : ℝ ↦ β * x) := rfl
  have hβ_int : Integrable (fun x : ℝ ↦ Real.exp (β * x)) P₀ := interior_subset hβ
  have hP₁_prob : IsProbabilityMeasure P₁ := isProbabilityMeasure_tilted hβ_int
  have hzero_int : Integrable (fun x : ℝ ↦ Real.exp (0 * x)) P₀ := by
    simp
  have hP₁₀_eq : P₁.tilted (fun x : ℝ ↦ -β * x) = P₀ := by
    have h1 : P₁.tilted (fun x : ℝ ↦ -β * x) = P₀.tilted (fun x : ℝ ↦ β * x + -β * x) :=
      tilted_tilted hβ_int (fun x : ℝ ↦ -β * x)
    have h2 : (fun x : ℝ ↦ β * x + -β * x) = (0 : ℝ → ℝ) := by
      ext x; simp
    rw [h1, h2, tilted_zero]
  have hX_int : Integrable (fun x : ℝ ↦ -β * x) P₁ :=
    ((ProbabilityTheory.memLp_tilted_mul (X := id) hβ 1).integrable le_rfl).const_mul (-β)
  have hexp_P₁ : Integrable (fun x : ℝ ↦ Real.exp (-β * x)) P₁ := by
    rw [hP₁_def, integrable_tilted_iff hβ_int]
    refine hzero_int.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul, ← Real.exp_add]
    congr 1
    ring
  have hllr_self : Integrable (llr P₁ P₁) P₁ :=
    (integrable_congr (llr_self P₁)).mpr (integrable_zero _ _ P₁)
  have hac : P₁ ≪ P₀ := by
    have hac0 : P₀.tilted (β * id ·) ≪ P₀.tilted (0 * id ·) :=
      InformationTheory.tilted_mul_absolutelyContinuous (X := id) (μ := P₀) β hzero_int
    have h0 : P₀.tilted (0 * id ·) = P₀ := by
      have hz : (fun x : ℝ ↦ 0 * id x) = (0 : ℝ → ℝ) := by ext x; simp
      rw [hz, tilted_zero]
    rw [h0] at hac0
    exact hac0
  have hllr_int : Integrable (llr P₁ P₀) P₁ := by
    rw [← hP₁₀_eq]
    exact integrable_llr_tilted_right Measure.AbsolutelyContinuous.rfl hX_int hllr_self hexp_P₁
  have hlog_eq : Real.log (∫ x : ℝ, Real.exp (-β * x) ∂P₁) = -cgf id P₀ β := by
    have hint_tilted :
        ∫ x : ℝ, Real.exp (-β * x) ∂(P₀.tilted (fun x : ℝ ↦ β * x)) =
          (∫ x : ℝ, Real.exp (β * x) * Real.exp (-β * x) ∂P₀) /
            ∫ x : ℝ, Real.exp (β * x) ∂P₀ := by
      rw [integral_tilted (fun x : ℝ ↦ β * x) (fun x : ℝ ↦ Real.exp (-β * x))]
      simp_rw [smul_eq_mul, div_mul_eq_mul_div]
      rw [integral_div]
    have hnum1 : (∫ x : ℝ, Real.exp (β * x) * Real.exp (-β * x) ∂P₀) = 1 := by
      have heq : (fun x : ℝ ↦ Real.exp (β * x) * Real.exp (-β * x)) = fun _ ↦ (1 : ℝ) := by
        ext x
        rw [← Real.exp_add]
        simp
      rw [heq, integral_const, probReal_univ, one_smul]
    have hmgf : (∫ x : ℝ, Real.exp (β * x) ∂P₀) = mgf id P₀ β := by
      simp [mgf]
    rw [hP₁_def, hint_tilted, hnum1, hmgf, one_div, Real.log_inv]
    rfl
  rw [toReal_klDiv hac hllr_int, probReal_univ, probReal_univ, add_sub_cancel_right]
  conv_lhs => rw [← hP₁₀_eq]
  rw [integral_llr_tilted_right Measure.AbsolutelyContinuous.rfl hX_int hexp_P₁ hllr_self,
    integral_congr_ae (llr_self P₁), integral_const_mul, hlog_eq]
  simp only [Pi.zero_apply, integral_zero]
  ring

/-- **Lemma 6**: in a 1-dimensional natural exponential family
parameterized by mean `μ₀` via MLE map `βHat`, the derivative of `μ₀ ↦ Φ(G(μ))` with respect to
`μ₀` equals `(ϕ(G) / V(μ₀)) * ((μ₀ - μ) / G)`. -/
theorem hasDerivAt_Phi_expFamilySignedLogLik
    {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    {βHat : ℝ → ℝ} {βHat' μ μ₀ : ℝ}
    (hβ₀ : βHat μ₀ ∈ interior (integrableExpSet id P₀))
    (hβx : βHat μ ∈ interior (integrableExpSet id P₀))
    (hderiv : HasDerivAt βHat βHat' μ₀)
    (hmean : ∀ᶠ m in nhds μ₀, ∫ x, x ∂(expFamilyMember P₀ (βHat m)) = m)
    (hmean_x : ∫ x, x ∂(expFamilyMember P₀ (βHat μ)) = μ)
    (hvar : 0 < variance id (expFamilyMember P₀ (βHat μ₀)))
    (hne : μ ≠ μ₀) :
    HasDerivAt (fun m₀ ↦ Phi (expFamilySignedLogLik P₀ βHat μ m₀))
      ((phi (expFamilySignedLogLik P₀ βHat μ μ₀) /
        variance id (expFamilyMember P₀ (βHat μ₀))) *
        ((μ₀ - μ) / expFamilySignedLogLik P₀ βHat μ μ₀)) μ₀ := by
  set V₀ : ℝ := variance id (expFamilyMember P₀ (βHat μ₀))
  have hV₀_ne : V₀ ≠ 0 := hvar.ne'
  have hM_deriv : HasDerivAt (fun θ ↦ ∫ x, x ∂(expFamilyMember P₀ θ)) V₀ (βHat μ₀) :=
    InformationTheory.hasDerivAt_integral_tilted_mul_self (X := id) (μ := P₀) hβ₀
  have hcomp_mean : HasDerivAt (fun m₀ ↦ ∫ x, x ∂(expFamilyMember P₀ (βHat m₀)))
      (V₀ * βHat') μ₀ := hM_deriv.comp μ₀ hderiv
  have hid_mean : HasDerivAt (fun m₀ ↦ ∫ x, x ∂(expFamilyMember P₀ (βHat m₀))) 1 μ₀ :=
    (hasDerivAt_id μ₀).congr_of_eventuallyEq hmean
  have hVβ : V₀ * βHat' = 1 := hcomp_mean.unique hid_mean
  have hβ'_eq : βHat' = V₀⁻¹ := eq_inv_of_mul_eq_one_right hVβ
  have hmean₀ : ∫ x, x ∂(expFamilyMember P₀ (βHat μ₀)) = μ₀ := hmean.self_of_nhds
  have hderiv_cgf₀ : deriv (cgf id P₀) (βHat μ₀) = μ₀ := by
    rw [← ProbabilityTheory.integral_tilted_mul_self (X := id) hβ₀]
    exact hmean₀
  have hderiv_cgfx : deriv (cgf id P₀) (βHat μ) = μ := by
    rw [← ProbabilityTheory.integral_tilted_mul_self (X := id) hβx]
    exact hmean_x
  set D : ℝ → ℝ := fun m₀ ↦
    (InformationTheory.klDiv (expFamilyMember P₀ (βHat μ))
      (expFamilyMember P₀ (βHat m₀))).toReal
  have hD_ev : D =ᶠ[nhds μ₀] fun m₀ ↦
      cgf id P₀ (βHat m₀) - cgf id P₀ (βHat μ) -
        (βHat m₀ - βHat μ) * deriv (cgf id P₀) (βHat μ) := by
    have hev_int : ∀ᶠ m₀ in nhds μ₀, βHat m₀ ∈ interior (integrableExpSet id P₀) :=
      hderiv.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hβ₀)
    filter_upwards [hev_int] with m₀ hm₀
    exact InformationTheory.toReal_klDiv_tilted_mul (X := id) (μ := P₀) hβx hm₀
  have hcgf_deriv : HasDerivAt (cgf id P₀) μ₀ (βHat μ₀) := by
    have h1 : HasDerivAt (cgf id P₀) (deriv (cgf id P₀) (βHat μ₀)) (βHat μ₀) :=
      (ProbabilityTheory.analyticOnNhd_cgf (X := id) (μ := P₀) (βHat μ₀) hβ₀
        ).differentiableAt.hasDerivAt
    rwa [hderiv_cgf₀] at h1
  have hD_deriv_aux : HasDerivAt
      (fun m₀ ↦ cgf id P₀ (βHat m₀) - cgf id P₀ (βHat μ) -
        (βHat m₀ - βHat μ) * deriv (cgf id P₀) (βHat μ))
      (μ₀ * βHat' - βHat' * μ) μ₀ := by
    have h2 : HasDerivAt
        (fun m₀ ↦ cgf id P₀ (βHat m₀) - cgf id P₀ (βHat μ) -
          (βHat m₀ - βHat μ) * μ)
        (μ₀ * βHat' - βHat' * μ) μ₀ :=
      ((hcgf_deriv.comp μ₀ hderiv).sub_const (cgf id P₀ (βHat μ))).sub
        ((hderiv.sub_const (βHat μ)).mul_const μ)
    simpa only [hderiv_cgfx] using h2
  have hD_deriv : HasDerivAt D ((μ₀ - μ) / V₀) μ₀ := by
    have h1 := hD_deriv_aux.congr_of_eventuallyEq hD_ev
    have hval : μ₀ * βHat' - βHat' * μ = (μ₀ - μ) / V₀ := by
      rw [hβ'_eq, div_eq_mul_inv]
      ring
    rwa [hval] at h1
  have hPμ_prob : IsProbabilityMeasure (expFamilyMember P₀ (βHat μ)) :=
    isProbabilityMeasure_tilted (interior_subset hβx)
  have hPμ₀_prob : IsProbabilityMeasure (expFamilyMember P₀ (βHat μ₀)) :=
    isProbabilityMeasure_tilted (interior_subset hβ₀)
  have hP_ne : expFamilyMember P₀ (βHat μ) ≠ expFamilyMember P₀ (βHat μ₀) := by
    intro heq
    apply hne
    rw [← hmean_x, ← hmean₀, heq]
  have hkl_ne_zero :
      InformationTheory.klDiv (expFamilyMember P₀ (βHat μ))
        (expFamilyMember P₀ (βHat μ₀)) ≠ 0 := by
    rwa [ne_eq, InformationTheory.klDiv_eq_zero_iff]
  have hkl_ne_top :
      InformationTheory.klDiv (expFamilyMember P₀ (βHat μ))
        (expFamilyMember P₀ (βHat μ₀)) ≠ ∞ :=
    InformationTheory.klDiv_tilted_mul_ne_top (X := id) (μ := P₀) hβx hβ₀
  have hD₀_pos : 0 < D μ₀ :=
    ENNReal.toReal_pos hkl_ne_zero hkl_ne_top
  have h2D₀_ne : 2 * D μ₀ ≠ 0 := by positivity
  set G : ℝ → ℝ := expFamilySignedLogLik P₀ βHat μ
  have hG_deriv : HasDerivAt G (((μ₀ - μ) / V₀) / G μ₀) μ₀ := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hev_G : G =ᶠ[nhds μ₀] fun m₀ ↦ -Real.sqrt (2 * D m₀) := by
        filter_upwards [eventually_gt_nhds hlt] with m₀ hm₀
        dsimp only [G, D]
        rw [expFamilySignedLogLik_def]
        split_ifs with h
        · rfl
        · exact absurd hm₀ h
      have hG₀ : G μ₀ = -Real.sqrt (2 * D μ₀) := hev_G.self_of_nhds
      have hsq : HasDerivAt (fun m₀ ↦ -Real.sqrt (2 * D m₀))
          (-((1 / (2 * Real.sqrt (2 * D μ₀))) * (2 * ((μ₀ - μ) / V₀)))) μ₀ :=
        ((Real.hasDerivAt_sqrt h2D₀_ne).comp μ₀ (hD_deriv.const_mul 2)).neg
      have hval : -((1 / (2 * Real.sqrt (2 * D μ₀))) * (2 * ((μ₀ - μ) / V₀))) =
          ((μ₀ - μ) / V₀) / G μ₀ := by
        rw [hG₀]
        have hsqrt_ne : Real.sqrt (2 * D μ₀) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp
      rw [hval] at hsq
      exact hsq.congr_of_eventuallyEq hev_G
    · have hev_G : G =ᶠ[nhds μ₀] fun m₀ ↦ Real.sqrt (2 * D m₀) := by
        filter_upwards [eventually_lt_nhds hgt] with m₀ hm₀
        dsimp only [G, D]
        rw [expFamilySignedLogLik_def]
        split_ifs with h
        · exact absurd (lt_trans h hm₀) (lt_irrefl μ)
        · rfl
      have hG₀ : G μ₀ = Real.sqrt (2 * D μ₀) := hev_G.self_of_nhds
      have hsq : HasDerivAt (fun m₀ ↦ Real.sqrt (2 * D m₀))
          ((1 / (2 * Real.sqrt (2 * D μ₀))) * (2 * ((μ₀ - μ) / V₀))) μ₀ :=
        (Real.hasDerivAt_sqrt h2D₀_ne).comp μ₀ (hD_deriv.const_mul 2)
      have hval : (1 / (2 * Real.sqrt (2 * D μ₀))) * (2 * ((μ₀ - μ) / V₀)) =
          ((μ₀ - μ) / V₀) / G μ₀ := by
        rw [hG₀]
        have hsqrt_ne : Real.sqrt (2 * D μ₀) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp
      rw [hval] at hsq
      exact hsq.congr_of_eventuallyEq hev_G
  have hcomp : HasDerivAt (fun m₀ ↦ Phi (G m₀))
      (phi (G μ₀) * (((μ₀ - μ) / V₀) / G μ₀)) μ₀ :=
    (hasDerivAt_Phi (G μ₀)).comp μ₀ hG_deriv
  have hfinal : phi (G μ₀) * (((μ₀ - μ) / V₀) / G μ₀) =
      (phi (G μ₀) / V₀) * ((μ₀ - μ) / G μ₀) := by
    ring
  rwa [hfinal] at hcomp

/-! ### Poisson Binomial PGF and Exponential Tilting (Proposition 15) -/

/-- Probability generating function of a Poisson binomial distribution with success
probabilities `p : ι → unitInterval`. -/
theorem pgf_poissonBinomialMeasure_eq {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) (t : ℝ) :
    pgf id (poissonBinomialMeasure p) t =
      ∏ i : ι, (1 - (p i : ℝ) + (p i : ℝ) * t) :=
  pgf_poissonBinomialMeasure p t

private lemma one_add_exp_sub_one_mul_pos (β : ℝ) (u : unitInterval) :
    0 < 1 + (Real.exp β - 1) * (u : ℝ) := by
  have he : 0 < Real.exp β := Real.exp_pos β
  have hu0 : 0 ≤ (u : ℝ) := u.2.1
  have hu1 : (u : ℝ) ≤ 1 := u.2.2
  have hrew : 1 + (Real.exp β - 1) * (u : ℝ) = (1 - (u : ℝ)) + Real.exp β * (u : ℝ) := by ring
  rw [hrew]
  rcases eq_or_lt_of_le hu0 with h0 | hpos
  · rw [← h0]; norm_num
  · linarith [mul_pos he hpos]

/-- Exponential-family tilt of a Bernoulli success probability `u ∈ [0, 1]` by natural
parameter `β ∈ ℝ`, given by `exp(β) * u / (1 + (exp(β) - 1) * u)`. -/
@[expose] noncomputable def tiltUnitInterval (β : ℝ) (u : unitInterval) : unitInterval :=
  ⟨Real.exp β * (u : ℝ) / (1 + (Real.exp β - 1) * (u : ℝ)),
    div_nonneg (mul_nonneg (Real.exp_pos β).le u.2.1)
      (by
        have he : 0 < Real.exp β := Real.exp_pos β
        have hu0 : 0 ≤ (u : ℝ) := u.2.1
        have hu1 : (u : ℝ) ≤ 1 := u.2.2
        have hrew : 1 + (Real.exp β - 1) * (u : ℝ) =
            (1 - (u : ℝ)) + Real.exp β * (u : ℝ) := by ring
        rw [hrew]
        rcases eq_or_lt_of_le hu0 with h0 | hpos
        · rw [← h0]; norm_num
        · linarith [mul_pos he hpos]),
    div_le_one_of_le₀
      (by
        have h1 : (u : ℝ) ≤ 1 := u.2.2
        linarith)
      (by
        have he : 0 < Real.exp β := Real.exp_pos β
        have hu0 : 0 ≤ (u : ℝ) := u.2.1
        have hu1 : (u : ℝ) ≤ 1 := u.2.2
        have hrew : 1 + (Real.exp β - 1) * (u : ℝ) =
            (1 - (u : ℝ)) + Real.exp β * (u : ℝ) := by ring
        rw [hrew]
        rcases eq_or_lt_of_le hu0 with h0 | hpos
        · rw [← h0]; norm_num
        · linarith [mul_pos he hpos])⟩

theorem tiltUnitInterval_def (β : ℝ) (u : unitInterval) :
    tiltUnitInterval β u =
      ⟨Real.exp β * (u : ℝ) / (1 + (Real.exp β - 1) * (u : ℝ)),
        div_nonneg (mul_nonneg (Real.exp_pos β).le u.2.1)
          (by
            have he : 0 < Real.exp β := Real.exp_pos β
            have hu0 : 0 ≤ (u : ℝ) := u.2.1
            have hu1 : (u : ℝ) ≤ 1 := u.2.2
            have hrew : 1 + (Real.exp β - 1) * (u : ℝ) =
                (1 - (u : ℝ)) + Real.exp β * (u : ℝ) := by ring
            rw [hrew]
            rcases eq_or_lt_of_le hu0 with h0 | hpos
            · rw [← h0]; norm_num
            · linarith [mul_pos he hpos]),
        div_le_one_of_le₀
          (by
            have h1 : (u : ℝ) ≤ 1 := u.2.2
            linarith)
          (by
            have he : 0 < Real.exp β := Real.exp_pos β
            have hu0 : 0 ≤ (u : ℝ) := u.2.1
            have hu1 : (u : ℝ) ≤ 1 := u.2.2
            have hrew : 1 + (Real.exp β - 1) * (u : ℝ) =
                (1 - (u : ℝ)) + Real.exp β * (u : ℝ) := by ring
            rw [hrew]
            rcases eq_or_lt_of_le hu0 with h0 | hpos
            · rw [← h0]; norm_num
            · linarith [mul_pos he hpos])⟩ :=
  rfl

@[simp]
theorem tiltUnitInterval_apply (β : ℝ) (u : unitInterval) :
    (tiltUnitInterval β u : ℝ) =
      Real.exp β * (u : ℝ) / (1 + (Real.exp β - 1) * (u : ℝ)) :=
  rfl

private lemma one_sub_tiltUnitInterval (β : ℝ) (u : unitInterval) :
    1 - (tiltUnitInterval β u : ℝ) =
      (1 - (u : ℝ)) / (1 + (Real.exp β - 1) * (u : ℝ)) := by
  have hden : 1 + (Real.exp β - 1) * (u : ℝ) ≠ 0 := (one_add_exp_sub_one_mul_pos β u).ne'
  rw [tiltUnitInterval_apply, one_sub_div hden]
  ring

/-- **Proposition 15**: the exponential tilt `(poissonBinomialMeasure p).tilted (fun k ↦ β * k)`
of a Poisson binomial distribution is again a Poisson binomial distribution, with success
probabilities `tiltUnitInterval β (p i)`. -/
theorem tilted_poissonBinomialMeasure_eq {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) (β : ℝ) :
    (poissonBinomialMeasure p).tilted (fun k : ℕ ↦ β * (k : ℝ)) =
      poissonBinomialMeasure (fun i ↦ tiltUnitInterval β (p i)) := by
  have hexp_int : Integrable (fun k : ℕ ↦ Real.exp (β * (k : ℝ))) (poissonBinomialMeasure p) :=
    integrable_poissonBinomialMeasure _ p
  have htilt_prob :
      IsProbabilityMeasure ((poissonBinomialMeasure p).tilted (fun k : ℕ ↦ β * (k : ℝ))) :=
    isProbabilityMeasure_tilted hexp_int
  apply measure_eq_of_pgf_eqOn
  intro z _
  rw [pgf_def, integral_tilted (fun k : ℕ ↦ β * (k : ℝ)) (fun k : ℕ ↦ z ^ id k)]
  have hnum_eq :
      (∫ k : ℕ,
        (Real.exp (β * (k : ℝ)) / ∫ j : ℕ, Real.exp (β * (j : ℝ)) ∂poissonBinomialMeasure p) •
          z ^ id k ∂poissonBinomialMeasure p) =
        pgf id (poissonBinomialMeasure p) (Real.exp β * z) /
          pgf id (poissonBinomialMeasure p) (Real.exp β) := by
    simp_rw [id_eq, smul_eq_mul, div_mul_eq_mul_div]
    rw [integral_div]
    congr 1
    · rw [pgf_def]
      congr 1 with k
      rw [id_eq, mul_pow, ← Real.exp_nat_mul]
      ring_nf
    · rw [pgf_def]
      congr 1 with k
      rw [id_eq, ← Real.exp_nat_mul]
      ring_nf
  rw [hnum_eq, pgf_poissonBinomialMeasure_eq, pgf_poissonBinomialMeasure_eq,
    pgf_poissonBinomialMeasure_eq, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hden_pos : 1 + (Real.exp β - 1) * (p i : ℝ) ≠ 0 :=
    (one_add_exp_sub_one_mul_pos β (p i)).ne'
  rw [one_sub_tiltUnitInterval, tiltUnitInterval_apply]
  have h1 : 1 - (p i : ℝ) + (p i : ℝ) * Real.exp β =
      1 + (Real.exp β - 1) * (p i : ℝ) := by ring
  rw [h1]
  field_simp

/-! ### Bernoulli-Pair Decomposition and Poisson Binomial Median (Theorem 16) -/

private lemma conv_bernoulliMeasure_real_Iio (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (u : unitInterval) (m : ℕ) :
    (μ ∗ Ber((1 : ℕ), 0, u)).real (Set.Iio m) =
      (1 - (u : ℝ)) * μ.real (Set.Iio m) + (u : ℝ) * μ.real (Set.Iio (m - 1)) := by
  have hL : (μ ∗ Ber((1 : ℕ), 0, u)).real (Set.Iio m) =
      ∫ k, (Set.Iio m).indicator (fun _ ↦ (1 : ℝ)) k ∂(μ ∗ Ber((1 : ℕ), 0, u)) := by
    rw [integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_one]
  have hconv_eq : ∫ k, (Set.Iio m).indicator (fun _ ↦ (1 : ℝ)) k ∂(μ ∗ Ber((1 : ℕ), 0, u)) =
      ∫ x, (∫ y, (Set.Iio m).indicator (fun _ ↦ (1 : ℝ)) (x + y)
        ∂Ber((1 : ℕ), 0, u)) ∂μ := by
    rw [Measure.conv, integral_map .of_discrete .of_discrete]
    refine integral_prod _ ((integrable_const (1 : ℝ)).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Set.indicator_apply, Real.norm_eq_abs]; split_ifs <;> norm_num))
  have hinner (x : ℕ) :
      ∫ y, (Set.Iio m).indicator (fun _ ↦ (1 : ℝ)) (x + y) ∂Ber((1 : ℕ), 0, u) =
        (u : ℝ) * (Set.Iio (m - 1)).indicator (fun _ ↦ (1 : ℝ)) x +
          (1 - (u : ℝ)) * (Set.Iio m).indicator (fun _ ↦ (1 : ℝ)) x := by
    rw [integral_bernoulliMeasure]
    have hmem1 : (x + 1 ∈ Set.Iio m) ↔ (x ∈ Set.Iio (m - 1)) := by
      simp only [Set.mem_Iio]; omega
    simp only [Set.indicator, hmem1, add_zero, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [hL, hconv_eq]
  simp_rw [hinner]
  rw [integral_add ((integrable_const (1 : ℝ)).indicator measurableSet_Iio |>.const_mul _)
      ((integrable_const (1 : ℝ)).indicator measurableSet_Iio |>.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_one,
    integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_one]
  ring

private lemma poissonBinomialMeasure_eq_conv_two {n : ℕ} (q : Fin n → unitInterval)
    {i j : Fin n} (hij : i ≠ j) :
    poissonBinomialMeasure q =
      (poissonBinomialMeasure
        (fun l : {l : Fin n // l ≠ i ∧ l ≠ j} ↦ q l.1) ∗
        Ber((1 : ℕ), 0, q i)) ∗ Ber((1 : ℕ), 0, q j) := by
  classical
  apply measure_eq_of_pgf_eqOn
  intro z hz
  have habs : |z| ≤ 1 := abs_le.mpr ⟨hz.1.le, hz.2.le⟩
  rw [Measure.pgf_conv_of_abs_le_one _ _ habs, Measure.pgf_conv_of_abs_le_one _ _ habs,
    pgf_poissonBinomialMeasure_eq, pgf_poissonBinomialMeasure_eq,
    pgf_bernoulliMeasure, pgf_bernoulliMeasure]
  let f : Fin n → ℝ := fun l ↦ 1 - (q l : ℝ) + (q l : ℝ) * z
  have hsub : (∏ l : {l : Fin n // l ≠ i ∧ l ≠ j}, f l.1) =
      ∏ l ∈ (Finset.univ.erase j).erase i, f l :=
    (Finset.prod_subtype ((Finset.univ.erase j).erase i) (by simp [and_comm]) f).symm
  rw [show (∏ l : {l : Fin n // l ≠ i ∧ l ≠ j}, (1 - (q l.1 : ℝ) + (q l.1 : ℝ) * z)) =
      ∏ l : {l : Fin n // l ≠ i ∧ l ≠ j}, f l.1 from rfl, hsub]
  have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  change ∏ l : Fin n, f l = (∏ l ∈ (Finset.univ.erase j).erase i, f l) * f i * f j
  rw [Finset.prod_erase_mul _ f hi_mem, Finset.prod_erase_mul _ f (Finset.mem_univ j)]

private lemma measureReal_Iio_sub_Iio_succ (ν : Measure ℕ) [IsProbabilityMeasure ν] (k : ℕ) :
    ν.real (Set.Iio (k + 1)) - ν.real (Set.Iio k) = ν.real {k} := by
  have hdisj : Disjoint (Set.Iio k) {k} := by
    simp [Set.disjoint_singleton_right]
  have hunion : Set.Iio (k + 1) = Set.Iio k ∪ {k} := by
    ext x; simp only [Set.mem_Iio, Set.mem_union, Set.mem_singleton_iff]; omega
  rw [hunion, measureReal_union hdisj .of_discrete]
  ring

/-- **Bernoulli-pair decomposition identity (`mutualarXiv.tex`, lines 1162–1168)**: splitting off
two Bernoulli variables with probabilities `p 0` and `p 1` from `S = X₁ + X₂ + S̃` yields
`P(S < m) = P(S̃ < m) + (P(S̃ = m - 1) - P(S̃ = m - 2)) p₀ p₁ - P(S̃ = m - 1) (p₀ + p₁)` for
`m ≥ 2`. -/
theorem poissonBinomialMeasure_real_Iio_pair {n m : ℕ} (hm : 2 ≤ m)
    (p : Fin (n + 2) → unitInterval) :
    let pTail : Fin n → unitInterval := fun i ↦ p i.succ.succ
    let ν := poissonBinomialMeasure pTail
    (poissonBinomialMeasure p).real (Set.Iio m) =
      ν.real (Set.Iio m) +
        (ν.real {m - 1} - ν.real {m - 2}) * ((p 0 : ℝ) * (p 1 : ℝ)) -
        ν.real {m - 1} * ((p 0 : ℝ) + (p 1 : ℝ)) := by
  intro pTail ν
  have h01 : (0 : Fin (n + 2)) ≠ 1 := Fin.ne_of_val_ne Nat.zero_ne_one
  let hequiv : {l : Fin (n + 2) // l ≠ 0 ∧ l ≠ 1} ≃ Fin n :=
    { toFun := fun l ↦
        ⟨l.1.1 - 2, by
          have h1 : l.1.1 ≠ 0 := fun h ↦ l.2.1 (Fin.ext h)
          have h2 : l.1.1 ≠ 1 := fun h ↦ l.2.2 (Fin.ext h)
          omega⟩
      invFun := fun i ↦ ⟨i.succ.succ, by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩
      left_inv := fun l ↦ by
        ext
        have h1 : l.1.1 ≠ 0 := fun h ↦ l.2.1 (Fin.ext h)
        have h2 : l.1.1 ≠ 1 := fun h ↦ l.2.2 (Fin.ext h)
        change (l.1.1 - 2) + 1 + 1 = l.1.1
        omega
      right_inv := fun i ↦ by
        ext; simp }
  have htail_eq :
      poissonBinomialMeasure
        (fun l : {l : Fin (n + 2) // l ≠ 0 ∧ l ≠ 1} ↦ p l.1) = ν := by
    apply measure_eq_of_pgf_eqOn
    intro z _
    rw [pgf_poissonBinomialMeasure_eq, pgf_poissonBinomialMeasure_eq]
    refine Fintype.prod_equiv hequiv _ _ fun l ↦ ?_
    have hpl : (p l.1 : ℝ) = (pTail (hequiv l) : ℝ) := by
      refine congrArg Subtype.val (congrArg p (Fin.ext ?_))
      have h1 : l.1.1 ≠ 0 := fun h ↦ l.2.1 (Fin.ext h)
      have h2 : l.1.1 ≠ 1 := fun h ↦ l.2.2 (Fin.ext h)
      change l.1.1 = (l.1.1 - 2) + 1 + 1
      omega
    rw [hpl]
  rw [poissonBinomialMeasure_eq_conv_two p h01, htail_eq,
    conv_bernoulliMeasure_real_Iio _ (p 1) m,
    conv_bernoulliMeasure_real_Iio ν (p 0) m,
    conv_bernoulliMeasure_real_Iio ν (p 0) (m - 1),
    show m - 1 - 1 = m - 2 by omega]
  have hs1 : ν.real (Set.Iio m) - ν.real (Set.Iio (m - 1)) = ν.real {m - 1} := by
    have hm1 : (m - 1) + 1 = m := by omega
    conv_lhs => rw [← hm1]
    exact measureReal_Iio_sub_Iio_succ ν (m - 1)
  have hs2 : ν.real (Set.Iio (m - 1)) - ν.real (Set.Iio (m - 2)) = ν.real {m - 2} := by
    have hm2 : (m - 2) + 1 = m - 1 := by omega
    conv_lhs => rw [← hm2]
    exact measureReal_Iio_sub_Iio_succ ν (m - 2)
  have hB : ν.real (Set.Iio (m - 1)) = ν.real (Set.Iio m) - ν.real {m - 1} := by linarith
  have hC : ν.real (Set.Iio (m - 2)) =
      ν.real (Set.Iio m) - ν.real {m - 1} - ν.real {m - 2} := by linarith
  rw [hB, hC]
  ring

private lemma poissonBinomialMeasure_real_Ici_update_two {n m : ℕ} (q : Fin n → unitInterval)
    {i j : Fin n} (hij : i ≠ j) :
    let ν := poissonBinomialMeasure
      (fun l : {l : Fin n // l ≠ i ∧ l ≠ j} ↦ q l.1)
    let A₀ := ν.real (Set.Ici m)
    let A₁ := ν.real (Set.Ici (m - 1))
    let A₂ := ν.real (Set.Ici (m - 2))
    ∀ u v : unitInterval,
      (poissonBinomialMeasure
        (Function.update (Function.update q i u) j v)).real (Set.Ici m) =
        A₀ + ((u : ℝ) + (v : ℝ)) * (A₁ - A₀) +
          (u : ℝ) * (v : ℝ) * (A₂ - 2 * A₁ + A₀) := by
  intro ν A₀ A₁ A₂ u v
  have hcompl (μ : Measure ℕ) [IsProbabilityMeasure μ] (k : ℕ) :
      μ.real (Set.Ici k) = 1 - μ.real (Set.Iio k) := by
    have hc : (Set.Iio k : Set ℕ)ᶜ = Set.Ici k := by
      ext x; simp only [Set.mem_compl_iff, Set.mem_Iio, Set.mem_Ici, not_lt]
    rw [← hc, probReal_compl_eq_one_sub .of_discrete]
  let quv := Function.update (Function.update q i u) j v
  have hsub : (fun l : {l : Fin n // l ≠ i ∧ l ≠ j} ↦ quv l.1) =
      fun l : {l : Fin n // l ≠ i ∧ l ≠ j} ↦ q l.1 := by
    funext l; simp [quv, Function.update_of_ne l.2.2, Function.update_of_ne l.2.1]
  have hqi : quv i = u := by simp [quv, Function.update_of_ne hij]
  have hqj : quv j = v := by simp [quv]
  rw [poissonBinomialMeasure_eq_conv_two quv hij, hsub, hqi, hqj,
    hcompl _ m, conv_bernoulliMeasure_real_Iio _ v m,
    conv_bernoulliMeasure_real_Iio ν u m, conv_bernoulliMeasure_real_Iio ν u (m - 1),
    show m - 1 - 1 = m - 2 by omega]
  dsimp only [A₀, A₁, A₂]
  rw [hcompl ν m, hcompl ν (m - 1), hcompl ν (m - 2)]
  ring

private lemma continuous_poissonBinomialMeasure_real_Ici (n m : ℕ) :
    Continuous (fun q : Fin n → unitInterval ↦
      (poissonBinomialMeasure q).real (Set.Ici m)) := by
  classical
  have heq :
      (fun q : Fin n → unitInterval ↦
        (poissonBinomialMeasure q).real (Set.Ici m)) =
      fun q ↦ ∑ s : Finset (Fin n) with m ≤ s.card,
        (poissonBinomialWeight q s : ℝ) := by
    funext q
    rw [measureReal_def, poissonBinomialMeasure_apply, ENNReal.toReal_sum (by simp)]
    simp only [ENNReal.coe_toReal, Set.mem_Ici]
  rw [heq]
  refine continuous_finsetSum _ fun s _ ↦ ?_
  have hw : (fun q : Fin n → unitInterval ↦ (poissonBinomialWeight q s : ℝ)) =
      fun q ↦ (∏ i ∈ s, (q i : ℝ)) * ∏ i ∈ sᶜ, (1 - (q i : ℝ)) := by
    funext q
    simp only [poissonBinomialWeight_def, NNReal.coe_mul, NNReal.coe_prod,
      unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
  rw [hw]
  fun_prop

private lemma poissonBinomialMeasure_eq_binomial_add_const {ι : Type*} [Fintype ι] {m : ℕ}
    (q : ι → unitInterval) (r : unitInterval)
    (hr : ∀ i : ι, q i = 0 ∨ q i = 1 ∨ q i = r) :
    let c₁ := (Finset.univ.filter fun i : ι ↦ q i = 1).card
    let k := (Finset.univ.filter fun i : ι ↦ q i ≠ 0 ∧ q i ≠ 1).card
    (poissonBinomialMeasure q).real (Set.Ici m) = Bin(k, r).real (Set.Ici (m - c₁)) := by
  classical
  intro c₁ k
  let S₁ := Finset.univ.filter fun i : ι ↦ q i = 1
  let S₂ := Finset.univ.filter fun i : ι ↦ q i ≠ 0 ∧ q i ≠ 1
  have hmap : poissonBinomialMeasure q =
      (ProbabilityTheory.binomial k r).map (fun j ↦ c₁ + j) := by
    apply measure_eq_of_pgf_eqOn
    intro z _
    rw [pgf_map .of_discrete,
      show pgf (fun j ↦ c₁ + j) (ProbabilityTheory.binomial k r) z =
        z ^ c₁ * pgf id (ProbabilityTheory.binomial k r) z by
        simp only [pgf_def, id_eq, pow_add, integral_const_mul],
      pgf_binomial, pgf_poissonBinomialMeasure_eq]
    have hdisj1 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun i hi1 hi2 ↦
      (Finset.mem_filter.mp hi2).2.2 (Finset.mem_filter.mp hi1).2
    rw [← Finset.prod_mul_prod_compl (S₁ ∪ S₂), Finset.prod_union hdisj1]
    have h1 : ∏ i ∈ S₁, (1 - (q i : ℝ) + (q i : ℝ) * z) = z ^ c₁ := by
      have heq : ∀ i ∈ S₁, (1 - (q i : ℝ) + (q i : ℝ) * z) = z := fun i hi ↦ by
        rw [(Finset.mem_filter.mp hi).2]; simp
      rw [Finset.prod_congr rfl heq, Finset.prod_const]
    have h2 : ∏ i ∈ S₂, (1 - (q i : ℝ) + (q i : ℝ) * z) =
        (1 - (r : ℝ) + (r : ℝ) * z) ^ k := by
      have heq : ∀ i ∈ S₂, (1 - (q i : ℝ) + (q i : ℝ) * z) =
          1 - (r : ℝ) + (r : ℝ) * z := fun i hi ↦ by
        have hp := (Finset.mem_filter.mp hi).2
        rcases hr i with h0 | h1' | hrr
        · exact absurd h0 hp.1
        · exact absurd h1' hp.2
        · rw [hrr]
      rw [Finset.prod_congr rfl heq, Finset.prod_const]
    have h3 : ∏ i ∈ (S₁ ∪ S₂)ᶜ, (1 - (q i : ℝ) + (q i : ℝ) * z) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      simp only [S₁, S₂, Finset.mem_compl, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, not_or, not_and, not_not] at hi
      have hq0 : q i = 0 := by by_contra hne; exact hi.1 (hi.2 hne)
      rw [hq0]; simp
    rw [h1, h2, h3, mul_one]
  rw [hmap, measureReal_def, Measure.map_apply .of_discrete measurableSet_Ici]
  have hpre : (fun j ↦ c₁ + j) ⁻¹' Set.Ici m = Set.Ici (m - c₁) := by
    ext j; simp only [Set.mem_preimage, Set.mem_Ici]; omega
  rw [hpre, measureReal_def]

private lemma binomial_second_diff_nonpos {k t : ℕ} {r : unitInterval}
    (ht : (t : ℝ) - 1 ≤ ((k + 1 : ℕ) : ℝ) * (r : ℝ))
    (hr1 : 2 ≤ t → (r : ℝ) < 1) :
    Bin(k, r).real (Set.Ici (t - 2)) - 2 * Bin(k, r).real (Set.Ici (t - 1)) +
      Bin(k, r).real (Set.Ici t) ≤ 0 := by
  by_cases ht0 : t = 0
  · subst ht0
    have huniv : Set.Ici (0 : ℕ) = Set.univ := by ext x; simp
    rw [Nat.zero_sub, huniv, probReal_univ]
    norm_num
  by_cases ht1 : t = 1
  · subst ht1
    have h01 : Bin(k, r).real (Set.Ici 0) - Bin(k, r).real (Set.Ici 1) =
        Bin(k, r).real {0} := by
      have huniv : Set.Ici (0 : ℕ) = Set.Ici 1 ∪ {0} := by
        ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff]; omega
      have hdisj : Disjoint (Set.Ici (1 : ℕ)) {0} := by simp
      rw [huniv, measureReal_union hdisj .of_discrete]
      ring
    have hnn : 0 ≤ Bin(k, r).real {0} := measureReal_nonneg
    linarith
  have ht2 : 2 ≤ t := by omega
  have hd1 : Bin(k, r).real (Set.Ici (t - 2)) - Bin(k, r).real (Set.Ici (t - 1)) =
      Bin(k, r).real {t - 2} := by
    have hu : Set.Ici (t - 2) = Set.Ici (t - 1) ∪ {t - 2} := by
      ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff]; omega
    have hdisj : Disjoint (Set.Ici (t - 1)) {t - 2} := by
      simp only [Set.disjoint_singleton_right, Set.mem_Ici]; omega
    rw [hu, measureReal_union hdisj .of_discrete]
    ring
  have hd2 : Bin(k, r).real (Set.Ici (t - 1)) - Bin(k, r).real (Set.Ici t) =
      Bin(k, r).real {t - 1} := by
    have hu : Set.Ici (t - 1) = Set.Ici t ∪ {t - 1} := by
      ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff]; omega
    have hdisj : Disjoint (Set.Ici t) {t - 1} := by
      simp only [Set.disjoint_singleton_right, Set.mem_Ici]; omega
    rw [hu, measureReal_union hdisj .of_discrete]
    ring
  have hC : Bin(k, r).real (Set.Ici (t - 2)) - 2 * Bin(k, r).real (Set.Ici (t - 1)) +
      Bin(k, r).real (Set.Ici t) =
      Bin(k, r).real {t - 2} - Bin(k, r).real {t - 1} := by
    linarith
  rw [hC, sub_nonpos, ProbabilityTheory.binomial_real_singleton,
    ProbabilityTheory.binomial_real_singleton]
  have hr_pos : 0 < (r : ℝ) := by
    have ht_pos : (0 : ℝ) < (t : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
      linarith
    by_contra hle
    have hr0 : (r : ℝ) = 0 := le_antisymm (not_lt.mp hle) r.2.1
    rw [hr0, mul_zero] at ht
    linarith
  have htk : t ≤ k + 1 := by
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlt_k1 : (t : ℝ) - 1 < ((k + 1 : ℕ) : ℝ) :=
      ht.trans_lt (mul_lt_of_lt_one_right hk_pos (hr1 ht2))
    have hlt_nat : t - 1 < k + 1 := by
      have ht1_le : 1 ≤ t := by omega
      have h1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
        rw [Nat.cast_sub ht1_le, Nat.cast_one]
      have hlt_r : ((t - 1 : ℕ) : ℝ) < ((k + 1 : ℕ) : ℝ) := by
        rw [h1]; exact hlt_k1
      exact_mod_cast hlt_r
    omega
  let a : ℕ := t - 2
  have ha1 : t - 1 = a + 1 := by dsimp [a]; omega
  have hka : a < k := by dsimp [a]; omega
  have hsub_eq : k - a = (k - (a + 1)) + 1 := by
    have hpos : 0 < k - a := Nat.sub_pos_of_lt hka
    have h1 := (Nat.sub_add_cancel hpos).symm
    rwa [Nat.sub_sub] at h1
  change (Nat.choose k a : ℝ) * (r : ℝ) ^ a * (1 - (r : ℝ)) ^ (k - a) ≤
    (Nat.choose k (t - 1) : ℝ) * (r : ℝ) ^ (t - 1) * (1 - (r : ℝ)) ^ (k - (t - 1))
  rw [ha1, pow_succ, hsub_eq, pow_succ]
  have hchoose : (a + 1) * Nat.choose k (a + 1) = (k - a) * Nat.choose k a := by
    have h1 := Nat.add_one_mul_choose_eq k a
    have h2 := Nat.choose_succ_succ k a
    have hsub : k = (k - a) + a := (Nat.sub_add_cancel hka.le).symm
    rw [h2] at h1
    conv_lhs at h1 => rw [hsub, ← hsub]
    rw [Nat.succ_eq_add_one] at h1
    have hmul1 : (k + 1) * k.choose a = (k - a) * k.choose a + (a + 1) * k.choose a := by
      calc (k + 1) * k.choose a = ((k - a) + (a + 1)) * k.choose a := by
            congr 1; omega
        _ = (k - a) * k.choose a + (a + 1) * k.choose a := Nat.add_mul _ _ _
    have hmul2 : (k.choose a + k.choose (a + 1)) * (a + 1) =
        (a + 1) * k.choose a + (a + 1) * k.choose (a + 1) := by
      ring
    linarith
  have hchoose_r : ((a + 1 : ℕ) : ℝ) * (Nat.choose k (a + 1) : ℝ) =
      ((k - a : ℕ) : ℝ) * (Nat.choose k a : ℝ) := by
    exact_mod_cast hchoose
  have hmain : ((a + 1 : ℕ) : ℝ) * (1 - (r : ℝ)) ≤ ((k - a : ℕ) : ℝ) * (r : ℝ) := by
    have ha1_r : ((a + 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
      have : (a + 1 : ℕ) + 1 = t := by dsimp [a]; omega
      have hcast : ((a + 1 : ℕ) : ℝ) + 1 = (t : ℝ) := by exact_mod_cast this
      linarith
    have hka_r : ((k - a : ℕ) : ℝ) = (k : ℝ) - ((t : ℝ) - 2) := by
      have h1 : a ≤ k := hka.le
      have h2 : (a : ℝ) = (t : ℝ) - 2 := by
        have : a + 2 = t := by dsimp [a]; omega
        have hcast : (a : ℝ) + 2 = (t : ℝ) := by exact_mod_cast this
        linarith
      rw [Nat.cast_sub h1, h2]
    have hk1_r : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by push_cast; ring
    rw [ha1_r, hka_r]
    nlinarith [r.2.2, hk1_r]
  have ha1_pos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by positivity
  have hfac_nonneg : 0 ≤ (Nat.choose k a : ℝ) * (r : ℝ) ^ a *
      (1 - (r : ℝ)) ^ (k - (a + 1)) := by
    have h1r : 0 ≤ 1 - (r : ℝ) := sub_nonneg.mpr r.2.2
    have hr0 : 0 ≤ (r : ℝ) := r.2.1
    positivity
  have hprod : ((a + 1 : ℕ) : ℝ) * ((Nat.choose k a : ℝ) * (r : ℝ) ^ a *
      ((1 - (r : ℝ)) ^ (k - (a + 1)) * (1 - (r : ℝ)))) ≤
      ((a + 1 : ℕ) : ℝ) * ((Nat.choose k (a + 1) : ℝ) * ((r : ℝ) ^ a * (r : ℝ)) *
      (1 - (r : ℝ)) ^ (k - (a + 1))) := by
    calc ((a + 1 : ℕ) : ℝ) * ((Nat.choose k a : ℝ) * (r : ℝ) ^ a *
          ((1 - (r : ℝ)) ^ (k - (a + 1)) * (1 - (r : ℝ))))
        = (Nat.choose k a : ℝ) * (r : ℝ) ^ a * (1 - (r : ℝ)) ^ (k - (a + 1)) *
          (((a + 1 : ℕ) : ℝ) * (1 - (r : ℝ))) := by ring
      _ ≤ (Nat.choose k a : ℝ) * (r : ℝ) ^ a * (1 - (r : ℝ)) ^ (k - (a + 1)) *
          (((k - a : ℕ) : ℝ) * (r : ℝ)) :=
          mul_le_mul_of_nonneg_left hmain hfac_nonneg
      _ = (((k - a : ℕ) : ℝ) * (Nat.choose k a : ℝ)) *
          (r : ℝ) ^ a * (r : ℝ) * (1 - (r : ℝ)) ^ (k - (a + 1)) := by ring
      _ = (((a + 1 : ℕ) : ℝ) * (Nat.choose k (a + 1) : ℝ)) *
          (r : ℝ) ^ a * (r : ℝ) * (1 - (r : ℝ)) ^ (k - (a + 1)) := by rw [hchoose_r]
      _ = ((a + 1 : ℕ) : ℝ) * ((Nat.choose k (a + 1) : ℝ) * ((r : ℝ) ^ a * (r : ℝ)) *
          (1 - (r : ℝ)) ^ (k - (a + 1))) := by ring
  exact le_of_mul_le_mul_left hprod ha1_pos

private lemma sum_update_two_eq {n : ℕ} (q : Fin n → unitInterval) {i j : Fin n} (hij : i ≠ j)
    (u v : unitInterval) (huv : (u : ℝ) + (v : ℝ) = (q i : ℝ) + (q j : ℝ)) :
    ∑ l : Fin n, ((Function.update (Function.update q i u) j v) l : ℝ) =
      ∑ l : Fin n, (q l : ℝ) := by
  classical
  have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ hi_mem]
  simp only [Function.update_self, Function.update_of_ne hij]
  have hcongr : ∑ l ∈ (Finset.univ.erase j).erase i,
      ((Function.update (Function.update q i u) j v) l : ℝ) =
      ∑ l ∈ (Finset.univ.erase j).erase i, (q l : ℝ) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    simp only [Finset.mem_erase] at hl
    simp [Function.update_of_ne hl.2.1, Function.update_of_ne hl.1]
  rw [hcongr]
  conv_rhs =>
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ hi_mem]
  linarith

private lemma sum_sq_update_two_sub {n : ℕ} (q : Fin n → unitInterval) {i j : Fin n} (hij : i ≠ j)
    (u v : unitInterval) :
    ∑ l : Fin n, ((Function.update (Function.update q i u) j v) l : ℝ) ^ 2 -
      ∑ l : Fin n, (q l : ℝ) ^ 2 =
      ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) - ((q i : ℝ) ^ 2 + (q j : ℝ) ^ 2) := by
  classical
  have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ hi_mem]
  simp only [Function.update_self, Function.update_of_ne hij]
  have hcongr : ∑ l ∈ (Finset.univ.erase j).erase i,
      ((Function.update (Function.update q i u) j v) l : ℝ) ^ 2 =
      ∑ l ∈ (Finset.univ.erase j).erase i, (q l : ℝ) ^ 2 := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    simp only [Finset.mem_erase] at hl
    simp [Function.update_of_ne hl.2.1, Function.update_of_ne hl.1]
  rw [hcongr]
  have hsplit : ∑ l : Fin n, (q l : ℝ) ^ 2 =
      (q j : ℝ) ^ 2 + ((q i : ℝ) ^ 2 +
        ∑ l ∈ (Finset.univ.erase j).erase i, (q l : ℝ) ^ 2) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ hi_mem]
  rw [hsplit]
  ring

/-- **Binomial majorization for lower-tail probabilities**: for `n ≥ 1`, `p : Fin n → unitInterval`,
and `m ≤ ∑ i, p_i`, the Poisson binomial lower tail `P(S < m)` is bounded above by the
corresponding binomial lower tail `P(Bin(n, p̄) < m)` with equal probabilities
`p̄ = (∑ p_i) / n`. -/
theorem poissonBinomial_Iio_le_binomial_Iio {n : ℕ} (hn : 1 ≤ n)
    (p : Fin n → unitInterval) (m : ℕ) (hm : (m : ℝ) ≤ ∑ i : Fin n, (p i : ℝ)) :
    (poissonBinomialMeasure p).real (Set.Iio m) ≤
      (ProbabilityTheory.binomial n
        ⟨(∑ i : Fin n, (p i : ℝ)) / (n : ℝ),
          div_nonneg (Finset.sum_nonneg fun i _ ↦ (p i).2.1) (Nat.cast_nonneg n),
          div_le_one_of_le₀
            ((Finset.sum_le_sum fun i _ ↦ (p i).2.2).trans (by simp))
            (Nat.cast_nonneg n)⟩).real (Set.Iio m) := by
  classical
  let qbar : unitInterval :=
    ⟨(∑ i : Fin n, (p i : ℝ)) / (n : ℝ),
      div_nonneg (Finset.sum_nonneg fun i _ ↦ (p i).2.1) (Nat.cast_nonneg n),
      div_le_one_of_le₀
        ((Finset.sum_le_sum fun i _ ↦ (p i).2.2).trans (by simp))
        (Nat.cast_nonneg n)⟩
  have hcompl (μ : Measure ℕ) [IsProbabilityMeasure μ] :
      μ.real (Set.Iio m) = 1 - μ.real (Set.Ici m) := by
    have hc : (Set.Ici m : Set ℕ)ᶜ = Set.Iio m := by
      ext x; simp only [Set.mem_compl_iff, Set.mem_Ici, Set.mem_Iio, not_le]
    rw [← hc, probReal_compl_eq_one_sub .of_discrete]
  suffices hIci :
      (ProbabilityTheory.binomial n qbar).real (Set.Ici m) ≤
        (poissonBinomialMeasure p).real (Set.Ici m) by
    rw [hcompl _, hcompl _]
    linarith
  let μ₀ : ℝ := ∑ i : Fin n, (p i : ℝ)
  have hm₀ : (m : ℝ) ≤ μ₀ := hm
  let F : (Fin n → unitInterval) → ℝ := fun r ↦
    (poissonBinomialMeasure r).real (Set.Ici m)
  let G : (Fin n → unitInterval) → ℝ := fun r ↦ ∑ i : Fin n, (r i : ℝ) ^ 2
  let S : Set (Fin n → unitInterval) := {r | ∑ i : Fin n, (r i : ℝ) = μ₀}
  have hF_cont : Continuous F := continuous_poissonBinomialMeasure_real_Ici n m
  have hG_cont : Continuous G := continuous_finsetSum _ fun i _ ↦
    (continuous_subtype_val.comp (continuous_apply i)).pow 2
  have hS_closed : IsClosed S := isClosed_eq
    (continuous_finsetSum _ fun i _ ↦ continuous_subtype_val.comp (continuous_apply i))
    continuous_const
  obtain ⟨q₀, hq₀S, hq₀_min⟩ :=
    hS_closed.isCompact.exists_isMinOn ⟨p, rfl⟩ hF_cont.continuousOn
  let M : Set (Fin n → unitInterval) := {r ∈ S | F r = F q₀}
  have hM_closed : IsClosed M := hS_closed.inter (isClosed_eq hF_cont continuous_const)
  obtain ⟨q, hqM, hq_minG⟩ :=
    hM_closed.isCompact.exists_isMinOn ⟨q₀, hq₀S, rfl⟩ hG_cont.continuousOn
  have hqS : ∑ i : Fin n, (q i : ℝ) = μ₀ := hqM.1
  have hq_minF : ∀ r : Fin n → unitInterval, ∑ i : Fin n, (r i : ℝ) = μ₀ → F q ≤ F r :=
    fun r hr ↦ by
      have h0 := hq₀_min hr
      change F q₀ ≤ F r at h0
      linarith [hqM.2]
  have hF_diff (i j : Fin n) (hij : i ≠ j) (u v : unitInterval)
      (huv : (u : ℝ) + (v : ℝ) = (q i : ℝ) + (q j : ℝ)) :
      let ν := poissonBinomialMeasure
        (fun l : {l : Fin n // l ≠ i ∧ l ≠ j} ↦ q l.1)
      let C₁ := ν.real (Set.Ici (m - 2)) - 2 * ν.real (Set.Ici (m - 1)) + ν.real (Set.Ici m)
      F (Function.update (Function.update q i u) j v) - F q =
        C₁ * ((u : ℝ) * (v : ℝ) - (q i : ℝ) * (q j : ℝ)) := by
    intro ν C₁
    have hq_self : q = Function.update (Function.update q i (q i)) j (q j) := by
      funext l
      by_cases hlj : l = j
      · subst hlj; simp
      · by_cases hli : l = i
        · subst hli; simp [Function.update_of_ne hlj]
        · simp [Function.update_of_ne hlj]
    have h1 := poissonBinomialMeasure_real_Ici_update_two (m := m) q hij u v
    have h2 := poissonBinomialMeasure_real_Ici_update_two (m := m) q hij (q i) (q j)
    rw [← hq_self] at h2
    dsimp only [F, ν, C₁] at h1 h2 ⊢
    rw [h1, h2, huv]
    ring
  have hinterior_eq : ∀ i j : Fin n,
      q i ≠ 0 → q i ≠ 1 → q j ≠ 0 → q j ≠ 1 → q i = q j := by
    intro i j hi0 hi1 hj0 hj1
    by_contra hne
    suffices haux : ∀ i' j' : Fin n, i' ≠ j' →
        (0 : ℝ) < q i' → (q i' : ℝ) < q j' → (q j' : ℝ) < 1 → False by
      have hij : i ≠ j := fun h ↦ hne (congrArg q h)
      have hlt_or : (q i : ℝ) < (q j : ℝ) ∨ (q j : ℝ) < (q i : ℝ) :=
        lt_or_gt_of_ne fun h ↦ hne (Subtype.ext h)
      have hi_pos : (0 : ℝ) < q i := lt_of_le_of_ne (q i).2.1 (fun h ↦ hi0 (Subtype.ext h.symm))
      have hj_pos : (0 : ℝ) < q j := lt_of_le_of_ne (q j).2.1 (fun h ↦ hj0 (Subtype.ext h.symm))
      have hi_lt1 : (q i : ℝ) < 1 := lt_of_le_of_ne (q i).2.2 (fun h ↦ hi1 (Subtype.ext h))
      have hj_lt1 : (q j : ℝ) < 1 := lt_of_le_of_ne (q j).2.2 (fun h ↦ hj1 (Subtype.ext h))
      rcases hlt_or with h | h
      · exact haux i j hij hi_pos h hj_lt1
      · exact haux j i hij.symm hj_pos h hi_lt1
    intro i' j' hij' hi'_pos hi'_lt_j' hj'_lt1
    let δ : ℝ := min (q i' : ℝ) (1 - (q j' : ℝ))
    have hδ_pos : 0 < δ := lt_min hi'_pos (sub_pos.mpr hj'_lt1)
    let u₀ : unitInterval := ⟨((q i' : ℝ) + (q j' : ℝ)) / 2,
      by linarith [(q i').2.1, (q j').2.1], by linarith [(q i').2.2, (q j').2.2]⟩
    let u₁ : unitInterval := ⟨(q i' : ℝ) - δ, sub_nonneg.mpr (min_le_left _ _),
      by linarith [(q i').2.2, hδ_pos]⟩
    let v₁ : unitInterval := ⟨(q j' : ℝ) + δ, by linarith [(q i').2.1, hδ_pos],
      by linarith [min_le_right (q i' : ℝ) (1 - (q j' : ℝ))]⟩
    have hq_mid_S : ∑ l, ((Function.update (Function.update q i' u₀) j' u₀) l : ℝ) = μ₀ :=
      (sum_update_two_eq q hij' u₀ u₀ (by simp [u₀])).trans hqS
    have hq_ext_S : ∑ l, ((Function.update (Function.update q i' u₁) j' v₁) l : ℝ) = μ₀ :=
      (sum_update_two_eq q hij' u₁ v₁ (by simp [u₁, v₁])).trans hqS
    let ν := poissonBinomialMeasure
      (fun l : {l : Fin n // l ≠ i' ∧ l ≠ j'} ↦ q l.1)
    let C₁ : ℝ := ν.real (Set.Ici (m - 2)) - 2 * ν.real (Set.Ici (m - 1)) + ν.real (Set.Ici m)
    have hmid_prod : (q i' : ℝ) * (q j' : ℝ) < (u₀ : ℝ) * (u₀ : ℝ) := by
      dsimp [u₀]; have := sq_pos_of_ne_zero (sub_ne_zero.mpr hi'_lt_j'.ne'); linarith
    have hext_prod : (u₁ : ℝ) * (v₁ : ℝ) < (q i' : ℝ) * (q j' : ℝ) := by
      dsimp [u₁, v₁]; nlinarith
    have hC1_ge : 0 ≤ C₁ * ((u₀ : ℝ) * (u₀ : ℝ) - (q i' : ℝ) * (q j' : ℝ)) := by
      rw [← hF_diff i' j' hij' u₀ u₀ (by simp [u₀])]
      exact sub_nonneg.mpr (hq_minF _ hq_mid_S)
    have hC1_le : 0 ≤ C₁ * ((u₁ : ℝ) * (v₁ : ℝ) - (q i' : ℝ) * (q j' : ℝ)) := by
      rw [← hF_diff i' j' hij' u₁ v₁ (by simp [u₁, v₁])]
      exact sub_nonneg.mpr (hq_minF _ hq_ext_S)
    have hC1_zero : C₁ = 0 := by
      rcases lt_trichotomy C₁ 0 with hneg | hzero | hpos
      · linarith [mul_neg_of_neg_of_pos hneg (sub_pos.mpr hmid_prod)]
      · exact hzero
      · linarith [mul_neg_of_pos_of_neg hpos (sub_neg.mpr hext_prod)]
    have hF_mid_eq :
        F (Function.update (Function.update q i' u₀) j' u₀) = F q₀ := by
      have hd := hF_diff i' j' hij' u₀ u₀ (by simp [u₀])
      change F (Function.update (Function.update q i' u₀) j' u₀) - F q =
        C₁ * ((u₀ : ℝ) * (u₀ : ℝ) - (q i' : ℝ) * (q j' : ℝ)) at hd
      rw [hC1_zero, zero_mul, sub_eq_zero] at hd
      exact hd.trans hqM.2
    have hG_dec : G (Function.update (Function.update q i' u₀) j' u₀) < G q := by
      have hd := sum_sq_update_two_sub q hij' u₀ u₀
      change G (Function.update (Function.update q i' u₀) j' u₀) - G q =
        ((u₀ : ℝ) ^ 2 + (u₀ : ℝ) ^ 2) - ((q i' : ℝ) ^ 2 + (q j' : ℝ) ^ 2) at hd
      have hsq : ((u₀ : ℝ) ^ 2 + (u₀ : ℝ) ^ 2) < ((q i' : ℝ) ^ 2 + (q j' : ℝ) ^ 2) := by
        dsimp [u₀]; have := sq_pos_of_ne_zero (sub_ne_zero.mpr hi'_lt_j'.ne'); linarith
      linarith
    exact absurd (hq_minG ⟨hq_mid_S, hF_mid_eq⟩) (not_le_of_gt hG_dec)
  have hex_r : ∃ r : unitInterval, ∀ i : Fin n, q i = 0 ∨ q i = 1 ∨ q i = r := by
    by_cases h : ∃ i : Fin n, q i ≠ 0 ∧ q i ≠ 1
    · obtain ⟨i₀, hi₀0, hi₀1⟩ := h
      refine ⟨q i₀, fun i ↦ ?_⟩
      by_cases h0 : q i = 0
      · exact Or.inl h0
      · by_cases h1 : q i = 1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (hinterior_eq i i₀ h0 h1 hi₀0 hi₀1))
    · push Not at h
      refine ⟨0, fun i ↦ ?_⟩
      by_cases h0 : q i = 0
      · exact Or.inl h0
      · exact Or.inr (Or.inl (h i h0))
  obtain ⟨r, hr⟩ := hex_r
  have h_all_eq : ∀ i j : Fin n, q i = q j := by
    intro i j
    by_contra hne
    have hmid_step (a b : Fin n) (hab : a ≠ b) (hneq : q a ≠ q b)
        (hC1_nonpos :
          let ν := poissonBinomialMeasure
            (fun l : {l : Fin n // l ≠ a ∧ l ≠ b} ↦ q l.1)
          ν.real (Set.Ici (m - 2)) - 2 * ν.real (Set.Ici (m - 1)) + ν.real (Set.Ici m) ≤ 0) :
        False := by
      let u₀ : unitInterval := ⟨((q a : ℝ) + (q b : ℝ)) / 2,
        by linarith [(q a).2.1, (q b).2.1], by linarith [(q a).2.2, (q b).2.2]⟩
      have hq_mid_S : ∑ l, ((Function.update (Function.update q a u₀) b u₀) l : ℝ) = μ₀ :=
        (sum_update_two_eq q hab u₀ u₀ (by simp [u₀])).trans hqS
      have hmid_prod : (q a : ℝ) * (q b : ℝ) < (u₀ : ℝ) * (u₀ : ℝ) := by
        dsimp [u₀]
        have hval_ne : (q a : ℝ) ≠ (q b : ℝ) := fun h ↦ hneq (Subtype.ext h)
        have := sq_pos_of_ne_zero (sub_ne_zero.mpr hval_ne)
        linarith
      have hd := hF_diff a b hab u₀ u₀ (by simp [u₀])
      have hFle : F (Function.update (Function.update q a u₀) b u₀) ≤ F q := by
        have hmul :
            (let ν := poissonBinomialMeasure
              (fun l : {l : Fin n // l ≠ a ∧ l ≠ b} ↦ q l.1)
             ν.real (Set.Ici (m - 2)) - 2 * ν.real (Set.Ici (m - 1)) + ν.real (Set.Ici m)) *
              ((u₀ : ℝ) * (u₀ : ℝ) - (q a : ℝ) * (q b : ℝ)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hC1_nonpos (sub_nonneg.mpr hmid_prod.le)
        linarith
      have hFeq : F (Function.update (Function.update q a u₀) b u₀) = F q₀ :=
        le_antisymm (hqM.2 ▸ hFle) (hq₀_min hq_mid_S)
      have hG_dec : G (Function.update (Function.update q a u₀) b u₀) < G q := by
        have hdG := sum_sq_update_two_sub q hab u₀ u₀
        change G (Function.update (Function.update q a u₀) b u₀) - G q =
          ((u₀ : ℝ) ^ 2 + (u₀ : ℝ) ^ 2) - ((q a : ℝ) ^ 2 + (q b : ℝ) ^ 2) at hdG
        have hval_ne : (q a : ℝ) ≠ (q b : ℝ) := fun h ↦ hneq (Subtype.ext h)
        have hsq : ((u₀ : ℝ) ^ 2 + (u₀ : ℝ) ^ 2) < ((q a : ℝ) ^ 2 + (q b : ℝ) ^ 2) := by
          dsimp [u₀]; have := sq_pos_of_ne_zero (sub_ne_zero.mpr hval_ne); linarith
        linarith
      exact absurd (hq_minG ⟨hq_mid_S, hFeq⟩) (not_le_of_gt hG_dec)
    have hno_one_and_other : ∀ a b : Fin n, q a = 1 → q b ≠ 1 → False := by
      intro a b ha1 hb1
      have hab : a ≠ b := fun h ↦ hb1 (h ▸ ha1)
      apply hmid_step a b hab (by rw [ha1]; exact hb1.symm)
      dsimp only
      let qsub : {l : Fin n // l ≠ a ∧ l ≠ b} → unitInterval := fun l ↦ q l.1
      have hr_sub : ∀ l : {l : Fin n // l ≠ a ∧ l ≠ b},
          qsub l = 0 ∨ qsub l = 1 ∨ qsub l = r := fun l ↦ hr l.1
      let c₁ : ℕ := (Finset.univ.filter fun l : {l : Fin n // l ≠ a ∧ l ≠ b} ↦ qsub l = 1).card
      let k : ℕ := (Finset.univ.filter fun l : {l : Fin n // l ≠ a ∧ l ≠ b} ↦
        qsub l ≠ 0 ∧ qsub l ≠ 1).card
      have hbin_eq (t : ℕ) :
          (poissonBinomialMeasure qsub).real (Set.Ici t) =
            Bin(k, r).real (Set.Ici (t - c₁)) :=
        poissonBinomialMeasure_eq_binomial_add_const qsub r hr_sub
      have hsum_qsub : ∑ l : {l : Fin n // l ≠ a ∧ l ≠ b}, (qsub l : ℝ) =
          (c₁ : ℝ) + (k : ℝ) * (r : ℝ) := by
        let S₁ := Finset.univ.filter fun l : {l : Fin n // l ≠ a ∧ l ≠ b} ↦ qsub l = 1
        let S₂ := Finset.univ.filter fun l : {l : Fin n // l ≠ a ∧ l ≠ b} ↦
          qsub l ≠ 0 ∧ qsub l ≠ 1
        have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun l hl1 hl2 ↦
          (Finset.mem_filter.mp hl2).2.2 (Finset.mem_filter.mp hl1).2
        rw [← Finset.sum_subset (Finset.subset_univ (S₁ ∪ S₂)), Finset.sum_union hdisj]
        · have hs1 : ∑ l ∈ S₁, (qsub l : ℝ) = (c₁ : ℝ) := by
            have heq : ∀ l ∈ S₁, (qsub l : ℝ) = 1 := fun l hl ↦ by
              rw [(Finset.mem_filter.mp hl).2]; simp
            rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hs2 : ∑ l ∈ S₂, (qsub l : ℝ) = (k : ℝ) * (r : ℝ) := by
            have heq : ∀ l ∈ S₂, (qsub l : ℝ) = (r : ℝ) := fun l hl ↦ by
              have hp := (Finset.mem_filter.mp hl).2
              rcases hr_sub l with h0 | h1' | hrr
              · exact absurd h0 hp.1
              · exact absurd h1' hp.2
              · rw [hrr]
            rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
          rw [hs1, hs2]
        · intro l _ hl
          simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            not_or, not_and, not_not] at hl
          have h0 : qsub l = 0 := by by_contra hne'; exact hl.1 (hl.2 hne')
          rw [h0]; simp
      have hsum_rel : ∑ l : {l : Fin n // l ≠ a ∧ l ≠ b}, (qsub l : ℝ) +
          (q a : ℝ) + (q b : ℝ) = μ₀ := by
        have hi_mem : a ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩
        have hsub_sum : ∑ l : {l : Fin n // l ≠ a ∧ l ≠ b}, (qsub l : ℝ) =
            ∑ l ∈ (Finset.univ.erase b).erase a, (q l : ℝ) :=
          (Finset.sum_subtype ((Finset.univ.erase b).erase a) (by simp [and_comm])
            (fun l ↦ (q l : ℝ))).symm
        rw [hsub_sum, ← hqS]
        conv_rhs =>
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b),
            ← Finset.add_sum_erase _ _ hi_mem]
        ring
      have hqb_le : (q b : ℝ) ≤ (r : ℝ) := by
        rcases hr b with h0 | h1' | hrr
        · rw [h0]; exact r.2.1
        · exact absurd h1' hb1
        · rw [hrr]
      have hm_bound : (m : ℝ) ≤ (c₁ : ℝ) + 1 + ((k + 1 : ℕ) : ℝ) * (r : ℝ) := by
        have hqa1 : (q a : ℝ) = 1 := by rw [ha1]; simp
        have hk1 : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by push_cast; ring
        rw [hk1]
        linarith [hm₀]
      rw [hbin_eq (m - 2), hbin_eq (m - 1), hbin_eq m]
      by_cases hmc : m ≤ c₁
      · have h0 : m - 2 - c₁ = 0 := by omega
        have h1 : m - 1 - c₁ = 0 := by omega
        have h2 : m - c₁ = 0 := by omega
        rw [h0, h1, h2]
        ring_nf
        exact le_rfl
      · have hmc_gt : c₁ < m := Nat.lt_of_not_ge hmc
        have hsub1 : m - 1 - c₁ = (m - c₁) - 1 := by omega
        have hsub2 : m - 2 - c₁ = (m - c₁) - 2 := by omega
        rw [hsub1, hsub2]
        refine binomial_second_diff_nonpos ?_ ?_
        · rw [Nat.cast_sub hmc_gt.le]
          linarith
        · intro h2t
          by_contra hge1
          have hr1_eq : (r : ℝ) = 1 := le_antisymm r.2.2 (not_lt.mp hge1)
          have hr_one : r = 1 := Subtype.ext hr1_eq
          have hk0 : k = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro l _ hne'
            rcases hr_sub l with h0 | h1' | hrr
            · exact hne'.1 h0
            · exact hne'.2 h1'
            · exact hne'.2 (hrr.trans hr_one)
          have hqb0 : q b = 0 := by
            rcases hr b with h0 | h1' | hrr
            · exact h0
            · exact absurd h1' hb1
            · exact absurd (hrr.trans hr_one) hb1
          have hqb0_r : (q b : ℝ) = 0 := by rw [hqb0]; simp
          have hqa1 : (q a : ℝ) = 1 := by rw [ha1]; simp
          have hm_le : (m : ℝ) ≤ (c₁ : ℝ) + 1 := by
            rw [hk0, Nat.cast_zero, zero_mul, add_zero] at hsum_qsub
            linarith [hm₀]
          have hm_nat : m ≤ c₁ + 1 := by exact_mod_cast hm_le
          omega
    by_cases hex1 : ∃ a : Fin n, q a = 1
    · obtain ⟨a, ha1⟩ := hex1
      have hi1 : q i = 1 := by by_contra h; exact hno_one_and_other a i ha1 h
      have hj1 : q j = 1 := by by_contra h; exact hno_one_and_other a j ha1 h
      exact hne (hi1.trans hj1.symm)
    · push Not at hex1
      obtain ⟨a, ha0, ha_eq⟩ : ∃ a : Fin n, q a ≠ 0 ∧ q a = r := by
        by_cases hi0 : q i = 0
        · have hj0 : q j ≠ 0 := fun h ↦ hne (hi0.trans h.symm)
          refine ⟨j, hj0, ?_⟩
          rcases hr j with h0 | h1' | hrr
          · exact absurd h0 hj0
          · exact absurd h1' (hex1 j)
          · exact hrr
        · refine ⟨i, hi0, ?_⟩
          rcases hr i with h0 | h1' | hrr
          · exact absurd h0 hi0
          · exact absurd h1' (hex1 i)
          · exact hrr
      have hno_zero_and_r : ∀ a b : Fin n, q a = 0 → q b ≠ 0 → False := by
        intro a b ha0' hb0'
        have hab : a ≠ b := fun h ↦ hb0' (h ▸ ha0')
        apply hmid_step a b hab (by rw [ha0']; exact hb0'.symm)
        dsimp only
        let qsub : {l : Fin n // l ≠ a ∧ l ≠ b} → unitInterval := fun l ↦ q l.1
        have hr_sub : ∀ l : {l : Fin n // l ≠ a ∧ l ≠ b},
            qsub l = 0 ∨ qsub l = 1 ∨ qsub l = r := fun l ↦ hr l.1
        have hc₁_zero : (Finset.univ.filter fun l : {l : Fin n // l ≠ a ∧ l ≠ b} ↦
            qsub l = 1).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro l _
          exact hex1 l.1
        let k : ℕ := (Finset.univ.filter fun l : {l : Fin n // l ≠ a ∧ l ≠ b} ↦
          qsub l ≠ 0 ∧ qsub l ≠ 1).card
        have hbin_eq (t : ℕ) :
            (poissonBinomialMeasure qsub).real (Set.Ici t) =
              Bin(k, r).real (Set.Ici t) := by
          have h := poissonBinomialMeasure_eq_binomial_add_const (m := t) qsub r hr_sub
          dsimp only at h
          rw [hc₁_zero, Nat.sub_zero] at h
          exact h
        have hsum_qsub : ∑ l : {l : Fin n // l ≠ a ∧ l ≠ b}, (qsub l : ℝ) =
            (k : ℝ) * (r : ℝ) := by
          let S₂ := Finset.univ.filter fun l : {l : Fin n // l ≠ a ∧ l ≠ b} ↦
            qsub l ≠ 0 ∧ qsub l ≠ 1
          rw [← Finset.sum_subset (Finset.subset_univ S₂)]
          · have heq : ∀ l ∈ S₂, (qsub l : ℝ) = (r : ℝ) := fun l hl ↦ by
              have hp := (Finset.mem_filter.mp hl).2
              rcases hr_sub l with h0 | h1' | hrr
              · exact absurd h0 hp.1
              · exact absurd h1' hp.2
              · rw [hrr]
            rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
          · intro l _ hl
            simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hl
            have h0 : qsub l = 0 := by by_contra hne'; exact hex1 l.1 (hl hne')
            rw [h0]; simp
        have hsum_rel : ∑ l : {l : Fin n // l ≠ a ∧ l ≠ b}, (qsub l : ℝ) +
            (q a : ℝ) + (q b : ℝ) = μ₀ := by
          have hi_mem : a ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩
          have hsub_sum : ∑ l : {l : Fin n // l ≠ a ∧ l ≠ b}, (qsub l : ℝ) =
              ∑ l ∈ (Finset.univ.erase b).erase a, (q l : ℝ) :=
            (Finset.sum_subtype ((Finset.univ.erase b).erase a) (by simp [and_comm])
              (fun l ↦ (q l : ℝ))).symm
          rw [hsub_sum, ← hqS]
          conv_rhs =>
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b),
              ← Finset.add_sum_erase _ _ hi_mem]
          ring
        have hqb_le : (q b : ℝ) ≤ (r : ℝ) := by
          rcases hr b with h0 | h1' | hrr
          · rw [h0]; exact r.2.1
          · exact absurd h1' (hex1 b)
          · rw [hrr]
        have hm_bound : (m : ℝ) - 1 ≤ ((k + 1 : ℕ) : ℝ) * (r : ℝ) := by
          have hqa0 : (q a : ℝ) = 0 := by rw [ha0']; simp
          have hk1 : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by push_cast; ring
          rw [hk1]
          linarith [hm₀]
        rw [hbin_eq (m - 2), hbin_eq (m - 1), hbin_eq m]
        refine binomial_second_diff_nonpos hm_bound fun _ ↦ ?_
        have hbr : q b = r := by
          rcases hr b with h0 | h1' | hrr
          · exact absurd h0 hb0'
          · exact absurd h1' (hex1 b)
          · exact hrr
        rw [← hbr]
        exact lt_of_le_of_ne (q b).2.2 fun h ↦ hex1 b (Subtype.ext h)
      have hi_nz : q i ≠ 0 := fun h ↦ hno_zero_and_r i a h ha0
      have hj_nz : q j ≠ 0 := fun h ↦ hno_zero_and_r j a h ha0
      have hi_r : q i = r := by
        rcases hr i with h0 | h1' | hrr
        · exact absurd h0 hi_nz
        · exact absurd h1' (hex1 i)
        · exact hrr
      have hj_r : q j = r := by
        rcases hr j with h0 | h1' | hrr
        · exact absurd h0 hj_nz
        · exact absurd h1' (hex1 j)
        · exact hrr
      exact hne (hi_r.trans hj_r.symm)
  have hq_const : q = fun _ : Fin n ↦ qbar := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 1 ≤ n)
    have hq_val : ∀ i : Fin n, (q i : ℝ) = μ₀ / (n : ℝ) := by
      intro i
      have hsum_eq : (n : ℝ) * (q i : ℝ) = μ₀ := by
        have hconst : ∑ l : Fin n, (q l : ℝ) = ∑ _ : Fin n, (q i : ℝ) :=
          Finset.sum_congr rfl fun l _ ↦ congrArg Subtype.val (h_all_eq l i)
        rw [hconst, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hqS
        exact hqS
      exact eq_div_of_mul_eq hn_pos.ne' (by linarith)
    funext i
    exact Subtype.ext (hq_val i)
  have hFq_eq : F q = (ProbabilityTheory.binomial n qbar).real (Set.Ici m) := by
    dsimp only [F]
    rw [hq_const, poissonBinomialMeasure_const, Fintype.card_fin]
  calc (ProbabilityTheory.binomial n qbar).real (Set.Ici m)
      = F q := hFq_eq.symm
    _ ≤ F p := hq_minF p rfl

private lemma poissonBinomialMeasure_real_Iio_lt_half_of_eq_sum {n m : ℕ}
    (p : Fin n → unitInterval) (hm : (m : ℝ) = ∑ i : Fin n, (p i : ℝ)) :
    (poissonBinomialMeasure p).real (Set.Iio m) < 1 / 2 := by
  by_cases hm0 : m = 0
  · subst hm0
    simp
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn' : n = 0 := by omega
    subst hn'
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hm
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    linarith
  have hmn_le : m ≤ n := by
    have hle : (m : ℝ) ≤ (n : ℝ) := by
      rw [hm]
      exact (Finset.sum_le_sum fun i _ ↦ (p i).2.2).trans (by simp)
    exact_mod_cast hle
  by_cases hmn_eq : m = n
  · subst hmn_eq
    have hp_one : ∀ i : Fin m, p i = 1 := by
      intro i
      by_contra hne
      have hlt : (p i : ℝ) < 1 := lt_of_le_of_ne (p i).2.2 (fun h ↦ hne (Subtype.ext h))
      have hsum_lt : ∑ j : Fin m, (p j : ℝ) < (m : ℝ) := by
        calc ∑ j : Fin m, (p j : ℝ)
            < ∑ _ : Fin m, (1 : ℝ) :=
              Finset.sum_lt_sum (fun j _ ↦ (p j).2.2) ⟨i, Finset.mem_univ i, hlt⟩
          _ = (m : ℝ) := by simp
      linarith
    have hp_const : p = fun _ : Fin m ↦ 1 := funext hp_one
    rw [hp_const, poissonBinomialMeasure_const, Fintype.card_fin]
    have hcompl : (ProbabilityTheory.binomial m 1).real (Set.Iio m) =
        1 - (ProbabilityTheory.binomial m 1).real (Set.Ici m) := by
      have hc : (Set.Ici m : Set ℕ)ᶜ = Set.Iio m := by
        ext x; simp only [Set.mem_compl_iff, Set.mem_Ici, Set.mem_Iio, not_le]
      rw [← hc, probReal_compl_eq_one_sub .of_discrete]
    have hself : (1 : ℝ) ≤ (ProbabilityTheory.binomial m 1).real (Set.Ici m) := by
      have hsub : ({m} : Set ℕ) ⊆ Set.Ici m := by simp
      calc (1 : ℝ) = (ProbabilityTheory.binomial m 1).real {m} := by
            rw [ProbabilityTheory.binomial_real_self]; simp
        _ ≤ (ProbabilityTheory.binomial m 1).real (Set.Ici m) :=
            measureReal_mono hsub
    linarith
  have hmn_lt : m < n := Nat.lt_of_le_of_ne hmn_le hmn_eq
  let qbar : unitInterval :=
    ⟨(∑ i : Fin n, (p i : ℝ)) / (n : ℝ),
      div_nonneg (Finset.sum_nonneg fun i _ ↦ (p i).2.1) (Nat.cast_nonneg n),
      div_le_one_of_le₀
        ((Finset.sum_le_sum fun i _ ↦ (p i).2.2).trans (by simp))
        (Nat.cast_nonneg n)⟩
  have hqbar_eq : (qbar : ℝ) = (m : ℝ) / (n : ℝ) := by
    change (∑ i : Fin n, (p i : ℝ)) / (n : ℝ) = (m : ℝ) / (n : ℝ)
    rw [hm]
  have hle_bin := poissonBinomial_Iio_le_binomial_Iio hn_pos p m hm.le
  have hbin_Ici : 1 / 2 < (ProbabilityTheory.binomial n qbar).real (Set.Ici m) :=
    ProbabilityTheory.one_half_lt_binomial_real_Ici_of_eq_div hm_pos hmn_lt hqbar_eq
  have hbin_Iio : (ProbabilityTheory.binomial n qbar).real (Set.Iio m) < 1 / 2 := by
    have hc : (Set.Ici m : Set ℕ)ᶜ = Set.Iio m := by
      ext x; simp only [Set.mem_compl_iff, Set.mem_Ici, Set.mem_Iio, not_le]
    have hcomp : (ProbabilityTheory.binomial n qbar).real (Set.Iio m) =
        1 - (ProbabilityTheory.binomial n qbar).real (Set.Ici m) := by
      rw [← hc, probReal_compl_eq_one_sub .of_discrete]
    linarith
  exact hle_bin.trans_lt hbin_Iio

private lemma poissonBinomialMeasure_symm_Iio {n m : ℕ} (hmn : m ≤ n)
    (p : Fin n → unitInterval) :
    (poissonBinomialMeasure (fun i ↦ unitInterval.symm (p i))).real
        (Set.Iio (n - m)) =
      1 - (poissonBinomialMeasure p).real (Set.Iic m) := by
  classical
  have hcompl : 1 - (poissonBinomialMeasure p).real (Set.Iic m) =
      (poissonBinomialMeasure p).real (Set.Ioi m) := by
    have hc : (Set.Iic m : Set ℕ)ᶜ = Set.Ioi m := by
      ext x; simp only [Set.mem_compl_iff, Set.mem_Iic, Set.mem_Ioi, not_le]
    rw [← hc, probReal_compl_eq_one_sub .of_discrete]
  rw [hcompl, measureReal_def, measureReal_def,
    poissonBinomialMeasure_apply, poissonBinomialMeasure_apply,
    ENNReal.toReal_sum (by simp), ENNReal.toReal_sum (by simp)]
  simp only [ENNReal.coe_toReal, Set.mem_Iio, Set.mem_Ioi]
  refine Finset.sum_bij (fun s _ ↦ sᶜ) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    rw [Finset.card_compl, Fintype.card_fin]
    have hcard : s.card ≤ n := (Finset.card_le_univ s).trans (by simp)
    omega
  · intro s₁ _ s₂ _ h
    exact compl_inj_iff.mp h
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine ⟨sᶜ, ?_, compl_compl s⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Finset.card_compl, Fintype.card_fin]
    have hcard : s.card ≤ n := (Finset.card_le_univ s).trans (by simp)
    omega
  · intro s _
    congr 1
    simp only [poissonBinomialWeight_def, compl_compl, unitInterval.symm_symm]
    ring

/-- **Theorem 16**: if `S` is a Poisson binomial random variable with integer
expectation `E[S] = m ∈ ℕ`, then `m` is the unique strict median of `S`, i.e.,
`P(S < m) < 1 / 2 < P(S ≤ m)`. -/
theorem poissonBinomial_median_strict {n m : ℕ}
    (p : Fin n → unitInterval) (hm : (m : ℝ) = ∑ i : Fin n, (p i : ℝ)) :
    (poissonBinomialMeasure p).real {j | j < m} < 1 / 2 ∧
      1 / 2 < (poissonBinomialMeasure p).real {j | j ≤ m} := by
  have hlt : (poissonBinomialMeasure p).real {j | j < m} < 1 / 2 := by
    simpa [Set.Iio_def] using poissonBinomialMeasure_real_Iio_lt_half_of_eq_sum p hm
  refine ⟨hlt, ?_⟩
  have hmn : m ≤ n := by
    have hle : (m : ℝ) ≤ (n : ℝ) := by
      rw [hm]
      exact (Finset.sum_le_sum fun i _ ↦ (p i).2.2).trans (by simp)
    exact_mod_cast hle
  let q : Fin n → unitInterval := fun i ↦ unitInterval.symm (p i)
  have hq_sum : ((n - m : ℕ) : ℝ) = ∑ i : Fin n, (q i : ℝ) := by
    rw [Nat.cast_sub hmn, hm]
    simp only [q, unitInterval.coe_symm_eq, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, mul_one]
  have hq_lt := poissonBinomialMeasure_real_Iio_lt_half_of_eq_sum q hq_sum
  rw [poissonBinomialMeasure_symm_Iio hmn p] at hq_lt
  change 1 / 2 < (poissonBinomialMeasure p).real (Set.Iic m)
  linarith

end

end Papers.arxiv_1402_0092
