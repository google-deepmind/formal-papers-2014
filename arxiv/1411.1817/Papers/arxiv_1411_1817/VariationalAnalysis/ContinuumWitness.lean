module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathanial Burch, Marta D'Elia, R. B.
   Lehoucq, "The exit-time problem for a Markov jump process", arXiv:1411.1817 (v1),
   https://arxiv.org/abs/1411.1817, DOI: https://doi.org/10.1140/epjst/e2014-02331-7. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1411_1817.VariationalAnalysis

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuum Coercive Benchmark Witness and Section 9 Formalization Notes

This module constructs an explicit continuum coercive benchmark witness on $\Omega = (0, 1)$,
$\lambda = 1$, $\Omega_{\mathcal{I}} = (-1, 2) \setminus (0, 1)$ for Section 9 of Nathanial
Burch, Marta D'Elia, and R. B. Lehoucq, *The exit-time problem for a Markov jump process*
(`arXiv:1411.1817v1`, Eur. Phys. J. Spec. Top. 223, 3257–3271, 2014) under standard Lean axioms,
and provides Lean counterexamples refuting the Section 9 typographic discrepancies.

## Main declarations

* **Benchmark domain and bilinear form**: `benchVarOmega`, `benchVarOmegaI`, `benchVarSPos`,
  `benchVarSLt`, `benchVarBilinForm`, `benchVarBilinForm_symm`, `benchVarBilinForm_coercive`,
  `benchVarCoercivityConstant_eq` ($\sigma = \frac{1}{5}$), `benchVarU`
  ($w_1 = \mathbf{1}_{(0, 1)}$), and `benchRhsOne`.
* **Constructed parabolic semigroup witness**: `benchVarEnergyToLpOmega_denseRange`,
  `benchVarParabolicSemigroup`, and `benchVarParabolicSemigroup_decay` ($\lambda_0 = \frac{3}{5}$).
* **Truncated fractional Sobolev witness (`diam Ω > λ`)**: `benchTruncFracOmega`,
  `benchTruncFracOmegaI`, `benchTruncFracAlpha`, `benchTruncFracU`, and
  `exists_witness_truncatedFractionalSobolev_nonlocalEnergySpace`.
* **Joint non-vacuity and Section 9 formalization counterexamples**:
  `exists_witness_variationalAnalysis_real` and `not_section9_raw_displays_sound`.

## Source correspondence

* Section 9, Eqs. (19)–(20), quadratic energy minimization (line 542), Rayleigh coercivity
  constant $\sigma$ (unnumbered display, line 548), parabolic semigroup generation and $L^2$-decay
  (lines 519, 550), and finite-range truncated fractional Sobolev identification (line 534):
  `benchVarBilinForm`, `benchVarBilinForm_coercive`, `benchVarCoercivityConstant_eq`,
  `benchVarParabolicSemigroup_decay`, `exists_witness_variationalAnalysis_real`, and
  `exists_witness_truncatedFractionalSobolev_nonlocalEnergySpace`.

## Formalization notes

* Section 9 of `rblehou-bcmg14-paper.tex` (`arXiv:1411.1817v1`),
  lines 526 (Eq. (20)) and 548 (unnumbered display): line 526 omits the integration-by-parts
  minus sign relative to $\mathcal{A}^\ast u = b$ (and prints $u\,b$ instead of $v\,b$), and
  line 548 prints $(u, v)_V$ instead of $(v, v)_V$ in the Rayleigh denominator. Both discrepancies
  are refuted on nonzero elements of $V$ in `not_section9_raw_displays_sound` and documented in
  `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_1411_1817

open _root_.Filter _root_.MeasureTheory Set PDE TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace Topology

section ContinuumWitnessAndErrata

/-- Benchmark domain $\Omega = (0, 1) \subset \mathbb{R}$ for the variational exit-time witness. -/
def benchVarOmega : Set ℝ := Ioo 0 1

/-- Interaction domain $\Omega_{\mathcal{I}} = (-1, 2) \setminus (0, 1)$ for $\lambda = 1$. -/
def benchVarOmegaI : Set ℝ := interactionDomain benchVarOmega 1

private lemma benchVarOmega_eq : benchVarOmega = Ioo (0 : ℝ) 1 := rfl

private lemma benchInitDensity_eq (x : ℝ) :
    benchInitDensity x = if x ∈ Ioo (0 : ℝ) 1 then 1 else 0 := by rw [benchInitDensity_apply]

private lemma benchMoment_one_eq : benchMoment 1 = benchInitDensity := by
  ext x
  rw [benchMoment_apply, benchInitDensity_apply]
  simp

private lemma benchVarOmegaI_eq : benchVarOmegaI = Ioo (-1 : ℝ) 2 \ Ioo 0 1 := by
  have h := interactionDomain_Ioo (a := 0) (b := 1) (lam := 1) zero_lt_one one_pos
  norm_num at h
  exact h

private lemma benchVarUnion_eq : benchVarOmega ∪ benchVarOmegaI = Ioo (-1 : ℝ) 2 := by
  have h := union_interactionDomain_Ioo (a := 0) (b := 1) (lam := 1) zero_lt_one one_pos
  norm_num at h
  exact h

private lemma benchVarDisjoint : Disjoint benchVarOmega benchVarOmegaI :=
  disjoint_interactionDomain benchVarOmega 1

private lemma benchVarMeasOmega : MeasurableSet benchVarOmega := measurableSet_Ioo

private lemma benchVarMeasOmegaI : MeasurableSet benchVarOmegaI :=
  measurableSet_interactionDomain measurableSet_Ioo 1

/-- Positive Lebesgue measure of `benchVarOmega ∪ benchVarOmegaI = (-1, 2)`. -/
theorem benchVarSPos : 0 < volume (benchVarOmega ∪ benchVarOmegaI) := by
  rw [benchVarUnion_eq, Real.volume_Ioo]
  norm_num

/-- Finite Lebesgue measure of `benchVarOmega ∪ benchVarOmegaI = (-1, 2)`. -/
theorem benchVarSLt : volume (benchVarOmega ∪ benchVarOmegaI) < ⊤ := by
  rw [benchVarUnion_eq]
  exact measure_Ioo_lt_top

private lemma benchVarSReal : volume.real (benchVarOmega ∪ benchVarOmegaI) = 3 := by
  rw [benchVarUnion_eq, Measure.real_def, Real.volume_Ioo]
  norm_num

private lemma setIntegral_Ioo_one (a b : ℝ) (hab : a ≤ b) :
    ∫ _ in Ioo a b, (1 : ℝ) ∂volume = b - a := by
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma setIntegral_Ioo_indicator_const (S : Set ℝ) (a b c : ℝ) (hab : a ≤ b)
    (hsub : Ioo a b ⊆ S) :
    ∫ y in S, (Ioo a b).indicator (fun _ ↦ c) y ∂volume = (b - a) * c := by
  rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub, setIntegral_const,
    smul_eq_mul, Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma benchVarDiffMeas :
    AEStronglyMeasurable (Function.uncurry benchDiffusivity)
      ((volume.restrict (benchVarOmega ∪ benchVarOmegaI)).prod
        (volume.restrict (benchVarOmega ∪ benchVarOmegaI))) := by
  simp_rw [Function.uncurry_def, benchDiffusivity_def]
  exact aestronglyMeasurable_const

private lemma benchVarDiffBound :
    ∀ᵐ z ∂((volume.restrict (benchVarOmega ∪ benchVarOmegaI)).prod
      (volume.restrict (benchVarOmega ∪ benchVarOmegaI))),
      ‖benchDiffusivity z.1 z.2‖ ≤ (1 / 2 : ℝ) :=
  .of_forall fun _ ↦ by
    rw [benchDiffusivity_def, norm_smul, ContinuousLinearMap.norm_id, Real.norm_of_nonneg] <;>
      norm_num

private lemma benchVarDriftMeas :
    AEStronglyMeasurable
      (fun z : ℝ × ℝ ↦ ⟪(0 : ℝ → ℝ → ℝ) z.1 z.2, benchSignKernel z.1 z.2⟫_ℝ)
      ((volume.restrict (benchVarOmega ∪ benchVarOmegaI)).prod
        (volume.restrict (benchVarOmega ∪ benchVarOmegaI))) := by
  simpa using aestronglyMeasurable_const

private lemma benchVarDriftL2 :
    MemLp (fun z : ℝ × ℝ ↦ ⟪(0 : ℝ → ℝ → ℝ) z.1 z.2, benchSignKernel z.1 z.2⟫_ℝ) 2
      ((volume.restrict (benchVarOmega ∪ benchVarOmegaI)).prod
        (volume.restrict (benchVarOmega ∪ benchVarOmegaI))) := by
  simp

private lemma benchVarDriftRow :
    ∀ᵐ x ∂volume.restrict benchVarOmega,
      ∫⁻ y in benchVarOmega ∪ benchVarOmegaI,
        ‖⟪(0 : ℝ → ℝ → ℝ) x y, benchSignKernel x y⟫_ℝ‖ₑ ∂volume ≤ ENNReal.ofReal 0 :=
  .of_forall fun _ ↦ by simp

/-- Continuous bilinear form $a(u, v)$ on `NonlocalEnergySpace benchVarOmega benchVarOmegaI
volume benchSignKernel` induced by $\boldsymbol{\Theta} = \frac{1}{2} I$,
$\boldsymbol{\mu} = 0$, and $\alpha(x, y) = \mathbf{1}_{|x - y| < 1} \mathrm{sgn}(y - x)$. -/
def benchVarBilinForm :
    NonlocalEnergySpace benchVarOmega benchVarOmegaI volume benchSignKernel →L[ℝ]
      NonlocalEnergySpace benchVarOmega benchVarOmegaI volume benchSignKernel →L[ℝ] ℝ :=
  nonlocalBilinForm benchVarDisjoint benchVarMeasOmegaI
    benchVarSPos benchVarSLt 0 benchDiffusivity benchSignKernel isAntisymKernel_benchSignKernel
    (by norm_num) benchVarDiffMeas benchVarDiffBound benchVarDriftMeas benchVarDriftL2
    le_rfl benchVarDriftRow

/-- Defining formula for `benchVarBilinForm`. -/
theorem benchVarBilinForm_def
    (hdisj : Disjoint benchVarOmega benchVarOmegaI) (hΩI : MeasurableSet benchVarOmegaI)
    (hS_pos : 0 < volume (benchVarOmega ∪ benchVarOmegaI))
    (hS_lt : volume (benchVarOmega ∪ benchVarOmegaI) < ⊤)
    (hθ_meas : AEStronglyMeasurable (Function.uncurry benchDiffusivity)
      ((volume.restrict (benchVarOmega ∪ benchVarOmegaI)).prod
        (volume.restrict (benchVarOmega ∪ benchVarOmegaI))))
    (hθ_bound : ∀ᵐ (z : ℝ × ℝ) ∂((volume.restrict (benchVarOmega ∪ benchVarOmegaI)).prod
      (volume.restrict (benchVarOmega ∪ benchVarOmegaI))),
      ‖benchDiffusivity z.1 z.2‖ ≤ (1 / 2 : ℝ))
    (hd_meas : AEStronglyMeasurable
      (fun z : ℝ × ℝ ↦ ⟪(0 : ℝ → ℝ → ℝ) z.1 z.2, benchSignKernel z.1 z.2⟫_ℝ)
      ((volume.restrict (benchVarOmega ∪ benchVarOmegaI)).prod
        (volume.restrict (benchVarOmega ∪ benchVarOmegaI))))
    (hd_l2 : MemLp
      (fun z : ℝ × ℝ ↦ ⟪(0 : ℝ → ℝ → ℝ) z.1 z.2, benchSignKernel z.1 z.2⟫_ℝ) 2
      ((volume.restrict (benchVarOmega ∪ benchVarOmegaI)).prod
        (volume.restrict (benchVarOmega ∪ benchVarOmegaI))))
    (hd_row : ∀ᵐ x ∂volume.restrict benchVarOmega,
      ∫⁻ y in benchVarOmega ∪ benchVarOmegaI,
        ‖⟪(0 : ℝ → ℝ → ℝ) x y, benchSignKernel x y⟫_ℝ‖ₑ ∂volume ≤ ENNReal.ofReal 0) :
    benchVarBilinForm =
      nonlocalBilinForm hdisj hΩI hS_pos hS_lt 0 benchDiffusivity benchSignKernel
        isAntisymKernel_benchSignKernel (by norm_num) hθ_meas hθ_bound
        hd_meas hd_l2 le_rfl hd_row := by rfl

private lemma benchVarEffKernel_symm (x y : ℝ) :
    effectiveKernel benchDiffusivity 0 benchSignKernel x y =
      effectiveKernel benchDiffusivity 0 benchSignKernel y x :=
  effectiveKernel_symm_of_antisym_drift isAntisymKernel_benchSignKernel benchDiffusivity
    (fun _ _ ↦ neg_zero.symm) x y

/-- `benchVarBilinForm` is symmetric. -/
theorem benchVarBilinForm_symm
    (p q : NonlocalEnergySpace benchVarOmega benchVarOmegaI volume benchSignKernel) :
    benchVarBilinForm p q = benchVarBilinForm q p :=
  nonlocalBilinForm_symm benchVarDisjoint benchVarMeasOmegaI
    benchVarSPos benchVarSLt 0 benchDiffusivity benchSignKernel isAntisymKernel_benchSignKernel
    (fun _ _ ↦ by simp only [benchDiffusivity_def]) benchVarEffKernel_symm (by norm_num)
    benchVarDiffMeas benchVarDiffBound benchVarDriftMeas benchVarDriftL2 le_rfl benchVarDriftRow
    p q

private lemma benchKernel_eq_of_mem (x y : ℝ) :
    benchKernel x y = if |x - y| < 1 then 1 else 0 := by rw [benchKernel_apply]

private lemma sub_sq_mul_benchSignKernel_sq (u : ℝ → ℝ) (x y : ℝ) :
    (u x - u y) ^ 2 * benchSignKernel x y ^ 2 = (u x - u y) ^ 2 * benchKernel x y := by
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [benchSignKernel_apply, benchKernel_eq_of_mem]
    split_ifs with h
    · rcases Real.sign_apply_eq (y - x) with hs | hs | hs
      · simp [hs]
      · exact False.elim (hxy (sub_eq_zero.mp (Real.sign_eq_zero_iff.mp hs)).symm)
      · simp [hs]
    · norm_num

private lemma benchVarBilinForm_self_eq
    (v : NonlocalEnergySpace benchVarOmega benchVarOmegaI volume benchSignKernel) :
    let u := (nonlocalEnergySpaceToLpS benchVarSPos benchVarSLt v : ℝ → ℝ)
    benchVarBilinForm v v =
      (1 / 2 : ℝ) * ∫ z : ℝ × ℝ, (u z.1 - u z.2) ^ 2 * benchKernel z.1 z.2
        ∂((volume.restrict (benchVarOmega ∪ benchVarOmegaI)).prod
          (volume.restrict (benchVarOmega ∪ benchVarOmegaI))) ∧
      ‖v.1.snd‖ ^ 2 = 2 * benchVarBilinForm v v := by
  dsimp only
  let S := benchVarOmega ∪ benchVarOmegaI
  let ν := volume.restrict S
  have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact benchVarSLt⟩
  let ν2 := ν.prod ν
  let u := (nonlocalEnergySpaceToLpS benchVarSPos benchVarSLt v : ℝ → ℝ)
  have hdir := nonlocalBilinForm_eq_nonlocalDirichletForm benchVarDisjoint
    benchVarMeasOmegaI benchVarSPos benchVarSLt 0 benchDiffusivity benchSignKernel
    isAntisymKernel_benchSignKernel (fun _ _ ↦ by simp only [benchDiffusivity_def])
    benchVarEffKernel_symm (by norm_num) benchVarDiffMeas benchVarDiffBound benchVarDriftMeas
    benchVarDriftL2 le_rfl benchVarDriftRow v v
  dsimp only at hdir
  rw [nonlocalDirichletForm_apply] at hdir
  have hker_ae : (fun z : ℝ × ℝ ↦
      (u z.1 - u z.2) * (u z.1 - u z.2) *
        effectiveKernel benchDiffusivity 0 benchSignKernel z.1 z.2) =ᵐ[ν2]
      fun z ↦ (u z.1 - u z.2) ^ 2 * benchKernel z.1 z.2 := by
    refine .of_forall fun z ↦ ?_
    dsimp only
    by_cases hxy : z.1 = z.2
    · simp [hxy]
    · rw [effectiveKernel_benchSignKernel_eq_benchKernel_of_ne hxy]
      ring
  have hB_eq : benchVarBilinForm v v =
      (1 / 2 : ℝ) * ∫ z : ℝ × ℝ, (u z.1 - u z.2) ^ 2 * benchKernel z.1 z.2 ∂ν2 := by
    rw [benchVarBilinForm, hdir, integral_congr_ae hker_ae]
  have hsnd_norm : ‖v.1.snd‖ ^ 2 =
      ∫ z : ℝ × ℝ, (u z.1 - u z.2) ^ 2 * benchKernel z.1 z.2 ∂ν2 := by
    have h2ne : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
    have h2top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
    have hint : Integrable (fun z : ℝ × ℝ ↦ ‖v.1.snd z‖ ^ (2 : ℝ)) ν2 := by
      simpa using (Lp.memLp v.1.snd).integrable_norm_rpow h2ne h2top
    have hl : ∫⁻ z, ‖v.1.snd z‖ₑ ^ (2 : ℝ) ∂ν2 =
        ENNReal.ofReal (∫ z, ‖v.1.snd z‖ ^ (2 : ℝ) ∂ν2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      refine lintegral_congr fun z ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    have hnorm : ‖v.1.snd‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ z, ‖v.1.snd z‖ ^ (2 : ℝ) ∂ν2) := by
      rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal h2ne h2top
        (Lp.aestronglyMeasurable v.1.snd), ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
        one_div_mul_cancel (by norm_num), ENNReal.rpow_one, hl]
    have hr := congrArg ENNReal.toReal hnorm
    rw [← ENNReal.toReal_rpow, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _),
      Real.rpow_two,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at hr
    rw [hr]
    refine integral_congr_ae ?_
    filter_upwards [nonlocalEnergySpaceToLpS_snd_ae benchVarSPos benchVarSLt v] with z hz
    rw [hz, nonlocalGrad_apply, Real.rpow_two, Real.norm_eq_abs, sq_abs, smul_eq_mul, neg_sq,
      mul_pow, show (nonlocalEnergySpaceToLpS benchVarSPos benchVarSLt v z.2 -
        nonlocalEnergySpaceToLpS benchVarSPos benchVarSLt v z.1) ^ 2 =
        (u z.1 - u z.2) ^ 2 by dsimp only [u]; ring, sub_sq_mul_benchSignKernel_sq]
  exact ⟨hB_eq, by linarith⟩

private lemma benchVar_integral_benchKernel_I (x : ℝ) (hx : x ∈ benchVarOmega) :
    ∫ y in benchVarOmegaI, benchKernel x y ∂volume = 1 := by
  rw [benchVarOmega_eq] at hx
  rw [benchVarOmegaI_eq]
  have h_all : ∫ y in Ioo (-1 : ℝ) 2, benchKernel x y ∂volume = 2 := by
    have hcongr : ∫ y in Ioo (-1 : ℝ) 2, benchKernel x y ∂volume =
        ∫ y in Ioo (-1 : ℝ) 2, (Ioo (x - 1) (x + 1)).indicator (fun _ ↦ (1 : ℝ)) y ∂volume := by
      refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
      rw [benchKernel_eq_of_mem]
      have hy_iff : |x - y| < 1 ↔ y ∈ Ioo (x - 1) (x + 1) := by
        rw [abs_lt]
        exact ⟨fun h ↦ ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩,
          fun h ↦ ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩⟩
      by_cases hy : y ∈ Ioo (x - 1) (x + 1)
      · simp [hy_iff.mpr hy, hy]
      · simp [mt hy_iff.mp hy, hy]
    rw [hcongr, setIntegral_Ioo_indicator_const (Ioo (-1) 2) (x - 1) (x + 1) 1 (by linarith)
      (fun y hy ↦ ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩)]
    ring
  have h_Ioo : ∫ y in Ioo (0 : ℝ) 1, benchKernel x y ∂volume = 1 := by
    have hcongr : ∫ y in Ioo (0 : ℝ) 1, benchKernel x y ∂volume =
        ∫ _ in Ioo (0 : ℝ) 1, (1 : ℝ) ∂volume := by
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      rw [benchKernel_eq_of_mem]
      exact ite_eq_left (abs_lt.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩)
    rw [hcongr, setIntegral_Ioo_one 0 1 zero_le_one]
    norm_num
  have h_int_Ioo : IntegrableOn (benchKernel x) (Ioo (-1 : ℝ) 2) volume := by
    refine (integrableOn_const (C := (1 : ℝ)) (measure_Ioo_lt_top (μ := volume)).ne).mono'
      ?_ (.of_forall fun y ↦ by rw [benchKernel_eq_of_mem]; split_ifs <;> norm_num)
    simp_rw [funext (benchKernel_eq_of_mem x)]
    exact (Measurable.ite (measurableSet_lt
      ((continuous_const : Continuous fun _ : ℝ ↦ x).sub continuous_id).norm.measurable
      measurable_const)
      measurable_const measurable_const).aestronglyMeasurable
  have hunion : Ioo (-1 : ℝ) 2 = Ioo 0 1 ∪ (Ioo (-1 : ℝ) 2 \ Ioo 0 1) :=
    (Set.union_sdiff_cancel (Ioo_subset_Ioo (by norm_num) (by norm_num))).symm
  have hsplit : ∫ y in Ioo (-1 : ℝ) 2, benchKernel x y ∂volume =
      (∫ y in Ioo (0 : ℝ) 1, benchKernel x y ∂volume) +
        ∫ y in Ioo (-1 : ℝ) 2 \ Ioo 0 1, benchKernel x y ∂volume := by
    nth_rw 1 [hunion]
    exact setIntegral_union disjoint_sdiff_self_right (measurableSet_Ioo.diff measurableSet_Ioo)
      (h_int_Ioo.mono_set fun y hy ↦ by rw [hunion]; exact Or.inl hy)
      (h_int_Ioo.mono_set fun y hy ↦ by rw [hunion]; exact Or.inr hy)
  linarith

private lemma benchVarBilinForm_ge_one_fifth_sq
    (v : NonlocalEnergySpace benchVarOmega benchVarOmegaI volume benchSignKernel) :
    (1 / 5 : ℝ) * ‖v‖ ^ 2 ≤ benchVarBilinForm v v := by
  let S := benchVarOmega ∪ benchVarOmegaI
  let ν := volume.restrict S
  have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact benchVarSLt⟩
  let ν2 := ν.prod ν
  let u := (nonlocalEnergySpaceToLpS benchVarSPos benchVarSLt v : ℝ → ℝ)
  obtain ⟨hB_eq, hsnd_eq⟩ := benchVarBilinForm_self_eq v
  have hnorm_v := nonlocalEnergySpaceNorm_sq_eq benchVarSPos benchVarSLt v
  have hu_norm_sq : ‖nonlocalEnergySpaceToLpS benchVarSPos benchVarSLt v‖ ^ 2 =
      ∫ x in S, u x ^ 2 ∂volume := by
    have h2ne : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
    have h2top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
    have hint : Integrable (fun x ↦ ‖u x‖ ^ (2 : ℝ)) ν := by
      simpa using
        (Lp.memLp (nonlocalEnergySpaceToLpS benchVarSPos benchVarSLt v)).integrable_norm_rpow
          h2ne h2top
    have hl : ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂ν = ENNReal.ofReal (∫ x, ‖u x‖ ^ (2 : ℝ) ∂ν) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      refine lintegral_congr fun x ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    have hnorm : ‖nonlocalEnergySpaceToLpS benchVarSPos benchVarSLt v‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (∫ x, ‖u x‖ ^ (2 : ℝ) ∂ν) := by
      rw [Lp.eNorm_def,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal h2ne h2top (Lp.aestronglyMeasurable _),
        ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num),
        ENNReal.rpow_one, hl]
    have hr := congrArg ENNReal.toReal hnorm
    rw [← ENNReal.toReal_rpow, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _),
      Real.rpow_two,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at hr
    rw [hr]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hint_prod : Integrable (fun z : ℝ × ℝ ↦ (u z.1 - u z.2) ^ 2 * benchKernel z.1 z.2) ν2 := by
    have h2ne : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
    have h2top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
    have hint : Integrable (fun z : ℝ × ℝ ↦ ‖v.1.snd z‖ ^ (2 : ℝ)) ν2 := by
      simpa using (Lp.memLp v.1.snd).integrable_norm_rpow h2ne h2top
    refine hint.congr ?_
    filter_upwards [nonlocalEnergySpaceToLpS_snd_ae benchVarSPos benchVarSLt v] with z hz
    rw [hz, nonlocalGrad_apply, Real.rpow_two, Real.norm_eq_abs, sq_abs, smul_eq_mul, neg_sq,
      mul_pow, show (nonlocalEnergySpaceToLpS benchVarSPos benchVarSLt v z.2 -
        nonlocalEnergySpaceToLpS benchVarSPos benchVarSLt v z.1) ^ 2 =
        (u z.1 - u z.2) ^ 2 by dsimp only [u]; ring, sub_sq_mul_benchSignKernel_sq]
  have hu0_I : ∀ᵐ x ∂volume.restrict benchVarOmegaI, u x = 0 :=
    nonlocalEnergySpaceToLpS_ae_zero_interaction benchVarSPos benchVarSLt v
  have hu_sq_S : ∫ x in S, u x ^ 2 ∂volume = ∫ x in benchVarOmega, u x ^ 2 ∂volume := by
    have hu_sq_int : Integrable (fun x ↦ u x ^ 2) ν := by
      have h2ne : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
      have h2top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
      have hint :=
        (Lp.memLp (nonlocalEnergySpaceToLpS benchVarSPos benchVarSLt v)).integrable_norm_rpow
          h2ne h2top
      refine hint.congr (.of_forall fun x ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rw [show S = benchVarOmega ∪ benchVarOmegaI from rfl,
      setIntegral_union benchVarDisjoint benchVarMeasOmegaI
        (hu_sq_int.mono_measure (Measure.restrict_mono subset_union_left le_rfl))
        (hu_sq_int.mono_measure (Measure.restrict_mono subset_union_right le_rfl))]
    have hI0 : ∫ x in benchVarOmegaI, u x ^ 2 ∂volume = 0 := by
      have hz : (fun x ↦ u x ^ 2) =ᵐ[volume.restrict benchVarOmegaI] 0 := by
        filter_upwards [hu0_I] with x hx; simp [hx]
      simpa using integral_congr_ae hz
    rw [hI0, add_zero]
  have hquad_OI : ∫ x in benchVarOmega, ∫ y in benchVarOmegaI,
      (u x - u y) ^ 2 * benchKernel x y ∂volume ∂volume =
      ∫ x in benchVarOmega, u x ^ 2 ∂volume := by
    refine setIntegral_congr_fun benchVarMeasOmega fun x hx ↦ ?_
    have hslice : (fun y ↦ (u x - u y) ^ 2 * benchKernel x y) =ᵐ[volume.restrict benchVarOmegaI]
        fun y ↦ u x ^ 2 * benchKernel x y := by
      filter_upwards [hu0_I] with y hy
      rw [hy, sub_zero]
    rw [integral_congr_ae hslice, integral_const_mul, benchVar_integral_benchKernel_I x hx, mul_one]
  have hquad_IO : ∫ x in benchVarOmegaI, ∫ y in benchVarOmega,
      (u x - u y) ^ 2 * benchKernel x y ∂volume ∂volume =
      ∫ x in benchVarOmega, u x ^ 2 ∂volume := by
    have hprod_IO : Integrable
        (Function.uncurry fun x y : ℝ ↦ (u x - u y) ^ 2 * benchKernel x y)
        ((volume.restrict benchVarOmegaI).prod (volume.restrict benchVarOmega)) :=
      hint_prod.mono_measure (Measure.prod_mono
        (Measure.restrict_mono subset_union_right le_rfl)
        (Measure.restrict_mono subset_union_left le_rfl))
    rw [integral_integral_swap hprod_IO]
    refine setIntegral_congr_fun benchVarMeasOmega fun y hy ↦ ?_
    have hslice : (fun x ↦ (u x - u y) ^ 2 * benchKernel x y) =ᵐ[volume.restrict benchVarOmegaI]
        fun x ↦ u y ^ 2 * benchKernel y x := by
      filter_upwards [hu0_I] with x hx
      rw [hx, zero_sub, neg_sq, benchKernel_eq_of_mem, benchKernel_eq_of_mem, abs_sub_comm]
    rw [integral_congr_ae hslice, integral_const_mul, benchVar_integral_benchKernel_I y hy, mul_one]
  have hlower : 2 * ∫ x in S, u x ^ 2 ∂volume ≤
      ∫ z : ℝ × ℝ, (u z.1 - u z.2) ^ 2 * benchKernel z.1 z.2 ∂ν2 := by
    let f : ℝ × ℝ → ℝ := fun z ↦ (u z.1 - u z.2) ^ 2 * benchKernel z.1 z.2
    have hf_nn : ∀ z : ℝ × ℝ, 0 ≤ f z := fun z ↦
      mul_nonneg (sq_nonneg _) (by rw [benchKernel_eq_of_mem]; split_ifs <;> norm_num)
    let A : Set (ℝ × ℝ) := benchVarOmega ×ˢ benchVarOmegaI
    let B : Set (ℝ × ℝ) := benchVarOmegaI ×ˢ benchVarOmega
    have hA_meas : MeasurableSet A := benchVarMeasOmega.prod benchVarMeasOmegaI
    have hB_meas : MeasurableSet B := benchVarMeasOmegaI.prod benchVarMeasOmega
    have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun z hzA hzB ↦
      Set.disjoint_left.mp benchVarDisjoint hzA.1 hzB.1
    have hOI_eq : ∫ z in A, f z ∂ν2 = ∫ x in benchVarOmega, u x ^ 2 ∂volume := by
      have hprod_meas : ν2.restrict A =
          (volume.restrict benchVarOmega).prod (volume.restrict benchVarOmegaI) := by
        dsimp only [A, ν2, ν]
        rw [Measure.prod_restrict, Measure.prod_restrict,
          Measure.restrict_restrict_of_subset (Set.prod_mono subset_union_left subset_union_right)]
      rw [hprod_meas, integral_prod _ (hprod_meas ▸ hint_prod.restrict)]
      exact hquad_OI
    have hIO_eq : ∫ z in B, f z ∂ν2 = ∫ x in benchVarOmega, u x ^ 2 ∂volume := by
      have hprod_meas : ν2.restrict B =
          (volume.restrict benchVarOmegaI).prod (volume.restrict benchVarOmega) := by
        dsimp only [B, ν2, ν]
        rw [Measure.prod_restrict, Measure.prod_restrict,
          Measure.restrict_restrict_of_subset (Set.prod_mono subset_union_right subset_union_left)]
      rw [hprod_meas, integral_prod _ (hprod_meas ▸ hint_prod.restrict)]
      exact hquad_IO
    have hunion_le : ∫ z in A ∪ B, f z ∂ν2 ≤ ∫ z, f z ∂ν2 :=
      setIntegral_le_integral hint_prod (.of_forall hf_nn)
    rw [setIntegral_union hAB_disj hB_meas hint_prod.restrict hint_prod.restrict, hOI_eq, hIO_eq,
      ← hu_sq_S] at hunion_le
    linarith
  have hS_real : volume.real S = 3 := benchVarSReal
  calc (1 / 5 : ℝ) * ‖v‖ ^ 2
      = (1 / 5 : ℝ) * (volume.real S * ‖nonlocalEnergySpaceToLpS benchVarSPos benchVarSLt v‖ ^ 2 +
          ‖v.1.snd‖ ^ 2) := by rw [hnorm_v]
    _ = (1 / 5 : ℝ) * (3 * (∫ x in S, u x ^ 2 ∂volume) + 2 * benchVarBilinForm v v) := by
          rw [hS_real, hu_norm_sq, hsnd_eq]
    _ ≤ (1 / 5 : ℝ) * (3 * benchVarBilinForm v v + 2 * benchVarBilinForm v v) := by
          have h1 : ∫ x in S, u x ^ 2 ∂volume ≤ benchVarBilinForm v v := by linarith [hB_eq, hlower]
          linarith
    _ = benchVarBilinForm v v := by ring

/-- `benchVarBilinForm` is coercive with coercivity constant `1 / 5`. -/
theorem benchVarBilinForm_coercive : IsCoercive benchVarBilinForm :=
  ⟨1 / 5, by norm_num, fun v ↦ by
    have h := benchVarBilinForm_ge_one_fifth_sq v
    linarith [show (1 / 5 : ℝ) * ‖v‖ * ‖v‖ = (1 / 5 : ℝ) * ‖v‖ ^ 2 by ring]⟩

private lemma benchVarInit_memLp :
    MemLp benchInitDensity 2 (volume.restrict (benchVarOmega ∪ benchVarOmegaI)) := by
  have : IsFiniteMeasure (volume.restrict (benchVarOmega ∪ benchVarOmegaI)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact benchVarSLt⟩
  refine MemLp.of_bound ?_ 1 (.of_forall fun x ↦ ?_)
  · have hm : Measurable benchInitDensity := by
      simp_rw [funext benchInitDensity_eq]
      exact Measurable.ite measurableSet_Ioo measurable_const measurable_const
    exact hm.aestronglyMeasurable
  · rw [benchInitDensity_eq]
    split_ifs <;> norm_num

private lemma benchVarInit_zero_I :
    ∀ᵐ x ∂volume.restrict benchVarOmegaI, benchInitDensity x = 0 :=
  ae_restrict_of_forall_mem benchVarMeasOmegaI fun x hx ↦ by
    have hx' : x ∉ Ioo (0 : ℝ) 1 := by
      rw [← benchVarOmega_eq]
      exact (interactionDomain_subset_compl benchVarOmega 1) hx
    rw [benchInitDensity_eq]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hx'

private lemma benchVarInit_grad_memLp :
    MemLp (fun z : ℝ × ℝ ↦ nonlocalGrad benchSignKernel benchInitDensity z.1 z.2) 2
      ((volume.restrict (benchVarOmega ∪ benchVarOmegaI)).prod
        (volume.restrict (benchVarOmega ∪ benchVarOmegaI))) := by
  have : IsFiniteMeasure (volume.restrict (benchVarOmega ∪ benchVarOmegaI)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact benchVarSLt⟩
  have hmeas_u : Measurable benchInitDensity := by
    simp_rw [funext benchInitDensity_eq]
    exact Measurable.ite measurableSet_Ioo measurable_const measurable_const
  have hmeas_s : Measurable (fun z : ℝ × ℝ ↦ benchSignKernel z.1 z.2) := by
    have h1 : MeasurableSet {z : ℝ × ℝ | |z.1 - z.2| < 1} :=
      measurableSet_lt (continuous_fst.sub continuous_snd).abs.measurable measurable_const
    have h2 : MeasurableSet {z : ℝ × ℝ | z.2 - z.1 < 0} :=
      measurableSet_lt (measurable_snd.sub measurable_fst) measurable_const
    have h3 : MeasurableSet {z : ℝ × ℝ | 0 < z.2 - z.1} :=
      measurableSet_lt measurable_const (measurable_snd.sub measurable_fst)
    have heq : (fun z : ℝ × ℝ ↦ benchSignKernel z.1 z.2) = fun z ↦
        if |z.1 - z.2| < 1 then (if z.2 - z.1 < 0 then -1 else if 0 < z.2 - z.1 then 1 else 0)
        else 0 := by
      ext z; simp only [benchSignKernel_apply, Real.sign]
    rw [heq]
    exact Measurable.ite h1
      (Measurable.ite h2 measurable_const (Measurable.ite h3 measurable_const measurable_const))
      measurable_const
  refine MemLp.of_bound ?_ 2 (.of_forall fun z ↦ ?_)
  · have hmeas_g : Measurable (fun z : ℝ × ℝ ↦
        -((benchInitDensity z.2 - benchInitDensity z.1) * benchSignKernel z.1 z.2)) :=
      (((hmeas_u.comp measurable_snd).sub (hmeas_u.comp measurable_fst)).mul hmeas_s).neg
    simpa only [nonlocalGrad_apply, smul_eq_mul] using hmeas_g.aestronglyMeasurable
  · rw [nonlocalGrad_apply, smul_eq_mul, Real.norm_eq_abs, abs_neg, abs_mul]
    have hu_le : |benchInitDensity z.2 - benchInitDensity z.1| ≤ 2 := by
      have hb : ∀ x, |benchInitDensity x| ≤ 1 := fun x ↦ by
        rw [benchInitDensity_eq]; split_ifs <;> norm_num
      linarith [abs_sub (benchInitDensity z.2) (benchInitDensity z.1), hb z.2, hb z.1]
    have hs_le : |benchSignKernel z.1 z.2| ≤ 1 := by
      rw [benchSignKernel_apply]
      split_ifs
      · rcases Real.sign_apply_eq (z.2 - z.1) with hs | hs | hs <;> simp [hs]
      · norm_num
    nlinarith [abs_nonneg (benchInitDensity z.2 - benchInitDensity z.1),
      abs_nonneg (benchSignKernel z.1 z.2)]

/-- Concrete element $w_1 = \mathbf{1}_{(0, 1)}$ in the nonlocal energy space on $\Omega = (0, 1)$,
solving $-\mathcal{A} w_1 = 1$ on $\Omega$ with $w_1 = 0$ on $\Omega_{\mathcal{I}}$. -/
def benchVarU : NonlocalEnergySpace benchVarOmega benchVarOmegaI volume benchSignKernel :=
  nonlocalEnergySpaceMk benchVarSLt benchInitDensity benchVarInit_memLp benchVarInit_zero_I
    benchVarInit_grad_memLp

private lemma benchVarU_props :
    benchVarU ≠ 0 ∧
      ‖benchVarU‖ ^ 2 = 5 ∧
      benchVarBilinForm benchVarU benchVarU = 1 ∧
      rayleighQuotient benchVarBilinForm benchVarU = 1 / 5 := by
  let S := benchVarOmega ∪ benchVarOmegaI
  let ν := volume.restrict S
  have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact benchVarSLt⟩
  let ν2 := ν.prod ν
  let u := (nonlocalEnergySpaceToLpS benchVarSPos benchVarSLt benchVarU : ℝ → ℝ)
  have hu_ae : u =ᵐ[ν] benchInitDensity :=
    nonlocalEnergySpaceToLpS_mk_ae benchVarSPos benchVarSLt benchInitDensity
      benchVarInit_memLp benchVarInit_zero_I benchVarInit_grad_memLp
  have hu_L2 : ‖nonlocalEnergySpaceToLpS benchVarSPos benchVarSLt benchVarU‖ ^ 2 = 1 := by
    have h2ne : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
    have h2top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
    have hint : Integrable (fun x ↦ ‖u x‖ ^ (2 : ℝ)) ν := by
      have hm := Lp.memLp (nonlocalEnergySpaceToLpS benchVarSPos benchVarSLt benchVarU)
      simpa using hm.integrable_norm_rpow h2ne h2top
    have hl : ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂ν = ENNReal.ofReal (∫ x, ‖u x‖ ^ (2 : ℝ) ∂ν) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      refine lintegral_congr fun x ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    have hnorm : ‖nonlocalEnergySpaceToLpS benchVarSPos benchVarSLt benchVarU‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (∫ x, ‖u x‖ ^ (2 : ℝ) ∂ν) := by
      rw [Lp.eNorm_def,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal h2ne h2top (Lp.aestronglyMeasurable _),
        ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num),
        ENNReal.rpow_one, hl]
    have hr := congrArg ENNReal.toReal hnorm
    rw [← ENNReal.toReal_rpow, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _),
      Real.rpow_two,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at hr
    have hcongr : (∫ x in S, ‖u x‖ ^ (2 : ℝ) ∂volume) =
        ∫ x in S, benchInitDensity x ^ 2 ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hu_ae] with x hx
      rw [hx, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rw [hr]
    refine hcongr.trans ?_
    rw [show S = benchVarOmega ∪ benchVarOmegaI from rfl,
      setIntegral_union benchVarDisjoint benchVarMeasOmegaI
        ((benchVarInit_memLp.integrable_sq).mono_measure
          (Measure.restrict_mono subset_union_left le_rfl))
        ((benchVarInit_memLp.integrable_sq).mono_measure
          (Measure.restrict_mono subset_union_right le_rfl))]
    have hO : ∫ x in benchVarOmega, benchInitDensity x ^ 2 ∂volume = 1 := by
      have hc : ∫ x in benchVarOmega, benchInitDensity x ^ 2 ∂volume =
          ∫ _ in benchVarOmega, (1 : ℝ) ∂volume :=
        setIntegral_congr_fun benchVarMeasOmega fun x hx ↦ by
          have hx' : x ∈ Ioo (0 : ℝ) 1 := benchVarOmega_eq ▸ hx
          rw [benchInitDensity_eq, ite_eq_left_iff.mpr fun h ↦ absurd hx' h]
          norm_num
      rw [hc, benchVarOmega_eq, setIntegral_Ioo_one 0 1 zero_le_one]
      norm_num
    have hI : ∫ x in benchVarOmegaI, benchInitDensity x ^ 2 ∂volume = 0 := by
      have hc : ∫ x in benchVarOmegaI, benchInitDensity x ^ 2 ∂volume =
          ∫ _ in benchVarOmegaI, (0 : ℝ) ∂volume :=
        setIntegral_congr_fun benchVarMeasOmegaI fun x hx ↦ by
          have hx' : x ∉ Ioo (0 : ℝ) 1 := by
            rw [← benchVarOmega_eq]
            exact (interactionDomain_subset_compl benchVarOmega 1) hx
          rw [benchInitDensity_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hx']
          norm_num
      rw [hc, integral_zero]
    rw [hO, hI, add_zero]
  have hB_one : benchVarBilinForm benchVarU benchVarU = 1 := by
    obtain ⟨hB_eq, _⟩ := benchVarBilinForm_self_eq benchVarU
    let f : ℝ × ℝ → ℝ := fun z ↦ (u z.1 - u z.2) ^ 2 * benchKernel z.1 z.2
    let f₀ : ℝ × ℝ → ℝ := fun z ↦
      (benchInitDensity z.1 - benchInitDensity z.2) ^ 2 * benchKernel z.1 z.2
    have hf_ae : f =ᵐ[ν2] f₀ := by
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν)).ae hu_ae,
        (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν)).ae hu_ae] with z h1 h2
      dsimp only [f, f₀]
      rw [h1, h2]
    have hf₀_int : Integrable f₀ ν2 := by
      have hint_u : Integrable f ν2 := by
        have h2ne : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
        have h2top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
        have h1 := (Lp.memLp benchVarU.1.snd).integrable_norm_rpow h2ne h2top
        refine h1.congr ?_
        filter_upwards [nonlocalEnergySpaceToLpS_snd_ae benchVarSPos benchVarSLt benchVarU]
          with z hz
        dsimp only [f]
        rw [hz, nonlocalGrad_apply, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs,
          smul_eq_mul, neg_sq, mul_pow,
          show (nonlocalEnergySpaceToLpS benchVarSPos benchVarSLt benchVarU z.2 -
            nonlocalEnergySpaceToLpS benchVarSPos benchVarSLt benchVarU z.1) ^ 2 =
            (u z.1 - u z.2) ^ 2 by dsimp only [u]; ring, sub_sq_mul_benchSignKernel_sq]
      exact hint_u.congr hf_ae
    have h_iter : ∫ z : ℝ × ℝ, f₀ z ∂ν2 = 2 := by
      rw [integral_prod _ hf₀_int]
      have h_inner_O : ∀ x ∈ benchVarOmega, ∫ y in S, f₀ (x, y) ∂volume = 1 := by
        intro x hx
        have hx' : x ∈ Ioo (0 : ℝ) 1 := benchVarOmega_eq ▸ hx
        have h_slice_int : IntegrableOn (fun y ↦ f₀ (x, y)) S volume := by
          refine (integrableOn_const (C := (1 : ℝ)) benchVarSLt.ne).mono' ?_
            (.of_forall fun y ↦ ?_)
          · have h1 : Measurable (fun y : ℝ ↦ benchInitDensity y) := by
              simp_rw [benchInitDensity_eq]
              exact Measurable.ite (measurableSet_Ioo (a := (0 : ℝ)) (b := (1 : ℝ)))
                (measurable_const : Measurable fun _ : ℝ ↦ (1 : ℝ))
                (measurable_const : Measurable fun _ : ℝ ↦ (0 : ℝ))
            have h2 : Measurable (fun y : ℝ ↦ benchKernel x y) := by
              simp_rw [benchKernel_eq_of_mem]
              have hlt : MeasurableSet {y : ℝ | |x - y| < 1} :=
                measurableSet_lt
                  ((continuous_const : Continuous fun _ : ℝ ↦ x).sub continuous_id).abs.measurable
                  (measurable_const : Measurable fun _ : ℝ ↦ (1 : ℝ))
              exact Measurable.ite hlt
                (measurable_const : Measurable fun _ : ℝ ↦ (1 : ℝ))
                (measurable_const : Measurable fun _ : ℝ ↦ (0 : ℝ))
            have hf : Measurable (fun _ : ℝ ↦ benchInitDensity x) := measurable_const
            have hdiff : Measurable (fun y : ℝ ↦ benchInitDensity x - benchInitDensity y) :=
              hf.sub h1
            have hsq : Measurable (fun y : ℝ ↦ (benchInitDensity x - benchInitDensity y) ^ 2) :=
              hdiff.pow_const 2
            exact (hsq.mul h2).aestronglyMeasurable
          · dsimp only [f₀]
            rw [benchInitDensity_eq, benchInitDensity_eq, benchKernel_eq_of_mem,
              Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by split_ifs <;> norm_num)]
            split_ifs <;> norm_num
        rw [show S = benchVarOmega ∪ benchVarOmegaI from rfl,
          setIntegral_union benchVarDisjoint benchVarMeasOmegaI
            (h_slice_int.mono_set subset_union_left)
            (h_slice_int.mono_set subset_union_right)]
        have hOO : ∫ y in benchVarOmega, f₀ (x, y) ∂volume = 0 := by
          have hc : ∫ y in benchVarOmega, f₀ (x, y) ∂volume =
              ∫ _ in benchVarOmega, (0 : ℝ) ∂volume :=
            setIntegral_congr_fun benchVarMeasOmega fun y hy ↦ by
              have hy' : y ∈ Ioo (0 : ℝ) 1 := benchVarOmega_eq ▸ hy
              dsimp only [f₀]
              rw [benchInitDensity_eq, benchInitDensity_eq,
                ite_eq_left_iff.mpr fun h ↦ absurd hx' h,
                ite_eq_left_iff.mpr fun h ↦ absurd hy' h]
              norm_num
          rw [hc, integral_zero]
        have hOI : ∫ y in benchVarOmegaI, f₀ (x, y) ∂volume = 1 := by
          have hc : ∫ y in benchVarOmegaI, f₀ (x, y) ∂volume =
              ∫ y in benchVarOmegaI, benchKernel x y ∂volume :=
            setIntegral_congr_fun benchVarMeasOmegaI fun y hy ↦ by
              have hy_not : y ∉ Ioo (0 : ℝ) 1 := by
                rw [← benchVarOmega_eq]
                exact (interactionDomain_subset_compl benchVarOmega 1) hy
              dsimp only [f₀]
              rw [benchInitDensity_eq, benchInitDensity_eq,
                ite_eq_left_iff.mpr fun h ↦ absurd hx' h,
                ite_eq_right_iff.mpr fun h ↦ absurd h hy_not]
              norm_num
          rw [hc, benchVar_integral_benchKernel_I x hx]
        rw [hOO, hOI, zero_add]
      have h_inner_I : ∀ x ∈ benchVarOmegaI,
          ∫ y in S, f₀ (x, y) ∂volume = ∫ y in benchVarOmega, benchKernel x y ∂volume := by
        intro x hx
        have hx_not : x ∉ Ioo (0 : ℝ) 1 := by
          rw [← benchVarOmega_eq]
          exact (interactionDomain_subset_compl benchVarOmega 1) hx
        have h_slice_int : IntegrableOn (fun y ↦ f₀ (x, y)) S volume := by
          refine (integrableOn_const (C := (1 : ℝ)) benchVarSLt.ne).mono' ?_
            (.of_forall fun y ↦ ?_)
          · have h1 : Measurable (fun y : ℝ ↦ benchInitDensity y) := by
              simp_rw [benchInitDensity_eq]
              exact Measurable.ite (measurableSet_Ioo (a := (0 : ℝ)) (b := (1 : ℝ)))
                (measurable_const : Measurable fun _ : ℝ ↦ (1 : ℝ))
                (measurable_const : Measurable fun _ : ℝ ↦ (0 : ℝ))
            have h2 : Measurable (fun y : ℝ ↦ benchKernel x y) := by
              simp_rw [benchKernel_eq_of_mem]
              have hlt : MeasurableSet {y : ℝ | |x - y| < 1} :=
                measurableSet_lt
                  ((continuous_const : Continuous fun _ : ℝ ↦ x).sub continuous_id).abs.measurable
                  (measurable_const : Measurable fun _ : ℝ ↦ (1 : ℝ))
              exact Measurable.ite hlt
                (measurable_const : Measurable fun _ : ℝ ↦ (1 : ℝ))
                (measurable_const : Measurable fun _ : ℝ ↦ (0 : ℝ))
            have hf : Measurable (fun _ : ℝ ↦ benchInitDensity x) := measurable_const
            have hdiff : Measurable (fun y : ℝ ↦ benchInitDensity x - benchInitDensity y) :=
              hf.sub h1
            have hsq : Measurable (fun y : ℝ ↦ (benchInitDensity x - benchInitDensity y) ^ 2) :=
              hdiff.pow_const 2
            exact (hsq.mul h2).aestronglyMeasurable
          · dsimp only [f₀]
            rw [benchInitDensity_eq, benchInitDensity_eq, benchKernel_eq_of_mem,
              Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by split_ifs <;> norm_num)]
            split_ifs <;> norm_num
        rw [show S = benchVarOmega ∪ benchVarOmegaI from rfl,
          setIntegral_union benchVarDisjoint benchVarMeasOmegaI
            (h_slice_int.mono_set subset_union_left)
            (h_slice_int.mono_set subset_union_right)]
        have hIO : ∫ y in benchVarOmega, f₀ (x, y) ∂volume =
            ∫ y in benchVarOmega, benchKernel x y ∂volume :=
          setIntegral_congr_fun benchVarMeasOmega fun y hy ↦ by
            have hy' : y ∈ Ioo (0 : ℝ) 1 := benchVarOmega_eq ▸ hy
            dsimp only [f₀]
            rw [benchInitDensity_eq, benchInitDensity_eq,
              ite_eq_right_iff.mpr fun h ↦ absurd h hx_not,
              ite_eq_left_iff.mpr fun h ↦ absurd hy' h]
            norm_num
        have hII : ∫ y in benchVarOmegaI, f₀ (x, y) ∂volume = 0 := by
          have hc : ∫ y in benchVarOmegaI, f₀ (x, y) ∂volume =
              ∫ _ in benchVarOmegaI, (0 : ℝ) ∂volume :=
            setIntegral_congr_fun benchVarMeasOmegaI fun y hy ↦ by
              have hy_not : y ∉ Ioo (0 : ℝ) 1 := by
                rw [← benchVarOmega_eq]
                exact (interactionDomain_subset_compl benchVarOmega 1) hy
              dsimp only [f₀]
              rw [benchInitDensity_eq, benchInitDensity_eq,
                ite_eq_right_iff.mpr fun h ↦ absurd h hx_not,
                ite_eq_right_iff.mpr fun h ↦ absurd h hy_not]
              norm_num
          rw [hc, integral_zero]
        rw [hIO, hII, add_zero]
      dsimp only [ν]
      rw [show S = benchVarOmega ∪ benchVarOmegaI from rfl,
        setIntegral_union benchVarDisjoint benchVarMeasOmegaI
          (hf₀_int.integral_prod_left.mono_measure (Measure.restrict_mono subset_union_left le_rfl))
          (hf₀_int.integral_prod_left.mono_measure
            (Measure.restrict_mono subset_union_right le_rfl))]
      have h_first : ∫ x in benchVarOmega, ∫ y in S, f₀ (x, y) ∂volume ∂volume = 1 := by
        rw [setIntegral_congr_fun benchVarMeasOmega h_inner_O, benchVarOmega_eq,
          setIntegral_Ioo_one 0 1 zero_le_one]
        norm_num
      have h_second : ∫ x in benchVarOmegaI, ∫ y in S, f₀ (x, y) ∂volume ∂volume = 1 := by
        rw [setIntegral_congr_fun benchVarMeasOmegaI h_inner_I]
        have hker_int : Integrable
            (Function.uncurry fun x y : ℝ ↦ benchKernel x y)
            ((volume.restrict benchVarOmegaI).prod (volume.restrict benchVarOmega)) := by
          have : IsFiniteMeasure (volume.restrict benchVarOmegaI) :=
            ⟨by rw [Measure.restrict_apply_univ]
                exact lt_of_le_of_lt (measure_mono subset_union_right) benchVarSLt⟩
          have : IsFiniteMeasure (volume.restrict benchVarOmega) :=
            ⟨by rw [Measure.restrict_apply_univ]
                exact lt_of_le_of_lt (measure_mono subset_union_left) benchVarSLt⟩
          refine MemLp.integrable one_le_two (MemLp.of_bound ?_ 1 (.of_forall fun z ↦ ?_))
          · simp_rw [Function.uncurry_def, benchKernel_eq_of_mem]
            exact (Measurable.ite (measurableSet_lt
              (continuous_fst.sub continuous_snd).norm.measurable measurable_const)
              (measurable_const : Measurable fun _ : ℝ × ℝ ↦ (1 : ℝ))
              (measurable_const : Measurable fun _ : ℝ × ℝ ↦ (0 : ℝ))).aestronglyMeasurable
          · dsimp only [Function.uncurry]
            rw [benchKernel_eq_of_mem]
            split_ifs <;> norm_num
        rw [integral_integral_swap hker_int]
        have h_swap_inner : ∀ y ∈ benchVarOmega,
            ∫ x in benchVarOmegaI, benchKernel x y ∂volume = 1 := fun y hy ↦ by
          have hc : ∫ x in benchVarOmegaI, benchKernel x y ∂volume =
              ∫ x in benchVarOmegaI, benchKernel y x ∂volume :=
            setIntegral_congr_fun benchVarMeasOmegaI fun x _ ↦ by
              rw [benchKernel_eq_of_mem, benchKernel_eq_of_mem, abs_sub_comm]
          rw [hc, benchVar_integral_benchKernel_I y hy]
        rw [setIntegral_congr_fun benchVarMeasOmega h_swap_inner, benchVarOmega_eq,
          setIntegral_Ioo_one 0 1 zero_le_one]
        norm_num
      rw [h_first, h_second]
      norm_num
    rw [hB_eq, integral_congr_ae hf_ae, h_iter]
    norm_num
  have hnorm_U : ‖benchVarU‖ ^ 2 = 5 := by
    obtain ⟨_, hsnd_eq⟩ := benchVarBilinForm_self_eq benchVarU
    rw [nonlocalEnergySpaceNorm_sq_eq benchVarSPos benchVarSLt benchVarU, benchVarSReal, hu_L2,
      hsnd_eq, hB_one]
    norm_num
  have hU_ne : benchVarU ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm_U
    norm_num at hnorm_U
  have hU_ray : rayleighQuotient benchVarBilinForm benchVarU = 1 / 5 := by
    rw [rayleighQuotient_def, real_inner_self_eq_norm_sq, hB_one, hnorm_U]
  exact ⟨hU_ne, hnorm_U, hB_one, hU_ray⟩

/-- Exact coercivity constant $\sigma = \frac{1}{5}$ on the continuum benchmark witness
$\Omega = (0, 1)$, $\lambda = 1$, $\boldsymbol{\Theta} = \frac{1}{2} I$. -/
theorem benchVarCoercivityConstant_eq :
    coercivityConstant benchVarBilinForm = 1 / 5 := by
  obtain ⟨hU_ne, _, _, hU_ray⟩ := benchVarU_props
  let S : Set ℝ := {r : ℝ | ∃ v, v ≠ 0 ∧ r = rayleighQuotient benchVarBilinForm v}
  have hlow : ∀ r ∈ S, (1 / 5 : ℝ) ≤ r := by
    rintro r ⟨v, hv, rfl⟩
    have hvv_pos : 0 < ⟪v, v⟫_ℝ := real_inner_self_pos.mpr hv
    rw [rayleighQuotient_def, le_div_iff₀ hvv_pos, real_inner_self_eq_norm_sq]
    exact benchVarBilinForm_ge_one_fifth_sq v
  have hbdd : BddBelow S := ⟨1 / 5, hlow⟩
  refine le_antisymm ?_ ?_
  · rw [coercivityConstant_def, ← hU_ray]
    exact csInf_le hbdd ⟨benchVarU, hU_ne, rfl⟩
  · rw [coercivityConstant_def]
    exact le_csInf ⟨rayleighQuotient benchVarBilinForm benchVarU, benchVarU, hU_ne, rfl⟩ hlow

private lemma isFiniteMeasure_restrict_benchVarOmega :
    IsFiniteMeasure (volume.restrict benchVarOmega) :=
  ⟨by rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono subset_union_left) benchVarSLt⟩

/-- Unit constant right-hand side $1 \in L^2(\Omega)$ on the benchmark domain
$\Omega = (0, 1)$. -/
def benchRhsOne : Lp ℝ 2 (volume.restrict benchVarOmega) :=
  let : IsFiniteMeasure (volume.restrict benchVarOmega) := isFiniteMeasure_restrict_benchVarOmega
  MemLp.toLp (fun _ : ℝ ↦ (1 : ℝ)) (memLp_const 1)

/-- **Joint non-vacuity witness for the nonlocal variational analysis**: instantiates
`nonlocalBilinForm`, `IsCoercive`, `coercivityConstant = 1 / 5`, Lax–Milgram well-posedness,
quadratic energy minimization, and the mean exit-time variational equation on $\Omega = (0, 1)$
with `benchVarU = benchMoment 1`. -/
theorem exists_witness_variationalAnalysis_real :
    IsCoercive benchVarBilinForm ∧
      coercivityConstant benchVarBilinForm = 1 / 5 ∧
      (∀ p q, benchVarBilinForm p q = benchVarBilinForm q p) ∧
      (∀ v, benchVarBilinForm v benchVarU =
        ∫ x in benchVarOmega,
          (nonlocalEnergySpaceToLpOmega benchVarSPos benchVarSLt v : ℝ → ℝ) x * 1 ∂volume) ∧
      ∃! u, ∀ v,
        nonlocalQuadraticEnergy benchVarBilinForm
            (nonlocalRhsFunctional benchVarSPos benchVarSLt benchRhsOne) u ≤
          nonlocalQuadraticEnergy benchVarBilinForm
            (nonlocalRhsFunctional benchVarSPos benchVarSLt benchRhsOne) v := by
  have hcomp :
      CompleteSpace (NonlocalEnergySpace benchVarOmega benchVarOmegaI volume benchSignKernel) :=
    completeSpace_nonlocalEnergySpace benchVarSPos benchVarSLt
  have hvar : ∀ v, benchVarBilinForm v benchVarU =
      ∫ x in benchVarOmega,
        (nonlocalEnergySpaceToLpOmega benchVarSPos benchVarSLt v : ℝ → ℝ) x * 1 ∂volume := by
    intro v
    let S := benchVarOmega ∪ benchVarOmegaI
    let ν := volume.restrict S
    have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact benchVarSLt⟩
    let ν2 := ν.prod ν
    let v_fn : ℝ → ℝ := (nonlocalEnergySpaceToLpS benchVarSPos benchVarSLt v : ℝ → ℝ)
    have hv_rep : v_fn =ᵐ[ν] nonlocalEnergySpaceToLpS benchVarSPos benchVarSLt v :=
      .of_forall fun _ ↦ rfl
    have hw_rep :
        benchMoment 1 =ᵐ[ν] nonlocalEnergySpaceToLpS benchVarSPos benchVarSLt benchVarU := by
      rw [benchMoment_one_eq]
      exact (nonlocalEnergySpaceToLpS_mk_ae benchVarSPos benchVarSLt benchInitDensity
        benchVarInit_memLp benchVarInit_zero_I benchVarInit_grad_memLp).symm
    have hv_I : ∀ᵐ x ∂volume.restrict benchVarOmegaI, v_fn x = 0 :=
      nonlocalEnergySpaceToLpS_ae_zero_interaction benchVarSPos benchVarSLt v
    have hw_I : ∀ᵐ x ∂volume.restrict benchVarOmegaI, benchMoment 1 x = 0 := by
      rw [benchMoment_one_eq]; exact benchVarInit_zero_I
    have hpde : ∀ᵐ x ∂volume.restrict benchVarOmega,
        backwardKolmogorovOp volume S 0 benchDiffusivity benchSignKernel
          (benchMoment 1) x = -1 := by
      refine ae_restrict_of_forall_mem benchVarMeasOmega fun x hx ↦ ?_
      have h1 : benchMoment 1 = exitMoment benchExitDensity 1 := by
        ext y; exact (benchExitDensity_identities.2.2.1 1 le_rfl y).symm
      rw [h1]
      exact benchExitDensity_kolmogorov_witness.2.2.2.2.2.2.2.2.1 x hx
    have hF₁ : Integrable (fun z : ℝ × ℝ ↦
        benchMoment 1 z.1 *
          ⟪v_fn z.1 • (0 : ℝ → ℝ → ℝ) z.1 z.2, benchSignKernel z.1 z.2⟫_ℝ) ν2 := by
      simp
    have hG₁ : Integrable (fun z : ℝ × ℝ ↦
        benchMoment 1 z.1 *
          ⟪v_fn z.2 • (0 : ℝ → ℝ → ℝ) z.2 z.1, benchSignKernel z.1 z.2⟫_ℝ) ν2 := by
      simp
    have h_bdd_prod : ∀ {g : ℝ → ℝ}, MemLp g 2 ν →
        Integrable (fun z : ℝ × ℝ ↦
          g z.1 * ⟪benchDiffusivity z.1 z.2 (nonlocalGrad benchSignKernel (benchMoment 1) z.1 z.2),
            benchSignKernel z.1 z.2⟫_ℝ) ν2 ∧
        Integrable (fun z : ℝ × ℝ ↦
          g z.1 * ⟪benchDiffusivity z.2 z.1 (nonlocalGrad benchSignKernel (benchMoment 1) z.2 z.1),
            benchSignKernel z.1 z.2⟫_ℝ) ν2 := by
      intro g hg
      have hg_fst : MemLp (fun z : ℝ × ℝ ↦ g z.1) 2 ν2 := memLp_comp_fst_of_memLp benchVarSLt hg
      have hgrad_m : MemLp (fun z : ℝ × ℝ ↦
          ⟪benchDiffusivity z.1 z.2 (nonlocalGrad benchSignKernel (benchMoment 1) z.1 z.2),
            benchSignKernel z.1 z.2⟫_ℝ) 2 ν2 := by
        rw [benchMoment_one_eq]
        have hsm : AEStronglyMeasurable (fun z : ℝ × ℝ ↦
            ⟪benchDiffusivity z.1 z.2 (nonlocalGrad benchSignKernel benchInitDensity z.1 z.2),
              benchSignKernel z.1 z.2⟫_ℝ) ν2 := by
          have hm1 := benchVarInit_grad_memLp.aestronglyMeasurable
          have hm2 : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ benchSignKernel z.1 z.2) ν2 := by
            have h1' : MeasurableSet {z : ℝ × ℝ | |z.1 - z.2| < 1} :=
              measurableSet_lt (continuous_fst.sub continuous_snd).abs.measurable measurable_const
            have h2' : MeasurableSet {z : ℝ × ℝ | z.2 - z.1 < 0} :=
              measurableSet_lt (measurable_snd.sub measurable_fst) measurable_const
            have h3' : MeasurableSet {z : ℝ × ℝ | 0 < z.2 - z.1} :=
              measurableSet_lt measurable_const (measurable_snd.sub measurable_fst)
            have heq : (fun z : ℝ × ℝ ↦ benchSignKernel z.1 z.2) = fun z ↦
                if |z.1 - z.2| < 1 then
                  (if z.2 - z.1 < 0 then -1 else if 0 < z.2 - z.1 then 1 else 0)
                else 0 := by ext z; simp only [benchSignKernel_apply, Real.sign]
            rw [heq]
            exact (Measurable.ite h1' (Measurable.ite h2' measurable_const
              (Measurable.ite h3' measurable_const measurable_const))
              measurable_const).aestronglyMeasurable
          have hcont : Continuous (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.1 * p.2) :=
            (continuous_const.mul continuous_fst).mul continuous_snd
          refine hcont.comp_aestronglyMeasurable (hm1.prodMk hm2) |>.congr (.of_forall fun z ↦ ?_)
          simp only [benchDiffusivity_apply, RCLike.inner_apply, conj_trivial]
          ring
        refine MemLp.of_bound hsm 1 (.of_forall fun z ↦ ?_)
        simp only [benchDiffusivity_apply, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs,
          abs_mul]
        have hg_le : |nonlocalGrad benchSignKernel benchInitDensity z.1 z.2| ≤ 2 := by
          rw [nonlocalGrad_apply, smul_eq_mul, abs_neg, abs_mul]
          have hb : ∀ x, |benchInitDensity x| ≤ 1 := fun x ↦ by
            rw [benchInitDensity_eq]; split_ifs <;> norm_num
          have hs : |benchSignKernel z.1 z.2| ≤ 1 := by
            rw [benchSignKernel_apply]; split_ifs
            · rcases Real.sign_apply_eq (z.2 - z.1) with h' | h' | h' <;> simp [h']
            · norm_num
          nlinarith [abs_sub (benchInitDensity z.2) (benchInitDensity z.1), hb z.2, hb z.1,
            abs_nonneg (benchInitDensity z.2 - benchInitDensity z.1),
            abs_nonneg (benchSignKernel z.1 z.2)]
        have hs_le : |benchSignKernel z.1 z.2| ≤ 1 := by
          rw [benchSignKernel_apply]; split_ifs
          · rcases Real.sign_apply_eq (z.2 - z.1) with h' | h' | h' <;> simp [h']
          · norm_num
        nlinarith [abs_nonneg (nonlocalGrad benchSignKernel benchInitDensity z.1 z.2),
          abs_nonneg (benchSignKernel z.1 z.2)]
      have h_int1 : Integrable (fun z : ℝ × ℝ ↦
          g z.1 * ⟪benchDiffusivity z.1 z.2 (nonlocalGrad benchSignKernel (benchMoment 1) z.1 z.2),
            benchSignKernel z.1 z.2⟫_ℝ) ν2 :=
        hg_fst.integrable_mul hgrad_m
      have h_eq2 : (fun z : ℝ × ℝ ↦
          g z.1 * ⟪benchDiffusivity z.2 z.1 (nonlocalGrad benchSignKernel (benchMoment 1) z.2 z.1),
            benchSignKernel z.1 z.2⟫_ℝ) =
          fun z : ℝ × ℝ ↦
            g z.1 *
              ⟪benchDiffusivity z.1 z.2 (nonlocalGrad benchSignKernel (benchMoment 1) z.1 z.2),
                benchSignKernel z.1 z.2⟫_ℝ := by
        ext z
        simp only [benchDiffusivity_apply, nonlocalGrad_apply, benchSignKernel_apply,
          RCLike.inner_apply, conj_trivial, smul_eq_mul, abs_sub_comm]
        split_ifs with h
        · rw [show z.1 - z.2 = -(z.2 - z.1) by ring, Real.sign_neg]; ring
        · ring
      exact ⟨h_int1, h_eq2 ▸ h_int1⟩
    have h_bdd_v : ∀ {g : ℝ → ℝ}, MemLp g 2 ν →
        Integrable (fun z : ℝ × ℝ ↦
          g z.1 * ⟪benchDiffusivity z.1 z.2 (nonlocalGrad benchSignKernel v_fn z.1 z.2),
            benchSignKernel z.1 z.2⟫_ℝ) ν2 ∧
        Integrable (fun z : ℝ × ℝ ↦
          g z.1 * ⟪benchDiffusivity z.2 z.1 (nonlocalGrad benchSignKernel v_fn z.2 z.1),
            benchSignKernel z.1 z.2⟫_ℝ) ν2 := by
      intro g hg
      have hg_fst : MemLp (fun z : ℝ × ℝ ↦ g z.1) 2 ν2 := memLp_comp_fst_of_memLp benchVarSLt hg
      have hgrad_v : MemLp (fun z : ℝ × ℝ ↦
          ⟪benchDiffusivity z.1 z.2 (nonlocalGrad benchSignKernel v_fn z.1 z.2),
            benchSignKernel z.1 z.2⟫_ℝ) 2 ν2 := by
        have hv_snd :=
          (Lp.memLp v.1.snd).ae_eq (nonlocalEnergySpaceToLpS_snd_ae benchVarSPos benchVarSLt v)
        have hsm : AEStronglyMeasurable (fun z : ℝ × ℝ ↦
            ⟪benchDiffusivity z.1 z.2 (nonlocalGrad benchSignKernel v_fn z.1 z.2),
              benchSignKernel z.1 z.2⟫_ℝ) ν2 := by
          have hm2 : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ benchSignKernel z.1 z.2) ν2 := by
            have h1' : MeasurableSet {z : ℝ × ℝ | |z.1 - z.2| < 1} :=
              measurableSet_lt (continuous_fst.sub continuous_snd).abs.measurable measurable_const
            have h2' : MeasurableSet {z : ℝ × ℝ | z.2 - z.1 < 0} :=
              measurableSet_lt (measurable_snd.sub measurable_fst) measurable_const
            have h3' : MeasurableSet {z : ℝ × ℝ | 0 < z.2 - z.1} :=
              measurableSet_lt measurable_const (measurable_snd.sub measurable_fst)
            have heq : (fun z : ℝ × ℝ ↦ benchSignKernel z.1 z.2) = fun z ↦
                if |z.1 - z.2| < 1 then
                  (if z.2 - z.1 < 0 then -1 else if 0 < z.2 - z.1 then 1 else 0)
                else 0 := by ext z; simp only [benchSignKernel_apply, Real.sign]
            rw [heq]
            exact (Measurable.ite h1' (Measurable.ite h2' measurable_const
              (Measurable.ite h3' measurable_const measurable_const))
              measurable_const).aestronglyMeasurable
          have hcont : Continuous (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.1 * p.2) :=
            (continuous_const.mul continuous_fst).mul continuous_snd
          refine hcont.comp_aestronglyMeasurable (hv_snd.aestronglyMeasurable.prodMk hm2) |>.congr
            (.of_forall fun z ↦ ?_)
          simp only [benchDiffusivity_apply, RCLike.inner_apply, conj_trivial]
          ring
        refine hv_snd.norm.mono' hsm (.of_forall fun z ↦ ?_)
        dsimp only [v_fn]
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        simp only [benchDiffusivity_apply, RCLike.inner_apply, conj_trivial, abs_mul]
        have hs_le : |benchSignKernel z.1 z.2| ≤ 1 := by
          rw [benchSignKernel_apply]; split_ifs
          · rcases Real.sign_apply_eq (z.2 - z.1) with h' | h' | h' <;> simp [h']
          · norm_num
        have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
        nlinarith [abs_nonneg (nonlocalGrad benchSignKernel
            (nonlocalEnergySpaceToLpS benchVarSPos benchVarSLt v) z.1 z.2),
          abs_nonneg (benchSignKernel z.1 z.2)]
      have h_int1 := hg_fst.integrable_mul hgrad_v
      have h_eq2 : (fun z : ℝ × ℝ ↦
          g z.1 * ⟪benchDiffusivity z.2 z.1 (nonlocalGrad benchSignKernel v_fn z.2 z.1),
            benchSignKernel z.1 z.2⟫_ℝ) =
          fun z : ℝ × ℝ ↦
            g z.1 * ⟪benchDiffusivity z.1 z.2 (nonlocalGrad benchSignKernel v_fn z.1 z.2),
              benchSignKernel z.1 z.2⟫_ℝ := by
        ext z
        simp only [benchDiffusivity_apply, nonlocalGrad_apply, benchSignKernel_apply,
          RCLike.inner_apply, conj_trivial, smul_eq_mul, abs_sub_comm]
        split_ifs with h
        · rw [show z.1 - z.2 = -(z.2 - z.1) by ring, Real.sign_neg]; ring
        · ring
      exact ⟨h_int1, h_eq2 ▸ h_int1⟩
    have hm_mom : MemLp (benchMoment 1) 2 ν := by
      rw [benchMoment_one_eq]; exact benchVarInit_memLp
    have hF₂ := (h_bdd_v hm_mom).1
    have hG₂ := (h_bdd_v hm_mom).2
    have hF₃ := (h_bdd_prod (Lp.memLp (nonlocalEnergySpaceToLpS benchVarSPos benchVarSLt v))).1
    have hG₃ := (h_bdd_prod (Lp.memLp (nonlocalEnergySpaceToLpS benchVarSPos benchVarSLt v))).2
    have hdiff_sa : ∀ x y, IsSelfAdjoint (benchDiffusivity x y) := fun x y ↦ by
      rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
      apply ContinuousLinearMap.ext
      intro z
      simp [benchDiffusivity_def, ContinuousLinearMap.adjoint_id]
    exact variationalMoment_eq_of_backwardKolmogorovOp benchVarDisjoint
      benchVarMeasOmegaI benchVarSPos benchVarSLt 0 benchDiffusivity benchSignKernel
      isAntisymKernel_benchSignKernel hdiff_sa (by norm_num) benchVarDiffMeas
      benchVarDiffBound benchVarDriftMeas benchVarDriftL2 le_rfl benchVarDriftRow v benchVarU
      hv_rep hw_rep hv_I hw_I hpde hF₁ hG₁ hF₂ hG₂ hF₃ hG₃
  refine ⟨benchVarBilinForm_coercive, benchVarCoercivityConstant_eq, benchVarBilinForm_symm,
    hvar, @existsUnique_globalMinimizer_nonlocalQuadraticEnergy _ _ _ hcomp _
      benchVarBilinForm_symm benchVarBilinForm_coercive _⟩

/-- **Counterexamples for the steady-state variational and Rayleigh-quotient display typos**:
1. With $\mathcal{A}^\ast u = b$ ($b = -1$ on $\Omega = (0, 1)$) for $u = w_1$,
   $a(u, u) = 1 \ne -1 = \int_\Omega u(x) b(x)\,dx$ (the omitted integration-by-parts minus sign).
2. At the nonzero test element $v = 2 u \in V \setminus \{0\}$, the printed quotient
   $a(v, v) / (u, v)_V = \frac{4}{10} = \frac{2}{5}$ differs from the true Rayleigh quotient
   $a(v, v) / (v, v)_V = \frac{4}{20} = \frac{1}{5} = \sigma$.
-/
theorem not_section9_raw_displays_sound :
    let v : NonlocalEnergySpace benchVarOmega benchVarOmegaI volume benchSignKernel :=
      (2 : ℝ) • benchVarU
    (∀ x ∈ benchVarOmega,
      forwardKolmogorovOp volume (benchVarOmega ∪ benchVarOmegaI) 0 benchDiffusivity
        benchSignKernel benchInitDensity x = -1) ∧
    benchVarBilinForm benchVarU benchVarU ≠
      ∫ x in benchVarOmega,
        (nonlocalEnergySpaceToLpOmega benchVarSPos benchVarSLt benchVarU : ℝ → ℝ) x *
          (-1 : ℝ) ∂volume ∧
    v ≠ 0 ∧
    benchVarBilinForm v v / ⟪benchVarU, v⟫_ℝ ≠ rayleighQuotient benchVarBilinForm v := by
  dsimp only
  let v : NonlocalEnergySpace benchVarOmega benchVarOmegaI volume benchSignKernel :=
    (2 : ℝ) • benchVarU
  obtain ⟨hU_ne, hnorm_U, hB_one, _⟩ := benchVarU_props
  have hfwd : ∀ x ∈ benchVarOmega,
      forwardKolmogorovOp volume (benchVarOmega ∪ benchVarOmegaI) 0 benchDiffusivity
        benchSignKernel benchInitDensity x = -1 := by
    intro x hx
    have h1 : benchMoment 1 = exitMoment benchExitDensity 1 := by
      ext y; exact (benchExitDensity_identities.2.2.1 1 le_rfl y).symm
    have hsym := forwardKolmogorovOp_eq_backwardKolmogorovOp_of_symm volume
      (benchVarOmega ∪ benchVarOmegaI) isAntisymKernel_benchSignKernel (0 : ℝ → ℝ → ℝ)
      benchDiffusivity benchVarEffKernel_symm benchInitDensity x
    rw [hsym, ← benchMoment_one_eq, h1]
    exact benchExitDensity_kolmogorov_witness.2.2.2.2.2.2.2.2.1 x hx
  have hneq : benchVarBilinForm benchVarU benchVarU ≠
      ∫ x in benchVarOmega,
        (nonlocalEnergySpaceToLpOmega benchVarSPos benchVarSLt benchVarU : ℝ → ℝ) x *
          (-1 : ℝ) ∂volume := by
    rw [hB_one]
    have hint : ∫ x in benchVarOmega,
        (nonlocalEnergySpaceToLpOmega benchVarSPos benchVarSLt benchVarU : ℝ → ℝ) x *
          (-1 : ℝ) ∂volume = -1 := by
      have hae : (nonlocalEnergySpaceToLpOmega benchVarSPos benchVarSLt benchVarU : ℝ → ℝ) =ᵐ[
          volume.restrict benchVarOmega] benchInitDensity :=
        nonlocalEnergySpaceToLpOmega_mk_ae benchVarSPos benchVarSLt benchInitDensity
          benchVarInit_memLp benchVarInit_zero_I benchVarInit_grad_memLp
      have h1 : ∫ x in benchVarOmega,
          (nonlocalEnergySpaceToLpOmega benchVarSPos benchVarSLt benchVarU : ℝ → ℝ) x *
            (-1 : ℝ) ∂volume =
          ∫ x in benchVarOmega, benchInitDensity x * (-1 : ℝ) ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with x hx
        rw [hx]
      have h2 : ∫ x in benchVarOmega, benchInitDensity x * (-1 : ℝ) ∂volume =
          ∫ _ in benchVarOmega, (-1 : ℝ) ∂volume := by
        refine setIntegral_congr_fun benchVarMeasOmega fun x hx ↦ ?_
        have hx' : x ∈ Ioo (0 : ℝ) 1 := benchVarOmega_eq ▸ hx
        rw [benchInitDensity_eq, ite_eq_left_iff.mpr fun h ↦ absurd hx' h, one_mul]
      rw [h1, h2, benchVarOmega_eq, setIntegral_const, Measure.real_def, Real.volume_Ioo]
      norm_num
    rw [hint]
    norm_num
  have hv_ne : v ≠ 0 := smul_ne_zero (by norm_num) hU_ne
  have hray_typo :
      benchVarBilinForm v v / ⟪benchVarU, v⟫_ℝ ≠ rayleighQuotient benchVarBilinForm v := by
    have hB_vv : benchVarBilinForm v v = 4 := by
      dsimp only [v]
      rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, hB_one]
      norm_num
    have h_uv : ⟪benchVarU, v⟫_ℝ = 10 := by
      dsimp only [v]
      rw [inner_smul_right, real_inner_self_eq_norm_sq, hnorm_U]
      norm_num
    have h_vv : ⟪v, v⟫_ℝ = 20 := by
      dsimp only [v]
      rw [inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq, hnorm_U]
      norm_num
    rw [rayleighQuotient_def, hB_vv, h_uv, h_vv]
    norm_num
  exact ⟨hfwd, hneq, hv_ne, hray_typo⟩

end ContinuumWitnessAndErrata

section ParabolicSemigroupWitness

private lemma benchSignKernel_aestronglyMeasurable :
    AEStronglyMeasurable (Function.uncurry benchSignKernel)
      ((volume.restrict (benchVarOmega ∪ benchVarOmegaI)).prod
        (volume.restrict (benchVarOmega ∪ benchVarOmegaI))) := by
  have h1 : MeasurableSet {z : ℝ × ℝ | |z.1 - z.2| < 1} :=
    measurableSet_lt (continuous_fst.sub continuous_snd).abs.measurable measurable_const
  have h2 : MeasurableSet {z : ℝ × ℝ | z.2 - z.1 < 0} :=
    measurableSet_lt (measurable_snd.sub measurable_fst) measurable_const
  have h3 : MeasurableSet {z : ℝ × ℝ | 0 < z.2 - z.1} :=
    measurableSet_lt measurable_const (measurable_snd.sub measurable_fst)
  have heq : (Function.uncurry benchSignKernel) = fun z : ℝ × ℝ ↦
      if |z.1 - z.2| < 1 then (if z.2 - z.1 < 0 then -1 else if 0 < z.2 - z.1 then 1 else 0)
      else 0 := by
    ext z; simp only [Function.uncurry, benchSignKernel_apply, Real.sign]
  rw [heq]
  exact (Measurable.ite h1
    (Measurable.ite h2 measurable_const (Measurable.ite h3 measurable_const measurable_const))
    measurable_const).aestronglyMeasurable

/-- Dense range of `nonlocalEnergySpaceToLpOmega` on the benchmark domain (`|benchSignKernel| ≤ 1`).
-/
theorem benchVarEnergyToLpOmega_denseRange :
    DenseRange (nonlocalEnergySpaceToLpOmega (α := benchSignKernel) benchVarSPos benchVarSLt) := by
  have hS_meas : MeasurableSet (benchVarOmega ∪ benchVarOmegaI) := by
    rw [benchVarUnion_eq]; exact measurableSet_Ioo
  refine denseRange_nonlocalEnergySpaceToLpOmega_of_bound benchVarDisjoint benchVarMeasOmega
    benchVarSPos benchVarSLt hS_meas benchSignKernel_aestronglyMeasurable zero_le_one
    fun x _ y _ ↦ ?_
  rw [Real.norm_eq_abs, benchSignKernel_apply]
  split_ifs
  · rcases Real.sign_apply_eq (y - x) with h | h | h <;> simp [h]
  · norm_num

/-- **Constructed parabolic evolution semigroup** on $L^2(0, 1)$ generated from
`benchVarBilinForm_coercive` without external differentiability hypotheses. -/
def benchVarParabolicSemigroup :
    TauCeti.Semigroups.ContractionSemigroup (Lp ℝ 2 (volume.restrict benchVarOmega)) :=
  nonlocalParabolicSemigroup benchVarSPos benchVarSLt benchVarBilinForm_coercive
    benchVarEnergyToLpOmega_denseRange

/-- Explicit exponential decay rate $\lambda_0 = \frac{1}{5} \cdot 3 = \frac{3}{5}$ and
integrability of all exit-time moments $k \ge 1$ for `benchVarParabolicSemigroup` applied to any
initial datum $f \in L^2(0, 1)$. -/
theorem benchVarParabolicSemigroup_decay
    (f : Lp ℝ 2 (volume.restrict benchVarOmega)) :
    (∀ {t : ℝ}, 0 ≤ t →
      ‖benchVarParabolicSemigroup.realOperator t f‖ ≤ Real.exp (-(3 / 5 : ℝ) * t) * ‖f‖) ∧
    (∀ {k : ℕ}, 1 ≤ k →
      IntegrableOn
        (fun t : ℝ ↦ (k : ℝ) * t ^ (k - 1) *
          ∫ x in benchVarOmega, |(benchVarParabolicSemigroup.realOperator t f : ℝ → ℝ) x| ∂volume)
        (Ioi (0 : ℝ))) := by
  have hcoerc : ∀ v : NonlocalEnergySpace benchVarOmega benchVarOmegaI volume benchSignKernel,
      (1 / 5 : ℝ) * ‖v‖ * ‖v‖ ≤ benchVarBilinForm v v := fun v ↦ by
    have h := benchVarBilinForm_ge_one_fifth_sq v
    linarith [show (1 / 5 : ℝ) * ‖v‖ * ‖v‖ = (1 / 5 : ℝ) * ‖v‖ ^ 2 by ring]
  have hlam : (1 / 5 : ℝ) * volume.real (benchVarOmega ∪ benchVarOmegaI) = 3 / 5 := by
    rw [benchVarSReal]; norm_num
  refine ⟨fun {t} ht ↦ ?_, fun {k} hk ↦ ?_⟩
  · have h := (nonlocalParabolicSemigroup_exponential_decay_L2 benchVarSPos benchVarSLt
      (by norm_num : (0 : ℝ) < 1 / 5) hcoerc benchVarEnergyToLpOmega_denseRange f ht).2
    rw [hlam] at h
    exact h
  · exact nonlocalParabolicSemigroup_integrableOn_moment_L1 benchVarSPos benchVarSLt
      (by norm_num : (0 : ℝ) < 1 / 5) hcoerc benchVarEnergyToLpOmega_denseRange f hk

end ParabolicSemigroupWitness

section TruncatedFractionalWitness

/-- Wider domain `Ω = (0, 2)` of diameter `2 > 1 = λ` for the truncated fractional kernel witness.
-/
def benchTruncFracOmega : Set ℝ := Set.Ioo (0 : ℝ) 2

/-- Interaction domain `Ω_I = interactionDomain (0, 2) 1 = (-1, 3) \ (0, 2)`. -/
def benchTruncFracOmegaI : Set ℝ := interactionDomain benchTruncFracOmega 1

/-- Finite-range truncated `s = 1/2` antisymmetric fractional kernel (`0` for `|x - y| ≥ 1`). -/
def benchTruncFracAlpha (x y : ℝ) : ℝ :=
  if x = y ∨ 1 ≤ |x - y| then 0 else (y - x) / |y - x| ^ 2

/-- Compactly supported Lipschitz tent profile `max 0 (1 / 2 - |x - 1|)` inside `(0, 2)`. -/
def benchTruncFracU (x : ℝ) : ℝ := max 0 (1 / 2 - |x - 1|)

private lemma benchTruncFracAlpha_antisym : IsAntisymKernel benchTruncFracAlpha := by
  intro x y
  by_cases h : x = y ∨ 1 ≤ |x - y|
  · have h' : y = x ∨ 1 ≤ |y - x| :=
      h.imp Eq.symm (fun t ↦ by rw [abs_sub_comm]; exact t)
    simp only [benchTruncFracAlpha, h, h', ↓reduceIte, neg_zero]
  · have h' : ¬(y = x ∨ 1 ≤ |y - x|) := fun h'' ↦
      h (h''.imp Eq.symm (fun t ↦ by rw [abs_sub_comm]; exact t))
    simp only [benchTruncFracAlpha, h, h', ↓reduceIte]
    rw [abs_sub_comm]
    ring

private lemma benchTruncFracU_lipschitz (x y : ℝ) :
    |benchTruncFracU x - benchTruncFracU y| ≤ |x - y| := by
  have h0 : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b ↦ by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha]
      exact le_trans (by linarith) (le_abs_self _)
    · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb]
      exact le_trans (by linarith) (neg_le_abs _)
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
      exact abs_nonneg _
  refine (h0 _ _).trans ?_
  rw [show (1 / 2 - |x - 1|) - (1 / 2 - |y - 1|) = |y - 1| - |x - 1| by ring]
  exact (abs_abs_sub_abs_le _ _).trans_eq (by
    rw [show (y - 1) - (x - 1) = -(x - y) by ring, abs_neg])

/-- Non-vacuity witness for `exists_norm_equiv_wspNorm_interactionDomain` on a domain of diameter
`2 > 1 = λ` with a finite-range truncated `s = 1/2` kernel vanishing identically for `|x - y| ≥ 1`:
the two-sided $W_0^{1/2, 2}$ norm equivalence still holds with `0 < C_lo ≤ C_hi` and `‖p‖ > 0`.
-/
theorem exists_witness_truncatedFractionalSobolev_nonlocalEnergySpace :
    ∃ (p : NonlocalEnergySpace benchTruncFracOmega benchTruncFracOmegaI (volume : Measure ℝ)
        benchTruncFracAlpha)
      (C_lo C_hi : ℝ),
      IsAntisymKernel benchTruncFracAlpha ∧
      0 < C_lo ∧ C_lo ≤ C_hi ∧
      0 < ‖p‖ ∧
      MemWspZero 2 (1 / 2) benchTruncFracOmega benchTruncFracU ∧
      0 < wspNorm 2 (1 / 2) Set.univ benchTruncFracU ∧
      C_lo * wspNorm 2 (1 / 2) Set.univ benchTruncFracU ≤ ‖p‖ ∧
      ‖p‖ ≤ C_hi * wspNorm 2 (1 / 2) Set.univ benchTruncFracU := by
  have hΩ : MeasurableSet benchTruncFracOmega := measurableSet_Ioo
  have hΩ_bdd : Bornology.IsBounded benchTruncFracOmega := Metric.isBounded_Ioo 0 2
  have hlam : (0 : ℝ) < 1 := one_pos
  have hS_eq : benchTruncFracOmega ∪ benchTruncFracOmegaI = Set.Ioo (-1 : ℝ) 3 := by
    have h := union_interactionDomain_Ioo (a := 0) (b := 2) (lam := 1) (by norm_num) one_pos
    norm_num at h
    exact h
  have hS_pos : 0 < (volume : Measure ℝ) (benchTruncFracOmega ∪ benchTruncFracOmegaI) := by
    rw [hS_eq, Real.volume_Ioo]; norm_num
  have hS_lt : (volume : Measure ℝ) (benchTruncFracOmega ∪ benchTruncFracOmegaI) < ⊤ :=
    (isBounded_union_interactionDomain hΩ_bdd 1).measure_lt_top
  have hα_meas : AEStronglyMeasurable (Function.uncurry benchTruncFracAlpha)
      ((volume.restrict (benchTruncFracOmega ∪ benchTruncFracOmegaI)).prod
        (volume.restrict (benchTruncFracOmega ∪ benchTruncFracOmegaI))) := by
    have hcond : MeasurableSet {z : ℝ × ℝ | z.1 = z.2 ∨ 1 ≤ |z.1 - z.2|} :=
      isClosed_diagonal.measurableSet.union
        (isClosed_le continuous_const (continuous_fst.sub continuous_snd).abs).measurableSet
    have hm : Measurable (Function.uncurry benchTruncFracAlpha) :=
      Measurable.ite hcond measurable_const
        ((measurable_snd.sub measurable_fst).div
          ((continuous_abs.measurable.comp (measurable_snd.sub measurable_fst)).pow_const 2))
    exact hm.aestronglyMeasurable
  have hα_bdd : ∀ᵐ z ∂((volume.restrict (benchTruncFracOmega ∪ benchTruncFracOmegaI)).prod
      (volume.restrict (benchTruncFracOmega ∪ benchTruncFracOmegaI))),
      z.1 ≠ z.2 →
        (‖z.1 - z.2‖ < 1 →
          1 * ‖z.1 - z.2‖ ^ (-((Module.finrank ℝ ℝ : ℝ) / 2 + (1 / 2 : ℝ))) ≤
            ‖benchTruncFracAlpha z.1 z.2‖) ∧
        ‖benchTruncFracAlpha z.1 z.2‖ ≤
          1 * ‖z.1 - z.2‖ ^ (-((Module.finrank ℝ ℝ : ℝ) / 2 + (1 / 2 : ℝ))) := by
    refine Filter.Eventually.of_forall fun z hz ↦ ?_
    have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
    have hexp : -((Module.finrank ℝ ℝ : ℝ) / 2 + (1 / 2 : ℝ)) = -1 := by rw [hfin]; norm_num
    rw [hexp, Real.rpow_neg_one, one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hlt : |z.1 - z.2| < 1
    · have hc : ¬(z.1 = z.2 ∨ 1 ≤ |z.1 - z.2|) := by
        rintro (h | h)
        · exact hz h
        · linarith
      have heq : |benchTruncFracAlpha z.1 z.2| = |z.1 - z.2|⁻¹ := by
        simp only [benchTruncFracAlpha, hc, ↓reduceIte, abs_div, abs_pow, abs_sub_comm z.2 z.1,
          abs_abs]
        have hpos : 0 < |z.1 - z.2| := abs_pos.mpr (sub_ne_zero.mpr hz)
        rw [sq, div_mul_cancel_left₀ hpos.ne']
      rw [heq]
      exact ⟨fun _ ↦ le_rfl, le_rfl⟩
    · have hc : z.1 = z.2 ∨ 1 ≤ |z.1 - z.2| := Or.inr (not_lt.mp hlt)
      simp only [benchTruncFracAlpha, hc, ↓reduceIte, abs_zero]
      exact ⟨fun h ↦ absurd h hlt, inv_nonneg.mpr (abs_nonneg _)⟩
  have hdisj : Disjoint benchTruncFracOmega benchTruncFracOmegaI :=
    disjoint_interactionDomain benchTruncFracOmega 1
  have hΩI : MeasurableSet benchTruncFracOmegaI := measurableSet_interactionDomain hΩ 1
  obtain ⟨C_lo, C_hi, hC_lo_pos, hC_le, hnorm_eq⟩ :=
    exists_norm_equiv_wspNorm_interactionDomain hΩ hΩ_bdd one_pos hS_pos (by norm_num) one_pos
      le_rfl hα_meas hα_bdd
  have hu_supp : ∀ x ∉ benchTruncFracOmega, benchTruncFracU x = 0 := by
    intro x hx
    rw [benchTruncFracOmega, mem_Ioo, not_and_or, not_lt, not_lt] at hx
    rcases hx with h0 | h2
    · exact max_eq_left (by have := neg_le_abs (x - 1); linarith)
    · exact max_eq_left (by have := le_abs_self (x - 1); linarith)
  have hu_cont : Continuous benchTruncFracU :=
    continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).abs)
  have : IsFiniteMeasure (volume.restrict (benchTruncFracOmega ∪ benchTruncFracOmegaI)) :=
    isFiniteMeasure_restrict.2 hS_lt.ne
  have hu_mem : MemLp benchTruncFracU 2
      (volume.restrict (benchTruncFracOmega ∪ benchTruncFracOmegaI)) := by
    refine MemLp.of_bound hu_cont.aestronglyMeasurable (1 / 2) (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le (by norm_num) (by linarith [abs_nonneg (x - 1)])
  have hu_I : ∀ᵐ x ∂(volume : Measure ℝ).restrict benchTruncFracOmegaI,
      benchTruncFracU x = 0 := by
    filter_upwards [ae_mono (Measure.restrict_mono hdisj.subset_compl_left le_rfl)
      (ae_restrict_mem hΩ.compl)] with x hx
    exact hu_supp x hx
  have hu_compl : ∀ᵐ x ∂(volume : Measure ℝ).restrict benchTruncFracOmegaᶜ,
      benchTruncFracU x = 0 := by
    filter_upwards [ae_restrict_mem hΩ.compl] with x hx
    exact hu_supp x hx
  have hgrad_mem : MemLp (fun z : ℝ × ℝ ↦ nonlocalGrad benchTruncFracAlpha benchTruncFracU z.1 z.2)
      2 ((volume.restrict (benchTruncFracOmega ∪ benchTruncFracOmegaI)).prod
        (volume.restrict (benchTruncFracOmega ∪ benchTruncFracOmegaI))) := by
    have hu1 := hu_mem.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst
        (μ := volume.restrict (benchTruncFracOmega ∪ benchTruncFracOmegaI))
        (ν := volume.restrict (benchTruncFracOmega ∪ benchTruncFracOmegaI)))
    have hu2 := hu_mem.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd
        (μ := volume.restrict (benchTruncFracOmega ∪ benchTruncFracOmegaI))
        (ν := volume.restrict (benchTruncFracOmega ∪ benchTruncFracOmegaI)))
    refine MemLp.of_bound ((hu2.sub hu1).smul hα_meas).neg 1 (.of_forall fun z ↦ ?_)
    rw [nonlocalGrad_apply, norm_neg, norm_smul]
    by_cases hc : z.1 = z.2 ∨ 1 ≤ |z.1 - z.2|
    · simp [benchTruncFracAlpha, hc]
    · have hz : z.1 ≠ z.2 := fun h ↦ hc (Or.inl h)
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      have hα_abs : |benchTruncFracAlpha z.1 z.2| = |z.1 - z.2|⁻¹ := by
        simp only [benchTruncFracAlpha, hc, ↓reduceIte, abs_div, abs_pow, abs_sub_comm z.2 z.1,
          abs_abs]
        have hpos : 0 < |z.1 - z.2| := abs_pos.mpr (sub_ne_zero.mpr hz)
        rw [sq, div_mul_cancel_left₀ hpos.ne']
      rw [hα_abs]
      have hpos : 0 < |z.1 - z.2| := abs_pos.mpr (sub_ne_zero.mpr hz)
      calc |benchTruncFracU z.2 - benchTruncFracU z.1| * |z.1 - z.2|⁻¹
          ≤ |z.2 - z.1| * |z.1 - z.2|⁻¹ :=
            mul_le_mul_of_nonneg_right (benchTruncFracU_lipschitz z.2 z.1)
              (inv_nonneg.mpr (abs_nonneg _))
        _ = |z.1 - z.2| * |z.1 - z.2|⁻¹ := by rw [abs_sub_comm]
        _ = 1 := mul_inv_cancel₀ hpos.ne'
  let p := nonlocalEnergySpaceMk hS_lt benchTruncFracU hu_mem hu_I hgrad_mem
  have hcollar : ∀ x ∈ benchTruncFracOmega,
      ∀ y ∉ benchTruncFracOmega ∪ benchTruncFracOmegaI, 1 ≤ ‖x - y‖ := by
    intro x hx y hy
    have hnot : y ∉ Metric.ball x 1 := fun hb ↦
      hy (biUnion_ball_subset_union_interactionDomain benchTruncFracOmega 1 (mem_biUnion hx hb))
    rw [Metric.mem_ball, dist_comm, dist_eq_norm, not_lt] at hnot
    exact hnot
  have hwsp : MemWspZero 2 (1 / 2) benchTruncFracOmega benchTruncFracU :=
    (mem_nonlocalEnergySpace_iff_memWspZero hΩ hΩI hdisj hlam hlam (by norm_num) one_pos one_pos
      hcollar hα_meas hα_bdd hu_compl).mpr ⟨hu_mem, hgrad_mem⟩
  have hnorm_p :
      C_lo * wspNorm 2 (1 / 2) Set.univ
          (benchTruncFracOmega.indicator
            (nonlocalEnergySpaceToLpOmega hS_pos hS_lt p : ℝ → ℝ)) ≤ ‖p‖ ∧
        ‖p‖ ≤ C_hi * wspNorm 2 (1 / 2) Set.univ
          (benchTruncFracOmega.indicator
            (nonlocalEnergySpaceToLpOmega hS_pos hS_lt p : ℝ → ℝ)) :=
    hnorm_eq p
  have hu_ind_eq :
      benchTruncFracOmega.indicator (nonlocalEnergySpaceToLpOmega hS_pos hS_lt p : ℝ → ℝ) =ᵐ[
        (volume : Measure ℝ)] benchTruncFracU := by
    have h_om : (nonlocalEnergySpaceToLpOmega hS_pos hS_lt p : ℝ → ℝ) =ᵐ[
        volume.restrict benchTruncFracOmega] benchTruncFracU :=
      nonlocalEnergySpaceToLpOmega_mk_ae hS_pos hS_lt benchTruncFracU hu_mem hu_I hgrad_mem
    filter_upwards [(ae_restrict_iff' hΩ).mp h_om] with x hx
    by_cases hxΩ : x ∈ benchTruncFracOmega
    · rw [Set.indicator_of_mem hxΩ, hx hxΩ]
    · rw [Set.indicator_of_notMem hxΩ, hu_supp x hxΩ]
  have hwsp_eq : wspNorm 2 (1 / 2) Set.univ
      (benchTruncFracOmega.indicator (nonlocalEnergySpaceToLpOmega hS_pos hS_lt p : ℝ → ℝ)) =
      wspNorm 2 (1 / 2) Set.univ benchTruncFracU :=
    wspNorm_congr_ae (by simpa using hu_ind_eq)
  rw [hwsp_eq] at hnorm_p
  have hwsp_pos : 0 < wspNorm 2 (1 / 2) Set.univ benchTruncFracU := by
    have hlow_l2 : (0 : ℝ) < (eLpNorm benchTruncFracU (ENNReal.ofReal 2)
        ((volume : Measure ℝ).restrict Set.univ)).toReal := by
      rw [ENNReal.ofReal_ofNat, Measure.restrict_univ]
      have hint_low : (1 / 16 : ℝ) * (5 / 4 - 3 / 4) ≤
          ∫ x in Set.Icc (3 / 4 : ℝ) (5 / 4), ‖benchTruncFracU x‖ ^ 2 ∂volume := by
        have hconst : ∫ _ in Set.Icc (3 / 4 : ℝ) (5 / 4), (1 / 16 : ℝ) ∂volume =
            (1 / 16 : ℝ) * (5 / 4 - 3 / 4) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
            ENNReal.toReal_ofReal (by norm_num)]; ring
        have hmono : ∫ _ in Set.Icc (3 / 4 : ℝ) (5 / 4), (1 / 16 : ℝ) ∂volume ≤
            ∫ x in Set.Icc (3 / 4 : ℝ) (5 / 4), ‖benchTruncFracU x‖ ^ 2 ∂volume := by
          refine setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne)
            ((hu_cont.norm.pow 2).integrableOn_Icc) measurableSet_Icc fun x hx ↦ ?_
          have hval : 1 / 4 ≤ benchTruncFracU x := by
            have hab : |x - 1| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
            exact le_trans (by linarith) (le_max_right 0 _)
          rw [Real.norm_eq_abs, sq_abs]
          nlinarith
        linarith
      have h2ne : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
      have h2top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
      have hu_all : MemLp benchTruncFracU 2 volume := by
        simpa [ENNReal.ofReal_ofNat, Measure.restrict_univ] using hwsp.memWsp_univ.memLp
      have hpos_int : 0 < ∫ x : ℝ, ‖benchTruncFracU x‖ ^ 2 ∂volume := by
        have h1 : Integrable (fun x : ℝ ↦ ‖benchTruncFracU x‖ ^ 2) volume := by
          simpa using hu_all.integrable_norm_rpow h2ne h2top
        have h2 : ∫ x in Set.Icc (3 / 4 : ℝ) (5 / 4), ‖benchTruncFracU x‖ ^ 2 ∂volume ≤
            ∫ x : ℝ, ‖benchTruncFracU x‖ ^ 2 ∂volume :=
          setIntegral_le_integral h1 (.of_forall fun _ ↦ sq_nonneg _)
        linarith
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2ne h2top hu_all.aestronglyMeasurable,
        ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow]
      have hlint : ∫⁻ x : ℝ, ‖benchTruncFracU x‖ₑ ^ (2 : ℝ) ∂volume =
          ENNReal.ofReal (∫ x : ℝ, ‖benchTruncFracU x‖ ^ 2 ∂volume) := by
        rw [ofReal_integral_eq_lintegral_ofReal
          (by simpa using hu_all.integrable_norm_rpow h2ne h2top)
          (.of_forall fun _ ↦ sq_nonneg _)]
        refine lintegral_congr fun x ↦ ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
        norm_cast
      rw [hlint, ENNReal.toReal_ofReal hpos_int.le]
      exact Real.rpow_pos_of_pos hpos_int _
    exact lt_of_lt_of_le hlow_l2 (hwsp.memWsp_univ.eLpNorm_toReal_le_wspNorm (by norm_num))
  have hp_pos : 0 < ‖p‖ := lt_of_lt_of_le (mul_pos hC_lo_pos hwsp_pos) hnorm_p.1
  exact ⟨p, C_lo, C_hi, benchTruncFracAlpha_antisym, hC_lo_pos, hC_le, hp_pos, hwsp, hwsp_pos,
    hnorm_p.1, hnorm_p.2⟩

end TruncatedFractionalWitness

end Papers.arxiv_1411_1817

end
