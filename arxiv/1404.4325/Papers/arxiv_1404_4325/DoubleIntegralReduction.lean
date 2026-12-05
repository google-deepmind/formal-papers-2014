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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1404_4325.QuantizationFlow
public import Papers.arxiv_1404_4325.SpectralDerivHilbert

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Double-Integral Reduction of the Quadratic Asymptotic Sum

Vanishing of the $\Phi_2$ `dslope` double integral in Eq. (4.23) and exact integration-by-parts
plus principal-value reduction Eqs. (4.24)–(4.25) equating
$-\frac{1}{2\pi^2}\int_0^\pi\int_0^\pi \mathrm{dslope}(\Phi,\omega(k),\omega(q))^2\,
\mathrm{d}q\,\mathrm{d}k$ with $\frac{1}{\pi^2}\int_0^4 \delta(\lambda_1)\,
\mathcal{P}\!\int_0^4 \frac{\delta'(\lambda_2)}{\lambda_2-\lambda_1}\,\mathrm{d}\lambda_2\,
\mathrm{d}\lambda_1$, proved under standard Lean axioms.

## Main declarations

- `integral_dslope_dispersionPhaseSqDeriv_eq_zero`: vanishing of the $\Phi_2$ double integral in
  Eq. (4.23).
- `neg_half_pi_sq_double_integral_dslope_eq`: exact equivalence Eqs. (4.24)–(4.25).

## Source correspondence

Corresponds to Section 4 (Eqs. (4.23)–(4.25), lines 558–584) of
`main.tex` (`arXiv:1404.4325v1`).
-/

public section

noncomputable section

open scoped BigOperators Topology Interval
open Filter MeasureTheory

namespace Papers.arxiv_1404_4325

private lemma sin_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) : 0 < Real.sin x :=
  Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2

private lemma ae_mem_Ioo_Ioc :
    ∀ᵐ k ∂(volume.restrict (Set.Ioc (0 : ℝ) Real.pi)), k ∈ Set.Ioo 0 Real.pi := by
  rw [ae_iff]
  have heq : {k : ℝ | ¬k ∈ Set.Ioo 0 Real.pi} ∩ Set.Ioc 0 Real.pi = {Real.pi} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Ioc,
      not_and_or, not_lt, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1 | h2, _, _⟩ <;> linarith
    · rintro rfl; exact ⟨Or.inr le_rfl, Real.pi_pos, le_rfl⟩
  rw [MeasureTheory.Measure.restrict_apply' measurableSet_Ioc, heq]; simp

private lemma null_realDispersion_ne {k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) Real.pi) :
    ∀ᵐ (q : ℝ) ∂(volume.restrict (Set.Ioc (0 : ℝ) Real.pi)),
      realDispersion q ≠ realDispersion k := by
  have hae : ∀ᵐ (q : ℝ), q ≠ k := ae_iff.mpr (by simp)
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hae] with q hq hqk
  rcases lt_or_gt_of_ne hqk with hlt | hgt
  · exact (strictMonoOn_realDispersion ⟨hq.1.le, hq.2⟩ ⟨hk.1.le, hk.2.le⟩ hlt).ne
  · exact (strictMonoOn_realDispersion ⟨hk.1.le, hk.2.le⟩ ⟨hq.1.le, hq.2⟩ hgt).ne'

private lemma tendsto_cutoff_continuous {f : ℝ → ℝ} (hf : Continuous f) (c : ℝ)
    (hc_null : ∀ᵐ q ∂(volume.restrict (Set.Ioc (0 : ℝ) Real.pi)), realDispersion q ≠ c) :
    Tendsto (fun ε : ℝ ↦
        ∫ q in (0 : ℝ)..Real.pi, if ε ≤ |realDispersion q - c| then f q else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ q in (0 : ℝ)..Real.pi, f q)) := by
  have hEq : ∀ ε : ℝ, (∫ q in (0 : ℝ)..Real.pi,
        if ε ≤ |realDispersion q - c| then f q else 0) =
      ∫ q in Set.Ioc 0 Real.pi, (if ε ≤ |realDispersion q - c| then f q else 0) :=
    fun ε ↦ intervalIntegral.integral_of_le Real.pi_pos.le
  simp_rw [hEq, intervalIntegral.integral_of_le Real.pi_pos.le]
  have hfI : IntegrableOn f (Set.Ioc 0 Real.pi) volume :=
    hf.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun q ↦ ‖f q‖) ?_ ?_
    hfI.norm ?_
  · refine Filter.Eventually.of_forall fun ε ↦ ?_
    have hm : MeasurableSet {q : ℝ | ε ≤ |realDispersion q - c|} :=
      measurableSet_le measurable_const
        ((continuous_abs.comp (continuous_realDispersion.sub continuous_const)).measurable)
    rw [show (fun q : ℝ ↦ if ε ≤ |realDispersion q - c| then f q else 0) =
        {q : ℝ | ε ≤ |realDispersion q - c|}.indicator f from
      (funext fun q ↦ by by_cases h : ε ≤ |realDispersion q - c| <;> simp [h])]
    exact hfI.aestronglyMeasurable.indicator hm
  · refine Filter.Eventually.of_forall fun ε ↦ Filter.Eventually.of_forall fun q ↦ ?_
    by_cases h : ε ≤ |realDispersion q - c| <;> simp [h]
  · refine hc_null.mono fun q hq ↦ ?_
    have hpos : 0 < |realDispersion q - c| := abs_pos.mpr (sub_ne_zero.mpr hq)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
    simp [hε.2.le]

private lemma measurableSet_prod_cutoff (ε : ℝ) :
    MeasurableSet {p : ℝ × ℝ | ε ≤ |realDispersion p.2 - realDispersion p.1|} :=
  measurableSet_le measurable_const
    ((continuous_abs.comp ((continuous_realDispersion.comp continuous_snd).sub
      (continuous_realDispersion.comp continuous_fst))).measurable)

private lemma integrable_prod_Ioc_of_bound {f : ℝ × ℝ → ℝ} {C : ℝ}
    (hm : Measurable f)
    (hbd : ∀ p : ℝ × ℝ, p ∈ Set.Ioc (0 : ℝ) Real.pi ×ˢ Set.Ioc (0 : ℝ) Real.pi → ‖f p‖ ≤ C) :
    Integrable f
      ((volume.restrict (Set.Ioc (0 : ℝ) Real.pi)).prod
        (volume.restrict (Set.Ioc (0 : ℝ) Real.pi))) := by
  let μ := (volume.restrict (Set.Ioc (0 : ℝ) Real.pi)).prod
    (volume.restrict (Set.Ioc (0 : ℝ) Real.pi))
  have : IsFiniteMeasure μ := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) Real.pi)) := ⟨by simp⟩
    infer_instance
  refine Integrable.of_bound hm.aestronglyMeasurable C ?_
  have hmem : ∀ᵐ p : ℝ × ℝ ∂μ, p ∈ Set.Ioc 0 Real.pi ×ˢ Set.Ioc 0 Real.pi := by
    dsimp only [μ]; rw [MeasureTheory.Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  filter_upwards [hmem] with p hp
  exact hbd p hp

private lemma integrable_prod_cutoff_of_bound {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    {M : ℝ} (hM : ∀ k ∈ Set.Icc (0 : ℝ) Real.pi, ∀ q ∈ Set.Icc (0 : ℝ) Real.pi, |F k q| ≤ M)
    (ε : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ if ε ≤ |realDispersion p.2 - realDispersion p.1|
        then F p.1 p.2 else 0)
      ((volume.restrict (Set.Ioc (0 : ℝ) Real.pi)).prod
        (volume.restrict (Set.Ioc (0 : ℝ) Real.pi))) := by
  refine integrable_prod_Ioc_of_bound (C := max M 0)
    (Measurable.ite (measurableSet_prod_cutoff ε) hF.measurable measurable_const) fun p hp ↦ ?_
  by_cases hε : ε ≤ |realDispersion p.2 - realDispersion p.1|
  · simp only [hε, ↓reduceIte, Real.norm_eq_abs]
    exact (hM p.1 ⟨hp.1.1.le, hp.1.2⟩ p.2 ⟨hp.2.1.le, hp.2.2⟩).trans (le_max_left _ _)
  · simp only [hε, ↓reduceIte, norm_zero, le_max_right]

private lemma tendsto_double_integral_cutoff_continuous {H : ℝ → ℝ → ℝ}
    (hH : Continuous (Function.uncurry H)) :
    Tendsto (fun ε : ℝ ↦ ∫ k in (0 : ℝ)..Real.pi, ∫ q in (0 : ℝ)..Real.pi,
        if ε ≤ |realDispersion q - realDispersion k| then H k q else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ k in (0 : ℝ)..Real.pi, ∫ q in (0 : ℝ)..Real.pi, H k q)) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hH.continuousOn (s := Set.Icc (0 : ℝ) Real.pi ×ˢ Set.Icc (0 : ℝ) Real.pi))
  let M' := max M 0
  have hM' : ∀ k ∈ Set.Icc (0 : ℝ) Real.pi, ∀ q ∈ Set.Icc (0 : ℝ) Real.pi, |H k q| ≤ M' :=
    fun k hk q hq ↦ (hM (k, q) ⟨hk, hq⟩).trans (le_max_left _ _)
  let I_cut : ℝ → ℝ → ℝ := fun ε k ↦ ∫ q in (0 : ℝ)..Real.pi,
    if ε ≤ |realDispersion q - realDispersion k| then H k q else 0
  change Tendsto (fun ε : ℝ ↦ ∫ k in (0 : ℝ)..Real.pi, I_cut ε k) (𝓝[>] (0 : ℝ))
    (𝓝 (∫ k in (0 : ℝ)..Real.pi, ∫ q in (0 : ℝ)..Real.pi, H k q))
  have hEq_k : ∀ ε : ℝ, (∫ k in (0 : ℝ)..Real.pi, I_cut ε k) =
      ∫ k in Set.Ioc 0 Real.pi, I_cut ε k :=
    fun ε ↦ intervalIntegral.integral_of_le Real.pi_pos.le
  have hEq_rhs : (∫ k in (0 : ℝ)..Real.pi, ∫ q in (0 : ℝ)..Real.pi, H k q) =
      ∫ k in Set.Ioc 0 Real.pi, ∫ q in Set.Ioc 0 Real.pi, H k q := by
    simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
  simp_rw [hEq_k]; rw [hEq_rhs]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Real.pi * M')
    ?_ ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
  · refine Filter.Eventually.of_forall fun ε ↦ ?_
    have hint := (integrable_prod_cutoff_of_bound hH hM' ε).integral_prod_left
    simpa only [I_cut, intervalIntegral.integral_of_le Real.pi_pos.le]
      using hint.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun ε ↦
      ae_restrict_of_forall_mem measurableSet_Ioc fun k hk ↦ ?_
    have hbd : ‖I_cut ε k‖ ≤ M' * |Real.pi - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun q hq ↦ by
        rw [Set.uIoc_of_le Real.pi_pos.le] at hq
        by_cases hcut : ε ≤ |realDispersion q - realDispersion k|
        · simp only [hcut, ↓reduceIte, Real.norm_eq_abs]
          exact hM' k ⟨hk.1.le, hk.2⟩ q ⟨hq.1.le, hq.2⟩
        · simp only [hcut, ↓reduceIte, norm_zero]; exact le_max_right _ _
    rw [Real.norm_eq_abs]
    exact hbd.trans_eq (by rw [sub_zero, abs_of_pos Real.pi_pos, mul_comm])
  · refine ae_mem_Ioo_Ioc.mono fun k hk ↦ ?_
    have hcont_k : Continuous (H k) := hH.comp (continuous_const.prodMk continuous_id)
    simpa only [I_cut, intervalIntegral.integral_of_le Real.pi_pos.le] using
      tendsto_cutoff_continuous hcont_k (realDispersion k) (null_realDispersion_ne hk)

private lemma tendsto_double_integral_eq_neg_two_mul {G : ℝ → ℝ → ℝ}
    (hG : Continuous (Function.uncurry G))
    {K₂ : ℝ → ℝ → ℝ → ℝ}
    (hK₂_prod : ∀ ε > 0, Integrable (Function.uncurry (K₂ ε))
      ((volume.restrict (Set.Ioc (0 : ℝ) Real.pi)).prod
        (volume.restrict (Set.Ioc (0 : ℝ) Real.pi))))
    (hK₂_k : ∀ ε > 0, ∀ k : ℝ, IntervalIntegrable (K₂ ε k) volume 0 Real.pi)
    (hcut_eq : ∀ ε > 0, ∀ k q : ℝ,
      (if ε ≤ |realDispersion q - realDispersion k| then G k q else 0) =
        -K₂ ε q k - K₂ ε k q) :
    Tendsto (fun ε : ℝ ↦ -2 * ∫ k in (0 : ℝ)..Real.pi, ∫ q in (0 : ℝ)..Real.pi, K₂ ε k q)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ k in (0 : ℝ)..Real.pi, ∫ q in (0 : ℝ)..Real.pi, G k q)) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hG.continuousOn (s := Set.Icc (0 : ℝ) Real.pi ×ˢ Set.Icc (0 : ℝ) Real.pi))
  let M' := max M 0
  have hM' : ∀ k ∈ Set.Icc (0 : ℝ) Real.pi, ∀ q ∈ Set.Icc (0 : ℝ) Real.pi, |G k q| ≤ M' :=
    fun k hk q hq ↦ (hM (k, q) ⟨hk, hq⟩).trans (le_max_left _ _)
  let I_cut : ℝ → ℝ → ℝ := fun ε k ↦ ∫ q in (0 : ℝ)..Real.pi,
    if ε ≤ |realDispersion q - realDispersion k| then G k q else 0
  have hLim : Tendsto (fun ε : ℝ ↦ ∫ k in (0 : ℝ)..Real.pi, I_cut ε k) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ k in (0 : ℝ)..Real.pi, ∫ q in (0 : ℝ)..Real.pi, G k q)) :=
    tendsto_double_integral_cutoff_continuous hG
  refine hLim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  let K₁ : ℝ → ℝ → ℝ := fun k q ↦ -K₂ ε q k
  have hK₁_prod : Integrable (Function.uncurry K₁)
      ((volume.restrict (Set.Ioc (0 : ℝ) Real.pi)).prod
        (volume.restrict (Set.Ioc (0 : ℝ) Real.pi))) :=
    (hK₂_prod ε hε).neg.swap
  have hI_k : ∀ k ∈ Set.Icc (0 : ℝ) Real.pi, I_cut ε k =
      (∫ q in (0 : ℝ)..Real.pi, K₁ k q) - ∫ q in (0 : ℝ)..Real.pi, K₂ ε k q := fun k hk ↦ by
    have hcut_int : IntervalIntegrable (fun q ↦ if ε ≤ |realDispersion q - realDispersion k|
        then G k q else 0) volume 0 Real.pi := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
      have hm : Measurable fun q : ℝ ↦
          if ε ≤ |realDispersion q - realDispersion k| then G k q else 0 :=
        Measurable.ite (measurableSet_le measurable_const
            ((continuous_abs.comp (continuous_realDispersion.sub continuous_const)).measurable))
          (hG.comp (continuous_const.prodMk continuous_id)).measurable measurable_const
      refine (integrableOn_const (C := M') (hs := measure_Ioc_lt_top.ne)).mono'
        hm.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioc fun q hq ↦ ?_)
      by_cases hcut : ε ≤ |realDispersion q - realDispersion k|
      · simp only [hcut, ↓reduceIte, Real.norm_eq_abs]
        exact hM' k hk q ⟨hq.1.le, hq.2⟩
      · simp only [hcut, ↓reduceIte, norm_zero]; exact le_max_right _ _
    have hK₁_k : IntervalIntegrable (K₁ k) volume 0 Real.pi :=
      (hcut_int.add (hK₂_k ε hε k)).congr fun q _ ↦ by dsimp only [K₁]; linarith [hcut_eq ε hε k q]
    calc I_cut ε k
        = ∫ q in (0 : ℝ)..Real.pi, (K₁ k q - K₂ ε k q) :=
          intervalIntegral.integral_congr fun q _ ↦ by
            dsimp only [K₁]; linarith [hcut_eq ε hε k q]
      _ = (∫ q in (0 : ℝ)..Real.pi, K₁ k q) - ∫ q in (0 : ℝ)..Real.pi, K₂ ε k q :=
          intervalIntegral.integral_sub hK₁_k (hK₂_k ε hε k)
  have h1_eq : (∫ k in (0 : ℝ)..Real.pi, I_cut ε k) =
      (∫ k in Set.Ioc 0 Real.pi, ∫ q in Set.Ioc 0 Real.pi, K₁ k q) -
        ∫ k in Set.Ioc 0 Real.pi, ∫ q in Set.Ioc 0 Real.pi, K₂ ε k q := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    have hcongr : ∫ k in Set.Ioc 0 Real.pi, I_cut ε k =
        ∫ k in Set.Ioc 0 Real.pi,
          ((∫ q in Set.Ioc 0 Real.pi, K₁ k q) - ∫ q in Set.Ioc 0 Real.pi, K₂ ε k q) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun k hk ↦ ?_
      rw [hI_k k ⟨hk.1.le, hk.2⟩, intervalIntegral.integral_of_le Real.pi_pos.le,
        intervalIntegral.integral_of_le Real.pi_pos.le]
    have hK₁_out : Integrable (fun k ↦ ∫ q in Set.Ioc 0 Real.pi, K₁ k q)
        (volume.restrict (Set.Ioc 0 Real.pi)) := hK₁_prod.integral_prod_left
    have hK₂_out : Integrable (fun k ↦ ∫ q in Set.Ioc 0 Real.pi, K₂ ε k q)
        (volume.restrict (Set.Ioc 0 Real.pi)) := (hK₂_prod ε hε).integral_prod_left
    rw [hcongr, integral_sub hK₁_out hK₂_out]
  have hswap : (∫ k in Set.Ioc 0 Real.pi, ∫ q in Set.Ioc 0 Real.pi, K₁ k q) =
      -∫ k in Set.Ioc 0 Real.pi, ∫ q in Set.Ioc 0 Real.pi, K₂ ε k q := by
    rw [MeasureTheory.integral_integral_swap hK₁_prod]
    simp only [K₁, integral_neg]
  rw [h1_eq, hswap]
  simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
  ring

/-- Vanishing of the first double integral in Eq. (4.23):
$\int_0^\pi \mathrm{d}k \int_0^\pi \mathrm{d}q\,\mathrm{dslope}(\Phi_2, \omega(k), \omega(q))
= 0$. -/
theorem integral_dslope_dispersionPhaseSqDeriv_eq_zero (v : ℕ → ℝ) (J : ℕ) :
    ∫ k in (0 : ℝ)..Real.pi, ∫ q in (0 : ℝ)..Real.pi,
      dslope (dispersionPhaseSqDeriv v J) (realDispersion k) (realDispersion q) = 0 := by
  let Φ₂ := dispersionPhaseSqDeriv v J
  have hd_cont : Continuous fun p : ℝ × ℝ ↦
      dslope Φ₂ (realDispersion p.1) (realDispersion p.2) :=
    (contDiff_dslope_of_contDiff (contDiff_dispersionPhaseSqDeriv v J)).continuous.comp
      ((continuous_realDispersion.comp continuous_fst).prodMk
        (continuous_realDispersion.comp continuous_snd))
  have hΦ₂_cont : Continuous fun x : ℝ ↦ Φ₂ (realDispersion x) :=
    (contDiff_dispersionPhaseSqDeriv v J).continuous.comp continuous_realDispersion
  obtain ⟨M_Φ, hMΦ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hΦ₂_cont.continuousOn (s := Set.Icc (0 : ℝ) Real.pi))
  let M_Φ' := max M_Φ 0
  have hMΦ' : ∀ x ∈ Set.Icc (0 : ℝ) Real.pi, |Φ₂ (realDispersion x)| ≤ M_Φ' := fun x hx ↦
    (hMΦ x hx).trans (le_max_left _ _)
  let K₂ : ℝ → ℝ → ℝ → ℝ := fun ε k q ↦ if ε ≤ |realDispersion q - realDispersion k|
    then Φ₂ (realDispersion k) / (realDispersion q - realDispersion k) else 0
  have hK₂_prod : ∀ ε > 0, Integrable (Function.uncurry (K₂ ε))
      ((volume.restrict (Set.Ioc (0 : ℝ) Real.pi)).prod
        (volume.restrict (Set.Ioc (0 : ℝ) Real.pi))) := fun ε hε ↦ by
    refine integrable_prod_Ioc_of_bound (C := M_Φ' / ε) ?_ fun p hp ↦ ?_
    · exact Measurable.ite (measurableSet_prod_cutoff ε)
        ((hΦ₂_cont.comp continuous_fst).measurable.div
          ((continuous_realDispersion.comp continuous_snd).sub
            (continuous_realDispersion.comp continuous_fst)).measurable)
        measurable_const
    · by_cases hcut : ε ≤ |realDispersion p.2 - realDispersion p.1|
      · simp only [Function.uncurry, K₂, hcut, ↓reduceIte, Real.norm_eq_abs, abs_div]
        exact div_le_div₀ (le_max_right _ _) (hMΦ' p.1 ⟨hp.1.1.le, hp.1.2⟩) hε hcut
      · simp only [Function.uncurry, K₂, hcut, ↓reduceIte, norm_zero]
        exact div_nonneg (le_max_right _ _) hε.le
  have hK₂_k : ∀ ε > 0, ∀ k : ℝ, IntervalIntegrable (K₂ ε k) volume 0 Real.pi := fun ε hε k ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
    have hm : Measurable (K₂ ε k) := Measurable.ite (measurableSet_le measurable_const
        ((continuous_abs.comp (continuous_realDispersion.sub continuous_const)).measurable))
      (measurable_const.div (continuous_realDispersion.sub continuous_const).measurable)
      measurable_const
    refine (integrableOn_const (C := |Φ₂ (realDispersion k)| / ε)
      (hs := measure_Ioc_lt_top.ne)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q ↦ ?_)
    by_cases hcut : ε ≤ |realDispersion q - realDispersion k|
    · simp only [K₂, hcut, ↓reduceIte, Real.norm_eq_abs, abs_div]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hε hcut
    · simp only [K₂, hcut, ↓reduceIte, norm_zero]; positivity
  have hLim1 := tendsto_double_integral_eq_neg_two_mul (G := fun k q ↦
      dslope Φ₂ (realDispersion k) (realDispersion q)) hd_cont hK₂_prod hK₂_k
    fun ε hε k q ↦ by
      simp only [K₂]; rw [abs_sub_comm (realDispersion k) (realDispersion q)]
      by_cases hcut : ε ≤ |realDispersion q - realDispersion k|
      · have hne := abs_pos.mp (hε.trans_le hcut)
        simp only [hcut, ↓reduceIte, dslope_of_ne _ (sub_ne_zero.mp hne), slope_def_field]
        field_simp [sub_ne_zero.mp hne, show realDispersion k - realDispersion q ≠ 0 from
          fun h ↦ hne (by linarith)]
        ring
      · simp [hcut]
  obtain ⟨C, hC⟩ := abs_dispersionPhaseSqDeriv_realDispersion_le v J
  let C' := max C 0
  have hC' : ∀ q : ℝ, |Φ₂ (realDispersion q)| ≤ C' * Real.sin q ^ 2 := fun q ↦
    (hC q).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hLim2 : Tendsto (fun ε : ℝ ↦ -2 * ∫ k in (0 : ℝ)..Real.pi,
      ∫ q in (0 : ℝ)..Real.pi, K₂ ε k q) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hsub : Tendsto (fun ε : ℝ ↦ ∫ k in (0 : ℝ)..Real.pi,
        ∫ q in (0 : ℝ)..Real.pi, K₂ ε k q) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
      rw [show 𝓝 (0 : ℝ) = 𝓝 (∫ _ in Set.Ioc (0 : ℝ) Real.pi, (0 : ℝ)) by simp]
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ C' * Real.log (3 * Real.pi)) ?_ ?_
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        exact (hK₂_prod ε hε).integral_prod_left.aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        refine ae_mem_Ioo_Ioc.mono fun k hk ↦ ?_
        rw [Real.norm_eq_abs, ← intervalIntegral.integral_of_le Real.pi_pos.le]
        have hpull : ∫ q in (0 : ℝ)..Real.pi, K₂ ε k q = Φ₂ (realDispersion k) *
            ∫ q in (0 : ℝ)..Real.pi, if ε ≤ |realDispersion q - realDispersion k|
              then (realDispersion q - realDispersion k)⁻¹ else 0 := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun q _ ↦ ?_
          by_cases hcut : ε ≤ |realDispersion q - realDispersion k|
          · simp [K₂, hcut, div_eq_mul_inv]
          · simp [K₂, hcut]
        rw [hpull, abs_mul]
        have hinv := abs_integral_dispersion_inv_realDispersion_sub_le hk hε
        have hsk := sin_pos_of_mem_Ioo hk
        have hs1 := Real.sin_le_one k
        have hlog_nn : 0 ≤ Real.log (3 * Real.pi) := Real.log_nonneg (by nlinarith [Real.two_le_pi])
        calc |Φ₂ (realDispersion k)| *
              |∫ q in (0 : ℝ)..Real.pi, if ε ≤ |realDispersion q - realDispersion k|
                then (realDispersion q - realDispersion k)⁻¹ else 0|
            ≤ (C' * Real.sin k ^ 2) * (Real.log (3 * Real.pi) / Real.sin k) :=
              mul_le_mul (hC' k) hinv (abs_nonneg _) (by positivity)
          _ = C' * Real.sin k * Real.log (3 * Real.pi) := by field_simp [hsk.ne']
          _ ≤ C' * 1 * Real.log (3 * Real.pi) := by gcongr
          _ = C' * Real.log (3 * Real.pi) := by ring
      · refine ae_mem_Ioo_Ioc.mono fun k hk ↦ ?_
        simp_rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
        have hpull : ∀ ε : ℝ, (∫ q in (0 : ℝ)..Real.pi, K₂ ε k q) = Φ₂ (realDispersion k) *
            ∫ q in (0 : ℝ)..Real.pi, if ε ≤ |realDispersion q - realDispersion k|
              then (realDispersion q - realDispersion k)⁻¹ else 0 := fun ε ↦ by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun q _ ↦ ?_
          by_cases hcut : ε ≤ |realDispersion q - realDispersion k|
          · simp [K₂, hcut, div_eq_mul_inv]
          · simp [K₂, hcut]
        simp_rw [hpull]
        simpa only [mul_zero] using
          (tendsto_symmetric_dispersion_inv_realDispersion_sub hk).const_mul
            (Φ₂ (realDispersion k))
    simpa only [mul_zero] using hsub.const_mul (-2 : ℝ)
  exact tendsto_nhds_unique hLim1 hLim2

private def omegaRemainderAntideriv (v : ℕ → ℝ) (J : ℕ) (k q : ℝ) : ℝ :=
  Real.sin q * dslope (jostOmegaFactor v J) (realDispersion k) (realDispersion q)

private lemma omegaRemainderAntideriv_zero (v : ℕ → ℝ) (J : ℕ) (k : ℝ) :
    omegaRemainderAntideriv v J k 0 = 0 := by simp [omegaRemainderAntideriv]

private lemma omegaRemainderAntideriv_pi (v : ℕ → ℝ) (J : ℕ) (k : ℝ) :
    omegaRemainderAntideriv v J k Real.pi = 0 := by simp [omegaRemainderAntideriv]

private lemma contDiff_omegaRemainderAntideriv (v : ℕ → ℝ) (J : ℕ) (k : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (omegaRemainderAntideriv v J k) := by
  have hd := contDiff_dslope_of_contDiff (contDiff_jostOmegaFactor v J)
  have hcomp : ContDiff ℝ (⊤ : ℕ∞)
      (fun q : ℝ ↦ dslope (jostOmegaFactor v J) (realDispersion k) (realDispersion q)) :=
    hd.comp (contDiff_const.prodMk contDiff_realDispersion)
  exact Real.contDiff_sin.mul hcomp

private lemma continuous_deriv_omegaRemainderAntideriv (v : ℕ → ℝ) (J : ℕ) :
    Continuous fun p : ℝ × ℝ ↦ deriv (omegaRemainderAntideriv v J p.1) p.2 := by
  let D : ℝ × ℝ → ℝ := fun ab ↦ dslope (jostOmegaFactor v J) ab.1 ab.2
  have hD : ContDiff ℝ (⊤ : ℕ∞) D := contDiff_dslope_of_contDiff (contDiff_jostOmegaFactor v J)
  have hEq : (fun p : ℝ × ℝ ↦ deriv (omegaRemainderAntideriv v J p.1) p.2) =
      fun p : ℝ × ℝ ↦ Real.cos p.2 * D (realDispersion p.1, realDispersion p.2) +
        Real.sin p.2 * ((2 * Real.sin p.2) *
          fderiv ℝ D (realDispersion p.1, realDispersion p.2) (0, 1)) := by
    ext ⟨k, q⟩
    have hφ : HasDerivAt (fun t : ℝ ↦ (realDispersion k, realDispersion t))
        (0, 2 * Real.sin q) q :=
      (hasDerivAt_const q (realDispersion k)).prodMk (hasDerivAt_realDispersion q)
    have hD_at : HasFDerivAt D (fderiv ℝ D (realDispersion k, realDispersion q))
        (realDispersion k, realDispersion q) :=
      ((hD.differentiable (by simp)).differentiableAt).hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ D (realDispersion k, realDispersion t))
        ((2 * Real.sin q) * fderiv ℝ D (realDispersion k, realDispersion q) (0, 1)) q := by
      refine (hD_at.comp_hasDerivAt q hφ).congr_deriv ?_
      have hvec : ((0 : ℝ), 2 * Real.sin q) = (2 * Real.sin q) • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hvec, map_smul, smul_eq_mul]
    exact ((Real.hasDerivAt_sin q).mul hcomp).deriv
  rw [hEq]
  have hf_cont : Continuous fun p : ℝ × ℝ ↦
      fderiv ℝ D (realDispersion p.1, realDispersion p.2) (0, 1) :=
    (hD.continuous_fderiv_apply (by simp)).comp
      (((continuous_realDispersion.comp continuous_fst).prodMk
        (continuous_realDispersion.comp continuous_snd)).prodMk continuous_const)
  have hD_cont : Continuous fun p : ℝ × ℝ ↦ D (realDispersion p.1, realDispersion p.2) :=
    hD.continuous.comp ((continuous_realDispersion.comp continuous_fst).prodMk
      (continuous_realDispersion.comp continuous_snd))
  exact ((Real.continuous_cos.comp continuous_snd).mul hD_cont).add
    ((Real.continuous_sin.comp continuous_snd).mul
      (((continuous_const.mul (Real.continuous_sin.comp continuous_snd)).mul hf_cont)))

private lemma dslope_phaseDerivOmega_sub_deriv_g_eq {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) {k q : ℝ} (hω : realDispersion q ≠ realDispersion k) :
    dslope (phaseDerivOmega v J) (realDispersion k) (realDispersion q) -
        deriv (omegaRemainderAntideriv v J k) q =
      (dispersionPhaseProd v J (realDispersion q) -
          dispersionPhaseProd v J (realDispersion k)) /
        (realDispersion q - realDispersion k) ^ 2 -
      (phaseDerivOmega v J (realDispersion k) +
          (1 - realDispersion k / 2) * jostOmegaFactor v J (realDispersion k)) /
        (realDispersion q - realDispersion k) := by
  let ψ := jostOmegaFactor v J
  let Φ := dispersionPhaseProd v J
  let P := phaseDerivOmega v J
  let lam₀ := realDispersion k
  let lam := realDispersion q
  have hsub : lam - lam₀ ≠ 0 := sub_ne_zero.mpr hω
  have hnhds : ∀ᶠ t in 𝓝 q, realDispersion t ≠ lam₀ :=
    continuous_realDispersion.continuousAt.eventually_ne hω
  have hEq : omegaRemainderAntideriv v J k =ᶠ[𝓝 q]
      fun t ↦ (scatteringPhase v J t - Real.sin t * ψ lam₀) / (realDispersion t - lam₀) := by
    refine hnhds.mono fun t ht ↦ ?_
    have ht' : realDispersion t ≠ realDispersion k := ht
    dsimp only [omegaRemainderAntideriv]
    rw [dslope_of_ne _ ht', slope_def_field, scatteringPhase_eq_sin_mul hv t]
    change Real.sin t * ((ψ (realDispersion t) - ψ lam₀) / (realDispersion t - lam₀)) =
      (Real.sin t * ψ (realDispersion t) - Real.sin t * ψ lam₀) / (realDispersion t - lam₀)
    ring
  have hnum : HasDerivAt (fun t : ℝ ↦ scatteringPhase v J t - Real.sin t * ψ lam₀)
      (deriv (scatteringPhase v J) q - Real.cos q * ψ lam₀) q :=
    (((contDiff_scatteringPhase hv).differentiable (by simp) _).hasDerivAt).sub
      ((Real.hasDerivAt_sin q).mul_const (ψ lam₀))
  have hden : HasDerivAt (fun t : ℝ ↦ realDispersion t - lam₀) (2 * Real.sin q) q :=
    (hasDerivAt_realDispersion q).sub_const lam₀
  have hquot := (hnum.div hden hsub).congr_of_eventuallyEq hEq
  rw [hquot.deriv, deriv_scatteringPhase_eq_phaseDerivOmega hv q,
    dslope_of_ne _ hω, slope_def_field]
  have hcos : Real.cos q = 1 - lam / 2 := by dsimp [lam]; rw [realDispersion_def]; ring
  have hsin2 : 2 * Real.sin q ^ 2 = (1 / 2 : ℝ) * lam * (4 - lam) := by
    dsimp [lam]; rw [realDispersion_def]; linarith [Real.cos_sq_add_sin_sq q]
  have hΦq : 2 * Real.sin q * scatteringPhase v J q = Φ lam :=
    deriv_realDispersion_mul_scatteringPhase hv q
  have hΦk : Φ lam₀ = (1 / 2 : ℝ) * lam₀ * (4 - lam₀) * ψ lam₀ := dispersionPhaseProd_apply v J lam₀
  change (P lam - P lam₀) / (lam - lam₀) -
      ((P lam - Real.cos q * ψ lam₀) * (lam - lam₀) -
        (scatteringPhase v J q - Real.sin q * ψ lam₀) * (2 * Real.sin q)) / (lam - lam₀) ^ 2 =
    (Φ lam - Φ lam₀) / (lam - lam₀) ^ 2 - (P lam₀ + (1 - lam₀ / 2) * ψ lam₀) / (lam - lam₀)
  rw [hcos, hΦk, show (scatteringPhase v J q - Real.sin q * ψ lam₀) * (2 * Real.sin q) =
      (2 * Real.sin q * scatteringPhase v J q) - (2 * Real.sin q ^ 2) * ψ lam₀ by ring,
    hΦq, hsin2]
  field_simp [hsub]; ring

/-- **Double-integral reduction (Eqs. (4.24)–(4.25))**:
$-\frac{1}{2\pi^2} \int_0^\pi \int_0^\pi \mathrm{dslope}(\Phi, \omega(k), \omega(q))^2\,
\mathrm{d}q\,\mathrm{d}k = \frac{1}{\pi^2} \int_0^4 \delta(\lambda_1)\,
\mathcal{P}\!\int_0^4 \frac{\delta'(\lambda_2)}{\lambda_2 - \lambda_1}\,\mathrm{d}\lambda_2\,
\mathrm{d}\lambda_1$. -/
theorem neg_half_pi_sq_double_integral_dslope_eq {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) :
    -(1 / (2 * Real.pi ^ 2)) * ∫ k in (0 : ℝ)..Real.pi, ∫ q in (0 : ℝ)..Real.pi,
        (dslope (dispersionPhaseProd v J) (realDispersion k) (realDispersion q)) ^ 2 =
      (1 / Real.pi ^ 2) * ∫ lam₁ in (0 : ℝ)..4,
        spectralPhase v J lam₁ * spectralPhaseDerivPV v J lam₁ := by
  let Φ := dispersionPhaseProd v J
  let P := phaseDerivOmega v J
  let ψ := jostOmegaFactor v J
  let G : ℝ → ℝ → ℝ := fun k q ↦ (dslope Φ (realDispersion k) (realDispersion q)) ^ 2
  have hG_cont : Continuous (Function.uncurry G) :=
    ((contDiff_dslope_of_contDiff (contDiff_dispersionPhaseProd v J)).continuous.comp
      ((continuous_realDispersion.comp continuous_fst).prodMk
        (continuous_realDispersion.comp continuous_snd))).pow 2
  have hΦ_cont : Continuous fun x : ℝ ↦ Φ (realDispersion x) :=
    (contDiff_dispersionPhaseProd v J).continuous.comp continuous_realDispersion
  obtain ⟨M_Φ, hMΦ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hΦ_cont.continuousOn (s := Set.Icc (0 : ℝ) Real.pi))
  let M_Φ' := max M_Φ 0
  have hMΦ' : ∀ x ∈ Set.Icc (0 : ℝ) Real.pi, |Φ (realDispersion x)| ≤ M_Φ' := fun x hx ↦
    (hMΦ x hx).trans (le_max_left _ _)
  let K₂ : ℝ → ℝ → ℝ → ℝ := fun ε k q ↦ if ε ≤ |realDispersion q - realDispersion k|
    then Φ (realDispersion k) * (Φ (realDispersion q) - Φ (realDispersion k)) /
      (realDispersion q - realDispersion k) ^ 2 else 0
  have hK₂_prod : ∀ ε > 0, Integrable (Function.uncurry (K₂ ε))
      ((volume.restrict (Set.Ioc (0 : ℝ) Real.pi)).prod
        (volume.restrict (Set.Ioc (0 : ℝ) Real.pi))) := fun ε hε ↦ by
    refine integrable_prod_Ioc_of_bound (C := M_Φ' * (2 * M_Φ') / ε ^ 2) ?_ fun p hp ↦ ?_
    · exact Measurable.ite (measurableSet_prod_cutoff ε)
        (((hΦ_cont.comp continuous_fst).mul
          ((hΦ_cont.comp continuous_snd).sub (hΦ_cont.comp continuous_fst))).measurable.div
          (((continuous_realDispersion.comp continuous_snd).sub
            (continuous_realDispersion.comp continuous_fst)).pow 2).measurable)
        measurable_const
    · by_cases hcut : ε ≤ |realDispersion p.2 - realDispersion p.1|
      · simp only [Function.uncurry, K₂, hcut, ↓reduceIte, Real.norm_eq_abs, abs_div, abs_mul,
          abs_sq]
        have h1 := hMΦ' p.1 ⟨hp.1.1.le, hp.1.2⟩
        have hdiff : |Φ (realDispersion p.2) - Φ (realDispersion p.1)| ≤ 2 * M_Φ' :=
          (abs_sub _ _).trans (by linarith [hMΦ' p.2 ⟨hp.2.1.le, hp.2.2⟩])
        have hden : ε ^ 2 ≤ (realDispersion p.2 - realDispersion p.1) ^ 2 := by
          rw [← sq_abs (realDispersion p.2 - realDispersion p.1)]; gcongr
        exact div_le_div₀ (by positivity)
          (mul_le_mul h1 hdiff (abs_nonneg _) (le_max_right _ _)) (sq_pos_of_pos hε) hden
      · simp only [Function.uncurry, K₂, hcut, ↓reduceIte, norm_zero]
        exact div_nonneg
          (mul_nonneg (le_max_right _ _) (mul_nonneg (by positivity) (le_max_right _ _)))
          (sq_nonneg _)
  have hK₂_k : ∀ ε > 0, ∀ k : ℝ, IntervalIntegrable (K₂ ε k) volume 0 Real.pi := fun ε hε k ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
    have hm : Measurable (K₂ ε k) := Measurable.ite (measurableSet_le measurable_const
        ((continuous_abs.comp (continuous_realDispersion.sub continuous_const)).measurable))
      ((measurable_const.mul (hΦ_cont.sub continuous_const).measurable).div
        ((continuous_realDispersion.sub continuous_const).pow 2).measurable)
      measurable_const
    refine (integrableOn_const (C := |Φ (realDispersion k)| * (M_Φ' + |Φ (realDispersion k)|) /
        ε ^ 2) (hs := measure_Ioc_lt_top.ne)).mono' hm.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun q hq ↦ ?_)
    by_cases hcut : ε ≤ |realDispersion q - realDispersion k|
    · simp only [K₂, hcut, ↓reduceIte, Real.norm_eq_abs, abs_div, abs_mul, abs_sq]
      have hdiff : |Φ (realDispersion q) - Φ (realDispersion k)| ≤
          M_Φ' + |Φ (realDispersion k)| :=
        (abs_sub _ _).trans (add_le_add_left (hMΦ' q ⟨hq.1.le, hq.2⟩) _)
      have hden : ε ^ 2 ≤ (realDispersion q - realDispersion k) ^ 2 := by
        rw [← sq_abs (realDispersion q - realDispersion k)]; gcongr
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)) (sq_pos_of_pos hε) hden
    · simp only [K₂, hcut, ↓reduceIte, norm_zero]; positivity
  have hLim1 := (tendsto_double_integral_eq_neg_two_mul hG_cont hK₂_prod hK₂_k fun ε hε k q ↦ by
    dsimp only [G, K₂]; rw [abs_sub_comm (realDispersion k) (realDispersion q)]
    by_cases hcut : ε ≤ |realDispersion q - realDispersion k|
    · have hne := abs_pos.mp (hε.trans_le hcut)
      simp only [hcut, ↓reduceIte, dslope_of_ne _ (sub_ne_zero.mp hne), slope_def_field]
      field_simp [sub_ne_zero.mp hne, show realDispersion k - realDispersion q ≠ 0 from
        fun h ↦ hne (by linarith)]
      ring
    · simp [hcut]).const_mul (-(1 / (2 * Real.pi ^ 2)))
  have hLim1' : Tendsto (fun ε : ℝ ↦
      (1 / Real.pi ^ 2) * ∫ k in (0 : ℝ)..Real.pi, ∫ q in (0 : ℝ)..Real.pi, K₂ ε k q)
      (𝓝[>] (0 : ℝ))
      (𝓝 (-(1 / (2 * Real.pi ^ 2)) * ∫ k in (0 : ℝ)..Real.pi, ∫ q in (0 : ℝ)..Real.pi, G k q)) :=
    hLim1.congr fun ε ↦ by ring
  let C_k : ℝ → ℝ := fun k ↦ P (realDispersion k) +
    (1 - realDispersion k / 2) * ψ (realDispersion k)
  let H : ℝ → ℝ → ℝ := fun k q ↦ Φ (realDispersion k) *
    (dslope P (realDispersion k) (realDispersion q) - deriv (omegaRemainderAntideriv v J k) q)
  have hC_cont : Continuous C_k :=
    ((contDiff_phaseDerivOmega v J).continuous.comp continuous_realDispersion).add
      ((continuous_const.sub (continuous_realDispersion.div_const 2)).mul
        ((contDiff_jostOmegaFactor v J).continuous.comp continuous_realDispersion))
  have hH_cont : Continuous (Function.uncurry H) :=
    (hΦ_cont.comp continuous_fst).mul
      (((contDiff_dslope_of_contDiff (contDiff_phaseDerivOmega v J)).continuous.comp
        ((continuous_realDispersion.comp continuous_fst).prodMk
          (continuous_realDispersion.comp continuous_snd))).sub
        (continuous_deriv_omegaRemainderAntideriv v J))
  let K₃ : ℝ → ℝ → ℝ → ℝ := fun ε k q ↦ Φ (realDispersion k) * C_k k *
    if ε ≤ |realDispersion q - realDispersion k|
      then (realDispersion q - realDispersion k)⁻¹ else 0
  obtain ⟨M_H, hMH⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hH_cont.continuousOn (s := Set.Icc (0 : ℝ) Real.pi ×ˢ Set.Icc (0 : ℝ) Real.pi))
  let M_H' := max M_H 0
  have hMH' : ∀ k ∈ Set.Icc (0 : ℝ) Real.pi, ∀ q ∈ Set.Icc (0 : ℝ) Real.pi, |H k q| ≤ M_H' :=
    fun k hk q hq ↦ (hMH (k, q) ⟨hk, hq⟩).trans (le_max_left _ _)
  obtain ⟨M_ψ, hMψ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((contDiff_jostOmegaFactor v J).continuous.comp continuous_realDispersion).continuousOn
      (s := Set.Icc (0 : ℝ) Real.pi))
  let M_ψ' := max M_ψ 0
  have hMψ' : ∀ k ∈ Set.Icc (0 : ℝ) Real.pi, |ψ (realDispersion k)| ≤ M_ψ' :=
    fun k hk ↦ (hMψ k hk).trans (le_max_left _ _)
  obtain ⟨M_C, hMC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hC_cont.continuousOn (s := Set.Icc (0 : ℝ) Real.pi))
  let M_C' := max M_C 0
  have hMC' : ∀ k ∈ Set.Icc (0 : ℝ) Real.pi, |C_k k| ≤ M_C' :=
    fun k hk ↦ (hMC k hk).trans (le_max_left _ _)
  have hK₃_prod : ∀ ε > 0, Integrable (Function.uncurry (K₃ ε))
      ((volume.restrict (Set.Ioc (0 : ℝ) Real.pi)).prod
        (volume.restrict (Set.Ioc (0 : ℝ) Real.pi))) := fun ε hε ↦ by
    refine integrable_prod_Ioc_of_bound (C := M_Φ' * M_C' / ε) ?_ fun p hp ↦ ?_
    · exact (((hΦ_cont.comp continuous_fst).mul (hC_cont.comp continuous_fst)).measurable).mul
        (Measurable.ite (measurableSet_prod_cutoff ε)
          ((continuous_realDispersion.comp continuous_snd).sub
            (continuous_realDispersion.comp continuous_fst)).measurable.inv
          measurable_const)
    · by_cases hcut : ε ≤ |realDispersion p.2 - realDispersion p.1|
      · simp only [Function.uncurry, K₃, hcut, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_inv]
        exact (mul_le_mul (mul_le_mul (hMΦ' p.1 ⟨hp.1.1.le, hp.1.2⟩)
            (hMC' p.1 ⟨hp.1.1.le, hp.1.2⟩) (abs_nonneg _) (le_max_right _ _))
          (inv_anti₀ hε hcut) (by positivity) (by positivity)).trans_eq (div_eq_mul_inv _ _).symm
      · simp only [Function.uncurry, K₃, hcut, ↓reduceIte, mul_zero, norm_zero]
        exact div_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) hε.le
  have hK₃_k : ∀ ε > 0, ∀ k : ℝ, IntervalIntegrable (K₃ ε k) volume 0 Real.pi := fun ε hε k ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
    have hm : Measurable (K₃ ε k) := measurable_const.mul
      (Measurable.ite (measurableSet_le measurable_const
          ((continuous_abs.comp (continuous_realDispersion.sub continuous_const)).measurable))
        (continuous_realDispersion.sub continuous_const).measurable.inv measurable_const)
    refine (integrableOn_const (C := |Φ (realDispersion k) * C_k k| / ε)
      (hs := measure_Ioc_lt_top.ne)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q ↦ ?_)
    by_cases hcut : ε ≤ |realDispersion q - realDispersion k|
    · simp only [K₃, hcut, ↓reduceIte, Real.norm_eq_abs]
      rw [abs_mul (Φ (realDispersion k) * C_k k) _, abs_inv]
      exact (mul_le_mul_of_nonneg_left (inv_anti₀ hε hcut) (abs_nonneg _)).trans_eq
        (div_eq_mul_inv _ _).symm
    · simp only [K₃, hcut, ↓reduceIte, mul_zero, norm_zero]; positivity
  have hH_split : ∀ ε > 0, (∫ k in (0 : ℝ)..Real.pi, ∫ q in (0 : ℝ)..Real.pi, K₂ ε k q) =
      (∫ k in (0 : ℝ)..Real.pi, ∫ q in (0 : ℝ)..Real.pi,
        if ε ≤ |realDispersion q - realDispersion k| then H k q else 0) +
      ∫ k in (0 : ℝ)..Real.pi, ∫ q in (0 : ℝ)..Real.pi, K₃ ε k q := by
    intro ε hε
    have hH_prod := integrable_prod_cutoff_of_bound hH_cont hMH' ε
    have hinner : ∀ k : ℝ, (∫ q in (0 : ℝ)..Real.pi, K₂ ε k q) =
        (∫ q in (0 : ℝ)..Real.pi,
          if ε ≤ |realDispersion q - realDispersion k| then H k q else 0) +
        ∫ q in (0 : ℝ)..Real.pi, K₃ ε k q := fun k ↦ by
      have hH_k : IntervalIntegrable (fun q ↦
          if ε ≤ |realDispersion q - realDispersion k| then H k q else 0) volume 0 Real.pi := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
        have hm : Measurable fun q : ℝ ↦
            if ε ≤ |realDispersion q - realDispersion k| then H k q else 0 :=
          Measurable.ite (measurableSet_le measurable_const
              ((continuous_abs.comp (continuous_realDispersion.sub continuous_const)).measurable))
            (hH_cont.comp (continuous_const.prodMk continuous_id)).measurable measurable_const
        have hcont_H : Continuous fun q ↦ H k q :=
          hH_cont.comp (continuous_const.prodMk continuous_id)
        obtain ⟨Mk, hMk⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (hcont_H.continuousOn (s := Set.Icc (0 : ℝ) Real.pi))
        refine (integrableOn_const (C := max Mk 0) (hs := measure_Ioc_lt_top.ne)).mono'
          hm.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioc fun q hq ↦ ?_)
        by_cases hcut : ε ≤ |realDispersion q - realDispersion k|
        · simp only [hcut, ↓reduceIte, Real.norm_eq_abs]
          exact (hMk q ⟨hq.1.le, hq.2⟩).trans (le_max_left _ _)
        · simp only [hcut, ↓reduceIte, norm_zero]; exact le_max_right _ _
      rw [← intervalIntegral.integral_add hH_k (hK₃_k ε hε k)]
      refine intervalIntegral.integral_congr fun q _ ↦ ?_
      by_cases hcut : ε ≤ |realDispersion q - realDispersion k|
      · have hω : realDispersion q ≠ realDispersion k :=
          sub_ne_zero.mp (abs_pos.mp (hε.trans_le hcut))
        dsimp only [K₂, K₃, H, C_k, Φ, P, ψ]
        simp only [hcut, ↓reduceIte]
        rw [dslope_phaseDerivOmega_sub_deriv_g_eq hv hω]
        have hsub : realDispersion q - realDispersion k ≠ 0 := sub_ne_zero.mpr hω
        field_simp [hsub]; ring
      · simp [K₂, K₃, hcut]
    have hH_out : IntervalIntegrable (fun k ↦ ∫ q in (0 : ℝ)..Real.pi,
        if ε ≤ |realDispersion q - realDispersion k| then H k q else 0) volume 0 Real.pi := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
      simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
      exact hH_prod.integral_prod_left
    have hK₃_out : IntervalIntegrable (fun k ↦ ∫ q in (0 : ℝ)..Real.pi, K₃ ε k q)
        volume 0 Real.pi := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
      simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
      exact (hK₃_prod ε hε).integral_prod_left
    simp_rw [hinner]
    exact intervalIntegral.integral_add hH_out hK₃_out
  have hLim_H := tendsto_double_integral_cutoff_continuous hH_cont
  have hH_val : ∫ k in (0 : ℝ)..Real.pi, ∫ q in (0 : ℝ)..Real.pi, H k q =
      ∫ lam₁ in (0 : ℝ)..4, spectralPhase v J lam₁ * spectralPhaseDerivPV v J lam₁ := by
    have hinner : ∀ k : ℝ, (∫ q in (0 : ℝ)..Real.pi, H k q) =
        Φ (realDispersion k) *
          ∫ q in (0 : ℝ)..Real.pi, dslope P (realDispersion k) (realDispersion q) := fun k ↦ by
      have hi1 : IntervalIntegrable (fun q ↦ dslope P (realDispersion k) (realDispersion q))
          volume 0 Real.pi :=
        ((contDiff_dslope_of_contDiff (contDiff_phaseDerivOmega v J)).continuous.comp
          (continuous_const.prodMk continuous_realDispersion)).intervalIntegrable 0 Real.pi
      have hi2 : IntervalIntegrable (deriv (omegaRemainderAntideriv v J k)) volume 0 Real.pi :=
        ((contDiff_omegaRemainderAntideriv v J k).continuous_deriv (by simp)).intervalIntegrable
          0 Real.pi
      have hzero : ∫ q in (0 : ℝ)..Real.pi, deriv (omegaRemainderAntideriv v J k) q = 0 := by
        rw [intervalIntegral.integral_deriv_eq_sub
            (fun q _ ↦ (contDiff_omegaRemainderAntideriv v J k).differentiable (by simp) q) hi2,
          omegaRemainderAntideriv_pi, omegaRemainderAntideriv_zero, sub_self]
      simp only [H]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi1 hi2, hzero,
        sub_zero]
    simp_rw [hinner]
    rw [integral_realDispersion_change]
    rw [intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_of_le Real.pi_pos.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun k hk ↦ ?_
    dsimp only [Φ, P]
    rw [← spectralPhaseDerivPV_realDispersion_eq hv hk,
      spectralPhase_realDispersion v J ⟨hk.1.le, hk.2.le⟩,
      ← deriv_realDispersion_mul_scatteringPhase hv k]; ring
  have hLim_K₃ : Tendsto (fun ε : ℝ ↦ ∫ k in (0 : ℝ)..Real.pi, ∫ q in (0 : ℝ)..Real.pi,
      K₃ ε k q) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    rw [show 𝓝 (0 : ℝ) = 𝓝 (∫ _ in Set.Ioc (0 : ℝ) Real.pi, (0 : ℝ)) by simp]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ 2 * M_ψ' * M_C' * Real.log (3 * Real.pi)) ?_ ?_
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact (hK₃_prod ε hε).integral_prod_left.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      refine ae_mem_Ioo_Ioc.mono fun k hk ↦ ?_
      rw [Real.norm_eq_abs, ← intervalIntegral.integral_of_le Real.pi_pos.le]
      have hpull : ∫ q in (0 : ℝ)..Real.pi, K₃ ε k q = (Φ (realDispersion k) * C_k k) *
          ∫ q in (0 : ℝ)..Real.pi, if ε ≤ |realDispersion q - realDispersion k|
            then (realDispersion q - realDispersion k)⁻¹ else 0 := by
        rw [← intervalIntegral.integral_const_mul]
      rw [hpull, abs_mul]
      have hΦ_eq : Φ (realDispersion k) = 2 * Real.sin k ^ 2 * ψ (realDispersion k) := by
        dsimp only [Φ, ψ]; rw [dispersionPhaseProd_apply]
        have hsin2 : (1 / 2 : ℝ) * realDispersion k * (4 - realDispersion k) =
            2 * Real.sin k ^ 2 := by
          rw [realDispersion_def]; linarith [Real.cos_sq_add_sin_sq k]
        rw [hsin2]
      have hΦC_bd : |Φ (realDispersion k) * C_k k| ≤ 2 * Real.sin k ^ 2 * M_ψ' * M_C' := by
        rw [abs_mul, hΦ_eq, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
          abs_of_nonneg (sq_nonneg _)]
        have hψb := hMψ' k ⟨hk.1.le, hk.2.le⟩
        have hCb := hMC' k ⟨hk.1.le, hk.2.le⟩
        exact mul_le_mul (mul_le_mul_of_nonneg_left hψb (by positivity)) hCb (abs_nonneg _)
          (mul_nonneg (by positivity) (le_max_right _ _))
      have hinv := abs_integral_dispersion_inv_realDispersion_sub_le hk hε
      have hsk := sin_pos_of_mem_Ioo hk
      have hs1 := Real.sin_le_one k
      have hlog_nn : 0 ≤ Real.log (3 * Real.pi) := Real.log_nonneg (by nlinarith [Real.two_le_pi])
      have hmul := mul_le_mul hΦC_bd hinv (abs_nonneg _) (mul_nonneg
        (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (le_max_right _ _))
        (le_max_right _ _))
      have heq_sin : (2 * Real.sin k ^ 2 * M_ψ' * M_C') * (Real.log (3 * Real.pi) / Real.sin k) =
          2 * Real.sin k * M_ψ' * M_C' * Real.log (3 * Real.pi) := by
        field_simp [hsk.ne']
      refine hmul.trans (heq_sin.le.trans ?_)
      have h1 : 2 * Real.sin k * M_ψ' * M_C' * Real.log (3 * Real.pi) ≤
          2 * 1 * M_ψ' * M_C' * Real.log (3 * Real.pi) := by
        have hMψnn : 0 ≤ M_ψ' := le_max_right _ _
        have hMCnn : 0 ≤ M_C' := le_max_right _ _
        gcongr
      linarith
    · refine ae_mem_Ioo_Ioc.mono fun k hk ↦ ?_
      simp_rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
      have hpull : ∀ ε : ℝ, (∫ q in (0 : ℝ)..Real.pi, K₃ ε k q) =
          (Φ (realDispersion k) * C_k k) *
            ∫ q in (0 : ℝ)..Real.pi, if ε ≤ |realDispersion q - realDispersion k|
              then (realDispersion q - realDispersion k)⁻¹ else 0 := fun ε ↦ by
        rw [← intervalIntegral.integral_const_mul]
      simp_rw [hpull]
      simpa only [mul_zero] using (tendsto_symmetric_dispersion_inv_realDispersion_sub hk).const_mul
        (Φ (realDispersion k) * C_k k)
  have hLim2 : Tendsto (fun ε : ℝ ↦
      (1 / Real.pi ^ 2) * ∫ k in (0 : ℝ)..Real.pi, ∫ q in (0 : ℝ)..Real.pi, K₂ ε k q)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((1 / Real.pi ^ 2) * ∫ lam₁ in (0 : ℝ)..4,
        spectralPhase v J lam₁ * spectralPhaseDerivPV v J lam₁)) := by
    have hsum := ((hLim_H.add hLim_K₃).const_mul (1 / Real.pi ^ 2)).congr' <| by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [← hH_split ε hε]
    simpa only [hH_val, add_zero] using hsum
  exact tendsto_nhds_unique hLim1' hLim2

end Papers.arxiv_1404_4325
