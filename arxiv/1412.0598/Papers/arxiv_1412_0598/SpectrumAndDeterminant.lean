module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saidakhmat N. Lakaev, Maslina Darus, Said
   T. Dustov, "Threshold phenomenon for a family of the Generalized Generalized Friedrichs
   models with the perturbation of rank one", arXiv:1412.0598 (v1),
   https://arxiv.org/abs/1412.0598v1. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Fredholm.EssentialSpectrum
public import PaperLib.Analysis.MIsometry.MultiplicationSpectrum
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_1412_0598.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.DerivedSet
import TauCeti.Analysis.Analytic.Complexification.Neighborhood
import TauCeti.Analysis.Analytic.ContinuousMap
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Spectrum, Positivity, and Fredholm Determinant of the Generalized Friedrichs Model

This module establishes the spectral infrastructure for the rank-one perturbed Generalized
Friedrichs operator $H_\mu(p) = H_0(p) + \mu \Phi^* \Phi$ on $L^2(\mathbb{T}^3)$ under standard
Lean axioms:

* Torus measure positivity (`measure_pos_of_isOpen_nonempty`, `integral_pos_of_continuous_nonneg`)
  and infinite-dimensionality of $L^2(\mathbb{T}^3)$ (`infiniteDimensional_torusL2`).
* Self-adjointness of $H_0(p)$ and $H_\mu(p)$ for real $\mu$, positivity and compactness of the
  rank-one perturbation $\Phi^* \Phi$, and Weyl's essential spectrum identity
  $\sigma_{\mathrm{ess}}(H_\mu(p)) = \sigma(H_0(p)) = [m(p), M(p)]$.
* Absence of eigenvalues below $m(p)$ for $\mu \ge 0$ (`no_eigenvalue_below_spectralMin`,
  Remark 1.7) and outside $\mathbb{R}$.
* The Fredholm determinant characterization (`hasEigenvalue_iff_fredholmDet_eq_zero`, Lemma 2.2)
  and explicit real-analytic eigenfunctions outside the essential spectrum.
* Positivity, strict monotonicity, asymptotics, differentiability, and joint real-analyticity of
  $\Omega(p; x)$ and $\Delta(\mu, p; x)$ above $M(p)$.

## Source correspondence

* `arXiv:1412.0598v1`, `LDD_JMAA.tex`, Section 1 (essential spectrum lines 401–410,
  Remark 1.7) and Section 2 (Lemma 2.2, Eq. (2.3), and
  analyticity of $\Delta(\mu, p; z)$ above $M(p)$ used in Section 2 lines 853–904).
-/

public section

noncomputable section

namespace Papers.arxiv_1412_0598

open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ContDiff Manifold ENNReal InnerProductSpace
open scoped Papers.arxiv_1412_0598

/-! ### Torus topology, measure, and positivity helpers -/

/-- Every nonempty open subset of $\mathbb{T}^3$ has positive Haar measure. -/
theorem measure_pos_of_isOpen_nonempty {U : Set Torus3} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < (volume : Measure Torus3) U :=
  hU.measure_pos (volume : Measure Torus3) hne

/-- The integral of a continuous nonnegative function on $\mathbb{T}^3$ that is strictly positive
at some point is strictly positive. -/
theorem integral_pos_of_continuous_nonneg {g : Torus3 → ℝ} (hg : Continuous g)
    (hnn : ∀ s : Torus3, 0 ≤ g s) {q : Torus3} (hq : 0 < g q) :
    0 < ∫ s : Torus3, g s := by
  let U : Set Torus3 := g ⁻¹' Set.Ioi (g q / 2)
  have hUo : IsOpen U := isOpen_Ioi.preimage hg
  have hUpos : 0 < (volume : Measure Torus3) U :=
    measure_pos_of_isOpen_nonempty hUo ⟨q, by simp [U, hq]⟩
  have hUreal : 0 < (volume : Measure Torus3).real U :=
    ENNReal.toReal_pos hUpos.ne' (measure_ne_top volume U)
  have hint : Integrable g (volume : Measure Torus3) := hg.integrable_of_compactSpace
  have h1 : (g q / 2) * (volume : Measure Torus3).real U ≤ ∫ s in U, g s := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on integrableOn_const hint.integrableOn hUo.measurableSet ?_
    intro s hs
    exact le_of_lt hs
  have h2 : ∫ s in U, g s ≤ ∫ s : Torus3, g s :=
    setIntegral_le_integral hint (Filter.Eventually.of_forall hnn)
  exact lt_of_lt_of_le (mul_pos (half_pos hq) hUreal) (h1.trans h2)

/-- The Hilbert space $L^2(\mathbb{T}^3)$ is infinite-dimensional. -/
theorem infiniteDimensional_torusL2 : ¬ FiniteDimensional ℂ TorusL2 := by
  intro hfin
  let n : ℕ := Module.finrank ℂ TorusL2 + 1
  let cosTorus : Torus3 → ℝ :=
    fun q ↦ Function.Periodic.lift (f := Real.cos) (c := 2 * Real.pi) Real.cos_periodic (q 0)
  have hcos_cont : Continuous cosTorus :=
    (Real.continuous_cos.quotient_lift _).comp (continuous_apply 0)
  let a : ℕ → ℝ := fun k ↦ Real.pi * ((k : ℝ) + 1 / 2) / ((n : ℝ) + 2)
  let b : ℕ → ℝ := fun k ↦ Real.pi * ((k : ℝ) + 1) / ((n : ℝ) + 2)
  let c : ℕ → ℝ := fun k ↦ Real.pi * ((k : ℝ) + 3 / 2) / ((n : ℝ) + 2)
  let U : Fin n → Set Torus3 := fun k ↦ cosTorus ⁻¹' Set.Ioo (Real.cos (c k)) (Real.cos (a k))
  have ha0 : ∀ k : Fin n, 0 ≤ a k := fun k ↦ by
    dsimp [a]
    positivity
  have hcpi : ∀ k : Fin n, c k ≤ Real.pi := fun k ↦ by
    dsimp [c]
    have hk : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hab : ∀ k : Fin n, a k < b k := fun k ↦ by
    dsimp [a, b]
    gcongr
    linarith
  have hbc : ∀ k : Fin n, b k < c k := fun k ↦ by
    dsimp [b, c]
    gcongr
    linarith
  have ha_mem : ∀ k : Fin n, a k ∈ Set.Icc 0 Real.pi := fun k ↦
    ⟨ha0 k, (hab k).le.trans ((hbc k).le.trans (hcpi k))⟩
  have hb_mem : ∀ k : Fin n, b k ∈ Set.Icc 0 Real.pi := fun k ↦
    ⟨(ha0 k).trans (hab k).le, (hbc k).le.trans (hcpi k)⟩
  have hc_mem : ∀ k : Fin n, c k ∈ Set.Icc 0 Real.pi := fun k ↦
    ⟨(ha0 k).trans ((hab k).le.trans (hbc k).le), hcpi k⟩
  have hU_open : ∀ k, IsOpen (U k) := fun k ↦ isOpen_Ioo.preimage hcos_cont
  have hU_nonempty : ∀ k, (U k).Nonempty := fun k ↦ by
    refine ⟨fun _ ↦ (b k : AddCircle (2 * Real.pi)), ?_⟩
    simp only [U, Set.mem_preimage, Set.mem_Ioo, cosTorus, Function.Periodic.lift_coe]
    exact ⟨Real.strictAntiOn_cos (hb_mem k) (hc_mem k) (hbc k),
      Real.strictAntiOn_cos (ha_mem k) (hb_mem k) (hab k)⟩
  have hU_disj : ∀ i j : Fin n, i ≠ j → Disjoint (U i) (U j) := by
    have hlt_disj : ∀ i j : Fin n, (i : ℕ) < (j : ℕ) → Disjoint (U i) (U j) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro q hqi hqj
      have hca : c i ≤ a j := by
        dsimp [c, a]
        have hij' : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        nlinarith [Real.pi_pos]
      have hcos_le : Real.cos (a j) ≤ Real.cos (c i) :=
        Real.strictAntiOn_cos.antitoneOn (hc_mem i) (ha_mem j) hca
      exact not_lt_of_ge hcos_le (hqi.1.trans hqj.2)
    intro i j hij
    rcases lt_trichotomy (i : ℕ) (j : ℕ) with h | h | h
    · exact hlt_disj i j h
    · exact (hij (Fin.ext h)).elim
    · exact (hlt_disj j i h).symm
  let f : Fin n → TorusL2 := fun i ↦
    indicatorConstLp 2 (hU_open i).measurableSet (measure_ne_top volume (U i)) (1 : ℂ)
  have hf_ne : ∀ i, f i ≠ 0 := fun i hfi ↦ by
    have hpos : 0 < ‖f i‖ := by
      simp only [f, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul]
      exact Real.rpow_pos_of_pos
        (ENNReal.toReal_pos (measure_pos_of_isOpen_nonempty (hU_open i) (hU_nonempty i)).ne'
          (measure_ne_top volume (U i))) _
    rw [hfi, norm_zero] at hpos
    exact lt_irrefl 0 hpos
  have hf_orth : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℂ = 0 := fun i j hij ↦ by
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure Torus3))
        (hs := (hU_open i).measurableSet) (hμs := measure_ne_top volume (U i)) (c := (1 : ℂ)),
      indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure Torus3))
        (hs := (hU_open j).measurableSet) (hμs := measure_ne_top volume (U j)) (c := (1 : ℂ))]
      with s hsi hsj
    rw [hsi, hsj]
    by_cases hmem : s ∈ U i
    · have hnot : s ∉ U j := (hU_disj i j hij).notMem_of_mem_left hmem
      simp [Set.indicator_of_notMem hnot]
    · simp [Set.indicator_of_notMem hmem]
  have hf_indep : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hc i
    have h0 : ⟪f i, ∑ j : Fin n, coeff j • f j⟫_ℂ = 0 := by rw [hc, inner_zero_right]
    rw [inner_sum] at h0
    have hterm : ∑ j : Fin n, ⟪f i, coeff j • f j⟫_ℂ = coeff i * ⟪f i, f i⟫_ℂ := by
      rw [Finset.sum_eq_single i
        (fun j _ hji ↦ by rw [inner_smul_right, hf_orth i j hji.symm, mul_zero])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim), inner_smul_right]
    rw [hterm, mul_eq_zero] at h0
    rcases h0 with hci | hff
    · exact hci
    · exact (hf_ne i (inner_self_eq_zero.mp hff)).elim
  have hle : n ≤ Module.finrank ℂ TorusL2 := by
    simpa [Fintype.card_fin] using hf_indep.fintype_card_le_finrank
  omega

/-! ### Self-adjointness, compactness, and positivity (Remark 1.7) -/

/-- The unperturbed multiplication operator $H_0(p)$ is self-adjoint when $w_p$ is continuous. -/
theorem freeOperator_isSelfAdjoint {w : Torus3 × Torus3 → ℝ} {p : Torus3}
    (hw : Continuous (dispersionSlice w p)) :
    IsSelfAdjoint (freeOperator w p) := by
  rw [freeOperator_def, isSelfAdjoint_iff', Lp.adjoint_multiplicationOperator]
  congr 1
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (dispersionSymbol w p),
    dispersionSymbol_coeFn_of_continuous hw] with q hstar hq
  rw [hstar, Pi.star_apply, hq, Complex.star_def, Complex.conj_ofReal]

/-- The rank-one perturbation $V = \Phi^* \Phi$ is a positive operator on $L^2(\mathbb{T}^3)$. -/
theorem rankOnePerturbation_isPositive (φ : Torus3 → ℝ) :
    (rankOnePerturbation φ).IsPositive := by
  rw [rankOnePerturbation_def, rankOneAdjoint_def]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self (rankOneFunctional φ)

/-- The rank-one perturbation $V = \Phi^* \Phi$ is self-adjoint. -/
theorem rankOnePerturbation_isSelfAdjoint (φ : Torus3 → ℝ) :
    IsSelfAdjoint (rankOnePerturbation φ) :=
  (rankOnePerturbation_isPositive φ).isSelfAdjoint

/-- Nonnegativity of the quadratic form $\mathrm{Re}\, \langle V f, f \rangle \ge 0$. -/
theorem rankOnePerturbation_re_inner_nonneg (φ : Torus3 → ℝ) (f : TorusL2) :
    0 ≤ RCLike.re ⟪rankOnePerturbation φ f, f⟫_ℂ :=
  (rankOnePerturbation_isPositive φ).re_inner_nonneg_left f

/-- The perturbed Generalized Friedrichs operator $H_\mu(p)$ is self-adjoint for real $\mu$ and
continuous $w_p$. -/
theorem friedrichsOperator_isSelfAdjoint {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {μ : ℝ} {p : Torus3} (hw : Continuous (dispersionSlice w p)) :
    IsSelfAdjoint (friedrichsOperator φ w μ p) := by
  rw [friedrichsOperator_def]
  exact (freeOperator_isSelfAdjoint hw).add
    (IsSelfAdjoint.smul (by rw [isSelfAdjoint_iff, Complex.star_def, Complex.conj_ofReal])
      (rankOnePerturbation_isSelfAdjoint φ))

/-- The rank-one perturbation $V = \Phi^* \Phi$ is a compact operator on $L^2(\mathbb{T}^3)$. -/
theorem isCompactOperator_rankOnePerturbation (φ : Torus3 → ℝ) :
    IsCompactOperator (rankOnePerturbation φ) := by
  rw [rankOnePerturbation_def, ContinuousLinearMap.coe_comp]
  exact (isCompactOperator_of_locallyCompactSpace_dom (rankOneFunctional φ)).clm_comp
    (rankOneAdjoint φ)

/-! ### Essential spectrum (`LDD_JMAA.tex` lines 401–410) -/

/-- For a continuous function $g : \mathbb{T}^3 \to \mathbb{R}$, its essential range equals its
image. -/
theorem essRange_eq_range_of_continuous_torus3 {g : Torus3 → ℝ} (hg : Continuous g) :
    essRange g (volume : Measure Torus3) = Set.range g := by
  apply Set.Subset.antisymm
  · exact essRange_subset_of_ae (isCompact_range hg).isClosed
      (Filter.Eventually.of_forall fun q ↦ ⟨q, rfl⟩)
  · rintro _ ⟨q, rfl⟩
    rw [mem_essRange_iff_open]
    intro U hU hqU
    have hpre : IsOpen (g ⁻¹' U) := hU.preimage hg
    exact (measure_pos_of_isOpen_nonempty hpre ⟨q, hqU⟩).ne'

/-- For a continuous function $g : \mathbb{T}^3 \to \mathbb{R}$, its image is the closed interval
$[\inf g, \sup g]$. -/
theorem range_eq_Icc_of_continuous_torus3 {g : Torus3 → ℝ} (hg : Continuous g) :
    Set.range g = Set.Icc (sInf (Set.range g)) (sSup (Set.range g)) := by
  have hK : IsCompact (Set.range g) := isCompact_range hg
  have hne : (Set.range g).Nonempty := Set.range_nonempty g
  have hconn : IsConnected (Set.range g) := isConnected_range hg
  apply Set.Subset.antisymm
  · rintro _ ⟨q, rfl⟩
    exact ⟨csInf_le hK.bddBelow ⟨q, rfl⟩, le_csSup hK.bddAbove ⟨q, rfl⟩⟩
  · exact hconn.isPreconnected.Icc_subset (hK.sInf_mem hne) (hK.sSup_mem hne)

/-- Essential range characterization for continuous real functions on $\mathbb{T}^3$. -/
theorem essRange_of_continuous_torus3 {g : Torus3 → ℝ} (hg : Continuous g) :
    essRange g (volume : Measure Torus3) = Set.range g ∧
      Set.range g = Set.Icc (sInf (Set.range g)) (sSup (Set.range g)) :=
  ⟨essRange_eq_range_of_continuous_torus3 hg, range_eq_Icc_of_continuous_torus3 hg⟩

/-- The spectrum of the unperturbed operator $H_0(p)$ is $[m(p), M(p)]$. -/
theorem spectrum_freeOperator_eq_Icc {w : Torus3 × Torus3 → ℝ} {p : Torus3}
    (hw : Continuous (dispersionSlice w p)) :
    spectrum ℂ (freeOperator w p) =
      Complex.ofReal '' Set.Icc (spectralMin w p) (spectralMax w p) := by
  rw [freeOperator_def, MeasureTheory.Lp.spectrum_multiplicationOperator,
    essRange_congr_ae (dispersionSymbol_coeFn_of_continuous hw), essRange_complex_ofReal,
    ← dispersionSlice_def, essRange_eq_range_of_continuous_torus3 hw,
    range_eq_Icc_of_continuous_torus3 hw, spectralMin_def, spectralMax_def]

/-- The essential spectrum of the unperturbed operator $H_0(p)$ equals $[m(p), M(p)]$. -/
theorem essentialSpectrum_freeOperator_eq_Icc {w : Torus3 × Torus3 → ℝ} {p : Torus3}
    (hw : Continuous (dispersionSlice w p)) :
    ContinuousLinearMap.essentialSpectrum ℂ (freeOperator w p) =
      Complex.ofReal '' Set.Icc (spectralMin w p) (spectralMax w p) := by
  have hspec := spectrum_freeOperator_eq_Icc hw
  have hsub : ContinuousLinearMap.essentialSpectrum ℂ (freeOperator w p) ⊆
      spectrum ℂ (freeOperator w p) :=
    ContinuousLinearMap.essentialSpectrum_subset_spectrum (freeOperator w p)
  have hmM : spectralMin w p ≤ spectralMax w p := by
    obtain ⟨⟨q0, _⟩, _, hle⟩ := spectralMin_le_and_le_spectralMax_of_continuous hw
    exact (hle q0).1.trans (hle q0).2
  rcases hmM.eq_or_lt with h_eq | h_lt
  · have hne := ContinuousLinearMap.essentialSpectrum_nonempty infiniteDimensional_torusL2
      (freeOperator w p)
    rw [hspec, h_eq, Set.Icc_self, Set.image_singleton] at hsub
    rw [h_eq, Set.Icc_self, Set.image_singleton]
    obtain ⟨z, hz⟩ := hne
    have hzeq : z = (spectralMax w p : ℂ) := by simpa using hsub hz
    ext y
    constructor
    · intro hy
      exact hsub hy
    · intro hy
      rw [Set.mem_singleton_iff] at hy
      rwa [hy, ← hzeq]
  · refine Set.Subset.antisymm (hspec ▸ hsub) ?_
    intro z hz
    by_contra hz_not
    have hdiff : z ∈ spectrum ℂ (freeOperator w p) \
        ContinuousLinearMap.essentialSpectrum ℂ (freeOperator w p) :=
      ⟨hspec ▸ hz, hz_not⟩
    have hnoacc : ¬ AccPt z (𝓟 (spectrum ℂ (freeOperator w p))) :=
      ((ContinuousLinearMap.mem_spectrum_diff_essentialSpectrum_iff_of_isSelfAdjoint
        (freeOperator_isSelfAdjoint hw)).mp hdiff).2.1
    rw [hspec] at hnoacc
    obtain ⟨x, hxIcc, rfl⟩ := hz
    have hacc_real : AccPt x (𝓟 (Set.Icc (spectralMin w p) (spectralMax w p))) := by
      rw [accPt_iff_frequently_nhdsNE, Filter.frequently_iff]
      intro U hU
      rw [mem_nhdsWithin] at hU
      obtain ⟨V, hVo, hxV, hVU⟩ := hU
      obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hVo x hxV
      rcases lt_or_ge x (spectralMax w p) with hxM | hMx
      · let y := min (x + r / 2) (spectralMax w p)
        refine ⟨y, ?_, ?_⟩
        · refine hVU ⟨hrV ?_, ?_⟩
          · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            have : x < y := lt_min (by linarith) hxM
            have : y ≤ x + r / 2 := min_le_left _ _
            constructor <;> linarith
          · exact ne_of_gt (lt_min (by linarith) hxM)
        · refine ⟨?_, min_le_right _ _⟩
          exact le_min (le_trans hxIcc.1 (by linarith)) h_lt.le
      · have hx_eq : x = spectralMax w p := le_antisymm hxIcc.2 hMx
        let y := max (x - r / 2) (spectralMin w p)
        refine ⟨y, ?_, ?_⟩
        · refine hVU ⟨hrV ?_, ?_⟩
          · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            have : y < x := max_lt (by linarith) (hx_eq ▸ h_lt)
            have : x - r / 2 ≤ y := le_max_left _ _
            constructor <;> linarith
          · exact ne_of_lt (max_lt (by linarith) (hx_eq ▸ h_lt))
        · refine ⟨le_max_right _ _, ?_⟩
          exact max_le (le_trans (by linarith) hxIcc.2) h_lt.le
    have hacc_c : AccPt (x : ℂ)
        (𝓟 (Complex.ofReal '' Set.Icc (spectralMin w p) (spectralMax w p))) := by
      simpa [Filter.map_principal] using
        AccPt.map hacc_real Complex.continuous_ofReal.continuousAt Complex.ofReal_injective
    exact hnoacc hacc_c

/-- Weyl's theorem: the essential spectrum of $H_\mu(p)$ equals $[m(p), M(p)]$. -/
theorem essentialSpectrum_friedrichsOperator_eq_Icc {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {μ : ℝ} {p : Torus3} (hw : Continuous (dispersionSlice w p)) :
    ContinuousLinearMap.essentialSpectrum ℂ (friedrichsOperator φ w μ p) =
      Complex.ofReal '' Set.Icc (spectralMin w p) (spectralMax w p) := by
  rw [friedrichsOperator_def,
    ContinuousLinearMap.essentialSpectrum_add_of_isCompactOperator (freeOperator w p)
      ((isCompactOperator_rankOnePerturbation φ).smul (μ : ℂ)),
    essentialSpectrum_freeOperator_eq_Icc hw]

/-! ### Absence of eigenvalues below $m(p)$ and off $\mathbb{R}$ (Remark 1.7) -/

/-- For $\mu \ge 0$ and $x < m(p)$, $(H_\mu(p) - x I) f = 0$ implies $f = 0$. -/
theorem friedrichsOperator_eq_smul_imp_zero_of_lt_spectralMin {φ : Torus3 → ℝ}
    {w : Torus3 × Torus3 → ℝ} {μ : ℝ} {p : Torus3} (hw : Continuous (dispersionSlice w p))
    (hμ : 0 ≤ μ) {x : ℝ} (hx : x < spectralMin w p) (f : TorusL2)
    (hf : friedrichsOperator φ w μ p f = (x : ℂ) • f) : f = 0 := by
  have hinner_lhs : RCLike.re ⟪friedrichsOperator φ w μ p f, f⟫_ℂ = x * ‖f‖ ^ 2 := by
    rw [hf, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f]
    change ((x : ℂ) * (‖f‖ : ℂ) ^ 2).re = x * ‖f‖ ^ 2
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hinner_free : spectralMin w p * ‖f‖ ^ 2 ≤ RCLike.re ⟪freeOperator w p f, f⟫_ℂ := by
    have hfre : ⟪freeOperator w p f, f⟫_ℂ =
        ∫ q : Torus3, ((w (p, q) * ‖f q‖ ^ 2 : ℝ) : ℂ) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [freeOperator_ae_of_continuous hw f] with q hq
      rw [hq]
      simp only [RCLike.inner_apply, starRingEnd_apply, star_mul']
      have hsq : f q * star (f q) = ((‖f q‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Complex.star_def, Complex.conj_ofReal]
      calc
        f q * ((w (p, q) : ℂ) * star (f q)) = (w (p, q) : ℂ) * (f q * star (f q)) := by ring
        _ = (w (p, q) : ℂ) * ((‖f q‖ ^ 2 : ℝ) : ℂ) := by rw [hsq]
        _ = ((w (p, q) * ‖f q‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    have hnorm : ‖f‖ ^ 2 = ∫ q : Torus3, ‖f q‖ ^ 2 := by
      have hff : ⟪f, f⟫_ℂ = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f]
        simp
      have hff2 : ⟪f, f⟫_ℂ = ∫ q : Torus3, ((‖f q‖ ^ 2 : ℝ) : ℂ) := by
        rw [L2.inner_def]
        refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
        simp only [RCLike.inner_apply, starRingEnd_apply]
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hff2, integral_complex_ofReal] at hff
      exact Complex.ofReal_injective hff.symm
    have hint_norm : Integrable (fun q : Torus3 ↦ ‖f q‖ ^ 2) volume :=
      (Lp.memLp f).norm.integrable_sq
    have hint_w : Integrable (fun q : Torus3 ↦ w (p, q) * ‖f q‖ ^ 2) volume := by
      have hw' : Continuous (fun q ↦ w (p, q)) := by simpa [dispersionSlice_def] using hw
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hw'.continuousOn
      exact hint_norm.bdd_mul hw'.aestronglyMeasurable
        (Filter.Eventually.of_forall fun q ↦ hC q (Set.mem_univ q))
    rw [hfre, integral_complex_ofReal]
    change spectralMin w p * ‖f‖ ^ 2 ≤ ((∫ q : Torus3, w (p, q) * ‖f q‖ ^ 2 : ℝ) : ℂ).re
    rw [Complex.ofReal_re, hnorm, ← integral_const_mul]
    refine integral_mono (hint_norm.const_mul _) hint_w fun q ↦ ?_
    have hm : spectralMin w p ≤ w (p, q) :=
      (spectralMin_le_and_le_spectralMax_of_continuous hw).2.2 q |>.1
    exact mul_le_mul_of_nonneg_right hm (sq_nonneg _)
  have hinner_pert : 0 ≤ RCLike.re ⟪(μ : ℂ) • rankOnePerturbation φ f, f⟫_ℂ := by
    rw [inner_smul_left, Complex.conj_ofReal]
    have hre : RCLike.re ((μ : ℂ) * ⟪rankOnePerturbation φ f, f⟫_ℂ) =
        μ * RCLike.re ⟪rankOnePerturbation φ f, f⟫_ℂ := by simp
    rw [hre]
    exact mul_nonneg hμ (rankOnePerturbation_re_inner_nonneg φ f)
  have hsplit : RCLike.re ⟪friedrichsOperator φ w μ p f, f⟫_ℂ =
      RCLike.re ⟪freeOperator w p f, f⟫_ℂ +
        RCLike.re ⟪(μ : ℂ) • rankOnePerturbation φ f, f⟫_ℂ := by
    rw [friedrichsOperator_def, add_apply, smul_apply, inner_add_left, map_add]
  have hle : spectralMin w p * ‖f‖ ^ 2 ≤ x * ‖f‖ ^ 2 := by linarith
  have hsq : ‖f‖ ^ 2 ≤ 0 := by nlinarith
  have hnorm0 : ‖f‖ = 0 := by
    have : ‖f‖ ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
    exact sq_eq_zero_iff.mp this
  exact norm_eq_zero.mp hnorm0

/-- **Remark 1.7** (label: `positivity`): for $\mu \ge 0$, $H_\mu(p)$ has no eigenvalue below
$m(p)$. -/
theorem no_eigenvalue_below_spectralMin {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {μ : ℝ} {p : Torus3} (hw : Continuous (dispersionSlice w p)) (hμ : 0 ≤ μ)
    {x : ℝ} (hx : x < spectralMin w p) :
    ¬ Module.End.HasEigenvalue (friedrichsOperator φ w μ p : Module.End ℂ TorusL2) (x : ℂ) := by
  intro heig
  obtain ⟨f, hf1, hf2⟩ := heig.exists_hasEigenvector
  exact hf2 (friedrichsOperator_eq_smul_imp_zero_of_lt_spectralMin hw hμ hx f
    (Module.End.mem_eigenspace_iff.mp hf1))

/-- Since $H_\mu(p)$ is self-adjoint, any solution of $H_\mu(p) f = z f$ with
$\mathrm{Im}\, z \neq 0$ is trivial. -/
theorem friedrichsOperator_eq_smul_imp_zero_of_im_ne_zero {φ : Torus3 → ℝ}
    {w : Torus3 × Torus3 → ℝ} {μ : ℝ} {p : Torus3} (hw : Continuous (dispersionSlice w p))
    {z : ℂ} (hz : z.im ≠ 0) (f : TorusL2)
    (hf : friedrichsOperator φ w μ p f = z • f) : f = 0 := by
  have hsymm := (friedrichsOperator_isSelfAdjoint (φ := φ) (μ := μ) hw).isSymmetric
  have heq : star z * ⟪f, f⟫_ℂ = z * ⟪f, f⟫_ℂ := by
    calc
      star z * ⟪f, f⟫_ℂ = ⟪z • f, f⟫_ℂ := by rw [inner_smul_left]; rfl
      _ = ⟪friedrichsOperator φ w μ p f, f⟫_ℂ := by rw [hf]
      _ = ⟪f, friedrichsOperator φ w μ p f⟫_ℂ := hsymm f f
      _ = ⟪f, z • f⟫_ℂ := by rw [hf]
      _ = z * ⟪f, f⟫_ℂ := by rw [inner_smul_right]
  have hdiff : (z - star z) * ⟪f, f⟫_ℂ = 0 := by linear_combination -heq
  have hne : z - star z ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, sub_neg_eq_add,
      Complex.zero_im] at him
    exact hz (by linarith)
  exact inner_self_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne)

/-- The self-adjoint operator $H_\mu(p)$ has no non-real eigenvalues. -/
theorem not_hasEigenvalue_friedrichsOperator_of_im_ne_zero {φ : Torus3 → ℝ}
    {w : Torus3 × Torus3 → ℝ} {μ : ℝ} {p : Torus3} (hw : Continuous (dispersionSlice w p))
    {z : ℂ} (hz : z.im ≠ 0) :
    ¬ Module.End.HasEigenvalue (friedrichsOperator φ w μ p : Module.End ℂ TorusL2) z := by
  intro heig
  obtain ⟨f, hf1, hf2⟩ := heig.exists_hasEigenvector
  exact hf2 (friedrichsOperator_eq_smul_imp_zero_of_im_ne_zero hw hz f
    (Module.End.mem_eigenspace_iff.mp hf1))

/-! ### Eigenvalues outside the essential spectrum (Lemma 2.2) -/

/-- A complex number $z$ lies outside $\sigma_{\mathrm{ess}}(H_\mu(p))$ if and only if
$z - w(p, q) \neq 0$ for all $q \in \mathbb{T}^3$. -/
theorem notMem_essentialSpectrum_iff_forall_ne {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {μ : ℝ} {p : Torus3} (hw : Continuous (dispersionSlice w p)) {z : ℂ} :
    z ∉ ContinuousLinearMap.essentialSpectrum ℂ (friedrichsOperator φ w μ p) ↔
      ∀ q : Torus3, z - (w (p, q) : ℂ) ≠ 0 := by
  rw [essentialSpectrum_friedrichsOperator_eq_Icc hw, spectralMin_def, spectralMax_def,
    ← range_eq_Icc_of_continuous_torus3 hw]
  simp only [Set.mem_image, Set.mem_range, dispersionSlice_apply, not_exists, not_and]
  constructor
  · intro h q hsub
    exact h (w (p, q)) ⟨q, rfl⟩ (sub_eq_zero.mp hsub).symm
  · rintro h x ⟨q, hq⟩ hxz
    exact h q (by rw [hq, hxz, sub_self])

/-- Outside the essential spectrum, `eigenfunctionProfile` is continuous on $\mathbb{T}^3$. -/
theorem eigenfunctionProfile_continuous {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {μ : ℝ} {p : Torus3} (hφ : Continuous φ) (hw : Continuous (dispersionSlice w p))
    {z : ℂ} (hz : z ∉ ContinuousLinearMap.essentialSpectrum ℂ (friedrichsOperator φ w μ p))
    (C : ℂ) :
    Continuous (eigenfunctionProfile φ w μ p z C) := by
  have hne := (notMem_essentialSpectrum_iff_forall_ne hw).mp hz
  rw [dispersionSlice_def] at hw
  simp only [eigenfunctionProfile_def]
  exact ((continuous_const.mul (Complex.continuous_ofReal.comp hφ)).div
    (continuous_const.sub (Complex.continuous_ofReal.comp hw)) hne)

/-- Outside the essential spectrum, `eigenfunctionProfile` belongs to $L^2(\mathbb{T}^3)$. -/
theorem eigenfunctionProfile_memLp_two {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {μ : ℝ} {p : Torus3} (hφ : Continuous φ) (hw : Continuous (dispersionSlice w p))
    {z : ℂ} (hz : z ∉ ContinuousLinearMap.essentialSpectrum ℂ (friedrichsOperator φ w μ p))
    (C : ℂ) :
    MemLp (eigenfunctionProfile φ w μ p z C) 2 (volume : Measure Torus3) := by
  have hc := eigenfunctionProfile_continuous hφ hw hz C
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact (memLp_top_of_bound hc.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun q ↦ hB q (Set.mem_univ q))).mono_exponent le_top

/-- For real-analytic $\varphi$ and $w_p$, and $z$ outside $[m(p), M(p)]$,
`eigenfunctionProfile` is real-analytic on $\mathbb{T}^3$. -/
theorem eigenfunctionProfile_contMDiff {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {μ : ℝ} {p : Torus3} (hφ : ContMDiff torusModel 𝓘(ℝ) ω φ)
    (hw : ContMDiff torusModel 𝓘(ℝ) ω (dispersionSlice w p))
    {z : ℂ} (hz : z ∉ Complex.ofReal '' Set.Icc (spectralMin w p) (spectralMax w p))
    (C : ℂ) :
    ContMDiff torusModel 𝓘(ℝ, ℂ) ω (eigenfunctionProfile φ w μ p z C) := by
  have hz' : z ∉ ContinuousLinearMap.essentialSpectrum ℂ (friedrichsOperator φ w μ p) := by
    rwa [essentialSpectrum_friedrichsOperator_eq_Icc hw.continuous]
  have hne := (notMem_essentialSpectrum_iff_forall_ne hw.continuous).mp hz'
  intro q
  have hφC : ContMDiffAt torusModel 𝓘(ℝ, ℂ) ω (fun s ↦ (φ s : ℂ)) q := by
    simpa [Function.comp_def] using
      (Complex.ofRealCLM.contDiff (n := ω)).contMDiff.contMDiffAt.comp q (hφ q)
  have hwC : ContMDiffAt torusModel 𝓘(ℝ, ℂ) ω (fun s ↦ (w (p, s) : ℂ)) q := by
    simpa [Function.comp_def, dispersionSlice_def] using
      (Complex.ofRealCLM.contDiff (n := ω)).contMDiff.contMDiffAt.comp q (hw q)
  have hnum : ContMDiffAt torusModel 𝓘(ℝ, ℂ) ω
      (fun s ↦ C * (μ : ℂ) * (φ s : ℂ)) q := by
    simpa [Function.comp_def] using
      ((ContinuousLinearMap.mul ℝ ℂ (C * (μ : ℂ))).contDiff (n := ω)).contMDiff.contMDiffAt.comp
        q hφC
  have hden : ContMDiffAt torusModel 𝓘(ℝ, ℂ) ω (fun s ↦ z - (w (p, s) : ℂ)) q :=
    contMDiffAt_const.sub hwC
  have hinv : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ω Inv.inv (z - (w (p, q) : ℂ)) :=
    (contDiffAt_inv ℝ (hne q)).contMDiffAt
  have hcomp : ContMDiffAt torusModel 𝓘(ℝ, ℂ) ω
      (fun s ↦ (z - (w (p, s) : ℂ))⁻¹) q := hinv.comp q hden
  have hcmul2 : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ω (fun u : ℂ × ℂ ↦ u.1 * u.2)
      (C * (μ : ℂ) * (φ q : ℂ), (z - (w (p, q) : ℂ))⁻¹) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_fst.mul contDiff_snd).contMDiff.contMDiffAt
  simpa [eigenfunctionProfile_def, div_eq_mul_inv, Function.comp_def] using
    hcmul2.comp (g := fun u : ℂ × ℂ ↦ u.1 * u.2) q (hnum.prodMk hcomp)

/-- Every eigenvector $f \in L^2(\mathbb{T}^3)$ of $H_\mu(p)$ with eigenvalue
$z \notin \sigma_{\mathrm{ess}}(H_\mu(p))$ has $\Phi f \neq 0$ and agrees a.e. with
`eigenfunctionProfile φ w μ p z (rankOneFunctional φ f)`. -/
theorem eigenfunction_ae_eq_eigenfunctionProfile {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {μ : ℝ} {p : Torus3} (hφ : Continuous φ) (hw : Continuous (dispersionSlice w p))
    {z : ℂ} (hz : z ∉ ContinuousLinearMap.essentialSpectrum ℂ (friedrichsOperator φ w μ p))
    {f : TorusL2} (hf0 : f ≠ 0) (hf : friedrichsOperator φ w μ p f = z • f) :
    rankOneFunctional φ f ≠ 0 ∧
      (f : Torus3 → ℂ) =ᵐ[volume] eigenfunctionProfile φ w μ p z (rankOneFunctional φ f) := by
  have hne := (notMem_essentialSpectrum_iff_forall_ne hw).mp hz
  have hae : (f : Torus3 → ℂ) =ᵐ[volume]
      eigenfunctionProfile φ w μ p z (rankOneFunctional φ f) := by
    filter_upwards [friedrichsOperator_ae_of_continuous hφ hw μ f,
      Lp.coeFn_smul z f] with q hH hsmul
    have heq : (w (p, q) : ℂ) * f q +
        (μ : ℂ) * (φ q : ℂ) * ∫ t : Torus3, (φ t : ℂ) * f t = z * f q := by
      have h1 : (friedrichsOperator φ w μ p f : Torus3 → ℂ) q =
          ((z • f : TorusL2) : Torus3 → ℂ) q := by
        rw [hf]
      rw [hH, hsmul, Pi.smul_apply, smul_eq_mul] at h1
      exact h1
    have hmul : (z - (w (p, q) : ℂ)) * f q =
        rankOneFunctional φ f * (μ : ℂ) * (φ q : ℂ) := by
      rw [rankOneFunctional_eq_integral_of_continuous hφ f]
      linear_combination -heq
    rw [eigenfunctionProfile_apply]
    exact eq_div_of_mul_eq (hne q) (by linear_combination hmul)
  refine ⟨?_, hae⟩
  intro hC0
  apply hf0
  apply Lp.ext
  filter_upwards [hae, Lp.coeFn_zero ℂ 2 (volume : Measure Torus3)] with q hq h0
  rw [hq, h0, Pi.zero_apply, eigenfunctionProfile_apply, hC0, zero_mul, zero_mul, zero_div]

/-- When $\Delta(\mu, p; z) = 0$ for $z \notin \sigma_{\mathrm{ess}}(H_\mu(p))$, the explicit
profile `eigenfunctionProfile φ w μ p z C` solves $H_\mu(p) f = z f$ (and is nonzero for
$C \neq 0$). -/
theorem eigenfunctionProfile_is_eigenfunction {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {μ : ℝ} {p : Torus3} (hφ : Continuous φ) (hw : Continuous (dispersionSlice w p))
    {z : ℂ} (hz : z ∉ ContinuousLinearMap.essentialSpectrum ℂ (friedrichsOperator φ w μ p))
    (hdet : fredholmDet φ w μ p z = 0) (C : ℂ) :
    friedrichsOperator φ w μ p
      ((eigenfunctionProfile_memLp_two hφ hw hz C).toLp (eigenfunctionProfile φ w μ p z C)) =
      z • ((eigenfunctionProfile_memLp_two hφ hw hz C).toLp
        (eigenfunctionProfile φ w μ p z C)) ∧
      (C ≠ 0 → (eigenfunctionProfile_memLp_two hφ hw hz C).toLp
        (eigenfunctionProfile φ w μ p z C) ≠ 0) := by
  have hne := (notMem_essentialSpectrum_iff_forall_ne hw).mp hz
  set f : TorusL2 := (eigenfunctionProfile_memLp_two hφ hw hz C).toLp
    (eigenfunctionProfile φ w μ p z C)
  have hf_ae : (f : Torus3 → ℂ) =ᵐ[volume] eigenfunctionProfile φ w μ p z C :=
    (eigenfunctionProfile_memLp_two hφ hw hz C).coeFn_toLp
  have hmuOmega : (μ : ℂ) * omegaComplex φ w p z = 1 := by
    rw [fredholmDet_def, sub_eq_zero] at hdet
    exact hdet.symm
  have hPhi : ∫ t : Torus3, (φ t : ℂ) * f t = C := by
    have hcongr : (∫ t : Torus3, (φ t : ℂ) * f t) =
        ∫ t : Torus3, (C * (μ : ℂ)) * (((φ t : ℂ) ^ 2) / (z - (w (p, t) : ℂ))) := by
      refine integral_congr_ae ?_
      filter_upwards [hf_ae] with t ht
      rw [ht, eigenfunctionProfile_apply]
      ring
    rw [hcongr, integral_const_mul, ← omegaComplex_def, mul_assoc, hmuOmega, mul_one]
  refine ⟨Lp.ext ?_, fun hC0 hf0 ↦ hC0 ?_⟩
  · filter_upwards [friedrichsOperator_ae_of_continuous hφ hw μ f,
      Lp.coeFn_smul z f, hf_ae] with q hH hsmul hfq
    rw [hH, hPhi, hsmul, Pi.smul_apply, smul_eq_mul, hfq, eigenfunctionProfile_apply]
    field_simp [hne q]
    ring
  · have hzero : (∫ t : Torus3, (φ t : ℂ) * f t) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hf_ae, show (f : Torus3 → ℂ) =ᵐ[volume] 0 by
        rw [hf0]; exact Lp.coeFn_zero ℂ 2 (volume : Measure Torus3)] with t _ ht0
      simp [ht0]
    exact hPhi.symm.trans hzero

/-- **Lemma 2.2** (label: `eigenvalue`): a number $z \notin \sigma_{\mathrm{ess}}(H_\mu(p))$ is
an eigenvalue of $H_\mu(p)$ if and only if $\Delta(\mu, p; z) = 0$. -/
theorem hasEigenvalue_iff_fredholmDet_eq_zero {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {μ : ℝ} {p : Torus3} (hφ : Continuous φ) (hw : Continuous (dispersionSlice w p))
    {z : ℂ} (hz : z ∉ ContinuousLinearMap.essentialSpectrum ℂ (friedrichsOperator φ w μ p)) :
    Module.End.HasEigenvalue (friedrichsOperator φ w μ p : Module.End ℂ TorusL2) z ↔
      fredholmDet φ w μ p z = 0 := by
  constructor
  · intro heig
    obtain ⟨f, hf1, hf2⟩ := heig.exists_hasEigenvector
    obtain ⟨hPhi_ne, hae⟩ := eigenfunction_ae_eq_eigenfunctionProfile hφ hw hz hf2
      (Module.End.mem_eigenspace_iff.mp hf1)
    set C := rankOneFunctional φ f
    have hPhi_eq : C = ∫ t : Torus3, (φ t : ℂ) * f t :=
      rankOneFunctional_eq_integral_of_continuous hφ f
    have hcalc : C = C * ((μ : ℂ) * omegaComplex φ w p z) := by
      calc
        C = ∫ t : Torus3, (φ t : ℂ) * f t := hPhi_eq
        _ = ∫ t : Torus3, (C * (μ : ℂ)) * (((φ t : ℂ) ^ 2) / (z - (w (p, t) : ℂ))) := by
          refine integral_congr_ae ?_
          filter_upwards [hae] with t ht
          rw [ht, eigenfunctionProfile_apply]
          ring
        _ = C * ((μ : ℂ) * omegaComplex φ w p z) := by
          rw [integral_const_mul, ← omegaComplex_def, mul_assoc]
    have hmul0 : C * fredholmDet φ w μ p z = 0 := by
      rw [fredholmDet_def, mul_sub, mul_one, sub_eq_zero]
      exact hcalc
    exact (mul_eq_zero.mp hmul0).resolve_left hPhi_ne
  · intro hdet
    obtain ⟨heq, hne⟩ := eigenfunctionProfile_is_eigenfunction hφ hw hz hdet (1 : ℂ)
    rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
    exact ⟨_, Module.End.mem_eigenspace_iff.mpr heq, hne one_ne_zero⟩

/-! ### Properties and joint analyticity of $\Omega$ and $\Delta$ above $M(p)$ -/

/-- The upper spectral edge $M(p)$ varies continuously with $p$ when $w$ is continuous. -/
theorem continuous_spectralMax {w : Torus3 × Torus3 → ℝ} (hw : Continuous w) :
    Continuous (spectralMax w) := by
  have heq : spectralMax w = fun p ↦ sSup ((fun p q ↦ w (p, q)) p '' Set.univ) :=
    funext fun p ↦ by rw [spectralMax_def, dispersionSlice_def, Set.image_univ]
  rw [heq]
  exact isCompact_univ.continuous_sSup hw

/-- The lower spectral edge $m(p)$ varies continuously with $p$ when $w$ is continuous. -/
theorem continuous_spectralMin {w : Torus3 × Torus3 → ℝ} (hw : Continuous w) :
    Continuous (spectralMin w) := by
  have heq : spectralMin w = fun p ↦ sInf ((fun p q ↦ w (p, q)) p '' Set.univ) :=
    funext fun p ↦ by rw [spectralMin_def, dispersionSlice_def, Set.image_univ]
  rw [heq]
  exact isCompact_univ.continuous_sInf hw

/-- For $x \notin [m(p), M(p)]$, the integrand of $\Omega(p; x)$ is integrable on $\mathbb{T}^3$. -/
theorem integrable_omegaReal_of_notMem_Icc {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p : Torus3} (hφ : Continuous φ) (hw : Continuous (dispersionSlice w p))
    {x : ℝ} (hx : x ∉ Set.Icc (spectralMin w p) (spectralMax w p)) :
    Integrable (fun s : Torus3 ↦ (φ s) ^ 2 / (x - w (p, s))) (volume : Measure Torus3) := by
  have hx_range : x ∉ Set.range (dispersionSlice w p) := by
    rwa [range_eq_Icc_of_continuous_torus3 hw, ← spectralMin_def, ← spectralMax_def]
  have hne : ∀ s : Torus3, x - w (p, s) ≠ 0 := fun s hs ↦
    hx_range ⟨s, by rw [dispersionSlice_apply]; linarith⟩
  rw [dispersionSlice_def] at hw
  exact (((hφ.pow 2).div (continuous_const.sub hw) hne)).integrable_of_compactSpace

/-- For nontrivial continuous $\varphi$ and $x > M(p)$, $\Omega(p; x) > 0$. -/
theorem omegaReal_pos_of_gt_spectralMax {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p : Torus3} (hφ : Continuous φ) (hw : Continuous (dispersionSlice w p))
    (hφ_ne : ∃ q : Torus3, φ q ≠ 0) {x : ℝ} (hx : spectralMax w p < x) :
    0 < omegaReal φ w p x := by
  obtain ⟨q, hq⟩ := hφ_ne
  have hle : ∀ s : Torus3, w (p, s) ≤ spectralMax w p :=
    fun s ↦ (spectralMin_le_and_le_spectralMax_of_continuous hw).2.2 s |>.2
  have hpos_den : ∀ s : Torus3, 0 < x - w (p, s) := fun s ↦ sub_pos.mpr ((hle s).trans_lt hx)
  rw [dispersionSlice_def] at hw
  rw [omegaReal_def]
  refine integral_pos_of_continuous_nonneg
    ((hφ.pow 2).div (continuous_const.sub hw) fun s ↦ (hpos_den s).ne')
    (fun s ↦ div_nonneg (sq_nonneg _) (hpos_den s).le)
    (div_pos (sq_pos_of_ne_zero hq) (hpos_den q))

/-- On $(M(p), +\infty)$, $x \mapsto \Omega(p; x)$ is strictly decreasing. -/
theorem omegaReal_strictAntiOn_Ioi {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p : Torus3} (hφ : Continuous φ) (hw : Continuous (dispersionSlice w p))
    (hφ_ne : ∃ q : Torus3, φ q ≠ 0) :
    StrictAntiOn (omegaReal φ w p) (Set.Ioi (spectralMax w p)) := by
  intro x hx y hy hxy
  obtain ⟨q, hq⟩ := hφ_ne
  have hle : ∀ s : Torus3, w (p, s) ≤ spectralMax w p :=
    fun s ↦ (spectralMin_le_and_le_spectralMax_of_continuous hw).2.2 s |>.2
  have hx_not : x ∉ Set.Icc (spectralMin w p) (spectralMax w p) := fun h ↦ not_lt_of_ge h.2 hx
  have hy_not : y ∉ Set.Icc (spectralMin w p) (spectralMax w p) := fun h ↦ not_lt_of_ge h.2 hy
  have hint_x := integrable_omegaReal_of_notMem_Icc hφ hw hx_not
  have hint_y := integrable_omegaReal_of_notMem_Icc hφ hw hy_not
  have hpx : ∀ s : Torus3, 0 < x - w (p, s) := fun s ↦ sub_pos.mpr ((hle s).trans_lt hx)
  have hpy : ∀ s : Torus3, 0 < y - w (p, s) := fun s ↦ sub_pos.mpr ((hle s).trans_lt hy)
  have hdiff : 0 < omegaReal φ w p x - omegaReal φ w p y := by
    rw [omegaReal_def, omegaReal_def, ← integral_sub hint_x hint_y]
    have heq : (fun s : Torus3 ↦ (φ s) ^ 2 / (x - w (p, s)) - (φ s) ^ 2 / (y - w (p, s))) =
        fun s : Torus3 ↦ (φ s) ^ 2 * (y - x) / ((x - w (p, s)) * (y - w (p, s))) := by
      ext s
      field_simp [(hpx s).ne', (hpy s).ne']
      ring
    rw [heq]
    rw [dispersionSlice_def] at hw
    refine integral_pos_of_continuous_nonneg
      (((hφ.pow 2).mul continuous_const).div ((continuous_const.sub hw).mul
        (continuous_const.sub hw)) fun s ↦ mul_ne_zero (hpx s).ne' (hpy s).ne')
      (fun s ↦ div_nonneg (mul_nonneg (sq_nonneg _) (sub_pos.mpr hxy).le)
        (mul_nonneg (hpx s).le (hpy s).le))
      (div_pos (mul_pos (sq_pos_of_ne_zero hq) (sub_pos.mpr hxy)) (mul_pos (hpx q) (hpy q)))
  linarith

/-- As $x \to +\infty$, $\Omega(p; x) \to 0$. -/
theorem tendsto_omegaReal_atTop {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ} {p : Torus3}
    (hφ : Continuous φ) (hw : Continuous (dispersionSlice w p)) :
    Tendsto (omegaReal φ w p) atTop (𝓝 0) := by
  let C : ℝ := ∫ s : Torus3, (φ s) ^ 2
  have hint_sq : Integrable (fun s : Torus3 ↦ (φ s) ^ 2) volume :=
    (hφ.pow 2).integrable_of_compactSpace
  have hbound : ∀ᶠ x in atTop, 0 ≤ omegaReal φ w p x ∧
      omegaReal φ w p x ≤ C / (x - spectralMax w p) := by
    filter_upwards [eventually_gt_atTop (spectralMax w p)] with x hx
    have hle : ∀ s : Torus3, w (p, s) ≤ spectralMax w p :=
      fun s ↦ (spectralMin_le_and_le_spectralMax_of_continuous hw).2.2 s |>.2
    have hx_not : x ∉ Set.Icc (spectralMin w p) (spectralMax w p) := fun h ↦ not_lt_of_ge h.2 hx
    have hint_x := integrable_omegaReal_of_notMem_Icc hφ hw hx_not
    have hpx : ∀ s : Torus3, 0 < x - w (p, s) := fun s ↦ sub_pos.mpr ((hle s).trans_lt hx)
    have hMpos : 0 < x - spectralMax w p := sub_pos.mpr hx
    refine ⟨?_, ?_⟩
    · rw [omegaReal_def]
      exact integral_nonneg fun s ↦ div_nonneg (sq_nonneg _) (hpx s).le
    · rw [omegaReal_def]
      have hdiv : C / (x - spectralMax w p) =
          ∫ s : Torus3, (x - spectralMax w p)⁻¹ * (φ s) ^ 2 := by
        rw [integral_const_mul, div_eq_inv_mul]
      rw [hdiv]
      refine integral_mono hint_x (hint_sq.const_mul _) fun s ↦ ?_
      rw [inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hMpos (sub_le_sub_left (hle s) x)
  have hsub_atTop : Tendsto (fun x : ℝ ↦ x - spectralMax w p) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop (b + spectralMax w p)] with x hx
    linarith
  have hlim : Tendsto (fun x : ℝ ↦ C / (x - spectralMax w p)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsub_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- For $\mu > 0$ and nontrivial continuous $\varphi$, $x \mapsto \Delta(\mu, p; x)$ is strictly
increasing on $(M(p), +\infty)$. -/
theorem fredholmDetReal_strictMonoOn_Ioi {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {μ : ℝ} {p : Torus3} (hφ : Continuous φ) (hw : Continuous (dispersionSlice w p))
    (hφ_ne : ∃ q : Torus3, φ q ≠ 0) (hμ : 0 < μ) :
    StrictMonoOn (fredholmDetReal φ w μ p) (Set.Ioi (spectralMax w p)) := by
  intro x hx y hy hxy
  simp only [fredholmDetReal_def]
  have hanti := omegaReal_strictAntiOn_Ioi hφ hw hφ_ne hx hy hxy
  nlinarith

/-- As $x \to +\infty$, $\Delta(\mu, p; x) \to 1$ (Eq. (2.21), label: `lim`). -/
theorem tendsto_fredholmDetReal_atTop {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    (μ : ℝ) {p : Torus3} (hφ : Continuous φ) (hw : Continuous (dispersionSlice w p)) :
    Tendsto (fredholmDetReal φ w μ p) atTop (𝓝 1) := by
  have hfun : fredholmDetReal φ w μ p = fun x ↦ 1 - μ * omegaReal φ w p x :=
    funext (fredholmDetReal_def φ w μ p)
  rw [hfun]
  simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_omegaReal_atTop hφ hw))

/-- For continuous $\varphi$ and $w_p$, and real $\mu$, $\Delta(\mu, p; z) \neq 0$ whenever
$\mathrm{Im}\, z \neq 0$. -/
theorem fredholmDet_ne_zero_of_im_ne_zero {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {μ : ℝ} {p : Torus3} (hφ : Continuous φ) (hw : Continuous (dispersionSlice w p))
    {z : ℂ} (hz : z.im ≠ 0) :
    fredholmDet φ w μ p z ≠ 0 := by
  intro hdet
  have hz_ess : z ∉ ContinuousLinearMap.essentialSpectrum ℂ (friedrichsOperator φ w μ p) := by
    rw [essentialSpectrum_friedrichsOperator_eq_Icc hw]
    rintro ⟨x, _, rfl⟩
    exact hz (Complex.ofReal_im x)
  obtain ⟨f, hf1, hf2⟩ :=
    ((hasEigenvalue_iff_fredholmDet_eq_zero hφ hw hz_ess).mpr hdet).exists_hasEigenvector
  exact hf2 (friedrichsOperator_eq_smul_imp_zero_of_im_ne_zero hw hz f
    (Module.End.mem_eigenspace_iff.mp hf1))

/-- Derivative of $x \mapsto \Omega(p; x)$ for $x > M(p)$. -/
theorem hasDerivAt_omegaReal_of_gt_spectralMax {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p : Torus3} (hφ : Continuous φ) (hw : Continuous (dispersionSlice w p))
    {x₀ : ℝ} (hx₀ : spectralMax w p < x₀) :
    HasDerivAt (omegaReal φ w p)
      (- ∫ s : Torus3, (φ s) ^ 2 / (x₀ - w (p, s)) ^ 2) x₀ := by
  let ε : ℝ := (x₀ - spectralMax w p) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hx₀)
  have hε_def : 2 * ε = x₀ - spectralMax w p := by dsimp [ε]; ring
  have hle : ∀ s : Torus3, w (p, s) ≤ spectralMax w p :=
    fun s ↦ (spectralMin_le_and_le_spectralMax_of_continuous hw).2.2 s |>.2
  rw [dispersionSlice_def] at hw
  let F : ℝ → Torus3 → ℝ := fun x s ↦ (φ s) ^ 2 / (x - w (p, s))
  let F' : ℝ → Torus3 → ℝ := fun x s ↦ -((φ s) ^ 2 / (x - w (p, s)) ^ 2)
  let bound : Torus3 → ℝ := fun s ↦ (φ s) ^ 2 / ε ^ 2
  have hpos_ball : ∀ s : Torus3, ∀ x ∈ Metric.ball x₀ ε, ε < x - w (p, s) := by
    intro s x hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    linarith [hle s, hε_def]
  have hx₀_not : x₀ ∉ Set.Icc (spectralMin w p) (spectralMax w p) :=
    fun h ↦ not_lt_of_ge h.2 hx₀
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) volume := by
    filter_upwards [Metric.ball_mem_nhds x₀ hε] with x hx
    exact ((hφ.pow 2).div (continuous_const.sub hw)
      fun s ↦ (hε.trans (hpos_ball s x hx)).ne').aestronglyMeasurable
  have hF_int : Integrable (F x₀) volume :=
    integrable_omegaReal_of_notMem_Icc hφ (by rwa [dispersionSlice_def]) hx₀_not
  have hF'_meas : AEStronglyMeasurable (F' x₀) volume :=
    (((hφ.pow 2).div ((continuous_const.sub hw).pow 2)
      fun s ↦ pow_ne_zero 2 (sub_pos.mpr ((hle s).trans_lt hx₀)).ne').neg).aestronglyMeasurable
  have h_bound : ∀ᵐ s ∂(volume : Measure Torus3),
      ∀ x ∈ Metric.ball x₀ ε, ‖F' x s‖ ≤ bound s := by
    refine Filter.Eventually.of_forall fun s x hx ↦ ?_
    have hgt := hpos_ball s x hx
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hε)
      (pow_le_pow_left₀ hε.le hgt.le 2)
  have h_bound_int : Integrable bound volume :=
    ((hφ.pow 2).div_const (ε ^ 2)).integrable_of_compactSpace
  have h_diff : ∀ᵐ s ∂(volume : Measure Torus3),
      ∀ x ∈ Metric.ball x₀ ε, HasDerivAt (F · s) (F' x s) x := by
    refine Filter.Eventually.of_forall fun s x hx ↦ ?_
    have hne : x - w (p, s) ≠ 0 := (hε.trans (hpos_ball s x hx)).ne'
    have hd : HasDerivAt (fun y ↦ y - w (p, s)) 1 x := (hasDerivAt_id x).sub_const _
    simpa [F, F', div_eq_mul_inv, neg_div] using (hd.inv hne).const_mul ((φ s) ^ 2)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds x₀ hε) hF_meas hF_int hF'_meas h_bound h_bound_int h_diff).2
  have hfun : omegaReal φ w p = fun x ↦ ∫ s : Torus3, (φ s) ^ 2 / (x - w (p, s)) :=
    funext (omegaReal_def φ w p)
  rw [hfun]
  simpa [F, F', integral_neg] using hres

/-- For nontrivial continuous $\varphi$ and $x > M(p)$, $\partial_x \Omega(p; x) < 0$. -/
theorem deriv_omegaReal_neg_of_gt_spectralMax {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p : Torus3} (hφ : Continuous φ) (hw : Continuous (dispersionSlice w p))
    (hφ_ne : ∃ q : Torus3, φ q ≠ 0) {x : ℝ} (hx : spectralMax w p < x) :
    deriv (omegaReal φ w p) x < 0 := by
  rw [(hasDerivAt_omegaReal_of_gt_spectralMax hφ hw hx).deriv, neg_lt_zero]
  obtain ⟨q, hq⟩ := hφ_ne
  have hle : ∀ s : Torus3, w (p, s) ≤ spectralMax w p :=
    fun s ↦ (spectralMin_le_and_le_spectralMax_of_continuous hw).2.2 s |>.2
  have hpos : ∀ s : Torus3, 0 < x - w (p, s) := fun s ↦ sub_pos.mpr ((hle s).trans_lt hx)
  rw [dispersionSlice_def] at hw
  exact integral_pos_of_continuous_nonneg
    ((hφ.pow 2).div ((continuous_const.sub hw).pow 2) fun s ↦ pow_ne_zero 2 (hpos s).ne')
    (fun s ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
    (div_pos (sq_pos_of_ne_zero hq) (pow_pos (hpos q) 2))

/-- For $\mu > 0$, nontrivial continuous $\varphi$, and $x > M(p)$,
$\partial_x \Delta(\mu, p; x) > 0$. -/
theorem deriv_fredholmDetReal_pos_of_gt_spectralMax {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {μ : ℝ} {p : Torus3} (hφ : Continuous φ) (hw : Continuous (dispersionSlice w p))
    (hφ_ne : ∃ q : Torus3, φ q ≠ 0) (hμ : 0 < μ) {x : ℝ} (hx : spectralMax w p < x) :
    0 < deriv (fredholmDetReal φ w μ p) x := by
  have hd := hasDerivAt_omegaReal_of_gt_spectralMax hφ hw hx
  have hfun : fredholmDetReal φ w μ p = fun y ↦ 1 - μ * omegaReal φ w p y :=
    funext (fredholmDetReal_def φ w μ p)
  have hdet : HasDerivAt (fredholmDetReal φ w μ p)
      (- (μ * (- ∫ s : Torus3, (φ s) ^ 2 / (x - w (p, s)) ^ 2))) x := by
    rw [hfun]
    simpa using (hd.const_mul μ).const_sub 1
  rw [hdet.deriv]
  have hneg := deriv_omegaReal_neg_of_gt_spectralMax hφ hw hφ_ne hx
  rw [hd.deriv] at hneg
  nlinarith

/-- The torus covering map `torusCover` is measure-preserving from the fundamental cube
$[-\pi, \pi]^3 \subset \mathbb{R}^3$ to $\mathbb{T}^3$. -/
theorem measurePreserving_torusCover_Icc :
    MeasurePreserving torusCover
      ((volume : Measure (Fin 3 → ℝ)).restrict
        (Set.Icc (fun _ : Fin 3 ↦ -Real.pi) (fun _ : Fin 3 ↦ Real.pi)))
      (volume : Measure Torus3) := by
  have hIoc : Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) = Set.Ioc (-Real.pi) Real.pi := by
    congr 1
    ring
  have hmp_coord : MeasurePreserving ((↑) : ℝ → AddCircle (2 * Real.pi))
      ((volume : Measure ℝ).restrict (Set.Icc (-Real.pi) Real.pi))
      (volume : Measure (AddCircle (2 * Real.pi))) := by
    have hmp := AddCircle.measurePreserving_mk (2 * Real.pi) (-Real.pi)
    rw [hIoc, Measure.restrict_congr_set Ioc_ae_eq_Icc] at hmp
    exact hmp
  have hmp_pi : MeasurePreserving (fun (a : Fin 3 → ℝ) i ↦ (a i : AddCircle (2 * Real.pi)))
      (Measure.pi fun _ : Fin 3 ↦ (volume : Measure ℝ).restrict (Set.Icc (-Real.pi) Real.pi))
      (Measure.pi fun _ : Fin 3 ↦ (volume : Measure (AddCircle (2 * Real.pi)))) :=
    MeasureTheory.measurePreserving_pi
      (fun _ : Fin 3 ↦ (volume : Measure ℝ).restrict (Set.Icc (-Real.pi) Real.pi))
      (fun _ : Fin 3 ↦ (volume : Measure (AddCircle (2 * Real.pi))))
      fun _ ↦ hmp_coord
  rw [← Set.pi_univ_Icc,
    (MeasureTheory.volume_pi : (volume : Measure (Fin 3 → ℝ)) = Measure.pi fun _ ↦ volume),
    Measure.restrict_pi_pi,
    (MeasureTheory.volume_pi : (volume : Measure Torus3) = Measure.pi fun _ ↦ volume)]
  simpa [torusCover_def] using hmp_pi

/-- Integration over $\mathbb{T}^3$ of a continuous function equals the integral of its periodic
pullback over $[-\pi, \pi]^3$. -/
theorem integral_torus3_eq_setIntegral_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Torus3 → E} (hg : Continuous g) :
    ∫ s : Torus3, g s =
      ∫ t in Set.Icc (fun _ : Fin 3 ↦ -Real.pi) (fun _ : Fin 3 ↦ Real.pi),
        g (torusCover t) := by
  have hmap := measurePreserving_torusCover_Icc.map_eq
  calc
    ∫ s : Torus3, g s =
        ∫ s : Torus3, g s ∂(Measure.map torusCover ((volume : Measure (Fin 3 → ℝ)).restrict
          (Set.Icc (fun _ : Fin 3 ↦ -Real.pi) (fun _ : Fin 3 ↦ Real.pi)))) := by
      rw [hmap]
    _ = ∫ t in Set.Icc (fun _ : Fin 3 ↦ -Real.pi) (fun _ : Fin 3 ↦ Real.pi),
          g (torusCover t) :=
      integral_map measurePreserving_torusCover_Icc.measurable.aemeasurable hg.aestronglyMeasurable

private abbrev TorusBox : Type :=
  ↥(Set.Icc (fun _ : Fin 3 ↦ -Real.pi) (fun _ : Fin 3 ↦ Real.pi))

private local instance instCompactSpaceTorusBox : CompactSpace TorusBox :=
  isCompact_iff_compactSpace.mp isCompact_Icc

private def torusBoxMeasure : Measure TorusBox :=
  (volume : Measure (Fin 3 → ℝ)).comap Subtype.val

private local instance instIsFiniteMeasureTorusBoxMeasure :
    IsFiniteMeasure torusBoxMeasure := by
  refine ⟨?_⟩
  rw [torusBoxMeasure,
    MeasurableEmbedding.comap_apply (MeasurableEmbedding.subtype_coe measurableSet_Icc),
    Set.image_univ, Subtype.range_coe_subtype]
  exact isCompact_Icc.measure_lt_top

private def boxIntegralCLM : C(TorusBox, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ x : TorusBox, f x ∂torusBoxMeasure
      map_add' := fun f g ↦ integral_add (f.integrable torusBoxMeasure)
        (g.integrable torusBoxMeasure)
      map_smul' := fun c f ↦ integral_smul c f }
    (torusBoxMeasure.real Set.univ) fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      simpa only [mul_comm (torusBoxMeasure.real Set.univ) ‖f‖] using
        norm_integral_le_of_norm_le_const
          (ae_of_all torusBoxMeasure fun x ↦ f.norm_coe_le_norm x)

private lemma boxIntegralCLM_apply (f : C(TorusBox, ℂ)) :
    boxIntegralCLM f = ∫ x : TorusBox, f x ∂torusBoxMeasure :=
  rfl

private lemma boxIntegralCLM_eq_setIntegral (f : C(TorusBox, ℂ)) (g : (Fin 3 → ℝ) → ℂ)
    (hg : ∀ x : TorusBox, f x = g x.1) :
    boxIntegralCLM f =
      ∫ t in Set.Icc (fun _ : Fin 3 ↦ -Real.pi) (fun _ : Fin 3 ↦ Real.pi), g t := by
  rw [boxIntegralCLM_apply]
  have h1 : (∫ x : TorusBox, f x ∂torusBoxMeasure) =
      ∫ x : TorusBox, g x.1 ∂torusBoxMeasure :=
    integral_congr_ae (Filter.Eventually.of_forall hg)
  rw [h1, torusBoxMeasure, integral_subtype_comap measurableSet_Icc]

private def sumElimCLM : (Fin 3 → ℂ) × (Fin 3 → ℂ) →L[ℂ] (Fin 3 ⊕ Fin 3 → ℂ) where
  toFun p := Sum.elim p.1 p.2
  map_add' p q := by ext k; cases k <;> rfl
  map_smul' c p := by ext k; cases k <;> rfl
  cont := continuous_pi fun k ↦ by
    cases k with
    | inl i => exact (continuous_apply i).comp continuous_fst
    | inr i => exact (continuous_apply i).comp continuous_snd

/-- Joint real-analyticity of $(p, x) \mapsto \Omega(p; x)$ on $\{x > M(p)\}$ when $\varphi$ and
$w$ are real-analytic. -/
theorem contMDiffAt_omegaReal_of_gt_spectralMax {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    (hφ : ContMDiff torusModel 𝓘(ℝ) ω φ)
    (hw : ContMDiff (torusModel.prod torusModel) 𝓘(ℝ) ω w)
    {p : Torus3} {x : ℝ} (hx : spectralMax w p < x) :
    ContMDiffAt (torusModel.prod 𝓘(ℝ)) 𝓘(ℝ) ω
      (fun px : Torus3 × ℝ ↦ omegaReal φ w px.1 px.2) (p, x) := by
  let φL : (Fin 3 → ℝ) → ℝ := φ ∘ torusCover
  let wL : (Fin 3 ⊕ Fin 3 → ℝ) → ℝ :=
    fun q ↦ w (torusCover (q ∘ Sum.inl), torusCover (q ∘ Sum.inr))
  have hφL_an : AnalyticOnNhd ℝ φL Set.univ := by
    have hcm : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ) ω φL := hφ.comp (contMDiff_torusCover ω)
    exact contDiff_omega_iff_analyticOnNhd.mp (contMDiff_iff_contDiff.mp hcm)
  have hwL_an : AnalyticOnNhd ℝ wL Set.univ := by
    let leftCLM : (Fin 3 ⊕ Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
      { toFun := fun q i ↦ q (Sum.inl i)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := continuous_pi fun i ↦ continuous_apply (Sum.inl i) }
    let rightCLM : (Fin 3 ⊕ Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
      { toFun := fun q i ↦ q (Sum.inr i)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := continuous_pi fun i ↦ continuous_apply (Sum.inr i) }
    have hleft : ContMDiff 𝓘(ℝ, Fin 3 ⊕ Fin 3 → ℝ) torusModel ω (torusCover ∘ leftCLM) :=
      (contMDiff_torusCover ω).comp (leftCLM.contDiff (n := ω)).contMDiff
    have hright : ContMDiff 𝓘(ℝ, Fin 3 ⊕ Fin 3 → ℝ) torusModel ω (torusCover ∘ rightCLM) :=
      (contMDiff_torusCover ω).comp (rightCLM.contDiff (n := ω)).contMDiff
    have hcm : ContMDiff 𝓘(ℝ, Fin 3 ⊕ Fin 3 → ℝ) 𝓘(ℝ) ω
        (fun q ↦ w (torusCover (leftCLM q), torusCover (rightCLM q))) :=
      hw.comp (hleft.prodMk hright)
    exact contDiff_omega_iff_analyticOnNhd.mp (contMDiff_iff_contDiff.mp hcm)
  obtain ⟨Wφ, _, hWφ_real, _, ΦC, hΦC, hΦC_real, _⟩ :=
    hφL_an.exists_complexification isOpen_univ
  obtain ⟨Ww, _, hWw_real, _, WC, hWC, hWC_real, _⟩ :=
    hwL_an.exists_complexification isOpen_univ
  let u₀ : Fin 3 → ℝ := extChartAt torusModel p p
  have hu₀_cov : torusCover u₀ = p := by
    ext i
    rw [torusCover_apply]
    change ((extChartAt torusModel p p i : ℝ) : AddCircle (2 * Real.pi)) = p i
    rw [TauCeti.extChartAt_pi_apply]
    exact AddCircle.coe_extChartAt_self (p i)
  let G : ((Fin 3 → ℂ) × ℂ) × (Fin 3 → ℂ) → ℂ :=
    fun arg ↦ (ΦC arg.2) ^ 2 / (arg.1.2 - WC (sumElimCLM (arg.1.1, arg.2)))
  let inc : TorusBox → Fin 3 → ℂ := fun v i ↦ (v.1 i : ℂ)
  have hinc_cont : Continuous inc :=
    continuous_pi fun i ↦
      Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_subtype_val)
  let a : (Fin 3 → ℂ) × ℂ := (fun i ↦ (u₀ i : ℂ), (x : ℂ))
  have hG_an : ∀ v : TorusBox, AnalyticAt ℂ G (a, inc v) := by
    intro v
    have hΦ_at : AnalyticAt ℂ (fun arg : ((Fin 3 → ℂ) × ℂ) × (Fin 3 → ℂ) ↦ ΦC arg.2)
        (a, inc v) := by
      have hv_mem : inc v ∈ Wφ := (hWφ_real v.1).mpr (Set.mem_univ _)
      exact (hΦC (inc v) hv_mem).comp (x := (a, inc v)) analyticAt_snd
    have h_arg11 : AnalyticAt ℂ
        (fun arg : ((Fin 3 → ℂ) × ℂ) × (Fin 3 → ℂ) ↦ arg.1.1) (a, inc v) :=
      AnalyticAt.comp (f := Prod.fst) (x := (a, inc v)) analyticAt_fst analyticAt_fst
    have h_arg12 : AnalyticAt ℂ
        (fun arg : ((Fin 3 → ℂ) × ℂ) × (Fin 3 → ℂ) ↦ arg.1.2) (a, inc v) :=
      AnalyticAt.comp (f := Prod.fst) (x := (a, inc v)) analyticAt_snd analyticAt_fst
    have hW_at : AnalyticAt ℂ
        (fun arg : ((Fin 3 → ℂ) × ℂ) × (Fin 3 → ℂ) ↦ WC (sumElimCLM (arg.1.1, arg.2)))
        (a, inc v) := by
      have hv_mem : sumElimCLM (a.1, inc v) ∈ Ww := by
        have hsum : sumElimCLM (a.1, inc v) = fun k ↦ ((Sum.elim u₀ v.1 k : ℝ) : ℂ) := by
          ext k
          cases k <;> rfl
        rw [hsum]
        exact (hWw_real _).mpr (Set.mem_univ _)
      have harg_an : AnalyticAt ℂ
          (fun arg : ((Fin 3 → ℂ) × ℂ) × (Fin 3 → ℂ) ↦ sumElimCLM (arg.1.1, arg.2))
          (a, inc v) :=
        (sumElimCLM.analyticAt (a.1, inc v)).comp (x := (a, inc v))
          (h_arg11.prod analyticAt_snd)
      exact (hWC _ hv_mem).comp (x := (a, inc v)) harg_an
    have hden_at : AnalyticAt ℂ
        (fun arg : ((Fin 3 → ℂ) × ℂ) × (Fin 3 → ℂ) ↦ arg.1.2 - WC (sumElimCLM (arg.1.1, arg.2)))
        (a, inc v) :=
      h_arg12.sub hW_at
    have hden_ne : a.2 - WC (sumElimCLM (a.1, inc v)) ≠ 0 := by
      have hsum : sumElimCLM (a.1, inc v) = fun k ↦ ((Sum.elim u₀ v.1 k : ℝ) : ℂ) := by
        ext k
        cases k <;> rfl
      rw [hsum, hWC_real _ (Set.mem_univ _)]
      have hval : wL (Sum.elim u₀ v.1) = w (p, torusCover v.1) := by
        simp [wL, hu₀_cov, Function.comp_def]
      rw [hval]
      have hw_slice : Continuous (dispersionSlice w p) := by
        rw [dispersionSlice_def]
        exact hw.continuous.comp (continuous_const.prodMk continuous_id)
      have hle : w (p, torusCover v.1) ≤ spectralMax w p :=
        (spectralMin_le_and_le_spectralMax_of_continuous hw_slice).2.2 _ |>.2
      dsimp [a]
      exact_mod_cast (sub_pos.mpr (hle.trans_lt hx)).ne'
    exact (hΦ_at.pow 2).div hden_at hden_ne
  have hmkD_an : AnalyticAt ℂ
      (fun uz : (Fin 3 → ℂ) × ℂ ↦ ContinuousMap.mkD (fun v : TorusBox ↦ G (uz, inc v)) 0) a :=
    TauCeti.analyticAt_mkD_of_analyticAt hinc_cont hG_an
  have hint_an : AnalyticAt ℂ
      (fun uz : (Fin 3 → ℂ) × ℂ ↦
        boxIntegralCLM (ContinuousMap.mkD (fun v : TorusBox ↦ G (uz, inc v)) 0)) a :=
    (boxIntegralCLM.analyticAt _).comp hmkD_an
  let realEmbed : (Fin 3 → ℝ) × ℝ →L[ℝ] (Fin 3 → ℂ) × ℂ :=
    (ContinuousLinearMap.piMap fun _ : Fin 3 ↦ Complex.ofRealCLM).prodMap Complex.ofRealCLM
  have ha_eq : realEmbed (u₀, x) = a := rfl
  have hre_an : AnalyticAt ℝ
      (fun uy : (Fin 3 → ℝ) × ℝ ↦
        (boxIntegralCLM (ContinuousMap.mkD
          (fun v : TorusBox ↦ G (realEmbed uy, inc v)) 0)).re) (u₀, x) :=
    (Complex.reCLM.analyticAt _).comp
      (((ha_eq ▸ hint_an).restrictScalars (𝕜 := ℝ)).comp (realEmbed.analyticAt (u₀, x)))
  have hw_cont : Continuous (fun pq : Torus3 × Torus3 ↦ w pq) := hw.continuous
  have hcov_cont : Continuous (fun (u : Fin 3 → ℝ) ↦ torusCover u) :=
    (contMDiff_torusCover 0).continuous
  have hgt_near : ∀ᶠ uy : (Fin 3 → ℝ) × ℝ in 𝓝 (u₀, x),
      spectralMax w (torusCover uy.1) < uy.2 := by
    have hcont_diff : Continuous (fun uy : (Fin 3 → ℝ) × ℝ ↦
        uy.2 - spectralMax w (torusCover uy.1)) :=
      continuous_snd.sub ((continuous_spectralMax hw.continuous).comp
        (hcov_cont.comp continuous_fst))
    have h0 : 0 < x - spectralMax w (torusCover u₀) := by rw [hu₀_cov]; exact sub_pos.mpr hx
    filter_upwards [hcont_diff.continuousAt.eventually (isOpen_Ioi.mem_nhds h0)] with uy huy
    exact sub_pos.mp huy
  have hreal_near : (fun uy : (Fin 3 → ℝ) × ℝ ↦
      (boxIntegralCLM (ContinuousMap.mkD
        (fun v : TorusBox ↦ G (realEmbed uy, inc v)) 0)).re) =ᶠ[𝓝 (u₀, x)]
      (fun uy : (Fin 3 → ℝ) × ℝ ↦ omegaReal φ w (torusCover uy.1) uy.2) := by
    filter_upwards [hgt_near] with uy huy
    have hden_pos : ∀ q : Torus3, 0 < uy.2 - w (torusCover uy.1, q) := fun q ↦ by
      have hw_slice : Continuous (dispersionSlice w (torusCover uy.1)) := by
        rw [dispersionSlice_def]
        exact hw_cont.comp (continuous_const.prodMk continuous_id)
      have hle : w (torusCover uy.1, q) ≤ spectralMax w (torusCover uy.1) :=
        (spectralMin_le_and_le_spectralMax_of_continuous hw_slice).2.2 q |>.2
      exact sub_pos.mpr (hle.trans_lt huy)
    have hval : ∀ v : TorusBox,
        G (realEmbed uy, inc v) =
          (((φ (torusCover v.1)) ^ 2 / (uy.2 - w (torusCover uy.1, torusCover v.1)) : ℝ) : ℂ) := by
      intro v
      have hsum : sumElimCLM ((realEmbed uy).1, inc v) =
          fun k ↦ ((Sum.elim uy.1 v.1 k : ℝ) : ℂ) := by
        ext k
        cases k <;> rfl
      have hW_eq : WC (sumElimCLM ((realEmbed uy).1, inc v)) =
          (w (torusCover uy.1, torusCover v.1) : ℂ) := by
        rw [hsum, hWC_real _ (Set.mem_univ _)]
        rfl
      have hΦ_eq : ΦC (inc v) = (φ (torusCover v.1) : ℂ) := hΦC_real v.1 (Set.mem_univ _)
      dsimp only [G]
      rw [hΦ_eq, hW_eq, show (realEmbed uy).2 = (uy.2 : ℂ) from rfl]
      push_cast
      rfl
    have hcont_v : Continuous (fun v : TorusBox ↦ G (realEmbed uy, inc v)) := by
      have hrew : (fun v : TorusBox ↦ G (realEmbed uy, inc v)) =
          fun v : TorusBox ↦
            (((φ (torusCover v.1)) ^ 2 /
              (uy.2 - w (torusCover uy.1, torusCover v.1)) : ℝ) : ℂ) :=
        funext hval
      rw [hrew]
      refine Complex.continuous_ofReal.comp ?_
      refine ((hφ.continuous.comp hcov_cont).comp continuous_subtype_val).pow 2 |>.div ?_
        fun v ↦ (hden_pos (torusCover v.1)).ne'
      exact continuous_const.sub (hw_cont.comp (continuous_const.prodMk
        (hcov_cont.comp continuous_subtype_val)))
    have hmkD : ContinuousMap.mkD (fun v : TorusBox ↦ G (realEmbed uy, inc v)) 0 =
        ⟨fun v : TorusBox ↦ G (realEmbed uy, inc v), hcont_v⟩ :=
      ContinuousMap.mkD_of_continuous hcont_v
    rw [hmkD, boxIntegralCLM_eq_setIntegral _ (fun t : Fin 3 → ℝ ↦
        (((φ (torusCover t)) ^ 2 / (uy.2 - w (torusCover uy.1, torusCover t)) : ℝ) : ℂ))
        (fun v ↦ by simpa using hval v)]
    have hcont_g : Continuous (fun q : Torus3 ↦ (φ q) ^ 2 / (uy.2 - w (torusCover uy.1, q))) :=
      (hφ.continuous.pow 2).div
        (continuous_const.sub (hw_cont.comp (continuous_const.prodMk continuous_id)))
        fun q ↦ (hden_pos q).ne'
    have hint_real := (integral_torus3_eq_setIntegral_Icc hcont_g).symm
    have hcast : (∫ t in Set.Icc (fun _ : Fin 3 ↦ -Real.pi) (fun _ : Fin 3 ↦ Real.pi),
        (((φ (torusCover t)) ^ 2 / (uy.2 - w (torusCover uy.1, torusCover t)) : ℝ) : ℂ)) =
        ((∫ t in Set.Icc (fun _ : Fin 3 ↦ -Real.pi) (fun _ : Fin 3 ↦ Real.pi),
          (φ (torusCover t)) ^ 2 / (uy.2 - w (torusCover uy.1, torusCover t)) : ℝ) : ℂ) := by
      exact integral_complex_ofReal
    rw [hcast, hint_real, Complex.ofReal_re, ← omegaReal_def]
  have hAna_cover : AnalyticAt ℝ
      (fun uy : (Fin 3 → ℝ) × ℝ ↦ omegaReal φ w (torusCover uy.1) uy.2) (u₀, x) :=
    hre_an.congr hreal_near
  rw [TauCeti.contMDiffAt_omega_iff_analyticAt]
  have hchart_near : (fun uy : (Fin 3 → ℝ) × ℝ ↦
      omegaReal φ w ((extChartAt (torusModel.prod 𝓘(ℝ)) (p, x)).symm uy).1
        ((extChartAt (torusModel.prod 𝓘(ℝ)) (p, x)).symm uy).2) =ᶠ[𝓝 (u₀, x)]
      (fun uy : (Fin 3 → ℝ) × ℝ ↦ omegaReal φ w (torusCover uy.1) uy.2) := by
    have htarget : ∀ i : Fin 3, ∀ᶠ u : Fin 3 → ℝ in 𝓝 u₀,
        u i ∈ (extChartAt 𝓘(ℝ) (p i)).target := fun i ↦
      (continuous_apply i).continuousAt.eventually
        ((isOpen_extChartAt_target (p i)).mem_nhds (by simp [u₀]))
    have htarget_all : ∀ᶠ u : Fin 3 → ℝ in 𝓝 u₀,
        ∀ i : Fin 3, u i ∈ (extChartAt 𝓘(ℝ) (p i)).target :=
      Filter.eventually_all.mpr htarget
    filter_upwards [(continuous_fst.continuousAt.eventually htarget_all)] with uy huy
    have hsymm : (extChartAt torusModel p).symm uy.1 = torusCover uy.1 := by
      rw [TauCeti.extChartAt_pi]
      ext i
      rw [torusCover_apply]
      exact AddCircle.extChartAt_symm_apply (p i) (huy i)
    simp only [extChartAt_prod, PartialEquiv.prod_symm, PartialEquiv.prod_coe,
      extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq, hsymm]
  have hpt : extChartAt (torusModel.prod 𝓘(ℝ)) (p, x) (p, x) = (u₀, x) := by
    simp [u₀]
  rw [hpt]
  exact hAna_cover.congr hchart_near.symm

/-- Joint real-analyticity of $(\mu, p, x) \mapsto \Delta(\mu, p; x)$ on $\{x > M(p)\}$ when
$\varphi$ and $w$ are real-analytic. -/
theorem contMDiffAt_fredholmDetReal_of_gt_spectralMax {φ : Torus3 → ℝ}
    {w : Torus3 × Torus3 → ℝ} (hφ : ContMDiff torusModel 𝓘(ℝ) ω φ)
    (hw : ContMDiff (torusModel.prod torusModel) 𝓘(ℝ) ω w)
    (μ : ℝ) {p : Torus3} {x : ℝ} (hx : spectralMax w p < x) :
    ContMDiffAt (𝓘(ℝ).prod (torusModel.prod 𝓘(ℝ))) 𝓘(ℝ) ω
      (fun μpx : ℝ × Torus3 × ℝ ↦ fredholmDetReal φ w μpx.1 μpx.2.1 μpx.2.2) (μ, p, x) := by
  have homega : ContMDiffAt (𝓘(ℝ).prod (torusModel.prod 𝓘(ℝ))) 𝓘(ℝ) ω
      (fun μpx : ℝ × Torus3 × ℝ ↦ omegaReal φ w μpx.2.1 μpx.2.2) (μ, p, x) :=
    (contMDiffAt_omegaReal_of_gt_spectralMax hφ hw hx).comp (μ, p, x) contMDiffAt_snd
  have hmul_pt : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ω (fun z : ℝ × ℝ ↦ z.1 * z.2)
      (μ, omegaReal φ w p x) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_fst.mul contDiff_snd).contMDiff.contMDiffAt
  have hmul : ContMDiffAt (𝓘(ℝ).prod (torusModel.prod 𝓘(ℝ))) 𝓘(ℝ) ω
      (fun μpx : ℝ × Torus3 × ℝ ↦ μpx.1 * omegaReal φ w μpx.2.1 μpx.2.2) (μ, p, x) :=
    hmul_pt.comp (μ, p, x) (contMDiffAt_fst.prodMk homega)
  have hfun : (fun μpx : ℝ × Torus3 × ℝ ↦ fredholmDetReal φ w μpx.1 μpx.2.1 μpx.2.2) =
      fun μpx ↦ 1 - μpx.1 * omegaReal φ w μpx.2.1 μpx.2.2 :=
    funext fun μpx ↦ fredholmDetReal_def φ w μpx.1 μpx.2.1 μpx.2.2
  rw [hfun]
  exact contMDiffAt_const.sub hmul

end Papers.arxiv_1412_0598

end
