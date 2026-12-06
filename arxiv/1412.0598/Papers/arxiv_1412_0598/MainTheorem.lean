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

public import Papers.arxiv_1412_0598.PuiseuxExpansion
public import Papers.arxiv_1412_0598.ThresholdClassification

import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Analytic.Complexification.Neighborhood
import TauCeti.Analysis.Analytic.ContinuousMap
import TauCeti.Analysis.Analytic.Inverse

/-!
# Main Threshold Theorem and Spectral Analyticity

This module proves Theorem 1.6(i)–(v) and Remark 1.5 of the paper, including existence,
uniqueness, strict monotonicity,
and joint real-analyticity of the discrete eigenvalue $E(\mu, p) > M(p)$, scalar and
vector-valued $L^2(\mathbb{T}^3)$ real-analyticity of the eigenfunction
$\Psi(\mu; p, \cdot, E(\mu, p))$, absence of eigenvalues above $M(p)$ on $0 < \mu \le \mu(p)$,
threshold regularity/resonance/eigenvalue equivalences, and local constancy of the eigenvalue
count on $\mathbb{G} = (0, +\infty) \setminus \{\mu(p)\}$, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1412_0598.upperEigenvalue`, `Papers.arxiv_1412_0598.eigenfunctionLp`:
  canonical eigenvalue $E(\mu, p) > M(p)$ and $L^2(\mathbb{T}^3)$ eigenfunction representative
  $\Psi(\mu; p, \cdot, z)$.
* `Papers.arxiv_1412_0598.existsUnique_eigenvalue_gt_spectralMax_iff_of_max`,
  `Papers.arxiv_1412_0598.upperEigenvalue_spec_of_max`,
  `Papers.arxiv_1412_0598.strictMonoOn_upperEigenvalue_coupling_of_max`: existence,
  uniqueness, spectral characterization, and strict monotonicity of $E(\mu, p)$.
* `Papers.arxiv_1412_0598.contMDiffAt_upperEigenvalue_of_max`,
  `Papers.arxiv_1412_0598.contMDiffAt_eigenfunctionLp_of_max`: joint real-analyticity of
  $(\mu, p) \mapsto E(\mu, p)$ and $(\mu, p) \mapsto \Psi(\mu; p, \cdot, E(\mu, p))$ in
  $L^2(\mathbb{T}^3)$ on $\{(\mu, p) \mid \mu(p) < \mu\}$.
* `Papers.arxiv_1412_0598.no_eigenvalue_gt_spectralMax_iff_of_max`,
  `Papers.arxiv_1412_0598.remark_regular_point`, `Papers.arxiv_1412_0598.main_theorem`:
  full branch and local-maxima forms of Theorem 1.6(i)–(v) and Remark 1.5.

## Source correspondence

* `arXiv:1412.0598v1`, `LDD_JMAA.tex`, Section 1 (Remark 1.5, lines 448–454;
  Theorem 1.6, lines 467–510) and Section 2 (Proof of Theorem 1.6, lines 853–904).

## Formalization notes

Theorem 1.6(i) states $p$-analyticity on all of $U_\delta(p_0)$ without
restricting to $\{p \in U_\delta(p_0) \mid \mu(p) < \mu\}$ (or shrinking $\delta$); item (ii)
omits the endpoint $\mu = \mu(p)$ where no eigenvalue lies in $(M(p), +\infty)$; and lines
876–879 of the proof state that $E(\cdot, p)$ decreases in $\mu$, contradicting item (i)
(`strictMonoOn_upperEigenvalue_coupling_of_max`). Formal counterexamples appear in
`Papers/arxiv_1412_0598/ExamplesAndErrata.lean`; see
`Papers/arxiv_1412_0598/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_1412_0598

open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ContDiff Manifold ENNReal InnerProductSpace

/-! ### Canonical upper eigenvalue and $L^2(\mathbb{T}^3)$ eigenfunction -/

/-- Canonical eigenvalue $E(\mu, p) > M(p)$ of $H_\mu(p)$: selects the unique real number
`E > spectralMax w p` satisfying `fredholmDetReal φ w μ p E = 0` when one exists. -/
def upperEigenvalue (φ : Torus3 → ℝ) (w : Torus3 × Torus3 → ℝ) (μ : ℝ) (p : Torus3) : ℝ :=
  Classical.epsilon fun E : ℝ ↦ spectralMax w p < E ∧ fredholmDetReal φ w μ p E = 0

theorem upperEigenvalue_def (φ : Torus3 → ℝ) (w : Torus3 × Torus3 → ℝ) (μ : ℝ) (p : Torus3) :
    upperEigenvalue φ w μ p =
      Classical.epsilon fun E : ℝ ↦ spectralMax w p < E ∧ fredholmDetReal φ w μ p E = 0 := by
  rfl

/-- Canonical $L^2(\mathbb{T}^3)$ eigenfunction representative
$\Psi(\mu; p, \cdot, z) \in L^2(\mathbb{T}^3)$ of `eigenfunctionProfile φ w μ p z C`, or `0` if
not square-integrable. -/
def eigenfunctionLp (φ : Torus3 → ℝ) (w : Torus3 × Torus3 → ℝ) (μ : ℝ) (p : Torus3)
    (z C : ℂ) : TorusL2 := by
  classical
  exact if hmem : MemLp (eigenfunctionProfile φ w μ p z C) 2 (volume : Measure Torus3) then
    hmem.toLp (eigenfunctionProfile φ w μ p z C)
  else 0

theorem eigenfunctionLp_def (φ : Torus3 → ℝ) (w : Torus3 × Torus3 → ℝ) (μ : ℝ) (p : Torus3)
    (z C : ℂ) :
    eigenfunctionLp φ w μ p z C = by
      classical
      exact if hmem : MemLp (eigenfunctionProfile φ w μ p z C) 2 (volume : Measure Torus3) then
        hmem.toLp (eigenfunctionProfile φ w μ p z C)
      else 0 := by
  rfl

/-- Almost-everywhere evaluation of `eigenfunctionLp φ w μ p z C` outside the essential
spectrum. -/
theorem eigenfunctionLp_coeFn_of_continuous {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {μ : ℝ} {p : Torus3} (hφ : Continuous φ) (hw : Continuous (dispersionSlice w p))
    {z : ℂ} (hz : z ∉ ContinuousLinearMap.essentialSpectrum ℂ (friedrichsOperator φ w μ p))
    (C : ℂ) :
    (eigenfunctionLp φ w μ p z C : Torus3 → ℂ) =ᵐ[volume] eigenfunctionProfile φ w μ p z C := by
  classical
  have hmem : MemLp (eigenfunctionProfile φ w μ p z C) 2 (volume : Measure Torus3) :=
    eigenfunctionProfile_memLp_two hφ hw hz C
  rw [eigenfunctionLp_def]
  simp only [hmem, ↓reduceDIte]
  exact hmem.coeFn_toLp

/-- Any real number `E > M(p)` does not lie in the essential spectrum of $H_\mu(p)$. -/
theorem ofReal_notMem_essentialSpectrum_of_gt_spectralMax {φ : Torus3 → ℝ}
    {w : Torus3 × Torus3 → ℝ} {μ : ℝ} {p : Torus3} (hw : Continuous (dispersionSlice w p))
    {E : ℝ} (hE : spectralMax w p < E) :
    (E : ℂ) ∉ ContinuousLinearMap.essentialSpectrum ℂ (friedrichsOperator φ w μ p) := by
  rw [essentialSpectrum_friedrichsOperator_eq_Icc hw]
  rintro ⟨x, hx, hxe⟩
  exact not_lt_of_ge hx.2 (by rw [Complex.ofReal_inj.mp hxe]; exact hE)

/-- Any real root `E > M(p)` of $\Delta(\mu, p; E) = 0$ equals `upperEigenvalue φ w μ p` when
$\mu > 0$ and $\varphi$ is nontrivial continuous. -/
theorem upperEigenvalue_eq_of_fredholmDetReal_eq_zero {φ : Torus3 → ℝ}
    {w : Torus3 × Torus3 → ℝ} {μ : ℝ} {p : Torus3} (hφ : Continuous φ)
    (hw : Continuous (dispersionSlice w p)) (hφ_ne : ∃ q : Torus3, φ q ≠ 0) (hμ : 0 < μ)
    {E : ℝ} (hE : spectralMax w p < E) (hdet : fredholmDetReal φ w μ p E = 0) :
    upperEigenvalue φ w μ p = E := by
  have hex : ∃ E' : ℝ, spectralMax w p < E' ∧ fredholmDetReal φ w μ p E' = 0 := ⟨E, hE, hdet⟩
  have hspec := Classical.epsilon_spec hex
  change spectralMax w p < upperEigenvalue φ w μ p ∧
    fredholmDetReal φ w μ p (upperEigenvalue φ w μ p) = 0 at hspec
  exact (fredholmDetReal_strictMonoOn_Ioi hφ hw hφ_ne hμ).injOn hspec.1 hE
    (hspec.2.trans hdet.symm)

/-- Any eigenvalue `E > M(p)` of $H_\mu(p)$ equals `upperEigenvalue φ w μ p` when $\mu > 0$ and
$\varphi$ is nontrivial continuous. -/
theorem upperEigenvalue_eq_of_hasEigenvalue {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {μ : ℝ} {p : Torus3} (hφ : Continuous φ) (hw : Continuous (dispersionSlice w p))
    (hφ_ne : ∃ q : Torus3, φ q ≠ 0) (hμ : 0 < μ) {E : ℝ} (hE : spectralMax w p < E)
    (heig : Module.End.HasEigenvalue (friedrichsOperator φ w μ p : Module.End ℂ TorusL2) (E : ℂ)) :
    upperEigenvalue φ w μ p = E := by
  have hz := ofReal_notMem_essentialSpectrum_of_gt_spectralMax (φ := φ) (μ := μ) hw hE
  have hdetC := (hasEigenvalue_iff_fredholmDet_eq_zero hφ hw hz).mp heig
  rw [← ofReal_fredholmDetReal, Complex.ofReal_eq_zero] at hdetC
  exact upperEigenvalue_eq_of_fredholmDetReal_eq_zero hφ hw hφ_ne hμ hE hdetC

/-- When $E > M(p)$ satisfies $\Delta(\mu, p; E) = 0$, `eigenfunctionLp φ w μ p (E : ℂ) C` is
an eigenvector of $H_\mu(p)$ for every $C \neq 0$. -/
theorem eigenfunctionLp_hasEigenvector_of_gt_spectralMax {φ : Torus3 → ℝ}
    {w : Torus3 × Torus3 → ℝ} {μ : ℝ} {p : Torus3} (hφ : Continuous φ)
    (hw : Continuous (dispersionSlice w p)) {E : ℝ} (hE : spectralMax w p < E)
    (hdet : fredholmDetReal φ w μ p E = 0) {C : ℂ} (hC : C ≠ 0) :
    Module.End.HasEigenvector
      (friedrichsOperator φ w μ p : Module.End ℂ TorusL2) (E : ℂ)
      (eigenfunctionLp φ w μ p (E : ℂ) C) := by
  classical
  have hz := ofReal_notMem_essentialSpectrum_of_gt_spectralMax (φ := φ) (μ := μ) hw hE
  have hdetC : fredholmDet φ w μ p (E : ℂ) = 0 := by
    rw [← ofReal_fredholmDetReal, hdet, Complex.ofReal_zero]
  have hmem := eigenfunctionProfile_memLp_two hφ hw hz C (μ := μ)
  have heq : eigenfunctionLp φ w μ p (E : ℂ) C =
      hmem.toLp (eigenfunctionProfile φ w μ p (E : ℂ) C) := by
    rw [eigenfunctionLp_def]
    simp only [hmem, ↓reduceDIte]
  obtain ⟨hact, hne⟩ := eigenfunctionProfile_is_eigenfunction hφ hw hz hdetC C
  rw [heq, Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  exact ⟨hact, hne hC⟩

/-- Any eigenvector $f \in L^2(\mathbb{T}^3)$ of $H_\mu(p)$ at eigenvalue $E > M(p)$ equals
`eigenfunctionLp φ w μ p (E : ℂ) C` with $C = \Phi f \neq 0$. -/
theorem eigenvector_eq_eigenfunctionLp_of_gt_spectralMax {φ : Torus3 → ℝ}
    {w : Torus3 × Torus3 → ℝ} {μ : ℝ} {p : Torus3} (hφ : Continuous φ)
    (hw : Continuous (dispersionSlice w p)) {E : ℝ} (hE : spectralMax w p < E) {f : TorusL2}
    (hf : Module.End.HasEigenvector
      (friedrichsOperator φ w μ p : Module.End ℂ TorusL2) (E : ℂ) f) :
    rankOneFunctional φ f ≠ 0 ∧
      f = eigenfunctionLp φ w μ p (E : ℂ) (rankOneFunctional φ f) := by
  have hz := ofReal_notMem_essentialSpectrum_of_gt_spectralMax (φ := φ) (μ := μ) hw hE
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hf
  obtain ⟨hC_ne, hae⟩ := eigenfunction_ae_eq_eigenfunctionProfile hφ hw hz hf.2 hf.1
  refine ⟨hC_ne, Lp.ext ?_⟩
  exact hae.trans (eigenfunctionLp_coeFn_of_continuous hφ hw hz (rankOneFunctional φ f)).symm

/-! ### Existence, uniqueness, and strict monotonicity above $M(p)$ -/

private lemma continuous_form_and_slice_mt {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) (p : Torus3) :
    Continuous φ ∧ Continuous (dispersionSlice w p) := by
  obtain ⟨hφ_an, -, hw_an, -, -⟩ := hypothesis1_iff.mp hH
  exact ⟨hφ_an.continuous, by
    rw [dispersionSlice_def]
    exact hw_an.continuous.comp (continuous_const.prodMk continuous_id)⟩

/-- Strict upper bound $\Omega(p; E) < \Omega(p)$ for every $E > M(p)$. -/
theorem omegaReal_lt_thresholdOmega_of_max {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0)
    {E : ℝ} (hE : spectralMax w p < E) :
    omegaReal φ w p E < thresholdOmega φ w p := by
  obtain ⟨hφ_cont, hw_cont⟩ := continuous_form_and_slice_mt hH p
  obtain ⟨-, ⟨q₁, hq₁⟩, -, -, -⟩ := hypothesis1_iff.mp hH
  let m : ℝ := (spectralMax w p + E) / 2
  have hm_gt : spectralMax w p < m := by dsimp [m]; linarith
  have hm_lt : m < E := by dsimp [m]; linarith
  have h1 : omegaReal φ w p E < omegaReal φ w p m :=
    omegaReal_strictAntiOn_Ioi hφ_cont hw_cont ⟨q₁, hq₁⟩ hm_gt hE hm_lt
  have hlim := tendsto_omegaReal_spectralMax_right_of_max hH hmax_p hhess_p
  have hev : ∀ᶠ x in 𝓝[>] (spectralMax w p), omegaReal φ w p m ≤ omegaReal φ w p x := by
    have hmem : Set.Ioo (spectralMax w p) m ∈ 𝓝[>] (spectralMax w p) :=
      Ioo_mem_nhdsGT hm_gt
    filter_upwards [hmem] with x hx
    exact (omegaReal_strictAntiOn_Ioi hφ_cont hw_cont ⟨q₁, hq₁⟩ hx.1 hm_gt hx.2).le
  have h2 : omegaReal φ w p m ≤ thresholdOmega φ w p := ge_of_tendsto hlim hev
  exact h1.trans_le h2

/-- For $\mu > 0$ and $E > M(p)$, $\Delta(\mu, p; M(p)) < \Delta(\mu, p; E)$
(Eq. (2.22), label: `determinant`). -/
theorem thresholdFredholmDet_lt_fredholmDetReal_of_max {φ : Torus3 → ℝ}
    {w : Torus3 × Torus3 → ℝ} {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0)
    {μ E : ℝ} (hμ : 0 < μ) (hE : spectralMax w p < E) :
    thresholdFredholmDet φ w μ p < fredholmDetReal φ w μ p E := by
  rw [thresholdFredholmDet_def, fredholmDetReal_def]
  have hlt := omegaReal_lt_thresholdOmega_of_max hH hmax_p hhess_p hE
  nlinarith

/-- Necessary and sufficient condition for existence and uniqueness of a real root $E > M(p)$ of
$\Delta(\mu, p; E) = 0$. -/
theorem existsUnique_fredholmDetReal_eq_zero_iff_of_max {φ : Torus3 → ℝ}
    {w : Torus3 × Torus3 → ℝ} {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0)
    (μ : ℝ) :
    (∃! E : ℝ, spectralMax w p < E ∧ fredholmDetReal φ w μ p E = 0) ↔
      couplingThreshold φ w p < μ := by
  have hH_orig := hH
  obtain ⟨hφ_an, ⟨q₁, hq₁⟩, hw_an, -, -⟩ := hypothesis1_iff.mp hH
  obtain ⟨hφ_cont, hw_cont⟩ := continuous_form_and_slice_mt hH_orig p
  have hΩ_pos := thresholdOmega_pos_of_max hH_orig hmax_p hhess_p
  have hμp_pos := couplingThreshold_pos_of_max hH_orig hmax_p hhess_p
  constructor
  · rintro ⟨E, ⟨hE, hdet⟩, -⟩
    have hΩE_pos : 0 < omegaReal φ w p E :=
      omegaReal_pos_of_gt_spectralMax hφ_cont hw_cont ⟨q₁, hq₁⟩ hE
    have hmul1 : μ * omegaReal φ w p E = 1 := by
      rw [fredholmDetReal_def, sub_eq_zero] at hdet
      exact hdet.symm
    have hμ_pos : 0 < μ := by
      by_contra hle
      push Not at hle
      have : μ * omegaReal φ w p E ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hΩE_pos.le
      linarith
    have hlt := thresholdFredholmDet_lt_fredholmDetReal_of_max hH_orig hmax_p hhess_p hμ_pos hE
    rw [hdet, thresholdFredholmDet_def, sub_lt_zero] at hlt
    rw [couplingThreshold_def, inv_lt_iff_one_lt_mul₀ hΩ_pos]
    linarith
  · intro hμ_gt
    have hμ_pos : 0 < μ := hμp_pos.trans hμ_gt
    have hthr_neg : thresholdFredholmDet φ w μ p < 0 := by
      rw [thresholdFredholmDet_def, sub_lt_zero]
      rw [couplingThreshold_def, inv_lt_iff_one_lt_mul₀ hΩ_pos] at hμ_gt
      linarith
    have hlim_left : Tendsto (fredholmDetReal φ w μ p) (𝓝[>] (spectralMax w p))
        (𝓝 (thresholdFredholmDet φ w μ p)) := by
      have hfun : fredholmDetReal φ w μ p = fun x ↦ 1 - μ * omegaReal φ w p x :=
        funext (fredholmDetReal_def φ w μ p)
      rw [hfun, thresholdFredholmDet_def]
      exact tendsto_const_nhds.sub
        (tendsto_const_nhds.mul (tendsto_omegaReal_spectralMax_right_of_max hH_orig hmax_p hhess_p))
    obtain ⟨a, ha_gt, ha_neg⟩ : ∃ a : ℝ, spectralMax w p < a ∧ fredholmDetReal φ w μ p a < 0 :=
      (hlim_left.eventually (gt_mem_nhds hthr_neg) |>.and self_mem_nhdsWithin).exists.imp
        fun a ha ↦ ⟨ha.2, ha.1⟩
    have hlim_right := tendsto_fredholmDetReal_atTop (φ := φ) (w := w) μ hφ_cont hw_cont
    obtain ⟨b, hab, hb_pos⟩ : ∃ b : ℝ, a < b ∧ 0 < fredholmDetReal φ w μ p b := by
      have h1 := (hlim_right.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
      obtain ⟨N, hN⟩ := eventually_atTop.mp h1
      let b := max (a + 1) N
      exact ⟨b, lt_of_lt_of_le (lt_add_one a) (le_max_left _ _), hN b (le_max_right _ _)⟩
    have hcont : ContinuousOn (fredholmDetReal φ w μ p) (Set.Icc a b) := fun x hx ↦ by
      have hpair : ContMDiffAt 𝓘(ℝ) (𝓘(ℝ).prod (torusModel.prod 𝓘(ℝ))) ω
          (fun y : ℝ ↦ (μ, p, y)) x :=
        (contMDiffAt_const (c := μ)).prodMk ((contMDiffAt_const (c := p)).prodMk contMDiffAt_id)
      have hcm := (contMDiffAt_fredholmDetReal_of_gt_spectralMax hφ_an hw_an μ
        (ha_gt.trans_le hx.1)).comp_of_eq hpair rfl
      exact hcm.continuousAt.continuousWithinAt
    obtain ⟨E, hE_Icc, hdetE⟩ := intermediate_value_Icc hab.le hcont ⟨ha_neg.le, hb_pos.le⟩
    have hE_gt : spectralMax w p < E := ha_gt.trans_le hE_Icc.1
    refine ⟨E, ⟨hE_gt, hdetE⟩, fun E' ⟨hE', hdetE'⟩ ↦ ?_⟩
    exact (fredholmDetReal_strictMonoOn_Ioi hφ_cont hw_cont ⟨q₁, hq₁⟩ hμ_pos).injOn
      hE' hE_gt (hdetE'.trans hdetE.symm)

/-- **Theorem 1.6(i) (existence and uniqueness)**: for any local
non-degenerate maximum point `p : Torus3`, $H_\mu(p)$ has a unique eigenvalue $E(\mu, p) > M(p)$
if and only if $\mu > \mu(p)$. -/
theorem existsUnique_eigenvalue_gt_spectralMax_iff_of_max {φ : Torus3 → ℝ}
    {w : Torus3 × Torus3 → ℝ} {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0)
    (μ : ℝ) :
    (∃! E : ℝ, spectralMax w p < E ∧
      Module.End.HasEigenvalue (friedrichsOperator φ w μ p : Module.End ℂ TorusL2) (E : ℂ)) ↔
      couplingThreshold φ w p < μ := by
  obtain ⟨hφ_cont, hw_cont⟩ := continuous_form_and_slice_mt hH p
  rw [← existsUnique_fredholmDetReal_eq_zero_iff_of_max hH hmax_p hhess_p μ]
  refine existsUnique_congr fun E ↦ ?_
  by_cases hE : spectralMax w p < E
  · have hz := ofReal_notMem_essentialSpectrum_of_gt_spectralMax (φ := φ) (μ := μ) hw_cont hE
    rw [and_iff_right hE, and_iff_right hE,
      hasEigenvalue_iff_fredholmDet_eq_zero hφ_cont hw_cont hz,
      ← ofReal_fredholmDetReal, Complex.ofReal_eq_zero]
  · simp [hE]

/-- Complex-spectral version of uniqueness above $M(p)$: $H_\mu(p)$ has a unique eigenvalue
$z \in \mathbb{C} \setminus [m(p), M(p)]$ with $\mathrm{Re}\, z > M(p)$ iff $\mu > \mu(p)$ (and
any such $z$ is real and equals `upperEigenvalue φ w μ p`). -/
theorem existsUnique_complex_eigenvalue_re_gt_spectralMax_iff_of_max {φ : Torus3 → ℝ}
    {w : Torus3 × Torus3 → ℝ} {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0)
    (μ : ℝ) :
    (∃! z : ℂ, z ∉ Complex.ofReal '' Set.Icc (spectralMin w p) (spectralMax w p) ∧
      spectralMax w p < z.re ∧
      Module.End.HasEigenvalue (friedrichsOperator φ w μ p : Module.End ℂ TorusL2) z) ↔
      couplingThreshold φ w p < μ := by
  obtain ⟨-, hw_cont⟩ := continuous_form_and_slice_mt hH p
  rw [← existsUnique_eigenvalue_gt_spectralMax_iff_of_max hH hmax_p hhess_p μ]
  constructor
  · rintro ⟨z, ⟨_, hz_re, hz_eig⟩, huniq⟩
    have hzim : z.im = 0 := by
      by_contra hne
      exact not_hasEigenvalue_friedrichsOperator_of_im_ne_zero hw_cont hne hz_eig
    have hzeq : (z.re : ℂ) = z := Complex.ext rfl hzim.symm
    refine ⟨z.re, ⟨hz_re, hzeq ▸ hz_eig⟩, fun E ⟨hE, heig⟩ ↦ ?_⟩
    have hz_not : (E : ℂ) ∉ Complex.ofReal '' Set.Icc (spectralMin w p) (spectralMax w p) := by
      have hz := ofReal_notMem_essentialSpectrum_of_gt_spectralMax (φ := φ) (μ := μ) hw_cont hE
      rwa [essentialSpectrum_friedrichsOperator_eq_Icc hw_cont] at hz
    have heq := huniq (E : ℂ) ⟨hz_not, by simpa using hE, heig⟩
    rw [← hzeq] at heq
    exact Complex.ofReal_inj.mp heq
  · rintro ⟨E, ⟨hE, heig⟩, huniq⟩
    have hz_not : (E : ℂ) ∉ Complex.ofReal '' Set.Icc (spectralMin w p) (spectralMax w p) := by
      have hz := ofReal_notMem_essentialSpectrum_of_gt_spectralMax (φ := φ) (μ := μ) hw_cont hE
      rwa [essentialSpectrum_friedrichsOperator_eq_Icc hw_cont] at hz
    refine ⟨(E : ℂ), ⟨hz_not, by simpa using hE, heig⟩, fun z ⟨_, hz_re, hz_eig⟩ ↦ ?_⟩
    have hzim : z.im = 0 := by
      by_contra hne
      exact not_hasEigenvalue_friedrichsOperator_of_im_ne_zero hw_cont hne hz_eig
    have hzeq : (z.re : ℂ) = z := Complex.ext rfl hzim.symm
    rw [← hzeq, huniq z.re ⟨hz_re, hzeq ▸ hz_eig⟩]

/-- Full spectral specification of `upperEigenvalue φ w μ p` when $\mu > \mu(p)$. -/
theorem upperEigenvalue_spec_of_max {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0)
    {μ : ℝ} (hμ : couplingThreshold φ w p < μ) :
    spectralMax w p < upperEigenvalue φ w μ p ∧
      fredholmDetReal φ w μ p (upperEigenvalue φ w μ p) = 0 ∧
      Module.End.HasEigenvalue (friedrichsOperator φ w μ p : Module.End ℂ TorusL2)
        (upperEigenvalue φ w μ p : ℂ) ∧
      (∀ E : ℝ, spectralMax w p < E →
        Module.End.HasEigenvalue (friedrichsOperator φ w μ p : Module.End ℂ TorusL2) (E : ℂ) →
        E = upperEigenvalue φ w μ p) ∧
      (∀ C : ℂ, C ≠ 0 →
        Module.End.HasEigenvector (friedrichsOperator φ w μ p : Module.End ℂ TorusL2)
          (upperEigenvalue φ w μ p : ℂ)
          (eigenfunctionLp φ w μ p (upperEigenvalue φ w μ p : ℂ) C)) ∧
      (∀ C : ℂ, ContMDiff torusModel 𝓘(ℝ, ℂ) ω
        (eigenfunctionProfile φ w μ p (upperEigenvalue φ w μ p : ℂ) C)) := by
  have hH_orig := hH
  obtain ⟨hφ_an, ⟨q₁, hq₁⟩, hw_an, -, -⟩ := hypothesis1_iff.mp hH
  obtain ⟨hφ_cont, hw_cont⟩ := continuous_form_and_slice_mt hH_orig p
  have hμ_pos : 0 < μ := (couplingThreshold_pos_of_max hH_orig hmax_p hhess_p).trans hμ
  obtain ⟨E, ⟨hE, hdet⟩, huniq⟩ :=
    (existsUnique_fredholmDetReal_eq_zero_iff_of_max hH_orig hmax_p hhess_p μ).mpr hμ
  have heq : upperEigenvalue φ w μ p = E :=
    upperEigenvalue_eq_of_fredholmDetReal_eq_zero hφ_cont hw_cont ⟨q₁, hq₁⟩ hμ_pos hE hdet
  rw [heq]
  have hz := ofReal_notMem_essentialSpectrum_of_gt_spectralMax (φ := φ) (μ := μ) hw_cont hE
  have hz_icc : (E : ℂ) ∉ Complex.ofReal '' Set.Icc (spectralMin w p) (spectralMax w p) := by
    rwa [← essentialSpectrum_friedrichsOperator_eq_Icc hw_cont]
  have hdetC : fredholmDet φ w μ p (E : ℂ) = 0 := by
    rw [← ofReal_fredholmDetReal, hdet, Complex.ofReal_zero]
  have heig : Module.End.HasEigenvalue (friedrichsOperator φ w μ p : Module.End ℂ TorusL2)
      (E : ℂ) :=
    (hasEigenvalue_iff_fredholmDet_eq_zero hφ_cont hw_cont hz).mpr hdetC
  have hw_slice : ContMDiff torusModel 𝓘(ℝ) ω (dispersionSlice w p) := by
    rw [dispersionSlice_def]
    exact hw_an.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨hE, hdet, heig, fun E' hE' heig' ↦ ?_,
    fun C hC ↦ eigenfunctionLp_hasEigenvector_of_gt_spectralMax hφ_cont hw_cont hE hdet hC,
    fun C ↦ eigenfunctionProfile_contMDiff hφ_an hw_slice hz_icc C⟩
  exact (upperEigenvalue_eq_of_hasEigenvalue hφ_cont hw_cont ⟨q₁, hq₁⟩ hμ_pos hE' heig').symm.trans
    heq

/-- Strict monotonicity of $\mu \mapsto E(\mu, p)$ on $(\mu(p), +\infty)$
(correcting the inverse sign remark on lines 876–879 of `LDD_JMAA.tex`). -/
theorem strictMonoOn_upperEigenvalue_coupling_of_max {φ : Torus3 → ℝ}
    {w : Torus3 × Torus3 → ℝ} {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0) :
    StrictMonoOn (fun μ ↦ upperEigenvalue φ w μ p) (Set.Ioi (couplingThreshold φ w p)) := by
  intro μ₁ hμ₁ μ₂ hμ₂ hlt
  obtain ⟨hφ_cont, hw_cont⟩ := continuous_form_and_slice_mt hH p
  obtain ⟨-, ⟨q₁, hq₁⟩, -, -, -⟩ := hypothesis1_iff.mp hH
  have hμp_pos := couplingThreshold_pos_of_max hH hmax_p hhess_p
  have hμ₁_pos : 0 < μ₁ := hμp_pos.trans hμ₁
  have hμ₂_pos : 0 < μ₂ := hμp_pos.trans hμ₂
  obtain ⟨hE₁_gt, hdet₁, -⟩ := upperEigenvalue_spec_of_max hH hmax_p hhess_p hμ₁
  obtain ⟨hE₂_gt, hdet₂, -⟩ := upperEigenvalue_spec_of_max hH hmax_p hhess_p hμ₂
  rw [fredholmDetReal_def, sub_eq_zero] at hdet₁ hdet₂
  have hΩ_lt : omegaReal φ w p (upperEigenvalue φ w μ₂ p) <
      omegaReal φ w p (upperEigenvalue φ w μ₁ p) := by
    have h1 : omegaReal φ w p (upperEigenvalue φ w μ₁ p) = μ₁⁻¹ :=
      eq_inv_of_mul_eq_one_right hdet₁.symm
    have h2 : omegaReal φ w p (upperEigenvalue φ w μ₂ p) = μ₂⁻¹ :=
      eq_inv_of_mul_eq_one_right hdet₂.symm
    rw [h1, h2]
    exact inv_strictAnti₀ hμ₁_pos hlt
  by_contra hle
  push Not at hle
  rcases hle.eq_or_lt with heq | hgt
  · rw [heq] at hΩ_lt
    exact lt_irrefl _ hΩ_lt
  · have := omegaReal_strictAntiOn_Ioi hφ_cont hw_cont ⟨q₁, hq₁⟩ hE₂_gt hE₁_gt hgt
    exact lt_asymm this hΩ_lt

/-! ### Joint real-analyticity of $E(\mu, p)$ and vector-valued $L^2(\mathbb{T}^3)$ analyticity -/

private lemma torusCoverE_extChartAt (p : Torus3) :
    torusCoverE (euclidToFin3.symm (extChartAt torusModel p p)) = p := by
  ext i
  rw [torusCoverE_apply, euclidToFin3_symm_apply]
  change ((extChartAt torusModel p p i : ℝ) : AddCircle (2 * Real.pi)) = p i
  rw [TauCeti.extChartAt_pi_apply]
  exact AddCircle.coe_extChartAt_self (p i)

private lemma contMDiffAt_prod_torusModel_of_analyticAt {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : ℝ × Torus3 → F} {μ : ℝ} {p : Torus3}
    (hg : AnalyticAt ℝ (fun μu : ℝ × E3 ↦ g (μu.1, torusCoverE μu.2))
      (μ, euclidToFin3.symm (extChartAt torusModel p p))) :
    ContMDiffAt (𝓘(ℝ).prod torusModel) 𝓘(ℝ, F) ω g (μ, p) := by
  let u₀ : E3 := euclidToFin3.symm (extChartAt torusModel p p)
  have hu₀_cov : torusCoverE u₀ = p := torusCoverE_extChartAt p
  let lift : Torus3 → E3 := fun q ↦ euclidToFin3.symm (extChartAt torusModel p q)
  have hlift_p : lift p = u₀ := rfl
  have hlift_cm : ContMDiffAt torusModel 𝓘(ℝ, E3) ω lift p := by
    have hlin : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, E3) ω (euclidToFin3.symm : (Fin 3 → ℝ) →L[ℝ] E3) :=
      (euclidToFin3.symm : (Fin 3 → ℝ) →L[ℝ] E3).contDiff.contMDiff
    exact (hlin _).comp p (contMDiffAt_extChartAt (I := torusModel) (x := p))
  have hpair_cm : ContMDiffAt (𝓘(ℝ).prod torusModel) 𝓘(ℝ, ℝ × E3) ω
      (fun μq : ℝ × Torus3 ↦ (μq.1, lift μq.2)) (μ, p) := by
    rw [contMDiffAt_prod_module_iff]
    have h1 : ContMDiffAt (𝓘(ℝ).prod torusModel) 𝓘(ℝ) ω Prod.fst (μ, p) := contMDiffAt_fst
    have h2 : ContMDiffAt (𝓘(ℝ).prod torusModel) 𝓘(ℝ, E3) ω (lift ∘ Prod.snd) (μ, p) :=
      hlift_cm.comp (μ, p) contMDiffAt_snd
    exact ⟨h1, h2⟩
  have hg_cm : ContMDiffAt 𝓘(ℝ, ℝ × E3) 𝓘(ℝ, F) ω
      (fun μu : ℝ × E3 ↦ g (μu.1, torusCoverE μu.2)) (μ, u₀) :=
    TauCeti.contMDiffAt_modelSpace_omega_iff_analyticAt.mpr hg
  have hcomp := hg_cm.comp_of_eq hpair_cm rfl
  have hcov_near : ∀ᶠ q : Torus3 in 𝓝 p, torusCoverE (lift q) = q := by
    have htarget : ∀ i : Fin 3, ∀ᶠ q : Torus3 in 𝓝 p,
        extChartAt torusModel p q i ∈ (extChartAt 𝓘(ℝ) (p i)).target := fun i ↦
      ((continuous_apply i).continuousAt.comp
        (continuousAt_extChartAt (I := torusModel) p)).eventually
        ((isOpen_extChartAt_target (p i)).mem_nhds (by simp))
    have htarget_all : ∀ᶠ q : Torus3 in 𝓝 p,
        ∀ i : Fin 3, extChartAt torusModel p q i ∈ (extChartAt 𝓘(ℝ) (p i)).target :=
      Filter.eventually_all.mpr htarget
    filter_upwards [htarget_all, extChartAt_source_mem_nhds (I := torusModel) p]
      with q hqt hqs
    have hsymm : (extChartAt torusModel p).symm (extChartAt torusModel p q) =
        torusCoverE (lift q) := by
      rw [TauCeti.extChartAt_pi]
      ext i
      rw [torusCoverE_apply]
      dsimp [lift]
      rw [euclidToFin3_symm_apply]
      exact AddCircle.extChartAt_symm_apply (p i) (hqt i)
    rw [← hsymm, (extChartAt torusModel p).left_inv hqs]
  have hev : (fun μq : ℝ × Torus3 ↦ g (μq.1, torusCoverE (lift μq.2))) =ᶠ[𝓝 (μ, p)] g := by
    filter_upwards [continuousAt_snd.tendsto.eventually hcov_near] with μq hq
    rw [hq]
  exact hcomp.congr_of_eventuallyEq hev.symm

/-- Joint real-analyticity of $(\mu, p) \mapsto E(\mu, p)$ at every $(\mu, p)$ with
$\mu(p) < \mu$ and $p$ having a unique non-degenerate maximum of $w_p$. -/
theorem contMDiffAt_upperEigenvalue_of_max {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0)
    {μ : ℝ} (hμ : couplingThreshold φ w p < μ) :
    ContMDiffAt (𝓘(ℝ).prod torusModel) 𝓘(ℝ) ω
      (fun μp : ℝ × Torus3 ↦ upperEigenvalue φ w μp.1 μp.2) (μ, p) := by
  have hH_orig := hH
  obtain ⟨hφ_an, ⟨q₁, hq₁⟩, hw_an, -, -⟩ := hypothesis1_iff.mp hH
  obtain ⟨hφ_cont, hw_cont⟩ := continuous_form_and_slice_mt hH_orig p
  have hμp_pos := couplingThreshold_pos_of_max hH_orig hmax_p hhess_p
  have hμ_pos : 0 < μ := hμp_pos.trans hμ
  obtain ⟨hE_gt, hdetE, -⟩ := upperEigenvalue_spec_of_max hH_orig hmax_p hhess_p hμ
  let u₀ : E3 := euclidToFin3.symm (extChartAt torusModel p p)
  have hu₀_cov : torusCoverE u₀ = p := torusCoverE_extChartAt p
  let E₀ : ℝ := upperEigenvalue φ w μ p
  let F : (ℝ × E3) × ℝ → ℝ :=
    fun μuz ↦ fredholmDetReal φ w μuz.1.1 (torusCoverE μuz.1.2) μuz.2
  have hF_an : AnalyticAt ℝ F ((μ, u₀), E₀) := by
    have hdet_cm : ContMDiffAt (𝓘(ℝ).prod (torusModel.prod 𝓘(ℝ))) 𝓘(ℝ) ω
        (fun μpx : ℝ × Torus3 × ℝ ↦ fredholmDetReal φ w μpx.1 μpx.2.1 μpx.2.2) (μ, p, E₀) :=
      contMDiffAt_fredholmDetReal_of_gt_spectralMax hφ_an hw_an μ hE_gt
    have hmap_cm : ContMDiffAt 𝓘(ℝ, (ℝ × E3) × ℝ) (𝓘(ℝ).prod (torusModel.prod 𝓘(ℝ))) ω
        (fun μuz : (ℝ × E3) × ℝ ↦ (μuz.1.1, torusCoverE μuz.1.2, μuz.2)) ((μ, u₀), E₀) := by
      have hf1 : ContMDiffAt 𝓘(ℝ, (ℝ × E3) × ℝ) 𝓘(ℝ) ω (fun μuz : (ℝ × E3) × ℝ ↦ μuz.1.1)
          ((μ, u₀), E₀) :=
        (contDiff_fst.comp contDiff_fst).contMDiff.contMDiffAt
      have hf2 : ContMDiffAt 𝓘(ℝ, (ℝ × E3) × ℝ) torusModel ω
          (fun μuz : (ℝ × E3) × ℝ ↦ torusCoverE μuz.1.2) ((μ, u₀), E₀) :=
        ((contMDiff_torusCoverE ω).comp (contDiff_snd.comp contDiff_fst).contMDiff).contMDiffAt
      have hf3 : ContMDiffAt 𝓘(ℝ, (ℝ × E3) × ℝ) 𝓘(ℝ) ω (fun μuz : (ℝ × E3) × ℝ ↦ μuz.2)
          ((μ, u₀), E₀) :=
        contDiff_snd.contMDiff.contMDiffAt
      exact hf1.prodMk (hf2.prodMk hf3)
    have hF_cm : ContMDiffAt 𝓘(ℝ, (ℝ × E3) × ℝ) 𝓘(ℝ) ω F ((μ, u₀), E₀) :=
      hdet_cm.comp_of_eq hmap_cm (by simp [hu₀_cov])
    exact TauCeti.contMDiffAt_modelSpace_omega_iff_analyticAt.mp hF_cm
  have hF_zero : F ((μ, u₀), E₀) = 0 := by
    dsimp only [F, E₀]
    rw [hu₀_cov]
    exact hdetE
  have hF_deriv : deriv (fun z ↦ F ((μ, u₀), z)) E₀ ≠ 0 := by
    have hfun : (fun z ↦ F ((μ, u₀), z)) = fredholmDetReal φ w μ p := by
      ext z
      simp [F, hu₀_cov]
    rw [hfun]
    exact (deriv_fredholmDetReal_pos_of_gt_spectralMax hφ_cont hw_cont ⟨q₁, hq₁⟩ hμ_pos hE_gt).ne'
  obtain ⟨g, hg_an, hg₀, hg_zero, -⟩ :=
    hF_an.exists_analyticAt_eventually_eq_zero_iff hF_zero hF_deriv
  have hgt_near : ∀ᶠ μu : ℝ × E3 in 𝓝 (μ, u₀),
      spectralMax w (torusCoverE μu.2) < g μu := by
    have hcont : ContinuousAt (fun μu : ℝ × E3 ↦ g μu - spectralMax w (torusCoverE μu.2))
        (μ, u₀) :=
      hg_an.continuousAt.sub
        (((continuous_spectralMax hw_an.continuous).comp continuous_torusCoverE).continuousAt.comp
          continuousAt_snd)
    have h0 : 0 < g (μ, u₀) - spectralMax w (torusCoverE u₀) := by
      rw [hg₀, hu₀_cov]
      exact sub_pos.mpr hE_gt
    exact (hcont.eventually (isOpen_Ioi.mem_nhds h0)).mono fun μu h ↦ sub_pos.mp h
  have hpos_near : ∀ᶠ μu : ℝ × E3 in 𝓝 (μ, u₀), 0 < μu.1 :=
    continuousAt_fst.eventually (isOpen_Ioi.mem_nhds hμ_pos)
  have heq_near : (fun μu : ℝ × E3 ↦ upperEigenvalue φ w μu.1 (torusCoverE μu.2)) =ᶠ[𝓝 (μ, u₀)]
      g := by
    filter_upwards [hg_zero, hgt_near, hpos_near] with μu hzero hgt hpos
    have hw_slice : Continuous (dispersionSlice w (torusCoverE μu.2)) := by
      rw [dispersionSlice_def]
      exact hw_an.continuous.comp (continuous_const.prodMk continuous_id)
    exact upperEigenvalue_eq_of_fredholmDetReal_eq_zero hφ_cont hw_slice ⟨q₁, hq₁⟩ hpos hgt hzero
  exact contMDiffAt_prod_torusModel_of_analyticAt (hg_an.congr heq_near.symm)

/-- Real-analyticity of $\mu \mapsto E(\mu, p)$ on $(\mu(p), +\infty)$. -/
theorem analyticOnNhd_upperEigenvalue_coupling_of_max {φ : Torus3 → ℝ}
    {w : Torus3 × Torus3 → ℝ} {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0) :
    AnalyticOnNhd ℝ (fun μ ↦ upperEigenvalue φ w μ p) (Set.Ioi (couplingThreshold φ w p)) := by
  intro μ hμ
  have hpair : ContMDiffAt 𝓘(ℝ) (𝓘(ℝ).prod torusModel) ω (fun μ' : ℝ ↦ (μ', p)) μ :=
    contMDiffAt_id.prodMk (contMDiffAt_const (c := p))
  have hcm : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ω (fun μ' ↦ upperEigenvalue φ w μ' p) μ :=
    (contMDiffAt_upperEigenvalue_of_max hH hmax_p hhess_p hμ).comp_of_eq hpair rfl
  exact TauCeti.contMDiffAt_modelSpace_omega_iff_analyticAt.mp hcm

/-- Real-analyticity of $p \mapsto E(\mu, p)$ on the open locus
$\{p \in U_\delta(p_0) \mid \mu(p) < \mu\}$. -/
theorem contMDiffOn_upperEigenvalue_momentum_of_branch {φ : Torus3 → ℝ}
    {w : Torus3 × Torus3 → ℝ} {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {δ : ℝ}
    (hbranch : ∀ p ∈ Metric.ball p₀ δ,
      (∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p)) ∧
      (∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
        TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0))
    (μ : ℝ) :
    ContMDiffOn torusModel 𝓘(ℝ) ω (fun p ↦ upperEigenvalue φ w μ p)
      {p ∈ Metric.ball p₀ δ | couplingThreshold φ w p < μ} := by
  rintro p ⟨hp, hμ⟩
  have hpair : ContMDiffAt torusModel (𝓘(ℝ).prod torusModel) ω (fun p' : Torus3 ↦ (μ, p')) p :=
    (contMDiffAt_const (c := μ)).prodMk contMDiffAt_id
  have hcm : ContMDiffAt torusModel 𝓘(ℝ) ω (fun p' ↦ upperEigenvalue φ w μ p') p :=
    (contMDiffAt_upperEigenvalue_of_max hH (hbranch p hp).1 (hbranch p hp).2 hμ).comp_of_eq
      hpair rfl
  exact hcm.contMDiffWithinAt

private abbrev TorusBoxL2 : Type :=
  ↥(Set.Icc (fun _ : Fin 3 ↦ -Real.pi) (fun _ : Fin 3 ↦ Real.pi))

private local instance instCompactSpaceTorusBoxL2 : CompactSpace TorusBoxL2 :=
  isCompact_iff_compactSpace.mp isCompact_Icc

private def torusBoxMeasureL2 : Measure TorusBoxL2 :=
  (volume : Measure (Fin 3 → ℝ)).comap Subtype.val

private local instance instIsFiniteMeasureTorusBoxMeasureL2 :
    IsFiniteMeasure torusBoxMeasureL2 := by
  refine ⟨?_⟩
  rw [torusBoxMeasureL2,
    MeasurableEmbedding.comap_apply (MeasurableEmbedding.subtype_coe measurableSet_Icc),
    Set.image_univ, Subtype.range_coe_subtype]
  exact isCompact_Icc.measure_lt_top

private def torusToBox (q : Torus3) : TorusBoxL2 :=
  ⟨fun i ↦ (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) (q i) : ℝ), ⟨fun i ↦ by
    have h2 := (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) (q i)).2
    exact h2.1.le, fun i ↦ by
    have h2 := (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) (q i)).2
    exact le_trans h2.2 (by linarith)⟩⟩

private lemma torusCover_torusToBox (q : Torus3) : torusCover (torusToBox q).1 = q := by
  ext i
  rw [torusCover_apply]
  exact AddCircle.coe_equivIoc

private lemma measurePreserving_torusToBox :
    MeasurePreserving torusToBox (volume : Measure Torus3) torusBoxMeasureL2 := by
  have hmeas : Measurable torusToBox := by
    have hmeas_fun : Measurable
        (fun (q : Torus3) (i : Fin 3) ↦
          (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) (q i) : ℝ)) :=
      Measurable.of_eval fun i ↦
        measurable_subtype_coe.comp
          ((AddCircle.measurableEquivIoc (2 * Real.pi) (-Real.pi)).measurable.comp
            (measurable_pi_apply i))
    exact hmeas_fun.subtype_mk
  refine ⟨hmeas, ?_⟩
  ext s hs
  let IccSet : Set (Fin 3 → ℝ) :=
    Set.Icc (fun _ : Fin 3 ↦ -Real.pi) (fun _ : Fin 3 ↦ Real.pi)
  let IocSet : Set (Fin 3 → ℝ) :=
    Set.univ.pi fun _ : Fin 3 ↦ Set.Ioc (-Real.pi) Real.pi
  have hIoc_sub : IocSet ⊆ IccSet := by
    intro t ht
    exact ⟨fun i ↦ (ht i (Set.mem_univ i)).1.le, fun i ↦ (ht i (Set.mem_univ i)).2⟩
  have hrestrict : (volume : Measure (Fin 3 → ℝ)).restrict IccSet =
      (volume : Measure (Fin 3 → ℝ)).restrict IocSet := by
    dsimp only [IccSet, IocSet]
    rw [← Set.pi_univ_Icc,
      (MeasureTheory.volume_pi : (volume : Measure (Fin 3 → ℝ)) = Measure.pi fun _ ↦ volume),
      Measure.restrict_pi_pi, Measure.restrict_pi_pi]
    congr 1
    funext i
    exact (Measure.restrict_congr_set Ioc_ae_eq_Icc).symm
  have hpre_eq : (torusCover ⁻¹' (torusToBox ⁻¹' s)) ∩ IocSet =
      (Subtype.val '' s) ∩ IocSet := by
    ext t
    constructor
    · rintro ⟨ht_pre, ht_ioc⟩
      refine ⟨⟨⟨t, hIoc_sub ht_ioc⟩, ?_, rfl⟩, ht_ioc⟩
      have hcov : torusToBox (torusCover t) = ⟨t, hIoc_sub ht_ioc⟩ := by
        apply Subtype.ext
        ext i
        dsimp [torusToBox]
        rw [torusCover_apply]
        have hmem : t i ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
          simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using ht_ioc i (Set.mem_univ i)
        exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq hmem)
      simpa [Set.mem_preimage, hcov] using ht_pre
    · rintro ⟨⟨x, hx, rfl⟩, hx_ioc⟩
      refine ⟨?_, hx_ioc⟩
      have hcov : torusToBox (torusCover x.1) = x := by
        apply Subtype.ext
        ext i
        dsimp [torusToBox]
        rw [torusCover_apply]
        have hmem : x.1 i ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
          simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using hx_ioc i (Set.mem_univ i)
        exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq hmem)
      simpa [Set.mem_preimage, hcov] using hx
  have hmeas_pre : MeasurableSet (torusCover ⁻¹' (torusToBox ⁻¹' s)) :=
    (measurePreserving_torusCover_Icc.measurable) (hmeas hs)
  have hmeas_img : MeasurableSet (Subtype.val '' s) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs
  rw [Measure.map_apply hmeas hs]
  calc (volume : Measure Torus3) (torusToBox ⁻¹' s)
      = ((volume : Measure (Fin 3 → ℝ)).restrict IccSet) (torusCover ⁻¹' (torusToBox ⁻¹' s)) := by
          conv_lhs => rw [← measurePreserving_torusCover_Icc.map_eq]
          rw [Measure.map_apply measurePreserving_torusCover_Icc.measurable (hmeas hs)]
    _ = ((volume : Measure (Fin 3 → ℝ)).restrict IocSet) (torusCover ⁻¹' (torusToBox ⁻¹' s)) := by
          rw [hrestrict]
    _ = volume ((torusCover ⁻¹' (torusToBox ⁻¹' s)) ∩ IocSet) := by
          rw [Measure.restrict_apply hmeas_pre]
    _ = volume ((Subtype.val '' s) ∩ IocSet) := by rw [hpre_eq]
    _ = ((volume : Measure (Fin 3 → ℝ)).restrict IocSet) (Subtype.val '' s) := by
          rw [Measure.restrict_apply hmeas_img]
    _ = ((volume : Measure (Fin 3 → ℝ)).restrict IccSet) (Subtype.val '' s) := by
          rw [← hrestrict]
    _ = volume ((Subtype.val '' s) ∩ IccSet) := by
          rw [Measure.restrict_apply hmeas_img]
    _ = volume (Subtype.val '' s) := by
          congr 1
          exact Set.inter_eq_left.mpr fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.2
    _ = torusBoxMeasureL2 s := by
          rw [torusBoxMeasureL2,
            MeasurableEmbedding.comap_apply (MeasurableEmbedding.subtype_coe measurableSet_Icc)]

private def sumElimCLML2 : (Fin 3 → ℂ) × (Fin 3 → ℂ) →L[ℂ] (Fin 3 ⊕ Fin 3 → ℂ) where
  toFun p := Sum.elim p.1 p.2
  map_add' p q := by ext k; cases k <;> rfl
  map_smul' c p := by ext k; cases k <;> rfl
  cont := continuous_pi fun k ↦ by
    cases k with
    | inl i => exact (continuous_apply i).comp continuous_fst
    | inr i => exact (continuous_apply i).comp continuous_snd

private lemma analyticAt_eigenfunctionLp_raw {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    (hφ : ContMDiff torusModel 𝓘(ℝ) ω φ)
    (hw : ContMDiff (torusModel.prod torusModel) 𝓘(ℝ) ω w)
    {μ₀ : ℝ} {u₀ : E3} {E₀ : ℝ} (hE₀ : spectralMax w (torusCoverE u₀) < E₀) (C : ℂ) :
    AnalyticAt ℝ (fun μuE : (ℝ × E3) × ℝ ↦
      eigenfunctionLp φ w μuE.1.1 (torusCoverE μuE.1.2) (μuE.2 : ℂ) C) ((μ₀, u₀), E₀) := by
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
  let G : (ℂ × (Fin 3 → ℂ) × ℂ) × (Fin 3 → ℂ) → ℂ :=
    fun arg ↦ (C * arg.1.1 * ΦC arg.2) / (arg.1.2.2 - WC (sumElimCLML2 (arg.1.2.1, arg.2)))
  let inc : TorusBoxL2 → Fin 3 → ℂ := fun v i ↦ (v.1 i : ℂ)
  have hinc_cont : Continuous inc :=
    continuous_pi fun i ↦
      Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_subtype_val)
  let a : ℂ × (Fin 3 → ℂ) × ℂ := ((μ₀ : ℂ), fun i ↦ (u₀ i : ℂ), (E₀ : ℂ))
  have hG_an : ∀ v : TorusBoxL2, AnalyticAt ℂ G (a, inc v) := by
    intro v
    have hΦ_at : AnalyticAt ℂ (fun arg : (ℂ × (Fin 3 → ℂ) × ℂ) × (Fin 3 → ℂ) ↦ ΦC arg.2)
        (a, inc v) := by
      have hv_mem : inc v ∈ Wφ := (hWφ_real v.1).mpr (Set.mem_univ _)
      exact (hΦC (inc v) hv_mem).comp (x := (a, inc v)) analyticAt_snd
    have hμ_at : AnalyticAt ℂ (fun arg : (ℂ × (Fin 3 → ℂ) × ℂ) × (Fin 3 → ℂ) ↦ arg.1.1)
        (a, inc v) :=
      analyticAt_fst.comp analyticAt_fst
    have hu_at : AnalyticAt ℂ (fun arg : (ℂ × (Fin 3 → ℂ) × ℂ) × (Fin 3 → ℂ) ↦ arg.1.2.1)
        (a, inc v) :=
      analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)
    have hE_at : AnalyticAt ℂ (fun arg : (ℂ × (Fin 3 → ℂ) × ℂ) × (Fin 3 → ℂ) ↦ arg.1.2.2)
        (a, inc v) :=
      analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)
    have hW_at : AnalyticAt ℂ
        (fun arg : (ℂ × (Fin 3 → ℂ) × ℂ) × (Fin 3 → ℂ) ↦ WC (sumElimCLML2 (arg.1.2.1, arg.2)))
        (a, inc v) := by
      have hv_mem : sumElimCLML2 (a.2.1, inc v) ∈ Ww := by
        have hsum : sumElimCLML2 (a.2.1, inc v) =
            fun k ↦ ((Sum.elim (euclidToFin3 u₀) v.1 k : ℝ) : ℂ) := by
          ext k
          cases k with
          | inl i => simp [sumElimCLML2, a]
          | inr i => simp [sumElimCLML2, inc]
        rw [hsum]
        exact (hWw_real _).mpr (Set.mem_univ _)
      have harg_an : AnalyticAt ℂ
          (fun arg : (ℂ × (Fin 3 → ℂ) × ℂ) × (Fin 3 → ℂ) ↦ sumElimCLML2 (arg.1.2.1, arg.2))
          (a, inc v) :=
        (sumElimCLML2.analyticAt (a.2.1, inc v)).comp (x := (a, inc v)) (hu_at.prod analyticAt_snd)
      exact (hWC _ hv_mem).comp (x := (a, inc v)) harg_an
    have hden_ne : a.2.2 - WC (sumElimCLML2 (a.2.1, inc v)) ≠ 0 := by
      have hsum : sumElimCLML2 (a.2.1, inc v) =
          fun k ↦ ((Sum.elim (euclidToFin3 u₀) v.1 k : ℝ) : ℂ) := by
        ext k
        cases k with
        | inl i => simp [sumElimCLML2, a]
        | inr i => simp [sumElimCLML2, inc]
      rw [hsum, hWC_real _ (Set.mem_univ _)]
      have hval : wL (Sum.elim (euclidToFin3 u₀) v.1) = w (torusCoverE u₀, torusCover v.1) := by
        dsimp only [wL]
        rw [torusCoverE_def]
        rfl
      rw [hval]
      have hw_slice : Continuous (dispersionSlice w (torusCoverE u₀)) := by
        rw [dispersionSlice_def]
        exact hw.continuous.comp (continuous_const.prodMk continuous_id)
      have hle : w (torusCoverE u₀, torusCover v.1) ≤ spectralMax w (torusCoverE u₀) :=
        (spectralMin_le_and_le_spectralMax_of_continuous hw_slice).2.2 _ |>.2
      dsimp [a]
      exact_mod_cast (sub_pos.mpr (hle.trans_lt hE₀)).ne'
    exact ((analyticAt_const.mul hμ_at).mul hΦ_at).div (hE_at.sub hW_at) hden_ne
  have hmkD_an : AnalyticAt ℂ
      (fun uz : ℂ × (Fin 3 → ℂ) × ℂ ↦ ContinuousMap.mkD (fun v : TorusBoxL2 ↦ G (uz, inc v)) 0)
      a :=
    TauCeti.analyticAt_mkD_of_analyticAt hinc_cont hG_an
  let toLpCLM : C(TorusBoxL2, ℂ) →L[ℂ] Lp ℂ 2 torusBoxMeasureL2 :=
    ContinuousMap.toLp 2 torusBoxMeasureL2 ℂ
  let compCLM : Lp ℂ 2 torusBoxMeasureL2 →L[ℂ] TorusL2 :=
    (Lp.compMeasurePreservingₗᵢ ℂ torusToBox measurePreserving_torusToBox).toContinuousLinearMap
  have hL2_C : AnalyticAt ℂ
      (fun uz : ℂ × (Fin 3 → ℂ) × ℂ ↦
        compCLM (toLpCLM (ContinuousMap.mkD (fun v : TorusBoxL2 ↦ G (uz, inc v)) 0))) a :=
    (compCLM.analyticAt _).comp ((toLpCLM.analyticAt _).comp hmkD_an)
  let realEmbed : (ℝ × E3) × ℝ →L[ℝ] ℂ × (Fin 3 → ℂ) × ℂ :=
    { toFun := fun μuE ↦ ((μuE.1.1 : ℂ), fun i ↦ (μuE.1.2 i : ℂ), (μuE.2 : ℂ))
      map_add' := fun x y ↦ by ext <;> simp
      map_smul' := fun c x ↦ by ext <;> simp
      cont := (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_pi fun i ↦ Complex.continuous_ofReal.comp
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
            (continuous_snd.comp continuous_fst))).prodMk
          (Complex.continuous_ofReal.comp continuous_snd)) }
  have hreal_an : AnalyticAt ℝ
      (fun μuE : (ℝ × E3) × ℝ ↦
        compCLM (toLpCLM (ContinuousMap.mkD (fun v : TorusBoxL2 ↦ G (realEmbed μuE, inc v)) 0)))
      ((μ₀, u₀), E₀) :=
    ((hL2_C.restrictScalars (𝕜 := ℝ)).comp_of_eq (realEmbed.analyticAt ((μ₀, u₀), E₀)) rfl)
  have hgt_near : ∀ᶠ μuE : (ℝ × E3) × ℝ in 𝓝 ((μ₀, u₀), E₀),
      spectralMax w (torusCoverE μuE.1.2) < μuE.2 := by
    have hcont : ContinuousAt (fun μuE : (ℝ × E3) × ℝ ↦
        μuE.2 - spectralMax w (torusCoverE μuE.1.2)) ((μ₀, u₀), E₀) :=
      continuousAt_snd.sub
        (((continuous_spectralMax hw.continuous).comp continuous_torusCoverE).continuousAt.comp
          continuousAt_fst.snd)
    exact (hcont.eventually (isOpen_Ioi.mem_nhds (sub_pos.mpr hE₀))).mono fun _ h ↦ sub_pos.mp h
  have heq_near :
      (fun μuE : (ℝ × E3) × ℝ ↦
        compCLM (toLpCLM (ContinuousMap.mkD (fun v : TorusBoxL2 ↦ G (realEmbed μuE, inc v)) 0)))
      =ᶠ[𝓝 ((μ₀, u₀), E₀)]
      (fun μuE : (ℝ × E3) × ℝ ↦
        eigenfunctionLp φ w μuE.1.1 (torusCoverE μuE.1.2) (μuE.2 : ℂ) C) := by
    filter_upwards [hgt_near] with μuE hE_gt
    have hw_slice : Continuous (dispersionSlice w (torusCoverE μuE.1.2)) := by
      rw [dispersionSlice_def]
      exact hw.continuous.comp (continuous_const.prodMk continuous_id)
    have hval : ∀ v : TorusBoxL2,
        G (realEmbed μuE, inc v) =
          eigenfunctionProfile φ w μuE.1.1 (torusCoverE μuE.1.2) (μuE.2 : ℂ) C
            (torusCover v.1) := fun v ↦ by
      have hsum : sumElimCLML2 ((realEmbed μuE).2.1, inc v) =
          fun k ↦ ((Sum.elim (euclidToFin3 μuE.1.2) v.1 k : ℝ) : ℂ) := by
        ext k
        cases k with
        | inl i => simp [sumElimCLML2, realEmbed]
        | inr i => simp [sumElimCLML2, inc]
      have hW_eq : WC (sumElimCLML2 ((realEmbed μuE).2.1, inc v)) =
          (w (torusCoverE μuE.1.2, torusCover v.1) : ℂ) := by
        rw [hsum, hWC_real _ (Set.mem_univ _)]
        dsimp only [wL]
        rw [torusCoverE_def]
        rfl
      have hΦ_eq : ΦC (inc v) = (φ (torusCover v.1) : ℂ) := hΦC_real v.1 (Set.mem_univ _)
      dsimp only [G, realEmbed]
      rw [hΦ_eq, hW_eq, eigenfunctionProfile_apply]
      rfl
    have hden_ne : ∀ v : TorusBoxL2,
        (μuE.2 : ℂ) - (w (torusCoverE μuE.1.2, torusCover v.1) : ℂ) ≠ 0 := fun v ↦ by
      have hle := (spectralMin_le_and_le_spectralMax_of_continuous hw_slice).2.2
        (torusCover v.1) |>.2
      exact_mod_cast (sub_pos.mpr (hle.trans_lt hE_gt)).ne'
    have hcov_cont : Continuous (fun v : TorusBoxL2 ↦ torusCover v.1) :=
      (contMDiff_torusCover 0).continuous.comp continuous_subtype_val
    have hcont_v : Continuous (fun v : TorusBoxL2 ↦ G (realEmbed μuE, inc v)) := by
      simp_rw [hval, eigenfunctionProfile_apply]
      exact (continuous_const.mul (Complex.continuous_ofReal.comp
        (hφ.continuous.comp hcov_cont))).div
        (continuous_const.sub (Complex.continuous_ofReal.comp
          (hw.continuous.comp (continuous_const.prodMk hcov_cont)))) hden_ne
    let fbox : C(TorusBoxL2, ℂ) := ⟨fun v : TorusBoxL2 ↦ G (realEmbed μuE, inc v), hcont_v⟩
    rw [ContinuousMap.mkD_of_continuous hcont_v]
    apply Lp.ext
    have h1 : (compCLM (toLpCLM fbox) : Torus3 → ℂ) =ᵐ[volume]
        (toLpCLM fbox : TorusBoxL2 → ℂ) ∘ torusToBox := by
      simpa [compCLM] using Lp.coeFn_compMeasurePreserving (toLpCLM fbox)
        measurePreserving_torusToBox
    have h2 : (toLpCLM fbox : TorusBoxL2 → ℂ) ∘ torusToBox =ᵐ[volume] fbox ∘ torusToBox :=
      measurePreserving_torusToBox.quasiMeasurePreserving.ae
        (ContinuousMap.coeFn_toLp torusBoxMeasureL2 fbox)
    have h3 : ∀ q : Torus3,
        fbox (torusToBox q) =
          eigenfunctionProfile φ w μuE.1.1 (torusCoverE μuE.1.2) (μuE.2 : ℂ) C q := fun q ↦ by
      change G (realEmbed μuE, inc (torusToBox q)) = _
      rw [hval, torusCover_torusToBox]
    have hz := ofReal_notMem_essentialSpectrum_of_gt_spectralMax
      (φ := φ) (μ := μuE.1.1) hw_slice hE_gt
    have h4 := eigenfunctionLp_coeFn_of_continuous hφ.continuous hw_slice hz C (μ := μuE.1.1)
    filter_upwards [h1, h2, h4] with q hq1 hq2 hq4
    rw [hq1, hq2, Function.comp_apply, h3, hq4]
  exact hreal_an.congr heq_near

/-- Joint vector-valued real-analyticity of
$(\mu, p) \mapsto \Psi(\mu; p, \cdot, E(\mu, p)) \in L^2(\mathbb{T}^3)$ at every $(\mu, p)$ with
$\mu(p) < \mu$ and $p$ having a unique non-degenerate maximum of $w_p$. -/
theorem contMDiffAt_eigenfunctionLp_of_max {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0)
    {μ : ℝ} (hμ : couplingThreshold φ w p < μ) (C : ℂ) :
    ContMDiffAt (𝓘(ℝ).prod torusModel) 𝓘(ℝ, TorusL2) ω
      (fun μp : ℝ × Torus3 ↦
        eigenfunctionLp φ w μp.1 μp.2 (upperEigenvalue φ w μp.1 μp.2 : ℂ) C) (μ, p) := by
  have hH_orig := hH
  obtain ⟨hφ_an, -, hw_an, -, -⟩ := hypothesis1_iff.mp hH
  let u₀ : E3 := euclidToFin3.symm (extChartAt torusModel p p)
  have hu₀_cov : torusCoverE u₀ = p := torusCoverE_extChartAt p
  have hE_gt : spectralMax w (torusCoverE u₀) < upperEigenvalue φ w μ p := by
    rw [hu₀_cov]
    exact (upperEigenvalue_spec_of_max hH_orig hmax_p hhess_p hμ).1
  have hE_cm : ContMDiffAt (𝓘(ℝ).prod torusModel) 𝓘(ℝ) ω
      (fun μp : ℝ × Torus3 ↦ upperEigenvalue φ w μp.1 μp.2) (μ, p) :=
    contMDiffAt_upperEigenvalue_of_max hH_orig hmax_p hhess_p hμ
  have hE_an : AnalyticAt ℝ
      (fun μu : ℝ × E3 ↦ upperEigenvalue φ w μu.1 (torusCoverE μu.2)) (μ, u₀) := by
    have hcov_cm : ContMDiffAt 𝓘(ℝ, ℝ × E3) (𝓘(ℝ).prod torusModel) ω
        (fun μu : ℝ × E3 ↦ (μu.1, torusCoverE μu.2)) (μ, u₀) :=
      contDiff_fst.contMDiff.contMDiffAt.prodMk
        ((contMDiff_torusCoverE ω).comp contDiff_snd.contMDiff).contMDiffAt
    exact TauCeti.contMDiffAt_modelSpace_omega_iff_analyticAt.mp
      (hE_cm.comp_of_eq hcov_cm (by simp [hu₀_cov]))
  have hraw := analyticAt_eigenfunctionLp_raw hφ_an hw_an hE_gt C (μ₀ := μ)
  have hpair : AnalyticAt ℝ
      (fun μu : ℝ × E3 ↦ (μu, upperEigenvalue φ w μu.1 (torusCoverE μu.2))) (μ, u₀) :=
    analyticAt_id.prod hE_an
  have hcomp := hraw.comp_of_eq hpair (by simp [hu₀_cov])
  exact contMDiffAt_prod_torusModel_of_analyticAt hcomp

/-- Vector-valued $L^2(\mathbb{T}^3)$ real-analyticity of
$\mu \mapsto \Psi(\mu; p, \cdot, E(\mu, p))$ on $(\mu(p), +\infty)$. -/
theorem analyticOnNhd_eigenfunctionLp_coupling_of_max {φ : Torus3 → ℝ}
    {w : Torus3 × Torus3 → ℝ} {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0)
    (C : ℂ) :
    AnalyticOnNhd ℝ
      (fun μ ↦ eigenfunctionLp φ w μ p (upperEigenvalue φ w μ p : ℂ) C)
      (Set.Ioi (couplingThreshold φ w p)) := by
  intro μ hμ
  have hpair : ContMDiffAt 𝓘(ℝ) (𝓘(ℝ).prod torusModel) ω (fun μ' : ℝ ↦ (μ', p)) μ :=
    contMDiffAt_id.prodMk (contMDiffAt_const (c := p))
  have hcm : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, TorusL2) ω
      (fun μ' ↦ eigenfunctionLp φ w μ' p (upperEigenvalue φ w μ' p : ℂ) C) μ :=
    (contMDiffAt_eigenfunctionLp_of_max hH hmax_p hhess_p hμ C).comp_of_eq hpair rfl
  exact TauCeti.contMDiffAt_modelSpace_omega_iff_analyticAt.mp hcm

/-- Vector-valued $L^2(\mathbb{T}^3)$ real-analyticity of
$p \mapsto \Psi(\mu; p, \cdot, E(\mu, p))$ on the open locus
$\{p \in U_\delta(p_0) \mid \mu(p) < \mu\}$. -/
theorem contMDiffOn_eigenfunctionLp_momentum_of_branch {φ : Torus3 → ℝ}
    {w : Torus3 × Torus3 → ℝ} {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {δ : ℝ}
    (hbranch : ∀ p ∈ Metric.ball p₀ δ,
      (∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p)) ∧
      (∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
        TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0))
    (μ : ℝ) (C : ℂ) :
    ContMDiffOn torusModel 𝓘(ℝ, TorusL2) ω
      (fun p ↦ eigenfunctionLp φ w μ p (upperEigenvalue φ w μ p : ℂ) C)
      {p ∈ Metric.ball p₀ δ | couplingThreshold φ w p < μ} := by
  rintro p ⟨hp, hμ⟩
  have hpair : ContMDiffAt torusModel (𝓘(ℝ).prod torusModel) ω (fun p' : Torus3 ↦ (μ, p')) p :=
    (contMDiffAt_const (c := μ)).prodMk contMDiffAt_id
  have hcm : ContMDiffAt torusModel 𝓘(ℝ, TorusL2) ω
      (fun p' ↦ eigenfunctionLp φ w μ p' (upperEigenvalue φ w μ p' : ℂ) C) p :=
    (contMDiffAt_eigenfunctionLp_of_max hH (hbranch p hp).1 (hbranch p hp).2 hμ C).comp_of_eq
      hpair rfl
  exact hcm.contMDiffWithinAt

/-! ### Absence of eigenvalues above $M(p)$ and Remark 1.5 -/

/-- **Theorem 1.6(ii) (sharp half-open range)** (label: `main theorem`): for $\mu > 0$, $H_\mu(p)$
has no eigenvalue in $(M(p), +\infty)$ if and only if $\mu \le \mu(p)$. -/
theorem no_eigenvalue_gt_spectralMax_iff_of_max {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0)
    (μ : ℝ) :
    (¬ ∃ E : ℝ, spectralMax w p < E ∧
      Module.End.HasEigenvalue (friedrichsOperator φ w μ p : Module.End ℂ TorusL2) (E : ℂ)) ↔
      μ ≤ couplingThreshold φ w p := by
  have hiff := existsUnique_eigenvalue_gt_spectralMax_iff_of_max hH hmax_p hhess_p μ
  constructor
  · intro hno
    by_contra hgt
    push Not at hgt
    obtain ⟨E, hE, -⟩ := hiff.mpr hgt
    exact hno ⟨E, hE⟩
  · rintro hle ⟨E, hE, heig⟩
    obtain ⟨hφ_cont, hw_cont⟩ := continuous_form_and_slice_mt hH p
    obtain ⟨-, ⟨q₁, hq₁⟩, -, -, -⟩ := hypothesis1_iff.mp hH
    have hz := ofReal_notMem_essentialSpectrum_of_gt_spectralMax (φ := φ) (μ := μ) hw_cont hE
    have hdet := (hasEigenvalue_iff_fredholmDet_eq_zero hφ_cont hw_cont hz).mp heig
    rw [← ofReal_fredholmDetReal, Complex.ofReal_eq_zero] at hdet
    have hex : ∃! E' : ℝ, spectralMax w p < E' ∧
        Module.End.HasEigenvalue (friedrichsOperator φ w μ p : Module.End ℂ TorusL2) (E' : ℂ) := by
      refine ⟨E, ⟨hE, heig⟩, fun E' ⟨hE', heig'⟩ ↦ ?_⟩
      have hΩ_pos : 0 < omegaReal φ w p E :=
        omegaReal_pos_of_gt_spectralMax hφ_cont hw_cont ⟨q₁, hq₁⟩ hE
      have hmul : μ * omegaReal φ w p E = 1 := by
        rw [fredholmDetReal_def, sub_eq_zero] at hdet
        exact hdet.symm
      have hμ_pos : 0 < μ := by
        by_contra h0
        push Not at h0
        have := mul_nonpos_of_nonpos_of_nonneg h0 hΩ_pos.le
        linarith
      exact ((upperEigenvalue_eq_of_hasEigenvalue hφ_cont hw_cont ⟨q₁, hq₁⟩ hμ_pos hE'
        heig').symm.trans
        (upperEigenvalue_eq_of_hasEigenvalue hφ_cont hw_cont ⟨q₁, hq₁⟩ hμ_pos hE heig))
    exact not_lt_of_ge hle (hiff.mp hex)

/-- For $0 < \mu < \mu(p)$, $H_\mu(p)$ has no eigenvalue in $[M(p), +\infty)$. -/
theorem no_eigenvalue_ge_spectralMax_of_lt_of_max {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0)
    {μ : ℝ} (hμ_lt : μ < couplingThreshold φ w p) :
    ¬ ∃ E : ℝ, spectralMax w p ≤ E ∧
      Module.End.HasEigenvalue (friedrichsOperator φ w μ p : Module.End ℂ TorusL2) (E : ℂ) := by
  rintro ⟨E, hE_ge, heig⟩
  rcases hE_ge.eq_or_lt with hEq | hGt
  · rw [← hEq] at heig
    have hiff : Module.End.HasEigenvalue
        (friedrichsOperator φ w μ p : Module.End ℂ TorusL2) (spectralMax w p : ℂ) ↔
        (φ (canonicalMaxPoint w p) = 0 ∧ μ = couplingThreshold φ w p) :=
      (lemma_leigenvalue_of_max hH hmax_p hhess_p μ).out 1 3
    exact hμ_lt.ne (hiff.mp heig).2
  · exact (no_eigenvalue_gt_spectralMax_iff_of_max hH hmax_p hhess_p μ).mpr hμ_lt.le ⟨E, hGt, heig⟩

/-- **Remark 1.5** (label: `regular point`) at a local non-degenerate maximum `p : Torus3`:
the number of eigenvalues of $H_\mu(p)$ above $M(p)$ is locally constant on the regular coupling
set $\mathbb{G} = (0, +\infty) \setminus \{\mu(p)\}$ (equal to $0$ on $(0, \mu(p))$ and $1$ on
$(\mu(p), +\infty)$). -/
theorem remark_regular_point_of_max {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0) :
    let G : Set ℝ := {μ : ℝ | 0 < μ ∧ IsRegularThreshold φ w μ p}
    let eigCount : ℝ → ℕ∞ := fun μ ↦
      {E : ℝ | spectralMax w p < E ∧
        Module.End.HasEigenvalue
          (friedrichsOperator φ w μ p : Module.End ℂ TorusL2) (E : ℂ)}.encard
    (∀ μ ∈ G, μ < couplingThreshold φ w p → eigCount μ = 0) ∧
      (∀ μ ∈ G, couplingThreshold φ w p < μ → eigCount μ = 1) ∧
      ∀ μ₀ ∈ G, ∃ ε > 0, ∀ μ ∈ Metric.ball μ₀ ε,
        μ ∈ G ∧ eigCount μ = eigCount μ₀ := by
  intro G eigCount
  have hcount_lt : ∀ μ : ℝ, μ ≤ couplingThreshold φ w p → eigCount μ = 0 := by
    intro μ hμ
    have hempty : {E : ℝ | spectralMax w p < E ∧
        Module.End.HasEigenvalue
          (friedrichsOperator φ w μ p : Module.End ℂ TorusL2) (E : ℂ)} = ∅ := by
      ext E
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hE
      exact (no_eigenvalue_gt_spectralMax_iff_of_max hH hmax_p hhess_p μ).mpr hμ ⟨E, hE⟩
    dsimp [eigCount]
    rw [hempty, Set.encard_empty]
  have hcount_gt : ∀ μ : ℝ, couplingThreshold φ w p < μ → eigCount μ = 1 := by
    intro μ hμ
    have hsing : {E : ℝ | spectralMax w p < E ∧
        Module.End.HasEigenvalue
          (friedrichsOperator φ w μ p : Module.End ℂ TorusL2) (E : ℂ)} =
        {upperEigenvalue φ w μ p} := by
      ext E
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hE, heig⟩
        exact (upperEigenvalue_spec_of_max hH hmax_p hhess_p hμ).2.2.2.1 E hE heig
      · rintro rfl
        have hs := upperEigenvalue_spec_of_max hH hmax_p hhess_p hμ
        exact ⟨hs.1, hs.2.2.1⟩
    dsimp [eigCount]
    rw [hsing, Set.encard_singleton]
  refine ⟨fun μ _ hlt ↦ hcount_lt μ hlt.le, fun μ _ hgt ↦ hcount_gt μ hgt, fun μ₀ hμ₀ ↦ ?_⟩
  have hG_eq : G = Set.Ioi 0 \ {couplingThreshold φ w p} :=
    regularThresholdSet_eq_Ioi_sdiff_of_max hH hmax_p hhess_p
  have hμ₀_ne : μ₀ ≠ couplingThreshold φ w p := by
    have : μ₀ ∈ Set.Ioi 0 \ {couplingThreshold φ w p} := hG_eq ▸ hμ₀
    exact this.2
  rcases hμ₀_ne.lt_or_gt with hlt | hgt
  · let ε : ℝ := min μ₀ (couplingThreshold φ w p - μ₀)
    have hε : 0 < ε := lt_min hμ₀.1 (sub_pos.mpr hlt)
    refine ⟨ε, hε, fun μ hμ ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hμ
    have hμ_pos : 0 < μ := by linarith [min_le_left μ₀ (couplingThreshold φ w p - μ₀)]
    have hμ_lt : μ < couplingThreshold φ w p := by
      linarith [min_le_right μ₀ (couplingThreshold φ w p - μ₀)]
    refine ⟨?_, (hcount_lt μ hμ_lt.le).trans (hcount_lt μ₀ hlt.le).symm⟩
    rw [hG_eq]
    exact ⟨hμ_pos, hμ_lt.ne⟩
  · let ε : ℝ := μ₀ - couplingThreshold φ w p
    have hε : 0 < ε := sub_pos.mpr hgt
    refine ⟨ε, hε, fun μ hμ ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hμ
    have hμ_gt : couplingThreshold φ w p < μ := by linarith
    have hμ_pos : 0 < μ := (couplingThreshold_pos_of_max hH hmax_p hhess_p).trans hμ_gt
    refine ⟨?_, (hcount_gt μ hμ_gt).trans (hcount_gt μ₀ hgt).symm⟩
    rw [hG_eq]
    exact ⟨hμ_pos, hμ_gt.ne'⟩

/-- **Remark 1.5** (label: `regular point`) combined with Lemma 2.1:
under `Hypothesis1 φ w p₀ q₀`, on $U_\delta(p_0)$ the eigenvalue count above $M(p)$ is locally
constant on $\mathbb{G} = (0, +\infty) \setminus \{\mu(p)\}$. -/
theorem remark_regular_point {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) :
    ∃ δ > 0, canonicalMaxPoint w p₀ = q₀ ∧
      ∀ p ∈ Metric.ball p₀ δ,
        let G : Set ℝ := {μ : ℝ | 0 < μ ∧ IsRegularThreshold φ w μ p}
        let eigCount : ℝ → ℕ∞ := fun μ ↦
          {E : ℝ | spectralMax w p < E ∧
            Module.End.HasEigenvalue
              (friedrichsOperator φ w μ p : Module.End ℂ TorusL2) (E : ℂ)}.encard
        (∀ μ ∈ G, μ < couplingThreshold φ w p → eigCount μ = 0) ∧
          (∀ μ ∈ G, couplingThreshold φ w p < μ → eigCount μ = 1) ∧
          ∀ μ₀ ∈ G, ∃ ε > 0, ∀ μ ∈ Metric.ball μ₀ ε,
            μ ∈ G ∧ eigCount μ = eigCount μ₀ := by
  obtain ⟨δ, hδ_pos, hq₀, _, _, hbranch⟩ := exists_nondegenerate_max_branch hH
  exact ⟨δ, hδ_pos, hq₀, fun p hp ↦
    remark_regular_point_of_max hH (hbranch p hp).2.1 (hbranch p hp).2.2.2⟩

/-! ### Main Theorem (Theorem 1.6) -/

/-- **Theorem 1.6 (parts (i)–(v))** (label: `main theorem`) on any Lemma 2.1 branch neighborhood
$U_\delta(p_0)$. -/
theorem main_theorem_of_branch {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {δ : ℝ} (hδ : 0 < δ)
    (hbranch : ∀ p ∈ Metric.ball p₀ δ,
      (∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p)) ∧
      (∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
        TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0)) :
    (∀ p ∈ Metric.ball p₀ δ,
      0 < thresholdOmega φ w p ∧
      0 < couplingThreshold φ w p ∧
      (∀ μ : ℝ,
        (∃! E : ℝ, spectralMax w p < E ∧
          Module.End.HasEigenvalue
            (friedrichsOperator φ w μ p : Module.End ℂ TorusL2) (E : ℂ)) ↔
          couplingThreshold φ w p < μ) ∧
      (∀ μ : ℝ, couplingThreshold φ w p < μ →
        spectralMax w p < upperEigenvalue φ w μ p ∧
        fredholmDetReal φ w μ p (upperEigenvalue φ w μ p) = 0 ∧
        Module.End.HasEigenvalue (friedrichsOperator φ w μ p : Module.End ℂ TorusL2)
          (upperEigenvalue φ w μ p : ℂ) ∧
        (∀ E : ℝ, spectralMax w p < E →
          Module.End.HasEigenvalue (friedrichsOperator φ w μ p : Module.End ℂ TorusL2) (E : ℂ) →
          E = upperEigenvalue φ w μ p) ∧
        (∀ C : ℂ, C ≠ 0 →
          Module.End.HasEigenvector (friedrichsOperator φ w μ p : Module.End ℂ TorusL2)
            (upperEigenvalue φ w μ p : ℂ)
            (eigenfunctionLp φ w μ p (upperEigenvalue φ w μ p : ℂ) C)) ∧
        (∀ C : ℂ, ContMDiff torusModel 𝓘(ℝ, ℂ) ω
          (eigenfunctionProfile φ w μ p (upperEigenvalue φ w μ p : ℂ) C))) ∧
      StrictMonoOn (fun μ ↦ upperEigenvalue φ w μ p) (Set.Ioi (couplingThreshold φ w p)) ∧
      AnalyticOnNhd ℝ (fun μ ↦ upperEigenvalue φ w μ p) (Set.Ioi (couplingThreshold φ w p)) ∧
      ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ω (fun μ ↦ upperEigenvalue φ w μ p)
        (Set.Ioi (couplingThreshold φ w p)) ∧
      (∀ C : ℂ, AnalyticOnNhd ℝ
        (fun μ ↦ eigenfunctionLp φ w μ p (upperEigenvalue φ w μ p : ℂ) C)
        (Set.Ioi (couplingThreshold φ w p))) ∧
      (∀ C : ℂ, ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, TorusL2) ω
        (fun μ ↦ eigenfunctionLp φ w μ p (upperEigenvalue φ w μ p : ℂ) C)
        (Set.Ioi (couplingThreshold φ w p))) ∧
      (∀ μ : ℝ, 0 < μ →
        ((¬ ∃ E : ℝ, spectralMax w p < E ∧
          Module.End.HasEigenvalue
            (friedrichsOperator φ w μ p : Module.End ℂ TorusL2) (E : ℂ)) ↔
          μ ≤ couplingThreshold φ w p) ∧
        (μ < couplingThreshold φ w p →
          ¬ ∃ E : ℝ, spectralMax w p ≤ E ∧
            Module.End.HasEigenvalue
              (friedrichsOperator φ w μ p : Module.End ℂ TorusL2) (E : ℂ))) ∧
      (∀ μ : ℝ, IsRegularThreshold φ w μ p ↔ μ ≠ couplingThreshold φ w p) ∧
      (∀ μ : ℝ, IsEnergyResonance φ w μ p ↔
        (μ = couplingThreshold φ w p ∧ φ (canonicalMaxPoint w p) ≠ 0)) ∧
      (∀ μ : ℝ, ∀ f : TorusL1, IsResonanceState φ w μ p f ↔
        ∃ C : ℂ, C ≠ 0 ∧ (f : Torus3 → ℂ) =ᵐ[volume] thresholdStateProfile φ w p C ∧
          φ (canonicalMaxPoint w p) ≠ 0 ∧ μ = couplingThreshold φ w p) ∧
      (∀ μ : ℝ,
        Module.End.HasEigenvalue (friedrichsOperator φ w μ p : Module.End ℂ TorusL2)
          (spectralMax w p : ℂ) ↔
          (μ = couplingThreshold φ w p ∧ φ (canonicalMaxPoint w p) = 0)) ∧
      (∀ μ : ℝ, ∀ f : TorusL2,
        Module.End.HasEigenvector (friedrichsOperator φ w μ p : Module.End ℂ TorusL2)
          (spectralMax w p : ℂ) f ↔
          ∃ C : ℂ, C ≠ 0 ∧ (f : Torus3 → ℂ) =ᵐ[volume] thresholdStateProfile φ w p C ∧
            φ (canonicalMaxPoint w p) = 0 ∧ μ = couplingThreshold φ w p)) ∧
    (∀ μ : ℝ,
      ContMDiffOn torusModel 𝓘(ℝ) ω (fun p ↦ upperEigenvalue φ w μ p)
        {p ∈ Metric.ball p₀ δ | couplingThreshold φ w p < μ} ∧
      (∀ C : ℂ, ContMDiffOn torusModel 𝓘(ℝ, TorusL2) ω
        (fun p ↦ eigenfunctionLp φ w μ p (upperEigenvalue φ w μ p : ℂ) C)
        {p ∈ Metric.ball p₀ δ | couplingThreshold φ w p < μ})) ∧
    (∀ μ : ℝ, p₀ ∈ Metric.ball p₀ δ → couplingThreshold φ w p₀ < μ →
      ∃ δ' > 0, δ' ≤ δ ∧
        (∀ p ∈ Metric.ball p₀ δ', couplingThreshold φ w p < μ) ∧
        ContMDiffOn torusModel 𝓘(ℝ) ω (fun p ↦ upperEigenvalue φ w μ p) (Metric.ball p₀ δ') ∧
        ∀ C : ℂ, ContMDiffOn torusModel 𝓘(ℝ, TorusL2) ω
          (fun p ↦ eigenfunctionLp φ w μ p (upperEigenvalue φ w μ p : ℂ) C)
          (Metric.ball p₀ δ')) := by
  obtain ⟨_, hμ_cm, hprop⟩ := lemma_integral_of_branch hH hbranch
  refine ⟨fun p hp ↦ ?_,
    fun μ ↦ ⟨contMDiffOn_upperEigenvalue_momentum_of_branch hH hbranch μ,
      fun C ↦ contMDiffOn_eigenfunctionLp_momentum_of_branch hH hbranch μ C⟩,
    fun μ hp₀ hμ₀ ↦ ?_⟩
  · have hmax := (hbranch p hp).1
    have hhess := (hbranch p hp).2
    have han_E := analyticOnNhd_upperEigenvalue_coupling_of_max hH hmax hhess
    have han_ψ := analyticOnNhd_eigenfunctionLp_coupling_of_max hH hmax hhess
    refine ⟨(hprop p hp).2.1, (hprop p hp).2.2.1,
      existsUnique_eigenvalue_gt_spectralMax_iff_of_max hH hmax hhess,
      fun μ hμ ↦ upperEigenvalue_spec_of_max hH hmax hhess hμ,
      strictMonoOn_upperEigenvalue_coupling_of_max hH hmax hhess,
      han_E,
      fun μ hμ ↦ (TauCeti.contMDiffAt_modelSpace_omega_iff_analyticAt.mpr
        (han_E μ hμ)).contMDiffWithinAt,
      han_ψ,
      fun C μ hμ ↦ (TauCeti.contMDiffAt_modelSpace_omega_iff_analyticAt.mpr
        (han_ψ C μ hμ)).contMDiffWithinAt,
      fun μ _ ↦ ⟨no_eigenvalue_gt_spectralMax_iff_of_max hH hmax hhess μ,
        fun hlt ↦ no_eigenvalue_ge_spectralMax_of_lt_of_max hH hmax hhess hlt⟩,
      corollary_trivial_of_max hH hmax hhess,
      fun μ ↦ ?_,
      isResonanceState_iff_of_max hH hmax hhess,
      fun μ ↦ ?_,
      isThresholdEigenvector_iff_of_max hH hmax hhess⟩
    · have hiff : IsEnergyResonance φ w μ p ↔
          (φ (canonicalMaxPoint w p) ≠ 0 ∧ μ = couplingThreshold φ w p) :=
        (lemma_lresonance_of_max hH hmax hhess μ).out 1 3
      rw [hiff, and_comm]
    · have hiff : Module.End.HasEigenvalue
          (friedrichsOperator φ w μ p : Module.End ℂ TorusL2) (spectralMax w p : ℂ) ↔
          (φ (canonicalMaxPoint w p) = 0 ∧ μ = couplingThreshold φ w p) :=
        (lemma_leigenvalue_of_max hH hmax hhess μ).out 1 3
      rw [hiff, and_comm]
  · have hcont_μ : ContinuousAt (couplingThreshold φ w) p₀ :=
      (hμ_cm p₀ hp₀).continuousWithinAt.continuousAt (Metric.isOpen_ball.mem_nhds hp₀)
    obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.mem_nhds_iff.mp
      (hcont_μ.eventually (isOpen_Iio.mem_nhds hμ₀))
    let δ' : ℝ := min δ δ₁
    have hδ' : 0 < δ' := lt_min hδ hδ₁
    have hsub_ball :
        Metric.ball p₀ δ' ⊆ {p ∈ Metric.ball p₀ δ | couplingThreshold φ w p < μ} :=
      fun p hp ↦ ⟨Metric.ball_subset_ball (min_le_left _ _) hp,
        hsub₁ (Metric.ball_subset_ball (min_le_right _ _) hp)⟩
    refine ⟨δ', hδ', min_le_left _ _, fun p hp ↦ (hsub_ball hp).2,
      (contMDiffOn_upperEigenvalue_momentum_of_branch hH hbranch μ).mono hsub_ball,
      fun C ↦ (contMDiffOn_eigenfunctionLp_momentum_of_branch hH hbranch μ C).mono hsub_ball⟩

/-- **Theorem 1.6 (parts (i)–(v))** (label: `main theorem`) under `Hypothesis1 φ w p₀ q₀`:
there exists a neighborhood $U_\delta(p_0)$ of $p_0$ on which the unique global maximum branch
$\mathbf{q}_0(p)$, $M(p)$, $\Omega(p)$, and $\mu(p)$ are real-analytic and all threshold spectral
dichotomies (i)–(v) hold. -/
theorem main_theorem {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) :
    ∃ δ > 0,
      canonicalMaxPoint w p₀ = q₀ ∧
      ContMDiffOn torusModel torusModel ω (canonicalMaxPoint w) (Metric.ball p₀ δ) ∧
      ContMDiffOn torusModel 𝓘(ℝ) ω (spectralMax w) (Metric.ball p₀ δ) ∧
      ContMDiffOn torusModel 𝓘(ℝ) ω (thresholdOmega φ w) (Metric.ball p₀ δ) ∧
      ContMDiffOn torusModel 𝓘(ℝ) ω (couplingThreshold φ w) (Metric.ball p₀ δ) ∧
      (∀ p ∈ Metric.ball p₀ δ,
        0 < thresholdOmega φ w p ∧
        0 < couplingThreshold φ w p ∧
        (∀ μ : ℝ,
          (∃! E : ℝ, spectralMax w p < E ∧
            Module.End.HasEigenvalue
              (friedrichsOperator φ w μ p : Module.End ℂ TorusL2) (E : ℂ)) ↔
            couplingThreshold φ w p < μ) ∧
        (∀ μ : ℝ, couplingThreshold φ w p < μ →
          spectralMax w p < upperEigenvalue φ w μ p ∧
          fredholmDetReal φ w μ p (upperEigenvalue φ w μ p) = 0 ∧
          Module.End.HasEigenvalue (friedrichsOperator φ w μ p : Module.End ℂ TorusL2)
            (upperEigenvalue φ w μ p : ℂ) ∧
          (∀ E : ℝ, spectralMax w p < E →
            Module.End.HasEigenvalue (friedrichsOperator φ w μ p : Module.End ℂ TorusL2) (E : ℂ) →
            E = upperEigenvalue φ w μ p) ∧
          (∀ C : ℂ, C ≠ 0 →
            Module.End.HasEigenvector (friedrichsOperator φ w μ p : Module.End ℂ TorusL2)
              (upperEigenvalue φ w μ p : ℂ)
              (eigenfunctionLp φ w μ p (upperEigenvalue φ w μ p : ℂ) C)) ∧
          (∀ C : ℂ, ContMDiff torusModel 𝓘(ℝ, ℂ) ω
            (eigenfunctionProfile φ w μ p (upperEigenvalue φ w μ p : ℂ) C))) ∧
        StrictMonoOn (fun μ ↦ upperEigenvalue φ w μ p) (Set.Ioi (couplingThreshold φ w p)) ∧
        AnalyticOnNhd ℝ (fun μ ↦ upperEigenvalue φ w μ p) (Set.Ioi (couplingThreshold φ w p)) ∧
        ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ω (fun μ ↦ upperEigenvalue φ w μ p)
          (Set.Ioi (couplingThreshold φ w p)) ∧
        (∀ C : ℂ, AnalyticOnNhd ℝ
          (fun μ ↦ eigenfunctionLp φ w μ p (upperEigenvalue φ w μ p : ℂ) C)
          (Set.Ioi (couplingThreshold φ w p))) ∧
        (∀ C : ℂ, ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, TorusL2) ω
          (fun μ ↦ eigenfunctionLp φ w μ p (upperEigenvalue φ w μ p : ℂ) C)
          (Set.Ioi (couplingThreshold φ w p))) ∧
        (∀ μ : ℝ, 0 < μ →
          ((¬ ∃ E : ℝ, spectralMax w p < E ∧
            Module.End.HasEigenvalue
              (friedrichsOperator φ w μ p : Module.End ℂ TorusL2) (E : ℂ)) ↔
            μ ≤ couplingThreshold φ w p) ∧
          (μ < couplingThreshold φ w p →
            ¬ ∃ E : ℝ, spectralMax w p ≤ E ∧
              Module.End.HasEigenvalue
                (friedrichsOperator φ w μ p : Module.End ℂ TorusL2) (E : ℂ))) ∧
        (∀ μ : ℝ, IsRegularThreshold φ w μ p ↔ μ ≠ couplingThreshold φ w p) ∧
        (∀ μ : ℝ, IsEnergyResonance φ w μ p ↔
          (μ = couplingThreshold φ w p ∧ φ (canonicalMaxPoint w p) ≠ 0)) ∧
        (∀ μ : ℝ, ∀ f : TorusL1, IsResonanceState φ w μ p f ↔
          ∃ C : ℂ, C ≠ 0 ∧ (f : Torus3 → ℂ) =ᵐ[volume] thresholdStateProfile φ w p C ∧
            φ (canonicalMaxPoint w p) ≠ 0 ∧ μ = couplingThreshold φ w p) ∧
        (∀ μ : ℝ,
          Module.End.HasEigenvalue (friedrichsOperator φ w μ p : Module.End ℂ TorusL2)
            (spectralMax w p : ℂ) ↔
            (μ = couplingThreshold φ w p ∧ φ (canonicalMaxPoint w p) = 0)) ∧
        (∀ μ : ℝ, ∀ f : TorusL2,
          Module.End.HasEigenvector (friedrichsOperator φ w μ p : Module.End ℂ TorusL2)
            (spectralMax w p : ℂ) f ↔
            ∃ C : ℂ, C ≠ 0 ∧ (f : Torus3 → ℂ) =ᵐ[volume] thresholdStateProfile φ w p C ∧
              φ (canonicalMaxPoint w p) = 0 ∧ μ = couplingThreshold φ w p)) ∧
      (∀ μ : ℝ,
        ContMDiffOn torusModel 𝓘(ℝ) ω (fun p ↦ upperEigenvalue φ w μ p)
          {p ∈ Metric.ball p₀ δ | couplingThreshold φ w p < μ} ∧
        (∀ C : ℂ, ContMDiffOn torusModel 𝓘(ℝ, TorusL2) ω
          (fun p ↦ eigenfunctionLp φ w μ p (upperEigenvalue φ w μ p : ℂ) C)
          {p ∈ Metric.ball p₀ δ | couplingThreshold φ w p < μ})) ∧
      (∀ μ : ℝ, couplingThreshold φ w p₀ < μ →
        ∃ δ' > 0, δ' ≤ δ ∧
          (∀ p ∈ Metric.ball p₀ δ', couplingThreshold φ w p < μ) ∧
          ContMDiffOn torusModel 𝓘(ℝ) ω (fun p ↦ upperEigenvalue φ w μ p) (Metric.ball p₀ δ') ∧
          ∀ C : ℂ, ContMDiffOn torusModel 𝓘(ℝ, TorusL2) ω
            (fun p ↦ eigenfunctionLp φ w μ p (upperEigenvalue φ w μ p : ℂ) C)
            (Metric.ball p₀ δ')) := by
  obtain ⟨δ, hδ_pos, hq₀, hq_cm, hM_cm, hΩ_cm, hμ_cm, hprop⟩ := lemma_integral hH
  obtain ⟨h1, h2, h3⟩ := main_theorem_of_branch hH hδ_pos
    fun p hp ↦ ⟨(hprop p hp).2.1, (hprop p hp).2.2.2.1⟩
  exact ⟨δ, hδ_pos, hq₀, hq_cm, hM_cm, hΩ_cm, hμ_cm, h1, h2,
    fun μ hμ₀ ↦ h3 μ (Metric.mem_ball_self hδ_pos) hμ₀⟩

end Papers.arxiv_1412_0598

end
