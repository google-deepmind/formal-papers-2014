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

public import PaperLib.Analysis.Sobolev.GagliardoWsp
public import Papers.arxiv_1411_1817.MasterEquation
public import Papers.arxiv_1411_1817.VariationalAnalysis.Basic

import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Fractional Sobolev $W_0^{s,2}(\Omega)$ Identification for Nonlocal Energy Spaces

This module formalizes the fractional Sobolev identification of the volume-constrained nonlocal
energy Hilbert space $V$ from Section 9 ("Analysis and approximation of nonlocal diffusion
equation") of Nathanial Burch, Marta D'Elia, and R. B. Lehoucq, *The exit-time problem for a
Markov jump process* (`arXiv:1411.1817v1`, Eur. Phys. J. Spec. Top. 223, 3257–3271, 2014) under
standard Lean axioms.

## Main declarations

* **Collar tail and Gagliardo energy splitting**: `setLIntegral_compl_union_rpow_le` and
  `gagliardoEnergy_univ_le_union_add`, bounding the full-space fractional Gagliardo energy
  `TauCeti.gagliardoEnergy 2 s Set.univ u` for zero-extended functions on $\Omega$ by the energy
  on $\Omega \cup \Omega_{\mathcal{I}}$ plus an explicit $L^2(\Omega)$ collar tail term.
* **Fractional kernel scaling comparison**: `lintegral_nonlocalGrad_sq_ge_of_fractional`,
  `lintegral_nonlocalGrad_sq_le_of_fractional`, and
  `gagliardoEnergy_le_nonlocalGrad_sq_add_of_local_fractional`, proving two-sided $L^2$-comparison
  between $\|\mathcal{D}^\ast_\alpha u\|_{L^2(S \times S)}^2$ and `TauCeti.gagliardoEnergy 2 s S u`
  when $\|\alpha(x, y)\| \asymp \|x - y\|^{-(d/2 + s)}$ holds locally (with a collar tail term
  when the lower scaling bound is localized to `{‖x - y‖ < r}`).
* **$W_0^{s,2}(\Omega)$ identification and norm equivalence**:
  `memLp_nonlocalGrad_iff_gagliardoEnergy_ne_top`, `mem_nonlocalEnergySpace_iff_memWspZero`,
  `memWspZero_of_nonlocalEnergySpace`, `nonlocalEnergySpaceOfMemWspZero`,
  `exists_norm_equiv_wspNorm`, and `exists_norm_equiv_wspNorm_interactionDomain`.
* **Concrete singular fractional witness**: `benchFracOmega`, `benchFracOmegaI`,
  `benchFracAlpha`, `benchFracU`, and
  `exists_witness_fractionalSobolev_nonlocalEnergySpace`, establishing non-vacuity for the singular
  $s = 1/2$ kernel $\alpha(x, y) = (y - x) / |y - x|^2$ on $(\mathbb{R}, \mathrm{volume})$.

## Source correspondence

* Section 9 (Analysis and approximation of nonlocal diffusion equation): identification of the
  energy space $V$ with the fractional Sobolev space $W_0^{s,2}(\Omega)$ under singular
  fractional scaling of $\gamma$ / $\alpha$.
-/

public section

noncomputable section

namespace Papers.arxiv_1411_1817

open _root_.Filter _root_.MeasureTheory Set PDE TauCeti
open scoped ENNReal InnerProductSpace Topology

section FractionalSobolev

variable {E H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma exists_rpow_tail_bound {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∃ C_tail : ℝ, 0 ≤ C_tail ∧ ∀ x : E,
      ∫⁻ y in {y : E | r ≤ ‖x - y‖},
        ‖x - y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) ∂(volume : Measure E) ≤
        ENNReal.ofReal C_tail := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine ⟨0, le_rfl, fun x ↦ ?_⟩
    have hS : {y : E | r ≤ ‖x - y‖} = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_
      simp only [Set.mem_ofPred_eq] at hy
      rw [Subsingleton.elim x y, sub_self, norm_zero] at hy
      linarith
    simp [hS]
  · set R : ℝ := r / 2
    have hR : 0 < R := half_pos hr
    have hint : IntegrableOn
        (fun h : E ↦ ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)))
        (Metric.closedBall (0 : E) R)ᶜ (volume : Measure E) :=
      (integrableOn_norm_rpow_compl_closedBall_iff (E := E) (mu := volume) hR).mpr (by linarith)
    set C_tail : ℝ :=
      ∫ h in (Metric.closedBall (0 : E) R)ᶜ,
        ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) ∂(volume : Measure E)
    have hC_nn : 0 ≤ C_tail :=
      setIntegral_nonneg Metric.isClosed_closedBall.measurableSet.compl
        fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hball_lint : ∫⁻ h in (Metric.closedBall (0 : E) R)ᶜ,
        ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) ∂(volume : Measure E) =
        ENNReal.ofReal C_tail := by
      have hcongr : ∫⁻ h in (Metric.closedBall (0 : E) R)ᶜ,
          ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) ∂(volume : Measure E) =
          ∫⁻ h in (Metric.closedBall (0 : E) R)ᶜ,
            ENNReal.ofReal (‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)))
            ∂(volume : Measure E) := by
        refine setLIntegral_congr_fun Metric.isClosed_closedBall.measurableSet.compl fun h hh ↦ ?_
        have hh_pos : 0 < ‖h‖ := hR.trans (by simpa [Metric.mem_closedBall, dist_zero_right]
          using hh)
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hh_pos]
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    refine ⟨C_tail, hC_nn, fun x ↦ ?_⟩
    rw [← hball_lint]
    set g : E → ℝ≥0∞ := (Metric.closedBall (0 : E) R)ᶜ.indicator
      fun h ↦ ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s))
    have hg_meas : Measurable g :=
      (continuous_eNorm.measurable.pow_const _).indicator
        Metric.isClosed_closedBall.measurableSet.compl
    have hcomp : ∫⁻ y : E, g (x - y) ∂(volume : Measure E) =
        ∫⁻ h : E, g h ∂(volume : Measure E) :=
      ((volume : Measure E).measurePreserving_sub_left x).lintegral_comp hg_meas
    rw [← lintegral_indicator Metric.isClosed_closedBall.measurableSet.compl]
    change _ ≤ ∫⁻ h : E, g h ∂(volume : Measure E)
    rw [← hcomp]
    have hpre : {y : E | r ≤ ‖x - y‖} ⊆ {y : E | x - y ∈ (Metric.closedBall (0 : E) R)ᶜ} := by
      intro y hy
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right,
        not_le] at hy ⊢
      exact lt_of_lt_of_le (half_lt_self hr) hy
    have hpre_m : MeasurableSet {y : E | x - y ∈ (Metric.closedBall (0 : E) R)ᶜ} :=
      Metric.isClosed_closedBall.measurableSet.compl.preimage (measurable_const.sub measurable_id)
    calc ∫⁻ y in {y : E | r ≤ ‖x - y‖},
            ‖x - y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) ∂(volume : Measure E)
        ≤ ∫⁻ y in {y : E | x - y ∈ (Metric.closedBall (0 : E) R)ᶜ},
            ‖x - y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) ∂(volume : Measure E) :=
          lintegral_mono_set hpre
      _ = ∫⁻ y : E, g (x - y) ∂(volume : Measure E) := by
          rw [← lintegral_indicator hpre_m]
          refine lintegral_congr fun y ↦ ?_
          by_cases hy : x - y ∈ (Metric.closedBall (0 : E) R)ᶜ
          · have hy' : y ∈ {y : E | x - y ∈ (Metric.closedBall (0 : E) R)ᶜ} := hy
            simp only [g, Set.indicator_of_mem hy, Set.indicator_of_mem hy']
          · have hy' : y ∉ {y : E | x - y ∈ (Metric.closedBall (0 : E) R)ᶜ} := hy
            simp only [g, Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']

/-- Uniform collar tail bound: if every `x ∈ Ω` and `y ∉ Ω ∪ Ω_I` satisfy `δ ≤ ‖x - y‖` with
`0 < δ` and `0 < s`, then `∫⁻ y in (Ω ∪ Ω_I)ᶜ, ‖x - y‖ₑ ^ (-(finrank ℝ E + 2 * s)) ∂volume` is
uniformly bounded across `x ∈ Ω` by a finite nonnegative real constant. -/
theorem setLIntegral_compl_union_rpow_le {Ω Ω_I : Set E} {δ s : ℝ} (hδ : 0 < δ) (hs : 0 < s)
    (hcollar : ∀ x ∈ Ω, ∀ y ∉ Ω ∪ Ω_I, δ ≤ ‖x - y‖) :
    ∃ C_tail : ℝ, 0 ≤ C_tail ∧ ∀ x ∈ Ω,
      ∫⁻ y in (Ω ∪ Ω_I)ᶜ,
        ‖x - y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) ∂(volume : Measure E) ≤
        ENNReal.ofReal C_tail := by
  obtain ⟨C_tail, hC_nn, hC⟩ := exists_rpow_tail_bound (E := E) hδ hs
  refine ⟨C_tail, hC_nn, fun x hx ↦ ?_⟩
  exact (lintegral_mono_set (fun y hy ↦ hcollar x hx y hy)).trans (hC x)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
private lemma ae_eq_of_restrict_compl {μ : Measure E} {s : Set E} (hs : MeasurableSet s)
    {f g : E → ℝ} (h1 : f =ᵐ[μ.restrict s] g) (h2 : f =ᵐ[μ.restrict sᶜ] g) :
    f =ᵐ[μ] g := by
  rw [Filter.EventuallyEq, ae_iff]
  have h1' : (μ.restrict s) {x | ¬ f x = g x} = 0 := ae_iff.mp h1
  have h2' : (μ.restrict sᶜ) {x | ¬ f x = g x} = 0 := ae_iff.mp h2
  conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ := μ) hs]
  rw [add_apply, h1', h2', add_zero]

private lemma aemeasurable_univ_of_restrict_union {Ω Ω_I : Set E} (hΩ : MeasurableSet Ω)
    (hΩI : MeasurableSet Ω_I) {u : E → ℝ}
    (hu_mem : AEStronglyMeasurable u ((volume : Measure E).restrict (Ω ∪ Ω_I)))
    (hu_compl : ∀ᵐ x ∂(volume : Measure E).restrict Ωᶜ, u x = 0) :
    AEStronglyMeasurable u (volume : Measure E) := by
  have hS : MeasurableSet (Ω ∪ Ω_I) := hΩ.union hΩI
  have hu_Sc : u =ᵐ[(volume : Measure E).restrict (Ω ∪ Ω_I)ᶜ] 0 :=
    ae_mono (Measure.restrict_mono (compl_subset_compl.mpr subset_union_left) le_rfl) hu_compl
  have hu_ind : u =ᵐ[(volume : Measure E)] (Ω ∪ Ω_I).indicator u := by
    refine ae_eq_of_restrict_compl hS ?_ ?_
    · filter_upwards [ae_restrict_mem hS] with x hx
      rw [Set.indicator_of_mem hx]
    · filter_upwards [ae_restrict_mem hS.compl, hu_Sc] with x hx hx0
      rw [Set.indicator_of_notMem hx, hx0, Pi.zero_apply]
  exact ((aestronglyMeasurable_indicator_iff hS).mpr hu_mem).congr hu_ind.symm

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
private lemma enorm_rpow_div_eq_mul_neg {a b : ℝ≥0∞} {p : ℝ} :
    a / b ^ p = a * b ^ (-p) := by
  rw [ENNReal.div_eq_inv_mul, mul_comm, ENNReal.rpow_neg]

/-- Upper bound for `gagliardoEnergy 2 s Set.univ u` in terms of `gagliardoEnergy 2 s (Ω ∪ Ω_I) u`
and any uniform collar tail bound `C_tail` for functions vanishing a.e. on `Ωᶜ`. -/
theorem gagliardoEnergy_univ_le_union_add_of_bound {Ω Ω_I : Set E} (hΩ : MeasurableSet Ω)
    (hΩI : MeasurableSet Ω_I) (hdisj : Disjoint Ω Ω_I) {s C_tail : ℝ}
    (hC_tail : ∀ x ∈ Ω,
      ∫⁻ y in (Ω ∪ Ω_I)ᶜ,
        ‖x - y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) ∂(volume : Measure E) ≤
        ENNReal.ofReal C_tail)
    {u : E → ℝ} (hu_mem : AEStronglyMeasurable u ((volume : Measure E).restrict (Ω ∪ Ω_I)))
    (hu_compl : ∀ᵐ x ∂(volume : Measure E).restrict Ωᶜ, u x = 0) :
    gagliardoEnergy 2 s Set.univ u ≤
      gagliardoEnergy 2 s (Ω ∪ Ω_I) u +
        2 * ENNReal.ofReal C_tail * ∫⁻ x in Ω, ‖u x‖ₑ ^ (2 : ℝ) ∂(volume : Measure E) := by
  have hu_all : AEStronglyMeasurable u (volume : Measure E) :=
    aemeasurable_univ_of_restrict_union hΩ hΩI hu_mem hu_compl
  let v : E → ℝ := Ω.indicator (hu_all.mk u)
  have hv_meas : Measurable v := (hu_all.measurable_mk).indicator hΩ
  have hu_eq_v : u =ᵐ[(volume : Measure E)] v := by
    have hae_mk : u =ᵐ[(volume : Measure E)] hu_all.mk u := hu_all.ae_eq_mk
    refine ae_eq_of_restrict_compl hΩ ?_ ?_
    · filter_upwards [ae_restrict_mem hΩ, ae_mono Measure.restrict_le_self hae_mk] with x hx hmk
      simpa [v, hx] using hmk
    · filter_upwards [ae_restrict_mem hΩ.compl, hu_compl] with x hx hx0
      simp only [v, Set.indicator_of_notMem hx, hx0]
  have hgu : gagliardoEnergy 2 s Set.univ u = gagliardoEnergy 2 s Set.univ v :=
    gagliardoEnergy_congr_ae (by simpa using hu_eq_v)
  have hgs : gagliardoEnergy 2 s (Ω ∪ Ω_I) u = gagliardoEnergy 2 s (Ω ∪ Ω_I) v :=
    gagliardoEnergy_congr_ae (ae_mono Measure.restrict_le_self hu_eq_v)
  have hu_eq_Ω : u =ᵐ[volume.restrict Ω] v := ae_mono Measure.restrict_le_self hu_eq_v
  have hl2 : ∫⁻ x in Ω, ‖u x‖ₑ ^ (2 : ℝ) ∂(volume : Measure E) =
      ∫⁻ x in Ω, ‖v x‖ₑ ^ (2 : ℝ) ∂(volume : Measure E) :=
    lintegral_congr_ae (hu_eq_Ω.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hgu, hgs, hl2]
  set S := Ω ∪ Ω_I
  have hS : MeasurableSet S := hΩ.union hΩI
  let d : ℝ := (Module.finrank ℝ E : ℝ)
  let F : E → E → ℝ≥0∞ := fun x y ↦ ‖v x - v y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ (d + 2 * s)
  have hF_meas : Measurable (Function.uncurry F) :=
    ((((hv_meas.comp measurable_fst).sub (hv_meas.comp measurable_snd)).eNorm).pow_const 2).div
      (((measurable_fst.sub measurable_snd).eNorm).pow_const _)
  have hF_symm : ∀ x y : E, F x y = F y x := fun x y ↦ by
    simp only [F, eNorm_sub_rev]
  have hSc_zero : ∀ x ∈ Sᶜ, ∀ y ∈ Sᶜ, F x y = 0 := fun x hx y hy ↦ by
    have hxΩ : x ∉ Ω := fun h ↦ hx (Or.inl h)
    have hyΩ : y ∉ Ω := fun h ↦ hy (Or.inl h)
    simp [F, v, hxΩ, hyΩ]
  have hΩI_Sc_zero : ∀ x ∈ Ω_I, ∀ y ∈ Sᶜ, F x y = 0 := fun x hx y hy ↦ by
    have hxΩ : x ∉ Ω := disjoint_left.mp hdisj.symm hx
    have hyΩ : y ∉ Ω := fun h ↦ hy (Or.inl h)
    simp [F, v, hxΩ, hyΩ]
  have hSc_ΩI_zero : ∀ x ∈ Sᶜ, ∀ y ∈ Ω_I, F x y = 0 := fun x hx y hy ↦ by
    rw [hF_symm]; exact hΩI_Sc_zero y hy x hx
  have houter : gagliardoEnergy 2 s Set.univ v =
      (∫⁻ x in S, ∫⁻ y in S, F x y ∂volume ∂volume) +
      (∫⁻ x in S, ∫⁻ y in Sᶜ, F x y ∂volume ∂volume) +
      (∫⁻ x in Sᶜ, ∫⁻ y in S, F x y ∂volume ∂volume) +
      (∫⁻ x in Sᶜ, ∫⁻ y in Sᶜ, F x y ∂volume ∂volume) := by
    rw [gagliardoEnergy_def, Measure.restrict_univ]
    change ∫⁻ x : E, ∫⁻ y : E, F x y ∂volume ∂volume = _
    have hinner : ∀ x : E, ∫⁻ y : E, F x y ∂volume =
        (∫⁻ y in S, F x y ∂volume) + ∫⁻ y in Sᶜ, F x y ∂volume := fun x ↦
      (lintegral_add_compl (F x) hS).symm
    simp_rw [hinner]
    have hsplit_x := lintegral_add_compl (μ := (volume : Measure E))
      (fun x ↦ (∫⁻ y in S, F x y ∂volume) + ∫⁻ y in Sᶜ, F x y ∂volume) hS
    have hm1 : Measurable (fun x ↦ ∫⁻ y in S, F x y ∂volume) :=
      hF_meas.lintegral_prod_right'
    rw [← hsplit_x, lintegral_add_left hm1, lintegral_add_left hm1]
    ring
  have hterm4 : ∫⁻ x in Sᶜ, ∫⁻ y in Sᶜ, F x y ∂volume ∂volume = 0 := by
    have hz : ∀ x ∈ Sᶜ, ∫⁻ y in Sᶜ, F x y ∂volume = 0 := fun x hx ↦ by
      rw [setLIntegral_congr_fun hS.compl (fun y hy ↦ hSc_zero x hx y hy), lintegral_zero]
    rw [setLIntegral_congr_fun hS.compl hz, lintegral_zero]
  have hterm2_eq : ∫⁻ x in S, ∫⁻ y in Sᶜ, F x y ∂volume ∂volume =
      ∫⁻ x in Ω, ∫⁻ y in Sᶜ, F x y ∂volume ∂volume := by
    rw [show S = Ω ∪ Ω_I from rfl, Measure.restrict_union hdisj hΩI, lintegral_add_measure]
    have hI : ∫⁻ x in Ω_I, ∫⁻ y in Sᶜ, F x y ∂volume ∂volume = 0 := by
      have hz : ∀ x ∈ Ω_I, ∫⁻ y in Sᶜ, F x y ∂volume = 0 := fun x hx ↦ by
        rw [setLIntegral_congr_fun hS.compl (fun y hy ↦ hΩI_Sc_zero x hx y hy), lintegral_zero]
      rw [setLIntegral_congr_fun hΩI hz, lintegral_zero]
    rw [hI, add_zero]
  have hterm3_eq : ∫⁻ x in Sᶜ, ∫⁻ y in S, F x y ∂volume ∂volume =
      ∫⁻ x in Sᶜ, ∫⁻ y in Ω, F x y ∂volume ∂volume := by
    refine setLIntegral_congr_fun hS.compl fun x hx ↦ ?_
    rw [show S = Ω ∪ Ω_I from rfl, Measure.restrict_union hdisj hΩI, lintegral_add_measure]
    have hI : ∫⁻ y in Ω_I, F x y ∂volume = 0 := by
      rw [setLIntegral_congr_fun hΩI (fun y hy ↦ hSc_ΩI_zero x hx y hy), lintegral_zero]
    rw [hI, add_zero]
  have hterm3_swap : ∫⁻ x in Sᶜ, ∫⁻ y in Ω, F x y ∂volume ∂volume =
      ∫⁻ y in Ω, ∫⁻ x in Sᶜ, F y x ∂volume ∂volume := by
    rw [lintegral_lintegral_swap hF_meas.aemeasurable]
    refine setLIntegral_congr_fun hΩ fun y _ ↦ ?_
    refine setLIntegral_congr_fun hS.compl fun x _ ↦ hF_symm x y
  have htail_bound : ∫⁻ x in Ω, ∫⁻ y in Sᶜ, F x y ∂volume ∂volume ≤
      ENNReal.ofReal C_tail * ∫⁻ x in Ω, ‖v x‖ₑ ^ (2 : ℝ) ∂volume := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hΩ fun x hx ↦ ?_
    have hinner : ∫⁻ y in Sᶜ, F x y ∂volume =
        ‖v x‖ₑ ^ (2 : ℝ) * ∫⁻ y in Sᶜ, ‖x - y‖ₑ ^ (-(d + 2 * s)) ∂volume := by
      have hc : ‖v x‖ₑ ^ (2 : ℝ) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_lt_top.ne
      rw [← lintegral_const_mul' _ _ hc]
      refine setLIntegral_congr_fun hS.compl fun y hy ↦ ?_
      have hyΩ : y ∉ Ω := fun h ↦ hy (Or.inl h)
      simp only [F, v, Set.indicator_of_notMem hyΩ, sub_zero]
      exact enorm_rpow_div_eq_mul_neg
    rw [hinner, mul_comm]
    have hct := hC_tail x hx
    dsimp only [d]
    gcongr
  have hgS : gagliardoEnergy 2 s S v = ∫⁻ x in S, ∫⁻ y in S, F x y ∂volume ∂volume :=
    gagliardoEnergy_def 2 s S v
  calc gagliardoEnergy 2 s Set.univ v
      = gagliardoEnergy 2 s S v + (∫⁻ x in Ω, ∫⁻ y in Sᶜ, F x y ∂volume ∂volume) +
          (∫⁻ x in Ω, ∫⁻ y in Sᶜ, F x y ∂volume ∂volume) + 0 := by
        rw [houter, hgS, hterm2_eq, hterm3_eq, hterm3_swap, hterm4]
    _ ≤ gagliardoEnergy 2 s S v +
          ENNReal.ofReal C_tail * ∫⁻ x in Ω, ‖v x‖ₑ ^ (2 : ℝ) ∂volume +
          ENNReal.ofReal C_tail * ∫⁻ x in Ω, ‖v x‖ₑ ^ (2 : ℝ) ∂volume + 0 := by
        gcongr
    _ = gagliardoEnergy 2 s S v +
          2 * ENNReal.ofReal C_tail * ∫⁻ x in Ω, ‖v x‖ₑ ^ (2 : ℝ) ∂volume := by ring

/-- Existential collar-tail upper bound for `gagliardoEnergy 2 s Set.univ u` under uniform
collar separation `δ > 0`. -/
theorem gagliardoEnergy_univ_le_union_add {Ω Ω_I : Set E} (hΩ : MeasurableSet Ω)
    (hΩI : MeasurableSet Ω_I) (hdisj : Disjoint Ω Ω_I) {δ s : ℝ} (hδ : 0 < δ) (hs : 0 < s)
    (hcollar : ∀ x ∈ Ω, ∀ y ∉ Ω ∪ Ω_I, δ ≤ ‖x - y‖) {u : E → ℝ}
    (hu_mem : AEStronglyMeasurable u ((volume : Measure E).restrict (Ω ∪ Ω_I)))
    (hu_compl : ∀ᵐ x ∂(volume : Measure E).restrict Ωᶜ, u x = 0) :
    ∃ C_tail : ℝ, 0 ≤ C_tail ∧
      gagliardoEnergy 2 s Set.univ u ≤
        gagliardoEnergy 2 s (Ω ∪ Ω_I) u +
          2 * ENNReal.ofReal C_tail * ∫⁻ x in Ω, ‖u x‖ₑ ^ (2 : ℝ) ∂(volume : Measure E) := by
  obtain ⟨C_tail, hC_nn, hC_tail⟩ := setLIntegral_compl_union_rpow_le hδ hs hcollar
  exact ⟨C_tail, hC_nn,
    gagliardoEnergy_univ_le_union_add_of_bound hΩ hΩI hdisj hC_tail hu_mem hu_compl⟩

private lemma gagliardoEnergy_eq_lintegral_prod {S : Set E} (s : ℝ) {u : E → ℝ}
    (hu : AEStronglyMeasurable u ((volume : Measure E).restrict S)) :
    gagliardoEnergy 2 s S u =
      ∫⁻ z : E × E,
        ‖u z.1 - u z.2‖ₑ ^ (2 : ℝ) /
          ‖z.1 - z.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)
        ∂((volume.restrict S).prod (volume.restrict S)) := by
  let u' := hu.mk u
  have hu' : u =ᵐ[volume.restrict S] u' := hu.ae_eq_mk
  have hu'_m : Measurable u' := hu.measurable_mk
  have h1 : gagliardoEnergy 2 s S u = gagliardoEnergy 2 s S u' :=
    gagliardoEnergy_congr_ae hu'
  have hm : AEMeasurable (fun z : E × E ↦
      ‖u' z.1 - u' z.2‖ₑ ^ (2 : ℝ) /
        ‖z.1 - z.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))
      ((volume.restrict S).prod (volume.restrict S)) :=
    (((((hu'_m.comp measurable_fst).sub (hu'_m.comp measurable_snd)).eNorm).pow_const 2).div
      (((measurable_fst.sub measurable_snd).eNorm).pow_const _)).aemeasurable
  have hfst := (Measure.quasiMeasurePreserving_fst
    (μ := volume.restrict S) (ν := volume.restrict S)).ae hu'
  have hsnd := (Measure.quasiMeasurePreserving_snd
    (μ := volume.restrict S) (ν := volume.restrict S)).ae hu'
  have h2 : ∫⁻ z : E × E,
      ‖u z.1 - u z.2‖ₑ ^ (2 : ℝ) / ‖z.1 - z.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)
      ∂((volume.restrict S).prod (volume.restrict S)) =
      ∫⁻ z : E × E,
      ‖u' z.1 - u' z.2‖ₑ ^ (2 : ℝ) / ‖z.1 - z.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)
      ∂((volume.restrict S).prod (volume.restrict S)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hfst, hsnd] with z hz1 hz2
    rw [hz1, hz2]
  rw [h1, h2, gagliardoEnergy_def, ← lintegral_prod _ hm]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
private lemma nonlocalGrad_sq_enorm_eq_mul {α : E → E → H} (u : E → ℝ) (x y : E) :
    ‖nonlocalGrad α u x y‖ₑ ^ (2 : ℝ) = ‖u x - u y‖ₑ ^ (2 : ℝ) * ‖α x y‖ₑ ^ (2 : ℝ) := by
  rw [nonlocalGrad_apply, eNorm_neg, eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    eNorm_sub_rev]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma enorm_rpow_sq_eq_inv (x : E) (s : ℝ) :
    (‖x‖ₑ ^ (-((Module.finrank ℝ E : ℝ) / 2 + s))) ^ (2 : ℝ) =
      (‖x‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))⁻¹ := by
  rw [← ENNReal.rpow_mul,
    show (-((Module.finrank ℝ E : ℝ) / 2 + s)) * (2 : ℝ) =
      -((Module.finrank ℝ E : ℝ) + 2 * s) by ring,
    ENNReal.rpow_neg]

/-- Lower bound comparing `TauCeti.gagliardoEnergy 2 s S u` against the $L^2(S \times S)$ norm
squared of `nonlocalGrad α u` under a lower fractional kernel bound
`c₁ * ‖x - y‖^{-(d/2 + s)} ≤ ‖α x y‖`. -/
theorem lintegral_nonlocalGrad_sq_ge_of_fractional {S : Set E} {α : E → E → H} {c₁ s : ℝ}
    (hc₁ : 0 ≤ c₁)
    (hα_low : ∀ᵐ z ∂((volume.restrict S).prod (volume.restrict S)),
      z.1 ≠ z.2 →
        c₁ * ‖z.1 - z.2‖ ^ (-((Module.finrank ℝ E : ℝ) / 2 + s)) ≤ ‖α z.1 z.2‖)
    {u : E → ℝ} (hu : AEStronglyMeasurable u ((volume : Measure E).restrict S)) :
    ENNReal.ofReal (c₁ ^ 2) * gagliardoEnergy 2 s S u ≤
      ∫⁻ z : E × E, ‖nonlocalGrad α u z.1 z.2‖ₑ ^ (2 : ℝ)
        ∂((volume.restrict S).prod (volume.restrict S)) := by
  rw [gagliardoEnergy_eq_lintegral_prod s hu, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hα_low] with z hz
  rcases eq_or_ne z.1 z.2 with hdiag | hne
  · simp [hdiag, nonlocalGrad_apply, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
  · have hpos : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hlow := hz hne
    have he_low : ENNReal.ofReal c₁ * ‖z.1 - z.2‖ₑ ^ (-((Module.finrank ℝ E : ℝ) / 2 + s)) ≤
        ‖α z.1 z.2‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos,
        ← ENNReal.ofReal_mul hc₁]
      exact ENNReal.ofReal_le_ofReal hlow
    have hsq : ENNReal.ofReal (c₁ ^ 2) /
        ‖z.1 - z.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) ≤ ‖α z.1 z.2‖ₑ ^ (2 : ℝ) := by
      have h1 := ENNReal.rpow_le_rpow he_low (by norm_num : (0 : ℝ) ≤ 2)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.rpow_two, ENNReal.rpow_two,
        ← ENNReal.ofReal_pow hc₁ 2, ← ENNReal.rpow_two,
        enorm_rpow_sq_eq_inv (z.1 - z.2) s, mul_comm (ENNReal.ofReal (c₁ ^ 2)),
        ← ENNReal.div_eq_inv_mul] at h1
      exact h1
    rw [nonlocalGrad_sq_enorm_eq_mul, mul_div_assoc', mul_comm (ENNReal.ofReal (c₁ ^ 2)),
      ← mul_div_assoc']
    exact mul_le_mul_right hsq _

/-- Upper bound comparing the $L^2(S \times S)$ norm squared of `nonlocalGrad α u` against
`TauCeti.gagliardoEnergy 2 s S u` under an upper fractional kernel bound
`‖α x y‖ ≤ c₂ * ‖x - y‖^{-(d/2 + s)}`. -/
theorem lintegral_nonlocalGrad_sq_le_of_fractional {S : Set E} {α : E → E → H} {c₂ s : ℝ}
    (hc₂ : 0 ≤ c₂)
    (hα_up : ∀ᵐ z ∂((volume.restrict S).prod (volume.restrict S)),
      z.1 ≠ z.2 →
        ‖α z.1 z.2‖ ≤ c₂ * ‖z.1 - z.2‖ ^ (-((Module.finrank ℝ E : ℝ) / 2 + s)))
    {u : E → ℝ} (hu : AEStronglyMeasurable u ((volume : Measure E).restrict S)) :
    ∫⁻ z : E × E, ‖nonlocalGrad α u z.1 z.2‖ₑ ^ (2 : ℝ)
        ∂((volume.restrict S).prod (volume.restrict S)) ≤
      ENNReal.ofReal (c₂ ^ 2) * gagliardoEnergy 2 s S u := by
  rw [gagliardoEnergy_eq_lintegral_prod s hu, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hα_up] with z hz
  rcases eq_or_ne z.1 z.2 with hdiag | hne
  · simp [hdiag, nonlocalGrad_apply, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
  · have hpos : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hup := hz hne
    have he_up : ‖α z.1 z.2‖ₑ ≤
        ENNReal.ofReal c₂ * ‖z.1 - z.2‖ₑ ^ (-((Module.finrank ℝ E : ℝ) / 2 + s)) := by
      rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos,
        ← ENNReal.ofReal_mul hc₂]
      exact ENNReal.ofReal_le_ofReal hup
    have hsq : ‖α z.1 z.2‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (c₂ ^ 2) / ‖z.1 - z.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) := by
      have h1 := ENNReal.rpow_le_rpow he_up (by norm_num : (0 : ℝ) ≤ 2)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.rpow_two, ENNReal.rpow_two,
        ← ENNReal.ofReal_pow hc₂ 2, ← ENNReal.rpow_two,
        enorm_rpow_sq_eq_inv (z.1 - z.2) s, mul_comm (ENNReal.ofReal (c₂ ^ 2)),
        ← ENNReal.div_eq_inv_mul] at h1
      exact h1
    rw [nonlocalGrad_sq_enorm_eq_mul, mul_div_assoc', mul_comm (ENNReal.ofReal (c₂ ^ 2)),
      ← mul_div_assoc']
    exact mul_le_mul_right hsq _

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
private lemma enorm_sub_sq_le (a b : ℝ) :
    ‖a - b‖ₑ ^ (2 : ℝ) ≤ (2 : ℝ≥0∞) * (‖a‖ₑ ^ (2 : ℝ) + ‖b‖ₑ ^ (2 : ℝ)) := by
  have hreal : |a - b| ^ (2 : ℕ) ≤ 2 * (|a| ^ (2 : ℕ) + |b| ^ (2 : ℕ)) := by
    rw [sq_abs, sq_abs, sq_abs]
    nlinarith [sq_nonneg (a + b)]
  have hsub : ‖a - b‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (|a - b| ^ (2 : ℕ)) := by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ENNReal.ofReal_pow (abs_nonneg _)]
  have ha : ‖a‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (|a| ^ (2 : ℕ)) := by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ENNReal.ofReal_pow (abs_nonneg _)]
  have hb : ‖b‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (|b| ^ (2 : ℕ)) := by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ENNReal.ofReal_pow (abs_nonneg _)]
  rw [hsub, ha, hb, ← ENNReal.ofReal_add (pow_nonneg (abs_nonneg _) 2)
      (pow_nonneg (abs_nonneg _) 2), ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Explicit-bound version of `gagliardoEnergy_le_nonlocalGrad_sq_add_of_local_fractional`. -/
theorem gagliardoEnergy_le_nonlocalGrad_sq_add_of_local_fractional_of_bound
    {Ω Ω_I : Set E} {α : E → E → H} {r s c₁ C_r : ℝ}
    (hΩ : MeasurableSet Ω) (hΩI : MeasurableSet Ω_I) (hdisj : Disjoint Ω Ω_I)
    (hc₁ : 0 < c₁)
    (hC_r : ∀ x : E,
      ∫⁻ y in {y : E | r ≤ ‖x - y‖},
        ‖x - y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) ∂(volume : Measure E) ≤
        ENNReal.ofReal C_r)
    (hα_low : ∀ᵐ z ∂((volume.restrict (Ω ∪ Ω_I)).prod (volume.restrict (Ω ∪ Ω_I))),
      z.1 ≠ z.2 → ‖z.1 - z.2‖ < r →
        c₁ * ‖z.1 - z.2‖ ^ (-((Module.finrank ℝ E : ℝ) / 2 + s)) ≤ ‖α z.1 z.2‖)
    {u : E → ℝ}
    (hu_mem : AEStronglyMeasurable u ((volume : Measure E).restrict (Ω ∪ Ω_I)))
    (hu_compl : ∀ᵐ x ∂(volume : Measure E).restrict Ωᶜ, u x = 0) :
    ENNReal.ofReal (c₁ ^ 2) * gagliardoEnergy 2 s (Ω ∪ Ω_I) u ≤
      (∫⁻ z : E × E, ‖nonlocalGrad α u z.1 z.2‖ₑ ^ (2 : ℝ)
        ∂((volume.restrict (Ω ∪ Ω_I)).prod (volume.restrict (Ω ∪ Ω_I)))) +
        ENNReal.ofReal (c₁ ^ 2 * (4 * C_r)) *
          ∫⁻ x in Ω, ‖u x‖ₑ ^ (2 : ℝ) ∂(volume : Measure E) := by
  set S := Ω ∪ Ω_I
  set ν := (volume : Measure E).restrict S
  set ν2 := ν.prod ν
  have hu_all : AEStronglyMeasurable u (volume : Measure E) :=
    aemeasurable_univ_of_restrict_union hΩ hΩI hu_mem hu_compl
  let v : E → ℝ := Ω.indicator (hu_all.mk u)
  have hv_meas : Measurable v := (hu_all.measurable_mk).indicator hΩ
  have hu_eq_v : u =ᵐ[(volume : Measure E)] v := by
    have hae_mk : u =ᵐ[(volume : Measure E)] hu_all.mk u := hu_all.ae_eq_mk
    refine ae_eq_of_restrict_compl hΩ ?_ ?_
    · filter_upwards [ae_restrict_mem hΩ, ae_mono Measure.restrict_le_self hae_mk] with x hx hmk
      simpa [v, hx] using hmk
    · filter_upwards [ae_restrict_mem hΩ.compl, hu_compl] with x hx hx0
      simp only [v, Set.indicator_of_notMem hx, hx0]
  have hu_eq_S : u =ᵐ[ν] v := ae_mono Measure.restrict_le_self hu_eq_v
  have hu_eq_Ω : u =ᵐ[volume.restrict Ω] v := ae_mono Measure.restrict_le_self hu_eq_v
  have hgu : gagliardoEnergy 2 s S u = gagliardoEnergy 2 s S v := gagliardoEnergy_congr_ae hu_eq_S
  have hl2 : ∫⁻ x in Ω, ‖u x‖ₑ ^ (2 : ℝ) ∂volume = ∫⁻ x in Ω, ‖v x‖ₑ ^ (2 : ℝ) ∂volume :=
    lintegral_congr_ae (hu_eq_Ω.mono fun x hx ↦ by dsimp only; rw [hx])
  have hgrad_eq : ∫⁻ z : E × E, ‖nonlocalGrad α u z.1 z.2‖ₑ ^ (2 : ℝ) ∂ν2 =
      ∫⁻ z : E × E, ‖nonlocalGrad α v z.1 z.2‖ₑ ^ (2 : ℝ) ∂ν2 := by
    have hfst := (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν)).ae hu_eq_S
    have hsnd := (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν)).ae hu_eq_S
    refine lintegral_congr_ae ?_
    filter_upwards [hfst, hsnd] with z hz1 hz2
    simp only [nonlocalGrad_apply, hz1, hz2]
  rw [hgu, hl2, hgrad_eq, gagliardoEnergy_eq_lintegral_prod s hv_meas.aestronglyMeasurable]
  let d : ℝ := (Module.finrank ℝ E : ℝ)
  let G : E × E → ℝ≥0∞ := fun z ↦ ‖v z.1 - v z.2‖ₑ ^ (2 : ℝ) / ‖z.1 - z.2‖ₑ ^ (d + 2 * s)
  let A : Set (E × E) := {z : E × E | ‖z.1 - z.2‖ < r}
  have hA : MeasurableSet A :=
    (isOpen_lt (continuous_fst.sub continuous_snd).norm continuous_const).measurableSet
  have hsplit : ∫⁻ z : E × E, G z ∂ν2 =
      (∫⁻ z in A, G z ∂ν2) + ∫⁻ z in Aᶜ, G z ∂ν2 :=
    (lintegral_add_compl G hA).symm
  have hpart1 : ENNReal.ofReal (c₁ ^ 2) * ∫⁻ z in A, G z ∂ν2 ≤
      ∫⁻ z : E × E, ‖nonlocalGrad α v z.1 z.2‖ₑ ^ (2 : ℝ) ∂ν2 := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hfst := (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν)).ae hu_eq_S
    have hsnd := (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν)).ae hu_eq_S
    have hmono_A : ∫⁻ z in A, ENNReal.ofReal (c₁ ^ 2) * G z ∂ν2 ≤
        ∫⁻ z in A, ‖nonlocalGrad α v z.1 z.2‖ₑ ^ (2 : ℝ) ∂ν2 := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem hA, ae_mono Measure.restrict_le_self hα_low,
        ae_mono Measure.restrict_le_self hfst, ae_mono Measure.restrict_le_self hsnd] with
          z hzA hαz _ _
      rcases eq_or_ne z.1 z.2 with hdiag | hne
      · simp [G, hdiag, nonlocalGrad_apply, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
      · have hpos : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        have hlow := hαz hne hzA
        have he_low : ENNReal.ofReal c₁ * ‖z.1 - z.2‖ₑ ^ (-(d / 2 + s)) ≤ ‖α z.1 z.2‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos,
            ← ENNReal.ofReal_mul hc₁.le]
          exact ENNReal.ofReal_le_ofReal hlow
        have hsq : ENNReal.ofReal (c₁ ^ 2) / ‖z.1 - z.2‖ₑ ^ (d + 2 * s) ≤
            ‖α z.1 z.2‖ₑ ^ (2 : ℝ) := by
          have h1 := ENNReal.rpow_le_rpow he_low (by norm_num : (0 : ℝ) ≤ 2)
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.rpow_two, ENNReal.rpow_two,
            ← ENNReal.ofReal_pow hc₁.le 2, ← ENNReal.rpow_two,
            enorm_rpow_sq_eq_inv (z.1 - z.2) s, mul_comm (ENNReal.ofReal (c₁ ^ 2)),
            ← ENNReal.div_eq_inv_mul] at h1
          exact h1
        rw [nonlocalGrad_sq_enorm_eq_mul, mul_div_assoc', mul_comm (ENNReal.ofReal (c₁ ^ 2)),
          ← mul_div_assoc']
        exact mul_le_mul_right hsq _
    exact hmono_A.trans
      ((lintegral_mono_set (subset_univ A)).trans_eq (by rw [Measure.restrict_univ]))
  have hpart2 : ∫⁻ z in Aᶜ, G z ∂ν2 ≤
      4 * ENNReal.ofReal C_r * ∫⁻ x in Ω, ‖v x‖ₑ ^ (2 : ℝ) ∂volume := by
    let T : E → E → ℝ≥0∞ := fun x y ↦
      if r ≤ ‖x - y‖ then ‖x - y‖ₑ ^ (-(d + 2 * s)) else 0
    have hT_meas : Measurable (Function.uncurry T) := by
      have hm_set : MeasurableSet {z : E × E | r ≤ ‖z.1 - z.2‖} :=
        (isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm).measurableSet
      exact Measurable.ite hm_set
        (((measurable_fst.sub measurable_snd).eNorm).pow_const _) measurable_const
    have hT_symm : ∀ x y : E, T x y = T y x := fun x y ↦ by
      simp only [T, norm_sub_rev, eNorm_sub_rev]
    have hAc_le : ∀ z : E × E, Aᶜ.indicator G z ≤
        (2 * ‖v z.1‖ₑ ^ (2 : ℝ)) * T z.1 z.2 + (2 * ‖v z.2‖ₑ ^ (2 : ℝ)) * T z.1 z.2 := by
      intro z
      by_cases hz : z ∈ Aᶜ
      · have hz' : r ≤ ‖z.1 - z.2‖ := by simpa [A] using hz
        rw [Set.indicator_of_mem hz]
        have hsub := enorm_sub_sq_le (v z.1) (v z.2)
        have hdiv : G z ≤ (2 * (‖v z.1‖ₑ ^ (2 : ℝ) + ‖v z.2‖ₑ ^ (2 : ℝ))) /
            ‖z.1 - z.2‖ₑ ^ (d + 2 * s) :=
          ENNReal.div_le_div_right hsub _
        refine hdiv.trans_eq ?_
        rw [enorm_rpow_div_eq_mul_neg, show T z.1 z.2 = ‖z.1 - z.2‖ₑ ^ (-(d + 2 * s)) by
          simp [T, hz']]
        ring
      · rw [Set.indicator_of_notMem hz]
        exact bot_le
    have hl_S_eq : ∫⁻ x in S, ‖v x‖ₑ ^ (2 : ℝ) ∂volume =
        ∫⁻ x in Ω, ‖v x‖ₑ ^ (2 : ℝ) ∂volume := by
      rw [show S = Ω ∪ Ω_I from rfl, Measure.restrict_union hdisj hΩI, lintegral_add_measure]
      have hI0 : ∫⁻ x in Ω_I, ‖v x‖ₑ ^ (2 : ℝ) ∂volume = 0 := by
        refine (setLIntegral_congr_fun hΩI fun x hx ↦ ?_).trans lintegral_zero
        have hxΩ : x ∉ Ω := disjoint_left.mp hdisj.symm hx
        simp [v, hxΩ, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [hI0, add_zero]
    have hinner_T : ∀ x : E,
        ∫⁻ y : E, (2 * ‖v x‖ₑ ^ (2 : ℝ)) * T x y ∂ν ≤
          (2 * ‖v x‖ₑ ^ (2 : ℝ)) * ENNReal.ofReal C_r := fun x ↦ by
      have hc : 2 * ‖v x‖ₑ ^ (2 : ℝ) ≠ ⊤ := ENNReal.mul_ne_top (by norm_num)
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_lt_top.ne)
      rw [lintegral_const_mul' _ _ hc]
      gcongr
      have hT_le : ∫⁻ y : E, T x y ∂ν ≤
          ∫⁻ y in {y : E | r ≤ ‖x - y‖}, ‖x - y‖ₑ ^ (-(d + 2 * s)) ∂volume := by
        have h1 : ∫⁻ y : E, T x y ∂ν ≤ ∫⁻ y : E, T x y ∂volume :=
          lintegral_mono' Measure.restrict_le_self le_rfl
        refine h1.trans_eq ?_
        have hm_y : MeasurableSet {y : E | r ≤ ‖x - y‖} :=
          (isClosed_le continuous_const (continuous_const.sub continuous_id).norm).measurableSet
        rw [← lintegral_indicator hm_y]
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : r ≤ ‖x - y‖
        · simp [T, hy]
        · simp [T, hy]
      exact hT_le.trans (hC_r x)
    have hterm_fst : ∀ (f : E → E → ℝ≥0∞), (∀ x y, f x y = T x y) →
        ∫⁻ x : E, ∫⁻ y : E, (2 * ‖v x‖ₑ ^ (2 : ℝ)) * f x y ∂ν ∂ν ≤
          2 * ENNReal.ofReal C_r * ∫⁻ x in Ω, ‖v x‖ₑ ^ (2 : ℝ) ∂volume := by
      intro f hf
      calc ∫⁻ x : E, ∫⁻ y : E, (2 * ‖v x‖ₑ ^ (2 : ℝ)) * f x y ∂ν ∂ν
          = ∫⁻ x : E, ∫⁻ y : E, (2 * ‖v x‖ₑ ^ (2 : ℝ)) * T x y ∂ν ∂ν := by
            refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ by rw [hf x y]
        _ ≤ ∫⁻ x : E, (2 * ‖v x‖ₑ ^ (2 : ℝ)) * ENNReal.ofReal C_r ∂ν := lintegral_mono hinner_T
        _ = 2 * ENNReal.ofReal C_r * ∫⁻ x in S, ‖v x‖ₑ ^ (2 : ℝ) ∂volume := by
            rw [lintegral_mul_const'' _ ((hv_meas.eNorm.pow_const 2).const_mul 2).aemeasurable,
              lintegral_const_mul' _ _ (by norm_num)]
            change ((2 : ℝ≥0∞) * ∫⁻ x in S, ‖v x‖ₑ ^ (2 : ℝ) ∂volume) * ENNReal.ofReal C_r = _
            ring
        _ = 2 * ENNReal.ofReal C_r * ∫⁻ x in Ω, ‖v x‖ₑ ^ (2 : ℝ) ∂volume := by rw [hl_S_eq]
    have hm1 : Measurable (fun z : E × E ↦ (2 * ‖v z.1‖ₑ ^ (2 : ℝ)) * T z.1 z.2) :=
      (measurable_const.mul ((hv_meas.comp measurable_fst).eNorm.pow_const 2)).mul hT_meas
    have hm2 : Measurable (fun z : E × E ↦ (2 * ‖v z.2‖ₑ ^ (2 : ℝ)) * T z.1 z.2) :=
      (measurable_const.mul ((hv_meas.comp measurable_snd).eNorm.pow_const 2)).mul hT_meas
    have hterm1 : ∫⁻ z : E × E, (2 * ‖v z.1‖ₑ ^ (2 : ℝ)) * T z.1 z.2 ∂ν2 ≤
        2 * ENNReal.ofReal C_r * ∫⁻ x in Ω, ‖v x‖ₑ ^ (2 : ℝ) ∂volume := by
      rw [lintegral_prod _ hm1.aemeasurable]
      exact hterm_fst T fun _ _ ↦ rfl
    have hterm2 : ∫⁻ z : E × E, (2 * ‖v z.2‖ₑ ^ (2 : ℝ)) * T z.1 z.2 ∂ν2 ≤
        2 * ENNReal.ofReal C_r * ∫⁻ x in Ω, ‖v x‖ₑ ^ (2 : ℝ) ∂volume := by
      rw [lintegral_prod_symm _ hm2.aemeasurable]
      exact hterm_fst (fun y x ↦ T x y) fun x y ↦ hT_symm y x
    calc ∫⁻ z in Aᶜ, G z ∂ν2
        = ∫⁻ z : E × E, Aᶜ.indicator G z ∂ν2 := (lintegral_indicator hA.compl G).symm
      _ ≤ ∫⁻ z : E × E,
            ((2 * ‖v z.1‖ₑ ^ (2 : ℝ)) * T z.1 z.2 +
              (2 * ‖v z.2‖ₑ ^ (2 : ℝ)) * T z.1 z.2) ∂ν2 := lintegral_mono hAc_le
      _ = (∫⁻ z : E × E, (2 * ‖v z.1‖ₑ ^ (2 : ℝ)) * T z.1 z.2 ∂ν2) +
            (∫⁻ z : E × E, (2 * ‖v z.2‖ₑ ^ (2 : ℝ)) * T z.1 z.2 ∂ν2) :=
          lintegral_add_left hm1 _
      _ ≤ 2 * ENNReal.ofReal C_r * ∫⁻ x in Ω, ‖v x‖ₑ ^ (2 : ℝ) ∂volume +
            2 * ENNReal.ofReal C_r * ∫⁻ x in Ω, ‖v x‖ₑ ^ (2 : ℝ) ∂volume :=
          add_le_add hterm1 hterm2
      _ = 4 * ENNReal.ofReal C_r * ∫⁻ x in Ω, ‖v x‖ₑ ^ (2 : ℝ) ∂volume := by ring
  calc ENNReal.ofReal (c₁ ^ 2) * ∫⁻ z : E × E, G z ∂ν2
      = ENNReal.ofReal (c₁ ^ 2) * ∫⁻ z in A, G z ∂ν2 +
          ENNReal.ofReal (c₁ ^ 2) * ∫⁻ z in Aᶜ, G z ∂ν2 := by
        rw [hsplit, mul_add]
    _ ≤ (∫⁻ z : E × E, ‖nonlocalGrad α v z.1 z.2‖ₑ ^ (2 : ℝ) ∂ν2) +
          ENNReal.ofReal (c₁ ^ 2) *
            (4 * ENNReal.ofReal C_r * ∫⁻ x in Ω, ‖v x‖ₑ ^ (2 : ℝ) ∂volume) := by
        gcongr
    _ = (∫⁻ z : E × E, ‖nonlocalGrad α v z.1 z.2‖ₑ ^ (2 : ℝ) ∂ν2) +
          ENNReal.ofReal (c₁ ^ 2 * (4 * C_r)) * ∫⁻ x in Ω, ‖v x‖ₑ ^ (2 : ℝ) ∂volume := by
        rw [← mul_assoc, ← mul_assoc, ENNReal.ofReal_mul (sq_nonneg c₁),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        ring

/-- Lower bound comparing `TauCeti.gagliardoEnergy 2 s (Ω ∪ Ω_I) u` against the
$L^2((\Omega \cup \Omega_I)^2)$ norm squared of `nonlocalGrad α u` plus an $L^2(\Omega)$ tail
term when the fractional lower bound `c₁ * ‖z.1 - z.2‖^{-(d/2 + s)} ≤ ‖α z.1 z.2‖` holds only
inside the ball `‖z.1 - z.2‖ < r` (`0 < r`). -/
theorem gagliardoEnergy_le_nonlocalGrad_sq_add_of_local_fractional {Ω Ω_I : Set E}
    {α : E → E → H} {r s c₁ : ℝ} (hΩ : MeasurableSet Ω) (hΩI : MeasurableSet Ω_I)
    (hdisj : Disjoint Ω Ω_I) (hr : 0 < r) (hs : 0 < s) (hc₁ : 0 < c₁)
    (hα_low : ∀ᵐ z ∂((volume.restrict (Ω ∪ Ω_I)).prod (volume.restrict (Ω ∪ Ω_I))),
      z.1 ≠ z.2 → ‖z.1 - z.2‖ < r →
        c₁ * ‖z.1 - z.2‖ ^ (-((Module.finrank ℝ E : ℝ) / 2 + s)) ≤ ‖α z.1 z.2‖)
    {u : E → ℝ}
    (hu_mem : AEStronglyMeasurable u ((volume : Measure E).restrict (Ω ∪ Ω_I)))
    (hu_compl : ∀ᵐ x ∂(volume : Measure E).restrict Ωᶜ, u x = 0) :
    ∃ C_trunc : ℝ, 0 ≤ C_trunc ∧
      ENNReal.ofReal (c₁ ^ 2) * gagliardoEnergy 2 s (Ω ∪ Ω_I) u ≤
        (∫⁻ z : E × E, ‖nonlocalGrad α u z.1 z.2‖ₑ ^ (2 : ℝ)
          ∂((volume.restrict (Ω ∪ Ω_I)).prod (volume.restrict (Ω ∪ Ω_I)))) +
          ENNReal.ofReal (c₁ ^ 2 * C_trunc) *
            ∫⁻ x in Ω, ‖u x‖ₑ ^ (2 : ℝ) ∂(volume : Measure E) := by
  obtain ⟨C_r, hC_r_nn, hC_r⟩ := exists_rpow_tail_bound (E := E) hr hs
  exact ⟨4 * C_r, mul_nonneg (by norm_num) hC_r_nn,
    gagliardoEnergy_le_nonlocalGrad_sq_add_of_local_fractional_of_bound hΩ hΩI hdisj hc₁ hC_r
      hα_low hu_mem hu_compl⟩

/-- Equivalence of `MemLp (nonlocalGrad α u) 2 (S × S)` and finiteness of `gagliardoEnergy 2 s
Set.univ u` for `u ∈ L²(S)` vanishing a.e. on `Ωᶜ`, under fractional kernel scaling (with the lower
bound required only on `{z | ‖z.1 - z.2‖ < r}`) and a collar separation `δ > 0`. -/
theorem memLp_nonlocalGrad_iff_gagliardoEnergy_ne_top {Ω Ω_I : Set E} {α : E → E → H}
    {δ r s c₁ c₂ : ℝ} (hΩ : MeasurableSet Ω) (hΩI : MeasurableSet Ω_I) (hdisj : Disjoint Ω Ω_I)
    (hδ : 0 < δ) (hr : 0 < r) (hs : 0 < s) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hcollar : ∀ x ∈ Ω, ∀ y ∉ Ω ∪ Ω_I, δ ≤ ‖x - y‖)
    (hα_meas : AEStronglyMeasurable (Function.uncurry α)
      ((volume.restrict (Ω ∪ Ω_I)).prod (volume.restrict (Ω ∪ Ω_I))))
    (hα_bounds : ∀ᵐ z ∂((volume.restrict (Ω ∪ Ω_I)).prod (volume.restrict (Ω ∪ Ω_I))),
      z.1 ≠ z.2 →
        (‖z.1 - z.2‖ < r →
          c₁ * ‖z.1 - z.2‖ ^ (-((Module.finrank ℝ E : ℝ) / 2 + s)) ≤ ‖α z.1 z.2‖) ∧
        ‖α z.1 z.2‖ ≤ c₂ * ‖z.1 - z.2‖ ^ (-((Module.finrank ℝ E : ℝ) / 2 + s)))
    {u : E → ℝ} (hu_mem : MemLp u 2 ((volume : Measure E).restrict (Ω ∪ Ω_I)))
    (hu_compl : ∀ᵐ x ∂(volume : Measure E).restrict Ωᶜ, u x = 0) :
    MemLp (fun z : E × E ↦ nonlocalGrad α u z.1 z.2) 2
        ((volume.restrict (Ω ∪ Ω_I)).prod (volume.restrict (Ω ∪ Ω_I))) ↔
      gagliardoEnergy 2 s Set.univ u ≠ ⊤ := by
  set S := Ω ∪ Ω_I
  set ν := (volume : Measure E).restrict S
  set ν2 := ν.prod ν
  have hu1 : AEStronglyMeasurable (fun z : E × E ↦ u z.1) ν2 :=
    hu_mem.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν))
  have hu2 : AEStronglyMeasurable (fun z : E × E ↦ u z.2) ν2 :=
    hu_mem.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν))
  have hmeas : AEStronglyMeasurable (fun z : E × E ↦ nonlocalGrad α u z.1 z.2) ν2 :=
    ((hu2.sub hu1).smul hα_meas).neg
  have h2 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have h2top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have hgrad_iff : MemLp (fun z : E × E ↦ nonlocalGrad α u z.1 z.2) 2 ν2 ↔
      ∫⁻ z : E × E, ‖nonlocalGrad α u z.1 z.2‖ₑ ^ (2 : ℝ) ∂ν2 ≠ ⊤ := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal h2 h2top hmeas, ENNReal.toReal_ofNat]
    exact ⟨fun h htop ↦ by
        rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at h
        exact lt_irrefl ⊤ h,
      fun h ↦ ENNReal.rpow_lt_top_of_nonneg (by norm_num) h⟩
  rw [hgrad_iff]
  obtain ⟨C_trunc, _, hlow⟩ := gagliardoEnergy_le_nonlocalGrad_sq_add_of_local_fractional
    hΩ hΩI hdisj hr hs hc₁ (hα_bounds.mono fun z hz hne hlt ↦ (hz hne).1 hlt)
    hu_mem.aestronglyMeasurable hu_compl
  have hup := lintegral_nonlocalGrad_sq_le_of_fractional hc₂.le
    (hα_bounds.mono fun z hz h ↦ (hz h).2) hu_mem.aestronglyMeasurable
  obtain ⟨C_tail, _, htail⟩ := gagliardoEnergy_univ_le_union_add hΩ hΩI hdisj hδ hs hcollar
    hu_mem.aestronglyMeasurable hu_compl
  have hu_L2_fin : ∫⁻ x in Ω, ‖u x‖ₑ ^ (2 : ℝ) ∂volume ≠ ⊤ := by
    have hΩ_lt :=
      (hu_mem.mono_measure (Measure.restrict_mono subset_union_left le_rfl)).eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2 h2top
      (hu_mem.aestronglyMeasurable.mono_measure (Measure.restrict_mono subset_union_left le_rfl)),
      ENNReal.toReal_ofNat] at hΩ_lt
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hΩ_lt
    exact lt_irrefl ⊤ hΩ_lt
  constructor
  · intro hfin
    have hgS_fin : gagliardoEnergy 2 s S u ≠ ⊤ := by
      intro htop
      have hc1_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (c₁ ^ 2) :=
        ENNReal.ofReal_pos.mpr (sq_pos_of_pos hc₁)
      have hprod_top : ENNReal.ofReal (c₁ ^ 2) * gagliardoEnergy 2 s S u = ⊤ := by
        rw [htop, ENNReal.mul_top hc1_pos.ne']
      rw [hprod_top] at hlow
      have hrhs_ne_top :
          (∫⁻ z : E × E, ‖nonlocalGrad α u z.1 z.2‖ₑ ^ (2 : ℝ) ∂ν2) +
            ENNReal.ofReal (c₁ ^ 2 * C_trunc) * ∫⁻ x in Ω, ‖u x‖ₑ ^ (2 : ℝ) ∂volume ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu_L2_fin⟩
      exact hrhs_ne_top (top_le_iff.mp hlow)
    exact ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨hgS_fin, ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) hu_L2_fin⟩) htail
  · intro huniv_fin
    have hgS_fin : gagliardoEnergy 2 s S u ≠ ⊤ :=
      ne_top_of_le_ne_top huniv_fin (gagliardoEnergy_mono (subset_univ S) u)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgS_fin) hup

/-- Characterization of `MemWspZero 2 s Ω u` in terms of `MemLp u 2 (volume.restrict S)` and
`MemLp (nonlocalGrad α u) 2 (S × S)` under fractional kernel scaling (lower bound on
`{z | ‖z.1 - z.2‖ < r}`) and collar separation. -/
theorem mem_nonlocalEnergySpace_iff_memWspZero {Ω Ω_I : Set E} {α : E → E → H}
    {δ r s c₁ c₂ : ℝ} (hΩ : MeasurableSet Ω) (hΩI : MeasurableSet Ω_I) (hdisj : Disjoint Ω Ω_I)
    (hδ : 0 < δ) (hr : 0 < r) (hs : 0 < s) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hcollar : ∀ x ∈ Ω, ∀ y ∉ Ω ∪ Ω_I, δ ≤ ‖x - y‖)
    (hα_meas : AEStronglyMeasurable (Function.uncurry α)
      ((volume.restrict (Ω ∪ Ω_I)).prod (volume.restrict (Ω ∪ Ω_I))))
    (hα_bounds : ∀ᵐ z ∂((volume.restrict (Ω ∪ Ω_I)).prod (volume.restrict (Ω ∪ Ω_I))),
      z.1 ≠ z.2 →
        (‖z.1 - z.2‖ < r →
          c₁ * ‖z.1 - z.2‖ ^ (-((Module.finrank ℝ E : ℝ) / 2 + s)) ≤ ‖α z.1 z.2‖) ∧
        ‖α z.1 z.2‖ ≤ c₂ * ‖z.1 - z.2‖ ^ (-((Module.finrank ℝ E : ℝ) / 2 + s)))
    {u : E → ℝ} (hu_compl : ∀ᵐ x ∂(volume : Measure E).restrict Ωᶜ, u x = 0) :
    MemWspZero 2 s Ω u ↔
      MemLp u 2 ((volume : Measure E).restrict (Ω ∪ Ω_I)) ∧
        MemLp (fun z : E × E ↦ nonlocalGrad α u z.1 z.2) 2
          ((volume.restrict (Ω ∪ Ω_I)).prod (volume.restrict (Ω ∪ Ω_I))) := by
  have hS : MeasurableSet (Ω ∪ Ω_I) := hΩ.union hΩI
  have hmemLp_iff : MemLp u (ENNReal.ofReal 2) ((volume : Measure E).restrict Set.univ) ↔
      MemLp u 2 ((volume : Measure E).restrict (Ω ∪ Ω_I)) := by
    rw [ENNReal.ofReal_ofNat, Measure.restrict_univ]
    constructor
    · intro h; exact h.mono_measure Measure.restrict_le_self
    · intro h
      have hu_all : AEStronglyMeasurable u (volume : Measure E) :=
        aemeasurable_univ_of_restrict_union hΩ hΩI h.aestronglyMeasurable hu_compl
      have hSc : (fun x ↦ ‖u x‖ₑ) =ᵐ[(volume : Measure E).restrict (Ω ∪ Ω_I)ᶜ] 0 := by
        have hu_Sc : u =ᵐ[(volume : Measure E).restrict (Ω ∪ Ω_I)ᶜ] 0 :=
          ae_mono (Measure.restrict_mono (compl_subset_compl.mpr subset_union_left) le_rfl) hu_compl
        filter_upwards [hu_Sc] with x hx
        simp [hx]
      have h2 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
      have h2top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
      rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal h2 h2top hu_all, ENNReal.toReal_ofNat]
      have hsplit : ∫⁻ x : E, ‖u x‖ₑ ^ (2 : ℝ) ∂volume =
          ∫⁻ x in Ω ∪ Ω_I, ‖u x‖ₑ ^ (2 : ℝ) ∂volume := by
        rw [← lintegral_add_compl (fun x ↦ ‖u x‖ₑ ^ (2 : ℝ)) hS]
        have hzero : ∫⁻ x in (Ω ∪ Ω_I)ᶜ, ‖u x‖ₑ ^ (2 : ℝ) ∂volume = 0 := by
          have hz : (fun x ↦ ‖u x‖ₑ ^ (2 : ℝ)) =ᵐ[volume.restrict (Ω ∪ Ω_I)ᶜ] 0 := by
            filter_upwards [hSc] with x hx
            simp [hx, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
          simpa using lintegral_congr_ae hz
        rw [hzero, add_zero]
      rw [hsplit]
      have hlt := h.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2 h2top h.aestronglyMeasurable,
        ENNReal.toReal_ofNat] at hlt
      have hfin : ∫⁻ x in Ω ∪ Ω_I, ‖u x‖ₑ ^ (2 : ℝ) ∂volume < ⊤ :=
        (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp hlt
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne
  rw [memWspZero_iff, memWsp_iff]
  constructor
  · rintro ⟨⟨hu_univ, hg_fin⟩, _⟩
    have hu_S := hmemLp_iff.mp hu_univ
    refine ⟨hu_S, (memLp_nonlocalGrad_iff_gagliardoEnergy_ne_top hΩ hΩI hdisj hδ hr hs hc₁ hc₂
      hcollar hα_meas hα_bounds hu_S hu_compl).mpr hg_fin⟩
  · rintro ⟨hu_S, hgrad⟩
    refine ⟨⟨hmemLp_iff.mpr hu_S, ?_⟩, hu_compl⟩
    exact (memLp_nonlocalGrad_iff_gagliardoEnergy_ne_top hΩ hΩI hdisj hδ hr hs hc₁ hc₂ hcollar
      hα_meas hα_bounds hu_S hu_compl).mp hgrad

/-- Embedding any `u` with `MemWspZero 2 s Ω u` into `NonlocalEnergySpace Ω Ω_I volume α`. -/
def nonlocalEnergySpaceOfMemWspZero {Ω Ω_I : Set E} {α : E → E → H}
    (hΩ : MeasurableSet Ω) (hΩI : MeasurableSet Ω_I) (hdisj : Disjoint Ω Ω_I)
    (hS_lt : (volume : Measure E) (Ω ∪ Ω_I) < ⊤) {δ r s c₁ c₂ : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (hs : 0 < s) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hcollar : ∀ x ∈ Ω, ∀ y ∉ Ω ∪ Ω_I, δ ≤ ‖x - y‖)
    (hα_meas : AEStronglyMeasurable (Function.uncurry α)
      ((volume.restrict (Ω ∪ Ω_I)).prod (volume.restrict (Ω ∪ Ω_I))))
    (hα_bounds : ∀ᵐ z ∂((volume.restrict (Ω ∪ Ω_I)).prod (volume.restrict (Ω ∪ Ω_I))),
      z.1 ≠ z.2 →
        (‖z.1 - z.2‖ < r →
          c₁ * ‖z.1 - z.2‖ ^ (-((Module.finrank ℝ E : ℝ) / 2 + s)) ≤ ‖α z.1 z.2‖) ∧
        ‖α z.1 z.2‖ ≤ c₂ * ‖z.1 - z.2‖ ^ (-((Module.finrank ℝ E : ℝ) / 2 + s)))
    (u : E → ℝ) (hu : MemWspZero 2 s Ω u) :
    NonlocalEnergySpace Ω Ω_I (volume : Measure E) α :=
  have hmem := (mem_nonlocalEnergySpace_iff_memWspZero hΩ hΩI hdisj hδ hr hs hc₁ hc₂ hcollar
    hα_meas hα_bounds hu.ae_eq_zero_compl).mp hu
  have hu_I : ∀ᵐ x ∂(volume : Measure E).restrict Ω_I, u x = 0 :=
    ae_mono (Measure.restrict_mono hdisj.subset_compl_left le_rfl) hu.ae_eq_zero_compl
  nonlocalEnergySpaceMk hS_lt u hmem.1 hu_I hmem.2

/-- Every element `p : NonlocalEnergySpace Ω Ω_I volume α` has zero-extended `L²(Ω)`
representative `Ω.indicator (nonlocalEnergySpaceToLpOmega p)` in `TauCeti.MemWspZero 2 s Ω`. -/
theorem memWspZero_of_nonlocalEnergySpace {Ω Ω_I : Set E} {α : E → E → H}
    (hΩ : MeasurableSet Ω) (hΩI : MeasurableSet Ω_I) (hdisj : Disjoint Ω Ω_I)
    (hS_pos : 0 < (volume : Measure E) (Ω ∪ Ω_I)) (hS_lt : (volume : Measure E) (Ω ∪ Ω_I) < ⊤)
    {δ r s c₁ c₂ : ℝ} (hδ : 0 < δ) (hr : 0 < r) (hs : 0 < s) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hcollar : ∀ x ∈ Ω, ∀ y ∉ Ω ∪ Ω_I, δ ≤ ‖x - y‖)
    (hα_meas : AEStronglyMeasurable (Function.uncurry α)
      ((volume.restrict (Ω ∪ Ω_I)).prod (volume.restrict (Ω ∪ Ω_I))))
    (hα_bounds : ∀ᵐ z ∂((volume.restrict (Ω ∪ Ω_I)).prod (volume.restrict (Ω ∪ Ω_I))),
      z.1 ≠ z.2 →
        (‖z.1 - z.2‖ < r →
          c₁ * ‖z.1 - z.2‖ ^ (-((Module.finrank ℝ E : ℝ) / 2 + s)) ≤ ‖α z.1 z.2‖) ∧
        ‖α z.1 z.2‖ ≤ c₂ * ‖z.1 - z.2‖ ^ (-((Module.finrank ℝ E : ℝ) / 2 + s)))
    (p : NonlocalEnergySpace Ω Ω_I (volume : Measure E) α) :
    MemWspZero 2 s Ω
      (Ω.indicator (nonlocalEnergySpaceToLpOmega hS_pos hS_lt p : E → ℝ)) := by
  let u_S := nonlocalEnergySpaceToLpS hS_pos hS_lt p
  let u_ind : E → ℝ := Ω.indicator (nonlocalEnergySpaceToLpOmega hS_pos hS_lt p : E → ℝ)
  have h_omega : (nonlocalEnergySpaceToLpOmega hS_pos hS_lt p : E → ℝ) =ᵐ[volume.restrict Ω] u_S :=
    nonlocalEnergySpaceToLpOmega_ae_eq_toLpS hS_pos hS_lt p
  have h_on_Ω : u_ind =ᵐ[volume.restrict Ω] u_S := by
    filter_upwards [ae_restrict_mem hΩ, h_omega] with x hxΩ hx
    simp only [u_ind, Set.indicator_of_mem hxΩ, hx]
  have h_on_I : u_ind =ᵐ[volume.restrict Ω_I] u_S := by
    have hI0 := nonlocalEnergySpaceToLpS_ae_zero_interaction hS_pos hS_lt p
    filter_upwards [ae_mono (Measure.restrict_mono hdisj.subset_compl_left le_rfl)
      (ae_restrict_mem hΩ.compl), hI0] with x hxΩc hx0
    rw [show u_ind x = 0 from Set.indicator_of_notMem hxΩc _, hx0]
  have h_on_S : u_ind =ᵐ[volume.restrict (Ω ∪ Ω_I)] u_S := by
    rw [Filter.EventuallyEq, ae_iff]
    have hle := Measure.restrict_union_le (μ := (volume : Measure E)) Ω Ω_I
    have h1 : (volume.restrict Ω) {x | ¬ u_ind x = u_S x} = 0 := ae_iff.mp h_on_Ω
    have h2 : (volume.restrict Ω_I) {x | ¬ u_ind x = u_S x} = 0 := ae_iff.mp h_on_I
    exact le_antisymm ((hle _).trans (by simp [h1, h2])) bot_le
  have hu_mem : MemLp u_ind 2 (volume.restrict (Ω ∪ Ω_I)) :=
    (Lp.memLp u_S).ae_eq h_on_S.symm
  have hu_compl : ∀ᵐ x ∂volume.restrict Ωᶜ, u_ind x = 0 := by
    filter_upwards [ae_restrict_mem hΩ.compl] with x hx
    exact Set.indicator_of_notMem hx _
  have hgrad_ae : (p.1.snd : E × E → H) =ᵐ[(volume.restrict (Ω ∪ Ω_I)).prod
      (volume.restrict (Ω ∪ Ω_I))] fun z ↦ nonlocalGrad α u_ind z.1 z.2 := by
    have hfst := (Measure.quasiMeasurePreserving_fst
      (μ := volume.restrict (Ω ∪ Ω_I)) (ν := volume.restrict (Ω ∪ Ω_I))).ae h_on_S
    have hsnd := (Measure.quasiMeasurePreserving_snd
      (μ := volume.restrict (Ω ∪ Ω_I)) (ν := volume.restrict (Ω ∪ Ω_I))).ae h_on_S
    refine (nonlocalEnergySpaceToLpS_snd_ae hS_pos hS_lt p).trans ?_
    filter_upwards [hfst, hsnd] with z hz1 hz2
    rw [nonlocalGrad_apply, nonlocalGrad_apply, hz1, hz2]
  have hgrad_mem : MemLp (fun z : E × E ↦ nonlocalGrad α u_ind z.1 z.2) 2
      ((volume.restrict (Ω ∪ Ω_I)).prod (volume.restrict (Ω ∪ Ω_I))) :=
    (Lp.memLp p.1.snd).ae_eq hgrad_ae
  exact (mem_nonlocalEnergySpace_iff_memWspZero hΩ hΩI hdisj hδ hr hs hc₁ hc₂ hcollar hα_meas
    hα_bounds hu_compl).mpr ⟨hu_mem, hgrad_mem⟩

/-- **Two-sided norm equivalence between `NonlocalEnergySpace` and `TauCeti.wspNorm 2 s univ`**.
For every `p ∈ NonlocalEnergySpace Ω Ω_I volume α` with zero-extended `L²(Ω)` representative `u`,
`C_lo * wspNorm 2 s Set.univ u ≤ ‖p‖ ≤ C_hi * wspNorm 2 s Set.univ u` for uniform positive
constants `0 < C_lo ≤ C_hi`. The lower fractional scaling bound is required only inside the
radius `‖z.1 - z.2‖ < r` (`0 < r`), covering finite-range truncated fractional kernels. -/
theorem exists_norm_equiv_wspNorm {Ω Ω_I : Set E} {α : E → E → H}
    (hΩ : MeasurableSet Ω) (hΩI : MeasurableSet Ω_I) (hdisj : Disjoint Ω Ω_I)
    (hS_pos : 0 < (volume : Measure E) (Ω ∪ Ω_I)) (hS_lt : (volume : Measure E) (Ω ∪ Ω_I) < ⊤)
    {δ r s c₁ c₂ : ℝ} (hδ : 0 < δ) (hr : 0 < r) (hs : 0 < s) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂)
    (hcollar : ∀ x ∈ Ω, ∀ y ∉ Ω ∪ Ω_I, δ ≤ ‖x - y‖)
    (hα_meas : AEStronglyMeasurable (Function.uncurry α)
      ((volume.restrict (Ω ∪ Ω_I)).prod (volume.restrict (Ω ∪ Ω_I))))
    (hα_bounds : ∀ᵐ z ∂((volume.restrict (Ω ∪ Ω_I)).prod (volume.restrict (Ω ∪ Ω_I))),
      z.1 ≠ z.2 →
        (‖z.1 - z.2‖ < r →
          c₁ * ‖z.1 - z.2‖ ^ (-((Module.finrank ℝ E : ℝ) / 2 + s)) ≤ ‖α z.1 z.2‖) ∧
        ‖α z.1 z.2‖ ≤ c₂ * ‖z.1 - z.2‖ ^ (-((Module.finrank ℝ E : ℝ) / 2 + s))) :
    ∃ C_lo C_hi : ℝ, 0 < C_lo ∧ C_lo ≤ C_hi ∧
      ∀ p : NonlocalEnergySpace Ω Ω_I (volume : Measure E) α,
        let u : E → ℝ := Ω.indicator (nonlocalEnergySpaceToLpOmega hS_pos hS_lt p : E → ℝ)
        C_lo * wspNorm 2 s Set.univ u ≤ ‖p‖ ∧ ‖p‖ ≤ C_hi * wspNorm 2 s Set.univ u := by
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂
  obtain ⟨C_tail, hC_tail_nn, hC_tail⟩ := setLIntegral_compl_union_rpow_le hδ hs hcollar
  obtain ⟨C_r, hC_r_nn, hC_r⟩ := exists_rpow_tail_bound (E := E) hr hs
  let C_trunc : ℝ := 4 * C_r
  have hC_trunc_nn : 0 ≤ C_trunc := mul_nonneg (by norm_num) hC_r_nn
  set S := Ω ∪ Ω_I
  set a : ℝ := (volume : Measure E).real S
  have ha_pos : 0 < a := ENNReal.toReal_pos hS_pos.ne' hS_lt.ne
  set K_lo : ℝ := min (a / (1 + 2 * C_tail + C_trunc)) (c₁ ^ 2)
  set K_hi : ℝ := max a (c₂ ^ 2)
  have hK_lo_pos : 0 < K_lo :=
    lt_min (div_pos ha_pos (by linarith)) (sq_pos_of_pos hc₁)
  have hK_le : K_lo ≤ K_hi := by
    calc K_lo ≤ c₁ ^ 2 := min_le_right _ _
      _ ≤ c₂ ^ 2 := by nlinarith
      _ ≤ K_hi := le_max_right _ _
  refine ⟨Real.sqrt K_lo, Real.sqrt K_hi, Real.sqrt_pos.mpr hK_lo_pos,
    Real.sqrt_le_sqrt hK_le, fun p ↦ ?_⟩
  dsimp only
  let u_S := nonlocalEnergySpaceToLpS hS_pos hS_lt p
  let u : E → ℝ := Ω.indicator (nonlocalEnergySpaceToLpOmega hS_pos hS_lt p : E → ℝ)
  have h_omega : (nonlocalEnergySpaceToLpOmega hS_pos hS_lt p : E → ℝ) =ᵐ[volume.restrict Ω] u_S :=
    nonlocalEnergySpaceToLpOmega_ae_eq_toLpS hS_pos hS_lt p
  have h_on_Ω : u =ᵐ[volume.restrict Ω] u_S := by
    filter_upwards [ae_restrict_mem hΩ, h_omega] with x hxΩ hx
    simp only [u, Set.indicator_of_mem hxΩ, hx]
  have h_on_I : u =ᵐ[volume.restrict Ω_I] u_S := by
    have hI0 := nonlocalEnergySpaceToLpS_ae_zero_interaction hS_pos hS_lt p
    filter_upwards [ae_mono (Measure.restrict_mono hdisj.subset_compl_left le_rfl)
      (ae_restrict_mem hΩ.compl), hI0] with x hxΩc hx0
    rw [show u x = 0 from Set.indicator_of_notMem hxΩc _, hx0]
  have h_on_S : u =ᵐ[volume.restrict S] u_S := by
    rw [Filter.EventuallyEq, ae_iff]
    have hle := Measure.restrict_union_le (μ := (volume : Measure E)) Ω Ω_I
    have h1 : (volume.restrict Ω) {x | ¬ u x = u_S x} = 0 := ae_iff.mp h_on_Ω
    have h2 : (volume.restrict Ω_I) {x | ¬ u x = u_S x} = 0 := ae_iff.mp h_on_I
    exact le_antisymm ((hle _).trans (by simp [h1, h2])) bot_le
  have hu_mem : MemLp u 2 (volume.restrict S) := (Lp.memLp u_S).ae_eq h_on_S.symm
  have hu_compl : ∀ᵐ x ∂volume.restrict Ωᶜ, u x = 0 := by
    filter_upwards [ae_restrict_mem hΩ.compl] with x hx
    exact Set.indicator_of_notMem hx _
  have hwsp : MemWspZero 2 s Ω u :=
    memWspZero_of_nonlocalEnergySpace hΩ hΩI hdisj hS_pos hS_lt hδ hr hs hc₁ hc₂_pos hcollar
      hα_meas hα_bounds p
  have hnorm_sq := nonlocalEnergySpaceNorm_sq_eq hS_pos hS_lt p
  have h2 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have h2top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have hI_eq : ‖u_S‖ ^ 2 = (∫⁻ x in Ω, ‖u x‖ₑ ^ (2 : ℝ) ∂volume).toReal := by
    have hI_enorm : ‖u_S‖ₑ ^ (2 : ℝ) = ∫⁻ x in Ω, ‖u x‖ₑ ^ (2 : ℝ) ∂volume := by
      have h1 : ‖u_S‖ₑ ^ (2 : ℝ) = ∫⁻ x in Ω ∪ Ω_I, ‖u x‖ₑ ^ (2 : ℝ) ∂volume := by
        rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal h2 h2top
          (Lp.aestronglyMeasurable u_S), ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
          one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
        exact lintegral_congr_ae (h_on_S.symm.mono fun x hx ↦ by dsimp only; rw [hx])
      rw [h1, Measure.restrict_union hdisj hΩI, lintegral_add_measure]
      have hI0 : ∫⁻ x in Ω_I, ‖u x‖ₑ ^ (2 : ℝ) ∂volume = 0 := by
        have hzero : (fun x ↦ ‖u x‖ₑ ^ (2 : ℝ)) =ᵐ[volume.restrict Ω_I] 0 := by
          filter_upwards [ae_mono (Measure.restrict_mono hdisj.subset_compl_left le_rfl)
            (ae_restrict_mem hΩ.compl)] with x hx
          simp [u, Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
        simpa using lintegral_congr_ae hzero
      rw [hI0, add_zero]
    have hr' := congrArg ENNReal.toReal hI_enorm
    rw [← ENNReal.toReal_rpow, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _),
      Real.rpow_two] at hr'
    exact hr'
  have hL2_univ : ∫⁻ x in (Set.univ : Set E), ‖u x‖ₑ ^ (2 : ℝ) ∂volume =
      ∫⁻ x in Ω, ‖u x‖ₑ ^ (2 : ℝ) ∂volume := by
    rw [Measure.restrict_univ, ← lintegral_add_compl (fun x ↦ ‖u x‖ₑ ^ (2 : ℝ)) hΩ]
    have hz : ∫⁻ x in Ωᶜ, ‖u x‖ₑ ^ (2 : ℝ) ∂volume = 0 := by
      have h0 : (fun x ↦ ‖u x‖ₑ ^ (2 : ℝ)) =ᵐ[volume.restrict Ωᶜ] 0 := by
        filter_upwards [ae_restrict_mem hΩ.compl] with x hx
        simp [u, Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
      simpa using lintegral_congr_ae h0
    rw [hz, add_zero]
  have hsnd_eq : ‖p.1.snd‖ₑ ^ (2 : ℝ) =
      ∫⁻ z : E × E, ‖nonlocalGrad α u z.1 z.2‖ₑ ^ (2 : ℝ)
        ∂((volume.restrict S).prod (volume.restrict S)) := by
    have hgrad_ae : (p.1.snd : E × E → H) =ᵐ[(volume.restrict S).prod (volume.restrict S)]
        fun z ↦ nonlocalGrad α u z.1 z.2 := by
      have hfst := (Measure.quasiMeasurePreserving_fst
        (μ := volume.restrict S) (ν := volume.restrict S)).ae h_on_S
      have hsnd := (Measure.quasiMeasurePreserving_snd
        (μ := volume.restrict S) (ν := volume.restrict S)).ae h_on_S
      refine (nonlocalEnergySpaceToLpS_snd_ae hS_pos hS_lt p).trans ?_
      filter_upwards [hfst, hsnd] with z hz1 hz2
      rw [nonlocalGrad_apply, nonlocalGrad_apply, hz1, hz2]
    rw [Lp.eNorm_def, eLpNorm_congr_ae hgrad_ae,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal h2 h2top
        (((Lp.memLp p.1.snd).ae_eq hgrad_ae).aestronglyMeasurable),
      ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num),
      ENNReal.rpow_one]
  have hg_univ_fin : gagliardoEnergy 2 s Set.univ u ≠ ⊤ :=
    hwsp.memWsp_univ.gagliardoEnergy_ne_top
  have hgS_fin : gagliardoEnergy 2 s S u ≠ ⊤ :=
    ne_top_of_le_ne_top hg_univ_fin (gagliardoEnergy_mono (subset_univ S) u)
  have hI_fin : ∫⁻ x in Ω, ‖u x‖ₑ ^ (2 : ℝ) ∂volume ≠ ⊤ := by
    have h1 := hwsp.memWsp_univ.memLp
    rw [ENNReal.ofReal_ofNat, Measure.restrict_univ] at h1
    have hfin := (h1.mono_measure (Measure.restrict_le_self (s := Ω))).eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2 h2top
      (h1.aestronglyMeasurable.mono_measure Measure.restrict_le_self),
      ENNReal.toReal_ofNat] at hfin
    exact ((ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp hfin).ne
  have hlow_en : ENNReal.ofReal (c₁ ^ 2) * gagliardoEnergy 2 s S u ≤
      ‖p.1.snd‖ₑ ^ (2 : ℝ) +
        ENNReal.ofReal (c₁ ^ 2 * C_trunc) * ∫⁻ x in Ω, ‖u x‖ₑ ^ (2 : ℝ) ∂volume := by
    rw [hsnd_eq]
    simpa [C_trunc] using gagliardoEnergy_le_nonlocalGrad_sq_add_of_local_fractional_of_bound
      hΩ hΩI hdisj hc₁ hC_r (hα_bounds.mono fun z hz hne hlt ↦ (hz hne).1 hlt)
      hu_mem.aestronglyMeasurable hu_compl
  have hup_en : ‖p.1.snd‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (c₂ ^ 2) * gagliardoEnergy 2 s S u := by
    rw [hsnd_eq]
    exact lintegral_nonlocalGrad_sq_le_of_fractional hc₂_pos.le
      (hα_bounds.mono fun z hz h ↦ (hz h).2) hu_mem.aestronglyMeasurable
  have hlow_real : c₁ ^ 2 * (gagliardoEnergy 2 s S u).toReal ≤
      ‖p.1.snd‖ ^ 2 +
        c₁ ^ 2 * C_trunc * (∫⁻ x in Ω, ‖u x‖ₑ ^ (2 : ℝ) ∂volume).toReal := by
    have hfin : ‖p.1.snd‖ₑ ^ (2 : ℝ) +
        ENNReal.ofReal (c₁ ^ 2 * C_trunc) * ∫⁻ x in Ω, ‖u x‖ₑ ^ (2 : ℝ) ∂volume ≠ ⊤ :=
      ENNReal.add_ne_top.mpr
        ⟨ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_lt_top.ne,
         ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_fin⟩
    have hr' := ENNReal.toReal_mono hfin hlow_en
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg c₁),
      ENNReal.toReal_add (ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_lt_top.ne)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_fin),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg c₁) hC_trunc_nn),
      ← ENNReal.toReal_rpow, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _),
      Real.rpow_two] at hr'
    exact hr'
  have hup_real : ‖p.1.snd‖ ^ 2 ≤ c₂ ^ 2 * (gagliardoEnergy 2 s S u).toReal := by
    have hfin : ENNReal.ofReal (c₂ ^ 2) * gagliardoEnergy 2 s S u ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgS_fin
    have hr' := ENNReal.toReal_mono hfin hup_en
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg c₂), ← ENNReal.toReal_rpow,
      ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), Real.rpow_two] at hr'
    exact hr'
  have htail_en := gagliardoEnergy_univ_le_union_add_of_bound hΩ hΩI hdisj hC_tail
    hu_mem.aestronglyMeasurable hu_compl
  have htail_fin : gagliardoEnergy 2 s S u +
      2 * ENNReal.ofReal C_tail * ∫⁻ x in Ω, ‖u x‖ₑ ^ (2 : ℝ) ∂volume ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hgS_fin, ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) hI_fin⟩
  have hguniv_le : (gagliardoEnergy 2 s Set.univ u).toReal ≤
      (gagliardoEnergy 2 s S u).toReal +
        2 * C_tail * (∫⁻ x in Ω, ‖u x‖ₑ ^ (2 : ℝ) ∂volume).toReal := by
    have hr' := ENNReal.toReal_mono htail_fin htail_en
    rw [ENNReal.toReal_add hgS_fin (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) hI_fin),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal hC_tail_nn] at hr'
    exact hr'
  have hgS_le_univ : (gagliardoEnergy 2 s S u).toReal ≤ (gagliardoEnergy 2 s Set.univ u).toReal :=
    ENNReal.toReal_mono hg_univ_fin (gagliardoEnergy_mono (subset_univ S) u)
  set I_L2 := (∫⁻ x in Ω, ‖u x‖ₑ ^ (2 : ℝ) ∂volume).toReal
  set G_S := (gagliardoEnergy 2 s S u).toReal
  set G_univ := (gagliardoEnergy 2 s Set.univ u).toReal
  have hI_nn : 0 ≤ I_L2 := ENNReal.toReal_nonneg
  have hGS_nn : 0 ≤ G_S := ENNReal.toReal_nonneg
  have hwsp_sq : wspNorm 2 s Set.univ u ^ 2 = I_L2 + G_univ := by
    rw [wspNorm_def, hL2_univ, ← Real.rpow_natCast _ 2, ← Real.rpow_mul ENNReal.toReal_nonneg,
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one,
      ENNReal.toReal_add hI_fin hg_univ_fin]
  have hp_sq_lo : K_lo * wspNorm 2 s Set.univ u ^ 2 ≤ ‖p‖ ^ 2 := by
    have hk1 : K_lo ≤ a / (1 + 2 * C_tail + C_trunc) := min_le_left _ _
    have hk2 : K_lo ≤ c₁ ^ 2 := min_le_right _ _
    have hdenom : 0 < 1 + 2 * C_tail + C_trunc := by linarith
    have hk1' : K_lo * (1 + 2 * C_tail + C_trunc) ≤ a := (le_div_iff₀ hdenom).mp hk1
    have hGS_bound : K_lo * G_S ≤ ‖p.1.snd‖ ^ 2 + K_lo * C_trunc * I_L2 := by
      have hc1_sq_pos : 0 < c₁ ^ 2 := sq_pos_of_pos hc₁
      have hdiv_GS : G_S ≤ ‖p.1.snd‖ ^ 2 / c₁ ^ 2 + C_trunc * I_L2 := by
        calc G_S = (c₁ ^ 2 * G_S) / c₁ ^ 2 := by field_simp [hc1_sq_pos.ne']
          _ ≤ (‖p.1.snd‖ ^ 2 + c₁ ^ 2 * C_trunc * I_L2) / c₁ ^ 2 :=
            div_le_div_of_nonneg_right hlow_real hc1_sq_pos.le
          _ = ‖p.1.snd‖ ^ 2 / c₁ ^ 2 + C_trunc * I_L2 := by field_simp [hc1_sq_pos.ne']
      calc K_lo * G_S
          ≤ K_lo * (‖p.1.snd‖ ^ 2 / c₁ ^ 2 + C_trunc * I_L2) :=
            mul_le_mul_of_nonneg_left hdiv_GS hK_lo_pos.le
        _ = (K_lo / c₁ ^ 2) * ‖p.1.snd‖ ^ 2 + K_lo * C_trunc * I_L2 := by ring
        _ ≤ 1 * ‖p.1.snd‖ ^ 2 + K_lo * C_trunc * I_L2 := by
            have hK_div : K_lo / c₁ ^ 2 ≤ 1 := (div_le_one hc1_sq_pos).mpr hk2
            gcongr
        _ = ‖p.1.snd‖ ^ 2 + K_lo * C_trunc * I_L2 := by ring
    calc K_lo * wspNorm 2 s Set.univ u ^ 2
        = K_lo * (I_L2 + G_univ) := by rw [hwsp_sq]
      _ ≤ K_lo * (I_L2 + (G_S + 2 * C_tail * I_L2)) :=
          mul_le_mul_of_nonneg_left (by linarith) hK_lo_pos.le
      _ = K_lo * (1 + 2 * C_tail) * I_L2 + K_lo * G_S := by ring
      _ ≤ K_lo * (1 + 2 * C_tail) * I_L2 + (‖p.1.snd‖ ^ 2 + K_lo * C_trunc * I_L2) := by
          gcongr
      _ = K_lo * (1 + 2 * C_tail + C_trunc) * I_L2 + ‖p.1.snd‖ ^ 2 := by ring
      _ ≤ a * I_L2 + ‖p.1.snd‖ ^ 2 := by gcongr
      _ = a * ‖u_S‖ ^ 2 + ‖p.1.snd‖ ^ 2 := by rw [hI_eq]
      _ = ‖p‖ ^ 2 := hnorm_sq.symm
  have hp_sq_hi : ‖p‖ ^ 2 ≤ K_hi * wspNorm 2 s Set.univ u ^ 2 := by
    have hk1 : a ≤ K_hi := le_max_left _ _
    have hk2 : c₂ ^ 2 ≤ K_hi := le_max_right _ _
    calc ‖p‖ ^ 2
        = a * ‖u_S‖ ^ 2 + ‖p.1.snd‖ ^ 2 := hnorm_sq
      _ ≤ a * I_L2 + c₂ ^ 2 * G_S := by rw [hI_eq]; linarith
      _ ≤ K_hi * I_L2 + K_hi * G_S := by
          exact add_le_add (mul_le_mul_of_nonneg_right hk1 hI_nn)
            (mul_le_mul_of_nonneg_right hk2 hGS_nn)
      _ ≤ K_hi * (I_L2 + G_univ) := by
          have hK_hi_nn : 0 ≤ K_hi := le_trans hK_lo_pos.le hK_le
          linarith [mul_le_mul_of_nonneg_left hgS_le_univ hK_hi_nn]
      _ = K_hi * wspNorm 2 s Set.univ u ^ 2 := by rw [hwsp_sq]
  have hwsp_nn : 0 ≤ wspNorm 2 s Set.univ u := wspNorm_nonneg 2 s Set.univ u
  have hK_hi_nn : 0 ≤ K_hi := le_trans hK_lo_pos.le hK_le
  constructor
  · have hmul : (Real.sqrt K_lo * wspNorm 2 s Set.univ u) ^ 2 ≤ ‖p‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hK_lo_pos.le]
      exact hp_sq_lo
    exact (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hwsp_nn) (norm_nonneg p)).mp hmul
  · have hmul : ‖p‖ ^ 2 ≤ (Real.sqrt K_hi * wspNorm 2 s Set.univ u) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hK_hi_nn]
      exact hp_sq_hi
    exact (sq_le_sq₀ (norm_nonneg p) (mul_nonneg (Real.sqrt_nonneg _) hwsp_nn)).mp hmul

/-- Interaction-domain specialization of `exists_norm_equiv_wspNorm` with `Ω_I =
interactionDomain Ω lam` (`0 < lam`), requiring the lower fractional scaling bound only inside the
finite-range horizon `‖z.1 - z.2‖ < lam`. -/
theorem exists_norm_equiv_wspNorm_interactionDomain {Ω : Set E} {α : E → E → H}
    (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) {lam : ℝ} (hlam : 0 < lam)
    (hS_pos : 0 < (volume : Measure E) (Ω ∪ interactionDomain Ω lam))
    {s c₁ c₂ : ℝ} (hs : 0 < s) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂)
    (hα_meas : AEStronglyMeasurable (Function.uncurry α)
      ((volume.restrict (Ω ∪ interactionDomain Ω lam)).prod
        (volume.restrict (Ω ∪ interactionDomain Ω lam))))
    (hα_bounds : ∀ᵐ z ∂((volume.restrict (Ω ∪ interactionDomain Ω lam)).prod
        (volume.restrict (Ω ∪ interactionDomain Ω lam))),
      z.1 ≠ z.2 →
        (‖z.1 - z.2‖ < lam →
          c₁ * ‖z.1 - z.2‖ ^ (-((Module.finrank ℝ E : ℝ) / 2 + s)) ≤ ‖α z.1 z.2‖) ∧
        ‖α z.1 z.2‖ ≤ c₂ * ‖z.1 - z.2‖ ^ (-((Module.finrank ℝ E : ℝ) / 2 + s))) :
    ∃ C_lo C_hi : ℝ, 0 < C_lo ∧ C_lo ≤ C_hi ∧
      ∀ p : NonlocalEnergySpace Ω (interactionDomain Ω lam) (volume : Measure E) α,
        let hS_lt : (volume : Measure E) (Ω ∪ interactionDomain Ω lam) < ⊤ :=
          (isBounded_union_interactionDomain hΩ_bdd lam).measure_lt_top
        let u : E → ℝ := Ω.indicator (nonlocalEnergySpaceToLpOmega hS_pos hS_lt p : E → ℝ)
        C_lo * wspNorm 2 s Set.univ u ≤ ‖p‖ ∧ ‖p‖ ≤ C_hi * wspNorm 2 s Set.univ u := by
  have hS_lt : (volume : Measure E) (Ω ∪ interactionDomain Ω lam) < ⊤ :=
    (isBounded_union_interactionDomain hΩ_bdd lam).measure_lt_top
  have hΩI : MeasurableSet (interactionDomain Ω lam) := measurableSet_interactionDomain hΩ lam
  have hdisj : Disjoint Ω (interactionDomain Ω lam) := disjoint_interactionDomain Ω lam
  have hcollar : ∀ x ∈ Ω, ∀ y ∉ Ω ∪ interactionDomain Ω lam, lam ≤ ‖x - y‖ := by
    intro x hx y hy
    have hnot : y ∉ Metric.ball x lam := fun hb ↦
      hy (biUnion_ball_subset_union_interactionDomain Ω lam (mem_biUnion hx hb))
    rw [Metric.mem_ball, dist_comm, dist_eq_norm, not_lt] at hnot
    exact hnot
  exact exists_norm_equiv_wspNorm hΩ hΩI hdisj hS_pos hS_lt hlam hlam hs hc₁ hc₂ hcollar hα_meas
    hα_bounds

end FractionalSobolev

/-! ### Concrete singular fractional witness on $(\mathbb{R}, \mathrm{volume})$ -/

section FractionalWitness

/-- Benchmark open domain `Ω = (0, 1)` on `ℝ`. -/
def benchFracOmega : Set ℝ := Set.Ioo (0 : ℝ) 1

/-- Benchmark interaction domain `Ω_I = interactionDomain (0, 1) 1` on `ℝ`. -/
def benchFracOmegaI : Set ℝ := interactionDomain benchFracOmega 1

/-- Benchmark singular `s = 1/2` antisymmetric kernel `(y - x) / |y - x| ^ 2` (`0` on diagonal).
-/
def benchFracAlpha (x y : ℝ) : ℝ :=
  if x = y then 0 else (y - x) / |y - x| ^ 2

/-- Compactly supported Lipschitz tent profile `max 0 (1 / 4 - |x - 1 / 2|)` inside `(0, 1)`. -/
def benchFracU (x : ℝ) : ℝ := max 0 (1 / 4 - |x - 1 / 2|)

private lemma benchFracAlpha_antisym : IsAntisymKernel benchFracAlpha := by
  intro x y
  by_cases h : x = y
  · subst h; simp [benchFracAlpha]
  · have hne : y ≠ x := Ne.symm h
    simp only [benchFracAlpha, h, hne, ↓reduceIte, abs_sub_comm]
    ring

private lemma benchFracAlpha_norm_eq {x y : ℝ} (hxy : x ≠ y) :
    ‖benchFracAlpha x y‖ = 1 * ‖x - y‖ ^ (-((Module.finrank ℝ ℝ : ℝ) / 2 + (1 / 2 : ℝ))) := by
  have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
  have hexp : -((Module.finrank ℝ ℝ : ℝ) / 2 + (1 / 2 : ℝ)) = -1 := by rw [hfin]; norm_num
  rw [hexp, Real.rpow_neg_one, one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  simp only [benchFracAlpha, hxy, ↓reduceIte, abs_div, abs_pow, abs_sub_comm y x, abs_abs]
  have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  rw [sq, div_mul_cancel_left₀ hpos.ne']

private lemma benchFracU_lipschitz (x y : ℝ) : |benchFracU x - benchFracU y| ≤ |x - y| := by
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
  rw [show (1 / 4 - |x - 1 / 2|) - (1 / 4 - |y - 1 / 2|) = |y - 1 / 2| - |x - 1 / 2| by ring]
  exact (abs_abs_sub_abs_le _ _).trans_eq (by
    rw [show (y - 1 / 2) - (x - 1 / 2) = -(x - y) by ring, abs_neg])

/-- Non-vacuity witness demonstrating that for the genuinely singular kernel `benchFracAlpha`
(`‖α(x, y)‖ = |x - y|⁻¹`), `benchFracU` yields a nonzero element `p` of
`NonlocalEnergySpace benchFracOmega benchFracOmegaI volume benchFracAlpha` that simultaneously
satisfies `MemWspZero 2 (1 / 2) benchFracOmega`, `0 < wspNorm 2 (1 / 2) Set.univ`, and the
two-sided equivalence `C_lo * wspNorm ≤ ‖p‖ ≤ C_hi * wspNorm`. -/
theorem exists_witness_fractionalSobolev_nonlocalEnergySpace :
    ∃ (p : NonlocalEnergySpace benchFracOmega benchFracOmegaI (volume : Measure ℝ) benchFracAlpha)
      (C_lo C_hi : ℝ),
      IsAntisymKernel benchFracAlpha ∧
      0 < C_lo ∧ C_lo ≤ C_hi ∧
      0 < ‖p‖ ∧
      MemWspZero 2 (1 / 2) benchFracOmega benchFracU ∧
      0 < wspNorm 2 (1 / 2) Set.univ benchFracU ∧
      C_lo * wspNorm 2 (1 / 2) Set.univ benchFracU ≤ ‖p‖ ∧
      ‖p‖ ≤ C_hi * wspNorm 2 (1 / 2) Set.univ benchFracU := by
  have hΩ : MeasurableSet benchFracOmega := measurableSet_Ioo
  have hΩ_bdd : Bornology.IsBounded benchFracOmega := Metric.isBounded_Ioo 0 1
  have hlam : (0 : ℝ) < 1 := one_pos
  have hS_eq : benchFracOmega ∪ benchFracOmegaI = Set.Ioo (-1 : ℝ) 2 := by
    rw [benchFracOmegaI, union_interactionDomain_eq_biUnion _ hlam, benchFracOmega]
    ext y
    simp only [mem_iUnion, Metric.mem_ball, Real.dist_eq, mem_Ioo, exists_prop]
    constructor
    · rintro ⟨x, hx, hxy⟩
      have ha := abs_lt.mp hxy
      exact ⟨by linarith [hx.1, ha.1], by linarith [hx.2, ha.2]⟩
    · intro hy
      by_cases hy0 : y ≤ 0
      · exact ⟨(1 + y) / 2, ⟨by linarith, by linarith⟩,
          abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      · by_cases hy1 : 1 ≤ y
        · exact ⟨y / 2, ⟨by linarith, by linarith⟩,
            abs_lt.mpr ⟨by linarith, by linarith⟩⟩
        · exact ⟨y, ⟨not_le.mp hy0, not_le.mp hy1⟩, by simp⟩
  have hS_pos : 0 < (volume : Measure ℝ) (benchFracOmega ∪ benchFracOmegaI) := by
    rw [hS_eq, Real.volume_Ioo]
    norm_num
  have hS_lt : (volume : Measure ℝ) (benchFracOmega ∪ benchFracOmegaI) < ⊤ :=
    (isBounded_union_interactionDomain hΩ_bdd 1).measure_lt_top
  have hα_meas : AEStronglyMeasurable (Function.uncurry benchFracAlpha)
      ((volume.restrict (benchFracOmega ∪ benchFracOmegaI)).prod
        (volume.restrict (benchFracOmega ∪ benchFracOmegaI))) := by
    have hdiag : MeasurableSet {z : ℝ × ℝ | z.1 = z.2} :=
      isClosed_diagonal.measurableSet
    have hm : Measurable (Function.uncurry benchFracAlpha) := by
      refine Measurable.ite hdiag measurable_const ?_
      exact (measurable_snd.sub measurable_fst).div
        ((continuous_abs.measurable.comp (measurable_snd.sub measurable_fst)).pow_const 2)
    exact hm.aestronglyMeasurable
  have hα_bdd : ∀ᵐ z ∂((volume.restrict (benchFracOmega ∪ benchFracOmegaI)).prod
      (volume.restrict (benchFracOmega ∪ benchFracOmegaI))),
      z.1 ≠ z.2 →
        (‖z.1 - z.2‖ < 1 →
          1 * ‖z.1 - z.2‖ ^ (-((Module.finrank ℝ ℝ : ℝ) / 2 + (1 / 2 : ℝ))) ≤
            ‖benchFracAlpha z.1 z.2‖) ∧
        ‖benchFracAlpha z.1 z.2‖ ≤
          1 * ‖z.1 - z.2‖ ^ (-((Module.finrank ℝ ℝ : ℝ) / 2 + (1 / 2 : ℝ))) := by
    refine Filter.Eventually.of_forall fun z hz ↦ ?_
    rw [benchFracAlpha_norm_eq hz]
    exact ⟨fun _ ↦ le_rfl, le_rfl⟩
  have hdisj : Disjoint benchFracOmega benchFracOmegaI :=
    disjoint_interactionDomain benchFracOmega 1
  have hΩI : MeasurableSet benchFracOmegaI := measurableSet_interactionDomain hΩ 1
  have hcollar : ∀ x ∈ benchFracOmega, ∀ y ∉ benchFracOmega ∪ benchFracOmegaI, 1 ≤ ‖x - y‖ := by
    intro x hx y hy
    have hnot : y ∉ Metric.ball x 1 := fun hb ↦
      hy (biUnion_ball_subset_union_interactionDomain benchFracOmega 1 (mem_biUnion hx hb))
    rw [Metric.mem_ball, dist_comm, dist_eq_norm, not_lt] at hnot
    exact hnot
  obtain ⟨C_lo, C_hi, hC_lo_pos, hC_le, hnorm_eq⟩ :=
    exists_norm_equiv_wspNorm hΩ hΩI hdisj hS_pos hS_lt hlam hlam (by norm_num) one_pos le_rfl
      hcollar hα_meas hα_bdd
  have hu_supp : ∀ x ∉ benchFracOmega, benchFracU x = 0 := by
    intro x hx
    rw [benchFracOmega, mem_Ioo, not_and_or, not_lt, not_lt] at hx
    rcases hx with h0 | h1
    · exact max_eq_left (by have := neg_le_abs (x - 1 / 2); linarith)
    · exact max_eq_left (by have := le_abs_self (x - 1 / 2); linarith)
  have hu_cont : Continuous benchFracU :=
    continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).abs)
  have : IsFiniteMeasure (volume.restrict (benchFracOmega ∪ benchFracOmegaI)) :=
    isFiniteMeasure_restrict.2 hS_lt.ne
  have hu_mem : MemLp benchFracU 2 (volume.restrict (benchFracOmega ∪ benchFracOmegaI)) := by
    refine MemLp.of_bound hu_cont.aestronglyMeasurable (1 / 4)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    have hnn : 0 ≤ benchFracU x := le_max_left _ _
    rw [abs_of_nonneg hnn]
    exact max_le (by norm_num) (by linarith [abs_nonneg (x - 1 / 2)])
  have hu_I : ∀ᵐ x ∂(volume : Measure ℝ).restrict benchFracOmegaI, benchFracU x = 0 := by
    filter_upwards [ae_mono (Measure.restrict_mono hdisj.subset_compl_left le_rfl)
      (ae_restrict_mem hΩ.compl)] with x hx
    exact hu_supp x hx
  have hu_compl : ∀ᵐ x ∂(volume : Measure ℝ).restrict benchFracOmegaᶜ, benchFracU x = 0 := by
    filter_upwards [ae_restrict_mem hΩ.compl] with x hx
    exact hu_supp x hx
  have hgrad_mem : MemLp (fun z : ℝ × ℝ ↦ nonlocalGrad benchFracAlpha benchFracU z.1 z.2) 2
      ((volume.restrict (benchFracOmega ∪ benchFracOmegaI)).prod
        (volume.restrict (benchFracOmega ∪ benchFracOmegaI))) := by
    have hm : AEStronglyMeasurable
        (fun z : ℝ × ℝ ↦ nonlocalGrad benchFracAlpha benchFracU z.1 z.2)
        ((volume.restrict (benchFracOmega ∪ benchFracOmegaI)).prod
          (volume.restrict (benchFracOmega ∪ benchFracOmegaI))) := by
      have hu1 := hu_mem.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst
          (μ := volume.restrict (benchFracOmega ∪ benchFracOmegaI))
          (ν := volume.restrict (benchFracOmega ∪ benchFracOmegaI)))
      have hu2 := hu_mem.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd
          (μ := volume.restrict (benchFracOmega ∪ benchFracOmegaI))
          (ν := volume.restrict (benchFracOmega ∪ benchFracOmegaI)))
      exact ((hu2.sub hu1).smul hα_meas).neg
    refine MemLp.of_bound hm 1 (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [nonlocalGrad_apply, norm_neg, norm_smul]
    by_cases hdiag : z.1 = z.2
    · simp [hdiag, benchFracAlpha]
    · rw [Real.norm_eq_abs, benchFracAlpha_norm_eq hdiag]
      have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
      have hexp : -((Module.finrank ℝ ℝ : ℝ) / 2 + (1 / 2 : ℝ)) = -1 := by rw [hfin]; norm_num
      rw [hexp, Real.rpow_neg_one, one_mul, Real.norm_eq_abs]
      have hpos : 0 < |z.1 - z.2| := abs_pos.mpr (sub_ne_zero.mpr hdiag)
      calc |benchFracU z.2 - benchFracU z.1| * |z.1 - z.2|⁻¹
          ≤ |z.2 - z.1| * |z.1 - z.2|⁻¹ :=
            mul_le_mul_of_nonneg_right (benchFracU_lipschitz z.2 z.1)
              (inv_nonneg.mpr (abs_nonneg _))
        _ = |z.1 - z.2| * |z.1 - z.2|⁻¹ := by rw [abs_sub_comm]
        _ = 1 := mul_inv_cancel₀ hpos.ne'
  let p := nonlocalEnergySpaceMk hS_lt benchFracU hu_mem hu_I hgrad_mem
  have hwsp : MemWspZero 2 (1 / 2) benchFracOmega benchFracU :=
    (mem_nonlocalEnergySpace_iff_memWspZero hΩ hΩI hdisj hlam hlam (by norm_num) one_pos one_pos
      hcollar hα_meas hα_bdd hu_compl).mpr ⟨hu_mem, hgrad_mem⟩
  have hnorm_p := hnorm_eq p
  dsimp only at hnorm_p
  have hu_ind_eq :
      benchFracOmega.indicator (nonlocalEnergySpaceToLpOmega hS_pos hS_lt p : ℝ → ℝ) =ᵐ[
        (volume : Measure ℝ)] benchFracU := by
    have h_om : (nonlocalEnergySpaceToLpOmega hS_pos hS_lt p : ℝ → ℝ) =ᵐ[
        volume.restrict benchFracOmega] benchFracU :=
      nonlocalEnergySpaceToLpOmega_mk_ae hS_pos hS_lt benchFracU hu_mem hu_I hgrad_mem
    refine ae_eq_of_restrict_compl hΩ ?_ ?_
    · filter_upwards [ae_restrict_mem hΩ, h_om] with x hxΩ hx
      rw [Set.indicator_of_mem hxΩ, hx]
    · filter_upwards [ae_restrict_mem hΩ.compl] with x hx
      rw [Set.indicator_of_notMem hx, hu_supp x hx]
  have hwsp_eq : wspNorm 2 (1 / 2) Set.univ
      (benchFracOmega.indicator (nonlocalEnergySpaceToLpOmega hS_pos hS_lt p : ℝ → ℝ)) =
      wspNorm 2 (1 / 2) Set.univ benchFracU :=
    wspNorm_congr_ae (by simpa using hu_ind_eq)
  rw [hwsp_eq] at hnorm_p
  have hwsp_pos : 0 < wspNorm 2 (1 / 2) Set.univ benchFracU := by
    have hlow_l2 : (0 : ℝ) < (eLpNorm benchFracU (ENNReal.ofReal 2)
        ((volume : Measure ℝ).restrict Set.univ)).toReal := by
      rw [ENNReal.ofReal_ofNat, Measure.restrict_univ]
      have hint_low : (1 / 64 : ℝ) * (5 / 8 - 3 / 8) ≤
          ∫ x in Set.Icc (3 / 8 : ℝ) (5 / 8), ‖benchFracU x‖ ^ 2 ∂volume := by
        have hconst : ∫ _ in Set.Icc (3 / 8 : ℝ) (5 / 8), (1 / 64 : ℝ) ∂volume =
            (1 / 64 : ℝ) * (5 / 8 - 3 / 8) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
            ENNReal.toReal_ofReal (by norm_num)]; ring
        have hmono : ∫ _ in Set.Icc (3 / 8 : ℝ) (5 / 8), (1 / 64 : ℝ) ∂volume ≤
            ∫ x in Set.Icc (3 / 8 : ℝ) (5 / 8), ‖benchFracU x‖ ^ 2 ∂volume := by
          refine setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne)
            ((hu_cont.norm.pow 2).integrableOn_Icc) measurableSet_Icc fun x hx ↦ ?_
          have hval : 1 / 8 ≤ benchFracU x := by
            have hab : |x - 1 / 2| ≤ 1 / 8 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
            exact le_trans (by linarith) (le_max_right 0 _)
          rw [Real.norm_eq_abs, sq_abs]
          nlinarith
        linarith
      have hpos_int : 0 < ∫ x : ℝ, ‖benchFracU x‖ ^ 2 ∂volume := by
        have hu_all : MemLp benchFracU 2 volume := by
          simpa [ENNReal.ofReal_ofNat, Measure.restrict_univ] using hwsp.memWsp_univ.memLp
        have h1 : Integrable (fun x : ℝ ↦ ‖benchFracU x‖ ^ 2) volume := by
          simpa using hu_all.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
        have h2 : ∫ x in Set.Icc (3 / 8 : ℝ) (5 / 8), ‖benchFracU x‖ ^ 2 ∂volume ≤
            ∫ x : ℝ, ‖benchFracU x‖ ^ 2 ∂volume :=
          setIntegral_le_integral h1 (Filter.Eventually.of_forall fun x ↦ sq_nonneg _)
        linarith
      have h2ne : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
      have h2top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
      have hu_all : MemLp benchFracU 2 volume := by
        simpa [ENNReal.ofReal_ofNat, Measure.restrict_univ] using hwsp.memWsp_univ.memLp
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2ne h2top hu_all.aestronglyMeasurable,
        ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow]
      have hlint : ∫⁻ x : ℝ, ‖benchFracU x‖ₑ ^ (2 : ℝ) ∂volume =
          ENNReal.ofReal (∫ x : ℝ, ‖benchFracU x‖ ^ 2 ∂volume) := by
        rw [ofReal_integral_eq_lintegral_ofReal
          (by simpa using hu_all.integrable_norm_rpow h2ne h2top)
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
        refine lintegral_congr fun x ↦ ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
        norm_cast
      rw [hlint, ENNReal.toReal_ofReal hpos_int.le]
      exact Real.rpow_pos_of_pos hpos_int _
    exact lt_of_lt_of_le hlow_l2 (hwsp.memWsp_univ.eLpNorm_toReal_le_wspNorm (by norm_num))
  have hp_pos : 0 < ‖p‖ := lt_of_lt_of_le (mul_pos hC_lo_pos hwsp_pos) hnorm_p.1
  exact ⟨p, C_lo, C_hi, benchFracAlpha_antisym, hC_lo_pos, hC_le, hp_pos, hwsp, hwsp_pos,
    hnorm_p.1, hnorm_p.2⟩

end FractionalWitness

end Papers.arxiv_1411_1817

end
