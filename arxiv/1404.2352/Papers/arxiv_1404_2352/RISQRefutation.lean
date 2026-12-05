module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mainak Chowdhury, Andrea Goldsmith,
   "Low-complexity Decoding is Asymptotically Optimal in the SIMO MAC", arXiv:1404.2352 (v1),
   https://arxiv.org/abs/1404.2352. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1404_2352.MLDecoding
public import Papers.arxiv_1404_2352.ZonotopeCovering

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Refutations of Asymptotic Reliability Claims for the Randomized ISQ Decoder

This module establishes formal disproofs (under standard Lean axioms) of the asymptotic
error-probability claims for the randomized interval-search-and-quantize (r-ISQ) decoder in
Mainak Chowdhury and Andrea Goldsmith, *"Low-complexity Decoding is Asymptotically Optimal in the
SIMO MAC"*, `arXiv:1404.2352v1`. Both the box-constrained r-ISQ decoder
`risqSolutionSet (isqBoxMinimizerSet H y) xr` and the affine-subspace r-ISQ decoder
`risqAffineSolutionSet H y xr` incur constant-fraction block errors (probability $\ge 1/2$ of at
least $n/8$ symbol errors) and non-vanishing per-user symbol error probability ($\ge 1/10$) for
every valid tie-breaking selector whenever $m \le n / 4{,}000{,}000$ and $n$ is large.

## Main declarations

- **Affine-subspace r-ISQ & nonemptiness**: `risqAffineSolutionSet`,
  `risqSolutionSet_box_nonempty`, `risqAffineSolutionSet_nonempty`.
- **Deterministic core & probability lower bounds**: `risqCoreGoodEvent`,
  `risq_core_box_error_of_mem`, `risq_core_affine_error_of_mem`, `risqBlockErrorWitnessEvent`,
  `risqUserErrorWitnessEvent`, `risq_block_error_prob_ge_half`, `risq_user_error_prob_ge_tenth`,
  `risq_box_selector_block_error_ge_half`, `risq_affine_selector_block_error_ge_half`,
  `risq_box_selector_user_error_ge_tenth`, `risq_affine_selector_user_error_ge_tenth`.
- **Formal disproofs & non-vacuity**: `disproof_thm_main_risq_block_error`,
  `disproof_thm_main_risq_affine_block_error`, `disproof_thm_main2_risq_per_user_error`,
  `disproof_thm_mainseq_risq_block_error`, `disproof_thm4_vanishing_alpha_per_user_error`,
  `disproof_section6d_sublinear_risq_rate`, `risq_standing_hypotheses_nonvacuous`.

## Source correspondence

`reliable_uncoded_transmission_low_complexity_decoder_journal.tex`
(`arXiv:1404.2352v1`):
- Section III, Theorem 2 (`\label{thm:main}`, lines 294–300):
  `disproof_thm_main_risq_block_error`, `disproof_thm_main_risq_affine_block_error`.
- Section III, Theorem 3 (`\label{thm:main2}`, lines 320–325):
  `disproof_thm_main2_risq_per_user_error`.
- Section VI.D ($O(n^{-\gamma})$ per-user rate, lines 302–305, 750–752):
  `disproof_section6d_sublinear_risq_rate`.
- Section VI.E, Theorem 4 (lines 756–760) and Theorem 5 (`\label{thm:mainseq}`, lines 769–775):
  `disproof_thm4_vanishing_alpha_per_user_error`, `disproof_thm_mainseq_risq_block_error`.

## Formalization notes

See `Papers/arxiv_1404_2352/README.md` (`## Refuted Key Results` and `## Formalization Notes`).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_1404_2352

private abbrev RDec (m n : ℕ) :=
  Matrix (Fin m) (Fin n) ℝ → (Fin m → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)
private abbrev RΩ (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ × ((Fin m → ℝ) × (Fin n → ℝ))
private abbrev RSet (m n : ℕ) :=
  Matrix (Fin m) (Fin n) ℝ → (Fin m → ℝ) → (Fin n → ℝ) → Set (Fin n → ℝ)

/-! ### 1. Affine-Subspace r-ISQ and Nonemptiness of Projections -/

/-- Affine-subspace r-ISQ decoded codeword set. -/
def risqAffineSolutionSet {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (xr : Fin n → ℝ) : Set (Fin n → ℝ) :=
  ⋃ xStar ∈ isqBoxMinimizerSet H y, risqSolutionSet (affineSolutionSet H xStar) xr
/-- Defining formula for `risqAffineSolutionSet`. -/
theorem risqAffineSolutionSet_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (xr : Fin n → ℝ) : risqAffineSolutionSet H y xr = ⋃ xStar ∈ isqBoxMinimizerSet H y,
      risqSolutionSet (affineSolutionSet H xStar) xr := by rfl
/-- Membership characterization for `risqAffineSolutionSet`. -/
@[simp, grind =] theorem mem_risqAffineSolutionSet_iff {m n : ℕ} {H : Matrix (Fin m) (Fin n) ℝ}
    {y : Fin m → ℝ} {xr xHat : Fin n → ℝ} : xHat ∈ risqAffineSolutionSet H y xr ↔ ∃ xStar ∈
      isqBoxMinimizerSet H y, xHat ∈ risqSolutionSet (affineSolutionSet H xStar) xr := by
  simp [risqAffineSolutionSet]
/-- Every affine-subspace r-ISQ decoded vector lies in `bpskSet n`. -/
theorem risqAffineSolutionSet_subset_bpskSet {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin m → ℝ) (xr : Fin n → ℝ) : risqAffineSolutionSet H y xr ⊆ bpskSet n := fun _ hx ↦
  let ⟨xStar, _, hx'⟩ := mem_risqAffineSolutionSet_iff.mp hx
  risqSolutionSet_subset_bpskSet (affineSolutionSet H xStar) xr hx'

/-- Box-constrained r-ISQ solution set is nonempty. -/
theorem risqSolutionSet_box_nonempty {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (xr : Fin n → ℝ) : (risqSolutionSet (isqBoxMinimizerSet H y) xr).Nonempty := by
  have hcl : IsClosed (isqBoxMinimizerSet H y) := (show isqBoxMinimizerSet H y = unitCube n ∩
    ⋂ z ∈ unitCube n, {x | leastSquaresObj H y x ≤ leastSquaresObj H y z} from by
      ext; simp [mem_isqBoxMinimizerSet_iff]) ▸ (isCompact_unitCube n).isClosed.inter
    (isClosed_biInter fun _ _ ↦ isClosed_le (continuous_leastSquaresObj H y) continuous_const)
  obtain ⟨p, hp, hm⟩ := ((isCompact_unitCube n).of_isClosed_subset hcl fun _ hx ↦
    (mem_isqBoxMinimizerSet_iff.mp hx).1).exists_isMinOn (isqBoxMinimizerSet_nonempty H y)
    (continuous_const.sub continuous_id).norm.continuousOn
  exact ⟨vecSgn p, risqSolutionSet_def _ _ ▸
    ⟨p, mem_linfProjSet_iff.mpr ⟨hp, fun z hz ↦ isMinOn_iff.mp hm z hz⟩, rfl⟩⟩

/-- Affine-subspace r-ISQ solution set is nonempty. -/
theorem risqAffineSolutionSet_nonempty {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (xr : Fin n → ℝ) : (risqAffineSolutionSet H y xr).Nonempty := by
  obtain ⟨xStar, hxStar⟩ := isqBoxMinimizerSet_nonempty H y; let K :=
    Metric.closedBall xr ‖xr - xStar‖
  have hxK : xStar ∈ affineSolutionSet H xStar ∩ K :=
    ⟨self_mem_affineSolutionSet H xStar, by simp [K, dist_eq_norm, norm_sub_rev]⟩
  have hcl : IsClosed (affineSolutionSet H xStar ∩ K) := ((show affineSolutionSet H xStar =
    {x | H.mulVec x = H.mulVec xStar} from by ext; simp [mem_affineSolutionSet_iff]) ▸
    isClosed_eq (Matrix.mulVecLin H).continuous_of_finiteDimensional continuous_const).inter
    (isCompact_closedBall xr _).isClosed
  obtain ⟨p, hpK, hm⟩ := ((isCompact_closedBall xr ‖xr - xStar‖).of_isClosed_subset hcl
    Set.inter_subset_right).exists_isMinOn ⟨xStar, hxK⟩
    (continuous_const.sub continuous_id).norm.continuousOn
  exact ⟨vecSgn p, mem_risqAffineSolutionSet_iff.mpr ⟨xStar, hxStar, risqSolutionSet_def _ _ ▸
    ⟨p, mem_linfProjSet_iff.mpr ⟨hpK.1, fun z hz ↦ (em (z ∈ K)).elim
      (fun h ↦ isMinOn_iff.mp hm z ⟨hz, h⟩) fun h ↦ (isMinOn_iff.mp hm xStar hxK).trans
        (by simpa [K, dist_eq_norm, norm_sub_rev] using h : ‖xr - xStar‖ < ‖xr - z‖).le⟩, rfl⟩⟩⟩

/-! ### 2. Deterministic Core Lemma -/

/-- Joint core good event on $(\mathbf{H}, (\boldsymbol{\nu}, \mathbf{x}_r))$. -/
def risqCoreGoodEvent (m n : ℕ) (x0 : Fin n → ℝ) :
    Set (Matrix (Fin m) (Fin n) ℝ × ((Fin m → ℝ) × (Fin n → ℝ))) :=
  {ω | ω.1 ∈ goodChannelSet m n ∧ ω.2.2 ∈ unitCube n ∧
    sqNorm (receivedSignal ω.1 x0 ω.2.1 - ω.1.mulVec ((3 / 4 : ℝ) • ω.2.2)) ≤ (n : ℝ) ^ 2 / 40000}
/-- Defining formula for `risqCoreGoodEvent`. -/
theorem risqCoreGoodEvent_def (m n : ℕ) (x0 : Fin n → ℝ) : risqCoreGoodEvent m n x0 =
    {ω | ω.1 ∈ goodChannelSet m n ∧ ω.2.2 ∈ unitCube n ∧ sqNorm (receivedSignal ω.1 x0 ω.2.1 -
      ω.1.mulVec ((3 / 4 : ℝ) • ω.2.2)) ≤ (n : ℝ) ^ 2 / 40000} := by rfl
/-- Membership characterization for `risqCoreGoodEvent`. -/
@[simp, grind =] theorem mem_risqCoreGoodEvent_iff {m n : ℕ} {x0 : Fin n → ℝ}
    {ω : Matrix (Fin m) (Fin n) ℝ × ((Fin m → ℝ) × (Fin n → ℝ))} :
    ω ∈ risqCoreGoodEvent m n x0 ↔ ω.1 ∈ goodChannelSet m n ∧ ω.2.2 ∈ unitCube n ∧
      sqNorm (receivedSignal ω.1 x0 ω.2.1 - ω.1.mulVec ((3 / 4 : ℝ) • ω.2.2)) ≤
        (n : ℝ) ^ 2 / 40000 := by rfl
/-- `risqCoreGoodEvent m n x0` is measurable. -/
theorem measurableSet_risqCoreGoodEvent (m n : ℕ) (x0 : Fin n → ℝ) :
    MeasurableSet (risqCoreGoodEvent m n x0) :=
  ((measurableSet_goodChannelSet m n).preimage measurable_fst).inter
    ((((isCompact_unitCube n).isClosed.measurableSet).preimage (measurable_snd.comp
      measurable_snd)).inter (measurableSet_le ((continuous_sqNorm m).comp (continuous_pi fun _ ↦ by
        simp_rw [Pi.sub_apply, receivedSignal_apply_eq_sum_add, Matrix.mulVec, dotProduct,
          Pi.smul_apply, smul_eq_mul]; fun_prop)).measurable measurable_const))

private lemma risq_core_feasible_error {m n : ℕ} {x0 : Fin n → ℝ} (hx0 : x0 ∈ bpskSet n)
    {H : Matrix (Fin m) (Fin n) ℝ} {ν : Fin m → ℝ} {xr : Fin n → ℝ}
    (hω : (H, (ν, xr)) ∈ risqCoreGoodEvent m n x0) : let y := receivedSignal H x0 ν
    ∃ z : Fin n → ℝ, z ∈ isqBoxMinimizerSet H y ∧ (∀ xStar ∈ isqBoxMinimizerSet H y,
      z ∈ affineSolutionSet H xStar) ∧ ∀ p : Fin n → ℝ, ‖xr - p‖ ≤ ‖xr - z‖ →
        (∀ j, xr j * x0 j < -1 / 2 → vecSgn p j ≠ x0 j) ∧ (Finset.univ.filter fun j ↦
          xr j * x0 j < -1 / 2).card ≤ numSymbolErrors (vecSgn p) x0 := by
  rcases mem_risqCoreGoodEvent_iff.mp hω with ⟨hH, hxr, hsq⟩
  let y := receivedSignal H x0 ν; let b := y - H.mulVec ((3 / 4 : ℝ) • xr)
  have hbn : ‖WithLp.toLp 2 b‖ ≤ (1 / 4 : ℝ) * ((n : ℝ) / 50) := by
    have : ‖WithLp.toLp 2 b‖ ^ 2 ≤ ((n : ℝ) / 200) ^ 2 := by
      rw [← sqNorm_eq_euclidean_norm_sq]; linarith
    nlinarith [norm_nonneg (WithLp.toLp 2 b), (by positivity : (0 : ℝ) ≤ (n : ℝ) / 200)]
  obtain ⟨u, hua, hum⟩ := exists_mem_box_mulVec_eq_of_norm_le_inf_l1 H b (by norm_num) hbn
    fun v hv ↦ uniform_l1_lower_bound_of_mem_goodChannelSet hH v hv
  let z : Fin n → ℝ := (3 / 4 : ℝ) • xr + u; have hxrj := mem_unitCube_iff.mp hxr
  have hzc : z ∈ unitCube n := mem_unitCube_iff.mpr fun j ↦ abs_le.mp <| (abs_add_le _ _).trans
    (by have := abs_le.mpr (hxrj j); rw [Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]; linarith [hua j])
  have hzm : H.mulVec z = y := by simp [z, Matrix.mulVec_add, hum, b]
  have hzo : leastSquaresObj H y z = 0 := by simp [leastSquaresObj_def, hzm]
  have hz : ‖xr - z‖ ≤ 1 / 2 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j ↦ by
    have := abs_le.mpr (hxrj j); rw [Pi.sub_apply, Real.norm_eq_abs, show xr j - z j =
      (1 / 4 : ℝ) * xr j - u j by simp [z]; ring]
    exact (abs_sub _ _).trans (by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]; linarith [hua j])
  refine ⟨z, mem_isqBoxMinimizerSet_iff.mpr ⟨hzc, fun w _ ↦ hzo.symm ▸
    leastSquaresObj_nonneg H y w⟩, fun xStar hx ↦ ?_, fun p hp ↦ ?_⟩
  · have h0 := le_antisymm (hzo ▸ (mem_isqBoxMinimizerSet_iff.mp hx).2 z hzc)
      (leastSquaresObj_nonneg H y xStar); rw [leastSquaresObj_def] at h0
    rw [mem_affineSolutionSet_iff, hzm, sub_eq_zero.mp (sqNorm_eq_zero_iff.mp h0)]
  · have herr (j : Fin n) (hf : xr j * x0 j < -1 / 2) : vecSgn p j ≠ x0 j := by
      have hj := abs_le.mp <| by simpa [Pi.sub_apply, Real.norm_eq_abs] using
        ((norm_le_pi_norm (xr - p) j).trans hp).trans hz
      rcases mem_bpskSet_iff.mp hx0 j with h1 | h1 <;> rw [h1] at hf ⊢
      · rw [vecSgn_apply, scalarSgn_of_pos (by linarith)]; norm_num
      · rw [vecSgn_apply, scalarSgn_of_nonpos (by linarith)]; norm_num
    exact ⟨herr, numSymbolErrors_def _ _ ▸ Finset.card_le_card fun j hj ↦
      mem_errorSupport_iff.mpr (herr j (Finset.mem_filter.mp hj).2)⟩

/-- Deterministic core error theorem for box-constrained r-ISQ on `risqCoreGoodEvent m n x0`. -/
theorem risq_core_box_error_of_mem {m n : ℕ} {x0 : Fin n → ℝ} (hx0 : x0 ∈ bpskSet n)
    {H : Matrix (Fin m) (Fin n) ℝ} {ν : Fin m → ℝ} {xr : Fin n → ℝ}
    (hω : (H, (ν, xr)) ∈ risqCoreGoodEvent m n x0) :
    ∀ xHat ∈ risqSolutionSet (isqBoxMinimizerSet H (receivedSignal H x0 ν)) xr,
      (∀ j : Fin n, xr j * x0 j < -1 / 2 → xHat j ≠ x0 j) ∧ (Finset.univ.filter fun j : Fin n ↦
        xr j * x0 j < -1 / 2).card ≤ numSymbolErrors xHat x0 := by
  obtain ⟨z, hz, _, hpe⟩ := risq_core_feasible_error hx0 hω; rintro xHat hx
  rcases (risqSolutionSet_def _ _ ▸ hx) with ⟨p, hp, rfl⟩
  exact hpe p ((mem_linfProjSet_iff.mp hp).2 z hz)

/-- Deterministic core error theorem for affine-subspace r-ISQ on `risqCoreGoodEvent m n x0`. -/
theorem risq_core_affine_error_of_mem {m n : ℕ} {x0 : Fin n → ℝ} (hx0 : x0 ∈ bpskSet n)
    {H : Matrix (Fin m) (Fin n) ℝ} {ν : Fin m → ℝ} {xr : Fin n → ℝ}
    (hω : (H, (ν, xr)) ∈ risqCoreGoodEvent m n x0) :
    ∀ xHat ∈ risqAffineSolutionSet H (receivedSignal H x0 ν) xr,
      (∀ j : Fin n, xr j * x0 j < -1 / 2 → xHat j ≠ x0 j) ∧ (Finset.univ.filter fun j : Fin n ↦
        xr j * x0 j < -1 / 2).card ≤ numSymbolErrors xHat x0 := by
  obtain ⟨z, _, ha, hpe⟩ := risq_core_feasible_error hx0 hω; rintro xHat hx
  rcases mem_risqAffineSolutionSet_iff.mp hx with ⟨xStar, hxStar, hx'⟩
  rcases (risqSolutionSet_def _ _ ▸ hx') with ⟨p, hp, rfl⟩
  exact hpe p ((mem_linfProjSet_iff.mp hp).2 z (ha xStar hxStar))

/-! ### 3. Probabilistic Bounds under `risqJointMeasure` and `uniformCubeMeasure` -/

private lemma integrable_and_integral_sum {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) : Integrable
    (fun ω ↦ ∑ i ∈ s, f i ω) P ∧ ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨hsi, hse⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfa := hf a (Finset.mem_insert_self a s); simp_rw [Finset.sum_insert ha]
    exact ⟨hfa.add hsi, (integral_add hfa hsi).trans (by rw [hse])⟩

private lemma uniformCubeMeasure_eval_mp {n : ℕ} (j : Fin n) : MeasurePreserving
    (Function.eval j) (uniformCubeMeasure n) (TauCeti.Probability.uniformMeasure (-1) 1) :=
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1 : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  by rw [uniformCubeMeasure_def]; exact measurePreserving_eval _ j

/-- Under `uniformCubeMeasure n`, `unitCube n` has probability $1$. -/
theorem measureReal_unitCube_uniformCubeMeasure (n : ℕ) :
    (uniformCubeMeasure n).real (unitCube n) = 1 := by
  have hae : ∀ᵐ xr ∂(uniformCubeMeasure n), xr ∈ unitCube n := by
    simp_rw [mem_unitCube_iff]; exact ae_all_iff.mpr fun j ↦ (uniformCubeMeasure_eval_mp
      j).quasiMeasurePreserving.ae (TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono
        fun _ ht ↦ Set.Ioc_subset_Icc_self ht)
  have hc := probReal_compl_eq_one_sub (μ := uniformCubeMeasure n)
    (isCompact_unitCube n).isClosed.measurableSet
  rw [Measure.real_def, show (unitCube n)ᶜ = {a | ¬ a ∈ unitCube n} from rfl, ae_iff.mp hae,
    ENNReal.toReal_zero] at hc; linarith

private lemma integrable_and_integral_sqNorm_of_map {α : Type*} [MeasurableSpace α] (m : ℕ)
    (μ : Measure α) (φ : α → Fin m → ℝ) (v : ℝ≥0) (hm : ∀ i, Measurable (fun a ↦ φ a i))
    (hd : ∀ i, μ.map (fun a ↦ φ a i) = ProbabilityTheory.gaussianReal 0 v) :
    Integrable (fun a ↦ sqNorm (φ a)) μ ∧ ∫ a, sqNorm (φ a) ∂μ = (m : ℝ) * (v : ℝ) := by
  have hc (i : Fin m) : Integrable (fun a ↦ (φ a i) ^ 2) μ ∧ ∫ a, (φ a i) ^ 2 ∂μ = v :=
    ⟨(integrable_map_measure (by fun_prop) (hm i).aemeasurable).mp
      (hd i ▸ TauCeti.integrable_pow_gaussianReal 0 v 2 : Integrable (fun z : ℝ ↦ z ^ 2) _),
      by have hi := (integral_map (μ := μ) (hm i).aemeasurable
          (continuous_pow 2).aestronglyMeasurable).symm
         rwa [hd i, TauCeti.Probability.integral_sq_gaussianReal 0 v, zero_pow two_ne_zero,
           add_zero] at hi⟩
  have heq : (fun a ↦ sqNorm (φ a)) = fun a ↦ ∑ i : Fin m, (φ a i) ^ 2 := by
    ext; simp [sqNorm_def]
  have hs := integrable_and_integral_sum μ Finset.univ fun i _ ↦ (hc i).1
  exact ⟨heq ▸ hs.1, by rw [heq, hs.2]; simp [(hc _).2]⟩

private lemma integrable_and_integral_sqNorm_mulVec_gaussianChannelMeasure (m n : ℕ)
    (v : Fin n → ℝ) : Integrable (fun H : Matrix (Fin m) (Fin n) ℝ ↦ sqNorm (H.mulVec v))
      (gaussianChannelMeasure m n) ∧ ∫ H : Matrix (Fin m) (Fin n) ℝ, sqNorm (H.mulVec v)
        ∂(gaussianChannelMeasure m n) = (m : ℝ) * sqNorm v :=
  integrable_and_integral_sqNorm_of_map m (gaussianChannelMeasure m n) (fun H ↦ H.mulVec v)
    ⟨sqNorm v, sqNorm_nonneg v⟩
    (fun i ↦ by change Measurable (fun H : Fin m → Fin n → ℝ ↦ ∑ j, H i j * v j); fun_prop)
    fun i ↦ by
      have hr : MeasurePreserving (fun H : Matrix (Fin m) (Fin n) ℝ ↦ H i)
          (gaussianChannelMeasure m n) (gaussianRowMeasure n) := by
        rw [gaussianChannelMeasure_def]; exact measurePreserving_eval _ i
      rw [show (fun H : Matrix (Fin m) (Fin n) ℝ ↦ H.mulVec v i) = (fun h : Fin n → ℝ ↦
          ∑ j, h j * v j) ∘ (fun H ↦ H i) from rfl, ← Measure.map_map (by fun_prop) hr.measurable,
        hr.map_eq, map_dotProduct_gaussianRowMeasure v]

/-- Residual energy Markov tail bound under `risqJointMeasure m n σ`. -/
theorem measureReal_residual_energy_tail_le {m n : ℕ} (hn : 1 ≤ n) (σ : ℝ) {x0 : Fin n → ℝ}
    (hx0 : x0 ∈ bpskSet n) : (risqJointMeasure m n σ).real {ω | ω.2.2 ∈ unitCube n ∧
      (n : ℝ) ^ 2 / 40000 < sqNorm (receivedSignal ω.1 x0 ω.2.1 - ω.1.mulVec ((3 / 4 : ℝ) • ω.2.2))}
      ≤ 320000 * (m : ℝ) / (n : ℝ) + 80000 * (m : ℝ) * σ ^ 2 / (n : ℝ) ^ 2 := by
  classical
  let c : (Fin n → ℝ) → Fin n → ℝ := fun xr ↦ if xr ∈ unitCube n then x0 - (3 / 4 : ℝ) • xr else 0
  let f₁ : RΩ m n → ℝ := fun ω ↦ 2 * sqNorm (ω.1.mulVec (c ω.2.2))
  let f₂ : RΩ m n → ℝ := fun ω ↦ 2 * sqNorm ω.2.1
  let g₁ : (Fin m → ℝ) × (Fin n → ℝ) → ℝ := fun p ↦ 2 * (m : ℝ) * sqNorm (c p.2)
  have hc_meas : Measurable c := Measurable.ite (isCompact_unitCube n).isClosed.measurableSet
    (continuous_pi fun j ↦ by
      change Continuous (fun xr : Fin n → ℝ ↦ x0 j - (3 / 4 : ℝ) * xr j); fun_prop
    ).measurable measurable_const
  have hsq_v (xr : Fin n → ℝ) : sqNorm (c xr) ≤ 4 * (n : ℝ) := by
    dsimp [c]; split_ifs with hxr
    · refine (sqNorm_def _ ▸ Finset.sum_le_sum fun j _ ↦ show (x0 j - (3 / 4 : ℝ) * xr j) ^ 2 ≤ 4
        by have hj := mem_unitCube_iff.mp hxr j; rcases mem_bpskSet_iff.mp hx0 j with h1 | h1 <;>
          rw [h1] <;> nlinarith [hj.1, hj.2]).trans_eq (by simp [mul_comm])
    · simp [sqNorm_def]
  have hf₁_meas : Measurable f₁ := by
    simp only [f₁, sqNorm_def, Matrix.mulVec, dotProduct]
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ (Finset.measurable_sum _ fun j _ ↦
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)).mul
        ((measurable_pi_apply j).comp (hc_meas.comp (measurable_snd.comp
          measurable_snd)))).pow_const 2)
  have hf₁_H (p : (Fin m → ℝ) × (Fin n → ℝ)) : Integrable (fun H ↦ f₁ (H, p))
      (gaussianChannelMeasure m n) ∧ ∫ H, f₁ (H, p) ∂(gaussianChannelMeasure m n) = g₁ p :=
    have h := integrable_and_integral_sqNorm_mulVec_gaussianChannelMeasure m n (c p.2)
    ⟨h.1.const_mul 2, by dsimp [f₁, g₁]; rw [integral_const_mul, h.2]; ring⟩
  have hg₁_int : Integrable g₁ ((gaussianNoiseMeasure m σ).prod (uniformCubeMeasure n)) :=
    Integrable.of_bound (measurable_const.mul ((continuous_sqNorm n).measurable.comp
      (hc_meas.comp measurable_snd))).aestronglyMeasurable (8 * (m : ℝ) * (n : ℝ))
      (ae_of_all _ fun p ↦ by rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg zero_le_two
        (Nat.cast_nonneg m)) (sqNorm_nonneg _))]; nlinarith [hsq_v p.2])
  have hf₁_int : Integrable f₁ (risqJointMeasure m n σ) := by
    rw [risqJointMeasure_def, integrable_prod_iff' hf₁_meas.aestronglyMeasurable]
    have hnorm : ∀ p, (∫ H, ‖f₁ (H, p)‖ ∂(gaussianChannelMeasure m n)) = g₁ p := fun p ↦ by
      rw [integral_congr_ae (ae_of_all _ fun H ↦ Real.norm_of_nonneg
        (mul_nonneg zero_le_two (sqNorm_nonneg _) : 0 ≤ f₁ (H, p)))]
      exact (hf₁_H p).2
    refine ⟨ae_of_all _ fun p ↦ (hf₁_H p).1, by simpa only [hnorm] using hg₁_int⟩
  have hf₁_eval : ∫ ω : RΩ m n, f₁ ω ∂(risqJointMeasure m n σ) ≤ 8 * (m : ℝ) * (n : ℝ) := by
    rw [risqJointMeasure_def, integral_prod_symm _ (by rwa [← risqJointMeasure_def])]
    simp_rw [fun p ↦ (hf₁_H p).2]
    exact (integral_mono hg₁_int (integrable_const (8 * (m : ℝ) * (n : ℝ))) fun p ↦ by
      dsimp [g₁]; nlinarith [hsq_v p.2]).trans_eq (by simp)
  have hν : MeasurePreserving (fun ω : RΩ m n ↦ ω.2.1) (risqJointMeasure m n σ)
      (gaussianNoiseMeasure m σ) := by
    rw [risqJointMeasure_def]; exact measurePreserving_fst.comp measurePreserving_snd
  have hνi : Integrable (fun ν : Fin m → ℝ ↦ sqNorm ν) (gaussianNoiseMeasure m σ) ∧
      ∫ ν : Fin m → ℝ, sqNorm ν ∂(gaussianNoiseMeasure m σ) = (m : ℝ) * σ ^ 2 :=
    have : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) :=
      ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
    integrable_and_integral_sqNorm_of_map m _ id ⟨σ ^ 2, sq_nonneg σ⟩ measurable_pi_apply
      fun i ↦ by rw [gaussianNoiseMeasure_def]; exact (measurePreserving_eval _ i).map_eq
  have hf₂_int : Integrable f₂ (risqJointMeasure m n σ) :=
    hν.integrable_comp_of_integrable (hνi.1.const_mul 2)
  have hf₂_eval : ∫ ω : RΩ m n, f₂ ω ∂(risqJointMeasure m n σ) = 2 * (m : ℝ) * σ ^ 2 := by
    have hm := integral_map hν.measurable.aemeasurable
      (by rw [hν.map_eq]; exact (continuous_sqNorm m).aestronglyMeasurable)
    change ∫ ω : RΩ m n, 2 * sqNorm ω.2.1 ∂(risqJointMeasure m n σ) = _
    rw [integral_const_mul, ← hm, hν.map_eq, hνi.2]; ring
  have hsub : {ω : RΩ m n | ω.2.2 ∈ unitCube n ∧ (n : ℝ) ^ 2 / 40000 < sqNorm (receivedSignal ω.1
      x0 ω.2.1 - ω.1.mulVec ((3 / 4 : ℝ) • ω.2.2))} ⊆ {ω | (n : ℝ) ^ 2 / 40000 ≤ f₁ ω + f₂ ω} :=
    fun ω hω ↦ hω.2.le.trans <| by
      have hsp : receivedSignal ω.1 x0 ω.2.1 - ω.1.mulVec ((3 / 4 : ℝ) • ω.2.2) =
          ω.1.mulVec (x0 - (3 / 4 : ℝ) • ω.2.2) + ω.2.1 := by
        ext i; simp only [receivedSignal_apply, Pi.sub_apply, Pi.add_apply, Matrix.mulVec_sub]; ring
      rw [hsp, show f₁ ω + f₂ ω = 2 * sqNorm (ω.1.mulVec (x0 - (3 / 4 : ℝ) • ω.2.2)) +
        2 * sqNorm ω.2.1 from by
          dsimp [f₁, f₂, c]; rw [ite_eq_left_iff.mpr fun hc ↦ (hc hω.1).elim]]
      simp only [sqNorm_def, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ by
        nlinarith [sq_nonneg (ω.1.mulVec (x0 - (3 / 4 : ℝ) • ω.2.2) i - ω.2.1 i)]
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := risqJointMeasure m n σ)
    (ae_of_all _ fun ω ↦ add_nonneg (mul_nonneg zero_le_two (sqNorm_nonneg _))
      (mul_nonneg zero_le_two (sqNorm_nonneg _))) (hf₁_int.add hf₂_int) ((n : ℝ) ^ 2 / 40000)
  have hth : (0 : ℝ) < (n : ℝ) ^ 2 / 40000 := by positivity
  exact ((le_div_iff₀' hth).mpr ((mul_le_mul_of_nonneg_left (measureReal_mono hsub
    (measure_ne_top _ _)) hth.le).trans (hmk.trans ((integral_add hf₁_int hf₂_int).trans_le
      (add_le_add hf₁_eval hf₂_eval.le))))).trans_eq (by
        field_simp [(Nat.cast_pos.mpr hn).ne']; ring)

private lemma uniformMeasure_flip_moments (s : ℝ) (hs : s = -1 ∨ s = 1) :
    let U := TauCeti.Probability.uniformMeasure (-1 : ℝ) 1
    let A : Set ℝ := {t : ℝ | t * s < -1 / 2}
    let y : ℝ → ℝ := fun t ↦ A.indicator (fun _ ↦ (1 : ℝ)) t - 1 / 4
    U.real A = 1 / 4 ∧ ∫ t, y t ∂U = 0 ∧ ∫ t, y t * y t ∂U = 3 / 16 := by
  intro U A y
  have : IsProbabilityMeasure U :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hA : MeasurableSet A :=
    measurableSet_lt (measurable_id.mul measurable_const) measurable_const
  have hU : U.real A = 1 / 4 := by
    rcases hs with rfl | rfl
    · have hi : A ∩ Set.Ioc (-1 : ℝ) 1 = Set.Ioc (1 / 2 : ℝ) 1 := by
        ext; simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc]
        exact ⟨fun h ↦ ⟨by linarith [h.1], h.2.2⟩, fun h ↦ ⟨by linarith [h.1], by linarith, h.2⟩⟩
      rw [Measure.real_def, TauCeti.Probability.uniformMeasure_apply, hi, Real.volume_Ioc,
        ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num),
        ENNReal.toReal_ofReal (by norm_num)]; norm_num
    · rw [show A = Set.Iio (-1 / 2 : ℝ) from by ext; simp [A], Measure.real_def,
        TauCeti.Probability.uniformMeasure_Iio (by norm_num : (-1 : ℝ) < 1) (by norm_num),
        ENNReal.toReal_ofReal (by norm_num)]; norm_num
  refine ⟨hU, ?_, ?_⟩
  · rw [show y = fun t ↦ A.indicator (fun _ ↦ (1 : ℝ)) t - 1 / 4 from rfl, integral_sub
      ((integrable_const (1 : ℝ)).indicator hA) (integrable_const _), integral_indicator_const _ hA,
      integral_const, probReal_univ, hU]; norm_num
  · simp_rw [show ∀ t : ℝ, y t * y t = (1 / 16 : ℝ) + (1 / 2 : ℝ) *
      A.indicator (fun _ ↦ (1 : ℝ)) t from fun t ↦ by
        dsimp [y, Set.indicator]; split_ifs <;> norm_num]
    rw [integral_add (integrable_const _) (((integrable_const (1 : ℝ)).indicator hA).const_mul _),
      integral_const, probReal_univ, integral_const_mul, integral_indicator_const _ hA]
    simp only [smul_eq_mul, mul_one, one_mul, hU]; norm_num

/-- Coordinate flip probability under `uniformCubeMeasure n`. -/
theorem measureReal_coord_flip_uniformCubeMeasure {n : ℕ} {x0 : Fin n → ℝ} (hx0 : x0 ∈ bpskSet n)
    (j : Fin n) : (uniformCubeMeasure n).real {xr : Fin n → ℝ | xr j * x0 j < -1 / 2} = 1 / 4 := by
  have hm : MeasurableSet {t : ℝ | t * x0 j < -1 / 2} :=
    measurableSet_lt (measurable_id.mul measurable_const) measurable_const
  rw [show {xr : Fin n → ℝ | xr j * x0 j < -1 / 2} = (Function.eval j) ⁻¹' {t | t * x0 j < -1 / 2}
      from rfl, Measure.real_def,
    (uniformCubeMeasure_eval_mp j).measure_preimage hm.nullMeasurableSet, ← Measure.real_def,
    (uniformMeasure_flip_moments (x0 j) (mem_bpskSet_iff.mp hx0 j)).1]

/-- Chebyshev concentration for flipped randomization coordinates under `uniformCubeMeasure n`. -/
theorem measureReal_flip_count_ge_eighth_n {n : ℕ} (hn : 1 ≤ n) {x0 : Fin n → ℝ}
    (hx0 : x0 ∈ bpskSet n) : 1 - 12 / (n : ℝ) ≤ (uniformCubeMeasure n).real {xr : Fin n → ℝ |
      (1 / 8 : ℝ) * (n : ℝ) ≤ ((Finset.univ.filter fun j : Fin n ↦
        xr j * x0 j < -1 / 2).card : ℝ)} := by
  let A1 : Fin n → Set ℝ := fun j ↦ {t : ℝ | t * x0 j < -1 / 2}
  have hA1 (j : Fin n) : MeasurableSet (A1 j) :=
    measurableSet_lt (measurable_id.mul measurable_const) measurable_const
  let y1 : Fin n → ℝ → ℝ := fun j t ↦ (A1 j).indicator (fun _ ↦ (1 : ℝ)) t - 1 / 4
  have hy1m (j : Fin n) : Measurable (y1 j) :=
    (measurable_const.indicator (hA1 j)).sub measurable_const
  have hmom (j : Fin n) := uniformMeasure_flip_moments (x0 j) (mem_bpskSet_iff.mp hx0 j)
  let Y : Fin n → (Fin n → ℝ) → ℝ := fun j xr ↦ y1 j (xr j)
  have hY (j₁ j₂ : Fin n) : Integrable (fun xr ↦ Y j₁ xr * Y j₂ xr) (uniformCubeMeasure n) :=
    Integrable.of_bound (((hy1m j₁).comp (measurable_pi_apply j₁)).mul ((hy1m j₂).comp
      (measurable_pi_apply j₂))).aestronglyMeasurable 1 (ae_of_all _ fun xr ↦ by
        have hbd (j : Fin n) (t : ℝ) : |y1 j t| ≤ 1 := by
          dsimp [y1, Set.indicator]; split_ifs <;> norm_num
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hbd j₁ _) (hbd j₂ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hcr (j₁ j₂ : Fin n) : ∫ xr, Y j₁ xr * Y j₂ xr ∂(uniformCubeMeasure n) =
      if j₁ = j₂ then 3 / 16 else 0 := by
    by_cases h : j₁ = j₂
    · subst h; simp only [↓reduceIte]; have hmp := uniformCubeMeasure_eval_mp j₁
      have hm := integral_map hmp.measurable.aemeasurable
        (by rw [hmp.map_eq]; exact ((hy1m j₁).mul (hy1m j₁)).aestronglyMeasurable)
      rw [hmp.map_eq] at hm; exact hm.symm.trans (hmom j₁).2.2
    · simp only [h, ↓reduceIte]
      let g : Fin n → ℝ → ℝ := fun k t ↦ if k = j₁ then y1 j₁ t else if k = j₂ then y1 j₂ t else 1
      have hp : (fun xr : Fin n → ℝ ↦ Y j₁ xr * Y j₂ xr) = fun xr ↦ ∏ k : Fin n, g k (xr k) := by
        ext xr; rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ g k (xr k)) (Finset.mem_univ j₁),
          ← Finset.mul_prod_erase _ (fun k ↦ g k (xr k)) (Finset.mem_erase.mpr
            ⟨Ne.symm h, Finset.mem_univ j₂⟩), Finset.prod_eq_one fun k hk ↦ by
            simp [g, (Finset.mem_erase.mp hk).1,
              (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1], mul_one]
        simp [g, Y, Ne.symm h]
      rw [hp, uniformCubeMeasure_def, integral_fintype_prod_eq_prod (f := g)]
      exact Finset.prod_eq_zero (Finset.mem_univ j₁)
        (by dsimp [g]; simp only [↓reduceIte]; exact (hmom j₁).2.1)
  let Z : (Fin n → ℝ) → ℝ := fun xr ↦ ∑ j : Fin n, Y j xr
  have hZsq : (fun xr ↦ (Z xr) ^ 2) = fun xr ↦ ∑ j₁ : Fin n, ∑ j₂ : Fin n, Y j₁ xr * Y j₂ xr := by
    ext; simp only [Z, sq, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  have hZ1 (j₁) :=
    integrable_and_integral_sum (uniformCubeMeasure n) Finset.univ fun j₂ _ ↦ hY j₁ j₂
  have hZ2 := integrable_and_integral_sum (uniformCubeMeasure n) Finset.univ fun j₁ _ ↦ (hZ1 j₁).1
  have hZe : ∫ xr, (Z xr) ^ 2 ∂(uniformCubeMeasure n) = (3 / 16 : ℝ) * (n : ℝ) := by
    rw [hZsq, hZ2.2]; simp_rw [fun j₁ ↦ (hZ1 j₁).2, hcr]; simp [mul_comm]
  let S : (Fin n → ℝ) → ℝ := fun xr ↦ ∑ j : Fin n, (A1 j).indicator (fun _ ↦ (1 : ℝ)) (xr j)
  let bad : Set (Fin n → ℝ) := {xr | S xr < (1 / 8 : ℝ) * (n : ℝ)}
  have hbm : MeasurableSet bad := measurableSet_lt (Finset.measurable_sum _ fun j _ ↦
    (measurable_const.indicator (hA1 j)).comp (measurable_pi_apply j)) measurable_const
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := uniformCubeMeasure n)
    (ae_of_all _ fun xr ↦ sq_nonneg (Z xr)) (hZsq ▸ hZ2.1) ((n : ℝ) ^ 2 / 64); rw [hZe] at hmk
  have hth : (0 : ℝ) < (n : ℝ) ^ 2 / 64 := by positivity
  have hbl : (uniformCubeMeasure n).real bad ≤ 12 / (n : ℝ) := by
    have hsub : bad ⊆ {xr | (n : ℝ) ^ 2 / 64 ≤ (Z xr) ^ 2} := fun xr hxr ↦ by
      have hZ_eq : Z xr = S xr - (1 / 4 : ℝ) * (n : ℝ) := by
        simp only [Z, Y, y1, S, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; ring
      rw [Set.mem_ofPred_eq, hZ_eq]; nlinarith [show S xr < (1 / 8 : ℝ) * (n : ℝ) from hxr]
    exact ((le_div_iff₀' hth).mpr ((mul_le_mul_of_nonneg_left (measureReal_mono hsub
      (measure_ne_top _ _)) hth.le).trans hmk)).trans_eq (by
        field_simp [(Nat.cast_pos.mpr hn).ne']; ring)
  rw [show {xr : Fin n → ℝ | (1 / 8 : ℝ) * (n : ℝ) ≤
      ((Finset.univ.filter fun j : Fin n ↦ xr j * x0 j < -1 / 2).card : ℝ)} = badᶜ from by
        ext xr; simp [bad, S, A1, Set.indicator, Set.mem_ofPred_eq, Finset.sum_boole],
    probReal_compl_eq_one_sub hbm]; linarith

/-! ### 4. Measurable Witness Events and Universal Selector Lower Bounds -/

/-- Block-error witness event for threshold $k$. -/
def risqBlockErrorWitnessEvent (m n : ℕ) (x0 : Fin n → ℝ) (k : ℝ) :
    Set (Matrix (Fin m) (Fin n) ℝ × ((Fin m → ℝ) × (Fin n → ℝ))) :=
  {ω | ω ∈ risqCoreGoodEvent m n x0 ∧ k * (n : ℝ) ≤
    ((Finset.univ.filter fun j : Fin n ↦ ω.2.2 j * x0 j < -1 / 2).card : ℝ)}
/-- Defining formula for `risqBlockErrorWitnessEvent`. -/
theorem risqBlockErrorWitnessEvent_def (m n : ℕ) (x0 : Fin n → ℝ) (k : ℝ) :
    risqBlockErrorWitnessEvent m n x0 k = {ω | ω ∈ risqCoreGoodEvent m n x0 ∧ k * (n : ℝ) ≤
      ((Finset.univ.filter fun j : Fin n ↦ ω.2.2 j * x0 j < -1 / 2).card : ℝ)} := by rfl
/-- Membership characterization for `risqBlockErrorWitnessEvent`. -/
@[simp, grind =] theorem mem_risqBlockErrorWitnessEvent_iff {m n : ℕ} {x0 : Fin n → ℝ} {k : ℝ}
    {ω : Matrix (Fin m) (Fin n) ℝ × ((Fin m → ℝ) × (Fin n → ℝ))} :
    ω ∈ risqBlockErrorWitnessEvent m n x0 k ↔ ω ∈ risqCoreGoodEvent m n x0 ∧ k * (n : ℝ) ≤
      ((Finset.univ.filter fun j : Fin n ↦ ω.2.2 j * x0 j < -1 / 2).card : ℝ) := by rfl

/-- Per-user error witness event for user $j$. -/
def risqUserErrorWitnessEvent (m n : ℕ) (x0 : Fin n → ℝ) (j : Fin n) :
    Set (Matrix (Fin m) (Fin n) ℝ × ((Fin m → ℝ) × (Fin n → ℝ))) :=
  {ω | ω ∈ risqCoreGoodEvent m n x0 ∧ ω.2.2 j * x0 j < -1 / 2}
/-- Defining formula for `risqUserErrorWitnessEvent`. -/
theorem risqUserErrorWitnessEvent_def (m n : ℕ) (x0 : Fin n → ℝ) (j : Fin n) :
    risqUserErrorWitnessEvent m n x0 j =
      {ω | ω ∈ risqCoreGoodEvent m n x0 ∧ ω.2.2 j * x0 j < -1 / 2} := by rfl
/-- Membership characterization for `risqUserErrorWitnessEvent`. -/
@[simp, grind =] theorem mem_risqUserErrorWitnessEvent_iff {m n : ℕ} {x0 : Fin n → ℝ} {j : Fin n}
    {ω : Matrix (Fin m) (Fin n) ℝ × ((Fin m → ℝ) × (Fin n → ℝ))} :
    ω ∈ risqUserErrorWitnessEvent m n x0 j ↔
      ω ∈ risqCoreGoodEvent m n x0 ∧ ω.2.2 j * x0 j < -1 / 2 := by rfl

private lemma risq_good_core_inter_cube_ge {m n : ℕ} (hn : 1 ≤ n) (hm : (m : ℝ) ≤ (n : ℝ) / 4000000)
    {σ b : ℝ} (hσ : 0 < σ) (hσn : σ ^ 2 ≤ (n : ℝ)) (hn15 : 15 ≤ n) {x0 : Fin n → ℝ}
    (hx0 : x0 ∈ bpskSet n) {E : Set (Fin n → ℝ)} (hE : MeasurableSet E)
    (hb : (uniformCubeMeasure n).real Eᶜ ≤ b) : 1 - (3 / 25 + b) ≤ (risqJointMeasure m n σ).real
      {ω | ω ∈ risqCoreGoodEvent m n x0 ∧ ω.2.2 ∈ E} := by
  let B₁ : Set (RΩ m n) := Prod.fst ⁻¹' (goodChannelSet m n)ᶜ
  let B₂ : Set (RΩ m n) := (fun ω : RΩ m n ↦ ω.2.2) ⁻¹' (unitCube n)ᶜ
  let B₃ : Set (RΩ m n) := {ω | ω.2.2 ∈ unitCube n ∧ (n : ℝ) ^ 2 / 40000 <
    sqNorm (receivedSignal ω.1 x0 ω.2.1 - ω.1.mulVec ((3 / 4 : ℝ) • ω.2.2))}
  have hH : MeasurePreserving (Prod.fst : RΩ m n → _) (risqJointMeasure m n σ)
      (gaussianChannelMeasure m n) := by rw [risqJointMeasure_def]; exact measurePreserving_fst
  have hxr : MeasurePreserving (fun ω : RΩ m n ↦ ω.2.2) (risqJointMeasure m n σ)
      (uniformCubeMeasure n) := by
    rw [risqJointMeasure_def]; exact measurePreserving_snd.comp measurePreserving_snd
  have hB₁ : (risqJointMeasure m n σ).real B₁ ≤ 1 / 50 := by
    rw [Measure.real_def, hH.measure_preimage
      (measurableSet_goodChannelSet m n).compl.nullMeasurableSet, ← Measure.real_def,
      probReal_compl_eq_one_sub (measurableSet_goodChannelSet m n)]
    have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 7 / 10) (by norm_num) hn15
    linarith [measureReal_goodChannelSet_ge (by exact_mod_cast (by linarith : (2000 * m : ℝ) ≤ n) :
      2000 * m ≤ n), (by norm_num : 2 * (7 / 10 : ℝ) ^ 15 ≤ 1 / 50)]
  have hB₂ : (risqJointMeasure m n σ).real B₂ = 0 := by
    have hms := (isCompact_unitCube n).isClosed.measurableSet
    rw [Measure.real_def, hxr.measure_preimage hms.compl.nullMeasurableSet, ← Measure.real_def,
      probReal_compl_eq_one_sub hms, measureReal_unitCube_uniformCubeMeasure]; ring
  have hB₃ : (risqJointMeasure m n σ).real B₃ ≤ 2 / 25 + 1 / 50 := by
    have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hmσ : 80000 * (m : ℝ) * σ ^ 2 ≤ 80000 * ((n : ℝ) / 4000000) * (n : ℝ) :=
      (mul_le_mul_of_nonneg_right (by linarith) (pow_pos hσ 2).le).trans
        (mul_le_mul_of_nonneg_left hσn (by positivity))
    exact (measureReal_residual_energy_tail_le (m := m) hn σ hx0).trans (add_le_add
      ((div_le_iff₀ hnp).mpr (by linarith)) ((div_le_iff₀ (sq_pos_of_pos hnp)).mpr (by linarith)))
  let ev : Set (RΩ m n) := {ω | ω ∈ risqCoreGoodEvent m n x0 ∧ ω.2.2 ∈ E}
  have hev : MeasurableSet ev := (measurableSet_risqCoreGoodEvent m n x0).inter
    (hE.preimage (measurable_snd.comp measurable_snd))
  have hsub : evᶜ ⊆ B₁ ∪ B₂ ∪ B₃ ∪ ((fun ω : RΩ m n ↦ ω.2.2) ⁻¹' Eᶜ) := fun ω hω ↦ by
    simp only [Set.mem_compl_iff, ev, Set.mem_ofPred_eq, mem_risqCoreGoodEvent_iff, not_and] at hω
    exact (em (ω.1 ∈ goodChannelSet m n)).elim (fun h1 ↦ (em (ω.2.2 ∈ unitCube n)).elim
      (fun h2 ↦ (em (sqNorm (receivedSignal ω.1 x0 ω.2.1 - ω.1.mulVec ((3 / 4 : ℝ) • ω.2.2)) ≤
        (n : ℝ) ^ 2 / 40000)).elim (fun h3 ↦ .inr (hω ⟨h1, h2, h3⟩))
          fun h3 ↦ .inl (.inr ⟨h2, not_le.mp h3⟩)) (.inl ∘ .inl ∘ .inr)) (.inl ∘ .inl ∘ .inl)
  have hc := (measureReal_mono hsub (measure_ne_top _ _)).trans <| (measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le
      (μ := risqJointMeasure m n σ) B₁ B₂).trans (add_le_add hB₁ hB₂.le)) hB₃))
      (by rw [Measure.real_def, hxr.measure_preimage hE.compl.nullMeasurableSet, ← Measure.real_def]
          exact hb : (risqJointMeasure m n σ).real ((fun ω : RΩ m n ↦ ω.2.2) ⁻¹' Eᶜ) ≤ b))
  rw [probReal_compl_eq_one_sub hev] at hc; linarith

/-- Block-error witness event probability lower bound $1 / 2$ for $m \le n / 4{,}000{,}000$. -/
theorem risq_block_error_prob_ge_half {σ : ℝ} (hσ : 0 < σ) :
    ∃ n0 : ℕ, ∀ n ≥ n0, ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) / 4000000 → ∀ x0 ∈ bpskSet n,
      (1 / 2 : ℝ) ≤ (risqJointMeasure m n σ).real (risqBlockErrorWitnessEvent m n x0 (1 / 8)) := by
  obtain ⟨Nσ, hNσ⟩ := exists_nat_ge (σ ^ 2); refine ⟨max 120 Nσ, fun n hn m hm x0 hx0 ↦ ?_⟩
  let E : Set (Fin n → ℝ) := {xr | (1 / 8 : ℝ) * (n : ℝ) ≤
    ((Finset.univ.filter fun j : Fin n ↦ xr j * x0 j < -1 / 2).card : ℝ)}
  have hE : MeasurableSet E := measurableSet_le measurable_const (by
    rw [show (fun xr : Fin n → ℝ ↦ ((Finset.univ.filter fun j : Fin n ↦ xr j * x0 j < -1 / 2).card
        : ℝ)) = fun xr ↦ ∑ j : Fin n, ({t : ℝ | t * x0 j < -1 / 2}).indicator (fun _ ↦ (1 : ℝ))
          (xr j) from by ext; simp [Set.indicator, Set.mem_ofPred_eq, Finset.sum_boole]]
    exact Finset.measurable_sum _ fun j _ ↦ (measurable_const.indicator (measurableSet_lt
      (measurable_id.mul measurable_const) measurable_const)).comp (measurable_pi_apply j))
  have hEc : (uniformCubeMeasure n).real Eᶜ ≤ 1 / 10 := by
    rw [probReal_compl_eq_one_sub hE]
    linarith [show 1 - 12 / (n : ℝ) ≤ (uniformCubeMeasure n).real E from
        measureReal_flip_count_ge_eighth_n (by omega) hx0,
      (div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < n))).mpr
        (by linarith [show (120 : ℝ) ≤ n by exact_mod_cast (by omega : 120 ≤ n)] :
          (12 : ℝ) ≤ 1 / 10 * n)]
  simpa [risqBlockErrorWitnessEvent_def, E] using (by linarith :
    (1 / 2 : ℝ) ≤ 1 - (3 / 25 + 1 / 10)).trans (risq_good_core_inter_cube_ge (by omega) hm hσ
      (hNσ.trans (by exact_mod_cast (by omega : Nσ ≤ n))) (by omega) hx0 hE hEc)

/-- Per-user error witness event probability lower bound $1 / 10$ for $m \le n / 4{,}000{,}000$. -/
theorem risq_user_error_prob_ge_tenth {σ : ℝ} (hσ : 0 < σ) :
    ∃ n0 : ℕ, ∀ n ≥ n0, ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) / 4000000 → ∀ x0 ∈ bpskSet n, ∀ j : Fin n,
      (1 / 10 : ℝ) ≤ (risqJointMeasure m n σ).real (risqUserErrorWitnessEvent m n x0 j) := by
  obtain ⟨Nσ, hNσ⟩ := exists_nat_ge (σ ^ 2); refine ⟨max 15 Nσ, fun n hn m hm x0 hx0 j ↦ ?_⟩
  have hE : MeasurableSet {xr : Fin n → ℝ | xr j * x0 j < -1 / 2} :=
    measurableSet_lt ((measurable_pi_apply j).mul measurable_const) measurable_const
  simpa [risqUserErrorWitnessEvent_def] using (by linarith : (1 / 10 : ℝ) ≤ 1 - (3 / 25 + 3 / 4)
    ).trans (risq_good_core_inter_cube_ge (by omega) hm hσ
      (hNσ.trans (by exact_mod_cast (by omega : Nσ ≤ n))) (by omega) hx0 hE
      (by rw [probReal_compl_eq_one_sub hE, measureReal_coord_flip_uniformCubeMeasure hx0 j]
          norm_num))

/-- Universal selector lower bound for box-constrained r-ISQ block error probability. -/
theorem risq_box_selector_block_error_ge_half {σ : ℝ} (hσ : 0 < σ) :
    ∃ n0 : ℕ, ∀ n ≥ n0, ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) / 4000000 →
      ∀ dec : Matrix (Fin m) (Fin n) ℝ → (Fin m → ℝ) → (Fin n → ℝ) → (Fin n → ℝ),
        (∀ H y xr, dec H y xr ∈ risqSolutionSet (isqBoxMinimizerSet H y) xr) → ∀ x0 ∈ bpskSet n,
        (1 / 2 : ℝ) ≤ (risqJointMeasure m n σ).real {ω | (1 / 8 : ℝ) * (n : ℝ) ≤
          (numSymbolErrors (dec ω.1 (receivedSignal ω.1 x0 ω.2.1) ω.2.2) x0 : ℝ)} :=
  (risq_block_error_prob_ge_half hσ).imp fun _ hn0 n hn m hm _ hdec x0 hx0 ↦
    (hn0 n hn m hm x0 hx0).trans (measureReal_mono (fun _ hω ↦ hω.2.trans (Nat.cast_le.mpr
      (risq_core_box_error_of_mem hx0 hω.1 _ (hdec _ _ _)).2)) (measure_ne_top _ _))
/-- Universal selector lower bound for affine-subspace r-ISQ block error probability. -/
theorem risq_affine_selector_block_error_ge_half {σ : ℝ} (hσ : 0 < σ) :
    ∃ n0 : ℕ, ∀ n ≥ n0, ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) / 4000000 →
      ∀ dec : Matrix (Fin m) (Fin n) ℝ → (Fin m → ℝ) → (Fin n → ℝ) → (Fin n → ℝ),
        (∀ H y xr, dec H y xr ∈ risqAffineSolutionSet H y xr) → ∀ x0 ∈ bpskSet n,
        (1 / 2 : ℝ) ≤ (risqJointMeasure m n σ).real {ω | (1 / 8 : ℝ) * (n : ℝ) ≤
          (numSymbolErrors (dec ω.1 (receivedSignal ω.1 x0 ω.2.1) ω.2.2) x0 : ℝ)} :=
  (risq_block_error_prob_ge_half hσ).imp fun _ hn0 n hn m hm _ hdec x0 hx0 ↦
    (hn0 n hn m hm x0 hx0).trans (measureReal_mono (fun _ hω ↦ hω.2.trans (Nat.cast_le.mpr
      (risq_core_affine_error_of_mem hx0 hω.1 _ (hdec _ _ _)).2)) (measure_ne_top _ _))
/-- Universal selector lower bound for box-constrained r-ISQ per-user error probability. -/
theorem risq_box_selector_user_error_ge_tenth {σ : ℝ} (hσ : 0 < σ) :
    ∃ n0 : ℕ, ∀ n ≥ n0, ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) / 4000000 →
      ∀ dec : Matrix (Fin m) (Fin n) ℝ → (Fin m → ℝ) → (Fin n → ℝ) → (Fin n → ℝ),
        (∀ H y xr, dec H y xr ∈ risqSolutionSet (isqBoxMinimizerSet H y) xr) → ∀ x0 ∈ bpskSet n,
        ∀ j : Fin n, (1 / 10 : ℝ) ≤ (risqJointMeasure m n σ).real
          {ω | dec ω.1 (receivedSignal ω.1 x0 ω.2.1) ω.2.2 j ≠ x0 j} :=
  (risq_user_error_prob_ge_tenth hσ).imp fun _ hn0 n hn m hm _ hdec x0 hx0 j ↦
    (hn0 n hn m hm x0 hx0 j).trans (measureReal_mono (fun _ hω ↦
      (risq_core_box_error_of_mem hx0 hω.1 _ (hdec _ _ _)).1 j hω.2) (measure_ne_top _ _))
/-- Universal selector lower bound for affine-subspace r-ISQ per-user error probability. -/
theorem risq_affine_selector_user_error_ge_tenth {σ : ℝ} (hσ : 0 < σ) :
    ∃ n0 : ℕ, ∀ n ≥ n0, ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) / 4000000 →
      ∀ dec : Matrix (Fin m) (Fin n) ℝ → (Fin m → ℝ) → (Fin n → ℝ) → (Fin n → ℝ),
        (∀ H y xr, dec H y xr ∈ risqAffineSolutionSet H y xr) → ∀ x0 ∈ bpskSet n,
        ∀ j : Fin n, (1 / 10 : ℝ) ≤ (risqJointMeasure m n σ).real
          {ω | dec ω.1 (receivedSignal ω.1 x0 ω.2.1) ω.2.2 j ≠ x0 j} :=
  (risq_user_error_prob_ge_tenth hσ).imp fun _ hn0 n hn m hm _ hdec x0 hx0 j ↦
    (hn0 n hn m hm x0 hx0 j).trans (measureReal_mono (fun _ hω ↦
      (risq_core_affine_error_of_mem hx0 hω.1 _ (hdec _ _ _)).1 j hω.2) (measure_ne_top _ _))

/-! ### 5. Explicit Disproof Theorems and Non-Vacuity Witness -/

private lemma exists_nat_alphaSeq_ceil_le {ξ : ℝ} (hξ0 : 0 < ξ) :
    ∃ N : ℕ, ∀ n ≥ N, (⌈(1 / (Real.log (n : ℝ)) ^ ξ) * (n : ℝ)⌉₊ : ℝ) ≤ (n : ℝ) / 4000000 := by
  obtain ⟨N0, hN0⟩ := exists_nat_gt (Real.exp ((8000000 : ℝ) ^ (1 / ξ)))
  refine ⟨max N0 8000000, fun n hn ↦ ?_⟩
  have hlog : (8000000 : ℝ) ^ (1 / ξ) < Real.log (n : ℝ) := by
    rw [← Real.log_exp ((8000000 : ℝ) ^ (1 / ξ))]
    exact Real.log_lt_log (Real.exp_pos _) (hN0.trans_le (by exact_mod_cast (by omega : N0 ≤ n)))
  have hpow : (8000000 : ℝ) ≤ (Real.log (n : ℝ)) ^ ξ := by
    have h := Real.rpow_le_rpow (by positivity) hlog.le hξ0.le
    rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hξ0.ne', Real.rpow_one] at h
  have h800 : (8000000 : ℝ) ≤ n := by exact_mod_cast (by omega : 8000000 ≤ n)
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (1 / (Real.log (n : ℝ)) ^ ξ) * (n : ℝ)),
    mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) hpow) (Nat.cast_nonneg n)]

private lemma one_lt_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log (n : ℝ) := by
  simpa using Real.log_lt_log (Real.exp_pos 1) ((Real.exp_one_lt_d9.trans_le
    (by norm_num : (2.7182818286 : ℝ) ≤ 3)).trans_le (by exact_mod_cast hn))

private lemma disproof_block_exact_contra {σ : ℝ} (S : ∀ m n : ℕ, RSet m n)
    (hsel : ∃ n1 : ℕ, ∀ n ≥ n1, ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) / 4000000 → ∀ dec : RDec m n,
      (∀ H y xr, dec H y xr ∈ S m n H y xr) → ∀ x0 ∈ bpskSet n, (1 / 2 : ℝ) ≤
        (risqJointMeasure m n σ).real {ω | (1 / 8 : ℝ) * (n : ℝ) ≤
          (numSymbolErrors (dec ω.1 (receivedSignal ω.1 x0 ω.2.1) ω.2.2) x0 : ℝ)})
    (dec : ∀ m n : ℕ, RDec m n) (hdec : ∀ m n H y xr, dec m n H y xr ∈ S m n H y xr)
    (x0 : ∀ n : ℕ, Fin n → ℝ) (hx0 : ∀ n, x0 n ∈ bpskSet n)
    (hex : ∃ d > 0, ∃ n0 : ℕ, ∀ n ≥ n0, ∀ m : ℕ, (m : ℝ) = (1 / 8000000 : ℝ) * (n : ℝ) →
      (risqJointMeasure m n σ).real {ω | (1 / 8 : ℝ) * (n : ℝ) ≤ (numSymbolErrors
        (dec m n ω.1 (receivedSignal ω.1 (x0 n) ω.2.1) ω.2.2) (x0 n) : ℝ)} ≤
        (2 : ℝ) ^ (-d * (n : ℝ) * Real.log (n : ℝ))) : False := by
  obtain ⟨n1, hsel⟩ := hsel; obtain ⟨d, hd, n0, hupper⟩ := hex
  obtain ⟨Nd, hNd⟩ := exists_nat_ge (2 / d)
  let q := max (max n0 n1) (max 3 Nd); let n := 8000000 * q
  have hdn : 2 ≤ d * (n : ℝ) := (div_le_iff₀' hd).mp (hNd.trans (by
    exact_mod_cast (by omega : Nd ≤ n)))
  have hlog : 1 ≤ Real.log (n : ℝ) := (one_lt_log_of_three_le (by omega)).le
  have hpow : (2 : ℝ) ^ (-d * (n : ℝ) * Real.log (n : ℝ)) ≤ 1 / 4 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two
      (show -d * (n : ℝ) * Real.log (n : ℝ) ≤ -2 by nlinarith)).trans_eq (by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two,
          Real.rpow_natCast]; norm_num)
  have hmq : (q : ℝ) = (1 / 8000000 : ℝ) * (n : ℝ) := by
    simp only [n, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hmq_le : (q : ℝ) ≤ (n : ℝ) / 4000000 := by linarith
  linarith [hsel n (by omega) q hmq_le (dec q n) (hdec q n) (x0 n) (hx0 n),
    hupper n (by omega) q hmq]

private lemma disproof_block_seq_contra {σ : ℝ} {Nα : ℕ} (S : ∀ m n : ℕ, RSet m n)
    (hsel : ∃ n1 : ℕ, ∀ n ≥ n1, ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) / 4000000 → ∀ dec : RDec m n,
      (∀ H y xr, dec H y xr ∈ S m n H y xr) → ∀ x0 ∈ bpskSet n, (1 / 2 : ℝ) ≤
        (risqJointMeasure m n σ).real {ω | (1 / 8 : ℝ) * (n : ℝ) ≤
          (numSymbolErrors (dec ω.1 (receivedSignal ω.1 x0 ω.2.1) ω.2.2) x0 : ℝ)})
    {m : ℕ → ℕ} {L : ℕ → ℝ} (hm : ∀ n ≥ Nα, (m n : ℝ) ≤ (n : ℝ) / 4000000)
    (hL : ∀ n ≥ Nα, 1 ≤ L n) (dec : ∀ n, RDec (m n) n)
    (hdec : ∀ n H y xr, dec n H y xr ∈ S (m n) n H y xr)
    (x0 : ∀ n, Fin n → ℝ) (hx0 : ∀ n, x0 n ∈ bpskSet n)
    (hex : ∃ d > 0, ∃ n0 : ℕ, ∀ n ≥ n0, (risqJointMeasure (m n) n σ).real
      {ω | (1 / 8 : ℝ) * (n : ℝ) ≤ (numSymbolErrors (dec n ω.1 (receivedSignal ω.1 (x0 n) ω.2.1)
        ω.2.2) (x0 n) : ℝ)} ≤ (2 : ℝ) ^ (-d * (n : ℝ) * L n)) : False := by
  obtain ⟨n1, hsel⟩ := hsel; obtain ⟨d, hd, n0, hupper⟩ := hex
  obtain ⟨Nd, hNd⟩ := exists_nat_ge (2 / d); let n := max (max n0 n1) (max Nα Nd)
  have hdn : 2 ≤ d * (n : ℝ) := (div_le_iff₀' hd).mp (hNd.trans (by
    exact_mod_cast (by omega : Nd ≤ n)))
  have hpow : (2 : ℝ) ^ (-d * (n : ℝ) * L n) ≤ 1 / 4 := (Real.rpow_le_rpow_of_exponent_le one_le_two
    (show -d * (n : ℝ) * L n ≤ -2 by nlinarith [hL n (by omega)])).trans_eq (by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two,
        Real.rpow_natCast]; norm_num)
  linarith [hsel n (by omega) (m n) (hm n (by omega)) (dec n) (hdec n) (x0 n) (hx0 n),
    hupper n (by omega)]

private lemma not_tendsto_user_error_of_sel {σ : ℝ} {Nα : ℕ} {m N : ℕ → ℕ}
    (S : ∀ m' n' : ℕ, RSet m' n') (hsel : ∃ n0 : ℕ, ∀ n' ≥ n0, ∀ m' : ℕ,
      (m' : ℝ) ≤ (n' : ℝ) / 4000000 → ∀ dec : RDec m' n', (∀ H y xr, dec H y xr ∈ S m' n' H y xr) →
      ∀ x0 ∈ bpskSet n', ∀ j : Fin n', (1 / 10 : ℝ) ≤ (risqJointMeasure m' n' σ).real
        {ω | dec ω.1 (receivedSignal ω.1 x0 ω.2.1) ω.2.2 j ≠ x0 j})
    (hN : ∀ n, n ≤ N n) (hm : ∀ n ≥ Nα, (m n : ℝ) ≤ (N n : ℝ) / 4000000)
    (dec : ∀ n, RDec (m n) (N n)) (hdec : ∀ n H y xr, dec n H y xr ∈ S (m n) (N n) H y xr)
    (x0 : ∀ n, Fin (N n) → ℝ) (hx0 : ∀ n, x0 n ∈ bpskSet (N n)) (j : ∀ n, Fin (N n)) :
    ¬ Filter.Tendsto (fun n ↦ (risqJointMeasure (m n) (N n) σ).real
      {ω | dec n ω.1 (receivedSignal ω.1 (x0 n) ω.2.1) ω.2.2 (j n) ≠ x0 n (j n)})
      Filter.atTop (nhds 0) := by
  obtain ⟨n0, hsel⟩ := hsel; intro ht; obtain ⟨n1, hn1⟩ := Metric.tendsto_atTop.mp ht (1 / 10)
    (by norm_num); let n := max (max n0 Nα) n1
  have hge := hsel (N n) (le_trans (by omega : n0 ≤ n) (hN n)) (m n) (hm n (by omega))
    (dec n) (hdec n) (x0 n) (hx0 n) (j n)
  have hlt := hn1 n (by omega); rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)] at hlt
  linarith

private lemma disproof_rate_exact_contra {σ γ : ℝ} (hγ0 : 0 < γ) (S : ∀ m n : ℕ, RSet m n)
    (hsel : ∃ n1 : ℕ, ∀ n ≥ n1, ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) / 4000000 → ∀ dec : RDec m n,
      (∀ H y xr, dec H y xr ∈ S m n H y xr) → ∀ x0 ∈ bpskSet n, ∀ j : Fin n, (1 / 10 : ℝ) ≤
        (risqJointMeasure m n σ).real {ω | dec ω.1 (receivedSignal ω.1 x0 ω.2.1) ω.2.2 j ≠ x0 j})
    (dec : ∀ m n : ℕ, RDec m n) (hdec : ∀ m n H y xr, dec m n H y xr ∈ S m n H y xr)
    (x0 : ∀ n : ℕ, Fin n → ℝ) (hx0 : ∀ n, x0 n ∈ bpskSet n)
    (hex : ∃ n0 : ℕ, ∀ n ≥ n0, ∀ m : ℕ, (m : ℝ) = (1 / 8000000 : ℝ) * (n : ℝ) → ∀ j : Fin n,
      (risqJointMeasure m n σ).real {ω | dec m n ω.1 (receivedSignal ω.1 (x0 n) ω.2.1) ω.2.2 j ≠
        x0 n j} ≤ (n : ℝ) ^ (-γ)) : False := by
  obtain ⟨n1, hsel⟩ := hsel; obtain ⟨n0, hupper⟩ := hex
  obtain ⟨Nγ, hNγ⟩ := exists_nat_gt ((11 : ℝ) ^ (1 / γ))
  let q := max (max n0 n1) (max 1 Nγ); let n := 8000000 * q; let j0 : Fin n := ⟨0, by omega⟩
  have hgt : (11 : ℝ) ^ (1 / γ) < (n : ℝ) := hNγ.trans_le (by exact_mod_cast (by omega : Nγ ≤ n))
  have hpow : (11 : ℝ) ≤ (n : ℝ) ^ γ := by
    have h := Real.rpow_le_rpow (by positivity) hgt.le hγ0.le
    rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 11), one_div_mul_cancel hγ0.ne',
      Real.rpow_one] at h
  have hlt : (n : ℝ) ^ (-γ) < 1 / 10 := by
    rw [Real.rpow_neg (Nat.cast_nonneg n), one_div, inv_lt_comm₀ (by positivity) (by norm_num)]
    linarith
  have hmq : (q : ℝ) = (1 / 8000000 : ℝ) * (n : ℝ) := by
    simp only [n, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hmq_le : (q : ℝ) ≤ (n : ℝ) / 4000000 := by linarith
  linarith [hsel n (by omega) q hmq_le (dec q n) (hdec q n) (x0 n) (hx0 n) j0,
    hupper n (by omega) q hmq j0]

/-- Failure of super-exponential block-error decay for box-constrained r-ISQ at constant antenna
ratio $m = \frac{1}{8{,}000{,}000} n$: for every $\sigma > 0$, every box-constrained r-ISQ
tie-breaking selector `dec`, and every BPSK codeword sequence `x0`, the bound
$P_e^{1/8} \le 2^{-d n \log n}$ fails for all $d > 0$ and $n_0 \in \mathbb{N}$. -/
theorem disproof_thm_main_risq_block_error {σ : ℝ} (hσ : 0 < σ)
    (dec : ∀ m n : ℕ, Matrix (Fin m) (Fin n) ℝ → (Fin m → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hdec : ∀ m n H y xr, dec m n H y xr ∈ risqSolutionSet (isqBoxMinimizerSet H y) xr)
    (x0 : ∀ n : ℕ, Fin n → ℝ) (hx0 : ∀ n, x0 n ∈ bpskSet n) :
    ¬ (∃ d > 0, ∃ n0 : ℕ, ∀ n ≥ n0, ∀ m : ℕ, (m : ℝ) = (1 / 8000000 : ℝ) * (n : ℝ) →
      (risqJointMeasure m n σ).real {ω | (1 / 8 : ℝ) * (n : ℝ) ≤ (numSymbolErrors
        (dec m n ω.1 (receivedSignal ω.1 (x0 n) ω.2.1) ω.2.2) (x0 n) : ℝ)} ≤
        (2 : ℝ) ^ (-d * (n : ℝ) * Real.log (n : ℝ))) :=
  disproof_block_exact_contra (fun _ _ H y xr ↦ risqSolutionSet (isqBoxMinimizerSet H y) xr)
    (risq_box_selector_block_error_ge_half hσ) dec hdec x0 hx0

/-- Failure of super-exponential block-error decay for affine-subspace r-ISQ at constant antenna
ratio $m = \frac{1}{8{,}000{,}000} n$: for every $\sigma > 0$, every affine-subspace r-ISQ
tie-breaking selector `dec`, and every BPSK codeword sequence `x0`, the bound
$P_e^{1/8} \le 2^{-d n \log n}$ fails for all $d > 0$ and $n_0 \in \mathbb{N}$. -/
theorem disproof_thm_main_risq_affine_block_error {σ : ℝ} (hσ : 0 < σ)
    (dec : ∀ m n : ℕ, Matrix (Fin m) (Fin n) ℝ → (Fin m → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hdec : ∀ m n H y xr, dec m n H y xr ∈ risqAffineSolutionSet H y xr)
    (x0 : ∀ n : ℕ, Fin n → ℝ) (hx0 : ∀ n, x0 n ∈ bpskSet n) :
    ¬ (∃ d > 0, ∃ n0 : ℕ, ∀ n ≥ n0, ∀ m : ℕ, (m : ℝ) = (1 / 8000000 : ℝ) * (n : ℝ) →
      (risqJointMeasure m n σ).real {ω | (1 / 8 : ℝ) * (n : ℝ) ≤ (numSymbolErrors
        (dec m n ω.1 (receivedSignal ω.1 (x0 n) ω.2.1) ω.2.2) (x0 n) : ℝ)} ≤
        (2 : ℝ) ^ (-d * (n : ℝ) * Real.log (n : ℝ))) :=
  disproof_block_exact_contra (fun _ _ H y xr ↦ risqAffineSolutionSet H y xr)
    (risq_affine_selector_block_error_ge_half hσ) dec hdec x0 hx0

/-- Non-vanishing per-user symbol error probability for both box-constrained and affine-subspace
r-ISQ at exact constant antenna ratio $m = \frac{1}{8{,}000{,}000} n$ ($m = q + 1$,
$n = 8{,}000{,}000 (q + 1)$): for every valid tie-breaking selector `dec`, BPSK codeword sequence
`x0`, and user index `j`, the per-user symbol error probability does not tend to $0$. -/
theorem disproof_thm_main2_risq_per_user_error {σ : ℝ} (hσ : 0 < σ) :
    (∀ dec : ∀ q, Matrix (Fin (q + 1)) (Fin (8000000 * (q + 1))) ℝ →
        (Fin (q + 1) → ℝ) → (Fin (8000000 * (q + 1)) → ℝ) → Fin (8000000 * (q + 1)) → ℝ,
      (∀ q H y xr, dec q H y xr ∈ risqSolutionSet (isqBoxMinimizerSet H y) xr) →
      ∀ x0 : ∀ q, Fin (8000000 * (q + 1)) → ℝ, (∀ q, x0 q ∈ bpskSet (8000000 * (q + 1))) →
      ∀ j : ∀ q, Fin (8000000 * (q + 1)), ¬ Filter.Tendsto (fun q ↦
        (risqJointMeasure (q + 1) (8000000 * (q + 1)) σ).real
          {ω | dec q ω.1 (receivedSignal ω.1 (x0 q) ω.2.1) ω.2.2 (j q) ≠ x0 q (j q)})
        Filter.atTop (nhds 0)) ∧
    (∀ dec : ∀ q, Matrix (Fin (q + 1)) (Fin (8000000 * (q + 1))) ℝ →
        (Fin (q + 1) → ℝ) → (Fin (8000000 * (q + 1)) → ℝ) → Fin (8000000 * (q + 1)) → ℝ,
      (∀ q H y xr, dec q H y xr ∈ risqAffineSolutionSet H y xr) →
      ∀ x0 : ∀ q, Fin (8000000 * (q + 1)) → ℝ, (∀ q, x0 q ∈ bpskSet (8000000 * (q + 1))) →
      ∀ j : ∀ q, Fin (8000000 * (q + 1)), ¬ Filter.Tendsto (fun q ↦
        (risqJointMeasure (q + 1) (8000000 * (q + 1)) σ).real
          {ω | dec q ω.1 (receivedSignal ω.1 (x0 q) ω.2.1) ω.2.2 (j q) ≠ x0 q (j q)})
        Filter.atTop (nhds 0)) :=
  ⟨not_tendsto_user_error_of_sel (m := fun q ↦ q + 1) (N := fun q ↦ 8000000 * (q + 1)) (Nα := 0)
      (fun _ _ H y xr ↦ risqSolutionSet (isqBoxMinimizerSet H y) xr)
      (risq_box_selector_user_error_ge_tenth hσ) (fun q ↦ by omega) fun q _ ↦ by
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; linarith,
   not_tendsto_user_error_of_sel (m := fun q ↦ q + 1) (N := fun q ↦ 8000000 * (q + 1)) (Nα := 0)
      (fun _ _ H y xr ↦ risqAffineSolutionSet H y xr)
      (risq_affine_selector_user_error_ge_tenth hσ) (fun q ↦ by omega) fun q _ ↦ by
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; linarith⟩

/-- Failure of sub-exponential block-error decay for both r-ISQ variants under the vanishing
antenna ratio $\alpha_n = (\log n)^{-\xi}$ ($0 < \xi < 1$): for every valid tie-breaking selector
`dec` and every BPSK codeword sequence `x0`, the bound $P_e^{1/8} \le 2^{-d n (\log n)^{1-\xi}}$
fails for all $d > 0$ and $n_0 \in \mathbb{N}$. -/
theorem disproof_thm_mainseq_risq_block_error {σ ξ : ℝ} (hσ : 0 < σ) (hξ0 : 0 < ξ)
    (hξ1 : ξ < 1) :
    (∀ dec : ∀ n : ℕ, Matrix (Fin ⌈(1 / (Real.log (n : ℝ)) ^ ξ) * (n : ℝ)⌉₊) (Fin n) ℝ →
        (Fin ⌈(1 / (Real.log (n : ℝ)) ^ ξ) * (n : ℝ)⌉₊ → ℝ) → (Fin n → ℝ) → Fin n → ℝ,
      (∀ n H y xr, dec n H y xr ∈ risqSolutionSet (isqBoxMinimizerSet H y) xr) →
      ∀ x0 : ∀ n : ℕ, Fin n → ℝ, (∀ n, x0 n ∈ bpskSet n) →
      ¬ (∃ d > 0, ∃ n0 : ℕ, ∀ n ≥ n0,
        (risqJointMeasure ⌈(1 / (Real.log (n : ℝ)) ^ ξ) * (n : ℝ)⌉₊ n σ).real
          {ω | (1 / 8 : ℝ) * (n : ℝ) ≤ (numSymbolErrors
            (dec n ω.1 (receivedSignal ω.1 (x0 n) ω.2.1) ω.2.2) (x0 n) : ℝ)} ≤
          (2 : ℝ) ^ (-d * (n : ℝ) * (Real.log (n : ℝ)) ^ (1 - ξ)))) ∧
    (∀ dec : ∀ n : ℕ, Matrix (Fin ⌈(1 / (Real.log (n : ℝ)) ^ ξ) * (n : ℝ)⌉₊) (Fin n) ℝ →
        (Fin ⌈(1 / (Real.log (n : ℝ)) ^ ξ) * (n : ℝ)⌉₊ → ℝ) → (Fin n → ℝ) → Fin n → ℝ,
      (∀ n H y xr, dec n H y xr ∈ risqAffineSolutionSet H y xr) →
      ∀ x0 : ∀ n : ℕ, Fin n → ℝ, (∀ n, x0 n ∈ bpskSet n) →
      ¬ (∃ d > 0, ∃ n0 : ℕ, ∀ n ≥ n0,
        (risqJointMeasure ⌈(1 / (Real.log (n : ℝ)) ^ ξ) * (n : ℝ)⌉₊ n σ).real
          {ω | (1 / 8 : ℝ) * (n : ℝ) ≤ (numSymbolErrors
            (dec n ω.1 (receivedSignal ω.1 (x0 n) ω.2.1) ω.2.2) (x0 n) : ℝ)} ≤
          (2 : ℝ) ^ (-d * (n : ℝ) * (Real.log (n : ℝ)) ^ (1 - ξ)))) := by
  obtain ⟨Nα, hNα⟩ := exists_nat_alphaSeq_ceil_le hξ0
  have hL : ∀ n ≥ max Nα 3, 1 ≤ (Real.log (n : ℝ)) ^ (1 - ξ) := fun n hn ↦
    Real.one_le_rpow (one_lt_log_of_three_le (by omega)).le (by linarith)
  exact ⟨fun dec hdec x0 hx0 ↦ disproof_block_seq_contra
      (fun _ _ H y xr ↦ risqSolutionSet (isqBoxMinimizerSet H y) xr)
      (risq_box_selector_block_error_ge_half hσ) (fun n hn ↦ hNα n (by omega)) hL dec hdec x0 hx0,
    fun dec hdec x0 hx0 ↦ disproof_block_seq_contra
      (fun _ _ H y xr ↦ risqAffineSolutionSet H y xr)
      (risq_affine_selector_block_error_ge_half hσ)
      (fun n hn ↦ hNα n (by omega)) hL dec hdec x0 hx0⟩

/-- Non-vanishing per-user symbol error probability for both box-constrained and affine-subspace
r-ISQ under the vanishing antenna ratio $\alpha_n = (\log n)^{-\xi}$ ($\xi > 0$). -/
theorem disproof_thm4_vanishing_alpha_per_user_error {σ ξ : ℝ} (hσ : 0 < σ) (hξ0 : 0 < ξ) :
    (∀ dec : ∀ n, Matrix (Fin ⌈(1 / (Real.log ((n + 2 : ℕ) : ℝ)) ^ ξ) * ((n + 2 : ℕ) : ℝ)⌉₊)
        (Fin (n + 2)) ℝ → (Fin ⌈(1 / (Real.log ((n + 2 : ℕ) : ℝ)) ^ ξ) * ((n + 2 : ℕ) : ℝ)⌉₊ →
        ℝ) → (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ,
      (∀ n H y xr, dec n H y xr ∈ risqSolutionSet (isqBoxMinimizerSet H y) xr) →
      ∀ x0 : ∀ n, Fin (n + 2) → ℝ, (∀ n, x0 n ∈ bpskSet (n + 2)) → ∀ j : ∀ n, Fin (n + 2),
      ¬ Filter.Tendsto (fun n ↦ (risqJointMeasure ⌈(1 / (Real.log ((n + 2 : ℕ) : ℝ)) ^ ξ) *
        ((n + 2 : ℕ) : ℝ)⌉₊ (n + 2) σ).real {ω | dec n ω.1 (receivedSignal ω.1 (x0 n) ω.2.1)
          ω.2.2 (j n) ≠ x0 n (j n)}) Filter.atTop (nhds 0)) ∧
    (∀ dec : ∀ n, Matrix (Fin ⌈(1 / (Real.log ((n + 2 : ℕ) : ℝ)) ^ ξ) * ((n + 2 : ℕ) : ℝ)⌉₊)
        (Fin (n + 2)) ℝ → (Fin ⌈(1 / (Real.log ((n + 2 : ℕ) : ℝ)) ^ ξ) * ((n + 2 : ℕ) : ℝ)⌉₊ →
        ℝ) → (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ,
      (∀ n H y xr, dec n H y xr ∈ risqAffineSolutionSet H y xr) →
      ∀ x0 : ∀ n, Fin (n + 2) → ℝ, (∀ n, x0 n ∈ bpskSet (n + 2)) → ∀ j : ∀ n, Fin (n + 2),
      ¬ Filter.Tendsto (fun n ↦ (risqJointMeasure ⌈(1 / (Real.log ((n + 2 : ℕ) : ℝ)) ^ ξ) *
        ((n + 2 : ℕ) : ℝ)⌉₊ (n + 2) σ).real {ω | dec n ω.1 (receivedSignal ω.1 (x0 n) ω.2.1)
          ω.2.2 (j n) ≠ x0 n (j n)}) Filter.atTop (nhds 0)) := by
  obtain ⟨Nα, hNα⟩ := exists_nat_alphaSeq_ceil_le hξ0
  exact ⟨not_tendsto_user_error_of_sel
      (m := fun n ↦ ⌈(1 / (Real.log ((n + 2 : ℕ) : ℝ)) ^ ξ) * ((n + 2 : ℕ) : ℝ)⌉₊)
      (N := fun n ↦ n + 2) (Nα := Nα)
      (fun _ _ H y xr ↦ risqSolutionSet (isqBoxMinimizerSet H y) xr)
      (risq_box_selector_user_error_ge_tenth hσ) (fun n ↦ by omega)
      fun n hn ↦ hNα (n + 2) (by omega),
    not_tendsto_user_error_of_sel
      (m := fun n ↦ ⌈(1 / (Real.log ((n + 2 : ℕ) : ℝ)) ^ ξ) * ((n + 2 : ℕ) : ℝ)⌉₊)
      (N := fun n ↦ n + 2) (Nα := Nα)
      (fun _ _ H y xr ↦ risqAffineSolutionSet H y xr)
      (risq_affine_selector_user_error_ge_tenth hσ) (fun n ↦ by omega)
      fun n hn ↦ hNα (n + 2) (by omega)⟩

/-- Failure of polynomial per-user error decay $P_e \le n^{-\gamma}$ ($\gamma > 0$) for both
box-constrained and affine-subspace r-ISQ at exact constant antenna ratio
$m = \frac{1}{8{,}000{,}000} n$. -/
theorem disproof_section6d_sublinear_risq_rate {σ γ : ℝ} (hσ : 0 < σ) (hγ0 : 0 < γ) :
    (∀ dec : ∀ m n : ℕ, Matrix (Fin m) (Fin n) ℝ → (Fin m → ℝ) → (Fin n → ℝ) → (Fin n → ℝ),
      (∀ m n H y xr, dec m n H y xr ∈ risqSolutionSet (isqBoxMinimizerSet H y) xr) →
      ∀ x0 : ∀ n : ℕ, Fin n → ℝ, (∀ n, x0 n ∈ bpskSet n) →
      ¬ (∃ n0 : ℕ, ∀ n ≥ n0, ∀ m : ℕ, (m : ℝ) = (1 / 8000000 : ℝ) * (n : ℝ) → ∀ j : Fin n,
        (risqJointMeasure m n σ).real {ω | dec m n ω.1 (receivedSignal ω.1 (x0 n) ω.2.1) ω.2.2 j ≠
          x0 n j} ≤ (n : ℝ) ^ (-γ))) ∧
    (∀ dec : ∀ m n : ℕ, Matrix (Fin m) (Fin n) ℝ → (Fin m → ℝ) → (Fin n → ℝ) → (Fin n → ℝ),
      (∀ m n H y xr, dec m n H y xr ∈ risqAffineSolutionSet H y xr) →
      ∀ x0 : ∀ n : ℕ, Fin n → ℝ, (∀ n, x0 n ∈ bpskSet n) →
      ¬ (∃ n0 : ℕ, ∀ n ≥ n0, ∀ m : ℕ, (m : ℝ) = (1 / 8000000 : ℝ) * (n : ℝ) → ∀ j : Fin n,
        (risqJointMeasure m n σ).real {ω | dec m n ω.1 (receivedSignal ω.1 (x0 n) ω.2.1) ω.2.2 j ≠
          x0 n j} ≤ (n : ℝ) ^ (-γ))) :=
  ⟨fun dec hdec x0 hx0 ↦ disproof_rate_exact_contra hγ0
      (fun _ _ H y xr ↦ risqSolutionSet (isqBoxMinimizerSet H y) xr)
      (risq_box_selector_user_error_ge_tenth hσ) dec hdec x0 hx0,
   fun dec hdec x0 hx0 ↦ disproof_rate_exact_contra hγ0
      (fun _ _ H y xr ↦ risqAffineSolutionSet H y xr)
      (risq_affine_selector_user_error_ge_tenth hσ) dec hdec x0 hx0⟩

/-- Non-vacuity witness showing all standing hypotheses of the r-ISQ disproofs are simultaneously
inhabited (including exact integer ratio $m = \frac{1}{8{,}000{,}000} n$). -/
theorem risq_standing_hypotheses_nonvacuous :
    ∃ (α σ ξ k : ℝ) (n m : ℕ) (x0 : Fin n → ℝ)
      (decBox decAff : Matrix (Fin m) (Fin n) ℝ → (Fin m → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)),
      0 < α ∧ 0 < σ ∧ (0 < ξ ∧ ξ < 1) ∧ 0 < k ∧ 1 ≤ n ∧ (m : ℝ) = α * (n : ℝ) ∧ 1 ≤ m ∧
        (m : ℝ) ≤ (n : ℝ) / 4000000 ∧ x0 ∈ bpskSet n ∧
        IsProbabilityMeasure (risqJointMeasure m n σ) ∧
        (∀ H y xr, decBox H y xr ∈ risqSolutionSet (isqBoxMinimizerSet H y) xr) ∧
        (∀ H y xr, decAff H y xr ∈ risqAffineSolutionSet H y xr) :=
  ⟨1 / 8000000, 1, 1 / 2, 1 / 8, 8000000, 1, fun _ ↦ 1,
    fun H y xr ↦ (risqSolutionSet_box_nonempty H y xr).some,
    fun H y xr ↦ (risqAffineSolutionSet_nonempty H y xr).some, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num⟩, by norm_num, by omega, by norm_num,
    by omega, by norm_num, one_mem_bpskSet 8000000, inferInstance,
    fun H y xr ↦ (risqSolutionSet_box_nonempty H y xr).some_mem,
    fun H y xr ↦ (risqAffineSolutionSet_nonempty H y xr).some_mem⟩

end Papers.arxiv_1404_2352
end
