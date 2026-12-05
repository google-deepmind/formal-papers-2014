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

public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_1404_2352.SystemModel
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gaussian Noise, Joint Channel Measures, ML Decoding Error Bound, and Per-User Decomposition

This module builds the canonical noise, uniform cube, and joint product probability measures for
the uplink SIMO MAC model, defines the genuine maximum-likelihood (ML) decoding error event and
error probability on `mlSolutionSet`, proves Theorem 1 on exponential block
error decay under ML decoding, and establishes the probabilistic per-user symbol error
decomposition from Section IV of Mainak Chowdhury and Andrea Goldsmith, *"Low-complexity Decoding
is Asymptotically Optimal in the SIMO MAC"*, arXiv:1404.2352 (v1).

## Main declarations

- **Canonical probability measures**: `gaussianNoiseMeasure`, `channelNoiseMeasure`,
  `uniformCubeMeasure`, `risqJointMeasure` and their `IsProbabilityMeasure` instances.
- **BPSK constellation combinatorics**: `bpskFinset`, `mem_bpskFinset_iff`,
  `card_bpskFinset_filter_numSymbolErrors`.
- **ML decoding error event & Theorem 1**: `mlErrorEvent`, `measurableSet_mlErrorEvent`,
  `mlErrorProb`, `map_dotProduct_gaussianNoiseMeasure`,
  `measureReal_sqNorm_le_two_mul_dotProduct_gaussianNoiseMeasure`,
  `measureReal_mulVec_eq_zero_gaussianChannelMeasure`, `mlErrorProb_le_mlUnionBound`,
  `thm_log2_ml_error_bound`, `thm_log2_ml_selector_error_bound`.
- **Per-user symbol error decomposition**: `expected_numSymbolErrors_div_le`.

## Source correspondence

`reliable_uncoded_transmission_low_complexity_decoder_journal.tex`:
- Section II–III (lines 153–199):
  `gaussianNoiseMeasure`, `channelNoiseMeasure`, `uniformCubeMeasure`, `risqJointMeasure`,
  `mlErrorEvent`, `mlErrorProb`, `mlErrorProb_le_mlUnionBound`, `thm_log2_ml_error_bound`,
  `thm_log2_ml_selector_error_bound`.
- Section IV (line 378): `expected_numSymbolErrors_div_le`.

## Formalization notes

None.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_1404_2352

/-! ### Canonical Noise, Uniform Cube, and Joint Probability Measures -/

/-- The i.i.d. $\mathcal{N}(0, \sigma^2)$ additive Gaussian noise measure on $\mathbb{R}^m$. -/
def gaussianNoiseMeasure (m : ℕ) (σ : ℝ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ : Fin m ↦ ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩

/-- Defining formula for `gaussianNoiseMeasure`. -/
theorem gaussianNoiseMeasure_def (m : ℕ) (σ : ℝ) :
    gaussianNoiseMeasure m σ =
      Measure.pi fun _ : Fin m ↦ ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := by rfl

instance isProbabilityMeasure_gaussianNoiseMeasure (m : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (gaussianNoiseMeasure m σ) := by
  have : IsProbabilityMeasure (ProbabilityTheory.gaussianReal (0 : ℝ) ⟨σ ^ 2, sq_nonneg σ⟩) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  rw [gaussianNoiseMeasure_def]
  exact Measure.pi.instIsProbabilityMeasure _

/-- The joint channel-and-noise product probability measure on $\mathbb{R}^{m \times n} \times
\mathbb{R}^m$. -/
def channelNoiseMeasure (m n : ℕ) (σ : ℝ) :
    Measure (Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ)) :=
  (gaussianChannelMeasure m n).prod (gaussianNoiseMeasure m σ)

/-- Defining formula for `channelNoiseMeasure`. -/
theorem channelNoiseMeasure_def (m n : ℕ) (σ : ℝ) :
    channelNoiseMeasure m n σ =
      (gaussianChannelMeasure m n).prod (gaussianNoiseMeasure m σ) := by rfl

instance isProbabilityMeasure_channelNoiseMeasure (m n : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (channelNoiseMeasure m n σ) := by
  rw [channelNoiseMeasure_def]; infer_instance

/-- The product uniform probability measure on the unit hypercube $[-1, +1]^n$. -/
def uniformCubeMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure (-1) 1

/-- Defining formula for `uniformCubeMeasure`. -/
theorem uniformCubeMeasure_def (n : ℕ) :
    uniformCubeMeasure n =
      Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure (-1) 1 := by rfl

instance isProbabilityMeasure_uniformCubeMeasure (n : ℕ) :
    IsProbabilityMeasure (uniformCubeMeasure n) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  rw [uniformCubeMeasure_def]; infer_instance

/-- The joint product probability measure of the channel matrix $\mathbf{H}$, additive noise
$\boldsymbol{\nu}$, and uniform randomization vector $\mathbf{x}_r \in [-1, +1]^n$. -/
def risqJointMeasure (m n : ℕ) (σ : ℝ) :
    Measure (Matrix (Fin m) (Fin n) ℝ × ((Fin m → ℝ) × (Fin n → ℝ))) :=
  (gaussianChannelMeasure m n).prod ((gaussianNoiseMeasure m σ).prod (uniformCubeMeasure n))

/-- Defining formula for `risqJointMeasure`. -/
theorem risqJointMeasure_def (m n : ℕ) (σ : ℝ) :
    risqJointMeasure m n σ =
      (gaussianChannelMeasure m n).prod
        ((gaussianNoiseMeasure m σ).prod (uniformCubeMeasure n)) := by rfl

instance isProbabilityMeasure_risqJointMeasure (m n : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (risqJointMeasure m n σ) := by
  rw [risqJointMeasure_def]; infer_instance

/-! ### Finite BPSK Constellation and Hamming Sphere Cardinality -/

/-- The finite set of all $n$-user BPSK codewords $\{-1, +1\}^n$. -/
def bpskFinset (n : ℕ) : Finset (Fin n → ℝ) := (bpskSet_finite n).toFinset

/-- Defining formula for `bpskFinset`. -/
theorem bpskFinset_def (n : ℕ) : bpskFinset n = (bpskSet_finite n).toFinset := by rfl

/-- Membership in `bpskFinset n` is equivalent to membership in `bpskSet n`. -/
@[simp, grind =] theorem mem_bpskFinset_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ bpskFinset n ↔ x ∈ bpskSet n := by simp [bpskFinset]

/-- Flipping the signs of a BPSK codeword on a subset `s` of coordinates. -/
private def flipCodeword {n : ℕ} (x0 : Fin n → ℝ) (s : Finset (Fin n)) : Fin n → ℝ :=
  fun j ↦ if j ∈ s then -x0 j else x0 j

private lemma flipCodeword_mem_bpskSet {n : ℕ} {x0 : Fin n → ℝ} (hx0 : x0 ∈ bpskSet n)
    (s : Finset (Fin n)) : flipCodeword x0 s ∈ bpskSet n := by
  rw [mem_bpskSet_iff]
  intro j
  simp only [flipCodeword]
  split_ifs
  · rcases mem_bpskSet_iff.mp hx0 j with h | h <;> simp [h]
  · exact mem_bpskSet_iff.mp hx0 j

private lemma errorSupport_flipCodeword {n : ℕ} {x0 : Fin n → ℝ} (hx0 : x0 ∈ bpskSet n)
    (s : Finset (Fin n)) : errorSupport (flipCodeword x0 s) x0 = s := by
  ext j
  simp only [mem_errorSupport_iff, flipCodeword]
  split_ifs with hj
  · refine ⟨fun _ ↦ hj, fun _ ↦ ?_⟩
    rcases mem_bpskSet_iff.mp hx0 j with h | h <;> norm_num [h]
  · simp [hj]

private lemma flipCodeword_errorSupport {n : ℕ} {x x0 : Fin n → ℝ} (hx : x ∈ bpskSet n)
    (hx0 : x0 ∈ bpskSet n) : flipCodeword x0 (errorSupport x x0) = x := by
  ext j
  simp only [flipCodeword, mem_errorSupport_iff]
  split_ifs with hne
  · rcases mem_bpskSet_iff.mp hx j with h1 | h1 <;> rcases mem_bpskSet_iff.mp hx0 j with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · linarith
    · linarith
    · exact absurd (h1.trans h2.symm) hne
  · push Not at hne
    exact hne.symm

/-- For any reference BPSK codeword $x_0 \in \{-1, +1\}^n$ and $i \in \mathbb{N}$, there are
exactly $\binom{n}{i}$ BPSK codewords at Hamming distance $i$ from $x_0$. -/
theorem card_bpskFinset_filter_numSymbolErrors {n i : ℕ} {x0 : Fin n → ℝ}
    (hx0 : x0 ∈ bpskSet n) :
    ((bpskFinset n).filter (fun x ↦ numSymbolErrors x x0 = i)).card = n.choose i := by
  have hbij :
      ((Finset.univ : Finset (Fin n)).powersetCard i).card =
        ((bpskFinset n).filter (fun x ↦ numSymbolErrors x x0 = i)).card := by
    refine Finset.card_bij (fun s _ ↦ flipCodeword x0 s) (fun s hs ↦ ?_)
      (fun s₁ _ s₂ _ h ↦ ?_) (fun x hx ↦ ?_)
    · rw [Finset.mem_powersetCard] at hs
      rw [Finset.mem_filter, mem_bpskFinset_iff, numSymbolErrors_def,
        errorSupport_flipCodeword hx0 s]
      exact ⟨flipCodeword_mem_bpskSet hx0 s, hs.2⟩
    · have hsupp := congrArg (fun x ↦ errorSupport x x0) h
      rwa [errorSupport_flipCodeword hx0 s₁, errorSupport_flipCodeword hx0 s₂] at hsupp
    · rw [Finset.mem_filter, mem_bpskFinset_iff] at hx
      refine ⟨errorSupport x x0, ?_, flipCodeword_errorSupport hx.1 hx0⟩
      rw [Finset.mem_powersetCard, ← numSymbolErrors_def]
      exact ⟨Finset.subset_univ _, hx.2⟩
  rw [← hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ### Genuine ML Decoding Error Event and Probability -/

/-- The ML block decoding error event for transmitted codeword $\mathbf{x}_0$: there exists an ML
minimizer $\hat{\mathbf{x}} \in \mathrm{mlSolutionSet}(\mathbf{H}, \mathbf{H}\mathbf{x}_0 +
\boldsymbol{\nu})$ distinct from $\mathbf{x}_0$. -/
def mlErrorEvent {m n : ℕ} (x0 : Fin n → ℝ) :
    Set (Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ)) :=
  {p | ∃ xHat ∈ mlSolutionSet p.1 (receivedSignal p.1 x0 p.2), xHat ≠ x0}

/-- Defining formula for `mlErrorEvent`. -/
theorem mlErrorEvent_def {m n : ℕ} (x0 : Fin n → ℝ) :
    mlErrorEvent (m := m) x0 =
      {p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) |
        ∃ xHat ∈ mlSolutionSet p.1 (receivedSignal p.1 x0 p.2), xHat ≠ x0} := by rfl

/-- Characterization of membership in `mlErrorEvent x0`. -/
@[simp, grind =] theorem mem_mlErrorEvent_iff {m n : ℕ} {x0 : Fin n → ℝ}
    {p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ)} :
    p ∈ mlErrorEvent x0 ↔
      ∃ xHat ∈ mlSolutionSet p.1 (receivedSignal p.1 x0 p.2), xHat ≠ x0 := by rfl

private lemma continuous_mulVec_const {m n : ℕ} (c : Fin n → ℝ) :
    Continuous (fun H : Matrix (Fin m) (Fin n) ℝ ↦ H.mulVec c) := by
  refine continuous_pi fun i ↦ ?_
  change Continuous fun H : Matrix (Fin m) (Fin n) ℝ ↦ ∑ j : Fin n, H i j * c j
  fun_prop

private lemma continuous_leastSquaresObj_received {m n : ℕ} (x0 x : Fin n → ℝ) :
    Continuous (fun p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) ↦
      leastSquaresObj p.1 (receivedSignal p.1 x0 p.2) x) := by
  have hrew : (fun p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) ↦
      leastSquaresObj p.1 (receivedSignal p.1 x0 p.2) x) =
      fun p ↦ sqNorm (p.1.mulVec x0 + p.2 - p.1.mulVec x) := by
    ext p; simp [leastSquaresObj_def, receivedSignal_def]
  rw [hrew]
  exact (continuous_sqNorm m).comp
    (((continuous_mulVec_const x0).comp continuous_fst).add continuous_snd |>.sub
      ((continuous_mulVec_const x).comp continuous_fst))

/-- The ML decoding error event is measurable. -/
theorem measurableSet_mlErrorEvent {m n : ℕ} (x0 : Fin n → ℝ) :
    MeasurableSet (mlErrorEvent (m := m) x0) := by
  have heq : mlErrorEvent (m := m) x0 =
      ⋃ xHat ∈ (bpskFinset n).filter (· ≠ x0),
        ⋂ z ∈ bpskFinset n,
          {p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) |
            leastSquaresObj p.1 (receivedSignal p.1 x0 p.2) xHat ≤
              leastSquaresObj p.1 (receivedSignal p.1 x0 p.2) z} := by
    ext p
    simp only [mem_mlErrorEvent_iff, mem_mlSolutionSet_iff, Set.mem_iUnion, Set.mem_iInter,
      Set.mem_ofPred_eq, Finset.mem_filter, mem_bpskFinset_iff]
    constructor
    · rintro ⟨xHat, ⟨hxHat, hmin⟩, hne⟩
      exact ⟨xHat, ⟨hxHat, hne⟩, fun z hz ↦ hmin z hz⟩
    · rintro ⟨xHat, ⟨hxHat, hne⟩, hmin⟩
      exact ⟨xHat, ⟨hxHat, fun z hz ↦ hmin z hz⟩, hne⟩
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun xHat _ ↦ Finset.measurableSet_biInter _ fun z _ ↦ ?_
  exact measurableSet_le (continuous_leastSquaresObj_received x0 xHat).measurable
    (continuous_leastSquaresObj_received x0 z).measurable

/-- The exact ML block error probability under `channelNoiseMeasure m n σ`. -/
def mlErrorProb (m n : ℕ) (σ : ℝ) (x0 : Fin n → ℝ) : ℝ :=
  (channelNoiseMeasure m n σ).real (mlErrorEvent x0)

/-- Defining formula for `mlErrorProb`. -/
theorem mlErrorProb_def (m n : ℕ) (σ : ℝ) (x0 : Fin n → ℝ) :
    mlErrorProb m n σ x0 = (channelNoiseMeasure m n σ).real (mlErrorEvent x0) := by rfl

/-- The ML block error probability is nonnegative. -/
theorem mlErrorProb_nonneg (m n : ℕ) (σ : ℝ) (x0 : Fin n → ℝ) : 0 ≤ mlErrorProb m n σ x0 :=
  measureReal_nonneg

/-! ### Pairwise Gaussian Noise Tail Bound and Theorem 1 -/

private lemma measureReal_map_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → β} (hf : Measurable f) {s : Set β} (hs : MeasurableSet s) :
    (μ.map f).real s = μ.real (f ⁻¹' s) := by
  simp only [Measure.real, Measure.map_apply hf hs]

/-- Under `gaussianNoiseMeasure m σ`, the linear functional $\boldsymbol{\nu} \cdot \mathbf{v}$
has law $\mathcal{N}(0, \sigma^2 \|\mathbf{v}\|_2^2)$. -/
theorem map_dotProduct_gaussianNoiseMeasure {m : ℕ} (σ : ℝ) (v : Fin m → ℝ) :
    (gaussianNoiseMeasure m σ).map (fun ν : Fin m → ℝ ↦ dotProduct ν v) =
      ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2 * sqNorm v, mul_nonneg (sq_nonneg σ)
        (sqNorm_nonneg v)⟩ := by
  have h1d : (ProbabilityTheory.gaussianReal (0 : ℝ) 1).map (fun z : ℝ ↦ σ * z) =
      ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := by
    rw [ProbabilityTheory.gaussianReal_map_const_mul, mul_zero, mul_one]; rfl
  have hnoise : gaussianNoiseMeasure m σ =
      (gaussianRowMeasure m).map (fun z : Fin m → ℝ ↦ fun i : Fin m ↦ σ * z i) := by
    rw [gaussianNoiseMeasure_def, gaussianRowMeasure_def]
    have hpi := Measure.pi_map_pi
      (μ := fun _ : Fin m ↦ ProbabilityTheory.gaussianReal (0 : ℝ) 1)
      (f := fun (_ : Fin m) (z : ℝ) ↦ σ * z) (fun _ ↦ by fun_prop)
    simpa [h1d] using hpi.symm
  have hdot_meas : Measurable (fun ν : Fin m → ℝ ↦ dotProduct ν v) := by
    change Measurable fun ν : Fin m → ℝ ↦ ∑ i : Fin m, ν i * v i
    fun_prop
  have hscale_meas : Measurable (fun z : Fin m → ℝ ↦ fun i : Fin m ↦ σ * z i) := by fun_prop
  rw [hnoise, Measure.map_map hdot_meas hscale_meas]
  have hcomp : (fun ν : Fin m → ℝ ↦ dotProduct ν v) ∘ (fun z i ↦ σ * z i) =
      fun z : Fin m → ℝ ↦ ∑ i : Fin m, z i * (σ * v i) := by
    ext z
    simp only [Function.comp_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hcomp, map_dotProduct_gaussianRowMeasure (fun i ↦ σ * v i)]
  congr 1
  apply NNReal.coe_injective
  simp only [sqNorm_def, mul_pow, ← Finset.mul_sum]

/-- Exact Gaussian $Q$-function expression for the pairwise noise tail event
$\{\|\mathbf{v}\|_2^2 \le 2 \langle \boldsymbol{\nu}, \mathbf{v} \rangle\}$ when $\sigma > 0$
and $\mathbf{v} \ne 0$. -/
theorem measureReal_sqNorm_le_two_mul_dotProduct_eq_gaussianQ {m : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {v : Fin m → ℝ} (hv : v ≠ 0) :
    (gaussianNoiseMeasure m σ).real {ν : Fin m → ℝ | sqNorm v ≤ 2 * dotProduct ν v} =
      ProbabilityTheory.gaussianQ (Real.sqrt (sqNorm v) / (2 * σ)) := by
  have hvpos : 0 < sqNorm v := sqNorm_pos_iff.mpr hv
  let s : ℝ := σ * Real.sqrt (sqNorm v)
  have hs : 0 < s := mul_pos hσ (Real.sqrt_pos.mpr hvpos)
  have hset : {ν : Fin m → ℝ | sqNorm v ≤ 2 * dotProduct ν v} =
      (fun ν : Fin m → ℝ ↦ dotProduct ν v) ⁻¹' Set.Ici (sqNorm v / 2) := by
    ext ν; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici]; constructor <;> intro h <;>
      linarith
  have hdot_meas : Measurable (fun ν : Fin m → ℝ ↦ dotProduct ν v) := by
    change Measurable fun ν : Fin m → ℝ ↦ ∑ i : Fin m, ν i * v i
    fun_prop
  have hvar : (⟨σ ^ 2 * sqNorm v, mul_nonneg (sq_nonneg σ) (sqNorm_nonneg v)⟩ : ℝ≥0) =
      ⟨s ^ 2, sq_nonneg s⟩ := by
    apply NNReal.coe_injective
    change σ ^ 2 * sqNorm v = (σ * Real.sqrt (sqNorm v)) ^ 2
    rw [mul_pow, Real.sq_sqrt hvpos.le]
  have hscale : ProbabilityTheory.gaussianReal 0 ⟨s ^ 2, sq_nonneg s⟩ =
      (ProbabilityTheory.gaussianReal (0 : ℝ) 1).map (fun z : ℝ ↦ s * z) := by
    rw [ProbabilityTheory.gaussianReal_map_const_mul, mul_zero, mul_one]; rfl
  have hpre : (fun z : ℝ ↦ s * z) ⁻¹' Set.Ici (sqNorm v / 2) =
      Set.Ici (Real.sqrt (sqNorm v) / (2 * σ)) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Ici]
    have hdiv : sqNorm v / 2 / s = Real.sqrt (sqNorm v) / (2 * σ) := by
      dsimp [s]
      have hsq : Real.sqrt (sqNorm v) ≠ 0 := (Real.sqrt_pos.mpr hvpos).ne'
      field_simp [hσ.ne', hsq]
      exact (Real.sq_sqrt hvpos.le).symm
    rw [← hdiv, div_le_iff₀' hs]
  have hneg : (ProbabilityTheory.gaussianReal (0 : ℝ) 1).real
      (Set.Ici (Real.sqrt (sqNorm v) / (2 * σ))) =
      ProbabilityTheory.gaussianQ (Real.sqrt (sqNorm v) / (2 * σ)) := by
    have hsymm : (ProbabilityTheory.gaussianReal (0 : ℝ) 1).map Neg.neg =
        ProbabilityTheory.gaussianReal 0 1 := by
      simpa using ProbabilityTheory.gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
    rw [← hsymm, measureReal_map_apply measurable_neg measurableSet_Ici]
    have hpre_neg : Neg.neg ⁻¹' Set.Ici (Real.sqrt (sqNorm v) / (2 * σ)) =
        Set.Iic (-(Real.sqrt (sqNorm v) / (2 * σ))) := by
      ext z; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]; constructor <;> intro h <;>
        linarith
    rw [hpre_neg, ProbabilityTheory.gaussianQ_eq_cdf_neg, ProbabilityTheory.cdf_eq_real]
  rw [hset, ← measureReal_map_apply hdot_meas measurableSet_Ici,
    map_dotProduct_gaussianNoiseMeasure σ v, hvar, hscale,
    measureReal_map_apply (by fun_prop) measurableSet_Ici, hpre, hneg]

/-- Pairwise Gaussian noise Chernoff bound: for $\sigma > 0$ and $\mathbf{v} \ne 0$,
$\mathbb{P}(\|\mathbf{v}\|_2^2 \le 2 \langle \boldsymbol{\nu}, \mathbf{v} \rangle) \le
\frac{1}{2} \exp(-\|\mathbf{v}\|_2^2 / (8 \sigma^2))$. -/
theorem measureReal_sqNorm_le_two_mul_dotProduct_gaussianNoiseMeasure {m : ℕ} {σ : ℝ}
    (hσ : 0 < σ) {v : Fin m → ℝ} (hv : v ≠ 0) :
    (gaussianNoiseMeasure m σ).real {ν : Fin m → ℝ | sqNorm v ≤ 2 * dotProduct ν v} ≤
      (1 / 2 : ℝ) * Real.exp (-sqNorm v / (8 * σ ^ 2)) := by
  rw [measureReal_sqNorm_le_two_mul_dotProduct_eq_gaussianQ hσ hv]
  have h := ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two
    (x := Real.sqrt (sqNorm v) / (2 * σ)) (by positivity)
  have hsq : -(Real.sqrt (sqNorm v) / (2 * σ)) ^ 2 / 2 = -sqNorm v / (8 * σ ^ 2) := by
    rw [div_pow, Real.sq_sqrt (sqNorm_nonneg v)]; ring
  rwa [hsq] at h

/-- For $m \ge 1$ and any nonzero vector $\mathbf{c} \in \mathbb{R}^n$, the event
$\{\mathbf{H}\mathbf{c} = \mathbf{0}\}$ has measure zero under `gaussianChannelMeasure m n`. -/
theorem measure_mulVec_eq_zero_gaussianChannelMeasure {m n : ℕ} (hm : 1 ≤ m) {c : Fin n → ℝ}
    (hc : c ≠ 0) :
    gaussianChannelMeasure m n {H : Matrix (Fin m) (Fin n) ℝ | H.mulVec c = 0} = 0 := by
  let i0 : Fin m := ⟨0, hm⟩
  have hsub : {H : Matrix (Fin m) (Fin n) ℝ | H.mulVec c = 0} ⊆
      (fun H : Matrix (Fin m) (Fin n) ℝ ↦ ∑ j : Fin n, H i0 j * c j) ⁻¹' {0} := by
    intro H hH
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    have h0 : H.mulVec c i0 = 0 := by rw [hH]; rfl
    simpa [Matrix.mulVec, dotProduct] using h0
  let row0 : Matrix (Fin m) (Fin n) ℝ → (Fin n → ℝ) := fun H ↦ H i0
  have hrow0_meas : Measurable row0 := by
    change Measurable (fun H : Fin m → Fin n → ℝ ↦ H i0)
    exact measurable_pi_apply i0
  have hdot_meas : Measurable (fun h : Fin n → ℝ ↦ ∑ j : Fin n, h j * c j) := by fun_prop
  have heval : (gaussianChannelMeasure m n).map row0 = gaussianRowMeasure n := by
    rw [gaussianChannelMeasure_def]
    exact (MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ gaussianRowMeasure n) i0).map_eq
  have hmap : (gaussianChannelMeasure m n).map
      (fun H : Matrix (Fin m) (Fin n) ℝ ↦ ∑ j : Fin n, H i0 j * c j) =
      ProbabilityTheory.gaussianReal 0 ⟨sqNorm c, sqNorm_nonneg c⟩ := by
    change (gaussianChannelMeasure m n).map ((fun h : Fin n → ℝ ↦ ∑ j : Fin n, h j * c j) ∘ row0) =
      _
    rw [← Measure.map_map hdot_meas hrow0_meas, heval, map_dotProduct_gaussianRowMeasure c]
  have hvar_ne : (⟨sqNorm c, sqNorm_nonneg c⟩ : ℝ≥0) ≠ 0 := by
    intro h
    have h0 : sqNorm c = 0 := congrArg NNReal.toReal h
    exact hc (sqNorm_eq_zero_iff.mp h0)
  have hzero : ProbabilityTheory.gaussianReal (0 : ℝ) ⟨sqNorm c, sqNorm_nonneg c⟩ ({0} : Set ℝ) =
      0 := by
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 hvar_ne,
      MeasureTheory.withDensity_apply _ (measurableSet_singleton 0)]
    simp
  have hpre_zero : gaussianChannelMeasure m n
      ((fun H : Matrix (Fin m) (Fin n) ℝ ↦ ∑ j : Fin n, H i0 j * c j) ⁻¹' {0}) = 0 := by
    change gaussianChannelMeasure m n
      (((fun h : Fin n → ℝ ↦ ∑ j : Fin n, h j * c j) ∘ row0) ⁻¹' {0}) = 0
    rw [← Measure.map_apply (hdot_meas.comp hrow0_meas) (measurableSet_singleton 0)]
    exact (congrArg (fun μ ↦ μ {0}) hmap).trans hzero
  exact measure_mono_null hsub hpre_zero

/-- Real-valued version of `measure_mulVec_eq_zero_gaussianChannelMeasure`. -/
theorem measureReal_mulVec_eq_zero_gaussianChannelMeasure {m n : ℕ} (hm : 1 ≤ m) {c : Fin n → ℝ}
    (hc : c ≠ 0) :
    (gaussianChannelMeasure m n).real {H : Matrix (Fin m) (Fin n) ℝ | H.mulVec c = 0} = 0 := by
  simp [Measure.real, measure_mulVec_eq_zero_gaussianChannelMeasure hm hc]

/-- Pairwise ML comparison event: $\|\mathbf{H}(\hat{\mathbf{x}} - \mathbf{x}_0)\|_2^2 \le
2 \langle \boldsymbol{\nu}, \mathbf{H}(\hat{\mathbf{x}} - \mathbf{x}_0) \rangle$. -/
private def pairwiseMLEvent {m n : ℕ} (x0 xHat : Fin n → ℝ) :
    Set (Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ)) :=
  {p | sqNorm (p.1.mulVec (xHat - x0)) ≤ 2 * dotProduct p.2 (p.1.mulVec (xHat - x0))}

private lemma measurableSet_pairwiseMLEvent {m n : ℕ} (x0 xHat : Fin n → ℝ) :
    MeasurableSet (pairwiseMLEvent (m := m) x0 xHat) := by
  have h1 : Measurable (fun p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) ↦
      sqNorm (p.1.mulVec (xHat - x0))) :=
    ((continuous_sqNorm m).comp ((continuous_mulVec_const (xHat - x0)).comp
      continuous_fst)).measurable
  have h2 : Measurable (fun p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) ↦
      2 * dotProduct p.2 (p.1.mulVec (xHat - x0))) := by
    have hdot : Measurable (fun p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) ↦
        ∑ i : Fin m, p.2 i * (p.1.mulVec (xHat - x0)) i) := by
      refine Finset.measurable_sum _ fun i _ ↦ ?_
      exact (((continuous_apply i).comp continuous_snd).mul
        (((continuous_apply i).comp (continuous_mulVec_const (xHat - x0))).comp
          continuous_fst)).measurable
    exact measurable_const.mul hdot
  exact measurableSet_le h1 h2

private lemma leastSquaresObj_le_iff_sqNorm_le_two_mul_dotProduct {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) ℝ) (x0 xHat : Fin n → ℝ) (ν : Fin m → ℝ) :
    leastSquaresObj H (receivedSignal H x0 ν) xHat ≤
      leastSquaresObj H (receivedSignal H x0 ν) x0 ↔
      sqNorm (H.mulVec (xHat - x0)) ≤ 2 * dotProduct ν (H.mulVec (xHat - x0)) := by
  have hdiff : receivedSignal H x0 ν - H.mulVec xHat = ν - H.mulVec (xHat - x0) := by
    ext i
    simp only [receivedSignal_apply, Pi.sub_apply, Matrix.mulVec_sub]
    ring
  have hexp : sqNorm (ν - H.mulVec (xHat - x0)) =
      sqNorm ν - 2 * dotProduct ν (H.mulVec (xHat - x0)) + sqNorm (H.mulVec (xHat - x0)) := by
    simp only [sqNorm_def, dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [leastSquaresObj_def, leastSquaresObj_def, receivedSignal_sub_mulVec, hdiff, hexp]
  constructor <;> intro h <;> linarith

private lemma measureReal_prod_eq_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set (α × β)} (hs : MeasurableSet s) :
    (μ.prod ν).real s = ∫ a, ν.real (Prod.mk a ⁻¹' s) ∂μ := by
  have hind_int : Integrable (s.indicator (fun _ : α × β ↦ (1 : ℝ))) (μ.prod ν) :=
    (integrable_const (1 : ℝ)).indicator hs
  have h1 : (μ.prod ν).real s = ∫ p, s.indicator (fun _ ↦ (1 : ℝ)) p ∂(μ.prod ν) := by
    rw [integral_indicator_const (1 : ℝ) hs, smul_eq_mul, mul_one]
  rw [h1, integral_prod _ hind_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
  dsimp only
  have hsec : MeasurableSet (Prod.mk a ⁻¹' s) := hs.preimage (measurable_const.prodMk measurable_id)
  have hfn : (fun b ↦ s.indicator (fun _ ↦ (1 : ℝ)) (a, b)) =
      (Prod.mk a ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) := by
    ext b; rfl
  rw [hfn, integral_indicator_const (1 : ℝ) hsec, smul_eq_mul, mul_one]

private lemma measureReal_pairwiseMLEvent_le {m n : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ)
    {x0 xHat : Fin n → ℝ} (hx0 : x0 ∈ bpskSet n) (hxHat : xHat ∈ bpskSet n) (hne : xHat ≠ x0) :
    (channelNoiseMeasure m n σ).real (pairwiseMLEvent x0 xHat) ≤
      (1 / 2 : ℝ) * (1 + (numSymbolErrors xHat x0 : ℝ) / σ ^ 2) ^ (-(m : ℝ) / 2) := by
  rw [channelNoiseMeasure_def,
    measureReal_prod_eq_integral _ _ (measurableSet_pairwiseMLEvent x0 xHat)]
  have hc : xHat - x0 ≠ 0 := sub_ne_zero.mpr hne
  have hae_nz : ∀ᵐ H ∂(gaussianChannelMeasure m n), H.mulVec (xHat - x0) ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using measure_mulVec_eq_zero_gaussianChannelMeasure hm hc
  have hmono : ∀ᵐ H ∂(gaussianChannelMeasure m n),
      (gaussianNoiseMeasure m σ).real (Prod.mk H ⁻¹' pairwiseMLEvent x0 xHat) ≤
        (1 / 2 : ℝ) * Real.exp (-sqNorm (H.mulVec (xHat - x0)) / (8 * σ ^ 2)) := by
    filter_upwards [hae_nz] with H hH
    exact measureReal_sqNorm_le_two_mul_dotProduct_gaussianNoiseMeasure hσ hH
  have hint_lhs : Integrable (fun H : Matrix (Fin m) (Fin n) ℝ ↦
      (gaussianNoiseMeasure m σ).real (Prod.mk H ⁻¹' pairwiseMLEvent x0 xHat))
      (gaussianChannelMeasure m n) := by
    have hprod_int : Integrable ((pairwiseMLEvent (m := m) x0 xHat).indicator (fun _ ↦ (1 : ℝ)))
        ((gaussianChannelMeasure m n).prod (gaussianNoiseMeasure m σ)) :=
      (integrable_const (1 : ℝ)).indicator (measurableSet_pairwiseMLEvent x0 xHat)
    have hleft := hprod_int.integral_prod_left
    refine hleft.congr (Filter.Eventually.of_forall fun H ↦ ?_)
    dsimp only
    have hsec : MeasurableSet (Prod.mk H ⁻¹' pairwiseMLEvent (m := m) x0 xHat) :=
      (measurableSet_pairwiseMLEvent x0 xHat).preimage (measurable_const.prodMk measurable_id)
    have hfn : (fun ν ↦ (pairwiseMLEvent (m := m) x0 xHat).indicator (fun _ ↦ (1 : ℝ)) (H, ν)) =
        (Prod.mk H ⁻¹' pairwiseMLEvent (m := m) x0 xHat).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ν; rfl
    rw [hfn, integral_indicator_const (1 : ℝ) hsec, smul_eq_mul, mul_one]
  have hcont_rhs : Continuous (fun H : Matrix (Fin m) (Fin n) ℝ ↦
      (1 / 2 : ℝ) * Real.exp (-sqNorm (H.mulVec (xHat - x0)) / (8 * σ ^ 2))) :=
    continuous_const.mul (Real.continuous_exp.comp
      ((((continuous_sqNorm m).comp (continuous_mulVec_const (xHat - x0))).neg).div_const _))
  have hint_rhs : Integrable (fun H : Matrix (Fin m) (Fin n) ℝ ↦
      (1 / 2 : ℝ) * Real.exp (-sqNorm (H.mulVec (xHat - x0)) / (8 * σ ^ 2)))
      (gaussianChannelMeasure m n) := by
    refine Integrable.mono' (integrable_const (1 / 2 : ℝ)) hcont_rhs.aestronglyMeasurable
      (Filter.Eventually.of_forall fun H ↦ ?_)
    have hexp_le : Real.exp (-sqNorm (H.mulVec (xHat - x0)) / (8 * σ ^ 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sqNorm_nonneg _)) (by positivity)
    rw [Real.norm_of_nonneg (by positivity)]
    linarith
  calc
    ∫ H, (gaussianNoiseMeasure m σ).real (Prod.mk H ⁻¹' pairwiseMLEvent x0 xHat)
        ∂(gaussianChannelMeasure m n)
      ≤ ∫ H, (1 / 2 : ℝ) * Real.exp (-sqNorm (H.mulVec (xHat - x0)) / (8 * σ ^ 2))
          ∂(gaussianChannelMeasure m n) := integral_mono_ae hint_lhs hint_rhs hmono
    _ = (1 / 2 : ℝ) * ∫ H, Real.exp (-sqNorm (H.mulVec (xHat - x0)) / (8 * σ ^ 2))
          ∂(gaussianChannelMeasure m n) := integral_const_mul _ _
    _ = (1 / 2 : ℝ) * (1 + (numSymbolErrors xHat x0 : ℝ) / σ ^ 2) ^ (-(m : ℝ) / 2) :=
      integral_exp_neg_sqNorm_mulVec_sub_bpsk hxHat hx0 hσ

/-- Channel-and-noise averaged ML block error probability is bounded above by `mlUnionBound`. -/
theorem mlErrorProb_le_mlUnionBound {m n : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ)
    {x0 : Fin n → ℝ} (hx0 : x0 ∈ bpskSet n) :
    mlErrorProb m n σ x0 ≤ mlUnionBound m n σ := by
  have hsub : mlErrorEvent (m := m) x0 ⊆
      ⋃ xHat ∈ (bpskFinset n).filter (· ≠ x0), pairwiseMLEvent x0 xHat := by
    intro p hp
    rcases hp with ⟨xHat, hmem, hne⟩
    rw [mem_mlSolutionSet_iff] at hmem
    refine Set.mem_iUnion₂.mpr ⟨xHat, Finset.mem_filter.mpr ⟨mem_bpskFinset_iff.mpr hmem.1, hne⟩,
      ?_⟩
    exact (leastSquaresObj_le_iff_sqNorm_le_two_mul_dotProduct p.1 x0 xHat p.2).mp (hmem.2 x0 hx0)
  have hunion : mlErrorProb m n σ x0 ≤
      ∑ xHat ∈ (bpskFinset n).filter (· ≠ x0),
        (channelNoiseMeasure m n σ).real (pairwiseMLEvent x0 xHat) :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
  have hpair : ∑ xHat ∈ (bpskFinset n).filter (· ≠ x0),
        (channelNoiseMeasure m n σ).real (pairwiseMLEvent x0 xHat) ≤
      ∑ xHat ∈ (bpskFinset n).filter (· ≠ x0),
        (1 / 2 : ℝ) * (1 + (numSymbolErrors xHat x0 : ℝ) / σ ^ 2) ^ (-(m : ℝ) / 2) := by
    refine Finset.sum_le_sum fun xHat hxHat ↦ ?_
    rw [Finset.mem_filter, mem_bpskFinset_iff] at hxHat
    exact measureReal_pairwiseMLEvent_le hm hσ hx0 hxHat.1 hxHat.2
  have hmaps : ∀ xHat ∈ (bpskFinset n).filter (· ≠ x0),
      numSymbolErrors xHat x0 ∈ Finset.Icc 1 n := fun xHat hxHat ↦ by
    rw [Finset.mem_filter] at hxHat
    rw [Finset.mem_Icc]
    refine ⟨?_, numSymbolErrors_le xHat x0⟩
    by_contra hlt
    have h0 : numSymbolErrors xHat x0 = 0 := by omega
    rw [numSymbolErrors_def, Finset.card_eq_zero] at h0
    apply hxHat.2
    ext j
    have hj : j ∉ errorSupport xHat x0 := by simp [h0]
    simpa [mem_errorSupport_iff] using hj
  have hgroup :
      ∑ xHat ∈ (bpskFinset n).filter (· ≠ x0),
        (1 / 2 : ℝ) * (1 + (numSymbolErrors xHat x0 : ℝ) / σ ^ 2) ^ (-(m : ℝ) / 2) =
      mlUnionBound m n σ := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, mlUnionBound_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hfilt : ((bpskFinset n).filter (· ≠ x0)).filter (fun x ↦ numSymbolErrors x x0 = i) =
        (bpskFinset n).filter (fun x ↦ numSymbolErrors x x0 = i) := by
      ext x
      simp only [Finset.mem_filter]
      refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, ?_⟩, h.2⟩⟩
      intro heq
      rw [heq, numSymbolErrors_self] at h
      omega
    rw [hfilt]
    have hconst : ∑ x ∈ (bpskFinset n).filter (fun x ↦ numSymbolErrors x x0 = i),
          (1 / 2 : ℝ) * (1 + (numSymbolErrors x x0 : ℝ) / σ ^ 2) ^ (-(m : ℝ) / 2) =
        ∑ _x ∈ (bpskFinset n).filter (fun x ↦ numSymbolErrors x x0 = i),
          (1 / 2 : ℝ) * (1 + (i : ℝ) / σ ^ 2) ^ (-(m : ℝ) / 2) :=
      Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul,
      card_bpskFinset_filter_numSymbolErrors hx0, mul_assoc]
  exact hunion.trans (hpair.trans_eq hgroup)

/-- Exponential block error decay under maximum-likelihood (ML) decoding in the SIMO MAC
(Section III, Theorem 1): when $m \ge \alpha n$ with $\alpha > 0$ and $\sigma > 0$, there exist
$d > 0$ and $n_0 \in \mathbb{N}$ such that for all $n \ge n_0$ and every transmitted BPSK
codeword $\mathbf{x}_0 \in \{-1, +1\}^n$, `mlErrorProb m n σ x0 ≤ 2 ^ (-d * n)`. -/
theorem thm_log2_ml_error_bound {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    ∃ d > 0, ∃ n0 : ℕ, ∀ n ≥ n0, ∀ m : ℕ, α * (n : ℝ) ≤ (m : ℝ) →
      ∀ x0 ∈ bpskSet n, mlErrorProb m n σ x0 ≤ (2 : ℝ) ^ (-d * (n : ℝ)) := by
  obtain ⟨d, hd, n0, hbound⟩ := exists_mlUnionBound_le_two_rpow_neg hα hσ
  obtain ⟨N1, hN1⟩ := exists_nat_gt (1 / α)
  refine ⟨d, hd, max n0 N1, fun n hn m hm x0 hx0 ↦ ?_⟩
  have hn0 : n0 ≤ n := (le_max_left n0 N1).trans hn
  have hnN1 : N1 ≤ n := (le_max_right n0 N1).trans hn
  have h1m : 1 ≤ m := by
    have hgt : 1 / α < (n : ℝ) := hN1.trans_le (by exact_mod_cast hnN1)
    have h1lt : (1 : ℝ) < (m : ℝ) := by
      have hαn : 1 < α * (n : ℝ) := by
        have := (div_lt_iff₀ hα).mp hgt
        linarith
      linarith
    exact_mod_cast h1lt.le
  exact (mlErrorProb_le_mlUnionBound h1m hσ hx0).trans (hbound n hn0 m hm)

/-- Selector form of Theorem 1: for any decoder `dec` (in particular any measurable selector)
returning an ML minimizer `dec H y ∈ mlSolutionSet H y`, its block error probability decays
exponentially as `2 ^ (-d * n)` for $m \ge \alpha n$. -/
theorem thm_log2_ml_selector_error_bound {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    ∃ d > 0, ∃ n0 : ℕ, ∀ n ≥ n0, ∀ m : ℕ, α * (n : ℝ) ≤ (m : ℝ) →
      ∀ dec : Matrix (Fin m) (Fin n) ℝ → (Fin m → ℝ) → (Fin n → ℝ),
        (∀ H y, dec H y ∈ mlSolutionSet H y) →
        ∀ x0 ∈ bpskSet n,
          (channelNoiseMeasure m n σ).real
            {p | dec p.1 (receivedSignal p.1 x0 p.2) ≠ x0} ≤ (2 : ℝ) ^ (-d * (n : ℝ)) := by
  obtain ⟨d, hd, n0, hml⟩ := thm_log2_ml_error_bound hα hσ
  refine ⟨d, hd, n0, fun n hn m hm dec hdec x0 hx0 ↦ ?_⟩
  have hsub : {p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) |
      dec p.1 (receivedSignal p.1 x0 p.2) ≠ x0} ⊆ mlErrorEvent x0 := fun p hp ↦
    ⟨dec p.1 (receivedSignal p.1 x0 p.2), hdec p.1 (receivedSignal p.1 x0 p.2), hp⟩
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (hml n hn m hm x0 hx0)

/-! ### Probabilistic Per-User Symbol Error Decomposition (Section IV) -/

private lemma integrable_and_integral_sum {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P ∧
      ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hf_a : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ i ∈ s, Integrable (f i) P :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨hint_s, hsum_s⟩ := ih hf_s
    have hfn : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hfn, Finset.sum_insert ha]
    exact ⟨hf_a.add hint_s, (integral_add hf_a hint_s).trans (by rw [hsum_s])⟩

/-- Probabilistic per-user symbol error decomposition (Section IV): for any probability space
$(\Omega, P)$, any decoded vector $\hat{X} : \Omega \to (\mathrm{Fin}\, n \to \alpha)$ with
measurable coordinate error events, any threshold $k \in \mathbb{R}$, and $n \ge 1$, the average
per-user error probability satisfies
$\frac{1}{n} \sum_{j=1}^n P(\hat{X}_j \ne x_{0,j}) \le
k + (1 - k)\, P(\|\hat{X} - x_0\|_0 \ge k n)$. -/
theorem expected_numSymbolErrors_div_le {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n)
    (Xhat : Ω → (Fin n → α)) (x0 : Fin n → α)
    (hmeas : ∀ j : Fin n, MeasurableSet {ω | Xhat ω j ≠ x0 j}) (k : ℝ) :
    (∑ j : Fin n, P.real {ω | Xhat ω j ≠ x0 j}) / (n : ℝ) ≤
      k + (1 - k) * P.real {ω | k * (n : ℝ) ≤
        ((Finset.univ.filter fun j : Fin n ↦ Xhat ω j ≠ x0 j).card : ℝ)} := by
  let E : Fin n → Set Ω := fun j ↦ {ω | Xhat ω j ≠ x0 j}
  let N : Ω → ℝ := fun ω ↦ ((Finset.univ.filter fun j : Fin n ↦ Xhat ω j ≠ x0 j).card : ℝ)
  let T : Set Ω := {ω | k * (n : ℝ) ≤ N ω}
  have hN_eq : ∀ ω, N ω = ∑ j : Fin n, (E j).indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
    simp only [N, E, Set.indicator, Set.mem_ofPred_eq, Finset.sum_boole]
  have hN_meas : Measurable N := by
    have : N = fun ω ↦ ∑ j : Fin n, (E j).indicator (fun _ ↦ (1 : ℝ)) ω := funext hN_eq
    rw [this]
    refine Finset.measurable_sum _ fun j _ ↦ measurable_const.indicator (hmeas j)
  have hT_meas : MeasurableSet T := measurableSet_le measurable_const hN_meas
  have hint_E : ∀ j : Fin n, Integrable ((E j).indicator (fun _ ↦ (1 : ℝ))) P := fun j ↦
    (integrable_const (1 : ℝ)).indicator (hmeas j)
  have hN_int_sum := integrable_and_integral_sum P Finset.univ (fun j _ ↦ hint_E j)
  have hint_N : Integrable N P := by
    have : N = fun ω ↦ ∑ j : Fin n, (E j).indicator (fun _ ↦ (1 : ℝ)) ω := funext hN_eq
    rw [this]; exact hN_int_sum.1
  have hsum_eq : ∑ j : Fin n, P.real (E j) = ∫ ω, N ω ∂P := by
    have hrew : (fun ω ↦ N ω) = fun ω ↦ ∑ j : Fin n, (E j).indicator (fun _ ↦ (1 : ℝ)) ω :=
      funext hN_eq
    rw [hrew, hN_int_sum.2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_indicator_const (1 : ℝ) (hmeas j), smul_eq_mul, mul_one]
  have hle : ∀ ω, N ω ≤ k * (n : ℝ) + T.indicator (fun _ ↦ (1 - k) * (n : ℝ)) ω := fun ω ↦ by
    by_cases hω : ω ∈ T
    · have hcard : N ω ≤ (n : ℝ) := by
        dsimp only [N]
        exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
      simp only [Set.indicator_of_mem hω]
      linarith
    · have hlt : N ω < k * (n : ℝ) := not_le.mp hω
      simp only [Set.indicator_of_notMem hω, add_zero]
      exact hlt.le
  have hint_c : Integrable (fun _ : Ω ↦ k * (n : ℝ)) P := integrable_const _
  have hint_T : Integrable (T.indicator (fun _ ↦ (1 - k) * (n : ℝ))) P :=
    (integrable_const _).indicator hT_meas
  have hint_bound : ∫ ω, N ω ∂P ≤ (k + (1 - k) * P.real T) * (n : ℝ) := by
    calc
      ∫ ω, N ω ∂P ≤ ∫ ω, (k * (n : ℝ) + T.indicator (fun _ ↦ (1 - k) * (n : ℝ)) ω) ∂P :=
        integral_mono hint_N (hint_c.add hint_T) hle
      _ = (∫ _ω, k * (n : ℝ) ∂P) + ∫ ω, T.indicator (fun _ ↦ (1 - k) * (n : ℝ)) ω ∂P :=
        integral_add hint_c hint_T
      _ = (k + (1 - k) * P.real T) * (n : ℝ) := by
        rw [integral_const, integral_indicator_const _ hT_meas, probReal_univ, smul_eq_mul,
          smul_eq_mul]
        ring
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  exact (div_le_iff₀ hn_pos).mpr (hsum_eq.trans_le hint_bound)

end Papers.arxiv_1404_2352
end
