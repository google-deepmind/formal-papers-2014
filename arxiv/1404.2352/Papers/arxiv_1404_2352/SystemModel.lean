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

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared
public import TauCeti.Probability.Distributions.Gaussian.Transforms

import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Equiv.Finset
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi

/-!
# SIMO MAC System Model, Decoders, Gaussian Channel Laplace Transform, and Error Bounds

This module formalizes the uplink single-input multiple-output multiple-access channel (SIMO MAC)
system model, maximum-likelihood (ML), interval-search-and-quantize (ISQ), and randomized ISQ
(r-ISQ) decoders, the i.i.d. Gaussian channel measure and its chi-squared Laplace transform, the ML
exponential block error decay bound, and the pairwise/union error probability bounds from Sections
II–IV (and shared Laplace-transform and binary-entropy lemmas from Section V) of Mainak Chowdhury
and Andrea Goldsmith, *"Low-complexity Decoding is Asymptotically Optimal in the SIMO MAC"*,
arXiv:1404.2352 (v1).

## Main declarations

- **Section II**: `channelCol`, `mulVec_eq_sum_smul_channelCol`, `IsBPSKCodeword`, `bpskSet`,
  `unitCube`, `receivedSignal`, `receivedSignal_apply_eq_sum_add`.
- **Section III**: `sqNorm`, `leastSquaresObj`, `convexOn_leastSquaresObj`, `mlSolutionSet`,
  `scalarSgn`, `vecSgn`, `isqBoxMinimizerSet`, `isqSolutionSet`, `affineSolutionSet`,
  `nullSpaceTranslateSet`, `leastSquaresObj_eq_of_mem_nullSpaceTranslateSet`, `linfProjSet`,
  `linfDist`, `risqSolutionSet`, `errorSupport`, `numSymbolErrors`.
- **Gaussian Channel, Section IV Bounds & ML Union Bound**: `gaussianRowMeasure`,
  `gaussianChannelMeasure`, `integral_exp_neg_mul_sqNorm_mulVec_gaussianChannelMeasure`,
  `errorCoeffBox`, `prefixErrorSet`, `gaussianQ_sqrt_sqNorm_mulVec_div_le`, `subsetErrorExp`,
  `averagedErrorProb`, `subsetErrorExp_eq_averagedErrorProb`, `sum_powersetCard_subsetErrorExp_eq`,
  `integral_exp_neg_le_measureReal_add_mul_exp_neg`, `integral_exp_neg_le_two_mul_exp_neg`,
  `binaryEntropy`, `choose_le_two_rpow_binaryEntropy`, `mlUnionBound`,
  `exists_mlUnionBound_le_two_rpow_neg`. (See `MLDecoding` for the noise measure and the full ML
  decoding error probability bound `thm_log2_ml_error_bound`.)

## Source correspondence

`reliable_uncoded_transmission_low_complexity_decoder_journal.tex`:
- Section II (`\label{fig:1}`, lines 153–181): `channelCol`, `IsBPSKCodeword`,
  `bpskSet`, `unitCube`, `receivedSignal`, `receivedSignal_apply_eq_sum_add`.
- Section III (`\label{eq:2}`, lines 182–278,
  487–493, 541–543): `sqNorm`, `leastSquaresObj`, `mlSolutionSet`, `scalarSgn`, `vecSgn`,
  `isqBoxMinimizerSet`, `isqSolutionSet`, `affineSolutionSet`, `nullSpaceTranslateSet`,
  `linfProjSet`, `linfDist`, `risqSolutionSet`, `mlUnionBound`,
  `exists_mlUnionBound_le_two_rpow_neg` (wired to the actual ML decoder error probability in
  `MLDecoding.lean`).
- Section IV (`\label{eq:5}`, lines 333–380): `errorSupport`, `numSymbolErrors`,
  `errorCoeffBox`, `prefixErrorSet`, `gaussianQ_sqrt_sqNorm_mulVec_div_le`, `subsetErrorExp`,
  `averagedErrorProb`, `subsetErrorExp_eq_averagedErrorProb`, `sum_powersetCard_subsetErrorExp_eq`,
  `perUserError_eq_add_one_sub_mul`, `perUserError_convex_comb_le`,
  `expectedErrors_le_of_tail_bound`.
- Section V shared bounds (lines 428, 451–455, 474–476):
  `integral_exp_neg_mul_sqNorm_mulVec_gaussianChannelMeasure`,
  `integral_exp_neg_le_measureReal_add_mul_exp_neg`, `integral_exp_neg_le_two_mul_exp_neg`,
  `binaryEntropy`, `choose_le_two_rpow_binaryEntropy`.

## Formalization notes

None.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped Topology NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_1404_2352

/-! ### Section II: System Model -/

/-- The $k$-th column vector $\mathbf{h}_k \in \mathbb{R}^m$ of a channel matrix $\mathbf{H}$. -/
def channelCol {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (k : Fin n) : Fin m → ℝ := fun i ↦ H i k
/-- Defining formula for `channelCol`. -/
theorem channelCol_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (k : Fin n) :
    channelCol H k = fun i ↦ H i k := by rfl
/-- Evaluation of the $k$-th channel column vector at receive antenna $i$. -/
@[simp, grind =] theorem channelCol_apply {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (k : Fin n)
    (i : Fin m) : channelCol H k i = H i k := by rfl
/-- Column expansion $\mathbf{H}\mathbf{x} = \sum_{k=1}^n x_k \mathbf{h}_k$. -/
theorem mulVec_eq_sum_smul_channelCol {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    H.mulVec x = ∑ k : Fin n, x k • channelCol H k := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
/-- Coordinatewise column expansion of $(\mathbf{H}\mathbf{x})_i$ in terms of `channelCol`. -/
theorem mulVec_apply_eq_sum_mul_channelCol {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (i : Fin m) : H.mulVec x i = ∑ k : Fin n, x k * channelCol H k i := by
  rw [mulVec_eq_sum_smul_channelCol]; simp [Finset.sum_apply]
/-- Predicate characterizing an $n$-user unit-energy BPSK codeword $\mathbf{x} \in \{-1, +1\}^n$. -/
def IsBPSKCodeword {n : ℕ} (x : Fin n → ℝ) : Prop := ∀ i : Fin n, x i = -1 ∨ x i = 1
/-- Unfolding equivalence for `IsBPSKCodeword`. -/
theorem isBPSKCodeword_iff {n : ℕ} {x : Fin n → ℝ} :
    IsBPSKCodeword x ↔ ∀ i : Fin n, x i = -1 ∨ x i = 1 := by rfl
/-- The $n$-user BPSK constellation $\{-1, +1\}^n \subseteq \mathbb{R}^n$. -/
def bpskSet (n : ℕ) : Set (Fin n → ℝ) := {x | IsBPSKCodeword x}
/-- Defining formula for `bpskSet`. -/
theorem bpskSet_def (n : ℕ) : bpskSet n = {x | IsBPSKCodeword x} := by rfl
/-- Membership in `bpskSet n` is equivalent to every coordinate taking value $-1$ or $1$. -/
@[simp, grind =] theorem mem_bpskSet_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ bpskSet n ↔ ∀ i : Fin n, x i = -1 ∨ x i = 1 := by rfl
/-- The all-$(-1)$ vector $-\mathbf{1}$ belongs to the $n$-user BPSK constellation. -/
theorem neg_one_mem_bpskSet (n : ℕ) : (fun _ : Fin n ↦ (-1 : ℝ)) ∈ bpskSet n := fun _ ↦ Or.inl rfl
/-- The all-$(+1)$ vector $\mathbf{1}$ belongs to the $n$-user BPSK constellation. -/
theorem one_mem_bpskSet (n : ℕ) : (fun _ : Fin n ↦ (1 : ℝ)) ∈ bpskSet n := fun _ ↦ Or.inr rfl
/-- The $n$-user BPSK constellation $\{-1, +1\}^n$ is nonempty for every $n$. -/
theorem bpskSet_nonempty (n : ℕ) : (bpskSet n).Nonempty := ⟨fun _ ↦ -1, neg_one_mem_bpskSet n⟩
/-- Every coordinate of a BPSK codeword has absolute value $1$. -/
theorem IsBPSKCodeword.abs_apply {n : ℕ} {x : Fin n → ℝ} (hx : IsBPSKCodeword x) (i : Fin n) :
    |x i| = 1 := by rcases hx i with h | h <;> simp [h]
/-- Every coordinate of a vector in `bpskSet n` has absolute value $1$. -/
theorem abs_eq_one_of_mem_bpskSet {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ bpskSet n) (i : Fin n) :
    |x i| = 1 := IsBPSKCodeword.abs_apply hx i
/-- Every coordinate of a BPSK codeword has unit square $x_i^2 = 1$. -/
theorem IsBPSKCodeword.sq_apply {n : ℕ} {x : Fin n → ℝ} (hx : IsBPSKCodeword x) (i : Fin n) :
    (x i) ^ 2 = 1 := by rcases hx i with h | h <;> simp [h]
/-- Every coordinate of a vector in `bpskSet n` has unit square $x_i^2 = 1$. -/
theorem sq_eq_one_of_mem_bpskSet {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ bpskSet n) (i : Fin n) :
    (x i) ^ 2 = 1 := IsBPSKCodeword.sq_apply hx i
/-- The $n$-user BPSK constellation $\{-1, +1\}^n$ is a finite set. -/
theorem bpskSet_finite (n : ℕ) : (bpskSet n).Finite :=
  (Set.Finite.pi fun _ : Fin n ↦ Set.toFinite ({-1, 1} : Set ℝ)).subset fun _ hx i _ ↦ by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hx i
/-- The $n$-dimensional unit hypercube $[-1, +1]^n \subseteq \mathbb{R}^n$. -/
def unitCube (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i : Fin n, x i ∈ Set.Icc (-1 : ℝ) 1}
/-- Defining formula for `unitCube`. -/
theorem unitCube_def (n : ℕ) : unitCube n = {x | ∀ i : Fin n, x i ∈ Set.Icc (-1 : ℝ) 1} := by rfl
/-- Membership in `unitCube n` is equivalent to every coordinate lying in $[-1, 1]$. -/
@[simp, grind =] theorem mem_unitCube_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ unitCube n ↔ ∀ i : Fin n, x i ∈ Set.Icc (-1 : ℝ) 1 := by rfl
/-- The BPSK constellation $\{-1, +1\}^n$ is contained in the unit hypercube $[-1, +1]^n$. -/
theorem bpskSet_subset_unitCube (n : ℕ) : bpskSet n ⊆ unitCube n := fun _ hx i ↦ by
  rcases hx i with h | h <;> simp [h]
/-- The unit hypercube $[-1, +1]^n$ is nonempty for every $n$. -/
theorem unitCube_nonempty (n : ℕ) : (unitCube n).Nonempty :=
  (bpskSet_nonempty n).mono (bpskSet_subset_unitCube n)
/-- The unit hypercube $[-1, +1]^n$ is compact in $\mathbb{R}^n$. -/
theorem isCompact_unitCube (n : ℕ) : IsCompact (unitCube n) := by
  have heq : unitCube n = Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1) := by
    ext x; simp only [unitCube, Set.mem_ofPred_eq, Set.mem_univ_pi]
  rw [heq]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
/-- The unit hypercube $[-1, +1]^n$ is convex in $\mathbb{R}^n$. -/
theorem convex_unitCube (n : ℕ) : Convex ℝ (unitCube n) := by
  have heq : unitCube n = Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1) := by
    ext x; simp only [unitCube, Set.mem_ofPred_eq, Set.mem_univ_pi]
  rw [heq]; exact convex_pi fun _ _ ↦ convex_Icc (-1) 1
/-- The received signal $\mathbf{y} = \mathbf{H}\mathbf{x} + \boldsymbol{\nu} \in \mathbb{R}^m$. -/
def receivedSignal {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ)
    (ν : Fin m → ℝ) : Fin m → ℝ := H.mulVec x + ν
/-- Defining formula for `receivedSignal`. -/
theorem receivedSignal_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ)
    (ν : Fin m → ℝ) : receivedSignal H x ν = H.mulVec x + ν := by rfl
/-- Coordinatewise formula for the received signal at receive antenna $i$. -/
@[simp, grind =] theorem receivedSignal_apply {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (ν : Fin m → ℝ) (i : Fin m) :
    receivedSignal H x ν i = H.mulVec x i + ν i := by rfl
/-- Subtracting $\mathbf{H}\mathbf{x}$ from the received vector recovers the noise vector. -/
@[simp] theorem receivedSignal_sub_mulVec {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ)
    (ν : Fin m → ℝ) : receivedSignal H x ν - H.mulVec x = ν := add_sub_cancel_left (H.mulVec x) ν
/-- Scalar antenna-wise expansion $y_i = \sum_{j=1}^n H_{i,j} x_j + \nu_i$. -/
theorem receivedSignal_apply_eq_sum_add {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (ν : Fin m → ℝ) (i : Fin m) :
    receivedSignal H x ν i = (∑ j : Fin n, H i j * x j) + ν i := by
  simp [receivedSignal, Matrix.mulVec, dotProduct]

/-! ### Section III: Decoders and Right-Nullspace Structure -/

/-- The squared Euclidean norm $\|\mathbf{v}\|_2^2 = \sum_{i=1}^m v_i^2$ on $\mathbb{R}^m$. -/
def sqNorm {m : ℕ} (v : Fin m → ℝ) : ℝ := ∑ i : Fin m, (v i) ^ 2
/-- Defining sum-of-squares formula for `sqNorm`. -/
theorem sqNorm_def {m : ℕ} (v : Fin m → ℝ) : sqNorm v = ∑ i : Fin m, (v i) ^ 2 := by rfl
/-- The squared Euclidean norm is always nonnegative. -/
theorem sqNorm_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ sqNorm v :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i)
/-- The squared Euclidean norm of the zero vector is $0$. -/
@[simp] theorem sqNorm_zero (m : ℕ) : sqNorm (0 : Fin m → ℝ) = 0 := by simp [sqNorm]
/-- The squared Euclidean norm is invariant under negation. -/
@[simp] theorem sqNorm_neg {m : ℕ} (v : Fin m → ℝ) : sqNorm (-v) = sqNorm v := by simp [sqNorm]
/-- The squared Euclidean norm vanishes if and only if the vector is zero. -/
@[simp] theorem sqNorm_eq_zero_iff {m : ℕ} {v : Fin m → ℝ} : sqNorm v = 0 ↔ v = 0 := by
  rw [sqNorm_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (v i))]; simp [funext_iff]
/-- The squared Euclidean norm is strictly positive if and only if the vector is nonzero. -/
theorem sqNorm_pos_iff {m : ℕ} {v : Fin m → ℝ} : 0 < sqNorm v ↔ v ≠ 0 := by
  rw [(sqNorm_nonneg v).lt_iff_ne', ne_eq, sqNorm_eq_zero_iff]
/-- Compatibility between `sqNorm` and the squared norm on `EuclideanSpace ℝ (Fin m)`. -/
theorem sqNorm_eq_euclidean_norm_sq {m : ℕ} (v : Fin m → ℝ) :
    sqNorm v = ‖WithLp.toLp 2 v‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [sqNorm]
/-- The squared Euclidean norm is continuous on $\mathbb{R}^m$. -/
@[fun_prop] theorem continuous_sqNorm (m : ℕ) : Continuous (sqNorm : (Fin m → ℝ) → ℝ) := by
  unfold sqNorm; fun_prop
/-- The squared Euclidean norm is convex on $\mathbb{R}^m$. -/
theorem convexOn_sqNorm (m : ℕ) : ConvexOn ℝ Set.univ (sqNorm : (Fin m → ℝ) → ℝ) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [sqNorm_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hdiff : a * u i ^ 2 + b * v i ^ 2 - (a * u i + b * v i) ^ 2 =
      (a + b) * (a * u i ^ 2 + b * v i ^ 2) - (a * u i + b * v i) ^ 2 := by rw [hab, one_mul]
  have hring : (a + b) * (a * u i ^ 2 + b * v i ^ 2) - (a * u i + b * v i) ^ 2 =
      a * b * (u i - v i) ^ 2 := by ring
  have hnn : 0 ≤ a * b * (u i - v i) ^ 2 := by positivity
  linarith
/-- Least-squares decoding objective $g(\mathbf{x}) = \|\mathbf{y} - \mathbf{H}\mathbf{x}\|_2^2$. -/
def leastSquaresObj {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (x : Fin n → ℝ) : ℝ :=
  sqNorm (y - H.mulVec x)
/-- Defining formula for `leastSquaresObj`. -/
theorem leastSquaresObj_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (x : Fin n → ℝ) : leastSquaresObj H y x = sqNorm (y - H.mulVec x) := by rfl
/-- The least-squares objective is nonnegative everywhere. -/
theorem leastSquaresObj_nonneg {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (x : Fin n → ℝ) : 0 ≤ leastSquaresObj H y x := sqNorm_nonneg _
/-- The least-squares objective is continuous on $\mathbb{R}^n$. -/
@[fun_prop] theorem continuous_leastSquaresObj {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin m → ℝ) : Continuous (leastSquaresObj H y) :=
  (continuous_sqNorm m).comp
    (continuous_const.sub (Matrix.mulVecLin H).continuous_of_finiteDimensional)
/-- The least-squares objective `leastSquaresObj H y` is convex on $\mathbb{R}^n$. -/
theorem convexOn_leastSquaresObj {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) :
    ConvexOn ℝ Set.univ (leastSquaresObj H y) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have haff : y - H.mulVec (a • u + b • v) =
      a • (y - H.mulVec u) + b • (y - H.mulVec v) := by
    ext i
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    linear_combination -y i * hab
  simp only [leastSquaresObj_def, haff]
  exact (convexOn_sqNorm m).2 trivial trivial ha hb hab
/-- The ML decoder minimizer set on the BPSK constellation $\{-1, +1\}^n$. -/
def mlSolutionSet {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {x ∈ bpskSet n | ∀ z ∈ bpskSet n, leastSquaresObj H y x ≤ leastSquaresObj H y z}
/-- Defining formula for `mlSolutionSet`. -/
theorem mlSolutionSet_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) :
    mlSolutionSet H y = {x ∈ bpskSet n | ∀ z ∈ bpskSet n,
      leastSquaresObj H y x ≤ leastSquaresObj H y z} := by rfl
/-- Characterization of membership in `mlSolutionSet H y`. -/
@[simp, grind =] theorem mem_mlSolutionSet_iff {m n : ℕ} {H : Matrix (Fin m) (Fin n) ℝ}
    {y : Fin m → ℝ} {x : Fin n → ℝ} : x ∈ mlSolutionSet H y ↔
      x ∈ bpskSet n ∧ ∀ z ∈ bpskSet n, leastSquaresObj H y x ≤ leastSquaresObj H y z := by rfl
/-- Every ML solution belongs to the BPSK constellation $\{-1, +1\}^n$. -/
theorem mlSolutionSet_subset_bpskSet {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) :
    mlSolutionSet H y ⊆ bpskSet n := fun _ hx ↦ hx.1
/-- The ML decoder solution set is nonempty for every $\mathbf{H}$ and $\mathbf{y}$. -/
theorem mlSolutionSet_nonempty {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) :
    (mlSolutionSet H y).Nonempty := by
  obtain ⟨x, hx, hmin⟩ := (bpskSet_finite n).isCompact.exists_isMinOn (bpskSet_nonempty n)
    (continuous_leastSquaresObj H y).continuousOn
  exact ⟨x, hx, fun z hz ↦ isMinOn_iff.mp hmin z hz⟩
/-- Scalar signum quantizer $\mathrm{sgn}(x)$ returning $1$ if $x > 0$ and $-1$ if $x \le 0$. -/
def scalarSgn (x : ℝ) : ℝ := if 0 < x then 1 else -1
/-- Defining formula for `scalarSgn`. -/
theorem scalarSgn_def (x : ℝ) : scalarSgn x = if 0 < x then 1 else -1 := by rfl
/-- For $x > 0$, `scalarSgn x = 1`. -/
theorem scalarSgn_of_pos {x : ℝ} (hx : 0 < x) : scalarSgn x = 1 := by simp [scalarSgn, hx]
/-- For $x \le 0$, `scalarSgn x = -1`. -/
theorem scalarSgn_of_nonpos {x : ℝ} (hx : x ≤ 0) : scalarSgn x = -1 := by
  simp [scalarSgn, not_lt.mpr hx]
/-- The scalar signum quantizer always takes value $-1$ or $1$. -/
theorem scalarSgn_eq_neg_one_or_one (x : ℝ) : scalarSgn x = -1 ∨ scalarSgn x = 1 := by
  by_cases hx : 0 < x
  · exact Or.inr (scalarSgn_of_pos hx)
  · exact Or.inl (scalarSgn_of_nonpos (not_lt.mp hx))
/-- Coordinatewise vector signum quantizer $\mathrm{sgn}(\mathbf{x}) \in \{-1, +1\}^n$. -/
def vecSgn {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ := fun i ↦ scalarSgn (x i)
/-- Defining formula for `vecSgn`. -/
theorem vecSgn_def {n : ℕ} (x : Fin n → ℝ) : vecSgn x = fun i ↦ scalarSgn (x i) := by rfl
/-- Coordinate evaluation of `vecSgn`. -/
@[simp, grind =] theorem vecSgn_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    vecSgn x i = scalarSgn (x i) := by rfl
/-- The coordinatewise signum quantizer maps every vector into $\{-1, +1\}^n$. -/
theorem vecSgn_mem_bpskSet {n : ℕ} (x : Fin n → ℝ) : vecSgn x ∈ bpskSet n :=
  fun i ↦ scalarSgn_eq_neg_one_or_one (x i)
/-- The coordinatewise signum quantizer fixes every BPSK codeword $\mathbf{x} \in \{-1, +1\}^n$. -/
theorem vecSgn_eq_self_of_mem_bpskSet {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ bpskSet n) :
    vecSgn x = x := by
  ext i; rcases hx i with h | h
  · rw [vecSgn_apply, h, scalarSgn_of_nonpos (by norm_num)]
  · rw [vecSgn_apply, h, scalarSgn_of_pos (by norm_num)]
/-- The unquantized box-constrained least-squares minimizer set on $[-1, +1]^n$. -/
def isqBoxMinimizerSet {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {x ∈ unitCube n | ∀ z ∈ unitCube n, leastSquaresObj H y x ≤ leastSquaresObj H y z}
/-- Defining formula for `isqBoxMinimizerSet`. -/
theorem isqBoxMinimizerSet_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) :
    isqBoxMinimizerSet H y = {x ∈ unitCube n | ∀ z ∈ unitCube n,
      leastSquaresObj H y x ≤ leastSquaresObj H y z} := by rfl
/-- Characterization of membership in `isqBoxMinimizerSet H y`. -/
@[simp, grind =] theorem mem_isqBoxMinimizerSet_iff {m n : ℕ} {H : Matrix (Fin m) (Fin n) ℝ}
    {y : Fin m → ℝ} {x : Fin n → ℝ} : x ∈ isqBoxMinimizerSet H y ↔
      x ∈ unitCube n ∧ ∀ z ∈ unitCube n, leastSquaresObj H y x ≤ leastSquaresObj H y z := by rfl
/-- The box-constrained least-squares minimizer set is nonempty by compactness of $[-1, +1]^n$. -/
theorem isqBoxMinimizerSet_nonempty {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) :
    (isqBoxMinimizerSet H y).Nonempty := by
  obtain ⟨x, hx, hmin⟩ := (isCompact_unitCube n).exists_isMinOn (unitCube_nonempty n)
    (continuous_leastSquaresObj H y).continuousOn
  exact ⟨x, hx, fun z hz ↦ isMinOn_iff.mp hmin z hz⟩
/-- The ISQ quantized output set obtained by applying `vecSgn` to `isqBoxMinimizerSet`. -/
def isqSolutionSet {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) : Set (Fin n → ℝ) :=
  vecSgn '' isqBoxMinimizerSet H y
/-- Defining formula for `isqSolutionSet`. -/
theorem isqSolutionSet_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) :
    isqSolutionSet H y = vecSgn '' isqBoxMinimizerSet H y := by rfl
/-- Every quantized ISQ solution is a valid BPSK codeword in $\{-1, +1\}^n$. -/
theorem isqSolutionSet_subset_bpskSet {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) :
    isqSolutionSet H y ⊆ bpskSet n := by rintro _ ⟨x, _, rfl⟩; exact vecSgn_mem_bpskSet x
/-- The ISQ quantized solution set is nonempty for every $\mathbf{H}$ and $\mathbf{y}$. -/
theorem isqSolutionSet_nonempty {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) :
    (isqSolutionSet H y).Nonempty := (isqBoxMinimizerSet_nonempty H y).image vecSgn
/-- The affine subspace $S = \{x \mid \mathbf{H}x = \mathbf{H}\hat{x}\}$. -/
def affineSolutionSet {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (xHat : Fin n → ℝ) :
    Set (Fin n → ℝ) := {x | H.mulVec x = H.mulVec xHat}
/-- Defining formula for `affineSolutionSet`. -/
theorem affineSolutionSet_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (xHat : Fin n → ℝ) :
    affineSolutionSet H xHat = {x | H.mulVec x = H.mulVec xHat} := by rfl
/-- Membership in `affineSolutionSet H xHat` is equality of channel outputs. -/
@[simp, grind =] theorem mem_affineSolutionSet_iff {m n : ℕ} {H : Matrix (Fin m) (Fin n) ℝ}
    {xHat x : Fin n → ℝ} : x ∈ affineSolutionSet H xHat ↔ H.mulVec x = H.mulVec xHat := by rfl
/-- The reference vector $\hat{\mathbf{x}}$ belongs to `affineSolutionSet H xHat`. -/
theorem self_mem_affineSolutionSet {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (xHat : Fin n → ℝ) :
    xHat ∈ affineSolutionSet H xHat := by simp
/-- The affine translate $\{\hat{x} + \mathbf{Z}\beta \mid \beta \in \mathbb{R}^k\}$. -/
def nullSpaceTranslateSet {n k : ℕ} (xHat : Fin n → ℝ) (Z : Matrix (Fin n) (Fin k) ℝ) :
    Set (Fin n → ℝ) := {x | ∃ β : Fin k → ℝ, x = xHat + Z.mulVec β}
/-- Defining formula for `nullSpaceTranslateSet`. -/
theorem nullSpaceTranslateSet_def {n k : ℕ} (xHat : Fin n → ℝ) (Z : Matrix (Fin n) (Fin k) ℝ) :
    nullSpaceTranslateSet xHat Z = {x | ∃ β : Fin k → ℝ, x = xHat + Z.mulVec β} := by rfl
/-- Characterization of membership in `nullSpaceTranslateSet xHat Z`. -/
@[simp, grind =] theorem mem_nullSpaceTranslateSet_iff {n k : ℕ} {xHat : Fin n → ℝ}
    {Z : Matrix (Fin n) (Fin k) ℝ} {x : Fin n → ℝ} :
    x ∈ nullSpaceTranslateSet xHat Z ↔ ∃ β : Fin k → ℝ, x = xHat + Z.mulVec β := by rfl
/-- The reference vector $\hat{\mathbf{x}}$ belongs to `nullSpaceTranslateSet xHat Z`. -/
theorem self_mem_nullSpaceTranslateSet {n k : ℕ} (xHat : Fin n → ℝ) (Z : Matrix (Fin n) (Fin k) ℝ) :
    xHat ∈ nullSpaceTranslateSet xHat Z := ⟨0, by simp⟩
/-- If $H * Z = 0$, `nullSpaceTranslateSet xHat Z ⊆ affineSolutionSet H xHat`. -/
theorem nullSpaceTranslateSet_subset_affineSolutionSet {m n k : ℕ}
    {H : Matrix (Fin m) (Fin n) ℝ} {Z : Matrix (Fin n) (Fin k) ℝ} (hHZ : H * Z = 0)
    (xHat : Fin n → ℝ) : nullSpaceTranslateSet xHat Z ⊆ affineSolutionSet H xHat := by
  rintro x ⟨β, rfl⟩; simp [Matrix.mulVec_add, Matrix.mulVec_mulVec, hHZ]
/-- The least-squares objective is constant across `affineSolutionSet H xHat`. -/
theorem leastSquaresObj_eq_of_mem_affineSolutionSet {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin m → ℝ) {x xHat : Fin n → ℝ} (hx : x ∈ affineSolutionSet H xHat) :
    leastSquaresObj H y x = leastSquaresObj H y xHat := by
  simp [leastSquaresObj, mem_affineSolutionSet_iff.mp hx]
/-- When $H * Z = 0$, `leastSquaresObj H y` is constant on `nullSpaceTranslateSet xHat Z`. -/
theorem leastSquaresObj_eq_of_mem_nullSpaceTranslateSet {m n k : ℕ}
    {H : Matrix (Fin m) (Fin n) ℝ} {Z : Matrix (Fin n) (Fin k) ℝ} (hHZ : H * Z = 0)
    (y : Fin m → ℝ) {x xHat : Fin n → ℝ} (hx : x ∈ nullSpaceTranslateSet xHat Z) :
    leastSquaresObj H y x = leastSquaresObj H y xHat :=
  leastSquaresObj_eq_of_mem_affineSolutionSet H y
    (nullSpaceTranslateSet_subset_affineSolutionSet hHZ xHat hx)
/-- The $\ell_\infty$-projection minimizer set $P_A(\mathbf{y})$ onto $A \subseteq \mathbb{R}^n$. -/
def linfProjSet {n : ℕ} (A : Set (Fin n → ℝ)) (y : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x ∈ A | ∀ z ∈ A, ‖y - x‖ ≤ ‖y - z‖}
/-- Defining formula for `linfProjSet`. -/
theorem linfProjSet_def {n : ℕ} (A : Set (Fin n → ℝ)) (y : Fin n → ℝ) :
    linfProjSet A y = {x ∈ A | ∀ z ∈ A, ‖y - x‖ ≤ ‖y - z‖} := by rfl
/-- Characterization of membership in `linfProjSet A y`. -/
@[simp, grind =] theorem mem_linfProjSet_iff {n : ℕ} {A : Set (Fin n → ℝ)} {y x : Fin n → ℝ} :
    x ∈ linfProjSet A y ↔ x ∈ A ∧ ∀ z ∈ A, ‖y - x‖ ≤ ‖y - z‖ := by rfl
/-- Every $\ell_\infty$-projection point onto $A$ belongs to $A$. -/
theorem linfProjSet_subset {n : ℕ} (A : Set (Fin n → ℝ)) (y : Fin n → ℝ) :
    linfProjSet A y ⊆ A := fun _ hx ↦ hx.1
/-- The $\ell_\infty$ distance $\inf_{\mathbf{x} \in A} \|\mathbf{y} - \mathbf{x}\|_\infty$. -/
def linfDist {n : ℕ} (A : Set (Fin n → ℝ)) (y : Fin n → ℝ) : ℝ := ⨅ x : A, ‖y - x.1‖
/-- Defining formula for `linfDist`. -/
theorem linfDist_def {n : ℕ} (A : Set (Fin n → ℝ)) (y : Fin n → ℝ) :
    linfDist A y = ⨅ x : A, ‖y - x.1‖ := by rfl
/-- Any $\ell_\infty$-projection point $\mathbf{x} \in P_A(\mathbf{y})$ attains `linfDist A y`. -/
theorem norm_sub_eq_linfDist_of_mem_linfProjSet {n : ℕ} {A : Set (Fin n → ℝ)} {y x : Fin n → ℝ}
    (hx : x ∈ linfProjSet A y) : ‖y - x‖ = linfDist A y := by
  let xA : A := ⟨x, hx.1⟩; have _ : Nonempty A := ⟨xA⟩; rw [linfDist_def]
  exact le_antisymm (le_ciInf fun z : A ↦ hx.2 z.1 z.2)
    (ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ xA)
/-- The randomized ISQ (r-ISQ) decoded codeword set $\mathrm{sgn}(P_S(\mathbf{x}_r))$. -/
def risqSolutionSet {n : ℕ} (S : Set (Fin n → ℝ)) (xr : Fin n → ℝ) : Set (Fin n → ℝ) :=
  vecSgn '' linfProjSet S xr
/-- Defining formula for `risqSolutionSet`. -/
theorem risqSolutionSet_def {n : ℕ} (S : Set (Fin n → ℝ)) (xr : Fin n → ℝ) :
    risqSolutionSet S xr = vecSgn '' linfProjSet S xr := by rfl
/-- Every r-ISQ decoded vector belongs to the BPSK constellation $\{-1, +1\}^n$. -/
theorem risqSolutionSet_subset_bpskSet {n : ℕ} (S : Set (Fin n → ℝ)) (xr : Fin n → ℝ) :
    risqSolutionSet S xr ⊆ bpskSet n := by rintro _ ⟨x, _, rfl⟩; exact vecSgn_mem_bpskSet x

/-! ### Error Support and Hamming Symbol Error Count -/

/-- The support $\mathrm{supp}(\mathbf{x} - \mathbf{x}_0)$ where two $n$-user vectors differ. -/
def errorSupport {n : ℕ} (x x0 : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun j ↦ x j ≠ x0 j)
/-- Defining formula for `errorSupport`. -/
theorem errorSupport_def {n : ℕ} (x x0 : Fin n → ℝ) :
    errorSupport x x0 = Finset.univ.filter (fun j ↦ x j ≠ x0 j) := by rfl
/-- A user index $j$ belongs to `errorSupport x x0` if and only if $x_j \ne x_{0,j}$. -/
@[simp, grind =] theorem mem_errorSupport_iff {n : ℕ} {x x0 : Fin n → ℝ} {j : Fin n} :
    j ∈ errorSupport x x0 ↔ x j ≠ x0 j := by simp [errorSupport]
/-- The error support of a vector with respect to itself is empty. -/
@[simp] theorem errorSupport_self {n : ℕ} (x : Fin n → ℝ) : errorSupport x x = ∅ := by ext j; simp
/-- Symmetry of the error support. -/
theorem errorSupport_comm {n : ℕ} (x x0 : Fin n → ℝ) :
    errorSupport x x0 = errorSupport x0 x := by ext j; simp [ne_comm]
/-- The number of symbol errors $\|\mathbf{x} - \mathbf{x}_0\|_0$ between two $n$-user vectors. -/
def numSymbolErrors {n : ℕ} (x x0 : Fin n → ℝ) : ℕ := (errorSupport x x0).card
/-- Defining formula for `numSymbolErrors`. -/
theorem numSymbolErrors_def {n : ℕ} (x x0 : Fin n → ℝ) :
    numSymbolErrors x x0 = (errorSupport x x0).card := by rfl
/-- The number of symbol errors in an $n$-user block is at most $n$. -/
theorem numSymbolErrors_le {n : ℕ} (x x0 : Fin n → ℝ) : numSymbolErrors x x0 ≤ n :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
/-- A vector has zero symbol errors with respect to itself. -/
@[simp] theorem numSymbolErrors_self {n : ℕ} (x : Fin n → ℝ) : numSymbolErrors x x = 0 := by
  simp [numSymbolErrors]
/-- Symmetry of the Hamming symbol error count. -/
theorem numSymbolErrors_comm {n : ℕ} (x x0 : Fin n → ℝ) :
    numSymbolErrors x x0 = numSymbolErrors x0 x := by
  rw [numSymbolErrors_def, numSymbolErrors_def, errorSupport_comm]
/-- For BPSK codewords $x, x_0$, $\|x - x_0\|_2^2 = 4\,\|x - x_0\|_0$. -/
theorem sqNorm_sub_eq_four_mul_numSymbolErrors {n : ℕ} {x x0 : Fin n → ℝ}
    (hx : x ∈ bpskSet n) (hx0 : x0 ∈ bpskSet n) :
    sqNorm (x - x0) = 4 * (numSymbolErrors x x0 : ℝ) := by
  have hcoord : ∀ j : Fin n, (x j - x0 j) ^ 2 = if j ∈ errorSupport x x0 then 4 else 0 := fun j ↦ by
    rcases hx j with h1 | h1 <;> rcases hx0 j with h2 | h2 <;>
      simp [mem_errorSupport_iff, h1, h2] <;> norm_num
  rw [sqNorm_def]
  simp only [Pi.sub_apply, hcoord, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, mul_comm (4 : ℝ), numSymbolErrors_def]

/-! ### Gaussian Channel Measure and Chi-Squared Laplace Transform -/

/-- Laplace transform of $Z^2$ for $Z \sim \mathcal{N}(0, 1)$ at $s \ge 0$: $(1 + 2s)^{-1/2}$. -/
theorem integral_exp_neg_mul_sq_gaussianReal_one {s : ℝ} (hs : 0 ≤ s) :
    ∫ z : ℝ, Real.exp (-s * z ^ 2) ∂(ProbabilityTheory.gaussianReal 0 1) =
      (1 + 2 * s) ^ (-(1 / 2 : ℝ)) := by
  have h := TauCeti.Probability.mgf_mul_sq_gaussianReal (w := 1) (t := -s) (by linarith)
  simpa [ProbabilityTheory.mgf, sub_neg_eq_add, neg_div] using h
/-- Laplace transform of $Z^2$ for $Z \sim \mathcal{N}(0, v)$ at $t \ge 0$: $(1 + 2tv)^{-1/2}$. -/
theorem integral_exp_neg_mul_sq_gaussianReal (v : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    ∫ z : ℝ, Real.exp (-t * z ^ 2) ∂(ProbabilityTheory.gaussianReal 0 v) =
      (1 + 2 * t * (v : ℝ)) ^ (-(1 / 2 : ℝ)) := by
  have hv : ProbabilityTheory.gaussianReal 0 v =
      (ProbabilityTheory.gaussianReal (0 : ℝ) 1).map (fun z : ℝ ↦ Real.sqrt (v : ℝ) * z) := by
    rw [ProbabilityTheory.gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1; exact NNReal.coe_injective (Real.sq_sqrt v.coe_nonneg).symm
  rw [hv, integral_map (by fun_prop) (by fun_prop)]
  have hrew : (fun z : ℝ ↦ Real.exp (-t * (Real.sqrt (v : ℝ) * z) ^ 2)) =
      fun z : ℝ ↦ Real.exp (-(t * (v : ℝ)) * z ^ 2) := by
    ext z; rw [mul_pow, Real.sq_sqrt v.coe_nonneg]; ring_nf
  rw [hrew, integral_exp_neg_mul_sq_gaussianReal_one (mul_nonneg ht v.coe_nonneg), mul_assoc]
/-- The product distribution $\mathcal{N}(0, 1)^{\otimes n}$ of a single row of $\mathbf{H}$. -/
def gaussianRowMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1)
/-- Defining formula for `gaussianRowMeasure`. -/
theorem gaussianRowMeasure_def (n : ℕ) :
    gaussianRowMeasure n = Measure.pi (fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1) := by rfl
instance isProbabilityMeasure_gaussianRowMeasure (n : ℕ) :
    IsProbabilityMeasure (gaussianRowMeasure n) := by unfold gaussianRowMeasure; infer_instance
/-- The i.i.d. $\mathcal{N}(0, 1)$ channel matrix measure on $\mathbb{R}^{m \times n}$. -/
def gaussianChannelMeasure (m n : ℕ) : Measure (Matrix (Fin m) (Fin n) ℝ) :=
  Measure.pi (fun _ : Fin m ↦ gaussianRowMeasure n)
/-- Defining formula for `gaussianChannelMeasure`. -/
theorem gaussianChannelMeasure_def (m n : ℕ) :
    gaussianChannelMeasure m n = Measure.pi (fun _ : Fin m ↦ gaussianRowMeasure n) := by rfl
instance isProbabilityMeasure_gaussianChannelMeasure (m n : ℕ) :
    IsProbabilityMeasure (gaussianChannelMeasure m n) :=
  Measure.pi.instIsProbabilityMeasure (fun _ : Fin m ↦ gaussianRowMeasure n)
/-- Under `gaussianRowMeasure n`, $\sum_{j=1}^n h_j c_j$ has law $\mathcal{N}(0, \|c\|_2^2)$. -/
theorem map_dotProduct_gaussianRowMeasure {n : ℕ} (c : Fin n → ℝ) :
    (gaussianRowMeasure n).map (fun h : Fin n → ℝ ↦ ∑ j : Fin n, h j * c j) =
      ProbabilityTheory.gaussianReal 0 ⟨sqNorm c, sqNorm_nonneg c⟩ := by
  let q : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 c
  have hcomp : (fun h : Fin n → ℝ ↦ ∑ j : Fin n, h j * c j) =
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪q, x⟫) ∘ WithLp.toLp 2 := by
    ext h; simp [q, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [gaussianRowMeasure_def, hcomp, ← Measure.map_map (by fun_prop) (by fun_prop)]
  have hstd : (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1).map (WithLp.toLp 2) =
      ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (1 : Matrix (Fin n) (Fin n) ℝ) := by
    simpa using (TauCeti.Probability.multivariateGaussian_one_eq_map_pi
      (0 : EuclideanSpace ℝ (Fin n))).symm
  rw [hstd, TauCeti.Probability.map_inner_multivariateGaussian 0 q Matrix.PosSemidef.one]
  congr 1; · simp
  · ext
    have hlin : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin q = q := by simp
    rw [hlin, real_inner_self_eq_norm_mul_norm, Real.coe_toNNReal _ (mul_self_nonneg _), ← sq,
      ← sqNorm_eq_euclidean_norm_sq]; rfl
/-- Laplace transform of $(\sum_{j=1}^n h_j c_j)^2$ under `gaussianRowMeasure n` for $t \ge 0$. -/
theorem integral_exp_neg_mul_sq_dotProduct_gaussianRowMeasure {n : ℕ} (c : Fin n → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ h : Fin n → ℝ, Real.exp (-t * (∑ j : Fin n, h j * c j) ^ 2) ∂(gaussianRowMeasure n) =
      (1 + 2 * t * sqNorm c) ^ (-(1 / 2 : ℝ)) := by
  have hφ : Measurable (fun h : Fin n → ℝ ↦ ∑ j : Fin n, h j * c j) := by fun_prop
  have hf : Measurable (fun z : ℝ ↦ Real.exp (-t * z ^ 2)) := by fun_prop
  have hint := integral_map (μ := gaussianRowMeasure n) hφ.aemeasurable hf.aestronglyMeasurable
  rw [← hint, map_dotProduct_gaussianRowMeasure c,
    integral_exp_neg_mul_sq_gaussianReal ⟨sqNorm c, sqNorm_nonneg c⟩ ht]; rfl
/-- Exact chi-squared Laplace transform of $\|\mathbf{H}\mathbf{c}\|_2^2$ under
`gaussianChannelMeasure m n` for $t \ge 0$. -/
theorem integral_exp_neg_mul_sqNorm_mulVec_gaussianChannelMeasure (m n : ℕ) (c : Fin n → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ H : Matrix (Fin m) (Fin n) ℝ, Real.exp (-t * sqNorm (H.mulVec c))
        ∂(gaussianChannelMeasure m n) =
      (1 + 2 * t * ∑ j : Fin n, (c j) ^ 2) ^ (-(m : ℝ) / 2) := by
  have hprod : ∀ H : Matrix (Fin m) (Fin n) ℝ,
      Real.exp (-t * sqNorm (H.mulVec c)) =
        ∏ i : Fin m, Real.exp (-t * (∑ j : Fin n, H i j * c j) ^ 2) := by
    intro H; rw [← Real.exp_sum, sqNorm_def, Finset.mul_sum]; rfl
  simp_rw [hprod]
  change (∫ H : Fin m → Fin n → ℝ,
      (∏ i : Fin m, Real.exp (-t * (∑ j : Fin n, H i j * c j) ^ 2))
      ∂(Measure.pi fun _ : Fin m ↦ gaussianRowMeasure n)) =
    (1 + 2 * t * ∑ j : Fin n, (c j) ^ 2) ^ (-(m : ℝ) / 2)
  rw [integral_fintype_prod_eq_prod
    (f := fun (_ : Fin m) (h : Fin n → ℝ) ↦ Real.exp (-t * (∑ j : Fin n, h j * c j) ^ 2))]
  simp only [integral_exp_neg_mul_sq_dotProduct_gaussianRowMeasure c ht, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  have hbase : 0 ≤ 1 + 2 * t * sqNorm c := by have := sqNorm_nonneg c; positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hbase, sqNorm_def]; ring_nf

/-! ### Section IV: Error Box, Pairwise Gaussian Tail Bound, Symmetry, and Union Bound -/

/-- Error coefficient box for subset $b$: $c_j \in [1, 2]$ on $b$ and $c_j \in [0, 1]$ on $b^c$. -/
def errorCoeffBox {n : ℕ} (b : Finset (Fin n)) : Set (Fin n → ℝ) :=
  {c | (∀ j ∈ b, c j ∈ Set.Icc (1 : ℝ) 2) ∧ (∀ j ∉ b, c j ∈ Set.Icc (0 : ℝ) 1)}
/-- Defining formula for `errorCoeffBox`. -/
theorem errorCoeffBox_def {n : ℕ} (b : Finset (Fin n)) : errorCoeffBox b =
    {c | (∀ j ∈ b, c j ∈ Set.Icc (1 : ℝ) 2) ∧ (∀ j ∉ b, c j ∈ Set.Icc (0 : ℝ) 1)} := by rfl
/-- Characterization of membership in `errorCoeffBox b`. -/
@[simp, grind =] theorem mem_errorCoeffBox_iff {n : ℕ} {b : Finset (Fin n)} {c : Fin n → ℝ} :
    c ∈ errorCoeffBox b ↔
      (∀ j ∈ b, c j ∈ Set.Icc (1 : ℝ) 2) ∧ (∀ j ∉ b, c j ∈ Set.Icc (0 : ℝ) 1) := by rfl
/-- The error coefficient box `errorCoeffBox b` is always nonempty. -/
theorem errorCoeffBox_nonempty {n : ℕ} (b : Finset (Fin n)) : (errorCoeffBox b).Nonempty :=
  ⟨fun j ↦ if j ∈ b then 1 else 0, fun j hj ↦ by simp [hj], fun j hj ↦ by simp [hj]⟩
/-- The canonical prefix error subset $\{0, \ldots, i - 1\} \subseteq \mathrm{Fin}\, n$. -/
def prefixErrorSet (n i : ℕ) : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ j.val < i)
/-- Defining formula for `prefixErrorSet`. -/
theorem prefixErrorSet_def (n i : ℕ) :
    prefixErrorSet n i = Finset.univ.filter (fun j : Fin n ↦ j.val < i) := by rfl
/-- A user index $j \in \mathrm{Fin}\, n$ lies in `prefixErrorSet n i` if and only if $j < i$. -/
@[simp, grind =] theorem mem_prefixErrorSet_iff {n i : ℕ} {j : Fin n} :
    j ∈ prefixErrorSet n i ↔ j.val < i := by simp [prefixErrorSet]
/-- For $i \le n$, `prefixErrorSet n i` has cardinality $i$. -/
theorem card_prefixErrorSet {n i : ℕ} (hi : i ≤ n) : (prefixErrorSet n i).card = i := by
  have hbij : Finset.card (Finset.range i) = (prefixErrorSet n i).card := by
    refine Finset.card_bij (fun k hk ↦ ⟨k, (Finset.mem_range.mp hk).trans_le hi⟩)
      (fun k hk ↦ by simp [Finset.mem_range.mp hk])
      (fun k₁ _ k₂ _ h ↦ Fin.ext_iff.mp h) ?_
    intro j hj; exact ⟨j.val, Finset.mem_range.mpr (mem_prefixErrorSet_iff.mp hj), rfl⟩
  rw [← hbij, Finset.card_range]
/-- For $x \in [-1, +1]^n$, $x - (-1)$ lies in `errorCoeffBox (errorSupport (vecSgn x) (-1))`. -/
theorem sub_neg_one_mem_errorCoeffBox {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ unitCube n) :
    x - (fun _ : Fin n ↦ (-1 : ℝ)) ∈
      errorCoeffBox (errorSupport (vecSgn x) (fun _ : Fin n ↦ (-1 : ℝ))) := by
  rw [mem_errorCoeffBox_iff]
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · have hbounds := hx j; rw [mem_errorSupport_iff, vecSgn_apply] at hj
    have hpos : 0 < x j := by by_contra hle; exact hj (scalarSgn_of_nonpos (not_lt.mp hle))
    simp only [Pi.sub_apply, Set.mem_Icc] at hbounds ⊢; constructor <;> linarith
  · have hbounds := hx j; rw [mem_errorSupport_iff, vecSgn_apply, not_not] at hj
    have hnonpos : x j ≤ 0 := by
      by_contra hgt; have := scalarSgn_of_pos (not_le.mp hgt); linarith
    simp only [Pi.sub_apply, Set.mem_Icc] at hbounds ⊢; constructor <;> linarith
/-- Every $\mathbf{c} \in \mathrm{errorCoeffBox}\, b$ satisfies $\sum_{j=1}^n c_j^2 \ge |b|$. -/
theorem card_le_sum_sq_of_mem_errorCoeffBox {n : ℕ} {b : Finset (Fin n)} {c : Fin n → ℝ}
    (hc : c ∈ errorCoeffBox b) : (b.card : ℝ) ≤ ∑ j : Fin n, (c j) ^ 2 := by
  calc
    (b.card : ℝ) = ∑ _j ∈ b, (1 : ℝ) := by simp
    _ ≤ ∑ j ∈ b, (c j) ^ 2 :=
      Finset.sum_le_sum fun j hj ↦ by have hj1 : 1 ≤ c j := (hc.1 j hj).1; nlinarith
    _ ≤ ∑ j : Fin n, (c j) ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg (c j)
/-- Pointwise Chernoff upper bound on the pairwise Gaussian tail error probability. -/
theorem gaussianQ_sqrt_sqNorm_mulVec_div_le {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (c : Fin n → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ProbabilityTheory.gaussianQ (Real.sqrt (sqNorm (H.mulVec c)) / (2 * σ)) ≤
      (1 / 2 : ℝ) * Real.exp (-sqNorm (H.mulVec c) / (8 * σ ^ 2)) := by
  have h := ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two
    (x := Real.sqrt (sqNorm (H.mulVec c)) / (2 * σ)) (by positivity)
  have hsq : -(Real.sqrt (sqNorm (H.mulVec c)) / (2 * σ)) ^ 2 / 2 =
      -sqNorm (H.mulVec c) / (8 * σ ^ 2) := by rw [div_pow, Real.sq_sqrt (sqNorm_nonneg _)]; ring
  rwa [hsq] at h
/-- Chernoff upper bound on the Gaussian tail of the infimum over `errorCoeffBox b`. -/
theorem gaussianQ_inf_errorCoeffBox_le {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (b : Finset (Fin n)) {σ : ℝ} (hσ : 0 < σ) :
    ProbabilityTheory.gaussianQ
        (Real.sqrt (⨅ c : errorCoeffBox b, sqNorm (H.mulVec c.1)) / (2 * σ)) ≤
      (1 / 2 : ℝ) * Real.exp (-(⨅ c : errorCoeffBox b, sqNorm (H.mulVec c.1)) / (8 * σ ^ 2)) := by
  have hinf_nonneg : 0 ≤ ⨅ c : errorCoeffBox b, sqNorm (H.mulVec c.1) :=
    Real.iInf_nonneg fun _ ↦ sqNorm_nonneg _
  have h := ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two
    (x := Real.sqrt (⨅ c : errorCoeffBox b, sqNorm (H.mulVec c.1)) / (2 * σ)) (by positivity)
  have hsq : -(Real.sqrt (⨅ c : errorCoeffBox b, sqNorm (H.mulVec c.1)) / (2 * σ)) ^ 2 / 2 =
      -(⨅ c : errorCoeffBox b, sqNorm (H.mulVec c.1)) / (8 * σ ^ 2) := by
    rw [div_pow, Real.sq_sqrt hinf_nonneg]; ring
  rwa [hsq] at h
/-- The channel-averaged exponential error factor $P_b$ associated with error subset $b$. -/
def subsetErrorExp (m n : ℕ) (σ : ℝ) (b : Finset (Fin n)) : ℝ :=
  ∫ H, Real.exp (-(⨅ c : errorCoeffBox b, sqNorm (H.mulVec c.1)) / (8 * σ ^ 2))
    ∂(gaussianChannelMeasure m n)
/-- Defining formula for `subsetErrorExp`. -/
theorem subsetErrorExp_def (m n : ℕ) (σ : ℝ) (b : Finset (Fin n)) : subsetErrorExp m n σ b =
    ∫ H, Real.exp (-(⨅ c : errorCoeffBox b, sqNorm (H.mulVec c.1)) / (8 * σ ^ 2))
      ∂(gaussianChannelMeasure m n) := by rfl
/-- Channel-averaged error probability factor $P_i$ for the canonical prefix subset of size $i$. -/
def averagedErrorProb (m n : ℕ) (σ : ℝ) (i : ℕ) : ℝ := subsetErrorExp m n σ (prefixErrorSet n i)
/-- Defining formula for `averagedErrorProb`. -/
theorem averagedErrorProb_def (m n : ℕ) (σ : ℝ) (i : ℕ) :
    averagedErrorProb m n σ i = subsetErrorExp m n σ (prefixErrorSet n i) := by rfl
/-- Column-permuted matrix $(H_{\cdot, e(j)})_{i, j}$ as a measurable equivalence. -/
private def permColsEquiv (m n : ℕ) (e : Equiv.Perm (Fin n)) :
    Matrix (Fin m) (Fin n) ℝ ≃ᵐ Matrix (Fin m) (Fin n) ℝ where
  toFun H i j := H i (e j)
  invFun H i j := H i (e.symm j)
  left_inv H := by ext i j; simp
  right_inv H := by ext i j; simp
  measurable_toFun := by
    change Measurable fun (H : Matrix (Fin m) (Fin n) ℝ) i j ↦ H i (e j); fun_prop
  measurable_invFun := by
    change Measurable fun (H : Matrix (Fin m) (Fin n) ℝ) i j ↦ H i (e.symm j); fun_prop
/-- Column permutation of a matrix preserves `gaussianChannelMeasure m n`. -/
private lemma measurePreserving_permColsEquiv_gaussianChannelMeasure (m n : ℕ)
    (e : Equiv.Perm (Fin n)) : MeasurePreserving (permColsEquiv m n e)
      (gaussianChannelMeasure m n) (gaussianChannelMeasure m n) := by
  have hrow_eq : (fun (h : Fin n → ℝ) (j : Fin n) ↦ h (e j)) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) e.symm) := by
    ext h j; simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft]
  have hrow : MeasurePreserving (fun (h : Fin n → ℝ) (j : Fin n) ↦ h (e j))
      (gaussianRowMeasure n) (gaussianRowMeasure n) := by
    rw [hrow_eq, gaussianRowMeasure_def]
    exact MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1) e.symm
  refine ⟨(permColsEquiv m n e).measurable, ?_⟩
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin m ↦ gaussianRowMeasure n)
    (f := fun (_ : Fin m) (h : Fin n → ℝ) (j : Fin n) ↦ h (e j))
    (fun _ ↦ hrow.measurable.aemeasurable)
  simp only [hrow.map_eq] at hpi; exact hpi
/-- Under column permutation by `e`, the infimum over `errorCoeffBox b` transforms to `b.map e`. -/
private lemma iInf_errorCoeffBox_map_perm {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (b : Finset (Fin n)) (e : Equiv.Perm (Fin n)) :
    (⨅ c : errorCoeffBox (b.map e.toEmbedding), sqNorm (H.mulVec c.1)) =
      ⨅ c : errorCoeffBox b, sqNorm ((permColsEquiv m n e H).mulVec c.1) := by
  have hto : ∀ c : Fin n → ℝ,
      c ∈ errorCoeffBox (b.map e.toEmbedding) → (fun j ↦ c (e j)) ∈ errorCoeffBox b := fun c hc ↦
    ⟨fun j hj ↦ hc.1 (e j) (Finset.mem_map_of_mem e.toEmbedding hj), fun j hj ↦
      hc.2 (e j) (by rwa [Finset.mem_map_equiv, Equiv.symm_apply_apply])⟩
  have hinv : ∀ c : Fin n → ℝ,
      c ∈ errorCoeffBox b → (fun j ↦ c (e.symm j)) ∈ errorCoeffBox (b.map e.toEmbedding) :=
    fun c hc ↦ ⟨fun j hj ↦ hc.1 (e.symm j) (Finset.mem_map_equiv.mp hj),
      fun j hj ↦ hc.2 (e.symm j) (fun h ↦ hj (Finset.mem_map_equiv.mpr h))⟩
  let eBox : errorCoeffBox (b.map e.toEmbedding) ≃ errorCoeffBox b :=
    { toFun := fun c ↦ ⟨fun j ↦ c.1 (e j), hto c.1 c.2⟩
      invFun := fun c ↦ ⟨fun j ↦ c.1 (e.symm j), hinv c.1 c.2⟩
      left_inv := fun c ↦ Subtype.ext (funext fun j ↦ by simp)
      right_inv := fun c ↦ Subtype.ext (funext fun j ↦ by simp) }
  refine eBox.iInf_congr fun c ↦ ?_
  congr 1; ext i
  simp only [eBox, Equiv.coe_fn_mk, permColsEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
    Matrix.mulVec, dotProduct]
  exact Equiv.sum_comp e (fun j ↦ H i j * c.1 j)
/-- `subsetErrorExp` is invariant under arbitrary permutations of the $n$ transmitter indices. -/
theorem subsetErrorExp_map_perm (m n : ℕ) (σ : ℝ) (b : Finset (Fin n)) (e : Equiv.Perm (Fin n)) :
    subsetErrorExp m n σ (b.map e.toEmbedding) = subsetErrorExp m n σ b := by
  rw [subsetErrorExp_def, subsetErrorExp_def]; simp_rw [iInf_errorCoeffBox_map_perm _ b e]
  exact (measurePreserving_permColsEquiv_gaussianChannelMeasure m n e).integral_comp
    (permColsEquiv m n e).measurableEmbedding
    (fun H : Matrix (Fin m) (Fin n) ℝ ↦
      Real.exp (-(⨅ c : errorCoeffBox b, sqNorm (H.mulVec c.1)) / (8 * σ ^ 2)))
/-- Equal-sized subsets of $\mathrm{Fin}\, n$ are related by a permutation of $\mathrm{Fin}\, n$. -/
private lemma exists_perm_map_eq_of_card_eq {n : ℕ} {b₁ b₂ : Finset (Fin n)}
    (hcard : b₁.card = b₂.card) : ∃ e : Equiv.Perm (Fin n), b₁.map e.toEmbedding = b₂ := by
  let s₁ : Set (Fin n) := (b₁ : Set (Fin n))
  let s₂ : Set (Fin n) := (b₂ : Set (Fin n))
  have hcs : Fintype.card s₁ = Fintype.card s₂ :=
    (Fintype.card_coe b₁).trans (hcard.trans (Fintype.card_coe b₂).symm)
  have hcc : Fintype.card (s₁ᶜ : Set (Fin n)) = Fintype.card (s₂ᶜ : Set (Fin n)) := by
    rw [Fintype.card_compl_set, Fintype.card_compl_set, hcs]
  let e₁ : s₁ ≃ s₂ := Fintype.equivOfCardEq hcs
  let e₂ : (s₁ᶜ : Set (Fin n)) ≃ (s₂ᶜ : Set (Fin n)) := Fintype.equivOfCardEq hcc
  let e : Equiv.Perm (Fin n) :=
    (Equiv.Set.sumCompl s₁).symm.trans ((e₁.sumCongr e₂).trans (Equiv.Set.sumCompl s₂))
  refine ⟨e, ?_⟩
  ext x; simp only [Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hsum : (Equiv.Set.sumCompl s₁).symm a = Sum.inl ⟨a, ha⟩ :=
      Equiv.Set.sumCompl_symm_apply_of_mem ha
    change e a ∈ b₂; dsimp [e]; rw [hsum]; exact (e₁ ⟨a, ha⟩).2
  · intro hx
    let a := e₁.symm ⟨x, hx⟩
    refine ⟨a.1, a.2, ?_⟩
    have hsum : (Equiv.Set.sumCompl s₁).symm a.1 = Sum.inl a :=
      Equiv.Set.sumCompl_symm_apply_of_mem a.2
    dsimp [e]; rw [hsum]; simp [a]
/-- Permutation invariance of the channel-averaged error probability: for $|b| = i$,
`subsetErrorExp m n σ b = averagedErrorProb m n σ i`. -/
theorem subsetErrorExp_eq_averagedErrorProb (m n : ℕ) (σ : ℝ) {b : Finset (Fin n)} {i : ℕ}
    (hb : b.card = i) : subsetErrorExp m n σ b = averagedErrorProb m n σ i := by
  have hi : i ≤ n := hb ▸ (Finset.card_le_univ b).trans_eq (Fintype.card_fin n)
  obtain ⟨e, rfl⟩ := exists_perm_map_eq_of_card_eq ((card_prefixErrorSet hi).trans hb.symm)
  rw [averagedErrorProb_def, subsetErrorExp_map_perm]
/-- Union bound identity: summing $\frac{1}{2} P_b$ over all subsets $b$ of size $i \in [k, n]$
yields $\sum_{i=k}^n \binom{n}{i} \frac{1}{2} P_i$. -/
theorem sum_powersetCard_subsetErrorExp_eq (m n k : ℕ) (σ : ℝ) :
    ∑ i ∈ Finset.Icc k n, ∑ b ∈ Finset.powersetCard i (Finset.univ : Finset (Fin n)),
        (1 / 2 : ℝ) * subsetErrorExp m n σ b =
      ∑ i ∈ Finset.Icc k n, (n.choose i : ℝ) * (1 / 2 : ℝ) * averagedErrorProb m n σ i := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner : ∑ b ∈ Finset.powersetCard i (Finset.univ : Finset (Fin n)),
        (1 / 2 : ℝ) * subsetErrorExp m n σ b =
      ∑ _b ∈ Finset.powersetCard i (Finset.univ : Finset (Fin n)),
        (1 / 2 : ℝ) * averagedErrorProb m n σ i :=
    Finset.sum_congr rfl fun b hb ↦ by
      rw [subsetErrorExp_eq_averagedErrorProb m n σ (Finset.mem_powersetCard.mp hb).2]
  rw [hinner, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_assoc]
/-- Algebraic decomposition $k'(1 - P_e^{k'}) + P_e^{k'} = k' + (1 - k') P_e^{k'}$. -/
theorem perUserError_eq_add_one_sub_mul (k' p : ℝ) :
    k' * (1 - p) + p = k' + (1 - k') * p := by ring
/-- Per-transmitter symbol error probability bound $k'(1 - p) + p \le k' + p$. -/
theorem perUserError_convex_comb_le {k' p : ℝ} (hk' : 0 ≤ k') (hp : 0 ≤ p) :
    k' * (1 - p) + p ≤ k' + p := by nlinarith
/-- Expected total symbol error bound over $t$ independent transmissions. -/
theorem expectedErrors_le_of_tail_bound {n t k' p ε₁ : ℝ} (hn : 0 ≤ n) (ht : 0 ≤ t)
    (hk'0 : 0 ≤ k') (hp0 : 0 ≤ p) (hk' : k' ≤ ε₁ / 2) (hp : p ≤ ε₁ / 2) :
    n * k' * t + n * (1 - k') * p * t ≤ n * ε₁ * t := by
  have h1 : k' + (1 - k') * p ≤ ε₁ := by nlinarith
  have h2 : n * k' * t + n * (1 - k') * p * t = n * (k' + (1 - k') * p) * t := by ring
  rw [h2]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hn) ht

/-! ### Shared Analytic Helpers: Tail-to-Laplace Inequality and Binary Entropy Bounds -/

/-- Tail-to-Laplace inequality: for $X \ge 0$ and $d_0 \ge 0$,
$\mathbb{E}[\exp(-X)] \le \mu(X < d_0) + (1 - \mu(X < d_0)) \exp(-d_0)$. -/
theorem integral_exp_neg_le_measureReal_add_mul_exp_neg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX_meas : Measurable X)
    (hX_nonneg : ∀ ω, 0 ≤ X ω) {d0 : ℝ} (_hd0 : 0 ≤ d0) :
    ∫ ω, Real.exp (-X ω) ∂μ ≤
      μ.real {ω | X ω < d0} + (1 - μ.real {ω | X ω < d0}) * Real.exp (-d0) := by
  let S : Set Ω := {ω | X ω < d0}
  have hS : MeasurableSet S := measurableSet_lt hX_meas measurable_const
  let g : Ω → ℝ := (fun _ ↦ Real.exp (-d0)) + S.indicator (fun _ ↦ 1 - Real.exp (-d0))
  have hle : ∀ ω, Real.exp (-X ω) ≤ g ω := fun ω ↦ by
    by_cases hω : ω ∈ S
    · have hexp1 : Real.exp (-X ω) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hX_nonneg ω])
      simp only [g, Pi.add_apply, Set.indicator_of_mem hω]; linarith
    · have hge : d0 ≤ X ω := not_lt.mp hω
      have hexp2 : Real.exp (-X ω) ≤ Real.exp (-d0) := Real.exp_le_exp.mpr (by linarith)
      simp only [g, Pi.add_apply, Set.indicator_of_notMem hω, add_zero]; exact hexp2
  have hint_exp : Integrable (fun ω ↦ Real.exp (-X ω)) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) (ae_of_all μ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]; linarith [hX_nonneg ω]
  have hint_c : Integrable (fun _ : Ω ↦ Real.exp (-d0)) μ := integrable_const _
  have hint_S : Integrable (S.indicator (fun _ ↦ 1 - Real.exp (-d0))) μ :=
    (integrable_const (1 - Real.exp (-d0))).indicator hS
  calc
    ∫ ω, Real.exp (-X ω) ∂μ ≤ ∫ ω, g ω ∂μ := integral_mono hint_exp (hint_c.add hint_S) hle
    _ = (∫ _ω, Real.exp (-d0) ∂μ) + ∫ ω, S.indicator (fun _ ↦ 1 - Real.exp (-d0)) ω ∂μ :=
      integral_add hint_c hint_S
    _ = μ.real S + (1 - μ.real S) * Real.exp (-d0) := by
      rw [integral_const, integral_indicator_const _ hS, probReal_univ, smul_eq_mul, smul_eq_mul]
      ring
/-- Tail-to-Laplace corollary: if $X \ge 0$, $d_0 \ge 0$, and $\mu(X < d_0) \le \exp(-d_0)$, then
$\mathbb{E}[\exp(-X)] \le 2 \exp(-d_0)$. -/
theorem integral_exp_neg_le_two_mul_exp_neg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX_meas : Measurable X)
    (hX_nonneg : ∀ ω, 0 ≤ X ω) {d0 : ℝ} (hd0 : 0 ≤ d0)
    (htail : μ.real {ω | X ω < d0} ≤ Real.exp (-d0)) :
    ∫ ω, Real.exp (-X ω) ∂μ ≤ 2 * Real.exp (-d0) := by
  have h1 := integral_exp_neg_le_measureReal_add_mul_exp_neg μ hX_meas hX_nonneg hd0
  have hexp_le : Real.exp (-d0) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hexp_pos : 0 ≤ Real.exp (-d0) := (Real.exp_pos _).le
  have hprob : 0 ≤ μ.real {ω | X ω < d0} := measureReal_nonneg
  nlinarith
/-- The binary Shannon entropy function $H_2(x) = -x \log_2 x - (1 - x) \log_2 (1 - x)$. -/
def binaryEntropy (x : ℝ) : ℝ := Real.binEntropy x / Real.log 2
/-- Defining formula for `binaryEntropy`. -/
theorem binaryEntropy_def (x : ℝ) : binaryEntropy x = Real.binEntropy x / Real.log 2 := by rfl
/-- Base-$2$ logarithmic formula $H_2(x) = -x \log_2 x - (1 - x) \log_2 (1 - x)$. -/
theorem binaryEntropy_eq_neg_mul_logb (x : ℝ) :
    binaryEntropy x = -x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x) := by
  rw [binaryEntropy_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog_def, Real.logb]; ring
/-- At $x = 0$, the binary entropy vanishes: $H_2(0) = 0$. -/
@[simp] theorem binaryEntropy_zero : binaryEntropy 0 = 0 := by simp [binaryEntropy_def]
/-- At $x = 1$, the binary entropy vanishes: $H_2(1) = 0$. -/
@[simp] theorem binaryEntropy_one : binaryEntropy 1 = 0 := by simp [binaryEntropy_def]
/-- For $x \in [0, 1]$, $0 \le H_2(x)$. -/
theorem binaryEntropy_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ binaryEntropy x :=
  div_nonneg (Real.binEntropy_nonneg hx0 hx1) (Real.log_pos one_lt_two).le
/-- For $x \in [0, 1]$, $H_2(x) \le 1$. -/
theorem binaryEntropy_le_one {x : ℝ} (_hx0 : 0 ≤ x) (_hx1 : x ≤ 1) : binaryEntropy x ≤ 1 :=
  (div_le_one (Real.log_pos one_lt_two)).mpr Real.binEntropy_le_log_two
/-- The binary entropy function $H_2 : \mathbb{R} \to \mathbb{R}$ is continuous everywhere. -/
@[fun_prop] theorem continuous_binaryEntropy : Continuous binaryEntropy :=
  Real.binEntropy_continuous.div_const _
/-- Binary entropy binomial bound $\binom{n}{i} \le 2^{n H_2(i / n)}$ ($1 \le n$, $i \le n$). -/
theorem choose_le_two_rpow_binaryEntropy {n i : ℕ} (hn : 1 ≤ n) (hi : i ≤ n) :
    (n.choose i : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * binaryEntropy ((i : ℝ) / n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp
  rcases eq_or_lt_of_le hi with h_eq | hin
  · subst h_eq; simp [div_self hn0.ne']
  set p : ℝ := (i : ℝ) / n
  have hp0 : 0 < p := div_pos (by exact_mod_cast hi0) hn0
  have hp1 : 0 < 1 - p := by rw [sub_pos, div_lt_one hn0]; exact_mod_cast hin
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hweight : (2 : ℝ) ^ ((n : ℝ) * binaryEntropy p) * (p ^ i * (1 - p) ^ (n - i)) = 1 := by
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr zero_lt_one)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow zero_lt_two, Real.log_mul
      (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_one,
      Nat.cast_sub hi, binaryEntropy_eq_neg_mul_logb]
    simp only [Real.logb]; dsimp [p]; field_simp [hlog2, hn0.ne']; ring
  have hsum : ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (p ^ j * (1 - p) ^ (n - j)) = 1 := by
    have h := add_pow p (1 - p) n; rw [add_sub_cancel, one_pow] at h
    exact (Finset.sum_congr rfl fun j _ ↦ by ring).trans h.symm
  have hbin : (n.choose i : ℝ) * (p ^ i * (1 - p) ^ (n - i)) ≤ 1 :=
    (Finset.single_le_sum (f := fun j ↦ (n.choose j : ℝ) * (p ^ j * (1 - p) ^ (n - j)))
      (fun j _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans_eq hsum
  have hle := mul_le_mul_of_nonneg_left hbin (by positivity : 0 ≤
    (2 : ℝ) ^ ((n : ℝ) * binaryEntropy p))
  rw [mul_one] at hle
  calc (n.choose i : ℝ) = (n.choose i : ℝ) * ((2 : ℝ) ^ ((n : ℝ) * binaryEntropy p) *
        (p ^ i * (1 - p) ^ (n - i))) := by rw [hweight, mul_one]
    _ = (2 : ℝ) ^ ((n : ℝ) * binaryEntropy p) * ((n.choose i : ℝ) * (p ^ i * (1 - p) ^ (n -
      i))) := by ring
    _ ≤ (2 : ℝ) ^ ((n : ℝ) * binaryEntropy p) := hle

/-! ### Section III, Theorem 1: Exponential Error Decay Under ML Decoding -/

/-- Exact channel-averaged pairwise Chernoff error bound between two BPSK codewords $x, x_0$. -/
theorem integral_exp_neg_sqNorm_mulVec_sub_bpsk {m n : ℕ} {x x0 : Fin n → ℝ}
    (hx : x ∈ bpskSet n) (hx0 : x0 ∈ bpskSet n) {σ : ℝ} (hσ : 0 < σ) :
    (1 / 2 : ℝ) * ∫ H : Matrix (Fin m) (Fin n) ℝ,
        Real.exp (-sqNorm (H.mulVec (x - x0)) / (8 * σ ^ 2)) ∂(gaussianChannelMeasure m n) =
      (1 / 2 : ℝ) * (1 + (numSymbolErrors x x0 : ℝ) / σ ^ 2) ^ (-(m : ℝ) / 2) := by
  have hrew : (fun H : Matrix (Fin m) (Fin n) ℝ ↦
      Real.exp (-sqNorm (H.mulVec (x - x0)) / (8 * σ ^ 2))) =
      fun H : Matrix (Fin m) (Fin n) ℝ ↦
        Real.exp (-(1 / (8 * σ ^ 2)) * sqNorm (H.mulVec (x - x0))) := by ext H; ring_nf
  rw [hrew,
    integral_exp_neg_mul_sqNorm_mulVec_gaussianChannelMeasure m n (x - x0) (by positivity)]
  have hdist := sqNorm_sub_eq_four_mul_numSymbolErrors hx hx0
  rw [sqNorm_def] at hdist; rw [hdist]; congr 2; field_simp [hσ.ne']; ring
/-- Channel-averaged ML union bound over all $2^n - 1$ alternative BPSK codewords. -/
def mlUnionBound (m n : ℕ) (σ : ℝ) : ℝ := ∑ i ∈ Finset.Icc 1 n,
  (n.choose i : ℝ) * (1 / 2 : ℝ) * (1 + (i : ℝ) / σ ^ 2) ^ (-(m : ℝ) / 2)
/-- Defining formula for `mlUnionBound`. -/
theorem mlUnionBound_def (m n : ℕ) (σ : ℝ) : mlUnionBound m n σ = ∑ i ∈ Finset.Icc 1 n,
    (n.choose i : ℝ) * (1 / 2 : ℝ) * (1 + (i : ℝ) / σ ^ 2) ^ (-(m : ℝ) / 2) := by rfl
/-- The ML union bound is always nonnegative. -/
theorem mlUnionBound_nonneg (m n : ℕ) (σ : ℝ) : 0 ≤ mlUnionBound m n σ :=
  Finset.sum_nonneg fun _ _ ↦ by positivity
/-- For any $c > 0$, $(n : \mathbb{R}) \le 2^{c n}$ for all sufficiently large $n$. -/
private lemma exists_natCast_le_two_rpow_mul {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ n ≥ N, (n : ℝ) ≤ (2 : ℝ) ^ (c * (n : ℝ)) := by
  let a : ℝ := c * Real.log 2
  have ha : 0 < a := mul_pos hc (Real.log_pos one_lt_two)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / a ^ 2)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have ha2 : 2 ≤ a ^ 2 * (n : ℝ) := by
    linarith [((div_lt_iff₀ (sq_pos_of_pos ha)).mp (hN.trans_le hNn)).le]
  rw [Real.rpow_def_of_pos zero_lt_two]
  have hquad := Real.quadratic_le_exp_of_nonneg (x := Real.log 2 * (c * (n : ℝ))) (by positivity)
  have hsq : (n : ℝ) ≤ (Real.log 2 * (c * (n : ℝ))) ^ 2 / 2 := by
    have heq : (Real.log 2 * (c * (n : ℝ))) ^ 2 / 2 = (a ^ 2 * (n : ℝ) / 2) * (n : ℝ) := by
      dsimp [a]; ring
    rw [heq]; nlinarith
  have hpos : 0 ≤ 1 + Real.log 2 * (c * (n : ℝ)) := by positivity
  linarith
/-- Exponential block error decay under ML decoding in the SIMO MAC when $m \ge \alpha n$
($\alpha > 0$, $\sigma > 0$). -/
theorem exists_mlUnionBound_le_two_rpow_neg {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    ∃ d > 0, ∃ n0 : ℕ, ∀ n ≥ n0, ∀ m : ℕ, α * (n : ℝ) ≤ (m : ℝ) →
      mlUnionBound m n σ ≤ (2 : ℝ) ^ (-d * (n : ℝ)) := by
  have hbase1 : 1 < 1 + 1 / σ ^ 2 := lt_add_of_pos_right 1 (by positivity)
  let c0 : ℝ := (α / 2) * Real.logb 2 (1 + 1 / σ ^ 2)
  have hc0 : 0 < c0 := mul_pos (half_pos hα) (Real.logb_pos one_lt_two hbase1)
  obtain ⟨δ0, hδ0, hball⟩ :=
    Metric.continuousAt_iff.mp continuous_binaryEntropy.continuousAt (c0 / 2) (half_pos hc0)
  let δ : ℝ := min (δ0 / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ0) one_half_pos
  have hH_le : ∀ x ∈ Set.Icc (0 : ℝ) δ, binaryEntropy x ≤ c0 / 2 := fun x hx ↦ by
    have hdist : dist x 0 < δ0 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
      exact hx.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ0))
    have hb := hball hdist; rw [binaryEntropy_zero, Real.dist_eq, sub_zero] at hb
    exact (le_abs_self _).trans hb.le
  let B : ℝ := (2 : ℝ) ^ ((2 + c0) / α)
  obtain ⟨N1, hN1⟩ := exists_nat_gt (B * σ ^ 2 / δ)
  obtain ⟨N2, hN2⟩ := exists_natCast_le_two_rpow_mul (c := c0 / 4) (by linarith)
  refine ⟨c0 / 4, by linarith, max (max N1 N2) 1, fun n hn m hm ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hnN1 : N1 ≤ n := ((le_max_left N1 N2).trans (le_max_left _ 1)).trans hn
  have hnN2 : N2 ≤ n := ((le_max_right N1 N2).trans (le_max_left _ 1)).trans hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hm_nonpos : -(m : ℝ) / 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg m)) zero_le_two
  have hterm : ∀ i ∈ Finset.Icc 1 n,
      (n.choose i : ℝ) * (1 / 2 : ℝ) * (1 + (i : ℝ) / σ ^ 2) ^ (-(m : ℝ) / 2) ≤
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-(c0 / 2) * (n : ℝ)) := fun i hi ↦ by
    rw [Finset.mem_Icc] at hi
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi.1
    have hin : (i : ℝ) ≤ n := by exact_mod_cast hi.2
    by_cases hlow : (i : ℝ) ≤ δ * (n : ℝ)
    · have hH : (n : ℝ) * binaryEntropy ((i : ℝ) / n) ≤ (c0 / 2) * (n : ℝ) := by
        nlinarith [hH_le _ ⟨by positivity, (div_le_iff₀ hn_pos).mpr hlow⟩]
      have hch' : (n.choose i : ℝ) ≤ (2 : ℝ) ^ ((c0 / 2) * (n : ℝ)) :=
        (choose_le_two_rpow_binaryEntropy hn1 hi.2).trans
          (Real.rpow_le_rpow_of_exponent_le one_le_two hH)
      have hpow : (1 + (i : ℝ) / σ ^ 2) ^ (-(m : ℝ) / 2) ≤ (2 : ℝ) ^ (-c0 * (n : ℝ)) := by
        refine ((Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) hm_nonpos).trans
          (Real.rpow_le_rpow_of_exponent_le hbase1.le
            (by linarith : -(m : ℝ) / 2 ≤ -α * (n : ℝ) / 2))).trans_eq ?_
        rw [← Real.rpow_logb zero_lt_two one_lt_two.ne' (by positivity : 0 < 1 + 1 / σ ^ 2),
          ← Real.rpow_mul zero_le_two]
        congr 1; dsimp [c0]; ring
      calc
        (n.choose i : ℝ) * (1 / 2 : ℝ) * (1 + (i : ℝ) / σ ^ 2) ^ (-(m : ℝ) / 2)
          ≤ (2 : ℝ) ^ ((c0 / 2) * (n : ℝ)) * (1 / 2 : ℝ) *
              (2 : ℝ) ^ (-c0 * (n : ℝ)) := by gcongr
        _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ ((c0 / 2) * (n : ℝ)) *
              (2 : ℝ) ^ (-c0 * (n : ℝ))) := by ring
        _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(c0 / 2) * (n : ℝ)) := by
            rw [← Real.rpow_add zero_lt_two]; ring_nf
    · push Not at hlow
      have hch : (n.choose i : ℝ) ≤ (2 : ℝ) ^ (n : ℝ) :=
        (choose_le_two_rpow_binaryEntropy hn1 hi.2).trans
          (Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_of_le_one_right hn_pos.le
            (binaryEntropy_le_one (by positivity) ((div_le_one hn_pos).mpr hin))))
      have hB_le : B ≤ 1 + (i : ℝ) / σ ^ 2 := by
        have h1 : B * σ ^ 2 < (n : ℝ) * δ :=
          (div_lt_iff₀ hδ_pos).mp (hN1.trans_le (by exact_mod_cast hnN1))
        have h2 : B < (i : ℝ) / σ ^ 2 := (lt_div_iff₀ (by positivity)).mpr (by linarith)
        linarith
      have hpow : (1 + (i : ℝ) / σ ^ 2) ^ (-(m : ℝ) / 2) ≤
          (2 : ℝ) ^ (-(1 + c0 / 2) * (n : ℝ)) := by
        refine ((Real.rpow_le_rpow_of_nonpos (by positivity) hB_le hm_nonpos).trans
          (Real.rpow_le_rpow_of_exponent_le (Real.one_le_rpow one_le_two (by positivity))
            (by linarith : -(m : ℝ) / 2 ≤ -α * (n : ℝ) / 2))).trans_eq ?_
        dsimp [B]; rw [← Real.rpow_mul zero_le_two]; congr 1; field_simp [hα.ne']
      calc
        (n.choose i : ℝ) * (1 / 2 : ℝ) * (1 + (i : ℝ) / σ ^ 2) ^ (-(m : ℝ) / 2)
          ≤ (2 : ℝ) ^ (n : ℝ) * (1 / 2 : ℝ) *
              (2 : ℝ) ^ (-(1 + c0 / 2) * (n : ℝ)) := by gcongr
        _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ (n : ℝ) *
              (2 : ℝ) ^ (-(1 + c0 / 2) * (n : ℝ))) := by ring
        _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(c0 / 2) * (n : ℝ)) := by
            rw [← Real.rpow_add zero_lt_two]; ring_nf
  calc
    mlUnionBound m n σ
      ≤ ∑ _i ∈ Finset.Icc 1 n, (1 / 2 : ℝ) * (2 : ℝ) ^ (-(c0 / 2) * (n : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (n : ℝ) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(c0 / 2) * (n : ℝ))) := by simp [Nat.card_Icc]
    _ ≤ (n : ℝ) * (2 : ℝ) ^ (-(c0 / 2) * (n : ℝ)) := by
        have : 0 ≤ (n : ℝ) * (2 : ℝ) ^ (-(c0 / 2) * (n : ℝ)) := by positivity
        linarith
    _ ≤ (2 : ℝ) ^ ((c0 / 4) * (n : ℝ)) * (2 : ℝ) ^ (-(c0 / 2) * (n : ℝ)) := by
        gcongr; exact hN2 n hnN2
    _ = (2 : ℝ) ^ (-(c0 / 4) * (n : ℝ)) := by rw [← Real.rpow_add zero_lt_two]; ring_nf

end Papers.arxiv_1404_2352
end
