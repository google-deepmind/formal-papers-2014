module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anhui Gu, "Random Attractors of Stochastic
   Lattice Dynamical Systems Driven by Fractional Brownian Motions and its Erratum",
   arXiv:1408.6128 (v2), https://arxiv.org/abs/1408.6128, DOI:
   https://doi.org/10.1142/S0218127413500417. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Lattice Operators and Dissipative Nemytskii Nonlinearities on `ℓ²(ℤ, ℝ)`

This module formalizes Hilbert-space operators and nonlinear hypotheses from Section 3 of
Gu (2013/2014) (`arXiv:1408.6128v2`, lines 336–378) on `ℓ²(ℤ, ℝ) := lp (fun _ : ℤ ↦ ℝ) 2`:

1. Canonical orthonormal basis vectors `basisVec i = lp.single 2 i 1` (`e^i`) and isometric
   lattice shift operators `shiftCLM k`.
2. Bounded linear operators `opB`, `opBStar`, `opA : L2Z →L[ℝ] L2Z` defined by
   `(B x)_i = x_{i+1} - x_i`, `(B^* x)_i = x_{i-1} - x_i`, and
   `(A x)_i = -x_{i-1} + 2 x_i - x_{i+1}`, together with `A = B ∘ B^* = B^* ∘ B`,
   `⟪B^* x, y⟫ = ⟪x, B y⟫`, `0 ≤ ⟪A x, x⟫`, and `‖A x‖ ≤ 4 ‖x‖`.
3. Nemytskii operator `nemytskii` and the paper's one-sided dissipative Lipschitz (Eq. (7)) and
   polynomial Fréchet-growth (Eq. (8)) structure `IsDissipativeNonlinearity`, plus local
   Lipschitz continuity on closed balls and a concrete nonlinear cubic witness
   `cubicDissipativeNonlinearity` (`x ↦ -x - x³`).

## Main declarations

* `Papers.«arxiv-1408.6128».L2Z`: canonical Hilbert sequence space `lp (fun _ : ℤ ↦ ℝ) 2`.
* `Papers.«arxiv-1408.6128».basisVec`: canonical basis vector `e^i`.
* `Papers.«arxiv-1408.6128».shiftCLM`,
  `Papers.«arxiv-1408.6128».opB`,
  `Papers.«arxiv-1408.6128».opBStar`,
  `Papers.«arxiv-1408.6128».opA`: shift and discrete Laplacian operators on `L2Z` with their
  factorization, adjoint, positivity, and norm-bound identities.
* `Papers.«arxiv-1408.6128».nemytskii`,
  `Papers.«arxiv-1408.6128».IsDissipativeNonlinearity`,
  `Papers.«arxiv-1408.6128».cubicDissipativeNonlinearity`,
  `Papers.«arxiv-1408.6128».isDissipativeNonlinearity_cubic`: Nemytskii operator, Eqs. (7)–(8)
  assumptions, local Lipschitz regularity on closed balls, and nonlinear witness.

## Source correspondence

* Section 3 (`fBm_RA12.tex`, lines 336–378): `L2Z`, `basisVec`, `opB`, `opBStar`, `opA`,
  `nemytskii`, `IsDissipativeNonlinearity`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1408_6128

open Filter Metric Real Set
open scoped NNReal RealInnerProductSpace Topology

/-- The canonical real Hilbert space `ℓ²(ℤ, ℝ)` of square-summable bi-infinite real sequences. -/
abbrev L2Z : Type := lp (fun _ : ℤ ↦ ℝ) 2

lemma two_toReal : (2 : ENNReal).toReal = 2 := by norm_num

lemma norm_sq_eq_tsum_L2Z (x : L2Z) : ‖x‖ ^ 2 = ∑' i : ℤ, (x i) ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
  simpa [two_toReal, Real.norm_eq_abs, sq_abs] using h

lemma norm_apply_le_norm_L2Z (x : L2Z) (i : ℤ) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (p := 2) (by norm_num) x i

lemma sq_apply_le_norm_sq_L2Z (x : L2Z) (i : ℤ) : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
  simpa [sq_abs] using sq_le_sq' (neg_le_of_abs_le (norm_apply_le_norm_L2Z x i))
    (le_of_abs_le (norm_apply_le_norm_L2Z x i))

/-! ### Canonical basis vectors and lattice shift operators -/

/-- Canonical basis vector `e^i ∈ ℓ²(ℤ, ℝ)` having `1` at index `i` and `0` elsewhere. -/
noncomputable def basisVec (i : ℤ) : L2Z := lp.single 2 i (1 : ℝ)

lemma basisVec_def (i : ℤ) : basisVec i = lp.single 2 i (1 : ℝ) := rfl

@[simp]
lemma basisVec_apply (i j : ℤ) : (basisVec i) j = if j = i then (1 : ℝ) else 0 := by
  simp [basisVec, Pi.single_apply]

@[simp]
lemma norm_basisVec (i : ℤ) : ‖basisVec i‖ = 1 := by
  simp [basisVec, lp.norm_single]

@[simp]
lemma inner_basisVec_left (i : ℤ) (x : L2Z) : ⟪basisVec i, x⟫ = x i := by
  simpa [basisVec] using lp.inner_single_left (𝕜 := ℝ) i (1 : ℝ) x

@[simp]
lemma inner_basisVec_right (x : L2Z) (i : ℤ) : ⟪x, basisVec i⟫ = x i := by
  simpa [basisVec] using lp.inner_single_right (𝕜 := ℝ) i (1 : ℝ) x

lemma shift_memℓp (k : ℤ) (x : L2Z) : Memℓp (fun i : ℤ ↦ x (i + k)) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have hs := (lp.memℓp x).summable (by norm_num : 0 < (2 : ENNReal).toReal)
  simpa [two_toReal, Function.comp_def] using (Equiv.addRight k).summable_iff.mpr hs

/-- Lattice shift operator `x ↦ (i ↦ x (i + k))` as a continuous linear map on `ℓ²(ℤ, ℝ)`. -/
noncomputable def shiftCLM (k : ℤ) : L2Z →L[ℝ] L2Z := by
  let lm : L2Z →ₗ[ℝ] L2Z :=
    { toFun := fun x ↦ ⟨fun i ↦ x (i + k), shift_memℓp k x⟩
      map_add' := fun x y ↦ by ext i; rfl
      map_smul' := fun c x ↦ by ext i; rfl }
  refine LinearMap.mkContinuous lm 1 fun x ↦ ?_
  rw [one_mul]
  have hsq : ‖lm x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_eq_tsum_L2Z, norm_sq_eq_tsum_L2Z]
    exact (Equiv.addRight k).tsum_eq fun i ↦ (x i) ^ 2
  nlinarith [norm_nonneg (lm x), norm_nonneg x]

@[simp]
lemma shiftCLM_apply (k : ℤ) (x : L2Z) (i : ℤ) : (shiftCLM k x) i = x (i + k) :=
  rfl

lemma norm_shiftCLM (k : ℤ) (x : L2Z) : ‖shiftCLM k x‖ = ‖x‖ := by
  have hsq : ‖shiftCLM k x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_eq_tsum_L2Z, norm_sq_eq_tsum_L2Z]
    simp_rw [shiftCLM_apply]
    exact (Equiv.addRight k).tsum_eq fun i ↦ (x i) ^ 2
  nlinarith [norm_nonneg (shiftCLM k x), norm_nonneg x]

@[simp]
lemma shiftCLM_zero : shiftCLM 0 = ContinuousLinearMap.id ℝ L2Z := by
  ext x i
  simp

@[simp]
lemma shiftCLM_comp (k₁ k₂ : ℤ) :
    (shiftCLM k₁).comp (shiftCLM k₂) = shiftCLM (k₁ + k₂) := by
  ext x i
  simp [add_assoc, add_comm k₁ k₂]

lemma inner_shiftCLM (k : ℤ) (x y : L2Z) : ⟪shiftCLM k x, y⟫ = ⟪x, shiftCLM (-k) y⟫ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  simp_rw [RCLike.inner_apply, conj_trivial, shiftCLM_apply]
  have h := (Equiv.addRight (-k)).tsum_eq fun i : ℤ ↦ y i * x (i + k)
  refine h.symm.trans (tsum_congr fun j ↦ ?_)
  have heq : (Equiv.addRight (-k)) j = j + -k := rfl
  have hid : j + -k + k = j := by ring
  rw [heq, hid]

/-! ### Discrete difference operators `B`, `B^*`, and Laplacian `A` -/

/-- Forward finite-difference operator `(B x)_i = x_{i+1} - x_i` on `ℓ²(ℤ, ℝ)`. -/
noncomputable def opB : L2Z →L[ℝ] L2Z :=
  shiftCLM 1 - ContinuousLinearMap.id ℝ L2Z

/-- Backward finite-difference operator `(B^* x)_i = x_{i-1} - x_i` on `ℓ²(ℤ, ℝ)`. -/
noncomputable def opBStar : L2Z →L[ℝ] L2Z :=
  shiftCLM (-1) - ContinuousLinearMap.id ℝ L2Z

/-- Discrete negative 1D Laplacian `(A x)_i = -x_{i-1} + 2 x_i - x_{i+1}` on `ℓ²(ℤ, ℝ)`. -/
noncomputable def opA : L2Z →L[ℝ] L2Z :=
  (2 : ℝ) • ContinuousLinearMap.id ℝ L2Z - shiftCLM (-1) - shiftCLM 1

@[simp]
lemma opB_apply (x : L2Z) (i : ℤ) : (opB x) i = x (i + 1) - x i := by
  simp [opB]

@[simp]
lemma opBStar_apply (x : L2Z) (i : ℤ) : (opBStar x) i = x (i - 1) - x i := by
  simp [opBStar, sub_eq_add_neg]

@[simp]
lemma opA_apply (x : L2Z) (i : ℤ) : (opA x) i = -x (i - 1) + 2 * x i - x (i + 1) := by
  simp only [opA, sub_apply, smul_apply, ContinuousLinearMap.id_apply, lp.coeFn_sub,
    lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, shiftCLM_apply, ← sub_eq_add_neg]
  ring

/-- Factorization of the discrete negative Laplacian as `B ∘ B^*`. -/
theorem opB_comp_opBStar : opB.comp opBStar = opA := by
  ext x i
  simp [sub_eq_add_neg, add_assoc]
  ring

/-- Factorization of the discrete negative Laplacian as `B^* ∘ B`. -/
theorem opBStar_comp_opB : opBStar.comp opB = opA := by
  ext x i
  simp [sub_eq_add_neg, add_assoc]
  ring

/-- Adjoint relation `⟪B^* x, y⟫ = ⟪x, B y⟫` on `ℓ²(ℤ, ℝ)`. -/
theorem inner_opBStar (x y : L2Z) : ⟪opBStar x, y⟫ = ⟪x, opB y⟫ := by
  simp only [opBStar, opB, sub_apply, ContinuousLinearMap.id_apply,
    inner_sub_left, inner_sub_right, inner_shiftCLM (-1) x y, neg_neg]

/-- Dirichlet energy identity `⟪A x, x⟫ = ‖B x‖²` on `ℓ²(ℤ, ℝ)`. -/
theorem inner_opA_eq_norm_opB_sq (x : L2Z) : ⟪opA x, x⟫ = ‖opB x‖ ^ 2 := by
  have hcomp : opA x = opBStar (opB x) := by
    simpa [opBStar_comp_opB] using ContinuousLinearMap.comp_apply opBStar opB x
  rw [hcomp, inner_opBStar, real_inner_self_eq_norm_sq]

/-- Positivity of the discrete Laplacian inner product `0 ≤ ⟪A x, x⟫`. -/
theorem inner_opA_self_nonneg (x : L2Z) : 0 ≤ ⟪opA x, x⟫ := by
  rw [inner_opA_eq_norm_opB_sq]
  exact sq_nonneg _

/-- Symmetry of the discrete Laplacian operator `⟪A x, y⟫ = ⟪x, A y⟫`. -/
theorem inner_opA_symm (x y : L2Z) : ⟪opA x, y⟫ = ⟪x, opA y⟫ := by
  have h1 : opA x = opBStar (opB x) := by
    simpa [opBStar_comp_opB] using ContinuousLinearMap.comp_apply opBStar opB x
  have h2 : opA y = opBStar (opB y) := by
    simpa [opBStar_comp_opB] using ContinuousLinearMap.comp_apply opBStar opB y
  calc
    ⟪opA x, y⟫ = ⟪opBStar (opB x), y⟫ := by rw [h1]
    _ = ⟪opB x, opB y⟫ := inner_opBStar _ _
    _ = ⟪opB y, opB x⟫ := real_inner_comm _ _
    _ = ⟪opBStar (opB y), x⟫ := (inner_opBStar _ _).symm
    _ = ⟪opA y, x⟫ := by rw [← h2]
    _ = ⟪x, opA y⟫ := real_inner_comm _ _

/-- Pointwise norm bound `‖A x‖ ≤ 4 ‖x‖` on `ℓ²(ℤ, ℝ)`. -/
theorem norm_opA_le (x : L2Z) : ‖opA x‖ ≤ 4 * ‖x‖ := by
  calc
    ‖opA x‖ = ‖(2 : ℝ) • x - shiftCLM (-1) x - shiftCLM 1 x‖ := rfl
    _ ≤ ‖(2 : ℝ) • x - shiftCLM (-1) x‖ + ‖shiftCLM 1 x‖ := norm_sub_le _ _
    _ ≤ (‖(2 : ℝ) • x‖ + ‖shiftCLM (-1) x‖) + ‖shiftCLM 1 x‖ := by
        gcongr; exact norm_sub_le _ _
    _ = 4 * ‖x‖ := by
        rw [norm_smul, Real.norm_ofNat, norm_shiftCLM, norm_shiftCLM]; ring

/-- Operator norm bound `‖opA‖ ≤ 4`. -/
theorem norm_opA_opNorm_le : ‖opA‖ ≤ 4 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) norm_opA_le

/-! ### Nemytskii operator and dissipative nonlinearity assumptions -/

/-- The **Nemytskii operator** associated to coordinate nonlinearities `f : ℤ → ℝ → ℝ`, returning
the `ℓ²(ℤ, ℝ)` element `(f_i(x_i))_{i ∈ ℤ}` when square-summable (totalized to `0` otherwise). -/
noncomputable def nemytskii (f : ℤ → ℝ → ℝ) (x : L2Z) : L2Z := by
  classical
  exact if h : Memℓp (fun i : ℤ ↦ f i (x i)) 2 then ⟨fun i ↦ f i (x i), h⟩ else 0

lemma nemytskii_apply {f : ℤ → ℝ → ℝ} {x : L2Z} (hx : Memℓp (fun i : ℤ ↦ f i (x i)) 2) (i : ℤ) :
    (nemytskii f x) i = f i (x i) := by
  classical
  simp [nemytskii, hx]

/-- Structural assumptions on the coordinate nonlinearity `f : ℤ → ℝ → ℝ`: each `f_i` is `C¹`,
the induced Nemytskii operator maps `ℓ²` into `ℓ²`, satisfies the one-sided dissipative Lipschitz
condition with constant `L > 0`, is Fréchet differentiable on `ℓ²`, and satisfies the polynomial
growth bound with `p ≥ 1` and `K > 0`. -/
structure IsDissipativeNonlinearity (f : ℤ → ℝ → ℝ) (L K p : ℝ) : Prop where
  /-- Dissipativity constant `L > 0`. -/
  pos_L : 0 < L
  /-- Growth constant `K > 0`. -/
  pos_K : 0 < K
  /-- Growth exponent `p ≥ 1`. -/
  one_le_p : 1 ≤ p
  /-- Coordinatewise continuous differentiability: `f_i ∈ C¹(ℝ, ℝ)`. -/
  contDiff_coord : ∀ i : ℤ, ContDiff ℝ 1 (f i)
  /-- `f(x) ∈ ℓ²(ℤ, ℝ)` for every `x ∈ ℓ²(ℤ, ℝ)`. -/
  memℓp : ∀ x : L2Z, Memℓp (fun i ↦ f i (x i)) 2
  /-- One-sided dissipative Lipschitz condition: `⟪x - y, f(x) - f(y)⟫ ≤ -L ‖x - y‖²`. -/
  dissipative : ∀ x y : L2Z, ⟪x - y, nemytskii f x - nemytskii f y⟫ ≤ -L * ‖x - y‖ ^ 2
  /-- Fréchet differentiability of the Nemytskii operator on `ℓ²(ℤ, ℝ)`. -/
  differentiable : Differentiable ℝ (nemytskii f)
  /-- Polynomial growth bound: `‖f(x)‖ + ‖Df(x)‖ ≤ K (1 + ‖x‖ ^ p)`. -/
  growth : ∀ x : L2Z, ‖nemytskii f x‖ + ‖fderiv ℝ (nemytskii f) x‖ ≤ K * (1 + ‖x‖ ^ p)

namespace IsDissipativeNonlinearity

variable {f : ℤ → ℝ → ℝ} {L K p : ℝ}

lemma continuous (hf : IsDissipativeNonlinearity f L K p) : Continuous (nemytskii f) :=
  hf.differentiable.continuous

lemma norm_nemytskii_le (hf : IsDissipativeNonlinearity f L K p) (x : L2Z) :
    ‖nemytskii f x‖ ≤ K * (1 + ‖x‖ ^ p) :=
  le_trans (le_add_of_nonneg_right (norm_nonneg _)) (hf.growth x)

lemma norm_fderiv_le (hf : IsDissipativeNonlinearity f L K p) (x : L2Z) :
    ‖fderiv ℝ (nemytskii f) x‖ ≤ K * (1 + ‖x‖ ^ p) :=
  le_trans (le_add_of_nonneg_left (norm_nonneg _)) (hf.growth x)

lemma lipschitzOnWith_closedBall (hf : IsDissipativeNonlinearity f L K p) {R : ℝ} (hR : 0 ≤ R) :
    LipschitzOnWith ⟨K * (1 + R ^ p), mul_nonneg hf.pos_K.le (by positivity)⟩
      (nemytskii f) (Metric.closedBall (0 : L2Z) R) := by
  refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun x _ ↦ hf.differentiable.differentiableAt) (fun x hx ↦ ?_) (convex_closedBall 0 R)
  change ‖fderiv ℝ (nemytskii f) x‖ ≤ K * (1 + R ^ p)
  have hxR : ‖x‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hx
  refine (hf.norm_fderiv_le x).trans ?_
  have hp : 0 ≤ p := le_trans zero_le_one hf.one_le_p
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (Real.rpow_le_rpow (norm_nonneg _) hxR hp)) hf.pos_K.le

end IsDissipativeNonlinearity

/-! ### Non-degenerate nonlinear witness: cubic dissipative nonlinearity `f_i(s) = -s - s³` -/

/-- Canonical nonlinear dissipative coordinate function `f_i(s) = -s - s³` (Ginzburg–Landau
type nonlinearity on `ℓ²(ℤ, ℝ)`). -/
def cubicDissipativeNonlinearity : ℤ → ℝ → ℝ := fun _ s ↦ -s - s ^ 3

private lemma cubic_pow3_memℓp (x : L2Z) : Memℓp (fun i : ℤ ↦ (x i) ^ 3) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have hs : Summable fun i : ℤ ↦ (x i) ^ 2 := by
    simpa [two_toReal] using (lp.memℓp x).summable (by norm_num : 0 < (2 : ENNReal).toReal)
  refine (hs.mul_left (‖x‖ ^ 4)).of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦ ?_
  have hle : (x i) ^ 2 ≤ ‖x‖ ^ 2 := sq_apply_le_norm_sq_L2Z x i
  have h4 : ((x i) ^ 2) ^ 2 ≤ (‖x‖ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hle 2
  have hpow : ‖(x i) ^ 3‖ ^ (2 : ENNReal).toReal = (x i) ^ 6 := by
    rw [two_toReal, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    ring
  rw [hpow]
  calc
    (x i) ^ 6 = ((x i) ^ 2) ^ 2 * (x i) ^ 2 := by ring
    _ ≤ (‖x‖ ^ 2) ^ 2 * (x i) ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
    _ = ‖x‖ ^ 4 * (x i) ^ 2 := by ring

private lemma cubic_memℓp (x : L2Z) :
    Memℓp (fun i : ℤ ↦ cubicDissipativeNonlinearity i (x i)) 2 := by
  have hneg : Memℓp (fun i : ℤ ↦ -x i) 2 := (lp.memℓp x).neg
  have hpow : Memℓp (fun i : ℤ ↦ -(x i) ^ 3) 2 := (cubic_pow3_memℓp x).neg
  have heq : (fun i : ℤ ↦ cubicDissipativeNonlinearity i (x i)) =
      (fun i : ℤ ↦ -x i) + fun i : ℤ ↦ -(x i) ^ 3 :=
    funext fun i ↦ sub_eq_add_neg _ _
  rw [heq]
  exact hneg.add hpow

private lemma norm_subtype_le_mul_of_le {g : ℤ → ℝ} {h : L2Z} {C : ℝ} (hC : 0 ≤ C)
    (hgh : ∀ i : ℤ, |g i| ≤ C * |h i|) :
    ∃ hg : Memℓp g 2, ‖(⟨g, hg⟩ : L2Z)‖ ≤ C * ‖h‖ := by
  have hs_h : Summable fun i : ℤ ↦ (h i) ^ 2 := by
    simpa [two_toReal, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
      (lp.memℓp h).summable (by norm_num : 0 < (2 : ENNReal).toReal)
  have hg : Memℓp g 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    refine (hs_h.mul_left (C ^ 2)).of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦ ?_
    rw [two_toReal, Real.rpow_two, Real.norm_eq_abs, ← sq_abs (h i)]
    calc
      |g i| ^ 2 ≤ (C * |h i|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hgh i) 2
      _ = C ^ 2 * |h i| ^ 2 := mul_pow C |h i| 2
  refine ⟨hg, ?_⟩
  have hsq : ‖(⟨g, hg⟩ : L2Z)‖ ^ 2 ≤ (C * ‖h‖) ^ 2 := by
    rw [norm_sq_eq_tsum_L2Z, mul_pow, norm_sq_eq_tsum_L2Z, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun i ↦ ?_) ?_ ?_
    · change (g i) ^ 2 ≤ C ^ 2 * (h i) ^ 2
      rw [← mul_pow, ← sq_abs (g i), ← sq_abs (C * h i), abs_mul, abs_of_nonneg hC]
      exact pow_le_pow_left₀ (abs_nonneg _) (hgh i) 2
    · simpa [two_toReal, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
        hg.summable (by norm_num : 0 < (2 : ENNReal).toReal)
    · exact hs_h.mul_left (C ^ 2)
  nlinarith [norm_nonneg (⟨g, hg⟩ : L2Z), mul_nonneg hC (norm_nonneg h)]

private noncomputable def cubicDerivCLM (x : L2Z) : L2Z →L[ℝ] L2Z := by
  have hbound : ∀ h : L2Z, ∃ hg : Memℓp (fun i ↦ (-1 - 3 * (x i) ^ 2) * h i) 2,
      ‖(⟨fun i ↦ (-1 - 3 * (x i) ^ 2) * h i, hg⟩ : L2Z)‖ ≤ (1 + 3 * ‖x‖ ^ 2) * ‖h‖ := by
    intro h
    refine norm_subtype_le_mul_of_le (by positivity) fun i ↦ ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc
      |-1 - 3 * (x i) ^ 2| = 1 + 3 * (x i) ^ 2 := by
        rw [show (-1 - 3 * (x i) ^ 2) = -(1 + 3 * (x i) ^ 2) by ring, abs_neg,
          abs_of_nonneg (by positivity)]
      _ ≤ 1 + 3 * ‖x‖ ^ 2 := add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (sq_apply_le_norm_sq_L2Z x i) (by norm_num))
  refine LinearMap.mkContinuous
    { toFun := fun h ↦ ⟨fun i ↦ (-1 - 3 * (x i) ^ 2) * h i, (hbound h).choose⟩
      map_add' := fun h₁ h₂ ↦ by
        ext i; simp only [lp.coeFn_add, Pi.add_apply]; change (-1 - 3 * (x i) ^ 2) * (h₁ i + h₂ i) =
          (-1 - 3 * (x i) ^ 2) * h₁ i + (-1 - 3 * (x i) ^ 2) * h₂ i; ring
      map_smul' := fun c h ↦ by
        ext i; change (-1 - 3 * (x i) ^ 2) * (c * h i) = c * ((-1 - 3 * (x i) ^ 2) * h i); ring }
    (1 + 3 * ‖x‖ ^ 2) fun h ↦ (hbound h).choose_spec

private lemma cubicDerivCLM_apply (x h : L2Z) (i : ℤ) :
    (cubicDerivCLM x h) i = (-1 - 3 * (x i) ^ 2) * h i :=
  rfl

private lemma norm_cubicDerivCLM_le (x : L2Z) : ‖cubicDerivCLM x‖ ≤ 1 + 3 * ‖x‖ ^ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦
    (norm_subtype_le_mul_of_le (by positivity) fun i ↦ by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc
        |-1 - 3 * (x i) ^ 2| = 1 + 3 * (x i) ^ 2 := by
          rw [show (-1 - 3 * (x i) ^ 2) = -(1 + 3 * (x i) ^ 2) by ring, abs_neg,
            abs_of_nonneg (by positivity)]
        _ ≤ 1 + 3 * ‖x‖ ^ 2 := add_le_add le_rfl
            (mul_le_mul_of_nonneg_left (sq_apply_le_norm_sq_L2Z x i) (by norm_num))).choose_spec

private lemma hasFDerivAt_cubic (x : L2Z) :
    HasFDerivAt (nemytskii cubicDissipativeNonlinearity) (cubicDerivCLM x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  have hlim : Tendsto (fun h : L2Z ↦ (3 * ‖x‖ + ‖h‖) * ‖h‖) (𝓝 0) (𝓝 0) := by
    have h0 : Tendsto (fun h : L2Z ↦ (3 * ‖x‖ + ‖h‖) * ‖h‖) (𝓝 0)
        (𝓝 ((3 * ‖x‖ + ‖(0 : L2Z)‖) * ‖(0 : L2Z)‖)) :=
      ((continuous_const.add continuous_norm).mul continuous_norm).continuousAt.tendsto
    simpa using h0
  filter_upwards [hlim.eventually (gt_mem_nhds hc)] with h hh
  have hrem_norm : ‖nemytskii cubicDissipativeNonlinearity (x + h) -
      nemytskii cubicDissipativeNonlinearity x - cubicDerivCLM x h‖ ≤
      ((3 * ‖x‖ + ‖h‖) * ‖h‖) * ‖h‖ := by
    let rem : L2Z := nemytskii cubicDissipativeNonlinearity (x + h) -
      nemytskii cubicDissipativeNonlinearity x - cubicDerivCLM x h
    have hrem_coord : ∀ i : ℤ, rem i = -3 * x i * (h i) ^ 2 - (h i) ^ 3 := fun i ↦ by
      dsimp [rem]
      rw [nemytskii_apply (cubic_memℓp (x + h)), nemytskii_apply (cubic_memℓp x),
        cubicDerivCLM_apply]
      change cubicDissipativeNonlinearity i (x i + h i) - cubicDissipativeNonlinearity i (x i) -
        (-1 - 3 * (x i) ^ 2) * h i = _
      simp [cubicDissipativeNonlinearity]
      ring
    have hbound : ∀ i : ℤ, |rem i| ≤ ((3 * ‖x‖ + ‖h‖) * ‖h‖) * |h i| := fun i ↦ by
      rw [hrem_coord i]
      have hxi : |x i| ≤ ‖x‖ := norm_apply_le_norm_L2Z x i
      have hhi : |h i| ≤ ‖h‖ := norm_apply_le_norm_L2Z h i
      calc
        |-3 * x i * (h i) ^ 2 - (h i) ^ 3|
            ≤ |-3 * x i * (h i) ^ 2| + |(h i) ^ 3| := abs_sub _ _
        _ = 3 * |x i| * |h i| * |h i| + |h i| * |h i| * |h i| := by
            simp only [abs_mul, abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; ring
        _ ≤ 3 * ‖x‖ * ‖h‖ * |h i| + ‖h‖ * ‖h‖ * |h i| := by gcongr
        _ = ((3 * ‖x‖ + ‖h‖) * ‖h‖) * |h i| := by ring
    obtain ⟨hmem, hle⟩ := norm_subtype_le_mul_of_le (by positivity) hbound
    have heq : (⟨fun i ↦ rem i, hmem⟩ : L2Z) = rem := by ext i; rfl
    simpa [heq] using hle
  exact hrem_norm.trans (mul_le_mul_of_nonneg_right hh.le (norm_nonneg h))

/-- The cubic nonlinearity `f_i(s) = -s - s³` is a concrete non-degenerate inhabitant of
`IsDissipativeNonlinearity` with parameters `L = 1`, `K = 6`, `p = 3`. -/
theorem isDissipativeNonlinearity_cubic :
    IsDissipativeNonlinearity cubicDissipativeNonlinearity 1 6 3 where
  pos_L := zero_lt_one
  pos_K := by norm_num
  one_le_p := by norm_num
  contDiff_coord _ := by
    unfold cubicDissipativeNonlinearity
    exact contDiff_id.neg.sub (contDiff_id.pow 3)
  memℓp := cubic_memℓp
  dissipative x y := by
    rw [lp.inner_eq_tsum]
    have hsum1 : Summable fun i : ℤ ↦
        (x - y) i * (nemytskii cubicDissipativeNonlinearity x -
          nemytskii cubicDissipativeNonlinearity y) i := by
      simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
        lp.summable_inner (𝕜 := ℝ) (x - y)
          (nemytskii cubicDissipativeNonlinearity x - nemytskii cubicDissipativeNonlinearity y)
    have hsum2 : Summable fun i : ℤ ↦ -(((x - y) i) ^ 2) := by
      have hs := (lp.memℓp (x - y)).summable (by norm_num : 0 < (2 : ENNReal).toReal)
      simpa [two_toReal, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hs.neg
    have hle : ∀ i : ℤ, (x - y) i * (nemytskii cubicDissipativeNonlinearity x -
        nemytskii cubicDissipativeNonlinearity y) i ≤ -(((x - y) i) ^ 2) := fun i ↦ by
      rw [lp.coeFn_sub, lp.coeFn_sub, Pi.sub_apply, Pi.sub_apply,
        nemytskii_apply (cubic_memℓp x), nemytskii_apply (cubic_memℓp y)]
      simp only [cubicDissipativeNonlinearity]
      have hid : (x i - y i) * ((-x i - (x i) ^ 3) - (-y i - (y i) ^ 3)) =
          -(x i - y i) ^ 2 - (x i - y i) ^ 2 * ((x i + y i / 2) ^ 2 + 3 / 4 * (y i) ^ 2) := by
        ring
      rw [hid]
      nlinarith [sq_nonneg (x i - y i), sq_nonneg (x i + y i / 2), sq_nonneg (y i)]
    have hts := Summable.tsum_le_tsum hle hsum1 hsum2
    have hts_eq : (∑' i : ℤ, -(((x - y) i) ^ 2)) = -‖x - y‖ ^ 2 := by
      rw [tsum_neg, norm_sq_eq_tsum_L2Z]
    have hcomm : (∑' i : ℤ, ⟪(x - y) i, (nemytskii cubicDissipativeNonlinearity x -
        nemytskii cubicDissipativeNonlinearity y) i⟫) =
        ∑' i : ℤ, (x - y) i * (nemytskii cubicDissipativeNonlinearity x -
          nemytskii cubicDissipativeNonlinearity y) i :=
      tsum_congr fun i ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm]
    linarith [hcomm, hts, hts_eq]
  differentiable x := (hasFDerivAt_cubic x).differentiableAt
  growth x := by
    rw [(hasFDerivAt_cubic x).fderiv]
    have hfx : ‖nemytskii cubicDissipativeNonlinearity x‖ ≤ ‖x‖ + ‖x‖ ^ 3 := by
      have hcoord : ∀ i : ℤ, |nemytskii cubicDissipativeNonlinearity x i| ≤
          (1 + ‖x‖ ^ 2) * |x i| := fun i ↦ by
        rw [nemytskii_apply (cubic_memℓp x)]
        simp only [cubicDissipativeNonlinearity]
        calc
          |-x i - (x i) ^ 3| ≤ |-x i| + |(x i) ^ 3| := abs_sub _ _
          _ = (1 + (x i) ^ 2) * |x i| := by
              rw [abs_neg, abs_pow, pow_succ', sq_abs]; ring
          _ ≤ (1 + ‖x‖ ^ 2) * |x i| :=
              mul_le_mul_of_nonneg_right (add_le_add le_rfl (sq_apply_le_norm_sq_L2Z x i))
                (abs_nonneg _)
      obtain ⟨hmem, hle⟩ := norm_subtype_le_mul_of_le (by positivity) hcoord
      have heq : (⟨fun i ↦ nemytskii cubicDissipativeNonlinearity x i, hmem⟩ : L2Z) =
          nemytskii cubicDissipativeNonlinearity x := by ext i; rfl
      rw [heq] at hle
      nlinarith
    have hdf : ‖cubicDerivCLM x‖ ≤ 1 + 3 * ‖x‖ ^ 2 := norm_cubicDerivCLM_le x
    have ht1 : ‖x‖ ≤ 1 + ‖x‖ ^ 3 := by
      rcases le_total ‖x‖ 1 with h | h
      · linarith [pow_nonneg (norm_nonneg x) 3]
      · nlinarith [mul_self_nonneg (‖x‖ - 1)]
    have ht2 : ‖x‖ ^ 2 ≤ 1 + ‖x‖ ^ 3 := by
      rcases le_total ‖x‖ 1 with h | h
      · have hsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
        linarith [pow_nonneg (norm_nonneg x) 3]
      · nlinarith [norm_nonneg x]
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    linarith [pow_nonneg (norm_nonneg x) 3]

end Papers.arxiv_1408_6128
