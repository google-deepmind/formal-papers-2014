module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anhui Gu, Yangrong Li, Jia Li, "A random
   attractor for stochastic porous media equations on infinite lattices", arXiv:1409.5938v2,
   https://arxiv.org/abs/1409.5938. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.DifferenceEquation.LatticeDifferential.LinearEquation
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Sequence Spaces and Discrete Difference Operators on `ℤ`

Formalization of the canonical `ℓ²(ℤ, ℝ)`, `ℓ¹(ℤ, ℝ)`, and `ℓ^q(ℤ, ℝ)` sequence spaces, the
discrete difference operators `B`, `B*`, and `A = B* B`, and bounded spatial cutoff multipliers
for stochastic porous media lattice equations (`arXiv:1409.5938v2`, Sections 3–4), under standard
Lean axioms.

## Main declarations

* `L2Z`, `L1Z`, `LpZ`: canonical `ℓ²(ℤ, ℝ)`, `ℓ¹(ℤ, ℝ)`, and `ℓ^q(ℤ, ℝ)` sequence spaces.
* `toLpZ`, `norm_toLpZ_rpow_eq_tsum`, `summable_abs_rpow_of_le`: `ℓ² ↪ ℓ^q` embedding for `q ≥ 2`.
* `shiftL2Z`, `opB`, `opBAdj`, `opA`: forward difference, backward difference (adjoint), and
  discrete negative Laplacian on `L2Z`, with norm bounds (`‖opB‖ ≤ 2`, `‖opA‖ ≤ 4`) and
  inner-product identities (`⟪opA u, u⟫ = ‖opB u‖²`).
* `cutoffMul`, `inner_opA_cutoffMul`: bounded sequence cutoff multiplier on `L2Z` and its
  discrete integration-by-parts identity for `opA`.
-/

public section

noncomputable section

open PaperLib
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_1409_5938

/-! ### Canonical Sequence Spaces on `ℤ` -/

/-- The real Hilbert sequence space `ℓ²(ℤ, ℝ)`. -/
abbrev L2Z : Type := lp (fun _ : ℤ ↦ ℝ) 2

/-- The real sequence space `ℓ¹(ℤ, ℝ)`. -/
abbrev L1Z : Type := lp (fun _ : ℤ ↦ ℝ) 1

/-- The real sequence space `ℓ^q(ℤ, ℝ)` for `q : ℝ≥0∞`. -/
abbrev LpZ (q : ℝ≥0∞) : Type := lp (fun _ : ℤ ↦ ℝ) q

/-- Every coordinate of `u : L2Z` is bounded in absolute value by `‖u‖`. -/
theorem abs_apply_le_norm (u : L2Z) (i : ℤ) : |u i| ≤ ‖u‖ := by
  simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num) u i

/-- The squared entries of `u : L2Z` are summable. -/
theorem summable_sq (u : L2Z) : Summable fun i : ℤ ↦ (u i) ^ 2 := by
  simpa [Real.norm_eq_abs, sq_abs] using (lp.memℓp u).summable (by norm_num)

/-- The squared `ℓ²` norm equals the sum of squared coordinates. -/
theorem norm_sq_eq_tsum (u : L2Z) : ‖u‖ ^ 2 = ∑' i : ℤ, (u i) ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) u
  simpa [Real.norm_eq_abs, sq_abs] using h

/-- Coordinatewise products of two `L2Z` sequences are summable. -/
theorem summable_mul (u v : L2Z) : Summable fun i : ℤ ↦ u i * v i := by
  simpa [RCLike.inner_apply, mul_comm] using lp.summable_inner (𝕜 := ℝ) u v

/-- The real inner product on `L2Z` equals the sum of coordinatewise products. -/
theorem inner_eq_tsum (u v : L2Z) : ⟪u, v⟫_ℝ = ∑' i : ℤ, u i * v i := by
  simp [lp.inner_eq_tsum, mul_comm]

/-- For `q ≥ 2`, every `u : L2Z` has summable `|u i| ^ q`. -/
theorem summable_abs_rpow_of_le {q : ℝ} (hq : 2 ≤ q) (u : L2Z) :
    Summable fun i : ℤ ↦ |u i| ^ q := by
  have hq0 : 0 ≤ q := by linarith
  have h2q : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hq
  have hmem : Memℓp (u : ℤ → ℝ) (ENNReal.ofReal q) := (lp.memℓp u).of_exponent_ge h2q
  have hpos : 0 < (ENNReal.ofReal q).toReal := by
    rw [ENNReal.toReal_ofReal hq0]
    linarith
  simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hq0] using hmem.summable hpos

/-- Inclusion of `L2Z` into `LpZ (ENNReal.ofReal q)` for `2 ≤ q`. -/
def toLpZ {q : ℝ} (hq : 2 ≤ q) (u : L2Z) : LpZ (ENNReal.ofReal q) :=
  ⟨u, (lp.memℓp u).of_exponent_ge
    (by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hq)⟩

@[simp, grind =]
theorem toLpZ_apply {q : ℝ} (hq : 2 ≤ q) (u : L2Z) (i : ℤ) : toLpZ hq u i = u i := by rfl

/-- The `q`-th power of the `ℓ^q` norm on `toLpZ hq u` equals `∑' i, |u i| ^ q`. -/
theorem norm_toLpZ_rpow_eq_tsum {q : ℝ} (hq : 2 ≤ q) (u : L2Z) :
    ‖toLpZ hq u‖ ^ q = ∑' i : ℤ, |u i| ^ q := by
  have hq0 : 0 ≤ q := by linarith
  have hpos : 0 < (ENNReal.ofReal q).toReal := by
    rw [ENNReal.toReal_ofReal hq0]
    linarith
  simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hq0] using
    lp.norm_rpow_eq_tsum hpos (toLpZ hq u)

/-- For `2 ≤ q`, the `ℓ^q` norm of `u : L2Z` is bounded by its `ℓ²` norm. -/
theorem norm_toLpZ_le {q : ℝ} (hq : 2 ≤ q) (u : L2Z) : ‖toLpZ hq u‖ ≤ ‖u‖ := by
  have h2q : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hq
  exact lp.norm_le_norm_of_exponent_le (by norm_num) h2q (fun _ ↦ rfl)

/-- Pointwise domination `|f i| ≤ C * |v i|` by `v : L2Z` implies `Memℓp f 2`. -/
theorem memℓp_two_of_abs_le_const_mul {f : ℤ → ℝ} {C : ℝ} (hC : 0 ≤ C) {v : L2Z}
    (hf : ∀ i : ℤ, |f i| ≤ C * |v i|) : Memℓp f 2 := by
  refine Memℓp.mono' ((lp.memℓp v).const_smul C) fun i ↦ ?_
  simpa [Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hC] using hf i

/-- Pointwise domination `|f i| ≤ C * |v i|` in `L2Z` implies `‖f‖ ≤ C * ‖v‖`. -/
theorem norm_lp_le_const_mul {f v : L2Z} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i : ℤ, |f i| ≤ C * |v i|) : ‖f‖ ≤ C * ‖v‖ := by
  have h1 : ‖f‖ ≤ ‖C • v‖ := lp.norm_mono (by norm_num) fun i ↦ by
    simpa [Real.norm_eq_abs, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg hC] using hf i
  have h2 : ‖C • v‖ ≤ C * ‖v‖ := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hC] using norm_smul_le C v
  exact h1.trans h2

/-! ### Shift, Discrete Difference, and Discrete Laplacian Operators -/

/-- Integer index shift on `L2Z` given by `(shiftL2Z k u) i = u (i + k)`. -/
def shiftL2Z (k : ℤ) : L2Z →ₗᵢ[ℝ] L2Z where
  toFun u := ⟨fun i ↦ u (i + k), memℓp_gen <| by
    have hs := (Equiv.summable_iff (Equiv.addRight k)).2
      ((lp.memℓp u).summable (p := (2 : ℝ≥0∞)) (by norm_num))
    simpa [Function.comp_def, Real.norm_eq_abs] using hs⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' u := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
    exact (Equiv.addRight k).tsum_eq (fun i ↦ (u i) ^ 2)

@[simp, grind =]
theorem shiftL2Z_apply (k : ℤ) (u : L2Z) (i : ℤ) : shiftL2Z k u i = u (i + k) := by rfl

/-- The forward discrete difference operator `(opB u)_i = u_{i + 1} - u_i` on `L2Z`. -/
def opB : L2Z →L[ℝ] L2Z :=
  (shiftL2Z 1).toContinuousLinearMap - ContinuousLinearMap.id ℝ L2Z

theorem opB_def : opB = (shiftL2Z 1).toContinuousLinearMap - ContinuousLinearMap.id ℝ L2Z := by
  rfl

@[simp, grind =]
theorem opB_apply (u : L2Z) (i : ℤ) : opB u i = u (i + 1) - u i := by rfl

/-- Operator norm bound `‖opB‖ ≤ 2`. -/
theorem norm_opB_le : ‖opB‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u ↦ ?_
  calc ‖opB u‖ = ‖shiftL2Z 1 u - u‖ := by rw [opB_def]; rfl
    _ ≤ ‖shiftL2Z 1 u‖ + ‖u‖ := norm_sub_le _ _
    _ = ‖u‖ + ‖u‖ := by rw [(shiftL2Z 1).norm_map]
    _ = 2 * ‖u‖ := (two_mul _).symm

/-- The backward discrete difference operator `(opBAdj u)_i = u_{i - 1} - u_i` on `L2Z`. -/
def opBAdj : L2Z →L[ℝ] L2Z :=
  (shiftL2Z (-1)).toContinuousLinearMap - ContinuousLinearMap.id ℝ L2Z

theorem opBAdj_def :
    opBAdj = (shiftL2Z (-1)).toContinuousLinearMap - ContinuousLinearMap.id ℝ L2Z := by rfl

@[simp, grind =]
theorem opBAdj_apply (u : L2Z) (i : ℤ) : opBAdj u i = u (i - 1) - u i := by rfl

/-- Adjoint identity `⟪opB u, v⟫_ℝ = ⟪u, opBAdj v⟫_ℝ`. -/
theorem inner_opB_eq (u v : L2Z) : ⟪opB u, v⟫_ℝ = ⟪u, opBAdj v⟫_ℝ := by
  have h1 : Summable fun i : ℤ ↦ shiftL2Z 1 u i * v i := summable_mul (shiftL2Z 1 u) v
  have h2 : Summable fun i : ℤ ↦ u i * v i := summable_mul u v
  have h3 : Summable fun i : ℤ ↦ u i * shiftL2Z (-1) v i := summable_mul u (shiftL2Z (-1) v)
  have hshift : ∑' i : ℤ, u (i + 1) * v i = ∑' j : ℤ, u j * v (j - 1) := by
    have hs := (Equiv.addRight (1 : ℤ)).tsum_eq (fun j ↦ u j * v (j - 1))
    simpa [add_sub_cancel_right] using hs
  calc ⟪opB u, v⟫_ℝ
      = ∑' i : ℤ, (u (i + 1) - u i) * v i := by simp [inner_eq_tsum, opB_apply]
    _ = ∑' i : ℤ, (u (i + 1) * v i - u i * v i) := by simp_rw [sub_mul]
    _ = (∑' i : ℤ, u (i + 1) * v i) - ∑' i : ℤ, u i * v i := h1.tsum_sub h2
    _ = (∑' j : ℤ, u j * v (j - 1)) - ∑' j : ℤ, u j * v j := by rw [hshift]
    _ = ∑' j : ℤ, (u j * v (j - 1) - u j * v j) := (h3.tsum_sub h2).symm
    _ = ∑' j : ℤ, u j * (v (j - 1) - v j) := by simp_rw [mul_sub]
    _ = ⟪u, opBAdj v⟫_ℝ := by simp [inner_eq_tsum, opBAdj_apply]

/-- Operator norm bound `‖opBAdj‖ ≤ 2`. -/
theorem norm_opBAdj_le : ‖opBAdj‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u ↦ ?_
  calc ‖opBAdj u‖ = ‖shiftL2Z (-1) u - u‖ := by rw [opBAdj_def]; rfl
    _ ≤ ‖shiftL2Z (-1) u‖ + ‖u‖ := norm_sub_le _ _
    _ = ‖u‖ + ‖u‖ := by rw [(shiftL2Z (-1)).norm_map]
    _ = 2 * ‖u‖ := (two_mul _).symm

/-- The discrete negative Laplacian `(opA u)_i = -u_{i - 1} + 2 u_i - u_{i + 1}` on `L2Z`. -/
def opA : L2Z →L[ℝ] L2Z := opBAdj.comp opB

/-- Factorization `opA = opBAdj ∘ opB`. -/
theorem opA_eq_opBAdj_comp_opB : opA = opBAdj.comp opB := by rfl

@[simp, grind =]
theorem opA_apply (u : L2Z) (i : ℤ) : opA u i = -u (i - 1) + 2 * u i - u (i + 1) := by
  rw [opA_eq_opBAdj_comp_opB, ContinuousLinearMap.comp_apply, opBAdj_apply, opB_apply, opB_apply]
  have h : i - 1 + 1 = i := by ring
  rw [h]
  ring

/-- `opA` is the negation of `Lattice.discreteLaplacian` from `PaperLib`. -/
theorem opA_eq_neg_discreteLaplacian (u : L2Z) (i : ℤ) :
    opA u i = -Lattice.discreteLaplacian u i := by
  simp [opA_apply, Lattice.discreteLaplacian_def]
  ring

/-- Bilinear identity `⟪opA u, v⟫_ℝ = ⟪opB u, opB v⟫_ℝ`. -/
theorem inner_opA_eq_inner_opB (u v : L2Z) : ⟪opA u, v⟫_ℝ = ⟪opB u, opB v⟫_ℝ := by
  rw [opA_eq_opBAdj_comp_opB, ContinuousLinearMap.comp_apply, real_inner_comm, ← inner_opB_eq,
    real_inner_comm]

/-- Series identity `⟪opA u, v⟫_ℝ = ∑' i, (u (i + 1) - u i) * (v (i + 1) - v i)`. -/
theorem inner_opA_eq_tsum (u v : L2Z) :
    ⟪opA u, v⟫_ℝ = ∑' i : ℤ, (u (i + 1) - u i) * (v (i + 1) - v i) := by
  rw [inner_opA_eq_inner_opB, inner_eq_tsum]
  simp [opB_apply]

/-- Quadratic form identity `⟪opA u, u⟫_ℝ = ‖opB u‖ ^ 2`. -/
theorem inner_opA_self (u : L2Z) : ⟪opA u, u⟫_ℝ = ‖opB u‖ ^ 2 := by
  rw [inner_opA_eq_inner_opB, real_inner_self_eq_norm_sq]

/-- Coercive upper bound `⟪opA u, u⟫_ℝ ≤ 4 * ‖u‖ ^ 2`. -/
theorem inner_opA_self_le (u : L2Z) : ⟪opA u, u⟫_ℝ ≤ 4 * ‖u‖ ^ 2 := by
  rw [inner_opA_self]
  calc ‖opB u‖ ^ 2 ≤ (‖opB‖ * ‖u‖) ^ 2 := by gcongr; exact opB.le_opNorm u
    _ ≤ (2 * ‖u‖) ^ 2 := by gcongr; exact norm_opB_le
    _ = 4 * ‖u‖ ^ 2 := by ring

/-- Operator norm bound `‖opA‖ ≤ 4`. -/
theorem norm_opA_le : ‖opA‖ ≤ 4 := by
  rw [opA_eq_opBAdj_comp_opB]
  calc ‖opBAdj.comp opB‖ ≤ ‖opBAdj‖ * ‖opB‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 2 * 2 := mul_le_mul norm_opBAdj_le norm_opB_le (norm_nonneg _) (by norm_num)
    _ = 4 := by norm_num

/-- Squared norm bound `‖opA u‖ ^ 2 ≤ 16 * ‖u‖ ^ 2`. -/
theorem norm_opA_sq_le (u : L2Z) : ‖opA u‖ ^ 2 ≤ 16 * ‖u‖ ^ 2 := by
  calc ‖opA u‖ ^ 2 ≤ (‖opA‖ * ‖u‖) ^ 2 := by gcongr; exact opA.le_opNorm u
    _ ≤ (4 * ‖u‖) ^ 2 := by gcongr; exact norm_opA_le
    _ = 16 * ‖u‖ ^ 2 := by ring

/-! ### Bounded Cutoff Multiplier on `L2Z` -/

/-- Pointwise multiplication of `v : L2Z` by a bounded real weight `χ : ℤ → ℝ`. -/
def cutoffMul (χ : ℤ → ℝ) (hχ : ∃ C : ℝ, ∀ i, |χ i| ≤ C) (v : L2Z) : L2Z :=
  ⟨fun i ↦ χ i * v i, by
    rcases hχ with ⟨C, hC⟩
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    refine memℓp_two_of_abs_le_const_mul hC0 (v := v) fun i ↦ ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hC i) (abs_nonneg _)⟩

@[simp, grind =]
theorem cutoffMul_apply (χ : ℤ → ℝ) (hχ : ∃ C : ℝ, ∀ i, |χ i| ≤ C) (v : L2Z) (i : ℤ) :
    cutoffMul χ hχ v i = χ i * v i := by rfl

/-- Discrete integration-by-parts identity for `opA` against a bounded cutoff multiplier. -/
theorem inner_opA_cutoffMul (w v : L2Z) (χ : ℤ → ℝ) (hχ : ∃ C : ℝ, ∀ i, |χ i| ≤ C) :
    ⟪opA w, cutoffMul χ hχ v⟫_ℝ =
      (∑' i : ℤ, (w (i + 1) - w i) * (χ (i + 1) - χ i) * v (i + 1)) +
        ∑' i : ℤ, χ i * (w (i + 1) - w i) * (v (i + 1) - v i) := by
  rcases hχ with ⟨C, hC⟩
  let dχ : ℤ → ℝ := fun i ↦ χ (i + 1) - χ i
  have hdχ : ∃ D : ℝ, ∀ i, |dχ i| ≤ D := ⟨2 * C, fun i ↦ calc
    |χ (i + 1) - χ i| ≤ |χ (i + 1)| + |χ i| := abs_sub _ _
    _ ≤ C + C := add_le_add (hC (i + 1)) (hC i)
    _ = 2 * C := (two_mul C).symm⟩
  let u₁ : L2Z := cutoffMul dχ hdχ (shiftL2Z 1 v)
  let u₂ : L2Z := cutoffMul χ ⟨C, hC⟩ (opB v)
  have hs1 : Summable fun i : ℤ ↦ (w (i + 1) - w i) * (χ (i + 1) - χ i) * v (i + 1) := by
    simpa [u₁, opB_apply, cutoffMul_apply, shiftL2Z_apply, dχ, mul_assoc] using
      summable_mul (opB w) u₁
  have hs2 : Summable fun i : ℤ ↦ χ i * (w (i + 1) - w i) * (v (i + 1) - v i) := by
    have hs := summable_mul (opB w) u₂
    refine hs.congr fun i ↦ ?_
    simp [u₂, opB_apply, cutoffMul_apply]
    ring
  rw [inner_opA_eq_tsum, ← hs1.tsum_add hs2]
  refine tsum_congr fun i ↦ ?_
  simp only [cutoffMul_apply]
  ring

end Papers.arxiv_1409_5938
