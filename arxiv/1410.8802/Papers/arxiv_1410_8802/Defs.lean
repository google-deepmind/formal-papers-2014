module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sariel Har-Peled, "Low Rank Matrix
   Approximation in Linear Time", arXiv:1410.8802, https://arxiv.org/abs/1410.8802. Original
   paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import PaperLib.LinearAlgebra.Matrix.OrderedSVD.WeylMirskyEckart

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions, SVD Bridge, and Geometric Lemmas (`arXiv:1410.8802`)

This module establishes the foundational definitions and deterministic geometric lemmas for
Sariel Har-Peled's paper *"Low Rank Matrix Approximation in Linear Time"* (`arXiv:1410.8802`):

* Section 2.1: Euclidean distance and squared distance to a linear subspace ($k$-flat), fitting
  price $\mu_{\mathcal{F}}(P)$, optimal $k$-flat $\mathcal{F}_{\mathrm{opt}}$, and optimal price
  $\mu_{\mathrm{opt}}(P, k)$ via `PaperLib.LinearAlgebra.Matrix.OrderedSVD.WeylMirskyEckart`.
* Section 2.3 (`\lemlab{flat:extract}`): Pythagorean decomposition and extraction of the optimal
  $k$-flat lying inside a given $u$-flat $\mathcal{F}$ via projection and truncated SVD.
* Section 2.5 (`\lemlab{distance:2}` and `\lemlab{extract:k:flat}`): convexity and line
  extrapolation for $\mathbf{d}_{\mathcal{F}}^2$, and existence of a $k$-flat inside $\mathcal{F}$
  with price at most $5 c \cdot \mu_{\mathrm{opt}}(P, k)$.
* Remark 2.6 (`\remlab{slow:but:easy}`, geometric step) and Remark 4.3 (squared and unsquared
  Frobenius norm equivalence).

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1410_8802

open scoped BigOperators RealInnerProductSpace Matrix.Norms.Frobenius

/-! ### Section 2.1: Distances to flats and fitting price -/

section FlatDistances

variable {d : ℕ}

/-- The Euclidean distance `d_F(q) = min_{x ∈ F} ‖q - x‖` from a point `q ∈ ℝ^d` to a linear
subspace (flat) `F`. -/
noncomputable def distToFlat (q : EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ‖q - F.starProjection q‖

/-- The squared Euclidean distance `d_F^2(q)` from a point `q ∈ ℝ^d` to a flat `F`. -/
noncomputable def distSqToFlat (q : EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (distToFlat q F) ^ 2

/-- Distance to a flat equals the norm of the orthogonal residual `q - proj_F(q)`. -/
theorem distToFlat_eq_norm_sub (q : EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    distToFlat q F = ‖q - F.starProjection q‖ := by rfl

/-- Squared distance to a flat equals `(distToFlat q F) ^ 2`. -/
theorem distSqToFlat_eq_sq (q : EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    distSqToFlat q F = (distToFlat q F) ^ 2 := by rfl

/-- Squared distance to a flat equals the squared norm of the orthogonal residual. -/
theorem distSqToFlat_eq_norm_sub_sq (q : EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    distSqToFlat q F = ‖q - F.starProjection q‖ ^ 2 := by rfl

/-- The distance to a flat is nonnegative. -/
theorem distToFlat_nonneg (q : EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : 0 ≤ distToFlat q F :=
  norm_nonneg _

/-- The squared distance to a flat is nonnegative. -/
theorem distSqToFlat_nonneg (q : EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : 0 ≤ distSqToFlat q F :=
  sq_nonneg _

/-- Distance to `F` is at most the distance to any point `x ∈ F`. -/
theorem distToFlat_le_norm_sub (q : EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ F) :
    distToFlat q F ≤ ‖q - x‖ := by
  have h1 : q - F.starProjection q ∈ Fᗮ := Submodule.sub_starProjection_mem_orthogonal q
  have h2 : F.starProjection q - x ∈ F := F.sub_mem (Submodule.starProjection_apply_mem F q) hx
  have horth : ⟪q - F.starProjection q, F.starProjection q - x⟫ = 0 := by
    rw [real_inner_comm]
    exact h1 _ h2
  have hsplit : q - x = (q - F.starProjection q) + (F.starProjection q - x) := by abel
  have hsq : ‖q - F.starProjection q‖ ^ 2 ≤ ‖q - x‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real, horth]
    nlinarith [sq_nonneg ‖F.starProjection q - x‖]
  rw [distToFlat]
  nlinarith [norm_nonneg (q - F.starProjection q), norm_nonneg (q - x)]

/-- `distToFlat q F` equals the metric infimum distance `Metric.infDist q F`. -/
theorem distToFlat_eq_infDist (q : EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    distToFlat q F = Metric.infDist q (F : Set (EuclideanSpace ℝ (Fin d))) := by
  have hle : Metric.infDist q (F : Set (EuclideanSpace ℝ (Fin d))) ≤ distToFlat q F := by
    rw [distToFlat, ← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem (Submodule.starProjection_apply_mem F q)
  have hge : distToFlat q F ≤ Metric.infDist q (F : Set (EuclideanSpace ℝ (Fin d))) := by
    refine (Metric.le_infDist ⟨0, F.zero_mem⟩).2 fun x hx ↦ ?_
    rw [dist_eq_norm]
    exact distToFlat_le_norm_sub q F hx
  exact le_antisymm hge hle

/-- Squared distance to `F` is at most the squared distance to any point `x ∈ F`. -/
theorem distSqToFlat_le_norm_sub_sq (q : EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ F) :
    distSqToFlat q F ≤ ‖q - x‖ ^ 2 :=
  pow_le_pow_left₀ (distToFlat_nonneg q F) (distToFlat_le_norm_sub q F hx) 2

/-- Distance to `F` vanishes if and only if `q ∈ F`. -/
theorem distToFlat_eq_zero_iff (q : EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    distToFlat q F = 0 ↔ q ∈ F := by
  rw [distToFlat, norm_eq_zero, sub_eq_zero]
  constructor
  · intro h
    rw [h]
    exact Submodule.starProjection_apply_mem F q
  · intro h
    exact (Submodule.starProjection_eq_self_iff.2 h).symm

/-- Squared distance to `F` vanishes if and only if `q ∈ F`. -/
theorem distSqToFlat_eq_zero_iff (q : EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    distSqToFlat q F = 0 ↔ q ∈ F := by
  rw [distSqToFlat, sq_eq_zero_iff, distToFlat_eq_zero_iff]

/-- Distance to a flat is antitone in the flat. -/
theorem distToFlat_anti (q : EuclideanSpace ℝ (Fin d))
    {F G : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hFG : F ≤ G) :
    distToFlat q G ≤ distToFlat q F :=
  distToFlat_le_norm_sub q G (hFG (Submodule.starProjection_apply_mem F q))

/-- Squared distance to a flat is antitone in the flat. -/
theorem distSqToFlat_anti (q : EuclideanSpace ℝ (Fin d))
    {F G : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hFG : F ≤ G) :
    distSqToFlat q G ≤ distSqToFlat q F :=
  pow_le_pow_left₀ (distToFlat_nonneg q G) (distToFlat_anti q hFG) 2

/-- Triangle inequality for distance to a flat. -/
theorem distToFlat_triangle (p q : EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    distToFlat p F ≤ ‖p - q‖ + distToFlat q F := by
  calc distToFlat p F ≤ ‖p - F.starProjection q‖ :=
        distToFlat_le_norm_sub p F (Submodule.starProjection_apply_mem F q)
    _ = ‖(p - q) + (q - F.starProjection q)‖ := by abel_nf
    _ ≤ ‖p - q‖ + ‖q - F.starProjection q‖ := norm_add_le _ _

/-- Composing orthogonal projections onto nested flats `G ≤ F` equals projecting directly onto
`G`. -/
theorem starProjection_starProjection_of_le
    {G F : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hGF : G ≤ F)
    (q : EuclideanSpace ℝ (Fin d)) :
    G.starProjection (F.starProjection q) = G.starProjection q := by
  have hmem : q - F.starProjection q ∈ Gᗮ :=
    Submodule.orthogonal_le hGF (Submodule.sub_starProjection_mem_orthogonal q)
  have hzero : G.starProjection (q - F.starProjection q) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff G).2 hmem
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero.symm

/-- Pythagorean decomposition for squared distance to a nested flat `G ≤ F`:
`d_G^2(q) = d_F^2(q) + d_G^2(proj_F(q))`. -/
theorem distSqToFlat_eq_add_of_le
    {G F : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hGF : G ≤ F)
    (q : EuclideanSpace ℝ (Fin d)) :
    distSqToFlat q G = distSqToFlat q F + distSqToFlat (F.starProjection q) G := by
  have h1 : q - F.starProjection q ∈ Fᗮ := Submodule.sub_starProjection_mem_orthogonal q
  have h2 : F.starProjection q - G.starProjection q ∈ F :=
    F.sub_mem (Submodule.starProjection_apply_mem F q)
      (hGF (Submodule.starProjection_apply_mem G q))
  have horth : ⟪q - F.starProjection q, F.starProjection q - G.starProjection q⟫ = 0 := by
    rw [real_inner_comm]
    exact h1 _ h2
  have hsplit : q - G.starProjection q =
      (q - F.starProjection q) + (F.starProjection q - G.starProjection q) := by abel
  simp only [distSqToFlat, distToFlat]
  rw [starProjection_starProjection_of_le hGF q, hsplit,
    norm_add_sq_real, horth, mul_zero, add_zero]

/-- The fitting price `μ_F(P) = ∑_{i} d_F^2(P i)` of an indexed point set `P` to a flat `F`. -/
noncomputable def price {ι : Type*} [Fintype ι] (P : ι → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∑ i : ι, distSqToFlat (P i) F

/-- The fitting price of a finite subset `S` of indices of `P` to a flat `F`. -/
noncomputable def priceOn {ι : Type*} (P : ι → EuclideanSpace ℝ (Fin d)) (S : Finset ι)
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∑ i ∈ S, distSqToFlat (P i) F

/-- The fitting price equals the sum of squared distances to `F`. -/
theorem price_eq_sum {ι : Type*} [Fintype ι] (P : ι → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    price P F = ∑ i : ι, distSqToFlat (P i) F := by rfl

/-- The subset fitting price equals the sum of squared distances over `S`. -/
theorem priceOn_eq_sum {ι : Type*} (P : ι → EuclideanSpace ℝ (Fin d)) (S : Finset ι)
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    priceOn P S F = ∑ i ∈ S, distSqToFlat (P i) F := by rfl

/-- The fitting price is nonnegative. -/
theorem price_nonneg {ι : Type*} [Fintype ι] (P : ι → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : 0 ≤ price P F :=
  Finset.sum_nonneg fun i _ ↦ distSqToFlat_nonneg (P i) F

/-- The subset fitting price is nonnegative. -/
theorem priceOn_nonneg {ι : Type*} (P : ι → EuclideanSpace ℝ (Fin d)) (S : Finset ι)
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : 0 ≤ priceOn P S F :=
  Finset.sum_nonneg fun i _ ↦ distSqToFlat_nonneg (P i) F

/-- `priceOn` over `Finset.univ` equals `price`. -/
@[simp]
theorem priceOn_univ {ι : Type*} [Fintype ι] (P : ι → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    priceOn P Finset.univ F = price P F := by rfl

/-- Fitting price is antitone in the flat. -/
theorem price_anti {ι : Type*} [Fintype ι] (P : ι → EuclideanSpace ℝ (Fin d))
    {F G : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hFG : F ≤ G) :
    price P G ≤ price P F :=
  Finset.sum_le_sum fun i _ ↦ distSqToFlat_anti (P i) hFG

/-- Subset fitting price is antitone in the flat. -/
theorem priceOn_anti {ι : Type*} (P : ι → EuclideanSpace ℝ (Fin d)) (S : Finset ι)
    {F G : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hFG : F ≤ G) :
    priceOn P S G ≤ priceOn P S F :=
  Finset.sum_le_sum fun i _ ↦ distSqToFlat_anti (P i) hFG

/-- Subset fitting price is monotone in the subset. -/
theorem priceOn_mono {ι : Type*} (P : ι → EuclideanSpace ℝ (Fin d)) {S T : Finset ι}
    (hST : S ⊆ T) (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    priceOn P S F ≤ priceOn P T F :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun i _ _ ↦ distSqToFlat_nonneg (P i) F

/-- Fitting price splits additively across a subset `S` and its complement `T \ S`. -/
theorem priceOn_add_sdiff {ι : Type*} [DecidableEq ι] (P : ι → EuclideanSpace ℝ (Fin d))
    {S T : Finset ι} (hST : S ⊆ T) (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    priceOn P S F + priceOn P (T \ S) F = priceOn P T F := by
  simp only [priceOn]
  have h := Finset.sum_sdiff_eq_sub (f := fun i ↦ distSqToFlat (P i) F) hST
  linarith

/-- Pythagorean price identity (`\lemlab{flat:extract}`): for `G ≤ F`,
`μ_G(P) = μ_F(P) + μ_G(proj_F(P))`. -/
theorem price_eq_add_price_proj {ι : Type*} [Fintype ι] (P : ι → EuclideanSpace ℝ (Fin d))
    {G F : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hGF : G ≤ F) :
    price P G = price P F + price (fun i ↦ F.starProjection (P i)) G := by
  simp only [price, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ distSqToFlat_eq_add_of_le hGF (P i)

/-- Reindexing a point family by an equivalence preserves fitting price. -/
theorem price_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (P : ι → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    price (P ∘ e) F = price P F := by
  simp only [price, Function.comp_apply]
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

end FlatDistances

/-! ### Matrix–point-set bridge and optimal $k$-flat via SVD -/

section MatrixBridge

variable {n d : ℕ}

/-- The `n × d` matrix whose `i`-th row is the point `P i ∈ ℝ^d`. -/
def matrixOfPoints (P : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun i j ↦ P i j

/-- Entry `(i, j)` of `matrixOfPoints P` is the `j`-th coordinate of `P i`. -/
@[simp]
theorem matrixOfPoints_apply (P : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) (j : Fin d) :
    matrixOfPoints P i j = P i j := by rfl

/-- The `n` points in `ℝ^d` given by the rows of an `n × d` matrix `M`. -/
def pointsOfMatrix (M : Matrix (Fin n) (Fin d) ℝ) : Fin n → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ WithLp.toLp 2 (M i)

/-- Coordinate `j` of `pointsOfMatrix M i` is the matrix entry `M i j`. -/
@[simp]
theorem pointsOfMatrix_apply (M : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) (j : Fin d) :
    pointsOfMatrix M i j = M i j := by rfl

@[simp]
theorem pointsOfMatrix_matrixOfPoints (P : Fin n → EuclideanSpace ℝ (Fin d)) :
    pointsOfMatrix (matrixOfPoints P) = P := by
  ext i j
  rfl

@[simp]
theorem matrixOfPoints_pointsOfMatrix (M : Matrix (Fin n) (Fin d) ℝ) :
    matrixOfPoints (pointsOfMatrix M) = M := by
  ext i j
  rfl

/-- The `n × d` matrix obtained by projecting each point `P i` orthogonally onto a flat `F`. -/
noncomputable def projMatrix (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : Matrix (Fin n) (Fin d) ℝ :=
  matrixOfPoints fun i ↦ F.starProjection (P i)

/-- The row space of an `n × d` real matrix as a linear subspace of `EuclideanSpace ℝ (Fin d)`. -/
def rowSpace (B : Matrix (Fin n) (Fin d) ℝ) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℝ (Set.range (pointsOfMatrix B))

/-- The row space of `B` equals the span of its rows `pointsOfMatrix B`. -/
theorem rowSpace_eq_span (B : Matrix (Fin n) (Fin d) ℝ) :
    rowSpace B = Submodule.span ℝ (Set.range (pointsOfMatrix B)) := by rfl

/-- Squared Frobenius norm of a matrix equals the sum of squared Euclidean norms of its rows. -/
theorem frobenius_norm_sq_eq_sum_norm_sq (M : Matrix (Fin n) (Fin d) ℝ) :
    ‖M‖ ^ 2 = ∑ i : Fin n, ‖pointsOfMatrix M i‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin d, ‖M i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
  norm_num
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [pointsOfMatrix, Real.norm_eq_abs]

/-- Squared Frobenius distance between two point-set matrices equals the sum of squared Euclidean
row differences. -/
theorem frobenius_norm_sq_sub_eq_sum (P Q : Fin n → EuclideanSpace ℝ (Fin d)) :
    ‖matrixOfPoints P - matrixOfPoints Q‖ ^ 2 = ∑ i : Fin n, ‖P i - Q i‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_norm_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1

/-- Squared Frobenius approximation error of `projMatrix P F` equals the fitting price
`price P F`. -/
theorem frobenius_norm_sq_projMatrix_eq_price (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    ‖matrixOfPoints P - projMatrix P F‖ ^ 2 = price P F := by
  rw [projMatrix, frobenius_norm_sq_sub_eq_sum, price]
  rfl

/-- The dimension of `rowSpace B` equals `B.rank`. -/
theorem finrank_rowSpace_eq_rank (B : Matrix (Fin n) (Fin d) ℝ) :
    Module.finrank ℝ (rowSpace B) = B.rank := by
  let e : (Fin d → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm
  have hrange : rowSpace B = (LinearMap.range B.transpose.mulVecLin).map e.toLinearMap := by
    rw [rowSpace, Matrix.range_mulVecLin, Submodule.map_span]
    congr 1
    ext x
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨B i, ⟨i, ?_⟩, rfl⟩
      ext j
      simp [Matrix.transpose_apply]
    · rintro ⟨v, ⟨i, rfl⟩, rfl⟩
      refine ⟨i, ?_⟩
      ext j
      simp [e, pointsOfMatrix]
  rw [hrange, LinearEquiv.finrank_map_eq, ← Matrix.rank_transpose]
  rfl

/-- The rank of `projMatrix P F` is at most `finrank ℝ F`. -/
theorem rank_projMatrix_le (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    (projMatrix P F).rank ≤ Module.finrank ℝ F := by
  rw [← finrank_rowSpace_eq_rank]
  refine Submodule.finrank_mono ?_
  rw [rowSpace, Submodule.span_le]
  rintro x ⟨i, rfl⟩
  have h : pointsOfMatrix (projMatrix P F) i = F.starProjection (P i) := by
    ext j
    rfl
  rw [h]
  exact Submodule.starProjection_apply_mem F (P i)

/-- The fitting price to `rowSpace B` is at most the squared Frobenius error `‖M - B‖_F^2`. -/
theorem price_rowSpace_le_frobenius_norm_sq (P : Fin n → EuclideanSpace ℝ (Fin d))
    (B : Matrix (Fin n) (Fin d) ℝ) :
    price P (rowSpace B) ≤ ‖matrixOfPoints P - B‖ ^ 2 := by
  have hEq : matrixOfPoints (pointsOfMatrix B) = B := matrixOfPoints_pointsOfMatrix B
  rw [← hEq, frobenius_norm_sq_sub_eq_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact distSqToFlat_le_norm_sub_sq (P i) (rowSpace B)
    (Submodule.subset_span ⟨i, rfl⟩)

private theorem exists_intermediate_submodule {G F : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (hGF : G ≤ F) {k : ℕ} (hGk : Module.finrank ℝ G ≤ k) (hkF : k ≤ Module.finrank ℝ F) :
    ∃ H : Submodule ℝ (EuclideanSpace ℝ (Fin d)),
      G ≤ H ∧ H ≤ F ∧ Module.finrank ℝ H = k := by
  classical
  -- Extend `G` inside `F` by taking a complement `C` of `G` in `F` and a `(k - dim G)`-subspace
  -- of `C`.
  obtain ⟨C, hGC⟩ := Submodule.exists_isCompl (G.comap F.subtype)
  let C' : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := C.map F.subtype
  have hC'F : C' ≤ F := by
    rintro x ⟨y, -, rfl⟩
    exact y.2
  have hdisj : Disjoint G C' := by
    rw [Submodule.disjoint_def]
    intro x hxG hxC'
    rcases hxC' with ⟨y, hyC, rfl⟩
    have hyG : y ∈ G.comap F.subtype := hxG
    have hy0 : y = 0 := Submodule.disjoint_def.1 hGC.disjoint y hyG hyC
    simp [hy0]
  have hsup : G ⊔ C' = F := by
    apply le_antisymm (sup_le hGF hC'F)
    intro x hxF
    have hmem : (⟨x, hxF⟩ : F) ∈ (G.comap F.subtype) ⊔ C := by
      rw [hGC.sup_eq_top]
      trivial
    rcases Submodule.mem_sup.1 hmem with ⟨u, hu, v, hv, huv⟩
    refine Submodule.mem_sup.2 ⟨u.1, hu, v.1, ⟨v, hv, rfl⟩, ?_⟩
    exact congrArg Subtype.val huv
  have hdim : Module.finrank ℝ G + Module.finrank ℝ C' = Module.finrank ℝ F := by
    have := Submodule.finrank_sup_add_finrank_inf_eq G C'
    rw [hsup, hdisj.eq_bot, finrank_bot, add_zero] at this
    exact this.symm
  let bC := Module.finBasis ℝ C'
  let m := k - Module.finrank ℝ G
  have hm : m ≤ Module.finrank ℝ C' := by omega
  let S : Set (EuclideanSpace ℝ (Fin d)) :=
    Set.range fun i : Fin m ↦ (bC ⟨i.1, lt_of_lt_of_le i.2 hm⟩ : EuclideanSpace ℝ (Fin d))
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ S
  have hWC' : W ≤ C' := by
    rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    exact (bC _).2
  have hli : LinearIndependent ℝ
      (fun i : Fin m ↦ (bC ⟨i.1, lt_of_lt_of_le i.2 hm⟩ : EuclideanSpace ℝ (Fin d))) := by
    have hsub : LinearIndependent ℝ (fun i : Fin m ↦ bC ⟨i.1, lt_of_lt_of_le i.2 hm⟩) :=
      bC.linearIndependent.comp (fun i : Fin m ↦ ⟨i.1, lt_of_lt_of_le i.2 hm⟩)
        (fun i j hij ↦ Fin.ext (by simpa using congrArg Fin.val hij))
    exact hsub.map' C'.subtype (Submodule.ker_subtype C')
  have hdimW : Module.finrank ℝ W = m := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hdisjGW : Disjoint G W := hdisj.mono_right hWC'
  refine ⟨G ⊔ W, le_sup_left, sup_le hGF (hWC'.trans hC'F), ?_⟩
  have := Submodule.finrank_sup_add_finrank_inf_eq G W
  rw [hdisjGW.eq_bot, finrank_bot, add_zero, hdimW] at this
  omega

/-- Extend a subspace `G ≤ F` inside `F` to dimension `k` whenever `finrank ℝ G ≤ k ≤ finrank ℝ F`.
Otherwise returns `G`. -/
noncomputable def extendFlatIn (G F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact
    if h : G ≤ F ∧ Module.finrank ℝ G ≤ k ∧ k ≤ Module.finrank ℝ F then
      (exists_intermediate_submodule h.1 h.2.1 h.2.2).choose
    else
      G

/-- `G ≤ extendFlatIn G F k`. -/
theorem le_extendFlatIn (G F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    G ≤ extendFlatIn G F k := by
  classical
  simp only [extendFlatIn]
  split_ifs with h
  · exact (exists_intermediate_submodule h.1 h.2.1 h.2.2).choose_spec.1
  · exact le_rfl

/-- If `G ≤ F`, then `extendFlatIn G F k ≤ F`. -/
theorem extendFlatIn_le {G F : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hGF : G ≤ F) (k : ℕ) :
    extendFlatIn G F k ≤ F := by
  classical
  simp only [extendFlatIn]
  split_ifs with h
  · exact (exists_intermediate_submodule h.1 h.2.1 h.2.2).choose_spec.2.1
  · exact hGF

/-- If `G ≤ F` and `finrank ℝ G ≤ k ≤ finrank ℝ F`, then `extendFlatIn G F k` has dimension `k`. -/
theorem finrank_extendFlatIn {G F : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hGF : G ≤ F)
    {k : ℕ} (hGk : Module.finrank ℝ G ≤ k) (hkF : k ≤ Module.finrank ℝ F) :
    Module.finrank ℝ (extendFlatIn G F k) = k := by
  classical
  have h : G ≤ F ∧ Module.finrank ℝ G ≤ k ∧ k ≤ Module.finrank ℝ F := ⟨hGF, hGk, hkF⟩
  have hEq : extendFlatIn G F k = (exists_intermediate_submodule h.1 h.2.1 h.2.2).choose := by
    simp [extendFlatIn, h]
  rw [hEq]
  exact (exists_intermediate_submodule h.1 h.2.1 h.2.2).choose_spec.2.2

/-- If `finrank ℝ G ≤ k`, then `finrank ℝ (extendFlatIn G F k) ≤ k`. -/
theorem finrank_extendFlatIn_le (G F : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    {k : ℕ} (hGk : Module.finrank ℝ G ≤ k) :
    Module.finrank ℝ (extendFlatIn G F k) ≤ k := by
  classical
  by_cases h : G ≤ F ∧ Module.finrank ℝ G ≤ k ∧ k ≤ Module.finrank ℝ F
  · have hEq : extendFlatIn G F k = (exists_intermediate_submodule h.1 h.2.1 h.2.2).choose := by
      simp [extendFlatIn, h]
    rw [hEq]
    exact le_of_eq (exists_intermediate_submodule h.1 h.2.1 h.2.2).choose_spec.2.2
  · have hEq : extendFlatIn G F k = G := by
      simp [extendFlatIn, h]
    rw [hEq]
    exact hGk

/-- Optimal $k$-flat fitting price `μ_opt(P, k)`, equal by Eckart–Young–Mirsky to the tail sum
of squared singular values of `matrixOfPoints P`. -/
noncomputable def optPrice (P : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ) : ℝ :=
  ∑ j : Fin (min n d), if k ≤ (j : ℕ) then Matrix.OrderedSVD.singVal (matrixOfPoints P) j ^ 2 else 0

/-- `optPrice P k` equals the tail sum of squared singular values of `matrixOfPoints P`. -/
theorem optPrice_eq_sum (P : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    optPrice P k = ∑ j : Fin (min n d),
      if k ≤ (j : ℕ) then Matrix.OrderedSVD.singVal (matrixOfPoints P) j ^ 2 else 0 := by rfl

/-- Optimal $k$-flat `F_opt` for `P`, obtained from the row space of `truncSVD (matrixOfPoints P) k`
extended to dimension `k` when `k ≤ d`. -/
noncomputable def optFlat (P : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  extendFlatIn (rowSpace (Matrix.OrderedSVD.truncSVD (matrixOfPoints P) k)) ⊤ k

/-- `optPrice P k` is nonnegative. -/
theorem optPrice_nonneg (P : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    0 ≤ optPrice P k :=
  Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity

/-- The dimension of `optFlat P k` is at most `k`. -/
theorem finrank_optFlat_le (P : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Module.finrank ℝ (optFlat P k) ≤ k := by
  refine finrank_extendFlatIn_le _ _ ?_
  rw [finrank_rowSpace_eq_rank]
  exact Matrix.OrderedSVD.rank_truncSVD_le (matrixOfPoints P) k

/-- When `k ≤ d`, `optFlat P k` has dimension exactly `k`. -/
theorem finrank_optFlat (P : Fin n → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hkd : k ≤ d) :
    Module.finrank ℝ (optFlat P k) = k := by
  refine finrank_extendFlatIn le_top ?_ ?_
  · rw [finrank_rowSpace_eq_rank]
    exact Matrix.OrderedSVD.rank_truncSVD_le (matrixOfPoints P) k
  · simpa [finrank_top, finrank_euclideanSpace_fin] using hkd

/-- Any flat `F` of dimension at most `k` has fitting price at least `optPrice P k`. -/
theorem optPrice_le_price (P : Fin n → EuclideanSpace ℝ (Fin d))
    {F : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {k : ℕ} (hF : Module.finrank ℝ F ≤ k) :
    optPrice P k ≤ price P F := by
  rw [← frobenius_norm_sq_projMatrix_eq_price]
  exact Matrix.OrderedSVD.tail_sum_sq_singVal_le_frobenius_norm_sub_sq_of_rank_le
    (matrixOfPoints P) (projMatrix P F) ((rank_projMatrix_le P F).trans hF)

/-- `optFlat P k` attains the exact optimal fitting price `optPrice P k`. -/
theorem price_optFlat_eq_optPrice (P : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    price P (optFlat P k) = optPrice P k := by
  apply le_antisymm
  · calc price P (optFlat P k)
        ≤ price P (rowSpace (Matrix.OrderedSVD.truncSVD (matrixOfPoints P) k)) :=
          price_anti P (le_extendFlatIn _ _ _)
      _ ≤ ‖matrixOfPoints P - Matrix.OrderedSVD.truncSVD (matrixOfPoints P) k‖ ^ 2 :=
          price_rowSpace_le_frobenius_norm_sq P _
      _ = optPrice P k := Matrix.OrderedSVD.frobenius_norm_sub_truncSVD_sq (matrixOfPoints P) k
  · exact optPrice_le_price P (finrank_optFlat_le P k)

/-- `optPrice P k` is the exact minimum of `price P F` over all subspaces `F` of dimension `≤ k`. -/
theorem isLeast_optPrice_le (P : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    IsLeast {t : ℝ | ∃ F : Submodule ℝ (EuclideanSpace ℝ (Fin d)),
      Module.finrank ℝ F ≤ k ∧ t = price P F} (optPrice P k) := by
  refine ⟨⟨optFlat P k, finrank_optFlat_le P k, (price_optFlat_eq_optPrice P k).symm⟩, ?_⟩
  rintro t ⟨F, hF, rfl⟩
  exact optPrice_le_price P hF

/-- When `k ≤ d`, `optPrice P k` is the exact minimum of `price P F` over all `k`-flats `F`. -/
theorem isLeast_optPrice_eq (P : Fin n → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hkd : k ≤ d) :
    IsLeast {t : ℝ | ∃ F : Submodule ℝ (EuclideanSpace ℝ (Fin d)),
      Module.finrank ℝ F = k ∧ t = price P F} (optPrice P k) := by
  refine ⟨⟨optFlat P k, finrank_optFlat P hkd, (price_optFlat_eq_optPrice P k).symm⟩, ?_⟩
  rintro t ⟨F, hF, rfl⟩
  exact optPrice_le_price P hF.le

/-- `optPrice P k` equals the Eckart–Young–Mirsky optimal squared Frobenius error for
`matrixOfPoints P`. -/
theorem isLeast_frobenius_sq_optPrice (P : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    IsLeast {t : ℝ | ∃ B : Matrix (Fin n) (Fin d) ℝ,
      B.rank ≤ k ∧ t = ‖matrixOfPoints P - B‖ ^ 2} (optPrice P k) :=
  Matrix.OrderedSVD.eckart_young_frobenius (matrixOfPoints P) k

/-- Restricting to a subset of points does not increase `optPrice`. -/
theorem optPrice_comp_emb_le {m : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin d))
    (f : Fin m ↪ Fin n) (k : ℕ) :
    optPrice (P ∘ f) k ≤ optPrice P k := by
  calc optPrice (P ∘ f) k
      ≤ price (P ∘ f) (optFlat P k) := optPrice_le_price (P ∘ f) (finrank_optFlat_le P k)
    _ = ∑ i : Fin m, distSqToFlat (P (f i)) (optFlat P k) := rfl
    _ = ∑ j ∈ Finset.univ.map f, distSqToFlat (P j) (optFlat P k) := by
        rw [Finset.sum_map]
    _ ≤ ∑ j : Fin n, distSqToFlat (P j) (optFlat P k) :=
        Finset.sum_le_univ_sum_of_nonneg fun j ↦ distSqToFlat_nonneg (P j) _
    _ = optPrice P k := price_optFlat_eq_optPrice P k

/-- `optPrice P k` is antitone in `k`. -/
theorem optPrice_anti (P : Fin n → EuclideanSpace ℝ (Fin d)) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    optPrice P k₂ ≤ optPrice P k₁ :=
  (optPrice_le_price P ((finrank_optFlat_le P k₁).trans h)).trans_eq
    (price_optFlat_eq_optPrice P k₁)

end MatrixBridge

/-! ### Section 2.3: Extracting the best $k$-flat inside another flat (`\lemlab{flat:extract}`) -/

section FlatExtract

variable {n d : ℕ}

/-- Real-RAM operation cost for computing projections/distances of `n` points in `ℝ^d` to a
`u`-flat. -/
@[expose] def projCost (n d u : ℕ) : ℕ :=
  n * d * (u + 1)

/-- `projCost n d u` is bounded by `n * d * (u + 1)`. -/
theorem projCost_le_mul (n d u : ℕ) : projCost n d u ≤ n * d * (u + 1) := le_rfl

/-- `projCost` is monotone in the flat dimension `u`. -/
theorem projCost_mono {n d u v : ℕ} (h : u ≤ v) : projCost n d u ≤ projCost n d v :=
  Nat.mul_le_mul_left (n * d) (Nat.add_le_add_right h 1)

/-- Real-RAM operation cost for extracting the best `k`-flat inside a `u`-flat via projection and
`u`-dimensional SVD (`O(N u + n u^2)` where `N = n d`, Lemma 2.2). -/
@[expose] def extractCost (n d u : ℕ) : ℕ :=
  projCost n d u + n * u ^ 2

/-- `extractCost` is monotone in the ambient flat dimension `u`. -/
theorem extractCost_mono {n d u v : ℕ} (h : u ≤ v) : extractCost n d u ≤ extractCost n d v :=
  Nat.add_le_add (projCost_mono h) (Nat.mul_le_mul_left n (Nat.pow_le_pow_left h 2))

/-- The best `k`-flat contained inside a flat `F` for approximating `P`, constructed by projecting
`P` onto `F` in an orthonormal basis of `F`, computing the rank-`k` truncated SVD in `ℝ^u`,
lifting its row space back into `F`, and extending inside `F` to dimension `k` when `k ≤ dim F`. -/
noncomputable def bestKFlatIn (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  let b := stdOrthonormalBasis ℝ F
  let P' : Fin n → EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) :=
    fun i ↦ b.repr (F.orthogonalProjectionOnto (P i))
  let G0 : Submodule ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) :=
    rowSpace (Matrix.OrderedSVD.truncSVD (matrixOfPoints P') k)
  let e : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    F.subtype.comp b.repr.symm.toLinearMap
  extendFlatIn (G0.map e) F k

/-- `bestKFlatIn P F k` lies inside `F`. -/
theorem bestKFlatIn_le (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    bestKFlatIn P F k ≤ F := by
  refine extendFlatIn_le ?_ k
  rintro x ⟨y, -, rfl⟩
  exact ((stdOrthonormalBasis ℝ F).repr.symm y).2

/-- The dimension of `bestKFlatIn P F k` is at most `k`. -/
theorem finrank_bestKFlatIn_le (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    Module.finrank ℝ (bestKFlatIn P F k) ≤ k := by
  refine finrank_extendFlatIn_le _ _ ?_
  calc Module.finrank ℝ _
      ≤ Module.finrank ℝ (rowSpace _) := Submodule.finrank_map_le _ _
    _ = (Matrix.OrderedSVD.truncSVD _ k).rank := finrank_rowSpace_eq_rank _
    _ ≤ k := Matrix.OrderedSVD.rank_truncSVD_le _ k

/-- When `k ≤ finrank ℝ F`, `bestKFlatIn P F k` has dimension exactly `k`. -/
theorem finrank_bestKFlatIn (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {k : ℕ} (hkF : k ≤ Module.finrank ℝ F) :
    Module.finrank ℝ (bestKFlatIn P F k) = k := by
  refine finrank_extendFlatIn ?_ ?_ hkF
  · rintro x ⟨y, -, rfl⟩
    exact ((stdOrthonormalBasis ℝ F).repr.symm y).2
  · calc Module.finrank ℝ _
        ≤ Module.finrank ℝ (rowSpace _) := Submodule.finrank_map_le _ _
      _ = (Matrix.OrderedSVD.truncSVD _ k).rank := finrank_rowSpace_eq_rank _
      _ ≤ k := Matrix.OrderedSVD.rank_truncSVD_le _ k

private theorem distSqToFlat_isometry_image
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (H : Submodule ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ F))))
    (x : F) :
    let b := stdOrthonormalBasis ℝ F
    let e : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      F.subtype.comp b.repr.symm.toLinearMap
    distSqToFlat (x : EuclideanSpace ℝ (Fin d)) (H.map e) =
      distSqToFlat (b.repr x) H := by
  intro b e
  have he_norm : ∀ v, ‖e v‖ = ‖v‖ := fun v ↦ by
    change ‖(b.repr.symm v : EuclideanSpace ℝ (Fin d))‖ = ‖v‖
    rw [Submodule.norm_coe, b.repr.symm.norm_map]
  have hx : (x : EuclideanSpace ℝ (Fin d)) = e (b.repr x) := by
    change (x : EuclideanSpace ℝ (Fin d)) = (b.repr.symm (b.repr x) : EuclideanSpace ℝ (Fin d))
    simp
  suffices hdist : distToFlat (x : EuclideanSpace ℝ (Fin d)) (H.map e) =
      distToFlat (b.repr x) H by
    simp only [distSqToFlat, hdist]
  apply le_antisymm
  · have hmem : e (H.starProjection (b.repr x)) ∈ H.map e :=
      ⟨H.starProjection (b.repr x), Submodule.starProjection_apply_mem H _, rfl⟩
    calc distToFlat (x : EuclideanSpace ℝ (Fin d)) (H.map e)
        ≤ ‖(x : EuclideanSpace ℝ (Fin d)) - e (H.starProjection (b.repr x))‖ :=
          distToFlat_le_norm_sub _ _ hmem
      _ = ‖e (b.repr x - H.starProjection (b.repr x))‖ := by rw [map_sub, ← hx]
      _ = ‖b.repr x - H.starProjection (b.repr x)‖ := he_norm _
  · rcases Submodule.starProjection_apply_mem (H.map e) (x : EuclideanSpace ℝ (Fin d)) with
      ⟨y, hyH, hyEq⟩
    calc distToFlat (b.repr x) H
        ≤ ‖b.repr x - y‖ := distToFlat_le_norm_sub _ _ hyH
      _ = ‖e (b.repr x - y)‖ := (he_norm _).symm
      _ = ‖(x : EuclideanSpace ℝ (Fin d)) - (H.map e).starProjection x‖ := by
          rw [map_sub, ← hx, hyEq]

/-- **Lemma 2.2 (`\lemlab{flat:extract}`):** `bestKFlatIn P F k` minimizes `price P G` over all
subspaces `G ≤ F` of dimension at most `k`. -/
theorem bestKFlatIn_price_le (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (k : ℕ)
    {G : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hGF : G ≤ F) (hGk : Module.finrank ℝ G ≤ k) :
    price P (bestKFlatIn P F k) ≤ price P G := by
  let b := stdOrthonormalBasis ℝ F
  let P' : Fin n → EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) :=
    fun i ↦ b.repr (F.orthogonalProjectionOnto (P i))
  let G0 : Submodule ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) :=
    rowSpace (Matrix.OrderedSVD.truncSVD (matrixOfPoints P') k)
  let e : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    F.subtype.comp b.repr.symm.toLinearMap
  have h1 : price P (bestKFlatIn P F k) ≤ price P (G0.map e) :=
    price_anti P (le_extendFlatIn (G0.map e) F k)
  have hG0F : G0.map e ≤ F := by
    rintro x ⟨y, -, rfl⟩
    exact (b.repr.symm y).2
  have hproj_G0 : price (fun i ↦ F.starProjection (P i)) (G0.map e) = price P' G0 := by
    simp only [price]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact distSqToFlat_isometry_image F G0 (F.orthogonalProjectionOnto (P i))
  -- Pull `G ≤ F` back to a subspace `G' ≤ ℝ^(dim F)` of dimension `≤ k`.
  let G' : Submodule ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) :=
    (G.comap F.subtype).map b.repr.toLinearMap
  have hG'_map : G'.map e = G := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa [e] using hz
    · intro hxG
      refine ⟨b.repr ⟨x, hGF hxG⟩, ⟨⟨x, hGF hxG⟩, hxG, rfl⟩, ?_⟩
      simp [e]
  have hG'_dim : Module.finrank ℝ G' ≤ k := by
    rw [LinearEquiv.finrank_map_eq]
    have hle : Module.finrank ℝ (G.comap F.subtype) ≤ Module.finrank ℝ G := by
      have hmap : (G.comap F.subtype).map F.subtype = G := by
        ext x
        exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨⟨x, hGF hx⟩, hx, rfl⟩⟩
      have hfin := Submodule.finrank_map_subtype_eq F (G.comap F.subtype)
      rw [hmap] at hfin
      exact hfin.symm.le
    exact hle.trans hGk
  have hproj_G : price (fun i ↦ F.starProjection (P i)) G = price P' G' := by
    rw [← hG'_map]
    simp only [price]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact distSqToFlat_isometry_image F G' (F.orthogonalProjectionOnto (P i))
  have hopt : price P' G0 ≤ price P' G' := by
    calc price P' G0
        ≤ ‖matrixOfPoints P' - Matrix.OrderedSVD.truncSVD (matrixOfPoints P') k‖ ^ 2 :=
          price_rowSpace_le_frobenius_norm_sq P' _
      _ = optPrice P' k := Matrix.OrderedSVD.frobenius_norm_sub_truncSVD_sq (matrixOfPoints P') k
      _ ≤ price P' G' := optPrice_le_price P' hG'_dim
  calc price P (bestKFlatIn P F k)
      ≤ price P (G0.map e) := h1
    _ = price P F + price (fun i ↦ F.starProjection (P i)) (G0.map e) :=
        price_eq_add_price_proj P hG0F
    _ = price P F + price P' G0 := by rw [hproj_G0]
    _ ≤ price P F + price P' G' := by linarith
    _ = price P F + price (fun i ↦ F.starProjection (P i)) G := by rw [hproj_G]
    _ = price P G := (price_eq_add_price_proj P hGF).symm

/-- **Lemma 2.2 (`\lemlab{flat:extract}`):** When `k ≤ dim F`, `bestKFlatIn P F k` attains the
exact minimum of `price P G` over all `k`-flats `G ⊆ F`. -/
theorem isLeast_price_bestKFlatIn (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {k : ℕ} (hkF : k ≤ Module.finrank ℝ F) :
    IsLeast {t : ℝ | ∃ G ≤ F, Module.finrank ℝ G = k ∧ t = price P G}
      (price P (bestKFlatIn P F k)) := by
  refine ⟨⟨bestKFlatIn P F k, bestKFlatIn_le P F k, finrank_bestKFlatIn P F hkF, rfl⟩, ?_⟩
  rintro t ⟨G, hGF, hGk, rfl⟩
  exact bestKFlatIn_price_le P F k hGF hGk.le

/-- Any flat `F` admits `extractCost n d (dim F) ≤ 2 * n * d * (dim F + 1)`, since `dim F ≤ d`. -/
theorem extractCost_le_of_le_dim {u : ℕ} (hud : u ≤ d) :
    extractCost n d u ≤ 2 * n * d * (u + 1) := by
  simp only [extractCost, projCost]
  have h1 : n * u ^ 2 ≤ n * d * (u + 1) := by
    calc n * u ^ 2 = n * (u * u) := by ring
      _ ≤ n * (d * (u + 1)) := Nat.mul_le_mul_left n (Nat.mul_le_mul hud (Nat.le_succ u))
      _ = n * d * (u + 1) := by ring
  calc n * d * (u + 1) + n * u ^ 2 ≤ n * d * (u + 1) + n * d * (u + 1) := Nat.add_le_add_left h1 _
    _ = 2 * n * d * (u + 1) := by ring

end FlatExtract

/-! ### Section 2.5: Convexity, line extrapolation (`\lemlab{distance:2}`), and $k$-flat
extraction (`\lemlab{extract:k:flat}`) -/

section AdditionalTools

variable {n d : ℕ}

/-- **Lemma 2.7(i) (`\lemlab{distance:2}`):** For any flat `F` and `0 ≤ β ≤ 1`,
`d_F^2(β x + (1 - β) y) ≤ β d_F^2(x) + (1 - β) d_F^2(y)`. -/
theorem distSqToFlat_convex (F : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (x y : EuclideanSpace ℝ (Fin d)) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    distSqToFlat (β • x + (1 - β) • y) F ≤
      β * distSqToFlat x F + (1 - β) * distSqToFlat y F := by
  let Pperp : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.id - F.starProjection.toLinearMap
  have hval : ∀ z, distSqToFlat z F = ‖Pperp z‖ ^ 2 := fun z ↦ rfl
  rw [hval, hval, hval, map_add, map_smul, map_smul]
  set u := Pperp x
  set v := Pperp y
  have hdiff : β * ‖u‖ ^ 2 + (1 - β) * ‖v‖ ^ 2 - ‖β • u + (1 - β) • v‖ ^ 2 =
      β * (1 - β) * ‖u - v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg hβ0, Real.norm_of_nonneg (sub_nonneg.2 hβ1),
      inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    ring
  have hnn : 0 ≤ β * (1 - β) * ‖u - v‖ ^ 2 :=
    mul_nonneg (mul_nonneg hβ0 (sub_nonneg.2 hβ1)) (sq_nonneg _)
  linarith

/-- Convexity of `fun x ↦ distSqToFlat x F` as a `ConvexOn` predicate on `Set.univ`. -/
theorem convexOn_distSqToFlat (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    ConvexOn ℝ Set.univ (fun x ↦ distSqToFlat x F) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hb' : b = 1 - a := by linarith
  subst hb'
  simpa [smul_eq_mul] using distSqToFlat_convex F x y ha (by linarith)

/-- **Lemma 2.7(ii) (`\lemlab{distance:2}`):** If `z` lies on the line through `x` and `y` with
`‖x - z‖ ≤ k ‖x - y‖` (`1 ≤ k`), then `d_F^2(z) ≤ 9 k^2 max(d_F^2(x), d_F^2(y))`. -/
theorem distSqToFlat_line_le (F : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    {x y z : EuclideanSpace ℝ (Fin d)} {k : ℝ} (hk : 1 ≤ k)
    (hline : ∃ t : ℝ, z = x + t • (y - x)) (hdist : ‖x - z‖ ≤ k * ‖x - y‖) :
    distSqToFlat z F ≤ 9 * k ^ 2 * max (distSqToFlat x F) (distSqToFlat y F) := by
  rcases hline with ⟨t, rfl⟩
  let Pperp : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.id - F.starProjection.toLinearMap
  have hval : ∀ w, distToFlat w F = ‖Pperp w‖ := fun _ ↦ rfl
  have hvalSq : ∀ w, distSqToFlat w F = ‖Pperp w‖ ^ 2 := fun _ ↦ rfl
  set M := max (distToFlat x F) (distToFlat y F)
  have hM0 : 0 ≤ M := le_trans (distToFlat_nonneg x F) (le_max_left _ _)
  have hMx : ‖Pperp x‖ ≤ M := le_max_left _ _
  have hMy : ‖Pperp y‖ ≤ M := le_max_right _ _
  have hMsq : M ^ 2 = max (distSqToFlat x F) (distSqToFlat y F) := by
    simp only [M, distSqToFlat]
    rcases le_total (distToFlat x F) (distToFlat y F) with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (distToFlat_nonneg x F) h 2)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (distToFlat_nonneg y F) h 2)]
  rw [← hMsq]
  by_cases hxy : x = y
  · subst hxy
    simp only [sub_self, smul_zero, add_zero]
    have h1 : 1 ≤ 9 * k ^ 2 := by nlinarith
    calc distSqToFlat x F = ‖Pperp x‖ ^ 2 := rfl
      _ ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hMx 2
      _ ≤ 9 * k ^ 2 * M ^ 2 := by nlinarith [sq_nonneg M]
  · have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    have hxz : ‖x - (x + t • (y - x))‖ = |t| * ‖x - y‖ := by
      have : x - (x + t • (y - x)) = t • (x - y) := by
        rw [sub_add_eq_sub_sub, sub_self, zero_sub, ← smul_neg, neg_sub]
      rw [this, norm_smul, Real.norm_eq_abs]
    rw [hxz] at hdist
    have ht : |t| ≤ k := le_of_mul_le_mul_right hdist hxy_pos
    have hP : Pperp (x + t • (y - x)) = (1 - t) • Pperp x + t • Pperp y := by
      rw [map_add, map_smul, map_sub, sub_smul, one_smul, smul_sub]
      abel
    have hnorm : ‖Pperp (x + t • (y - x))‖ ≤ 3 * k * M := by
      calc ‖Pperp (x + t • (y - x))‖
          = ‖(1 - t) • Pperp x + t • Pperp y‖ := by rw [hP]
        _ ≤ ‖(1 - t) • Pperp x‖ + ‖t • Pperp y‖ := norm_add_le _ _
        _ = |1 - t| * ‖Pperp x‖ + |t| * ‖Pperp y‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ (1 + |t|) * M + |t| * M := by
            have habs : |1 - t| ≤ 1 + |t| := by
              calc |1 - t| = |1 + (-t)| := by ring_nf
                _ ≤ |1| + |-t| := abs_add_le _ _
                _ = 1 + |t| := by simp
            exact add_le_add (mul_le_mul habs hMx (norm_nonneg _) (by positivity))
              (mul_le_mul le_rfl hMy (norm_nonneg _) (abs_nonneg _))
        _ = (2 * |t| + 1) * M := by ring
        _ ≤ (3 * k) * M := mul_le_mul_of_nonneg_right (by linarith) hM0
    calc distSqToFlat (x + t • (y - x)) F
        = ‖Pperp (x + t • (y - x))‖ ^ 2 := rfl
      _ ≤ (3 * k * M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = 9 * k ^ 2 * M ^ 2 := by ring

/-- **Lemma 2.8 (`\lemlab{extract:k:flat}`):** If `μ_F(P) ≤ c · μ_opt(P, k)` with `1 ≤ c`, then
there exists a subspace `G ≤ F` of dimension at most `k` (and exactly `k` when `k ≤ dim F`) such
that `μ_G(P) ≤ 5 c · μ_opt(P, k)`. -/
theorem exists_kFlat_subset_price_le (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (k : ℕ) {c : ℝ} (hc : 1 ≤ c)
    (hF : price P F ≤ c * optPrice P k) :
    ∃ G ≤ F, Module.finrank ℝ G ≤ k ∧ price P G ≤ 5 * c * optPrice P k := by
  let Fopt := optFlat P k
  let G : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Fopt.map F.starProjection.toLinearMap
  have hGF : G ≤ F := by
    rintro x ⟨y, -, rfl⟩
    exact Submodule.starProjection_apply_mem F y
  have hGk : Module.finrank ℝ G ≤ k :=
    (Submodule.finrank_map_le _ _).trans (finrank_optFlat_le P k)
  refine ⟨G, hGF, hGk, ?_⟩
  -- For every `p' ∈ F`, projecting `proj_{Fopt}(p')` onto `F` lands in `G` and contracts distance.
  have hproj_le : price (fun i ↦ F.starProjection (P i)) G ≤
      price (fun i ↦ F.starProjection (P i)) Fopt := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    set p' := F.starProjection (P i)
    set q := Fopt.starProjection p'
    have hqG : F.starProjection q ∈ G := ⟨q, Submodule.starProjection_apply_mem Fopt p', rfl⟩
    have hp' : F.starProjection p' = p' :=
      Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem F (P i))
    have hdist : distToFlat p' G ≤ distToFlat p' Fopt := by
      calc distToFlat p' G ≤ ‖p' - F.starProjection q‖ := distToFlat_le_norm_sub p' G hqG
        _ = ‖F.starProjection (p' - q)‖ := by rw [map_sub, hp']
        _ ≤ ‖p' - q‖ := Submodule.norm_starProjection_apply_le F (p' - q)
        _ = distToFlat p' Fopt := rfl
    exact pow_le_pow_left₀ (distToFlat_nonneg p' G) hdist 2
  -- Triangle inequality + `(a + b)^2 ≤ 2(a^2 + b^2)` bounds `μ_{Fopt}(P')`.
  have hP'_opt : price (fun i ↦ F.starProjection (P i)) Fopt ≤
      2 * (price P F + price P Fopt) := by
    rw [price, price, price, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have htri : distToFlat (F.starProjection (P i)) Fopt ≤
        distToFlat (P i) F + distToFlat (P i) Fopt := by
      have := distToFlat_triangle (F.starProjection (P i)) (P i) Fopt
      rw [norm_sub_rev] at this
      exact this
    have hsq : distSqToFlat (F.starProjection (P i)) Fopt ≤
        (distToFlat (P i) F + distToFlat (P i) Fopt) ^ 2 :=
      pow_le_pow_left₀ (distToFlat_nonneg _ _) htri 2
    have h2 : (distToFlat (P i) F + distToFlat (P i) Fopt) ^ 2 ≤
        2 * (distSqToFlat (P i) F + distSqToFlat (P i) Fopt) := by
      simp only [distSqToFlat]
      nlinarith [sq_nonneg (distToFlat (P i) F - distToFlat (P i) Fopt)]
    exact hsq.trans h2
  have hopt_eq : price P Fopt = optPrice P k := price_optFlat_eq_optPrice P k
  have hopt_nn : 0 ≤ optPrice P k := optPrice_nonneg P k
  calc price P G
      = price P F + price (fun i ↦ F.starProjection (P i)) G := price_eq_add_price_proj P hGF
    _ ≤ price P F + price (fun i ↦ F.starProjection (P i)) Fopt := by linarith
    _ ≤ price P F + 2 * (price P F + price P Fopt) := by linarith
    _ = 3 * price P F + 2 * optPrice P k := by rw [hopt_eq]; ring
    _ ≤ 3 * (c * optPrice P k) + 2 * optPrice P k := by linarith
    _ ≤ 5 * c * optPrice P k := by nlinarith

/-- **Lemma 2.8 (`\lemlab{extract:k:flat}`)** exact-dimension version: when `k ≤ dim F`, the
extracted subspace `G ≤ F` has dimension exactly `k`. -/
theorem exists_kFlat_eq_dim_subset_price_le (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {k : ℕ} (hkF : k ≤ Module.finrank ℝ F)
    {c : ℝ} (hc : 1 ≤ c) (hF : price P F ≤ c * optPrice P k) :
    ∃ G ≤ F, Module.finrank ℝ G = k ∧ price P G ≤ 5 * c * optPrice P k := by
  obtain ⟨G, hGF, hGk, hprice⟩ := exists_kFlat_subset_price_le P F k hc hF
  refine ⟨extendFlatIn G F k, extendFlatIn_le hGF k, finrank_extendFlatIn hGF hGk hkF, ?_⟩
  exact (price_anti P (le_extendFlatIn G F k)).trans hprice

/-- Corollary combining Lemmas 2.2 and 2.8: `bestKFlatIn P F k` satisfies
`price P (bestKFlatIn P F k) ≤ 5 * c * optPrice P k`. -/
theorem price_bestKFlatIn_le_five_mul (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (k : ℕ) {c : ℝ} (hc : 1 ≤ c)
    (hF : price P F ≤ c * optPrice P k) :
    price P (bestKFlatIn P F k) ≤ 5 * c * optPrice P k := by
  obtain ⟨G, hGF, hGk, hprice⟩ := exists_kFlat_subset_price_le P F k hc hF
  exact (bestKFlatIn_price_le P F k hGF hGk).trans hprice

end AdditionalTools

/-! ### Geometric bridges for Remark 2.6 (`\remlab{slow:but:easy}`) and Remark 4.3 -/

section Remarks

variable {n d : ℕ}

/-- **Remark 2.6 (`\remlab{slow:but:easy}`, geometric step):** Turning a `k!`-approximate
`L_∞`-fitting affine `k`-subspace `A` into a linear subspace `F = span(A)` (by adjoining the
origin) produces a flat of dimension at most `k + 1` with `μ_F(P) ≤ n (k!)^2 μ_opt(P, k)`. -/
theorem lInftyApprox_to_l2Price_le (P : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (hn : 0 < n) (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) [Nonempty A]
    (hAdim : Module.finrank ℝ A.direction ≤ k)
    (hAapprox : ∀ i : Fin n, Metric.infDist (P i) (A : Set (EuclideanSpace ℝ (Fin d))) ≤
      (k.factorial : ℝ) *
        (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          fun j : Fin n ↦ distToFlat (P j) (optFlat P k))) :
    let F : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (A : Set _)
    Module.finrank ℝ F ≤ k + 1 ∧
      price P F ≤ (n : ℝ) * (k.factorial : ℝ) ^ 2 * optPrice P k := by
  intro F
  have hFdim : Module.finrank ℝ F ≤ k + 1 := by
    obtain ⟨⟨a0, ha0⟩⟩ := ‹Nonempty A›
    let L : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ {a0}
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := A.direction ⊔ L
    have hsub : F ≤ S := by
      rw [Submodule.span_le]
      intro x hx
      have hdiff : x - a0 ∈ A.direction := AffineSubspace.vsub_mem_direction hx ha0
      have hdecomp : x = (x - a0) + a0 := by abel
      rw [hdecomp]
      exact Submodule.add_mem_sup hdiff (Submodule.subset_span rfl)
    have hspan_le : Module.finrank ℝ L ≤ 1 := by
      by_cases h0 : a0 = 0
      · have hL : L = ⊥ := by simp [L, h0]
        rw [hL, finrank_bot]
        exact Nat.zero_le 1
      · exact le_of_eq (finrank_span_singleton h0)
    have hsup_le : Module.finrank ℝ S ≤ Module.finrank ℝ A.direction + Module.finrank ℝ L := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq A.direction L
      change Module.finrank ℝ S + Module.finrank ℝ ↥(A.direction ⊓ L) = _ at h
      omega
    calc Module.finrank ℝ F
        ≤ Module.finrank ℝ S := Submodule.finrank_mono hsub
      _ ≤ Module.finrank ℝ A.direction + Module.finrank ℝ L := hsup_le
      _ ≤ k + 1 := Nat.add_le_add hAdim hspan_le
  refine ⟨hFdim, ?_⟩
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set rInf := Finset.univ.sup' hne fun j : Fin n ↦ distToFlat (P j) (optFlat P k)
  have hrInf_nn : 0 ≤ rInf :=
    le_trans (distToFlat_nonneg _ _) (Finset.le_sup' (f := fun j : Fin n ↦
      distToFlat (P j) (optFlat P k)) (Finset.mem_univ (⟨0, hn⟩ : Fin n)))
  have hrInf_sq : rInf ^ 2 ≤ optPrice P k := by
    obtain ⟨j0, -, hj0⟩ := Finset.exists_mem_eq_sup' hne
      (fun j : Fin n ↦ distToFlat (P j) (optFlat P k))
    have hrInf_eq : rInf = distToFlat (P j0) (optFlat P k) := hj0
    rw [hrInf_eq, ← price_optFlat_eq_optPrice P k, price]
    exact Finset.single_le_sum (f := fun j ↦ distSqToFlat (P j) (optFlat P k))
      (fun j _ ↦ distSqToFlat_nonneg _ _) (Finset.mem_univ j0)
  have hAsubF : (A : Set (EuclideanSpace ℝ (Fin d))) ⊆ (F : Set (EuclideanSpace ℝ (Fin d))) :=
    Submodule.subset_span
  have hprice_i : ∀ i : Fin n, distSqToFlat (P i) F ≤ (k.factorial : ℝ) ^ 2 * rInf ^ 2 := by
    intro i
    have hdi : distToFlat (P i) F ≤ (k.factorial : ℝ) * rInf := by
      rw [distToFlat_eq_infDist]
      have hmono : Metric.infDist (P i) (F : Set _) ≤ Metric.infDist (P i) (A : Set _) :=
        Metric.infDist_le_infDist_of_subset hAsubF (Set.nonempty_coe_sort.1 ‹Nonempty A›)
      exact hmono.trans (hAapprox i)
    calc distSqToFlat (P i) F = (distToFlat (P i) F) ^ 2 := rfl
      _ ≤ ((k.factorial : ℝ) * rInf) ^ 2 := pow_le_pow_left₀ (distToFlat_nonneg _ _) hdi 2
      _ = (k.factorial : ℝ) ^ 2 * rInf ^ 2 := by ring
  calc price P F = ∑ i : Fin n, distSqToFlat (P i) F := rfl
    _ ≤ ∑ _i : Fin n, (k.factorial : ℝ) ^ 2 * rInf ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hprice_i i
    _ = (n : ℝ) * ((k.factorial : ℝ) ^ 2 * rInf ^ 2) := by simp
    _ ≤ (n : ℝ) * ((k.factorial : ℝ) ^ 2 * optPrice P k) := by gcongr
    _ = (n : ℝ) * (k.factorial : ℝ) ^ 2 * optPrice P k := by ring

/-- **Remark 4.3 (Frobenius norm bridge):** A `(1 + ε)`-approximate `k`-flat `F` yields, via row
projection `B = projMatrix P F`, a rank-`≤ k` matrix achieving `(1 + ε)`-approximation in both
squared and unsquared Frobenius norms relative to the exact Eckart–Young optimum. -/
theorem frobenius_norm_approx_of_sq_approx (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hFk : Module.finrank ℝ F ≤ k) (hprice : price P F ≤ (1 + ε) * optPrice P k) :
    let B := projMatrix P F
    B.rank ≤ k ∧
      ‖matrixOfPoints P - B‖ ^ 2 ≤ (1 + ε) * optPrice P k ∧
      ‖matrixOfPoints P - B‖ ≤ (1 + ε) * √(optPrice P k) ∧
      IsLeast {t : ℝ | ∃ C : Matrix (Fin n) (Fin d) ℝ,
        C.rank ≤ k ∧ t = ‖matrixOfPoints P - C‖} √(optPrice P k) := by
  intro B
  refine ⟨(rank_projMatrix_le P F).trans hFk, ?_, ?_,
    Matrix.OrderedSVD.eckart_young_frobenius_norm (matrixOfPoints P) k⟩
  · simpa [B, frobenius_norm_sq_projMatrix_eq_price] using hprice
  · have hsq : ‖matrixOfPoints P - B‖ ^ 2 ≤ (1 + ε) * optPrice P k := by
      simpa [B, frobenius_norm_sq_projMatrix_eq_price] using hprice
    have hsqrt_le : √(1 + ε) ≤ 1 + ε := by
      have h1 : 1 + ε ≤ (1 + ε) ^ 2 := by nlinarith
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by linarith))
    calc ‖matrixOfPoints P - B‖ = √(‖matrixOfPoints P - B‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √((1 + ε) * optPrice P k) := Real.sqrt_le_sqrt hsq
      _ = √(1 + ε) * √(optPrice P k) := Real.sqrt_mul (by linarith) _
      _ ≤ (1 + ε) * √(optPrice P k) :=
          mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)

end Remarks

end Papers.arxiv_1410_8802
