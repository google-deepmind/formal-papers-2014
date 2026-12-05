module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting-ting Feng and Gang Wu,
   "A theoretical contribution to the fast implementation of null linear discriminant analysis
   method using random matrix multiplication with scatter matrices", arXiv:1409.2579 (v1),
   https://arxiv.org/abs/1409.2579. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import TauCeti.Analysis.Matrix.CovariancePseudoInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Scatter Matrices, Ranks, and Fast Null LDA Counterexample

This module formalizes Section 1 of Ting-ting Feng and Gang Wu, *"A theoretical contribution to
the fast implementation of null linear discriminant analysis method using random matrix
multiplication with scatter matrices"* (`arXiv:1409.2579v1`), covering:

1. **Class partitions, counts, and centroids**: sample fibers `ldaClassMembers`, class
   cardinalities `ldaClassCount`, per-class centroids `ldaClassCentroid`, and global centroid
   `ldaGlobalCentroid`, together with centered zero-sum identities.
2. **Scatter matrices and ANOVA decomposition**: within-class scatter `withinScatter`,
   between-class factor `betweenFactor`, between-class scatter `betweenScatter`, total scatter
   `totalScatter`, the decomposition `S_T = S_W + S_B`
   (`totalScatter_eq_withinScatter_add_betweenScatter`), symmetry, positive semidefiniteness, and
   common kernel annihilation.
3. **Exact scatter matrix ranks under linearly independent samples**: `rank(S_T) = n - 1`,
   `rank(S_B) = c - 1`, `rank(B) = c - 1`, and `rank(S_W) = n - c` via centering-matrix
   factorizations `S_T = (X P_T)(X P_T)ᵀ`, `S_W = (X P_W)(X P_W)ᵀ`, and `S_B = (X P_B)(X P_B)ᵀ`.
4. **Null LDA orientation criteria and fast random-matrix orientation**: the two criteria
   `S_W W = 0` and `S_B W ≠ 0` (`IsNullLDAOrientation`), the generator `G = S_T⁺ S_B`
   (`nullLDAGenerator`), and the fast orientation formula `W = S_T⁺ S_B Y`
   (`fastNullLDAOrientation`), where `S_T⁺ = (totalScatter X).covariancePseudoInverse` is the
   unique Moore–Penrose pseudoinverse of the positive semidefinite scatter matrix `S_T`.
5. **Refutation of unrestricted random-matrix orientation**: both the literal centroid calculation
   of Remark 1 (`remark1_literal_calculation`, `remark1_exists_literal_sample`), the observation
   that the literal centroid pair forces linearly dependent training columns
   (`remark1_not_linearIndependent`), and a repaired full-rank counterexample with linearly
   independent columns satisfying every standing hypothesis of the paper
   (`remark1_repaired_counterexample`).

## Main declarations

- `Papers.«arxiv-1409.2579».ldaClassMembers`, `Papers.«arxiv-1409.2579».ldaClassCount`,
  `Papers.«arxiv-1409.2579».ldaClassCentroid`, `Papers.«arxiv-1409.2579».ldaGlobalCentroid`:
  class fibers, sample counts, and class/global centroids.
- `Papers.«arxiv-1409.2579».withinScatter`, `Papers.«arxiv-1409.2579».betweenFactor`,
  `Papers.«arxiv-1409.2579».betweenScatter`, `Papers.«arxiv-1409.2579».totalScatter`:
  within-class, between-class factor, between-class, and total scatter matrices.
- `Papers.«arxiv-1409.2579».totalScatter_eq_withinScatter_add_betweenScatter`: ANOVA scatter
  identity `S_T = S_W + S_B`.
- `Papers.«arxiv-1409.2579».totalScatter_mulVec_eq_zero_iff`,
  `Papers.«arxiv-1409.2579».withinScatter_mul_eq_zero_of_totalScatter_mul_eq_zero`,
  `Papers.«arxiv-1409.2579».betweenScatter_mul_eq_zero_of_totalScatter_mul_eq_zero`,
  `Papers.«arxiv-1409.2579».betweenFactor_transpose_mul_eq_zero_of_totalScatter_mul_eq_zero`:
  kernel splitting of `S_T` across `S_W`, `S_B`, and `Bᵀ`.
- `Papers.«arxiv-1409.2579».rank_totalScatter`, `Papers.«arxiv-1409.2579».rank_betweenScatter`,
  `Papers.«arxiv-1409.2579».rank_betweenFactor`, `Papers.«arxiv-1409.2579».rank_withinScatter`:
  exact ranks under linearly independent training samples.
- `Papers.«arxiv-1409.2579».IsNullLDAOrientation`, `Papers.«arxiv-1409.2579».nullLDAGenerator`,
  `Papers.«arxiv-1409.2579».fastNullLDAOrientation`: null LDA orientation predicate and
  Moore–Penrose random-projection orientation.
- `Papers.«arxiv-1409.2579».remark1Class`, `Papers.«arxiv-1409.2579».remark1HatE`,
  `Papers.«arxiv-1409.2579».remark1Y`, `Papers.«arxiv-1409.2579».remark1_literal_calculation`,
  `Papers.«arxiv-1409.2579».remark1_exists_literal_sample`,
  `Papers.«arxiv-1409.2579».remark1_not_linearIndependent`,
  `Papers.«arxiv-1409.2579».remark1_repaired_counterexample`: literal and full-column-rank
  counterexamples showing that unrestricted rank-`(c - 1)` matrices `Y` need not satisfy
  `S_B W ≠ 0`.

## Source correspondence

- `arXiv:1409.2579v1`, Section 1 (lines 116–137):
  `ldaClassMembers`, `ldaClassCount`, `sum_ldaClassCount`, `ldaClassCount_pos_of_surjective`,
  `ldaClassCentroid`, `ldaGlobalCentroid`, `withinScatter`, `betweenFactor`, `betweenScatter`,
  `betweenScatter_eq_betweenFactor_mul_transpose`, `totalScatter`,
  `totalScatter_eq_withinScatter_add_betweenScatter`, `rank_totalScatter`, `rank_betweenScatter`,
  `rank_betweenFactor`, `rank_withinScatter`.
- `arXiv:1409.2579v1`, Section 1, Equations (1.1)–(1.4), and Section 2 (line 221):
  `IsNullLDAOrientation`, `nullLDAGenerator`, `fastNullLDAOrientation`.
- `arXiv:1409.2579v1`, Section 1, Theorem 1 and Remark 1 (lines 166–193):
  `remark1Class`, `remark1HatE`, `remark1Y`, `remark1_literal_calculation`,
  `remark1_exists_literal_sample`, `remark1_not_linearIndependent`,
  `remark1_repaired_counterexample`.

## Formalization Notes

- Statement discrepancy in Remark 1 (`arXiv:1409.2579v1`, Section 1, lines 169–193): Remark 1
  illustrates the incompleteness of Theorem 1 (Theorem 3 of Sharma and Paliwal, 2012) on `n = 4`
  samples in `c = 2` classes by prescribing `μ₁ = (x₁ + x₂) / 2 = ê` and
  `μ₂ = (x₃ + x₄) / 2 = 2 ê`. As recorded in `remark1_not_linearIndependent`, the relation
  `2 (x₁ + x₂) - (x₃ + x₄) = 0` forces any such four-sample matrix `X` to have linearly dependent
  columns, departing from the standing assumption in Section 1 (line 137) that the `n` training
  vectors are linearly independent. All algebraic identities of Remark 1 hold verbatim for any
  sample realizing `(μ₁, μ₂) = (ê, 2 ê)` (`remark1_literal_calculation`), and
  `remark1_repaired_counterexample` provides a modified `d × 4` sample matrix (`4 ≤ d`)
  with linearly independent columns, `μ₁ = ê`, `(S_T.rank, S_B.rank, S_W.rank) = (3, 1, 2)`, and
  the same rank-`1` probe `Y = [0, α, 0, …, 0]ᵀ` yielding `S_B Y = 0` and `W = S_T⁺ S_B Y = 0`.
  See `Papers/arxiv-1409.2579/README.md` for full details.
-/

public section

open Matrix

namespace Papers.arxiv_1409_2579

/-! ### Class partition, counts, and centroids -/

section PartitionAndCentroids

/-- The finite set of sample indices in `Fin n` assigned by `cls : Fin n → Fin c` to class `j`. -/
@[expose] def ldaClassMembers {n c : ℕ} (cls : Fin n → Fin c) (j : Fin c) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ cls i = j)

/-- Definitional unfolding of `ldaClassMembers`. -/
theorem ldaClassMembers_def {n c : ℕ} (cls : Fin n → Fin c) (j : Fin c) :
    ldaClassMembers cls j = Finset.univ.filter (fun i ↦ cls i = j) := rfl

@[scoped simp, grind =]
theorem mem_ldaClassMembers_iff {n c : ℕ} {cls : Fin n → Fin c} {j : Fin c} {i : Fin n} :
    i ∈ ldaClassMembers cls j ↔ cls i = j := by
  simp [ldaClassMembers]

/-- Distinct class labels have disjoint sample index sets. -/
theorem disjoint_ldaClassMembers {n c : ℕ} (cls : Fin n → Fin c) {j₁ j₂ : Fin c}
    (h : j₁ ≠ j₂) : Disjoint (ldaClassMembers cls j₁) (ldaClassMembers cls j₂) :=
  Finset.disjoint_left.mpr fun _ hi₁ hi₂ ↦
    h ((mem_ldaClassMembers_iff.mp hi₁).symm.trans (mem_ldaClassMembers_iff.mp hi₂))

private lemma sum_ldaClassMembers {M : Type*} [AddCommMonoid M] {n c : ℕ}
    (cls : Fin n → Fin c) (f : Fin n → M) :
    ∑ j : Fin c, ∑ i ∈ ldaClassMembers cls j, f i = ∑ i : Fin n, f i :=
  Finset.sum_fiberwise_of_maps_to (fun i _ ↦ Finset.mem_univ (cls i)) f

/-- The number `n_j` of training samples belonging to class `j`. -/
@[expose] def ldaClassCount {n c : ℕ} (cls : Fin n → Fin c) (j : Fin c) : ℕ :=
  (ldaClassMembers cls j).card

/-- Definitional unfolding of `ldaClassCount`. -/
theorem ldaClassCount_def {n c : ℕ} (cls : Fin n → Fin c) (j : Fin c) :
    ldaClassCount cls j = (ldaClassMembers cls j).card := rfl

/-- The class sample counts sum to the total number of samples `n`. -/
@[scoped simp]
theorem sum_ldaClassCount {n c : ℕ} (cls : Fin n → Fin c) :
    ∑ j : Fin c, ldaClassCount cls j = n := by
  simp_rw [ldaClassCount_def, Finset.card_eq_sum_ones]
  rw [sum_ldaClassMembers, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one]

/-- Every class has at least one sample when the class assignment `cls` is surjective. -/
theorem ldaClassCount_pos_of_surjective {n c : ℕ} {cls : Fin n → Fin c}
    (hcls : Function.Surjective cls) (j : Fin c) : 0 < ldaClassCount cls j := by
  obtain ⟨i, hi⟩ := hcls j
  exact Finset.card_pos.mpr ⟨i, mem_ldaClassMembers_iff.mpr hi⟩

/-- The centroid `μ_j ∈ ℝ^d` of the `j`-th class for training matrix `X ∈ ℝ^{d × n}`. -/
@[expose] noncomputable def ldaClassCentroid {d n c : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (cls : Fin n → Fin c) (j : Fin c) : Fin d → ℝ :=
  (ldaClassCount cls j : ℝ)⁻¹ • ∑ i ∈ ldaClassMembers cls j, X.col i

/-- Definitional unfolding of `ldaClassCentroid`. -/
theorem ldaClassCentroid_def {d n c : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (cls : Fin n → Fin c) (j : Fin c) :
    ldaClassCentroid X cls j =
      (ldaClassCount cls j : ℝ)⁻¹ • ∑ i ∈ ldaClassMembers cls j, X.col i := rfl

@[scoped simp, grind =]
theorem ldaClassCentroid_apply {d n c : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (cls : Fin n → Fin c) (j : Fin c) (r : Fin d) :
    ldaClassCentroid X cls j r =
      (ldaClassCount cls j : ℝ)⁻¹ * ∑ i ∈ ldaClassMembers cls j, X r i := by
  simp [ldaClassCentroid]

/-- Scaling the `j`-th class centroid by `n_j` recovers the sum of columns in class `j` when
`cls` is surjective. -/
theorem ldaClassCount_smul_ldaClassCentroid {d n c : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    {cls : Fin n → Fin c} (hcls : Function.Surjective cls) (j : Fin c) :
    (ldaClassCount cls j : ℝ) • ldaClassCentroid X cls j =
      ∑ i ∈ ldaClassMembers cls j, X.col i := by
  have hpos : (ldaClassCount cls j : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ldaClassCount_pos_of_surjective hcls j).ne'
  rw [ldaClassCentroid_def, smul_smul, mul_inv_cancel₀ hpos, one_smul]

/-- Within each nonempty class, the centered deviations `x_i - μ_j` sum to zero. -/
theorem sum_within_sub_ldaClassCentroid_eq_zero {d n c : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    {cls : Fin n → Fin c} (hcls : Function.Surjective cls) (j : Fin c) :
    ∑ i ∈ ldaClassMembers cls j, (X.col i - ldaClassCentroid X cls j) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← ldaClassCount_def, ← Nat.cast_smul_eq_nsmul ℝ,
    ldaClassCount_smul_ldaClassCentroid X hcls j, sub_self]

/-- The global centroid `μ ∈ ℝ^d` of all `n` training columns of `X ∈ ℝ^{d × n}`. -/
@[expose] noncomputable def ldaGlobalCentroid {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    Fin d → ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, X.col i

/-- Definitional unfolding of `ldaGlobalCentroid`. -/
theorem ldaGlobalCentroid_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    ldaGlobalCentroid X = (n : ℝ)⁻¹ • ∑ i : Fin n, X.col i := rfl

@[scoped simp, grind =]
theorem ldaGlobalCentroid_apply {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (r : Fin d) :
    ldaGlobalCentroid X r = (n : ℝ)⁻¹ * ∑ i : Fin n, X r i := by
  simp [ldaGlobalCentroid]

/-- For `1 ≤ n`, the globally centered training columns `x_i - μ` sum to zero. -/
theorem sum_col_sub_ldaGlobalCentroid_eq_zero {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (hn : 1 ≤ n) : ∑ i : Fin n, (X.col i - ldaGlobalCentroid X) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, ldaGlobalCentroid_def, smul_smul, mul_inv_cancel₀ hn0, one_smul,
    sub_self]

/-- For `1 ≤ n` and surjective `cls`, the `n_j`-weighted class centroid deviations `μ_j - μ`
sum to zero. -/
theorem sum_ldaClassCount_smul_sub_ldaGlobalCentroid_eq_zero {d n c : ℕ}
    (X : Matrix (Fin d) (Fin n) ℝ) {cls : Fin n → Fin c} (hn : 1 ≤ n)
    (hcls : Function.Surjective cls) :
    ∑ j : Fin c, (ldaClassCount cls j : ℝ) •
      (ldaClassCentroid X cls j - ldaGlobalCentroid X) = 0 := by
  have hterm : ∀ j : Fin c,
      (ldaClassCount cls j : ℝ) • (ldaClassCentroid X cls j - ldaGlobalCentroid X) =
        ∑ i ∈ ldaClassMembers cls j, (X.col i - ldaGlobalCentroid X) := fun j ↦ by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← ldaClassCount_def, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_sub, ldaClassCount_smul_ldaClassCentroid X hcls j]
  simp_rw [hterm]
  rw [sum_ldaClassMembers]
  exact sum_col_sub_ldaGlobalCentroid_eq_zero X hn

end PartitionAndCentroids

/-! ### Scatter matrices, factorizations, ANOVA decomposition, and kernel annihilation -/

section ScatterMatrices

/-- The within-class scatter matrix
`S_W = ∑_j ∑_{i ∈ ω_j} (x_i - μ_j)(x_i - μ_j)ᵀ ∈ ℝ^{d × d}`. -/
@[expose] noncomputable def withinScatter {d n c : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (cls : Fin n → Fin c) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ j : Fin c, ∑ i ∈ ldaClassMembers cls j,
    vecMulVec (X.col i - ldaClassCentroid X cls j) (X.col i - ldaClassCentroid X cls j)

/-- Definitional unfolding of `withinScatter`. -/
theorem withinScatter_def {d n c : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (cls : Fin n → Fin c) :
    withinScatter X cls = ∑ j : Fin c, ∑ i ∈ ldaClassMembers cls j,
      vecMulVec (X.col i - ldaClassCentroid X cls j) (X.col i - ldaClassCentroid X cls j) := rfl

/-- The between-class scatter factor `B ∈ ℝ^{d × c}` with columns `√n_j (μ_j - μ)`. -/
@[expose] noncomputable def betweenFactor {d n c : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (cls : Fin n → Fin c) : Matrix (Fin d) (Fin c) ℝ :=
  Matrix.of fun r j ↦
    Real.sqrt (ldaClassCount cls j) * (ldaClassCentroid X cls j r - ldaGlobalCentroid X r)

/-- Definitional unfolding of `betweenFactor`. -/
theorem betweenFactor_def {d n c : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (cls : Fin n → Fin c) :
    betweenFactor X cls = Matrix.of fun r j ↦
      Real.sqrt (ldaClassCount cls j) *
        (ldaClassCentroid X cls j r - ldaGlobalCentroid X r) := rfl

@[scoped simp, grind =]
theorem betweenFactor_apply {d n c : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (cls : Fin n → Fin c) (r : Fin d) (j : Fin c) :
    betweenFactor X cls r j =
      Real.sqrt (ldaClassCount cls j) *
        (ldaClassCentroid X cls j r - ldaGlobalCentroid X r) := rfl

/-- The between-class scatter matrix
`S_B = ∑_j n_j (μ_j - μ)(μ_j - μ)ᵀ ∈ ℝ^{d × d}`. -/
@[expose] noncomputable def betweenScatter {d n c : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (cls : Fin n → Fin c) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ j : Fin c, (ldaClassCount cls j : ℝ) •
    vecMulVec (ldaClassCentroid X cls j - ldaGlobalCentroid X)
      (ldaClassCentroid X cls j - ldaGlobalCentroid X)

/-- Definitional unfolding of `betweenScatter`. -/
theorem betweenScatter_def {d n c : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (cls : Fin n → Fin c) :
    betweenScatter X cls = ∑ j : Fin c, (ldaClassCount cls j : ℝ) •
      vecMulVec (ldaClassCentroid X cls j - ldaGlobalCentroid X)
        (ldaClassCentroid X cls j - ldaGlobalCentroid X) := rfl

/-- Factorization `S_B = B Bᵀ` of the between-class scatter matrix through `betweenFactor`. -/
theorem betweenScatter_eq_betweenFactor_mul_transpose {d n c : ℕ}
    (X : Matrix (Fin d) (Fin n) ℝ) (cls : Fin n → Fin c) :
    betweenScatter X cls = betweenFactor X cls * (betweenFactor X cls)ᵀ := by
  ext r s
  rw [betweenScatter_def, Matrix.mul_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, vecMulVec_apply, Pi.sub_apply, smul_eq_mul, transpose_apply,
    betweenFactor_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsq : Real.sqrt (ldaClassCount cls j) * Real.sqrt (ldaClassCount cls j) =
      (ldaClassCount cls j : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
  calc
    (ldaClassCount cls j : ℝ) *
        ((ldaClassCentroid X cls j r - ldaGlobalCentroid X r) *
          (ldaClassCentroid X cls j s - ldaGlobalCentroid X s))
      = (Real.sqrt (ldaClassCount cls j) * Real.sqrt (ldaClassCount cls j)) *
          ((ldaClassCentroid X cls j r - ldaGlobalCentroid X r) *
            (ldaClassCentroid X cls j s - ldaGlobalCentroid X s)) := by rw [hsq]
    _ = Real.sqrt (ldaClassCount cls j) *
          (ldaClassCentroid X cls j r - ldaGlobalCentroid X r) *
          (Real.sqrt (ldaClassCount cls j) *
            (ldaClassCentroid X cls j s - ldaGlobalCentroid X s)) := by ring

/-- The total scatter matrix `S_T = ∑_i (x_i - μ)(x_i - μ)ᵀ ∈ ℝ^{d × d}`. -/
@[expose] noncomputable def totalScatter {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ i : Fin n, vecMulVec (X.col i - ldaGlobalCentroid X) (X.col i - ldaGlobalCentroid X)

/-- Definitional unfolding of `totalScatter`. -/
theorem totalScatter_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    totalScatter X =
      ∑ i : Fin n, vecMulVec (X.col i - ldaGlobalCentroid X) (X.col i - ldaGlobalCentroid X) := rfl

private noncomputable def totalCentering (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k ↦ (if i = k then (1 : ℝ) else 0) - (n : ℝ)⁻¹

private noncomputable def withinCentering {n c : ℕ} (cls : Fin n → Fin c) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k ↦
    (if i = k then (1 : ℝ) else 0) -
      if cls i = cls k then (ldaClassCount cls (cls k) : ℝ)⁻¹ else 0

private noncomputable def betweenCentering {n c : ℕ} (cls : Fin n → Fin c) :
    Matrix (Fin n) (Fin c) ℝ :=
  Matrix.of fun i j ↦
    Real.sqrt (ldaClassCount cls j) *
      ((if cls i = j then (ldaClassCount cls j : ℝ)⁻¹ else 0) - (n : ℝ)⁻¹)

private lemma mul_transpose_self_eq_sum_vecMulVec_col {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℝ) :
    M * Mᵀ = ∑ k : Fin m, vecMulVec (M.col k) (M.col k) := by
  ext r s
  rw [Matrix.mul_apply, Matrix.sum_apply]
  simp [vecMulVec_apply]

private lemma mul_totalCentering_apply {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (r : Fin d) (k : Fin n) :
    (X * totalCentering n) r k = X r k - ldaGlobalCentroid X r := by
  rw [Matrix.mul_apply]
  simp only [totalCentering, of_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ldaGlobalCentroid_apply]
  rw [← Finset.sum_mul, mul_comm]

private lemma totalScatter_eq_mul_transpose {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    totalScatter X = (X * totalCentering n) * (X * totalCentering n)ᵀ := by
  rw [mul_transpose_self_eq_sum_vecMulVec_col, totalScatter_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ext r s
  simp [mul_totalCentering_apply, vecMulVec_apply]

private lemma mul_withinCentering_apply {d n c : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (cls : Fin n → Fin c) (r : Fin d) (k : Fin n) :
    (X * withinCentering cls) r k = X r k - ldaClassCentroid X cls (cls k) r := by
  rw [Matrix.mul_apply]
  simp only [withinCentering, of_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ldaClassCentroid_apply,
    ldaClassMembers, Finset.sum_filter]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs
  · ring
  · exact (mul_zero _).symm

private lemma withinScatter_eq_mul_transpose {d n c : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (cls : Fin n → Fin c) :
    withinScatter X cls = (X * withinCentering cls) * (X * withinCentering cls)ᵀ := by
  rw [mul_transpose_self_eq_sum_vecMulVec_col, withinScatter_def,
    ← sum_ldaClassMembers cls (fun k ↦
      vecMulVec ((X * withinCentering cls).col k) ((X * withinCentering cls).col k))]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  have hcls_k : cls k = j := mem_ldaClassMembers_iff.mp hk
  ext r s
  simp [col_apply, mul_withinCentering_apply, hcls_k, vecMulVec_apply]

private lemma betweenFactor_eq_mul_betweenCentering {d n c : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (cls : Fin n → Fin c) :
    betweenFactor X cls = X * betweenCentering cls := by
  ext r j
  rw [betweenFactor_apply, Matrix.mul_apply]
  simp only [ldaClassCentroid_apply, ldaGlobalCentroid_apply, betweenCentering, of_apply,
    ldaClassMembers, Finset.sum_filter]
  calc
    Real.sqrt (ldaClassCount cls j) *
        ((ldaClassCount cls j : ℝ)⁻¹ * (∑ i : Fin n, if cls i = j then X r i else 0) -
          (n : ℝ)⁻¹ * ∑ i : Fin n, X r i)
      = Real.sqrt (ldaClassCount cls j) *
          ∑ i : Fin n,
            X r i * ((if cls i = j then (ldaClassCount cls j : ℝ)⁻¹ else 0) - (n : ℝ)⁻¹) := by
          congr 1
          simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
          congr 1
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs <;> ring
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i : Fin n,
          X r i * (Real.sqrt (ldaClassCount cls j) *
            ((if cls i = j then (ldaClassCount cls j : ℝ)⁻¹ else 0) - (n : ℝ)⁻¹)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma betweenScatter_eq_mul_transpose {d n c : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (cls : Fin n → Fin c) :
    betweenScatter X cls = (X * betweenCentering cls) * (X * betweenCentering cls)ᵀ := by
  rw [betweenScatter_eq_betweenFactor_mul_transpose, betweenFactor_eq_mul_betweenCentering]

/-- **ANOVA scatter decomposition**: when every class is nonempty (`cls` surjective), the total
scatter matrix splits as `S_T = S_W + S_B`. -/
theorem totalScatter_eq_withinScatter_add_betweenScatter {d n c : ℕ}
    (X : Matrix (Fin d) (Fin n) ℝ) {cls : Fin n → Fin c} (hcls : Function.Surjective cls) :
    totalScatter X = withinScatter X cls + betweenScatter X cls := by
  ext r s
  rw [totalScatter_def, withinScatter_def, betweenScatter_def, Matrix.add_apply]
  simp_rw [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Pi.sub_apply, col_apply,
    smul_eq_mul]
  rw [← sum_ldaClassMembers cls (fun i ↦ (X r i - ldaGlobalCentroid X r) *
    (X s i - ldaGlobalCentroid X s)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hzero := sum_within_sub_ldaClassCentroid_eq_zero X hcls j
  have hzr : ∑ i ∈ ldaClassMembers cls j, (X r i - ldaClassCentroid X cls j r) = 0 := by
    simpa [Finset.sum_apply] using congrFun hzero r
  have hzs : ∑ i ∈ ldaClassMembers cls j, (X s i - ldaClassCentroid X cls j s) = 0 := by
    simpa [Finset.sum_apply] using congrFun hzero s
  have hsplit : ∀ i : Fin n,
      (X r i - ldaGlobalCentroid X r) * (X s i - ldaGlobalCentroid X s) =
        (X r i - ldaClassCentroid X cls j r) * (X s i - ldaClassCentroid X cls j s) +
          ((X r i - ldaClassCentroid X cls j r) *
              (ldaClassCentroid X cls j s - ldaGlobalCentroid X s) +
            (ldaClassCentroid X cls j r - ldaGlobalCentroid X r) *
              (X s i - ldaClassCentroid X cls j s) +
            (ldaClassCentroid X cls j r - ldaGlobalCentroid X r) *
              (ldaClassCentroid X cls j s - ldaGlobalCentroid X s)) := fun _ ↦ by ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, hzr, hzs, zero_mul, mul_zero, add_zero, zero_add, Finset.sum_const,
    ← ldaClassCount_def, nsmul_eq_mul]

private lemma isSymm_self_mul_transpose {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℝ) :
    (M * Mᵀ).IsSymm := by
  simp [IsSymm, transpose_mul]

private lemma posSemidef_self_mul_transpose {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℝ) :
    (M * Mᵀ).PosSemidef := by
  simpa using posSemidef_self_mul_conjTranspose M

/-- The within-class scatter matrix `S_W` is symmetric. -/
theorem isSymm_withinScatter {d n c : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (cls : Fin n → Fin c) : (withinScatter X cls).IsSymm := by
  rw [withinScatter_eq_mul_transpose]
  exact isSymm_self_mul_transpose _

/-- The between-class scatter matrix `S_B` is symmetric. -/
theorem isSymm_betweenScatter {d n c : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (cls : Fin n → Fin c) : (betweenScatter X cls).IsSymm := by
  rw [betweenScatter_eq_betweenFactor_mul_transpose]
  exact isSymm_self_mul_transpose _

/-- The total scatter matrix `S_T` is symmetric. -/
theorem isSymm_totalScatter {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    (totalScatter X).IsSymm := by
  rw [totalScatter_eq_mul_transpose]
  exact isSymm_self_mul_transpose _

/-- The within-class scatter matrix `S_W` is positive semidefinite. -/
theorem posSemidef_withinScatter {d n c : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (cls : Fin n → Fin c) : (withinScatter X cls).PosSemidef := by
  rw [withinScatter_eq_mul_transpose]
  exact posSemidef_self_mul_transpose _

/-- The between-class scatter matrix `S_B` is positive semidefinite. -/
theorem posSemidef_betweenScatter {d n c : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (cls : Fin n → Fin c) : (betweenScatter X cls).PosSemidef := by
  rw [betweenScatter_eq_betweenFactor_mul_transpose]
  exact posSemidef_self_mul_transpose _

/-- The total scatter matrix `S_T` is positive semidefinite. -/
theorem posSemidef_totalScatter {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    (totalScatter X).PosSemidef := by
  rw [totalScatter_eq_mul_transpose]
  exact posSemidef_self_mul_transpose _

/-- For surjective `cls`, the null space of `S_T` is the intersection of the null spaces of
`S_W` and `S_B`. -/
theorem totalScatter_mulVec_eq_zero_iff {d n c : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {cls : Fin n → Fin c} (hcls : Function.Surjective cls) {v : Fin d → ℝ} :
    totalScatter X *ᵥ v = 0 ↔ withinScatter X cls *ᵥ v = 0 ∧ betweenScatter X cls *ᵥ v = 0 := by
  rw [totalScatter_eq_withinScatter_add_betweenScatter X hcls, add_mulVec]
  refine ⟨fun h ↦ ?_, fun ⟨hW, hB⟩ ↦ by rw [hW, hB, add_zero]⟩
  have hW_psd := posSemidef_withinScatter X cls
  have hB_psd := posSemidef_betweenScatter X cls
  have hW_nonneg : 0 ≤ star v ⬝ᵥ (withinScatter X cls *ᵥ v) := hW_psd.dotProduct_mulVec_nonneg v
  have hB_nonneg : 0 ≤ star v ⬝ᵥ (betweenScatter X cls *ᵥ v) := hB_psd.dotProduct_mulVec_nonneg v
  have hsum : star v ⬝ᵥ (withinScatter X cls *ᵥ v) +
      star v ⬝ᵥ (betweenScatter X cls *ᵥ v) = 0 := by
    rw [← dotProduct_add, h, dotProduct_zero]
  have hW0 : star v ⬝ᵥ (withinScatter X cls *ᵥ v) = 0 := by linarith
  have hB0 : star v ⬝ᵥ (betweenScatter X cls *ᵥ v) = 0 := by linarith
  exact ⟨hW_psd.dotProduct_mulVec_zero_iff.mp hW0, hB_psd.dotProduct_mulVec_zero_iff.mp hB0⟩

private lemma mul_col_eq_mulVec {m : Type*} {d k : ℕ} (A : Matrix (Fin k) (Fin d) ℝ)
    (M : Matrix (Fin d) m ℝ) (j : m) :
    (fun r ↦ (A * M) r j) = A *ᵥ (fun s ↦ M s j) := by
  ext r
  rw [Matrix.mul_apply, mulVec, dotProduct]

/-- Right-annihilation of `S_T` implies right-annihilation of `S_W` when `cls` is surjective. -/
theorem withinScatter_mul_eq_zero_of_totalScatter_mul_eq_zero {d n c : ℕ} {m : Type*}
    {X : Matrix (Fin d) (Fin n) ℝ} {cls : Fin n → Fin c} {M : Matrix (Fin d) m ℝ}
    (hcls : Function.Surjective cls) (hM : totalScatter X * M = 0) :
    withinScatter X cls * M = 0 := by
  ext r j
  have hcol : totalScatter X *ᵥ (fun s ↦ M s j) = 0 := by
    rw [← mul_col_eq_mulVec, hM]
    rfl
  exact congrFun ((totalScatter_mulVec_eq_zero_iff hcls).mp hcol).1 r

/-- Right-annihilation of `S_T` implies right-annihilation of `S_B` when `cls` is surjective. -/
theorem betweenScatter_mul_eq_zero_of_totalScatter_mul_eq_zero {d n c : ℕ} {m : Type*}
    {X : Matrix (Fin d) (Fin n) ℝ} {cls : Fin n → Fin c} {M : Matrix (Fin d) m ℝ}
    (hcls : Function.Surjective cls) (hM : totalScatter X * M = 0) :
    betweenScatter X cls * M = 0 := by
  ext r j
  have hcol : totalScatter X *ᵥ (fun s ↦ M s j) = 0 := by
    rw [← mul_col_eq_mulVec, hM]
    rfl
  exact congrFun ((totalScatter_mulVec_eq_zero_iff hcls).mp hcol).2 r

/-- Right-annihilation of `S_T` implies right-annihilation of `Bᵀ` when `cls` is surjective. -/
theorem betweenFactor_transpose_mul_eq_zero_of_totalScatter_mul_eq_zero {d n c : ℕ} {m : Type*}
    {X : Matrix (Fin d) (Fin n) ℝ} {cls : Fin n → Fin c} {M : Matrix (Fin d) m ℝ}
    (hcls : Function.Surjective cls) (hM : totalScatter X * M = 0) :
    (betweenFactor X cls)ᵀ * M = 0 := by
  have hBM : betweenScatter X cls * M = 0 :=
    betweenScatter_mul_eq_zero_of_totalScatter_mul_eq_zero hcls hM
  ext r j
  have hcol : ((betweenFactor X cls)ᵀᵀ * (betweenFactor X cls)ᵀ).mulVecLin (fun s ↦ M s j) = 0 := by
    rw [transpose_transpose, ← betweenScatter_eq_betweenFactor_mul_transpose, mulVecLin_apply,
      ← mul_col_eq_mulVec, hBM]
    rfl
  have hker : (fun s ↦ M s j) ∈ LinearMap.ker (betweenFactor X cls)ᵀ.mulVecLin := by
    rw [← ker_mulVecLin_transpose_mul_self]
    exact hcol
  rw [LinearMap.mem_ker, mulVecLin_apply, ← mul_col_eq_mulVec] at hker
  exact congrFun hker r

end ScatterMatrices

/-! ### Exact scatter matrix ranks under linearly independent samples -/

section ScatterRanks

private lemma rank_mul_of_linearIndependent_col {d n m : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    (hX : LinearIndependent ℝ X.col) (P : Matrix (Fin n) (Fin m) ℝ) :
    (X * P).rank = P.rank :=
  rank_mul_eq_right_of_rank_eq_card X P
    ((rank_eq_card_iff_mulVec_injective X).mpr (mulVec_injective_iff.mpr hX))

private lemma rank_mul_transpose_of_linearIndependent_col {d n m : ℕ}
    {X : Matrix (Fin d) (Fin n) ℝ} (hX : LinearIndependent ℝ X.col)
    (P : Matrix (Fin n) (Fin m) ℝ) :
    ((X * P) * (X * P)ᵀ).rank = P.rank := by
  rw [rank_self_mul_transpose, rank_mul_of_linearIndependent_col hX]

private lemma rank_totalCentering (n : ℕ) : (totalCentering n).rank = n - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.eq_zero_of_le_zero (rank_le_width _)
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    let e : Fin n → ℝ := fun _ ↦ 1
    have he_ne : e ≠ 0 := fun h ↦ one_ne_zero (congrFun h ⟨0, hn⟩)
    have hker : LinearMap.ker (totalCentering n).mulVecLin = ℝ ∙ e := by
      ext v
      rw [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_span_singleton]
      refine ⟨fun hv ↦ ⟨(n : ℝ)⁻¹ * ∑ k : Fin n, v k, ?_⟩, fun ⟨a, ha⟩ ↦ ?_⟩
      · ext i
        have hvi : (totalCentering n *ᵥ v) i = 0 := congrFun hv i
        simp only [mulVec, dotProduct, totalCentering, of_apply, sub_mul, Finset.sum_sub_distrib,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          ← Finset.mul_sum] at hvi
        simp only [e, Pi.smul_apply, smul_eq_mul, mul_one]
        linarith
      · subst ha
        ext i
        simp only [mulVec, dotProduct, totalCentering, of_apply, e, Pi.smul_apply, smul_eq_mul,
          mul_one, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Pi.zero_apply]
        calc
          a - (n : ℝ) * ((n : ℝ)⁻¹ * a) = a - ((n : ℝ) * (n : ℝ)⁻¹) * a := by ring
          _ = 0 := by rw [mul_inv_cancel₀ hn0, one_mul, sub_self]
    have hdim := LinearMap.finrank_range_add_finrank_ker (totalCentering n).mulVecLin
    rw [← Matrix.rank, hker, finrank_span_singleton he_ne, Module.finrank_fin_fun] at hdim
    omega

private lemma rank_withinCentering {n c : ℕ} {cls : Fin n → Fin c}
    (hcls : Function.Surjective cls) : (withinCentering cls).rank = n - c := by
  let φ : (Fin c → ℝ) →ₗ[ℝ] (Fin n → ℝ) := LinearMap.funLeft ℝ ℝ cls
  have hφ_inj : Function.Injective φ := fun g₁ g₂ h ↦ funext fun j ↦ by
    obtain ⟨i, rfl⟩ := hcls j
    exact congrFun h i
  have hker : LinearMap.ker (withinCentering cls).mulVecLin = LinearMap.range φ := by
    ext v
    rw [LinearMap.mem_ker, mulVecLin_apply, LinearMap.mem_range]
    refine ⟨fun hv ↦ ⟨fun j ↦ (ldaClassCount cls j : ℝ)⁻¹ * ∑ k ∈ ldaClassMembers cls j, v k, ?_⟩,
      fun ⟨g, hg⟩ ↦ ?_⟩
    · ext i
      have hvi : (withinCentering cls *ᵥ v) i = 0 := congrFun hv i
      simp only [mulVec, dotProduct, withinCentering, of_apply, sub_mul, Finset.sum_sub_distrib,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hvi
      have hsum_eq : (∑ k : Fin n,
          if cls i = cls k then (ldaClassCount cls (cls k) : ℝ)⁻¹ * v k else 0) =
            (ldaClassCount cls (cls i) : ℝ)⁻¹ * ∑ k ∈ ldaClassMembers cls (cls i), v k := by
        rw [ldaClassMembers, Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hik : cls k = cls i
        · simp [hik]
        · have hik' : cls i ≠ cls k := fun h ↦ hik h.symm
          simp [hik, hik']
      rw [hsum_eq] at hvi
      simp only [φ, LinearMap.funLeft_apply]
      linarith
    · subst hg
      ext i
      have hcnt_ne : (ldaClassCount cls (cls i) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (ldaClassCount_pos_of_surjective hcls (cls i)).ne'
      simp only [mulVec, dotProduct, withinCentering, of_apply, φ, LinearMap.funLeft_apply,
        sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
      have hsum_eq : (∑ k : Fin n,
          if cls i = cls k then (ldaClassCount cls (cls k) : ℝ)⁻¹ * g (cls k) else 0) =
            g (cls i) := by
        have h1 : (∑ k : Fin n,
            if cls i = cls k then (ldaClassCount cls (cls k) : ℝ)⁻¹ * g (cls k) else 0) =
              ∑ _ ∈ ldaClassMembers cls (cls i),
                (ldaClassCount cls (cls i) : ℝ)⁻¹ * g (cls i) := by
          rw [ldaClassMembers, Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hik : cls k = cls i
          · simp [hik]
          · have hik' : cls i ≠ cls k := fun h ↦ hik h.symm
            simp [hik, hik']
        rw [h1, Finset.sum_const, ← ldaClassCount_def, nsmul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ hcnt_ne, one_mul]
      rw [hsum_eq, sub_self]
  have hdim := LinearMap.finrank_range_add_finrank_ker (withinCentering cls).mulVecLin
  rw [← Matrix.rank, hker, LinearMap.finrank_range_of_inj hφ_inj, Module.finrank_fin_fun,
    Module.finrank_fin_fun] at hdim
  omega

private lemma rank_betweenCentering {n c : ℕ} {cls : Fin n → Fin c}
    (hcls : Function.Surjective cls) : (betweenCentering cls).rank = c - 1 := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · exact Nat.eq_zero_of_le_zero (rank_le_width _)
  · obtain ⟨i₀, _⟩ := hcls ⟨0, hc⟩
    have hn : 0 < n := i₀.pos
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    let v₀ : Fin c → ℝ := fun j ↦ Real.sqrt (ldaClassCount cls j)
    have hv₀_ne : v₀ ≠ 0 := by
      intro h
      have h0 : v₀ ⟨0, hc⟩ = 0 := congrFun h ⟨0, hc⟩
      have hpos : 0 < Real.sqrt (ldaClassCount cls ⟨0, hc⟩) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (ldaClassCount_pos_of_surjective hcls ⟨0, hc⟩))
      exact hpos.ne' h0
    have hmul_eval : ∀ (w : Fin c → ℝ) (i : Fin n),
        (betweenCentering cls *ᵥ w) i =
          Real.sqrt (ldaClassCount cls (cls i)) *
            (ldaClassCount cls (cls i) : ℝ)⁻¹ * w (cls i) -
              (n : ℝ)⁻¹ * ∑ j : Fin c, Real.sqrt (ldaClassCount cls j) * w j := fun w i ↦ by
      simp only [mulVec, dotProduct, betweenCentering, of_apply]
      have hsplit : ∀ j : Fin c,
          Real.sqrt (ldaClassCount cls j) *
              ((if cls i = j then (ldaClassCount cls j : ℝ)⁻¹ else 0) - (n : ℝ)⁻¹) * w j =
            (if cls i = j then
              Real.sqrt (ldaClassCount cls j) * (ldaClassCount cls j : ℝ)⁻¹ * w j else 0) -
              (n : ℝ)⁻¹ * (Real.sqrt (ldaClassCount cls j) * w j) := fun j ↦ by
        split_ifs <;> ring
      simp_rw [hsplit]
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        ← Finset.mul_sum]
    have hker : LinearMap.ker (betweenCentering cls).mulVecLin = ℝ ∙ v₀ := by
      ext w
      rw [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_span_singleton]
      refine ⟨fun hw ↦ ⟨(n : ℝ)⁻¹ * ∑ j : Fin c, Real.sqrt (ldaClassCount cls j) * w j, ?_⟩,
        fun ⟨a, ha⟩ ↦ ?_⟩
      · ext j
        obtain ⟨i, hi⟩ := hcls j
        have hwi : (betweenCentering cls *ᵥ w) i = 0 := congrFun hw i
        rw [hmul_eval, hi] at hwi
        have hcnt_pos : (0 : ℝ) < ldaClassCount cls j :=
          Nat.cast_pos.mpr (ldaClassCount_pos_of_surjective hcls j)
        have hsq : Real.sqrt (ldaClassCount cls j) * Real.sqrt (ldaClassCount cls j) =
            (ldaClassCount cls j : ℝ) := Real.mul_self_sqrt hcnt_pos.le
        have hsub : Real.sqrt (ldaClassCount cls j) * (ldaClassCount cls j : ℝ)⁻¹ * w j =
            (n : ℝ)⁻¹ * ∑ k : Fin c, Real.sqrt (ldaClassCount cls k) * w k := sub_eq_zero.mp hwi
        simp only [v₀, Pi.smul_apply, smul_eq_mul]
        calc
          ((n : ℝ)⁻¹ * ∑ k : Fin c, Real.sqrt (ldaClassCount cls k) * w k) *
              Real.sqrt (ldaClassCount cls j)
            = (Real.sqrt (ldaClassCount cls j) * (ldaClassCount cls j : ℝ)⁻¹ * w j) *
                Real.sqrt (ldaClassCount cls j) := by rw [hsub]
          _ = ((Real.sqrt (ldaClassCount cls j) * Real.sqrt (ldaClassCount cls j)) *
                (ldaClassCount cls j : ℝ)⁻¹) * w j := by ring
          _ = w j := by rw [hsq, mul_inv_cancel₀ hcnt_pos.ne', one_mul]
      · subst ha
        ext i
        rw [hmul_eval]
        have hcnt_pos : (0 : ℝ) < ldaClassCount cls (cls i) :=
          Nat.cast_pos.mpr (ldaClassCount_pos_of_surjective hcls (cls i))
        have hsq_i : Real.sqrt (ldaClassCount cls (cls i)) *
            Real.sqrt (ldaClassCount cls (cls i)) = (ldaClassCount cls (cls i) : ℝ) :=
          Real.mul_self_sqrt hcnt_pos.le
        have hsum_v₀ : (∑ j : Fin c, Real.sqrt (ldaClassCount cls j) * (a • v₀) j) =
            (n : ℝ) * a := by
          have hterm : ∀ j : Fin c,
              Real.sqrt (ldaClassCount cls j) * (a • v₀) j =
                (ldaClassCount cls j : ℝ) * a := fun j ↦ by
            simp only [v₀, Pi.smul_apply, smul_eq_mul]
            calc
              Real.sqrt (ldaClassCount cls j) * (a * Real.sqrt (ldaClassCount cls j))
                = (Real.sqrt (ldaClassCount cls j) * Real.sqrt (ldaClassCount cls j)) * a := by
                    ring
              _ = (ldaClassCount cls j : ℝ) * a := by
                    rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
          simp_rw [hterm, ← Finset.sum_mul]
          have hcast : (∑ j : Fin c, (ldaClassCount cls j : ℝ)) = (n : ℝ) := by
            exact_mod_cast sum_ldaClassCount cls
          rw [hcast]
        rw [hsum_v₀]
        simp only [v₀, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        calc
          Real.sqrt (ldaClassCount cls (cls i)) * (ldaClassCount cls (cls i) : ℝ)⁻¹ *
              (a * Real.sqrt (ldaClassCount cls (cls i))) - (n : ℝ)⁻¹ * ((n : ℝ) * a)
            = ((Real.sqrt (ldaClassCount cls (cls i)) * Real.sqrt (ldaClassCount cls (cls i))) *
                (ldaClassCount cls (cls i) : ℝ)⁻¹) * a - ((n : ℝ)⁻¹ * (n : ℝ)) * a := by ring
          _ = 0 := by rw [hsq_i, mul_inv_cancel₀ hcnt_pos.ne', inv_mul_cancel₀ hn0, sub_self]
    have hdim := LinearMap.finrank_range_add_finrank_ker (betweenCentering cls).mulVecLin
    rw [← Matrix.rank, hker, finrank_span_singleton hv₀_ne, Module.finrank_fin_fun] at hdim
    omega

/-- If the `n` training columns of `X` are linearly independent, then `rank(S_T) = n - 1`. -/
theorem rank_totalScatter {d n : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    (hX : LinearIndependent ℝ X.col) : (totalScatter X).rank = n - 1 := by
  rw [totalScatter_eq_mul_transpose, rank_mul_transpose_of_linearIndependent_col hX,
    rank_totalCentering]

/-- If `cls` is surjective and the `n` training columns of `X` are linearly independent, then
`rank(S_B) = c - 1`. -/
theorem rank_betweenScatter {d n c : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {cls : Fin n → Fin c} (hcls : Function.Surjective cls) (hX : LinearIndependent ℝ X.col) :
    (betweenScatter X cls).rank = c - 1 := by
  rw [betweenScatter_eq_mul_transpose, rank_mul_transpose_of_linearIndependent_col hX,
    rank_betweenCentering hcls]

/-- If `cls` is surjective and the `n` training columns of `X` are linearly independent, then
`rank(B) = c - 1`. -/
theorem rank_betweenFactor {d n c : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {cls : Fin n → Fin c} (hcls : Function.Surjective cls) (hX : LinearIndependent ℝ X.col) :
    (betweenFactor X cls).rank = c - 1 := by
  rw [betweenFactor_eq_mul_betweenCentering, rank_mul_of_linearIndependent_col hX,
    rank_betweenCentering hcls]

/-- If `cls` is surjective and the `n` training columns of `X` are linearly independent, then
`rank(S_W) = n - c`. -/
theorem rank_withinScatter {d n c : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {cls : Fin n → Fin c} (hcls : Function.Surjective cls) (hX : LinearIndependent ℝ X.col) :
    (withinScatter X cls).rank = n - c := by
  rw [withinScatter_eq_mul_transpose, rank_mul_transpose_of_linearIndependent_col hX,
    rank_withinCentering hcls]

end ScatterRanks

/-! ### Null LDA orientation criteria and fast random-matrix orientation -/

section NullLDA

/-- An orientation matrix `W ∈ ℝ^{d × h}` satisfies the two null LDA criteria if `S_W W = 0` and
`S_B W ≠ 0`. -/
@[expose] def IsNullLDAOrientation {d n c h : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (cls : Fin n → Fin c) (W : Matrix (Fin d) (Fin h) ℝ) : Prop :=
  withinScatter X cls * W = 0 ∧ betweenScatter X cls * W ≠ 0

/-- Definitional equivalence for `IsNullLDAOrientation`. -/
theorem isNullLDAOrientation_def {d n c h : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (cls : Fin n → Fin c) (W : Matrix (Fin d) (Fin h) ℝ) :
    IsNullLDAOrientation X cls W ↔
      withinScatter X cls * W = 0 ∧ betweenScatter X cls * W ≠ 0 := Iff.rfl

@[grind =]
theorem isNullLDAOrientation_iff {d n c h : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {cls : Fin n → Fin c} {W : Matrix (Fin d) (Fin h) ℝ} :
    IsNullLDAOrientation X cls W ↔
      withinScatter X cls * W = 0 ∧ betweenScatter X cls * W ≠ 0 := Iff.rfl

/-- For every training matrix `X`, `(totalScatter X).covariancePseudoInverse` is the unique
Moore–Penrose pseudoinverse of `S_T = totalScatter X`, satisfying all four matrix Penrose
equations and agreeing with `LinearMap.moorePenroseInverse` on `EuclideanSpace ℝ (Fin d)`. -/
theorem isMoorePenroseInverse_totalScatter_covariancePseudoInverse {d n : ℕ}
    (X : Matrix (Fin d) (Fin n) ℝ) :
    let S := totalScatter X
    let P := S.covariancePseudoInverse
    S * P * S = S ∧ P * S * P = P ∧ (S * P).IsHermitian ∧ (P * S).IsHermitian ∧
      P.toEuclideanLin = S.toEuclideanLin.moorePenroseInverse := by
  have hPSD := posSemidef_totalScatter X
  exact ⟨mul_covariancePseudoInverse_mul hPSD, covariancePseudoInverse_mul_self_mul _,
    isHermitian_mul_covariancePseudoInverse _, isHermitian_covariancePseudoInverse_mul _,
    toEuclideanLin_covariancePseudoInverse hPSD⟩

/-- The null LDA generator matrix `G = S_T⁺ S_B ∈ ℝ^{d × d}`, where
`S_T⁺ = (totalScatter X).covariancePseudoInverse` is the unique Moore–Penrose pseudoinverse of
the positive semidefinite total scatter matrix `S_T`. -/
@[expose] noncomputable def nullLDAGenerator {d n c : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (cls : Fin n → Fin c) : Matrix (Fin d) (Fin d) ℝ :=
  (totalScatter X).covariancePseudoInverse * betweenScatter X cls

/-- Definitional unfolding of `nullLDAGenerator`. -/
theorem nullLDAGenerator_def {d n c : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (cls : Fin n → Fin c) :
    nullLDAGenerator X cls = (totalScatter X).covariancePseudoInverse * betweenScatter X cls := rfl

/-- The fast null LDA orientation matrix `W = S_T⁺ S_B Y ∈ ℝ^{d × (c - 1)}` obtained by
multiplying `S_T⁺ S_B` on the right by a probe matrix `Y ∈ ℝ^{d × (c - 1)}`. -/
@[expose] noncomputable def fastNullLDAOrientation {d n c : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (cls : Fin n → Fin c) (Y : Matrix (Fin d) (Fin (c - 1)) ℝ) :
    Matrix (Fin d) (Fin (c - 1)) ℝ :=
  (totalScatter X).covariancePseudoInverse * betweenScatter X cls * Y

/-- Definitional unfolding of `fastNullLDAOrientation`. -/
theorem fastNullLDAOrientation_def {d n c : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (cls : Fin n → Fin c) (Y : Matrix (Fin d) (Fin (c - 1)) ℝ) :
    fastNullLDAOrientation X cls Y =
      (totalScatter X).covariancePseudoInverse * betweenScatter X cls * Y := rfl

/-- Factorization `W = G Y` expressing `fastNullLDAOrientation` via `nullLDAGenerator`. -/
theorem fastNullLDAOrientation_eq_nullLDAGenerator_mul {d n c : ℕ}
    (X : Matrix (Fin d) (Fin n) ℝ) (cls : Fin n → Fin c)
    (Y : Matrix (Fin d) (Fin (c - 1)) ℝ) :
    fastNullLDAOrientation X cls Y = nullLDAGenerator X cls * Y := rfl

end NullLDA

/-! ### Counterexamples to unrestricted random-matrix choice in fast null LDA -/

section Remark1Counterexample

/-- Two-class label assignment on four samples placing `{0, 1}` in class `0` and `{2, 3}` in
class `1`. -/
@[expose] def remark1Class : Fin 4 → Fin 2 :=
  fun i ↦ if i.val < 2 then 0 else 1

/-- Definitional unfolding of `remark1Class`. -/
theorem remark1Class_def : remark1Class = fun i ↦ if i.val < 2 then 0 else 1 := rfl

@[scoped simp, grind =]
theorem remark1Class_apply (i : Fin 4) :
    remark1Class i = if i.val < 2 then 0 else 1 := rfl

/-- Both classes under `remark1Class` are nonempty. -/
theorem surjective_remark1Class : Function.Surjective remark1Class := by
  intro j
  fin_cases j
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩

private lemma ldaClassMembers_remark1Class_zero :
    ldaClassMembers remark1Class 0 = {0, 1} := by decide

private lemma ldaClassMembers_remark1Class_one :
    ldaClassMembers remark1Class 1 = {2, 3} := by decide

private lemma ldaClassCount_remark1Class_zero :
    ldaClassCount remark1Class 0 = 2 := by decide

private lemma ldaClassCount_remark1Class_one :
    ldaClassCount remark1Class 1 = 2 := by decide

/-- The vector `ê = [1, 0, 1, 1, …, 1]ᵀ ∈ ℝ^d` whose second coordinate (index `1`) vanishes and
all remaining coordinates equal `1`. -/
@[expose] def remark1HatE (d : ℕ) : Fin d → ℝ :=
  fun i ↦ if i.val = 1 then 0 else 1

/-- Definitional unfolding of `remark1HatE`. -/
theorem remark1HatE_def (d : ℕ) :
    remark1HatE d = fun i ↦ if i.val = 1 then 0 else 1 := rfl

@[scoped simp, grind =]
theorem remark1HatE_apply (d : ℕ) (i : Fin d) :
    remark1HatE d i = if i.val = 1 then 0 else 1 := rfl

/-- The `d × 1` probe matrix `Y = [0, α, 0, …, 0]ᵀ` supported on row index `1`. -/
@[expose] def remark1Y (d : ℕ) (α : ℝ) : Matrix (Fin d) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i.val = 1 then α else 0

/-- Definitional unfolding of `remark1Y`. -/
theorem remark1Y_def (d : ℕ) (α : ℝ) :
    remark1Y d α = Matrix.of fun i _ ↦ if i.val = 1 then α else 0 := rfl

@[scoped simp, grind =]
theorem remark1Y_apply (d : ℕ) (α : ℝ) (i : Fin d) (j : Fin 1) :
    remark1Y d α i j = if i.val = 1 then α else 0 := rfl

private lemma rank_remark1Y {d : ℕ} (hd : 4 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (remark1Y d α).rank = 1 := by
  have h : (remark1Y d α).rank = Fintype.card (Fin 1) := by
    rw [rank_eq_card_iff_mulVec_injective]
    intro u v huv
    have hrow := congrFun huv ⟨1, by omega⟩
    simp only [mulVec, dotProduct, Fin.sum_univ_one, remark1Y_apply, ↓reduceIte] at hrow
    have hpos : 0 < α * (1 - α) := mul_pos hα0 (sub_pos.mpr hα1)
    have hmul : (α * (1 - α)) * u 0 = (α * (1 - α)) * v 0 := by
      calc (α * (1 - α)) * u 0 = (1 - α) * (α * u 0) := by ring
        _ = (1 - α) * (α * v 0) := by rw [hrow]
        _ = (α * (1 - α)) * v 0 := by ring
    have hu0 : u 0 = v 0 := mul_left_cancel₀ hpos.ne' hmul
    ext k
    fin_cases k
    exact hu0
  simpa using h

private lemma rank_vecMulVec_remark1HatE {d : ℕ} (hd : 4 ≤ d) :
    (vecMulVec (remark1HatE d) (remark1HatE d)).rank = 1 := by
  let M : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun r _ ↦ remark1HatE d r
  have hfac : vecMulVec (remark1HatE d) (remark1HatE d) = M * Mᵀ := by
    ext r s
    rw [Matrix.mul_apply]
    simp [M, vecMulVec_apply]
  rw [hfac, rank_self_mul_transpose]
  have hM : M.rank = Fintype.card (Fin 1) := by
    rw [rank_eq_card_iff_mulVec_injective]
    intro u v huv
    have hrow := congrFun huv ⟨0, by omega⟩
    simp only [M, mulVec, dotProduct, Fin.sum_univ_one, of_apply, remark1HatE_apply,
      Nat.zero_ne_one, ↓reduceIte, one_mul] at hrow
    ext k
    fin_cases k
    exact hrow
  simpa using hM

/-- Literal calculation from `μ₀ = ê` and `μ₁ = 2 ê` on `4` samples in `ℝ^d` (`4 ≤ d`) with
`0 < α < 1`: `μ = (3/2) ê`, `S_B = ê êᵀ` of rank `1`, `rank(Y) = 1`, `S_B Y = 0`,
`W = S_T⁺ S_B Y = 0`, `S_B W = 0`, and `W` fails `IsNullLDAOrientation`. -/
theorem remark1_literal_calculation {d : ℕ} (hd : 4 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {X : Matrix (Fin d) (Fin 4) ℝ}
    (hμ0 : ldaClassCentroid X remark1Class 0 = remark1HatE d)
    (hμ1 : ldaClassCentroid X remark1Class 1 = (2 : ℝ) • remark1HatE d) :
    ldaGlobalCentroid X = ((3 : ℝ) / 2) • remark1HatE d ∧
      betweenScatter X remark1Class = vecMulVec (remark1HatE d) (remark1HatE d) ∧
      (betweenScatter X remark1Class).rank = 1 ∧
      (remark1Y d α).rank = 1 ∧
      betweenScatter X remark1Class * remark1Y d α = 0 ∧
      fastNullLDAOrientation X remark1Class (remark1Y d α) = 0 ∧
      betweenScatter X remark1Class *
        fastNullLDAOrientation X remark1Class (remark1Y d α) = 0 ∧
      ¬ IsNullLDAOrientation X remark1Class
        (fastNullLDAOrientation X remark1Class (remark1Y d α)) := by
  have hsum0 : ∑ i ∈ ldaClassMembers remark1Class 0, X.col i = (2 : ℝ) • remark1HatE d := by
    have h := ldaClassCount_smul_ldaClassCentroid X surjective_remark1Class 0
    rw [ldaClassCount_remark1Class_zero, Nat.cast_ofNat, hμ0] at h
    exact h.symm
  have hsum1 : ∑ i ∈ ldaClassMembers remark1Class 1, X.col i =
      (2 : ℝ) • ((2 : ℝ) • remark1HatE d) := by
    have h := ldaClassCount_smul_ldaClassCentroid X surjective_remark1Class 1
    rw [ldaClassCount_remark1Class_one, Nat.cast_ofNat, hμ1] at h
    exact h.symm
  have hglobal : ldaGlobalCentroid X = ((3 : ℝ) / 2) • remark1HatE d := by
    rw [ldaGlobalCentroid_def, ← sum_ldaClassMembers remark1Class X.col, Fin.sum_univ_two,
      hsum0, hsum1]
    ext r
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hSB : betweenScatter X remark1Class = vecMulVec (remark1HatE d) (remark1HatE d) := by
    rw [betweenScatter_def, Fin.sum_univ_two, ldaClassCount_remark1Class_zero,
      ldaClassCount_remark1Class_one, hμ0, hμ1, hglobal]
    ext r s
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, vecMulVec_apply, vecMulVec_apply,
      vecMulVec_apply]
    simp only [Nat.cast_ofNat, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hrankSB : (betweenScatter X remark1Class).rank = 1 := by
    rw [hSB]
    exact rank_vecMulVec_remark1HatE hd
  have hrankY : (remark1Y d α).rank = 1 := rank_remark1Y hd hα0 hα1
  have hSBY : betweenScatter X remark1Class * remark1Y d α = 0 := by
    rw [hSB]
    ext r k
    rw [Matrix.mul_apply]
    simp only [vecMulVec_apply, remark1HatE_apply, remark1Y_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hs : s.val = 1 <;> simp [hs]
  have hW : fastNullLDAOrientation X remark1Class (remark1Y d α) = 0 := by
    rw [fastNullLDAOrientation_def, Matrix.mul_assoc, hSBY, Matrix.mul_zero]
  have hSBW : betweenScatter X remark1Class *
      fastNullLDAOrientation X remark1Class (remark1Y d α) = 0 := by
    rw [hW, Matrix.mul_zero]
  refine ⟨hglobal, hSB, hrankSB, hrankY, hSBY, hW, hSBW, fun h ↦ h.2 hSBW⟩

/-- Existence of a four-sample matrix `X ∈ ℝ^{d × 4}` realizing the literal centroid pair
`μ₀ = ê` and `μ₁ = 2 ê`. -/
theorem remark1_exists_literal_sample {d : ℕ} :
    ∃ X : Matrix (Fin d) (Fin 4) ℝ,
      ldaClassCentroid X remark1Class 0 = remark1HatE d ∧
        ldaClassCentroid X remark1Class 1 = (2 : ℝ) • remark1HatE d := by
  refine ⟨Matrix.of fun r i ↦ if i.val < 2 then remark1HatE d r else 2 * remark1HatE d r, ?_, ?_⟩
  · ext r
    rw [ldaClassCentroid_apply, ldaClassCount_remark1Class_zero, ldaClassMembers_remark1Class_zero]
    simp only [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1), of_apply, Fin.val_zero, Fin.val_one,
      Nat.cast_ofNat]
    norm_num
    ring
  · ext r
    rw [ldaClassCentroid_apply, ldaClassCount_remark1Class_one, ldaClassMembers_remark1Class_one]
    simp only [Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3), of_apply, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl, Nat.cast_ofNat, Pi.smul_apply, smul_eq_mul]
    norm_num
    ring

/-- Any four-sample matrix `X ∈ ℝ^{d × 4}` satisfying the literal centroid conditions `μ₀ = ê`
and `μ₁ = 2 ê` has linearly dependent columns, because `2 (x₀ + x₁) - (x₂ + x₃) = 0`. -/
theorem remark1_not_linearIndependent {d : ℕ} {X : Matrix (Fin d) (Fin 4) ℝ}
    (hμ0 : ldaClassCentroid X remark1Class 0 = remark1HatE d)
    (hμ1 : ldaClassCentroid X remark1Class 1 = (2 : ℝ) • remark1HatE d) :
    ¬ LinearIndependent ℝ X.col := by
  intro hX
  have hinj : Function.Injective X.mulVec := mulVec_injective_iff.mpr hX
  have hsum0 : X.col 0 + X.col 1 = (2 : ℝ) • remark1HatE d := by
    have h := ldaClassCount_smul_ldaClassCentroid X surjective_remark1Class 0
    rw [ldaClassCount_remark1Class_zero, ldaClassMembers_remark1Class_zero, Nat.cast_ofNat,
      hμ0] at h
    simpa [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)] using h.symm
  have hsum1 : X.col 2 + X.col 3 = (2 : ℝ) • ((2 : ℝ) • remark1HatE d) := by
    have h := ldaClassCount_smul_ldaClassCentroid X surjective_remark1Class 1
    rw [ldaClassCount_remark1Class_one, ldaClassMembers_remark1Class_one, Nat.cast_ofNat,
      hμ1] at h
    simpa [Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)] using h.symm
  let v : Fin 4 → ℝ := fun i ↦ if i.val < 2 then 2 else -1
  have hv0 : X *ᵥ v = X *ᵥ 0 := by
    rw [mulVec_zero]
    ext r
    have hr0 := congrFun hsum0 r
    have hr1 := congrFun hsum1 r
    simp only [Pi.add_apply, col_apply, Pi.smul_apply, smul_eq_mul] at hr0 hr1
    simp only [mulVec, dotProduct, Fin.sum_univ_four, v, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl, Pi.zero_apply]
    norm_num
    linarith
  have hv_eq : v = 0 := hinj hv0
  have : (2 : ℝ) = 0 := congrFun hv_eq 0
  norm_num at this

/-- **Repaired full-rank counterexample**: for any `4 ≤ d` and `0 < α < 1`, there exists a
training sample matrix `X ∈ ℝ^{d × 4}` with linearly independent columns satisfying `μ₀ = ê`,
`(rank S_T, rank S_B, rank S_W) = (3, 1, 2)`, and `rank(Y) = 1` for `Y = remark1Y d α`, while
`S_B Y = 0`, `W = S_T⁺ S_B Y = 0`, and `W` fails `IsNullLDAOrientation`. -/
theorem remark1_repaired_counterexample {d : ℕ} (hd : 4 ≤ d) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    ∃ X : Matrix (Fin d) (Fin 4) ℝ,
      LinearIndependent ℝ X.col ∧
        ldaClassCentroid X remark1Class 0 = remark1HatE d ∧
        (totalScatter X).rank = 3 ∧
        (betweenScatter X remark1Class).rank = 1 ∧
        (withinScatter X remark1Class).rank = 2 ∧
        (remark1Y d α).rank = 1 ∧
        betweenScatter X remark1Class * remark1Y d α = 0 ∧
        fastNullLDAOrientation X remark1Class (remark1Y d α) = 0 ∧
        ¬ IsNullLDAOrientation X remark1Class
          (fastNullLDAOrientation X remark1Class (remark1Y d α)) := by
  let X : Matrix (Fin d) (Fin 4) ℝ := Matrix.of fun r i ↦
    match i.val with
    | 0 => 1
    | 1 => if r.val = 1 then -1 else 1
    | 2 => if r.val = 2 then 1 else 0
    | _ => if r.val = 3 then 1 else 0
  have hX : LinearIndependent ℝ X.col := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hr0 := congrFun hg ⟨0, by omega⟩
    have hr1 := congrFun hg ⟨1, by omega⟩
    have hr2 := congrFun hg ⟨2, by omega⟩
    have hr3 := congrFun hg ⟨3, by omega⟩
    simp only [Finset.sum_apply, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul, col_apply, X,
      of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
      Pi.zero_apply] at hr0 hr1 hr2 hr3
    norm_num at hr0 hr1 hr2 hr3
    intro i
    fin_cases i <;> dsimp <;> linarith
  have hμ0 : ldaClassCentroid X remark1Class 0 = remark1HatE d := by
    ext r
    rw [ldaClassCentroid_apply, ldaClassCount_remark1Class_zero, ldaClassMembers_remark1Class_zero]
    simp only [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1), X, of_apply, Fin.val_zero,
      Fin.val_one, remark1HatE_apply, Nat.cast_ofNat]
    by_cases hr : r.val = 1 <;> simp [hr]
    ring
  have hμ1_one : ldaClassCentroid X remark1Class 1 ⟨1, by omega⟩ = 0 := by
    rw [ldaClassCentroid_apply, ldaClassCount_remark1Class_one, ldaClassMembers_remark1Class_one]
    simp [X]
  have hμ_one : ldaGlobalCentroid X ⟨1, by omega⟩ = 0 := by
    rw [ldaGlobalCentroid_apply, Fin.sum_univ_four]
    simp [X]
  have hSBY : betweenScatter X remark1Class * remark1Y d α = 0 := by
    ext r k
    rw [Matrix.mul_apply]
    simp only [remark1Y_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hs : s.val = 1
    · have hs_eq : s = ⟨1, by omega⟩ := Fin.ext hs
      rw [hs_eq]
      have hBS_zero : betweenScatter X remark1Class r ⟨1, by omega⟩ = 0 := by
        rw [betweenScatter_def, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
          Matrix.smul_apply, vecMulVec_apply, vecMulVec_apply]
        simp only [Pi.sub_apply, hμ0, hμ1_one, hμ_one, remark1HatE_apply, ↓reduceIte, sub_zero,
          mul_zero, smul_eq_mul, add_zero]
      rw [hBS_zero, zero_mul]
    · simp [hs]
  have hW : fastNullLDAOrientation X remark1Class (remark1Y d α) = 0 := by
    rw [fastNullLDAOrientation_def, Matrix.mul_assoc, hSBY, Matrix.mul_zero]
  refine ⟨X, hX, hμ0, ?_, ?_, ?_, rank_remark1Y hd hα0 hα1, hSBY, hW, ?_⟩
  · simpa using rank_totalScatter hX
  · simpa using rank_betweenScatter surjective_remark1Class hX
  · simpa using rank_withinScatter surjective_remark1Class hX
  · rw [hW]
    intro h
    exact h.2 (Matrix.mul_zero _)

end Remark1Counterexample

end Papers.arxiv_1409_2579
