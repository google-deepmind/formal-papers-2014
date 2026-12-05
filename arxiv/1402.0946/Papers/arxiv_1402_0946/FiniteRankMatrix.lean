module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Zhang, Jinchuan Hou, Xiaofei Qi, "Maps
   preserving peripheral spectrum of generalized Jordan products of operators", arXiv:1402.0946v1,
   https://arxiv.org/abs/1402.0946. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchurTriangular
public import PaperLib.Analysis.OperatorIdeal.FiniteRank
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Finite-Rank Operator Block Calculus, Matrix Roots, and Low-Rank Normal Forms

This module develops the finite-rank operator-matrix and spectral reduction infrastructure on
complex normed and Banach spaces under standard Lean axioms, supporting the characterizations of
rank-one and rank-two nilpotent operators via peripheral spectra of generalized Jordan products in
`arXiv:1402.0946v1`:

1. **Biorthogonal finite-dimensional frames and block operators**: `embedVec`, `projVec`,
   `matrixAlgEquivCLM`, `blockOp`, `compressMat`, Hahn–Banach biorthogonal functional existence
   (`exists_biorthogonal_strongDual`, `exists_biorthogonal_strongDual_disjoint`), and algebraic and
   generalized Jordan compression laws (`blockOp_mul`, `blockOp_pow`, `pow_jordan_blockOp`,
   `jordan_blockOp_factor`, `jordan_pow_blockOp_factor`).
2. **Weinstein–Aronszajn spectral and rank bridges**: nonzero spectral equivalence for arbitrary
   operator factorizations `U ∘L G` (`nonzero_mem_spectrum_comp_iff`, `spectrum_embedVec_comp`),
   exact rank formulas (`rank_blockOp_eq_rank_matrix`, `rank_embedVec_comp_eq`), and
   peripheral-spectrum reduction to finite matrix eigenvalues
   (`peripheralSpectrum_embedVec_comp_eq`, `peripheralSpectrum_blockOp_eq`).
3. **Diagonalization and $s$-th roots of matrices with distinct eigenvalues**: similarity to a
   diagonal matrix and rank-preserving $s$-th roots (`exists_conj_diagonal_of_distinct_eigenvalues`,
   `exists_pow_eq_of_distinct_eigenvalues`, `exists_blockOp_pow_eq_of_det_eq_zero`).
4. **Nonsingular upper-triangular compression for operators of rank at least $m$**: polynomial
   perturbation and Schur triangularization proving the Hou–Li–Wong invertible $3 \times 3$
   upper-triangular compression (`exists_biorthogonal_upperTriangular_compressMat_of_le_rank`,
   `exists_biorthogonal_upperTriangular_compressMat_of_three_le_rank`), plus the $6$-frame
   reduction for square-zero operators of rank at least $3$
   (`exists_six_frame_of_three_le_rank_of_sq_eq_zero`).
5. **Rank-two normal forms and square-zero Jordan spectra**: exhaustive structural classification of
   rank-two operators into upper-triangular and shift forms (`rank_two_normal_form`,
   `rank_two_normal_form_of_sq_ne_zero`, `rank_two_compressMat_normal_form`), together with
   $2 \times 2$ spectral reductions for Jordan products with rank-one operators and square-zero
   rank-two operators (`nonzero_mem_spectrum_jordan_smulRight`,
   `nonzero_mem_spectrum_jordan_of_rank_two_sq_eq_zero`).

## Main declarations

* `Papers.«arxiv-1402.0946».embedVec`, `Papers.«arxiv-1402.0946».projVec`,
  `Papers.«arxiv-1402.0946».matrixAlgEquivCLM`, `Papers.«arxiv-1402.0946».blockOp`,
  `Papers.«arxiv-1402.0946».compressMat`
* `Papers.«arxiv-1402.0946».exists_biorthogonal_strongDual`,
  `Papers.«arxiv-1402.0946».pow_jordan_blockOp`,
  `Papers.«arxiv-1402.0946».jordan_pow_blockOp_factor`
* `Papers.«arxiv-1402.0946».spectrum_embedVec_comp`,
  `Papers.«arxiv-1402.0946».rank_embedVec_comp_eq`,
  `Papers.«arxiv-1402.0946».peripheralSpectrum_embedVec_comp_eq`
* `Papers.«arxiv-1402.0946».exists_pow_eq_of_distinct_eigenvalues`,
  `Papers.«arxiv-1402.0946».exists_biorthogonal_upperTriangular_compressMat_of_three_le_rank`,
  `Papers.«arxiv-1402.0946».rank_two_normal_form`

## Source correspondence

* `main.tex` (`arXiv:1402.0946v1`), Section 2 (lines 193–652):
  operator-matrix compressions, matrix roots, invertible $3 \times 3$ triangular submatrices, and
  rank-two canonical forms used in Lemma 2.1, Lemma 2.2, Corollary 2.3, and Lemma 2.4.
-/

public section

noncomputable section

open Polynomial
open scoped ENNReal Matrix

namespace Papers.arxiv_1402_0946

/-! ### 1. Biorthogonal Frames, Block Operators, and Compression Calculus -/

section BlockCalculus

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Continuous linear embedding `(Fin n → ℂ) →L[ℂ] X` sending `c` to `∑ i, c i • e i`. -/
def embedVec {n : ℕ} (e : Fin n → X) : (Fin n → ℂ) →L[ℂ] X :=
  ∑ i : Fin n, (ContinuousLinearMap.proj i).smulRight (e i)

lemma embedVec_def {n : ℕ} (e : Fin n → X) :
    embedVec e = ∑ i : Fin n, (ContinuousLinearMap.proj i).smulRight (e i) := by rfl

@[simp, grind =]
theorem embedVec_apply {n : ℕ} (e : Fin n → X) (c : Fin n → ℂ) :
    embedVec e c = ∑ i : Fin n, c i • e i := by
  simp [embedVec]

@[grind =]
theorem embedVec_single {n : ℕ} (e : Fin n → X) (j : Fin n) (a : ℂ) :
    embedVec e (Pi.single j a) = a • e j := by
  rw [embedVec_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [Pi.single_eq_of_ne hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Coordinate projection `X →L[ℂ] (Fin n → ℂ)` defined by an `n`-tuple of continuous linear
functionals `f : Fin n → StrongDual ℂ X`. -/
def projVec {n : ℕ} (f : Fin n → StrongDual ℂ X) : X →L[ℂ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi f

lemma projVec_def {n : ℕ} (f : Fin n → StrongDual ℂ X) :
    projVec f = ContinuousLinearMap.pi f := by rfl

@[simp, grind =]
theorem projVec_apply {n : ℕ} (f : Fin n → StrongDual ℂ X) (x : X) (i : Fin n) :
    projVec f x i = f i x := by rfl

/-- Canonical `ℂ`-algebra equivalence between `n × n` complex matrices and continuous linear
endomorphisms of `Fin n → ℂ`. -/
def matrixAlgEquivCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) :=
  Matrix.toLinAlgEquiv'.trans (Module.End.toContinuousLinearMap (Fin n → ℂ))

lemma matrixAlgEquivCLM_def (n : ℕ) :
    matrixAlgEquivCLM n =
      Matrix.toLinAlgEquiv'.trans (Module.End.toContinuousLinearMap (Fin n → ℂ)) := by rfl

@[simp, grind =]
theorem matrixAlgEquivCLM_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ) :
    matrixAlgEquivCLM n M c = M *ᵥ c := by rfl

@[simp, grind =]
theorem coe_matrixAlgEquivCLM {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    (matrixAlgEquivCLM n M : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) = M.toLin' := by rfl

/-- Finite-rank operator on `X` representing `M : Matrix (Fin n) (Fin n) ℂ` with respect to vectors
`e : Fin n → X` and functionals `f : Fin n → StrongDual ℂ X`. -/
def blockOp {n : ℕ} (e : Fin n → X) (f : Fin n → StrongDual ℂ X)
    (M : Matrix (Fin n) (Fin n) ℂ) : X →L[ℂ] X :=
  (embedVec e).comp ((matrixAlgEquivCLM n M).comp (projVec f))

lemma blockOp_def {n : ℕ} (e : Fin n → X) (f : Fin n → StrongDual ℂ X)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    blockOp e f M = (embedVec e).comp ((matrixAlgEquivCLM n M).comp (projVec f)) := by rfl

@[simp, grind =]
theorem blockOp_apply {n : ℕ} (e : Fin n → X) (f : Fin n → StrongDual ℂ X)
    (M : Matrix (Fin n) (Fin n) ℂ) (x : X) :
    blockOp e f M x = ∑ i : Fin n, (∑ j : Fin n, M i j * f j x) • e i := by
  simp [blockOp, Matrix.mulVec, dotProduct]

/-- Explicit rank-one sum expansion `blockOp e f M = ∑ i, ∑ j, M i j • (f j).smulRight (e i)`. -/
theorem blockOp_eq_sum_smulRight {n : ℕ} (e : Fin n → X) (f : Fin n → StrongDual ℂ X)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    blockOp e f M = ∑ i : Fin n, ∑ j : Fin n, M i j • (f j).smulRight (e i) := by
  ext x
  rw [blockOp_apply]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ ↦ (smul_smul _ _ _).symm

/-- The `n × n` compression matrix `(i, j) ↦ f i (A (e j))` of an operator `A : X →L[ℂ] X` with
respect to `(e, f)`. -/
def compressMat {n : ℕ} (e : Fin n → X) (f : Fin n → StrongDual ℂ X)
    (A : X →L[ℂ] X) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ f i (A (e j))

lemma compressMat_def {n : ℕ} (e : Fin n → X) (f : Fin n → StrongDual ℂ X) (A : X →L[ℂ] X) :
    compressMat e f A = Matrix.of fun i j ↦ f i (A (e j)) := by rfl

@[simp, grind =]
theorem compressMat_apply {n : ℕ} (e : Fin n → X) (f : Fin n → StrongDual ℂ X)
    (A : X →L[ℂ] X) (i j : Fin n) :
    compressMat e f A i j = f i (A (e j)) := by rfl

/-- Given a finite-dimensional subspace `U ≤ X` and linearly independent vectors `e : Fin n → X`
whose span is disjoint from `U`, there exist continuous linear functionals
`f : Fin n → StrongDual ℂ X` biorthogonal to `e` and vanishing on `U`. -/
theorem exists_biorthogonal_strongDual_disjoint {n : ℕ} (U : Submodule ℂ X)
    [FiniteDimensional ℂ U] {e : Fin n → X} (he : LinearIndependent ℂ e)
    (hdisj : Disjoint U (Submodule.span ℂ (Set.range e))) :
    ∃ f : Fin n → StrongDual ℂ X,
      (∀ i j, f i (e j) = if i = j then 1 else 0) ∧ (∀ i, ∀ u ∈ U, f i u = 0) := by
  have hmkQ : LinearIndependent ℂ (U.mkQ ∘ e) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmemU : ∑ i : Fin n, c i • e i ∈ U := by
      rw [← Submodule.Quotient.mk_eq_zero U]
      change U.mkQ (∑ i : Fin n, c i • e i) = 0
      simpa [map_sum, map_smul] using hc
    have hmemS : ∑ i : Fin n, c i • e i ∈ Submodule.span ℂ (Set.range e) :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    exact Fintype.linearIndependent_iff.mp he c (hdisj.le_bot ⟨hmemU, hmemS⟩)
  exact SeparatingDual.exists_strongDual_biorthogonal_eqOn_zero U e hmkQ

/-- Any linearly independent `n`-tuple `e : Fin n → X` in a complex normed space admits a
biorthogonal family of continuous linear functionals `f : Fin n → StrongDual ℂ X`. -/
theorem exists_biorthogonal_strongDual {n : ℕ} {e : Fin n → X} (he : LinearIndependent ℂ e) :
    ∃ f : Fin n → StrongDual ℂ X, ∀ i j, f i (e j) = if i = j then 1 else 0 := by
  obtain ⟨f, hf, _⟩ :=
    exists_biorthogonal_strongDual_disjoint (⊥ : Submodule ℂ X) he disjoint_bot_left
  exact ⟨f, hf⟩

/-- Any family `e : Fin n → X` admitting a biorthogonal dual family is linearly independent. -/
theorem linearIndependent_of_biorthogonal {n : ℕ} {e : Fin n → X} {f : Fin n → StrongDual ℂ X}
    (hf : ∀ i j, f i (e j) = if i = j then 1 else 0) :
    LinearIndependent ℂ e := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have heval : f i (∑ j : Fin n, c j • e j) = 0 := by rw [hc, map_zero]
  simpa [map_sum, map_smul, hf i] using heval

/-- Linear independence of `e` makes `embedVec e` injective. -/
theorem injective_embedVec {n : ℕ} {e : Fin n → X} (he : LinearIndependent ℂ e) :
    Function.Injective (embedVec e) := by
  intro c₁ c₂ h
  have h0 : ∑ i : Fin n, (c₁ i - c₂ i) • e i = 0 := by
    simpa [embedVec_apply, sub_smul, Finset.sum_sub_distrib, sub_eq_zero] using h
  ext i
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp he _ h0 i)

/-- Range of `embedVec e` equals the linear span of `Set.range e`. -/
theorem range_embedVec {n : ℕ} (e : Fin n → X) :
    LinearMap.range (embedVec e : (Fin n → ℂ) →ₗ[ℂ] X) = Submodule.span ℂ (Set.range e) := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    change embedVec e c ∈ Submodule.span ℂ (Set.range e)
    rw [embedVec_apply]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro x hx; rcases hx with ⟨i, rfl⟩
    exact LinearMap.mem_range.mpr ⟨Pi.single i 1, by simp⟩

/-- Biorthogonality of `(e, f)` means `projVec f ∘L embedVec e` is the identity on `Fin n → ℂ`. -/
theorem projVec_comp_embedVec {n : ℕ} {e : Fin n → X} {f : Fin n → StrongDual ℂ X}
    (hf : ∀ i j, f i (e j) = if i = j then 1 else 0) :
    (projVec f).comp (embedVec e) = ContinuousLinearMap.id ℂ (Fin n → ℂ) := by
  ext c i
  simp [embedVec_apply, map_sum, map_smul, hf i]

/-- On `Submodule.span ℂ (Set.range e)`, `embedVec e ∘ projVec f` acts as the identity when `(e, f)`
is biorthogonal. -/
theorem embedVec_projVec_of_mem_span {n : ℕ} {e : Fin n → X} {f : Fin n → StrongDual ℂ X}
    (hf : ∀ i j, f i (e j) = if i = j then 1 else 0) {x : X}
    (hx : x ∈ Submodule.span ℂ (Set.range e)) :
    embedVec e (projVec f x) = x := by
  rw [← range_embedVec] at hx
  obtain ⟨c, rfl⟩ := hx
  change embedVec e (((projVec f).comp (embedVec e)) c) = embedVec e c
  rw [projVec_comp_embedVec hf, ContinuousLinearMap.id_apply]

/-- Compressing `A` via `projVec f ∘L A ∘L embedVec e` yields `compressMat e f A`. -/
theorem projVec_comp_op_comp_embedVec {n : ℕ} (e : Fin n → X) (f : Fin n → StrongDual ℂ X)
    (A : X →L[ℂ] X) :
    (projVec f).comp (A.comp (embedVec e)) = matrixAlgEquivCLM n (compressMat e f A) := by
  ext c i
  simp only [ContinuousLinearMap.comp_apply, embedVec_apply, map_sum, map_smul, projVec_apply,
    smul_eq_mul, matrixAlgEquivCLM_apply, Matrix.mulVec, dotProduct, compressMat_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

@[simp, grind =]
theorem blockOp_zero {n : ℕ} (e : Fin n → X) (f : Fin n → StrongDual ℂ X) :
    blockOp e f 0 = 0 := by simp [blockOp]

theorem blockOp_add {n : ℕ} (e : Fin n → X) (f : Fin n → StrongDual ℂ X)
    (M₁ M₂ : Matrix (Fin n) (Fin n) ℂ) :
    blockOp e f (M₁ + M₂) = blockOp e f M₁ + blockOp e f M₂ := by
  simp [blockOp, map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

theorem blockOp_sub {n : ℕ} (e : Fin n → X) (f : Fin n → StrongDual ℂ X)
    (M₁ M₂ : Matrix (Fin n) (Fin n) ℂ) :
    blockOp e f (M₁ - M₂) = blockOp e f M₁ - blockOp e f M₂ := by
  simp [blockOp, map_sub, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]

theorem blockOp_smul {n : ℕ} (e : Fin n → X) (f : Fin n → StrongDual ℂ X)
    (c : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    blockOp e f (c • M) = c • blockOp e f M := by
  simp [blockOp, map_smul, ContinuousLinearMap.smul_comp]

/-- Multiplicativity of `blockOp e f` for a biorthogonal pair `(e, f)`. -/
theorem blockOp_mul {n : ℕ} {e : Fin n → X} {f : Fin n → StrongDual ℂ X}
    (hf : ∀ i j, f i (e j) = if i = j then 1 else 0)
    (M₁ M₂ : Matrix (Fin n) (Fin n) ℂ) :
    blockOp e f (M₁ * M₂) = blockOp e f M₁ * blockOp e f M₂ := by
  change (embedVec e).comp ((matrixAlgEquivCLM n (M₁ * M₂)).comp (projVec f)) =
    ((embedVec e).comp ((matrixAlgEquivCLM n M₁).comp (projVec f))).comp
      ((embedVec e).comp ((matrixAlgEquivCLM n M₂).comp (projVec f)))
  rw [map_mul]
  change (embedVec e).comp
      (((matrixAlgEquivCLM n M₁).comp (matrixAlgEquivCLM n M₂)).comp (projVec f)) = _
  simp only [ContinuousLinearMap.comp_assoc]
  rw [← ContinuousLinearMap.comp_assoc (projVec f) (embedVec e), projVec_comp_embedVec hf,
    ContinuousLinearMap.id_comp]

/-- Positive-exponent power homomorphism law `blockOp e f (M ^ k) = (blockOp e f M) ^ k` for
`0 < k` when `(e, f)` is biorthogonal. -/
theorem blockOp_pow {n : ℕ} {e : Fin n → X} {f : Fin n → StrongDual ℂ X}
    (hf : ∀ i j, f i (e j) = if i = j then 1 else 0)
    (M : Matrix (Fin n) (Fin n) ℂ) {k : ℕ} (hk : 0 < k) :
    blockOp e f (M ^ k) = (blockOp e f M) ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ M (m + 1), blockOp_mul hf, ih (Nat.succ_pos m), ← pow_succ]

@[simp, grind =]
theorem compressMat_blockOp {n : ℕ} {e : Fin n → X} {f : Fin n → StrongDual ℂ X}
    (hf : ∀ i j, f i (e j) = if i = j then 1 else 0)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    compressMat e f (blockOp e f M) = M := by
  apply (matrixAlgEquivCLM n).injective
  rw [← projVec_comp_op_comp_embedVec, blockOp]
  simp only [ContinuousLinearMap.comp_assoc]
  rw [projVec_comp_embedVec hf, ContinuousLinearMap.comp_id,
    ← ContinuousLinearMap.comp_assoc (projVec f) (embedVec e), projVec_comp_embedVec hf,
    ContinuousLinearMap.id_comp]

/-- Sandwiching an arbitrary bounded operator `A : X →L[ℂ] X` between two block operators yields the
block operator of the compressed matrix product `M₁ * compressMat e f A * M₂`. -/
theorem blockOp_mul_op_mul_blockOp {n : ℕ} (e : Fin n → X) (f : Fin n → StrongDual ℂ X)
    (M₁ M₂ : Matrix (Fin n) (Fin n) ℂ) (A : X →L[ℂ] X) :
    blockOp e f M₁ * A * blockOp e f M₂ = blockOp e f (M₁ * compressMat e f A * M₂) := by
  ext x
  have hc := DFunLike.congr_fun (projVec_comp_op_comp_embedVec e f A)
    (matrixAlgEquivCLM n M₂ (projVec f x))
  change embedVec e (matrixAlgEquivCLM n M₁
      (((projVec f).comp (A.comp (embedVec e))) (matrixAlgEquivCLM n M₂ (projVec f x)))) =
    embedVec e (matrixAlgEquivCLM n (M₁ * compressMat e f A * M₂) (projVec f x))
  rw [hc]
  simp only [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

/-- Generalized Jordan compression identity for positive powers `0 < r` and `0 < s`: for any
`A : X →L[ℂ] X` and `B = blockOp e f M` on a biorthogonal frame `(e, f)`,
`B ^ r * A * B ^ s + B ^ s * A * B ^ r` equals
`blockOp e f (M ^ r * compressMat e f A * M ^ s + M ^ s * compressMat e f A * M ^ r)`. -/
theorem pow_jordan_blockOp {n : ℕ} {e : Fin n → X} {f : Fin n → StrongDual ℂ X}
    (hf : ∀ i j, f i (e j) = if i = j then 1 else 0) (A : X →L[ℂ] X)
    (M : Matrix (Fin n) (Fin n) ℂ) {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    (blockOp e f M) ^ r * A * (blockOp e f M) ^ s +
        (blockOp e f M) ^ s * A * (blockOp e f M) ^ r =
      blockOp e f (M ^ r * compressMat e f A * M ^ s + M ^ s * compressMat e f A * M ^ r) := by
  rw [← blockOp_pow hf M hr, ← blockOp_pow hf M hs, blockOp_mul_op_mul_blockOp,
    blockOp_mul_op_mul_blockOp, ← blockOp_add]

/-- Left multiplication `A * blockOp e f C` equals `blockOp e f (compressMat e f A * C)` whenever
`A (e i)` lies in `Submodule.span ℂ (Set.range e)` for every active row index `i` of `C`. -/
theorem op_mul_blockOp_eq_blockOp {n : ℕ} {e : Fin n → X} {f : Fin n → StrongDual ℂ X}
    (hf : ∀ i j, f i (e j) = if i = j then 1 else 0) (A : X →L[ℂ] X)
    (C : Matrix (Fin n) (Fin n) ℂ)
    (hAC : ∀ i : Fin n, (∃ j : Fin n, C i j ≠ 0) → A (e i) ∈ Submodule.span ℂ (Set.range e)) :
    A * blockOp e f C = blockOp e f (compressMat e f A * C) := by
  have hrange : ∀ x : X, A (blockOp e f C x) ∈ Submodule.span ℂ (Set.range e) := fun x ↦ by
    rw [blockOp_apply, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : ∃ j : Fin n, C i j ≠ 0
    · rw [map_smul]; exact Submodule.smul_mem _ _ (hAC i hi)
    · push Not at hi; simp [hi]
  have hfactor : A * blockOp e f C =
      (embedVec e).comp ((projVec f).comp (A.comp (blockOp e f C))) := by
    ext x; exact (embedVec_projVec_of_mem_span hf (hrange x)).symm
  rw [hfactor, blockOp, blockOp]
  rw [show A.comp ((embedVec e).comp ((matrixAlgEquivCLM n C).comp (projVec f))) =
      (A.comp (embedVec e)).comp ((matrixAlgEquivCLM n C).comp (projVec f)) from rfl]
  rw [← ContinuousLinearMap.comp_assoc (projVec f) (A.comp (embedVec e)),
    projVec_comp_op_comp_embedVec, map_mul]
  rfl

/-- Explicit factorization map `X →L[ℂ] (Fin n → ℂ)` for the Jordan product
`A * blockOp e f C + blockOp e f C * A`. -/
def jordanFactorCLM {n : ℕ} (e : Fin n → X) (f : Fin n → StrongDual ℂ X)
    (A : X →L[ℂ] X) (C : Matrix (Fin n) (Fin n) ℂ) : X →L[ℂ] (Fin n → ℂ) :=
  (matrixAlgEquivCLM n (compressMat e f A * C)).comp (projVec f) +
    (matrixAlgEquivCLM n C).comp ((projVec f).comp A)

lemma jordanFactorCLM_def {n : ℕ} (e : Fin n → X) (f : Fin n → StrongDual ℂ X)
    (A : X →L[ℂ] X) (C : Matrix (Fin n) (Fin n) ℂ) :
    jordanFactorCLM e f A C =
      (matrixAlgEquivCLM n (compressMat e f A * C)).comp (projVec f) +
        (matrixAlgEquivCLM n C).comp ((projVec f).comp A) := by rfl

/-- When `A` maps every active row vector `e i` of `C` into `Submodule.span ℂ (Set.range e)`, the
Jordan product `A * blockOp e f C + blockOp e f C * A` factors as
`embedVec e ∘L jordanFactorCLM e f A C`, whose composition with `embedVec e` is the matrix
Jordan product `compressMat e f A * C + C * compressMat e f A`. -/
theorem jordan_blockOp_factor {n : ℕ} {e : Fin n → X} {f : Fin n → StrongDual ℂ X}
    (hf : ∀ i j, f i (e j) = if i = j then 1 else 0) (A : X →L[ℂ] X)
    (C : Matrix (Fin n) (Fin n) ℂ)
    (hAC : ∀ i : Fin n, (∃ j : Fin n, C i j ≠ 0) → A (e i) ∈ Submodule.span ℂ (Set.range e)) :
    A * blockOp e f C + blockOp e f C * A = (embedVec e).comp (jordanFactorCLM e f A C) ∧
      (jordanFactorCLM e f A C).comp (embedVec e) =
        matrixAlgEquivCLM n (compressMat e f A * C + C * compressMat e f A) := by
  refine ⟨?_, ?_⟩
  · rw [op_mul_blockOp_eq_blockOp hf A C hAC, jordanFactorCLM, ContinuousLinearMap.comp_add]
    rfl
  · rw [jordanFactorCLM, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_assoc,
      projVec_comp_embedVec hf, ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.comp_assoc, projVec_comp_op_comp_embedVec, map_add, map_mul, map_mul]
    rfl

/-- Factorization of `A * B ^ s + B ^ s * A` when `B ^ s = blockOp e f C` and `A (e i)` lies in
`Submodule.span ℂ (Set.range e)` for every active row `i` of `C`. -/
theorem jordan_pow_blockOp_factor {n : ℕ} {e : Fin n → X} {f : Fin n → StrongDual ℂ X}
    (hf : ∀ i j, f i (e j) = if i = j then 1 else 0) (A B : X →L[ℂ] X) {s : ℕ} (_hs : 0 < s)
    (C : Matrix (Fin n) (Fin n) ℂ) (hBs : B ^ s = blockOp e f C)
    (hAC : ∀ i : Fin n, (∃ j : Fin n, C i j ≠ 0) → A (e i) ∈ Submodule.span ℂ (Set.range e)) :
    ∃ G : X →L[ℂ] (Fin n → ℂ),
      A * B ^ s + B ^ s * A = (embedVec e).comp G ∧
        G.comp (embedVec e) =
          matrixAlgEquivCLM n (compressMat e f A * C + C * compressMat e f A) := by
  rw [hBs]
  exact ⟨jordanFactorCLM e f A C, jordan_blockOp_factor hf A C hAC⟩

/-- Specialization of `jordan_pow_blockOp_factor` to $3$-frames `(e₀, e₁, e₂)` with `A e₀ = e₁`,
`A e₁ = e₂`, and vanishing third row `∀ j, C 2 j = 0`. -/
theorem jordan_pow_blockOp_factor_of_row_two_zero {e : Fin 3 → X} {f : Fin 3 → StrongDual ℂ X}
    (hf : ∀ i j, f i (e j) = if i = j then 1 else 0) (A B : X →L[ℂ] X) {s : ℕ} (hs : 0 < s)
    (C : Matrix (Fin 3) (Fin 3) ℂ) (hBs : B ^ s = blockOp e f C)
    (he0 : A (e 0) = e 1) (he1 : A (e 1) = e 2) (hrow2 : ∀ j : Fin 3, C 2 j = 0) :
    ∃ G : X →L[ℂ] (Fin 3 → ℂ),
      A * B ^ s + B ^ s * A = (embedVec e).comp G ∧
        G.comp (embedVec e) =
          matrixAlgEquivCLM 3 (compressMat e f A * C + C * compressMat e f A) := by
  refine jordan_pow_blockOp_factor hf A B hs C hBs fun i ⟨j, hij⟩ ↦ ?_
  fin_cases i
  · dsimp at hij ⊢; rw [he0]; exact Submodule.subset_span ⟨1, rfl⟩
  · dsimp at hij ⊢; rw [he1]; exact Submodule.subset_span ⟨2, rfl⟩
  · dsimp at hij; exact absurd (hrow2 j) hij

end BlockCalculus

/-! ### 2. Weinstein–Aronszajn Spectral Equivalence, Peripheral Spectrum, and Operator Rank -/

section WeinsteinAronszajn

private lemma isUnit_one_sub_comp_of_isUnit {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (U : E →L[ℂ] F) (G : F →L[ℂ] E)
    (h : IsUnit ((1 : E →L[ℂ] E) - G.comp U)) :
    IsUnit ((1 : F →L[ℂ] F) - U.comp G) := by
  obtain ⟨u, hu⟩ := h
  let v : E →L[ℂ] E := ↑u⁻¹
  have hv_left : ∀ y : E, v y - G (U (v y)) = y := fun y ↦ by
    have hmul : ((1 : E →L[ℂ] E) - G.comp U) * v = 1 := hu ▸ Units.mul_inv u
    simpa [sub_mul, one_mul, sub_apply, ContinuousLinearMap.mul_def] using
      DFunLike.congr_fun hmul y
  have hv_right : ∀ y : E, v y - v (G (U y)) = y := fun y ↦ by
    have hmul : v * ((1 : E →L[ℂ] E) - G.comp U) = 1 := hu ▸ Units.inv_mul u
    simpa [mul_sub, mul_one, sub_apply, ContinuousLinearMap.mul_def] using
      DFunLike.congr_fun hmul y
  refine isUnit_iff_exists.mpr ⟨1 + U.comp (v.comp G), ?_, ?_⟩
  · ext x
    change (1 + U.comp (v.comp G)) x - U (G ((1 + U.comp (v.comp G)) x)) = x
    simp only [add_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, map_add]
    have h1 : U (v (G x)) - U (G (U (v (G x)))) = U (G x) := by rw [← map_sub, hv_left (G x)]
    calc x + U (v (G x)) - (U (G x) + U (G (U (v (G x)))))
      _ = x + (U (v (G x)) - U (G (U (v (G x))))) - U (G x) := by abel
      _ = x := by rw [h1, add_sub_cancel_right]
  · ext x
    change (x - U (G x)) + U (v (G (x - U (G x)))) = x
    rw [map_sub G, map_sub v, hv_right (G x), sub_add_cancel]

private lemma isUnit_algebraMap_mul_iff {R : Type*} [Ring R] [Algebra ℂ R]
    {z : ℂ} (hz : z ≠ 0) (a : R) :
    IsUnit (algebraMap ℂ R z * a) ↔ IsUnit a := by
  refine ⟨fun h ↦ ?_, fun h ↦ (hz.isUnit.map (algebraMap ℂ R)).mul h⟩
  have hinv : IsUnit (algebraMap ℂ R z⁻¹) := (inv_ne_zero hz).isUnit.map (algebraMap ℂ R)
  have h1 : algebraMap ℂ R z⁻¹ * (algebraMap ℂ R z * a) = a := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hz, map_one, one_mul]
  exact h1 ▸ hinv.mul h

/-- **Weinstein–Aronszajn nonzero spectral equivalence**: for any pair of continuous linear maps
`U : E →L[ℂ] F` and `G : F →L[ℂ] E` between complex normed spaces and any `z ≠ 0`, `z` lies in the
spectrum of `U ∘L G` if and only if `z` lies in the spectrum of `G ∘L U`. -/
theorem nonzero_mem_spectrum_comp_iff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (U : E →L[ℂ] F) (G : F →L[ℂ] E) {z : ℂ} (hz : z ≠ 0) :
    z ∈ spectrum ℂ (U.comp G) ↔ z ∈ spectrum ℂ (G.comp U) := by
  simp only [spectrum.mem_iff, not_iff_not]
  have hF : algebraMap ℂ (F →L[ℂ] F) z - U.comp G =
      algebraMap ℂ (F →L[ℂ] F) z * ((1 : F →L[ℂ] F) - (z⁻¹ • U).comp G) := by
    rw [← Algebra.smul_def, smul_sub, ContinuousLinearMap.smul_comp, smul_inv_smul₀ hz,
      Algebra.algebraMap_eq_smul_one]
  have hE : algebraMap ℂ (E →L[ℂ] E) z - G.comp U =
      algebraMap ℂ (E →L[ℂ] E) z * ((1 : E →L[ℂ] E) - G.comp (z⁻¹ • U)) := by
    rw [← Algebra.smul_def, smul_sub, ContinuousLinearMap.comp_smul, smul_inv_smul₀ hz,
      Algebra.algebraMap_eq_smul_one]
  rw [hF, hE, isUnit_algebraMap_mul_iff hz, isUnit_algebraMap_mul_iff hz]
  exact ⟨isUnit_one_sub_comp_of_isUnit G (z⁻¹ • U), isUnit_one_sub_comp_of_isUnit (z⁻¹ • U) G⟩

/-- A complex scalar `z` lies in `spectrum ℂ N` for `N : Matrix (Fin n) (Fin n) ℂ` if and only if
`(z • 1 - N).det = 0`. -/
theorem mem_spectrum_matrix_iff_det_eq_zero {n : ℕ} (N : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    z ∈ spectrum ℂ N ↔ (z • (1 : Matrix (Fin n) (Fin n) ℂ) - N).det = 0 := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not]

section SpaceResults

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Nonzero spectral equivalence for `embedVec e ∘L G` when `G ∘L embedVec e` represents `N`: for
all `z ≠ 0`, `z ∈ spectrum ℂ (embedVec e ∘L G) ↔ (z • 1 - N).det = 0`. -/
theorem spectrum_embedVec_comp {n : ℕ} (e : Fin n → X) (G : X →L[ℂ] (Fin n → ℂ))
    {N : Matrix (Fin n) (Fin n) ℂ} (hGN : G.comp (embedVec e) = matrixAlgEquivCLM n N)
    {z : ℂ} (hz : z ≠ 0) :
    z ∈ spectrum ℂ ((embedVec e).comp G) ↔
      (z • (1 : Matrix (Fin n) (Fin n) ℂ) - N).det = 0 := by
  rw [nonzero_mem_spectrum_comp_iff (embedVec e) G hz, hGN,
    AlgEquiv.spectrum_eq (matrixAlgEquivCLM n) N, mem_spectrum_matrix_iff_det_eq_zero]

/-- Nonzero spectral equivalence for `blockOp e f N` on a biorthogonal frame `(e, f)`. -/
theorem spectrum_blockOp {n : ℕ} {e : Fin n → X} {f : Fin n → StrongDual ℂ X}
    (hf : ∀ i j, f i (e j) = if i = j then 1 else 0) (N : Matrix (Fin n) (Fin n) ℂ)
    {z : ℂ} (hz : z ≠ 0) :
    z ∈ spectrum ℂ (blockOp e f N) ↔ (z • (1 : Matrix (Fin n) (Fin n) ℂ) - N).det = 0 := by
  refine spectrum_embedVec_comp e ((matrixAlgEquivCLM n N).comp (projVec f)) ?_ hz
  rw [ContinuousLinearMap.comp_assoc, projVec_comp_embedVec hf, ContinuousLinearMap.comp_id]

/-- Peripheral spectrum reduction for `T = embedVec e ∘L G`: if `G ∘L embedVec e` has matrix `N`
whose eigenvalue set `S` contains at least one nonzero scalar, the peripheral spectrum of `T`
equals `{z ∈ S | ∀ w ∈ S, ‖w‖ ≤ ‖z‖}`. -/
theorem peripheralSpectrum_embedVec_comp_eq {n : ℕ} (e : Fin n → X) (G : X →L[ℂ] (Fin n → ℂ))
    {N : Matrix (Fin n) (Fin n) ℂ} (hGN : G.comp (embedVec e) = matrixAlgEquivCLM n N)
    {S : Set ℂ} (hS : ∀ z : ℂ, (z • (1 : Matrix (Fin n) (Fin n) ℂ) - N).det = 0 ↔ z ∈ S)
    (hz₀ : ∃ z₀ ∈ S, z₀ ≠ 0) :
    {z ∈ spectrum ℂ ((embedVec e).comp G) |
        (‖z‖₊ : ℝ≥0∞) = spectralRadius ℂ ((embedVec e).comp G)} =
      {z ∈ S | ∀ w ∈ S, ‖w‖ ≤ ‖z‖} := by
  let T : X →L[ℂ] X := (embedVec e).comp G
  obtain ⟨z₀, hz₀S, hz₀_ne⟩ := hz₀
  have hSR : spectralRadius ℂ T = ⨆ w ∈ S, (‖w‖₊ : ℝ≥0∞) := by
    rw [spectralRadius_eq_of_unital]
    apply le_antisymm
    · refine iSup₂_le fun k hk ↦ ?_
      by_cases hk0 : k = 0
      · simp [hk0]
      · exact le_iSup₂_of_le k ((hS k).mp ((spectrum_embedVec_comp e G hGN hk0).mp hk)) le_rfl
    · refine iSup₂_le fun w hw ↦ ?_
      by_cases hw0 : w = 0
      · simp [hw0]
      · exact le_iSup₂_of_le w ((spectrum_embedVec_comp e G hGN hw0).mpr ((hS w).mpr hw)) le_rfl
  have hSR_pos : (0 : ℝ≥0∞) < spectralRadius ℂ T := by
    have hz₀_pos : (0 : ℝ≥0∞) < (‖z₀‖₊ : ℝ≥0∞) := by simp [hz₀_ne]
    exact hz₀_pos.trans_le (hSR ▸ le_iSup₂_of_le z₀ hz₀S le_rfl)
  ext z
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨hzT, hznorm⟩ ↦ ?_, fun ⟨hzS, hzmax⟩ ↦ ?_⟩
  · have hz_ne : z ≠ 0 := fun hz0 ↦ by
      rw [hz0] at hznorm; simp only [nnNorm_zero, ENNReal.coe_zero] at hznorm
      exact hSR_pos.ne hznorm
    refine ⟨(hS z).mp ((spectrum_embedVec_comp e G hGN hz_ne).mp hzT), fun w hw ↦ ?_⟩
    have hle : (‖w‖₊ : ℝ≥0∞) ≤ (‖z‖₊ : ℝ≥0∞) := by
      rw [hznorm, hSR]; exact le_iSup₂_of_le w hw le_rfl
    exact_mod_cast hle
  · have hz_ne : z ≠ 0 := fun hz0 ↦ by
      have hle := hzmax z₀ hz₀S; rw [hz0, norm_zero] at hle
      exact hz₀_ne (norm_le_zero_iff.mp hle)
    refine ⟨(spectrum_embedVec_comp e G hGN hz_ne).mpr ((hS z).mpr hzS), ?_⟩
    rw [hSR]
    exact le_antisymm (le_iSup₂_of_le z hzS le_rfl)
      (iSup₂_le fun w hw ↦ by exact_mod_cast hzmax w hw)

/-- Peripheral spectrum formula for `blockOp e f N` on a biorthogonal frame `(e, f)`. -/
theorem peripheralSpectrum_blockOp_eq {n : ℕ} {e : Fin n → X} {f : Fin n → StrongDual ℂ X}
    (hf : ∀ i j, f i (e j) = if i = j then 1 else 0) {N : Matrix (Fin n) (Fin n) ℂ}
    {S : Set ℂ} (hS : ∀ z : ℂ, (z • (1 : Matrix (Fin n) (Fin n) ℂ) - N).det = 0 ↔ z ∈ S)
    (hz₀ : ∃ z₀ ∈ S, z₀ ≠ 0) :
    {z ∈ spectrum ℂ (blockOp e f N) |
        (‖z‖₊ : ℝ≥0∞) = spectralRadius ℂ (blockOp e f N)} =
      {z ∈ S | ∀ w ∈ S, ‖w‖ ≤ ‖z‖} := by
  refine peripheralSpectrum_embedVec_comp_eq e ((matrixAlgEquivCLM n N).comp (projVec f)) ?_ hS hz₀
  rw [ContinuousLinearMap.comp_assoc, projVec_comp_embedVec hf, ContinuousLinearMap.comp_id]

/-- Every operator of the form `embedVec e ∘L G` has rank at most `n`. -/
theorem rank_embedVec_comp_le {n : ℕ} (e : Fin n → X) (G : X →L[ℂ] (Fin n → ℂ)) :
    LinearMap.rank (((embedVec e).comp G : X →L[ℂ] X) : X →ₗ[ℂ] X) ≤ n := by
  let S : Submodule ℂ X := Submodule.span ℂ (Set.range e)
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range e)
  have hsub : LinearMap.range (((embedVec e).comp G : X →L[ℂ] X) : X →ₗ[ℂ] X) ≤ S := by
    rintro _ ⟨x, rfl⟩; change embedVec e (G x) ∈ Submodule.span ℂ (Set.range e)
    rw [← range_embedVec e]; exact ⟨G x, rfl⟩
  have hfin : Module.finrank ℂ S ≤ n := by
    simpa [S, Set.finrank] using finrank_range_le_card (R := ℂ) e
  exact (Submodule.rank_mono hsub).trans
    ((Module.finrank_eq_rank ℂ S).symm.trans_le (Nat.cast_le.mpr hfin))

/-- Every `blockOp e f M` has rank at most `n`. -/
theorem rank_blockOp_le {n : ℕ} (e : Fin n → X) (f : Fin n → StrongDual ℂ X)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    LinearMap.rank (blockOp e f M : X →ₗ[ℂ] X) ≤ n :=
  rank_embedVec_comp_le e _

/-- When `e` is linearly independent and `G ∘L embedVec e` has invertible matrix `N` (`N.det ≠ 0`),
`embedVec e ∘L G` has rank exactly `n`. -/
theorem rank_embedVec_comp_eq {n : ℕ} {e : Fin n → X} (he : LinearIndependent ℂ e)
    {G : X →L[ℂ] (Fin n → ℂ)} {N : Matrix (Fin n) (Fin n) ℂ}
    (hGN : G.comp (embedVec e) = matrixAlgEquivCLM n N) (hdet : N.det ≠ 0) :
    LinearMap.rank (((embedVec e).comp G : X →L[ℂ] X) : X →ₗ[ℂ] X) = n := by
  have hN_unit : IsUnit N := (Matrix.isUnit_iff_isUnit_det N).mpr hdet.isUnit
  obtain ⟨u, hu⟩ := hN_unit.map (matrixAlgEquivCLM n).toMonoidHom
  have hu' : (u : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) = matrixAlgEquivCLM n N := hu
  have hG_surj : Function.Surjective G := fun c ↦ by
    refine ⟨embedVec e ((↑u⁻¹ : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) c), ?_⟩
    change (G.comp (embedVec e)) ((↑u⁻¹ : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) c) = c
    rw [hGN, ← hu']
    change ((u : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) * ↑u⁻¹) c = c
    rw [Units.mul_inv]; rfl
  have hrange : LinearMap.range (((embedVec e).comp G : X →L[ℂ] X) : X →ₗ[ℂ] X) =
      LinearMap.range (embedVec e : (Fin n → ℂ) →ₗ[ℂ] X) := by
    change LinearMap.range
      ((embedVec e : (Fin n → ℂ) →ₗ[ℂ] X).comp (G : X →ₗ[ℂ] (Fin n → ℂ))) = _
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hG_surj)]
  have hequiv : (Fin n → ℂ) ≃ₗ[ℂ] LinearMap.range (embedVec e : (Fin n → ℂ) →ₗ[ℂ] X) :=
    LinearEquiv.ofInjective (embedVec e : (Fin n → ℂ) →ₗ[ℂ] X) (injective_embedVec he)
  have : FiniteDimensional ℂ (LinearMap.range (embedVec e : (Fin n → ℂ) →ₗ[ℂ] X)) :=
    Module.Finite.equiv hequiv
  rw [LinearMap.rank, hrange, ← Module.finrank_eq_rank, ← hequiv.finrank_eq,
    Module.finrank_fin_fun]

/-- On a biorthogonal frame `(e, f)`, the operator rank of `blockOp e f M` equals `M.rank`. -/
theorem rank_blockOp_eq_rank_matrix {n : ℕ} {e : Fin n → X} {f : Fin n → StrongDual ℂ X}
    (hf : ∀ i j, f i (e j) = if i = j then 1 else 0) (M : Matrix (Fin n) (Fin n) ℂ) :
    LinearMap.rank (blockOp e f M : X →ₗ[ℂ] X) = M.rank := by
  have hf_surj : Function.Surjective (projVec f) := fun c ↦ by
    refine ⟨embedVec e c, ?_⟩
    change ((projVec f).comp (embedVec e)) c = c
    rw [projVec_comp_embedVec hf]; rfl
  have hrange : LinearMap.range (blockOp e f M : X →ₗ[ℂ] X) =
      Submodule.map (embedVec e : (Fin n → ℂ) →ₗ[ℂ] X) (LinearMap.range M.toLin') := by
    change LinearMap.range
      ((embedVec e : (Fin n → ℂ) →ₗ[ℂ] X).comp
        (M.toLin'.comp (projVec f : X →ₗ[ℂ] (Fin n → ℂ)))) = _
    rw [LinearMap.range_comp,
      LinearMap.range_comp_of_range_eq_top M.toLin' (LinearMap.range_eq_top.mpr hf_surj)]
  have hequiv : LinearMap.range M.toLin' ≃ₗ[ℂ]
      Submodule.map (embedVec e : (Fin n → ℂ) →ₗ[ℂ] X) (LinearMap.range M.toLin') :=
    Submodule.equivMapOfInjective (embedVec e : (Fin n → ℂ) →ₗ[ℂ] X)
      (injective_embedVec (linearIndependent_of_biorthogonal hf)) _
  have : FiniteDimensional ℂ
      (Submodule.map (embedVec e : (Fin n → ℂ) →ₗ[ℂ] X) (LinearMap.range M.toLin')) :=
    Module.Finite.map _ _
  rw [LinearMap.rank, hrange, ← Module.finrank_eq_rank, ← hequiv.finrank_eq]
  rfl

end SpaceResults

end WeinsteinAronszajn

/-! ### 3. Diagonalization and $s$-th Roots of Matrices with Distinct Eigenvalues -/

section MatrixRoots

private lemma isUnit_end_of_bijective {V : Type*} [AddCommGroup V] [Module ℂ V]
    {T : V →ₗ[ℂ] V} (hT : Function.Bijective T) : IsUnit (T : Module.End ℂ V) := by
  let e : V ≃ₗ[ℂ] V := LinearEquiv.ofBijective T hT
  refine isUnit_iff_exists.mpr ⟨e.symm.toLinearMap, ?_, ?_⟩
  · ext x; exact e.apply_symm_apply x
  · ext x; exact e.symm_apply_apply x

/-- An `n × n` complex matrix `C` possessing `n` pairwise distinct eigenvalues `μ : Fin n → ℂ` is
conjugate by an invertible matrix `P` (`IsUnit P.det`) to `Matrix.diagonal μ`. -/
theorem exists_conj_diagonal_of_distinct_eigenvalues {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    {μ : Fin n → ℂ} (hμ_inj : Function.Injective μ)
    (hμ_eig : ∀ i : Fin n, ∃ v : Fin n → ℂ, v ≠ 0 ∧ C *ᵥ v = μ i • v) :
    ∃ P : Matrix (Fin n) (Fin n) ℂ, IsUnit P.det ∧ C = P * Matrix.diagonal μ * P⁻¹ := by
  choose v hv_ne hv_eig using hμ_eig
  have hv_has : ∀ i : Fin n, Module.End.HasEigenvector C.toLin' (μ i) (v i) := fun i ↦
    ⟨Module.End.mem_eigenspace_iff.mpr (hv_eig i), hv_ne i⟩
  have hv_lin : LinearIndependent ℂ v :=
    Module.End.eigenvectors_linearIndependent' C.toLin' μ hμ_inj v hv_has
  let b : Module.Basis (Fin n) ℂ (Fin n → ℂ) :=
    basisOfLinearIndependentOfCardEqFinrank' v hv_lin (by simp)
  let P : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ v j i
  have hP_single : ∀ j : Fin n, P *ᵥ Pi.single j 1 = v j := fun j ↦ by
    ext i
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
    · simp [P]
    · intro k _ hkj; simp [P, Pi.single_eq_of_ne hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hP_toLin : P.toLin' = (Pi.basisFun ℂ (Fin n)).equiv b (Equiv.refl (Fin n)) := by
    apply (Pi.basisFun ℂ (Fin n)).ext
    intro j
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply, Pi.basisFun_apply,
      Matrix.toLin'_apply, hP_single j]
    simp [b]
  have hP_bij : Function.Bijective P.toLin' := hP_toLin ▸ LinearEquiv.bijective _
  have hP_unit : IsUnit P := by
    simpa using (isUnit_end_of_bijective hP_bij).map Matrix.toLinAlgEquiv'.symm.toMonoidHom
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP_unit
  have hCP : C * P = P * Matrix.diagonal μ := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec, hP_single j, hv_eig j, ← Matrix.mulVec_mulVec,
      Matrix.diagonal_mulVec_single, mul_one,
      show Pi.single j (μ j) = μ j • Pi.single j (1 : ℂ) by ext k; simp [Pi.single_apply],
      Matrix.mulVec_smul, hP_single j]
  refine ⟨P, hP_det, ?_⟩
  rw [← hCP, Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP_det, Matrix.mul_one]

/-- Variant of `exists_conj_diagonal_of_distinct_eigenvalues` taking vanishing of the
characteristic determinants `(μ i • 1 - C).det = 0`. -/
theorem exists_conj_diagonal_of_det_eq_zero {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    {μ : Fin n → ℂ} (hμ_inj : Function.Injective μ)
    (hμ_det : ∀ i : Fin n, (μ i • (1 : Matrix (Fin n) (Fin n) ℂ) - C).det = 0) :
    ∃ P : Matrix (Fin n) (Fin n) ℂ, IsUnit P.det ∧ C = P * Matrix.diagonal μ * P⁻¹ := by
  refine exists_conj_diagonal_of_distinct_eigenvalues C hμ_inj fun i ↦ ?_
  exact Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp
    ((mem_spectrum_matrix_iff_det_eq_zero C (μ i)).mpr (hμ_det i))

private lemma conj_pow_nonsing_inv {n : ℕ} {P D : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P.det)
    (k : ℕ) : (P * D * P⁻¹) ^ k = P * D ^ k * P⁻¹ := by
  induction k with
  | zero => simp [Matrix.mul_nonsing_inv P hP]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc P * D ^ k * P⁻¹ * (P * D * P⁻¹)
      _ = P * D ^ k * (P⁻¹ * P) * D * P⁻¹ := by simp only [Matrix.mul_assoc]
      _ = P * (D ^ k * D) * P⁻¹ := by
          rw [Matrix.nonsing_inv_mul P hP, Matrix.mul_one, Matrix.mul_assoc P (D ^ k) D]

/-- Every `n × n` complex matrix `C` with `n` pairwise distinct eigenvalues admits, for every
`0 < s`, an $s$-th root `M` satisfying `M ^ s = C` and `M.rank = C.rank`. -/
theorem exists_pow_eq_of_distinct_eigenvalues {n : ℕ} {s : ℕ} (hs : 0 < s)
    (C : Matrix (Fin n) (Fin n) ℂ) {μ : Fin n → ℂ} (hμ_inj : Function.Injective μ)
    (hμ_eig : ∀ i : Fin n, ∃ v : Fin n → ℂ, v ≠ 0 ∧ C *ᵥ v = μ i • v) :
    ∃ M : Matrix (Fin n) (Fin n) ℂ, M ^ s = C ∧ M.rank = C.rank := by
  obtain ⟨P, hP, hC⟩ := exists_conj_diagonal_of_distinct_eigenvalues C hμ_inj hμ_eig
  have hex_root : ∀ i : Fin n, ∃ z : ℂ, z ^ s = μ i := fun i ↦ by
    have hdeg : (X ^ s - Polynomial.C (μ i)).degree ≠ 0 := by
      rw [Polynomial.degree_X_pow_sub_C hs (μ i)]; exact_mod_cast hs.ne'
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (X ^ s - Polynomial.C (μ i)) hdeg
    exact ⟨z, sub_eq_zero.mp (by simpa using hz)⟩
  choose d hd using hex_root
  let M : Matrix (Fin n) (Fin n) ℂ := P * Matrix.diagonal d * P⁻¹
  have hPinv : IsUnit P⁻¹.det := by rw [Matrix.det_nonsing_inv]; exact hP.ringInverse
  have hds : d ^ s = μ := funext hd
  refine ⟨M, ?_, ?_⟩
  · rw [conj_pow_nonsing_inv hP s, Matrix.diagonal_pow, hds, ← hC]
  · have hrankM : M.rank = (Matrix.diagonal d).rank := by
      dsimp [M]; rw [Matrix.rank_mul_eq_left_of_isUnit_det P⁻¹ _ hPinv,
        Matrix.rank_mul_eq_right_of_isUnit_det P _ hP]
    have hrankC : C.rank = (Matrix.diagonal μ).rank := by
      rw [hC, Matrix.rank_mul_eq_left_of_isUnit_det P⁻¹ _ hPinv,
        Matrix.rank_mul_eq_right_of_isUnit_det P _ hP]
    let u : Fin n → ℂ := fun i ↦ if d i = 0 then 1 else d i ^ (s - 1)
    have hu_ne : ∀ i : Fin n, u i ≠ 0 := fun i ↦ by
      dsimp [u]; split_ifs with hdi
      · exact one_ne_zero
      · exact pow_ne_zero (s - 1) hdi
    have hdu : Matrix.diagonal d * Matrix.diagonal u = Matrix.diagonal μ := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; dsimp [u]; split_ifs with hdi
      · rw [← hd i, hdi, zero_mul, zero_pow hs.ne']
      · rw [← pow_succ', Nat.sub_add_cancel hs, hd i]
    have hu_det : IsUnit (Matrix.diagonal u).det := by
      rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]; exact fun i _ ↦ hu_ne i
    rw [hrankM, hrankC, ← hdu, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hu_det]

/-- Operator-level $s$-th root on a biorthogonal frame `(e, f)`: if `C : Matrix (Fin n) (Fin n) ℂ`
has `n` pairwise distinct roots `μ` of `det (μ i • 1 - C) = 0`, then for `0 < s` there exists
`B : X →L[ℂ] X` with `B ^ s = blockOp e f C` and `LinearMap.rank B = C.rank`. -/
theorem exists_blockOp_pow_eq_of_det_eq_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} {e : Fin n → X} {f : Fin n → StrongDual ℂ X}
    (hf : ∀ i j, f i (e j) = if i = j then 1 else 0) {s : ℕ} (hs : 0 < s)
    (C : Matrix (Fin n) (Fin n) ℂ) {μ : Fin n → ℂ} (hμ_inj : Function.Injective μ)
    (hμ_det : ∀ i : Fin n, (μ i • (1 : Matrix (Fin n) (Fin n) ℂ) - C).det = 0) :
    ∃ B : X →L[ℂ] X, B ^ s = blockOp e f C ∧ LinearMap.rank (B : X →ₗ[ℂ] X) = C.rank := by
  have hμ_eig : ∀ i : Fin n, ∃ v : Fin n → ℂ, v ≠ 0 ∧ C *ᵥ v = μ i • v := fun i ↦
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp
      ((mem_spectrum_matrix_iff_det_eq_zero C (μ i)).mpr (hμ_det i))
  obtain ⟨M, hMs, hrank⟩ := exists_pow_eq_of_distinct_eigenvalues hs C hμ_inj hμ_eig
  exact ⟨blockOp e f M, by rw [← blockOp_pow hf M hs, hMs],
    by rw [rank_blockOp_eq_rank_matrix hf M, hrank]⟩

end MatrixRoots

/-! ### 4. Nonsingular Upper-Triangular Operator Compressions (`[HLW1]`) and $6$-Frames -/

section UpperTriangularCompression

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma exists_linearIndependent_image_of_le_rank {m : ℕ} {A : X →L[ℂ] X}
    (hrank : (m : Cardinal) ≤ LinearMap.rank (A : X →ₗ[ℂ] X)) :
    ∃ x : Fin m → X, LinearIndependent ℂ (fun j : Fin m ↦ A (x j)) := by
  obtain ⟨s, hs_card, hs_lin⟩ :=
    (LinearMap.le_rank_iff_exists_linearIndependent_finset (n := m)
      (f := (A : X →ₗ[ℂ] X))).mp hrank
  let eqv : Fin m ≃ s := (s.equivFinOfCardEq hs_card).symm
  exact ⟨fun j ↦ (eqv j : X), by simpa [Function.comp_def] using hs_lin.comp eqv eqv.injective⟩

/-- For any bounded linear operator `A : X →L[ℂ] X` of rank at least `m`, there exists a
biorthogonal `m`-frame `(e, f)` such that `compressMat e f A` is upper triangular with all `m`
diagonal entries nonzero (and hence `det (compressMat e f A) ≠ 0`). -/
theorem exists_biorthogonal_upperTriangular_compressMat_of_le_rank {m : ℕ} (A : X →L[ℂ] X)
    (hrank : (m : Cardinal) ≤ LinearMap.rank (A : X →ₗ[ℂ] X)) :
    ∃ (e : Fin m → X) (f : Fin m → StrongDual ℂ X),
      (∀ i j, f i (e j) = if i = j then 1 else 0) ∧ (compressMat e f A).IsUpperTriangular ∧
        (∀ i : Fin m, compressMat e f A i i ≠ 0) ∧ (compressMat e f A).det ≠ 0 := by
  obtain ⟨x, hy⟩ := exists_linearIndependent_image_of_le_rank hrank
  let y : Fin m → X := fun j ↦ A (x j)
  obtain ⟨h, hh⟩ := exists_biorthogonal_strongDual (e := y) hy
  let H : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j ↦ h i (x j)
  let K : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j ↦ h i (A (y j))
  let Qpoly : Matrix (Fin m) (Fin m) ℂ[X] :=
    Matrix.of fun i j ↦ (if i = j then 1 else 0) + Polynomial.X * Polynomial.C (K i j)
  have hQ_eval : ∀ t : ℂ, Qpoly.det.eval t = (1 + t • K).det := fun t ↦ by
    change Polynomial.evalRingHom t Qpoly.det = (1 + t • K).det
    rw [RingHom.map_det]; congr 1; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, coe_evalRingHom, Qpoly, Matrix.of_apply,
      Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp <;> ring
  have hQ_ne : Qpoly.det ≠ 0 := fun h0 ↦ by
    have heval0 := hQ_eval 0
    rw [h0, Polynomial.eval_zero, zero_smul, add_zero, Matrix.det_one] at heval0
    exact zero_ne_one heval0
  let p : ℂ[X] := (-H).charpoly * Qpoly.det
  have hp_ne : p ≠ 0 := mul_ne_zero (Matrix.charpoly_monic (-H)).ne_zero hQ_ne
  obtain ⟨t₀, ht₀_notMem⟩ := Infinite.exists_notMem_finset p.roots.toFinset
  have hp_t₀ : p.eval t₀ ≠ 0 := fun heval ↦
    ht₀_notMem (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr heval))
  have hP_eval : (-H).charpoly.eval t₀ = (H + t₀ • (1 : Matrix (Fin m) (Fin m) ℂ)).det := by
    rw [Matrix.eval_charpoly]; congr 1; ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply, add_comm]
  rw [Polynomial.eval_mul, hP_eval, hQ_eval t₀] at hp_t₀
  have hP₀_ne : (H + t₀ • (1 : Matrix (Fin m) (Fin m) ℂ)).det ≠ 0 := left_ne_zero_of_mul hp_t₀
  have hQ₀_ne : (1 + t₀ • K).det ≠ 0 := right_ne_zero_of_mul hp_t₀
  let P₀ : Matrix (Fin m) (Fin m) ℂ := H + t₀ • 1
  let Q₀ : Matrix (Fin m) (Fin m) ℂ := 1 + t₀ • K
  have hP₀_unit : IsUnit P₀.det := hP₀_ne.isUnit
  let M₀ : Matrix (Fin m) (Fin m) ℂ := P₀⁻¹ * Q₀
  have hM₀_det : M₀.det ≠ 0 := by
    have hmul : P₀.det * M₀.det = Q₀.det := by
      rw [← Matrix.det_mul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv P₀ hP₀_unit, Matrix.one_mul]
    intro h0; rw [h0, mul_zero] at hmul; exact hQ₀_ne hmul.symm
  obtain ⟨U, hU, hT₀_tri⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular M₀
  let T₀ : Matrix (Fin m) (Fin m) ℂ := star U * M₀ * U
  have hT₀_prod : M₀.det = ∏ i : Fin m, T₀ i i :=
    Matrix.det_eq_prod_diag_of_mem_unitaryGroup_isUpperTriangular hU hT₀_tri
  have hprod_ne : (∏ i : Fin m, T₀ i i) ≠ 0 := hT₀_prod ▸ hM₀_det
  have hT₀_diag : ∀ i : Fin m, T₀ i i ≠ 0 := fun i ↦
    Finset.prod_ne_zero_iff.mp hprod_ne i (Finset.mem_univ i)
  have hT₀_det : T₀.det ≠ 0 := by rw [Matrix.det_of_isUpperTriangular hT₀_tri]; exact hprod_ne
  let u₀ : Fin m → X := fun j ↦ x j + t₀ • y j
  let g₀ : Fin m → StrongDual ℂ X := fun i ↦ ∑ k : Fin m, P₀⁻¹ i k • h k
  have hg₀_u₀ : ∀ i j : Fin m, g₀ i (u₀ j) = if i = j then 1 else 0 := fun i j ↦ by
    have hu_eval : ∀ k : Fin m, h k (u₀ j) = P₀ k j := fun k ↦ by
      simp [u₀, P₀, H, hh k j, Matrix.one_apply]
    calc g₀ i (u₀ j)
      _ = ∑ k : Fin m, P₀⁻¹ i k * P₀ k j := by simp [g₀, sum_apply, hu_eval]
      _ = (P₀⁻¹ * P₀) i j := (Matrix.mul_apply (M := P₀⁻¹) (N := P₀) (i := i) (k := j)).symm
      _ = if i = j then 1 else 0 := by rw [Matrix.nonsing_inv_mul P₀ hP₀_unit, Matrix.one_apply]
  have hg₀_Au₀ : ∀ i j : Fin m, g₀ i (A (u₀ j)) = M₀ i j := fun i j ↦ by
    have hAu_eval : ∀ k : Fin m, h k (A (u₀ j)) = Q₀ k j := fun k ↦ by
      simp [u₀, y, Q₀, K, hh k j, Matrix.one_apply]
    calc g₀ i (A (u₀ j))
      _ = ∑ k : Fin m, P₀⁻¹ i k * Q₀ k j := by simp [g₀, sum_apply, hAu_eval]
      _ = M₀ i j := (Matrix.mul_apply (M := P₀⁻¹) (N := Q₀) (i := i) (k := j)).symm
  let e : Fin m → X := fun j ↦ ∑ l : Fin m, U l j • u₀ l
  let f : Fin m → StrongDual ℂ X := fun i ↦ ∑ k : Fin m, (star U) i k • g₀ k
  have hf_biorth : ∀ i j : Fin m, f i (e j) = if i = j then 1 else 0 := fun i j ↦ by
    calc f i (e j)
      _ = ∑ k : Fin m, (star U) i k * ∑ l : Fin m, U l j * g₀ k (u₀ l) := by
          change (∑ k : Fin m, (star U) i k • g₀ k) (∑ l : Fin m, U l j • u₀ l) = _
          rw [sum_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [smul_apply, map_sum, smul_eq_mul]; congr 1
          exact Finset.sum_congr rfl fun l _ ↦ by simp [smul_eq_mul]
      _ = ∑ k : Fin m, (star U) i k * U k j := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1; simp [hg₀_u₀ k]
      _ = (star U * U) i j := (Matrix.mul_apply (M := star U) (N := U) (i := i) (k := j)).symm
      _ = if i = j then 1 else 0 := by rw [Unitary.star_mul_self_of_mem hU, Matrix.one_apply]
  have hcomp_eq : compressMat e f A = T₀ := by
    ext i j
    calc compressMat e f A i j
      _ = ∑ k : Fin m, (star U) i k * ∑ l : Fin m, M₀ k l * U l j := by
          change (∑ k : Fin m, (star U) i k • g₀ k) (A (∑ l : Fin m, U l j • u₀ l)) = _
          rw [sum_apply, map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [smul_apply, map_sum, smul_eq_mul]; congr 1
          exact Finset.sum_congr rfl fun l _ ↦ by
            rw [map_smul, map_smul, hg₀_Au₀, smul_eq_mul, mul_comm]
      _ = (star U * (M₀ * U)) i j := by simp [Matrix.mul_apply]
      _ = T₀ i j := by rw [← Matrix.mul_assoc]
  exact ⟨e, f, hf_biorth, hcomp_eq.symm ▸ hT₀_tri, fun i ↦ by rw [hcomp_eq]; exact hT₀_diag i,
    hcomp_eq.symm ▸ hT₀_det⟩

/-- **Hou–Li–Wong invertible $3 \times 3$ upper-triangular compression**: for any `A : X →L[ℂ] X`
with `3 ≤ LinearMap.rank A`, there exists a biorthogonal $3$-frame `(e, f)` such that
`compressMat e f A` is upper triangular with nonzero diagonal entries and nonzero determinant. -/
theorem exists_biorthogonal_upperTriangular_compressMat_of_three_le_rank (A : X →L[ℂ] X)
    (hrank : (3 : Cardinal) ≤ LinearMap.rank (A : X →ₗ[ℂ] X)) :
    ∃ (e : Fin 3 → X) (f : Fin 3 → StrongDual ℂ X),
      (∀ i j, f i (e j) = if i = j then 1 else 0) ∧
        (compressMat e f A).IsUpperTriangular ∧
        (∀ i : Fin 3, compressMat e f A i i ≠ 0) ∧
        (compressMat e f A).det ≠ 0 :=
  exists_biorthogonal_upperTriangular_compressMat_of_le_rank A hrank

/-- If `A : X →L[ℂ] X` satisfies `A * A = 0` and `3 ≤ LinearMap.rank A`, there exists a
biorthogonal $6$-frame `(e, f)` whose span is `A`-invariant and on which `compressMat e f A`
is the $6 \times 6$ strictly lower block-shift matrix mapping `e 0, e 1, e 2` to `e 3, e 4, e 5`
and annihilating `e 3, e 4, e 5`. -/
theorem exists_six_frame_of_three_le_rank_of_sq_eq_zero (A : X →L[ℂ] X)
    (hrank : (3 : Cardinal) ≤ LinearMap.rank (A : X →ₗ[ℂ] X)) (hA2 : A * A = 0) :
    ∃ (e : Fin 6 → X) (f : Fin 6 → StrongDual ℂ X),
      (∀ i j, f i (e j) = if i = j then 1 else 0) ∧
        (∀ i : Fin 6, A (e i) ∈ Submodule.span ℂ (Set.range e)) ∧
        compressMat e f A = Matrix.of fun i j : Fin 6 ↦
          if i.val = j.val + 3 then 1 else 0 := by
  obtain ⟨x, hy⟩ := exists_linearIndependent_image_of_le_rank hrank
  have hAy : ∀ k : Fin 3, A (A (x k)) = 0 := fun k ↦ by
    change (A * A) (x k) = 0; rw [hA2]; rfl
  let e : Fin 6 → X := ![x 0, x 1, x 2, A (x 0), A (x 1), A (x 2)]
  have he_lin : LinearIndependent ℂ e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc6 : c 0 • x 0 + c 1 • x 1 + c 2 • x 2 +
        (c 3 • A (x 0) + c 4 • A (x 1) + c 5 • A (x 2)) = 0 := by
      simpa [Fin.sum_univ_six, e, add_assoc] using hc
    have hA_app : A (c 0 • x 0 + c 1 • x 1 + c 2 • x 2 +
        (c 3 • A (x 0) + c 4 • A (x 1) + c 5 • A (x 2))) = 0 := by rw [hc6, map_zero]
    simp only [map_add, map_smul, hAy, smul_zero, add_zero] at hA_app
    have hlow := Fintype.linearIndependent_iff.mp hy ![c 0, c 1, c 2]
      (by simpa [Fin.sum_univ_three, add_assoc] using hA_app)
    have hc0 : c 0 = 0 := hlow 0
    have hc1 : c 1 = 0 := hlow 1
    have hc2 : c 2 = 0 := hlow 2
    have hrem : c 3 • A (x 0) + c 4 • A (x 1) + c 5 • A (x 2) = 0 := by
      simpa [hc0, hc1, hc2] using hc6
    have hhigh := Fintype.linearIndependent_iff.mp hy ![c 3, c 4, c 5]
      (by simpa [Fin.sum_univ_three, add_assoc] using hrem)
    have hc3 : c 3 = 0 := hhigh 0
    have hc4 : c 4 = 0 := hhigh 1
    have hc5 : c 5 = 0 := hhigh 2
    intro i; fin_cases i <;> assumption
  obtain ⟨f, hf⟩ := exists_biorthogonal_strongDual he_lin
  refine ⟨e, f, hf, fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact Submodule.subset_span ⟨3, rfl⟩
    · exact Submodule.subset_span ⟨4, rfl⟩
    · exact Submodule.subset_span ⟨5, rfl⟩
    · dsimp [e]; rw [hAy 0]; exact Submodule.zero_mem _
    · dsimp [e]; rw [hAy 1]; exact Submodule.zero_mem _
    · dsimp [e]; rw [hAy 2]; exact Submodule.zero_mem _
  · ext i j
    rw [compressMat_apply, Matrix.of_apply]
    fin_cases j
    · change f i (e 3) = _; rw [hf i 3]; fin_cases i <;> simp
    · change f i (e 4) = _; rw [hf i 4]; fin_cases i <;> simp
    · change f i (e 5) = _; rw [hf i 5]; fin_cases i <;> simp
    · dsimp [e]; rw [hAy 0, map_zero]; fin_cases i <;> simp
    · dsimp [e]; rw [hAy 1, map_zero]; fin_cases i <;> simp
    · dsimp [e]; rw [hAy 2, map_zero]; fin_cases i <;> simp

end UpperTriangularCompression

/-! ### 5. Rank-Two Canonical Normal Forms and Low-Rank Jordan Spectra -/

section RankTwoNormalForm

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma compressMat_fin3_of_cols {e : Fin 3 → X} {f : Fin 3 → StrongDual ℂ X}
    (hf : ∀ i j, f i (e j) = if i = j then 1 else 0) (A : X →L[ℂ] X)
    (M : Matrix (Fin 3) (Fin 3) ℂ)
    (hcol : ∀ j : Fin 3, A (e j) = M 0 j • e 0 + M 1 j • e 1 + M 2 j • e 2) :
    compressMat e f A = M := by
  ext i j
  rw [compressMat_apply, hcol j, map_add, map_add, map_smul, map_smul, map_smul]
  fin_cases i <;> dsimp <;> simp [hf]

private lemma range_mem_span_of_two_linIndep {A : X →L[ℂ] X}
    (hfin : Module.finrank ℂ (LinearMap.range (A : X →ₗ[ℂ] X)) = 2)
    {u : Fin 2 → LinearMap.range (A : X →ₗ[ℂ] X)} (hu : LinearIndependent ℂ u)
    {e : Fin 3 → X}
    (hu0 : (u 0 : X) ∈ Submodule.span ℂ (Set.range e))
    (hu1 : (u 1 : X) ∈ Submodule.span ℂ (Set.range e)) (z : X) :
    A z ∈ Submodule.span ℂ (Set.range e) := by
  have : FiniteDimensional ℂ (LinearMap.range (A : X →ₗ[ℂ] X)) :=
    FiniteDimensional.of_finrank_pos (by omega)
  let b : Module.Basis (Fin 2) ℂ (LinearMap.range (A : X →ₗ[ℂ] X)) :=
    basisOfLinearIndependentOfCardEqFinrank' u hu (by simp [hfin])
  let az : LinearMap.range (A : X →ₗ[ℂ] X) := ⟨A z, LinearMap.mem_range_self _ z⟩
  have hrepr := congrArg Subtype.val (b.sum_repr az)
  simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul_of_tower, b,
    coe_basisOfLinearIndependentOfCardEqFinrank'] at hrepr
  change (az : X) ∈ Submodule.span ℂ (Set.range e)
  rw [← hrepr]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hu0) (Submodule.smul_mem _ _ hu1)

/-- **Structural normal form for bounded rank-two operators** on a complex normed space `X` with
`3 ≤ Module.rank ℂ X`: any `A : X →L[ℂ] X` of rank `2` admits either
(i) a biorthogonal $3$-frame `(e, f)` containing `range A` with compression
`![![a, 0, b], ![0, 0, 0], ![0, 0, c]]` (`a ≠ 0`, `c ≠ 0`),
(ii) a biorthogonal $3$-frame `(e, f)` containing `range A` with compression
`![![a, 0, 0], ![0, 0, 1], ![0, 0, 0]]` (`a ≠ 0`),
(iii) a biorthogonal $3$-frame `(e, f)` containing `range A` with compression
`![![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]`, or
(iv) `A * A = 0` together with both a $4$-vector Jordan basis `(y₀, y₁, x₀, x₁)` decomposing
`A = h₀.smulRight y₀ + h₁.smulRight y₁` (`hᵢ yⱼ = 0`) and a biorthogonal $3$-frame `(e, f)` on
which `compressMat e f A = Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 0, 0]]`. -/
theorem rank_two_normal_form (hdim : (3 : Cardinal) ≤ Module.rank ℂ X) (A : X →L[ℂ] X)
    (hrank : LinearMap.rank (A : X →ₗ[ℂ] X) = 2) :
    (∃ (e : Fin 3 → X) (f : Fin 3 → StrongDual ℂ X) (a b c : ℂ), a ≠ 0 ∧ c ≠ 0 ∧
        (∀ i j, f i (e j) = if i = j then 1 else 0) ∧
        (∀ x, A x ∈ Submodule.span ℂ (Set.range e)) ∧
        compressMat e f A = Matrix.of ![![a, 0, b], ![0, 0, 0], ![0, 0, c]]) ∨
      (∃ (e : Fin 3 → X) (f : Fin 3 → StrongDual ℂ X) (a : ℂ), a ≠ 0 ∧
        (∀ i j, f i (e j) = if i = j then 1 else 0) ∧
        (∀ x, A x ∈ Submodule.span ℂ (Set.range e)) ∧
        compressMat e f A = Matrix.of ![![a, 0, 0], ![0, 0, 1], ![0, 0, 0]]) ∨
      (∃ (e : Fin 3 → X) (f : Fin 3 → StrongDual ℂ X),
        (∀ i j, f i (e j) = if i = j then 1 else 0) ∧
        (∀ x, A x ∈ Submodule.span ℂ (Set.range e)) ∧
        compressMat e f A = Matrix.of ![![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]) ∨
      (A * A = 0 ∧
        (∃ (y x : Fin 2 → X) (h : Fin 2 → StrongDual ℂ X),
          LinearIndependent ℂ ![y 0, y 1, x 0, x 1] ∧ (∀ k : Fin 2, A (y k) = 0) ∧
          (∀ k : Fin 2, A (x k) = y k) ∧
          LinearMap.range (A : X →ₗ[ℂ] X) = Submodule.span ℂ (Set.range y) ∧
          A = (h 0).smulRight (y 0) + (h 1).smulRight (y 1) ∧ (∀ i j : Fin 2, h i (y j) = 0)) ∧
        (∃ (e : Fin 3 → X) (f : Fin 3 → StrongDual ℂ X),
          (∀ i j, f i (e j) = if i = j then 1 else 0) ∧
          compressMat e f A = Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 0, 0]])) := by
  let R : Submodule ℂ X := LinearMap.range (A : X →ₗ[ℂ] X)
  have hR_rank : Module.rank ℂ R = (2 : ℕ) := by simpa [R] using hrank
  have : FiniteDimensional ℂ R :=
    Module.rank_lt_aleph0_iff.mp (hR_rank ▸ Cardinal.natCast_lt_aleph0)
  have hfinR : Module.finrank ℂ R = 2 := Module.finrank_eq_of_rank_eq hR_rank
  let AR : R →ₗ[ℂ] R :=
    { toFun := fun v ↦ ⟨A v.1, LinearMap.mem_range_self _ v.1⟩
      map_add' := fun u v ↦ Subtype.ext (map_add A u.1 v.1)
      map_smul' := fun c v ↦ Subtype.ext (map_smul A c v.1) }
  have hAR_le : Module.finrank ℂ (LinearMap.range AR) ≤ 2 :=
    (Submodule.finrank_le (LinearMap.range AR)).trans_eq hfinR
  rcases Nat.lt_or_eq_of_le hAR_le with hlt2 | heq2
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt2) with hlt1 | heq1
    · -- Case `finrank (range AR) = 0`: `A * A = 0` (Form (iv))
      have heq0 : Module.finrank ℂ (LinearMap.range AR) = 0 := Nat.lt_one_iff.mp hlt1
      have hAR_bot : LinearMap.range AR = ⊥ := Submodule.finrank_eq_zero.mp heq0
      have hA2 : A * A = 0 := by
        ext z
        have hmem : AR ⟨A z, LinearMap.mem_range_self _ z⟩ ∈ LinearMap.range AR :=
          LinearMap.mem_range_self AR _
        rw [hAR_bot, Submodule.mem_bot] at hmem
        exact congrArg Subtype.val hmem
      right; right; right
      let bR : Module.Basis (Fin 2) ℂ R := Module.finBasisOfFinrankEq ℂ R hfinR
      let y : Fin 2 → X := fun k ↦ (bR k).1
      choose x hx using fun k : Fin 2 ↦ (bR k).2
      have hAx : ∀ k : Fin 2, A (x k) = y k := hx
      have hAy : ∀ k : Fin 2, A (y k) = 0 := fun k ↦ by
        rw [← hAx k]; change (A * A) (x k) = 0; rw [hA2]; rfl
      have hy_lin : LinearIndependent ℂ y :=
        bR.linearIndependent.map' R.subtype R.ker_subtype
      let v4 : Fin 4 → X := ![y 0, y 1, x 0, x 1]
      have hv4_lin : LinearIndependent ℂ v4 := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hc4 : c 0 • y 0 + c 1 • y 1 + c 2 • x 0 + c 3 • x 1 = 0 := by
          simpa [Fin.sum_univ_four, v4] using hc
        have hA_app : A (c 0 • y 0 + c 1 • y 1 + c 2 • x 0 + c 3 • x 1) = 0 := by
          rw [hc4, map_zero]
        simp only [map_add, map_smul, hAy, hAx, smul_zero, zero_add] at hA_app
        have hc23 := Fintype.linearIndependent_iff.mp hy_lin ![c 2, c 3]
          (by simpa [Fin.sum_univ_two] using hA_app)
        have hc2 : c 2 = 0 := hc23 0
        have hc3 : c 3 = 0 := hc23 1
        have hc01_eq : c 0 • y 0 + c 1 • y 1 = 0 := by simpa [hc2, hc3] using hc4
        have hc01 := Fintype.linearIndependent_iff.mp hy_lin ![c 0, c 1]
          (by simpa [Fin.sum_univ_two] using hc01_eq)
        intro i; fin_cases i
        · exact hc01 0
        · exact hc01 1
        · exact hc2
        · exact hc3
      have hR_span : LinearMap.range (A : X →ₗ[ℂ] X) = Submodule.span ℂ (Set.range y) := by
        change R = Submodule.span ℂ (Set.range (R.subtype ∘ bR))
        rw [Set.range_comp, ← Submodule.map_span, bR.span_eq, Submodule.map_top,
          Submodule.range_subtype]
      obtain ⟨q4, hq4⟩ := exists_biorthogonal_strongDual hv4_lin
      let h : Fin 2 → StrongDual ℂ X := ![((q4 0).comp A), ((q4 1).comp A)]
      have hA_decomp : A = (h 0).smulRight (y 0) + (h 1).smulRight (y 1) := by
        ext z
        let azR : R := ⟨A z, LinearMap.mem_range_self _ z⟩
        have hz_val : (azR : X) = bR.repr azR 0 • y 0 + bR.repr azR 1 • y 1 := by
          have hrepr := congrArg Subtype.val (bR.sum_repr azR)
          simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul_of_tower] at hrepr
          exact hrepr.symm
        have hq0 : q4 0 (azR : X) = bR.repr azR 0 := by
          rw [hz_val, map_add, map_smul, map_smul]
          have h00 : q4 0 (y 0) = 1 := by simpa [v4] using hq4 0 0
          have h01 : q4 0 (y 1) = 0 := by simpa [v4] using hq4 0 1
          simp [h00, h01]
        have hq1 : q4 1 (azR : X) = bR.repr azR 1 := by
          rw [hz_val, map_add, map_smul, map_smul]
          have h10 : q4 1 (y 0) = 0 := by simpa [v4] using hq4 1 0
          have h11 : q4 1 (y 1) = 1 := by simpa [v4] using hq4 1 1
          simp [h10, h11]
        simp only [add_apply, ContinuousLinearMap.smulRight_apply, h, Matrix.cons_val_zero,
          Matrix.cons_val_one, ContinuousLinearMap.comp_apply]
        change (azR : X) = q4 0 (azR : X) • y 0 + q4 1 (azR : X) • y 1
        rw [hq0, hq1, ← hz_val]
      have hhy : ∀ i j : Fin 2, h i (y j) = 0 := fun i j ↦ by fin_cases i <;> simp [h, hAy j]
      let u4 : Fin 4 → X := ![x 1 + y 1, y 0, x 0, x 1]
      have hu4_lin : LinearIndependent ℂ u4 := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hc4 : c 0 • (x 1 + y 1) + c 1 • y 0 + c 2 • x 0 + c 3 • x 1 = 0 := by
          simpa [Fin.sum_univ_four, u4] using hc
        have hrearr : c 1 • y 0 + c 0 • y 1 + c 2 • x 0 + (c 0 + c 3) • x 1 = 0 := by
          rw [← hc4]; module
        have hall := Fintype.linearIndependent_iff.mp hv4_lin
          ![c 1, c 0, c 2, c 0 + c 3] (by simpa [Fin.sum_univ_four, v4] using hrearr)
        have hc1 : c 1 = 0 := hall 0
        have hc0 : c 0 = 0 := hall 1
        have hc2 : c 2 = 0 := hall 2
        have hc3 : c 3 = 0 := by have := hall 3; simpa [hc0] using this
        intro i; fin_cases i <;> assumption
      obtain ⟨g4, hg4⟩ := exists_biorthogonal_strongDual hu4_lin
      let e3 : Fin 3 → X := fun i ↦ u4 i.castSucc
      let f3 : Fin 3 → StrongDual ℂ X := fun i ↦ g4 i.castSucc
      have hf3 : ∀ i j : Fin 3, f3 i (e3 j) = if i = j then 1 else 0 := fun i j ↦ by
        simpa [f3, e3, Fin.castSucc_inj] using hg4 i.castSucc j.castSucc
      have hcomp3 : compressMat e3 f3 A = Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 0, 0]] := by
        ext i j; rw [compressMat_apply]
        fin_cases j
        · dsimp
          have hAe0 : A (e3 0) = u4 0 - u4 3 := by simp [e3, u4, hAx 1, hAy 1]
          rw [hAe0, map_sub]
          have hg0 := hg4 i.castSucc 0; have hg3 := hg4 i.castSucc 3
          fin_cases i <;> dsimp at hg0 hg3 ⊢ <;> simp [f3, hg0, hg3]
        · dsimp
          have hAe1 : A (e3 1) = 0 := by simp [e3, u4, hAy 0]
          rw [hAe1, map_zero]; fin_cases i <;> rfl
        · dsimp
          have hAe2 : A (e3 2) = u4 1 := by simp [e3, u4, hAx 0]
          rw [hAe2]
          have hg1 := hg4 i.castSucc 1
          fin_cases i <;> dsimp at hg1 ⊢ <;> simp [f3, hg1]
      exact ⟨hA2, ⟨y, x, h, hv4_lin, hAy, hAx, hR_span, hA_decomp, hhy⟩, ⟨e3, f3, hf3, hcomp3⟩⟩
    · -- Case `finrank (range AR) = 1`: Form (ii) or Form (iii)
      let bS : Module.Basis (Fin 1) ℂ (LinearMap.range AR) :=
        Module.finBasisOfFinrankEq ℂ (LinearMap.range AR) heq1
      let w₀R : R := (bS 0).1
      have hw₀_ne : (w₀R : X) ≠ 0 := fun h0 ↦ bS.ne_zero 0 (Subtype.ext (Subtype.ext h0))
      have hw₀_mem : AR w₀R ∈ LinearMap.range AR := LinearMap.mem_range_self AR w₀R
      let a : ℂ := bS.repr ⟨AR w₀R, hw₀_mem⟩ 0
      have hAw₀ : A w₀R.1 = a • w₀R.1 := by
        have hval := congrArg (fun z : LinearMap.range AR ↦ (z.1 : X))
          (bS.sum_repr ⟨AR w₀R, hw₀_mem⟩)
        simpa [Fin.sum_univ_one, a, w₀R, AR] using hval.symm
      by_cases ha : a = 0
      · -- Subcase `a = 0`: Form (iii)
        right; right; left
        have hAw₀_zero : A w₀R.1 = 0 := by simpa [ha] using hAw₀
        obtain ⟨uR, huR⟩ := (bS 0).2
        obtain ⟨x₀, hx₀⟩ := uR.2
        have hx₀_eq : A x₀ = uR.1 := hx₀
        have hA2x₀ : A (A x₀) = w₀R.1 := by
          simpa [AR, hx₀_eq, w₀R] using congrArg Subtype.val huR
        let e : Fin 3 → X := ![w₀R.1, A x₀, x₀]
        have he_lin : LinearIndependent ℂ e := by
          rw [Fintype.linearIndependent_iff]; intro c hc
          have hc3 : c 0 • w₀R.1 + c 1 • A x₀ + c 2 • x₀ = 0 := by
            simpa [Fin.sum_univ_three, e] using hc
          have hAA : A (A (c 0 • w₀R.1 + c 1 • A x₀ + c 2 • x₀)) = 0 := by
            rw [hc3, map_zero, map_zero]
          simp only [map_add, map_smul, hAw₀_zero, hA2x₀, smul_zero, zero_add] at hAA
          have hc2 : c 2 = 0 := (smul_eq_zero.mp hAA).resolve_right hw₀_ne
          have hc' : c 0 • w₀R.1 + c 1 • A x₀ = 0 := by simpa [hc2] using hc3
          have hA1 : A (c 0 • w₀R.1 + c 1 • A x₀) = 0 := by rw [hc', map_zero]
          simp only [map_add, map_smul, hAw₀_zero, hA2x₀, smul_zero, zero_add] at hA1
          have hc1 : c 1 = 0 := (smul_eq_zero.mp hA1).resolve_right hw₀_ne
          have hc0 : c 0 = 0 :=
            (smul_eq_zero.mp (by simpa [hc1] using hc')).resolve_right hw₀_ne
          intro i; fin_cases i <;> assumption
        have he01_linR : LinearIndependent ℂ ![w₀R, uR] := by
          rw [Fintype.linearIndependent_iff]; intro c hc
          have hval : c 0 • w₀R.1 + c 1 • A x₀ = 0 := by
            simpa [Fin.sum_univ_two, hx₀_eq] using congrArg Subtype.val hc
          have hall := Fintype.linearIndependent_iff.mp he_lin ![c 0, c 1, 0]
            (by simpa [Fin.sum_univ_three, e] using hval)
          intro k; fin_cases k
          · exact hall 0
          · exact hall 1
        have hspan : ∀ z : X, A z ∈ Submodule.span ℂ (Set.range e) :=
          range_mem_span_of_two_linIndep hfinR he01_linR
            (Submodule.subset_span ⟨0, rfl⟩) (hx₀_eq ▸ Submodule.subset_span ⟨1, rfl⟩)
        obtain ⟨f, hf⟩ := exists_biorthogonal_strongDual he_lin
        refine ⟨e, f, hf, hspan, compressMat_fin3_of_cols hf A _ fun j ↦ ?_⟩
        fin_cases j <;> dsimp [e] <;> simp [hAw₀_zero, hA2x₀]
      · -- Subcase `a ≠ 0`: Form (ii)
        right; left
        have hker_dim : Module.finrank ℂ (LinearMap.ker AR) = 1 := by
          have hrn := LinearMap.finrank_range_add_finrank_ker AR; omega
        let bK : Module.Basis (Fin 1) ℂ (LinearMap.ker AR) :=
          Module.finBasisOfFinrankEq ℂ (LinearMap.ker AR) hker_dim
        let w₁R : R := (bK 0).1
        have hw₁_ne : (w₁R : X) ≠ 0 := fun h0 ↦ bK.ne_zero 0 (Subtype.ext (Subtype.ext h0))
        have hAw₁ : A w₁R.1 = 0 := congrArg Subtype.val (bK 0).2
        obtain ⟨v₂, hv₂⟩ := w₁R.2
        have hv₂_eq : A v₂ = w₁R.1 := hv₂
        let e : Fin 3 → X := ![w₀R.1, w₁R.1, v₂]
        have he_lin : LinearIndependent ℂ e := by
          rw [Fintype.linearIndependent_iff]; intro c hc
          have hc3 : c 0 • w₀R.1 + c 1 • w₁R.1 + c 2 • v₂ = 0 := by
            simpa [Fin.sum_univ_three, e] using hc
          have hAA : A (A (c 0 • w₀R.1 + c 1 • w₁R.1 + c 2 • v₂)) = 0 := by
            rw [hc3, map_zero, map_zero]
          simp only [map_add, map_smul, hAw₀, hAw₁, hv₂_eq, smul_zero, add_zero, smul_smul] at hAA
          have hc0a : c 0 * a * a = 0 := (smul_eq_zero.mp hAA).resolve_right hw₀_ne
          have hc0 : c 0 = 0 :=
            (mul_eq_zero.mp ((mul_eq_zero.mp hc0a).resolve_right ha)).resolve_right ha
          have hc' : c 1 • w₁R.1 + c 2 • v₂ = 0 := by simpa [hc0] using hc3
          have hA1 : A (c 1 • w₁R.1 + c 2 • v₂) = 0 := by rw [hc', map_zero]
          simp only [map_add, map_smul, hAw₁, hv₂_eq, smul_zero, zero_add] at hA1
          have hc2 : c 2 = 0 := (smul_eq_zero.mp hA1).resolve_right hw₁_ne
          have hc1 : c 1 = 0 :=
            (smul_eq_zero.mp (by simpa [hc2] using hc')).resolve_right hw₁_ne
          intro i; fin_cases i <;> assumption
        have hw01_linR : LinearIndependent ℂ ![w₀R, w₁R] := by
          rw [Fintype.linearIndependent_iff]; intro c hc
          have hval : c 0 • w₀R.1 + c 1 • w₁R.1 = 0 := by
            simpa [Fin.sum_univ_two] using congrArg Subtype.val hc
          have hall := Fintype.linearIndependent_iff.mp he_lin ![c 0, c 1, 0]
            (by simpa [Fin.sum_univ_three, e] using hval)
          intro k; fin_cases k
          · exact hall 0
          · exact hall 1
        have hspan : ∀ z : X, A z ∈ Submodule.span ℂ (Set.range e) :=
          range_mem_span_of_two_linIndep hfinR hw01_linR
            (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩)
        obtain ⟨f, hf⟩ := exists_biorthogonal_strongDual he_lin
        refine ⟨e, f, a, ha, hf, hspan, compressMat_fin3_of_cols hf A _ fun j ↦ ?_⟩
        fin_cases j <;> dsimp [e] <;> simp [hAw₀, hAw₁, hv₂_eq]
  · -- Case `finrank (range AR) = 2`: Form (i)
    left
    have hAR_top : LinearMap.range AR = ⊤ :=
      Submodule.eq_top_of_finrank_eq (heq2.trans hfinR.symm)
    have hAR_surj : Function.Surjective AR := LinearMap.range_eq_top.mp hAR_top
    have hAR_bij : Function.Bijective AR :=
      ⟨LinearMap.injective_iff_surjective.mpr hAR_surj, hAR_surj⟩
    let bR : Module.Basis (Fin 2) ℂ R := Module.finBasisOfFinrankEq ℂ R hfinR
    let MR : Matrix (Fin 2) (Fin 2) ℂ := LinearMap.toMatrix bR bR AR
    have hMR_unit : IsUnit MR := by
      simpa [MR] using
        (isUnit_end_of_bijective hAR_bij).map (LinearMap.toMatrixAlgEquiv bR).toMonoidHom
    have hMR_det : MR.det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det MR).mp hMR_unit)
    obtain ⟨U, hU, hTR_tri⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular MR
    let TR : Matrix (Fin 2) (Fin 2) ℂ := star U * MR * U
    have hTR_prod : MR.det = ∏ k : Fin 2, TR k k :=
      Matrix.det_eq_prod_diag_of_mem_unitaryGroup_isUpperTriangular hU hTR_tri
    have hTR_pne : (∏ k : Fin 2, TR k k) ≠ 0 := hTR_prod ▸ hMR_det
    have hTR_diag : ∀ k : Fin 2, TR k k ≠ 0 := fun k ↦
      Finset.prod_ne_zero_iff.mp hTR_pne k (Finset.mem_univ k)
    have hTR_10 : TR 1 0 = 0 := hTR_tri (by decide : (0 : Fin 2) < 1)
    let uR : Fin 2 → R := fun j ↦ ∑ k : Fin 2, U k j • bR k
    have hU_mul : U * TR = MR * U := by
      calc U * (star U * MR * U)
        _ = (U * star U) * MR * U := by simp only [Matrix.mul_assoc]
        _ = MR * U := by rw [Matrix.mem_unitaryGroup_iff.mp hU, Matrix.one_mul]
    have hAR_uR : ∀ j : Fin 2, AR (uR j) = ∑ l : Fin 2, TR l j • uR l := fun j ↦ by
      have h1 : AR (uR j) = ∑ i : Fin 2, (MR * U) i j • bR i := by
        simp only [uR, map_sum, map_smul]
        calc ∑ k : Fin 2, U k j • AR (bR k)
          _ = ∑ k : Fin 2, U k j • ∑ i : Fin 2, MR i k • bR i := by
              refine Finset.sum_congr rfl fun k _ ↦ congrArg (U k j • ·) ?_
              simp [MR, LinearMap.toMatrix_apply]
          _ = ∑ i : Fin 2, (∑ k : Fin 2, MR i k * U k j) • bR i := by
              simp_rw [Finset.smul_sum, smul_smul, mul_comm (U _ j)]
              rw [Finset.sum_comm]; simp_rw [← Finset.sum_smul]
          _ = ∑ i : Fin 2, (MR * U) i j • bR i := rfl
      have h2 : ∑ l : Fin 2, TR l j • uR l = ∑ i : Fin 2, (U * TR) i j • bR i := by
        simp only [uR, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_smul]
        exact congrArg (· • bR i) (by simp [Matrix.mul_apply, mul_comm])
      rw [h1, h2, hU_mul]
    have huR_lin : LinearIndependent ℂ uR := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hU_c : U *ᵥ c = 0 := by
        have hsum : ∑ i : Fin 2, (U *ᵥ c) i • bR i = 0 := by
          calc ∑ i : Fin 2, (U *ᵥ c) i • bR i
            _ = ∑ j : Fin 2, c j • uR j := by
                simp only [uR, Matrix.mulVec, dotProduct, Finset.sum_smul, smul_smul,
                  Finset.smul_sum]
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun j _ ↦
                  Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]
            _ = 0 := hc
        ext i; exact Fintype.linearIndependent_iff.mp bR.linearIndependent (U *ᵥ c) hsum i
      have hstarU : (star U * U) *ᵥ c = 0 := by
        rw [← Matrix.mulVec_mulVec, hU_c, Matrix.mulVec_zero]
      rw [Unitary.star_mul_self_of_mem hU, Matrix.one_mulVec] at hstarU
      exact congrFun hstarU
    have hker_ne_bot : LinearMap.ker (A : X →ₗ[ℂ] X) ≠ ⊥ := fun hbot ↦ by
      have hrn := LinearMap.rank_range_add_rank_ker (A : X →ₗ[ℂ] X)
      change LinearMap.rank (A : X →ₗ[ℂ] X) + Module.rank ℂ (LinearMap.ker (A : X →ₗ[ℂ] X)) =
        Module.rank ℂ X at hrn
      rw [hrank, hbot, rank_bot, add_zero] at hrn
      have hle : (3 : Cardinal) ≤ 2 := hrn ▸ hdim
      norm_cast at hle
    obtain ⟨v₁, hv₁_mem, hv₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
    have hAv₁ : A v₁ = 0 := hv₁_mem
    let a := TR 0 0; let b := TR 0 1; let c := TR 1 1
    have hAu0 : A (uR 0).1 = a • (uR 0).1 := by
      simpa [AR, Fin.sum_univ_two, hTR_10, a] using congrArg Subtype.val (hAR_uR 0)
    have hAu1 : A (uR 1).1 = b • (uR 0).1 + c • (uR 1).1 := by
      simpa [AR, Fin.sum_univ_two, b, c] using congrArg Subtype.val (hAR_uR 1)
    let e : Fin 3 → X := ![(uR 0).1, v₁, (uR 1).1]
    have he_lin : LinearIndependent ℂ e := by
      rw [Fintype.linearIndependent_iff]; intro d hd
      have hd3 : d 0 • (uR 0).1 + d 1 • v₁ + d 2 • (uR 1).1 = 0 := by
        simpa [Fin.sum_univ_three, e] using hd
      have hA_app : A (d 0 • (uR 0).1 + d 1 • v₁ + d 2 • (uR 1).1) = 0 := by rw [hd3, map_zero]
      simp only [map_add, map_smul, hAu0, hAv₁, hAu1, smul_zero, add_zero, smul_add,
        smul_smul] at hA_app
      have hR_eq : (d 0 * a + d 2 * b) • uR 0 + (d 2 * c) • uR 1 = 0 := by
        apply Subtype.ext
        change (d 0 * a + d 2 * b) • (uR 0).1 + (d 2 * c) • (uR 1).1 = 0
        rw [add_smul, add_assoc]; exact hA_app
      have huR_zero := Fintype.linearIndependent_iff.mp huR_lin
        ![d 0 * a + d 2 * b, d 2 * c] (by simpa [Fin.sum_univ_two] using hR_eq)
      have hd2 : d 2 = 0 := (mul_eq_zero.mp (huR_zero 1)).resolve_right (hTR_diag 1)
      have hd0 : d 0 = 0 :=
        (mul_eq_zero.mp (by simpa [hd2] using huR_zero 0)).resolve_right (hTR_diag 0)
      have hd1 : d 1 = 0 :=
        (smul_eq_zero.mp (by simpa [hd0, hd2] using hd3)).resolve_right hv₁_ne
      intro i; fin_cases i <;> assumption
    have hspan : ∀ z : X, A z ∈ Submodule.span ℂ (Set.range e) :=
      range_mem_span_of_two_linIndep hfinR huR_lin
        (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨2, rfl⟩)
    obtain ⟨f, hf⟩ := exists_biorthogonal_strongDual he_lin
    refine ⟨e, f, a, b, c, hTR_diag 0, hTR_diag 1, hf, hspan,
      compressMat_fin3_of_cols hf A _ fun j ↦ ?_⟩
    fin_cases j <;> dsimp [e] <;> simp [hAu0, hAv₁, hAu1]

/-- Specialization of `rank_two_normal_form` when `A * A ≠ 0`: only the three $3 \times 3$
invariant-range canonical forms (i), (ii), and (iii) occur. -/
theorem rank_two_normal_form_of_sq_ne_zero (hdim : (3 : Cardinal) ≤ Module.rank ℂ X)
    (A : X →L[ℂ] X) (hrank : LinearMap.rank (A : X →ₗ[ℂ] X) = 2) (hA2 : A * A ≠ 0) :
    (∃ (e : Fin 3 → X) (f : Fin 3 → StrongDual ℂ X) (a b c : ℂ), a ≠ 0 ∧ c ≠ 0 ∧
        (∀ i j, f i (e j) = if i = j then 1 else 0) ∧
        (∀ x, A x ∈ Submodule.span ℂ (Set.range e)) ∧
        compressMat e f A = Matrix.of ![![a, 0, b], ![0, 0, 0], ![0, 0, c]]) ∨
      (∃ (e : Fin 3 → X) (f : Fin 3 → StrongDual ℂ X) (a : ℂ), a ≠ 0 ∧
        (∀ i j, f i (e j) = if i = j then 1 else 0) ∧
        (∀ x, A x ∈ Submodule.span ℂ (Set.range e)) ∧
        compressMat e f A = Matrix.of ![![a, 0, 0], ![0, 0, 1], ![0, 0, 0]]) ∨
      (∃ (e : Fin 3 → X) (f : Fin 3 → StrongDual ℂ X),
        (∀ i j, f i (e j) = if i = j then 1 else 0) ∧
        (∀ x, A x ∈ Submodule.span ℂ (Set.range e)) ∧
        compressMat e f A = Matrix.of ![![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]) := by
  rcases rank_two_normal_form hdim A hrank with h1 | h2 | h3 | ⟨hzero, _, _⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)
  · exact absurd hzero hA2

/-- Unconditional $3$-frame compression classification for any rank-two operator `A : X →L[ℂ] X` on
a space with `3 ≤ Module.rank ℂ X`: `compressMat e f A` always takes one of the three forms (i),
(ii), or (iii), merging the `A * A = 0` case into form (ii) with `a = 1`. -/
theorem rank_two_compressMat_normal_form (hdim : (3 : Cardinal) ≤ Module.rank ℂ X)
    (A : X →L[ℂ] X) (hrank : LinearMap.rank (A : X →ₗ[ℂ] X) = 2) :
    (∃ (e : Fin 3 → X) (f : Fin 3 → StrongDual ℂ X) (a b c : ℂ), a ≠ 0 ∧ c ≠ 0 ∧
        (∀ i j, f i (e j) = if i = j then 1 else 0) ∧
        compressMat e f A = Matrix.of ![![a, 0, b], ![0, 0, 0], ![0, 0, c]]) ∨
      (∃ (e : Fin 3 → X) (f : Fin 3 → StrongDual ℂ X) (a : ℂ), a ≠ 0 ∧
        (∀ i j, f i (e j) = if i = j then 1 else 0) ∧
        compressMat e f A = Matrix.of ![![a, 0, 0], ![0, 0, 1], ![0, 0, 0]]) ∨
      (∃ (e : Fin 3 → X) (f : Fin 3 → StrongDual ℂ X),
        (∀ i j, f i (e j) = if i = j then 1 else 0) ∧
        compressMat e f A = Matrix.of ![![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]) := by
  rcases rank_two_normal_form hdim A hrank with
    ⟨e, f, a, b, c, ha, hc, hf, _, hM⟩ | ⟨e, f, a, ha, hf, _, hM⟩ |
    ⟨e, f, hf, _, hM⟩ | ⟨_, _, ⟨e, f, hf, hM⟩⟩
  · exact Or.inl ⟨e, f, a, b, c, ha, hc, hf, hM⟩
  · exact Or.inr (Or.inl ⟨e, f, a, ha, hf, hM⟩)
  · exact Or.inr (Or.inr ⟨e, f, hf, hM⟩)
  · exact Or.inr (Or.inl ⟨e, f, 1, one_ne_zero, hf, hM⟩)

/-- For any rank-one operator `f.smulRight x` and any bounded operator `D : X →L[ℂ] X`, the
nonzero spectrum of `D * f.smulRight x + f.smulRight x * D` coincides with the nonzero roots of the
$2 \times 2$ determinant `det (z • 1 - ![![f (D x), f x], ![f (D (D x)), f (D x)]]) = 0`. -/
theorem nonzero_mem_spectrum_jordan_smulRight (x : X) (f : StrongDual ℂ X) (D : X →L[ℂ] X)
    {z : ℂ} (hz : z ≠ 0) :
    z ∈ spectrum ℂ (D * f.smulRight x + f.smulRight x * D) ↔
      (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        Matrix.of ![![f (D x), f x], ![f (D (D x)), f (D x)]]).det = 0 := by
  let e : Fin 2 → X := ![D x, x]
  let g : Fin 2 → StrongDual ℂ X := ![f, f.comp D]
  have hfactor : D * f.smulRight x + f.smulRight x * D = (embedVec e).comp (projVec g) := by
    ext w; simp [e, g, embedVec_apply, Fin.sum_univ_two]
  have hcomp : (projVec g).comp (embedVec e) =
      matrixAlgEquivCLM 2 (Matrix.of ![![f (D x), f x], ![f (D (D x)), f (D x)]]) := by
    ext c i; fin_cases i <;>
      simp [e, g, embedVec_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct, mul_comm]
  rw [hfactor]
  exact spectrum_embedVec_comp e (projVec g) hcomp hz

private lemma compressMat_mul_eq_of_span {n : ℕ} {e : Fin n → X} {f : Fin n → StrongDual ℂ X}
    (hf : ∀ i j, f i (e j) = if i = j then 1 else 0) {A : X →L[ℂ] X}
    (hspan : ∀ x, A x ∈ Submodule.span ℂ (Set.range e)) :
    compressMat e f (A * A) = compressMat e f A * compressMat e f A := by
  ext i j
  change f i (A (A (e j))) = (compressMat e f A * compressMat e f A) i j
  rw [← embedVec_projVec_of_mem_span hf (hspan (e j)), embedVec_apply, map_sum, map_sum]
  simp only [map_smul, projVec_apply, smul_eq_mul, compressMat_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- If `A : X →L[ℂ] X` has rank `2` and satisfies `A * A = 0` on a space with
`3 ≤ Module.rank ℂ X`, then for every bounded operator `D : X →L[ℂ] X` there exists a $2 \times 2$
complex matrix `M` whose nonzero spectrum coincides with that of `A * D + D * A`. -/
theorem nonzero_mem_spectrum_jordan_of_rank_two_sq_eq_zero
    (hdim : (3 : Cardinal) ≤ Module.rank ℂ X) {A : X →L[ℂ] X}
    (hrank : LinearMap.rank (A : X →ₗ[ℂ] X) = 2) (hA2 : A * A = 0) (D : X →L[ℂ] X) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℂ,
      ∀ z : ℂ, z ≠ 0 → (z ∈ spectrum ℂ (A * D + D * A) ↔ z ∈ spectrum ℂ M) := by
  rcases rank_two_normal_form hdim A hrank with
    ⟨e, f, a, b, c, ha, _, hf, hspan, hM⟩ |
    ⟨e, f, a, ha, hf, hspan, hM⟩ |
    ⟨e, f, hf, hspan, hM⟩ |
    ⟨_, ⟨y, _, h, _, _, _, _, hA_eq, hhy⟩, _⟩
  · exfalso
    have hsq := congrFun (congrFun (compressMat_mul_eq_of_span hf hspan) 0) 0
    rw [hA2, hM] at hsq
    exact mul_ne_zero ha ha (by simpa [Matrix.mul_apply, Fin.sum_univ_three] using hsq.symm)
  · exfalso
    have hsq := congrFun (congrFun (compressMat_mul_eq_of_span hf hspan) 0) 0
    rw [hA2, hM] at hsq
    exact mul_ne_zero ha ha (by simpa [Matrix.mul_apply, Fin.sum_univ_three] using hsq.symm)
  · exfalso
    have hsq02 := congrFun (congrFun (compressMat_mul_eq_of_span hf hspan) 0) (2 : Fin 3)
    rw [hA2, hM] at hsq02
    exact (one_ne_zero : (1 : ℂ) ≠ 0)
      (by simpa [Matrix.mul_apply, Fin.sum_univ_three] using hsq02.symm)
  · let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ h i (D (y j))
    let K : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ h i (D (D (y j)))
    let e4 : Fin 4 → X := ![y 0, y 1, D (y 0), D (y 1)]
    let g4 : Fin 4 → StrongDual ℂ X := ![(h 0).comp D, (h 1).comp D, h 0, h 1]
    have hfactor : A * D + D * A = (embedVec e4).comp (projVec g4) := by
      ext w; rw [hA_eq]
      simp only [add_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, map_add,
        ContinuousLinearMap.smulRight_apply, map_smul, embedVec_apply, projVec_apply,
        Fin.sum_univ_four, e4, g4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three]
      abel
    let eqv4 : Fin 4 ≃ Fin 2 ⊕ Fin 2 :=
      { toFun := ![Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]
        invFun := Sum.elim ![0, 1] ![2, 3]
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun s ↦ by rcases s with i | i <;> fin_cases i <;> rfl }
    let N4 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.submatrix (Matrix.fromBlocks M K 0 M) eqv4 eqv4
    have hcomp : (projVec g4).comp (embedVec e4) = matrixAlgEquivCLM 4 N4 := by
      ext c i
      rw [ContinuousLinearMap.comp_apply, projVec_apply, embedVec_apply, matrixAlgEquivCLM_apply,
        Matrix.mulVec, dotProduct]
      fin_cases i <;> simp [e4, g4, N4, eqv4, M, K, hhy, Fin.sum_univ_four, mul_comm]
    refine ⟨M, fun z hz ↦ ?_⟩
    rw [hfactor, spectrum_embedVec_comp e4 (projVec g4) hcomp hz,
      mem_spectrum_matrix_iff_det_eq_zero]
    have hsub : z • (1 : Matrix (Fin 4) (Fin 4) ℂ) - N4 =
        Matrix.submatrix (Matrix.fromBlocks (z • 1 - M) (-K) 0 (z • 1 - M)) eqv4 eqv4 := by
      ext i j
      change (z • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
          Matrix.submatrix (Matrix.fromBlocks M K 0 M) eqv4 eqv4) i j =
        Matrix.submatrix (Matrix.fromBlocks (z • 1 - M) (-K) 0 (z • 1 - M)) eqv4 eqv4 i j
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Matrix.submatrix_apply, Matrix.submatrix_apply]
      fin_cases i <;> fin_cases j <;> simp [eqv4]
    rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, mul_eq_zero, or_self]

end RankTwoNormalForm

end Papers.arxiv_1402_0946
