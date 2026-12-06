module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lamei Yuan, "Hom Gel'fand-Dorfman
   bialgebras and Hom-Lie conformal algebras", arXiv:1401.3610 (v1),
   https://arxiv.org/abs/1401.3610, DOI: https://doi.org/10.1063/1.4870870. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_1401_3610.Defs

/-!
# Lie Conformal Algebras and Hom-Lie Conformal Algebras

Formalizes the polynomial module calculus `M[λ]` and `M[λ, μ]`, Lie conformal algebras, Hom-Lie
conformal algebras, degree bounds, specialization to `α = id` and `α = 0`, and right conformal
sesquilinearity from Section 2 (Definition 2.5) and Section 4 (Definition 4.1; Remarks 4.2, 4.3)
of Lamei Yuan, *Hom Gel'fand-Dorfman bialgebras and Hom-Lie conformal algebras*
(`arXiv:1401.3610v1`).

## Main declarations

- `Papers.«arxiv-1401.3610».mulLambda`,
  `Papers.«arxiv-1401.3610».mapCoeff`,
  `Papers.«arxiv-1401.3610».lambdaAddPartial`,
  `Papers.«arxiv-1401.3610».negLambdaSubPartial`,
  `Papers.«arxiv-1401.3610».flipBiPoly`,
  `Papers.«arxiv-1401.3610».substLambdaAddMu`,
  `Papers.«arxiv-1401.3610».homJacobiTerm1`,
  `Papers.«arxiv-1401.3610».homJacobiTerm2`,
  `Papers.«arxiv-1401.3610».homJacobiTerm3`.
- `Papers.«arxiv-1401.3610».LieConformalAlgebra`,
  `Papers.«arxiv-1401.3610».LieConformalAlgebra.IsDegreeLe`,
  `Papers.«arxiv-1401.3610».LieConformalAlgebra.bracket_eq_zero_of_isDegreeLe`.
- `Papers.«arxiv-1401.3610».HomLieConformalAlgebra`,
  `Papers.«arxiv-1401.3610».HomLieConformalAlgebra.IsDegreeLe`,
  `Papers.«arxiv-1401.3610».HomLieConformalAlgebra.bracket_eq_zero_of_isDegreeLe`,
  `Papers.«arxiv-1401.3610».HomLieConformalAlgebra.isDegreeLe_two_iff`,
  `Papers.«arxiv-1401.3610».HomLieConformalAlgebra.ofLieConformalAlgebra`,
  `Papers.«arxiv-1401.3610».HomLieConformalAlgebra.toLieConformalAlgebra`,
  `Papers.«arxiv-1401.3610».HomLieConformalAlgebra.trivialOfZeroAlpha`,
  `Papers.«arxiv-1401.3610».HomLieConformalAlgebra.bracket_partial_right`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1401.3610v1`):
- Sec. 2, Def. 2.5 (`\label{definition}`, `\label{L1}`, `\label{L2}`, `\label{L3}`):
  `LieConformalAlgebra`, `LieConformalAlgebra.IsDegreeLe`.
- Sec. 4, Def. 4.1 (`\label{HLCF}`, `\label{HL1}`, `\label{HL2}`, `\label{HL3}`,
  `\label{quadratic}`): `HomLieConformalAlgebra`, `HomLieConformalAlgebra.IsDegreeLe`,
  `HomLieConformalAlgebra.isDegreeLe_two_iff`.
- Sec. 4, Rem. 4.2: `HomLieConformalAlgebra.ofLieConformalAlgebra`,
  `HomLieConformalAlgebra.toLieConformalAlgebra`, `HomLieConformalAlgebra.trivialOfZeroAlpha`.
- Sec. 4, Rem. 4.3 (`\label{HL4}`): `HomLieConformalAlgebra.bracket_partial_right`.
-/

@[expose] public section

namespace Papers.arxiv_1401_3610

open Finsupp Finset

/-! ### 1. Polynomial Spaces `M[λ]` and `M[λ, μ]` over an `R[∂]`-Module -/

section PolyModule

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Multiplication by the formal variable `λ` on `ℕ →₀ M` (representing `R[λ] ⊗[R] M`), sending
`∑ c_n λ^n` to `∑ c_n λ^{n+1}`. -/
noncomputable def mulLambda : (ℕ →₀ M) →ₗ[R] (ℕ →₀ M) where
  toFun p := p.mapDomain (· + 1)
  map_add' _ _ := Finsupp.mapDomain_add
  map_smul' r p := Finsupp.mapDomain_smul r p

@[simp]
theorem mulLambda_single (n : ℕ) (m : M) :
    mulLambda (R := R) (Finsupp.single n m) = Finsupp.single (n + 1) m :=
  Finsupp.mapDomain_single

theorem mulLambda_apply_zero (p : ℕ →₀ M) : mulLambda (R := R) p 0 = 0 :=
  Finsupp.mapDomain_of_notMem_range (f := (· + 1)) (x := p) (a := 0) (by simp)

theorem mulLambda_apply_succ (p : ℕ →₀ M) (n : ℕ) : mulLambda (R := R) p (n + 1) = p n := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
  | single k m => simp [Finsupp.single_apply]

theorem mulLambda_pow_single (k n : ℕ) (m : M) :
    ((mulLambda (R := R) : Module.End R (ℕ →₀ M)) ^ k) (Finsupp.single n m) =
      Finsupp.single (n + k) m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, mulLambda_single, ← Nat.add_assoc]

/-- Coefficientwise application of an `R`-linear map `f : M →ₗ[R] N` to `ℕ →₀ M`. -/
noncomputable def mapCoeff (f : M →ₗ[R] N) : (ℕ →₀ M) →ₗ[R] (ℕ →₀ N) :=
  Finsupp.mapRange.linearMap f

@[simp]
theorem mapCoeff_apply (f : M →ₗ[R] N) (p : ℕ →₀ M) (n : ℕ) :
    mapCoeff f p n = f (p n) := rfl

@[simp]
theorem mapCoeff_single (f : M →ₗ[R] N) (n : ℕ) (m : M) :
    mapCoeff f (Finsupp.single n m) = Finsupp.single n (f m) := by
  ext k
  simp [mapCoeff, Finsupp.single_apply]

theorem mapCoeff_comm_mulLambda (f : M →ₗ[R] M) :
    (mapCoeff f).comp (mulLambda (R := R)) = (mulLambda (R := R)).comp (mapCoeff f) := by
  ext n m
  simp

theorem mapCoeff_pow_single (f : M →ₗ[R] M) (k n : ℕ) (m : M) :
    ((mapCoeff f : Module.End R (ℕ →₀ M)) ^ k) (Finsupp.single n m) =
      Finsupp.single n ((f ^ k) m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, mapCoeff_single, pow_succ', mul_apply_eq_comp]

/-- The operator `λ + ∂` acting on `ℕ →₀ M`. -/
noncomputable def lambdaAddPartial (dOp : M →ₗ[R] M) : Module.End R (ℕ →₀ M) :=
  mulLambda (R := R) + mapCoeff dOp

theorem lambdaAddPartial_def (dOp : M →ₗ[R] M) :
    lambdaAddPartial (R := R) dOp = mulLambda (R := R) + mapCoeff dOp := rfl

@[simp]
theorem lambdaAddPartial_apply (dOp : M →ₗ[R] M) (p : ℕ →₀ M) :
    lambdaAddPartial dOp p = mulLambda (R := R) p + mapCoeff dOp p := rfl

theorem mulLambda_comm_mapCoeff (dOp : M →ₗ[R] M) :
    Commute (mulLambda (R := R) : Module.End R (ℕ →₀ M)) (mapCoeff dOp) := by
  rw [Commute, SemiconjBy]
  exact (mapCoeff_comm_mulLambda dOp).symm

/-- Substitution `λ ↦ -λ - ∂` on `ℕ →₀ M`, sending `∑ c_n λ^n` to `∑ (-1)^n (λ + ∂)^n c_n`. -/
noncomputable def negLambdaSubPartial (dOp : M →ₗ[R] M) : (ℕ →₀ M) →ₗ[R] (ℕ →₀ M) :=
  Finsupp.lsum R fun n ↦
    ((-1 : R) ^ n) • (((lambdaAddPartial dOp) ^ n) ∘ₗ Finsupp.lsingle 0)

theorem negLambdaSubPartial_def (dOp : M →ₗ[R] M) :
    negLambdaSubPartial dOp =
      Finsupp.lsum R fun n ↦ ((-1 : R) ^ n) • (((lambdaAddPartial dOp) ^ n) ∘ₗ Finsupp.lsingle 0) :=
  rfl

@[simp]
theorem negLambdaSubPartial_single (dOp : M →ₗ[R] M) (n : ℕ) (m : M) :
    negLambdaSubPartial dOp (Finsupp.single n m) =
      ((-1 : R) ^ n) • ((lambdaAddPartial dOp) ^ n) (Finsupp.single 0 m) := by
  simp [negLambdaSubPartial]

theorem negLambdaSubPartial_single_zero (dOp : M →ₗ[R] M) (m : M) :
    negLambdaSubPartial dOp (Finsupp.single 0 m) = Finsupp.single 0 m := by
  simp

theorem negLambdaSubPartial_mulLambda (dOp : M →ₗ[R] M) (p : ℕ →₀ M) :
    negLambdaSubPartial dOp (mulLambda (R := R) p) =
      -lambdaAddPartial dOp (negLambdaSubPartial dOp p) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]; abel
  | single n m =>
    rw [mulLambda_single, negLambdaSubPartial_single, negLambdaSubPartial_single,
      pow_succ', neg_one_mul, pow_succ', mul_apply_eq_comp, map_smul, neg_smul]

theorem negLambdaSubPartial_mapCoeff_partial (dOp : M →ₗ[R] M) (p : ℕ →₀ M) :
    negLambdaSubPartial dOp (mapCoeff dOp p) = mapCoeff dOp (negLambdaSubPartial dOp p) := by
  have hcomm : Commute (mapCoeff dOp : Module.End R (ℕ →₀ M)) (lambdaAddPartial dOp) :=
    (mulLambda_comm_mapCoeff dOp).symm.add_right (Commute.refl _)
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
  | single n m =>
    rw [mapCoeff_single, negLambdaSubPartial_single, negLambdaSubPartial_single, map_smul]
    congr 1
    have hpow := (hcomm.pow_right n).eq
    have h0 : mapCoeff dOp (Finsupp.single 0 m) = Finsupp.single 0 (dOp m) :=
      mapCoeff_single dOp 0 m
    calc
      ((lambdaAddPartial dOp) ^ n) (Finsupp.single 0 (dOp m)) =
        (((lambdaAddPartial dOp) ^ n) * mapCoeff dOp) (Finsupp.single 0 m) := by
          rw [mul_apply_eq_comp, h0]
      _ = (mapCoeff dOp * ((lambdaAddPartial dOp) ^ n)) (Finsupp.single 0 m) := by
          rw [hpow]
      _ = mapCoeff dOp (((lambdaAddPartial dOp) ^ n) (Finsupp.single 0 m)) := rfl

theorem negLambdaSubPartial_add_partial (dOp : M →ₗ[R] M) (p : ℕ →₀ M) :
    negLambdaSubPartial dOp (lambdaAddPartial dOp p) =
      -mulLambda (R := R) (negLambdaSubPartial dOp p) := by
  simp only [lambdaAddPartial_apply, map_add, negLambdaSubPartial_mulLambda,
    negLambdaSubPartial_mapCoeff_partial]
  abel

/-- Substituting `λ ↦ -λ - ∂` twice recovers the original polynomial `p(λ)`. -/
theorem negLambdaSubPartial_involutive (dOp : M →ₗ[R] M) (p : ℕ →₀ M) :
    negLambdaSubPartial dOp (negLambdaSubPartial dOp p) = p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
  | single n m =>
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← mulLambda_single (R := R), negLambdaSubPartial_mulLambda, map_neg,
        negLambdaSubPartial_add_partial, ih, neg_neg]

/-- Swap the two formal polynomial variables `(λ, μ) ↦ (μ, λ)` on `ℕ →₀ (ℕ →₀ M)`. -/
noncomputable def flipBiPoly : (ℕ →₀ (ℕ →₀ M)) →ₗ[R] (ℕ →₀ (ℕ →₀ M)) :=
  Finsupp.lsum R fun i ↦
    Finsupp.lsum R fun j ↦
      (Finsupp.lsingle j) ∘ₗ (Finsupp.lsingle i)

theorem flipBiPoly_def :
    (flipBiPoly (R := R) : (ℕ →₀ (ℕ →₀ M)) →ₗ[R] (ℕ →₀ (ℕ →₀ M))) =
      Finsupp.lsum R fun i ↦ Finsupp.lsum R fun j ↦ (Finsupp.lsingle j) ∘ₗ (Finsupp.lsingle i) :=
  rfl

@[simp]
theorem flipBiPoly_single_single (i j : ℕ) (m : M) :
    flipBiPoly (R := R) (Finsupp.single i (Finsupp.single j m)) =
      Finsupp.single j (Finsupp.single i m) := by
  rw [flipBiPoly, Finsupp.lsum_single, Finsupp.lsum_single]
  rfl

/-- Coefficientwise evaluation of `flipBiPoly`: `(flipBiPoly p) n m = p m n`. -/
theorem flipBiPoly_apply (p : ℕ →₀ (ℕ →₀ M)) (n m : ℕ) :
    flipBiPoly (R := R) p n m = p m n := by
  induction p using Finsupp.induction_linear with
  | zero => simp [flipBiPoly_def]
  | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
  | single i q =>
    induction q using Finsupp.induction_linear with
    | zero => simp [flipBiPoly_def]
    | add q₁ q₂ hq₁ hq₂ => simp [Finsupp.single_add, hq₁, hq₂]
    | single j v =>
      simp only [flipBiPoly_single_single, Finsupp.single_apply]
      by_cases hj : j = n <;> by_cases hi : i = m <;> simp [hj, hi]

/-- Substitute `ν ↦ λ + μ` into `∑_{i, k} g_{i, k} λ^i ν^k ∈ (ℕ →₀ (ℕ →₀ M))`, yielding
`∑_{i, k} ∑_{r ≤ k} C(k, r) g_{i, k} λ^{i + r} μ^{k - r}`. -/
noncomputable def substLambdaAddMu : (ℕ →₀ (ℕ →₀ M)) →ₗ[R] (ℕ →₀ (ℕ →₀ M)) :=
  Finsupp.lsum R fun i ↦
    Finsupp.lsum R fun k ↦
      ∑ r ∈ Finset.range (k + 1),
        (Nat.choose k r : R) • ((Finsupp.lsingle (k - r)) ∘ₗ (Finsupp.lsingle (i + r)))

@[simp]
theorem substLambdaAddMu_single_single (i k : ℕ) (m : M) :
    substLambdaAddMu (R := R) (Finsupp.single i (Finsupp.single k m)) =
      ∑ r ∈ Finset.range (k + 1),
        (Nat.choose k r : R) • Finsupp.single (k - r) (Finsupp.single (i + r) m) := by
  rw [substLambdaAddMu, Finsupp.lsum_single, Finsupp.lsum_single]
  simp

private lemma finsupp_sum_apply_at {α N' : Type*} [AddCommMonoid N']
    (s : Finset ℕ) (g : ℕ → α →₀ N') (x : α) :
    (∑ r ∈ s, g r) x = ∑ r ∈ s, g r x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ _ => simp

/-- Coefficientwise evaluation of `substLambdaAddMu`: the `(n, m)`-coefficient (of `λ^m μ^n`)
equals `∑_{i ≤ m} C(m + n - i, n) • p i (m + n - i)`. -/
theorem substLambdaAddMu_apply (p : ℕ →₀ (ℕ →₀ M)) (n m : ℕ) :
    substLambdaAddMu (R := R) p n m =
      ∑ i ∈ Finset.range (m + 1),
        (Nat.choose (m + n - i) n : R) • p i (m + n - i) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [map_add, Finsupp.add_apply, hp₁, hp₂, smul_add, Finset.sum_add_distrib]
  | single a₀ q =>
    induction q using Finsupp.induction_linear with
    | zero => simp
    | add q₁ q₂ hq₁ hq₂ =>
      simp only [Finsupp.single_add, map_add, Finsupp.add_apply, hq₁, hq₂, smul_add,
        Finset.sum_add_distrib]
    | single b₀ v =>
      rw [substLambdaAddMu_single_single, finsupp_sum_apply_at]
      simp only [Finsupp.smul_apply, Finsupp.single_apply]
      rw [finsupp_sum_apply_at]
      simp only [Finsupp.smul_apply]
      by_cases hcond : a₀ ≤ m ∧ a₀ + b₀ = m + n
      · rcases hcond with ⟨ham, hsum⟩
        have hr_le : m - a₀ ≤ b₀ := by omega
        have hlhs : (∑ r ∈ Finset.range (b₀ + 1),
            (Nat.choose b₀ r : R) •
              (if b₀ - r = n then Finsupp.single (a₀ + r) v else 0) m) =
            (Nat.choose b₀ (m - a₀) : R) • v := by
          rw [Finset.sum_eq_single (m - a₀)]
          · have h1 : b₀ - (m - a₀) = n := by omega
            have h2 : a₀ + (m - a₀) = m := by omega
            simp [h1, h2]
          · intro r _ hr
            by_cases h1 : b₀ - r = n
            · have h2 : a₀ + r ≠ m := by omega
              simp [h1, h2]
            · simp [h1]
          · intro hnot
            exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr_le)) hnot
        have hrhs : (∑ i ∈ Finset.range (m + 1),
            (Nat.choose (m + n - i) n : R) •
              (if a₀ = i then Finsupp.single b₀ v else 0) (m + n - i)) =
            (Nat.choose b₀ (m - a₀) : R) • v := by
          rw [Finset.sum_eq_single a₀]
          · have hb : m + n - a₀ = b₀ := by omega
            have hn : n = b₀ - (m - a₀) := by omega
            rw [hb]
            simp only [↓reduceIte, Finsupp.single_eq_same]
            rw [hn, Nat.choose_symm hr_le]
          · intro i _ hia
            have hne : a₀ ≠ i := Ne.symm hia
            simp [hne]
          · intro hnot
            exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le ham)) hnot
        rw [hlhs, hrhs]
      · have hlhs : (∑ r ∈ Finset.range (b₀ + 1),
            (Nat.choose b₀ r : R) •
              (if b₀ - r = n then Finsupp.single (a₀ + r) v else 0) m) = 0 := by
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          have hrb : r ≤ b₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          by_cases h1 : b₀ - r = n
          · have h2 : a₀ + r ≠ m := by omega
            simp [h1, h2]
          · simp [h1]
        have hrhs : (∑ i ∈ Finset.range (m + 1),
            (Nat.choose (m + n - i) n : R) •
              (if a₀ = i then Finsupp.single b₀ v else 0) (m + n - i)) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          by_cases h1 : a₀ = i
          · have h2 : b₀ ≠ m + n - i := by omega
            simp [h1, h2]
          · simp [h1]
        rw [hlhs, hrhs]

/-- First term `[α(a)_λ [b_μ c]]` of the conformal Hom-Jacobi identity in `M[λ, μ]`. -/
noncomputable def homJacobiTerm1 (br : M →ₗ[R] M →ₗ[R] (ℕ →₀ M)) (α : M →ₗ[R] M) (a b c : M) :
    ℕ →₀ (ℕ →₀ M) :=
  mapCoeff (br (α a)) (br b c)

theorem homJacobiTerm1_def (br : M →ₗ[R] M →ₗ[R] (ℕ →₀ M)) (α : M →ₗ[R] M) (a b c : M) :
    homJacobiTerm1 br α a b c = mapCoeff (br (α a)) (br b c) := rfl

/-- Second term `[[a_λ b]_{λ+μ} α(c)]` of the conformal Hom-Jacobi identity in `M[λ, μ]`. -/
noncomputable def homJacobiTerm2 (br : M →ₗ[R] M →ₗ[R] (ℕ →₀ M)) (α : M →ₗ[R] M) (a b c : M) :
    ℕ →₀ (ℕ →₀ M) :=
  substLambdaAddMu (R := R) (mapCoeff (br.flip (α c)) (br a b))

theorem homJacobiTerm2_def (br : M →ₗ[R] M →ₗ[R] (ℕ →₀ M)) (α : M →ₗ[R] M) (a b c : M) :
    homJacobiTerm2 br α a b c = substLambdaAddMu (R := R) (mapCoeff (br.flip (α c)) (br a b)) := rfl

/-- Third term `[α(b)_μ [a_λ c]]` of the conformal Hom-Jacobi identity in `M[λ, μ]`. -/
noncomputable def homJacobiTerm3 (br : M →ₗ[R] M →ₗ[R] (ℕ →₀ M)) (α : M →ₗ[R] M) (a b c : M) :
    ℕ →₀ (ℕ →₀ M) :=
  flipBiPoly (R := R) (mapCoeff (br (α b)) (br a c))

theorem homJacobiTerm3_def (br : M →ₗ[R] M →ₗ[R] (ℕ →₀ M)) (α : M →ₗ[R] M) (a b c : M) :
    homJacobiTerm3 br α a b c = flipBiPoly (R := R) (mapCoeff (br (α b)) (br a c)) := rfl

end PolyModule

/-! ### 2. Lie Conformal Algebras and Hom-Lie Conformal Algebras -/

/-- A *Lie conformal algebra* over a commutative ring `R` consists of an `R`-module `M` equipped
with a translation endomorphism `∂` and a `λ`-bracket `[·_λ·] : M →ₗ[R] M →ₗ[R] (ℕ →₀ M)`
satisfying conformal sesquilinearity, skew-symmetry, and the conformal Jacobi identity. -/
@[ext]
structure LieConformalAlgebra (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] where
  /-- Translation operator `∂`. -/
  partialOp : M →ₗ[R] M
  /-- `λ`-bracket `[a_λ b]`. -/
  bracket : M →ₗ[R] M →ₗ[R] (ℕ →₀ M)
  /-- Conformal sesquilinearity: `[∂a_λ b] = -λ [a_λ b]`. -/
  partial_bracket (a b : M) : bracket (partialOp a) b = -mulLambda (R := R) (bracket a b)
  /-- Conformal skew-symmetry: `[a_λ b] = -[b_{-λ - ∂} a]`. -/
  skew (a b : M) : bracket a b = -negLambdaSubPartial partialOp (bracket b a)
  /-- Conformal Jacobi identity: `[a_λ [b_μ c]] = [[a_λ b]_{λ+μ} c] + [b_μ [a_λ c]]`. -/
  jacobi (a b c : M) :
    homJacobiTerm1 bracket LinearMap.id a b c =
      homJacobiTerm2 bracket LinearMap.id a b c + homJacobiTerm3 bracket LinearMap.id a b c

/-- A Lie conformal algebra has *degree `≤ m`* if every `[a_λ b]` is a sum `∑_{j ≥ 0, i + j < m}
∂^i w_{i, j} λ^j`. -/
def LieConformalAlgebra.IsDegreeLe {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (L : LieConformalAlgebra R M) (m : ℕ) : Prop :=
  ∀ a b : M, ∀ j : ℕ, ∃ w : Fin (m - j) → M,
    L.bracket a b j = ∑ i : Fin (m - j), (L.partialOp ^ (i : ℕ)) (w i)

/-- A *Hom-Lie conformal algebra* over a commutative ring `R` consists of an `R`-module `M`
equipped with a translation endomorphism `∂`, a twisting linear map `α` commuting with `∂`, and a
`λ`-bracket `[·_λ·]` satisfying conformal sesquilinearity, skew-symmetry, and the conformal
Hom-Jacobi identity. -/
@[ext]
structure HomLieConformalAlgebra (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] where
  /-- Translation operator `∂`. -/
  partialOp : M →ₗ[R] M
  /-- Twisting linear endomorphism `α`. -/
  α : M →ₗ[R] M
  /-- `λ`-bracket `[a_λ b]`. -/
  bracket : M →ₗ[R] M →ₗ[R] (ℕ →₀ M)
  /-- Compatibility `α ∘ ∂ = ∂ ∘ α`. -/
  alpha_comm_partial : α.comp partialOp = partialOp.comp α
  /-- Conformal sesquilinearity: `[∂a_λ b] = -λ [a_λ b]`. -/
  partial_bracket (a b : M) : bracket (partialOp a) b = -mulLambda (R := R) (bracket a b)
  /-- Conformal skew-symmetry: `[a_λ b] = -[b_{-λ - ∂} a]`. -/
  skew (a b : M) : bracket a b = -negLambdaSubPartial partialOp (bracket b a)
  /-- Conformal Hom-Jacobi identity:
  `[α(a)_λ [b_μ c]] = [[a_λ b]_{λ+μ} α(c)] + [α(b)_μ [a_λ c]]`. -/
  hom_jacobi (a b c : M) :
    homJacobiTerm1 bracket α a b c =
      homJacobiTerm2 bracket α a b c + homJacobiTerm3 bracket α a b c

namespace HomLieConformalAlgebra

section Basic

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A Hom-Lie conformal algebra has *degree `≤ m`* if every `[a_λ b]` is a sum
`∑_{j ≥ 0, i + j < m} ∂^i w_{i, j} λ^j`. -/
def IsDegreeLe (H : HomLieConformalAlgebra R M) (m : ℕ) : Prop :=
  ∀ a b : M, ∀ j : ℕ, ∃ w : Fin (m - j) → M,
    H.bracket a b j = ∑ i : Fin (m - j), (H.partialOp ^ (i : ℕ)) (w i)

/-- **Quadratic form characterization (degree 2)**: `H.IsDegreeLe 2` holds iff every `[a_λ b]`
has the form `c₀₀ + ∂c₁₀ + λc₀₁`. -/
theorem isDegreeLe_two_iff (H : HomLieConformalAlgebra R M) :
    H.IsDegreeLe 2 ↔
      ∀ a b : M, ∃ c₀₀ c₁₀ c₀₁ : M,
        H.bracket a b = Finsupp.single 0 (c₀₀ + H.partialOp c₁₀) + Finsupp.single 1 c₀₁ := by
  refine ⟨fun h a b ↦ ?_, fun h a b j ↦ ?_⟩
  · obtain ⟨w₀, hw₀⟩ := h a b 0
    obtain ⟨w₁, hw₁⟩ := h a b 1
    refine ⟨w₀ ⟨0, by omega⟩, w₀ ⟨1, by omega⟩, w₁ ⟨0, by omega⟩, ?_⟩
    ext j
    rcases j with _ | _ | j
    · change H.bracket a b 0 = ((Finsupp.single 0 (w₀ 0 + H.partialOp (w₀ 1)) +
        Finsupp.single 1 (w₁ 0) : ℕ →₀ M)) 0
      rw [hw₀]
      simp [Fin.sum_univ_two, Finsupp.coe_add]
    · change H.bracket a b 1 = ((Finsupp.single 0 (w₀ 0 + H.partialOp (w₀ 1)) +
        Finsupp.single 1 (w₁ 0) : ℕ →₀ M)) 1
      rw [hw₁]
      simp [Finsupp.coe_add]
    · obtain ⟨w₂, hw₂⟩ := h a b (j + 2)
      have hsub : 2 - (j + 2) = 0 := by omega
      change H.bracket a b (j + 2) = ((Finsupp.single 0 (w₀ 0 + H.partialOp (w₀ 1)) +
        Finsupp.single 1 (w₁ 0) : ℕ →₀ M)) (j + 2)
      rw [hw₂]
      simp [hsub, Finsupp.coe_add]
  · obtain ⟨c₀₀, c₁₀, c₀₁, hab⟩ := h a b
    rcases j with _ | _ | j
    · refine ⟨![c₀₀, c₁₀], ?_⟩
      have hw₀ : H.bracket a b 0 = c₀₀ + H.partialOp c₁₀ := by simp [hab]
      simp [hw₀, Fin.sum_univ_two]
    · refine ⟨![c₀₁], ?_⟩
      have hw₁ : H.bracket a b 1 = c₀₁ := by simp [hab]
      simp [hw₁]
    · refine ⟨fun i ↦ Fin.elim0 (by simpa using i), ?_⟩
      have hwj : H.bracket a b (j + 2) = 0 := by simp [hab]
      simp [hwj]

/-- **Remark 4.2(1)**: Every `LieConformalAlgebra` is a `HomLieConformalAlgebra` with `α = id`. -/
def ofLieConformalAlgebra (L : LieConformalAlgebra R M) : HomLieConformalAlgebra R M where
  partialOp := L.partialOp
  α := LinearMap.id
  bracket := L.bracket
  alpha_comm_partial := rfl
  partial_bracket := L.partial_bracket
  skew := L.skew
  hom_jacobi := L.jacobi

/-- **Remark 4.2(1) converse**: When `H.α = LinearMap.id`, `H` reduces to a
`LieConformalAlgebra`. -/
def toLieConformalAlgebra (H : HomLieConformalAlgebra R M) (hα : H.α = LinearMap.id) :
    LieConformalAlgebra R M where
  partialOp := H.partialOp
  bracket := H.bracket
  partial_bracket := H.partial_bracket
  skew := H.skew
  jacobi a b c := by simpa [hα] using H.hom_jacobi a b c

/-- **Remark 4.2(2)**: Every `LieConformalAlgebra` yields a trivial `HomLieConformalAlgebra` with
`α = 0`. -/
def trivialOfZeroAlpha (L : LieConformalAlgebra R M) : HomLieConformalAlgebra R M where
  partialOp := L.partialOp
  α := 0
  bracket := L.bracket
  alpha_comm_partial := by ext; simp
  partial_bracket := L.partial_bracket
  skew := L.skew
  hom_jacobi a b c := by
    have hz (f : M →ₗ[R] (ℕ →₀ M)) (hf : f = 0) (p : ℕ →₀ M) : mapCoeff f p = 0 := by
      subst hf; ext n; simp
    rw [homJacobiTerm1, homJacobiTerm2, homJacobiTerm3,
      hz _ (by simp), hz _ (by ext u; simp), hz _ (by simp), map_zero, map_zero, add_zero]

/-- **Collapse of the all-elements degree bound**: By conformal sesquilinearity
`[(∂^m a)_λ b] = (-λ)^m [a_λ b]`, imposing `IsDegreeLe H m` on all pairs `a, b ∈ M` forces
`H.bracket a b = 0` for every `a, b : M`. -/
theorem bracket_eq_zero_of_isDegreeLe (H : HomLieConformalAlgebra R M) {m : ℕ}
    (hdeg : H.IsDegreeLe m) (a b : M) : H.bracket a b = 0 := by
  have hshift : ∀ (k : ℕ) (x : M) (j : ℕ),
      H.bracket ((H.partialOp ^ k) x) b (j + k) = ((-1 : R) ^ k) • H.bracket x b j := by
    intro k
    induction k with
    | zero => intro x j; simp
    | succ k ihk =>
      intro x j
      rw [pow_succ', mul_apply_eq_comp, H.partial_bracket, Finsupp.neg_apply,
        ← Nat.add_assoc, mulLambda_apply_succ, ihk, pow_succ', neg_one_mul, neg_smul]
  ext j
  have h0 : H.bracket ((H.partialOp ^ m) a) b (j + m) = 0 := by
    rcases hdeg ((H.partialOp ^ m) a) b (j + m) with ⟨w, hw⟩
    have hsub : m - (j + m) = 0 := by omega
    rw [hw]
    simp [hsub]
  rw [hshift m a j] at h0
  have hmul := congrArg (fun x : M ↦ ((-1 : R) ^ m) • x) h0
  rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul, smul_zero] at hmul
  exact hmul

/-- **Remark 4.3 (`\label{HL4}`)**: Right conformal sesquilinearity
`[a_λ ∂b] = (∂ + λ)[a_λ b]`. -/
theorem bracket_partial_right (H : HomLieConformalAlgebra R M) (a b : M) :
    H.bracket a (H.partialOp b) = lambdaAddPartial H.partialOp (H.bracket a b) := by
  have h1 : H.bracket a (H.partialOp b) =
      -negLambdaSubPartial H.partialOp (H.bracket (H.partialOp b) a) := H.skew a (H.partialOp b)
  have h2 : H.bracket b a = -negLambdaSubPartial H.partialOp (H.bracket a b) := H.skew b a
  rw [h1, H.partial_bracket, map_neg, negLambdaSubPartial_mulLambda, neg_neg, h2, map_neg,
    negLambdaSubPartial_involutive, map_neg, neg_neg]

end Basic

end HomLieConformalAlgebra

/-- **Collapse of the all-elements degree bound for Lie conformal algebras**: imposing
`LieConformalAlgebra.IsDegreeLe L m` on all pairs `a, b ∈ M` forces `L.bracket a b = 0`. -/
theorem LieConformalAlgebra.bracket_eq_zero_of_isDegreeLe {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (L : LieConformalAlgebra R M) {m : ℕ}
    (hdeg : L.IsDegreeLe m) (a b : M) : L.bracket a b = 0 :=
  (HomLieConformalAlgebra.ofLieConformalAlgebra L).bracket_eq_zero_of_isDegreeLe hdeg a b

end Papers.arxiv_1401_3610
