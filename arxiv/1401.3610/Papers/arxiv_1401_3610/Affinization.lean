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

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Papers.arxiv_1401_3610.Defs

/-!
# Affinization of Hom Gel'fand–Dorfman Bialgebras

Formalizes the affinization construction `ℒ(𝒜) = 𝒜 ⊗_R R[t, t⁻¹]` and Theorem 5.1 from Section 5
of Lamei Yuan, *Hom Gel'fand-Dorfman bialgebras and Hom-Lie conformal algebras*
(`arXiv:1401.3610v1`), showing that `(ℒ(𝒜), [-, -], φ)` is a Hom-Lie algebra if and only if
`(𝒜, [·, ·], ∘, α)` is a Hom Gel'fand–Dorfman bialgebra.

## Main declarations

- `Papers.«arxiv-1401.3610».affTensorEquiv`: canonical `R`-linear equivalence
  `(A ⊗[R] LaurentPolynomial R) ≃ₗ[R] (ℤ →₀ A)` identifying `u ⊗ₜ T m` with `Finsupp.single m u`.
- `Papers.«arxiv-1401.3610».affBracketFinsupp`,
  `Papers.«arxiv-1401.3610».affBracket`: affinization bracket (`\eqref{aff}`).
- `Papers.«arxiv-1401.3610».affAlphaFinsupp`,
  `Papers.«arxiv-1401.3610».affAlpha`: affinization twisting map (`\eqref{map}`).
- `Papers.«arxiv-1401.3610».affDelta1`,
  `Papers.«arxiv-1401.3610».affDelta2`,
  `Papers.«arxiv-1401.3610».affDelta3`: cyclic Hom-Jacobi decomposition terms
  (`\eqref{de1}`–`\eqref{de3}`).
- `Papers.«arxiv-1401.3610».HomGelfandDorfmanBialgebra.toAffHomLieAlgebra`,
  `Papers.«arxiv-1401.3610».homGelfandDorfmanBialgebraOfAff`,
  `Papers.«arxiv-1401.3610».isHomLieAlgebra_aff_iff_isHomGD`: Theorem 5.1 (`\label{h-h}`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:1401.3610v1`):
- Sec. 5, `\eqref{aff}`: `affBracketFinsupp`, `affBracket`.
- Sec. 5, `\eqref{map}`: `affAlphaFinsupp`, `affAlpha`.
- Sec. 5, `\eqref{jj}`–`\eqref{de3}`: `affDelta1`, `affDelta2`, `affDelta3`,
  `affBracket_hom_jacobi_tmul`.
- Sec. 5, Thm. 5.1 (`\label{h-h}`): `HomGelfandDorfmanBialgebra.toAffHomLieAlgebra`,
  `homGelfandDorfmanBialgebraOfAff`, `isHomLieAlgebra_aff_iff_isHomGD`.
-/

@[expose] public section

namespace Papers.arxiv_1401_3610

open Finsupp
open scoped TensorProduct

/-! ### 1. Tensor Equivalence `A ⊗[R] LaurentPolynomial R ≃ₗ[R] (ℤ →₀ A)` -/

section Affinization

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

private lemma laurent_coeff_T (m : ℤ) :
    (LaurentPolynomial.T m : LaurentPolynomial R).coeff = Finsupp.single m (1 : R) :=
  rfl

/-- Canonical `R`-linear isomorphism `(A ⊗[R] LaurentPolynomial R) ≃ₗ[R] (ℤ →₀ A)` identifying
`u ⊗ₜ[R] LaurentPolynomial.T m` with `Finsupp.single m u`. -/
noncomputable def affTensorEquiv : (A ⊗[R] LaurentPolynomial R) ≃ₗ[R] (ℤ →₀ A) :=
  LinearEquiv.ofLinearMap
    ((TensorProduct.lift
      { toFun := fun u : A ↦
          { toFun := fun p : LaurentPolynomial R ↦
              p.coeff.sum fun m r ↦ Finsupp.single m (r • u)
            map_add' := fun p₁ p₂ ↦ by
              change (p₁.coeff + p₂.coeff).sum (fun m r ↦ Finsupp.single m (r • u)) =
                p₁.coeff.sum (fun m r ↦ Finsupp.single m (r • u)) +
                  p₂.coeff.sum (fun m r ↦ Finsupp.single m (r • u))
              rw [Finsupp.sum_add_index'] <;> simp [add_smul, Finsupp.single_add]
            map_smul' := fun c p ↦ by
              change (c • p.coeff).sum (fun m r ↦ Finsupp.single m (r • u)) =
                c • p.coeff.sum (fun m r ↦ Finsupp.single m (r • u))
              rw [Finsupp.sum_smul_index']
              · simp only [Finsupp.sum, Finset.smul_sum, Finsupp.smul_single]
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                rw [smul_eq_mul, mul_smul, smul_comm c (p.coeff m) u]
              · intro i
                simp }
        map_add' := fun u₁ u₂ ↦ LinearMap.ext fun p ↦ by
          change p.coeff.sum (fun m r ↦ Finsupp.single m (r • (u₁ + u₂))) =
            p.coeff.sum (fun m r ↦ Finsupp.single m (r • u₁)) +
              p.coeff.sum (fun m r ↦ Finsupp.single m (r • u₂))
          simp only [smul_add, Finsupp.single_add, Finsupp.sum_add]
        map_smul' := fun c u ↦ LinearMap.ext fun p ↦ by
          change p.coeff.sum (fun m r ↦ Finsupp.single m (r • (c • u))) =
            c • p.coeff.sum (fun m r ↦ Finsupp.single m (r • u))
          simp only [Finsupp.sum, Finset.smul_sum, Finsupp.smul_single]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [smul_comm c] }) : (A ⊗[R] LaurentPolynomial R) →ₗ[R] (ℤ →₀ A))
    (Finsupp.lsum R fun m ↦
      (TensorProduct.mk R A (LaurentPolynomial R)).flip (LaurentPolynomial.T m))
    (by
      apply Finsupp.lhom_ext'
      intro m
      refine LinearMap.ext fun u ↦ ?_
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lsum_single,
        LinearMap.flip_apply, TensorProduct.mk_apply, LinearMap.id_apply]
      rw [TensorProduct.lift.tmul]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [laurent_coeff_T, Finsupp.sum_single_index] <;> simp)
    (by
      apply TensorProduct.ext'
      intro u p
      induction p using LaurentPolynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ =>
        rw [TensorProduct.tmul_add, map_add, map_add, hp₁, hp₂]
      | C_mul_T m r =>
        rw [← LaurentPolynomial.smul_eq_C_mul, TensorProduct.tmul_smul, map_smul, map_smul]
        congr 1
        simp only [LinearMap.comp_apply, LinearMap.id_apply]
        rw [TensorProduct.lift.tmul]
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [laurent_coeff_T, Finsupp.sum_single_index] <;> simp)

@[simp]
theorem affTensorEquiv_tmul_T (u : A) (m : ℤ) :
    affTensorEquiv (u ⊗ₜ[R] LaurentPolynomial.T m) = Finsupp.single m u := by
  change (TensorProduct.lift _ : (A ⊗[R] LaurentPolynomial R) →ₗ[R] (ℤ →₀ A))
    (u ⊗ₜ[R] LaurentPolynomial.T m) = Finsupp.single m u
  rw [TensorProduct.lift.tmul]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [laurent_coeff_T, Finsupp.sum_single_index] <;> simp

@[simp]
theorem affTensorEquiv_symm_single (m : ℤ) (u : A) :
    affTensorEquiv.symm (Finsupp.single m u) = u ⊗ₜ[R] LaurentPolynomial.T m := by
  simp [affTensorEquiv]

/-! ### 2. Affinization Bracket `\eqref{aff}` and Twisting Map `\eqref{map}` -/

/-- The affinization bracket (`\eqref{aff}`) on `ℤ →₀ A`, sending `(single m u, single n v)` to
`single (m + n) [u, v] + m • single (m + n - 1) (u ∘ v) - n • single (m + n - 1) (v ∘ u)`. -/
noncomputable def affBracketFinsupp (br mul : A →ₗ[R] A →ₗ[R] A) :
    (ℤ →₀ A) →ₗ[R] (ℤ →₀ A) →ₗ[R] (ℤ →₀ A) :=
  Finsupp.lsum R fun m ↦
    { toFun := fun u ↦
        Finsupp.lsum R fun n ↦
          { toFun := fun v ↦
              Finsupp.single (m + n) (br u v) +
                (m : R) • Finsupp.single (m + n - 1) (mul u v) -
                (n : R) • Finsupp.single (m + n - 1) (mul v u)
            map_add' := fun v₁ v₂ ↦ by
              simp only [map_add, LinearMap.add_apply, Finsupp.single_add, smul_add]
              abel
            map_smul' := fun r v ↦ by
              simp only [RingHom.id_apply, map_smul, LinearMap.smul_apply, Finsupp.smul_single,
                smul_sub, smul_add]
              rw [smul_comm r (m : R), smul_comm r (n : R)] }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun q ↦ by
        induction q using Finsupp.induction_linear with
        | zero => simp
        | add q₁ q₂ hq₁ hq₂ =>
          simp only [LinearMap.add_apply, map_add] at hq₁ hq₂ ⊢
          rw [hq₁, hq₂]
        | single n v =>
          simp only [Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk, map_add,
            LinearMap.add_apply, Finsupp.single_add, smul_add]
          abel
      map_smul' := fun r u ↦ LinearMap.ext fun q ↦ by
        induction q using Finsupp.induction_linear with
        | zero => simp
        | add q₁ q₂ hq₁ hq₂ =>
          simp only [LinearMap.smul_apply, map_add] at hq₁ hq₂ ⊢
          rw [hq₁, hq₂]
        | single n v =>
          simp only [Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
            map_smul, LinearMap.smul_apply, Finsupp.smul_single, smul_sub, smul_add]
          rw [smul_comm r (m : R), smul_comm r (n : R)] }

@[simp]
theorem affBracketFinsupp_single_single (br mul : A →ₗ[R] A →ₗ[R] A) (m n : ℤ) (u v : A) :
    affBracketFinsupp br mul (Finsupp.single m u) (Finsupp.single n v) =
      Finsupp.single (m + n) (br u v) +
        (m : R) • Finsupp.single (m + n - 1) (mul u v) -
        (n : R) • Finsupp.single (m + n - 1) (mul v u) := by
  simp [affBracketFinsupp]

/-- The affinization bracket (`\eqref{aff}`) on `ℒ(𝒜) = A ⊗[R] LaurentPolynomial R`. -/
noncomputable def affBracket (br mul : A →ₗ[R] A →ₗ[R] A) :
    (A ⊗[R] LaurentPolynomial R) →ₗ[R] (A ⊗[R] LaurentPolynomial R) →ₗ[R]
      (A ⊗[R] LaurentPolynomial R) where
  toFun x :=
    (affTensorEquiv.symm.toLinearMap ∘ₗ affBracketFinsupp br mul (affTensorEquiv x)) ∘ₗ
      affTensorEquiv.toLinearMap
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by simp [map_add]
  map_smul' r x := LinearMap.ext fun y ↦ by simp [map_smul]

theorem affTensorEquiv_affBracket (br mul : A →ₗ[R] A →ₗ[R] A)
    (x y : A ⊗[R] LaurentPolynomial R) :
    affTensorEquiv (affBracket br mul x y) =
      affBracketFinsupp br mul (affTensorEquiv x) (affTensorEquiv y) := by
  simp [affBracket]

@[simp]
theorem affBracket_tmul_T (br mul : A →ₗ[R] A →ₗ[R] A) (u v : A) (m n : ℤ) :
    affBracket br mul (u ⊗ₜ[R] LaurentPolynomial.T m) (v ⊗ₜ[R] LaurentPolynomial.T n) =
      br u v ⊗ₜ[R] LaurentPolynomial.T (m + n) +
        (m : R) • (mul u v ⊗ₜ[R] LaurentPolynomial.T (m + n - 1)) -
        (n : R) • (mul v u ⊗ₜ[R] LaurentPolynomial.T (m + n - 1)) := by
  apply affTensorEquiv.injective
  rw [affTensorEquiv_affBracket]
  simp [map_sub, map_add, map_smul]

/-- The affinization twisting map (`\eqref{map}`) on `ℤ →₀ A`, sending `single m u` to
`single m (α u)`. -/
noncomputable def affAlphaFinsupp (α : A →ₗ[R] A) : (ℤ →₀ A) →ₗ[R] (ℤ →₀ A) :=
  Finsupp.mapRange.linearMap α

@[simp]
theorem affAlphaFinsupp_single (α : A →ₗ[R] A) (m : ℤ) (u : A) :
    affAlphaFinsupp α (Finsupp.single m u) = Finsupp.single m (α u) := by
  ext k
  simp [affAlphaFinsupp, Finsupp.single_apply]

/-- The affinization twisting map (`\eqref{map}`) `φ(u ⊗ t^m) = α(u) ⊗ t^m` on
`ℒ(𝒜) = A ⊗[R] LaurentPolynomial R`. -/
noncomputable def affAlpha (α : A →ₗ[R] A) :
    (A ⊗[R] LaurentPolynomial R) →ₗ[R] (A ⊗[R] LaurentPolynomial R) :=
  LinearMap.rTensor (LaurentPolynomial R) α

@[simp]
theorem affAlpha_tmul (α : A →ₗ[R] A) (u : A) (p : LaurentPolynomial R) :
    affAlpha α (u ⊗ₜ[R] p) = α u ⊗ₜ[R] p := rfl

theorem affTensorEquiv_affAlpha (α : A →ₗ[R] A) (x : A ⊗[R] LaurentPolynomial R) :
    affTensorEquiv (affAlpha α x) = affAlphaFinsupp α (affTensorEquiv x) := by
  induction x using TensorProduct.inductionOn with
  | tmul u p =>
    induction p using LaurentPolynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      simp only [TensorProduct.tmul_add, map_add, hp₁, hp₂]
    | C_mul_T m r =>
      simp only [← LaurentPolynomial.smul_eq_C_mul, TensorProduct.tmul_smul, map_smul,
        affAlpha_tmul, affTensorEquiv_tmul_T, affAlphaFinsupp_single]
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, hx₁, hx₂]

/-! ### 3. Cyclic Hom-Jacobi Decomposition (`\eqref{jj}`–`\eqref{de3}`) -/

/-- First decomposition term `\Delta_1` (`\eqref{de1}`):
`[[u, v], α(w)] + [[v, w], α(u)] + [[w, u], α(v)]`. -/
def affDelta1 (br : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) (u v w : A) : A :=
  br (br u v) (α w) + br (br v w) (α u) + br (br w u) (α v)

/-- Second decomposition term `\Delta_2` (`\eqref{de2}`), collecting the `t^{m+n+k-1}` terms of
the cyclic Hom-Jacobi sum `\eqref{jj}`. -/
def affDelta2 (br mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) (u v w : A) (m n k : ℤ) : A :=
  (m : R) • (mul (br u v) (α w) + br (mul u v) (α w) - mul (α u) (br v w) -
      mul (br u w) (α v) - br (mul u w) (α v)) -
    (n : R) • (mul (br v u) (α w) + br (mul v u) (α w) - mul (α v) (br u w) -
      mul (br v w) (α u) - br (mul v w) (α u)) -
    (k : R) • (mul (α w) (br u v) + mul (br w v) (α u) + br (mul w v) (α u) -
      mul (br w u) (α v) - br (mul w u) (α v))

/-- Third decomposition term `\Delta_3` (`\eqref{de3}`), collecting the `t^{m+n+k-2}` terms of
the cyclic Hom-Jacobi sum `\eqref{jj}`. -/
def affDelta3 (mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) (u v w : A) (m n k : ℤ) : A :=
  ((m : R) ^ 2 - (m : R)) • (mul (mul u v) (α w) - mul (mul u w) (α v)) +
    ((n : R) ^ 2 - (n : R)) • (mul (mul v w) (α u) - mul (mul v u) (α w)) +
    ((k : R) ^ 2 - (k : R)) • (mul (mul w u) (α v) - mul (mul w v) (α u)) +
    ((m : R) * (n : R)) •
      (mul (mul u v) (α w) - mul (mul v u) (α w) - mul (α u) (mul v w) + mul (α v) (mul u w)) +
    ((m : R) * (k : R)) •
      (mul (mul w u) (α v) - mul (mul u w) (α v) - mul (α w) (mul u v) + mul (α u) (mul w v)) +
    ((n : R) * (k : R)) •
      (mul (mul v w) (α u) - mul (mul w v) (α u) - mul (α v) (mul w u) + mul (α w) (mul v u))

/-- Skew-symmetry of `affBracketFinsupp` when `br` is skew-symmetric. -/
theorem affBracketFinsupp_skew (br mul : A →ₗ[R] A →ₗ[R] A)
    (hskew : ∀ x y : A, br x y = -br y x) (p q : ℤ →₀ A) :
    affBracketFinsupp br mul p q = -affBracketFinsupp br mul q p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [map_add, LinearMap.add_apply, hp₁, hp₂, neg_add]
  | single m u =>
    induction q using Finsupp.induction_linear with
    | zero => simp
    | add q₁ q₂ hq₁ hq₂ =>
      simp only [map_add, LinearMap.add_apply, hq₁, hq₂, neg_add]
    | single n v =>
      simp only [affBracketFinsupp_single_single, hskew u v, Finsupp.single_neg]
      have h1 : m + n = n + m := add_comm m n
      rw [h1]
      abel

/-- Skew-symmetry of `affBracket` on `A ⊗[R] LaurentPolynomial R` when `br` is skew-symmetric. -/
theorem affBracket_skew (br mul : A →ₗ[R] A →ₗ[R] A)
    (hskew : ∀ x y : A, br x y = -br y x) (x y : A ⊗[R] LaurentPolynomial R) :
    affBracket br mul x y = -affBracket br mul y x := by
  apply affTensorEquiv.injective
  rw [affTensorEquiv_affBracket, map_neg, affTensorEquiv_affBracket,
    affBracketFinsupp_skew br mul hskew]

/-- **Cyclic Hom-Jacobi decomposition (`\eqref{jj}`)**: for any skew-symmetric `br`, bilinear `mul`,
and linear `α`, the cyclic Hom-Jacobi sum on generators decomposes into `affDelta1`, `affDelta2`,
and `affDelta3`. -/
theorem affBracketFinsupp_hom_jacobi_single (br mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A)
    (hskew : ∀ x y : A, br x y = -br y x) (u v w : A) (m n k : ℤ) :
    affBracketFinsupp br mul
        (affBracketFinsupp br mul (Finsupp.single m u) (Finsupp.single n v))
        (affAlphaFinsupp α (Finsupp.single k w)) +
      affBracketFinsupp br mul
        (affBracketFinsupp br mul (Finsupp.single n v) (Finsupp.single k w))
        (affAlphaFinsupp α (Finsupp.single m u)) +
      affBracketFinsupp br mul
        (affBracketFinsupp br mul (Finsupp.single k w) (Finsupp.single m u))
        (affAlphaFinsupp α (Finsupp.single n v)) =
    Finsupp.single (m + n + k) (affDelta1 br α u v w) +
      Finsupp.single (m + n + k - 1) (affDelta2 br mul α u v w m n k) +
      Finsupp.single (m + n + k - 2) (affDelta3 mul α u v w m n k) := by
  simp only [affAlphaFinsupp_single, affBracketFinsupp_single_single, map_sub, map_add,
    map_smul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_sub, smul_add]
  have he1 : n + k + m = m + n + k := by omega
  have he2 : k + m + n = m + n + k := by omega
  have hf1 : m + n - 1 + k = m + n + k - 1 := by omega
  have hf3 : n + k - 1 + m = m + n + k - 1 := by omega
  have hf5 : k + m - 1 + n = m + n + k - 1 := by omega
  have hg1 : m + n + k - 1 - 1 = m + n + k - 2 := by omega
  rw [he1, he2, hf1, hf3, hf5, hg1]
  ext idx
  simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_apply]
  by_cases h0 : m + n + k = idx
  · subst h0
    have h1 : m + n + k - 1 ≠ m + n + k := by omega
    have h2 : m + n + k - 2 ≠ m + n + k := by omega
    simp only [h1, h2, ↓reduceIte, smul_zero, add_zero, sub_zero, affDelta1]
  · by_cases h1 : m + n + k - 1 = idx
    · subst h1
      have h2 : m + n + k - 2 ≠ m + n + k - 1 := by omega
      simp only [h0, h2, ↓reduceIte, smul_zero, zero_add, add_zero, sub_zero,
        affDelta2, Int.cast_add, Int.cast_sub, Int.cast_one]
      have hwu : mul (br w u) (α v) = -mul (br u w) (α v) := by
        rw [hskew w u, map_neg, LinearMap.neg_apply]
      have huv : mul (br u v) (α w) = -mul (br v u) (α w) := by
        rw [hskew u v, map_neg, LinearMap.neg_apply]
      have hvw : mul (br v w) (α u) = -mul (br w v) (α u) := by
        rw [hskew v w, map_neg, LinearMap.neg_apply]
      have hwu2 : mul (α v) (br w u) = -mul (α v) (br u w) := by
        rw [hskew w u, map_neg]
      rw [hwu, huv, hvw, hwu2]
      simp only [add_smul, smul_add, smul_sub, smul_neg]
      abel
    · by_cases h2 : m + n + k - 2 = idx
      · subst h2
        simp only [h0, h1, ↓reduceIte, smul_zero, zero_add, sub_zero,
          affDelta3, Int.cast_add, Int.cast_sub, Int.cast_one, sq,
          add_smul, sub_smul, smul_add, smul_sub, ← mul_smul, mul_one]
        have hnm : (n : R) * (m : R) = (m : R) * (n : R) := mul_comm _ _
        have hkm : (k : R) * (m : R) = (m : R) * (k : R) := mul_comm _ _
        have hkn : (k : R) * (n : R) = (n : R) * (k : R) := mul_comm _ _
        rw [hnm, hkm, hkn]
        abel
      · simp [h0, h1, h2]

/-- **Cyclic Hom-Jacobi decomposition (`\eqref{jj}`)** on `A ⊗[R] LaurentPolynomial R`. -/
theorem affBracket_hom_jacobi_tmul (br mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A)
    (hskew : ∀ x y : A, br x y = -br y x) (u v w : A) (m n k : ℤ) :
    affBracket br mul
        (affBracket br mul (u ⊗ₜ[R] LaurentPolynomial.T m) (v ⊗ₜ[R] LaurentPolynomial.T n))
        (affAlpha α (w ⊗ₜ[R] LaurentPolynomial.T k)) +
      affBracket br mul
        (affBracket br mul (v ⊗ₜ[R] LaurentPolynomial.T n) (w ⊗ₜ[R] LaurentPolynomial.T k))
        (affAlpha α (u ⊗ₜ[R] LaurentPolynomial.T m)) +
      affBracket br mul
        (affBracket br mul (w ⊗ₜ[R] LaurentPolynomial.T k) (u ⊗ₜ[R] LaurentPolynomial.T m))
        (affAlpha α (v ⊗ₜ[R] LaurentPolynomial.T n)) =
    affDelta1 br α u v w ⊗ₜ[R] LaurentPolynomial.T (m + n + k) +
      affDelta2 br mul α u v w m n k ⊗ₜ[R] LaurentPolynomial.T (m + n + k - 1) +
      affDelta3 mul α u v w m n k ⊗ₜ[R] LaurentPolynomial.T (m + n + k - 2) := by
  apply affTensorEquiv.injective
  simp only [map_add, affTensorEquiv_affBracket, affTensorEquiv_affAlpha, affTensorEquiv_tmul_T]
  exact affBracketFinsupp_hom_jacobi_single br mul α hskew u v w m n k

/-! ### 4. Theorem 5.1 (`\label{h-h}`): Affinization Equivalence -/

/-- For a Hom Gel'fand–Dorfman bialgebra `G`, `affDelta1 G.bracket G.α = 0`. -/
theorem affDelta1_eq_zero (G : HomGelfandDorfmanBialgebra R A) (u v w : A) :
    affDelta1 G.bracket G.α u v w = 0 :=
  G.bracket_hom_jacobi u v w

/-- For a Hom Gel'fand–Dorfman bialgebra `G`, `affDelta2 G.bracket G.mul G.α = 0`. -/
theorem affDelta2_eq_zero (G : HomGelfandDorfmanBialgebra R A) (u v w : A) (m n k : ℤ) :
    affDelta2 G.bracket G.mul G.α u v w m n k = 0 := by
  have h1 : G.mul (G.bracket u v) (G.α w) + G.bracket (G.mul u v) (G.α w) -
      G.mul (G.α u) (G.bracket v w) - G.mul (G.bracket u w) (G.α v) -
      G.bracket (G.mul u w) (G.α v) = 0 := by
    have hc := G.hom_compat u v w
    calc
      G.mul (G.bracket u v) (G.α w) + G.bracket (G.mul u v) (G.α w) -
          G.mul (G.α u) (G.bracket v w) - G.mul (G.bracket u w) (G.α v) -
          G.bracket (G.mul u w) (G.α v) =
        G.bracket (G.mul u v) (G.α w) - G.bracket (G.mul u w) (G.α v) +
          G.mul (G.bracket u v) (G.α w) - G.mul (G.bracket u w) (G.α v) -
          G.mul (G.α u) (G.bracket v w) := by abel
      _ = 0 := hc
  have h2 : G.mul (G.bracket v u) (G.α w) + G.bracket (G.mul v u) (G.α w) -
      G.mul (G.α v) (G.bracket u w) - G.mul (G.bracket v w) (G.α u) -
      G.bracket (G.mul v w) (G.α u) = 0 := by
    have hc := G.hom_compat v u w
    calc
      G.mul (G.bracket v u) (G.α w) + G.bracket (G.mul v u) (G.α w) -
          G.mul (G.α v) (G.bracket u w) - G.mul (G.bracket v w) (G.α u) -
          G.bracket (G.mul v w) (G.α u) =
        G.bracket (G.mul v u) (G.α w) - G.bracket (G.mul v w) (G.α u) +
          G.mul (G.bracket v u) (G.α w) - G.mul (G.bracket v w) (G.α u) -
          G.mul (G.α v) (G.bracket u w) := by abel
      _ = 0 := hc
  have h3 : G.mul (G.α w) (G.bracket u v) + G.mul (G.bracket w v) (G.α u) +
      G.bracket (G.mul w v) (G.α u) - G.mul (G.bracket w u) (G.α v) -
      G.bracket (G.mul w u) (G.α v) = 0 := by
    have hc := G.hom_compat w v u
    have hskew : G.mul (G.α w) (G.bracket u v) = -G.mul (G.α w) (G.bracket v u) := by
      rw [G.bracket_skew u v, map_neg]
    rw [hskew]
    calc
      -G.mul (G.α w) (G.bracket v u) + G.mul (G.bracket w v) (G.α u) +
          G.bracket (G.mul w v) (G.α u) - G.mul (G.bracket w u) (G.α v) -
          G.bracket (G.mul w u) (G.α v) =
        G.bracket (G.mul w v) (G.α u) - G.bracket (G.mul w u) (G.α v) +
          G.mul (G.bracket w v) (G.α u) - G.mul (G.bracket w u) (G.α v) -
          G.mul (G.α w) (G.bracket v u) := by abel
      _ = 0 := hc
  simp [affDelta2, h1, h2, h3]

/-- For a Hom Gel'fand–Dorfman bialgebra `G`, `affDelta3 G.mul G.α = 0`. -/
theorem affDelta3_eq_zero (G : HomGelfandDorfmanBialgebra R A) (u v w : A) (m n k : ℤ) :
    affDelta3 G.mul G.α u v w m n k = 0 := by
  have hr1 : G.mul (G.mul u v) (G.α w) - G.mul (G.mul u w) (G.α v) = 0 :=
    sub_eq_zero.mpr (G.mul_hom_right_comm u v w)
  have hr2 : G.mul (G.mul v w) (G.α u) - G.mul (G.mul v u) (G.α w) = 0 :=
    sub_eq_zero.mpr (G.mul_hom_right_comm v w u)
  have hr3 : G.mul (G.mul w u) (G.α v) - G.mul (G.mul w v) (G.α u) = 0 :=
    sub_eq_zero.mpr (G.mul_hom_right_comm w u v)
  have ha1 : G.mul (G.mul u v) (G.α w) - G.mul (G.mul v u) (G.α w) -
      G.mul (G.α u) (G.mul v w) + G.mul (G.α v) (G.mul u w) = 0 := by
    have ha := G.mul_hom_assoc_symm u v w
    calc
      G.mul (G.mul u v) (G.α w) - G.mul (G.mul v u) (G.α w) -
          G.mul (G.α u) (G.mul v w) + G.mul (G.α v) (G.mul u w) =
        (G.mul (G.mul u v) (G.α w) - G.mul (G.α u) (G.mul v w)) -
          (G.mul (G.mul v u) (G.α w) - G.mul (G.α v) (G.mul u w)) := by abel
      _ = 0 := sub_eq_zero.mpr ha
  have ha2 : G.mul (G.mul w u) (G.α v) - G.mul (G.mul u w) (G.α v) -
      G.mul (G.α w) (G.mul u v) + G.mul (G.α u) (G.mul w v) = 0 := by
    have ha := G.mul_hom_assoc_symm w u v
    calc
      G.mul (G.mul w u) (G.α v) - G.mul (G.mul u w) (G.α v) -
          G.mul (G.α w) (G.mul u v) + G.mul (G.α u) (G.mul w v) =
        (G.mul (G.mul w u) (G.α v) - G.mul (G.α w) (G.mul u v)) -
          (G.mul (G.mul u w) (G.α v) - G.mul (G.α u) (G.mul w v)) := by abel
      _ = 0 := sub_eq_zero.mpr ha
  have ha3 : G.mul (G.mul v w) (G.α u) - G.mul (G.mul w v) (G.α u) -
      G.mul (G.α v) (G.mul w u) + G.mul (G.α w) (G.mul v u) = 0 := by
    have ha := G.mul_hom_assoc_symm v w u
    calc
      G.mul (G.mul v w) (G.α u) - G.mul (G.mul w v) (G.α u) -
          G.mul (G.α v) (G.mul w u) + G.mul (G.α w) (G.mul v u) =
        (G.mul (G.mul v w) (G.α u) - G.mul (G.α v) (G.mul w u)) -
          (G.mul (G.mul w v) (G.α u) - G.mul (G.α w) (G.mul v u)) := by abel
      _ = 0 := sub_eq_zero.mpr ha
  simp [affDelta3, hr1, hr2, hr3, ha1, ha2, ha3]

/-- **Theorem 5.1 (`\label{h-h}`, `⇐`)**: The affinization `ℒ(𝒜) = A ⊗[R] LaurentPolynomial R` of a
Hom Gel'fand–Dorfman bialgebra `G` is a Hom-Lie algebra under `affBracket G.bracket G.mul` and
`affAlpha G.α`. -/
noncomputable def HomGelfandDorfmanBialgebra.toAffHomLieAlgebra
    (G : HomGelfandDorfmanBialgebra R A) :
    HomLieAlgebra R (A ⊗[R] LaurentPolynomial R) where
  bracket := affBracket G.bracket G.mul
  α := affAlpha G.α
  skew := affBracket_skew G.bracket G.mul G.bracket_skew
  hom_jacobi x y z := by
    apply affTensorEquiv.injective
    simp only [map_add, map_zero, affTensorEquiv_affBracket, affTensorEquiv_affAlpha]
    generalize affTensorEquiv x = p
    generalize affTensorEquiv y = q
    generalize affTensorEquiv z = r
    induction p using Finsupp.induction_linear with
    | zero => simp
    | add p₁ p₂ hp₁ hp₂ =>
      simp only [map_add, LinearMap.add_apply] at hp₁ hp₂ ⊢
      have hrearr :
          (affBracketFinsupp G.bracket G.mul (affBracketFinsupp G.bracket G.mul p₁ q)
              (affAlphaFinsupp G.α r) +
            affBracketFinsupp G.bracket G.mul (affBracketFinsupp G.bracket G.mul p₂ q)
              (affAlphaFinsupp G.α r)) +
          (affBracketFinsupp G.bracket G.mul (affBracketFinsupp G.bracket G.mul q r)
              (affAlphaFinsupp G.α p₁) +
            affBracketFinsupp G.bracket G.mul (affBracketFinsupp G.bracket G.mul q r)
              (affAlphaFinsupp G.α p₂)) +
          (affBracketFinsupp G.bracket G.mul (affBracketFinsupp G.bracket G.mul r p₁)
              (affAlphaFinsupp G.α q) +
            affBracketFinsupp G.bracket G.mul (affBracketFinsupp G.bracket G.mul r p₂)
              (affAlphaFinsupp G.α q)) =
          (affBracketFinsupp G.bracket G.mul (affBracketFinsupp G.bracket G.mul p₁ q)
              (affAlphaFinsupp G.α r) +
            affBracketFinsupp G.bracket G.mul (affBracketFinsupp G.bracket G.mul q r)
              (affAlphaFinsupp G.α p₁) +
            affBracketFinsupp G.bracket G.mul (affBracketFinsupp G.bracket G.mul r p₁)
              (affAlphaFinsupp G.α q)) +
          (affBracketFinsupp G.bracket G.mul (affBracketFinsupp G.bracket G.mul p₂ q)
              (affAlphaFinsupp G.α r) +
            affBracketFinsupp G.bracket G.mul (affBracketFinsupp G.bracket G.mul q r)
              (affAlphaFinsupp G.α p₂) +
            affBracketFinsupp G.bracket G.mul (affBracketFinsupp G.bracket G.mul r p₂)
              (affAlphaFinsupp G.α q)) := by abel
      rw [hrearr, hp₁, hp₂, add_zero]
    | single m u =>
      induction q using Finsupp.induction_linear with
      | zero => simp
      | add q₁ q₂ hq₁ hq₂ =>
        simp only [map_add, LinearMap.add_apply] at hq₁ hq₂ ⊢
        have hrearr :
            (affBracketFinsupp G.bracket G.mul
                (affBracketFinsupp G.bracket G.mul (Finsupp.single m u) q₁)
                (affAlphaFinsupp G.α r) +
              affBracketFinsupp G.bracket G.mul
                (affBracketFinsupp G.bracket G.mul (Finsupp.single m u) q₂)
                (affAlphaFinsupp G.α r)) +
            (affBracketFinsupp G.bracket G.mul (affBracketFinsupp G.bracket G.mul q₁ r)
                (affAlphaFinsupp G.α (Finsupp.single m u)) +
              affBracketFinsupp G.bracket G.mul (affBracketFinsupp G.bracket G.mul q₂ r)
                (affAlphaFinsupp G.α (Finsupp.single m u))) +
            (affBracketFinsupp G.bracket G.mul
                (affBracketFinsupp G.bracket G.mul r (Finsupp.single m u))
                (affAlphaFinsupp G.α q₁) +
              affBracketFinsupp G.bracket G.mul
                (affBracketFinsupp G.bracket G.mul r (Finsupp.single m u))
                (affAlphaFinsupp G.α q₂)) =
            (affBracketFinsupp G.bracket G.mul
                (affBracketFinsupp G.bracket G.mul (Finsupp.single m u) q₁)
                (affAlphaFinsupp G.α r) +
              affBracketFinsupp G.bracket G.mul (affBracketFinsupp G.bracket G.mul q₁ r)
                (affAlphaFinsupp G.α (Finsupp.single m u)) +
              affBracketFinsupp G.bracket G.mul
                (affBracketFinsupp G.bracket G.mul r (Finsupp.single m u))
                (affAlphaFinsupp G.α q₁)) +
            (affBracketFinsupp G.bracket G.mul
                (affBracketFinsupp G.bracket G.mul (Finsupp.single m u) q₂)
                (affAlphaFinsupp G.α r) +
              affBracketFinsupp G.bracket G.mul (affBracketFinsupp G.bracket G.mul q₂ r)
                (affAlphaFinsupp G.α (Finsupp.single m u)) +
              affBracketFinsupp G.bracket G.mul
                (affBracketFinsupp G.bracket G.mul r (Finsupp.single m u))
                (affAlphaFinsupp G.α q₂)) := by abel
        rw [hrearr, hq₁, hq₂, add_zero]
      | single n v =>
        induction r using Finsupp.induction_linear with
        | zero => simp
        | add r₁ r₂ hr₁ hr₂ =>
          simp only [map_add, LinearMap.add_apply] at hr₁ hr₂ ⊢
          have hrearr :
              (affBracketFinsupp G.bracket G.mul
                  (affBracketFinsupp G.bracket G.mul (Finsupp.single m u) (Finsupp.single n v))
                  (affAlphaFinsupp G.α r₁) +
                affBracketFinsupp G.bracket G.mul
                  (affBracketFinsupp G.bracket G.mul (Finsupp.single m u) (Finsupp.single n v))
                  (affAlphaFinsupp G.α r₂)) +
              (affBracketFinsupp G.bracket G.mul
                  (affBracketFinsupp G.bracket G.mul (Finsupp.single n v) r₁)
                  (affAlphaFinsupp G.α (Finsupp.single m u)) +
                affBracketFinsupp G.bracket G.mul
                  (affBracketFinsupp G.bracket G.mul (Finsupp.single n v) r₂)
                  (affAlphaFinsupp G.α (Finsupp.single m u))) +
              (affBracketFinsupp G.bracket G.mul
                  (affBracketFinsupp G.bracket G.mul r₁ (Finsupp.single m u))
                  (affAlphaFinsupp G.α (Finsupp.single n v)) +
                affBracketFinsupp G.bracket G.mul
                  (affBracketFinsupp G.bracket G.mul r₂ (Finsupp.single m u))
                  (affAlphaFinsupp G.α (Finsupp.single n v))) =
              (affBracketFinsupp G.bracket G.mul
                  (affBracketFinsupp G.bracket G.mul (Finsupp.single m u) (Finsupp.single n v))
                  (affAlphaFinsupp G.α r₁) +
                affBracketFinsupp G.bracket G.mul
                  (affBracketFinsupp G.bracket G.mul (Finsupp.single n v) r₁)
                  (affAlphaFinsupp G.α (Finsupp.single m u)) +
                affBracketFinsupp G.bracket G.mul
                  (affBracketFinsupp G.bracket G.mul r₁ (Finsupp.single m u))
                  (affAlphaFinsupp G.α (Finsupp.single n v))) +
              (affBracketFinsupp G.bracket G.mul
                  (affBracketFinsupp G.bracket G.mul (Finsupp.single m u) (Finsupp.single n v))
                  (affAlphaFinsupp G.α r₂) +
                affBracketFinsupp G.bracket G.mul
                  (affBracketFinsupp G.bracket G.mul (Finsupp.single n v) r₂)
                  (affAlphaFinsupp G.α (Finsupp.single m u)) +
                affBracketFinsupp G.bracket G.mul
                  (affBracketFinsupp G.bracket G.mul r₂ (Finsupp.single m u))
                  (affAlphaFinsupp G.α (Finsupp.single n v))) := by abel
          rw [hrearr, hr₁, hr₂, add_zero]
        | single k w =>
          rw [affBracketFinsupp_hom_jacobi_single G.bracket G.mul G.α G.bracket_skew u v w m n k,
            affDelta1_eq_zero, affDelta2_eq_zero, affDelta3_eq_zero]
          simp

/-- **Theorem 5.1 (`\label{h-h}`, `⇒`)**: Assuming `[NoZeroSMulDivisors ℤ A]`, if the affinization
`(A ⊗[R] LaurentPolynomial R, affBracket br mul, affAlpha α)` is a Hom-Lie algebra, then
`(A, br, mul, α)` forms a Hom Gel'fand–Dorfman bialgebra. -/
def homGelfandDorfmanBialgebraOfAff [NoZeroSMulDivisors ℤ A]
    (br mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A)
    (H : HomLieAlgebra R (A ⊗[R] LaurentPolynomial R))
    (hbr : H.bracket = affBracket br mul) (hα : H.α = affAlpha α) :
    HomGelfandDorfmanBialgebra R A := by
  have hskew : ∀ u v : A, br u v = -br v u := by
    intro u v
    have hs := congrArg (fun x ↦ affTensorEquiv x 0)
      (H.skew (u ⊗ₜ[R] LaurentPolynomial.T 0) (v ⊗ₜ[R] LaurentPolynomial.T 0))
    rw [hbr, map_neg, Finsupp.neg_apply, affTensorEquiv_affBracket, affTensorEquiv_affBracket,
      affTensorEquiv_tmul_T, affTensorEquiv_tmul_T,
      affBracketFinsupp_single_single, affBracketFinsupp_single_single] at hs
    simpa using hs
  have hdecomp : ∀ (u v w : A) (m n k : ℤ),
      Finsupp.single (m + n + k) (affDelta1 br α u v w) +
        Finsupp.single (m + n + k - 1) (affDelta2 br mul α u v w m n k) +
        Finsupp.single (m + n + k - 2) (affDelta3 mul α u v w m n k) = 0 := by
    intro u v w m n k
    have hj := congrArg affTensorEquiv
      (H.hom_jacobi (u ⊗ₜ[R] LaurentPolynomial.T m) (v ⊗ₜ[R] LaurentPolynomial.T n)
        (w ⊗ₜ[R] LaurentPolynomial.T k))
    rw [hbr, hα, affBracket_hom_jacobi_tmul br mul α hskew u v w m n k, map_zero,
      map_add, map_add, affTensorEquiv_tmul_T, affTensorEquiv_tmul_T, affTensorEquiv_tmul_T] at hj
    exact hj
  have hd1 : ∀ u v w : A, affDelta1 br α u v w = 0 := by
    intro u v w
    have h0 := congrArg (fun f : ℤ →₀ A ↦ f 0) (hdecomp u v w 0 0 0)
    simpa using h0
  have hd2 : ∀ (u v w : A) (m n k : ℤ), affDelta2 br mul α u v w m n k = 0 := by
    intro u v w m n k
    have h1 := congrArg (fun f : ℤ →₀ A ↦ f (m + n + k - 1)) (hdecomp u v w m n k)
    simpa using h1
  have hd3 : ∀ (u v w : A) (m n k : ℤ), affDelta3 mul α u v w m n k = 0 := by
    intro u v w m n k
    have h2 := congrArg (fun f : ℤ →₀ A ↦ f (m + n + k - 2)) (hdecomp u v w m n k)
    simpa using h2
  refine
    { bracket := br
      mul := mul
      α := α
      bracket_skew := hskew
      bracket_hom_jacobi := hd1
      mul_hom_assoc_symm := fun u v w ↦ ?_
      mul_hom_right_comm := fun u v w ↦ ?_
      hom_compat := fun u v w ↦ ?_ }
  · have h110 := hd3 u v w 1 1 0
    simp only [affDelta3, Int.cast_one, Int.cast_zero, one_pow, zero_pow (by decide : 2 ≠ 0),
      sub_self, zero_smul, add_zero, zero_add, mul_one, mul_zero, one_smul] at h110
    exact sub_eq_zero.mp (by
      calc
        (mul (mul u v) (α w) - mul (α u) (mul v w)) -
            (mul (mul v u) (α w) - mul (α v) (mul u w)) =
          mul (mul u v) (α w) - mul (mul v u) (α w) -
            mul (α u) (mul v w) + mul (α v) (mul u w) := by abel
        _ = 0 := h110)
  · have h200 := hd3 u v w 2 0 0
    simp only [affDelta3, Int.cast_ofNat, Int.cast_zero, zero_pow (by decide : 2 ≠ 0),
      sub_self, zero_smul, add_zero, mul_zero] at h200
    have h2 : (2 : ℤ) • (mul (mul u v) (α w) - mul (mul u w) (α v)) = 0 := by
      have hcast : ((2 : R) ^ 2 - (2 : R)) = ((2 : ℤ) : R) := by norm_num
      rw [hcast, Int.cast_smul_eq_zsmul] at h200
      exact h200
    have hzero : mul (mul u v) (α w) - mul (mul u w) (α v) = 0 :=
      (smul_eq_zero.mp h2).resolve_left (by decide)
    exact sub_eq_zero.mp hzero
  · have h200 := hd2 u v w 2 0 0
    simp only [affDelta2, Int.cast_ofNat, Int.cast_zero, zero_smul, sub_zero] at h200
    have h2 : (2 : ℤ) • (mul (br u v) (α w) + br (mul u v) (α w) - mul (α u) (br v w) -
        mul (br u w) (α v) - br (mul u w) (α v)) = 0 := by
      rw [two_zsmul, ← two_smul R]
      exact h200
    have hzero : mul (br u v) (α w) + br (mul u v) (α w) - mul (α u) (br v w) -
        mul (br u w) (α v) - br (mul u w) (α v) = 0 :=
      (smul_eq_zero.mp h2).resolve_left (by decide)
    calc
      br (mul u v) (α w) - br (mul u w) (α v) +
          mul (br u v) (α w) - mul (br u w) (α v) - mul (α u) (br v w) =
        mul (br u v) (α w) + br (mul u v) (α w) - mul (α u) (br v w) -
          mul (br u w) (α v) - br (mul u w) (α v) := by abel
      _ = 0 := hzero

/-- **Theorem 5.1 (`\label{h-h}`)**: Assuming `[NoZeroSMulDivisors ℤ A]`, the affinization
`(A ⊗[R] LaurentPolynomial R, affBracket br mul, affAlpha α)` admits a Hom-Lie algebra structure
if and only if `(A, br, mul, α)` admits a Hom Gel'fand–Dorfman bialgebra structure. -/
theorem isHomLieAlgebra_aff_iff_isHomGD [NoZeroSMulDivisors ℤ A]
    (br mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) :
    (∃ H : HomLieAlgebra R (A ⊗[R] LaurentPolynomial R),
        H.bracket = affBracket br mul ∧ H.α = affAlpha α) ↔
      ∃ G : HomGelfandDorfmanBialgebra R A,
        G.bracket = br ∧ G.mul = mul ∧ G.α = α := by
  refine ⟨?_, ?_⟩
  · rintro ⟨H, hbr, hα⟩
    exact ⟨homGelfandDorfmanBialgebraOfAff br mul α H hbr hα, rfl, rfl, rfl⟩
  · rintro ⟨G, rfl, rfl, rfl⟩
    exact ⟨G.toAffHomLieAlgebra, rfl, rfl⟩

end Affinization

end Papers.arxiv_1401_3610
