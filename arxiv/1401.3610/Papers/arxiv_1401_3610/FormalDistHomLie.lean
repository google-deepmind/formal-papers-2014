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

public import Papers.arxiv_1401_3610.FormalDist
public import Papers.arxiv_1401_3610.FreeConformal
import Mathlib.Tactic.FieldSimp

/-!
# Formal Distribution Hom-Lie Algebras and Current-Like Hom-Lie Conformal Algebras

Formalizes the formal distribution bracket, mutual locality, `λ`-bracket and `j`-product
identities, formal distribution Hom-Lie algebras, conformal families, and current-like Hom-Lie
conformal algebras from Section 4 (Propositions 4.6, 4.7; Definitions 4.8, 4.10; Examples 4.9,
4.11) of Lamei Yuan, *Hom Gel'fand-Dorfman bialgebras and Hom-Lie conformal algebras*
(`arXiv:1401.3610v1`).

## Main declarations

- `Papers.«arxiv-1401.3610».distBracket`,
  `Papers.«arxiv-1401.3610».IsMutualLocal`,
  `Papers.«arxiv-1401.3610».distLambdaSeries`,
  `Papers.«arxiv-1401.3610».distLambdaBracket`,
  `Papers.«arxiv-1401.3610».distJProd`,
  `Papers.«arxiv-1401.3610».alphaDist`.
- `Papers.«arxiv-1401.3610».seriesMulLambda`,
  `Papers.«arxiv-1401.3610».seriesLambdaAddPartial`,
  `Papers.«arxiv-1401.3610».seriesSubstLambdaAddMu`,
  `Papers.«arxiv-1401.3610».seriesFlipBi`,
  `Papers.«arxiv-1401.3610».distLambdaSeries_deriv1_left`,
  `Papers.«arxiv-1401.3610».distLambdaSeries_deriv1_right`,
  `Papers.«arxiv-1401.3610».distLambdaBracket_skew`,
  `Papers.«arxiv-1401.3610».fourierTransform_hom_jacobi_coeff`,
  `Papers.«arxiv-1401.3610».distLambdaSeries_hom_jacobi`: Proposition 4.6 (`\label{p*}`),
  together with polynomial specializations `distLambdaBracket_deriv1_left`,
  `distLambdaBracket_deriv1_right`, and `distLambdaBracket_hom_jacobi` for local pairs.
- `Papers.«arxiv-1401.3610».distJProd_deriv1_left`,
  `Papers.«arxiv-1401.3610».distJProd_deriv1_right`,
  `Papers.«arxiv-1401.3610».distJProd_skew`,
  `Papers.«arxiv-1401.3610».distJProd_hom_jacobi`: Proposition 4.7 (`\label{p**}`).
- `Papers.«arxiv-1401.3610».IsLocalFamily`,
  `Papers.«arxiv-1401.3610».FormalDistHomLieAlgebra`: Definition 4.8.
- `Papers.«arxiv-1401.3610».constFormalDistHomLieAlgebra`: Example 4.9 (`\label{ex4}`).
- `Papers.«arxiv-1401.3610».IsConformalFamily`,
  `Papers.«arxiv-1401.3610».IsConformalFamily.span`,
  `Papers.«arxiv-1401.3610».IsConformalFamily.toHomLieConformalAlgebra`: Definition 4.10.
- `Papers.«arxiv-1401.3610».loopHomLieAlgebra`,
  `Papers.«arxiv-1401.3610».loopDist`,
  `Papers.«arxiv-1401.3610».distBracket_loopDist`,
  `Papers.«arxiv-1401.3610».currentHomLieConformalAlgebra`: Example 4.11 (`\label{1111}`,
  `\label{lamda22+2}`, `\label{lamda22+2a}`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:1401.3610v1`):
- Sec. 4, `\eqref{LB2}`–`\eqref{lj}`: `distBracket`, `IsMutualLocal`, `distLambdaSeries`,
  `distLambdaBracket`, `distJProd`, `distLambdaBracket_apply_eq_smul_distJProd`,
  `distBracket_kac_decomposition`.
- Sec. 4, Prop. 4.6 (`\label{p*}`): `distLambdaSeries_deriv1_left`,
  `distLambdaSeries_deriv1_right`, `distLambdaBracket_skew`, `fourierTransform_hom_jacobi_coeff`,
  `distLambdaSeries_hom_jacobi`, `distLambdaBracket_deriv1_left`,
  `distLambdaBracket_deriv1_right`, `distLambdaBracket_hom_jacobi`.
- Sec. 4, Prop. 4.7 (`\label{p**}`): `distJProd_deriv1_left`, `distJProd_deriv1_right`,
  `distJProd_skew`, `distJProd_hom_jacobi`.
- Sec. 4, Def. 4.8: `IsLocalFamily`, `FormalDistHomLieAlgebra`.
- Sec. 4, Ex. 4.9 (`\label{ex4}`): `distBracket_constDist`, `constFormalDistHomLieAlgebra`.
- Sec. 4, Def. 4.10: `IsConformalFamily`, `IsConformalFamily.span`,
  `IsConformalFamily.toHomLieConformalAlgebra`.
- Sec. 4, Ex. 4.11 (`\label{1111}`, `\label{lamda22+2}`, `\label{lamda22+2a}`):
  `loopHomLieAlgebra`, `loopDist`, `distBracket_loopDist`, `currentHomLieConformalAlgebra`.
-/

@[expose] public section

namespace Papers.arxiv_1401_3610

open Finsupp Finset

private lemma finsupp_sum_apply_at {α M : Type*} [AddCommMonoid M]
    (s : Finset ℕ) (g : ℕ → α →₀ M) (x : α) :
    (∑ r ∈ s, g r) x = ∑ r ∈ s, g r x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ _ => simp

/-! ### 1. Formal Distribution Bracket, Mutual Locality, `λ`-Bracket, and `j`-Products -/

section DistBracket

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- Formal distribution bracket `[a(z), b(w)] = ∑_{m, n ∈ ℤ} [a_{(m)}, b_{(n)}] z^{-m-1} w^{-n-1}`
extending an `R`-bilinear bracket `br` on `L` (`\eqref{LB2}`). -/
def distBracket (br : L →ₗ[R] L →ₗ[R] L) :
    FormalDist1 R L →ₗ[R] FormalDist1 R L →ₗ[R] FormalDist2 R L where
  toFun a :=
    { toFun := fun b p ↦ br (a p.1) (b p.2)
      map_add' := fun _ _ ↦ funext fun p ↦ map_add (br (a p.1)) _ _
      map_smul' := fun r _ ↦ funext fun p ↦ map_smul (br (a p.1)) r _ }
  map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, Pi.add_apply]
  map_smul' := fun r _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply, map_smul,
      Pi.smul_apply]

@[simp]
theorem distBracket_apply (br : L →ₗ[R] L →ₗ[R] L) (a b : FormalDist1 R L) (m n : ℤ) :
    distBracket (R := R) br a b (m, n) = br (a m) (b n) := rfl

/-- Mutual locality of two 1-variable formal distributions `a(z)` and `b(w)` with respect to `br`:
`(a(z), b(w))` is a *local pair* iff `[a(z), b(w)]` is local. -/
def IsMutualLocal (br : L →ₗ[R] L →ₗ[R] L) (a b : FormalDist1 R L) : Prop :=
  IsLocal (R := R) (distBracket (R := R) br a b)

theorem isMutualLocal_iff (br : L →ₗ[R] L →ₗ[R] L) (a b : FormalDist1 R L) :
    IsMutualLocal (R := R) br a b ↔ IsLocal (R := R) (distBracket (R := R) br a b) :=
  Iff.rfl

theorem isMutualLocal_zero_left (br : L →ₗ[R] L →ₗ[R] L) (b : FormalDist1 R L) :
    IsMutualLocal (R := R) br 0 b := by
  rw [isMutualLocal_iff, map_zero, LinearMap.zero_apply]
  exact isLocal_zero

theorem isMutualLocal_zero_right (br : L →ₗ[R] L →ₗ[R] L) (a : FormalDist1 R L) :
    IsMutualLocal (R := R) br a 0 := by
  rw [isMutualLocal_iff, map_zero]
  exact isLocal_zero

theorem IsMutualLocal.add_left {br : L →ₗ[R] L →ₗ[R] L} {a₁ a₂ b : FormalDist1 R L}
    (h₁ : IsMutualLocal (R := R) br a₁ b) (h₂ : IsMutualLocal (R := R) br a₂ b) :
    IsMutualLocal (R := R) br (a₁ + a₂) b := by
  rw [isMutualLocal_iff, map_add, LinearMap.add_apply]
  exact isLocal_add h₁ h₂

theorem IsMutualLocal.add_right {br : L →ₗ[R] L →ₗ[R] L} {a b₁ b₂ : FormalDist1 R L}
    (h₁ : IsMutualLocal (R := R) br a b₁) (h₂ : IsMutualLocal (R := R) br a b₂) :
    IsMutualLocal (R := R) br a (b₁ + b₂) := by
  rw [isMutualLocal_iff, map_add]
  exact isLocal_add h₁ h₂

theorem IsMutualLocal.smul_left {br : L →ₗ[R] L →ₗ[R] L} (r : R) {a b : FormalDist1 R L}
    (h : IsMutualLocal (R := R) br a b) :
    IsMutualLocal (R := R) br (r • a) b := by
  rw [isMutualLocal_iff, map_smul, LinearMap.smul_apply]
  exact isLocal_smul r h

theorem IsMutualLocal.smul_right {br : L →ₗ[R] L →ₗ[R] L} (r : R) {a b : FormalDist1 R L}
    (h : IsMutualLocal (R := R) br a b) :
    IsMutualLocal (R := R) br a (r • b) := by
  rw [isMutualLocal_iff, map_smul]
  exact isLocal_smul r h

theorem IsMutualLocal.neg_left {br : L →ₗ[R] L →ₗ[R] L} {a b : FormalDist1 R L}
    (h : IsMutualLocal (R := R) br a b) :
    IsMutualLocal (R := R) br (-a) b := by
  rw [isMutualLocal_iff, map_neg, LinearMap.neg_apply]
  exact isLocal_neg h

theorem IsMutualLocal.neg_right {br : L →ₗ[R] L →ₗ[R] L} {a b : FormalDist1 R L}
    (h : IsMutualLocal (R := R) br a b) :
    IsMutualLocal (R := R) br a (-b) := by
  rw [isMutualLocal_iff, map_neg]
  exact isLocal_neg h

theorem distBracket_deriv1_left (br : L →ₗ[R] L →ₗ[R] L) (a b : FormalDist1 R L) :
    distBracket (R := R) br (deriv1 (R := R) a) b =
      derivZ2 (R := R) (distBracket (R := R) br a b) := by
  ext ⟨m, n⟩
  simp only [distBracket_apply, deriv1_apply, derivZ2_apply, map_zsmul]
  rfl

theorem distBracket_deriv1_right (br : L →ₗ[R] L →ₗ[R] L) (a b : FormalDist1 R L) :
    distBracket (R := R) br a (deriv1 (R := R) b) =
      derivW2 (R := R) (distBracket (R := R) br a b) := by
  ext ⟨m, n⟩
  simp only [distBracket_apply, deriv1_apply, derivW2_apply, map_zsmul]

theorem IsMutualLocal.deriv1_left {br : L →ₗ[R] L →ₗ[R] L} {a b : FormalDist1 R L}
    (h : IsMutualLocal (R := R) br a b) :
    IsMutualLocal (R := R) br (deriv1 (R := R) a) b := by
  rw [isMutualLocal_iff, distBracket_deriv1_left]
  exact isLocal_derivZ2 h

theorem IsMutualLocal.deriv1_right {br : L →ₗ[R] L →ₗ[R] L} {a b : FormalDist1 R L}
    (h : IsMutualLocal (R := R) br a b) :
    IsMutualLocal (R := R) br a (deriv1 (R := R) b) := by
  rw [isMutualLocal_iff, distBracket_deriv1_right]
  exact isLocal_derivW2 h

theorem distBracket_skew {br : L →ₗ[R] L →ₗ[R] L} (hskew : ∀ x y : L, br x y = -br y x)
    (a b : FormalDist1 R L) :
    distBracket (R := R) br a b = -swap2 (R := R) (distBracket (R := R) br b a) := by
  ext ⟨m, n⟩
  simp only [distBracket_apply, Pi.neg_apply, swap2_apply]
  exact hskew (a m) (b n)

theorem IsMutualLocal.symm {br : L →ₗ[R] L →ₗ[R] L} (hskew : ∀ x y : L, br x y = -br y x)
    {a b : FormalDist1 R L} (h : IsMutualLocal (R := R) br a b) :
    IsMutualLocal (R := R) br b a := by
  rw [isMutualLocal_iff, distBracket_skew hskew b a]
  exact isLocal_neg (isLocal_swap2 h)

/-- Unconditional formal-power-series `λ`-bracket
`[a_λ b] = F^λ_{z, w}[a(z), b(w)] ∈ L[[w, w⁻¹]][[λ]]` (`\eqref{lamda}`), mapping arbitrary
pairs of 1-variable formal distributions to formal power series `ℕ → FormalDist1 R L`. -/
noncomputable def distLambdaSeries [Algebra ℚ R] (br : L →ₗ[R] L →ₗ[R] L) :
    FormalDist1 R L →ₗ[R] FormalDist1 R L →ₗ[R] (ℕ → FormalDist1 R L) where
  toFun a := (fourierTransform (R := R)).comp (distBracket (R := R) br a)
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
  map_smul' r _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply, map_smul]

theorem distLambdaSeries_def [Algebra ℚ R] (br : L →ₗ[R] L →ₗ[R] L) (a b : FormalDist1 R L) :
    distLambdaSeries (R := R) br a b =
      fourierTransform (R := R) (distBracket (R := R) br a b) := rfl

/-- Polynomial formal distribution `λ`-bracket `[a_λ b] = F^λ_{z, w}[a(z), b(w)]` in
`ℕ →₀ FormalDist1 R L` for mutually local pairs (`\eqref{lamda}`). -/
noncomputable def distLambdaBracket [Algebra ℚ R] (br : L →ₗ[R] L →ₗ[R] L)
    (a b : FormalDist1 R L) : ℕ →₀ FormalDist1 R L :=
  fourierTransformPoly (R := R) (distBracket (R := R) br a b)

theorem distLambdaBracket_def [Algebra ℚ R] (br : L →ₗ[R] L →ₗ[R] L)
    (a b : FormalDist1 R L) :
    distLambdaBracket (R := R) br a b =
      fourierTransformPoly (R := R) (distBracket (R := R) br a b) := rfl

theorem distLambdaBracket_apply [Algebra ℚ R] {br : L →ₗ[R] L →ₗ[R] L} {a b : FormalDist1 R L}
    (hab : IsMutualLocal (R := R) br a b) (j : ℕ) :
    distLambdaBracket (R := R) br a b j =
      fourierTransform (R := R) (distBracket (R := R) br a b) j :=
  fourierTransformPoly_apply hab j

theorem distLambdaBracket_zero_left [Algebra ℚ R] (br : L →ₗ[R] L →ₗ[R] L)
    (b : FormalDist1 R L) :
    distLambdaBracket (R := R) br 0 b = 0 := by
  rw [distLambdaBracket_def, map_zero, LinearMap.zero_apply, fourierTransformPoly_zero]

theorem distLambdaBracket_zero_right [Algebra ℚ R] (br : L →ₗ[R] L →ₗ[R] L)
    (a : FormalDist1 R L) :
    distLambdaBracket (R := R) br a 0 = 0 := by
  rw [distLambdaBracket_def, map_zero, fourierTransformPoly_zero]

theorem distLambdaBracket_add_left [Algebra ℚ R] {br : L →ₗ[R] L →ₗ[R] L}
    {a₁ a₂ b : FormalDist1 R L} (h₁ : IsMutualLocal (R := R) br a₁ b)
    (h₂ : IsMutualLocal (R := R) br a₂ b) :
    distLambdaBracket (R := R) br (a₁ + a₂) b =
      distLambdaBracket (R := R) br a₁ b + distLambdaBracket (R := R) br a₂ b := by
  rw [distLambdaBracket_def, map_add, LinearMap.add_apply, fourierTransformPoly_add h₁ h₂]
  rfl

theorem distLambdaBracket_add_right [Algebra ℚ R] {br : L →ₗ[R] L →ₗ[R] L}
    {a b₁ b₂ : FormalDist1 R L} (h₁ : IsMutualLocal (R := R) br a b₁)
    (h₂ : IsMutualLocal (R := R) br a b₂) :
    distLambdaBracket (R := R) br a (b₁ + b₂) =
      distLambdaBracket (R := R) br a b₁ + distLambdaBracket (R := R) br a b₂ := by
  rw [distLambdaBracket_def, map_add, fourierTransformPoly_add h₁ h₂]
  rfl

theorem distLambdaBracket_smul_left [Algebra ℚ R] {br : L →ₗ[R] L →ₗ[R] L} (r : R)
    {a b : FormalDist1 R L} (h : IsMutualLocal (R := R) br a b) :
    distLambdaBracket (R := R) br (r • a) b = r • distLambdaBracket (R := R) br a b := by
  rw [distLambdaBracket_def, map_smul, LinearMap.smul_apply, fourierTransformPoly_smul r h]
  rfl

theorem distLambdaBracket_smul_right [Algebra ℚ R] {br : L →ₗ[R] L →ₗ[R] L} (r : R)
    {a b : FormalDist1 R L} (h : IsMutualLocal (R := R) br a b) :
    distLambdaBracket (R := R) br a (r • b) = r • distLambdaBracket (R := R) br a b := by
  rw [distLambdaBracket_def, map_smul, fourierTransformPoly_smul r h]
  rfl

/-- `j`-product `a_{(j)} b = Res_z (z - w)^j [a(z), b(w)]` of two formal distributions
(`\eqref{jsum+}`). -/
def distJProd (br : L →ₗ[R] L →ₗ[R] L) (j : ℕ) :
    FormalDist1 R L →ₗ[R] FormalDist1 R L →ₗ[R] FormalDist1 R L where
  toFun a :=
    { toFun := fun b ↦ nthCoeff (R := R) (distBracket (R := R) br a b) j
      map_add' := fun _ _ ↦ by
        rw [map_add, nthCoeff_def (R := R), map_add, map_add]
        rfl
      map_smul' := fun r _ ↦ by
        rw [map_smul, nthCoeff_def (R := R), map_smul, map_smul]
        rfl }
  map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
      nthCoeff_def (R := R)]
  map_smul' := fun r _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      map_smul, nthCoeff_def (R := R)]

theorem distJProd_def (br : L →ₗ[R] L →ₗ[R] L) (j : ℕ) (a b : FormalDist1 R L) :
    distJProd (R := R) br j a b = nthCoeff (R := R) (distBracket (R := R) br a b) j := rfl

theorem distJProd_apply (br : L →ₗ[R] L →ₗ[R] L) (j : ℕ) (a b : FormalDist1 R L) (n : ℤ) :
    distJProd (R := R) br j a b n =
      ∑ r ∈ Finset.range (j + 1),
        (((-1 : ℤ) ^ (j - r)) * (Nat.choose j r : ℤ)) •
          br (a (r : ℤ)) (b (n + ((j - r : ℕ) : ℤ))) := by
  rw [distJProd_def, nthCoeff_apply]
  rfl

/-- Expansion `\eqref{lj}` for the formal-power-series `λ`-bracket (unconditional):
`[a_λ b]_j = (1 / j!) (a_{(j)} b)`. -/
theorem distLambdaSeries_apply_eq_smul_distJProd [Algebra ℚ R] (br : L →ₗ[R] L →ₗ[R] L)
    (a b : FormalDist1 R L) (j : ℕ) :
    distLambdaSeries (R := R) br a b j =
      algebraMap ℚ R (Nat.factorial j : ℚ)⁻¹ • distJProd (R := R) br j a b := rfl

/-- Expansion `\eqref{lj}`: for a local pair `(a(z), b(w))`,
`[a_λ b]_j = (1 / j!) (a_{(j)} b)`. -/
theorem distLambdaBracket_apply_eq_smul_distJProd [Algebra ℚ R] {br : L →ₗ[R] L →ₗ[R] L}
    {a b : FormalDist1 R L} (hab : IsMutualLocal (R := R) br a b) (j : ℕ) :
    distLambdaBracket (R := R) br a b j =
      algebraMap ℚ R (Nat.factorial j : ℚ)⁻¹ • distJProd (R := R) br j a b := by
  rw [distLambdaBracket_apply hab, fourierTransform_apply, distJProd_def]

/-- Expansion `\eqref{sum+}`: for a local pair `(a(z), b(w))`,
`[a(z), b(w)] = ∑_{j < N} (1 / j!) (a_{(j)} b)(w) ∂_w^j δ(z, w)`. -/
theorem distBracket_kac_decomposition [Algebra ℚ R] {br : L →ₗ[R] L →ₗ[R] L}
    {a b : FormalDist1 R L} (hab : IsMutualLocal (R := R) br a b) :
    ∃ N : ℕ, distBracket (R := R) br a b =
      ∑ j ∈ Finset.range N,
        algebraMap ℚ R (Nat.factorial j : ℚ)⁻¹ •
          mulDeltaDerivW (R := R) (distJProd (R := R) br j a b) j :=
  kac_decomposition hab

/-- Coefficientwise extension of the twisting map `α` of a `HomLieAlgebra R L` to
`FormalDist1 R L`, sending `∑ a_{(m)} z^{-m-1}` to `∑ α(a_{(m)}) z^{-m-1}`. -/
def alphaDist (H : HomLieAlgebra R L) : FormalDist1 R L →ₗ[R] FormalDist1 R L where
  toFun a n := H.α (a n)
  map_add' _ _ := funext fun _ ↦ map_add H.α _ _
  map_smul' r _ := funext fun _ ↦ map_smul H.α r _

@[simp]
theorem alphaDist_apply (H : HomLieAlgebra R L) (a : FormalDist1 R L) (n : ℤ) :
    alphaDist H a n = H.α (a n) := rfl

theorem alphaDist_comm_deriv1 (H : HomLieAlgebra R L) :
    (alphaDist H).comp (deriv1 (R := R)) = (deriv1 (R := R)).comp (alphaDist H) := by
  ext a n
  simp only [LinearMap.comp_apply, alphaDist_apply, deriv1_apply, map_zsmul]

end DistBracket

/-! ### 2. `λ`-Bracket and `j`-Product Identities (Propositions 4.6 and 4.7) -/

section Props46And47

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- Multiplication by `λ` on formal power series `ℕ → M` (representing `M[[λ]]`), sending
`∑ c_j λ^j` to `∑ c_j λ^{j + 1}`. -/
def seriesMulLambda {M : Type*} [AddCommGroup M] [Module R M] : (ℕ → M) →ₗ[R] (ℕ → M) where
  toFun p j := match j with | 0 => 0 | j + 1 => p j
  map_add' _ _ := funext fun j ↦ by cases j <;> simp
  map_smul' r _ := funext fun j ↦ by cases j <;> simp

@[simp]
theorem seriesMulLambda_zero {M : Type*} [AddCommGroup M] [Module R M] (p : ℕ → M) :
    seriesMulLambda (R := R) p 0 = 0 := rfl

@[simp]
theorem seriesMulLambda_succ {M : Type*} [AddCommGroup M] [Module R M] (p : ℕ → M) (j : ℕ) :
    seriesMulLambda (R := R) p (j + 1) = p j := rfl

/-- The operator `∂ + λ` on formal power series `ℕ → M` (representing `M[[λ]]`). -/
def seriesLambdaAddPartial {M : Type*} [AddCommGroup M] [Module R M] (dOp : M →ₗ[R] M) :
    (ℕ → M) →ₗ[R] (ℕ → M) where
  toFun p j := seriesMulLambda (R := R) p j + dOp (p j)
  map_add' _ _ := funext fun j ↦ by
    simp only [map_add, Pi.add_apply]
    abel
  map_smul' r _ := funext fun j ↦ by
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_add]

@[simp]
theorem seriesLambdaAddPartial_apply {M : Type*} [AddCommGroup M] [Module R M]
    (dOp : M →ₗ[R] M) (p : ℕ → M) (j : ℕ) :
    seriesLambdaAddPartial dOp p j = seriesMulLambda (R := R) p j + dOp (p j) := rfl

/-- Formal power-series substitution `ν ↦ λ + μ` on bivariate series `ℕ → ℕ → M` (where `p i k` is
the coefficient of `λ^i ν^k` and the output entry `(n, m)` is the coefficient of `λ^m μ^n`). -/
def seriesSubstLambdaAddMu {M : Type*} [AddCommGroup M] [Module R M] :
    (ℕ → ℕ → M) →ₗ[R] (ℕ → ℕ → M) where
  toFun p n m :=
    ∑ i ∈ Finset.range (m + 1), (Nat.choose (m + n - i) n : R) • p i (m + n - i)
  map_add' _ _ := funext fun n ↦ funext fun m ↦ by
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' r _ := funext fun n ↦ funext fun m ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_comm r]

@[simp]
theorem seriesSubstLambdaAddMu_apply {M : Type*} [AddCommGroup M] [Module R M]
    (p : ℕ → ℕ → M) (n m : ℕ) :
    seriesSubstLambdaAddMu (R := R) p n m =
      ∑ i ∈ Finset.range (m + 1), (Nat.choose (m + n - i) n : R) • p i (m + n - i) := rfl

/-- Swap the two formal variables `(λ, μ) ↦ (μ, λ)` on bivariate formal power series `ℕ → ℕ → M`. -/
def seriesFlipBi {M : Type*} [AddCommGroup M] [Module R M] :
    (ℕ → ℕ → M) →ₗ[R] (ℕ → ℕ → M) where
  toFun p n m := p m n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem seriesFlipBi_apply {M : Type*} [AddCommGroup M] [Module R M]
    (p : ℕ → ℕ → M) (n m : ℕ) :
    seriesFlipBi (R := R) p n m = p m n := rfl

/-- **Proposition 4.6(1) (`\label{p*}`)**: Unconditional left conformal sesquilinearity
`[∂a_λ b] = -λ [a_λ b]` in `L[[w, w⁻¹]][[λ]]` (no locality hypothesis required). -/
theorem distLambdaSeries_deriv1_left [Algebra ℚ R] (br : L →ₗ[R] L →ₗ[R] L)
    (a b : FormalDist1 R L) :
    distLambdaSeries (R := R) br (deriv1 (R := R) a) b =
      -seriesMulLambda (R := R) (distLambdaSeries (R := R) br a b) := by
  ext j
  rw [distLambdaSeries_def, distBracket_deriv1_left, Pi.neg_apply]
  cases j with
  | zero => rw [fourierTransform_derivZ2_zero, seriesMulLambda_zero, neg_zero]
  | succ j => rw [fourierTransform_derivZ2_succ, seriesMulLambda_succ, distLambdaSeries_def]

/-- **Proposition 4.6(1) (`\label{p*}`)**: Unconditional right conformal sesquilinearity
`[a_λ ∂b] = (∂ + λ) [a_λ b]` in `L[[w, w⁻¹]][[λ]]` (no locality hypothesis required). -/
theorem distLambdaSeries_deriv1_right [Algebra ℚ R] (br : L →ₗ[R] L →ₗ[R] L)
    (a b : FormalDist1 R L) :
    distLambdaSeries (R := R) br a (deriv1 (R := R) b) =
      seriesLambdaAddPartial (deriv1 (R := R)) (distLambdaSeries (R := R) br a b) := by
  ext j
  rw [distLambdaSeries_def, distBracket_deriv1_right, seriesLambdaAddPartial_apply]
  cases j with
  | zero =>
    rw [fourierTransform_derivW2_zero, seriesMulLambda_zero, zero_add, distLambdaSeries_def]
  | succ j =>
    rw [fourierTransform_derivW2_succ, seriesMulLambda_succ, distLambdaSeries_def, add_comm]

/-- Polynomial specialization of Proposition 4.6(1) (`\label{p*}`) for local pairs:
left conformal sesquilinearity `[∂a_λ b] = -λ [a_λ b]`. -/
theorem distLambdaBracket_deriv1_left [Algebra ℚ R] {br : L →ₗ[R] L →ₗ[R] L}
    {a b : FormalDist1 R L} (hab : IsMutualLocal (R := R) br a b) :
    distLambdaBracket (R := R) br (deriv1 (R := R) a) b =
      -mulLambda (R := R) (distLambdaBracket (R := R) br a b) := by
  rw [distLambdaBracket_def, distBracket_deriv1_left, fourierTransformPoly_derivZ2 hab]
  rfl

/-- Polynomial specialization of Proposition 4.6(1) (`\label{p*}`) for local pairs:
right conformal sesquilinearity `[a_λ ∂b] = (∂ + λ) [a_λ b]`. -/
theorem distLambdaBracket_deriv1_right [Algebra ℚ R] {br : L →ₗ[R] L →ₗ[R] L}
    {a b : FormalDist1 R L} (hab : IsMutualLocal (R := R) br a b) :
    distLambdaBracket (R := R) br a (deriv1 (R := R) b) =
      lambdaAddPartial (deriv1 (R := R)) (distLambdaBracket (R := R) br a b) := by
  rw [distLambdaBracket_def, distBracket_deriv1_right, fourierTransformPoly_derivW2 hab]
  rfl

/-- **Proposition 4.6(2) (`\label{p*}`)**: Conformal skew-symmetry
`[a_λ b] = -[b_{-λ - ∂} a]` for a local pair `(a(z), b(w))`. -/
theorem distLambdaBracket_skew [Algebra ℚ R] (H : HomLieAlgebra R L) {a b : FormalDist1 R L}
    (hab : IsMutualLocal (R := R) H.bracket a b) :
    distLambdaBracket (R := R) H.bracket a b =
      -negLambdaSubPartial (deriv1 (R := R)) (distLambdaBracket (R := R) H.bracket b a) := by
  have hba : IsMutualLocal (R := R) H.bracket b a := hab.symm H.skew
  rw [distLambdaBracket_def, distBracket_skew H.skew a b,
    fourierTransformPoly_neg (isLocal_swap2 hba), fourierTransform_swap2 hba]
  rfl

/-- **Proposition 4.7(3) (`\label{p**}`)**: Unconditional conformal Hom-Jacobi identity for
`j`-products over any commutative ring `R` (no locality or `ℚ`-algebra hypotheses required):
`α(a)_{(m)} (b_{(n)} c) = α(b)_{(n)} (a_{(m)} c) +
∑_{i = 0}^m C(m, i) (a_{(i)} b)_{(m + n - i)} α(c)`. -/
theorem distJProd_hom_jacobi (H : HomLieAlgebra R L) (m n : ℕ) (a b c : FormalDist1 R L) :
    distJProd (R := R) H.bracket m (alphaDist H a) (distJProd (R := R) H.bracket n b c) =
      distJProd (R := R) H.bracket n (alphaDist H b) (distJProd (R := R) H.bracket m a c) +
      ∑ i ∈ Finset.range (m + 1),
        (Nat.choose m i : R) •
          distJProd (R := R) H.bracket (m + n - i) (distJProd (R := R) H.bracket i a b)
            (alphaDist H c) := by
  let A₁ : FormalDist3 R L := fun p ↦ H.bracket (H.α (a p.1)) (H.bracket (b p.2.1) (c p.2.2))
  let A₂ : FormalDist3 R L := fun p ↦ H.bracket (H.bracket (a p.1) (b p.2.1)) (H.α (c p.2.2))
  let A₃ : FormalDist3 R L := fun p ↦ H.bracket (H.α (b p.2.1)) (H.bracket (a p.1) (c p.2.2))
  let B₃ : FormalDist3 R L := fun p ↦ H.bracket (H.α (b p.1)) (H.bracket (a p.2.1) (c p.2.2))
  have hA : A₁ = A₂ + A₃ := by
    ext ⟨x, y, z⟩
    have hj := H.hom_jacobi (a x) (b y) (c z)
    have h1 : H.bracket (H.α (a x)) (H.bracket (b y) (c z)) =
        -H.bracket (H.bracket (b y) (c z)) (H.α (a x)) :=
      H.skew (H.α (a x)) (H.bracket (b y) (c z))
    have h3 : H.bracket (H.α (b y)) (H.bracket (a x) (c z)) =
        H.bracket (H.bracket (c z) (a x)) (H.α (b y)) := by
      rw [H.skew (H.α (b y)) (H.bracket (a x) (c z)), H.skew (a x) (c z), map_neg,
        LinearMap.neg_apply, neg_neg]
    simp only [A₁, A₂, A₃, Pi.add_apply]
    rw [h1, h3]
    calc
      -H.bracket (H.bracket (b y) (c z)) (H.α (a x)) =
        -(H.bracket (H.bracket (a x) (b y)) (H.α (c z)) +
          H.bracket (H.bracket (b y) (c z)) (H.α (a x)) +
          H.bracket (H.bracket (c z) (a x)) (H.α (b y))) +
        H.bracket (H.bracket (a x) (b y)) (H.α (c z)) +
        H.bracket (H.bracket (c z) (a x)) (H.α (b y)) := by abel
      _ = H.bracket (H.bracket (a x) (b y)) (H.α (c z)) +
          H.bracket (H.bracket (c z) (a x)) (H.α (b y)) := by
        rw [hj, neg_zero, zero_add]
  have hX₁ : nthCoeffX (R := R) A₁ n =
      distBracket (R := R) H.bracket (alphaDist H a) (distJProd (R := R) H.bracket n b c) := by
    ext ⟨x, z⟩
    rw [nthCoeffX_apply, distBracket_apply, alphaDist_apply, distJProd_apply, nthCoeff_apply,
      map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [A₁, map_zsmul]
  have hX₃ : nthCoeffX (R := R) B₃ m =
      distBracket (R := R) H.bracket (alphaDist H b) (distJProd (R := R) H.bracket m a c) := by
    ext ⟨y, z⟩
    rw [nthCoeffX_apply, distBracket_apply, alphaDist_apply, distJProd_apply, nthCoeff_apply,
      map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [B₃, map_zsmul]
  have hZ₂ : ∀ i j : ℕ, nthCoeff (R := R) (nthCoeffZ (R := R) A₂ i) j =
      distJProd (R := R) H.bracket j (distJProd (R := R) H.bracket i a b) (alphaDist H c) := by
    intro i j
    ext w
    rw [distJProd_apply, nthCoeff_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [nthCoeffZ_apply, distJProd_apply, nthCoeff_apply, A₂, alphaDist_apply,
      map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply]
  have hfubini : nthCoeff (R := R) (nthCoeffX (R := R) A₃ n) m =
      nthCoeff (R := R) (nthCoeffX (R := R) B₃ m) n := by
    ext w
    simp only [nthCoeff_apply, nthCoeffX_apply, A₃, B₃, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    have hcoord : w + ((m - r : ℕ) : ℤ) + ((n - s : ℕ) : ℤ) =
        w + ((n - s : ℕ) : ℤ) + ((m - r : ℕ) : ℤ) := by ring
    rw [hcoord, smul_comm]
  have hL : distJProd (R := R) H.bracket m (alphaDist H a) (distJProd (R := R) H.bracket n b c) =
      nthCoeff (R := R) (nthCoeffX (R := R) A₁ n) m := by
    rw [hX₁]; rfl
  have hR : distJProd (R := R) H.bracket n (alphaDist H b) (distJProd (R := R) H.bracket m a c) =
      nthCoeff (R := R) (nthCoeffX (R := R) B₃ m) n := by
    rw [hX₃]; rfl
  rw [hL, hR, hA, map_add, Pi.add_apply, nthCoeff_def, map_add, map_add,
    ← nthCoeff_def, ← nthCoeff_def, nthCoeff_comp A₂ m n, hfubini, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hZ₂]

/-- **Proposition 4.6(3) (`\label{p*}`, coefficientwise)**: Unconditional formal-power-series
Hom-Jacobi identity for `fourierTransform` (no locality hypotheses required). -/
theorem fourierTransform_hom_jacobi_coeff [Algebra ℚ R] (H : HomLieAlgebra R L)
    (a b c : FormalDist1 R L) (m n : ℕ) :
    fourierTransform (R := R)
        (distBracket (R := R) H.bracket (alphaDist H a)
          (fourierTransform (R := R) (distBracket (R := R) H.bracket b c) n)) m =
      (∑ i ∈ Finset.range (m + 1),
        (Nat.choose (m + n - i) n : R) •
          fourierTransform (R := R)
            (distBracket (R := R) H.bracket
              (fourierTransform (R := R) (distBracket (R := R) H.bracket a b) i)
              (alphaDist H c)) (m + n - i)) +
      fourierTransform (R := R)
        (distBracket (R := R) H.bracket (alphaDist H b)
          (fourierTransform (R := R) (distBracket (R := R) H.bracket a c) m)) n := by
  have hj := congrArg
    (fun d : FormalDist1 R L ↦
      algebraMap ℚ R (Nat.factorial m : ℚ)⁻¹ • (algebraMap ℚ R (Nat.factorial n : ℚ)⁻¹ • d))
    (distJProd_hom_jacobi H m n a b c)
  have h1 : algebraMap ℚ R (Nat.factorial m : ℚ)⁻¹ •
      (algebraMap ℚ R (Nat.factorial n : ℚ)⁻¹ •
        distJProd (R := R) H.bracket m (alphaDist H a) (distJProd (R := R) H.bracket n b c)) =
      fourierTransform (R := R)
        (distBracket (R := R) H.bracket (alphaDist H a)
          (fourierTransform (R := R) (distBracket (R := R) H.bracket b c) n)) m := by
    rw [fourierTransform_apply, fourierTransform_apply, ← distJProd_def, ← distJProd_def, map_smul]
  have h3 : algebraMap ℚ R (Nat.factorial m : ℚ)⁻¹ •
      (algebraMap ℚ R (Nat.factorial n : ℚ)⁻¹ •
        distJProd (R := R) H.bracket n (alphaDist H b) (distJProd (R := R) H.bracket m a c)) =
      fourierTransform (R := R)
        (distBracket (R := R) H.bracket (alphaDist H b)
          (fourierTransform (R := R) (distBracket (R := R) H.bracket a c) m)) n := by
    rw [smul_comm, fourierTransform_apply, fourierTransform_apply, ← distJProd_def, ← distJProd_def,
      map_smul]
  rw [h1, smul_add, smul_add, h3, add_comm] at hj
  rw [hj]
  congr 1
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [fourierTransform_apply, fourierTransform_apply, ← distJProd_def, ← distJProd_def, map_smul,
    LinearMap.smul_apply, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  have hfac_nat : Nat.factorial m * Nat.factorial n * Nat.choose (m + n - i) n =
      Nat.choose m i * Nat.factorial i * Nat.factorial (m + n - i) := by
    have h1' : Nat.choose (m + n - i) n * Nat.factorial n * Nat.factorial (m - i) =
        Nat.factorial (m + n - i) := by
      have hsub : m + n - i - n = m - i := by omega
      rw [← hsub]
      exact Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ m + n - i)
    have h2' : Nat.choose m i * Nat.factorial i * Nat.factorial (m - i) = Nat.factorial m :=
      Nat.choose_mul_factorial_mul_factorial him
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (Nat.factorial_ne_zero (m - i)))
    calc
      Nat.factorial m * Nat.factorial n * Nat.choose (m + n - i) n * Nat.factorial (m - i) =
        Nat.factorial m * (Nat.choose (m + n - i) n * Nat.factorial n *
          Nat.factorial (m - i)) := by ring
      _ = Nat.factorial m * Nat.factorial (m + n - i) := by rw [h1']
      _ = (Nat.choose m i * Nat.factorial i * Nat.factorial (m - i)) *
            Nat.factorial (m + n - i) := by rw [h2']
      _ = Nat.choose m i * Nat.factorial i * Nat.factorial (m + n - i) *
            Nat.factorial (m - i) := by ring
  have hq : (Nat.factorial m : ℚ)⁻¹ * (Nat.factorial n : ℚ)⁻¹ * (Nat.choose m i : ℚ) =
      (Nat.choose (m + n - i) n : ℚ) * (Nat.factorial (m + n - i) : ℚ)⁻¹ *
        (Nat.factorial i : ℚ)⁻¹ := by
    have hq_nat : (Nat.factorial m : ℚ) * (Nat.factorial n : ℚ) * (Nat.choose (m + n - i) n : ℚ) =
        (Nat.choose m i : ℚ) * (Nat.factorial i : ℚ) * (Nat.factorial (m + n - i) : ℚ) := by
      exact_mod_cast hfac_nat
    have hfm : (Nat.factorial m : ℚ) ≠ 0 := by positivity
    have hfn : (Nat.factorial n : ℚ) ≠ 0 := by positivity
    have hfi : (Nat.factorial i : ℚ) ≠ 0 := by positivity
    have hfmni : (Nat.factorial (m + n - i) : ℚ) ≠ 0 := by positivity
    field_simp
    linarith
  have hcast := congrArg (algebraMap ℚ R) hq
  simpa only [map_mul, map_natCast] using hcast

/-- **Proposition 4.6(3) (`\label{p*}`)**: Unconditional formal-power-series conformal Hom-Jacobi
identity `[α(a)_λ [b_μ c]] = [[a_λ b]_{λ + μ} α(c)] + [α(b)_μ [a_λ c]]` in
`L[[w, w⁻¹]][[λ, μ]]` (no locality hypotheses required). -/
theorem distLambdaSeries_hom_jacobi [Algebra ℚ R] (H : HomLieAlgebra R L)
    (a b c : FormalDist1 R L) :
    (fun n m ↦ distLambdaSeries (R := R) H.bracket (alphaDist H a)
        (distLambdaSeries (R := R) H.bracket b c n) m) =
      seriesSubstLambdaAddMu (R := R)
        (fun i k ↦ distLambdaSeries (R := R) H.bracket
          (distLambdaSeries (R := R) H.bracket a b i) (alphaDist H c) k) +
      seriesFlipBi (R := R)
        (fun m n ↦ distLambdaSeries (R := R) H.bracket (alphaDist H b)
          (distLambdaSeries (R := R) H.bracket a c m) n) := by
  ext n m x
  simpa only [Pi.add_apply, seriesSubstLambdaAddMu_apply, seriesFlipBi_apply, distLambdaSeries_def]
    using congr_fun (fourierTransform_hom_jacobi_coeff H a b c m n) x

/-- Polynomial specialization of Proposition 4.6(3) (`\label{p*}`) for mutually local pairs:
conformal Hom-Jacobi identity `[α(a)_λ [b_μ c]] = [[a_λ b]_{λ + μ} α(c)] + [α(b)_μ [a_λ c]]`
in polynomial form `ℕ →₀ (ℕ →₀ FormalDist1 R L)`. -/
theorem distLambdaBracket_hom_jacobi [Algebra ℚ R] (H : HomLieAlgebra R L)
    {a b c : FormalDist1 R L}
    (hab : IsMutualLocal (R := R) H.bracket a b)
    (hbc : IsMutualLocal (R := R) H.bracket b c)
    (hac : IsMutualLocal (R := R) H.bracket a c)
    (h1 : ∀ j : ℕ, IsMutualLocal (R := R) H.bracket (alphaDist H a)
      (distLambdaBracket (R := R) H.bracket b c j))
    (h2 : ∀ j : ℕ, IsMutualLocal (R := R) H.bracket
      (distLambdaBracket (R := R) H.bracket a b j) (alphaDist H c))
    (h3 : ∀ j : ℕ, IsMutualLocal (R := R) H.bracket (alphaDist H b)
      (distLambdaBracket (R := R) H.bracket a c j)) :
    (distLambdaBracket (R := R) H.bracket b c).mapRange
        (fun d ↦ distLambdaBracket (R := R) H.bracket (alphaDist H a) d)
        (distLambdaBracket_zero_right H.bracket _) =
      substLambdaAddMu (R := R)
        ((distLambdaBracket (R := R) H.bracket a b).mapRange
          (fun d ↦ distLambdaBracket (R := R) H.bracket d (alphaDist H c))
          (distLambdaBracket_zero_left H.bracket _)) +
      flipBiPoly (R := R)
        ((distLambdaBracket (R := R) H.bracket a c).mapRange
          (fun d ↦ distLambdaBracket (R := R) H.bracket (alphaDist H b) d)
          (distLambdaBracket_zero_right H.bracket _)) := by
  ext n m x
  rw [Finsupp.add_apply, Finsupp.add_apply, Pi.add_apply]
  have hterm1 : (distLambdaBracket (R := R) H.bracket b c).mapRange
      (fun d ↦ distLambdaBracket (R := R) H.bracket (alphaDist H a) d)
      (distLambdaBracket_zero_right H.bracket _) n m =
      fourierTransform (R := R)
        (distBracket (R := R) H.bracket (alphaDist H a)
          (fourierTransform (R := R) (distBracket (R := R) H.bracket b c) n)) m := by
    rw [Finsupp.mapRange_apply, distLambdaBracket_apply (h1 n), distLambdaBracket_apply hbc]
  have hterm3 : flipBiPoly (R := R)
      ((distLambdaBracket (R := R) H.bracket a c).mapRange
        (fun d ↦ distLambdaBracket (R := R) H.bracket (alphaDist H b) d)
        (distLambdaBracket_zero_right H.bracket _)) n m =
      fourierTransform (R := R)
        (distBracket (R := R) H.bracket (alphaDist H b)
          (fourierTransform (R := R) (distBracket (R := R) H.bracket a c) m)) n := by
    rw [flipBiPoly_apply, Finsupp.mapRange_apply, distLambdaBracket_apply (h3 m),
      distLambdaBracket_apply hac]
  have hterm2 : substLambdaAddMu (R := R)
      ((distLambdaBracket (R := R) H.bracket a b).mapRange
        (fun d ↦ distLambdaBracket (R := R) H.bracket d (alphaDist H c))
        (distLambdaBracket_zero_left H.bracket _)) n m =
      ∑ i ∈ Finset.range (m + 1),
        (Nat.choose (m + n - i) n : R) •
          fourierTransform (R := R)
            (distBracket (R := R) H.bracket
              (fourierTransform (R := R) (distBracket (R := R) H.bracket a b) i)
              (alphaDist H c)) (m + n - i) := by
    rw [substLambdaAddMu_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.mapRange_apply, distLambdaBracket_apply (h2 i), distLambdaBracket_apply hab]
  have hcoeff := congr_fun (fourierTransform_hom_jacobi_coeff H a b c m n) x
  rw [Pi.add_apply] at hcoeff
  rw [hterm1, hterm2, hterm3, hcoeff, add_comm]

/-- **Proposition 4.7(1) (`\label{p**}`)**: Left derivative rule
`(∂a)_{(n)} b = -n a_{(n - 1)} b`. -/
theorem distJProd_deriv1_left (br : L →ₗ[R] L →ₗ[R] L) (n : ℕ) (a b : FormalDist1 R L) :
    distJProd (R := R) br n (deriv1 (R := R) a) b =
      -(n : R) • distJProd (R := R) br (n - 1) a b := by
  rw [distJProd_def, distJProd_def, distBracket_deriv1_left]
  cases n with
  | zero =>
    ext k
    simp [nthCoeff_def]
  | succ n =>
    ext k
    have hbase : ∀ d' : FormalDist2 R L,
        mulZSubW (R := R) (derivZ2 (R := R) d') =
          derivZ2 (R := R) (mulZSubW (R := R) d') - d' := by
      intro d'
      ext ⟨p, q⟩
      simp only [mulZSubW_apply, derivZ2_apply, Pi.sub_apply]
      have hm : p + 1 - 1 = p := by ring
      have hneg : -(p + 1) = -p - 1 := by ring
      rw [hm, hneg, sub_smul, one_smul, smul_sub]
      abel_nf
    have hstep : ∀ (j : ℕ) (d : FormalDist2 R L),
        ((mulZSubW (R := R) : Module.End R (FormalDist2 R L)) ^ (j + 1)) (derivZ2 (R := R) d) =
          derivZ2 (R := R) (((mulZSubW (R := R) : Module.End R (FormalDist2 R L)) ^ (j + 1)) d) -
            ((j + 1 : ℕ) : ℤ) •
              (((mulZSubW (R := R) : Module.End R (FormalDist2 R L)) ^ j) d) := by
      intro j d
      induction j generalizing d with
      | zero => simpa using hbase d
      | succ j ihj =>
        have hpow1 : ((mulZSubW (R := R) : Module.End R (FormalDist2 R L)) ^ (j + 1))
            (mulZSubW (R := R) d) =
          ((mulZSubW (R := R) : Module.End R (FormalDist2 R L)) ^ (j + 1 + 1)) d := by
          symm
          rw [pow_succ, mul_apply_eq_comp]
        have hpow0 : ((mulZSubW (R := R) : Module.End R (FormalDist2 R L)) ^ j)
            (mulZSubW (R := R) d) =
          ((mulZSubW (R := R) : Module.End R (FormalDist2 R L)) ^ (j + 1)) d := by
          symm
          rw [pow_succ, mul_apply_eq_comp]
        conv_lhs =>
          rw [pow_succ, mul_apply_eq_comp, hbase d, map_sub, ihj (mulZSubW (R := R) d),
            hpow1, hpow0]
        ext ⟨p, q⟩
        simp only [Pi.sub_apply, Pi.smul_apply]
        have hcast : ((j + 1 + 1 : ℕ) : ℤ) = ((j + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
        rw [hcast, add_smul, one_smul]
        abel
    have h0 := congr_fun (hstep n (distBracket (R := R) br a b)) (0, k)
    simp only [nthCoeff_def, resZ2_apply, h0, Pi.sub_apply, Pi.smul_apply, derivZ2_apply,
      neg_zero, zero_smul, zero_sub, Nat.add_sub_cancel, neg_smul, Nat.cast_smul_eq_nsmul]

/-- **Proposition 4.7(1) (`\label{p**}`)**: Right derivative rule
`a_{(n)} ∂b = ∂(a_{(n)} b) + n a_{(n - 1)} b`. -/
theorem distJProd_deriv1_right (br : L →ₗ[R] L →ₗ[R] L) (n : ℕ) (a b : FormalDist1 R L) :
    distJProd (R := R) br n a (deriv1 (R := R) b) =
      deriv1 (R := R) (distJProd (R := R) br n a b) +
        (n : R) • distJProd (R := R) br (n - 1) a b := by
  rw [distJProd_def, distJProd_def, distJProd_def, distBracket_deriv1_right]
  cases n with
  | zero =>
    ext k
    simp [nthCoeff_def, resZ2_apply, derivW2_apply, deriv1_apply]
  | succ n =>
    ext k
    have hbase : ∀ d' : FormalDist2 R L,
        mulZSubW (R := R) (derivW2 (R := R) d') =
          derivW2 (R := R) (mulZSubW (R := R) d') + d' := by
      intro d'
      ext ⟨p, q⟩
      simp only [mulZSubW_apply, derivW2_apply, Pi.add_apply]
      have hq : q + 1 - 1 = q := by ring
      have hneg : -(q + 1) = -q - 1 := by ring
      rw [hq, hneg, sub_smul, one_smul, smul_sub]
      abel_nf
    have hstep : ∀ (j : ℕ) (d : FormalDist2 R L),
        ((mulZSubW (R := R) : Module.End R (FormalDist2 R L)) ^ (j + 1)) (derivW2 (R := R) d) =
          derivW2 (R := R) (((mulZSubW (R := R) : Module.End R (FormalDist2 R L)) ^ (j + 1)) d) +
            ((j + 1 : ℕ) : ℤ) •
              (((mulZSubW (R := R) : Module.End R (FormalDist2 R L)) ^ j) d) := by
      intro j d
      induction j generalizing d with
      | zero => simpa using hbase d
      | succ j ihj =>
        have hpow1 : ((mulZSubW (R := R) : Module.End R (FormalDist2 R L)) ^ (j + 1))
            (mulZSubW (R := R) d) =
          ((mulZSubW (R := R) : Module.End R (FormalDist2 R L)) ^ (j + 1 + 1)) d := by
          symm
          rw [pow_succ, mul_apply_eq_comp]
        have hpow0 : ((mulZSubW (R := R) : Module.End R (FormalDist2 R L)) ^ j)
            (mulZSubW (R := R) d) =
          ((mulZSubW (R := R) : Module.End R (FormalDist2 R L)) ^ (j + 1)) d := by
          symm
          rw [pow_succ, mul_apply_eq_comp]
        conv_lhs =>
          rw [pow_succ, mul_apply_eq_comp, hbase d, map_add, ihj (mulZSubW (R := R) d),
            hpow1, hpow0]
        ext ⟨p, q⟩
        simp only [Pi.add_apply, Pi.smul_apply]
        have hcast : ((j + 1 + 1 : ℕ) : ℤ) = ((j + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
        rw [hcast, add_smul, one_smul]
        abel
    have h0 := congr_fun (hstep n (distBracket (R := R) br a b)) (0, k)
    simp only [nthCoeff_def, resZ2_apply, h0, Pi.add_apply, Pi.smul_apply, derivW2_apply,
      deriv1_apply, Nat.add_sub_cancel, Nat.cast_smul_eq_nsmul]

/-- **Proposition 4.7(2) (`\label{p**}`)**: Conformal skew-symmetry for `j`-products:
`a_{(n)} b = -∑_{i ≥ 0} (-1)^{n + i} (1 / i!) ∂^i (b_{(n + i)} a)` for a local pair
`(a(z), b(w))`. -/
theorem distJProd_skew [Algebra ℚ R] (H : HomLieAlgebra R L) {a b : FormalDist1 R L}
    (hab : IsMutualLocal (R := R) H.bracket a b) (n : ℕ) :
    ∃ N : ℕ,
      (∀ i : ℕ, N ≤ i → distJProd (R := R) H.bracket (n + i) b a = 0) ∧
      distJProd (R := R) H.bracket n a b =
        -∑ i ∈ Finset.range N,
          (((-1 : R) ^ (n + i)) * algebraMap ℚ R (Nat.factorial i : ℚ)⁻¹) •
            (((deriv1 (R := R) : Module.End R (FormalDist1 R L)) ^ i)
              (distJProd (R := R) H.bracket (n + i) b a)) := by
  have hba : IsMutualLocal (R := R) H.bracket b a := hab.symm H.skew
  obtain ⟨N₀, hN₀⟩ := hba
  refine ⟨N₀, fun i hi ↦ ?_, ?_⟩
  · rw [distJProd_def]
    exact nthCoeff_eq_zero_of_mulZSubW_pow_eq_zero hN₀ (Nat.le_add_left N₀ n |>.trans
      (Nat.add_le_add_left hi n))
  · have hskew := congr_arg (fun p : ℕ →₀ FormalDist1 R L ↦ (Nat.factorial n : R) • p n)
      (distLambdaBracket_skew H hab)
    rw [Finsupp.neg_apply, smul_neg, distLambdaBracket_apply_eq_smul_distJProd hab n] at hskew
    have hcancel : ∀ x : FormalDist1 R L, (Nat.factorial n : R) •
        (algebraMap ℚ R (Nat.factorial n : ℚ)⁻¹ • x) = x := by
      intro x
      rw [smul_smul]
      have h1 : (Nat.factorial n : R) * algebraMap ℚ R (Nat.factorial n : ℚ)⁻¹ = 1 := by
        have hq : (Nat.factorial n : ℚ) * (Nat.factorial n : ℚ)⁻¹ = 1 := by
          have hpos : (Nat.factorial n : ℚ) ≠ 0 := by positivity
          exact mul_inv_cancel₀ hpos
        have hcast : (Nat.factorial n : R) = algebraMap ℚ R (Nat.factorial n : ℚ) := by simp
        rw [hcast, ← map_mul, hq, map_one]
      rw [h1, one_smul]
    rw [hcancel] at hskew
    rw [hskew]
    congr 1
    have hpoly : distLambdaBracket (R := R) H.bracket b a =
        ∑ k ∈ Finset.range (n + N₀),
          Finsupp.single k
            (algebraMap ℚ R (Nat.factorial k : ℚ)⁻¹ • distJProd (R := R) H.bracket k b a) := by
      rw [distLambdaBracket_def, fourierTransformPoly_eq_sum hN₀]
      have hsub : Finset.range N₀ ⊆ Finset.range (n + N₀) :=
        Finset.range_mono (Nat.le_add_left N₀ n)
      rw [Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [fourierTransform_apply, distJProd_def]
      · intro k _ hk
        have hge : N₀ ≤ k := Nat.not_lt.mp (by simpa [Finset.mem_range] using hk)
        simp [fourierTransform_apply, nthCoeff_eq_zero_of_mulZSubW_pow_eq_zero hN₀ hge]
    rw [hpoly, map_sum, finsupp_sum_apply_at, Finset.smul_sum]
    have hterm : ∀ k ∈ Finset.range (n + N₀),
        (Nat.factorial n : R) •
          (negLambdaSubPartial (deriv1 (R := R))
            (Finsupp.single k (algebraMap ℚ R (Nat.factorial k : ℚ)⁻¹ •
              distJProd (R := R) H.bracket k b a)) n) =
        if hk : n ≤ k then
          (((-1 : R) ^ k) * algebraMap ℚ R (Nat.factorial (k - n) : ℚ)⁻¹) •
            (((deriv1 (R := R) : Module.End R (FormalDist1 R L)) ^ (k - n))
              (distJProd (R := R) H.bracket k b a))
        else 0 := by
      intro k _
      rw [negLambdaSubPartial_single, Finsupp.smul_apply]
      have hcomm : Commute (mulLambda (R := R) : Module.End R (ℕ →₀ FormalDist1 R L))
          (mapCoeff (deriv1 (R := R))) :=
        mulLambda_comm_mapCoeff (R := R) (M := FormalDist1 R L) (deriv1 (R := R))
      have hbin : ∀ (d : ℕ) (v : FormalDist1 R L),
          (((lambdaAddPartial (deriv1 (R := R))) ^ d) (Finsupp.single 0 v)) n =
          if hd : n ≤ d then
            (Nat.choose d n : R) •
              (((deriv1 (R := R) : Module.End R (FormalDist1 R L)) ^ (d - n)) v)
          else 0 := by
        intro d v
        rw [lambdaAddPartial_def, hcomm.add_pow, LinearMap.sum_apply, finsupp_sum_apply_at]
        have hterm_eval : ∀ r : ℕ,
            ((mulLambda (R := R) ^ r) ((mapCoeff (deriv1 (R := R)) ^ (d - r))
              (((Nat.choose d r : ℕ) : Module.End R (ℕ →₀ FormalDist1 R L))
                (Finsupp.single 0 v)))) n =
            if r = n then
              (Nat.choose d n : R) •
                (((deriv1 (R := R) : Module.End R (FormalDist1 R L)) ^ (d - n)) v)
            else 0 := by
          intro r
          change ((mulLambda (R := R) ^ r) ((mapCoeff (deriv1 (R := R)) ^ (d - r))
            ((Nat.choose d r) • Finsupp.single 0 v))) n = _
          rw [map_nsmul, map_nsmul, mapCoeff_pow_single,
            mulLambda_pow_single, Nat.zero_add, Finsupp.nsmul_apply, Finsupp.single_apply]
          by_cases hrn : r = n
          · subst hrn; simp [Nat.cast_smul_eq_nsmul]
          · simp [hrn]
        by_cases hd : n ≤ d
        · simp only [hd, ↓reduceDIte, mul_apply_eq_comp, hterm_eval, Finset.sum_ite_eq',
            Finset.mem_range.mpr (Nat.lt_succ_of_le hd), ↓reduceIte]
        · simp only [hd, ↓reduceDIte, mul_apply_eq_comp, hterm_eval]
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          have hrd : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hrn : r ≠ n := fun h ↦ hd (h ▸ hrd)
          simp [hrn]
      rw [hbin]
      split_ifs with hk
      · have hfac_nat : Nat.factorial n * Nat.choose k n * Nat.factorial (k - n) =
            Nat.factorial k := by
          rw [Nat.mul_comm (Nat.factorial n) (Nat.choose k n)]
          exact Nat.choose_mul_factorial_mul_factorial hk
        have hfac : (Nat.factorial n : R) * (Nat.choose k n : R) *
            algebraMap ℚ R (Nat.factorial k : ℚ)⁻¹ =
            algebraMap ℚ R (Nat.factorial (k - n) : ℚ)⁻¹ := by
          have hq : (Nat.factorial n : ℚ) * (Nat.choose k n : ℚ) *
              (Nat.factorial k : ℚ)⁻¹ = (Nat.factorial (k - n) : ℚ)⁻¹ := by
            have hq_nat : (Nat.factorial n : ℚ) * (Nat.choose k n : ℚ) *
                (Nat.factorial (k - n) : ℚ) = (Nat.factorial k : ℚ) := by
              exact_mod_cast hfac_nat
            have hpos1 : (Nat.factorial (k - n) : ℚ) ≠ 0 := by positivity
            have hpos2 : (Nat.factorial k : ℚ) ≠ 0 := by positivity
            calc
              (Nat.factorial n : ℚ) * (Nat.choose k n : ℚ) * (Nat.factorial k : ℚ)⁻¹ =
                ((Nat.factorial n : ℚ) * (Nat.choose k n : ℚ) * (Nat.factorial (k - n) : ℚ)) *
                  ((Nat.factorial k : ℚ)⁻¹ * (Nat.factorial (k - n) : ℚ)⁻¹) := by field_simp
              _ = (Nat.factorial k : ℚ) *
                    ((Nat.factorial k : ℚ)⁻¹ * (Nat.factorial (k - n) : ℚ)⁻¹) := by rw [hq_nat]
              _ = (Nat.factorial (k - n) : ℚ)⁻¹ := by field_simp
          have hcast : (Nat.factorial n : R) * (Nat.choose k n : R) =
              algebraMap ℚ R ((Nat.factorial n : ℚ) * (Nat.choose k n : ℚ)) := by simp
          rw [hcast, ← map_mul, hq]
        rw [map_smul ((deriv1 (R := R) : Module.End R (FormalDist1 R L)) ^ (k - n)),
          smul_smul, smul_smul, smul_smul]
        congr 1
        calc
          (Nat.factorial n : R) * ((-1 : R) ^ k) * (Nat.choose k n : R) *
              algebraMap ℚ R (Nat.factorial k : ℚ)⁻¹ =
            ((-1 : R) ^ k) * ((Nat.factorial n : R) * (Nat.choose k n : R) *
              algebraMap ℚ R (Nat.factorial k : ℚ)⁻¹) := by ring
          _ = ((-1 : R) ^ k) * algebraMap ℚ R (Nat.factorial (k - n) : ℚ)⁻¹ := by rw [hfac]
      · simp
    rw [Finset.sum_congr rfl hterm]
    have hsplit : Finset.range (n + N₀) = Finset.range n ∪ Finset.Ico n (n + N₀) := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
        Finset.Ico_union_Ico_eq_Ico (Nat.zero_le n) (Nat.le_add_right n N₀)]
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 ↦
      not_lt_of_ge (Finset.mem_Ico.mp hx2).1 (Finset.mem_range.mp hx1))]
    have hlow : ∑ k ∈ Finset.range n,
        (if hk : n ≤ k then
          (((-1 : R) ^ k) * algebraMap ℚ R (Nat.factorial (k - n) : ℚ)⁻¹) •
            (((deriv1 (R := R) : Module.End R (FormalDist1 R L)) ^ (k - n))
              (distJProd (R := R) H.bracket k b a))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [not_le_of_gt (Finset.mem_range.mp hk), ↓reduceDIte]
    rw [hlow, zero_add]
    refine Finset.sum_nbij' (fun k ↦ k - n) (fun i ↦ n + i) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
      exact Finset.mem_range.mpr (by omega)
    · intro i hi
      have hiN : i < N₀ := Finset.mem_range.mp hi
      exact Finset.mem_Ico.mpr ⟨Nat.le_add_right n i, by omega⟩
    · intro k hk
      exact Nat.add_sub_of_le (Finset.mem_Ico.mp hk).1
    · intro i _
      exact Nat.add_sub_cancel_left n i
    · intro k hk
      simp only [(Finset.mem_Ico.mp hk).1, ↓reduceDIte, Nat.add_sub_of_le (Finset.mem_Ico.mp hk).1]

end Props46And47

/-! ### 3. Formal Distribution Hom-Lie Algebras (Definition 4.8 & Example 4.9) -/

section FormalDistHomLie

/-- **Definition 4.8**: A subset `F ⊂ L[[z, z⁻¹]]` is a *local family* of `L`-valued formal
distributions if every pair of elements in `F` is mutually local. -/
def IsLocalFamily {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (br : L →ₗ[R] L →ₗ[R] L) (F : Set (FormalDist1 R L)) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, IsMutualLocal (R := R) br a b

/-- **Definition 4.8**: A *formal distribution Hom-Lie algebra* `(L, F)` consists of a Hom-Lie
algebra `(L, [·, ·], α)` equipped with a local family `F ⊂ L[[z, z⁻¹]]` whose Fourier
coefficients `{a_{(n)} | a ∈ F, n ∈ ℤ}` span `L` over `R`. -/
structure FormalDistHomLieAlgebra (R L : Type*) [CommRing R] [AddCommGroup L] [Module R L]
    extends HomLieAlgebra R L where
  /-- Generating local family `F` of `L`-valued formal distributions. -/
  distFamily : Set (FormalDist1 R L)
  /-- Every pair in `distFamily` is mutually local. -/
  isLocalFamily : IsLocalFamily (R := R) bracket distFamily
  /-- The Fourier coefficients of `distFamily` span `L` over `R`. -/
  span_coeffs : Submodule.span R {v : L | ∃ a ∈ distFamily, ∃ n : ℤ, a n = v} = ⊤

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- **Example 4.9 (`\label{ex4}`)**: For constant distributions `g(z) = ∑_{n ∈ ℤ} g z^{-n-1}` and
`h(w) = ∑_{n ∈ ℤ} h w^{-n-1}`, `[g(z), h(w)] = [g, h](w) δ(z, w)`. -/
theorem distBracket_constDist (br : L →ₗ[R] L →ₗ[R] L) (g h : L) :
    distBracket (R := R) br (constDist (R := R) g) (constDist (R := R) h) =
      mulDeltaDerivW (R := R) (constDist (R := R) (br g h)) 0 := by
  ext ⟨m, n⟩
  simp

/-- **Example 4.9 (`\label{ex4}`)**: Any two constant distributions are mutually local (`N = 1`). -/
theorem isMutualLocal_constDist (br : L →ₗ[R] L →ₗ[R] L) (g h : L) :
    IsMutualLocal (R := R) br (constDist (R := R) g) (constDist (R := R) h) := by
  rw [isMutualLocal_iff, distBracket_constDist]
  exact ⟨1, mulZSubW_pow_mulDeltaDerivW_eq_zero _ (Nat.zero_lt_one)⟩

/-- **Example 4.9 (`\label{ex4}`)**: The family `{g(z) | g ∈ L}` of all constant formal
distributions is a local family. -/
theorem isLocalFamily_range_constDist (br : L →ₗ[R] L →ₗ[R] L) :
    IsLocalFamily (R := R) br (Set.range (constDist (R := R))) := by
  rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
  exact isMutualLocal_constDist br g h

/-- **Example 4.9 (`\label{ex4}`)**: Every Hom-Lie algebra `H` carries a canonical formal
distribution Hom-Lie algebra structure generated by the constant distributions
`F = {g(z) | g ∈ L}`. -/
def constFormalDistHomLieAlgebra (H : HomLieAlgebra R L) : FormalDistHomLieAlgebra R L where
  __ := H
  distFamily := Set.range (constDist (R := R))
  isLocalFamily := isLocalFamily_range_constDist H.bracket
  span_coeffs := by
    rw [eq_top_iff]
    intro v _
    exact Submodule.subset_span ⟨constDist (R := R) v, ⟨v, rfl⟩, 0, rfl⟩

end FormalDistHomLie

/-! ### 4. Conformal Families and Induced Hom-Lie Conformal Algebras (Definition 4.10) -/

section ConformalFamily

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- **Definition 4.10**: A local family `F ⊂ L[[z, z⁻¹]]` over a Hom-Lie algebra `H` is a
*conformal family* if it is closed under all `j`-products `a_{(j)} b` and invariant under the
actions of `∂` and `α`. -/
structure IsConformalFamily (H : HomLieAlgebra R L) (F : Set (FormalDist1 R L)) : Prop where
  /-- Every pair of elements in `F` is mutually local. -/
  local_family : IsLocalFamily (R := R) H.bracket F
  /-- Closure under all `j`-products `a_{(j)} b`. -/
  jProd_mem : ∀ j : ℕ, ∀ a ∈ F, ∀ b ∈ F, distJProd (R := R) H.bracket j a b ∈ F
  /-- Invariance under the formal derivative `∂`. -/
  deriv1_mem : ∀ a ∈ F, deriv1 (R := R) a ∈ F
  /-- Invariance under the twisting map `α`. -/
  alpha_mem : ∀ a ∈ F, alphaDist H a ∈ F

/-- The `R`-linear span `Submodule.span R F` of a conformal family `F` is again a conformal
family. -/
theorem IsConformalFamily.span {H : HomLieAlgebra R L} {F : Set (FormalDist1 R L)}
    (hF : IsConformalFamily H F) :
    IsConformalFamily H (Submodule.span R F : Set (FormalDist1 R L)) where
  local_family a ha b hb := by
    induction ha using Submodule.span_induction with
    | mem x hx =>
      induction hb using Submodule.span_induction with
      | mem y hy => exact hF.local_family x hx y hy
      | zero => exact isMutualLocal_zero_right H.bracket x
      | add u v _ _ ihu ihv => exact ihu.add_right ihv
      | smul r u _ ihu => exact ihu.smul_right r
    | zero => exact isMutualLocal_zero_left H.bracket b
    | add u v _ _ ihu ihv => exact ihu.add_left ihv
    | smul r u _ ihu => exact ihu.smul_left r
  jProd_mem j a ha b hb := by
    induction ha using Submodule.span_induction with
    | mem x hx =>
      induction hb using Submodule.span_induction with
      | mem y hy => exact Submodule.subset_span (hF.jProd_mem j x hx y hy)
      | zero => simp
      | add u v _ _ ihu ihv => simpa using Submodule.add_mem _ ihu ihv
      | smul r u _ ihu => simpa using Submodule.smul_mem _ r ihu
    | zero => simp
    | add u v _ _ ihu ihv => simpa using Submodule.add_mem _ ihu ihv
    | smul r u _ ihu => simpa using Submodule.smul_mem _ r ihu
  deriv1_mem a ha := by
    induction ha using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (hF.deriv1_mem x hx)
    | zero => simp
    | add u v _ _ ihu ihv => simpa using Submodule.add_mem _ ihu ihv
    | smul r u _ ihu => simpa using Submodule.smul_mem _ r ihu
  alpha_mem a ha := by
    induction ha using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (hF.alpha_mem x hx)
    | zero => simp
    | add u v _ _ ihu ihv => simpa using Submodule.add_mem _ ihu ihv
    | smul r u _ ihu => simpa using Submodule.smul_mem _ r ihu

/-- Lift a finitely supported sequence `p : ℕ →₀ V` taking values in a submodule `M ≤ V` to
`ℕ →₀ M`. -/
noncomputable def liftFinsuppSubmodule {V : Type*} [AddCommGroup V]
    [Module R V] (M : Submodule R V) (p : ℕ →₀ V) (hp : ∀ j : ℕ, p j ∈ M) : ℕ →₀ M where
  support := p.support
  toFun j := ⟨p j, hp j⟩
  mem_support_toFun j := by
    simp [Subtype.ext_iff]

@[simp]
theorem liftFinsuppSubmodule_apply {V : Type*} [AddCommGroup V]
    [Module R V] (M : Submodule R V) (p : ℕ →₀ V) (hp : ∀ j : ℕ, p j ∈ M) (j : ℕ) :
    liftFinsuppSubmodule M p hp j = ⟨p j, hp j⟩ := rfl

/-- **Construction after Definition 4.10 (lines 801–806)**: Any `R`-submodule
`M ≤ FormalDist1 R L` forming a conformal family over a Hom-Lie algebra `H` inherits a
`HomLieConformalAlgebra R M` structure with `∂ = ∂_z`, `α` acting coefficientwise, and
`[a_λ b] = F^λ_{z, w}[a(z), b(w)]`. -/
noncomputable def IsConformalFamily.toHomLieConformalAlgebra [Algebra ℚ R]
    {H : HomLieAlgebra R L} {M : Submodule R (FormalDist1 R L)}
    (hM : IsConformalFamily H (M : Set (FormalDist1 R L))) :
    HomLieConformalAlgebra R M where
  partialOp := (deriv1 (R := R)).restrict fun a ha ↦ hM.deriv1_mem a ha
  α := (alphaDist H).restrict fun a ha ↦ hM.alpha_mem a ha
  bracket :=
    { toFun := fun a ↦
        { toFun := fun b ↦
            liftFinsuppSubmodule M (distLambdaBracket (R := R) H.bracket a.1 b.1) fun j ↦ by
              rw [distLambdaBracket_apply_eq_smul_distJProd (hM.local_family a.1 a.2 b.1 b.2) j]
              exact M.smul_mem _ (hM.jProd_mem j a.1 a.2 b.1 b.2)
          map_add' := fun b₁ b₂ ↦ by
            ext j
            simp only [liftFinsuppSubmodule_apply, Submodule.coe_add, Finsupp.add_apply]
            have h1 := hM.local_family a.1 a.2 b₁.1 b₁.2
            have h2 := hM.local_family a.1 a.2 b₂.1 b₂.2
            rw [distLambdaBracket_add_right h1 h2, Finsupp.add_apply]
          map_smul' := fun r b ↦ by
            ext j
            simp only [liftFinsuppSubmodule_apply, Submodule.coe_smul, RingHom.id_apply,
              Finsupp.smul_apply]
            have hb := hM.local_family a.1 a.2 b.1 b.2
            rw [distLambdaBracket_smul_right r hb, Finsupp.smul_apply] }
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦ by
        ext j
        simp only [LinearMap.coe_mk, AddHom.coe_mk, liftFinsuppSubmodule_apply, Submodule.coe_add,
          LinearMap.add_apply, Finsupp.add_apply]
        have h1 := hM.local_family a₁.1 a₁.2 b.1 b.2
        have h2 := hM.local_family a₂.1 a₂.2 b.1 b.2
        rw [distLambdaBracket_add_left h1 h2, Finsupp.add_apply]
      map_smul' := fun r a ↦ LinearMap.ext fun b ↦ by
        ext j
        simp only [LinearMap.coe_mk, AddHom.coe_mk, liftFinsuppSubmodule_apply, Submodule.coe_smul,
          RingHom.id_apply, LinearMap.smul_apply, Finsupp.smul_apply]
        have ha := hM.local_family a.1 a.2 b.1 b.2
        rw [distLambdaBracket_smul_left r ha, Finsupp.smul_apply] }
  alpha_comm_partial := by
    ext a x
    exact congr_fun (LinearMap.congr_fun (alphaDist_comm_deriv1 H) a.1) x
  partial_bracket a b := by
    ext j
    simp only [LinearMap.coe_mk, AddHom.coe_mk, liftFinsuppSubmodule_apply,
      LinearMap.restrict_apply, Finsupp.neg_apply, Submodule.coe_neg]
    have hab := hM.local_family a.1 a.2 b.1 b.2
    rw [distLambdaBracket_deriv1_left hab, Finsupp.neg_apply]
    cases j with
    | zero => simp [mulLambda_apply_zero]
    | succ j => simp [mulLambda_apply_succ]
  skew a b := by
    ext j
    simp only [LinearMap.coe_mk, AddHom.coe_mk, liftFinsuppSubmodule_apply, Finsupp.neg_apply,
      Submodule.coe_neg]
    have hab := hM.local_family a.1 a.2 b.1 b.2
    rw [distLambdaBracket_skew H hab, Finsupp.neg_apply]
    congr 1
    have hcomm : ∀ (p : ℕ →₀ M) (k : ℕ),
        ((negLambdaSubPartial ((deriv1 (R := R)).restrict fun x hx ↦ hM.deriv1_mem x hx) p) k :
          FormalDist1 R L) =
        (negLambdaSubPartial (deriv1 (R := R)) (p.mapRange Subtype.val rfl)) k := by
      intro p
      induction p using Finsupp.induction_linear with
      | zero => intro k; simp
      | add p₁ p₂ hp₁ hp₂ =>
        intro k
        rw [Finsupp.mapRange_add (fun _ _ ↦ rfl), map_add, map_add, Finsupp.add_apply,
          Finsupp.add_apply, Submodule.coe_add, hp₁, hp₂]
      | single i u =>
        induction i generalizing u with
        | zero =>
          intro k
          by_cases hk : 0 = k
          · subst hk; simp
          · simp [hk]
        | succ i ihi =>
          intro k
          have hmul_map : ((Finsupp.single (i + 1) u).mapRange Subtype.val rfl) =
              mulLambda (R := R) ((Finsupp.single i u).mapRange Subtype.val rfl) := by
            ext r; simp [Finsupp.single_apply]
          rw [← mulLambda_single (R := R), negLambdaSubPartial_mulLambda, Finsupp.neg_apply,
            Submodule.coe_neg, lambdaAddPartial_apply, Finsupp.add_apply,
            Submodule.coe_add (R := R), mapCoeff_apply, LinearMap.restrict_apply,
            mulLambda_single (R := R), hmul_map, negLambdaSubPartial_mulLambda,
            Finsupp.neg_apply, lambdaAddPartial_apply, Finsupp.add_apply, mapCoeff_apply]
          cases k with
          | zero =>
            rw [mulLambda_apply_zero, mulLambda_apply_zero]
            simp only [ZeroMemClass.coe_zero, zero_add, ihi u 0]
          | succ k =>
            rw [mulLambda_apply_succ, mulLambda_apply_succ]
            simp only [ihi u k, ihi u (k + 1)]
    have hmap : ∀ (p : ℕ →₀ FormalDist1 R L) (hpM : ∀ k : ℕ, p k ∈ M),
        (liftFinsuppSubmodule M p hpM).mapRange Subtype.val rfl = p := by
      intro p _; ext k; rfl
    rw [hcomm, hmap]
  hom_jacobi a b c := by
    have hab := hM.local_family a.1 a.2 b.1 b.2
    have hbc := hM.local_family b.1 b.2 c.1 c.2
    have hac := hM.local_family a.1 a.2 c.1 c.2
    have h1 : ∀ j : ℕ, IsMutualLocal (R := R) H.bracket (alphaDist H a.1)
        (distLambdaBracket (R := R) H.bracket b.1 c.1 j) := by
      intro j
      rw [distLambdaBracket_apply_eq_smul_distJProd hbc j]
      exact (hM.local_family _ (hM.alpha_mem a.1 a.2) _
        (hM.jProd_mem j b.1 b.2 c.1 c.2)).smul_right _
    have h2 : ∀ j : ℕ, IsMutualLocal (R := R) H.bracket
        (distLambdaBracket (R := R) H.bracket a.1 b.1 j) (alphaDist H c.1) := by
      intro j
      rw [distLambdaBracket_apply_eq_smul_distJProd hab j]
      exact (hM.local_family _ (hM.jProd_mem j a.1 a.2 b.1 b.2) _
        (hM.alpha_mem c.1 c.2)).smul_left _
    have h3 : ∀ j : ℕ, IsMutualLocal (R := R) H.bracket (alphaDist H b.1)
        (distLambdaBracket (R := R) H.bracket a.1 c.1 j) := by
      intro j
      rw [distLambdaBracket_apply_eq_smul_distJProd hac j]
      exact (hM.local_family _ (hM.alpha_mem b.1 b.2) _
        (hM.jProd_mem j a.1 a.2 c.1 c.2)).smul_right _
    have hj := distLambdaBracket_hom_jacobi H hab hbc hac h1 h2 h3
    ext n m x
    have hnm := congr_arg (fun p : ℕ →₀ (ℕ →₀ FormalDist1 R L) ↦ p n m) hj
    rw [Finsupp.add_apply] at hnm
    simp only [Finsupp.add_apply, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul,
      homJacobiTerm1_def, homJacobiTerm2_def, homJacobiTerm3_def, flipBiPoly_apply,
      substLambdaAddMu_apply, mapCoeff_apply, LinearMap.flip_apply, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.restrict_apply, liftFinsuppSubmodule_apply,
      Finsupp.mapRange_apply] at hnm ⊢
    exact congr_fun hnm x

end ConformalFamily

/-! ### 5. Current-Like Hom-Lie Conformal Algebras (Example 4.11) -/

section CurrentConformal

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- Loop Hom-Lie bracket `[u ⊗ t^m, v ⊗ t^n] = [u, v] ⊗ t^{m + n}` on `ℤ →₀ L`
(representing `L ⊗_R R[t, t⁻¹]`). -/
noncomputable def loopBracket (H : HomLieAlgebra R L) :
    (ℤ →₀ L) →ₗ[R] (ℤ →₀ L) →ₗ[R] (ℤ →₀ L) :=
  Finsupp.lsum R fun m ↦
    { toFun := fun u ↦
        Finsupp.lsum R fun n ↦
          { toFun := fun v ↦ Finsupp.single (m + n) (H.bracket u v)
            map_add' := fun _ _ ↦ by simp [map_add, Finsupp.single_add]
            map_smul' := fun r _ ↦ by simp [map_smul, Finsupp.smul_single] }
      map_add' := fun _ _ ↦ LinearMap.ext fun q ↦ by
        induction q using Finsupp.induction_linear with
        | zero => simp
        | add q₁ q₂ hq₁ hq₂ =>
          simp only [map_add, LinearMap.add_apply] at hq₁ hq₂ ⊢
          rw [hq₁, hq₂]
        | single n v =>
          simp only [Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
            map_add, Finsupp.single_add]
      map_smul' := fun r _ ↦ LinearMap.ext fun q ↦ by
        induction q using Finsupp.induction_linear with
        | zero => simp
        | add q₁ q₂ hq₁ hq₂ => simp only [map_add, LinearMap.smul_apply, hq₁, hq₂]
        | single n v => simp [map_smul, Finsupp.smul_single] }

@[simp]
theorem loopBracket_single_single (H : HomLieAlgebra R L) (m n : ℤ) (u v : L) :
    loopBracket H (Finsupp.single m u) (Finsupp.single n v) =
      Finsupp.single (m + n) (H.bracket u v) := by
  simp [loopBracket]

/-- Twisting endomorphism `α(u ⊗ t^m) = α(u) ⊗ t^m` on the loop space `ℤ →₀ L`. -/
noncomputable def loopAlpha (H : HomLieAlgebra R L) : (ℤ →₀ L) →ₗ[R] (ℤ →₀ L) :=
  Finsupp.mapRange.linearMap H.α

@[simp]
theorem loopAlpha_single (H : HomLieAlgebra R L) (m : ℤ) (u : L) :
    loopAlpha H (Finsupp.single m u) = Finsupp.single m (H.α u) := by
  ext k; simp [loopAlpha, Finsupp.single_apply]

/-- **Example 4.11**: Loop Hom-Lie algebra `(L ⊗_R R[t, t⁻¹], [·, ·], α)` modeled on `ℤ →₀ L`. -/
noncomputable def loopHomLieAlgebra (H : HomLieAlgebra R L) : HomLieAlgebra R (ℤ →₀ L) where
  bracket := loopBracket H
  α := loopAlpha H
  skew x y := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]; abel
    | single m u =>
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y₁ y₂ hy₁ hy₂ => simp [hy₁, hy₂]; abel
      | single n v =>
        rw [loopBracket_single_single, loopBracket_single_single, add_comm m n, H.skew u v,
          Finsupp.single_neg]
  hom_jacobi x y z := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ =>
      have h := congr_arg₂ (· + ·) hx₁ hx₂; rw [add_zero] at h
      rw [← h]; simp only [map_add, LinearMap.add_apply]; abel
    | single m u =>
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y₁ y₂ hy₁ hy₂ =>
        have h := congr_arg₂ (· + ·) hy₁ hy₂; rw [add_zero] at h
        rw [← h]; simp only [map_add, LinearMap.add_apply]; abel
      | single n v =>
        induction z using Finsupp.induction_linear with
        | zero => simp
        | add z₁ z₂ hz₁ hz₂ =>
          have h := congr_arg₂ (· + ·) hz₁ hz₂; rw [add_zero] at h
          rw [← h]; simp only [map_add, LinearMap.add_apply]; abel
        | single k w =>
          simp only [loopAlpha_single, loopBracket_single_single]
          have h2 : n + k + m = m + n + k := by ring
          have h3 : k + m + n = m + n + k := by ring
          rw [h2, h3, ← Finsupp.single_add, ← Finsupp.single_add, H.hom_jacobi u v w,
            Finsupp.single_zero]

/-- Formal distribution `u(z) = ∑_{n ∈ ℤ} (u ⊗ t^n) z^{-n-1}` associated to `u ∈ L` in the
loop Hom-Lie algebra `ℤ →₀ L`. -/
noncomputable def loopDist (u : L) : FormalDist1 R (ℤ →₀ L) :=
  fun n ↦ Finsupp.single n u
omit [CommRing R] [Module R L] in
@[simp]
theorem loopDist_apply (u : L) (n : ℤ) : loopDist (R := R) u n = Finsupp.single n u := rfl

/-- **Example 4.11 (`\eqref{820-822}`)**: In the loop Hom-Lie algebra,
`[u(z), v(w)] = [u, v](w) δ(z, w)`. -/
theorem distBracket_loopDist (H : HomLieAlgebra R L) (u v : L) :
    distBracket (R := R) (loopBracket H) (loopDist u) (loopDist v) =
      mulDeltaDerivW (R := R) (loopDist (H.bracket u v)) 0 := by
  ext ⟨m, n⟩; simp

/-- Any two loop formal distributions `u(z)` and `v(w)` are mutually local (`N = 1`). -/
theorem isMutualLocal_loopDist (H : HomLieAlgebra R L) (u v : L) :
    IsMutualLocal (R := R) (loopBracket H) (loopDist u) (loopDist v) := by
  rw [isMutualLocal_iff, distBracket_loopDist]
  exact ⟨1, mulZSubW_pow_mulDeltaDerivW_eq_zero _ Nat.zero_lt_one⟩

/-- **Example 4.11**: `0`-th product `u_{(0)} v = [u, v]` of loop formal distributions. -/
theorem distJProd_loopDist_zero (H : HomLieAlgebra R L) (u v : L) :
    distJProd (R := R) (loopBracket H) 0 (loopDist u) (loopDist v) = loopDist (H.bracket u v) := by
  rw [distJProd_def, distBracket_loopDist, nthCoeff_mulDeltaDerivW]; simp

/-- **Example 4.11**: Higher `j`-products `u_{(j + 1)} v = 0` of loop formal distributions. -/
theorem distJProd_loopDist_succ (H : HomLieAlgebra R L) (j : ℕ) (u v : L) :
    distJProd (R := R) (loopBracket H) (j + 1) (loopDist u) (loopDist v) = 0 := by
  rw [distJProd_def, distBracket_loopDist, nthCoeff_mulDeltaDerivW]; simp

/-- **Example 4.11 (`\eqref{1111}`)**: `λ`-bracket `[u_λ v] = [u, v]` of loop formal
distributions. -/
theorem distLambdaBracket_loopDist [Algebra ℚ R] (H : HomLieAlgebra R L) (u v : L) :
    distLambdaBracket (R := R) (loopBracket H) (loopDist u) (loopDist v) =
      Finsupp.single 0 (loopDist (H.bracket u v)) := by
  rw [distLambdaBracket_def, distBracket_loopDist, fourierTransformPoly_mulDeltaDerivW]

/-- Generator `λ`-bracket `[u_λ v] = [u, v]` on `L` for the current-like Hom-Lie conformal
algebra (`\eqref{1111}`). -/
noncomputable def currentGeneratorBracket (H : HomLieAlgebra R L) :
    L →ₗ[R] L →ₗ[R] (ℕ →₀ FreeDiffModule R L) where
  toFun u :=
    { toFun := fun v ↦ Finsupp.single 0 (Finsupp.single 0 (H.bracket u v))
      map_add' := fun _ _ ↦ by simp [map_add, Finsupp.single_add]
      map_smul' := fun r _ ↦ by simp [map_smul, Finsupp.smul_single] }
  map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_add, Finsupp.single_add]
  map_smul' := fun r _ ↦ LinearMap.ext fun _ ↦ by simp [map_smul, Finsupp.smul_single]

@[simp]
theorem currentGeneratorBracket_apply (H : HomLieAlgebra R L) (u v : L) :
    currentGeneratorBracket H u v = Finsupp.single 0 (Finsupp.single 0 (H.bracket u v)) := rfl

/-- **Example 4.11 (`\label{1111}`, `\label{lamda22+2}`, `\label{lamda22+2a}`)**: The
*current-like Hom-Lie conformal algebra* `Cur(L) = R[∂] ⊗_R L` associated to any Hom-Lie algebra
`(L, [·, ·], α)`, with `[u_λ v] = [u, v]`, `[f(∂)u_λ h(∂)v] = f(-λ)h(∂ + λ)[u_λ v]`, and
`α(f(∂)u) = f(∂)α(u)`. -/
noncomputable def currentHomLieConformalAlgebra (H : HomLieAlgebra R L) :
    HomLieConformalAlgebra R (FreeDiffModule R L) :=
  FreeDiffModule.homLieConformalAlgebraOfGenerators (currentGeneratorBracket H) H.α
    (fun u v ↦ by simp [H.skew u v, Finsupp.single_neg])
    (fun u v w ↦ by
      ext n m a
      simp only [homJacobiTerm1_def, homJacobiTerm2_def, homJacobiTerm3_def,
        FreeDiffModule.extendBracket_zero_zero, FreeDiffModule.extendAlpha_single,
        currentGeneratorBracket_apply, mapCoeff_single, LinearMap.flip_apply,
        substLambdaAddMu_single_single, flipBiPoly_single_single, Finsupp.add_apply]
      by_cases hn : 0 = n <;> by_cases hm : 0 = m
      · subst hn; subst hm
        simp only [Finsupp.single_apply, ↓reduceIte,
          Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self, Nat.choose_self,
          Nat.cast_one, one_smul]
        by_cases ha : 0 = a
        · subst ha
          simp only [↓reduceIte]
          have hj := H.hom_jacobi u v w
          have h1 : H.bracket (H.α u) (H.bracket v w) = -H.bracket (H.bracket v w) (H.α u) :=
            H.skew _ _
          have h3 : H.bracket (H.α v) (H.bracket u w) = H.bracket (H.bracket w u) (H.α v) := by
            rw [H.skew (H.α v) (H.bracket u w), H.skew u w, map_neg, LinearMap.neg_apply, neg_neg]
          rw [h1, h3]
          calc
            -H.bracket (H.bracket v w) (H.α u) =
              -(H.bracket (H.bracket u v) (H.α w) + H.bracket (H.bracket v w) (H.α u) +
                H.bracket (H.bracket w u) (H.α v)) +
              H.bracket (H.bracket u v) (H.α w) + H.bracket (H.bracket w u) (H.α v) := by abel
            _ = H.bracket (H.bracket u v) (H.α w) + H.bracket (H.bracket w u) (H.α v) := by
              rw [hj, neg_zero, zero_add]
        · simp [ha]
      · subst hn; simp [hm]
      · subst hm; simp [hn]
      · simp [hn])

@[simp]
theorem currentHomLieConformalAlgebra_partialOp (H : HomLieAlgebra R L) :
    (currentHomLieConformalAlgebra H).partialOp = FreeDiffModule.partialOp := rfl

@[simp]
theorem currentHomLieConformalAlgebra_α (H : HomLieAlgebra R L) :
    (currentHomLieConformalAlgebra H).α = FreeDiffModule.extendAlpha H.α := rfl

@[simp]
theorem currentHomLieConformalAlgebra_bracket_single_zero (H : HomLieAlgebra R L) (u v : L) :
    (currentHomLieConformalAlgebra H).bracket (Finsupp.single 0 u) (Finsupp.single 0 v) =
      Finsupp.single 0 (Finsupp.single 0 (H.bracket u v)) :=
  FreeDiffModule.extendBracket_zero_zero (currentGeneratorBracket H) u v

/-- Sesquilinear extension formula `\eqref{lamda22+2}` on monomials `∂^m u` and `∂^n v` in the
current-like Hom-Lie conformal algebra. -/
theorem currentHomLieConformalAlgebra_bracket_single_single (H : HomLieAlgebra R L)
    (m n : ℕ) (u v : L) :
    (currentHomLieConformalAlgebra H).bracket (Finsupp.single m u) (Finsupp.single n v) =
      ((-1 : R) ^ m) •
        ((mulLambda (R := R) : Module.End R (ℕ →₀ FreeDiffModule R L)) ^ m)
          (((lambdaAddPartial (FreeDiffModule.partialOp (R := R))) ^ n)
            (Finsupp.single 0 (Finsupp.single 0 (H.bracket u v)))) :=
  FreeDiffModule.extendBracket_single_single (currentGeneratorBracket H) m n u v

end CurrentConformal
end Papers.arxiv_1401_3610
