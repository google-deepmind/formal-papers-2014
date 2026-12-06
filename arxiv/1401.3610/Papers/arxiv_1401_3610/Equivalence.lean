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

public import Mathlib.Algebra.Algebra.Rat
public import Papers.arxiv_1401_3610.Affinization
public import Papers.arxiv_1401_3610.FreeConformal

/-!
# Equivalence of Hom Gel'fand–Dorfman Bialgebras and Degree-2 Hom-Lie Conformal Algebras

Formalizes the formal distribution realization of the affinization bracket (`\eqref{re-aff}`–
`\eqref{j-product2}`) and Theorem 5.2 (`\label{main}`, `\label{*}`, `\label{**}`) from Section 5
of Lamei Yuan, *Hom Gel'fand-Dorfman bialgebras and Hom-Lie conformal algebras*
(`arXiv:1401.3610v1`), showing that `(𝒜, [·, ·], ∘, α)` is a Hom Gel'fand–Dorfman bialgebra if and
only if `(ℛ_𝒜 = R[∂] ⊗_R 𝒜, [·_λ·], α)` (and its `FreeDiffModule R A` counterpart) is a Hom-Lie
conformal algebra of degree `2` on generators.

## Main declarations

- `Papers.«arxiv-1401.3610».AffFormalDist1`,
  `Papers.«arxiv-1401.3610».AffFormalDist2`,
  `Papers.«arxiv-1401.3610».affDeriv1`,
  `Papers.«arxiv-1401.3610».affMulZSubW`,
  `Papers.«arxiv-1401.3610».affMulDeltaDeriv0`,
  `Papers.«arxiv-1401.3610».affMulDeltaDeriv1`,
  `Papers.«arxiv-1401.3610».affGenDist`,
  `Papers.«arxiv-1401.3610».affCommDist`,
  `Papers.«arxiv-1401.3610».affCommDist_eq_mulDeltaDeriv`,
  `Papers.«arxiv-1401.3610».affMulZSubW_sq_affCommDist_eq_zero`,
  `Papers.«arxiv-1401.3610».affFourierTransform_affCommDist_swap`,
  `Papers.«arxiv-1401.3610».affCommJProd`:
  affinization generating formal distributions, delta-distribution expansion, locality, formal
  Fourier transform, and `j`-product identities (`\eqref{re-aff}`–`\eqref{j-product2}`).
- `Papers.«arxiv-1401.3610».homGDGenBracket`,
  `Papers.«arxiv-1401.3610».polyDiffPartial`,
  `Papers.«arxiv-1401.3610».polyDiffAlpha`,
  `Papers.«arxiv-1401.3610».polyDiffBracket`:
  generator `λ`-bracket (`\eqref{**}`) and transport to `ℛ_𝒜 = Polynomial R ⊗[R] A`
  (`\eqref{*}`).
- `Papers.«arxiv-1401.3610».homGDEq1`–`Papers.«arxiv-1401.3610».homGDEq10`,
  `Papers.«arxiv-1401.3610».homJacobi_gen_iff_eqs`:
  the 10 coefficient equations (`\eqref{ee1}`–`\eqref{ee10}`) of the generator conformal
  Hom-Jacobi identity.
- `Papers.«arxiv-1401.3610».IsGeneratorDegreeLe`,
  `Papers.«arxiv-1401.3610».IsTensorGeneratorDegreeLe`,
  `Papers.«arxiv-1401.3610».HomGelfandDorfmanBialgebra.toFreeHomLieConformalAlgebra`,
  `Papers.«arxiv-1401.3610».HomGelfandDorfmanBialgebra.toHomLieConformalAlgebra`,
  `Papers.«arxiv-1401.3610».homGelfandDorfmanBialgebraOfFreeConformal`,
  `Papers.«arxiv-1401.3610».homGelfandDorfmanBialgebraOfConformal`,
  `Papers.«arxiv-1401.3610».isHomGD_iff_isFreeHomLieConformal_deg_two`,
  `Papers.«arxiv-1401.3610».isHomGD_iff_isHomLieConformal_deg_two`:
  Theorem 5.2 (`\label{main}`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:1401.3610v1`):
- Sec. 5, `\eqref{re-aff}`–`\eqref{j-product2}`: `affGenDist`, `affCommDist`,
  `affCommDist_eq_mulDeltaDeriv`, `affMulZSubW_sq_affCommDist_eq_zero`,
  `affFourierTransform_affCommDist_swap`, `affCommJProd`.
- Sec. 5, Thm. 5.2 (`\label{main}`, `\label{*}`, `\label{**}`, `\eqref{ee1}`–`\eqref{ee10}`):
  `homGDGenBracket`, `polyDiffAlpha`, `polyDiffBracket`, `homGDEq1`–`homGDEq10`,
  `homJacobi_gen_iff_eqs`, `HomGelfandDorfmanBialgebra.toHomLieConformalAlgebra`,
  `homGelfandDorfmanBialgebraOfConformal`, `isHomGD_iff_isHomLieConformal_deg_two`.
-/

@[expose] public section

namespace Papers.arxiv_1401_3610

open Finsupp Finset
open scoped TensorProduct

/-! ### 1. Affinization Formal Distributions, Locality, and `j`-Products
(`\eqref{re-aff}`–`\eqref{j-product2}`) -/

/-- A `V`-valued formal distribution `a(z) = ∑_{m ∈ ℤ} a_{(m)} z^{-m-1}` in one variable. -/
abbrev AffFormalDist1 (V : Type*) := ℤ → V

/-- A `V`-valued formal distribution `a(z₁, z₂) = ∑_{m, n ∈ ℤ} a_{(m, n)} z₁^{-m-1} z₂^{-n-1}`
in two variables. -/
abbrev AffFormalDist2 (V : Type*) := ℤ × ℤ → V

section AffinizationDistributions

section BasicDist

variable {A : Type*}

/-- Multiplication by `z₁ - z₂` on 2-variable formal distributions:
`((z₁ - z₂) a)_{(m, n)} = a_{(m + 1, n)} - a_{(m, n + 1)}`. -/
def affMulZSubW [Sub A] (a : AffFormalDist2 A) : AffFormalDist2 A :=
  fun p ↦ a (p.1 + 1, p.2) - a (p.1, p.2 + 1)

@[simp]
theorem affMulZSubW_apply [Sub A] (a : AffFormalDist2 A) (m n : ℤ) :
    affMulZSubW a (m, n) = a (m + 1, n) - a (m, n + 1) := rfl

/-- Product `c(z₂) δ(z₁, z₂)` in 2-variable coordinates `(m, n) ↦ c_{(m + n)}`. -/
def affMulDeltaDeriv0 (c : AffFormalDist1 A) : AffFormalDist2 A :=
  fun p ↦ c (p.1 + p.2)

@[simp]
theorem affMulDeltaDeriv0_apply (c : AffFormalDist1 A) (m n : ℤ) :
    affMulDeltaDeriv0 c (m, n) = c (m + n) := rfl

/-- Formal derivative `(∂_z a)(z) = ∑_{m ∈ ℤ} (-m) a_{(m-1)} z^{-m-1}` in one variable. -/
def affDeriv1 [AddCommGroup A] (a : AffFormalDist1 A) : AffFormalDist1 A :=
  fun m ↦ (-m : ℤ) • a (m - 1)

@[simp]
theorem affDeriv1_apply [AddCommGroup A] (a : AffFormalDist1 A) (m : ℤ) :
    affDeriv1 a m = (-m : ℤ) • a (m - 1) := rfl

/-- Product `c(z₂) ∂_{z₂} δ(z₁, z₂)` in 2-variable coordinates `(m, n) ↦ m • c_{(m + n - 1)}`. -/
def affMulDeltaDeriv1 [AddCommGroup A] (c : AffFormalDist1 A) : AffFormalDist2 A :=
  fun p ↦ p.1 • c (p.1 + p.2 - 1)

@[simp]
theorem affMulDeltaDeriv1_apply [AddCommGroup A] (c : AffFormalDist1 A) (m n : ℤ) :
    affMulDeltaDeriv1 c (m, n) = m • c (m + n - 1) := rfl

theorem affMulZSubW_affMulDeltaDeriv0 [AddCommGroup A] (c : AffFormalDist1 A) :
    affMulZSubW (affMulDeltaDeriv0 c) = 0 := by
  ext ⟨m, n⟩
  simp only [affMulZSubW_apply, affMulDeltaDeriv0_apply, Pi.zero_apply]
  have h : m + 1 + n = m + (n + 1) := by ring
  rw [h, sub_self]

theorem affMulZSubW_affMulDeltaDeriv1 [AddCommGroup A] (c : AffFormalDist1 A) :
    affMulZSubW (affMulDeltaDeriv1 c) = affMulDeltaDeriv0 c := by
  ext ⟨m, n⟩
  simp only [affMulZSubW_apply, affMulDeltaDeriv1_apply, affMulDeltaDeriv0_apply]
  have h1 : m + 1 + n - 1 = m + n := by ring
  have h2 : m + (n + 1) - 1 = m + n := by ring
  rw [h1, h2, add_smul, one_smul, add_sub_cancel_left]

end BasicDist

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Generating `ℒ(A)`-valued formal distribution `u(z) = ∑_{m ∈ ℤ} (u ⊗ t^m) z^{-m-1}`
(`\eqref{ge}`) for `u ∈ A`. -/
noncomputable def affGenDist (u : A) : AffFormalDist1 (A ⊗[R] LaurentPolynomial R) :=
  fun m ↦ u ⊗ₜ[R] LaurentPolynomial.T m

@[simp]
theorem affGenDist_apply (u : A) (m : ℤ) :
    affGenDist (R := R) u m = u ⊗ₜ[R] LaurentPolynomial.T m := rfl

/-- Generating `(ℤ →₀ A)`-valued formal distribution `u(z) = ∑_{m ∈ ℤ} u[m] z^{-m-1}`
for `u ∈ A`. -/
noncomputable def affGenDistFinsupp (u : A) : AffFormalDist1 (ℤ →₀ A) :=
  fun m ↦ Finsupp.single m u

@[simp]
theorem affGenDistFinsupp_apply (u : A) (m : ℤ) :
    affGenDistFinsupp u m = Finsupp.single m u := rfl

theorem affTensorEquiv_affGenDist (u : A) (m : ℤ) :
    affTensorEquiv (affGenDist (R := R) u m) = affGenDistFinsupp u m :=
  affTensorEquiv_tmul_T u m

/-- Two-variable commutator formal distribution `[u(z₁), v(z₂)] = ∑_{m, n ∈ ℤ} [u[m], v[n]]
z₁^{-m-1} z₂^{-n-1}` in `ℒ(A)`. -/
noncomputable def affCommDist (br mul : A →ₗ[R] A →ₗ[R] A) (u v : A) :
    AffFormalDist2 (A ⊗[R] LaurentPolynomial R) :=
  fun p ↦ affBracket br mul (affGenDist (R := R) u p.1) (affGenDist (R := R) v p.2)

@[simp]
theorem affCommDist_apply (br mul : A →ₗ[R] A →ₗ[R] A) (u v : A) (m n : ℤ) :
    affCommDist br mul u v (m, n) =
      affBracket br mul (u ⊗ₜ[R] LaurentPolynomial.T m) (v ⊗ₜ[R] LaurentPolynomial.T n) := rfl

/-- Mode expansion (`\eqref{re-aff}`):
`[u[m], v[n]] = [u, v][m + n] + m (u ∘ v)[m + n - 1] - n (v ∘ u)[m + n - 1]`. -/
theorem affCommDist_apply_eq (br mul : A →ₗ[R] A →ₗ[R] A) (u v : A) (m n : ℤ) :
    affCommDist br mul u v (m, n) =
      affGenDist (R := R) (br u v) (m + n) +
        (m : R) • affGenDist (R := R) (mul u v) (m + n - 1) -
        (n : R) • affGenDist (R := R) (mul v u) (m + n - 1) :=
  affBracket_tmul_T br mul u v m n

/-- **Delta-distribution expansion (`\eqref{dis}`)**:
`[u(z₁), v(z₂)] = [u, v](z₂) δ(z₁, z₂) + ∂_{z₂}(v ∘ u)(z₂) δ(z₁, z₂) +
(u ∘ v + v ∘ u)(z₂) ∂_{z₂} δ(z₁, z₂)`. -/
theorem affCommDist_eq_mulDeltaDeriv (br mul : A →ₗ[R] A →ₗ[R] A) (u v : A) :
    affCommDist br mul u v =
      affMulDeltaDeriv0 (affGenDist (R := R) (br u v)) +
        affMulDeltaDeriv0 (affDeriv1 (affGenDist (R := R) (mul v u))) +
        affMulDeltaDeriv1 (affGenDist (R := R) (mul u v + mul v u)) := by
  ext ⟨m, n⟩
  rw [affCommDist_apply_eq]
  simp only [Pi.add_apply, affMulDeltaDeriv0_apply, affDeriv1_apply, affMulDeltaDeriv1_apply,
    affGenDist_apply, TensorProduct.add_tmul, smul_add, ← Int.cast_smul_eq_zsmul R,
    Int.cast_neg, Int.cast_add, neg_add, add_smul, neg_smul, sub_eq_add_neg]
  abel

/-- Swapped-argument delta-distribution expansion (`\eqref{dis}` for `[v(z₁), u(z₂)]`):
`[v(z₁), u(z₂)] = [v, u](z₂) δ(z₁, z₂) + ∂_{z₂}(u ∘ v)(z₂) δ(z₁, z₂) +
(u ∘ v + v ∘ u)(z₂) ∂_{z₂} δ(z₁, z₂)`. -/
theorem affCommDist_swap_eq_mulDeltaDeriv (br mul : A →ₗ[R] A →ₗ[R] A) (u v : A) :
    affCommDist br mul v u =
      affMulDeltaDeriv0 (affGenDist (R := R) (br v u)) +
        affMulDeltaDeriv0 (affDeriv1 (affGenDist (R := R) (mul u v))) +
        affMulDeltaDeriv1 (affGenDist (R := R) (mul u v + mul v u)) := by
  rw [affCommDist_eq_mulDeltaDeriv br mul v u, add_comm (mul v u) (mul u v)]

/-- **Locality**: `(z₁ - z₂)^2 [u(z₁), v(z₂)] = 0` for all `u, v ∈ A`. -/
theorem affMulZSubW_sq_affCommDist_eq_zero (br mul : A →ₗ[R] A →ₗ[R] A) (u v : A) :
    (affMulZSubW^[2]) (affCommDist br mul u v) = 0 := by
  rw [affCommDist_eq_mulDeltaDeriv]
  have hstep1 :
      affMulZSubW
        (affMulDeltaDeriv0 (affGenDist (R := R) (br u v)) +
          affMulDeltaDeriv0 (affDeriv1 (affGenDist (R := R) (mul v u))) +
          affMulDeltaDeriv1 (affGenDist (R := R) (mul u v + mul v u))) =
      affMulDeltaDeriv0 (affGenDist (R := R) (mul u v + mul v u)) := by
    ext ⟨m, n⟩
    have h0a := congr_fun (affMulZSubW_affMulDeltaDeriv0 (affGenDist (R := R) (br u v))) (m, n)
    have h0b := congr_fun
      (affMulZSubW_affMulDeltaDeriv0 (affDeriv1 (affGenDist (R := R) (mul v u)))) (m, n)
    have h1 := congr_fun
      (affMulZSubW_affMulDeltaDeriv1 (affGenDist (R := R) (mul u v + mul v u))) (m, n)
    simp only [affMulZSubW_apply, Pi.add_apply, Pi.zero_apply] at h0a h0b h1 ⊢
    calc
      (affMulDeltaDeriv0 (affGenDist (br u v)) (m + 1, n) +
            affMulDeltaDeriv0 (affDeriv1 (affGenDist (mul v u))) (m + 1, n) +
            affMulDeltaDeriv1 (affGenDist (mul u v + mul v u)) (m + 1, n)) -
          (affMulDeltaDeriv0 (affGenDist (br u v)) (m, n + 1) +
            affMulDeltaDeriv0 (affDeriv1 (affGenDist (mul v u))) (m, n + 1) +
            affMulDeltaDeriv1 (affGenDist (mul u v + mul v u)) (m, n + 1)) =
        (affMulDeltaDeriv0 (affGenDist (br u v)) (m + 1, n) -
            affMulDeltaDeriv0 (affGenDist (br u v)) (m, n + 1)) +
          (affMulDeltaDeriv0 (affDeriv1 (affGenDist (mul v u))) (m + 1, n) -
            affMulDeltaDeriv0 (affDeriv1 (affGenDist (mul v u))) (m, n + 1)) +
          (affMulDeltaDeriv1 (affGenDist (mul u v + mul v u)) (m + 1, n) -
            affMulDeltaDeriv1 (affGenDist (mul u v + mul v u)) (m, n + 1)) := by abel
      _ = 0 + 0 + affMulDeltaDeriv0 (affGenDist (mul u v + mul v u)) (m, n) := by
          rw [h0a, h0b, h1]
      _ = affMulDeltaDeriv0 (affGenDist (mul u v + mul v u)) (m, n) := by abel
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hstep1,
    affMulZSubW_affMulDeltaDeriv0]

/-- The `j`-products (`\eqref{j-product2}`) of `[v(z₁), u(z₂)]`:
`u_{(j)} v = Res_{z₁} (z₁ - z₂)^j [v(z₁), u(z₂)]`. -/
noncomputable def affCommJProd (br mul : A →ₗ[R] A →ₗ[R] A) (j : ℕ) (u v : A) :
    AffFormalDist1 (A ⊗[R] LaurentPolynomial R) :=
  fun n ↦ ((affMulZSubW^[j]) (affCommDist br mul v u)) (0, n)

/-- Zeroth `j`-product (`\eqref{j-product2}`): `u_{(0)} v = [v, u](z₂) + ∂_{z₂}(u ∘ v)(z₂)`. -/
theorem affCommJProd_zero (br mul : A →ₗ[R] A →ₗ[R] A) (u v : A) :
    affCommJProd br mul 0 u v =
      affGenDist (R := R) (br v u) + affDeriv1 (affGenDist (R := R) (mul u v)) := by
  ext n
  simp [affCommJProd, affCommDist_swap_eq_mulDeltaDeriv]

/-- First `j`-product (`\eqref{j-product2}`): `u_{(1)} v = (v ∘ u + u ∘ v)(z₂)`. -/
theorem affCommJProd_one (br mul : A →ₗ[R] A →ₗ[R] A) (u v : A) :
    affCommJProd br mul 1 u v = affGenDist (R := R) (mul v u + mul u v) := by
  ext n
  have h1 : affMulZSubW (affMulDeltaDeriv0 (affGenDist (R := R) (br v u))) (0, n) = 0 :=
    congr_fun (affMulZSubW_affMulDeltaDeriv0 (affGenDist (R := R) (br v u))) (0, n)
  have h2 :
      affMulZSubW (affMulDeltaDeriv0 (affDeriv1 (affGenDist (R := R) (mul u v)))) (0, n) = 0 :=
    congr_fun (affMulZSubW_affMulDeltaDeriv0 (affDeriv1 (affGenDist (R := R) (mul u v)))) (0, n)
  have h3 : affMulZSubW (affMulDeltaDeriv1 (affGenDist (R := R) (mul u v + mul v u))) (0, n) =
      affMulDeltaDeriv0 (affGenDist (R := R) (mul u v + mul v u)) (0, n) :=
    congr_fun (affMulZSubW_affMulDeltaDeriv1 (affGenDist (R := R) (mul u v + mul v u))) (0, n)
  simp only [affCommJProd, Function.iterate_one, affMulZSubW_apply,
    affCommDist_swap_eq_mulDeltaDeriv, Pi.add_apply] at h1 h2 h3 ⊢
  calc
    (affMulDeltaDeriv0 (affGenDist (br v u)) (0 + 1, n) +
          affMulDeltaDeriv0 (affDeriv1 (affGenDist (mul u v))) (0 + 1, n) +
          affMulDeltaDeriv1 (affGenDist (mul u v + mul v u)) (0 + 1, n)) -
        (affMulDeltaDeriv0 (affGenDist (br v u)) (0, n + 1) +
          affMulDeltaDeriv0 (affDeriv1 (affGenDist (mul u v))) (0, n + 1) +
          affMulDeltaDeriv1 (affGenDist (mul u v + mul v u)) (0, n + 1)) =
      (affMulDeltaDeriv0 (affGenDist (br v u)) (0 + 1, n) -
          affMulDeltaDeriv0 (affGenDist (br v u)) (0, n + 1)) +
        (affMulDeltaDeriv0 (affDeriv1 (affGenDist (mul u v))) (0 + 1, n) -
          affMulDeltaDeriv0 (affDeriv1 (affGenDist (mul u v))) (0, n + 1)) +
        (affMulDeltaDeriv1 (affGenDist (mul u v + mul v u)) (0 + 1, n) -
          affMulDeltaDeriv1 (affGenDist (mul u v + mul v u)) (0, n + 1)) := by abel
    _ = 0 + 0 + affMulDeltaDeriv0 (affGenDist (mul u v + mul v u)) (0, n) := by
        rw [h1, h2, h3]
    _ = affGenDist (R := R) (mul v u + mul u v) n := by
        simp [add_comm]

/-- Higher `j`-products vanish (`\eqref{j-product2}`): `u_{(j)} v = 0` for `j ≥ 2`. -/
theorem affCommJProd_of_two_le (br mul : A →ₗ[R] A →ₗ[R] A) (u v : A) {j : ℕ} (hj : 2 ≤ j) :
    affCommJProd br mul j u v = 0 := by
  have hzero : ∀ k : ℕ, (affMulZSubW^[k + 2]) (affCommDist br mul v u) = 0 := by
    intro k
    induction k with
    | zero => exact affMulZSubW_sq_affCommDist_eq_zero br mul v u
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      ext ⟨a, b⟩
      simp [affMulZSubW]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hj
  have hj' : j = k + 2 := by omega
  ext n
  rw [affCommJProd, hj', hzero k, Pi.zero_apply, Pi.zero_apply]

/-- **Formal Fourier transform (`\eqref{fourier4}`)**:
`F^λ_{z₁, z₂}([v(z₁), u(z₂)]) = [v, u](z₂) + ∂_{z₂}(u ∘ v)(z₂) + λ (v ∘ u + u ∘ v)(z₂)`. -/
noncomputable def affFourierTransform_affCommDist_swap
    (br mul : A →ₗ[R] A →ₗ[R] A) (u v : A) :
    ℕ →₀ AffFormalDist1 (A ⊗[R] LaurentPolynomial R) :=
  Finsupp.single 0 (affCommJProd br mul 0 u v) +
    Finsupp.single 1 (affCommJProd br mul 1 u v)

theorem affFourierTransform_affCommDist_swap_eq
    (br mul : A →ₗ[R] A →ₗ[R] A) (u v : A) :
    affFourierTransform_affCommDist_swap br mul u v =
      Finsupp.single 0
          (affGenDist (R := R) (br v u) + affDeriv1 (affGenDist (R := R) (mul u v))) +
        Finsupp.single 1 (affGenDist (R := R) (mul v u + mul u v)) := by
  rw [affFourierTransform_affCommDist_swap, affCommJProd_zero, affCommJProd_one]

end AffinizationDistributions

/-! ### 2. Generator `λ`-Bracket `\eqref{**}` and Transport to `ℛ_𝒜 = Polynomial R ⊗[R] A` -/

section GeneratorBracket

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Generator `λ`-bracket (`\eqref{**}`): `[u_λ v] = [v, u] + ∂(v ∘ u) + λ(v ∘ u + u ∘ v)` for
`u, v ∈ A`, valued in `ℕ →₀ FreeDiffModule R A`. -/
noncomputable def homGDGenBracket (br mul : A →ₗ[R] A →ₗ[R] A) :
    A →ₗ[R] A →ₗ[R] (ℕ →₀ FreeDiffModule R A) :=
  LinearMap.mk₂ R
    (fun u v ↦
      Finsupp.single 0 (Finsupp.single 0 (br v u) + Finsupp.single 1 (mul v u)) +
        Finsupp.single 1 (Finsupp.single 0 (mul v u + mul u v)))
    (fun u₁ u₂ v ↦ by
      simp only [map_add, LinearMap.add_apply, Finsupp.single_add]
      abel)
    (fun c u v ↦ by
      simp only [map_smul, LinearMap.smul_apply, Finsupp.smul_single, smul_add])
    (fun u v₁ v₂ ↦ by
      simp only [map_add, LinearMap.add_apply, Finsupp.single_add]
      abel)
    (fun c u v ↦ by
      simp only [map_smul, LinearMap.smul_apply, Finsupp.smul_single, smul_add])

@[simp]
theorem homGDGenBracket_apply (br mul : A →ₗ[R] A →ₗ[R] A) (u v : A) :
    homGDGenBracket br mul u v =
      Finsupp.single 0 (Finsupp.single 0 (br v u) + Finsupp.single 1 (mul v u)) +
        Finsupp.single 1 (Finsupp.single 0 (mul v u + mul u v)) := rfl

/-- Conformal skew-symmetry (`\eqref{skew-s}`) holds for `homGDGenBracket br mul` on generators
if and only if `br` is skew-symmetric. -/
theorem homGDGenBracket_skew_iff (br mul : A →ₗ[R] A →ₗ[R] A) :
    (∀ u v : A,
        homGDGenBracket br mul u v =
          -negLambdaSubPartial (FreeDiffModule.partialOp (R := R))
            (homGDGenBracket br mul v u)) ↔
      ∀ u v : A, br u v = -br v u := by
  have hexpand : ∀ u v : A,
      -negLambdaSubPartial (FreeDiffModule.partialOp (R := R)) (homGDGenBracket br mul v u) =
        Finsupp.single 0 (Finsupp.single 0 (-br u v) + Finsupp.single 1 (mul v u)) +
          Finsupp.single 1 (Finsupp.single 0 (mul v u + mul u v)) := by
    intro u v
    simp only [homGDGenBracket_apply, map_add, negLambdaSubPartial_single,
      pow_zero, pow_one, one_apply_eq_self, lambdaAddPartial_apply, mulLambda_single,
      mapCoeff_single, FreeDiffModule.partialOp_single, Finsupp.single_add, neg_smul, one_smul,
      neg_add, neg_neg, Finsupp.single_neg]
    abel
  refine ⟨fun h u v ↦ ?_, fun hskew u v ↦ ?_⟩
  · have h0 := congrArg (fun p ↦ p 0 0) (h v u)
    rw [hexpand v u] at h0
    simpa [homGDGenBracket_apply] using h0
  · rw [hexpand u v, homGDGenBracket_apply, hskew v u]

/-- Forward skew-symmetry (`\eqref{skew-s}`) on generators when `br` is skew-symmetric. -/
theorem homGDGenBracket_skew (br mul : A →ₗ[R] A →ₗ[R] A)
    (hskew : ∀ u v : A, br u v = -br v u) (u v : A) :
    homGDGenBracket br mul u v =
      -negLambdaSubPartial (FreeDiffModule.partialOp (R := R)) (homGDGenBracket br mul v u) :=
  (homGDGenBracket_skew_iff br mul).mpr hskew u v

/-- Translation operator `∂` on `ℛ_𝒜 = Polynomial R ⊗[R] A` transported along
`FreeDiffModule.tensorEquiv`. -/
noncomputable def polyDiffPartial :
    (Polynomial R ⊗[R] A) →ₗ[R] (Polynomial R ⊗[R] A) :=
  (FreeDiffModule.tensorEquiv.symm.toLinearMap ∘ₗ FreeDiffModule.partialOp) ∘ₗ
    FreeDiffModule.tensorEquiv.toLinearMap

theorem tensorEquiv_polyDiffPartial (x : Polynomial R ⊗[R] A) :
    FreeDiffModule.tensorEquiv (polyDiffPartial x) =
      FreeDiffModule.partialOp (R := R) (FreeDiffModule.tensorEquiv x) := by
  simp [polyDiffPartial]

/-- Twisting linear endomorphism `α(f(∂) ⊗ u) = f(∂) ⊗ α(u)` (`\eqref{*}`) on
`ℛ_𝒜 = Polynomial R ⊗[R] A`. -/
noncomputable def polyDiffAlpha (α : A →ₗ[R] A) :
    (Polynomial R ⊗[R] A) →ₗ[R] (Polynomial R ⊗[R] A) :=
  LinearMap.lTensor (Polynomial R) α

@[simp]
theorem polyDiffAlpha_tmul (α : A →ₗ[R] A) (f : Polynomial R) (u : A) :
    polyDiffAlpha α (f ⊗ₜ[R] u) = f ⊗ₜ[R] α u :=
  LinearMap.lTensor_tmul (Polynomial R) α f u

private lemma tensorEquiv_symm_single (k : ℕ) (u : A) :
    FreeDiffModule.tensorEquiv.symm (Finsupp.single k u) =
      Polynomial.monomial k (1 : R) ⊗ₜ[R] u :=
  FreeDiffModule.tensorEquiv_symm_single k u

private lemma tensorEquiv_monomial_one_tmul (k : ℕ) (u : A) :
    FreeDiffModule.tensorEquiv (Polynomial.monomial k (1 : R) ⊗ₜ[R] u) =
      Finsupp.single k u := by
  rw [← tensorEquiv_symm_single, LinearEquiv.apply_symm_apply]

theorem tensorEquiv_polyDiffAlpha (α : A →ₗ[R] A) (x : Polynomial R ⊗[R] A) :
    FreeDiffModule.tensorEquiv (polyDiffAlpha α x) =
      FreeDiffModule.extendAlpha α (FreeDiffModule.tensorEquiv x) := by
  induction x using TensorProduct.inductionOn with
  | tmul f u =>
    induction f using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [TensorProduct.add_tmul, map_add, hp, hq]
    | monomial k r =>
      have h1 : FreeDiffModule.tensorEquiv (Polynomial.monomial k r ⊗ₜ[R] u) =
          r • Finsupp.single k u := by
        have hsmul : Polynomial.monomial k r ⊗ₜ[R] u =
            r • (Polynomial.monomial k (1 : R) ⊗ₜ[R] u) := by
          rw [TensorProduct.smul_tmul', Polynomial.smul_monomial, smul_eq_mul, mul_one]
        rw [hsmul, map_smul, tensorEquiv_monomial_one_tmul]
      have h2 : FreeDiffModule.tensorEquiv (Polynomial.monomial k r ⊗ₜ[R] α u) =
          r • Finsupp.single k (α u) := by
        have hsmul : Polynomial.monomial k r ⊗ₜ[R] α u =
            r • (Polynomial.monomial k (1 : R) ⊗ₜ[R] α u) := by
          rw [TensorProduct.smul_tmul', Polynomial.smul_monomial, smul_eq_mul, mul_one]
        rw [hsmul, map_smul, tensorEquiv_monomial_one_tmul]
      rw [polyDiffAlpha_tmul, h1, h2, map_smul, FreeDiffModule.extendAlpha_single]
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, hx₁, hx₂]

/-- Extended `λ`-bracket on `ℛ_𝒜 = Polynomial R ⊗[R] A` obtained by transporting
`FreeDiffModule.extendBracket (homGDGenBracket br mul)` along `FreeDiffModule.tensorEquiv`. -/
noncomputable def polyDiffBracket (br mul : A →ₗ[R] A →ₗ[R] A) :
    (Polynomial R ⊗[R] A) →ₗ[R] (Polynomial R ⊗[R] A) →ₗ[R] (ℕ →₀ (Polynomial R ⊗[R] A)) where
  toFun x :=
    { toFun := fun y ↦
        mapCoeff FreeDiffModule.tensorEquiv.symm.toLinearMap
          (FreeDiffModule.extendBracket (homGDGenBracket br mul)
            (FreeDiffModule.tensorEquiv x) (FreeDiffModule.tensorEquiv y))
      map_add' := fun y₁ y₂ ↦ by simp [map_add]
      map_smul' := fun r y ↦ by simp [map_smul] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by simp [map_add]
  map_smul' r x := LinearMap.ext fun y ↦ by simp [map_smul]

theorem mapCoeff_tensorEquiv_polyDiffBracket (br mul : A →ₗ[R] A →ₗ[R] A)
    (x y : Polynomial R ⊗[R] A) :
    mapCoeff FreeDiffModule.tensorEquiv.toLinearMap (polyDiffBracket br mul x y) =
      FreeDiffModule.extendBracket (homGDGenBracket br mul)
        (FreeDiffModule.tensorEquiv x) (FreeDiffModule.tensorEquiv y) := by
  ext n
  simp [polyDiffBracket]

theorem tensorEquiv_one_tmul (u : A) :
    FreeDiffModule.tensorEquiv ((1 : Polynomial R) ⊗ₜ[R] u) = Finsupp.single 0 u := by
  have h1 : (1 : Polynomial R) = Polynomial.monomial 0 (1 : R) := rfl
  rw [h1, tensorEquiv_monomial_one_tmul]

@[simp]
theorem polyDiffBracket_one_tmul (br mul : A →ₗ[R] A →ₗ[R] A) (u v : A) :
    polyDiffBracket br mul ((1 : Polynomial R) ⊗ₜ[R] u) ((1 : Polynomial R) ⊗ₜ[R] v) =
      Finsupp.single 0 ((1 : Polynomial R) ⊗ₜ[R] br v u + Polynomial.X ⊗ₜ[R] mul v u) +
        Finsupp.single 1 ((1 : Polynomial R) ⊗ₜ[R] (mul v u + mul u v)) := by
  refine Finsupp.ext fun n ↦ ?_
  apply FreeDiffModule.tensorEquiv.injective
  have hn := congrArg (fun f ↦ f n)
    (mapCoeff_tensorEquiv_polyDiffBracket br mul
      ((1 : Polynomial R) ⊗ₜ[R] u) ((1 : Polynomial R) ⊗ₜ[R] v))
  simp only [mapCoeff_apply, LinearEquiv.coe_coe, tensorEquiv_one_tmul,
    FreeDiffModule.extendBracket_zero_zero, homGDGenBracket_apply] at hn
  rw [hn]
  have hX : (Polynomial.X : Polynomial R) = Polynomial.monomial 1 (1 : R) := rfl
  rcases n with _ | _ | n
  · simp [map_add, tensorEquiv_one_tmul, hX, tensorEquiv_monomial_one_tmul]
  · simp [tensorEquiv_one_tmul]
  · simp

end GeneratorBracket

/-! ### 3. The 10 Hom-Jacobi Coefficient Equations (`\eqref{ee1}`–`\eqref{ee10}`) -/

section HomJacobiEquations

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- First Hom-Jacobi coefficient expression (`\eqref{ee1}`, at `λ^0 μ^0 ∂^0`):
`[[w, v], α(u)] - [[w, u], α(v)] - [α(w), [v, u]]`. -/
def homGDEq1 (br : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) (u v w : A) : A :=
  br (br w v) (α u) - br (br w u) (α v) - br (α w) (br v u)

/-- Second Hom-Jacobi coefficient expression (`\eqref{ee2}`, at `λ^0 μ^0 ∂^1`):
`([w, v] ∘ α(u) + [w ∘ v, α(u)]) - ([w, u] ∘ α(v) + [w ∘ u, α(v)] + α(w) ∘ [v, u])`. -/
def homGDEq2 (br mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) (u v w : A) : A :=
  (mul (br w v) (α u) + br (mul w v) (α u)) -
    (mul (br w u) (α v) + br (mul w u) (α v) + mul (α w) (br v u))

/-- Third Hom-Jacobi coefficient expression (`\eqref{ee3}`, at `λ^0 μ^0 ∂^2`):
`(w ∘ v) ∘ α(u) - (w ∘ u) ∘ α(v)`. -/
def homGDEq3 (mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) (u v w : A) : A :=
  mul (mul w v) (α u) - mul (mul w u) (α v)

/-- Fourth Hom-Jacobi coefficient expression (`\eqref{ee4}`, at `λ^1 μ^0 ∂^0`). -/
def homGDEq4 (br mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) (u v w : A) : A :=
  (mul (br w v) (α u) + mul (α u) (br w v) + br (mul w v) (α u)) -
    br (mul u w + mul w u) (α v) -
    (mul (α w) (br v u) + mul (br v u) (α w) + br (α w) (mul u v))

/-- Fifth Hom-Jacobi coefficient expression (`\eqref{ee5}`, at `λ^0 μ^1 ∂^0`). -/
def homGDEq5 (br mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) (u v w : A) : A :=
  br (mul v w + mul w v) (α u) -
    (mul (br w u) (α v) + mul (α v) (br w u) + br (mul w u) (α v)) -
    (mul (α w) (br v u) + mul (br v u) (α w) - br (α w) (mul v u))

/-- Sixth Hom-Jacobi coefficient expression (`\eqref{ee6}`, at `λ^1 μ^0 ∂^1`). -/
def homGDEq6 (mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) (u v w : A) : A :=
  ((2 : R) • mul (mul w v) (α u) + mul (α u) (mul w v)) -
    mul (mul u w + mul w u) (α v) - mul (α w) (mul u v)

/-- Seventh Hom-Jacobi coefficient expression (`\eqref{ee7}`, at `λ^0 μ^1 ∂^1`). -/
def homGDEq7 (mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) (u v w : A) : A :=
  mul (mul v w + mul w v) (α u) + mul (α w) (mul v u) -
    ((2 : R) • mul (mul w u) (α v) + mul (α v) (mul w u))

/-- Eighth Hom-Jacobi coefficient expression (`\eqref{ee8}`, at `λ^2 μ^0 ∂^0`). -/
def homGDEq8 (mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) (u v w : A) : A :=
  mul (mul w v) (α u) + mul (α u) (mul w v) - mul (α w) (mul u v) - mul (mul u v) (α w)

/-- Ninth Hom-Jacobi coefficient expression (`\eqref{ee9}`, at `λ^0 μ^2 ∂^0`). -/
def homGDEq9 (mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) (u v w : A) : A :=
  mul (mul w u) (α v) + mul (α v) (mul w u) - mul (α w) (mul v u) - mul (mul v u) (α w)

/-- Tenth Hom-Jacobi coefficient expression (`\eqref{ee10}`, at `λ^1 μ^1 ∂^0`). -/
def homGDEq10 (mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) (u v w : A) : A :=
  mul (mul v w + mul w v) (α u) + mul (α u) (mul v w + mul w v) -
    mul (mul u w + mul w u) (α v) - mul (α v) (mul u w + mul w u) -
    mul (α w) (mul u v) - mul (mul u v) (α w) +
    mul (α w) (mul v u) + mul (mul v u) (α w)

private noncomputable def evalTriple (n m k : ℕ) (x : A) :
    ℕ →₀ (ℕ →₀ FreeDiffModule R A) :=
  Finsupp.single n (Finsupp.single m (Finsupp.single k x))

omit [CommRing R] [Module R A] in
private lemma evalTriple_apply (n m k : ℕ) (x : A) (n' m' k' : ℕ) :
    evalTriple (R := R) n m k x n' m' k' =
      if n = n' ∧ m = m' ∧ k = k' then x else 0 := by
  simp only [evalTriple, Finsupp.single_apply]
  by_cases hn : n = n' <;> by_cases hm : m = m' <;> by_cases hk : k = k' <;>
    simp [hn, hm, hk]

private lemma homJacobiTerm1_gen_expand (br mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A)
    (u v w : A) :
    homJacobiTerm1 (FreeDiffModule.extendBracket (homGDGenBracket br mul))
        (FreeDiffModule.extendAlpha α)
        (Finsupp.single 0 u) (Finsupp.single 0 v) (Finsupp.single 0 w) =
      evalTriple 0 0 0 (br (br w v) (α u)) +
      evalTriple 0 0 1 (mul (br w v) (α u) + br (mul w v) (α u)) +
      evalTriple 0 0 2 (mul (mul w v) (α u)) +
      evalTriple 0 1 0 (mul (br w v) (α u) + mul (α u) (br w v) + br (mul w v) (α u)) +
      evalTriple 0 1 1 ((2 : R) • mul (mul w v) (α u) + mul (α u) (mul w v)) +
      evalTriple 0 2 0 (mul (mul w v) (α u) + mul (α u) (mul w v)) +
      evalTriple 1 0 0 (br (mul v w + mul w v) (α u)) +
      evalTriple 1 0 1 (mul (mul v w + mul w v) (α u)) +
      evalTriple 1 1 0 (mul (mul v w + mul w v) (α u) + mul (α u) (mul v w + mul w v)) := by
  rw [homJacobiTerm1_def, FreeDiffModule.extendAlpha_single,
    FreeDiffModule.extendBracket_zero_zero, homGDGenBracket_apply]
  simp only [map_add, LinearMap.add_apply, evalTriple, mapCoeff_single,
    FreeDiffModule.extendBracket_single_single, pow_zero, pow_one, one_smul,
    one_apply_eq_self, lambdaAddPartial_apply, mulLambda_single,
    FreeDiffModule.partialOp_single, homGDGenBracket_apply, two_smul R, Finsupp.single_add]
  abel

private lemma homJacobiTerm3_gen_expand (br mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A)
    (u v w : A) :
    homJacobiTerm3 (FreeDiffModule.extendBracket (homGDGenBracket br mul))
        (FreeDiffModule.extendAlpha α)
        (Finsupp.single 0 u) (Finsupp.single 0 v) (Finsupp.single 0 w) =
      evalTriple 0 0 0 (br (br w u) (α v)) +
      evalTriple 0 0 1 (mul (br w u) (α v) + br (mul w u) (α v)) +
      evalTriple 0 0 2 (mul (mul w u) (α v)) +
      evalTriple 1 0 0 (mul (br w u) (α v) + mul (α v) (br w u) + br (mul w u) (α v)) +
      evalTriple 1 0 1 ((2 : R) • mul (mul w u) (α v) + mul (α v) (mul w u)) +
      evalTriple 2 0 0 (mul (mul w u) (α v) + mul (α v) (mul w u)) +
      evalTriple 0 1 0 (br (mul u w + mul w u) (α v)) +
      evalTriple 0 1 1 (mul (mul u w + mul w u) (α v)) +
      evalTriple 1 1 0 (mul (mul u w + mul w u) (α v) + mul (α v) (mul u w + mul w u)) := by
  have hflip :
      homJacobiTerm3 (FreeDiffModule.extendBracket (homGDGenBracket br mul))
        (FreeDiffModule.extendAlpha α)
        (Finsupp.single 0 u) (Finsupp.single 0 v) (Finsupp.single 0 w) =
      flipBiPoly (R := R)
        (homJacobiTerm1 (FreeDiffModule.extendBracket (homGDGenBracket br mul))
          (FreeDiffModule.extendAlpha α)
          (Finsupp.single 0 v) (Finsupp.single 0 u) (Finsupp.single 0 w)) := rfl
  rw [hflip, homJacobiTerm1_gen_expand]
  simp only [map_add, evalTriple, flipBiPoly_single_single]

private lemma homJacobiTerm2_gen_expand (br mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A)
    (u v w : A) :
    homJacobiTerm2 (FreeDiffModule.extendBracket (homGDGenBracket br mul))
        (FreeDiffModule.extendAlpha α)
        (Finsupp.single 0 u) (Finsupp.single 0 v) (Finsupp.single 0 w) =
      evalTriple 0 0 0 (br (α w) (br v u)) +
      evalTriple 0 0 1 (mul (α w) (br v u)) +
      evalTriple 0 1 0 (mul (α w) (br v u) + mul (br v u) (α w) + br (α w) (mul u v)) +
      evalTriple 1 0 0 (mul (α w) (br v u) + mul (br v u) (α w) - br (α w) (mul v u)) +
      evalTriple 0 1 1 (mul (α w) (mul u v)) +
      evalTriple 1 0 1 (-mul (α w) (mul v u)) +
      evalTriple 0 2 0 (mul (α w) (mul u v) + mul (mul u v) (α w)) +
      evalTriple 2 0 0 (-mul (α w) (mul v u) - mul (mul v u) (α w)) +
      evalTriple 1 1 0
        (mul (α w) (mul u v) + mul (mul u v) (α w) -
          mul (α w) (mul v u) - mul (mul v u) (α w)) := by
  rw [homJacobiTerm2_def, FreeDiffModule.extendAlpha_single,
    FreeDiffModule.extendBracket_zero_zero, homGDGenBracket_apply]
  simp only [map_add, map_neg, evalTriple, mapCoeff_single, LinearMap.flip_apply,
    FreeDiffModule.extendBracket_single_single,
    pow_zero, pow_one, one_apply_eq_self, one_smul,
    homGDGenBracket_apply, mulLambda_single, substLambdaAddMu_single_single,
    Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right, Nat.choose_self,
    Nat.choose_succ_succ, Nat.cast_smul_eq_nsmul, two_nsmul,
    Nat.reduceAdd, Nat.reduceSub, Nat.sub_zero, add_zero, zero_add,
    Finsupp.single_add, smul_add, neg_smul, Finsupp.smul_single, Finsupp.single_neg,
    sub_eq_add_neg]
  abel

/-- **Characterization of the generator conformal Hom-Jacobi identity
(`\eqref{ee1}`–`\eqref{ee10}`)**: for any bilinear `br, mul` and linear `α`, the conformal
Hom-Jacobi identity on generators `(1 ⊗ u, 1 ⊗ v, 1 ⊗ w)` holds if and only if the 10 equations
`homGDEq1`–`homGDEq10` vanish. -/
theorem homJacobi_gen_iff_eqs (br mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) (u v w : A) :
    homJacobiTerm1 (FreeDiffModule.extendBracket (homGDGenBracket br mul))
        (FreeDiffModule.extendAlpha α)
        (Finsupp.single 0 u) (Finsupp.single 0 v) (Finsupp.single 0 w) =
      homJacobiTerm2 (FreeDiffModule.extendBracket (homGDGenBracket br mul))
          (FreeDiffModule.extendAlpha α)
          (Finsupp.single 0 u) (Finsupp.single 0 v) (Finsupp.single 0 w) +
        homJacobiTerm3 (FreeDiffModule.extendBracket (homGDGenBracket br mul))
            (FreeDiffModule.extendAlpha α)
            (Finsupp.single 0 u) (Finsupp.single 0 v) (Finsupp.single 0 w) ↔
      homGDEq1 br α u v w = 0 ∧ homGDEq2 br mul α u v w = 0 ∧ homGDEq3 mul α u v w = 0 ∧
      homGDEq4 br mul α u v w = 0 ∧ homGDEq5 br mul α u v w = 0 ∧ homGDEq6 mul α u v w = 0 ∧
      homGDEq7 mul α u v w = 0 ∧ homGDEq8 mul α u v w = 0 ∧ homGDEq9 mul α u v w = 0 ∧
      homGDEq10 mul α u v w = 0 := by
  rw [homJacobiTerm1_gen_expand, homJacobiTerm2_gen_expand, homJacobiTerm3_gen_expand]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have c := congrArg (fun f ↦ f 0 0 0) h
      simp only [Finsupp.add_apply, evalTriple_apply, ↓reduceIte, and_self,
        Nat.reduceEqDiff, and_false, false_and, add_zero] at c
      rw [homGDEq1, sub_eq_zero, c]; abel
    · have c := congrArg (fun f ↦ f 0 0 1) h
      simp only [Finsupp.add_apply, evalTriple_apply, ↓reduceIte, and_self,
        Nat.reduceEqDiff, and_false, false_and, add_zero, zero_add] at c
      rw [homGDEq2, sub_eq_zero, c]; abel
    · have c := congrArg (fun f ↦ f 0 0 2) h
      simp only [Finsupp.add_apply, evalTriple_apply, ↓reduceIte, and_self,
        Nat.reduceEqDiff, and_false, add_zero, zero_add] at c
      rw [homGDEq3, sub_eq_zero, c]
    · have c := congrArg (fun f ↦ f 0 1 0) h
      simp only [Finsupp.add_apply, evalTriple_apply, ↓reduceIte, and_self,
        Nat.reduceEqDiff, and_false, false_and, add_zero, zero_add] at c
      rw [homGDEq4, sub_eq_zero, c]; abel
    · have c := congrArg (fun f ↦ f 1 0 0) h
      simp only [Finsupp.add_apply, evalTriple_apply, ↓reduceIte, and_self,
        Nat.reduceEqDiff, and_false, false_and, add_zero, zero_add] at c
      rw [homGDEq5, sub_eq_zero, c]; abel
    · have c := congrArg (fun f ↦ f 0 1 1) h
      simp only [Finsupp.add_apply, evalTriple_apply, ↓reduceIte, and_self,
        Nat.reduceEqDiff, and_false, false_and, add_zero, zero_add] at c
      rw [homGDEq6, sub_eq_zero, c]; abel
    · have c := congrArg (fun f ↦ f 1 0 1) h
      simp only [Finsupp.add_apply, evalTriple_apply, ↓reduceIte, and_self,
        Nat.reduceEqDiff, and_false, false_and, add_zero, zero_add] at c
      rw [homGDEq7, sub_eq_zero, c]; abel
    · have c := congrArg (fun f ↦ f 0 2 0) h
      simp only [Finsupp.add_apply, evalTriple_apply, ↓reduceIte, and_self,
        Nat.reduceEqDiff, and_false, false_and, add_zero, zero_add] at c
      rw [homGDEq8, sub_eq_zero, c]; abel
    · have c := congrArg (fun f ↦ f 2 0 0) h
      simp only [Finsupp.add_apply, evalTriple_apply, ↓reduceIte, and_self,
        Nat.reduceEqDiff, and_false, false_and, add_zero, zero_add] at c
      calc
        homGDEq9 mul α u v w = homGDEq9 mul α u v w - 0 := (sub_zero _).symm
        _ = homGDEq9 mul α u v w -
              (-(mul (α w) (mul v u)) - mul (mul v u) (α w) +
                (mul (mul w u) (α v) + mul (α v) (mul w u))) := by
          nth_rw 1 [c]
        _ = 0 := by simp only [homGDEq9]; abel
    · have c := congrArg (fun f ↦ f 1 1 0) h
      simp only [Finsupp.add_apply, evalTriple_apply, ↓reduceIte, and_self,
        Nat.reduceEqDiff, and_false, false_and, add_zero, zero_add] at c
      rw [homGDEq10, c]; abel
  · rintro ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩
    ext n m k
    simp only [Finsupp.add_apply, evalTriple_apply]
    rcases n with _ | _ | _ | n
    · rcases m with _ | _ | _ | m
      · rcases k with _ | _ | _ | k <;>
          simp only [↓reduceIte, and_self, Nat.reduceEqDiff, and_false, false_and,
            add_zero, zero_add]
        · rw [← sub_eq_zero]; calc _ = homGDEq1 br α u v w := by simp only [homGDEq1]; abel
            _ = 0 := e1
        · rw [← sub_eq_zero]; calc _ = homGDEq2 br mul α u v w := by simp only [homGDEq2]; abel
            _ = 0 := e2
        · rw [← sub_eq_zero]; calc _ = homGDEq3 mul α u v w := by simp only [homGDEq3]
            _ = 0 := e3
      · rcases k with _ | _ | _ | k <;>
          simp only [↓reduceIte, and_self, Nat.reduceEqDiff, and_false, false_and,
            add_zero, zero_add]
        · rw [← sub_eq_zero]; calc _ = homGDEq4 br mul α u v w := by simp only [homGDEq4]; abel
            _ = 0 := e4
        · rw [← sub_eq_zero]; calc _ = homGDEq6 mul α u v w := by simp only [homGDEq6]; abel
            _ = 0 := e6
      · rcases k with _ | _ | _ | k <;>
          simp only [↓reduceIte, and_self, Nat.reduceEqDiff, and_false, false_and,
            add_zero, zero_add]
        · rw [← sub_eq_zero]; calc _ = homGDEq8 mul α u v w := by simp only [homGDEq8]; abel
            _ = 0 := e8
      · simp
    · rcases m with _ | _ | _ | m
      · rcases k with _ | _ | _ | k <;>
          simp only [↓reduceIte, and_self, Nat.reduceEqDiff, and_false, false_and,
            add_zero, zero_add]
        · rw [← sub_eq_zero]; calc _ = homGDEq5 br mul α u v w := by simp only [homGDEq5]; abel
            _ = 0 := e5
        · rw [← sub_eq_zero]; calc _ = homGDEq7 mul α u v w := by simp only [homGDEq7]; abel
            _ = 0 := e7
      · rcases k with _ | _ | _ | k <;>
          simp only [↓reduceIte, and_self, Nat.reduceEqDiff, and_false, false_and,
            add_zero, zero_add]
        · rw [← sub_eq_zero]; calc _ = homGDEq10 mul α u v w := by simp only [homGDEq10]; abel
            _ = 0 := e10
      · simp
      · simp
    · rcases m with _ | _ | _ | m
      · rcases k with _ | _ | _ | k <;>
          simp only [↓reduceIte, and_self, Nat.reduceEqDiff, and_false, false_and,
            add_zero, zero_add]
        · calc
            (0 : A) = homGDEq9 mul α u v w := e9.symm
            _ = _ := by simp only [homGDEq9]; abel
      · simp
      · simp
      · simp
    · simp

/-- Verification of `\eqref{ee1}` for a Hom-GD bialgebra `G`. -/
theorem homGDEq1_eq_zero (G : HomGelfandDorfmanBialgebra R A) (u v w : A) :
    homGDEq1 G.bracket G.α u v w = 0 := by
  have hj := G.bracket_hom_jacobi u v w
  have hwv : G.bracket w v = -G.bracket v w := G.bracket_skew w v
  have hwu : G.bracket w u = -G.bracket u w := G.bracket_skew w u
  have hvu : G.bracket v u = -G.bracket u v := G.bracket_skew v u
  have hw_uv : G.bracket (G.α w) (G.bracket u v) = -G.bracket (G.bracket u v) (G.α w) :=
    G.bracket_skew _ _
  simp only [homGDEq1, hwv, hwu, hvu, map_neg, LinearMap.neg_apply, hw_uv]
  calc
    -G.bracket (G.bracket v w) (G.α u) - -G.bracket (G.bracket u w) (G.α v) -
        - -G.bracket (G.bracket u v) (G.α w) =
      -(G.bracket (G.bracket u v) (G.α w) + G.bracket (G.bracket v w) (G.α u) +
        G.bracket (G.bracket w u) (G.α v)) := by
        rw [hwu, map_neg, LinearMap.neg_apply]
        abel
    _ = -0 := by rw [hj]
    _ = 0 := neg_zero

/-- Verification of `\eqref{ee2}` for a Hom-GD bialgebra `G`. -/
theorem homGDEq2_eq_zero (G : HomGelfandDorfmanBialgebra R A) (u v w : A) :
    homGDEq2 G.bracket G.mul G.α u v w = 0 := by
  have hc := G.hom_compat w v u
  calc
    homGDEq2 G.bracket G.mul G.α u v w =
      G.bracket (G.mul w v) (G.α u) - G.bracket (G.mul w u) (G.α v) +
        G.mul (G.bracket w v) (G.α u) - G.mul (G.bracket w u) (G.α v) -
        G.mul (G.α w) (G.bracket v u) := by
      simp only [homGDEq2]
      abel
    _ = 0 := hc

/-- Verification of `\eqref{ee3}` for a Hom-GD bialgebra `G`. -/
theorem homGDEq3_eq_zero (G : HomGelfandDorfmanBialgebra R A) (u v w : A) :
    homGDEq3 G.mul G.α u v w = 0 :=
  sub_eq_zero.mpr (G.mul_hom_right_comm w v u)

/-- Verification of `\eqref{ee4}` for a Hom-GD bialgebra `G`. -/
theorem homGDEq4_eq_zero (G : HomGelfandDorfmanBialgebra R A) (u v w : A) :
    homGDEq4 G.bracket G.mul G.α u v w = 0 := by
  have hc1 := G.hom_compat w v u
  have hc2 := G.hom_compat u v w
  have h1 : G.mul (G.α u) (G.bracket w v) = -G.mul (G.α u) (G.bracket v w) := by
    rw [G.bracket_skew w v, map_neg]
  have h2 : G.mul (G.α w) (G.bracket v u) = -G.mul (G.α w) (G.bracket u v) := by
    rw [G.bracket_skew v u, map_neg]
  have h3 : G.mul (G.bracket v u) (G.α w) = -G.mul (G.bracket u v) (G.α w) := by
    rw [G.bracket_skew v u, map_neg, LinearMap.neg_apply]
  have h4 : G.bracket (G.α w) (G.mul u v) = -G.bracket (G.mul u v) (G.α w) :=
    G.bracket_skew _ _
  have hvu' : G.bracket v u = -G.bracket u v := G.bracket_skew v u
  have hwu' : G.bracket w u = -G.bracket u w := G.bracket_skew w u
  simp only [homGDEq4, map_add, LinearMap.add_apply, h1, h2, h3, h4]
  calc
    G.mul (G.bracket w v) (G.α u) + -G.mul (G.α u) (G.bracket v w) +
        G.bracket (G.mul w v) (G.α u) -
      (G.bracket (G.mul u w) (G.α v) + G.bracket (G.mul w u) (G.α v)) -
      (-G.mul (G.α w) (G.bracket u v) + -G.mul (G.bracket u v) (G.α w) +
        -G.bracket (G.mul u v) (G.α w)) =
      (G.bracket (G.mul w v) (G.α u) - G.bracket (G.mul w u) (G.α v) +
          G.mul (G.bracket w v) (G.α u) - G.mul (G.bracket w u) (G.α v) -
          G.mul (G.α w) (G.bracket v u)) +
        (G.bracket (G.mul u v) (G.α w) - G.bracket (G.mul u w) (G.α v) +
          G.mul (G.bracket u v) (G.α w) - G.mul (G.bracket u w) (G.α v) -
          G.mul (G.α u) (G.bracket v w)) := by
      simp only [hvu', hwu', map_neg, LinearMap.neg_apply]
      abel
    _ = 0 + 0 := by rw [hc1, hc2]
    _ = 0 := add_zero 0

/-- Verification of `\eqref{ee5}` for a Hom-GD bialgebra `G`. -/
theorem homGDEq5_eq_zero (G : HomGelfandDorfmanBialgebra R A) (u v w : A) :
    homGDEq5 G.bracket G.mul G.α u v w = 0 := by
  have h4 := homGDEq4_eq_zero G v u w
  have hvw : G.mul v w + G.mul w v = G.mul w v + G.mul v w := add_comm _ _
  have hdiff : homGDEq5 G.bracket G.mul G.α u v w = -homGDEq4 G.bracket G.mul G.α v u w := by
    simp only [homGDEq5, homGDEq4, hvw]
    have h1 : G.mul (G.α w) (G.bracket u v) = -G.mul (G.α w) (G.bracket v u) := by
      rw [G.bracket_skew u v, map_neg]
    have h2 : G.mul (G.bracket u v) (G.α w) = -G.mul (G.bracket v u) (G.α w) := by
      rw [G.bracket_skew u v, map_neg, LinearMap.neg_apply]
    rw [h1, h2]
    abel
  rw [hdiff, h4, neg_zero]

/-- Verification of `\eqref{ee6}` for a Hom-GD bialgebra `G`. -/
theorem homGDEq6_eq_zero (G : HomGelfandDorfmanBialgebra R A) (u v w : A) :
    homGDEq6 G.mul G.α u v w = 0 := by
  have hr1 := G.mul_hom_right_comm w v u
  have hr2 := G.mul_hom_right_comm u w v
  have ha := G.mul_hom_assoc_symm w u v
  simp only [homGDEq6, two_smul, map_add, LinearMap.add_apply]
  calc
    G.mul (G.mul w v) (G.α u) + G.mul (G.mul w v) (G.α u) + G.mul (G.α u) (G.mul w v) -
        (G.mul (G.mul u w) (G.α v) + G.mul (G.mul w u) (G.α v)) -
        G.mul (G.α w) (G.mul u v) =
      (G.mul (G.mul w v) (G.α u) - G.mul (G.mul w u) (G.α v)) +
        (G.mul (G.mul w v) (G.α u) - G.mul (G.mul w u) (G.α v)) +
        ((G.mul (G.mul w u) (G.α v) - G.mul (G.α w) (G.mul u v)) -
          (G.mul (G.mul u w) (G.α v) - G.mul (G.α u) (G.mul w v))) := by abel
    _ = 0 + 0 + 0 := by rw [hr1, ha, sub_self, sub_self]
    _ = 0 := by abel

/-- Verification of `\eqref{ee7}` for a Hom-GD bialgebra `G`. -/
theorem homGDEq7_eq_zero (G : HomGelfandDorfmanBialgebra R A) (u v w : A) :
    homGDEq7 G.mul G.α u v w = 0 := by
  have h6 := homGDEq6_eq_zero G v u w
  have hvw : G.mul v w + G.mul w v = G.mul w v + G.mul v w := add_comm _ _
  have hdiff : homGDEq7 G.mul G.α u v w = -homGDEq6 G.mul G.α v u w := by
    simp only [homGDEq7, homGDEq6, hvw]
    abel
  rw [hdiff, h6, neg_zero]

/-- Verification of `\eqref{ee8}` for a Hom-GD bialgebra `G`. -/
theorem homGDEq8_eq_zero (G : HomGelfandDorfmanBialgebra R A) (u v w : A) :
    homGDEq8 G.mul G.α u v w = 0 := by
  have hr1 := G.mul_hom_right_comm w v u
  have hr2 := G.mul_hom_right_comm u v w
  have ha := G.mul_hom_assoc_symm w u v
  calc
    homGDEq8 G.mul G.α u v w =
      (G.mul (G.mul w v) (G.α u) - G.mul (G.mul w u) (G.α v)) -
        (G.mul (G.mul u v) (G.α w) - G.mul (G.mul u w) (G.α v)) +
        ((G.mul (G.mul w u) (G.α v) - G.mul (G.α w) (G.mul u v)) -
          (G.mul (G.mul u w) (G.α v) - G.mul (G.α u) (G.mul w v))) := by
      simp only [homGDEq8]
      abel
    _ = 0 := by rw [hr1, hr2, ha]; abel

/-- Verification of `\eqref{ee9}` for a Hom-GD bialgebra `G`. -/
theorem homGDEq9_eq_zero (G : HomGelfandDorfmanBialgebra R A) (u v w : A) :
    homGDEq9 G.mul G.α u v w = 0 :=
  homGDEq8_eq_zero G v u w

/-- Verification of `\eqref{ee10}` for a Hom-GD bialgebra `G`. -/
theorem homGDEq10_eq_zero (G : HomGelfandDorfmanBialgebra R A) (u v w : A) :
    homGDEq10 G.mul G.α u v w = 0 := by
  have ha1 := G.mul_hom_assoc_symm v u w
  have ha2 := G.mul_hom_assoc_symm v w u
  have ha3 := G.mul_hom_assoc_symm w u v
  have hr1 := G.mul_hom_right_comm w v u
  calc
    homGDEq10 G.mul G.α u v w =
      ((G.mul (G.mul v u) (G.α w) - G.mul (G.α v) (G.mul u w)) -
          (G.mul (G.mul u v) (G.α w) - G.mul (G.α u) (G.mul v w))) +
        ((G.mul (G.mul v w) (G.α u) - G.mul (G.α v) (G.mul w u)) -
          (G.mul (G.mul w v) (G.α u) - G.mul (G.α w) (G.mul v u))) +
        ((G.mul (G.mul w u) (G.α v) - G.mul (G.α w) (G.mul u v)) -
          (G.mul (G.mul u w) (G.α v) - G.mul (G.α u) (G.mul w v))) +
        2 • (G.mul (G.mul w v) (G.α u) - G.mul (G.mul w u) (G.α v)) := by
      simp only [homGDEq10, map_add, LinearMap.add_apply, two_smul]
      abel
    _ = 0 := by rw [ha1, ha2, ha3, hr1]; abel

end HomJacobiEquations

/-! ### 4. Degree-2 Condition and Theorem 5.2 (`\label{main}`) -/

section MainTheorem

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- A `HomLieConformalAlgebra` on `FreeDiffModule R A` has *generator degree `≤ m`* if every
generator bracket `[u_λ v]` (`u, v ∈ A`) has the form `∑_{j ≥ 0, i + j < m} ∂^i w_{i, j} λ^j`. -/
def IsGeneratorDegreeLe (H : HomLieConformalAlgebra R (FreeDiffModule R A)) (m : ℕ) : Prop :=
  ∀ u v : A, ∀ j : ℕ, ∃ w : Fin (m - j) → FreeDiffModule R A,
    H.bracket (Finsupp.single 0 u) (Finsupp.single 0 v) j =
      ∑ i : Fin (m - j), (H.partialOp ^ (i : ℕ)) (w i)

/-- Quadratic form characterization (`\eqref{quadratic}`) on generators of `FreeDiffModule R A`:
`IsGeneratorDegreeLe H 2` holds iff every `[u_λ v]` has the form `c₀₀ + ∂ c₁₀ + λ c₀₁`. -/
theorem isGeneratorDegreeLe_two_iff (H : HomLieConformalAlgebra R (FreeDiffModule R A)) :
    IsGeneratorDegreeLe H 2 ↔
      ∀ u v : A, ∃ c₀₀ c₁₀ c₀₁ : FreeDiffModule R A,
        H.bracket (Finsupp.single 0 u) (Finsupp.single 0 v) =
          Finsupp.single 0 (c₀₀ + H.partialOp c₁₀) + Finsupp.single 1 c₀₁ := by
  refine ⟨fun h u v ↦ ?_, fun h u v j ↦ ?_⟩
  · obtain ⟨w₀, hw₀⟩ := h u v 0
    obtain ⟨w₁, hw₁⟩ := h u v 1
    refine ⟨w₀ ⟨0, by omega⟩, w₀ ⟨1, by omega⟩, w₁ ⟨0, by omega⟩, ?_⟩
    refine Finsupp.ext fun j ↦ ?_
    rcases j with _ | _ | j
    · rw [hw₀]
      simp [Fin.sum_univ_two]
    · rw [hw₁]
      simp
    · obtain ⟨w₂, hw₂⟩ := h u v (j + 2)
      have hsub : 2 - (j + 2) = 0 := by omega
      rw [hw₂]
      simp [hsub]
  · obtain ⟨c₀₀, c₁₀, c₀₁, huv⟩ := h u v
    rcases j with _ | _ | j
    · refine ⟨![c₀₀, c₁₀], ?_⟩
      have hw₀ : H.bracket (Finsupp.single 0 u) (Finsupp.single 0 v) 0 =
          c₀₀ + H.partialOp c₁₀ := by simp [huv]
      simp [hw₀, Fin.sum_univ_two]
    · refine ⟨![c₀₁], ?_⟩
      have hw₁ : H.bracket (Finsupp.single 0 u) (Finsupp.single 0 v) 1 = c₀₁ := by simp [huv]
      simp [hw₁]
    · refine ⟨fun i ↦ Fin.elim0 (by simpa using i), ?_⟩
      have hwj : H.bracket (Finsupp.single 0 u) (Finsupp.single 0 v) (j + 2) = 0 := by simp [huv]
      simp [hwj]

/-- A `HomLieConformalAlgebra` on `ℛ_𝒜 = Polynomial R ⊗[R] A` has *generator degree `≤ m`* if
every generator bracket `[(1 ⊗ u)_λ (1 ⊗ v)]` has the form
`∑_{j ≥ 0, i + j < m} ∂^i w_{i, j} λ^j`. -/
def IsTensorGeneratorDegreeLe (H : HomLieConformalAlgebra R (Polynomial R ⊗[R] A)) (m : ℕ) :
    Prop :=
  ∀ u v : A, ∀ j : ℕ, ∃ w : Fin (m - j) → (Polynomial R ⊗[R] A),
    H.bracket ((1 : Polynomial R) ⊗ₜ[R] u) ((1 : Polynomial R) ⊗ₜ[R] v) j =
      ∑ i : Fin (m - j), (H.partialOp ^ (i : ℕ)) (w i)

/-- **Theorem 5.2 (`\label{main}`, `⇒` on `FreeDiffModule R A`)**: Every Hom-GD bialgebra `G`
induces a `HomLieConformalAlgebra` structure on `FreeDiffModule R A`. -/
noncomputable def HomGelfandDorfmanBialgebra.toFreeHomLieConformalAlgebra
    (G : HomGelfandDorfmanBialgebra R A) :
    HomLieConformalAlgebra R (FreeDiffModule R A) :=
  FreeDiffModule.homLieConformalAlgebraOfGenerators
    (homGDGenBracket G.bracket G.mul) G.α
    (homGDGenBracket_skew G.bracket G.mul G.bracket_skew)
    (fun u v w ↦ (homJacobi_gen_iff_eqs G.bracket G.mul G.α u v w).mpr
      ⟨homGDEq1_eq_zero G u v w, homGDEq2_eq_zero G u v w, homGDEq3_eq_zero G u v w,
       homGDEq4_eq_zero G u v w, homGDEq5_eq_zero G u v w, homGDEq6_eq_zero G u v w,
       homGDEq7_eq_zero G u v w, homGDEq8_eq_zero G u v w, homGDEq9_eq_zero G u v w,
       homGDEq10_eq_zero G u v w⟩)

/-- The `HomLieConformalAlgebra` associated to a Hom-GD bialgebra on `FreeDiffModule R A` has
generator degree `2` (`IsGeneratorDegreeLe · 2`). -/
theorem HomGelfandDorfmanBialgebra.toFreeHomLieConformalAlgebra_isGeneratorDegreeLe_two
    (G : HomGelfandDorfmanBialgebra R A) :
    IsGeneratorDegreeLe G.toFreeHomLieConformalAlgebra 2 := by
  rw [isGeneratorDegreeLe_two_iff]
  intro u v
  refine ⟨Finsupp.single 0 (G.bracket v u), Finsupp.single 0 (G.mul v u),
    Finsupp.single 0 (G.mul v u + G.mul u v), ?_⟩
  change FreeDiffModule.extendBracket (homGDGenBracket G.bracket G.mul)
      (Finsupp.single 0 u) (Finsupp.single 0 v) =
    Finsupp.single 0 (Finsupp.single 0 (G.bracket v u) +
      FreeDiffModule.partialOp (Finsupp.single 0 (G.mul v u))) +
    Finsupp.single 1 (Finsupp.single 0 (G.mul v u + G.mul u v))
  rw [FreeDiffModule.extendBracket_zero_zero, homGDGenBracket_apply,
    FreeDiffModule.partialOp_single]

private lemma tensorEquiv_negLambdaSubPartial :
    (mapCoeff (FreeDiffModule.tensorEquiv (R := R) (V := A)).toLinearMap ∘ₗ
      negLambdaSubPartial (polyDiffPartial (R := R) (A := A))) =
    (negLambdaSubPartial (FreeDiffModule.partialOp (R := R)) ∘ₗ
      mapCoeff (FreeDiffModule.tensorEquiv (R := R) (V := A)).toLinearMap) := by
  apply Finsupp.lhom_ext'
  intro k
  refine LinearMap.ext fun z ↦ ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, negLambdaSubPartial_single,
    mapCoeff_single, map_smul, LinearEquiv.coe_coe]
  congr 1
  have hstep : ∀ p,
      mapCoeff (FreeDiffModule.tensorEquiv (R := R) (V := A)).toLinearMap
        (lambdaAddPartial (polyDiffPartial (R := R) (A := A)) p) =
      lambdaAddPartial (FreeDiffModule.partialOp (R := R))
        (mapCoeff (FreeDiffModule.tensorEquiv (R := R) (V := A)).toLinearMap p) := by
    intro p
    refine Finsupp.ext fun m ↦ ?_
    rcases m with _ | m
    · simp [lambdaAddPartial_apply, mulLambda_apply_zero, tensorEquiv_polyDiffPartial]
    · simp [lambdaAddPartial_apply, mulLambda_apply_succ, tensorEquiv_polyDiffPartial]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, hstep, ih]

private lemma tensorEquiv_substLambdaAddMu :
    (mapCoeff (mapCoeff (FreeDiffModule.tensorEquiv (R := R) (V := A)).toLinearMap) ∘ₗ
      substLambdaAddMu (R := R) (M := Polynomial R ⊗[R] A)) =
    (substLambdaAddMu (R := R) (M := FreeDiffModule R A) ∘ₗ
      mapCoeff (mapCoeff (FreeDiffModule.tensorEquiv (R := R) (V := A)).toLinearMap)) := by
  apply Finsupp.lhom_ext'
  intro i
  apply Finsupp.lhom_ext'
  intro k
  refine LinearMap.ext fun z ↦ ?_
  simp [substLambdaAddMu_single_single, map_sum, map_smul]

private lemma tensorEquiv_flipBiPoly :
    (mapCoeff (mapCoeff (FreeDiffModule.tensorEquiv (R := R) (V := A)).toLinearMap) ∘ₗ
      flipBiPoly (R := R) (M := Polynomial R ⊗[R] A)) =
    (flipBiPoly (R := R) (M := FreeDiffModule R A) ∘ₗ
      mapCoeff (mapCoeff (FreeDiffModule.tensorEquiv (R := R) (V := A)).toLinearMap)) := by
  apply Finsupp.lhom_ext'
  intro i
  apply Finsupp.lhom_ext'
  intro k
  refine LinearMap.ext fun z ↦ ?_
  simp

private lemma tensorEquiv_homJacobiTerm1 (br mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A)
    (x y z : Polynomial R ⊗[R] A) (n m : ℕ) :
    FreeDiffModule.tensorEquiv
        (homJacobiTerm1 (polyDiffBracket br mul) (polyDiffAlpha α) x y z n m) =
      homJacobiTerm1 (FreeDiffModule.extendBracket (homGDGenBracket br mul))
        (FreeDiffModule.extendAlpha α)
        (FreeDiffModule.tensorEquiv x) (FreeDiffModule.tensorEquiv y)
        (FreeDiffModule.tensorEquiv z) n m := by
  have h := congrArg (fun f ↦ f m)
    (mapCoeff_tensorEquiv_polyDiffBracket br mul (polyDiffAlpha α x)
      (polyDiffBracket br mul y z n))
  simp only [homJacobiTerm1_def, mapCoeff_apply, LinearEquiv.coe_coe] at h ⊢
  rw [h, tensorEquiv_polyDiffAlpha]
  have hn := congrArg (fun f ↦ f n) (mapCoeff_tensorEquiv_polyDiffBracket br mul y z)
  simp only [mapCoeff_apply, LinearEquiv.coe_coe] at hn
  rw [hn]

private lemma tensorEquiv_homJacobiTerm2 (br mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A)
    (x y z : Polynomial R ⊗[R] A) (n m : ℕ) :
    FreeDiffModule.tensorEquiv
        (homJacobiTerm2 (polyDiffBracket br mul) (polyDiffAlpha α) x y z n m) =
      homJacobiTerm2 (FreeDiffModule.extendBracket (homGDGenBracket br mul))
        (FreeDiffModule.extendAlpha α)
        (FreeDiffModule.tensorEquiv x) (FreeDiffModule.tensorEquiv y)
        (FreeDiffModule.tensorEquiv z) n m := by
  have hmid :
      mapCoeff (mapCoeff (FreeDiffModule.tensorEquiv (R := R) (V := A)).toLinearMap)
        (mapCoeff ((polyDiffBracket br mul).flip (polyDiffAlpha α z))
          (polyDiffBracket br mul x y)) =
      mapCoeff ((FreeDiffModule.extendBracket (homGDGenBracket br mul)).flip
          (FreeDiffModule.extendAlpha α (FreeDiffModule.tensorEquiv z)))
        (FreeDiffModule.extendBracket (homGDGenBracket br mul)
          (FreeDiffModule.tensorEquiv x) (FreeDiffModule.tensorEquiv y)) := by
    refine Finsupp.ext fun i ↦ Finsupp.ext fun k ↦ ?_
    have h1 := congrArg (fun f ↦ f k)
      (mapCoeff_tensorEquiv_polyDiffBracket br mul
        (polyDiffBracket br mul x y i) (polyDiffAlpha α z))
    have h2 := congrArg (fun f ↦ f i) (mapCoeff_tensorEquiv_polyDiffBracket br mul x y)
    simp only [mapCoeff_apply, LinearMap.flip_apply, LinearEquiv.coe_coe] at h1 h2 ⊢
    rw [h1, h2, tensorEquiv_polyDiffAlpha]
  have htot := congrArg (fun f ↦ f n m)
    (LinearMap.congr_fun tensorEquiv_substLambdaAddMu
      (mapCoeff ((polyDiffBracket br mul).flip (polyDiffAlpha α z))
        (polyDiffBracket br mul x y)))
  simp only [LinearMap.comp_apply, mapCoeff_apply, LinearEquiv.coe_coe] at htot hmid
  rw [homJacobiTerm2_def, homJacobiTerm2_def, htot, hmid]

private lemma tensorEquiv_homJacobiTerm3 (br mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A)
    (x y z : Polynomial R ⊗[R] A) (n m : ℕ) :
    FreeDiffModule.tensorEquiv
        (homJacobiTerm3 (polyDiffBracket br mul) (polyDiffAlpha α) x y z n m) =
      homJacobiTerm3 (FreeDiffModule.extendBracket (homGDGenBracket br mul))
        (FreeDiffModule.extendAlpha α)
        (FreeDiffModule.tensorEquiv x) (FreeDiffModule.tensorEquiv y)
        (FreeDiffModule.tensorEquiv z) n m := by
  have hmid :
      mapCoeff (mapCoeff (FreeDiffModule.tensorEquiv (R := R) (V := A)).toLinearMap)
        (mapCoeff (polyDiffBracket br mul (polyDiffAlpha α y))
          (polyDiffBracket br mul x z)) =
      mapCoeff (FreeDiffModule.extendBracket (homGDGenBracket br mul)
          (FreeDiffModule.extendAlpha α (FreeDiffModule.tensorEquiv y)))
        (FreeDiffModule.extendBracket (homGDGenBracket br mul)
          (FreeDiffModule.tensorEquiv x) (FreeDiffModule.tensorEquiv z)) := by
    refine Finsupp.ext fun i ↦ Finsupp.ext fun k ↦ ?_
    have h1 := congrArg (fun f ↦ f k)
      (mapCoeff_tensorEquiv_polyDiffBracket br mul (polyDiffAlpha α y)
        (polyDiffBracket br mul x z i))
    have h2 := congrArg (fun f ↦ f i) (mapCoeff_tensorEquiv_polyDiffBracket br mul x z)
    simp only [mapCoeff_apply, LinearEquiv.coe_coe] at h1 h2 ⊢
    rw [h1, h2, tensorEquiv_polyDiffAlpha]
  have htot := congrArg (fun f ↦ f n m)
    (LinearMap.congr_fun tensorEquiv_flipBiPoly
      (mapCoeff (polyDiffBracket br mul (polyDiffAlpha α y))
        (polyDiffBracket br mul x z)))
  simp only [LinearMap.comp_apply, mapCoeff_apply, LinearEquiv.coe_coe] at htot hmid
  rw [homJacobiTerm3_def, homJacobiTerm3_def, htot, hmid]

/-- **Theorem 5.2 (`\label{main}`, `⇒` on `ℛ_𝒜 = Polynomial R ⊗[R] A`)**: Every Hom-GD bialgebra
`G` induces a `HomLieConformalAlgebra` structure on `ℛ_𝒜 = Polynomial R ⊗[R] A` via `\eqref{*}`
and `\eqref{**}`. -/
noncomputable def HomGelfandDorfmanBialgebra.toHomLieConformalAlgebra
    (G : HomGelfandDorfmanBialgebra R A) :
    HomLieConformalAlgebra R (Polynomial R ⊗[R] A) where
  partialOp := polyDiffPartial
  α := polyDiffAlpha G.α
  bracket := polyDiffBracket G.bracket G.mul
  alpha_comm_partial := by
    refine LinearMap.ext fun x ↦ ?_
    apply FreeDiffModule.tensorEquiv.injective
    simp only [LinearMap.comp_apply, tensorEquiv_polyDiffAlpha, tensorEquiv_polyDiffPartial]
    exact LinearMap.congr_fun G.toFreeHomLieConformalAlgebra.alpha_comm_partial
      (FreeDiffModule.tensorEquiv x)
  partial_bracket x y := by
    refine Finsupp.ext fun n ↦ ?_
    apply FreeDiffModule.tensorEquiv.injective
    have h1 := congrArg (fun f ↦ f n)
      (mapCoeff_tensorEquiv_polyDiffBracket G.bracket G.mul (polyDiffPartial x) y)
    have hfree := congrArg (fun f ↦ f n)
      (G.toFreeHomLieConformalAlgebra.partial_bracket
        (FreeDiffModule.tensorEquiv x) (FreeDiffModule.tensorEquiv y))
    dsimp only [HomGelfandDorfmanBialgebra.toFreeHomLieConformalAlgebra] at hfree
    rw [FreeDiffModule.homLieConformalAlgebraOfGenerators_bracket,
      FreeDiffModule.homLieConformalAlgebraOfGenerators_partialOp] at hfree
    simp only [mapCoeff_apply, LinearEquiv.coe_coe] at h1
    rw [h1, tensorEquiv_polyDiffPartial, hfree]
    cases n with
    | zero =>
      simp only [Finsupp.neg_apply, mulLambda_apply_zero, neg_zero, map_zero]
    | succ n =>
      have h2 := congrArg (fun f ↦ f n)
        (mapCoeff_tensorEquiv_polyDiffBracket G.bracket G.mul x y)
      simp only [mapCoeff_apply, LinearEquiv.coe_coe] at h2
      simp only [Finsupp.neg_apply, mulLambda_apply_succ, map_neg, h2]
  skew x y := by
    refine Finsupp.ext fun n ↦ ?_
    apply FreeDiffModule.tensorEquiv.injective
    have h1 := congrArg (fun f ↦ f n)
      (mapCoeff_tensorEquiv_polyDiffBracket G.bracket G.mul x y)
    have hfree := congrArg (fun f ↦ f n)
      (G.toFreeHomLieConformalAlgebra.skew
        (FreeDiffModule.tensorEquiv x) (FreeDiffModule.tensorEquiv y))
    dsimp only [HomGelfandDorfmanBialgebra.toFreeHomLieConformalAlgebra] at hfree
    rw [FreeDiffModule.homLieConformalAlgebraOfGenerators_bracket,
      FreeDiffModule.homLieConformalAlgebraOfGenerators_partialOp] at hfree
    simp only [mapCoeff_apply, LinearEquiv.coe_coe] at h1
    rw [h1, hfree]
    simp only [Finsupp.neg_apply, map_neg]
    congr 1
    have h3 := congrArg (fun f ↦ f n)
      (LinearMap.congr_fun tensorEquiv_negLambdaSubPartial
        (polyDiffBracket G.bracket G.mul y x))
    simp only [LinearMap.comp_apply, mapCoeff_apply, LinearEquiv.coe_coe] at h3
    rw [h3, mapCoeff_tensorEquiv_polyDiffBracket]
  hom_jacobi x y z := by
    refine Finsupp.ext fun n ↦ Finsupp.ext fun m ↦ ?_
    apply FreeDiffModule.tensorEquiv.injective
    have hjac := congrArg (fun f ↦ f n m)
      (G.toFreeHomLieConformalAlgebra.hom_jacobi
        (FreeDiffModule.tensorEquiv x) (FreeDiffModule.tensorEquiv y)
        (FreeDiffModule.tensorEquiv z))
    dsimp only [HomGelfandDorfmanBialgebra.toFreeHomLieConformalAlgebra] at hjac
    rw [FreeDiffModule.homLieConformalAlgebraOfGenerators_bracket,
      FreeDiffModule.homLieConformalAlgebraOfGenerators_α] at hjac
    simp only [Finsupp.add_apply, map_add,
      tensorEquiv_homJacobiTerm1, tensorEquiv_homJacobiTerm2, tensorEquiv_homJacobiTerm3, hjac]

/-- The `HomLieConformalAlgebra` on `ℛ_𝒜 = Polynomial R ⊗[R] A` has generator degree `2`
(`IsTensorGeneratorDegreeLe · 2`). -/
theorem HomGelfandDorfmanBialgebra.toHomLieConformalAlgebra_isGeneratorDegreeLe_two
    (G : HomGelfandDorfmanBialgebra R A) :
    IsTensorGeneratorDegreeLe G.toHomLieConformalAlgebra 2 := by
  intro u v j
  rcases j with _ | _ | j
  · refine ⟨![(1 : Polynomial R) ⊗ₜ[R] G.bracket v u, (1 : Polynomial R) ⊗ₜ[R] G.mul v u], ?_⟩
    dsimp only [HomGelfandDorfmanBialgebra.toHomLieConformalAlgebra]
    rw [polyDiffBracket_one_tmul]
    simp only [Nat.sub_zero, Fin.sum_univ_two, Fin.val_zero, pow_zero, one_apply_eq_self,
      Matrix.cons_val_zero, Fin.val_one, pow_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Finsupp.add_apply, Finsupp.single_eq_same]
    have h0 : Finsupp.single 1 ((1 : Polynomial R) ⊗ₜ[R] (G.mul v u + G.mul u v)) 0 = 0 :=
      Finsupp.single_eq_of_ne (by decide)
    rw [h0, add_zero]
    congr 1
    apply FreeDiffModule.tensorEquiv.injective
    rw [tensorEquiv_polyDiffPartial, tensorEquiv_one_tmul, FreeDiffModule.partialOp_single]
    have hX : (Polynomial.X : Polynomial R) = Polynomial.monomial 1 (1 : R) := rfl
    rw [hX, tensorEquiv_monomial_one_tmul]
  · refine ⟨![(1 : Polynomial R) ⊗ₜ[R] (G.mul v u + G.mul u v)], ?_⟩
    dsimp only [HomGelfandDorfmanBialgebra.toHomLieConformalAlgebra]
    rw [polyDiffBracket_one_tmul]
    simp
  · refine ⟨fun i ↦ Fin.elim0 (by simpa using i), ?_⟩
    have hsub : 2 - (j + 2) = 0 := by omega
    dsimp only [HomGelfandDorfmanBialgebra.toHomLieConformalAlgebra]
    rw [polyDiffBracket_one_tmul]
    simp [hsub]

/-- Construct a `HomGelfandDorfmanBialgebra R A` from skew-symmetry of `br` and vanishing of the
10 generator Hom-Jacobi equations `homGDEq1`–`homGDEq10`. -/
def homGelfandDorfmanBialgebraOfGenEqs
    (br mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A)
    (hskew : ∀ u v : A, br u v = -br v u)
    (heqs : ∀ u v w : A,
      homGDEq1 br α u v w = 0 ∧ homGDEq2 br mul α u v w = 0 ∧ homGDEq3 mul α u v w = 0 ∧
      homGDEq4 br mul α u v w = 0 ∧ homGDEq5 br mul α u v w = 0 ∧ homGDEq6 mul α u v w = 0 ∧
      homGDEq7 mul α u v w = 0 ∧ homGDEq8 mul α u v w = 0 ∧ homGDEq9 mul α u v w = 0 ∧
      homGDEq10 mul α u v w = 0) :
    HomGelfandDorfmanBialgebra R A := by
  have hright : ∀ u v w : A, mul (mul u v) (α w) = mul (mul u w) (α v) := by
    intro u v w
    exact sub_eq_zero.mp (heqs w v u).2.2.1
  refine
    { bracket := br
      mul := mul
      α := α
      bracket_skew := hskew
      bracket_hom_jacobi := fun u v w ↦ ?_
      mul_hom_assoc_symm := fun u v w ↦ ?_
      mul_hom_right_comm := hright
      hom_compat := fun u v w ↦ ?_ }
  · have e1 := (heqs u v w).1
    simp only [homGDEq1] at e1
    have hwv : br w v = -br v w := hskew w v
    have hwu : br w u = -br u w := hskew w u
    have hvu : br v u = -br u v := hskew v u
    have hw_uv : br (α w) (br u v) = -br (br u v) (α w) := hskew _ _
    rw [hwv, hwu, hvu, map_neg, LinearMap.neg_apply, map_neg, LinearMap.neg_apply,
      map_neg, hw_uv, neg_neg] at e1
    rw [← neg_eq_zero]
    calc
      -(br (br u v) (α w) + br (br v w) (α u) + br (br w u) (α v)) =
        -br (br v w) (α u) - -br (br u w) (α v) - br (br u v) (α w) := by
          rw [hwu, map_neg, LinearMap.neg_apply]
          abel
      _ = 0 := e1
  · have e8 := (heqs u w v).2.2.2.2.2.2.2.1
    simp only [homGDEq8] at e8
    rw [hright v w u, hright u w v] at e8
    exact sub_eq_zero.mp (by
      calc
        (mul (mul u v) (α w) - mul (α u) (mul v w)) -
            (mul (mul v u) (α w) - mul (α v) (mul u w)) =
          -(mul (mul v u) (α w) + mul (α u) (mul v w) -
            mul (α v) (mul u w) - mul (mul u v) (α w)) := by abel
        _ = -0 := by rw [e8]
        _ = 0 := neg_zero)
  · have e2 := (heqs w v u).2.1
    simp only [homGDEq2] at e2
    calc
      br (mul u v) (α w) - br (mul u w) (α v) +
          mul (br u v) (α w) - mul (br u w) (α v) - mul (α u) (br v w) =
        (mul (br u v) (α w) + br (mul u v) (α w)) -
          (mul (br u w) (α v) + br (mul u w) (α v) + mul (α u) (br v w)) := by abel
      _ = 0 := e2

/-- **Theorem 5.2 (`\label{main}`, `⇐` on `FreeDiffModule R A`)**: If `(FreeDiffModule R A,
partialOp, extendBracket (homGDGenBracket br mul), extendAlpha α)` is a `HomLieConformalAlgebra`,
then `(A, br, mul, α)` forms a Hom Gel'fand–Dorfman bialgebra. -/
def homGelfandDorfmanBialgebraOfFreeConformal
    (br mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A)
    (H : HomLieConformalAlgebra R (FreeDiffModule R A))
    (hpartial : H.partialOp = FreeDiffModule.partialOp)
    (hbr : H.bracket = FreeDiffModule.extendBracket (homGDGenBracket br mul))
    (hα : H.α = FreeDiffModule.extendAlpha α) :
    HomGelfandDorfmanBialgebra R A :=
  homGelfandDorfmanBialgebraOfGenEqs br mul α
    ((homGDGenBracket_skew_iff br mul).mp fun u v ↦ by
      have hs := H.skew (Finsupp.single 0 u) (Finsupp.single 0 v)
      rw [hbr, hpartial, FreeDiffModule.extendBracket_zero_zero,
        FreeDiffModule.extendBracket_zero_zero] at hs
      exact hs)
    (fun u v w ↦ (homJacobi_gen_iff_eqs br mul α u v w).mp <| by
      have hj := H.hom_jacobi (Finsupp.single 0 u) (Finsupp.single 0 v) (Finsupp.single 0 w)
      rw [hbr, hα] at hj
      exact hj)

/-- **Theorem 5.2 (`\label{main}`, `⇐` on `ℛ_𝒜 = Polynomial R ⊗[R] A`)**: If `(ℛ_𝒜,
polyDiffPartial, polyDiffBracket br mul, polyDiffAlpha α)` is a `HomLieConformalAlgebra`, then
`(A, br, mul, α)` forms a Hom Gel'fand–Dorfman bialgebra. -/
def homGelfandDorfmanBialgebraOfConformal
    (br mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A)
    (H : HomLieConformalAlgebra R (Polynomial R ⊗[R] A))
    (hpartial : H.partialOp = polyDiffPartial)
    (hbr : H.bracket = polyDiffBracket br mul)
    (hα : H.α = polyDiffAlpha α) :
    HomGelfandDorfmanBialgebra R A :=
  homGelfandDorfmanBialgebraOfGenEqs br mul α
    ((homGDGenBracket_skew_iff br mul).mp fun u v ↦ by
      have hs := H.skew ((1 : Polynomial R) ⊗ₜ[R] u) ((1 : Polynomial R) ⊗ₜ[R] v)
      rw [hbr, hpartial] at hs
      refine Finsupp.ext fun n ↦ ?_
      have hn := congrArg (fun f ↦ f n) hs
      have h1 := congrArg (fun f ↦ f n)
        (mapCoeff_tensorEquiv_polyDiffBracket br mul
          ((1 : Polynomial R) ⊗ₜ[R] u) ((1 : Polynomial R) ⊗ₜ[R] v))
      have h3 := congrArg (fun f ↦ f n)
        (LinearMap.congr_fun tensorEquiv_negLambdaSubPartial
          (polyDiffBracket br mul ((1 : Polynomial R) ⊗ₜ[R] v) ((1 : Polynomial R) ⊗ₜ[R] u)))
      simp only [LinearMap.comp_apply, mapCoeff_apply, LinearEquiv.coe_coe,
        tensorEquiv_one_tmul, FreeDiffModule.extendBracket_zero_zero] at h1 h3
      rw [← h1, hn]
      simp only [Finsupp.neg_apply, map_neg]
      rw [h3, mapCoeff_tensorEquiv_polyDiffBracket, tensorEquiv_one_tmul, tensorEquiv_one_tmul,
        FreeDiffModule.extendBracket_zero_zero])
    (fun u v w ↦ (homJacobi_gen_iff_eqs br mul α u v w).mp <| by
      have hj := H.hom_jacobi
        ((1 : Polynomial R) ⊗ₜ[R] u) ((1 : Polynomial R) ⊗ₜ[R] v) ((1 : Polynomial R) ⊗ₜ[R] w)
      rw [hbr, hα] at hj
      refine Finsupp.ext fun n ↦ Finsupp.ext fun m ↦ ?_
      have hnm := congrArg (fun f ↦ FreeDiffModule.tensorEquiv (f n m)) hj
      simp only [Finsupp.add_apply, map_add, tensorEquiv_homJacobiTerm1,
        tensorEquiv_homJacobiTerm2, tensorEquiv_homJacobiTerm3, tensorEquiv_one_tmul] at hnm
      exact hnm)

/-- **Theorem 5.2 (`\label{main}` on `FreeDiffModule R A`)**: `(A, br, mul, α)` admits a Hom-GD
bialgebra structure if and only if `(FreeDiffModule R A, partialOp, extendBracket (homGDGenBracket
br mul), extendAlpha α)` admits a `HomLieConformalAlgebra` structure of generator degree `2`. -/
theorem isHomGD_iff_isFreeHomLieConformal_deg_two
    (br mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) :
    (∃ G : HomGelfandDorfmanBialgebra R A,
        G.bracket = br ∧ G.mul = mul ∧ G.α = α) ↔
      ∃ H : HomLieConformalAlgebra R (FreeDiffModule R A),
        H.partialOp = FreeDiffModule.partialOp ∧
        H.bracket = FreeDiffModule.extendBracket (homGDGenBracket br mul) ∧
        H.α = FreeDiffModule.extendAlpha α ∧
        IsGeneratorDegreeLe H 2 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨G, rfl, rfl, rfl⟩
    exact ⟨G.toFreeHomLieConformalAlgebra, rfl, rfl, rfl,
      G.toFreeHomLieConformalAlgebra_isGeneratorDegreeLe_two⟩
  · rintro ⟨H, hpartial, hbr, hα, _⟩
    exact ⟨homGelfandDorfmanBialgebraOfFreeConformal br mul α H hpartial hbr hα, rfl, rfl, rfl⟩

/-- **Theorem 5.2 (`\label{main}` on `ℛ_𝒜 = Polynomial R ⊗[R] A`)**: `(A, br, mul, α)` admits a
Hom-GD bialgebra structure if and only if `(ℛ_𝒜, polyDiffPartial, polyDiffBracket br mul,
polyDiffAlpha α)` admits a `HomLieConformalAlgebra` structure of generator degree `2`. -/
theorem isHomGD_iff_isHomLieConformal_deg_two
    (br mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) :
    (∃ G : HomGelfandDorfmanBialgebra R A,
        G.bracket = br ∧ G.mul = mul ∧ G.α = α) ↔
      ∃ H : HomLieConformalAlgebra R (Polynomial R ⊗[R] A),
        H.partialOp = polyDiffPartial ∧
        H.bracket = polyDiffBracket br mul ∧
        H.α = polyDiffAlpha α ∧
        IsTensorGeneratorDegreeLe H 2 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨G, rfl, rfl, rfl⟩
    exact ⟨G.toHomLieConformalAlgebra, rfl, rfl, rfl,
      G.toHomLieConformalAlgebra_isGeneratorDegreeLe_two⟩
  · rintro ⟨H, hpartial, hbr, hα, _⟩
    exact ⟨homGelfandDorfmanBialgebraOfConformal br mul α H hpartial hbr hα, rfl, rfl, rfl⟩

end MainTheorem

end Papers.arxiv_1401_3610
