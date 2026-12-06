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

public import Mathlib.Algebra.GroupWithZero.Action.End
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_1401_3610.Constructions

/-!
# Explicit Examples of Hom Gel'fand–Dorfman Bialgebras

Formalizes the four concrete families of Hom Gel'fand–Dorfman bialgebras constructed in Section 3
of Lamei Yuan, *Hom Gel'fand-Dorfman bialgebras and Hom-Lie conformal algebras*
(`arXiv:1401.3610v1`):

1. **Semigroup-polynomial Hom-GD bialgebra**: `SemigroupPolySpace Δ` (`(Δ × ℕ) →₀ ℂ`) with Xu's
   simple Novikov multiplication `x_{a, i} ∘ x_{b, j} = (b + ξ) x_{a+b, i+j} + j x_{a+b, i+j-1}`
   and exponential endomorphism `α(x_{a, j}) = exp(a) x_{a, j}` (`semigroupPolyHomGD`).
2. **Polynomial shift-derivation Hom-GD bialgebra**: `ℂ[X]` with `D = d/dX` and shift
   automorphism `α(f)(X) = f(X + c)` (`polyShiftHomGD`).
3. **Exponential of a nilpotent derivation**: `expDerivation D n = ∑_{k < n} (1 / k!) D^k` on any
   commutative `R`-algebra over a `ℚ`-algebra `R` with `D^n = 0` (`nilpotentExpHomGD`).
4. **Group-algebra exponential-character Hom-GD bialgebra**: `AddMonoidAlgebra ℂ Δ` for an
   additive subgroup `Δ ≤ ℂ` and additive homomorphism `f : Δ →+ ℂ`, with `α(x_a) = exp(a) x_a`,
   `∂(x_a) = f(a) x_a`, product `x_a ∘ x_b = (f(b) + λ) exp(a + b) x_{a + b}`, and amended
   bracket `[x_a, x_b]⁻ = (f(b) - f(a)) exp(a + b) x_{a + b}` (`groupAlgExpHomGD`).

## Main declarations

- `Papers.«arxiv-1401.3610».SemigroupPolySpace`,
  `Papers.«arxiv-1401.3610».semigroupPolyBasis`,
  `Papers.«arxiv-1401.3610».semigroupPolyMul`,
  `Papers.«arxiv-1401.3610».isNovikovBilin_semigroupPolyMul`,
  `Papers.«arxiv-1401.3610».semigroupPolyGD`,
  `Papers.«arxiv-1401.3610».semigroupPolyAlpha`,
  `Papers.«arxiv-1401.3610».semigroupPolyHomGD`.
- `Papers.«arxiv-1401.3610».polyShiftEnd`,
  `Papers.«arxiv-1401.3610».polyShiftEnd_comm_derivative`,
  `Papers.«arxiv-1401.3610».polyShiftHomGD`.
- `Papers.«arxiv-1401.3610».expDerivation`,
  `Papers.«arxiv-1401.3610».expDerivation_comm_derivation`,
  `Papers.«arxiv-1401.3610».nilpotentExpHomGD`.
- `Papers.«arxiv-1401.3610».groupAlgExpEnd`,
  `Papers.«arxiv-1401.3610».groupAlgHomDeriv`,
  `Papers.«arxiv-1401.3610».groupAlgExpHomGD`,
  `Papers.«arxiv-1401.3610».groupAlgExpHomGD_mul_single`,
  `Papers.«arxiv-1401.3610».groupAlgExpHomGD_bracket_single`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1401.3610v1`):
- Sec. 3, Ex. 3.6 (`\label{ex3}`): `SemigroupPolySpace`, `semigroupPolyBasis`,
  `semigroupPolyMul`, `isNovikovBilin_semigroupPolyMul`, `semigroupPolyGD`, `semigroupPolyAlpha`,
  `semigroupPolyHomGD`.
- Sec. 3, Ex. 3.11: `polyShiftEnd`, `polyShiftEnd_comm_derivative`, `polyShiftHomGD`.
- Sec. 3, Ex. 3.12: `expDerivation`, `expDerivation_comm_derivation`, `nilpotentExpHomGD`.
- Sec. 3, Ex. 3.13 (`\label{ex2}`): `groupAlgExpEnd`, `groupAlgHomDeriv`, `groupAlgExpHomGD`,
  `groupAlgExpHomGD_mul_single`, `groupAlgExpHomGD_bracket_single`.

## Formalization notes

- In Sec. 3, Ex. 3.13 (`\label{ex2}`, line 492 of `main.tex`), the
  commutator bracket on basis elements `x_a, x_b` is printed as `f(a + b) e^{a + b} x_{a + b}`
  rather than `(f(b) - f(a)) e^{a + b} x_{a + b}`. `groupAlgExpHomGD_bracket_single` proves the
  amended formula; see `Papers/arxiv-1401.3610/README.md` (`## Formalization Notes`) and
  `Papers/arxiv-1401.3610/Errata.lean`.
-/

@[expose] public section

namespace Papers.arxiv_1401_3610

open Finsupp Finset

/-! ### 1. Example 3.6: Semigroup-Polynomial Novikov and Hom-GD Bialgebras -/

section SemigroupPolyExample

/-- The complex vector space `𝒜_{Δ, Γ}` with basis `{x_{a, j} | (a, j) ∈ Δ × ℕ}` for an
additive subgroup `Δ ≤ ℂ`. -/
abbrev SemigroupPolySpace (Δ : AddSubgroup ℂ) := (Δ × ℕ) →₀ ℂ

/-- Standard basis vector `x_{a, j}` of `SemigroupPolySpace Δ`. -/
noncomputable def semigroupPolyBasis (Δ : AddSubgroup ℂ) (a : Δ) (j : ℕ) :
    SemigroupPolySpace Δ :=
  Finsupp.single (a, j) 1

/-- Basis multiplication `x_{a, i} ∘ x_{b, j} = (b + ξ) x_{a+b, i+j} + j x_{a+b, i+j-1}`. -/
noncomputable def semigroupPolyBasisMul (Δ : AddSubgroup ℂ) (ξ : ℂ) (p q : Δ × ℕ) :
    SemigroupPolySpace Δ :=
  ((q.1 : ℂ) + ξ) • semigroupPolyBasis Δ (p.1 + q.1) (p.2 + q.2) +
    (q.2 : ℂ) • semigroupPolyBasis Δ (p.1 + q.1) (p.2 + q.2 - 1)

/-- Bilinear extension of `semigroupPolyBasisMul` to `SemigroupPolySpace Δ`. -/
noncomputable def semigroupPolyMul (Δ : AddSubgroup ℂ) (ξ : ℂ) :
    SemigroupPolySpace Δ →ₗ[ℂ] SemigroupPolySpace Δ →ₗ[ℂ] SemigroupPolySpace Δ :=
  Finsupp.lsum ℂ fun p ↦
    LinearMap.toSpanSingleton ℂ (SemigroupPolySpace Δ →ₗ[ℂ] SemigroupPolySpace Δ)
      (Finsupp.lsum ℂ fun q ↦
        LinearMap.toSpanSingleton ℂ (SemigroupPolySpace Δ) (semigroupPolyBasisMul Δ ξ p q))

@[simp]
theorem semigroupPolyMul_single_single (Δ : AddSubgroup ℂ) (ξ : ℂ) (a b : Δ) (i j : ℕ) :
    semigroupPolyMul Δ ξ (semigroupPolyBasis Δ a i) (semigroupPolyBasis Δ b j) =
      ((b : ℂ) + ξ) • semigroupPolyBasis Δ (a + b) (i + j) +
        (j : ℂ) • semigroupPolyBasis Δ (a + b) (i + j - 1) := by
  simp [semigroupPolyMul, semigroupPolyBasis, semigroupPolyBasisMul]

private lemma semigroupPolyMul_basis_assoc_left (Δ : AddSubgroup ℂ) (ξ : ℂ)
    (a b c : Δ) (i j k : ℕ) :
    semigroupPolyMul Δ ξ
        (semigroupPolyMul Δ ξ (semigroupPolyBasis Δ a i) (semigroupPolyBasis Δ b j))
        (semigroupPolyBasis Δ c k) =
      (((b : ℂ) + ξ) * ((c : ℂ) + ξ)) • semigroupPolyBasis Δ (a + b + c) (i + j + k) +
        (((b : ℂ) + ξ) * (k : ℂ) + ((c : ℂ) + ξ) * (j : ℂ)) •
          semigroupPolyBasis Δ (a + b + c) (i + j + k - 1) +
        ((j : ℂ) * (k : ℂ)) • semigroupPolyBasis Δ (a + b + c) (i + j + k - 2) := by
  rw [semigroupPolyMul_single_single, map_add, LinearMap.add_apply, map_smul,
    LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
    semigroupPolyMul_single_single, semigroupPolyMul_single_single]
  by_cases hj : j = 0
  · subst hj
    simp only [CharP.cast_eq_zero, zero_smul, add_zero, mul_zero, smul_add, smul_smul, zero_mul]
  · have hsub1 : i + j - 1 + k = i + j + k - 1 := by omega
    have hsub2 : i + j + k - 1 - 1 = i + j + k - 2 := by omega
    rw [hsub1, hsub2]
    simp only [smul_add, smul_smul]
    module

private lemma semigroupPolyMul_basis_assoc_right (Δ : AddSubgroup ℂ) (ξ : ℂ)
    (a b c : Δ) (i j k : ℕ) :
    semigroupPolyMul Δ ξ (semigroupPolyBasis Δ a i)
        (semigroupPolyMul Δ ξ (semigroupPolyBasis Δ b j) (semigroupPolyBasis Δ c k)) =
      (((c : ℂ) + ξ) * ((b : ℂ) + (c : ℂ) + ξ)) •
          semigroupPolyBasis Δ (a + b + c) (i + j + k) +
        (((c : ℂ) + ξ) * ((j : ℂ) + (k : ℂ)) + (k : ℂ) * ((b : ℂ) + (c : ℂ) + ξ)) •
          semigroupPolyBasis Δ (a + b + c) (i + j + k - 1) +
        ((k : ℂ) * ((j : ℂ) + (k : ℂ) - 1)) •
          semigroupPolyBasis Δ (a + b + c) (i + j + k - 2) := by
  rw [semigroupPolyMul_single_single, map_add, map_smul, map_smul,
    semigroupPolyMul_single_single, semigroupPolyMul_single_single]
  by_cases hk : k = 0
  · subst hk
    simp only [add_zero, add_assoc, AddSubgroup.coe_add, CharP.cast_eq_zero, zero_smul, zero_mul,
      smul_add, smul_smul]
  · have hadd : a + (b + c) = a + b + c := (add_assoc a b c).symm
    have hnat : i + (j + k) = i + j + k := (Nat.add_assoc i j k).symm
    have hsub1 : i + (j + k - 1) = i + j + k - 1 := by omega
    have hsub2 : i + j + k - 1 - 1 = i + j + k - 2 := by omega
    have hcast : ((j + k - 1 : ℕ) : ℂ) = (j : ℂ) + (k : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ j + k), Nat.cast_add, Nat.cast_one]
    rw [hadd, hnat, hsub1, hsub2, hcast]
    simp only [AddSubgroup.coe_add, Nat.cast_add, smul_add, smul_smul]
    module

private lemma semigroupPolyMul_basis_right_comm (Δ : AddSubgroup ℂ) (ξ : ℂ)
    (a b c : Δ) (i j k : ℕ) :
    semigroupPolyMul Δ ξ
        (semigroupPolyMul Δ ξ (semigroupPolyBasis Δ a i) (semigroupPolyBasis Δ b j))
        (semigroupPolyBasis Δ c k) =
      semigroupPolyMul Δ ξ
        (semigroupPolyMul Δ ξ (semigroupPolyBasis Δ a i) (semigroupPolyBasis Δ c k))
        (semigroupPolyBasis Δ b j) := by
  rw [semigroupPolyMul_basis_assoc_left, semigroupPolyMul_basis_assoc_left]
  have h1 : a + b + c = a + c + b := add_right_comm a b c
  have h2 : i + j + k = i + k + j := Nat.add_right_comm i j k
  rw [h1, h2]
  congr 1
  · congr 1
    · congr 1; ring
    · congr 1; ring
  · congr 1; ring

private lemma semigroupPolyMul_basis_assoc_symm (Δ : AddSubgroup ℂ) (ξ : ℂ)
    (a b c : Δ) (i j k : ℕ) :
    semigroupPolyMul Δ ξ
        (semigroupPolyMul Δ ξ (semigroupPolyBasis Δ a i) (semigroupPolyBasis Δ b j))
        (semigroupPolyBasis Δ c k) -
      semigroupPolyMul Δ ξ (semigroupPolyBasis Δ a i)
        (semigroupPolyMul Δ ξ (semigroupPolyBasis Δ b j) (semigroupPolyBasis Δ c k)) =
      semigroupPolyMul Δ ξ
        (semigroupPolyMul Δ ξ (semigroupPolyBasis Δ b j) (semigroupPolyBasis Δ a i))
        (semigroupPolyBasis Δ c k) -
      semigroupPolyMul Δ ξ (semigroupPolyBasis Δ b j)
        (semigroupPolyMul Δ ξ (semigroupPolyBasis Δ a i) (semigroupPolyBasis Δ c k)) := by
  rw [semigroupPolyMul_basis_assoc_left, semigroupPolyMul_basis_assoc_right,
    semigroupPolyMul_basis_assoc_left, semigroupPolyMul_basis_assoc_right]
  have hab : a + b + c = b + a + c := by rw [add_comm a b]
  have hij : i + j + k = j + i + k := by rw [Nat.add_comm i j]
  rw [hab, hij]
  module

/-- **Xu's simple Novikov algebra structure** on `SemigroupPolySpace Δ`. -/
theorem isNovikovBilin_semigroupPolyMul (Δ : AddSubgroup ℂ) (ξ : ℂ) :
    IsNovikovBilin (semigroupPolyMul Δ ξ) where
  mul_right_comm x y z := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]
    | single p r =>
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y₁ y₂ hy₁ hy₂ => simp [hy₁, hy₂]
      | single q s =>
        induction z using Finsupp.induction_linear with
        | zero => simp
        | add z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]
        | single u t =>
          have hsp : Finsupp.single p r = r • semigroupPolyBasis Δ p.1 p.2 := by
            simp [semigroupPolyBasis]
          have hsq : Finsupp.single q s = s • semigroupPolyBasis Δ q.1 q.2 := by
            simp [semigroupPolyBasis]
          have hsu : Finsupp.single u t = t • semigroupPolyBasis Δ u.1 u.2 := by
            simp [semigroupPolyBasis]
          rw [hsp, hsq, hsu]
          simp only [map_smul, LinearMap.smul_apply]
          rw [semigroupPolyMul_basis_right_comm]
          module
  assoc_symm x y z := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ =>
      simp only [map_add, LinearMap.add_apply]
      calc
        semigroupPolyMul Δ ξ (semigroupPolyMul Δ ξ x₁ y) z +
            semigroupPolyMul Δ ξ (semigroupPolyMul Δ ξ x₂ y) z -
          (semigroupPolyMul Δ ξ x₁ (semigroupPolyMul Δ ξ y z) +
            semigroupPolyMul Δ ξ x₂ (semigroupPolyMul Δ ξ y z)) =
          (semigroupPolyMul Δ ξ (semigroupPolyMul Δ ξ x₁ y) z -
            semigroupPolyMul Δ ξ x₁ (semigroupPolyMul Δ ξ y z)) +
          (semigroupPolyMul Δ ξ (semigroupPolyMul Δ ξ x₂ y) z -
            semigroupPolyMul Δ ξ x₂ (semigroupPolyMul Δ ξ y z)) := by abel
        _ = (semigroupPolyMul Δ ξ (semigroupPolyMul Δ ξ y x₁) z -
              semigroupPolyMul Δ ξ y (semigroupPolyMul Δ ξ x₁ z)) +
            (semigroupPolyMul Δ ξ (semigroupPolyMul Δ ξ y x₂) z -
              semigroupPolyMul Δ ξ y (semigroupPolyMul Δ ξ x₂ z)) := by rw [hx₁, hx₂]
        _ = semigroupPolyMul Δ ξ (semigroupPolyMul Δ ξ y x₁) z +
              semigroupPolyMul Δ ξ (semigroupPolyMul Δ ξ y x₂) z -
            (semigroupPolyMul Δ ξ y (semigroupPolyMul Δ ξ x₁ z) +
              semigroupPolyMul Δ ξ y (semigroupPolyMul Δ ξ x₂ z)) := by abel
    | single p r =>
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y₁ y₂ hy₁ hy₂ =>
        simp only [map_add, LinearMap.add_apply]
        calc
          semigroupPolyMul Δ ξ (semigroupPolyMul Δ ξ (Finsupp.single p r) y₁) z +
              semigroupPolyMul Δ ξ (semigroupPolyMul Δ ξ (Finsupp.single p r) y₂) z -
            (semigroupPolyMul Δ ξ (Finsupp.single p r) (semigroupPolyMul Δ ξ y₁ z) +
              semigroupPolyMul Δ ξ (Finsupp.single p r) (semigroupPolyMul Δ ξ y₂ z)) =
            (semigroupPolyMul Δ ξ (semigroupPolyMul Δ ξ (Finsupp.single p r) y₁) z -
              semigroupPolyMul Δ ξ (Finsupp.single p r) (semigroupPolyMul Δ ξ y₁ z)) +
            (semigroupPolyMul Δ ξ (semigroupPolyMul Δ ξ (Finsupp.single p r) y₂) z -
              semigroupPolyMul Δ ξ (Finsupp.single p r) (semigroupPolyMul Δ ξ y₂ z)) := by abel
          _ = (semigroupPolyMul Δ ξ (semigroupPolyMul Δ ξ y₁ (Finsupp.single p r)) z -
                semigroupPolyMul Δ ξ y₁ (semigroupPolyMul Δ ξ (Finsupp.single p r) z)) +
              (semigroupPolyMul Δ ξ (semigroupPolyMul Δ ξ y₂ (Finsupp.single p r)) z -
                semigroupPolyMul Δ ξ y₂ (semigroupPolyMul Δ ξ (Finsupp.single p r) z)) := by
            rw [hy₁, hy₂]
          _ = semigroupPolyMul Δ ξ (semigroupPolyMul Δ ξ y₁ (Finsupp.single p r)) z +
                semigroupPolyMul Δ ξ (semigroupPolyMul Δ ξ y₂ (Finsupp.single p r)) z -
              (semigroupPolyMul Δ ξ y₁ (semigroupPolyMul Δ ξ (Finsupp.single p r) z) +
                semigroupPolyMul Δ ξ y₂ (semigroupPolyMul Δ ξ (Finsupp.single p r) z)) := by abel
      | single q s =>
        induction z using Finsupp.induction_linear with
        | zero => simp
        | add z₁ z₂ hz₁ hz₂ =>
          simp only [map_add]
          calc
            semigroupPolyMul Δ ξ
                  (semigroupPolyMul Δ ξ (Finsupp.single p r) (Finsupp.single q s)) z₁ +
                semigroupPolyMul Δ ξ
                  (semigroupPolyMul Δ ξ (Finsupp.single p r) (Finsupp.single q s)) z₂ -
              (semigroupPolyMul Δ ξ (Finsupp.single p r)
                  (semigroupPolyMul Δ ξ (Finsupp.single q s) z₁) +
                semigroupPolyMul Δ ξ (Finsupp.single p r)
                  (semigroupPolyMul Δ ξ (Finsupp.single q s) z₂)) =
              (semigroupPolyMul Δ ξ
                  (semigroupPolyMul Δ ξ (Finsupp.single p r) (Finsupp.single q s)) z₁ -
                semigroupPolyMul Δ ξ (Finsupp.single p r)
                  (semigroupPolyMul Δ ξ (Finsupp.single q s) z₁)) +
              (semigroupPolyMul Δ ξ
                  (semigroupPolyMul Δ ξ (Finsupp.single p r) (Finsupp.single q s)) z₂ -
                semigroupPolyMul Δ ξ (Finsupp.single p r)
                  (semigroupPolyMul Δ ξ (Finsupp.single q s) z₂)) := by abel
            _ = (semigroupPolyMul Δ ξ
                    (semigroupPolyMul Δ ξ (Finsupp.single q s) (Finsupp.single p r)) z₁ -
                  semigroupPolyMul Δ ξ (Finsupp.single q s)
                    (semigroupPolyMul Δ ξ (Finsupp.single p r) z₁)) +
                (semigroupPolyMul Δ ξ
                    (semigroupPolyMul Δ ξ (Finsupp.single q s) (Finsupp.single p r)) z₂ -
                  semigroupPolyMul Δ ξ (Finsupp.single q s)
                    (semigroupPolyMul Δ ξ (Finsupp.single p r) z₂)) := by rw [hz₁, hz₂]
            _ = semigroupPolyMul Δ ξ
                    (semigroupPolyMul Δ ξ (Finsupp.single q s) (Finsupp.single p r)) z₁ +
                  semigroupPolyMul Δ ξ
                    (semigroupPolyMul Δ ξ (Finsupp.single q s) (Finsupp.single p r)) z₂ -
                (semigroupPolyMul Δ ξ (Finsupp.single q s)
                    (semigroupPolyMul Δ ξ (Finsupp.single p r) z₁) +
                  semigroupPolyMul Δ ξ (Finsupp.single q s)
                    (semigroupPolyMul Δ ξ (Finsupp.single p r) z₂)) := by abel
        | single u t =>
          have hsp : Finsupp.single p r = r • semigroupPolyBasis Δ p.1 p.2 := by
            simp [semigroupPolyBasis]
          have hsq : Finsupp.single q s = s • semigroupPolyBasis Δ q.1 q.2 := by
            simp [semigroupPolyBasis]
          have hsu : Finsupp.single u t = t • semigroupPolyBasis Δ u.1 u.2 := by
            simp [semigroupPolyBasis]
          rw [hsp, hsq, hsu]
          simp only [map_smul, LinearMap.smul_apply, ← smul_sub]
          rw [semigroupPolyMul_basis_assoc_symm]
          module

/-- Gel'fand–Dorfman bialgebra on `SemigroupPolySpace Δ` induced by the commutator bracket. -/
noncomputable def semigroupPolyGD (Δ : AddSubgroup ℂ) (ξ : ℂ) :
    GelfandDorfmanBialgebra ℂ (SemigroupPolySpace Δ) :=
  GelfandDorfmanBialgebra.ofIsNovikovBilin (isNovikovBilin_semigroupPolyMul Δ ξ)

/-- Exponential twisting endomorphism `α(x_{a, j}) = e^a x_{a, j}` on `SemigroupPolySpace Δ`. -/
noncomputable def semigroupPolyAlpha (Δ : AddSubgroup ℂ) :
    SemigroupPolySpace Δ →ₗ[ℂ] SemigroupPolySpace Δ :=
  Finsupp.lsum ℂ fun p ↦
    LinearMap.toSpanSingleton ℂ (SemigroupPolySpace Δ)
      (Complex.exp (p.1 : ℂ) • semigroupPolyBasis Δ p.1 p.2)

@[simp]
theorem semigroupPolyAlpha_basis (Δ : AddSubgroup ℂ) (a : Δ) (j : ℕ) :
    semigroupPolyAlpha Δ (semigroupPolyBasis Δ a j) =
      Complex.exp (a : ℂ) • semigroupPolyBasis Δ a j := by
  simp [semigroupPolyAlpha, semigroupPolyBasis]

theorem semigroupPolyAlpha_map_mul (Δ : AddSubgroup ℂ) (ξ : ℂ) (x y : SemigroupPolySpace Δ) :
    semigroupPolyAlpha Δ (semigroupPolyMul Δ ξ x y) =
      semigroupPolyMul Δ ξ (semigroupPolyAlpha Δ x) (semigroupPolyAlpha Δ y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]
  | single p r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ => simp [hy₁, hy₂]
    | single q s =>
      have hsp : Finsupp.single p r = r • semigroupPolyBasis Δ p.1 p.2 := by
        simp [semigroupPolyBasis]
      have hsq : Finsupp.single q s = s • semigroupPolyBasis Δ q.1 q.2 := by
        simp [semigroupPolyBasis]
      rw [hsp, hsq]
      simp only [map_smul, LinearMap.smul_apply, semigroupPolyAlpha_basis,
        semigroupPolyMul_single_single, map_add, smul_add, smul_smul, AddSubgroup.coe_add,
        Complex.exp_add]
      ring_nf

/-- Hom-GD bialgebra on `SemigroupPolySpace Δ` obtained by twisting `semigroupPolyGD` with
`semigroupPolyAlpha`. -/
noncomputable def semigroupPolyHomGD (Δ : AddSubgroup ℂ) (ξ : ℂ) :
    HomGelfandDorfmanBialgebra ℂ (SemigroupPolySpace Δ) :=
  (semigroupPolyGD Δ ξ).twist (semigroupPolyAlpha Δ)
    (fun x y ↦ by
      simp only [semigroupPolyGD, GelfandDorfmanBialgebra.ofIsNovikovBilin_bracket_apply,
        map_sub, semigroupPolyAlpha_map_mul])
    (semigroupPolyAlpha_map_mul Δ ξ)

end SemigroupPolyExample

/-! ### 2. Example 3.11: Polynomial Algebra with Shift Automorphism -/

section PolynomialShiftExample

/-- Shift algebra endomorphism `α(f)(X) = f(X + c)` on `ℂ[X]`. -/
noncomputable def polyShiftEnd (c : ℂ) : Polynomial ℂ →ₐ[ℂ] Polynomial ℂ :=
  Polynomial.aeval (Polynomial.X + Polynomial.C c)

@[simp]
theorem polyShiftEnd_X_pow (c : ℂ) (n : ℕ) :
    polyShiftEnd c (Polynomial.X ^ n) = (Polynomial.X + Polynomial.C c) ^ n := by
  simp [polyShiftEnd]

/-- Differentiation `d/dX` commutes with the polynomial shift `X ↦ X + c`. -/
theorem polyShiftEnd_comm_derivative (c : ℂ) (f : Polynomial ℂ) :
    polyShiftEnd c (Polynomial.derivative f) = Polynomial.derivative (polyShiftEnd c f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    simp only [polyShiftEnd, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
      Polynomial.algebraMap_eq]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
        Polynomial.derivative_C, add_zero, mul_one, zero_mul, Nat.cast_add, Nat.cast_one,
        Nat.add_sub_cancel, map_add, map_mul, map_one]
      ring

/-- Hom-GD bialgebra on `ℂ[X]` generated by `D = d/dX` and the shift `X ↦ X + c`. -/
noncomputable def polyShiftHomGD (c lam : ℂ) : HomGelfandDorfmanBialgebra ℂ (Polynomial ℂ) :=
  twistCommAlgToHomGD (polyShiftEnd c)
    (Polynomial.derivative' : Derivation ℂ (Polynomial ℂ) (Polynomial ℂ))
    (fun f ↦ (polyShiftEnd_comm_derivative c f).symm :
      ∀ f : Polynomial ℂ,
        (Polynomial.derivative' : Derivation ℂ (Polynomial ℂ) (Polynomial ℂ))
          (polyShiftEnd c f) = polyShiftEnd c (Polynomial.derivative' f))
    lam

theorem polyShiftHomGD_mul_apply (c lam : ℂ) (f g : Polynomial ℂ) :
    (polyShiftHomGD c lam).mul f g =
      polyShiftEnd c (f * Polynomial.derivative g) + lam • polyShiftEnd c (f * g) :=
  twistCommAlgToHomGD_mul_apply (polyShiftEnd c) Polynomial.derivative' _ lam f g

theorem polyShiftHomGD_bracket_apply (c lam : ℂ) (f g : Polynomial ℂ) :
    (polyShiftHomGD c lam).bracket f g =
      polyShiftEnd c (f * Polynomial.derivative g) -
        polyShiftEnd c (g * Polynomial.derivative f) :=
  twistCommAlgToHomGD_bracket_apply (polyShiftEnd c) Polynomial.derivative' _ lam f g

end PolynomialShiftExample

/-! ### 3. Example 3.12: Exponential of a Nilpotent Derivation -/

section NilpotentExponentialExample

variable {R A : Type*} [CommRing R] [Algebra ℚ R] [CommRing A] [Algebra R A]

omit [Algebra ℚ R] in
private lemma iterate_derivation_mul (D : Derivation R A A) :
    ∀ (k : ℕ) (x y : A),
      (D.toLinearMap ^ k) (x * y) =
        ∑ ij ∈ Finset.antidiagonal k,
          (Nat.choose k ij.1 : R) • ((D.toLinearMap ^ ij.1) x * (D.toLinearMap ^ ij.2) y)
  | 0, x, y => by simp
  | k + 1, x, y => by
    rw [pow_succ', mul_apply_eq_comp, iterate_derivation_mul D k x y, map_sum]
    simp_rw [Nat.cast_smul_eq_nsmul R]
    rw [Finset.sum_antidiagonal_choose_succ_nsmul
      (fun i j ↦ (D.toLinearMap ^ i) x * (D.toLinearMap ^ j) y) k]
    have hstep : ∀ ij ∈ Finset.antidiagonal k,
        D.toLinearMap ((Nat.choose k ij.1) •
          ((D.toLinearMap ^ ij.1) x * (D.toLinearMap ^ ij.2) y)) =
        (Nat.choose k ij.2) • ((D.toLinearMap ^ ij.1) x * (D.toLinearMap ^ (ij.2 + 1)) y) +
          (Nat.choose k ij.1) • ((D.toLinearMap ^ (ij.1 + 1)) x * (D.toLinearMap ^ ij.2) y) := by
      intro ij hij
      have hsym : Nat.choose k ij.1 = Nat.choose k ij.2 :=
        Nat.choose_symm_of_eq_add (Finset.mem_antidiagonal.mp hij).symm
      simp only [map_nsmul, Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul,
        pow_succ', mul_apply_eq_comp, hsym, smul_add, mul_comm ((D.toLinearMap ^ ij.2) y)]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun ij hij ↦ ?_)
      (Finset.sum_congr rfl fun ij hij ↦ ?_)
    · rw [Nat.choose_symm_of_eq_add (Finset.mem_antidiagonal.mp hij).symm]
    · rw [Nat.choose_symm_of_eq_add (Finset.mem_antidiagonal.mp hij).symm]

omit [Algebra ℚ R] in
private lemma iterate_derivation_eq_zero_of_ge {D : Derivation R A A} {n k : ℕ}
    (hD : D.toLinearMap ^ n = 0) (hk : n ≤ k) :
    D.toLinearMap ^ k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, hD, zero_mul]

/-- Formal exponential `e^D = ∑_{k < n} (1 / k!) D^k` of a nilpotent derivation `D` (`D^n = 0`)
as an `R`-algebra endomorphism of `A`. -/
noncomputable def expDerivation (D : Derivation R A A) (n : ℕ) (hn : 1 ≤ n)
    (hD : D.toLinearMap ^ n = 0) : A →ₐ[R] A where
  toFun x := ∑ k ∈ Finset.range n,
    algebraMap ℚ R (Nat.factorial k : ℚ)⁻¹ • (D.toLinearMap ^ k) x
  map_one' := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      simp [pow_succ, Derivation.map_one_eq_zero]
    · intro h0
      exact absurd (Finset.mem_range.mpr (by omega)) h0
  map_mul' x y := by
    have hsplit : Finset.range (2 * n) = Finset.range n ∪ Finset.Ico n (2 * n) := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
        Finset.Ico_union_Ico_eq_Ico (Nat.zero_le n) (by omega)]
    have hdisj : Disjoint (Finset.range n) (Finset.Ico n (2 * n)) := by
      rw [Finset.range_eq_Ico]
      exact Finset.Ico_disjoint_Ico_consecutive 0 n (2 * n)
    have hext (z : A) :
        (∑ k ∈ Finset.range n,
          algebraMap ℚ R (Nat.factorial k : ℚ)⁻¹ • (D.toLinearMap ^ k) z) =
        ∑ k ∈ Finset.range (2 * n),
          algebraMap ℚ R (Nat.factorial k : ℚ)⁻¹ • (D.toLinearMap ^ k) z := by
      rw [hsplit, Finset.sum_union hdisj, left_eq_add]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [iterate_derivation_eq_zero_of_ge hD (Finset.mem_Ico.mp hk).1, LinearMap.zero_apply,
        smul_zero]
    have hterm : ∀ ij : ℕ × ℕ,
        (algebraMap ℚ R (Nat.factorial ij.1 : ℚ)⁻¹ • (D.toLinearMap ^ ij.1) x) *
          (algebraMap ℚ R (Nat.factorial ij.2 : ℚ)⁻¹ • (D.toLinearMap ^ ij.2) y) =
        algebraMap ℚ R (Nat.factorial (ij.1 + ij.2) : ℚ)⁻¹ •
          ((Nat.choose (ij.1 + ij.2) ij.1 : R) •
            ((D.toLinearMap ^ ij.1) x * (D.toLinearMap ^ ij.2) y)) := by
      intro ij
      have hq : ((Nat.factorial ij.1 : ℚ)⁻¹) * ((Nat.factorial ij.2 : ℚ)⁻¹) =
          (Nat.factorial (ij.1 + ij.2) : ℚ)⁻¹ * (Nat.choose (ij.1 + ij.2) ij.1 : ℚ) := by
        have hne1 : (Nat.factorial ij.1 : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ij.1)
        have hne2 : (Nat.factorial ij.2 : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ij.2)
        have hne : (Nat.factorial (ij.1 + ij.2) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (ij.1 + ij.2))
        field_simp [hne1, hne2, hne]
        have hnat := Nat.add_choose_mul_factorial_mul_factorial ij.2 ij.1
        rw [Nat.add_comm ij.2 ij.1] at hnat
        exact_mod_cast (by linarith :
          (ij.1 + ij.2).factorial =
            ij.1.factorial * ij.2.factorial * (ij.1 + ij.2).choose ij.1)
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← map_mul, hq, map_mul, map_natCast,
        mul_smul]
    rw [hext (x * y), hext x, hext y]
    symm
    calc
      (∑ i ∈ Finset.range (2 * n),
          algebraMap ℚ R (Nat.factorial i : ℚ)⁻¹ • (D.toLinearMap ^ i) x) *
        (∑ j ∈ Finset.range (2 * n),
          algebraMap ℚ R (Nat.factorial j : ℚ)⁻¹ • (D.toLinearMap ^ j) y) =
        ∑ ij ∈ Finset.range (2 * n) ×ˢ Finset.range (2 * n),
          (algebraMap ℚ R (Nat.factorial ij.1 : ℚ)⁻¹ • (D.toLinearMap ^ ij.1) x) *
            (algebraMap ℚ R (Nat.factorial ij.2 : ℚ)⁻¹ • (D.toLinearMap ^ ij.2) y) := by
        rw [Finset.sum_mul_sum, Finset.sum_product]
      _ = ∑ ij ∈ Finset.range (2 * n) ×ˢ Finset.range (2 * n),
            algebraMap ℚ R (Nat.factorial (ij.1 + ij.2) : ℚ)⁻¹ •
              ((Nat.choose (ij.1 + ij.2) ij.1 : R) •
                ((D.toLinearMap ^ ij.1) x * (D.toLinearMap ^ ij.2) y)) :=
        Finset.sum_congr rfl fun ij _ ↦ hterm ij
      _ = ∑ k ∈ Finset.range (4 * n),
            algebraMap ℚ R (Nat.factorial k : ℚ)⁻¹ • (D.toLinearMap ^ k) (x * y) := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun ij : ℕ × ℕ ↦ ij.1 + ij.2)
          (t := Finset.range (4 * n))
          (fun ij hij ↦ by
            rcases Finset.mem_product.mp hij with ⟨hi, hj⟩
            rw [Finset.mem_range] at hi hj ⊢
            omega)]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        by_cases hkn : k < 2 * n
        · rw [iterate_derivation_mul, Finset.smul_sum]
          refine Finset.sum_congr ?_ fun ij hij ↦ ?_
          · ext
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
              Finset.mem_antidiagonal]
            refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨by omega, by omega⟩, h⟩⟩
          · have hij_eq : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
            subst hij_eq
            rfl
        · rw [iterate_derivation_eq_zero_of_ge hD (by omega : n ≤ k), LinearMap.zero_apply,
            smul_zero]
          refine Finset.sum_eq_zero fun ij hij ↦ ?_
          have hsum : ij.1 + ij.2 = k := (Finset.mem_filter.mp hij).2
          rcases Nat.le_or_le n ij.1 with h1 | h1
          · rw [iterate_derivation_eq_zero_of_ge hD h1, LinearMap.zero_apply, zero_mul, smul_zero,
              smul_zero]
          · have h2 : n ≤ ij.2 := by omega
            rw [iterate_derivation_eq_zero_of_ge hD h2, LinearMap.zero_apply, mul_zero, smul_zero,
              smul_zero]
      _ = ∑ k ∈ Finset.range (2 * n),
            algebraMap ℚ R (Nat.factorial k : ℚ)⁻¹ • (D.toLinearMap ^ k) (x * y) := by
        have hsplit4 :
            Finset.range (4 * n) = Finset.range (2 * n) ∪ Finset.Ico (2 * n) (4 * n) := by
          rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
            Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (by omega)]
        have hdisj4 : Disjoint (Finset.range (2 * n)) (Finset.Ico (2 * n) (4 * n)) := by
          rw [Finset.range_eq_Ico]
          exact Finset.Ico_disjoint_Ico_consecutive 0 (2 * n) (4 * n)
        rw [hsplit4, Finset.sum_union hdisj4, add_eq_left]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [iterate_derivation_eq_zero_of_ge hD (by have := (Finset.mem_Ico.mp hk).1; omega),
          LinearMap.zero_apply, smul_zero]
  map_zero' := by simp
  map_add' x y := by simp [smul_add, Finset.sum_add_distrib]
  commutes' r := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      simp [pow_succ, Algebra.algebraMap_eq_smul_one, Derivation.map_one_eq_zero]
    · intro h0
      exact absurd (Finset.mem_range.mpr (by omega)) h0

/-- The formal exponential `expDerivation D n` commutes with `D`. -/
theorem expDerivation_comm_derivation (D : Derivation R A A) (n : ℕ) (hn : 1 ≤ n)
    (hD : D.toLinearMap ^ n = 0) (x : A) :
    D (expDerivation D n hn hD x) = expDerivation D n hn hD (D x) := by
  simp only [expDerivation, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    map_sum, Derivation.map_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  change (D.toLinearMap * D.toLinearMap ^ k) x = (D.toLinearMap ^ k * D.toLinearMap) x
  rw [← pow_succ', ← pow_succ]

/-- Hom-GD bialgebra associated to a nilpotent derivation `D` (`D^n = 0`) and its exponential
automorphism `e^D`. -/
noncomputable def nilpotentExpHomGD (D : Derivation R A A) (n : ℕ) (hn : 1 ≤ n)
    (hD : D.toLinearMap ^ n = 0) (lam : R) : HomGelfandDorfmanBialgebra R A :=
  twistCommAlgToHomGD (expDerivation D n hn hD) D (expDerivation_comm_derivation D n hn hD) lam

end NilpotentExponentialExample

/-! ### 4. Example 3.13: Group Algebra with Exponential Endomorphism and Character Derivation -/

section GroupAlgebraExample

/-- Multiplicative homomorphism `a ↦ e^a x_a` from `Multiplicative Δ` into
`AddMonoidAlgebra ℂ Δ`. -/
noncomputable def groupAlgExpMonoidHom (Δ : AddSubgroup ℂ) :
    Multiplicative Δ →* AddMonoidAlgebra ℂ Δ where
  toFun a := Complex.exp ((Multiplicative.toAdd a : Δ) : ℂ) •
    AddMonoidAlgebra.single (Multiplicative.toAdd a) 1
  map_one' := by
    simp only [toAdd_one, AddSubgroup.coe_zero, Complex.exp_zero, one_smul]
    rfl
  map_mul' a b := by
    simp only [toAdd_mul, AddSubgroup.coe_add, Complex.exp_add,
      AddMonoidAlgebra.single_mul_single, one_mul, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul]
    congr 1
    ring

/-- Exponential algebra endomorphism `α(x_a) = e^a x_a` on `AddMonoidAlgebra ℂ Δ` for an additive
subgroup `Δ ≤ ℂ`. -/
noncomputable def groupAlgExpEnd (Δ : AddSubgroup ℂ) :
    AddMonoidAlgebra ℂ Δ →ₐ[ℂ] AddMonoidAlgebra ℂ Δ :=
  AddMonoidAlgebra.lift ℂ (AddMonoidAlgebra ℂ Δ) Δ (groupAlgExpMonoidHom Δ)

@[simp]
theorem groupAlgExpEnd_single (Δ : AddSubgroup ℂ) (a : Δ) :
    groupAlgExpEnd Δ (AddMonoidAlgebra.single a 1) =
      Complex.exp (a : ℂ) • AddMonoidAlgebra.single a 1 := by
  simp [groupAlgExpEnd, groupAlgExpMonoidHom]

/-- Underlying `ℂ`-linear map `x_a ↦ f(a) x_a` of the character derivation on
`AddMonoidAlgebra ℂ Δ`. -/
noncomputable def groupAlgDerivLin (Δ : AddSubgroup ℂ) (f : Δ →+ ℂ) :
    AddMonoidAlgebra ℂ Δ →ₗ[ℂ] AddMonoidAlgebra ℂ Δ where
  toFun x := x.coeff.sum fun a r ↦ (r * f a) • AddMonoidAlgebra.single a 1
  map_add' x y := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index]
    · intro a _; simp
    · intro a _ r₁ r₂; simp [add_mul, add_smul]
  map_smul' c x := by
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.sum_smul_index, RingHom.id_apply, Finsupp.smul_sum]
    · refine Finsupp.sum_congr fun a _ ↦ ?_
      simp [mul_assoc, mul_smul]
    · intro a; simp

@[simp]
private lemma groupAlgDerivLin_single (Δ : AddSubgroup ℂ) (f : Δ →+ ℂ) (a : Δ) :
    groupAlgDerivLin Δ f (AddMonoidAlgebra.single a 1) =
      f a • AddMonoidAlgebra.single a 1 := by
  simp [groupAlgDerivLin, AddMonoidAlgebra.coeff_single]

/-- Character derivation `∂(x_a) = f(a) x_a` on `AddMonoidAlgebra ℂ Δ` associated to an additive
homomorphism `f : Δ →+ ℂ`. -/
noncomputable def groupAlgHomDeriv (Δ : AddSubgroup ℂ) (f : Δ →+ ℂ) :
    Derivation ℂ (AddMonoidAlgebra ℂ Δ) (AddMonoidAlgebra ℂ Δ) where
  toLinearMap := groupAlgDerivLin Δ f
  map_one_eq_zero' := by
    change groupAlgDerivLin Δ f (AddMonoidAlgebra.single 0 1) = 0
    simp
  leibniz' x y := by
    induction x using AddMonoidAlgebra.induction_on with
    | of a =>
      induction y using AddMonoidAlgebra.induction_on with
      | of b =>
        simp only [AddMonoidAlgebra.of_apply, toAdd_ofAdd, smul_eq_mul,
          AddMonoidAlgebra.single_mul_single, groupAlgDerivLin_single, one_mul, map_add,
          Algebra.mul_smul_comm, add_comm b a, add_smul, add_comm]
      | add y₁ y₂ hy₁ hy₂ =>
        simp only [AddMonoidAlgebra.of_apply, toAdd_ofAdd] at hy₁ hy₂ ⊢
        simp [mul_add, add_mul, hy₁, hy₂, smul_eq_mul]
        abel
      | smul s y hy =>
        simp only [AddMonoidAlgebra.of_apply, toAdd_ofAdd] at hy ⊢
        simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hy, smul_eq_mul]
    | add x₁ x₂ hx₁ hx₂ => simp [add_mul, mul_add, hx₁, hx₂, smul_eq_mul]; abel
    | smul r x hx =>
      simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hx, smul_eq_mul]

@[simp]
theorem groupAlgHomDeriv_single (Δ : AddSubgroup ℂ) (f : Δ →+ ℂ) (a : Δ) :
    groupAlgHomDeriv Δ f (AddMonoidAlgebra.single a 1) =
      f a • AddMonoidAlgebra.single a 1 :=
  groupAlgDerivLin_single Δ f a

theorem groupAlgHomDeriv_comm_exp (Δ : AddSubgroup ℂ) (f : Δ →+ ℂ) (x : AddMonoidAlgebra ℂ Δ) :
    groupAlgHomDeriv Δ f (groupAlgExpEnd Δ x) = groupAlgExpEnd Δ (groupAlgHomDeriv Δ f x) := by
  induction x using AddMonoidAlgebra.induction_on with
  | of a =>
    simp only [AddMonoidAlgebra.of_apply, toAdd_ofAdd, groupAlgExpEnd_single,
      groupAlgHomDeriv_single, Derivation.map_smul, map_smul, smul_smul, mul_comm]
  | add x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]
  | smul r x hx => simp [Derivation.map_smul, hx]

/-- Hom-GD bialgebra on `AddMonoidAlgebra ℂ Δ` built from `groupAlgExpEnd` and
`groupAlgHomDeriv`. -/
noncomputable def groupAlgExpHomGD (Δ : AddSubgroup ℂ) (f : Δ →+ ℂ) (lam : ℂ) :
    HomGelfandDorfmanBialgebra ℂ (AddMonoidAlgebra ℂ Δ) :=
  twistCommAlgToHomGD (groupAlgExpEnd Δ) (groupAlgHomDeriv Δ f)
    (groupAlgHomDeriv_comm_exp Δ f) lam

/-- Explicit basis multiplication `x_a ∘ x_b = (f(b) + λ) e^{a + b} x_{a + b}` in
`groupAlgExpHomGD`. -/
theorem groupAlgExpHomGD_mul_single (Δ : AddSubgroup ℂ) (f : Δ →+ ℂ) (lam : ℂ) (a b : Δ) :
    (groupAlgExpHomGD Δ f lam).mul
        (AddMonoidAlgebra.single a 1) (AddMonoidAlgebra.single b 1) =
      ((f b + lam) * Complex.exp ((a : ℂ) + (b : ℂ))) •
        AddMonoidAlgebra.single (a + b) 1 := by
  rw [groupAlgExpHomGD, twistCommAlgToHomGD_mul_apply]
  simp only [groupAlgHomDeriv_single, mul_smul_comm, AddMonoidAlgebra.single_mul_single, one_mul,
    map_smul, groupAlgExpEnd_single, AddSubgroup.coe_add, smul_smul, ← add_smul]
  congr 1
  ring

/-- Repaired basis commutator bracket `[x_a, x_b]⁻ = (f(b) - f(a)) e^{a + b} x_{a + b}` in
`groupAlgExpHomGD`. -/
theorem groupAlgExpHomGD_bracket_single (Δ : AddSubgroup ℂ) (f : Δ →+ ℂ) (lam : ℂ) (a b : Δ) :
    (groupAlgExpHomGD Δ f lam).bracket
        (AddMonoidAlgebra.single a 1) (AddMonoidAlgebra.single b 1) =
      ((f b - f a) * Complex.exp ((a : ℂ) + (b : ℂ))) •
        AddMonoidAlgebra.single (a + b) 1 := by
  rw [groupAlgExpHomGD, twistCommAlgToHomGD_bracket_apply]
  simp only [groupAlgHomDeriv_single, mul_smul_comm, AddMonoidAlgebra.single_mul_single, one_mul,
    map_smul, groupAlgExpEnd_single, AddSubgroup.coe_add, smul_smul,
    add_comm b a, ← sub_smul]
  congr 1
  ring

end GroupAlgebraExample

end Papers.arxiv_1401_3610
