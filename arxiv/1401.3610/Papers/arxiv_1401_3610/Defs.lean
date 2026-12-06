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

public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import PaperLib.Algebra.NonAssoc.Novikov
public import Mathlib.Algebra.Lie.Basic

/-!
# Algebraic Structures for Hom Gel'fand–Dorfman Bialgebras

Core algebraic definitions and canonical bridges to `LeftNovikovAlgebra`, `GelfandDorfman`, and
`LieAlgebra` for Lamei Yuan, *Hom Gel'fand-Dorfman bialgebras and Hom-Lie conformal algebras*
(`arXiv:1401.3610v1`):

1. **Novikov and Hom-Novikov algebras**: `IsNovikovBilin` (paired with `LeftNovikovAlgebra R` via
   `LinearMap.BilinAlg`), `HomNovikovAlgebra R A`, and specialization from `LeftNovikovAlgebra R A`
   (`HomNovikovAlgebra.ofLeftNovikovAlgebra`, `HomNovikovAlgebra.ofIsNovikovBilin`).
2. **Hom-Lie algebras**: `HomLieAlgebra R L` and specialization from Mathlib's `LieAlgebra R L`
   (`HomLieAlgebra.ofLieAlgebra`).
3. **Gel'fand–Dorfman and Hom Gel'fand–Dorfman bialgebras**: `GelfandDorfmanBialgebra R A`,
   commutator realization from Novikov algebras (`GelfandDorfmanBialgebra.ofIsNovikovBilin`),
   `HomGelfandDorfmanBialgebra R A`, and the untwisted case `α = id`
   (`HomGelfandDorfmanBialgebra.ofGelfandDorfmanBialgebra`).
4. **Hom-associative algebras, derivations, and Hom-Poisson algebras**: `HomAssociativeAlgebra R A`,
   `HomAssociativeAlgebra.IsComm`, `HomAssociativeAlgebra.IsDerivation`, `HomPoissonAlgebra R A`,
   and the equivalent right-argument Leibniz identity `HomPoissonAlgebra.leibniz_left`.

## Main declarations

- `Papers.«arxiv-1401.3610».IsNovikovBilin`,
  `Papers.«arxiv-1401.3610».HomNovikovAlgebra`,
  `Papers.«arxiv-1401.3610».HomNovikovAlgebra.ofLeftNovikovAlgebra`,
  `Papers.«arxiv-1401.3610».HomNovikovAlgebra.ofIsNovikovBilin`.
- `Papers.«arxiv-1401.3610».HomLieAlgebra`,
  `Papers.«arxiv-1401.3610».HomLieAlgebra.ofLieAlgebra`.
- `Papers.«arxiv-1401.3610».GelfandDorfmanBialgebra`,
  `Papers.«arxiv-1401.3610».GelfandDorfmanBialgebra.ofIsNovikovBilin`,
  `Papers.«arxiv-1401.3610».HomGelfandDorfmanBialgebra`,
  `Papers.«arxiv-1401.3610».HomGelfandDorfmanBialgebra.ofGelfandDorfmanBialgebra`.
- `Papers.«arxiv-1401.3610».HomAssociativeAlgebra`,
  `Papers.«arxiv-1401.3610».HomAssociativeAlgebra.IsComm`,
  `Papers.«arxiv-1401.3610».HomAssociativeAlgebra.IsDerivation`,
  `Papers.«arxiv-1401.3610».HomPoissonAlgebra`,
  `Papers.«arxiv-1401.3610».HomPoissonAlgebra.leibniz_left`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1401.3610v1`):
- Sec. 2, Def. 2.1 (`\label{Nov11}`): `IsNovikovBilin`.
- Sec. 2, Def. 2.2 (`\label{Hom-Nov1+}`, `\label{Hom-Nov2+}`): `HomNovikovAlgebra`,
  `HomNovikovAlgebra.ofLeftNovikovAlgebra`, `HomNovikovAlgebra.ofIsNovikovBilin`.
- Sec. 2, Def. 2.3 (`\label{ss}`, `\label{JJ}`): `HomLieAlgebra`, `HomLieAlgebra.ofLieAlgebra`.
- Sec. 2, Def. 2.4 (`\label{GB}`, `\label{comm}`): `GelfandDorfmanBialgebra`,
  `GelfandDorfmanBialgebra.ofIsNovikovBilin`.
- Sec. 3, Def. 3.1 (`\label{HGB}`): `HomGelfandDorfmanBialgebra`,
  `HomGelfandDorfmanBialgebra.ofGelfandDorfmanBialgebra`.
- Sec. 3, Def. 3.7 (`\label{hom-asso}`): `HomAssociativeAlgebra`, `HomAssociativeAlgebra.IsComm`,
  `HomAssociativeAlgebra.IsDerivation`.
- Sec. 3, Def. 3.14 (`\label{p}`, `\label{p-1}`): `HomPoissonAlgebra`,
  `HomPoissonAlgebra.leibniz_left`.
-/

@[expose] public section

namespace Papers.arxiv_1401_3610

open LinearMap

/-! ### 1. Novikov and Hom-Novikov Algebras -/

section Novikov

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Predicate characterizing an `R`-bilinear multiplication `mul : A →ₗ[R] A →ₗ[R] A` that defines a
left Novikov algebra: right-commutativity `(x ∘ y) ∘ z = (x ∘ z) ∘ y` and left pre-Lie
associator symmetry `(x, y, z) = (y, x, z)`. -/
structure IsNovikovBilin (mul : A →ₗ[R] A →ₗ[R] A) : Prop where
  /-- Right multiplication operators commute: `(x ∘ y) ∘ z = (x ∘ z) ∘ y`. -/
  mul_right_comm (x y z : A) : mul (mul x y) z = mul (mul x z) y
  /-- Associator symmetry in the first two arguments:
  `(x ∘ y) ∘ z - x ∘ (y ∘ z) = (y ∘ x) ∘ z - y ∘ (x ∘ z)`. -/
  assoc_symm (x y z : A) :
    mul (mul x y) z - mul x (mul y z) = mul (mul y x) z - mul y (mul x z)

/-- A bilinear multiplication `mul` satisfies `IsNovikovBilin` iff it is left-symmetric in the
sense of `LinearMap.IsLeftSymmetric` and right-commutative. -/
theorem isNovikovBilin_iff (mul : A →ₗ[R] A →ₗ[R] A) :
    IsNovikovBilin mul ↔
      (∀ x y z : A, mul (mul x y) z = mul (mul x z) y) ∧ LinearMap.IsLeftSymmetric mul := by
  refine ⟨fun h ↦ ⟨h.mul_right_comm, fun x y z ↦ ?_⟩, fun ⟨hrc, hls⟩ ↦ ⟨hrc, fun x y z ↦ ?_⟩⟩
  · simpa [LinearMap.mulAssociator_apply] using h.assoc_symm x y z
  · simpa [LinearMap.mulAssociator_apply] using hls x y z

/-- Package an `IsNovikovBilin mul` multiplication into a `LeftNovikovRing (BilinAlg mul)`. -/
@[instance_reducible]
def IsNovikovBilin.leftNovikovRing {mul : A →ₗ[R] A →ₗ[R] A} (h : IsNovikovBilin mul) :
    LeftNovikovRing (BilinAlg mul) where
  __ := BilinAlg.leftPreLieRing ((isNovikovBilin_iff mul).mp h).2
  mul_right_comm' x y z := by ext; exact h.mul_right_comm x.val y.val z.val

/-- Package an `IsNovikovBilin mul` multiplication into a `LeftNovikovAlgebra R (BilinAlg mul)`. -/
@[instance_reducible]
def IsNovikovBilin.leftNovikovAlgebra {mul : A →ₗ[R] A →ₗ[R] A} (h : IsNovikovBilin mul) :
    @LeftNovikovAlgebra R (BilinAlg mul) _ h.leftNovikovRing :=
  @LeftNovikovAlgebra.mk R (BilinAlg mul) _ h.leftNovikovRing
    (BilinAlg.leftPreLieAlgebra ((isNovikovBilin_iff mul).mp h).2)

end Novikov

/-- Extract `IsNovikovBilin` from any `LeftNovikovAlgebra R A`. -/
theorem isNovikovBilin_of_leftNovikovAlgebra (R A : Type*) [CommRing R]
    [LeftNovikovRing A] [LeftNovikovAlgebra R A] :
    IsNovikovBilin (LinearMap.mul R A) where
  mul_right_comm x y z := LeftNovikovRing.mul_right_comm x y z
  assoc_symm x y z := LeftPreLieRing.assoc_symm x y z

/-- A *Hom-Novikov algebra* over a commutative ring `R` consists of an `R`-module `A`, an
`R`-bilinear multiplication `mul`, and a twisting `R`-linear endomorphism `α` satisfying the
Hom-pre-Lie and Hom-right-commutativity axioms. -/
@[ext]
structure HomNovikovAlgebra (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] where
  /-- Bilinear multiplication `x ∘ y`. -/
  mul : A →ₗ[R] A →ₗ[R] A
  /-- Twisting linear endomorphism `α`. -/
  α : A →ₗ[R] A
  /-- Twisted left pre-Lie identity:
  `(x ∘ y) ∘ α(z) - α(x) ∘ (y ∘ z) = (y ∘ x) ∘ α(z) - α(y) ∘ (x ∘ z)`. -/
  hom_assoc_symm (x y z : A) :
    mul (mul x y) (α z) - mul (α x) (mul y z) = mul (mul y x) (α z) - mul (α y) (mul x z)
  /-- Twisted right-commutativity: `(x ∘ y) ∘ α(z) = (x ∘ z) ∘ α(y)`. -/
  hom_mul_right_comm (x y z : A) : mul (mul x y) (α z) = mul (mul x z) (α y)

namespace HomNovikovAlgebra

section Basic

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Every bilinear Novikov multiplication defines a Hom-Novikov algebra with `α = id`. -/
def ofIsNovikovBilin {mul : A →ₗ[R] A →ₗ[R] A} (h : IsNovikovBilin mul) :
    HomNovikovAlgebra R A where
  mul := mul
  α := LinearMap.id
  hom_assoc_symm := h.assoc_symm
  hom_mul_right_comm := h.mul_right_comm

@[simp]
theorem ofIsNovikovBilin_mul {mul : A →ₗ[R] A →ₗ[R] A} (h : IsNovikovBilin mul) :
    (ofIsNovikovBilin h).mul = mul := rfl

@[simp]
theorem ofIsNovikovBilin_α {mul : A →ₗ[R] A →ₗ[R] A} (h : IsNovikovBilin mul) :
    (ofIsNovikovBilin h).α = LinearMap.id := rfl

/-- When `H.α = LinearMap.id`, `H.mul` satisfies `IsNovikovBilin`. -/
theorem isNovikovBilin_of_α_eq_id (H : HomNovikovAlgebra R A) (hα : H.α = LinearMap.id) :
    IsNovikovBilin H.mul where
  mul_right_comm x y z := by simpa [hα] using H.hom_mul_right_comm x y z
  assoc_symm x y z := by simpa [hα] using H.hom_assoc_symm x y z

end Basic

/-- Every `LeftNovikovAlgebra R A` defines a Hom-Novikov algebra with `α = id`. -/
def ofLeftNovikovAlgebra (R A : Type*) [CommRing R] [LeftNovikovRing A]
    [LeftNovikovAlgebra R A] : HomNovikovAlgebra R A :=
  ofIsNovikovBilin (isNovikovBilin_of_leftNovikovAlgebra R A)

@[simp]
theorem ofLeftNovikovAlgebra_mul (R A : Type*) [CommRing R] [LeftNovikovRing A]
    [LeftNovikovAlgebra R A] :
    (ofLeftNovikovAlgebra R A).mul = LinearMap.mul R A := rfl

@[simp]
theorem ofLeftNovikovAlgebra_α (R A : Type*) [CommRing R] [LeftNovikovRing A]
    [LeftNovikovAlgebra R A] :
    (ofLeftNovikovAlgebra R A).α = LinearMap.id := rfl

end HomNovikovAlgebra

/-! ### 2. Hom-Lie Algebras -/

/-- A *Hom-Lie algebra* over a commutative ring `R` consists of an `R`-module `L`, an `R`-bilinear
skew-symmetric bracket `bracket`, and a twisting `R`-linear endomorphism `α` satisfying the
Hom-Jacobi identity. -/
@[ext]
structure HomLieAlgebra (R L : Type*) [CommRing R] [AddCommGroup L] [Module R L] where
  /-- Bilinear bracket `[x, y]`. -/
  bracket : L →ₗ[R] L →ₗ[R] L
  /-- Twisting linear endomorphism `α`. -/
  α : L →ₗ[R] L
  /-- Skew-symmetry: `[x, y] = -[y, x]`. -/
  skew (x y : L) : bracket x y = -bracket y x
  /-- Hom-Jacobi identity: `[[x, y], α(z)] + [[y, z], α(x)] + [[z, x], α(y)] = 0`. -/
  hom_jacobi (x y z : L) :
    bracket (bracket x y) (α z) + bracket (bracket y z) (α x) + bracket (bracket z x) (α y) = 0

namespace HomLieAlgebra

/-- Every `LieAlgebra R L` defines a Hom-Lie algebra with `α = LinearMap.id`. -/
def ofLieAlgebra (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    HomLieAlgebra R L where
  bracket :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ⁅x, y⁆
          map_add' := lie_add x
          map_smul' := fun r y ↦ by simp [lie_smul] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ add_lie x₁ x₂ y
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by simp [smul_lie] }
  α := LinearMap.id
  skew x y := (lie_skew x y).symm
  hom_jacobi x y z := by
    dsimp
    rw [← lie_skew ⁅x, y⁆ z, ← lie_skew ⁅y, z⁆ x, ← lie_skew ⁅z, x⁆ y,
      ← neg_add, ← neg_add, neg_eq_zero]
    exact lie_jacobi z x y

@[simp]
theorem ofLieAlgebra_bracket_apply (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    (x y : L) :
    (ofLieAlgebra R L).bracket x y = ⁅x, y⁆ := rfl

@[simp]
theorem ofLieAlgebra_α (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    (ofLieAlgebra R L).α = LinearMap.id := rfl

end HomLieAlgebra

/-! ### 3. Gel'fand–Dorfman and Hom Gel'fand–Dorfman Bialgebras -/

/-- A *Gel'fand–Dorfman bialgebra* over a commutative ring `R` consists of a Lie algebra
`(A, bracket)` and a Novikov algebra `(A, mul)` satisfying the Gel'fand–Dorfman compatibility
identity `[x ∘ y, z] - [x ∘ z, y] + [x, y] ∘ z - [x, z] ∘ y - x ∘ [y, z] = 0`. -/
@[ext]
structure GelfandDorfmanBialgebra (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] where
  /-- Lie bracket `[x, y]`. -/
  bracket : A →ₗ[R] A →ₗ[R] A
  /-- Novikov product `x ∘ y`. -/
  mul : A →ₗ[R] A →ₗ[R] A
  /-- Skew-symmetry of the Lie bracket. -/
  bracket_skew (x y : A) : bracket x y = -bracket y x
  /-- Jacobi identity of the Lie bracket. -/
  bracket_jacobi (x y z : A) :
    bracket (bracket x y) z + bracket (bracket y z) x + bracket (bracket z x) y = 0
  /-- Novikov structure of `mul`. -/
  isNovikov : IsNovikovBilin mul
  /-- Gel'fand–Dorfman compatibility law:
  `[x ∘ y, z] - [x ∘ z, y] + [x, y] ∘ z - [x, z] ∘ y - x ∘ [y, z] = 0`. -/
  compat (x y z : A) :
    bracket (mul x y) z - bracket (mul x z) y +
      mul (bracket x y) z - mul (bracket x z) y - mul x (bracket y z) = 0

namespace GelfandDorfmanBialgebra

section Basic

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Every Novikov algebra `(A, mul)` forms a Gel'fand–Dorfman bialgebra with the commutator bracket
`[x, y]⁻ = x ∘ y - y ∘ x`. -/
def ofIsNovikovBilin {mul : A →ₗ[R] A →ₗ[R] A} (h : IsNovikovBilin mul) :
    GelfandDorfmanBialgebra R A where
  bracket := LinearMap.commBracket mul
  mul := mul
  bracket_skew x y := by simp only [commBracket_apply]; abel
  bracket_jacobi x y z := by
    have h1 := h.mul_right_comm x y z
    have h2 := h.mul_right_comm y z x
    have h3 := h.mul_right_comm z x y
    have ha1 := h.assoc_symm x y z
    have ha2 := h.assoc_symm y z x
    have ha3 := h.assoc_symm z x y
    simp only [commBracket_apply, map_sub, LinearMap.sub_apply]
    calc
      mul (mul x y) z - mul z (mul x y) - (mul (mul y x) z - mul z (mul y x)) +
          (mul (mul y z) x - mul x (mul y z) - (mul (mul z y) x - mul x (mul z y))) +
          (mul (mul z x) y - mul y (mul z x) - (mul (mul x z) y - mul y (mul x z))) =
        (mul (mul x y) z - mul (mul x z) y) + (mul (mul y z) x - mul (mul y x) z) +
          (mul (mul z x) y - mul (mul z y) x) +
          ((mul (mul x y) z - mul x (mul y z)) - (mul (mul y x) z - mul y (mul x z))) +
          ((mul (mul y z) x - mul y (mul z x)) - (mul (mul z y) x - mul z (mul y x))) +
          ((mul (mul z x) y - mul z (mul x y)) - (mul (mul x z) y - mul x (mul z y))) -
          ((mul (mul x y) z - mul (mul x z) y) + (mul (mul y z) x - mul (mul y x) z) +
            (mul (mul z x) y - mul (mul z y) x)) := by abel
      _ = 0 := by
        rw [ha1, ha2, ha3, h1, h2, h3]
        abel
  isNovikov := h
  compat x y z := by
    have h1 := h.mul_right_comm x y z
    have ha1 := h.assoc_symm x y z
    have ha2 := h.assoc_symm z x y
    simp only [commBracket_apply, map_sub, LinearMap.sub_apply]
    calc
      mul (mul x y) z - mul z (mul x y) - (mul (mul x z) y - mul y (mul x z)) +
          (mul (mul x y) z - mul (mul y x) z) - (mul (mul x z) y - mul (mul z x) y) -
          (mul x (mul y z) - mul x (mul z y)) =
        (mul (mul x y) z - mul (mul x z) y) +
          ((mul (mul x y) z - mul x (mul y z)) - (mul (mul y x) z - mul y (mul x z))) +
          ((mul (mul z x) y - mul z (mul x y)) - (mul (mul x z) y - mul x (mul z y))) := by abel
      _ = 0 := by rw [ha1, ha2, h1, sub_self, sub_self, sub_self, add_zero, add_zero]

@[simp]
theorem ofIsNovikovBilin_bracket_apply {mul : A →ₗ[R] A →ₗ[R] A} (h : IsNovikovBilin mul)
    (x y : A) :
    (ofIsNovikovBilin h).bracket x y = mul x y - mul y x := rfl

@[simp]
theorem ofIsNovikovBilin_mul {mul : A →ₗ[R] A →ₗ[R] A} (h : IsNovikovBilin mul) :
    (ofIsNovikovBilin h).mul = mul := rfl

end Basic

end GelfandDorfmanBialgebra

/-- A *Hom Gel'fand–Dorfman bialgebra* (Hom-GD bialgebra) over a commutative ring `R` consists of
an `R`-module `A`, an `R`-linear endomorphism `α`, a Hom-Lie bracket `bracket`, and a Hom-Novikov
product `mul` satisfying the Hom-GD compatibility identity. -/
@[ext]
structure HomGelfandDorfmanBialgebra (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] where
  /-- Hom-Lie bracket `[x, y]`. -/
  bracket : A →ₗ[R] A →ₗ[R] A
  /-- Hom-Novikov product `x ∘ y`. -/
  mul : A →ₗ[R] A →ₗ[R] A
  /-- Twisting linear endomorphism `α`. -/
  α : A →ₗ[R] A
  /-- Skew-symmetry of `bracket`. -/
  bracket_skew (x y : A) : bracket x y = -bracket y x
  /-- Hom-Jacobi identity for `(bracket, α)`. -/
  bracket_hom_jacobi (x y z : A) :
    bracket (bracket x y) (α z) + bracket (bracket y z) (α x) + bracket (bracket z x) (α y) = 0
  /-- Hom-pre-Lie identity for `(mul, α)`. -/
  mul_hom_assoc_symm (x y z : A) :
    mul (mul x y) (α z) - mul (α x) (mul y z) = mul (mul y x) (α z) - mul (α y) (mul x z)
  /-- Hom-right-commutativity for `(mul, α)`. -/
  mul_hom_right_comm (x y z : A) : mul (mul x y) (α z) = mul (mul x z) (α y)
  /-- Hom-GD compatibility condition:
  `[x ∘ y, α(z)] - [x ∘ z, α(y)] + [x, y] ∘ α(z) - [x, z] ∘ α(y) - α(x) ∘ [y, z] = 0`. -/
  hom_compat (x y z : A) :
    bracket (mul x y) (α z) - bracket (mul x z) (α y) +
      mul (bracket x y) (α z) - mul (bracket x z) (α y) - mul (α x) (bracket y z) = 0

namespace HomGelfandDorfmanBialgebra

section Basic

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Underlying `HomLieAlgebra` of a Hom-GD bialgebra. -/
def toHomLieAlgebra (G : HomGelfandDorfmanBialgebra R A) : HomLieAlgebra R A where
  bracket := G.bracket
  α := G.α
  skew := G.bracket_skew
  hom_jacobi := G.bracket_hom_jacobi

/-- Underlying `HomNovikovAlgebra` of a Hom-GD bialgebra. -/
def toHomNovikovAlgebra (G : HomGelfandDorfmanBialgebra R A) : HomNovikovAlgebra R A where
  mul := G.mul
  α := G.α
  hom_assoc_symm := G.mul_hom_assoc_symm
  hom_mul_right_comm := G.mul_hom_right_comm

/-- Every Gel'fand–Dorfman bialgebra is a Hom-GD bialgebra with `α = LinearMap.id`. -/
def ofGelfandDorfmanBialgebra (G : GelfandDorfmanBialgebra R A) :
    HomGelfandDorfmanBialgebra R A where
  bracket := G.bracket
  mul := G.mul
  α := LinearMap.id
  bracket_skew := G.bracket_skew
  bracket_hom_jacobi := G.bracket_jacobi
  mul_hom_assoc_symm := G.isNovikov.assoc_symm
  mul_hom_right_comm := G.isNovikov.mul_right_comm
  hom_compat := G.compat

@[simp]
theorem ofGelfandDorfmanBialgebra_bracket (G : GelfandDorfmanBialgebra R A) :
    (ofGelfandDorfmanBialgebra G).bracket = G.bracket := rfl

@[simp]
theorem ofGelfandDorfmanBialgebra_mul (G : GelfandDorfmanBialgebra R A) :
    (ofGelfandDorfmanBialgebra G).mul = G.mul := rfl

@[simp]
theorem ofGelfandDorfmanBialgebra_α (G : GelfandDorfmanBialgebra R A) :
    (ofGelfandDorfmanBialgebra G).α = LinearMap.id := rfl

/-- When `G.α = LinearMap.id`, `G` reduces to a `GelfandDorfmanBialgebra`. -/
def toGelfandDorfmanBialgebra (G : HomGelfandDorfmanBialgebra R A) (hα : G.α = LinearMap.id) :
    GelfandDorfmanBialgebra R A where
  bracket := G.bracket
  mul := G.mul
  bracket_skew := G.bracket_skew
  bracket_jacobi x y z := by simpa [hα] using G.bracket_hom_jacobi x y z
  isNovikov := (G.toHomNovikovAlgebra).isNovikovBilin_of_α_eq_id hα
  compat x y z := by simpa [hα] using G.hom_compat x y z

end Basic

end HomGelfandDorfmanBialgebra

/-! ### 4. Hom-Associative Algebras, Derivations, and Hom-Poisson Algebras -/

/-- A *Hom-associative algebra* over a commutative ring `R` consists of an `R`-module `A`, an
`R`-bilinear multiplication `mul`, and an `R`-linear endomorphism `α` satisfying
`α(x) · (y · z) = (x · y) · α(z)`. -/
@[ext]
structure HomAssociativeAlgebra (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] where
  /-- Bilinear multiplication `x · y`. -/
  mul : A →ₗ[R] A →ₗ[R] A
  /-- Twisting linear endomorphism `α`. -/
  α : A →ₗ[R] A
  /-- Hom-associativity: `α(x) · (y · z) = (x · y) · α(z)`. -/
  hom_assoc (x y z : A) : mul (α x) (mul y z) = mul (mul x y) (α z)

namespace HomAssociativeAlgebra

section Basic

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Commutativity predicate `x · y = y · x` on a Hom-associative algebra. -/
def IsComm (H : HomAssociativeAlgebra R A) : Prop :=
  ∀ x y : A, H.mul x y = H.mul y x

/-- Derivation predicate `D(x · y) = D(x) · y + x · D(y)` for an `R`-linear map `D : A →ₗ[R] A`. -/
def IsDerivation (H : HomAssociativeAlgebra R A) (D : A →ₗ[R] A) : Prop :=
  ∀ x y : A, D (H.mul x y) = H.mul (D x) y + H.mul x (D y)

end Basic

section Ring

/-- Every associative `R`-algebra defines a Hom-associative algebra with `α = LinearMap.id`. -/
def ofRing (R A : Type*) [CommRing R] [Ring A] [Algebra R A] : HomAssociativeAlgebra R A where
  mul := LinearMap.mul R A
  α := LinearMap.id
  hom_assoc x y z := (mul_assoc x y z).symm

@[simp]
theorem ofRing_mul (R A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    (ofRing R A).mul = LinearMap.mul R A := rfl

@[simp]
theorem ofRing_α (R A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    (ofRing R A).α = LinearMap.id := rfl

/-- On a commutative associative `R`-algebra, `ofRing R A` is commutative. -/
theorem isComm_ofCommRing (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    (ofRing R A).IsComm :=
  fun x y ↦ mul_comm x y

/-- Any `Derivation R A A` is a derivation of `ofRing R A`. -/
theorem isDerivation_ofDerivation {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) :
    (ofRing R A).IsDerivation D.toLinearMap :=
  fun x y ↦ by simp [smul_eq_mul]; ring

end Ring

end HomAssociativeAlgebra

/-- A *Hom-Poisson algebra* over a commutative ring `R` consists of a commutative Hom-associative
algebra `(A, mul, α)` and a Hom-Lie algebra `(A, bracket, α)` sharing the same twisting map `α`
and satisfying the Hom-Leibniz identity `[α(x), y · z] = α(y) · [x, z] + α(z) · [x, y]`. -/
@[ext]
structure HomPoissonAlgebra (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] where
  /-- Commutative Hom-associative multiplication `x · y`. -/
  mul : A →ₗ[R] A →ₗ[R] A
  /-- Hom-Lie bracket `[x, y]`. -/
  bracket : A →ₗ[R] A →ₗ[R] A
  /-- Shared twisting linear endomorphism `α`. -/
  α : A →ₗ[R] A
  /-- Commutativity of `mul`. -/
  mul_comm (x y : A) : mul x y = mul y x
  /-- Hom-associativity of `mul`. -/
  mul_hom_assoc (x y z : A) : mul (α x) (mul y z) = mul (mul x y) (α z)
  /-- Skew-symmetry of `bracket`. -/
  bracket_skew (x y : A) : bracket x y = -bracket y x
  /-- Hom-Jacobi identity of `bracket`. -/
  bracket_hom_jacobi (x y z : A) :
    bracket (bracket x y) (α z) + bracket (bracket y z) (α x) + bracket (bracket z x) (α y) = 0
  /-- Hom-Poisson compatibility identity:
  `[α(x), y · z] = α(y) · [x, z] + α(z) · [x, y]`. -/
  hom_leibniz (x y z : A) :
    bracket (α x) (mul y z) = mul (α y) (bracket x z) + mul (α z) (bracket x y)

namespace HomPoissonAlgebra

section Basic

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Underlying commutative `HomAssociativeAlgebra` of a Hom-Poisson algebra. -/
def toHomAssociativeAlgebra (P : HomPoissonAlgebra R A) : HomAssociativeAlgebra R A where
  mul := P.mul
  α := P.α
  hom_assoc := P.mul_hom_assoc

theorem toHomAssociativeAlgebra_def (P : HomPoissonAlgebra R A) :
    P.toHomAssociativeAlgebra =
      { mul := P.mul, α := P.α, hom_assoc := P.mul_hom_assoc } := rfl

theorem toHomAssociativeAlgebra_isComm (P : HomPoissonAlgebra R A) :
    P.toHomAssociativeAlgebra.IsComm :=
  P.mul_comm

/-- Underlying `HomLieAlgebra` of a Hom-Poisson algebra. -/
def toHomLieAlgebra (P : HomPoissonAlgebra R A) : HomLieAlgebra R A where
  bracket := P.bracket
  α := P.α
  skew := P.bracket_skew
  hom_jacobi := P.bracket_hom_jacobi

/-- Equivalent left-product form of the Hom-Poisson Leibniz rule:
`[x · y, α(z)] = [x, z] · α(y) + α(x) · [y, z]`. -/
theorem leibniz_left (P : HomPoissonAlgebra R A) (x y z : A) :
    P.bracket (P.mul x y) (P.α z) =
      P.mul (P.bracket x z) (P.α y) + P.mul (P.α x) (P.bracket y z) := by
  have h1 : P.bracket (P.mul x y) (P.α z) = -P.bracket (P.α z) (P.mul x y) :=
    P.bracket_skew (P.mul x y) (P.α z)
  rw [h1, P.hom_leibniz z x y, neg_add, ← map_neg, ← P.bracket_skew y z,
    P.mul_comm (P.α x) (P.bracket y z), ← map_neg, ← P.bracket_skew x z,
    P.mul_comm (P.α y) (P.bracket x z), add_comm]

end Basic

end HomPoissonAlgebra

end Papers.arxiv_1401_3610
