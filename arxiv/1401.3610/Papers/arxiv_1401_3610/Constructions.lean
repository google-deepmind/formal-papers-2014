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

public import Papers.arxiv_1401_3610.Defs

/-!
# Four Constructions of Hom Gel'fand–Dorfman Bialgebras

Formalizes the four general constructions of Hom Gel'fand–Dorfman bialgebras and their corollaries
from Section 3 of Lamei Yuan, *Hom Gel'fand-Dorfman bialgebras and Hom-Lie conformal algebras*
(`arXiv:1401.3610v1`):

1. **Commutator construction from Hom-Novikov algebras**:
   `HomNovikovAlgebra.toHomGelfandDorfmanBialgebra` equipping `(A, ∘, α)` with the commutator
   bracket `[x, y]⁻ = x ∘ y - y ∘ x`.
2. **Endomorphism twisting of Novikov and Gel'fand–Dorfman bialgebras**:
   `IsNovikovBilin.twist`, `IsNovikovBilin.twistToHomGD`, and `GelfandDorfmanBialgebra.twist`
   forming `(A, [·, ·]_α, ∘_α, α)` from an endomorphism `α`.
3. **Differential construction from commutative Hom-associative algebras**:
   `HomAssociativeAlgebra.toHomNovikovAlgebra`,
   `HomAssociativeAlgebra.toHomGelfandDorfmanBialgebra`, and `twistCommAlgToHomGD` using
   `x ∘ y = x · D(y) + λ • (x · y)` and `[x, y]⁻ = x · D(y) - y · D(x)`, together with the
   untwisted identification with `GelfandDorfman` (`twistCommAlgToHomGD_id_eq_gelfandDorfman`).
4. **Differential construction from Hom-Poisson algebras**:
   `HomPoissonAlgebra.toHomGelfandDorfmanBialgebra` for a derivation `D` satisfying
   `D([x, y]) = [D(x), y] + [x, D(y)] + λ • [x, y]`.

## Main declarations

- `Papers.«arxiv-1401.3610».HomNovikovAlgebra.commBracket_mul_hom_jacobi_left`,
  `Papers.«arxiv-1401.3610».HomNovikovAlgebra.commBracket_mul_hom_jacobi_right`,
  `Papers.«arxiv-1401.3610».HomNovikovAlgebra.toHomGelfandDorfmanBialgebra`.
- `Papers.«arxiv-1401.3610».twistBilin`,
  `Papers.«arxiv-1401.3610».IsNovikovBilin.twist`,
  `Papers.«arxiv-1401.3610».IsNovikovBilin.twistToHomGD`,
  `Papers.«arxiv-1401.3610».GelfandDorfmanBialgebra.twist`.
- `Papers.«arxiv-1401.3610».HomAssociativeAlgebra.derivMul`,
  `Papers.«arxiv-1401.3610».HomAssociativeAlgebra.derivMul_hom_assoc_sub`,
  `Papers.«arxiv-1401.3610».HomAssociativeAlgebra.toHomNovikovAlgebra`,
  `Papers.«arxiv-1401.3610».HomAssociativeAlgebra.toHomGelfandDorfmanBialgebra`,
  `Papers.«arxiv-1401.3610».twistCommAlgToHomGD`,
  `Papers.«arxiv-1401.3610».twistCommAlgToHomGD_id_mul`.
- `Papers.«arxiv-1401.3610».HomPoissonAlgebra.toHomGelfandDorfmanBialgebra`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1401.3610v1`):
- Sec. 3, Thm. 3.2 (`\label{th1}`, `\label{commu**}`, `\label{j1}`, `\label{j2}`):
  `HomNovikovAlgebra.commBracket_mul_hom_jacobi_left`,
  `HomNovikovAlgebra.commBracket_mul_hom_jacobi_right`,
  `HomNovikovAlgebra.toHomGelfandDorfmanBialgebra`.
- Sec. 3, Prop. 3.3 (`\label{prop2}`, `\label{****}`): `twistBilin`, `IsNovikovBilin.twist`.
- Sec. 3, Cor. 3.4 (`\label{co}`): `IsNovikovBilin.twistToHomGD`.
- Sec. 3, Thm. 3.5 (`\label{p-2}`): `GelfandDorfmanBialgebra.twist`.
- Sec. 3, Thm. 3.8 (`\label{twist}`, `\label{Gd1}`, `\label{def1}`, `\label{aaaa}`):
  `HomAssociativeAlgebra.derivMul`, `HomAssociativeAlgebra.derivMul_hom_assoc_sub`,
  `HomAssociativeAlgebra.toHomGelfandDorfmanBialgebra`.
- Sec. 3, Cor. 3.9: `HomAssociativeAlgebra.toHomNovikovAlgebra`.
- Sec. 3, Cor. 3.10 (`\label{coro}`, `\label{gd3}`): `twistCommAlgToHomGD`,
  `twistCommAlgToHomGD_id_mul`.
- Sec. 3, Thm. 3.15 (`\label{th2}`, `\label{gd2}`, `\label{hhh}`):
  `HomPoissonAlgebra.toHomGelfandDorfmanBialgebra`.
-/

@[expose] public section

namespace Papers.arxiv_1401_3610

open LinearMap

/-! ### 1. Construction 1: Commutator Hom-GD Bialgebra of a Hom-Novikov Algebra -/

namespace HomNovikovAlgebra

section CommutatorConstruction

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Cyclic right-multiplication identity for the commutator `[x, y]⁻ = x ∘ y - y ∘ x` in a
Hom-Novikov algebra: `[x, y]⁻ ∘ α(z) + [y, z]⁻ ∘ α(x) + [z, x]⁻ ∘ α(y) = 0`. -/
theorem commBracket_mul_hom_jacobi_left (H : HomNovikovAlgebra R A) (x y z : A) :
    H.mul (commBracket H.mul x y) (H.α z) +
      H.mul (commBracket H.mul y z) (H.α x) +
      H.mul (commBracket H.mul z x) (H.α y) = 0 := by
  have h1 := H.hom_mul_right_comm x y z
  have h2 := H.hom_mul_right_comm y z x
  have h3 := H.hom_mul_right_comm z x y
  simp only [commBracket_apply, map_sub, LinearMap.sub_apply]
  calc
    H.mul (H.mul x y) (H.α z) - H.mul (H.mul y x) (H.α z) +
        (H.mul (H.mul y z) (H.α x) - H.mul (H.mul z y) (H.α x)) +
        (H.mul (H.mul z x) (H.α y) - H.mul (H.mul x z) (H.α y)) =
      (H.mul (H.mul x y) (H.α z) - H.mul (H.mul x z) (H.α y)) +
        (H.mul (H.mul y z) (H.α x) - H.mul (H.mul y x) (H.α z)) +
        (H.mul (H.mul z x) (H.α y) - H.mul (H.mul z y) (H.α x)) := by abel
    _ = 0 := by rw [h1, h2, h3, sub_self, sub_self, sub_self, add_zero, add_zero]

/-- Cyclic left-multiplication identity for the commutator `[x, y]⁻ = x ∘ y - y ∘ x` in a
Hom-Novikov algebra: `α(x) ∘ [y, z]⁻ + α(y) ∘ [z, x]⁻ + α(z) ∘ [x, y]⁻ = 0`. -/
theorem commBracket_mul_hom_jacobi_right (H : HomNovikovAlgebra R A) (x y z : A) :
    H.mul (H.α x) (commBracket H.mul y z) +
      H.mul (H.α y) (commBracket H.mul z x) +
      H.mul (H.α z) (commBracket H.mul x y) = 0 := by
  have hleft := H.commBracket_mul_hom_jacobi_left x y z
  have ha1 := H.hom_assoc_symm x y z
  have ha2 := H.hom_assoc_symm y z x
  have ha3 := H.hom_assoc_symm z x y
  simp only [commBracket_apply, map_sub, LinearMap.sub_apply] at hleft ⊢
  calc
    H.mul (H.α x) (H.mul y z) - H.mul (H.α x) (H.mul z y) +
        (H.mul (H.α y) (H.mul z x) - H.mul (H.α y) (H.mul x z)) +
        (H.mul (H.α z) (H.mul x y) - H.mul (H.α z) (H.mul y x)) =
      (H.mul (H.mul x y) (H.α z) - H.mul (H.mul y x) (H.α z) +
        (H.mul (H.mul y z) (H.α x) - H.mul (H.mul z y) (H.α x)) +
        (H.mul (H.mul z x) (H.α y) - H.mul (H.mul x z) (H.α y))) -
        ((H.mul (H.mul x y) (H.α z) - H.mul (H.α x) (H.mul y z)) -
          (H.mul (H.mul y x) (H.α z) - H.mul (H.α y) (H.mul x z))) -
        ((H.mul (H.mul y z) (H.α x) - H.mul (H.α y) (H.mul z x)) -
          (H.mul (H.mul z y) (H.α x) - H.mul (H.α z) (H.mul y x))) -
        ((H.mul (H.mul z x) (H.α y) - H.mul (H.α z) (H.mul x y)) -
          (H.mul (H.mul x z) (H.α y) - H.mul (H.α x) (H.mul z y))) := by abel
    _ = 0 := by rw [hleft, ha1, ha2, ha3]; abel

/-- **First construction of Hom-GD bialgebras**: every Hom-Novikov algebra `(A, ∘, α)` forms a
Hom Gel'fand–Dorfman bialgebra with the commutator bracket `[x, y]⁻ = x ∘ y - y ∘ x`. -/
def toHomGelfandDorfmanBialgebra (H : HomNovikovAlgebra R A) :
    HomGelfandDorfmanBialgebra R A where
  bracket := commBracket H.mul
  mul := H.mul
  α := H.α
  bracket_skew x y := by simp only [commBracket_apply]; abel
  bracket_hom_jacobi x y z := by
    have hl := H.commBracket_mul_hom_jacobi_left x y z
    have hr := H.commBracket_mul_hom_jacobi_right x y z
    simp only [commBracket_apply, map_sub, LinearMap.sub_apply] at hl hr ⊢
    calc
      H.mul (H.mul x y) (H.α z) - H.mul (H.α z) (H.mul x y) -
          (H.mul (H.mul y x) (H.α z) - H.mul (H.α z) (H.mul y x)) +
          (H.mul (H.mul y z) (H.α x) - H.mul (H.α x) (H.mul y z) -
            (H.mul (H.mul z y) (H.α x) - H.mul (H.α x) (H.mul z y))) +
          (H.mul (H.mul z x) (H.α y) - H.mul (H.α y) (H.mul z x) -
            (H.mul (H.mul x z) (H.α y) - H.mul (H.α y) (H.mul x z))) =
        (H.mul (H.mul x y) (H.α z) - H.mul (H.mul y x) (H.α z) +
          (H.mul (H.mul y z) (H.α x) - H.mul (H.mul z y) (H.α x)) +
          (H.mul (H.mul z x) (H.α y) - H.mul (H.mul x z) (H.α y))) -
          (H.mul (H.α x) (H.mul y z) - H.mul (H.α x) (H.mul z y) +
            (H.mul (H.α y) (H.mul z x) - H.mul (H.α y) (H.mul x z)) +
            (H.mul (H.α z) (H.mul x y) - H.mul (H.α z) (H.mul y x))) := by abel
      _ = 0 := by rw [hl, hr, sub_zero]
  mul_hom_assoc_symm := H.hom_assoc_symm
  mul_hom_right_comm := H.hom_mul_right_comm
  hom_compat x y z := by
    have h1 := H.hom_mul_right_comm x y z
    have ha1 := H.hom_assoc_symm x y z
    have ha2 := H.hom_assoc_symm z x y
    simp only [commBracket_apply, map_sub, LinearMap.sub_apply]
    calc
      H.mul (H.mul x y) (H.α z) - H.mul (H.α z) (H.mul x y) -
          (H.mul (H.mul x z) (H.α y) - H.mul (H.α y) (H.mul x z)) +
          (H.mul (H.mul x y) (H.α z) - H.mul (H.mul y x) (H.α z)) -
          (H.mul (H.mul x z) (H.α y) - H.mul (H.mul z x) (H.α y)) -
          (H.mul (H.α x) (H.mul y z) - H.mul (H.α x) (H.mul z y)) =
        (H.mul (H.mul x y) (H.α z) - H.mul (H.mul x z) (H.α y)) +
          ((H.mul (H.mul x y) (H.α z) - H.mul (H.α x) (H.mul y z)) -
            (H.mul (H.mul y x) (H.α z) - H.mul (H.α y) (H.mul x z))) +
          ((H.mul (H.mul z x) (H.α y) - H.mul (H.α z) (H.mul x y)) -
            (H.mul (H.mul x z) (H.α y) - H.mul (H.α x) (H.mul z y))) := by abel
      _ = 0 := by rw [ha1, ha2, h1, sub_self, sub_self, sub_self, add_zero, add_zero]

@[simp]
theorem toHomGelfandDorfmanBialgebra_bracket_apply (H : HomNovikovAlgebra R A) (x y : A) :
    H.toHomGelfandDorfmanBialgebra.bracket x y = H.mul x y - H.mul y x := rfl

@[simp]
theorem toHomGelfandDorfmanBialgebra_mul (H : HomNovikovAlgebra R A) :
    H.toHomGelfandDorfmanBialgebra.mul = H.mul := rfl

@[simp]
theorem toHomGelfandDorfmanBialgebra_α (H : HomNovikovAlgebra R A) :
    H.toHomGelfandDorfmanBialgebra.α = H.α := rfl

end CommutatorConstruction

end HomNovikovAlgebra

/-! ### 2. Construction 2: Twisting Novikov and Gel'fand–Dorfman Bialgebras -/

section Twisting

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Twist an `R`-bilinear map `b : A →ₗ[R] A →ₗ[R] A` by a linear endomorphism `α : A →ₗ[R] A` via
`(x, y) ↦ b (α x) (α y)`. -/
def twistBilin (b : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A where
  toFun x := (b (α x)).comp α
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by simp
  map_smul' r x := LinearMap.ext fun y ↦ by simp

@[simp]
theorem twistBilin_apply (b : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) (x y : A) :
    twistBilin b α x y = b (α x) (α y) := rfl

/-- **Yau's twisting construction of Hom-Novikov algebras**: twisting a Novikov multiplication `mul`
by a multiplication endomorphism `α` via `x ∘_α y = α(x) ∘ α(y)` yields a Hom-Novikov algebra. -/
def IsNovikovBilin.twist {mul : A →ₗ[R] A →ₗ[R] A} (h : IsNovikovBilin mul) (α : A →ₗ[R] A)
    (hα : ∀ x y : A, α (mul x y) = mul (α x) (α y)) : HomNovikovAlgebra R A where
  mul := twistBilin mul α
  α := α
  hom_assoc_symm x y z := by
    simp only [twistBilin_apply, ← hα, ← map_sub]
    exact congrArg α (congrArg α (h.assoc_symm x y z))
  hom_mul_right_comm x y z := by
    simp only [twistBilin_apply, ← hα]
    exact congrArg α (congrArg α (h.mul_right_comm x y z))

@[simp]
theorem IsNovikovBilin.twist_mul {mul : A →ₗ[R] A →ₗ[R] A} (h : IsNovikovBilin mul)
    (α : A →ₗ[R] A) (hα : ∀ x y : A, α (mul x y) = mul (α x) (α y)) :
    (h.twist α hα).mul = twistBilin mul α := rfl

@[simp]
theorem IsNovikovBilin.twist_α {mul : A →ₗ[R] A →ₗ[R] A} (h : IsNovikovBilin mul)
    (α : A →ₗ[R] A) (hα : ∀ x y : A, α (mul x y) = mul (α x) (α y)) :
    (h.twist α hα).α = α := rfl

/-- Twisting a Novikov algebra `(A, ∘)` by an endomorphism `α` produces a Hom-GD bialgebra with
product `x ∘_α y = α(x) ∘ α(y)` and bracket `[x, y]⁻_α = α(x ∘ y) - α(y ∘ x)`. -/
def IsNovikovBilin.twistToHomGD {mul : A →ₗ[R] A →ₗ[R] A} (h : IsNovikovBilin mul) (α : A →ₗ[R] A)
    (hα : ∀ x y : A, α (mul x y) = mul (α x) (α y)) : HomGelfandDorfmanBialgebra R A :=
  (h.twist α hα).toHomGelfandDorfmanBialgebra

theorem IsNovikovBilin.twistToHomGD_bracket_apply {mul : A →ₗ[R] A →ₗ[R] A}
    (h : IsNovikovBilin mul) (α : A →ₗ[R] A) (hα : ∀ x y : A, α (mul x y) = mul (α x) (α y))
    (x y : A) :
    (h.twistToHomGD α hα).bracket x y = α (mul x y) - α (mul y x) := by
  simp [twistToHomGD, hα]

/-- **Second construction of Hom-GD bialgebras**: twisting a Gel'fand–Dorfman bialgebra
`(A, [·, ·], ∘)` by an endomorphism `α` yields a Hom-GD bialgebra `(A, [·, ·]_α, ∘_α, α)`. -/
def GelfandDorfmanBialgebra.twist (G : GelfandDorfmanBialgebra R A) (α : A →ₗ[R] A)
    (hα_br : ∀ x y : A, α (G.bracket x y) = G.bracket (α x) (α y))
    (hα_mul : ∀ x y : A, α (G.mul x y) = G.mul (α x) (α y)) :
    HomGelfandDorfmanBialgebra R A where
  bracket := twistBilin G.bracket α
  mul := twistBilin G.mul α
  α := α
  bracket_skew x y := by simp only [twistBilin_apply]; exact G.bracket_skew (α x) (α y)
  bracket_hom_jacobi x y z := by
    simp only [twistBilin_apply, ← hα_br, ← map_add]
    exact (congrArg α (congrArg α (G.bracket_jacobi x y z))).trans (by simp)
  mul_hom_assoc_symm := (G.isNovikov.twist α hα_mul).hom_assoc_symm
  mul_hom_right_comm := (G.isNovikov.twist α hα_mul).hom_mul_right_comm
  hom_compat x y z := by
    simp only [twistBilin_apply, ← hα_mul, ← hα_br, ← map_add, ← map_sub]
    exact (congrArg α (congrArg α (G.compat x y z))).trans (by simp)

@[simp]
theorem GelfandDorfmanBialgebra.twist_bracket (G : GelfandDorfmanBialgebra R A) (α : A →ₗ[R] A)
    (hα_br : ∀ x y : A, α (G.bracket x y) = G.bracket (α x) (α y))
    (hα_mul : ∀ x y : A, α (G.mul x y) = G.mul (α x) (α y)) :
    (G.twist α hα_br hα_mul).bracket = twistBilin G.bracket α := rfl

@[simp]
theorem GelfandDorfmanBialgebra.twist_mul (G : GelfandDorfmanBialgebra R A) (α : A →ₗ[R] A)
    (hα_br : ∀ x y : A, α (G.bracket x y) = G.bracket (α x) (α y))
    (hα_mul : ∀ x y : A, α (G.mul x y) = G.mul (α x) (α y)) :
    (G.twist α hα_br hα_mul).mul = twistBilin G.mul α := rfl

@[simp]
theorem GelfandDorfmanBialgebra.twist_α (G : GelfandDorfmanBialgebra R A) (α : A →ₗ[R] A)
    (hα_br : ∀ x y : A, α (G.bracket x y) = G.bracket (α x) (α y))
    (hα_mul : ∀ x y : A, α (G.mul x y) = G.mul (α x) (α y)) :
    (G.twist α hα_br hα_mul).α = α := rfl

end Twisting

/-! ### 3. Construction 3: Commutative Hom-Associative Algebras with Commuting Derivation -/

namespace HomAssociativeAlgebra

section DerivConstruction

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Deformed product `x ∘ y = x · D(y) + λ • (x · y)` associated to a linear map `D : A →ₗ[R] A`
and scalar `λ : R` on a Hom-associative algebra `H`. -/
def derivMul (H : HomAssociativeAlgebra R A) (D : A →ₗ[R] A) (lam : R) : A →ₗ[R] A →ₗ[R] A where
  toFun x :=
    { toFun := fun y ↦ H.mul x (D y) + lam • H.mul x y
      map_add' := fun y₁ y₂ ↦ by simp [smul_add]; abel
      map_smul' := fun r y ↦ by simp [smul_add, smul_comm r lam] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by simp [smul_add]; abel
  map_smul' r x := LinearMap.ext fun y ↦ by simp [smul_add, smul_comm r lam]

@[simp]
theorem derivMul_apply (H : HomAssociativeAlgebra R A) (D : A →ₗ[R] A) (lam : R) (x y : A) :
    H.derivMul D lam x y = H.mul x (D y) + lam • H.mul x y := rfl

/-- Expansion of `(x ∘ y) ∘ α(z)` for `x ∘ y = x · D(y) + λ • (x · y)` when `D` commutes with
`α`. -/
theorem derivMul_mul_α (H : HomAssociativeAlgebra R A) {D : A →ₗ[R] A}
    (hDα : D.comp H.α = H.α.comp D) (lam : R) (x y z : A) :
    H.derivMul D lam (H.derivMul D lam x y) (H.α z) =
      H.mul (H.α x) (H.mul (D y) (D z)) +
        lam • (H.mul (H.α x) (H.mul y (D z)) + H.mul (H.α x) (H.mul (D y) z)) +
        (lam * lam) • H.mul (H.α x) (H.mul y z) := by
  have hαD : D (H.α z) = H.α (D z) := LinearMap.congr_fun hDα z
  have h1 : H.mul (H.mul x (D y)) (H.α (D z)) = H.mul (H.α x) (H.mul (D y) (D z)) :=
    (H.hom_assoc x (D y) (D z)).symm
  have h2 : H.mul (H.mul x y) (H.α (D z)) = H.mul (H.α x) (H.mul y (D z)) :=
    (H.hom_assoc x y (D z)).symm
  have h3 : H.mul (H.mul x (D y)) (H.α z) = H.mul (H.α x) (H.mul (D y) z) :=
    (H.hom_assoc x (D y) z).symm
  have h4 : H.mul (H.mul x y) (H.α z) = H.mul (H.α x) (H.mul y z) :=
    (H.hom_assoc x y z).symm
  simp only [derivMul_apply, hαD, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    h1, h2, h3, h4, smul_add, mul_smul]
  abel

/-- Right-commutativity `(x ∘ y) ∘ α(z) = (x ∘ z) ∘ α(y)` for `H.derivMul D lam`. -/
theorem derivMul_hom_mul_right_comm (H : HomAssociativeAlgebra R A) (hcomm : H.IsComm)
    {D : A →ₗ[R] A} (hDα : D.comp H.α = H.α.comp D) (lam : R)
    (x y z : A) :
    H.derivMul D lam (H.derivMul D lam x y) (H.α z) =
      H.derivMul D lam (H.derivMul D lam x z) (H.α y) := by
  rw [H.derivMul_mul_α hDα lam x y z, H.derivMul_mul_α hDα lam x z y,
    hcomm (D y) (D z), hcomm y (D z), hcomm (D y) z, hcomm y z,
    add_comm (H.mul (H.α x) (H.mul (D z) y))]

/-- Explicit Hom-associator identity for `H.derivMul D lam`:
`(x ∘ y) ∘ α(z) - α(x) ∘ (y ∘ z) = -((x · y) · α(D²(z))) - λ • ((x · y) · α(D(z)))`. -/
theorem derivMul_hom_assoc_sub (H : HomAssociativeAlgebra R A) {D : A →ₗ[R] A}
    (hD : H.IsDerivation D) (hDα : D.comp H.α = H.α.comp D) (lam : R) (x y z : A) :
    H.derivMul D lam (H.derivMul D lam x y) (H.α z) -
      H.derivMul D lam (H.α x) (H.derivMul D lam y z) =
      -H.mul (H.mul x y) (H.α (D (D z))) - lam • H.mul (H.mul x y) (H.α (D z)) := by
  have h1 := H.derivMul_mul_α hDα lam x y z
  have hd1 := hD y (D z)
  have hd2 := hD y z
  have ha1 : H.mul (H.α x) (H.mul y (D (D z))) = H.mul (H.mul x y) (H.α (D (D z))) :=
    H.hom_assoc x y (D (D z))
  have ha2 : H.mul (H.α x) (H.mul y (D z)) = H.mul (H.mul x y) (H.α (D z)) :=
    H.hom_assoc x y (D z)
  rw [h1]
  simp only [derivMul_apply, hd1, hd2, map_add, map_smul, ha1, ha2, smul_add, mul_smul]
  abel

/-- **Generalization of Yau's Hom-Novikov construction**: on a commutative Hom-associative
algebra `(A, ·, α)` with a commuting derivation `D`, `x ∘ y = x · D(y) + λ • (x · y)` equips `A`
with a Hom-Novikov algebra structure. -/
def toHomNovikovAlgebra (H : HomAssociativeAlgebra R A) (hcomm : H.IsComm) {D : A →ₗ[R] A}
    (hD : H.IsDerivation D) (hDα : D.comp H.α = H.α.comp D) (lam : R) :
    HomNovikovAlgebra R A where
  mul := H.derivMul D lam
  α := H.α
  hom_assoc_symm x y z := by
    rw [H.derivMul_hom_assoc_sub hD hDα lam x y z,
      H.derivMul_hom_assoc_sub hD hDα lam y x z, hcomm x y]
  hom_mul_right_comm := H.derivMul_hom_mul_right_comm hcomm hDα lam

/-- **Third construction of Hom-GD bialgebras**: on a commutative Hom-associative algebra
`(A, ·, α)` with a commuting derivation `D`, `x ∘ y = x · D(y) + λ • (x · y)` and
`[x, y]⁻ = x · D(y) - y · D(x)` form a Hom-GD bialgebra. -/
def toHomGelfandDorfmanBialgebra (H : HomAssociativeAlgebra R A) (hcomm : H.IsComm)
    {D : A →ₗ[R] A} (hD : H.IsDerivation D) (hDα : D.comp H.α = H.α.comp D) (lam : R) :
    HomGelfandDorfmanBialgebra R A :=
  (H.toHomNovikovAlgebra hcomm hD hDα lam).toHomGelfandDorfmanBialgebra

theorem toHomGelfandDorfmanBialgebra_bracket_apply (H : HomAssociativeAlgebra R A)
    (hcomm : H.IsComm) {D : A →ₗ[R] A} (hD : H.IsDerivation D) (hDα : D.comp H.α = H.α.comp D)
    (lam : R) (x y : A) :
    (H.toHomGelfandDorfmanBialgebra hcomm hD hDα lam).bracket x y =
      H.mul x (D y) - H.mul y (D x) := by
  simp only [toHomGelfandDorfmanBialgebra,
    HomNovikovAlgebra.toHomGelfandDorfmanBialgebra_bracket_apply,
    toHomNovikovAlgebra, derivMul_apply, hcomm x y]
  abel

end DerivConstruction

end HomAssociativeAlgebra

section CommAlgTwist

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Twist a commutative associative `R`-algebra `A` by an `R`-algebra endomorphism `α : A →ₐ[R] A`
into a commutative Hom-associative algebra `(A, (x, y) ↦ α(x * y), α)`. -/
def twistCommAlgToHomAssoc (α : A →ₐ[R] A) : HomAssociativeAlgebra R A where
  mul := twistBilin (LinearMap.mul R A) α.toLinearMap
  α := α.toLinearMap
  hom_assoc x y z := by simp [mul_assoc]

theorem twistCommAlgToHomAssoc_def (α : A →ₐ[R] A) :
    twistCommAlgToHomAssoc α =
      { mul := twistBilin (LinearMap.mul R A) α.toLinearMap
        α := α.toLinearMap
        hom_assoc := fun x y z ↦ by simp [mul_assoc] } := rfl

theorem twistCommAlgToHomAssoc_isComm (α : A →ₐ[R] A) :
    (twistCommAlgToHomAssoc α).IsComm :=
  fun x y ↦ by simp [twistCommAlgToHomAssoc, mul_comm]

theorem twistCommAlgToHomAssoc_isDerivation (α : A →ₐ[R] A) (D : Derivation R A A)
    (hDα : ∀ x : A, D (α x) = α (D x)) :
    (twistCommAlgToHomAssoc α).IsDerivation D.toLinearMap := by
  intro x y
  simp [twistCommAlgToHomAssoc, hDα, smul_eq_mul]
  ring

/-- **Twisted differential construction of Hom-GD bialgebras**: on a commutative associative
`R`-algebra `A` with an `R`-algebra endomorphism `α` and a commuting derivation `D`,
`x ∘ y = α(x * D y) + λ • α(x * y)` and `[x, y]⁻ = α(x * D y) - α(y * D x)` form a
Hom-GD bialgebra. -/
def twistCommAlgToHomGD (α : A →ₐ[R] A) (D : Derivation R A A)
    (hDα : ∀ x : A, D (α x) = α (D x)) (lam : R) :
    HomGelfandDorfmanBialgebra R A :=
  (twistCommAlgToHomAssoc α).toHomGelfandDorfmanBialgebra
    (twistCommAlgToHomAssoc_isComm α)
    (twistCommAlgToHomAssoc_isDerivation α D hDα)
    (LinearMap.ext hDα)
    lam

theorem twistCommAlgToHomGD_def (α : A →ₐ[R] A) (D : Derivation R A A)
    (hDα : ∀ x : A, D (α x) = α (D x)) (lam : R) :
    twistCommAlgToHomGD α D hDα lam =
      (twistCommAlgToHomAssoc α).toHomGelfandDorfmanBialgebra
        (twistCommAlgToHomAssoc_isComm α)
        (twistCommAlgToHomAssoc_isDerivation α D hDα)
        (LinearMap.ext hDα)
        lam := rfl

@[simp]
theorem twistCommAlgToHomGD_mul_apply (α : A →ₐ[R] A) (D : Derivation R A A)
    (hDα : ∀ x : A, D (α x) = α (D x)) (lam : R) (x y : A) :
    (twistCommAlgToHomGD α D hDα lam).mul x y = α (x * D y) + lam • α (x * y) := by
  simp [twistCommAlgToHomGD, HomAssociativeAlgebra.toHomGelfandDorfmanBialgebra,
    HomAssociativeAlgebra.toHomNovikovAlgebra, twistCommAlgToHomAssoc]

theorem twistCommAlgToHomGD_bracket_apply (α : A →ₐ[R] A) (D : Derivation R A A)
    (hDα : ∀ x : A, D (α x) = α (D x)) (lam : R) (x y : A) :
    (twistCommAlgToHomGD α D hDα lam).bracket x y = α (x * D y) - α (y * D x) := by
  unfold twistCommAlgToHomGD
  rw [HomAssociativeAlgebra.toHomGelfandDorfmanBialgebra_bracket_apply]
  simp [twistCommAlgToHomAssoc]

/-- When `α = AlgHom.id R A`, the product of `twistCommAlgToHomGD` agrees with the canonical
Gel'fand–Dorfman–Filipov algebra `GelfandDorfman D (algebraMap R A lam)`. -/
theorem twistCommAlgToHomGD_id_mul (D : Derivation R A A) (lam : R) (x y : A) :
    GelfandDorfman.ofGelfandDorfman
        ((twistCommAlgToHomGD (AlgHom.id R A) D (fun _ ↦ rfl) lam).mul x y) =
      GelfandDorfman.ofGelfandDorfman (D := D) (c := algebraMap R A lam) x *
        GelfandDorfman.ofGelfandDorfman y := by
  apply GelfandDorfman.toGelfandDorfman.injective
  rw [twistCommAlgToHomGD_mul_apply (hDα := fun _ ↦ rfl),
    GelfandDorfman.toGelfandDorfman_ofGelfandDorfman, GelfandDorfman.toGelfandDorfman_mul]
  simp only [AlgHom.coe_id, id_eq, GelfandDorfman.toGelfandDorfman_ofGelfandDorfman,
    Algebra.smul_def]
  ring

end CommAlgTwist

/-! ### 4. Construction 4: Hom-Poisson Algebras with Twisted Derivation -/

namespace HomPoissonAlgebra

section PoissonConstruction

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- **Fourth construction of Hom-GD bialgebras**: on a Hom-Poisson algebra `(A, ·, [·, ·], α)`,
if `D` is a derivation of `(A, ·)` commuting with `α` and satisfying
`D([x, y]) = [D(x), y] + [x, D(y)] + λ • [x, y]`, then `(A, [·, ·], ∘, α)` with
`x ∘ y = x · D(y) + λ • (x · y)` forms a Hom-GD bialgebra. -/
def toHomGelfandDorfmanBialgebra (P : HomPoissonAlgebra R A) (D : A →ₗ[R] A)
    (hD_mul : P.toHomAssociativeAlgebra.IsDerivation D) (hDα : D.comp P.α = P.α.comp D)
    (lam : R)
    (hD_br : ∀ x y : A,
      D (P.bracket x y) = P.bracket (D x) y + P.bracket x (D y) + lam • P.bracket x y) :
    HomGelfandDorfmanBialgebra R A :=
  let H := P.toHomAssociativeAlgebra.toHomNovikovAlgebra P.toHomAssociativeAlgebra_isComm
    hD_mul hDα lam
  { bracket := P.bracket
    mul := H.mul
    α := P.α
    bracket_skew := P.bracket_skew
    bracket_hom_jacobi := P.bracket_hom_jacobi
    mul_hom_assoc_symm := H.hom_assoc_symm
    mul_hom_right_comm := H.hom_mul_right_comm
    hom_compat := fun x y z ↦ by
      have hαD : D (P.α y) = P.α (D y) := LinearMap.congr_fun hDα y
      have hαDz : D (P.α z) = P.α (D z) := LinearMap.congr_fun hDα z
      have hl1 := P.leibniz_left x (D y) z
      have hl2 := P.leibniz_left x (D z) y
      have hl3 := P.leibniz_left x y z
      have hl4 := P.leibniz_left x z y
      simp only [H, HomAssociativeAlgebra.toHomNovikovAlgebra, HomAssociativeAlgebra.derivMul_apply,
        toHomAssociativeAlgebra_def, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
        hαD, hαDz, hD_br, smul_add, hl1, hl2, hl3, hl4, P.bracket_skew z y, P.bracket_skew (D z) y,
        map_neg, smul_neg]
      abel }

@[simp]
theorem toHomGelfandDorfmanBialgebra_bracket (P : HomPoissonAlgebra R A) (D : A →ₗ[R] A)
    (hD_mul : P.toHomAssociativeAlgebra.IsDerivation D) (hDα : D.comp P.α = P.α.comp D)
    (lam : R)
    (hD_br : ∀ x y : A,
      D (P.bracket x y) = P.bracket (D x) y + P.bracket x (D y) + lam • P.bracket x y) :
    (P.toHomGelfandDorfmanBialgebra D hD_mul hDα lam hD_br).bracket = P.bracket := rfl

@[simp]
theorem toHomGelfandDorfmanBialgebra_mul_apply (P : HomPoissonAlgebra R A) (D : A →ₗ[R] A)
    (hD_mul : P.toHomAssociativeAlgebra.IsDerivation D) (hDα : D.comp P.α = P.α.comp D)
    (lam : R)
    (hD_br : ∀ x y : A,
      D (P.bracket x y) = P.bracket (D x) y + P.bracket x (D y) + lam • P.bracket x y)
    (x y : A) :
    (P.toHomGelfandDorfmanBialgebra D hD_mul hDα lam hD_br).mul x y =
      P.mul x (D y) + lam • P.mul x y := rfl

@[simp]
theorem toHomGelfandDorfmanBialgebra_α (P : HomPoissonAlgebra R A) (D : A →ₗ[R] A)
    (hD_mul : P.toHomAssociativeAlgebra.IsDerivation D) (hDα : D.comp P.α = P.α.comp D)
    (lam : R)
    (hD_br : ∀ x y : A,
      D (P.bracket x y) = P.bracket (D x) y + P.bracket x (D y) + lam • P.bracket x y) :
    (P.toHomGelfandDorfmanBialgebra D hD_mul hDα lam hD_br).α = P.α := rfl

end PoissonConstruction

end HomPoissonAlgebra

end Papers.arxiv_1401_3610
