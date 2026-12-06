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
public import Papers.arxiv_1401_3610.Conformal
import Mathlib.Tactic.FieldSimp

/-!
# Formal Distributions and Hom-Lie Conformal Algebras from Hom-Lie Algebras

Formalizes the formal distribution calculus, delta distribution identities, locality, Kac's
decomposition theorem, formal Fourier transform, `λ`-bracket and `j`-product properties,
formal distribution Hom-Lie algebras, conformal families, and current-like Hom-Lie conformal
algebras from Section 4 (Definitions 4.4, 4.8, 4.10; Theorem 4.5; Propositions 4.6, 4.7;
Examples 4.9, 4.11) of Lamei Yuan, *Hom Gel'fand-Dorfman bialgebras and Hom-Lie conformal
algebras* (`arXiv:1401.3610v1`).

## Main declarations

- `Papers.«arxiv-1401.3610».FormalDist1`,
  `Papers.«arxiv-1401.3610».FormalDist2`,
  `Papers.«arxiv-1401.3610».FormalDist3`,
  `Papers.«arxiv-1401.3610».deriv1`,
  `Papers.«arxiv-1401.3610».derivZ2`,
  `Papers.«arxiv-1401.3610».derivW2`,
  `Papers.«arxiv-1401.3610».mulZSubW`,
  `Papers.«arxiv-1401.3610».deltaDist`,
  `Papers.«arxiv-1401.3610».derivZ2_deltaDist`,
  `Papers.«arxiv-1401.3610».mulZSubW_pow_derivW2_pow_deltaDist`.
- `Papers.«arxiv-1401.3610».IsLocal`,
  `Papers.«arxiv-1401.3610».nthCoeff`,
  `Papers.«arxiv-1401.3610».nthCoeffX`,
  `Papers.«arxiv-1401.3610».nthCoeffZ`,
  `Papers.«arxiv-1401.3610».nthCoeff_comp`,
  `Papers.«arxiv-1401.3610».mulDeltaDerivW`,
  `Papers.«arxiv-1401.3610».kac_decomposition`,
  `Papers.«arxiv-1401.3610».isLocal_of_sum_mulDeltaDerivW`.
- `Papers.«arxiv-1401.3610».fourierTransform`,
  `Papers.«arxiv-1401.3610».fourierTransformPoly`,
  `Papers.«arxiv-1401.3610».fourierTransformPoly_derivZ2`,
  `Papers.«arxiv-1401.3610».fourierTransformPoly_derivW2`,
  `Papers.«arxiv-1401.3610».fourierTransform_swap2`,
  `Papers.«arxiv-1401.3610».fourierTransform_comp`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1401.3610v1`):
- Sec. 4, `\eqref{deta}`–`\eqref{deta33}`: `deltaDist`, `derivZ2_deltaDist`,
  `mulZSubW_pow_derivW2_pow_deltaDist`.
- Sec. 4, Def. 4.4 & Thm. 4.5 (`\label{decom}`): `IsLocal`, `nthCoeff`, `mulDeltaDerivW`,
  `kac_decomposition`, `isLocal_of_sum_mulDeltaDerivW`.
- Sec. 4, `\eqref{fourier}`–`\eqref{fourier3}`: `fourierTransform`, `fourierTransformPoly`,
  `fourierTransformPoly_derivZ2`, `fourierTransformPoly_derivW2`, `fourierTransform_swap2`,
  `fourierTransform_comp`.
-/

@[expose] public section

namespace Papers.arxiv_1401_3610

open Finset

/-! ### 1. Formal Distributions in One and Two Variables -/

/-- A `V`-valued formal distribution `a(z) = ∑_{n ∈ ℤ} a_{(n)} z^{-n-1}` in one variable,
represented by its Fourier coefficient sequence `n ↦ a_{(n)}`. -/
abbrev FormalDist1 (_R V : Type*) := ℤ → V

/-- A `V`-valued formal distribution `a(z, w) = ∑_{m, n ∈ ℤ} a_{(m, n)} z^{-m-1} w^{-n-1}` in two
variables, represented by its Fourier coefficient family `(m, n) ↦ a_{(m, n)}`. -/
abbrev FormalDist2 (_R V : Type*) := ℤ × ℤ → V

/-- A `V`-valued formal distribution `A(z, x, w)` in three variables. -/
abbrev FormalDist3 (_R V : Type*) := ℤ × ℤ × ℤ → V

section FormalDistCalculus

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Formal residue `Res_z a(z) = a_{(0)}` of a 1-variable formal distribution. -/
def resZ1 : FormalDist1 R V →ₗ[R] V where
  toFun a := a 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem resZ1_apply (a : FormalDist1 R V) : resZ1 (R := R) a = a 0 := rfl

/-- Formal derivative `(∂_z a)(z) = ∑_{n ∈ ℤ} (-n) a_{(n-1)} z^{-n-1}` in one variable. -/
def deriv1 : FormalDist1 R V →ₗ[R] FormalDist1 R V where
  toFun a n := (-n : ℤ) • a (n - 1)
  map_add' _ _ := funext fun n ↦ smul_add (-n : ℤ) _ _
  map_smul' r _ := funext fun n ↦ smul_comm (-n : ℤ) r _

@[simp]
theorem deriv1_apply (a : FormalDist1 R V) (n : ℤ) :
    deriv1 (R := R) a n = (-n : ℤ) • a (n - 1) := rfl

/-- Constant formal distribution `g(z) = ∑_{n ∈ ℤ} g z^{-n-1}` associated to `g ∈ V`. -/
def constDist : V →ₗ[R] FormalDist1 R V where
  toFun v _ := v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem constDist_apply (v : V) (n : ℤ) : constDist (R := R) v n = v := rfl

/-- Partial formal residue `Res_z a(z, w) = ∑_{n ∈ ℤ} a_{(0, n)} w^{-n-1}`. -/
def resZ2 : FormalDist2 R V →ₗ[R] FormalDist1 R V where
  toFun a n := a (0, n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem resZ2_apply (a : FormalDist2 R V) (n : ℤ) : resZ2 (R := R) a n = a (0, n) := rfl

/-- Multiplication by `z - w` on 2-variable formal distributions:
`((z - w) a)_{(m, n)} = a_{(m + 1, n)} - a_{(m, n + 1)}`. -/
def mulZSubW : FormalDist2 R V →ₗ[R] FormalDist2 R V where
  toFun a p := a (p.1 + 1, p.2) - a (p.1, p.2 + 1)
  map_add' _ _ := funext fun p ↦ by
    simp only [Pi.add_apply]
    abel
  map_smul' r _ := funext fun p ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_sub]

@[simp]
theorem mulZSubW_apply (a : FormalDist2 R V) (m n : ℤ) :
    mulZSubW (R := R) a (m, n) = a (m + 1, n) - a (m, n + 1) := rfl

/-- Partial derivative `∂_z` on 2-variable formal distributions:
`(∂_z a)_{(m, n)} = (-m) a_{(m - 1, n)}`. -/
def derivZ2 : FormalDist2 R V →ₗ[R] FormalDist2 R V where
  toFun a p := (-p.1 : ℤ) • a (p.1 - 1, p.2)
  map_add' _ _ := funext fun p ↦ smul_add (-p.1 : ℤ) _ _
  map_smul' r _ := funext fun p ↦ smul_comm (-p.1 : ℤ) r _

@[simp]
theorem derivZ2_apply (a : FormalDist2 R V) (m n : ℤ) :
    derivZ2 (R := R) a (m, n) = (-m : ℤ) • a (m - 1, n) := rfl

/-- Partial derivative `∂_w` on 2-variable formal distributions:
`(∂_w a)_{(m, n)} = (-n) a_{(m, n - 1)}`. -/
def derivW2 : FormalDist2 R V →ₗ[R] FormalDist2 R V where
  toFun a p := (-p.2 : ℤ) • a (p.1, p.2 - 1)
  map_add' _ _ := funext fun p ↦ smul_add (-p.2 : ℤ) _ _
  map_smul' r _ := funext fun p ↦ smul_comm (-p.2 : ℤ) r _

@[simp]
theorem derivW2_apply (a : FormalDist2 R V) (m n : ℤ) :
    derivW2 (R := R) a (m, n) = (-n : ℤ) • a (m, n - 1) := rfl

/-- Swap variables `a(z, w) ↦ a(w, z)` on 2-variable formal distributions. -/
def swap2 : FormalDist2 R V →ₗ[R] FormalDist2 R V where
  toFun a p := a (p.2, p.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem swap2_apply (a : FormalDist2 R V) (m n : ℤ) : swap2 (R := R) a (m, n) = a (n, m) := rfl

/-- Binomial expansion of `(z - w)^j a(z, w)` in coordinates `(m, n)`:
`((z - w)^j a)_{(m, n)} = ∑_{r ≤ j} (-1)^{j - r} C(j, r) a_{(m + r, n + j - r)}`. -/
theorem mulZSubW_pow_apply (j : ℕ) (a : FormalDist2 R V) (m n : ℤ) :
    ((mulZSubW (R := R) : Module.End R (FormalDist2 R V)) ^ j) a (m, n) =
      ∑ r ∈ Finset.range (j + 1),
        (((-1 : ℤ) ^ (j - r)) * (Nat.choose j r : ℤ)) • a (m + (r : ℤ), n + ((j - r : ℕ) : ℤ)) := by
  induction j generalizing m n with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, mulZSubW_apply, ih (m + 1) n, ih m (n + 1),
      Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one, Nat.cast_add,
      Nat.sub_zero, Nat.choose_zero_right, CharP.cast_eq_zero, add_zero]
    rw [sub_add_eq_sub_sub, add_sub_right_comm, add_sub_assoc, ← Finset.sum_sub_distrib]
    have hmid :
        (∑ r ∈ Finset.range j,
          ((((-1 : ℤ) ^ (j - r)) * (Nat.choose j r : ℤ)) •
              a (m + 1 + (r : ℤ), n + ((j - r : ℕ) : ℤ)) -
            (((-1 : ℤ) ^ (j - (r + 1))) * (Nat.choose j (r + 1) : ℤ)) •
              a (m + ((r + 1 : ℕ) : ℤ), n + 1 + ((j - (r + 1) : ℕ) : ℤ)))) =
        ∑ r ∈ Finset.range j,
          (((-1 : ℤ) ^ (j + 1 - (r + 1))) * (Nat.choose (j + 1) (r + 1) : ℤ)) •
            a (m + ((r + 1 : ℕ) : ℤ), n + ((j + 1 - (r + 1) : ℕ) : ℤ)) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrj : r < j := Finset.mem_range.mp hr
      have hcoord1 : m + 1 + (r : ℤ) = m + ((r + 1 : ℕ) : ℤ) := by push_cast; ring
      have hcoord2 : n + ((j - r : ℕ) : ℤ) = n + ((j + 1 - (r + 1) : ℕ) : ℤ) := by
        have : j - r = j + 1 - (r + 1) := by omega
        rw [this]
      have hcoord3 : n + 1 + ((j - (r + 1) : ℕ) : ℤ) = n + ((j + 1 - (r + 1) : ℕ) : ℤ) := by
        have hsub : j - (r + 1) + 1 = j + 1 - (r + 1) := by omega
        calc
          n + 1 + ((j - (r + 1) : ℕ) : ℤ) = n + (((j - (r + 1) + 1 : ℕ) : ℤ)) := by
            push_cast; ring
          _ = n + ((j + 1 - (r + 1) : ℕ) : ℤ) := by rw [hsub]
      have hsub1 : j + 1 - (r + 1) = j - r := by omega
      have hpow : (-1 : ℤ) ^ (j - (r + 1)) = -((-1 : ℤ) ^ (j - r)) := by
        have hstep : j - r = (j - (r + 1)) + 1 := by omega
        rw [hstep, pow_succ', neg_one_mul, neg_neg]
      have hchoose : (Nat.choose (j + 1) (r + 1) : ℤ) =
          (Nat.choose j r : ℤ) + (Nat.choose j (r + 1) : ℤ) := by
        exact_mod_cast Nat.choose_succ_succ j r
      rw [hcoord1, hcoord2, hcoord3, hsub1, hpow, hchoose, mul_add, add_smul, neg_mul, neg_smul,
        sub_neg_eq_add]
    simp only [Nat.cast_add, Nat.cast_one] at hmid ⊢
    rw [hmid]
    have hfirst : -((((-1 : ℤ) ^ j) * 1) • a (m, n + 1 + (j : ℤ))) =
        (((-1 : ℤ) ^ (j + 1 - 0)) * (Nat.choose (j + 1) 0 : ℤ)) •
          a (m + (0 : ℤ), n + ((j + 1 - 0 : ℕ) : ℤ)) := by
      have hcoord : n + 1 + (j : ℤ) = n + ((j + 1 : ℕ) : ℤ) := by push_cast; ring
      simp only [Nat.sub_zero, pow_succ', neg_one_mul, Nat.choose_zero_right, Nat.cast_one,
        mul_one, neg_smul, add_zero, hcoord]
    have hlast : (1 : ℤ) • a (m + 1 + (j : ℤ), n) =
        (((-1 : ℤ) ^ 0) * 1) • a (m + ((j + 1 : ℕ) : ℤ), n + (0 : ℤ)) := by
      have hcoord : m + 1 + (j : ℤ) = m + ((j + 1 : ℕ) : ℤ) := by push_cast; ring
      simp [hcoord]
    rw [sub_eq_add_neg, hfirst, hlast, Finset.sum_range_succ' _ (j + 1), Finset.sum_range_succ _ j]
    simp only [Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one, Nat.sub_zero,
      Nat.choose_zero_right, Nat.cast_zero, add_zero, Nat.cast_add]
    abel

/-! ### 2. Delta Distribution and Kac's Decomposition Theorem (`\label{decom}`) -/

/-- The formal delta distribution `δ(z, w) = ∑_{n ∈ ℤ} z^{-n-1} w^n`, supported on `m + n = -1`. -/
def deltaDist : FormalDist2 R R :=
  fun p ↦ if p.1 + p.2 = -1 then 1 else 0

/-- First delta identity (`\eqref{deta33}`): `∂_z δ(z, w) = -∂_w δ(z, w)`. -/
theorem derivZ2_deltaDist : derivZ2 (R := R) deltaDist = -derivW2 (R := R) deltaDist := by
  ext ⟨m, n⟩
  simp only [derivZ2_apply, derivW2, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply, deltaDist]
  by_cases h : m + n = 0
  · have h1 : m - 1 + n = -1 := by omega
    have h2 : m + (n - 1) = -1 := by omega
    have hmn : -n = m := by omega
    simp [h1, h2, hmn]
  · have h1 : m - 1 + n ≠ -1 := by omega
    have h2 : m + (n - 1) ≠ -1 := by omega
    simp [h1, h2]

/-- Descending integer factorial `m (m - 1) ⋯ (m - j + 1) ∈ ℤ`. -/
def descFactorialZ (m : ℤ) : ℕ → ℤ
  | 0 => 1
  | j + 1 => descFactorialZ m j * (m - (j : ℤ))

@[simp]
theorem descFactorialZ_zero (m : ℤ) : descFactorialZ m 0 = 1 := rfl

@[simp]
theorem descFactorialZ_succ (m : ℤ) (j : ℕ) :
    descFactorialZ m (j + 1) = descFactorialZ m j * (m - (j : ℤ)) := rfl

theorem descFactorialZ_ofNat (n j : ℕ) :
    descFactorialZ (n : ℤ) j = (Nat.descFactorial n j : ℤ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [descFactorialZ_succ, ih, Nat.descFactorial_succ]
    by_cases hjn : j ≤ n
    · rw [Nat.cast_mul, Nat.cast_sub hjn]
      ring
    · have h0 : Nat.descFactorial n j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [h0]

theorem descFactorialZ_shift (m : ℤ) (j : ℕ) :
    descFactorialZ (m + 1) (j + 1) = ((j + 1 : ℕ) : ℤ) * descFactorialZ m j +
      descFactorialZ m (j + 1) := by
  induction j with
  | zero => simp; ring
  | succ j ih =>
    have hstep1 : descFactorialZ m j * (m - (j : ℤ)) = descFactorialZ m (j + 1) := rfl
    have hstep2 : descFactorialZ m (j + 1) * (m - (j : ℤ)) =
        descFactorialZ m (j + 1) * (m - ((j + 1 : ℕ) : ℤ)) + descFactorialZ m (j + 1) := by
      push_cast; ring
    calc
      descFactorialZ (m + 1) (j + 2) =
        descFactorialZ (m + 1) (j + 1) * ((m + 1) - ((j + 1 : ℕ) : ℤ)) := rfl
      _ = (((j + 1 : ℕ) : ℤ) * descFactorialZ m j + descFactorialZ m (j + 1)) *
            (m - (j : ℤ)) := by
          rw [ih]
          congr 1
          push_cast; ring
      _ = ((j + 1 : ℕ) : ℤ) * (descFactorialZ m j * (m - (j : ℤ))) +
            descFactorialZ m (j + 1) * (m - (j : ℤ)) := by ring
      _ = ((j + 2 : ℕ) : ℤ) * descFactorialZ m (j + 1) +
            descFactorialZ m (j + 2) := by
          rw [hstep1, hstep2, ← descFactorialZ_succ m (j + 1)]
          push_cast; ring

/-- Product `c(w) ∂_w^j δ(z, w)` of a 1-variable distribution `c(w)` with `∂_w^j δ(z, w)`:
its `(m, n)`-coefficient is `descFactorialZ m j • c_{(m + n - j)}`. -/
def mulDeltaDerivW (c : FormalDist1 R V) (j : ℕ) : FormalDist2 R V :=
  fun p ↦ descFactorialZ p.1 j • c (p.1 + p.2 - (j : ℤ))

omit [CommRing R] [Module R V] in
@[simp]
theorem mulDeltaDerivW_apply (c : FormalDist1 R V) (j : ℕ) (m n : ℤ) :
    mulDeltaDerivW (R := R) c j (m, n) = descFactorialZ m j • c (m + n - (j : ℤ)) := rfl

omit [CommRing R] [Module R V] in
theorem mulDeltaDerivW_zero_apply (c : FormalDist1 R V) (m n : ℤ) :
    mulDeltaDerivW (R := R) c 0 (m, n) = c (m + n) := by
  simp

theorem mulZSubW_mulDeltaDerivW_zero (c : FormalDist1 R V) :
    mulZSubW (R := R) (mulDeltaDerivW (R := R) c 0) = 0 := by
  ext ⟨m, n⟩
  simp only [mulZSubW_apply, mulDeltaDerivW_zero_apply, Pi.zero_apply]
  rw [add_assoc m 1 n, add_comm 1 n, sub_self]

theorem mulZSubW_mulDeltaDerivW_succ (c : FormalDist1 R V) (j : ℕ) :
    mulZSubW (R := R) (mulDeltaDerivW (R := R) c (j + 1)) =
      ((j + 1 : ℕ) : ℤ) • mulDeltaDerivW (R := R) c j := by
  ext ⟨m, n⟩
  simp only [mulZSubW_apply, mulDeltaDerivW_apply, Pi.smul_apply]
  have h1 : m + 1 + n - ((j + 1 : ℕ) : ℤ) = m + n - (j : ℤ) := by push_cast; ring
  have h2 : m + (n + 1) - ((j + 1 : ℕ) : ℤ) = m + n - (j : ℤ) := by push_cast; ring
  rw [h1, h2, descFactorialZ_shift, add_smul, add_sub_cancel_right, mul_smul]

/-- Second delta identity (`\eqref{deta33}`): `(z - w)^m ∂_w^n δ(z, w) = 0` for `m > n`. -/
theorem mulZSubW_pow_mulDeltaDerivW_eq_zero (c : FormalDist1 R V) {m n : ℕ} (h : n < m) :
    ((mulZSubW (R := R) : Module.End R (FormalDist2 R V)) ^ m)
      (mulDeltaDerivW (R := R) c n) = 0 := by
  induction n generalizing m with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
    rw [Nat.add_comm 1 k, pow_add, pow_one, mul_apply_eq_comp, mulZSubW_mulDeltaDerivW_zero,
      map_zero]
  | succ n ih =>
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [pow_succ, mul_apply_eq_comp, mulZSubW_mulDeltaDerivW_succ, map_zsmul,
      ih (Nat.lt_of_succ_lt_succ h), smul_zero]

/-- Explicit formula for `∂_w^n δ(z, w)`: equals
`mulDeltaDerivW (fun m ↦ if m = -1 then 1 else 0) n`. -/
theorem derivW2_pow_deltaDist (n : ℕ) :
    ((derivW2 (R := R) : Module.End R (FormalDist2 R R)) ^ n) deltaDist =
      mulDeltaDerivW (R := R) (fun m : ℤ ↦ if m = -1 then (1 : R) else 0) n := by
  induction n with
  | zero =>
    ext ⟨m, k⟩
    simp only [pow_zero, one_apply_eq_self, deltaDist, mulDeltaDerivW_zero_apply]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    ext ⟨m, k⟩
    simp only [derivW2_apply, mulDeltaDerivW_apply, zsmul_eq_mul]
    by_cases h : m + (k - 1) - (n : ℤ) = -1
    · have h' : m + k - ((n + 1 : ℕ) : ℤ) = -1 := by push_cast; omega
      have hmk : (-k : ℤ) = m - (n : ℤ) := by omega
      simp only [h, ↓reduceIte, h', one_mul, descFactorialZ_succ, hmk, Int.cast_mul, mul_comm]
    · have h' : m + k - ((n + 1 : ℕ) : ℤ) ≠ -1 := by push_cast; omega
      simp only [h, ↓reduceIte, h', mul_zero]

/-- Corollary of `derivW2_pow_deltaDist` and `mulZSubW_pow_mulDeltaDerivW_eq_zero`:
`(z - w)^m ∂_w^n δ(z, w) = 0` for `m > n` (`\eqref{deta33}`). -/
theorem mulZSubW_pow_derivW2_pow_deltaDist {m n : ℕ} (h : n < m) :
    ((mulZSubW (R := R) : Module.End R (FormalDist2 R R)) ^ m)
      (((derivW2 (R := R) : Module.End R (FormalDist2 R R)) ^ n) deltaDist) = 0 := by
  rw [derivW2_pow_deltaDist]
  exact mulZSubW_pow_mulDeltaDerivW_eq_zero _ h

/-- **Definition 4.4**: A 2-variable formal distribution `a(z, w)` is *local* if there exists
`N : ℕ` such that `(z - w)^N a(z, w) = 0`. -/
def IsLocal (a : FormalDist2 R V) : Prop :=
  ∃ N : ℕ, ((mulZSubW (R := R) : Module.End R (FormalDist2 R V)) ^ N) a = 0

theorem isLocal_iff (a : FormalDist2 R V) :
    IsLocal (R := R) a ↔
      ∃ N : ℕ, ((mulZSubW (R := R) : Module.End R (FormalDist2 R V)) ^ N) a = 0 :=
  Iff.rfl

/-- `j`-th coefficient distribution `c^j(w) = Res_z (z - w)^j a(z, w)`. -/
def nthCoeff (a : FormalDist2 R V) (j : ℕ) : FormalDist1 R V :=
  resZ2 (((mulZSubW (R := R) : Module.End R (FormalDist2 R V)) ^ j) a)

theorem nthCoeff_def (a : FormalDist2 R V) (j : ℕ) :
    nthCoeff (R := R) a j =
      resZ2 (((mulZSubW (R := R) : Module.End R (FormalDist2 R V)) ^ j) a) := rfl

theorem nthCoeff_apply (a : FormalDist2 R V) (j : ℕ) (n : ℤ) :
    nthCoeff (R := R) a j n =
      ∑ r ∈ Finset.range (j + 1),
        (((-1 : ℤ) ^ (j - r)) * (Nat.choose j r : ℤ)) • a ((r : ℤ), n + ((j - r : ℕ) : ℤ)) := by
  rw [nthCoeff_def, resZ2_apply, mulZSubW_pow_apply]
  simp

theorem nthCoeff_eq_zero_of_mulZSubW_pow_eq_zero {a : FormalDist2 R V} {N : ℕ}
    (hN : ((mulZSubW (R := R) : Module.End R (FormalDist2 R V)) ^ N) a = 0)
    {j : ℕ} (hj : N ≤ j) :
    nthCoeff (R := R) a j = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [nthCoeff_def, Nat.add_comm N k, pow_add, mul_apply_eq_comp, hN, map_zero, map_zero]

/-- Forward difference `(Δ f)(x) = f(x + 1) - f(x)` on `ℤ → V`. -/
private def fwdDiff (f : ℤ → V) : ℤ → V :=
  fun x ↦ f (x + 1) - f x

private theorem fwdDiff_iterate_eq (k : ℕ) (f : ℤ → V) (x : ℤ) :
    (fwdDiff^[k] f) x =
      ∑ r ∈ Finset.range (k + 1),
        (((-1 : ℤ) ^ (k - r)) * (Nat.choose k r : ℤ)) • f (x + (r : ℤ)) := by
  let a : FormalDist2 ℤ V := fun p ↦ f p.1
  have hpow : ∀ n : ℕ,
      ((mulZSubW (R := ℤ) : Module.End ℤ (FormalDist2 ℤ V)) ^ n) a =
        fun p ↦ (fwdDiff^[n] f) p.1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      ext ⟨m, y⟩
      simp [mulZSubW_apply, fwdDiff, Function.iterate_succ_apply']
  have h0 := congr_fun (hpow k) (x, 0)
  rw [mulZSubW_pow_apply] at h0
  simpa [a] using h0.symm

private theorem descFactorialZ_zero_succ (j : ℕ) : descFactorialZ 0 (j + 1) = 0 := by
  induction j with
  | zero => simp
  | succ j ih => rw [descFactorialZ_succ, ih, zero_mul]

private theorem inv_factorial_succ_smul [Algebra ℚ R] (j : ℕ) (v : V) :
    algebraMap ℚ R (Nat.factorial (j + 1) : ℚ)⁻¹ • (((j + 1 : ℕ) : ℤ) • v) =
      algebraMap ℚ R (Nat.factorial j : ℚ)⁻¹ • v := by
  have hq : ((Nat.factorial (j + 1) : ℚ)⁻¹) * ((j + 1 : ℕ) : ℚ) =
      (Nat.factorial j : ℚ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hj : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp
  have hz : (((j + 1 : ℕ) : ℤ) • v) = algebraMap ℚ R ((j + 1 : ℕ) : ℚ) • v := by
    rw [map_natCast, natCast_zsmul, Nat.cast_smul_eq_nsmul]
  rw [hz, ← mul_smul, ← map_mul, hq]

/-- Discrete Newton finite-difference interpolation on `ℤ`: if `Δ^N f = 0`, then
`f(m) = ∑_{j < N} (descFactorialZ m j / j!) • (Δ^j f)(0)`. -/
private theorem newton_interp_int [Algebra ℚ R] (f : ℤ → V) (N : ℕ)
    (hf : fwdDiff^[N] f = 0) (m : ℤ) :
    f m = ∑ j ∈ Finset.range N,
      algebraMap ℚ R (Nat.factorial j : ℚ)⁻¹ • (descFactorialZ m j • (fwdDiff^[j] f) 0) := by
  induction N generalizing f m with
  | zero =>
    have hm := congr_fun hf m
    simpa using hm
  | succ N ih =>
    let g : ℤ → V := fwdDiff f
    have hg : fwdDiff^[N] g = 0 := by
      rw [← Function.iterate_succ_apply fwdDiff N f]
      exact hf
    have ihg : ∀ x : ℤ, g x = ∑ j ∈ Finset.range N,
        algebraMap ℚ R (Nat.factorial j : ℚ)⁻¹ • (descFactorialZ x j • (fwdDiff^[j] g) 0) :=
      fun x ↦ ih g hg x
    refine Int.induction_on m ?_ ?_ ?_
    · rw [Finset.sum_range_succ']
      simp only [descFactorialZ_zero_succ, zero_smul, smul_zero, Finset.sum_const_zero, zero_add,
        descFactorialZ_zero, one_smul, Nat.factorial_zero, Nat.cast_one, inv_one, map_one,
        Function.iterate_zero, id_eq]
    · intro k hk
      have hstep : f ((k : ℤ) + 1) = f (k : ℤ) + g (k : ℤ) := by
        dsimp [g, fwdDiff]
        abel
      rw [hstep, hk, ihg (k : ℤ), Finset.sum_range_succ' _ N, Finset.sum_range_succ' _ N,
        add_right_comm]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hiter : (fwdDiff^[j] g) 0 = (fwdDiff^[j + 1] f) 0 :=
        congr_fun (Function.iterate_succ_apply fwdDiff j f).symm 0
      rw [hiter, descFactorialZ_shift (k : ℤ) j, add_smul, smul_add, mul_smul,
        inv_factorial_succ_smul, add_comm]
    · intro k hk
      have hstep : f (-(k : ℤ) - 1) = f (-(k : ℤ)) - g (-(k : ℤ) - 1) := by
        dsimp [g, fwdDiff]
        have h1 : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by ring
        rw [h1]
        abel
      rw [hstep, hk, ihg (-(k : ℤ) - 1), Finset.sum_range_succ' _ N, Finset.sum_range_succ' _ N,
        add_sub_right_comm]
      congr 1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hiter : (fwdDiff^[j] g) 0 = (fwdDiff^[j + 1] f) 0 :=
        congr_fun (Function.iterate_succ_apply fwdDiff j f).symm 0
      have hshift := descFactorialZ_shift (-(k : ℤ) - 1) j
      have h1 : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by ring
      rw [h1] at hshift
      rw [hiter, hshift, add_smul, smul_add, mul_smul, inv_factorial_succ_smul,
        add_sub_cancel_left]

/-- **Theorem 4.5 (`\label{decom}`, explicit bound)**: If `(z - w)^N a(z, w) = 0`, then
`a(z, w) = ∑_{j < N} (1 / j!) c^j(w) ∂_w^j δ(z, w)` where `c^j(w) = Res_z (z - w)^j a(z, w)`. -/
theorem kac_decomposition_of_mulZSubW_pow_eq_zero [Algebra ℚ R] {a : FormalDist2 R V} {N : ℕ}
    (hN : ((mulZSubW (R := R) : Module.End R (FormalDist2 R V)) ^ N) a = 0) :
    a = ∑ j ∈ Finset.range N,
      algebraMap ℚ R (Nat.factorial j : ℚ)⁻¹ •
        mulDeltaDerivW (R := R) (nthCoeff (R := R) a j) j := by
  ext ⟨m, n⟩
  let f : ℤ → V := fun x ↦ a (x, m + n - x)
  have hf : fwdDiff^[N] f = 0 := by
    ext x
    rw [fwdDiff_iterate_eq]
    have h0 := congr_fun hN (x, m + n - x - (N : ℤ))
    rw [mulZSubW_pow_apply] at h0
    have hsum : (∑ r ∈ Finset.range (N + 1),
        (((-1 : ℤ) ^ (N - r)) * (Nat.choose N r : ℤ)) • f (x + (r : ℤ))) =
        ∑ r ∈ Finset.range (N + 1),
          (((-1 : ℤ) ^ (N - r)) * (Nat.choose N r : ℤ)) •
            a (x + (r : ℤ), m + n - x - (N : ℤ) + ((N - r : ℕ) : ℤ)) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hcoord : m + n - (x + (r : ℤ)) = m + n - x - (N : ℤ) + ((N - r : ℕ) : ℤ) := by
        have hcast : ((N - r : ℕ) : ℤ) = (N : ℤ) - (r : ℤ) := Int.ofNat_sub hrN
        rw [hcast]
        ring
      dsimp [f]
      rw [hcoord]
    rw [hsum]
    exact h0
  have hinterp := newton_interp_int (R := R) f N hf m
  have hm : f m = a (m, n) := by
    dsimp [f]
    ring_nf
  rw [← hm, hinterp, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Pi.smul_apply, mulDeltaDerivW_apply, nthCoeff_apply, fwdDiff_iterate_eq]
  congr 2
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hcoord : (0 : ℤ) + (r : ℤ) = (r : ℤ) := zero_add _
  have hcoord2 : m + n - (r : ℤ) = m + n - (j : ℤ) + ((j - r : ℕ) : ℤ) := by
    have hcast : ((j - r : ℕ) : ℤ) = (j : ℤ) - (r : ℤ) := Int.ofNat_sub hrj
    rw [hcast]
    ring
  dsimp [f]
  rw [hcoord, hcoord2]

/-- **Theorem 4.5 (`\label{decom}`, Kac's decomposition theorem)**: Every local 2-variable formal
distribution `a(z, w)` decomposes as a finite sum `∑_{j < N} (1 / j!) c^j(w) ∂_w^j δ(z, w)`. -/
theorem kac_decomposition [Algebra ℚ R] {a : FormalDist2 R V} (ha : IsLocal (R := R) a) :
    ∃ N : ℕ, a = ∑ j ∈ Finset.range N,
      algebraMap ℚ R (Nat.factorial j : ℚ)⁻¹ •
        mulDeltaDerivW (R := R) (nthCoeff (R := R) a j) j := by
  obtain ⟨N, hN⟩ := ha
  exact ⟨N, kac_decomposition_of_mulZSubW_pow_eq_zero hN⟩

/-- **Theorem 4.5 (`\label{decom}`, converse)**: Any finite sum `∑_{j < N} c_j(w) ∂_w^j δ(z, w)` is
a local 2-variable formal distribution. -/
theorem isLocal_of_sum_mulDeltaDerivW (N : ℕ) (c : ℕ → FormalDist1 R V) :
    IsLocal (R := R) (∑ j ∈ Finset.range N, mulDeltaDerivW (R := R) (c j) j) := by
  refine ⟨N, ?_⟩
  rw [map_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  exact mulZSubW_pow_mulDeltaDerivW_eq_zero (c j) (Finset.mem_range.mp hj)

theorem mulZSubW_pow_mulDeltaDerivW_of_le (c : FormalDist1 R V) {k j : ℕ} (hkj : k ≤ j) :
    ((mulZSubW (R := R) : Module.End R (FormalDist2 R V)) ^ k) (mulDeltaDerivW (R := R) c j) =
      (Nat.descFactorial j k : ℤ) • mulDeltaDerivW (R := R) c (j - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkj' : k ≤ j := Nat.le_of_succ_le hkj
    rw [pow_succ', mul_apply_eq_comp, ih hkj', map_zsmul]
    have hsub : j - k = (j - (k + 1)) + 1 := by omega
    rw [hsub, mulZSubW_mulDeltaDerivW_succ, smul_smul, Nat.descFactorial_succ]
    have hnat : j - (k + 1) + 1 = j - k := by omega
    rw [hnat, ← Nat.cast_mul, Nat.mul_comm]

theorem nthCoeff_mulDeltaDerivW (c : FormalDist1 R V) (j k : ℕ) :
    nthCoeff (R := R) (mulDeltaDerivW (R := R) c j) k =
      if k = j then (Nat.factorial j : R) • c else 0 := by
  split_ifs with hkj
  · subst hkj
    rw [nthCoeff_def, mulZSubW_pow_mulDeltaDerivW_of_le c le_rfl, Nat.sub_self,
      Nat.descFactorial_self]
    ext n
    simp only [resZ2_apply, Pi.smul_apply, mulDeltaDerivW_apply, Nat.cast_zero, sub_zero,
      zero_add, descFactorialZ_zero, one_smul, Nat.cast_smul_eq_nsmul]
  · rcases lt_or_gt_of_ne hkj with hlt | hgt
    · rw [nthCoeff_def, mulZSubW_pow_mulDeltaDerivW_of_le c (Nat.le_of_lt hlt)]
      have hsub : j - k = (j - k - 1) + 1 := by omega
      ext n
      rw [resZ2_apply, Pi.smul_apply, mulDeltaDerivW_apply, hsub,
        descFactorialZ_zero_succ, zero_smul, smul_zero]
      rfl
    · exact nthCoeff_eq_zero_of_mulZSubW_pow_eq_zero
        (mulZSubW_pow_mulDeltaDerivW_eq_zero c (Nat.lt_succ_self j)) hgt

/-! ### 3. Formal Fourier Transform (`\eqref{fourier}`–`\eqref{fourier3}`) -/

/-- Formal Fourier transform `F^λ_{z, w} a(z, w) = ∑_{j ≥ 0} (λ^j / j!) Res_z (z - w)^j a(z, w)`
mapping `FormalDist2 R V` to formal power series `ℕ → FormalDist1 R V`. -/
noncomputable def fourierTransform [Algebra ℚ R] :
    FormalDist2 R V →ₗ[R] (ℕ → FormalDist1 R V) where
  toFun a j := algebraMap ℚ R (Nat.factorial j : ℚ)⁻¹ • nthCoeff (R := R) a j
  map_add' _ _ := funext fun j ↦ by
    simp [nthCoeff_def, smul_add]
  map_smul' r _ := funext fun j ↦ by
    simp only [nthCoeff_def, map_smul, RingHom.id_apply, Pi.smul_apply]
    rw [smul_comm]

@[simp]
theorem fourierTransform_apply [Algebra ℚ R] (a : FormalDist2 R V) (j : ℕ) :
    fourierTransform (R := R) a j =
      algebraMap ℚ R (Nat.factorial j : ℚ)⁻¹ • nthCoeff (R := R) a j := rfl

/-- Polynomial formal Fourier transform `F^λ_{z, w} a(z, w) ∈ (ℕ →₀ FormalDist1 R V)` for local
distributions `a(z, w)`. -/
noncomputable def fourierTransformPoly [Algebra ℚ R] (a : FormalDist2 R V) :
    ℕ →₀ FormalDist1 R V := by
  classical
  exact if ha : IsLocal (R := R) a then
    ∑ j ∈ Finset.range (Classical.choose ha),
      Finsupp.single j (fourierTransform (R := R) a j)
  else 0

theorem fourierTransformPoly_def [Algebra ℚ R] (a : FormalDist2 R V) :
    fourierTransformPoly (R := R) a =
      let := Classical.dec (IsLocal (R := R) a)
      if ha : IsLocal (R := R) a then
        ∑ j ∈ Finset.range (Classical.choose ha),
          Finsupp.single j (fourierTransform (R := R) a j)
      else 0 := by
  classical
  simp only [fourierTransformPoly]

@[simp]
theorem fourierTransformPoly_of_not_isLocal [Algebra ℚ R] {a : FormalDist2 R V}
    (ha : ¬IsLocal (R := R) a) :
    fourierTransformPoly (R := R) a = 0 := by
  classical
  simp [fourierTransformPoly, ha]

private theorem fourierTransform_sum_eq_of_le [Algebra ℚ R] (a : FormalDist2 R V) {N₁ N₂ : ℕ}
    (h1 : ∀ j : ℕ, N₁ ≤ j → nthCoeff (R := R) a j = 0) (hle : N₁ ≤ N₂) :
    (∑ j ∈ Finset.range N₁, Finsupp.single j (fourierTransform (R := R) a j)) =
      ∑ j ∈ Finset.range N₂, Finsupp.single j (fourierTransform (R := R) a j) := by
  refine Finset.sum_subset (Finset.range_mono hle) fun j _ hj ↦ ?_
  have hge : N₁ ≤ j := Nat.not_lt.mp (by simpa [Finset.mem_range] using hj)
  simp [h1 j hge]

private lemma finsupp_sum_apply_at {α M : Type*} [AddCommMonoid M]
    (s : Finset ℕ) (g : ℕ → α →₀ M) (x : α) :
    (∑ r ∈ s, g r) x = ∑ r ∈ s, g r x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ _ => simp

theorem fourierTransformPoly_eq_sum [Algebra ℚ R] {a : FormalDist2 R V} {N : ℕ}
    (hN : ((mulZSubW (R := R) : Module.End R (FormalDist2 R V)) ^ N) a = 0) :
    fourierTransformPoly (R := R) a =
      ∑ j ∈ Finset.range N, Finsupp.single j (fourierTransform (R := R) a j) := by
  have ha : IsLocal (R := R) a := ⟨N, hN⟩
  classical
  simp only [fourierTransformPoly, ha, ↓reduceDIte]
  have h1 : ∀ j : ℕ, Classical.choose ha ≤ j → nthCoeff (R := R) a j = 0 :=
    fun j hj ↦ nthCoeff_eq_zero_of_mulZSubW_pow_eq_zero (Classical.choose_spec ha) hj
  have h2 : ∀ j : ℕ, N ≤ j → nthCoeff (R := R) a j = 0 :=
    fun j hj ↦ nthCoeff_eq_zero_of_mulZSubW_pow_eq_zero hN hj
  rcases le_total (Classical.choose ha) N with hle | hle
  · exact fourierTransform_sum_eq_of_le a h1 hle
  · exact (fourierTransform_sum_eq_of_le a h2 hle).symm

theorem fourierTransformPoly_apply [Algebra ℚ R] {a : FormalDist2 R V} (ha : IsLocal (R := R) a)
    (j : ℕ) :
    fourierTransformPoly (R := R) a j = fourierTransform (R := R) a j := by
  obtain ⟨N₀, hN₀⟩ := ha
  let N := max N₀ (j + 1)
  have hN : ((mulZSubW (R := R) : Module.End R (FormalDist2 R V)) ^ N) a = 0 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_max_left N₀ (j + 1))
    rw [show N = N₀ + k from hk, Nat.add_comm N₀ k, pow_add, mul_apply_eq_comp, hN₀, map_zero]
  rw [fourierTransformPoly_eq_sum hN, finsupp_sum_apply_at]
  have hjN : j ∈ Finset.range N :=
    Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right N₀ (j + 1)))
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · intro hnot
    exact absurd hjN hnot

theorem isLocal_zero : IsLocal (R := R) (0 : FormalDist2 R V) :=
  ⟨0, by simp⟩

theorem isLocal_add {a b : FormalDist2 R V} (ha : IsLocal (R := R) a) (hb : IsLocal (R := R) b) :
    IsLocal (R := R) (a + b) := by
  obtain ⟨Na, hNa⟩ := ha
  obtain ⟨Nb, hNb⟩ := hb
  refine ⟨max Na Nb, ?_⟩
  obtain ⟨ka, hka⟩ := Nat.exists_eq_add_of_le (le_max_left Na Nb)
  obtain ⟨kb, hkb⟩ := Nat.exists_eq_add_of_le (le_max_right Na Nb)
  rw [map_add]
  have h1 : ((mulZSubW (R := R) : Module.End R (FormalDist2 R V)) ^ max Na Nb) a = 0 := by
    rw [hka, Nat.add_comm Na ka, pow_add, mul_apply_eq_comp, hNa, map_zero]
  have h2 : ((mulZSubW (R := R) : Module.End R (FormalDist2 R V)) ^ max Na Nb) b = 0 := by
    rw [hkb, Nat.add_comm Nb kb, pow_add, mul_apply_eq_comp, hNb, map_zero]
  rw [h1, h2, add_zero]

theorem isLocal_smul (r : R) {a : FormalDist2 R V} (ha : IsLocal (R := R) a) :
    IsLocal (R := R) (r • a) := by
  obtain ⟨N, hN⟩ := ha
  exact ⟨N, by rw [map_smul, hN, smul_zero]⟩

theorem isLocal_neg {a : FormalDist2 R V} (ha : IsLocal (R := R) a) :
    IsLocal (R := R) (-a) := by
  obtain ⟨N, hN⟩ := ha
  exact ⟨N, by rw [map_neg, hN, neg_zero]⟩

theorem fourierTransformPoly_zero [Algebra ℚ R] :
    fourierTransformPoly (R := R) (0 : FormalDist2 R V) = 0 := by
  rw [fourierTransformPoly_eq_sum (N := 0) (by simp)]
  simp

theorem fourierTransformPoly_add [Algebra ℚ R] {a b : FormalDist2 R V}
    (ha : IsLocal (R := R) a) (hb : IsLocal (R := R) b) :
    fourierTransformPoly (R := R) (a + b) =
      fourierTransformPoly (R := R) a + fourierTransformPoly (R := R) b := by
  ext j
  rw [Finsupp.add_apply, fourierTransformPoly_apply (isLocal_add ha hb),
    fourierTransformPoly_apply ha, fourierTransformPoly_apply hb, map_add, Pi.add_apply]

theorem fourierTransformPoly_smul [Algebra ℚ R] (r : R) {a : FormalDist2 R V}
    (ha : IsLocal (R := R) a) :
    fourierTransformPoly (R := R) (r • a) = r • fourierTransformPoly (R := R) a := by
  ext j
  rw [Finsupp.smul_apply, fourierTransformPoly_apply (isLocal_smul r ha),
    fourierTransformPoly_apply ha, map_smul, Pi.smul_apply]

theorem fourierTransformPoly_neg [Algebra ℚ R] {a : FormalDist2 R V} (ha : IsLocal (R := R) a) :
    fourierTransformPoly (R := R) (-a) = -fourierTransformPoly (R := R) a := by
  ext j
  rw [Finsupp.neg_apply, fourierTransformPoly_apply (isLocal_neg ha),
    fourierTransformPoly_apply ha, map_neg, Pi.neg_apply]

theorem fourierTransformPoly_mulDeltaDerivW [Algebra ℚ R] (c : FormalDist1 R V) (j : ℕ) :
    fourierTransformPoly (R := R) (mulDeltaDerivW (R := R) c j) = Finsupp.single j c := by
  have hloc : IsLocal (R := R) (mulDeltaDerivW (R := R) c j) :=
    ⟨j + 1, mulZSubW_pow_mulDeltaDerivW_eq_zero c (Nat.lt_succ_self j)⟩
  ext k n
  rw [fourierTransformPoly_apply hloc, fourierTransform_apply, nthCoeff_mulDeltaDerivW]
  split_ifs with hkj
  · subst hkj
    have hq : ((Nat.factorial k : ℚ)⁻¹) * (Nat.factorial k : ℚ) = 1 := by
      have hk : (Nat.factorial k : ℚ) ≠ 0 := by positivity
      field_simp
    have hcast : (Nat.factorial k : R) • c =
        algebraMap ℚ R (Nat.factorial k : ℚ) • c := by
      simp
    rw [hcast, ← mul_smul, ← map_mul, hq, map_one, one_smul, Finsupp.single_eq_same]
  · simp [Ne.symm hkj]

private theorem mulZSubW_derivZ2 (a : FormalDist2 R V) :
    mulZSubW (R := R) (derivZ2 (R := R) a) = derivZ2 (R := R) (mulZSubW (R := R) a) - a := by
  ext ⟨m, n⟩
  simp only [mulZSubW_apply, derivZ2_apply, Pi.sub_apply]
  have h1 : (-(m + 1) : ℤ) • a (m + 1 - 1, n) = (-m : ℤ) • a (m, n) - a (m, n) := by
    have hm : m + 1 - 1 = m := by ring
    have hneg : -(m + 1) = -m - 1 := by ring
    rw [hm, hneg, sub_smul, one_smul]
  rw [h1, smul_sub]
  abel_nf

private theorem mulZSubW_pow_derivZ2 (j : ℕ) (a : FormalDist2 R V) :
    ((mulZSubW (R := R) : Module.End R (FormalDist2 R V)) ^ j) (derivZ2 (R := R) a) =
      derivZ2 (R := R) (((mulZSubW (R := R) : Module.End R (FormalDist2 R V)) ^ j) a) -
        (j : ℤ) • (((mulZSubW (R := R) : Module.End R (FormalDist2 R V)) ^ (j - 1)) a) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_sub, map_zsmul, mulZSubW_derivZ2]
    rcases j with _ | j
    · simp
    · simp only [Nat.add_sub_cancel]
      rw [mul_apply_eq_comp, ← mul_apply_eq_comp (mulZSubW (R := R)), ← pow_succ',
        ← mul_apply_eq_comp (mulZSubW (R := R)), ← pow_succ']
      have hcast : ((j + 2 : ℕ) : ℤ) = ((j + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
      rw [hcast, add_smul, one_smul]
      abel

/-- First part of `\eqref{fourier3}`: `F^λ_{z, w}(∂_z a) = -λ F^λ_{z, w}(a)`. -/
theorem fourierTransform_derivZ2_zero [Algebra ℚ R] (a : FormalDist2 R V) :
    fourierTransform (R := R) (derivZ2 (R := R) a) 0 = 0 := by
  ext n
  simp [nthCoeff_def]

theorem fourierTransform_derivZ2_succ [Algebra ℚ R] (a : FormalDist2 R V) (j : ℕ) :
    fourierTransform (R := R) (derivZ2 (R := R) a) (j + 1) =
      -fourierTransform (R := R) a j := by
  have hcoeff : nthCoeff (R := R) (derivZ2 (R := R) a) (j + 1) =
      -(((j + 1 : ℕ) : ℤ) • nthCoeff (R := R) a j) := by
    rw [nthCoeff_def, mulZSubW_pow_derivZ2]
    ext n
    simp [nthCoeff_def]
  rw [fourierTransform_apply, hcoeff, smul_neg, inv_factorial_succ_smul]
  rfl

theorem isLocal_derivZ2 {a : FormalDist2 R V} (ha : IsLocal (R := R) a) :
    IsLocal (R := R) (derivZ2 (R := R) a) := by
  obtain ⟨N, hN⟩ := ha
  refine ⟨N + 1, ?_⟩
  rw [mulZSubW_pow_derivZ2, Nat.add_sub_cancel, pow_succ', mul_apply_eq_comp, hN, map_zero,
    map_zero, smul_zero, sub_zero]

theorem fourierTransformPoly_derivZ2 [Algebra ℚ R] {a : FormalDist2 R V} (ha : IsLocal (R := R) a) :
    fourierTransformPoly (R := R) (derivZ2 (R := R) a) =
      -mulLambda (R := R) (fourierTransformPoly (R := R) a) := by
  ext j
  rw [Finsupp.neg_apply, fourierTransformPoly_apply (isLocal_derivZ2 ha)]
  cases j with
  | zero =>
    rw [fourierTransform_derivZ2_zero, mulLambda_apply_zero, neg_zero]
  | succ j =>
    rw [fourierTransform_derivZ2_succ, mulLambda_apply_succ, fourierTransformPoly_apply ha]

private theorem mulZSubW_derivW2 (a : FormalDist2 R V) :
    mulZSubW (R := R) (derivW2 (R := R) a) = derivW2 (R := R) (mulZSubW (R := R) a) + a := by
  ext ⟨m, n⟩
  simp only [mulZSubW_apply, derivW2_apply, Pi.add_apply]
  have h1 : (-(n + 1) : ℤ) • a (m, n + 1 - 1) = (-n : ℤ) • a (m, n) - a (m, n) := by
    have hn : n + 1 - 1 = n := by ring
    have hneg : -(n + 1) = -n - 1 := by ring
    rw [hn, hneg, sub_smul, one_smul]
  rw [h1, smul_sub]
  abel_nf

private theorem mulZSubW_pow_derivW2 (j : ℕ) (a : FormalDist2 R V) :
    ((mulZSubW (R := R) : Module.End R (FormalDist2 R V)) ^ j) (derivW2 (R := R) a) =
      derivW2 (R := R) (((mulZSubW (R := R) : Module.End R (FormalDist2 R V)) ^ j) a) +
        (j : ℤ) • (((mulZSubW (R := R) : Module.End R (FormalDist2 R V)) ^ (j - 1)) a) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_add, map_zsmul, mulZSubW_derivW2]
    rcases j with _ | j
    · simp
    · simp only [Nat.add_sub_cancel]
      rw [mul_apply_eq_comp, ← mul_apply_eq_comp (mulZSubW (R := R)), ← pow_succ',
        ← mul_apply_eq_comp (mulZSubW (R := R)), ← pow_succ']
      have hcast : ((j + 2 : ℕ) : ℤ) = ((j + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
      rw [hcast, add_smul, one_smul]
      abel

private theorem resZ2_derivW2 (b : FormalDist2 R V) :
    resZ2 (R := R) (derivW2 (R := R) b) = deriv1 (R := R) (resZ2 (R := R) b) := by
  ext n
  rfl

/-- Second part of `\eqref{fourier3}`: `F^λ_{z, w}(∂_w a) = (∂_w + λ) F^λ_{z, w}(a)`. -/
theorem fourierTransform_derivW2_zero [Algebra ℚ R] (a : FormalDist2 R V) :
    fourierTransform (R := R) (derivW2 (R := R) a) 0 =
      deriv1 (R := R) (fourierTransform (R := R) a 0) := by
  simp [nthCoeff_def, resZ2_derivW2]

theorem fourierTransform_derivW2_succ [Algebra ℚ R] (a : FormalDist2 R V) (j : ℕ) :
    fourierTransform (R := R) (derivW2 (R := R) a) (j + 1) =
      deriv1 (R := R) (fourierTransform (R := R) a (j + 1)) +
        fourierTransform (R := R) a j := by
  have hcoeff : nthCoeff (R := R) (derivW2 (R := R) a) (j + 1) =
      deriv1 (R := R) (nthCoeff (R := R) a (j + 1)) +
        (((j + 1 : ℕ) : ℤ) • nthCoeff (R := R) a j) := by
    rw [nthCoeff_def, mulZSubW_pow_derivW2, map_add, resZ2_derivW2, map_zsmul]
    simp [nthCoeff_def]
  simp only [fourierTransform_apply, hcoeff, smul_add, map_smul, inv_factorial_succ_smul]

theorem isLocal_derivW2 {a : FormalDist2 R V} (ha : IsLocal (R := R) a) :
    IsLocal (R := R) (derivW2 (R := R) a) := by
  obtain ⟨N, hN⟩ := ha
  refine ⟨N + 1, ?_⟩
  rw [mulZSubW_pow_derivW2, Nat.add_sub_cancel, pow_succ', mul_apply_eq_comp, hN, map_zero,
    map_zero, smul_zero, add_zero]

theorem fourierTransformPoly_derivW2 [Algebra ℚ R] {a : FormalDist2 R V} (ha : IsLocal (R := R) a) :
    fourierTransformPoly (R := R) (derivW2 (R := R) a) =
      lambdaAddPartial (deriv1 (R := R)) (fourierTransformPoly (R := R) a) := by
  ext j
  rw [lambdaAddPartial_apply, Finsupp.add_apply, mapCoeff_apply,
    fourierTransformPoly_apply (isLocal_derivW2 ha), fourierTransformPoly_apply ha]
  cases j with
  | zero =>
    rw [fourierTransform_derivW2_zero, mulLambda_apply_zero, zero_add]
  | succ j =>
    rw [fourierTransform_derivW2_succ, mulLambda_apply_succ, fourierTransformPoly_apply ha,
      add_comm]

private theorem mulZSubW_swap2 (a : FormalDist2 R V) :
    mulZSubW (R := R) (swap2 (R := R) a) = -swap2 (R := R) (mulZSubW (R := R) a) := by
  ext ⟨m, n⟩
  simp only [mulZSubW_apply, swap2_apply, Pi.neg_apply]
  abel

private theorem mulZSubW_pow_swap2 (k : ℕ) (a : FormalDist2 R V) :
    ((mulZSubW (R := R) : Module.End R (FormalDist2 R V)) ^ k) (swap2 (R := R) a) =
      ((-1 : ℤ) ^ k) • swap2 (R := R)
        (((mulZSubW (R := R) : Module.End R (FormalDist2 R V)) ^ k) a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_zsmul, mulZSubW_swap2, smul_neg,
      pow_succ', neg_one_mul, neg_smul]
    rfl

theorem isLocal_swap2 {a : FormalDist2 R V} (ha : IsLocal (R := R) a) :
    IsLocal (R := R) (swap2 (R := R) a) := by
  obtain ⟨N, hN⟩ := ha
  refine ⟨N, ?_⟩
  rw [mulZSubW_pow_swap2, hN, map_zero, smul_zero]

private theorem descFactorialZ_succ_left (n : ℤ) (r : ℕ) :
    descFactorialZ n (r + 1) = n * descFactorialZ (n - 1) r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [descFactorialZ_succ, ih, descFactorialZ_succ]
    have hsub : n - ((r + 1 : ℕ) : ℤ) = n - 1 - (r : ℤ) := by push_cast; ring
    rw [hsub, mul_assoc]

private theorem deriv1_pow_apply (r : ℕ) (c : FormalDist1 R V) (n : ℤ) :
    ((deriv1 (R := R) : Module.End R (FormalDist1 R V)) ^ r) c n =
      (((-1 : ℤ) ^ r) * descFactorialZ n r) • c (n - (r : ℤ)) := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, deriv1_apply, ih (n - 1), smul_smul, pow_succ',
      descFactorialZ_succ_left]
    congr 1
    · ring
    · push_cast
      ring_nf

private lemma end_mul_natCast_apply {M : Type*} [AddCommGroup M] [Module R M]
    (f : Module.End R M) (c : ℕ) (x : M) :
    (f * (c : Module.End R M)) x = c • f x := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.cast_succ, mul_add, mul_one, LinearMap.add_apply, ih, succ_nsmul]

private theorem lambdaAddPartial_pow_single_zero (j : ℕ) (c : FormalDist1 R V) :
    ((lambdaAddPartial (deriv1 (R := R))) ^ j) (Finsupp.single 0 c) =
      ∑ k ∈ Finset.range (j + 1),
        (Nat.choose j k : R) •
          Finsupp.single k (((deriv1 (R := R) : Module.End R (FormalDist1 R V)) ^ (j - k)) c) := by
  have hcomm := mulLambda_comm_mapCoeff (R := R) (M := FormalDist1 R V) (deriv1 (R := R))
  rw [lambdaAddPartial_def, hcomm.add_pow, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [end_mul_natCast_apply, mul_apply_eq_comp, mapCoeff_pow_single, mulLambda_pow_single,
    zero_add, Nat.cast_smul_eq_nsmul]

private theorem fourierTransformPoly_sum [Algebra ℚ R] (m : ℕ) (f : ℕ → FormalDist2 R V)
    (hf : ∀ j : ℕ, IsLocal (R := R) (f j)) :
    fourierTransformPoly (R := R) (∑ j ∈ Finset.range m, f j) =
      ∑ j ∈ Finset.range m, fourierTransformPoly (R := R) (f j) := by
  have hloc : ∀ k : ℕ, IsLocal (R := R) (∑ j ∈ Finset.range k, f j) := by
    intro k
    induction k with
    | zero => simpa using isLocal_zero
    | succ k ihk =>
      rw [Finset.sum_range_succ]
      exact isLocal_add ihk (hf k)
  induction m with
  | zero => simp [fourierTransformPoly_zero]
  | succ m ihm =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, fourierTransformPoly_add (hloc m) (hf m), ihm]

/-- Third part of `\eqref{fourier3}`: for local `a(z, w)`,
`F^λ_{z, w}(a(w, z)) = F^μ_{z, w}(a(z, w))|_{μ = -λ - ∂_w}`. -/
theorem fourierTransform_swap2 [Algebra ℚ R] {a : FormalDist2 R V} (ha : IsLocal (R := R) a) :
    fourierTransformPoly (R := R) (swap2 (R := R) a) =
      negLambdaSubPartial (deriv1 (R := R)) (fourierTransformPoly (R := R) a) := by
  obtain ⟨N, hN⟩ := ha
  have hdecom := kac_decomposition_of_mulZSubW_pow_eq_zero (R := R) hN
  have hterm : ∀ c : FormalDist1 R V, ∀ j : ℕ,
      fourierTransformPoly (R := R) (swap2 (R := R) (mulDeltaDerivW (R := R) c j)) =
        negLambdaSubPartial (deriv1 (R := R))
          (fourierTransformPoly (R := R) (mulDeltaDerivW (R := R) c j)) := by
    intro c j
    rw [fourierTransformPoly_mulDeltaDerivW, negLambdaSubPartial_single,
      lambdaAddPartial_pow_single_zero, Finset.smul_sum]
    have hloc : IsLocal (R := R) (swap2 (R := R) (mulDeltaDerivW (R := R) c j)) :=
      isLocal_swap2 ⟨j + 1, mulZSubW_pow_mulDeltaDerivW_eq_zero c (Nat.lt_succ_self j)⟩
    ext k n
    rw [fourierTransformPoly_apply hloc, fourierTransform_apply, finsupp_sum_apply_at,
      Finset.sum_apply]
    rw [nthCoeff_def, mulZSubW_pow_swap2]
    by_cases hkj : k ≤ j
    · rw [mulZSubW_pow_mulDeltaDerivW_of_le c hkj, Finset.sum_eq_single k]
      · simp only [Finsupp.smul_apply, Finsupp.single_eq_same, resZ2_apply, Pi.smul_apply,
          swap2_apply, mulDeltaDerivW_apply]
        rw [deriv1_pow_apply, smul_smul, smul_smul, add_zero, smul_smul]
        have hsign : (((-1 : R) ^ j) * (Nat.choose j k : R)) * ((-1 : ℤ) ^ (j - k)) =
            algebraMap ℚ R (Nat.factorial k : ℚ)⁻¹ *
              (((-1 : ℤ) ^ k) * (Nat.descFactorial j k : ℤ)) := by
          have hchoose_q : (Nat.choose j k : ℚ) =
              ((Nat.factorial k : ℚ)⁻¹) * (Nat.descFactorial j k : ℚ) := by
            rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
            have hk : (Nat.factorial k : ℚ) ≠ 0 := by positivity
            field_simp
          have hchoose_r : (Nat.choose j k : R) =
              algebraMap ℚ R (Nat.factorial k : ℚ)⁻¹ * (Nat.descFactorial j k : ℤ) := by
            have := congr_arg (algebraMap ℚ R) hchoose_q
            simpa [map_mul] using this
          have hpow_z : ((-1 : ℤ) ^ j) * ((-1 : ℤ) ^ (j - k)) = (-1 : ℤ) ^ k := by
            have hj : j = k + (j - k) := (Nat.add_sub_of_le hkj).symm
            conv_lhs => congr; rw [hj]
            rw [pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
            norm_num
          have hpow_r : ((-1 : R) ^ j) * ((-1 : ℤ) ^ (j - k)) = ((-1 : ℤ) ^ k : R) := by
            have := congr_arg (Int.cast : ℤ → R) hpow_z
            simpa using this
          calc
            (((-1 : R) ^ j) * (Nat.choose j k : R)) * ((-1 : ℤ) ^ (j - k)) =
              (((-1 : R) ^ j) * ((-1 : ℤ) ^ (j - k))) * (Nat.choose j k : R) := by ring
            _ = ((-1 : ℤ) ^ k : R) *
                  (algebraMap ℚ R (Nat.factorial k : ℚ)⁻¹ * (Nat.descFactorial j k : ℤ)) := by
                rw [hpow_r, hchoose_r]
            _ = algebraMap ℚ R (Nat.factorial k : ℚ)⁻¹ *
                  (((-1 : ℤ) ^ k) * (Nat.descFactorial j k : ℤ)) := by ring
        rw [mul_smul (((-1 : ℤ) ^ k) * (Nat.descFactorial j k : ℤ)),
          ← Int.cast_smul_eq_zsmul R (((-1 : ℤ) ^ k) * (Nat.descFactorial j k : ℤ)),
          ← mul_smul]
        conv_rhs =>
          rw [mul_smul ((-1 : ℤ) ^ (j - k)),
            ← Int.cast_smul_eq_zsmul R ((-1 : ℤ) ^ (j - k)), ← mul_smul]
        congr 1
        simpa using hsign.symm
      · intro i _ hik
        simp [hik]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkj)) hnot
    · have hgt : j < k := Nat.lt_of_not_ge hkj
      rw [mulZSubW_pow_mulDeltaDerivW_eq_zero c hgt, map_zero, smul_zero, map_zero, smul_zero,
        eq_comm]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hik : i ≠ k := by
        have hij := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        omega
      simp [hik]
  conv_lhs => rw [hdecom, map_sum]
  conv_rhs => rw [hdecom]
  rw [fourierTransformPoly_sum N _ (fun j ↦ isLocal_swap2 (isLocal_smul _
        ⟨j + 1, mulZSubW_pow_mulDeltaDerivW_eq_zero _ (Nat.lt_succ_self j)⟩)),
    fourierTransformPoly_sum N _ (fun j ↦ isLocal_smul _
        ⟨j + 1, mulZSubW_pow_mulDeltaDerivW_eq_zero _ (Nat.lt_succ_self j)⟩),
    map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hlocj : IsLocal (R := R) (mulDeltaDerivW (R := R) (nthCoeff (R := R) a j) j) :=
    ⟨j + 1, mulZSubW_pow_mulDeltaDerivW_eq_zero _ (Nat.lt_succ_self j)⟩
  rw [map_smul, fourierTransformPoly_smul _ (isLocal_swap2 hlocj),
    fourierTransformPoly_smul _ hlocj, map_smul, hterm]

/-- Partial formal Fourier transform `F^μ_{x, w}` in the last two variables `(x, w)` of a
3-variable formal distribution `A(z, x, w)`. -/
noncomputable def fourierTransformX [Algebra ℚ R] :
    FormalDist3 R V →ₗ[R] (ℕ → FormalDist2 R V) where
  toFun A j p := fourierTransform (R := R) (fun q ↦ A (p.1, q.1, q.2)) j p.2
  map_add' A B := funext fun j ↦ funext fun p ↦ by
    have h : (fun q : ℤ × ℤ ↦ (A + B) (p.1, q.1, q.2)) =
        (fun q ↦ A (p.1, q.1, q.2)) + (fun q ↦ B (p.1, q.1, q.2)) := rfl
    rw [h, map_add, Pi.add_apply, Pi.add_apply]
    rfl
  map_smul' r A := funext fun j ↦ funext fun p ↦ by
    have h : (fun q : ℤ × ℤ ↦ (r • A) (p.1, q.1, q.2)) =
        r • (fun q ↦ A (p.1, q.1, q.2)) := rfl
    rw [h, map_smul, Pi.smul_apply, Pi.smul_apply]
    rfl

@[simp]
theorem fourierTransformX_apply [Algebra ℚ R] (A : FormalDist3 R V) (j : ℕ) (m n : ℤ) :
    fourierTransformX (R := R) A j (m, n) =
      fourierTransform (R := R) (fun q ↦ A (m, q.1, q.2)) j n := rfl

/-- Partial formal Fourier transform `F^λ_{z, x}` in the first two variables `(z, x)` of a
3-variable formal distribution `A(z, x, w)`. -/
noncomputable def fourierTransformZ [Algebra ℚ R] :
    FormalDist3 R V →ₗ[R] (ℕ → FormalDist2 R V) where
  toFun A i p := fourierTransform (R := R) (fun q ↦ A (q.1, q.2, p.2)) i p.1
  map_add' A B := funext fun i ↦ funext fun p ↦ by
    have h : (fun q : ℤ × ℤ ↦ (A + B) (q.1, q.2, p.2)) =
        (fun q ↦ A (q.1, q.2, p.2)) + (fun q ↦ B (q.1, q.2, p.2)) := rfl
    rw [h, map_add, Pi.add_apply, Pi.add_apply]
    rfl
  map_smul' r A := funext fun i ↦ funext fun p ↦ by
    have h : (fun q : ℤ × ℤ ↦ (r • A) (q.1, q.2, p.2)) =
        r • (fun q ↦ A (q.1, q.2, p.2)) := rfl
    rw [h, map_smul, Pi.smul_apply, Pi.smul_apply]
    rfl

@[simp]
theorem fourierTransformZ_apply [Algebra ℚ R] (A : FormalDist3 R V) (i : ℕ) (x w : ℤ) :
    fourierTransformZ (R := R) A i (x, w) =
      fourierTransform (R := R) (fun q ↦ A (q.1, q.2, w)) i x := rfl

private def mulZSubW_zx : FormalDist3 R V →ₗ[R] FormalDist3 R V where
  toFun A p := A (p.1 + 1, p.2.1, p.2.2) - A (p.1, p.2.1 + 1, p.2.2)
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply]; abel
  map_smul' _ _ := funext fun _ ↦ by simp only [Pi.smul_apply, RingHom.id_apply, smul_sub]

private theorem fourierTransform_succ [Algebra ℚ R] (B : FormalDist2 R V) (i : ℕ) :
    fourierTransform (R := R) B (i + 1) =
      algebraMap ℚ R ((i + 1 : ℕ) : ℚ)⁻¹ •
        fourierTransform (R := R) (mulZSubW (R := R) B) i := by
  have hnth : nthCoeff (R := R) (mulZSubW (R := R) B) i = nthCoeff (R := R) B (i + 1) := by
    rw [nthCoeff_def, nthCoeff_def, ← mul_apply_eq_comp, ← pow_succ]
  rw [fourierTransform_apply, fourierTransform_apply, hnth, smul_smul, ← map_mul]
  congr 2
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm]

private theorem mulZSubW_fourierTransformX [Algebra ℚ R] (A : FormalDist3 R V) (j : ℕ) :
    mulZSubW (R := R) (fourierTransformX (R := R) A j) =
      fourierTransformX (R := R) (mulZSubW_zx (R := R) A) j +
        ((j + 1 : ℕ) : R) • fourierTransformX (R := R) A (j + 1) := by
  ext ⟨m, n⟩
  simp only [mulZSubW_apply, fourierTransformX_apply, Pi.add_apply, Pi.smul_apply]
  have h3 := congr_fun (fourierTransform_succ (R := R) (fun q : ℤ × ℤ ↦ A (m, q.1, q.2)) j) n
  have hcancel : ((j + 1 : ℕ) : R) •
      (algebraMap ℚ R ((j + 1 : ℕ) : ℚ)⁻¹ •
        fourierTransform (R := R) (mulZSubW (R := R) (fun q : ℤ × ℤ ↦ A (m, q.1, q.2))) j n) =
      fourierTransform (R := R) (mulZSubW (R := R) (fun q : ℤ × ℤ ↦ A (m, q.1, q.2))) j n := by
    have hq : ((j + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ)⁻¹ = 1 := by
      have hj : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp
    have hcast : ((j + 1 : ℕ) : R) = algebraMap ℚ R ((j + 1 : ℕ) : ℚ) := by simp
    rw [hcast, smul_smul, ← map_mul, hq, map_one, one_smul]
  rw [h3, Pi.smul_apply, hcancel]
  simp only [fourierTransform_apply, nthCoeff_apply, Pi.smul_apply, smul_sum,
    mulZSubW_zx, LinearMap.coe_mk, AddHom.coe_mk, mulZSubW_apply]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcoord : n + 1 + ((j - r : ℕ) : ℤ) = n + ((j - r : ℕ) : ℤ) + 1 := by ring
  have hvec : A (m + 1, (r : ℤ), n + ((j - r : ℕ) : ℤ)) -
      A (m, (r : ℤ), n + ((j - r : ℕ) : ℤ) + 1) =
      (A (m + 1, (r : ℤ), n + ((j - r : ℕ) : ℤ)) -
        A (m, (r : ℤ) + 1, n + ((j - r : ℕ) : ℤ))) +
      (A (m, (r : ℤ) + 1, n + ((j - r : ℕ) : ℤ)) -
        A (m, (r : ℤ), n + ((j - r : ℕ) : ℤ) + 1)) :=
    (sub_add_sub_cancel _ _ _).symm
  rw [hcoord, ← smul_sub, ← smul_sub, hvec, smul_add, smul_add]

private theorem fourierTransformZ_mulZSubW_zx [Algebra ℚ R] (A : FormalDist3 R V) (k : ℕ) :
    fourierTransformZ (R := R) (mulZSubW_zx (R := R) A) k =
      ((k + 1 : ℕ) : R) • fourierTransformZ (R := R) A (k + 1) := by
  ext ⟨x, w⟩
  have h1 := congr_fun (fourierTransform_succ (R := R) (fun q : ℤ × ℤ ↦ A (q.1, q.2, w)) k) x
  have hq : ((k + 1 : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ)⁻¹ = 1 := by
    have hk : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp
  have hcast : ((k + 1 : ℕ) : R) = algebraMap ℚ R ((k + 1 : ℕ) : ℚ) := by simp
  simp only [fourierTransformZ_apply, Pi.smul_apply]
  rw [h1, Pi.smul_apply, hcast, smul_smul, ← map_mul, hq, map_one, one_smul]
  rfl

/-- Composition identity `F^λ_{z, w} F^μ_{x, w} = F^{λ + μ}_{x, w} F^λ_{z, x}`
(`\eqref{222}`–`738`). -/
theorem fourierTransform_comp [Algebra ℚ R] (A : FormalDist3 R V) (i j : ℕ) :
    fourierTransform (R := R) (fourierTransformX (R := R) A j) i =
      ∑ d ∈ Finset.range (i + 1),
        (Nat.choose (j + d) j : R) •
          fourierTransform (R := R) (fourierTransformZ (R := R) A (i - d)) (j + d) := by
  induction i generalizing A j with
  | zero =>
    ext n
    have h0 : (fun q : ℤ × ℤ ↦ A (0, q.1, q.2)) = fourierTransformZ (R := R) A 0 := by
      ext ⟨x, w⟩
      simp [fourierTransformZ_apply, fourierTransform_apply, nthCoeff_def]
    simp [fourierTransform_apply, fourierTransformX_apply, nthCoeff_def, h0]
  | succ i ih =>
    rw [fourierTransform_succ, mulZSubW_fourierTransformX, map_add, map_smul,
      Pi.add_apply, Pi.smul_apply,
      ih (A := mulZSubW_zx (R := R) A) (j := j), ih (A := A) (j := j + 1), Finset.smul_sum]
    have hterm1 : (∑ d ∈ Finset.range (i + 1),
        (Nat.choose (j + d) j : R) •
          fourierTransform (R := R) (fourierTransformZ (R := R) (mulZSubW_zx (R := R) A) (i - d))
            (j + d)) =
        ∑ d ∈ Finset.range (i + 1),
          ((Nat.choose (j + d) j * (i - d + 1) : ℕ) : R) •
            fourierTransform (R := R) (fourierTransformZ (R := R) A (i + 1 - d)) (j + d) := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hdi : d ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have hsub : i - d + 1 = i + 1 - d := by omega
      rw [fourierTransformZ_mulZSubW_zx, map_smul, Pi.smul_apply, smul_smul, hsub, Nat.cast_mul,
        mul_comm]
    have hterm2 : (∑ d ∈ Finset.range (i + 1),
        ((j + 1 : ℕ) : R) •
          ((Nat.choose (j + 1 + d) (j + 1) : R) •
            fourierTransform (R := R) (fourierTransformZ (R := R) A (i - d)) (j + 1 + d))) =
        ∑ d ∈ Finset.range (i + 1),
          ((Nat.choose (j + 1 + d) (j + 1) * (j + 1) : ℕ) : R) •
            fourierTransform (R := R) (fourierTransformZ (R := R) A (i - d)) (j + 1 + d) := by
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [smul_smul, Nat.cast_mul, mul_comm]
    rw [hterm1, hterm2, Finset.sum_range_succ' _ i, Finset.sum_range_succ _ i,
      add_add_add_comm, ← Finset.sum_add_distrib, ← add_assoc,
      add_comm (∑ k ∈ Finset.range i, _), add_assoc]
    have hmid : (∑ k ∈ Finset.range i,
        (((Nat.choose (j + (k + 1)) j * (i - (k + 1) + 1) : ℕ) : R) •
            fourierTransform (R := R) (fourierTransformZ (R := R) A (i + 1 - (k + 1)))
              (j + (k + 1)) +
          ((Nat.choose (j + 1 + k) (j + 1) * (j + 1) : ℕ) : R) •
            fourierTransform (R := R) (fourierTransformZ (R := R) A (i - k)) (j + 1 + k))) =
        ∑ k ∈ Finset.range i,
          (((i + 1 : ℕ) * Nat.choose (j + (k + 1)) j : ℕ) : R) •
            fourierTransform (R := R) (fourierTransformZ (R := R) A (i + 1 - (k + 1)))
              (j + (k + 1)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hki : k < i := Finset.mem_range.mp hk
      have hidx1 : j + 1 + k = j + (k + 1) := by omega
      have hidx2 : i - k = i + 1 - (k + 1) := by omega
      rw [hidx1, hidx2, ← add_smul, ← Nat.cast_add]
      congr 2
      have hchoose : Nat.choose (j + (k + 1)) (j + 1) * (j + 1) =
          Nat.choose (j + (k + 1)) j * (k + 1) := by
        have hstep := Nat.choose_succ_right_eq (j + (k + 1)) j
        have hsub : j + (k + 1) - j = k + 1 := by omega
        rw [hsub] at hstep
        linarith
      rw [hchoose, ← Nat.mul_add, Nat.mul_comm]
      congr 1
      omega
    rw [hmid]
    have hrhs : (∑ d ∈ Finset.range (i + 2),
        (Nat.choose (j + d) j : R) •
          fourierTransform (R := R) (fourierTransformZ (R := R) A (i + 1 - d)) (j + d)) =
        (Nat.choose (j + 0) j : R) •
            fourierTransform (R := R) (fourierTransformZ (R := R) A (i + 1 - 0)) (j + 0) +
          ((∑ k ∈ Finset.range i,
            (Nat.choose (j + (k + 1)) j : R) •
              fourierTransform (R := R) (fourierTransformZ (R := R) A (i + 1 - (k + 1)))
                (j + (k + 1))) +
          (Nat.choose (j + (i + 1)) j : R) •
            fourierTransform (R := R) (fourierTransformZ (R := R) A (i + 1 - (i + 1)))
              (j + (i + 1))) := by
      rw [Finset.sum_range_succ' _ (i + 1), Finset.sum_range_succ _ i,
        add_comm _ ((Nat.choose (j + 0) j : R) • _)]
    rw [hrhs, smul_add, smul_add]
    have hscale : ∀ (c : ℕ) (v : FormalDist1 R V),
        algebraMap ℚ R ((i + 1 : ℕ) : ℚ)⁻¹ • (((i + 1 : ℕ) * c : ℕ) : R) • v =
          (c : R) • v := by
      intro c v
      have hq : (((i + 1 : ℕ) : ℚ)⁻¹) * ((i + 1 : ℕ) : ℚ) = 1 := by
        have hi : ((i + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        field_simp
      rw [Nat.cast_mul, mul_smul, smul_smul]
      have hcast : ((i + 1 : ℕ) : R) = algebraMap ℚ R ((i + 1 : ℕ) : ℚ) := by simp
      rw [hcast, ← map_mul, hq, map_one, one_smul]
    congr 1
    · simpa using hscale (Nat.choose (j + 0) j)
        (fourierTransform (R := R) (fourierTransformZ (R := R) A (i + 1 - 0)) (j + 0))
    · congr 1
      · rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ hscale _ _
      · have hlast1 : j + 1 + i = j + (i + 1) := by omega
        have hlast2 : i - i = i + 1 - (i + 1) := by omega
        have hlast_choose : Nat.choose (j + (i + 1)) (j + 1) * (j + 1) =
            (i + 1) * Nat.choose (j + (i + 1)) j := by
          have hstep := Nat.choose_succ_right_eq (j + (i + 1)) j
          have hsub : j + (i + 1) - j = i + 1 := by omega
          rw [hsub] at hstep
          linarith
        rw [hlast1, hlast2, hlast_choose]
        exact hscale (Nat.choose (j + (i + 1)) j)
          (fourierTransform (R := R) (fourierTransformZ (R := R) A (i + 1 - (i + 1)))
            (j + (i + 1)))

/-- Partial `j`-th coefficient `Res_x (x - w)^j A(z, x, w)` in the last two variables `(x, w)`
of a 3-variable formal distribution `A(z, x, w)` over any commutative ring `R`. -/
def nthCoeffX : FormalDist3 R V →ₗ[R] (ℕ → FormalDist2 R V) where
  toFun A j p := nthCoeff (R := R) (fun q ↦ A (p.1, q.1, q.2)) j p.2
  map_add' A B := funext fun j ↦ funext fun p ↦ by
    have h : (fun q : ℤ × ℤ ↦ (A + B) (p.1, q.1, q.2)) =
        (fun q ↦ A (p.1, q.1, q.2)) + (fun q ↦ B (p.1, q.1, q.2)) := rfl
    rw [h, nthCoeff_def, map_add, map_add, Pi.add_apply]
    rfl
  map_smul' r A := funext fun j ↦ funext fun p ↦ by
    have h : (fun q : ℤ × ℤ ↦ (r • A) (p.1, q.1, q.2)) =
        r • (fun q ↦ A (p.1, q.1, q.2)) := rfl
    rw [h, nthCoeff_def, map_smul, map_smul, Pi.smul_apply]
    rfl

@[simp]
theorem nthCoeffX_apply (A : FormalDist3 R V) (j : ℕ) (m n : ℤ) :
    nthCoeffX (R := R) A j (m, n) = nthCoeff (R := R) (fun q ↦ A (m, q.1, q.2)) j n := rfl

/-- Partial `i`-th coefficient `Res_z (z - x)^i A(z, x, w)` in the first two variables `(z, x)`
of a 3-variable formal distribution `A(z, x, w)` over any commutative ring `R`. -/
def nthCoeffZ : FormalDist3 R V →ₗ[R] (ℕ → FormalDist2 R V) where
  toFun A i p := nthCoeff (R := R) (fun q ↦ A (q.1, q.2, p.2)) i p.1
  map_add' A B := funext fun i ↦ funext fun p ↦ by
    have h : (fun q : ℤ × ℤ ↦ (A + B) (q.1, q.2, p.2)) =
        (fun q ↦ A (q.1, q.2, p.2)) + (fun q ↦ B (q.1, q.2, p.2)) := rfl
    rw [h, nthCoeff_def, map_add, map_add, Pi.add_apply]
    rfl
  map_smul' r A := funext fun i ↦ funext fun p ↦ by
    have h : (fun q : ℤ × ℤ ↦ (r • A) (q.1, q.2, p.2)) =
        r • (fun q ↦ A (q.1, q.2, p.2)) := rfl
    rw [h, nthCoeff_def, map_smul, map_smul, Pi.smul_apply]
    rfl

@[simp]
theorem nthCoeffZ_apply (A : FormalDist3 R V) (i : ℕ) (x w : ℤ) :
    nthCoeffZ (R := R) A i (x, w) = nthCoeff (R := R) (fun q ↦ A (q.1, q.2, w)) i x := rfl

private theorem nthCoeff_add (a b : FormalDist2 R V) (j : ℕ) :
    nthCoeff (R := R) (a + b) j = nthCoeff (R := R) a j + nthCoeff (R := R) b j := by
  rw [nthCoeff_def, map_add, map_add]
  rfl

private theorem nthCoeff_succ (B : FormalDist2 R V) (i : ℕ) :
    nthCoeff (R := R) B (i + 1) = nthCoeff (R := R) (mulZSubW (R := R) B) i := by
  rw [nthCoeff_def, nthCoeff_def, ← mul_apply_eq_comp, ← pow_succ]

private theorem mulZSubW_nthCoeffX (A : FormalDist3 R V) (j : ℕ) :
    mulZSubW (R := R) (nthCoeffX (R := R) A j) =
      nthCoeffX (R := R) (mulZSubW_zx (R := R) A) j + nthCoeffX (R := R) A (j + 1) := by
  ext ⟨m, n⟩
  rw [mulZSubW_apply, Pi.add_apply, nthCoeffX_apply, nthCoeffX_apply, nthCoeffX_apply,
    nthCoeffX_apply, nthCoeff_succ]
  simp only [nthCoeff_apply, mulZSubW_zx, LinearMap.coe_mk, AddHom.coe_mk, mulZSubW_apply]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcoord : n + 1 + ((j - r : ℕ) : ℤ) = n + ((j - r : ℕ) : ℤ) + 1 := by ring
  have hvec : A (m + 1, (r : ℤ), n + ((j - r : ℕ) : ℤ)) -
      A (m, (r : ℤ), n + ((j - r : ℕ) : ℤ) + 1) =
      (A (m + 1, (r : ℤ), n + ((j - r : ℕ) : ℤ)) -
        A (m, (r : ℤ) + 1, n + ((j - r : ℕ) : ℤ))) +
      (A (m, (r : ℤ) + 1, n + ((j - r : ℕ) : ℤ)) -
        A (m, (r : ℤ), n + ((j - r : ℕ) : ℤ) + 1)) :=
    (sub_add_sub_cancel _ _ _).symm
  rw [hcoord, ← smul_sub, hvec, smul_add]

private theorem nthCoeffZ_mulZSubW_zx (A : FormalDist3 R V) (k : ℕ) :
    nthCoeffZ (R := R) (mulZSubW_zx (R := R) A) k = nthCoeffZ (R := R) A (k + 1) := by
  ext ⟨x, w⟩
  exact (congr_fun (nthCoeff_succ (R := R) (fun q : ℤ × ℤ ↦ A (q.1, q.2, w)) k) x).symm

/-- Unconditional composition identity for `j`-product coefficients over any commutative ring `R`:
`Res_z (z - w)^m Res_x (x - w)^n A(z, x, w) =
∑_{i = 0}^m C(m, i) Res_x (x - w)^{m + n - i} Res_z (z - x)^i A(z, x, w)`. -/
theorem nthCoeff_comp (A : FormalDist3 R V) (m n : ℕ) :
    nthCoeff (R := R) (nthCoeffX (R := R) A n) m =
      ∑ i ∈ Finset.range (m + 1),
        (Nat.choose m i : R) •
          nthCoeff (R := R) (nthCoeffZ (R := R) A i) (m + n - i) := by
  induction m generalizing A n with
  | zero =>
    ext w
    have h0 : (fun q : ℤ × ℤ ↦ A (0, q.1, q.2)) = nthCoeffZ (R := R) A 0 := by
      ext ⟨x, y⟩
      simp [nthCoeffZ_apply, nthCoeff_def]
    simp [nthCoeff_def, nthCoeffX_apply, h0]
  | succ m ih =>
    rw [nthCoeff_succ, mulZSubW_nthCoeffX, nthCoeff_add,
      ih (A := mulZSubW_zx (R := R) A) (n := n), ih (A := A) (n := n + 1)]
    have hterm1 : (∑ i ∈ Finset.range (m + 1),
        (Nat.choose m i : R) •
          nthCoeff (R := R) (nthCoeffZ (R := R) (mulZSubW_zx (R := R) A) i) (m + n - i)) =
        ∑ i ∈ Finset.range (m + 1),
          (Nat.choose m i : R) •
            nthCoeff (R := R) (nthCoeffZ (R := R) A (i + 1)) (m + 1 + n - (i + 1)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub : m + n - i = m + 1 + n - (i + 1) := by omega
      rw [nthCoeffZ_mulZSubW_zx, hsub]
    have hterm2 : (∑ i ∈ Finset.range (m + 1),
        (Nat.choose m i : R) •
          nthCoeff (R := R) (nthCoeffZ (R := R) A i) (m + (n + 1) - i)) =
        ∑ i ∈ Finset.range (m + 1),
          (Nat.choose m i : R) •
            nthCoeff (R := R) (nthCoeffZ (R := R) A i) (m + 1 + n - i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub : m + (n + 1) - i = m + 1 + n - i := by omega
      rw [hsub]
    rw [hterm1, hterm2, Finset.sum_range_succ _ m, Finset.sum_range_succ' _ m,
      Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ _ m]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_smul]
    have hmid : (∑ k ∈ Finset.range m,
        (Nat.choose m k : R) •
          nthCoeff (R := R) (nthCoeffZ (R := R) A (k + 1)) (m + 1 + n - (k + 1))) +
        (∑ k ∈ Finset.range m,
          (Nat.choose m (k + 1) : R) •
            nthCoeff (R := R) (nthCoeffZ (R := R) A (k + 1)) (m + 1 + n - (k + 1))) =
        ∑ k ∈ Finset.range m,
          (Nat.choose (m + 1) (k + 1) : R) •
            nthCoeff (R := R) (nthCoeffZ (R := R) A (k + 1)) (m + 1 + n - (k + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← add_smul, ← Nat.cast_add, Nat.choose_succ_succ]
    calc
      (∑ k ∈ Finset.range m, (Nat.choose m k : R) •
          nthCoeff (R := R) (nthCoeffZ (R := R) A (k + 1)) (m + 1 + n - (k + 1))) +
        nthCoeff (R := R) (nthCoeffZ (R := R) A (m + 1)) (m + 1 + n - (m + 1)) +
        ((∑ k ∈ Finset.range m, (Nat.choose m (k + 1) : R) •
            nthCoeff (R := R) (nthCoeffZ (R := R) A (k + 1)) (m + 1 + n - (k + 1))) +
          nthCoeff (R := R) (nthCoeffZ (R := R) A 0) (m + 1 + n - 0)) =
        ((∑ k ∈ Finset.range m, (Nat.choose m k : R) •
            nthCoeff (R := R) (nthCoeffZ (R := R) A (k + 1)) (m + 1 + n - (k + 1))) +
          (∑ k ∈ Finset.range m, (Nat.choose m (k + 1) : R) •
            nthCoeff (R := R) (nthCoeffZ (R := R) A (k + 1)) (m + 1 + n - (k + 1)))) +
        nthCoeff (R := R) (nthCoeffZ (R := R) A (m + 1)) (m + 1 + n - (m + 1)) +
        nthCoeff (R := R) (nthCoeffZ (R := R) A 0) (m + 1 + n - 0) := by abel
      _ = (∑ k ∈ Finset.range m, (Nat.choose (m + 1) (k + 1) : R) •
            nthCoeff (R := R) (nthCoeffZ (R := R) A (k + 1)) (m + 1 + n - (k + 1))) +
          nthCoeff (R := R) (nthCoeffZ (R := R) A (m + 1)) (m + 1 + n - (m + 1)) +
          nthCoeff (R := R) (nthCoeffZ (R := R) A 0) (m + 1 + n - 0) := by rw [hmid]

end FormalDistCalculus

end Papers.arxiv_1401_3610
