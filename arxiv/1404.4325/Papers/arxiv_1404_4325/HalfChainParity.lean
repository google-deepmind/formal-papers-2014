module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei B. Rutkevich, "On the spectrum of
   the discrete $1d$ Schr\"odinger operator with an arbitrary even potential", arXiv:1404.4325
   (v1), https://arxiv.org/abs/1404.4325. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Centrosymmetric
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_1404_4325.Defs

import PaperLib.RingTheory.Polynomial.ModularResultant
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Parity Block Decomposition and Spectral Disjointness on Even Chains

Parity decomposition of the $2M \times 2M$ even-potential discrete Schrödinger matrix
`chainSchrodingerMatrix` into the $M \times M$ half-chain sectors `evenHalfMatrix` and
`oddHalfMatrix`, rank-one corner-projector relation, and disjointness of complex spectra,
proved under standard Lean axioms.

## Main declarations

- `centerMatrix`, `evenHalfMatrix_eq_center_sub`, `oddHalfMatrix_eq_center_add`,
  `cornerProj_eq_single`, `dotProduct_cornerProj_mulVec`, `tridiag_mulVec_apply`,
  `chainSchrodingerMatrix_mulVec_reflect`, `signedExtend`, `signedExtend_symm_eq`:
  half-chain tridiagonal matrix and parity-extension infrastructure.
- `isCentrosymmetric_chainSchrodingerMatrix`, `chainSchrodingerMatrix_mulVec_evenExtend`,
  `chainSchrodingerMatrix_mulVec_oddExtend`, `charpoly_chainSchrodingerMatrix_eq_mul`,
  `rank_cornerProj`: parity block decomposition and rank-one projector property.
- `eq_zero_of_evenHalfMatrix_mulVec_of_last_eq_zero`,
  `eq_zero_of_oddHalfMatrix_mulVec_of_last_eq_zero`,
  `disjoint_eigenvectors_evenHalfMatrix_oddHalfMatrix`,
  `not_exists_common_root_charpoly_evenHalfMatrix_oddHalfMatrix`,
  `resultant_charpoly_evenHalfMatrix_oddHalfMatrix_ne_zero`,
  `isCoprime_charpoly_evenHalfMatrix_oddHalfMatrix`: spectral disjointness of the even and odd
  half-chain sectors for arbitrary complex potentials.

## Source correspondence

Corresponds to Section 2 (Eqs. (2.7)–(2.9) and Lemma 2.1) of
`main.tex` (`arXiv:1404.4325v1`):
- Eqs. (2.7)–(2.9): `isCentrosymmetric_chainSchrodingerMatrix`,
  `chainSchrodingerMatrix_mulVec_evenExtend`, `chainSchrodingerMatrix_mulVec_oddExtend`,
  `charpoly_chainSchrodingerMatrix_eq_mul`, `rank_cornerProj`.
- Lemma 2.1: `disjoint_eigenvectors_evenHalfMatrix_oddHalfMatrix`,
  `not_exists_common_root_charpoly_evenHalfMatrix_oddHalfMatrix`,
  `resultant_charpoly_evenHalfMatrix_oddHalfMatrix_ne_zero`,
  `isCoprime_charpoly_evenHalfMatrix_oddHalfMatrix`.
-/

public section

noncomputable section

open scoped BigOperators Matrix
open Polynomial

namespace Papers.arxiv_1404_4325

/-! ### 1. Tridiagonal Center Matrix, Corner-Projector, and Parity Extension Infrastructure -/

/-- Unperturbed-boundary $M \times M$ tridiagonal center matrix with diagonal `b` and $-1$ on the
super/sub-diagonal. -/
def centerMatrix {M : ℕ} {R : Type*} [CommRing R] (b : Fin M → R) :
    Matrix (Fin M) (Fin M) R :=
  Matrix.of fun i j : Fin M ↦
    if i = j then b i else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0

/-- Definitional formula for `centerMatrix`. -/
theorem centerMatrix_def {M : ℕ} {R : Type*} [CommRing R] (b : Fin M → R) :
    centerMatrix b = Matrix.of fun i j : Fin M ↦
      if i = j then b i else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0 := by rfl

@[simp, grind =] theorem centerMatrix_apply {M : ℕ} {R : Type*} [CommRing R]
    (b : Fin M → R) (i j : Fin M) :
    centerMatrix b i j =
      if i = j then b i else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0 := by rfl

@[simp, grind =] theorem centerMatrix_transpose {M : ℕ} {R : Type*} [CommRing R]
    (b : Fin M → R) : (centerMatrix b)ᵀ = centerMatrix b := by
  ext i j; simp only [Matrix.transpose_apply, centerMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij, or_comm]

/-- Decomposition $H^{(ev)}(b) = C(b) - P$ of `evenHalfMatrix` around `centerMatrix`. -/
theorem evenHalfMatrix_eq_center_sub {M : ℕ} {R : Type*} [CommRing R] (b : Fin M → R) :
    evenHalfMatrix b = centerMatrix b - cornerProj M := by
  ext i j; rw [Matrix.sub_apply, evenHalfMatrix_apply, centerMatrix_apply, cornerProj_apply]
  by_cases hij : i = j
  · subst hij; by_cases hM : (i : ℕ) + 1 = M <;> simp [hM]
  · have hnot : ¬ ((i : ℕ) + 1 = M ∧ (j : ℕ) + 1 = M) :=
      fun ⟨hi, hj⟩ ↦ hij (Fin.ext (by omega))
    simp [hij, hnot]

/-- Decomposition $H^{(od)}(b) = C(b) + P$ of `oddHalfMatrix` around `centerMatrix`. -/
theorem oddHalfMatrix_eq_center_add {M : ℕ} {R : Type*} [CommRing R] (b : Fin M → R) :
    oddHalfMatrix b = centerMatrix b + cornerProj M := by
  have h := eq_add_of_sub_eq (oddHalfMatrix_sub_evenHalfMatrix b)
  rw [h, evenHalfMatrix_eq_center_sub, two_smul]; abel

/-- Single-entry matrix representation of `cornerProj M` for $M \ge 1$. -/
theorem cornerProj_eq_single {M : ℕ} {R : Type*} [CommRing R] (hM : 1 ≤ M) :
    cornerProj (R := R) M = Matrix.single ⟨M - 1, by omega⟩ ⟨M - 1, by omega⟩ 1 := by
  ext i j; rw [cornerProj_apply, Matrix.single]
  have hi : (i : ℕ) + 1 = M ↔ i = ⟨M - 1, by omega⟩ :=
    ⟨fun h ↦ Fin.ext (by dsimp; omega), fun h ↦ by rw [h]; dsimp; omega⟩
  have hj : (j : ℕ) + 1 = M ↔ j = ⟨M - 1, by omega⟩ :=
    ⟨fun h ↦ Fin.ext (by dsimp; omega), fun h ↦ by rw [h]; dsimp; omega⟩
  simp [hi, hj, eq_comm]

/-- Bilinear pairing with `cornerProj M` extracts the corner product $y_{M-1} x_{M-1}$. -/
theorem dotProduct_cornerProj_mulVec {M : ℕ} {R : Type*} [CommRing R] (hM : 1 ≤ M)
    (y x : Fin M → R) :
    y ⬝ᵥ (cornerProj (R := R) M *ᵥ x) = y ⟨M - 1, by omega⟩ * x ⟨M - 1, by omega⟩ := by
  rw [cornerProj_eq_single hM, Matrix.single_mulVec_eq, dotProduct_smul, smul_eq_mul,
    one_mul, dotProduct_single, mul_one, mul_comm]

/-- Entrywise expansion of `(A *ᵥ x) i` for any tridiagonal matrix `A` with off-diagonal `-1`. -/
theorem tridiag_mulVec_apply {M : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin M) (Fin M) R)
    (hoff : ∀ i j : Fin M, i ≠ j →
      A i j = if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0)
    (x : Fin M → R) (i : Fin M) :
    (A *ᵥ x) i = A i i * x i - (if h : 0 < i.1 then x ⟨i.1 - 1, by omega⟩ else 0) -
      (if h : i.1 + 1 < M then x ⟨i.1 + 1, h⟩ else 0) := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ j : Fin M, A i j * x j =
      (if j = i then A i i * x i else 0) + (if (j : ℕ) + 1 = i then -x j else 0) +
      (if (i : ℕ) + 1 = j then -x j else 0) := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp
    · rw [hoff i j (Ne.symm hji)]
      by_cases h1 : (i : ℕ) + 1 = j <;> by_cases h2 : (j : ℕ) + 1 = i <;>
        first | omega | simp [hji, h1, h2]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have s0 : ∑ j : Fin M, (if j = i then A i i * x i else 0) = A i i * x i := by simp
  have s1 : ∑ j : Fin M, (if (j : ℕ) + 1 = i then -x j else 0) =
      -(if h : 0 < i.1 then x ⟨i.1 - 1, by omega⟩ else 0) := by
    by_cases h : 0 < i.1
    · simp_rw [show ∀ j : Fin M, ((j : ℕ) + 1 = i) ↔ j = ⟨i.1 - 1, by omega⟩ from fun j ↦
        ⟨fun hj ↦ Fin.ext (by dsimp; omega), fun hj ↦ by rw [hj]; dsimp; omega⟩]; simp [h]
    · simp_rw [show ∀ j : Fin M, ¬ ((j : ℕ) + 1 = i) from fun j hj ↦ by omega]; simp [h]
  have s2 : ∑ j : Fin M, (if (i : ℕ) + 1 = j then -x j else 0) =
      -(if h : i.1 + 1 < M then x ⟨i.1 + 1, h⟩ else 0) := by
    by_cases h : i.1 + 1 < M
    · simp_rw [show ∀ j : Fin M, ((i : ℕ) + 1 = j) ↔ j = ⟨i.1 + 1, h⟩ from fun j ↦
        ⟨fun hj ↦ Fin.ext (by dsimp; omega), fun hj ↦ by rw [hj]⟩]; simp [h]
    · simp_rw [show ∀ j : Fin M, ¬ ((i : ℕ) + 1 = j) from fun j hj ↦ by have := j.2; omega]
      simp [h]
  rw [s0, s1, s2]; ring

/-- Equivalence between `(λ I - A) *ᵥ x = 0` and the eigenvector equation `A *ᵥ x = λ • x`. -/
theorem scalar_sub_mulVec_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (A : Matrix n n R) (Λ : R) (x : n → R) :
    (Matrix.scalar n Λ - A) *ᵥ x = 0 ↔ A *ᵥ x = Λ • x := by
  have h : (Matrix.scalar n Λ - A) *ᵥ x = Λ • x - A *ᵥ x := by
    rw [Matrix.sub_mulVec, Matrix.scalar_apply]; congr 1; funext i; simp [Matrix.mulVec_diagonal]
  rw [h, sub_eq_zero, eq_comm]

private lemma charmatrix_apply_ne' {n : Type*} [Fintype n] [DecidableEq n] {R : Type*}
    [CommRing R] (M : Matrix n n R) {i j : n} (h : i ≠ j) :
    M.charmatrix i j = -Polynomial.C (M i j) := by
  rw [Matrix.charmatrix_apply, Matrix.diagonal_apply_ne _ h, zero_sub]

/-! ### 2. Parity Block Decomposition and Rank-One Corner Projector -/

/-- Centrosymmetry of `chainSchrodingerMatrix v` whenever `v` is an even potential. -/
theorem isCentrosymmetric_chainSchrodingerMatrix {N : ℕ} {R : Type*} [CommRing R]
    {v : Fin N → R} (hv : IsEvenPotential v) : (chainSchrodingerMatrix v).IsCentrosymmetric := by
  rw [Matrix.isCentrosymmetric_def]; intro i j
  rw [chainSchrodingerMatrix_apply, chainSchrodingerMatrix_apply]
  by_cases hij : i = j
  · subst hij
    have hvi : v i.rev = v i := by
      rw [← (isEvenPotential_iff v).mp hv i]
      congr 1; ext; simp [reflectFin_val, Fin.val_rev]; omega
    simp [hvi]
  · have hrev : i.rev ≠ j.rev := fun h ↦ hij (Fin.rev_injective h)
    have hadj : ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) ↔
        ((i.rev : ℕ) + 1 = j.rev ∨ (j.rev : ℕ) + 1 = i.rev) := by
      simp only [Fin.val_rev]; omega
    simp only [hij, hrev, ↓reduceIte, hadj]

/-- Commutation of `chainSchrodingerMatrix v` with spatial reflection when `v` is even. -/
theorem chainSchrodingerMatrix_mulVec_reflect {N : ℕ} {R : Type*} [CommRing R]
    {v : Fin N → R} (hv : IsEvenPotential v) (ψ : Fin N → R) :
    chainSchrodingerMatrix v *ᵥ (fun i ↦ ψ (reflectFin N i)) =
      fun i ↦ (chainSchrodingerMatrix v *ᵥ ψ) (reflectFin N i) := by
  funext i
  have hcentro := isCentrosymmetric_chainSchrodingerMatrix hv
  have href : ∀ k : Fin N, reflectFin N k = k.rev := fun k ↦
    Fin.ext (by simp [reflectFin_val, Fin.val_rev]; omega)
  simp only [Matrix.mulVec, dotProduct, href]
  rw [← Equiv.sum_comp Fin.revPerm]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hcentro.apply i (Fin.revPerm j)]; simp [Fin.revPerm]

/-- Signed reflection extension of a half-chain vector `x : Fin M → R` to `Fin (2 * M) → R` with
reflection parity `s` (`s = 1` for even, `s = -1` for odd). -/
def signedExtend {M : ℕ} {R : Type*} [CommRing R] (s : R) (x : Fin M → R) : Fin (2 * M) → R :=
  fun i ↦ if h : i.1 < M then x ⟨i.1, h⟩ else s * x ⟨2 * M - 1 - i.1, by omega⟩

/-- Definitional formula for `signedExtend`. -/
theorem signedExtend_def {M : ℕ} {R : Type*} [CommRing R] (s : R) (x : Fin M → R) :
    signedExtend s x =
      fun i ↦ if h : i.1 < M then x ⟨i.1, h⟩ else s * x ⟨2 * M - 1 - i.1, by omega⟩ := by rfl

@[simp, grind =] theorem signedExtend_apply_of_lt {M : ℕ} {R : Type*} [CommRing R]
    (s : R) (x : Fin M → R) {i : Fin (2 * M)} (hi : i.1 < M) :
    signedExtend s x i = x ⟨i.1, hi⟩ := by
  rw [signedExtend_def]; simp [hi]

@[simp, grind =] theorem signedExtend_apply_of_ge {M : ℕ} {R : Type*} [CommRing R]
    (s : R) (x : Fin M → R) {i : Fin (2 * M)} (hi : M ≤ i.1) :
    signedExtend s x i = s * x ⟨2 * M - 1 - i.1, by omega⟩ := by
  rw [signedExtend_def]; simp [not_lt.mpr hi]

/-- Symmetrization identity expressing `signedExtend s` applied to the half-chain projection of
`ψ` as `ψ + s • ψ ∘ reflectFin`. -/
theorem signedExtend_symm_eq {M : ℕ} {R : Type*} [CommRing R] {s : R} (hs : s * s = 1)
    (ψ : Fin (2 * M) → R) :
    signedExtend s
        (fun i : Fin M ↦ ψ ⟨i.1, by omega⟩ + s * ψ (reflectFin (2 * M) ⟨i.1, by omega⟩)) =
      fun i ↦ ψ i + s * ψ (reflectFin (2 * M) i) := by
  funext i; by_cases hi : i.1 < M
  · simp [signedExtend, hi]
  · simp only [signedExtend, hi, ↓reduceDIte]
    have h1 : (⟨2 * M - 1 - i.1, by omega⟩ : Fin (2 * M)) = reflectFin (2 * M) i :=
      Fin.ext (by simp [reflectFin_val])
    rw [h1, reflectFin_reflectFin, mul_add, ← mul_assoc, hs, one_mul, add_comm]

private lemma signedExtend_reflect {M : ℕ} {R : Type*} [CommRing R] {s : R} (hs : s * s = 1)
    (x : Fin M → R) (i : Fin (2 * M)) :
    signedExtend s x (reflectFin (2 * M) i) = s * signedExtend s x i := by
  by_cases hi : i.1 < M
  · have hr : ¬ (reflectFin (2 * M) i).1 < M := by simp [reflectFin_val]; omega
    simp only [signedExtend, hi, hr, ↓reduceDIte]
    exact congrArg (s * x ·) (Fin.ext (by simp [reflectFin_val]; omega))
  · have hr : (reflectFin (2 * M) i).1 < M := by simp [reflectFin_val]; omega
    simp only [signedExtend, hi, hr, ↓reduceDIte]
    have hidx : (⟨(reflectFin (2 * M) i).1, hr⟩ : Fin M) = ⟨2 * M - 1 - i.1, by omega⟩ :=
      Fin.ext (by simp [reflectFin_val])
    rw [hidx, ← mul_assoc, hs, one_mul]

private lemma chainSchrodingerMatrix_mulVec_signedExtend {M : ℕ} {R : Type*} [CommRing R]
    {v : Fin (2 * M) → R} (hv : IsEvenPotential v) {s : R} (hs : s * s = 1) (x : Fin M → R) :
    chainSchrodingerMatrix v *ᵥ signedExtend s x =
      signedExtend s ((centerMatrix (fun i : Fin M ↦ v ⟨i.1, by omega⟩ + 2) -
        s • cornerProj M) *ᵥ x) := by
  set b : Fin M → R := fun i ↦ v ⟨i.1, by omega⟩ + 2
  set H := centerMatrix b - s • cornerProj (R := R) M
  have hH_off : ∀ i j : Fin M, i ≠ j →
      H i j = if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0 := fun i j hij ↦ by
    have hnot : ¬ ((i : ℕ) + 1 = M ∧ (j : ℕ) + 1 = M) := fun ⟨hi, hj⟩ ↦ hij (Fin.ext (by omega))
    simp [H, centerMatrix_apply, cornerProj_apply, hij, hnot]
  have hH_diag : ∀ i : Fin M, H i i = if (i : ℕ) + 1 = M then b i - s else b i := fun i ↦ by
    by_cases h : (i : ℕ) + 1 = M <;> simp [H, centerMatrix_apply, cornerProj_apply, h]
  have hfirst : ∀ i : Fin (2 * M), (hi : i.1 < M) →
      (chainSchrodingerMatrix v *ᵥ signedExtend s x) i = (H *ᵥ x) ⟨i.1, hi⟩ := fun i hi ↦ by
    rw [tridiag_mulVec_apply (chainSchrodingerMatrix v)
      (fun r t hrt ↦ by rw [chainSchrodingerMatrix_apply]; simp [hrt]),
      chainSchrodingerMatrix_apply, tridiag_mulVec_apply H hH_off, hH_diag]
    simp only [signedExtend, hi, ↓reduceIte, ↓reduceDIte]
    have hvi : v i = v ⟨i.1, by omega⟩ := congrArg v (Fin.ext rfl)
    by_cases hlast : i.1 + 1 = M
    · have h1N : i.1 + 1 < 2 * M := by omega
      have h1M : ¬ i.1 + 1 < M := by omega
      have hidx : (⟨2 * M - 1 - (i.1 + 1), by omega⟩ : Fin M) = ⟨i.1, hi⟩ :=
        Fin.ext (by dsimp; omega)
      simp only [h1N, h1M, ↓reduceDIte, hidx]; simp only [hlast, ↓reduceIte, b, hvi]
      by_cases h0 : 0 < i.1
      · have h0lt : i.1 - 1 < M := by omega
        simp only [h0, h0lt, ↓reduceDIte]; ring
      · simp only [h0, ↓reduceDIte]; ring
    · have h1M : i.1 + 1 < M := by omega
      have h1N : i.1 + 1 < 2 * M := by omega
      simp only [h1M, h1N, ↓reduceDIte, hlast, ↓reduceIte, b, hvi]
      by_cases h0 : 0 < i.1
      · have h0lt : i.1 - 1 < M := by omega
        simp only [h0, h0lt, ↓reduceDIte]
      · simp only [h0, ↓reduceDIte]
  funext i; by_cases hi : i.1 < M
  · simp only [signedExtend, hi, ↓reduceDIte]; exact hfirst i hi
  · simp only [signedExtend, hi, ↓reduceDIte]
    let j := reflectFin (2 * M) i
    have hj : j.1 < M := by simp [j, reflectFin_val]; omega
    have h1 := congrFun (chainSchrodingerMatrix_mulVec_reflect hv (signedExtend s x)) j
    have h2 : (fun k ↦ signedExtend s x (reflectFin (2 * M) k)) = s • signedExtend s x :=
      funext (signedExtend_reflect hs x)
    rw [h2, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, reflectFin_reflectFin] at h1
    rw [← h1, hfirst j hj]
    exact congrArg (s * (H *ᵥ x) ·) (Fin.ext (by simp [j, reflectFin_val]))

/-- Action of the full even-potential Schrödinger matrix on an even-extended half-chain vector:
$H_{2M}(v)\,\mathrm{evenExtend}(x) = \mathrm{evenExtend}(H^{(ev)}(b)\,x)$ with $b_j = v_j + 2$. -/
theorem chainSchrodingerMatrix_mulVec_evenExtend {M : ℕ} {R : Type*} [CommRing R]
    {v : Fin (2 * M) → R} (hv : IsEvenPotential v) (x : Fin M → R) :
    chainSchrodingerMatrix v *ᵥ evenExtend x =
      evenExtend (evenHalfMatrix (fun i : Fin M ↦ v ⟨i.1, by omega⟩ + 2) *ᵥ x) := by
  have he : ∀ z : Fin M → R, evenExtend z = signedExtend (1 : R) z := fun z ↦ by
    funext i; by_cases h : i.1 < M <;> simp [evenExtend_def, signedExtend, h]
  rw [he, he, evenHalfMatrix_eq_center_sub]
  simpa using chainSchrodingerMatrix_mulVec_signedExtend hv (one_mul (1 : R)) x

/-- Action of the full even-potential Schrödinger matrix on an odd-extended half-chain vector:
$H_{2M}(v)\,\mathrm{oddExtend}(y) = \mathrm{oddExtend}(H^{(od)}(b)\,y)$ with $b_j = v_j + 2$. -/
theorem chainSchrodingerMatrix_mulVec_oddExtend {M : ℕ} {R : Type*} [CommRing R]
    {v : Fin (2 * M) → R} (hv : IsEvenPotential v) (y : Fin M → R) :
    chainSchrodingerMatrix v *ᵥ oddExtend y =
      oddExtend (oddHalfMatrix (fun i : Fin M ↦ v ⟨i.1, by omega⟩ + 2) *ᵥ y) := by
  have ho : ∀ z : Fin M → R, oddExtend z = signedExtend (-1 : R) z := fun z ↦ by
    funext i; by_cases h : i.1 < M <;> simp [oddExtend_def, signedExtend, h]
  rw [ho, ho, oddHalfMatrix_eq_center_add]
  simpa [sub_neg_eq_add] using
    chainSchrodingerMatrix_mulVec_signedExtend hv (by ring : (-1 : R) * (-1) = 1) y

/-- Parity factorization of the characteristic polynomial of an even-potential Schrödinger matrix:
$\det(\lambda I - H_{2M}(v)) = \det(\lambda I - H^{(ev)}(b))\det(\lambda I - H^{(od)}(b))$ with
$b_j = v_j + 2$, over any commutative ring. -/
theorem charpoly_chainSchrodingerMatrix_eq_mul {M : ℕ} {R : Type*} [CommRing R]
    {v : Fin (2 * M) → R} (hv : IsEvenPotential v) :
    (chainSchrodingerMatrix v).charpoly =
      (evenHalfMatrix (fun i : Fin M ↦ v ⟨i.1, by omega⟩ + 2)).charpoly *
        (oddHalfMatrix (fun i : Fin M ↦ v ⟨i.1, by omega⟩ + 2)).charpoly := by
  set b : Fin M → R := fun i ↦ v ⟨i.1, by omega⟩ + 2
  set Cmat : Matrix (Fin (2 * M)) (Fin (2 * M)) R[X] := (chainSchrodingerMatrix v).charmatrix
  have hC_centro : Cmat.IsCentrosymmetric := by
    rw [Matrix.isCentrosymmetric_def]; intro i j
    have hM := (isCentrosymmetric_chainSchrodingerMatrix hv).apply i j
    simp only [Cmat, Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply, RingHom.mapMatrix_apply, Matrix.map_apply, hM, Fin.rev_eq_iff,
      Fin.rev_rev]
  set Nmat := Cmat.submatrix (Matrix.evenBlockEquiv M) (Matrix.evenBlockEquiv M)
  have hblocks : Matrix.evenBlockMatrix (Matrix.toBlocks₁₁ Nmat) (Matrix.toBlocks₁₂ Nmat)
      (Matrix.toBlocks₂₁ Nmat) (Matrix.toBlocks₂₂ Nmat) = Cmat :=
    (Matrix.evenBlockMatrix_toBlocks Cmat).symm
  have hdet : Cmat.det =
      (Matrix.toBlocks₁₁ Nmat + Matrix.toBlocks₁₂ Nmat * PaperLib.Matrix.reversal M R[X]).det *
        (Matrix.toBlocks₁₁ Nmat -
          Matrix.toBlocks₁₂ Nmat * PaperLib.Matrix.reversal M R[X]).det := by
    rw [← hblocks]
    exact Matrix.det_evenBlockMatrix_of_isCentrosymmetric (hblocks.symm ▸ hC_centro)
  have hA : Matrix.toBlocks₁₁ Nmat = (centerMatrix b).charmatrix := by
    apply Matrix.ext; intro i j
    change (chainSchrodingerMatrix v).charmatrix (Matrix.evenBlockEquiv M (Sum.inl i))
      (Matrix.evenBlockEquiv M (Sum.inl j)) = (centerMatrix b).charmatrix i j
    by_cases hij : i = j
    · subst hij
      have hidx : Matrix.evenBlockEquiv M (Sum.inl i) = ⟨i.1, by omega⟩ :=
        Fin.ext (Matrix.evenBlockEquiv_inl_val M i)
      rw [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq, hidx,
        chainSchrodingerMatrix_apply, centerMatrix_apply]; simp [b]
    · have heq : Matrix.evenBlockEquiv M (Sum.inl i) ≠ Matrix.evenBlockEquiv M (Sum.inl j) :=
        fun h ↦ hij (Sum.inl.inj ((Matrix.evenBlockEquiv M).injective h))
      rw [charmatrix_apply_ne' _ heq, charmatrix_apply_ne' _ hij,
        chainSchrodingerMatrix_apply, centerMatrix_apply]
      simp only [heq, hij, ↓reduceIte, Matrix.evenBlockEquiv_inl_val]; rfl
  have hBrev : Matrix.toBlocks₁₂ Nmat * PaperLib.Matrix.reversal M R[X] =
      Polynomial.C.mapMatrix (cornerProj (R := R) M) := by
    apply Matrix.ext; intro i j
    rw [PaperLib.Matrix.mul_reversal_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      cornerProj_apply]
    have hne : Matrix.evenBlockEquiv M (Sum.inl i) ≠ Matrix.evenBlockEquiv M (Sum.inr j.rev) := by
      intro h; cases (Matrix.evenBlockEquiv M).injective h
    change (chainSchrodingerMatrix v).charmatrix (Matrix.evenBlockEquiv M (Sum.inl i))
      (Matrix.evenBlockEquiv M (Sum.inr j.rev)) = _
    rw [charmatrix_apply_ne' _ hne, chainSchrodingerMatrix_apply]
    simp only [hne, ↓reduceIte, Matrix.evenBlockEquiv_inl_val, Matrix.evenBlockEquiv_inr_val,
      Fin.val_rev]
    have hiff : ((i : ℕ) + 1 = M + (M - (j + 1)) ∨ M + (M - (j + 1)) + 1 = i) ↔
        ((i : ℕ) + 1 = M ∧ (j : ℕ) + 1 = M) := by omega
    simp only [hiff]; split_ifs <;> simp
  have hEv : Matrix.toBlocks₁₁ Nmat + Matrix.toBlocks₁₂ Nmat * PaperLib.Matrix.reversal M R[X] =
      (evenHalfMatrix b).charmatrix := by
    rw [hA, hBrev, evenHalfMatrix_eq_center_sub, Matrix.charmatrix, Matrix.charmatrix, map_sub]
    abel
  have hOd : Matrix.toBlocks₁₁ Nmat - Matrix.toBlocks₁₂ Nmat * PaperLib.Matrix.reversal M R[X] =
      (oddHalfMatrix b).charmatrix := by
    rw [hA, hBrev, oddHalfMatrix_eq_center_add, Matrix.charmatrix, Matrix.charmatrix, map_add]
    abel
  rw [Matrix.charpoly, Matrix.charpoly, Matrix.charpoly]
  exact hdet.trans (by rw [hEv, hOd])

/-- The corner projector $P_{m,m'} = \delta_{m, M-1}\delta_{m', M-1}$ has rank $1$ for every
$M \ge 1$ over any field. -/
theorem rank_cornerProj {K : Type*} [Field K] {M : ℕ} (hM : 1 ≤ M) :
    (cornerProj (R := K) M).rank = 1 := by
  let e : Fin M := ⟨M - 1, by omega⟩
  have hP : cornerProj (R := K) M = Matrix.vecMulVec (Pi.single e 1) (Pi.single e 1) := by
    rw [cornerProj_eq_single hM]; ext i j
    by_cases hi : i = e
    · subst hi; by_cases hj : j = e
      · subst hj; simp [e, Matrix.single, Matrix.vecMulVec_apply]
      · simp [e, Matrix.single, Matrix.vecMulVec_apply, Ne.symm hj, hj]
    · simp [e, Matrix.single, Matrix.vecMulVec_apply, Ne.symm hi, hi]
  have hle : (cornerProj (R := K) M).rank ≤ 1 := hP ▸ Matrix.rank_vecMulVec_le _ _
  have hpos : 0 < (cornerProj (R := K) M).rank := by
    by_contra h0
    have hrank0 : (cornerProj (R := K) M).rank = 0 := by omega
    have hbot : LinearMap.range (cornerProj (R := K) M).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hrank0
    have hmem : cornerProj (R := K) M *ᵥ Pi.single e (1 : K) = 0 :=
      (Submodule.mem_bot K).mp (hbot ▸ ⟨Pi.single e 1, rfl⟩)
    have h1 := congrFun hmem e
    rw [cornerProj_eq_single hM, Matrix.single_mulVec_eq] at h1
    simp [e] at h1
  omega

/-! ### 3. Disjointness of Even and Odd Spectra -/

private lemma eq_zero_of_tridiag_mulVec_of_last_eq_zero {M : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin M) (Fin M) R)
    (hoff : ∀ i j : Fin M, i ≠ j →
      A i j = if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0)
    (Λ : R) {x : Fin M → R} (hx : A *ᵥ x = Λ • x)
    (hlast : ∀ h : 0 < M, x ⟨M - 1, Nat.sub_lt h Nat.one_pos⟩ = 0) : x = 0 := by
  by_cases hM : M = 0
  · subst hM; funext i; exact Fin.elim0 i
  · have hdown : ∀ k : ℕ, (hk : k < M) → x ⟨M - 1 - k, by omega⟩ = 0 := fun k ↦ by
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk; cases k with
        | zero => simpa using hlast (Nat.pos_of_ne_zero hM)
        | succ k =>
          let idx : Fin M := ⟨M - 1 - k, by omega⟩
          have hrow : (A *ᵥ x) idx = Λ * x idx := by simpa using congrFun hx idx
          rw [tridiag_mulVec_apply A hoff x idx] at hrow
          have hidx0 : x idx = 0 := ih k (Nat.lt_succ_self k) (by omega)
          have h0 : 0 < idx.1 := by dsimp [idx]; omega
          have hprev : (⟨idx.1 - 1, by omega⟩ : Fin M) = ⟨M - 1 - (k + 1), by omega⟩ :=
            Fin.ext (by dsimp [idx]; omega)
          have hnext : (if h : idx.1 + 1 < M then x ⟨idx.1 + 1, h⟩ else 0) = 0 := by
            split_ifs with h1
            · cases k with
              | zero => dsimp [idx] at h1; omega
              | succ k' =>
                rw [show (⟨idx.1 + 1, h1⟩ : Fin M) = ⟨M - 1 - k', by omega⟩ from
                  Fin.ext (by dsimp [idx]; omega)]
                exact ih k' (by omega) (by omega)
            · rfl
          simp only [hidx0, mul_zero, hnext, h0, ↓reduceDIte, hprev] at hrow; simpa using hrow
    funext i
    exact (show (⟨M - 1 - (M - 1 - i.1), by omega⟩ : Fin M) = i from Fin.ext (by dsimp; omega)) ▸
      hdown (M - 1 - i.1) (by omega)

/-- Boundary-value uniqueness for `evenHalfMatrix`: an eigenvector vanishing at the midpoint site
$M - 1$ must be identically zero. -/
theorem eq_zero_of_evenHalfMatrix_mulVec_of_last_eq_zero {M : ℕ} {R : Type*} [CommRing R]
    (b : Fin M → R) (Λ : R) {x : Fin M → R} (hx : evenHalfMatrix b *ᵥ x = Λ • x)
    (hlast : ∀ h : 0 < M, x ⟨M - 1, Nat.sub_lt h Nat.one_pos⟩ = 0) : x = 0 :=
  eq_zero_of_tridiag_mulVec_of_last_eq_zero (evenHalfMatrix b)
    (fun i j hij ↦ by rw [evenHalfMatrix_apply]; simp [hij]) Λ hx hlast

/-- Boundary-value uniqueness for `oddHalfMatrix`: an eigenvector vanishing at the midpoint site
$M - 1$ must be identically zero. -/
theorem eq_zero_of_oddHalfMatrix_mulVec_of_last_eq_zero {M : ℕ} {R : Type*} [CommRing R]
    (b : Fin M → R) (Λ : R) {y : Fin M → R} (hy : oddHalfMatrix b *ᵥ y = Λ • y)
    (hlast : ∀ h : 0 < M, y ⟨M - 1, Nat.sub_lt h Nat.one_pos⟩ = 0) : y = 0 :=
  eq_zero_of_tridiag_mulVec_of_last_eq_zero (oddHalfMatrix b)
    (fun i j hij ↦ by rw [oddHalfMatrix_apply]; simp [hij]) Λ hy hlast

/-- Disjointness of eigenvectors of `evenHalfMatrix b` and `oddHalfMatrix b` over any field of
characteristic $\ne 2$: the two half-chain matrices share no common eigenvalue for any potential
$b \in K^M$. -/
theorem disjoint_eigenvectors_evenHalfMatrix_oddHalfMatrix {M : ℕ} {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (b : Fin M → K) (Λ : K) {x y : Fin M → K}
    (hx : evenHalfMatrix b *ᵥ x = Λ • x) (hy : oddHalfMatrix b *ᵥ y = Λ • y)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) : False := by
  by_cases hM : M = 0
  · subst hM; exact hx0 (funext fun i ↦ Fin.elim0 i)
  · have hMpos : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM
    have hdiff : evenHalfMatrix b = oddHalfMatrix b - (2 : K) • cornerProj M :=
      eq_sub_of_add_eq' (eq_add_of_sub_eq (oddHalfMatrix_sub_evenHalfMatrix b)).symm
    have hsym : y ⬝ᵥ (oddHalfMatrix b *ᵥ x) = Λ * (y ⬝ᵥ x) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, oddHalfMatrix_transpose, hy,
        smul_dotProduct, smul_eq_mul]
    have hbil : Λ * (y ⬝ᵥ x) =
        Λ * (y ⬝ᵥ x) - 2 * (y ⟨M - 1, by omega⟩ * x ⟨M - 1, by omega⟩) := by
      calc Λ * (y ⬝ᵥ x) = y ⬝ᵥ (evenHalfMatrix b *ᵥ x) := by rw [hx, dotProduct_smul, smul_eq_mul]
        _ = y ⬝ᵥ (oddHalfMatrix b *ᵥ x) - 2 * (y ⬝ᵥ (cornerProj M *ᵥ x)) := by
              rw [hdiff, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
                smul_eq_mul]
        _ = _ := by rw [hsym, dotProduct_cornerProj_mulVec hMpos]
    have hprod : 2 * (y ⟨M - 1, by omega⟩ * x ⟨M - 1, by omega⟩) = 0 := by
      simpa using sub_eq_zero.mpr hbil.symm
    rcases mul_eq_zero.mp hprod with h2z | hyx
    · exact h2 h2z
    · rcases mul_eq_zero.mp hyx with hylast | hxlast
      · exact hy0 (eq_zero_of_oddHalfMatrix_mulVec_of_last_eq_zero b Λ hy fun _ ↦ hylast)
      · exact hx0 (eq_zero_of_evenHalfMatrix_mulVec_of_last_eq_zero b Λ hx fun _ ↦ hxlast)

/-- Characteristic polynomial form of spectral disjointness: `evenHalfMatrix b` and
`oddHalfMatrix b` have no common eigenvalue over any field of characteristic $\ne 2$. -/
theorem not_exists_common_root_charpoly_evenHalfMatrix_oddHalfMatrix {M : ℕ} {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (b : Fin M → K) :
    ¬ ∃ Λ : K, (evenHalfMatrix b).charpoly.IsRoot Λ ∧ (oddHalfMatrix b).charpoly.IsRoot Λ := by
  rintro ⟨Λ, hEv, hOd⟩
  obtain ⟨x, hx0, hx⟩ :=
    Matrix.exists_mulVec_eq_zero_iff.mpr ((Matrix.eval_charpoly _ Λ).symm.trans hEv)
  obtain ⟨y, hy0, hy⟩ :=
    Matrix.exists_mulVec_eq_zero_iff.mpr ((Matrix.eval_charpoly _ Λ).symm.trans hOd)
  exact disjoint_eigenvectors_evenHalfMatrix_oddHalfMatrix h2 b Λ
    ((scalar_sub_mulVec_eq_zero_iff _ _ _).mp hx)
    ((scalar_sub_mulVec_eq_zero_iff _ _ _).mp hy) hx0 hy0

/-- Nonvanishing of the resultant of the even and odd half-chain characteristic polynomials over
$\mathbb{C}$ for every complex potential $b \in \mathbb{C}^M$. -/
theorem resultant_charpoly_evenHalfMatrix_oddHalfMatrix_ne_zero {M : ℕ} (b : Fin M → ℂ) :
    (evenHalfMatrix b).charpoly.resultant (oddHalfMatrix b).charpoly ≠ 0 := fun hzero ↦
  not_exists_common_root_charpoly_evenHalfMatrix_oddHalfMatrix (by norm_num) b
    ((Polynomial.resultant_eq_zero_iff_exists_isRoot
      (Or.inl (Matrix.charpoly_monic _).ne_zero)).mp hzero)

/-- Coprimality of the even and odd half-chain characteristic polynomials over any field of
characteristic $\ne 2$. -/
theorem isCoprime_charpoly_evenHalfMatrix_oddHalfMatrix {M : ℕ} {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (b : Fin M → K) :
    IsCoprime (evenHalfMatrix b).charpoly (oddHalfMatrix b).charpoly := by
  rw [← Polynomial.isUnit_resultant_iff_isCoprime (Matrix.charpoly_monic _), isUnit_iff_ne_zero]
  intro hres
  let ι : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  have h2' : (2 : AlgebraicClosure K) ≠ 0 := fun h ↦
    h2 (ι.injective (by rw [map_ofNat, map_zero]; exact h))
  have hmapEv : (evenHalfMatrix b).charpoly.map ι =
      (evenHalfMatrix (fun i ↦ ι (b i))).charpoly := by
    rw [← Matrix.charpoly_map, evenHalfMatrix_map]
  have hmapOd : (oddHalfMatrix b).charpoly.map ι =
      (oddHalfMatrix (fun i ↦ ι (b i))).charpoly := by
    rw [← Matrix.charpoly_map, oddHalfMatrix_map]
  have hres' : (evenHalfMatrix (fun i ↦ ι (b i))).charpoly.resultant
      (oddHalfMatrix (fun i ↦ ι (b i))).charpoly = 0 := by
    have hd1 : (evenHalfMatrix (fun i ↦ ι (b i))).charpoly.natDegree =
        (evenHalfMatrix b).charpoly.natDegree := by
      rw [Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim]
    have hd2 : (oddHalfMatrix (fun i ↦ ι (b i))).charpoly.natDegree =
        (oddHalfMatrix b).charpoly.natDegree := by
      rw [Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim]
    rw [hd1, hd2, ← hmapEv, ← hmapOd, Polynomial.resultant_map_map, hres, map_zero]
  exact not_exists_common_root_charpoly_evenHalfMatrix_oddHalfMatrix h2' (fun i ↦ ι (b i))
    ((Polynomial.resultant_eq_zero_iff_exists_isRoot
      (Or.inl (Matrix.charpoly_monic _).ne_zero)).mp hres')

end Papers.arxiv_1404_4325
