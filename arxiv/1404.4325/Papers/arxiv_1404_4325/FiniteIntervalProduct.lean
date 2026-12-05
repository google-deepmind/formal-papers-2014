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

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_1404_4325.FreeProduct
public import Papers.arxiv_1404_4325.HalfChainInterlacing

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Finite-Interval Eigenvalue Product Identity and Coulomb Energy

Inverse spectral uniqueness of the potential from the half-chain characteristic polynomials,
constancy of the universal resultant polynomial $Q_M(b)$, Theorem 2.2
$\prod_{m,n=1}^M (\mu_m - \nu_n) = 2^M (-1)^{M(M+1)/2}$ (both over $\mathbb{C}$ and for real even
potentials $\prod_{m,n} (\lambda_{2m-1} - \lambda_{2n}) = 2^M (-1)^{M(M+1)/2}$), and the
two-dimensional logarithmic Coulomb energy identity, proved under standard Lean axioms.

## Main declarations

- `eq_of_charpoly_evenHalfMatrix_oddHalfMatrix_eq`, `univEvenCharpoly`, `univOddCharpoly`,
  `univEigenProdPoly`, `aeval_univEigenProdPoly_eq_resultant`,
  `aeval_univEigenProdPoly_eq_prod_roots_sub`: inverse spectral uniqueness and universal
  polynomial representation of the eigenvalue difference product.
- `univEigenProdPoly_const`, `resultant_charpoly_evenHalfMatrix_oddHalfMatrix_eq`,
  `prod_roots_sub_evenHalfMatrix_oddHalfMatrix_eq_free`,
  `prod_roots_sub_evenHalfMatrix_oddHalfMatrix`, `prod_eigenvalues_even_odd`: Theorem 2.2 and
  its real specialization.
- `coulomb_energy_of_abs_prod_eq`, `coulomb_energy_of_prod_eq`,
  `coulomb_energy_of_evenPotential`: two-dimensional Coulomb energy identity.

## Source correspondence

Corresponds to Section 1 (Eq. (1.4)) and Section 2 (unnumbered Remark items (1)–(3), Theorem 2.2 /
Eq. (2.11), Eq. (2.12), and Eq. (2.16)) of `main.tex`
(`arXiv:1404.4325v1`).
-/

public section

noncomputable section

open scoped BigOperators Matrix
open Polynomial

namespace Papers.arxiv_1404_4325

/-! ### 1. Inverse Spectral Uniqueness and Universal Resultant Polynomial -/

private lemma centerMatrix_charmatrix_submatrix_castSucc {k : ℕ} {R : Type*} [CommRing R]
    (b : Fin (k + 1) → R) :
    (centerMatrix b).charmatrix.submatrix Fin.castSucc Fin.castSucc =
      (centerMatrix (fun i : Fin k ↦ b i.castSucc)).charmatrix := by
  apply Matrix.ext; intro i j
  simp only [Matrix.submatrix_apply, Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply, RingHom.mapMatrix_apply, Matrix.map_apply, centerMatrix_apply,
    Fin.castSucc_inj, Fin.val_castSucc]

private lemma neg_one_pow_add_self {R : Type*} [Ring R] (n : ℕ) : (-1 : R) ^ (n + n) = 1 := by
  rw [← two_mul, pow_mul]; norm_num

private lemma charpoly_centerMatrix_succ {k : ℕ} {R : Type*} [CommRing R]
    (b : Fin (k + 1) → R) (d : R) :
    (centerMatrix (Function.update b (Fin.last k) (b (Fin.last k) + d))).charpoly =
      (centerMatrix b).charpoly -
        Polynomial.C d * (centerMatrix (fun i : Fin k ↦ b i.castSucc)).charpoly := by
  let A := (centerMatrix (Function.update b (Fin.last k) (b (Fin.last k) + d))).charmatrix
  let B := (centerMatrix b).charmatrix
  have hA : A = B.updateRow (Fin.last k)
      (B (Fin.last k) + Pi.single (Fin.last k) (-Polynomial.C d)) := by
    ext i j; by_cases hi : i = Fin.last k
    · subst hi; rw [Matrix.updateRow_self, Pi.add_apply, Pi.single_apply]
      by_cases hj : j = Fin.last k
      · subst hj; simp [A, B, Matrix.charmatrix_apply_eq, centerMatrix_apply]; ring
      · simp [A, B, centerMatrix_apply, Ne.symm hj, hj]
    · rw [Matrix.updateRow_ne hi]; by_cases hij : i = j
      · subst hij; simp [A, B, Matrix.charmatrix_apply_eq, centerMatrix_apply, hi]
      · simp [A, B, centerMatrix_apply, hij]
  rw [Matrix.charpoly, Matrix.charpoly]; change A.det = B.det - Polynomial.C d * _
  rw [hA, Matrix.det_updateRow_add, Matrix.updateRow_eq_self]
  have hdet : (B.updateRow (Fin.last k) (Pi.single (Fin.last k) (-Polynomial.C d))).det =
      -Polynomial.C d * (centerMatrix (fun i : Fin k ↦ b i.castSucc)).charpoly := by
    rw [Matrix.det_succ_row _ (Fin.last k), Finset.sum_eq_single (Fin.last k)]
    · rw [Matrix.updateRow_self, Pi.single_eq_same, neg_one_pow_add_self, one_mul]
      have hsub : (B.updateRow (Fin.last k) (Pi.single (Fin.last k) (-Polynomial.C d))).submatrix
          (Fin.last k).succAbove (Fin.last k).succAbove =
          (centerMatrix (fun i : Fin k ↦ b i.castSucc)).charmatrix := by
        rw [← centerMatrix_charmatrix_submatrix_castSucc b]
        apply Matrix.ext; intro i j
        rw [Matrix.submatrix_apply, Matrix.updateRow_ne (Fin.succAbove_ne (Fin.last k) i)]
        simp [B]
      rw [hsub, Matrix.charpoly]
    · intro j _ hj; rw [Matrix.updateRow_self, Pi.single_eq_of_ne hj]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdet]; ring

private lemma charpoly_centerMatrix_add_smul_cornerProj {k : ℕ} {R : Type*} [CommRing R]
    (b : Fin (k + 1) → R) (d : R) :
    (centerMatrix b + d • cornerProj (k + 1)).charpoly =
      (centerMatrix b).charpoly -
        Polynomial.C d * (centerMatrix (fun i : Fin k ↦ b i.castSucc)).charpoly := by
  have hEq : centerMatrix b + d • cornerProj (k + 1) =
      centerMatrix (Function.update b (Fin.last k) (b (Fin.last k) + d)) := by
    ext i j; rw [Matrix.add_apply, Matrix.smul_apply, centerMatrix_apply, centerMatrix_apply,
      cornerProj_apply]
    by_cases hij : i = j
    · subst hij; by_cases hi : i = Fin.last k
      · subst hi; simp
      · have hne : (i : ℕ) ≠ k := fun h ↦ hi (Fin.ext h)
        simp [hi, hne]
    · have hnot : ¬ ((i : ℕ) + 1 = k + 1 ∧ (j : ℕ) + 1 = k + 1) :=
        fun ⟨hi, hj⟩ ↦ hij (Fin.ext (by omega))
      simp only [hij, ↓reduceIte, hnot]
      by_cases h1 : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i <;>
        by_cases hi : i = Fin.last k
      · subst hi; simp
      · simp [h1]
      · simp [h1]
      · simp [h1]
  rw [hEq, charpoly_centerMatrix_succ]

private lemma charmatrix_apply_ne_local {n : Type*} [Fintype n] [DecidableEq n] {R : Type*}
    [CommRing R] (A : Matrix n n R) {i j : n} (h : i ≠ j) :
    A.charmatrix i j = -Polynomial.C (A i j) := by
  rw [Matrix.charmatrix_apply, Matrix.diagonal_apply_ne _ h, zero_sub]

private lemma centerMatrix_charpoly_succ_succ {k : ℕ} {R : Type*} [CommRing R]
    (b : Fin (k + 2) → R) :
    (centerMatrix b).charpoly =
      (Polynomial.X - Polynomial.C (b (Fin.last (k + 1)))) *
          (centerMatrix (fun i : Fin (k + 1) ↦ b i.castSucc)).charpoly -
        (centerMatrix (fun i : Fin k ↦ b i.castSucc.castSucc)).charpoly := by
  set M := (centerMatrix b).charmatrix
  rw [Matrix.charpoly, Matrix.det_succ_row M (Fin.last (k + 1))]
  let last : Fin (k + 2) := Fin.last (k + 1); let pen : Fin (k + 2) := (Fin.last k).castSucc
  have hne : last ≠ pen := fun h ↦ by have := congrArg Fin.val h; simp [last, pen] at this
  have hpen_last : pen.succAbove (Fin.last k) = last :=
    Fin.ext (by simp [last, pen, Fin.succAbove])
  have hc_lp : (pen : ℕ) + 1 = last := by simp [last, pen]
  rw [← Finset.sum_subset (Finset.subset_univ ({last, pen} : Finset (Fin (k + 2)))),
    Finset.sum_pair hne]
  · have hdiag : (-1 : R[X]) ^ ((last : ℕ) + (last : ℕ)) * M last last *
        (M.submatrix last.succAbove last.succAbove).det =
        (Polynomial.X - Polynomial.C (b last)) *
          (centerMatrix (fun i : Fin (k + 1) ↦ b i.castSucc)).charpoly := by
      rw [neg_one_pow_add_self, one_mul, show last.succAbove = Fin.castSucc from Fin.succAbove_last,
        centerMatrix_charmatrix_submatrix_castSucc b, Matrix.charpoly]
      simp [M, Matrix.charmatrix_apply_eq, centerMatrix_apply]
    have hoff : (-1 : R[X]) ^ ((last : ℕ) + (pen : ℕ)) * M last pen *
        (M.submatrix last.succAbove pen.succAbove).det =
        -(centerMatrix (fun i : Fin k ↦ b i.castSucc.castSucc)).charpoly := by
      have hs : (-1 : R[X]) ^ ((last : ℕ) + (pen : ℕ)) = -1 := by
        rw [show (last : ℕ) + (pen : ℕ) = 2 * k + 1 by simp [last, pen]; omega, pow_succ, pow_mul]
        norm_num
      have hMlp : M last pen = 1 := by
        change (centerMatrix b).charmatrix last pen = 1
        rw [charmatrix_apply_ne_local _ hne, centerMatrix_apply]; simp [hne, hc_lp]
      set N := M.submatrix last.succAbove pen.succAbove
      have hdetN : N.det = (centerMatrix (fun i : Fin k ↦ b i.castSucc.castSucc)).charpoly := by
        rw [Matrix.det_succ_column N (Fin.last k), Finset.sum_eq_single (Fin.last k)]
        · have hNll : N (Fin.last k) (Fin.last k) = 1 := by
            have h1 : last.succAbove (Fin.last k) = pen := Fin.ext (by simp [last, pen])
            change (centerMatrix b).charmatrix (last.succAbove (Fin.last k))
              (pen.succAbove (Fin.last k)) = 1
            rw [h1, hpen_last, charmatrix_apply_ne_local _ hne.symm, centerMatrix_apply]
            simp [hne.symm, hc_lp]
          have hsub2 : N.submatrix (Fin.last k).succAbove (Fin.last k).succAbove =
              (centerMatrix (fun i : Fin k ↦ b i.castSucc.castSucc)).charmatrix := by
            rw [← centerMatrix_charmatrix_submatrix_castSucc (fun i : Fin (k + 1) ↦ b i.castSucc),
              ← centerMatrix_charmatrix_submatrix_castSucc b]
            apply Matrix.ext; intro i j
            have hi : last.succAbove ((Fin.last k).succAbove i) = i.castSucc.castSucc :=
              Fin.ext (by simp [last])
            have hj : pen.succAbove ((Fin.last k).succAbove j) = j.castSucc.castSucc := by
              ext; simp only [Fin.succAbove, pen, Fin.val_castSucc]
              simp [Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_last j)]
            change (centerMatrix b).charmatrix (last.succAbove ((Fin.last k).succAbove i))
              (pen.succAbove ((Fin.last k).succAbove j)) = _
            rw [hi, hj]; rfl
          rw [neg_one_pow_add_self, one_mul, hNll, one_mul, hsub2, Matrix.charpoly]
        · intro i _ hi
          have h1 : last.succAbove i = i.castSucc := by simp [last]
          have hne' : i.castSucc ≠ last := fun h ↦ by
            have := congrArg Fin.val h; simp [last] at this; omega
          have hnot : ¬ ((i : ℕ) + 1 = last ∨ (last : ℕ) + 1 = i) := by
            rintro (h | h)
            · exact hi (Fin.ext (by simp [last] at h ⊢; omega))
            · simp [last] at h; omega
          have hN0 : N i (Fin.last k) = 0 := by
            change (centerMatrix b).charmatrix (last.succAbove i) (pen.succAbove (Fin.last k)) = 0
            rw [h1, hpen_last, charmatrix_apply_ne_local _ hne', centerMatrix_apply]
            simp [hne', hnot]
          rw [hN0, mul_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hs, hMlp, hdetN]; ring
    rw [hdiag, hoff]; ring
  · intro j _ hj
    have hjl : last ≠ j := fun h ↦ hj (by simp [h])
    have hjp : pen ≠ j := fun h ↦ hj (by simp [h])
    have hnot : ¬ ((last : ℕ) + 1 = j ∨ (j : ℕ) + 1 = last) := by
      rintro (h | h)
      · simp [last] at h; omega
      · exact hjp (Fin.ext (by simp [last, pen] at h ⊢; omega))
    have hM0 : M last j = 0 := by
      change (centerMatrix b).charmatrix last j = 0
      rw [charmatrix_apply_ne_local _ hjl, centerMatrix_apply]; simp [hjl, hnot]
    change (-1 : R[X]) ^ ((last : ℕ) + (j : ℕ)) * M last j * _ = 0
    rw [hM0, mul_zero, zero_mul]

private lemma eq_of_centerMatrix_charpoly_pair_eq {R : Type*} [CommRing R] :
    ∀ {k : ℕ} {b b' : Fin (k + 1) → R},
      (centerMatrix b).charpoly = (centerMatrix b').charpoly →
      (centerMatrix (fun i : Fin k ↦ b i.castSucc)).charpoly =
        (centerMatrix (fun i : Fin k ↦ b' i.castSucc)).charpoly →
      b = b'
  | 0, b, b', h1, _ => by
    have heval := congrArg (fun p ↦ p.eval 0) h1
    have hdet : ∀ c : Fin 1 → R, (centerMatrix c).charpoly.eval 0 = -c 0 := fun c ↦ by
      rw [Matrix.eval_charpoly, Matrix.det_fin_one]; simp [centerMatrix_apply]
    rw [hdet b, hdet b', neg_inj] at heval; funext i; fin_cases i; exact heval
  | k + 1, b, b', h1, h2 => by
    rw [centerMatrix_charpoly_succ_succ b, centerMatrix_charpoly_succ_succ b', h2] at h1
    set P := (centerMatrix (fun i : Fin (k + 1) ↦ b' i.castSucc)).charpoly
    set Q := (centerMatrix (fun i : Fin k ↦ b i.castSucc.castSucc)).charpoly
    set Q' := (centerMatrix (fun i : Fin k ↦ b' i.castSucc.castSucc)).charpoly
    have hdiff : Polynomial.C (b' (Fin.last (k + 1)) - b (Fin.last (k + 1))) * P = Q - Q' := by
      have : (Polynomial.X - Polynomial.C (b (Fin.last (k + 1)))) * P -
          (Polynomial.X - Polynomial.C (b' (Fin.last (k + 1)))) * P = Q - Q' := by
        linear_combination h1
      simpa [← sub_mul, map_sub] using this
    have hcoeff := congrArg (fun p ↦ p.coeff (k + 1)) hdiff
    by_cases hnt : Nontrivial R
    · have hP1 : P.coeff (k + 1) = 1 :=
        (show P.natDegree = k + 1 by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]) ▸
          (Matrix.charpoly_monic _).leadingCoeff
      have hQ0 : Q.coeff (k + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega)
      have hQ'0 : Q'.coeff (k + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega)
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_sub, hP1, mul_one, hQ0, hQ'0,
        sub_zero] at hcoeff
      have hlast : b (Fin.last (k + 1)) = b' (Fin.last (k + 1)) := (sub_eq_zero.mp hcoeff).symm
      have hQeq : Q = Q' := by
        rw [hlast, sub_self, map_zero, zero_mul] at hdiff; exact sub_eq_zero.mp hdiff.symm
      have hinit := eq_of_centerMatrix_charpoly_pair_eq h2 hQeq
      funext i; exact Fin.lastCases hlast (fun j ↦ congrFun hinit j) i
    · rw [not_nontrivial_iff_subsingleton] at hnt; exact Subsingleton.elim _ _

/-- Inverse spectral uniqueness: the pair of characteristic polynomials of `evenHalfMatrix b` and
`oddHalfMatrix b` uniquely determines the potential $b \in K^M$ over any field of characteristic
$\ne 2$. -/
theorem eq_of_charpoly_evenHalfMatrix_oddHalfMatrix_eq {M : ℕ} {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) {b b' : Fin M → K}
    (hEv : (evenHalfMatrix b).charpoly = (evenHalfMatrix b').charpoly)
    (hOd : (oddHalfMatrix b).charpoly = (oddHalfMatrix b').charpoly) : b = b' := by
  cases M with
  | zero => funext i; exact Fin.elim0 i
  | succ k =>
    have hEvF : ∀ c : Fin (k + 1) → K, (evenHalfMatrix c).charpoly =
        (centerMatrix c).charpoly + (centerMatrix (fun i : Fin k ↦ c i.castSucc)).charpoly :=
      fun c ↦ by
        rw [evenHalfMatrix_eq_center_sub, sub_eq_add_neg, ← neg_one_smul K (cornerProj (k + 1)),
          charpoly_centerMatrix_add_smul_cornerProj]; simp
    have hOdF : ∀ c : Fin (k + 1) → K, (oddHalfMatrix c).charpoly =
        (centerMatrix c).charpoly - (centerMatrix (fun i : Fin k ↦ c i.castSucc)).charpoly :=
      fun c ↦ by
        rw [oddHalfMatrix_eq_center_add, ← one_smul K (cornerProj (k + 1)),
          charpoly_centerMatrix_add_smul_cornerProj]; simp
    rw [hEvF b, hEvF b'] at hEv; rw [hOdF b, hOdF b'] at hOd
    have h2C : Polynomial.C (2 : K) ≠ 0 := Polynomial.C_ne_zero.mpr h2
    have hsum : Polynomial.C (2 : K) * (centerMatrix b).charpoly =
        Polynomial.C (2 : K) * (centerMatrix b').charpoly := by
      rw [map_ofNat, two_mul, two_mul]; linear_combination hEv + hOd
    have hsub : Polynomial.C (2 : K) * (centerMatrix (fun i : Fin k ↦ b i.castSucc)).charpoly =
        Polynomial.C (2 : K) * (centerMatrix (fun i : Fin k ↦ b' i.castSucc)).charpoly := by
      rw [map_ofNat, two_mul, two_mul]; linear_combination hEv - hOd
    exact eq_of_centerMatrix_charpoly_pair_eq (mul_left_cancel₀ h2C hsum)
      (mul_left_cancel₀ h2C hsub)

/-- Universal characteristic polynomial of `evenHalfMatrix` over
$\mathbb{Z}[b_0, \dots, b_{M-1}]$. -/
def univEvenCharpoly (M : ℕ) : (MvPolynomial (Fin M) ℤ)[X] :=
  (evenHalfMatrix (MvPolynomial.X : Fin M → MvPolynomial (Fin M) ℤ)).charpoly

/-- Definitional formula for `univEvenCharpoly`. -/
theorem univEvenCharpoly_def (M : ℕ) :
    univEvenCharpoly M =
      (evenHalfMatrix (MvPolynomial.X : Fin M → MvPolynomial (Fin M) ℤ)).charpoly := by rfl

/-- Universal characteristic polynomial of `oddHalfMatrix` over
$\mathbb{Z}[b_0, \dots, b_{M-1}]$. -/
def univOddCharpoly (M : ℕ) : (MvPolynomial (Fin M) ℤ)[X] :=
  (oddHalfMatrix (MvPolynomial.X : Fin M → MvPolynomial (Fin M) ℤ)).charpoly

/-- Definitional formula for `univOddCharpoly`. -/
theorem univOddCharpoly_def (M : ℕ) :
    univOddCharpoly M =
      (oddHalfMatrix (MvPolynomial.X : Fin M → MvPolynomial (Fin M) ℤ)).charpoly := by rfl

/-- Universal multivariate polynomial $Q_M(b) \in \mathbb{Z}[b_0, \dots, b_{M-1}]$ representing
$\prod_{m,n} (\mu_m - \nu_n)$ as the resultant of `univEvenCharpoly M` and `univOddCharpoly M`. -/
def univEigenProdPoly (M : ℕ) : MvPolynomial (Fin M) ℤ :=
  (univEvenCharpoly M).resultant (univOddCharpoly M)

/-- Definitional formula for `univEigenProdPoly`. -/
theorem univEigenProdPoly_def (M : ℕ) :
    univEigenProdPoly M = (univEvenCharpoly M).resultant (univOddCharpoly M) := by rfl

/-- Specialization of `univEvenCharpoly M` under evaluation at $b : \mathrm{Fin}\,M \to R$. -/
theorem univEvenCharpoly_map_aeval {M : ℕ} {R : Type*} [CommRing R] (b : Fin M → R) :
    (univEvenCharpoly M).map (MvPolynomial.aeval b).toRingHom = (evenHalfMatrix b).charpoly := by
  rw [univEvenCharpoly_def, ← Matrix.charpoly_map, evenHalfMatrix_map]; simp

/-- Specialization of `univOddCharpoly M` under evaluation at $b : \mathrm{Fin}\,M \to R$. -/
theorem univOddCharpoly_map_aeval {M : ℕ} {R : Type*} [CommRing R] (b : Fin M → R) :
    (univOddCharpoly M).map (MvPolynomial.aeval b).toRingHom = (oddHalfMatrix b).charpoly := by
  rw [univOddCharpoly_def, ← Matrix.charpoly_map, oddHalfMatrix_map]; simp

/-- Evaluation of `univEigenProdPoly M` at $b : \mathrm{Fin}\,M \to R$ equals the resultant of the
even and odd half-chain characteristic polynomials. -/
theorem aeval_univEigenProdPoly_eq_resultant {M : ℕ} {R : Type*} [CommRing R] (b : Fin M → R) :
    MvPolynomial.aeval b (univEigenProdPoly M) =
      (evenHalfMatrix b).charpoly.resultant (oddHalfMatrix b).charpoly := by
  by_cases hnt : Nontrivial R
  · rw [univEigenProdPoly_def]
    change (MvPolynomial.aeval b).toRingHom
      (Polynomial.resultant (univEvenCharpoly M) (univOddCharpoly M)
        (univEvenCharpoly M).natDegree (univOddCharpoly M).natDegree) = _
    rw [← Polynomial.resultant_map_map, univEvenCharpoly_map_aeval, univOddCharpoly_map_aeval]
    have h1 : (univEvenCharpoly M).natDegree = (evenHalfMatrix b).charpoly.natDegree := by
      rw [univEvenCharpoly_def, Matrix.charpoly_natDegree_eq_dim,
        Matrix.charpoly_natDegree_eq_dim]
    have h2 : (univOddCharpoly M).natDegree = (oddHalfMatrix b).charpoly.natDegree := by
      rw [univOddCharpoly_def, Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim]
    rw [h1, h2]
  · rw [not_nontrivial_iff_subsingleton] at hnt; exact Subsingleton.elim _ _

/-- Polynomial representation $\prod_{m,n} (\mu_m - \nu_n) = Q_M(b)$ over $\mathbb{C}$ for any
complex potential $b \in \mathbb{C}^M$. -/
theorem aeval_univEigenProdPoly_eq_prod_roots_sub {M : ℕ} (b : Fin M → ℂ) :
    MvPolynomial.aeval b (univEigenProdPoly M) =
      (((evenHalfMatrix b).charpoly.roots ×ˢ (oddHalfMatrix b).charpoly.roots).map
        fun pq ↦ pq.1 - pq.2).prod := by
  rw [aeval_univEigenProdPoly_eq_resultant]
  exact Polynomial.resultant_eq_prod_roots_sub _ _
    (Matrix.charpoly_monic _) (Matrix.charpoly_monic _)
    (IsAlgClosed.splits _) (IsAlgClosed.splits _)

private lemma resultant_evenHalfMatrix_oddHalfMatrix_ofReal_cast {M : ℕ} (b : Fin M → ℝ) :
    (evenHalfMatrix (fun i ↦ (b i : ℂ))).charpoly.resultant
        (oddHalfMatrix (fun i ↦ (b i : ℂ))).charpoly =
      (((evenHalfMatrix b).charpoly.resultant (oddHalfMatrix b).charpoly : ℝ) : ℂ) := by
  have hEv : (evenHalfMatrix (fun i ↦ (b i : ℂ))).charpoly =
      (evenHalfMatrix b).charpoly.map (algebraMap ℝ ℂ) := by
    rw [← Matrix.charpoly_map, evenHalfMatrix_map]; rfl
  have hOd : (oddHalfMatrix (fun i ↦ (b i : ℂ))).charpoly =
      (oddHalfMatrix b).charpoly.map (algebraMap ℝ ℂ) := by
    rw [← Matrix.charpoly_map, oddHalfMatrix_map]; rfl
  have hd1 : (evenHalfMatrix (fun i ↦ (b i : ℂ))).charpoly.natDegree =
      (evenHalfMatrix b).charpoly.natDegree := by
    rw [Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim]
  have hd2 : (oddHalfMatrix (fun i ↦ (b i : ℂ))).charpoly.natDegree =
      (oddHalfMatrix b).charpoly.natDegree := by
    rw [Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim]
  change Polynomial.resultant _ _ _ _ = _
  rw [hd1, hd2, hEv, hOd, Polynomial.resultant_map_map]; rfl

private lemma prod_map_sub_product {M : ℕ} {R : Type*} [CommRing R] (f g : Fin M → R) :
    ((Finset.univ.val.map f ×ˢ Finset.univ.val.map g).map fun pq ↦ pq.1 - pq.2).prod =
      ∏ m : Fin M, ∏ n : Fin M, (f m - g n) := by
  have h : ∀ (s t : Multiset (Fin M)),
      ((s.map f ×ˢ t.map g).map fun pq ↦ pq.1 - pq.2).prod =
        (s.map fun m ↦ (t.map fun n ↦ f m - g n).prod).prod := fun s t ↦ by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.cons_product, Multiset.map_add, Multiset.prod_add,
        Multiset.map_map, Multiset.prod_cons, Function.comp_def, ih]
  exact h Finset.univ.val Finset.univ.val

private lemma roots_prod_X_sub_C_fin {M : ℕ} {K : Type*} [Field K] (f : Fin M → K) :
    (∏ m : Fin M, (Polynomial.X - Polynomial.C (f m))).roots = Finset.univ.val.map f := by
  classical
  have h : ∀ s : Finset (Fin M),
      (∏ m ∈ s, (Polynomial.X - Polynomial.C (f m))).roots = s.val.map f := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have h1 : Polynomial.X - Polynomial.C (f a) ≠ 0 := Polynomial.X_sub_C_ne_zero _
      have h2 : (∏ m ∈ s, (Polynomial.X - Polynomial.C (f m))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
      rw [Finset.prod_insert ha, Polynomial.roots_mul (mul_ne_zero h1 h2),
        Polynomial.roots_X_sub_C, ih, Finset.insert_val_of_notMem ha, Multiset.map_cons]
      rfl
  exact h Finset.univ

/-- Bridge identifying the complex resultant of a real potential
$b : \mathrm{Fin}\,M \to \mathbb{R}$ with the double product of the sorted Hermitian eigenvalues
$\mu_m - \nu_n$. -/
theorem resultant_charpoly_evenHalfMatrix_oddHalfMatrix_ofReal {M : ℕ} (b : Fin M → ℝ) :
    (evenHalfMatrix (fun i ↦ (b i : ℂ))).charpoly.resultant
        (oddHalfMatrix (fun i ↦ (b i : ℂ))).charpoly =
      ((∏ m : Fin M, ∏ n : Fin M,
        ((isHermitian_evenHalfMatrix_real b).eigenvaluesInc
            (Fin.cast (Fintype.card_fin M).symm m) -
          (isHermitian_oddHalfMatrix_real b).eigenvaluesInc
            (Fin.cast (Fintype.card_fin M).symm n)) : ℝ) : ℂ) := by
  rw [resultant_evenHalfMatrix_oddHalfMatrix_ofReal_cast]; congr 1
  set hEv := isHermitian_evenHalfMatrix_real b; set hOd := isHermitian_oddHalfMatrix_real b
  rw [Polynomial.resultant_eq_prod_roots_sub _ _ (Matrix.charpoly_monic _)
    (Matrix.charpoly_monic _) hEv.splits_charpoly hOd.splits_charpoly,
    roots_charpoly_hermitian_eq_map_eigenvaluesInc hEv,
    roots_charpoly_hermitian_eq_map_eigenvaluesInc hOd, prod_map_sub_product]

/-! ### 2. Constancy of $Q_M(b)$, Theorem 2.2, and Coulomb Energy -/

private lemma mvPolynomial_eval_const_of_forall_ne_zero :
    ∀ {M : ℕ} (P : MvPolynomial (Fin M) ℂ),
      (∀ b : Fin M → ℂ, MvPolynomial.eval b P ≠ 0) →
      ∀ b b' : Fin M → ℂ, MvPolynomial.eval b P = MvPolynomial.eval b' P
  | 0, _, _, b, b' => by have h : b = b' := funext fun i ↦ Fin.elim0 i; rw [h]
  | M + 1, P, hP, b, b' => by
    let x := b 0; let x' := b' 0; let c := Fin.tail b; let c' := Fin.tail b'
    have hstep1 : MvPolynomial.eval (Fin.cons x c) P = MvPolynomial.eval (Fin.cons x' c) P := by
      let q : ℂ[X] := (MvPolynomial.finSuccEquiv ℂ M P).map (MvPolynomial.eval c)
      have hq_eval : ∀ z : ℂ, q.eval z = MvPolynomial.eval (Fin.cons z c) P := fun z ↦
        (MvPolynomial.eval_eq_eval_mv_eval' c z P).symm
      have hq_deg : q.natDegree = 0 := by
        by_contra hdeg
        obtain ⟨z, hz⟩ := IsAlgClosed.exists_root q
          (fun h0 ↦ hdeg (by rw [Polynomial.natDegree, h0]; rfl))
        exact hP (Fin.cons z c) (by rw [← hq_eval z]; exact hz)
      have hq_c : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
      rw [← hq_eval x, ← hq_eval x', hq_c, Polynomial.eval_C, Polynomial.eval_C]
    have hstep2 : MvPolynomial.eval (Fin.cons x' c) P = MvPolynomial.eval (Fin.cons x' c') P := by
      let Q : MvPolynomial (Fin M) ℂ :=
        (MvPolynomial.finSuccEquiv ℂ M P).eval (MvPolynomial.C x')
      have hQ_eval : ∀ d : Fin M → ℂ,
          MvPolynomial.eval d Q = MvPolynomial.eval (Fin.cons x' d) P := fun d ↦ by
        rw [MvPolynomial.eval_eq_eval_mv_eval' d x' P, ← Polynomial.eval₂_eq_eval_map]
        dsimp only [Q]
        rw [Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id, MvPolynomial.eval_C]
      rw [← hQ_eval c, ← hQ_eval c']
      exact mvPolynomial_eval_const_of_forall_ne_zero Q
        (fun d ↦ by rw [hQ_eval d]; exact hP _) c c'
    rw [← Fin.cons_self_tail b, ← Fin.cons_self_tail b', hstep1, hstep2]

/-- Constancy of the universal eigenvalue product polynomial $Q_M(b)$ on $\mathbb{C}^M$: since
$Q_M(b)$ has no complex zeros by spectral disjointness, $Q_M(b) = Q_M(b')$ for all
$b, b' \in \mathbb{C}^M$. -/
theorem univEigenProdPoly_const {M : ℕ} (b b' : Fin M → ℂ) :
    MvPolynomial.aeval b (univEigenProdPoly M) = MvPolynomial.aeval b' (univEigenProdPoly M) := by
  let P : MvPolynomial (Fin M) ℂ := MvPolynomial.map (algebraMap ℤ ℂ) (univEigenProdPoly M)
  have heval : ∀ c : Fin M → ℂ,
      MvPolynomial.eval c P = MvPolynomial.aeval c (univEigenProdPoly M) := fun c ↦ by
    rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
  rw [← heval b, ← heval b']
  refine mvPolynomial_eval_const_of_forall_ne_zero P (fun c ↦ ?_) b b'
  rw [heval c, aeval_univEigenProdPoly_eq_resultant]
  exact resultant_charpoly_evenHalfMatrix_oddHalfMatrix_ne_zero c

/-- Potential-independence of the resultant of `evenHalfMatrix b` and `oddHalfMatrix b` over
$\mathbb{C}$. -/
theorem resultant_charpoly_evenHalfMatrix_oddHalfMatrix_eq {M : ℕ} (b b' : Fin M → ℂ) :
    (evenHalfMatrix b).charpoly.resultant (oddHalfMatrix b).charpoly =
      (evenHalfMatrix b').charpoly.resultant (oddHalfMatrix b').charpoly := by
  rw [← aeval_univEigenProdPoly_eq_resultant b, ← aeval_univEigenProdPoly_eq_resultant b']
  exact univEigenProdPoly_const b b'

/-- Reduction of the complex eigenvalue difference product $\prod_{m,n} (\mu_m - \nu_n)$ for an
arbitrary complex potential $b \in \mathbb{C}^M$ to the free potential $b_j = 2$. -/
theorem prod_roots_sub_evenHalfMatrix_oddHalfMatrix_eq_free {M : ℕ} (b : Fin M → ℂ) :
    (((evenHalfMatrix b).charpoly.roots ×ˢ (oddHalfMatrix b).charpoly.roots).map
      fun pq ↦ pq.1 - pq.2).prod =
    (((evenHalfMatrix (fun _ : Fin M ↦ (2 : ℂ))).charpoly.roots ×ˢ
      (oddHalfMatrix (fun _ : Fin M ↦ (2 : ℂ))).charpoly.roots).map
      fun pq ↦ pq.1 - pq.2).prod := by
  rw [← aeval_univEigenProdPoly_eq_prod_roots_sub b,
    ← aeval_univEigenProdPoly_eq_prod_roots_sub (fun _ ↦ (2 : ℂ))]
  exact univEigenProdPoly_const b (fun _ ↦ 2)

/-- Parameterized complex eigenvalue product identity: given the free-chain resultant at
$b_j = 2$, the product $\prod_{m,n} (\mu_m - \nu_n)$ equals $2^M (-1)^{M(M+1)/2}$ for every
complex potential $b \in \mathbb{C}^M$. -/
theorem prod_roots_sub_evenHalfMatrix_oddHalfMatrix_of_free {M : ℕ}
    (hfree : (evenHalfMatrix (fun _ : Fin M ↦ (2 : ℂ))).charpoly.resultant
        (oddHalfMatrix (fun _ : Fin M ↦ (2 : ℂ))).charpoly =
      (2 : ℂ) ^ M * (-1 : ℂ) ^ (M * (M + 1) / 2))
    (b : Fin M → ℂ) :
    (((evenHalfMatrix b).charpoly.roots ×ˢ (oddHalfMatrix b).charpoly.roots).map
      fun pq ↦ pq.1 - pq.2).prod = (2 : ℂ) ^ M * (-1 : ℂ) ^ (M * (M + 1) / 2) := by
  rw [← aeval_univEigenProdPoly_eq_prod_roots_sub b, aeval_univEigenProdPoly_eq_resultant b,
    resultant_charpoly_evenHalfMatrix_oddHalfMatrix_eq b (fun _ ↦ 2), hfree]

/-- Bridge from an explicit root factorization of the free half-chain characteristic polynomials
at $b_j = 2$ and the free-chain trigonometric product value to the general complex identity
$\prod_{m,n} (\mu_m - \nu_n) = 2^M (-1)^{M(M+1)/2}$. -/
theorem prod_roots_sub_evenHalfMatrix_oddHalfMatrix_of_free_roots {M : ℕ}
    {μ₀ ν₀ : Fin M → ℝ}
    (hμ₀ : (evenHalfMatrix (fun _ : Fin M ↦ (2 : ℝ))).charpoly =
      ∏ m : Fin M, (Polynomial.X - Polynomial.C (μ₀ m)))
    (hν₀ : (oddHalfMatrix (fun _ : Fin M ↦ (2 : ℝ))).charpoly =
      ∏ n : Fin M, (Polynomial.X - Polynomial.C (ν₀ n)))
    (hprod : ∏ m : Fin M, ∏ n : Fin M, (μ₀ m - ν₀ n) =
      (2 : ℝ) ^ M * (-1 : ℝ) ^ (M * (M + 1) / 2))
    (b : Fin M → ℂ) :
    (((evenHalfMatrix b).charpoly.roots ×ˢ (oddHalfMatrix b).charpoly.roots).map
      fun pq ↦ pq.1 - pq.2).prod = (2 : ℂ) ^ M * (-1 : ℂ) ^ (M * (M + 1) / 2) := by
  apply prod_roots_sub_evenHalfMatrix_oddHalfMatrix_of_free
  have hreal : (evenHalfMatrix (fun _ : Fin M ↦ (2 : ℝ))).charpoly.resultant
      (oddHalfMatrix (fun _ : Fin M ↦ (2 : ℝ))).charpoly =
      (2 : ℝ) ^ M * (-1 : ℝ) ^ (M * (M + 1) / 2) := by
    rw [Polynomial.resultant_eq_prod_roots_sub _ _
      (Matrix.charpoly_monic _) (Matrix.charpoly_monic _)
      (isHermitian_evenHalfMatrix_real _).splits_charpoly
      (isHermitian_oddHalfMatrix_real _).splits_charpoly,
      hμ₀, hν₀, roots_prod_X_sub_C_fin, roots_prod_X_sub_C_fin, prod_map_sub_product]
    exact hprod
  have hcast := resultant_evenHalfMatrix_oddHalfMatrix_ofReal_cast (fun _ : Fin M ↦ (2 : ℝ))
  simp only [Complex.ofReal_ofNat] at hcast
  rw [hcast, hreal]; push_cast; rfl

/-- Real even-potential specialization of the eigenvalue product identity: given the free-chain
factorization and trigonometric product, the sorted eigenvalues of `chainSchrodingerMatrix v`
satisfy $\prod_{m,n} (\lambda_{2m-1} - \lambda_{2n}) = 2^M (-1)^{M(M+1)/2}$. -/
theorem prod_eigenvalues_even_odd_of_free_roots {M : ℕ}
    {μ₀ ν₀ : Fin M → ℝ}
    (hμ₀ : (evenHalfMatrix (fun _ : Fin M ↦ (2 : ℝ))).charpoly =
      ∏ m : Fin M, (Polynomial.X - Polynomial.C (μ₀ m)))
    (hν₀ : (oddHalfMatrix (fun _ : Fin M ↦ (2 : ℝ))).charpoly =
      ∏ n : Fin M, (Polynomial.X - Polynomial.C (ν₀ n)))
    (hprod : ∏ m : Fin M, ∏ n : Fin M, (μ₀ m - ν₀ n) =
      (2 : ℝ) ^ M * (-1 : ℝ) ^ (M * (M + 1) / 2))
    {v : Fin (2 * M) → ℝ} (hv : IsEvenPotential v) :
    ∏ m : Fin M, ∏ n : Fin M,
      ((isHermitian_chainSchrodingerMatrix_real v).eigenvaluesInc
          (Fin.cast (Fintype.card_fin (2 * M)).symm ⟨2 * m.1, by omega⟩) -
        (isHermitian_chainSchrodingerMatrix_real v).eigenvaluesInc
          (Fin.cast (Fintype.card_fin (2 * M)).symm ⟨2 * n.1 + 1, by omega⟩)) =
      (2 : ℝ) ^ M * (-1 : ℝ) ^ (M * (M + 1) / 2) := by
  set b : Fin M → ℝ := fun i ↦ v ⟨i.1, by omega⟩ + 2
  have h1 : ∀ m n : Fin M,
      (isHermitian_chainSchrodingerMatrix_real v).eigenvaluesInc
          (Fin.cast (Fintype.card_fin (2 * M)).symm ⟨2 * m.1, by omega⟩) -
        (isHermitian_chainSchrodingerMatrix_real v).eigenvaluesInc
          (Fin.cast (Fintype.card_fin (2 * M)).symm ⟨2 * n.1 + 1, by omega⟩) =
      (isHermitian_evenHalfMatrix_real b).eigenvaluesInc
          (Fin.cast (Fintype.card_fin M).symm m) -
        (isHermitian_oddHalfMatrix_real b).eigenvaluesInc
          (Fin.cast (Fintype.card_fin M).symm n) := fun m n ↦ by
    rw [eigenvaluesInc_chainSchrodingerMatrix_two_mul hv m,
      eigenvaluesInc_chainSchrodingerMatrix_two_mul_add_one hv n]
  simp_rw [h1]
  have hC := prod_roots_sub_evenHalfMatrix_oddHalfMatrix_of_free_roots hμ₀ hν₀ hprod
    (fun i ↦ (b i : ℂ))
  rw [← aeval_univEigenProdPoly_eq_prod_roots_sub, aeval_univEigenProdPoly_eq_resultant,
    resultant_charpoly_evenHalfMatrix_oddHalfMatrix_ofReal b] at hC
  exact Complex.ofReal_injective (by simpa using hC)

private lemma free_charpoly_even_fin (M : ℕ) :
    (evenHalfMatrix (fun _ : Fin M ↦ (2 : ℝ))).charpoly =
      ∏ m : Fin M,
        (Polynomial.X -
          Polynomial.C (realDispersion (unperturbedMomentum (2 * M) (2 * m.1 + 1)))) := by
  rw [charpoly_evenHalfMatrix_two_real M]
  refine (Finset.prod_bij (fun (m : Fin M) _ ↦ m.1 + 1)
    (fun m _ ↦ Finset.mem_Icc.mpr ⟨by omega, by have := m.2; omega⟩)
    (fun a _ b _ h ↦ Fin.ext (by omega))
    (fun k hk ↦ ⟨⟨k - 1, by
        have := (Finset.mem_Icc.mp hk).1; have := (Finset.mem_Icc.mp hk).2; omega⟩,
      Finset.mem_univ _, by dsimp; have := (Finset.mem_Icc.mp hk).1; omega⟩)
    (fun m _ ↦ by rfl)).symm

private lemma free_charpoly_odd_fin (M : ℕ) :
    (oddHalfMatrix (fun _ : Fin M ↦ (2 : ℝ))).charpoly =
      ∏ n : Fin M,
        (Polynomial.X -
          Polynomial.C (realDispersion (unperturbedMomentum (2 * M) (2 * n.1 + 2)))) := by
  rw [charpoly_oddHalfMatrix_two_real M]
  refine (Finset.prod_bij (fun (n : Fin M) _ ↦ n.1 + 1)
    (fun n _ ↦ Finset.mem_Icc.mpr ⟨by omega, by have := n.2; omega⟩)
    (fun a _ b _ h ↦ Fin.ext (by omega))
    (fun k hk ↦ ⟨⟨k - 1, by
        have := (Finset.mem_Icc.mp hk).1; have := (Finset.mem_Icc.mp hk).2; omega⟩,
      Finset.mem_univ _, by dsimp; have := (Finset.mem_Icc.mp hk).1; omega⟩)
    (fun n _ ↦ by rfl)).symm

private lemma free_dispersion_double_product_fin (M : ℕ) :
    ∏ m : Fin M, ∏ n : Fin M,
      (realDispersion (unperturbedMomentum (2 * M) (2 * m.1 + 1)) -
        realDispersion (unperturbedMomentum (2 * M) (2 * n.1 + 2))) =
      (2 : ℝ) ^ M * (-1 : ℝ) ^ (M * (M + 1) / 2) := by
  calc ∏ m : Fin M, ∏ n : Fin M,
        (realDispersion (unperturbedMomentum (2 * M) (2 * m.1 + 1)) -
          realDispersion (unperturbedMomentum (2 * M) (2 * n.1 + 2)))
      = ∏ k ∈ Finset.Icc 1 M, ∏ l ∈ Finset.Icc 1 M,
          (realDispersion (unperturbedMomentum (2 * M) (2 * k - 1)) -
            realDispersion (unperturbedMomentum (2 * M) (2 * l))) := by
        refine Finset.prod_bij (fun (m : Fin M) _ ↦ m.1 + 1)
          (fun m _ ↦ Finset.mem_Icc.mpr ⟨by omega, by have := m.2; omega⟩)
          (fun a _ b _ h ↦ Fin.ext (by omega))
          (fun k hk ↦ ⟨⟨k - 1, by
              have := (Finset.mem_Icc.mp hk).1; have := (Finset.mem_Icc.mp hk).2; omega⟩,
            Finset.mem_univ _, by dsimp; have := (Finset.mem_Icc.mp hk).1; omega⟩)
          fun m _ ↦ ?_
        refine Finset.prod_bij (fun (n : Fin M) _ ↦ n.1 + 1)
          (fun n _ ↦ Finset.mem_Icc.mpr ⟨by omega, by have := n.2; omega⟩)
          (fun a _ b _ h ↦ Fin.ext (by omega))
          (fun l hl ↦ ⟨⟨l - 1, by
              have := (Finset.mem_Icc.mp hl).1; have := (Finset.mem_Icc.mp hl).2; omega⟩,
            Finset.mem_univ _, by dsimp; have := (Finset.mem_Icc.mp hl).1; omega⟩)
          fun n _ ↦ by
            rw [show 2 * (m.1 + 1) - 1 = 2 * m.1 + 1 by omega,
              show 2 * (n.1 + 1) = 2 * n.1 + 2 by omega]
    _ = (2 : ℝ) ^ M * (-1 : ℝ) ^ (M * (M + 1) / 2) := free_dispersion_double_product M

/-- **Theorem 2.2 (Eq. (2.11))**: for every $M \in \mathbb{N}$ and arbitrary complex potential
$b : \mathrm{Fin}\,M \to \mathbb{C}$, the product of differences between the complex eigenvalues of
$H^{(ev)}(b)$ and $H^{(od)}(b)$ satisfies
$\prod_{m=1}^M \prod_{n=1}^M (\mu_m - \nu_n) = 2^M (-1)^{M(M+1)/2}$. -/
theorem prod_roots_sub_evenHalfMatrix_oddHalfMatrix {M : ℕ} (b : Fin M → ℂ) :
    (((evenHalfMatrix b).charpoly.roots ×ˢ (oddHalfMatrix b).charpoly.roots).map
      fun pq ↦ pq.1 - pq.2).prod = (2 : ℂ) ^ M * (-1 : ℂ) ^ (M * (M + 1) / 2) :=
  prod_roots_sub_evenHalfMatrix_oddHalfMatrix_of_free_roots
    (free_charpoly_even_fin M) (free_charpoly_odd_fin M)
    (free_dispersion_double_product_fin M) b

/-- **Main finite-interval identity (Eq. (1.4))**: for every $M \in \mathbb{N}$ and every real
even potential $v : \mathrm{Fin}\,(2M) \to \mathbb{R}$, the ordered eigenvalues of
`chainSchrodingerMatrix v` satisfy
$\prod_{m=1}^M \prod_{n=1}^M (\lambda_{2m-1} - \lambda_{2n}) = 2^M (-1)^{M(M+1)/2}$. -/
theorem prod_eigenvalues_even_odd {M : ℕ} {v : Fin (2 * M) → ℝ} (hv : IsEvenPotential v) :
    ∏ m : Fin M, ∏ n : Fin M,
      ((isHermitian_chainSchrodingerMatrix_real v).eigenvaluesInc
          (Fin.cast (Fintype.card_fin (2 * M)).symm ⟨2 * m.1, by omega⟩) -
        (isHermitian_chainSchrodingerMatrix_real v).eigenvaluesInc
          (Fin.cast (Fintype.card_fin (2 * M)).symm ⟨2 * n.1 + 1, by omega⟩)) =
      (2 : ℝ) ^ M * (-1 : ℝ) ^ (M * (M + 1) / 2) :=
  prod_eigenvalues_even_odd_of_free_roots
    (free_charpoly_even_fin M) (free_charpoly_odd_fin M)
    (free_dispersion_double_product_fin M) hv

/-- Two-dimensional logarithmic Coulomb energy identity from the absolute product constraint
$\left|\prod_{m,n} (\mu_m - \nu_n)\right| = 2^M$: all pairs satisfy $\mu_m \ne \nu_n$ and
$-\sum_{m,n} \ln |\mu_m - \nu_n| = -M \ln 2$. -/
theorem coulomb_energy_of_abs_prod_eq {M : ℕ} {μ ν : Fin M → ℝ}
    (habs : |∏ m : Fin M, ∏ n : Fin M, (μ m - ν n)| = (2 : ℝ) ^ M) :
    (∀ m n : Fin M, μ m ≠ ν n) ∧
      -∑ m : Fin M, ∑ n : Fin M, Real.log |μ m - ν n| = -(M : ℝ) * Real.log 2 := by
  have hprod_ne : ∏ m : Fin M, ∏ n : Fin M, (μ m - ν n) ≠ 0 := fun h0 ↦ by
    rw [h0, abs_zero] at habs; linarith [show (0 : ℝ) < (2 : ℝ) ^ M by positivity]
  have hne : ∀ m n : Fin M, μ m ≠ ν n := fun m n hmn ↦
    hprod_ne (Finset.prod_eq_zero (Finset.mem_univ m)
      (Finset.prod_eq_zero (Finset.mem_univ n) (sub_eq_zero.mpr hmn)))
  refine ⟨hne, ?_⟩
  have hlog : ∑ m : Fin M, ∑ n : Fin M, Real.log |μ m - ν n| = (M : ℝ) * Real.log 2 := by
    simp_rw [show ∀ m : Fin M, ∑ n : Fin M, Real.log |μ m - ν n| =
        Real.log (∏ n : Fin M, |μ m - ν n|) from fun m ↦
      (Real.log_prod fun n _ ↦ abs_ne_zero.mpr (sub_ne_zero.mpr (hne m n))).symm]
    rw [← Real.log_prod fun m _ ↦ Finset.prod_ne_zero_iff.mpr fun n _ ↦
      abs_ne_zero.mpr (sub_ne_zero.mpr (hne m n))]
    simp only [← Finset.abs_prod, habs, Real.log_pow]
  linarith

/-- Two-dimensional logarithmic Coulomb energy identity directly from the signed product identity
$\prod_{m,n} (\mu_m - \nu_n) = 2^M (-1)^{M(M+1)/2}$. -/
theorem coulomb_energy_of_prod_eq {M : ℕ} {μ ν : Fin M → ℝ}
    (hprod : ∏ m : Fin M, ∏ n : Fin M, (μ m - ν n) =
      (2 : ℝ) ^ M * (-1 : ℝ) ^ (M * (M + 1) / 2)) :
    (∀ m n : Fin M, μ m ≠ ν n) ∧
      -∑ m : Fin M, ∑ n : Fin M, Real.log |μ m - ν n| = -(M : ℝ) * Real.log 2 := by
  apply coulomb_energy_of_abs_prod_eq; rw [hprod, abs_mul, abs_pow, abs_pow]; norm_num

/-- **Coulomb energy identity (Eq. (2.16))**: for any real even potential
$v : \mathrm{Fin}\,(2M) \to \mathbb{R}$, the eigenvalues of `chainSchrodingerMatrix v` satisfy
$-\sum_{m=1}^M \sum_{n=1}^M \ln |\lambda_{2m-1} - \lambda_{2n}| = -M \ln 2$. -/
theorem coulomb_energy_of_evenPotential {M : ℕ} {v : Fin (2 * M) → ℝ} (hv : IsEvenPotential v) :
    -∑ m : Fin M, ∑ n : Fin M, Real.log
      |(isHermitian_chainSchrodingerMatrix_real v).eigenvaluesInc
          (Fin.cast (Fintype.card_fin (2 * M)).symm ⟨2 * m.1, by omega⟩) -
        (isHermitian_chainSchrodingerMatrix_real v).eigenvaluesInc
          (Fin.cast (Fintype.card_fin (2 * M)).symm ⟨2 * n.1 + 1, by omega⟩)| =
      -(M : ℝ) * Real.log 2 :=
  (coulomb_energy_of_prod_eq (prod_eigenvalues_even_odd hv)).2

end Papers.arxiv_1404_4325
