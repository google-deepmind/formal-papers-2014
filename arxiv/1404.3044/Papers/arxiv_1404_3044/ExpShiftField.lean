module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Maohua Li, Jingsong He, "The wronskian solution of the constrained discrete KP hierarchy",
arXiv:1404.3044 (v1), https://arxiv.org/abs/1404.3044 (DOI: 10.1016/j.cnsns.2015.10.021).
Original paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Papers.arxiv_1404_3044.Wronskian
public import TauCeti.RingTheory.Derivation.Localization

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Exponential-Shift Differential-Difference Field and Analytic Exponential Realization

This module constructs both the abstract differential-difference field of formal exponential modes
and its genuine analytic realization on real-valued functions $\mathbb{Z} \times \mathbb{R}^3
\to \mathbb{R}$, as used in Section 2 (eqs. (2.9)–(2.10)) and Section 4 of
Li–He (`arXiv:1404.3044v1`):

1. **Algebraic exponential-shift field (`ExpShiftField ι`)**: the field of rational functions
   `FractionRing (MvPolynomial ι ℝ)` whose generators `expGen i` represent the algebraically
   independent formal exponential modes
   $$E_i(n; t) = (1 + z_i)^n \exp\!\left(c_i + \sum_{l \ge 1} t_l z_i^l\right).$$
2. **Shift automorphism (`expShiftAut z hz`) and time derivations (`expTimeDeriv z l`)**:
   for parameters $z : \iota \to \mathbb{R}$ with $1 + z_i \neq 0$, the discrete shift
   $\Lambda(E_i) = (1 + z_i) E_i$ extends to a field automorphism of `ExpShiftField ι` fixing
   $\mathbb{R}$, satisfying $\Delta(E_i) = z_i E_i$ and $\Delta^*(E_i^{-1}) = z_i E_i^{-1}$
   (eq. (2.10)). The derivations $\partial_{t_l}(E_i) = z_i^l E_i$ extend uniquely to
   `ExpShiftField ι`, vanish on $\mathbb{R}$, commute with `expShiftAut` and with one another, and
   satisfy $\partial_{t_l} f = \Delta^l f$ (eq. (3.5)) on $\mathbb{R}$-linear
   combinations of `expGen i`.
3. **Algebraic Wronskian nonvanishing**: `wronskian_expGen` factors the $\Delta$-Wronskian of
   `expGen` as the Vandermonde determinant times $\prod_j E_j$, establishing nonvanishing whenever
   $z$ is injective on the chosen modes, together with explicit $2 \times 2$ Wronskian formulas
   matching Section 4 (eq. (4.5)).
4. **Genuine analytic exponential realization (`expFun`, `expBasisFun`)**: realizes the formal modes
   as actual functions $(n, x, y, t_3) \mapsto (1 + z)^n \exp(c + z x + z^2 y + z^3 t_3)$ on
   $\mathbb{Z} \times \mathbb{R}^3 \to \mathbb{R}$, verifies the discrete shift/adjoint relations
   and partial derivatives (`HasDerivAt`) wrt $(x, y, t_3)$, constructs the evaluation ring
   homomorphisms `expEvalAt`, `expEvalSeq`, and `expEvalFun` intertwining `mvShift`,
   `mvTimeDeriv`, and `wronskian`, and proves $\mathbb{R}$-linear independence
   (`linearIndependent_expFun`, `linearIndependent_expBasisFun`) as well as global nonvanishing of
   the reduced Section 4 denominator (`wronskian_seqShiftAut_two_expFun_pair_neg`).

## Main declarations

* `Papers.«arxiv-1404.3044».ExpShiftField`, `Papers.«arxiv-1404.3044».expGen`,
  `Papers.«arxiv-1404.3044».algebraicIndependent_expGen`: abstract differential-difference field
  of formal exponential modes and algebraic independence.
* `Papers.«arxiv-1404.3044».mvShift`, `Papers.«arxiv-1404.3044».mvShiftEquiv`,
  `Papers.«arxiv-1404.3044».expShiftAlgAut`, `Papers.«arxiv-1404.3044».expShiftAut`: shift
  automorphisms on `MvPolynomial ι ℝ` and `ExpShiftField ι`, with
  `Papers.«arxiv-1404.3044».fwdDiff_expShiftAut_expGen` and
  `Papers.«arxiv-1404.3044».adjDiff_expShiftAut_expGen_inv`.
* `Papers.«arxiv-1404.3044».mvTimeDeriv`, `Papers.«arxiv-1404.3044».expTimeDeriv`: time
  derivations $\partial_{t_l}$ on `MvPolynomial ι ℝ` and `ExpShiftField ι`, commutation
  `Papers.«arxiv-1404.3044».expTimeDeriv_expShiftAut`, and linear $\Delta$-difference law
  `Papers.«arxiv-1404.3044».expTimeDeriv_eq_fwdDiff_iterate_of_mem_span`.
* `Papers.«arxiv-1404.3044».wronskian_expGen`, `Papers.«arxiv-1404.3044».wronskian_expGen_ne_zero`,
  `Papers.«arxiv-1404.3044».wronskian_fin_two_expGen_add`,
  `Papers.«arxiv-1404.3044».wronskian_fin_two_expGen_pair_ne_zero`: Vandermonde factorization and
  Wronskian nonvanishing in `ExpShiftField ι`.
* `Papers.«arxiv-1404.3044».expFun`, `Papers.«arxiv-1404.3044».expBasisFun`,
  `Papers.«arxiv-1404.3044».seqShiftAut`, `Papers.«arxiv-1404.3044».spaceTimeShiftAut`,
  `Papers.«arxiv-1404.3044».expEvalAt`, `Papers.«arxiv-1404.3044».expEvalSeq`,
  `Papers.«arxiv-1404.3044».expEvalFun`: analytic exponential modes, shift and derivative theorems
  (`Papers.«arxiv-1404.3044».hasDerivAt_expFun_update`,
  `Papers.«arxiv-1404.3044».expEvalAt_hasDerivAt_update`,
  `Papers.«arxiv-1404.3044».expEvalAt_div_hasDerivAt_update`), rational transfer
  (`Papers.«arxiv-1404.3044».expEvalAt_div_eq_of_eq`), linear independence
  (`Papers.«arxiv-1404.3044».linearIndependent_expFun`), and Section 4 concrete nonvanishing
  (`Papers.«arxiv-1404.3044».wronskian_seqShiftAut_two_expFun_pair_neg`,
  `Papers.«arxiv-1404.3044».wronskian_seqShiftAut_two_expFun_symmetric_neg`).

## Source correspondence

* Section 2 (eqs. (2.9)–(2.10)), Section 3 (eq. (3.5)), and Section 4 (eq. (4.5)) of
  `wronskian_solution_cdkpv25.tex` (`arXiv:1404.3044v1`).
-/

@[expose] public section

namespace Papers.arxiv_1404_3044

open Finset Matrix

section AlgebraicExpShiftField

/-- Abstract differential-difference field of formal exponential modes over $\mathbb{R}$, realized
as the field of fractions of the multivariate polynomial ring $\mathbb{R}[X_i \mid i \in \iota]$. -/
abbrev ExpShiftField (ι : Type*) : Type _ :=
  FractionRing (MvPolynomial ι ℝ)

/-- Formal exponential mode $E_i$ in `ExpShiftField ι`, corresponding to
$(1 + z_i)^n \exp(c_i + \sum_{l \ge 1} t_l z_i^l)$. -/
noncomputable def expGen {ι : Type*} (i : ι) : ExpShiftField ι :=
  algebraMap (MvPolynomial ι ℝ) (ExpShiftField ι) (MvPolynomial.X i)

/-- Definitional equation for `expGen`. -/
theorem expGen_def {ι : Type*} (i : ι) :
    expGen i = algebraMap (MvPolynomial ι ℝ) (ExpShiftField ι) (MvPolynomial.X i) :=
  rfl

@[simp]
theorem expGen_ne_zero {ι : Type*} (i : ι) : expGen i ≠ 0 := by
  rw [expGen_def, ne_eq, IsFractionRing.to_map_eq_zero_iff]
  exact MvPolynomial.X_ne_zero i

theorem expGen_injective (ι : Type*) : Function.Injective (expGen (ι := ι)) := by
  intro i j h
  rw [expGen_def, expGen_def] at h
  exact MvPolynomial.X_injective (IsFractionRing.injective (MvPolynomial ι ℝ) _ h)

/-- The formal exponential generators `expGen i` are algebraically independent over $\mathbb{R}$,
guaranteeing zero hidden algebraic relations in `ExpShiftField ι`. -/
theorem algebraicIndependent_expGen (ι : Type*) :
    AlgebraicIndependent ℝ (expGen (ι := ι)) := by
  change AlgebraicIndependent ℝ
    (IsScalarTower.toAlgHom ℝ (MvPolynomial ι ℝ) (ExpShiftField ι) ∘ MvPolynomial.X)
  exact (MvPolynomial.algebraicIndependent_X ι ℝ).map'
    (IsFractionRing.injective (MvPolynomial ι ℝ) (ExpShiftField ι))

/-- Polynomial shift $\mathbb{R}$-algebra endomorphism sending $X_i \mapsto (1 + z_i) X_i$. -/
noncomputable def mvShift {ι : Type*} (z : ι → ℝ) :
    MvPolynomial ι ℝ →ₐ[ℝ] MvPolynomial ι ℝ :=
  MvPolynomial.aeval fun i ↦ MvPolynomial.C (1 + z i) * MvPolynomial.X i

/-- Definitional equation for `mvShift`. -/
theorem mvShift_def {ι : Type*} (z : ι → ℝ) :
    mvShift z = MvPolynomial.aeval fun i ↦ MvPolynomial.C (1 + z i) * MvPolynomial.X i :=
  rfl

@[simp]
theorem mvShift_X {ι : Type*} (z : ι → ℝ) (i : ι) :
    mvShift z (MvPolynomial.X i) = MvPolynomial.C (1 + z i) * MvPolynomial.X i := by
  rw [mvShift_def, MvPolynomial.aeval_X]

theorem mvShift_C {ι : Type*} (z : ι → ℝ) (r : ℝ) :
    mvShift z (MvPolynomial.C r) = MvPolynomial.C r := by
  rw [mvShift_def, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]

/-- Polynomial shift $\mathbb{R}$-algebra automorphism $X_i \mapsto (1 + z_i) X_i$ when
$1 + z_i \neq 0$ for every $i \in \iota$. -/
noncomputable def mvShiftEquiv {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0) :
    MvPolynomial ι ℝ ≃ₐ[ℝ] MvPolynomial ι ℝ :=
  AlgEquiv.ofAlgHom (mvShift z)
    (MvPolynomial.aeval fun i ↦ MvPolynomial.C (1 + z i)⁻¹ * MvPolynomial.X i)
    (MvPolynomial.algHom_ext fun i ↦ by
      rw [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X,
        map_mul, mvShift_C, mvShift_X, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hz i),
        map_one, one_mul])
    (MvPolynomial.algHom_ext fun i ↦ by
      rw [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, mvShift_X, map_mul,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X,
        ← mul_assoc, ← map_mul, mul_inv_cancel₀ (hz i), map_one, one_mul])

/-- Definitional equation for `mvShiftEquiv` as a function. -/
theorem mvShiftEquiv_apply {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0)
    (p : MvPolynomial ι ℝ) :
    mvShiftEquiv z hz p = mvShift z p :=
  rfl

@[simp]
theorem mvShiftEquiv_symm_X {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0) (i : ι) :
    (mvShiftEquiv z hz).symm (MvPolynomial.X i) =
      MvPolynomial.C (1 + z i)⁻¹ * MvPolynomial.X i :=
  MvPolynomial.aeval_X _ i

@[simp]
theorem mvShiftEquiv_symm_C {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0) (r : ℝ) :
    (mvShiftEquiv z hz).symm (MvPolynomial.C r) = MvPolynomial.C r := by
  change (MvPolynomial.aeval fun i ↦ MvPolynomial.C (1 + z i)⁻¹ * MvPolynomial.X i)
    (MvPolynomial.C r) = _
  rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]

/-- Shift $\mathbb{R}$-algebra automorphism on `ExpShiftField ι` induced by
$E_i \mapsto (1 + z_i) E_i$. -/
noncomputable def expShiftAlgAut {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0) :
    ExpShiftField ι ≃ₐ[ℝ] ExpShiftField ι :=
  IsFractionRing.algEquivOfAlgEquiv (mvShiftEquiv z hz)

/-- Discrete shift ring automorphism $\Lambda$ on `ExpShiftField ι` sending
$E_i \mapsto (1 + z_i) E_i$ and fixing $\mathbb{R}$. -/
noncomputable def expShiftAut {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0) :
    ExpShiftField ι ≃+* ExpShiftField ι :=
  (expShiftAlgAut z hz).toRingEquiv

/-- Definitional equation for `expShiftAut`. -/
theorem expShiftAut_def {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0) :
    expShiftAut z hz = (expShiftAlgAut z hz).toRingEquiv :=
  rfl

theorem expShiftAut_algebraMap_poly {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0)
    (p : MvPolynomial ι ℝ) :
    expShiftAut z hz (algebraMap (MvPolynomial ι ℝ) (ExpShiftField ι) p) =
      algebraMap (MvPolynomial ι ℝ) (ExpShiftField ι) (mvShift z p) := by
  rw [expShiftAut_def]
  exact IsFractionRing.algEquivOfAlgEquiv_algebraMap (mvShiftEquiv z hz) p

theorem expShiftAut_symm_algebraMap_poly {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0)
    (p : MvPolynomial ι ℝ) :
    (expShiftAut z hz).symm (algebraMap (MvPolynomial ι ℝ) (ExpShiftField ι) p) =
      algebraMap (MvPolynomial ι ℝ) (ExpShiftField ι) ((mvShiftEquiv z hz).symm p) := by
  rw [expShiftAut_def]
  exact IsFractionRing.algEquivOfAlgEquiv_algebraMap (mvShiftEquiv z hz).symm p

@[simp]
theorem expShiftAut_algebraMap_real {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0) (c : ℝ) :
    expShiftAut z hz (algebraMap ℝ (ExpShiftField ι) c) =
      algebraMap ℝ (ExpShiftField ι) c := by
  rw [expShiftAut_def]
  exact (expShiftAlgAut z hz).commutes c

@[simp]
theorem expShiftAut_symm_algebraMap_real {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0)
    (c : ℝ) :
    (expShiftAut z hz).symm (algebraMap ℝ (ExpShiftField ι) c) =
      algebraMap ℝ (ExpShiftField ι) c := by
  rw [expShiftAut_def]
  exact (expShiftAlgAut z hz).symm.commutes c

@[simp]
theorem expShiftAut_expGen {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0) (i : ι) :
    expShiftAut z hz (expGen i) = algebraMap ℝ (ExpShiftField ι) (1 + z i) * expGen i := by
  rw [expGen_def, expShiftAut_algebraMap_poly, mvShift_X, map_mul,
    ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

@[simp]
theorem expShiftAut_symm_expGen {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0) (i : ι) :
    (expShiftAut z hz).symm (expGen i) =
      algebraMap ℝ (ExpShiftField ι) (1 + z i)⁻¹ * expGen i := by
  rw [expGen_def, expShiftAut_symm_algebraMap_poly, mvShiftEquiv_symm_X, map_mul,
    ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

theorem expShiftAut_symm_expGen_inv {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0) (i : ι) :
    (expShiftAut z hz).symm (expGen i)⁻¹ =
      algebraMap ℝ (ExpShiftField ι) (1 + z i) * (expGen i)⁻¹ := by
  rw [map_inv₀, expShiftAut_symm_expGen, mul_inv, ← map_inv₀, inv_inv, mul_comm]

/-- Integer power of `expShiftAut` fixes every real scalar. -/
@[simp]
theorem shiftAutZPow_expShiftAut_algebraMap_real {ι : Type*} (z : ι → ℝ)
    (hz : ∀ i, 1 + z i ≠ 0) (n : ℤ) (c : ℝ) :
    shiftAutZPow (expShiftAut z hz) n (algebraMap ℝ (ExpShiftField ι) c) =
      algebraMap ℝ (ExpShiftField ι) c := by
  have hpos : ∀ m : ℕ, ((expShiftAut z hz : RingAut (ExpShiftField ι)) ^ m)
      (algebraMap ℝ (ExpShiftField ι) c) = algebraMap ℝ (ExpShiftField ι) c := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [RingAut.coe_pow, Function.iterate_succ_apply', ← RingAut.coe_pow, ih,
        expShiftAut_algebraMap_real]
  have hneg : ∀ m : ℕ, shiftAutZPow (expShiftAut z hz) (-(m : ℤ))
      (algebraMap ℝ (ExpShiftField ι) c) = algebraMap ℝ (ExpShiftField ι) c := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hexp : -((m + 1 : ℕ) : ℤ) = (-1 : ℤ) + -(m : ℤ) := by omega
      rw [hexp, shiftAutZPow_add, ih, shiftAutZPow_neg_one, expShiftAut_symm_algebraMap_real]
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, shiftAutZPow_natCast]
    exact hpos m
  | negSucc m =>
    rw [Int.negSucc_eq, show -((m : ℤ) + 1) = -((m + 1 : ℕ) : ℤ) by omega]
    exact hneg (m + 1)

/-- Action of $\Lambda^n$ on `expGen i`: $\Lambda^n(E_i) = (1 + z_i)^n E_i$ for all
$n \in \mathbb{Z}$. -/
@[simp]
theorem shiftAutZPow_expShiftAut_expGen {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0)
    (n : ℤ) (i : ι) :
    shiftAutZPow (expShiftAut z hz) n (expGen i) =
      algebraMap ℝ (ExpShiftField ι) ((1 + z i) ^ n) * expGen i := by
  have hpos : ∀ m : ℕ, ((expShiftAut z hz : RingAut (ExpShiftField ι)) ^ m) (expGen i) =
      algebraMap ℝ (ExpShiftField ι) ((1 + z i) ^ m) * expGen i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [RingAut.coe_pow, Function.iterate_succ_apply', ← RingAut.coe_pow, ih, map_mul,
        expShiftAut_algebraMap_real, expShiftAut_expGen, pow_succ', map_mul]
      ring
  have hneg : ∀ m : ℕ, shiftAutZPow (expShiftAut z hz) (-(m : ℤ)) (expGen i) =
      algebraMap ℝ (ExpShiftField ι) (((1 + z i) ^ m)⁻¹) * expGen i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hexp : -((m + 1 : ℕ) : ℤ) = (-1 : ℤ) + -(m : ℤ) := by omega
      rw [hexp, shiftAutZPow_add, ih, shiftAutZPow_neg_one, map_mul,
        expShiftAut_symm_algebraMap_real, expShiftAut_symm_expGen, pow_succ', mul_inv, map_mul]
      ring
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, shiftAutZPow_natCast, zpow_natCast]
    exact hpos m
  | negSucc m =>
    rw [Int.negSucc_eq, show -((m : ℤ) + 1) = -((m + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    exact hneg (m + 1)

@[simp]
theorem fwdDiff_expShiftAut_algebraMap_real {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0)
    (c : ℝ) :
    fwdDiff (expShiftAut z hz) (algebraMap ℝ (ExpShiftField ι) c) = 0 := by
  rw [fwdDiff_def, expShiftAut_algebraMap_real, sub_self]

theorem fwdDiff_expShiftAut_const_mul {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0)
    (c : ℝ) (x : ExpShiftField ι) :
    fwdDiff (expShiftAut z hz) (algebraMap ℝ (ExpShiftField ι) c * x) =
      algebraMap ℝ (ExpShiftField ι) c * fwdDiff (expShiftAut z hz) x := by
  rw [fwdDiff_mul, fwdDiff_expShiftAut_algebraMap_real, expShiftAut_algebraMap_real, zero_mul,
    add_zero]

theorem fwdDiff_expShiftAut_iterate_const_mul {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0)
    (k : ℕ) (c : ℝ) (x : ExpShiftField ι) :
    (fwdDiff (expShiftAut z hz))^[k] (algebraMap ℝ (ExpShiftField ι) c * x) =
      algebraMap ℝ (ExpShiftField ι) c * (fwdDiff (expShiftAut z hz))^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, fwdDiff_expShiftAut_const_mul,
      Function.iterate_succ_apply' (f := fwdDiff (expShiftAut z hz))]

/-- Forward-difference identity on formal exponential modes: $\Delta(E_i) = z_i E_i$. -/
@[simp]
theorem fwdDiff_expShiftAut_expGen {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0) (i : ι) :
    fwdDiff (expShiftAut z hz) (expGen i) =
      algebraMap ℝ (ExpShiftField ι) (z i) * expGen i := by
  rw [fwdDiff_def, expShiftAut_expGen, map_add, map_one, add_mul, one_mul, add_sub_cancel_left]

/-- Iterated forward difference of a formal exponential mode: $\Delta^k(E_i) = z_i^k E_i$. -/
@[simp]
theorem fwdDiff_expShiftAut_iterate_expGen {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0)
    (k : ℕ) (i : ι) :
    (fwdDiff (expShiftAut z hz))^[k] (expGen i) =
      algebraMap ℝ (ExpShiftField ι) ((z i) ^ k) * expGen i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, fwdDiff_expShiftAut_const_mul,
      fwdDiff_expShiftAut_expGen, ← mul_assoc, ← map_mul, ← pow_succ]

/-- Adjoint-difference identity on inverse formal exponential modes:
$\Delta^*(E_i^{-1}) = z_i E_i^{-1}$. -/
@[simp]
theorem adjDiff_expShiftAut_expGen_inv {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0) (i : ι) :
    adjDiff (expShiftAut z hz) (expGen i)⁻¹ =
      algebraMap ℝ (ExpShiftField ι) (z i) * (expGen i)⁻¹ := by
  rw [adjDiff_def, expShiftAut_symm_expGen_inv, map_add, map_one, add_mul, one_mul,
    add_sub_cancel_left]

/-- Polynomial $\mathbb{R}$-derivation representing $\partial_{t_l}$ on `MvPolynomial ι ℝ`,
sending $X_i \mapsto z_i^l X_i$. -/
noncomputable def mvTimeDeriv {ι : Type*} (z : ι → ℝ) (l : ℕ) :
    Derivation ℝ (MvPolynomial ι ℝ) (MvPolynomial ι ℝ) :=
  MvPolynomial.mkDerivation ℝ fun i ↦ (z i) ^ l • MvPolynomial.X i

@[simp]
theorem mvTimeDeriv_X {ι : Type*} (z : ι → ℝ) (l : ℕ) (i : ι) :
    mvTimeDeriv z l (MvPolynomial.X i) = MvPolynomial.C ((z i) ^ l) * MvPolynomial.X i := by
  rw [mvTimeDeriv, MvPolynomial.mkDerivation_X, MvPolynomial.smul_eq_C_mul]

theorem mvTimeDeriv_C {ι : Type*} (z : ι → ℝ) (l : ℕ) (r : ℝ) :
    mvTimeDeriv z l (MvPolynomial.C r) = 0 :=
  MvPolynomial.derivation_C (mvTimeDeriv z l) r

/-- Parameter-indexed time derivation $\partial_{t_l}$ on `ExpShiftField ι` extending
$X_i \mapsto z_i^l X_i$, satisfying $\partial_{t_l}(E_i) = z_i^l E_i$ and vanishing on
$\mathbb{R}$. -/
noncomputable def expTimeDeriv {ι : Type*} (z : ι → ℝ) (l : ℕ) :
    Derivation ℤ (ExpShiftField ι) (ExpShiftField ι) :=
  (((Algebra.linearMap (MvPolynomial ι ℝ) (ExpShiftField ι)).compDer
    (mvTimeDeriv z l)).extendOfIsLocalization
      (nonZeroDivisors (MvPolynomial ι ℝ))).restrictScalars ℤ

theorem expTimeDeriv_algebraMap_poly {ι : Type*} (z : ι → ℝ) (l : ℕ)
    (p : MvPolynomial ι ℝ) :
    expTimeDeriv z l (algebraMap (MvPolynomial ι ℝ) (ExpShiftField ι) p) =
      algebraMap (MvPolynomial ι ℝ) (ExpShiftField ι) (mvTimeDeriv z l p) := by
  rw [expTimeDeriv, Derivation.restrictScalars_apply, Derivation.extendOfIsLocalization_algebraMap]
  rfl

/-- Every real scalar $c \in \mathbb{R}$ is a time constant: $\partial_{t_l}(c) = 0$. -/
@[simp]
theorem expTimeDeriv_algebraMap_real {ι : Type*} (z : ι → ℝ) (l : ℕ) (c : ℝ) :
    expTimeDeriv z l (algebraMap ℝ (ExpShiftField ι) c) = 0 := by
  rw [expTimeDeriv, Derivation.restrictScalars_apply, Derivation.map_algebraMap]

theorem expTimeDeriv_const_mul {ι : Type*} (z : ι → ℝ) (l : ℕ) (c : ℝ)
    (x : ExpShiftField ι) :
    expTimeDeriv z l (algebraMap ℝ (ExpShiftField ι) c * x) =
      algebraMap ℝ (ExpShiftField ι) c * expTimeDeriv z l x := by
  rw [Derivation.leibniz, expTimeDeriv_algebraMap_real, smul_eq_mul, smul_eq_mul, mul_zero,
    add_zero]

/-- Quotient rule for `expTimeDeriv` on rational expressions in `ExpShiftField ι`. -/
theorem expTimeDeriv_algebraMap_div {ι : Type*} (z : ι → ℝ) (l : ℕ)
    (p q : MvPolynomial ι ℝ) :
    expTimeDeriv z l
        (algebraMap (MvPolynomial ι ℝ) (ExpShiftField ι) p /
          algebraMap (MvPolynomial ι ℝ) (ExpShiftField ι) q) =
      algebraMap (MvPolynomial ι ℝ) (ExpShiftField ι)
          (mvTimeDeriv z l p * q - p * mvTimeDeriv z l q) /
        algebraMap (MvPolynomial ι ℝ) (ExpShiftField ι) (q ^ 2) := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    expTimeDeriv_algebraMap_poly, expTimeDeriv_algebraMap_poly, map_sub, map_mul, map_mul,
    map_pow, inv_pow, mul_comm (algebraMap (MvPolynomial ι ℝ) (ExpShiftField ι) q),
    mul_comm (algebraMap (MvPolynomial ι ℝ) (ExpShiftField ι) p), div_eq_mul_inv, mul_comm]

/-- Action of $\partial_{t_l}$ on `expGen i`: $\partial_{t_l}(E_i) = z_i^l E_i$. -/
@[simp]
theorem expTimeDeriv_expGen {ι : Type*} (z : ι → ℝ) (l : ℕ) (i : ι) :
    expTimeDeriv z l (expGen i) = algebraMap ℝ (ExpShiftField ι) ((z i) ^ l) * expGen i := by
  rw [expGen_def, expTimeDeriv_algebraMap_poly, mvTimeDeriv_X, map_mul,
    ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

/-- Commutation of time derivations and discrete shifts on `ExpShiftField ι`:
$\partial_{t_l}(\Lambda(x)) = \Lambda(\partial_{t_l}(x))$. -/
theorem expTimeDeriv_expShiftAut {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0) (l : ℕ)
    (x : ExpShiftField ι) :
    expTimeDeriv z l (expShiftAut z hz x) = expShiftAut z hz (expTimeDeriv z l x) := by
  let σ := expShiftAut z hz
  let D := expTimeDeriv z l
  let δ₁ : ExpShiftField ι → ExpShiftField ι := fun u ↦ σ.symm (D (σ u))
  have h₁ : ∀ u v, δ₁ (u * v) = u • δ₁ v + v • δ₁ u := fun u v ↦ by
    simp only [δ₁, map_mul, D.leibniz, smul_eq_mul, map_add, σ.symm_apply_apply]
  have h₂ : ∀ u v, D (u * v) = u • D v + v • D u := fun u v ↦ D.leibniz u v
  have hpoly : ∀ p : MvPolynomial ι ℝ,
      D (σ (algebraMap (MvPolynomial ι ℝ) (ExpShiftField ι) p)) =
        σ (D (algebraMap (MvPolynomial ι ℝ) (ExpShiftField ι) p)) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r =>
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
        expShiftAut_algebraMap_real, expTimeDeriv_algebraMap_real, map_zero]
    | add p q hp hq =>
      simp only [map_add, hp, hq]
    | mul_X p i hp =>
      have hx : D (σ (expGen i)) = σ (D (expGen i)) := by
        simp only [σ, D, expShiftAut_expGen, expTimeDeriv_const_mul, expTimeDeriv_expGen,
          map_mul, expShiftAut_algebraMap_real]
        ring
      simp only [map_mul, D.leibniz, smul_eq_mul, ← expGen_def, hp, hx, map_add]
  have hagree : ∀ p : MvPolynomial ι ℝ,
      δ₁ (algebraMap (MvPolynomial ι ℝ) (ExpShiftField ι) p) =
        D (algebraMap (MvPolynomial ι ℝ) (ExpShiftField ι) p) := fun p ↦ by
    simp only [δ₁, hpoly p, σ.symm_apply_apply]
  have heq := IsLocalization.eq_of_leibniz (nonZeroDivisors (MvPolynomial ι ℝ)) h₁ h₂ hagree
  exact σ.symm_apply_eq.mp (congrFun heq x)

theorem expTimeDeriv_expShiftAut_symm {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0) (l : ℕ)
    (x : ExpShiftField ι) :
    expTimeDeriv z l ((expShiftAut z hz).symm x) =
      (expShiftAut z hz).symm (expTimeDeriv z l x) := by
  have h := expTimeDeriv_expShiftAut z hz l ((expShiftAut z hz).symm x)
  rw [(expShiftAut z hz).apply_symm_apply] at h
  exact ((expShiftAut z hz).symm_apply_eq.mpr h).symm

theorem expTimeDeriv_fwdDiff {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0) (l : ℕ)
    (x : ExpShiftField ι) :
    expTimeDeriv z l (fwdDiff (expShiftAut z hz) x) =
      fwdDiff (expShiftAut z hz) (expTimeDeriv z l x) := by
  rw [fwdDiff_def, fwdDiff_def, map_sub, expTimeDeriv_expShiftAut]

theorem expTimeDeriv_fwdDiff_iterate {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0)
    (l k : ℕ) (x : ExpShiftField ι) :
    expTimeDeriv z l ((fwdDiff (expShiftAut z hz))^[k] x) =
      (fwdDiff (expShiftAut z hz))^[k] (expTimeDeriv z l x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', expTimeDeriv_fwdDiff, ih,
      Function.iterate_succ_apply' (f := fwdDiff (expShiftAut z hz))]

theorem expTimeDeriv_adjDiff {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0) (l : ℕ)
    (x : ExpShiftField ι) :
    expTimeDeriv z l (adjDiff (expShiftAut z hz) x) =
      adjDiff (expShiftAut z hz) (expTimeDeriv z l x) := by
  rw [adjDiff_def, adjDiff_def, map_sub, expTimeDeriv_expShiftAut_symm]

/-- Commutativity of the time derivations $\partial_{t_{l_1}}$ and $\partial_{t_{l_2}}$ on
`ExpShiftField ι`. -/
theorem expTimeDeriv_comm {ι : Type*} (z : ι → ℝ) (l₁ l₂ : ℕ) (x : ExpShiftField ι) :
    expTimeDeriv z l₁ (expTimeDeriv z l₂ x) = expTimeDeriv z l₂ (expTimeDeriv z l₁ x) := by
  let D₁ := expTimeDeriv z l₁
  let D₂ := expTimeDeriv z l₂
  let δ : ExpShiftField ι → ExpShiftField ι := fun u ↦ D₁ (D₂ u) - D₂ (D₁ u)
  have hleib : ∀ u v, δ (u * v) = u • δ v + v • δ u := fun u v ↦ by
    simp only [δ, D₁.leibniz, D₂.leibniz, map_add, smul_eq_mul]
    ring
  have hzero : ∀ u v, (0 : ExpShiftField ι → ExpShiftField ι) (u * v) =
      u • (0 : ExpShiftField ι → ExpShiftField ι) v +
        v • (0 : ExpShiftField ι → ExpShiftField ι) u := fun _ _ ↦ by
    simp
  have hpoly : ∀ p : MvPolynomial ι ℝ,
      δ (algebraMap (MvPolynomial ι ℝ) (ExpShiftField ι) p) = 0 := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r =>
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      simp only [δ, D₁, D₂, expTimeDeriv_algebraMap_real, map_zero, sub_self]
    | add p q hp hq =>
      simp only [δ, map_add, D₁, D₂] at hp hq ⊢
      linear_combination hp + hq
    | mul_X p i hp =>
      have hmul := hleib (algebraMap (MvPolynomial ι ℝ) (ExpShiftField ι) p) (expGen i)
      have hx : δ (expGen i) = 0 := by
        simp only [δ, D₁, D₂, expTimeDeriv_expGen, expTimeDeriv_const_mul]
        rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_comm ((z i) ^ l₁)]
        exact sub_self _
      rw [map_mul, ← expGen_def, hmul, hp, hx, smul_zero, smul_zero, add_zero]
  have heq := IsLocalization.eq_of_leibniz (nonZeroDivisors (MvPolynomial ι ℝ)) hleib hzero hpoly
  exact sub_eq_zero.mp (congrFun heq x)

/-- Linear $\Delta$-difference law on a single generator:
$\partial_{t_l}(E_i) = \Delta^l(E_i)$. -/
theorem expTimeDeriv_eq_fwdDiff_iterate_expGen {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0)
    (l : ℕ) (i : ι) :
    expTimeDeriv z l (expGen i) = (fwdDiff (expShiftAut z hz))^[l] (expGen i) := by
  rw [expTimeDeriv_expGen, fwdDiff_expShiftAut_iterate_expGen]

/-- Linear $\Delta$-difference law on any finite $\mathbb{R}$-linear combination of formal
exponential modes `expGen i`. -/
theorem expTimeDeriv_eq_fwdDiff_iterate_sum {ι κ : Type*} (z : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0)
    (l : ℕ) (s : Finset κ) (a : κ → ℝ) (idx : κ → ι) :
    expTimeDeriv z l (∑ j ∈ s, algebraMap ℝ (ExpShiftField ι) (a j) * expGen (idx j)) =
      (fwdDiff (expShiftAut z hz))^[l]
        (∑ j ∈ s, algebraMap ℝ (ExpShiftField ι) (a j) * expGen (idx j)) := by
  have hfwd_sum : ∀ (s' : Finset κ) (g : κ → ExpShiftField ι),
      fwdDiff (expShiftAut z hz) (∑ j ∈ s', g j) =
        ∑ j ∈ s', fwdDiff (expShiftAut z hz) (g j) := by
    intro s' g
    classical
    induction s' using Finset.induction_on with
    | empty => simp
    | insert k s' hk ihs =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, fwdDiff_add, ihs]
  have hsum_fwd : ∀ (m : ℕ) (g : κ → ExpShiftField ι),
      (fwdDiff (expShiftAut z hz))^[m] (∑ j ∈ s, g j) =
        ∑ j ∈ s, (fwdDiff (expShiftAut z hz))^[m] (g j) := by
    intro m g
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, hfwd_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Function.iterate_succ_apply']
  rw [map_sum, hsum_fwd]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [expTimeDeriv_const_mul, fwdDiff_expShiftAut_iterate_const_mul,
    expTimeDeriv_eq_fwdDiff_iterate_expGen]

/-- Linear $\Delta$-difference law on the $\mathbb{R}$-linear span of the formal exponential modes
`expGen i`. -/
theorem expTimeDeriv_eq_fwdDiff_iterate_of_mem_span {ι : Type*} (z : ι → ℝ)
    (hz : ∀ i, 1 + z i ≠ 0) (l : ℕ) {f : ExpShiftField ι}
    (hf : f ∈ Submodule.span ℝ (Set.range (expGen (ι := ι)))) :
    expTimeDeriv z l f = (fwdDiff (expShiftAut z hz))^[l] f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact expTimeDeriv_eq_fwdDiff_iterate_expGen z hz l i
  | zero =>
    have h0 : ∀ m, (fwdDiff (expShiftAut z hz))^[m] (0 : ExpShiftField ι) = 0 := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, fwdDiff_zero]
    rw [map_zero, h0]
  | add x y _ _ hx hy =>
    have hadd : ∀ m, (fwdDiff (expShiftAut z hz))^[m] (x + y) =
        (fwdDiff (expShiftAut z hz))^[m] x + (fwdDiff (expShiftAut z hz))^[m] y := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, fwdDiff_add,
          Function.iterate_succ_apply' (f := fwdDiff (expShiftAut z hz)),
          Function.iterate_succ_apply' (f := fwdDiff (expShiftAut z hz))]
    rw [map_add, hadd, hx, hy]
  | smul r x _ hx =>
    rw [Algebra.smul_def, expTimeDeriv_const_mul, fwdDiff_expShiftAut_iterate_const_mul, hx]

/-- Linear $\Delta$-difference law for a pair sum `expGen i + expGen j`. -/
theorem expTimeDeriv_eq_fwdDiff_iterate_expGen_add {ι : Type*} (z : ι → ℝ)
    (hz : ∀ i, 1 + z i ≠ 0) (l : ℕ) (i j : ι) :
    expTimeDeriv z l (expGen i + expGen j) =
      (fwdDiff (expShiftAut z hz))^[l] (expGen i + expGen j) := by
  have hi : expGen i ∈ Submodule.span ℝ (Set.range (expGen (ι := ι))) :=
    Submodule.subset_span ⟨i, rfl⟩
  have hj : expGen j ∈ Submodule.span ℝ (Set.range (expGen (ι := ι))) :=
    Submodule.subset_span ⟨j, rfl⟩
  exact expTimeDeriv_eq_fwdDiff_iterate_of_mem_span z hz l (Submodule.add_mem _ hi hj)

end AlgebraicExpShiftField

section AlgebraicWronskians

/-- Entrywise representation of the $\Delta$-Wronskian matrix of exponential modes via the
transposed Vandermonde matrix. -/
theorem wronskianMatrix_expGen {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0) {m : ℕ}
    (idx : Fin m → ι) (i j : Fin m) :
    wronskianMatrix (expShiftAut z hz) (fun k ↦ expGen (idx k)) i j =
      algebraMap ℝ (ExpShiftField ι) ((z (idx j)) ^ i.val) * expGen (idx j) := by
  rw [wronskianMatrix_apply, fwdDiff_expShiftAut_iterate_expGen]

/-- **Vandermonde factorization** of the $\Delta$-Wronskian of formal exponential modes:
$$W_m^\Delta(E_{\mathrm{idx}(0)}, \dots, E_{\mathrm{idx}(m-1)}) =
  \det V(z \circ \mathrm{idx}) \cdot \prod_{j=0}^{m-1} E_{\mathrm{idx}(j)}.$$ -/
theorem wronskian_expGen {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0) {m : ℕ}
    (idx : Fin m → ι) :
    wronskian (expShiftAut z hz) (fun j ↦ expGen (idx j)) =
      algebraMap ℝ (ExpShiftField ι) (Matrix.vandermonde (z ∘ idx)).det *
        ∏ j : Fin m, expGen (idx j) := by
  rw [wronskian_def]
  have hmat : wronskianMatrix (expShiftAut z hz) (fun j ↦ expGen (idx j)) =
      Matrix.of fun i j ↦
        expGen (idx j) *
          ((algebraMap ℝ (ExpShiftField ι)).mapMatrix (Matrix.vandermonde (z ∘ idx))ᵀ) i j := by
    ext i j
    rw [wronskianMatrix_expGen, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.transpose_apply, Matrix.vandermonde_apply, Function.comp_apply, map_pow, mul_comm]
  rw [hmat, Matrix.det_mul_row, ← RingHom.map_det, Matrix.det_transpose, mul_comm]

/-- Product formula for the $\Delta$-Wronskian of formal exponential modes:
$$W_m^\Delta(E_{\mathrm{idx}(0)}, \dots, E_{\mathrm{idx}(m-1)}) =
  \left(\prod_{i < j} (z_{\mathrm{idx}(j)} - z_{\mathrm{idx}(i)})\right)
    \prod_{j=0}^{m-1} E_{\mathrm{idx}(j)}.$$ -/
theorem wronskian_expGen_prod {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0) {m : ℕ}
    (idx : Fin m → ι) :
    wronskian (expShiftAut z hz) (fun j ↦ expGen (idx j)) =
      algebraMap ℝ (ExpShiftField ι)
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (z (idx j) - z (idx i))) *
        ∏ j : Fin m, expGen (idx j) := by
  rw [wronskian_expGen, Matrix.det_vandermonde]
  rfl

/-- Nonvanishing of the $\Delta$-Wronskian of formal exponential modes whenever the spectral
parameters `z ∘ idx` are pairwise distinct. -/
theorem wronskian_expGen_ne_zero {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0) {m : ℕ}
    (idx : Fin m → ι) (hinj : Function.Injective (z ∘ idx)) :
    wronskian (expShiftAut z hz) (fun j ↦ expGen (idx j)) ≠ 0 := by
  rw [wronskian_expGen]
  refine mul_ne_zero ?_ ?_
  · rw [ne_eq, map_eq_zero]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hinj
  · exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ expGen_ne_zero (idx j)

/-- Explicit $2 \times 2$ $\Delta$-Wronskian of two exponential modes:
$W_2^\Delta(E_i, E_j) = (z_j - z_i) E_i E_j$. -/
theorem wronskian_fin_two_expGen {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0) (i j : ι) :
    wronskian (expShiftAut z hz) ![expGen i, expGen j] =
      algebraMap ℝ (ExpShiftField ι) (z j - z i) * expGen i * expGen j := by
  rw [wronskian_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, fwdDiff_expShiftAut_expGen, map_sub]
  ring

/-- Explicit expansion of $W_2^\Delta(E_{i_1} + E_{i_2}, E_{j_1} + E_{j_2})$ in `ExpShiftField ι`.
-/
theorem wronskian_fin_two_expGen_add {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0)
    (i₁ i₂ j₁ j₂ : ι) :
    wronskian (expShiftAut z hz) ![expGen i₁ + expGen i₂, expGen j₁ + expGen j₂] =
      algebraMap ℝ (ExpShiftField ι) (z j₁ - z i₁) * expGen i₁ * expGen j₁ +
        algebraMap ℝ (ExpShiftField ι) (z j₂ - z i₁) * expGen i₁ * expGen j₂ +
        algebraMap ℝ (ExpShiftField ι) (z j₁ - z i₂) * expGen i₂ * expGen j₁ +
        algebraMap ℝ (ExpShiftField ι) (z j₂ - z i₂) * expGen i₂ * expGen j₂ := by
  rw [wronskian_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, fwdDiff_add, fwdDiff_expShiftAut_expGen,
    map_sub]
  ring

/-- Nonvanishing of the reduced two-channel $\Delta$-Wronskian
$W_2^\Delta(E_{i_0} + E_{i_1}, E_{i_1} + E_{i_2})$ in `ExpShiftField ι` whenever $i_0, i_1, i_2$
are pairwise distinct and $z_{i_0}, z_{i_1}, z_{i_2}$ are not all equal. -/
theorem wronskian_fin_two_expGen_pair_ne_zero {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0)
    {i₀ i₁ i₂ : ι} (h₀₁ : i₀ ≠ i₁) (h₀₂ : i₀ ≠ i₂) (h₁₂ : i₁ ≠ i₂)
    (hz_ne : z i₁ ≠ z i₀ ∨ z i₂ ≠ z i₀ ∨ z i₂ ≠ z i₁) :
    wronskian (expShiftAut z hz) ![expGen i₀ + expGen i₁, expGen i₁ + expGen i₂] ≠ 0 := by
  classical
  rw [wronskian_fin_two_expGen_add]
  let P : MvPolynomial ι ℝ :=
    MvPolynomial.C (z i₁ - z i₀) * MvPolynomial.X i₀ * MvPolynomial.X i₁ +
      MvPolynomial.C (z i₂ - z i₀) * MvPolynomial.X i₀ * MvPolynomial.X i₂ +
      MvPolynomial.C (z i₂ - z i₁) * MvPolynomial.X i₁ * MvPolynomial.X i₂
  have hEq :
      algebraMap ℝ (ExpShiftField ι) (z i₁ - z i₀) * expGen i₀ * expGen i₁ +
        algebraMap ℝ (ExpShiftField ι) (z i₂ - z i₀) * expGen i₀ * expGen i₂ +
        algebraMap ℝ (ExpShiftField ι) (z i₁ - z i₁) * expGen i₁ * expGen i₁ +
        algebraMap ℝ (ExpShiftField ι) (z i₂ - z i₁) * expGen i₁ * expGen i₂ =
      algebraMap (MvPolynomial ι ℝ) (ExpShiftField ι) P := by
    simp only [sub_self, map_zero, zero_mul, add_zero, P, map_add, map_mul,
      ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, ← expGen_def]
  rw [hEq, ne_eq, IsFractionRing.to_map_eq_zero_iff]
  have hcoeff (a b : ι) (r : ℝ) (d : ι →₀ ℕ) :
      (MvPolynomial.C r * MvPolynomial.X a * MvPolynomial.X b).coeff d =
        if Finsupp.single a 1 + Finsupp.single b 1 = d then r else 0 := by
    have hmon : MvPolynomial.C r * MvPolynomial.X a * MvPolynomial.X b =
        MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1) r := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.monomial_mul_monomial, mul_one]
    rw [hmon, MvPolynomial.coeff_monomial]
  have hpair_ne {a b c d : ι} (hab : a ≠ b) (hne : a ≠ c ∧ a ≠ d ∨ b ≠ c ∧ b ≠ d) :
      Finsupp.single a 1 + Finsupp.single b 1 ≠ Finsupp.single c 1 + Finsupp.single d 1 := by
    intro h
    rcases hne with ⟨hac, had⟩ | ⟨hbc, hbd⟩
    · have h0 := congrArg (fun f : ι →₀ ℕ ↦ f a) h
      simp [hab.symm, hac.symm, had.symm] at h0
    · have h0 := congrArg (fun f : ι →₀ ℕ ↦ f b) h
      simp [hab, hbc.symm, hbd.symm] at h0
  have hzero_coeff (d : ι →₀ ℕ) (h : P = 0) :
      (MvPolynomial.C (z i₁ - z i₀) * MvPolynomial.X i₀ * MvPolynomial.X i₁).coeff d +
        (MvPolynomial.C (z i₂ - z i₀) * MvPolynomial.X i₀ * MvPolynomial.X i₂).coeff d +
        (MvPolynomial.C (z i₂ - z i₁) * MvPolynomial.X i₁ * MvPolynomial.X i₂).coeff d = 0 := by
    have hc := congrArg (MvPolynomial.coeffAddMonoidHom d) h
    simpa [P, MvPolynomial.coeffAddMonoidHom_apply] using hc
  intro hP
  rcases hz_ne with hne | hne | hne
  · have hc := hzero_coeff (Finsupp.single i₀ 1 + Finsupp.single i₁ 1) hP
    rw [hcoeff, hcoeff, hcoeff] at hc
    simp only [↓reduceIte] at hc
    rw [ite_eq_right (fun h ↦ absurd h.symm (hpair_ne h₀₁ (Or.inr ⟨h₀₁.symm, h₁₂⟩))),
      ite_eq_right (fun h ↦ absurd h.symm (hpair_ne h₀₁ (Or.inl ⟨h₀₁, h₀₂⟩))),
      add_zero, add_zero] at hc
    exact hne (sub_eq_zero.mp hc)
  · have hc := hzero_coeff (Finsupp.single i₀ 1 + Finsupp.single i₂ 1) hP
    rw [hcoeff, hcoeff, hcoeff] at hc
    simp only [↓reduceIte] at hc
    rw [ite_eq_right (fun h ↦ absurd h.symm (hpair_ne h₀₂ (Or.inr ⟨h₀₂.symm, h₁₂.symm⟩))),
      ite_eq_right (fun h ↦ absurd h.symm (hpair_ne h₀₂ (Or.inl ⟨h₀₁, h₀₂⟩))),
      zero_add, add_zero] at hc
    exact hne (sub_eq_zero.mp hc)
  · have hc := hzero_coeff (Finsupp.single i₁ 1 + Finsupp.single i₂ 1) hP
    rw [hcoeff, hcoeff, hcoeff] at hc
    simp only [↓reduceIte] at hc
    rw [ite_eq_right (fun h ↦ absurd h.symm (hpair_ne h₁₂ (Or.inr ⟨h₀₂.symm, h₁₂.symm⟩))),
      ite_eq_right (fun h ↦ absurd h.symm (hpair_ne h₁₂ (Or.inl ⟨h₀₁.symm, h₁₂⟩))),
      zero_add, zero_add] at hc
    exact hne (sub_eq_zero.mp hc)

end AlgebraicWronskians

section AnalyticRealization

/-- Genuine analytic exponential mode
$\mathrm{Exp}(n; c, t_1, t_2, t_3; z) = (1 + z)^n \exp(c + z t_1 + z^2 t_2 + z^3 t_3)$
on $\mathbb{Z} \times \mathbb{R}^3 \to \mathbb{R}$. -/
noncomputable def expFun (z c : ℝ) (n : ℤ) (t : Fin 3 → ℝ) : ℝ :=
  (1 + z) ^ n * Real.exp (c + z * t 0 + z ^ 2 * t 1 + z ^ 3 * t 2)

/-- Definitional equation for `expFun`. -/
theorem expFun_def (z c : ℝ) (n : ℤ) (t : Fin 3 → ℝ) :
    expFun z c n t = (1 + z) ^ n * Real.exp (c + z * t 0 + z ^ 2 * t 1 + z ^ 3 * t 2) :=
  rfl

/-- Unshifted exponential basis mode
$(n, x, y, t_3) \mapsto (1 + z)^n \exp(z x + z^2 y + z^3 t_3)$
with $(t_1, t_2, t_3) = (x, y, t_3)$. -/
noncomputable def expBasisFun (z : ℝ) (n : ℤ) (x y t₃ : ℝ) : ℝ :=
  (1 + z) ^ n * Real.exp (z * x + z ^ 2 * y + z ^ 3 * t₃)

/-- Definitional equation for `expBasisFun`. -/
theorem expBasisFun_def (z : ℝ) (n : ℤ) (x y t₃ : ℝ) :
    expBasisFun z n x y t₃ = (1 + z) ^ n * Real.exp (z * x + z ^ 2 * y + z ^ 3 * t₃) :=
  rfl

theorem expBasisFun_eq_expFun (z : ℝ) (n : ℤ) (x y t₃ : ℝ) :
    expBasisFun z n x y t₃ = expFun z 0 n ![x, y, t₃] := by
  rw [expBasisFun_def, expFun_def]
  simp

theorem expFun_pos {z : ℝ} (hz : -1 < z) (c : ℝ) (n : ℤ) (t : Fin 3 → ℝ) :
    0 < expFun z c n t :=
  mul_pos (zpow_pos (by linarith) n) (Real.exp_pos _)

theorem expFun_ne_zero {z : ℝ} (hz : 1 + z ≠ 0) (c : ℝ) (n : ℤ) (t : Fin 3 → ℝ) :
    expFun z c n t ≠ 0 :=
  mul_ne_zero (zpow_ne_zero n hz) (Real.exp_ne_zero _)

theorem expBasisFun_pos {z : ℝ} (hz : -1 < z) (n : ℤ) (x y t₃ : ℝ) :
    0 < expBasisFun z n x y t₃ := by
  rw [expBasisFun_eq_expFun]
  exact expFun_pos hz 0 n ![x, y, t₃]

theorem expBasisFun_ne_zero {z : ℝ} (hz : 1 + z ≠ 0) (n : ℤ) (x y t₃ : ℝ) :
    expBasisFun z n x y t₃ ≠ 0 := by
  rw [expBasisFun_eq_expFun]
  exact expFun_ne_zero hz 0 n ![x, y, t₃]

theorem expFun_shift_add_one {z : ℝ} (hz : 1 + z ≠ 0) (c : ℝ) (n : ℤ) (t : Fin 3 → ℝ) :
    expFun z c (n + 1) t = (1 + z) * expFun z c n t := by
  rw [expFun_def, expFun_def, zpow_add_one₀ hz]
  ring

theorem expFun_shift_sub_one {z : ℝ} (hz : 1 + z ≠ 0) (c : ℝ) (n : ℤ) (t : Fin 3 → ℝ) :
    expFun z c (n - 1) t = (1 + z)⁻¹ * expFun z c n t := by
  rw [expFun_def, expFun_def, zpow_sub_one₀ hz]
  ring

/-- Analytic forward-difference identity:
$\Delta_n \mathrm{Exp}(n; c, t, z) = z\,\mathrm{Exp}(n; c, t, z)$ whenever $1 + z \neq 0$. -/
theorem expFun_fwdDiff {z : ℝ} (hz : 1 + z ≠ 0) (c : ℝ) (n : ℤ) (t : Fin 3 → ℝ) :
    expFun z c (n + 1) t - expFun z c n t = z * expFun z c n t := by
  rw [expFun_shift_add_one hz]
  ring

/-- Analytic adjoint-difference identity:
$\Delta_n^* \mathrm{Exp}^{-1}(n; c, t, z) = z\,\mathrm{Exp}^{-1}(n; c, t, z)$ whenever
$1 + z \neq 0$. -/
theorem expFun_adjDiff_inv {z : ℝ} (hz : 1 + z ≠ 0) (c : ℝ) (n : ℤ) (t : Fin 3 → ℝ) :
    (expFun z c (n - 1) t)⁻¹ - (expFun z c n t)⁻¹ = z * (expFun z c n t)⁻¹ := by
  rw [expFun_shift_sub_one hz, mul_inv, inv_inv]
  ring

theorem expBasisFun_fwdDiff {z : ℝ} (hz : 1 + z ≠ 0) (n : ℤ) (x y t₃ : ℝ) :
    expBasisFun z (n + 1) x y t₃ - expBasisFun z n x y t₃ = z * expBasisFun z n x y t₃ := by
  rw [expBasisFun_eq_expFun, expBasisFun_eq_expFun]
  exact expFun_fwdDiff hz 0 n ![x, y, t₃]

theorem expBasisFun_adjDiff_inv {z : ℝ} (hz : 1 + z ≠ 0) (n : ℤ) (x y t₃ : ℝ) :
    (expBasisFun z (n - 1) x y t₃)⁻¹ - (expBasisFun z n x y t₃)⁻¹ =
      z * (expBasisFun z n x y t₃)⁻¹ := by
  rw [expBasisFun_eq_expFun, expBasisFun_eq_expFun]
  exact expFun_adjDiff_inv hz 0 n ![x, y, t₃]

/-- Discrete forward shift automorphism $\Lambda : f \mapsto (n \mapsto f(n + 1))$ on
$\mathbb{Z} \to \mathbb{R}$. -/
def seqShiftAut : (ℤ → ℝ) ≃+* (ℤ → ℝ) where
  toFun f n := f (n + 1)
  invFun f n := f (n - 1)
  left_inv f := funext fun n ↦ by simp
  right_inv f := funext fun n ↦ by simp
  map_mul' f g := rfl
  map_add' f g := rfl

@[simp]
theorem seqShiftAut_apply (f : ℤ → ℝ) (n : ℤ) : seqShiftAut f n = f (n + 1) := rfl

@[simp]
theorem seqShiftAut_symm_apply (f : ℤ → ℝ) (n : ℤ) : seqShiftAut.symm f n = f (n - 1) := rfl

theorem fwdDiff_seqShiftAut_apply (f : ℤ → ℝ) (n : ℤ) :
    fwdDiff seqShiftAut f n = f (n + 1) - f n := by
  rw [fwdDiff_def]; rfl

theorem adjDiff_seqShiftAut_apply (f : ℤ → ℝ) (n : ℤ) :
    adjDiff seqShiftAut f n = f (n - 1) - f n := by
  rw [adjDiff_def]; rfl

theorem fwdDiff_seqShiftAut_expFun {z : ℝ} (hz : 1 + z ≠ 0) (c : ℝ) (t : Fin 3 → ℝ) (n : ℤ) :
    fwdDiff seqShiftAut (fun m ↦ expFun z c m t) n = z * expFun z c n t := by
  rw [fwdDiff_seqShiftAut_apply, expFun_fwdDiff hz]

theorem fwdDiff_seqShiftAut_iterate_expFun {z : ℝ} (hz : 1 + z ≠ 0) (c : ℝ) (t : Fin 3 → ℝ)
    (k : ℕ) (n : ℤ) :
    (fwdDiff seqShiftAut)^[k] (fun m ↦ expFun z c m t) n = z ^ k * expFun z c n t := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', fwdDiff_seqShiftAut_apply, ih (n + 1), ih n,
      ← mul_sub, expFun_fwdDiff hz, pow_succ']
    ring

theorem adjDiff_seqShiftAut_expFun_inv {z : ℝ} (hz : 1 + z ≠ 0) (c : ℝ) (t : Fin 3 → ℝ)
    (n : ℤ) :
    adjDiff seqShiftAut (fun m ↦ (expFun z c m t)⁻¹) n = z * (expFun z c n t)⁻¹ := by
  rw [adjDiff_seqShiftAut_apply, expFun_adjDiff_inv hz]

/-- Discrete forward shift automorphism $\Lambda : f \mapsto ((n, t) \mapsto f(n + 1, t))$ on
$\mathbb{Z} \times \mathbb{R}^3 \to \mathbb{R}$. -/
def spaceTimeShiftAut : (ℤ × (Fin 3 → ℝ) → ℝ) ≃+* (ℤ × (Fin 3 → ℝ) → ℝ) where
  toFun f p := f (p.1 + 1, p.2)
  invFun f p := f (p.1 - 1, p.2)
  left_inv f := funext fun ⟨n, t⟩ ↦ by simp
  right_inv f := funext fun ⟨n, t⟩ ↦ by simp
  map_mul' f g := rfl
  map_add' f g := rfl

@[simp]
theorem spaceTimeShiftAut_apply (f : ℤ × (Fin 3 → ℝ) → ℝ) (p : ℤ × (Fin 3 → ℝ)) :
    spaceTimeShiftAut f p = f (p.1 + 1, p.2) := rfl

@[simp]
theorem spaceTimeShiftAut_symm_apply (f : ℤ × (Fin 3 → ℝ) → ℝ) (p : ℤ × (Fin 3 → ℝ)) :
    spaceTimeShiftAut.symm f p = f (p.1 - 1, p.2) := rfl

/-- Partial derivative of `expFun z c n t` with respect to coordinate $t_l$ ($l \in \{0, 1, 2\}$):
$\frac{\partial}{\partial t_{l+1}} \mathrm{Exp} = z^{l+1}\,\mathrm{Exp}$. -/
theorem hasDerivAt_expFun_update (z c : ℝ) (n : ℤ) (l : Fin 3) (t : Fin 3 → ℝ) :
    HasDerivAt (fun s ↦ expFun z c n (Function.update t l s))
      (z ^ (l.val + 1) * expFun z c n t) (t l) := by
  have hexp_deriv (b d x : ℝ) :
      HasDerivAt (fun s ↦ (1 + z) ^ n * Real.exp (b + d * s))
        (d * ((1 + z) ^ n * Real.exp (b + d * x))) x := by
    have hl : HasDerivAt (fun s : ℝ ↦ b + d * s) (0 + d * 1) x :=
      (hasDerivAt_const x b).add ((hasDerivAt_id x).const_mul d)
    rw [zero_add, mul_one] at hl
    convert (hl.exp).const_mul ((1 + z) ^ n) using 1
    ring
  have hlin : ∃ b : ℝ, ∀ s : ℝ,
      c + z * Function.update t l s 0 + z ^ 2 * Function.update t l s 1 +
        z ^ 3 * Function.update t l s 2 = b + z ^ (l.val + 1) * s := by
    fin_cases l
    · exact ⟨c + z ^ 2 * t 1 + z ^ 3 * t 2, fun s ↦ by simp; ring⟩
    · exact ⟨c + z * t 0 + z ^ 3 * t 2, fun s ↦ by simp; ring⟩
    · exact ⟨c + z * t 0 + z ^ 2 * t 1, fun s ↦ by simp⟩
  obtain ⟨b, hb⟩ := hlin
  have hfn : (fun s ↦ expFun z c n (Function.update t l s)) =
      fun s ↦ (1 + z) ^ n * Real.exp (b + z ^ (l.val + 1) * s) := by
    ext s
    rw [expFun_def, hb s]
  rw [hfn]
  have hval := hexp_deriv b (z ^ (l.val + 1)) (t l)
  have ht : (1 + z) ^ n * Real.exp (b + z ^ (l.val + 1) * t l) = expFun z c n t := by
    rw [expFun_def, ← hb (t l), Function.update_eq_self]
  rwa [ht] at hval

/-- Analytic linear $\Delta$-difference law: for $1 + z \neq 0$ and $l \in \{0, 1, 2\}$, the
partial derivative of `expFun` wrt $t_{l+1}$ equals its iterated discrete forward difference
$\Delta_n^{l+1} \mathrm{Exp}$. -/
theorem hasDerivAt_expFun_eq_fwdDiff {z : ℝ} (hz : 1 + z ≠ 0) (c : ℝ) (n : ℤ)
    (l : Fin 3) (t : Fin 3 → ℝ) :
    HasDerivAt (fun s ↦ expFun z c n (Function.update t l s))
      ((fwdDiff seqShiftAut)^[l.val + 1] (fun m ↦ expFun z c m t) n) (t l) := by
  rw [fwdDiff_seqShiftAut_iterate_expFun hz]
  exact hasDerivAt_expFun_update z c n l t

theorem hasDerivAt_expBasisFun_x (z : ℝ) (n : ℤ) (x y t₃ : ℝ) :
    HasDerivAt (fun x' ↦ expBasisFun z n x' y t₃) (z * expBasisFun z n x y t₃) x := by
  have hfn : (fun x' ↦ expBasisFun z n x' y t₃) =
      fun s ↦ expFun z 0 n (Function.update ![x, y, t₃] 0 s) := by
    ext x'
    rw [expBasisFun_eq_expFun]
    congr 1
    ext j
    fin_cases j <;> simp
  rw [hfn, expBasisFun_eq_expFun]
  simpa using hasDerivAt_expFun_update z 0 n 0 ![x, y, t₃]

theorem hasDerivAt_expBasisFun_y (z : ℝ) (n : ℤ) (x y t₃ : ℝ) :
    HasDerivAt (fun y' ↦ expBasisFun z n x y' t₃) (z ^ 2 * expBasisFun z n x y t₃) y := by
  have hfn : (fun y' ↦ expBasisFun z n x y' t₃) =
      fun s ↦ expFun z 0 n (Function.update ![x, y, t₃] 1 s) := by
    ext y'
    rw [expBasisFun_eq_expFun]
    congr 1
    ext j
    fin_cases j <;> simp
  rw [hfn, expBasisFun_eq_expFun]
  simpa using hasDerivAt_expFun_update z 0 n 1 ![x, y, t₃]

theorem hasDerivAt_expBasisFun_t3 (z : ℝ) (n : ℤ) (x y t₃ : ℝ) :
    HasDerivAt (fun t₃' ↦ expBasisFun z n x y t₃') (z ^ 3 * expBasisFun z n x y t₃) t₃ := by
  have hfn : (fun t₃' ↦ expBasisFun z n x y t₃') =
      fun s ↦ expFun z 0 n (Function.update ![x, y, t₃] 2 s) := by
    ext t₃'
    rw [expBasisFun_eq_expFun]
    congr 1
    ext j
    fin_cases j <;> simp
  rw [hfn, expBasisFun_eq_expFun]
  simpa using hasDerivAt_expFun_update z 0 n 2 ![x, y, t₃]

/-- Pointwise evaluation ring homomorphism `MvPolynomial ι ℝ →+* ℝ` sending $X_i$ to the
analytic exponential mode $\mathrm{Exp}(n; c_i, t, z_i)$. -/
noncomputable def expEvalAt {ι : Type*} (z c : ι → ℝ) (n : ℤ) (t : Fin 3 → ℝ) :
    MvPolynomial ι ℝ →+* ℝ :=
  MvPolynomial.eval fun i ↦ expFun (z i) (c i) n t

/-- Sequence-valued evaluation ring homomorphism `MvPolynomial ι ℝ →+* (ℤ → ℝ)` at fixed
times $t : \mathrm{Fin}\, 3 \to \mathbb{R}$. -/
noncomputable def expEvalSeq {ι : Type*} (z c : ι → ℝ) (t : Fin 3 → ℝ) :
    MvPolynomial ι ℝ →+* (ℤ → ℝ) :=
  RingHom.pi fun n ↦ expEvalAt z c n t

/-- Spacetime-valued evaluation ring homomorphism
`MvPolynomial ι ℝ →+* (ℤ × (Fin 3 → ℝ) → ℝ)`. -/
noncomputable def expEvalFun {ι : Type*} (z c : ι → ℝ) :
    MvPolynomial ι ℝ →+* (ℤ × (Fin 3 → ℝ) → ℝ) :=
  RingHom.pi fun p ↦ expEvalAt z c p.1 p.2

@[simp]
theorem expEvalAt_X {ι : Type*} (z c : ι → ℝ) (n : ℤ) (t : Fin 3 → ℝ) (i : ι) :
    expEvalAt z c n t (MvPolynomial.X i) = expFun (z i) (c i) n t := by
  rw [expEvalAt, MvPolynomial.eval_X]

@[simp]
theorem expEvalAt_C {ι : Type*} (z c : ι → ℝ) (n : ℤ) (t : Fin 3 → ℝ) (r : ℝ) :
    expEvalAt z c n t (MvPolynomial.C r) = r := by
  rw [expEvalAt, MvPolynomial.eval_C]

@[simp]
theorem expEvalSeq_apply {ι : Type*} (z c : ι → ℝ) (t : Fin 3 → ℝ) (p : MvPolynomial ι ℝ)
    (n : ℤ) :
    expEvalSeq z c t p n = expEvalAt z c n t p :=
  rfl

@[simp]
theorem expEvalFun_apply {ι : Type*} (z c : ι → ℝ) (p : MvPolynomial ι ℝ)
    (q : ℤ × (Fin 3 → ℝ)) :
    expEvalFun z c p q = expEvalAt z c q.1 q.2 p :=
  rfl

/-- Compatibility of `expEvalAt` with the discrete shift $n \mapsto n + 1$ and `mvShift`. -/
theorem expEvalAt_shift {ι : Type*} (z c : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0) (n : ℤ)
    (t : Fin 3 → ℝ) (p : MvPolynomial ι ℝ) :
    expEvalAt z c (n + 1) t p = expEvalAt z c n t (mvShift z p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, expEvalAt_X, mvShift_X, expEvalAt_C, expFun_shift_add_one (hz i)]

/-- Compatibility of `expEvalAt` with the backward shift $n \mapsto n - 1$ and
`(mvShiftEquiv z hz).symm`. -/
theorem expEvalAt_shift_sub_one {ι : Type*} (z c : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0) (n : ℤ)
    (t : Fin 3 → ℝ) (p : MvPolynomial ι ℝ) :
    expEvalAt z c (n - 1) t p = expEvalAt z c n t ((mvShiftEquiv z hz).symm p) := by
  have h := expEvalAt_shift z c hz (n - 1) t ((mvShiftEquiv z hz).symm p)
  rw [sub_add_cancel, ← mvShiftEquiv_apply z hz, AlgEquiv.apply_symm_apply] at h
  exact h.symm

theorem expEvalSeq_mvShiftEquiv {ι : Type*} (z c : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0)
    (t : Fin 3 → ℝ) (p : MvPolynomial ι ℝ) :
    expEvalSeq z c t (mvShiftEquiv z hz p) = seqShiftAut (expEvalSeq z c t p) := by
  ext n
  rw [expEvalSeq_apply, mvShiftEquiv_apply, seqShiftAut_apply, expEvalSeq_apply,
    expEvalAt_shift z c hz]

theorem expEvalFun_mvShift {ι : Type*} (z c : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0)
    (p : MvPolynomial ι ℝ) :
    expEvalFun z c (mvShift z p) = spaceTimeShiftAut (expEvalFun z c p) := by
  ext ⟨n, t⟩
  rw [expEvalFun_apply, spaceTimeShiftAut_apply, expEvalFun_apply, expEvalAt_shift z c hz]

/-- Commutation of `expEvalSeq` with the $\Delta$-Wronskian: evaluating a polynomial
Wronskian at analytic exponential modes gives the discrete-difference Wronskian on
$\mathbb{Z} \to \mathbb{R}$. -/
theorem expEvalSeq_wronskian {ι : Type*} (z c : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0)
    (t : Fin 3 → ℝ) {m : ℕ} (p : Fin m → MvPolynomial ι ℝ) :
    expEvalSeq z c t (wronskian (mvShiftEquiv z hz).toRingEquiv p) =
      wronskian seqShiftAut (fun j ↦ expEvalSeq z c t (p j)) := by
  rw [wronskian_eq_casorati, wronskian_eq_casorati, casorati_def, casorati_def,
    RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, casoratiMatrix_apply,
    casoratiMatrix_apply]
  induction i.val generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    exact expEvalSeq_mvShiftEquiv z c hz t _

/-- Relating the $\Delta$-Wronskian in `ExpShiftField ι` to the polynomial $\Delta$-Wronskian in
`MvPolynomial ι ℝ`. -/
theorem algebraMap_wronskian_mvShiftEquiv {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 1 + z i ≠ 0)
    {m : ℕ} (p : Fin m → MvPolynomial ι ℝ) :
    algebraMap (MvPolynomial ι ℝ) (ExpShiftField ι)
        (wronskian (mvShiftEquiv z hz).toRingEquiv p) =
      wronskian (expShiftAut z hz)
        (fun j ↦ algebraMap (MvPolynomial ι ℝ) (ExpShiftField ι) (p j)) := by
  rw [wronskian_eq_casorati, wronskian_eq_casorati, casorati_def, casorati_def,
    RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, casoratiMatrix_apply,
    casoratiMatrix_apply]
  induction i.val generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    exact (expShiftAut_algebraMap_poly z hz _).symm

/-- Partial differentiation of polynomial expressions evaluated at analytic exponential modes
commutes with `mvTimeDeriv`. -/
theorem expEvalAt_hasDerivAt_update {ι : Type*} (z c : ι → ℝ) (n : ℤ) (l : Fin 3)
    (t : Fin 3 → ℝ) (p : MvPolynomial ι ℝ) :
    HasDerivAt (fun s ↦ expEvalAt z c n (Function.update t l s) p)
      (expEvalAt z c n t (mvTimeDeriv z (l.val + 1) p)) (t l) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp only [expEvalAt_C, mvTimeDeriv_C, map_zero]
    exact hasDerivAt_const (t l) r
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, expEvalAt_X, Derivation.leibniz, smul_eq_mul, mvTimeDeriv_X, map_add,
      expEvalAt_C]
    have hx := hasDerivAt_expFun_update (z i) (c i) n l t
    have hmul := hp.mul hx
    rw [Function.update_eq_self] at hmul
    convert hmul using 1
    ring

/-- Quotient partial differentiation of rational polynomial evaluations wrt coordinate $t_l$,
matching `expTimeDeriv_algebraMap_div`. -/
theorem expEvalAt_div_hasDerivAt_update {ι : Type*} (z c : ι → ℝ) (n : ℤ) (l : Fin 3)
    (t : Fin 3 → ℝ) (p q : MvPolynomial ι ℝ) (hq : expEvalAt z c n t q ≠ 0) :
    HasDerivAt
        (fun s ↦
          expEvalAt z c n (Function.update t l s) p /
            expEvalAt z c n (Function.update t l s) q)
        (expEvalAt z c n t (mvTimeDeriv z (l.val + 1) p * q - p * mvTimeDeriv z (l.val + 1) q) /
          expEvalAt z c n t (q ^ 2))
        (t l) := by
  have hp := expEvalAt_hasDerivAt_update z c n l t p
  have hq' := expEvalAt_hasDerivAt_update z c n l t q
  have hq_upd : expEvalAt z c n (Function.update t l (t l)) q ≠ 0 := by
    rwa [Function.update_eq_self]
  have hdiv := HasDerivAt.div hp hq' hq_upd
  simp only [Function.update_eq_self, map_sub, map_mul, map_pow] at hdiv ⊢
  exact hdiv

/-- Rational transfer principle: any equality of fractions in `ExpShiftField ι` specializes to
an equality of real fractions at $(n, t)$ whenever both denominators evaluate to nonzero real
numbers. -/
theorem expEvalAt_div_eq_of_eq {ι : Type*} (z c : ι → ℝ) (n : ℤ) (t : Fin 3 → ℝ)
    {p₁ q₁ p₂ q₂ : MvPolynomial ι ℝ} (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (heq : algebraMap (MvPolynomial ι ℝ) (ExpShiftField ι) p₁ /
        algebraMap (MvPolynomial ι ℝ) (ExpShiftField ι) q₁ =
      algebraMap (MvPolynomial ι ℝ) (ExpShiftField ι) p₂ /
        algebraMap (MvPolynomial ι ℝ) (ExpShiftField ι) q₂)
    (hz₁ : expEvalAt z c n t q₁ ≠ 0) (hz₂ : expEvalAt z c n t q₂ ≠ 0) :
    expEvalAt z c n t p₁ / expEvalAt z c n t q₁ =
      expEvalAt z c n t p₂ / expEvalAt z c n t q₂ := by
  have hq₁' : algebraMap (MvPolynomial ι ℝ) (ExpShiftField ι) q₁ ≠ 0 := by
    rwa [ne_eq, IsFractionRing.to_map_eq_zero_iff]
  have hq₂' : algebraMap (MvPolynomial ι ℝ) (ExpShiftField ι) q₂ ≠ 0 := by
    rwa [ne_eq, IsFractionRing.to_map_eq_zero_iff]
  have hmul : algebraMap (MvPolynomial ι ℝ) (ExpShiftField ι) (p₁ * q₂) =
      algebraMap (MvPolynomial ι ℝ) (ExpShiftField ι) (p₂ * q₁) := by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hq₁' hq₂').mp heq
  have hpoly : p₁ * q₂ = p₂ * q₁ := IsFractionRing.injective (MvPolynomial ι ℝ) _ hmul
  have hev := congrArg (expEvalAt z c n t) hpoly
  rw [map_mul, map_mul] at hev
  exact (div_eq_div_iff hz₁ hz₂).mpr hev

/-- Genuine analytic exponential modes `(n, t) ↦ expFun (z i) (c i) n t` are linearly independent
over $\mathbb{R}$ whenever the spectral parameters $z_i$ are pairwise distinct. -/
theorem linearIndependent_expFun {m : ℕ} {z : Fin m → ℝ} (hz : Function.Injective z)
    (c : Fin m → ℝ) :
    LinearIndependent ℝ
      (fun (i : Fin m) (p : ℤ × (Fin 3 → ℝ)) ↦ expFun (z i) (c i) p.1 p.2) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  let b : Fin m → ℝ := fun i ↦ a i * Real.exp (c i)
  have hg : (fun x : ℝ ↦ ∑ i : Fin m, b i * Real.exp (z i * x)) = 0 := by
    ext x
    have hx := congrFun ha (0, ![x, 0, 0])
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, expFun_def,
      zpow_zero, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hx
    refine Eq.trans ?_ hx
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [b, mul_zero, add_zero, Real.exp_add, mul_assoc]
  have hmulvec : (Matrix.vandermonde z)ᵀ *ᵥ b = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply]
    have hd := congrArg (fun f : ℝ → ℝ ↦ iteratedDeriv r.val f 0) hg
    rw [iteratedDeriv_const_zero] at hd
    have hcd : ∀ i ∈ Finset.univ, ContDiffAt ℝ r.val (fun x ↦ b i * Real.exp (z i * x)) 0 := by
      intro i _
      exact (contDiff_const.mul (Real.contDiff_exp.comp
        (contDiff_const.mul contDiff_id))).contDiffAt
    rw [iteratedDeriv_fun_sum hcd] at hd
    refine Eq.trans ?_ hd
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul]
    simp [mul_comm]
  have hdet : (Matrix.vandermonde z)ᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hz
  have hb : b = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmulvec
  intro i
  have hbi := congrFun hb i
  exact (mul_eq_zero.mp hbi).resolve_right (Real.exp_ne_zero (c i))

/-- Genuine unshifted exponential basis functions `(n, x, y, t₃) ↦ expBasisFun (z i) n x y t₃`
are linearly independent over $\mathbb{R}$ whenever the spectral parameters $z_i$ are pairwise
distinct. -/
theorem linearIndependent_expBasisFun {m : ℕ} {z : Fin m → ℝ} (hz : Function.Injective z) :
    LinearIndependent ℝ
      (fun (i : Fin m) (p : ℤ × ℝ × ℝ × ℝ) ↦ expBasisFun (z i) p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hlin := linearIndependent_expFun hz (fun _ ↦ 0)
  rw [Fintype.linearIndependent_iff] at hlin ⊢
  intro a ha
  refine hlin a ?_
  ext ⟨n, t⟩
  have h0 := congrFun ha (n, t 0, t 1, t 2)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, expBasisFun_eq_expFun]
    at h0 ⊢
  have ht : ![t 0, t 1, t 2] = t := by
    ext j
    fin_cases j <;> rfl
  rwa [ht] at h0

/-- Explicit Vandermonde factorization of the discrete-difference Wronskian of analytic
exponential modes on $\mathbb{Z} \to \mathbb{R}$. -/
theorem wronskian_seqShiftAut_expFun {m : ℕ} {z : Fin m → ℝ} (hz : ∀ i, 1 + z i ≠ 0)
    (c : Fin m → ℝ) (t : Fin 3 → ℝ) (n : ℤ) :
    wronskian seqShiftAut (fun (i : Fin m) (m : ℤ) ↦ expFun (z i) (c i) m t) n =
      (Matrix.vandermonde z).det * ∏ i : Fin m, expFun (z i) (c i) n t := by
  rw [wronskian_def]
  change (Pi.evalRingHom (fun _ : ℤ ↦ ℝ) n)
      (wronskianMatrix seqShiftAut (fun (i : Fin m) (m : ℤ) ↦ expFun (z i) (c i) m t)).det = _
  rw [RingHom.map_det]
  have hmat :
      (Pi.evalRingHom (fun _ : ℤ ↦ ℝ) n).mapMatrix
          (wronskianMatrix seqShiftAut (fun (i : Fin m) (m : ℤ) ↦ expFun (z i) (c i) m t)) =
        Matrix.of fun r j ↦ expFun (z j) (c j) n t * (Matrix.vandermonde z)ᵀ r j := by
    ext r j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Pi.evalRingHom_apply, wronskianMatrix_apply,
      Matrix.of_apply, Matrix.transpose_apply, Matrix.vandermonde_apply,
      fwdDiff_seqShiftAut_iterate_expFun (hz j), mul_comm]
  rw [hmat, Matrix.det_mul_row, Matrix.det_transpose, mul_comm]

/-- Global nonvanishing of the discrete-difference Wronskian of analytic exponential modes for
pairwise distinct spectral parameters $z_i$ with $1 + z_i \neq 0$. -/
theorem wronskian_seqShiftAut_expFun_ne_zero {m : ℕ} {z : Fin m → ℝ} (hz : ∀ i, 1 + z i ≠ 0)
    (hinj : Function.Injective z) (c : Fin m → ℝ) (t : Fin 3 → ℝ) (n : ℤ) :
    wronskian seqShiftAut (fun (i : Fin m) (m : ℤ) ↦ expFun (z i) (c i) m t) n ≠ 0 := by
  rw [wronskian_seqShiftAut_expFun hz]
  exact mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hinj)
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ expFun_ne_zero (hz i) (c i) n t)

/-- Analytic $2 \times 2$ $\Delta$-Wronskian of two exponential modes on
$\mathbb{Z} \to \mathbb{R}$: $W_2^\Delta(E_1, E_2) = (z_2 - z_1) E_1 E_2$. -/
theorem wronskian_seqShiftAut_two_expFun {z₁ z₂ : ℝ} (hz₁ : 1 + z₁ ≠ 0) (hz₂ : 1 + z₂ ≠ 0)
    (c₁ c₂ : ℝ) (t : Fin 3 → ℝ) (n : ℤ) :
    wronskian seqShiftAut ![fun m ↦ expFun z₁ c₁ m t, fun m ↦ expFun z₂ c₂ m t] n =
      (z₂ - z₁) * expFun z₁ c₁ n t * expFun z₂ c₂ n t := by
  rw [wronskian_fin_two]
  simp only [Pi.sub_apply, Pi.mul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    fwdDiff_seqShiftAut_expFun hz₁, fwdDiff_seqShiftAut_expFun hz₂]
  ring

/-- Analytic expansion of the $2 \times 2$ $\Delta$-Wronskian
$W_2^\Delta(E_1 + E_2, E_3 + E_4)$ on $\mathbb{Z} \to \mathbb{R}$. -/
theorem wronskian_seqShiftAut_two_expFun_add {z₁ z₂ z₃ z₄ : ℝ} (hz₁ : 1 + z₁ ≠ 0)
    (hz₂ : 1 + z₂ ≠ 0) (hz₃ : 1 + z₃ ≠ 0) (hz₄ : 1 + z₄ ≠ 0) (c₁ c₂ c₃ c₄ : ℝ)
    (t : Fin 3 → ℝ) (n : ℤ) :
    wronskian seqShiftAut
        ![fun m ↦ expFun z₁ c₁ m t + expFun z₂ c₂ m t,
          fun m ↦ expFun z₃ c₃ m t + expFun z₄ c₄ m t] n =
      (z₃ - z₁) * expFun z₁ c₁ n t * expFun z₃ c₃ n t +
        (z₄ - z₁) * expFun z₁ c₁ n t * expFun z₄ c₄ n t +
        (z₃ - z₂) * expFun z₂ c₂ n t * expFun z₃ c₃ n t +
        (z₄ - z₂) * expFun z₂ c₂ n t * expFun z₄ c₄ n t := by
  rw [wronskian_fin_two]
  simp only [Pi.sub_apply, Pi.mul_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (expFun z₁ c₁ n t + expFun z₂ c₂ n t) *
        fwdDiff seqShiftAut
          ((fun m ↦ expFun z₃ c₃ m t) + (fun m ↦ expFun z₄ c₄ m t)) n -
      (expFun z₃ c₃ n t + expFun z₄ c₄ n t) *
        fwdDiff seqShiftAut
          ((fun m ↦ expFun z₁ c₁ m t) + (fun m ↦ expFun z₂ c₂ m t)) n = _
  rw [fwdDiff_add, fwdDiff_add, Pi.add_apply, Pi.add_apply, fwdDiff_seqShiftAut_expFun hz₁,
    fwdDiff_seqShiftAut_expFun hz₂, fwdDiff_seqShiftAut_expFun hz₃, fwdDiff_seqShiftAut_expFun hz₄]
  ring

/-- Analytic formula for the reduced three-mode $\tau$-function
$\tau_{\mathrm{cdKP}}^\Delta(n, t) = W_2^\Delta(E_0 + E_1, E_1 + E_2)$ on
$\mathbb{Z} \times \mathbb{R}^3$. -/
theorem wronskian_seqShiftAut_two_expFun_pair {z : Fin 3 → ℝ} (hz : ∀ i, 1 + z i ≠ 0)
    (c : Fin 3 → ℝ) (t : Fin 3 → ℝ) (n : ℤ) :
    wronskian seqShiftAut
        ![fun m ↦ expFun (z 0) (c 0) m t + expFun (z 1) (c 1) m t,
          fun m ↦ expFun (z 1) (c 1) m t + expFun (z 2) (c 2) m t] n =
      (z 1 - z 0) * expFun (z 0) (c 0) n t * expFun (z 1) (c 1) n t +
        (z 2 - z 0) * expFun (z 0) (c 0) n t * expFun (z 2) (c 2) n t +
        (z 2 - z 1) * expFun (z 1) (c 1) n t * expFun (z 2) (c 2) n t := by
  rw [wronskian_seqShiftAut_two_expFun_add (hz 0) (hz 1) (hz 1) (hz 2)]
  ring

/-- Global strict negativity of $\tau_{\mathrm{cdKP}}^\Delta(n, t)$ on
$\mathbb{Z} \times \mathbb{R}^3$ whenever $-1 < z_2 < z_1 < z_0$. -/
theorem wronskian_seqShiftAut_two_expFun_pair_neg {z : Fin 3 → ℝ} (hz2 : -1 < z 2)
    (h21 : z 2 < z 1) (h10 : z 1 < z 0) (c : Fin 3 → ℝ) (t : Fin 3 → ℝ) (n : ℤ) :
    wronskian seqShiftAut
        ![fun m ↦ expFun (z 0) (c 0) m t + expFun (z 1) (c 1) m t,
          fun m ↦ expFun (z 1) (c 1) m t + expFun (z 2) (c 2) m t] n < 0 := by
  have hz : ∀ i : Fin 3, 1 + z i ≠ 0 := fun i ↦ by
    fin_cases i <;> dsimp <;> linarith
  have hp0 : 0 < expFun (z 0) (c 0) n t := expFun_pos (by linarith) (c 0) n t
  have hp1 : 0 < expFun (z 1) (c 1) n t := expFun_pos (by linarith) (c 1) n t
  have hp2 : 0 < expFun (z 2) (c 2) n t := expFun_pos hz2 (c 2) n t
  rw [wronskian_seqShiftAut_two_expFun_pair hz]
  have h1 : (z 1 - z 0) * expFun (z 0) (c 0) n t * expFun (z 1) (c 1) n t < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hp0) hp1
  have h2 : (z 2 - z 0) * expFun (z 0) (c 0) n t * expFun (z 2) (c 2) n t < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hp0) hp2
  have h3 : (z 2 - z 1) * expFun (z 1) (c 1) n t * expFun (z 2) (c 2) n t < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hp1) hp2
  linarith

/-- Global strict positivity of $\tau_{\mathrm{cdKP}}^\Delta(n, t)$ on
$\mathbb{Z} \times \mathbb{R}^3$ whenever $-1 < z_0 < z_1 < z_2$. -/
theorem wronskian_seqShiftAut_two_expFun_pair_pos {z : Fin 3 → ℝ} (hz0 : -1 < z 0)
    (h01 : z 0 < z 1) (h12 : z 1 < z 2) (c : Fin 3 → ℝ) (t : Fin 3 → ℝ) (n : ℤ) :
    0 < wronskian seqShiftAut
        ![fun m ↦ expFun (z 0) (c 0) m t + expFun (z 1) (c 1) m t,
          fun m ↦ expFun (z 1) (c 1) m t + expFun (z 2) (c 2) m t] n := by
  have hz : ∀ i : Fin 3, 1 + z i ≠ 0 := fun i ↦ by
    fin_cases i <;> dsimp <;> linarith
  have hp0 : 0 < expFun (z 0) (c 0) n t := expFun_pos hz0 (c 0) n t
  have hp1 : 0 < expFun (z 1) (c 1) n t := expFun_pos (by linarith) (c 1) n t
  have hp2 : 0 < expFun (z 2) (c 2) n t := expFun_pos (by linarith) (c 2) n t
  rw [wronskian_seqShiftAut_two_expFun_pair hz]
  have h1 : 0 < (z 1 - z 0) * expFun (z 0) (c 0) n t * expFun (z 1) (c 1) n t :=
    mul_pos (mul_pos (by linarith) hp0) hp1
  have h2 : 0 < (z 2 - z 0) * expFun (z 0) (c 0) n t * expFun (z 2) (c 2) n t :=
    mul_pos (mul_pos (by linarith) hp0) hp2
  have h3 : 0 < (z 2 - z 1) * expFun (z 1) (c 1) n t * expFun (z 2) (c 2) n t :=
    mul_pos (mul_pos (by linarith) hp1) hp2
  linarith

/-- Symmetric specialization $(z_0, z_1, z_2) = (z, 0, -z)$ with $0 < z < 1$
(such as $z = 1/2$): $\tau_{\mathrm{cdKP}}^\Delta(n, t) < 0$ everywhere on
$\mathbb{Z} \times \mathbb{R}^3$. -/
theorem wronskian_seqShiftAut_two_expFun_symmetric_neg {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (c : Fin 3 → ℝ) (t : Fin 3 → ℝ) (n : ℤ) :
    wronskian seqShiftAut
        ![fun m ↦ expFun z (c 0) m t + expFun 0 (c 1) m t,
          fun m ↦ expFun 0 (c 1) m t + expFun (-z) (c 2) m t] n < 0 := by
  let zVec : Fin 3 → ℝ := ![z, 0, -z]
  have hz2 : -1 < zVec 2 := by simp [zVec]; linarith
  have h21 : zVec 2 < zVec 1 := by simp [zVec]; linarith
  have h10 : zVec 1 < zVec 0 := by simp [zVec]; linarith
  simpa [zVec] using wronskian_seqShiftAut_two_expFun_pair_neg hz2 h21 h10 c t n

end AnalyticRealization

end Papers.arxiv_1404_3044
