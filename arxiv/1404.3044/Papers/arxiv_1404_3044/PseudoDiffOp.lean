module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Maohua Li, Jingsong He, "The wronskian solution of the constrained discrete KP hierarchy",
arXiv:1404.3044 (v1), https://arxiv.org/abs/1404.3044 (DOI: 10.1016/j.cnsns.2015.10.021).
Original paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Difference Calculus and Ring of Pseudo-Difference Operators

This module constructs the difference calculus (`shiftAutZPow`, `fwdDiff`, `adjDiff`) and the
genuine noncommutative associative ring `PseudoDiffOp R σ` of formal pseudo-difference operators
$$\sum_{k \le N} a_k \Lambda^k \qquad (a_k \in R)$$
attached to a commutative ring $R$ equipped with a shift automorphism $\sigma : R \simeq+* R$,
where $\Lambda = \sigma$ satisfies $\Lambda \circ a = \sigma(a) \Lambda$, $\Delta = \Lambda - 1$,
and $\Delta^{-1} = \sum_{j \ge 1} \Lambda^{-j}$.

## Main declarations

* `Papers.«arxiv-1404.3044».shiftAutZPow`, `Papers.«arxiv-1404.3044».fwdDiff`,
  `Papers.«arxiv-1404.3044».adjDiff`: integer powers of $\sigma$, forward difference
  $\Delta(a) = \sigma(a) - a$, and formal adjoint difference $\Delta^*(a) = \sigma^{-1}(a) - a$,
  with discrete Leibniz and binomial inversion identities.
* `Papers.«arxiv-1404.3044».PseudoDiffOp`, `Papers.«arxiv-1404.3044».PseudoDiffOp.instRing`:
  formal pseudo-difference operators with skew-convolution product.
* `Papers.«arxiv-1404.3044».PseudoDiffOp.ofCoeff`, `Papers.«arxiv-1404.3044».PseudoDiffOp.shift`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.shiftInv`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.shiftZPow`, `Papers.«arxiv-1404.3044».PseudoDiffOp.delta`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.deltaInv`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.deltaZPow`: canonical generators and inverse relations
  $\Delta \circ \Delta^{-1} = \Delta^{-1} \circ \Delta = 1$.
* `Papers.«arxiv-1404.3044».PseudoDiffOp.IsPureDiff`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.IsPureNeg`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.posPart`, `Papers.«arxiv-1404.3044».PseudoDiffOp.negPart`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.posPart_add_negPart`: exact splitting $P = P_+ + P_-$.

## Source correspondence

* Section 2 (eq. (2.1)) of
  `wronskian_solution_cdkpv25.tex` (`arXiv:1404.3044v1`).
-/

@[expose] public section

namespace Papers.arxiv_1404_3044

open Finset

section ShiftIter

variable {R : Type*} [CommRing R] (σ : R ≃+* R)

/-- Integer power $\sigma^k$ of a ring automorphism $\sigma : R \simeq+* R$, viewed as a ring
automorphism of $R$. -/
def shiftAutZPow (k : ℤ) : R ≃+* R :=
  ((σ : RingAut R) ^ k : RingAut R)

/-- Definitional equation for `shiftAutZPow`. -/
theorem shiftAutZPow_def (k : ℤ) :
    shiftAutZPow σ k = ((σ : RingAut R) ^ k : RingAut R) := rfl

@[simp, grind =]
theorem shiftAutZPow_zero : shiftAutZPow σ 0 = RingEquiv.refl R := zpow_zero (σ : RingAut R)

@[simp, grind =]
theorem shiftAutZPow_one : shiftAutZPow σ 1 = σ := zpow_one (σ : RingAut R)

@[simp, grind =]
theorem shiftAutZPow_neg_one : shiftAutZPow σ (-1) = σ.symm := zpow_neg_one (σ : RingAut R)

@[simp]
theorem shiftAutZPow_natCast (n : ℕ) :
    shiftAutZPow σ (n : ℤ) = ((σ : RingAut R) ^ n : RingAut R) :=
  zpow_natCast (σ : RingAut R) n

/-- Addition law $\sigma^{i + j}(a) = \sigma^i(\sigma^j(a))$ for integer powers of $\sigma$. -/
theorem shiftAutZPow_add (i j : ℤ) (a : R) :
    shiftAutZPow σ (i + j) a = shiftAutZPow σ i (shiftAutZPow σ j a) := by
  change (((σ : RingAut R) ^ (i + j) : RingAut R)) a =
    ((σ : RingAut R) ^ i : RingAut R) (((σ : RingAut R) ^ j : RingAut R) a)
  rw [zpow_add]
  rfl

/-- Cancellation law $\sigma^{-k}(\sigma^k(a)) = a$. -/
@[simp, grind =]
theorem shiftAutZPow_neg_apply (k : ℤ) (a : R) :
    shiftAutZPow σ (-k) (shiftAutZPow σ k a) = a := by
  rw [← shiftAutZPow_add, neg_add_cancel, shiftAutZPow_zero, RingEquiv.refl_apply]

/-- Forward difference operator $\Delta(a) = \sigma(a) - a$. -/
def fwdDiff (a : R) : R := σ a - a

/-- Definitional equation for `fwdDiff`. -/
theorem fwdDiff_def (a : R) : fwdDiff σ a = σ a - a := rfl

@[simp, grind =]
theorem fwdDiff_zero : fwdDiff σ 0 = 0 := by simp [fwdDiff_def]

@[simp, grind =]
theorem fwdDiff_one : fwdDiff σ 1 = 0 := by simp [fwdDiff_def]

@[simp, grind =]
theorem fwdDiff_add (a b : R) : fwdDiff σ (a + b) = fwdDiff σ a + fwdDiff σ b := by
  simp only [fwdDiff_def, map_add]; ring

@[simp, grind =]
theorem fwdDiff_neg (a : R) : fwdDiff σ (-a) = -fwdDiff σ a := by
  simp only [fwdDiff_def, map_neg]; ring

@[simp, grind =]
theorem fwdDiff_sub (a b : R) : fwdDiff σ (a - b) = fwdDiff σ a - fwdDiff σ b := by
  simp only [fwdDiff_def, map_sub]; ring

/-- Discrete Leibniz rule $\Delta(ab) = \sigma(a)\Delta(b) + \Delta(a)b$. -/
theorem fwdDiff_mul (a b : R) : fwdDiff σ (a * b) = σ a * fwdDiff σ b + fwdDiff σ a * b := by
  simp only [fwdDiff_def, map_mul]; ring

/-- Backward/adjoint difference operator $\Delta^*(a) = \sigma^{-1}(a) - a$. -/
def adjDiff (a : R) : R := σ.symm a - a

/-- Definitional equation for `adjDiff`. -/
theorem adjDiff_def (a : R) : adjDiff σ a = σ.symm a - a := rfl

@[simp, grind =]
theorem adjDiff_zero : adjDiff σ 0 = 0 := by simp [adjDiff_def]

@[simp, grind =]
theorem adjDiff_one : adjDiff σ 1 = 0 := by simp [adjDiff_def]

@[simp, grind =]
theorem adjDiff_add (a b : R) : adjDiff σ (a + b) = adjDiff σ a + adjDiff σ b := by
  simp only [adjDiff_def, map_add]; ring

@[simp, grind =]
theorem adjDiff_neg (a : R) : adjDiff σ (-a) = -adjDiff σ a := by
  simp only [adjDiff_def, map_neg]; ring

@[simp, grind =]
theorem adjDiff_sub (a b : R) : adjDiff σ (a - b) = adjDiff σ a - adjDiff σ b := by
  simp only [adjDiff_def, map_sub]; ring

/-- Adjoint discrete Leibniz rule $\Delta^*(ab) = \sigma^{-1}(a)\Delta^*(b) + \Delta^*(a)b$. -/
theorem adjDiff_mul (a b : R) :
    adjDiff σ (a * b) = σ.symm a * adjDiff σ b + adjDiff σ a * b := by
  simp only [adjDiff_def, map_mul]; ring

/-- Iterated forward difference $\Delta^n(a)$ written as a binomial sum of shifts. -/
theorem fwdDiff_iterate_eq_sum (n : ℕ) (a : R) :
    (fwdDiff σ)^[n] a =
      ∑ j ∈ Finset.range (n + 1),
        ((-1 : R) ^ (n - j) * (n.choose j : R)) * ((σ : RingAut R) ^ j) a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, fwdDiff_def]
    simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_natCast]
    have hshift :
        ∑ j ∈ Finset.range (n + 1),
          ((-1 : R) ^ (n - j) * ↑(n.choose j)) * σ (((σ : RingAut R) ^ j) a) =
        ∑ j ∈ Finset.Ico 1 (n + 2),
          ((-1 : R) ^ (n + 1 - j) * ↑(n.choose (j - 1))) * ((σ : RingAut R) ^ j) a := by
      refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
      · intro j₁ _ j₂ _ h; exact Nat.succ_injective h
      · intro j hj
        rw [Finset.mem_coe, Finset.mem_Ico] at hj
        exact ⟨j - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)),
          Nat.sub_add_cancel (by omega)⟩
      · intro j _
        rw [Nat.add_sub_add_right, Nat.add_sub_cancel, RingAut.coe_pow, RingAut.coe_pow,
          ← Function.iterate_succ_apply' (f := ⇑σ)]
    rw [hshift, Finset.sum_Ico_eq_sum_range]
    have h1 :
        ∑ x ∈ Finset.range (n + 2 - 1),
          ((-1 : R) ^ (n + 1 - (1 + x)) * ↑(n.choose (1 + x - 1))) *
            ((σ : RingAut R) ^ (1 + x)) a =
        ∑ j ∈ Finset.range n,
          ((-1 : R) ^ (n - j) * ↑(n.choose j)) * ((σ : RingAut R) ^ (j + 1)) a +
          ((-1 : R) ^ 0 * ↑(n.choose n)) * ((σ : RingAut R) ^ (n + 1)) a := by
      rw [show n + 2 - 1 = n + 1 by omega, Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' : j < n := Finset.mem_range.mp hj
        rw [show n + 1 - (1 + j) = n - j by omega, show 1 + j - 1 = j by omega,
          show 1 + j = j + 1 by omega]
      · rw [show n + 1 - (1 + n) = 0 by omega, show 1 + n - 1 = n by omega,
          show 1 + n = n + 1 by omega]
    rw [h1]
    have h2 :
        ∑ j ∈ Finset.range (n + 1),
          ((-1 : R) ^ (n - j) * ↑(n.choose j)) * ((σ : RingAut R) ^ j) a =
        ((-1 : R) ^ n * ↑(n.choose 0)) * ((σ : RingAut R) ^ 0) a +
          ∑ j ∈ Finset.range n,
            ((-1 : R) ^ (n - (j + 1)) * ↑(n.choose (j + 1))) *
              ((σ : RingAut R) ^ (j + 1)) a := by
      rw [Finset.sum_range_succ', Nat.sub_zero]
      exact add_comm _ _
    have h3 :
        ∑ j ∈ Finset.range n,
          ((-1 : R) ^ (n + 1 - (j + 1)) * ↑((n + 1).choose (j + 1))) *
            ((σ : RingAut R) ^ (j + 1)) a =
        ∑ j ∈ Finset.range n,
          ((-1 : R) ^ (n - j) * ↑(n.choose j)) * ((σ : RingAut R) ^ (j + 1)) a -
        ∑ j ∈ Finset.range n,
          ((-1 : R) ^ (n - (j + 1)) * ↑(n.choose (j + 1))) *
            ((σ : RingAut R) ^ (j + 1)) a := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j < n := Finset.mem_range.mp hj
      rw [Nat.add_sub_add_right, Nat.choose_succ_succ, Nat.cast_add]
      have hexp : n - j = (n - (j + 1)) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ']
    have h3' :
        ∑ j ∈ Finset.range n,
          ((-1 : R) ^ (n + 1 - (j + 1)) * ↑((n + 1).choose (j + 1))) *
            ((σ : RingAut R) ^ (j + 1)) a =
        ∑ j ∈ Finset.range n,
          ((-1 : R) ^ (n - j) * ↑(n.choose j)) * ((σ : RingAut R) ^ (j + 1)) a -
        ∑ j ∈ Finset.range n,
          ((-1 : R) ^ (n - (j + 1)) * ↑(n.choose (j + 1))) *
            ((σ : RingAut R) ^ (j + 1)) a := h3
    rw [h3']
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one,
      one_mul, Nat.sub_zero, pow_succ]
    ring

/-- Inverse binomial expansion: $\sigma^n(a) = \sum_{j=0}^n \binom{n}{j} \Delta^j(a)$. -/
theorem shift_pow_eq_sum_fwdDiff (n : ℕ) (a : R) :
    ((σ : RingAut R) ^ n) a =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : R) * (fwdDiff σ)^[j] a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [RingAut.coe_pow, Function.iterate_succ_apply', ← RingAut.coe_pow, ih, map_sum]
    have hstep (x : R) : σ x = x + fwdDiff σ x := by simp [fwdDiff_def]
    simp_rw [map_mul, map_natCast, hstep, mul_add, Finset.sum_add_distrib]
    have hreindex :
        ∑ j ∈ Finset.range (n + 1), (n.choose j : R) * fwdDiff σ ((fwdDiff σ)^[j] a) =
        ∑ j ∈ Finset.range n, (n.choose j : R) * (fwdDiff σ)^[j + 1] a +
          (n.choose n : R) * (fwdDiff σ)^[n + 1] a := by
      rw [Finset.sum_range_succ]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_) ?_
      · rw [← Function.iterate_succ_apply' (f := fwdDiff σ)]
      · rw [← Function.iterate_succ_apply' (f := fwdDiff σ)]
    rw [hreindex,
      Finset.sum_range_succ' (f := fun j ↦ (n.choose j : R) * (fwdDiff σ)^[j] a),
      Finset.sum_range_succ (f := fun j ↦ ((n + 1).choose j : R) * (fwdDiff σ)^[j] a),
      Finset.sum_range_succ' (f := fun j ↦ ((n + 1).choose j : R) * (fwdDiff σ)^[j] a)]
    have hcomb :
        ∑ j ∈ Finset.range n, ((n + 1).choose (j + 1) : R) * (fwdDiff σ)^[j + 1] a =
        ∑ j ∈ Finset.range n, (n.choose (j + 1) : R) * (fwdDiff σ)^[j + 1] a +
          ∑ j ∈ Finset.range n, (n.choose j : R) * (fwdDiff σ)^[j + 1] a := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, add_mul, add_comm]
    rw [hcomb]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
    ring

end ShiftIter

/-! ### Formal pseudo-difference operators in the $\Lambda$-basis -/

/-- A formal pseudo-difference operator $\sum_{k \le N} c_k \Lambda^k$ over a commutative ring $R$
with shift automorphism $\sigma : R \simeq+* R$, represented by $\mathbb{Z}$-indexed coefficients
with an upper order cutoff `exists_bound`. -/
@[ext]
structure PseudoDiffOp (R : Type*) [CommRing R] (σ : R ≃+* R) where
  /-- The coefficient $c_k \in R$ of $\Lambda^k$ for $k \in \mathbb{Z}$. -/
  coeff : ℤ → R
  /-- Existence of an upper order bound above which all coefficients vanish. -/
  exists_bound : ∃ N : ℤ, ∀ k > N, coeff k = 0

namespace PseudoDiffOp

variable {R : Type*} [CommRing R] {σ : R ≃+* R}

/-- Definitional projection for `PseudoDiffOp.coeff`. -/
theorem coeff_def (c : ℤ → R) (h : ∃ N : ℤ, ∀ k > N, c k = 0) :
    (PseudoDiffOp.mk (σ := σ) c h).coeff = c := rfl

@[simp]
theorem coeff_mk (c : ℤ → R) (h : ∃ N : ℤ, ∀ k > N, c k = 0) (k : ℤ) :
    (PseudoDiffOp.mk (σ := σ) c h).coeff k = c k := rfl

/-- Choose an upper order bound for a pseudo-difference operator $P$. -/
noncomputable def orderBound (P : PseudoDiffOp R σ) : ℤ :=
  Classical.choose P.exists_bound

/-- Every coefficient of $P$ strictly above `P.orderBound` vanishes. -/
theorem coeff_eq_zero_of_gt_orderBound (P : PseudoDiffOp R σ) {k : ℤ} (hk : P.orderBound < k) :
    P.coeff k = 0 :=
  Classical.choose_spec P.exists_bound k hk

/-- Zero pseudo-difference operator. -/
instance instZero : Zero (PseudoDiffOp R σ) where
  zero := ⟨0, ⟨0, fun _ _ ↦ rfl⟩⟩

@[simp, grind =]
theorem coeff_zero (k : ℤ) : (0 : PseudoDiffOp R σ).coeff k = 0 := rfl

/-- Canonical inhabited instance for pseudo-difference operators. -/
instance instInhabited : Inhabited (PseudoDiffOp R σ) := ⟨0⟩

/-- Addition of pseudo-difference operators. -/
instance instAdd : Add (PseudoDiffOp R σ) where
  add P Q := ⟨fun k ↦ P.coeff k + Q.coeff k, by
    obtain ⟨N₁, hN₁⟩ := P.exists_bound
    obtain ⟨N₂, hN₂⟩ := Q.exists_bound
    exact ⟨max N₁ N₂, fun k hk ↦ by
      rw [hN₁ k (lt_of_le_of_lt (le_max_left _ _) hk),
        hN₂ k (lt_of_le_of_lt (le_max_right _ _) hk), add_zero]⟩⟩

@[simp, grind =]
theorem coeff_add (P Q : PseudoDiffOp R σ) (k : ℤ) :
    (P + Q).coeff k = P.coeff k + Q.coeff k := rfl

/-- Negation of pseudo-difference operators. -/
instance instNeg : Neg (PseudoDiffOp R σ) where
  neg P := ⟨fun k ↦ -P.coeff k, by
    obtain ⟨N, hN⟩ := P.exists_bound
    exact ⟨N, fun k hk ↦ by rw [hN k hk, neg_zero]⟩⟩

@[simp, grind =]
theorem coeff_neg (P : PseudoDiffOp R σ) (k : ℤ) : (-P).coeff k = -P.coeff k := rfl

/-- Subtraction of pseudo-difference operators. -/
instance instSub : Sub (PseudoDiffOp R σ) where
  sub P Q := ⟨fun k ↦ P.coeff k - Q.coeff k, by
    obtain ⟨N₁, hN₁⟩ := P.exists_bound
    obtain ⟨N₂, hN₂⟩ := Q.exists_bound
    exact ⟨max N₁ N₂, fun k hk ↦ by
      rw [hN₁ k (lt_of_le_of_lt (le_max_left _ _) hk),
        hN₂ k (lt_of_le_of_lt (le_max_right _ _) hk), sub_zero]⟩⟩

@[simp, grind =]
theorem coeff_sub (P Q : PseudoDiffOp R σ) (k : ℤ) :
    (P - Q).coeff k = P.coeff k - Q.coeff k := rfl

/-- Scalar multiplication by `ℕ`. -/
instance instNSMul : SMul ℕ (PseudoDiffOp R σ) where
  smul n P := ⟨fun k ↦ n • P.coeff k, by
    obtain ⟨N, hN⟩ := P.exists_bound
    exact ⟨N, fun k hk ↦ by rw [hN k hk, smul_zero]⟩⟩

/-- Scalar multiplication by `ℤ`. -/
instance instZSMul : SMul ℤ (PseudoDiffOp R σ) where
  smul n P := ⟨fun k ↦ n • P.coeff k, by
    obtain ⟨N, hN⟩ := P.exists_bound
    exact ⟨N, fun k hk ↦ by rw [hN k hk, smul_zero]⟩⟩

/-- Additive commutative group structure on `PseudoDiffOp R σ`. -/
instance instAddCommGroup : AddCommGroup (PseudoDiffOp R σ) where
  add_assoc P Q S := by ext k; exact add_assoc (P.coeff k) (Q.coeff k) (S.coeff k)
  zero_add P := by ext k; exact zero_add (P.coeff k)
  add_zero P := by ext k; exact add_zero (P.coeff k)
  nsmul n P := n • P
  nsmul_zero P := by ext k; exact zero_smul ℕ (P.coeff k)
  nsmul_succ n P := by ext k; exact succ_nsmul (P.coeff k) n
  zsmul n P := n • P
  zsmul_zero' P := by ext k; exact zero_smul ℤ (P.coeff k)
  zsmul_succ' n P := by
    ext k
    change (↑(n.succ) : ℤ) • P.coeff k = (↑n : ℤ) • P.coeff k + P.coeff k
    rw [Nat.cast_succ, add_smul, one_smul]
  zsmul_neg' n P := by
    ext k
    change Int.negSucc n • P.coeff k = -((↑(n.succ) : ℤ) • P.coeff k)
    rw [negSucc_zsmul, natCast_zsmul]
  neg_add_cancel P := by ext k; exact neg_add_cancel (P.coeff k)
  add_comm P Q := by ext k; exact add_comm (P.coeff k) (Q.coeff k)
  sub_eq_add_neg P Q := by ext k; exact sub_eq_add_neg (P.coeff k) (Q.coeff k)

@[simp, grind =]
theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → PseudoDiffOp R σ) (k : ℤ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]

/-- Identity pseudo-difference operator $1 = 1 \cdot \Lambda^0$. -/
noncomputable instance instOne : One (PseudoDiffOp R σ) where
  one := ⟨fun k ↦ if k = 0 then 1 else 0, ⟨0, fun k hk ↦ by simp [ne_of_gt hk]⟩⟩

@[simp, grind =]
theorem coeff_one (k : ℤ) : (1 : PseudoDiffOp R σ).coeff k = if k = 0 then 1 else 0 := rfl

/-- Skew convolution multiplication of pseudo-difference operators:
$(P \circ Q)_k = \sum_{i + j = k} P_i \, \sigma^i(Q_j)$, where the sum ranges over the finite
interval $[k - N_Q, N_P]$. -/
noncomputable def mulCoeff (P Q : PseudoDiffOp R σ) (k : ℤ) : R :=
  ∑ i ∈ Finset.Icc (k - Q.orderBound) P.orderBound,
    P.coeff i * shiftAutZPow σ i (Q.coeff (k - i))

/-- Independence of the skew convolution sum from the chosen upper bounds $N_P, N_Q$. -/
theorem mulCoeff_eq_sum_Icc (P Q : PseudoDiffOp R σ) (k N₁ N₂ : ℤ)
    (hN₁ : ∀ i > N₁, P.coeff i = 0) (hN₂ : ∀ j > N₂, Q.coeff j = 0) :
    mulCoeff P Q k = ∑ i ∈ Finset.Icc (k - N₂) N₁,
      P.coeff i * shiftAutZPow σ i (Q.coeff (k - i)) := by
  let a := min (k - Q.orderBound) (k - N₂)
  let b := max P.orderBound N₁
  have hL :
      ∑ i ∈ Finset.Icc (k - Q.orderBound) P.orderBound,
        P.coeff i * shiftAutZPow σ i (Q.coeff (k - i)) =
      ∑ i ∈ Finset.Icc a b, P.coeff i * shiftAutZPow σ i (Q.coeff (k - i)) := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)) ?_
    intro i _ hi
    simp only [Finset.mem_Icc, not_and_or, not_le] at hi
    rcases hi with hlt | hgt
    · rw [Q.coeff_eq_zero_of_gt_orderBound (by omega), map_zero, mul_zero]
    · rw [P.coeff_eq_zero_of_gt_orderBound hgt, zero_mul]
  have hR :
      ∑ i ∈ Finset.Icc (k - N₂) N₁, P.coeff i * shiftAutZPow σ i (Q.coeff (k - i)) =
      ∑ i ∈ Finset.Icc a b, P.coeff i * shiftAutZPow σ i (Q.coeff (k - i)) := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc (min_le_right _ _) (le_max_right _ _)) ?_
    intro i _ hi
    simp only [Finset.mem_Icc, not_and_or, not_le] at hi
    rcases hi with hlt | hgt
    · rw [hN₂ (k - i) (by omega), map_zero, mul_zero]
    · rw [hN₁ i hgt, zero_mul]
  exact hL.trans hR.symm

/-- Multiplication of pseudo-difference operators. -/
noncomputable instance instMul : Mul (PseudoDiffOp R σ) where
  mul P Q := ⟨mulCoeff P Q, ⟨P.orderBound + Q.orderBound, fun k hk ↦ by
    unfold mulCoeff
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_Icc] at hi
    omega⟩⟩

/-- Coefficient formula for $P \circ Q$ on any valid upper-bound interval. -/
theorem coeff_mul_eq_sum_Icc (P Q : PseudoDiffOp R σ) (k N₁ N₂ : ℤ)
    (hN₁ : ∀ i > N₁, P.coeff i = 0) (hN₂ : ∀ j > N₂, Q.coeff j = 0) :
    (P * Q).coeff k = ∑ i ∈ Finset.Icc (k - N₂) N₁,
      P.coeff i * shiftAutZPow σ i (Q.coeff (k - i)) :=
  mulCoeff_eq_sum_Icc P Q k N₁ N₂ hN₁ hN₂

/-- Coefficient formula for $P \circ Q$ using canonical `orderBound`s. -/
theorem coeff_mul (P Q : PseudoDiffOp R σ) (k : ℤ) :
    (P * Q).coeff k = ∑ i ∈ Finset.Icc (k - Q.orderBound) P.orderBound,
      P.coeff i * shiftAutZPow σ i (Q.coeff (k - i)) := rfl

private lemma coeff_mul_assoc (P Q S : PseudoDiffOp R σ) (k : ℤ) :
    ((P * Q) * S).coeff k = (P * (Q * S)).coeff k := by
  let NP := P.orderBound
  let NQ := Q.orderBound
  let NS := S.orderBound
  have hP : ∀ i > NP, P.coeff i = 0 := fun i hi ↦ P.coeff_eq_zero_of_gt_orderBound hi
  have hQ : ∀ i > NQ, Q.coeff i = 0 := fun i hi ↦ Q.coeff_eq_zero_of_gt_orderBound hi
  have hS : ∀ i > NS, S.coeff i = 0 := fun i hi ↦ S.coeff_eq_zero_of_gt_orderBound hi
  have hPQ : ∀ i > NP + NQ, (P * Q).coeff i = 0 := fun i hi ↦ by
    rw [coeff_mul_eq_sum_Icc P Q i NP NQ hP hQ]
    exact Finset.sum_eq_zero fun j hj ↦ by simp only [Finset.mem_Icc] at hj; omega
  have hQS : ∀ i > NQ + NS, (Q * S).coeff i = 0 := fun i hi ↦ by
    rw [coeff_mul_eq_sum_Icc Q S i NQ NS hQ hS]
    exact Finset.sum_eq_zero fun j hj ↦ by simp only [Finset.mem_Icc] at hj; omega
  rw [coeff_mul_eq_sum_Icc (P * Q) S k (NP + NQ) NS hPQ hS,
    coeff_mul_eq_sum_Icc P (Q * S) k NP (NQ + NS) hP hQS]
  have hL :
      ∑ m ∈ Finset.Icc (k - NS) (NP + NQ), (P * Q).coeff m * shiftAutZPow σ m (S.coeff (k - m)) =
      ∑ m ∈ Finset.Icc (k - NS) (NP + NQ),
        ∑ i ∈ Finset.Icc (k - NQ - NS) NP,
          P.coeff i * shiftAutZPow σ i (Q.coeff (m - i)) *
            shiftAutZPow σ m (S.coeff (k - m)) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp only [Finset.mem_Icc] at hm
    rw [coeff_mul_eq_sum_Icc P Q m NP NQ hP hQ, Finset.sum_mul]
    refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) le_rfl) ?_
    intro i _ hi
    simp only [Finset.mem_Icc, not_and_or, not_le] at hi
    rcases hi with hlt | hgt
    · rw [hQ (m - i) (by omega), map_zero, mul_zero, zero_mul]
    · rw [hP i hgt, zero_mul, zero_mul]
  rw [hL, Finset.sum_comm]
  refine Finset.sum_congr (by rw [sub_sub]) fun i hi ↦ ?_
  simp only [Finset.mem_Icc] at hi
  rw [coeff_mul_eq_sum_Icc Q S (k - i) NQ NS hQ hS, map_sum, Finset.mul_sum]
  have hR :
      ∑ j ∈ Finset.Icc (k - i - NS) NQ,
        P.coeff i * shiftAutZPow σ i (Q.coeff j * shiftAutZPow σ j (S.coeff (k - i - j))) =
      ∑ m ∈ Finset.Icc (k - NS) (i + NQ),
        P.coeff i * shiftAutZPow σ i (Q.coeff (m - i)) *
          shiftAutZPow σ m (S.coeff (k - m)) := by
    refine Finset.sum_nbij (· + i) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ _ j₂ _ h; exact add_right_cancel h
    · intro m hm
      rw [Finset.mem_coe, Finset.mem_Icc] at hm
      exact ⟨m - i, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), sub_add_cancel m i⟩
    · intro j _
      rw [map_mul, ← shiftAutZPow_add, add_sub_cancel_right,
        show k - i - j = k - (j + i) by omega, add_comm i j, mul_assoc]
  rw [hR]
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (by omega)) ?_
  intro m _ hm
  simp only [Finset.mem_Icc, not_and_or, not_le] at hm
  rcases hm with hlt | hgt
  · have hlt' : k - m > NS := by omega
    rw [hS (k - m) hlt', map_zero, mul_zero]
  · rw [hQ (m - i) (by omega), map_zero, mul_zero, zero_mul]

/-- Associative noncommutative ring structure on `PseudoDiffOp R σ`. -/
noncomputable instance instRing : Ring (PseudoDiffOp R σ) where
  mul_assoc P Q S := by ext k; exact coeff_mul_assoc P Q S k
  one_mul P := by
    ext k
    rw [coeff_mul_eq_sum_Icc 1 P k 0 P.orderBound (fun i hi ↦ by simp [ne_of_gt hi])
      (fun j hj ↦ P.coeff_eq_zero_of_gt_orderBound hj)]
    by_cases hk : k - P.orderBound ≤ 0
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi; simp [hi]
      · intro h0; exact absurd (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩) h0
    · rw [Finset.sum_eq_zero fun i hi ↦ by
        simp only [Finset.mem_Icc] at hi; omega]
      exact (P.coeff_eq_zero_of_gt_orderBound (by omega)).symm
  mul_one P := by
    ext k
    rw [coeff_mul_eq_sum_Icc P 1 k P.orderBound 0
      (fun i hi ↦ P.coeff_eq_zero_of_gt_orderBound hi) (fun j hj ↦ by simp [ne_of_gt hj])]
    by_cases hk : k ≤ P.orderBound
    · rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hi
        have hki : k - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hi)
        simp [hki]
      · intro h0; exact absurd (Finset.mem_Icc.mpr ⟨by omega, hk⟩) h0
    · rw [Finset.sum_eq_zero fun i hi ↦ by
        simp only [Finset.mem_Icc] at hi; omega]
      exact (P.coeff_eq_zero_of_gt_orderBound (by omega)).symm
  left_distrib P Q S := by
    ext k
    let N := max Q.orderBound S.orderBound
    have hQ : ∀ j > N, Q.coeff j = 0 := fun j hj ↦
      Q.coeff_eq_zero_of_gt_orderBound (lt_of_le_of_lt (le_max_left _ _) hj)
    have hS : ∀ j > N, S.coeff j = 0 := fun j hj ↦
      S.coeff_eq_zero_of_gt_orderBound (lt_of_le_of_lt (le_max_right _ _) hj)
    have hQS : ∀ j > N, (Q + S).coeff j = 0 := fun j hj ↦ by
      rw [coeff_add, hQ j hj, hS j hj, add_zero]
    rw [coeff_mul_eq_sum_Icc P (Q + S) k P.orderBound N
        (fun i hi ↦ P.coeff_eq_zero_of_gt_orderBound hi) hQS,
      coeff_add,
      coeff_mul_eq_sum_Icc P Q k P.orderBound N
        (fun i hi ↦ P.coeff_eq_zero_of_gt_orderBound hi) hQ,
      coeff_mul_eq_sum_Icc P S k P.orderBound N
        (fun i hi ↦ P.coeff_eq_zero_of_gt_orderBound hi) hS,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coeff_add, map_add, mul_add]
  right_distrib P Q S := by
    ext k
    let N := max P.orderBound Q.orderBound
    have hP : ∀ i > N, P.coeff i = 0 := fun i hi ↦
      P.coeff_eq_zero_of_gt_orderBound (lt_of_le_of_lt (le_max_left _ _) hi)
    have hQ : ∀ i > N, Q.coeff i = 0 := fun i hi ↦
      Q.coeff_eq_zero_of_gt_orderBound (lt_of_le_of_lt (le_max_right _ _) hi)
    have hPQ : ∀ i > N, (P + Q).coeff i = 0 := fun i hi ↦ by
      rw [coeff_add, hP i hi, hQ i hi, add_zero]
    rw [coeff_mul_eq_sum_Icc (P + Q) S k N S.orderBound hPQ
        (fun j hj ↦ S.coeff_eq_zero_of_gt_orderBound hj),
      coeff_add,
      coeff_mul_eq_sum_Icc P S k N S.orderBound hP
        (fun j hj ↦ S.coeff_eq_zero_of_gt_orderBound hj),
      coeff_mul_eq_sum_Icc Q S k N S.orderBound hQ
        (fun j hj ↦ S.coeff_eq_zero_of_gt_orderBound hj),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coeff_add, add_mul]
  zero_mul P := by
    ext k
    rw [coeff_mul_eq_sum_Icc 0 P k 0 P.orderBound (fun _ _ ↦ rfl)
      (fun j hj ↦ P.coeff_eq_zero_of_gt_orderBound hj)]
    simp
  mul_zero P := by
    ext k
    rw [coeff_mul_eq_sum_Icc P 0 k P.orderBound 0
      (fun i hi ↦ P.coeff_eq_zero_of_gt_orderBound hi) (fun _ _ ↦ rfl)]
    simp

/-! ### Canonical generators: scalars, shift powers $\Lambda^k$, and $\Delta, \Delta^{-1}$ -/

/-- Embedding a coefficient $a \in R$ as the order-zero multiplication operator
$a \cdot \Lambda^0$. -/
noncomputable def ofCoeff : R →+* PseudoDiffOp R σ where
  toFun a := ⟨fun k ↦ if k = 0 then a else 0, ⟨0, fun k hk ↦ by simp [ne_of_gt hk]⟩⟩
  map_one' := rfl
  map_mul' a b := by
    ext k
    change (if k = 0 then a * b else 0) =
      (⟨fun j ↦ if j = 0 then a else 0,
        ⟨0, fun j hj ↦ by simp [ne_of_gt hj]⟩⟩ *
       ⟨fun j ↦ if j = 0 then b else 0,
        ⟨0, fun j hj ↦ by simp [ne_of_gt hj]⟩⟩ :
        PseudoDiffOp R σ).coeff k
    rw [coeff_mul_eq_sum_Icc _ _ k 0 0 (fun i hi ↦ by simp [ne_of_gt hi])
      (fun j hj ↦ by simp [ne_of_gt hj])]
    by_cases hk : k = 0
    · subst hk; simp
    · simp only [hk, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi0 : i = 0
      · subst hi0; simp [hk]
      · simp [hi0]
  map_zero' := by ext k; change (if k = 0 then (0 : R) else 0) = 0; simp
  map_add' a b := by
    ext k
    change (if k = 0 then a + b else 0) =
      (if k = 0 then a else 0) + (if k = 0 then b else 0)
    by_cases hk : k = 0 <;> simp [hk]

/-- Definitional equation for `ofCoeff`. -/
theorem ofCoeff_def (a : R) :
    (ofCoeff (σ := σ) a).coeff = fun k ↦ if k = 0 then a else 0 := rfl

@[simp, grind =]
theorem coeff_ofCoeff (a : R) (k : ℤ) :
    (ofCoeff (σ := σ) a).coeff k = if k = 0 then a else 0 := rfl

theorem ofCoeff_injective : Function.Injective (ofCoeff (σ := σ)) := by
  intro a b h
  have := congrArg (fun P : PseudoDiffOp R σ ↦ P.coeff 0) h
  simpa using this

/-- The monomial shift operator $\Lambda^m$ for $m \in \mathbb{Z}$. -/
noncomputable def shiftZPow (m : ℤ) : PseudoDiffOp R σ :=
  ⟨fun k ↦ if k = m then 1 else 0, ⟨m, fun k hk ↦ by simp [ne_of_gt hk]⟩⟩

/-- Definitional equation for `shiftZPow`. -/
theorem shiftZPow_def (m : ℤ) :
    (shiftZPow (σ := σ) m).coeff = fun k ↦ if k = m then 1 else 0 := rfl

@[simp, grind =]
theorem coeff_shiftZPow (m k : ℤ) :
    (shiftZPow (σ := σ) m).coeff k = if k = m then 1 else 0 := rfl

@[simp, grind =]
theorem shiftZPow_zero : shiftZPow (σ := σ) 0 = 1 := rfl

/-- The forward shift operator $\Lambda = \Lambda^1$. -/
noncomputable def shift : PseudoDiffOp R σ := shiftZPow 1

/-- The backward shift operator $\Lambda^{-1}$. -/
noncomputable def shiftInv : PseudoDiffOp R σ := shiftZPow (-1)

theorem shift_def : (shift (σ := σ)) = shiftZPow 1 := rfl
theorem shiftInv_def : (shiftInv (σ := σ)) = shiftZPow (-1) := rfl

/-- Left multiplication by `ofCoeff a` scales every coefficient by $a$. -/
@[simp, grind =]
theorem coeff_ofCoeff_mul (a : R) (P : PseudoDiffOp R σ) (k : ℤ) :
    (ofCoeff a * P).coeff k = a * P.coeff k := by
  rw [coeff_mul_eq_sum_Icc _ _ k 0 P.orderBound (fun i hi ↦ by simp [ne_of_gt hi])
    (fun j hj ↦ P.coeff_eq_zero_of_gt_orderBound hj)]
  by_cases hk : k - P.orderBound ≤ 0
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi; simp [hi]
    · intro h0; exact absurd (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩) h0
  · rw [Finset.sum_eq_zero fun i hi ↦ by simp only [Finset.mem_Icc] at hi; omega]
    rw [P.coeff_eq_zero_of_gt_orderBound (by omega), mul_zero]

/-- Right multiplication by `ofCoeff a` twists the $k$-th coefficient by $\sigma^k(a)$. -/
@[simp, grind =]
theorem coeff_mul_ofCoeff (P : PseudoDiffOp R σ) (a : R) (k : ℤ) :
    (P * ofCoeff a).coeff k = P.coeff k * shiftAutZPow σ k a := by
  rw [coeff_mul_eq_sum_Icc _ _ k P.orderBound 0 (fun i hi ↦ P.coeff_eq_zero_of_gt_orderBound hi)
    (fun j hj ↦ by simp [ne_of_gt hj])]
  by_cases hk : k ≤ P.orderBound
  · rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hi
      have hki : k - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hi)
      simp [hki]
    · intro h0; exact absurd (Finset.mem_Icc.mpr ⟨by omega, hk⟩) h0
  · rw [Finset.sum_eq_zero fun i hi ↦ by simp only [Finset.mem_Icc] at hi; omega]
    rw [P.coeff_eq_zero_of_gt_orderBound (by omega), zero_mul]

/-- Left multiplication by $\Lambda^m$ shifts indices and applies $\sigma^m$. -/
@[simp, grind =]
theorem coeff_shiftZPow_mul (m : ℤ) (P : PseudoDiffOp R σ) (k : ℤ) :
    (shiftZPow m * P).coeff k = shiftAutZPow σ m (P.coeff (k - m)) := by
  rw [coeff_mul_eq_sum_Icc _ _ k m P.orderBound (fun i hi ↦ by simp [ne_of_gt hi])
    (fun j hj ↦ P.coeff_eq_zero_of_gt_orderBound hj)]
  by_cases hk : k - P.orderBound ≤ m
  · rw [Finset.sum_eq_single m]
    · simp
    · intro i _ hi; simp [hi]
    · intro h0; exact absurd (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩) h0
  · rw [Finset.sum_eq_zero fun i hi ↦ by simp only [Finset.mem_Icc] at hi; omega]
    rw [P.coeff_eq_zero_of_gt_orderBound (by omega), map_zero]

/-- Right multiplication by $\Lambda^m$ shifts indices without twisting coefficients. -/
@[simp, grind =]
theorem coeff_mul_shiftZPow (P : PseudoDiffOp R σ) (m : ℤ) (k : ℤ) :
    (P * shiftZPow m).coeff k = P.coeff (k - m) := by
  rw [coeff_mul_eq_sum_Icc _ _ k P.orderBound m (fun i hi ↦ P.coeff_eq_zero_of_gt_orderBound hi)
    (fun j hj ↦ by simp [ne_of_gt hj])]
  by_cases hk : k - m ≤ P.orderBound
  · rw [Finset.sum_eq_single (k - m)]
    · simp
    · intro i _ hi
      have hne : k - i ≠ m := by omega
      simp [hne]
    · intro h0; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩) h0
  · rw [Finset.sum_eq_zero fun i hi ↦ by simp only [Finset.mem_Icc] at hi; omega]
    rw [P.coeff_eq_zero_of_gt_orderBound (by omega)]

/-- Commutation relation $\Lambda^m \circ a = \sigma^m(a) \circ \Lambda^m$. -/
theorem shiftZPow_mul_ofCoeff (m : ℤ) (a : R) :
    shiftZPow (σ := σ) m * ofCoeff a = ofCoeff (shiftAutZPow σ m a) * shiftZPow m := by
  ext k
  by_cases hk : k = m
  · subst hk; simp
  · simp [hk, sub_ne_zero.mpr hk]

/-- Multiplication law $\Lambda^m \circ \Lambda^n = \Lambda^{m + n}$. -/
@[simp, grind =]
theorem shiftZPow_mul_shiftZPow (m n : ℤ) :
    shiftZPow (σ := σ) m * shiftZPow n = shiftZPow (m + n) := by
  ext k
  simp only [coeff_shiftZPow_mul, coeff_shiftZPow]
  by_cases hk : k = m + n
  · subst hk; simp
  · have hkm : k - m ≠ n := by omega
    simp [hk, hkm]

/-- Natural power of $\Lambda$ equals `shiftZPow (n : ℤ)`. -/
@[simp]
theorem shift_pow (n : ℕ) : (shift (σ := σ)) ^ n = shiftZPow (n : ℤ) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, shiftZPow_zero]
  | succ n ih =>
    rw [pow_succ, ih, shift_def, shiftZPow_mul_shiftZPow, Nat.cast_succ]

/-- Natural power of $\Lambda^{-1}$ equals `shiftZPow (-(n : ℤ))`. -/
@[simp]
theorem shiftInv_pow (n : ℕ) : (shiftInv (σ := σ)) ^ n = shiftZPow (-(n : ℤ)) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, neg_zero, shiftZPow_zero]
  | succ n ih =>
    rw [pow_succ, ih, shiftInv_def, shiftZPow_mul_shiftZPow]
    congr 1; omega

/-- The forward-difference operator $\Delta = \Lambda - 1$. -/
noncomputable def delta : PseudoDiffOp R σ := shift - 1

/-- Definitional equation for `delta`. -/
theorem delta_def : (delta (σ := σ)) = shift - 1 := rfl

@[simp, grind =]
theorem coeff_delta (k : ℤ) :
    (delta (σ := σ)).coeff k = (if k = 1 then 1 else 0) - (if k = 0 then 1 else 0) := rfl

/-- The formal inverse difference operator $\Delta^{-1} = \sum_{j \ge 1} \Lambda^{-j}$. -/
noncomputable def deltaInv : PseudoDiffOp R σ :=
  ⟨fun k ↦ if k < 0 then 1 else 0, ⟨-1, fun k hk ↦ by simp [not_lt.mpr (by omega : 0 ≤ k)]⟩⟩

/-- Definitional equation for `deltaInv`. -/
theorem deltaInv_def :
    (deltaInv (σ := σ)).coeff = fun k ↦ if k < 0 then 1 else 0 := rfl

@[simp, grind =]
theorem coeff_deltaInv (k : ℤ) :
    (deltaInv (σ := σ)).coeff k = if k < 0 then 1 else 0 := rfl

/-- Left inverse identity $\Delta \circ \Delta^{-1} = 1$. -/
@[simp, grind =]
theorem delta_mul_deltaInv : delta (σ := σ) * deltaInv = 1 := by
  ext k
  rw [delta_def, sub_mul, one_mul, coeff_sub, shift_def, coeff_shiftZPow_mul, coeff_deltaInv,
    coeff_deltaInv, coeff_one]
  by_cases h1 : k - 1 < 0 <;> by_cases h2 : k < 0
  · have hk0 : k ≠ 0 := by omega
    simp [h1, h2, hk0]
  · have hk0 : k = 0 := by omega
    subst hk0; simp
  · omega
  · have hk0 : k ≠ 0 := by omega
    simp [h1, h2, hk0]

/-- Right inverse identity $\Delta^{-1} \circ \Delta = 1$. -/
@[simp, grind =]
theorem deltaInv_mul_delta : deltaInv (σ := σ) * delta = 1 := by
  ext k
  rw [delta_def, mul_sub, mul_one, coeff_sub, shift_def, coeff_mul_shiftZPow, coeff_deltaInv,
    coeff_deltaInv, coeff_one]
  by_cases h1 : k - 1 < 0 <;> by_cases h2 : k < 0
  · have hk0 : k ≠ 0 := by omega
    simp [h1, h2, hk0]
  · have hk0 : k = 0 := by omega
    subst hk0; simp
  · omega
  · have hk0 : k ≠ 0 := by omega
    simp [h1, h2, hk0]

/-- Integer powers $\Delta^m$ for $m \in \mathbb{Z}$. -/
noncomputable def deltaZPow (m : ℤ) : PseudoDiffOp R σ :=
  match m with
  | Int.ofNat n => delta ^ n
  | Int.negSucc n => deltaInv ^ (n + 1)

theorem deltaZPow_def (m : ℤ) :
    deltaZPow (σ := σ) m = match m with
      | Int.ofNat n => delta ^ n
      | Int.negSucc n => deltaInv ^ (n + 1) := rfl

@[simp, grind =]
theorem deltaZPow_zero : deltaZPow (σ := σ) 0 = 1 := by
  change (delta (σ := σ)) ^ 0 = 1
  exact pow_zero _

@[simp, grind =]
theorem deltaZPow_one : deltaZPow (σ := σ) 1 = delta := by
  change (delta (σ := σ)) ^ 1 = delta
  exact pow_one _

@[simp, grind =]
theorem deltaZPow_neg_one : deltaZPow (σ := σ) (-1) = deltaInv := by
  change (deltaInv (σ := σ)) ^ 1 = deltaInv
  exact pow_one _

@[simp]
theorem deltaZPow_natCast (n : ℕ) : deltaZPow (σ := σ) (n : ℤ) = delta ^ n := rfl

/-- Fundamental commutation relation $\Delta \circ a = \sigma(a) \circ \Delta + \Delta(a)$. -/
theorem delta_mul_ofCoeff (a : R) :
    delta (σ := σ) * ofCoeff a = ofCoeff (σ a) * delta + ofCoeff (fwdDiff σ a) := by
  rw [delta_def, sub_mul, one_mul, mul_sub, mul_one, shift_def, shiftZPow_mul_ofCoeff,
    shiftAutZPow_one, fwdDiff_def, map_sub]
  abel

/-- Right commutation relation $a \circ \Delta = \Delta \circ \sigma^{-1}(a) + \Delta^*(a)$. -/
theorem ofCoeff_mul_delta (a : R) :
    ofCoeff a * delta (σ := σ) = delta * ofCoeff (σ.symm a) + ofCoeff (adjDiff σ a) := by
  have h := delta_mul_ofCoeff (σ := σ) (σ.symm a)
  rw [RingEquiv.apply_symm_apply] at h
  have hadj : fwdDiff σ (σ.symm a) = -adjDiff σ a := by
    simp [fwdDiff_def, adjDiff_def]
  rw [hadj, map_neg] at h
  exact eq_add_of_sub_eq (by rw [h]; abel)

/-- Commutation of $\Delta^{-1}$ with a scalar on the right:
$\Delta^{-1} \circ a \circ \Delta = \sigma^{-1}(a) + \Delta^{-1} \circ \Delta^*(a)$. -/
theorem deltaInv_mul_ofCoeff_mul_delta (a : R) :
    deltaInv (σ := σ) * ofCoeff a * delta =
      ofCoeff (σ.symm a) + deltaInv * ofCoeff (adjDiff σ a) := by
  rw [mul_assoc, ofCoeff_mul_delta, mul_add, ← mul_assoc, deltaInv_mul_delta, one_mul]

/-- Leading coefficient of $q \circ \Delta^{-1} \circ r$ at $\Lambda^{-1}$ equals
$q \cdot \sigma^{-1}(r)$. -/
theorem coeff_ofCoeff_mul_deltaInv_mul_ofCoeff_neg_one (q r : R) :
    (ofCoeff q * deltaInv (σ := σ) * ofCoeff r).coeff (-1) = q * σ.symm r := by
  simp

/-! ### Splitting into pure-difference part $(\cdot)_+$ and purely negative part $(\cdot)_-$ -/

/-- A pseudo-difference operator is a pure-difference operator if its $\Lambda$-support lies in
$\mathbb{Z}_{\ge 0}$, i.e., all strictly negative coefficients vanish. -/
def IsPureDiff (P : PseudoDiffOp R σ) : Prop :=
  ∀ k < 0, P.coeff k = 0

/-- A pseudo-difference operator is purely negative if its $\Lambda$-support lies in
$\mathbb{Z}_{< 0}$, i.e., all nonnegative coefficients vanish. -/
def IsPureNeg (P : PseudoDiffOp R σ) : Prop :=
  ∀ k ≥ 0, P.coeff k = 0

theorem isPureDiff_def (P : PseudoDiffOp R σ) : P.IsPureDiff ↔ ∀ k < 0, P.coeff k = 0 := Iff.rfl

theorem isPureNeg_def (P : PseudoDiffOp R σ) : P.IsPureNeg ↔ ∀ k ≥ 0, P.coeff k = 0 := Iff.rfl

/-- Pure-difference projection $P_+$ keeping $\Lambda^k$ for $k \ge 0$ (equivalently nonnegative
powers of $\Delta = \Lambda - 1$). -/
noncomputable def posPart (P : PseudoDiffOp R σ) : PseudoDiffOp R σ :=
  ⟨fun k ↦ if 0 ≤ k then P.coeff k else 0, by
    obtain ⟨N, hN⟩ := P.exists_bound
    exact ⟨N, fun k hk ↦ by split_ifs <;> [exact hN k hk; rfl]⟩⟩

/-- Purely negative projection $P_-$ keeping $\Lambda^k$ for $k < 0$ (equivalently strictly
negative powers of $\Delta$). -/
noncomputable def negPart (P : PseudoDiffOp R σ) : PseudoDiffOp R σ :=
  ⟨fun k ↦ if k < 0 then P.coeff k else 0,
    ⟨-1, fun k hk ↦ by simp [not_lt.mpr (by omega : 0 ≤ k)]⟩⟩

theorem posPart_def (P : PseudoDiffOp R σ) :
    P.posPart.coeff = fun k ↦ if 0 ≤ k then P.coeff k else 0 := rfl

theorem negPart_def (P : PseudoDiffOp R σ) :
    P.negPart.coeff = fun k ↦ if k < 0 then P.coeff k else 0 := rfl

@[simp, grind =]
theorem coeff_posPart (P : PseudoDiffOp R σ) (k : ℤ) :
    P.posPart.coeff k = if 0 ≤ k then P.coeff k else 0 := rfl

@[simp, grind =]
theorem coeff_negPart (P : PseudoDiffOp R σ) (k : ℤ) :
    P.negPart.coeff k = if k < 0 then P.coeff k else 0 := rfl

/-- Direct-sum decomposition $P = P_+ + P_-$. -/
@[simp, grind =]
theorem posPart_add_negPart (P : PseudoDiffOp R σ) : P.posPart + P.negPart = P := by
  ext k
  rw [coeff_add, coeff_posPart, coeff_negPart]
  by_cases hk : 0 ≤ k
  · have hlt : ¬ k < 0 := not_lt.mpr hk
    simp [hk, hlt]
  · have hlt : k < 0 := not_le.mp hk
    simp [hk, hlt]

theorem isPureDiff_posPart (P : PseudoDiffOp R σ) : P.posPart.IsPureDiff := fun k hk ↦ by
  simp [not_le.mpr hk]

theorem isPureNeg_negPart (P : PseudoDiffOp R σ) : P.negPart.IsPureNeg := fun k hk ↦ by
  simp [not_lt.mpr hk]

@[simp]
theorem posPart_zero : (0 : PseudoDiffOp R σ).posPart = 0 := by ext k; simp

@[simp]
theorem negPart_zero : (0 : PseudoDiffOp R σ).negPart = 0 := by ext k; simp

@[simp]
theorem posPart_add (P Q : PseudoDiffOp R σ) : (P + Q).posPart = P.posPart + Q.posPart := by
  ext k; by_cases hk : 0 ≤ k <;> simp [hk]

@[simp]
theorem negPart_add (P Q : PseudoDiffOp R σ) : (P + Q).negPart = P.negPart + Q.negPart := by
  ext k; by_cases hk : k < 0 <;> simp [hk]

@[simp]
theorem posPart_neg (P : PseudoDiffOp R σ) : (-P).posPart = -P.posPart := by
  ext k; by_cases hk : 0 ≤ k <;> simp [hk]

@[simp]
theorem negPart_neg (P : PseudoDiffOp R σ) : (-P).negPart = -P.negPart := by
  ext k; by_cases hk : k < 0 <;> simp [hk]

@[simp]
theorem posPart_sub (P Q : PseudoDiffOp R σ) : (P - Q).posPart = P.posPart - Q.posPart := by
  ext k; by_cases hk : 0 ≤ k <;> simp [hk]

@[simp]
theorem negPart_sub (P Q : PseudoDiffOp R σ) : (P - Q).negPart = P.negPart - Q.negPart := by
  ext k; by_cases hk : k < 0 <;> simp [hk]

@[simp]
theorem negPart_finset_sum {ι : Type*} (s : Finset ι) (f : ι → PseudoDiffOp R σ) :
    (∑ i ∈ s, f i).negPart = ∑ i ∈ s, (f i).negPart := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [negPart_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, negPart_add, ih, Finset.sum_insert ha]

@[simp]
theorem posPart_finset_sum {ι : Type*} (s : Finset ι) (f : ι → PseudoDiffOp R σ) :
    (∑ i ∈ s, f i).posPart = ∑ i ∈ s, (f i).posPart := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [posPart_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, posPart_add, ih, Finset.sum_insert ha]

theorem posPart_eq_self_iff {P : PseudoDiffOp R σ} : P.posPart = P ↔ P.IsPureDiff := by
  constructor
  · intro h k hk
    have := congrArg (fun Q : PseudoDiffOp R σ ↦ Q.coeff k) h
    simpa [not_le.mpr hk] using this.symm
  · intro h
    ext k
    by_cases hk : 0 ≤ k
    · simp [hk]
    · simp [hk, h k (not_le.mp hk)]

theorem negPart_eq_zero_iff {P : PseudoDiffOp R σ} : P.negPart = 0 ↔ P.IsPureDiff := by
  constructor
  · intro h k hk
    have := congrArg (fun Q : PseudoDiffOp R σ ↦ Q.coeff k) h
    simpa [hk] using this
  · intro h
    ext k
    by_cases hk : k < 0
    · simp [hk, h k hk]
    · simp [hk]

theorem negPart_eq_self_iff {P : PseudoDiffOp R σ} : P.negPart = P ↔ P.IsPureNeg := by
  constructor
  · intro h k hk
    have := congrArg (fun Q : PseudoDiffOp R σ ↦ Q.coeff k) h
    simpa [not_lt.mpr hk] using this.symm
  · intro h
    ext k
    by_cases hk : k < 0
    · simp [hk]
    · simp [hk, h k (not_lt.mp hk)]

theorem isPureDiff_zero : (0 : PseudoDiffOp R σ).IsPureDiff := fun _ _ ↦ rfl

theorem isPureDiff_one : (1 : PseudoDiffOp R σ).IsPureDiff := fun k hk ↦ by
  simp [ne_of_lt hk]

theorem isPureDiff_ofCoeff (a : R) : (ofCoeff (σ := σ) a).IsPureDiff := fun k hk ↦ by
  simp [ne_of_lt hk]

theorem isPureDiff_shift : (shift (σ := σ)).IsPureDiff := fun k hk ↦ by
  simp [shift_def, show k ≠ 1 by omega]

theorem isPureDiff_delta : (delta (σ := σ)).IsPureDiff := fun k hk ↦ by
  simp [show k ≠ 1 by omega, ne_of_lt hk]

theorem isPureDiff_add {P Q : PseudoDiffOp R σ} (hP : P.IsPureDiff) (hQ : Q.IsPureDiff) :
    (P + Q).IsPureDiff := fun k hk ↦ by rw [coeff_add, hP k hk, hQ k hk, add_zero]

theorem isPureDiff_neg {P : PseudoDiffOp R σ} (hP : P.IsPureDiff) : (-P).IsPureDiff :=
  fun k hk ↦ by rw [coeff_neg, hP k hk, neg_zero]

theorem isPureDiff_sub {P Q : PseudoDiffOp R σ} (hP : P.IsPureDiff) (hQ : Q.IsPureDiff) :
    (P - Q).IsPureDiff := fun k hk ↦ by rw [coeff_sub, hP k hk, hQ k hk, sub_zero]

theorem isPureDiff_mul {P Q : PseudoDiffOp R σ} (hP : P.IsPureDiff) (hQ : Q.IsPureDiff) :
    (P * Q).IsPureDiff := fun k hk ↦ by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i < 0
  · rw [hP i hi, zero_mul]
  · rw [hQ (k - i) (by omega), map_zero, mul_zero]

theorem isPureDiff_pow {P : PseudoDiffOp R σ} (hP : P.IsPureDiff) (n : ℕ) :
    (P ^ n).IsPureDiff := by
  induction n with
  | zero => exact isPureDiff_one
  | succ n ih => rw [pow_succ]; exact isPureDiff_mul ih hP

theorem isPureNeg_deltaInv : (deltaInv (σ := σ)).IsPureNeg := fun k hk ↦ by
  simp [not_lt.mpr hk]

theorem isPureNeg_ofCoeff_mul {P : PseudoDiffOp R σ} (a : R) (hP : P.IsPureNeg) :
    (ofCoeff a * P).IsPureNeg := fun k hk ↦ by rw [coeff_ofCoeff_mul, hP k hk, mul_zero]

theorem isPureNeg_mul_ofCoeff {P : PseudoDiffOp R σ} (a : R) (hP : P.IsPureNeg) :
    (P * ofCoeff a).IsPureNeg := fun k hk ↦ by rw [coeff_mul_ofCoeff, hP k hk, zero_mul]

theorem isPureNeg_mul {P Q : PseudoDiffOp R σ} (hP : P.IsPureNeg) (hQ : Q.IsPureNeg) :
    (P * Q).IsPureNeg := fun k hk ↦ by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : 0 ≤ i
  · rw [hP i hi, zero_mul]
  · rw [hQ (k - i) (by omega), map_zero, mul_zero]

/-- Any pure-difference operator is a finite sum $\sum_{j=0}^N P_j \Lambda^j$. -/
theorem eq_sum_of_isPureDiff {P : PseudoDiffOp R σ} (hP : P.IsPureDiff) (N : ℕ)
    (hN : ∀ k > (N : ℤ), P.coeff k = 0) :
    P = ∑ j ∈ Finset.range (N + 1), ofCoeff (P.coeff j) * (shift : PseudoDiffOp R σ) ^ j := by
  ext k
  rw [coeff_finset_sum]
  simp_rw [coeff_ofCoeff_mul, shift_pow, coeff_shiftZPow]
  by_cases hk0 : k < 0
  · rw [hP k hk0]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [show k ≠ (j : ℤ) by omega]
  · by_cases hkN : k ≤ (N : ℤ)
    · lift k to ℕ using (not_lt.mp hk0)
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj
        simp [show (k : ℤ) ≠ (j : ℤ) by omega]
      · intro hkmem
        exact absurd (Finset.mem_range.mpr (by omega)) hkmem
    · rw [hN k (not_le.mp hkN)]
      symm
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjN : j < N + 1 := Finset.mem_range.mp hj
      simp [show k ≠ (j : ℤ) by omega]

end PseudoDiffOp

end Papers.arxiv_1404_3044
