module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Maohua Li, Jingsong He, "The wronskian solution of the constrained discrete KP hierarchy",
arXiv:1404.3044 (v1), https://arxiv.org/abs/1404.3044 (DOI: 10.1016/j.cnsns.2015.10.021).
Original paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_1404_3044.PseudoDiffOp

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Actions, Formal Adjoints, and Negative-Part Operator Identities

This module defines the left action `PseudoDiffOp.eval` and formal adjoint action
`PseudoDiffOp.adjointEval` of pure-difference operators on $R$, and establishes the fundamental
negative-part identities
$$(K \circ q \circ \Delta^{-1} \circ r)_- = K(q) \circ \Delta^{-1} \circ r, \qquad
(q \circ \Delta^{-1} \circ r \circ K)_- = q \circ \Delta^{-1} \circ K^*(r).$$

## Main declarations

* `Papers.«arxiv-1404.3044».PseudoDiffOp.eval`: left action $P(f) = \sum_{j \ge 0} P_j \sigma^j(f)$
  of pure-difference operators on $R$, satisfying `(P * Q).eval f = P.eval (Q.eval f)`.
* `Papers.«arxiv-1404.3044».PseudoDiffOp.adjointEval`: formal adjoint action
  $K^*(r) = \sum_{j \ge 0} \sigma^{-j}(K_j r)$ with $\Delta^*(r) = \sigma^{-1}(r) - r$ and
  `(P * Q).adjointEval r = Q.adjointEval (P.adjointEval r)`.
* `Papers.«arxiv-1404.3044».PseudoDiffOp.negPart_mul_deltaInv_mul`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.negPart_deltaInv_mul_mul`: exact negative-part identities
  for $K \circ q \circ \Delta^{-1} \circ r$ and $q \circ \Delta^{-1} \circ r \circ K$.
* `Papers.«arxiv-1404.3044».PseudoDiffOp.negPart_deltaInv_mul_one_ne_neg`: witness showing that the
  second identity of equation (3.1) carries a $+$ sign rather than the printed $-$ sign.

## Source correspondence

* Section 3 (eq. (3.1)) of
  `wronskian_solution_cdkpv25.tex` (`arXiv:1404.3044v1`).

## Formalization notes

In equation (3.1), the second negative-part identity is printed with a
minus sign: $(q \circ \Delta^{-1} \circ r \circ K)_- = - q \circ \Delta^{-1} \circ K^*(r)$.
For the forward-difference operator $\Delta = \Lambda - 1$ and its formal adjoint
$\Delta^* = \Lambda^{-1} - 1$, the exact identity carries a plus sign:
$(q \circ \Delta^{-1} \circ r \circ K)_- = q \circ \Delta^{-1} \circ K^*(r)$, as already seen at
$K = 1$ (proved in `Papers.«arxiv-1404.3044».PseudoDiffOp.negPart_deltaInv_mul_one_ne_neg`).
-/

@[expose] public section

namespace Papers.arxiv_1404_3044

open Finset

namespace PseudoDiffOp

variable {R : Type*} [CommRing R] {σ : R ≃+* R}

/-- Left action of a pure-difference operator $P = \sum_{j=0}^N P_j \Lambda^j$ on $f \in R$:
$P(f) = \sum_{j=0}^N P_j \sigma^j(f)$. Defined on all `PseudoDiffOp R σ` via its nonnegative part
$P_+$, so $P(f) = P_+(f)$. -/
noncomputable def eval (P : PseudoDiffOp R σ) (f : R) : R :=
  ∑ j ∈ Finset.range (Int.toNat (max P.orderBound 0) + 1),
    P.coeff j * ((σ : RingAut R) ^ j) f

/-- Evaluation of $P(f)$ is independent of any nonnegative upper bound $N \ge 0$ for $P$. -/
theorem eval_eq_sum (P : PseudoDiffOp R σ) (f : R) (N : ℕ)
    (hN : ∀ k > (N : ℤ), P.coeff k = 0) :
    P.eval f = ∑ j ∈ Finset.range (N + 1), P.coeff j * ((σ : RingAut R) ^ j) f := by
  let M := Int.toNat (max P.orderBound 0)
  let K := max M N
  have h1 :
      ∑ j ∈ Finset.range (M + 1), P.coeff j * ((σ : RingAut R) ^ j) f =
      ∑ j ∈ Finset.range (K + 1), P.coeff j * ((σ : RingAut R) ^ j) f := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left _ _))) ?_
    intro j _ hj
    simp only [Finset.mem_range, not_lt] at hj
    rw [P.coeff_eq_zero_of_gt_orderBound (by omega), zero_mul]
  have h2 :
      ∑ j ∈ Finset.range (N + 1), P.coeff j * ((σ : RingAut R) ^ j) f =
      ∑ j ∈ Finset.range (K + 1), P.coeff j * ((σ : RingAut R) ^ j) f := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right _ _))) ?_
    intro j _ hj
    simp only [Finset.mem_range, not_lt] at hj
    rw [hN j (by omega), zero_mul]
  exact h1.trans h2.symm

@[simp, grind =]
theorem eval_zero (f : R) : (0 : PseudoDiffOp R σ).eval f = 0 := by
  rw [eval_eq_sum _ _ 0 (fun _ _ ↦ rfl)]; simp

@[simp, grind =]
theorem eval_one (f : R) : (1 : PseudoDiffOp R σ).eval f = f := by
  rw [eval_eq_sum _ _ 0 (fun k hk ↦ by rw [coeff_one, ite_eq_right (by omega)])]; simp

@[simp, grind =]
theorem eval_ofCoeff (a f : R) : (ofCoeff (σ := σ) a).eval f = a * f := by
  rw [eval_eq_sum _ _ 0 (fun k hk ↦ by rw [coeff_ofCoeff, ite_eq_right (by omega)])]; simp

@[simp, grind =]
theorem eval_shift (f : R) : (shift (σ := σ)).eval f = σ f := by
  rw [eval_eq_sum _ _ 1 (fun k hk ↦ by rw [shift_def, coeff_shiftZPow, ite_eq_right (by omega)])]
  simp [shift_def]

@[simp, grind =]
theorem eval_shiftZPow_natCast (n : ℕ) (f : R) :
    (shiftZPow (σ := σ) (n : ℤ)).eval f = ((σ : RingAut R) ^ n) f := by
  rw [eval_eq_sum _ _ n (fun k hk ↦ by rw [coeff_shiftZPow, ite_eq_right (by omega)])]
  rw [Finset.sum_eq_single n]
  · simp
  · intro j _ hj; simp [show (j : ℤ) ≠ (n : ℤ) by omega]
  · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn

@[grind =]
theorem eval_shift_pow (n : ℕ) (f : R) :
    ((shift (σ := σ)) ^ n).eval f = ((σ : RingAut R) ^ n) f := by
  rw [shift_pow, eval_shiftZPow_natCast]

@[simp, grind =]
theorem eval_delta (f : R) : (delta (σ := σ)).eval f = fwdDiff σ f := by
  rw [eval_eq_sum _ _ 1 (fun k hk ↦ by
    rw [coeff_delta, ite_eq_right (by omega), ite_eq_right (by omega), sub_zero])]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
    coeff_delta, zero_ne_one, ↓reduceIte, zero_sub, pow_zero, RingAut.coe_one, id_eq,
    neg_one_mul, Nat.cast_one, one_ne_zero, sub_zero, pow_one, one_mul, fwdDiff_def]
  ring

@[simp, grind =]
theorem eval_add (P Q : PseudoDiffOp R σ) (f : R) :
    (P + Q).eval f = P.eval f + Q.eval f := by
  let N := max (Int.toNat (max P.orderBound 0)) (Int.toNat (max Q.orderBound 0))
  have hP : ∀ k > (N : ℤ), P.coeff k = 0 := fun k hk ↦
    P.coeff_eq_zero_of_gt_orderBound (by omega)
  have hQ : ∀ k > (N : ℤ), Q.coeff k = 0 := fun k hk ↦
    Q.coeff_eq_zero_of_gt_orderBound (by omega)
  have hPQ : ∀ k > (N : ℤ), (P + Q).coeff k = 0 := fun k hk ↦ by
    rw [coeff_add, hP k hk, hQ k hk, add_zero]
  rw [eval_eq_sum (P + Q) f N hPQ, eval_eq_sum P f N hP, eval_eq_sum Q f N hQ,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [coeff_add, add_mul]

@[simp, grind =]
theorem eval_neg (P : PseudoDiffOp R σ) (f : R) : (-P).eval f = -(P.eval f) := by
  let N := Int.toNat (max P.orderBound 0)
  have hP : ∀ k > (N : ℤ), P.coeff k = 0 := fun k hk ↦
    P.coeff_eq_zero_of_gt_orderBound (by omega)
  have hnP : ∀ k > (N : ℤ), (-P).coeff k = 0 := fun k hk ↦ by
    rw [coeff_neg, hP k hk, neg_zero]
  rw [eval_eq_sum (-P) f N hnP, eval_eq_sum P f N hP, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [coeff_neg, neg_mul]

@[simp, grind =]
theorem eval_sub (P Q : PseudoDiffOp R σ) (f : R) :
    (P - Q).eval f = P.eval f - Q.eval f := by
  rw [sub_eq_add_neg, eval_add, eval_neg, sub_eq_add_neg]

@[simp, grind =]
theorem eval_finset_sum {ι : Type*} (s : Finset ι) (F : ι → PseudoDiffOp R σ) (f : R) :
    (∑ i ∈ s, F i).eval f = ∑ i ∈ s, (F i).eval f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp, grind =]
theorem eval_ofCoeff_mul (a : R) (P : PseudoDiffOp R σ) (f : R) :
    (ofCoeff a * P).eval f = a * P.eval f := by
  let N := Int.toNat (max P.orderBound 0)
  have hP : ∀ k > (N : ℤ), P.coeff k = 0 := fun k hk ↦
    P.coeff_eq_zero_of_gt_orderBound (by omega)
  have haP : ∀ k > (N : ℤ), (ofCoeff a * P).coeff k = 0 := fun k hk ↦ by
    rw [coeff_ofCoeff_mul, hP k hk, mul_zero]
  rw [eval_eq_sum (ofCoeff a * P) f N haP, eval_eq_sum P f N hP, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [coeff_ofCoeff_mul, mul_assoc]

@[simp, grind =]
theorem eval_add_arg (P : PseudoDiffOp R σ) (f g : R) :
    P.eval (f + g) = P.eval f + P.eval g := by
  unfold eval
  simp only [map_add, mul_add, Finset.sum_add_distrib]

@[simp, grind =]
theorem eval_zero_arg (P : PseudoDiffOp R σ) : P.eval 0 = 0 := by
  unfold eval; simp

@[simp, grind =]
theorem eval_neg_arg (P : PseudoDiffOp R σ) (f : R) : P.eval (-f) = -(P.eval f) := by
  unfold eval; simp [Finset.sum_neg_distrib]

@[simp, grind =]
theorem eval_sub_arg (P : PseudoDiffOp R σ) (f g : R) :
    P.eval (f - g) = P.eval f - P.eval g := by
  rw [sub_eq_add_neg, eval_add_arg, eval_neg_arg, sub_eq_add_neg]

@[simp, grind =]
theorem eval_finset_sum_arg {ι : Type*} (P : PseudoDiffOp R σ) (s : Finset ι) (g : ι → R) :
    P.eval (∑ i ∈ s, g i) = ∑ i ∈ s, P.eval (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Any shift-invariant constant $c \in R$ ($\sigma(c) = c$) commutes with the left action
`PseudoDiffOp.eval`. -/
theorem eval_const_mul (P : PseudoDiffOp R σ) {c : R} (hc : σ c = c) (f : R) :
    P.eval (c * f) = c * P.eval f := by
  have hpow : ∀ j : ℕ, ((σ : RingAut R) ^ j) c = c := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', RingAut.mul_apply, ih]
      exact hc
  unfold eval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, hpow j]
  ring

private lemma eval_term_mul (a b : R) (i j : ℕ) (f : R) :
    (ofCoeff a * (shift (σ := σ)) ^ i * (ofCoeff b * (shift (σ := σ)) ^ j)).eval f =
      a * ((shift (σ := σ)) ^ i).eval (b * ((shift (σ := σ)) ^ j).eval f) := by
  have hcomm : (shift (σ := σ)) ^ i * ofCoeff b =
      ofCoeff (((σ : RingAut R) ^ i) b) * (shift (σ := σ)) ^ i := by
    rw [shift_pow, shiftZPow_mul_ofCoeff]
    rfl
  have hprod :
      ofCoeff a * (shift (σ := σ)) ^ i * (ofCoeff b * (shift (σ := σ)) ^ j) =
        ofCoeff (a * ((σ : RingAut R) ^ i) b) * (shift (σ := σ)) ^ (i + j) := by
    calc
      ofCoeff a * (shift (σ := σ)) ^ i * (ofCoeff b * (shift (σ := σ)) ^ j)
        = ofCoeff a * ((shift (σ := σ)) ^ i * ofCoeff b) * (shift (σ := σ)) ^ j := by
            simp only [mul_assoc]
      _ = ofCoeff a * (ofCoeff (((σ : RingAut R) ^ i) b) * (shift (σ := σ)) ^ i) *
            (shift (σ := σ)) ^ j := by rw [hcomm]
      _ = (ofCoeff a * ofCoeff (((σ : RingAut R) ^ i) b)) *
            ((shift (σ := σ)) ^ i * (shift (σ := σ)) ^ j) := by
            simp only [mul_assoc]
      _ = ofCoeff (a * ((σ : RingAut R) ^ i) b) * (shift (σ := σ)) ^ (i + j) := by
            rw [← RingHom.map_mul, ← pow_add]
  rw [hprod, eval_ofCoeff_mul, eval_shift_pow, eval_shift_pow, eval_shift_pow]
  have hp : ((σ : RingAut R) ^ (i + j)) f =
      ((σ : RingAut R) ^ i) (((σ : RingAut R) ^ j) f) := by
    rw [pow_add]; rfl
  rw [hp, map_mul, mul_assoc]

/-- Module action law: for pure-difference operators $P, Q$, $(P \circ Q)(f) = P(Q(f))$. -/
theorem eval_mul {P Q : PseudoDiffOp R σ} (hP : P.IsPureDiff) (hQ : Q.IsPureDiff) (f : R) :
    (P * Q).eval f = P.eval (Q.eval f) := by
  let NP := Int.toNat (max P.orderBound 0)
  let NQ := Int.toNat (max Q.orderBound 0)
  have hPb : ∀ k > (NP : ℤ), P.coeff k = 0 := fun k hk ↦
    P.coeff_eq_zero_of_gt_orderBound (by omega)
  have hQb : ∀ k > (NQ : ℤ), Q.coeff k = 0 := fun k hk ↦
    Q.coeff_eq_zero_of_gt_orderBound (by omega)
  have hPsum := eq_sum_of_isPureDiff hP NP hPb
  have hQsum := eq_sum_of_isPureDiff hQ NQ hQb
  calc
    (P * Q).eval f
      = ((∑ i ∈ Finset.range (NP + 1), ofCoeff (P.coeff i) * (shift : PseudoDiffOp R σ) ^ i) *
          (∑ j ∈ Finset.range (NQ + 1),
            ofCoeff (Q.coeff j) * (shift : PseudoDiffOp R σ) ^ j)).eval f := by
          rw [← hPsum, ← hQsum]
    _ = ∑ i ∈ Finset.range (NP + 1), ∑ j ∈ Finset.range (NQ + 1),
          (ofCoeff (P.coeff i) * (shift : PseudoDiffOp R σ) ^ i *
            (ofCoeff (Q.coeff j) * (shift : PseudoDiffOp R σ) ^ j)).eval f := by
          rw [Finset.sum_mul, eval_finset_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, eval_finset_sum]
    _ = ∑ i ∈ Finset.range (NP + 1), ∑ j ∈ Finset.range (NQ + 1),
          P.coeff i * ((shift : PseudoDiffOp R σ) ^ i).eval
            (Q.coeff j * ((shift : PseudoDiffOp R σ) ^ j).eval f) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          exact eval_term_mul (P.coeff i) (Q.coeff j) i j f
    _ = (∑ i ∈ Finset.range (NP + 1),
          ofCoeff (P.coeff i) * (shift : PseudoDiffOp R σ) ^ i).eval
            ((∑ j ∈ Finset.range (NQ + 1),
              ofCoeff (Q.coeff j) * (shift : PseudoDiffOp R σ) ^ j).eval f) := by
          symm
          rw [eval_finset_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [eval_ofCoeff_mul, eval_finset_sum, eval_finset_sum_arg, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [eval_ofCoeff_mul]
    _ = P.eval (Q.eval f) := by rw [← hPsum, ← hQsum]

/-- Iterated action of $\Delta^n$ coincides with `(fwdDiff σ)^[n]`. -/
@[simp, grind =]
theorem eval_delta_pow (n : ℕ) (f : R) :
    ((delta (σ := σ)) ^ n).eval f = (fwdDiff σ)^[n] f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', eval_mul isPureDiff_delta (isPureDiff_pow isPureDiff_delta n), ih,
      eval_delta, Function.iterate_succ_apply']

/-- Formal adjoint action $K^*(r)$ of a pure-difference operator $K = \sum_{j=0}^N a_j \Lambda^j$
on $r \in R$: $K^*(r) = \sum_{j=0}^N \sigma^{-j}(a_j r)$. For $K = \Delta = \Lambda - 1$,
$\Delta^*(r) = \sigma^{-1}(r) - r = \mathrm{adjDiff}\;\sigma\;r$. -/
noncomputable def adjointEval (K : PseudoDiffOp R σ) (r : R) : R :=
  ∑ j ∈ Finset.range (Int.toNat (max K.orderBound 0) + 1),
    shiftAutZPow σ (-(j : ℤ)) (K.coeff j * r)

/-- Independence of `adjointEval` from the chosen nonnegative upper bound $N \ge 0$. -/
theorem adjointEval_eq_sum (K : PseudoDiffOp R σ) (r : R) (N : ℕ)
    (hN : ∀ k > (N : ℤ), K.coeff k = 0) :
    K.adjointEval r = ∑ j ∈ Finset.range (N + 1),
      shiftAutZPow σ (-(j : ℤ)) (K.coeff j * r) := by
  let M := Int.toNat (max K.orderBound 0)
  let L := max M N
  have h1 :
      ∑ j ∈ Finset.range (M + 1), shiftAutZPow σ (-(j : ℤ)) (K.coeff j * r) =
      ∑ j ∈ Finset.range (L + 1), shiftAutZPow σ (-(j : ℤ)) (K.coeff j * r) := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left _ _))) ?_
    intro j _ hj
    simp only [Finset.mem_range, not_lt] at hj
    rw [K.coeff_eq_zero_of_gt_orderBound (by omega), zero_mul, map_zero]
  have h2 :
      ∑ j ∈ Finset.range (N + 1), shiftAutZPow σ (-(j : ℤ)) (K.coeff j * r) =
      ∑ j ∈ Finset.range (L + 1), shiftAutZPow σ (-(j : ℤ)) (K.coeff j * r) := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right _ _))) ?_
    intro j _ hj
    simp only [Finset.mem_range, not_lt] at hj
    rw [hN j (by omega), zero_mul, map_zero]
  exact h1.trans h2.symm

@[simp, grind =]
theorem adjointEval_zero (r : R) : (0 : PseudoDiffOp R σ).adjointEval r = 0 := by
  rw [adjointEval_eq_sum _ _ 0 (fun _ _ ↦ rfl)]; simp

@[simp, grind =]
theorem adjointEval_one (r : R) : (1 : PseudoDiffOp R σ).adjointEval r = r := by
  rw [adjointEval_eq_sum _ _ 0 (fun k hk ↦ by rw [coeff_one, ite_eq_right (by omega)])]; simp

@[simp, grind =]
theorem adjointEval_ofCoeff (a r : R) : (ofCoeff (σ := σ) a).adjointEval r = a * r := by
  rw [adjointEval_eq_sum _ _ 0 (fun k hk ↦ by rw [coeff_ofCoeff, ite_eq_right (by omega)])]; simp

@[simp, grind =]
theorem adjointEval_shift (r : R) : (shift (σ := σ)).adjointEval r = σ.symm r := by
  rw [adjointEval_eq_sum _ _ 1 (fun k hk ↦ by
    rw [shift_def, coeff_shiftZPow, ite_eq_right (by omega)])]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
    shift_def, coeff_shiftZPow, zero_ne_one, ↓reduceIte, zero_mul, map_zero, Nat.cast_one,
    one_mul, shiftAutZPow_neg_one]

@[simp, grind =]
theorem adjointEval_shiftZPow_natCast (n : ℕ) (r : R) :
    (shiftZPow (σ := σ) (n : ℤ)).adjointEval r = shiftAutZPow σ (-(n : ℤ)) r := by
  rw [adjointEval_eq_sum _ _ n (fun k hk ↦ by
    rw [coeff_shiftZPow, ite_eq_right (by omega)])]
  rw [Finset.sum_eq_single n]
  · simp
  · intro j _ hj; simp [show (j : ℤ) ≠ (n : ℤ) by omega]
  · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn

@[grind =]
theorem adjointEval_shift_pow (n : ℕ) (r : R) :
    ((shift (σ := σ)) ^ n).adjointEval r = shiftAutZPow σ (-(n : ℤ)) r := by
  rw [shift_pow, adjointEval_shiftZPow_natCast]

@[simp, grind =]
theorem adjointEval_delta (r : R) : (delta (σ := σ)).adjointEval r = adjDiff σ r := by
  rw [adjointEval_eq_sum _ _ 1 (fun k hk ↦ by
    rw [coeff_delta, ite_eq_right (by omega), ite_eq_right (by omega), sub_zero])]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
    coeff_delta, zero_ne_one, ↓reduceIte, zero_sub, neg_zero, shiftAutZPow_zero,
    RingEquiv.refl_apply, neg_one_mul, Nat.cast_one, one_ne_zero, sub_zero, one_mul,
    shiftAutZPow_neg_one, adjDiff_def]
  ring

@[simp, grind =]
theorem adjointEval_add (P Q : PseudoDiffOp R σ) (r : R) :
    (P + Q).adjointEval r = P.adjointEval r + Q.adjointEval r := by
  let N := max (Int.toNat (max P.orderBound 0)) (Int.toNat (max Q.orderBound 0))
  have hP : ∀ k > (N : ℤ), P.coeff k = 0 := fun k hk ↦
    P.coeff_eq_zero_of_gt_orderBound (by omega)
  have hQ : ∀ k > (N : ℤ), Q.coeff k = 0 := fun k hk ↦
    Q.coeff_eq_zero_of_gt_orderBound (by omega)
  have hPQ : ∀ k > (N : ℤ), (P + Q).coeff k = 0 := fun k hk ↦ by
    rw [coeff_add, hP k hk, hQ k hk, add_zero]
  rw [adjointEval_eq_sum (P + Q) r N hPQ, adjointEval_eq_sum P r N hP,
    adjointEval_eq_sum Q r N hQ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [coeff_add, add_mul, map_add]

@[simp, grind =]
theorem adjointEval_neg (P : PseudoDiffOp R σ) (r : R) :
    (-P).adjointEval r = -(P.adjointEval r) := by
  let N := Int.toNat (max P.orderBound 0)
  have hP : ∀ k > (N : ℤ), P.coeff k = 0 := fun k hk ↦
    P.coeff_eq_zero_of_gt_orderBound (by omega)
  have hnP : ∀ k > (N : ℤ), (-P).coeff k = 0 := fun k hk ↦ by
    rw [coeff_neg, hP k hk, neg_zero]
  rw [adjointEval_eq_sum (-P) r N hnP, adjointEval_eq_sum P r N hP, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [coeff_neg, neg_mul, map_neg]

@[simp, grind =]
theorem adjointEval_sub (P Q : PseudoDiffOp R σ) (r : R) :
    (P - Q).adjointEval r = P.adjointEval r - Q.adjointEval r := by
  rw [sub_eq_add_neg, adjointEval_add, adjointEval_neg, sub_eq_add_neg]

@[simp, grind =]
theorem adjointEval_finset_sum {ι : Type*} (s : Finset ι) (F : ι → PseudoDiffOp R σ) (r : R) :
    (∑ i ∈ s, F i).adjointEval r = ∑ i ∈ s, (F i).adjointEval r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp, grind =]
theorem adjointEval_ofCoeff_mul (a : R) (P : PseudoDiffOp R σ) (r : R) :
    (ofCoeff a * P).adjointEval r = P.adjointEval (a * r) := by
  let N := Int.toNat (max P.orderBound 0)
  have hP : ∀ k > (N : ℤ), P.coeff k = 0 := fun k hk ↦
    P.coeff_eq_zero_of_gt_orderBound (by omega)
  have haP : ∀ k > (N : ℤ), (ofCoeff a * P).coeff k = 0 := fun k hk ↦ by
    rw [coeff_ofCoeff_mul, hP k hk, mul_zero]
  rw [adjointEval_eq_sum (ofCoeff a * P) r N haP, adjointEval_eq_sum P (a * r) N hP]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_ofCoeff_mul]
  congr 1
  ring

@[simp, grind =]
theorem adjointEval_add_arg (P : PseudoDiffOp R σ) (r s : R) :
    P.adjointEval (r + s) = P.adjointEval r + P.adjointEval s := by
  unfold adjointEval
  simp only [mul_add, map_add, Finset.sum_add_distrib]

@[simp, grind =]
theorem adjointEval_zero_arg (P : PseudoDiffOp R σ) : P.adjointEval 0 = 0 := by
  unfold adjointEval; simp

@[simp, grind =]
theorem adjointEval_neg_arg (P : PseudoDiffOp R σ) (r : R) :
    P.adjointEval (-r) = -(P.adjointEval r) := by
  unfold adjointEval; simp [Finset.sum_neg_distrib]

@[simp, grind =]
theorem adjointEval_sub_arg (P : PseudoDiffOp R σ) (r s : R) :
    P.adjointEval (r - s) = P.adjointEval r - P.adjointEval s := by
  rw [sub_eq_add_neg, adjointEval_add_arg, adjointEval_neg_arg, sub_eq_add_neg]

@[simp, grind =]
theorem adjointEval_finset_sum_arg {ι : Type*} (P : PseudoDiffOp R σ) (s : Finset ι) (g : ι → R) :
    P.adjointEval (∑ i ∈ s, g i) = ∑ i ∈ s, P.adjointEval (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Any shift-invariant constant $c \in R$ ($\sigma(c) = c$) commutes with the formal adjoint
action `PseudoDiffOp.adjointEval`. -/
theorem adjointEval_const_mul (P : PseudoDiffOp R σ) {c : R} (hc : σ c = c) (r : R) :
    P.adjointEval (c * r) = c * P.adjointEval r := by
  have hsymm : σ.symm c = c := σ.symm_apply_eq.mpr hc.symm
  have hpow : ∀ j : ℕ, shiftAutZPow σ (-(j : ℤ)) c = c := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hexp : -((j + 1 : ℕ) : ℤ) = (-1 : ℤ) + -(j : ℤ) := by omega
      rw [hexp, shiftAutZPow_add, ih, shiftAutZPow_neg_one]
      exact hsymm
  unfold adjointEval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show P.coeff j * (c * r) = c * (P.coeff j * r) by ring, map_mul, hpow j]

private lemma adjointEval_term_mul (a b : R) (i j : ℕ) (r : R) :
    (ofCoeff a * (shift (σ := σ)) ^ i * (ofCoeff b * (shift (σ := σ)) ^ j)).adjointEval r =
      ((shift (σ := σ)) ^ j).adjointEval (b * ((shift (σ := σ)) ^ i).adjointEval (a * r)) := by
  have hcomm : (shift (σ := σ)) ^ i * ofCoeff b =
      ofCoeff (((σ : RingAut R) ^ i) b) * (shift (σ := σ)) ^ i := by
    rw [shift_pow, shiftZPow_mul_ofCoeff]
    rfl
  have hprod :
      ofCoeff a * (shift (σ := σ)) ^ i * (ofCoeff b * (shift (σ := σ)) ^ j) =
        ofCoeff (a * ((σ : RingAut R) ^ i) b) * (shift (σ := σ)) ^ (i + j) := by
    calc
      ofCoeff a * (shift (σ := σ)) ^ i * (ofCoeff b * (shift (σ := σ)) ^ j)
        = ofCoeff a * ((shift (σ := σ)) ^ i * ofCoeff b) * (shift (σ := σ)) ^ j := by
            simp only [mul_assoc]
      _ = ofCoeff a * (ofCoeff (((σ : RingAut R) ^ i) b) * (shift (σ := σ)) ^ i) *
            (shift (σ := σ)) ^ j := by rw [hcomm]
      _ = (ofCoeff a * ofCoeff (((σ : RingAut R) ^ i) b)) *
            ((shift (σ := σ)) ^ i * (shift (σ := σ)) ^ j) := by
            simp only [mul_assoc]
      _ = ofCoeff (a * ((σ : RingAut R) ^ i) b) * (shift (σ := σ)) ^ (i + j) := by
            rw [← RingHom.map_mul, ← pow_add]
  rw [hprod, adjointEval_ofCoeff_mul, adjointEval_shift_pow, adjointEval_shift_pow,
    adjointEval_shift_pow]
  have hi : (((σ : RingAut R) ^ i) b) = shiftAutZPow σ (i : ℤ) b := rfl
  have hexp : -((i + j : ℕ) : ℤ) = -(j : ℤ) + -(i : ℤ) := by omega
  have h1 : shiftAutZPow σ (-((i + j : ℕ) : ℤ)) (a * shiftAutZPow σ (i : ℤ) b * r) =
      shiftAutZPow σ (-(j : ℤ))
        (shiftAutZPow σ (-(i : ℤ)) (a * shiftAutZPow σ (i : ℤ) b * r)) := by
    rw [hexp, shiftAutZPow_add]
  rw [hi, h1, map_mul, map_mul, map_mul, shiftAutZPow_neg_apply, ← map_mul]
  congr 1
  rw [map_mul]
  ring

/-- Anti-homomorphism law for formal adjoints of pure-difference operators:
$(P \circ Q)^*(r) = Q^*(P^*(r))$. -/
theorem adjointEval_mul {P Q : PseudoDiffOp R σ} (hP : P.IsPureDiff) (hQ : Q.IsPureDiff) (r : R) :
    (P * Q).adjointEval r = Q.adjointEval (P.adjointEval r) := by
  let NP := Int.toNat (max P.orderBound 0)
  let NQ := Int.toNat (max Q.orderBound 0)
  have hPb : ∀ k > (NP : ℤ), P.coeff k = 0 := fun k hk ↦
    P.coeff_eq_zero_of_gt_orderBound (by omega)
  have hQb : ∀ k > (NQ : ℤ), Q.coeff k = 0 := fun k hk ↦
    Q.coeff_eq_zero_of_gt_orderBound (by omega)
  have hPsum := eq_sum_of_isPureDiff hP NP hPb
  have hQsum := eq_sum_of_isPureDiff hQ NQ hQb
  calc
    (P * Q).adjointEval r
      = ((∑ i ∈ Finset.range (NP + 1), ofCoeff (P.coeff i) * (shift : PseudoDiffOp R σ) ^ i) *
          (∑ j ∈ Finset.range (NQ + 1),
            ofCoeff (Q.coeff j) * (shift : PseudoDiffOp R σ) ^ j)).adjointEval r := by
          rw [← hPsum, ← hQsum]
    _ = ∑ i ∈ Finset.range (NP + 1), ∑ j ∈ Finset.range (NQ + 1),
          (ofCoeff (P.coeff i) * (shift : PseudoDiffOp R σ) ^ i *
            (ofCoeff (Q.coeff j) * (shift : PseudoDiffOp R σ) ^ j)).adjointEval r := by
          rw [Finset.sum_mul, adjointEval_finset_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, adjointEval_finset_sum]
    _ = ∑ j ∈ Finset.range (NQ + 1), ∑ i ∈ Finset.range (NP + 1),
          (ofCoeff (P.coeff i) * (shift : PseudoDiffOp R σ) ^ i *
            (ofCoeff (Q.coeff j) * (shift : PseudoDiffOp R σ) ^ j)).adjointEval r :=
          Finset.sum_comm
    _ = ∑ j ∈ Finset.range (NQ + 1), ∑ i ∈ Finset.range (NP + 1),
          ((shift : PseudoDiffOp R σ) ^ j).adjointEval
            (Q.coeff j * ((shift : PseudoDiffOp R σ) ^ i).adjointEval (P.coeff i * r)) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          exact adjointEval_term_mul (P.coeff i) (Q.coeff j) i j r
    _ = (∑ j ∈ Finset.range (NQ + 1),
          ofCoeff (Q.coeff j) * (shift : PseudoDiffOp R σ) ^ j).adjointEval
            ((∑ i ∈ Finset.range (NP + 1),
              ofCoeff (P.coeff i) * (shift : PseudoDiffOp R σ) ^ i).adjointEval r) := by
          symm
          rw [adjointEval_finset_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [adjointEval_ofCoeff_mul, adjointEval_finset_sum, Finset.mul_sum,
            adjointEval_finset_sum_arg]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [adjointEval_ofCoeff_mul]
    _ = Q.adjointEval (P.adjointEval r) := by rw [← hPsum, ← hQsum]

/-- Iterated adjoint action of $\Delta^n$ coincides with `(adjDiff σ)^[n]`. -/
@[simp, grind =]
theorem adjointEval_delta_pow (n : ℕ) (r : R) :
    ((delta (σ := σ)) ^ n).adjointEval r = (adjDiff σ)^[n] r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, adjointEval_mul (isPureDiff_pow isPureDiff_delta n) isPureDiff_delta, ih,
      adjointEval_delta, Function.iterate_succ_apply']

/-- Commutation of $\Delta$ and $\Delta^{-1}$ across a scalar on the left:
$\Delta \circ a \circ \Delta^{-1} = \sigma(a) + \Delta(a) \circ \Delta^{-1}$. -/
theorem delta_mul_ofCoeff_mul_deltaInv (a : R) :
    delta (σ := σ) * ofCoeff a * deltaInv =
      ofCoeff (σ a) + ofCoeff (fwdDiff σ a) * deltaInv := by
  rw [delta_mul_ofCoeff, add_mul, mul_assoc, delta_mul_deltaInv, mul_one]

/-! ### Fundamental negative-part identities (equation (3.1) of the paper) -/

/-- For every $m \in \mathbb{N}$ and $q, r \in R$,
$(\Lambda^m \circ q \circ \Delta^{-1} \circ r)_- = \sigma^m(q) \circ \Delta^{-1} \circ r$. -/
theorem negPart_shift_pow_mul_deltaInv_mul (m : ℕ) (q r : R) :
    ((shift (σ := σ)) ^ m * ofCoeff q * deltaInv * ofCoeff r).negPart =
      ofCoeff (((σ : RingAut R) ^ m) q) * deltaInv * ofCoeff r := by
  ext k
  rw [coeff_negPart, coeff_mul_ofCoeff, coeff_mul_ofCoeff, shift_pow,
    mul_assoc (shiftZPow (m : ℤ)), coeff_shiftZPow_mul, coeff_ofCoeff_mul, coeff_ofCoeff_mul,
    coeff_deltaInv, coeff_deltaInv, map_mul]
  by_cases hk : k < 0
  · have hkm : k - (m : ℤ) < 0 := by omega
    simp only [hk, ↓reduceIte, hkm, map_one, mul_one]
    have hq : shiftAutZPow σ (m : ℤ) q = ((σ : RingAut R) ^ m) q := rfl
    rw [hq]
  · simp [hk]

/-- First negative-part operator identity: for any pure-difference operator $K$ and $q, r \in R$,
$(K \circ q \circ \Delta^{-1} \circ r)_- = K(q) \circ \Delta^{-1} \circ r$. -/
theorem negPart_mul_deltaInv_mul {K : PseudoDiffOp R σ} (hK : K.IsPureDiff) (q r : R) :
    (K * ofCoeff q * deltaInv * ofCoeff r).negPart =
      ofCoeff (K.eval q) * deltaInv * ofCoeff r := by
  let N := Int.toNat (max K.orderBound 0)
  have hKb : ∀ k > (N : ℤ), K.coeff k = 0 := fun k hk ↦
    K.coeff_eq_zero_of_gt_orderBound (by omega)
  rw [eq_sum_of_isPureDiff hK N hKb]
  simp only [Finset.sum_mul, negPart_finset_sum, eval_finset_sum, eval_ofCoeff_mul,
    eval_shift_pow, map_sum, map_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmul :
      (ofCoeff (K.coeff j) *
        ((shift (σ := σ)) ^ j * ofCoeff q * deltaInv * ofCoeff r)).negPart =
        ofCoeff (K.coeff j) *
          ((shift (σ := σ)) ^ j * ofCoeff q * deltaInv * ofCoeff r).negPart := by
    ext k
    by_cases hk : k < 0 <;> simp [hk]
  calc
    (ofCoeff (K.coeff j) * (shift : PseudoDiffOp R σ) ^ j *
        ofCoeff q * deltaInv * ofCoeff r).negPart
      = (ofCoeff (K.coeff j) *
          ((shift (σ := σ)) ^ j * ofCoeff q * deltaInv * ofCoeff r)).negPart := by
          simp only [mul_assoc]
    _ = ofCoeff (K.coeff j) *
          ((shift (σ := σ)) ^ j * ofCoeff q * deltaInv * ofCoeff r).negPart := hmul
    _ = ofCoeff (K.coeff j) *
          (ofCoeff (((σ : RingAut R) ^ j) q) * deltaInv * ofCoeff r) := by
          rw [negPart_shift_pow_mul_deltaInv_mul]
    _ = ofCoeff (K.coeff j) * ofCoeff (((σ : RingAut R) ^ j) q) *
          deltaInv * ofCoeff r := by
          simp only [mul_assoc]

/-- For every $m \in \mathbb{N}$ and $q, r \in R$,
$(q \circ \Delta^{-1} \circ r \circ \Lambda^m)_- = q \circ \Delta^{-1} \circ \sigma^{-m}(r)$. -/
theorem negPart_deltaInv_mul_shift_pow (m : ℕ) (q r : R) :
    (ofCoeff q * deltaInv * ofCoeff r * (shift (σ := σ)) ^ m).negPart =
      ofCoeff q * deltaInv * ofCoeff (shiftAutZPow σ (-(m : ℤ)) r) := by
  ext k
  rw [coeff_negPart, shift_pow, coeff_mul_shiftZPow, coeff_mul_ofCoeff, coeff_mul_ofCoeff,
    coeff_ofCoeff_mul, coeff_ofCoeff_mul, coeff_deltaInv, coeff_deltaInv]
  by_cases hk : k < 0
  · have hkm : k - (m : ℤ) < 0 := by omega
    simp only [hk, ↓reduceIte, hkm, mul_one, ← shiftAutZPow_add]
    congr 2
  · simp [hk]

/-- Second negative-part operator identity (with corrected positive sign): for any pure-difference
operator $K$ and $q, r \in R$,
$(q \circ \Delta^{-1} \circ r \circ K)_- = q \circ \Delta^{-1} \circ K^*(r)$. -/
theorem negPart_deltaInv_mul_mul {K : PseudoDiffOp R σ} (hK : K.IsPureDiff) (q r : R) :
    (ofCoeff q * deltaInv * ofCoeff r * K).negPart =
      ofCoeff q * deltaInv * ofCoeff (K.adjointEval r) := by
  let N := Int.toNat (max K.orderBound 0)
  have hKb : ∀ k > (N : ℤ), K.coeff k = 0 := fun k hk ↦
    K.coeff_eq_zero_of_gt_orderBound (by omega)
  rw [eq_sum_of_isPureDiff hK N hKb]
  simp only [Finset.mul_sum, negPart_finset_sum, adjointEval_finset_sum,
    adjointEval_ofCoeff_mul, adjointEval_shift_pow, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hassoc :
      ofCoeff q * deltaInv * ofCoeff r *
          (ofCoeff (K.coeff j) * (shift : PseudoDiffOp R σ) ^ j) =
        ofCoeff q * deltaInv * ofCoeff (r * K.coeff j) * (shift : PseudoDiffOp R σ) ^ j := by
    simp only [mul_assoc, RingHom.map_mul]
  rw [hassoc, negPart_deltaInv_mul_shift_pow, mul_comm r]

/-- Counterexample witnessing that the minus-sign right-hand side
$-q \circ \Delta^{-1} \circ K^*(r)$ fails even at $K = 1, q = 1, r = 1$ whenever $2 \neq 0$
in $R$. -/
theorem negPart_deltaInv_mul_one_ne_neg (h2 : (2 : R) ≠ 0) :
    (ofCoeff (1 : R) * deltaInv (σ := σ) * ofCoeff (1 : R) * 1).negPart ≠
      -(ofCoeff (1 : R) * deltaInv * ofCoeff ((1 : PseudoDiffOp R σ).adjointEval 1)) := by
  intro h
  have hcoeff := congrArg (fun P : PseudoDiffOp R σ ↦ P.coeff (-1)) h
  simp only [coeff_negPart, show (-1 : ℤ) < 0 by omega, ↓reduceIte, mul_one, coeff_neg,
    adjointEval_one, coeff_deltaInv, one_mul, map_one] at hcoeff
  apply h2
  have hsum : (1 : R) + 1 = 0 := eq_neg_iff_add_eq_zero.mp hcoeff
  simpa [one_add_one_eq_two] using hsum

end PseudoDiffOp

end Papers.arxiv_1404_3044
