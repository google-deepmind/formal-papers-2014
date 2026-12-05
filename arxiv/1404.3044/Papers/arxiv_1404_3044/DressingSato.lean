module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Maohua Li, Jingsong He, "The wronskian solution of the constrained discrete KP hierarchy",
arXiv:1404.3044 (v1), https://arxiv.org/abs/1404.3044 (DOI: 10.1016/j.cnsns.2015.10.021).
Original paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.RingTheory.Derivation.Basic
public import Papers.arxiv_1404_3044.GaugeTransformation

import Mathlib.Tactic.NoncommRing

/-!
# Operator Derivations, cdKP Lax Flows, Ablowitz–Ladik $t_2$ Flow, and Dressing Sato Theory

This module develops the coefficientwise operator derivation, cdKP Lax operator hierarchy,
eigenfunction compatibility, Ablowitz–Ladik $t_2$ flow, and dressing Sato equations from
Section 2 of Li–He (`arXiv:1404.3044v1`), over `PseudoDiffOp R σ`:

1. **Operator time-differentiation (`opDeriv`)**: acts coefficientwise via a derivation
   $d : \mathrm{Derivation}\;\mathbb{Z}\;R\;R$, satisfying the noncommutative Leibniz rule
   `opDeriv_mul`, power differentiation `opDeriv_pow`, and action Leibniz laws `eval_opDeriv`
   and `adjointEval_opDeriv` when $d \circ \sigma = \sigma \circ d$.
2. **cdKP Lax operators, flows, and eigenfunctions** (eqs. (2.1)–(2.4)): strict first-order
   `IsFirstOrderLaxOp` ($L_+ = \Delta$) and invariant monic first-order `IsMonicFirstOrderLaxOp`
   ($L = \Delta + u_0 + \sum_{i \ge 1} u_i \Delta^{-i}$), positive part `laxPosPart`
   ($B_l = (L^l)_+$), constraint `IsConstrainedLax`, Lax flow `IsDKPLaxFlow`, leading entry
   $u_1 = q_1 \Lambda^{-1}(r_1)$, and compatibility with $q_{i,t_s} = B_s q_i$,
   $r_{i,t_s} = -B_s^* r_i$.
3. **Ablowitz–Ladik $t_2$ flow** (eq. (2.5)): computes
   $B_2 = \Delta^2 + \sigma(q_1) r_1 + q_1 \sigma^{-1}(r_1)$ for $L = \Delta + q_1 \Delta^{-1} r_1$
   (and monic general $L$) and derives the shifted $t_2$ eigenfunction and adjoint flows.
4. **Dressing operator and Sato equation** (eqs. (2.6)–(2.8)): defines `IsDressingOp`
   ($W_+ = 1$), constructs its explicit two-sided inverse `dressingInv` over any commutative ring
   $R$, defines `dressingLax` ($W \circ \Delta \circ W^{-1}$), proves Sato $\implies$ Lax
   (`isDKPLaxFlow_of_isSatoEq`), and characterizes Lax equivalence modulo $\sigma$-constants
   (`isDKPLaxFlow_dressingLax_iff_const_shift`).

For gauge-generated Lax/Sato flows, multi-channel gauge chains, and concrete polynomial and
difference-differential field witnesses, see `Papers/arxiv-1404.3044/CdKPHierarchy.lean`.

## Main declarations

* `Papers.«arxiv-1404.3044».PseudoDiffOp.opDeriv`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.opDeriv_mul`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.eval_opDeriv`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.adjointEval_opDeriv`
* `Papers.«arxiv-1404.3044».PseudoDiffOp.IsFirstOrderLaxOp`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.IsMonicFirstOrderLaxOp`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.laxPosPart`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.IsConstrainedLax`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.IsDKPLaxFlow`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.opDeriv_constrained_eq_negPart_commutator`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.isDKPLaxFlow_iff_of_isMonicFirstOrderLaxOp`
* `Papers.«arxiv-1404.3044».PseudoDiffOp.laxPosPart_two_of_isFirstOrderLaxOp`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.eval_laxPosPart_two`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.neg_adjointEval_laxPosPart_two`
* `Papers.«arxiv-1404.3044».PseudoDiffOp.IsDressingOp`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.dressingInv`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.dressingLax`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.IsSatoEq`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.isDKPLaxFlow_of_isSatoEq`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.isDKPLaxFlow_dressingLax_iff_const_shift`

## Source correspondence

* Section 2 (eqs. (2.1)–(2.8)) of
  `wronskian_solution_cdkpv25.tex` (`arXiv:1404.3044v1`).

## Formalization notes

1. **Equation (2.1) vs. (2.2) and (2.6)**: Equation (2.1) prints $L = \Delta + \sum_{i \ge 1} u_i
   \Delta^{-i}$ ($L_+ = \Delta$), but $(W \circ \Delta \circ W^{-1})_+ = \Delta - \Delta(w_1)$ and
   $([B_l, L])_0 = \Delta((L^l)_{-1})$, so $L_0 = -1$ is not preserved under the Lax flow. The
   invariant operator class is `IsMonicFirstOrderLaxOp`.
2. **Equation (2.5)**: For $L = \Delta + q_1 \Delta^{-1} r_1$, exact
   computation gives $B_2 = \Delta^2 + \sigma(q_1) r_1 + q_1 \sigma^{-1}(r_1)$, so
   $q_{1,t_2} = \Delta^2 q_1 + (\sigma(q_1) r_1 + q_1 \sigma^{-1}(r_1)) q_1$ and
   $r_{1,t_2} = -(\Delta^*)^2 r_1 - (\sigma(q_1) r_1 + q_1 \sigma^{-1}(r_1)) r_1$, whereas
   equation (2.5) prints $2 q_1^2 r_1$, $+2 q_1 r_1^2$, and $+r_1(n) - 2 r_1(n-1) + r_1(n-2)$.
-/

@[expose] public section

namespace Papers.arxiv_1404_3044

open Finset

namespace PseudoDiffOp

section OpDeriv

variable {R : Type*} [CommRing R] (σ : R ≃+* R)

private lemma deriv_symm_apply {d : Derivation ℤ R R}
    (hdσ : ∀ a : R, d (σ a) = σ (d a)) (a : R) :
    d (σ.symm a) = σ.symm (d a) := by
  apply σ.injective
  rw [← hdσ, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

/-- A derivation commuting with $\sigma$ commutes with every integer shift power $\sigma^k$. -/
theorem deriv_shiftAutZPow {d : Derivation ℤ R R}
    (hdσ : ∀ a : R, d (σ a) = σ (d a)) (k : ℤ) (a : R) :
    d (shiftAutZPow σ k a) = shiftAutZPow σ k (d a) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show (k : ℤ) + 1 = 1 + (k : ℤ) by omega, shiftAutZPow_add, shiftAutZPow_add,
      shiftAutZPow_one, hdσ, ih]
  | pred k ih =>
    rw [show -(k : ℤ) - 1 = (-1 : ℤ) + -(k : ℤ) by omega, shiftAutZPow_add, shiftAutZPow_add,
      shiftAutZPow_neg_one, deriv_symm_apply σ hdσ, ih]

/-- A derivation commuting with $\sigma$ commutes with the forward difference $\Delta$. -/
theorem deriv_fwdDiff {d : Derivation ℤ R R}
    (hdσ : ∀ a : R, d (σ a) = σ (d a)) (a : R) :
    d (fwdDiff σ a) = fwdDiff σ (d a) := by
  rw [fwdDiff_def, fwdDiff_def, map_sub, hdσ]

/-- A derivation commuting with $\sigma$ commutes with iterated forward differences $\Delta^n$. -/
theorem deriv_fwdDiff_iterate {d : Derivation ℤ R R}
    (hdσ : ∀ a : R, d (σ a) = σ (d a)) (n : ℕ) (a : R) :
    d ((fwdDiff σ)^[n] a) = (fwdDiff σ)^[n] (d a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', deriv_fwdDiff σ hdσ, ih]

/-- A derivation commuting with $\sigma$ commutes with the formal adjoint difference $\Delta^*$. -/
theorem deriv_adjDiff {d : Derivation ℤ R R}
    (hdσ : ∀ a : R, d (σ a) = σ (d a)) (a : R) :
    d (adjDiff σ a) = adjDiff σ (d a) := by
  rw [adjDiff_def, adjDiff_def, map_sub, deriv_symm_apply σ hdσ]

/-- A derivation commuting with $\sigma$ commutes with iterated adjoint differences
$(\Delta^*)^n$. -/
theorem deriv_adjDiff_iterate {d : Derivation ℤ R R}
    (hdσ : ∀ a : R, d (σ a) = σ (d a)) (n : ℕ) (a : R) :
    d ((adjDiff σ)^[n] a) = (adjDiff σ)^[n] (d a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', deriv_adjDiff σ hdσ, ih]

/-- Coefficientwise differentiation of a pseudo-difference operator along a derivation
$d : \mathrm{Derivation}\;\mathbb{Z}\;R\;R$. -/
noncomputable def opDeriv (d : Derivation ℤ R R) (P : PseudoDiffOp R σ) : PseudoDiffOp R σ :=
  ⟨fun k ↦ d (P.coeff k), by
    obtain ⟨N, hN⟩ := P.exists_bound
    exact ⟨N, fun k hk ↦ by rw [hN k hk, map_zero]⟩⟩

theorem opDeriv_def (d : Derivation ℤ R R) (P : PseudoDiffOp R σ) :
    (opDeriv σ d P).coeff = fun k ↦ d (P.coeff k) := rfl

@[simp, grind =]
theorem coeff_opDeriv (d : Derivation ℤ R R) (P : PseudoDiffOp R σ) (k : ℤ) :
    (opDeriv σ d P).coeff k = d (P.coeff k) := rfl

@[simp, grind =]
theorem opDeriv_zero (d : Derivation ℤ R R) : opDeriv σ d 0 = 0 := by ext k; simp

@[simp, grind =]
theorem opDeriv_one (d : Derivation ℤ R R) : opDeriv σ d 1 = 0 := by
  ext k; rw [coeff_opDeriv, coeff_one, coeff_zero]; split_ifs <;> simp

@[simp, grind =]
theorem opDeriv_ofCoeff (d : Derivation ℤ R R) (a : R) :
    opDeriv σ d (ofCoeff a) = ofCoeff (d a) := by
  ext k; rw [coeff_opDeriv, coeff_ofCoeff, coeff_ofCoeff]; split_ifs <;> simp

@[simp, grind =]
theorem opDeriv_shiftZPow (d : Derivation ℤ R R) (m : ℤ) :
    opDeriv σ d (shiftZPow m) = 0 := by
  ext k; rw [coeff_opDeriv, coeff_shiftZPow, coeff_zero]; split_ifs <;> simp

@[simp, grind =]
theorem opDeriv_shift (d : Derivation ℤ R R) : opDeriv σ d shift = 0 := by
  rw [shift_def, opDeriv_shiftZPow]

@[simp, grind =]
theorem opDeriv_shiftInv (d : Derivation ℤ R R) : opDeriv σ d shiftInv = 0 := by
  rw [shiftInv_def, opDeriv_shiftZPow]

@[simp, grind =]
theorem opDeriv_delta (d : Derivation ℤ R R) : opDeriv σ d delta = 0 := by
  ext k; rw [coeff_opDeriv, coeff_delta, coeff_zero, map_sub]; split_ifs <;> simp

@[simp, grind =]
theorem opDeriv_deltaInv (d : Derivation ℤ R R) : opDeriv σ d deltaInv = 0 := by
  ext k; rw [coeff_opDeriv, coeff_deltaInv, coeff_zero]; split_ifs <;> simp

@[simp, grind =]
theorem opDeriv_add (d : Derivation ℤ R R) (P Q : PseudoDiffOp R σ) :
    opDeriv σ d (P + Q) = opDeriv σ d P + opDeriv σ d Q := by
  ext k; simp

@[simp, grind =]
theorem opDeriv_neg (d : Derivation ℤ R R) (P : PseudoDiffOp R σ) :
    opDeriv σ d (-P) = -opDeriv σ d P := by
  ext k; simp

@[simp, grind =]
theorem opDeriv_sub (d : Derivation ℤ R R) (P Q : PseudoDiffOp R σ) :
    opDeriv σ d (P - Q) = opDeriv σ d P - opDeriv σ d Q := by
  ext k; simp

@[simp, grind =]
theorem opDeriv_finset_sum {ι : Type*} (d : Derivation ℤ R R) (s : Finset ι)
    (f : ι → PseudoDiffOp R σ) :
    opDeriv σ d (∑ i ∈ s, f i) = ∑ i ∈ s, opDeriv σ d (f i) := by
  ext k; simp

@[simp, grind =]
theorem opDeriv_posPart (d : Derivation ℤ R R) (P : PseudoDiffOp R σ) :
    (opDeriv σ d P).posPart = opDeriv σ d P.posPart := by
  ext k; rw [coeff_posPart, coeff_opDeriv, coeff_opDeriv, coeff_posPart]; split_ifs <;> simp

@[simp, grind =]
theorem opDeriv_negPart (d : Derivation ℤ R R) (P : PseudoDiffOp R σ) :
    (opDeriv σ d P).negPart = opDeriv σ d P.negPart := by
  ext k; rw [coeff_negPart, coeff_opDeriv, coeff_opDeriv, coeff_negPart]; split_ifs <;> simp

theorem isPureDiff_opDeriv (d : Derivation ℤ R R) {P : PseudoDiffOp R σ} (hP : P.IsPureDiff) :
    (opDeriv σ d P).IsPureDiff := fun k hk ↦ by rw [coeff_opDeriv, hP k hk, map_zero]

theorem isPureNeg_opDeriv (d : Derivation ℤ R R) {P : PseudoDiffOp R σ} (hP : P.IsPureNeg) :
    (opDeriv σ d P).IsPureNeg := fun k hk ↦ by rw [coeff_opDeriv, hP k hk, map_zero]

private lemma opDeriv_eq_zero_of_intCast_coeffs (d : Derivation ℤ R R) (P : PseudoDiffOp R σ)
    (hP : ∀ k : ℤ, ∃ c : ℤ, P.coeff k = (c : R)) :
    opDeriv σ d P = 0 := by
  ext k; obtain ⟨c, hc⟩ := hP k; rw [coeff_opDeriv, hc, Derivation.map_intCast, coeff_zero]

private lemma intCast_coeffs_mul {P Q : PseudoDiffOp R σ}
    (hP : ∀ k : ℤ, ∃ c : ℤ, P.coeff k = (c : R))
    (hQ : ∀ k : ℤ, ∃ c : ℤ, Q.coeff k = (c : R)) :
    ∀ k : ℤ, ∃ c : ℤ, (P * Q).coeff k = (c : R) := by
  intro k; rw [coeff_mul]
  let s := Finset.Icc (k - Q.orderBound) P.orderBound
  have hterm : ∀ i : ℤ, ∃ c : ℤ, P.coeff i * shiftAutZPow σ i (Q.coeff (k - i)) = (c : R) := by
    intro i; obtain ⟨a, ha⟩ := hP i; obtain ⟨b, hb⟩ := hQ (k - i)
    exact ⟨a * b, by rw [ha, hb, map_intCast, Int.cast_mul]⟩
  choose f hf using hterm
  exact ⟨∑ i ∈ s, f i, by rw [Int.cast_sum]; exact Finset.sum_congr rfl fun i _ ↦ hf i⟩

@[simp, grind =]
theorem opDeriv_delta_pow (d : Derivation ℤ R R) (n : ℕ) :
    opDeriv σ d ((delta (σ := σ)) ^ n) = 0 := by
  refine opDeriv_eq_zero_of_intCast_coeffs σ d _ ?_
  induction n with
  | zero =>
    intro k; rw [pow_zero, coeff_one]
    split_ifs <;> [exact ⟨1, by simp⟩; exact ⟨0, by simp⟩]
  | succ n ih =>
    rw [pow_succ]; refine intCast_coeffs_mul σ ih fun k ↦ ?_
    rw [coeff_delta]; split_ifs
    · exact ⟨1 - 1, by simp⟩
    · exact ⟨1 - 0, by simp⟩
    · exact ⟨0 - 1, by simp⟩
    · exact ⟨0 - 0, by simp⟩

@[simp, grind =]
theorem opDeriv_deltaInv_pow (d : Derivation ℤ R R) (n : ℕ) :
    opDeriv σ d ((deltaInv (σ := σ)) ^ n) = 0 := by
  refine opDeriv_eq_zero_of_intCast_coeffs σ d _ ?_
  induction n with
  | zero =>
    intro k; rw [pow_zero, coeff_one]
    split_ifs <;> [exact ⟨1, by simp⟩; exact ⟨0, by simp⟩]
  | succ n ih =>
    rw [pow_succ]; refine intCast_coeffs_mul σ ih fun k ↦ ?_
    rw [coeff_deltaInv]; split_ifs <;> [exact ⟨1, by simp⟩; exact ⟨0, by simp⟩]

/-- Noncommutative operator Leibniz rule: when $d \circ \sigma = \sigma \circ d$,
`opDeriv σ d (P * Q) = opDeriv σ d P * Q + P * opDeriv σ d Q`. -/
theorem opDeriv_mul {d : Derivation ℤ R R} (hdσ : ∀ a : R, d (σ a) = σ (d a))
    (P Q : PseudoDiffOp R σ) :
    opDeriv σ d (P * Q) = opDeriv σ d P * Q + P * opDeriv σ d Q := by
  let NP := P.orderBound
  let NQ := Q.orderBound
  have hP : ∀ i > NP, P.coeff i = 0 := fun i hi ↦ P.coeff_eq_zero_of_gt_orderBound hi
  have hQ : ∀ j > NQ, Q.coeff j = 0 := fun j hj ↦ Q.coeff_eq_zero_of_gt_orderBound hj
  have hdP : ∀ i > NP, (opDeriv σ d P).coeff i = 0 := fun i hi ↦ by
    rw [coeff_opDeriv, hP i hi, map_zero]
  have hdQ : ∀ j > NQ, (opDeriv σ d Q).coeff j = 0 := fun j hj ↦ by
    rw [coeff_opDeriv, hQ j hj, map_zero]
  ext k
  rw [coeff_opDeriv, coeff_mul_eq_sum_Icc P Q k NP NQ hP hQ, map_sum, coeff_add,
    coeff_mul_eq_sum_Icc (opDeriv σ d P) Q k NP NQ hdP hQ,
    coeff_mul_eq_sum_Icc P (opDeriv σ d Q) k NP NQ hP hdQ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, deriv_shiftAutZPow σ hdσ,
    coeff_opDeriv, coeff_opDeriv]
  ring

/-- Successive power differentiation rule in `PseudoDiffOp R σ`. -/
theorem opDeriv_pow_succ {d : Derivation ℤ R R} (hdσ : ∀ a : R, d (σ a) = σ (d a))
    (P : PseudoDiffOp R σ) (n : ℕ) :
    opDeriv σ d (P ^ (n + 1)) = opDeriv σ d (P ^ n) * P + P ^ n * opDeriv σ d P := by
  rw [pow_succ, opDeriv_mul σ hdσ]

/-- Noncommutative power differentiation formula:
`opDeriv σ d (P ^ n) = ∑ i ∈ range n, P ^ i * opDeriv σ d P * P ^ (n - 1 - i)`. -/
theorem opDeriv_pow {d : Derivation ℤ R R} (hdσ : ∀ a : R, d (σ a) = σ (d a))
    (P : PseudoDiffOp R σ) (n : ℕ) :
    opDeriv σ d (P ^ n) =
      ∑ i ∈ Finset.range n, P ^ i * opDeriv σ d P * P ^ (n - 1 - i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [opDeriv_pow_succ σ hdσ, ih, Finset.sum_mul, Finset.sum_range_succ, Nat.add_sub_cancel,
      Nat.sub_self, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < n := Finset.mem_range.mp hi
    rw [mul_assoc, ← pow_succ, show n - 1 - i + 1 = n - i by omega]

/-- Commutator invariance for powers: if $d(L) = [B, L]$, then $d(L^l) = [B, L^l]$ for every
$l \in \mathbb{N}$. -/
theorem opDeriv_pow_eq_commutator_of_opDeriv_eq {d : Derivation ℤ R R}
    (hdσ : ∀ a : R, d (σ a) = σ (d a)) {L B : PseudoDiffOp R σ}
    (hL : opDeriv σ d L = B * L - L * B) (l : ℕ) :
    opDeriv σ d (L ^ l) = B * L ^ l - L ^ l * B := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [opDeriv_pow_succ σ hdσ, ih, hL, pow_succ]
    noncomm_ring

/-- Evaluation Leibniz rule for `PseudoDiffOp.eval`:
$d(P(f)) = (dP)(f) + P(d(f))$. -/
theorem eval_opDeriv {d : Derivation ℤ R R} (hdσ : ∀ a : R, d (σ a) = σ (d a))
    (P : PseudoDiffOp R σ) (f : R) :
    d (P.eval f) = (opDeriv σ d P).eval f + P.eval (d f) := by
  let N := Int.toNat (max P.orderBound 0)
  have hP : ∀ k > (N : ℤ), P.coeff k = 0 := fun k hk ↦
    P.coeff_eq_zero_of_gt_orderBound (by omega)
  have hdP : ∀ k > (N : ℤ), (opDeriv σ d P).coeff k = 0 := fun k hk ↦ by
    rw [coeff_opDeriv, hP k hk, map_zero]
  rw [eval_eq_sum P f N hP, eval_eq_sum (opDeriv σ d P) f N hdP, eval_eq_sum P (d f) N hP,
    map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hshift : ((σ : RingAut R) ^ j) f = shiftAutZPow σ (j : ℤ) f := rfl
  have hshiftd : ((σ : RingAut R) ^ j) (d f) = shiftAutZPow σ (j : ℤ) (d f) := rfl
  rw [hshift, hshiftd, Derivation.leibniz, smul_eq_mul, smul_eq_mul, deriv_shiftAutZPow σ hdσ,
    coeff_opDeriv]
  ring

/-- Adjoint evaluation Leibniz rule for `PseudoDiffOp.adjointEval`:
$d(K^*(r)) = (dK)^*(r) + K^*(d(r))$. -/
theorem adjointEval_opDeriv {d : Derivation ℤ R R} (hdσ : ∀ a : R, d (σ a) = σ (d a))
    (K : PseudoDiffOp R σ) (r : R) :
    d (K.adjointEval r) = (opDeriv σ d K).adjointEval r + K.adjointEval (d r) := by
  let N := Int.toNat (max K.orderBound 0)
  have hK : ∀ k > (N : ℤ), K.coeff k = 0 := fun k hk ↦
    K.coeff_eq_zero_of_gt_orderBound (by omega)
  have hdK : ∀ k > (N : ℤ), (opDeriv σ d K).coeff k = 0 := fun k hk ↦ by
    rw [coeff_opDeriv, hK k hk, map_zero]
  rw [adjointEval_eq_sum K r N hK, adjointEval_eq_sum (opDeriv σ d K) r N hdK,
    adjointEval_eq_sum K (d r) N hK, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [deriv_shiftAutZPow σ hdσ, Derivation.leibniz, smul_eq_mul, map_mul,
    coeff_opDeriv]
  ring

end OpDeriv

/-! ### cdKP Lax operators, $k$-constraint, Lax flow, and eigenfunction compatibility -/

section LaxAndConstraint

variable {R : Type*} [CommRing R] (σ : R ≃+* R)

/-- Strict first-order dKP Lax operator $L = \Delta + \sum_{i \ge 1} u_i \Delta^{-i}$
($L_+ = \Delta$). -/
def IsFirstOrderLaxOp (L : PseudoDiffOp R σ) : Prop :=
  (∀ k > 1, L.coeff k = 0) ∧ L.coeff 1 = 1 ∧ L.coeff 0 = -1

theorem isFirstOrderLaxOp_def (L : PseudoDiffOp R σ) :
    IsFirstOrderLaxOp σ L =
      ((∀ k > 1, L.coeff k = 0) ∧ L.coeff 1 = 1 ∧ L.coeff 0 = -1) := rfl

@[simp, grind =]
theorem isFirstOrderLaxOp_iff_posPart_eq_delta (L : PseudoDiffOp R σ) :
    IsFirstOrderLaxOp σ L ↔ L.posPart = delta := by
  constructor
  · rintro ⟨hgt, h1, h0⟩; ext k; rw [coeff_posPart, coeff_delta]
    rcases lt_trichotomy k 0 with hk0 | rfl | hkpos
    · simp [not_le.mpr hk0, show k ≠ 1 by omega, show k ≠ 0 by omega]
    · simp [h0]
    · rcases eq_or_lt_of_le (by omega : 1 ≤ k) with rfl | hkgt
      · simp [h1]
      · simp [show 0 ≤ k by omega, hgt k hkgt, show k ≠ 1 by omega, show k ≠ 0 by omega]
  · intro h
    refine ⟨fun k hk ↦ ?_, ?_, ?_⟩
    · have hc := congrArg (fun P : PseudoDiffOp R σ ↦ P.coeff k) h
      simpa [show 0 ≤ k by omega, show k ≠ 1 by omega, show k ≠ 0 by omega] using hc
    · simpa using congrArg (fun P : PseudoDiffOp R σ ↦ P.coeff 1) h
    · simpa using congrArg (fun P : PseudoDiffOp R σ ↦ P.coeff 0) h

/-- General monic first-order dKP Lax operator
$L = \Delta + u_0 + \sum_{i \ge 1} u_i \Delta^{-i}$, invariant under the dKP Lax flows
$\partial_{t_l} L = [(L^l)_+, L]$ and generated by dressing $W \circ \Delta \circ W^{-1}$. -/
def IsMonicFirstOrderLaxOp (L : PseudoDiffOp R σ) : Prop :=
  (∀ k > 1, L.coeff k = 0) ∧ L.coeff 1 = 1

theorem isMonicFirstOrderLaxOp_def (L : PseudoDiffOp R σ) :
    IsMonicFirstOrderLaxOp σ L = ((∀ k > 1, L.coeff k = 0) ∧ L.coeff 1 = 1) := rfl

theorem IsFirstOrderLaxOp.isMonicFirstOrderLaxOp {L : PseudoDiffOp R σ}
    (hL : IsFirstOrderLaxOp σ L) : IsMonicFirstOrderLaxOp σ L :=
  ⟨hL.1, hL.2.1⟩

/-- Characterization of the nonnegative part of a monic first-order Lax operator:
$L_+ = \Delta + (L_0 + 1)$. -/
theorem isMonicFirstOrderLaxOp_iff_posPart (L : PseudoDiffOp R σ) :
    IsMonicFirstOrderLaxOp σ L ↔ L.posPart = delta + ofCoeff (L.coeff 0 + 1) := by
  constructor
  · rintro ⟨hgt, h1⟩; ext k; rw [coeff_posPart, coeff_add, coeff_delta, coeff_ofCoeff]
    rcases lt_trichotomy k 0 with hk0 | rfl | hkpos
    · simp [not_le.mpr hk0, show k ≠ 1 by omega, show k ≠ 0 by omega]
    · simp
    · rcases eq_or_lt_of_le (by omega : 1 ≤ k) with rfl | hkgt
      · simp [h1]
      · simp [show 0 ≤ k by omega, hgt k hkgt, show k ≠ 1 by omega, show k ≠ 0 by omega]
  · intro h
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · have hc := congrArg (fun P : PseudoDiffOp R σ ↦ P.coeff k) h
      simpa [show 0 ≤ k by omega, show k ≠ 1 by omega, show k ≠ 0 by omega] using hc
    · simpa using congrArg (fun P : PseudoDiffOp R σ ↦ P.coeff 1) h

/-- Leading $\Lambda^{-1}$ coefficient of an $m$-component negative part
$L_- = \sum_{i=1}^m q_i \Delta^{-1} r_i$. -/
theorem coeff_neg_one_of_negPart_eq_sum {L : PseudoDiffOp R σ} {m : ℕ} (q r : Fin m → R)
    (hL : L.negPart = ∑ i : Fin m, ofCoeff (q i) * deltaInv * ofCoeff (r i)) :
    L.coeff (-1) = ∑ i : Fin m, q i * σ.symm (r i) := by
  have h1 : L.coeff (-1) = L.negPart.coeff (-1) := by simp
  rw [h1, hL, coeff_finset_sum]
  exact Finset.sum_congr rfl fun i _ ↦ coeff_ofCoeff_mul_deltaInv_mul_ofCoeff_neg_one (q i) (r i)

/-- Single-component leading coefficient relation $u_1 = q_1 \Lambda^{-1}(r_1)$ when
$L_- = q_1 \Delta^{-1} r_1$. -/
theorem coeff_neg_one_of_negPart_eq_single {L : PseudoDiffOp R σ} {q₁ r₁ : R}
    (hL : L.negPart = ofCoeff q₁ * deltaInv * ofCoeff r₁) :
    L.coeff (-1) = q₁ * σ.symm r₁ := by
  have h1 : L.coeff (-1) = L.negPart.coeff (-1) := by simp
  rw [h1, hL, coeff_ofCoeff_mul_deltaInv_mul_ofCoeff_neg_one]

/-- Positive projection $B_l = (L^l)_+$ generating the $t_l$ flow of the dKP hierarchy. -/
noncomputable def laxPosPart (L : PseudoDiffOp R σ) (l : ℕ) : PseudoDiffOp R σ :=
  (L ^ l).posPart

theorem laxPosPart_def (L : PseudoDiffOp R σ) (l : ℕ) :
    laxPosPart σ L l = (L ^ l).posPart := rfl

theorem isPureDiff_laxPosPart (L : PseudoDiffOp R σ) (l : ℕ) :
    (laxPosPart σ L l).IsPureDiff :=
  isPureDiff_posPart (L ^ l)

/-- $m$-component $l$-constraint condition on a Lax operator $L$:
$(L^l)_- = \sum_{i=1}^m q_i \circ \Delta^{-1} \circ r_i$. -/
def IsConstrainedLax (L : PseudoDiffOp R σ) (l m : ℕ) (q r : Fin m → R) : Prop :=
  (L ^ l).negPart = ∑ i : Fin m, ofCoeff (q i) * deltaInv * ofCoeff (r i)

theorem isConstrainedLax_def (L : PseudoDiffOp R σ) (l m : ℕ) (q r : Fin m → R) :
    IsConstrainedLax σ L l m q r =
      ((L ^ l).negPart = ∑ i : Fin m, ofCoeff (q i) * deltaInv * ofCoeff (r i)) := rfl

/-- The discrete KP Lax equation $d(L) = [(L^l)_+, L]$. -/
def IsDKPLaxFlow (d : Derivation ℤ R R) (L : PseudoDiffOp R σ) (l : ℕ) : Prop :=
  opDeriv σ d L = laxPosPart σ L l * L - L * laxPosPart σ L l

theorem isDKPLaxFlow_def (d : Derivation ℤ R R) (L : PseudoDiffOp R σ) (l : ℕ) :
    IsDKPLaxFlow σ d L l =
      (opDeriv σ d L = laxPosPart σ L l * L - L * laxPosPart σ L l) := rfl

/-- Fundamental commutator identity $[B_l, L] = -[(L^l)_-, L]$. -/
theorem laxPosPart_commutator_eq_neg_negPart_commutator (L : PseudoDiffOp R σ) (l : ℕ) :
    laxPosPart σ L l * L - L * laxPosPart σ L l =
      -((L ^ l).negPart * L - L * (L ^ l).negPart) := by
  have hcomm : L ^ l * L = L * L ^ l := (Commute.pow_self L l).eq
  have hsplit : L ^ l = laxPosPart σ L l + (L ^ l).negPart :=
    (posPart_add_negPart (L ^ l)).symm
  have h1 : laxPosPart σ L l * L + (L ^ l).negPart * L =
      L * laxPosPart σ L l + L * (L ^ l).negPart := by
    rw [← add_mul, ← hsplit, hcomm]
    conv_lhs => rw [hsplit]
    rw [mul_add]
  calc
    laxPosPart σ L l * L - L * laxPosPart σ L l
      = (laxPosPart σ L l * L + (L ^ l).negPart * L) -
          (L * laxPosPart σ L l + (L ^ l).negPart * L) := by abel
    _ = (L * laxPosPart σ L l + L * (L ^ l).negPart) -
          (L * laxPosPart σ L l + (L ^ l).negPart * L) := by rw [h1]
    _ = -((L ^ l).negPart * L - L * (L ^ l).negPart) := by abel

/-- For a monic first-order Lax operator $L$, the commutator $[B_l, L]$ vanishes in all shifts
$\Lambda^k$ with $k \ge 1$ and has $\Lambda^0$ coefficient $\Delta((L^l)_{-1})$. -/
theorem coeff_laxPosPart_commutator_of_isMonicFirstOrderLaxOp {L : PseudoDiffOp R σ}
    (hL : IsMonicFirstOrderLaxOp σ L) (l : ℕ) :
    (∀ k ≥ (1 : ℤ), (laxPosPart σ L l * L - L * laxPosPart σ L l).coeff k = 0) ∧
      (laxPosPart σ L l * L - L * laxPosPart σ L l).coeff 0 =
        fwdDiff σ ((L ^ l).coeff (-1)) := by
  have hNeg : ∀ i > (-1 : ℤ), ((L ^ l).negPart).coeff i = 0 := fun i hi ↦ by
    rw [coeff_negPart, ite_eq_right (fun h ↦ absurd h (not_lt.mpr (by omega)))]
  constructor
  · intro k hk
    rw [laxPosPart_commutator_eq_neg_negPart_commutator, coeff_neg, coeff_sub,
      coeff_mul_eq_sum_Icc ((L ^ l).negPart) L k (-1) 1 hNeg hL.1,
      coeff_mul_eq_sum_Icc L ((L ^ l).negPart) k 1 (-1) hL.1 hNeg]
    rw [Finset.sum_eq_zero (fun i hi ↦ by simp only [Finset.mem_Icc] at hi; omega),
      Finset.sum_eq_zero (fun i hi ↦ by simp only [Finset.mem_Icc] at hi; omega),
      sub_zero, neg_zero]
  · rw [laxPosPart_commutator_eq_neg_negPart_commutator, coeff_neg, coeff_sub,
      coeff_mul_eq_sum_Icc ((L ^ l).negPart) L 0 (-1) 1 hNeg hL.1,
      coeff_mul_eq_sum_Icc L ((L ^ l).negPart) 0 1 (-1) hL.1 hNeg]
    have hIcc1 : Finset.Icc ((0 : ℤ) - 1) (-1) = {(-1 : ℤ)} := by decide
    have hIcc2 : Finset.Icc ((0 : ℤ) - (-1)) 1 = {(1 : ℤ)} := by decide
    rw [hIcc1, hIcc2, Finset.sum_singleton, Finset.sum_singleton]
    have hneg1 : ((L ^ l).negPart).coeff (-1) = (L ^ l).coeff (-1) := by simp
    rw [show (0 : ℤ) - (-1) = 1 by omega, show (0 : ℤ) - 1 = -1 by omega, hneg1, hL.2, map_one,
      mul_one, one_mul, shiftAutZPow_one, fwdDiff_def]
    ring

/-- Under a strict first-order Lax operator ($L_+ = \Delta$), any Lax flow forces
$\Delta((L^l)_{-1}) = 0$. -/
theorem fwdDiff_coeff_neg_one_eq_zero_of_isFirstOrderLaxOp {d : Derivation ℤ R R}
    {L : PseudoDiffOp R σ} (hL : IsFirstOrderLaxOp σ L) (l : ℕ)
    (hflow : IsDKPLaxFlow σ d L l) :
    fwdDiff σ ((L ^ l).coeff (-1)) = 0 := by
  have hc := congrArg (fun P : PseudoDiffOp R σ ↦ P.coeff 0) hflow
  rw [coeff_opDeriv, hL.2.2, map_neg, Derivation.map_one_eq_zero, neg_zero] at hc
  have hcomm := (coeff_laxPosPart_commutator_of_isMonicFirstOrderLaxOp σ
    hL.isMonicFirstOrderLaxOp l).2
  exact hcomm.symm.trans hc.symm

/-- Compatibility of the eigenfunction / adjoint-eigenfunction evolution equations
$d(q_i) = B(q_i)$ and $d(r_i) = -B^*(r_i)$ with $([B, P])_-$ for any pure-difference operator
$B$ and $P = \sum_{i=1}^m q_i \circ \Delta^{-1} \circ r_i$. -/
theorem opDeriv_constrained_eq_negPart_commutator {d : Derivation ℤ R R}
    (hdσ : ∀ a : R, d (σ a) = σ (d a)) {B : PseudoDiffOp R σ} (hB : B.IsPureDiff)
    {m : ℕ} (q r : Fin m → R)
    (hq : ∀ i : Fin m, d (q i) = B.eval (q i))
    (hr : ∀ i : Fin m, d (r i) = -(B.adjointEval (r i))) :
    opDeriv σ d (∑ i : Fin m, ofCoeff (q i) * deltaInv * ofCoeff (r i)) =
      (B * (∑ i : Fin m, ofCoeff (q i) * deltaInv * ofCoeff (r i)) -
        (∑ i : Fin m, ofCoeff (q i) * deltaInv * ofCoeff (r i)) * B).negPart := by
  rw [opDeriv_finset_sum, Finset.mul_sum, Finset.sum_mul, negPart_sub, negPart_finset_sum,
    negPart_finset_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hassocL :
      B * (ofCoeff (q i) * deltaInv * ofCoeff (r i)) =
        B * ofCoeff (q i) * deltaInv * ofCoeff (r i) := by
    simp only [mul_assoc]
  rw [hassocL, negPart_mul_deltaInv_mul hB, negPart_deltaInv_mul_mul hB,
    opDeriv_mul σ hdσ, opDeriv_mul σ hdσ, opDeriv_deltaInv, mul_zero, add_zero,
    opDeriv_ofCoeff, opDeriv_ofCoeff, hq i, hr i, RingHom.map_neg, mul_neg]
  abel

private lemma negPart_commutator_eq_negPart_sub_negPart (B P : PseudoDiffOp R σ)
    (hB : B.IsPureDiff) :
    (B * P - P * B).negPart = (B * P.negPart - P.negPart * B).negPart := by
  have hsplit : P = P.posPart + P.negPart := (posPart_add_negPart P).symm
  have hpure : (B * P.posPart - P.posPart * B).negPart = 0 :=
    negPart_eq_zero_iff.mpr (isPureDiff_sub (isPureDiff_mul hB (isPureDiff_posPart P))
      (isPureDiff_mul (isPureDiff_posPart P) hB))
  calc
    (B * P - P * B).negPart
      = (B * (P.posPart + P.negPart) - (P.posPart + P.negPart) * B).negPart := by
          conv_lhs => rw [hsplit]
    _ = ((B * P.posPart - P.posPart * B) + (B * P.negPart - P.negPart * B)).negPart := by
          rw [mul_add, add_mul]; abel_nf
    _ = (B * P.negPart - P.negPart * B).negPart := by rw [negPart_add, hpure, zero_add]

/-- Negative part of `opDeriv σ d (L ^ l)` under `IsDKPLaxFlow σ d L s`:
$d((L^l)_-) = ([B_s, (L^l)_-])_-$. -/
theorem negPart_opDeriv_pow_of_isDKPLaxFlow {d : Derivation ℤ R R}
    (hdσ : ∀ a : R, d (σ a) = σ (d a)) {L : PseudoDiffOp R σ} {s : ℕ}
    (hflow : IsDKPLaxFlow σ d L s) (l : ℕ) :
    opDeriv σ d ((L ^ l).negPart) =
      (laxPosPart σ L s * (L ^ l).negPart - (L ^ l).negPart * laxPosPart σ L s).negPart := by
  rw [← opDeriv_negPart, opDeriv_pow_eq_commutator_of_opDeriv_eq σ hdσ hflow l]
  exact negPart_commutator_eq_negPart_sub_negPart σ (laxPosPart σ L s) (L ^ l)
    (isPureDiff_laxPosPart σ L s)

/-- Eigenfunction / adjoint-eigenfunction consistency for $l$-constrained Lax operators. -/
theorem opDeriv_constrainedLax_eq_of_eigenfunction {d : Derivation ℤ R R}
    (hdσ : ∀ a : R, d (σ a) = σ (d a)) {L : PseudoDiffOp R σ} {l s m : ℕ}
    {q r : Fin m → R} (hcon : IsConstrainedLax σ L l m q r)
    (hq : ∀ i : Fin m, d (q i) = (laxPosPart σ L s).eval (q i))
    (hr : ∀ i : Fin m, d (r i) = -((laxPosPart σ L s).adjointEval (r i))) :
    opDeriv σ d ((L ^ l).negPart) =
      (laxPosPart σ L s * (L ^ l).negPart - (L ^ l).negPart * laxPosPart σ L s).negPart := by
  rw [hcon]
  exact opDeriv_constrained_eq_negPart_commutator σ hdσ (isPureDiff_laxPosPart σ L s) q r hq hr

/-- Equivalence characterizing `IsDKPLaxFlow σ d L s` for any monic first-order Lax operator $L$:
the negative part evolves by $([B_s, L_-])_-$ and $d(L_0) = \Delta((L^s)_{-1})$. -/
theorem isDKPLaxFlow_iff_of_isMonicFirstOrderLaxOp {d : Derivation ℤ R R}
    {L : PseudoDiffOp R σ} (hL : IsMonicFirstOrderLaxOp σ L) (s : ℕ) :
    IsDKPLaxFlow σ d L s ↔
      opDeriv σ d L.negPart =
        (laxPosPart σ L s * L.negPart - L.negPart * laxPosPart σ L s).negPart ∧
      d (L.coeff 0) = fwdDiff σ ((L ^ s).coeff (-1)) := by
  have hneg_eq := negPart_commutator_eq_negPart_sub_negPart σ (laxPosPart σ L s) L
    (isPureDiff_laxPosPart σ L s)
  have hcomm := coeff_laxPosPart_commutator_of_isMonicFirstOrderLaxOp σ hL s
  constructor
  · intro hflow
    refine ⟨?_, ?_⟩
    · rw [← opDeriv_negPart, hflow, hneg_eq]
    · simpa [hcomm.2] using congrArg (fun P : PseudoDiffOp R σ ↦ P.coeff 0) hflow
  · rintro ⟨hneg, h0⟩
    rw [isDKPLaxFlow_def]
    ext k
    rcases lt_trichotomy k 0 with hk0 | rfl | hkpos
    · have hkL : (opDeriv σ d L).coeff k = (opDeriv σ d L.negPart).coeff k := by
        rw [← opDeriv_negPart]; simp [hk0]
      have hkR : (laxPosPart σ L s * L - L * laxPosPart σ L s).coeff k =
          (laxPosPart σ L s * L.negPart - L.negPart * laxPosPart σ L s).negPart.coeff k := by
        rw [← hneg_eq]; simp [hk0]
      rw [hkL, hkR, hneg]
    · rw [coeff_opDeriv, h0, hcomm.2]
    · rcases eq_or_lt_of_le (by omega : 1 ≤ k) with rfl | hkgt
      · rw [coeff_opDeriv, hL.2, Derivation.map_one_eq_zero, hcomm.1 1 le_rfl]
      · rw [coeff_opDeriv, hL.1 k hkgt, map_zero, hcomm.1 k (by omega)]

end LaxAndConstraint

/-! ### Ablowitz–Ladik $t_2$ flow -/

section AblowitzLadik

variable {R : Type*} [CommRing R] (σ : R ≃+* R)

/-- The nonnegative part of $a \circ \Delta^{-1} \circ b$ is zero. -/
theorem posPart_ofCoeff_mul_deltaInv_mul (a b : R) :
    (ofCoeff (σ := σ) a * deltaInv * ofCoeff b).posPart = 0 := by
  ext k; rw [coeff_posPart, coeff_zero]
  split_ifs with hk
  · exact isPureNeg_mul_ofCoeff _ (isPureNeg_ofCoeff_mul _ isPureNeg_deltaInv) k hk
  · rfl

/-- Exact $B_2 = (L^2)_+$ for a monic first-order $1$-component constrained Lax operator
$L = \Delta + u_0 + q_1 \Delta^{-1} r_1$ ($u_0 = L_0 + 1$). -/
theorem laxPosPart_two_of_isMonicFirstOrderLaxOp {L : PseudoDiffOp R σ}
    (hL : IsMonicFirstOrderLaxOp σ L) {q₁ r₁ : R}
    (hneg : L.negPart = ofCoeff q₁ * deltaInv * ofCoeff r₁) :
    laxPosPart σ L 2 =
      (delta + ofCoeff (L.coeff 0 + 1)) ^ 2 + ofCoeff (σ q₁ * r₁ + q₁ * σ.symm r₁) := by
  let u₀ : R := L.coeff 0 + 1
  let P : PseudoDiffOp R σ := ofCoeff q₁ * deltaInv * ofCoeff r₁
  have hpos : L.posPart = delta + ofCoeff u₀ := (isMonicFirstOrderLaxOp_iff_posPart σ L).mp hL
  have hL_eq : L = (delta + ofCoeff u₀) + P := by rw [← posPart_add_negPart L, hpos, hneg]
  have hP_neg : P.IsPureNeg := isPureNeg_mul_ofCoeff _ (isPureNeg_ofCoeff_mul _ isPureNeg_deltaInv)
  have hP_sq : (P * P).posPart = 0 := by
    ext k; rw [coeff_posPart, coeff_zero]; split_ifs with hk
    · exact isPureNeg_mul hP_neg hP_neg k hk
    · rfl
  have hleft : (delta * P).posPart = ofCoeff (σ q₁ * r₁) := by
    calc
      (delta * P).posPart
        = ((delta * ofCoeff q₁ * deltaInv) * ofCoeff r₁).posPart := by
            simp only [P, mul_assoc]
      _ = ((ofCoeff (σ q₁) + ofCoeff (fwdDiff σ q₁) * deltaInv) * ofCoeff r₁).posPart := by
            rw [delta_mul_ofCoeff_mul_deltaInv]
      _ = (ofCoeff (σ q₁ * r₁)).posPart +
            (ofCoeff (fwdDiff σ q₁) * deltaInv * ofCoeff r₁).posPart := by
            rw [add_mul, ← RingHom.map_mul, posPart_add]
      _ = ofCoeff (σ q₁ * r₁) := by
            rw [posPart_eq_self_iff.mpr (isPureDiff_ofCoeff _), posPart_ofCoeff_mul_deltaInv_mul,
              add_zero]
  have hright : (P * delta).posPart = ofCoeff (q₁ * σ.symm r₁) := by
    calc
      (P * delta).posPart
        = (ofCoeff q₁ * (deltaInv * ofCoeff r₁ * delta)).posPart := by
            simp only [P, mul_assoc]
      _ = (ofCoeff q₁ * (ofCoeff (σ.symm r₁) + deltaInv * ofCoeff (adjDiff σ r₁))).posPart := by
            rw [deltaInv_mul_ofCoeff_mul_delta]
      _ = (ofCoeff (q₁ * σ.symm r₁)).posPart +
            (ofCoeff q₁ * deltaInv * ofCoeff (adjDiff σ r₁)).posPart := by
            rw [mul_add, ← RingHom.map_mul, posPart_add]; simp only [mul_assoc]
      _ = ofCoeff (q₁ * σ.symm r₁) := by
            rw [posPart_eq_self_iff.mpr (isPureDiff_ofCoeff _), posPart_ofCoeff_mul_deltaInv_mul,
              add_zero]
  have huP : (ofCoeff (σ := σ) u₀ * P).posPart = 0 := by
    ext k; rw [coeff_posPart, coeff_zero]; split_ifs with hk
    · exact isPureNeg_ofCoeff_mul _ hP_neg k hk
    · rfl
  have hPu : (P * ofCoeff (σ := σ) u₀).posPart = 0 := by
    ext k; rw [coeff_posPart, coeff_zero]; split_ifs with hk
    · exact isPureNeg_mul_ofCoeff _ hP_neg k hk
    · rfl
  have hpure_sq : ((delta + ofCoeff (σ := σ) u₀) ^ 2).posPart = (delta + ofCoeff u₀) ^ 2 :=
    posPart_eq_self_iff.mpr
      (isPureDiff_pow (isPureDiff_add isPureDiff_delta (isPureDiff_ofCoeff _)) 2)
  rw [laxPosPart_def, hL_eq, sq, add_mul, mul_add (delta + ofCoeff u₀), mul_add P, ← sq,
    posPart_add, posPart_add, posPart_add, hpure_sq, hP_sq, add_zero, add_mul, mul_add,
    posPart_add, posPart_add, hleft, hright, huP, hPu, add_zero, add_zero, add_assoc,
    ← RingHom.map_add, ← hL_eq]

/-- Exact $B_2 = (L^2)_+$ for a strict first-order $1$-component constrained Lax operator
$L = \Delta + q_1 \Delta^{-1} r_1$:
$$B_2 = \Delta^2 + \sigma(q_1) r_1 + q_1 \sigma^{-1}(r_1).$$ -/
theorem laxPosPart_two_of_isFirstOrderLaxOp {L : PseudoDiffOp R σ} (hL : IsFirstOrderLaxOp σ L)
    {q₁ r₁ : R} (hneg : L.negPart = ofCoeff q₁ * deltaInv * ofCoeff r₁) :
    laxPosPart σ L 2 = delta ^ 2 + ofCoeff (σ q₁ * r₁ + q₁ * σ.symm r₁) := by
  have h := laxPosPart_two_of_isMonicFirstOrderLaxOp σ hL.isMonicFirstOrderLaxOp hneg
  simpa [hL.2.2] using h

/-- Exact $t_2$ eigenfunction action $B_2(q_1)$ for
$B_2 = \Delta^2 + \sigma(q_1) r_1 + q_1 \sigma^{-1}(r_1)$. -/
theorem eval_laxPosPart_two (q₁ r₁ : R) :
    (delta (σ := σ) ^ 2 + ofCoeff (σ q₁ * r₁ + q₁ * σ.symm r₁)).eval q₁ =
      (fwdDiff σ)^[2] q₁ + (σ q₁ * r₁ + q₁ * σ.symm r₁) * q₁ := by
  rw [eval_add, eval_delta_pow, eval_ofCoeff]

/-- Shift expansion of $B_2(q_1)$:
$\sigma^2(q_1) - 2 \sigma(q_1) + q_1 + (\sigma(q_1) r_1 + q_1 \sigma^{-1}(r_1)) q_1$. -/
theorem eval_laxPosPart_two_shift (q₁ r₁ : R) :
    (delta (σ := σ) ^ 2 + ofCoeff (σ q₁ * r₁ + q₁ * σ.symm r₁)).eval q₁ =
      ((σ : RingAut R) ^ 2) q₁ - 2 * σ q₁ + q₁ + (σ q₁ * r₁ + q₁ * σ.symm r₁) * q₁ := by
  rw [eval_laxPosPart_two, Function.iterate_succ_apply', Function.iterate_one, fwdDiff_def,
    fwdDiff_def, map_sub]
  have hsq : ((σ : RingAut R) ^ 2) q₁ = σ (σ q₁) := by rw [sq, RingAut.mul_apply]
  rw [hsq]; ring

/-- Exact $t_2$ adjoint-eigenfunction action $-B_2^*(r_1)$ for
$B_2 = \Delta^2 + \sigma(q_1) r_1 + q_1 \sigma^{-1}(r_1)$. -/
theorem neg_adjointEval_laxPosPart_two (q₁ r₁ : R) :
    -(delta (σ := σ) ^ 2 + ofCoeff (σ q₁ * r₁ + q₁ * σ.symm r₁)).adjointEval r₁ =
      -(adjDiff σ)^[2] r₁ - (σ q₁ * r₁ + q₁ * σ.symm r₁) * r₁ := by
  rw [adjointEval_add, adjointEval_delta_pow, adjointEval_ofCoeff]; ring

/-- Shift expansion of $-B_2^*(r_1)$:
$-(\sigma^{-2}(r_1) - 2 \sigma^{-1}(r_1) + r_1) - (\sigma(q_1) r_1 + q_1 \sigma^{-1}(r_1)) r_1$. -/
theorem neg_adjointEval_laxPosPart_two_shift (q₁ r₁ : R) :
    -(delta (σ := σ) ^ 2 + ofCoeff (σ q₁ * r₁ + q₁ * σ.symm r₁)).adjointEval r₁ =
      -(shiftAutZPow σ (-2) r₁ - 2 * σ.symm r₁ + r₁) - (σ q₁ * r₁ + q₁ * σ.symm r₁) * r₁ := by
  rw [neg_adjointEval_laxPosPart_two, Function.iterate_succ_apply', Function.iterate_one,
    adjDiff_def, adjDiff_def, map_sub]
  have hm2 : shiftAutZPow σ (-2) r₁ = σ.symm (σ.symm r₁) := by
    rw [show (-2 : ℤ) = (-1 : ℤ) + (-1 : ℤ) by omega, shiftAutZPow_add, shiftAutZPow_neg_one]
  rw [hm2]; ring

end AblowitzLadik

/-! ### Dressing operators and Sato equation -/

section DressingAndSato

variable {R : Type*} [CommRing R] (σ : R ≃+* R)

/-- A pseudo-difference operator $W$ is a dressing operator ($W = 1 + \sum_{j \ge 1} w_j
\Delta^{-j}$) if $W_k = 0$ for $k > 0$ and $W_0 = 1$. -/
def IsDressingOp (W : PseudoDiffOp R σ) : Prop :=
  (∀ k > 0, W.coeff k = 0) ∧ W.coeff 0 = 1

theorem isDressingOp_def (W : PseudoDiffOp R σ) :
    IsDressingOp σ W = ((∀ k > 0, W.coeff k = 0) ∧ W.coeff 0 = 1) := rfl

@[simp, grind =]
theorem isDressingOp_iff_posPart_eq_one (W : PseudoDiffOp R σ) :
    IsDressingOp σ W ↔ W.posPart = 1 := by
  constructor
  · rintro ⟨hgt, h0⟩; ext k; rw [coeff_posPart, coeff_one]
    rcases lt_trichotomy k 0 with hk0 | rfl | hkpos
    · simp [not_le.mpr hk0, show k ≠ 0 by omega]
    · simp [h0]
    · simp [show 0 ≤ k by omega, hgt k hkpos, show k ≠ 0 by omega]
  · intro h; refine ⟨fun k hk ↦ ?_, ?_⟩
    · simpa [show 0 ≤ k by omega, show k ≠ 0 by omega] using
        congrArg (fun P : PseudoDiffOp R σ ↦ P.coeff k) h
    · simpa using congrArg (fun P : PseudoDiffOp R σ ↦ P.coeff 0) h

theorem isDressingOp_one : IsDressingOp σ (1 : PseudoDiffOp R σ) := by
  rw [isDressingOp_iff_posPart_eq_one, posPart_eq_self_iff.mpr isPureDiff_one]

theorem isDressingOp_mul {W₁ W₂ : PseudoDiffOp R σ}
    (h₁ : IsDressingOp σ W₁) (h₂ : IsDressingOp σ W₂) :
    IsDressingOp σ (W₁ * W₂) := by
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [coeff_mul_eq_sum_Icc W₁ W₂ k 0 0 h₁.1 h₂.1]
    exact Finset.sum_eq_zero fun i hi ↦ by simp only [Finset.mem_Icc] at hi; omega
  · rw [coeff_mul_eq_sum_Icc W₁ W₂ 0 0 0 h₁.1 h₂.1]
    have hIcc : Finset.Icc (0 - (0 : ℤ)) 0 = {0} := by decide
    rw [hIcc, Finset.sum_singleton, sub_zero, h₁.2, h₂.2, map_one, mul_one]

/-- Recursive negative-mode coefficients of the formal inverse $W^{-1}$ of a dressing operator. -/
noncomputable def dressingInvCoeff (W : PseudoDiffOp R σ) (n : ℕ) : R :=
  match n with
  | 0 => 1
  | n + 1 =>
      - ∑ j ∈ (Finset.range (n + 1)).attach,
          W.coeff (-((n + 1 - j.1 : ℕ) : ℤ)) *
            shiftAutZPow σ (-((n + 1 - j.1 : ℕ) : ℤ)) (dressingInvCoeff W j.1)
termination_by n
decreasing_by
  exact Finset.mem_range.mp j.2

private lemma dressingInvCoeff_zero (W : PseudoDiffOp R σ) :
    dressingInvCoeff σ W 0 = 1 := by rw [dressingInvCoeff]

private lemma dressingInvCoeff_succ (W : PseudoDiffOp R σ) (n : ℕ) :
    dressingInvCoeff σ W (n + 1) =
      - ∑ j ∈ Finset.range (n + 1),
          W.coeff (-((n + 1 - j : ℕ) : ℤ)) *
            shiftAutZPow σ (-((n + 1 - j : ℕ) : ℤ)) (dressingInvCoeff σ W j) := by
  rw [dressingInvCoeff]; congr 1
  simpa using (Finset.sum_attach (Finset.range (n + 1)) fun j ↦
    W.coeff (-((n + 1 - j : ℕ) : ℤ)) *
      shiftAutZPow σ (-((n + 1 - j : ℕ) : ℤ)) (dressingInvCoeff σ W j))

/-- Explicit formal inverse $W^{-1}$ of a dressing operator $W$ over an arbitrary commutative
ring $R$. -/
noncomputable def dressingInv (W : PseudoDiffOp R σ) : PseudoDiffOp R σ :=
  ⟨fun k ↦ if k ≤ 0 then dressingInvCoeff σ W (-k).toNat else 0,
    ⟨0, fun k hk ↦ by simp [not_le.mpr hk]⟩⟩

theorem dressingInv_def (W : PseudoDiffOp R σ) :
    (dressingInv σ W).coeff = fun k ↦ if k ≤ 0 then dressingInvCoeff σ W (-k).toNat else 0 := rfl

theorem isDressingOp_dressingInv (W : PseudoDiffOp R σ) :
    IsDressingOp σ (dressingInv σ W) := by
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [dressingInv_def]; dsimp only; exact ite_eq_right (fun h ↦ absurd h (not_le.mpr hk))
  · rw [dressingInv_def]; simp [dressingInvCoeff_zero]

/-- Right inverse identity $W \circ W^{-1} = 1$ for every dressing operator over any
commutative ring $R$. -/
theorem mul_dressingInv {W : PseudoDiffOp R σ} (hW : IsDressingOp σ W) :
    W * dressingInv σ W = 1 := by
  have hWinv := isDressingOp_dressingInv σ W
  ext k
  rw [coeff_mul_eq_sum_Icc W (dressingInv σ W) k 0 0 hW.1 hWinv.1, coeff_one]
  rcases lt_trichotomy k 0 with hk0 | rfl | hkpos
  · rw [ite_eq_right (fun h ↦ absurd h (by omega))]
    obtain ⟨n, hn⟩ : ∃ n : ℕ, k = -((n + 1 : ℕ) : ℤ) := ⟨Int.toNat (-k) - 1, by omega⟩
    subst hn
    have hmem0 : (0 : ℤ) ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ) - 0) 0 :=
      Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    rw [← Finset.add_sum_erase _ _ hmem0]
    have h0term :
        W.coeff 0 * shiftAutZPow σ 0 ((dressingInv σ W).coeff (-((n + 1 : ℕ) : ℤ) - 0)) =
          dressingInvCoeff σ W (n + 1) := by
      rw [hW.2, one_mul, shiftAutZPow_zero, RingEquiv.refl_apply, sub_zero, dressingInv_def]
      dsimp only
      simp
    have hrest :
        ∑ i ∈ (Finset.Icc (-((n + 1 : ℕ) : ℤ) - 0) 0).erase 0,
          W.coeff i * shiftAutZPow σ i ((dressingInv σ W).coeff (-((n + 1 : ℕ) : ℤ) - i)) =
        ∑ j ∈ Finset.range (n + 1),
          W.coeff (-((n + 1 - j : ℕ) : ℤ)) *
            shiftAutZPow σ (-((n + 1 - j : ℕ) : ℤ)) (dressingInvCoeff σ W j) := by
      refine Finset.sum_nbij (fun i ↦ Int.toNat ((n + 1 : ℤ) + i)) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_erase, Finset.mem_Icc] at hi
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_Icc] at hi₁ hi₂
        dsimp only at heq
        omega
      · intro j hj
        rw [Finset.mem_coe, Finset.mem_range] at hj
        refine ⟨(j : ℤ) - (n + 1 : ℤ), ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_Icc]
          exact ⟨by omega, by omega, by omega⟩
        · dsimp only; omega
      · intro i hi
        simp only [Finset.mem_erase, Finset.mem_Icc] at hi
        have hksub : (-((n + 1 : ℕ) : ℤ)) - i = -((Int.toNat ((n + 1 : ℤ) + i) : ℕ) : ℤ) := by
          omega
        have hik : i = -((n + 1 - Int.toNat ((n + 1 : ℤ) + i) : ℕ) : ℤ) := by omega
        have hle : (-((Int.toNat ((n + 1 : ℤ) + i) : ℕ) : ℤ)) ≤ 0 := by omega
        have hto : (-(-((Int.toNat ((n + 1 : ℤ) + i) : ℕ) : ℤ))).toNat =
            Int.toNat ((n + 1 : ℤ) + i) := by omega
        rw [hksub, dressingInv_def]
        dsimp only
        simp only [hle, ↓reduceIte, hto]
        rw [← hik]
    rw [h0term, hrest, add_eq_zero_iff_eq_neg, dressingInvCoeff_succ]
  · have hIcc : Finset.Icc (0 - (0 : ℤ)) 0 = {0} := by decide
    rw [hIcc, Finset.sum_singleton, sub_zero, hW.2, hWinv.2, map_one, mul_one]; simp
  · rw [ite_eq_right (fun h ↦ absurd h (by omega))]
    exact Finset.sum_eq_zero fun i hi ↦ by simp only [Finset.mem_Icc] at hi; omega

/-- Left inverse identity $W^{-1} \circ W = 1$ for every dressing operator over any
commutative ring $R$. -/
theorem dressingInv_mul {W : PseudoDiffOp R σ} (hW : IsDressingOp σ W) :
    dressingInv σ W * W = 1 := by
  let W₁ := dressingInv σ W
  let W₂ := dressingInv σ W₁
  have h1 : W * W₁ = 1 := mul_dressingInv σ hW
  have h2 : W₁ * W₂ = 1 := mul_dressingInv σ (isDressingOp_dressingInv σ W)
  calc
    W₁ * W = W₁ * W * (W₁ * W₂) := by rw [h2, mul_one]
    _ = W₁ * (W * W₁) * W₂ := by simp only [mul_assoc]
    _ = W₁ * W₂ := by rw [h1, mul_one]
    _ = 1 := h2

/-- Involution property $(W^{-1})^{-1} = W$ for dressing operators. -/
theorem dressingInv_dressingInv {W : PseudoDiffOp R σ} (hW : IsDressingOp σ W) :
    dressingInv σ (dressingInv σ W) = W := by
  have h1 : dressingInv σ W * dressingInv σ (dressingInv σ W) = 1 :=
    mul_dressingInv σ (isDressingOp_dressingInv σ W)
  calc
    dressingInv σ (dressingInv σ W)
      = (W * dressingInv σ W) * dressingInv σ (dressingInv σ W) := by
          rw [mul_dressingInv σ hW, one_mul]
    _ = W := by rw [mul_assoc, h1, mul_one]

/-- Uniqueness of the right inverse of a dressing operator. -/
theorem eq_dressingInv_of_mul_eq_one {W V : PseudoDiffOp R σ} (hW : IsDressingOp σ W)
    (hWV : W * V = 1) : V = dressingInv σ W := by
  calc
    V = (dressingInv σ W * W) * V := by rw [dressingInv_mul σ hW, one_mul]
    _ = dressingInv σ W := by rw [mul_assoc, hWV, mul_one]

@[simp]
theorem dressingInv_one : dressingInv σ (1 : PseudoDiffOp R σ) = 1 :=
  (eq_dressingInv_of_mul_eq_one σ (isDressingOp_one σ) (mul_one 1)).symm

/-- Derivative of the inverse dressing operator:
$d(W^{-1}) = -W^{-1} \circ d(W) \circ W^{-1}$. -/
theorem opDeriv_dressingInv {d : Derivation ℤ R R} (hdσ : ∀ a : R, d (σ a) = σ (d a))
    {W : PseudoDiffOp R σ} (hW : IsDressingOp σ W) :
    opDeriv σ d (dressingInv σ W) = -dressingInv σ W * opDeriv σ d W * dressingInv σ W := by
  have hzero : opDeriv σ d W * dressingInv σ W + W * opDeriv σ d (dressingInv σ W) = 0 := by
    rw [← opDeriv_mul σ hdσ, mul_dressingInv σ hW, opDeriv_one]
  have hmul : W * opDeriv σ d (dressingInv σ W) = -(opDeriv σ d W * dressingInv σ W) :=
    eq_neg_of_add_eq_zero_right hzero
  calc
    opDeriv σ d (dressingInv σ W)
      = (dressingInv σ W * W) * opDeriv σ d (dressingInv σ W) := by
          rw [dressingInv_mul σ hW, one_mul]
    _ = dressingInv σ W * (W * opDeriv σ d (dressingInv σ W)) := mul_assoc _ _ _
    _ = dressingInv σ W * -(opDeriv σ d W * dressingInv σ W) := by rw [hmul]
    _ = -dressingInv σ W * opDeriv σ d W * dressingInv σ W := by noncomm_ring

/-- Lax operator generated by dressing $\Delta$: $L = W \circ \Delta \circ W^{-1}$. -/
noncomputable def dressingLax (W : PseudoDiffOp R σ) : PseudoDiffOp R σ :=
  W * delta * dressingInv σ W

theorem dressingLax_def (W : PseudoDiffOp R σ) :
    dressingLax σ W = W * delta * dressingInv σ W := rfl

@[simp]
theorem dressingLax_one : dressingLax σ (1 : PseudoDiffOp R σ) = delta := by
  rw [dressingLax_def, dressingInv_one, one_mul, mul_one]

/-- Powers of the dressing Lax operator: $(W \circ \Delta \circ W^{-1})^l = W \circ \Delta^l \circ
W^{-1}$. -/
theorem dressingLax_pow {W : PseudoDiffOp R σ} (hW : IsDressingOp σ W) (l : ℕ) :
    (dressingLax σ W) ^ l = W * delta ^ l * dressingInv σ W := by
  induction l with
  | zero => simp [mul_dressingInv σ hW]
  | succ l ih =>
    rw [pow_succ, ih, dressingLax_def, pow_succ]
    calc
      (W * delta ^ l * dressingInv σ W) * (W * delta * dressingInv σ W)
        = W * delta ^ l * (dressingInv σ W * W) * delta * dressingInv σ W := by
            simp only [mul_assoc]
      _ = W * (delta ^ l * delta) * dressingInv σ W := by
            rw [dressingInv_mul σ hW, mul_one]; simp only [mul_assoc]

private lemma dressing_mul_delta_bounds {W : PseudoDiffOp R σ} (hW : IsDressingOp σ W) :
    (∀ i > (1 : ℤ), (W * delta).coeff i = 0) ∧ (W * delta).coeff 1 = 1 ∧
      (W * delta).coeff 0 = W.coeff (-1) - 1 := by
  have hd : ∀ j > (1 : ℤ), (delta (σ := σ)).coeff j = 0 := fun j hj ↦ by
    rw [coeff_delta]; simp [show j ≠ 1 by omega, show j ≠ 0 by omega]
  refine ⟨fun i hi ↦ ?_, ?_, ?_⟩
  · rw [coeff_mul_eq_sum_Icc W delta i 0 1 hW.1 hd]
    exact Finset.sum_eq_zero fun j hj ↦ by simp only [Finset.mem_Icc] at hj; omega
  · rw [coeff_mul_eq_sum_Icc W delta 1 0 1 hW.1 hd]
    have hIcc : Finset.Icc ((1 : ℤ) - 1) 0 = {0} := by decide
    rw [hIcc, Finset.sum_singleton, sub_zero, hW.2, coeff_delta]; simp
  · rw [coeff_mul_eq_sum_Icc W delta 0 0 1 hW.1 hd]
    have hIcc : Finset.Icc ((0 : ℤ) - 1) 0 = {-1, 0} := by decide
    rw [hIcc, Finset.sum_pair (by decide), coeff_delta, coeff_delta, hW.2]
    simp [sub_eq_add_neg, add_comm]

/-- The dressing Lax operator $W \circ \Delta \circ W^{-1}$ is always a monic first-order Lax
operator. -/
theorem isMonicFirstOrderLaxOp_dressingLax {W : PseudoDiffOp R σ} (hW : IsDressingOp σ W) :
    IsMonicFirstOrderLaxOp σ (dressingLax σ W) := by
  have hWinv := isDressingOp_dressingInv σ W
  obtain ⟨hWdelta, hWdelta1, _⟩ := dressing_mul_delta_bounds σ hW
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [dressingLax_def, coeff_mul_eq_sum_Icc (W * delta) (dressingInv σ W) k 1 0 hWdelta hWinv.1]
    exact Finset.sum_eq_zero fun i hi ↦ by simp only [Finset.mem_Icc] at hi; omega
  · rw [dressingLax_def, coeff_mul_eq_sum_Icc (W * delta) (dressingInv σ W) 1 1 0 hWdelta hWinv.1]
    have hIcc : Finset.Icc ((1 : ℤ) - 0) 1 = {1} := by decide
    rw [hIcc, Finset.sum_singleton, sub_self, hWdelta1, hWinv.2, map_one, mul_one]

/-- Exact nonnegative part of $W \circ \Delta \circ W^{-1}$:
$(W \circ \Delta \circ W^{-1})_+ = \Delta - \Delta(W_{-1})$. -/
theorem posPart_dressingLax {W : PseudoDiffOp R σ} (hW : IsDressingOp σ W) :
    (dressingLax σ W).posPart = delta - ofCoeff (fwdDiff σ (W.coeff (-1))) := by
  have hWinv := isDressingOp_dressingInv σ W
  have hmonic := isMonicFirstOrderLaxOp_dressingLax σ hW
  obtain ⟨hWdelta, hWdelta1, hWdelta0⟩ := dressing_mul_delta_bounds σ hW
  have hWinv_neg1 : (dressingInv σ W).coeff (-1) = -W.coeff (-1) := by
    rw [dressingInv_def]
    dsimp only
    simp [show (-1 : ℤ) ≤ 0 by omega, dressingInvCoeff_succ, dressingInvCoeff_zero]
  have hL0 : (dressingLax σ W).coeff 0 = -1 - fwdDiff σ (W.coeff (-1)) := by
    rw [dressingLax_def, coeff_mul_eq_sum_Icc (W * delta) (dressingInv σ W) 0 1 0 hWdelta hWinv.1]
    have hIcc : Finset.Icc ((0 : ℤ) - 0) 1 = {0, 1} := by decide
    rw [hIcc, Finset.sum_pair (by decide), sub_zero, zero_sub, hWdelta0, hWdelta1, hWinv.2,
      hWinv_neg1, shiftAutZPow_zero, shiftAutZPow_one, RingEquiv.refl_apply, one_mul, mul_one,
      map_neg, fwdDiff_def]
    ring
  rw [(isMonicFirstOrderLaxOp_iff_posPart σ (dressingLax σ W)).mp hmonic, hL0,
    show -1 - fwdDiff σ (W.coeff (-1)) + 1 = -fwdDiff σ (W.coeff (-1)) by ring,
    RingHom.map_neg, ← sub_eq_add_neg]

/-- `dressingLax σ W` satisfies the strict condition `IsFirstOrderLaxOp` ($L_+ = \Delta$) if and
only if $W_{-1}$ is $\sigma$-constant ($\Delta(W_{-1}) = 0$). -/
theorem isFirstOrderLaxOp_dressingLax_iff {W : PseudoDiffOp R σ} (hW : IsDressingOp σ W) :
    IsFirstOrderLaxOp σ (dressingLax σ W) ↔ fwdDiff σ (W.coeff (-1)) = 0 := by
  rw [isFirstOrderLaxOp_iff_posPart_eq_delta, posPart_dressingLax σ hW, sub_eq_self]
  exact ⟨fun h ↦ by simpa using congrArg (fun P : PseudoDiffOp R σ ↦ P.coeff 0) h,
    fun h ↦ by rw [h, map_zero]⟩

/-- The Sato equation for a dressing operator $W$:
$d(W) = -((W \circ \Delta \circ W^{-1})^l)_- \circ W$. -/
def IsSatoEq (d : Derivation ℤ R R) (W : PseudoDiffOp R σ) (l : ℕ) : Prop :=
  opDeriv σ d W = -(dressingLax σ W ^ l).negPart * W

theorem isSatoEq_def (d : Derivation ℤ R R) (W : PseudoDiffOp R σ) (l : ℕ) :
    IsSatoEq σ d W l = (opDeriv σ d W = -(dressingLax σ W ^ l).negPart * W) := rfl

private lemma opDeriv_dressingLax_eq_commutator {d : Derivation ℤ R R}
    (hdσ : ∀ a : R, d (σ a) = σ (d a)) {W : PseudoDiffOp R σ} (hW : IsDressingOp σ W) :
    opDeriv σ d (dressingLax σ W) =
      (opDeriv σ d W * dressingInv σ W) * dressingLax σ W -
        dressingLax σ W * (opDeriv σ d W * dressingInv σ W) := by
  rw [dressingLax_def, opDeriv_mul σ hdσ, opDeriv_mul σ hdσ, opDeriv_delta, mul_zero, add_zero,
    opDeriv_dressingInv σ hdσ hW]
  have h1 : opDeriv σ d W * delta * dressingInv σ W =
      opDeriv σ d W * (dressingInv σ W * W) * delta * dressingInv σ W := by
    rw [dressingInv_mul σ hW, mul_one]
  rw [h1]; noncomm_ring

/-- **Sato $\implies$ Lax**: if $W$ satisfies the Sato equation $d(W) = -(L^l)_- \circ W$, then
$L = W \circ \Delta \circ W^{-1}$ satisfies the dKP Lax equation $d(L) = [(L^l)_+, L]$. -/
theorem isDKPLaxFlow_of_isSatoEq {d : Derivation ℤ R R} (hdσ : ∀ a : R, d (σ a) = σ (d a))
    {W : PseudoDiffOp R σ} (hW : IsDressingOp σ W) {l : ℕ}
    (hsato : IsSatoEq σ d W l) :
    IsDKPLaxFlow σ d (dressingLax σ W) l := by
  have hW' : opDeriv σ d W * dressingInv σ W = -(dressingLax σ W ^ l).negPart := by
    rw [hsato, mul_assoc, mul_dressingInv σ hW, mul_one]
  rw [isDKPLaxFlow_def, opDeriv_dressingLax_eq_commutator σ hdσ hW, hW',
    laxPosPart_commutator_eq_neg_negPart_commutator]
  noncomm_ring

/-- Characterization of the dKP Lax equation for $L = W \circ \Delta \circ W^{-1}$ as a
commutator condition on $d(W) \circ W^{-1} + (L^l)_-$. -/
theorem isDKPLaxFlow_dressingLax_iff_comm {d : Derivation ℤ R R}
    (hdσ : ∀ a : R, d (σ a) = σ (d a)) {W : PseudoDiffOp R σ} (hW : IsDressingOp σ W)
    (l : ℕ) :
    IsDKPLaxFlow σ d (dressingLax σ W) l ↔
      (opDeriv σ d W * dressingInv σ W + (dressingLax σ W ^ l).negPart) * dressingLax σ W =
        dressingLax σ W * (opDeriv σ d W * dressingInv σ W + (dressingLax σ W ^ l).negPart) := by
  rw [isDKPLaxFlow_def, opDeriv_dressingLax_eq_commutator σ hdσ hW,
    laxPosPart_commutator_eq_neg_negPart_commutator]
  constructor
  · intro h; apply sub_eq_zero.mp
    calc
      (opDeriv σ d W * dressingInv σ W + (dressingLax σ W ^ l).negPart) * dressingLax σ W -
          dressingLax σ W * (opDeriv σ d W * dressingInv σ W + (dressingLax σ W ^ l).negPart)
        = (opDeriv σ d W * dressingInv σ W * dressingLax σ W -
            dressingLax σ W * (opDeriv σ d W * dressingInv σ W)) +
            ((dressingLax σ W ^ l).negPart * dressingLax σ W -
              dressingLax σ W * (dressingLax σ W ^ l).negPart) := by noncomm_ring
      _ = 0 := by rw [h, neg_add_cancel]
  · intro h; apply eq_neg_of_add_eq_zero_left
    calc
      (opDeriv σ d W * dressingInv σ W * dressingLax σ W -
          dressingLax σ W * (opDeriv σ d W * dressingInv σ W)) +
          ((dressingLax σ W ^ l).negPart * dressingLax σ W -
            dressingLax σ W * (dressingLax σ W ^ l).negPart)
        = (opDeriv σ d W * dressingInv σ W + (dressingLax σ W ^ l).negPart) * dressingLax σ W -
            dressingLax σ W *
              (opDeriv σ d W * dressingInv σ W + (dressingLax σ W ^ l).negPart) := by noncomm_ring
      _ = 0 := sub_eq_zero.mpr h

/-- Exact Sato equivalence modulo $\sigma$-constant gauge freedom: for $L = W \circ \Delta \circ
W^{-1}$, the Lax flow $d(L) = [(L^l)_+, L]$ holds if and only if every coefficient of
$C = W^{-1} \circ (d(W) + (L^l)_- \circ W)$ is $\sigma$-invariant ($\sigma(C_k) = C_k$). -/
theorem isDKPLaxFlow_dressingLax_iff_const_shift {d : Derivation ℤ R R}
    (hdσ : ∀ a : R, d (σ a) = σ (d a)) {W : PseudoDiffOp R σ} (hW : IsDressingOp σ W)
    (l : ℕ) :
    IsDKPLaxFlow σ d (dressingLax σ W) l ↔
      ∀ k : ℤ,
        σ ((dressingInv σ W *
          (opDeriv σ d W + (dressingLax σ W ^ l).negPart * W)).coeff k) =
        (dressingInv σ W *
          (opDeriv σ d W + (dressingLax σ W ^ l).negPart * W)).coeff k := by
  let C : PseudoDiffOp R σ :=
    dressingInv σ W * (opDeriv σ d W + (dressingLax σ W ^ l).negPart * W)
  have hM :
      opDeriv σ d W * dressingInv σ W + (dressingLax σ W ^ l).negPart =
        W * C * dressingInv σ W := by
    calc
      opDeriv σ d W * dressingInv σ W + (dressingLax σ W ^ l).negPart
        = (opDeriv σ d W + (dressingLax σ W ^ l).negPart * W) * dressingInv σ W := by
            rw [add_mul, mul_assoc, mul_dressingInv σ hW, mul_one]
      _ = (W * dressingInv σ W) * (opDeriv σ d W + (dressingLax σ W ^ l).negPart * W) *
            dressingInv σ W := by rw [mul_dressingInv σ hW, one_mul]
      _ = W * C * dressingInv σ W := by simp only [C, mul_assoc]
  have hcomm_iff :
      (W * C * dressingInv σ W) * dressingLax σ W =
        dressingLax σ W * (W * C * dressingInv σ W) ↔ C * delta = delta * C := by
    have hL : (W * C * dressingInv σ W) * dressingLax σ W = W * (C * delta) * dressingInv σ W := by
      rw [dressingLax_def]
      calc
        (W * C * dressingInv σ W) * (W * delta * dressingInv σ W)
          = W * C * (dressingInv σ W * W) * delta * dressingInv σ W := by simp only [mul_assoc]
        _ = W * (C * delta) * dressingInv σ W := by
              rw [dressingInv_mul σ hW, mul_one]; simp only [mul_assoc]
    have hR : dressingLax σ W * (W * C * dressingInv σ W) = W * (delta * C) * dressingInv σ W := by
      rw [dressingLax_def]
      calc
        (W * delta * dressingInv σ W) * (W * C * dressingInv σ W)
          = W * delta * (dressingInv σ W * W) * C * dressingInv σ W := by simp only [mul_assoc]
        _ = W * (delta * C) * dressingInv σ W := by
              rw [dressingInv_mul σ hW, mul_one]; simp only [mul_assoc]
    rw [hL, hR]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    calc
      C * delta = (dressingInv σ W * W) * (C * delta) * (dressingInv σ W * W) := by
          rw [dressingInv_mul σ hW, one_mul, mul_one]
      _ = dressingInv σ W * (W * (C * delta) * dressingInv σ W) * W := by simp only [mul_assoc]
      _ = dressingInv σ W * (W * (delta * C) * dressingInv σ W) * W := by rw [h]
      _ = (dressingInv σ W * W) * (delta * C) * (dressingInv σ W * W) := by simp only [mul_assoc]
      _ = delta * C := by rw [dressingInv_mul σ hW, one_mul, mul_one]
  have hdelta_iff : C * delta = delta * C ↔ ∀ k : ℤ, σ (C.coeff k) = C.coeff k := by
    have hshift : C * delta = delta * C ↔ C * shift = shift * C := by
      rw [delta_def, mul_sub, mul_one, sub_mul, one_mul]
      exact ⟨sub_left_inj.mp, fun h ↦ by rw [h]⟩
    rw [hshift]
    refine ⟨fun h k ↦ ?_, fun h ↦ ?_⟩
    · have hc := congrArg (fun P : PseudoDiffOp R σ ↦ P.coeff (k + 1)) h
      rw [shift_def, coeff_mul_shiftZPow, coeff_shiftZPow_mul, shiftAutZPow_one,
        add_sub_cancel_right] at hc
      exact hc.symm
    · ext k; rw [shift_def, coeff_mul_shiftZPow, coeff_shiftZPow_mul, shiftAutZPow_one]
      exact (h (k - 1)).symm
  rw [isDKPLaxFlow_dressingLax_iff_comm σ hdσ hW l, hM, hcomm_iff, hdelta_iff]

end DressingAndSato

end PseudoDiffOp

end Papers.arxiv_1404_3044
