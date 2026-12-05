module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Maohua Li, Jingsong He, "The wronskian solution of the constrained discrete KP hierarchy",
arXiv:1404.3044 (v1), https://arxiv.org/abs/1404.3044 (DOI: 10.1016/j.cnsns.2015.10.021).
Original paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_1404_3044.PseudoDiffActions
public import Papers.arxiv_1404_3044.Wronskian

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Channel Gauge Transformation Operators and Determinant Representations

This module constructs the multi-channel difference gauge transformation operator $T_m$ and its
exact pseudo-difference inverse $T_m^{-1}$ over a difference field $(K, \sigma)$, establishing
Theorem 2.1 of Li–He (`arXiv:1404.3044v1`):

1. **First-order difference Darboux operator**: for a nonzero generating element $\phi \in K$,
   $$T_d(\phi) = \sigma(\phi) \circ \Delta \circ \phi^{-1}
     = \Delta - \frac{\Delta \phi}{\phi}$$
   whose action on $h \in K$ agrees identically with
   `gaugeEval σ ![φ] h = W_2^\Delta(\phi, h) / \phi`,
   and whose ring inverse in `PseudoDiffOp K σ` is
   $$T_d(\phi)^{-1} = \phi \circ \Delta^{-1} \circ \sigma(\phi)^{-1}.$$
2. **Multi-channel iteration**: starting from $q_1, \dots, q_m \in K$ with nonzero Wronskian
   $W_m^\Delta(q_1, \dots, q_m) \neq 0$, the successive gauge-transformed eigenfunctions
   $q_j^{[k]} = T_k(q_j)$ (with $q_k^{[k-1]} \neq 0$) define the $m$-step composite operator
   $$T_m = T_d(q_m^{[m-1]}) \circ \dots \circ T_d(q_1^{[0]}).$$
3. **Determinant representation of $T_m$**: `gaugeOp_eq_wronskianDetOp` proves that the
   pure-difference operator $T_m$ equals the cofactor-weighted column expansion of the
   $(m + 1) \times (m + 1)$ determinant
   $$T_m = \frac{1}{W_m^\Delta(q_1, \dots, q_m)} \sum_{r=0}^m (-1)^{m+r} M_r \circ \Delta^r,$$
   where $M_r$ is the $m \times m$ minor obtained by deleting row $r$ from the
   $(m + 1) \times m$ matrix $(\Delta^i q_j)_{0 \le i \le m,\, 1 \le j \le m}$, and its left
   action satisfies $T_m(h) = W_{m+1}^\Delta(q_1, \dots, q_m, h) / W_m^\Delta(q_1, \dots, q_m)$.
4. **Determinant representation of $T_m^{-1}$**: `gaugeOpInv_eq_sum` proves that for $m \ge 1$,
   $$T_m^{-1} = \sum_{i=1}^m q_i \circ \Delta^{-1} \circ b_i, \qquad
   b_i = (-1)^{m+i} \sigma\left(
     \frac{W_{m-1}^\Delta(q_1, \dots, \widehat{q_i}, \dots, q_m)}{W_m^\Delta(q_1, \dots, q_m)}
   \right),$$
   and verifies the exact two-sided operator inverse identities
   $T_m \circ T_m^{-1} = 1$ and $T_m^{-1} \circ T_m = 1$ in `PseudoDiffOp K σ`.
5. **Negative-part conjugation formula**: `negPart_gaugeOp_mul_delta_pow_mul_gaugeOpInv`
   establishes the exact pairing
   $$(T_m \circ \Delta^k \circ T_m^{-1})_- =
     \sum_{i=1}^m T_m(\Delta^k q_i) \circ \Delta^{-1} \circ b_i.$$

## Main declarations

* `Papers.«arxiv-1404.3044».PseudoDiffOp.darbouxOp`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.darbouxInv`: first-order Darboux gauge operator
  $T_d(\phi)$ and its two-sided inverse $\phi \circ \Delta^{-1} \circ \sigma(\phi)^{-1}$.
* `Papers.«arxiv-1404.3044».PseudoDiffOp.gaugeOp`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.gaugeOpInv`: the $m$-step gauge transformation operator
  $T_m$ and its pseudo-difference inverse $T_m^{-1}$.
* `Papers.«arxiv-1404.3044».PseudoDiffOp.gaugeOp_mul_gaugeOpInv`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.gaugeOpInv_mul_gaugeOp`: exact inverse laws in
  `PseudoDiffOp K σ`.
* `Papers.«arxiv-1404.3044».PseudoDiffOp.eval_gaugeOp`: action identity
  `(gaugeOp σ q).eval h = gaugeEval σ q h = W_{m+1}^\Delta(q, h) / W_m^\Delta(q)`.
* `Papers.«arxiv-1404.3044».PseudoDiffOp.gaugeOp_eq_wronskianDetOp`: determinant expansion of
  $T_m$ (Theorem 2.1, part 1).
* `Papers.«arxiv-1404.3044».PseudoDiffOp.gaugeMinorCoeff`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.gaugeOpInv_eq_sum`: determinant representation of
  $T_m^{-1} = \sum_{i=1}^m q_i \circ \Delta^{-1} \circ b_i$ (Theorem 2.1, part 2, repairing the
  symbol typo $\phi_i \mapsto q_i$ in eq. (2.21)).
* `Papers.«arxiv-1404.3044».PseudoDiffOp.negPart_gaugeOp_mul_delta_pow_mul_gaugeOpInv`:
  negative-part formula for $T_m \circ \Delta^k \circ T_m^{-1}$ used in eq. (3.7).

## Source correspondence

* Section 2 (Theorem 2.1, eqs. (2.20)–(2.22)) of
  `wronskian_solution_cdkpv25.tex` (`arXiv:1404.3044v1`).

## Formalization notes

In Theorem 2.1, equation (2.21) prints $T_m^{-1} = \sum_{i=1}^m \phi_i \circ \Delta^{-1} b_i$
with an undefined symbol $\phi_i$ in place of $q_i$ (as confirmed by the preceding determinant
formula (2.21) whose first column entries are $q_i \circ \Delta^{-1}$).
-/

@[expose] public section

namespace Papers.arxiv_1404_3044

open Finset Matrix

namespace PseudoDiffOp

section GaugeOperators

variable {K : Type*} [Field K] (σ : K ≃+* K)

/-- First-order discrete Darboux gauge operator
$T_d(\phi) = \sigma(\phi) \circ \Delta \circ \phi^{-1} = \Delta - (\Delta \phi / \phi)$. -/
noncomputable def darbouxOp (φ : K) : PseudoDiffOp K σ :=
  ofCoeff (σ φ) * delta * ofCoeff φ⁻¹

theorem darbouxOp_def (φ : K) :
    darbouxOp σ φ = ofCoeff (σ φ) * delta * ofCoeff φ⁻¹ := rfl

/-- First-order discrete inverse Darboux operator
$T_d(\phi)^{-1} = \phi \circ \Delta^{-1} \circ \sigma(\phi)^{-1}$. -/
noncomputable def darbouxInv (φ : K) : PseudoDiffOp K σ :=
  ofCoeff φ * deltaInv * ofCoeff (σ φ)⁻¹

theorem darbouxInv_def (φ : K) :
    darbouxInv σ φ = ofCoeff φ * deltaInv * ofCoeff (σ φ)⁻¹ := rfl

theorem isPureDiff_darbouxOp (φ : K) : (darbouxOp σ φ).IsPureDiff :=
  isPureDiff_mul (isPureDiff_mul (isPureDiff_ofCoeff _) isPureDiff_delta) (isPureDiff_ofCoeff _)

theorem isPureNeg_darbouxInv (φ : K) : (darbouxInv σ φ).IsPureNeg :=
  isPureNeg_mul_ofCoeff _ (isPureNeg_ofCoeff_mul _ isPureNeg_deltaInv)

/-- Monic form $T_d(\phi) = \Delta - (\Delta \phi / \phi)$ whenever $\phi \neq 0$. -/
theorem darbouxOp_eq_delta_sub {φ : K} (hφ : φ ≠ 0) :
    darbouxOp σ φ = delta - ofCoeff (fwdDiff σ φ / φ) := by
  rw [darbouxOp_def, mul_assoc]
  have hod : (delta (σ := σ)) * ofCoeff φ⁻¹ =
      ofCoeff (σ φ⁻¹) * delta + ofCoeff (fwdDiff σ φ⁻¹) :=
    delta_mul_ofCoeff φ⁻¹
  rw [hod, mul_add, ← mul_assoc, ← RingHom.map_mul, ← map_mul, mul_inv_cancel₀ hφ, map_one,
    RingHom.map_one, one_mul, ← RingHom.map_mul]
  have hfd : σ φ * fwdDiff σ φ⁻¹ = -(fwdDiff σ φ / φ) := by
    rw [fwdDiff_def, fwdDiff_def, map_inv₀]
    have hsq : σ φ ≠ 0 := fun hz ↦ hφ (σ.injective (by simpa using hz))
    field_simp [hφ, hsq]
    ring
  rw [hfd, map_neg]
  abel

/-- Left inverse identity $T_d(\phi) \circ T_d(\phi)^{-1} = 1$ for $\phi \neq 0$. -/
theorem darbouxOp_mul_darbouxInv {φ : K} (hφ : φ ≠ 0) :
    darbouxOp σ φ * darbouxInv σ φ = 1 := by
  have hsq : σ φ ≠ 0 := fun hz ↦ hφ (σ.injective (by simpa using hz))
  rw [darbouxOp_def, darbouxInv_def]
  calc
    ofCoeff (σ φ) * delta * ofCoeff φ⁻¹ * (ofCoeff φ * deltaInv * ofCoeff (σ φ)⁻¹)
      = ofCoeff (σ φ) * delta * (ofCoeff φ⁻¹ * ofCoeff φ) * deltaInv * ofCoeff (σ φ)⁻¹ := by
          simp only [mul_assoc]
    _ = ofCoeff (σ φ) * delta * deltaInv * ofCoeff (σ φ)⁻¹ := by
          rw [← RingHom.map_mul, inv_mul_cancel₀ hφ, RingHom.map_one, mul_one]
    _ = ofCoeff (σ φ) * (delta * deltaInv) * ofCoeff (σ φ)⁻¹ := by
          simp only [mul_assoc]
    _ = ofCoeff (σ φ) * ofCoeff (σ φ)⁻¹ := by rw [delta_mul_deltaInv, mul_one]
    _ = 1 := by rw [← RingHom.map_mul, mul_inv_cancel₀ hsq, RingHom.map_one]

/-- Right inverse identity $T_d(\phi)^{-1} \circ T_d(\phi) = 1$ for $\phi \neq 0$. -/
theorem darbouxInv_mul_darbouxOp {φ : K} (hφ : φ ≠ 0) :
    darbouxInv σ φ * darbouxOp σ φ = 1 := by
  have hsq : σ φ ≠ 0 := fun hz ↦ hφ (σ.injective (by simpa using hz))
  rw [darbouxOp_def, darbouxInv_def]
  calc
    ofCoeff φ * deltaInv * ofCoeff (σ φ)⁻¹ * (ofCoeff (σ φ) * delta * ofCoeff φ⁻¹)
      = ofCoeff φ * deltaInv * (ofCoeff (σ φ)⁻¹ * ofCoeff (σ φ)) * delta * ofCoeff φ⁻¹ := by
          simp only [mul_assoc]
    _ = ofCoeff φ * deltaInv * delta * ofCoeff φ⁻¹ := by
          rw [← RingHom.map_mul, inv_mul_cancel₀ hsq, RingHom.map_one, mul_one]
    _ = ofCoeff φ * (deltaInv * delta) * ofCoeff φ⁻¹ := by
          simp only [mul_assoc]
    _ = ofCoeff φ * ofCoeff φ⁻¹ := by rw [deltaInv_mul_delta, mul_one]
    _ = 1 := by rw [← RingHom.map_mul, mul_inv_cancel₀ hφ, RingHom.map_one]

/-- Action of $T_d(\phi)$ on $h \in K$ coincides with `gaugeEval σ ![φ] h`. -/
theorem eval_darbouxOp {φ : K} (hφ : φ ≠ 0) (h : K) :
    (darbouxOp σ φ).eval h = gaugeEval σ ![φ] h := by
  rw [darbouxOp_eq_delta_sub σ hφ, eval_sub, eval_delta, eval_ofCoeff,
    gaugeEval_one_eq_shift σ φ h hφ, fwdDiff_def, fwdDiff_def]
  field_simp [hφ]
  ring

/-- Multi-channel gauge transformation operator $T_m$ associated with $q : \mathrm{Fin}\, m \to K$,
defined recursively by peeling off the last vector $q_{m-1}$:
$$T_{m+1}[q_1, \dots, q_m, q_{m+1}]
  = T_d(T_m[q_1, \dots, q_m](q_{m+1})) \circ T_m[q_1, \dots, q_m].$$ -/
noncomputable def gaugeOp : {m : ℕ} → (Fin m → K) → PseudoDiffOp K σ
  | 0, _ => 1
  | m + 1, q =>
    let qInit : Fin m → K := fun j ↦ q j.castSucc
    let Tm := gaugeOp qInit
    darbouxOp σ (Tm.eval (q (Fin.last m))) * Tm

/-- Pseudo-difference inverse $T_m^{-1}$ matching the recursive factorization of $T_m$:
$T_{m+1}^{-1} = T_m^{-1} \circ T_d(T_m(q_{m+1}))^{-1}$. -/
noncomputable def gaugeOpInv : {m : ℕ} → (Fin m → K) → PseudoDiffOp K σ
  | 0, _ => 1
  | m + 1, q =>
    let qInit : Fin m → K := fun j ↦ q j.castSucc
    let Tm := gaugeOp σ qInit
    gaugeOpInv qInit * darbouxInv σ (Tm.eval (q (Fin.last m)))

theorem gaugeOp_zero (q : Fin 0 → K) : gaugeOp σ q = 1 := rfl
theorem gaugeOpInv_zero (q : Fin 0 → K) : gaugeOpInv σ q = 1 := rfl

theorem gaugeOp_succ {m : ℕ} (q : Fin (m + 1) → K) :
    gaugeOp σ q =
      darbouxOp σ ((gaugeOp σ (fun j : Fin m ↦ q j.castSucc)).eval (q (Fin.last m))) *
        gaugeOp σ (fun j : Fin m ↦ q j.castSucc) := rfl

theorem gaugeOpInv_succ {m : ℕ} (q : Fin (m + 1) → K) :
    gaugeOpInv σ q =
      gaugeOpInv σ (fun j : Fin m ↦ q j.castSucc) *
        darbouxInv σ ((gaugeOp σ (fun j : Fin m ↦ q j.castSucc)).eval (q (Fin.last m))) := rfl

theorem isPureDiff_gaugeOp {m : ℕ} (q : Fin m → K) : (gaugeOp σ q).IsPureDiff := by
  induction m with
  | zero => exact isPureDiff_one
  | succ m ih =>
    rw [gaugeOp_succ]
    exact isPureDiff_mul (isPureDiff_darbouxOp _ _) (ih _)

private lemma wronskian_init_ne_zero {m : ℕ} (q : Fin (m + 1) → K)
    (hq : wronskian σ q ≠ 0) :
    wronskian σ (fun j : Fin m ↦ q j.castSucc) ≠ 0 := by
  have hli := (wronskian_ne_zero_iff_linearIndependent σ q).mp hq
  have hliInit :
      LinearIndependent ((σ : K →+* K).eqLocusField (RingHom.id K))
        (fun j : Fin m ↦ q j.castSucc) :=
    hli.comp Fin.castSucc (Fin.castSucc_injective m)
  exact (wronskian_ne_zero_iff_linearIndependent σ (fun j : Fin m ↦ q j.castSucc)).mpr hliInit

private lemma gaugeEval_init_last_ne_zero {m : ℕ} (q : Fin (m + 1) → K)
    (hq : wronskian σ q ≠ 0) :
    gaugeEval σ (fun j : Fin m ↦ q j.castSucc) (q (Fin.last m)) ≠ 0 := by
  let qInit : Fin m → K := fun j ↦ q j.castSucc
  have hqInit : wronskian σ qInit ≠ 0 := wronskian_init_ne_zero σ q hq
  have heq_snoc : Fin.snoc qInit (q (Fin.last m)) = q := by
    ext j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp [qInit]
  rw [gaugeEval_def, heq_snoc]
  exact div_ne_zero hq hqInit

/-- Evaluation of `gaugeOp σ q` coincides with `gaugeEval σ q` whenever $W_m^\Delta(q) \neq 0$. -/
theorem eval_gaugeOp {m : ℕ} (q : Fin m → K) (hq : wronskian σ q ≠ 0) (h : K) :
    (gaugeOp σ q).eval h = gaugeEval σ q h := by
  induction m generalizing h with
  | zero => simp [gaugeOp_zero]
  | succ m ih =>
    let qInit : Fin m → K := fun j ↦ q j.castSucc
    have hqInit : wronskian σ qInit ≠ 0 := wronskian_init_ne_zero σ q hq
    have heq_snoc : q = Fin.snoc qInit (q (Fin.last m)) := by
      ext j; refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp [qInit]
    have hT_last : (gaugeOp σ qInit).eval (q (Fin.last m)) =
        gaugeEval σ qInit (q (Fin.last m)) := ih qInit hqInit (q (Fin.last m))
    have hnext_ge : gaugeEval σ qInit (q (Fin.last m)) ≠ 0 :=
      gaugeEval_init_last_ne_zero σ q hq
    rw [gaugeOp_succ, eval_mul (isPureDiff_darbouxOp _ _) (isPureDiff_gaugeOp σ qInit),
      hT_last, eval_darbouxOp σ hnext_ge, ih qInit hqInit h,
      ← gaugeEval_snoc σ qInit hqInit (q (Fin.last m)) h, ← heq_snoc]

/-- Every $q_j$ lies in the kernel of $T_m$: $T_m(q_j) = 0$. -/
theorem eval_gaugeOp_self {m : ℕ} (q : Fin m → K) (hq : wronskian σ q ≠ 0) (j : Fin m) :
    (gaugeOp σ q).eval (q j) = 0 := by
  rw [eval_gaugeOp σ q hq (q j), gaugeEval_self]

/-- Left inverse identity $T_m \circ T_m^{-1} = 1$ in `PseudoDiffOp K σ` whenever
$W_m^\Delta(q) \neq 0$. -/
theorem gaugeOp_mul_gaugeOpInv {m : ℕ} (q : Fin m → K) (hq : wronskian σ q ≠ 0) :
    gaugeOp σ q * gaugeOpInv σ q = 1 := by
  induction m with
  | zero => simp [gaugeOp_zero, gaugeOpInv_zero]
  | succ m ih =>
    let qInit : Fin m → K := fun j ↦ q j.castSucc
    have hqInit : wronskian σ qInit ≠ 0 := wronskian_init_ne_zero σ q hq
    have hnext_ge : (gaugeOp σ qInit).eval (q (Fin.last m)) ≠ 0 := by
      rw [eval_gaugeOp σ qInit hqInit]
      exact gaugeEval_init_last_ne_zero σ q hq
    rw [gaugeOp_succ, gaugeOpInv_succ]
    calc
      (darbouxOp σ ((gaugeOp σ qInit).eval (q (Fin.last m))) * gaugeOp σ qInit) *
          (gaugeOpInv σ qInit * darbouxInv σ ((gaugeOp σ qInit).eval (q (Fin.last m))))
        = darbouxOp σ ((gaugeOp σ qInit).eval (q (Fin.last m))) *
            (gaugeOp σ qInit * gaugeOpInv σ qInit) *
            darbouxInv σ ((gaugeOp σ qInit).eval (q (Fin.last m))) := by
            simp only [mul_assoc]
      _ = darbouxOp σ ((gaugeOp σ qInit).eval (q (Fin.last m))) *
            darbouxInv σ ((gaugeOp σ qInit).eval (q (Fin.last m))) := by
            rw [ih qInit hqInit, mul_one]
      _ = 1 := darbouxOp_mul_darbouxInv σ hnext_ge

/-- Right inverse identity $T_m^{-1} \circ T_m = 1$ in `PseudoDiffOp K σ` whenever
$W_m^\Delta(q) \neq 0$. -/
theorem gaugeOpInv_mul_gaugeOp {m : ℕ} (q : Fin m → K) (hq : wronskian σ q ≠ 0) :
    gaugeOpInv σ q * gaugeOp σ q = 1 := by
  induction m with
  | zero => simp [gaugeOp_zero, gaugeOpInv_zero]
  | succ m ih =>
    let qInit : Fin m → K := fun j ↦ q j.castSucc
    have hqInit : wronskian σ qInit ≠ 0 := wronskian_init_ne_zero σ q hq
    have hnext_ge : (gaugeOp σ qInit).eval (q (Fin.last m)) ≠ 0 := by
      rw [eval_gaugeOp σ qInit hqInit]
      exact gaugeEval_init_last_ne_zero σ q hq
    rw [gaugeOp_succ, gaugeOpInv_succ]
    calc
      (gaugeOpInv σ qInit * darbouxInv σ ((gaugeOp σ qInit).eval (q (Fin.last m)))) *
          (darbouxOp σ ((gaugeOp σ qInit).eval (q (Fin.last m))) * gaugeOp σ qInit)
        = gaugeOpInv σ qInit *
            (darbouxInv σ ((gaugeOp σ qInit).eval (q (Fin.last m))) *
              darbouxOp σ ((gaugeOp σ qInit).eval (q (Fin.last m)))) *
            gaugeOp σ qInit := by
            simp only [mul_assoc]
      _ = gaugeOpInv σ qInit * gaugeOp σ qInit := by
            rw [darbouxInv_mul_darbouxOp σ hnext_ge, mul_one]
      _ = 1 := ih qInit hqInit

/-! ### Determinant representation of $T_m$ (Theorem 2.1, eq. (2.20)) -/

/-- Upper bound on the shift order of `gaugeOp σ q`: all coefficients of $\Lambda^k$ for $k > m$
vanish. -/
theorem coeff_gaugeOp_eq_zero_of_gt {m : ℕ} (q : Fin m → K) {k : ℤ} (hk : (m : ℤ) < k) :
    (gaugeOp σ q).coeff k = 0 := by
  induction m generalizing k with
  | zero =>
    rw [gaugeOp_zero, coeff_one]
    exact ite_eq_right (by omega)
  | succ m ih =>
    rw [gaugeOp_succ, darbouxOp_def]
    let φ := (gaugeOp σ (fun j : Fin m ↦ q j.castSucc)).eval (q (Fin.last m))
    let T := gaugeOp σ (fun j : Fin m ↦ q j.castSucc)
    have hD : ∀ i > (1 : ℤ),
        (ofCoeff (σ := σ) (σ φ) * delta * ofCoeff φ⁻¹).coeff i = 0 := by
      intro i hi
      rw [coeff_mul_ofCoeff, coeff_ofCoeff_mul, coeff_delta]
      have h1 : i ≠ 1 := by omega
      have h0 : i ≠ 0 := by omega
      simp [h1, h0]
    rw [coeff_mul_eq_sum_Icc _ T k 1 (m : ℤ) hD (fun j hj ↦ ih _ hj)]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_Icc] at hi
    have hik : (1 : ℤ) < i := by omega
    rw [hD i hik, zero_mul]

/-- The determinant-expanded pure-difference operator
$$T_m^{\det} = \frac{1}{W_m^\Delta(q)} \sum_{r=0}^m (-1)^{m+r}
  \det\big(\Delta^i q_j\big)_{\substack{i \neq r \\ 0 \le i \le m,\; 0 \le j < m}} \cdot \Delta^r,$$
obtained by expanding the $(m+1) \times (m+1)$ determinant representation of $T_m$ along its last
column with all subdeterminants on the left. -/
noncomputable def wronskianDetOp {m : ℕ} (q : Fin m → K) : PseudoDiffOp K σ :=
  ∑ r : Fin (m + 1),
    ofCoeff (((-1 : K) ^ (m + r.val) *
      (Matrix.of fun (i : Fin m) (j : Fin m) ↦
        (fwdDiff σ)^[(r.succAbove i).val] (q j)).det) / wronskian σ q) *
      delta ^ r.val

theorem wronskianDetOp_def {m : ℕ} (q : Fin m → K) :
    wronskianDetOp σ q =
      ∑ r : Fin (m + 1),
        ofCoeff (((-1 : K) ^ (m + r.val) *
          (Matrix.of fun (i : Fin m) (j : Fin m) ↦
            (fwdDiff σ)^[(r.succAbove i).val] (q j)).det) / wronskian σ q) *
          delta ^ r.val := rfl

theorem isPureDiff_wronskianDetOp {m : ℕ} (q : Fin m → K) :
    (wronskianDetOp σ q).IsPureDiff := by
  unfold wronskianDetOp
  intro k hk
  rw [coeff_finset_sum]
  exact Finset.sum_eq_zero fun r _ ↦
    isPureDiff_mul (isPureDiff_ofCoeff _) (isPureDiff_pow isPureDiff_delta r.val) k hk

/-- Upper bound on the shift order of `wronskianDetOp σ q`: all coefficients of $\Lambda^k$ for
$k > m$ vanish. -/
theorem coeff_wronskianDetOp_eq_zero_of_gt {m : ℕ} (q : Fin m → K) {k : ℤ} (hk : (m : ℤ) < k) :
    (wronskianDetOp σ q).coeff k = 0 := by
  have hdelta_pow : ∀ r : ℕ, ∀ i > (r : ℤ), ((delta (σ := σ)) ^ r).coeff i = 0 := by
    intro r
    induction r with
    | zero => intro i hi; rw [pow_zero, coeff_one]; exact ite_eq_right (by omega)
    | succ r ihr =>
      intro i hi
      rw [pow_succ, coeff_mul_eq_sum_Icc _ delta i (r : ℤ) 1 ihr
        (fun j hj ↦ by simp [show j ≠ 1 by omega, show j ≠ 0 by omega])]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [Finset.mem_Icc] at hj
      rw [ihr j (by omega), zero_mul]
  unfold wronskianDetOp
  rw [coeff_finset_sum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [coeff_ofCoeff_mul, hdelta_pow r.val k (by omega), mul_zero]

/-- Evaluating `wronskianDetOp σ q` on any $h \in K$ gives
`gaugeEval σ q h = W_{m+1}(q, h) / W_m(q)`. -/
theorem eval_wronskianDetOp {m : ℕ} (q : Fin m → K) (h : K) :
    (wronskianDetOp σ q).eval h = gaugeEval σ q h := by
  rw [wronskianDetOp_def, eval_finset_sum]
  simp_rw [eval_ofCoeff_mul, eval_delta_pow, div_eq_mul_inv, mul_right_comm _ (wronskian σ q)⁻¹]
  rw [gaugeEval_def, div_eq_mul_inv, ← Finset.sum_mul]
  congr 1
  rw [wronskian_def, ← Matrix.det_transpose,
    Matrix.det_succ_row (wronskianMatrix σ (Fin.snoc q h))ᵀ (Fin.last m)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsub : ((wronskianMatrix σ (Fin.snoc q h))ᵀ.submatrix
      (Fin.last m).succAbove r.succAbove) =
      (Matrix.of fun (i : Fin m) (j : Fin m) ↦
        (fwdDiff σ)^[(r.succAbove i).val] (q j))ᵀ := by
    ext j i
    simp only [Matrix.submatrix_apply, Matrix.transpose_apply, wronskianMatrix_apply,
      Matrix.of_apply]
    change (fwdDiff σ)^[(r.succAbove i).val]
      (Fin.snoc (α := fun _ ↦ K) q h ((Fin.last m).succAbove j)) =
      (fwdDiff σ)^[(r.succAbove i).val] (q j)
    rw [Fin.succAbove_last, Fin.snoc_castSucc]
  rw [hsub, Matrix.det_transpose, Matrix.transpose_apply, wronskianMatrix_apply,
    Fin.snoc_last, Fin.val_last, add_comm m r.val]
  ring

private lemma coeff_delta_pow_eq_zero_of_gt (r : ℕ) {i : ℤ} (hi : (r : ℤ) < i) :
    ((delta (σ := σ)) ^ r).coeff i = 0 := by
  induction r generalizing i with
  | zero =>
    rw [pow_zero, coeff_one]
    exact ite_eq_right (by omega)
  | succ r ih =>
    rw [pow_succ, coeff_mul_eq_sum_Icc _ delta i (r : ℤ) 1 (fun j hj ↦ ih hj)
      (fun j hj ↦ by simp [show j ≠ 1 by omega, show j ≠ 0 by omega])]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    rw [ih (by omega), zero_mul]

private lemma coeff_delta_pow_self (r : ℕ) : ((delta (σ := σ)) ^ r).coeff r = 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, coeff_mul_eq_sum_Icc _ delta ((r + 1 : ℕ) : ℤ) (r : ℤ) 1
      (fun i hi ↦ coeff_delta_pow_eq_zero_of_gt σ r hi)
      (fun j hj ↦ by simp [show j ≠ 1 by omega, show j ≠ 0 by omega])]
    rw [Finset.sum_eq_single (r : ℤ)]
    · simp [ih]
    · intro i hi hne
      simp only [Finset.mem_Icc] at hi
      omega
    · intro hmem
      exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hmem

private lemma coeff_gaugeOp_self {m : ℕ} (q : Fin m → K) (hq : wronskian σ q ≠ 0) :
    (gaugeOp σ q).coeff m = 1 := by
  induction m with
  | zero => simp [gaugeOp_zero]
  | succ m ih =>
    have hqInit : wronskian σ (fun j : Fin m ↦ q j.castSucc) ≠ 0 :=
      wronskian_init_ne_zero σ q hq
    have hφ : (gaugeOp σ (fun j : Fin m ↦ q j.castSucc)).eval (q (Fin.last m)) ≠ 0 := by
      rw [eval_gaugeOp σ _ hqInit]
      exact gaugeEval_init_last_ne_zero σ q hq
    rw [gaugeOp_succ, darbouxOp_def]
    let φ := (gaugeOp σ (fun j : Fin m ↦ q j.castSucc)).eval (q (Fin.last m))
    let T := gaugeOp σ (fun j : Fin m ↦ q j.castSucc)
    have hD : ∀ i > (1 : ℤ),
        (ofCoeff (σ := σ) (σ φ) * delta * ofCoeff φ⁻¹).coeff i = 0 := by
      intro i hi
      rw [coeff_mul_ofCoeff, coeff_ofCoeff_mul, coeff_delta]
      simp [show i ≠ 1 by omega, show i ≠ 0 by omega]
    rw [coeff_mul_eq_sum_Icc _ T ((m + 1 : ℕ) : ℤ) 1 (m : ℤ) hD
      (fun j hj ↦ coeff_gaugeOp_eq_zero_of_gt σ _ hj)]
    rw [Finset.sum_eq_single (1 : ℤ)]
    · have hD1 : (ofCoeff (σ := σ) (σ φ) * delta * ofCoeff φ⁻¹).coeff 1 = 1 := by
        rw [coeff_mul_ofCoeff, coeff_ofCoeff_mul, coeff_delta]
        simp only [one_ne_zero, ↓reduceIte, sub_zero, mul_one, shiftAutZPow_one]
        rw [← map_mul, mul_inv_cancel₀ hφ, map_one]
      change (ofCoeff (σ := σ) (σ φ) * delta * ofCoeff φ⁻¹).coeff 1 *
          shiftAutZPow σ 1 (T.coeff ((m + 1 : ℕ) - 1 : ℤ)) = 1
      have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
      rw [hD1, one_mul, hsub, ih _ hqInit, map_one]
    · intro i hi hne
      simp only [Finset.mem_Icc] at hi
      omega
    · intro hmem
      exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hmem

private lemma coeff_wronskianDetOp_last_coeff {m : ℕ} (q : Fin m → K) (hq : wronskian σ q ≠ 0) :
    ((-1 : K) ^ (m + m) *
      (Matrix.of fun (i : Fin m) (j : Fin m) ↦
        (fwdDiff σ)^[((Fin.last m).succAbove i).val] (q j)).det) / wronskian σ q = 1 := by
  have hmat :
      (Matrix.of fun (i : Fin m) (j : Fin m) ↦
        (fwdDiff σ)^[((Fin.last m).succAbove i).val] (q j)) = wronskianMatrix σ q := by
    ext i j
    simp [Fin.succAbove_last]
  have hsign : (-1 : K) ^ (m + m) = 1 := by
    rw [← two_mul, pow_mul]
    norm_num
  rw [hmat, ← wronskian_def, hsign, one_mul, div_self hq]

private lemma coeff_wronskianDetOp_self {m : ℕ} (q : Fin m → K) (hq : wronskian σ q ≠ 0) :
    (wronskianDetOp σ q).coeff m = 1 := by
  rw [wronskianDetOp_def, coeff_finset_sum, Finset.sum_eq_single (Fin.last m)]
  · rw [coeff_ofCoeff_mul, Fin.val_last, coeff_delta_pow_self,
      coeff_wronskianDetOp_last_coeff σ q hq, mul_one]
  · intro r _ hr
    have hlt : r.val < m := by
      have := r.isLt
      have hne : r.val ≠ m := fun heq ↦ hr (Fin.ext heq)
      omega
    rw [coeff_ofCoeff_mul, coeff_delta_pow_eq_zero_of_gt σ r.val (by omega), mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ (Fin.last m)) hmem

/-- A pure-difference operator of order strictly less than $m$ that annihilates $m$ functions with
nonzero $\Delta$-Wronskian must vanish identically. -/
theorem eq_zero_of_isPureDiff_of_order_lt_of_eval_eq_zero {m : ℕ} (q : Fin m → K)
    (hq : wronskian σ q ≠ 0) {D : PseudoDiffOp K σ} (hD_pure : D.IsPureDiff)
    (hD_lt : ∀ k : ℤ, (m : ℤ) ≤ k → D.coeff k = 0)
    (hD_eval : ∀ j : Fin m, D.eval (q j) = 0) : D = 0 := by
  ext k
  rw [coeff_zero]
  by_cases hk0 : k < 0
  · exact hD_pure k hk0
  · by_cases hkm : (m : ℤ) ≤ k
    · exact hD_lt k hkm
    · obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℤ) = k ∧ N < m := by
        lift k to ℕ using (not_lt.mp hk0)
        exact ⟨k, rfl, by omega⟩
      cases m with
      | zero => omega
      | succ n =>
        let C : Matrix (Fin (n + 1)) (Fin (n + 1)) K := casoratiMatrix (σ : K →+* K) q
        let v : Fin (n + 1) → K := fun i ↦ D.coeff i.val
        have hCT : Cᵀ.det ≠ 0 := by
          rw [Matrix.det_transpose, ← casorati_def, ← wronskian_eq_casorati]
          exact hq
        have hmul : Cᵀ *ᵥ v = 0 := by
          ext j
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, v, Pi.zero_apply]
          have hDeval := hD_eval j
          rw [eval_eq_sum D (q j) n (fun t ht ↦ hD_lt t (by omega))] at hDeval
          rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ D.coeff i * ((σ : RingAut K) ^ i) (q j))]
            at hDeval
          have hsum_eq :
              ∑ i : Fin (n + 1), C i j * D.coeff i.val =
              ∑ i : Fin (n + 1), D.coeff i.val * ((σ : RingAut K) ^ i.val) (q j) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hiter : (((σ : K →+* K)^[i.val]) (q j)) = ((σ : RingAut K) ^ i.val) (q j) := by
              clear hDeval
              induction i.val with
              | zero => rfl
              | succ t iht =>
                rw [Function.iterate_succ_apply', iht, RingAut.coe_pow, RingAut.coe_pow,
                  Function.iterate_succ_apply']
                rfl
            change (casoratiMatrix (σ : K →+* K) q i j) * D.coeff i.val = _
            rw [casoratiMatrix_apply, hiter, mul_comm]
          exact hsum_eq.trans hDeval
        have hv0 := Matrix.eq_zero_of_mulVec_eq_zero hCT hmul
        have hNlt := congrFun hv0 ⟨N, hN.2⟩
        dsimp only [v] at hNlt
        rw [← hN.1]
        exact hNlt

/-- Multi-channel gauge operator identity: `gaugeOp σ q` coincides in `PseudoDiffOp K σ` with the
cofactor-expanded determinant operator `wronskianDetOp σ q`. -/
theorem gaugeOp_eq_wronskianDetOp {m : ℕ} (q : Fin m → K) (hq : wronskian σ q ≠ 0) :
    gaugeOp σ q = wronskianDetOp σ q := by
  refine sub_eq_zero.mp (eq_zero_of_isPureDiff_of_order_lt_of_eval_eq_zero σ q hq ?_ ?_ ?_)
  · exact isPureDiff_sub (isPureDiff_gaugeOp σ q) (isPureDiff_wronskianDetOp σ q)
  · intro k hk
    rw [coeff_sub]
    rcases eq_or_lt_of_le hk with rfl | hgt
    · rw [coeff_gaugeOp_self σ q hq, coeff_wronskianDetOp_self σ q hq, sub_self]
    · rw [coeff_gaugeOp_eq_zero_of_gt σ q hgt, coeff_wronskianDetOp_eq_zero_of_gt σ q hgt, sub_self]
  · intro j
    rw [eval_sub, eval_gaugeOp_self σ q hq j, eval_wronskianDetOp, gaugeEval_self, sub_self]

/-! ### Determinant representation of $T_m^{-1}$ (Theorem 2.1, eqs. (2.21)–(2.22)) -/

/-- Cofactor-ratio coefficient $b_i$ in the determinant expansion
$T_m^{-1} = \sum_{i=1}^m q_i \circ \Delta^{-1} \circ b_i$:
$$b_i = (-1)^{m + i} \sigma\left(
  \frac{W_{m-1}^\Delta(q_1, \dots, \widehat{q_i}, \dots, q_m)}{W_m^\Delta(q_1, \dots, q_m)}
\right).$$ -/
noncomputable def gaugeMinorCoeff : {m : ℕ} → (Fin m → K) → Fin m → K
  | 0, _, i => Fin.elim0 i
  | m + 1, q, i =>
      (-1 : K) ^ (m + i.val) *
        σ (wronskian σ (fun r : Fin m ↦ q (i.succAbove r)) / wronskian σ q)

theorem gaugeMinorCoeff_succ {m : ℕ} (q : Fin (m + 1) → K) (i : Fin (m + 1)) :
    gaugeMinorCoeff σ q i =
      (-1 : K) ^ (m + i.val) *
        σ (wronskian σ (fun r : Fin m ↦ q (i.succAbove r)) / wronskian σ q) := rfl

private lemma posPart_ofCoeff_mul_mul_ofCoeff (a b : K) (P : PseudoDiffOp K σ) :
    (ofCoeff a * P * ofCoeff b).posPart = ofCoeff a * P.posPart * ofCoeff b := by
  ext k
  rw [coeff_posPart, coeff_mul_ofCoeff, coeff_ofCoeff_mul, coeff_mul_ofCoeff, coeff_ofCoeff_mul,
    coeff_posPart]
  by_cases hk : 0 ≤ k
  · simp [hk]
  · simp [hk]

private lemma posPart_delta_pow_mul_ofCoeff_mul_deltaInv (r : ℕ) (a : K) :
    ((delta (σ := σ)) ^ r * ofCoeff a * deltaInv).posPart =
      ∑ s ∈ Finset.range r,
        delta ^ (r - 1 - s) * ofCoeff (σ ((fwdDiff σ)^[s] a)) := by
  induction r generalizing a with
  | zero =>
    simp only [pow_zero, one_mul, Finset.range_zero, Finset.sum_empty]
    ext k
    rw [coeff_posPart, coeff_zero]
    by_cases hk : 0 ≤ k
    · simp [hk, isPureNeg_ofCoeff_mul a isPureNeg_deltaInv k hk]
    · simp [hk]
  | succ r ih =>
    have hsplit :
        (delta (σ := σ)) ^ (r + 1) * ofCoeff a * deltaInv =
          delta ^ r * ofCoeff (σ a) + delta ^ r * ofCoeff (fwdDiff σ a) * deltaInv := by
      calc
        (delta (σ := σ)) ^ (r + 1) * ofCoeff a * deltaInv
          = delta ^ r * (delta * ofCoeff a * deltaInv) := by
              rw [pow_succ]; simp only [mul_assoc]
        _ = delta ^ r * (ofCoeff (σ a) + ofCoeff (fwdDiff σ a) * deltaInv) := by
              rw [delta_mul_ofCoeff_mul_deltaInv]
        _ = delta ^ r * ofCoeff (σ a) + delta ^ r * ofCoeff (fwdDiff σ a) * deltaInv := by
              rw [mul_add]; simp only [mul_assoc]
    rw [hsplit, posPart_add]
    have hpure : ((delta (σ := σ)) ^ r * ofCoeff (σ a)).posPart = delta ^ r * ofCoeff (σ a) :=
      posPart_eq_self_iff.mpr
        (isPureDiff_mul (isPureDiff_pow isPureDiff_delta r) (isPureDiff_ofCoeff _))
    rw [hpure, ih (fwdDiff σ a), Finset.sum_range_succ', Nat.sub_zero, Nat.add_sub_cancel]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs' : s < r := Finset.mem_range.mp hs
    rw [Function.iterate_succ_apply, show r - (s + 1) = r - 1 - s by omega]

private lemma sum_shift_fwdDiff_mul_gaugeMinorCoeff {m : ℕ} (q : Fin (m + 1) → K)
    (hq : wronskian σ q ≠ 0) (s : ℕ) (hs : s ≤ m) :
    (∑ i : Fin (m + 1), σ ((fwdDiff σ)^[s] (q i)) * gaugeMinorCoeff σ q i) =
      if s = m then 1 else 0 := by
  let N : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
    Matrix.of fun r j ↦
      if r = Fin.last m then (fwdDiff σ)^[s] (q j) else (fwdDiff σ)^[r.val] (q j)
  have hdet_exp :
      N.det =
        ∑ i : Fin (m + 1), (-1 : K) ^ (m + i.val) * (fwdDiff σ)^[s] (q i) *
          wronskian σ (fun k : Fin m ↦ q (i.succAbove k)) := by
    rw [Matrix.det_succ_row N (Fin.last m)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub : N.submatrix (Fin.last m).succAbove i.succAbove =
        wronskianMatrix σ (fun k : Fin m ↦ q (i.succAbove k)) := by
      ext r k
      simp [N, Matrix.submatrix_apply, Fin.succAbove_last]
    rw [hsub, ← wronskian_def, Fin.val_last]
    have hNlast : N (Fin.last m) i = (fwdDiff σ)^[s] (q i) := by simp [N]
    rw [hNlast]
  have hsum_eq :
      (∑ i : Fin (m + 1), σ ((fwdDiff σ)^[s] (q i)) * gaugeMinorCoeff σ q i) =
        σ (N.det / wronskian σ q) := by
    rw [map_div₀, hdet_exp, map_sum, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gaugeMinorCoeff_succ, map_mul, map_mul, map_pow, map_neg, map_one, map_div₀, div_eq_mul_inv]
    ring
  rw [hsum_eq]
  by_cases hsm : s = m
  · subst hsm
    have hN_eq : N = wronskianMatrix σ q := by
      ext r j
      by_cases hr : r = Fin.last s
      · subst hr; simp [N]
      · simp [N, hr]
    rw [hN_eq, ← wronskian_def, div_self hq, map_one]
    simp
  · have hlt : s < m := lt_of_le_of_ne hs hsm
    let r₀ : Fin (m + 1) := ⟨s, by omega⟩
    have hr₀_ne : r₀ ≠ Fin.last m := Fin.ne_of_val_ne (by simpa [r₀] using hsm)
    have hN_det : N.det = 0 := by
      refine Matrix.det_zero_of_row_eq hr₀_ne (funext fun j ↦ ?_)
      simp [N, hr₀_ne, r₀]
    rw [hN_det, zero_div, map_zero, ite_eq_right (fun h ↦ False.elim (hsm h))]

/-- Inverse gauge operator cofactor expansion: for any $(m + 1)$ channels with nonzero
$\Delta$-Wronskian, the inverse gauge operator $T_{m+1}^{-1}$ expands as
$$T_{m+1}^{-1} = \sum_{i=1}^{m+1} q_i \circ \Delta^{-1} \circ b_i.$$ -/
theorem gaugeOpInv_eq_sum {m : ℕ} (q : Fin (m + 1) → K) (hq : wronskian σ q ≠ 0) :
    gaugeOpInv σ q =
      ∑ i : Fin (m + 1), ofCoeff (q i) * deltaInv * ofCoeff (gaugeMinorCoeff σ q i) := by
  let S : PseudoDiffOp K σ :=
    ∑ i : Fin (m + 1), ofCoeff (q i) * deltaInv * ofCoeff (gaugeMinorCoeff σ q i)
  have hneg : (gaugeOp σ q * S).negPart = 0 := by
    change (gaugeOp σ q * ∑ i : Fin (m + 1),
      ofCoeff (q i) * deltaInv * ofCoeff (gaugeMinorCoeff σ q i)).negPart = 0
    rw [Finset.mul_sum, negPart_finset_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hassoc : gaugeOp σ q * (ofCoeff (q i) * deltaInv * ofCoeff (gaugeMinorCoeff σ q i)) =
        gaugeOp σ q * ofCoeff (q i) * deltaInv * ofCoeff (gaugeMinorCoeff σ q i) := by
      simp only [mul_assoc]
    rw [hassoc, negPart_mul_deltaInv_mul (isPureDiff_gaugeOp σ q),
      eval_gaugeOp_self σ q hq i, map_zero, zero_mul, zero_mul]
  have hpos : (gaugeOp σ q * S).posPart = 1 := by
    rw [gaugeOp_eq_wronskianDetOp σ q hq, wronskianDetOp_def]
    dsimp only [S]
    rw [Finset.sum_mul, posPart_finset_sum]
    have hinner :
        ∀ r : Fin (m + 2),
          (ofCoeff (σ := σ) (((-1 : K) ^ ((m + 1) + r.val) *
            (Matrix.of fun (i : Fin (m + 1)) (j : Fin (m + 1)) ↦
              (fwdDiff σ)^[(r.succAbove i).val] (q j)).det) / wronskian σ q) *
            delta ^ r.val * ∑ i : Fin (m + 1),
              ofCoeff (q i) * deltaInv * ofCoeff (gaugeMinorCoeff σ q i)).posPart =
          if r = Fin.last (m + 1) then 1 else 0 := by
      intro r
      let c := ((-1 : K) ^ ((m + 1) + r.val) *
        (Matrix.of fun (i : Fin (m + 1)) (j : Fin (m + 1)) ↦
          (fwdDiff σ)^[(r.succAbove i).val] (q j)).det) / wronskian σ q
      change (ofCoeff (σ := σ) c * delta ^ r.val * ∑ i : Fin (m + 1),
        ofCoeff (q i) * deltaInv * ofCoeff (gaugeMinorCoeff σ q i)).posPart = _
      rw [Finset.mul_sum, posPart_finset_sum]
      have hterm :
          ∀ i : Fin (m + 1),
            (ofCoeff (σ := σ) c * delta ^ r.val *
              (ofCoeff (q i) * deltaInv * ofCoeff (gaugeMinorCoeff σ q i))).posPart =
            ∑ s ∈ Finset.range r.val,
              ofCoeff (σ := σ) c * delta ^ (r.val - 1 - s) *
                ofCoeff (σ ((fwdDiff σ)^[s] (q i)) * gaugeMinorCoeff σ q i) := by
        intro i
        have hassoc :
            ofCoeff (σ := σ) c * delta ^ r.val *
              (ofCoeff (q i) * deltaInv * ofCoeff (gaugeMinorCoeff σ q i)) =
              ofCoeff c * (delta ^ r.val * ofCoeff (q i) * deltaInv) *
                ofCoeff (gaugeMinorCoeff σ q i) := by
          simp only [mul_assoc]
        rw [hassoc, posPart_ofCoeff_mul_mul_ofCoeff, posPart_delta_pow_mul_ofCoeff_mul_deltaInv,
          Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [mul_assoc, ← RingHom.map_mul]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hcollapse :
          ∑ s ∈ Finset.range r.val,
            ∑ i : Fin (m + 1),
              ofCoeff (σ := σ) c * delta ^ (r.val - 1 - s) *
                ofCoeff (σ ((fwdDiff σ)^[s] (q i)) * gaugeMinorCoeff σ q i) =
          ∑ s ∈ Finset.range r.val,
            ofCoeff (σ := σ) c * delta ^ (r.val - 1 - s) *
              ofCoeff (∑ i : Fin (m + 1),
                σ ((fwdDiff σ)^[s] (q i)) * gaugeMinorCoeff σ q i) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← Finset.mul_sum, ← map_sum]
      rw [hcollapse]
      by_cases hr : r = Fin.last (m + 1)
      · subst hr
        have hc : c = 1 := coeff_wronskianDetOp_last_coeff σ q hq
        rw [Fin.val_last, Finset.sum_eq_single m]
        · rw [sum_shift_fwdDiff_mul_gaugeMinorCoeff σ q hq m le_rfl]
          simp [hc]
        · intro s hs hne
          rw [Finset.mem_range] at hs
          rw [sum_shift_fwdDiff_mul_gaugeMinorCoeff σ q hq s (by omega), ite_eq_right (by omega),
            map_zero, mul_zero]
        · intro hmem
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hmem
      · rw [ite_eq_right (fun h ↦ absurd h hr)]
        have hrlt : r.val ≤ m := by
          have := r.isLt
          have hne : r.val ≠ m + 1 := fun h ↦ hr (Fin.ext h)
          omega
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        rw [Finset.mem_range] at hs
        rw [sum_shift_fwdDiff_mul_gaugeMinorCoeff σ q hq s (by omega),
          ite_eq_right (by omega), map_zero, mul_zero]
    simp_rw [hinner]
    rw [Finset.sum_eq_single (Fin.last (m + 1))]
    · simp
    · intro r _ hr; simp [hr]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hprod : gaugeOp σ q * S = 1 := by
    rw [← posPart_add_negPart (gaugeOp σ q * S), hpos, hneg, add_zero]
  calc
    gaugeOpInv σ q = gaugeOpInv σ q * 1 := (mul_one _).symm
    _ = gaugeOpInv σ q * (gaugeOp σ q * S) := by rw [hprod]
    _ = (gaugeOpInv σ q * gaugeOp σ q) * S := (mul_assoc _ _ _).symm
    _ = 1 * S := by rw [gaugeOpInv_mul_gaugeOp σ q hq]
    _ = S := one_mul S

/-- Negative-part conjugation formula for the $k$-th power of $T_m \circ \Delta \circ T_m^{-1}$:
$$(T_m \circ \Delta^k \circ T_m^{-1})_- =
  \sum_{i=1}^m T_m(\Delta^k q_i) \circ \Delta^{-1} \circ b_i.$$ -/
theorem negPart_gaugeOp_mul_delta_pow_mul_gaugeOpInv {m : ℕ} (q : Fin m → K)
    (hq : wronskian σ q ≠ 0) (k : ℕ) :
    (gaugeOp σ q * delta ^ k * gaugeOpInv σ q).negPart =
      ∑ i : Fin m,
        ofCoeff ((gaugeOp σ q).eval ((fwdDiff σ)^[k] (q i))) *
          deltaInv * ofCoeff (gaugeMinorCoeff σ q i) := by
  cases m with
  | zero =>
    simp only [gaugeOp_zero, gaugeOpInv_zero, one_mul, mul_one, Finset.univ_eq_empty,
      Finset.sum_empty]
    exact negPart_eq_zero_iff.mpr (isPureDiff_pow isPureDiff_delta k)
  | succ m =>
    rw [gaugeOpInv_eq_sum σ q hq, Finset.mul_sum, negPart_finset_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hassoc :
        gaugeOp σ q * delta ^ k *
            (ofCoeff (q i) * deltaInv * ofCoeff (gaugeMinorCoeff σ q i)) =
          (gaugeOp σ q * delta ^ k) * ofCoeff (q i) * deltaInv *
            ofCoeff (gaugeMinorCoeff σ q i) := by
      simp only [mul_assoc]
    rw [hassoc, negPart_mul_deltaInv_mul (isPureDiff_mul (isPureDiff_gaugeOp σ q)
      (isPureDiff_pow isPureDiff_delta k)), eval_mul (isPureDiff_gaugeOp σ q)
      (isPureDiff_pow isPureDiff_delta k), eval_delta_pow]

end GaugeOperators
end PseudoDiffOp
end Papers.arxiv_1404_3044
