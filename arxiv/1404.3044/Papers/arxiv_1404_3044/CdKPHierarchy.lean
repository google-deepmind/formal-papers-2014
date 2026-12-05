module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Maohua Li, Jingsong He, "The wronskian solution of the constrained discrete KP hierarchy",
arXiv:1404.3044 (v1), https://arxiv.org/abs/1404.3044 (DOI: 10.1016/j.cnsns.2015.10.021).
Original paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_1404_3044.DressingSato

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.RingTheory.Derivation.Localization

/-!
# Gauge-Generated cdKP Hierarchy, Multi-Channel Gauge Chains, and Witnesses

This module completes the formalization of Section 2 of Li–He
(`arXiv:1404.3044v1`), building on `Papers/arxiv-1404.3044/DressingSato.lean`:

1. **Gauge-generated dressing and Lax operators**: constructs `gaugeDressing`
   ($W = T_m \circ \Delta^{-m}$) and `gaugeLaxOp` ($L = T_m \circ \Delta \circ T_m^{-1}$),
   proves `IsDressingOp σ (gaugeDressing σ q)` and `IsMonicFirstOrderLaxOp σ (gaugeLaxOp σ q)`
   whenever $W_m^\Delta(q) \neq 0$, computes $(L^l)_-$, and proves that linear dispersion flows
   $d(q_j) = \Delta^l(q_j)$ induce the Sato equation `opDeriv σ d T_m = -(L^l)_- * T_m`,
   `IsSatoEq σ d (gaugeDressing σ q) l`, and the Lax flow `IsDKPLaxFlow σ d (gaugeLaxOp σ q) l`.
2. **Multi-channel gauge chains** (eqs. (2.16)–(2.19)):
   formalizes `gaugeChainPrefix`, `gaugeChainOp` ($T_j$), `gaugeChainQ` ($q_i^{[j]}$),
   `gaugeChainLax` ($L^{[j]}$), step recursions matching `gaugeOp_succ`, annihilation
   $q_i^{[j]} = 0$ for $i < j$, pivot nonvanishing $q_j^{[j]} \neq 0$, the inverse-adjoint
   chain relation `IsGaugeChainR` and explicit `gaugeChainR`, and the dual kernel property
   $T_m^*(b_i) = 0$ for $b_i = \mathrm{gaugeMinorCoeff}\;\sigma\;q\;i$.
3. **Concrete difference-differential witnesses**: establishes exact polynomial witnesses on
   $\mathbb{Q}[X]$ for the discrepancies in equation (2.5) and rigid $L_+ = \Delta$, separates
   `IsDKPLaxFlow` from `IsSatoEq` via time-dependent $\sigma$-constants on $(\mathbb{Q}[X])[T]$,
   and proves joint satisfiability of the gauge-hierarchy theorems and $2$-step adjoint chain on
   $\mathrm{Frac}(\mathbb{Q}[X_0, X_1])$.

## Main declarations

* `Papers.«arxiv-1404.3044».PseudoDiffOp.coeff_gaugeOp_self`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.gaugeDressing`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.isDressingOp_gaugeDressing`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.gaugeLaxOp`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.gaugeLaxOp_eq_dressingLax`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.isMonicFirstOrderLaxOp_gaugeLaxOp`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.negPart_gaugeLaxOp_pow`
* `Papers.«arxiv-1404.3044».PseudoDiffOp.opDeriv_gaugeOp_of_linear`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.isSatoEq_gaugeDressing_of_linear`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.isDKPLaxFlow_gaugeLaxOp_of_linear`
* `Papers.«arxiv-1404.3044».PseudoDiffOp.gaugeChainOp`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.gaugeChainQ`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.gaugeChainLax`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.gaugeChainQ_eq_zero_of_lt`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.IsDarbouxInvAdjoint`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.IsGaugeChainR`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.gaugeChainR`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.adjointEval_gaugeChainOp_of_isGaugeChainR`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.adjointEval_gaugeOp_gaugeMinorCoeff`
* `Papers.«arxiv-1404.3044».PseudoDiffOp.laxPosPart_two_eval_ne_printed_eq_2_5`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.neg_adjointEval_laxPosPart_two_ne_printed_eq_2_5`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.neg_adjDiff_sq_ne_printed_eq_2_5`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.not_isDKPLaxFlow_of_isFirstOrderLaxOp`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.not_isFirstOrderLaxOp_dressingLax`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.exists_isDKPLaxFlow_not_isSatoEq`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.twoVarField_gaugeHierarchy_witness`

## Source correspondence

* Section 2 (eqs. (2.16)–(2.19)) and discrepancy witnesses for eqs. (2.1), (2.5), and (2.6)–(2.8)
  of `wronskian_solution_cdkpv25.tex` (`arXiv:1404.3044v1`).

## Formalization notes

1. **Equation (2.1) vs. (2.2) and (2.6)**: `not_isDKPLaxFlow_of_isFirstOrderLaxOp` and
   `not_isFirstOrderLaxOp_dressingLax` witness on $\mathbb{Q}[X]$ that $L_0 = -1$ is not
   preserved under `IsDKPLaxFlow` or produced by general `dressingLax`.
2. **Equation (2.5)**: `laxPosPart_two_eval_ne_printed_eq_2_5`,
   `neg_adjointEval_laxPosPart_two_ne_printed_eq_2_5`, and `neg_adjDiff_sq_ne_printed_eq_2_5`
   witness the missing shifts and reversed signs in printed equation (2.5).
3. **Equation (2.19) (line 219)**: Prints `((T_d^{[j]})^{-1})^{*}(q_j^{[j-1])}) ... r_k` with a
   stray argument `q_j^{[j-1])}` and unclosed `]`; formalized via `IsGaugeChainR` and
   `gaugeChainR`.
-/

@[expose] public section

namespace Papers.arxiv_1404_3044

open Finset

namespace PseudoDiffOp

section GaugeHierarchy

variable {K : Type*} [Field K] (σ : K ≃+* K)

private lemma coeff_delta_pow_eq_zero_of_gt_local (r : ℕ) {i : ℤ} (hi : (r : ℤ) < i) :
    ((delta (σ := σ)) ^ r).coeff i = 0 := by
  induction r generalizing i with
  | zero => rw [pow_zero, coeff_one]; exact ite_eq_right (by omega)
  | succ r ih =>
    rw [pow_succ, coeff_mul_eq_sum_Icc _ delta i (r : ℤ) 1 (fun j hj ↦ ih hj)
      (fun j hj ↦ by rw [coeff_delta]; simp [show j ≠ 1 by omega, show j ≠ 0 by omega])]
    exact Finset.sum_eq_zero fun j hj ↦ by
      simp only [Finset.mem_Icc] at hj; rw [ih (by omega), zero_mul]

private lemma coeff_delta_pow_self_local (r : ℕ) : ((delta (σ := σ)) ^ r).coeff r = 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, coeff_mul_eq_sum_Icc _ delta ((r + 1 : ℕ) : ℤ) (r : ℤ) 1
      (fun i hi ↦ coeff_delta_pow_eq_zero_of_gt_local σ r hi)
      (fun j hj ↦ by rw [coeff_delta]; simp [show j ≠ 1 by omega, show j ≠ 0 by omega]),
      Finset.sum_eq_single (r : ℤ)]
    · simp [ih]
    · intro i hi hne; simp only [Finset.mem_Icc] at hi; omega
    · intro hmem; exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hmem

/-- Leading monic coefficient $(T_m)_m = 1$ of `gaugeOp σ q` whenever $W_m^\Delta(q) \neq 0$. -/
theorem coeff_gaugeOp_self {m : ℕ} (q : Fin m → K) (hq : wronskian σ q ≠ 0) :
    (gaugeOp σ q).coeff m = 1 := by
  rw [gaugeOp_eq_wronskianDetOp σ q hq, wronskianDetOp_def, coeff_finset_sum,
    Finset.sum_eq_single (Fin.last m)]
  · rw [coeff_ofCoeff_mul, Fin.val_last, coeff_delta_pow_self_local]
    have hmat : (Matrix.of fun (i j : Fin m) ↦
        (fwdDiff σ)^[((Fin.last m).succAbove i).val] (q j)) = wronskianMatrix σ q := by
      ext i j; simp [Fin.succAbove_last]
    have hsign : (-1 : K) ^ (m + m) = 1 := by rw [← two_mul, pow_mul]; norm_num
    rw [hmat, ← wronskian_def, hsign, one_mul, div_self hq, mul_one]
  · intro r _ hr
    have hlt : r.val < m := by
      have := r.isLt; have hne : r.val ≠ m := fun heq ↦ hr (Fin.ext heq); omega
    rw [coeff_ofCoeff_mul, coeff_delta_pow_eq_zero_of_gt_local σ r.val (by omega), mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ (Fin.last m)) hmem

private lemma coeff_deltaInv_pow_eq_zero_of_gt (m : ℕ) {k : ℤ} (hk : -(m : ℤ) < k) :
    ((deltaInv (σ := σ)) ^ m).coeff k = 0 := by
  induction m generalizing k with
  | zero => rw [pow_zero, coeff_one]; exact ite_eq_right (by omega)
  | succ m ih =>
    rw [pow_succ, coeff_mul_eq_sum_Icc _ deltaInv k (-(m : ℤ)) (-1) (fun i hi ↦ ih hi)
      (fun j hj ↦ by rw [coeff_deltaInv]; simp [not_lt.mpr (by omega : 0 ≤ j)])]
    exact Finset.sum_eq_zero fun i hi ↦ by simp only [Finset.mem_Icc] at hi; omega

private lemma coeff_deltaInv_pow_self (m : ℕ) :
    ((deltaInv (σ := σ)) ^ m).coeff (-(m : ℤ)) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, coeff_mul_eq_sum_Icc _ deltaInv (-((m + 1 : ℕ) : ℤ)) (-(m : ℤ)) (-1)
      (fun i hi ↦ coeff_deltaInv_pow_eq_zero_of_gt σ m hi)
      (fun j hj ↦ by rw [coeff_deltaInv]; simp [not_lt.mpr (by omega : 0 ≤ j)])]
    have hIcc : Finset.Icc (-((m + 1 : ℕ) : ℤ) - (-1)) (-(m : ℤ)) = {-(m : ℤ)} := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
    rw [hIcc, Finset.sum_singleton, ih, one_mul,
      show -((m + 1 : ℕ) : ℤ) - -(m : ℤ) = -1 by omega, coeff_deltaInv]
    simp

@[simp]
theorem deltaInv_pow_mul_delta_pow (m : ℕ) : (deltaInv (σ := σ)) ^ m * delta ^ m = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ']
    calc ((deltaInv (σ := σ)) ^ m * deltaInv) * (delta * delta ^ m)
        = (deltaInv (σ := σ)) ^ m * (deltaInv * delta) * delta ^ m := by simp only [mul_assoc]
      _ = 1 := by rw [deltaInv_mul_delta, mul_one, ih]

@[simp]
theorem delta_pow_mul_deltaInv_pow (m : ℕ) : (delta (σ := σ)) ^ m * deltaInv ^ m = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ']
    calc ((delta (σ := σ)) ^ m * delta) * (deltaInv * deltaInv ^ m)
        = (delta (σ := σ)) ^ m * (delta * deltaInv) * deltaInv ^ m := by simp only [mul_assoc]
      _ = 1 := by rw [delta_mul_deltaInv, mul_one, ih]

/-- Dressing operator associated to the $m$-step gauge operator: $W = T_m \circ \Delta^{-m}$. -/
noncomputable def gaugeDressing {m : ℕ} (q : Fin m → K) : PseudoDiffOp K σ :=
  gaugeOp σ q * deltaInv ^ m

theorem gaugeDressing_def {m : ℕ} (q : Fin m → K) :
    gaugeDressing σ q = gaugeOp σ q * deltaInv ^ m := rfl

theorem isDressingOp_gaugeDressing {m : ℕ} (q : Fin m → K) (hq : wronskian σ q ≠ 0) :
    IsDressingOp σ (gaugeDressing σ q) := by
  have hT : ∀ i > (m : ℤ), (gaugeOp σ q).coeff i = 0 := fun i hi ↦
    coeff_gaugeOp_eq_zero_of_gt σ q hi
  have hD : ∀ j > -(m : ℤ), ((deltaInv (σ := σ)) ^ m).coeff j = 0 := fun j hj ↦
    coeff_deltaInv_pow_eq_zero_of_gt σ m hj
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [gaugeDressing_def, coeff_mul_eq_sum_Icc (gaugeOp σ q) (deltaInv ^ m) k m (-(m : ℤ)) hT hD]
    exact Finset.sum_eq_zero fun i hi ↦ by simp only [Finset.mem_Icc] at hi; omega
  · rw [gaugeDressing_def, coeff_mul_eq_sum_Icc (gaugeOp σ q) (deltaInv ^ m) 0 m (-(m : ℤ)) hT hD]
    have hIcc : Finset.Icc ((0 : ℤ) - -(m : ℤ)) (m : ℤ) = {(m : ℤ)} := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
    rw [hIcc, Finset.sum_singleton, show (0 : ℤ) - (m : ℤ) = -(m : ℤ) by omega,
      coeff_gaugeOp_self σ q hq, coeff_deltaInv_pow_self, map_one, mul_one]

theorem gaugeDressing_mul_delta_pow {m : ℕ} (q : Fin m → K) :
    gaugeDressing σ q * delta ^ m = gaugeOp σ q := by
  rw [gaugeDressing_def, mul_assoc, deltaInv_pow_mul_delta_pow, mul_one]

theorem dressingInv_gaugeDressing_eq {m : ℕ} (q : Fin m → K) (hq : wronskian σ q ≠ 0) :
    dressingInv σ (gaugeDressing σ q) = delta ^ m * gaugeOpInv σ q := by
  have hinv_T : gaugeOpInv σ q = deltaInv ^ m * dressingInv σ (gaugeDressing σ q) := by
    calc gaugeOpInv σ q
        = gaugeOpInv σ q * (gaugeDressing σ q * dressingInv σ (gaugeDressing σ q)) := by
            rw [mul_dressingInv σ (isDressingOp_gaugeDressing σ q hq), mul_one]
      _ = (gaugeOpInv σ q * gaugeOp σ q) * deltaInv ^ m * dressingInv σ (gaugeDressing σ q) := by
            rw [gaugeDressing_def]; simp only [mul_assoc]
      _ = deltaInv ^ m * dressingInv σ (gaugeDressing σ q) := by
            rw [gaugeOpInv_mul_gaugeOp σ q hq, one_mul]
  calc dressingInv σ (gaugeDressing σ q)
      = (delta ^ m * deltaInv ^ m) * dressingInv σ (gaugeDressing σ q) := by
          rw [delta_pow_mul_deltaInv_pow, one_mul]
    _ = delta ^ m * gaugeOpInv σ q := by rw [mul_assoc, ← hinv_T]

/-- Gauge-generated Lax operator $L = T_m \circ \Delta \circ T_m^{-1}$. -/
noncomputable def gaugeLaxOp {m : ℕ} (q : Fin m → K) : PseudoDiffOp K σ :=
  gaugeOp σ q * delta * gaugeOpInv σ q

theorem gaugeLaxOp_def {m : ℕ} (q : Fin m → K) :
    gaugeLaxOp σ q = gaugeOp σ q * delta * gaugeOpInv σ q := rfl

theorem gaugeLaxOp_eq_dressingLax {m : ℕ} (q : Fin m → K) (hq : wronskian σ q ≠ 0) :
    gaugeLaxOp σ q = dressingLax σ (gaugeDressing σ q) := by
  rw [dressingLax_def, dressingInv_gaugeDressing_eq σ q hq, gaugeDressing_def]
  have hcomm : (deltaInv (σ := σ)) ^ m * delta * delta ^ m = delta := by
    rw [mul_assoc, show delta * (delta (σ := σ)) ^ m = delta ^ m * delta by
        rw [← pow_succ', ← pow_succ], ← mul_assoc, deltaInv_pow_mul_delta_pow, one_mul]
  calc gaugeLaxOp σ q
      = gaugeOp σ q * ((deltaInv (σ := σ)) ^ m * delta * delta ^ m) * gaugeOpInv σ q := by
          rw [gaugeLaxOp_def, hcomm]
    _ = gaugeOp σ q * deltaInv ^ m * delta * (delta ^ m * gaugeOpInv σ q) := by
          simp only [mul_assoc]

theorem isMonicFirstOrderLaxOp_gaugeLaxOp {m : ℕ} (q : Fin m → K) (hq : wronskian σ q ≠ 0) :
    IsMonicFirstOrderLaxOp σ (gaugeLaxOp σ q) := by
  rw [gaugeLaxOp_eq_dressingLax σ q hq]
  exact isMonicFirstOrderLaxOp_dressingLax σ (isDressingOp_gaugeDressing σ q hq)

theorem gaugeLaxOp_pow {m : ℕ} (q : Fin m → K) (hq : wronskian σ q ≠ 0) (l : ℕ) :
    (gaugeLaxOp σ q) ^ l = gaugeOp σ q * delta ^ l * gaugeOpInv σ q := by
  rw [gaugeLaxOp_eq_dressingLax σ q hq, dressingLax_pow σ (isDressingOp_gaugeDressing σ q hq) l,
    dressingInv_gaugeDressing_eq σ q hq, gaugeDressing_def]
  have hcomm : (deltaInv (σ := σ)) ^ m * delta ^ l * delta ^ m = delta ^ l := by
    rw [mul_assoc, ← pow_add, add_comm l m, pow_add, ← mul_assoc,
      deltaInv_pow_mul_delta_pow, one_mul]
  calc gaugeOp σ q * deltaInv ^ m * delta ^ l * (delta ^ m * gaugeOpInv σ q)
      = gaugeOp σ q * ((deltaInv (σ := σ)) ^ m * delta ^ l * delta ^ m) * gaugeOpInv σ q := by
          simp only [mul_assoc]
    _ = gaugeOp σ q * delta ^ l * gaugeOpInv σ q := by rw [hcomm]

/-- Negative part $(L^l)_- = \sum_{i=1}^m T_m(\Delta^l q_i) \circ \Delta^{-1} \circ b_i$. -/
theorem negPart_gaugeLaxOp_pow {m : ℕ} (q : Fin m → K) (hq : wronskian σ q ≠ 0) (l : ℕ) :
    ((gaugeLaxOp σ q) ^ l).negPart =
      ∑ i : Fin m,
        ofCoeff ((gaugeOp σ q).eval ((fwdDiff σ)^[l] (q i))) *
          deltaInv * ofCoeff (gaugeMinorCoeff σ q i) := by
  rw [gaugeLaxOp_pow σ q hq l]
  exact negPart_gaugeOp_mul_delta_pow_mul_gaugeOpInv σ q hq l

/-- If $W_m^\Delta(q) \neq 0$ and $d(q_j) = \Delta^l(q_j)$, then
$d(T_m) = -(L^l)_- \circ T_m$ for $L = T_m \circ \Delta \circ T_m^{-1}$. -/
theorem opDeriv_gaugeOp_of_linear {d : Derivation ℤ K K}
    (hdσ : ∀ a : K, d (σ a) = σ (d a)) {m : ℕ} (q : Fin m → K) (hq : wronskian σ q ≠ 0)
    {l : ℕ} (hqd : ∀ j : Fin m, d (q j) = (fwdDiff σ)^[l] (q j)) :
    opDeriv σ d (gaugeOp σ q) = -((gaugeLaxOp σ q) ^ l).negPart * gaugeOp σ q := by
  let L := gaugeLaxOp σ q
  let D : PseudoDiffOp K σ := opDeriv σ d (gaugeOp σ q) + (L ^ l).negPart * gaugeOp σ q
  have hL_mul : L ^ l * gaugeOp σ q = gaugeOp σ q * delta ^ l := by
    rw [gaugeLaxOp_pow σ q hq l, mul_assoc, mul_assoc, gaugeOpInv_mul_gaugeOp σ q hq, mul_one]
  have hneg_mul :
      (L ^ l).negPart * gaugeOp σ q = gaugeOp σ q * delta ^ l - (L ^ l).posPart * gaugeOp σ q := by
    apply eq_sub_of_add_eq'
    rw [← add_mul, posPart_add_negPart, hL_mul]
  have hD_pure : D.IsPureDiff := by
    refine isPureDiff_add (isPureDiff_opDeriv σ d (isPureDiff_gaugeOp σ q)) ?_
    rw [hneg_mul]
    exact isPureDiff_sub
      (isPureDiff_mul (isPureDiff_gaugeOp σ q) (isPureDiff_pow isPureDiff_delta l))
      (isPureDiff_mul (isPureDiff_posPart _) (isPureDiff_gaugeOp σ q))
  have hD_lt : ∀ k : ℤ, (m : ℤ) ≤ k → D.coeff k = 0 := by
    intro k hk
    have hdT_k : (opDeriv σ d (gaugeOp σ q)).coeff k = 0 := by
      rw [coeff_opDeriv]
      rcases eq_or_lt_of_le hk with rfl | hgt
      · rw [coeff_gaugeOp_self σ q hq, Derivation.map_one_eq_zero]
      · rw [coeff_gaugeOp_eq_zero_of_gt σ q hgt, map_zero]
    have hneg_k : ((L ^ l).negPart * gaugeOp σ q).coeff k = 0 := by
      have hNegB : ∀ i > (-1 : ℤ), ((L ^ l).negPart).coeff i = 0 := fun i hi ↦ by
        rw [coeff_negPart, ite_eq_right (fun h ↦ absurd h (not_lt.mpr (by omega)))]
      rw [coeff_mul_eq_sum_Icc ((L ^ l).negPart) (gaugeOp σ q) k (-1) m hNegB
        (fun j hj ↦ coeff_gaugeOp_eq_zero_of_gt σ q hj)]
      exact Finset.sum_eq_zero fun i hi ↦ by simp only [Finset.mem_Icc] at hi; omega
    dsimp only [D]; rw [coeff_add, hdT_k, hneg_k, add_zero]
  have hD_eval : ∀ j : Fin m, D.eval (q j) = 0 := by
    intro j
    have hd_zero := congrArg d (eval_gaugeOp_self σ q hq j)
    rw [map_zero, eval_opDeriv σ hdσ, hqd j] at hd_zero
    have heval1 := eq_neg_of_add_eq_zero_left hd_zero
    have heval2 : ((L ^ l).negPart * gaugeOp σ q).eval (q j) =
        (gaugeOp σ q).eval ((fwdDiff σ)^[l] (q j)) := by
      rw [hneg_mul, eval_sub, eval_mul (isPureDiff_gaugeOp σ q) (isPureDiff_pow isPureDiff_delta l),
        eval_mul (isPureDiff_posPart _) (isPureDiff_gaugeOp σ q), eval_delta_pow,
        eval_gaugeOp_self σ q hq j, eval_zero_arg, sub_zero]
    dsimp only [D]; rw [eval_add, heval1, heval2, neg_add_cancel]
  have hres := eq_neg_of_add_eq_zero_left
    (eq_zero_of_isPureDiff_of_order_lt_of_eval_eq_zero σ q hq hD_pure hD_lt hD_eval)
  rwa [← neg_mul] at hres

/-- **Sato equation for gauge-generated dressing operators**. -/
theorem isSatoEq_gaugeDressing_of_linear {d : Derivation ℤ K K}
    (hdσ : ∀ a : K, d (σ a) = σ (d a)) {m : ℕ} (q : Fin m → K) (hq : wronskian σ q ≠ 0)
    {l : ℕ} (hqd : ∀ j : Fin m, d (q j) = (fwdDiff σ)^[l] (q j)) :
    IsSatoEq σ d (gaugeDressing σ q) l := by
  rw [isSatoEq_def, ← gaugeLaxOp_eq_dressingLax σ q hq, gaugeDressing_def, opDeriv_mul σ hdσ,
    opDeriv_deltaInv_pow, mul_zero, add_zero, opDeriv_gaugeOp_of_linear σ hdσ q hq hqd]
  simp only [mul_assoc]

/-- **Lax flow for gauge-generated Lax operators**. -/
theorem isDKPLaxFlow_gaugeLaxOp_of_linear {d : Derivation ℤ K K}
    (hdσ : ∀ a : K, d (σ a) = σ (d a)) {m : ℕ} (q : Fin m → K) (hq : wronskian σ q ≠ 0)
    {l : ℕ} (hqd : ∀ j : Fin m, d (q j) = (fwdDiff σ)^[l] (q j)) :
    IsDKPLaxFlow σ d (gaugeLaxOp σ q) l := by
  rw [gaugeLaxOp_eq_dressingLax σ q hq]
  exact isDKPLaxFlow_of_isSatoEq σ hdσ (isDressingOp_gaugeDressing σ q hq)
    (isSatoEq_gaugeDressing_of_linear σ hdσ q hq hqd)

/-! ### Multi-channel gauge chain (eqs. (2.16)–(2.19)) -/

/-- Prefix tuple $(q_0, \dots, q_{j-1})$ of length $j \le m$. -/
def gaugeChainPrefix {m : ℕ} (q : Fin m → K) (j : ℕ) (hj : j ≤ m) : Fin j → K :=
  fun k ↦ q ⟨k.val, lt_of_lt_of_le k.isLt hj⟩

/-- Intermediate $j$-step gauge operator $T_j$ along the multi-channel gauge chain. -/
noncomputable def gaugeChainOp {m : ℕ} (q : Fin m → K) (j : ℕ) (hj : j ≤ m) : PseudoDiffOp K σ :=
  gaugeOp σ (gaugeChainPrefix q j hj)

/-- Multi-channel transformed eigenfunction iterate $q_i^{[j]} = T_j(q_i)$. -/
noncomputable def gaugeChainQ {m : ℕ} (q : Fin m → K) (j : ℕ) (hj : j ≤ m) (i : Fin m) : K :=
  (gaugeChainOp σ q j hj).eval (q i)

/-- Multi-channel transformed Lax operator $L^{[j]} = T_j \circ L \circ T_j^{-1}$. -/
noncomputable def gaugeChainLax (L : PseudoDiffOp K σ) {m : ℕ} (q : Fin m → K)
    (j : ℕ) (hj : j ≤ m) : PseudoDiffOp K σ :=
  gaugeChainOp σ q j hj * L * gaugeOpInv σ (gaugeChainPrefix q j hj)

theorem isPureDiff_gaugeChainOp {m : ℕ} (q : Fin m → K) (j : ℕ) (hj : j ≤ m) :
    (gaugeChainOp σ q j hj).IsPureDiff :=
  isPureDiff_gaugeOp σ _

theorem gaugeChainOp_zero {m : ℕ} (q : Fin m → K) :
    gaugeChainOp σ q 0 (Nat.zero_le m) = 1 :=
  gaugeOp_zero σ _

theorem gaugeChainOp_top {m : ℕ} (q : Fin m → K) :
    gaugeChainOp σ q m le_rfl = gaugeOp σ q := by
  have hpre : gaugeChainPrefix q m le_rfl = q := by ext k; rfl
  rw [gaugeChainOp, hpre]

theorem gaugeChainOp_succ {m : ℕ} (q : Fin m → K) (j : ℕ) (hj : j + 1 ≤ m) :
    gaugeChainOp σ q (j + 1) hj =
      darbouxOp σ (gaugeChainQ σ q j (Nat.le_of_succ_le hj) ⟨j, hj⟩) *
        gaugeChainOp σ q j (Nat.le_of_succ_le hj) := by
  have hcast :
      (fun k : Fin j ↦ gaugeChainPrefix q (j + 1) hj k.castSucc) =
        gaugeChainPrefix q j (Nat.le_of_succ_le hj) := by ext k; rfl
  have hlast : gaugeChainPrefix q (j + 1) hj (Fin.last j) = q ⟨j, hj⟩ := rfl
  rw [gaugeChainOp, gaugeOp_succ, hcast, hlast]; rfl

theorem gaugeChainQ_zero {m : ℕ} (q : Fin m → K) (i : Fin m) :
    gaugeChainQ σ q 0 (Nat.zero_le m) i = q i := by
  rw [gaugeChainQ, gaugeChainOp_zero, eval_one]

/-- One-step recursion for multi-channel gauge iterates:
$q_i^{[j+1]} = T_d(q_j^{[j]})(q_i^{[j]})$. -/
theorem gaugeChainQ_succ {m : ℕ} (q : Fin m → K) (j : ℕ) (hj : j + 1 ≤ m) (i : Fin m) :
    gaugeChainQ σ q (j + 1) hj i =
      (darbouxOp σ (gaugeChainQ σ q j (Nat.le_of_succ_le hj) ⟨j, hj⟩)).eval
        (gaugeChainQ σ q j (Nat.le_of_succ_le hj) i) := by
  rw [gaugeChainQ, gaugeChainOp_succ,
    eval_mul (isPureDiff_darbouxOp _ _) (isPureDiff_gaugeChainOp σ q j _)]
  rfl

private lemma wronskian_gaugeChainPrefix_ne_zero {m : ℕ} (q : Fin m → K)
    (hq : wronskian σ q ≠ 0) (j : ℕ) (hj : j ≤ m) :
    wronskian σ (gaugeChainPrefix q j hj) ≠ 0 := by
  have hli := (wronskian_ne_zero_iff_linearIndependent σ q).mp hq
  have hinj : Function.Injective (fun k : Fin j ↦ (⟨k.val, lt_of_lt_of_le k.isLt hj⟩ : Fin m)) :=
    fun a b hab ↦ Fin.ext (by simpa using congrArg Fin.val hab)
  exact (wronskian_ne_zero_iff_linearIndependent σ _).mpr (hli.comp _ hinj)

/-- Annihilation along the multi-channel chain: $q_i^{[j]} = 0$ for $i < j$. -/
theorem gaugeChainQ_eq_zero_of_lt {m : ℕ} (q : Fin m → K) (hq : wronskian σ q ≠ 0)
    (j : ℕ) (hj : j ≤ m) {i : Fin m} (hij : i.val < j) :
    gaugeChainQ σ q j hj i = 0 := by
  have hpre := wronskian_gaugeChainPrefix_ne_zero σ q hq j hj
  have hq_eq : q i = gaugeChainPrefix q j hj ⟨i.val, hij⟩ := rfl
  rw [gaugeChainQ, gaugeChainOp, hq_eq]
  exact eval_gaugeOp_self σ _ hpre ⟨i.val, hij⟩

/-- Nonvanishing of each pivot $q_j^{[j]}$ along the multi-channel chain. -/
theorem gaugeChainQ_diag_ne_zero {m : ℕ} (q : Fin m → K) (hq : wronskian σ q ≠ 0)
    (j : ℕ) (hj : j + 1 ≤ m) :
    gaugeChainQ σ q j (Nat.le_of_succ_le hj) ⟨j, hj⟩ ≠ 0 := by
  have hpre1 := wronskian_gaugeChainPrefix_ne_zero σ q hq (j + 1) hj
  have hpre0 := wronskian_gaugeChainPrefix_ne_zero σ q hq j (Nat.le_of_succ_le hj)
  have hsnoc :
      Fin.snoc (gaugeChainPrefix q j (Nat.le_of_succ_le hj)) (q ⟨j, hj⟩) =
        gaugeChainPrefix q (j + 1) hj := by
    ext k; refine Fin.lastCases (by simp [gaugeChainPrefix]) (fun r ↦ by simp [gaugeChainPrefix]) k
  rw [gaugeChainQ, gaugeChainOp, eval_gaugeOp σ _ hpre0, gaugeEval_def, hsnoc]
  exact div_ne_zero hpre1 hpre0

theorem gaugeChainLax_zero (L : PseudoDiffOp K σ) {m : ℕ} (q : Fin m → K) :
    gaugeChainLax σ L q 0 (Nat.zero_le m) = L := by
  rw [gaugeChainLax, gaugeChainOp_zero, gaugeOpInv_zero, one_mul, mul_one]

/-- One-step conjugation law along the gauge chain. -/
theorem gaugeChainLax_succ (L : PseudoDiffOp K σ) {m : ℕ} (q : Fin m → K)
    (j : ℕ) (hj : j + 1 ≤ m) :
    gaugeChainLax σ L q (j + 1) hj =
      darbouxOp σ (gaugeChainQ σ q j (Nat.le_of_succ_le hj) ⟨j, hj⟩) *
        gaugeChainLax σ L q j (Nat.le_of_succ_le hj) *
        darbouxInv σ (gaugeChainQ σ q j (Nat.le_of_succ_le hj) ⟨j, hj⟩) := by
  have hcast :
      (fun k : Fin j ↦ gaugeChainPrefix q (j + 1) hj k.castSucc) =
        gaugeChainPrefix q j (Nat.le_of_succ_le hj) := by ext k; rfl
  have hlast : gaugeChainPrefix q (j + 1) hj (Fin.last j) = q ⟨j, hj⟩ := rfl
  rw [gaugeChainLax, gaugeChainOp_succ, gaugeOpInv_succ, hcast, hlast]
  change
    darbouxOp σ (gaugeChainQ σ q j (Nat.le_of_succ_le hj) ⟨j, hj⟩) *
        gaugeChainOp σ q j (Nat.le_of_succ_le hj) * L *
        (gaugeOpInv σ (gaugeChainPrefix q j (Nat.le_of_succ_le hj)) *
          darbouxInv σ (gaugeChainQ σ q j (Nat.le_of_succ_le hj) ⟨j, hj⟩)) =
      darbouxOp σ (gaugeChainQ σ q j (Nat.le_of_succ_le hj) ⟨j, hj⟩) *
        (gaugeChainOp σ q j (Nat.le_of_succ_le hj) * L *
          gaugeOpInv σ (gaugeChainPrefix q j (Nat.le_of_succ_le hj))) *
        darbouxInv σ (gaugeChainQ σ q j (Nat.le_of_succ_le hj) ⟨j, hj⟩)
  simp only [mul_assoc]

/-- Adjoint relation $T_d(\phi)^*(y) = r$ defining a single step $y = (T_d(\phi)^{-1})^*(r)$. -/
def IsDarbouxInvAdjoint (φ r y : K) : Prop := (darbouxOp σ φ).adjointEval y = r

theorem isDarbouxInvAdjoint_def (φ r y : K) :
    IsDarbouxInvAdjoint σ φ r y = ((darbouxOp σ φ).adjointEval y = r) := rfl

theorem isDarbouxInvAdjoint_iff {φ : K} (hφ : φ ≠ 0) (r y : K) :
    IsDarbouxInvAdjoint σ φ r y ↔ adjDiff σ (σ φ * y) = φ * r := by
  rw [isDarbouxInvAdjoint_def, darbouxOp_def,
    adjointEval_mul (isPureDiff_mul (isPureDiff_ofCoeff _) isPureDiff_delta)
      (isPureDiff_ofCoeff _),
    adjointEval_ofCoeff_mul, adjointEval_delta, adjointEval_ofCoeff]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; field_simp [hφ]⟩
  calc adjDiff σ (σ φ * y) = φ * (φ⁻¹ * adjDiff σ (σ φ * y)) := by field_simp [hφ]
    _ = φ * r := by rw [h]

/-- Consistency relation for a multi-channel adjoint chain $r_k^{[j]}$ ($0 \le j \le m$). -/
def IsGaugeChainR {m : ℕ} (q : Fin m → K)
    (rChain : (j : ℕ) → j ≤ m → Fin m → K) : Prop :=
  ∀ (j : ℕ) (hj : j + 1 ≤ m) (k : Fin m),
    IsDarbouxInvAdjoint σ (gaugeChainQ σ q j (Nat.le_of_succ_le hj) ⟨j, hj⟩)
      (rChain j (Nat.le_of_succ_le hj) k) (rChain (j + 1) hj k)

/-- Global adjoint compatibility along a gauge chain: $T_j^*(r_k^{[j]}) = r_k^{[0]}$. -/
theorem adjointEval_gaugeChainOp_of_isGaugeChainR {m : ℕ} (q : Fin m → K)
    (rChain : (j : ℕ) → j ≤ m → Fin m → K) (hr : IsGaugeChainR σ q rChain)
    (j : ℕ) (hj : j ≤ m) (k : Fin m) :
    (gaugeChainOp σ q j hj).adjointEval (rChain j hj k) = rChain 0 (Nat.zero_le m) k := by
  induction j with
  | zero => rw [gaugeChainOp_zero, adjointEval_one]
  | succ j ih =>
    rw [gaugeChainOp_succ,
      adjointEval_mul (isPureDiff_darbouxOp _ _) (isPureDiff_gaugeChainOp σ q j _),
      hr j hj k, ih (Nat.le_of_succ_le hj)]

/-- Single-step formal inverse-adjoint action induced by a right inverse of $\Delta^*$. -/
noncomputable def darbouxInvAdjoint (invAdjDiff : K → K) (φ r : K) : K :=
  (σ φ)⁻¹ * invAdjDiff (φ * r)

theorem darbouxInvAdjoint_def (invAdjDiff : K → K) (φ r : K) :
    darbouxInvAdjoint σ invAdjDiff φ r = (σ φ)⁻¹ * invAdjDiff (φ * r) := rfl

/-- Explicit multi-channel adjoint chain iterates $r_k^{[j]}$ generated via a right inverse of
$\Delta^*$. -/
noncomputable def gaugeChainR (invAdjDiff : K → K) {m : ℕ} (q r : Fin m → K) :
    (j : ℕ) → j ≤ m → Fin m → K
  | 0, _, k => r k
  | j + 1, hj, k =>
      darbouxInvAdjoint σ invAdjDiff (gaugeChainQ σ q j (Nat.le_of_succ_le hj) ⟨j, hj⟩)
        (gaugeChainR invAdjDiff q r j (Nat.le_of_succ_le hj) k)

theorem gaugeChainR_zero (invAdjDiff : K → K) {m : ℕ} (q r : Fin m → K) (k : Fin m) :
    gaugeChainR σ invAdjDiff q r 0 (Nat.zero_le m) k = r k := rfl

theorem gaugeChainR_succ (invAdjDiff : K → K) {m : ℕ} (q r : Fin m → K)
    (j : ℕ) (hj : j + 1 ≤ m) (k : Fin m) :
    gaugeChainR σ invAdjDiff q r (j + 1) hj k =
      darbouxInvAdjoint σ invAdjDiff (gaugeChainQ σ q j (Nat.le_of_succ_le hj) ⟨j, hj⟩)
        (gaugeChainR σ invAdjDiff q r j (Nat.le_of_succ_le hj) k) := rfl

theorem isGaugeChainR_gaugeChainR (invAdjDiff : K → K)
    (hinv : ∀ x : K, adjDiff σ (invAdjDiff x) = x) {m : ℕ} (q r : Fin m → K)
    (hq : wronskian σ q ≠ 0) :
    IsGaugeChainR σ q (gaugeChainR σ invAdjDiff q r) := by
  intro j hj k
  have hφ := gaugeChainQ_diag_ne_zero σ q hq j hj
  have hsφ : σ (gaugeChainQ σ q j (Nat.le_of_succ_le hj) ⟨j, hj⟩) ≠ 0 :=
    fun hz ↦ hφ (σ.injective (by simpa using hz))
  rw [isDarbouxInvAdjoint_iff σ hφ, gaugeChainR_succ, darbouxInvAdjoint_def,
    ← mul_assoc, mul_inv_cancel₀ hsφ, one_mul, hinv]

theorem adjointEval_gaugeChainOp_gaugeChainR (invAdjDiff : K → K)
    (hinv : ∀ x : K, adjDiff σ (invAdjDiff x) = x) {m : ℕ} (q r : Fin m → K)
    (hq : wronskian σ q ≠ 0) (j : ℕ) (hj : j ≤ m) (k : Fin m) :
    (gaugeChainOp σ q j hj).adjointEval (gaugeChainR σ invAdjDiff q r j hj k) = r k :=
  adjointEval_gaugeChainOp_of_isGaugeChainR σ q (gaugeChainR σ invAdjDiff q r)
    (isGaugeChainR_gaugeChainR σ invAdjDiff hinv q r hq) j hj k

/-- Dual kernel property: the cofactor-ratio coefficients $b_i = \mathrm{gaugeMinorCoeff}\;\sigma\;
q\;i$ in $T_m^{-1} = \sum_{i=1}^m q_i \circ \Delta^{-1} \circ b_i$ satisfy $T_m^*(b_i) = 0$. -/
theorem adjointEval_gaugeOp_gaugeMinorCoeff {m : ℕ} (q : Fin m → K)
    (hq : wronskian σ q ≠ 0) (i : Fin m) :
    (gaugeOp σ q).adjointEval (gaugeMinorCoeff σ q i) = 0 := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    have hprod : gaugeOpInv σ q * gaugeOp σ q = 1 := gaugeOpInv_mul_gaugeOp σ q hq
    have hneg : (gaugeOpInv σ q * gaugeOp σ q).negPart = 0 := by
      rw [hprod, negPart_eq_zero_iff.mpr isPureDiff_one]
    rw [gaugeOpInv_eq_sum σ q hq, Finset.sum_mul, negPart_finset_sum] at hneg
    have hsum :
        ∑ j : Fin (m + 1),
          ofCoeff (σ := σ) (q j) * deltaInv *
            ofCoeff ((gaugeOp σ q).adjointEval (gaugeMinorCoeff σ q j)) = 0 := by
      rw [← hneg]
      exact Finset.sum_congr rfl fun j _ ↦
        (negPart_deltaInv_mul_mul (isPureDiff_gaugeOp σ q) _ _).symm
    have hcoeff_all : ∀ k : Fin (m + 1),
        ∑ j : Fin (m + 1),
          (casoratiMatrix (σ : K →+* K) q k j) *
            σ.symm ((gaugeOp σ q).adjointEval (gaugeMinorCoeff σ q j)) = 0 := by
      intro k
      have hk := congrArg (fun P : PseudoDiffOp K σ ↦ P.coeff (-((k.val + 1 : ℕ) : ℤ))) hsum
      simp only [coeff_finset_sum, coeff_zero] at hk
      have hterm : ∀ j : Fin (m + 1),
          (ofCoeff (σ := σ) (q j) * deltaInv *
            ofCoeff ((gaugeOp σ q).adjointEval (gaugeMinorCoeff σ q j))).coeff
              (-((k.val + 1 : ℕ) : ℤ)) =
            q j * shiftAutZPow σ (-(k.val : ℤ))
              (σ.symm ((gaugeOp σ q).adjointEval (gaugeMinorCoeff σ q j))) := by
        intro j
        have hlt : -((k.val + 1 : ℕ) : ℤ) < 0 := by omega
        rw [coeff_mul_ofCoeff, coeff_ofCoeff_mul, coeff_deltaInv]
        simp only [hlt, ↓reduceIte, mul_one]
        have hexp : -((k.val + 1 : ℕ) : ℤ) = (-(k.val : ℤ)) + (-1 : ℤ) := by omega
        rw [hexp, shiftAutZPow_add, shiftAutZPow_neg_one]
      simp_rw [hterm] at hk
      have hshift := congrArg (shiftAutZPow σ (k.val : ℤ)) hk
      rw [map_sum, map_zero] at hshift
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hshift
      rw [casoratiMatrix_apply, map_mul, ← shiftAutZPow_add, add_neg_cancel,
        shiftAutZPow_zero, RingEquiv.refl_apply]
      congr 1
      clear hshift hk hterm hsum hneg hprod
      induction k.val with
      | zero => simp
      | succ t iht =>
        rw [Function.iterate_succ_apply', iht,
          show ((t + 1 : ℕ) : ℤ) = 1 + (t : ℤ) by omega, shiftAutZPow_add, shiftAutZPow_one]
        rfl
    have hdet : (casoratiMatrix (σ : K →+* K) q).det ≠ 0 := by
      rw [← casorati_def, ← wronskian_eq_casorati]; exact hq
    have hmulvec :
        Matrix.mulVec (casoratiMatrix (σ : K →+* K) q)
          (fun j ↦ σ.symm ((gaugeOp σ q).adjointEval (gaugeMinorCoeff σ q j))) = 0 := by
      ext k; simpa [Matrix.mulVec, dotProduct] using hcoeff_all k
    have hzero := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hmulvec) i
    exact σ.symm.map_eq_zero_iff.mp hzero

end GaugeHierarchy

/-! ### Concrete difference-differential witnesses and statement-discrepancy checks -/

section ConcreteWitnesses

/-- Unit shift automorphism $p(X) \mapsto p(X + 1)$ on $\mathbb{Q}[X]$. -/
noncomputable def polyRatShiftEquiv : Polynomial ℚ ≃+* Polynomial ℚ :=
  let fwd : Polynomial ℚ →+* Polynomial ℚ :=
    (Polynomial.aeval (Polynomial.X + 1 : Polynomial ℚ)).toRingHom
  let bwd : Polynomial ℚ →+* Polynomial ℚ :=
    (Polynomial.aeval (Polynomial.X - 1 : Polynomial ℚ)).toRingHom
  have hL : bwd.comp fwd = RingHom.id (Polynomial ℚ) := by
    apply Polynomial.ringHom_ext'
    · ext q; simp [fwd, bwd]
    · simp [fwd, bwd]
  have hR : fwd.comp bwd = RingHom.id (Polynomial ℚ) := by
    apply Polynomial.ringHom_ext'
    · ext q; simp [fwd, bwd]
    · simp [fwd, bwd]
  { toFun := fwd
    invFun := bwd
    left_inv := fun p ↦ RingHom.congr_fun hL p
    right_inv := fun p ↦ RingHom.congr_fun hR p
    map_mul' := fwd.map_mul
    map_add' := fwd.map_add }

@[simp]
theorem polyRatShiftEquiv_X : polyRatShiftEquiv Polynomial.X = Polynomial.X + 1 := by
  dsimp [polyRatShiftEquiv]; simp

@[simp]
theorem polyRatShiftEquiv_symm_X : polyRatShiftEquiv.symm Polynomial.X = Polynomial.X - 1 := by
  apply polyRatShiftEquiv.injective
  rw [RingEquiv.apply_symm_apply, map_sub, polyRatShiftEquiv_X, map_one]
  ring

@[simp]
theorem polyRatShiftEquiv_C (a : ℚ) : polyRatShiftEquiv (Polynomial.C a) = Polynomial.C a := by
  dsimp [polyRatShiftEquiv]; simp

@[simp]
theorem polyRatShiftEquiv_symm_C (a : ℚ) :
    polyRatShiftEquiv.symm (Polynomial.C a) = Polynomial.C a := by
  apply polyRatShiftEquiv.injective
  rw [RingEquiv.apply_symm_apply, polyRatShiftEquiv_C]

/-- Standard polynomial derivation $\frac{d}{dX}$ on $\mathbb{Q}[X]$ as a
$\mathbb{Z}$-derivation. -/
noncomputable def polyRatDeriv : Derivation ℤ (Polynomial ℚ) (Polynomial ℚ) :=
  @Derivation.mk ℤ (Polynomial ℚ) (Polynomial ℚ) _ _ _ (Ring.toIntAlgebra _) _
    (AddCommGroup.toIntModule _)
    { toFun := Polynomial.derivative
      map_add' := fun _ _ ↦ Polynomial.derivative_add
      map_smul' := fun n p ↦ by
        change Polynomial.derivative (n • p) = n • Polynomial.derivative p
        rw [zsmul_eq_mul, zsmul_eq_mul, Polynomial.derivative_mul,
          ← Polynomial.C_eq_intCast, Polynomial.derivative_C, zero_mul, zero_add] }
    Polynomial.derivative_one
    (fun p q ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Polynomial.derivative_mul, smul_eq_mul]
      ring)

@[simp]
theorem polyRatDeriv_apply (p : Polynomial ℚ) : polyRatDeriv p = Polynomial.derivative p := rfl

theorem polyRatDeriv_polyRatShiftEquiv (p : Polynomial ℚ) :
    polyRatDeriv (polyRatShiftEquiv p) = polyRatShiftEquiv (polyRatDeriv p) := by
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | monomial n a ih =>
    have hX : polyRatDeriv (polyRatShiftEquiv Polynomial.X) =
        polyRatShiftEquiv (polyRatDeriv Polynomial.X) := by simp
    have hmul : Polynomial.C a * Polynomial.X ^ (n + 1) =
        (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X := by ring
    have hL :
        polyRatDeriv (polyRatShiftEquiv ((Polynomial.C a * Polynomial.X ^ n) * Polynomial.X)) =
          polyRatShiftEquiv (Polynomial.C a) * polyRatShiftEquiv (Polynomial.X ^ n) *
              polyRatShiftEquiv (polyRatDeriv Polynomial.X) +
            polyRatShiftEquiv Polynomial.X *
              polyRatShiftEquiv (polyRatDeriv (Polynomial.C a * Polynomial.X ^ n)) := by
      rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih, hX, map_mul]
    have hR :
        polyRatShiftEquiv (polyRatDeriv ((Polynomial.C a * Polynomial.X ^ n) * Polynomial.X)) =
          polyRatShiftEquiv (Polynomial.C a) * polyRatShiftEquiv (Polynomial.X ^ n) *
              polyRatShiftEquiv (polyRatDeriv Polynomial.X) +
            polyRatShiftEquiv Polynomial.X *
              polyRatShiftEquiv (polyRatDeriv (Polynomial.C a * Polynomial.X ^ n)) := by
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
    rw [hmul, hL, hR]

private lemma isFirstOrderLax_single (q₁ r₁ : Polynomial ℚ) :
    let L : PseudoDiffOp (Polynomial ℚ) polyRatShiftEquiv :=
      delta + ofCoeff q₁ * deltaInv * ofCoeff r₁
    IsFirstOrderLaxOp polyRatShiftEquiv L ∧ L.negPart = ofCoeff q₁ * deltaInv * ofCoeff r₁ := by
  intro L
  have hp := posPart_ofCoeff_mul_deltaInv_mul polyRatShiftEquiv q₁ r₁
  have hneg : (ofCoeff (σ := polyRatShiftEquiv) q₁ * deltaInv * ofCoeff r₁).IsPureNeg :=
    isPureNeg_mul_ofCoeff _ (isPureNeg_ofCoeff_mul _ isPureNeg_deltaInv)
  refine ⟨?_, ?_⟩
  · rw [isFirstOrderLaxOp_iff_posPart_eq_delta]
    simp [L, posPart_add, posPart_eq_self_iff.mpr isPureDiff_delta, hp]
  · simp [L, negPart_add, negPart_eq_zero_iff.mpr isPureDiff_delta, negPart_eq_self_iff.mpr hneg]

/-- Discrepancy witness on $\mathbb{Q}[X]$ showing that for $L = \Delta + q_1 \Delta^{-1} r_1$
with $q_1 = X$ and $r_1 = 1$, the exact $t_2$ eigenfunction flow $B_2(q_1)$ differs from
$\Delta^2 q_1 + 2 q_1^2 r_1$. -/
theorem laxPosPart_two_eval_ne_printed_eq_2_5 :
    let q₁ : Polynomial ℚ := Polynomial.X
    let r₁ : Polynomial ℚ := 1
    let L : PseudoDiffOp (Polynomial ℚ) polyRatShiftEquiv :=
      delta + ofCoeff q₁ * deltaInv * ofCoeff r₁
    (laxPosPart polyRatShiftEquiv L 2).eval q₁ ≠
      (fwdDiff polyRatShiftEquiv)^[2] q₁ + 2 * q₁ ^ 2 * r₁ := by
  intro q₁ r₁ L h
  obtain ⟨hL, hneg⟩ := isFirstOrderLax_single q₁ r₁
  rw [laxPosPart_two_of_isFirstOrderLaxOp polyRatShiftEquiv hL hneg, eval_laxPosPart_two] at h
  have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff 1) h
  have hfwd : (fwdDiff polyRatShiftEquiv)^[2] q₁ = 0 := by
    simp [q₁, Function.iterate_succ_apply', fwdDiff_def]
  rw [hfwd, zero_add, zero_add] at hc
  have hlhs : ((polyRatShiftEquiv q₁ * r₁ + q₁ * polyRatShiftEquiv.symm r₁) * q₁).coeff 1 = 1 := by
    simp only [q₁, r₁, polyRatShiftEquiv_X, map_one, mul_one]
    ring_nf; simp
  have hrhs : (2 * q₁ ^ 2 * r₁).coeff 1 = 0 := by simp [q₁, r₁]
  rw [hlhs, hrhs] at hc
  norm_num at hc

/-- Discrepancy witness on $\mathbb{Q}[X]$ showing that for $L = \Delta + q_1 \Delta^{-1} r_1$
with $q_1 = r_1 = 1$, the exact $t_2$ adjoint flow $-B_2^*(r_1)$ differs from
$-(\Delta^*)^2 r_1 + 2 q_1 r_1^2$. -/
theorem neg_adjointEval_laxPosPart_two_ne_printed_eq_2_5 :
    let q₁ : Polynomial ℚ := 1
    let r₁ : Polynomial ℚ := 1
    let L : PseudoDiffOp (Polynomial ℚ) polyRatShiftEquiv :=
      delta + ofCoeff q₁ * deltaInv * ofCoeff r₁
    (-(laxPosPart polyRatShiftEquiv L 2).adjointEval r₁) ≠
      -(adjDiff polyRatShiftEquiv)^[2] r₁ + 2 * q₁ * r₁ ^ 2 := by
  intro q₁ r₁ L h
  obtain ⟨hL, hneg⟩ := isFirstOrderLax_single q₁ r₁
  rw [laxPosPart_two_of_isFirstOrderLaxOp polyRatShiftEquiv hL hneg,
    neg_adjointEval_laxPosPart_two] at h
  have h1 : (adjDiff polyRatShiftEquiv)^[2] r₁ = 0 := by
    simp [r₁, Function.iterate_succ_apply']
  rw [h1] at h
  simp only [q₁, r₁, map_one, mul_one, neg_zero, zero_sub, zero_add, one_pow] at h
  have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff 0) h
  norm_num at hc

/-- Discrepancy witness on $\mathbb{Q}[X]$ showing that for $r_1 = X^2$, $-(\Delta^*)^2 r_1$
equals $-\Lambda^{-2} r_1 + 2 \Lambda^{-1} r_1 - r_1$ rather than
$r_1 - 2 \Lambda^{-1} r_1 + \Lambda^{-2} r_1$. -/
theorem neg_adjDiff_sq_ne_printed_eq_2_5 :
    let r₁ : Polynomial ℚ := Polynomial.X ^ 2
    (-(adjDiff polyRatShiftEquiv)^[2] r₁) ≠
      r₁ - 2 * polyRatShiftEquiv.symm r₁ + shiftAutZPow polyRatShiftEquiv (-2) r₁ := by
  intro r₁ h
  have hm2 : shiftAutZPow polyRatShiftEquiv (-2) r₁ =
      polyRatShiftEquiv.symm (polyRatShiftEquiv.symm r₁) := by
    rw [show (-2 : ℤ) = (-1 : ℤ) + (-1 : ℤ) by omega, shiftAutZPow_add, shiftAutZPow_neg_one]
  have hadj2 : (adjDiff polyRatShiftEquiv)^[2] r₁ =
      polyRatShiftEquiv.symm (polyRatShiftEquiv.symm r₁) -
        2 * polyRatShiftEquiv.symm r₁ + r₁ := by
    rw [Function.iterate_succ_apply', Function.iterate_one, adjDiff_def, adjDiff_def, map_sub]; ring
  rw [hm2, hadj2] at h
  have hzero : 2 * (polyRatShiftEquiv.symm (polyRatShiftEquiv.symm r₁) -
      2 * polyRatShiftEquiv.symm r₁ + r₁) = 0 := by linear_combination -h
  have hval : polyRatShiftEquiv.symm (polyRatShiftEquiv.symm r₁) -
      2 * polyRatShiftEquiv.symm r₁ + r₁ = (2 : Polynomial ℚ) := by
    simp only [r₁, map_pow, map_sub, map_one, polyRatShiftEquiv_symm_X]; ring
  rw [hval] at hzero
  have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff 0) hzero
  norm_num at hc

/-- Witness showing that rigid `L.posPart = delta` (`IsFirstOrderLaxOp`) is not preserved under
`IsDKPLaxFlow` when $\Delta(u_1) \neq 0$. -/
theorem not_isDKPLaxFlow_of_isFirstOrderLaxOp :
    let L : PseudoDiffOp (Polynomial ℚ) polyRatShiftEquiv :=
      delta + ofCoeff Polynomial.X * deltaInv
    IsFirstOrderLaxOp polyRatShiftEquiv L ∧
      ¬ IsDKPLaxFlow polyRatShiftEquiv polyRatDeriv L 1 := by
  intro L
  have hL : IsFirstOrderLaxOp polyRatShiftEquiv L := by
    rw [isFirstOrderLaxOp_iff_posPart_eq_delta]
    have hp : (ofCoeff (σ := polyRatShiftEquiv) Polynomial.X * deltaInv).posPart = 0 := by
      simpa using posPart_ofCoeff_mul_deltaInv_mul polyRatShiftEquiv Polynomial.X 1
    simp [L, posPart_add, posPart_eq_self_iff.mpr isPureDiff_delta, hp]
  refine ⟨hL, fun hflow ↦ ?_⟩
  have hfwd := fwdDiff_coeff_neg_one_eq_zero_of_isFirstOrderLaxOp polyRatShiftEquiv hL 1 hflow
  rw [pow_one] at hfwd
  have hc : L.coeff (-1) = Polynomial.X := by simp [L]
  rw [hc, fwdDiff_def, polyRatShiftEquiv_X, add_sub_cancel_left] at hfwd
  exact one_ne_zero hfwd

/-- Witness showing that `dressingLax` need not satisfy `L.posPart = delta`. -/
theorem not_isFirstOrderLaxOp_dressingLax :
    let W : PseudoDiffOp (Polynomial ℚ) polyRatShiftEquiv :=
      1 + ofCoeff Polynomial.X * shiftInv
    IsDressingOp polyRatShiftEquiv W ∧
      ¬ IsFirstOrderLaxOp polyRatShiftEquiv (dressingLax polyRatShiftEquiv W) := by
  intro W
  have hW : IsDressingOp polyRatShiftEquiv W := by
    rw [isDressingOp_iff_posPart_eq_one, posPart_add, posPart_eq_self_iff.mpr isPureDiff_one]
    have hp : (ofCoeff (σ := polyRatShiftEquiv) Polynomial.X * shiftInv).posPart = 0 := by
      ext k; rw [coeff_posPart, coeff_zero]; split_ifs with hk
      · rw [coeff_ofCoeff_mul, shiftInv_def, coeff_shiftZPow, ite_eq_right (by omega), mul_zero]
      · rfl
    rw [hp, add_zero]
  refine ⟨hW, fun hL ↦ ?_⟩
  have h0 := (isFirstOrderLaxOp_dressingLax_iff polyRatShiftEquiv hW).mp hL
  have hWm1 : W.coeff (-1) = Polynomial.X := by simp [W, shiftInv_def]
  rw [hWm1, fwdDiff_def, polyRatShiftEquiv_X, add_sub_cancel_left] at h0
  exact one_ne_zero h0

/-- Separation witness showing that `IsDKPLaxFlow` allows time-dependent $\sigma$-constant
dressing factors not solving `IsSatoEq`. -/
theorem exists_isDKPLaxFlow_not_isSatoEq :
    let σT : Polynomial (Polynomial ℚ) ≃+* Polynomial (Polynomial ℚ) :=
      Polynomial.mapEquiv polyRatShiftEquiv
    let dT :
        @Derivation ℤ (Polynomial (Polynomial ℚ)) (Polynomial (Polynomial ℚ)) _ _ _
          (Ring.toIntAlgebra _) _ (AddCommGroup.toIntModule _) :=
      @Derivation.mk ℤ (Polynomial (Polynomial ℚ)) (Polynomial (Polynomial ℚ)) _ _ _
        (Ring.toIntAlgebra _) _ (AddCommGroup.toIntModule _)
        { toFun := Polynomial.derivative
          map_add' := fun _ _ ↦ Polynomial.derivative_add
          map_smul' := fun n p ↦ by
            change Polynomial.derivative (n • p) = n • Polynomial.derivative p
            rw [zsmul_eq_mul, zsmul_eq_mul, Polynomial.derivative_mul,
              ← Polynomial.C_eq_intCast, Polynomial.derivative_C, zero_mul, zero_add] }
        Polynomial.derivative_one
        (fun p q ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, Polynomial.derivative_mul, smul_eq_mul]
          ring)
    let W : PseudoDiffOp (Polynomial (Polynomial ℚ)) σT :=
      1 + ofCoeff (Polynomial.X : Polynomial (Polynomial ℚ)) * shiftInv
    (∀ a, dT (σT a) = σT (dT a)) ∧ IsDressingOp σT W ∧
      IsDKPLaxFlow σT dT (dressingLax σT W) 1 ∧ ¬ IsSatoEq σT dT W 1 := by
  intro σT dT W
  have hdσ : ∀ a, dT (σT a) = σT (dT a) := fun a ↦ by
    dsimp [dT, σT]
    exact Polynomial.derivative_map (p := a) (f := polyRatShiftEquiv.toRingHom)
  have hW : IsDressingOp σT W := by
    rw [isDressingOp_iff_posPart_eq_one, posPart_add, posPart_eq_self_iff.mpr isPureDiff_one]
    have hp : (ofCoeff (σ := σT) (Polynomial.X : Polynomial (Polynomial ℚ)) * shiftInv).posPart =
        0 := by
      ext k; rw [coeff_posPart, coeff_zero]; split_ifs with hk
      · rw [coeff_ofCoeff_mul, shiftInv_def, coeff_shiftZPow, ite_eq_right (by omega), mul_zero]
      · rfl
    rw [hp, add_zero]
  have hW_const : ∀ k : ℤ, σT (W.coeff k) = W.coeff k := by
    intro k; simp only [W, coeff_add, coeff_one, coeff_ofCoeff_mul, shiftInv_def, coeff_shiftZPow]
    split_ifs <;> simp [σT]
  have hW_comm : W * delta = delta * W := by
    have hshift : W * shift = shift * W := by
      ext k; rw [shift_def, coeff_mul_shiftZPow, coeff_shiftZPow_mul, shiftAutZPow_one, hW_const]
    rw [delta_def, mul_sub, sub_mul, mul_one, one_mul, hshift]
  have hL_eq : dressingLax σT W = delta := by
    rw [dressingLax_def, hW_comm, mul_assoc, mul_dressingInv σT hW, mul_one]
  have hflow : IsDKPLaxFlow σT dT (dressingLax σT W) 1 := by
    rw [isDKPLaxFlow_def, hL_eq, opDeriv_delta, laxPosPart_def, pow_one,
      posPart_eq_self_iff.mpr isPureDiff_delta, sub_self]
  refine ⟨hdσ, hW, hflow, fun hsato ↦ ?_⟩
  rw [isSatoEq_def, hL_eq, pow_one, negPart_eq_zero_iff.mpr isPureDiff_delta, neg_zero,
    zero_mul] at hsato
  have hc := congrArg (fun P : PseudoDiffOp (Polynomial (Polynomial ℚ)) σT ↦ P.coeff (-1)) hsato
  have hWm1 : W.coeff (-1) = Polynomial.X := by simp [W, shiftInv_def]
  rw [coeff_opDeriv, hWm1, coeff_zero] at hc
  have hdx : dT (Polynomial.X : Polynomial (Polynomial ℚ)) = 1 := by
    dsimp [dT]; simp
  rw [hdx] at hc
  exact one_ne_zero hc

private noncomputable def twoVarShiftA : MvPolynomial (Fin 2) ℚ ≃+* MvPolynomial (Fin 2) ℚ :=
  let fwd : MvPolynomial (Fin 2) ℚ →+* MvPolynomial (Fin 2) ℚ :=
    (MvPolynomial.aeval (fun i : Fin 2 ↦
      if i = 0 then MvPolynomial.C (2 : ℚ) * MvPolynomial.X 0
      else MvPolynomial.C (3 : ℚ) * MvPolynomial.X 1)).toRingHom
  let bwd : MvPolynomial (Fin 2) ℚ →+* MvPolynomial (Fin 2) ℚ :=
    (MvPolynomial.aeval (fun i : Fin 2 ↦
      if i = 0 then MvPolynomial.C (1 / 2 : ℚ) * MvPolynomial.X 0
      else MvPolynomial.C (1 / 3 : ℚ) * MvPolynomial.X 1)).toRingHom
  have hL : bwd.comp fwd = RingHom.id (MvPolynomial (Fin 2) ℚ) := by
    apply MvPolynomial.ringHom_ext (fun q ↦ by simp [fwd, bwd])
    intro i
    change bwd (fwd (MvPolynomial.X i)) = MvPolynomial.X i
    fin_cases i
    · have h1 : fwd (MvPolynomial.X 0) = MvPolynomial.C (2 : ℚ) * MvPolynomial.X 0 := by
        simp [fwd]
      have h2 : bwd (MvPolynomial.X 0) = MvPolynomial.C (1 / 2 : ℚ) * MvPolynomial.X 0 := by
        simp [bwd]
      have hC : bwd (MvPolynomial.C (2 : ℚ)) = MvPolynomial.C (2 : ℚ) := by simp [bwd]
      change bwd (fwd (MvPolynomial.X 0)) = MvPolynomial.X 0
      rw [h1, map_mul, hC, h2, ← mul_assoc, ← MvPolynomial.C_mul]
      norm_num
    · have h1 : fwd (MvPolynomial.X 1) = MvPolynomial.C (3 : ℚ) * MvPolynomial.X 1 := by
        simp [fwd]
      have h2 : bwd (MvPolynomial.X 1) = MvPolynomial.C (1 / 3 : ℚ) * MvPolynomial.X 1 := by
        simp [bwd]
      have hC : bwd (MvPolynomial.C (3 : ℚ)) = MvPolynomial.C (3 : ℚ) := by simp [bwd]
      change bwd (fwd (MvPolynomial.X 1)) = MvPolynomial.X 1
      rw [h1, map_mul, hC, h2, ← mul_assoc, ← MvPolynomial.C_mul]
      norm_num
  have hR : fwd.comp bwd = RingHom.id (MvPolynomial (Fin 2) ℚ) := by
    apply MvPolynomial.ringHom_ext (fun q ↦ by simp [fwd, bwd])
    intro i
    change fwd (bwd (MvPolynomial.X i)) = MvPolynomial.X i
    fin_cases i
    · have h1 : bwd (MvPolynomial.X 0) = MvPolynomial.C (1 / 2 : ℚ) * MvPolynomial.X 0 := by
        simp [bwd]
      have h2 : fwd (MvPolynomial.X 0) = MvPolynomial.C (2 : ℚ) * MvPolynomial.X 0 := by
        simp [fwd]
      have hC : fwd (MvPolynomial.C (1 / 2 : ℚ)) = MvPolynomial.C (1 / 2 : ℚ) := by simp [fwd]
      change fwd (bwd (MvPolynomial.X 0)) = MvPolynomial.X 0
      rw [h1, map_mul, hC, h2, ← mul_assoc, ← MvPolynomial.C_mul]
      norm_num
    · have h1 : bwd (MvPolynomial.X 1) = MvPolynomial.C (1 / 3 : ℚ) * MvPolynomial.X 1 := by
        simp [bwd]
      have h2 : fwd (MvPolynomial.X 1) = MvPolynomial.C (3 : ℚ) * MvPolynomial.X 1 := by
        simp [fwd]
      have hC : fwd (MvPolynomial.C (1 / 3 : ℚ)) = MvPolynomial.C (1 / 3 : ℚ) := by simp [fwd]
      change fwd (bwd (MvPolynomial.X 1)) = MvPolynomial.X 1
      rw [h1, map_mul, hC, h2, ← mul_assoc, ← MvPolynomial.C_mul]
      norm_num
  { toFun := fwd
    invFun := bwd
    left_inv := fun p ↦ RingHom.congr_fun hL p
    right_inv := fun p ↦ RingHom.congr_fun hR p
    map_mul' := fwd.map_mul
    map_add' := fwd.map_add }

private lemma twoVarShiftA_X0 :
    twoVarShiftA (MvPolynomial.X 0) = MvPolynomial.C (2 : ℚ) * MvPolynomial.X 0 := by
  dsimp [twoVarShiftA]; simp

private lemma twoVarShiftA_X1 :
    twoVarShiftA (MvPolynomial.X 1) = MvPolynomial.C (3 : ℚ) * MvPolynomial.X 1 := by
  dsimp [twoVarShiftA]; simp

private noncomputable def twoVarDerivA (l : ℕ) :
    Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) :=
  MvPolynomial.mkDerivation ℚ fun i : Fin 2 ↦
    if i = 0 then MvPolynomial.X 0 else MvPolynomial.C (2 ^ l : ℚ) * MvPolynomial.X 1

private lemma twoVarDerivA_comm (l : ℕ) (a : MvPolynomial (Fin 2) ℚ) :
    twoVarDerivA l (twoVarShiftA a) = twoVarShiftA (twoVarDerivA l a) := by
  induction a using MvPolynomial.induction_on with
  | C q =>
    have h1 : twoVarShiftA (MvPolynomial.C q) = MvPolynomial.C q := by
      dsimp [twoVarShiftA]; simp
    rw [h1]; simp [twoVarDerivA, MvPolynomial.derivation_C]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ih =>
    have hX : twoVarDerivA l (twoVarShiftA (MvPolynomial.X i)) =
        twoVarShiftA (twoVarDerivA l (MvPolynomial.X i)) := by
      fin_cases i
      · dsimp
        have hC2 : (MvPolynomial.C (2 : ℚ) : MvPolynomial (Fin 2) ℚ) * MvPolynomial.X 0 =
            (2 : ℚ) • MvPolynomial.X 0 := by rw [MvPolynomial.smul_eq_C_mul]
        rw [twoVarShiftA_X0, hC2, Derivation.map_smul]
        simp [twoVarDerivA, twoVarShiftA_X0, MvPolynomial.smul_eq_C_mul]
      · dsimp
        have hC3 : (MvPolynomial.C (3 : ℚ) : MvPolynomial (Fin 2) ℚ) * MvPolynomial.X 1 =
            (3 : ℚ) • MvPolynomial.X 1 := by rw [MvPolynomial.smul_eq_C_mul]
        have hCl : twoVarShiftA (MvPolynomial.C (2 : ℚ)) = MvPolynomial.C (2 : ℚ) := by
          dsimp [twoVarShiftA]; simp
        rw [twoVarShiftA_X1, hC3, Derivation.map_smul]
        simp [twoVarDerivA, hCl, twoVarShiftA_X1, MvPolynomial.smul_eq_C_mul]
        ring
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, ih, hX]

/-- Joint non-vacuity witness on a $2$-channel difference-differential field
$K = \mathrm{Frac}(\mathbb{Q}[X_0, X_1])$ with $\sigma(X_0) = 2 X_0$, $\sigma(X_1) = 3 X_1$,
$d(X_0) = X_0$, $d(X_1) = 2^l X_1$. -/
theorem twoVarField_gaugeHierarchy_witness (l : ℕ) :
    ∃ (K : Type) (_ : Field K) (σ : K ≃+* K) (d : Derivation ℤ K K) (q : Fin 2 → K),
      (∀ a : K, d (σ a) = σ (d a)) ∧ σ (q 0) ≠ q 0 ∧ d (q 0) ≠ 0 ∧
      wronskian σ q ≠ 0 ∧ (∀ j : Fin 2, d (q j) = (fwdDiff σ)^[l] (q j)) ∧
      IsSatoEq σ d (gaugeDressing σ q) l ∧ IsDKPLaxFlow σ d (gaugeLaxOp σ q) l ∧
      ∃ rChain : (j : ℕ) → j ≤ 2 → Fin 2 → K, IsGaugeChainR σ q rChain := by
  let A := MvPolynomial (Fin 2) ℚ
  let K := FractionRing A
  let σK : K ≃+* K := IsFractionRing.ringEquivOfRingEquiv twoVarShiftA
  let dExt : Derivation ℚ K K :=
    ((Algebra.linearMap A K).compDer (twoVarDerivA l)).extendOfIsLocalization (nonZeroDivisors A)
  let dK :
      @Derivation ℤ K K _ _ _ (Ring.toIntAlgebra K) _ (AddCommGroup.toIntModule K) :=
    @Derivation.mk ℤ K K _ _ _ (Ring.toIntAlgebra K) _ (AddCommGroup.toIntModule K)
      { toFun := dExt
        map_add' := dExt.map_add
        map_smul' := fun (n : ℤ) x ↦ by
          change dExt (n • x) = n • dExt x
          rw [← Int.cast_smul_eq_zsmul ℚ n x, ← Int.cast_smul_eq_zsmul ℚ n (dExt x),
            dExt.map_smul] }
      dExt.map_one_eq_zero
      (fun a b ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
        exact dExt.leibniz a b)
  have hdExt : ∀ x : K, dExt (σK x) = σK (dExt x) := by
    let δ₁ : K → K := fun t ↦ σK.symm (dExt (σK t))
    let δ₂ : K → K := fun t ↦ dExt t
    have h1 : ∀ a b : K, δ₁ (a * b) = a • δ₁ b + b • δ₁ a := fun a b ↦ by
      dsimp [δ₁]
      rw [map_mul, dExt.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
    have h2 : ∀ a b : K, δ₂ (a * b) = a • δ₂ b + b • δ₂ a := dExt.leibniz
    have hag : ∀ a : A, δ₁ (algebraMap A K a) = δ₂ (algebraMap A K a) := fun a ↦ by
      dsimp [δ₁, δ₂, σK, dExt]
      rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap,
        Derivation.extendOfIsLocalization_algebraMap,
        Derivation.extendOfIsLocalization_algebraMap]
      change σK.symm (algebraMap A K (twoVarDerivA l (twoVarShiftA a))) =
        algebraMap A K (twoVarDerivA l a)
      rw [twoVarDerivA_comm]
      exact (congrArg σK.symm
        (IsFractionRing.ringEquivOfRingEquiv_algebraMap twoVarShiftA (twoVarDerivA l a))).symm.trans
        (σK.symm_apply_apply _)
    intro x
    have hx := congrFun (IsLocalization.eq_of_leibniz (nonZeroDivisors A) h1 h2 hag) x
    exact σK.symm_apply_eq.mp hx
  have hdσ : ∀ x : K, dK (σK x) = σK (dK x) := fun x ↦ hdExt x
  let u : K := algebraMap A K (MvPolynomial.X 0)
  let v : K := algebraMap A K (MvPolynomial.X 1)
  let q : Fin 2 → K := ![u, v]
  have hu_shift : σK u = 2 * u := by
    dsimp [u, σK]
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap, twoVarShiftA_X0, map_mul,
      show MvPolynomial.C (2 : ℚ) = (2 : A) from map_ofNat _ 2, map_ofNat]
  have hv_shift : σK v = 3 * v := by
    dsimp [v, σK]
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap, twoVarShiftA_X1, map_mul,
      show MvPolynomial.C (3 : ℚ) = (3 : A) from map_ofNat _ 3, map_ofNat]
  have hu_fwd : fwdDiff σK u = u := by rw [fwdDiff_def, hu_shift]; ring
  have hv_fwd : fwdDiff σK v = 2 * v := by rw [fwdDiff_def, hv_shift]; ring
  have hu_iter : ∀ n : ℕ, (fwdDiff σK)^[n] u = u := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hu_fwd]
  have hv_iter : ∀ n : ℕ, (fwdDiff σK)^[n] v = (2 ^ n : K) * v := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, fwdDiff_def, map_mul, map_pow, map_ofNat, hv_shift]
      ring
  have hu_ne : u ≠ 0 := fun h ↦
    MvPolynomial.X_ne_zero (0 : Fin 2) (IsFractionRing.injective A K (h.trans (map_zero _).symm))
  have hv_ne : v ≠ 0 := fun h ↦
    MvPolynomial.X_ne_zero (1 : Fin 2) (IsFractionRing.injective A K (h.trans (map_zero _).symm))
  have hwr : wronskian σK q ≠ 0 := by
    rw [wronskian_fin_two]
    change u * fwdDiff σK v - v * fwdDiff σK u ≠ 0
    rw [hu_fwd, hv_fwd, show u * (2 * v) - v * u = u * v by ring]
    exact mul_ne_zero hu_ne hv_ne
  have hqd : ∀ j : Fin 2, dK (q j) = (fwdDiff σK)^[l] (q j) := fun j ↦ by
    fin_cases j
    · dsimp [q, dK, dExt]
      rw [Derivation.extendOfIsLocalization_algebraMap]
      change algebraMap A K (twoVarDerivA l (MvPolynomial.X 0)) = (fwdDiff σK)^[l] u
      simp [twoVarDerivA, hu_iter, u]
    · dsimp [q, dK, dExt]
      rw [Derivation.extendOfIsLocalization_algebraMap]
      change algebraMap A K (twoVarDerivA l (MvPolynomial.X 1)) = (fwdDiff σK)^[l] v
      have hC2l : (MvPolynomial.C (2 ^ l : ℚ) : A) = (2 : A) ^ l := by
        rw [map_pow, map_ofNat]
      rw [twoVarDerivA, MvPolynomial.mkDerivation_X]
      simp [hC2l, map_pow, map_ofNat, hv_iter, v]
  have hσu_ne : σK (q 0) ≠ q 0 := by
    change σK u ≠ u; rw [hu_shift]; intro h; exact hu_ne (by linear_combination h)
  have hdu_ne : dK (q 0) ≠ 0 := by rw [hqd 0]; dsimp [q]; rw [hu_iter]; exact hu_ne
  have hsato := isSatoEq_gaugeDressing_of_linear σK hdσ q hwr hqd
  have hflow := isDKPLaxFlow_gaugeLaxOp_of_linear σK hdσ q hwr hqd
  have hrChain : ∃ rChain : (j : ℕ) → j ≤ 2 → Fin 2 → K, IsGaugeChainR σK q rChain := by
    let r0 : Fin 2 → K := ![u, v]
    let r1 : Fin 2 → K := ![-(2 / 3 : K) * u, -(3 / 5 : K) * v]
    let r2 : Fin 2 → K := ![(4 / 15 : K) * u, (9 / 40 : K) * v]
    let rChain : (j : ℕ) → j ≤ 2 → Fin 2 → K
      | 0, _, k => r0 k
      | 1, _, k => r1 k
      | 2, _, k => r2 k
    refine ⟨rChain, fun j hj k ↦ ?_⟩
    have hnat : ∀ n : ℕ, n ≠ 0 → (n : K) ≠ 0 := fun n hn h ↦ by
      have hA : (MvPolynomial.C (n : ℚ) : A) = 0 :=
        IsFractionRing.injective A K (by simpa using h)
      have hq : (n : ℚ) = 0 := by simpa using congrArg MvPolynomial.constantCoeff hA
      exact hn (Nat.cast_eq_zero.mp hq)
    have h2 : (2 : K) ≠ 0 := hnat 2 (by decide)
    have h3 : (3 : K) ≠ 0 := hnat 3 (by decide)
    have h5 : (5 : K) ≠ 0 := hnat 5 (by decide)
    have h15 : (15 : K) ≠ 0 := hnat 15 (by decide)
    have h40 : (40 : K) ≠ 0 := hnat 40 (by decide)
    have hu_symm : σK.symm u = (1 / 2 : K) * u := by
      apply σK.injective; rw [RingEquiv.apply_symm_apply, map_mul, hu_shift]
      simp only [map_div₀, map_one, map_ofNat]
      field_simp [h2]
    have hv_symm : σK.symm v = (1 / 3 : K) * v := by
      apply σK.injective; rw [RingEquiv.apply_symm_apply, map_mul, hv_shift]
      simp only [map_div₀, map_one, map_ofNat]
      field_simp [h3]
    have hq1_1 : gaugeChainQ σK q 1 (by omega) 1 = v := by
      have hpre : gaugeChainPrefix q 1 (by omega) = ![u] := by ext t; fin_cases t; rfl
      rw [gaugeChainQ, gaugeChainOp, hpre, eval_gaugeOp σK ![u] (by simpa using hu_ne)]
      dsimp [q]
      rw [gaugeEval_one_eq_shift σK u v hu_ne, hv_shift, hu_shift]
      field_simp [hu_ne]; ring
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : j ≤ 1) with rfl | rfl
    · rw [gaugeChainQ_zero]
      dsimp [q]
      rw [isDarbouxInvAdjoint_iff σK hu_ne]
      fin_cases k
      · dsimp [rChain, r0, r1]
        rw [adjDiff_def, hu_shift]
        simp only [map_mul, map_neg, map_div₀, map_ofNat, hu_symm]
        field_simp [h2, h3]; ring
      · dsimp [rChain, r0, r1]
        rw [adjDiff_def, hu_shift]
        simp only [map_mul, map_neg, map_div₀, map_ofNat, hu_symm, hv_symm]
        field_simp [h2, h3, h5]; ring
    · have hidx : (⟨1, hj⟩ : Fin 2) = 1 := rfl
      rw [hidx, hq1_1, isDarbouxInvAdjoint_iff σK hv_ne]
      fin_cases k
      · dsimp [rChain, r1, r2]
        rw [adjDiff_def, hv_shift]
        simp only [map_mul, map_div₀, map_ofNat, hu_symm, hv_symm]
        field_simp [h2, h3, h15]; ring
      · dsimp [rChain, r1, r2]
        rw [adjDiff_def, hv_shift]
        simp only [map_mul, map_div₀, map_ofNat, hv_symm]
        field_simp [h3, h5, h40]; ring
  exact ⟨K, inferInstance, σK, dK, q, hdσ, hσu_ne, hdu_ne, hwr, hqd, hsato, hflow, hrChain⟩

end ConcreteWitnesses

end PseudoDiffOp

end Papers.arxiv_1404_3044
