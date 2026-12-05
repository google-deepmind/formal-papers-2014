module
/- Source paper attribution (adapted work):
  Adapted (AI-generated Lean 4 formalization) from: Clemens Heuberger, Daniel Krenn, Sara Kropf,
  "Automata in SageMath---Combinatorics meets Theoretical Computer Science", arXiv:1404.7458v4,
  https://arxiv.org/abs/1404.7458v4, DOI: https://doi.org/10.46298/dmtcs.1352. Original paper
  copyright (c) 2016 the authors, licensed under CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
  mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
  original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Papers.arxiv_1404_7458.AdjacencyMarkov

/-!
# Asymptotic Hamming-Weight Moments and Digit-Expansion Comparison

This module formalizes Sections 4.7 and 4.8 of Heuberger, Krenn, and Kropf (`arXiv:1404.7458v4`):

* **Section 4.7**: Uniform-distribution expectation, variance, and input-output covariance of
  the Hamming weight of `threeHalfNAFTransducer` on length-`k` binary inputs
  (Heuberger–Kropf–Wagner 2014), proving via explicit rational Poisson potentials that:
  - `expectedThreeHalfNAFWeight k = (5 / 9) * k + 23 / 27 + O(2^(-k))` (`(5 / 9) * k + O(1)`,
    `@sageinline39`),
  - `varianceThreeHalfNAFWeight k = (44 / 243) * k + O(1)` (`@sageinline40`),
  - `covarianceThreeHalfNAFInput k = O(1)`.
* **Section 4.8**: Exact moments of standard binary expansions (`(1 / 2) * k`, `@sageinline41`)
  and classical Non-Adjacent Form expansions
  (`(1 / 3) * k + 4 / 9 - ((9 - (-1)^k) / 18) * (1 / 2)^k`, `@sageinline42`, Morain–Olivos 1990),
  equivalence of `absSignedTransducer` and `weightSignedTransducer`, and the main comparison
  theorem `1 / 3 < 1 / 2 < 5 / 9` and
  `expectedNAFWeight k < expectedBinaryWeight k < expectedThreeHalfNAFWeight k` for all `k ≥ 3`
  (`@sageinline43`).
-/

@[expose] public section

namespace Papers.arxiv_1404_7458

open scoped BigOperators Matrix Asymptotics

private theorem cast_real_le_of_rat {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) :=
  Rat.cast_le.mpr h

/-! ### Section 4.7: Uniform Asymptotic Moments (`5/9 k + O(1)`, `44/243 k + O(1)`, `Cov = O(1)`) -/

/-- Expected Hamming weight of `threeHalfNAFTransducer` under the uniform distribution on all
`2^k` binary input words of length `k` (Section 4.7, lines 1665–1673). -/
def expectedThreeHalfNAFWeight (k : ℕ) : ℚ :=
  (∑ f : Fin k → BitDigit,
    (hammingWeightExtended (threeHalfNAFTransducer.transduce (List.ofFn f)) : ℚ)) / (2 : ℚ) ^ k

/-- Variance of the Hamming weight of `threeHalfNAFTransducer` under the uniform distribution on
all `2^k` binary input words of length `k` (Section 4.7, lines 1675–1679). -/
def varianceThreeHalfNAFWeight (k : ℕ) : ℚ :=
  (∑ f : Fin k → BitDigit,
    ((hammingWeightExtended (threeHalfNAFTransducer.transduce (List.ofFn f)) : ℚ) -
      expectedThreeHalfNAFWeight k) ^ 2) / (2 : ℚ) ^ k

/-- Covariance of the output Hamming weight of `threeHalfNAFTransducer` and the input binary
Hamming weight on `{0, 1}^k` (Section 4.7, lines 1663–1666). -/
def covarianceThreeHalfNAFInput (k : ℕ) : ℚ :=
  (∑ f : Fin k → BitDigit,
    ((hammingWeightExtended (threeHalfNAFTransducer.transduce (List.ofFn f)) : ℚ) -
      expectedThreeHalfNAFWeight k) *
      ((hammingWeightBits (List.ofFn f) : ℚ) - (1 / 2 : ℚ) * k)) / (2 : ℚ) ^ k

/-- Integer numerators `9 * g₀(q)` of the first-order Poisson potential. -/
def g0Int (q : Fin 9) : ℤ :=
  match q.val with
  | 0 => -3
  | 1 => 3
  | 2 => 0
  | 3 => -3
  | 4 => 0
  | 5 => -8
  | 6 => 1
  | 7 => 3
  | _ => 1

/-- First-order Poisson potential solving `(I - P) g₀ = expectedOutputVec - (5 / 9) • 1` with
`g₀ 2 = 0` at start state `2`. -/
def poissonPotentialMean (q : Fin 9) : ℚ :=
  (g0Int q : ℚ) / 9

@[simp]
theorem poissonPotentialMean_two : poissonPotentialMean 2 = 0 := by
  unfold poissonPotentialMean
  have hg : g0Int 2 = 0 := rfl
  rw [hg]
  norm_num

/-- Centered output weight `wt_from(q, w) - (5 / 9) * k - g₀(q)` on length-`k` inputs. -/
def centeredWeightFrom (k : ℕ) (q : Fin 9) (w : List BitDigit) : ℚ :=
  (transducerOutSumFrom simplifiedWeightThreeHalfNAF q w : ℚ) -
    (5 / 9 : ℚ) * k - poissonPotentialMean q

/-- Single-step zero-mean martingale difference
`Δ(q, b) = sum(step_out(q, b)) + g₀(δ(q, b)) - g₀(q) - 5 / 9`. -/
def martingaleStepInc (q : Fin 9) (b : BitDigit) : ℚ :=
  (((simplifiedWeightThreeHalfNAF.step q b).2.map BitDigit.valNat).sum : ℚ) +
    poissonPotentialMean (simplifiedWeightThreeHalfNAF.step q b).1 -
    poissonPotentialMean q - 5 / 9

private def deltaInt (q : Fin 9) (b : BitDigit) : ℤ :=
  9 * (((simplifiedWeightThreeHalfNAF.step q b).2.map BitDigit.valNat).sum : ℤ) +
    g0Int (simplifiedWeightThreeHalfNAF.step q b).1 - g0Int q - 5

private theorem martingaleStepInc_eq_div_nine (q : Fin 9) (b : BitDigit) :
    martingaleStepInc q b = (deltaInt q b : ℚ) / 9 := by
  unfold martingaleStepInc poissonPotentialMean deltaInt
  generalize ((simplifiedWeightThreeHalfNAF.step q b).2.map BitDigit.valNat).sum = s
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
  ring

theorem martingaleStepInc_zero_sum_and_bound (q : Fin 9) :
    martingaleStepInc q .zero + martingaleStepInc q .one = 0 ∧
    |martingaleStepInc q .zero| ≤ 2 / 3 ∧
    |martingaleStepInc q .one| ≤ 2 / 3 := by
  have hint : deltaInt q .zero + deltaInt q .one = 0 ∧
      |deltaInt q .zero| ≤ 6 ∧ |deltaInt q .one| ≤ 6 := by
    revert q
    decide
  rw [martingaleStepInc_eq_div_nine, martingaleStepInc_eq_div_nine]
  have hsum : (deltaInt q .zero : ℚ) + (deltaInt q .one : ℚ) = 0 := by
    exact_mod_cast hint.1
  have hb0 : |(deltaInt q .zero : ℚ)| ≤ 6 := by
    rw [← Int.cast_abs]
    exact_mod_cast hint.2.1
  have hb1 : |(deltaInt q .one : ℚ)| ≤ 6 := by
    rw [← Int.cast_abs]
    exact_mod_cast hint.2.2
  refine ⟨by linarith, ?_, ?_⟩
  · rw [abs_div, show |(9 : ℚ)| = 9 by norm_num]
    linarith
  · rw [abs_div, show |(9 : ℚ)| = 9 by norm_num]
    linarith

theorem centeredWeightFrom_cons (k : ℕ) (q : Fin 9) (b : BitDigit) (ws : List BitDigit) :
    centeredWeightFrom (k + 1) q (b :: ws) =
      martingaleStepInc q b +
        centeredWeightFrom k (simplifiedWeightThreeHalfNAF.step q b).1 ws := by
  unfold centeredWeightFrom martingaleStepInc
  rw [transducerOutSumFrom_cons, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  ring

private def meanCenteredVec (k : ℕ) (q : Fin 9) : ℚ :=
  (∑ f : Fin k → BitDigit, centeredWeightFrom k q (List.ofFn f)) / (2 : ℚ) ^ k

private def r0Int (q : Fin 9) : ℤ :=
  9 * (simplifiedFinalSum q : ℤ) - g0Int q

private theorem meanCenteredVec_zero (q : Fin 9) :
    meanCenteredVec 0 q = (r0Int q : ℚ) / 9 := by
  unfold meanCenteredVec
  rw [sum_fin_zero_bitDigit (fun w => centeredWeightFrom 0 q w)]
  unfold centeredWeightFrom poissonPotentialMean r0Int
  rw [transducerOutSumFrom_nil, (simplifiedStepRow_spec q).2.2.2.2]
  push_cast
  ring

private theorem meanCenteredVec_succ (k : ℕ) (q : Fin 9) :
    meanCenteredVec (k + 1) q =
      (meanCenteredVec k (simplifiedWeightThreeHalfNAF.step q .zero).1 +
        meanCenteredVec k (simplifiedWeightThreeHalfNAF.step q .one).1) / 2 := by
  unfold meanCenteredVec
  rw [sum_fin_succ_bitDigit k (fun w => centeredWeightFrom (k + 1) q w)]
  simp only [centeredWeightFrom_cons, Finset.sum_add_distrib, sum_const_fin_bitDigit]
  have hzero := (martingaleStepInc_zero_sum_and_bound q).1
  have hmul0 : (2 : ℚ) ^ k * martingaleStepInc q .zero +
      (2 : ℚ) ^ k * martingaleStepInc q .one = 0 := by
    rw [← mul_add, hzero, mul_zero]
  rw [pow_succ]
  set s0 := ∑ g : Fin k → BitDigit,
    centeredWeightFrom k (simplifiedWeightThreeHalfNAF.step q .zero).1 (List.ofFn g)
  set s1 := ∑ g : Fin k → BitDigit,
    centeredWeightFrom k (simplifiedWeightThreeHalfNAF.step q .one).1 (List.ofFn g)
  have h2ne : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  field_simp [h2ne]
  linarith

private theorem meanCenteredVec_succ_eq_mulVec (k : ℕ) :
    meanCenteredVec (k + 1) = probTransitionMatrix *ᵥ meanCenteredVec k := by
  funext q
  rw [meanCenteredVec_succ, probTransitionMatrix_mulVec_apply]

/-- Integer numerators `27 * 2^m * (meanCenteredVec m q - 23 / 27)` for `m = 0..5`. -/
private def meanDevIntTable : Fin 6 → Fin 9 → ℤ
  | ⟨0, _⟩ => ![-14, -5, -23, 13, 31, 1, 28, -5, -26]
  | ⟨1, _⟩ => ![-31, 14, -22, 23, 32, -1, 26, -13, -28]
  | ⟨2, _⟩ => ![-14, -5, -23, 13, 31, -8, 19, -5, -8]
  | ⟨3, _⟩ => ![-13, 5, -31, 14, 23, -1, 26, 5, -28]
  | ⟨4, _⟩ => ![-23, 13, -32, 31, 22, 1, 28, -14, -26]
  | ⟨_, _⟩ => ![-13, 5, -31, 14, 23, 8, 8, 5, -19]

private theorem meanDevIntTable_props :
    (∀ q : Fin 9, 3 * r0Int q - 23 = meanDevIntTable 0 q) ∧
    (∀ (m : Fin 5) (q : Fin 9),
      meanDevIntTable m.succ q =
        meanDevIntTable m.castSucc (simplifiedWeightThreeHalfNAF.step q .zero).1 +
          meanDevIntTable m.castSucc (simplifiedWeightThreeHalfNAF.step q .one).1) ∧
    (∀ (m : Fin 6) (q : Fin 9), |meanDevIntTable m q| ≤ 32) ∧
    ∑ q : Fin 9, meanDevIntTable 0 q = 0 := by
  refine ⟨by decide, ?_, ?_, by decide⟩
  · intro m
    fin_cases m
    all_goals decide
  · intro m
    fin_cases m
    all_goals decide

private theorem meanCenteredVec_sub_const_geometric_bound (k : ℕ) (q : Fin 9) :
    |meanCenteredVec k q - 23 / 27| ≤ (32 / 27 : ℚ) * (1 / 2 : ℚ) ^ k := by
  let devVec : ℕ → Fin 9 → ℚ := fun m r => meanCenteredVec m r - 23 / 27
  have hdev0 : ∀ r : Fin 9, devVec 0 r = (meanDevIntTable 0 r : ℚ) / 27 := by
    intro r
    change meanCenteredVec 0 r - 23 / 27 = _
    rw [meanCenteredVec_zero, ← meanDevIntTable_props.1 r]
    push_cast
    ring
  have hdev0_sum : ∑ r : Fin 9, devVec 0 r = 0 := by
    simp only [hdev0, ← Finset.sum_div]
    have hs : (∑ r : Fin 9, (meanDevIntTable 0 r : ℚ)) = 0 := by
      rw [← Int.cast_sum, meanDevIntTable_props.2.2.2, Int.cast_zero]
    rw [hs, zero_div]
  have hdev_succ : ∀ m : ℕ, devVec (m + 1) = probTransitionMatrix *ᵥ devVec m := by
    intro m
    funext r
    change meanCenteredVec (m + 1) r - 23 / 27 =
      ∑ j : Fin 9, probTransitionMatrix r j * (meanCenteredVec m j - 23 / 27)
    rw [meanCenteredVec_succ_eq_mulVec m, Matrix.mulVec, dotProduct]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      probTransitionMatrix_doublyStochastic.2.1 r, one_mul]
  have hdev_pow : ∀ m : ℕ, devVec m = (probTransitionMatrix ^ m) *ᵥ devVec 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm => rw [hdev_succ, ihm, Matrix.mulVec_mulVec, ← pow_succ']
  have hdev_six : ∀ m : ℕ, devVec (m + 6) = (1 / 64 : ℚ) • devVec m := by
    intro m
    rw [hdev_pow (m + 6), pow_add, ← Matrix.mulVec_mulVec, probTransitionMatrix_pow_six]
    have h6 : ((1 / 64 : ℚ) • (1 : Matrix (Fin 9) (Fin 9) ℚ) +
        (7 / 64 : ℚ) • Matrix.of (fun _ _ => (1 : ℚ))) *ᵥ devVec 0 =
        (1 / 64 : ℚ) • devVec 0 := by
      funext r
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      dsimp only [Pi.add_apply, Pi.smul_apply]
      have hones : (Matrix.of (fun _ _ : Fin 9 => (1 : ℚ)) *ᵥ devVec 0) r =
          ∑ j : Fin 9, devVec 0 j := by
        simp [Matrix.mulVec, dotProduct]
      rw [hones, hdev0_sum, smul_zero, add_zero]
    rw [h6, Matrix.mulVec_smul, ← hdev_pow m]
  have htab : ∀ (m : ℕ) (hm : m < 6) (r : Fin 9),
      devVec m r = (meanDevIntTable ⟨m, hm⟩ r : ℚ) / (27 * (2 : ℚ) ^ m) := by
    intro m hm
    induction m with
    | zero =>
      intro r
      rw [pow_zero, mul_one]
      exact hdev0 r
    | succ m ihm =>
      have hm5 : m < 5 := by omega
      intro r
      have hst : devVec (m + 1) r =
          (devVec m (simplifiedWeightThreeHalfNAF.step r .zero).1 +
            devVec m (simplifiedWeightThreeHalfNAF.step r .one).1) / 2 := by
        change meanCenteredVec (m + 1) r - 23 / 27 = _
        rw [meanCenteredVec_succ]
        ring
      have hm6 : m < 6 := by omega
      rw [hst, ihm hm6, ihm hm6]
      have hidx : (⟨m + 1, hm⟩ : Fin 6) = Fin.succ ⟨m, hm5⟩ := rfl
      have hcast : (⟨m, hm6⟩ : Fin 6) = Fin.castSucc ⟨m, hm5⟩ := rfl
      rw [hidx, meanDevIntTable_props.2.1 ⟨m, hm5⟩ r, ← hcast, pow_succ, Int.cast_add]
      ring
  suffices ∀ m : ℕ, ∀ r : Fin 9, |devVec m r| ≤ (32 / 27 : ℚ) * (1 / 2 : ℚ) ^ m from this k q
  intro m
  induction m using Nat.strongRecOn with
  | ind m ihm =>
    by_cases hm : m < 6
    · intro r
      rw [htab m hm r, abs_div]
      have hnum : |(meanDevIntTable ⟨m, hm⟩ r : ℚ)| ≤ 32 := by
        rw [← Int.cast_abs]
        exact_mod_cast meanDevIntTable_props.2.2.1 ⟨m, hm⟩ r
      have hden_pos : (0 : ℚ) < 27 * (2 : ℚ) ^ m := by positivity
      rw [abs_of_pos hden_pos]
      calc |(meanDevIntTable ⟨m, hm⟩ r : ℚ)| / (27 * (2 : ℚ) ^ m)
          ≤ 32 / (27 * (2 : ℚ) ^ m) := div_le_div_of_nonneg_right hnum (le_of_lt hden_pos)
        _ = (32 / 27 : ℚ) * (1 / 2 : ℚ) ^ m := by
          rw [one_div, inv_pow]
          ring
    · intro r
      obtain ⟨t, rfl⟩ : ∃ t, m = t + 6 := ⟨m - 6, by omega⟩
      rw [hdev_six t, Pi.smul_apply, smul_eq_mul, abs_mul]
      have h64 : |(1 / 64 : ℚ)| = (1 / 2 : ℚ) ^ 6 := by norm_num
      rw [h64, pow_add]
      calc (1 / 2 : ℚ) ^ 6 * |devVec t r|
          ≤ (1 / 2 : ℚ) ^ 6 * ((32 / 27 : ℚ) * (1 / 2 : ℚ) ^ t) := by
            exact mul_le_mul_of_nonneg_left (ihm t (by omega) r) (by positivity)
        _ = (32 / 27 : ℚ) * ((1 / 2 : ℚ) ^ t * (1 / 2 : ℚ) ^ 6) := by ring

private theorem expectedThreeHalfNAFWeight_eq_add_meanCentered (k : ℕ) :
    expectedThreeHalfNAFWeight k = (5 / 9 : ℚ) * k + meanCenteredVec k 2 := by
  unfold expectedThreeHalfNAFWeight meanCenteredVec
  have hcongr : ∑ f : Fin k → BitDigit,
      (hammingWeightExtended (threeHalfNAFTransducer.transduce (List.ofFn f)) : ℚ) =
      ∑ f : Fin k → BitDigit,
        (centeredWeightFrom k 2 (List.ofFn f) + (5 / 9 : ℚ) * k) := by
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← (sum_valNat_simplifiedWeightThreeHalfNAF (List.ofFn f)).2]
    change (((simplifiedWeightThreeHalfNAF.transduceFrom 2 (List.ofFn f)).map
      BitDigit.valNat).sum : ℚ) =
      centeredWeightFrom k 2 (List.ofFn f) + (5 / 9 : ℚ) * k
    unfold centeredWeightFrom
    rw [poissonPotentialMean_two, transducerOutSumFrom_def]
    ring
  rw [hcongr, Finset.sum_add_distrib, sum_const_fin_bitDigit]
  have h2ne : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  field_simp [h2ne]
  ring

/-- **Section 4.7 Expectation Theorem (`@sageinline39`, `(5/9) k + O(1)`)**: for every input
length `k : ℕ`, the expected Hamming weight of `threeHalfNAFTransducer` on `{0, 1}^k` satisfies
both `(5 / 9) * k ≤ E[wt(T(w))] ≤ (5 / 9) * k + 2` and the sharp geometric second-order
asymptotic `|E[wt(T(w))] - ((5 / 9) * k + 23 / 27)| ≤ (32 / 27) * (1 / 2) ^ k`. -/
theorem expectedThreeHalfNAFWeight_second_order_bound (k : ℕ) :
    (5 / 9 : ℚ) * k ≤ expectedThreeHalfNAFWeight k ∧
    expectedThreeHalfNAFWeight k ≤ (5 / 9 : ℚ) * k + 2 ∧
    |expectedThreeHalfNAFWeight k - ((5 / 9 : ℚ) * k + 23 / 27)| ≤
      (32 / 27 : ℚ) * (1 / 2 : ℚ) ^ k := by
  have hgeom := meanCenteredVec_sub_const_geometric_bound k 2
  rw [expectedThreeHalfNAFWeight_eq_add_meanCentered k]
  have hdiff : (5 / 9 : ℚ) * k + meanCenteredVec k 2 - ((5 / 9 : ℚ) * k + 23 / 27) =
      meanCenteredVec k 2 - 23 / 27 := by ring
  rw [hdiff]
  have hub : meanCenteredVec k 2 ≤ 2 := by
    rcases k with _ | m
    · rw [meanCenteredVec_zero]
      have hr : r0Int 2 = 0 := rfl
      rw [hr]
      norm_num
    · have hpow_half : (1 / 2 : ℚ) ^ (m + 1) ≤ 1 / 2 := by
        rw [pow_succ]
        have hm1 : (1 / 2 : ℚ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have hle := (abs_le.mp hgeom).2
      linarith
  have hlb : 0 ≤ meanCenteredVec k 2 := by
    rcases k with _ | _ | m
    · rw [meanCenteredVec_zero]
      have hr : r0Int 2 = 0 := rfl
      rw [hr]
      norm_num
    · rw [meanCenteredVec_succ, meanCenteredVec_zero, meanCenteredVec_zero]
      have hst : r0Int (simplifiedWeightThreeHalfNAF.step 2 .zero).1 = 0 ∧
          r0Int (simplifiedWeightThreeHalfNAF.step 2 .one).1 = 8 := by decide
      rw [hst.1, hst.2]
      norm_num
    · have hpow_le : (1 / 2 : ℚ) ^ (m + 2) ≤ 1 / 4 := by
        rw [pow_add]
        have hm1 : (1 / 2 : ℚ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      have hge := (abs_le.mp hgeom).1
      linarith
  exact ⟨by linarith, by linarith, hgeom⟩

/-- `Asymptotics.IsBigO` formulation of `@sageinline39`:
`expectedThreeHalfNAFWeight k = (5 / 9) * k + O(1)` as `k → ∞`. -/
theorem expectedThreeHalfNAFWeight_isBigO :
    (fun k : ℕ => (expectedThreeHalfNAFWeight k : ℝ) - (5 / 9 : ℝ) * k) =O[Filter.atTop]
      (fun _ : ℕ => (1 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, Filter.Eventually.of_forall fun k => ?_⟩
  obtain ⟨hlb, hub, _⟩ := expectedThreeHalfNAFWeight_second_order_bound k
  have hlbR := cast_real_le_of_rat (show (0 : ℚ) ≤ expectedThreeHalfNAFWeight k - (5 / 9 : ℚ) * k
    by linarith)
  have hubR := cast_real_le_of_rat (show expectedThreeHalfNAFWeight k - (5 / 9 : ℚ) * k ≤ 2
    by linarith)
  push_cast at hlbR hubR
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one, abs_le]
  exact ⟨by linarith, hubR⟩

/-- Integer numerators `243 * g₂(q)` of the second-order variance Poisson potential. -/
def g2Int (q : Fin 9) : ℤ :=
  match q.val with
  | 0 => -18
  | 1 => -12
  | 2 => 0
  | 3 => -18
  | 4 => 0
  | 5 => -62
  | 6 => 58
  | 7 => -12
  | _ => 58

/-- Second-order Poisson potential solving
`(I - P) g₂ = (fun q => martingaleStepInc q .zero ^ 2 - 44 / 243)` with `g₂ 2 = 0`. -/
def poissonPotentialVar (q : Fin 9) : ℚ :=
  (g2Int q : ℚ) / 243

private theorem poissonPotentialVar_eq (q : Fin 9) :
    (martingaleStepInc q .zero ^ 2 + martingaleStepInc q .one ^ 2) / 2 +
      (poissonPotentialVar (simplifiedWeightThreeHalfNAF.step q .zero).1 +
        poissonPotentialVar (simplifiedWeightThreeHalfNAF.step q .one).1) / 2 =
      44 / 243 + poissonPotentialVar q := by
  have hint : 3 * (deltaInt q .zero ^ 2 + deltaInt q .one ^ 2) +
      (g2Int (simplifiedWeightThreeHalfNAF.step q .zero).1 +
        g2Int (simplifiedWeightThreeHalfNAF.step q .one).1) =
      88 + 2 * g2Int q := by
    revert q
    decide
  have hq : (3 * (deltaInt q .zero ^ 2 + deltaInt q .one ^ 2) +
      (g2Int (simplifiedWeightThreeHalfNAF.step q .zero).1 +
        g2Int (simplifiedWeightThreeHalfNAF.step q .one).1) : ℚ) =
      (88 + 2 * g2Int q : ℤ) := by
    exact_mod_cast hint
  push_cast at hq
  rw [martingaleStepInc_eq_div_nine, martingaleStepInc_eq_div_nine]
  unfold poissonPotentialVar
  linarith

private def sqCenteredVec (k : ℕ) (q : Fin 9) : ℚ :=
  (∑ f : Fin k → BitDigit, (centeredWeightFrom k q (List.ofFn f)) ^ 2) / (2 : ℚ) ^ k

private def varRemVec (k : ℕ) (q : Fin 9) : ℚ :=
  sqCenteredVec k q - (44 / 243 : ℚ) * k - poissonPotentialVar q

private theorem varRemVec_zero_bound (q : Fin 9) : |varRemVec 0 q| ≤ 4 := by
  have hint : |3 * r0Int q ^ 2 - g2Int q| ≤ 972 := by
    revert q
    decide
  have hq : |(3 * (r0Int q : ℚ) ^ 2 - (g2Int q : ℚ))| ≤ 972 := by
    have hcast : (|(3 * r0Int q ^ 2 - g2Int q : ℤ)| : ℚ) ≤ 972 := by exact_mod_cast hint
    simpa [Int.cast_abs] using hcast
  unfold varRemVec sqCenteredVec poissonPotentialVar
  rw [sum_fin_zero_bitDigit (fun w => (centeredWeightFrom 0 q w) ^ 2)]
  have hc0 : centeredWeightFrom 0 q [] = (r0Int q : ℚ) / 9 := by
    unfold centeredWeightFrom poissonPotentialMean r0Int
    rw [transducerOutSumFrom_nil, (simplifiedStepRow_spec q).2.2.2.2]
    push_cast
    ring
  rw [hc0]
  have hrew : ((r0Int q : ℚ) / 9) ^ 2 / (2 : ℚ) ^ 0 - (44 / 243 : ℚ) * (0 : ℕ) -
      (g2Int q : ℚ) / 243 = (3 * (r0Int q : ℚ) ^ 2 - (g2Int q : ℚ)) / 243 := by
    push_cast
    ring
  rw [hrew, abs_div, show |(243 : ℚ)| = 243 by norm_num]
  linarith

private theorem sqCenteredVec_succ (k : ℕ) (q : Fin 9) :
    sqCenteredVec (k + 1) q =
      (martingaleStepInc q .zero ^ 2 + martingaleStepInc q .one ^ 2) / 2 +
        (martingaleStepInc q .zero *
            meanCenteredVec k (simplifiedWeightThreeHalfNAF.step q .zero).1 +
          martingaleStepInc q .one *
            meanCenteredVec k (simplifiedWeightThreeHalfNAF.step q .one).1) +
        (sqCenteredVec k (simplifiedWeightThreeHalfNAF.step q .zero).1 +
          sqCenteredVec k (simplifiedWeightThreeHalfNAF.step q .one).1) / 2 := by
  unfold sqCenteredVec meanCenteredVec
  rw [sum_fin_succ_bitDigit k (fun w => (centeredWeightFrom (k + 1) q w) ^ 2)]
  let q0 := (simplifiedWeightThreeHalfNAF.step q .zero).1
  let q1 := (simplifiedWeightThreeHalfNAF.step q .one).1
  have hexp0 : ∑ g : Fin k → BitDigit, (centeredWeightFrom (k + 1) q (.zero :: List.ofFn g)) ^ 2 =
      (2 : ℚ) ^ k * martingaleStepInc q .zero ^ 2 +
        2 * martingaleStepInc q .zero *
          (∑ g : Fin k → BitDigit, centeredWeightFrom k q0 (List.ofFn g)) +
        ∑ g : Fin k → BitDigit, (centeredWeightFrom k q0 (List.ofFn g)) ^ 2 := by
    have hsq : ∀ g : Fin k → BitDigit,
        (centeredWeightFrom (k + 1) q (.zero :: List.ofFn g)) ^ 2 =
          martingaleStepInc q .zero ^ 2 +
            2 * martingaleStepInc q .zero * centeredWeightFrom k q0 (List.ofFn g) +
            (centeredWeightFrom k q0 (List.ofFn g)) ^ 2 := by
      intro g
      rw [centeredWeightFrom_cons]
      ring
    simp only [hsq, Finset.sum_add_distrib, sum_const_fin_bitDigit, ← Finset.mul_sum]
  have hexp1 : ∑ g : Fin k → BitDigit, (centeredWeightFrom (k + 1) q (.one :: List.ofFn g)) ^ 2 =
      (2 : ℚ) ^ k * martingaleStepInc q .one ^ 2 +
        2 * martingaleStepInc q .one *
          (∑ g : Fin k → BitDigit, centeredWeightFrom k q1 (List.ofFn g)) +
        ∑ g : Fin k → BitDigit, (centeredWeightFrom k q1 (List.ofFn g)) ^ 2 := by
    have hsq : ∀ g : Fin k → BitDigit,
        (centeredWeightFrom (k + 1) q (.one :: List.ofFn g)) ^ 2 =
          martingaleStepInc q .one ^ 2 +
            2 * martingaleStepInc q .one * centeredWeightFrom k q1 (List.ofFn g) +
            (centeredWeightFrom k q1 (List.ofFn g)) ^ 2 := by
      intro g
      rw [centeredWeightFrom_cons]
      ring
    simp only [hsq, Finset.sum_add_distrib, sum_const_fin_bitDigit, ← Finset.mul_sum]
  rw [hexp0, hexp1, pow_succ]
  have h2ne : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  field_simp [h2ne]
  ring

private theorem varRemVec_bound (k : ℕ) (q : Fin 9) :
    |varRemVec k q| ≤ 4 + (256 / 81 : ℚ) * (1 - (1 / 2 : ℚ) ^ k) := by
  induction k generalizing q with
  | zero =>
    simpa using varRemVec_zero_bound q
  | succ k ih =>
    let q0 := (simplifiedWeightThreeHalfNAF.step q .zero).1
    let q1 := (simplifiedWeightThreeHalfNAF.step q .one).1
    have hrec : varRemVec (k + 1) q =
        (varRemVec k q0 + varRemVec k q1) / 2 +
          martingaleStepInc q .zero *
            ((meanCenteredVec k q0 - 23 / 27) - (meanCenteredVec k q1 - 23 / 27)) := by
      unfold varRemVec
      rw [sqCenteredVec_succ, Nat.cast_add, Nat.cast_one]
      have hpv : (martingaleStepInc q .zero ^ 2 + martingaleStepInc q .one ^ 2) / 2 =
          44 / 243 + poissonPotentialVar q -
            (poissonPotentialVar q0 + poissonPotentialVar q1) / 2 := by
        linarith [poissonPotentialVar_eq q]
      have hd1 : martingaleStepInc q .one = -martingaleStepInc q .zero := by
        linarith [(martingaleStepInc_zero_sum_and_bound q).1]
      rw [hpv, hd1]
      change _ = (sqCenteredVec k q0 - (44 / 243 : ℚ) * k - poissonPotentialVar q0 +
          (sqCenteredVec k q1 - (44 / 243 : ℚ) * k - poissonPotentialVar q1)) / 2 +
        martingaleStepInc q .zero *
          ((meanCenteredVec k q0 - 23 / 27) - (meanCenteredVec k q1 - 23 / 27))
      ring
    rw [hrec]
    have havg : |(varRemVec k q0 + varRemVec k q1) / 2| ≤
        4 + (256 / 81 : ℚ) * (1 - (1 / 2 : ℚ) ^ k) := by
      have h0 := ih q0
      have h1 := ih q1
      rw [abs_div, show |(2 : ℚ)| = 2 by norm_num]
      have htri := abs_add_le (varRemVec k q0) (varRemVec k q1)
      linarith
    have herr : |martingaleStepInc q .zero *
        ((meanCenteredVec k q0 - 23 / 27) - (meanCenteredVec k q1 - 23 / 27))| ≤
        (128 / 81 : ℚ) * (1 / 2 : ℚ) ^ k := by
      rw [abs_mul]
      have hinc_b := (martingaleStepInc_zero_sum_and_bound q).2.1
      have hd0 := meanCenteredVec_sub_const_geometric_bound k q0
      have hd1 := meanCenteredVec_sub_const_geometric_bound k q1
      have hsub : |(meanCenteredVec k q0 - 23 / 27) - (meanCenteredVec k q1 - 23 / 27)| ≤
          (64 / 27 : ℚ) * (1 / 2 : ℚ) ^ k := by
        have htri := abs_sub (meanCenteredVec k q0 - 23 / 27) (meanCenteredVec k q1 - 23 / 27)
        linarith
      calc |martingaleStepInc q .zero| *
            |(meanCenteredVec k q0 - 23 / 27) - (meanCenteredVec k q1 - 23 / 27)|
          ≤ (2 / 3 : ℚ) * ((64 / 27 : ℚ) * (1 / 2 : ℚ) ^ k) := by
            exact mul_le_mul hinc_b hsub (abs_nonneg _) (by norm_num)
        _ = (128 / 81 : ℚ) * (1 / 2 : ℚ) ^ k := by ring
    have htri := abs_add_le ((varRemVec k q0 + varRemVec k q1) / 2)
      (martingaleStepInc q .zero *
        ((meanCenteredVec k q0 - 23 / 27) - (meanCenteredVec k q1 - 23 / 27)))
    rw [pow_succ]
    linarith

/-- **Section 4.7 Variance Theorem (`@sageinline40`, `(44/243) k + O(1)`)**: for every input
length `k : ℕ`, the variance of the Hamming weight of `threeHalfNAFTransducer` on `{0, 1}^k`
satisfies `|Var(wt(T(w))) - (44 / 243) * k| ≤ 904 / 81` and hence `(44 / 243) * k + O(1)`. -/
theorem varianceThreeHalfNAFWeight_bound_and_isBigO :
    (∀ k : ℕ, |varianceThreeHalfNAFWeight k - (44 / 243 : ℚ) * k| ≤ 904 / 81) ∧
    ((fun k : ℕ => (varianceThreeHalfNAFWeight k : ℝ) - (44 / 243 : ℝ) * k) =O[Filter.atTop]
      (fun _ : ℕ => (1 : ℝ))) := by
  have hbound : ∀ k : ℕ, |varianceThreeHalfNAFWeight k - (44 / 243 : ℚ) * k| ≤ 904 / 81 := by
    intro k
    have hvar_eq : varianceThreeHalfNAFWeight k =
        sqCenteredVec k 2 - (meanCenteredVec k 2) ^ 2 := by
      unfold varianceThreeHalfNAFWeight sqCenteredVec
      rw [expectedThreeHalfNAFWeight_eq_add_meanCentered k]
      have hterm : ∀ f : Fin k → BitDigit,
          ((hammingWeightExtended (threeHalfNAFTransducer.transduce (List.ofFn f)) : ℚ) -
            ((5 / 9 : ℚ) * k + meanCenteredVec k 2)) ^ 2 =
          (centeredWeightFrom k 2 (List.ofFn f)) ^ 2 -
            2 * meanCenteredVec k 2 * centeredWeightFrom k 2 (List.ofFn f) +
            (meanCenteredVec k 2) ^ 2 := by
        intro f
        rw [← (sum_valNat_simplifiedWeightThreeHalfNAF (List.ofFn f)).2]
        change ((((simplifiedWeightThreeHalfNAF.transduceFrom 2 (List.ofFn f)).map
          BitDigit.valNat).sum : ℚ) - ((5 / 9 : ℚ) * k + meanCenteredVec k 2)) ^ 2 = _
        unfold centeredWeightFrom
        rw [poissonPotentialMean_two, transducerOutSumFrom_def]
        ring
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_const_fin_bitDigit]
      unfold meanCenteredVec
      have h2ne : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      field_simp [h2ne]
      ring
    have hrem := varRemVec_bound k 2
    have hg2 : poissonPotentialVar 2 = 0 := by
      unfold poissonPotentialVar
      have hg : g2Int 2 = 0 := rfl
      rw [hg]
      norm_num
    unfold varRemVec at hrem
    rw [hg2, sub_zero] at hrem
    have hpow_nonneg : 0 ≤ (1 / 2 : ℚ) ^ k := by positivity
    have hrem_num : |sqCenteredVec k 2 - (44 / 243 : ℚ) * k| ≤ 580 / 81 := by linarith
    obtain ⟨hlb, hub, _⟩ := expectedThreeHalfNAFWeight_second_order_bound k
    rw [expectedThreeHalfNAFWeight_eq_add_meanCentered k] at hlb hub
    have hm0 : 0 ≤ meanCenteredVec k 2 := by linarith
    have hm2 : meanCenteredVec k 2 ≤ 2 := by linarith
    have hmsq : |(meanCenteredVec k 2) ^ 2| ≤ 4 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith
    rw [hvar_eq]
    have hsplit : sqCenteredVec k 2 - (meanCenteredVec k 2) ^ 2 - (44 / 243 : ℚ) * k =
        (sqCenteredVec k 2 - (44 / 243 : ℚ) * k) - (meanCenteredVec k 2) ^ 2 := by ring
    rw [hsplit]
    have htri := abs_sub (sqCenteredVec k 2 - (44 / 243 : ℚ) * k) ((meanCenteredVec k 2) ^ 2)
    linarith
  refine ⟨hbound, ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨(904 / 81 : ℝ), Filter.Eventually.of_forall fun k => ?_⟩
  have hR := cast_real_le_of_rat (hbound k)
  rw [Rat.cast_abs] at hR
  push_cast at hR
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]
  exact hR

/-! ### Section 4.8: Binary, Classical NAF, and `3/2`–`1/2`-NAF Comparison -/

private theorem hammingWeightBits_cons_valNat (b : BitDigit) (bs : List BitDigit) :
    hammingWeightBits (b :: bs) = b.valNat + hammingWeightBits bs := by
  change hammingWeightInt ((b :: bs).map BitDigit.toInt) =
    b.valNat + hammingWeightInt (bs.map BitDigit.toInt)
  rw [List.map_cons, hammingWeightInt_cons]
  cases b
  · rfl
  · rfl

/-- Expected Hamming weight of the standard binary expansion on `{0, 1}^k` (Section 4.8,
`@sageinline41`). -/
def expectedBinaryWeight (k : ℕ) : ℚ :=
  (∑ f : Fin k → BitDigit, (hammingWeightBits (List.ofFn f) : ℚ)) / (2 : ℚ) ^ k

/-- Variance of the Hamming weight of the standard binary expansion on `{0, 1}^k`. -/
def varianceBinaryWeight (k : ℕ) : ℚ :=
  (∑ f : Fin k → BitDigit,
    ((hammingWeightBits (List.ofFn f) : ℚ) - expectedBinaryWeight k) ^ 2) / (2 : ℚ) ^ k

/-- **Standard Binary Moments (`@sageinline41`)**: for every `k : ℕ`,
`expectedBinaryWeight k = (1 / 2) * k` and `varianceBinaryWeight k = (1 / 4) * k`. -/
theorem expectedBinaryWeight_and_variance_eq (k : ℕ) :
    expectedBinaryWeight k = (1 / 2 : ℚ) * k ∧
    varianceBinaryWeight k = (1 / 4 : ℚ) * k := by
  have hexp : ∀ m : ℕ, expectedBinaryWeight m = (1 / 2 : ℚ) * m := by
    intro m
    induction m with
    | zero =>
      unfold expectedBinaryWeight
      rw [sum_fin_zero_bitDigit (fun w => (hammingWeightBits w : ℚ))]
      have hw0 : hammingWeightBits [] = 0 := rfl
      rw [hw0]
      norm_num
    | succ m ihm =>
      unfold expectedBinaryWeight at ihm ⊢
      rw [sum_fin_succ_bitDigit m (fun w => (hammingWeightBits w : ℚ))]
      simp only [hammingWeightBits_cons_valNat, BitDigit.valNat_zero, BitDigit.valNat_one,
        zero_add, Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib, sum_const_fin_bitDigit]
      rw [pow_succ]
      have h2ne : (2 : ℚ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
      have hsum : ∑ g : Fin m → BitDigit, (hammingWeightBits (List.ofFn g) : ℚ) =
          (1 / 2 : ℚ) * m * (2 : ℚ) ^ m := (div_eq_iff h2ne).mp ihm
      rw [hsum]
      field_simp [h2ne]
      ring
  refine ⟨hexp k, ?_⟩
  induction k with
  | zero =>
    unfold varianceBinaryWeight
    rw [hexp 0,
      sum_fin_zero_bitDigit (fun w => ((hammingWeightBits w : ℚ) - (1 / 2 : ℚ) * ↑(0 : ℕ)) ^ 2)]
    have hw0 : hammingWeightBits [] = 0 := rfl
    rw [hw0]
    norm_num
  | succ k ih =>
    unfold varianceBinaryWeight at ih ⊢
    rw [hexp (k + 1)]
    rw [hexp k] at ih
    rw [sum_fin_succ_bitDigit k
      (fun w => ((hammingWeightBits w : ℚ) - (1 / 2 : ℚ) * ↑(k + 1)) ^ 2)]
    have h0 : ∀ g : Fin k → BitDigit,
        ((hammingWeightBits (.zero :: List.ofFn g) : ℚ) - (1 / 2 : ℚ) * ↑(k + 1)) ^ 2 =
          (1 / 4 : ℚ) - ((hammingWeightBits (List.ofFn g) : ℚ) - (1 / 2 : ℚ) * k) +
            ((hammingWeightBits (List.ofFn g) : ℚ) - (1 / 2 : ℚ) * k) ^ 2 := by
      intro g
      rw [hammingWeightBits_cons_valNat, BitDigit.valNat_zero, zero_add]
      push_cast
      ring
    have h1 : ∀ g : Fin k → BitDigit,
        ((hammingWeightBits (.one :: List.ofFn g) : ℚ) - (1 / 2 : ℚ) * ↑(k + 1)) ^ 2 =
          (1 / 4 : ℚ) + ((hammingWeightBits (List.ofFn g) : ℚ) - (1 / 2 : ℚ) * k) +
            ((hammingWeightBits (List.ofFn g) : ℚ) - (1 / 2 : ℚ) * k) ^ 2 := by
      intro g
      rw [hammingWeightBits_cons_valNat, BitDigit.valNat_one]
      push_cast
      ring
    simp only [h0, h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_const_fin_bitDigit]
    have h2ne : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have hvar_sum : ∑ g : Fin k → BitDigit,
        ((hammingWeightBits (List.ofFn g) : ℚ) - (1 / 2 : ℚ) * k) ^ 2 =
        (1 / 4 : ℚ) * k * (2 : ℚ) ^ k := (div_eq_iff h2ne).mp ih
    rw [hvar_sum, pow_succ, Nat.cast_add, Nat.cast_one]
    field_simp [h2ne]
    ring

/-- Integer numerators `189 * g_cov(q)` of the input-output covariance Poisson potential. -/
def gCovInt (q : Fin 9) : ℤ :=
  match q.val with
  | 0 => -39
  | 1 => -108
  | 2 => 0
  | 3 => -171
  | 4 => -210
  | 5 => -105
  | 6 => -219
  | 7 => -102
  | _ => 9

/-- Input-output covariance potential solving `(I - P) g_cov = -1 / 2 • Δ(·, 0)` with
`g_cov 2 = 0`. -/
def poissonPotentialCov (q : Fin 9) : ℚ :=
  (gCovInt q : ℚ) / 189

private theorem poissonPotentialCov_eq (q : Fin 9) :
    (martingaleStepInc q .zero * (-1 / 2 : ℚ) + martingaleStepInc q .one * (1 / 2 : ℚ)) / 2 +
      (poissonPotentialCov (simplifiedWeightThreeHalfNAF.step q .zero).1 +
        poissonPotentialCov (simplifiedWeightThreeHalfNAF.step q .one).1) / 2 =
      poissonPotentialCov q := by
  have hint : 21 * (deltaInt q .one - deltaInt q .zero) +
      2 * (gCovInt (simplifiedWeightThreeHalfNAF.step q .zero).1 +
        gCovInt (simplifiedWeightThreeHalfNAF.step q .one).1) =
      4 * gCovInt q := by
    revert q
    decide
  have hq : (21 * (deltaInt q .one - deltaInt q .zero) +
      2 * (gCovInt (simplifiedWeightThreeHalfNAF.step q .zero).1 +
        gCovInt (simplifiedWeightThreeHalfNAF.step q .one).1) : ℚ) =
      (4 * gCovInt q : ℤ) := by
    exact_mod_cast hint
  push_cast at hq
  rw [martingaleStepInc_eq_div_nine, martingaleStepInc_eq_div_nine]
  unfold poissonPotentialCov
  linarith

private def covCenteredVec (k : ℕ) (q : Fin 9) : ℚ :=
  (∑ f : Fin k → BitDigit,
    centeredWeightFrom k q (List.ofFn f) *
      ((hammingWeightBits (List.ofFn f) : ℚ) - (1 / 2 : ℚ) * k)) / (2 : ℚ) ^ k

private def covRemVec (k : ℕ) (q : Fin 9) : ℚ :=
  covCenteredVec k q - poissonPotentialCov q

private theorem sum_centered_binary_eq_zero (k : ℕ) :
    ∑ g : Fin k → BitDigit, ((hammingWeightBits (List.ofFn g) : ℚ) - (1 / 2 : ℚ) * k) = 0 := by
  rw [Finset.sum_sub_distrib, sum_const_fin_bitDigit]
  have h2ne : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hexp := (div_eq_iff h2ne).mp (expectedBinaryWeight_and_variance_eq k).1
  linarith

private theorem covCenteredVec_succ (k : ℕ) (q : Fin 9) :
    covCenteredVec (k + 1) q =
      (martingaleStepInc q .zero * (-1 / 2 : ℚ) + martingaleStepInc q .one * (1 / 2 : ℚ)) / 2 +
        (1 / 4 : ℚ) * (meanCenteredVec k (simplifiedWeightThreeHalfNAF.step q .one).1 -
          meanCenteredVec k (simplifiedWeightThreeHalfNAF.step q .zero).1) +
        (covCenteredVec k (simplifiedWeightThreeHalfNAF.step q .zero).1 +
          covCenteredVec k (simplifiedWeightThreeHalfNAF.step q .one).1) / 2 := by
  unfold covCenteredVec meanCenteredVec
  rw [sum_fin_succ_bitDigit k
    (fun w => centeredWeightFrom (k + 1) q w *
      ((hammingWeightBits w : ℚ) - (1 / 2 : ℚ) * ↑(k + 1)))]
  let q0 := (simplifiedWeightThreeHalfNAF.step q .zero).1
  let q1 := (simplifiedWeightThreeHalfNAF.step q .one).1
  have h0 : ∑ g : Fin k → BitDigit,
      centeredWeightFrom (k + 1) q (.zero :: List.ofFn g) *
          ((hammingWeightBits (.zero :: List.ofFn g) : ℚ) - (1 / 2 : ℚ) * ↑(k + 1)) =
        (2 : ℚ) ^ k * (martingaleStepInc q .zero * (-1 / 2 : ℚ)) -
          (1 / 2 : ℚ) * (∑ g : Fin k → BitDigit, centeredWeightFrom k q0 (List.ofFn g)) +
          ∑ g : Fin k → BitDigit,
            centeredWeightFrom k q0 (List.ofFn g) *
              ((hammingWeightBits (List.ofFn g) : ℚ) - (1 / 2 : ℚ) * k) := by
    have hpt : ∀ g : Fin k → BitDigit,
        centeredWeightFrom (k + 1) q (.zero :: List.ofFn g) *
            ((hammingWeightBits (.zero :: List.ofFn g) : ℚ) - (1 / 2 : ℚ) * ↑(k + 1)) =
          martingaleStepInc q .zero * (-1 / 2 : ℚ) +
            martingaleStepInc q .zero *
              ((hammingWeightBits (List.ofFn g) : ℚ) - (1 / 2 : ℚ) * k) +
            (-1 / 2 : ℚ) * centeredWeightFrom k q0 (List.ofFn g) +
            centeredWeightFrom k q0 (List.ofFn g) *
              ((hammingWeightBits (List.ofFn g) : ℚ) - (1 / 2 : ℚ) * k) := by
      intro g
      rw [centeredWeightFrom_cons, hammingWeightBits_cons_valNat, BitDigit.valNat_zero, zero_add]
      push_cast
      ring
    simp only [hpt, Finset.sum_add_distrib, sum_const_fin_bitDigit, ← Finset.mul_sum]
    rw [sum_centered_binary_eq_zero]
    ring
  have h1 : ∑ g : Fin k → BitDigit,
      centeredWeightFrom (k + 1) q (.one :: List.ofFn g) *
          ((hammingWeightBits (.one :: List.ofFn g) : ℚ) - (1 / 2 : ℚ) * ↑(k + 1)) =
        (2 : ℚ) ^ k * (martingaleStepInc q .one * (1 / 2 : ℚ)) +
          (1 / 2 : ℚ) * (∑ g : Fin k → BitDigit, centeredWeightFrom k q1 (List.ofFn g)) +
          ∑ g : Fin k → BitDigit,
            centeredWeightFrom k q1 (List.ofFn g) *
              ((hammingWeightBits (List.ofFn g) : ℚ) - (1 / 2 : ℚ) * k) := by
    have hpt : ∀ g : Fin k → BitDigit,
        centeredWeightFrom (k + 1) q (.one :: List.ofFn g) *
            ((hammingWeightBits (.one :: List.ofFn g) : ℚ) - (1 / 2 : ℚ) * ↑(k + 1)) =
          martingaleStepInc q .one * (1 / 2 : ℚ) +
            martingaleStepInc q .one *
              ((hammingWeightBits (List.ofFn g) : ℚ) - (1 / 2 : ℚ) * k) +
            (1 / 2 : ℚ) * centeredWeightFrom k q1 (List.ofFn g) +
            centeredWeightFrom k q1 (List.ofFn g) *
              ((hammingWeightBits (List.ofFn g) : ℚ) - (1 / 2 : ℚ) * k) := by
      intro g
      rw [centeredWeightFrom_cons, hammingWeightBits_cons_valNat, BitDigit.valNat_one]
      push_cast
      ring
    simp only [hpt, Finset.sum_add_distrib, sum_const_fin_bitDigit, ← Finset.mul_sum]
    rw [sum_centered_binary_eq_zero]
    ring
  rw [h0, h1, pow_succ]
  have h2ne : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  field_simp [h2ne]
  ring

private theorem covRemVec_bound (k : ℕ) (q : Fin 9) :
    |covRemVec k q| ≤ (73 / 63 : ℚ) + (32 / 27 : ℚ) * (1 - (1 / 2 : ℚ) ^ k) := by
  induction k generalizing q with
  | zero =>
    have hint : |gCovInt q| ≤ 219 := by
      revert q
      decide
    have hq : |(gCovInt q : ℚ)| ≤ 219 := by
      rw [← Int.cast_abs]
      exact_mod_cast hint
    unfold covRemVec covCenteredVec poissonPotentialCov
    rw [sum_fin_zero_bitDigit
      (fun w => centeredWeightFrom 0 q w * ((hammingWeightBits w : ℚ) - (1 / 2 : ℚ) * ↑(0 : ℕ)))]
    have hwt0 : hammingWeightBits [] = 0 := rfl
    rw [hwt0]
    simp only [Nat.cast_zero, mul_zero, sub_self, zero_div, zero_sub, abs_neg, pow_zero, add_zero]
    rw [abs_div, show |(189 : ℚ)| = 189 by norm_num]
    linarith
  | succ k ih =>
    let q0 := (simplifiedWeightThreeHalfNAF.step q .zero).1
    let q1 := (simplifiedWeightThreeHalfNAF.step q .one).1
    have hrec : covRemVec (k + 1) q =
        (covRemVec k q0 + covRemVec k q1) / 2 +
          (1 / 4 : ℚ) * ((meanCenteredVec k q1 - 23 / 27) - (meanCenteredVec k q0 - 23 / 27)) := by
      unfold covRemVec
      rw [covCenteredVec_succ]
      have hpc := poissonPotentialCov_eq q
      change _ = (covCenteredVec k q0 - poissonPotentialCov q0 +
          (covCenteredVec k q1 - poissonPotentialCov q1)) / 2 +
        (1 / 4 : ℚ) * ((meanCenteredVec k q1 - 23 / 27) - (meanCenteredVec k q0 - 23 / 27))
      linarith
    rw [hrec]
    have havg : |(covRemVec k q0 + covRemVec k q1) / 2| ≤
        (73 / 63 : ℚ) + (32 / 27 : ℚ) * (1 - (1 / 2 : ℚ) ^ k) := by
      have h0 := ih q0
      have h1 := ih q1
      rw [abs_div, show |(2 : ℚ)| = 2 by norm_num]
      have htri := abs_add_le (covRemVec k q0) (covRemVec k q1)
      linarith
    have herr : |(1 / 4 : ℚ) *
        ((meanCenteredVec k q1 - 23 / 27) - (meanCenteredVec k q0 - 23 / 27))| ≤
        (16 / 27 : ℚ) * (1 / 2 : ℚ) ^ k := by
      rw [abs_mul, show |(1 / 4 : ℚ)| = 1 / 4 by norm_num]
      have hd0 := meanCenteredVec_sub_const_geometric_bound k q0
      have hd1 := meanCenteredVec_sub_const_geometric_bound k q1
      have htri := abs_sub (meanCenteredVec k q1 - 23 / 27) (meanCenteredVec k q0 - 23 / 27)
      linarith
    have htri := abs_add_le ((covRemVec k q0 + covRemVec k q1) / 2)
      ((1 / 4 : ℚ) * ((meanCenteredVec k q1 - 23 / 27) - (meanCenteredVec k q0 - 23 / 27)))
    rw [pow_succ]
    linarith

/-- **Section 4.7 Input-Output Covariance Theorem** (lines 1663–1666): the covariance of the
output weight of `threeHalfNAFTransducer` and the input weight on `{0, 1}^k` has zero linear
growth rate (`|Cov| ≤ 443 / 189` for all `k : ℕ`, i.e., `0 * k + O(1)`). -/
theorem covarianceThreeHalfNAFInput_bound_and_isBigO :
    (∀ k : ℕ, |covarianceThreeHalfNAFInput k| ≤ 443 / 189) ∧
    ((fun k : ℕ => (covarianceThreeHalfNAFInput k : ℝ)) =O[Filter.atTop]
      (fun _ : ℕ => (1 : ℝ))) := by
  have hbound : ∀ k : ℕ, |covarianceThreeHalfNAFInput k| ≤ 443 / 189 := by
    intro k
    have heq : covarianceThreeHalfNAFInput k = covCenteredVec k 2 := by
      unfold covarianceThreeHalfNAFInput covCenteredVec
      rw [expectedThreeHalfNAFWeight_eq_add_meanCentered k]
      have hsum_eq : ∑ f : Fin k → BitDigit,
          ((hammingWeightExtended (threeHalfNAFTransducer.transduce (List.ofFn f)) : ℚ) -
            ((5 / 9 : ℚ) * k + meanCenteredVec k 2)) *
            ((hammingWeightBits (List.ofFn f) : ℚ) - (1 / 2 : ℚ) * k) =
          (∑ f : Fin k → BitDigit,
            centeredWeightFrom k 2 (List.ofFn f) *
              ((hammingWeightBits (List.ofFn f) : ℚ) - (1 / 2 : ℚ) * k)) -
            meanCenteredVec k 2 *
              ∑ f : Fin k → BitDigit,
                ((hammingWeightBits (List.ofFn f) : ℚ) - (1 / 2 : ℚ) * k) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [← (sum_valNat_simplifiedWeightThreeHalfNAF (List.ofFn f)).2]
        change ((((simplifiedWeightThreeHalfNAF.transduceFrom 2 (List.ofFn f)).map
          BitDigit.valNat).sum : ℚ) - ((5 / 9 : ℚ) * k + meanCenteredVec k 2)) * _ = _
        unfold centeredWeightFrom
        rw [poissonPotentialMean_two, transducerOutSumFrom_def]
        ring
      rw [hsum_eq, sum_centered_binary_eq_zero, mul_zero, sub_zero]
    rw [heq]
    have hrem := covRemVec_bound k 2
    unfold covRemVec at hrem
    have hgc : poissonPotentialCov 2 = 0 := by
      unfold poissonPotentialCov
      have hg : gCovInt 2 = 0 := rfl
      rw [hg]
      norm_num
    rw [hgc, sub_zero] at hrem
    have hpow_nonneg : 0 ≤ (1 / 2 : ℚ) ^ k := by positivity
    linarith
  refine ⟨hbound, ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨(443 / 189 : ℝ), Filter.Eventually.of_forall fun k => ?_⟩
  have hR := cast_real_le_of_rat (hbound k)
  rw [Rat.cast_abs] at hR
  push_cast at hR
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]
  exact hR

/-- One-state Hamming-weight transducer `Weight` on `{-1, 0, 1}` (Section 4.8, line 1717). -/
def weightSignedTransducer : SubseqTransducer SignedBit BitDigit Unit :=
  mapSubseqTransducer (fun d => if d = .zero then .zero else .one)

/-- Prebuilt absolute-value transducer `Abs = transducers.abs([-1, 0, 1])` (Section 4.8,
line 1726). -/
def absSignedTransducer : SubseqTransducer SignedBit BitDigit Unit :=
  mapSubseqTransducer SignedBit.absBit

/-- **Section 4.8 Identity (`Abs == Weight` on `{-1, 0, 1}`, lines 1723–1728)**:
`absSignedTransducer` and `weightSignedTransducer` are identical, and composing either with
`naf3Subseq` sums to `hammingWeightSigned (naf3Subseq.transduce w)`. -/
theorem absSignedTransducer_eq_weightSignedTransducer :
    absSignedTransducer = weightSignedTransducer ∧
    ∀ w : List BitDigit,
      (((weightSignedTransducer.comp naf3Subseq).transduce w).map BitDigit.valNat).sum =
        hammingWeightSigned (naf3Subseq.transduce w) := by
  have heq : absSignedTransducer = weightSignedTransducer := by
    have hfn : SignedBit.absBit = (fun d : SignedBit => if d = .zero then .zero else .one) := by
      funext d
      cases d
      · rfl
      · rfl
      · rfl
    exact congrArg mapSubseqTransducer hfn
  refine ⟨heq, fun w => ?_⟩
  rw [SubseqTransducer.transduce_comp]
  unfold weightSignedTransducer
  rw [transduce_mapSubseqTransducer]
  induction naf3Subseq.transduce w with
  | nil => rfl
  | cons d ds ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, hammingWeightSigned_cons, ih]
    cases d
    · rfl
    · rfl
    · rfl

/-- Expected Hamming weight of the classical Non-Adjacent Form (`Weight(NAF)`) on `{0, 1}^k`
(Section 4.8, `@sageinline42`, Morain–Olivos 1990). -/
def expectedNAFWeight (k : ℕ) : ℚ :=
  (∑ f : Fin k → BitDigit,
    (hammingWeightSigned (naf3Subseq.transduce (List.ofFn f)) : ℚ)) / (2 : ℚ) ^ k

private def nafMeanFrom (k : ℕ) (q : Fin 3) : ℚ :=
  (∑ f : Fin k → BitDigit,
    (hammingWeightSigned (naf3Subseq.transduceFrom q (List.ofFn f)) : ℚ)) / (2 : ℚ) ^ k

private theorem nafMeanFrom_closed_form (k : ℕ) :
    nafMeanFrom k 0 = (1 / 3 : ℚ) * k + 4 / 9 - ((9 - (-1 : ℚ) ^ k) / 18) * (1 / 2 : ℚ) ^ k ∧
    nafMeanFrom k 1 = (1 / 3 : ℚ) * k + 10 / 9 - (1 / 9 : ℚ) * (-1 : ℚ) ^ k * (1 / 2 : ℚ) ^ k ∧
    nafMeanFrom k 2 = (1 / 3 : ℚ) * k + 4 / 9 + ((9 + (-1 : ℚ) ^ k) / 18) * (1 / 2 : ℚ) ^ k := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · unfold nafMeanFrom
      rw [sum_fin_zero_bitDigit (fun w => (hammingWeightSigned (naf3Subseq.transduceFrom 0 w) : ℚ)),
        SubseqTransducer.transduceFrom_nil]
      have hf : hammingWeightSigned (naf3Subseq.finalOut 0) = 0 := rfl
      rw [hf]
      norm_num
    · unfold nafMeanFrom
      rw [sum_fin_zero_bitDigit (fun w => (hammingWeightSigned (naf3Subseq.transduceFrom 1 w) : ℚ)),
        SubseqTransducer.transduceFrom_nil]
      have hf : hammingWeightSigned (naf3Subseq.finalOut 1) = 1 := rfl
      rw [hf]
      norm_num
    · unfold nafMeanFrom
      rw [sum_fin_zero_bitDigit (fun w => (hammingWeightSigned (naf3Subseq.transduceFrom 2 w) : ℚ)),
        SubseqTransducer.transduceFrom_nil]
      have hf : hammingWeightSigned (naf3Subseq.finalOut 2) = 1 := rfl
      rw [hf]
      norm_num
  | succ k ih =>
    have hrec : ∀ q : Fin 3,
        nafMeanFrom (k + 1) q =
          ((hammingWeightSigned (naf3Subseq.step q .zero).2 : ℚ) +
            (hammingWeightSigned (naf3Subseq.step q .one).2 : ℚ)) / 2 +
            (nafMeanFrom k (naf3Subseq.step q .zero).1 +
              nafMeanFrom k (naf3Subseq.step q .one).1) / 2 := by
      intro q
      unfold nafMeanFrom
      rw [sum_fin_succ_bitDigit k
        (fun w => (hammingWeightSigned (naf3Subseq.transduceFrom q w) : ℚ))]
      simp only [SubseqTransducer.transduceFrom_cons, hammingWeightSigned_append, Nat.cast_add,
        Finset.sum_add_distrib, sum_const_fin_bitDigit]
      rw [pow_succ]
      have h2ne : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      field_simp [h2ne]
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hrec 0]
      have hst : naf3Subseq.step 0 .zero = (0, [.zero]) ∧
          naf3Subseq.step 0 .one = (1, [.zero]) := ⟨rfl, rfl⟩
      rw [hst.1, hst.2]
      have hw0 : hammingWeightSigned [.zero] = 0 := rfl
      rw [hw0, ih.1, ih.2.1, Nat.cast_add, Nat.cast_one, pow_succ, pow_succ]
      ring
    · rw [hrec 1]
      have hst : naf3Subseq.step 1 .zero = (0, [.posOne]) ∧
          naf3Subseq.step 1 .one = (2, [.negOne]) := ⟨rfl, rfl⟩
      rw [hst.1, hst.2]
      have hwpos : hammingWeightSigned [.posOne] = 1 := rfl
      have hwneg : hammingWeightSigned [.negOne] = 1 := rfl
      rw [hwpos, hwneg, ih.1, ih.2.2, Nat.cast_add, Nat.cast_one, pow_succ, pow_succ]
      ring
    · rw [hrec 2]
      have hst : naf3Subseq.step 2 .zero = (1, [.zero]) ∧
          naf3Subseq.step 2 .one = (2, [.zero]) := ⟨rfl, rfl⟩
      rw [hst.1, hst.2]
      have hw0 : hammingWeightSigned [.zero] = 0 := rfl
      rw [hw0, ih.2.1, ih.2.2, Nat.cast_add, Nat.cast_one, pow_succ, pow_succ]
      ring

/-- **Section 4.8 Classical NAF Expectation Theorem (`@sageinline42`, `(1/3) k + O(1)`,
Morain–Olivos 1990)**: `expectedNAFWeight k` equals
`(1 / 3) * k + 4 / 9 - ((9 - (-1)^k) / 18) * (1 / 2)^k`, lies strictly in
`[(1 / 3) * k, (1 / 3) * k + 4 / 9)`, and satisfies `expectedNAFWeight k = (1 / 3) * k + O(1)`. -/
theorem expectedNAFWeight_closed_form_and_isBigO :
    (∀ k : ℕ, expectedNAFWeight k =
      (1 / 3 : ℚ) * k + 4 / 9 - ((9 - (-1 : ℚ) ^ k) / 18) * (1 / 2 : ℚ) ^ k) ∧
    (∀ k : ℕ, (1 / 3 : ℚ) * k ≤ expectedNAFWeight k ∧
      expectedNAFWeight k < (1 / 3 : ℚ) * k + 4 / 9) ∧
    ((fun k : ℕ => (expectedNAFWeight k : ℝ) - (1 / 3 : ℝ) * k) =O[Filter.atTop]
      (fun _ : ℕ => (1 : ℝ))) := by
  have hcf : ∀ k : ℕ, expectedNAFWeight k =
      (1 / 3 : ℚ) * k + 4 / 9 - ((9 - (-1 : ℚ) ^ k) / 18) * (1 / 2 : ℚ) ^ k := by
    intro k
    exact (nafMeanFrom_closed_form k).1
  have hbnd : ∀ k : ℕ, (1 / 3 : ℚ) * k ≤ expectedNAFWeight k ∧
      expectedNAFWeight k < (1 / 3 : ℚ) * k + 4 / 9 := by
    intro k
    rw [hcf k]
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have heven : (-1 : ℚ) ^ (2 * m) = 1 := Even.neg_one_pow ⟨m, by ring⟩
      rw [heven]
      have hpos : 0 < (1 / 2 : ℚ) ^ (2 * m) := by positivity
      have hle1 : (1 / 2 : ℚ) ^ (2 * m) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact ⟨by linarith, by linarith⟩
    · have hodd : (-1 : ℚ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
      rw [hodd]
      have hpos : 0 < (1 / 2 : ℚ) ^ (2 * m + 1) := by positivity
      have hle_half : (1 / 2 : ℚ) ^ (2 * m + 1) ≤ 1 / 2 := by
        rw [pow_succ]
        have hle1 : (1 / 2 : ℚ) ^ (2 * m) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      exact ⟨by linarith, by linarith⟩
  refine ⟨hcf, hbnd, ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨(4 / 9 : ℝ), Filter.Eventually.of_forall fun k => ?_⟩
  obtain ⟨hlb, hub⟩ := hbnd k
  have hlbR := cast_real_le_of_rat (show (0 : ℚ) ≤ expectedNAFWeight k - (1 / 3 : ℚ) * k
    by linarith)
  have hubR := cast_real_le_of_rat (show expectedNAFWeight k - (1 / 3 : ℚ) * k ≤ 4 / 9
    by linarith)
  push_cast at hlbR hubR
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one, abs_le]
  exact ⟨by linarith, hubR⟩

/-- **Main Hamming-Weight Comparison Theorem** (Section 4.8, `@sageinline41`–`@sageinline43`,
lines 1703–1736):
1. Asymptotic densities satisfy `1 / 3 < 1 / 2 < 5 / 9`;
2. For all `k ≥ 1`, `expectedNAFWeight k ≤ expectedBinaryWeight k < expectedThreeHalfNAFWeight k`;
3. For all `k ≥ 3`, `expectedNAFWeight k < expectedBinaryWeight k < expectedThreeHalfNAFWeight k`
   (the `3/2`–`1/2`-non-adjacent form is strictly heavier on average than both standard binary
   and classical NAF). -/
theorem section48_hamming_weight_comparison :
    ((1 / 3 : ℚ) < 1 / 2 ∧ (1 / 2 : ℚ) < 5 / 9) ∧
    (∀ k : ℕ, 1 ≤ k →
      expectedNAFWeight k ≤ expectedBinaryWeight k ∧
      expectedBinaryWeight k < expectedThreeHalfNAFWeight k) ∧
    (∀ k : ℕ, 3 ≤ k →
      expectedNAFWeight k < expectedBinaryWeight k ∧
      expectedBinaryWeight k < expectedThreeHalfNAFWeight k) := by
  have hlt3 : ∀ k : ℕ, 3 ≤ k →
      expectedNAFWeight k < expectedBinaryWeight k ∧
      expectedBinaryWeight k < expectedThreeHalfNAFWeight k := by
    intro k hk3
    rw [(expectedBinaryWeight_and_variance_eq k).1]
    have hnaf_ub := (expectedNAFWeight_closed_form_and_isBigO.2.1 k).2
    have h32_lb := (expectedThreeHalfNAFWeight_second_order_bound k).1
    have h_k3 : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk3
    exact ⟨by linarith, by linarith⟩
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, hlt3⟩
  intro k hk1
  by_cases hk3 : 3 ≤ k
  · exact ⟨le_of_lt (hlt3 k hk3).1, (hlt3 k hk3).2⟩
  · by_cases hk2 : k = 2
    · subst hk2
      rw [(expectedBinaryWeight_and_variance_eq 2).1,
        expectedNAFWeight_closed_form_and_isBigO.1 2]
      have h32_lb := (expectedThreeHalfNAFWeight_second_order_bound 2).1
      norm_num at h32_lb
      refine ⟨by norm_num, ?_⟩
      have hb2 : (1 / 2 : ℚ) * (2 : ℕ) = 1 := by norm_num
      rw [hb2]
      linarith
    · have hk_eq : k = 1 := by omega
      subst hk_eq
      rw [(expectedBinaryWeight_and_variance_eq 1).1,
        expectedNAFWeight_closed_form_and_isBigO.1 1,
        expectedThreeHalfNAFWeight_eq_add_meanCentered 1,
        meanCenteredVec_succ, meanCenteredVec_zero, meanCenteredVec_zero]
      have hst : r0Int (simplifiedWeightThreeHalfNAF.step 2 .zero).1 = 0 ∧
          r0Int (simplifiedWeightThreeHalfNAF.step 2 .one).1 = 8 := by decide
      rw [hst.1, hst.2]
      exact ⟨by norm_num, by norm_num⟩

/-! ### Non-vacuity witness -/

/-- Non-vacuity witness instantiating the Markov stationary density, exact finite-length
expectations (`k = 2`), and strict comparison inequalities of Sections 4.6–4.8. -/
theorem witness_section4_asymptotic_moments :
    stationaryVec ⬝ᵥ expectedOutputVec = 5 / 9 ∧
    expectedNAFWeight 2 = 1 ∧
    expectedBinaryWeight 2 = 1 ∧
    expectedNAFWeight 3 < expectedBinaryWeight 3 ∧
    expectedBinaryWeight 3 < expectedThreeHalfNAFWeight 3 := by
  refine ⟨derivative_section46AdjacencyMatrix_density.2, ?_, ?_, ?_, ?_⟩
  · rw [expectedNAFWeight_closed_form_and_isBigO.1 2]
    norm_num
  · rw [(expectedBinaryWeight_and_variance_eq 2).1]
    norm_num
  · exact (section48_hamming_weight_comparison.2.2 3 (by omega)).1
  · exact (section48_hamming_weight_comparison.2.2 3 (by omega)).2

end Papers.arxiv_1404_7458
