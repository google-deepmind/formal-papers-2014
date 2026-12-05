module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sariel Har-Peled, "Low Rank Matrix
   Approximation in Linear Time", arXiv:1410.8802, https://arxiv.org/abs/1410.8802. Original
   paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_1410_8802.Defs

import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Weighted $(s, \mathcal{F})$-Sampling and Adaptive Approximation (`arXiv:1410.8802`)

This module formalizes Section 2.2 (`\lemlab{weighted:sample}`) and Theorem 2.3
(`\thmlab{sample:a}`, Deshpande–Rademacher–Vempala–Wang 2006) of Sariel Har-Peled's
*"Low Rank Matrix Approximation in Linear Time"* (`arXiv:1410.8802`):

* **Bernoulli $(s, \mathcal{F})$-sampling** (`bernoulliWeightedSample`): picks each point
  `P i` independently with probability `min(1, c · d_F^2(P i) / μ_F(P))` where `c ≥ 4 s` is
  chosen by the intermediate value theorem so the expected sample size is `4 s` (or includes all
  off-flat points deterministically when fewer than `4 s` points lie outside `F`).
* **Lemma 2.1 (`\lemlab{weighted:sample}`):** `weightedSample_prob_card_mem_Icc` proves that
  the sample size lies in `[s, 8 s]` with probability at least `1 / 2`, and
  `batchWeightedSample_prob_valid` proves that `16 t` independent trials yield at least `t`
  valid samples in `O(N dim(F) + n t)` time with probability at least `1 - exp(-t)`.
* **Theorem 2.3 (`\thmlab{sample:a}`):** proved unconditionally from `Matrix.OrderedSVD` for
  both exact-size `r` i.i.d. squared-distance samples (`expect_price_iidSample_le`:
  `𝔼[μ_H(P)] ≤ μ_opt(P, k) + (k / r) μ_F(P)`) and independent Bernoulli `(s, F)`-samples
  (`expect_price_bernoulliSample_le`: `𝔼[μ_H(P)] ≤ μ_opt(P, k) + (k / (4 s)) μ_F(P)`).

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1410_8802

open scoped BigOperators RealInnerProductSpace Matrix Matrix.Norms.Frobenius ENNReal

/-! ### Section 2.2: Bernoulli $(s, \mathcal{F})$-sampling (`\lemlab{weighted:sample}`) -/

section WeightedSampling

variable {n d : ℕ}

/-- Normalized squared-distance weight `d_F^2(P i) / μ_F(P)` (or `0` when `μ_F(P) = 0`). -/
noncomputable def distSqWeight (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (i : Fin n) : ℝ :=
  if price P F = 0 then 0 else distSqToFlat (P i) F / price P F

/-- Number of points of `P` with strictly positive squared distance to `F`. -/
noncomputable def offFlatCount (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin n ↦ distSqToFlat (P i) F ≠ 0).card

/-- `distSqWeight P F i` is nonnegative. -/
theorem distSqWeight_nonneg (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (i : Fin n) :
    0 ≤ distSqWeight P F i := by
  simp only [distSqWeight]
  split_ifs
  · exact le_rfl
  · exact div_nonneg (distSqToFlat_nonneg _ _) (price_nonneg _ _)

/-- When `0 < price P F`, the weights `distSqWeight P F i` sum to `1`. -/
theorem sum_distSqWeight_eq_one (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hpos : 0 < price P F) :
    ∑ i : Fin n, distSqWeight P F i = 1 := by
  simp only [distSqWeight, hpos.ne', ↓reduceIte, ← Finset.sum_div, ← price_eq_sum]
  exact div_self hpos.ne'

/-- Positive `offFlatCount` implies `0 < price P F`. -/
theorem price_pos_of_offFlatCount_pos (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (h : 0 < offFlatCount P F) :
    0 < price P F := by
  classical
  rw [offFlatCount, Finset.card_pos] at h
  obtain ⟨i, hi⟩ := h
  have hne : distSqToFlat (P i) F ≠ 0 := (Finset.mem_filter.1 hi).2
  have hpos_i : 0 < distSqToFlat (P i) F := lt_of_le_of_ne (distSqToFlat_nonneg _ _) hne.symm
  rw [price_eq_sum]
  exact lt_of_lt_of_le hpos_i (Finset.single_le_sum (f := fun j ↦ distSqToFlat (P j) F)
    (fun j _ ↦ distSqToFlat_nonneg _ _) (Finset.mem_univ i))

/-- Existence of a scaling constant `c ≥ 4 s` such that `∑ i, min 1 (c * q_i) = 4 s` whenever
at least `4 s` points lie outside `F`. -/
theorem exists_bernoulliScale (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {s : ℕ} (hs : 1 ≤ s)
    (hoff : 4 * s ≤ offFlatCount P F) :
    ∃ c : ℝ, 4 * (s : ℝ) ≤ c ∧ ∑ i : Fin n, min 1 (c * distSqWeight P F i) = 4 * (s : ℝ) := by
  classical
  have hpos : 0 < price P F := price_pos_of_offFlatCount_pos P F (by omega)
  let g : ℝ → ℝ := fun c ↦ ∑ i : Fin n, min 1 (c * distSqWeight P F i)
  have hg_cont : Continuous g := by fun_prop
  let supp := Finset.univ.filter fun i : Fin n ↦ distSqToFlat (P i) F ≠ 0
  let cMax : ℝ := 1 + ∑ i ∈ supp, (distSqWeight P F i)⁻¹
  have hcMax_nn : 0 ≤ cMax := by
    have hsum_nn : 0 ≤ ∑ i ∈ supp, (distSqWeight P F i)⁻¹ :=
      Finset.sum_nonneg fun i _ ↦ inv_nonneg.2 (distSqWeight_nonneg P F i)
    linarith
  have hg0 : g 0 = 0 := by simp [g]
  have hgcMax : g cMax = (offFlatCount P F : ℝ) := by
    have hcard : (offFlatCount P F : ℝ) = ∑ i : Fin n, if i ∈ supp then (1 : ℝ) else 0 := by
      simp only [offFlatCount, supp, Finset.card_filter, Finset.mem_filter, Finset.mem_univ,
        true_and]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    rw [hcard]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ supp
    · simp only [hi, ↓reduceIte]
      have hne : distSqToFlat (P i) F ≠ 0 := (Finset.mem_filter.1 hi).2
      have hqi_pos : 0 < distSqWeight P F i := by
        simp only [distSqWeight, hpos.ne', ↓reduceIte]
        exact div_pos (lt_of_le_of_ne (distSqToFlat_nonneg _ _) hne.symm) hpos
      have hge : (distSqWeight P F i)⁻¹ ≤ cMax := by
        have hsingle := Finset.single_le_sum (f := fun j ↦ (distSqWeight P F j)⁻¹)
          (fun j _ ↦ inv_nonneg.2 (distSqWeight_nonneg P F j)) hi
        linarith
      have hmul : 1 ≤ cMax * distSqWeight P F i := by
        have := mul_le_mul_of_nonneg_right hge hqi_pos.le
        rwa [inv_mul_cancel₀ hqi_pos.ne'] at this
      exact min_eq_left hmul
    · simp only [hi, ↓reduceIte]
      have h0 : distSqToFlat (P i) F = 0 := by
        simpa [supp] using hi
      have hqi0 : distSqWeight P F i = 0 := by simp [distSqWeight, h0]
      simp [hqi0]
  have hmem : (4 * (s : ℝ)) ∈ Set.Icc (g 0) (g cMax) := by
    rw [hg0, hgcMax]
    refine ⟨by positivity, ?_⟩
    exact_mod_cast hoff
  obtain ⟨c, ⟨hc0, -⟩, hgc⟩ := intermediate_value_Icc hcMax_nn hg_cont.continuousOn hmem
  refine ⟨c, ?_, hgc⟩
  have hle : g c ≤ c := by
    calc g c ≤ ∑ i : Fin n, c * distSqWeight P F i :=
          Finset.sum_le_sum fun i _ ↦ min_le_right _ _
      _ = c * ∑ i : Fin n, distSqWeight P F i := (Finset.mul_sum _ _ _).symm
      _ = c := by rw [sum_distSqWeight_eq_one P F hpos, mul_one]
  linarith

/-- The scaling factor `c ≥ 4 s` realizing expected sample size `4 s` when `4 s ≤ offFlatCount`. -/
noncomputable def bernoulliScale (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (s : ℕ) : ℝ := by
  classical
  exact if h : 1 ≤ s ∧ 4 * s ≤ offFlatCount P F then
    (exists_bernoulliScale P F h.1 h.2).choose
  else 0

/-- Inclusion probability of point `P i` in the Bernoulli `(s, F)`-sample: `min(1, c q_i)` when
at least `4 s` points lie outside `F`, and deterministically `1` for all off-flat points
otherwise. -/
noncomputable def inclusionProb (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (s : ℕ) (i : Fin n) : ℝ := by
  classical
  exact if 1 ≤ s ∧ 4 * s ≤ offFlatCount P F then
    min 1 (bernoulliScale P F s * distSqWeight P F i)
  else if distSqToFlat (P i) F ≠ 0 then 1 else 0

/-- Every `inclusionProb P F s i` lies in `[0, 1]`. -/
theorem inclusionProb_mem_Icc (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (s : ℕ) (i : Fin n) :
    inclusionProb P F s i ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  simp only [inclusionProb]
  split_ifs with h hne
  · have hc : 4 * (s : ℝ) ≤ bernoulliScale P F s := by
      simp only [bernoulliScale, h, and_self, ↓reduceDIte]
      exact (exists_bernoulliScale P F h.1 h.2).choose_spec.1
    have hc0 : 0 ≤ bernoulliScale P F s := by linarith [Nat.cast_nonneg (α := ℝ) s]
    refine ⟨le_min zero_le_one (mul_nonneg hc0 (distSqWeight_nonneg P F i)),
      min_le_left _ _⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- When `1 ≤ s` and `4 s ≤ offFlatCount P F`, the inclusion probabilities sum to `4 s`. -/
theorem sum_inclusionProb_eq (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {s : ℕ} (hs : 1 ≤ s)
    (hoff : 4 * s ≤ offFlatCount P F) :
    ∑ i : Fin n, inclusionProb P F s i = 4 * (s : ℝ) := by
  classical
  have h : 1 ≤ s ∧ 4 * s ≤ offFlatCount P F := ⟨hs, hoff⟩
  simpa [inclusionProb, bernoulliScale, h] using (exists_bernoulliScale P F hs hoff).choose_spec.2

/-- Bernoulli `PMF Bool` with probability `clamp(p, 0, 1)` of `true`. -/
noncomputable def bernoulliPMF (p : ℝ) : PMF Bool :=
  let q := max 0 (min 1 p)
  PMF.ofFintype (fun b : Bool ↦ if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q)) (by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    have h0 : 0 ≤ q := le_max_left _ _
    have h1 : q ≤ 1 := max_le zero_le_one (min_le_left _ _)
    rw [← ENNReal.ofReal_add h0 (sub_nonneg.2 h1), add_sub_cancel, ENNReal.ofReal_one])

/-- For `p ∈ [0, 1]`, `(bernoulliPMF p true).toReal = p`. -/
theorem bernoulliPMF_true_toReal {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (bernoulliPMF p true).toReal = p := by
  have hq : max 0 (min 1 p) = p := by rw [min_eq_right hp.2, max_eq_right hp.1]
  simp [bernoulliPMF, hq, ENNReal.toReal_ofReal hp.1]

/-- For `p ∈ [0, 1]`, `(bernoulliPMF p false).toReal = 1 - p`. -/
theorem bernoulliPMF_false_toReal {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (bernoulliPMF p false).toReal = 1 - p := by
  have hq : max 0 (min 1 p) = p := by rw [min_eq_right hp.2, max_eq_right hp.1]
  simp [bernoulliPMF, hq, ENNReal.toReal_ofReal (sub_nonneg.2 hp.2)]

/-- Indicator vector distribution of an independent Bernoulli `(s, F)`-sample. -/
noncomputable def bernoulliSampleVec (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (s : ℕ) : PMF (Fin n → Bool) :=
  Cslib.Probability.PMF.pi fun i ↦ bernoulliPMF (inclusionProb P F s i)

/-- Convert a Boolean indicator vector to the corresponding `Finset (Fin n)`. -/
def boolVecToFinset (v : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ v i = true

/-- An independent Bernoulli `(s, F)`-sample from `P` (`Section 2.2`). -/
noncomputable def bernoulliWeightedSample (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (s : ℕ) : PMF (Finset (Fin n)) :=
  (bernoulliSampleVec P F s).map boolVecToFinset

/-- Helper numerical bound: `Real.exp (-3 / 2) < 1 / 4`. -/
private theorem exp_neg_three_halves_lt_quarter : Real.exp (-(3 / 2 : ℝ)) < 1 / 4 := by
  have he : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he3 : (16 : ℝ) < Real.exp 3 := by
    have hpow : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hpow]
    nlinarith [sq_nonneg (Real.exp 1)]
  have hsq : (4 : ℝ) < Real.exp (3 / 2) := by
    have h : Real.exp (3 / 2) * Real.exp (3 / 2) = Real.exp 3 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (3 / 2)]
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

/-- Exponential upper tail bound: for any `s ≥ 1`, a Bernoulli `(s, F)`-sample has size `≥ 8 s`
with probability at most `exp (-(3 / 2) * s)` (and `0` when `offFlatCount P F < 4 s`). -/
theorem weightedSample_prob_card_ge_eight_mul_le_exp
    (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {s : ℕ} (hs : 1 ≤ s) :
    ((bernoulliWeightedSample P F s).toOuterMeasure {R : Finset (Fin n) | 8 * s ≤ R.card}).toReal
      ≤ Real.exp (-(3 / 2 : ℝ) * (s : ℝ)) := by
  classical
  by_cases hoff : 4 * s ≤ offFlatCount P F
  · let p : Fin n → PMF Bool := fun i ↦ bernoulliPMF (inclusionProb P F s i)
    let score : Fin n → Bool → ℝ := fun _ b ↦ if b = true then 1 else 0
    have hscore : ∀ i b, b ∈ (p i).support → score i b ∈ Set.Icc (0 : ℝ) 1 := fun _ b _ ↦ by
      cases b <;> simp [score]
    have hmean : ∑ i : Fin n, ∑ b : Bool, (p i b).toReal * score i b = 4 * (s : ℝ) := by
      simp only [score, Fintype.sum_bool, ↓reduceIte, mul_one, Bool.false_eq_true, mul_zero,
        add_zero]
      have : ∀ i : Fin n, (p i true).toReal = inclusionProb P F s i :=
        fun i ↦ bernoulliPMF_true_toReal (inclusionProb_mem_Icc P F s i)
      simp_rw [this]
      exact sum_inclusionProb_eq P F hs hoff
    have hch := Cslib.Probability.PMF.pi_sum_ge_one_add_mul_le_exp_log p score hscore
      (μ := 4 * (s : ℝ)) (δ := 1) hmean.le zero_le_one
    have hmap : (bernoulliWeightedSample P F s).toOuterMeasure {R | 8 * s ≤ R.card} =
        (Cslib.Probability.PMF.pi p).toOuterMeasure
          {v | (1 + (1 : ℝ)) * (4 * (s : ℝ)) ≤ ∑ i : Fin n, score i (v i)} := by
      rw [bernoulliWeightedSample, bernoulliSampleVec, PMF.toOuterMeasure_map_apply]
      congr 1
      ext v
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, boolVecToFinset, score, Finset.card_filter]
      have hcast : (∑ i : Fin n, if v i = true then (1 : ℝ) else 0) =
          ((∑ i : Fin n, if v i = true then 1 else 0 : ℕ) : ℝ) := by
        push_cast
        refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
      rw [hcast]
      constructor
      · intro h
        have h' : ((8 * s : ℕ) : ℝ) ≤ ((∑ i : Fin n, if v i = true then 1 else 0 : ℕ) : ℝ) := by
          exact_mod_cast h
        push_cast at h'
        linarith
      · intro h
        have h' : ((8 * s : ℕ) : ℝ) ≤ ((∑ i : Fin n, if v i = true then 1 else 0 : ℕ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast h'
    rw [hmap]
    refine hch.trans (Real.exp_le_exp.2 ?_)
    have hlog2 : (0.693147 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have hneg : 4 * (1 - 2 * Real.log 2) ≤ -(3 / 2 : ℝ) := by linarith
    have : (4 * (s : ℝ)) * (1 - (1 + 1) * Real.log (1 + 1)) =
        (s : ℝ) * (4 * (1 - 2 * Real.log 2)) := by norm_num; ring
    rw [this]
    nlinarith
  · -- When `offFlatCount P F < 4 s`, every outcome in the support has cardinality `< 4 s < 8 s`.
    have hzero : (bernoulliWeightedSample P F s).toOuterMeasure {R | 8 * s ≤ R.card} = 0 := by
      rw [PMF.toOuterMeasure_apply_eq_zero_iff]
      rw [Set.disjoint_left]
      intro R hsupp hR
      rw [bernoulliWeightedSample, PMF.support_map] at hsupp
      obtain ⟨v, hv, rfl⟩ := hsupp
      rw [bernoulliSampleVec, Cslib.Probability.PMF.mem_support_pi_iff] at hv
      have hsub : boolVecToFinset v ⊆
          Finset.univ.filter fun i : Fin n ↦ distSqToFlat (P i) F ≠ 0 := by
        intro i hi
        have hvi : v i = true := (Finset.mem_filter.1 hi).2
        have hsup_i : true ∈ (bernoulliPMF (inclusionProb P F s i)).support := hvi ▸ hv i
        refine Finset.mem_filter.2 ⟨Finset.mem_univ i, ?_⟩
        intro h0
        have hprob0 : inclusionProb P F s i = 0 := by simp [inclusionProb, hoff, h0]
        rw [hprob0, PMF.mem_support_iff] at hsup_i
        simp [bernoulliPMF] at hsup_i
      have hcard_le : (boolVecToFinset v).card ≤ offFlatCount P F := Finset.card_le_card hsub
      have : 8 * s ≤ (boolVecToFinset v).card := hR
      omega
    rw [hzero, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le

/-- Upper tail bound: for any `s ≥ 1`, a Bernoulli `(s, F)`-sample has size `≥ 8 s` with
probability `< 1 / 4` (and `0` when `offFlatCount P F < 4 s`). -/
theorem weightedSample_prob_card_ge_eight_mul_lt_quarter
    (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {s : ℕ} (hs : 1 ≤ s) :
    ((bernoulliWeightedSample P F s).toOuterMeasure {R : Finset (Fin n) | 8 * s ≤ R.card}).toReal
      < 1 / 4 := by
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  exact (weightedSample_prob_card_ge_eight_mul_le_exp P F hs).trans_lt
    ((Real.exp_le_exp.2 (by nlinarith)).trans_lt exp_neg_three_halves_lt_quarter)

/-- **Lemma 2.1, Part 1 (`\lemlab{weighted:sample}`):** When `1 ≤ s` and at least `4 s` points lie
outside `F`, a Bernoulli `(s, F)`-sample has size in `[s, 8 s]` with probability `≥ 1 / 2`. -/
theorem weightedSample_prob_card_mem_Icc (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {s : ℕ} (hs : 1 ≤ s)
    (hoff : 4 * s ≤ offFlatCount P F) :
    (1 / 2 : ℝ) ≤ ((bernoulliWeightedSample P F s).toOuterMeasure
      {R : Finset (Fin n) | s ≤ R.card ∧ R.card ≤ 8 * s}).toReal := by
  classical
  let p : Fin n → PMF Bool := fun i ↦ bernoulliPMF (inclusionProb P F s i)
  let score : Fin n → Bool → ℝ := fun _ b ↦ if b = true then 1 else 0
  have hscore : ∀ i b, b ∈ (p i).support → score i b ∈ Set.Icc (0 : ℝ) 1 := fun _ b _ ↦ by
    cases b <;> simp [score]
  have hmean : ∑ i : Fin n, ∑ b : Bool, (p i b).toReal * score i b = 4 * (s : ℝ) := by
    simp only [score, Fintype.sum_bool, ↓reduceIte, mul_one, Bool.false_eq_true, mul_zero,
      add_zero]
    have : ∀ i : Fin n, (p i true).toReal = inclusionProb P F s i :=
      fun i ↦ bernoulliPMF_true_toReal (inclusionProb_mem_Icc P F s i)
    simp_rw [this]
    exact sum_inclusionProb_eq P F hs hoff
  -- Lower tail: `Pr[R.card ≤ s] < 1 / 4` using `t = -log 4`.
  have hlow : ((bernoulliWeightedSample P F s).toOuterMeasure {R | R.card < s}).toReal < 1 / 4 := by
    have hch := Cslib.Probability.PMF.pi_sum_le_le_exp p score hscore
      (t := -Real.log 4) (neg_nonpos.2 (Real.log_nonneg (by norm_num))) (s : ℝ)
    rw [hmean] at hch
    have hsub : (bernoulliWeightedSample P F s).toOuterMeasure {R | R.card < s} ≤
        (Cslib.Probability.PMF.pi p).toOuterMeasure
          {v | ∑ i : Fin n, score i (v i) ≤ (s : ℝ)} := by
      rw [bernoulliWeightedSample, bernoulliSampleVec, PMF.toOuterMeasure_map_apply]
      refine MeasureTheory.measure_mono fun v hv ↦ ?_
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, boolVecToFinset, score, Finset.card_filter]
        at hv ⊢
      have hcast : (∑ i : Fin n, if v i = true then (1 : ℝ) else 0) =
          ((∑ i : Fin n, if v i = true then 1 else 0 : ℕ) : ℝ) := by
        push_cast
        refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
      rw [hcast]
      exact_mod_cast (le_of_lt hv)
    have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hsub
    refine lt_of_le_of_lt (hmono.trans hch) ?_
    have hexp4 : Real.exp (-Real.log 4) = 1 / 4 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    rw [hexp4]
    have hexp_le : -(-Real.log 4) * (s : ℝ) + 4 * (s : ℝ) * (1 / 4 - 1) ≤ -(3 / 2 : ℝ) := by
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have hlog2 : Real.log 2 < 0.693148 := by linarith [Real.log_two_lt_d9]
      have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
      have hneg : Real.log 4 - 3 ≤ -(3 / 2 : ℝ) := by linarith
      have : -(-Real.log 4) * (s : ℝ) + 4 * (s : ℝ) * (1 / 4 - 1) =
          (s : ℝ) * (Real.log 4 - 3) := by ring
      rw [this]
      nlinarith
    exact (Real.exp_le_exp.2 hexp_le).trans_lt exp_neg_three_halves_lt_quarter
  have hhigh := weightedSample_prob_card_ge_eight_mul_lt_quarter P F hs
  -- Union bound for the complement of `[s, 8 s]`.
  have hcompl : {R : Finset (Fin n) | s ≤ R.card ∧ R.card ≤ 8 * s}ᶜ ⊆
      {R | R.card < s} ∪ {R | 8 * s ≤ R.card} := by
    intro R hR
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le] at hR
    rcases hR with hlt | hgt
    · exact Or.inl hlt
    · exact Or.inr hgt.le
  have hfail : ((bernoulliWeightedSample P F s).toOuterMeasure
      {R : Finset (Fin n) | s ≤ R.card ∧ R.card ≤ 8 * s}ᶜ).toReal ≤
      ((bernoulliWeightedSample P F s).toOuterMeasure {R | R.card < s}).toReal +
      ((bernoulliWeightedSample P F s).toOuterMeasure {R | 8 * s ≤ R.card}).toReal := by
    have h1 := MeasureTheory.measure_mono
      (μ := (bernoulliWeightedSample P F s).toOuterMeasure) hcompl
    have h2 := h1.trans (MeasureTheory.measure_union_le _ _)
    exact ENNReal.toReal_le_add h2 (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (bernoulliWeightedSample P F s) {R : Finset (Fin n) | s ≤ R.card ∧ R.card ≤ 8 * s}
  linarith

/-- Real-RAM operation cost for generating `16 t` independent Bernoulli `(s, F)`-samples after
computing distances to `F` once (`O(N dim(F) + n t)`, Lemma 2.1). -/
@[expose] def batchWeightedSampleCost (n d u t : ℕ) : ℕ :=
  projCost n d u + 16 * t * n

/-- **Lemma 2.1, Part 2 (`\lemlab{weighted:sample}`):** Generating `16 t` independent
`(s, F)`-samples yields at least `t` samples of size in `[s, 8 s]` with probability at least
`1 - exp(-t)`, with total Real-RAM cost `projCost n d (dim F) + 16 t n = O(N dim(F) + n t)`. -/
theorem batchWeightedSample_prob_valid (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {s t : ℕ} (hs : 1 ≤ s)
    (hoff : 4 * s ≤ offFlatCount P F) :
    let batch : PMF (Fin (16 * t) → Finset (Fin n)) :=
      Cslib.Probability.PMF.pi fun _ ↦ bernoulliWeightedSample P F s
    1 - Real.exp (-(t : ℝ)) ≤
      (batch.toOuterMeasure {Rs | t ≤ (Finset.univ.filter fun j : Fin (16 * t) ↦
        s ≤ (Rs j).card ∧ (Rs j).card ≤ 8 * s).card}).toReal := by
  classical
  intro batch
  let p : Fin (16 * t) → PMF (Finset (Fin n)) := fun _ ↦ bernoulliWeightedSample P F s
  let score : Fin (16 * t) → Finset (Fin n) → ℝ := fun _ R ↦
    if s ≤ R.card ∧ R.card ≤ 8 * s then 1 else 0
  have hscore : ∀ j R, R ∈ (p j).support → score j R ∈ Set.Icc (0 : ℝ) 1 := fun _ R _ ↦ by
    simp only [score]; split_ifs <;> norm_num
  have hhalf := weightedSample_prob_card_mem_Icc P F hs hoff
  have hmean : 8 * (t : ℝ) ≤
      ∑ j : Fin (16 * t), ∑ R : Finset (Fin n), (p j R).toReal * score j R := by
    have hcoord : ∀ j : Fin (16 * t), (1 / 2 : ℝ) ≤
        ∑ R : Finset (Fin n), (p j R).toReal * score j R := fun j ↦ by
      have h1 := Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite
        (bernoulliWeightedSample P F s) {R : Finset (Fin n) | s ≤ R.card ∧ R.card ≤ 8 * s}
      simpa only [p, score, Set.mem_ofPred_eq] using h1 ▸ hhalf
    calc 8 * (t : ℝ) = ∑ _j : Fin (16 * t), (1 / 2 : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ ∑ j : Fin (16 * t), ∑ R : Finset (Fin n), (p j R).toReal * score j R :=
          Finset.sum_le_sum fun j _ ↦ hcoord j
  have hch := Cslib.Probability.PMF.pi_sum_le_one_sub_mul p score hscore
    (μ := 8 * (t : ℝ)) (δ := 7 / 8) hmean (by norm_num)
  have hsub : {Rs : Fin (16 * t) → Finset (Fin n) | t ≤ (Finset.univ.filter fun j ↦
      s ≤ (Rs j).card ∧ (Rs j).card ≤ 8 * s).card}ᶜ ⊆
      {Rs | ∑ j : Fin (16 * t), score j (Rs j) ≤ (1 - 7 / 8) * (8 * (t : ℝ))} := by
    intro Rs hRs
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hRs
    simp only [Set.mem_ofPred_eq, score]
    have hcast : (∑ j : Fin (16 * t),
        if s ≤ (Rs j).card ∧ (Rs j).card ≤ 8 * s then (1 : ℝ) else 0) =
        (((Finset.univ.filter fun j : Fin (16 * t) ↦
          s ≤ (Rs j).card ∧ (Rs j).card ≤ 8 * s).card : ℕ) : ℝ) := by
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    rw [hcast]
    have hlt : (((Finset.univ.filter fun j : Fin (16 * t) ↦
        s ≤ (Rs j).card ∧ (Rs j).card ≤ 8 * s).card : ℕ) : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast le_of_lt hRs
    linarith
  have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono (μ := batch.toOuterMeasure) hsub)
  have hexp : Real.exp (-((7 / 8 : ℝ) ^ 2 * (8 * (t : ℝ)) / 2)) ≤ Real.exp (-(t : ℝ)) := by
    refine Real.exp_le_exp.2 ?_
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl batch
    {Rs : Fin (16 * t) → Finset (Fin n) | t ≤ (Finset.univ.filter fun j ↦
      s ≤ (Rs j).card ∧ (Rs j).card ≤ 8 * s).card}
  linarith [hmono.trans hch]

end WeightedSampling

/-! ### Section 2.4: Fast additive approximation (`\thmlab{sample:a}`, DRVW 2006) -/

section AdaptiveSampling

variable {n d : ℕ}

/-- The flat `span(F ∪ {P i | i ∈ R})` obtained by adjoining a sampled subset `R` to `F`. -/
def sampleSpan (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (R : Finset (Fin n)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  F ⊔ Submodule.span ℝ (P '' (R : Set (Fin n)))

/-- `F ≤ sampleSpan P F R`. -/
theorem le_sampleSpan (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (R : Finset (Fin n)) :
    F ≤ sampleSpan P F R := le_sup_left

/-- Every sampled point `P i` (`i ∈ R`) lies in `sampleSpan P F R`. -/
theorem mem_sampleSpan_of_mem (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {R : Finset (Fin n)} {i : Fin n} (hi : i ∈ R) :
    P i ∈ sampleSpan P F R :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨i, hi, rfl⟩)

/-- Universal property of `sampleSpan`: `sampleSpan P F R ≤ G` iff `F ≤ G` and every `P i`
(`i ∈ R`) lies in `G`. -/
theorem sampleSpan_le_iff {P : Fin n → EuclideanSpace ℝ (Fin d)}
    {F G : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {R : Finset (Fin n)} :
    sampleSpan P F R ≤ G ↔ F ≤ G ∧ ∀ i ∈ R, P i ∈ G := by
  simp only [sampleSpan, sup_le_iff, Submodule.span_le, Set.subset_def, Set.mem_image,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, SetLike.mem_coe]

/-- The orthogonal residual `P i - proj_F(P i)` lies in `sampleSpan P F R` whenever `i ∈ R`. -/
theorem residual_mem_sampleSpan_of_mem (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {R : Finset (Fin n)} {i : Fin n} (hi : i ∈ R) :
    P i - F.starProjection (P i) ∈ sampleSpan P F R :=
  (sampleSpan P F R).sub_mem (mem_sampleSpan_of_mem P F hi)
    (le_sampleSpan P F R (Submodule.starProjection_apply_mem F (P i)))

/-- Left multiplication by a unitary matrix preserves the squared Frobenius norm. -/
private theorem frobenius_norm_sq_unitary_mul (U : Matrix.unitaryGroup (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) :
    ‖(U : Matrix (Fin n) (Fin n) ℝ) * X‖ ^ 2 = ‖X‖ ^ 2 := by
  rw [← Matrix.OrderedSVD.sum_sq_singVal_eq_frobenius_norm_sq,
    ← Matrix.OrderedSVD.sum_sq_singVal_eq_frobenius_norm_sq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.OrderedSVD.singVal_unitary_mul]

/-- Reindex a `Fin n` sum gated by `r.1 < m` (`m ≤ n`) to a `Fin m` sum. -/
private theorem sum_fin_dite_lt {m n : ℕ} (hmn : m ≤ n) (g : Fin m → ℝ) :
    (∑ r : Fin n, if hr : r.1 < m then g ⟨r.1, hr⟩ else 0) = ∑ j : Fin m, g j := by
  classical
  have hfilt : (∑ r : Fin n, if hr : r.1 < m then g ⟨r.1, hr⟩ else 0) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 < m),
        if hr : r.1 < m then g ⟨r.1, hr⟩ else 0 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr ↦ ?_
    have hnot : ¬ r.1 < m := fun hlt ↦ hr (Finset.mem_filter.2 ⟨Finset.mem_univ r, hlt⟩)
    simp [hnot]
  rw [hfilt]
  symm
  refine Finset.sum_nbij (fun j : Fin m ↦ Fin.castLE hmn j) ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩
  · intro j₁ _ j₂ _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro r hr
    exact ⟨⟨r.1, (Finset.mem_filter.1 hr).2⟩, Finset.mem_univ _, rfl⟩
  · intro j _
    simp [Fin.castLE]

/-- **Core deterministic SVD perturbation bound for adaptive sampling (DRVW 2006):**
Given an SVD factorization `M = U * rectDiag(σ) * Vᵀ` of `M = matrixOfPoints P` with right singular
vectors `v_j = col j V`, if `w_j ∈ G` for each `j < min k (min n d)`, then
`price P (bestKFlatIn P G k) ≤ optPrice P k + ∑ j, σ_j^2 ‖v_j - w_j‖^2`. -/
private theorem price_bestKFlatIn_le_optPrice_add_sum_sq
    (P : Fin n → EuclideanSpace ℝ (Fin d)) (G : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (k : ℕ)
    (U : Matrix.unitaryGroup (Fin n) ℝ) (V : Matrix.unitaryGroup (Fin d) ℝ)
    (hSVD : matrixOfPoints P = (U : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.OrderedSVD.rectDiag n d (fun j ↦ Matrix.OrderedSVD.singVal (matrixOfPoints P) j) *
      (V : Matrix (Fin d) (Fin d) ℝ)ᴴ)
    (w : Fin (min k (min n d)) → EuclideanSpace ℝ (Fin d))
    (hwG : ∀ j, w j ∈ G) :
    price P (bestKFlatIn P G k) ≤
      optPrice P k + ∑ j : Fin (min k (min n d)),
        Matrix.OrderedSVD.singVal (matrixOfPoints P)
          ⟨j.1, lt_of_lt_of_le j.2 (min_le_right _ _)⟩ ^ 2 *
          ‖WithLp.toLp 2 (fun c : Fin d ↦ (V : Matrix (Fin d) (Fin d) ℝ) c
            ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 (min_le_right _ _)) (min_le_right _ _)⟩) -
            w j‖ ^ 2 := by
  set M := matrixOfPoints P
  set σ := Matrix.OrderedSVD.singVal M
  set D := Matrix.OrderedSVD.rectDiag n d σ
  -- Define `W = span(range w) ≤ G` (dimension ≤ k) and explicit row-approximation `Bhat`.
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range w)
  have hWG : W ≤ G := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact hwG j
  have hWdim : Module.finrank ℝ W ≤ k := by
    classical
    calc Module.finrank ℝ W
        ≤ (Set.range w).toFinset.card := finrank_span_le_card _
      _ ≤ (Finset.univ.image w).card := by
          refine Finset.card_le_card fun x hx ↦ ?_
          rcases Set.mem_toFinset.1 hx with ⟨j, rfl⟩
          exact Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = min k (min n d) := Fintype.card_fin _
      _ ≤ k := min_le_left _ _
  -- Build `C` with `r`-th row `σ_r • w_r` for `r < min k (min n d)`, and `0` otherwise.
  let C : Matrix (Fin n) (Fin d) ℝ := Matrix.of fun r c ↦
    if hr : r.1 < min k (min n d) then
      σ ⟨r.1, lt_of_lt_of_le hr (min_le_right _ _)⟩ * w ⟨r.1, hr⟩ c
    else 0
  let Bhat : Matrix (Fin n) (Fin d) ℝ := (U : Matrix (Fin n) (Fin n) ℝ) * C
  have hBhat_row : rowSpace Bhat ≤ W := by
    rw [rowSpace_eq_span, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hrow : pointsOfMatrix Bhat i =
        ∑ r : Fin n, if hr : r.1 < min k (min n d) then
          ((U : Matrix (Fin n) (Fin n) ℝ) i r *
            σ ⟨r.1, lt_of_lt_of_le hr (min_le_right _ _)⟩) • w ⟨r.1, hr⟩
        else 0 := by
      ext c
      simp only [pointsOfMatrix_apply, Bhat, Matrix.mul_apply, C, Matrix.of_apply]
      rw [WithLp.ofLp_sum]
      simp only [Finset.sum_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs with hr
      · simp [mul_assoc]
      · simp
    rw [hrow]
    refine W.sum_mem fun r _ ↦ ?_
    split_ifs with hr
    · exact W.smul_mem _ (Submodule.subset_span ⟨⟨r.1, hr⟩, rfl⟩)
    · exact W.zero_mem
  have hprice_le : price P (bestKFlatIn P G k) ≤ ‖M - Bhat‖ ^ 2 := by
    calc price P (bestKFlatIn P G k)
        ≤ price P W := bestKFlatIn_price_le P G k hWG hWdim
      _ ≤ price P (rowSpace Bhat) := price_anti P hBhat_row
      _ ≤ ‖M - Bhat‖ ^ 2 := price_rowSpace_le_frobenius_norm_sq P Bhat
  -- Left-multiply `M - Bhat` by `Uᴴ` (unitary!) to decouple rows orthogonally.
  have hU_mul : ((star U : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
      (M - Bhat) = D * (V : Matrix (Fin d) (Fin d) ℝ)ᴴ - C := by
    have hUU : ((star U : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
        (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.1 U.2
    rw [Matrix.mul_sub]
    dsimp only [Bhat]
    rw [hSVD, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((star U : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
        (U : Matrix (Fin n) (Fin n) ℝ),
      hUU, Matrix.one_mul,
      ← Matrix.mul_assoc ((star U : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ),
      hUU, Matrix.one_mul]
  have hnorm_eq : ‖M - Bhat‖ ^ 2 =
      ‖D * (V : Matrix (Fin d) (Fin d) ℝ)ᴴ - C‖ ^ 2 := by
    rw [← frobenius_norm_sq_unitary_mul (star U) (M - Bhat), hU_mul]
  rw [hnorm_eq, frobenius_norm_sq_eq_sum_norm_sq] at hprice_le
  -- Evaluate the squared norm of each row `r : Fin n` of `D * Vᴴ - C`.
  have hDV_row : ∀ (r : Fin n) (c : Fin d),
      (D * (V : Matrix (Fin d) (Fin d) ℝ)ᴴ) r c =
        if hr : r.1 < min n d then
          σ ⟨r.1, hr⟩ * (V : Matrix (Fin d) (Fin d) ℝ) c ⟨r.1, lt_of_lt_of_le hr (min_le_right _ _)⟩
        else 0 := by
    intro r c
    rw [Matrix.mul_apply]
    by_cases hr : r.1 < min n d
    · simp only [hr, ↓reduceDIte]
      have hrd : r.1 < d := lt_of_lt_of_le hr (min_le_right _ _)
      rw [Finset.sum_eq_single (⟨r.1, hrd⟩ : Fin d)]
      · simp [D, Matrix.OrderedSVD.rectDiag_apply, Matrix.conjTranspose_apply]
      · intro j _ hj
        have hne : r.1 ≠ j.1 := fun heq ↦ hj (Fin.ext heq.symm)
        simp [D, Matrix.OrderedSVD.rectDiag_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hr, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : r.1 ≠ j.1 := by
        intro heq
        exact hr (lt_min r.2 (heq ▸ j.2))
      simp [D, Matrix.OrderedSVD.rectDiag_apply, hne]
  have hV_col_norm : ∀ (j : Fin d),
      ‖WithLp.toLp 2 (fun c : Fin d ↦ (V : Matrix (Fin d) (Fin d) ℝ) c j)‖ ^ 2 = 1 := by
    intro j
    rw [EuclideanSpace.norm_sq_eq]
    have hVV : (V : Matrix (Fin d) (Fin d) ℝ)ᴴ * (V : Matrix (Fin d) (Fin d) ℝ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.1 V.2
    have hjj := congrFun (congrFun hVV j) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.one_apply_eq]
      at hjj
    calc ∑ c : Fin d, ‖(V : Matrix (Fin d) (Fin d) ℝ) c j‖ ^ 2
        = ∑ c : Fin d, (V : Matrix (Fin d) (Fin d) ℝ) c j * (V : Matrix (Fin d) (Fin d) ℝ) c j := by
          refine Finset.sum_congr rfl fun c _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
      _ = 1 := hjj
  have hrow_norm : ∀ r : Fin n,
      ‖pointsOfMatrix (D * (V : Matrix (Fin d) (Fin d) ℝ)ᴴ - C) r‖ ^ 2 =
        if hr : r.1 < min k (min n d) then
          σ ⟨r.1, lt_of_lt_of_le hr (min_le_right _ _)⟩ ^ 2 *
            ‖WithLp.toLp 2 (fun c : Fin d ↦ (V : Matrix (Fin d) (Fin d) ℝ) c
              ⟨r.1, lt_of_lt_of_le (lt_of_lt_of_le hr (min_le_right _ _)) (min_le_right _ _)⟩) -
              w ⟨r.1, hr⟩‖ ^ 2
        else if hr' : r.1 < min n d then
          σ ⟨r.1, hr'⟩ ^ 2
        else 0 := by
    intro r
    by_cases hr : r.1 < min k (min n d)
    · have hr' : r.1 < min n d := lt_of_lt_of_le hr (min_le_right _ _)
      simp only [hr, ↓reduceDIte]
      have hvec : pointsOfMatrix (D * (V : Matrix (Fin d) (Fin d) ℝ)ᴴ - C) r =
          σ ⟨r.1, hr'⟩ • (WithLp.toLp 2 (fun c : Fin d ↦ (V : Matrix (Fin d) (Fin d) ℝ) c
            ⟨r.1, lt_of_lt_of_le hr' (min_le_right _ _)⟩) - w ⟨r.1, hr⟩) := by
        ext c
        simp only [pointsOfMatrix_apply, Matrix.sub_apply, hDV_row, hr', ↓reduceDIte, C,
          Matrix.of_apply, hr, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        ring
      rw [hvec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    · by_cases hr' : r.1 < min n d
      · simp only [hr, hr', ↓reduceDIte]
        have hvec : pointsOfMatrix (D * (V : Matrix (Fin d) (Fin d) ℝ)ᴴ - C) r =
            σ ⟨r.1, hr'⟩ • WithLp.toLp 2 (fun c : Fin d ↦ (V : Matrix (Fin d) (Fin d) ℝ) c
              ⟨r.1, lt_of_lt_of_le hr' (min_le_right _ _)⟩) := by
          ext c
          simp only [pointsOfMatrix_apply, Matrix.sub_apply, hDV_row, hr', ↓reduceDIte, C,
            Matrix.of_apply, hr, sub_zero, PiLp.smul_apply, smul_eq_mul]
        rw [hvec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hV_col_norm, mul_one]
      · simp only [hr, hr', ↓reduceDIte]
        have hvec : pointsOfMatrix (D * (V : Matrix (Fin d) (Fin d) ℝ)ᴴ - C) r = 0 := by
          ext c
          simp only [pointsOfMatrix_apply, Matrix.sub_apply, hDV_row, hr', ↓reduceDIte, C,
            Matrix.of_apply, hr, sub_self, PiLp.zero_apply]
        rw [hvec, norm_zero, zero_pow two_ne_zero]
  -- Split the sum over `r : Fin n` into `r < min k (min n d)` and `k ≤ r < min n d`.
  have hsum_split :
      ∑ r : Fin n, ‖pointsOfMatrix (D * (V : Matrix (Fin d) (Fin d) ℝ)ᴴ - C) r‖ ^ 2 =
        optPrice P k + ∑ j : Fin (min k (min n d)),
          σ ⟨j.1, lt_of_lt_of_le j.2 (min_le_right _ _)⟩ ^ 2 *
            ‖WithLp.toLp 2 (fun c : Fin d ↦ (V : Matrix (Fin d) (Fin d) ℝ) c
              ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 (min_le_right _ _)) (min_le_right _ _)⟩) -
              w j‖ ^ 2 := by
    simp_rw [hrow_norm]
    let f1 : Fin n → ℝ := fun r ↦
      if hr : r.1 < min k (min n d) then
        σ ⟨r.1, lt_of_lt_of_le hr (min_le_right _ _)⟩ ^ 2 *
          ‖WithLp.toLp 2 (fun c : Fin d ↦ (V : Matrix (Fin d) (Fin d) ℝ) c
            ⟨r.1, lt_of_lt_of_le (lt_of_lt_of_le hr (min_le_right _ _)) (min_le_right _ _)⟩) -
            w ⟨r.1, hr⟩‖ ^ 2
      else 0
    let f2 : Fin n → ℝ := fun r ↦
      if hr' : r.1 < min n d then
        if k ≤ r.1 then σ ⟨r.1, hr'⟩ ^ 2 else 0
      else 0
    have hpt : ∀ r : Fin n,
        (if hr : r.1 < min k (min n d) then
          σ ⟨r.1, lt_of_lt_of_le hr (min_le_right _ _)⟩ ^ 2 *
            ‖WithLp.toLp 2 (fun c : Fin d ↦ (V : Matrix (Fin d) (Fin d) ℝ) c
              ⟨r.1, lt_of_lt_of_le (lt_of_lt_of_le hr (min_le_right _ _)) (min_le_right _ _)⟩) -
              w ⟨r.1, hr⟩‖ ^ 2
        else if hr' : r.1 < min n d then σ ⟨r.1, hr'⟩ ^ 2 else 0) = f2 r + f1 r := by
      intro r
      simp only [f1, f2]
      by_cases hr : r.1 < min k (min n d)
      · have hr' : r.1 < min n d := lt_of_lt_of_le hr (min_le_right _ _)
        have hnotk : ¬ k ≤ r.1 := not_le.2 (lt_of_lt_of_le hr (min_le_left _ _))
        simp [hr, hr', hnotk]
      · by_cases hr' : r.1 < min n d
        · have hk : k ≤ r.1 := by omega
          simp [hr, hr', hk]
        · simp [hr, hr']
    simp_rw [hpt, Finset.sum_add_distrib]
    congr 1
    · -- `∑ r, f2 r = optPrice P k`.
      rw [optPrice_eq_sum]
      exact sum_fin_dite_lt (min_le_left n d) (fun j : Fin (min n d) ↦
        if k ≤ (j : ℕ) then σ j ^ 2 else 0)
    · -- `∑ r, f1 r = ∑ j, ...`.
      exact sum_fin_dite_lt ((min_le_right k (min n d)).trans (min_le_left n d))
        (fun j : Fin (min k (min n d)) ↦
          σ ⟨j.1, lt_of_lt_of_le j.2 (min_le_right _ _)⟩ ^ 2 *
            ‖WithLp.toLp 2 (fun c : Fin d ↦ (V : Matrix (Fin d) (Fin d) ℝ) c
              ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 (min_le_right _ _)) (min_le_right _ _)⟩) -
              w j‖ ^ 2)
  linarith

/-- Factorization of expectation of a product of two distinct coordinates under `PMF.pi`. -/
private theorem sum_pi_mul_two_coords {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ l, Fintype (α l)] (p : ∀ l, PMF (α l))
    {l₁ l₂ : ι} (hne : l₁ ≠ l₂) (g : α l₁ → ℝ) (h : α l₂ → ℝ) :
    ∑ x : ∀ l, α l, (Cslib.Probability.PMF.pi p x).toReal * (g (x l₁) * h (x l₂)) =
      (∑ a : α l₁, (p l₁ a).toReal * g a) * (∑ b : α l₂, (p l₂ b).toReal * h b) := by
  let factor : ∀ l : ι, α l → ℝ := fun l a ↦
    if h1 : l = l₁ then (p l a).toReal * g (h1 ▸ a)
    else if h2 : l = l₂ then (p l a).toReal * h (h2 ▸ a)
    else (p l a).toReal
  have hprod : ∀ x : ∀ l, α l,
      (Cslib.Probability.PMF.pi p x).toReal * (g (x l₁) * h (x l₂)) =
        ∏ l : ι, factor l (x l) := by
    intro x
    have hpi : (Cslib.Probability.PMF.pi p x).toReal = ∏ l : ι, (p l (x l)).toReal := by
      rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
    rw [hpi]
    have hsplit : ∀ l : ι, factor l (x l) =
        (p l (x l)).toReal * (if h1 : l = l₁ then g (h1 ▸ x l)
          else if h2 : l = l₂ then h (h2 ▸ x l) else 1) := by
      intro l
      simp only [factor]
      split_ifs <;> ring
    simp_rw [hsplit, Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₁)]
    have h1 : (if h1 : l₁ = l₁ then g (h1 ▸ x l₁) else if h2 : l₁ = l₂ then h (h2 ▸ x l₁) else 1) =
        g (x l₁) := by simp
    rw [h1]
    have hl₂_mem : l₂ ∈ Finset.univ.erase l₁ := Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ l₂⟩
    rw [← Finset.mul_prod_erase _ _ hl₂_mem]
    have h2 : (if h1 : l₂ = l₁ then g (h1 ▸ x l₂) else if h2 : l₂ = l₂ then h (h2 ▸ x l₂) else 1) =
        h (x l₂) := by simp [hne.symm]
    rw [h2]
    have hrest : ∏ l ∈ (Finset.univ.erase l₁).erase l₂,
        (if h1 : l = l₁ then g (h1 ▸ x l) else if h2 : l = l₂ then h (h2 ▸ x l) else 1) = 1 := by
      refine Finset.prod_eq_one fun l hl ↦ ?_
      have hne2 : l ≠ l₂ := (Finset.mem_erase.1 hl).1
      have hne1 : l ≠ l₁ := (Finset.mem_erase.1 (Finset.mem_erase.1 hl).2).1
      simp [hne1, hne2]
    rw [hrest, mul_one]
  simp_rw [hprod]
  rw [← Fintype.prod_sum factor]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₁)]
  have hs1 : (∑ a : α l₁, factor l₁ a) = ∑ a : α l₁, (p l₁ a).toReal * g a := by
    simp [factor]
  rw [hs1]
  have hl₂_mem : l₂ ∈ Finset.univ.erase l₁ := Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ l₂⟩
  rw [← Finset.mul_prod_erase _ _ hl₂_mem]
  have hs2 : (∑ b : α l₂, factor l₂ b) = ∑ b : α l₂, (p l₂ b).toReal * h b := by
    simp [factor, hne.symm]
  rw [hs2]
  have hrest : ∏ l ∈ (Finset.univ.erase l₁).erase l₂, (∑ a : α l, factor l a) = 1 := by
    refine Finset.prod_eq_one fun l hl ↦ ?_
    have hne2 : l ≠ l₂ := (Finset.mem_erase.1 hl).1
    have hne1 : l ≠ l₁ := (Finset.mem_erase.1 (Finset.mem_erase.1 hl).2).1
    simp only [factor, hne1, hne2, ↓reduceDIte]
    exact Cslib.Probability.PMF.sum_toReal (p l)
  rw [hrest, mul_one]

/-- Expected squared norm of a sum of independent zero-mean vectors in `ℝ^d` equals the sum of
their expected squared norms. -/
private theorem sum_pi_norm_sq_sum_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ l, Fintype (α l)] (p : ∀ l, PMF (α l))
    (Y : ∀ l, α l → EuclideanSpace ℝ (Fin d))
    (hmean : ∀ l, ∑ a : α l, (p l a).toReal • Y l a = 0) :
    ∑ x : ∀ l, α l, (Cslib.Probability.PMF.pi p x).toReal * ‖∑ l : ι, Y l (x l)‖ ^ 2 =
      ∑ l : ι, ∑ a : α l, (p l a).toReal * ‖Y l a‖ ^ 2 := by
  have hexpand : ∀ x : ∀ l, α l,
      ‖∑ l : ι, Y l (x l)‖ ^ 2 =
        ∑ l₁ : ι, ∑ l₂ : ι, ∑ c : Fin d, Y l₁ (x l₁) c * Y l₂ (x l₂) c := by
    intro x
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun c _ ↦ by simp [RCLike.inner_apply, mul_comm]
  simp_rw [hexpand, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single l₁]
  · -- Diagonal term `l₁ = l₂`.
    have hdiag : ∀ x : ∀ l, α l,
        (∑ c : Fin d, (Cslib.Probability.PMF.pi p x).toReal * (Y l₁ (x l₁) c * Y l₁ (x l₁) c)) =
          (Cslib.Probability.PMF.pi p x).toReal * ‖Y l₁ (x l₁)‖ ^ 2 := by
      intro x
      rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
      congr 1
      refine Finset.sum_congr rfl fun c _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
    simp_rw [hdiag]
    exact Cslib.Probability.PMF.sum_pi_mul_eval p l₁ (fun a ↦ ‖Y l₁ a‖ ^ 2)
  · -- Off-diagonal term `l₂ ≠ l₁` vanishes by independence and zero mean.
    intro l₂ _ hne
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [sum_pi_mul_two_coords p hne.symm (fun a ↦ Y l₁ a c) (fun b ↦ Y l₂ b c)]
    have hzero : ∑ a : α l₁, (p l₁ a).toReal * Y l₁ a c = 0 := by
      have hc := congrFun (congrArg WithLp.ofLp (hmean l₁)) c
      simpa [WithLp.ofLp_sum] using hc
    rw [hzero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ l₁) h

/-- Second moment dominates variance for vector-valued random variables:
`𝔼[‖X - 𝔼[X]‖²] ≤ 𝔼[‖X‖²]`. -/
private theorem sum_norm_sq_sub_mean_le {α : Type*} [Fintype α] (μ : PMF α)
    (X : α → EuclideanSpace ℝ (Fin d)) :
    let m := ∑ a : α, (μ a).toReal • X a
    ∑ a : α, (μ a).toReal * ‖X a - m‖ ^ 2 ≤ ∑ a : α, (μ a).toReal * ‖X a‖ ^ 2 := by
  intro m
  have hexp : ∀ a : α, (μ a).toReal * ‖X a - m‖ ^ 2 =
      (μ a).toReal * ‖X a‖ ^ 2 - 2 * ⟪(μ a).toReal • X a, m⟫ + (μ a).toReal * ‖m‖ ^ 2 := by
    intro a
    rw [norm_sub_sq_real, inner_smul_left]
    simp only [conj_trivial]
    ring
  have hsum : ∑ a : α, (μ a).toReal * ‖X a - m‖ ^ 2 =
      (∑ a : α, (μ a).toReal * ‖X a‖ ^ 2) - 2 * ⟪∑ a : α, (μ a).toReal • X a, m⟫ +
      (∑ a : α, (μ a).toReal) * ‖m‖ ^ 2 := by
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner,
      ← Finset.sum_mul]
  rw [hsum, Cslib.Probability.PMF.sum_toReal, one_mul, real_inner_self_eq_norm_sq]
  linarith [sq_nonneg ‖m‖]

/-- Squared-distance sampling distribution on `Fin n` (when `0 < n`): picks point `i` with
probability `d_F^2(P i) / μ_F(P)` if `μ_F(P) > 0`, and uniformly otherwise. -/
noncomputable def distSqPMF (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hn : 0 < n) : PMF (Fin n) := by
  classical
  exact if hpos : 0 < price P F then
    PMF.ofFintype (fun i : Fin n ↦ ENNReal.ofReal (distSqWeight P F i)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ distSqWeight_nonneg P F i),
        sum_distSqWeight_eq_one P F hpos, ENNReal.ofReal_one])
  else @Cslib.Probability.PMF.uniformOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩

/-- Distribution of `r` i.i.d. squared-distance samples from `P` relative to `F`. -/
noncomputable def iidDistSqSample (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hn : 0 < n) (r : ℕ) :
    PMF (Fin r → Fin n) :=
  Cslib.Probability.PMF.pi fun _ : Fin r ↦ distSqPMF P F hn

/-- The `(U, V)` SVD relation for column `j` of `U` and `V`: `∑ i, U i j • P i = σ_j • v_j`. -/
private theorem sum_svd_left_smul_eq (P : Fin n → EuclideanSpace ℝ (Fin d))
    (U : Matrix.unitaryGroup (Fin n) ℝ) (V : Matrix.unitaryGroup (Fin d) ℝ)
    (hSVD : matrixOfPoints P = (U : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.OrderedSVD.rectDiag n d (fun j ↦ Matrix.OrderedSVD.singVal (matrixOfPoints P) j) *
      (V : Matrix (Fin d) (Fin d) ℝ)ᴴ)
    (j : Fin (min n d)) :
    ∑ i : Fin n, (U : Matrix (Fin n) (Fin n) ℝ) i ⟨j.1, lt_of_lt_of_le j.2 (min_le_left _ _)⟩ •
      P i =
    Matrix.OrderedSVD.singVal (matrixOfPoints P) j •
      WithLp.toLp 2 (fun c : Fin d ↦ (V : Matrix (Fin d) (Fin d) ℝ) c
        ⟨j.1, lt_of_lt_of_le j.2 (min_le_right _ _)⟩) := by
  have hUU : (U : Matrix (Fin n) (Fin n) ℝ)ᴴ * (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.1 U.2
  have hUM : (U : Matrix (Fin n) (Fin n) ℝ)ᴴ * matrixOfPoints P =
      Matrix.OrderedSVD.rectDiag n d (fun l ↦ Matrix.OrderedSVD.singVal (matrixOfPoints P) l) *
        (V : Matrix (Fin d) (Fin d) ℝ)ᴴ := by
    conv_lhs => rw [hSVD]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U : Matrix (Fin n) (Fin n) ℝ)ᴴ, hUU, Matrix.one_mul]
  ext c
  have hrc := congrFun (congrFun hUM ⟨j.1, lt_of_lt_of_le j.2 (min_le_left _ _)⟩) c
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
    matrixOfPoints_apply] at hrc
  rw [WithLp.ofLp_sum]
  simp only [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hrc]
  rw [Finset.sum_eq_single (⟨j.1, lt_of_lt_of_le j.2 (min_le_right _ _)⟩ : Fin d)]
  · simp [Matrix.OrderedSVD.rectDiag_apply]
  · intro l _ hl
    have hne : j.1 ≠ l.1 := fun heq ↦ hl (Fin.ext heq.symm)
    simp [Matrix.OrderedSVD.rectDiag_apply, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Column `j` of a unitary matrix `U` has squared Euclidean norm `1`. -/
private theorem sum_sq_unitary_col (U : Matrix.unitaryGroup (Fin n) ℝ) (j : Fin n) :
    ∑ i : Fin n, (U : Matrix (Fin n) (Fin n) ℝ) i j ^ 2 = 1 := by
  have hUU : (U : Matrix (Fin n) (Fin n) ℝ)ᴴ * (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.1 U.2
  have hjj := congrFun (congrFun hUU j) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.one_apply_eq] at hjj
  simpa only [sq] using hjj

/-- **Theorem 2.3 (`\thmlab{sample:a}`, i.i.d. version, Deshpande–Rademacher–Vempala–Wang 2006):**
For `r ≥ 1` i.i.d. squared-distance samples `S` from `P` relative to `F`, the best `k`-flat
`H ⊆ span(F ∪ S)` satisfies `𝔼[μ_H(P)] ≤ μ_opt(P, k) + (k / r) μ_F(P)`. -/
theorem expect_price_iidSample_le (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hn : 0 < n) (k : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ∑ S : Fin r → Fin n, (iidDistSqSample P F hn r S).toReal *
      price P (bestKFlatIn P (sampleSpan P F (Finset.univ.image S)) k) ≤
      optPrice P k + ((k : ℝ) / (r : ℝ)) * price P F := by
  classical
  -- Degenerate case `price P F = 0`: every point lies in `F`, so `bestKFlatIn` hits `optPrice`.
  by_cases hzero : price P F = 0
  · have hPsub : ∀ i : Fin n, P i ∈ F := fun i ↦ by
      have h0 : distSqToFlat (P i) F = 0 := by
        have hle := Finset.single_le_sum (f := fun j ↦ distSqToFlat (P j) F)
          (fun j _ ↦ distSqToFlat_nonneg _ _) (Finset.mem_univ i)
        rw [← price_eq_sum] at hle
        linarith [distSqToFlat_nonneg (P i) F]
      exact (distSqToFlat_eq_zero_iff (P i) F).1 h0
    have hopt_in : ∀ R : Finset (Fin n),
        price P (bestKFlatIn P (sampleSpan P F R) k) ≤ optPrice P k := fun R ↦ by
      have hopt : price P (bestKFlatIn P (sampleSpan P F R) k) ≤
          price P (optFlat P k) := by
        let G0 := (optFlat P k).map F.starProjection.toLinearMap
        have hG0_le : G0 ≤ sampleSpan P F R := by
          rintro x ⟨y, -, rfl⟩
          exact le_sampleSpan P F R (Submodule.starProjection_apply_mem F y)
        have hG0_dim : Module.finrank ℝ G0 ≤ k :=
          (Submodule.finrank_map_le _ _).trans (finrank_optFlat_le P k)
        have hG0_price : price P G0 ≤ price P (optFlat P k) := by
          rw [price_eq_sum, price_eq_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hpF : F.starProjection (P i) = P i :=
            Submodule.starProjection_eq_self_iff.2 (hPsub i)
          set q := (optFlat P k).starProjection (P i)
          have hqG0 : F.starProjection q ∈ G0 := ⟨q, Submodule.starProjection_apply_mem _ _, rfl⟩
          have hd : distToFlat (P i) G0 ≤ distToFlat (P i) (optFlat P k) := by
            calc distToFlat (P i) G0 ≤ ‖P i - F.starProjection q‖ :=
                  distToFlat_le_norm_sub _ _ hqG0
              _ = ‖F.starProjection (P i - q)‖ := by rw [map_sub, hpF]
              _ ≤ ‖P i - q‖ := Submodule.norm_starProjection_apply_le F _
              _ = distToFlat (P i) (optFlat P k) := (distToFlat_eq_norm_sub _ _).symm
          rw [distSqToFlat_eq_sq, distSqToFlat_eq_sq]
          exact pow_le_pow_left₀ (distToFlat_nonneg _ _) hd 2
        exact (bestKFlatIn_price_le P (sampleSpan P F R) k hG0_le hG0_dim).trans hG0_price
      simpa only [price_optFlat_eq_optPrice] using hopt
    rw [hzero, mul_zero, add_zero]
    exact Cslib.Probability.PMF.sum_mul_le (iidDistSqSample P F hn r) _ (optPrice P k)
      fun S ↦ hopt_in (Finset.univ.image S)
  -- Main case: `0 < price P F`.
  have hpos : 0 < price P F := lt_of_le_of_ne (price_nonneg P F) (Ne.symm hzero)
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨U, V, hSVD, -⟩ := Matrix.OrderedSVD.exists_svd_factorization_truncSVD (matrixOfPoints P) k
  set σ := Matrix.OrderedSVD.singVal (matrixOfPoints P)
  set μ := distSqPMF P F hn
  have hμ_apply : ∀ i : Fin n, (μ i).toReal = distSqWeight P F i := fun i ↦ by
    simp only [μ, distSqPMF, hpos, ↓reduceDIte, PMF.ofFintype_apply,
      ENNReal.toReal_ofReal (distSqWeight_nonneg P F i)]
  let e : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ P i - F.starProjection (P i)
  have he_norm_sq : ∀ i : Fin n, ‖e i‖ ^ 2 = distSqToFlat (P i) F := fun i ↦
    (distSqToFlat_eq_norm_sub_sq (P i) F).symm
  -- For each `j < min k (min n d)`, build the unbiased estimator `w S j` in `sampleSpan`.
  let uCol (j : Fin (min k (min n d))) (i : Fin n) : ℝ :=
    (U : Matrix (Fin n) (Fin n) ℝ) i
      ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 (min_le_right _ _)) (min_le_left _ _)⟩
  let vCol (j : Fin (min k (min n d))) : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun c : Fin d ↦ (V : Matrix (Fin d) (Fin d) ℝ) c
      ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 (min_le_right _ _)) (min_le_right _ _)⟩)
  let σj (j : Fin (min k (min n d))) : ℝ := σ ⟨j.1, lt_of_lt_of_le j.2 (min_le_right _ _)⟩
  let X (j : Fin (min k (min n d))) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
    if distSqWeight P F i = 0 then 0 else (uCol j i / distSqWeight P F i) • e i
  let yProj (j : Fin (min k (min n d))) : EuclideanSpace ℝ (Fin d) :=
    (σj j)⁻¹ • ∑ i : Fin n, uCol j i • F.starProjection (P i)
  let w (S : Fin r → Fin n) (j : Fin (min k (min n d))) : EuclideanSpace ℝ (Fin d) :=
    if σj j = 0 then 0 else yProj j + ((r : ℝ) * σj j)⁻¹ • ∑ l : Fin r, X j (S l)
  have hw_mem : ∀ (S : Fin r → Fin n) (j : Fin (min k (min n d))),
      w S j ∈ sampleSpan P F (Finset.univ.image S) := by
    intro S j
    simp only [w]
    split_ifs
    · exact Submodule.zero_mem _
    · refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun l _ ↦ ?_))
      · exact le_sampleSpan P F _ (Submodule.smul_mem _ _
          (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
            (Submodule.starProjection_apply_mem F (P i))))
      · simp only [X]
        split_ifs
        · exact Submodule.zero_mem _
        · exact Submodule.smul_mem _ _ (residual_mem_sampleSpan_of_mem P F
            (Finset.mem_image_of_mem S (Finset.mem_univ l)))
  -- Pointwise bound via `price_bestKFlatIn_le_optPrice_add_sum_sq`.
  have hpt : ∀ S : Fin r → Fin n,
      price P (bestKFlatIn P (sampleSpan P F (Finset.univ.image S)) k) ≤
        optPrice P k + ∑ j : Fin (min k (min n d)), σj j ^ 2 * ‖vCol j - w S j‖ ^ 2 :=
    fun S ↦ price_bestKFlatIn_le_optPrice_add_sum_sq P (sampleSpan P F (Finset.univ.image S)) k
      U V hSVD (w S) (hw_mem S)
  -- Mean of `X j` under `μ` equals `∑ i, uCol j i • e i`.
  have hX_mean : ∀ j : Fin (min k (min n d)),
      ∑ i : Fin n, (μ i).toReal • X j i = ∑ i : Fin n, uCol j i • e i := by
    intro j
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hμ_apply]
    simp only [X]
    by_cases hq0 : distSqWeight P F i = 0
    · simp only [hq0, ↓reduceIte, smul_zero]
      have hd0 : distSqToFlat (P i) F = 0 := by
        simp only [distSqWeight, hpos.ne', ↓reduceIte, div_eq_zero_iff, or_false] at hq0
        exact hq0
      have he0 : e i = 0 := by
        have hmem := (distSqToFlat_eq_zero_iff (P i) F).1 hd0
        simp [e, Submodule.starProjection_eq_self_iff.2 hmem]
      simp [he0]
    · simp only [hq0, ↓reduceIte, smul_smul, mul_div_cancel₀ _ hq0]
  -- Expected squared error for each singular index `j` is at most `price P F / r`.
  have hterm_le : ∀ j : Fin (min k (min n d)),
      ∑ S : Fin r → Fin n, (iidDistSqSample P F hn r S).toReal *
        (σj j ^ 2 * ‖vCol j - w S j‖ ^ 2) ≤ price P F / (r : ℝ) := by
    intro j
    by_cases hσ0 : σj j = 0
    · simp only [hσ0, zero_pow two_ne_zero, zero_mul, mul_zero, Finset.sum_const_zero]
      exact div_nonneg hpos.le hr_pos.le
    · set m_j := ∑ i : Fin n, uCol j i • e i
      have hdecomp : σj j • (vCol j - yProj j) = m_j := by
        have hsv := sum_svd_left_smul_eq P U V hSVD ⟨j.1, lt_of_lt_of_le j.2 (min_le_right _ _)⟩
        have hsplit : ∑ i : Fin n, uCol j i • P i =
            (∑ i : Fin n, uCol j i • F.starProjection (P i)) + m_j := by
          simp only [m_j, e, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← smul_add, add_sub_cancel]
        have hy : σj j • yProj j = ∑ i : Fin n, uCol j i • F.starProjection (P i) := by
          simp only [yProj, smul_smul, mul_inv_cancel₀ hσ0, one_smul]
        rw [smul_sub, hy]
        have : σj j • vCol j = ∑ i : Fin n, uCol j i • P i := hsv.symm
        rw [this, hsplit, add_sub_cancel_left]
      have hdiff_eq : ∀ S : Fin r → Fin n,
          σj j ^ 2 * ‖vCol j - w S j‖ ^ 2 =
            ((r : ℝ) ^ 2)⁻¹ * ‖∑ l : Fin r, (X j (S l) - m_j)‖ ^ 2 := by
        intro S
        have hw_val : w S j = yProj j + ((r : ℝ) * σj j)⁻¹ • ∑ l : Fin r, X j (S l) := by
          simp [w, hσ0]
        have hvec : σj j • (vCol j - w S j) = -((r : ℝ)⁻¹ • ∑ l : Fin r, (X j (S l) - m_j)) := by
          rw [hw_val, sub_add_eq_sub_sub, smul_sub, hdecomp, smul_smul, mul_inv,
            mul_comm (r : ℝ)⁻¹ (σj j)⁻¹, ← mul_assoc, mul_inv_cancel₀ hσ0, one_mul,
            Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            ← Nat.cast_smul_eq_nsmul ℝ r m_j, smul_sub, smul_smul, inv_mul_cancel₀ hr_pos.ne',
            one_smul, neg_sub]
        have hnorm : ‖σj j • (vCol j - w S j)‖ ^ 2 = σj j ^ 2 * ‖vCol j - w S j‖ ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        rw [← hnorm, hvec, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le),
          mul_pow, inv_pow]
      simp_rw [hdiff_eq, mul_left_comm _ (((r : ℝ) ^ 2)⁻¹), ← Finset.mul_sum]
      have hvar := sum_pi_norm_sq_sum_eq (fun _ : Fin r ↦ μ) (fun _ i ↦ X j i - m_j) (fun _ ↦ by
        simp only [smul_sub, Finset.sum_sub_distrib, hX_mean, ← Finset.sum_smul,
          Cslib.Probability.PMF.sum_toReal, one_smul]
        exact sub_self _)
      rw [iidDistSqSample, hvar]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h2nd : ∑ i : Fin n, (μ i).toReal * ‖X j i - m_j‖ ^ 2 ≤
          ∑ i : Fin n, (μ i).toReal * ‖X j i‖ ^ 2 := by
        simpa only [hX_mean] using sum_norm_sq_sub_mean_le μ (X j)
      have hX_sq : ∑ i : Fin n, (μ i).toReal * ‖X j i‖ ^ 2 ≤ price P F := by
        calc ∑ i : Fin n, (μ i).toReal * ‖X j i‖ ^ 2
            ≤ ∑ i : Fin n, uCol j i ^ 2 * price P F := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [hμ_apply]
              simp only [X]
              by_cases hq0 : distSqWeight P F i = 0
              · simp only [hq0, ↓reduceIte, norm_zero, zero_pow two_ne_zero, mul_zero]
                exact mul_nonneg (sq_nonneg _) hpos.le
              · simp only [hq0, ↓reduceIte, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
                  he_norm_sq]
                have hq_val : distSqWeight P F i = distSqToFlat (P i) F / price P F := by
                  simp [distSqWeight, hpos.ne']
                have hq_pos : 0 < distSqWeight P F i :=
                  lt_of_le_of_ne (distSqWeight_nonneg P F i) (Ne.symm hq0)
                have hcancel : distSqWeight P F i * ((uCol j i / distSqWeight P F i) ^ 2 *
                    distSqToFlat (P i) F) = uCol j i ^ 2 * price P F := by
                  rw [hq_val] at hq0 ⊢
                  have hd_ne : distSqToFlat (P i) F ≠ 0 := by
                    intro h0; simp [h0] at hq0
                  field_simp
                exact le_of_eq hcancel
          _ = (∑ i : Fin n, uCol j i ^ 2) * price P F := (Finset.sum_mul _ _ _).symm
          _ = price P F := by rw [sum_sq_unitary_col U, one_mul]
      calc ((r : ℝ) ^ 2)⁻¹ * ((r : ℝ) * ∑ i : Fin n, (μ i).toReal * ‖X j i - m_j‖ ^ 2)
          ≤ ((r : ℝ) ^ 2)⁻¹ * ((r : ℝ) * price P F) := by
            gcongr
            exact h2nd.trans hX_sq
        _ = price P F / (r : ℝ) := by field_simp
  -- Average the pointwise bound over `S ~ iidDistSqSample`.
  calc ∑ S : Fin r → Fin n, (iidDistSqSample P F hn r S).toReal *
        price P (bestKFlatIn P (sampleSpan P F (Finset.univ.image S)) k)
      ≤ ∑ S : Fin r → Fin n, (iidDistSqSample P F hn r S).toReal *
          (optPrice P k + ∑ j : Fin (min k (min n d)), σj j ^ 2 * ‖vCol j - w S j‖ ^ 2) :=
        Finset.sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_left (hpt S) ENNReal.toReal_nonneg
    _ = optPrice P k + ∑ j : Fin (min k (min n d)),
          ∑ S : Fin r → Fin n, (iidDistSqSample P F hn r S).toReal *
            (σj j ^ 2 * ‖vCol j - w S j‖ ^ 2) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          Cslib.Probability.PMF.sum_toReal, one_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
    _ ≤ optPrice P k + ∑ _j : Fin (min k (min n d)), price P F / (r : ℝ) := by
        gcongr with j _
        exact hterm_le j
    _ = optPrice P k + ((min k (min n d) : ℕ) : ℝ) * (price P F / (r : ℝ)) := by simp
    _ ≤ optPrice P k + (k : ℝ) * (price P F / (r : ℝ)) := by
        gcongr
        exact_mod_cast min_le_left k (min n d)
    _ = optPrice P k + ((k : ℝ) / (r : ℝ)) * price P F := by ring

/-- **Theorem 2.3 (`\thmlab{sample:a}`, Bernoulli `(s, F)`-sample version):**
For an independent Bernoulli `(s, F)`-sample `R` (`1 ≤ s`), the best `k`-flat
`H ⊆ span(F ∪ R)` satisfies `𝔼[μ_H(P)] ≤ μ_opt(P, k) + (k / (4 s)) μ_F(P)`. -/
theorem expect_price_bernoulliSample_le (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (k : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    ∑ R : Finset (Fin n), (bernoulliWeightedSample P F s R).toReal *
      price P (bestKFlatIn P (sampleSpan P F R) k) ≤
      optPrice P k + ((k : ℝ) / (4 * (s : ℝ))) * price P F := by
  classical
  -- Push expectation back to `bernoulliSampleVec P F s`.
  rw [bernoulliWeightedSample, Cslib.Probability.PMF.sum_map_mul]
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
  -- Case 1: `offFlatCount P F < 4 * s` (every off-flat point is included with probability `1`).
  by_cases hoff : 4 * s ≤ offFlatCount P F
  · have hpos : 0 < price P F := price_pos_of_offFlatCount_pos P F (by omega)
    have hc_ge : 4 * (s : ℝ) ≤ bernoulliScale P F s := by
      have h : 1 ≤ s ∧ 4 * s ≤ offFlatCount P F := ⟨hs, hoff⟩
      simp only [bernoulliScale, h, and_self, ↓reduceDIte]
      exact (exists_bernoulliScale P F hs hoff).choose_spec.1
    obtain ⟨U, V, hSVD, -⟩ :=
      Matrix.OrderedSVD.exists_svd_factorization_truncSVD (matrixOfPoints P) k
    set σ := Matrix.OrderedSVD.singVal (matrixOfPoints P)
    let pVec : Fin n → PMF Bool := fun i ↦ bernoulliPMF (inclusionProb P F s i)
    let prob (i : Fin n) : ℝ := inclusionProb P F s i
    let e : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ P i - F.starProjection (P i)
    have he_norm_sq : ∀ i : Fin n, ‖e i‖ ^ 2 = distSqToFlat (P i) F := fun i ↦
      (distSqToFlat_eq_norm_sub_sq (P i) F).symm
    let uCol (j : Fin (min k (min n d))) (i : Fin n) : ℝ :=
      (U : Matrix (Fin n) (Fin n) ℝ) i
        ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 (min_le_right _ _)) (min_le_left _ _)⟩
    let vCol (j : Fin (min k (min n d))) : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun c : Fin d ↦ (V : Matrix (Fin d) (Fin d) ℝ) c
        ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 (min_le_right _ _)) (min_le_right _ _)⟩)
    let σj (j : Fin (min k (min n d))) : ℝ := σ ⟨j.1, lt_of_lt_of_le j.2 (min_le_right _ _)⟩
    let yProj (j : Fin (min k (min n d))) : EuclideanSpace ℝ (Fin d) :=
      (σj j)⁻¹ • ∑ i : Fin n, uCol j i • F.starProjection (P i)
    let term (j : Fin (min k (min n d))) (i : Fin n) (b : Bool) : EuclideanSpace ℝ (Fin d) :=
      if prob i = 0 then 0
      else (if b then (prob i)⁻¹ else 0) • (uCol j i • e i)
    let w (v : Fin n → Bool) (j : Fin (min k (min n d))) : EuclideanSpace ℝ (Fin d) :=
      if σj j = 0 then 0 else yProj j + (σj j)⁻¹ • ∑ i : Fin n, term j i (v i)
    have hw_mem : ∀ (v : Fin n → Bool) (j : Fin (min k (min n d))),
        w v j ∈ sampleSpan P F (boolVecToFinset v) := by
      intro v j
      simp only [w]
      split_ifs
      · exact Submodule.zero_mem _
      · refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ ?_))
        · exact le_sampleSpan P F _ (Submodule.smul_mem _ _
            (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
              (Submodule.starProjection_apply_mem F (P i))))
        · simp only [term]
          split_ifs with hp0 hvi
          · exact Submodule.zero_mem _
          · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
              (residual_mem_sampleSpan_of_mem P F (Finset.mem_filter.2 ⟨Finset.mem_univ i, hvi⟩)))
          · simp
    have hpt : ∀ v : Fin n → Bool,
        price P (bestKFlatIn P (sampleSpan P F (boolVecToFinset v)) k) ≤
          optPrice P k + ∑ j : Fin (min k (min n d)), σj j ^ 2 * ‖vCol j - w v j‖ ^ 2 :=
      fun v ↦ price_bestKFlatIn_le_optPrice_add_sum_sq P (sampleSpan P F (boolVecToFinset v)) k
        U V hSVD (w v) (hw_mem v)
    -- If `prob i = 0`, then `e i = 0`.
    have he_zero_of_prob_zero : ∀ i : Fin n, prob i = 0 → e i = 0 := by
      intro i hp0
      have h1 : 1 ≤ s ∧ 4 * s ≤ offFlatCount P F := ⟨hs, hoff⟩
      have hmin0 : min (1 : ℝ) (bernoulliScale P F s * distSqWeight P F i) = 0 := by
        simpa [prob, inclusionProb, h1] using hp0
      have hcq : bernoulliScale P F s * distSqWeight P F i = 0 := by
        rcases min_cases (1 : ℝ) (bernoulliScale P F s * distSqWeight P F i) with ⟨h, _⟩ | ⟨h, _⟩
        · linarith
        · linarith
      have hq0 : distSqWeight P F i = 0 := by
        rcases mul_eq_zero.1 hcq with hc0 | hq0
        · linarith
        · exact hq0
      simp only [distSqWeight, hpos.ne', ↓reduceIte, div_eq_zero_iff, or_false] at hq0
      have hmem := (distSqToFlat_eq_zero_iff (P i) F).1 hq0
      simp [e, Submodule.starProjection_eq_self_iff.2 hmem]
    -- Each centered coordinate `Y j i b = term j i b - uCol j i • e i` has mean `0`.
    let Y (j : Fin (min k (min n d))) (i : Fin n) (b : Bool) : EuclideanSpace ℝ (Fin d) :=
      term j i b - uCol j i • e i
    have hY_mean : ∀ (j : Fin (min k (min n d))) (i : Fin n),
        ∑ b : Bool, (pVec i b).toReal • Y j i b = 0 := by
      intro j i
      rw [Fintype.sum_bool]
      have hpt_t : (pVec i true).toReal = prob i :=
        bernoulliPMF_true_toReal (inclusionProb_mem_Icc P F s i)
      have hpt_f : (pVec i false).toReal = 1 - prob i :=
        bernoulliPMF_false_toReal (inclusionProb_mem_Icc P F s i)
      simp only [hpt_t, hpt_f, Y, term]
      by_cases hp0 : prob i = 0
      · have he0 := he_zero_of_prob_zero i hp0
        simp [hp0, he0]
      · simp only [hp0, ↓reduceIte, Bool.false_eq_true, smul_sub, smul_smul, zero_mul, zero_smul,
          zero_sub, smul_neg]
        rw [← mul_assoc, mul_inv_cancel₀ hp0, one_mul, ← sub_smul, ← sub_eq_add_neg, ← sub_smul]
        convert zero_smul ℝ (e i)
        ring
    -- Bound expected squared error for each singular index `j` by `price P F / (4 s)`.
    have hterm_le : ∀ j : Fin (min k (min n d)),
        ∑ v : Fin n → Bool, (bernoulliSampleVec P F s v).toReal *
          (σj j ^ 2 * ‖vCol j - w v j‖ ^ 2) ≤ price P F / (4 * (s : ℝ)) := by
      intro j
      by_cases hσ0 : σj j = 0
      · simp only [hσ0, zero_pow two_ne_zero, zero_mul, mul_zero, Finset.sum_const_zero]
        exact div_nonneg hpos.le (by positivity)
      · have hdecomp : σj j • (vCol j - yProj j) = ∑ i : Fin n, uCol j i • e i := by
          have hsv := sum_svd_left_smul_eq P U V hSVD ⟨j.1, lt_of_lt_of_le j.2 (min_le_right _ _)⟩
          have hsplit : ∑ i : Fin n, uCol j i • P i =
              (∑ i : Fin n, uCol j i • F.starProjection (P i)) + ∑ i : Fin n, uCol j i • e i := by
            simp only [e, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ by rw [← smul_add, add_sub_cancel]
          have hy : σj j • yProj j = ∑ i : Fin n, uCol j i • F.starProjection (P i) := by
            simp only [yProj, smul_smul, mul_inv_cancel₀ hσ0, one_smul]
          rw [smul_sub, hy, ← hsv, hsplit, add_sub_cancel_left]
        have hdiff_eq : ∀ v : Fin n → Bool,
            σj j ^ 2 * ‖vCol j - w v j‖ ^ 2 = ‖∑ i : Fin n, Y j i (v i)‖ ^ 2 := by
          intro v
          have hw_val : w v j = yProj j + (σj j)⁻¹ • ∑ i : Fin n, term j i (v i) := by
            simp [w, hσ0]
          have hvec : σj j • (vCol j - w v j) = -∑ i : Fin n, Y j i (v i) := by
            rw [hw_val, sub_add_eq_sub_sub, smul_sub, hdecomp, smul_smul, mul_inv_cancel₀ hσ0,
              one_smul]
            simp only [Y, Finset.sum_sub_distrib, neg_sub]
          have hnorm : ‖σj j • (vCol j - w v j)‖ ^ 2 = σj j ^ 2 * ‖vCol j - w v j‖ ^ 2 := by
            rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          rw [← hnorm, hvec, norm_neg]
        simp_rw [hdiff_eq]
        rw [bernoulliSampleVec, sum_pi_norm_sq_sum_eq pVec (Y j) (hY_mean j)]
        have hcoord_le : ∀ i : Fin n,
            ∑ b : Bool, (pVec i b).toReal * ‖Y j i b‖ ^ 2 ≤
              uCol j i ^ 2 * (price P F / (4 * (s : ℝ))) := by
          intro i
          rw [Fintype.sum_bool]
          have hpi_mem := inclusionProb_mem_Icc P F s i
          have hpt_t : (pVec i true).toReal = prob i := bernoulliPMF_true_toReal hpi_mem
          have hpt_f : (pVec i false).toReal = 1 - prob i := bernoulliPMF_false_toReal hpi_mem
          simp only [hpt_t, hpt_f, Y, term]
          by_cases hp0 : prob i = 0
          · have he0 := he_zero_of_prob_zero i hp0
            simp only [hp0, ↓reduceIte, he0, smul_zero, sub_self, norm_zero, zero_pow two_ne_zero,
              mul_zero, add_zero]
            exact mul_nonneg (sq_nonneg _) (div_nonneg hpos.le (by positivity))
          · have hp_pos : 0 < prob i := lt_of_le_of_ne hpi_mem.1 (Ne.symm hp0)
            have ht_vec : (prob i)⁻¹ • (uCol j i • e i) - uCol j i • e i =
                ((prob i)⁻¹ - 1) • (uCol j i • e i) := by rw [sub_smul, one_smul]
            simp only [hp0, ↓reduceIte, Bool.false_eq_true, zero_smul, zero_sub, norm_neg, ht_vec,
              norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he_norm_sq]
            have halg : prob i * (((prob i)⁻¹ - 1) ^ 2 * (uCol j i ^ 2 * distSqToFlat (P i) F)) +
                (1 - prob i) * (uCol j i ^ 2 * distSqToFlat (P i) F) =
                ((1 - prob i) / prob i) * (uCol j i ^ 2 * distSqToFlat (P i) F) := by
              field_simp
              ring
            rw [halg]
            by_cases hp1 : prob i = 1
            · rw [hp1, sub_self, zero_div, zero_mul]
              exact mul_nonneg (sq_nonneg _) (div_nonneg hpos.le (by positivity))
            · have h1 : 1 ≤ s ∧ 4 * s ≤ offFlatCount P F := ⟨hs, hoff⟩
              have hprob_eq : prob i = bernoulliScale P F s * distSqWeight P F i := by
                have hmin : prob i = min 1 (bernoulliScale P F s * distSqWeight P F i) := by
                  simp [prob, inclusionProb, h1]
                rcases min_cases 1 (bernoulliScale P F s * distSqWeight P F i) with ⟨h, _⟩ | ⟨h, _⟩
                · exact absurd (hmin.trans h) hp1
                · exact hmin.trans h
              have h1sub : (1 - prob i) / prob i ≤ (prob i)⁻¹ := by
                rw [div_eq_mul_inv]
                exact mul_le_of_le_one_left (inv_nonneg.2 hp_pos.le) (by linarith [hpi_mem.1])
              have hbound : (prob i)⁻¹ * distSqToFlat (P i) F ≤ price P F / (4 * (s : ℝ)) := by
                have hq_val : distSqWeight P F i = distSqToFlat (P i) F / price P F := by
                  simp [distSqWeight, hpos.ne']
                have hd_ne : distSqToFlat (P i) F ≠ 0 := by
                  intro h0
                  apply hp0
                  rw [hprob_eq, hq_val, h0, zero_div, mul_zero]
                have hc_pos : 0 < bernoulliScale P F s := by linarith
                have hcancel : (prob i)⁻¹ * distSqToFlat (P i) F =
                    price P F / bernoulliScale P F s := by
                  rw [hprob_eq, hq_val]
                  field_simp
                rw [hcancel]
                exact div_le_div_of_nonneg_left hpos.le (by positivity) hc_ge
              calc ((1 - prob i) / prob i) * (uCol j i ^ 2 * distSqToFlat (P i) F)
                  ≤ (prob i)⁻¹ * (uCol j i ^ 2 * distSqToFlat (P i) F) :=
                    mul_le_mul_of_nonneg_right h1sub
                      (mul_nonneg (sq_nonneg _) (distSqToFlat_nonneg _ _))
                _ = uCol j i ^ 2 * ((prob i)⁻¹ * distSqToFlat (P i) F) := by ring
                _ ≤ uCol j i ^ 2 * (price P F / (4 * (s : ℝ))) :=
                    mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
        calc ∑ i : Fin n, ∑ b : Bool, (pVec i b).toReal * ‖Y j i b‖ ^ 2
            ≤ ∑ i : Fin n, uCol j i ^ 2 * (price P F / (4 * (s : ℝ))) :=
              Finset.sum_le_sum fun i _ ↦ hcoord_le i
          _ = (∑ i : Fin n, uCol j i ^ 2) * (price P F / (4 * (s : ℝ))) :=
              (Finset.sum_mul _ _ _).symm
          _ = price P F / (4 * (s : ℝ)) := by rw [sum_sq_unitary_col U, one_mul]
    calc ∑ v : Fin n → Bool, (bernoulliSampleVec P F s v).toReal *
          price P (bestKFlatIn P (sampleSpan P F (boolVecToFinset v)) k)
        ≤ ∑ v : Fin n → Bool, (bernoulliSampleVec P F s v).toReal *
            (optPrice P k + ∑ j : Fin (min k (min n d)), σj j ^ 2 * ‖vCol j - w v j‖ ^ 2) :=
          Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hpt v) ENNReal.toReal_nonneg
      _ = optPrice P k + ∑ j : Fin (min k (min n d)),
            ∑ v : Fin n → Bool, (bernoulliSampleVec P F s v).toReal *
              (σj j ^ 2 * ‖vCol j - w v j‖ ^ 2) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
            Cslib.Probability.PMF.sum_toReal, one_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
      _ ≤ optPrice P k + ∑ _j : Fin (min k (min n d)), price P F / (4 * (s : ℝ)) := by
          gcongr with j _
          exact hterm_le j
      _ = optPrice P k + ((min k (min n d) : ℕ) : ℝ) * (price P F / (4 * (s : ℝ))) := by simp
      _ ≤ optPrice P k + (k : ℝ) * (price P F / (4 * (s : ℝ))) := by
          gcongr
          exact_mod_cast min_le_left k (min n d)
      _ = optPrice P k + ((k : ℝ) / (4 * (s : ℝ))) * price P F := by ring
  · -- Case 2: `offFlatCount P F < 4 * s`: every vector in support contains all off-flat points,
    -- so `sampleSpan P F (boolVecToFinset v)` contains every `P i`, hence `bestKFlatIn` achieves
    -- `optPrice P k` on every supported outcome!
    have hsupp_le : ∀ v : Fin n → Bool, v ∈ (bernoulliSampleVec P F s).support →
        price P (bestKFlatIn P (sampleSpan P F (boolVecToFinset v)) k) ≤ optPrice P k := by
      intro v hv
      rw [bernoulliSampleVec, Cslib.Probability.PMF.mem_support_pi_iff] at hv
      have hPsub : ∀ i : Fin n, P i ∈ sampleSpan P F (boolVecToFinset v) := by
        intro i
        by_cases h0 : distSqToFlat (P i) F = 0
        · exact le_sampleSpan P F _ ((distSqToFlat_eq_zero_iff (P i) F).1 h0)
        · have hp1 : inclusionProb P F s i = 1 := by simp [inclusionProb, hoff, h0]
          have hvi : v i = true := by
            have hsup := hv i
            rw [hp1, PMF.mem_support_iff] at hsup
            cases hvb : v i
            · rw [hvb] at hsup
              simp [bernoulliPMF] at hsup
            · rfl
          exact mem_sampleSpan_of_mem P F (Finset.mem_filter.2 ⟨Finset.mem_univ i, hvi⟩)
      set G := sampleSpan P F (boolVecToFinset v)
      let G0 := (optFlat P k).map G.starProjection.toLinearMap
      have hG0_le : G0 ≤ G := by
        rintro x ⟨y, -, rfl⟩
        exact Submodule.starProjection_apply_mem G y
      have hG0_dim : Module.finrank ℝ G0 ≤ k :=
        (Submodule.finrank_map_le _ _).trans (finrank_optFlat_le P k)
      have hG0_price : price P G0 ≤ price P (optFlat P k) := by
        rw [price_eq_sum, price_eq_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hpG : G.starProjection (P i) = P i :=
          Submodule.starProjection_eq_self_iff.2 (hPsub i)
        set q := (optFlat P k).starProjection (P i)
        have hqG0 : G.starProjection q ∈ G0 := ⟨q, Submodule.starProjection_apply_mem _ _, rfl⟩
        have hd : distToFlat (P i) G0 ≤ distToFlat (P i) (optFlat P k) := by
          calc distToFlat (P i) G0 ≤ ‖P i - G.starProjection q‖ := distToFlat_le_norm_sub _ _ hqG0
            _ = ‖G.starProjection (P i - q)‖ := by rw [map_sub, hpG]
            _ ≤ ‖P i - q‖ := Submodule.norm_starProjection_apply_le G _
            _ = distToFlat (P i) (optFlat P k) := (distToFlat_eq_norm_sub _ _).symm
        rw [distSqToFlat_eq_sq, distSqToFlat_eq_sq]
        exact pow_le_pow_left₀ (distToFlat_nonneg _ _) hd 2
      exact ((bestKFlatIn_price_le P G k hG0_le hG0_dim).trans hG0_price).trans_eq
        (price_optFlat_eq_optPrice P k)
    have hsum_le : ∑ v : Fin n → Bool, (bernoulliSampleVec P F s v).toReal *
        price P (bestKFlatIn P (sampleSpan P F (boolVecToFinset v)) k) ≤ optPrice P k := by
      calc ∑ v : Fin n → Bool, (bernoulliSampleVec P F s v).toReal *
            price P (bestKFlatIn P (sampleSpan P F (boolVecToFinset v)) k)
          ≤ ∑ v : Fin n → Bool, (bernoulliSampleVec P F s v).toReal * optPrice P k := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            by_cases hv : v ∈ (bernoulliSampleVec P F s).support
            · exact mul_le_mul_of_nonneg_left (hsupp_le v hv) ENNReal.toReal_nonneg
            · have hz : bernoulliSampleVec P F s v = 0 := by
                simpa [PMF.mem_support_iff] using hv
              simp [hz]
        _ = optPrice P k := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
    have hnn : 0 ≤ ((k : ℝ) / (4 * (s : ℝ))) * price P F :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg k) (by positivity)) (price_nonneg P F)
    linarith

/-- Real-RAM operation cost for `Theorem 2.3` (`\thmlab{sample:a}`): computing distances to `F`
(dimension `u`), orthonormalizing `r` sampled points against `F` (`r ≤ n`), and extracting the
best `k`-flat inside `span(F ∪ R)` (`dim ≤ min (u + r) d`). -/
@[expose] def sampleACost (n d u r : ℕ) : ℕ :=
  projCost n d u + d * min r n * min (u + r) d + extractCost n d (min (u + r) d)

/-- `sampleACost` is monotone in the ambient flat dimension `u`. -/
theorem sampleACost_mono {n d u v r : ℕ} (h : u ≤ v) :
    sampleACost n d u r ≤ sampleACost n d v r := by
  simp only [sampleACost]
  have hmin : min (u + r) d ≤ min (v + r) d := min_le_min_right d (Nat.add_le_add_right h r)
  exact Nat.add_le_add
    (Nat.add_le_add (projCost_mono h) (Nat.mul_le_mul_left (d * min r n) hmin))
    (extractCost_mono hmin)

/-- `sampleACost n d u r` is `O(N (r + u + 1))` where `N = n d` (`Theorem 2.3`). -/
theorem sampleACost_le (n d u r : ℕ) :
    sampleACost n d u r ≤ 4 * (n * d) * (u + r + 1) := by
  simp only [sampleACost]
  have h1 : projCost n d u ≤ n * d * (u + r + 1) :=
    (projCost_le_mul n d u).trans (Nat.mul_le_mul_left (n * d) (by omega))
  have h2 : d * min r n * min (u + r) d ≤ n * d * (u + r + 1) := by
    calc d * min r n * min (u + r) d
        ≤ d * n * (u + r + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left d (min_le_right r n))
            ((min_le_left (u + r) d).trans (Nat.le_succ _))
      _ = n * d * (u + r + 1) := by ring
  have h3 : extractCost n d (min (u + r) d) ≤ 2 * (n * d) * (u + r + 1) := by
    calc extractCost n d (min (u + r) d)
        ≤ 2 * n * d * (min (u + r) d + 1) := extractCost_le_of_le_dim (min_le_right _ _)
      _ ≤ 2 * n * d * (u + r + 1) :=
          Nat.mul_le_mul_left (2 * n * d) (Nat.add_le_add_right (min_le_left _ _) 1)
      _ = 2 * (n * d) * (u + r + 1) := by ring
  calc projCost n d u + d * min r n * min (u + r) d + extractCost n d (min (u + r) d)
      ≤ n * d * (u + r + 1) + n * d * (u + r + 1) + 2 * (n * d) * (u + r + 1) :=
        Nat.add_le_add (Nat.add_le_add h1 h2) h3
    _ = 4 * (n * d) * (u + r + 1) := by ring

end AdaptiveSampling

end Papers.arxiv_1410_8802
