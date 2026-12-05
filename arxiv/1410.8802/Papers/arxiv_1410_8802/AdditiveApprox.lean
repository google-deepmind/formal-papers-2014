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

public import CslibFrontier.Probability.StochasticDomination.Adapted
public import Papers.arxiv_1410_8802.WeightedSample

import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High-Probability Additive Approximation and Iterative Refinement (`arXiv:1410.8802`)

This module formalizes Lemma 2.4 (`\lemlab{guaranteed}`), Lemma 2.5 (`\lemlab{easy}`), and
Remark 2.6 (`\remlab{slow:but:easy}`) of Sariel Har-Peled's *"Low Rank Matrix Approximation in
Linear Time"* (`arXiv:1410.8802`):

* **Lemma 2.4 (`\lemlab{guaranteed}`):** `guaranteedFlatWithCost` draws
  `t = max 1 ⌈log₂(1 / δ)⌉` independent Bernoulli `(s, F)`-samples with `s = max 1 ⌈4 k / ε⌉` and
  returns the best extracted `k`-flat among them together with its exact Real-RAM cost.
  `guaranteedFlat_prob_le` proves that `μ_H(P) ≤ (1 + ε / 2) μ_opt(P, k) + (ε / 2) μ_F(P)` holds
  with probability at least `1 - δ`, and `guaranteedCost_le` proves the `O(N (k / ε) log(1 / δ))`
  running-time bound.
* **Lemma 2.5 (`\lemlab{easy}`):** `refineFlatWithCost` runs `t = max 1 (16 ⌈log₂(10 c / δ)⌉)`
  adaptive halving rounds using `(20 k, F_i)`-samples followed by `guaranteedFlatWithCost` at
  `(ε / 10, δ / 10)`. Using `Cslib.Probability.PMF.seqCount_le_le`,
  `refineFlat_prob_le` proves `μ_G(P) ≤ (1 + ε) μ_opt(P, k)` with probability at least `1 - δ`,
  and `refineCost_le` proves the `O(N (k / ε) log(c / δ))` running-time bound.
* **Remark 2.6 (`\remlab{slow:but:easy}`):** `slowButEasy_prob_le` combines the `L_∞`-fitting
  geometric bridge (`lInftyApprox_to_l2Price_le`) with `refineFlatWithCost`.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1410_8802

open scoped BigOperators RealInnerProductSpace ENNReal

/-! ### Helper probability bounds -/

section ProbHelpers

/-- Discrete Markov inequality for a nonnegative function on a finite type. -/
private theorem pmf_markov_gt_le {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    (μ.toOuterMeasure {x | a₀ < f x}).toReal ≤ (∑ x, (μ x).toReal * f x) / a₀ := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, le_div_iff₀ ha₀, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hx : a₀ < f x
  · simp only [Set.mem_ofPred_eq, hx, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left hx.le ENNReal.toReal_nonneg
  · simp only [Set.mem_ofPred_eq, hx, ↓reduceIte, zero_mul]
    exact mul_nonneg ENNReal.toReal_nonneg (hf x)

/-- Product of failure probabilities over `t` independent trials from the same finite `PMF`. -/
private theorem pi_const_prob_forall_bad {α : Type*} [Finite α] (μ : PMF α) (t : ℕ)
    (bad : Set α) :
    ((Cslib.Probability.PMF.pi (fun _ : Fin t ↦ μ)).toOuterMeasure
      {xs : Fin t → α | ∀ j : Fin t, xs j ∈ bad}).toReal =
      ((μ.toOuterMeasure bad).toReal) ^ t := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  let f : Fin t → α → ℝ := fun _ a ↦ if a ∈ bad then (μ a).toReal else 0
  trans (∑ xs : Fin t → α, ∏ j : Fin t, f j (xs j))
  · refine Finset.sum_congr rfl fun xs _ ↦ ?_
    by_cases h : ∀ j : Fin t, xs j ∈ bad
    · have hmem : xs ∈ {xs : Fin t → α | ∀ j : Fin t, xs j ∈ bad} := h
      simp only [hmem, ↓reduceIte, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, f]
      refine Finset.prod_congr rfl fun j _ ↦ by simp [h j]
    · have hnot : xs ∉ {xs : Fin t → α | ∀ j : Fin t, xs j ∈ bad} := h
      simp only [hnot, ↓reduceIte]
      push Not at h
      obtain ⟨j₀, hj₀⟩ := h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [f, hj₀])
  · rw [← Fintype.prod_sum f]
    simp only [f, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Helper bound: `2 ^ (-t) ≤ δ` whenever `Real.log (1 / δ) / Real.log 2 ≤ t` and `0 < δ`. -/
private theorem half_pow_le_of_log_div_le {δ : ℝ} (hδ : 0 < δ) {t : ℕ}
    (ht : Real.log (1 / δ) / Real.log 2 ≤ (t : ℝ)) :
    (1 / 2 : ℝ) ^ t ≤ δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ hlog2, one_div] at ht
  rw [one_div, inv_pow, inv_le_comm₀ (pow_pos two_pos t) hδ, ← Real.rpow_natCast (2 : ℝ) t,
    Real.rpow_def_of_pos two_pos, ← Real.exp_log (inv_pos.2 hδ)]
  exact Real.exp_le_exp.2 (by linarith)

/-- Sharper upper tail for Bernoulli `(s, F)`-samples when `2 ≤ s`:
`Pr[8 * s ≤ R.card] < 1 / 16`. -/
private theorem weightedSample_prob_card_ge_eight_mul_lt_sixteenth {n d : ℕ}
    (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {s : ℕ} (hs : 2 ≤ s) :
    ((bernoulliWeightedSample P F s).toOuterMeasure {R : Finset (Fin n) | 8 * s ≤ R.card}).toReal
      < 1 / 16 := by
  have hs1 : 1 ≤ s := by omega
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have he3 : Real.exp (-(3 : ℝ)) < 1 / 16 := by
    have he : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h16 : (16 : ℝ) < Real.exp 3 := by
      have hpow : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hpow]
      nlinarith [sq_nonneg (Real.exp 1)]
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  exact (weightedSample_prob_card_ge_eight_mul_le_exp P F hs1).trans_lt
    ((Real.exp_le_exp.2 (by nlinarith)).trans_lt he3)

/-- Choose the flat of minimum fitting price among a nonempty finite family of flats. -/
noncomputable def bestOfFlats {n d m : ℕ} (hm : 0 < m)
    (P : Fin n → EuclideanSpace ℝ (Fin d))
    (Fs : Fin m → Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  Fs (Finset.exists_min_image Finset.univ (fun j : Fin m ↦ price P (Fs j))
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩).choose

/-- `bestOfFlats` returns one of the input flats `Fs j`. -/
theorem bestOfFlats_mem {n d m : ℕ} (hm : 0 < m)
    (P : Fin n → EuclideanSpace ℝ (Fin d))
    (Fs : Fin m → Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    ∃ j : Fin m, bestOfFlats hm P Fs = Fs j :=
  ⟨_, rfl⟩

/-- `bestOfFlats` achieves the minimum fitting price over all input flats `Fs j`. -/
theorem price_bestOfFlats_le {n d m : ℕ} (hm : 0 < m)
    (P : Fin n → EuclideanSpace ℝ (Fin d))
    (Fs : Fin m → Submodule ℝ (EuclideanSpace ℝ (Fin d))) (j : Fin m) :
    price P (bestOfFlats hm P Fs) ≤ price P (Fs j) :=
  (Finset.exists_min_image Finset.univ (fun i : Fin m ↦ price P (Fs i))
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩).choose_spec.2 j (Finset.mem_univ j)

end ProbHelpers

/-! ### Lemma 2.4 (`\lemlab{guaranteed}`) -/

section GuaranteedLemma

variable {n d : ℕ}

/-- Target sample parameter `s = max 1 ⌈4 k / ε⌉` for Lemma 2.4 (`\lemlab{guaranteed}`). -/
noncomputable def guaranteedSampleParam (k : ℕ) (ε : ℝ) : ℕ :=
  max 1 ⌈4 * (k : ℝ) / ε⌉₊

/-- Number of independent amplification trials `t = max 1 ⌈log₂(1 / δ)⌉` for Lemma 2.4. -/
noncomputable def guaranteedTrials (δ : ℝ) : ℕ :=
  max 1 ⌈Real.log (1 / δ) / Real.log 2⌉₊

/-- Candidate `k`-flat extracted from a single Bernoulli `(s, F)`-sample `R` in Lemma 2.4 (falls
back to `bestKFlatIn P F k` if `R.card > 8 s` to cap worst-case extraction cost). -/
noncomputable def guaranteedTrialFlat (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (k s : ℕ) (R : Finset (Fin n)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  if R.card ≤ 8 * s then
    extendFlatIn (bestKFlatIn P (sampleSpan P F R) k) ⊤ k
  else
    extendFlatIn (bestKFlatIn P F k) ⊤ k

/-- Real-RAM operation cost of `guaranteedFlatWithCost` (Lemma 2.4). -/
noncomputable def guaranteedCost (n d u k : ℕ) (ε δ : ℝ) : ℕ :=
  let s := guaranteedSampleParam k ε
  let t := guaranteedTrials δ
  projCost n d u + t * (n + sampleACost n d u (8 * s) + projCost n d k)

/-- Cost-instrumented randomized algorithm for Lemma 2.4 (`\lemlab{guaranteed}`). -/
noncomputable def guaranteedFlatWithCost (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (k : ℕ) (ε δ : ℝ) :
    PMF (Submodule ℝ (EuclideanSpace ℝ (Fin d)) × ℕ) :=
  let s := guaranteedSampleParam k ε
  let t := guaranteedTrials δ
  let ht : 0 < t := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  let batch : PMF (Fin t → Finset (Fin n)) :=
    Cslib.Probability.PMF.pi fun _ : Fin t ↦ bernoulliWeightedSample P F s
  batch.map fun Rs ↦
    (bestOfFlats ht P (fun j ↦ guaranteedTrialFlat P F k s (Rs j)),
      guaranteedCost n d (Module.finrank ℝ F) k ε δ)

/-- Every flat in the support of `guaranteedFlatWithCost` has dimension `≤ k` (and `= k` when
`k ≤ d`). -/
theorem guaranteedFlat_finrank_le (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (k : ℕ) (ε δ : ℝ)
    {H : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {cost : ℕ}
    (hmem : (H, cost) ∈ (guaranteedFlatWithCost P F k ε δ).support) :
    Module.finrank ℝ H ≤ k := by
  rw [guaranteedFlatWithCost, PMF.mem_support_map_iff] at hmem
  obtain ⟨Rs, -, hEq⟩ := hmem
  obtain ⟨rfl, -⟩ := Prod.mk.inj hEq
  have ht : 0 < guaranteedTrials δ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  obtain ⟨j, hj⟩ :=
    bestOfFlats_mem ht P (fun j ↦ guaranteedTrialFlat P F k (guaranteedSampleParam k ε) (Rs j))
  by_cases hcard : (Rs j).card ≤ 8 * guaranteedSampleParam k ε
  · have hval : bestOfFlats ht P
        (fun j ↦ guaranteedTrialFlat P F k (guaranteedSampleParam k ε) (Rs j)) =
        extendFlatIn (bestKFlatIn P (sampleSpan P F (Rs j)) k) ⊤ k := by
      rw [hj]; simp [guaranteedTrialFlat, hcard]
    rw [hval]
    exact finrank_extendFlatIn_le _ _ (finrank_bestKFlatIn_le _ _ _)
  · have hval : bestOfFlats ht P
        (fun j ↦ guaranteedTrialFlat P F k (guaranteedSampleParam k ε) (Rs j)) =
        extendFlatIn (bestKFlatIn P F k) ⊤ k := by
      rw [hj]; simp [guaranteedTrialFlat, hcard]
    rw [hval]
    exact finrank_extendFlatIn_le _ _ (finrank_bestKFlatIn_le _ _ _)

/-- When `k ≤ d`, every flat in the support of `guaranteedFlatWithCost` has dimension `k`. -/
theorem guaranteedFlat_finrank_eq (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {k : ℕ} (hkd : k ≤ d) (ε δ : ℝ)
    {H : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {cost : ℕ}
    (hmem : (H, cost) ∈ (guaranteedFlatWithCost P F k ε δ).support) :
    Module.finrank ℝ H = k := by
  rw [guaranteedFlatWithCost, PMF.mem_support_map_iff] at hmem
  obtain ⟨Rs, -, hEq⟩ := hmem
  obtain ⟨rfl, -⟩ := Prod.mk.inj hEq
  have ht : 0 < guaranteedTrials δ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  obtain ⟨j, hj⟩ :=
    bestOfFlats_mem ht P (fun j ↦ guaranteedTrialFlat P F k (guaranteedSampleParam k ε) (Rs j))
  have htop : k ≤ Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) := by
    simpa [finrank_top, finrank_euclideanSpace_fin] using hkd
  by_cases hcard : (Rs j).card ≤ 8 * guaranteedSampleParam k ε
  · have hval : bestOfFlats ht P
        (fun j ↦ guaranteedTrialFlat P F k (guaranteedSampleParam k ε) (Rs j)) =
        extendFlatIn (bestKFlatIn P (sampleSpan P F (Rs j)) k) ⊤ k := by
      rw [hj]; simp [guaranteedTrialFlat, hcard]
    rw [hval]
    exact finrank_extendFlatIn le_top (finrank_bestKFlatIn_le _ _ _) htop
  · have hval : bestOfFlats ht P
        (fun j ↦ guaranteedTrialFlat P F k (guaranteedSampleParam k ε) (Rs j)) =
        extendFlatIn (bestKFlatIn P F k) ⊤ k := by
      rw [hj]; simp [guaranteedTrialFlat, hcard]
    rw [hval]
    exact finrank_extendFlatIn le_top (finrank_bestKFlatIn_le _ _ _) htop

/-- **Lemma 2.4 (`\lemlab{guaranteed}`, correctness):** For any `ε > 0` and `0 < δ ≤ 1`, with
probability at least `1 - δ`, `guaranteedFlatWithCost` outputs a flat `H` with
`μ_H(P) ≤ (1 + ε / 2) μ_opt(P, k) + (ε / 2) μ_F(P)`. -/
theorem guaranteedFlat_prob_le (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (k : ℕ) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    let β := (1 + ε / 2) * optPrice P k + (ε / 2) * price P F
    1 - δ ≤ ((guaranteedFlatWithCost P F k ε δ).toOuterMeasure
      {out | price P out.1 ≤ β}).toReal := by
  classical
  intro β
  set s := guaranteedSampleParam k ε
  set t := guaranteedTrials δ
  have hs1 : 1 ≤ s := le_max_left 1 _
  have hs_ge : 4 * (k : ℝ) / ε ≤ (s : ℝ) := by
    have hnat : ⌈4 * (k : ℝ) / ε⌉₊ ≤ s := le_max_right 1 _
    exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
  have ht_ge : Real.log (1 / δ) / Real.log 2 ≤ (t : ℝ) := by
    have hnat : ⌈Real.log (1 / δ) / Real.log 2⌉₊ ≤ t := le_max_right 1 _
    exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
  -- Step 1: A single trial fails to achieve `price ≤ β` with probability at most `1 / 2`.
  let bad : Set (Finset (Fin n)) := {R | β < price P (guaranteedTrialFlat P F k s R)}
  have hsingle_fail : ((bernoulliWeightedSample P F s).toOuterMeasure bad).toReal ≤ 1 / 2 := by
    let Z : Finset (Fin n) → ℝ := fun R ↦
      price P (bestKFlatIn P (sampleSpan P F R) k) - optPrice P k
    have hZ_nn : ∀ R, 0 ≤ Z R := fun R ↦
      sub_nonneg.2 (optPrice_le_price P (finrank_bestKFlatIn_le _ _ _))
    have hEZ : ∑ R : Finset (Fin n), (bernoulliWeightedSample P F s R).toReal * Z R ≤
        (ε / 16) * price P F := by
      have hexp := expect_price_bernoulliSample_le P F k hs1
      have hsum : ∑ R : Finset (Fin n), (bernoulliWeightedSample P F s R).toReal * Z R =
          (∑ R, (bernoulliWeightedSample P F s R).toReal *
            price P (bestKFlatIn P (sampleSpan P F R) k)) - optPrice P k := by
        simp only [Z, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
          Cslib.Probability.PMF.sum_toReal, one_mul]
      have hcoeff : (k : ℝ) / (4 * (s : ℝ)) ≤ ε / 16 := by
        have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs1
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hmul := mul_le_mul_of_nonneg_left hs_ge hε.le
        rw [mul_div_cancel₀ _ hε.ne'] at hmul
        linarith
      have h1 : ((k : ℝ) / (4 * (s : ℝ))) * price P F ≤ (ε / 16) * price P F :=
        mul_le_mul_of_nonneg_right hcoeff (price_nonneg P F)
      linarith
    have hcard_tail := weightedSample_prob_card_ge_eight_mul_lt_quarter P F hs1
    by_cases hF0 : price P F = 0
    · -- If `price P F = 0`, then `𝔼[Z] ≤ 0`, so every supported small `R` has `Z R = 0`.
      have hbad_sub : ((bernoulliWeightedSample P F s).toOuterMeasure bad).toReal ≤
          ((bernoulliWeightedSample P F s).toOuterMeasure {R | 8 * s ≤ R.card}).toReal := by
        refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
        rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
        refine tsum_le_tsum fun R ↦ ?_
        by_cases hRbad : R ∈ bad
        · by_cases hsupp : R ∈ (bernoulliWeightedSample P F s).support
          · have hZ0 : Z R = 0 := by
              have hle : (bernoulliWeightedSample P F s R).toReal * Z R ≤ 0 := by
                have hsingle := Finset.single_le_sum
                  (f := fun R' ↦ (bernoulliWeightedSample P F s R').toReal * Z R')
                  (fun R' _ ↦ mul_nonneg ENNReal.toReal_nonneg (hZ_nn R')) (Finset.mem_univ R)
                rw [hF0, mul_zero] at hEZ
                linarith
              have hposR : 0 < (bernoulliWeightedSample P F s R).toReal :=
                ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 hsupp) (PMF.apply_ne_top _ R)
              have : Z R ≤ 0 := by nlinarith
              linarith [hZ_nn R]
            have hRgt : 8 * s ≤ R.card := by
              by_contra hlt
              push Not at hlt
              have hle_ext : price P (guaranteedTrialFlat P F k s R) ≤
                  price P (bestKFlatIn P (sampleSpan P F R) k) := by
                simp only [guaranteedTrialFlat, hlt.le, ↓reduceIte]
                exact price_anti P (le_extendFlatIn _ _ _)
              have hβ_ge : optPrice P k ≤ β := by
                simp only [β, hF0, mul_zero, add_zero]
                nlinarith [optPrice_nonneg P k]
              have hgt : β < price P (guaranteedTrialFlat P F k s R) := hRbad
              have : price P (bestKFlatIn P (sampleSpan P F R) k) = optPrice P k := by
                simp only [Z] at hZ0; linarith
              linarith
            simp [hRbad, hRgt]
          · have hz : bernoulliWeightedSample P F s R = 0 := by
              simpa [PMF.mem_support_iff] using hsupp
            simp [Set.indicator, hz]
        · simp [hRbad]
      linarith
    · -- Main case `0 < price P F`: union bound on `{8 s ≤ R.card}` and `{Z R > (ε / 2) price P F}`.
      have hFpos : 0 < price P F := lt_of_le_of_ne (price_nonneg P F) (Ne.symm hF0)
      have hmarkov : ((bernoulliWeightedSample P F s).toOuterMeasure
          {R | (ε / 2) * price P F < Z R}).toReal ≤ 1 / 8 := by
        have hm := pmf_markov_gt_le (bernoulliWeightedSample P F s) Z hZ_nn
          (a₀ := (ε / 2) * price P F) (by positivity)
        have hdiv : ((ε / 16) * price P F) / ((ε / 2) * price P F) = 1 / 8 := by
          field_simp
          ring
        calc _ ≤ (∑ R, (bernoulliWeightedSample P F s R).toReal * Z R) / ((ε / 2) * price P F) := hm
          _ ≤ ((ε / 16) * price P F) / ((ε / 2) * price P F) :=
              div_le_div_of_nonneg_right hEZ (by positivity)
          _ = 1 / 8 := hdiv
      have hsub : bad ⊆ {R | 8 * s ≤ R.card} ∪ {R | (ε / 2) * price P F < Z R} := by
        intro R hR
        by_cases hcard : 8 * s ≤ R.card
        · exact Or.inl hcard
        · right
          push Not at hcard
          have hle_ext : price P (guaranteedTrialFlat P F k s R) ≤
              price P (bestKFlatIn P (sampleSpan P F R) k) := by
            simp only [guaranteedTrialFlat, hcard.le, ↓reduceIte]
            exact price_anti P (le_extendFlatIn _ _ _)
          have hgt : β < price P (guaranteedTrialFlat P F k s R) := hR
          have hopt_nn : 0 ≤ optPrice P k := optPrice_nonneg P k
          change (ε / 2) * price P F < price P (bestKFlatIn P (sampleSpan P F R) k) - optPrice P k
          simp only [β] at hgt
          nlinarith
      have hunion := ENNReal.toReal_le_add
        ((MeasureTheory.measure_mono
            (μ := (bernoulliWeightedSample P F s).toOuterMeasure) hsub).trans
          (MeasureTheory.measure_union_le _ _))
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      linarith
  -- Step 2: Failure of the best of `t` independent trials implies all `t` trials failed.
  have hfail_le : ((guaranteedFlatWithCost P F k ε δ).toOuterMeasure
      {out | price P out.1 ≤ β}ᶜ).toReal ≤ δ := by
    let batch := Cslib.Probability.PMF.pi fun _ : Fin t ↦ bernoulliWeightedSample P F s
    have hpre : (guaranteedFlatWithCost P F k ε δ).toOuterMeasure {out | price P out.1 ≤ β}ᶜ ≤
        batch.toOuterMeasure {Rs : Fin t → Finset (Fin n) | ∀ j : Fin t, Rs j ∈ bad} := by
      rw [guaranteedFlatWithCost, PMF.toOuterMeasure_map_apply]
      refine MeasureTheory.measure_mono fun Rs hRs j ↦ ?_
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hRs
      have hbest := price_bestOfFlats_le (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
        P (fun i ↦ guaranteedTrialFlat P F k s (Rs i)) j
      exact lt_of_lt_of_le hRs hbest
    have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hpre
    rw [pi_const_prob_forall_bad] at hmono
    have hpow : ((bernoulliWeightedSample P F s).toOuterMeasure bad).toReal ^ t ≤ (1 / 2 : ℝ) ^ t :=
      pow_le_pow_left₀ ENNReal.toReal_nonneg hsingle_fail t
    exact (hmono.trans hpow).trans (half_pow_le_of_log_div_le hδ ht_ge)
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (guaranteedFlatWithCost P F k ε δ) {out | price P out.1 ≤ β}
  linarith

/-- **Lemma 2.4 (`\lemlab{guaranteed}`, running time):** For `dim F ≤ C_F * k`, `1 ≤ k`, `1 ≤ d`,
`0 < ε ≤ 1`, and `0 < δ ≤ 1 / 2`, the Real-RAM cost satisfies
`guaranteedCost n d (dim F) k ε δ ≤ C * (n * d) * (k / ε) * log (1 / δ)` with an explicit
universal constant depending only on `C_F`. -/
theorem guaranteedCost_le {u k C_F : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) (hu : u ≤ C_F * k)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (guaranteedCost n d u k ε δ : ℝ) ≤
      (200 * ((C_F : ℝ) + 45)) * ((n : ℝ) * (d : ℝ)) * ((k : ℝ) / ε) * Real.log (1 / δ) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by linarith
  have hd_pos : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogδ_ge : (0.69 : ℝ) ≤ Real.log (1 / δ) := by
    have h2 : (2 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
    exact hlog2_gt.le.trans (Real.log_le_log (by norm_num) h2)
  have hke_ge : (1 : ℝ) ≤ (k : ℝ) / ε := by
    rw [le_div_iff₀ hε0]; linarith
  -- Bound `s ≤ 5 * k / ε` and `t ≤ 3 * log(1 / δ)`.
  set s := guaranteedSampleParam k ε
  set t := guaranteedTrials δ
  have hs_le : (s : ℝ) ≤ 5 * ((k : ℝ) / ε) := by
    simp only [s, guaranteedSampleParam, Nat.cast_max, Nat.cast_one]
    have hceil : (⌈4 * (k : ℝ) / ε⌉₊ : ℝ) ≤ 4 * (k : ℝ) / ε + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h4 : 4 * (k : ℝ) / ε = 4 * ((k : ℝ) / ε) := by ring
    exact max_le (by linarith) (by linarith)
  have ht_le : (t : ℝ) ≤ 3 * Real.log (1 / δ) := by
    simp only [t, guaranteedTrials, Nat.cast_max, Nat.cast_one]
    have hq_nn : 0 ≤ Real.log (1 / δ) / Real.log 2 := div_nonneg (by linarith) (by linarith)
    have hceil : (⌈Real.log (1 / δ) / Real.log 2⌉₊ : ℝ) ≤ Real.log (1 / δ) / Real.log 2 + 1 :=
      (Nat.ceil_lt_add_one hq_nn).le
    have hdiv_le : Real.log (1 / δ) / Real.log 2 ≤ 1.5 * Real.log (1 / δ) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have h1_le : (1 : ℝ) ≤ 1.5 * Real.log (1 / δ) := by linarith
    exact max_le (by linarith) (by linarith)
  -- Bound `guaranteedCost` in `ℕ` first, then cast to `ℝ`.
  have hcost_nat : guaranteedCost n d u k ε δ ≤
      n * d * (u + 1) + t * (n * d * (1 + 4 * (u + 8 * s + 1) + (k + 1))) := by
    simp only [guaranteedCost]
    have hn : n ≤ n * d := Nat.le_mul_of_pos_right n hd
    have hsa := sampleACost_le n d u (8 * s)
    refine Nat.add_le_add (projCost_le_mul n d u) (Nat.mul_le_mul_left t ?_)
    calc n + sampleACost n d u (8 * s) + projCost n d k
        ≤ n * d + 4 * (n * d) * (u + 8 * s + 1) + n * d * (k + 1) :=
          Nat.add_le_add (Nat.add_le_add hn hsa) (projCost_le_mul n d k)
      _ = n * d * (1 + 4 * (u + 8 * s + 1) + (k + 1)) := by ring
  have hcost_real : (guaranteedCost n d u k ε δ : ℝ) ≤
      (n : ℝ) * (d : ℝ) * ((u : ℝ) + 1) +
        (t : ℝ) * ((n : ℝ) * (d : ℝ) * (1 + 4 * ((u : ℝ) + 8 * (s : ℝ) + 1) + ((k : ℝ) + 1))) := by
    exact_mod_cast hcost_nat
  have hu_le : (u : ℝ) ≤ (C_F : ℝ) * ((k : ℝ) / ε) := by
    have hu_r : (u : ℝ) ≤ (C_F : ℝ) * (k : ℝ) := by exact_mod_cast hu
    have hk_le : (k : ℝ) ≤ (k : ℝ) / ε := by
      rw [le_div_iff₀ hε0]; nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) C_F]
  have hk_le : (k : ℝ) ≤ (k : ℝ) / ε := by
    rw [le_div_iff₀ hε0]; nlinarith
  have hbracket : 1 + 4 * ((u : ℝ) + 8 * (s : ℝ) + 1) + ((k : ℝ) + 1) ≤
      (4 * (C_F : ℝ) + 167) * ((k : ℝ) / ε) := by
    nlinarith [hs_le, hu_le, hk_le, hke_ge]
  have hu1 : (u : ℝ) + 1 ≤ ((C_F : ℝ) + 1) * ((k : ℝ) / ε) := by nlinarith [hu_le, hke_ge]
  have hnd_nn : (0 : ℝ) ≤ (n : ℝ) * (d : ℝ) := by positivity
  have ht_nn : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  calc (guaranteedCost n d u k ε δ : ℝ)
      ≤ (n : ℝ) * (d : ℝ) * (((C_F : ℝ) + 1) * ((k : ℝ) / ε)) +
          (t : ℝ) * ((n : ℝ) * (d : ℝ) * ((4 * (C_F : ℝ) + 167) * ((k : ℝ) / ε))) := by
        refine hcost_real.trans (add_le_add (mul_le_mul_of_nonneg_left hu1 hnd_nn) ?_)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbracket hnd_nn) ht_nn
    _ ≤ (n : ℝ) * (d : ℝ) * (((C_F : ℝ) + 1) * ((k : ℝ) / ε)) * (2 * Real.log (1 / δ)) +
          (3 * Real.log (1 / δ)) *
            ((n : ℝ) * (d : ℝ) * ((4 * (C_F : ℝ) + 167) * ((k : ℝ) / ε))) := by
        refine add_le_add ?_ ?_
        · have h1 : (1 : ℝ) ≤ 2 * Real.log (1 / δ) := by linarith
          have hnn : 0 ≤ (n : ℝ) * (d : ℝ) * (((C_F : ℝ) + 1) * ((k : ℝ) / ε)) := by positivity
          nlinarith
        · exact mul_le_mul_of_nonneg_right ht_le (by positivity)
    _ = (14 * (C_F : ℝ) + 503) * (((n : ℝ) * (d : ℝ)) * ((k : ℝ) / ε) * Real.log (1 / δ)) := by
        ring
    _ ≤ (200 * ((C_F : ℝ) + 45)) * (((n : ℝ) * (d : ℝ)) * ((k : ℝ) / ε) * Real.log (1 / δ)) := by
        have hnn : 0 ≤ ((n : ℝ) * (d : ℝ)) * ((k : ℝ) / ε) * Real.log (1 / δ) := by
          have : 0 ≤ Real.log (1 / δ) := by linarith
          positivity
        have hcf : (0 : ℝ) ≤ C_F := Nat.cast_nonneg C_F
        exact mul_le_mul_of_nonneg_right (by linarith) hnn
    _ = (200 * ((C_F : ℝ) + 45)) * ((n : ℝ) * (d : ℝ)) * ((k : ℝ) / ε) * Real.log (1 / δ) := by
        ring

end GuaranteedLemma

/-! ### Lemma 2.5 (`\lemlab{easy}`) and Remark 2.6 (`\remlab{slow:but:easy}`) -/

section EasyLemma

variable {n d : ℕ}

/-- Number of adaptive halving iterations `t = max 1 (16 ⌈log₂(10 c / δ)⌉)` in Lemma 2.5. -/
noncomputable def halvingSteps (c δ : ℝ) : ℕ :=
  max 1 (16 * ⌈Real.log (10 * c / δ) / Real.log 2⌉₊)

/-- One adaptive halving step in Lemma 2.5 (`\lemlab{easy}`): draws a `(20 k, F)`-sample `R`; if
`R.card ≤ 160 k`, extracts the best `k`-flat `G ⊆ span(F ∪ R)` and keeps `G` if it strictly
improves the fitting price over `F`. -/
noncomputable def halvingStep (P : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    PMF (Submodule ℝ (EuclideanSpace ℝ (Fin d))) := by
  classical
  exact (bernoulliWeightedSample P F (20 * k)).map fun R ↦
    if R.card ≤ 160 * k then
      let G := extendFlatIn (bestKFlatIn P (sampleSpan P F R) k) ⊤ k
      if price P G < price P F then G else F
    else F

/-- Current flat at step `t` of a sequential history `h : Fin t → Flat` starting from `F₀`. -/
def currentFlat (F₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    ∀ t : ℕ, (Fin t → Submodule ℝ (EuclideanSpace ℝ (Fin d))) →
      Submodule ℝ (EuclideanSpace ℝ (Fin d))
  | 0, _ => F₀
  | t + 1, h => h (Fin.last t)

/-- History-dependent transition kernel for `Cslib.Probability.PMF.seqProcess`. -/
noncomputable def halvingKernel (P : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (F₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    ∀ t : ℕ, (Fin t → Submodule ℝ (EuclideanSpace ℝ (Fin d))) →
      PMF (Submodule ℝ (EuclideanSpace ℝ (Fin d))) :=
  fun t h ↦ halvingStep P k (currentFlat F₀ t h)

/-- One-step success event: either the current flat already has price `< 8 μ_opt(P, k)`, or the
next flat halves the price. -/
def halvingGoodEvent (P : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (F₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (t : ℕ)
    (h : Fin t → Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    Set (Submodule ℝ (EuclideanSpace ℝ (Fin d))) :=
  {F' | price P (currentFlat F₀ t h) < 8 * optPrice P k ∨
    price P F' ≤ (1 / 2 : ℝ) * price P (currentFlat F₀ t h)}

/-- Every halving step is monotone nonincreasing in fitting price. -/
private theorem halvingStep_price_le (P : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    {F' : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hmem : F' ∈ (halvingStep P k F).support) :
    price P F' ≤ price P F := by
  classical
  rw [halvingStep, PMF.mem_support_map_iff] at hmem
  obtain ⟨R, -, rfl⟩ := hmem
  dsimp only
  split_ifs with h1 h2
  · exact h2.le
  · exact le_rfl
  · exact le_rfl

/-- Every halving step keeps `dim F' ≤ max (dim F) k`. -/
private theorem halvingStep_finrank_le (P : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    {F' : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hmem : F' ∈ (halvingStep P k F).support) :
    Module.finrank ℝ F' ≤ max (Module.finrank ℝ F) k := by
  classical
  rw [halvingStep, PMF.mem_support_map_iff] at hmem
  obtain ⟨R, -, hEq⟩ := hmem
  by_cases h1 : R.card ≤ 160 * k
  · by_cases h2 : price P (extendFlatIn (bestKFlatIn P (sampleSpan P F R) k) ⊤ k) < price P F
    · have hval : F' = extendFlatIn (bestKFlatIn P (sampleSpan P F R) k) ⊤ k := by
        simpa [h1, h2] using hEq.symm
      rw [hval]
      exact (finrank_extendFlatIn_le _ _ (finrank_bestKFlatIn_le _ _ _)).trans (le_max_right _ _)
    · have hval : F' = F := by simpa [h1, h2] using hEq.symm
      rw [hval]
      exact le_max_left _ _
  · have hval : F' = F := by simpa [h1] using hEq.symm
    rw [hval]
    exact le_max_left _ _

/-- Each adaptive halving step succeeds with conditional probability at least `1 / 2`. -/
private theorem halvingStep_prob_good_ge_half (P : Fin n → EuclideanSpace ℝ (Fin d))
    {k : ℕ} (hk : 1 ≤ k) (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    (1 / 2 : ℝ) ≤ ((halvingStep P k F).toOuterMeasure
      {F' | price P F < 8 * optPrice P k ∨ price P F' ≤ (1 / 2 : ℝ) * price P F}).toReal := by
  classical
  by_cases hsmall : price P F < 8 * optPrice P k
  · have huniv : {F' : Submodule ℝ (EuclideanSpace ℝ (Fin d)) |
        price P F < 8 * optPrice P k ∨ price P F' ≤ (1 / 2 : ℝ) * price P F} = Set.univ := by
      ext F'; simp [hsmall]
    rw [huniv]
    have h1 : (halvingStep P k F).toOuterMeasure Set.univ = 1 := by
      let _ : MeasurableSpace (Submodule ℝ (EuclideanSpace ℝ (Fin d))) := ⊤
      rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.univ,
        MeasureTheory.measure_univ]
    rw [h1, ENNReal.toReal_one]
    norm_num
  · push Not at hsmall
    -- If `price P F = 0`, then `price P F' = 0 ≤ (1/2) * 0` deterministically.
    by_cases hF0 : price P F = 0
    · have huniv : (halvingStep P k F).toOuterMeasure
          {F' | price P F < 8 * optPrice P k ∨ price P F' ≤ (1 / 2 : ℝ) * price P F}ᶜ = 0 := by
        rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
        intro F' hsupp hF'
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_le] at hF'
        have hle := halvingStep_price_le P k F hsupp
        linarith [hF'.2]
      have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (halvingStep P k F)
        {F' | price P F < 8 * optPrice P k ∨ price P F' ≤ (1 / 2 : ℝ) * price P F}
      rw [huniv, ENNReal.toReal_zero, add_zero] at hadd
      linarith
    have hFpos : 0 < price P F := lt_of_le_of_ne (price_nonneg P F) (Ne.symm hF0)
    set s := 20 * k
    have hs2 : 2 ≤ s := by omega
    have hs1 : 1 ≤ s := by omega
    -- Bound expected price of `bestKFlatIn P (sampleSpan P F R) k` by `(11 / 80) * price P F`.
    have hexp : ∑ R : Finset (Fin n), (bernoulliWeightedSample P F s R).toReal *
        price P (bestKFlatIn P (sampleSpan P F R) k) ≤ (11 / 80 : ℝ) * price P F := by
      have h1 := expect_price_bernoulliSample_le P F k hs1
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
      have hratio : (k : ℝ) / (4 * (s : ℝ)) = 1 / 80 := by
        simp only [s, Nat.cast_mul, Nat.cast_ofNat]
        field_simp
        ring
      rw [hratio] at h1
      linarith
    have hmarkov : ((bernoulliWeightedSample P F s).toOuterMeasure
        {R | (1 / 2 : ℝ) * price P F < price P (bestKFlatIn P (sampleSpan P F R) k)}).toReal ≤
        11 / 40 := by
      have hm := pmf_markov_gt_le (bernoulliWeightedSample P F s)
        (fun R ↦ price P (bestKFlatIn P (sampleSpan P F R) k)) (fun _ ↦ price_nonneg _ _)
        (a₀ := (1 / 2 : ℝ) * price P F) (by positivity)
      have hdiv : ((11 / 80 : ℝ) * price P F) / ((1 / 2 : ℝ) * price P F) = 11 / 40 := by
        field_simp; ring
      calc _ ≤ (∑ R, (bernoulliWeightedSample P F s R).toReal *
              price P (bestKFlatIn P (sampleSpan P F R) k)) / ((1 / 2 : ℝ) * price P F) := hm
        _ ≤ ((11 / 80 : ℝ) * price P F) / ((1 / 2 : ℝ) * price P F) :=
            div_le_div_of_nonneg_right hexp (by positivity)
        _ = 11 / 40 := hdiv
    have hcard := weightedSample_prob_card_ge_eight_mul_lt_sixteenth P F hs2
    -- Relate failure of `halvingStep` to `8 * s ≤ R.card ∨ (1/2) price P F < price P G`.
    have hfail_le : ((halvingStep P k F).toOuterMeasure
        {F' | price P F < 8 * optPrice P k ∨ price P F' ≤ (1 / 2 : ℝ) * price P F}ᶜ).toReal ≤
        1 / 2 := by
      rw [halvingStep, PMF.toOuterMeasure_map_apply]
      have hsub : (fun R : Finset (Fin n) ↦
            if R.card ≤ 160 * k then
              let G := extendFlatIn (bestKFlatIn P (sampleSpan P F R) k) ⊤ k
              if price P G < price P F then G else F
            else F) ⁻¹'
          {F' | price P F < 8 * optPrice P k ∨ price P F' ≤ (1 / 2 : ℝ) * price P F}ᶜ ⊆
          {R : Finset (Fin n) | 8 * s ≤ R.card} ∪
          {R : Finset (Fin n) | (1 / 2 : ℝ) * price P F <
            price P (bestKFlatIn P (sampleSpan P F R) k)} := by
        intro R hR
        by_cases hrc : 8 * s ≤ R.card
        · exact Or.inl hrc
        · right
          push Not at hrc
          have h160 : R.card ≤ 160 * k := by omega
          simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, h160, ↓reduceIte,
            not_or, not_le] at hR
          set G := extendFlatIn (bestKFlatIn P (sampleSpan P F R) k) ⊤ k
          have hGle : price P G ≤ price P (bestKFlatIn P (sampleSpan P F R) k) :=
            price_anti P (le_extendFlatIn _ _ _)
          have hmin : price P (if price P G < price P F then G else F) ≤ price P G := by
            split_ifs with hlt
            · exact le_rfl
            · exact not_lt.1 hlt
          exact lt_of_lt_of_le hR.2 (hmin.trans hGle)
      have hunion := ENNReal.toReal_le_add
        ((MeasureTheory.measure_mono
            (μ := (bernoulliWeightedSample P F s).toOuterMeasure) hsub).trans
          (MeasureTheory.measure_union_le _ _))
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      linarith
    have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (halvingStep P k F)
      {F' | price P F < 8 * optPrice P k ∨ price P F' ≤ (1 / 2 : ℝ) * price P F}
    linarith

/-- Support factorization for one `Fin.snoc` step of `Cslib.Probability.PMF.seqProcess`. -/
private theorem mem_support_seqProcess_snoc {α : Type*}
    (step : ∀ t : ℕ, (Fin t → α) → PMF α) (t : ℕ) (hprev : Fin t → α) (a : α) :
    Fin.snoc (α := fun _ ↦ α) hprev a ∈ (Cslib.Probability.PMF.seqProcess step (t + 1)).support →
      hprev ∈ (Cslib.Probability.PMF.seqProcess step t).support ∧ a ∈ (step t hprev).support := by
  intro hmem
  rw [PMF.mem_support_iff, Cslib.Probability.PMF.seqProcess_apply, Fin.prod_univ_castSucc] at hmem
  simp only [Fin.val_castSucc, Fin.val_last] at hmem
  have h1 : (∏ j : Fin t, step j.1
      (fun l : Fin j.1 ↦
        Fin.snoc (α := fun _ ↦ α) hprev a (Fin.castLT l (lt_trans l.isLt j.castSucc.isLt)))
      (Fin.snoc (α := fun _ ↦ α) hprev a j.castSucc)) =
      Cslib.Probability.PMF.seqProcess step t hprev := by
    rw [Cslib.Probability.PMF.seqProcess_apply]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hfun : (fun l : Fin j.1 ↦
        Fin.snoc (α := fun _ ↦ α) hprev a (Fin.castLT l (lt_trans l.isLt j.castSucc.isLt))) =
        (fun l : Fin j.1 ↦ hprev (Fin.castLT l (lt_trans l.isLt j.isLt))) := by
      ext l
      have hcast : Fin.castLT l (lt_trans l.isLt j.castSucc.isLt) =
          (Fin.castLT l (lt_trans l.isLt j.isLt)).castSucc := rfl
      rw [hcast, Fin.snoc_castSucc]
    rw [hfun, Fin.snoc_castSucc]
  have h2 : step t (fun l : Fin t ↦
      Fin.snoc (α := fun _ ↦ α) hprev a (Fin.castLT l (lt_trans l.isLt (Fin.last t).isLt)))
      (Fin.snoc (α := fun _ ↦ α) hprev a (Fin.last t)) = step t hprev a := by
    have hfun : (fun l : Fin t ↦
        Fin.snoc (α := fun _ ↦ α) hprev a (Fin.castLT l (lt_trans l.isLt (Fin.last t).isLt))) =
        hprev := by
      ext l
      have hcast : Fin.castLT l (lt_trans l.isLt (Fin.last t).isLt) = l.castSucc := rfl
      rw [hcast, Fin.snoc_castSucc]
    rw [hfun, Fin.snoc_last]
  rw [h1, h2] at hmem
  exact ⟨(PMF.mem_support_iff _ _).2 (left_ne_zero_of_mul hmem),
    (PMF.mem_support_iff _ _).2 (right_ne_zero_of_mul hmem)⟩

/-- Deterministic trajectory lemma: along any supported trajectory `h` of length `t`, if
`price P F₀ ≤ c * optPrice P k` and at least `m` halving steps succeeded with `c ≤ 2 ^ m`, then
`price P (currentFlat F₀ t h) ≤ 8 * optPrice P k`. -/
private theorem price_currentFlat_le_eight_mul_of_seqCount
    (P : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (F₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    ∀ (t : ℕ) (h : Fin t → Submodule ℝ (EuclideanSpace ℝ (Fin d))),
      h ∈ (Cslib.Probability.PMF.seqProcess (halvingKernel P k F₀) t).support →
      price P (currentFlat F₀ t h) ≤ 8 * optPrice P k ∨
        price P (currentFlat F₀ t h) ≤
          (1 / 2 : ℝ) ^ (Cslib.Probability.PMF.seqCount (halvingGoodEvent P k F₀) t h) *
            price P F₀ := by
  intro t
  induction t with
  | zero =>
    intro h _
    right
    simp [currentFlat, Cslib.Probability.PMF.seqCount_zero]
  | succ t ih =>
    intro h hh
    obtain ⟨hprev, F_next, rfl⟩ : ∃ hprev F_next, h = Fin.snoc hprev F_next :=
      ⟨Fin.init h, h (Fin.last t), (Fin.snoc_init_self h).symm⟩
    have hsupp := mem_support_seqProcess_snoc (halvingKernel P k F₀) t hprev F_next hh
    have hstep_le : price P F_next ≤ price P (currentFlat F₀ t hprev) :=
      halvingStep_price_le P k (currentFlat F₀ t hprev) hsupp.2
    have hcur_snoc : currentFlat F₀ (t + 1) (Fin.snoc hprev F_next) = F_next := by
      simp [currentFlat]
    rw [hcur_snoc, Cslib.Probability.PMF.seqCount_snoc]
    classical
    rcases ih hprev hsupp.1 with hsmall | hpow
    · left
      exact hstep_le.trans hsmall
    · by_cases hgood : F_next ∈ halvingGoodEvent P k F₀ t hprev
      · simp only [hgood, ↓reduceIte]
        rcases hgood with hlt | hhalf
        · left
          exact hstep_le.trans hlt.le
        · right
          calc price P F_next
              ≤ (1 / 2 : ℝ) * price P (currentFlat F₀ t hprev) := hhalf
            _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^
                  Cslib.Probability.PMF.seqCount (halvingGoodEvent P k F₀) t hprev *
                  price P F₀) := mul_le_mul_of_nonneg_left hpow (by norm_num)
            _ = (1 / 2 : ℝ) ^
                  (Cslib.Probability.PMF.seqCount (halvingGoodEvent P k F₀) t hprev + 1) *
                  price P F₀ := by rw [pow_succ]; ring
      · simp only [hgood, ↓reduceIte, add_zero]
        right
        exact hstep_le.trans hpow

/-- Every flat produced by `seqProcess (halvingKernel P k F₀) t` has dimension at most
`max (dim F₀) k`. -/
private theorem finrank_currentFlat_le (P : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (F₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    ∀ (t : ℕ) (h : Fin t → Submodule ℝ (EuclideanSpace ℝ (Fin d))),
      h ∈ (Cslib.Probability.PMF.seqProcess (halvingKernel P k F₀) t).support →
      Module.finrank ℝ (currentFlat F₀ t h) ≤ max (Module.finrank ℝ F₀) k := by
  intro t
  induction t with
  | zero =>
    intro h _
    exact le_max_left _ _
  | succ t ih =>
    intro h hh
    obtain ⟨hprev, F_next, rfl⟩ : ∃ hprev F_next, h = Fin.snoc hprev F_next :=
      ⟨Fin.init h, h (Fin.last t), (Fin.snoc_init_self h).symm⟩
    have hsupp := mem_support_seqProcess_snoc (halvingKernel P k F₀) t hprev F_next hh
    have hcur_snoc : currentFlat F₀ (t + 1) (Fin.snoc hprev F_next) = F_next := by
      simp [currentFlat]
    rw [hcur_snoc]
    have h1 := halvingStep_finrank_le P k (currentFlat F₀ t hprev) hsupp.2
    have h2 := ih hprev hsupp.1
    omega

/-- Real-RAM cost of the `t`-step halving loop plus final Lemma 2.4 call in Lemma 2.5
(`\lemlab{easy}`). -/
noncomputable def refineCost (n d u k : ℕ) (c ε δ : ℝ) : ℕ :=
  let t := halvingSteps c δ
  let u' := max u k
  t * (n + sampleACost n d u' (160 * k) + projCost n d k) +
    guaranteedCost n d u' k (ε / 10) (δ / 10)

/-- Cost-instrumented randomized algorithm for Lemma 2.5 (`\lemlab{easy}`). -/
noncomputable def refineFlatWithCost (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (k : ℕ) (c ε δ : ℝ) :
    PMF (Submodule ℝ (EuclideanSpace ℝ (Fin d)) × ℕ) :=
  let t := halvingSteps c δ
  let u' := max (Module.finrank ℝ F) k
  let loopCost := t * (n + sampleACost n d u' (160 * k) + projCost n d k)
  (Cslib.Probability.PMF.seqProcess (halvingKernel P k F) t).bind fun h ↦
    let Ft := currentFlat F t h
    (guaranteedFlatWithCost P Ft k (ε / 10) (δ / 10)).map fun out ↦
      (out.1, loopCost + out.2)

/-- Every flat in the support of `refineFlatWithCost` has dimension `≤ k`. -/
theorem refineFlat_finrank_le (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (k : ℕ) (c ε δ : ℝ)
    {G : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {cost : ℕ}
    (hmem : (G, cost) ∈ (refineFlatWithCost P F k c ε δ).support) :
    Module.finrank ℝ G ≤ k := by
  rw [refineFlatWithCost, PMF.mem_support_bind_iff] at hmem
  obtain ⟨h, -, hmem2⟩ := hmem
  rw [PMF.mem_support_map_iff] at hmem2
  obtain ⟨⟨G', cost'⟩, hG', hEq⟩ := hmem2
  have hGG' : G = G' := (congrArg Prod.fst hEq).symm
  rw [hGG']
  exact guaranteedFlat_finrank_le P _ k _ _ hG'

/-- When `k ≤ d`, every flat in the support of `refineFlatWithCost` has dimension `k`. -/
theorem refineFlat_finrank_eq (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {k : ℕ} (hkd : k ≤ d) (c ε δ : ℝ)
    {G : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {cost : ℕ}
    (hmem : (G, cost) ∈ (refineFlatWithCost P F k c ε δ).support) :
    Module.finrank ℝ G = k := by
  rw [refineFlatWithCost, PMF.mem_support_bind_iff] at hmem
  obtain ⟨h, -, hmem2⟩ := hmem
  rw [PMF.mem_support_map_iff] at hmem2
  obtain ⟨⟨G', cost'⟩, hG', hEq⟩ := hmem2
  have hGG' : G = G' := (congrArg Prod.fst hEq).symm
  rw [hGG']
  exact guaranteedFlat_finrank_eq P _ hkd _ _ hG'

/-- Every execution path in the support of `refineFlatWithCost` has cost at most
`refineCost n d (dim F) k c ε δ`. -/
theorem refineFlat_cost_le_bound (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (k : ℕ) (c ε δ : ℝ)
    {G : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {cost : ℕ}
    (hmem : (G, cost) ∈ (refineFlatWithCost P F k c ε δ).support) :
    cost ≤ refineCost n d (Module.finrank ℝ F) k c ε δ := by
  rw [refineFlatWithCost, PMF.mem_support_bind_iff] at hmem
  obtain ⟨h, hh, hmem2⟩ := hmem
  rw [PMF.mem_support_map_iff] at hmem2
  obtain ⟨⟨G', cost'⟩, hG', hEq⟩ := hmem2
  have hcost : cost = halvingSteps c δ *
      (n + sampleACost n d (max (Module.finrank ℝ F) k) (160 * k) + projCost n d k) + cost' :=
    (congrArg Prod.snd hEq).symm
  rw [guaranteedFlatWithCost, PMF.support_map] at hG'
  obtain ⟨Rs, -, hEq'⟩ := hG'
  have hcost' : cost' = guaranteedCost n d (Module.finrank ℝ (currentFlat F _ h)) k (ε / 10)
      (δ / 10) := (congrArg Prod.snd hEq').symm
  have hdim_le : Module.finrank ℝ (currentFlat F _ h) ≤ max (Module.finrank ℝ F) k :=
    finrank_currentFlat_le P k F _ h hh
  have hmono_g : guaranteedCost n d (Module.finrank ℝ (currentFlat F _ h)) k (ε / 10) (δ / 10) ≤
      guaranteedCost n d (max (Module.finrank ℝ F) k) k (ε / 10) (δ / 10) := by
    simp only [guaranteedCost]
    exact Nat.add_le_add (projCost_mono hdim_le)
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (Nat.add_le_add_left (sampleACost_mono hdim_le) _) _))
  rw [hcost, hcost', refineCost]
  exact Nat.add_le_add_left hmono_g _

/-- **Lemma 2.5 (`\lemlab{easy}`, correctness):** Given `1 ≤ k`, `1 ≤ c`, `0 < ε`, `0 < δ ≤ 1`,
and a flat `F` with `μ_F(P) ≤ c · μ_opt(P, k)`, `refineFlatWithCost` outputs a `k`-flat `G` with
`μ_G(P) ≤ (1 + ε) μ_opt(P, k)` with probability at least `1 - δ`. -/
theorem refineFlat_prob_le (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {k : ℕ} (hk : 1 ≤ k)
    {c ε δ : ℝ} (hc : 1 ≤ c) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hF : price P F ≤ c * optPrice P k) :
    1 - δ ≤ ((refineFlatWithCost P F k c ε δ).toOuterMeasure
      {out | price P out.1 ≤ (1 + ε) * optPrice P k}).toReal := by
  set t := halvingSteps c δ
  have ht_ge : 16 * (Real.log (10 * c / δ) / Real.log 2) ≤ (t : ℝ) := by
    have h1 := Nat.le_ceil (Real.log (10 * c / δ) / Real.log 2)
    have h2 : (16 * ⌈Real.log (10 * c / δ) / Real.log 2⌉₊ : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast le_max_right 1 (16 * ⌈Real.log (10 * c / δ) / Real.log 2⌉₊)
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have h10c_gt : 1 < 10 * c / δ := by rw [one_lt_div hδ0]; linarith
  have hlog_pos : 0 < Real.log (10 * c / δ) := Real.log_pos h10c_gt
  -- Stage 1 failure: probability that `currentFlat F t h` exceeds `8 * optPrice P k` is `≤ δ / 10`.
  let pre : Set (Fin t → Submodule ℝ (EuclideanSpace ℝ (Fin d))) :=
    {h | price P (currentFlat F t h) ≤ 8 * optPrice P k}
  have hstage1_fail : ((Cslib.Probability.PMF.seqProcess (halvingKernel P k F) t).toOuterMeasure
      preᶜ).toReal ≤ δ / 10 := by
    have haz := Cslib.Probability.PMF.seqCount_le_le (halvingKernel P k F)
      (halvingGoodEvent P k F) (fun _ ↦ (1 / 2 : ℝ)) t
      (fun j _ h _ ↦ halvingStep_prob_good_ge_half P hk (currentFlat F j h))
      (ε := (t : ℝ) / 4) (by positivity)
    have hsub : (Cslib.Probability.PMF.seqProcess (halvingKernel P k F) t).toOuterMeasure preᶜ ≤
        (Cslib.Probability.PMF.seqProcess (halvingKernel P k F) t).toOuterMeasure
          {h | (Cslib.Probability.PMF.seqCount (halvingGoodEvent P k F) t h : ℝ) ≤
            (∑ _j ∈ Finset.range t, (1 / 2 : ℝ)) - (t : ℝ) / 4} := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
      refine tsum_le_tsum fun h ↦ ?_
      by_cases hpre : h ∈ preᶜ
      · by_cases hsupp : h ∈ (Cslib.Probability.PMF.seqProcess (halvingKernel P k F) t).support
        · have hlow : (Cslib.Probability.PMF.seqCount (halvingGoodEvent P k F) t h : ℝ) ≤
              (∑ _j ∈ Finset.range t, (1 / 2 : ℝ)) - (t : ℝ) / 4 := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            by_contra hgt
            push Not at hgt
            set m := Cslib.Probability.PMF.seqCount (halvingGoodEvent P k F) t h
            have hm_ge : Real.log c / Real.log 2 ≤ (m : ℝ) := by
              have hlogc : Real.log c ≤ Real.log (10 * c / δ) :=
                Real.log_le_log (by linarith) (by rw [le_div_iff₀ hδ0]; nlinarith)
              have hdiv : Real.log c / Real.log 2 ≤ Real.log (10 * c / δ) / Real.log 2 :=
                div_le_div_of_nonneg_right hlogc hlog2_pos.le
              linarith
            have hhalf_c : (1 / 2 : ℝ) ^ m * c ≤ 1 := by
              have h := half_pow_le_of_log_div_le (δ := c⁻¹) (inv_pos.2 (by linarith))
                (by simpa [one_div, inv_inv] using hm_ge)
              have := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ c)
              rwa [inv_mul_cancel₀ (by linarith : c ≠ 0)] at this
            have hprice_le : price P (currentFlat F t h) ≤ 8 * optPrice P k := by
              rcases price_currentFlat_le_eight_mul_of_seqCount P k F t h hsupp with h1 | h2
              · exact h1
              · calc price P (currentFlat F t h)
                    ≤ (1 / 2 : ℝ) ^ m * price P F := h2
                  _ ≤ (1 / 2 : ℝ) ^ m * (c * optPrice P k) :=
                      mul_le_mul_of_nonneg_left hF (by positivity)
                  _ = ((1 / 2 : ℝ) ^ m * c) * optPrice P k := by ring
                  _ ≤ 1 * optPrice P k :=
                      mul_le_mul_of_nonneg_right hhalf_c (optPrice_nonneg P k)
                  _ ≤ 8 * optPrice P k := by linarith [optPrice_nonneg P k]
            exact hpre hprice_le
          have hlow' : (Cslib.Probability.PMF.seqCount (halvingGoodEvent P k F) t h : ℝ) ≤
              (t : ℝ) * 2⁻¹ - (t : ℝ) / 4 := by
            simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, one_div] using hlow
          simp [hpre, hlow']
        · have hz : Cslib.Probability.PMF.seqProcess (halvingKernel P k F) t h = 0 := by
            simpa [PMF.mem_support_iff] using hsupp
          simp [Set.indicator, hz]
      · simp [hpre]
    have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hsub
    refine (hmono.trans haz).trans ?_
    have ht_pos : (0 : ℝ) < t := by
      have : 1 ≤ t := le_max_left 1 _
      exact_mod_cast this
    have hexp_arg : -2 * ((t : ℝ) / 4) ^ 2 / (t : ℝ) ≤ -Real.log (10 / δ) := by
      have halg : -2 * ((t : ℝ) / 4) ^ 2 / (t : ℝ) = -(t : ℝ) / 8 := by field_simp; ring
      rw [halg]
      have hlog10 : Real.log (10 / δ) ≤ Real.log (10 * c / δ) :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hδ0.le)
      have hdiv : Real.log (10 * c / δ) ≤ Real.log (10 * c / δ) / Real.log 2 := by
        rw [le_div_iff₀ hlog2_pos]
        nlinarith
      linarith
    calc Real.exp (-2 * ((t : ℝ) / 4) ^ 2 / (t : ℝ))
        ≤ Real.exp (-Real.log (10 / δ)) := Real.exp_le_exp.2 hexp_arg
      _ = δ / 10 := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  -- Stage 2: conditioned on `pre`, `guaranteedFlatWithCost` fails with probability `≤ δ / 10`.
  have hfail_total : ((refineFlatWithCost P F k c ε δ).toOuterMeasure
      {out | price P out.1 ≤ (1 + ε) * optPrice P k}ᶜ).toReal ≤ δ := by
    have hbind := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
      (Cslib.Probability.PMF.seqProcess (halvingKernel P k F) t)
      (fun h ↦ (guaranteedFlatWithCost P (currentFlat F t h) k (ε / 10) (δ / 10)).map
        fun out ↦ (out.1, halvingSteps c δ *
          (n + sampleACost n d (max (Module.finrank ℝ F) k) (160 * k) + projCost n d k) + out.2))
      pre {out | price P out.1 ≤ (1 + ε) * optPrice P k}ᶜ (error := δ / 10) (by positivity)
      (fun h _ hpre ↦ by
        have hg := guaranteedFlat_prob_le P (currentFlat F t h) k
          (ε := ε / 10) (δ := δ / 10) (by positivity) (by positivity)
        have hβ_le : (1 + ε / 10 / 2) * optPrice P k + ε / 10 / 2 * price P (currentFlat F t h) ≤
            (1 + ε) * optPrice P k := by
          have h8 : price P (currentFlat F t h) ≤ 8 * optPrice P k := hpre
          have hopt_nn : 0 ≤ optPrice P k := optPrice_nonneg P k
          nlinarith
        have hmap_le : (((guaranteedFlatWithCost P (currentFlat F t h) k (ε / 10) (δ / 10)).map
            fun out ↦ (out.1, halvingSteps c δ *
              (n + sampleACost n d (max (Module.finrank ℝ F) k) (160 * k) + projCost n d k) +
              out.2)).toOuterMeasure {out | price P out.1 ≤ (1 + ε) * optPrice P k}ᶜ).toReal ≤
            ((guaranteedFlatWithCost P (currentFlat F t h) k (ε / 10) (δ / 10)).toOuterMeasure
              {out | price P out.1 ≤
                (1 + ε / 10 / 2) * optPrice P k +
                  ε / 10 / 2 * price P (currentFlat F t h)}ᶜ).toReal := by
          refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
          rw [PMF.toOuterMeasure_map_apply]
          refine MeasureTheory.measure_mono fun out hout ↦ ?_
          simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hout ⊢
          linarith
        have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
          (guaranteedFlatWithCost P (currentFlat F t h) k (ε / 10) (δ / 10))
          {out | price P out.1 ≤
            (1 + ε / 10 / 2) * optPrice P k + ε / 10 / 2 * price P (currentFlat F t h)}
        linarith)
    change ((refineFlatWithCost P F k c ε δ).toOuterMeasure _).toReal ≤ _ at hbind
    linarith
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (refineFlatWithCost P F k c ε δ) {out | price P out.1 ≤ (1 + ε) * optPrice P k}
  linarith

/-- **Lemma 2.5 (`\lemlab{easy}`, running time):** For `dim F ≤ C_F * k`, `1 ≤ k`, `1 ≤ d`,
`1 ≤ c`, `0 < ε ≤ 1`, and `0 < δ ≤ 1 / 2`, `refineCost` satisfies
`refineCost n d (dim F) k c ε δ ≤ C * (n * d) * (k / ε) * log (c / δ)` with an explicit
constant depending only on `C_F`. -/
theorem refineCost_le {u k C_F : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) (hu : u ≤ C_F * k)
    {c ε δ : ℝ} (hc : 1 ≤ c) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (refineCost n d u k c ε δ : ℝ) ≤
      (20000 * ((C_F : ℝ) + 46)) * ((n : ℝ) * (d : ℝ)) * ((k : ℝ) / ε) * Real.log (c / δ) := by
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hcd_ge2 : (2 : ℝ) ≤ c / δ := by rw [le_div_iff₀ hδ0]; linarith
  have hlogcd_ge : (0.69 : ℝ) ≤ Real.log (c / δ) :=
    hlog2_gt.le.trans (Real.log_le_log (by norm_num) hcd_ge2)
  have hlog10 : Real.log 10 ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he2 : (7 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
    have he4 : Real.exp 4 = ((Real.exp 1) ^ 2) ^ 2 := by
      rw [← pow_mul, ← Real.exp_nat_mul]; norm_num
    rw [he4]
    nlinarith
  have hlog10cd : Real.log (10 * c / δ) ≤ 7 * Real.log (c / δ) := by
    rw [mul_div_assoc, Real.log_mul (by norm_num) (by positivity)]
    linarith
  have ht_le : (halvingSteps c δ : ℝ) ≤ 200 * Real.log (c / δ) := by
    simp only [halvingSteps, Nat.cast_max, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    have hlog10cd_nn : 0 ≤ Real.log (10 * c / δ) :=
      Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
    have hq_nn : 0 ≤ Real.log (10 * c / δ) / Real.log 2 :=
      div_nonneg hlog10cd_nn (by linarith)
    have hceil : (⌈Real.log (10 * c / δ) / Real.log 2⌉₊ : ℝ) ≤
        Real.log (10 * c / δ) / Real.log 2 + 1 := (Nat.ceil_lt_add_one hq_nn).le
    have hdiv : Real.log (10 * c / δ) / Real.log 2 ≤ 1.5 * Real.log (10 * c / δ) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have h16 : (16 : ℝ) * (⌈Real.log (10 * c / δ) / Real.log 2⌉₊ : ℝ) ≤
        200 * Real.log (c / δ) := by
      linarith
    exact max_le (by linarith) h16
  -- Bound the loop term and the `guaranteedCost` term separately.
  set u' := max u k
  have hu'_le : u' ≤ (C_F + 1) * k := by
    simp only [u', max_le_iff]
    refine ⟨hu.trans (Nat.mul_le_mul_right k (Nat.le_succ C_F)), ?_⟩
    calc k = 1 * k := (one_mul k).symm
      _ ≤ (C_F + 1) * k := Nat.mul_le_mul_right k (Nat.le_add_left 1 C_F)
  have hloop_nat : n + sampleACost n d u' (160 * k) + projCost n d k ≤
      n * d * (1 + 4 * (u' + 160 * k + 1) + (k + 1)) := by
    have hn : n ≤ n * d := Nat.le_mul_of_pos_right n hd
    have hsa := sampleACost_le n d u' (160 * k)
    calc n + sampleACost n d u' (160 * k) + projCost n d k
        ≤ n * d + 4 * (n * d) * (u' + 160 * k + 1) + n * d * (k + 1) :=
          Nat.add_le_add (Nat.add_le_add hn hsa) (projCost_le_mul n d k)
      _ = n * d * (1 + 4 * (u' + 160 * k + 1) + (k + 1)) := by ring
  have hk_le : (k : ℝ) ≤ (k : ℝ) / ε := by
    rw [le_div_iff₀ hε0]; nlinarith [show (0 : ℝ) < k by exact_mod_cast hk]
  have hke_ge : (1 : ℝ) ≤ (k : ℝ) / ε := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hu'_real : (u' : ℝ) ≤ ((C_F : ℝ) + 1) * ((k : ℝ) / ε) := by
    have h1 : (u' : ℝ) ≤ ((C_F : ℝ) + 1) * (k : ℝ) := by exact_mod_cast hu'_le
    nlinarith [Nat.cast_nonneg (α := ℝ) C_F]
  have hloop_step : (n + sampleACost n d u' (160 * k) + projCost n d k : ℝ) ≤
      (4 * (C_F : ℝ) + 652) * ((n : ℝ) * (d : ℝ)) * ((k : ℝ) / ε) := by
    have hnat_r : (n + sampleACost n d u' (160 * k) + projCost n d k : ℝ) ≤
        (n : ℝ) * (d : ℝ) * (1 + 4 * ((u' : ℝ) + 160 * (k : ℝ) + 1) + ((k : ℝ) + 1)) := by
      exact_mod_cast hloop_nat
    have hbr : 1 + 4 * ((u' : ℝ) + 160 * (k : ℝ) + 1) + ((k : ℝ) + 1) ≤
        (4 * (C_F : ℝ) + 652) * ((k : ℝ) / ε) := by
      nlinarith [hu'_real, hk_le, hke_ge]
    calc (n + sampleACost n d u' (160 * k) + projCost n d k : ℝ)
        ≤ (n : ℝ) * (d : ℝ) * ((4 * (C_F : ℝ) + 652) * ((k : ℝ) / ε)) :=
          hnat_r.trans (mul_le_mul_of_nonneg_left hbr (by positivity))
      _ = (4 * (C_F : ℝ) + 652) * ((n : ℝ) * (d : ℝ)) * ((k : ℝ) / ε) := by ring
  have hg_le := guaranteedCost_le (n := n) (d := d) (u := u') (k := k) (C_F := C_F + 1)
    hk hd hu'_le (ε := ε / 10) (δ := δ / 10) (by positivity) (by linarith) (by positivity)
    (by linarith)
  have hlog10d : Real.log (1 / (δ / 10)) ≤ 7 * Real.log (c / δ) := by
    have h1 : 1 / (δ / 10) ≤ 10 * c / δ := by
      have : 1 / (δ / 10) = 10 / δ := by field_simp
      rw [this]
      exact div_le_div_of_nonneg_right (by linarith) hδ0.le
    exact (Real.log_le_log (by positivity) h1).trans hlog10cd
  have hg_simp : (guaranteedCost n d u' k (ε / 10) (δ / 10) : ℝ) ≤
      (14000 * ((C_F : ℝ) + 46)) * ((n : ℝ) * (d : ℝ)) * ((k : ℝ) / ε) * Real.log (c / δ) := by
    have hdiv : (k : ℝ) / (ε / 10) = 10 * ((k : ℝ) / ε) := by field_simp
    have hcast : ((C_F + 1 : ℕ) : ℝ) + 45 = (C_F : ℝ) + 46 := by push_cast; ring
    rw [hdiv, hcast] at hg_le
    calc (guaranteedCost n d u' k (ε / 10) (δ / 10) : ℝ)
        ≤ (200 * ((C_F : ℝ) + 46)) * ((n : ℝ) * (d : ℝ)) * (10 * ((k : ℝ) / ε)) *
            Real.log (1 / (δ / 10)) := hg_le
      _ ≤ (200 * ((C_F : ℝ) + 46)) * ((n : ℝ) * (d : ℝ)) * (10 * ((k : ℝ) / ε)) *
            (7 * Real.log (c / δ)) :=
          mul_le_mul_of_nonneg_left hlog10d (by positivity)
      _ = (14000 * ((C_F : ℝ) + 46)) * ((n : ℝ) * (d : ℝ)) * ((k : ℝ) / ε) * Real.log (c / δ) := by
          ring
  have hloop_total : (halvingSteps c δ : ℝ) *
        (n + sampleACost n d u' (160 * k) + projCost n d k : ℝ) ≤
      (200 * (4 * (C_F : ℝ) + 652)) * ((n : ℝ) * (d : ℝ)) * ((k : ℝ) / ε) * Real.log (c / δ) := by
    calc (halvingSteps c δ : ℝ) * (n + sampleACost n d u' (160 * k) + projCost n d k : ℝ)
        ≤ (200 * Real.log (c / δ)) *
            ((4 * (C_F : ℝ) + 652) * ((n : ℝ) * (d : ℝ)) * ((k : ℝ) / ε)) :=
          mul_le_mul ht_le hloop_step (by positivity) (by linarith)
      _ = (200 * (4 * (C_F : ℝ) + 652)) * ((n : ℝ) * (d : ℝ)) * ((k : ℝ) / ε) *
            Real.log (c / δ) := by ring
  have hsplit : (refineCost n d u k c ε δ : ℝ) =
      (halvingSteps c δ : ℝ) * (n + sampleACost n d u' (160 * k) + projCost n d k : ℝ) +
        (guaranteedCost n d u' k (ε / 10) (δ / 10) : ℝ) := by
    simp only [refineCost, u']; push_cast; ring
  rw [hsplit]
  have hcf : (0 : ℝ) ≤ C_F := Nat.cast_nonneg C_F
  have hnn : 0 ≤ ((n : ℝ) * (d : ℝ)) * ((k : ℝ) / ε) * Real.log (c / δ) := by
    have : 0 ≤ Real.log (c / δ) := by linarith
    positivity
  calc _ ≤ (200 * (4 * (C_F : ℝ) + 652)) * ((n : ℝ) * (d : ℝ)) * ((k : ℝ) / ε) * Real.log (c / δ) +
          (14000 * ((C_F : ℝ) + 46)) * ((n : ℝ) * (d : ℝ)) * ((k : ℝ) / ε) * Real.log (c / δ) :=
        add_le_add hloop_total hg_simp
    _ = (14800 * (C_F : ℝ) + 774400) *
          (((n : ℝ) * (d : ℝ)) * ((k : ℝ) / ε) * Real.log (c / δ)) := by
        ring
    _ ≤ (20000 * ((C_F : ℝ) + 46)) *
          (((n : ℝ) * (d : ℝ)) * ((k : ℝ) / ε) * Real.log (c / δ)) :=
        mul_le_mul_of_nonneg_right (by linarith) hnn
    _ = (20000 * ((C_F : ℝ) + 46)) * ((n : ℝ) * (d : ℝ)) * ((k : ℝ) / ε) * Real.log (c / δ) := by
        ring

/-- **Remark 2.6 (`\remlab{slow:but:easy}`):** Combining any `k!`-approximate `L_∞`-fitting affine
`k`-subspace `A` with `refineFlatWithCost` at `c = n (k!)^2` yields a `(1 + ε)`-approximate
`k`-flat with probability at least `1 - δ` in `O(N (k / ε) (k log k + log (n / δ)))` time. -/
theorem slowButEasy_prob_le (P : Fin n → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : 1 ≤ k)
    (hn : 0 < n) (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) [Nonempty A]
    (hAdim : Module.finrank ℝ A.direction ≤ k)
    (hAapprox : ∀ i : Fin n, Metric.infDist (P i) (A : Set (EuclideanSpace ℝ (Fin d))) ≤
      (k.factorial : ℝ) *
        (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          fun j : Fin n ↦ distToFlat (P j) (optFlat P k)))
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let F : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (A : Set _)
    let c : ℝ := (n : ℝ) * (k.factorial : ℝ) ^ 2
    1 - δ ≤ ((refineFlatWithCost P F k c ε δ).toOuterMeasure
      {out | price P out.1 ≤ (1 + ε) * optPrice P k}).toReal := by
  intro F c
  have hgeo := lInftyApprox_to_l2Price_le P k hn A hAdim hAapprox
  have hc1 : 1 ≤ c := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hfac1 : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
    have : 1 ≤ (k.factorial : ℝ) ^ 2 := by nlinarith
    nlinarith
  exact refineFlat_prob_le P F hk hc1 hε hδ0 hδ1 hgeo.2

end EasyLemma

end Papers.arxiv_1410_8802
