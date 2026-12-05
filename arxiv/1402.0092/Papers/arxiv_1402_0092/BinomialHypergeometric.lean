module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Harremoës, "Mutual information of
   Contingency Tables and Related Inequalities", arXiv:1402.0092 (v1),
   https://arxiv.org/abs/1402.0092. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_1402_0092.Defs
public import «Papers».arxiv_1402_0092.ExponentialFamily
public import «Papers».arxiv_1402_0092.WaitingTimes
public import PaperLib.Probability.Concentration.Hypergeometric.Median
public import PaperLib.Probability.Distributions.BinomialTail.Okamoto
public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Probability.Distributions.Hypergeometric.Basic
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.Binomial
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.Distributions.Binomial.Complement

/-!
# Binomial and Hypergeometric Signed Log-Likelihood Inequalities

Formalization of the binomial and hypergeometric intersection and tail inequalities of
Peter Harremoës, "Mutual information of Contingency Tables and Related Inequalities"
(`arXiv:1402.0092v1`, 2014), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `binomial_Ici_eq_negativeBinomial_Iic`, `binomialSignedLogLik_eq_neg_negBinSignedLogLik`:
  exact waiting-time duality relating upper binomial tails `Pr(Bin(n, p) ≥ l)` to lower negative
  binomial tails `Pr(nb(p, l) ≤ n - l)` and negating signed log-likelihoods.
- `binomial_intersection_property_strict`, `binomial_intersection_property`: strict and
  non-strict Gaussian signed log-likelihood intersection inequalities for binomial distributions
  (Theorem 11 and the binomial case of Theorem 5).
- `chvatal_sharpened_hypergeometric_lt`, `errata_chvatal_missing_sqrt_counterexample`: sharpened
  Gaussian-scale Chvátal lower-tail bound for hypergeometric distributions (Corollary 13, Eq. (5)
  with the `1/2` power restored) and an explicit counterexample to the uncorrected formula printed
  without the square root.
- `hypergeometric_intersection_zero`, `hypergeometric_intersection_at_mean`: verification of the
  hypergeometric intersection conjecture at the empty cell `x = 0` (Theorem 17) and at the
  exact integer mean `x = n * r / N` (Theorem 18).

## Source correspondence

- Section 4 & Section 5 (`mutualarXiv.tex`, lines 521–528 & 597–644):
  `binomial_Ici_eq_negativeBinomial_Iic`, `binomialSignedLogLik_eq_neg_negBinSignedLogLik`,
  `binomial_intersection_property_strict`, `binomial_intersection_property`.
- Section 5 (`mutualarXiv.tex`, lines 650–657): `chvatal_sharpened_hypergeometric_lt`,
  `errata_chvatal_missing_sqrt_counterexample`.
- Appendix (`mutualarXiv.tex`, lines 1186–1240): `hypergeometric_intersection_zero`,
  `hypergeometric_intersection_at_mean`.
-/

open scoped ENNReal NNReal Nat Topology
open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter TauCeti.Probability

namespace Papers.arxiv_1402_0092

public section

/-! ### Binomial / Negative Binomial Tail and Signed Log-Likelihood Duality -/

private lemma multichoose_succ_natCast_eq_choose (m k : ℕ) :
    Ring.multichoose ((m + 1 : ℕ) : ℝ) k = (Nat.choose (m + k) k : ℝ) := by
  induction m generalizing k with
  | zero =>
    simp [Ring.multichoose_one]
  | succ m ihm =>
    induction k with
    | zero =>
      simp
    | succ k ihk =>
      have hcast : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast, Ring.multichoose_succ_succ, ihm (k + 1), ← hcast, ihk]
      have hidx : m + 1 + (k + 1) = (m + (k + 1)) + 1 := by omega
      rw [hidx, Nat.choose_succ_succ, Nat.cast_add]
      have hidx2 : m + 1 + k = m + (k + 1) := by omega
      rw [hidx2, add_comm]

private lemma sum_binomial_Icc_eq_sum_multichoose {m : ℕ} (n : ℕ) (hmn : m + 1 ≤ n) (p : ℝ) :
    ∑ j ∈ Finset.Icc (m + 1) n, (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) =
      ∑ k ∈ Finset.range (n - m), (Nat.choose (m + k) k : ℝ) * p ^ (m + 1) * (1 - p) ^ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero =>
    simp
  | succ d ih =>
    set n := m + 1 + d
    have hsucc : m + 1 + (d + 1) = n + 1 := by omega
    rw [hsucc]
    have hsub_eq : n + 1 - m = (n - m) + 1 := by omega
    rw [hsub_eq, Finset.sum_range_succ, ← ih (by omega)]
    have hIcc_split :
        ∑ j ∈ Finset.Icc (m + 1) (n + 1),
          ((n + 1).choose j : ℝ) * p ^ j * (1 - p) ^ (n + 1 - j) =
        ∑ j ∈ Finset.Icc (m + 1) (n + 1),
          ((n.choose (j - 1) : ℝ) * p ^ j * (1 - p) ^ (n + 1 - j) +
            (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n + 1 - j)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := by simp only [Finset.mem_Icc] at hj; omega
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hsub1 : n + 1 - (j' + 1) = n - j' := by omega
      simp only [Nat.add_sub_cancel, hsub1, Nat.choose_succ_succ, Nat.cast_add]
      ring
    rw [hIcc_split, Finset.sum_add_distrib]
    have hterm1 :
        ∑ j ∈ Finset.Icc (m + 1) (n + 1),
          (n.choose (j - 1) : ℝ) * p ^ j * (1 - p) ^ (n + 1 - j) =
        p * (n.choose m : ℝ) * p ^ m * (1 - p) ^ (n - m) +
          p * ∑ i ∈ Finset.Icc (m + 1) n, (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i) := by
      have hshift :
          ∑ j ∈ Finset.Icc (m + 1) (n + 1),
            (n.choose (j - 1) : ℝ) * p ^ j * (1 - p) ^ (n + 1 - j) =
          ∑ i ∈ Finset.Icc m n,
            p * ((n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i)) := by
        refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
        · intro i hi; simp only [Finset.mem_Icc] at hi
          exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj
          simp only [Finset.mem_Icc] at hj
          obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
          have hsub1 : n + 1 - (i + 1) = n - i := by omega
          simp only [Nat.add_sub_cancel, hsub1, pow_succ]
          ring
      rw [hshift, ← Finset.mul_sum]
      have hIcc_cons : Finset.Icc m n = insert m (Finset.Icc (m + 1) n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc_cons, Finset.sum_insert (by simp)]
      ring
    have hterm2 :
        ∑ j ∈ Finset.Icc (m + 1) (n + 1),
          (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n + 1 - j) =
        (1 - p) * ∑ j ∈ Finset.Icc (m + 1) n,
          (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) := by
      have hIcc_snoc : Finset.Icc (m + 1) (n + 1) = insert (n + 1) (Finset.Icc (m + 1) n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc_snoc, Finset.sum_insert (by simp), Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
        Nat.cast_zero, zero_mul, zero_mul, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
      have hsub1 : n + 1 - j = (n - j) + 1 := by omega
      rw [hsub1, pow_succ]
      ring
    rw [hterm1, hterm2]
    have hchoose_symm : (n.choose m : ℝ) = (Nat.choose (m + (n - m)) (n - m) : ℝ) := by
      have hmn_le : m ≤ n := by omega
      rw [Nat.add_sub_of_le hmn_le, Nat.choose_symm hmn_le]
    rw [← hchoose_symm, pow_succ]
    ring

/-- **Binomial / negative binomial tail duality** (`arXiv:1402.0092v1`, Section 5, lines 597–601):
for `1 ≤ l ≤ n` and `0 < p < 1`, the upper binomial tail `Pr(Bin(n, p) ≥ l)` equals the lower
negative binomial tail `Pr(nb(p, l) ≤ n - l)`. -/
theorem binomial_Ici_eq_negativeBinomial_Iic {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (ProbabilityTheory.binomial n p).real (Set.Ici l) =
      (negativeBinomialMeasure (l : ℝ) (p : ℝ)).real (Set.Iic (n - l)) := by
  have hl_nonneg : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
  have hp1_le : (p : ℝ) ≤ 1 := hp1.le
  have hnb_prob := isProbabilityMeasure_negativeBinomialMeasure hl_nonneg hp0 hp1_le
  have hbin_Ici :
      (ProbabilityTheory.binomial n p).real (Set.Ici l) =
        ∑ j ∈ Finset.Icc l n, (n.choose j : ℝ) * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (n - j) := by
    have hset : (Set.Ici l : Set ℕ) = (Set.Iic n \ Set.Iio l) ∪ Set.Ioi n := by
      ext j; simp only [Set.mem_Ici, Set.mem_union, Set.mem_sdiff, Set.mem_Iic, Set.mem_Iio,
        Set.mem_Ioi]; omega
    have hdisj : Disjoint (Set.Iic n \ Set.Iio l) (Set.Ioi n) := by
      rw [Set.disjoint_left]; intro j hj1 hj2; simp at hj1 hj2; omega
    have hIoi : (ProbabilityTheory.binomial n p).real (Set.Ioi n) = 0 := by
      have hae : ∀ᵐ j ∂(ProbabilityTheory.binomial n p), j ≤ n :=
        ae_le_of_hasLaw_binomial ⟨aemeasurable_id, Measure.map_id⟩
      rw [Measure.real, measure_mono_null (fun j hj ↦ by simpa using hj) hae, ENNReal.toReal_zero]
    rw [hset, measureReal_union hdisj .of_discrete, hIoi, add_zero]
    have hIcc_set : (Set.Iic n \ Set.Iio l : Set ℕ) = ↑(Finset.Icc l n) := by
      ext j; simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Iio, Finset.coe_Icc, Set.mem_Icc]; omega
    rw [hIcc_set, measureReal_def, ← sum_measure_singleton,
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    exact Finset.sum_congr rfl fun j _ ↦ binomial_real_singleton n j p
  have hnb_Iic :
      (negativeBinomialMeasure (l : ℝ) (p : ℝ)).real (Set.Iic (n - l)) =
        ∑ k ∈ Finset.range (n - l + 1),
          negativeBinomialWeightReal (l : ℝ) (p : ℝ) k := by
    rw [show (Set.Iic (n - l) : Set ℕ) = ⋃ k ∈ Finset.range (n - l + 1), ({k} : Set ℕ) by
      ext k; simp,
      measureReal_biUnion_finset (fun _ _ _ _ h ↦ by simp [h])
        (fun _ _ ↦ measurableSet_singleton _)]
    exact Finset.sum_congr rfl fun k _ ↦
      negativeBinomialMeasure_real_singleton hl_nonneg hp0 hp1_le k
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [add_comm 1 m] at hln hbin_Ici hnb_Iic ⊢
  rw [hbin_Ici, hnb_Iic, sum_binomial_Icc_eq_sum_multichoose n hln (p : ℝ)]
  have hsub_eq : n - (m + 1) + 1 = n - m := by omega
  rw [hsub_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [negativeBinomialWeightReal_eq_coeff (Nat.cast_nonneg (m + 1)) k,
    multichoose_succ_natCast_eq_choose]
  exact congrArg (fun z : ℝ ↦ ((m + k).choose k : ℝ) * z * (1 - (p : ℝ)) ^ k)
    (Real.rpow_natCast (p : ℝ) (m + 1)).symm

/-- **Signed log-likelihood duality** (`arXiv:1402.0092v1`, Section 5, lines 602–615):
for `1 ≤ l ≤ n` and `0 < p < 1`, `G_{bin(n, p)}(l) = -G_{nb(p, l)}(n - l)`. -/
theorem binomialSignedLogLik_eq_neg_negBinSignedLogLik {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    {p : ℝ} (hp0 : 0 < p) (_hp1 : p < 1) :
    binomialSignedLogLik n p l = -negBinSignedLogLik (l : ℝ) p (n - l) := by
  have hn1 : 1 ≤ n := hl.trans hln
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsub_cast : ((n - l : ℕ) : ℝ) = (n : ℝ) - (l : ℝ) := Nat.cast_sub hln
  have hden : ((n - l : ℕ) : ℝ) + (l : ℝ) = (n : ℝ) := by linarith
  have hpHat_eq : (l : ℝ) / (((n - l : ℕ) : ℝ) + (l : ℝ)) = (l : ℝ) / (n : ℝ) := by rw [hden]
  have hdiv_pHat : (l : ℝ) / ((l : ℝ) / (n : ℝ)) = (n : ℝ) := by field_simp [hl_pos.ne', hn_pos.ne']
  have hD_eq :
      (n : ℝ) * binaryKLDiv ((l : ℝ) / (n : ℝ)) p =
        ((l : ℝ) / ((l : ℝ) / (((n - l : ℕ) : ℝ) + (l : ℝ)))) *
          (((l : ℝ) / (((n - l : ℕ) : ℝ) + (l : ℝ))) *
              Real.log (((l : ℝ) / (((n - l : ℕ) : ℝ) + (l : ℝ))) / p) +
            (1 - (l : ℝ) / (((n - l : ℕ) : ℝ) + (l : ℝ))) *
              Real.log ((1 - (l : ℝ) / (((n - l : ℕ) : ℝ) + (l : ℝ))) / (1 - p))) := by
    rw [hpHat_eq, hdiv_pHat, binaryKLDiv_def]
  rw [binomialSignedLogLik_def, negBinSignedLogLik_def]
  dsimp only
  rw [← hD_eq]
  set D := (n : ℝ) * binaryKLDiv ((l : ℝ) / (n : ℝ)) p
  have hcond_iff : ((n - l : ℕ) : ℝ) < (l : ℝ) * (1 - p) / p ↔ (n : ℝ) * p < (l : ℝ) := by
    rw [hsub_cast, lt_div_iff₀ hp0]
    constructor <;> intro h <;> linarith
  rcases lt_trichotomy (l : ℝ) ((n : ℝ) * p) with hlt | heq | hgt
  · have hnot : ¬ ((n - l : ℕ) : ℝ) < (l : ℝ) * (1 - p) / p := by
      rw [hcond_iff]; linarith
    rw [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim,
      ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
  · have hq_eq : (l : ℝ) / (n : ℝ) = p := by
      rw [div_eq_iff hn_pos.ne', mul_comm]; exact heq
    have hD0 : D = 0 := by
      dsimp [D]; rw [hq_eq, binaryKLDiv_self, mul_zero]
    rw [hD0]
    split_ifs <;> simp
  · have hyes : ((n - l : ℕ) : ℝ) < (l : ℝ) * (1 - p) / p := hcond_iff.mpr hgt
    rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hgt.le h).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hyes).elim, neg_neg]

/-! ### Theorem 11 & Theorem 5 (Binomial Case): Binomial Intersection Property -/

private lemma binomialSignedLogLik_symm {n l : ℕ} (hln : l ≤ n) {p : ℝ} :
    binomialSignedLogLik n (1 - p) (n - l) = -binomialSignedLogLik n p l := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [binomialSignedLogLik_def, binaryKLDiv_def]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsub_cast : ((n - l : ℕ) : ℝ) = (n : ℝ) - (l : ℝ) := Nat.cast_sub hln
    have hq_symm : ((n - l : ℕ) : ℝ) / (n : ℝ) = 1 - (l : ℝ) / (n : ℝ) := by
      rw [hsub_cast]; field_simp [hn_pos.ne']
    have hD_symm :
        (n : ℝ) * binaryKLDiv (((n - l : ℕ) : ℝ) / (n : ℝ)) (1 - p) =
          (n : ℝ) * binaryKLDiv ((l : ℝ) / (n : ℝ)) p := by
      rw [hq_symm, binaryKLDiv_one_sub]
    rw [binomialSignedLogLik_def, binomialSignedLogLik_def]
    dsimp only
    rw [hD_symm]
    set D := (n : ℝ) * binaryKLDiv ((l : ℝ) / (n : ℝ)) p
    have hcond_iff : ((n - l : ℕ) : ℝ) < (n : ℝ) * (1 - p) ↔ (n : ℝ) * p < (l : ℝ) := by
      rw [hsub_cast]; constructor <;> intro h <;> linarith
    rcases lt_trichotomy (l : ℝ) ((n : ℝ) * p) with hlt | heq | hgt
    · have hnot : ¬ ((n - l : ℕ) : ℝ) < (n : ℝ) * (1 - p) := by
        rw [hcond_iff]; linarith
      rw [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim,
        ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, neg_neg]
    · have hq_eq : (l : ℝ) / (n : ℝ) = p := by
        rw [div_eq_iff hn_pos.ne', mul_comm]; exact heq
      have hD0 : D = 0 := by
        dsimp [D]; rw [hq_eq, binaryKLDiv_self, mul_zero]
      rw [hD0]
      split_ifs <;> simp
    · have hyes : ((n - l : ℕ) : ℝ) < (n : ℝ) * (1 - p) := hcond_iff.mpr hgt
      rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hgt.le h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hyes).elim]

private lemma binomial_symm_Iio {n l : ℕ} (hln : l ≤ n) (p : unitInterval) :
    (ProbabilityTheory.binomial n (unitInterval.symm p)).real (Set.Iio (n - l)) =
      1 - (ProbabilityTheory.binomial n p).real (Set.Iic l) := by
  have hmap := map_sub_binomial n p
  have hmeas : Measurable (fun k : ℕ ↦ n - k) := measurable_of_countable _
  have hpre : ((fun k : ℕ ↦ n - k) ⁻¹' Set.Iio (n - l)) ∩ Set.Iic n =
      Set.Ioi l ∩ Set.Iic n := by
    ext k
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio, Set.mem_Iic, Set.mem_Ioi]
    omega
  have hae : ∀ᵐ k ∂(ProbabilityTheory.binomial n p), k ≤ n :=
    ae_le_of_hasLaw_binomial ⟨aemeasurable_id, Measure.map_id⟩
  have hIoi_compl : (ProbabilityTheory.binomial n p).real (Set.Ioi l) =
      1 - (ProbabilityTheory.binomial n p).real (Set.Iic l) := by
    have hc : (Set.Iic l : Set ℕ)ᶜ = Set.Ioi l := by
      ext k; simp only [Set.mem_compl_iff, Set.mem_Iic, Set.mem_Ioi, not_le]
    rw [← hc, probReal_compl_eq_one_sub .of_discrete]
  have hnull_gt : ∀ S : Set ℕ, (ProbabilityTheory.binomial n p).real (S \ Set.Iic n) = 0 := by
    intro S
    have hsub : S \ Set.Iic n ⊆ {k : ℕ | ¬ k ≤ n} := fun k hk ↦ by
      simp only [Set.mem_sdiff, Set.mem_Iic] at hk
      exact hk.2
    rw [Measure.real, measure_mono_null hsub hae, ENNReal.toReal_zero]
  have hinter (S : Set ℕ) :
      (ProbabilityTheory.binomial n p).real S =
        (ProbabilityTheory.binomial n p).real (S ∩ Set.Iic n) := by
    have hunion : S = (S ∩ Set.Iic n) ∪ (S \ Set.Iic n) :=
      (Set.inter_union_sdiff S (Set.Iic n)).symm
    have hdisj : Disjoint (S ∩ Set.Iic n) (S \ Set.Iic n) := disjoint_inf_sdiff
    conv_lhs => rw [hunion, measureReal_union hdisj .of_discrete, hnull_gt, add_zero]
  rw [← hmap, map_measureReal_apply hmeas .of_discrete, hinter _, hpre, ← hinter _, hIoi_compl]

private lemma binomial_Iio_lt_Phi {n l : ℕ} (hl : l ≤ n) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (ProbabilityTheory.binomial n p).real (Set.Iio l) <
      Phi (binomialSignedLogLik n (p : ℝ) l) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · have hemp : (Set.Iio 0 : Set ℕ) = ∅ := by ext k; simp
    rw [hemp, measureReal_empty]
    exact Phi_pos _
  · have hcompl : (ProbabilityTheory.binomial n p).real (Set.Iio l) =
        1 - (ProbabilityTheory.binomial n p).real (Set.Ici l) := by
      have hc : (Set.Ici l : Set ℕ)ᶜ = Set.Iio l := by
        ext k; simp only [Set.mem_compl_iff, Set.mem_Ici, Set.mem_Iio, not_le]
      rw [← hc, probReal_compl_eq_one_sub .of_discrete]
    have hlt_nb := Phi_negBinSignedLogLik_lt (Nat.one_le_cast.mpr hl1) hp0 hp1 (n - l)
    rw [hcompl, binomial_Ici_eq_negativeBinomial_Iic hl1 hl hp0 hp1,
      binomialSignedLogLik_eq_neg_negBinSignedLogLik hl1 hl hp0 hp1, Phi_neg]
    linarith

/-- **Theorem 11 & Theorem 5 (Binomial case, strict form)** (`arXiv:1402.0092v1`, lines 521–528 &
621–644): for `0 < p < 1` and `0 ≤ l ≤ n`,
`Pr(Bin(n, p) < l) < Φ(G_{bin(n, p)}(l)) < Pr(Bin(n, p) ≤ l)`. -/
theorem binomial_intersection_property_strict {n l : ℕ} (hl : l ≤ n) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (ProbabilityTheory.binomial n p).real (Set.Iio l) <
      Phi (binomialSignedLogLik n (p : ℝ) l) ∧
    Phi (binomialSignedLogLik n (p : ℝ) l) <
      (ProbabilityTheory.binomial n p).real (Set.Iic l) := by
  refine ⟨binomial_Iio_lt_Phi hl hp0 hp1, ?_⟩
  set q := unitInterval.symm p
  have hq0 : 0 < (q : ℝ) := by simp [q, hp1]
  have hq1 : (q : ℝ) < 1 := by simp [q, hp0]
  have hsymm_lt := binomial_Iio_lt_Phi (Nat.sub_le n l) hq0 hq1
  rw [binomial_symm_Iio hl p] at hsymm_lt
  have hG_symm : binomialSignedLogLik n (q : ℝ) (n - l) = -binomialSignedLogLik n (p : ℝ) l := by
    simp only [q, unitInterval.coe_symm_eq]
    exact binomialSignedLogLik_symm hl
  rw [hG_symm, Phi_neg] at hsymm_lt
  linarith

/-- **Theorem 11** (`arXiv:1402.0092v1`, lines 621–636):
for `l ≤ n` and `0 < p < 1`,
`Pr(Bin(n, p) < l) ≤ Φ(G_{bin(n, p)}(l)) ≤ Pr(Bin(n, p) ≤ l)`. -/
theorem binomial_intersection_property {n l : ℕ} (hl : l ≤ n) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (ProbabilityTheory.binomial n p).real (Set.Iio l) ≤
      Phi (binomialSignedLogLik n (p : ℝ) l) ∧
    Phi (binomialSignedLogLik n (p : ℝ) l) ≤
      (ProbabilityTheory.binomial n p).real (Set.Iic l) :=
  ⟨(binomial_intersection_property_strict hl hp0 hp1).1.le,
    (binomial_intersection_property_strict hl hp0 hp1).2.le⟩

/-! ### Corollary 13: Sharpened Chvátal Bound for Hypergeometric Tails -/

private lemma sum_poissonBinomialWeight_mul_card :
    ∀ {n : ℕ} (p : Fin n → unitInterval),
      ∑ s : Finset (Fin n), (poissonBinomialWeight p s : ℝ) * (s.card : ℝ) =
        ∑ i : Fin n, (p i : ℝ)
  | 0, p => by
    rw [Finset.univ_unique]
    simp [Subsingleton.elim (default : Finset (Fin 0)) ∅]
  | n + 1, p => by
    classical
    let q : Fin n → unitInterval := fun i ↦ p i.succ
    let S : Finset (Fin (n + 1)) := Finset.univ.image Fin.succ
    have h0S : (0 : Fin (n + 1)) ∉ S := by
      simp [S]
    have huniv : (Finset.univ : Finset (Fin (n + 1))) = insert 0 S := by
      ext i
      refine ⟨fun _ ↦ ?_, fun _ ↦ Finset.mem_univ i⟩
      refine Fin.cases (Finset.mem_insert_self 0 S) (fun j ↦ ?_) i
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem Fin.succ (Finset.mem_univ j))
    have hpow_univ :
        (Finset.univ : Finset (Finset (Fin (n + 1)))) =
          S.powerset ∪ S.powerset.image (insert 0) := by
      rw [← Finset.powerset_univ, huniv, Finset.powerset_insert]
    have hdisj : Disjoint S.powerset (S.powerset.image (insert 0)) := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      rcases Finset.mem_image.mp hs2 with ⟨t, _, rfl⟩
      have hsub : insert (0 : Fin (n + 1)) t ⊆ S := Finset.mem_powerset.mp hs1
      exact h0S (hsub (Finset.mem_insert_self 0 t))
    have hpow_S : S.powerset =
        (Finset.univ : Finset (Finset (Fin n))).image (Finset.image Fin.succ) := by
      ext s
      rw [Finset.mem_powerset, Finset.mem_image]
      constructor
      · intro hs
        refine ⟨s.preimage (Fin.succ : Fin n → Fin (n + 1))
          (Fin.succ_injective n).injOn, Finset.mem_univ _, ?_⟩
        ext x
        rw [Finset.mem_image]
        constructor
        · rintro ⟨y, hy, hy_eq⟩
          rw [← hy_eq]
          exact Finset.mem_preimage.mp hy
        · intro hx
          rcases Finset.mem_image.mp (hs hx) with ⟨y, _, hy_eq⟩
          refine ⟨y, Finset.mem_preimage.mpr ?_, hy_eq⟩
          rw [hy_eq]
          exact hx
      · rintro ⟨t, _, rfl⟩ x hx
        rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
        exact Finset.mem_image_of_mem Fin.succ (Finset.mem_univ y)
    have hwt0 (t : Finset (Fin n)) :
        (poissonBinomialWeight p (Finset.image Fin.succ t) : ℝ) =
          (1 - (p 0 : ℝ)) * (poissonBinomialWeight q t : ℝ) := by
      rw [poissonBinomialWeight_def, poissonBinomialWeight_def]
      have hcard_c : (Finset.image Fin.succ t)ᶜ = insert 0 (Finset.image Fin.succ tᶜ) := by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp [Fin.succ_ne_zero]
        · intro j
          simp [(Fin.succ_injective n).eq_iff]
      rw [hcard_c, Finset.prod_insert (by simp [Fin.succ_ne_zero]),
        Finset.prod_image (Fin.succ_injective n).injOn,
        Finset.prod_image (Fin.succ_injective n).injOn]
      push_cast
      simp only [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, q]
      ring
    have hwt1 (t : Finset (Fin n)) :
        (poissonBinomialWeight p (insert 0 (Finset.image Fin.succ t)) : ℝ) =
          (p 0 : ℝ) * (poissonBinomialWeight q t : ℝ) := by
      rw [poissonBinomialWeight_def, poissonBinomialWeight_def]
      have hcard_c : (insert 0 (Finset.image Fin.succ t))ᶜ = Finset.image Fin.succ tᶜ := by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j
          simp [(Fin.succ_injective n).eq_iff, Fin.succ_ne_zero]
      rw [hcard_c, Finset.prod_insert (by simp [Fin.succ_ne_zero]),
        Finset.prod_image (Fin.succ_injective n).injOn,
        Finset.prod_image (Fin.succ_injective n).injOn]
      push_cast
      simp only [unitInterval.coe_toNNReal, q]
      ring
    rw [hpow_univ, Finset.sum_union hdisj, hpow_S, Finset.image_image,
      Finset.sum_image (fun t₁ _ t₂ _ h ↦
        Finset.image_injective (Fin.succ_injective n) h),
      Finset.sum_image (by
        intro t₁ _ t₂ _ h
        have h01 : (0 : Fin (n + 1)) ∉ Finset.image Fin.succ t₁ := by
          simp [Fin.succ_ne_zero]
        have h02 : (0 : Fin (n + 1)) ∉ Finset.image Fin.succ t₂ := by
          simp [Fin.succ_ne_zero]
        have h' : (insert (0 : Fin (n + 1)) (Finset.image Fin.succ t₁)).erase 0 =
            (insert (0 : Fin (n + 1)) (Finset.image Fin.succ t₂)).erase 0 :=
          congrArg (fun u : Finset (Fin (n + 1)) ↦ u.erase 0) h
        simp only [Finset.erase_insert h01, Finset.erase_insert h02] at h'
        exact Finset.image_injective (Fin.succ_injective n) h')]
    simp only [Function.comp_apply]
    have hsum_one : ∑ t : Finset (Fin n), (poissonBinomialWeight q t : ℝ) = 1 := by
      have h := sum_poissonBinomialWeight q
      exact_mod_cast h
    have htrans :
        ∑ x ∈ Finset.univ,
            (poissonBinomialWeight p (Finset.image Fin.succ x) : ℝ) *
              ((Finset.image Fin.succ x).card : ℝ) +
          ∑ x ∈ Finset.univ,
            (poissonBinomialWeight p (insert 0 (Finset.image Fin.succ x)) : ℝ) *
              ((insert 0 (Finset.image Fin.succ x)).card : ℝ) =
        (1 - (p 0 : ℝ)) * ∑ t : Finset (Fin n), (poissonBinomialWeight q t : ℝ) * (t.card : ℝ) +
          (p 0 : ℝ) * (∑ t : Finset (Fin n), (poissonBinomialWeight q t : ℝ) * (t.card : ℝ) +
            ∑ t : Finset (Fin n), (poissonBinomialWeight q t : ℝ)) := by
      simp only [Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [hwt0, Finset.card_image_of_injective _ (Fin.succ_injective n)]
        ring
      · rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [hwt1, Finset.card_insert_of_notMem (by simp [Fin.succ_ne_zero]),
          Finset.card_image_of_injective _ (Fin.succ_injective n), Nat.cast_add, Nat.cast_one]
        ring
    rw [htrans, hsum_one, sum_poissonBinomialWeight_mul_card q, Fin.sum_univ_succ]
    dsimp [q]
    ring

private lemma hypergeometric_eq_poissonBinomial_sum_eq {N r n : ℕ}
    (hr : r ≤ N) (hn : n ≤ N) {p : Fin n → unitInterval}
    (heq : hypergeometricMeasure N r n = poissonBinomialMeasure p) :
    ∑ i : Fin n, (p i : ℝ) = (n : ℝ) * (r : ℝ) / (N : ℝ) := by
  have h1 := integral_id_map_cast_hypergeometricMeasure (N := N) (K := r) (n := n) hr hn
  rw [heq, integral_map (by fun_prop) (by fun_prop), integral_poissonBinomialMeasure] at h1
  simpa only [id_eq, Function.comp_apply, smul_eq_mul, sum_poissonBinomialWeight_mul_card] using h1

/-- **Corollary 13, Eq. (5) (corrected)** (`arXiv:1402.0092v1`, Section 5, lines 650–657):
for `0 < r < N`, `0 < n < N`, and `x ≤ n * r / N`, the hypergeometric lower tail satisfies
`Pr(X < x) < Φ(-√(2 n D((x/n, 1 - x/n) ‖ (r/N, 1 - r/N))))`. -/
theorem chvatal_sharpened_hypergeometric_lt {N r n x : ℕ}
    (hN : 0 < N) (hr0 : 0 < r) (hrN : r < N) (hn0 : 0 < n) (hnN : n < N)
    (hx_mean : (x : ℝ) ≤ (n : ℝ) * (r : ℝ) / (N : ℝ)) :
    (hypergeometricMeasure N r n).real {j | j < x} <
      Phi (-Real.sqrt (2 * (n : ℝ) *
        binaryKLDiv ((x : ℝ) / (n : ℝ)) ((r : ℝ) / (N : ℝ)))) := by
  obtain ⟨p, hp_eq⟩ := exists_poissonBinomialMeasure_eq_hypergeometricMeasure hrN.le hnN.le
  have hsum := hypergeometric_eq_poissonBinomial_sum_eq hrN.le hnN.le hp_eq
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr0
  have hrN_lt : (r : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hrN
  have hq0 : 0 < (r : ℝ) / (N : ℝ) := div_pos hr_pos hN_pos
  have hq1 : (r : ℝ) / (N : ℝ) < 1 := (div_lt_one hN_pos).mpr hrN_lt
  let qbar : unitInterval := ⟨(r : ℝ) / (N : ℝ), hq0.le, hq1.le⟩
  have hqbar_sum :
      (⟨(∑ i : Fin n, (p i : ℝ)) / (n : ℝ),
        div_nonneg (Finset.sum_nonneg fun i _ ↦ (p i).2.1) (Nat.cast_nonneg n),
        div_le_one_of_le₀
          ((Finset.sum_le_sum fun i _ ↦ (p i).2.2).trans (by simp))
          (Nat.cast_nonneg n)⟩ : unitInterval) = qbar := by
    ext
    dsimp [qbar]
    rw [hsum]
    field_simp [hn_pos.ne']
  have hpb_le := poissonBinomial_Iio_le_binomial_Iio hn0 p x (hsum ▸ hx_mean)
  rw [hqbar_sum] at hpb_le
  have hx_le_mean : (x : ℝ) ≤ (n : ℝ) * (qbar : ℝ) := by
    dsimp [qbar]
    linarith [show (n : ℝ) * ((r : ℝ) / (N : ℝ)) = (n : ℝ) * (r : ℝ) / (N : ℝ) by ring]
  have hxn : x ≤ n := by
    have hx_lt_n : (x : ℝ) < (n : ℝ) := by
      calc (x : ℝ) ≤ (n : ℝ) * (qbar : ℝ) := hx_le_mean
        _ < (n : ℝ) * 1 := mul_lt_mul_of_pos_left hq1 hn_pos
        _ = (n : ℝ) := mul_one _
    exact_mod_cast hx_lt_n.le
  have hbin_lt := (binomial_intersection_property_strict hxn (p := qbar) hq0 hq1).1
  have hG_eq :
      binomialSignedLogLik n (qbar : ℝ) x =
        -Real.sqrt (2 * (n : ℝ) * binaryKLDiv ((x : ℝ) / (n : ℝ)) ((r : ℝ) / (N : ℝ))) := by
    rw [binomialSignedLogLik_def]
    dsimp only [qbar]
    rcases lt_or_eq_of_le hx_le_mean with hlt | heq
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim, mul_assoc]
    · have hq_eq : (x : ℝ) / (n : ℝ) = (r : ℝ) / (N : ℝ) := by
        dsimp [qbar] at heq
        rw [div_eq_iff hn_pos.ne', mul_comm]
        exact heq
      rw [hq_eq, binaryKLDiv_self, mul_zero, mul_zero, Real.sqrt_zero, neg_zero]
      split_ifs <;> simp
  rw [hp_eq]
  rw [hG_eq] at hbin_lt
  exact hpb_le.trans_lt hbin_lt

/-- **Counterexample to the uncorrected printed formula in Corollary 13, Eq. (5)**
(`arXiv:1402.0092v1`, line 654): omitting the `1/2` power on `2 * n * D(...)` fails at
`N = 20, r = 10, n = 10, x = 1`, where `Pr(X < 1) = 1 / 184756 > 5.4 × 10⁻⁶` while
`Φ(-2 n D) ≤ (1 / 2) exp(-18) < 10⁻⁸`. -/
theorem errata_chvatal_missing_sqrt_counterexample :
    ¬ ((hypergeometricMeasure 20 10 10).real {j | j < 1} <
      Phi (-(2 * (10 : ℝ) *
        binaryKLDiv ((1 : ℝ) / 10) ((10 : ℝ) / 20)))) := by
  have hlhs : (hypergeometricMeasure 20 10 10).real {j | j < 1} = 1 / 184756 := by
    have hset : ({j : ℕ | j < 1} : Set ℕ) = {0} := by
      ext j; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; omega
    rw [hset, hypergeometricMeasure_real_singleton (by omega : 10 ≤ 20) 0]
    norm_num [Nat.choose]
  have hkl_gt : (3 : ℝ) / 10 < binaryKLDiv ((1 : ℝ) / 10) ((10 : ℝ) / 20) := by
    rw [binaryKLDiv_def]
    have h1 : ((1 : ℝ) / 10) / ((10 : ℝ) / 20) = (1 : ℝ) / 5 := by norm_num
    have h2 : (1 - (1 : ℝ) / 10) / (1 - (10 : ℝ) / 20) = (9 : ℝ) / 5 := by norm_num
    rw [h1, h2, Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_one]
    have hlog9 : Real.log 9 = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
    have hpow3 : Real.log ((3 : ℝ) ^ 18) = 18 * Real.log 3 := by
      rw [Real.log_pow]; norm_num
    have hpow5 : Real.log ((5 : ℝ) ^ 10) = 10 * Real.log 5 := by
      rw [Real.log_pow]; norm_num
    have hexp3 : Real.exp 3 < (3 : ℝ) ^ 18 / (5 : ℝ) ^ 10 := by
      have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        _ < 3 ^ 3 := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
        _ < (3 : ℝ) ^ 18 / (5 : ℝ) ^ 10 := by norm_num
    have hlog_gt : (3 : ℝ) < 18 * Real.log 3 - 10 * Real.log 5 := by
      rw [← hpow3, ← hpow5, ← Real.log_div (by norm_num) (by norm_num)]
      exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp3
    rw [hlog9]
    linarith
  set u := 2 * (10 : ℝ) * binaryKLDiv ((1 : ℝ) / 10) ((10 : ℝ) / 20)
  have hu_gt : (6 : ℝ) < u := by dsimp [u]; linarith
  have hu_nonneg : (0 : ℝ) ≤ u := by linarith
  have hPhi_le := Phi_neg_le_half_exp hu_nonneg
  have hexp_le : Real.exp (-(u ^ 2) / 2) ≤ (1 / 2 : ℝ) ^ 18 := by
    have hsq : (18 : ℝ) ≤ u ^ 2 / 2 := by nlinarith
    have hinv_e : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.exp (-(u ^ 2) / 2) ≤ Real.exp (-18) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 1)⁻¹ ^ 18 := by
        rw [← Real.exp_neg, ← Real.exp_nat_mul]; norm_num
      _ ≤ (1 / 2 : ℝ) ^ 18 := pow_le_pow_left₀ (by positivity) hinv_e 18
  rw [hlhs]
  linarith [show (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ 18) < 1 / 184756 by norm_num]

/-! ### Empirical Measure Helpers for `2 × 2` Contingency Tables -/

private lemma empMeasure_2x2_real_singleton (t : Fin 2 → Fin 2 → ℕ) (i j : Fin 2) :
    (empMeasure t).real {(i, j)} = (t i j : ℝ) / (totalCount t : ℝ) := by
  rw [Measure.real, empMeasure_def, Measure.sum_apply _ (measurableSet_singleton (i, j)),
    tsum_eq_sum (s := {(i, j)})]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton (i, j)),
      (div_nonneg (Nat.cast_nonneg (t i j)) (Nat.cast_nonneg (totalCount t)) : (0 : ℝ) ≤ _)]
  · intro q hq
    have hpq : (i, j) ≠ q := fun h ↦ hq (Finset.mem_singleton.mpr h.symm)
    simp [Measure.dirac_apply' _ (measurableSet_singleton (i, j)), hpq]

private lemma isProbabilityMeasure_empMeasure_2x2 (t : Fin 2 → Fin 2 → ℕ)
    (hN : 0 < totalCount t) : IsProbabilityMeasure (empMeasure t) := by
  refine ⟨?_⟩
  rw [empMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_eq_sum (s := Finset.univ)]
  · simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ,
      Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ by positivity),
      ← Finset.sum_div (f := fun p : Fin 2 × Fin 2 ↦ (t p.1 p.2 : ℝ)), Fintype.sum_prod_type]
    have hsum : ∑ i : Fin 2, ∑ j : Fin 2, (t i j : ℝ) = (totalCount t : ℝ) := by
      rw [totalCount_def]; push_cast; rfl
    rw [hsum, div_self (Nat.cast_ne_zero.mpr hN.ne'), ENNReal.ofReal_one]
  · intro p hp
    exact absurd (Finset.mem_univ p) hp

private lemma empMeasure_2x2_prod_real_singleton (t : Fin 2 → Fin 2 → ℕ)
    (hN : 0 < totalCount t) (i j : Fin 2) :
    ((empMeasure t).fst.prod (empMeasure t).snd).real {(i, j)} =
      ((rowSum t i : ℝ) / (totalCount t : ℝ)) * ((colSum t j : ℝ) / (totalCount t : ℝ)) := by
  have : IsProbabilityMeasure (empMeasure t) := isProbabilityMeasure_empMeasure_2x2 t hN
  have hfst : (empMeasure t).fst {i} = ENNReal.ofReal ((rowSum t i : ℝ) / (totalCount t : ℝ)) := by
    have hpre : (Prod.fst ⁻¹' ({i} : Set (Fin 2))) =
        ((Finset.univ.image (fun b : Fin 2 ↦ (i, b)) : Finset (Fin 2 × Fin 2)) :
          Set (Fin 2 × Fin 2)) := by
      ext ⟨a, b⟩; simp [eq_comm]
    rw [Measure.fst_apply (measurableSet_singleton i), hpre, ← sum_measure_singleton,
      Finset.sum_image (fun a _ b _ h ↦ congrArg Prod.snd h)]
    have hc (b : Fin 2) :
        empMeasure t {(i, b)} = ENNReal.ofReal ((t i b : ℝ) / (totalCount t : ℝ)) := by
      rw [← empMeasure_2x2_real_singleton, Measure.real,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp only [hc]
    rw [← ENNReal.ofReal_sum_of_nonneg
        (fun b _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
      ← Finset.sum_div (f := fun b : Fin 2 ↦ (t i b : ℝ)), rowSum_def]
    push_cast; rfl
  have hsnd : (empMeasure t).snd {j} = ENNReal.ofReal ((colSum t j : ℝ) / (totalCount t : ℝ)) := by
    have hpre : (Prod.snd ⁻¹' ({j} : Set (Fin 2))) =
        ((Finset.univ.image (fun a : Fin 2 ↦ (a, j)) : Finset (Fin 2 × Fin 2)) :
          Set (Fin 2 × Fin 2)) := by
      ext ⟨a, b⟩; simp [eq_comm]
    rw [Measure.snd_apply (measurableSet_singleton j), hpre, ← sum_measure_singleton,
      Finset.sum_image (fun a _ b _ h ↦ congrArg Prod.fst h)]
    have hc (a : Fin 2) :
        empMeasure t {(a, j)} = ENNReal.ofReal ((t a j : ℝ) / (totalCount t : ℝ)) := by
      rw [← empMeasure_2x2_real_singleton, Measure.real,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp only [hc]
    rw [← ENNReal.ofReal_sum_of_nonneg
        (fun a _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
      ← Finset.sum_div (f := fun a : Fin 2 ↦ (t a j : ℝ)), colSum_def]
    push_cast; rfl
  rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod, hfst, hsnd,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]

/-! ### Theorem 17: Hypergeometric Intersection at Empty Cell `x = 0` -/

private noncomputable def factPowRatio (m : ℕ) : ℝ :=
  (m.factorial : ℝ) / (m : ℝ) ^ m

private lemma factPowRatio_zero : factPowRatio 0 = 1 := by
  simp [factPowRatio]

private lemma factPowRatio_pos (m : ℕ) : 0 < factPowRatio m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [factPowRatio_zero]; norm_num
  · dsimp [factPowRatio]; positivity

private lemma factPowRatio_step_eq {m : ℕ} (hm : 1 ≤ m) :
    factPowRatio (m + 1) / factPowRatio m = ((m : ℝ) / ((m : ℝ) + 1)) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hmf_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  dsimp [factPowRatio]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ, div_pow]
  field_simp [hm_pos.ne', hm1_pos.ne', hmf_ne]

private lemma factPowRatio_step_anti {a b : ℕ} (hab : a ≤ b) :
    factPowRatio (b + 1) / factPowRatio b ≤ factPowRatio (a + 1) / factPowRatio a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hr0 : factPowRatio 1 / factPowRatio 0 = 1 := by simp [factPowRatio]
    rw [hr0]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [hr0]
    · rw [factPowRatio_step_eq hb]
      exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  · induction hab with
    | refl => exact le_rfl
    | @step m hm ih =>
      refine le_trans ?_ ih
      have hm1 : 1 ≤ m := Nat.lt_of_lt_of_le ha hm
      rw [factPowRatio_step_eq (by omega : 1 ≤ m + 1), factPowRatio_step_eq hm1]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
      have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by linarith
      have hdenom_pos : 0 < 1 + -1 / ((m : ℝ) + 1) ^ 2 := by
        have h1_lt : 1 / ((m : ℝ) + 1) ^ 2 < 1 :=
          (div_lt_one (sq_pos_of_pos hm1_pos)).mpr (by nlinarith)
        calc (0 : ℝ) < 1 - 1 / ((m : ℝ) + 1) ^ 2 := sub_pos.mpr h1_lt
          _ = 1 + -1 / ((m : ℝ) + 1) ^ 2 := by ring
      have hbern :
          ((m : ℝ) + 1) / ((m : ℝ) + 2) ≤ (1 + -1 / ((m : ℝ) + 1) ^ 2) ^ m := by
        have hb := one_add_mul_le_pow
          (show (-2 : ℝ) ≤ -1 / ((m : ℝ) + 1) ^ 2 by linarith [hdenom_pos]) m
        refine le_trans ?_ hb
        rw [div_le_iff₀ hm2_pos]
        have hmul :
            (1 + (m : ℝ) * (-1 / ((m : ℝ) + 1) ^ 2)) * ((m : ℝ) + 2) =
              (((m : ℝ) + 1) ^ 3 + 1) / ((m : ℝ) + 1) ^ 2 := by
          field_simp [hm1_pos.ne']; ring
        rw [hmul, le_div_iff₀ (sq_pos_of_pos hm1_pos)]
        nlinarith
      have hdenom_ne : 1 + -1 / ((m : ℝ) + 1) ^ 2 ≠ 0 := hdenom_pos.ne'
      have hbase_step :
          ((m : ℝ) + 1) / ((m : ℝ) + 2) =
            ((m : ℝ) / ((m : ℝ) + 1)) / (1 + -1 / ((m : ℝ) + 1) ^ 2) := by
        rw [div_eq_div_iff hm2_pos.ne' hdenom_ne]
        field_simp [hm1_pos.ne']
        ring
      have hratio_id :
          (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + 1)) ^ (m + 1) =
            (((m : ℝ) + 1) / ((m : ℝ) + 2)) *
              (((m : ℝ) / ((m : ℝ) + 1)) ^ m / (1 + -1 / ((m : ℝ) + 1) ^ 2) ^ m) := by
        rw [Nat.cast_add, Nat.cast_one, pow_succ, ← div_pow, ← hbase_step]
        ring
      rw [hratio_id]
      have hdiv_le :
          ((m : ℝ) / ((m : ℝ) + 1)) ^ m / (1 + -1 / ((m : ℝ) + 1) ^ 2) ^ m ≤
            ((m : ℝ) / ((m : ℝ) + 1)) ^ m * (((m : ℝ) + 2) / ((m : ℝ) + 1)) := by
        have hpos1 : 0 < (1 + -1 / ((m : ℝ) + 1) ^ 2) ^ m :=
          lt_of_lt_of_le (div_pos hm1_pos hm2_pos) hbern
        rw [div_le_iff₀ hpos1]
        calc ((m : ℝ) / ((m : ℝ) + 1)) ^ m
            = ((m : ℝ) / ((m : ℝ) + 1)) ^ m * 1 := (mul_one _).symm
          _ = ((m : ℝ) / ((m : ℝ) + 1)) ^ m *
                ((((m : ℝ) + 2) / ((m : ℝ) + 1)) * (((m : ℝ) + 1) / ((m : ℝ) + 2))) := by
              field_simp [hm1_pos.ne', hm2_pos.ne']
          _ ≤ ((m : ℝ) / ((m : ℝ) + 1)) ^ m *
                ((((m : ℝ) + 2) / ((m : ℝ) + 1)) * (1 + -1 / ((m : ℝ) + 1) ^ 2) ^ m) := by
              gcongr
          _ = ((m : ℝ) / ((m : ℝ) + 1)) ^ m * (((m : ℝ) + 2) / ((m : ℝ) + 1)) *
                (1 + -1 / ((m : ℝ) + 1) ^ 2) ^ m := by ring
      calc (((m : ℝ) + 1) / ((m : ℝ) + 2)) *
              (((m : ℝ) / ((m : ℝ) + 1)) ^ m / (1 + -1 / ((m : ℝ) + 1) ^ 2) ^ m)
          ≤ (((m : ℝ) + 1) / ((m : ℝ) + 2)) *
              (((m : ℝ) / ((m : ℝ) + 1)) ^ m * (((m : ℝ) + 2) / ((m : ℝ) + 1))) := by
            gcongr
        _ = ((m : ℝ) / ((m : ℝ) + 1)) ^ m := by
            field_simp [hm1_pos.ne', hm2_pos.ne']

private lemma factPowRatio_mul_le_mul {N r n : ℕ} (hnr : n + r ≤ N) :
    factPowRatio (N - n - r) * factPowRatio N ≤ factPowRatio (N - n) * factPowRatio (N - r) := by
  have hprod_eq (a d : ℕ) :
      factPowRatio (a + d) =
        factPowRatio a *
          ∏ i ∈ Finset.range d, (factPowRatio (a + i + 1) / factPowRatio (a + i)) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, ← ih, add_assoc]
      exact (mul_div_cancel₀ _ (factPowRatio_pos (a + d)).ne').symm
  have hsub_comm : N - n - r = N - r - n := Nat.sub_right_comm N n r
  have h1 : factPowRatio (N - r) = factPowRatio ((N - r - n) + n) :=
    congrArg factPowRatio (Nat.sub_add_cancel (by omega : n ≤ N - r)).symm
  have h2 : factPowRatio N = factPowRatio ((N - n) + n) :=
    congrArg factPowRatio (Nat.sub_add_cancel (by omega : n ≤ N)).symm
  rw [hsub_comm, h1, h2, hprod_eq (N - r - n) n, hprod_eq (N - n) n]
  have hprod_le_gen (a b d : ℕ) (hab : a ≤ b) :
      ∏ i ∈ Finset.range d, (factPowRatio (b + i + 1) / factPowRatio (b + i)) ≤
        ∏ i ∈ Finset.range d, (factPowRatio (a + i + 1) / factPowRatio (a + i)) := by
    induction d with
    | zero => simp
    | succ d ihd =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hnn1 : 0 ≤ ∏ i ∈ Finset.range d, (factPowRatio (a + i + 1) / factPowRatio (a + i)) :=
        Finset.prod_nonneg fun i _ ↦ div_nonneg (factPowRatio_pos _).le (factPowRatio_pos _).le
      have hnn2 : 0 ≤ factPowRatio (b + d + 1) / factPowRatio (b + d) :=
        div_nonneg (factPowRatio_pos _).le (factPowRatio_pos _).le
      exact mul_le_mul ihd (factPowRatio_step_anti (by omega)) hnn2 hnn1
  have hprod_le := hprod_le_gen (N - r - n) (N - n) n (by omega)
  have hnn : 0 ≤ factPowRatio (N - r - n) * factPowRatio (N - n) :=
    mul_nonneg (factPowRatio_pos _).le (factPowRatio_pos _).le
  calc factPowRatio (N - r - n) *
          (factPowRatio (N - n) *
            ∏ i ∈ Finset.range n, (factPowRatio ((N - n) + i + 1) / factPowRatio ((N - n) + i)))
      = factPowRatio (N - r - n) * factPowRatio (N - n) *
          ∏ i ∈ Finset.range n, (factPowRatio ((N - n) + i + 1) / factPowRatio ((N - n) + i)) := by
        ring
    _ ≤ factPowRatio (N - r - n) * factPowRatio (N - n) *
          ∏ i ∈ Finset.range n,
            (factPowRatio ((N - r - n) + i + 1) / factPowRatio ((N - r - n) + i)) :=
        mul_le_mul_of_nonneg_left hprod_le hnn
    _ = factPowRatio (N - n) *
          (factPowRatio (N - r - n) *
            ∏ i ∈ Finset.range n,
              (factPowRatio ((N - r - n) + i + 1) / factPowRatio ((N - r - n) + i))) := by
        ring

private lemma totalCount_mul_mutualInfo_table2x2_zero {N r n : ℕ}
    (hr0 : 0 < r) (hn0 : 0 < n) (hnr : n + r ≤ N) :
    (N : ℝ) * empiricalMutualInfo (table2x2 N r n 0) =
      (N : ℝ) * Real.log (N : ℝ) + ((N - n - r : ℕ) : ℝ) * Real.log ((N - n - r : ℕ) : ℝ) -
        ((N - n : ℕ) : ℝ) * Real.log ((N - n : ℕ) : ℝ) -
        ((N - r : ℕ) : ℝ) * Real.log ((N - r : ℕ) : ℝ) := by
  let t := table2x2 N r n 0
  have hR0 : rowSum t 0 = r := by simp [t, rowSum_def, Fin.sum_univ_two]
  have hR1 : rowSum t 1 = N - r := by simp [t, rowSum_def, Fin.sum_univ_two]; omega
  have hS0 : colSum t 0 = n := by simp [t, colSum_def, Fin.sum_univ_two]
  have hS1 : colSum t 1 = N - n := by simp [t, colSum_def, Fin.sum_univ_two]; omega
  have hN_tot : totalCount t = N := by
    rw [← sum_rowSum_eq_totalCount, Fin.sum_univ_two, hR0, hR1]; omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr0
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hNr_pos : (0 : ℝ) < ((N - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNn_pos : (0 : ℝ) < ((N - n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprob : IsProbabilityMeasure (empMeasure t) :=
    isProbabilityMeasure_empMeasure_2x2 t (by omega)
  let P : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ (t i j : ℝ) / (N : ℝ)
  let K : Matrix (Fin 2) (Fin 2) ℝ :=
    fun i j ↦ ((rowSum t i : ℝ) / (N : ℝ)) * ((colSum t j : ℝ) / (N : ℝ))
  have hPK : ∀ i j, K i j = 0 → P i j = 0 := by
    intro i j hK
    fin_cases i <;> fin_cases j <;>
      simp [K, t, hR0, hR1, hS0, hS1, hN_pos.ne', hr_pos.ne', hn_pos.ne',
        hNr_pos.ne', hNn_pos.ne'] at hK
  have hsing_P : ∀ i j, (empMeasure t).real {(i, j)} = P i j := fun i j ↦ by
    rw [empMeasure_2x2_real_singleton, hN_tot]
  have hsing_K : ∀ i j, ((empMeasure t).fst.prod (empMeasure t).snd).real {(i, j)} = K i j :=
    fun i j ↦ by rw [empMeasure_2x2_prod_real_singleton t (by omega), hN_tot]
  have hkl := InformationTheory.mutualInfo_def (empMeasure t)
  have h2 := Measure.klDiv_eq_ofReal_relEntropy_add_mass_correction_of_real_singleton
    (empMeasure t) ((empMeasure t).fst.prod (empMeasure t).snd) P K hsing_P hsing_K hPK
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at h2
  have hrel_nn : 0 ≤ Matrix.relEntropy P K := by
    by_contra hlt
    push Not at hlt
    have hrel_le0 : Matrix.relEntropy P K + 1 - 1 ≤ 0 := by linarith
    rw [ENNReal.ofReal_of_nonpos hrel_le0] at h2
    have hmi_eq : InformationTheory.mutualInfo (empMeasure t) = 0 := by rw [hkl, h2]
    rw [InformationTheory.mutualInfo_eq_zero_iff] at hmi_eq
    have h00 : (empMeasure t).real {(0, 0)} =
        ((empMeasure t).fst.prod (empMeasure t).snd).real {(0, 0)} := by
      rw [← hmi_eq]
    rw [hsing_P 0 0, hsing_K 0 0] at h00
    simp only [P, K, t, table2x2_zero_zero, CharP.cast_eq_zero, zero_div, hR0, hS0] at h00
    have hpos_prod : (0 : ℝ) < ((r : ℝ) / (N : ℝ)) * ((n : ℝ) / (N : ℝ)) := by positivity
    linarith
  have hI_eq : empiricalMutualInfo t = Matrix.relEntropy P K := by
    rw [empiricalMutualInfo_def, hkl, h2, add_sub_cancel_right, ENNReal.toReal_ofReal hrel_nn]
  rw [hI_eq, Matrix.relEntropy_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  dsimp only [P, K, t]
  rw [table2x2_zero_zero, table2x2_zero_one, table2x2_one_zero, table2x2_one_one,
    hR0, hR1, hS0, hS1]
  simp only [Nat.sub_zero, Nat.add_zero, CharP.cast_eq_zero, zero_div, zero_mul, Real.log_zero,
    mul_zero, sub_zero, zero_add]
  have h01_ratio :
      ((r : ℝ) / (N : ℝ)) / (((r : ℝ) / (N : ℝ)) * (((N - n : ℕ) : ℝ) / (N : ℝ))) =
        (N : ℝ) / ((N - n : ℕ) : ℝ) := by
    field_simp [hN_pos.ne', hr_pos.ne', hNn_pos.ne']
  have h10_ratio :
      ((n : ℝ) / (N : ℝ)) / ((((N - r : ℕ) : ℝ) / (N : ℝ)) * ((n : ℝ) / (N : ℝ))) =
        (N : ℝ) / ((N - r : ℕ) : ℝ) := by
    field_simp [hN_pos.ne', hn_pos.ne', hNr_pos.ne']
  rw [← mul_sub, ← Real.log_div (by positivity) (by positivity),
    ← mul_sub, ← Real.log_div (by positivity) (by positivity),
    h01_ratio, h10_ratio, Real.log_div hN_pos.ne' hNn_pos.ne',
    Real.log_div hN_pos.ne' hNr_pos.ne']
  have hr_cast : (r : ℝ) = (N : ℝ) - ((N - r : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; ring
  have hn_cast : (n : ℝ) = (N : ℝ) - ((N - n : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; ring
  rcases Nat.eq_zero_or_pos (N - r - n) with h0 | hpos
  · have h0' : N - n - r = 0 := by omega
    rw [h0, h0']
    simp only [CharP.cast_eq_zero, zero_div, zero_mul, Real.log_zero, mul_zero, sub_zero, add_zero]
    have hNr_eq_n : ((N - r : ℕ) : ℝ) = (n : ℝ) := by
      have : N - r = n := by omega
      exact_mod_cast this
    have hNn_eq_r : ((N - n : ℕ) : ℝ) = (r : ℝ) := by
      have : N - n = r := by omega
      exact_mod_cast this
    have hN_eq : (N : ℝ) = (r : ℝ) + (n : ℝ) := by
      have : N = r + n := by omega
      exact_mod_cast this
    rw [hNr_eq_n, hNn_eq_r, hN_eq]
    field_simp [hN_pos.ne']
    ring
  · have hsub_eq : N - r - n = N - n - r := by omega
    have h11_pos : (0 : ℝ) < ((N - r - n : ℕ) : ℝ) := Nat.cast_pos.mpr hpos
    have h11_ratio :
        (((N - r - n : ℕ) : ℝ) / (N : ℝ)) /
          ((((N - r : ℕ) : ℝ) / (N : ℝ)) * (((N - n : ℕ) : ℝ) / (N : ℝ))) =
          ((N : ℝ) * ((N - r - n : ℕ) : ℝ)) /
            (((N - r : ℕ) : ℝ) * ((N - n : ℕ) : ℝ)) := by
      field_simp [hN_pos.ne', hNr_pos.ne', hNn_pos.ne']
    have h11_num_ne : ((N - r - n : ℕ) : ℝ) / (N : ℝ) ≠ 0 := by positivity
    have h11_den_ne : (((N - r : ℕ) : ℝ) / (N : ℝ)) * (((N - n : ℕ) : ℝ) / (N : ℝ)) ≠ 0 := by
      positivity
    rw [← mul_sub, ← Real.log_div h11_num_ne h11_den_ne, h11_ratio,
      Real.log_div (by positivity) (by positivity),
      Real.log_mul hN_pos.ne' h11_pos.ne', Real.log_mul hNr_pos.ne' hNn_pos.ne', hsub_eq]
    have hN_decomp : (N : ℝ) = (r : ℝ) + (n : ℝ) + ((N - n - r : ℕ) : ℝ) := by
      have : N = r + n + (N - n - r) := by omega
      exact_mod_cast this
    have hN_lin :
        (N : ℝ) - ((N - r : ℕ) : ℝ) - ((N - n : ℕ) : ℝ) + ((N - n - r : ℕ) : ℝ) = 0 := by
      linarith [hN_decomp, hr_cast, hn_cast]
    rw [hr_cast, hn_cast]
    field_simp [hN_pos.ne']
    linear_combination
      (Real.log (N : ℝ) - Real.log ((N - n : ℕ) : ℝ) - Real.log ((N - r : ℕ) : ℝ)) * hN_lin

/-- **Theorem 17** (`arXiv:1402.0092v1`, Appendix, lines 1186–1228): for a `2 × 2` contingency
table with `r > 0`, `n > 0`, and `n + r ≤ N`, the hypergeometric intersection inequality holds
at the empty cell `x = 0`: `Pr(X < 0) < Φ(G(0)) < Pr(X ≤ 0)`. -/
theorem hypergeometric_intersection_zero {N r n : ℕ}
    (hr0 : 0 < r) (hn0 : 0 < n) (hnr : n + r ≤ N) :
    (hypergeometricMeasure N r n).real {j | j < 0} <
      Phi (signedLogLikelihood2x2 N r n 0) ∧
    Phi (signedLogLikelihood2x2 N r n 0) <
      (hypergeometricMeasure N r n).real {j | j ≤ 0} := by
  have hemp : ({j : ℕ | j < 0} : Set ℕ) = ∅ := by ext j; simp
  refine ⟨by rw [hemp, measureReal_empty]; exact Phi_pos _, ?_⟩
  have hN : 0 < N := by omega
  have hrN : r < N := by omega
  have hnN : n < N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr0
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have h0_lt : ((0 : ℕ) : ℝ) < (n : ℝ) * (r : ℝ) / (N : ℝ) := by
    rw [Nat.cast_zero]; positivity
  have hG0 :
      signedLogLikelihood2x2 N r n 0 =
        -Real.sqrt (2 * ((N : ℝ) * empiricalMutualInfo (table2x2 N r n 0))) := by
    rw [signedLogLikelihood2x2_def]
    dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ (h h0_lt).elim, mul_assoc]
  have hNI_nn : 0 ≤ (N : ℝ) * empiricalMutualInfo (table2x2 N r n 0) :=
    mul_nonneg hN_pos.le ENNReal.toReal_nonneg
  have hPhi_lt :
      Phi (signedLogLikelihood2x2 N r n 0) <
        Real.exp (-((N : ℝ) * empiricalMutualInfo (table2x2 N r n 0))) := by
    rw [hG0]
    have hle := Phi_neg_le_half_exp
      (Real.sqrt_nonneg (2 * ((N : ℝ) * empiricalMutualInfo (table2x2 N r n 0))))
    rw [Real.sq_sqrt (mul_nonneg (by norm_num) hNI_nn)] at hle
    have h2 : -(2 * ((N : ℝ) * empiricalMutualInfo (table2x2 N r n 0))) / 2 =
        -((N : ℝ) * empiricalMutualInfo (table2x2 N r n 0)) := by ring
    rw [h2] at hle
    have hexp_pos : 0 < Real.exp (-((N : ℝ) * empiricalMutualInfo (table2x2 N r n 0))) :=
      Real.exp_pos _
    linarith
  have hexp_eq :
      Real.exp (-((N : ℝ) * empiricalMutualInfo (table2x2 N r n 0))) =
        (((N - n : ℕ) : ℝ) ^ (N - n) * ((N - r : ℕ) : ℝ) ^ (N - r)) /
          (((N - n - r : ℕ) : ℝ) ^ (N - n - r) * (N : ℝ) ^ N) := by
    rw [totalCount_mul_mutualInfo_table2x2_zero hr0 hn0 hnr]
    have hpow_exp (m : ℕ) : Real.exp ((m : ℝ) * Real.log (m : ℝ)) = (m : ℝ) ^ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
        rw [Real.exp_nat_mul, Real.exp_log hm_pos]
    have hneg_sum :
        -((N : ℝ) * Real.log (N : ℝ) + ((N - n - r : ℕ) : ℝ) * Real.log ((N - n - r : ℕ) : ℝ) -
            ((N - n : ℕ) : ℝ) * Real.log ((N - n : ℕ) : ℝ) -
            ((N - r : ℕ) : ℝ) * Real.log ((N - r : ℕ) : ℝ)) =
          (((N - n : ℕ) : ℝ) * Real.log ((N - n : ℕ) : ℝ) +
              ((N - r : ℕ) : ℝ) * Real.log ((N - r : ℕ) : ℝ)) -
            ((N : ℝ) * Real.log (N : ℝ) +
              ((N - n - r : ℕ) : ℝ) * Real.log ((N - n - r : ℕ) : ℝ)) := by ring
    rw [hneg_sum, Real.exp_sub, Real.exp_add, Real.exp_add,
      hpow_exp (N - n), hpow_exp (N - r), hpow_exp N, hpow_exp (N - n - r), mul_comm ((N : ℝ) ^ N)]
  have hprob_eq :
      (hypergeometricMeasure N r n).real {j | j ≤ 0} =
        (((N - n).factorial : ℝ) * ((N - r).factorial : ℝ)) /
          (((N - n - r).factorial : ℝ) * (N.factorial : ℝ)) := by
    have hset : ({j : ℕ | j ≤ 0} : Set ℕ) = {0} := by
      ext j; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; omega
    rw [hset, hypergeometricMeasure_real_singleton hrN.le 0]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, Nat.zero_le, ↓reduceIte]
    rw [Nat.choose_eq_factorial_div_factorial (by omega : n ≤ N - r),
      Nat.choose_eq_factorial_div_factorial hnN.le]
    have hdvd1 : n.factorial * (N - r - n).factorial ∣ (N - r).factorial :=
      Nat.factorial_mul_factorial_dvd_factorial (by omega : n ≤ N - r)
    have hdvd2 : n.factorial * (N - n).factorial ∣ N.factorial :=
      Nat.factorial_mul_factorial_dvd_factorial hnN.le
    have hne1 : ((n.factorial * (N - r - n).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero _))
    have hne2 : ((n.factorial * (N - n).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero _))
    rw [Nat.cast_div hdvd1 hne1, Nat.cast_div hdvd2 hne2]
    push_cast
    have hsub_eq : N - r - n = N - n - r := by omega
    rw [hsub_eq]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - n)),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - r)),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - n - r)),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)]
  have hratio_le :
      (((N - n : ℕ) : ℝ) ^ (N - n) * ((N - r : ℕ) : ℝ) ^ (N - r)) /
        (((N - n - r : ℕ) : ℝ) ^ (N - n - r) * (N : ℝ) ^ N) ≤
      (((N - n).factorial : ℝ) * ((N - r).factorial : ℝ)) /
        (((N - n - r).factorial : ℝ) * (N.factorial : ℝ)) := by
    have hmul := factPowRatio_mul_le_mul hnr
    dsimp [factPowRatio] at hmul
    have hden1 : (0 : ℝ) < ((N - n - r : ℕ) : ℝ) ^ (N - n - r) * (N : ℝ) ^ N := by
      have ha : (0 : ℝ) < ((N - n - r : ℕ) : ℝ) ^ (N - n - r) := by
        rcases Nat.eq_zero_or_pos (N - n - r) with h0 | hp
        · rw [h0]; norm_num
        · exact pow_pos (Nat.cast_pos.mpr hp) _
      exact mul_pos ha (pow_pos hN_pos _)
    have hden3 : (0 : ℝ) < ((N - n - r).factorial : ℝ) * (N.factorial : ℝ) := by positivity
    have hden4 : (0 : ℝ) < ((N - n : ℕ) : ℝ) ^ (N - n) * ((N - r : ℕ) : ℝ) ^ (N - r) :=
      mul_pos (pow_pos (Nat.cast_pos.mpr (by omega)) _) (pow_pos (Nat.cast_pos.mpr (by omega)) _)
    rw [div_mul_div_comm, div_mul_div_comm] at hmul
    rw [div_le_div_iff₀ hden1 hden3]
    rw [div_le_div_iff₀ hden1 hden4] at hmul
    linarith [show (((N - n - r).factorial : ℝ) * (N.factorial : ℝ)) *
        (((N - n : ℕ) : ℝ) ^ (N - n) * ((N - r : ℕ) : ℝ) ^ (N - r)) =
      (((N - n : ℕ) : ℝ) ^ (N - n) * ((N - r : ℕ) : ℝ) ^ (N - r)) *
        (((N - n - r).factorial : ℝ) * (N.factorial : ℝ)) by ring,
      show (((N - n).factorial : ℝ) * ((N - r).factorial : ℝ)) *
        (((N - n - r : ℕ) : ℝ) ^ (N - n - r) * (N : ℝ) ^ N) =
      (((N - n - r : ℕ) : ℝ) ^ (N - n - r) * (N : ℝ) ^ N) *
        (((N - n).factorial : ℝ) * ((N - r).factorial : ℝ)) by ring]
  rw [hexp_eq] at hPhi_lt
  rw [hprob_eq]
  exact hPhi_lt.trans_le hratio_le

/-! ### Theorem 18: Hypergeometric Intersection at Mean `x = n * r / N` -/

private lemma signedLogLikelihood2x2_eq_zero_of_eq_mean {N r n x : ℕ}
    (hN : 0 < N) (hrN : r < N) (hnN : n < N)
    (hx : (x : ℝ) = (n : ℝ) * (r : ℝ) / (N : ℝ)) :
    signedLogLikelihood2x2 N r n x = 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hxN_real : (x : ℝ) * (N : ℝ) = (n : ℝ) * (r : ℝ) := by
    rw [hx]; field_simp [hN_pos.ne']
  have hxN : x * N = n * r := by exact_mod_cast hxN_real
  have hxr : x ≤ r := by
    have : x * N ≤ r * N := by
      rw [hxN, mul_comm n r]
      exact Nat.mul_le_mul_left r hnN.le
    exact Nat.le_of_mul_le_mul_right this hN
  have hxn : x ≤ n := by
    have : x * N ≤ n * N := by
      rw [hxN]
      exact Nat.mul_le_mul_left n hrN.le
    exact Nat.le_of_mul_le_mul_right this hN
  have hrnx : r + n ≤ N + x := by
    have hprod_pos : 0 < ((N : ℤ) - (r : ℤ)) * ((N : ℤ) - (n : ℤ)) := by nlinarith
    have hprod_eq :
        ((N : ℤ) - (r : ℤ)) * ((N : ℤ) - (n : ℤ)) =
          ((N : ℤ) - (r : ℤ) - (n : ℤ) + (x : ℤ)) * (N : ℤ) := by
      have hxN_int : (x : ℤ) * (N : ℤ) = (n : ℤ) * (r : ℤ) := by exact_mod_cast hxN
      nlinarith
    have hN_int : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
    have hdiff_pos : (0 : ℤ) < (N : ℤ) - (r : ℤ) - (n : ℤ) + (x : ℤ) := by nlinarith
    omega
  let t := table2x2 N r n x
  have hR0 : rowSum t 0 = r := by
    simp [t, rowSum_def, Fin.sum_univ_two, Nat.add_sub_of_le hxr]
  have hR1 : rowSum t 1 = N - r := by
    simp only [t, rowSum_def, Fin.sum_univ_two, table2x2_one_zero, table2x2_one_one]
    omega
  have hS0 : colSum t 0 = n := by
    simp [t, colSum_def, Fin.sum_univ_two, Nat.add_sub_of_le hxn]
  have hS1 : colSum t 1 = N - n := by
    simp only [t, colSum_def, Fin.sum_univ_two, table2x2_zero_one, table2x2_one_one]
    omega
  have hN_tot : totalCount t = N := by
    rw [← sum_rowSum_eq_totalCount, Fin.sum_univ_two, hR0, hR1]; omega
  have hprob : IsProbabilityMeasure (empMeasure t) :=
    isProbabilityMeasure_empMeasure_2x2 t (by omega)
  have hind : empMeasure t = (empMeasure t).fst.prod (empMeasure t).snd := by
    ext s _
    rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton,
      ← sum_measure_singleton]
    refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
    have hcell_eq : (t i j : ℝ) * (N : ℝ) = (rowSum t i : ℝ) * (colSum t j : ℝ) := by
      fin_cases i <;> fin_cases j <;>
        simp only [t, Fin.zero_eta, Fin.mk_one, table2x2_zero_zero, table2x2_zero_one,
          table2x2_one_zero, table2x2_one_one, hR0, hR1, hS0, hS1]
      · linarith [hxN_real]
      · rw [Nat.cast_sub hxr, Nat.cast_sub hnN.le]; linarith
      · rw [Nat.cast_sub hxn, Nat.cast_sub hrN.le]; linarith
      · have h11 : ((N + x - r - n : ℕ) : ℝ) = (N : ℝ) - (r : ℝ) - (n : ℝ) + (x : ℝ) := by
          have hz : ((N + x - r - n : ℕ) : ℤ) = (N : ℤ) - (r : ℤ) - (n : ℤ) + (x : ℤ) := by
            omega
          exact_mod_cast hz
        rw [h11, Nat.cast_sub hrN.le, Nat.cast_sub hnN.le]
        linarith
    have hreal_eq :
        (empMeasure t).real {(i, j)} =
          ((empMeasure t).fst.prod (empMeasure t).snd).real {(i, j)} := by
      rw [empMeasure_2x2_real_singleton, empMeasure_2x2_prod_real_singleton t (by omega), hN_tot]
      field_simp [hN_pos.ne']
      exact hcell_eq
    have h1 : empMeasure t {(i, j)} ≠ ∞ := measure_ne_top _ _
    have h2 : ((empMeasure t).fst.prod (empMeasure t).snd) {(i, j)} ≠ ∞ := measure_ne_top _ _
    rw [Measure.real, Measure.real, ENNReal.toReal_eq_toReal_iff' h1 h2] at hreal_eq
    exact hreal_eq
  have hMI0 : empiricalMutualInfo t = 0 := by
    rw [empiricalMutualInfo_def, InformationTheory.mutualInfo_eq_zero_iff.mpr hind,
      ENNReal.toReal_zero]
  rw [signedLogLikelihood2x2_def]
  dsimp only
  change (if (x : ℝ) < (n : ℝ) * (r : ℝ) / (N : ℝ) then
      -Real.sqrt (2 * (N : ℝ) * empiricalMutualInfo t)
    else Real.sqrt (2 * (N : ℝ) * empiricalMutualInfo t)) = 0
  rw [hMI0, ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hx.ge h).elim]
  simp

/-- **Theorem 18** (`arXiv:1402.0092v1`, Appendix, lines 1229–1240): for a `2 × 2` contingency
table with `0 < N`, `r < N`, and `n < N`, if `x = n * r / N` is an integer, then the
hypergeometric intersection inequality holds at `x`:
`Pr(X < x) < Φ(G(x)) < Pr(X ≤ x)`. -/
theorem hypergeometric_intersection_at_mean {N r n x : ℕ}
    (hN : 0 < N) (hrN : r < N) (hnN : n < N)
    (hx : (x : ℝ) = (n : ℝ) * (r : ℝ) / (N : ℝ)) :
    (hypergeometricMeasure N r n).real {j | j < x} <
      Phi (signedLogLikelihood2x2 N r n x) ∧
    Phi (signedLogLikelihood2x2 N r n x) <
      (hypergeometricMeasure N r n).real {j | j ≤ x} := by
  have hG0 := signedLogLikelihood2x2_eq_zero_of_eq_mean hN hrN hnN hx
  rw [hG0, Phi_zero]
  obtain ⟨p, hp_eq⟩ := exists_poissonBinomialMeasure_eq_hypergeometricMeasure hrN.le hnN.le
  have hsum := hypergeometric_eq_poissonBinomial_sum_eq hrN.le hnN.le hp_eq
  rw [hp_eq]
  exact poissonBinomial_median_strict p (hx.trans hsum.symm)

end

end Papers.arxiv_1402_0092
