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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# General Contingency-Table Mutual Information Inequality and Examples

Formalization of the general contingency-table empirical mutual information identities, the
Lagrange-multiplier inequality for `∏ (1 + 1 / x_i)` (Lemma 14), Robbins' Stirling factorial
bounds, the upper bound on exact null-hypothesis cell-count probabilities in terms of empirical
mutual information (Theorem 1, Eq. (4)), the `2 × 2` Pearson `χ²`-statistic identities, and the
three concrete `2 × 2`, `2 × 3`, and `3 × 3` contingency table examples (Examples 19–21) from
`arXiv:1402.0092v1` under standard Lean axioms.

## Main declarations

- `isProbabilityMeasure_empMeasure`, `totalCount_mul_empiricalMutualInfo_eq`,
  `totalCount_mul_empiricalMutualInfo_eq_sub_add`,
  `gSquared_eq_two_mul_totalCount_mul_empiricalMutualInfo`,
  `empiricalMutualInfo_eq_zero_iff`: empirical mutual information identities and independence
  characterization for general `k × l` contingency tables.
- `prod_one_add_inv_ge`, `prod_one_add_inv_eq_iff`: sharp lower bound `(1 + n / ∑ x_i)^n ≤
  ∏ (1 + 1 / x_i)` and equality characterization for positive reals.
- `robbins_stirling_lower`, `robbins_stirling_exp_lower`, `robbins_stirling_exp_upper`,
  `robbins_linear_upper_counterexample_one`: Robbins' factorial bounds and counterexample at
  `n = 1` to the linearized upper factor `1 + 1 / (12 * n)`.
- `tableProb_le_exp_neg_mutualInfo_mul_sqrt`: upper bound on `tableProb x` for contingency tables
  with strictly positive cell counts.
- `pearsonChiSq_table2x2_eq`, `signedChi2x2_eq_standardized`: closed-form `2 × 2` Pearson
  `χ²`-statistic and standardized hypergeometric relation.
- `exampleTableAsym2x2`, `exampleTableSym2x3`, `exampleTableSym3x3`: explicit `2 × 2`, `2 × 3`,
  and `3 × 3` independence tables with vanishing mutual information and Pearson `χ²`.

## Source correspondence

- Section 2 (`mutualarXiv.tex`, lines 351–366) and Proof of Theorem 1 (`mutualarXiv.tex`,
  lines 830–885): `totalCount_mul_empiricalMutualInfo_eq`,
  `totalCount_mul_empiricalMutualInfo_eq_sub_add`, `prod_one_add_inv_ge`,
  `robbins_stirling_lower`, `robbins_stirling_exp_upper`,
  `tableProb_le_exp_neg_mutualInfo_mul_sqrt`.
- Appendix (`mutualarXiv.tex`, lines 887–924): `pearsonChiSq_table2x2_eq`,
  `signedChi2x2_eq_standardized`.
- Appendix (`mutualarXiv.tex`, lines 1321–1469): `exampleTableAsym2x2`, `exampleTableSym2x3`,
  `exampleTableSym3x3`.
-/

open scoped ENNReal NNReal Nat
open MeasureTheory ProbabilityTheory InformationTheory Real Set

namespace Papers.arxiv_1402_0092

public section

/-! ### Empirical Mutual Information Identities -/

/-- Singleton mass of the empirical joint measure `empMeasure x` at cell `(i, j)`. -/
theorem empMeasure_singleton {k l : ℕ} (x : Fin k → Fin l → ℕ) (p : Fin k × Fin l) :
    empMeasure x {p} = ENNReal.ofReal ((x p.1 p.2 : ℝ) / (totalCount x : ℝ)) := by
  rw [empMeasure_def, Measure.sum_apply _ (measurableSet_singleton p), tsum_eq_sum (s := {p})]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton p)]
  · intro q hq
    have hpq : p ≠ q := by
      intro h
      exact hq (Finset.mem_singleton.mpr h.symm)
    simp [Measure.dirac_apply' _ (measurableSet_singleton p), hpq]

private lemma empMeasure_real_singleton {k l : ℕ} (x : Fin k → Fin l → ℕ) (p : Fin k × Fin l) :
    (empMeasure x).real {p} = (x p.1 p.2 : ℝ) / (totalCount x : ℝ) := by
  rw [Measure.real, empMeasure_singleton, ENNReal.toReal_ofReal (by positivity)]

/-- Total mass of `empMeasure x` on `Set.univ`. -/
theorem empMeasure_univ {k l : ℕ} (x : Fin k → Fin l → ℕ) :
    empMeasure x Set.univ =
      ENNReal.ofReal ((∑ p : Fin k × Fin l, (x p.1 p.2 : ℝ)) / (totalCount x : ℝ)) := by
  rw [empMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_eq_sum (s := Finset.univ)]
  · simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ,
      Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ by positivity),
      ← Finset.sum_div (f := fun p : Fin k × Fin l ↦ (x p.1 p.2 : ℝ))]
  · intro p hp
    exact absurd (Finset.mem_univ p) hp

/-- For any contingency table with positive total count, `empMeasure x` is a probability
measure. -/
theorem isProbabilityMeasure_empMeasure {k l : ℕ} (x : Fin k → Fin l → ℕ)
    (hN : 0 < totalCount x) : IsProbabilityMeasure (empMeasure x) := by
  refine ⟨?_⟩
  rw [empMeasure_univ]
  have hsum : (∑ p : Fin k × Fin l, (x p.1 p.2 : ℝ)) = (totalCount x : ℝ) := by
    rw [Fintype.sum_prod_type, totalCount_def]
    push_cast
    rfl
  rw [hsum, div_self (Nat.cast_ne_zero.mpr hN.ne'), ENNReal.ofReal_one]

private lemma empMeasure_fst_singleton {k l : ℕ} (x : Fin k → Fin l → ℕ) (i : Fin k) :
    (empMeasure x).fst {i} = ENNReal.ofReal ((rowSum x i : ℝ) / (totalCount x : ℝ)) := by
  have hpre : (Prod.fst ⁻¹' ({i} : Set (Fin k))) =
      ((Finset.univ.image (fun j : Fin l ↦ (i, j)) : Finset (Fin k × Fin l)) :
        Set (Fin k × Fin l)) := by
    ext ⟨a, b⟩
    simp [eq_comm]
  rw [Measure.fst_apply (measurableSet_singleton i), hpre, ← sum_measure_singleton,
    Finset.sum_image (fun a _ b _ h ↦ congrArg Prod.snd h)]
  simp only [empMeasure_singleton]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ by positivity),
    ← Finset.sum_div (f := fun j : Fin l ↦ (x i j : ℝ)), rowSum_def]
  push_cast
  rfl

private lemma empMeasure_snd_singleton {k l : ℕ} (x : Fin k → Fin l → ℕ) (j : Fin l) :
    (empMeasure x).snd {j} = ENNReal.ofReal ((colSum x j : ℝ) / (totalCount x : ℝ)) := by
  have hpre : (Prod.snd ⁻¹' ({j} : Set (Fin l))) =
      ((Finset.univ.image (fun i : Fin k ↦ (i, j)) : Finset (Fin k × Fin l)) :
        Set (Fin k × Fin l)) := by
    ext ⟨a, b⟩
    simp [eq_comm]
  rw [Measure.snd_apply (measurableSet_singleton j), hpre, ← sum_measure_singleton,
    Finset.sum_image (fun a _ b _ h ↦ congrArg Prod.fst h)]
  simp only [empMeasure_singleton]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by positivity),
    ← Finset.sum_div (f := fun i : Fin k ↦ (x i j : ℝ)), colSum_def]
  push_cast
  rfl

private lemma empMeasure_prod_real_singleton {k l : ℕ} (x : Fin k → Fin l → ℕ)
    (i : Fin k) (j : Fin l) :
    ((empMeasure x).fst.prod (empMeasure x).snd).real {(i, j)} =
      ((rowSum x i : ℝ) / (totalCount x : ℝ)) * ((colSum x j : ℝ) / (totalCount x : ℝ)) := by
  rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod, empMeasure_fst_singleton,
    empMeasure_snd_singleton, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]

private lemma relEntropy_empMeasure_nonneg {k l : ℕ} (x : Fin k → Fin l → ℕ)
    (hN : 0 < totalCount x) :
    let P : Matrix (Fin k) (Fin l) ℝ := fun i j ↦ (x i j : ℝ) / (totalCount x : ℝ)
    let K : Matrix (Fin k) (Fin l) ℝ :=
      fun i j ↦ ((rowSum x i : ℝ) / (totalCount x : ℝ)) * ((colSum x j : ℝ) / (totalCount x : ℝ))
    0 ≤ Matrix.relEntropy P K := by
  intro P K
  have hNpos : (0 : ℝ) < (totalCount x : ℝ) := Nat.cast_pos.mpr hN
  rw [Matrix.relEntropy_def]
  have hterm : ∀ i j, P i j - K i j ≤ P i j * Real.log (P i j) - P i j * Real.log (K i j) := by
    intro i j
    by_cases hxij : x i j = 0
    · have hP0 : P i j = 0 := by simp [P, hxij]
      have hK0 : 0 ≤ K i j := by positivity
      rw [hP0]
      simp [hK0]
    · have hxpos : 0 < x i j := Nat.pos_of_ne_zero hxij
      have hRpos : 0 < rowSum x i := lt_of_lt_of_le hxpos
        (by
          rw [rowSum_def]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
      have hSpos : 0 < colSum x j := lt_of_lt_of_le hxpos
        (by
          rw [colSum_def]
          exact Finset.single_le_sum (f := fun a ↦ x a j) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i))
      have hPpos : 0 < P i j := by dsimp [P]; positivity
      have hKpos : 0 < K i j := by dsimp [K]; positivity
      have hlog : P i j * Real.log (P i j) - P i j * Real.log (K i j) =
          P i j * Real.log (P i j / K i j) := by
        rw [Real.log_div hPpos.ne' hKpos.ne']
        ring
      rw [hlog]
      have h1 : 1 - K i j / P i j ≤ Real.log (P i j / K i j) := by
        have := Real.one_sub_inv_le_log_of_pos (div_pos hPpos hKpos)
        rwa [inv_div] at this
      have h2 := mul_le_mul_of_nonneg_left h1 hPpos.le
      have h3 : P i j * (1 - K i j / P i j) = P i j - K i j := by
        field_simp [hPpos.ne']
      linarith
  have hsum_le : ∑ i : Fin k, ∑ j : Fin l, (P i j - K i j) ≤
      ∑ i : Fin k, ∑ j : Fin l, (P i j * Real.log (P i j) - P i j * Real.log (K i j)) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
  have hsumP : ∑ i : Fin k, ∑ j : Fin l, P i j = 1 := by
    simp only [P, ← Finset.sum_div]
    have : ∑ i : Fin k, ∑ j : Fin l, (x i j : ℝ) = (totalCount x : ℝ) := by
      rw [totalCount_def]; push_cast; rfl
    rw [this, div_self hNpos.ne']
  have hsumK : ∑ i : Fin k, ∑ j : Fin l, K i j = 1 := by
    simp only [K, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div]
    have hR : ∑ i : Fin k, (rowSum x i : ℝ) = (totalCount x : ℝ) := by
      have := sum_rowSum_eq_totalCount x; exact_mod_cast this
    have hS : ∑ j : Fin l, (colSum x j : ℝ) = (totalCount x : ℝ) := by
      have := sum_colSum_eq_totalCount x; exact_mod_cast this
    rw [hR, hS, div_self hNpos.ne', one_mul]
  have hdiff : ∑ i : Fin k, ∑ j : Fin l, (P i j - K i j) = 0 := by
    simp [Finset.sum_sub_distrib, hsumP, hsumK]
  linarith

/-- Empirical mutual information is always nonnegative. -/
theorem empiricalMutualInfo_nonneg {k l : ℕ} (x : Fin k → Fin l → ℕ) :
    0 ≤ empiricalMutualInfo x := by
  rw [empiricalMutualInfo_def]
  exact ENNReal.toReal_nonneg

/-- Explicit formula for `N * I` in terms of cell counts and row/column marginals. -/
theorem totalCount_mul_empiricalMutualInfo_eq {k l : ℕ} (x : Fin k → Fin l → ℕ)
    (hN : 0 < totalCount x) :
    (totalCount x : ℝ) * empiricalMutualInfo x =
      ∑ i : Fin k, ∑ j : Fin l,
        (x i j : ℝ) * Real.log ((totalCount x : ℝ) * (x i j : ℝ) /
          ((rowSum x i : ℝ) * (colSum x j : ℝ))) := by
  have : IsProbabilityMeasure (empMeasure x) := isProbabilityMeasure_empMeasure x hN
  have hNpos : (0 : ℝ) < (totalCount x : ℝ) := Nat.cast_pos.mpr hN
  let P : Matrix (Fin k) (Fin l) ℝ := fun i j ↦ (x i j : ℝ) / (totalCount x : ℝ)
  let K : Matrix (Fin k) (Fin l) ℝ :=
    fun i j ↦ ((rowSum x i : ℝ) / (totalCount x : ℝ)) * ((colSum x j : ℝ) / (totalCount x : ℝ))
  have hPK : ∀ i j, K i j = 0 → P i j = 0 := by
    intro i j hK
    dsimp [K] at hK
    rcases mul_eq_zero.mp hK with hR | hS
    · have hR0 : rowSum x i = 0 :=
        Nat.cast_eq_zero.mp ((div_eq_zero_iff.mp hR).resolve_right hNpos.ne')
      have hx0 : x i j = 0 := Nat.eq_zero_of_le_zero
        (hR0 ▸ by
          rw [rowSum_def]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
      simp [P, hx0]
    · have hS0 : colSum x j = 0 :=
        Nat.cast_eq_zero.mp ((div_eq_zero_iff.mp hS).resolve_right hNpos.ne')
      have hx0 : x i j = 0 := Nat.eq_zero_of_le_zero
        (hS0 ▸ by
          rw [colSum_def]
          exact Finset.single_le_sum (f := fun a ↦ x a j) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i))
      simp [P, hx0]
  have hkl : InformationTheory.mutualInfo (empMeasure x) =
      ENNReal.ofReal (Matrix.relEntropy P K) := by
    rw [InformationTheory.mutualInfo_def,
      Measure.klDiv_eq_ofReal_relEntropy_add_mass_correction_of_real_singleton
        (empMeasure x) ((empMeasure x).fst.prod (empMeasure x).snd) P K
        (fun i j ↦ empMeasure_real_singleton x (i, j))
        (fun i j ↦ empMeasure_prod_real_singleton x i j) hPK]
    simp [measureReal_def]
  have hI : empiricalMutualInfo x = Matrix.relEntropy P K := by
    rw [empiricalMutualInfo_def, hkl, ENNReal.toReal_ofReal (relEntropy_empMeasure_nonneg x hN)]
  rw [hI, Matrix.relEntropy_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hxij : x i j = 0
  · simp [P, hxij]
  · have hxpos : 0 < x i j := Nat.pos_of_ne_zero hxij
    have hRpos : 0 < rowSum x i := lt_of_lt_of_le hxpos
      (by rw [rowSum_def]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
    have hSpos : 0 < colSum x j := lt_of_lt_of_le hxpos
      (by
        rw [colSum_def]
        exact Finset.single_le_sum (f := fun a ↦ x a j) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i))
    have hPpos : 0 < P i j := by dsimp [P]; positivity
    have hKpos : 0 < K i j := by dsimp [K]; positivity
    have hdiv : P i j / K i j =
        (totalCount x : ℝ) * (x i j : ℝ) / ((rowSum x i : ℝ) * (colSum x j : ℝ)) := by
      dsimp [P, K]
      field_simp [hNpos.ne', (Nat.cast_ne_zero.mpr hRpos.ne'), (Nat.cast_ne_zero.mpr hSpos.ne')]
    rw [← hdiv, Real.log_div hPpos.ne' hKpos.ne']
    dsimp [P]
    field_simp [hNpos.ne']

/-- The likelihood-ratio `G²`-statistic equals `2 * N * I`. -/
theorem gSquared_eq_two_mul_totalCount_mul_empiricalMutualInfo {k l : ℕ}
    (x : Fin k → Fin l → ℕ) (hN : 0 < totalCount x) :
    gSquared x = 2 * ((totalCount x : ℝ) * empiricalMutualInfo x) := by
  rw [gSquared_def, totalCount_mul_empiricalMutualInfo_eq x hN]

/-- Expanded logarithmic identity for `N * I` when every cell count is strictly positive. -/
theorem totalCount_mul_empiricalMutualInfo_eq_sub_add {k l : ℕ} (x : Fin k → Fin l → ℕ)
    (hx : ∀ i j, 1 ≤ x i j) :
    (totalCount x : ℝ) * empiricalMutualInfo x =
      (∑ i : Fin k, ∑ j : Fin l, (x i j : ℝ) * Real.log (x i j : ℝ)) -
        (∑ i : Fin k, (rowSum x i : ℝ) * Real.log (rowSum x i : ℝ)) -
        (∑ j : Fin l, (colSum x j : ℝ) * Real.log (colSum x j : ℝ)) +
        (totalCount x : ℝ) * Real.log (totalCount x : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [totalCount_def, colSum_def]
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp [totalCount_def, rowSum_def]
  have hne_k : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hne_l : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  have hRpos : ∀ i, 0 < rowSum x i := fun i ↦ by
    obtain ⟨j₀⟩ := hne_l
    exact lt_of_lt_of_le (hx i j₀)
      (by
        rw [rowSum_def]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀))
  have hSpos : ∀ j, 0 < colSum x j := fun j ↦ by
    obtain ⟨i₀⟩ := hne_k
    exact lt_of_lt_of_le (hx i₀ j)
      (by
        rw [colSum_def]
        exact Finset.single_le_sum (f := fun a ↦ x a j) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i₀))
  have hNpos : 0 < totalCount x := by
    obtain ⟨i₀⟩ := hne_k
    exact lt_of_lt_of_le (hRpos i₀)
      (by
        rw [← sum_rowSum_eq_totalCount]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
  rw [totalCount_mul_empiricalMutualInfo_eq x hNpos]
  have hterm : ∀ i j,
      (x i j : ℝ) * Real.log ((totalCount x : ℝ) * (x i j : ℝ) /
        ((rowSum x i : ℝ) * (colSum x j : ℝ))) =
      (x i j : ℝ) * Real.log (x i j : ℝ) - (x i j : ℝ) * Real.log (rowSum x i : ℝ) -
        (x i j : ℝ) * Real.log (colSum x j : ℝ) +
        (x i j : ℝ) * Real.log (totalCount x : ℝ) := by
    intro i j
    have hx' : (0 : ℝ) < (x i j : ℝ) := Nat.cast_pos.mpr (hx i j)
    have hR' : (0 : ℝ) < (rowSum x i : ℝ) := Nat.cast_pos.mpr (hRpos i)
    have hS' : (0 : ℝ) < (colSum x j : ℝ) := Nat.cast_pos.mpr (hSpos j)
    have hN' : (0 : ℝ) < (totalCount x : ℝ) := Nat.cast_pos.mpr hNpos
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hN'.ne' hx'.ne',
      Real.log_mul hR'.ne' hS'.ne']
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : (∑ i : Fin k, ∑ j : Fin l, (x i j : ℝ) * Real.log (rowSum x i : ℝ)) =
      ∑ i : Fin k, (rowSum x i : ℝ) * Real.log (rowSum x i : ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul, rowSum_def]
    push_cast
    rfl
  have h2 : (∑ i : Fin k, ∑ j : Fin l, (x i j : ℝ) * Real.log (colSum x j : ℝ)) =
      ∑ j : Fin l, (colSum x j : ℝ) * Real.log (colSum x j : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, colSum_def]
    push_cast
    rfl
  have h3 : (∑ i : Fin k, ∑ j : Fin l, (x i j : ℝ) * Real.log (totalCount x : ℝ)) =
      (totalCount x : ℝ) * Real.log (totalCount x : ℝ) := by
    simp only [← Finset.sum_mul, totalCount_def]
    push_cast
    rfl
  rw [h1, h2, h3]

/-- Empirical mutual information vanishes if and only if all cell counts satisfy exact row-column
independence `x_{ij} * N = R_i * S_j`. -/
theorem empiricalMutualInfo_eq_zero_iff {k l : ℕ} (x : Fin k → Fin l → ℕ)
    (hN : 0 < totalCount x) :
    empiricalMutualInfo x = 0 ↔
      ∀ i j, (x i j : ℝ) * (totalCount x : ℝ) = (rowSum x i : ℝ) * (colSum x j : ℝ) := by
  have : IsProbabilityMeasure (empMeasure x) := isProbabilityMeasure_empMeasure x hN
  have hNpos : (0 : ℝ) < (totalCount x : ℝ) := Nat.cast_pos.mpr hN
  let P : Matrix (Fin k) (Fin l) ℝ := fun i j ↦ (x i j : ℝ) / (totalCount x : ℝ)
  let K : Matrix (Fin k) (Fin l) ℝ :=
    fun i j ↦ ((rowSum x i : ℝ) / (totalCount x : ℝ)) * ((colSum x j : ℝ) / (totalCount x : ℝ))
  have hPK : ∀ i j, K i j = 0 → P i j = 0 := by
    intro i j hK
    dsimp [K] at hK
    rcases mul_eq_zero.mp hK with hR | hS
    · have hR0 : rowSum x i = 0 :=
        Nat.cast_eq_zero.mp ((div_eq_zero_iff.mp hR).resolve_right hNpos.ne')
      have hx0 : x i j = 0 := Nat.eq_zero_of_le_zero
        (hR0 ▸ by
          rw [rowSum_def]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
      simp [P, hx0]
    · have hS0 : colSum x j = 0 :=
        Nat.cast_eq_zero.mp ((div_eq_zero_iff.mp hS).resolve_right hNpos.ne')
      have hx0 : x i j = 0 := Nat.eq_zero_of_le_zero
        (hS0 ▸ by
          rw [colSum_def]
          exact Finset.single_le_sum (f := fun a ↦ x a j) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i))
      simp [P, hx0]
  have hkl : InformationTheory.mutualInfo (empMeasure x) =
      ENNReal.ofReal (Matrix.relEntropy P K) := by
    rw [InformationTheory.mutualInfo_def,
      Measure.klDiv_eq_ofReal_relEntropy_add_mass_correction_of_real_singleton
        (empMeasure x) ((empMeasure x).fst.prod (empMeasure x).snd) P K
        (fun i j ↦ empMeasure_real_singleton x (i, j))
        (fun i j ↦ empMeasure_prod_real_singleton x i j) hPK]
    simp [measureReal_def]
  have hne_top : InformationTheory.mutualInfo (empMeasure x) ≠ ∞ := by
    rw [hkl]; exact ENNReal.ofReal_ne_top
  rw [empiricalMutualInfo_def, ENNReal.toReal_eq_zero_iff, or_iff_left hne_top,
    InformationTheory.mutualInfo_eq_zero_iff]
  constructor
  · intro h i j
    have hsing : (empMeasure x).real {(i, j)} =
        ((empMeasure x).fst.prod (empMeasure x).snd).real {(i, j)} := by
      rw [← h]
    rw [empMeasure_real_singleton, empMeasure_prod_real_singleton] at hsing
    field_simp [hNpos.ne'] at hsing
    exact hsing
  · intro hind
    ext s hs
    rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton,
      ← sum_measure_singleton]
    refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
    have hreal : (empMeasure x).real {(i, j)} =
        ((empMeasure x).fst.prod (empMeasure x).snd).real {(i, j)} := by
      rw [empMeasure_real_singleton, empMeasure_prod_real_singleton]
      have hij := hind i j
      field_simp [hNpos.ne']
      exact hij
    have h1 : empMeasure x {(i, j)} ≠ ∞ := measure_ne_top _ _
    have h2 : ((empMeasure x).fst.prod (empMeasure x).snd) {(i, j)} ≠ ∞ := measure_ne_top _ _
    exact (ENNReal.toReal_eq_toReal_iff' h1 h2).mp hreal

/-! ### Lagrange-Multiplier Inequality for `∏ (1 + 1 / x_i)` -/

private lemma hasDerivAt_log_one_add_inv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ Real.log (1 + 1 / s)) (-1 / (t * (t + 1))) t := by
  have hinv : HasDerivAt (fun s : ℝ ↦ 1 + 1 / s) (-1 / t ^ 2) t := by
    simpa [one_div, div_eq_mul_inv] using (hasDerivAt_inv ht.ne').const_add (1 : ℝ)
  have hpos : 1 + 1 / t ≠ 0 := by positivity
  have h1 : 1 + 1 / t = (t + 1) / t := by field_simp [ht.ne']
  refine ((Real.hasDerivAt_log hpos).comp t hinv).congr_deriv ?_
  rw [h1, inv_div]
  field_simp [ht.ne', (show t + 1 ≠ 0 by linarith)]

private lemma hasDerivAt_neg_inv_mul_add_one {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ -1 / (s * (s + 1))) ((2 * t + 1) / (t * (t + 1)) ^ 2) t := by
  have hmul : HasDerivAt (fun s : ℝ ↦ s * (s + 1)) (1 * (t + 1) + t * 1) t :=
    (hasDerivAt_id t).mul ((hasDerivAt_id t).add_const 1)
  have hne : t * (t + 1) ≠ 0 := by positivity
  have hinv : HasDerivAt (fun s : ℝ ↦ -(s * (s + 1))⁻¹)
      (-(-(1 * (t + 1) + t * 1) / (t * (t + 1)) ^ 2)) t :=
    (hmul.inv hne).neg
  convert hinv using 1
  · ext s; simp [div_eq_mul_inv]
  · ring

private lemma strictConvexOn_log_one_add_inv :
    StrictConvexOn ℝ (Ioi (0 : ℝ)) (fun t : ℝ ↦ Real.log (1 + 1 / t)) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ioi (0 : ℝ)) ?_ ?_
  · refine ContinuousOn.log ?_ (fun t ht ↦ by have : 0 < t := ht; positivity)
    exact continuousOn_const.add (continuousOn_const.div continuousOn_id (fun t ht ↦ ne_of_gt ht))
  · intro t ht
    rw [interior_Ioi] at ht
    have h1 : ∀ s ∈ Ioi (0 : ℝ),
        deriv (fun u : ℝ ↦ Real.log (1 + 1 / u)) s = -1 / (s * (s + 1)) :=
      fun s hs ↦ (hasDerivAt_log_one_add_inv hs).deriv
    have hev : deriv (fun u : ℝ ↦ Real.log (1 + 1 / u)) =ᶠ[nhds t]
        fun s : ℝ ↦ -1 / (s * (s + 1)) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) h1
    change 0 < deriv (deriv (fun u : ℝ ↦ Real.log (1 + 1 / u))) t
    rw [hev.deriv_eq, (hasDerivAt_neg_inv_mul_add_one ht).deriv]
    have ht0 : 0 < t := ht
    positivity

/-- Lower bound `(1 + n / ∑ x_i)^n ≤ ∏ (1 + 1 / x_i)` for positive real numbers `x_1, ..., x_n`. -/
theorem prod_one_add_inv_ge {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    (1 + (n : ℝ) / ∑ i : Fin n, x i) ^ n ≤ ∏ i : Fin n, (1 + 1 / x i) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum_pos : 0 < ∑ i : Fin n, x i :=
    Finset.sum_pos (fun i _ ↦ hx i) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
  let w : Fin n → ℝ := fun _ ↦ (1 : ℝ) / (n : ℝ)
  have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ w i := fun _ _ ↦ by positivity
  have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin n)), w i = 1 := by
    simp [w, hn_pos.ne']
  have hmem : ∀ i ∈ (Finset.univ : Finset (Fin n)), x i ∈ Ioi (0 : ℝ) := fun i _ ↦ hx i
  have hjensen := strictConvexOn_log_one_add_inv.convexOn.map_sum_le hw_nonneg hw_sum hmem
  have hcenter : ∑ i : Fin n, w i • x i = (∑ i : Fin n, x i) / (n : ℝ) := by
    simp [w, smul_eq_mul, div_eq_mul_inv, ← Finset.sum_mul, mul_comm]
  rw [hcenter] at hjensen
  have h1 : 1 + 1 / ((∑ i : Fin n, x i) / (n : ℝ)) = 1 + (n : ℝ) / ∑ i : Fin n, x i := by
    field_simp [hn_pos.ne', hsum_pos.ne']
  rw [h1] at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen hn_pos.le
  have hrhs : (n : ℝ) * ∑ i : Fin n, w i • Real.log (1 + 1 / x i) =
      ∑ i : Fin n, Real.log (1 + 1 / x i) := by
    simp only [w, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hn_pos.ne']
  rw [hrhs] at hmul
  have hexp := Real.exp_le_exp.mpr hmul
  rw [Real.exp_nat_mul, Real.exp_log (by positivity), Real.exp_sum] at hexp
  have hprod : ∏ i : Fin n, Real.exp (Real.log (1 + 1 / x i)) =
      ∏ i : Fin n, (1 + 1 / x i) :=
    Finset.prod_congr rfl fun i _ ↦ Real.exp_log (by have := hx i; positivity)
  rwa [hprod] at hexp

/-- Equality holds in `prod_one_add_inv_ge` if and only if all `x_i` are equal. -/
theorem prod_one_add_inv_eq_iff {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    (1 + (n : ℝ) / ∑ i : Fin n, x i) ^ n = ∏ i : Fin n, (1 + 1 / x i) ↔
      ∀ i j : Fin n, x i = x j := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum_pos : 0 < ∑ i : Fin n, x i :=
    Finset.sum_pos (fun i _ ↦ hx i) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
  let w : Fin n → ℝ := fun _ ↦ (1 : ℝ) / (n : ℝ)
  have hw_pos : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 < w i := fun _ _ ↦ by positivity
  have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin n)), w i = 1 := by
    simp [w, hn_pos.ne']
  have hmem : ∀ i ∈ (Finset.univ : Finset (Fin n)), x i ∈ Ioi (0 : ℝ) := fun i _ ↦ hx i
  have hiff := strictConvexOn_log_one_add_inv.map_sum_eq_iff_of_pos hw_pos hw_sum hmem
  have hcenter : ∑ i : Fin n, w i • x i = (∑ i : Fin n, x i) / (n : ℝ) := by
    simp [w, smul_eq_mul, div_eq_mul_inv, ← Finset.sum_mul, mul_comm]
  have h1 : 1 + 1 / ((∑ i : Fin n, x i) / (n : ℝ)) = 1 + (n : ℝ) / ∑ i : Fin n, x i := by
    field_simp [hn_pos.ne', hsum_pos.ne']
  rw [hcenter, h1] at hiff
  constructor
  · intro heq i j
    have hlog := congrArg Real.log heq
    rw [Real.log_pow, Real.log_prod (fun k _ ↦ by have := hx k; positivity)] at hlog
    have hdiv : Real.log (1 + (n : ℝ) / ∑ k : Fin n, x k) =
        ∑ k : Fin n, w k • Real.log (1 + 1 / x k) := by
      simp only [w, smul_eq_mul, ← Finset.mul_sum]
      field_simp [hn_pos.ne'] at hlog ⊢
      exact hlog
    exact hiff.mp hdiv (Finset.mem_univ i) (Finset.mem_univ j)
  · intro hall
    have heq' : Real.log (1 + (n : ℝ) / ∑ k : Fin n, x k) =
        ∑ k : Fin n, w k • Real.log (1 + 1 / x k) :=
      hiff.mpr (fun i _ j _ ↦ hall i j)
    have hmul : (n : ℝ) * Real.log (1 + (n : ℝ) / ∑ k : Fin n, x k) =
        ∑ k : Fin n, Real.log (1 + 1 / x k) := by
      simp only [w, smul_eq_mul, ← Finset.mul_sum] at heq'
      field_simp [hn_pos.ne'] at heq' ⊢
      exact heq'
    have hexp := congrArg Real.exp hmul
    rw [Real.exp_nat_mul, Real.exp_log (by positivity), Real.exp_sum] at hexp
    have hprod : ∏ k : Fin n, Real.exp (Real.log (1 + 1 / x k)) =
        ∏ k : Fin n, (1 + 1 / x k) :=
      Finset.prod_congr rfl fun k _ ↦ Real.exp_log (by have := hx k; positivity)
    rwa [hprod] at hexp

/-! ### Robbins' Stirling Factorial Bounds -/

private lemma stirlingSeq_eq_mul_sqrt_pi {n : ℕ} (hn : 1 ≤ n) :
    (n ! : ℝ) =
      (n : ℝ) ^ n * Real.exp (-(n : ℝ)) * Real.sqrt (tau * (n : ℝ)) *
        (Stirling.stirlingSeq n / Real.sqrt Real.pi) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Stirling.stirlingSeq, tau_def]
  have hsqrt : Real.sqrt (2 * Real.pi * (n : ℝ)) =
      Real.sqrt (2 * (n : ℝ)) * Real.sqrt Real.pi := by
    rw [show 2 * Real.pi * (n : ℝ) = (2 * (n : ℝ)) * Real.pi by ring,
      Real.sqrt_mul (by positivity)]
  have hpow : ((n : ℝ) / Real.exp 1) ^ n = (n : ℝ) ^ n * Real.exp (-(n : ℝ)) := by
    rw [div_pow, ← Real.exp_nat_mul, Real.exp_neg]
    ring
  rw [hsqrt, hpow]
  have hden : Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) ^ n * Real.exp (-(n : ℝ))) ≠ 0 := by positivity
  field_simp [hden, Real.sqrt_ne_zero'.mpr Real.pi_pos]

private lemma tendsto_log_stirlingSeq_add (n : ℕ) :
    Filter.Tendsto (fun M : ℕ ↦ Real.log (Stirling.stirlingSeq (n + M)))
      Filter.atTop (nhds (Real.log (Real.sqrt Real.pi))) := by
  have hadd : Filter.Tendsto (fun M : ℕ ↦ n + M) Filter.atTop Filter.atTop := by
    simpa [Nat.add_comm] using Filter.tendsto_add_atTop_nat n
  have h1 : Filter.Tendsto (fun M : ℕ ↦ Stirling.stirlingSeq (n + M))
      Filter.atTop (nhds (Real.sqrt Real.pi)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi.comp hadd
  exact (Real.continuousAt_log (Real.sqrt_ne_zero'.mpr Real.pi_pos)).tendsto.comp h1

/-- Robbins' exponential-factor lower factorial bound:
`n^n * exp(-n) * √(τ * n) * exp(1 / (12 * n + 1)) ≤ n!` for `n ≥ 1`. -/
theorem robbins_stirling_exp_lower {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ n * Real.exp (-(n : ℝ)) * Real.sqrt (tau * (n : ℝ)) *
        Real.exp (1 / (12 * (n : ℝ) + 1)) ≤ (n ! : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hstep_inv : ∀ m : ℕ, 1 ≤ m →
      1 / (12 * (m : ℝ) + 1) - 1 / (12 * ((m : ℝ) + 1) + 1) ≤
        Real.log (Stirling.stirlingSeq m) - Real.log (Stirling.stirlingSeq (m + 1)) := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [Nat.succ_eq_add_one]
    have hsum := Stirling.log_stirlingSeq_sdiff_hasSum k
    have hk0 : (1 : ℝ) / (2 * (0 + 1) + 1) * ((1 / (2 * ↑(k + 1) + 1)) ^ 2) ^ (0 + 1) ≤
        Real.log (Stirling.stirlingSeq (k + 1)) - Real.log (Stirling.stirlingSeq (k + 1 + 1)) := by
      have hle := hsum.summable.sum_le_tsum {0} (fun j _ ↦ by positivity)
      rw [hsum.tsum_eq, Finset.sum_singleton] at hle
      simpa using hle
    set u : ℝ := 2 * ((k + 1 : ℕ) : ℝ) + 1
    have hu : (3 : ℝ) ≤ u := by
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      dsimp [u]
      linarith
    have hk0' : 1 / (3 * u ^ 2) ≤
        Real.log (Stirling.stirlingSeq (k + 1)) - Real.log (Stirling.stirlingSeq (k + 1 + 1)) := by
      convert hk0 using 1
      dsimp [u]
      norm_num
      ring
    have hdiff : 1 / (12 * ((k + 1 : ℕ) : ℝ) + 1) -
        1 / (12 * (((k + 1 : ℕ) : ℝ) + 1) + 1) ≤ 1 / (3 * u ^ 2) := by
      have hd1 : 0 < 12 * ((k + 1 : ℕ) : ℝ) + 1 := by positivity
      have hd2 : 0 < 12 * (((k + 1 : ℕ) : ℝ) + 1) + 1 := by positivity
      rw [div_sub_div _ _ hd1.ne' hd2.ne', div_le_div_iff₀ (mul_pos hd1 hd2) (by positivity)]
      have hm_u : ((k + 1 : ℕ) : ℝ) = (u - 1) / 2 := by dsimp [u]; ring
      rw [hm_u]
      nlinarith
    linarith
  have htele : ∀ M : ℕ,
      1 / (12 * (n : ℝ) + 1) - 1 / (12 * ((n + M : ℕ) : ℝ) + 1) ≤
        Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + M)) := by
    intro M
    let a : ℕ → ℝ := fun k ↦ 1 / (12 * ((n + k : ℕ) : ℝ) + 1)
    let b : ℕ → ℝ := fun k ↦ Real.log (Stirling.stirlingSeq (n + k))
    have hstep : ∀ k ∈ Finset.range M, a k - a (k + 1) ≤ b k - b (k + 1) := by
      intro k _
      have h0 := hstep_inv (n + k) (by omega)
      dsimp [a, b]
      rw [← Nat.add_assoc]
      convert h0 using 3
      push_cast
      ring
    have hsum := Finset.sum_le_sum hstep
    rw [Finset.sum_range_sub', Finset.sum_range_sub'] at hsum
    simpa [a, b] using hsum
  have hadd : Filter.Tendsto (fun M : ℕ ↦ n + M) Filter.atTop Filter.atTop := by
    simpa [Nat.add_comm] using Filter.tendsto_add_atTop_nat n
  have htend_b : Filter.Tendsto (fun M : ℕ ↦ (1 : ℝ) / (12 * ((n + M : ℕ) : ℝ) + 1))
      Filter.atTop (nhds 0) := by
    have hden : Filter.Tendsto (fun M : ℕ ↦ 12 * ((n + M : ℕ) : ℝ) + 1)
        Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop 1
        (Filter.Tendsto.const_mul_atTop (by norm_num) (tendsto_natCast_atTop_atTop.comp hadd))
    exact Filter.Tendsto.div_atTop tendsto_const_nhds hden
  have hlim_lhs : Filter.Tendsto (fun M : ℕ ↦
      1 / (12 * (n : ℝ) + 1) - 1 / (12 * ((n + M : ℕ) : ℝ) + 1))
      Filter.atTop (nhds (1 / (12 * (n : ℝ) + 1))) := by
    simpa using tendsto_const_nhds.sub htend_b
  have hlim_rhs : Filter.Tendsto (fun M : ℕ ↦
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + M)))
      Filter.atTop (nhds (Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi))) :=
    tendsto_const_nhds.sub (tendsto_log_stirlingSeq_add n)
  have hlog_le : 1 / (12 * (n : ℝ) + 1) ≤
      Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi) :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Filter.Eventually.of_forall htele)
  have hst_pos : 0 < Stirling.stirlingSeq n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact Stirling.stirlingSeq'_pos m
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_sub, Real.exp_log hst_pos, Real.exp_log (Real.sqrt_pos.mpr Real.pi_pos)] at hexp
  rw [stirlingSeq_eq_mul_sqrt_pi hn]
  have hbase_pos : 0 < (n : ℝ) ^ n * Real.exp (-(n : ℝ)) * Real.sqrt (tau * (n : ℝ)) := by
    have := tau_pos; positivity
  exact mul_le_mul_of_nonneg_left hexp hbase_pos.le

/-- Robbins' linearized lower factorial bound:
`n^n * exp(-n) * √(τ * n) * (1 + 1 / (12 * n + 1)) ≤ n!` for `n ≥ 1`. -/
theorem robbins_stirling_lower {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ n * Real.exp (-(n : ℝ)) * Real.sqrt (tau * (n : ℝ)) *
        (1 + 1 / (12 * (n : ℝ) + 1)) ≤ (n ! : ℝ) := by
  have h1 : 1 + 1 / (12 * (n : ℝ) + 1) ≤ Real.exp (1 / (12 * (n : ℝ) + 1)) := by
    linarith [Real.add_one_le_exp (1 / (12 * (n : ℝ) + 1))]
  have hbase_pos : 0 < (n : ℝ) ^ n * Real.exp (-(n : ℝ)) * Real.sqrt (tau * (n : ℝ)) := by
    have := tau_pos; positivity
  exact le_trans (mul_le_mul_of_nonneg_left h1 hbase_pos.le) (robbins_stirling_exp_lower hn)

/-- Robbins' exponential-factor upper factorial bound:
`n! ≤ n^n * exp(-n) * √(τ * n) * exp(1 / (12 * n))` for `n ≥ 1`. -/
theorem robbins_stirling_exp_upper {n : ℕ} (hn : 1 ≤ n) :
    (n ! : ℝ) ≤
      (n : ℝ) ^ n * Real.exp (-(n : ℝ)) * Real.sqrt (tau * (n : ℝ)) *
        Real.exp (1 / (12 * (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hstep_inv : ∀ m : ℕ, 1 ≤ m →
      Real.log (Stirling.stirlingSeq m) - Real.log (Stirling.stirlingSeq (m + 1)) ≤
        1 / (12 * (m : ℝ)) - 1 / (12 * ((m : ℝ) + 1)) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hst := Stirling.log_stirlingSeq_sdiff_le m
    have heq : 1 / (12 * (m : ℝ) * ((m : ℝ) + 1)) =
        1 / (12 * (m : ℝ)) - 1 / (12 * ((m : ℝ) + 1)) := by
      field_simp [hm_pos.ne', (show (m : ℝ) + 1 ≠ 0 by positivity)]
      ring
    linarith
  have htele : ∀ M : ℕ,
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + M)) ≤
        1 / (12 * (n : ℝ)) := by
    intro M
    let a : ℕ → ℝ := fun k ↦ Real.log (Stirling.stirlingSeq (n + k))
    let b : ℕ → ℝ := fun k ↦ 1 / (12 * ((n + k : ℕ) : ℝ))
    have hstep : ∀ k ∈ Finset.range M, a k - a (k + 1) ≤ b k - b (k + 1) := by
      intro k _
      have h0 := hstep_inv (n + k) (by omega)
      dsimp [a, b]
      rw [← Nat.add_assoc]
      convert h0 using 3
      push_cast
      ring
    have hsum := Finset.sum_le_sum hstep
    rw [Finset.sum_range_sub', Finset.sum_range_sub'] at hsum
    have hbM : 0 ≤ 1 / (12 * ((n + M : ℕ) : ℝ)) := by positivity
    have hsub : Real.log (Stirling.stirlingSeq (n + 0)) - Real.log (Stirling.stirlingSeq (n + M)) ≤
        1 / (12 * ((n + 0 : ℕ) : ℝ)) - 1 / (12 * ((n + M : ℕ) : ℝ)) := hsum
    rw [Nat.add_zero] at hsub
    linarith
  have hlim_lhs : Filter.Tendsto (fun M : ℕ ↦
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + M)))
      Filter.atTop (nhds (Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi))) :=
    tendsto_const_nhds.sub (tendsto_log_stirlingSeq_add n)
  have hlog_le : Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi) ≤
      1 / (12 * (n : ℝ)) :=
    le_of_tendsto' hlim_lhs htele
  have hst_pos : 0 < Stirling.stirlingSeq n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact Stirling.stirlingSeq'_pos m
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_sub, Real.exp_log hst_pos, Real.exp_log (Real.sqrt_pos.mpr Real.pi_pos)] at hexp
  rw [stirlingSeq_eq_mul_sqrt_pi hn]
  have hbase_pos : 0 < (n : ℝ) ^ n * Real.exp (-(n : ℝ)) * Real.sqrt (tau * (n : ℝ)) := by
    have := tau_pos; positivity
  exact mul_le_mul_of_nonneg_left hexp hbase_pos.le

/-- At `n = 1`, replacing `exp(1 / (12 * n))` in Robbins' upper factorial bound by its
first-order linearization `1 + 1 / (12 * n)` yields a strict underestimate of `1! = 1`. -/
theorem robbins_linear_upper_counterexample_one :
    (1 : ℝ) ^ 1 * Real.exp (-(1 : ℝ)) * Real.sqrt (tau * (1 : ℝ)) *
      (1 + 1 / (12 * (1 : ℝ))) < ((1 ! : ℕ) : ℝ) := by
  rw [tau_def, Nat.factorial_one, Nat.cast_one, one_pow, one_mul, mul_one, Real.exp_neg]
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have he : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  have hsq : (Real.sqrt (2 * Real.pi) * (1 + 1 / (12 * (1 : ℝ)))) ^ 2 < (Real.exp 1) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have hlt : Real.sqrt (2 * Real.pi) * (1 + 1 / (12 * (1 : ℝ))) < Real.exp 1 := by
    nlinarith [Real.sqrt_nonneg (2 * Real.pi)]
  rw [← div_eq_inv_mul, div_mul_eq_mul_div, div_lt_one he_pos]
  exact hlt

/-! ### General Contingency-Table Point-Probability Upper Bound -/

private lemma two_div_twelve_sum_le_sum_inv_twelve_add_one {m : ℕ} (hm : 2 ≤ m) {y : Fin m → ℝ}
    (hy : ∀ j, 1 ≤ y j) :
    2 / (12 * ∑ j : Fin m, y j) ≤ ∑ j : Fin m, 1 / (12 * y j + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  set R : ℝ := ∑ j : Fin m, y j
  have hR_ge : (m : ℝ) ≤ R := by
    have h1 : (∑ _j : Fin m, (1 : ℝ)) ≤ ∑ j : Fin m, y j := Finset.sum_le_sum (fun j _ ↦ hy j)
    simpa using h1
  set μ : ℝ := R / (m : ℝ)
  have hμ_pos : 0 < μ := div_pos (by linarith) hm_pos
  have hpt : ∀ j : Fin m,
      1 / (12 * μ + 1) - 12 * (y j - μ) / (12 * μ + 1) ^ 2 ≤ 1 / (12 * y j + 1) := by
    intro j
    have hyj : 0 < 12 * y j + 1 := by have := hy j; linarith
    have hμ1 : 0 < 12 * μ + 1 := by linarith
    have hid : 1 / (12 * y j + 1) - (1 / (12 * μ + 1) - 12 * (y j - μ) / (12 * μ + 1) ^ 2) =
        144 * (y j - μ) ^ 2 / ((12 * y j + 1) * (12 * μ + 1) ^ 2) := by
      field_simp [hyj.ne', hμ1.ne']
      ring
    have hnonneg : 0 ≤ 144 * (y j - μ) ^ 2 / ((12 * y j + 1) * (12 * μ + 1) ^ 2) := by
      positivity
    linarith
  have hsum_pt := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin m))) ↦ hpt j)
  have hsum_dev : ∑ j : Fin m, (y j - μ) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, μ]
    field_simp [hm_pos.ne']
    ring
  have hsum_lin : ∑ j : Fin m, 12 * (y j - μ) / (12 * μ + 1) ^ 2 = 0 := by
    have : ∀ j : Fin m, 12 * (y j - μ) / (12 * μ + 1) ^ 2 =
        (12 / (12 * μ + 1) ^ 2) * (y j - μ) := fun j ↦ by ring
    simp_rw [this, ← Finset.mul_sum, hsum_dev, mul_zero]
  rw [Finset.sum_sub_distrib, hsum_lin, sub_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum_pt
  have hmean_eq : (m : ℝ) * (1 / (12 * μ + 1)) = (m : ℝ) ^ 2 / (12 * R + (m : ℝ)) := by
    dsimp [μ]
    field_simp [hm_pos.ne', (show 12 * R + (m : ℝ) ≠ 0 by linarith)]
  rw [hmean_eq] at hsum_pt
  have h2_le : 2 / (12 * R) ≤ (m : ℝ) ^ 2 / (12 * R + (m : ℝ)) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have hm2 : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    have hmR : 4 * R ≤ (m : ℝ) ^ 2 * R := mul_le_mul_of_nonneg_right hm2 (by linarith)
    nlinarith
  exact le_trans h2_le hsum_pt

private lemma tableProb_eq_one_of_k_eq_one {l : ℕ} (hl : 1 ≤ l) (x : Fin 1 → Fin l → ℕ)
    (hx : ∀ i j, 1 ≤ x i j) :
    tableProb x = 1 ∧
      Real.exp (-(totalCount x : ℝ) * empiricalMutualInfo x) *
        Real.sqrt
          (((∏ i : Fin 1, (rowSum x i : ℝ)) * (∏ j : Fin l, (colSum x j : ℝ))) /
            (tau ^ ((1 - 1) * (l - 1)) * (totalCount x : ℝ) *
              (∏ i : Fin 1, ∏ j : Fin l, (x i j : ℝ)))) = 1 := by
  have hR0 : rowSum x 0 = totalCount x := by simp [totalCount_def, rowSum_def]
  have hSj : ∀ j : Fin l, colSum x j = x 0 j := fun j ↦ by simp [colSum_def]
  have hprodR : (∏ i : Fin 1, (rowSum x i)!) = (totalCount x)! := by simp [hR0]
  have hprodS : (∏ j : Fin l, (colSum x j)!) = ∏ i : Fin 1, ∏ j : Fin l, (x i j)! := by
    simp [hSj]
  have hprob : tableProb x = 1 := by
    rw [tableProb_def, hprodR, hprodS]
    push_cast
    have hden : ((totalCount x)! : ℝ) * ((∏ i : Fin 1, ∏ j : Fin l, (x i j)!) : ℝ) ≠ 0 := by
      have hx_f : ∀ i j, (0 : ℝ) < ((x i j)! : ℝ) :=
        fun i j ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
      have htot_f : (0 : ℝ) < ((totalCount x)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hprod_f : (0 : ℝ) < ((∏ i : Fin 1, ∏ j : Fin l, (x i j)!) : ℝ) :=
        Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ hx_f i j
      positivity
    exact div_self hden
  have hind : ∀ i j, (x i j : ℝ) * (totalCount x : ℝ) = (rowSum x i : ℝ) * (colSum x j : ℝ) := by
    intro i j
    fin_cases i
    simp [hR0, hSj j, mul_comm]
  have hN : 0 < totalCount x := by
    rw [← hR0, rowSum_def]
    exact Finset.sum_pos (fun j _ ↦ hx 0 j) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hl⟩⟩)
  have hI : empiricalMutualInfo x = 0 := (empiricalMutualInfo_eq_zero_iff x hN).mpr hind
  have hprodR' : (∏ i : Fin 1, (rowSum x i : ℝ)) = (totalCount x : ℝ) := by simp [hR0]
  have hprodS' : (∏ j : Fin l, (colSum x j : ℝ)) = ∏ i : Fin 1, ∏ j : Fin l, (x i j : ℝ) := by
    simp [hSj]
  refine ⟨hprob, ?_⟩
  rw [hI, mul_zero, Real.exp_zero, one_mul, Nat.sub_self, zero_mul, pow_zero, one_mul,
    hprodR', hprodS']
  have hden : (totalCount x : ℝ) * (∏ i : Fin 1, ∏ j : Fin l, (x i j : ℝ)) ≠ 0 := by
    have hN' : (0 : ℝ) < (totalCount x : ℝ) := Nat.cast_pos.mpr hN
    have hprod' : (0 : ℝ) < ∏ i : Fin 1, ∏ j : Fin l, (x i j : ℝ) :=
      Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (hx i j)
    positivity
  rw [div_self hden, Real.sqrt_one]

private lemma tableProb_eq_one_of_l_eq_one {k : ℕ} (hk : 1 ≤ k) (x : Fin k → Fin 1 → ℕ)
    (hx : ∀ i j, 1 ≤ x i j) :
    tableProb x = 1 ∧
      Real.exp (-(totalCount x : ℝ) * empiricalMutualInfo x) *
        Real.sqrt
          (((∏ i : Fin k, (rowSum x i : ℝ)) * (∏ j : Fin 1, (colSum x j : ℝ))) /
            (tau ^ ((k - 1) * (1 - 1)) * (totalCount x : ℝ) *
              (∏ i : Fin k, ∏ j : Fin 1, (x i j : ℝ)))) = 1 := by
  have hS0 : colSum x 0 = totalCount x := by simp [totalCount_def, colSum_def]
  have hRi : ∀ i : Fin k, rowSum x i = x i 0 := fun i ↦ by simp [rowSum_def]
  have hprodS : (∏ j : Fin 1, (colSum x j)!) = (totalCount x)! := by simp [hS0]
  have hprodR : (∏ i : Fin k, (rowSum x i)!) = ∏ i : Fin k, ∏ j : Fin 1, (x i j)! := by
    simp [hRi]
  have hprob : tableProb x = 1 := by
    rw [tableProb_def, hprodR, hprodS]
    push_cast
    have hden : ((totalCount x)! : ℝ) * ((∏ i : Fin k, ∏ j : Fin 1, (x i j)!) : ℝ) ≠ 0 := by
      have hx_f : ∀ i j, (0 : ℝ) < ((x i j)! : ℝ) :=
        fun i j ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
      have htot_f : (0 : ℝ) < ((totalCount x)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hprod_f : (0 : ℝ) < ((∏ i : Fin k, ∏ j : Fin 1, (x i j)!) : ℝ) :=
        Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ hx_f i j
      positivity
    rw [mul_comm (((∏ i : Fin k, ∏ j : Fin 1, (x i j)!) : ℝ))]
    exact div_self hden
  have hind : ∀ i j, (x i j : ℝ) * (totalCount x : ℝ) = (rowSum x i : ℝ) * (colSum x j : ℝ) := by
    intro i j
    fin_cases j
    simp [hS0, hRi i]
  have hN : 0 < totalCount x := by
    rw [← hS0, colSum_def]
    exact Finset.sum_pos (fun i _ ↦ hx i 0) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
  have hI : empiricalMutualInfo x = 0 := (empiricalMutualInfo_eq_zero_iff x hN).mpr hind
  have hprodS' : (∏ j : Fin 1, (colSum x j : ℝ)) = (totalCount x : ℝ) := by simp [hS0]
  have hprodR' : (∏ i : Fin k, (rowSum x i : ℝ)) = ∏ i : Fin k, ∏ j : Fin 1, (x i j : ℝ) := by
    simp [hRi]
  refine ⟨hprob, ?_⟩
  rw [hI, mul_zero, Real.exp_zero, one_mul, Nat.sub_self, mul_zero, pow_zero, one_mul,
    hprodR', hprodS', mul_comm (∏ i : Fin k, ∏ j : Fin 1, (x i j : ℝ))]
  have hden : (totalCount x : ℝ) * (∏ i : Fin k, ∏ j : Fin 1, (x i j : ℝ)) ≠ 0 := by
    have hN' : (0 : ℝ) < (totalCount x : ℝ) := Nat.cast_pos.mpr hN
    have hprod' : (0 : ℝ) < ∏ i : Fin k, ∏ j : Fin 1, (x i j : ℝ) :=
      Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (hx i j)
    positivity
  rw [div_self hden, Real.sqrt_one]

/-- Exact null-hypothesis point-probability upper bound for any contingency table without empty
cells: `Pr(X_{ij} = x_{ij}) ≤ exp(-N * I) * √((∏ R_i ∏ S_j) / (τ^{(k-1)(l-1)} N ∏ x_{ij}))`. -/
theorem tableProb_le_exp_neg_mutualInfo_mul_sqrt {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (x : Fin k → Fin l → ℕ) (hx : ∀ i j, 1 ≤ x i j) :
    tableProb x ≤
      Real.exp (-(totalCount x : ℝ) * empiricalMutualInfo x) *
        Real.sqrt
          (((∏ i : Fin k, (rowSum x i : ℝ)) * (∏ j : Fin l, (colSum x j : ℝ))) /
            (tau ^ ((k - 1) * (l - 1)) * (totalCount x : ℝ) *
              (∏ i : Fin k, ∏ j : Fin l, (x i j : ℝ)))) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · obtain ⟨h1, h2⟩ := tableProb_eq_one_of_k_eq_one hl x hx
    rw [h1, h2]
  rcases eq_or_lt_of_le hl with rfl | hl2
  · obtain ⟨h1, h2⟩ := tableProb_eq_one_of_l_eq_one hk x hx
    rw [h1, h2]
  have hne_k : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hne_l : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  have hR1 : ∀ i, 1 ≤ rowSum x i := fun i ↦ by
    obtain ⟨j₀⟩ := hne_l
    exact le_trans (hx i j₀)
      (by
        rw [rowSum_def]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀))
  have hS1 : ∀ j, 1 ≤ colSum x j := fun j ↦ by
    obtain ⟨i₀⟩ := hne_k
    exact le_trans (hx i₀ j)
      (by
        rw [colSum_def]
        exact Finset.single_le_sum (f := fun a ↦ x a j) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i₀))
  have hN1 : 1 ≤ totalCount x := by
    obtain ⟨i₀⟩ := hne_k
    exact le_trans (hR1 i₀)
      (by
        rw [← sum_rowSum_eq_totalCount]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
  have htau : 0 < tau := tau_pos
  have hx_pos : ∀ i j, (0 : ℝ) < (x i j : ℝ) := fun i j ↦ Nat.cast_pos.mpr (hx i j)
  have hR_pos : ∀ i, (0 : ℝ) < (rowSum x i : ℝ) := fun i ↦ Nat.cast_pos.mpr (hR1 i)
  have hS_pos : ∀ j, (0 : ℝ) < (colSum x j : ℝ) := fun j ↦ Nat.cast_pos.mpr (hS1 j)
  have hN_pos : (0 : ℝ) < (totalCount x : ℝ) := Nat.cast_pos.mpr hN1
  let U : ℕ → ℝ := fun n ↦
    (n : ℝ) ^ n * Real.exp (-(n : ℝ)) * Real.sqrt (tau * (n : ℝ)) *
      Real.exp (1 / (12 * (n : ℝ)))
  let L : ℕ → ℝ := fun n ↦
    (n : ℝ) ^ n * Real.exp (-(n : ℝ)) * Real.sqrt (tau * (n : ℝ)) *
      Real.exp (1 / (12 * (n : ℝ) + 1))
  have hL_pos : ∀ {n : ℕ}, 1 ≤ n → 0 < L n := fun {n} hn ↦ by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    dsimp [L]; positivity
  have hnum_le : ((∏ i : Fin k, (rowSum x i)! : ℕ) : ℝ) * ((∏ j : Fin l, (colSum x j)! : ℕ) : ℝ) ≤
      (∏ i : Fin k, U (rowSum x i)) * (∏ j : Fin l, U (colSum x j)) := by
    push_cast
    gcongr with i _ j _
    · exact robbins_stirling_exp_upper (hR1 i)
    · exact robbins_stirling_exp_upper (hS1 j)
  have hden_ge : L (totalCount x) * (∏ i : Fin k, ∏ j : Fin l, L (x i j)) ≤
      ((totalCount x)! : ℝ) * ((∏ i : Fin k, ∏ j : Fin l, (x i j)! : ℕ) : ℝ) := by
    push_cast
    gcongr with i _ j _
    · exact robbins_stirling_exp_lower hN1
    · exact robbins_stirling_exp_lower (hx i j)
  have hdenL_pos : 0 < L (totalCount x) * (∏ i : Fin k, ∏ j : Fin l, L (x i j)) :=
    mul_pos (hL_pos hN1)
      (Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ hL_pos (hx i j))
  have hdiv_le : tableProb x ≤
      ((∏ i : Fin k, U (rowSum x i)) * (∏ j : Fin l, U (colSum x j))) /
        (L (totalCount x) * (∏ i : Fin k, ∏ j : Fin l, L (x i j))) := by
    rw [tableProb_def]
    exact div_le_div₀ (by positivity) hnum_le hdenL_pos hden_ge
  let A_pow : ℝ :=
    ((∏ i : Fin k, (rowSum x i : ℝ) ^ rowSum x i) *
      (∏ j : Fin l, (colSum x j : ℝ) ^ colSum x j)) /
    ((totalCount x : ℝ) ^ totalCount x *
      (∏ i : Fin k, ∏ j : Fin l, (x i j : ℝ) ^ x i j))
  let B_exp : ℝ :=
    ((∏ i : Fin k, Real.exp (-(rowSum x i : ℝ))) *
      (∏ j : Fin l, Real.exp (-(colSum x j : ℝ)))) /
    (Real.exp (-(totalCount x : ℝ)) *
      (∏ i : Fin k, ∏ j : Fin l, Real.exp (-(x i j : ℝ))))
  let C_sqrt : ℝ :=
    ((∏ i : Fin k, Real.sqrt (tau * (rowSum x i : ℝ))) *
      (∏ j : Fin l, Real.sqrt (tau * (colSum x j : ℝ)))) /
    (Real.sqrt (tau * (totalCount x : ℝ)) *
      (∏ i : Fin k, ∏ j : Fin l, Real.sqrt (tau * (x i j : ℝ))))
  let D_corr : ℝ :=
    ((∏ i : Fin k, Real.exp (1 / (12 * (rowSum x i : ℝ)))) *
      (∏ j : Fin l, Real.exp (1 / (12 * (colSum x j : ℝ))))) /
    (Real.exp (1 / (12 * (totalCount x : ℝ) + 1)) *
      (∏ i : Fin k, ∏ j : Fin l, Real.exp (1 / (12 * (x i j : ℝ) + 1))))
  have hfactor :
      ((∏ i : Fin k, U (rowSum x i)) * (∏ j : Fin l, U (colSum x j))) /
        (L (totalCount x) * (∏ i : Fin k, ∏ j : Fin l, L (x i j))) =
      A_pow * B_exp * C_sqrt * D_corr := by
    dsimp [U, L, A_pow, B_exp, C_sqrt, D_corr]
    simp only [Finset.prod_mul_distrib, div_eq_mul_inv, mul_inv]
    ring
  have hA : A_pow = Real.exp (-(totalCount x : ℝ) * empiricalMutualInfo x) := by
    have hpR : 0 < ∏ i : Fin k, (rowSum x i : ℝ) ^ rowSum x i :=
      Finset.prod_pos fun i _ ↦ pow_pos (hR_pos i) _
    have hpS : 0 < ∏ j : Fin l, (colSum x j : ℝ) ^ colSum x j :=
      Finset.prod_pos fun j _ ↦ pow_pos (hS_pos j) _
    have hpx : 0 < ∏ i : Fin k, ∏ j : Fin l, (x i j : ℝ) ^ x i j :=
      Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ pow_pos (hx_pos i j) _
    have hpN : 0 < (totalCount x : ℝ) ^ totalCount x := pow_pos hN_pos _
    have hA_pos : 0 < A_pow := by
      dsimp [A_pow]
      positivity
    rw [← Real.exp_log hA_pos]
    congr 1
    dsimp [A_pow]
    rw [Real.log_div (mul_pos hpR hpS).ne' (mul_pos hpN hpx).ne',
      Real.log_mul hpR.ne' hpS.ne',
      Real.log_mul hpN.ne' hpx.ne',
      Real.log_prod (fun i _ ↦ (pow_pos (hR_pos i) _).ne'),
      Real.log_prod (fun j _ ↦ (pow_pos (hS_pos j) _).ne'),
      Real.log_prod (fun i _ ↦ (Finset.prod_pos fun j _ ↦ pow_pos (hx_pos i j) _).ne')]
    simp only [Real.log_pow, Real.log_prod (fun _ _ ↦ (pow_pos (hx_pos _ _) _).ne')]
    rw [neg_mul, totalCount_mul_empiricalMutualInfo_eq_sub_add x hx]
    ring
  have hB : B_exp = 1 := by
    dsimp [B_exp]
    simp only [← Real.exp_sum, ← Real.exp_add, ← Real.exp_sub]
    convert Real.exp_zero using 2
    simp only [Finset.sum_neg_distrib]
    have hRsum : ∑ i : Fin k, (rowSum x i : ℝ) = (totalCount x : ℝ) := by
      have := sum_rowSum_eq_totalCount x; exact_mod_cast this
    have hSsum : ∑ j : Fin l, (colSum x j : ℝ) = (totalCount x : ℝ) := by
      have := sum_colSum_eq_totalCount x; exact_mod_cast this
    have hxsum : ∑ i : Fin k, ∑ j : Fin l, (x i j : ℝ) = (totalCount x : ℝ) := by
      rw [totalCount_def]; push_cast; rfl
    linarith
  have hsqrt_pow : ∀ m : ℕ, Real.sqrt (tau ^ m) = Real.sqrt tau ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Real.sqrt_mul (pow_nonneg htau.le m), ih, pow_succ]
  have hC : C_sqrt =
      Real.sqrt
        (((∏ i : Fin k, (rowSum x i : ℝ)) * (∏ j : Fin l, (colSum x j : ℝ))) /
          (tau ^ ((k - 1) * (l - 1)) * (totalCount x : ℝ) *
            (∏ i : Fin k, ∏ j : Fin l, (x i j : ℝ)))) := by
    dsimp [C_sqrt]
    have hR1_eq : ∀ i : Fin k, Real.sqrt (tau * (rowSum x i : ℝ)) =
        Real.sqrt tau * Real.sqrt (rowSum x i : ℝ) :=
      fun i ↦ Real.sqrt_mul htau.le _
    have hS1_eq : ∀ j : Fin l, Real.sqrt (tau * (colSum x j : ℝ)) =
        Real.sqrt tau * Real.sqrt (colSum x j : ℝ) :=
      fun j ↦ Real.sqrt_mul htau.le _
    have hx1_eq : ∀ (i : Fin k) (j : Fin l), Real.sqrt (tau * (x i j : ℝ)) =
        Real.sqrt tau * Real.sqrt (x i j : ℝ) :=
      fun i j ↦ Real.sqrt_mul htau.le _
    have hR_sq : ∏ i : Fin k, Real.sqrt (tau * (rowSum x i : ℝ)) =
        Real.sqrt tau ^ k * Real.sqrt (∏ i : Fin k, (rowSum x i : ℝ)) := by
      simp_rw [hR1_eq]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Real.sqrt_prod _ (fun i _ ↦ (hR_pos i).le)]
    have hS_sq : ∏ j : Fin l, Real.sqrt (tau * (colSum x j : ℝ)) =
        Real.sqrt tau ^ l * Real.sqrt (∏ j : Fin l, (colSum x j : ℝ)) := by
      simp_rw [hS1_eq]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Real.sqrt_prod _ (fun j _ ↦ (hS_pos j).le)]
    have hx_sq : ∏ i : Fin k, ∏ j : Fin l, Real.sqrt (tau * (x i j : ℝ)) =
        Real.sqrt tau ^ (k * l) * Real.sqrt (∏ i : Fin k, ∏ j : Fin l, (x i j : ℝ)) := by
      have hinner : ∀ i : Fin k, ∏ j : Fin l, Real.sqrt (tau * (x i j : ℝ)) =
          Real.sqrt tau ^ l * Real.sqrt (∏ j : Fin l, (x i j : ℝ)) := by
        intro i
        simp_rw [hx1_eq i]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Real.sqrt_prod _ (fun j _ ↦ (hx_pos i j).le)]
      simp_rw [hinner]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← pow_mul, mul_comm l k,
        Real.sqrt_prod _ (fun i _ ↦ Finset.prod_nonneg fun j _ ↦ (hx_pos i j).le)]
    rw [hR_sq, hS_sq, Real.sqrt_mul htau.le, hx_sq]
    have hdeg : 1 + k * l = (k + l) + (k - 1) * (l - 1) := by
      zify [hk, hl]
      ring
    have hpow_tau : Real.sqrt tau ^ (1 + k * l) =
        Real.sqrt tau ^ (k + l) * Real.sqrt (tau ^ ((k - 1) * (l - 1))) := by
      rw [hdeg, pow_add, hsqrt_pow]
    have htau_k_l : Real.sqrt tau ^ k * Real.sqrt tau ^ l = Real.sqrt tau ^ (k + l) := by
      rw [← pow_add]
    have hsqrt_num : Real.sqrt (∏ i : Fin k, (rowSum x i : ℝ)) *
        Real.sqrt (∏ j : Fin l, (colSum x j : ℝ)) =
        Real.sqrt ((∏ i : Fin k, (rowSum x i : ℝ)) * (∏ j : Fin l, (colSum x j : ℝ))) := by
      rw [← Real.sqrt_mul (Finset.prod_nonneg fun i _ ↦ (hR_pos i).le)]
    have hsqrt_den : Real.sqrt (tau ^ ((k - 1) * (l - 1))) *
        (Real.sqrt (totalCount x : ℝ) * Real.sqrt (∏ i : Fin k, ∏ j : Fin l, (x i j : ℝ))) =
        Real.sqrt (tau ^ ((k - 1) * (l - 1)) * (totalCount x : ℝ) *
          (∏ i : Fin k, ∏ j : Fin l, (x i j : ℝ))) := by
      rw [← Real.sqrt_mul hN_pos.le,
        ← Real.sqrt_mul (pow_nonneg htau.le _), mul_assoc]
    have hnum_re : Real.sqrt tau ^ k * Real.sqrt (∏ i : Fin k, (rowSum x i : ℝ)) *
        (Real.sqrt tau ^ l * Real.sqrt (∏ j : Fin l, (colSum x j : ℝ))) =
        Real.sqrt tau ^ (k + l) *
          Real.sqrt ((∏ i : Fin k, (rowSum x i : ℝ)) * (∏ j : Fin l, (colSum x j : ℝ))) := by
      calc
        Real.sqrt tau ^ k * Real.sqrt (∏ i : Fin k, (rowSum x i : ℝ)) *
            (Real.sqrt tau ^ l * Real.sqrt (∏ j : Fin l, (colSum x j : ℝ)))
        _ = (Real.sqrt tau ^ k * Real.sqrt tau ^ l) *
              (Real.sqrt (∏ i : Fin k, (rowSum x i : ℝ)) *
                Real.sqrt (∏ j : Fin l, (colSum x j : ℝ))) := by ring
        _ = Real.sqrt tau ^ (k + l) *
              Real.sqrt ((∏ i : Fin k, (rowSum x i : ℝ)) * (∏ j : Fin l, (colSum x j : ℝ))) := by
            rw [htau_k_l, hsqrt_num]
    have hden_re : Real.sqrt tau * Real.sqrt (totalCount x : ℝ) *
        (Real.sqrt tau ^ (k * l) * Real.sqrt (∏ i : Fin k, ∏ j : Fin l, (x i j : ℝ))) =
        Real.sqrt tau ^ (k + l) *
          Real.sqrt (tau ^ ((k - 1) * (l - 1)) * (totalCount x : ℝ) *
            (∏ i : Fin k, ∏ j : Fin l, (x i j : ℝ))) := by
      calc
        Real.sqrt tau * Real.sqrt (totalCount x : ℝ) *
            (Real.sqrt tau ^ (k * l) * Real.sqrt (∏ i : Fin k, ∏ j : Fin l, (x i j : ℝ)))
        _ = Real.sqrt tau ^ (1 + k * l) *
              (Real.sqrt (totalCount x : ℝ) *
                Real.sqrt (∏ i : Fin k, ∏ j : Fin l, (x i j : ℝ))) := by
            rw [add_comm 1 (k * l), pow_succ]
            ring
        _ = Real.sqrt tau ^ (k + l) *
              Real.sqrt (tau ^ ((k - 1) * (l - 1)) * (totalCount x : ℝ) *
                (∏ i : Fin k, ∏ j : Fin l, (x i j : ℝ))) := by
            rw [hpow_tau, mul_assoc, hsqrt_den]
    have hden_pos : 0 < tau ^ ((k - 1) * (l - 1)) * (totalCount x : ℝ) *
        (∏ i : Fin k, ∏ j : Fin l, (x i j : ℝ)) := by
      have hp_x : 0 < ∏ i : Fin k, ∏ j : Fin l, (x i j : ℝ) :=
        Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ hx_pos i j
      positivity
    rw [hnum_re, hden_re,
      mul_div_mul_left _ _ (pow_ne_zero _ (Real.sqrt_ne_zero'.mpr htau)),
      ← Real.sqrt_div (mul_nonneg (Finset.prod_nonneg fun i _ ↦ (hR_pos i).le)
        (Finset.prod_nonneg fun j _ ↦ (hS_pos j).le))]
  have hD : D_corr ≤ 1 := by
    dsimp [D_corr]
    simp only [← Real.exp_sum, ← Real.exp_add, ← Real.exp_sub]
    rw [Real.exp_le_one_iff, sub_nonpos]
    have hrow : ∀ i : Fin k, 2 / (12 * (rowSum x i : ℝ)) ≤
        ∑ j : Fin l, 1 / (12 * (x i j : ℝ) + 1) := by
      intro i
      have hsum_eq : ∑ j : Fin l, (x i j : ℝ) = (rowSum x i : ℝ) := by
        rw [rowSum_def]; push_cast; rfl
      rw [← hsum_eq]
      exact two_div_twelve_sum_le_sum_inv_twelve_add_one hl2 (fun j ↦ Nat.one_le_cast.mpr (hx i j))
    have hcol : ∀ j : Fin l, 2 / (12 * (colSum x j : ℝ)) ≤
        ∑ i : Fin k, 1 / (12 * (x i j : ℝ) + 1) := by
      intro j
      have hsum_eq : ∑ i : Fin k, (x i j : ℝ) = (colSum x j : ℝ) := by
        rw [colSum_def]; push_cast; rfl
      rw [← hsum_eq]
      exact two_div_twelve_sum_le_sum_inv_twelve_add_one hk2 (fun i ↦ Nat.one_le_cast.mpr (hx i j))
    have hsum_row : 2 * ∑ i : Fin k, 1 / (12 * (rowSum x i : ℝ)) ≤
        ∑ i : Fin k, ∑ j : Fin l, 1 / (12 * (x i j : ℝ) + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h2 : 2 * (1 / (12 * (rowSum x i : ℝ))) = 2 / (12 * (rowSum x i : ℝ)) := by ring
      rw [h2]
      exact hrow i
    have hsum_col : 2 * ∑ j : Fin l, 1 / (12 * (colSum x j : ℝ)) ≤
        ∑ i : Fin k, ∑ j : Fin l, 1 / (12 * (x i j : ℝ) + 1) := by
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h2 : 2 * (1 / (12 * (colSum x j : ℝ))) = 2 / (12 * (colSum x j : ℝ)) := by ring
      rw [h2]
      exact hcol j
    have hN_nonneg : 0 ≤ 1 / (12 * (totalCount x : ℝ) + 1) := by positivity
    linarith
  calc
    tableProb x ≤ A_pow * B_exp * C_sqrt * D_corr := hfactor ▸ hdiv_le
    _ = Real.exp (-(totalCount x : ℝ) * empiricalMutualInfo x) *
          Real.sqrt
            (((∏ i : Fin k, (rowSum x i : ℝ)) * (∏ j : Fin l, (colSum x j : ℝ))) /
              (tau ^ ((k - 1) * (l - 1)) * (totalCount x : ℝ) *
                (∏ i : Fin k, ∏ j : Fin l, (x i j : ℝ)))) * D_corr := by
        rw [hA, hB, mul_one, hC]
    _ ≤ Real.exp (-(totalCount x : ℝ) * empiricalMutualInfo x) *
          Real.sqrt
            (((∏ i : Fin k, (rowSum x i : ℝ)) * (∏ j : Fin l, (colSum x j : ℝ))) /
              (tau ^ ((k - 1) * (l - 1)) * (totalCount x : ℝ) *
                (∏ i : Fin k, ∏ j : Fin l, (x i j : ℝ)))) * 1 :=
        mul_le_mul_of_nonneg_left hD (by positivity)
    _ = Real.exp (-(totalCount x : ℝ) * empiricalMutualInfo x) *
          Real.sqrt
            (((∏ i : Fin k, (rowSum x i : ℝ)) * (∏ j : Fin l, (colSum x j : ℝ))) /
              (tau ^ ((k - 1) * (l - 1)) * (totalCount x : ℝ) *
                (∏ i : Fin k, ∏ j : Fin l, (x i j : ℝ)))) := mul_one _

/-! ### `2 × 2` Pearson `χ²`-Statistic Identities -/

private lemma table2x2_marginals {N r n x : ℕ} (hrnx : r + n ≤ N + x) (hx2 : x ≤ min r n) :
    rowSum (table2x2 N r n x) 0 = r ∧
    rowSum (table2x2 N r n x) 1 = N - r ∧
    colSum (table2x2 N r n x) 0 = n ∧
    colSum (table2x2 N r n x) 1 = N - n ∧
    totalCount (table2x2 N r n x) = N := by
  have hxr : x ≤ r := le_trans hx2 (min_le_left r n)
  have hxn : x ≤ n := le_trans hx2 (min_le_right r n)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [rowSum_def, Fin.sum_univ_two]; omega
  · simp [rowSum_def, Fin.sum_univ_two]; omega
  · simp [colSum_def, Fin.sum_univ_two]; omega
  · simp [colSum_def, Fin.sum_univ_two]; omega
  · simp [totalCount_def, Fin.sum_univ_two]; omega

/-- Closed-form Pearson `χ²`-statistic for a `2 × 2` contingency table. -/
theorem pearsonChiSq_table2x2_eq {N r n x : ℕ} (hN : 0 < N) (hr0 : 0 < r) (hrN : r < N)
    (hn0 : 0 < n) (hnN : n < N) (hrnx : r + n ≤ N + x) (hx2 : x ≤ min r n) :
    pearsonChiSq (table2x2 N r n x) =
      ((x : ℝ) - (n : ℝ) * (r : ℝ) / (N : ℝ)) ^ 2 /
        ((n : ℝ) * (r : ℝ) * ((N : ℝ) - (r : ℝ)) * ((N : ℝ) - (n : ℝ)) / (N : ℝ) ^ 3) := by
  obtain ⟨hR0, hR1, hS0, hS1, htot⟩ := table2x2_marginals hrnx hx2
  have hxr : x ≤ r := le_trans hx2 (min_le_left r n)
  have hxn : x ≤ n := le_trans hx2 (min_le_right r n)
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hr' : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr0
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hNr' : (0 : ℝ) < (N : ℝ) - (r : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hrN)
  have hNn' : (0 : ℝ) < (N : ℝ) - (n : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hnN)
  rw [pearsonChiSq_def]
  simp only [Fin.sum_univ_two, hR0, hR1, hS0, hS1, htot, table2x2_zero_zero, table2x2_zero_one,
    table2x2_one_zero, table2x2_one_one, Nat.sub_sub]
  rw [Nat.cast_sub hxr, Nat.cast_sub hxn, Nat.cast_sub hrN.le, Nat.cast_sub hnN.le,
    Nat.cast_sub hrnx, Nat.cast_add, Nat.cast_add]
  field_simp [hN'.ne', hr'.ne', hn'.ne', hNr'.ne', hNn'.ne']
  ring

/-- Relation between the signed Pearson `χ` statistic of a `2 × 2` contingency table and the
standardized hypergeometric random variable `(X - E[X]) / σ(X)`. -/
theorem signedChi2x2_eq_standardized {N r n x : ℕ} (hN : 0 < N) (hr0 : 0 < r) (hrN : r < N)
    (hn0 : 0 < n) (hnN : n < N) (hrnx : r + n ≤ N + x) (hx2 : x ≤ min r n) :
    signedChi2x2 N r n x =
      (((x : ℝ) - ∫ y, y ∂((TauCeti.Probability.hypergeometricMeasure N r n).map
        (Nat.cast : ℕ → ℝ))) /
        Real.sqrt (variance id ((TauCeti.Probability.hypergeometricMeasure N r n).map
          (Nat.cast : ℕ → ℝ)))) *
        Real.sqrt ((N : ℝ) / ((N : ℝ) - 1)) := by
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hr' : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr0
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hNr' : (0 : ℝ) < (N : ℝ) - (r : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hrN)
  have hNn' : (0 : ℝ) < (N : ℝ) - (n : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hnN)
  have hN1' : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
    linarith
  let V : ℝ := (n : ℝ) * (r : ℝ) * ((N : ℝ) - (r : ℝ)) * ((N : ℝ) - (n : ℝ)) / (N : ℝ) ^ 3
  have hV_pos : 0 < V := by dsimp [V]; positivity
  have hmean : ∫ y, y ∂((TauCeti.Probability.hypergeometricMeasure N r n).map
      (Nat.cast : ℕ → ℝ)) = (n : ℝ) * (r : ℝ) / (N : ℝ) :=
    TauCeti.Probability.integral_id_map_cast_hypergeometricMeasure hrN.le hnN.le
  have hvar : variance id ((TauCeti.Probability.hypergeometricMeasure N r n).map
      (Nat.cast : ℕ → ℝ)) = V * ((N : ℝ) / ((N : ℝ) - 1)) := by
    rw [TauCeti.Probability.variance_id_map_cast_hypergeometricMeasure hrN.le hnN.le]
    dsimp [V]
    field_simp [hN'.ne', hN1'.ne']
  rw [hmean, hvar, Real.sqrt_mul hV_pos.le]
  have hchi2 := pearsonChiSq_table2x2_eq hN hr0 hrN hn0 hnN hrnx hx2
  rw [signedChi2x2_def, hchi2]
  dsimp only
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have hscale_ne : Real.sqrt ((N : ℝ) / ((N : ℝ) - 1)) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by positivity)
  rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hscale_ne]
  split_ifs with hlt
  · rw [abs_of_neg (sub_neg.mpr hlt), neg_div, neg_neg]
  · rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp hlt))]

/-! ### Concrete Independence Contingency Table Examples -/

/-- Asymmetric `2 × 2` contingency table `[[4, 16], [16, 64]]` with total count `100`. -/
@[expose] def exampleTableAsym2x2 : Fin 2 → Fin 2 → ℕ
  | 0, 0 => 4
  | 0, 1 => 16
  | 1, 0 => 16
  | 1, 1 => 64

@[simp] lemma exampleTableAsym2x2_zero_zero : exampleTableAsym2x2 0 0 = 4 := rfl
@[simp] lemma exampleTableAsym2x2_zero_one : exampleTableAsym2x2 0 1 = 16 := rfl
@[simp] lemma exampleTableAsym2x2_one_zero : exampleTableAsym2x2 1 0 = 16 := rfl
@[simp] lemma exampleTableAsym2x2_one_one : exampleTableAsym2x2 1 1 = 64 := rfl

lemma rowSum_exampleTableAsym2x2_zero : rowSum exampleTableAsym2x2 0 = 20 := by
  simp [rowSum_def, Fin.sum_univ_two]

lemma rowSum_exampleTableAsym2x2_one : rowSum exampleTableAsym2x2 1 = 80 := by
  simp [rowSum_def, Fin.sum_univ_two]

lemma colSum_exampleTableAsym2x2_zero : colSum exampleTableAsym2x2 0 = 20 := by
  simp [colSum_def, Fin.sum_univ_two]

lemma colSum_exampleTableAsym2x2_one : colSum exampleTableAsym2x2 1 = 80 := by
  simp [colSum_def, Fin.sum_univ_two]

lemma totalCount_exampleTableAsym2x2 : totalCount exampleTableAsym2x2 = 100 := by
  simp [totalCount_def, Fin.sum_univ_two]

/-- The asymmetric `2 × 2` table `[[4, 16], [16, 64]]` has zero empirical mutual information
and zero Pearson `χ²`-statistic. -/
theorem exampleTableAsym2x2_properties :
    empiricalMutualInfo exampleTableAsym2x2 = 0 ∧
    pearsonChiSq exampleTableAsym2x2 = 0 := by
  refine ⟨?_, ?_⟩
  · have hN : 0 < totalCount exampleTableAsym2x2 := by
      rw [totalCount_exampleTableAsym2x2]; norm_num
    rw [empiricalMutualInfo_eq_zero_iff exampleTableAsym2x2 hN]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [rowSum_exampleTableAsym2x2_zero, rowSum_exampleTableAsym2x2_one,
        colSum_exampleTableAsym2x2_zero, colSum_exampleTableAsym2x2_one,
        totalCount_exampleTableAsym2x2] <;> norm_num
  · rw [pearsonChiSq_def]
    simp [Fin.sum_univ_two, rowSum_exampleTableAsym2x2_zero, rowSum_exampleTableAsym2x2_one,
      colSum_exampleTableAsym2x2_zero, colSum_exampleTableAsym2x2_one,
      totalCount_exampleTableAsym2x2]
    norm_num

/-- Symmetric `2 × 3` contingency table with all six cells equal to `18` and total count `108`. -/
@[expose] def exampleTableSym2x3 : Fin 2 → Fin 3 → ℕ
  | _, _ => 18

@[simp] lemma exampleTableSym2x3_apply (i : Fin 2) (j : Fin 3) :
    exampleTableSym2x3 i j = 18 := rfl

lemma rowSum_exampleTableSym2x3 (i : Fin 2) : rowSum exampleTableSym2x3 i = 54 := by
  simp [rowSum_def]

lemma colSum_exampleTableSym2x3 (j : Fin 3) : colSum exampleTableSym2x3 j = 36 := by
  simp [colSum_def]

lemma totalCount_exampleTableSym2x3 : totalCount exampleTableSym2x3 = 108 := by
  simp [totalCount_def]

/-- The symmetric `2 × 3` table with constant cell count `18` has zero empirical mutual
information and zero Pearson `χ²`-statistic. -/
theorem exampleTableSym2x3_properties :
    empiricalMutualInfo exampleTableSym2x3 = 0 ∧
    pearsonChiSq exampleTableSym2x3 = 0 := by
  refine ⟨?_, ?_⟩
  · have hN : 0 < totalCount exampleTableSym2x3 := by
      rw [totalCount_exampleTableSym2x3]; norm_num
    rw [empiricalMutualInfo_eq_zero_iff exampleTableSym2x3 hN]
    intro i j
    simp [rowSum_exampleTableSym2x3, colSum_exampleTableSym2x3, totalCount_exampleTableSym2x3]
    norm_num
  · rw [pearsonChiSq_def]
    simp [rowSum_exampleTableSym2x3, colSum_exampleTableSym2x3, totalCount_exampleTableSym2x3]
    norm_num

/-- Symmetric `3 × 3` contingency table with all nine cells equal to `4` and total count `36`. -/
@[expose] def exampleTableSym3x3 : Fin 3 → Fin 3 → ℕ
  | _, _ => 4

@[simp] lemma exampleTableSym3x3_apply (i j : Fin 3) :
    exampleTableSym3x3 i j = 4 := rfl

lemma rowSum_exampleTableSym3x3 (i : Fin 3) : rowSum exampleTableSym3x3 i = 12 := by
  simp [rowSum_def]

lemma colSum_exampleTableSym3x3 (j : Fin 3) : colSum exampleTableSym3x3 j = 12 := by
  simp [colSum_def]

lemma totalCount_exampleTableSym3x3 : totalCount exampleTableSym3x3 = 36 := by
  simp [totalCount_def]

/-- The symmetric `3 × 3` table with constant cell count `4` has zero empirical mutual
information and zero Pearson `χ²`-statistic. -/
theorem exampleTableSym3x3_properties :
    empiricalMutualInfo exampleTableSym3x3 = 0 ∧
    pearsonChiSq exampleTableSym3x3 = 0 := by
  refine ⟨?_, ?_⟩
  · have hN : 0 < totalCount exampleTableSym3x3 := by
      rw [totalCount_exampleTableSym3x3]; norm_num
    rw [empiricalMutualInfo_eq_zero_iff exampleTableSym3x3 hN]
    intro i j
    simp [rowSum_exampleTableSym3x3, colSum_exampleTableSym3x3, totalCount_exampleTableSym3x3]
    norm_num
  · rw [pearsonChiSq_def]
    simp [rowSum_exampleTableSym3x3, colSum_exampleTableSym3x3, totalCount_exampleTableSym3x3]
    norm_num

end

end Papers.arxiv_1402_0092
