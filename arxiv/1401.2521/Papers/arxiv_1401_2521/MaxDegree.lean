module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Deák, "Limits of Random Trees",
   arXiv:1401.2521 (v1), https://arxiv.org/abs/1401.2521, DOI:
   https://doi.org/10.1007/s10474-013-0321-0. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1401_2521.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Papers.arxiv_1401_2521.Asymptotics
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Maximum Degree Bounds and Asymptotics in Deák's Random Tree Model

Formalizes the maximum-degree tail bounds, expectation asymptotics, and almost-sure logarithmic
upper bound for random trees under `Π_n = deakTreeMeasure n hn` from Section 3
(`\label{deg_dist_max_deg}`, lines 167–226) and Remark 5 (`\label{max_deg_rem}`, lines 742–746)
of Attila Deák, *Limits of Random Trees* (`arXiv:1401.2521v1`, Acta Math. Hungar. 141 (2013),
185–201):

1. **Upper tail bounds and `3 log_3 n` bound**: single-vertex tail bound
   `Papers.«arxiv-1401.2521».deakTreeMeasure_real_deg_gt_lt`, maximum-degree upper tail bound
   `Papers.«arxiv-1401.2521».deakTreeMeasure_real_maxTreeDeg_gt_lt` (Lemma 3), and the
   `O(log n / n^2)` almost-sure `3 log_3 n` bound (Remark 5).
2. **Lower tail bounds via generating polynomial and Stirling asymptotics**: generating-polynomial
   bound at `x₀ = 1 / 3` (`Papers.«arxiv-1401.2521».deakTreeMeasure_real_maxTreeDeg_le_sum_pow`),
   exponential-binomial bound
   (`Papers.«arxiv-1401.2521».deakTreeMeasure_real_maxTreeDeg_le_exp_bound`), uniform repaired
   Lemma 4 for all `n ≥ 2`
   (`Papers.«arxiv-1401.2521».deakTreeMeasure_real_maxTreeDeg_le_const_sqrt_exp`), eventual
   repaired Lemma 4 with the exact `1 / 9` constant
   (`Papers.«arxiv-1401.2521».deakTreeMeasure_real_maxTreeDeg_le_eventually`), and the
   `n = 2, k = 1` counterexample to the unquantified small-`n` statement
   (`Papers.«arxiv-1401.2521».lemma_maximum_felso_becsles_counterexample`).
3. **Asymptotic expectation of the maximum degree**: expectation split inequalities, the limit
   `E[D(X_n)] / log_3 n → 1` (`Papers.«arxiv-1401.2521».tendsto_expect_maxTreeDeg_div_logb`), and
   the `(1 ± ε) log_3 n` sandwich (`Papers.«arxiv-1401.2521».expect_maxTreeDeg_asymptotic`,
   Theorem 2).

## Main declarations

- `Papers.«arxiv-1401.2521».deakTreeMeasure_real_deg_gt_lt`
- `Papers.«arxiv-1401.2521».deakTreeMeasure_real_maxTreeDeg_gt_lt`
- `Papers.«arxiv-1401.2521».lemma_maximum_also_becsles_counterexample`
- `Papers.«arxiv-1401.2521».deakTreeMeasure_real_maxTreeDeg_ge_three_log_le`
- `Papers.«arxiv-1401.2521».deakTreeMeasure_real_maxTreeDeg_ge_three_log`
- `Papers.«arxiv-1401.2521».deakTreeMeasure_real_maxTreeDeg_gt_three_log`
- `Papers.«arxiv-1401.2521».summable_deakTreeMeasure_real_maxTreeDeg_ge_three_log`
- `Papers.«arxiv-1401.2521».deakTreeMeasure_real_maxTreeDeg_le_sum_pow`
- `Papers.«arxiv-1401.2521».deakTreeMeasure_real_maxTreeDeg_le_exp_bound`
- `Papers.«arxiv-1401.2521».deakTreeMeasure_real_maxTreeDeg_le_const_sqrt_exp`
- `Papers.«arxiv-1401.2521».deakTreeMeasure_real_maxTreeDeg_le_eventually`
- `Papers.«arxiv-1401.2521».lemma_maximum_felso_becsles_counterexample`
- `Papers.«arxiv-1401.2521».expect_maxTreeDeg_le_split`
- `Papers.«arxiv-1401.2521».expect_maxTreeDeg_ge_mul_prob`
- `Papers.«arxiv-1401.2521».tendsto_expect_maxTreeDeg_div_logb`
- `Papers.«arxiv-1401.2521».expect_maxTreeDeg_asymptotic`

## Source correspondence

Corresponds to `main.tex` (`arXiv:1401.2521v1`):
- Lemma 3 (`\label{lemma_maximum_also_becsles}`, lines 179–192):
  `deakTreeMeasure_real_deg_gt_lt`, `deakTreeMeasure_real_maxTreeDeg_gt_lt`,
  `lemma_maximum_also_becsles_counterexample`.
- Lemma 4 (`\label{lemma_maximum_felso_becsles}`, lines 194–214):
  `deakTreeMeasure_real_maxTreeDeg_le_sum_pow`, `deakTreeMeasure_real_maxTreeDeg_le_exp_bound`,
  `deakTreeMeasure_real_maxTreeDeg_le_const_sqrt_exp`,
  `deakTreeMeasure_real_maxTreeDeg_le_eventually`, `lemma_maximum_felso_becsles_counterexample`.
- Theorem 2 (lines 170–174, 217–225):
  `expect_maxTreeDeg_le_split`, `expect_maxTreeDeg_ge_mul_prob`,
  `tendsto_expect_maxTreeDeg_div_logb`, `expect_maxTreeDeg_asymptotic`.
- Remark 5 (`\label{max_deg_rem}`, lines 742–746):
  `deakTreeMeasure_real_maxTreeDeg_ge_three_log_le`,
  `deakTreeMeasure_real_maxTreeDeg_ge_three_log`,
  `deakTreeMeasure_real_maxTreeDeg_gt_three_log`,
  `summable_deakTreeMeasure_real_maxTreeDeg_ge_three_log`.

## Formalization notes

1. In Lemma 3 (`\label{lemma_maximum_also_becsles}`, line 181), the bound
   `P(D > k) < (1 + δ) (4 / 3) (k / 3^k) n` implicitly requires `1 ≤ k` (at `k = 0`,
   `P(D > 0) = 1` for `n ≥ 2` while the right-hand side is `0`). The proof's intermediate step
   `n (1 + δ) (2k + 3) / 3^{k+1} ≤ (1 + δ) (4 / 3) (k / 3^k) n` requires `k ≥ 2`, while at `k = 1`
   the bound holds trivially at `n = 2` (`P(D > 1) = 0`) and via `P(D > 1) ≤ 1 < (4/9)(1+δ)n`
   for `n ≥ 3`.
2. In Lemma 4 (`\label{lemma_maximum_felso_becsles}`, line 195), the stated inequality
   `P(D ≤ k) < (1 / 9) √n exp(-n (4 / 9) (k + 1) / 3^k)` does not hold unconditionally for
   small `n` (at `n = 2, k = 1`, `P(D ≤ 1) = 1` while `(1 / 9) √2 exp(-16 / 27) < 2 / 9 < 1`; see
   `lemma_maximum_felso_becsles_counterexample`), because Stirling's asymptotic for
   `(1 / 9) (27 / 4)^n / choose(3n - 3, n - 2)` has leading coefficient `√(3π)` rather than
   `1 / 9`. The inequality holds for all `n ≥ 2` with a positive constant `C` replacing `1 / 9`
   (`deakTreeMeasure_real_maxTreeDeg_le_const_sqrt_exp`), and holds with the exact constant
   `1 / 9` for all sufficiently large `n ≥ n₀` (`deakTreeMeasure_real_maxTreeDeg_le_eventually`).
-/

@[expose] public section

namespace Papers.arxiv_1401_2521

open Filter MeasureTheory Topology
open scoped Nat

/-! ### 1. Upper Tail Bounds and Almost-Sure `3 log_3 n` Bound -/

section UpperTails

private lemma two_le_logb_three {n : ℕ} (hn : 9 ≤ n) : 2 ≤ Real.logb 3 (n : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpow : (3 : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) := by norm_num; exact_mod_cast hn
  have hlog := (Real.logb_le_logb (b := 3) (by norm_num) (by positivity) hnpos).mpr hpow
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog

private lemma measureReal_maxTreeDeg_gt_le_sum {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (deakTreeMeasure n hn).real {T : LabeledTree n | k < maxTreeDeg T} ≤
      ∑ v : Fin n, (deakTreeMeasure n hn).real {T : LabeledTree n | k < treeDeg T v} := by
  have hunion :
      {T : LabeledTree n | k < maxTreeDeg T} =
        ⋃ v ∈ (Finset.univ : Finset (Fin n)), {T : LabeledTree n | k < treeDeg T v} := by
    ext T; simp [lt_maxTreeDeg_iff]
  rw [hunion]
  exact measureReal_biUnion_finset_le Finset.univ fun v ↦ {T : LabeledTree n | k < treeDeg T v}

/-- Single-vertex degree upper tail bound: for every `δ > 0`, there exists `n₀` such that for
all `n > n₀`, `2 ≤ n`, `v : Fin n`, and `k : ℕ`,
`Π_n(d_v > k) < (1 + δ) * (2k + 3) / 3^(k + 1)`. -/
theorem deakTreeMeasure_real_deg_gt_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n > n₀, ∀ (hn : 2 ≤ n) (v : Fin n) (k : ℕ),
      (deakTreeMeasure n hn).real {T : LabeledTree n | k < treeDeg T v} <
        (1 + δ) * ((2 * (k : ℝ) + 3) / (3 : ℝ) ^ (k + 1)) := by
  obtain ⟨n₀, hn₀⟩ := choose_deg_singleton_lt_of_delta hδ
  refine ⟨n₀, fun n hnlt hn v k ↦ ?_⟩
  by_cases hkn : n - 1 ≤ k
  · have hempty : {T : LabeledTree n | k < treeDeg T v} = ∅ := by
      ext T; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hlt; have hle := treeDeg_le_sub_one hn T v; omega
    rw [hempty, measureReal_empty]; positivity
  · have hklt : k < n - 1 := Nat.lt_of_not_le hkn
    let I : Finset ℕ := Finset.Icc (k + 1) (n - 1)
    have hI_ne : I.Nonempty := ⟨k + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    have hunion :
        {T : LabeledTree n | k < treeDeg T v} =
          ⋃ j ∈ I, {T : LabeledTree n | treeDeg T v = j} := by
      ext T
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, I, Finset.mem_Icc]
      exact ⟨fun hlt ↦ ⟨treeDeg T v, ⟨by omega, treeDeg_le_sub_one hn T v⟩, rfl⟩,
        fun ⟨j, ⟨hj1, _⟩, hj⟩ ↦ by omega⟩
    have hmeas :
        (deakTreeMeasure n hn).real {T : LabeledTree n | k < treeDeg T v} ≤
          ∑ j ∈ I, (deakTreeMeasure n hn).real {T : LabeledTree n | treeDeg T v = j} := by
      rw [hunion]
      exact measureReal_biUnion_finset_le I fun j ↦ {T : LabeledTree n | treeDeg T v = j}
    have hterm_lt :
        ∀ j ∈ I,
          (deakTreeMeasure n hn).real {T : LabeledTree n | treeDeg T v = j} <
            (1 + δ) * ((4 / 3 : ℝ) * (j : ℝ) / (3 : ℝ) ^ j) := by
      intro j hj
      have hjI := Finset.mem_Icc.mp hj
      rw [deakTreeMeasure_real_deg_singleton hn v hjI.2]
      convert hn₀ n hnlt j (by omega) hjI.2 using 1; ring
    have hshift :
        ∑ j ∈ I, (1 + δ) * ((4 / 3 : ℝ) * (j : ℝ) / (3 : ℝ) ^ j) =
          (1 + δ) * ∑ m ∈ Finset.range (n - 1 - k),
            (4 / 3 : ℝ) * ((k + 1 + m : ℕ) : ℝ) / (3 : ℝ) ^ (k + 1 + m) := by
      rw [← Finset.mul_sum]; congr 1
      refine Finset.sum_bij (fun j _ ↦ j - (k + 1))
        (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
        (fun j₁ hj₁ j₂ hj₂ heq ↦ by
          have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega)
        (fun m hm ↦ ⟨k + 1 + m, Finset.mem_Icc.mpr ⟨by omega,
          by have := Finset.mem_range.mp hm; omega⟩, by omega⟩)
        (fun j hj ↦ by have := Finset.mem_Icc.mp hj; rw [show k + 1 + (j - (k + 1)) = j by omega])
    have htail_le :
        ∑ m ∈ Finset.range (n - 1 - k),
            (4 / 3 : ℝ) * ((k + 1 + m : ℕ) : ℝ) / (3 : ℝ) ^ (k + 1 + m) ≤
          (2 * (k : ℝ) + 3) / (3 : ℝ) ^ (k + 1) :=
      sum_le_hasSum (Finset.range (n - 1 - k)) (fun m _ ↦ by positivity)
        (hasSum_mul_inv_three_pow_tail k)
    calc (deakTreeMeasure n hn).real {T : LabeledTree n | k < treeDeg T v}
        ≤ ∑ j ∈ I, (deakTreeMeasure n hn).real {T : LabeledTree n | treeDeg T v = j} := hmeas
      _ < ∑ j ∈ I, (1 + δ) * ((4 / 3 : ℝ) * (j : ℝ) / (3 : ℝ) ^ j) :=
          Finset.sum_lt_sum_of_nonempty hI_ne hterm_lt
      _ = (1 + δ) * ∑ m ∈ Finset.range (n - 1 - k),
            (4 / 3 : ℝ) * ((k + 1 + m : ℕ) : ℝ) / (3 : ℝ) ^ (k + 1 + m) := hshift
      _ ≤ (1 + δ) * ((2 * (k : ℝ) + 3) / (3 : ℝ) ^ (k + 1)) := by gcongr

/-- Maximum degree upper tail bound: for every `δ > 0`, there exists `n₀` such that for all
`n > n₀`, `2 ≤ n`, and `k ≥ 1`, `Π_n(D > k) < (1 + δ) * (4 / 3) * (k / 3^k) * n`. -/
theorem deakTreeMeasure_real_maxTreeDeg_gt_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n > n₀, ∀ (hn : 2 ≤ n) (k : ℕ), 1 ≤ k →
      (deakTreeMeasure n hn).real {T : LabeledTree n | k < maxTreeDeg T} <
        (1 + δ) * (4 / 3 : ℝ) * ((k : ℝ) / (3 : ℝ) ^ k) * (n : ℝ) := by
  obtain ⟨m, hm⟩ := deakTreeMeasure_real_deg_gt_lt hδ
  refine ⟨max m 2, fun n hnlt hn k hk ↦ ?_⟩
  have hn3 : 3 ≤ n := by omega
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hrhs : (1 : ℝ) < (1 + δ) * (4 / 3 : ℝ) * (((1 : ℕ) : ℝ) / (3 : ℝ) ^ 1) * (n : ℝ) := by
      norm_num; nlinarith
    exact lt_of_le_of_lt measureReal_le_one hrhs
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hsum_lt :
        ∑ v : Fin n, (deakTreeMeasure n hn).real {T : LabeledTree n | k < treeDeg T v} <
          (n : ℝ) * ((1 + δ) * ((2 * (k : ℝ) + 3) / (3 : ℝ) ^ (k + 1))) := by
      calc ∑ v : Fin n, (deakTreeMeasure n hn).real {T : LabeledTree n | k < treeDeg T v}
          < ∑ _v : Fin n, (1 + δ) * ((2 * (k : ℝ) + 3) / (3 : ℝ) ^ (k + 1)) :=
            Finset.sum_lt_sum_of_nonempty hne fun v _ ↦ hm n (by omega) hn v k
        _ = (n : ℝ) * ((1 + δ) * ((2 * (k : ℝ) + 3) / (3 : ℝ) ^ (k + 1))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
    have hcmp :
        (2 * (k : ℝ) + 3) / (3 : ℝ) ^ (k + 1) ≤ (4 / 3 : ℝ) * ((k : ℝ) / (3 : ℝ) ^ k) := by
      rw [pow_succ, div_le_iff₀ (by positivity)]
      calc 2 * (k : ℝ) + 3 ≤ 4 * (k : ℝ) := by linarith
        _ = (4 / 3 : ℝ) * ((k : ℝ) / (3 : ℝ) ^ k) * ((3 : ℝ) ^ k * 3) := by field_simp
    calc (deakTreeMeasure n hn).real {T : LabeledTree n | k < maxTreeDeg T}
        ≤ ∑ v : Fin n, (deakTreeMeasure n hn).real {T : LabeledTree n | k < treeDeg T v} :=
          measureReal_maxTreeDeg_gt_le_sum hn k
      _ < (n : ℝ) * ((1 + δ) * ((2 * (k : ℝ) + 3) / (3 : ℝ) ^ (k + 1))) := hsum_lt
      _ ≤ (n : ℝ) * ((1 + δ) * ((4 / 3 : ℝ) * ((k : ℝ) / (3 : ℝ) ^ k))) := by gcongr
      _ = (1 + δ) * (4 / 3 : ℝ) * ((k : ℝ) / (3 : ℝ) ^ k) * (n : ℝ) := by ring

/-- Concrete counterexample at `k = 0` (in particular at `n = 2, k = 0`) to the unguarded statement
of Lemma 3 (`\label{lemma_maximum_also_becsles}` without `1 ≤ k`): for every `n ≥ 2`, every tree
`T : LabeledTree n` satisfies `0 < maxTreeDeg T`, so `Π_n(D > 0) = 1`, whereas the right-hand
side vanishes at `k = 0`. -/
theorem lemma_maximum_also_becsles_counterexample {n : ℕ} (hn : 2 ≤ n) (δ : ℝ) :
    (deakTreeMeasure n hn).real {T : LabeledTree n | 0 < maxTreeDeg T} = 1 ∧
      (1 + δ) * (4 / 3 : ℝ) * (((0 : ℕ) : ℝ) / (3 : ℝ) ^ 0) * (n : ℝ) = 0 ∧
      ¬ ((deakTreeMeasure n hn).real {T : LabeledTree n | 0 < maxTreeDeg T} <
          (1 + δ) * (4 / 3 : ℝ) * (((0 : ℕ) : ℝ) / (3 : ℝ) ^ 0) * (n : ℝ)) := by
  have hprob : (deakTreeMeasure n hn).real {T : LabeledTree n | 0 < maxTreeDeg T} = 1 := by
    have huniv : {T : LabeledTree n | 0 < maxTreeDeg T} = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun T ↦
        (lt_maxTreeDeg_iff T 0).mpr ⟨⟨0, by omega⟩, treeDeg_pos hn T ⟨0, by omega⟩⟩
    rw [huniv, probReal_univ]
  have hrhs : (1 + δ) * (4 / 3 : ℝ) * (((0 : ℕ) : ℝ) / (3 : ℝ) ^ 0) * (n : ℝ) = 0 := by
    simp
  exact ⟨hprob, hrhs, by linarith⟩

/-- Quantitative `O(log n / n^2)` bound for `Π_n(D ≥ 3 log_3 n)`: for all sufficiently large
`n`, `Π_n(D ≥ 3 log_3 n) ≤ 10 * log_3 n / n^2`. -/
theorem deakTreeMeasure_real_maxTreeDeg_ge_three_log_le :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ (n : ℕ) (hn : 2 ≤ n), N ≤ n →
      (deakTreeMeasure n hn).real
          {T : LabeledTree n | 3 * Real.logb 3 (n : ℝ) ≤ (maxTreeDeg T : ℝ)} ≤
        10 * Real.logb 3 (n : ℝ) / (n : ℝ) ^ 2 := by
  obtain ⟨n₀, hn₀⟩ := deakTreeMeasure_real_deg_gt_lt (δ := 1 / 4) (by norm_num)
  refine ⟨max (n₀ + 1) 9, by omega, fun n hn hN ↦ ?_⟩
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  set L : ℝ := Real.logb 3 (n : ℝ)
  have hL2 : 2 ≤ L := two_le_logb_three (by omega)
  have hc6 : 6 ≤ ⌈3 * L⌉₊ := by exact_mod_cast ((by linarith : (6 : ℝ) ≤ 3 * L).trans
    (Nat.le_ceil (3 * L)))
  set k : ℕ := ⌈3 * L⌉₊ - 1
  have hk_lt : (k : ℝ) < 3 * L := Nat.lt_ceil.mp (by omega)
  have hk1_ge : 3 * L ≤ ((k + 1 : ℕ) : ℝ) := by
    rw [show k + 1 = ⌈3 * L⌉₊ by omega]; exact Nat.le_ceil (3 * L)
  have hsub :
      {T : LabeledTree n | 3 * L ≤ (maxTreeDeg T : ℝ)} ⊆
        {T : LabeledTree n | k < maxTreeDeg T} := fun T hT ↦
    Nat.cast_lt.mp (lt_of_lt_of_le hk_lt hT)
  have hsum_le :
      ∑ v : Fin n, (deakTreeMeasure n hn).real {T : LabeledTree n | k < treeDeg T v} ≤
        (n : ℝ) * ((1 + 1 / 4 : ℝ) * ((2 * (k : ℝ) + 3) / (3 : ℝ) ^ (k + 1))) := by
    calc ∑ v : Fin n, (deakTreeMeasure n hn).real {T : LabeledTree n | k < treeDeg T v}
        ≤ ∑ _v : Fin n, (1 + 1 / 4 : ℝ) * ((2 * (k : ℝ) + 3) / (3 : ℝ) ^ (k + 1)) :=
          Finset.sum_le_sum fun v _ ↦ (hn₀ n (by omega) hn v k).le
      _ = (n : ℝ) * ((1 + 1 / 4 : ℝ) * ((2 * (k : ℝ) + 3) / (3 : ℝ) ^ (k + 1))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpow3 : (n : ℝ) ^ 3 ≤ (3 : ℝ) ^ (k + 1) := by
    have hrpow : (n : ℝ) ^ (3 : ℕ) = (3 : ℝ) ^ (3 * L) := by
      rw [show (3 * L : ℝ) = L * ((3 : ℕ) : ℝ) by ring,
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast,
        Real.rpow_logb (by norm_num) (by norm_num) hnpos]
    rw [hrpow, ← Real.rpow_natCast (3 : ℝ) (k + 1)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hk1_ge
  have hrat :
      (n : ℝ) * ((1 + 1 / 4 : ℝ) * ((2 * (k : ℝ) + 3) / (3 : ℝ) ^ (k + 1))) ≤
        10 * L / (n : ℝ) ^ 2 := by
    have hnum : (1 + 1 / 4 : ℝ) * (2 * (k : ℝ) + 3) ≤ 10 * L := by nlinarith
    have h1 :
        (1 + 1 / 4 : ℝ) * ((2 * (k : ℝ) + 3) / (3 : ℝ) ^ (k + 1)) ≤ (10 * L) / (n : ℝ) ^ 3 := by
      rw [← mul_div_assoc]; exact div_le_div₀ (by linarith) hnum (by positivity) hpow3
    calc (n : ℝ) * ((1 + 1 / 4 : ℝ) * ((2 * (k : ℝ) + 3) / (3 : ℝ) ^ (k + 1)))
        ≤ (n : ℝ) * (10 * L / (n : ℝ) ^ 3) := by gcongr
      _ = 10 * L / (n : ℝ) ^ 2 := by have hn_ne : (n : ℝ) ≠ 0 := hnpos.ne'; field_simp
  exact ((measureReal_mono hsub).trans (measureReal_maxTreeDeg_gt_le_sum hn k)).trans
    (hsum_le.trans hrat)

private lemma tendsto_logb_div_rpow {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ Real.logb 3 (n + 2 : ℝ) / (n + 2 : ℝ) ^ r) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun x : ℝ ↦ (Real.log x / x ^ r) / Real.log 3) atTop (𝓝 (0 / Real.log 3)) :=
    (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero.div_const (Real.log 3)
  rw [zero_div] at hdiv
  have hnat : Tendsto (fun n : ℕ ↦ (n + 2 : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  refine (hdiv.comp hnat).congr fun n ↦ ?_
  simp only [Function.comp_apply, Real.logb]; ring

/-- Almost-sure upper bound in Remark 5: `Π_n(D ≥ 3 log_3 n) → 0` as `n → ∞`, so `D < 3 log_3 n`
holds with probability tending to `1`. -/
theorem deakTreeMeasure_real_maxTreeDeg_ge_three_log :
    Tendsto
      (fun n : ℕ ↦
        (deakTreeMeasure (n + 2) (by omega)).real
          {T : LabeledTree (n + 2) | 3 * Real.logb 3 (n + 2 : ℝ) ≤ (maxTreeDeg T : ℝ)})
      atTop (𝓝 0) := by
  obtain ⟨N, _, hN⟩ := deakTreeMeasure_real_maxTreeDeg_ge_three_log_le
  have hlim :
      Tendsto (fun n : ℕ ↦ 10 * (Real.logb 3 (n + 2 : ℝ) / (n + 2 : ℝ) ^ (2 : ℝ)))
        atTop (𝓝 (10 * 0)) :=
    tendsto_const_nhds.mul (tendsto_logb_div_rpow (r := 2) (by norm_num))
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩) hlim
  simpa [Real.rpow_natCast, mul_div_assoc] using hN (n + 2) (by omega) (by omega)

/-- Tail-probability version of Remark 5: `Π_n(D > 3 log_3 n) → 0` as `n → ∞`. -/
theorem deakTreeMeasure_real_maxTreeDeg_gt_three_log :
    Tendsto
      (fun n : ℕ ↦
        (deakTreeMeasure (n + 2) (by omega)).real
          {T : LabeledTree (n + 2) | 3 * Real.logb 3 (n + 2 : ℝ) < (maxTreeDeg T : ℝ)})
      atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun _ ↦ measureReal_mono fun _ hT ↦ le_of_lt (Set.mem_ofPred_eq.mp hT))
    deakTreeMeasure_real_maxTreeDeg_ge_three_log

/-- Borel–Cantelli summability for Remark 5: `∑_n Π_n(D ≥ 3 log_3 n) < ∞`. -/
theorem summable_deakTreeMeasure_real_maxTreeDeg_ge_three_log :
    Summable fun n : ℕ ↦
      (deakTreeMeasure (n + 2) (by omega)).real
        {T : LabeledTree (n + 2) | 3 * Real.logb 3 (n + 2 : ℝ) ≤ (maxTreeDeg T : ℝ)} := by
  obtain ⟨N, _, hN⟩ := deakTreeMeasure_real_maxTreeDeg_ge_three_log_le
  have hlog_le : ∀ᶠ n : ℕ in atTop,
      Real.logb 3 (n + 2 : ℝ) ≤ (n + 2 : ℝ) ^ (1 / 2 : ℝ) :=
    ((tendsto_logb_div_rpow (r := 1 / 2) (by norm_num)).eventually
      (Iic_mem_nhds one_pos)).mono fun n hn ↦ (div_le_one (by positivity)).mp hn
  have hsum_base : Summable fun n : ℕ ↦ 10 * ((n + 2 : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    have hs : Summable fun n : ℕ ↦ ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
      Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
    have hs2 : Summable fun n : ℕ ↦ ((n + 2 : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
      simpa [Nat.cast_add, Nat.cast_ofNat] using (summable_nat_add_iff
        (f := fun n : ℕ ↦ ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) 2).mpr hs
    exact hs2.mul_left 10
  refine hsum_base.of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop N, hlog_le] with n hn hlog
  rw [Real.norm_of_nonneg measureReal_nonneg]
  have h1 := hN (n + 2) (by omega) (by omega)
  have hpos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
  have hrpow :
      ((n + 2 : ℝ) ^ (1 / 2 : ℝ)) / (n + 2 : ℝ) ^ 2 = ((n + 2 : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    rw [← Real.rpow_natCast (n + 2 : ℝ) 2, ← Real.rpow_sub hpos, ← Real.rpow_neg hpos.le]
    congr 1; norm_num
  calc (deakTreeMeasure (n + 2) (by omega)).real
        {T : LabeledTree (n + 2) | 3 * Real.logb 3 (n + 2 : ℝ) ≤ (maxTreeDeg T : ℝ)}
      ≤ 10 * Real.logb 3 (n + 2 : ℝ) / (n + 2 : ℝ) ^ 2 := by simpa using h1
    _ ≤ 10 * ((n + 2 : ℝ) ^ (1 / 2 : ℝ)) / (n + 2 : ℝ) ^ 2 := by gcongr
    _ = 10 * ((n + 2 : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by rw [mul_div_assoc, hrpow]

end UpperTails

/-! ### 2. Lower Tail Bounds via Generating Polynomial and Stirling Asymptotics -/

section LowerTails

/-- Generating-polynomial upper bound for `Π_n(D ≤ k)` evaluated at `x₀ = 1 / 3`:
`choose(3n - 3, n - 2) * Π_n(D ≤ k) ≤ 3^(n - 2) * (∑_{i=0}^{k-1} (i + 1) / 3^i)^n`. -/
theorem deakTreeMeasure_real_maxTreeDeg_le_sum_pow {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (Nat.choose (3 * n - 3) (n - 2) : ℝ) *
        (deakTreeMeasure n hn).real {T : LabeledTree n | maxTreeDeg T ≤ k} ≤
      (3 : ℝ) ^ (n - 2) *
        (∑ i ∈ Finset.range k, ((i + 1 : ℕ) : ℝ) / (3 : ℝ) ^ i) ^ n := by
  classical
  let F : Finset (LabeledTree n) := Finset.univ.filter fun T : LabeledTree n ↦ maxTreeDeg T ≤ k
  let D : Finset (Fin n → ℕ) :=
    (Finset.piAntidiag (Finset.univ : Finset (Fin n)) (n - 2)).filter fun f ↦ ∀ i, f i < k
  have hmaps : ∀ T ∈ F, (fun i ↦ treeDeg T i - 1) ∈ D := by
    intro T hT
    have hle := (Finset.mem_filter.mp hT).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr
      ⟨sum_treeDeg_sub_one hn T, fun i _ ↦ Finset.mem_univ i⟩, fun i ↦ ?_⟩
    have h1 := treeDeg_pos hn T i; have hik := (maxTreeDeg_le_iff T k).mp hle i
    dsimp only; omega
  have hweight_nat :
      ∑ T ∈ F, deakTreeWeight T = (n - 2)! * ∑ f ∈ D, ∏ i : Fin n, (f i + 1) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    have hfsum : ∑ i : Fin n, f i = n - 2 :=
      (Finset.mem_piAntidiag.mp (Finset.mem_filter.mp hf).1).1
    have hfk := (Finset.mem_filter.mp hf).2
    have hd : (fun i ↦ f i + 1) ∈ posCompositions n (2 * n - 2) := by
      rw [mem_posCompositions_iff (by omega)]
      refine ⟨fun i ↦ Nat.succ_pos _, ?_⟩
      rw [Finset.sum_add_distrib, hfsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]; omega
    have hfilt :
        F.filter (fun T : LabeledTree n ↦ (fun i ↦ treeDeg T i - 1) = f) =
          Finset.univ.filter (fun T : LabeledTree n ↦ ∀ i, treeDeg T i = f i + 1) := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, F, maxTreeDeg_le_iff, funext_iff]
      exact ⟨fun ⟨_, hdeg⟩ i ↦ by have := treeDeg_pos hn T i; have := hdeg i; omega,
        fun hdeg ↦ ⟨fun i ↦ by have := hfk i; rw [hdeg i]; omega,
          fun i ↦ by rw [hdeg i]; omega⟩⟩
    rw [hfilt, sum_deakTreeWeight_degSeq hn hd]
  have hreal_eq :
      (Nat.choose (3 * n - 3) (n - 2) : ℝ) *
          (deakTreeMeasure n hn).real {T : LabeledTree n | maxTreeDeg T ≤ k} =
        ∑ f ∈ D, ∏ i : Fin n, ((f i + 1 : ℕ) : ℝ) := by
    rw [deakTreeMeasure_real_apply]; simp only [Set.mem_ofPred_eq]
    change (Nat.choose (3 * n - 3) (n - 2) : ℝ) *
        ((∑ T ∈ F, (deakTreeWeight T : ℝ)) / (deakTreeConst n : ℝ)) = _
    rw [← Nat.cast_sum, hweight_nat, deakTreeConst_def]; push_cast
    have hfac : ((n - 2)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hch : (Nat.choose (3 * n - 3) (n - 2) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    field_simp
  rw [hreal_eq]
  have hterm_eq :
      ∀ f ∈ D, ∏ i : Fin n, ((f i + 1 : ℕ) : ℝ) =
        (3 : ℝ) ^ (n - 2) * ∏ i : Fin n, (((f i + 1 : ℕ) : ℝ) / (3 : ℝ) ^ (f i)) := by
    intro f hf
    have hfsum : ∑ i : Fin n, f i = n - 2 :=
      (Finset.mem_piAntidiag.mp (Finset.mem_filter.mp hf).1).1
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hfsum,
      mul_div_cancel₀ _ (by positivity)]
  rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]
  have hsub : D ⊆ Fintype.piFinset fun _ : Fin n ↦ Finset.range k := fun f hf ↦
    Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr ((Finset.mem_filter.mp hf).2 i)
  have hsum_le :
      ∑ f ∈ D, ∏ i : Fin n, (((f i + 1 : ℕ) : ℝ) / (3 : ℝ) ^ (f i)) ≤
        (∑ i ∈ Finset.range k, ((i + 1 : ℕ) : ℝ) / (3 : ℝ) ^ i) ^ n := by
    rw [Finset.sum_pow']
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun f _ _ ↦ Finset.prod_nonneg fun i _ ↦ by
      positivity
  exact mul_le_mul_of_nonneg_left hsum_le (by positivity)

/-- Exponential-binomial upper bound for `Π_n(D ≤ k)`:
`Π_n(D ≤ k) ≤ ((1 / 9) * (27 / 4)^n / choose(3n - 3, n - 2)) * exp(-n (2k + 3) / (3 * 3^k))`. -/
theorem deakTreeMeasure_real_maxTreeDeg_le_exp_bound {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (deakTreeMeasure n hn).real {T : LabeledTree n | maxTreeDeg T ≤ k} ≤
      ((1 / 9 : ℝ) * (27 / 4 : ℝ) ^ n / (Nat.choose (3 * n - 3) (n - 2) : ℝ)) *
        Real.exp (-(n : ℝ) * (2 * (k : ℝ) + 3) / (3 * (3 : ℝ) ^ k)) := by
  have hch_pos : (0 : ℝ) < (Nat.choose (3 * n - 3) (n - 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hpoly := deakTreeMeasure_real_maxTreeDeg_le_sum_pow hn k
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range k, ((i + 1 : ℕ) : ℝ) / (3 : ℝ) ^ i :=
    Finset.sum_nonneg fun i _ ↦ by positivity
  have hsum_eq :
      ∑ i ∈ Finset.range k, ((i + 1 : ℕ) : ℝ) / (3 : ℝ) ^ i =
        (9 / 4 : ℝ) * (1 - (2 * (k : ℝ) + 3) / (3 * (3 : ℝ) ^ k)) := by
    rw [sum_mul_inv_three_pow]
    have h3 : (3 : ℝ) ^ k ≠ 0 := by positivity
    field_simp; ring
  have hbase_nonneg : 0 ≤ 1 - (2 * (k : ℝ) + 3) / (3 * (3 : ℝ) ^ k) := by
    linarith [hsum_eq ▸ hsum_nonneg]
  have hpow_le :
      (1 - (2 * (k : ℝ) + 3) / (3 * (3 : ℝ) ^ k)) ^ n ≤
        Real.exp (-(n : ℝ) * (2 * (k : ℝ) + 3) / (3 * (3 : ℝ) ^ k)) := by
    have hexp_base :
        1 - (2 * (k : ℝ) + 3) / (3 * (3 : ℝ) ^ k) ≤
          Real.exp (-((2 * (k : ℝ) + 3) / (3 * (3 : ℝ) ^ k))) := by
      simpa [sub_eq_add_neg, add_comm] using
        Real.add_one_le_exp (-((2 * (k : ℝ) + 3) / (3 * (3 : ℝ) ^ k)))
    calc (1 - (2 * (k : ℝ) + 3) / (3 * (3 : ℝ) ^ k)) ^ n
        ≤ (Real.exp (-((2 * (k : ℝ) + 3) / (3 * (3 : ℝ) ^ k)))) ^ n :=
          pow_le_pow_left₀ hbase_nonneg hexp_base n
      _ = Real.exp (-(n : ℝ) * (2 * (k : ℝ) + 3) / (3 * (3 : ℝ) ^ k)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have hpref : (3 : ℝ) ^ (n - 2) * (9 / 4 : ℝ) ^ n = (1 / 9 : ℝ) * (27 / 4 : ℝ) ^ n := by
    have hpow : (3 : ℝ) ^ n = (3 : ℝ) ^ (n - 2) * 9 := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_add]; norm_num
    rw [div_pow, div_pow, show (3 : ℝ) ^ (n - 2) = (3 : ℝ) ^ n / 9 by linarith,
      show (9 : ℝ) ^ n = (3 : ℝ) ^ (2 * n) by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, ← pow_mul],
      show (27 : ℝ) ^ n = (3 : ℝ) ^ (3 * n) by rw [show (27 : ℝ) = 3 ^ 3 by norm_num, ← pow_mul],
      show 3 * n = n + 2 * n by omega, pow_add]
    ring
  rw [hsum_eq] at hpoly
  have hbound :
      (deakTreeMeasure n hn).real {T : LabeledTree n | maxTreeDeg T ≤ k} *
          (Nat.choose (3 * n - 3) (n - 2) : ℝ) ≤
        (1 / 9 : ℝ) * (27 / 4 : ℝ) ^ n *
          Real.exp (-(n : ℝ) * (2 * (k : ℝ) + 3) / (3 * (3 : ℝ) ^ k)) := by
    calc (deakTreeMeasure n hn).real {T : LabeledTree n | maxTreeDeg T ≤ k} *
          (Nat.choose (3 * n - 3) (n - 2) : ℝ)
        ≤ (3 : ℝ) ^ (n - 2) *
            ((9 / 4 : ℝ) * (1 - (2 * (k : ℝ) + 3) / (3 * (3 : ℝ) ^ k))) ^ n := by
            linarith [hpoly]
      _ = ((1 / 9 : ℝ) * (27 / 4 : ℝ) ^ n) *
            (1 - (2 * (k : ℝ) + 3) / (3 * (3 : ℝ) ^ k)) ^ n := by
            rw [mul_pow, ← mul_assoc, hpref]
      _ ≤ (1 / 9 : ℝ) * (27 / 4 : ℝ) ^ n *
            Real.exp (-(n : ℝ) * (2 * (k : ℝ) + 3) / (3 * (3 : ℝ) ^ k)) := by gcongr
  have hdiv := (le_div_iff₀ hch_pos).mpr hbound
  convert hdiv using 1; ring

private lemma deakTreeMeasure_real_maxTreeDeg_le_const_sqrt_exp_sharp :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 2 ≤ n) (k : ℕ),
      (deakTreeMeasure n hn).real {T : LabeledTree n | maxTreeDeg T ≤ k} ≤
        C * Real.sqrt n * Real.exp (-(n : ℝ) * (2 * (k : ℝ) + 3) / (3 * (3 : ℝ) ^ k)) := by
  obtain ⟨C, hCpos, hC⟩ := exists_const_mul_sqrt_ge_pow_div_choose
  refine ⟨C, hCpos, fun n hn k ↦ (deakTreeMeasure_real_maxTreeDeg_le_exp_bound hn k).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (hC n hn) (Real.exp_pos _).le

/-- Uniform repaired lower-tail bound: there exists `C > 0` such that for all `n ≥ 2` and all
`k : ℕ`, `Π_n(D ≤ k) < C √n exp(-n (4 / 9) (k + 1) / 3^k)`. -/
theorem deakTreeMeasure_real_maxTreeDeg_le_const_sqrt_exp :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 2 ≤ n) (k : ℕ),
      (deakTreeMeasure n hn).real {T : LabeledTree n | maxTreeDeg T ≤ k} <
        C * Real.sqrt n * Real.exp (-(n : ℝ) * (4 / 9) * ((k : ℝ) + 1) / (3 : ℝ) ^ k) := by
  obtain ⟨C, hCpos, hC⟩ := deakTreeMeasure_real_maxTreeDeg_le_const_sqrt_exp_sharp
  refine ⟨C, hCpos, fun n hn k ↦ ?_⟩
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  have hexp_lt :
      -(n : ℝ) * (2 * (k : ℝ) + 3) / (3 * (3 : ℝ) ^ k) <
        -(n : ℝ) * (4 / 9) * ((k : ℝ) + 1) / (3 : ℝ) ^ k := by
    rw [div_lt_div_iff₀ (by positivity) h3pos]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
    nlinarith [mul_pos hnpos h3pos]
  exact lt_of_le_of_lt (hC n hn k) (by gcongr)

/-- Eventual repaired lower-tail bound with the exact `1 / 9` constant: there exists `n₀` such
that for all `n ≥ n₀` (`2 ≤ n`) and all `k : ℕ`,
`Π_n(D ≤ k) < (1 / 9) √n exp(-n (4 / 9) (k + 1) / 3^k)`. -/
theorem deakTreeMeasure_real_maxTreeDeg_le_eventually :
    ∃ n₀ : ℕ, ∀ (n : ℕ) (hn : 2 ≤ n), n₀ ≤ n → ∀ k : ℕ,
      (deakTreeMeasure n hn).real {T : LabeledTree n | maxTreeDeg T ≤ k} <
        (1 / 9 : ℝ) * Real.sqrt n *
          Real.exp (-(n : ℝ) * (4 / 9) * ((k : ℝ) + 1) / (3 : ℝ) ^ k) := by
  obtain ⟨C, hCpos, hC⟩ := deakTreeMeasure_real_maxTreeDeg_le_const_sqrt_exp_sharp
  obtain ⟨m, hm⟩ := exists_nat_gt ((729 * C ^ 2) ^ 2)
  refine ⟨max m 82, fun n hn hn0 k ↦ ?_⟩
  have hsqrt9 : 9 < Real.sqrt n := by
    rw [Real.lt_sqrt (by norm_num)]
    exact_mod_cast (by omega : 81 < n)
  have hsqrt_big : 729 * C ^ 2 < Real.sqrt n := by
    rw [Real.lt_sqrt (by positivity)]
    exact lt_of_lt_of_le hm (by exact_mod_cast le_trans (le_max_left _ _) hn0)
  have hsqrt_ne : Real.sqrt n ≠ 0 := by linarith
  have hsq_pos : 0 < Real.sqrt n / 9 := by linarith
  set x : ℝ := (n : ℝ) * (4 / 9) * ((k : ℝ) + 1) / (3 : ℝ) ^ k
  rw [← show -x = -(n : ℝ) * (4 / 9) * ((k : ℝ) + 1) / (3 : ℝ) ^ k by dsimp only [x]; ring]
  by_cases hlog : x < Real.log (Real.sqrt n / 9)
  · have hinv := (inv_lt_inv₀ hsq_pos (Real.exp_pos x)).mpr
      ((Real.lt_log_iff_exp_lt hsq_pos).mp hlog)
    have hrhs : 1 < (1 / 9 : ℝ) * Real.sqrt n * Real.exp (-x) := by
      rw [Real.exp_neg]
      calc (1 : ℝ) = (Real.sqrt n / 9) * (Real.sqrt n / 9)⁻¹ := by field_simp
        _ < (Real.sqrt n / 9) * (Real.exp x)⁻¹ := mul_lt_mul_of_pos_left hinv hsq_pos
        _ = (1 / 9 : ℝ) * Real.sqrt n * (Real.exp x)⁻¹ := by ring
    exact lt_of_le_of_lt measureReal_le_one hrhs
  · have hexp_ge : Real.sqrt n / 9 ≤ Real.exp x :=
      (Real.log_le_iff_le_exp hsq_pos).mp (le_of_not_gt hlog)
    have hexp_half_sq : (Real.exp (-x / 2)) ^ 2 ≤ 9 / Real.sqrt n := by
      rw [pow_two, ← Real.exp_add, show -x / 2 + -x / 2 = -x by ring, Real.exp_neg,
        inv_le_iff_one_le_mul₀ (Real.exp_pos x),
        show (1 : ℝ) = (9 / Real.sqrt n) * (Real.sqrt n / 9) by field_simp]
      exact mul_le_mul_of_nonneg_left hexp_ge (by positivity)
    have hCexp : C * Real.exp (-x / 2) < 1 / 9 := by
      have hsq_lt : (9 * C * Real.exp (-x / 2)) ^ 2 < 1 := by
        calc (9 * C * Real.exp (-x / 2)) ^ 2 = 81 * C ^ 2 * (Real.exp (-x / 2)) ^ 2 := by ring
          _ ≤ 81 * C ^ 2 * (9 / Real.sqrt n) := by gcongr
          _ = 729 * C ^ 2 / Real.sqrt n := by ring
          _ < 1 := (div_lt_one (by linarith)).mpr hsqrt_big
      nlinarith [mul_nonneg hCpos.le (Real.exp_pos (-x / 2)).le]
    have h32 : -(n : ℝ) * (2 * (k : ℝ) + 3) / (3 * (3 : ℝ) ^ k) ≤ -(3 / 2 : ℝ) * x := by
      dsimp only [x]; have h3pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
      rw [show -(3 / 2 : ℝ) * ((n : ℝ) * (4 / 9) * ((k : ℝ) + 1) / (3 : ℝ) ^ k) =
        -(n : ℝ) * (2 * (k : ℝ) + 2) / (3 * (3 : ℝ) ^ k) by field_simp; ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
    have hexp_le : Real.exp (-(n : ℝ) * (2 * (k : ℝ) + 3) / (3 * (3 : ℝ) ^ k)) ≤
        Real.exp (-x / 2) * Real.exp (-x) :=
      (Real.exp_le_exp.mpr h32).trans_eq (by rw [← Real.exp_add]; congr 1; ring)
    calc (deakTreeMeasure n hn).real {T : LabeledTree n | maxTreeDeg T ≤ k}
        ≤ C * Real.sqrt n * Real.exp (-(n : ℝ) * (2 * (k : ℝ) + 3) / (3 * (3 : ℝ) ^ k)) :=
          hC n hn k
      _ ≤ (C * Real.exp (-x / 2)) * (Real.sqrt n * Real.exp (-x)) := by
          calc C * Real.sqrt n * Real.exp (-(n : ℝ) * (2 * (k : ℝ) + 3) / (3 * (3 : ℝ) ^ k))
              ≤ C * Real.sqrt n * (Real.exp (-x / 2) * Real.exp (-x)) := by gcongr
            _ = (C * Real.exp (-x / 2)) * (Real.sqrt n * Real.exp (-x)) := by ring
      _ < (1 / 9 : ℝ) * Real.sqrt n * Real.exp (-x) := by
          simpa [mul_assoc] using
            mul_lt_mul_of_pos_right hCexp (mul_pos (by linarith) (Real.exp_pos (-x)))

/-- Concrete counterexample at `n = 2, k = 1` to the unquantified small-`n` inequality
`Π_n(D ≤ k) < (1 / 9) √n exp(-n (4 / 9) (k + 1) / 3^k)`: for `n = 2`, every tree has maximum
degree `1`, so `Π_2(D ≤ 1) = 1`, whereas the right-hand side is strictly less than `1`. -/
theorem lemma_maximum_felso_becsles_counterexample :
    (deakTreeMeasure 2 (by decide)).real {T : LabeledTree 2 | maxTreeDeg T ≤ 1} = 1 ∧
      (1 / 9 : ℝ) * Real.sqrt 2 *
          Real.exp (-(2 : ℝ) * (4 / 9) * ((1 : ℝ) + 1) / (3 : ℝ) ^ 1) < 1 ∧
      ¬ ((deakTreeMeasure 2 (by decide)).real {T : LabeledTree 2 | maxTreeDeg T ≤ 1} <
          (1 / 9 : ℝ) * Real.sqrt 2 *
            Real.exp (-(2 : ℝ) * (4 / 9) * ((1 : ℝ) + 1) / (3 : ℝ) ^ 1)) := by
  have hprob : (deakTreeMeasure 2 (by decide)).real {T : LabeledTree 2 | maxTreeDeg T ≤ 1} = 1 := by
    rw [show {T : LabeledTree 2 | maxTreeDeg T ≤ 1} = Set.univ from Set.eq_univ_iff_forall.mpr
      fun T ↦ maxTreeDeg_le_sub_one (by decide) T, probReal_univ]
  have hrhs :
      (1 / 9 : ℝ) * Real.sqrt 2 *
          Real.exp (-(2 : ℝ) * (4 / 9) * ((1 : ℝ) + 1) / (3 : ℝ) ^ 1) < 1 := by
    have hsqrt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hexp : Real.exp (-(2 : ℝ) * (4 / 9) * ((1 : ℝ) + 1) / (3 : ℝ) ^ 1) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by norm_num)
    calc (1 / 9 : ℝ) * Real.sqrt 2 *
          Real.exp (-(2 : ℝ) * (4 / 9) * ((1 : ℝ) + 1) / (3 : ℝ) ^ 1)
        ≤ (1 / 9 : ℝ) * Real.sqrt 2 * 1 := by gcongr
      _ < (1 / 9 : ℝ) * 2 * 1 := by gcongr
      _ < 1 := by norm_num
  exact ⟨hprob, hrhs, by linarith⟩

end LowerTails

/-! ### 3. Asymptotic Expectation of the Maximum Degree (Theorem 2) -/

section ExpectationAsymptotic

/-- Split upper bound for the expected maximum degree: for any `n ≥ 2` and thresholds `k₁, k₂`,
`E[D(X_n)] ≤ k₁ Π_n(D ≤ k₁) + k₂ Π_n(D > k₁) + (n - 1) Π_n(D > k₂)`. -/
theorem expect_maxTreeDeg_le_split {n : ℕ} (hn : 2 ≤ n) (k₁ k₂ : ℕ) :
    ∫ T, (maxTreeDeg T : ℝ) ∂(deakTreeMeasure n hn) ≤
      (k₁ : ℝ) * (deakTreeMeasure n hn).real {T : LabeledTree n | maxTreeDeg T ≤ k₁} +
        (k₂ : ℝ) * (deakTreeMeasure n hn).real {T : LabeledTree n | k₁ < maxTreeDeg T} +
        ((n - 1 : ℕ) : ℝ) *
          (deakTreeMeasure n hn).real {T : LabeledTree n | k₂ < maxTreeDeg T} := by
  let μ := deakTreeMeasure n hn
  let A : Set (LabeledTree n) := {T | maxTreeDeg T ≤ k₁}
  let B : Set (LabeledTree n) := {T | k₁ < maxTreeDeg T}
  let C : Set (LabeledTree n) := {T | k₂ < maxTreeDeg T}
  let f : LabeledTree n → ℝ := fun T ↦
    A.indicator (fun _ ↦ (k₁ : ℝ)) T + B.indicator (fun _ ↦ (k₂ : ℝ)) T +
      C.indicator (fun _ ↦ ((n - 1 : ℕ) : ℝ)) T
  have hpt : ∀ T : LabeledTree n, (maxTreeDeg T : ℝ) ≤ f T := by
    intro T
    have hind0 : ∀ (S : Set (LabeledTree n)) (c : ℕ),
        0 ≤ S.indicator (fun _ ↦ (c : ℝ)) T :=
      fun S c ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) T
    have hA := hind0 A k₁; have hB := hind0 B k₂; have hC := hind0 C (n - 1)
    dsimp only [f]
    by_cases h1 : maxTreeDeg T ≤ k₁
    · rw [Set.indicator_of_mem h1]; linarith [(Nat.cast_le.mpr h1 : (maxTreeDeg T : ℝ) ≤ k₁)]
    · by_cases h2 : maxTreeDeg T ≤ k₂
      · have hTB : T ∈ B := Nat.lt_of_not_le h1; rw [Set.indicator_of_mem hTB]
        linarith [(Nat.cast_le.mpr h2 : (maxTreeDeg T : ℝ) ≤ k₂)]
      · have hTC : T ∈ C := Nat.lt_of_not_le h2; rw [Set.indicator_of_mem hTC]
        linarith [(Nat.cast_le.mpr (maxTreeDeg_le_sub_one hn T) :
          (maxTreeDeg T : ℝ) ≤ ((n - 1 : ℕ) : ℝ))]
  have hind : ∀ (S : Set (LabeledTree n)) (c : ℝ),
      ∫ T, S.indicator (fun _ ↦ c) T ∂μ = c * μ.real S := fun S c ↦ by
    rw [integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul, mul_comm]
  have hint_add :
      ∫ T, f T ∂μ =
        (k₁ : ℝ) * μ.real A + (k₂ : ℝ) * μ.real B + ((n - 1 : ℕ) : ℝ) * μ.real C := by
    dsimp only [f]
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite, hind A, hind B, hind C]
  exact (integral_mono Integrable.of_finite Integrable.of_finite hpt).trans_eq hint_add

/-- Markov-type lower bound for the expected maximum degree: for any `n ≥ 2` and `k : ℕ`,
`k * (1 - Π_n(D ≤ k)) ≤ E[D(X_n)]`. -/
theorem expect_maxTreeDeg_ge_mul_prob {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (k : ℝ) * (1 - (deakTreeMeasure n hn).real {T : LabeledTree n | maxTreeDeg T ≤ k}) ≤
      ∫ T, (maxTreeDeg T : ℝ) ∂(deakTreeMeasure n hn) := by
  let μ := deakTreeMeasure n hn
  let S : Set (LabeledTree n) := {T | k < maxTreeDeg T}
  have hpt : ∀ T : LabeledTree n, S.indicator (fun _ ↦ (k : ℝ)) T ≤ (maxTreeDeg T : ℝ) := by
    intro T; by_cases hT : T ∈ S
    · rw [Set.indicator_of_mem hT]; exact Nat.cast_le.mpr (Nat.le_of_lt hT)
    · rw [Set.indicator_of_notMem hT]; positivity
  have hint : ∫ T, S.indicator (fun _ ↦ (k : ℝ)) T ∂μ ≤ ∫ T, (maxTreeDeg T : ℝ) ∂μ :=
    integral_mono Integrable.of_finite Integrable.of_finite hpt
  rw [integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul,
    mul_comm] at hint
  have hcompl : S = ({T : LabeledTree n | maxTreeDeg T ≤ k})ᶜ := by ext T; simp [S, not_le]
  rwa [hcompl, measureReal_compl MeasurableSet.of_discrete, probReal_univ] at hint

private lemma tendsto_sqrt_mul_exp_neg_rpow {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ Real.sqrt (n + 2 : ℝ) * Real.exp (-c * (n + 2 : ℝ) ^ δ))
      atTop (𝓝 0) := by
  have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / (2 * δ)) c hc
  have hpow : Tendsto (fun n : ℕ ↦ (n + 2 : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine (hlim.comp hpow).congr fun n ↦ ?_
  simp only [Function.comp_apply]
  have hpos : (0 : ℝ) ≤ (n + 2 : ℝ) := by positivity
  rw [← Real.rpow_mul hpos, show δ * (1 / (2 * δ)) = 1 / 2 by field_simp, Real.sqrt_eq_rpow]

private lemma tendsto_expect_maxTreeDeg_div_logb_upper {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      (∫ T, (maxTreeDeg T : ℝ) ∂(deakTreeMeasure (m + 2) (by omega))) /
          Real.logb 3 (m + 2 : ℝ) ≤
        1 + 2 * ε := by
  obtain ⟨n₁, hn₁⟩ := deakTreeMeasure_real_maxTreeDeg_gt_lt (δ := 1) one_pos
  obtain ⟨N₃, _, hN₃⟩ := deakTreeMeasure_real_maxTreeDeg_ge_three_log_le
  have hupper_err :
      Tendsto
        (fun m : ℕ ↦
          24 * (1 + ε) * (Real.logb 3 (m + 2 : ℝ) / (m + 2 : ℝ) ^ ε) + 10 / (m + 2 : ℝ))
        atTop (𝓝 0) := by
    have h1 :
        Tendsto (fun m : ℕ ↦ 24 * (1 + ε) * (Real.logb 3 (m + 2 : ℝ) / (m + 2 : ℝ) ^ ε))
          atTop (𝓝 (24 * (1 + ε) * 0)) := tendsto_const_nhds.mul (tendsto_logb_div_rpow hε)
    rw [mul_zero] at h1
    have h2 : Tendsto (fun m : ℕ ↦ (10 : ℝ) / (m + 2 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using h1.add h2
  filter_upwards [eventually_ge_atTop (max (max n₁ N₃) 9),
    hupper_err.eventually (Iic_mem_nhds hε)] with m hm hup
  set n : ℕ := m + 2
  have hn : 2 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnR : (n : ℝ) = (m + 2 : ℝ) := by dsimp only [n]; push_cast; ring
  set L : ℝ := Real.logb 3 (n : ℝ)
  have hL2 : 2 ≤ L := two_le_logb_three (by omega)
  have hLpos : 0 < L := by linarith
  set k₁ : ℕ := ⌊(1 + ε) * L⌋₊
  set k₂ : ℕ := ⌈3 * L⌉₊ - 1
  have hk₁_ge : 1 ≤ k₁ := by
    have h2 : (2 : ℝ) ≤ (1 + ε) * L := by nlinarith
    have : 2 ≤ k₁ := Nat.le_floor h2
    omega
  have hk₁_le : (k₁ : ℝ) ≤ (1 + ε) * L := Nat.floor_le (by positivity)
  have hk₂_le : (k₂ : ℝ) ≤ 3 * L := by
    have hc6 : 6 ≤ ⌈3 * L⌉₊ := by exact_mod_cast ((by linarith : (6 : ℝ) ≤ 3 * L).trans
      (Nat.le_ceil (3 * L)))
    exact (Nat.lt_ceil.mp (by dsimp only [k₂]; omega)).le
  have h3k₁ : (n : ℝ) ^ (1 + ε) / 3 ≤ (3 : ℝ) ^ k₁ := by
    have hrpow : (n : ℝ) ^ (1 + ε) = (3 : ℝ) ^ ((1 + ε) * L) := by
      rw [mul_comm (1 + ε) L, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
        Real.rpow_logb (by norm_num) (by norm_num) hnpos]
    have hle : (n : ℝ) ^ (1 + ε) ≤ (3 : ℝ) ^ (k₁ + 1) := by
      rw [hrpow, ← Real.rpow_natCast (3 : ℝ) (k₁ + 1)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by push_cast; exact (Nat.lt_floor_add_one ((1 + ε) * L)).le)
    rw [pow_succ] at hle; linarith
  have hP1 :
      (deakTreeMeasure n hn).real {T : LabeledTree n | k₁ < maxTreeDeg T} ≤
        8 * (1 + ε) * L / (n : ℝ) ^ ε := by
    have hk₁_div : (k₁ : ℝ) / (3 : ℝ) ^ k₁ ≤ (1 + ε) * L / ((n : ℝ) ^ (1 + ε) / 3) :=
      div_le_div₀ (by positivity) hk₁_le (by positivity) h3k₁
    have hne1 : (n : ℝ) ≠ 0 := hnpos.ne'
    have hne2 : (n : ℝ) ^ ε ≠ 0 := by positivity
    calc (deakTreeMeasure n hn).real {T : LabeledTree n | k₁ < maxTreeDeg T}
        ≤ (1 + 1) * (4 / 3 : ℝ) * ((k₁ : ℝ) / (3 : ℝ) ^ k₁) * (n : ℝ) :=
          (hn₁ n (by omega) hn k₁ hk₁_ge).le
      _ ≤ (1 + 1) * (4 / 3 : ℝ) * ((1 + ε) * L / ((n : ℝ) ^ (1 + ε) / 3)) * (n : ℝ) := by gcongr
      _ = 8 * (1 + ε) * L * ((n : ℝ) / ((n : ℝ) * (n : ℝ) ^ ε)) := by
          rw [Real.rpow_add hnpos, Real.rpow_one]; ring
      _ = 8 * (1 + ε) * L / (n : ℝ) ^ ε := by field_simp
  have hP2 :
      (deakTreeMeasure n hn).real {T : LabeledTree n | k₂ < maxTreeDeg T} ≤
        10 * L / (n : ℝ) ^ 2 := by
    have hc_pos : 1 ≤ ⌈3 * L⌉₊ :=
      by exact_mod_cast ((by linarith : (1 : ℝ) ≤ 3 * L).trans (Nat.le_ceil (3 * L)))
    refine (measureReal_mono fun T hT ↦ ?_).trans (hN₃ n hn (by omega))
    simp only [Set.mem_ofPred_eq] at hT ⊢
    have hge : ((k₂ + 1 : ℕ) : ℝ) ≤ (maxTreeDeg T : ℝ) := Nat.cast_le.mpr hT
    rw [show k₂ + 1 = ⌈3 * L⌉₊ by dsimp only [k₂]; omega] at hge
    exact (Nat.le_ceil (3 * L)).trans hge
  have hE_upper :
      (∫ T, (maxTreeDeg T : ℝ) ∂(deakTreeMeasure n hn)) ≤
        (1 + ε) * L + 24 * (1 + ε) * L ^ 2 / (n : ℝ) ^ ε + 10 * L / (n : ℝ) := by
    have hsplit := expect_maxTreeDeg_le_split hn k₁ k₂
    have hprob1 : (deakTreeMeasure n hn).real {T : LabeledTree n | maxTreeDeg T ≤ k₁} ≤ 1 :=
      measureReal_le_one
    have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hne : (n : ℝ) ≠ 0 := hnpos.ne'
    have hA : (k₁ : ℝ) * (deakTreeMeasure n hn).real {T | maxTreeDeg T ≤ k₁} ≤ (k₁ : ℝ) := by
      simpa using mul_le_mul_of_nonneg_left hprob1 (Nat.cast_nonneg k₁)
    have hB : (k₂ : ℝ) * (deakTreeMeasure n hn).real {T | k₁ < maxTreeDeg T} ≤
        (k₂ : ℝ) * (8 * (1 + ε) * L / (n : ℝ) ^ ε) := by gcongr
    have hC' : ((n - 1 : ℕ) : ℝ) * (deakTreeMeasure n hn).real {T | k₂ < maxTreeDeg T} ≤
        (n : ℝ) * (10 * L / (n : ℝ) ^ 2) := mul_le_mul hn1_le hP2 measureReal_nonneg hnpos.le
    calc ∫ T, (maxTreeDeg T : ℝ) ∂(deakTreeMeasure n hn)
        ≤ (k₁ : ℝ) + (k₂ : ℝ) * (8 * (1 + ε) * L / (n : ℝ) ^ ε) +
            (n : ℝ) * (10 * L / (n : ℝ) ^ 2) := by linarith
      _ ≤ (1 + ε) * L + (3 * L) * (8 * (1 + ε) * L / (n : ℝ) ^ ε) +
            (n : ℝ) * (10 * L / (n : ℝ) ^ 2) := by gcongr
      _ = (1 + ε) * L + 24 * (1 + ε) * L ^ 2 / (n : ℝ) ^ ε + 10 * L / (n : ℝ) := by
            field_simp; ring
  have hL_ne : L ≠ 0 := hLpos.ne'
  have hne : (n : ℝ) ≠ 0 := hnpos.ne'
  have hne2 : (n : ℝ) ^ ε ≠ 0 := by positivity
  have hcalc :
      ((1 + ε) * L + 24 * (1 + ε) * L ^ 2 / (n : ℝ) ^ ε + 10 * L / (n : ℝ)) / L =
        (1 + ε) + (24 * (1 + ε) * (L / (n : ℝ) ^ ε) + 10 / (n : ℝ)) := by field_simp; ring
  have h1 := (div_le_div_of_nonneg_right hE_upper hLpos.le).trans_eq hcalc
  have hup' : 24 * (1 + ε) * (L / (n : ℝ) ^ ε) + 10 / (n : ℝ) ≤ ε := by simpa [L, hnR] using hup
  simpa [L, hnR] using h1.trans (by linarith)

private lemma tendsto_expect_maxTreeDeg_div_logb_lower {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    ∀ᶠ m : ℕ in atTop,
      1 - 2 * ε ≤
        (∫ T, (maxTreeDeg T : ℝ) ∂(deakTreeMeasure (m + 2) (by omega))) /
          Real.logb 3 (m + 2 : ℝ) := by
  obtain ⟨C, hCpos, hC⟩ := deakTreeMeasure_real_maxTreeDeg_le_const_sqrt_exp
  have hlog_inv : Tendsto (fun m : ℕ ↦ (Real.logb 3 (m + 2 : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((Real.tendsto_log_atTop.atTop_div_const
      (Real.log_pos (by norm_num : (1 : ℝ) < 3))).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hlower_exp :
      Tendsto
        (fun m : ℕ ↦ C * Real.sqrt (m + 2 : ℝ) * Real.exp (-(4 / 9 : ℝ) * (m + 2 : ℝ) ^ ε))
        atTop (𝓝 0) := by
    simpa [mul_assoc] using (tendsto_const_nhds (x := C)).mul
      (tendsto_sqrt_mul_exp_neg_rpow (c := 4 / 9) (by norm_num) hε)
  filter_upwards [eventually_ge_atTop 9, hlog_inv.eventually (Iic_mem_nhds (half_pos hε)),
    hlower_exp.eventually (Iic_mem_nhds (half_pos hε))] with m hm hlo1 hlo2
  set n : ℕ := m + 2
  have hn : 2 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnR : (n : ℝ) = (m + 2 : ℝ) := by dsimp only [n]; push_cast; ring
  set L : ℝ := Real.logb 3 (n : ℝ)
  have hLpos : 0 < L := by linarith [two_le_logb_three (by omega : 9 ≤ n)]
  set k₀ : ℕ := ⌊(1 - ε) * L⌋₊
  have hk₀_ge : 1 - ε - L⁻¹ ≤ (k₀ : ℝ) / L := by
    rw [le_div_iff₀ hLpos]
    have hmul : (1 - ε - L⁻¹) * L = (1 - ε) * L - 1 := by field_simp [hLpos.ne']
    linarith [Nat.sub_one_lt_floor ((1 - ε) * L)]
  have h3k₀ : (3 : ℝ) ^ k₀ ≤ (n : ℝ) ^ (1 - ε) := by
    have hrpow : (n : ℝ) ^ (1 - ε) = (3 : ℝ) ^ ((1 - ε) * L) := by
      rw [mul_comm (1 - ε) L, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
        Real.rpow_logb (by norm_num) (by norm_num) hnpos]
    rw [hrpow, ← Real.rpow_natCast (3 : ℝ) k₀]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by nlinarith))
  have hPk₀ : (deakTreeMeasure n hn).real {T : LabeledTree n | maxTreeDeg T ≤ k₀} ≤ ε / 2 := by
    have hdiv_ge : (n : ℝ) ^ ε ≤ (n : ℝ) * ((k₀ : ℝ) + 1) / (3 : ℝ) ^ k₀ := by
      have hsub := (Real.rpow_sub hnpos 1 (1 - ε)).symm
      rw [Real.rpow_one, show (1 : ℝ) - (1 - ε) = ε by ring] at hsub
      have h2 := div_le_div_of_nonneg_left hnpos.le (by positivity : (0 : ℝ) < (3 : ℝ) ^ k₀) h3k₀
      have hk1 : (1 : ℝ) ≤ (k₀ : ℝ) + 1 := by linarith [(Nat.cast_nonneg k₀ : 0 ≤ (k₀ : ℝ))]
      have h3 := div_le_div_of_nonneg_right (le_mul_of_one_le_right hnpos.le hk1)
        (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ k₀)
      exact hsub.symm.trans_le (h2.trans h3)
    have hmul := mul_le_mul_of_nonneg_left hdiv_ge (by norm_num : (0 : ℝ) ≤ 4 / 9)
    have hexp_le :
        -(n : ℝ) * (4 / 9) * ((k₀ : ℝ) + 1) / (3 : ℝ) ^ k₀ ≤ -(4 / 9 : ℝ) * (n : ℝ) ^ ε := by
      linarith [show -(n : ℝ) * (4 / 9) * ((k₀ : ℝ) + 1) / (3 : ℝ) ^ k₀ =
        -(4 / 9 * ((n : ℝ) * ((k₀ : ℝ) + 1) / (3 : ℝ) ^ k₀)) by ring]
    exact (hC n hn k₀).le.trans ((by gcongr :
      C * Real.sqrt n * Real.exp (-(n : ℝ) * (4 / 9) * ((k₀ : ℝ) + 1) / (3 : ℝ) ^ k₀) ≤
        C * Real.sqrt n * Real.exp (-(4 / 9 : ℝ) * (n : ℝ) ^ ε)).trans
      (by simpa [hnR] using hlo2))
  have hk₀_div_ge : 1 - 3 / 2 * ε ≤ (k₀ : ℝ) / L := by
    have hlo1' : L⁻¹ ≤ ε / 2 := by simpa [L, hnR] using hlo1
    linarith
  have hprod_ge := mul_le_mul hk₀_div_ge
    (by linarith : 1 - ε / 2 ≤ 1 - (deakTreeMeasure n hn).real {T | maxTreeDeg T ≤ k₀})
    (by linarith) (by positivity)
  have hdiv_E :
      ((k₀ : ℝ) / L) * (1 - (deakTreeMeasure n hn).real {T | maxTreeDeg T ≤ k₀}) ≤
        (∫ T, (maxTreeDeg T : ℝ) ∂(deakTreeMeasure n hn)) / L := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (expect_maxTreeDeg_ge_mul_prob hn k₀) hLpos.le
  simpa [L, hnR] using (by nlinarith : 1 - 2 * ε ≤ (1 - 3 / 2 * ε) * (1 - ε / 2)).trans
    (hprod_ge.trans hdiv_E)

/-- Limit of the normalized expected maximum degree: `E[D(X_n)] / log_3 n → 1` as `n → ∞`. -/
theorem tendsto_expect_maxTreeDeg_div_logb :
    Tendsto
      (fun n : ℕ ↦
        (∫ T, (maxTreeDeg T : ℝ) ∂(deakTreeMeasure (n + 2) (by omega))) /
          Real.logb 3 (n + 2 : ℝ))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min (ε / 3) (1 / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_expect_maxTreeDeg_div_logb_lower hδ (min_le_right _ _)).and
      (tendsto_expect_maxTreeDeg_div_logb_upper hδ))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hlo, hup⟩ := hN n hn
  rw [Real.dist_eq, abs_lt]
  have hδ3 : δ ≤ ε / 3 := min_le_left _ _
  exact ⟨by linarith, by linarith⟩

/-- Asymptotic expectation bounds for the maximum degree: for every `ε > 0`, eventually for
`n ≥ 2`, `(1 - ε) log_3 n ≤ E[D(X_n)] ≤ (1 + ε) log_3 n`. -/
theorem expect_maxTreeDeg_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ (n : ℕ) (hn : 2 ≤ n), N ≤ n →
      (1 - ε) * Real.logb 3 (n : ℝ) ≤
          ∫ T, (maxTreeDeg T : ℝ) ∂(deakTreeMeasure n hn) ∧
        ∫ T, (maxTreeDeg T : ℝ) ∂(deakTreeMeasure n hn) ≤
          (1 + ε) * Real.logb 3 (n : ℝ) := by
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp tendsto_expect_maxTreeDeg_div_logb ε hε
  refine ⟨M + 2, by omega, fun n hn hMn ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hdist := hM m (by omega)
  rw [Real.dist_eq, abs_lt] at hdist
  have hLpos : 0 < Real.logb 3 ((m + 2 : ℕ) : ℝ) := by
    apply Real.logb_pos (by norm_num)
    have : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast hn
    linarith
  have hcast : ((m + 2 : ℕ) : ℝ) = (m + 2 : ℝ) := by push_cast; ring
  rw [← hcast] at hdist
  exact ⟨(le_div_iff₀ hLpos).mp (by linarith [hdist.1]),
    (div_le_iff₀ hLpos).mp (by linarith [hdist.2])⟩

end ExpectationAsymptotic

end Papers.arxiv_1401_2521
