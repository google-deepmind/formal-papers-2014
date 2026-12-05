module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Baker, Karma Dajani, Kan Jiang, "On
   univoque points for self-similar sets", arXiv:1406.3263 (v2), https://arxiv.org/abs/1406.3263.
   Original paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1406_3263.DimensionAlgorithm
public import Papers.arxiv_1406_3263.BetaSubshift

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.IntermediateValue

/-!
# Worked Numerical Example ($\beta^* \approx 1.8485$) and Higher-Dimensional Extension

This module formalizes Section 6 (`Example`, lines 562–606) and Section 7 / Remark 3.4
(`Final remark` / `\label{Highdimension}`, lines 316–318 and 607–609) of `arXiv:1406.3263v2`
completely and unconditionally under standard Lean axioms:
1. **Worked example base $\beta^*$ (`Example`, lines 564–571)**: `exampleStarSeq`
   ($111(00001)^\infty$), `exampleStarPoly` ($X^7 - X^6 - X^5 - X^4 - X^2 + X + 1$),
   `existsUnique_exampleBetaStar`, `exampleBetaStar`, `exampleBetaStar_bounds_fine`
   ($(1848 / 1000, 1849 / 1000)$), and `exampleBetaStar_bounds` ($(184 / 100, 185 / 100)$).
2. **Lexicographic SFT and 26-vertex graph (`Example`, lines 572–603)**:
   `alphaSeq_exampleBetaStar`, `hasInfiniteGreedyOne_exampleBetaStar`,
   `lexLt_alphaSeq_shift_three_epsSeq_exampleBetaStar`, `exampleForbidden7`,
   `betaCoreUniqueCodingSet_exampleBetaStar_eq` ($p = 7$),
   `sftEssentialVertices_exampleForbidden7_eq`, and `card_sftVertex_exampleForbidden7` ($= 26$).
3. **Perron root and Hausdorff dimension (`Example`, lines 604–606)**:
   `perronRoot_exampleForbidden7_bounds` ($55 / 34 \le \lambda < 162 / 100$),
   `dimH_betaCoreUnivoqueSet_exampleBetaStar`, `dimH_betaUnivoqueSet_exampleBetaStar`, and
   `dimH_exampleBetaStar_bounds` ($78 / 100 < \log \lambda / \log \beta^* < 80 / 100$).
4. **Higher-dimensional SFT extension (Remark 3.4 & Section 7, lines 316–318, 607–609)**:
   `higherDimSwitchLocus`, `higherDimUnivoqueSet`, `higherDimUniqueCodingSet`,
   `isSFTSet_higherDimUniqueCodingSet_of_exists_compact_nhds`,
   `isSFTSet_higherDimUniqueCodingSet_of_frontier_escape`, and
   `isSFTSet_higherDimUniqueCodingSet_twoDimBenchmark`.

## Main declarations

- `exampleStarSeq`, `exampleStarPoly`, `ceil_eq_two_of_mem_Ioo`,
  `existsUnique_exampleBetaStar`, `exampleBetaStar`, `exampleBetaStar_bounds_fine`,
  `exampleBetaStar_bounds`, `exampleStarPoly_eval_exampleBetaStar`,
  `simProj_exampleStarSeq_exampleBetaStar` (in `namespace Papers.arxiv_1406_3263`).
- `alphaSeq_exampleBetaStar`, `hasInfiniteGreedyOne_exampleBetaStar`,
  `lexLt_alphaSeq_shift_three_epsSeq_exampleBetaStar`, `FinLexLt`, `exampleForbidden7`,
  `betaCoreUniqueCodingSet_exampleBetaStar_eq`, `sftEssentialVertices_exampleForbidden7_eq`,
  `card_sftVertex_exampleForbidden7`.
- `perronRoot_exampleForbidden7_bounds`, `dimH_betaCoreUnivoqueSet_exampleBetaStar`,
  `dimH_betaUnivoqueSet_exampleBetaStar`, `dimH_exampleBetaStar_bounds`.
- `higherDimSwitchLocus`, `higherDimUnivoqueSet`, `higherDimUniqueCodingSet`,
  `isSFTSet_higherDimUniqueCodingSet_of_exists_compact_nhds`,
  `isSFTSet_higherDimUniqueCodingSet_of_frontier_escape`,
  `isSFTSet_higherDimUniqueCodingSet_twoDimBenchmark`.

## Source correspondence

- `univoquecoding.tex`, Section 6 (`Example`, lines 562–606),
  Remark 3.4 (`\label{Highdimension}`, lines 316–318), and Section 7 (`Final remark`,
  lines 607–609).
-/

@[expose] public section

open Filter MeasureTheory Metric Set SymbolicDynamics.FullShift TopologicalSpace
open scoped Matrix ENNReal NNReal Topology

namespace Papers.arxiv_1406_3263

/-! ### Section 1: Worked Example Base $\beta^*$ (`Example`, lines 564–571) -/

section WorkedExampleBetaStar

/-- The eventually periodic sequence $111(00001)^\infty$ in $\{0, 1\}^{\mathbb{N}}$. -/
def exampleStarSeq (n : ℕ) : Fin 2 :=
  if n < 3 then 1 else if (n - 3) % 5 = 4 then 1 else 0

/-- Definitional unfolding of `exampleStarSeq`. -/
lemma exampleStarSeq_def (n : ℕ) :
    exampleStarSeq n = if n < 3 then 1 else if (n - 3) % 5 = 4 then 1 else 0 := rfl

@[simp, grind =] lemma exampleStarSeq_zero : exampleStarSeq 0 = 1 := rfl
@[simp, grind =] lemma exampleStarSeq_one : exampleStarSeq 1 = 1 := rfl
@[simp, grind =] lemma exampleStarSeq_two : exampleStarSeq 2 = 1 := rfl

lemma exampleStarSeq_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    exampleStarSeq n = if (n - 3) % 5 = 4 then 1 else 0 := by
  rw [exampleStarSeq_def, ite_eq_right (by omega)]

/-- The characteristic polynomial $X^7 - X^6 - X^5 - X^4 - X^2 + X + 1$ whose unique root in
$(1, 2)$ is $\beta^*$. -/
noncomputable def exampleStarPoly : Polynomial ℝ :=
  Polynomial.X ^ 7 - Polynomial.X ^ 6 - Polynomial.X ^ 5 - Polynomial.X ^ 4 -
    Polynomial.X ^ 2 + Polynomial.X + 1

/-- Definitional unfolding of `exampleStarPoly`. -/
lemma exampleStarPoly_def :
    exampleStarPoly =
      Polynomial.X ^ 7 - Polynomial.X ^ 6 - Polynomial.X ^ 5 - Polynomial.X ^ 4 -
        Polynomial.X ^ 2 + Polynomial.X + 1 := rfl

/-- Pointwise evaluation of `exampleStarPoly`. -/
@[simp, grind =] lemma exampleStarPoly_eval (x : ℝ) :
    exampleStarPoly.eval x = x ^ 7 - x ^ 6 - x ^ 5 - x ^ 4 - x ^ 2 + x + 1 := by
  simp [exampleStarPoly_def]

/-- For every $\beta \in (1, 2)$, $\lceil \beta \rceil_+ = 2$. -/
lemma ceil_eq_two_of_mem_Ioo {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) : ⌈β⌉₊ = 2 := by
  rw [Nat.ceil_eq_iff (by norm_num)]; exact ⟨by norm_num; exact hβ1, by norm_num; exact hβ2.le⟩

private lemma summable_exampleStarSeries {β : ℝ} (hβ : 1 < β) :
    Summable (fun n : ℕ ↦ (exampleStarSeq n : ℝ) / β ^ (n + 1)) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (inv_nonneg.mpr (zero_lt_one.trans hβ).le)
      (inv_lt_one_of_one_lt₀ hβ)).comp_injective (add_left_injective 1))
  dsimp only [Function.comp_apply]; rw [div_eq_mul_inv, inv_pow]
  have hd : (exampleStarSeq n).1 ≤ 1 := by omega
  exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hd)

private lemma tsum_exampleStarSeries_tail {β : ℝ} (hβ : 1 < β) :
    (∑' k : ℕ, (exampleStarSeq (k + 3) : ℝ) / β ^ (k + 4)) =
      1 / (β ^ 3 * (β ^ 5 - 1)) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hinv5_lt : (β ^ 5)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hβ (by norm_num))
  let f : ℕ → ℕ := fun m ↦ 5 * m + 4
  have hf_inj : Function.Injective f := fun m₁ m₂ h ↦ by dsimp [f] at h; omega
  have hsupp : Function.support (fun k : ℕ ↦ (exampleStarSeq (k + 3) : ℝ) / β ^ (k + 4)) ⊆
      Set.range f := by
    intro k hk; simp only [Function.mem_support, ne_eq] at hk
    refine ⟨k / 5, ?_⟩; by_contra hne
    have hmod : k % 5 ≠ 4 := fun h4 ↦ hne (by dsimp [f]; omega)
    apply hk
    rw [exampleStarSeq_of_three_le (by omega), Nat.add_sub_cancel, ite_eq_right hmod]; simp
  rw [← hf_inj.tsum_eq hsupp]
  have hterm : (fun m : ℕ ↦ (exampleStarSeq (f m + 3) : ℝ) / β ^ (f m + 4)) =
      fun m : ℕ ↦ β⁻¹ ^ 8 * ((β ^ 5)⁻¹) ^ m := by
    ext m
    rw [exampleStarSeq_of_three_le (by dsimp [f]; omega), ite_eq_left (by dsimp [f]; omega)]
    simp only [Fin.val_one, Nat.cast_one, f]
    rw [show 5 * m + 4 + 4 = 8 + 5 * m by omega, pow_add, pow_mul, one_div, mul_inv,
      ← inv_pow, ← inv_pow]
  rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hinv5_lt,
    inv_pow, one_div, ← mul_inv, inv_inj]
  field_simp [hβ0.ne']

private lemma tsum_exampleStarSeries_eq {β : ℝ} (hβ : 1 < β) :
    (∑' n : ℕ, (exampleStarSeq n : ℝ) / β ^ (n + 1)) =
      1 / β + 1 / β ^ 2 + 1 / β ^ 3 + 1 / (β ^ 3 * (β ^ 5 - 1)) := by
  have hsum := summable_exampleStarSeries hβ
  have hsum1 : Summable (fun b : ℕ ↦ (exampleStarSeq (b + 1) : ℝ) / β ^ (b + 1 + 1)) :=
    hsum.comp_injective (add_left_injective 1)
  have hsum2 : Summable (fun b : ℕ ↦ (exampleStarSeq (b + 1 + 1) : ℝ) / β ^ (b + 1 + 1 + 1)) :=
    hsum1.comp_injective (add_left_injective 1)
  rw [hsum.tsum_eq_zero_add, hsum1.tsum_eq_zero_add, hsum2.tsum_eq_zero_add]
  have h2 : exampleStarSeq (0 + 1 + 1) = 1 := exampleStarSeq_two
  simp only [exampleStarSeq_zero, exampleStarSeq_one, h2,
    Fin.val_one, Nat.cast_one, pow_one, zero_add]
  have htail : (∑' x : ℕ, (exampleStarSeq (x + 1 + 1 + 1) : ℝ) / β ^ (x + 1 + 1 + 1 + 1)) =
      1 / (β ^ 3 * (β ^ 5 - 1)) := by
    convert tsum_exampleStarSeries_tail hβ using 2 with k
  rw [htail]; ring

private lemma tsum_exampleStarSeries_eq_one_iff {β : ℝ} (hβ : 1 < β) :
    (∑' n : ℕ, (exampleStarSeq n : ℝ) / β ^ (n + 1)) = 1 ↔ exampleStarPoly.eval β = 0 := by
  have hβ0 : β ≠ 0 := (zero_lt_one.trans hβ).ne'
  have hβ5_sub : β ^ 5 - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ hβ (by norm_num)).ne'
  rw [tsum_exampleStarSeries_eq hβ, exampleStarPoly_eval]
  have hid : 1 / β + 1 / β ^ 2 + 1 / β ^ 3 + 1 / (β ^ 3 * (β ^ 5 - 1)) - 1 =
      -(β ^ 7 - β ^ 6 - β ^ 5 - β ^ 4 - β ^ 2 + β + 1) / (β ^ 2 * (β ^ 5 - 1)) := by
    field_simp [hβ0, hβ5_sub]; ring
  constructor
  · intro h
    have h0 : -(β ^ 7 - β ^ 6 - β ^ 5 - β ^ 4 - β ^ 2 + β + 1) / (β ^ 2 * (β ^ 5 - 1)) = 0 := by
      linarith
    linarith [(div_eq_zero_iff.mp h0).resolve_right (mul_ne_zero (pow_ne_zero 2 hβ0) hβ5_sub)]
  · intro h; rw [h, neg_zero, zero_div] at hid; linarith

private lemma strictAntiOn_tsum_exampleStarSeries :
    StrictAntiOn (fun β : ℝ ↦ ∑' n : ℕ, (exampleStarSeq n : ℝ) / β ^ (n + 1)) (Set.Ioi 1) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  have h1 : 0 < β₁ := zero_lt_one.trans hβ₁
  have hle : ∀ n : ℕ, (exampleStarSeq n : ℝ) / β₂ ^ (n + 1) ≤
      (exampleStarSeq n : ℝ) / β₁ ^ (n + 1) := fun n ↦
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos h1 _) (pow_le_pow_left₀ h1.le hlt.le _)
  have hlt0 : (exampleStarSeq 0 : ℝ) / β₂ ^ (0 + 1) <
      (exampleStarSeq 0 : ℝ) / β₁ ^ (0 + 1) := by
    simp only [exampleStarSeq_zero, Fin.val_one, Nat.cast_one]
    exact one_div_lt_one_div_of_lt (pow_pos h1 _) (pow_lt_pow_left₀ hlt h1.le (by norm_num))
  exact (summable_exampleStarSeries hβ₂).tsum_lt_tsum hle hlt0 (summable_exampleStarSeries hβ₁)

private lemma exampleStarPoly_eval_left_neg : exampleStarPoly.eval (1848 / 1000) < 0 := by
  rw [exampleStarPoly_eval]; norm_num

private lemma exampleStarPoly_eval_right_pos : 0 < exampleStarPoly.eval (1849 / 1000) := by
  rw [exampleStarPoly_eval]; norm_num

/-- Existence and uniqueness of $\beta^* \in (1, 2)$ satisfying
$\pi_{\beta^*}(111(00001)^\infty) = 1$. -/
theorem existsUnique_exampleBetaStar :
    ∃! β : ℝ, ∃ (hβ : β ∈ Set.Ioo (1 : ℝ) 2),
      simProj (betaRatio β) (betaTrans β)
        (fun n ↦ finCongr (ceil_eq_two_of_mem_Ioo hβ.1 hβ.2).symm (exampleStarSeq n)) = 1 := by
  have hcont : Continuous (fun x : ℝ ↦ exampleStarPoly.eval x) := by
    simp only [exampleStarPoly_eval]; fun_prop
  obtain ⟨β₀, ⟨hlo, hhi⟩, hroot⟩ :=
    intermediate_value_Icc (f := fun x : ℝ ↦ exampleStarPoly.eval x)
      (by norm_num : (1848 / 1000 : ℝ) ≤ 1849 / 1000) hcont.continuousOn
      ⟨exampleStarPoly_eval_left_neg.le, exampleStarPoly_eval_right_pos.le⟩
  have hlo_lt : (1848 / 1000 : ℝ) < β₀ := lt_of_le_of_ne hlo fun heq ↦ by
    rw [← heq] at hroot; linarith [exampleStarPoly_eval_left_neg]
  have hhi_lt : β₀ < 1849 / 1000 := lt_of_le_of_ne hhi fun heq ↦ by
    rw [heq] at hroot; linarith [exampleStarPoly_eval_right_pos]
  have hβ₀_Ioo : β₀ ∈ Set.Ioo (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have hproj_eq : ∀ {β : ℝ} (hβ : β ∈ Set.Ioo (1 : ℝ) 2),
      simProj (betaRatio β) (betaTrans β)
        (fun n ↦ finCongr (ceil_eq_two_of_mem_Ioo hβ.1 hβ.2).symm (exampleStarSeq n)) =
      ∑' n : ℕ, (exampleStarSeq n : ℝ) / β ^ (n + 1) := fun hβ ↦ by
    rw [simProj_betaIFS_eq_tsum hβ.1]; exact tsum_congr fun n ↦ by simp
  refine ⟨β₀, ⟨hβ₀_Ioo, ?_⟩, fun β ⟨hβ, h1⟩ ↦ ?_⟩
  · rw [hproj_eq hβ₀_Ioo, tsum_exampleStarSeries_eq_one_iff hβ₀_Ioo.1]; exact hroot
  · rw [hproj_eq hβ] at h1
    exact strictAntiOn_tsum_exampleStarSeries.injOn hβ.1 hβ₀_Ioo.1
      (h1.trans ((tsum_exampleStarSeries_eq_one_iff hβ₀_Ioo.1).mpr hroot).symm)

/-- The worked-example base $\beta^* \in (1, 2)$ satisfying
$\pi_{\beta^*}(111(00001)^\infty) = 1$. -/
noncomputable def exampleBetaStar : ℝ := Classical.choose existsUnique_exampleBetaStar

lemma exampleBetaStar_def :
    exampleBetaStar = Classical.choose existsUnique_exampleBetaStar := rfl

/-- $\beta^*$ lies in the open interval $(1, 2)$. -/
theorem exampleBetaStar_mem_Ioo : exampleBetaStar ∈ Set.Ioo (1 : ℝ) 2 :=
  (Classical.choose_spec existsUnique_exampleBetaStar).1.1

/-- $\lceil \beta^* \rceil_+ = 2$. -/
theorem ceil_exampleBetaStar : ⌈exampleBetaStar⌉₊ = 2 :=
  ceil_eq_two_of_mem_Ioo exampleBetaStar_mem_Ioo.1 exampleBetaStar_mem_Ioo.2

/-- Fundamental projection identity $\pi_{\beta^*}(111(00001)^\infty) = 1$. -/
theorem simProj_exampleStarSeq_exampleBetaStar :
    simProj (betaRatio exampleBetaStar) (betaTrans exampleBetaStar)
      (fun n ↦ finCongr ceil_exampleBetaStar.symm (exampleStarSeq n)) = 1 :=
  (Classical.choose_spec existsUnique_exampleBetaStar).1.2

/-- $\beta^*$ is a root of $X^7 - X^6 - X^5 - X^4 - X^2 + X + 1$. -/
theorem exampleStarPoly_eval_exampleBetaStar : exampleStarPoly.eval exampleBetaStar = 0 :=
  (tsum_exampleStarSeries_eq_one_iff exampleBetaStar_mem_Ioo.1).mp <| by
    have h := simProj_exampleStarSeq_exampleBetaStar
    rw [simProj_betaIFS_eq_tsum exampleBetaStar_mem_Ioo.1] at h
    convert h using 2 with n; simp

/-- Fine rational enclosure $1.848 < \beta^* < 1.849$. -/
theorem exampleBetaStar_bounds_fine :
    1848 / 1000 < exampleBetaStar ∧ exampleBetaStar < 1849 / 1000 := by
  have h1 := exampleBetaStar_mem_Ioo.1; have hroot := exampleStarPoly_eval_exampleBetaStar
  have hant := strictAntiOn_tsum_exampleStarSeries.antitoneOn
  refine ⟨?_, ?_⟩
  · by_contra! hle
    have hsum_ge := hant h1 (by norm_num : (1 : ℝ) < 1848 / 1000) hle
    dsimp only at hsum_ge
    rw [(tsum_exampleStarSeries_eq_one_iff h1).mpr hroot,
      tsum_exampleStarSeries_eq (by norm_num)] at hsum_ge; norm_num at hsum_ge
  · by_contra! hge
    have hsum_le := hant (by norm_num : (1 : ℝ) < 1849 / 1000) h1 hge
    dsimp only at hsum_le
    rw [(tsum_exampleStarSeries_eq_one_iff h1).mpr hroot,
      tsum_exampleStarSeries_eq (by norm_num)] at hsum_le; norm_num at hsum_le

/-- Two-decimal enclosure $1.84 < \beta^* < 1.85$ (so $|\beta^* - 1.84| < 0.01$). -/
theorem exampleBetaStar_bounds :
    184 / 100 < exampleBetaStar ∧ exampleBetaStar < 185 / 100 :=
  ⟨by linarith [exampleBetaStar_bounds_fine.1], by linarith [exampleBetaStar_bounds_fine.2]⟩

/-- Uniqueness characterization of `exampleBetaStar` on $(1, 2)$. -/
theorem exampleBetaStar_eq_of_simProj_eq_one {β : ℝ} (hβ : β ∈ Set.Ioo (1 : ℝ) 2)
    (h1 : simProj (betaRatio β) (betaTrans β)
      (fun n ↦ finCongr (ceil_eq_two_of_mem_Ioo hβ.1 hβ.2).symm (exampleStarSeq n)) = 1) :
    β = exampleBetaStar :=
  (Classical.choose_spec existsUnique_exampleBetaStar).2 β ⟨hβ, h1⟩

end WorkedExampleBetaStar

/-! ### Section 2: Greedy Expansion, SFT Presentation, and 26-Vertex Graph (`Example`,
lines 572–603) -/

section WorkedExampleSFTAndGraph

private noncomputable def exampleStarSeqCeil (n : ℕ) : Fin ⌈exampleBetaStar⌉₊ :=
  finCongr ceil_exampleBetaStar.symm (exampleStarSeq n)

private lemma simProj_shift_three_add_lt_one (j : ℕ) (hj : j < 5) :
    simProj (betaRatio exampleBetaStar) (betaTrans exampleBetaStar)
      (shift (j + 3) exampleStarSeqCeil) < 1 := by
  have hβ1 : 1 < exampleBetaStar := exampleBetaStar_mem_Ioo.1
  have _ : NeZero ⌈exampleBetaStar⌉₊ := neZero_ceil_of_one_lt hβ1
  have hne1 : exampleBetaStar ≠ 0 := (zero_lt_one.trans hβ1).ne'
  have hne2 : exampleBetaStar ^ 5 - 1 ≠ 0 :=
    sub_ne_zero.mpr (one_lt_pow₀ hβ1 (by norm_num)).ne'
  have hx3 : simProj (betaRatio exampleBetaStar) (betaTrans exampleBetaStar)
      (shift 3 exampleStarSeqCeil) = 1 / (exampleBetaStar ^ 5 - 1) := by
    rw [simProj_betaIFS_eq_tsum hβ1]
    have hmul : (∑' k : ℕ, ((shift 3 exampleStarSeqCeil k).1 : ℝ) / exampleBetaStar ^ (k + 1)) =
        exampleBetaStar ^ 3 *
          ∑' k : ℕ, (exampleStarSeq (k + 3) : ℝ) / exampleBetaStar ^ (k + 4) := by
      rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
      have hd : ((shift 3 exampleStarSeqCeil k).1 : ℝ) = (exampleStarSeq (k + 3) : ℝ) := by
        simp [shift_apply, exampleStarSeqCeil, Nat.add_comm 3 k]
      rw [hd, show k + 4 = 3 + (k + 1) by omega, pow_add]; field_simp [hne1]; ring
    rw [hmul, tsum_exampleStarSeries_tail hβ1]; field_simp [hne1, hne2]
  have hstep_zero : ∀ k ∈ ({3, 4, 5, 6} : Finset ℕ),
      simProj (betaRatio exampleBetaStar) (betaTrans exampleBetaStar)
        (shift (k + 1) exampleStarSeqCeil) =
      exampleBetaStar * simProj (betaRatio exampleBetaStar) (betaTrans exampleBetaStar)
        (shift k exampleStarSeqCeil) := fun k hk ↦ by
    have hs := simProj_shift_step exampleBetaStar hβ1 exampleStarSeqCeil k
    have hk0 : exampleStarSeq k = 0 := by fin_cases hk <;> decide
    have hd : (exampleStarSeqCeil k : ℝ) = 0 := by simp [exampleStarSeqCeil, hk0]
    rw [hd] at hs; linarith
  have hx4 : simProj (betaRatio exampleBetaStar) (betaTrans exampleBetaStar)
      (shift 4 exampleStarSeqCeil) = exampleBetaStar / (exampleBetaStar ^ 5 - 1) := by
    rw [hstep_zero 3 (by decide), hx3]; ring
  have hx5 : simProj (betaRatio exampleBetaStar) (betaTrans exampleBetaStar)
      (shift 5 exampleStarSeqCeil) = exampleBetaStar ^ 2 / (exampleBetaStar ^ 5 - 1) := by
    rw [hstep_zero 4 (by decide), hx4]; ring
  have hx6 : simProj (betaRatio exampleBetaStar) (betaTrans exampleBetaStar)
      (shift 6 exampleStarSeqCeil) = exampleBetaStar ^ 3 / (exampleBetaStar ^ 5 - 1) := by
    rw [hstep_zero 5 (by decide), hx5]; ring
  have hx7 : simProj (betaRatio exampleBetaStar) (betaTrans exampleBetaStar)
      (shift 7 exampleStarSeqCeil) = exampleBetaStar ^ 4 / (exampleBetaStar ^ 5 - 1) := by
    rw [hstep_zero 6 (by decide), hx6]; ring
  have hden_gt : 20 < exampleBetaStar ^ 5 - 1 := by
    have := pow_lt_pow_left₀ exampleBetaStar_bounds_fine.1 (by norm_num) (by norm_num : 5 ≠ 0)
    linarith
  have hden_pos : 0 < exampleBetaStar ^ 5 - 1 := by linarith
  have hβ2_lt : exampleBetaStar ^ 2 < 4 := by nlinarith [exampleBetaStar_bounds_fine.2]
  have hβ3_lt : exampleBetaStar ^ 3 < 8 := by nlinarith [exampleBetaStar_bounds_fine.2]
  have hβ4_lt : exampleBetaStar ^ 4 < 16 := by nlinarith [exampleBetaStar_bounds_fine.2]
  interval_cases j <;> (try simp only [Nat.zero_add]) <;>
    (first | rw [hx3] | rw [hx4] | rw [hx5] | rw [hx6] | rw [hx7]) <;>
    rw [div_lt_one hden_pos] <;> linarith [exampleBetaStar_bounds_fine.2]

private lemma simProj_shift_exampleStarSeqCeil_lt_one (m : ℕ) :
    simProj (betaRatio exampleBetaStar) (betaTrans exampleBetaStar)
      (shift (m + 1) exampleStarSeqCeil) < 1 := by
  have hβ1 : 1 < exampleBetaStar := exampleBetaStar_mem_Ioo.1
  have _ : NeZero ⌈exampleBetaStar⌉₊ := neZero_ceil_of_one_lt hβ1
  have hp0 : simProj (betaRatio exampleBetaStar) (betaTrans exampleBetaStar)
      exampleStarSeqCeil = 1 := simProj_exampleStarSeq_exampleBetaStar
  have h0 : simProj (betaRatio exampleBetaStar) (betaTrans exampleBetaStar)
      (shift 1 exampleStarSeqCeil) = exampleBetaStar - 1 := by
    have hs := simProj_shift_step exampleBetaStar hβ1 exampleStarSeqCeil 0
    simp only [Nat.zero_add, shift_zero] at hs
    have hd0 : (exampleStarSeqCeil 0 : ℝ) = 1 := by simp [exampleStarSeqCeil]
    rw [hp0, hd0] at hs; linarith
  rcases m with _ | m
  · linarith [exampleBetaStar_bounds_fine.2]
  · rcases m with _ | m
    · have hs := simProj_shift_step exampleBetaStar hβ1 exampleStarSeqCeil 1
      have hd1 : (exampleStarSeqCeil 1 : ℝ) = 1 := by simp [exampleStarSeqCeil]
      rw [h0, hd1] at hs; nlinarith [exampleBetaStar_bounds_fine.2]
    · have hper : shift (m + 3) exampleStarSeqCeil = shift (m % 5 + 3) exampleStarSeqCeil := by
        ext n; simp only [shift_apply, exampleStarSeqCeil]; congr 1
        rw [exampleStarSeq_of_three_le (by omega), exampleStarSeq_of_three_le (by omega)]
        congr 1; simp [show (m + 3 + n - 3) % 5 = (m % 5 + 3 + n - 3) % 5 by omega]
      rw [hper]; exact simProj_shift_three_add_lt_one (m % 5) (Nat.mod_lt m (by norm_num))

/-- The greedy expansion of $1$ in base $\beta^*$ equals $111(00001)^\infty$. -/
theorem alphaSeq_exampleBetaStar :
    let _ : NeZero ⌈exampleBetaStar⌉₊ := neZero_ceil_of_one_lt exampleBetaStar_mem_Ioo.1
    alphaSeq exampleBetaStar =
      fun n ↦ finCongr ceil_exampleBetaStar.symm (exampleStarSeq n) := by
  intro _
  have hβ1 : 1 < exampleBetaStar := exampleBetaStar_mem_Ioo.1
  have hshift1 :=
    eq_betaGreedyCoding_of_forall_shift_lt_one exampleBetaStar hβ1 (shift 1 exampleStarSeqCeil)
    fun k ↦ by rw [← shift_add, Nat.add_comm]; exact simProj_shift_exampleStarSeqCeil_lt_one k
  have hproj1 : simProj (betaRatio exampleBetaStar) (betaTrans exampleBetaStar)
      (shift 1 exampleStarSeqCeil) = betaGreedyMap exampleBetaStar 1 := by
    have hs := simProj_shift_step exampleBetaStar hβ1 exampleStarSeqCeil 0
    simp only [Nat.zero_add, shift_zero] at hs
    have hp0 : simProj (betaRatio exampleBetaStar) (betaTrans exampleBetaStar)
        exampleStarSeqCeil = 1 := simProj_exampleStarSeq_exampleBetaStar
    have hd0 : (exampleStarSeqCeil 0 : ℝ) = 1 := by simp [exampleStarSeqCeil]
    have hceil : ((⌈exampleBetaStar⌉₊ : ℕ) : ℝ) = 2 := by exact_mod_cast ceil_exampleBetaStar
    rw [hp0, hd0] at hs; rw [betaGreedyMap_of_one_le hβ1 le_rfl, hceil]; linarith
  ext n; cases n with
  | zero =>
    rw [alphaSeq_def, betaGreedyCoding_apply, Function.iterate_zero_apply]
    simp [betaGreedyDigitNat_def, ceil_exampleBetaStar]
  | succ n =>
    have h1 := congr_fun hshift1 n
    rw [hproj1] at h1; simp only [shift_apply, Nat.add_comm 1 n] at h1
    rw [alphaSeq_def, betaGreedyCoding_apply, Function.iterate_succ_apply, ← betaGreedyCoding_apply,
      ← h1]; rfl

/-- The greedy expansion of $1$ in base $\beta^*$ contains infinitely many nonzero digits. -/
theorem hasInfiniteGreedyOne_exampleBetaStar : HasInfiniteGreedyOne exampleBetaStar := by
  have _ : NeZero ⌈exampleBetaStar⌉₊ := neZero_ceil_of_one_lt exampleBetaStar_mem_Ioo.1
  rw [hasInfiniteGreedyOne_iff_alphaSeq exampleBetaStar]; intro N; refine ⟨5 * N + 7, by omega, ?_⟩
  have hα : (alphaSeq exampleBetaStar (5 * N + 7) : ℕ) = (exampleStarSeq (5 * N + 7) : ℕ) :=
    congr_arg Fin.val (congr_fun alphaSeq_exampleBetaStar (5 * N + 7))
  rw [hα, exampleStarSeq_of_three_le (by omega), ite_eq_left (by omega)]; norm_num

/-- Verification of the Theorem 4.4 shift condition $\alpha <_{\mathrm{lex}} \sigma^3(\varepsilon)$
($M = 3$) for $\beta^*$. -/
theorem lexLt_alphaSeq_shift_three_epsSeq_exampleBetaStar :
    let _ : NeZero ⌈exampleBetaStar⌉₊ := neZero_ceil_of_one_lt exampleBetaStar_mem_Ioo.1
    LexLt (alphaSeq exampleBetaStar) (shift 3 (epsSeq exampleBetaStar)) := by
  intro _
  have hα : ∀ n : ℕ, (alphaSeq exampleBetaStar n : ℕ) = (exampleStarSeq n : ℕ) := fun n ↦
    congr_arg Fin.val (congr_fun alphaSeq_exampleBetaStar n)
  refine ⟨3, fun i hi ↦ ?_, ?_⟩
  · apply Fin.ext; simp only [shift_apply, epsSeq_def, coe_betaCompDigit, ceil_exampleBetaStar]
    rw [hα i, show 3 + i = i + 3 by omega, hα (i + 3)]; interval_cases i <;> decide
  · rw [Fin.lt_def]; simp only [shift_apply, epsSeq_def, coe_betaCompDigit, ceil_exampleBetaStar]
    rw [hα 3, hα 6]; decide

/-- Strict lexicographic order on finite length-$k$ blocks in $\mathrm{Fin}\,k \to \mathrm{Fin}\,m$.
-/
def FinLexLt {k m : ℕ} (u v : Fin k → Fin m) : Prop :=
  ∃ i : Fin k, (∀ j : Fin k, j < i → u j = v j) ∧ u i < v i

lemma finLexLt_def {k m : ℕ} (u v : Fin k → Fin m) :
    FinLexLt u v = ∃ i : Fin k, (∀ j : Fin k, j < i → u j = v j) ∧ u i < v i := rfl

@[simp, grind =]
lemma finLexLt_iff {k m : ℕ} {u v : Fin k → Fin m} :
    FinLexLt u v ↔ ∃ i : Fin k, (∀ j : Fin k, j < i → u j = v j) ∧ u i < v i := Iff.rfl

private instance instDecidableRelFinLexLt {k m : ℕ} : DecidableRel (@FinLexLt k m) :=
  fun _ _ ↦ Fintype.decidableExistsFintype

/-- The forbidden length-$7$ block set $F = \{0, 1\}^7 \setminus W$ for $\beta^*$, where
$W = \{w \mid (0, 0, 0, 1, 1, 1, 1) <_{\mathrm{lex}} w <_{\mathrm{lex}} (1, 1, 1, 0, 0, 0, 0)\}$. -/
def exampleForbidden7 : Set (Fin 7 → Fin 2) :=
  {w : Fin 7 → Fin 2 |
    ¬ (FinLexLt ![0, 0, 0, 1, 1, 1, 1] w ∧ FinLexLt w ![1, 1, 1, 0, 0, 0, 0])}

lemma exampleForbidden7_def :
    exampleForbidden7 =
      {w : Fin 7 → Fin 2 |
        ¬ (FinLexLt ![0, 0, 0, 1, 1, 1, 1] w ∧ FinLexLt w ![1, 1, 1, 0, 0, 0, 0])} := rfl

@[simp, grind =]
lemma mem_exampleForbidden7_iff {w : Fin 7 → Fin 2} :
    w ∈ exampleForbidden7 ↔
      ¬ (FinLexLt ![0, 0, 0, 1, 1, 1, 1] w ∧ FinLexLt w ![1, 1, 1, 0, 0, 0, 0]) := Iff.rfl

private instance instDecidablePredExampleForbidden7 : DecidablePred (· ∈ exampleForbidden7) :=
  fun _ ↦ instDecidableNot

/-- The length-$7$ forbidden block set transported to the alphabet $\mathrm{Fin}\,\lceil \beta^*
\rceil_+$. -/
noncomputable def exampleForbidden7Ceil : Set (Fin 7 → Fin ⌈exampleBetaStar⌉₊) :=
  {w : Fin 7 → Fin ⌈exampleBetaStar⌉₊ |
    (fun i : Fin 7 ↦ finCongr ceil_exampleBetaStar (w i)) ∈ exampleForbidden7}

lemma exampleForbidden7Ceil_def :
    exampleForbidden7Ceil =
      {w : Fin 7 → Fin ⌈exampleBetaStar⌉₊ |
        (fun i : Fin 7 ↦ finCongr ceil_exampleBetaStar (w i)) ∈ exampleForbidden7} := rfl

private lemma finLexLt_iff_lexLt_trunc {u : ℕ → Fin ⌈exampleBetaStar⌉₊} :
    (let _ : NeZero ⌈exampleBetaStar⌉₊ := neZero_ceil_of_one_lt exampleBetaStar_mem_Ioo.1
     LexLt (epsTruncSeq exampleBetaStar 7) u ∧ LexLt u (alphaTruncSeq exampleBetaStar 7)) ↔
      (fun i : Fin 7 ↦ finCongr ceil_exampleBetaStar (u i.1)) ∉ exampleForbidden7 := by
  have _ : NeZero ⌈exampleBetaStar⌉₊ := neZero_ceil_of_one_lt exampleBetaStar_mem_Ioo.1
  rw [mem_exampleForbidden7_iff, not_not]
  have hc : ⌈exampleBetaStar⌉₊ - 1 = 1 := by rw [ceil_exampleBetaStar]
  have hα_pref : ∀ i : Fin 7,
      (alphaSeq exampleBetaStar i.1 : ℕ) = ((![1, 1, 1, 0, 0, 0, 0] : Fin 7 → Fin 2) i : ℕ) :=
    fun i ↦ by
      have h : (alphaSeq exampleBetaStar i.1 : ℕ) = (exampleStarSeq i.1 : ℕ) :=
        congr_arg Fin.val (congr_fun alphaSeq_exampleBetaStar i.1)
      rw [h]; fin_cases i <;> decide
  have hε_pref : ∀ i : Fin 7,
      (epsSeq exampleBetaStar i.1 : ℕ) = ((![0, 0, 0, 1, 1, 1, 1] : Fin 7 → Fin 2) i : ℕ) :=
    fun i ↦ by
      rw [epsSeq_def, coe_betaCompDigit, hc, hα_pref i]; fin_cases i <;> decide
  constructor
  · rintro ⟨⟨N₁, heq₁, hlt₁⟩, ⟨N₂, heq₂, hlt₂⟩⟩
    have hN₁ : N₁ < 7 := by
      by_contra! hge
      have hlt1' : (epsTruncSeq exampleBetaStar 7 N₁ : ℕ) < (u N₁ : ℕ) := Fin.lt_def.mp hlt₁
      rw [epsTruncSeq_def, ite_eq_right (Nat.not_lt_of_ge hge)] at hlt1'
      have hval : ((⟨⌈exampleBetaStar⌉₊ - 1,
          Nat.sub_lt (NeZero.pos ⌈exampleBetaStar⌉₊) Nat.zero_lt_one⟩ :
          Fin ⌈exampleBetaStar⌉₊) : ℕ) = 1 := by simp [ceil_exampleBetaStar]
      have hlt_c : (u N₁ : ℕ) < 2 := ceil_exampleBetaStar ▸ (u N₁).2; omega
    have hN₂ : N₂ < 7 := by
      by_contra! hge
      rw [alphaTruncSeq_def, ite_eq_right (Nat.not_lt_of_ge hge), Fin.lt_def] at hlt₂
      exact Nat.not_lt_zero _ hlt₂
    refine ⟨⟨⟨N₁, hN₁⟩, fun j hj ↦ ?_, ?_⟩, ⟨⟨N₂, hN₂⟩, fun j hj ↦ ?_, ?_⟩⟩
    · apply Fin.ext; have hjN₁ : j.1 < N₁ := hj
      have h := congr_arg Fin.val (heq₁ j.1 hjN₁)
      rw [epsTruncSeq_def, ite_eq_left (hjN₁.trans hN₁), hε_pref j] at h; exact h
    · rw [Fin.lt_def]; have h : (epsTruncSeq exampleBetaStar 7 N₁ : ℕ) < (u N₁ : ℕ) := hlt₁
      rwa [epsTruncSeq_def, ite_eq_left hN₁, hε_pref ⟨N₁, hN₁⟩] at h
    · apply Fin.ext; have hjN₂ : j.1 < N₂ := hj
      have h := congr_arg Fin.val (heq₂ j.1 hjN₂)
      rw [alphaTruncSeq_def, ite_eq_left (hjN₂.trans hN₂), hα_pref j] at h; exact h
    · rw [Fin.lt_def]; have h : (u N₂ : ℕ) < (alphaTruncSeq exampleBetaStar 7 N₂ : ℕ) := hlt₂
      rwa [alphaTruncSeq_def, ite_eq_left hN₂, hα_pref ⟨N₂, hN₂⟩] at h
  · rintro ⟨⟨i₁, heq₁, hlt₁⟩, ⟨i₂, heq₂, hlt₂⟩⟩
    refine ⟨⟨i₁.1, fun j hj ↦ ?_, ?_⟩, ⟨i₂.1, fun j hj ↦ ?_, ?_⟩⟩
    · apply Fin.ext; have hj7 : j < 7 := hj.trans i₁.2
      rw [epsTruncSeq_def, ite_eq_left hj7, hε_pref ⟨j, hj7⟩]
      exact congr_arg Fin.val (heq₁ ⟨j, hj7⟩ hj)
    · rw [Fin.lt_def, epsTruncSeq_def, ite_eq_left i₁.2, hε_pref i₁]; exact hlt₁
    · apply Fin.ext; have hj7 : j < 7 := hj.trans i₂.2
      rw [alphaTruncSeq_def, ite_eq_left hj7, hα_pref ⟨j, hj7⟩]
      exact congr_arg Fin.val (heq₂ ⟨j, hj7⟩ hj)
    · rw [Fin.lt_def, alphaTruncSeq_def, ite_eq_left i₂.2, hα_pref i₂]; exact hlt₂

/-- Explicit SFT presentation $\widetilde{U}_{\beta^*} = \mathrm{blockAvoidSet}\,7\,F$: the core
unique coding set in base $\beta^*$ is the set of sequences avoiding `exampleForbidden7Ceil`. -/
theorem betaCoreUniqueCodingSet_exampleBetaStar_eq :
    betaCoreUniqueCodingSet exampleBetaStar = blockAvoidSet 7 exampleForbidden7Ceil := by
  have _ : NeZero ⌈exampleBetaStar⌉₊ := neZero_ceil_of_one_lt exampleBetaStar_mem_Ioo.1
  have htrunc7 :
      {d : ℕ → Fin ⌈exampleBetaStar⌉₊ |
        ∀ k : ℕ, LexLt (epsTruncSeq exampleBetaStar 7) (shift k d) ∧
          LexLt (shift k d) (alphaTruncSeq exampleBetaStar 7)} =
      blockAvoidSet 7 exampleForbidden7Ceil := by
    ext d; simp only [Set.mem_ofPred_eq, mem_blockAvoidSet_iff, exampleForbidden7Ceil_def]
    exact forall_congr' fun k ↦ finLexLt_iff_lexLt_trunc
  rw [← htrunc7]
  have hα : ∀ n : ℕ, (alphaSeq exampleBetaStar n : ℕ) = (exampleStarSeq n : ℕ) := fun n ↦
    congr_arg Fin.val (congr_fun alphaSeq_exampleBetaStar n)
  have htrunc_lt : LexLt (alphaTruncSeq exampleBetaStar 7) (alphaSeq exampleBetaStar) := by
    refine ⟨7, fun i hi ↦ by rw [alphaTruncSeq_def, ite_eq_left hi], ?_⟩
    rw [Fin.lt_def, alphaTruncSeq_def, ite_eq_right (Nat.not_lt_of_ge le_rfl), hα 7]
    have h7 : (exampleStarSeq 7 : ℕ) = 1 := by decide
    simp [h7]
  have heps_lt : LexLt (epsSeq exampleBetaStar) (epsTruncSeq exampleBetaStar 7) := by
    have h := lexLt_comp_betaCompDigit_iff.mpr htrunc_lt
    have h2 : (fun n ↦ betaCompDigit (alphaTruncSeq exampleBetaStar 7 n)) =
        epsTruncSeq exampleBetaStar 7 := by
      ext n; rw [epsTruncSeq_def, alphaTruncSeq_def]; split_ifs
      · rfl
      · simp
    rwa [h2] at h
  have hpref3 : ∀ (x y : ℕ → Fin ⌈exampleBetaStar⌉₊),
      (∀ i < 3, (x i : ℕ) = (y i : ℕ)) → (x 3 : ℕ) < (y 3 : ℕ) → LexLt x y :=
    fun x y heq hlt ↦ ⟨3, fun i hi ↦ Fin.ext (heq i hi), Fin.lt_def.mpr hlt⟩
  refine Subset.antisymm (fun d hd k ↦ ?_) fun d hd ↦ ?_
  · have h1_notU := one_not_mem_betaUnivoqueSet_of_lexLt_shift_epsSeq
      exampleBetaStar exampleBetaStar_mem_Ioo.1 lexLt_alphaSeq_shift_three_epsSeq_exampleBetaStar
    have hc_notU : betaCoreLeft exampleBetaStar ∉ betaUnivoqueSet exampleBetaStar := fun hcU ↦
      h1_notU <| by
        have h := reflect_mem_betaUnivoqueSet exampleBetaStar_mem_Ioo.1 hcU
        rwa [betaCoreLeft_eq_betaMax_sub_one exampleBetaStar_mem_Ioo.1, sub_sub_cancel] at h
    have hd_lex := (mem_betaUniqueCodingSet_and_openCore_iff_lexLt
      exampleBetaStar exampleBetaStar_mem_Ioo.1 hasInfiniteGreedyOne_exampleBetaStar d).mp
      ⟨hd.1, lt_of_le_of_ne hd.2.1 fun heq ↦ hc_notU (heq ▸ hd.1),
        lt_of_le_of_ne hd.2.2 fun heq ↦ h1_notU (heq ▸ hd.1)⟩
    have hpref_contra : ∀ (seq trunc : ℕ → Fin ⌈exampleBetaStar⌉₊),
        (∀ i < 7, trunc i = seq i) → LexLt seq (shift k d) → ¬ LexLt trunc (shift k d) →
        ∀ i < 7, shift k d i = seq i := by
      intro seq trunc htr ⟨N, heqN, hltN⟩ hnot i hi7
      rcases lt_or_ge N 7 with hN7 | hN7
      · exact absurd ⟨N, fun j hj ↦ (htr j (hj.trans hN7)).trans (heqN j hj),
          (htr N hN7).symm ▸ hltN⟩ hnot
      · exact (heqN i (hi7.trans_le hN7)).symm
    by_contra hnot; rw [not_and_or] at hnot
    rcases hnot with hlo | hhi
    · have hagree := hpref_contra _ _ (fun i hi ↦ by rw [epsTruncSeq_def, ite_eq_left hi])
        (hd_lex k).1 hlo
      refine lexLt_asymm (hpref3 _ _ (fun i hi ↦ ?_) ?_) (hd_lex (k + 3)).2
      · have hd_i := congr_arg Fin.val (hagree (i + 3) (by omega))
        simp only [shift_apply, epsSeq_def, coe_betaCompDigit, ceil_exampleBetaStar] at hd_i ⊢
        rw [hα i, show k + 3 + i = k + (i + 3) by omega, hd_i, hα (i + 3)]
        interval_cases i <;> decide
      · have hd_3 := congr_arg Fin.val (hagree 6 (by omega))
        simp only [shift_apply, epsSeq_def, coe_betaCompDigit, ceil_exampleBetaStar] at hd_3 ⊢
        rw [hα 3, show k + 3 + 3 = k + 6 by omega, hd_3, hα 6]; decide
    · have hagree : ∀ i < 7, shift k d i = alphaSeq exampleBetaStar i := by
        obtain ⟨N, heqN, hltN⟩ := (hd_lex k).2
        rcases lt_or_ge N 7 with hN7 | hN7
        · refine absurd ⟨N, fun i hi ↦ ?_, by rwa [alphaTruncSeq_def, ite_eq_left hN7]⟩ hhi
          rw [alphaTruncSeq_def, ite_eq_left (hi.trans hN7), heqN i hi]
        · exact fun i hi7 ↦ heqN i (hi7.trans_le hN7)
      refine lexLt_asymm (hpref3 _ _ (fun i hi ↦ ?_) ?_) (hd_lex (k + 3)).1
      · have hd_i := congr_arg Fin.val (hagree (i + 3) (by omega))
        simp only [shift_apply, epsSeq_def, coe_betaCompDigit, ceil_exampleBetaStar] at hd_i ⊢
        rw [show k + 3 + i = k + (i + 3) by omega, hd_i, hα (i + 3), hα i]
        interval_cases i <;> decide
      · have hd_3 := congr_arg Fin.val (hagree 6 (by omega))
        simp only [shift_apply, epsSeq_def, coe_betaCompDigit, ceil_exampleBetaStar] at hd_3 ⊢
        rw [show k + 3 + 3 = k + 6 by omega, hd_3, hα 6, hα 3]; decide
  · obtain ⟨hdU, hlo, hhi⟩ := (mem_betaUniqueCodingSet_and_openCore_iff_lexLt
      exampleBetaStar exampleBetaStar_mem_Ioo.1 hasInfiniteGreedyOne_exampleBetaStar d).mpr
      fun k ↦ ⟨lexLt_trans heps_lt (hd k).1, lexLt_trans (hd k).2 htrunc_lt⟩
    exact ⟨hdU, hlo.le, hhi.le⟩

/-- Every sequence avoiding `exampleForbidden7Ceil` belongs to `uniqueCodingSet` in base
$\beta^*$. -/
theorem blockAvoidSet_exampleForbidden7Ceil_subset_uniqueCodingSet :
    blockAvoidSet 7 exampleForbidden7Ceil ⊆
      uniqueCodingSet (betaRatio exampleBetaStar) (betaTrans exampleBetaStar) := by
  rw [← betaCoreUniqueCodingSet_exampleBetaStar_eq]; exact fun _ hd ↦ hd.1

/-- The projection image of `blockAvoidSet 7 exampleForbidden7Ceil` equals $U_{\beta^*}$. -/
theorem image_simProj_blockAvoidSet_exampleForbidden7Ceil_eq :
    simProj (betaRatio exampleBetaStar) (betaTrans exampleBetaStar) ''
      blockAvoidSet 7 exampleForbidden7Ceil = betaCoreUnivoqueSet exampleBetaStar := by
  rw [← betaCoreUniqueCodingSet_exampleBetaStar_eq]; ext x
  simp only [mem_image, betaCoreUniqueCodingSet_def, mem_preimage, betaCoreUnivoqueSet_def,
    mem_inter_iff]
  refine ⟨fun ⟨_, hd, hx⟩ ↦ hx ▸ hd, fun ⟨hxU, hxI⟩ ↦ ?_⟩
  obtain ⟨d, hd_eq, _⟩ := mem_betaUnivoqueSet_iff.mp hxU
  exact ⟨d, ⟨hd_eq.symm ▸ hxU, hd_eq.symm ▸ hxI⟩, hd_eq⟩

/-- Predicate characterizing length-$6$ binary words having no three consecutive identical
symbols (the $26$ vertices $v_1, \dots, v_{26}$ in lines 578–603). -/
def noThreeEqual6 (v : Fin 6 → Fin 2) : Prop :=
  ∀ i : Fin 4,
    ¬ (v ⟨i.1, by omega⟩ = v ⟨i.1 + 1, by omega⟩ ∧
       v ⟨i.1 + 1, by omega⟩ = v ⟨i.1 + 2, by omega⟩)

lemma noThreeEqual6_def (v : Fin 6 → Fin 2) :
    noThreeEqual6 v =
      ∀ i : Fin 4,
        ¬ (v ⟨i.1, by omega⟩ = v ⟨i.1 + 1, by omega⟩ ∧
           v ⟨i.1 + 1, by omega⟩ = v ⟨i.1 + 2, by omega⟩) := rfl

private lemma not_mem_forbidden7_noThreePrefix (w : Fin 7 → Fin 2) (hw : w ∉ exampleForbidden7) :
    ¬ (w 0 = w 1 ∧ w 1 = w 2) := by
  rw [mem_exampleForbidden7_iff, not_not] at hw; intro ⟨h01, h12⟩
  have h3 := (w 3).2; have h4 := (w 4).2; have h5 := (w 5).2; have h6 := (w 6).2
  rcases Fin.exists_fin_two.mp ⟨w 0, rfl⟩ with h0 | h1
  · obtain ⟨j, _, hj_lt⟩ := hw.1
    fin_cases j <;> simp_all [← h01, ← h12] <;> (rw [Fin.lt_def] at hj_lt; omega)
  · obtain ⟨j, _, hj_lt⟩ := hw.2
    fin_cases j <;> simp_all [← h01, ← h12]

private lemma noThreeEqual6_of_mem_sftEssentialVertices {u : Fin 6 → Fin 2}
    (hu : u ∈ sftEssentialVertices 7 exampleForbidden7) : noThreeEqual6 u := by
  obtain ⟨d, hd, hud⟩ := mem_sftEssentialVertices_iff.mp hu
  intro i ⟨h1, h2⟩
  refine not_mem_forbidden7_noThreePrefix (fun j : Fin 7 ↦ d (i.1 + j.1)) (hd i.1) ⟨?_, ?_⟩
  · simpa [hud ⟨i.1, by omega⟩, hud ⟨i.1 + 1, by omega⟩] using h1
  · simpa [hud ⟨i.1 + 1, by omega⟩, hud ⟨i.1 + 2, by omega⟩] using h2

private lemma extend_noThreeEqual6_not_mem_forbidden (u : Fin 6 → Fin 2) (d : Fin 2)
    (hu : noThreeEqual6 u) : sftExtendBlock u d ∉ exampleForbidden7 := by
  rw [mem_exampleForbidden7_iff, not_not]
  have h0 : ¬ (u 0 = u 1 ∧ u 1 = u 2) := by simpa using hu 0
  have hs : ∀ i : Fin 6, (sftExtendBlock u d) ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = u i :=
    fun i ↦ sftExtendBlock_castSucc (L := 7) u d i
  have hs0 : (sftExtendBlock (L := 7) u d) 0 = u 0 := by simpa using hs 0
  have hs1 : (sftExtendBlock (L := 7) u d) 1 = u 1 := by simpa using hs 1
  have hs2 : (sftExtendBlock (L := 7) u d) 2 = u 2 := by simpa using hs 2
  have hε0 : u 0 = 1 → FinLexLt ![0, 0, 0, 1, 1, 1, 1] (sftExtendBlock u d) := fun hu0 ↦
    ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), by simp [hs0, hu0]⟩
  have hα0 : u 0 = 0 → FinLexLt (sftExtendBlock u d) ![1, 1, 1, 0, 0, 0, 0] := fun hu0 ↦
    ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), by simp [hs0, hu0]⟩
  rcases Fin.exists_fin_two.mp ⟨u 0, rfl⟩ with hu0 | hu0 <;>
    rcases Fin.exists_fin_two.mp ⟨u 1, rfl⟩ with hu1 | hu1 <;>
    rcases Fin.exists_fin_two.mp ⟨u 2, rfl⟩ with hu2 | hu2
  · exact absurd ⟨hu0.trans hu1.symm, hu1.trans hu2.symm⟩ h0
  · exact ⟨⟨2, fun j hj ↦ by fin_cases j <;> simp_all, by simp [hs2, hu2]⟩, hα0 hu0⟩
  · exact ⟨⟨1, fun j hj ↦ by fin_cases j <;> simp_all, by simp [hs1, hu1]⟩, hα0 hu0⟩
  · exact ⟨⟨1, fun j hj ↦ by fin_cases j <;> simp_all, by simp [hs1, hu1]⟩, hα0 hu0⟩
  · exact ⟨hε0 hu0, ⟨1, fun j hj ↦ by fin_cases j <;> simp_all, by simp [hs1, hu1]⟩⟩
  · exact ⟨hε0 hu0, ⟨1, fun j hj ↦ by fin_cases j <;> simp_all, by simp [hs1, hu1]⟩⟩
  · exact ⟨hε0 hu0, ⟨2, fun j hj ↦ by fin_cases j <;> simp_all, by simp [hs2, hu2]⟩⟩
  · exact absurd ⟨hu0.trans hu1.symm, hu1.trans hu2.symm⟩ h0

private lemma noThreeEqual6_subset_sftEssentialVertices :
    {v : Fin 6 → Fin 2 | noThreeEqual6 v} ⊆ sftEssentialVertices 7 exampleForbidden7 := by
  refine subset_sftEssentialVertices_of_no_sinks (by omega : 2 ≤ 7) exampleForbidden7 fun u hu ↦ ?_
  let d : Fin 2 := betaCompDigit (u 5)
  let v : Fin 6 → Fin 2 := fun i ↦ if hi : i.1 < 5 then u ⟨i.1 + 1, by omega⟩ else d
  have hv : noThreeEqual6 v := by
    intro i ⟨h1, h2⟩
    rcases i with ⟨_ | _ | _ | i, hi⟩
    · exact hu 1 ⟨h1, h2⟩
    · exact hu 2 ⟨h1, h2⟩
    · exact hu 3 ⟨h1, h2⟩
    · have hi0 : i = 0 := by omega
      subst hi0
      have h2' : u 5 = betaCompDigit (u 5) := by simpa [v, d] using h2
      have hval := congr_arg Fin.val h2'; simp only [coe_betaCompDigit] at hval
      have := (u 5).2; omega
  refine ⟨v, hv, ⟨d, extend_noThreeEqual6_not_mem_forbidden u d hu⟩,
    ⟨betaCompDigit (v 5), extend_noThreeEqual6_not_mem_forbidden v (betaCompDigit (v 5)) hv⟩,
    fun i ↦ by dsimp only [v]; rw [dite_eq_left i.2],
    fun _ ↦ extend_noThreeEqual6_not_mem_forbidden u d hu⟩

/-- The sink-pruned essential vertex set of the $p = 7$ SFT graph consists of the $26$ length-$6$
binary words $v_1, \dots, v_{26}$ (lines 578–603) having no three consecutive identical symbols. -/
theorem sftEssentialVertices_exampleForbidden7_eq :
    sftEssentialVertices 7 exampleForbidden7 = {v : Fin 6 → Fin 2 | noThreeEqual6 v} := by
  ext v; simp only [Set.mem_ofPred_eq]
  exact ⟨noThreeEqual6_of_mem_sftEssentialVertices,
    fun h ↦ noThreeEqual6_subset_sftEssentialVertices h⟩

/-- The sink-pruned directed graph for $\beta^*$ has exact vertex count $26$
($v_1, \dots, v_{26}$ in lines 578–603). -/
theorem card_sftVertex_exampleForbidden7 :
    Fintype.card (SFTVertex 7 exampleForbidden7) = 26 := by
  classical
  have hcard : (Finset.univ.filter fun v : Fin 6 → Fin 2 ↦
      ∀ i : Fin 4, ¬ (v ⟨i.1, by omega⟩ = v ⟨i.1 + 1, by omega⟩ ∧
        v ⟨i.1 + 1, by omega⟩ = v ⟨i.1 + 2, by omega⟩)).card = 26 := by decide
  rw [Fintype.card_subtype, ← hcard]; congr 1; ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    sftEssentialVertices_exampleForbidden7_eq, Set.mem_ofPred_eq]; rfl

private noncomputable def sftVertexExampleEquiv :
    SFTVertex 7 exampleForbidden7 ≃ SFTVertex 7 exampleForbidden7Ceil where
  toFun u := ⟨fun i ↦ finCongr ceil_exampleBetaStar.symm (u.1 i), by
    obtain ⟨d, hd, hu⟩ := mem_sftEssentialVertices_iff.mp u.2
    refine ⟨fun n ↦ finCongr ceil_exampleBetaStar.symm (d n), fun k ↦ ?_, fun i ↦ by simp [hu i]⟩
    have hk := hd k; rw [exampleForbidden7Ceil_def, Set.mem_ofPred_eq]
    convert hk using 2 with i; simp⟩
  invFun u := ⟨fun i ↦ finCongr ceil_exampleBetaStar (u.1 i), by
    obtain ⟨d, hd, hu⟩ := mem_sftEssentialVertices_iff.mp u.2
    refine ⟨fun n ↦ finCongr ceil_exampleBetaStar (d n), fun k ↦ ?_, fun i ↦ by simp [hu i]⟩
    have hk := hd k; rw [exampleForbidden7Ceil_def, Set.mem_ofPred_eq] at hk; exact hk⟩
  left_inv u := by ext i; simp
  right_inv u := by ext i; simp

/-- Exact vertex count $26$ on the alphabet $\mathrm{Fin}\,\lceil \beta^* \rceil_+$. -/
theorem card_sftVertex_exampleForbidden7Ceil :
    Fintype.card (SFTVertex 7 exampleForbidden7Ceil) = 26 := by
  rw [← Fintype.card_congr sftVertexExampleEquiv, card_sftVertex_exampleForbidden7]

end WorkedExampleSFTAndGraph

/-! ### Section 3: Perron Root Enclosure and Hausdorff Dimension (`Example`, lines 604–606) -/

section WorkedExampleDimension

private lemma map_ofReal_pow_local {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (k : ℕ) : (A.map Complex.ofReal) ^ k = (A ^ k).map Complex.ofReal := by
  induction k with
  | zero => ext i j; by_cases h : i = j <;> simp [h]
  | succ k ih => rw [pow_succ, pow_succ, ih]; ext i j; simp [Matrix.mul_apply]

private lemma sum_nnnorm_map_ofReal {κ : Type*} [Fintype κ] (M : Matrix κ κ ℝ)
    (hM : ∀ a b, 0 ≤ M a b) (a : κ) :
    ∑ b : κ, (‖(M.map Complex.ofReal) a b‖₊ : ℝ) = ∑ b : κ, M a b :=
  Finset.sum_congr rfl fun b _ ↦ by
    rw [coe_nnNorm, Matrix.map_apply, Complex.norm_real, Real.norm_of_nonneg (hM a b)]

private lemma perronRoot_le_of_pow_linfty_le {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₂ ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) (C : ℝ)
    (hrow : ∀ (k : ℕ) (i : ι₁), ∃ i' : ι₂, ∑ j : ι₁, (A ^ k) i j ≤ C * ∑ j : ι₂, (B ^ k) i' j) :
    Matrix.perronRoot A ≤ Matrix.perronRoot B := by
  rcases isEmpty_or_nonempty ι₁ with hemp | ⟨⟨i₀⟩⟩
  · simp [Matrix.perronRoot_def]
  · obtain ⟨i'₀, h0⟩ := hrow 0 i₀
    have hC0 : 0 ≤ C := by simp [Matrix.one_apply] at h0; linarith
    let _ : NormedRing (Matrix ι₁ ι₁ ℂ) := Matrix.linftyOpNormedRing
    let _ : NormedRing (Matrix ι₂ ι₂ ℂ) := Matrix.linftyOpNormedRing
    rw [Matrix.perronRoot_eq_gelfandRadius, Matrix.perronRoot_eq_gelfandRadius]
    refine gelfandRadius_le_of_norm_pow_le C fun k ↦ ?_
    rw [map_ofReal_pow_local, map_ofReal_pow_local, Matrix.linfty_opNorm_def,
      Matrix.linfty_opNorm_def, ← Real.coe_toNNReal C hC0, ← NNReal.coe_mul, NNReal.coe_le_coe]
    refine Finset.sup_le fun i _ ↦ ?_
    obtain ⟨i', hi'⟩ := hrow k i
    have hle_i : (∑ j : ι₁, ‖((A ^ k).map Complex.ofReal) i j‖₊) ≤
        Real.toNNReal C * (∑ j : ι₂, ‖((B ^ k).map Complex.ofReal) i' j‖₊) := by
      rw [← NNReal.coe_le_coe, NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_sum,
        Real.coe_toNNReal C hC0, sum_nnnorm_map_ofReal _ (Matrix.pow_apply_nonneg hA k),
        sum_nnnorm_map_ofReal _ (Matrix.pow_apply_nonneg hB k)]; exact hi'
    exact hle_i.trans (mul_le_mul_of_nonneg_left
      (Finset.le_sup (f := fun i ↦ ∑ j : ι₂, ‖((B ^ k).map Complex.ofReal) i j‖₊)
        (Finset.mem_univ i')) (NNReal.coe_nonneg _))

private noncomputable def diagSimMatrix {ι : Type*} (w : ι → ℝ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ (w i)⁻¹ * A i j * w j

private lemma diagSimMatrix_pow {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → ℝ}
    (hw : ∀ i, w i ≠ 0) (A : Matrix ι ι ℝ) (k : ℕ) :
    (diagSimMatrix w A) ^ k = diagSimMatrix w (A ^ k) := by
  induction k with
  | zero =>
    ext i j; by_cases h : i = j
    · subst h; simp [diagSimMatrix, inv_mul_cancel₀ (hw i)]
    · simp [diagSimMatrix, h]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]; ext i j
    simp only [diagSimMatrix, Matrix.mul_apply, Matrix.of_apply]
    have hterm : ∀ l : ι, ((w i)⁻¹ * (A ^ k) i l * w l) * ((w l)⁻¹ * A l j * w j) =
        (w i)⁻¹ * (((A ^ k) i l * A l j) * w j) := fun l ↦ by
      have hwl : w l * (w l)⁻¹ = 1 := mul_inv_cancel₀ (hw l)
      calc ((w i)⁻¹ * (A ^ k) i l * w l) * ((w l)⁻¹ * A l j * w j)
          = (w i)⁻¹ * (A ^ k) i l * (w l * (w l)⁻¹) * A l j * w j := by ring
        _ = (w i)⁻¹ * (((A ^ k) i l * A l j) * w j) := by rw [hwl]; ring
    simp_rw [hterm]; rw [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]

private lemma perronRoot_diagSimMatrix_eq {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j) :
    Matrix.perronRoot (diagSimMatrix w A) = Matrix.perronRoot A := by
  classical
  have hw_ne : ∀ i, w i ≠ 0 := fun i ↦ (hw i).ne'
  rcases isEmpty_or_nonempty ι with hemp | hne
  · simp [Matrix.perronRoot_def]
  · let wmax : ℝ := Finset.univ.sup' Finset.univ_nonempty w
    let wmin : ℝ := Finset.univ.inf' Finset.univ_nonempty w
    have hwmax_pos : 0 < wmax := (Finset.lt_sup'_iff Finset.univ_nonempty).mpr
      ⟨Classical.arbitrary ι, Finset.mem_univ _, hw _⟩
    have hwmin_pos : 0 < wmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hw i
    have hB_nn : ∀ i j, 0 ≤ diagSimMatrix w A i j := fun i j ↦
      mul_nonneg (mul_nonneg (inv_nonneg.mpr (hw i).le) (hA i j)) (hw j).le
    refine le_antisymm
      (perronRoot_le_of_pow_linfty_le hB_nn hA (wmax / wmin) fun k i ↦ ⟨i, ?_⟩)
      (perronRoot_le_of_pow_linfty_le hA hB_nn (wmax / wmin) fun k i ↦ ⟨i, ?_⟩)
    · rw [diagSimMatrix_pow hw_ne, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      dsimp only [diagSimMatrix, Matrix.of_apply]
      have hAk : 0 ≤ (A ^ k) i j := Matrix.pow_apply_nonneg hA k i j
      calc (w i)⁻¹ * (A ^ k) i j * w j
          ≤ wmin⁻¹ * (A ^ k) i j * wmax := mul_le_mul
            (mul_le_mul_of_nonneg_right (inv_anti₀ hwmin_pos (Finset.inf'_le w (Finset.mem_univ i)))
              hAk) (Finset.le_sup' w (Finset.mem_univ j)) (hw j).le
            (mul_nonneg (inv_nonneg.mpr hwmin_pos.le) hAk)
        _ = (wmax / wmin) * (A ^ k) i j := by ring
    · rw [diagSimMatrix_pow hw_ne, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      dsimp only [diagSimMatrix, Matrix.of_apply]
      have hAk : 0 ≤ (A ^ k) i j := Matrix.pow_apply_nonneg hA k i j
      have hratio : w i * (w j)⁻¹ ≤ wmax * wmin⁻¹ := mul_le_mul
        (Finset.le_sup' w (Finset.mem_univ i))
        (inv_anti₀ hwmin_pos (Finset.inf'_le w (Finset.mem_univ j)))
        (inv_nonneg.mpr (hw j).le) hwmax_pos.le
      have hterm_nn : 0 ≤ (w i)⁻¹ * (A ^ k) i j * w j :=
        mul_nonneg (mul_nonneg (inv_nonneg.mpr (hw i).le) hAk) (hw j).le
      calc (A ^ k) i j = (w i * (w j)⁻¹) * ((w i)⁻¹ * (A ^ k) i j * w j) := by
            have h1 := mul_inv_cancel₀ (hw_ne i); have h2 := inv_mul_cancel₀ (hw_ne j)
            calc (A ^ k) i j
                = (w i * (w i)⁻¹) * (A ^ k) i j * ((w j)⁻¹ * w j) := by rw [h1, h2]; ring
              _ = (w i * (w j)⁻¹) * ((w i)⁻¹ * (A ^ k) i j * w j) := by ring
        _ ≤ (wmax * wmin⁻¹) * ((w i)⁻¹ * (A ^ k) i j * w j) :=
            mul_le_mul_of_nonneg_right hratio hterm_nn
        _ = (wmax / wmin) * ((w i)⁻¹ * (A ^ k) i j * w j) := by rw [div_eq_mul_inv]

private noncomputable def exampleVertexWeight (u : SFTVertex 7 exampleForbidden7) : ℝ :=
  if u.1 4 = u.1 5 then 21 else 34

private lemma exampleVertexWeight_pos (u : SFTVertex 7 exampleForbidden7) :
    0 < exampleVertexWeight u := by dsimp only [exampleVertexWeight]; split_ifs <;> norm_num

private def shiftAppend6 (u : Fin 6 → Fin 2) (d : Fin 2) : Fin 6 → Fin 2 :=
  fun i ↦ if hi : i.1 < 5 then u ⟨i.1 + 1, by omega⟩ else d

private lemma shiftAppend6_ext {u v : Fin 6 → Fin 2} {d : Fin 2}
    (hov : ∀ i : Fin 5, u ⟨i.1 + 1, by omega⟩ = v ⟨i.1, by omega⟩) (h5 : v 5 = d) :
    v = shiftAppend6 u d := by
  funext ⟨i, hi⟩
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt5 | rfl
  · dsimp only [shiftAppend6]; rw [dite_eq_left hlt5]; exact (hov ⟨i, hlt5⟩).symm
  · dsimp only [shiftAppend6]; rw [dite_eq_right (Nat.not_lt_of_ge le_rfl)]; exact h5

private lemma exampleGraph_outgoing_structure (u : SFTVertex 7 exampleForbidden7) :
    (u.1 4 = u.1 5 → ∃! v : SFTVertex 7 exampleForbidden7,
      (u, v) ∈ sftGraphEdges 7 exampleForbidden7 ∧ v.1 4 ≠ v.1 5) ∧
    (u.1 4 ≠ u.1 5 → ∃ v₁ v₂ : SFTVertex 7 exampleForbidden7,
      v₁ ≠ v₂ ∧ v₁.1 4 = v₁.1 5 ∧ v₂.1 4 ≠ v₂.1 5 ∧
      ∀ v : SFTVertex 7 exampleForbidden7,
        (u, v) ∈ sftGraphEdges 7 exampleForbidden7 ↔ v = v₁ ∨ v = v₂) := by
  have hu_nt : noThreeEqual6 u.1 := noThreeEqual6_of_mem_sftEssentialVertices u.2
  have hshift_nt : ∀ d : Fin 2, d ≠ u.1 5 ∨ u.1 4 ≠ u.1 5 →
      noThreeEqual6 (shiftAppend6 u.1 d) := by
    intro d hd i ⟨h1, h2⟩
    rcases i with ⟨_ | _ | _ | i, hi⟩
    · exact hu_nt 1 ⟨h1, h2⟩
    · exact hu_nt 2 ⟨h1, h2⟩
    · exact hu_nt 3 ⟨h1, h2⟩
    · have hi0 : i = 0 := by omega
      subst hi0
      rcases hd with hne5 | hne45
      · exact hne5 h2.symm
      · exact hne45 h1
  have hcomp_eq : ∀ {a b : Fin 2}, b ≠ a → b = betaCompDigit a := fun {a b} hne ↦ by
    rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl <;>
      first | exact absurd rfl hne | decide
  let d₂ : Fin 2 := betaCompDigit (u.1 5)
  have hd₂_ne : d₂ ≠ u.1 5 := fun h ↦ by
    have hv := congr_arg Fin.val h; simp [d₂] at hv; have := (u.1 5).2; omega
  have hedge_of : ∀ (w : SFTVertex 7 exampleForbidden7) (d : Fin 2),
      w.1 = shiftAppend6 u.1 d → (u, w) ∈ sftGraphEdges 7 exampleForbidden7 := fun w d hw ↦
    (mem_sftGraphEdges_iff_of_two_le (by omega)).mpr
      ⟨fun i ↦ by rw [hw]; dsimp [shiftAppend6]; rw [dite_eq_left i.2],
        extend_noThreeEqual6_not_mem_forbidden u.1 (w.1 5) hu_nt⟩
  let v₂ : SFTVertex 7 exampleForbidden7 :=
    ⟨shiftAppend6 u.1 d₂, noThreeEqual6_subset_sftEssentialVertices (hshift_nt d₂ (Or.inl hd₂_ne))⟩
  refine ⟨fun heq45 ↦ ⟨v₂, ⟨hedge_of v₂ d₂ rfl, hd₂_ne.symm⟩, fun v ⟨huv, _⟩ ↦ ?_⟩, fun hne45 ↦ ?_⟩
  · rw [mem_sftGraphEdges_iff_of_two_le (by omega)] at huv
    have hv5_ne : v.1 5 ≠ u.1 5 := fun h5 ↦ noThreeEqual6_of_mem_sftEssentialVertices v.2 3
      ⟨(huv.1 3).symm.trans (heq45.trans (huv.1 4)), (huv.1 4).symm.trans h5.symm⟩
    exact Subtype.ext (shiftAppend6_ext huv.1 (hcomp_eq hv5_ne))
  · let v₁ : SFTVertex 7 exampleForbidden7 :=
      ⟨shiftAppend6 u.1 (u.1 5),
        noThreeEqual6_subset_sftEssentialVertices (hshift_nt (u.1 5) (Or.inr hne45))⟩
    refine ⟨v₁, v₂, fun heq ↦ hd₂_ne (congr_fun (congr_arg Subtype.val heq) 5).symm,
      rfl, hd₂_ne.symm, fun v ↦ ?_⟩
    rw [mem_sftGraphEdges_iff_of_two_le (by omega)]; constructor
    · rintro ⟨hov, _⟩
      rcases eq_or_ne (v.1 5) (u.1 5) with h5 | h5
      · exact Or.inl (Subtype.ext (shiftAppend6_ext hov h5))
      · exact Or.inr (Subtype.ext (shiftAppend6_ext hov (hcomp_eq h5)))
    · rintro (rfl | rfl)
      · exact (mem_sftGraphEdges_iff_of_two_le (by omega)).mp (hedge_of v₁ (u.1 5) rfl)
      · exact (mem_sftGraphEdges_iff_of_two_le (by omega)).mp (hedge_of v₂ d₂ rfl)

private lemma gdZeroOneAdjMatrix_nonneg {V : Type*} (E : Set (V × V)) (u v : V) :
    0 ≤ gdZeroOneAdjMatrix E u v := by
  rw [gdZeroOneAdjMatrix_def, Matrix.of_apply]; split_ifs <;> norm_num

/-- Rigorous enclosure $55 / 34 \le \lambda < 162 / 100$ for the Perron root $\lambda$ of the
$26 \times 26$ adjacency matrix of the worked example. -/
theorem perronRoot_exampleForbidden7_bounds :
    55 / 34 ≤ Matrix.perronRoot (gdZeroOneAdjMatrix (sftGraphEdges 7 exampleForbidden7)) ∧
      Matrix.perronRoot (gdZeroOneAdjMatrix (sftGraphEdges 7 exampleForbidden7)) < 162 / 100 := by
  classical
  let A := gdZeroOneAdjMatrix (sftGraphEdges 7 exampleForbidden7)
  let B := diagSimMatrix exampleVertexWeight A
  have hA_nn : ∀ i j, 0 ≤ A i j := gdZeroOneAdjMatrix_nonneg _
  have hB_nn : ∀ i j, 0 ≤ B i j := fun i j ↦
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (exampleVertexWeight_pos i).le) (hA_nn i j))
      (exampleVertexWeight_pos j).le
  have _ : Nonempty (SFTVertex 7 exampleForbidden7) := by
    rw [← Fintype.card_pos_iff, card_sftVertex_exampleForbidden7]; norm_num
  have hB_zero : ∀ u v, (u, v) ∉ sftGraphEdges 7 exampleForbidden7 → B u v = 0 :=
    fun u v hnot ↦ by simp only [B, A, diagSimMatrix, gdZeroOneAdjMatrix_def, Matrix.of_apply,
      ite_eq_right hnot]; ring
  have hrow : ∀ u : SFTVertex 7 exampleForbidden7,
      ∑ v : SFTVertex 7 exampleForbidden7, B u v =
        if u.1 4 = u.1 5 then 34 / 21 else 55 / 34 := by
    intro u; by_cases heq45 : u.1 4 = u.1 5
    · rw [ite_eq_left heq45]
      obtain ⟨v₀, ⟨huv₀, hv₀_ne⟩, hv₀_uniq⟩ := (exampleGraph_outgoing_structure u).1 heq45
      have hsum : ∑ v : SFTVertex 7 exampleForbidden7, B u v = B u v₀ := by
        refine Finset.sum_eq_single v₀ (fun v _ hne ↦ hB_zero u v fun huv ↦ ?_)
          (fun h ↦ absurd (Finset.mem_univ v₀) h)
        by_cases hv45 : v.1 4 = v.1 5
        · rw [mem_sftGraphEdges_iff_of_two_le (by omega)] at huv
          exact noThreeEqual6_of_mem_sftEssentialVertices v.2 3
            ⟨(huv.1 3).symm.trans (heq45.trans (huv.1 4)), hv45⟩
        · exact hne (hv₀_uniq v ⟨huv, hv45⟩)
      rw [hsum]; simp only [B, A, diagSimMatrix, gdZeroOneAdjMatrix_def, Matrix.of_apply,
        ite_eq_left huv₀, exampleVertexWeight, ite_eq_left heq45, ite_eq_right hv₀_ne]; norm_num
    · rw [ite_eq_right heq45]
      obtain ⟨v₁, v₂, hv12, hv₁_eq, hv₂_ne, hv_iff⟩ := (exampleGraph_outgoing_structure u).2 heq45
      have hsum : ∑ v : SFTVertex 7 exampleForbidden7, B u v = B u v₁ + B u v₂ := by
        rw [← Finset.sum_pair hv12]
        refine (Finset.sum_subset (Finset.subset_univ _) fun v _ hv_not ↦ ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv_not
        exact hB_zero u v (by rw [hv_iff]; tauto)
      rw [hsum]
      have huv₁ : (u, v₁) ∈ sftGraphEdges 7 exampleForbidden7 := (hv_iff v₁).mpr (Or.inl rfl)
      have huv₂ : (u, v₂) ∈ sftGraphEdges 7 exampleForbidden7 := (hv_iff v₂).mpr (Or.inr rfl)
      simp only [B, A, diagSimMatrix, gdZeroOneAdjMatrix_def, Matrix.of_apply,
        ite_eq_left huv₁, ite_eq_left huv₂, exampleVertexWeight, ite_eq_right heq45,
        ite_eq_left hv₁_eq, ite_eq_right hv₂_ne]; norm_num
  rw [← perronRoot_diagSimMatrix_eq exampleVertexWeight_pos A hA_nn]
  refine ⟨Matrix.le_perronRoot_of_le_rowSum hB_nn (by norm_num) fun u ↦ ?_, ?_⟩
  · rw [hrow u]; split_ifs <;> norm_num
  · simpa using Matrix.perronRoot_lt_of_pow_rowSum_lt hB_nn Nat.one_pos fun u ↦ by
      rw [pow_one, hrow u]; split_ifs <;> norm_num

private lemma perronRoot_exampleForbidden7Ceil_eq :
    Matrix.perronRoot (gdZeroOneAdjMatrix (sftGraphEdges 7 exampleForbidden7Ceil)) =
      Matrix.perronRoot (gdZeroOneAdjMatrix (sftGraphEdges 7 exampleForbidden7)) := by
  classical
  let e := sftVertexExampleEquiv
  let A₁ := gdZeroOneAdjMatrix (sftGraphEdges 7 exampleForbidden7Ceil)
  let A₂ := gdZeroOneAdjMatrix (sftGraphEdges 7 exampleForbidden7)
  have hrel : ∀ u v : SFTVertex 7 exampleForbidden7Ceil,
      (u, v) ∈ sftGraphEdges 7 exampleForbidden7Ceil ↔
        (e.symm u, e.symm v) ∈ sftGraphEdges 7 exampleForbidden7 := by
    intro u v
    rw [mem_sftGraphEdges_iff_of_two_le (by omega), mem_sftGraphEdges_iff_of_two_le (by omega)]
    refine and_congr (forall_congr' fun i ↦ by simp [e, sftVertexExampleEquiv]) ?_
    simp only [exampleForbidden7Ceil_def, Set.mem_ofPred_eq, not_iff_not]
    refine iff_of_eq (congrArg (· ∈ exampleForbidden7) ?_)
    funext ⟨i, hi⟩; rw [sftExtendBlock_def, sftExtendBlock_def]; dsimp [e, sftVertexExampleEquiv]
    split_ifs <;> rfl
  have hpow : ∀ k : ℕ, ∀ u v : SFTVertex 7 exampleForbidden7Ceil,
      (A₁ ^ k) u v = (A₂ ^ k) (e.symm u) (e.symm v) := by
    intro k; induction k with
    | zero =>
      intro u v; by_cases h : u = v
      · subst h; simp
      · have h' : e.symm u ≠ e.symm v := fun heq ↦ h (e.symm.injective heq); simp [h, h']
    | succ k ih =>
      intro u v; rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_equiv e.symm (fun _ ↦ by simp) fun w _ ↦ ?_
      rw [ih u w]; congr 1; dsimp only [A₁, A₂]
      rw [gdZeroOneAdjMatrix_def, gdZeroOneAdjMatrix_def, Matrix.of_apply, Matrix.of_apply]
      by_cases hedge : (w, v) ∈ sftGraphEdges 7 exampleForbidden7Ceil
      · rw [ite_eq_left hedge, ite_eq_left ((hrel w v).mp hedge)]
      · rw [ite_eq_right hedge, ite_eq_right fun h ↦ hedge ((hrel w v).mpr h)]
  refine le_antisymm
    (perronRoot_le_of_pow_linfty_le (gdZeroOneAdjMatrix_nonneg _) (gdZeroOneAdjMatrix_nonneg _) 1
      fun k u ↦ ⟨e.symm u, by
        rw [one_mul]; exact le_of_eq (Finset.sum_equiv e.symm (fun _ ↦ by simp)
          fun v _ ↦ hpow k u v)⟩)
    (perronRoot_le_of_pow_linfty_le (gdZeroOneAdjMatrix_nonneg _) (gdZeroOneAdjMatrix_nonneg _) 1
      fun k u ↦ ⟨e u, by
        rw [one_mul]; refine le_of_eq (Finset.sum_equiv e (fun _ ↦ by simp) fun v _ ↦ ?_)
        simpa using (hpow k (e u) (e v)).symm⟩)

/-- Exact Hausdorff dimension formula $\dim_H(U_{\beta^*}) = \log \lambda / \log \beta^*$ for the
core univoque set of the worked example. -/
theorem dimH_betaCoreUnivoqueSet_exampleBetaStar :
    dimH (betaCoreUnivoqueSet exampleBetaStar) =
      ENNReal.ofReal
        (Real.log (Matrix.perronRoot (gdZeroOneAdjMatrix (sftGraphEdges 7 exampleForbidden7))) /
          Real.log exampleBetaStar) := by
  have hβ1 : 1 < exampleBetaStar := exampleBetaStar_mem_Ioo.1
  have _ : NeZero ⌈exampleBetaStar⌉₊ := neZero_ceil_of_one_lt hβ1
  have hne : (blockAvoidSet 7 exampleForbidden7Ceil).Nonempty :=
    (nonempty_sftVertex_iff exampleForbidden7Ceil).mp
      (Fintype.card_pos_iff.mp (by rw [card_sftVertex_exampleForbidden7Ceil]; norm_num))
  rw [← image_simProj_blockAvoidSet_exampleForbidden7Ceil_eq,
    dimH_image_simProj_blockAvoidSet_homogeneous hβ1 (fun _ ↦ by simp [betaRatio_apply, one_div])
      (attractorSet_betaIFS hβ1) (by omega : 2 ≤ 7)
      blockAvoidSet_exampleForbidden7Ceil_subset_uniqueCodingSet hne,
    perronRoot_exampleForbidden7Ceil_eq]

/-- Exact Hausdorff dimension formula $\dim_H(U) = \log \lambda / \log \beta^*$ for the full
univoque set of the worked example. -/
theorem dimH_betaUnivoqueSet_exampleBetaStar :
    dimH (betaUnivoqueSet exampleBetaStar) =
      ENNReal.ofReal
        (Real.log (Matrix.perronRoot (gdZeroOneAdjMatrix (sftGraphEdges 7 exampleForbidden7))) /
          Real.log exampleBetaStar) := by
  rw [dimH_betaUnivoqueSet_eq_core exampleBetaStar_mem_Ioo.1,
    dimH_betaCoreUnivoqueSet_exampleBetaStar]

/-- Rigorous numerical enclosure $0.78 < \dim_H(U_{\beta^*}) < 0.80$ matching Section 6
($\dim_H(U_{\beta^*}) \approx 0.79$, line 605). -/
theorem dimH_exampleBetaStar_bounds :
    78 / 100 <
      Real.log (Matrix.perronRoot (gdZeroOneAdjMatrix (sftGraphEdges 7 exampleForbidden7))) /
        Real.log exampleBetaStar ∧
    Real.log (Matrix.perronRoot (gdZeroOneAdjMatrix (sftGraphEdges 7 exampleForbidden7))) /
      Real.log exampleBetaStar < 80 / 100 := by
  have hβ_lo := exampleBetaStar_bounds_fine.1; have hβ_hi := exampleBetaStar_bounds_fine.2
  have hlogβ_pos : 0 < Real.log exampleBetaStar := Real.log_pos (by linarith)
  have hlogβ_lo := Real.log_lt_log (by norm_num : (0 : ℝ) < 1848 / 1000) hβ_lo
  have hlogβ_hi := Real.log_lt_log (by linarith) hβ_hi
  have hlogLam_lo := Real.log_le_log (by norm_num : (0 : ℝ) < 55 / 34)
    perronRoot_exampleForbidden7_bounds.1
  have hlogLam_hi := Real.log_lt_log (by linarith [perronRoot_exampleForbidden7_bounds.1])
    perronRoot_exampleForbidden7_bounds.2
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hlogβ_pos]
    have hpow := Real.log_lt_log (by positivity)
      (by norm_num : (1849 / 1000 : ℝ) ^ 39 < (55 / 34 : ℝ) ^ 50)
    simp only [Real.log_pow, Nat.cast_ofNat] at hpow
    have h1 := mul_lt_mul_of_pos_left hlogβ_hi (by norm_num : (0 : ℝ) < 78 / 100); linarith
  · rw [div_lt_iff₀ hlogβ_pos]
    have hpow := Real.log_lt_log (by positivity)
      (by norm_num : (162 / 100 : ℝ) ^ 5 < (1848 / 1000 : ℝ) ^ 4)
    simp only [Real.log_pow, Nat.cast_ofNat] at hpow
    have h1 := mul_lt_mul_of_pos_left hlogβ_lo (by norm_num : (0 : ℝ) < 80 / 100); linarith

end WorkedExampleDimension

/-! ### Section 4: Higher-Dimensional Contracting Similarity Extension (Remark 3.4 & Section 7) -/

section HigherDimensionalSFT

variable {d m : ℕ} {r : Fin m → ℝ}
  {f : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- The compact Hutchinson attractor $K \subseteq \mathbb{R}^d$ of a finite contracting similarity
IFS on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def higherDimAttractorSet [NeZero m]
    (hf : ∀ j : Fin m, Dynamics.IsContractingSimilarity (r j) (f j)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  ((Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hf).attractor :
    Set (EuclideanSpace ℝ (Fin d)))

lemma higherDimAttractorSet_def [NeZero m]
    (hf : ∀ j : Fin m, Dynamics.IsContractingSimilarity (r j) (f j)) :
    higherDimAttractorSet hf = ((Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity
      hf).attractor : Set (EuclideanSpace ℝ (Fin d))) := rfl

/-- The canonical symbolic coding projection $\pi : (\mathrm{Fin}\,m)^{\mathbb{N}} \to K \subseteq
\mathbb{R}^d$ of a finite contracting similarity IFS. -/
noncomputable def higherDimCodingMap [NeZero m]
    (hf : ∀ j : Fin m, Dynamics.IsContractingSimilarity (r j) (f j)) (ω : ℕ → Fin m) :
    EuclideanSpace ℝ (Fin d) :=
  (Dynamics.existsUnique_codingMap
    (Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hf)).choose ω

/-- `higherDimCodingMap hf` satisfies the symbolic coding map axioms for `(f, higherDimAttractorSet
hf)`. -/
theorem isCodingMap_higherDimCodingMap [NeZero m]
    (hf : ∀ j : Fin m, Dynamics.IsContractingSimilarity (r j) (f j)) :
    Dynamics.IsCodingMap f (higherDimAttractorSet hf) (higherDimCodingMap hf) :=
  (Dynamics.existsUnique_codingMap
    (Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hf)).choose_spec.1

/-- The higher-dimensional univoque set $U \subseteq K \subseteq \mathbb{R}^d$ of points admitting a
unique symbolic coding. -/
noncomputable def higherDimUnivoqueSet [NeZero m]
    (hf : ∀ j : Fin m, Dynamics.IsContractingSimilarity (r j) (f j)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ higherDimAttractorSet hf | ∃! ω : ℕ → Fin m, higherDimCodingMap hf ω = x}

lemma higherDimUnivoqueSet_def [NeZero m]
    (hf : ∀ j : Fin m, Dynamics.IsContractingSimilarity (r j) (f j)) :
    higherDimUnivoqueSet hf =
      {x ∈ higherDimAttractorSet hf | ∃! ω : ℕ → Fin m, higherDimCodingMap hf ω = x} := rfl

/-- The higher-dimensional unique coding space $\widetilde{U} = \pi^{-1}(U) \subseteq
(\mathrm{Fin}\,m)^{\mathbb{N}}$. -/
noncomputable def higherDimUniqueCodingSet [NeZero m]
    (hf : ∀ j : Fin m, Dynamics.IsContractingSimilarity (r j) (f j)) : Set (ℕ → Fin m) :=
  higherDimCodingMap hf ⁻¹' higherDimUnivoqueSet hf

lemma higherDimUniqueCodingSet_def [NeZero m]
    (hf : ∀ j : Fin m, Dynamics.IsContractingSimilarity (r j) (f j)) :
    higherDimUniqueCodingSet hf = higherDimCodingMap hf ⁻¹' higherDimUnivoqueSet hf := rfl

@[simp, grind =]
lemma mem_higherDimUniqueCodingSet_iff [NeZero m]
    (hf : ∀ j : Fin m, Dynamics.IsContractingSimilarity (r j) (f j)) {ω : ℕ → Fin m} :
    ω ∈ higherDimUniqueCodingSet hf ↔
      ∀ ω' : ℕ → Fin m, higherDimCodingMap hf ω' = higherDimCodingMap hf ω → ω' = ω := by
  rw [higherDimUniqueCodingSet_def, mem_preimage, higherDimUnivoqueSet_def, mem_sep_iff]
  refine ⟨fun ⟨_, _, _, huniq⟩ ω' hω' ↦ (huniq ω' hω').trans (huniq ω rfl).symm,
    fun h ↦ ⟨(isCodingMap_higherDimCodingMap hf).mem_attractor ω, ω, rfl, h⟩⟩

/-- The higher-dimensional switch locus $\bigcup_{i \ne j} (f_i(K) \cap f_j(K)) \subseteq
\mathbb{R}^d$. -/
noncomputable def higherDimSwitchLocus [NeZero m]
    (hf : ∀ j : Fin m, Dynamics.IsContractingSimilarity (r j) (f j)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Dynamics.criticalOverlap f (higherDimAttractorSet hf)

lemma higherDimSwitchLocus_def [NeZero m]
    (hf : ∀ j : Fin m, Dynamics.IsContractingSimilarity (r j) (f j)) :
    higherDimSwitchLocus hf = Dynamics.criticalOverlap f (higherDimAttractorSet hf) := rfl

/-- Any contracting similarity on `EuclideanSpace ℝ (Fin d)` is a homeomorphism (via orthogonal
decomposition $S(x) = S(0) + r T(x)$ with $T \in O(d)$). -/
noncomputable def similarityHomeomorph {r₀ : ℝ}
    {S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : Dynamics.IsContractingSimilarity r₀ S) :
    EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) := by
  have hr0 : 0 < r₀ := h.pos; have hr_ne : r₀ ≠ 0 := hr0.ne'
  let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ r₀⁻¹ • (S x - S 0)
  have hT_dist : ∀ x y, dist (T x) (T y) = dist x y := fun x y ↦ by
    dsimp only [T]; rw [dist_eq_norm, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le), ← dist_eq_norm, h.dist_eq,
      inv_mul_cancel_left₀ hr_ne, dist_eq_norm]
  have hT_norm : ∀ x, ‖T x‖ = ‖x‖ := fun x ↦ by simpa [T, dist_zero_right] using hT_dist x 0
  have hT_inner : ∀ x y, inner ℝ (T x) (T y) = inner ℝ x y := fun x y ↦ by
    have hsq1 := norm_sub_sq_real (T x) (T y); have hsq2 := norm_sub_sq_real x y
    have hdn : ‖T x - T y‖ = ‖x - y‖ := by simpa [dist_eq_norm] using hT_dist x y
    rw [hdn, hT_norm x, hT_norm y] at hsq1; linarith
  let linT : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := T, norm_map' := hT_norm
      map_add' := fun x y ↦ by
        rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
        simp only [norm_sub_sq_real, norm_add_sq_real, inner_add_left, inner_add_right, hT_norm,
          hT_inner, real_inner_self_eq_norm_sq, real_inner_comm y x]; ring
      map_smul' := fun c x ↦ by
        rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
        simp only [RingHom.id_apply, norm_sub_sq_real, hT_norm, norm_smul, Real.norm_eq_abs,
          inner_smul_left, inner_smul_right, RCLike.conj_to_real, hT_inner,
          real_inner_self_eq_norm_sq]
        rw [mul_pow, sq_abs]; ring }
  let e := ((linT.toLinearIsometryEquiv rfl).toHomeomorph.trans
    (Homeomorph.smulOfNeZero r₀ hr_ne)).trans (Homeomorph.addLeft (S 0))
  have he_eq : ∀ x, e x = S x := fun x ↦ by
    change S 0 + r₀ • T x = S x; dsimp only [T]
    rw [smul_smul, mul_inv_cancel₀ hr_ne, one_smul, add_sub_cancel]
  exact Homeomorph.mk ⟨S, e.symm, fun x ↦ by rw [← he_eq]; exact e.symm_apply_apply x,
    fun y ↦ by rw [← he_eq]; exact e.apply_symm_apply y⟩
    (by convert e.continuous using 1; exact (funext he_eq).symm) e.symm.continuous

/-- The inverse similarity branch $T_j = f_j^{-1}$ on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def higherDimInvBranch
    (hf : ∀ j : Fin m, Dynamics.IsContractingSimilarity (r j) (f j)) (j : Fin m) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  (similarityHomeomorph (hf j)).symm

/-- Finite-word inverse branch iterate $T_{w_1 \dots w_n}(x) = T_{w_n} \circ \cdots \circ
T_{w_1}(x)$ on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def higherDimInvWordMap
    (hf : ∀ j : Fin m, Dynamics.IsContractingSimilarity (r j) (f j))
    (w : List (Fin m)) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  w.foldl (fun y j ↦ higherDimInvBranch hf j y) x

lemma higherDimInvWordMap_def (hf : ∀ j : Fin m, Dynamics.IsContractingSimilarity (r j) (f j))
    (w : List (Fin m)) (x : EuclideanSpace ℝ (Fin d)) :
    higherDimInvWordMap hf w x = w.foldl (fun y j ↦ higherDimInvBranch hf j y) x := rfl

@[simp, grind =] lemma higherDimInvWordMap_nil
    (hf : ∀ j : Fin m, Dynamics.IsContractingSimilarity (r j) (f j))
    (x : EuclideanSpace ℝ (Fin d)) : higherDimInvWordMap hf [] x = x := rfl

@[simp, grind =] lemma higherDimInvWordMap_cons
    (hf : ∀ j : Fin m, Dynamics.IsContractingSimilarity (r j) (f j))
    (j : Fin m) (w : List (Fin m)) (x : EuclideanSpace ℝ (Fin d)) :
    higherDimInvWordMap hf (j :: w) x = higherDimInvWordMap hf w (higherDimInvBranch hf j x) := rfl

@[simp, grind =] lemma higherDimInvWordMap_wordMap
    (hf : ∀ j : Fin m, Dynamics.IsContractingSimilarity (r j) (f j))
    (w : List (Fin m)) (x : EuclideanSpace ℝ (Fin d)) :
    higherDimInvWordMap hf w (Dynamics.wordMap f w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons j u ih =>
    rw [Dynamics.wordMap_cons, Function.comp_apply, higherDimInvWordMap_cons,
      show higherDimInvBranch hf j (f j (Dynamics.wordMap f u x)) = Dynamics.wordMap f u x from
        (similarityHomeomorph (hf j)).symm_apply_apply _, ih]

private lemma wordMap_higherDimInvWordMap
    (hf : ∀ j : Fin m, Dynamics.IsContractingSimilarity (r j) (f j))
    (w : List (Fin m)) (x : EuclideanSpace ℝ (Fin d)) :
    Dynamics.wordMap f w (higherDimInvWordMap hf w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons a u ih =>
    rw [Dynamics.wordMap_cons, Function.comp_apply, higherDimInvWordMap_cons, ih]
    exact (similarityHomeomorph (hf a)).apply_symm_apply x

@[fun_prop] theorem continuous_higherDimInvWordMap
    (hf : ∀ j : Fin m, Dynamics.IsContractingSimilarity (r j) (f j))
    (w : List (Fin m)) : Continuous (higherDimInvWordMap hf w) := by
  induction w with
  | nil => exact continuous_id
  | cons j u ih => exact ih.comp (similarityHomeomorph (hf j)).continuous_symm

private lemma isCompact_higherDimAttractorSet [NeZero m]
    (hf : ∀ j : Fin m, Dynamics.IsContractingSimilarity (r j) (f j)) :
    IsCompact (higherDimAttractorSet hf) :=
  (Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hf).attractor.isCompact

private lemma isCompact_higherDimSwitchLocus [NeZero m]
    (hf : ∀ j : Fin m, Dynamics.IsContractingSimilarity (r j) (f j)) :
    IsCompact (higherDimSwitchLocus hf) := by
  rw [higherDimSwitchLocus_def, Dynamics.criticalOverlap_def]
  exact isCompact_iUnion fun i ↦ isCompact_iUnion fun j ↦ isCompact_iUnion fun _ ↦
    ((isCompact_higherDimAttractorSet hf).image (hf i).continuous).inter
      ((isCompact_higherDimAttractorSet hf).image (hf j).continuous)

private lemma higherDimInvWordMap_seqRestrict_eq [NeZero m]
    (hf : ∀ j : Fin m, Dynamics.IsContractingSimilarity (r j) (f j)) (ω : ℕ → Fin m) (n : ℕ) :
    higherDimInvWordMap hf (Dynamics.seqRestrict ω n) (higherDimCodingMap hf ω) =
      higherDimCodingMap hf (Dynamics.seqShift^[n] ω) := by
  have hproj : higherDimCodingMap hf ω =
      Dynamics.wordMap f (Dynamics.seqRestrict ω n)
        (higherDimCodingMap hf (Dynamics.seqShift^[n] ω)) := by
    conv_lhs => rw [← Dynamics.seqAppendWord_seqRestrict_seqShift ω n]
    exact (isCodingMap_higherDimCodingMap hf).map_seqAppendWord _ _
  rw [hproj, higherDimInvWordMap_wordMap]

private lemma seqRestrict_eq_of_forall_lt {α : Type*} {ω₁ ω₂ : ℕ → α} {n : ℕ}
    (h : ∀ i < n, ω₁ i = ω₂ i) : Dynamics.seqRestrict ω₁ n = Dynamics.seqRestrict ω₂ n := by
  induction n generalizing ω₁ ω₂ with
  | zero => rfl
  | succ m ih =>
    rw [Dynamics.seqRestrict_succ, Dynamics.seqRestrict_succ, h 0 (Nat.zero_lt_succ m),
      ih (ω₁ := Dynamics.seqShift ω₁) (ω₂ := Dynamics.seqShift ω₂)
        fun i hi ↦ h (i + 1) (Nat.succ_lt_succ hi)]

/-- Any point mapped into `higherDimSwitchLocus hf` by a finite inverse branch does not belong
to `higherDimUnivoqueSet hf`. -/
theorem not_mem_higherDimUnivoqueSet_of_invWordMap_mem_switchLocus [NeZero m]
    (hf : ∀ j : Fin m, Dynamics.IsContractingSimilarity (r j) (f j))
    {w : List (Fin m)} {x : EuclideanSpace ℝ (Fin d)}
    (hw : higherDimInvWordMap hf w x ∈ higherDimSwitchLocus hf) :
    x ∉ higherDimUnivoqueSet hf := by
  intro hxU
  rw [higherDimSwitchLocus_def, Dynamics.mem_criticalOverlap_iff] at hw
  obtain ⟨i, j, hij, ⟨y₁, hy₁K, hxi_eq⟩, ⟨y₂, hy₂K, hxj_eq⟩⟩ := hw
  have hπ := isCodingMap_higherDimCodingMap hf
  rw [← hπ.range_eq] at hy₁K hy₂K
  obtain ⟨τ₁, rfl⟩ := hy₁K; obtain ⟨τ₂, rfl⟩ := hy₂K
  have hinv_eq := wordMap_higherDimInvWordMap hf w x
  have hc : ∀ (a : Fin m) (τ : ℕ → Fin m),
      f a (higherDimCodingMap hf τ) = higherDimInvWordMap hf w x →
      higherDimCodingMap hf (Dynamics.seqAppendWord (w ++ [a]) τ) = x := fun a τ ha ↦ by
    rw [hπ.map_seqAppendWord, Dynamics.wordMap_append, Function.comp_apply,
      Dynamics.wordMap_singleton, ha, hinv_eq]
  obtain ⟨_, _, _, huniq⟩ := hxU
  have heq : Dynamics.seqAppendWord (w ++ [i]) τ₁ = Dynamics.seqAppendWord (w ++ [j]) τ₂ :=
    (huniq _ (hc i τ₁ hxi_eq)).trans (huniq _ (hc j τ₂ hxj_eq)).symm
  have hget : ∀ (u : List (Fin m)) (a : Fin m) (τ : ℕ → Fin m),
      Dynamics.seqAppendWord (u ++ [a]) τ u.length = a := fun u a τ ↦ by
    induction u with
    | nil => rfl
    | cons b u ih => simpa [List.length_cons] using ih
  exact hij (by have hidx := congr_fun heq w.length; rwa [hget, hget] at hidx)

/-- In higher dimensions, whenever there exists a compact neighborhood $H$ of the switch locus
disjoint from the univoque set, the unique coding space $\widetilde{U}$ is a subshift of finite
type. -/
theorem isSFTSet_higherDimUniqueCodingSet_of_exists_compact_nhds [NeZero m]
    (hf : ∀ j : Fin m, Dynamics.IsContractingSimilarity (r j) (f j))
    {H : Set (EuclideanSpace ℝ (Fin d))}
    (hS_nhds : higherDimSwitchLocus hf ⊆ interior H)
    (hH_disj : Disjoint H (higherDimUnivoqueSet hf)) :
    IsSFTSet (higherDimUniqueCodingSet hf) := by
  let S := higherDimSwitchLocus hf; let K := higherDimAttractorSet hf
  have hπ := isCodingMap_higherDimCodingMap hf
  obtain ⟨δ, hδ_pos, hthick⟩ :=
    (isCompact_higherDimSwitchLocus hf).exists_thickening_subset_open isOpen_interior hS_nhds
  let hhyp := Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hf
  let ρ : ℝ := ((Finset.univ.sup fun i : Fin m ↦ Real.toNNReal (r i) : ℝ≥0) : ℝ)
  have hK_comp : IsCompact K := isCompact_higherDimAttractorSet hf
  have htend : Tendsto (fun L : ℕ ↦ ρ ^ L * Metric.diam K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg _)
      (by exact_mod_cast hhyp.lt_one : ρ < 1)).mul_const (Metric.diam K)
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hδ_pos))
  let L : ℕ := max 2 L₀
  let F : Set (Fin L → Fin m) :=
    {w : Fin L → Fin m | (Dynamics.wordMap f (List.ofFn w) '' K ∩ S).Nonempty}
  have hofFn_eq : ∀ (τ : ℕ → Fin m) (k : ℕ),
      List.ofFn (fun i : Fin L ↦ τ (k + i)) =
        Dynamics.seqRestrict (Dynamics.seqShift^[k] τ) L := fun τ k ↦ by
    refine List.ext_getElem (by simp) fun n hn1 _ ↦ ?_
    rw [List.getElem_ofFn, Dynamics.seqRestrict_getElem (by simpa using hn1),
      Dynamics.seqShift_iterate, Nat.add_comm]
  have hmem_cyl : ∀ (τ : ℕ → Fin m) (k : ℕ), higherDimCodingMap hf (Dynamics.seqShift^[k] τ) ∈
      Dynamics.wordMap f (List.ofFn (fun i : Fin L ↦ τ (k + i))) '' K := fun τ k ↦ by
    rw [hofFn_eq]; exact hπ.mem_ifsCell_seqRestrict (Dynamics.seqShift^[k] τ) L
  have heq_avoid : higherDimUniqueCodingSet hf = blockAvoidSet L F := by
    ext ω; rw [mem_higherDimUniqueCodingSet_iff, mem_blockAvoidSet_iff]; constructor
    · intro hω k ⟨y, hy_cyl, hy_S⟩
      have hbd := Dynamics.diam_ifsCell_le hhyp hK_comp.isBounded
        (List.ofFn (fun i : Fin L ↦ ω (k + i)))
      rw [Dynamics.ifsCell_def, List.length_ofFn] at hbd
      have hdist : dist (higherDimCodingMap hf (Dynamics.seqShift^[k] ω)) y < δ :=
        (Metric.dist_le_diam_of_mem (hK_comp.image
          (Dynamics.continuous_wordMap (fun j ↦ (hf j).continuous) _)).isBounded
          (hmem_cyl ω k) hy_cyl).trans_lt (hbd.trans_lt (hL₀ L (le_max_right _ _)))
      have hx_H : higherDimCodingMap hf (Dynamics.seqShift^[k] ω) ∈ H :=
        interior_subset (hthick (Metric.mem_thickening_iff.mpr ⟨y, hy_S, hdist⟩))
      have hx_U : higherDimCodingMap hf (Dynamics.seqShift^[k] ω) ∈ higherDimUnivoqueSet hf := by
        refine ⟨hπ.mem_attractor _, Dynamics.seqShift^[k] ω, rfl, fun τ hτ ↦ ?_⟩
        have hprep : higherDimCodingMap hf (Dynamics.seqAppendWord (Dynamics.seqRestrict ω k) τ) =
            higherDimCodingMap hf ω := by
          rw [hπ.map_seqAppendWord, hτ, ← hπ.map_seqAppendWord,
            Dynamics.seqAppendWord_seqRestrict_seqShift]
        have hsh' := Dynamics.seqShift_iterate_seqAppendWord (Dynamics.seqRestrict ω k) τ
        rw [Dynamics.length_seqRestrict] at hsh'
        exact hsh'.symm.trans (congr_arg (Dynamics.seqShift^[k]) (hω _ hprep))
      exact (Set.disjoint_left.mp hH_disj) hx_H hx_U
    · intro havoid ω' hproj; by_contra hne; classical
      have hex : ∃ n : ℕ, ω n ≠ ω' n := Function.ne_iff.mp (Ne.symm hne)
      let n := Nat.find hex
      have hshift_eq : higherDimCodingMap hf (Dynamics.seqShift^[n] ω) =
          higherDimCodingMap hf (Dynamics.seqShift^[n] ω') := by
        rw [← higherDimInvWordMap_seqRestrict_eq hf ω n,
          ← higherDimInvWordMap_seqRestrict_eq hf ω' n,
          seqRestrict_eq_of_forall_lt fun i hi ↦ not_not.mp (Nat.find_min hex hi), hproj]
      have hmem_f : ∀ τ : ℕ → Fin m,
          higherDimCodingMap hf (Dynamics.seqShift^[n] τ) ∈ f (τ n) '' K := fun τ ↦ by
        refine ⟨higherDimCodingMap hf (Dynamics.seqShift (Dynamics.seqShift^[n] τ)),
          hπ.mem_attractor _, ?_⟩
        have h0 : (Dynamics.seqShift^[n] τ) 0 = τ n := by simp [Dynamics.seqShift_iterate]
        rw [← hπ.map_seqPrepend, ← h0, Dynamics.seqPrepend_zero_seqShift]
      exact havoid n ⟨higherDimCodingMap hf (Dynamics.seqShift^[n] ω), hmem_cyl ω n,
        Dynamics.mem_criticalOverlap_iff.mpr
          ⟨ω n, ω' n, Nat.find_spec hex, hmem_f ω, hshift_eq ▸ hmem_f ω'⟩⟩
  exact heq_avoid ▸ isSFTSet_blockAvoidSet L F

/-- Higher-dimensional SFT theorem (Remark 3.4 `\label{Highdimension}` and Section 7
`Final remark`, lines 316–318 and 607–609): for a finite contracting similarity IFS on
`EuclideanSpace ℝ (Fin d)`, if every point on the boundary `frontier (higherDimSwitchLocus hf)`
maps under some finite inverse branch into `interior (higherDimSwitchLocus hf)`, then the unique
coding space `higherDimUniqueCodingSet hf` is a subshift of finite type. -/
theorem isSFTSet_higherDimUniqueCodingSet_of_frontier_escape [NeZero m]
    (hf : ∀ j : Fin m, Dynamics.IsContractingSimilarity (r j) (f j))
    (hfront : ∀ x ∈ frontier (higherDimSwitchLocus hf),
      ∃ w : List (Fin m), higherDimInvWordMap hf w x ∈ interior (higherDimSwitchLocus hf)) :
    IsSFTSet (higherDimUniqueCodingSet hf) := by
  classical
  let S := higherDimSwitchLocus hf; have hS_comp : IsCompact S := isCompact_higherDimSwitchLocus hf
  have hF_comp : IsCompact (frontier S) := by
    rw [hS_comp.isClosed.frontier_eq]; exact hS_comp.diff isOpen_interior
  choose w_of hw_of using fun x : frontier S ↦ hfront x.1 x.2
  let U_of : frontier S → Set (EuclideanSpace ℝ (Fin d)) :=
    fun x ↦ higherDimInvWordMap hf (w_of x) ⁻¹' interior S
  have hU_open : ∀ x : frontier S, IsOpen (U_of x) := fun x ↦
    isOpen_interior.preimage (continuous_higherDimInvWordMap hf (w_of x))
  obtain ⟨t, ht_cov⟩ := hF_comp.elim_finite_subcover U_of hU_open fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, hw_of ⟨x, hx⟩⟩
  let V : Set (EuclideanSpace ℝ (Fin d)) := interior S ∪ ⋃ x ∈ t, U_of x
  have hS_sub_V : S ⊆ V := fun x hx ↦ by
    by_cases hx_int : x ∈ interior S
    · exact Or.inl hx_int
    · exact Or.inr (ht_cov (by rw [hS_comp.isClosed.frontier_eq]; exact ⟨hx, hx_int⟩))
  have hV_disj : Disjoint V (higherDimUnivoqueSet hf) := by
    refine Set.disjoint_left.mpr fun y hyV hyU ↦ ?_
    rcases hyV with hy_int | hy_u
    · exact not_mem_higherDimUnivoqueSet_of_invWordMap_mem_switchLocus hf (w := [])
        (interior_subset hy_int) hyU
    · obtain ⟨x, _, hy_Ux⟩ := mem_iUnion₂.mp hy_u
      exact not_mem_higherDimUnivoqueSet_of_invWordMap_mem_switchLocus hf
        (interior_subset hy_Ux) hyU
  obtain ⟨δ, hδ_pos, hthick⟩ := hS_comp.exists_thickening_subset_open
    (isOpen_interior.union (isOpen_biUnion fun x _ ↦ hU_open x)) hS_sub_V
  let δ₁ : ℝ≥0 := ⟨δ / 2, by positivity⟩
  exact isSFTSet_higherDimUniqueCodingSet_of_exists_compact_nhds hf
    ((Metric.self_subset_thickening (half_pos hδ_pos) S).trans
      (Metric.thickening_subset_interior_cthickening (δ / 2) S))
    (hV_disj.mono_left
      ((Metric.cthickening_subset_thickening (δ₁ := δ₁) (half_lt_self hδ_pos) S).trans hthick))

/-- Concrete 2D intended-domain non-vacuity benchmark on `EuclideanSpace ℝ (Fin 2)`: the diagonal
two-branch similarity IFS with contraction ratio $1/3$ satisfies all hypotheses of
`isSFTSet_higherDimUniqueCodingSet_of_frontier_escape`. -/
theorem isSFTSet_higherDimUniqueCodingSet_twoDimBenchmark :
    let r : Fin 2 → ℝ := fun _ ↦ 1 / 3
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun j x ↦ (1 / 3 : ℝ) • x + WithLp.toLp 2 (fun _ : Fin 2 ↦ (2 / 3 : ℝ) * (j : ℝ))
    have hf : ∀ j : Fin 2, Dynamics.IsContractingSimilarity (r j) (f j) := fun j ↦
      ⟨by norm_num, by norm_num, fun x y ↦ by
        dsimp only [f, r]; rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub,
          norm_smul, Real.norm_of_nonneg (by positivity)]⟩
    IsSFTSet (higherDimUniqueCodingSet hf) := by
  intro r f hf; refine isSFTSet_higherDimUniqueCodingSet_of_frontier_escape hf fun x hx ↦ ?_
  have hS_empty : higherDimSwitchLocus hf = ∅ := by
    let B : Set (EuclideanSpace ℝ (Fin 2)) := {z | z 0 ∈ Set.Icc (0 : ℝ) 1}
    have hπ := isCodingMap_higherDimCodingMap hf
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ higherDimAttractorSet hf := by
      let z0 := higherDimCodingMap hf (fun _ ↦ 0)
      have hfix : f 0 z0 = z0 := by
        have hp := hπ.map_seqPrepend 0 (fun _ ↦ 0)
        rw [show Dynamics.seqPrepend (0 : Fin 2) (fun _ : ℕ ↦ (0 : Fin 2)) = fun _ ↦ 0 by
          ext n; cases n <;> rfl] at hp; exact hp.symm
      have hd0 : dist z0 0 = 0 := by
        have h1 : dist z0 0 = dist (f 0 z0) (f 0 0) := by
          rw [hfix, show f 0 0 = 0 by ext i; simp [f]]
        rw [(hf 0).dist_eq] at h1; dsimp [r] at h1; linarith
      exact (dist_eq_zero.mp hd0) ▸ hπ.mem_attractor _
    have hword_B : ∀ (ω : ℕ → Fin 2) (n : ℕ),
        Dynamics.wordMap f (Dynamics.seqRestrict ω n) 0 ∈ B := fun ω n ↦ by
      induction n generalizing ω with
      | zero => simp [B]
      | succ n ih =>
        rw [Dynamics.seqRestrict_succ, Dynamics.wordMap_cons, Function.comp_apply]
        have hy := ih (Dynamics.seqShift ω)
        dsimp only [B, Set.mem_ofPred_eq, Set.mem_Icc, f] at hy ⊢
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rcases Fin.exists_fin_two.mp ⟨ω 0, rfl⟩ with h0 | h0 <;>
          simp [h0] <;> constructor <;> linarith [hy.1, hy.2]
    have hK_sub_B : higherDimAttractorSet hf ⊆ B := by
      rw [← hπ.range_eq]; rintro _ ⟨ω, rfl⟩
      have hhyp := Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hf
      refine (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).mem_of_tendsto
        (tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) (by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg _)
            (NNReal.coe_lt_one.mpr hhyp.lt_one)).mul_const
            (Metric.diam (higherDimAttractorSet hf))))) (Eventually.of_forall (hword_B ω))
      have hbd := Dynamics.diam_ifsCell_le hhyp (isCompact_higherDimAttractorSet hf).isBounded
        (Dynamics.seqRestrict ω n); rw [Dynamics.length_seqRestrict] at hbd
      exact (Metric.dist_le_diam_of_mem (Dynamics.isCompact_ifsCell (fun j ↦ (hf j).continuous)
        (isCompact_higherDimAttractorSet hf) _).isBounded ⟨0, h0_mem, rfl⟩
        (hπ.mem_ifsCell_seqRestrict ω n)).trans hbd
    rw [eq_empty_iff_forall_notMem]; intro y hy
    rw [higherDimSwitchLocus_def, Dynamics.mem_criticalOverlap_iff] at hy
    obtain ⟨i, j, hij, ⟨z₁, hz₁, hy₁⟩, ⟨z₂, hz₂, hy₂⟩⟩ := hy
    have hz₁B := hK_sub_B hz₁; have hz₂B := hK_sub_B hz₂
    have hcoord := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) (hy₁.trans hy₂.symm)
    dsimp only [f] at hcoord; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hcoord
    dsimp only [B, Set.mem_ofPred_eq, Set.mem_Icc] at hz₁B hz₂B
    fin_cases i <;> fin_cases j <;> simp at hij hcoord <;> linarith [hz₁B.1, hz₁B.2, hz₂B.1, hz₂B.2]
  rw [hS_empty, frontier_empty] at hx; exact False.elim hx

end HigherDimensionalSFT

end Papers.arxiv_1406_3263
