module

/- Source paper provenance (adapted work):
Adapted (AI-generated Lean 4 formalization) from: George Tephnadze, "On the maximal operators of
Riesz logarithmic means of Vilenkin-Fourier series", arXiv:1410.7975 (v1),
https://arxiv.org/abs/1410.7975. Dedicated to the public domain under the Creative Commons Public
Domain Dedication (CC-PDDC, https://creativecommons.org/licenses/publicdomain/), provided without
warranties. Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1410_7975.Defs

import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Weighted Fejér Tail-Sum Integrals and Off-Support Riesz Logarithmic Shell Estimates

Weighted Fejér kernel tail-sum estimates (Lemma 4), off-support Riesz logarithmic mean shell bounds
for mean-zero Vilenkin atoms on two-jump and single-jump shells (`p = 1 / 2` and `0 < p < 1 / 2`),
and concrete Walsh–Paley (`m ≡ 2`) and ternary Vilenkin (`m ≡ 3`) statement-discrepancy
witnesses for `arXiv:1410.7975v1`.

## Main declarations

* `Papers.«arxiv-1410.7975».setIntegral_sum_norm_vilenkinFejerKernel_div_le_of_mem_twoJump`,
  `Papers.«arxiv-1410.7975».setIntegral_sum_norm_vilenkinFejerKernel_div_le_of_mem_twoJump_level`,
  `Papers.«arxiv-1410.7975».setIntegral_sum_norm_vilenkinFejerKernel_div_le_of_mem_singleJump`:
  weighted Fejér tail-sum integrals over $I_N$ on two-jump and single-jump shells.
* `Papers.«arxiv-1410.7975».norm_vilenkinRieszLogMean_le_of_mem_twoJump`,
  `Papers.«arxiv-1410.7975».norm_vilenkinRieszLogMean_le_of_mem_singleJump`,
  `Papers.«arxiv-1410.7975».norm_vilenkinRieszLogMean_div_log_le_of_mem_twoJump`,
  `Papers.«arxiv-1410.7975».norm_vilenkinRieszLogMean_div_log_le_of_mem_singleJump`,
  `Papers.«arxiv-1410.7975».log_mul_norm_vilenkinRieszLogMean_div_rpow_le_of_mem_twoJump`,
  `Papers.«arxiv-1410.7975».log_mul_norm_vilenkinRieszLogMean_div_rpow_le_of_mem_singleJump`:
  off-support Riesz logarithmic mean shell bounds on two-jump and single-jump shells.
* `Papers.«arxiv-1410.7975».ternary_gat_fejerKernel_discrepancy`,
  `Papers.«arxiv-1410.7975».walshPaley_compl_one_and_abel_index_discrepancy`:
  concrete counterexample witnesses on the ternary Vilenkin and Walsh–Paley groups documenting
  statement discrepancies in the source text.

## Source correspondence

* `arXiv:1410.7975v1`, Section 4, Lemma 4 (Equations (8)–(9), lines 499–542):
  `setIntegral_sum_norm_vilenkinFejerKernel_div_le_of_mem_twoJump`,
  `setIntegral_sum_norm_vilenkinFejerKernel_div_le_of_mem_twoJump_level`,
  `setIntegral_sum_norm_vilenkinFejerKernel_div_le_of_mem_singleJump`.
* `arXiv:1410.7975v1`, Section 5, atom shell estimates (Equations (13)–(15) and (23)–(25),
  lines 584–615 and 770–797):
  `norm_vilenkinRieszLogMean_le_of_mem_twoJump`,
  `norm_vilenkinRieszLogMean_le_of_mem_singleJump`,
  `norm_vilenkinRieszLogMean_div_log_le_of_mem_twoJump`,
  `norm_vilenkinRieszLogMean_div_log_le_of_mem_singleJump`,
  `log_mul_norm_vilenkinRieszLogMean_div_rpow_le_of_mem_twoJump`,
  `log_mul_norm_vilenkinRieszLogMean_div_rpow_le_of_mem_singleJump`.

## Formalization Notes

* Section 2, Equation (2) (`main.tex` lines 203–210): the single-jump union starts at $k = 1$
  instead of $k = 0$, omitting $I_M(x_0 e_0)$ (for $M = 1$ on $m \equiv 2$, the literal right-hand
  side is empty whereas $\overline{I_1} = I_1(e_0)$ is nonempty); see
  `walshPaley_compl_one_and_abel_index_discrepancy`.
* Section 4, Lemma 2: stated with dyadic Walsh–Paley expressions $K_{2^A}, 2^{t-1}, (2^A + 1) / 2$
  and single-digit coset $I_A(e_t)$ on a general Vilenkin group, and with $+1$ instead of $-1$ on
  $I_A$ (furthermore $I_A$ is disjoint from $I_t \setminus I_{t+1}$ for $t < A$); see
  `ternary_gat_fejerKernel_discrepancy`.
* Section 5, Equations (10) and (12) (`main.tex` lines 548–567): literal 1-indexed Abel expressions
  fail at $n = 1$ for $f \equiv 1$ under 0-indexed $S_0 f = 0, \sigma_1 f = 0$; see
  `walshPaley_compl_one_and_abel_index_discrepancy`.
-/

@[expose] public section

namespace Papers.arxiv_1410_7975

open VilenkinHarmonic MeasureTheory Measure Set Finset Filter
open scoped BigOperators ENNReal NNReal Topology Function

/-! ### 1. Weighted Fejér Tail-Sum Integrals and Off-Support Riesz Mean Shell Bounds -/

private lemma measurable_sub_left_vilenkin' {m : ℕ → ℕ} (x : VilenkinGroup m) :
    Measurable (fun t : VilenkinGroup m ↦ x - t) :=
  Measurable.of_eval fun j ↦
    (Measurable.of_discrete (f := fun u : ZMod (m j) ↦ x j - u)).comp (measurable_pi_apply j)

private lemma one_le_harmonic_real' {n : ℕ} (hn : 1 ≤ n) : (1 : ℝ) ≤ (harmonic n : ℝ) := by
  have hmem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  have hrat : (1 : ℚ) ≤ harmonic n := by
    rw [harmonic_eq_sum_Icc]
    refine (show (1 : ℚ) = ((1 : ℕ) : ℚ)⁻¹ by norm_num).trans_le ?_
    exact Finset.single_le_sum (f := fun i : ℕ ↦ (i : ℚ)⁻¹) (fun _ _ ↦ by positivity) hmem
  exact_mod_cast hrat

private lemma harmonic_real_pos' {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) < (harmonic n : ℝ) :=
  zero_lt_one.trans_le (one_le_harmonic_real' hn)

private lemma log_le_rpow_div' {u r : ℝ} (hu : 1 ≤ u) (hr : 0 < r) :
    Real.log u ≤ u ^ r / r := by
  have hu_pos : 0 < u := zero_lt_one.trans_le hu
  have hur_pos : 0 < u ^ r := Real.rpow_pos_of_pos hu_pos r
  have hlog : r * Real.log u < u ^ r := by
    rw [← Real.log_rpow hu_pos r]
    linarith [Real.log_le_sub_one_of_pos hur_pos]
  exact (le_div_iff₀ hr).mpr (by linarith)

private lemma two_lt_one_div_of_lt_half' {p : ℝ} (hp₀ : 0 < p) (hp₂ : p < 1 / 2) :
    2 < 1 / p := by
  rw [lt_div_iff₀ hp₀]
  linarith

private lemma norm_vilenkinFejerKernel_le_natCast' (m : ℕ → ℕ) (j : ℕ)
    (y : VilenkinGroup m) : ‖vilenkinFejerKernel m j y‖ ≤ (j : ℝ) := by
  rw [vilenkinFejerKernel_def]
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  · rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0)
    have hsum : ‖∑ i ∈ Finset.range j, vilenkinDirichletKernel m i y‖ ≤ (j : ℝ) * (j : ℝ) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ (j : ℝ)) fun i hi ↦
        (norm_vilenkinDirichletKernel_le m i y).trans
          (by exact_mod_cast (Finset.mem_range.mp hi).le)).trans_eq (by simp))
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hj_pos.le)).trans_eq
      (inv_mul_cancel_left₀ hj_pos.ne' _)

private lemma integrable_vilenkinFejerKernel_sub_div {m : ℕ → ℕ} [∀ k, NeZero (m k)]
    (j : ℕ) (x : VilenkinGroup m) :
    Integrable (fun t ↦ ‖vilenkinFejerKernel m j (x - t)‖ / ((j : ℝ) + 1))
      (vilenkinMeasure m) := by
  have hsub := measurable_sub_left_vilenkin' x
  refine Integrable.of_bound
    (((measurable_vilenkinFejerKernel m j).comp hsub).norm.div_const _).aestronglyMeasurable
    ((j : ℝ) / ((j : ℝ) + 1)) (Eventually.of_forall fun t ↦ ?_)
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hj1.le)]
  exact div_le_div_of_nonneg_right (norm_vilenkinFejerKernel_le_natCast' m j (x - t)) hj1.le

private lemma sum_Icc_inv_mul_succ_le_inv {M : ℕ} (hM : 1 ≤ M) (n : ℕ) :
    ∑ j ∈ Finset.Icc (M + 1) n, (((j : ℝ) * ((j : ℝ) + 1))⁻¹) ≤ (M : ℝ)⁻¹ := by
  rcases lt_or_ge n (M + 1) with hlt | hge
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hge
    have htele : ∀ m : ℕ, ∑ j ∈ Finset.Icc (M + 1) (m + (M + 1)), (((j : ℝ) * ((j : ℝ) + 1))⁻¹) =
        ((M + 1 : ℕ) : ℝ)⁻¹ - ((m + (M + 1) + 1 : ℕ) : ℝ)⁻¹ := fun m ↦ by
      induction m with
      | zero =>
        rw [zero_add, Finset.Icc_self, Finset.sum_singleton]
        have h1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
        have h2 : (0 : ℝ) < ((M + 1 + 1 : ℕ) : ℝ) := by positivity
        push_cast; field_simp [h1.ne', h2.ne']; ring
      | succ m ih =>
        have hsplit : Finset.Icc (M + 1) (m + 1 + (M + 1)) =
            insert (m + 1 + (M + 1)) (Finset.Icc (M + 1) (m + (M + 1))) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m + 1 + (M + 1) ∉ Finset.Icc (M + 1) (m + (M + 1)) := by simp
        rw [hsplit, Finset.sum_insert hnot, ih]
        set a : ℝ := ((m + 1 + (M + 1) : ℕ) : ℝ)
        have ha1 : 0 < a := by dsimp only [a]; positivity
        have ha2 : 0 < a + 1 := by linarith
        have hpart : (a * (a + 1))⁻¹ = a⁻¹ - (a + 1)⁻¹ := by field_simp [ha1.ne', ha2.ne']; ring
        have heq1 : ((m + (M + 1) + 1 : ℕ) : ℝ) = a := by dsimp only [a]; push_cast; ring
        have heq2 : ((m + 1 + (M + 1) + 1 : ℕ) : ℝ) = a + 1 := by dsimp only [a]; push_cast; ring
        rw [heq1, heq2, hpart]; ring
    rw [htele d]
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hsub_le : ((M + 1 : ℕ) : ℝ)⁻¹ - ((d + (M + 1) + 1 : ℕ) : ℝ)⁻¹ ≤ ((M + 1 : ℕ) : ℝ)⁻¹ :=
      sub_le_self _ (by positivity)
    exact hsub_le.trans (inv_anti₀ hM_pos (by exact_mod_cast Nat.le_succ M))

/-- Weighted Fejér tail-sum integral bound over `vilenkinZeroInterval m N` on a two-jump shell
`I_{l + 1}(xk • e_k + xl • e_l)` (`k < l < N`). -/
theorem setIntegral_sum_norm_vilenkinFejerKernel_div_le_of_mem_twoJump
    {m : ℕ → ℕ} {B N n k l xk xl : ℕ} {x : VilenkinGroup m}
    (hm : ∀ j, 2 ≤ m j) (hB : ∀ j, m j ≤ B) (hkl : k < l) (hlN : l < N)
    (hxk_pos : 1 ≤ xk) (hxk_lt : xk < m k) (hxl_pos : 1 ≤ xl) (hxl_lt : xl < m l)
    (hx : x ∈ vilenkinInterval m (l + 1)
      ((xk : ℕ) • vilenkinBasisElem m k + (xl : ℕ) • vilenkinBasisElem m l)) :
    ∫ t in vilenkinZeroInterval m N,
        (∑ j ∈ Finset.Icc (vilenkinModulus m N + 1) n,
          ‖vilenkinFejerKernel m j (x - t)‖ / ((j : ℝ) + 1)) ∂(vilenkinMeasure m) ≤
      (11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) * (vilenkinModulus m k : ℝ) *
        (vilenkinModulus m l : ℝ) / ((vilenkinModulus m N : ℝ) ^ 2) := by
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by have := hm j; omega⟩
  set C₀ : ℝ := 11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)
  have hMN_pos : 1 ≤ vilenkinModulus m N := vilenkinModulus_pos m N
  have hMN_rpos : (0 : ℝ) < (vilenkinModulus m N : ℝ) := Nat.cast_pos.mpr hMN_pos
  rw [integral_finsetSum _ fun j _ ↦ (integrable_vilenkinFejerKernel_sub_div j x).integrableOn]
  have hterm : ∀ j ∈ Finset.Icc (vilenkinModulus m N + 1) n,
      ∫ t in vilenkinZeroInterval m N,
        ‖vilenkinFejerKernel m j (x - t)‖ / ((j : ℝ) + 1) ∂(vilenkinMeasure m) ≤
      C₀ * (vilenkinModulus m k : ℝ) * (vilenkinModulus m l : ℝ) /
        (vilenkinModulus m N : ℝ) * (((j : ℝ) * ((j : ℝ) + 1))⁻¹) := fun j hj ↦ by
    have hj_ge : vilenkinModulus m N ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
    have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    rw [integral_div]
    have htail := setIntegral_norm_vilenkinFejerKernel_sub_le_of_mem_twoJump
      hm hB hkl hlN hxk_pos hxk_lt hxl_pos hxl_lt hx hj_ge
    refine (div_le_div_of_nonneg_right htail hj1_pos.le).trans_eq ?_
    dsimp only [C₀]; field_simp [hMN_rpos.ne', hj1_pos.ne']
  calc ∑ j ∈ Finset.Icc (vilenkinModulus m N + 1) n, _
      ≤ ∑ j ∈ Finset.Icc (vilenkinModulus m N + 1) n,
          C₀ * (vilenkinModulus m k : ℝ) * (vilenkinModulus m l : ℝ) /
            (vilenkinModulus m N : ℝ) * (((j : ℝ) * ((j : ℝ) + 1))⁻¹) :=
        Finset.sum_le_sum hterm
    _ = C₀ * (vilenkinModulus m k : ℝ) * (vilenkinModulus m l : ℝ) /
          (vilenkinModulus m N : ℝ) *
            ∑ j ∈ Finset.Icc (vilenkinModulus m N + 1) n, (((j : ℝ) * ((j : ℝ) + 1))⁻¹) := by
        rw [← Finset.mul_sum]
    _ ≤ C₀ * (vilenkinModulus m k : ℝ) * (vilenkinModulus m l : ℝ) /
          (vilenkinModulus m N : ℝ) * (vilenkinModulus m N : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (sum_Icc_inv_mul_succ_le_inv hMN_pos n) (by positivity)
    _ = C₀ * (vilenkinModulus m k : ℝ) * (vilenkinModulus m l : ℝ) /
          ((vilenkinModulus m N : ℝ) ^ 2) := by
        field_simp [hMN_rpos.ne']

/-- Specialization of the two-jump weighted Fejér tail-sum bound to points in the level-`N`
interval `I_N(xk • e_k + xl • e_l)` (`k < l < N`). -/
theorem setIntegral_sum_norm_vilenkinFejerKernel_div_le_of_mem_twoJump_level
    {m : ℕ → ℕ} {B N n k l xk xl : ℕ} {x : VilenkinGroup m}
    (hm : ∀ j, 2 ≤ m j) (hB : ∀ j, m j ≤ B) (hkl : k < l) (hlN : l < N)
    (hxk_pos : 1 ≤ xk) (hxk_lt : xk < m k) (hxl_pos : 1 ≤ xl) (hxl_lt : xl < m l)
    (hx : x ∈ vilenkinInterval m N
      ((xk : ℕ) • vilenkinBasisElem m k + (xl : ℕ) • vilenkinBasisElem m l)) :
    ∫ t in vilenkinZeroInterval m N,
        (∑ j ∈ Finset.Icc (vilenkinModulus m N + 1) n,
          ‖vilenkinFejerKernel m j (x - t)‖ / ((j : ℝ) + 1)) ∂(vilenkinMeasure m) ≤
      (11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) * (vilenkinModulus m k : ℝ) *
        (vilenkinModulus m l : ℝ) / ((vilenkinModulus m N : ℝ) ^ 2) :=
  setIntegral_sum_norm_vilenkinFejerKernel_div_le_of_mem_twoJump hm hB hkl hlN
    hxk_pos hxk_lt hxl_pos hxl_lt
    (vilenkinInterval_subset_of_le (Nat.succ_le_of_lt hlN) _ hx)

/-- Weighted Fejér tail-sum integral bound over `vilenkinZeroInterval m N` on a single-jump shell
`I_N(xk • e_k)` (`k < N`). -/
theorem setIntegral_sum_norm_vilenkinFejerKernel_div_le_of_mem_singleJump
    {m : ℕ → ℕ} {B N n k xk : ℕ} {x : VilenkinGroup m}
    (hm : ∀ j, 2 ≤ m j) (hB : ∀ j, m j ≤ B) (hkN : k < N)
    (hxk_pos : 1 ≤ xk) (hxk_lt : xk < m k)
    (hx : x ∈ vilenkinInterval m N ((xk : ℕ) • vilenkinBasisElem m k)) :
    ∫ t in vilenkinZeroInterval m N,
        (∑ j ∈ Finset.Icc (vilenkinModulus m N + 1) n,
          ‖vilenkinFejerKernel m j (x - t)‖ / ((j : ℝ) + 1)) ∂(vilenkinMeasure m) ≤
      (11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) * (vilenkinModulus m k : ℝ) /
        (vilenkinModulus m N : ℝ) * (harmonic n : ℝ) := by
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by have := hm j; omega⟩
  set C₀ : ℝ := 11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)
  rw [integral_finsetSum _ fun j _ ↦ (integrable_vilenkinFejerKernel_sub_div j x).integrableOn]
  have hterm : ∀ j ∈ Finset.Icc (vilenkinModulus m N + 1) n,
      ∫ t in vilenkinZeroInterval m N,
        ‖vilenkinFejerKernel m j (x - t)‖ / ((j : ℝ) + 1) ∂(vilenkinMeasure m) ≤
      C₀ * (vilenkinModulus m k : ℝ) / (vilenkinModulus m N : ℝ) * (j : ℝ)⁻¹ := fun j hj ↦ by
    have hj_ge : vilenkinModulus m N ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr ((vilenkinModulus_pos m N).trans_le hj_ge)
    have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    rw [integral_div]
    have htail := setIntegral_norm_vilenkinFejerKernel_sub_le_of_mem_singleJump
      hm hB hkN hxk_pos hxk_lt hx hj_ge
    calc (∫ t in vilenkinZeroInterval m N,
            ‖vilenkinFejerKernel m j (x - t)‖ ∂(vilenkinMeasure m)) / ((j : ℝ) + 1)
        ≤ (C₀ * (vilenkinModulus m k : ℝ) / (vilenkinModulus m N : ℝ)) / ((j : ℝ) + 1) :=
          div_le_div_of_nonneg_right htail hj1_pos.le
      _ = C₀ * (vilenkinModulus m k : ℝ) / (vilenkinModulus m N : ℝ) * (((j : ℝ) + 1)⁻¹) :=
          div_eq_mul_inv _ _
      _ ≤ C₀ * (vilenkinModulus m k : ℝ) / (vilenkinModulus m N : ℝ) * (j : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hj_pos (by linarith)) (by positivity)
  have hsum_harm : ∑ j ∈ Finset.Icc (vilenkinModulus m N + 1) n, (j : ℝ)⁻¹ ≤ (harmonic n : ℝ) := by
    have hsub : Finset.Icc (vilenkinModulus m N + 1) n ⊆ Finset.Icc 1 n := fun j hj ↦ by
      simp only [Finset.mem_Icc] at hj ⊢; omega
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq ?_
    rw [harmonic_eq_sum_Icc]; push_cast; rfl
  calc ∑ j ∈ Finset.Icc (vilenkinModulus m N + 1) n, _
      ≤ ∑ j ∈ Finset.Icc (vilenkinModulus m N + 1) n,
          C₀ * (vilenkinModulus m k : ℝ) / (vilenkinModulus m N : ℝ) * (j : ℝ)⁻¹ :=
        Finset.sum_le_sum hterm
    _ = C₀ * (vilenkinModulus m k : ℝ) / (vilenkinModulus m N : ℝ) *
          ∑ j ∈ Finset.Icc (vilenkinModulus m N + 1) n, (j : ℝ)⁻¹ := by rw [← Finset.mul_sum]
    _ ≤ C₀ * (vilenkinModulus m k : ℝ) / (vilenkinModulus m N : ℝ) * (harmonic n : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_harm (by positivity)

private lemma norm_vilenkinFejerMean_le_setIntegral_zeroInterval {m : ℕ → ℕ} [∀ j, NeZero (m j)]
    {N : ℕ} {a : VilenkinGroup m → ℂ} {A_norm : ℝ}
    (ha_int : Integrable a (vilenkinMeasure m))
    (hsupp : ∀ t ∉ vilenkinZeroInterval m N, a t = 0)
    (hbdd : ∀ t, ‖a t‖ ≤ A_norm) (j : ℕ) (x : VilenkinGroup m) :
    ‖vilenkinFejerMean m j a x‖ ≤
      A_norm * ∫ t in vilenkinZeroInterval m N,
        ‖vilenkinFejerKernel m j (x - t)‖ ∂(vilenkinMeasure m) := by
  have hsub := measurable_sub_left_vilenkin' x
  have hint_sub : Integrable (fun t ↦ vilenkinFejerKernel m j (x - t)) (vilenkinMeasure m) :=
    Integrable.of_bound ((measurable_vilenkinFejerKernel m j).comp hsub).aestronglyMeasurable
      (j : ℝ) (Eventually.of_forall fun t ↦ norm_vilenkinFejerKernel_le_natCast' m j (x - t))
  have hint_prod : Integrable (fun t ↦ a t * vilenkinFejerKernel m j (x - t))
      (vilenkinMeasure m) :=
    (hint_sub.norm.const_mul A_norm).mono'
      (ha_int.aestronglyMeasurable.mul
        ((measurable_vilenkinFejerKernel m j).comp hsub).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hbdd t) (norm_nonneg _))
  rw [vilenkinFejerMean_eq_integral_fejerKernel j ha_int x,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by rw [hsupp t ht, zero_mul]]
  calc ‖∫ t in vilenkinZeroInterval m N, a t * vilenkinFejerKernel m j (x - t) ∂_‖
      ≤ ∫ t in vilenkinZeroInterval m N, ‖a t * vilenkinFejerKernel m j (x - t)‖ ∂_ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in vilenkinZeroInterval m N, A_norm * ‖vilenkinFejerKernel m j (x - t)‖ ∂_ :=
        setIntegral_mono_on hint_prod.norm.integrableOn
          (hint_sub.norm.const_mul A_norm).integrableOn
          (measurableSet_vilenkinZeroInterval m N) fun t _ ↦ by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hbdd t) (norm_nonneg _)
    _ = A_norm * ∫ t in vilenkinZeroInterval m N, ‖vilenkinFejerKernel m j (x - t)‖ ∂_ :=
        integral_const_mul _ _

private lemma norm_vilenkinRieszLogMean_le_fejer_tail_of_support {m : ℕ → ℕ} [∀ j, NeZero (m j)]
    {N n : ℕ} (hn : vilenkinModulus m N < n) {a : VilenkinGroup m → ℂ} {A_norm : ℝ}
    (ha_int : Integrable a (vilenkinMeasure m))
    (hsupp : ∀ t ∉ vilenkinZeroInterval m N, a t = 0)
    (hmean : ∫ t in vilenkinZeroInterval m N, a t ∂(vilenkinMeasure m) = 0)
    (hbdd : ∀ t, ‖a t‖ ≤ A_norm) (x : VilenkinGroup m) :
    ‖vilenkinRieszLogMean m n a x‖ ≤
      (harmonic n : ℝ)⁻¹ * (2 * A_norm *
        ((∫ t in vilenkinZeroInterval m N,
            (∑ j ∈ Finset.Icc (vilenkinModulus m N + 1) n,
              ‖vilenkinFejerKernel m j (x - t)‖ / ((j : ℝ) + 1)) ∂(vilenkinMeasure m)) +
          ∫ t in vilenkinZeroInterval m N,
            ‖vilenkinFejerKernel m (n + 1) (x - t)‖ ∂(vilenkinMeasure m))) := by
  have hMN_pos : 1 ≤ vilenkinModulus m N := vilenkinModulus_pos m N
  have hn1 : 1 ≤ n := hMN_pos.trans hn.le
  have hl_pos : 0 < (harmonic n : ℝ) := harmonic_real_pos' hn1
  have hA0 : 0 ≤ A_norm := (norm_nonneg (a 0)).trans (hbdd 0)
  rw [vilenkinRieszLogMean_eq_abel_fejerMean m hn1 a x, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hl_pos.le]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hl_pos.le)
  have hvanish : ∀ j ≤ vilenkinModulus m N + 1, vilenkinFejerMean m j a x = 0 := fun j hj ↦
    vilenkinFejerMean_eq_zero_of_le_succ_of_support_vilenkinInterval hj
      (by rwa [← vilenkinZeroInterval_def]) (by rwa [← vilenkinZeroInterval_def]) x
  have hsum_trim : ∑ j ∈ Finset.Icc 2 n, ((j - 1 : ℕ) : ℂ)⁻¹ * vilenkinFejerMean m j a x =
      ∑ j ∈ Finset.Icc (vilenkinModulus m N + 2) n,
        ((j - 1 : ℕ) : ℂ)⁻¹ * vilenkinFejerMean m j a x := by
    symm
    refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)
    · simp only [Finset.mem_Icc] at hj ⊢; omega
    · simp only [Finset.mem_Icc] at hj hnot
      have hj_le : j ≤ vilenkinModulus m N + 1 := by
        by_contra hgt
        exact hnot ⟨by omega, hj.2⟩
      rw [hvanish j hj_le, mul_zero]
  rw [hsum_trim]
  have hpart1 : ‖∑ j ∈ Finset.Icc (vilenkinModulus m N + 2) n,
        ((j - 1 : ℕ) : ℂ)⁻¹ * vilenkinFejerMean m j a x‖ ≤
      2 * A_norm * ∫ t in vilenkinZeroInterval m N,
        (∑ j ∈ Finset.Icc (vilenkinModulus m N + 1) n,
          ‖vilenkinFejerKernel m j (x - t)‖ / ((j : ℝ) + 1)) ∂(vilenkinMeasure m) := by
    rw [integral_finsetSum _ fun j _ ↦ (integrable_vilenkinFejerKernel_sub_div j x).integrableOn,
      Finset.mul_sum]
    refine (norm_sum_le _ _).trans ?_
    have hsub_set : Finset.Icc (vilenkinModulus m N + 2) n ⊆
        Finset.Icc (vilenkinModulus m N + 1) n := fun j hj ↦ by
      simp only [Finset.mem_Icc] at hj ⊢; omega
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_set fun j _ _ ↦
        mul_nonneg (by positivity)
          (setIntegral_nonneg (measurableSet_vilenkinZeroInterval m N) fun _ _ ↦ by positivity))
    have hj3 : 3 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
    have hj1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < j - 1 by omega)
    have hjp1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have h2ratio : ((j - 1 : ℕ) : ℝ)⁻¹ ≤ 2 * ((j : ℝ) + 1)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hj1_pos,
        show 2 * ((j : ℝ) + 1)⁻¹ * ((j - 1 : ℕ) : ℝ) =
          2 * ((j - 1 : ℕ) : ℝ) / ((j : ℝ) + 1) by ring, one_le_div hjp1_pos]
      have hj_cast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hj3r : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj3
      linarith
    rw [norm_mul, norm_inv, Complex.norm_natCast, integral_div]
    calc ((j - 1 : ℕ) : ℝ)⁻¹ * ‖vilenkinFejerMean m j a x‖
        ≤ (2 * ((j : ℝ) + 1)⁻¹) * (A_norm * ∫ t in vilenkinZeroInterval m N,
            ‖vilenkinFejerKernel m j (x - t)‖ ∂(vilenkinMeasure m)) :=
          mul_le_mul h2ratio
            (norm_vilenkinFejerMean_le_setIntegral_zeroInterval ha_int hsupp hbdd j x)
            (norm_nonneg _) (by positivity)
      _ = 2 * A_norm * ((∫ t in vilenkinZeroInterval m N,
            ‖vilenkinFejerKernel m j (x - t)‖ ∂(vilenkinMeasure m)) / ((j : ℝ) + 1)) := by
          rw [div_eq_mul_inv]; ring
  have hpart2 : ‖((n + 1 : ℕ) : ℂ) / (n : ℂ) * vilenkinFejerMean m (n + 1) a x‖ ≤
      2 * A_norm * ∫ t in vilenkinZeroInterval m N,
        ‖vilenkinFejerKernel m (n + 1) (x - t)‖ ∂(vilenkinMeasure m) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hratio_le : ((n + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hn_pos]; push_cast
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast, mul_assoc]
    exact mul_le_mul hratio_le
      (norm_vilenkinFejerMean_le_setIntegral_zeroInterval ha_int hsupp hbdd (n + 1) x)
      (norm_nonneg _) zero_le_two
  exact (norm_add_le _ _).trans ((add_le_add hpart1 hpart2).trans_eq (by ring))

/-- Off-support Riesz logarithmic mean bound on a two-jump shell
`I_{l + 1}(xk • e_k + xl • e_l)` (`k < l < N`, `M_N < n`) for a mean-zero function `a` supported in
`vilenkinZeroInterval m N` with `‖a t‖ ≤ A_norm`. -/
theorem norm_vilenkinRieszLogMean_le_of_mem_twoJump
    {m : ℕ → ℕ} {B N n k l xk xl : ℕ} {a : VilenkinGroup m → ℂ} {A_norm : ℝ}
    {x : VilenkinGroup m}
    (hm : ∀ j, 2 ≤ m j) (hB : ∀ j, m j ≤ B) (hkl : k < l) (hlN : l < N)
    (hxk_pos : 1 ≤ xk) (hxk_lt : xk < m k) (hxl_pos : 1 ≤ xl) (hxl_lt : xl < m l)
    (hx : x ∈ vilenkinInterval m (l + 1)
      ((xk : ℕ) • vilenkinBasisElem m k + (xl : ℕ) • vilenkinBasisElem m l))
    (ha_int : Integrable a (vilenkinMeasure m))
    (hsupp : ∀ t ∉ vilenkinZeroInterval m N, a t = 0)
    (hmean : ∫ t in vilenkinZeroInterval m N, a t ∂(vilenkinMeasure m) = 0)
    (hbdd : ∀ t, ‖a t‖ ≤ A_norm) (hn : vilenkinModulus m N < n) :
    ‖vilenkinRieszLogMean m n a x‖ ≤
      4 * (11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) * A_norm * (vilenkinModulus m k : ℝ) *
        (vilenkinModulus m l : ℝ) / ((harmonic n : ℝ) * (vilenkinModulus m N : ℝ) ^ 2) := by
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by have := hm j; omega⟩
  set C₀ : ℝ := 11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)
  have hMN_pos : 1 ≤ vilenkinModulus m N := vilenkinModulus_pos m N
  have hMN_rpos : (0 : ℝ) < (vilenkinModulus m N : ℝ) := Nat.cast_pos.mpr hMN_pos
  have hl_pos : 0 < (harmonic n : ℝ) := harmonic_real_pos' (hMN_pos.trans hn.le)
  have hA0 : 0 ≤ A_norm := (norm_nonneg (a 0)).trans (hbdd 0)
  have hsum_bd := setIntegral_sum_norm_vilenkinFejerKernel_div_le_of_mem_twoJump
    hm hB hkl hlN hxk_pos hxk_lt hxl_pos hxl_lt hx (n := n)
  have hlast_bd : ∫ t in vilenkinZeroInterval m N,
        ‖vilenkinFejerKernel m (n + 1) (x - t)‖ ∂(vilenkinMeasure m) ≤
      C₀ * (vilenkinModulus m k : ℝ) * (vilenkinModulus m l : ℝ) /
        ((vilenkinModulus m N : ℝ) ^ 2) := by
    have hn1_ge : vilenkinModulus m N ≤ n + 1 := by omega
    have hn1_rge : (vilenkinModulus m N : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn1_ge
    refine (setIntegral_norm_vilenkinFejerKernel_sub_le_of_mem_twoJump
      hm hB hkl hlN hxk_pos hxk_lt hxl_pos hxl_lt hx hn1_ge).trans ?_
    rw [show C₀ * (vilenkinModulus m l : ℝ) * (vilenkinModulus m k : ℝ) =
      C₀ * (vilenkinModulus m k : ℝ) * (vilenkinModulus m l : ℝ) by ring]
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hn1_rge hMN_rpos.le)).trans_eq ?_
    rw [sq]
  refine (norm_vilenkinRieszLogMean_le_fejer_tail_of_support hn ha_int hsupp hmean hbdd x).trans ?_
  calc (harmonic n : ℝ)⁻¹ * (2 * A_norm * (_ + _))
      ≤ (harmonic n : ℝ)⁻¹ * (2 * A_norm *
          (C₀ * (vilenkinModulus m k : ℝ) * (vilenkinModulus m l : ℝ) /
            ((vilenkinModulus m N : ℝ) ^ 2) +
          C₀ * (vilenkinModulus m k : ℝ) * (vilenkinModulus m l : ℝ) /
            ((vilenkinModulus m N : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (add_le_add hsum_bd hlast_bd) (by positivity))
          (inv_nonneg.mpr hl_pos.le)
    _ = 4 * C₀ * A_norm * (vilenkinModulus m k : ℝ) * (vilenkinModulus m l : ℝ) /
          ((harmonic n : ℝ) * (vilenkinModulus m N : ℝ) ^ 2) := by
        field_simp [hl_pos.ne', hMN_rpos.ne']; ring

/-- Off-support Riesz logarithmic mean bound on a single-jump shell `I_N(xk • e_k)` (`k < N`,
`M_N < n`) for a mean-zero function `a` supported in `vilenkinZeroInterval m N` with
`‖a t‖ ≤ A_norm`. -/
theorem norm_vilenkinRieszLogMean_le_of_mem_singleJump
    {m : ℕ → ℕ} {B N n k xk : ℕ} {a : VilenkinGroup m → ℂ} {A_norm : ℝ}
    {x : VilenkinGroup m}
    (hm : ∀ j, 2 ≤ m j) (hB : ∀ j, m j ≤ B) (hkN : k < N)
    (hxk_pos : 1 ≤ xk) (hxk_lt : xk < m k)
    (hx : x ∈ vilenkinInterval m N ((xk : ℕ) • vilenkinBasisElem m k))
    (ha_int : Integrable a (vilenkinMeasure m))
    (hsupp : ∀ t ∉ vilenkinZeroInterval m N, a t = 0)
    (hmean : ∫ t in vilenkinZeroInterval m N, a t ∂(vilenkinMeasure m) = 0)
    (hbdd : ∀ t, ‖a t‖ ≤ A_norm) (hn : vilenkinModulus m N < n) :
    ‖vilenkinRieszLogMean m n a x‖ ≤
      4 * (11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) * A_norm * (vilenkinModulus m k : ℝ) /
        (vilenkinModulus m N : ℝ) := by
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by have := hm j; omega⟩
  set C₀ : ℝ := 11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)
  have hMN_pos : 1 ≤ vilenkinModulus m N := vilenkinModulus_pos m N
  have hMN_rpos : (0 : ℝ) < (vilenkinModulus m N : ℝ) := Nat.cast_pos.mpr hMN_pos
  have hn1 : 1 ≤ n := hMN_pos.trans hn.le
  have hl_pos : 0 < (harmonic n : ℝ) := harmonic_real_pos' hn1
  have hl1 : 1 ≤ (harmonic n : ℝ) := one_le_harmonic_real' hn1
  have hA0 : 0 ≤ A_norm := (norm_nonneg (a 0)).trans (hbdd 0)
  have hsum_bd := setIntegral_sum_norm_vilenkinFejerKernel_div_le_of_mem_singleJump
    hm hB hkN hxk_pos hxk_lt hx (n := n)
  have hlast_bd : ∫ t in vilenkinZeroInterval m N,
        ‖vilenkinFejerKernel m (n + 1) (x - t)‖ ∂(vilenkinMeasure m) ≤
      C₀ * (vilenkinModulus m k : ℝ) / (vilenkinModulus m N : ℝ) * (harmonic n : ℝ) := by
    refine (setIntegral_norm_vilenkinFejerKernel_sub_le_of_mem_singleJump
      hm hB hkN hxk_pos hxk_lt hx (by omega)).trans ?_
    exact le_mul_of_one_le_right (by positivity) hl1
  refine (norm_vilenkinRieszLogMean_le_fejer_tail_of_support hn ha_int hsupp hmean hbdd x).trans ?_
  calc (harmonic n : ℝ)⁻¹ * (2 * A_norm * (_ + _))
      ≤ (harmonic n : ℝ)⁻¹ * (2 * A_norm *
          (C₀ * (vilenkinModulus m k : ℝ) / (vilenkinModulus m N : ℝ) * (harmonic n : ℝ) +
            C₀ * (vilenkinModulus m k : ℝ) / (vilenkinModulus m N : ℝ) * (harmonic n : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (add_le_add hsum_bd hlast_bd) (by positivity))
          (inv_nonneg.mpr hl_pos.le)
    _ = 4 * C₀ * A_norm * (vilenkinModulus m k : ℝ) / (vilenkinModulus m N : ℝ) := by
        field_simp [hl_pos.ne', hMN_rpos.ne']; ring

private lemma n_mul_log_two_le_log_succ_of_gt_vilenkinModulus {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j)
    {N n : ℕ} (hn : vilenkinModulus m N < n) :
    (N : ℝ) * Real.log 2 ≤ Real.log ((n : ℝ) + 1) := by
  have h2N : (2 : ℝ) ^ N ≤ (n : ℝ) + 1 := by
    have hnat : 2 ^ N ≤ n + 1 := (two_pow_le_vilenkinModulus hm N).trans (by omega)
    exact_mod_cast hnat
  calc (N : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ N) := (Real.log_pow 2 N).symm
    _ ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log (by positivity) h2N

/-- Critical-index (`p = 1 / 2`) off-support shell bound
`‖R_n a(x)‖ / log(n + 1) ≤ 4 * C₀ / (log 2)^2 * M_k * M_l / N^2` on a two-jump shell
`I_{l + 1}(xk • e_k + xl • e_l)` (`k < l < N`, `M_N < n`) for a `1 / 2`-atom `a` supported in
`vilenkinZeroInterval m N`. -/
theorem norm_vilenkinRieszLogMean_div_log_le_of_mem_twoJump
    {m : ℕ → ℕ} {B N n k l xk xl : ℕ} {a : VilenkinGroup m → ℂ} {x : VilenkinGroup m}
    (hm : ∀ j, 2 ≤ m j) (hB : ∀ j, m j ≤ B) (hkl : k < l) (hlN : l < N)
    (hxk_pos : 1 ≤ xk) (hxk_lt : xk < m k) (hxl_pos : 1 ≤ xl) (hxl_lt : xl < m l)
    (hx : x ∈ vilenkinInterval m (l + 1)
      ((xk : ℕ) • vilenkinBasisElem m k + (xl : ℕ) • vilenkinBasisElem m l))
    (ha_int : Integrable a (vilenkinMeasure m))
    (hsupp : ∀ t ∉ vilenkinZeroInterval m N, a t = 0)
    (hmean : ∫ t in vilenkinZeroInterval m N, a t ∂(vilenkinMeasure m) = 0)
    (hbdd : ∀ t, ‖a t‖ ≤ (vilenkinModulus m N : ℝ) ^ 2)
    (hn : vilenkinModulus m N < n) :
    ‖vilenkinRieszLogMean m n a x‖ / Real.log ((n : ℝ) + 1) ≤
      4 * (11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) / (Real.log 2) ^ 2 *
        (vilenkinModulus m k : ℝ) * (vilenkinModulus m l : ℝ) / ((N : ℝ) ^ 2) := by
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by have := hm j; omega⟩
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNlog_pos : 0 < (N : ℝ) * Real.log 2 := mul_pos hN_rpos hlog2_pos
  have hlog_ge : (N : ℝ) * Real.log 2 ≤ Real.log ((n : ℝ) + 1) :=
    n_mul_log_two_le_log_succ_of_gt_vilenkinModulus hm hn
  have hlog_pos : 0 < Real.log ((n : ℝ) + 1) := hNlog_pos.trans_le hlog_ge
  have hharm_ge : (N : ℝ) * Real.log 2 ≤ (harmonic n : ℝ) :=
    hlog_ge.trans (by simpa [Nat.cast_add, Nat.cast_one] using log_add_one_le_harmonic n)
  have hharm_pos : 0 < (harmonic n : ℝ) := hNlog_pos.trans_le hharm_ge
  have hMN_rpos : (0 : ℝ) < (vilenkinModulus m N : ℝ) := Nat.cast_pos.mpr (vilenkinModulus_pos m N)
  have hbase := norm_vilenkinRieszLogMean_le_of_mem_twoJump
    hm hB hkl hlN hxk_pos hxk_lt hxl_pos hxl_lt hx ha_int hsupp hmean hbdd hn
  have hcancel : 4 * (11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) * (vilenkinModulus m N : ℝ) ^ 2 *
        (vilenkinModulus m k : ℝ) * (vilenkinModulus m l : ℝ) /
          ((harmonic n : ℝ) * (vilenkinModulus m N : ℝ) ^ 2) =
      4 * (11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) * (vilenkinModulus m k : ℝ) *
        (vilenkinModulus m l : ℝ) / (harmonic n : ℝ) := by
    field_simp [hharm_pos.ne', hMN_rpos.ne']
  rw [hcancel] at hbase
  calc ‖vilenkinRieszLogMean m n a x‖ / Real.log ((n : ℝ) + 1)
      ≤ (4 * (11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) * (vilenkinModulus m k : ℝ) *
          (vilenkinModulus m l : ℝ) / (harmonic n : ℝ)) / Real.log ((n : ℝ) + 1) :=
        div_le_div_of_nonneg_right hbase hlog_pos.le
    _ = 4 * (11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) * (vilenkinModulus m k : ℝ) *
          (vilenkinModulus m l : ℝ) / ((harmonic n : ℝ) * Real.log ((n : ℝ) + 1)) :=
        div_div _ _ _
    _ ≤ 4 * (11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) * (vilenkinModulus m k : ℝ) *
          (vilenkinModulus m l : ℝ) / (((N : ℝ) * Real.log 2) * ((N : ℝ) * Real.log 2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul hharm_ge hlog_ge hNlog_pos.le hharm_pos.le)
    _ = 4 * (11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) / (Real.log 2) ^ 2 *
          (vilenkinModulus m k : ℝ) * (vilenkinModulus m l : ℝ) / ((N : ℝ) ^ 2) := by
        field_simp [hN_rpos.ne', hlog2_pos.ne']

/-- Critical-index (`p = 1 / 2`) off-support shell bound
`‖R_n a(x)‖ / log(n + 1) ≤ 4 * C₀ / log 2 * M_N * M_k / N` on a single-jump shell `I_N(xk • e_k)`
(`k < N`, `M_N < n`) for a `1 / 2`-atom `a` supported in `vilenkinZeroInterval m N`. -/
theorem norm_vilenkinRieszLogMean_div_log_le_of_mem_singleJump
    {m : ℕ → ℕ} {B N n k xk : ℕ} {a : VilenkinGroup m → ℂ} {x : VilenkinGroup m}
    (hm : ∀ j, 2 ≤ m j) (hB : ∀ j, m j ≤ B) (hkN : k < N)
    (hxk_pos : 1 ≤ xk) (hxk_lt : xk < m k)
    (hx : x ∈ vilenkinInterval m N ((xk : ℕ) • vilenkinBasisElem m k))
    (ha_int : Integrable a (vilenkinMeasure m))
    (hsupp : ∀ t ∉ vilenkinZeroInterval m N, a t = 0)
    (hmean : ∫ t in vilenkinZeroInterval m N, a t ∂(vilenkinMeasure m) = 0)
    (hbdd : ∀ t, ‖a t‖ ≤ (vilenkinModulus m N : ℝ) ^ 2)
    (hn : vilenkinModulus m N < n) :
    ‖vilenkinRieszLogMean m n a x‖ / Real.log ((n : ℝ) + 1) ≤
      4 * (11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) / Real.log 2 *
        (vilenkinModulus m N : ℝ) * (vilenkinModulus m k : ℝ) / (N : ℝ) := by
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by have := hm j; omega⟩
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNlog_pos : 0 < (N : ℝ) * Real.log 2 := mul_pos hN_rpos hlog2_pos
  have hlog_ge : (N : ℝ) * Real.log 2 ≤ Real.log ((n : ℝ) + 1) :=
    n_mul_log_two_le_log_succ_of_gt_vilenkinModulus hm hn
  have hlog_pos : 0 < Real.log ((n : ℝ) + 1) := hNlog_pos.trans_le hlog_ge
  have hMN_rpos : (0 : ℝ) < (vilenkinModulus m N : ℝ) := Nat.cast_pos.mpr (vilenkinModulus_pos m N)
  have hbase := norm_vilenkinRieszLogMean_le_of_mem_singleJump
    hm hB hkN hxk_pos hxk_lt hx ha_int hsupp hmean hbdd hn
  calc ‖vilenkinRieszLogMean m n a x‖ / Real.log ((n : ℝ) + 1)
      ≤ (4 * (11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) * (vilenkinModulus m N : ℝ) ^ 2 *
          (vilenkinModulus m k : ℝ) / (vilenkinModulus m N : ℝ)) / Real.log ((n : ℝ) + 1) :=
        div_le_div_of_nonneg_right hbase hlog_pos.le
    _ = 4 * (11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) * (vilenkinModulus m N : ℝ) *
          (vilenkinModulus m k : ℝ) / Real.log ((n : ℝ) + 1) := by
        field_simp [hMN_rpos.ne', hlog_pos.ne']
    _ ≤ 4 * (11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) * (vilenkinModulus m N : ℝ) *
          (vilenkinModulus m k : ℝ) / ((N : ℝ) * Real.log 2) :=
        div_le_div_of_nonneg_left (by positivity) hNlog_pos hlog_ge
    _ = 4 * (11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) / Real.log 2 *
          (vilenkinModulus m N : ℝ) * (vilenkinModulus m k : ℝ) / (N : ℝ) := by
        field_simp [hN_rpos.ne', hlog2_pos.ne']

/-- Subcritical (`0 < p < 1 / 2`) off-support shell bound
`log(n + 1) * ‖R_n a(x)‖ / (n + 1)^(1 / p - 2) ≤ 4 * C₀ * M_k * M_l` on a two-jump shell
`I_{l + 1}(xk • e_k + xl • e_l)` (`k < l < N`, `M_N < n`) for a `p`-atom `a` supported in
`vilenkinZeroInterval m N`. -/
theorem log_mul_norm_vilenkinRieszLogMean_div_rpow_le_of_mem_twoJump
    {m : ℕ → ℕ} {B N n k l xk xl : ℕ} {p : ℝ} {a : VilenkinGroup m → ℂ} {x : VilenkinGroup m}
    (hm : ∀ j, 2 ≤ m j) (hB : ∀ j, m j ≤ B) (hp₀ : 0 < p) (hp₂ : p < 1 / 2)
    (hkl : k < l) (hlN : l < N)
    (hxk_pos : 1 ≤ xk) (hxk_lt : xk < m k) (hxl_pos : 1 ≤ xl) (hxl_lt : xl < m l)
    (hx : x ∈ vilenkinInterval m (l + 1)
      ((xk : ℕ) • vilenkinBasisElem m k + (xl : ℕ) • vilenkinBasisElem m l))
    (ha_int : Integrable a (vilenkinMeasure m))
    (hsupp : ∀ t ∉ vilenkinZeroInterval m N, a t = 0)
    (hmean : ∫ t in vilenkinZeroInterval m N, a t ∂(vilenkinMeasure m) = 0)
    (hbdd : ∀ t, ‖a t‖ ≤ (vilenkinModulus m N : ℝ) ^ (1 / p))
    (hn : vilenkinModulus m N < n) :
    Real.log ((n : ℝ) + 1) * ‖vilenkinRieszLogMean m n a x‖ /
        (((n : ℝ) + 1) ^ (1 / p - 2)) ≤
      4 * (11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) * (vilenkinModulus m k : ℝ) *
        (vilenkinModulus m l : ℝ) := by
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by have := hm j; omega⟩
  have hr : 0 < 1 / p - 2 := sub_pos.mpr (two_lt_one_div_of_lt_half' hp₀ hp₂)
  have hMN_pos : 1 ≤ vilenkinModulus m N := vilenkinModulus_pos m N
  have hMN_rpos : (0 : ℝ) < (vilenkinModulus m N : ℝ) := Nat.cast_pos.mpr hMN_pos
  have hl_pos : 0 < (harmonic n : ℝ) := harmonic_real_pos' (hMN_pos.trans hn.le)
  have hlog_nonneg : 0 ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hlog_le_harm : Real.log ((n : ℝ) + 1) ≤ (harmonic n : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using log_add_one_le_harmonic n
  have hMN_le_n1 : (vilenkinModulus m N : ℝ) ≤ (n : ℝ) + 1 := by
    exact_mod_cast (show vilenkinModulus m N ≤ n + 1 by omega)
  have hrpow_pos : 0 < ((n : ℝ) + 1) ^ (1 / p - 2) := Real.rpow_pos_of_pos (by positivity) _
  have hrpow_ge : (vilenkinModulus m N : ℝ) ^ (1 / p - 2) ≤ ((n : ℝ) + 1) ^ (1 / p - 2) :=
    Real.rpow_le_rpow hMN_rpos.le hMN_le_n1 hr.le
  have hMN_rpow_eq : (vilenkinModulus m N : ℝ) ^ (1 / p) / ((vilenkinModulus m N : ℝ) ^ 2) =
      (vilenkinModulus m N : ℝ) ^ (1 / p - 2) := by
    rw [← Real.rpow_natCast (vilenkinModulus m N : ℝ) 2, ← Real.rpow_sub hMN_rpos, Nat.cast_ofNat]
  have hbase := norm_vilenkinRieszLogMean_le_of_mem_twoJump
    hm hB hkl hlN hxk_pos hxk_lt hxl_pos hxl_lt hx ha_int hsupp hmean hbdd hn
  set K := 4 * (11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) * (vilenkinModulus m k : ℝ) *
    (vilenkinModulus m l : ℝ)
  have hK_nonneg : 0 ≤ K := by dsimp only [K]; positivity
  have hbase' : ‖vilenkinRieszLogMean m n a x‖ ≤
      K * ((vilenkinModulus m N : ℝ) ^ (1 / p - 2) / (harmonic n : ℝ)) := by
    refine hbase.trans_eq ?_
    rw [← hMN_rpow_eq]; dsimp only [K]; field_simp [hl_pos.ne', hMN_rpos.ne']
  calc Real.log ((n : ℝ) + 1) * ‖vilenkinRieszLogMean m n a x‖ / (((n : ℝ) + 1) ^ (1 / p - 2))
      ≤ Real.log ((n : ℝ) + 1) *
          (K * ((vilenkinModulus m N : ℝ) ^ (1 / p - 2) / (harmonic n : ℝ))) /
            (((n : ℝ) + 1) ^ (1 / p - 2)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbase' hlog_nonneg) hrpow_pos.le
    _ = K * ((Real.log ((n : ℝ) + 1) / (harmonic n : ℝ)) *
          ((vilenkinModulus m N : ℝ) ^ (1 / p - 2) / (((n : ℝ) + 1) ^ (1 / p - 2)))) := by
        field_simp [hl_pos.ne', hrpow_pos.ne']
    _ ≤ K * (1 * 1) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (by positivity) zero_le_one) hK_nonneg
        · exact div_le_one_of_le₀ hlog_le_harm hl_pos.le
        · exact div_le_one_of_le₀ hrpow_ge hrpow_pos.le
    _ = K := by ring

/-- Subcritical (`0 < p < 1 / 2`) off-support shell bound
`log(n + 1) * ‖R_n a(x)‖ / (n + 1)^(1 / p - 2) ≤ 4 * C₀ * ((1 / p - 2)⁻¹ + N * log B) * M_N * M_k`
on a single-jump shell `I_N(xk • e_k)` (`k < N`, `M_N < n`) for a `p`-atom `a` supported in
`vilenkinZeroInterval m N`. -/
theorem log_mul_norm_vilenkinRieszLogMean_div_rpow_le_of_mem_singleJump
    {m : ℕ → ℕ} {B N n k xk : ℕ} {p : ℝ} {a : VilenkinGroup m → ℂ} {x : VilenkinGroup m}
    (hm : ∀ j, 2 ≤ m j) (hB : ∀ j, m j ≤ B) (hp₀ : 0 < p) (hp₂ : p < 1 / 2)
    (hkN : k < N) (hxk_pos : 1 ≤ xk) (hxk_lt : xk < m k)
    (hx : x ∈ vilenkinInterval m N ((xk : ℕ) • vilenkinBasisElem m k))
    (ha_int : Integrable a (vilenkinMeasure m))
    (hsupp : ∀ t ∉ vilenkinZeroInterval m N, a t = 0)
    (hmean : ∫ t in vilenkinZeroInterval m N, a t ∂(vilenkinMeasure m) = 0)
    (hbdd : ∀ t, ‖a t‖ ≤ (vilenkinModulus m N : ℝ) ^ (1 / p))
    (hn : vilenkinModulus m N < n) :
    Real.log ((n : ℝ) + 1) * ‖vilenkinRieszLogMean m n a x‖ /
        (((n : ℝ) + 1) ^ (1 / p - 2)) ≤
      4 * (11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) * ((1 / p - 2)⁻¹ + (N : ℝ) * Real.log (B : ℝ)) *
        (vilenkinModulus m N : ℝ) * (vilenkinModulus m k : ℝ) := by
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by have := hm j; omega⟩
  set r : ℝ := 1 / p - 2
  have hr : 0 < r := sub_pos.mpr (two_lt_one_div_of_lt_half' hp₀ hp₂)
  have hMN_pos : 1 ≤ vilenkinModulus m N := vilenkinModulus_pos m N
  have hMN_rpos : (0 : ℝ) < (vilenkinModulus m N : ℝ) := Nat.cast_pos.mpr hMN_pos
  have hMN_le_BN : (vilenkinModulus m N : ℝ) ≤ (B : ℝ) ^ N := by
    have hnat : ∀ N : ℕ, vilenkinModulus m N ≤ B ^ N := fun N ↦ by
      induction N with
      | zero => simp
      | succ j ih =>
        rw [vilenkinModulus_succ, pow_succ']
        exact Nat.mul_le_mul (hB j) ih
    exact_mod_cast hnat N
  have hlog_MN : Real.log (vilenkinModulus m N : ℝ) ≤ (N : ℝ) * Real.log (B : ℝ) := by
    calc Real.log (vilenkinModulus m N : ℝ)
        ≤ Real.log ((B : ℝ) ^ N) := Real.log_le_log hMN_rpos hMN_le_BN
      _ = (N : ℝ) * Real.log (B : ℝ) := Real.log_pow (B : ℝ) N
  set u : ℝ := ((n : ℝ) + 1) / (vilenkinModulus m N : ℝ)
  have hu1 : 1 ≤ u := by
    dsimp only [u]; rw [one_le_div hMN_rpos]
    exact_mod_cast (show vilenkinModulus m N ≤ n + 1 by omega)
  have hu_pos : 0 < u := zero_lt_one.trans_le hu1
  have hur_ge1 : 1 ≤ u ^ r := Real.one_le_rpow hu1 hr.le
  have hur_pos : 0 < u ^ r := zero_lt_one.trans_le hur_ge1
  have hn1_eq : (n : ℝ) + 1 = u * (vilenkinModulus m N : ℝ) := by
    dsimp only [u]; exact (div_mul_cancel₀ _ hMN_rpos.ne').symm
  have hlog_factor : Real.log ((n : ℝ) + 1) / (u ^ r) ≤ r⁻¹ + (N : ℝ) * Real.log (B : ℝ) := by
    rw [hn1_eq, Real.log_mul hu_pos.ne' hMN_rpos.ne', add_div]
    have h1 : Real.log u / (u ^ r) ≤ r⁻¹ := by
      rw [div_le_iff₀ hur_pos, inv_mul_eq_div]; exact log_le_rpow_div' hu1 hr
    have h2 : Real.log (vilenkinModulus m N : ℝ) / (u ^ r) ≤ (N : ℝ) * Real.log (B : ℝ) := by
      have hlog_MN_nonneg : 0 ≤ Real.log (vilenkinModulus m N : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hMN_pos)
      exact (div_le_self hlog_MN_nonneg hur_ge1).trans hlog_MN
    linarith
  have hMN_rpow : (vilenkinModulus m N : ℝ) ^ (1 / p) / (vilenkinModulus m N : ℝ) =
      (vilenkinModulus m N : ℝ) ^ r * (vilenkinModulus m N : ℝ) := by
    have hsub : 1 / p = r + 2 := by dsimp only [r]; ring
    rw [hsub, Real.rpow_add hMN_rpos, Real.rpow_ofNat, sq]
    field_simp [hMN_rpos.ne']
  have hn1_rpow : ((n : ℝ) + 1) ^ r = u ^ r * (vilenkinModulus m N : ℝ) ^ r := by
    rw [hn1_eq, Real.mul_rpow hu_pos.le hMN_rpos.le]
  have hMNr_pos : 0 < (vilenkinModulus m N : ℝ) ^ r := Real.rpow_pos_of_pos hMN_rpos r
  have hrpow_n1_pos : 0 < ((n : ℝ) + 1) ^ r := by rw [hn1_rpow]; positivity
  have hlog_nonneg : 0 ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hbase := norm_vilenkinRieszLogMean_le_of_mem_singleJump
    hm hB hkN hxk_pos hxk_lt hx ha_int hsupp hmean hbdd hn
  set C₁ := 4 * (11 / 8 * (B : ℝ) ^ 2 + (B : ℝ))
  calc Real.log ((n : ℝ) + 1) * ‖vilenkinRieszLogMean m n a x‖ / (((n : ℝ) + 1) ^ r)
      ≤ Real.log ((n : ℝ) + 1) *
          (C₁ * (vilenkinModulus m N : ℝ) ^ (1 / p) * (vilenkinModulus m k : ℝ) /
            (vilenkinModulus m N : ℝ)) / (((n : ℝ) + 1) ^ r) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbase hlog_nonneg) hrpow_n1_pos.le
    _ = C₁ * (Real.log ((n : ℝ) + 1) / (u ^ r)) *
          (vilenkinModulus m N : ℝ) * (vilenkinModulus m k : ℝ) := by
        have hrew : C₁ * (vilenkinModulus m N : ℝ) ^ (1 / p) * (vilenkinModulus m k : ℝ) /
              (vilenkinModulus m N : ℝ) =
            C₁ * ((vilenkinModulus m N : ℝ) ^ (1 / p) / (vilenkinModulus m N : ℝ)) *
              (vilenkinModulus m k : ℝ) := by ring
        rw [hrew, hMN_rpow, hn1_rpow]
        field_simp [hur_pos.ne', hMNr_pos.ne']
    _ ≤ C₁ * (r⁻¹ + (N : ℝ) * Real.log (B : ℝ)) *
          (vilenkinModulus m N : ℝ) * (vilenkinModulus m k : ℝ) := by
        have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
        gcongr

/-! ### 2. Source Statement-Discrepancy Witnesses -/

/-- Counterexample witness on the ternary Vilenkin group `m = fun _ ↦ 3` (`A = 1, t = 0`,
`x = 2 • e_0`) and the Walsh–Paley group `m = fun _ ↦ 2` (`A = 1, x = 0`):
on `m = fun _ ↦ 3`, `x ∈ I_0 \ I_1`, `x ∉ I_1(e_0)`, and `x ∉ I_1`, yet `K_{2^1}(x) = 1 / 2 ≠ 0`
and `K_{M_1}(x) ≠ 0`; on `m = fun _ ↦ 2`, `K_{2^1}(0) = 1 / 2 ≠ (2^1 + 1) / 2`. -/
theorem ternary_gat_fejerKernel_discrepancy :
    let m₃ := fun _ : ℕ ↦ 3
    let x : VilenkinGroup m₃ := (2 : ℕ) • vilenkinBasisElem m₃ 0
    (0 < 1 ∧
      x ∈ vilenkinZeroInterval m₃ 0 \ vilenkinZeroInterval m₃ 1 ∧
      x ∉ vilenkinInterval m₃ 1 (vilenkinBasisElem m₃ 0) ∧
      x ∉ vilenkinZeroInterval m₃ 1 ∧
      vilenkinFejerKernel m₃ (2 ^ 1) x = 1 / 2 ∧
      vilenkinFejerKernel m₃ (2 ^ 1) x ≠ 0 ∧
      vilenkinFejerKernel m₃ (vilenkinModulus m₃ 1) x ≠ 0) ∧
    (vilenkinFejerKernel (fun _ : ℕ ↦ 2) (2 ^ 1) 0 = 1 / 2 ∧
      vilenkinFejerKernel (fun _ : ℕ ↦ 2) (2 ^ 1) 0 ≠ ((2 : ℂ) ^ 1 + 1) / 2) := by
  intro m₃ x
  have hx0_val : (x 0).val = 2 := by
    dsimp only [x]; rw [nsmul_vilenkinBasisElem_self]; decide
  have hx0_ne0 : x 0 ≠ 0 := by
    intro h0; rw [h0, ZMod.val_zero] at hx0_val; omega
  have hx_not_I1 : x ∉ vilenkinZeroInterval m₃ 1 := fun hmem ↦
    hx0_ne0 (mem_vilenkinZeroInterval.mp hmem 0 Nat.zero_lt_one)
  have hx_sdiff : x ∈ vilenkinZeroInterval m₃ 0 \ vilenkinZeroInterval m₃ 1 :=
    ⟨by simp, hx_not_I1⟩
  have hx_not_e0 : x ∉ vilenkinInterval m₃ 1 (vilenkinBasisElem m₃ 0) := fun hmem ↦ by
    have h := congrArg ZMod.val (mem_vilenkinInterval.mp hmem 0 Nat.zero_lt_one)
    rw [hx0_val, vilenkinBasisElem_self] at h
    exact absurd h (by decide)
  have hK2 : vilenkinFejerKernel m₃ (2 ^ 1) x = 1 / 2 := by
    rw [show (2 ^ 1 : ℕ) = 2 by norm_num, vilenkinFejerKernel_def, Finset.sum_range_succ,
      Finset.sum_range_one, vilenkinDirichletKernel_zero, vilenkinDirichletKernel_one]
    norm_num
  have hKM1_ne : vilenkinFejerKernel m₃ (vilenkinModulus m₃ 1) x ≠ 0 := by
    have hx_mem_2e0 : x ∈ vilenkinInterval m₃ 1 (((x 0).val : ℕ) • vilenkinBasisElem m₃ 0) := by
      rw [hx0_val]; exact self_mem_vilenkinInterval m₃ 1 x
    rw [vilenkinFejerKernel_vilenkinModulus_of_mem_sdiff_of_mem Nat.zero_lt_one hx_sdiff hx_mem_2e0,
      vilenkinModulus_zero, Nat.cast_one]
    refine div_ne_zero one_ne_zero (sub_ne_zero.mpr ?_)
    rw [ne_eq, eq_comm, vilenkinRademacher_eq_one_iff]
    exact hx0_ne0
  have hWP : vilenkinFejerKernel (fun _ : ℕ ↦ 2) (2 ^ 1) 0 = 1 / 2 := by
    rw [walshPaley_vilenkinFejerKernel_two_pow_of_mem_vilenkinZeroInterval
      (zero_mem_vilenkinZeroInterval _ 1)]
    norm_num
  exact ⟨⟨Nat.zero_lt_one, hx_sdiff, hx_not_e0, hx_not_I1, hK2,
    by rw [hK2]; norm_num, hKM1_ne⟩, ⟨hWP, by rw [hWP]; norm_num⟩⟩

/-- Counterexample witness on the Walsh–Paley group `m = fun _ ↦ 2`:
1. At `M = 1`, `e_0 ∈ (I_1)ᶜ` whereas the `k ≥ 1` single-jump union over `Finset.Ico 1 1` is `∅`.
2. At `n = 1` and `f = fun _ ↦ 1`, `R_1 f(0) = 1` and `L_1(0) = 1`, whereas the literal 1-indexed
   Abel expression `l_1⁻¹ * ∑ j ∈ Finset.Icc 1 0, σ_j f(0) / (j + 1) + σ_1 f(0) / l_1` equals `0`
   (and similarly for `K_j` / `K_1`). -/
theorem walshPaley_compl_one_and_abel_index_discrepancy :
    let m₂ := fun _ : ℕ ↦ 2
    let f : VilenkinGroup m₂ → ℂ := fun _ ↦ 1
    (vilenkinBasisElem m₂ 0 ∈ (vilenkinZeroInterval m₂ 1)ᶜ ∧
      (⋃ k ∈ Finset.Ico 1 1, ⋃ xk ∈ Finset.Ico 1 (m₂ k),
        vilenkinInterval m₂ 1 ((xk : ℕ) • vilenkinBasisElem m₂ k)) = ∅) ∧
    (vilenkinRieszLogMean m₂ 1 f 0 = 1 ∧
      ((harmonic 1 : ℝ) : ℂ)⁻¹ *
          (∑ j ∈ Finset.Icc 1 (1 - 1),
            vilenkinFejerMean m₂ j f 0 / ((j : ℂ) + 1)) +
        vilenkinFejerMean m₂ 1 f 0 / ((harmonic 1 : ℝ) : ℂ) = 0 ∧
      vilenkinRieszLogMean m₂ 1 f 0 ≠
        ((harmonic 1 : ℝ) : ℂ)⁻¹ *
            (∑ j ∈ Finset.Icc 1 (1 - 1),
              vilenkinFejerMean m₂ j f 0 / ((j : ℂ) + 1)) +
          vilenkinFejerMean m₂ 1 f 0 / ((harmonic 1 : ℝ) : ℂ)) ∧
    (vilenkinRieszLogKernel m₂ 1 0 = 1 ∧
      ((harmonic 1 : ℝ) : ℂ)⁻¹ *
          (∑ j ∈ Finset.Icc 1 (1 - 1),
            vilenkinFejerKernel m₂ j 0 / ((j : ℂ) + 1)) +
        vilenkinFejerKernel m₂ 1 0 / ((harmonic 1 : ℝ) : ℂ) = 0 ∧
      vilenkinRieszLogKernel m₂ 1 0 ≠
        ((harmonic 1 : ℝ) : ℂ)⁻¹ *
            (∑ j ∈ Finset.Icc 1 (1 - 1),
              vilenkinFejerKernel m₂ j 0 / ((j : ℂ) + 1)) +
          vilenkinFejerKernel m₂ 1 0 / ((harmonic 1 : ℝ) : ℂ)) := by
  intro m₂ f
  have he0_compl : vilenkinBasisElem m₂ 0 ∈ (vilenkinZeroInterval m₂ 1)ᶜ := by
    rw [walshPaley_compl_one_eq]; exact self_mem_vilenkinInterval m₂ 1 _
  have hR1 : vilenkinRieszLogMean m₂ 1 f 0 = 1 := by
    rw [vilenkinRieszLogMean_one, vilenkinPartialSum_def, Finset.sum_range_one,
      vilenkinFourierCoeff_zero_right, vilenkinChar_zero, mul_one]
    dsimp only [f]; rw [integral_const, probReal_univ, one_smul]
  have habel_f0 : ((harmonic 1 : ℝ) : ℂ)⁻¹ *
        (∑ j ∈ Finset.Icc 1 (1 - 1), vilenkinFejerMean m₂ j f 0 / ((j : ℂ) + 1)) +
      vilenkinFejerMean m₂ 1 f 0 / ((harmonic 1 : ℝ) : ℂ) = 0 := by simp
  have hL1 : vilenkinRieszLogKernel m₂ 1 0 = 1 := vilenkinRieszLogKernel_one m₂ 0
  have habel_K0 : ((harmonic 1 : ℝ) : ℂ)⁻¹ *
        (∑ j ∈ Finset.Icc 1 (1 - 1), vilenkinFejerKernel m₂ j 0 / ((j : ℂ) + 1)) +
      vilenkinFejerKernel m₂ 1 0 / ((harmonic 1 : ℝ) : ℂ) = 0 := by simp
  exact ⟨⟨he0_compl, by simp⟩,
    ⟨hR1, habel_f0, by rw [hR1, habel_f0]; exact one_ne_zero⟩,
    ⟨hL1, habel_K0, by rw [hL1, habel_K0]; exact one_ne_zero⟩⟩

end Papers.arxiv_1410_7975
