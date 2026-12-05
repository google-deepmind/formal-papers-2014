module

public import Papers.arxiv_1410_6416.AlternatingFejer

/-!
# Cylinder-Integral Fej\'er Kernel Estimates (`arXiv:1410.6416v1`)

This module proves the pointwise and cylinder-integral Vilenkin--Fej\'er kernel bounds on bounded
Vilenkin groups in Section 4 (Eqs. (8) and (9), repaired Eqs. (10)--(12), and Lemma 4), together
with explicit counterexamples to the unadjusted proof displays Eq. (10) and Eq. (11) in George
Tephnadze, *On The maximal operators of Vilenkin-Fej\'er means*, `arXiv:1410.6416v1`,
*Turk. J. Math.* **37** (2013), 308--318.

## Main declarations

* `Papers.«arxiv-1410.6416».eq_7`, `Papers.«arxiv-1410.6416».eq_8`: interior off-zero block
  (`I_N^{k, l}`, `k < l < N`, `M_N ≤ n`) pointwise bound `n ‖K_n(x)‖ ≤ c M_k M_l` and
  `I_N`-integral bound `∫_{I_N} ‖K_n(x - t)‖ dμ(t) ≤ c M_k M_l / M_N^2`.
* `Papers.«arxiv-1410.6416».not_eq_9_at_radix_four`,
  `Papers.«arxiv-1410.6416».eq_9_repaired`: counterexample to Eq. (10) without a uniform
  constant `c` on `m ≡ 4` (`N = 1`, `k = 0`, `x = e_0`, `n = 12`), and the sharp repaired
  inequality restoring `c > 0`.
* `Papers.«arxiv-1410.6416».not_eq_10_at_walsh`,
  `Papers.«arxiv-1410.6416».eq_10_repaired`,
  `Papers.«arxiv-1410.6416».eq_11_repaired`: Walsh--Paley counterexample showing that the
  intermediate bound `c M_k M_q / (n M_N)` in Eq. (11) cannot hold over the full cylinder
  `I_N` uniformly across `n = q_{A-1}`, together with the repaired coordinate-slice estimate
  `∫_{E_q} ‖K_n(x - t)‖ dμ(t) ≤ c M_k / n` and tail-slice estimate
  `∫_{E_tail} ‖K_n(x - t)‖ dμ(t) ≤ c M_k / M_N`.
* `Papers.«arxiv-1410.6416».lemma_4_eq`, `Papers.«arxiv-1410.6416».lemma_4`: boundary `l = N`
  bound `∫_{I_N} ‖K_n(x - t)‖ dμ(t) ≤ c M_k / M_N` and the full Lemma 4 bound
  `∫_{I_N} ‖K_n(x - t)‖ dμ(t) ≤ c M_l M_k / M_N^2` across all `k < l ≤ N` and `n ≥ M_N`.

## Source correspondence

* George Tephnadze, *On The maximal operators of Vilenkin-Fej\'er means*, `arXiv:1410.6416v1`,
  *Turk. J. Math.* **37** (2013), 308--318:
  * Section 4, Proof of Lemma 4, Eqs. (8) and (9):
    `Papers.«arxiv-1410.6416».eq_7`, `Papers.«arxiv-1410.6416».eq_8`.
  * Section 4, Proof of Lemma 4, Eq. (10):
    `Papers.«arxiv-1410.6416».not_eq_9_at_radix_four`, `Papers.«arxiv-1410.6416».eq_9_repaired`.
  * Section 4, Proof of Lemma 4, Eqs. (11) and (12):
    `Papers.«arxiv-1410.6416».not_eq_10_at_walsh`,
    `Papers.«arxiv-1410.6416».eq_10_repaired`, `Papers.«arxiv-1410.6416».eq_11_repaired`.
  * Section 4, Lemma 4: `Papers.«arxiv-1410.6416».lemma_4_eq`,
    `Papers.«arxiv-1410.6416».lemma_4`.

## Formalization Notes

* **Eq. (10)** (Section 4, Proof of Lemma 4, `main.tex` lines 457--461): drops the constant factor
  `c` from Eq. (6). On `m ≡ 4`, `N = 1`, `k = 0`, `x = e_0`, `n = 12`, the left-hand integral
  equals `(3 / 2) / ‖1 - i‖` while the right-hand sum equals `1 / ‖1 - i‖`
  (`Papers.«arxiv-1410.6416».not_eq_9_at_radix_four`); restoring `c > 0` repairs the display
  (`Papers.«arxiv-1410.6416».eq_9_repaired`).
* **Eq. (11)** (Section 4, Proof of Lemma 4, `main.tex` lines 478--484): writes the intermediate
  bound `c M_k M_q / (n M_N)` over all of `I_N` instead of the agreement slice `E_q` (and omits
  the `A = q` summand). Over all of `I_N`, testing `n = q_{A-1}` on `m ≡ 2` forces
  `n ∫_{I_1} ‖K_n(e_0 - t)‖ dμ(t) ≥ (A - 1) / 8` as `A → ∞`
  (`Papers.«arxiv-1410.6416».not_eq_10_at_walsh`). Integrating over the disjoint agreement slices
  `E_q` (`N ≤ q < |n|`) and tail slice `E_tail` proves both the slice estimate
  (`Papers.«arxiv-1410.6416».eq_10_repaired`, `Papers.«arxiv-1410.6416».eq_11_repaired`) and the
  full statement of Lemma 4 (`Papers.«arxiv-1410.6416».lemma_4`).
-/

@[expose] public section

open Complex Filter Finset MeasureTheory Set Vilenkin PaperLib.Vilenkin
open scoped BigOperators ENNReal Real

namespace Papers.arxiv_1410_6416

private lemma hm_pos {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (k : ℕ) : 0 < m k :=
  lt_of_lt_of_le (by omega) (hm k)

private lemma hm_neZero {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (k : ℕ) : NeZero (m k) :=
  ⟨(hm_pos hm k).ne'⟩

private lemma two_pow_mul_radix_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (a k : ℕ) :
    2 ^ k * radix m a ≤ radix m (a + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ← Nat.add_assoc, radix_succ]
    exact Nat.mul_le_mul (hm _) ih

private lemma sum_range_radix_lt {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (k : ℕ) :
    ∑ j ∈ Finset.range k, radix m j < radix m k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, radix_succ]
    have h2 : 2 * radix m k ≤ m k * radix m k := Nat.mul_le_mul_right _ (hm k)
    omega

private lemma rademacher_eq_of_coord_eq {m : ℕ → ℕ} {k : ℕ} {x y : Vilenkin.Group m}
    (h : x k = y k) : rademacher m k x = rademacher m k y := by
  simp [rademacher_def, h]

private lemma dirichletKernel_mul_radix_eq_zero_of_notMem {m : ℕ → ℕ}
    (hm : ∀ k, 2 ≤ m k) {B : ℕ} (q : ℕ) {x : Vilenkin.Group m}
    (hx : x ∉ zeroCylinder m B) :
    dirichletKernel m (q * radix m B) x = 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, dirichletKernel_mul_radix_add hm B q le_rfl x, ih,
      dirichletKernel_radix_of_notMem hm hx, mul_zero, add_zero]

/-! ### 1. Cylinder-Integral Bounds and Proof Display Audits -/

private lemma norm_fejerMeanKernel_radix_le_half_mul_bound {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {M k : ℕ} (hM : ∀ j, m j ≤ M) {z : Vilenkin.Group m}
    (hz : z ∈ zeroCylinder m k) (hzk : z k ≠ 0) (A : ℕ) :
    ‖fejerMeanKernel m (radix m A) z‖ ≤ ((M : ℝ) / 2) * (radix m k : ℝ) := by
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr ((hm k).trans (hM k))
  by_cases hAk : A ≤ k
  · have hle := norm_fejerMeanKernel_radix_le_half_of_mem hm (zeroCylinder_anti hAk hz)
    have hMA : (radix m A : ℝ) ≤ (radix m k : ℝ) :=
      Nat.cast_le.mpr (radix_le_radix (hm_pos hm) hAk)
    nlinarith [Nat.cast_nonneg (α := ℝ) (radix m k)]
  · have hle := norm_fejerMeanKernel_radix_le_div_four_of_notMem hm
      (Nat.lt_of_not_ge hAk) hz hzk
    have hmk : (m k : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (hM k)
    have hMk_nn : (0 : ℝ) ≤ (radix m k : ℝ) := Nat.cast_nonneg _
    calc ‖fejerMeanKernel m (radix m A) z‖
        ≤ (m k : ℝ) * (radix m k : ℝ) / 4 := by simpa [Nat.cast_mul] using hle
      _ ≤ (M : ℝ) * (radix m k : ℝ) / 4 := by gcongr
      _ ≤ ((M : ℝ) / 2) * (radix m k : ℝ) := by nlinarith

private lemma sum_range_radix_mul_norm_fejerMeanKernel_le_base {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {M k Q : ℕ} (hM : ∀ j, m j ≤ M) {z : Vilenkin.Group m}
    (hz : z ∈ zeroCylinder m k) (hzk : z k ≠ 0) :
    ∑ A ∈ Finset.range (Q + 1),
        (radix m A : ℝ) * ‖fejerMeanKernel m (radix m A) z‖ ≤
      (M : ℝ) * (radix m Q : ℝ) * (radix m k : ℝ) := by
  have hsum : ∑ A ∈ Finset.range (Q + 1),
        (radix m A : ℝ) * ‖fejerMeanKernel m (radix m A) z‖ ≤
      ((M : ℝ) / 2) * (radix m k : ℝ) *
        ∑ A ∈ Finset.range (Q + 1), (radix m A : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun A _ ↦ ?_
    rw [mul_comm (((M : ℝ) / 2) * (radix m k : ℝ))]
    exact mul_le_mul_of_nonneg_left
      (norm_fejerMeanKernel_radix_le_half_mul_bound hm hM hz hzk A) (Nat.cast_nonneg _)
  have hgeom : ∑ A ∈ Finset.range (Q + 1), (radix m A : ℝ) ≤ 2 * (radix m Q : ℝ) := by
    rw [Finset.sum_range_succ]
    have hlt : ∑ A ∈ Finset.range Q, (radix m A : ℝ) ≤ (radix m Q : ℝ) := by
      exact_mod_cast (sum_range_radix_lt hm Q).le
    linarith
  have hMk_nn : (0 : ℝ) ≤ ((M : ℝ) / 2) * (radix m k : ℝ) := by positivity
  exact hsum.trans ((mul_le_mul_of_nonneg_left hgeom hMk_nn).trans_eq (by ring))

private lemma sum_range_radix_mul_norm_fejerMeanKernel_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {M k Q R : ℕ} (hM : ∀ j, m j ≤ M) {z : Vilenkin.Group m}
    (hz : z ∈ zeroCylinder m k) (hzk : z k ≠ 0)
    (hvan : ∀ A, Q < A → fejerMeanKernel m (radix m A) z = 0) :
    ∑ A ∈ Finset.range (R + 1),
        (radix m A : ℝ) * ‖fejerMeanKernel m (radix m A) z‖ ≤
      (M : ℝ) * (radix m Q : ℝ) * (radix m k : ℝ) := by
  have hbase := sum_range_radix_mul_norm_fejerMeanKernel_le_base hm hM hz hzk (Q := Q)
  by_cases hRQ : R ≤ Q
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hRQ))
      (fun _ _ _ ↦ by positivity)).trans hbase
  · push Not at hRQ
    have hzero : ∑ A ∈ Finset.Ico (Q + 1) (R + 1),
        (radix m A : ℝ) * ‖fejerMeanKernel m (radix m A) z‖ = 0 :=
      Finset.sum_eq_zero fun A hA ↦ by
        rw [hvan A (Finset.mem_Ico.mp hA).1, norm_zero, mul_zero]
    rw [← Nat.Ico_zero_eq_range,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le (Q + 1)) (Nat.succ_le_succ hRQ.le),
      Nat.Ico_zero_eq_range, hzero, add_zero]
    exact hbase

private lemma integrable_norm_fejerMeanKernel_sub {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (n : ℕ) (x : Vilenkin.Group m) :
    Integrable (fun t ↦ ‖fejerMeanKernel m n (x - t)‖) (haarMeasure m hm) := by
  have := isProbabilityMeasure_haarMeasure m hm
  have hm_sub : Measurable (fun t : Vilenkin.Group m ↦ fejerMeanKernel m n (x - t)) := by
    have heq : (fun t : Vilenkin.Group m ↦ fejerMeanKernel m n (x - t)) =
        fejerMeanKernel m n ∘ (fun t ↦ x + (-t)) := by
      ext t; rw [Function.comp_apply, sub_eq_add_neg]
    rw [heq]
    exact (measurable_fejerMeanKernel m n).comp ((measurable_const_add x).comp measurable_neg)
  exact Integrable.of_bound hm_sub.norm.aestronglyMeasurable (n : ℝ)
    (ae_of_all _ fun t ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact norm_fejerMeanKernel_le m n (x - t))

private lemma setIntegral_norm_fejerMeanKernel_sub_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (n Q : ℕ) (x : Vilenkin.Group m) {S : Set (Vilenkin.Group m)} (hS_meas : MeasurableSet S)
    {z : Vilenkin.Group m} (hS_sub : S ⊆ cylinder m Q z) {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ t ∈ S, ‖fejerMeanKernel m n (x - t)‖ ≤ B) :
    ∫ t in S, ‖fejerMeanKernel m n (x - t)‖ ∂(haarMeasure m hm) ≤ B / (radix m Q : ℝ) := by
  have := isProbabilityMeasure_haarMeasure m hm
  have hmono := setIntegral_mono_on
    (integrable_norm_fejerMeanKernel_sub hm n x).integrableOn integrableOn_const hS_meas hB
  rw [setIntegral_const, smul_eq_mul] at hmono
  have hmeas_le : (haarMeasure m hm).real S ≤ (radix m Q : ℝ)⁻¹ := by
    rw [measureReal_def]
    have h1 := ENNReal.toReal_mono (measure_ne_top (haarMeasure m hm) _) (measure_mono hS_sub)
    rwa [haarMeasure_cylinder hm, ENNReal.toReal_inv, ENNReal.toReal_natCast] at h1
  calc ∫ t in S, ‖fejerMeanKernel m n (x - t)‖ ∂(haarMeasure m hm)
      ≤ (haarMeasure m hm).real S * B := hmono
    _ ≤ (radix m Q : ℝ)⁻¹ * B := mul_le_mul_of_nonneg_right hmeas_le hB_nn
    _ = B / (radix m Q : ℝ) := by rw [div_eq_mul_inv, mul_comm]

/-- Pointwise bound on `n * ‖K_n(x)‖` for interior off-zero blocks `I_N^{k, l}` (`k < l < N`)
whenever `M_N ≤ n`. -/
theorem eq_7 {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m) :
    ∃ c > 0, ∀ {N k l n : ℕ} {x : Vilenkin.Group m},
      k < l → l < N → radix m N ≤ n → x ∈ offZeroBlock m N k l →
      (n : ℝ) * ‖fejerMeanKernel m n x‖ ≤
          c * ∑ A ∈ Finset.range l, (radix m A : ℝ) * (radix m k : ℝ) ∧
        c * ∑ A ∈ Finset.range l, (radix m A : ℝ) * (radix m k : ℝ) ≤
          c * ((radix m k : ℝ) * (radix m l : ℝ)) := by
  obtain ⟨c5, hc5, heq5⟩ := eq_5_repaired hm hbdd
  obtain ⟨M, hM⟩ := (isBounded_iff m).1 hbdd
  refine ⟨c5 * (M : ℝ) ^ 2, by
    have hMpos : 0 < M := lt_of_lt_of_le (hm_pos hm 0) (hM 0)
    positivity, fun {N k l n x} hkl hlN hNn hx ↦ ?_⟩
  have hn1 : n = 1 ∨ radix m 1 ≤ n := Or.inr
    ((radix_le_radix (hm_pos hm) (by omega : 1 ≤ N)).trans hNn)
  have hx_mem := mem_offZeroBlock_iff.mp hx
  have hsum := sum_range_radix_mul_norm_fejerMeanKernel_le hm hM hx_mem.1 hx_mem.2.1
    (fun A hlA ↦ fejerMeanKernel_radix_eq_zero_of_mem_offZeroBlock hm hkl hlN hlA hx)
    (R := length m n)
  have hMl_le : (radix m l : ℝ) ≤ (M : ℝ) * (radix m (l - 1) : ℝ) := by
    have hnat : radix m l = m (l - 1) * radix m (l - 1) := by
      conv_lhs => rw [show l = (l - 1) + 1 by omega, radix_succ]
    rw [hnat, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hM (l - 1))) (Nat.cast_nonneg _)
  have hMprev_le : (radix m (l - 1) : ℝ) ≤ ∑ A ∈ Finset.range l, (radix m A : ℝ) := by
    exact_mod_cast Finset.single_le_sum (f := fun A ↦ radix m A)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega : l - 1 < l))
  have hsum_Mk : ∑ A ∈ Finset.range l, (radix m A : ℝ) * (radix m k : ℝ) =
      (∑ A ∈ Finset.range l, (radix m A : ℝ)) * (radix m k : ℝ) :=
    (Finset.sum_mul _ _ _).symm
  have hmain : (M : ℝ) * (radix m l : ℝ) * (radix m k : ℝ) ≤
      (M : ℝ) ^ 2 * (∑ A ∈ Finset.range l, (radix m A : ℝ) * (radix m k : ℝ)) := by
    rw [hsum_Mk, show (M : ℝ) ^ 2 * ((∑ A ∈ Finset.range l, (radix m A : ℝ)) *
        (radix m k : ℝ)) =
      (M : ℝ) * ((M : ℝ) * ∑ A ∈ Finset.range l, (radix m A : ℝ)) * (radix m k : ℝ) by ring]
    gcongr; exact hMl_le.trans (mul_le_mul_of_nonneg_left hMprev_le (Nat.cast_nonneg _))
  have hfirst : (n : ℝ) * ‖fejerMeanKernel m n x‖ ≤
      c5 * (M : ℝ) ^ 2 * ∑ A ∈ Finset.range l, (radix m A : ℝ) * (radix m k : ℝ) :=
    ((heq5 n hn1 x).trans (mul_le_mul_of_nonneg_left (hsum.trans hmain) hc5.le)).trans_eq
      (by ring)
  have hlt : ∑ A ∈ Finset.range l, (radix m A : ℝ) ≤ (radix m l : ℝ) := by
    exact_mod_cast (sum_range_radix_lt hm l).le
  have hsecond : c5 * (M : ℝ) ^ 2 *
        ∑ A ∈ Finset.range l, (radix m A : ℝ) * (radix m k : ℝ) ≤
      c5 * (M : ℝ) ^ 2 * ((radix m k : ℝ) * (radix m l : ℝ)) := by
    rw [hsum_Mk, mul_comm (radix m k : ℝ) (radix m l : ℝ)]; gcongr
  exact ⟨hfirst, hsecond⟩

/-- Integral bound on `I_N` for `‖K_n(x - t)‖` in the interior regime `k < l < N`, `M_N ≤ n`. -/
theorem eq_8 {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m) :
    ∃ c > 0, ∀ {N k l n : ℕ} {x : Vilenkin.Group m},
      k < l → l < N → radix m N ≤ n → x ∈ offZeroBlock m N k l →
      ∫ t in zeroCylinder m N, ‖fejerMeanKernel m n (x - t)‖ ∂(haarMeasure m hm) ≤
        c * (radix m k : ℝ) * (radix m l : ℝ) / ((radix m N : ℝ) ^ 2) := by
  obtain ⟨c7, hc7, heq7⟩ := eq_7 hm hbdd
  refine ⟨c7, hc7, fun {N k l n x} hkl hlN hNn hx ↦ ?_⟩
  have hMN_pos : (0 : ℝ) < (radix m N : ℝ) := Nat.cast_pos.mpr (radix_pos (hm_pos hm) N)
  have hn_pos : (0 : ℝ) < (n : ℝ) := hMN_pos.trans_le (Nat.cast_le.mpr hNn)
  have hpt : ∀ t ∈ zeroCylinder m N, ‖fejerMeanKernel m n (x - t)‖ ≤
      c7 * (radix m k : ℝ) * (radix m l : ℝ) / (radix m N : ℝ) := fun t ht ↦ by
    have h7 := heq7 hkl hlN hNn (sub_mem_offZeroBlock_of_lt hkl hlN hx ht)
    have hdiv : ‖fejerMeanKernel m n (x - t)‖ ≤
        c7 * (radix m k : ℝ) * (radix m l : ℝ) / (n : ℝ) :=
      (le_div_iff₀ hn_pos).mpr (by linarith [h7.1, h7.2])
    exact hdiv.trans (div_le_div_of_nonneg_left (by positivity) hMN_pos (Nat.cast_le.mpr hNn))
  have hint := setIntegral_norm_fejerMeanKernel_sub_le hm n N x
    (measurableSet_zeroCylinder m N) Subset.rfl (by positivity) hpt
  exact hint.trans_eq (by ring)

private lemma rademacher4_self (k : ℕ) :
    rademacher (fun _ : ℕ ↦ 4) k (basisElem (fun _ : ℕ ↦ 4) k) = Complex.I := by
  rw [rademacher_basisElem_self]
  have harg : (2 : ℂ) * Real.pi * Complex.I / ((4 : ℕ) : ℂ) =
      (Real.pi / 2 : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_pi_div_two_mul_I]

private lemma rademacher4_neg_coord (t : ZMod 4) :
    rademacher (fun _ : ℕ ↦ 4) 1
        (-Function.updateFinset (0 : Vilenkin.Group (fun _ : ℕ ↦ 4)) (Finset.range 2)
          (fun i ↦ if i.1 = 0 then (0 : ZMod 4) else t)) = (-Complex.I) ^ (t.val) := by
  have hrad_t : rademacher (fun _ : ℕ ↦ 4) 1
      (Function.updateFinset (0 : Vilenkin.Group (fun _ : ℕ ↦ 4)) (Finset.range 2)
        (fun i ↦ if i.1 = 0 then (0 : ZMod 4) else t)) = Complex.I ^ (t.val) := by
    rw [rademacher_def]
    simp only [Function.updateFinset, Finset.mem_range.mpr (by decide : 1 < 2), ↓reduceDIte,
      Nat.one_ne_zero, ↓reduceIte]
    have harg : 2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / ((4 : ℕ) : ℂ) =
        ((t.val : ℕ) : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]
  rw [rademacher_neg (by decide : 0 < (fun _ : ℕ ↦ 4) 1), ← star_rademacher_eq_inv, hrad_t,
    star_pow, Complex.star_def, Complex.conj_I]

/-- Counterexample on the radix-`4` group (`m ≡ 4`, `N = 1`, `k = 0`, `x = e_0`, `n = 12`)
showing that the `I_N`-integral Fej\'er majorization without a multiplicative constant `c` fails:
the left-hand side equals `(3 / 2) * c₀` while the right-hand side equals `c₀ = 1 / ‖1 - i‖`. -/
theorem not_eq_9_at_radix_four :
    (∀ k, 2 ≤ (fun _ : ℕ ↦ 4) k) ∧ IsBounded (fun _ : ℕ ↦ 4) ∧
      basisElem (fun _ : ℕ ↦ 4) 0 ∈ offZeroBlock (fun _ : ℕ ↦ 4) 1 0 1 ∧
      radix (fun _ : ℕ ↦ 4) 1 ≤ 12 ∧
      ∀ hm : ∀ k, 2 ≤ (fun _ : ℕ ↦ 4) k,
        ¬ (∫ t in zeroCylinder (fun _ : ℕ ↦ 4) 1,
              (12 : ℝ) * ‖fejerMeanKernel (fun _ : ℕ ↦ 4) 12
                (basisElem (fun _ : ℕ ↦ 4) 0 - t)‖ ∂(haarMeasure (fun _ : ℕ ↦ 4) hm) ≤
            ∑ A ∈ Finset.range (length (fun _ : ℕ ↦ 4) 12 + 1),
              (radix (fun _ : ℕ ↦ 4) A : ℝ) *
                ∫ t in zeroCylinder (fun _ : ℕ ↦ 4) 1,
                  ‖fejerMeanKernel (fun _ : ℕ ↦ 4) (radix (fun _ : ℕ ↦ 4) A)
                    (basisElem (fun _ : ℕ ↦ 4) 0 - t)‖
                    ∂(haarMeasure (fun _ : ℕ ↦ 4) hm)) := by
  let m : ℕ → ℕ := fun _ ↦ 4
  have hm : ∀ k, 2 ≤ m k := fun _ ↦ (by decide : 2 ≤ 4)
  let x : Vilenkin.Group m := basisElem m 0
  have hx0 : x 0 = 1 := by simp [x]
  have hx_mem : x ∈ offZeroBlock m 1 0 1 := by
    rw [mem_offZeroBlock_iff]
    exact ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), by rw [hx0]; decide, fun _ _ _ ↦ by omega,
      fun h ↦ absurd h (lt_irrefl 1)⟩
  have hM1 : radix m 1 = 4 := by simp [m]
  have hM2 : radix m 2 = 16 := by simp [m]
  have hlen : length m 12 = 1 := by
    apply le_antisymm (length_le_of_lt_radix hm (by rw [hM2]; decide))
    by_contra hlt; push Not at hlt
    have h12 := lt_radix_succ_length hm 12
    rw [show length m 12 = 0 by omega, zero_add, hM1] at h12; omega
  have hK4_eq : ∀ t ∈ zeroCylinder m 1,
      fejerMeanKernel m (radix m 1) (x - t) = (1 : ℂ) / (1 - Complex.I) := by
    intro t ht
    have ht0 : t 0 = 0 := ht 0 Nat.zero_lt_one
    have hxt0 : (x - t) 0 = 1 := by simp [x, ht0]
    have hsub : (x - t) - ((x - t) 0).val • basisElem m 0 ∈ zeroCylinder m 1 := by
      rw [mem_zeroCylinder_iff]; intro j hj; obtain rfl : j = 0 := by omega
      rw [hxt0, show ((1 : ZMod 4).val : ℕ) = 1 by decide]; simp [x, ht0]
    have hrad0 : rademacher m 0 (x - t) = Complex.I := by
      rw [rademacher_eq_of_coord_eq (show (x - t) 0 = x 0 by rw [hxt0, hx0])]
      exact rademacher4_self 0
    rw [lemma_3_of_mem_sub hm Nat.zero_lt_one (by simp) (by rw [hxt0]; decide) hsub,
      radix_zero, Nat.cast_one, hrad0]
  set c0 : ℝ := ‖(1 : ℂ) / (1 - Complex.I)‖
  have hrhs : ∀ hm' : ∀ k, 2 ≤ m k,
      ∑ A ∈ Finset.range (length m 12 + 1),
        (radix m A : ℝ) * ∫ t in zeroCylinder m 1,
          ‖fejerMeanKernel m (radix m A) (x - t)‖ ∂(haarMeasure m hm') = c0 := by
    intro hm'
    rw [hlen, show (1 + 1 : ℕ) = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one,
      radix_zero]
    simp_rw [fejerMeanKernel_one, norm_zero, integral_zero, mul_zero, zero_add]
    rw [setIntegral_congr_fun (measurableSet_zeroCylinder m 1)
        (fun t ht ↦ congrArg norm (hK4_eq t ht)), setIntegral_const, smul_eq_mul,
      measureReal_def, haarMeasure_zeroCylinder hm', ENNReal.toReal_inv,
      ENNReal.toReal_natCast, hM1]; ring
  have hK12_eq : ∀ t ∈ zeroCylinder m 1,
      (12 : ℝ) * ‖fejerMeanKernel m 12 (x - t)‖ =
        4 * c0 * ‖∑ u ∈ Finset.range 3, rademacher m 1 (x - t) ^ u‖ := by
    intro t ht
    have hxnot : x - t ∉ zeroCylinder m 1 := fun hmem ↦ by
      have h0 := hmem 0 Nat.zero_lt_one
      simp only [Pi.sub_apply, Pi.zero_apply, x, basisElem_apply_self,
        ht 0 Nat.zero_lt_one, sub_zero] at h0
      exact absurd h0 (by decide)
    have hdig0 : digit m 12 0 = 0 := by rw [digit_def, radix_zero]; decide
    have hdig1 : digit m 12 1 = 3 := by rw [digit_def, hM1]; decide
    have hblk := mul_fejerMeanKernel_eq_block_sum hm 12 (x - t)
    rw [hlen, Finset.sum_range_succ, Finset.sum_range_one, hdig0, hdig1, Finset.sum_range_zero,
      zero_add, show (1 + 1 : ℕ) = length m 12 + 1 by rw [hlen],
      upperTrunc_self_succ, hM1] at hblk
    have hsub : ∀ u ∈ Finset.range 3,
        ((radix m 1 : ℂ) * dirichletKernel m (0 + u * radix m 1) (x - t) +
          vilenkinFun m (0 + u * radix m 1) (x - t) *
            (radix m 1 : ℂ) * fejerMeanKernel m (radix m 1) (x - t)) =
        (4 : ℂ) * ((1 : ℂ) / (1 - Complex.I)) * rademacher m 1 (x - t) ^ u := fun u hu ↦ by
      have hu_lt : u < m 1 := by have := Finset.mem_range.mp hu; dsimp [m]; omega
      rw [zero_add, dirichletKernel_mul_radix_eq_zero_of_notMem hm u hxnot,
        mul_zero, zero_add, vilenkinFun_mul_radix hm hu_lt, hK4_eq t ht, hM1]; ring
    rw [← hM1, Finset.sum_congr rfl hsub, ← Finset.mul_sum] at hblk
    have hnorm := congrArg norm hblk
    rw [norm_mul, Complex.norm_natCast, norm_mul, norm_mul, Complex.norm_ofNat] at hnorm
    exact hnorm.trans (by ring)
  let F : Vilenkin.Group m → ℝ := (zeroCylinder m 1).indicator
    (fun t ↦ 4 * c0 * ‖∑ u ∈ Finset.range 3, rademacher m 1 (x - t) ^ u‖)
  have hF_dep : DependsOn F (Finset.range 2) := fun t₁ t₂ ht12 ↦ by
    have h12 : ∀ k < 2, t₁ k = t₂ k := fun k hk ↦
      ht12 k (Finset.mem_coe.2 (Finset.mem_range.2 hk))
    have h1 : t₁ ∈ zeroCylinder m 1 ↔ t₂ ∈ zeroCylinder m 1 := by
      simp only [mem_zeroCylinder_iff]
      exact ⟨fun h k hk ↦ (h12 k (hk.trans (by decide))).symm.trans (h k hk),
        fun h k hk ↦ (h12 k (hk.trans (by decide))).trans (h k hk)⟩
    dsimp [F]
    by_cases ht₁ : t₁ ∈ zeroCylinder m 1
    · rw [Set.indicator_of_mem ht₁, Set.indicator_of_mem (h1.mp ht₁),
        rademacher_eq_of_coord_eq (show (x - t₁) 1 = (x - t₂) 1 by simp [h12 1 (by decide)])]
    · rw [Set.indicator_of_notMem ht₁, Set.indicator_of_notMem (mt h1.mpr ht₁)]
  have hsum_F : ∀ hm' : ∀ k, 2 ≤ m k,
      ∫ t in zeroCylinder m 1,
        (12 : ℝ) * ‖fejerMeanKernel m 12 (x - t)‖ ∂(haarMeasure m hm') = (3 / 2 : ℝ) * c0 := by
    intro hm'
    rw [setIntegral_congr_fun (measurableSet_zeroCylinder m 1) hK12_eq,
      ← integral_indicator (measurableSet_zeroCylinder m 1),
      integral_of_dependsOn_range hm' hF_dep, smul_eq_mul, hM2]
    let e : (Fin 4 × Fin 4) ≃ (∀ k : Finset.range 2, ZMod (m k)) :=
      { toFun := fun p k ↦ if k.1 = 0 then (p.1 : ZMod (m k)) else (p.2 : ZMod (m k)),
        invFun := fun w ↦ (w ⟨0, by decide⟩, w ⟨1, by decide⟩),
        left_inv := fun ⟨_, _⟩ ↦ rfl,
        right_inv := fun w ↦ by
          ext ⟨k, hk⟩
          have : k = 0 ∨ k = 1 := by simp only [Finset.mem_range] at hk; omega
          rcases this with rfl | rfl <;> rfl }
    rw [← Fintype.sum_equiv e
        (fun p ↦ F (Function.updateFinset 0 (Finset.range 2) (e p)))
        (fun w ↦ F (Function.updateFinset 0 (Finset.range 2) w)) (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    have hsplit_a : ∀ a : Fin 4, a ≠ 0 →
        ∑ b : Fin 4, F (Function.updateFinset 0 (Finset.range 2) (e (a, b))) = 0 :=
      fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ Set.indicator_of_notMem (fun hmem ↦ by
        have h0 := hmem 0 Nat.zero_lt_one
        simp only [Function.updateFinset, Finset.mem_range.mpr (by decide : 0 < 2), ↓reduceDIte,
          e] at h0
        exact ha h0) _
    rw [Fin.sum_univ_four, hsplit_a 1 (by decide), hsplit_a 2 (by decide),
      hsplit_a 3 (by decide), add_zero, add_zero, add_zero]
    have hterm_b : ∀ b : Fin 4, F (Function.updateFinset 0 (Finset.range 2) (e (0, b))) =
        4 * c0 * ‖(1 : ℂ) + (-Complex.I) ^ (b : ℕ) + ((-Complex.I) ^ (b : ℕ)) ^ 2‖ := by
      intro b
      let pt := Function.updateFinset (0 : Vilenkin.Group m) (Finset.range 2) (e (0, b))
      have hmem : pt ∈ zeroCylinder m 1 := fun j hj ↦ by
        obtain rfl : j = 0 := by omega
        simp [pt, Function.updateFinset, Finset.mem_range.mpr (by decide : 0 < 2), e]; rfl
      have hrad : rademacher m 1 (x - pt) = (-Complex.I) ^ (b : ℕ) := by
        rw [rademacher_eq_of_coord_eq (show (x - pt) 1 = (-pt) 1 by
          simp [x, basisElem_apply_of_ne m (by decide : (1 : ℕ) ≠ 0)])]
        exact rademacher4_neg_coord b
      dsimp only [F]
      rw [Set.indicator_of_mem hmem, hrad, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one, pow_zero, pow_one]
    have hnb : ∀ b : Fin 4,
        ‖(1 : ℂ) + (-Complex.I) ^ (b : ℕ) + ((-Complex.I) ^ (b : ℕ)) ^ 2‖ =
          if b = 0 then 3 else 1 := fun b ↦ by
      have h3 : (-Complex.I) ^ 3 = Complex.I := by
        calc (-Complex.I) ^ 3 = (-Complex.I) ^ 2 * (-Complex.I) := by ring
          _ = (-1) * (-Complex.I) := by rw [neg_sq, Complex.I_sq]
          _ = Complex.I := by ring
      fin_cases b
      · norm_num
      · norm_num [Complex.I_sq]
      · simp only [Fin.reduceFinMk]; norm_num [neg_sq, Complex.I_sq]
      · simp only [Fin.reduceFinMk]; rw [h3]; norm_num [Complex.I_sq]
    simp_rw [hterm_b, hnb, Fin.sum_univ_four]
    norm_num; ring
  have hc0_pos : 0 < c0 := by
    dsimp [c0]; rw [norm_div, norm_one]
    exact div_pos zero_lt_one (norm_pos_iff.mpr fun h0 ↦ by
      have := congrArg Complex.im h0; norm_num at this)
  refine ⟨hm, isBounded_const 4, hx_mem, by rw [hM1]; decide, fun hm' ↦ ?_⟩
  rw [hsum_F hm', hrhs hm']; linarith

/-- Repaired `I_N`-integral Fej\'er majorization in the boundary regime `k < N`, `M_N ≤ n`:
`∫_{I_N} n * ‖K_n(x - t)‖ dμ(t) ≤ c * ∑ A ≤ |n|, M_A * ∫_{I_N} ‖K_{M_A}(x - t)‖ dμ(t)`. -/
theorem eq_9_repaired {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m) :
    ∃ c > 0, ∀ {N k n : ℕ} {x : Vilenkin.Group m},
      k < N → radix m N ≤ n → x ∈ offZeroBlock m N k N →
      ∫ t in zeroCylinder m N, (n : ℝ) * ‖fejerMeanKernel m n (x - t)‖ ∂(haarMeasure m hm) ≤
        c * ∑ A ∈ Finset.range (length m n + 1), (radix m A : ℝ) *
          ∫ t in zeroCylinder m N, ‖fejerMeanKernel m (radix m A) (x - t)‖ ∂(haarMeasure m hm) := by
  obtain ⟨c5, hc5, heq5⟩ := eq_5_repaired hm hbdd
  refine ⟨c5, hc5, fun {N k n x} hkN hNn _ ↦ ?_⟩
  have hn1 : n = 1 ∨ radix m 1 ≤ n := Or.inr
    ((radix_le_radix (hm_pos hm) (by omega : 1 ≤ N)).trans hNn)
  have hint_sum : Integrable (fun t ↦ c5 * ∑ A ∈ Finset.range (length m n + 1),
        (radix m A : ℝ) * ‖fejerMeanKernel m (radix m A) (x - t)‖) (haarMeasure m hm) :=
    (integrable_finsetSum _ fun A _ ↦
      (integrable_norm_fejerMeanKernel_sub hm (radix m A) x).const_mul _).const_mul c5
  have hmono := setIntegral_mono_on
    ((integrable_norm_fejerMeanKernel_sub hm n x).const_mul (n : ℝ)).integrableOn
    hint_sum.integrableOn (measurableSet_zeroCylinder m N) (fun t _ ↦ heq5 n hn1 (x - t))
  have hrhs_eq : ∫ t in zeroCylinder m N,
        c5 * ∑ A ∈ Finset.range (length m n + 1),
          (radix m A : ℝ) * ‖fejerMeanKernel m (radix m A) (x - t)‖ ∂(haarMeasure m hm) =
      c5 * ∑ A ∈ Finset.range (length m n + 1), (radix m A : ℝ) *
        ∫ t in zeroCylinder m N, ‖fejerMeanKernel m (radix m A) (x - t)‖ ∂(haarMeasure m hm) := by
    rw [integral_const_mul]
    congr 1
    rw [integral_finsetSum _ (fun A _ ↦
      ((integrable_norm_fejerMeanKernel_sub hm (radix m A) x).const_mul _).integrableOn)]
    exact Finset.sum_congr rfl fun A _ ↦ integral_const_mul _ _
  exact hmono.trans_eq hrhs_eq

/-- Counterexample on the Walsh--Paley group (`m ≡ 2`, `N = 1`, `k = 0`, `q = 1`, `x = e_0`)
showing that integrating `‖K_n(x - t)‖` over the full cylinder `I_N` instead of the
coordinate slice `E_q` cannot satisfy `∫_{I_N} ‖K_n(x - t)‖ dμ(t) ≤ c * M_k * M_q / (n * M_N)`
with a uniform constant `c` across `n = q_{A-1}` as `A → ∞`. -/
theorem not_eq_10_at_walsh :
    (∀ k, 2 ≤ (fun _ : ℕ ↦ 2) k) ∧ IsBounded (fun _ : ℕ ↦ 2) ∧
      basisElem (fun _ : ℕ ↦ 2) 0 ∈ offZeroBlock (fun _ : ℕ ↦ 2) 1 0 1 ∧
      ∀ hm : ∀ k, 2 ≤ (fun _ : ℕ ↦ 2) k,
        ¬ ∃ c : ℝ, ∀ {n q : ℕ},
          radix (fun _ : ℕ ↦ 2) 1 ≤ n → 1 ≤ q → q < length (fun _ : ℕ ↦ 2) n →
          ∫ t in zeroCylinder (fun _ : ℕ ↦ 2) 1,
            ‖fejerMeanKernel (fun _ : ℕ ↦ 2) n (basisElem (fun _ : ℕ ↦ 2) 0 - t)‖
              ∂(haarMeasure (fun _ : ℕ ↦ 2) hm) ≤
            c * (radix (fun _ : ℕ ↦ 2) 0 : ℝ) * (radix (fun _ : ℕ ↦ 2) q : ℝ) /
              ((n : ℝ) * (radix (fun _ : ℕ ↦ 2) 1 : ℝ)) := by
  let m : ℕ → ℕ := fun _ ↦ 2
  have hm : ∀ k, 2 ≤ m k := fun _ ↦ le_rfl
  let x : Vilenkin.Group m := basisElem m 0
  have hx_mem : x ∈ offZeroBlock m 1 0 1 :=
    ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), by simp [x], fun _ _ _ ↦ by omega,
      fun h ↦ absurd h (lt_irrefl 1)⟩
  refine ⟨hm, isBounded_const_two, hx_mem, fun hm' ↦ ?_⟩
  have := isProbabilityMeasure_haarMeasure m hm'
  rintro ⟨c, hc⟩
  let A : ℕ := Nat.ceil (max c 0 * 8) + 2
  have hcA : c < ((A - 1 : ℕ) : ℝ) / 8 := by
    have hceil : max c 0 * 8 ≤ (Nat.ceil (max c 0 * 8) : ℝ) := Nat.le_ceil _
    have hcast : (Nat.ceil (max c 0 * 8) : ℝ) + 1 ≤ ((A - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (max c 0 * 8) + 1 ≤ A - 1)
    linarith [le_max_left c 0]
  let n : ℕ := altEvenSum m (A - 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (altEvenSum_pos m (A - 1))
  have hn_ge : radix m 1 ≤ n :=
    (radix_le_radix (hm_pos hm) (by omega : 1 ≤ 2 * (A - 1))).trans (radix_le_altEvenSum m (A - 1))
  have hspec := hc hn_ge le_rfl (by rw [length_altEvenSum hm]; omega)
  rw [radix_zero, Nat.cast_one, mul_one,
    show c * (radix m 1 : ℝ) / ((n : ℝ) * (radix m 1 : ℝ)) = c / (n : ℝ) by
      have hM1 : (radix m 1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (radix_ne_zero (hm_pos hm) 1)
      field_simp] at hspec
  let S : ℕ → Set (Vilenkin.Group m) := fun s ↦ cylinder m (2 * s + 1) (basisElem m (2 * s))
  have hS_meas : ∀ s ∈ Finset.Ico 1 A, MeasurableSet (S s) := fun s _ ↦
    measurableSet_cylinder m _ _
  have hS_disj : (Finset.Ico 1 A : Set ℕ).PairwiseDisjoint S := fun s₁ _ s₂ _ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro t ht₁ ht₂
    rw [mem_cylinder_iff] at ht₁ ht₂
    rcases lt_or_gt_of_ne hne with h12 | h21
    · exact absurd ((ht₁ (2 * s₁) (by omega)).symm.trans (ht₂ (2 * s₁) (by omega))) (by
        simp [basisElem_apply_self, basisElem_apply_of_ne m (by omega : 2 * s₁ ≠ 2 * s₂)])
    · exact absurd ((ht₁ (2 * s₂) (by omega)).symm.trans (ht₂ (2 * s₂) (by omega))) (by
        simp [basisElem_apply_self, basisElem_apply_of_ne m (by omega : 2 * s₂ ≠ 2 * s₁)])
  have hS_sub : (⋃ s ∈ Finset.Ico 1 A, S s) ⊆ zeroCylinder m 1 := fun t ht ↦ by
    simp only [Set.mem_iUnion, Finset.mem_Ico, exists_prop] at ht
    obtain ⟨s, ⟨hs1, _⟩, hts⟩ := ht
    rw [mem_zeroCylinder_iff]; intro j hj; obtain rfl : j = 0 := by omega
    simpa [basisElem_apply_of_ne m (by omega : (0 : ℕ) ≠ 2 * s)] using
      hts 0 (by omega : 0 < 2 * s + 1)
  have hS_int : ∀ s ∈ Finset.Ico 1 A, (1 : ℝ) / (8 * (n : ℝ)) ≤
      ∫ t in S s, ‖fejerMeanKernel m n (x - t)‖ ∂(haarMeasure m hm') := by
    intro s hs; obtain ⟨hs1, hsA⟩ := Finset.mem_Ico.mp hs
    have hpt : ∀ t ∈ S s, (radix m (2 * s) : ℝ) / (4 * (n : ℝ)) ≤
        ‖fejerMeanKernel m n (x - t)‖ := fun t ht ↦ by
      rw [mem_cylinder_iff] at ht
      have hxt : x - t ∈ offZeroBlock m (2 * A) (2 * 0) (2 * s) :=
        ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _),
          by have ht0 := ht 0 (by omega)
             rw [basisElem_apply_of_ne m (by omega)] at ht0; simp [x, ht0],
          fun j hj1 hj2 ↦ by
            have htj := ht j (by omega)
            rw [basisElem_apply_of_ne m (by omega)] at htj
            simp [x, basisElem_apply_of_ne m (by omega : j ≠ 0), htj],
          fun _ ↦ by
            have hts := ht (2 * s) (by omega); rw [basisElem_apply_self] at hts
            simp [x, basisElem_apply_of_ne m (by omega : 2 * s ≠ 0), hts]⟩
      have h2 := lemma_2 hm (by omega : 0 < s) hsA hxt
      rw [radix_zero, Nat.cast_one, one_mul] at h2
      rw [div_le_iff₀ (by positivity)]; linarith
    have hmono := setIntegral_mono_on integrableOn_const
      (integrable_norm_fejerMeanKernel_sub hm' n x).integrableOn (hS_meas s hs) hpt
    rw [setIntegral_const, smul_eq_mul, measureReal_def, haarMeasure_cylinder hm',
      ENNReal.toReal_inv, ENNReal.toReal_natCast, radix_succ, Nat.cast_mul] at hmono
    change ((2 * radix m (2 * s) : ℝ))⁻¹ * _ ≤ _ at hmono
    have hMs_ne : (radix m (2 * s) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (radix_ne_zero (hm_pos hm) (2 * s))
    have heq : (2 * (radix m (2 * s) : ℝ))⁻¹ * ((radix m (2 * s) : ℝ) / (4 * (n : ℝ))) =
        1 / (8 * (n : ℝ)) := by
      rw [mul_inv, div_eq_mul_inv, mul_assoc (2 : ℝ)⁻¹,
        ← mul_assoc (radix m (2 * s) : ℝ)⁻¹, inv_mul_cancel₀ hMs_ne, one_mul]; ring
    linarith [hmono, heq]
  have hmono_union := setIntegral_mono_set
    (integrable_norm_fejerMeanKernel_sub hm' n x).integrableOn
    (ae_of_all _ fun _ ↦ norm_nonneg _) hS_sub.eventuallySubset
  rw [integral_biUnion_finset (Finset.Ico 1 A) hS_meas hS_disj
    (fun s _ ↦ (integrable_norm_fejerMeanKernel_sub hm' n x).integrableOn)] at hmono_union
  have hsum_lb : ((A - 1 : ℕ) : ℝ) / (8 * (n : ℝ)) ≤
      ∑ s ∈ Finset.Ico 1 A, ∫ t in S s, ‖fejerMeanKernel m n (x - t)‖ ∂(haarMeasure m hm') :=
    (by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_div_assoc', mul_one] :
      ((A - 1 : ℕ) : ℝ) / (8 * (n : ℝ)) =
        ∑ _ ∈ Finset.Ico 1 A, (1 : ℝ) / (8 * (n : ℝ))).trans_le (Finset.sum_le_sum hS_int)
  have hcomb : ((A - 1 : ℕ) : ℝ) / (8 * (n : ℝ)) ≤ c / (n : ℝ) :=
    hsum_lb.trans (hmono_union.trans hspec)
  have hc_ge : ((A - 1 : ℕ) : ℝ) / 8 ≤ c := by
    have hmul := mul_le_mul_of_nonneg_right hcomb hn_pos.le
    rw [show ((A - 1 : ℕ) : ℝ) / (8 * (n : ℝ)) * (n : ℝ) = ((A - 1 : ℕ) : ℝ) / 8 by field_simp,
      div_mul_cancel₀ _ hn_pos.ne'] at hmul; exact hmul
  linarith

private lemma zmod_measurableSingletonClass (n : ℕ) : MeasurableSingletonClass (ZMod n) := by
  cases n with
  | zero => exact (inferInstance : MeasurableSingletonClass ℤ)
  | succ k => exact (inferInstance : MeasurableSingletonClass (Fin (k + 1)))

private lemma measurableSet_Ico_coord_eq (m : ℕ → ℕ) (N L : ℕ) (x : Vilenkin.Group m) :
    MeasurableSet {t : Vilenkin.Group m | ∀ j, N ≤ j → j < L → t j = x j} := by
  rw [show {t : Vilenkin.Group m | ∀ j, N ≤ j → j < L → t j = x j} =
      ⋂ j ∈ Finset.Ico N L, {t : Vilenkin.Group m | t j = x j} by ext t; simp [Finset.mem_Ico]]
  exact Finset.measurableSet_biInter _ fun j _ ↦
    have := zmod_measurableSingletonClass (m j)
    (MeasurableSet.singleton (x j)).preimage (measurable_pi_apply j)

private lemma measurableSet_agreement_slice (m : ℕ → ℕ) (N q : ℕ) (x : Vilenkin.Group m) :
    MeasurableSet {t ∈ zeroCylinder m N | (∀ j, N ≤ j → j < q → t j = x j) ∧ t q ≠ x q} := by
  have := zmod_measurableSingletonClass (m q)
  have hne : MeasurableSet {t : Vilenkin.Group m | t q ≠ x q} :=
    (MeasurableSet.singleton (x q)).compl.preimage (measurable_pi_apply q)
  rw [show {t ∈ zeroCylinder m N | (∀ j, N ≤ j → j < q → t j = x j) ∧ t q ≠ x q} =
      zeroCylinder m N ∩
        ({t : Vilenkin.Group m | ∀ j, N ≤ j → j < q → t j = x j} ∩
          {t : Vilenkin.Group m | t q ≠ x q}) by ext t; simp]
  exact (measurableSet_zeroCylinder m N).inter ((measurableSet_Ico_coord_eq m N q x).inter hne)

private lemma measurableSet_tail_slice (m : ℕ → ℕ) (N L : ℕ) (x : Vilenkin.Group m) :
    MeasurableSet {t ∈ zeroCylinder m N | ∀ j, N ≤ j → j < L → t j = x j} := by
  rw [show {t ∈ zeroCylinder m N | ∀ j, N ≤ j → j < L → t j = x j} =
      zeroCylinder m N ∩ {t : Vilenkin.Group m | ∀ j, N ≤ j → j < L → t j = x j} by
    ext t; simp]
  exact (measurableSet_zeroCylinder m N).inter (measurableSet_Ico_coord_eq m N L x)

private lemma setIntegral_slice_le {m : ℕ → ℕ} {M c5 : ℝ} (hm : ∀ k, 2 ≤ m k)
    (hc5 : 0 < c5) (hM : ∀ j, (m j : ℝ) ≤ M)
    (heq5 : ∀ n : ℕ, (n = 1 ∨ radix m 1 ≤ n) → ∀ z : Vilenkin.Group m,
      (n : ℝ) * ‖fejerMeanKernel m n z‖ ≤ c5 * ∑ A ∈ Finset.range (length m n + 1),
        (radix m A : ℝ) * ‖fejerMeanKernel m (radix m A) z‖)
    {N k Q n : ℕ} {x : Vilenkin.Group m} (hkN : k < N) (hNn : radix m N ≤ n)
    {S : Set (Vilenkin.Group m)} (hS_meas : MeasurableSet S)
    (hS_cyl : S ⊆ cylinder m Q (fun j ↦ if j < N then 0 else x j))
    (hS_sum : ∀ t ∈ S, ∑ A ∈ Finset.range (length m n + 1),
        (radix m A : ℝ) * ‖fejerMeanKernel m (radix m A) (x - t)‖ ≤
      M * (radix m Q : ℝ) * (radix m k : ℝ)) :
    ∫ t in S, ‖fejerMeanKernel m n (x - t)‖ ∂(haarMeasure m hm) ≤
      (c5 * M) * (radix m k : ℝ) / (n : ℝ) := by
  have hn1 : n = 1 ∨ radix m 1 ≤ n := Or.inr
    ((radix_le_radix (hm_pos hm) (by omega : 1 ≤ N)).trans hNn)
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    (Nat.cast_pos.mpr (radix_pos (hm_pos hm) N)).trans_le (Nat.cast_le.mpr hNn)
  have hM_nn : 0 ≤ M := (Nat.cast_nonneg (α := ℝ) (m 0)).trans (hM 0)
  have hpt : ∀ t ∈ S, ‖fejerMeanKernel m n (x - t)‖ ≤
      (c5 * M) * (radix m Q : ℝ) * (radix m k : ℝ) / (n : ℝ) := by
    intro t ht
    have h5 := (heq5 n hn1 (x - t)).trans (mul_le_mul_of_nonneg_left (hS_sum t ht) hc5.le)
    rw [le_div_iff₀ hn_pos]; linarith
  have hint := setIntegral_norm_fejerMeanKernel_sub_le hm n Q x hS_meas hS_cyl (by positivity) hpt
  have hMQ_ne : (radix m Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (radix_ne_zero (hm_pos hm) Q)
  exact hint.trans_eq (by field_simp)

/-- Repaired coordinate-slice estimate in the boundary regime `k < N`, `N ≤ q`, `M_N ≤ n`:
integrating `‖K_n(x - t)‖` over `E_q = {t ∈ I_N | (∀ j ∈ [N, q), t j = x j) ∧ t q ≠ x q}`
cancels `M_q` against `μ(E_q) ≤ M_q⁻¹` and yields `∫_{E_q} ‖K_n(x - t)‖ dμ(t) ≤ c * M_k / n`. -/
theorem eq_10_repaired {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m) :
    ∃ c > 0, ∀ {N k q n : ℕ} {x : Vilenkin.Group m},
      k < N → N ≤ q → radix m N ≤ n → x ∈ offZeroBlock m N k N →
      ∫ t in {t ∈ zeroCylinder m N | (∀ j, N ≤ j → j < q → t j = x j) ∧ t q ≠ x q},
          ‖fejerMeanKernel m n (x - t)‖ ∂(haarMeasure m hm) ≤
        c * (radix m k : ℝ) / (n : ℝ) := by
  obtain ⟨c5, hc5, heq5⟩ := eq_5_repaired hm hbdd
  obtain ⟨M, hM⟩ := (isBounded_iff m).1 hbdd
  refine ⟨c5 * (M : ℝ), by
    have hMpos : 0 < M := lt_of_lt_of_le (hm_pos hm 0) (hM 0)
    positivity, fun {N k q n x} hkN hNq hNn hx ↦ ?_⟩
  refine setIntegral_slice_le hm hc5 (fun j ↦ Nat.cast_le.mpr (hM j)) heq5 hkN hNn
    (measurableSet_agreement_slice m N q x)
    (fun t ⟨htN, hagree, _⟩ j hj ↦ by
      dsimp only; split_ifs with hjN
      · exact htN j hjN
      · exact hagree j (Nat.le_of_not_lt hjN) hj)
    (fun t ⟨htN, _, htq⟩ ↦ ?_)
  have hxt_mem := mem_offZeroBlock_iff.mp (sub_mem_offZeroBlock_eq hkN hx htN)
  have hvan : ∀ A, q < A → fejerMeanKernel m (radix m A) (x - t) = 0 :=
    fun A hqA ↦ lemma_3_of_notMem_sub hm (by omega : k < A) hxt_mem.1 hxt_mem.2.1 (fun hall ↦ by
      have hq0 := hall q hqA
      rw [Pi.sub_apply, Pi.smul_apply, basisElem_apply_of_ne m (by omega : q ≠ k),
        smul_zero, sub_zero, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hq0
      exact htq hq0.symm)
  exact sum_range_radix_mul_norm_fejerMeanKernel_le hm hM hxt_mem.1 hxt_mem.2.1 hvan
    (R := length m n)

/-- Repaired tail-slice estimate in the boundary regime `k < N`, `M_N ≤ n`:
integrating `‖K_n(x - t)‖` over `E_tail = {t ∈ I_N | ∀ j ∈ [N, |n|), t j = x j}` yields
`∫_{E_tail} ‖K_n(x - t)‖ dμ(t) ≤ c * M_k / M_N`. -/
theorem eq_11_repaired {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m) :
    ∃ c > 0, ∀ {N k n : ℕ} {x : Vilenkin.Group m},
      k < N → radix m N ≤ n → x ∈ offZeroBlock m N k N →
      ∫ t in {t ∈ zeroCylinder m N | ∀ j, N ≤ j → j < length m n → t j = x j},
          ‖fejerMeanKernel m n (x - t)‖ ∂(haarMeasure m hm) ≤
        c * (radix m k : ℝ) / (radix m N : ℝ) := by
  obtain ⟨c5, hc5, heq5⟩ := eq_5_repaired hm hbdd
  obtain ⟨M, hM⟩ := (isBounded_iff m).1 hbdd
  refine ⟨c5 * (M : ℝ), by
    have hMpos : 0 < M := lt_of_lt_of_le (hm_pos hm 0) (hM 0)
    positivity, fun {N k n x} hkN hNn hx ↦ ?_⟩
  have hMN_pos : (0 : ℝ) < (radix m N : ℝ) := Nat.cast_pos.mpr (radix_pos (hm_pos hm) N)
  have hle := setIntegral_slice_le hm hc5 (fun j ↦ Nat.cast_le.mpr (hM j)) heq5 hkN hNn
    (measurableSet_tail_slice m N (length m n) x)
    (fun t ht j hj ↦ by
      dsimp only; split_ifs with hjN
      · exact ht.1 j hjN
      · exact ht.2 j (Nat.le_of_not_lt hjN) hj)
    (fun t ht ↦ by
      have hxt_mem := mem_offZeroBlock_iff.mp (sub_mem_offZeroBlock_eq hkN hx ht.1)
      exact sum_range_radix_mul_norm_fejerMeanKernel_le_base hm hM hxt_mem.1 hxt_mem.2.1)
  exact hle.trans (div_le_div_of_nonneg_left (by positivity) hMN_pos (Nat.cast_le.mpr hNn))

/-- Boundary case `l = N` of the `I_N`-integral estimate:
`∫_{I_N} ‖K_n(x - t)‖ dμ(t) ≤ c * M_k / M_N` for `k < N`, `M_N ≤ n`, and `x ∈ I_N^{k, N}`. -/
theorem lemma_4_eq {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m) :
    ∃ c > 0, ∀ {N k n : ℕ} {x : Vilenkin.Group m},
      k < N → radix m N ≤ n → x ∈ offZeroBlock m N k N →
      ∫ t in zeroCylinder m N, ‖fejerMeanKernel m n (x - t)‖ ∂(haarMeasure m hm) ≤
        c * (radix m k : ℝ) / (radix m N : ℝ) := by
  obtain ⟨c10, hc10, heq10⟩ := eq_10_repaired hm hbdd
  obtain ⟨c11, hc11, heq11⟩ := eq_11_repaired hm hbdd
  refine ⟨c10 + c11, add_pos hc10 hc11, fun {N k n x} hkN hNn hx ↦ ?_⟩
  classical
  set L : ℕ := length m n
  have hNL : N ≤ L := Nat.lt_succ_iff.mp ((radix_strictMono hm).lt_iff_lt.mp
    (hNn.trans_lt (lt_radix_succ_length hm n)))
  let Eq : ℕ → Set (Vilenkin.Group m) := fun q ↦
    {t ∈ zeroCylinder m N | (∀ j, N ≤ j → j < q → t j = x j) ∧ t q ≠ x q}
  let Etail : Set (Vilenkin.Group m) :=
    {t ∈ zeroCylinder m N | ∀ j, N ≤ j → j < L → t j = x j}
  have hpart : zeroCylinder m N = (⋃ q ∈ Finset.Ico N L, Eq q) ∪ Etail := by
    ext t; constructor
    · intro ht
      by_cases hall : ∀ j, N ≤ j → j < L → t j = x j
      · exact Or.inr ⟨ht, hall⟩
      · push Not at hall
        let S := (Finset.Ico N L).filter fun j ↦ t j ≠ x j
        have hS : S.Nonempty := by
          obtain ⟨j, hjN, hjL, hne⟩ := hall
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hjN, hjL⟩, hne⟩⟩
        set q := S.min' hS
        have hq_mem := Finset.min'_mem S hS
        obtain ⟨hNq, hqL⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hq_mem).1
        have hagree : ∀ j, N ≤ j → j < q → t j = x j := fun j hjN hjq ↦ by
          by_contra hne
          exact (Finset.min'_le S j (Finset.mem_filter.mpr
            ⟨Finset.mem_Ico.mpr ⟨hjN, hjq.trans hqL⟩, hne⟩)).not_gt hjq
        exact Or.inl (Set.mem_iUnion₂.mpr ⟨q, Finset.mem_Ico.mpr ⟨hNq, hqL⟩, ht, hagree,
          (Finset.mem_filter.mp hq_mem).2⟩)
    · rintro (ht | ht)
      · obtain ⟨_, _, htN, _⟩ := Set.mem_iUnion₂.mp ht; exact htN
      · exact ht.1
  have hdisj_q : (Finset.Ico N L : Set ℕ).PairwiseDisjoint Eq := fun q₁ _ q₂ _ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro t ht₁ ht₂
    rcases lt_or_gt_of_ne hne with h12 | h21
    · exact ht₁.2.2 (ht₂.2.1 q₁ (Finset.mem_Ico.mp ‹_›).1 h12)
    · exact ht₂.2.2 (ht₁.2.1 q₂ (Finset.mem_Ico.mp ‹_›).1 h21)
  have hdisj_tail : Disjoint (⋃ q ∈ Finset.Ico N L, Eq q) Etail := by
    rw [Set.disjoint_left]; intro t hq ht
    obtain ⟨q, hq_mem, _, _, hqt⟩ := Set.mem_iUnion₂.mp hq
    exact hqt (ht.2 q (Finset.mem_Ico.mp hq_mem).1 (Finset.mem_Ico.mp hq_mem).2)
  have hint_fn := integrable_norm_fejerMeanKernel_sub hm n x
  have hsplit : ∫ t in zeroCylinder m N, ‖fejerMeanKernel m n (x - t)‖ ∂(haarMeasure m hm) =
      (∑ q ∈ Finset.Ico N L, ∫ t in Eq q, ‖fejerMeanKernel m n (x - t)‖ ∂(haarMeasure m hm)) +
        ∫ t in Etail, ‖fejerMeanKernel m n (x - t)‖ ∂(haarMeasure m hm) := by
    rw [hpart, setIntegral_union hdisj_tail (measurableSet_tail_slice m N L x)
      hint_fn.integrableOn hint_fn.integrableOn,
      integral_biUnion_finset (Finset.Ico N L) (fun q _ ↦ measurableSet_agreement_slice m N q x)
        hdisj_q (fun _ _ ↦ hint_fn.integrableOn)]
  have hq_sum : ∑ q ∈ Finset.Ico N L,
        ∫ t in Eq q, ‖fejerMeanKernel m n (x - t)‖ ∂(haarMeasure m hm) ≤
      c10 * (radix m k : ℝ) / (radix m N : ℝ) := by
    have hterm : ∑ q ∈ Finset.Ico N L,
          ∫ t in Eq q, ‖fejerMeanKernel m n (x - t)‖ ∂(haarMeasure m hm) ≤
        ((L - N : ℕ) : ℝ) * (c10 * (radix m k : ℝ) / (n : ℝ)) :=
      (Finset.sum_le_sum fun q hq ↦ heq10 hkN (Finset.mem_Ico.mp hq).1 hNn hx).trans_eq
        (by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul])
    have hdiff_mul : (L - N) * radix m N ≤ n :=
      (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le).trans
        ((two_pow_mul_radix_le hm N (L - N)).trans
          (by rw [Nat.add_sub_cancel' hNL]
              exact radix_length_le hm (lt_of_lt_of_le (radix_pos (hm_pos hm) N) hNn)))
    have hMN_pos : (0 : ℝ) < (radix m N : ℝ) := Nat.cast_pos.mpr (radix_pos (hm_pos hm) N)
    have hn_pos : (0 : ℝ) < (n : ℝ) := hMN_pos.trans_le (Nat.cast_le.mpr hNn)
    have hcast : ((L - N : ℕ) : ℝ) * (radix m N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdiff_mul
    have hdiff_div : ((L - N : ℕ) : ℝ) / (n : ℝ) ≤ (radix m N : ℝ)⁻¹ :=
      (div_le_iff₀ hn_pos).mpr (by
        calc ((L - N : ℕ) : ℝ) = ((L - N : ℕ) : ℝ) * (radix m N : ℝ) * (radix m N : ℝ)⁻¹ := by
              field_simp
          _ ≤ (n : ℝ) * (radix m N : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right hcast (inv_nonneg.mpr hMN_pos.le)
          _ = (radix m N : ℝ)⁻¹ * (n : ℝ) := mul_comm _ _)
    have hcoeff : 0 ≤ c10 * (radix m k : ℝ) := by positivity
    exact (hterm.trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left hdiff_div hcoeff).trans_eq (div_eq_mul_inv _ _).symm)
  calc ∫ t in zeroCylinder m N, ‖fejerMeanKernel m n (x - t)‖ ∂(haarMeasure m hm)
      ≤ c10 * (radix m k : ℝ) / (radix m N : ℝ) +
          c11 * (radix m k : ℝ) / (radix m N : ℝ) := by
        rw [hsplit]; exact add_le_add hq_sum (heq11 hkN hNn hx)
    _ = (c10 + c11) * (radix m k : ℝ) / (radix m N : ℝ) := by ring

/-- Uniform `I_N`-integral estimate for Vilenkin--Fej\'er kernels across all off-zero blocks
`I_N^{k, l}` (`k < l ≤ N`) and all `n ≥ M_N` on any bounded Vilenkin group:
`∫_{I_N} ‖K_n(x - t)‖ dμ(t) ≤ c * M_l * M_k / M_N^2`. -/
theorem lemma_4 {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m) :
    ∃ c > 0, ∀ {N k l n : ℕ} {x : Vilenkin.Group m},
      k < l → l ≤ N → radix m N ≤ n → x ∈ offZeroBlock m N k l →
      ∫ t in zeroCylinder m N, ‖fejerMeanKernel m n (x - t)‖ ∂(haarMeasure m hm) ≤
        c * (radix m l : ℝ) * (radix m k : ℝ) / ((radix m N : ℝ) ^ 2) := by
  obtain ⟨c1, hc1, heq8⟩ := eq_8 hm hbdd
  obtain ⟨c2, hc2, h4eq⟩ := lemma_4_eq hm hbdd
  refine ⟨max c1 c2, lt_of_lt_of_le hc1 (le_max_left c1 c2), fun {N k l n x} hkl hlN hNn hx ↦ ?_⟩
  have hMN_ne : (radix m N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (radix_ne_zero (hm_pos hm) N)
  rcases eq_or_lt_of_le hlN with rfl | hlt
  · calc ∫ t in zeroCylinder m l, ‖fejerMeanKernel m n (x - t)‖ ∂(haarMeasure m hm)
        ≤ c2 * (radix m k : ℝ) / (radix m l : ℝ) := h4eq hkl hNn hx
      _ ≤ max c1 c2 * (radix m k : ℝ) / (radix m l : ℝ) := by
          gcongr; exact le_max_right c1 c2
      _ = max c1 c2 * (radix m l : ℝ) * (radix m k : ℝ) / ((radix m l : ℝ) ^ 2) := by field_simp
  · calc ∫ t in zeroCylinder m N, ‖fejerMeanKernel m n (x - t)‖ ∂(haarMeasure m hm)
        ≤ c1 * (radix m k : ℝ) * (radix m l : ℝ) / ((radix m N : ℝ) ^ 2) := heq8 hkl hlt hNn hx
      _ ≤ max c1 c2 * (radix m k : ℝ) * (radix m l : ℝ) / ((radix m N : ℝ) ^ 2) := by
          gcongr; exact le_max_left c1 c2
      _ = max c1 c2 * (radix m l : ℝ) * (radix m k : ℝ) / ((radix m N : ℝ) ^ 2) := by ring

end Papers.arxiv_1410_6416
