module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mainak Chowdhury, Andrea Goldsmith,
   "Low-complexity Decoding is Asymptotically Optimal in the SIMO MAC", arXiv:1404.2352 (v1),
   https://arxiv.org/abs/1404.2352. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1404_2352.SystemModel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_1404_2352.GeneralConstellations
import Papers.arxiv_1404_2352.GeneralFading

/-!
# Extensions: Faster Sublinear Error Decay and Vanishing Antenna Ratio

This module formalizes Subsections VI.D and VI.E of Section VI ("Extensions") of Mainak Chowdhury
and Andrea Goldsmith, *"Low-complexity Decoding is Asymptotically Optimal in the SIMO MAC"*,
`arXiv:1404.2352` (v1) (companion leaves `GeneralFading` and `GeneralConstellations` formalize
Subsections VI.A and VI.B–VI.C, respectively):

1. **Subsection VI.D — Faster Sublinear Error Decay**:
   the tail probability bound for $n^{1-\gamma}$ symbol errors ($0 < \gamma < 1$).
2. **Subsection VI.E — Asymptotically Vanishing Antenna Ratio $\alpha_n = (\log n)^{-\xi}$**:
   the antenna ratio sequence $\alpha_n = (\log n)^{-\xi}$ ($0 < \xi < 1$), a counterexample on
   `gaussianChannelMeasure m n` showing that the unscaled ($a = 1$) display in Lemma 4 fails for
   all sufficiently large $n$, the repaired Lemma 4 restoring $a > 0$, and the resulting
   channel-averaged exponential bound.

## Main declarations

- **Subsection VI.D**: `sublinearError_tail_bound`.
- **Subsection VI.E**: `alphaSeq`, `alphaSeq_def`, `alphaSeq_pos`, `tendsto_alphaSeq_zero`,
  `alphaSeq_mul_log`, `alphaSeq_mul_natCast_mul_log`, `lemma1mod_sqNorm_mulVec_tail_bound`,
  `lemma1mod_errorCoeffBox_tail_bound`, `not_eventually_lemma1mod_unscaled`,
  `lemma1mod_integral_exp_neg_sqNorm_le`.

## Source correspondence

`reliable_uncoded_transmission_low_complexity_decoder_journal.tex`:
- Section VI.D (lines 303–305, 750–752): `sublinearError_tail_bound`.
- Section VI.E (Lemma 4 `\label{lemma1mod}`, lines 753–776): `alphaSeq`,
  `lemma1mod_sqNorm_mulVec_tail_bound`, `lemma1mod_errorCoeffBox_tail_bound`,
  `not_eventually_lemma1mod_unscaled`, `lemma1mod_integral_exp_neg_sqNorm_le`.

## Formalization notes

- In Section VI.E, Lemma 4 (`\label{lemma1mod}`, lines 763–765 of `arXiv:1404.2352v1`) quantifies
  "there exists an $n_0$ and an $a > 0$" in prose, whereas the displayed inequality omits $a$
  ($a = 1$); `not_eventually_lemma1mod_unscaled` shows that the unscaled $a = 1$ display fails for
  all sufficiently large $n$, while `lemma1mod_sqNorm_mulVec_tail_bound` and
  `lemma1mod_errorCoeffBox_tail_bound` formalize the valid bound restoring $a > 0$.
- The downstream r-ISQ error-rate claims in Section VI.D and Theorems 4–5 of Section VI.E depend on
  the refuted r-ISQ decoding argument; see `Papers/arxiv_1404_2352/README.md`
  (`## Formalization Notes` and `## Refuted Key Results`) and
  `Papers/arxiv_1404_2352/RISQRefutation.lean` for details.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped Topology NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_1404_2352

/-! ### Subsection VI.D: Provably Faster Decay ($n^{1-\gamma}$ Sublinear Errors) -/

/-- Tail bound for sublinear symbol errors $\sum_j c_j^2 \ge n^{1-\gamma}$ ($0 < \gamma < 1$). -/
theorem sublinearError_tail_bound {α γ : ℝ} (hα : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ a > 0, ∃ n0 : ℕ, ∀ n ≥ n0, ∀ m : ℕ, α * (n : ℝ) ≤ (m : ℝ) →
      ∀ c : Fin n → ℝ, (n : ℝ) ^ (1 - γ) ≤ ∑ j : Fin n, (c j) ^ 2 →
        (gaussianChannelMeasure m n).real
          {H | sqNorm (H.mulVec c) < a * (n : ℝ) * Real.log (n : ℝ)} ≤
            Real.exp (-a * (n : ℝ) * Real.log (n : ℝ)) := by
  let a : ℝ := α * (1 - γ) / 4
  have ha : 0 < a := by dsimp [a]; have : 0 < 1 - γ := sub_pos.mpr hγ1; positivity
  refine ⟨a, ha, 1, fun n hn m hm c hc ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have hbase_ge : (n : ℝ) ^ (1 - γ) ≤ 1 + 2 * (1 : ℝ) * ∑ j : Fin n, (c j) ^ 2 := by
    have : 0 ≤ (n : ℝ) ^ (1 - γ) := Real.rpow_nonneg hn_pos.le _; linarith
  have hm_nonpos : -(m : ℝ) / 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg m)) zero_le_two
  have hrpow : (1 + 2 * (1 : ℝ) * ∑ j : Fin n, (c j) ^ 2) ^ (-(m : ℝ) / 2) ≤
      Real.exp (-2 * a * (n : ℝ) * Real.log (n : ℝ)) := by
    calc (1 + 2 * (1 : ℝ) * ∑ j : Fin n, (c j) ^ 2) ^ (-(m : ℝ) / 2)
        ≤ ((n : ℝ) ^ (1 - γ)) ^ (-(m : ℝ) / 2) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn_pos _) hbase_ge hm_nonpos
      _ ≤ ((n : ℝ) ^ (1 - γ)) ^ (-α * (n : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (Real.one_le_rpow hn1 (by linarith)) (by linarith)
      _ = Real.exp (-2 * a * (n : ℝ) * Real.log (n : ℝ)) := by
          rw [← Real.rpow_mul hn_pos.le, Real.rpow_def_of_pos hn_pos]; dsimp [a]; ring_nf
  refine (measureReal_sqNorm_mulVec_lt_le_exp_mul_rpow m n c zero_le_one).trans ?_
  calc Real.exp (1 * (a * (n : ℝ) * Real.log (n : ℝ))) *
        (1 + 2 * 1 * ∑ j : Fin n, (c j) ^ 2) ^ (-(m : ℝ) / 2)
      ≤ Real.exp (1 * (a * (n : ℝ) * Real.log (n : ℝ))) *
          Real.exp (-2 * a * (n : ℝ) * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hrpow (Real.exp_nonneg _)
    _ = Real.exp (-a * (n : ℝ) * Real.log (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring

/-! ### Subsection VI.E: Asymptotically Vanishing Sequence $\alpha_n = (\log n)^{-\xi}$ -/

/-- The asymptotically vanishing antenna-to-user ratio sequence
$\alpha_n = 1 / (\log n)^\xi$. -/
def alphaSeq (ξ : ℝ) (n : ℕ) : ℝ := 1 / (Real.log (n : ℝ)) ^ ξ
/-- Defining formula for `alphaSeq`. -/
theorem alphaSeq_def (ξ : ℝ) (n : ℕ) : alphaSeq ξ n = 1 / (Real.log (n : ℝ)) ^ ξ := by rfl
/-- For $n \ge 2$, $\alpha_n > 0$. -/
theorem alphaSeq_pos (ξ : ℝ) {n : ℕ} (hn : 2 ≤ n) : 0 < alphaSeq ξ n := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  rw [alphaSeq_def]; exact div_pos zero_lt_one (Real.rpow_pos_of_pos (Real.log_pos hn1) ξ)
/-- For $\xi > 0$, $\alpha_n = (\log n)^{-\xi} \to 0$ as $n \to \infty$. -/
theorem tendsto_alphaSeq_zero {ξ : ℝ} (hξ : 0 < ξ) :
    Filter.Tendsto (alphaSeq ξ) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (-ξ)) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hξ).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  rw [alphaSeq_def, one_div, Real.rpow_neg (Real.log_pos hn1).le]
/-- Algebraic identity $\alpha_n \log n = (\log n)^{1-\xi}$ for $n \ge 2$. -/
theorem alphaSeq_mul_log (ξ : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    alphaSeq ξ n * Real.log (n : ℝ) = (Real.log (n : ℝ)) ^ (1 - ξ) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  rw [alphaSeq_def, one_div, ← Real.rpow_neg hlog.le,
    show (1 - ξ : ℝ) = -ξ + 1 by ring, Real.rpow_add hlog, Real.rpow_one]
/-- Algebraic identity $\alpha_n n \log n = n (\log n)^{1-\xi}$ for $n \ge 2$. -/
theorem alphaSeq_mul_natCast_mul_log (ξ : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    alphaSeq ξ n * (n : ℝ) * Real.log (n : ℝ) = (n : ℝ) * (Real.log (n : ℝ)) ^ (1 - ξ) := by
  rw [mul_right_comm, alphaSeq_mul_log ξ hn, mul_comm]
/-- Repaired Lemma 4 (with explicit scale factor $a > 0$): for any $\xi \in (0, 1)$ and $k' > 0$,
there exist $n_0$ and $a > 0$ such that for all $n > n_0$, $m \ge \alpha_n n$, and
$\sum_j c_j^2 \ge k' n$,
$P(\|\mathbf{H}\mathbf{c}\|_2^2 < a n (\log n)^{1-\xi}) \le \exp(-a n (\log n)^{1-\xi})$. -/
theorem lemma1mod_sqNorm_mulVec_tail_bound {ξ k' : ℝ} (_hξ0 : 0 < ξ) (_hξ1 : ξ < 1) (hk' : 0 < k') :
    ∃ n0 : ℕ, ∃ a > 0, ∀ n > n0, ∀ m : ℕ, alphaSeq ξ n * (n : ℝ) ≤ (m : ℝ) →
      ∀ c : Fin n → ℝ, k' * (n : ℝ) ≤ ∑ j : Fin n, (c j) ^ 2 → (gaussianChannelMeasure m n).real
          {H | sqNorm (H.mulVec c) < a * (n : ℝ) * (Real.log (n : ℝ)) ^ (1 - ξ)} ≤
            Real.exp (-a * (n : ℝ) * (Real.log (n : ℝ)) ^ (1 - ξ)) := by
  let a : ℝ := 1 / 8
  have ha : 0 < a := by dsimp [a]; norm_num
  obtain ⟨n0, hn0⟩ := exists_nat_gt (max ((2 * k')⁻¹ ^ 2) 2)
  refine ⟨n0, a, ha, fun n hn m hm c hc ↦ ?_⟩
  have hgt : max ((2 * k')⁻¹ ^ 2) 2 < (n : ℝ) := hn0.trans (by exact_mod_cast hn)
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) < n := (le_max_right _ _).trans_lt hgt; exact_mod_cast this.le
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans hn1
  have hsqrt_le : (2 * k')⁻¹ ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (2 * k')⁻¹)]
    exact Real.sqrt_le_sqrt ((le_max_left _ _).trans_lt hgt).le
  have hbase_ge : (n : ℝ) ^ (1 / 2 : ℝ) ≤ 1 + 2 * (1 : ℝ) * ∑ j : Fin n, (c j) ^ 2 := by
    rw [← Real.sqrt_eq_rpow]
    have hmul : 1 ≤ 2 * k' * Real.sqrt (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ 2 * k')
      rwa [mul_inv_cancel₀ (by positivity)] at this
    have hsq := mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg (n : ℝ))
    rw [one_mul, mul_assoc, Real.mul_self_sqrt hn_pos.le] at hsq; linarith
  have hm_nonpos : -(m : ℝ) / 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg m)) zero_le_two
  have hrpow : (1 + 2 * (1 : ℝ) * ∑ j : Fin n, (c j) ^ 2) ^ (-(m : ℝ) / 2) ≤
      Real.exp (-2 * a * (n : ℝ) * (Real.log (n : ℝ)) ^ (1 - ξ)) := by
    calc (1 + 2 * (1 : ℝ) * ∑ j : Fin n, (c j) ^ 2) ^ (-(m : ℝ) / 2)
        ≤ ((n : ℝ) ^ (1 / 2 : ℝ)) ^ (-(m : ℝ) / 2) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn_pos _) hbase_ge hm_nonpos
      _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ)) ^ (-(alphaSeq ξ n * (n : ℝ)) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (Real.one_le_rpow hn1.le (by norm_num)) (by linarith)
      _ = Real.exp (-2 * a * (n : ℝ) * (Real.log (n : ℝ)) ^ (1 - ξ)) := by
          rw [← Real.rpow_mul hn_pos.le, Real.rpow_def_of_pos hn_pos]
          congr 1; have hid := alphaSeq_mul_natCast_mul_log ξ hn2
          dsimp [a]; linear_combination -(1 / 4 : ℝ) * hid
  refine (measureReal_sqNorm_mulVec_lt_le_exp_mul_rpow m n c zero_le_one).trans ?_
  calc Real.exp (1 * (a * (n : ℝ) * (Real.log (n : ℝ)) ^ (1 - ξ))) *
        (1 + 2 * 1 * ∑ j : Fin n, (c j) ^ 2) ^ (-(m : ℝ) / 2)
      ≤ Real.exp (1 * (a * (n : ℝ) * (Real.log (n : ℝ)) ^ (1 - ξ))) *
          Real.exp (-2 * a * (n : ℝ) * (Real.log (n : ℝ)) ^ (1 - ξ)) :=
        mul_le_mul_of_nonneg_left hrpow (Real.exp_nonneg _)
    _ = Real.exp (-a * (n : ℝ) * (Real.log (n : ℝ)) ^ (1 - ξ)) := by
        rw [← Real.exp_add]; congr 1; ring
/-- Repaired Lemma 4 on `errorCoeffBox (prefixErrorSet n i)` for any $i > k' n$. -/
theorem lemma1mod_errorCoeffBox_tail_bound {ξ k' : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (hk' : 0 < k') :
    ∃ n0 : ℕ, ∃ a > 0, ∀ n > n0, ∀ m : ℕ, alphaSeq ξ n * (n : ℝ) ≤ (m : ℝ) →
      ∀ i : ℕ, i ≤ n → k' * (n : ℝ) < (i : ℝ) → ∀ c ∈ errorCoeffBox (prefixErrorSet n i),
          (gaussianChannelMeasure m n).real
            {H | sqNorm (H.mulVec c) < a * (n : ℝ) * (Real.log (n : ℝ)) ^ (1 - ξ)} ≤
              Real.exp (-a * (n : ℝ) * (Real.log (n : ℝ)) ^ (1 - ξ)) := by
  obtain ⟨n0, a, ha, hbound⟩ := lemma1mod_sqNorm_mulVec_tail_bound hξ0 hξ1 hk'
  refine ⟨n0, a, ha, fun n hn m hm i hi hik' c hc ↦ hbound n hn m hm c ?_⟩
  have hcard := card_le_sum_sq_of_mem_errorCoeffBox hc
  rw [card_prefixErrorSet hi] at hcard
  exact hik'.le.trans hcard
/-- Central Gaussian interval lower bound: for any $\delta > 0$,
$\mathcal{N}(0, 1)(-\delta, \delta) \ge \frac{1}{3} \min(\delta, 1)$. -/
private lemma measureReal_gaussianReal_zero_one_abs_lt_ge {δ : ℝ} (hδ : 0 < δ) :
    (1 / 3 : ℝ) * min δ 1 ≤ (ProbabilityTheory.gaussianReal 0 1).real {z : ℝ | |z| < δ} := by
  let r : ℝ := min δ 1
  have hr_pos : 0 < r := lt_min hδ zero_lt_one
  have hr_le1 : r ≤ 1 := min_le_right δ 1
  have hr_leδ : r ≤ δ := min_le_left δ 1
  rw [measureReal_gaussianReal_abs_lt_eq_stdNormalCdf_sub hδ.le]
  have hmono_cdf : stdNormalCdf r - stdNormalCdf (-r) ≤ stdNormalCdf δ - stdNormalCdf (-δ) := by
    have h1 : stdNormalCdf r ≤ stdNormalCdf δ := by
      simp only [stdNormalCdf_def]
      exact (ProbabilityTheory.monotone_cdf (ProbabilityTheory.gaussianReal 0 1)) hr_leδ
    have h2 : stdNormalCdf (-δ) ≤ stdNormalCdf (-r) := by
      simp only [stdNormalCdf_def]
      exact (ProbabilityTheory.monotone_cdf (ProbabilityTheory.gaussianReal 0 1)) (by linarith)
    linarith
  refine le_trans ?_ hmono_cdf
  rw [stdNormalCdf_neg,
    show stdNormalCdf r - (1 - stdNormalCdf r) = 2 * (stdNormalCdf r - 1 / 2) by ring]
  have hderiv : ∀ x, HasDerivAt stdNormalCdf (ProbabilityTheory.gaussianPDFReal 0 1 x) x :=
    fun x ↦ by
    rw [funext stdNormalCdf_def]
    exact TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x
  obtain ⟨c, ⟨hc0, hcr⟩, hslope⟩ := exists_hasDerivAt_eq_slope stdNormalCdf
    (ProbabilityTheory.gaussianPDFReal 0 1) hr_pos continuous_stdNormalCdf.continuousOn
    (fun x _ ↦ hderiv x)
  rw [stdNormalCdf_zero, sub_zero, eq_div_iff hr_pos.ne'] at hslope
  have hdens_ge : (1 / 6 : ℝ) ≤ ProbabilityTheory.gaussianPDFReal 0 1 c := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    have hc1 : c ≤ 1 := hcr.le.trans hr_le1
    have hc2 : -(c ^ 2 / 2) ≥ -(1 / 2 : ℝ) := by nlinarith
    have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-(c ^ 2 / 2)) := by
      have h1 := Real.add_one_le_exp (-(c ^ 2 / 2)); linarith
    have hsqrt_le : Real.sqrt (2 * Real.pi) ≤ 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])
    have hinv_ge : (1 / 3 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [one_div]; exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt_le
    nlinarith
  nlinarith
/-- Counterexample to the unscaled ($a = 1$) display in Lemma 4: for any $\xi \in (0, 1)$ and
$k' \in (0, 1)$, it is false that there exists $n_0$ such that for all $n > n_0$, all
$m \ge \alpha_n n$, all $i > k' n$ ($i \le n$), and all
$c \in \mathrm{errorCoeffBox}(\mathrm{prefixErrorSet}(n, i))$,
$P(\|\mathbf{H}\mathbf{c}\|_2^2 < n (\log n)^{1-\xi}) \le \exp(-n (\log n)^{1-\xi})$. -/
theorem not_eventually_lemma1mod_unscaled {ξ k' : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (_hk'0 : 0 < k') (hk'1 : k' < 1) :
    ¬ (∃ n0 : ℕ, ∀ n > n0, ∀ m : ℕ, alphaSeq ξ n * (n : ℝ) ≤ (m : ℝ) →
        ∀ i : ℕ, i ≤ n → k' * (n : ℝ) < (i : ℝ) → ∀ c ∈ errorCoeffBox (prefixErrorSet n i),
            (gaussianChannelMeasure m n).real
              {H | sqNorm (H.mulVec c) < (n : ℝ) * (Real.log (n : ℝ)) ^ (1 - ξ)} ≤
                Real.exp (-(n : ℝ) * (Real.log (n : ℝ)) ^ (1 - ξ))) := by
  rintro ⟨n0, hbound⟩
  have h1mξ : 0 < 1 - ξ := sub_pos.mpr hξ1
  have htend_log : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htend1 : Filter.Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (1 - ξ))
      Filter.atTop Filter.atTop := (tendsto_rpow_atTop h1mξ).comp htend_log
  have htend2 : Filter.Tendsto (fun n : ℕ ↦ alphaSeq ξ n * (n : ℝ)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ htend1
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) :=
      (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
    rw [← alphaSeq_mul_log ξ hn]
    exact mul_le_mul_of_nonneg_left hlog_le (alphaSeq_pos ξ hn).le
  have hev := (htend1.eventually_gt_atTop (8 * (1 + Real.log 3))).and
    ((htend2.eventually_ge_atTop 1).and
      ((htend_log.eventually_gt_atTop 2).and (Filter.eventually_gt_atTop (max n0 2))))
  obtain ⟨n, hlog1mξ, hαn_ge1, hlog_gt2, hn_gt⟩ := hev.exists
  have hn0 : n > n0 := (le_max_left n0 2).trans_lt hn_gt
  have hn2 : 2 < n := (le_max_right n0 2).trans_lt hn_gt
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_gt1 : 1 < Real.log (n : ℝ) := by linarith
  let m : ℕ := Nat.ceil (alphaSeq ξ n * (n : ℝ))
  have hm_ge : alphaSeq ξ n * (n : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (by linarith)
  have hm_le : (m : ℝ) ≤ 2 * (alphaSeq ξ n * (n : ℝ)) := by
    have hlt := (Nat.ceil_lt_add_one (by linarith : 0 ≤ alphaSeq ξ n * (n : ℝ))).le
    dsimp [m]; linarith
  let c : Fin n → ℝ := fun _ ↦ 1
  have hc_mem : c ∈ errorCoeffBox (prefixErrorSet n n) := by
    rw [mem_errorCoeffBox_iff]
    exact ⟨fun _ _ ↦ ⟨le_rfl, one_le_two⟩, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩⟩
  have hsqc : sqNorm c = (n : ℝ) := by simp [sqNorm_def, c]
  have hclaim := hbound n hn0 m hm_ge n le_rfl (by nlinarith) c hc_mem
  let B : ℝ := (n : ℝ) * (Real.log (n : ℝ)) ^ (1 - ξ)
  have hB_pos : 0 < B := by dsimp [B]; positivity
  let R : ℝ := Real.sqrt (B / (m : ℝ))
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (div_pos hB_pos (Nat.cast_pos.mpr hm_pos))
  let rowSet : Set (Fin n → ℝ) := {h | |∑ j : Fin n, h j * c j| < R}
  let boxSet : Set (Matrix (Fin m) (Fin n) ℝ) := Set.univ.pi fun _ : Fin m ↦ rowSet
  have hbox_sub : boxSet ⊆ {H : Matrix (Fin m) (Fin n) ℝ | sqNorm (H.mulVec c) < B} := fun H hH ↦ by
    change sqNorm (H.mulVec c) < B
    rw [sqNorm_def]
    have hterm : ∀ i : Fin m, (H.mulVec c i) ^ 2 < B / (m : ℝ) := fun i ↦ by
      have hi : |∑ j : Fin n, H i j * c j| < R := hH i trivial
      have hdot : H.mulVec c i = ∑ j : Fin n, H i j * c j := by simp [Matrix.mulVec, dotProduct]
      rw [hdot, ← sq_abs]
      refine (pow_lt_pow_left₀ hi (abs_nonneg _) two_ne_zero).trans_eq ?_
      dsimp [R]; exact Real.sq_sqrt (div_nonneg hB_pos.le (Nat.cast_nonneg m))
    calc ∑ i : Fin m, (H.mulVec c i) ^ 2 < ∑ _i : Fin m, B / (m : ℝ) :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm_pos⟩⟩) fun i _ ↦ hterm i
      _ = B := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_div_cancel₀ B (Nat.cast_ne_zero.mpr hm_pos.ne')
  have hbox_prob : (gaussianChannelMeasure m n).real boxSet =
      ((gaussianRowMeasure n).real rowSet) ^ m := by
    rw [Measure.real, gaussianChannelMeasure_def]
    change ((Measure.pi fun _ : Fin m ↦ gaussianRowMeasure n)
      (Set.univ.pi fun _ : Fin m ↦ rowSet)).toReal = ((gaussianRowMeasure n).real rowSet) ^ m
    rw [Measure.pi_pi, ENNReal.toReal_prod]; simp [Measure.real]
  have hrow_law : (gaussianRowMeasure n).real rowSet =
      (ProbabilityTheory.gaussianReal 0 1).real {z : ℝ | |z| < R / Real.sqrt (n : ℝ)} := by
    have hφ : Measurable (fun h : Fin n → ℝ ↦ ∑ j : Fin n, h j * c j) := by fun_prop
    have h1 : (gaussianRowMeasure n).real rowSet =
        ((gaussianRowMeasure n).map (fun h : Fin n → ℝ ↦ ∑ j : Fin n, h j * c j)).real
          {w : ℝ | |w| < R} := by
      rw [map_measureReal_apply hφ (measurableSet_lt continuous_abs.measurable measurable_const)]
      rfl
    rw [h1, map_dotProduct_gaussianRowMeasure c]
    have hset1 : {w : ℝ | |w| < R} = Set.Ioo (-R) R := by ext w; simp [abs_lt]
    have hset2 : {z : ℝ | |z| < R / Real.sqrt (n : ℝ)} =
        Set.Ioo (-(R / Real.sqrt (n : ℝ))) (R / Real.sqrt (n : ℝ)) := by ext z; simp [abs_lt]
    let v : ℝ≥0 := ⟨sqNorm c, sqNorm_nonneg c⟩
    have hv_ne : v ≠ 0 := by
      intro h0; have : sqNorm c = 0 := congrArg NNReal.toReal h0; linarith
    have hv_coe : (v : ℝ) = (n : ℝ) := hsqc
    have hR_div_nn : 0 ≤ R / Real.sqrt (n : ℝ) := by positivity
    change (ProbabilityTheory.gaussianReal 0 v).real {w : ℝ | |w| < R} = _
    rw [hset1, hset2, TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 hv_ne
        (by linarith : -R ≤ R) Subset.rfl Set.Ioo_subset_Icc_self,
      TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
        (by linarith : -(R / Real.sqrt (n : ℝ)) ≤ R / Real.sqrt (n : ℝ))
        Subset.rfl Set.Ioo_subset_Icc_self, hv_coe]
    simp [neg_div]
  have hδ_ge : 1 / Real.sqrt (n : ℝ) ≤ min (R / Real.sqrt (n : ℝ)) 1 := by
    refine le_min ?_ ?_
    · rw [div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr hn_pos), ← Real.sqrt_one]
      refine Real.sqrt_le_sqrt ((le_div_iff₀ (Nat.cast_pos.mpr hm_pos)).mpr ?_)
      have h1 : alphaSeq ξ n * (n : ℝ) * Real.log (n : ℝ) = B :=
        alphaSeq_mul_natCast_mul_log ξ (by omega)
      have hnn : 0 ≤ alphaSeq ξ n * (n : ℝ) := by linarith
      nlinarith
    · rw [div_le_iff₀ (Real.sqrt_pos.mpr hn_pos), one_mul, ← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
  have hrow_ge : Real.exp (-(1 / 2 : ℝ) * Real.log (n : ℝ) - Real.log 3) ≤
      (gaussianRowMeasure n).real rowSet := by
    rw [hrow_law]
    have h1 := measureReal_gaussianReal_zero_one_abs_lt_ge
      (div_pos hR_pos (Real.sqrt_pos.mpr hn_pos))
    have h2 : (1 / 3 : ℝ) * (1 / Real.sqrt (n : ℝ)) ≤ (1 / 3 : ℝ) * min (R / Real.sqrt (n : ℝ)) 1 :=
      mul_le_mul_of_nonneg_left hδ_ge (by norm_num)
    have h3 : Real.exp (-(1 / 2 : ℝ) * Real.log (n : ℝ) - Real.log 3) =
        (1 / 3 : ℝ) * (1 / Real.sqrt (n : ℝ)) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num),
        mul_comm (-(1 / 2 : ℝ)) (Real.log (n : ℝ)), ← Real.rpow_def_of_pos hn_pos,
        Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]
      ring
    linarith
  have hpow_ge : Real.exp (-(3 / 4 : ℝ) * B) < ((gaussianRowMeasure n).real rowSet) ^ m := by
    refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (Real.exp_nonneg _) hrow_ge m)
    rw [← Real.exp_nat_mul]
    refine Real.exp_lt_exp.mpr ?_
    have hid := alphaSeq_mul_natCast_mul_log ξ (by omega : 2 ≤ n)
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have h1 : (m : ℝ) * ((1 / 2 : ℝ) * Real.log (n : ℝ) + Real.log 3) < (3 / 4 : ℝ) * B := by
      calc (m : ℝ) * ((1 / 2 : ℝ) * Real.log (n : ℝ) + Real.log 3) ≤ (alphaSeq ξ n * (n : ℝ) + 1) *
              ((1 / 2 : ℝ) * Real.log (n : ℝ) + Real.log 3) := by
            have hlt := (Nat.ceil_lt_add_one (by linarith : 0 ≤ alphaSeq ξ n * (n : ℝ))).le
            exact mul_le_mul_of_nonneg_right hlt (by positivity)
        _ = (1 / 2 : ℝ) * B + alphaSeq ξ n * (n : ℝ) * Real.log 3 +
              (1 / 2 : ℝ) * Real.log (n : ℝ) + Real.log 3 := by
            dsimp [B]; rw [← hid]; ring
        _ < (3 / 4 : ℝ) * B := by
            have hα1 : alphaSeq ξ n ≤ 1 := by
              rw [alphaSeq_def, div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _), one_mul]
              exact Real.one_le_rpow hlog_gt1.le hξ0.le
            have hle_n : alphaSeq ξ n * (n : ℝ) ≤ (n : ℝ) := mul_le_of_le_one_left hn_pos.le hα1
            have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) :=
              (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
            dsimp [B]; nlinarith
    linarith
  have hlt_exp : Real.exp (-B) < Real.exp (-(3 / 4 : ℝ) * B) := Real.exp_lt_exp.mpr (by linarith)
  have hprob_ge : ((gaussianRowMeasure n).real rowSet) ^ m ≤
      (gaussianChannelMeasure m n).real {H | sqNorm (H.mulVec c) < B} := by
    rw [← hbox_prob]; exact measureReal_mono hbox_sub
  have hclaim' : (gaussianChannelMeasure m n).real {H | sqNorm (H.mulVec c) < B} ≤
      Real.exp (-B) := by simpa [B, neg_mul] using hclaim
  linarith
/-- Measurability of $H \mapsto \|\mathbf{H}\mathbf{c}\|_2^2$. -/
private lemma measurable_sqNorm_mulVec {m n : ℕ} (c : Fin n → ℝ) :
    Measurable (fun H : Matrix (Fin m) (Fin n) ℝ ↦ sqNorm (H.mulVec c)) := by
  simp only [sqNorm_def, Matrix.mulVec, dotProduct]; fun_prop
/-- Channel-averaged exponential bound under $\alpha_n = (\log n)^{-\xi}$. -/
theorem lemma1mod_integral_exp_neg_sqNorm_le {ξ σ ε k' : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (hσ : 0 < σ) (_hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hk' : 0 < k') :
    ∃ a1 > 0, ∃ n0 : ℕ, ∀ n > n0, ∀ m : ℕ, alphaSeq ξ n * (n : ℝ) ≤ (m : ℝ) →
      ∀ c : Fin n → ℝ, k' * (n : ℝ) ≤ ∑ j : Fin n, (c j) ^ 2 → ∫ H : Matrix (Fin m) (Fin n) ℝ,
            Real.exp (-(1 - 4 * ε) ^ 2 * sqNorm (H.mulVec c) / (8 * σ ^ 2))
            ∂(gaussianChannelMeasure m n) ≤
          2 * Real.exp (-a1 * (n : ℝ) * (Real.log (n : ℝ)) ^ (1 - ξ)) := by
  obtain ⟨n0, a, ha, htail⟩ := lemma1mod_sqNorm_mulVec_tail_bound hξ0 hξ1 hk'
  have h14ε : 0 < 1 - 4 * ε := by linarith
  let s : ℝ := (1 - 4 * ε) ^ 2 / (8 * σ ^ 2)
  have hs : 0 < s := by dsimp [s]; positivity
  let a1 : ℝ := min s 1 * a
  have ha1 : 0 < a1 := mul_pos (lt_min hs zero_lt_one) ha
  refine ⟨a1, ha1, max n0 2, fun n hn m hm c hc ↦ ?_⟩
  have hn0 : n > n0 := (le_max_left n0 2).trans_lt hn
  have hn2 : 2 < n := (le_max_right n0 2).trans_lt hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  let d0 : ℝ := a1 * (n : ℝ) * (Real.log (n : ℝ)) ^ (1 - ξ)
  have hd0 : 0 ≤ d0 := by dsimp [d0]; positivity
  let X : Matrix (Fin m) (Fin n) ℝ → ℝ :=
    fun H ↦ (1 - 4 * ε) ^ 2 * sqNorm (H.mulVec c) / (8 * σ ^ 2)
  have hX_meas : Measurable X :=
    ((measurable_sqNorm_mulVec c).const_mul ((1 - 4 * ε) ^ 2)).div_const (8 * σ ^ 2)
  have hX_nn : ∀ H, 0 ≤ X H := fun H ↦ by
    dsimp [X]; have := sqNorm_nonneg (H.mulVec c); positivity
  have hsub : {H | X H < d0} ⊆
      {H | sqNorm (H.mulVec c) < a * (n : ℝ) * (Real.log (n : ℝ)) ^ (1 - ξ)} := fun H hH ↦ by
    rw [Set.mem_ofPred_eq] at hH ⊢
    have hX_eq : X H = s * sqNorm (H.mulVec c) := by dsimp [X, s]; ring
    have hd0_le : d0 ≤ s * (a * (n : ℝ) * (Real.log (n : ℝ)) ^ (1 - ξ)) := by
      dsimp [d0, a1]
      have : min s 1 ≤ s := min_le_left s 1
      have hnn : 0 ≤ a * (n : ℝ) * (Real.log (n : ℝ)) ^ (1 - ξ) := by positivity
      nlinarith
    exact lt_of_mul_lt_mul_left (hX_eq ▸ hH.trans_le hd0_le) hs.le
  have htail_X : (gaussianChannelMeasure m n).real {H | X H < d0} ≤ Real.exp (-d0) := by
    refine (measureReal_mono hsub).trans ((htail n hn0 m hm c hc).trans (Real.exp_le_exp.mpr ?_))
    dsimp [d0, a1]
    have : min s 1 ≤ 1 := min_le_right s 1
    have hnn : 0 ≤ a * (n : ℝ) * (Real.log (n : ℝ)) ^ (1 - ξ) := by positivity
    nlinarith
  have hrew : (fun H : Matrix (Fin m) (Fin n) ℝ ↦
      Real.exp (-(1 - 4 * ε) ^ 2 * sqNorm (H.mulVec c) / (8 * σ ^ 2))) =
      fun H ↦ Real.exp (-X H) := by ext H; dsimp [X]; ring_nf
  rw [hrew]
  simpa [d0] using integral_exp_neg_le_two_mul_exp_neg
    (gaussianChannelMeasure m n) hX_meas hX_nn hd0 htail_X

end Papers.arxiv_1404_2352
end
