module

public import PaperLib.Analysis.WalshSeries.Conjugate
public import Papers.arxiv_1410_7636.AtomicFejerBounds
public import Papers.arxiv_1410_7636.StrongDivergence
public import Papers.arxiv_1410_7636.WeakDivergence

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Strong Hardy-Space Convergence and Divergence Regimes of Walsh–Fejér Means

Complete Hardy-space $H_p(G)$ strong convergence and divergence theory of Walsh–Fejér means on the
Cantor dyadic group $G = (\mathbb{Z}/2\mathbb{Z})^{\mathbb{N}}$ for `arXiv:1410.7636v1`:

1. **Weighted Cesàro–Fejér strong $H_p(G)$ convergence ($0 < p \le 1 / 2$)**: level-$1$ contraction
   $\|\mathrm{regular}(\sigma_1 F)\|_{H_p} \le \|F\|_{H_p}$, weighted strong Hardy-space inequality
   $(\log^{\lfloor 1 / 2 + p \rfloor} n)^{-1} \sum_{m=1}^n
   \|\mathrm{regular}(\sigma_m F)\|_{H_p}^p / m^{2 - 2p} \le c_p \|F\|_{H_p}^p$ ($n \ge 2$) via
   Burkholder–Gundy–Khintchine averaging over conjugate martingale transforms, and non-vacuity on
   zero-mean unit-norm Dirichlet-difference atoms.
2. **Weisz's uniform $H_p \to H_p$ boundedness and strong sum bound ($1 / 2 < p < \infty$)**:
   convolution-Hölder bound $\|\sigma_k F\|_{L^p(G)} \le 2 \|F\|_{H_p(G)}$ ($1 < p < \infty$),
   combined with atomic $H_p \to L^p$ boundedness ($1 / 2 < p \le 1$) and conjugate-transform
   lifting to yield $\|\mathrm{regular}(\sigma_k F)\|_{H_p} \le c_p \|F\|_{H_p}$ and
   $n^{1 - 2p} \sum_{k=1}^n \|\mathrm{regular}(\sigma_k F)\|_{H_p}^p / k^{2 - 2p} \le
   c_p \|F\|_{H_p}^p$ ($n \ge 1$).
3. **Goginava's unboundedness ($0 < p \le 1 / 2$) and refutation of uniform $H_p \to H_p$ bounds**:
   unified $L^p$-unboundedness $\sup_n \|\sigma_n F\|_{L^p(G)} = \infty$ across $0 < p \le 1 / 2$,
   refuting uniform $H_p(G) \to H_p(G)$ boundedness of Walsh–Fejér means for $0 < p \le 1 / 2$.

## Main declarations

* `Papers.«arxiv-1410.7636».DyadicMartingale.hardyENNorm_regular_fejerMean_one_le`,
  `Papers.«arxiv-1410.7636».DyadicMartingale.exists_sum_hardyENNorm_regular_fejerMean_le`,
  `Papers.«arxiv-1410.7636».DyadicMartingale.exists_sum_hardyNorm_regular_fejerMean_le`,
  `Papers.«arxiv-1410.7636».exists_sum_hardyNorm_fejerMean_dyadicDirichletAtom`.
* `Papers.«arxiv-1410.7636».DyadicMartingale.eLpNorm_fejerMean_le_two_mul_hardyENNorm_of_one_lt`,
  `Papers.«arxiv-1410.7636».DyadicMartingale.exists_hardyENNorm_regular_fejerMean_le_of_gt_half`,
  `Papers.«arxiv-1410.7636».DyadicMartingale.exists_hardyNorm_regular_fejerMean_le_of_gt_half`,
  `Papers.«arxiv-1410.7636».DyadicMartingale.exists_sum_hardyENNorm_regular_fejerMean_le_of_gt_half`
  (and `exists_sum_hardyNorm_regular_fejerMean_le_of_gt_half`).
* `Papers.«arxiv-1410.7636».exists_memHardy_iSup_eLpNorm_fejerMean_eq_top`,
  `Papers.«arxiv-1410.7636».exists_memHardy_unbounded_eLpNorm_fejerMean`,
  `Papers.«arxiv-1410.7636».not_exists_hardyENNorm_regular_fejerMean_le_of_le_half`.

## Source correspondence

* `arXiv:1410.7636v1` (`main.tex`):
  - Abstract vs. Section 1 clarification (lines 43–47 and 95–114):
    `not_exists_hardyENNorm_regular_fejerMean_le_of_le_half`.
  - Theorem W1 and weighted strong corollary for $1 / 2 < p < \infty$ (lines 82–93):
    `DyadicMartingale.eLpNorm_fejerMean_le_two_mul_hardyENNorm_of_one_lt`,
    `DyadicMartingale.exists_hardyENNorm_regular_fejerMean_le_of_gt_half`,
    `DyadicMartingale.exists_hardyNorm_regular_fejerMean_le_of_gt_half`,
    `DyadicMartingale.exists_sum_hardyENNorm_regular_fejerMean_le_of_gt_half`,
    `DyadicMartingale.exists_sum_hardyNorm_regular_fejerMean_le_of_gt_half`.
  - Theorem G for $0 < p \le 1 / 2$ (lines 107–111):
    `exists_memHardy_iSup_eLpNorm_fejerMean_eq_top`,
    `exists_memHardy_unbounded_eLpNorm_fejerMean`.
  - Theorem 1(a) and equations `(2)` and `(17)` (lines 96–101, 395–404, 556–573):
    `DyadicMartingale.hardyENNorm_regular_fejerMean_one_le`,
    `DyadicMartingale.exists_sum_hardyENNorm_regular_fejerMean_le`,
    `DyadicMartingale.exists_sum_hardyNorm_regular_fejerMean_le`,
    `exists_sum_hardyNorm_fejerMean_dyadicDirichletAtom`.

## Formalization notes

* In `arXiv:1410.7636v1` (`main.tex`, Abstract lines 43–47), it is stated that Fejér means of
  Walsh–Fourier series are uniformly bounded operators from $H_p$ to $H_p$ for $0 < p \le 1 / 2$.
  Section 1 (`main.tex`, lines 95–114) explicitly clarifies that Theorem W1 is false in the range
  $0 < p \le 1 / 2$ by Goginava's Theorem G
  (`not_exists_hardyENNorm_regular_fejerMean_le_of_le_half`), and that the actual main result
  proved in Theorem 1(a) is the weighted Cesàro–Fejér strong convergence inequality `(2)`
  (`DyadicMartingale.exists_sum_hardyENNorm_regular_fejerMean_le`,
  `DyadicMartingale.exists_sum_hardyNorm_regular_fejerMean_le`).
-/

public section

open Filter Finset Function MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_1410_7636

/-! ### 1. Shared Hardy-Space and Conjugate-Transform Helpers -/

private lemma le_of_rpow_le_rpow {a b : ℝ≥0∞} {p : ℝ} (hp : 0 < p) (h : a ^ p ≤ b ^ p) : a ≤ b := by
  have h1 := ENNReal.rpow_le_rpow h (one_div_nonneg.mpr hp.le)
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one,
    ENNReal.rpow_one] at h1

private lemma eLpNorm_rpow_eq_lintegral {p : ℝ} (hp : 0 < p) {g : CantorGroup → ℝ}
    (hg : Measurable g) :
    eLpNorm g (ENNReal.ofReal p) cantorMeasure ^ p = ∫⁻ x, ‖g x‖ₑ ^ p ∂cantorMeasure := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    hg.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp.ne', ENNReal.rpow_one]

private lemma regular_fejerMean_apply_self (F : DyadicMartingale) (m : ℕ) :
    (DyadicMartingale.regular (F.fejerMean m)) m = F.fejerMean m := by
  ext x; rw [DyadicMartingale.regular_apply]
  exact congrFun (dyadicCondExp_eq_self_of_measurable
    (F.measurable_dyadicMeasurableSpace_fejerMean Nat.lt_two_pow_self.le)) x

private lemma memHardy_regular_fejerMean {p : ℝ} (hp : 0 < p) (F : DyadicMartingale) (m : ℕ) :
    (DyadicMartingale.regular (F.fejerMean m)).MemHardy p := by
  let G := DyadicMartingale.regular (F.fejerMean m)
  have hm : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
  have hstop : G = G.stopped m := by
    ext n x; simp only [G, DyadicMartingale.stopped_apply, DyadicMartingale.regular_apply]
    rcases le_total n m with hnm | hmn
    · rw [min_eq_left hnm]
    · rw [min_eq_right hmn,
        dyadicCondExp_eq_self_of_measurable ((F.measurable_dyadicMeasurableSpace_fejerMean hm).mono
          (dyadicMeasurableSpace_mono hmn) le_rfl),
        dyadicCondExp_eq_self_of_measurable (F.measurable_dyadicMeasurableSpace_fejerMean hm)]
  change G.MemHardy p; rw [hstop]; exact G.memHardy_stopped hp m

private lemma sum_hardyNorm_div_le_of_hardyENNorm {p c D : ℝ} (hp : 0 < p) (hc : 0 < c) (hD : 0 < D)
    {F : DyadicMartingale} (hF : F.MemHardy p) {n : ℕ}
    (h : (∑ m ∈ Finset.Icc 1 n, (DyadicMartingale.regular (F.fejerMean m)).hardyENNorm p ^ p /
        ENNReal.ofReal ((m : ℝ) ^ (2 - 2 * p))) / ENNReal.ofReal D ≤
      ENNReal.ofReal c * F.hardyENNorm p ^ p) :
    (∑ m ∈ Finset.Icc 1 n, (DyadicMartingale.regular (F.fejerMean m)).hardyNorm p ^ p /
        (m : ℝ) ^ (2 - 2 * p)) / D ≤ c * F.hardyNorm p ^ p := by
  have hterm : ∀ m ∈ Finset.Icc 1 n,
      (DyadicMartingale.regular (F.fejerMean m)).hardyENNorm p ^ p /
          ENNReal.ofReal ((m : ℝ) ^ (2 - 2 * p)) =
        ENNReal.ofReal
          ((DyadicMartingale.regular (F.fejerMean m)).hardyNorm p ^ p / (m : ℝ) ^ (2 - 2 * p)) :=
    fun m hm ↦ by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1
      have hnn : 0 ≤ (DyadicMartingale.regular (F.fejerMean m)).hardyNorm p := by
        rw [DyadicMartingale.hardyNorm_def]; positivity
      rw [← (DyadicMartingale.regular (F.fejerMean m)).ofReal_hardyNorm
          (memHardy_regular_fejerMean hp F m), ENNReal.ofReal_rpow_of_nonneg hnn hp.le,
        ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hm_pos _)]
  have hF_nn : 0 ≤ F.hardyNorm p := by rw [DyadicMartingale.hardyNorm_def]; positivity
  rw [Finset.sum_congr rfl hterm,
    ← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ div_nonneg
      (Real.rpow_nonneg (by rw [DyadicMartingale.hardyNorm_def]; positivity) p) (by positivity),
    ← ENNReal.ofReal_div_of_pos hD, ← F.ofReal_hardyNorm hF,
    ENNReal.ofReal_rpow_of_nonneg hF_nn hp.le, ← ENNReal.ofReal_mul hc.le] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

private lemma le_div_ofReal_mul_of_mul_le {C₁ B : ℝ} (hC₁ : 0 < C₁) {X Y : ℝ≥0∞}
    (h : ENNReal.ofReal C₁ * X ≤ ENNReal.ofReal B * Y) : X ≤ ENNReal.ofReal (B / C₁) * Y := by
  have hne0 : ENNReal.ofReal C₁ ≠ 0 := (ENNReal.ofReal_pos.mpr hC₁).ne'
  calc X = (ENNReal.ofReal C₁)⁻¹ * (ENNReal.ofReal C₁ * X) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal C₁)⁻¹ * (ENNReal.ofReal B * Y) := mul_le_mul_of_nonneg_left h zero_le
    _ = ENNReal.ofReal (B / C₁) * Y := by
        rw [← mul_assoc, ← ENNReal.ofReal_inv_of_pos hC₁,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hC₁.le), inv_mul_eq_div]

private lemma measurable_eLpNorm_conjTransform_fejerMean_rpow {p : ℝ} (hp : 0 < p)
    (F : DyadicMartingale) (m : ℕ) :
    Measurable fun t ↦
      eLpNorm ((F.conjTransform t).fejerMean m) (ENNReal.ofReal p) cantorMeasure ^ p := by
  let G := DyadicMartingale.regular (F.fejerMean m)
  have hmeas_unc : Measurable (uncurry fun t x ↦ G.conjTransform t m x) := by
    change Measurable fun q : CantorGroup × CantorGroup ↦ G.conjTransform q.1 m q.2
    simp_rw [DyadicMartingale.conjTransform_apply]
    exact Finset.measurable_sum _ fun n _ ↦
      ((measurable_walshRademacher n).comp measurable_fst).mul
        ((G.measurable_diff n).comp measurable_snd)
  have hrew : (fun t ↦
        eLpNorm ((F.conjTransform t).fejerMean m) (ENNReal.ofReal p) cantorMeasure ^ p) =
      fun t ↦ ∫⁻ x, ‖G.conjTransform t m x‖ₑ ^ p ∂cantorMeasure := funext fun t ↦ by
    rw [← F.conjTransform_regular_fejerMean_apply_of_le t Nat.lt_two_pow_self.le,
      eLpNorm_rpow_eq_lintegral hp ((G.conjTransform t).measurable m)]
  rw [hrew]; exact (hmeas_unc.eNorm.pow_const p).lintegral_prod_right'

/-! ### 2. Strong $H_p(G)$ Cesàro–Fejér Convergence for $0 < p \le 1 / 2$ -/

namespace DyadicMartingale

/-- Level-$1$ Hardy-space contraction $\|\mathrm{regular}(\sigma_1 F)\|_{H_p} \le \|F\|_{H_p}$
for every $p \in \mathbb{R}$ and every dyadic martingale $F$. -/
theorem hardyENNorm_regular_fejerMean_one_le (p : ℝ) (F : DyadicMartingale) :
    (DyadicMartingale.regular (F.fejerMean 1)).hardyENNorm p ≤ F.hardyENNorm p := by
  have hfejer : F.fejerMean 1 = F 0 := funext fun x ↦ by
    rw [DyadicMartingale.fejerMean_def, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one,
      inv_one, one_mul, ← pow_zero 2, F.partialSum_two_pow 0]
  have hreg : ∀ k, (DyadicMartingale.regular (F 0)) k = F 0 := fun k ↦ by
    ext x; rw [DyadicMartingale.regular_apply]; exact congrFun (dyadicCondExp_eq_self_of_measurable
      ((F.measurable_dyadic 0).mono (dyadicMeasurableSpace_mono (Nat.zero_le k)) le_rfl)) x
  rw [DyadicMartingale.hardyENNorm_def, DyadicMartingale.hardyENNorm_def]
  refine eLpNorm_mono_eNorm
    (DyadicMartingale.regular (F.fejerMean 1)).measurable_maximalFun.aestronglyMeasurable
    fun x ↦ ?_
  change (DyadicMartingale.regular (F.fejerMean 1)).maximalFun x ≤ F.maximalFun x
  rw [hfejer, DyadicMartingale.maximalFun_def]; refine iSup_le fun k ↦ ?_; rw [hreg k]
  exact F.le_maximalFun 0 x

/-- Weighted strong Cesàro–Fejér Hardy-space inequality (`ℝ≥0∞` form) for $0 < p \le 1 / 2$:
there exists $c > 0$ depending only on $p$ such that for all dyadic martingales $F$ and $n \ge 2$,
$(\log^{\lfloor 1 / 2 + p \rfloor} n)^{-1} \sum_{m=1}^n
\|\mathrm{regular}(\sigma_m F)\|_{H_p}^p / m^{2 - 2p} \le c \, \|F\|_{H_p}^p$. -/
theorem exists_sum_hardyENNorm_regular_fejerMean_le {p : ℝ} (hp : 0 < p) (hp_half : p ≤ 1 / 2) :
    ∃ c > 0, ∀ (F : DyadicMartingale) (n : ℕ), 2 ≤ n →
      (∑ m ∈ Finset.Icc 1 n, (DyadicMartingale.regular (F.fejerMean m)).hardyENNorm p ^ p /
          ENNReal.ofReal ((m : ℝ) ^ (2 - 2 * p))) /
        ENNReal.ofReal (Real.log (n : ℝ) ^ (⌊(1 / 2 + p : ℝ)⌋₊)) ≤
      ENNReal.ofReal c * F.hardyENNorm p ^ p := by
  obtain ⟨C₁, _, hC₁_pos, _, hequiv⟩ :=
    DyadicMartingale.exists_conjTransform_fejerMean_equiv hp
  obtain ⟨c₀, hc₀_pos, hsum_Lp⟩ := exists_sum_eLpNorm_fejerMean_le_hardyENNorm hp hp_half
  let K : ℝ := dyadicBurkholderUpperConst p / dyadicBurkholderLowerConst p
  have hK_pos : 0 < K := div_pos (dyadicBurkholderUpperConst_pos p)
    (dyadicBurkholderLowerConst_pos p)
  refine ⟨c₀ * K ^ p / C₁, by positivity, fun F n hn ↦ le_div_ofReal_mul_of_mul_le hC₁_pos ?_⟩
  let Ln : ℝ≥0∞ := ENNReal.ofReal (Real.log (n : ℝ) ^ (⌊(1 / 2 + p : ℝ)⌋₊))
  have hterm : ∀ m ∈ Finset.Icc 1 n,
      ENNReal.ofReal C₁ * ((DyadicMartingale.regular (F.fejerMean m)).hardyENNorm p ^ p /
          ENNReal.ofReal ((m : ℝ) ^ (2 - 2 * p))) ≤
        ∫⁻ t, eLpNorm ((F.conjTransform t).fejerMean m) (ENNReal.ofReal p) cantorMeasure ^ p /
          ENNReal.ofReal ((m : ℝ) ^ (2 - 2 * p)) ∂cantorMeasure := fun m _ ↦ by
    have hmul := mul_le_mul_of_nonneg_right (hequiv m F).1
      (zero_le (a := (ENNReal.ofReal ((m : ℝ) ^ (2 - 2 * p)))⁻¹))
    rw [mul_assoc, ← div_eq_mul_inv] at hmul
    exact hmul.trans_eq <| by
      rw [← lintegral_mul_const _ (measurable_eLpNorm_conjTransform_fejerMean_rpow hp F m)]
      exact lintegral_congr fun _ ↦ (div_eq_mul_inv _ _).symm
  have hsum_meas : ∀ m ∈ Finset.Icc 1 n, Measurable fun t ↦
      eLpNorm ((F.conjTransform t).fejerMean m) (ENNReal.ofReal p) cantorMeasure ^ p /
        ENNReal.ofReal ((m : ℝ) ^ (2 - 2 * p)) :=
    fun m _ ↦ (measurable_eLpNorm_conjTransform_fejerMean_rpow hp F m).div_const _
  calc ENNReal.ofReal C₁ *
        ((∑ m ∈ Finset.Icc 1 n, (DyadicMartingale.regular (F.fejerMean m)).hardyENNorm p ^ p /
          ENNReal.ofReal ((m : ℝ) ^ (2 - 2 * p))) / Ln)
      = (∑ m ∈ Finset.Icc 1 n,
          ENNReal.ofReal C₁ * ((DyadicMartingale.regular (F.fejerMean m)).hardyENNorm p ^ p /
            ENNReal.ofReal ((m : ℝ) ^ (2 - 2 * p)))) * Ln⁻¹ := by
          rw [div_eq_mul_inv, ← mul_assoc, Finset.mul_sum]
    _ ≤ (∑ m ∈ Finset.Icc 1 n, ∫⁻ t,
          eLpNorm ((F.conjTransform t).fejerMean m) (ENNReal.ofReal p) cantorMeasure ^ p /
            ENNReal.ofReal ((m : ℝ) ^ (2 - 2 * p)) ∂cantorMeasure) * Ln⁻¹ :=
          mul_le_mul_of_nonneg_right (Finset.sum_le_sum hterm) zero_le
    _ = ∫⁻ t, (∑ m ∈ Finset.Icc 1 n,
          eLpNorm ((F.conjTransform t).fejerMean m) (ENNReal.ofReal p) cantorMeasure ^ p /
            ENNReal.ofReal ((m : ℝ) ^ (2 - 2 * p))) / Ln ∂cantorMeasure := by
          rw [← lintegral_finsetSum _ hsum_meas,
            ← lintegral_mul_const _ (Finset.measurable_sum _ hsum_meas)]
          exact lintegral_congr fun _ ↦ (div_eq_mul_inv _ _).symm
    _ ≤ ∫⁻ t, ENNReal.ofReal c₀ * (F.conjTransform t).hardyENNorm p ^ p ∂cantorMeasure :=
          lintegral_mono fun t ↦ hsum_Lp (F.conjTransform t) n hn
    _ ≤ ∫⁻ _, ENNReal.ofReal (c₀ * K ^ p) * F.hardyENNorm p ^ p ∂cantorMeasure :=
          lintegral_mono fun t ↦ by
            have hconj := ENNReal.rpow_le_rpow (F.hardyENNorm_conjTransform_le hp t) hp.le
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.ofReal_rpow_of_pos hK_pos] at hconj
            exact (mul_le_mul_of_nonneg_left hconj zero_le).trans_eq <| by
              rw [← mul_assoc, ← ENNReal.ofReal_mul hc₀_pos.le]
    _ = ENNReal.ofReal (c₀ * K ^ p) * F.hardyENNorm p ^ p := by
          rw [lintegral_const, measure_univ, mul_one]

/-- Weighted strong Cesàro–Fejér Hardy-space inequality (real `hardyNorm` form) for
$0 < p \le 1 / 2$: there exists $c > 0$ depending only on $p$ such that for all $F \in H_p(G)$
and $n \ge 2$, $(\log^{\lfloor 1 / 2 + p \rfloor} n)^{-1} \sum_{m=1}^n
\|\mathrm{regular}(\sigma_m F)\|_{H_p}^p / m^{2 - 2p} \le c \, \|F\|_{H_p}^p$. -/
theorem exists_sum_hardyNorm_regular_fejerMean_le {p : ℝ} (hp : 0 < p) (hp_half : p ≤ 1 / 2) :
    ∃ c > 0, ∀ (F : DyadicMartingale), F.MemHardy p → ∀ (n : ℕ), 2 ≤ n →
      (∑ m ∈ Finset.Icc 1 n,
          (DyadicMartingale.regular (F.fejerMean m)).hardyNorm p ^ p /
            (m : ℝ) ^ (2 - 2 * p)) /
        Real.log (n : ℝ) ^ (⌊(1 / 2 + p : ℝ)⌋₊) ≤ c * F.hardyNorm p ^ p := by
  obtain ⟨c, hc_pos, hc⟩ := exists_sum_hardyENNorm_regular_fejerMean_le hp hp_half
  have hlog_pos : ∀ n : ℕ, 2 ≤ n → 0 < Real.log (n : ℝ) := fun n hn ↦
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  exact ⟨c, hc_pos, fun F hF n hn ↦ sum_hardyNorm_div_le_of_hardyENNorm hp hc_pos
    (pow_pos (hlog_pos n hn) _) hF (hc F n hn)⟩

end DyadicMartingale

/-- Intended-domain non-vacuity for the strong $H_p(G)$ Cesàro–Fejér inequality ($0 < p \le 1 / 2$):
for every $M \ge 1$ and $n \ge 2$, $G = \mathrm{regular}(a_{p, M})$ belongs to $H_p(G)$, satisfies
$\|G\|_{H_p} = 1$, $G_0 = 0$, and $G_{M + 1}(0) > 1$ ($G_{M + 1}(0) \ne 0$), and obeys the real
strong Cesàro–Fejér inequality. -/
theorem exists_sum_hardyNorm_fejerMean_dyadicDirichletAtom {p : ℝ} (hp : 0 < p)
    (hp_half : p ≤ 1 / 2) :
    ∃ c > 0, ∀ {M n : ℕ}, 1 ≤ M → 2 ≤ n →
      let G := DyadicMartingale.regular (dyadicDirichletAtom p M)
      G.MemHardy p ∧ G.hardyNorm p = 1 ∧ G 0 = 0 ∧ G (M + 1) 0 ≠ 0 ∧ 1 < G (M + 1) 0 ∧
        (∑ m ∈ Finset.Icc 1 n, (DyadicMartingale.regular (G.fejerMean m)).hardyNorm p ^ p /
            (m : ℝ) ^ (2 - 2 * p)) /
          Real.log (n : ℝ) ^ (⌊(1 / 2 + p : ℝ)⌋₊) ≤ c * G.hardyNorm p ^ p := by
  obtain ⟨c, hc_pos, hc⟩ := DyadicMartingale.exists_sum_hardyNorm_regular_fejerMean_le hp hp_half
  refine ⟨c, hc_pos, fun {M n} hM hn ↦ ?_⟩
  let G := DyadicMartingale.regular (dyadicDirichletAtom p M)
  have hG_en : G.hardyENNorm p = 1 := hardyENNorm_regular_dyadicDirichletAtom hp M
  have hG_mem : G.MemHardy p := by
    rw [DyadicMartingale.memHardy_iff, hG_en]; exact ENNReal.one_lt_top
  have hG_norm : G.hardyNorm p = 1 := by
    rw [DyadicMartingale.hardyNorm_def, hG_en, ENNReal.toReal_one]
  have hG0 : G 0 = 0 := by
    ext x; rw [DyadicMartingale.regular_apply, dyadicCondExp_dyadicDirichletAtom,
      ite_eq_right (Nat.not_lt_zero M), Pi.zero_apply]
  have h0_mem : ∀ k, (0 : CantorGroup) ∈ originDyadicCylinder k :=
    fun _ ↦ mem_originDyadicCylinder.mpr fun _ _ ↦ rfl
  have hGM1 : 1 < G (M + 1) 0 := by
    change 1 < (DyadicMartingale.regular (dyadicDirichletAtom p M)) (M + 1) 0
    rw [DyadicMartingale.regular_apply, dyadicCondExp_dyadicDirichletAtom,
      ite_eq_left (Nat.lt_succ_self M), dyadicDirichletAtom_def, walshDirichletKernel_two_pow,
      ite_eq_left (h0_mem (M + 1)), walshDirichletKernel_two_pow, ite_eq_left (h0_mem M),
      show (2 : ℝ) ^ (M + 1) - (2 : ℝ) ^ M = (2 : ℝ) ^ M by rw [pow_succ']; ring,
      ← Real.rpow_natCast 2 M, ← Real.rpow_add two_pos,
      show (M : ℝ) * (1 / p - 1) + (M : ℝ) = (M : ℝ) / p by ring]
    exact Real.one_lt_rpow one_lt_two (div_pos (by exact_mod_cast hM) hp)
  exact ⟨hG_mem, hG_norm, hG0, (zero_lt_one.trans hGM1).ne', hGM1, hc G hG_mem n hn⟩

/-! ### 3. Weisz's Uniform $H_p(G) \to H_p(G)$ Bound and Strong Sum Corollary ($p > 1 / 2$) -/

private lemma sum_Icc_one_div_rpow_le_of_gt_half {p : ℝ} (hp : 1 / 2 < p) {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) ^ (2 - 2 * p)) / (n : ℝ) ^ (2 * p - 1) ≤
      max 1 (1 / (2 * p - 1)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2p1_pos : 0 < 2 * p - 1 := by linarith
  have hden_pos : 0 < (n : ℝ) ^ (2 * p - 1) := Real.rpow_pos_of_pos hn_pos _
  rcases le_or_gt 1 p with hp1 | hp1
  · have hterm : ∀ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) ^ (2 - 2 * p) ≤ (n : ℝ) ^ (2 * p - 2) :=
      fun k hk ↦ by
        obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
        rw [one_div, ← Real.rpow_neg hk_pos.le, show -(2 - 2 * p) = 2 * p - 2 by ring]
        exact Real.rpow_le_rpow hk_pos.le (by exact_mod_cast hkn) (by linarith)
    have hsum_le : ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) ^ (2 - 2 * p) ≤ (n : ℝ) ^ (2 * p - 1) := by
      refine (Finset.sum_le_sum hterm).trans_eq ?_
      rw [Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul]
      nth_rw 1 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]; exact congrArg ((n : ℝ) ^ ·) (by ring)
    exact ((div_le_one hden_pos).mpr hsum_le).trans (le_max_left _ _)
  · let q : ℝ := 2 * p - 1
    have hq_pos : 0 < q := h2p1_pos
    have hq_lt1 : q < 1 := by dsimp only [q]; linarith
    have hterm : ∀ k ∈ Finset.Icc 1 n,
        q * (1 / (k : ℝ) ^ (2 - 2 * p)) ≤ (k : ℝ) ^ q - ((k - 1 : ℕ) : ℝ) ^ q := fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      rw [one_div, ← Real.rpow_neg hk_pos.le, show -(2 - 2 * p) = q - 1 by dsimp only [q]; ring]
      rcases eq_or_lt_of_le hk1 with rfl | hk_gt1
      · simp [Real.zero_rpow hq_pos.ne', hq_lt1.le]
      · let a : ℝ := ((k - 1 : ℕ) : ℝ)
        have ha_pos : 0 < a := by dsimp only [a]; exact_mod_cast (show 0 < k - 1 by omega)
        have hak : a + 1 = (k : ℝ) := by
          dsimp only [a]; rw [← Nat.cast_add_one, Nat.sub_add_cancel hk1]
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ q)
          (fun t : ℝ ↦ q * t ^ (q - 1)) (by linarith : a < a + 1)
          (continuousOn_id.rpow_const fun t ht ↦ Or.inl (lt_of_lt_of_le ha_pos ht.1).ne')
          (fun t ht ↦ Real.hasDerivAt_rpow_const (p := q) (Or.inl (lt_trans ha_pos ht.1).ne'))
        rw [add_sub_cancel_left, div_one, hak] at hslope; rw [← hslope]
        refine mul_le_mul_of_nonneg_left ?_ hq_pos.le
        rw [← hak]; exact Real.rpow_le_rpow_of_nonpos (lt_trans ha_pos hξ.1) hξ.2.le (by linarith)
    have htele : ∀ m : ℕ,
        ∑ k ∈ Finset.Icc 1 m, ((k : ℝ) ^ q - ((k - 1 : ℕ) : ℝ) ^ q) = (m : ℝ) ^ q := fun m ↦ by
      induction m with
      | zero => simp [Real.zero_rpow hq_pos.ne']
      | succ m ih =>
        rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]; ring
    have hsum_q : q * ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) ^ (2 - 2 * p) ≤ (n : ℝ) ^ q := by
      rw [Finset.mul_sum]; exact (Finset.sum_le_sum hterm).trans_eq (htele n)
    have hdiv : (∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) ^ (2 - 2 * p)) / (n : ℝ) ^ q ≤ 1 / q := by
      rw [div_le_div_iff₀ hden_pos hq_pos, mul_comm, one_mul]; exact hsum_q
    exact hdiv.trans (le_max_right _ _)

namespace DyadicMartingale

/-- Uniform $H_p(G) \to L^p(G)$ contraction up to factor $2$ for Walsh–Fejér means when $1 < p$:
$\|\sigma_k F\|_{L^p(G)} \le 2 \, \|F\|_{H_p(G)}$ for all $F$ and $k \in \mathbb{N}$. -/
theorem eLpNorm_fejerMean_le_two_mul_hardyENNorm_of_one_lt {p : ℝ} (hp1 : 1 < p)
    (F : DyadicMartingale) (k : ℕ) :
    eLpNorm (F.fejerMean k) (ENNReal.ofReal p) cantorMeasure ≤ 2 * F.hardyENNorm p := by
  have hp : 0 < p := zero_lt_one.trans hp1
  let q : ℝ := p / (p - 1)
  have hsub_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hq_pos : 0 < q := div_pos hp hsub_pos
  have hpq_inv : p⁻¹ + q⁻¹ = 1 := by
    dsimp only [q]; rw [← one_div, ← one_div]; field_simp [hp.ne', hsub_pos.ne']; ring
  have hpq_div : 1 / p + 1 / q = 1 := by simpa only [one_div] using hpq_inv
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp1, hpq_inv⟩
  have hker_int : ∫⁻ y, ‖walshFejerKernel k y‖ₑ ∂cantorMeasure ≤ 2 := by
    rw [show (∫⁻ y, ‖walshFejerKernel k y‖ₑ ∂cantorMeasure) =
        ENNReal.ofReal (∫ y, |walshFejerKernel k y| ∂cantorMeasure) by
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_walshFejerKernel k).abs
        (Eventually.of_forall fun _ ↦ abs_nonneg _)]
      exact lintegral_congr fun _ ↦ Real.eNorm_eq_ofReal_abs _,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (integral_abs_walshFejerKernel_le_two k)
  have hpt : ∀ x, ‖F.fejerMean k x‖ₑ ^ p ≤
      (∫⁻ y, ‖F k (x + y)‖ₑ ^ p * ‖walshFejerKernel k y‖ₑ ∂cantorMeasure) *
        (2 : ℝ≥0∞) ^ (p / q) := fun x ↦ by
    have hconv : F.fejerMean k x = ∫ y, F k (x + y) * walshFejerKernel k y ∂cantorMeasure := by
      rw [congrFun (F.fejerMean_eq_walshFejerMean_of_le Nat.lt_two_pow_self.le) x,
        walshFejerMean_eq_integral_add_fejer k (F.integrable k) x]
    have hen : ‖F.fejerMean k x‖ₑ ≤ ∫⁻ y, (‖F k (x + y)‖ₑ * ‖walshFejerKernel k y‖ₑ ^ (1 / p)) *
        ‖walshFejerKernel k y‖ₑ ^ (1 / q) ∂cantorMeasure := by
      rw [hconv]
      refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun y ↦ ?_)
      rw [eNorm_mul, mul_assoc]; congr 1
      rcases eq_or_ne ‖walshFejerKernel k y‖ₑ 0 with hz | hnz
      · rw [hz, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp), zero_mul]
      · have hnt : ‖walshFejerKernel k y‖ₑ ≠ ⊤ := by
          rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_ne_top
        rw [← ENNReal.rpow_add _ _ hnz hnt, hpq_div, ENNReal.rpow_one]
    have hhold := hen.trans (ENNReal.lintegral_mul_le_Lp_mul_Lq cantorMeasure hpq
      (((F.measurable k).comp (measurable_const_add x)).eNorm.mul
        ((measurable_walshFejerKernel k).eNorm.pow_const (1 / p))).aemeasurable
      ((measurable_walshFejerKernel k).eNorm.pow_const (1 / q)).aemeasurable)
    have hrpow := ENNReal.rpow_le_rpow hhold hp.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
      ENNReal.rpow_one, ← ENNReal.rpow_mul, one_div_mul_eq_div] at hrpow
    refine hrpow.trans ?_
    have hu_eq : (∫⁻ y, (‖F k (x + y)‖ₑ * ‖walshFejerKernel k y‖ₑ ^ (1 / p)) ^ p ∂cantorMeasure) =
        ∫⁻ y, ‖F k (x + y)‖ₑ ^ p * ‖walshFejerKernel k y‖ₑ ∂cantorMeasure :=
      lintegral_congr fun _ ↦ by rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp.ne', ENNReal.rpow_one]
    have hv_eq : (∫⁻ y, (‖walshFejerKernel k y‖ₑ ^ (1 / q)) ^ q ∂cantorMeasure) =
        ∫⁻ y, ‖walshFejerKernel k y‖ₑ ∂cantorMeasure :=
      lintegral_congr fun _ ↦ by rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne',
        ENNReal.rpow_one]
    rw [hu_eq, hv_eq]
    exact mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hker_int (div_pos hp hq_pos).le) zero_le
  refine le_of_rpow_le_rpow hp ?_
  rw [eLpNorm_rpow_eq_lintegral hp (F.measurable_fejerMean k)]
  have hmeas_prod : Measurable (uncurry fun x y ↦ ‖F k (x + y)‖ₑ ^ p * ‖walshFejerKernel k y‖ₑ) :=
    (((F.measurable k).comp measurable_add).eNorm.pow_const p).mul
      ((measurable_walshFejerKernel k).comp measurable_snd).eNorm
  have hswap : (∫⁻ x, ∫⁻ y, ‖F k (x + y)‖ₑ ^ p * ‖walshFejerKernel k y‖ₑ
      ∂cantorMeasure ∂cantorMeasure) = eLpNorm (F k) (ENNReal.ofReal p) cantorMeasure ^ p *
        ∫⁻ y, ‖walshFejerKernel k y‖ₑ ∂cantorMeasure := by
    rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
    have hinner : ∀ y, (∫⁻ x, ‖F k (x + y)‖ₑ ^ p * ‖walshFejerKernel k y‖ₑ ∂cantorMeasure) =
        eLpNorm (F k) (ENNReal.ofReal p) cantorMeasure ^ p * ‖walshFejerKernel k y‖ₑ := fun y ↦ by
      have hm_xy : Measurable (fun x ↦ ‖F k (x + y)‖ₑ ^ p) :=
        ((F.measurable k).comp (measurable_add_const y)).eNorm.pow_const p
      rw [lintegral_mul_const _ hm_xy, lintegral_add_right_cantorMeasure y (fun x ↦ ‖F k x‖ₑ ^ p),
        ← eLpNorm_rpow_eq_lintegral hp (F.measurable k)]
    simp_rw [hinner]; exact lintegral_const_mul _ (measurable_walshFejerKernel k).eNorm
  have h2_pow : (2 : ℝ≥0∞) * (2 : ℝ≥0∞) ^ (p / q) = (2 : ℝ≥0∞) ^ p := by
    nth_rw 1 [← ENNReal.rpow_one (2 : ℝ≥0∞)]
    rw [← ENNReal.rpow_add 1 (p / q) two_ne_zero ENNReal.ofNat_ne_top,
      show 1 + p / q = p * (1 / p + 1 / q) by field_simp [hp.ne', hq_pos.ne'], hpq_div, mul_one]
  have hm_int : Measurable
      (fun x ↦ ∫⁻ y, ‖F k (x + y)‖ₑ ^ p * ‖walshFejerKernel k y‖ₑ ∂cantorMeasure) :=
    hmeas_prod.lintegral_prod_right'
  calc ∫⁻ x, ‖F.fejerMean k x‖ₑ ^ p ∂cantorMeasure
      ≤ ∫⁻ x, (∫⁻ y, ‖F k (x + y)‖ₑ ^ p * ‖walshFejerKernel k y‖ₑ ∂cantorMeasure) *
          (2 : ℝ≥0∞) ^ (p / q) ∂cantorMeasure := lintegral_mono hpt
    _ = (eLpNorm (F k) (ENNReal.ofReal p) cantorMeasure ^ p *
          ∫⁻ y, ‖walshFejerKernel k y‖ₑ ∂cantorMeasure) * (2 : ℝ≥0∞) ^ (p / q) := by
        rw [lintegral_mul_const _ hm_int, hswap]
    _ ≤ (F.hardyENNorm p ^ p * 2) * (2 : ℝ≥0∞) ^ (p / q) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (ENNReal.rpow_le_rpow (F.eLpNorm_level_le_hardyENNorm p k) hp.le)
            hker_int zero_le zero_le) zero_le
    _ = (2 * F.hardyENNorm p) ^ p := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, mul_assoc, h2_pow, mul_comm]

private lemma exists_eLpNorm_fejerMean_le_hardyENNorm_of_gt_half {p : ℝ} (hp : 1 / 2 < p) :
    ∃ c > 0, ∀ (F : DyadicMartingale) (k : ℕ),
      eLpNorm (F.fejerMean k) (ENNReal.ofReal p) cantorMeasure ≤
        ENNReal.ofReal c * F.hardyENNorm p := by
  rcases le_or_gt p 1 with hp1 | hp1
  · exact exists_eLpNorm_fejerMean_le_hardyENNorm_of_gt_half_le_one hp hp1
  · refine ⟨2, zero_lt_two, fun F k ↦ ?_⟩
    rw [ENNReal.ofReal_ofNat]; exact eLpNorm_fejerMean_le_two_mul_hardyENNorm_of_one_lt hp1 F k

/-- Weisz's uniform $H_p(G) \to H_p(G)$ boundedness of Walsh–Fejér means (`ℝ≥0∞` form) for
$1 / 2 < p < \infty$: there exists $c > 0$ depending only on $p$ such that
$\|\mathrm{regular}(\sigma_k F)\|_{H_p} \le c \, \|F\|_{H_p}$ for all $F$ and $k \in \mathbb{N}$. -/
theorem exists_hardyENNorm_regular_fejerMean_le_of_gt_half {p : ℝ} (hp : 1 / 2 < p) :
    ∃ c > 0, ∀ (F : DyadicMartingale) (k : ℕ),
      (DyadicMartingale.regular (F.fejerMean k)).hardyENNorm p ≤
        ENNReal.ofReal c * F.hardyENNorm p := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C₁, _, hC₁_pos, _, hequiv⟩ :=
    DyadicMartingale.exists_conjTransform_fejerMean_equiv hp0
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := exists_eLpNorm_fejerMean_le_hardyENNorm_of_gt_half hp
  let K : ℝ := dyadicBurkholderUpperConst p / dyadicBurkholderLowerConst p
  have hK_pos : 0 < K := div_pos (dyadicBurkholderUpperConst_pos p)
    (dyadicBurkholderLowerConst_pos p)
  let c : ℝ := c₀ * K / C₁ ^ (1 / p)
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, fun F k ↦ le_of_rpow_le_rpow hp0 ?_⟩
  have hint : ENNReal.ofReal C₁ * (DyadicMartingale.regular (F.fejerMean k)).hardyENNorm p ^ p ≤
      ENNReal.ofReal ((c₀ * K) ^ p) * F.hardyENNorm p ^ p := by
    refine (hequiv k F).1.trans ((lintegral_mono
      (g := fun _ ↦ ENNReal.ofReal ((c₀ * K) ^ p) * F.hardyENNorm p ^ p) fun t ↦ ?_).trans_eq ?_)
    · have h1 := ENNReal.rpow_le_rpow (hc₀ (F.conjTransform t) k) hp0.le
      have h2 := ENNReal.rpow_le_rpow (F.hardyENNorm_conjTransform_le hp0 t) hp0.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.ofReal_rpow_of_pos hc₀_pos] at h1
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.ofReal_rpow_of_pos hK_pos] at h2
      refine h1.trans ((mul_le_mul_of_nonneg_left h2 zero_le).trans_eq ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hc₀_pos.le p),
        ← Real.mul_rpow hc₀_pos.le hK_pos.le]
    · rw [lintegral_const, measure_univ, mul_one]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.ofReal_rpow_of_pos hc_pos]
  refine (le_div_ofReal_mul_of_mul_le hC₁_pos hint).trans_eq ?_
  congr 2; dsimp only [c]
  rw [Real.div_rpow (mul_nonneg hc₀_pos.le hK_pos.le) (Real.rpow_nonneg hC₁_pos.le _),
    ← Real.rpow_mul hC₁_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]

/-- Weisz's uniform $H_p(G) \to H_p(G)$ boundedness of Walsh–Fejér means (real `hardyNorm` form)
for $1 / 2 < p < \infty$: there exists $c > 0$ depending only on $p$ such that
$\|\mathrm{regular}(\sigma_k F)\|_{H_p} \le c \, \|F\|_{H_p}$ for all $F \in H_p(G)$ and
$k \in \mathbb{N}$. -/
theorem exists_hardyNorm_regular_fejerMean_le_of_gt_half {p : ℝ} (hp : 1 / 2 < p) :
    ∃ c > 0, ∀ (F : DyadicMartingale), F.MemHardy p → ∀ (k : ℕ),
      (DyadicMartingale.regular (F.fejerMean k)).hardyNorm p ≤ c * F.hardyNorm p := by
  have hp0 : 0 < p := by linarith
  obtain ⟨c, hc_pos, hc⟩ := exists_hardyENNorm_regular_fejerMean_le_of_gt_half hp
  refine ⟨c, hc_pos, fun F hF k ↦ ?_⟩
  have hbound := hc F k
  have hF_nn : 0 ≤ F.hardyNorm p := by rw [DyadicMartingale.hardyNorm_def]; positivity
  rw [← (DyadicMartingale.regular (F.fejerMean k)).ofReal_hardyNorm
      (memHardy_regular_fejerMean hp0 F k),
    ← F.ofReal_hardyNorm hF, ← ENNReal.ofReal_mul hc_pos.le] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc_pos.le hF_nn)).mp hbound

/-- Weighted strong Cesàro–Fejér Hardy-space bound (`ℝ≥0∞` form) for $1 / 2 < p < \infty$:
there exists $c > 0$ depending only on $p$ such that for all dyadic martingales $F$ and $n \ge 1$,
$n^{1 - 2p} \sum_{k=1}^n \|\mathrm{regular}(\sigma_k F)\|_{H_p}^p / k^{2 - 2p} \le
c \, \|F\|_{H_p}^p$. -/
theorem exists_sum_hardyENNorm_regular_fejerMean_le_of_gt_half {p : ℝ} (hp : 1 / 2 < p) :
    ∃ c > 0, ∀ (F : DyadicMartingale) (n : ℕ), 1 ≤ n →
      (∑ k ∈ Finset.Icc 1 n, (DyadicMartingale.regular (F.fejerMean k)).hardyENNorm p ^ p /
          ENNReal.ofReal ((k : ℝ) ^ (2 - 2 * p))) /
        ENNReal.ofReal ((n : ℝ) ^ (2 * p - 1)) ≤ ENNReal.ofReal c * F.hardyENNorm p ^ p := by
  have hp0 : 0 < p := by linarith
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := exists_hardyENNorm_regular_fejerMean_le_of_gt_half hp
  let M_p : ℝ := max 1 (1 / (2 * p - 1))
  have hM_pos : 0 < M_p := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨c₀ ^ p * M_p, by positivity, fun F n hn ↦ ?_⟩
  have hn_rpow_pos : 0 < (n : ℝ) ^ (2 * p - 1) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      (DyadicMartingale.regular (F.fejerMean k)).hardyENNorm p ^ p /
          ENNReal.ofReal ((k : ℝ) ^ (2 - 2 * p)) ≤
        (ENNReal.ofReal (c₀ ^ p) * F.hardyENNorm p ^ p) *
          ENNReal.ofReal (1 / (k : ℝ) ^ (2 - 2 * p)) := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
    have hkp := ENNReal.rpow_le_rpow (hc₀ F k) hp0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.ofReal_rpow_of_pos hc₀_pos] at hkp
    rw [div_eq_mul_inv, one_div, ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hk_pos _)]
    exact mul_le_mul_of_nonneg_right hkp zero_le
  calc (∑ k ∈ Finset.Icc 1 n, (DyadicMartingale.regular (F.fejerMean k)).hardyENNorm p ^ p /
          ENNReal.ofReal ((k : ℝ) ^ (2 - 2 * p))) / ENNReal.ofReal ((n : ℝ) ^ (2 * p - 1))
      ≤ ((ENNReal.ofReal (c₀ ^ p) * F.hardyENNorm p ^ p) *
          ∑ k ∈ Finset.Icc 1 n, ENNReal.ofReal (1 / (k : ℝ) ^ (2 - 2 * p))) /
          ENNReal.ofReal ((n : ℝ) ^ (2 * p - 1)) := by
        rw [Finset.mul_sum]; exact ENNReal.div_le_div_right (Finset.sum_le_sum hterm) _
    _ = (ENNReal.ofReal (c₀ ^ p) * ENNReal.ofReal
          ((∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) ^ (2 - 2 * p)) / (n : ℝ) ^ (2 * p - 1))) *
          F.hardyENNorm p ^ p := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),
          ENNReal.ofReal_div_of_pos hn_rpow_pos]; simp only [div_eq_mul_inv]; ring
    _ ≤ (ENNReal.ofReal (c₀ ^ p) * ENNReal.ofReal M_p) * F.hardyENNorm p ^ p :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (ENNReal.ofReal_le_ofReal (sum_Icc_one_div_rpow_le_of_gt_half hp hn)) zero_le) zero_le
    _ = ENNReal.ofReal (c₀ ^ p * M_p) * F.hardyENNorm p ^ p := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hc₀_pos.le p)]

/-- Weighted strong Cesàro–Fejér Hardy-space bound (real `hardyNorm` form) for $1 / 2 < p < \infty$:
there exists $c > 0$ depending only on $p$ such that for all $F \in H_p(G)$ and $n \ge 1$,
$n^{1 - 2p} \sum_{k=1}^n \|\mathrm{regular}(\sigma_k F)\|_{H_p}^p / k^{2 - 2p} \le
c \, \|F\|_{H_p}^p$. -/
theorem exists_sum_hardyNorm_regular_fejerMean_le_of_gt_half {p : ℝ} (hp : 1 / 2 < p) :
    ∃ c > 0, ∀ (F : DyadicMartingale), F.MemHardy p → ∀ (n : ℕ), 1 ≤ n →
      (∑ k ∈ Finset.Icc 1 n,
          (DyadicMartingale.regular (F.fejerMean k)).hardyNorm p ^ p /
            (k : ℝ) ^ (2 - 2 * p)) /
        (n : ℝ) ^ (2 * p - 1) ≤ c * F.hardyNorm p ^ p := by
  obtain ⟨c, hc_pos, hc⟩ := exists_sum_hardyENNorm_regular_fejerMean_le_of_gt_half hp
  exact ⟨c, hc_pos, fun F hF n hn ↦ sum_hardyNorm_div_le_of_hardyENNorm (by linarith) hc_pos
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _) hF (hc F n hn)⟩

end DyadicMartingale

/-! ### 4. Goginava's Divergence ($0 < p \le 1 / 2$) and Refutation of Uniform $H_p \to H_p$
Bounds -/

/-- Goginava's $L^p$-unboundedness of Walsh–Fejér means on $H_p(G)$ across $0 < p \le 1 / 2$
(`ℝ≥0∞` supremum form): there exists $F \in H_p(G)$ with
$\sup_{n \in \mathbb{N}} \|\sigma_n F\|_{L^p(G, \mu)} = \infty$. -/
theorem exists_memHardy_iSup_eLpNorm_fejerMean_eq_top {p : ℝ} (hp0 : 0 < p)
    (hp_half : p ≤ 1 / 2) :
    ∃ F : DyadicMartingale, F.MemHardy p ∧
      (⨆ n : ℕ, eLpNorm (F.fejerMean n) (ENNReal.ofReal p) cantorMeasure) = ⊤ := by
  rcases lt_or_eq_of_le hp_half with hlt | rfl
  · exact exists_memHardy_iSup_eLpNorm_fejerMean_eq_top_of_lt_half hp0 hlt
  · exact exists_memHardy_half_iSup_eLpNorm_fejerMean_eq_top

/-- Goginava's $L^p$-unboundedness of Walsh–Fejér means on $H_p(G)$ across $0 < p \le 1 / 2$
(real unboundedness form): there exists $F \in H_p(G)$ such that for every $M \in \mathbb{R}$, some
index $n \ge 1$ satisfies $M \le \|\sigma_n F\|_{L^p(G, \mu)}$. -/
theorem exists_memHardy_unbounded_eLpNorm_fejerMean {p : ℝ} (hp0 : 0 < p)
    (hp_half : p ≤ 1 / 2) :
    ∃ F : DyadicMartingale, F.MemHardy p ∧
      ∀ M : ℝ, ∃ n ≥ 1, M ≤ (eLpNorm (F.fejerMean n) (ENNReal.ofReal p) cantorMeasure).toReal := by
  rcases lt_or_eq_of_le hp_half with hlt | rfl
  · exact exists_memHardy_unbounded_eLpNorm_fejerMean_of_lt_half hp0 hlt
  · exact exists_memHardy_half_forall_le_eLpNorm_fejerMean

/-- Refutation of uniform $H_p(G) \to H_p(G)$ boundedness of Walsh–Fejér means for
$0 < p \le 1 / 2$: there is no constant $c \ge 0$ such that
$\|\mathrm{regular}(\sigma_n F)\|_{H_p} \le c \, \|F\|_{H_p}$ holds for all $F \in H_p(G)$ and all
$n \in \mathbb{N}$. -/
theorem not_exists_hardyENNorm_regular_fejerMean_le_of_le_half {p : ℝ} (hp0 : 0 < p)
    (hp_half : p ≤ 1 / 2) :
    ¬ ∃ c : ℝ, 0 ≤ c ∧ ∀ (F : DyadicMartingale) (n : ℕ), F.MemHardy p →
      (DyadicMartingale.regular (F.fejerMean n)).hardyENNorm p ≤
        ENNReal.ofReal c * F.hardyENNorm p := by
  rintro ⟨c, -, hc⟩
  obtain ⟨F, hF, hsup⟩ := exists_memHardy_iSup_eLpNorm_fejerMean_eq_top hp0 hp_half
  have hle : (⨆ n : ℕ, eLpNorm (F.fejerMean n) (ENNReal.ofReal p) cantorMeasure) ≤
      ENNReal.ofReal c * F.hardyENNorm p :=
    iSup_le fun n ↦ by
      rw [← regular_fejerMean_apply_self F n]
      exact ((DyadicMartingale.regular (F.fejerMean n)).eLpNorm_level_le_hardyENNorm p n).trans
        (hc F n hF)
  rw [hsup] at hle
  have hlt : ENNReal.ofReal c * F.hardyENNorm p < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((DyadicMartingale.memHardy_iff p F).mp hF)
  exact not_top_lt (hle.trans_lt hlt)

end Papers.arxiv_1410_7636
