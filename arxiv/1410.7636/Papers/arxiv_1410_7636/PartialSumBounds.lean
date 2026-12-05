module

public import PaperLib.Analysis.WalshSeries.AtomicCriterion

import Mathlib.Analysis.PSeries

/-!
# Strong Weighted Bounds for Walsh–Fourier Partial Sums on Dyadic Hardy Spaces $H_p(G)$

Atomic commutation, $p$-subadditivity, and Simon's strong convergence bounds for Walsh–Fourier
partial sums of dyadic martingales in $H_p(G)$ ($0 < p \le 1$) over the Cantor dyadic group
$G = (\mathbb{Z}/2\mathbb{Z})^{\mathbb{N}}$ for `arXiv:1410.7636v1`:

1. **Atomic partial-sum commutation and $p$-subadditivity**: termwise `HasSum` commutation
   `Papers.«arxiv-1410.7636».DyadicMartingale.hasSum_partialSum_of_atomic` and Lebesgue-integral
   $p$-subadditivity
   `Papers.«arxiv-1410.7636».DyadicMartingale.lintegral_partialSum_rpow_le_of_atomic`.
2. **Simon's $H_p(G)$ strong partial-sum inequality ($0 < p \le 1$)**: uniform weighted partial-sum
   estimates on simple dyadic $p$-atoms via Bessel's inequality, Hölder's inequality on $I_M$, and
   off-support factorization of shifted Walsh–Dirichlet kernels across $(I_M)^c = \bigsqcup_{j < M}
   I_{j+1}(e_j)$, yielding $(\log^{\lfloor p \rfloor} n)^{-1} \sum_{k=1}^n \|S_k F\|_{L^p}^p /
   k^{2-p} \le c_p \|F\|_{H_p}^p$ ($n \ge 2$) in `eLpNorm` and Bochner-integral forms, plus the
   $n = 1$ bound `eLpNorm_partialSum_one_le_hardyENNorm`.
3. **Simon's $H_1(G)$ strong partial-sum inequality**: $p = 1$ specialization
   $(\log n)^{-1} \sum_{k=1}^n \|S_k F\|_{L^1} / k \le c \|F\|_{H_1}$ ($n \ge 2$).

## Main declarations

* `Papers.«arxiv-1410.7636».DyadicMartingale.hasSum_partialSum_of_atomic`,
  `Papers.«arxiv-1410.7636».DyadicMartingale.lintegral_partialSum_rpow_le_of_atomic`.
* `Papers.«arxiv-1410.7636».DyadicMartingale.eLpNorm_partialSum_one_le_hardyENNorm`,
  `Papers.«arxiv-1410.7636».DyadicMartingale.exists_sum_eLpNorm_partialSum_le_hardyENNorm`,
  `Papers.«arxiv-1410.7636».DyadicMartingale.exists_sum_integral_abs_partialSum_le_hardyNorm`.
* `Papers.«arxiv-1410.7636».DyadicMartingale.exists_sum_eLpNorm_partialSum_one_le_hardyENNorm`,
  `Papers.«arxiv-1410.7636».DyadicMartingale.exists_sum_integral_abs_partialSum_one_le_hardyNorm`.

## Source correspondence

* `arXiv:1410.7636v1` (`main.tex`):
  - Lines 61–66 (Simon's $H_1(G)$ strong partial-sum estimate):
    `exists_sum_eLpNorm_partialSum_one_le_hardyENNorm`,
    `exists_sum_integral_abs_partialSum_one_le_hardyNorm`,
    `eLpNorm_partialSum_one_le_hardyENNorm`.
  - Lines 69–77 (equation `(1)`, Simon's $H_p(G)$ strong partial-sum estimate for $0 < p \le 1$):
    `hasSum_partialSum_of_atomic`, `lintegral_partialSum_rpow_le_of_atomic`,
    `exists_sum_eLpNorm_partialSum_le_hardyENNorm`,
    `exists_sum_integral_abs_partialSum_le_hardyNorm`.
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_1410_7636

namespace DyadicMartingale

/-! ### 1. Atomic Partial-Sum Commutation and $p$-Subadditivity -/

private lemma finset_sum_rpow_le_sum_rpow_aux {ι : Type*} (s : Finset ι) (u : ι → ℝ≥0∞) {p : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) : (∑ i ∈ s, u i) ^ p ≤ ∑ i ∈ s, u i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hp]
  | insert i t hit ih =>
    rw [Finset.sum_insert hit, Finset.sum_insert hit]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1).trans (add_le_add_right ih _)

private lemma ennreal_tsum_rpow_le_aux {ι : Type*} (u : ι → ℝ≥0∞) {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) : (∑' i, u i) ^ p ≤ ∑' i, u i ^ p := by
  rw [tsum_eq_iSup_sum, ENNReal.iSup_rpow_of_pos hp]
  exact iSup_le fun s ↦ (finset_sum_rpow_le_sum_rpow_aux s u hp hp1).trans (sum_le_tsum s)

private lemma abs_walshDirichletKernel_le (k : ℕ) (x : CantorGroup) :
    |walshDirichletKernel k x| ≤ k := by
  rw [walshDirichletKernel_def]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_walshPaley])

private lemma abs_walshPartialSum_le_of_atom {p : ℝ} (hp : 0 < p) {f : CantorGroup → ℝ}
    (hf : IsSimpleDyadicAtom p f) (k : ℕ) (x : CantorGroup) :
    |walshPartialSum k f x| ≤ (k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / p) := by
  have hps : walshPartialSum k f x = walshPartialSum k (walshPartialSum (2 ^ k) f) x := by
    rw [walshPartialSum_walshPartialSum, min_eq_left Nat.lt_two_pow_self.le]
  rw [hps, walshPartialSum_eq_integral_add_dirichlet k (integrable_walshPartialSum (2 ^ k) f) x]
  have hint_prod : Integrable
      (fun y ↦ walshPartialSum (2 ^ k) f (x + y) * walshDirichletKernel k y) cantorMeasure :=
    Integrable.mono'
      ((integrable_walshDirichletKernel k).abs.const_mul ((2 : ℝ) ^ ((k : ℝ) / p)))
      (((measurable_walshPartialSum (2 ^ k) f).comp (measurable_const_add x)).mul
        (measurable_walshDirichletKernel k)).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hf.abs_walshPartialSum_two_pow_le hp k _) (abs_nonneg _))
  refine abs_integral_le_integral_abs.trans ((integral_mono hint_prod.abs
    (integrable_const ((2 : ℝ) ^ ((k : ℝ) / p) * (k : ℝ))) fun y ↦ ?_).trans_eq
      (by simp [mul_comm]))
  rw [abs_mul]
  exact mul_le_mul (hf.abs_walshPartialSum_two_pow_le hp k _)
    (abs_walshDirichletKernel_le k y) (abs_nonneg _) (by positivity)

/-- Termwise `HasSum` commutation for Walsh–Fourier partial sums of an atomic decomposition: if
$F_n(x) = \sum_{i=0}^\infty \mu_i (S_{2^n} a_i)(x)$ ($0 < p \le 1$), then for every $k \in
\mathbb{N}$ and $x \in G$, $S_k F(x) = \sum_{i=0}^\infty \mu_i (S_k a_i)(x)$. -/
theorem hasSum_partialSum_of_atomic {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    {a : ℕ → CantorGroup → ℝ} (ha : ∀ i, IsSimpleDyadicAtom p (a i)) {μ_seq : ℕ → ℝ}
    (hμ : Summable (fun i ↦ |μ_seq i| ^ p)) {F : DyadicMartingale}
    (hF : ∀ n x, HasSum (fun i ↦ μ_seq i * walshPartialSum (2 ^ n) (a i) x) (F n x))
    (k : ℕ) (x : CantorGroup) :
    HasSum (fun i ↦ μ_seq i * walshPartialSum k (a i) x) (F.partialSum k x) := by
  have hk_le : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
  have hbound : ∀ i y,
      |μ_seq i * walshPartialSum (2 ^ k) (a i) y * walshDirichletKernel k (x + y)| ≤
        (|μ_seq i| * (2 : ℝ) ^ ((k : ℝ) / p)) * |walshDirichletKernel k (x + y)| := fun i y ↦ by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((ha i).abs_walshPartialSum_two_pow_le hp k y) (abs_nonneg _)) (abs_nonneg _)
  have hint_ker : Integrable (fun y ↦ |walshDirichletKernel k (x + y)|) cantorMeasure :=
    (measurePreserving_add_left_cantorMeasure x).integrable_comp_of_integrable
      (integrable_walshDirichletKernel k).abs
  have hint_term : ∀ i, Integrable
      (fun y ↦ μ_seq i * walshPartialSum (2 ^ k) (a i) y * walshDirichletKernel k (x + y))
      cantorMeasure := fun i ↦
    Integrable.mono' (hint_ker.const_mul (|μ_seq i| * (2 : ℝ) ^ ((k : ℝ) / p)))
      (((measurable_walshPartialSum (2 ^ k) (a i)).const_mul _).mul
        ((measurable_walshDirichletKernel k).comp (measurable_const_add x))).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hbound i y)
  have hnorm_summable : Summable (fun i ↦ ∫ y,
      ‖μ_seq i * walshPartialSum (2 ^ k) (a i) y * walshDirichletKernel k (x + y)‖
        ∂cantorMeasure) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun i ↦ (integral_mono (hint_term i).norm (hint_ker.const_mul _) fun y ↦ by
        simpa [Real.norm_eq_abs] using hbound i y).trans_eq (integral_const_mul _ _))
      (((summable_abs_of_summable_rpow hp hp1 hμ).mul_right ((2 : ℝ) ^ ((k : ℝ) / p))).mul_right _)
  have hpart_F : F.partialSum k x =
      ∫ y, (∑' i, μ_seq i * walshPartialSum (2 ^ k) (a i) y * walshDirichletKernel k (x + y))
        ∂cantorMeasure := by
    rw [F.partialSum_eq_walshPartialSum_of_le hk_le,
      walshPartialSum_eq_integral_dirichlet k (F.integrable k) x]
    exact integral_congr_ae (Eventually.of_forall fun y ↦
      ((hF k y).mul_right (walshDirichletKernel k (x + y))).tsum_eq.symm)
  have hpart_ai : ∀ i, μ_seq i * walshPartialSum k (a i) x =
      ∫ y, μ_seq i * walshPartialSum (2 ^ k) (a i) y * walshDirichletKernel k (x + y)
        ∂cantorMeasure := fun i ↦ by
    have hps : walshPartialSum k (a i) x =
        walshPartialSum k (walshPartialSum (2 ^ k) (a i)) x := by
      rw [walshPartialSum_walshPartialSum, min_eq_left hk_le]
    rw [hps, walshPartialSum_eq_integral_dirichlet k (integrable_walshPartialSum (2 ^ k) (a i)) x,
      ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  simpa only [← hpart_F, ← hpart_ai] using
    hasSum_integral_of_summable_integral_norm hint_term hnorm_summable

/-- Lebesgue-integral $p$-subadditivity of Walsh–Fourier partial sums along an atomic
decomposition ($0 < p \le 1$):
$\int_G |S_k F|^p \, d\mu \le \sum_{i=0}^\infty |\mu_i|^p \int_G |S_k a_i|^p \, d\mu$. -/
theorem lintegral_partialSum_rpow_le_of_atomic {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    {a : ℕ → CantorGroup → ℝ} (ha : ∀ i, IsSimpleDyadicAtom p (a i)) {μ_seq : ℕ → ℝ}
    (hμ : Summable (fun i ↦ |μ_seq i| ^ p)) {F : DyadicMartingale}
    (hF : ∀ n x, HasSum (fun i ↦ μ_seq i * walshPartialSum (2 ^ n) (a i) x) (F n x))
    (k : ℕ) :
    ∫⁻ x, ‖F.partialSum k x‖ₑ ^ p ∂cantorMeasure ≤
      ∑' i, ENNReal.ofReal (|μ_seq i| ^ p) *
        ∫⁻ x, ‖walshPartialSum k (a i) x‖ₑ ^ p ∂cantorMeasure := by
  have hpt : ∀ x, ‖F.partialSum k x‖ₑ ^ p ≤
      ∑' i, ENNReal.ofReal (|μ_seq i| ^ p) * ‖walshPartialSum k (a i) x‖ₑ ^ p := fun x ↦ by
    have hsum := hasSum_partialSum_of_atomic hp hp1 ha hμ hF k x
    have habs_sum : Summable (fun i ↦ |μ_seq i * walshPartialSum k (a i) x|) :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
        (fun i ↦ by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_walshPartialSum_le_of_atom hp (ha i) k x)
            (abs_nonneg _))
        ((summable_abs_of_summable_rpow hp hp1 hμ).mul_right ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / p)))
    have habs : |F.partialSum k x| ≤ ∑' i, |μ_seq i * walshPartialSum k (a i) x| := by
      change ‖F.partialSum k x‖ ≤ ∑' i, ‖μ_seq i * walshPartialSum k (a i) x‖
      rw [← hsum.tsum_eq]; exact norm_tsum_le_tsum_norm habs_sum
    have hle_eNorm : ‖F.partialSum k x‖ₑ ≤
        ∑' i, ‖μ_seq i‖ₑ * ‖walshPartialSum k (a i) x‖ₑ := by
      rw [Real.eNorm_eq_ofReal_abs]
      refine (ENNReal.ofReal_le_ofReal habs).trans_eq ?_
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) habs_sum]
      exact tsum_congr fun i ↦ by rw [← Real.eNorm_eq_ofReal_abs, eNorm_mul]
    refine (ENNReal.rpow_le_rpow hle_eNorm hp.le).trans
      ((ennreal_tsum_rpow_le_aux _ hp hp1).trans_eq (tsum_congr fun i ↦ ?_))
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  refine (lintegral_mono hpt).trans_eq ?_
  rw [lintegral_tsum fun i ↦
    ((measurable_walshPartialSum k (a i)).eNorm.pow_const p |>.const_mul _).aemeasurable]
  exact tsum_congr fun i ↦
    lintegral_const_mul _ ((measurable_walshPartialSum k (a i)).eNorm.pow_const p)

/-! ### 2. Bessel's Inequality, On-Support Hölder Bound, and Off-Support Kernel Factorization -/

private lemma integrable_abs_partialSum_rpow {p : ℝ} (hp : 0 < p) (F : DyadicMartingale) (k : ℕ) :
    Integrable (fun x ↦ |F.partialSum k x| ^ p) cantorMeasure := by
  obtain ⟨M, -, hM⟩ := exists_abs_le_of_measurable_dyadicMeasurableSpace
    (F.measurable_dyadicMeasurableSpace_partialSum (Nat.lt_two_pow_self (n := k)).le)
  exact Integrable.of_bound (((F.measurable_partialSum k).norm).pow_const p).aestronglyMeasurable
    (M ^ p) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow (abs_nonneg _) (hM x) hp.le)

private lemma integrable_abs_walshPartialSum_rpow {p : ℝ} (hp : 0 < p) (f : CantorGroup → ℝ)
    (k : ℕ) : Integrable (fun x ↦ |walshPartialSum k f x| ^ p) cantorMeasure := by
  simpa using integrable_abs_partialSum_rpow hp (DyadicMartingale.regular f) k

private lemma lintegral_partialSum_rpow_eq_ofReal {p : ℝ} (hp : 0 < p) (F : DyadicMartingale)
    (k : ℕ) : ∫⁻ x, ‖F.partialSum k x‖ₑ ^ p ∂cantorMeasure =
      ENNReal.ofReal (∫ x, |F.partialSum k x| ^ p ∂cantorMeasure) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_abs_partialSum_rpow hp F k)
    (Eventually.of_forall fun _ ↦ by positivity)]
  exact lintegral_congr fun x ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]

private lemma integrable_walshPartialSum_sq (k : ℕ) (f : CantorGroup → ℝ) :
    Integrable (fun x ↦ (walshPartialSum k f x) ^ 2) cantorMeasure := by
  have hm : Measurable[dyadicMeasurableSpace k] (walshPartialSum k f) := by
    simpa using (DyadicMartingale.regular f).measurable_dyadicMeasurableSpace_partialSum
      (Nat.lt_two_pow_self (n := k)).le
  exact (memLp_of_measurable_dyadicMeasurableSpace hm 2).integrable_sq

private lemma integral_walshPartialSum_sq (k : ℕ) (f : CantorGroup → ℝ) :
    ∫ x, (walshPartialSum k f x) ^ 2 ∂cantorMeasure =
      ∑ ν ∈ Finset.range k, (walshFourierCoeff f ν) ^ 2 := by
  have hpt : ∀ x, (walshPartialSum k f x) ^ 2 =
      ∑ μ ∈ Finset.range k, ∑ ν ∈ Finset.range k,
        (walshFourierCoeff f μ * walshFourierCoeff f ν) *
          (walshPaley μ x * walshPaley ν x) := fun x ↦ by
    rw [sq, walshPartialSum_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint : ∀ μ ν : ℕ, Integrable (fun x ↦
      (walshFourierCoeff f μ * walshFourierCoeff f ν) *
        (walshPaley μ x * walshPaley ν x)) cantorMeasure := fun _ _ ↦ by
    simp_rw [walshPaley_mul]; exact (integrable_walshPaley _).const_mul _
  simp_rw [hpt]
  rw [integral_finsetSum _ fun μ _ ↦ integrable_finsetSum _ fun ν _ ↦ hint μ ν]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  rw [integral_finsetSum _ fun ν _ ↦ hint μ ν]
  simp_rw [integral_const_mul, integral_walshPaley_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single μ (fun _ _ hνμ ↦ by simp [hνμ.symm]) (fun h ↦ absurd hμ h)]; simp [sq]

private lemma sum_range_walshFourierCoeff_sq_le {f : CantorGroup → ℝ}
    (hf : MemLp f 2 cantorMeasure) (k : ℕ) :
    ∑ ν ∈ Finset.range k, (walshFourierCoeff f ν) ^ 2 ≤ ∫ x, (f x) ^ 2 ∂cantorMeasure := by
  have hf_int : Integrable f cantorMeasure := hf.integrable one_le_two
  have hint_fw : ∀ ν : ℕ,
      Integrable (fun x ↦ walshFourierCoeff f ν * (f x * walshPaley ν x)) cantorMeasure :=
    fun ν ↦ (Integrable.mono' hf_int.norm
      (hf_int.aestronglyMeasurable.mul (measurable_walshPaley ν).aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs])).const_mul _
  have hsum_fn : (fun x ↦ f x * walshPartialSum k f x) =
      fun x ↦ ∑ ν ∈ Finset.range k, walshFourierCoeff f ν * (f x * walshPaley ν x) := by
    ext x; rw [walshPartialSum_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint_cross : Integrable (fun x ↦ 2 * (f x * walshPartialSum k f x)) cantorMeasure :=
    (by rw [hsum_fn]; exact integrable_finsetSum _ fun ν _ ↦ hint_fw ν :
      Integrable (fun x ↦ f x * walshPartialSum k f x) cantorMeasure).const_mul 2
  have hcross_eq : ∫ x, 2 * (f x * walshPartialSum k f x) ∂cantorMeasure =
      2 * ∑ ν ∈ Finset.range k, (walshFourierCoeff f ν) ^ 2 := by
    rw [integral_const_mul]; congr 1
    rw [hsum_fn, integral_finsetSum _ fun ν _ ↦ hint_fw ν]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [integral_const_mul, ← walshFourierCoeff_def, sq]
  have h1 := integral_add (hf.integrable_sq.sub hint_cross) (integrable_walshPartialSum_sq k f)
  have h2 := integral_sub hf.integrable_sq hint_cross
  have h3 : ∫ x, ((f x - walshPartialSum k f x) ^ 2) ∂cantorMeasure =
      ∫ x, (((fun y ↦ (f y) ^ 2) - (fun y ↦ 2 * (f y * walshPartialSum k f y))) x +
        (walshPartialSum k f x) ^ 2) ∂cantorMeasure :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring)
  have hnn : 0 ≤ ∫ x, ((f x - walshPartialSum k f x) ^ 2) ∂cantorMeasure :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [h3, h1] at hnn; dsimp only [Pi.sub_apply] at hnn
  rw [h2, hcross_eq, integral_walshPartialSum_sq] at hnn; linarith

private lemma integral_sq_le_of_zeroMeanAtom {p : ℝ} (hp : 0 < p) {M : ℕ} {a : CantorGroup → ℝ}
    (ha : IsZeroMeanDyadicAtom p M 0 a) :
    ∫ x, (a x) ^ 2 ∂cantorMeasure ≤ (2 : ℝ) ^ ((M : ℝ) * (2 / p - 1)) := by
  have hind : (fun x ↦ (a x) ^ 2) =
      (originDyadicCylinder M).indicator (fun x ↦ (a x) ^ 2) := by
    ext x; rw [originDyadicCylinder_def]
    by_cases hx : x ∈ dyadicCylinder M (0 : CantorGroup)
    · exact (Set.indicator_of_mem hx (fun y ↦ (a y) ^ 2)).symm
    · rw [Set.indicator_of_notMem hx, ha.apply_eq_zero_of_notMem hx, sq, zero_mul]
  rw [hind, integral_indicator (measurableSet_originDyadicCylinder M)]
  have hle := setIntegral_mono_on (g := fun _ ↦ ((2 : ℝ) ^ ((M : ℝ) / p)) ^ 2)
    (ha.memLp 2).integrable_sq.integrableOn
    (integrableOn_const (hs := measure_ne_top _ _)) (measurableSet_originDyadicCylinder M)
    fun x _ ↦ by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (ha.abs_le x) 2
  rw [setIntegral_const, smul_eq_mul, cantorMeasure_real_originDyadicCylinder] at hle
  refine hle.trans_eq ?_
  rw [inv_pow, ← Real.rpow_natCast (2 : ℝ) M, ← Real.rpow_neg zero_le_two,
    ← Real.rpow_natCast ((2 : ℝ) ^ ((M : ℝ) / p)) 2, ← Real.rpow_mul zero_le_two,
    ← Real.rpow_add two_pos]
  exact congrArg ((2 : ℝ) ^ ·) (by field_simp [hp.ne']; ring)

private lemma setIntegral_origin_abs_walshPartialSum_rpow_le_one {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) {M : ℕ} {a : CantorGroup → ℝ} (ha : IsZeroMeanDyadicAtom p M 0 a) (k : ℕ) :
    ∫ x in originDyadicCylinder M, |walshPartialSum k a x| ^ p ∂cantorMeasure ≤ 1 := by
  let ν := cantorMeasure.restrict (originDyadicCylinder M)
  have hmeas_S := measurable_walshPartialSum k a
  have hp_le_2 : ENNReal.ofReal p ≤ 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    exact ENNReal.ofReal_le_ofReal (hp1.trans (by norm_num))
  have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp_le_2
    (hmeas_S.aestronglyMeasurable (μ := ν))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top hmeas_S.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hmeas_S.aestronglyMeasurable,
    show ν Set.univ = cantorMeasure (originDyadicCylinder M) by simp [ν],
    ENNReal.toReal_ofReal hp.le, show (2 : ℝ≥0∞).toReal = 2 by simp] at hcomp
  have hcomp_p := ENNReal.rpow_le_rpow hcomp hp.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hcomp_p
  have hl2_bound : ∫⁻ x in originDyadicCylinder M, ‖walshPartialSum k a x‖ₑ ^ (2 : ℝ)
      ∂cantorMeasure ≤ ENNReal.ofReal ((2 : ℝ) ^ ((M : ℝ) * (2 / p - 1))) := by
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [show ∫⁻ x, ‖walshPartialSum k a x‖ₑ ^ (2 : ℝ) ∂cantorMeasure =
        ENNReal.ofReal (∫ x, (walshPartialSum k a x) ^ 2 ∂cantorMeasure) from by
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_walshPartialSum_sq k a)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun x ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two,
          ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]]
    exact ENNReal.ofReal_le_ofReal ((integral_walshPartialSum_sq k a).trans_le
      ((sum_range_walshFourierCoeff_sq_le (ha.memLp 2) k).trans
        (integral_sq_le_of_zeroMeanAtom hp ha)))
  have hmeas_M : cantorMeasure (originDyadicCylinder M) =
      ENNReal.ofReal ((2 : ℝ) ^ (-(M : ℝ))) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top cantorMeasure (originDyadicCylinder M)),
      ← measureReal_def, cantorMeasure_real_originDyadicCylinder, inv_pow,
      ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
  have hexp_nn : 0 ≤ (1 / p - 1 / 2) * p := by
    have : (1 / p - 1 / 2) * p = 1 - p / 2 := by field_simp [hp.ne']
    linarith
  have hlint_one : ∫⁻ x in originDyadicCylinder M, ‖walshPartialSum k a x‖ₑ ^ p ∂cantorMeasure ≤
      1 := by
    refine (hcomp_p.trans (mul_le_mul_of_nonneg_right
      (ENNReal.rpow_le_rpow hl2_bound (by positivity)) zero_le)).trans_eq ?_
    rw [hmeas_M, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hexp_nn,
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_mul zero_le_two,
      ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos,
      show (M : ℝ) * (2 / p - 1) * ((1 / 2 : ℝ) * p) + -(M : ℝ) * ((1 / p - 1 / 2) * p) = 0
        by field_simp [hp.ne']; ring,
      Real.rpow_zero, ENNReal.ofReal_one]
  have hint_eq : ENNReal.ofReal
      (∫ x in originDyadicCylinder M, |walshPartialSum k a x| ^ p ∂cantorMeasure) =
      ∫⁻ x in originDyadicCylinder M, ‖walshPartialSum k a x‖ₑ ^ p ∂cantorMeasure := by
    rw [ofReal_integral_eq_lintegral_ofReal
      (integrable_abs_walshPartialSum_rpow hp a k).integrableOn
      (Eventually.of_forall fun _ ↦ by positivity)]
    exact lintegral_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp (by rwa [hint_eq, ENNReal.ofReal_one])

private lemma zmod2_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private lemma compl_originDyadicCylinder_eq_biUnion_succ (M : ℕ) :
    (originDyadicCylinder M)ᶜ =
      ⋃ j ∈ Finset.range M, dyadicCylinder (j + 1) (cantorBitVec j) := by
  classical
  ext x
  simp only [Set.mem_compl_iff, mem_originDyadicCylinder, Set.mem_iUnion, Finset.mem_range,
    mem_dyadicCylinder]
  refine ⟨fun hx ↦ ?_, fun ⟨j, hjM, hxj⟩ h0 ↦ ?_⟩
  · push Not at hx
    let j := Nat.find hx
    have hj_spec : j < M ∧ x j ≠ 0 := Nat.find_spec hx
    refine ⟨j, hj_spec.1, fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · rw [by_contra fun hxi ↦ Nat.find_min hx hlt ⟨lt_trans hlt hj_spec.1, hxi⟩,
        cantorBitVec_apply_of_ne hlt.ne]
    · rw [(zmod2_zero_or_one (x j)).resolve_left hj_spec.2, cantorBitVec_apply_self]
  · have h1 := hxj j (Nat.lt_succ_self j)
    rw [cantorBitVec_apply_self] at h1
    exact one_ne_zero (h1.symm.trans (h0 j hjM))

private lemma pairwiseDisjoint_dyadicCylinder_succ_cantorBitVec (M : ℕ) :
    Set.PairwiseDisjoint (Finset.range M : Set ℕ)
      (fun j ↦ dyadicCylinder (j + 1) (cantorBitVec j)) := by
  intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [Set.disjoint_left]; intro x hx₁ hx₂
  have hlt_disj : ∀ {a b : ℕ}, a < b → x ∈ dyadicCylinder (a + 1) (cantorBitVec a) →
      x ∈ dyadicCylinder (b + 1) (cantorBitVec b) → False := fun {a b} hab ha hb ↦ by
    have h1 := mem_dyadicCylinder.mp ha a (Nat.lt_succ_self a)
    have h0 := mem_dyadicCylinder.mp hb a (by omega)
    rw [cantorBitVec_apply_self] at h1; rw [cantorBitVec_apply_of_ne hab.ne] at h0
    exact one_ne_zero (h1.symm.trans h0)
  exact (lt_or_gt_of_ne hne).elim (fun h ↦ hlt_disj h hx₁ hx₂) (fun h ↦ hlt_disj h hx₂ hx₁)

private lemma walshPaley_mul_two_pow_add {b u v : ℕ} (hv : v < 2 ^ b) (x : CantorGroup) :
    walshPaley (u * 2 ^ b + v) x = walshPaley (u * 2 ^ b) x * walshPaley v x := by
  let N := u * 2 ^ b + 2 ^ b
  have hlt_N : N < 2 ^ N := Nat.lt_two_pow_self
  rw [walshPaley_eq_prod_range_of_lt (by omega : u * 2 ^ b + v < 2 ^ N),
    walshPaley_eq_prod_range_of_lt (by omega : u * 2 ^ b < 2 ^ N),
    walshPaley_eq_prod_range_of_lt (by omega : v < 2 ^ N), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rcases lt_or_ge k b with hkb | hbk
  · have hpow : 2 ^ b = 2 ^ k * (2 * 2 ^ (b - 1 - k)) := by
      calc 2 ^ b = 2 ^ (k + (b - 1 - k + 1)) := by congr 1; omega
        _ = 2 ^ k * (2 * 2 ^ (b - 1 - k)) := by rw [pow_add, pow_succ']
    have hd1 : natBinDigit (u * 2 ^ b + v) k = natBinDigit v k := by
      rw [natBinDigit_def, natBinDigit_def, mul_comm u (2 ^ b), hpow, mul_assoc (2 ^ k),
        Nat.mul_add_div (Nat.two_pow_pos k), mul_assoc 2, Nat.mul_add_mod]
    have hd2 : natBinDigit (u * 2 ^ b) k = 0 := by
      rw [natBinDigit_def, mul_comm u (2 ^ b), hpow, mul_assoc (2 ^ k),
        Nat.mul_div_right _ (Nat.two_pow_pos k), mul_assoc 2, Nat.mul_mod_right]
    rw [hd1, hd2, pow_zero, one_mul]
  · have hd2 : natBinDigit v k = 0 :=
      natBinDigit_eq_zero_of_lt (lt_of_lt_of_le hv (Nat.pow_le_pow_right two_pos hbk))
    have hpow : 2 ^ k = 2 ^ b * 2 ^ (k - b) := by rw [← pow_add]; congr 1; omega
    have hdiv : (u * 2 ^ b + v) / 2 ^ k = (u * 2 ^ b) / 2 ^ k := by
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, mul_comm u (2 ^ b),
        Nat.mul_add_div (Nat.two_pow_pos b), Nat.div_eq_of_lt hv, add_zero,
        Nat.mul_div_right _ (Nat.two_pow_pos b)]
    rw [natBinDigit_def, natBinDigit_def, hdiv, ← natBinDigit_def, hd2, pow_zero, mul_one]

private lemma walshDirichletKernel_mul_two_pow (b : ℕ) :
    ∀ m : ℕ, ∀ z : CantorGroup,
      walshDirichletKernel (m * 2 ^ b) z =
        (∑ u ∈ Finset.range m, walshPaley (u * 2 ^ b) z) * walshDirichletKernel (2 ^ b) z
  | 0, _ => by simp
  | m + 1, z => by
    rw [Nat.succ_mul, walshDirichletKernel_def, Finset.sum_range_add,
      ← walshDirichletKernel_def, walshDirichletKernel_mul_two_pow b m z,
      Finset.sum_range_succ, add_mul]; congr 1
    rw [walshDirichletKernel_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ hv ↦ walshPaley_mul_two_pow_add (Finset.mem_range.mp hv) z

private lemma walshDirichletKernel_mul_two_pow_add {b r : ℕ} (m : ℕ) (hr : r ≤ 2 ^ b)
    (z : CantorGroup) :
    walshDirichletKernel (m * 2 ^ b + r) z =
      (∑ u ∈ Finset.range m, walshPaley (u * 2 ^ b) z) * walshDirichletKernel (2 ^ b) z +
        walshPaley (m * 2 ^ b) z * walshDirichletKernel r z := by
  rw [walshDirichletKernel_def, Finset.sum_range_add, ← walshDirichletKernel_def,
    walshDirichletKernel_mul_two_pow b m z]; congr 1
  rw [walshDirichletKernel_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ hv ↦
    walshPaley_mul_two_pow_add (lt_of_lt_of_le (Finset.mem_range.mp hv) hr) z

private lemma walshPaley_eq_one_of_mem_origin {M v : ℕ} (hv : v < 2 ^ M) {t : CantorGroup}
    (ht : t ∈ originDyadicCylinder M) : walshPaley v t = 1 := by
  rw [originDyadicCylinder_def] at ht
  rw [walshPaley_const_on_dyadicCylinder hv ht, walshPaley_at_zero]

private lemma walshDirichletKernel_add_of_mem_bitVec_origin {M j : ℕ} (hj : j < M) (k : ℕ)
    {x t : CantorGroup} (hx : x ∈ dyadicCylinder (j + 1) (cantorBitVec j))
    (ht : t ∈ originDyadicCylinder M) :
    walshDirichletKernel k (x + t) =
      walshPaley ((k / 2 ^ (j + 1)) * 2 ^ (j + 1)) x *
        walshDirichletKernel (k % 2 ^ (j + 1)) x *
        walshPaley ((k / 2 ^ M) * 2 ^ M) t := by
  let b := j + 1; let m := k / 2 ^ b; let r := k % 2 ^ b
  have hr_lt : r < 2 ^ b := Nat.mod_lt k (Nat.two_pow_pos b)
  have hk_eq : k = m * 2 ^ b + r := by
    dsimp only [m, r]; rw [mul_comm]; exact (Nat.div_add_mod k (2 ^ b)).symm
  have hnot_orig : x + t ∉ originDyadicCylinder b := fun hmem ↦ by
    have hxt := mem_originDyadicCylinder.mp hmem j (Nat.lt_succ_self j)
    rw [Pi.add_apply, mem_dyadicCylinder.mp hx j (Nat.lt_succ_self j), cantorBitVec_apply_self,
      mem_originDyadicCylinder.mp ht j hj, add_zero] at hxt
    exact one_ne_zero hxt
  have hDr_eq : walshDirichletKernel r (x + t) = walshDirichletKernel r x := by
    rw [walshDirichletKernel_def, walshDirichletKernel_def]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvM : v < 2 ^ M := lt_of_lt_of_le ((Finset.mem_range.mp hv).trans hr_lt)
      (Nat.pow_le_pow_right two_pos hj)
    rw [walshPaley_add, walshPaley_eq_one_of_mem_origin hvM ht, mul_one]
  let d := 2 ^ (M - b)
  have hpow_M : 2 ^ b * d = 2 ^ M := by dsimp only [d]; rw [← pow_add]; congr 1; omega
  have hq_eq : m / d = k / 2 ^ M := by dsimp only [m]; rw [Nat.div_div_eq_div_mul, hpow_M]
  have hm_decomp : m * 2 ^ b = (k / 2 ^ M) * 2 ^ M + (m % d) * 2 ^ b := by
    calc m * 2 ^ b = (d * (m / d) + m % d) * 2 ^ b := by rw [Nat.div_add_mod m d]
      _ = (m / d) * (2 ^ b * d) + (m % d) * 2 ^ b := by ring
      _ = (k / 2 ^ M) * 2 ^ M + (m % d) * 2 ^ b := by rw [hq_eq, hpow_M]
  have hrem_lt : (m % d) * 2 ^ b < 2 ^ M := by
    calc (m % d) * 2 ^ b < d * 2 ^ b :=
          Nat.mul_lt_mul_of_pos_right (Nat.mod_lt m (Nat.two_pow_pos _)) (Nat.two_pow_pos b)
      _ = 2 ^ M := by rw [mul_comm, hpow_M]
  conv_lhs => rw [hk_eq]
  rw [walshDirichletKernel_mul_two_pow_add m hr_lt.le (x + t), walshDirichletKernel_two_pow,
    ite_eq_right hnot_orig, mul_zero, zero_add, walshPaley_add, hDr_eq, hm_decomp,
    walshPaley_mul_two_pow_add hrem_lt t, walshPaley_eq_one_of_mem_origin hrem_lt ht, mul_one]
  dsimp only [b, m, r]; ring

private lemma abs_walshPartialSum_le_of_mem_bitVec {p : ℝ} {M j : ℕ} (hj : j < M)
    {a : CantorGroup → ℝ} (ha : IsZeroMeanDyadicAtom p M 0 a) (k : ℕ) {x : CantorGroup}
    (hx : x ∈ dyadicCylinder (j + 1) (cantorBitVec j)) :
    |walshPartialSum k a x| ≤
      (2 : ℝ) ^ (j + 1) * |walshFourierCoeff a ((k / 2 ^ M) * 2 ^ M)| := by
  have hfact : walshPartialSum k a x =
      (walshPaley ((k / 2 ^ (j + 1)) * 2 ^ (j + 1)) x *
        walshDirichletKernel (k % 2 ^ (j + 1)) x) *
      walshFourierCoeff a ((k / 2 ^ M) * 2 ^ M) := by
    rw [walshPartialSum_eq_integral_dirichlet k ha.integrable x, walshFourierCoeff_def,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); dsimp only
    by_cases ht : t ∈ originDyadicCylinder M
    · rw [walshDirichletKernel_add_of_mem_bitVec_origin hj k hx ht]; ring
    · rw [ha.apply_eq_zero_of_notMem (by rwa [← originDyadicCylinder_def])]; ring
  rw [hfact, abs_mul, abs_mul, abs_walshPaley, one_mul]
  exact mul_le_mul_of_nonneg_right ((abs_walshDirichletKernel_le _ x).trans
    (by exact_mod_cast (Nat.mod_lt k (Nat.two_pow_pos (j + 1))).le)) (abs_nonneg _)

private lemma setIntegral_compl_abs_walshPartialSum_rpow_le {p : ℝ} (hp : 0 < p) {M : ℕ}
    {a : CantorGroup → ℝ} (ha : IsZeroMeanDyadicAtom p M 0 a) (k : ℕ) :
    ∫ x in (originDyadicCylinder M)ᶜ, |walshPartialSum k a x| ^ p ∂cantorMeasure ≤
      (∑ j ∈ Finset.range M, (2 : ℝ) ^ ((p - 1) * ((j + 1 : ℕ) : ℝ))) *
        |walshFourierCoeff a ((k / 2 ^ M) * 2 ^ M)| ^ p := by
  have hint := integrable_abs_walshPartialSum_rpow hp a k
  rw [compl_originDyadicCylinder_eq_biUnion_succ M,
    integral_biUnion_finset (Finset.range M) (fun _ _ ↦ measurableSet_dyadicCylinder _ _)
      (pairwiseDisjoint_dyadicCylinder_succ_cantorBitVec M) (fun _ _ ↦ hint.integrableOn),
    Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hcell := setIntegral_mono_on hint.integrableOn
    (integrableOn_const (hs := measure_ne_top _ _))
    (measurableSet_dyadicCylinder (j + 1) (cantorBitVec j)) fun x hx ↦
      Real.rpow_le_rpow (abs_nonneg _)
        (abs_walshPartialSum_le_of_mem_bitVec (Finset.mem_range.mp hj) ha k hx) hp.le
  rw [setIntegral_const, smul_eq_mul, cantorMeasure_real_dyadicCylinder] at hcell
  refine hcell.trans_eq ?_
  rw [Real.mul_rpow (by positivity) (abs_nonneg _), ← mul_assoc]
  refine congrArg (· * _) ?_
  rw [inv_pow, ← Real.rpow_natCast (2 : ℝ) (j + 1), ← Real.rpow_neg zero_le_two,
    ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
  exact congrArg ((2 : ℝ) ^ ·) (by ring)

/-! ### 3. Uniform Weighted Partial-Sum Bound on Simple Dyadic $p$-Atoms -/

private lemma sum_range_mul_eq {α : Type*} [AddCommMonoid α] (b : ℕ) (f : ℕ → α) :
    ∀ R : ℕ, ∑ k ∈ Finset.range (R * b), f k =
      ∑ q ∈ Finset.range R, ∑ u ∈ Finset.range b, f (q * b + u)
  | 0 => by simp
  | R + 1 => by
    rw [Nat.succ_mul, Finset.sum_range_add, sum_range_mul_eq b f R, Finset.sum_range_succ]

private lemma walshFourierCoeff_mul_two_pow_add_of_atom {p : ℝ} {M : ℕ} {a : CantorGroup → ℝ}
    (ha : IsZeroMeanDyadicAtom p M 0 a) (q : ℕ) {u : ℕ} (hu : u < 2 ^ M) :
    walshFourierCoeff a (q * 2 ^ M + u) = walshFourierCoeff a (q * 2 ^ M) := by
  rw [walshFourierCoeff_def, walshFourierCoeff_def]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); dsimp only
  by_cases ht : t ∈ originDyadicCylinder M
  · rw [walshPaley_mul_two_pow_add hu t, walshPaley_eq_one_of_mem_origin hu ht, mul_one]
  · rw [ha.apply_eq_zero_of_notMem (by rwa [← originDyadicCylinder_def]), zero_mul, zero_mul]

private lemma sum_Icc_walshFourierCoeff_mul_two_pow_sq_le {p : ℝ} (hp : 0 < p) {M : ℕ}
    {a : CantorGroup → ℝ} (ha : IsZeroMeanDyadicAtom p M 0 a) (Q : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, (walshFourierCoeff a (q * 2 ^ M)) ^ 2 ≤
      (2 : ℝ) ^ ((M : ℝ) * (2 / p - 2)) := by
  have hmul : (2 : ℝ) ^ M * ∑ q ∈ Finset.Icc 1 Q, (walshFourierCoeff a (q * 2 ^ M)) ^ 2 ≤
      (2 : ℝ) ^ ((M : ℝ) * (2 / p - 1)) := by
    have hblock : (2 : ℝ) ^ M * ∑ q ∈ Finset.Icc 1 Q, (walshFourierCoeff a (q * 2 ^ M)) ^ 2 =
        ∑ q ∈ Finset.Icc 1 Q, ∑ u ∈ Finset.range (2 ^ M),
          (walshFourierCoeff a (q * 2 ^ M + u)) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp_rw [Finset.sum_congr rfl fun u hu ↦
        congrArg (· ^ 2) (walshFourierCoeff_mul_two_pow_add_of_atom ha q (Finset.mem_range.mp hu)),
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
    rw [hblock]
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (fun q hq ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hq).2))
      (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
      ((sum_range_mul_eq (2 ^ M) (fun ν ↦ (walshFourierCoeff a ν) ^ 2) (Q + 1)).symm.trans_le
        ((sum_range_walshFourierCoeff_sq_le (ha.memLp 2) _).trans
          (integral_sq_le_of_zeroMeanAtom hp ha)))
  refine ((le_div_iff₀' (by positivity : (0 : ℝ) < (2 : ℝ) ^ M)).mpr hmul).trans_eq ?_
  rw [div_eq_mul_inv, ← Real.rpow_natCast (2 : ℝ) M, ← Real.rpow_neg zero_le_two,
    ← Real.rpow_add two_pos]
  exact congrArg ((2 : ℝ) ^ ·) (by ring)

private lemma sum_Icc_le_sum_blocks {b : ℕ} (hb : 0 < b) (n : ℕ) {f : ℕ → ℝ}
    (hf : ∀ k, 0 ≤ f k) :
    ∑ k ∈ Finset.Icc (b + 1) n, f k ≤
      ∑ q ∈ Finset.Icc 1 (n / b), ∑ u ∈ Finset.range b, f (q * b + u) := by
  let Q := n / b; have hQ_nn : 0 ≤ Q := Nat.zero_le Q
  let g : ℕ → ℝ := fun k ↦ if b ≤ k then f k else 0
  have hg_nn : ∀ k, 0 ≤ g k := fun k ↦ by dsimp only [g]; split_ifs; exacts [hf k, le_rfl]
  have hsub : Finset.Icc (b + 1) n ⊆ Finset.range ((Q + 1) * b) := fun k hk ↦ by
    have := (Finset.mem_Icc.mp hk).2; have := Nat.div_add_mod n b; have := Nat.mod_lt n hb
    exact Finset.mem_range.mpr (by dsimp only [Q]; nlinarith)
  have hrange_ins : Finset.range (Q + 1) = insert 0 (Finset.Icc 1 Q) := by
    ext q; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [Finset.sum_congr rfl fun k hk ↦ (ite_eq_left (t := f k) (e := 0)
    (by have := (Finset.mem_Icc.mp hk).1; omega : b ≤ k)).symm]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hg_nn k).trans ?_
  rw [sum_range_mul_eq b g (Q + 1), hrange_ins, Finset.sum_insert (by simp),
    Finset.sum_eq_zero fun u hu ↦ ite_eq_right (by have := Finset.mem_range.mp hu; omega),
    zero_add]
  refine le_of_eq (Finset.sum_congr rfl fun q hq ↦ Finset.sum_congr rfl fun u _ ↦ ?_)
  have hbq : b ≤ q * b + u := (one_mul b).symm.trans_le
    ((Nat.mul_le_mul_right b (Finset.mem_Icc.mp hq).1).trans (Nat.le_add_right _ _))
  exact ite_eq_left hbq

private lemma sum_Icc_walshFourierCoeff_rpow_div_le {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) {M n : ℕ}
    {a : CantorGroup → ℝ} (ha : IsZeroMeanDyadicAtom p M 0 a) :
    ∑ k ∈ Finset.Icc (2 ^ M + 1) n,
        |walshFourierCoeff a ((k / 2 ^ M) * 2 ^ M)| ^ p / (k : ℝ) ^ (2 - p) ≤
      (∑' q : ℕ, ((q : ℝ) ^ (2 : ℝ))⁻¹) ^ ((2 - p) / 2) := by
  let b := 2 ^ M; have hb_pos : 0 < b := Nat.two_pow_pos M
  let Q := n / b; have h2p_pos : 0 < 2 - p := by linarith
  let f : ℕ → ℝ := fun k ↦ |walshFourierCoeff a ((k / b) * b)| ^ p / (k : ℝ) ^ (2 - p)
  have hstep1 := sum_Icc_le_sum_blocks hb_pos n (f := f) (fun _ ↦ by positivity)
  have hstep2 : ∑ q ∈ Finset.Icc 1 Q, ∑ u ∈ Finset.range b, f (q * b + u) ≤
      (2 : ℝ) ^ ((M : ℝ) * (p - 1)) * ∑ q ∈ Finset.Icc 1 Q,
        |walshFourierCoeff a (q * 2 ^ M)| ^ p * ((q : ℝ) ^ (2 - p))⁻¹ := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q hq ↦ ?_
    have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hq).1
    have hterm_le : ∀ u ∈ Finset.range b, f (q * b + u) ≤ ((2 : ℝ) ^ M) ^ (p - 2) *
        (|walshFourierCoeff a (q * 2 ^ M)| ^ p * ((q : ℝ) ^ (2 - p))⁻¹) := fun u hu ↦ by
      have hub : u < b := Finset.mem_range.mp hu
      have hdiv_eq : (q * b + u) / b = q := by
        rw [mul_comm q b, Nat.mul_add_div hb_pos, Nat.div_eq_of_lt hub, add_zero]
      have hle_k : (q : ℝ) * (2 : ℝ) ^ M ≤ ((q * b + u : ℕ) : ℝ) := by
        dsimp only [b]; exact_mod_cast Nat.le_add_right (q * 2 ^ M) u
      have hinv_le := inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) hle_k h2p_pos.le)
      dsimp only [f]; rw [hdiv_eq, div_eq_mul_inv]
      refine (mul_le_mul_of_nonneg_left hinv_le (by positivity)).trans_eq ?_
      dsimp only [b]
      rw [Real.mul_rpow hq_pos.le (by positivity), mul_inv,
        ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ M), show -(2 - p) = p - 2 by ring]
      ring
    refine (Finset.sum_le_sum hterm_le).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp only [b]; push_cast
    rw [← mul_assoc, ← Real.rpow_natCast (2 : ℝ) M, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_add two_pos]
    exact congrArg (· * _) (congrArg ((2 : ℝ) ^ ·) (by ring))
  have hconj : Real.HolderConjugate (2 / p) (2 / (2 - p)) :=
    ⟨by rw [inv_div, inv_div, inv_one]; linarith, by positivity, by positivity⟩
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.Icc 1 Q) hconj
    (f := fun q ↦ |walshFourierCoeff a (q * 2 ^ M)| ^ p) (g := fun q ↦ ((q : ℝ) ^ (2 - p))⁻¹)
    (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity)
  have hf_lp : (∑ q ∈ Finset.Icc 1 Q, (|walshFourierCoeff a (q * 2 ^ M)| ^ p) ^ (2 / p)) ^
      (1 / (2 / p)) ≤ (2 : ℝ) ^ ((M : ℝ) * (1 - p)) := by
    rw [Finset.sum_congr rfl fun q _ ↦ by
      rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp.ne', Real.rpow_two, sq_abs],
      one_div_div]
    refine (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (sum_Icc_walshFourierCoeff_mul_two_pow_sq_le hp ha Q) (by positivity)).trans_eq ?_
    rw [← Real.rpow_mul zero_le_two]; exact congrArg ((2 : ℝ) ^ ·) (by field_simp [hp.ne'])
  have hg_lq : (∑ q ∈ Finset.Icc 1 Q, (((q : ℝ) ^ (2 - p))⁻¹) ^ (2 / (2 - p))) ^
      (1 / (2 / (2 - p))) ≤ (∑' q : ℕ, ((q : ℝ) ^ (2 : ℝ))⁻¹) ^ ((2 - p) / 2) := by
    rw [Finset.sum_congr rfl fun q _ ↦ by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_mul (Nat.cast_nonneg q),
        mul_div_cancel₀ _ h2p_pos.ne'], one_div_div]
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
      ((Real.summable_nat_rpow_inv.mpr one_lt_two).sum_le_tsum (Finset.Icc 1 Q)
        fun _ _ ↦ by positivity) (by positivity)
  have hg_nn' : 0 ≤ (∑ q ∈ Finset.Icc 1 Q, (((q : ℝ) ^ (2 - p))⁻¹) ^ (2 / (2 - p))) ^
      (1 / (2 / (2 - p))) := Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _
  refine (hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_left
    (hholder.trans (mul_le_mul hf_lp hg_lq hg_nn' (by positivity))) (by positivity)))).trans_eq ?_
  rw [← mul_assoc, ← Real.rpow_add two_pos,
    show (M : ℝ) * (p - 1) + (M : ℝ) * (1 - p) = 0 by ring, Real.rpow_zero, one_mul]

private lemma sum_Icc_inv_le_one_add_log :
    ∀ {n : ℕ}, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ ≤ 1 + Real.log (n : ℝ)
  | 0, hn => absurd hn (by omega)
  | 1, _ => by simp
  | n + 2, _ => by
    have ih := sum_Icc_inv_le_one_add_log (Nat.succ_pos n)
    have hins : Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp)]
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hn2_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn2_pos)
    rw [Real.log_div hn1_pos.ne' hn2_pos.ne'] at hlog
    have hsub : ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) - 1 = -(((n + 2 : ℕ) : ℝ))⁻¹ := by
      field_simp [hn2_pos.ne']; push_cast; ring
    linarith

private lemma log_natCast_pow_pos (p : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    0 < Real.log (n : ℝ) ^ (⌊p⌋₊) :=
  pow_pos ((Real.log_pos one_lt_two).trans_le
    (Real.log_le_log zero_lt_two (by exact_mod_cast hn))) _

private lemma sum_Icc_rpow_neg_div_log_le {p : ℝ} (hp1 : p ≤ 1) :
    ∃ A > 0, ∀ {n : ℕ}, 2 ≤ n →
      (∑ k ∈ Finset.Icc 1 n, ((k : ℝ) ^ (2 - p))⁻¹) / Real.log (n : ℝ) ^ (⌊p⌋₊) ≤ A := by
  rcases lt_or_eq_of_le hp1 with hp_lt | rfl
  · let S := ∑' k : ℕ, ((k : ℝ) ^ (2 - p))⁻¹
    have hsum : Summable (fun k : ℕ ↦ ((k : ℝ) ^ (2 - p))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by linarith)
    refine ⟨max 1 S, by positivity, fun {n} _ ↦ ?_⟩
    rw [Nat.floor_eq_zero.mpr hp_lt, pow_zero, div_one]
    exact (hsum.sum_le_tsum (Finset.Icc 1 n) fun _ _ ↦ by positivity).trans (le_max_right 1 S)
  · have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    refine ⟨(Real.log 2)⁻¹ + 1, by positivity, fun {n} hn ↦ ?_⟩
    have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log zero_lt_two (by exact_mod_cast hn)
    have hlogn_pos : 0 < Real.log (n : ℝ) := hlog2.trans_le hlogn_ge
    rw [Nat.floor_one, pow_one, show (2 : ℝ) - 1 = 1 by norm_num]; simp_rw [Real.rpow_one]
    calc (∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹) / Real.log (n : ℝ)
        ≤ (1 + Real.log (n : ℝ)) / Real.log (n : ℝ) :=
          div_le_div_of_nonneg_right (sum_Icc_inv_le_one_add_log (by omega)) hlogn_pos.le
      _ = (Real.log (n : ℝ))⁻¹ + 1 := by rw [add_div, one_div, div_self hlogn_pos.ne']
      _ ≤ (Real.log 2)⁻¹ + 1 := add_le_add_left (inv_anti₀ hlog2 hlogn_ge) 1

private lemma sum_range_two_rpow_div_log_le {p : ℝ} (hp1 : p ≤ 1) :
    ∃ B > 0, ∀ {M n : ℕ}, 2 ≤ n → 2 ^ M < n →
      (∑ j ∈ Finset.range M, (2 : ℝ) ^ ((p - 1) * ((j + 1 : ℕ) : ℝ))) /
        Real.log (n : ℝ) ^ (⌊p⌋₊) ≤ B := by
  rcases lt_or_eq_of_le hp1 with hp_lt | rfl
  · let r : ℝ := (2 : ℝ) ^ (p - 1)
    have hr_pos : 0 < r := by positivity
    have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    refine ⟨(1 - r)⁻¹, inv_pos.mpr (by linarith), fun {M n} _ _ ↦ ?_⟩
    rw [Nat.floor_eq_zero.mpr hp_lt, pow_zero, div_one]
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans
      (((summable_geometric_of_lt_one hr_pos.le hr_lt).sum_le_tsum (Finset.range M)
        fun _ _ ↦ pow_nonneg hr_pos.le _).trans_eq (tsum_geometric_of_lt_one hr_pos.le hr_lt))
    rw [Real.rpow_mul zero_le_two, Real.rpow_natCast, pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hr_pos.le j) hr_lt.le
  · have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    refine ⟨(Real.log 2)⁻¹, inv_pos.mpr hlog2, fun {M n} hn hMn ↦ ?_⟩
    have hlogn_pos : 0 < Real.log (n : ℝ) :=
      hlog2.trans_le (Real.log_le_log zero_lt_two (by exact_mod_cast hn))
    rw [Nat.floor_one, pow_one]
    simp only [sub_self, zero_mul, Real.rpow_zero, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    have hlog_le : (M : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      simpa [Real.log_pow] using
        Real.log_le_log (by positivity) (by exact_mod_cast hMn.le : (2 : ℝ) ^ M ≤ (n : ℝ))
    rw [div_le_iff₀ hlogn_pos]
    calc (M : ℝ) = ((M : ℝ) * Real.log 2) * (Real.log 2)⁻¹ := by field_simp [hlog2.ne']
      _ ≤ Real.log (n : ℝ) * (Real.log 2)⁻¹ := mul_le_mul_of_nonneg_right hlog_le (by positivity)
      _ = (Real.log 2)⁻¹ * Real.log (n : ℝ) := mul_comm _ _

private lemma exists_atom_weighted_partialSum_bound {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ∃ K > 0, ∀ {a : CantorGroup → ℝ}, IsSimpleDyadicAtom p a → ∀ {n : ℕ}, 2 ≤ n →
      (∑ k ∈ Finset.Icc 1 n,
          (∫ x, |walshPartialSum k a x| ^ p ∂cantorMeasure) / (k : ℝ) ^ (2 - p)) /
        Real.log (n : ℝ) ^ (⌊p⌋₊) ≤ K := by
  obtain ⟨A, hA_pos, hA⟩ := sum_Icc_rpow_neg_div_log_le hp1
  obtain ⟨B, hB_pos, hB⟩ := sum_range_two_rpow_div_log_le hp1
  let Z := (∑' q : ℕ, ((q : ℝ) ^ (2 : ℝ))⁻¹) ^ ((2 - p) / 2)
  have hZ_nn : 0 ≤ Z := Real.rpow_nonneg (tsum_nonneg fun _ ↦ by positivity) _
  refine ⟨A + B * Z, by positivity, fun {a} ha {n} hn ↦ ?_⟩
  have hlog_pos := log_natCast_pow_pos p hn
  rcases (isSimpleDyadicAtom_def p a).mp ha with h1 | ⟨M, x₀, hz⟩
  · rw [show a = fun _ ↦ (1 : ℝ) from funext h1]
    have hconst_k : ∀ k ∈ Finset.Icc 1 n,
        ∫ x, |walshPartialSum k (fun _ ↦ (1 : ℝ)) x| ^ p ∂cantorMeasure = 1 := fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hps : ∀ x, walshPartialSum k (fun _ ↦ (1 : ℝ)) x = 1 := fun x ↦ by
        rw [walshPartialSum_def]
        have hc : ∀ j, walshFourierCoeff (fun _ ↦ (1 : ℝ)) j = if j = 0 then 1 else 0 := fun j ↦ by
          rw [walshFourierCoeff_def]; simp [integral_walshPaley]
        simp_rw [hc, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_eq_single 0 (fun _ _ hj0 ↦ ite_eq_right hj0)
          (fun h0 ↦ absurd (Finset.mem_range.mpr (by omega)) h0), ite_eq_left rfl, walshPaley_zero]
      simp [hps]
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [hconst_k k hk, one_div]]
    exact (hA hn).trans (le_add_of_nonneg_right (mul_nonneg hB_pos.le hZ_nn))
  · let a₀ : CantorGroup → ℝ := fun x ↦ a (x + x₀)
    have hz₀ : IsZeroMeanDyadicAtom p M 0 a₀ := by
      simpa [CantorGroup.add_self_eq_zero] using hz.comp_add_right x₀
    have htrans : ∀ k, ∫ x, |walshPartialSum k a x| ^ p ∂cantorMeasure =
        ∫ x, |walshPartialSum k a₀ x| ^ p ∂cantorMeasure := fun k ↦ by
      dsimp only [a₀]; simp_rw [walshPartialSum_comp_add]
      exact (integral_add_right_cantorMeasure x₀ (fun x ↦ |walshPartialSum k a x| ^ p)).symm
    simp_rw [htrans]
    have h2M_pos : 0 < 2 ^ M := Nat.two_pow_pos M
    rcases le_or_gt n (2 ^ M) with hnM | hMn
    · rw [Finset.sum_eq_zero fun k hk ↦ by
        rw [hz₀.walshPartialSum_eq_zero_of_le ((Finset.mem_Icc.mp hk).2.trans hnM)]
        simp [Real.zero_rpow hp.ne'], zero_div]; positivity
    · have hsplit : Finset.Icc 1 n = Finset.Icc 1 (2 ^ M) ∪ Finset.Icc (2 ^ M + 1) n := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (2 ^ M)) (Finset.Icc (2 ^ M + 1) n) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_eq_zero fun k hk ↦ by
        rw [hz₀.walshPartialSum_eq_zero_of_le (Finset.mem_Icc.mp hk).2]
        simp [Real.zero_rpow hp.ne'], zero_add]
      have hterm_split : ∀ k ∈ Finset.Icc (2 ^ M + 1) n,
          (∫ x, |walshPartialSum k a₀ x| ^ p ∂cantorMeasure) / (k : ℝ) ^ (2 - p) ≤
            ((k : ℝ) ^ (2 - p))⁻¹ +
              (∑ j ∈ Finset.range M, (2 : ℝ) ^ ((p - 1) * ((j + 1 : ℕ) : ℝ))) *
                (|walshFourierCoeff a₀ ((k / 2 ^ M) * 2 ^ M)| ^ p / (k : ℝ) ^ (2 - p)) :=
        fun k _ ↦ by
          rw [← integral_add_compl (measurableSet_originDyadicCylinder M)
            (integrable_abs_walshPartialSum_rpow hp a₀ k), add_div, ← one_div, ← mul_div_assoc]
          exact add_le_add (div_le_div_of_nonneg_right
              (setIntegral_origin_abs_walshPartialSum_rpow_le_one hp hp1 hz₀ k) (by positivity))
            (div_le_div_of_nonneg_right
              (setIntegral_compl_abs_walshPartialSum_rpow_le hp hz₀ k) (by positivity))
      have hhi_le := (Finset.sum_le_sum hterm_split).trans_eq
        (by rw [Finset.sum_add_distrib, ← Finset.mul_sum])
      have hpart1 : (∑ k ∈ Finset.Icc (2 ^ M + 1) n, ((k : ℝ) ^ (2 - p))⁻¹) /
          Real.log (n : ℝ) ^ (⌊p⌋₊) ≤ A :=
        (div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega,
            (Finset.mem_Icc.mp hk).2⟩) fun _ _ _ ↦ by positivity) hlog_pos.le).trans (hA hn)
      have hpart2 : ((∑ j ∈ Finset.range M, (2 : ℝ) ^ ((p - 1) * ((j + 1 : ℕ) : ℝ))) *
          ∑ k ∈ Finset.Icc (2 ^ M + 1) n,
            |walshFourierCoeff a₀ ((k / 2 ^ M) * 2 ^ M)| ^ p / (k : ℝ) ^ (2 - p)) /
          Real.log (n : ℝ) ^ (⌊p⌋₊) ≤ B * Z := by
        rw [mul_div_right_comm]
        exact mul_le_mul (hB hn hMn) (sum_Icc_walshFourierCoeff_rpow_div_le hp hp1 hz₀)
          (Finset.sum_nonneg fun _ _ ↦ by positivity) hB_pos.le
      exact (div_le_div_of_nonneg_right hhi_le hlog_pos.le).trans
        (by rw [add_div]; exact add_le_add hpart1 hpart2)

/-! ### 4. Simon's $H_p(G)$ ($0 < p \le 1$) and $H_1(G)$ Strong Partial-Sum Inequalities -/

private lemma ennreal_sum_tsum {ι : Type*} (s : Finset ℕ) (f : ℕ → ι → ℝ≥0∞) :
    ∑ k ∈ s, ∑' i, f k i = ∑' i, ∑ k ∈ s, f k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => simp_rw [Finset.sum_insert hat]; rw [ih, tsum_add]

private lemma eLpNorm_partialSum_rpow_eq_lintegral {p : ℝ} (hp : 0 < p)
    (F : DyadicMartingale) (k : ℕ) :
    eLpNorm (F.partialSum k) (ENNReal.ofReal p) cantorMeasure ^ p =
      ∫⁻ x, ‖F.partialSum k x‖ₑ ^ p ∂cantorMeasure := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top (F.measurable_partialSum k).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

/-- At $n = 1$, the first Walsh–Fourier partial sum $S_1 F = F_0$ satisfies
$\|S_1 F\|_{L^p(G, \mu)} \le \|F\|_{H_p}$ for every $p \in \mathbb{R}$. -/
theorem eLpNorm_partialSum_one_le_hardyENNorm (p : ℝ) (F : DyadicMartingale) :
    eLpNorm (F.partialSum 1) (ENNReal.ofReal p) cantorMeasure ≤ F.hardyENNorm p := by
  rw [show (1 : ℕ) = 2 ^ 0 from rfl, F.partialSum_two_pow 0]
  exact F.eLpNorm_level_le_hardyENNorm p 0

/-- Simon's strong partial-sum inequality on $H_p(G)$ ($0 < p \le 1$): there exists $c > 0$
depending only on $p$ such that for every dyadic martingale $F$ and every $n \ge 2$,
$(\log^{\lfloor p \rfloor} n)^{-1} \sum_{k=1}^n \|S_k F\|_{L^p}^p / k^{2-p} \le c \|F\|_{H_p}^p$. -/
theorem exists_sum_eLpNorm_partialSum_le_hardyENNorm {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ∃ c > 0, ∀ (F : DyadicMartingale) (n : ℕ), 2 ≤ n →
      (∑ k ∈ Finset.Icc 1 n,
          eLpNorm (F.partialSum k) (ENNReal.ofReal p) cantorMeasure ^ p /
            ENNReal.ofReal ((k : ℝ) ^ (2 - p))) /
        ENNReal.ofReal (Real.log (n : ℝ) ^ (⌊p⌋₊)) ≤
      ENNReal.ofReal c * F.hardyENNorm p ^ p := by
  obtain ⟨K, hK_pos, hK⟩ := exists_atom_weighted_partialSum_bound hp hp1
  obtain ⟨C_p, hC_p_pos, hex⟩ :=
    MeasureTheory.DyadicMartingale.exists_atomic_decomp_of_memHardy hp hp1
  let c := K * C_p
  have hc_pos : 0 < c := mul_pos hK_pos hC_p_pos
  refine ⟨c, hc_pos, fun F n hn ↦ ?_⟩
  by_cases hF : F.MemHardy p
  · obtain ⟨a, μ_seq, ha, hμ, hsum, hbound⟩ := hex F hF
    have hlog_pos := log_natCast_pow_pos p hn
    have hterm_le : ∀ k ∈ Finset.Icc 1 n,
        eLpNorm (F.partialSum k) (ENNReal.ofReal p) cantorMeasure ^ p /
          ENNReal.ofReal ((k : ℝ) ^ (2 - p)) ≤
        ∑' i, ENNReal.ofReal (|μ_seq i| ^ p) *
          ENNReal.ofReal ((∫ x, |walshPartialSum k (a i) x| ^ p ∂cantorMeasure) /
            (k : ℝ) ^ (2 - p)) := fun k hk ↦ by
      have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
      rw [eLpNorm_partialSum_rpow_eq_lintegral hp F k, div_eq_mul_inv]
      refine (mul_le_mul_of_nonneg_right
        (lintegral_partialSum_rpow_le_of_atomic hp hp1 ha hμ hsum k) zero_le).trans_eq ?_
      rw [← ENNReal.tsum_mul_right]; exact tsum_congr fun i ↦ by
        have ha_eq := lintegral_partialSum_rpow_eq_ofReal hp (DyadicMartingale.regular (a i)) k
        rw [DyadicMartingale.partialSum_regular] at ha_eq
        rw [ha_eq, mul_assoc, ← div_eq_mul_inv,
          ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hk_pos _)]
    have hatom_i : ∀ i, (∑ k ∈ Finset.Icc 1 n,
          ENNReal.ofReal ((∫ x, |walshPartialSum k (a i) x| ^ p ∂cantorMeasure) /
            (k : ℝ) ^ (2 - p))) / ENNReal.ofReal (Real.log (n : ℝ) ^ (⌊p⌋₊)) ≤
        ENNReal.ofReal K := fun i ↦ by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦
        div_nonneg (integral_nonneg fun _ ↦ by positivity) (by positivity)),
        ← ENNReal.ofReal_div_of_pos hlog_pos]
      exact ENNReal.ofReal_le_ofReal (hK (ha i) hn)
    have hF_nn : 0 ≤ F.hardyNorm p := by rw [DyadicMartingale.hardyNorm_def]; positivity
    calc (∑ k ∈ Finset.Icc 1 n,
            eLpNorm (F.partialSum k) (ENNReal.ofReal p) cantorMeasure ^ p /
              ENNReal.ofReal ((k : ℝ) ^ (2 - p))) /
          ENNReal.ofReal (Real.log (n : ℝ) ^ (⌊p⌋₊))
        ≤ (∑ k ∈ Finset.Icc 1 n, ∑' i, ENNReal.ofReal (|μ_seq i| ^ p) *
            ENNReal.ofReal ((∫ x, |walshPartialSum k (a i) x| ^ p ∂cantorMeasure) /
              (k : ℝ) ^ (2 - p))) * (ENNReal.ofReal (Real.log (n : ℝ) ^ (⌊p⌋₊)))⁻¹ := by
          rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum hterm_le) zero_le
      _ = ∑' i, ENNReal.ofReal (|μ_seq i| ^ p) *
            ((∑ k ∈ Finset.Icc 1 n,
              ENNReal.ofReal ((∫ x, |walshPartialSum k (a i) x| ^ p ∂cantorMeasure) /
                (k : ℝ) ^ (2 - p))) / ENNReal.ofReal (Real.log (n : ℝ) ^ (⌊p⌋₊))) := by
          rw [ennreal_sum_tsum, ← ENNReal.tsum_mul_right]
          exact tsum_congr fun i ↦ by rw [← Finset.mul_sum, mul_assoc, ← div_eq_mul_inv]
      _ ≤ ∑' i, ENNReal.ofReal (|μ_seq i| ^ p) * ENNReal.ofReal K :=
          tsum_le_tsum fun i ↦ mul_le_mul_of_nonneg_left (hatom_i i) zero_le
      _ = ENNReal.ofReal K * ENNReal.ofReal (∑' i, |μ_seq i| ^ p) := by
          rw [ENNReal.tsum_mul_right, mul_comm,
            ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hμ]
      _ ≤ ENNReal.ofReal K * ENNReal.ofReal (C_p * F.hardyNorm p ^ p) :=
          mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hbound) zero_le
      _ = ENNReal.ofReal c * F.hardyENNorm p ^ p := by
          rw [← ENNReal.ofReal_mul hK_pos.le, ← mul_assoc K C_p,
            ENNReal.ofReal_mul hc_pos.le, ← ENNReal.ofReal_rpow_of_nonneg hF_nn hp.le,
            F.ofReal_hardyNorm hF]
  · have htop : F.hardyENNorm p = ⊤ := top_le_iff.mp (not_lt.mp (mt (F.memHardy_iff p).mpr hF))
    rw [htop, ENNReal.top_rpow_of_pos hp, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne']
    exact le_top

/-- Simon's strong partial-sum inequality on $H_p(G)$ ($0 < p \le 1$) in real Bochner-integral form:
there exists $c > 0$ depending only on $p$ such that for all $F \in H_p(G)$ and $n \ge 2$,
$(\log^{\lfloor p \rfloor} n)^{-1} \sum_{k=1}^n k^{-(2-p)} \int_G |S_k F|^p \, d\mu \le
c \|F\|_{H_p}^p$. -/
theorem exists_sum_integral_abs_partialSum_le_hardyNorm {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ∃ c > 0, ∀ (F : DyadicMartingale), F.MemHardy p → ∀ (n : ℕ), 2 ≤ n →
      (∑ k ∈ Finset.Icc 1 n,
          (∫ x, |F.partialSum k x| ^ p ∂cantorMeasure) / (k : ℝ) ^ (2 - p)) /
        Real.log (n : ℝ) ^ (⌊p⌋₊) ≤
      c * F.hardyNorm p ^ p := by
  obtain ⟨c, hc_pos, hc⟩ := exists_sum_eLpNorm_partialSum_le_hardyENNorm hp hp1
  refine ⟨c, hc_pos, fun F hF n hn ↦ ?_⟩
  have hle := hc F n hn
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      eLpNorm (F.partialSum k) (ENNReal.ofReal p) cantorMeasure ^ p /
        ENNReal.ofReal ((k : ℝ) ^ (2 - p)) =
      ENNReal.ofReal ((∫ x, |F.partialSum k x| ^ p ∂cantorMeasure) / (k : ℝ) ^ (2 - p)) :=
    fun k hk ↦ by
      have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
      rw [eLpNorm_partialSum_rpow_eq_lintegral hp F k,
        lintegral_partialSum_rpow_eq_ofReal hp F k,
        ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hk_pos _)]
  have hF_nn : 0 ≤ F.hardyNorm p := by rw [DyadicMartingale.hardyNorm_def]; positivity
  rw [Finset.sum_congr rfl hterm,
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦
      div_nonneg (integral_nonneg fun _ ↦ by positivity) (by positivity)),
    ← ENNReal.ofReal_div_of_pos (log_natCast_pow_pos p hn), ← F.ofReal_hardyNorm hF,
    ENNReal.ofReal_rpow_of_nonneg hF_nn hp.le, ← ENNReal.ofReal_mul hc_pos.le] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc_pos.le (by positivity))).mp hle

/-- Simon's strong partial-sum inequality on $H_1(G)$: there exists an absolute constant $c > 0$
such that for every dyadic martingale $F$ and every $n \ge 2$,
$(\log n)^{-1} \sum_{k=1}^n \|S_k F\|_{L^1} / k \le c \|F\|_{H_1}$. -/
theorem exists_sum_eLpNorm_partialSum_one_le_hardyENNorm :
    ∃ c > 0, ∀ (F : DyadicMartingale) (n : ℕ), 2 ≤ n →
      (∑ k ∈ Finset.Icc 1 n,
          eLpNorm (F.partialSum k) 1 cantorMeasure / ENNReal.ofReal (k : ℝ)) /
        ENNReal.ofReal (Real.log (n : ℝ)) ≤
      ENNReal.ofReal c * F.hardyENNorm 1 := by
  obtain ⟨c, hc_pos, hc⟩ := exists_sum_eLpNorm_partialSum_le_hardyENNorm zero_lt_one le_rfl
  refine ⟨c, hc_pos, fun F n hn ↦ ?_⟩
  simpa [Nat.floor_one, show (2 : ℝ) - 1 = 1 by norm_num] using hc F n hn

/-- Simon's strong partial-sum inequality on $H_1(G)$ in real Bochner-integral form: there exists an
absolute constant $c > 0$ such that for every $F \in H_1(G)$ and every $n \ge 2$,
$(\log n)^{-1} \sum_{k=1}^n k^{-1} \int_G |S_k F| \, d\mu \le c \|F\|_{H_1}$. -/
theorem exists_sum_integral_abs_partialSum_one_le_hardyNorm :
    ∃ c > 0, ∀ (F : DyadicMartingale), F.MemHardy 1 → ∀ (n : ℕ), 2 ≤ n →
      (∑ k ∈ Finset.Icc 1 n,
          (∫ x, |F.partialSum k x| ∂cantorMeasure) / (k : ℝ)) /
        Real.log (n : ℝ) ≤
      c * F.hardyNorm 1 := by
  obtain ⟨c, hc_pos, hc⟩ := exists_sum_integral_abs_partialSum_le_hardyNorm zero_lt_one le_rfl
  refine ⟨c, hc_pos, fun F hF n hn ↦ ?_⟩
  simpa [Nat.floor_one, show (2 : ℝ) - 1 = 1 by norm_num] using hc F hF n hn

end DyadicMartingale

end Papers.arxiv_1410_7636
