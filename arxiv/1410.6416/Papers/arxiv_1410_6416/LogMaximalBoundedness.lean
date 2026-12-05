module

public import Papers.arxiv_1410_6416.FejerEstimates

/-!
# Boundedness of the Logarithmic Maximal Vilenkin--Fej\'er Operator (`arXiv:1410.6416v1`)

This module establishes left translation invariance and uniform $L^\infty \to L^\infty$ bounds
for the logarithmic maximal Vilenkin--Fej\'er operator
$\widetilde{\sigma}^* f = \sup_{n \ge 1} |\sigma_n f| / \log^2(n + 1)$, proves the uniform
$L^{1/2}$ tail estimate on Vilenkin $(1/2)$-atoms, derives $H_{1/2}(G_m) \to L_{1/2}(G_m)$
boundedness of $\widetilde{\sigma}^*$ on every bounded Vilenkin group via Weisz's criterion, and
provides non-vacuity witnesses on arbitrary and non-constant bounded Vilenkin radices.

## Main declarations

* `Papers.«arxiv-1410.6416».fejerMean_translate`,
  `Papers.«arxiv-1410.6416».logFejerMax_translate`,
  `Papers.«arxiv-1410.6416».logFejerMax_le_of_bound`: translation invariance of $\sigma_n$ and
  $\widetilde{\sigma}^*$, together with the uniform $L^\infty \to L^\infty$ bound
  $\widetilde{\sigma}^* h(x) \le (\mathrm{fejerL1Const}\, M / (\log 2)^2) B$ for bounded
  measurable $h$.
* `Papers.«arxiv-1410.6416».lintegral_logFejerMax_atom_tail_le`: uniform $L^{1/2}$ tail bound
  $\int_{(I_N(x_0))^c} (\widetilde{\sigma}^* a)^{1/2} \, d\mu \le c_{\mathrm{tail}}$ over all
  Vilenkin $(1/2)$-atoms $a$ on arbitrary cylinders $I_N(x_0)$.
* `Papers.«arxiv-1410.6416».theorem_1_lintegral`,
  `Papers.«arxiv-1410.6416».theorem_1`: boundedness of $\widetilde{\sigma}^*$ from
  $H_{1/2}(G_m)$ into $L_{1/2}(G_m)$ in both `lintegral` and $L_{1/2}$-quasinorm forms for every
  bounded Vilenkin radix $m$.
* `Papers.«arxiv-1410.6416».theorem_1_nonvacuous`,
  `Papers.«arxiv-1410.6416».theorem_1_nonvacuous_altTwoThree`: non-vacuity witnesses showing that
  the partial-sum martingale of $\psi_1$ lies in $H_{1/2}(G_m)$ with strictly positive $H_{1/2}$
  norm and strictly positive $L^{1/2}$ integral of $\widetilde{\sigma}^* f$, both for arbitrary
  Vilenkin radices and for the non-constant alternating bounded radix $(2, 3, 2, 3, \dots)$.

## Source correspondence

* George Tephnadze, *On The maximal operators of Vilenkin-Fej\'er means*, `arXiv:1410.6416v1`,
  *Turk. J. Math.* **37** (2013), 308--318:
  * Section 3, Theorem 1 and Section 5, Proof of Theorem 1 (Eq. (13)):
    * $L^\infty \to L^\infty$ boundedness of $\widetilde{\sigma}^*$:
      `Papers.«arxiv-1410.6416».logFejerMax_le_of_bound`.
    * Atom translation reduction and $(1/2)$-atom tail integral estimate:
      `Papers.«arxiv-1410.6416».fejerMean_translate`,
      `Papers.«arxiv-1410.6416».logFejerMax_translate`,
      `Papers.«arxiv-1410.6416».lintegral_logFejerMax_atom_tail_le`.
    * $H_{1/2}(G_m) \to L_{1/2}(G_m)$ boundedness of $\widetilde{\sigma}^*$:
      `Papers.«arxiv-1410.6416».theorem_1_lintegral`, `Papers.«arxiv-1410.6416».theorem_1`,
      `Papers.«arxiv-1410.6416».theorem_1_nonvacuous`,
      `Papers.«arxiv-1410.6416».theorem_1_nonvacuous_altTwoThree`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter Finset MeasureTheory Set Vilenkin PaperLib.Vilenkin
open scoped BigOperators ENNReal Real

namespace Papers.arxiv_1410_6416

private lemma hm_pos {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (k : ℕ) : 0 < m k :=
  lt_of_lt_of_le (by omega) (hm k)

/-! ### 1. Translation Invariance and Uniform `L^∞` Bounds -/

private lemma integrable_add_left_haarMeasure {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {f : Vilenkin.Group m → ℂ} (hf : Integrable f (haarMeasure m hm)) (x₀ : Vilenkin.Group m) :
    Integrable (fun y ↦ f (x₀ + y)) (haarMeasure m hm) := by
  have := isAddLeftInvariant_haarMeasure m hm
  exact hf.comp_add_left x₀

/-- Left translation invariance of the Vilenkin--Fej\'er means:
`σ_n f x = σ_n (fun y ↦ f (x₀ + y)) (x - x₀)` for every integrable `f`. -/
theorem fejerMean_translate {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ)
    {f : Vilenkin.Group m → ℂ} (hf : Integrable f (haarMeasure m hm))
    (x₀ x : Vilenkin.Group m) :
    fejerMean m hm n f x = fejerMean m hm n (fun y ↦ f (x₀ + y)) (x - x₀) := by
  have hf_trans := integrable_add_left_haarMeasure hm hf x₀
  rw [fejerMean_eq_integral_fejerMeanKernel hm n hf x,
    fejerMean_eq_integral_fejerMeanKernel hm n hf_trans (x - x₀)]
  have hrew : ∀ y, f (x₀ + y) * fejerMeanKernel m n ((x - x₀) - y) =
      (fun t ↦ f t * fejerMeanKernel m n (x - t)) (x₀ + y) := fun y ↦ by
    dsimp only
    rw [sub_add_eq_sub_sub]
  simp_rw [hrew]
  exact (integral_add_left_eq_self hm (fun t ↦ f t * fejerMeanKernel m n (x - t)) x₀).symm

/-- Left translation invariance of the logarithmic maximal Vilenkin--Fej\'er operator:
`σ̃^* a x = σ̃^* (fun y ↦ a (x₀ + y)) (x - x₀)` for every integrable `a`. -/
theorem logFejerMax_translate {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {a : Vilenkin.Group m → ℂ} (ha : Integrable a (haarMeasure m hm))
    (x₀ x : Vilenkin.Group m) :
    logFejerMax m hm a x = logFejerMax m hm (fun y ↦ a (x₀ + y)) (x - x₀) := by
  rw [logFejerMax_def, logFejerMax_def]
  refine iSup_congr fun n ↦ ?_
  rw [fejerMean_translate hm n ha x₀ x]

/-- Uniform `L^∞ → L^∞` bound for the logarithmic maximal Vilenkin--Fej\'er operator: for any
measurable `h` satisfying `‖h t‖ ≤ B` everywhere and any Vilenkin radix bounded by `M`,
`logFejerMax m hm h x ≤ ENNReal.ofReal ((fejerL1Const M / (Real.log 2) ^ 2) * B)`. -/
theorem logFejerMax_le_of_bound {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {M : ℕ} (hM : ∀ k, m k ≤ M) {h : Vilenkin.Group m → ℂ} (hh : Measurable h)
    {B : ℝ} (hB : ∀ t, ‖h t‖ ≤ B) (x : Vilenkin.Group m) :
    logFejerMax m hm h x ≤
      ENNReal.ofReal ((fejerL1Const M / (Real.log 2) ^ 2) * B) := by
  have := isProbabilityMeasure_haarMeasure m hm
  have hh_int : Integrable h (haarMeasure m hm) :=
    Integrable.of_bound hh.aestronglyMeasurable B (ae_of_all _ hB)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB_nn : 0 ≤ B := (norm_nonneg (h 0)).trans (hB 0)
  have hC_nn : 0 ≤ fejerL1Const M := fejerL1Const_nonneg M
  rw [logFejerMax_def]
  refine iSup_le fun n ↦ ?_
  have hn2 : (2 : ℝ) ≤ (n : ℝ) + 1 := by
    have hn1 : 1 ≤ (n : ℕ) := n.pos
    exact_mod_cast (by omega : 2 ≤ (n : ℕ) + 1)
  have hlog_le : Real.log 2 ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log (by norm_num) hn2
  have hlogn_pos : 0 < (Real.log ((n : ℝ) + 1)) ^ 2 := sq_pos_of_pos (hlog2_pos.trans_le hlog_le)
  have hsq_le : (Real.log 2) ^ 2 ≤ (Real.log ((n : ℝ) + 1)) ^ 2 := by gcongr
  have hmean := norm_fejerMean_le_of_bound hm hM (n : ℕ) hh_int hB x
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ← ENNReal.ofReal_div_of_pos hlogn_pos]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ‖fejerMean m hm n h x‖ / (Real.log ((n : ℝ) + 1)) ^ 2
      ≤ (fejerL1Const M * B) / (Real.log ((n : ℝ) + 1)) ^ 2 := by gcongr
    _ ≤ (fejerL1Const M * B) / (Real.log 2) ^ 2 :=
        div_le_div_of_nonneg_left (mul_nonneg hC_nn hB_nn) (sq_pos_of_pos hlog2_pos) hsq_le
    _ = (fejerL1Const M / (Real.log 2) ^ 2) * B := by ring

/-! ### 2. Uniform `(1/2)`-Atom Tail Estimate -/

private lemma two_pow_mul_radix_le' {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (a k : ℕ) :
    2 ^ k * radix m a ≤ radix m (a + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ← Nat.add_assoc, radix_succ]
    exact Nat.mul_le_mul (hm _) ih

private lemma sum_range_geom_three_fourths_le (n : ℕ) :
    ∑ k ∈ Finset.range n, (3 / 4 : ℝ) ^ k ≤ 4 := by
  have hex : ∑ k ∈ Finset.range n, (3 / 4 : ℝ) ^ k = 4 - 4 * (3 / 4 : ℝ) ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [hex]
  linarith [show 0 ≤ 4 * (3 / 4 : ℝ) ^ n by positivity]

private lemma sqrt_half_pow_le (d : ℕ) :
    Real.sqrt ((1 / 2 : ℝ) ^ d) ≤ (3 / 4 : ℝ) ^ d := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [← pow_mul, mul_comm d 2, pow_mul]
  have h12 : (1 / 2 : ℝ) ≤ (3 / 4 : ℝ) ^ 2 := by norm_num
  gcongr

private lemma setLIntegral_union_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t)
    {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in s ∪ t, f x ∂μ ≤ ∫⁻ x in s, f x ∂μ + ∫⁻ x in t, f x ∂μ := by
  rw [← lintegral_indicator (hs.union ht), ← lintegral_indicator hs,
    ← lintegral_indicator ht, ← lintegral_add_left (hf.indicator hs)]
  refine lintegral_mono fun x ↦ ?_
  by_cases hxs : x ∈ s
  · simp [hxs]
  · by_cases hxt : x ∈ t
    · simp [hxs, hxt]
    · simp [hxs, hxt]

private lemma setLIntegral_biUnion_finset_le {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (A : ι → Set α) (hA : ∀ i ∈ s, MeasurableSet (A i))
    {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in ⋃ i ∈ s, A i, f x ∂μ ≤ ∑ i ∈ s, ∫⁻ x in A i, f x ∂μ := by
  have hU : MeasurableSet (⋃ i ∈ s, A i) := Finset.measurableSet_biUnion s hA
  rw [← lintegral_indicator hU,
    show ∑ i ∈ s, ∫⁻ x in A i, f x ∂μ = ∑ i ∈ s, ∫⁻ x, (A i).indicator f x ∂μ from
      Finset.sum_congr rfl fun i hi ↦ (lintegral_indicator (hA i hi) f).symm,
    ← lintegral_finsetSum _ fun i hi ↦ hf.indicator (hA i hi)]
  refine lintegral_mono fun x ↦ ?_
  by_cases hx : x ∈ ⋃ i ∈ s, A i
  · obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
    rw [Set.indicator_of_mem hx, ← Set.indicator_of_mem hxi f]
    exact Finset.single_le_sum (f := fun j ↦ (A j).indicator f x) (fun _ _ ↦ bot_le) hi
  · rw [Set.indicator_of_notMem hx]
    exact bot_le

private lemma logFejerMax_le_of_mem_offZeroBlock {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {c4 : ℝ} (hc4 : 0 < c4)
    (h4 : ∀ {N k l n : ℕ} {x : Vilenkin.Group m},
      k < l → l ≤ N → radix m N ≤ n → x ∈ offZeroBlock m N k l →
      ∫ t in zeroCylinder m N, ‖fejerMeanKernel m n (x - t)‖ ∂(haarMeasure m hm) ≤
        c4 * (radix m l : ℝ) * (radix m k : ℝ) / ((radix m N : ℝ) ^ 2))
    {N k l : ℕ} (hN : 1 ≤ N) (hkl : k < l) (hlN : l ≤ N) {a₀ : Vilenkin.Group m → ℂ}
    (ha₀ : IsMartingaleAtomOn m hm (1 / 2) N 0 a₀) {y : Vilenkin.Group m}
    (hy : y ∈ offZeroBlock m N k l) :
    (logFejerMax m hm a₀ y) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal ((Real.sqrt c4 / ((N : ℝ) * Real.log 2)) *
        Real.sqrt ((radix m l : ℝ) * (radix m k : ℝ))) := by
  have := isProbabilityMeasure_haarMeasure m hm
  obtain ⟨_, ha₀_supp, _, ha₀_mean⟩ := isMartingaleAtomOn_iff.mp ha₀
  have ha₀_supp' : ∀ t, t ∉ zeroCylinder m N → a₀ t = 0 := fun t ht ↦
    ha₀_supp t (by simpa [zeroCylinder_def] using ht)
  have ha₀_mean' : ∫ t in zeroCylinder m N, a₀ t ∂(haarMeasure m hm) = 0 := by
    simpa [zeroCylinder_def] using ha₀_mean
  have ha₀_int : Integrable a₀ (haarMeasure m hm) := integrable_of_isMartingaleAtomOn ha₀
  have ha₀_bd : ∀ t, ‖a₀ t‖ ≤ (radix m N : ℝ) ^ 2 := fun t ↦ by
    have hbd := norm_le_of_isMartingaleAtomOn ha₀ t
    rwa [show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num, Real.rpow_two] at hbd
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNlog_pos : 0 < (N : ℝ) * Real.log 2 := mul_pos hN_pos hlog2_pos
  have hMN_pos : (0 : ℝ) < (radix m N : ℝ) := Nat.cast_pos.mpr (radix_pos (hm_pos hm) N)
  have hmain : logFejerMax m hm a₀ y ≤
      ENNReal.ofReal (c4 * (radix m l : ℝ) * (radix m k : ℝ) /
        ((N : ℝ) * Real.log 2) ^ 2) := by
    rw [logFejerMax_def]
    refine iSup_le fun n ↦ ?_
    by_cases hn : (n : ℕ) ≤ radix m N
    · rw [fejerMean_eq_zero_of_subset_zeroCylinder hm ha₀_supp' ha₀_mean' hn y]
      simp
    · push Not at hn
      have hNn : radix m N ≤ (n : ℕ) := hn.le
      have h2N_lt : (2 : ℝ) ^ N < (n : ℝ) + 1 := by
        have hnat : 2 ^ N < (n : ℕ) + 1 :=
          (two_pow_le_radix hm N).trans_lt (Nat.lt_succ_of_lt hn)
        exact_mod_cast hnat
      have hlog_ge : (N : ℝ) * Real.log 2 ≤ Real.log ((n : ℝ) + 1) := by
        calc (N : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ N) := (Real.log_pow 2 N).symm
          _ ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log (by positivity) h2N_lt.le
      have hlogn_pos : 0 < (Real.log ((n : ℝ) + 1)) ^ 2 :=
        sq_pos_of_pos (hNlog_pos.trans_le hlog_ge)
      have hlog_sq : ((N : ℝ) * Real.log 2) ^ 2 ≤ (Real.log ((n : ℝ) + 1)) ^ 2 := by gcongr
      have hm_sub : Measurable (fun t : Vilenkin.Group m ↦ fejerMeanKernel m n (y - t)) := by
        have heq : (fun t : Vilenkin.Group m ↦ fejerMeanKernel m n (y - t)) =
            fejerMeanKernel m n ∘ (fun t ↦ y + (-t)) := by
          ext t; rw [Function.comp_apply, sub_eq_add_neg]
        rw [heq]
        exact (measurable_fejerMeanKernel m n).comp ((measurable_const_add y).comp measurable_neg)
      have hint_prod : Integrable (fun t ↦ a₀ t * fejerMeanKernel m n (y - t))
          (haarMeasure m hm) :=
        ha₀_int.mul_bdd (c := (n : ℝ)) hm_sub.aestronglyMeasurable
          (Filter.Eventually.of_forall fun t ↦ norm_fejerMeanKernel_le m n (y - t))
      have hint_ker : Integrable (fun t ↦ ‖fejerMeanKernel m n (y - t)‖) (haarMeasure m hm) :=
        Integrable.of_bound hm_sub.norm.aestronglyMeasurable (n : ℝ)
          (ae_of_all _ fun t ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            exact norm_fejerMeanKernel_le m n (y - t))
      have hrew : (fun t ↦ a₀ t * fejerMeanKernel m n (y - t)) =
          (zeroCylinder m N).indicator (fun t ↦ a₀ t * fejerMeanKernel m n (y - t)) := by
        ext t
        by_cases ht : t ∈ zeroCylinder m N
        · rw [Set.indicator_of_mem ht]
        · rw [Set.indicator_of_notMem ht, ha₀_supp' t ht, zero_mul]
      have hmean_le : ‖fejerMean m hm n a₀ y‖ ≤
          c4 * (radix m l : ℝ) * (radix m k : ℝ) := by
        rw [fejerMean_eq_integral_fejerMeanKernel hm n ha₀_int y, hrew,
          integral_indicator (measurableSet_zeroCylinder m N)]
        have hmono := setIntegral_mono_on hint_prod.norm.integrableOn
          (hint_ker.const_mul ((radix m N : ℝ) ^ 2)).integrableOn
          (measurableSet_zeroCylinder m N) fun t _ ↦ by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (ha₀_bd t) (norm_nonneg _)
        rw [integral_const_mul] at hmono
        have hker4 := h4 hkl hlN hNn hy
        calc ‖∫ t in zeroCylinder m N, a₀ t * fejerMeanKernel m n (y - t)
                ∂(haarMeasure m hm)‖
            ≤ ∫ t in zeroCylinder m N,
                ‖a₀ t * fejerMeanKernel m n (y - t)‖ ∂(haarMeasure m hm) :=
              norm_integral_le_integral_norm _
          _ ≤ (radix m N : ℝ) ^ 2 *
                ∫ t in zeroCylinder m N, ‖fejerMeanKernel m n (y - t)‖ ∂(haarMeasure m hm) := hmono
          _ ≤ (radix m N : ℝ) ^ 2 *
                (c4 * (radix m l : ℝ) * (radix m k : ℝ) / ((radix m N : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left hker4 (by positivity)
          _ = c4 * (radix m l : ℝ) * (radix m k : ℝ) := by field_simp [hMN_pos.ne']
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ← ENNReal.ofReal_div_of_pos hlogn_pos]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖fejerMean m hm n a₀ y‖ / (Real.log ((n : ℝ) + 1)) ^ 2
          ≤ (c4 * (radix m l : ℝ) * (radix m k : ℝ)) / (Real.log ((n : ℝ) + 1)) ^ 2 := by gcongr
        _ ≤ c4 * (radix m l : ℝ) * (radix m k : ℝ) / ((N : ℝ) * Real.log 2) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hNlog_pos) hlog_sq
  refine (ENNReal.rpow_le_rpow hmain (by norm_num)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow]
  congr 1
  rw [Real.sqrt_div (by positivity), Real.sqrt_sq hNlog_pos.le,
    mul_assoc c4, Real.sqrt_mul hc4.le]
  ring

private lemma lintegral_zero_atom_offZeroBlock_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {M : ℕ} (hM : ∀ j, m j ≤ M) {c4 : ℝ} (hc4 : 0 < c4)
    (h4 : ∀ {N k l n : ℕ} {x : Vilenkin.Group m},
      k < l → l ≤ N → radix m N ≤ n → x ∈ offZeroBlock m N k l →
      ∫ t in zeroCylinder m N, ‖fejerMeanKernel m n (x - t)‖ ∂(haarMeasure m hm) ≤
        c4 * (radix m l : ℝ) * (radix m k : ℝ) / ((radix m N : ℝ) ^ 2))
    {N k l : ℕ} (hN : 1 ≤ N) (hkl : k < l) (hlN : l ≤ N) {a₀ : Vilenkin.Group m → ℂ}
    (ha₀ : IsMartingaleAtomOn m hm (1 / 2) N 0 a₀) :
    ∫⁻ y in offZeroBlock m N k l,
        (logFejerMax m hm a₀ y) ^ (1 / 2 : ℝ) ∂(haarMeasure m hm) ≤
      ENNReal.ofReal ((M : ℝ) * Real.sqrt c4 / ((N : ℝ) * Real.log 2) * (3 / 4 : ℝ) ^ (l - k)) := by
  have hMl_pos : (0 : ℝ) < (radix m l : ℝ) := Nat.cast_pos.mpr (radix_pos (hm_pos hm) l)
  have hmeas_block : haarMeasure m hm (offZeroBlock m N k l) ≤
      ENNReal.ofReal (M : ℝ) * ENNReal.ofReal ((radix m l : ℝ)⁻¹) := by
    have hle : haarMeasure m hm (offZeroBlock m N k l) ≤
        (m k : ℝ≥0∞) * (radix m l : ℝ≥0∞)⁻¹ := by
      rcases eq_or_lt_of_le hlN with rfl | hlt
      · exact haarMeasure_offZeroBlock_eq_le hm hkl
      · exact haarMeasure_offZeroBlock_lt_le hm hkl hlt
    refine hle.trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hMl_pos]
    gcongr
    exact Nat.cast_le.mpr (hM k)
  have hpow_nat : 2 ^ (l - k) * radix m k ≤ radix m l := by
    simpa [Nat.add_sub_cancel' hkl.le] using two_pow_mul_radix_le' hm k (l - k)
  have hratio : (radix m k : ℝ) / (radix m l : ℝ) ≤ (1 / 2 : ℝ) ^ (l - k) := by
    have hcast : (2 : ℝ) ^ (l - k) * (radix m k : ℝ) ≤ (radix m l : ℝ) := by
      exact_mod_cast hpow_nat
    rw [div_le_iff₀ hMl_pos, one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  have hsqrt_le : Real.sqrt ((radix m l : ℝ) * (radix m k : ℝ)) /
      (radix m l : ℝ) ≤ (3 / 4 : ℝ) ^ (l - k) := by
    have heq : Real.sqrt ((radix m l : ℝ) * (radix m k : ℝ)) / (radix m l : ℝ) =
        Real.sqrt ((radix m k : ℝ) / (radix m l : ℝ)) := by
      calc Real.sqrt ((radix m l : ℝ) * (radix m k : ℝ)) / (radix m l : ℝ)
          = Real.sqrt ((radix m l : ℝ) * (radix m k : ℝ)) /
              Real.sqrt ((radix m l : ℝ) ^ 2) := by rw [Real.sqrt_sq hMl_pos.le]
        _ = Real.sqrt (((radix m l : ℝ) * (radix m k : ℝ)) /
              (radix m l : ℝ) ^ 2) := (Real.sqrt_div (by positivity) _).symm
        _ = Real.sqrt ((radix m k : ℝ) / (radix m l : ℝ)) := by
            congr 1; field_simp [hMl_pos.ne']
    rw [heq]
    exact (Real.sqrt_le_sqrt hratio).trans (sqrt_half_pow_le (l - k))
  calc ∫⁻ y in offZeroBlock m N k l,
          (logFejerMax m hm a₀ y) ^ (1 / 2 : ℝ) ∂(haarMeasure m hm)
      ≤ ∫⁻ _ in offZeroBlock m N k l,
          ENNReal.ofReal ((Real.sqrt c4 / ((N : ℝ) * Real.log 2)) *
            Real.sqrt ((radix m l : ℝ) * (radix m k : ℝ))) ∂(haarMeasure m hm) :=
        setLIntegral_mono' (measurableSet_offZeroBlock m N k l) fun y hy ↦
          logFejerMax_le_of_mem_offZeroBlock hm hc4 h4 hN hkl hlN ha₀ hy
    _ = ENNReal.ofReal ((Real.sqrt c4 / ((N : ℝ) * Real.log 2)) *
          Real.sqrt ((radix m l : ℝ) * (radix m k : ℝ))) *
          haarMeasure m hm (offZeroBlock m N k l) := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal ((Real.sqrt c4 / ((N : ℝ) * Real.log 2)) *
          Real.sqrt ((radix m l : ℝ) * (radix m k : ℝ))) *
          (ENNReal.ofReal (M : ℝ) * ENNReal.ofReal ((radix m l : ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_left hmeas_block bot_le
    _ = ENNReal.ofReal ((M : ℝ) * Real.sqrt c4 / ((N : ℝ) * Real.log 2) *
          (Real.sqrt ((radix m l : ℝ) * (radix m k : ℝ)) / (radix m l : ℝ))) := by
        rw [← ENNReal.ofReal_mul (Nat.cast_nonneg M), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal ((M : ℝ) * Real.sqrt c4 / ((N : ℝ) * Real.log 2) * (3 / 4 : ℝ) ^ (l - k)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsqrt_le (by positivity))

private lemma lintegral_logFejerMax_zero_atom_tail_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {M : ℕ} (hM : ∀ j, m j ≤ M) {c4 : ℝ} (hc4 : 0 < c4)
    (h4 : ∀ {N k l n : ℕ} {x : Vilenkin.Group m},
      k < l → l ≤ N → radix m N ≤ n → x ∈ offZeroBlock m N k l →
      ∫ t in zeroCylinder m N, ‖fejerMeanKernel m n (x - t)‖ ∂(haarMeasure m hm) ≤
        c4 * (radix m l : ℝ) * (radix m k : ℝ) / ((radix m N : ℝ) ^ 2))
    (N : ℕ) {a₀ : Vilenkin.Group m → ℂ} (ha₀ : IsMartingaleAtomOn m hm (1 / 2) N 0 a₀) :
    ∫⁻ y in (zeroCylinder m N)ᶜ,
        (logFejerMax m hm a₀ y) ^ (1 / 2 : ℝ) ∂(haarMeasure m hm) ≤
      ENNReal.ofReal (8 * (M : ℝ) * Real.sqrt c4 / Real.log 2) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hmeas_fn : Measurable fun y ↦ (logFejerMax m hm a₀ y) ^ (1 / 2 : ℝ) :=
    (measurable_logFejerMax m hm a₀).pow_const _
  let B := fun k l ↦ offZeroBlock m N k l
  have hsplit : ∫⁻ y in (zeroCylinder m N)ᶜ,
        (logFejerMax m hm a₀ y) ^ (1 / 2 : ℝ) ∂(haarMeasure m hm) ≤
      (∑ k ∈ Finset.range (N - 1), ∑ l ∈ Finset.Ico (k + 1) N,
        ∫⁻ y in B k l, (logFejerMax m hm a₀ y) ^ (1 / 2 : ℝ) ∂(haarMeasure m hm)) +
      (∑ k ∈ Finset.range N,
        ∫⁻ y in B k N, (logFejerMax m hm a₀ y) ^ (1 / 2 : ℝ) ∂(haarMeasure m hm)) := by
    rw [eq_2 m N]
    have hmeas_union₁ : MeasurableSet (⋃ k ∈ Finset.range (N - 1),
        ⋃ l ∈ Finset.Ico (k + 1) N, offZeroBlock m N k l) :=
      Finset.measurableSet_biUnion _ fun k _ ↦
        Finset.measurableSet_biUnion _ fun l _ ↦ measurableSet_offZeroBlock m N k l
    have hmeas_union₂ : MeasurableSet (⋃ k ∈ Finset.range N, offZeroBlock m N k N) :=
      Finset.measurableSet_biUnion _ fun k _ ↦ measurableSet_offZeroBlock m N k N
    refine (setLIntegral_union_le _ hmeas_union₁ hmeas_union₂ hmeas_fn).trans
      (add_le_add ?_ ?_)
    · refine (setLIntegral_biUnion_finset_le _ _ _ (fun k _ ↦
        Finset.measurableSet_biUnion _ fun l _ ↦ measurableSet_offZeroBlock m N k l)
        hmeas_fn).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      exact setLIntegral_biUnion_finset_le _ _ _
        (fun l _ ↦ measurableSet_offZeroBlock m N k l) hmeas_fn
    · exact setLIntegral_biUnion_finset_le _ _ _
        (fun k _ ↦ measurableSet_offZeroBlock m N k N) hmeas_fn
  have hint_sum : ∑ k ∈ Finset.range (N - 1), ∑ l ∈ Finset.Ico (k + 1) N,
        ∫⁻ y in B k l, (logFejerMax m hm a₀ y) ^ (1 / 2 : ℝ) ∂(haarMeasure m hm) ≤
      ENNReal.ofReal (4 * (M : ℝ) * Real.sqrt c4 / Real.log 2) := by
    calc _ ≤ ∑ k ∈ Finset.range (N - 1), ∑ l ∈ Finset.Ico (k + 1) N,
          ENNReal.ofReal ((M : ℝ) * Real.sqrt c4 / ((N : ℝ) * Real.log 2) *
            (3 / 4 : ℝ) ^ (l - k)) := by
          refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l hl ↦ ?_
          obtain ⟨hkl, hlN⟩ := Finset.mem_Ico.mp hl
          exact lintegral_zero_atom_offZeroBlock_le hm hM hc4 h4 hN (by omega) hlN.le ha₀
      _ = ∑ k ∈ Finset.range (N - 1), ENNReal.ofReal (∑ l ∈ Finset.Ico (k + 1) N,
            (M : ℝ) * Real.sqrt c4 / ((N : ℝ) * Real.log 2) * (3 / 4 : ℝ) ^ (l - k)) :=
          Finset.sum_congr rfl fun _ _ ↦ (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity).symm
      _ = ENNReal.ofReal (∑ k ∈ Finset.range (N - 1), ∑ l ∈ Finset.Ico (k + 1) N,
            (M : ℝ) * Real.sqrt c4 / ((N : ℝ) * Real.log 2) * (3 / 4 : ℝ) ^ (l - k)) :=
          (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ by positivity).symm
      _ ≤ ENNReal.ofReal (4 * (M : ℝ) * Real.sqrt c4 / Real.log 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hinner : ∀ k ∈ Finset.range (N - 1),
              ∑ l ∈ Finset.Ico (k + 1) N, (M : ℝ) * Real.sqrt c4 / ((N : ℝ) * Real.log 2) *
                (3 / 4 : ℝ) ^ (l - k) ≤
              4 * ((M : ℝ) * Real.sqrt c4 / ((N : ℝ) * Real.log 2)) := fun k _ ↦ by
            rw [← Finset.mul_sum]
            have hgeom : ∑ l ∈ Finset.Ico (k + 1) N, (3 / 4 : ℝ) ^ (l - k) ≤ 4 := by
              have hinj : ∑ l ∈ Finset.Ico (k + 1) N, (3 / 4 : ℝ) ^ (l - k) =
                  ∑ d ∈ (Finset.Ico (k + 1) N).image (fun l ↦ l - k), (3 / 4 : ℝ) ^ d :=
                (Finset.sum_image fun l₁ hl₁ l₂ hl₂ h ↦ by
                  have h1 := (Finset.mem_Ico.mp hl₁).1
                  have h2 := (Finset.mem_Ico.mp hl₂).1
                  omega).symm
              rw [hinj]
              exact (Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦ by
                obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hd
                exact Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hl).2; omega))
                fun _ _ _ ↦ by positivity).trans (sum_range_geom_three_fourths_le N)
            exact (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (mul_comm _ _)
          have houter : ∑ _ ∈ Finset.range (N - 1),
                4 * ((M : ℝ) * Real.sqrt c4 / ((N : ℝ) * Real.log 2)) ≤
              4 * (M : ℝ) * Real.sqrt c4 / Real.log 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N 1)
            calc ((N - 1 : ℕ) : ℝ) * (4 * ((M : ℝ) * Real.sqrt c4 / ((N : ℝ) * Real.log 2)))
                ≤ (N : ℝ) * (4 * ((M : ℝ) * Real.sqrt c4 / ((N : ℝ) * Real.log 2))) := by gcongr
              _ = 4 * (M : ℝ) * Real.sqrt c4 / Real.log 2 := by field_simp [hN_pos.ne']
          exact (Finset.sum_le_sum hinner).trans houter
  have hbdry_sum : ∑ k ∈ Finset.range N,
        ∫⁻ y in B k N, (logFejerMax m hm a₀ y) ^ (1 / 2 : ℝ) ∂(haarMeasure m hm) ≤
      ENNReal.ofReal (4 * (M : ℝ) * Real.sqrt c4 / Real.log 2) := by
    calc _ ≤ ∑ k ∈ Finset.range N,
          ENNReal.ofReal ((M : ℝ) * Real.sqrt c4 / ((N : ℝ) * Real.log 2) *
            (3 / 4 : ℝ) ^ (N - k)) :=
          Finset.sum_le_sum fun k hk ↦
            lintegral_zero_atom_offZeroBlock_le hm hM hc4 h4 hN (Finset.mem_range.mp hk) le_rfl ha₀
      _ = ENNReal.ofReal (∑ k ∈ Finset.range N,
            (M : ℝ) * Real.sqrt c4 / ((N : ℝ) * Real.log 2) * (3 / 4 : ℝ) ^ (N - k)) :=
          (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity).symm
      _ ≤ ENNReal.ofReal (4 * (M : ℝ) * Real.sqrt c4 / Real.log 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Finset.mul_sum]
          have hgeom : ∑ k ∈ Finset.range N, (3 / 4 : ℝ) ^ (N - k) ≤ 4 := by
            have hinj : ∑ k ∈ Finset.range N, (3 / 4 : ℝ) ^ (N - k) =
                ∑ d ∈ (Finset.range N).image (fun k ↦ N - k), (3 / 4 : ℝ) ^ d :=
              (Finset.sum_image fun k₁ hk₁ k₂ hk₂ h ↦ by
                have h1 := Finset.mem_range.mp hk₁
                have h2 := Finset.mem_range.mp hk₂
                omega).symm
            rw [hinj]
            exact (Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦ by
              obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hd
              exact Finset.mem_range.mpr (by omega))
              fun _ _ _ ↦ by positivity).trans (sum_range_geom_three_fourths_le (N + 1))
          have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          calc (M : ℝ) * Real.sqrt c4 / ((N : ℝ) * Real.log 2) *
                ∑ k ∈ Finset.range N, (3 / 4 : ℝ) ^ (N - k)
              ≤ (M : ℝ) * Real.sqrt c4 / ((N : ℝ) * Real.log 2) * 4 := by gcongr
            _ ≤ (M : ℝ) * Real.sqrt c4 / (1 * Real.log 2) * 4 := by gcongr
            _ = 4 * (M : ℝ) * Real.sqrt c4 / Real.log 2 := by ring
  refine hsplit.trans ((add_le_add hint_sum hbdry_sum).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- Uniform `(1/2)`-atom tail integral estimate for `logFejerMax`:
there exists `c_tail > 0` depending only on `m` such that every Vilenkin `(1/2)`-atom `a`
supported on `cylinder m N x₀` satisfies
`∫⁻ x in (cylinder m N x₀)ᶜ, (logFejerMax m hm a x) ^ (1 / 2 : ℝ) ∂μ ≤ ENNReal.ofReal c_tail`. -/
theorem lintegral_logFejerMax_atom_tail_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m) :
    ∃ c_tail > 0, ∀ N x₀ a, IsMartingaleAtomOn m hm (1 / 2) N x₀ a →
      ∫⁻ x in (cylinder m N x₀)ᶜ,
          (logFejerMax m hm a x) ^ (1 / 2 : ℝ) ∂(haarMeasure m hm) ≤
        ENNReal.ofReal c_tail := by
  obtain ⟨M, hM⟩ := (isBounded_iff m).1 hbdd
  obtain ⟨c4, hc4, h4⟩ := lemma_4 hm hbdd
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (hm_pos hm 0) (hM 0))
  refine ⟨8 * (M : ℝ) * Real.sqrt c4 / Real.log 2, by positivity, fun N x₀ a ha ↦ ?_⟩
  let a₀ : Vilenkin.Group m → ℂ := fun y ↦ a (x₀ + y)
  have ha₀ : IsMartingaleAtomOn m hm (1 / 2) N 0 a₀ := isMartingaleAtomOn_translate ha
  have ha_int : Integrable a (haarMeasure m hm) := integrable_of_isMartingaleAtomOn ha
  have htrans : ∫⁻ x in (cylinder m N x₀)ᶜ,
        (logFejerMax m hm a x) ^ (1 / 2 : ℝ) ∂(haarMeasure m hm) =
      ∫⁻ y in (zeroCylinder m N)ᶜ,
        (logFejerMax m hm a₀ y) ^ (1 / 2 : ℝ) ∂(haarMeasure m hm) := by
    rw [← lintegral_indicator (measurableSet_cylinder m N x₀).compl,
      ← lintegral_add_left_eq_self _ x₀,
      ← lintegral_indicator (measurableSet_zeroCylinder m N).compl]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have hmem : x₀ + y ∈ cylinder m N x₀ ↔ y ∈ zeroCylinder m N := by
      rw [mem_cylinder_iff, mem_zeroCylinder_iff]
      exact ⟨fun h k hk ↦ add_left_cancel ((h k hk).trans (add_zero (x₀ k)).symm),
        fun h k hk ↦ by simp [h k hk]⟩
    by_cases hy : y ∈ (zeroCylinder m N)ᶜ
    · have hxy : x₀ + y ∈ (cylinder m N x₀)ᶜ := mt hmem.mp hy
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hxy,
        logFejerMax_translate hm ha_int x₀ (x₀ + y), add_sub_cancel_left]
    · have hxy : x₀ + y ∉ (cylinder m N x₀)ᶜ := fun h ↦ hy (mt hmem.mpr h)
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hxy]
  rw [htrans]
  exact lintegral_logFejerMax_zero_atom_tail_le hm hM hc4 h4 N ha₀

/-! ### 3. Boundedness of `σ̃^*` from `H_{1/2}(G_m)` to `L_{1/2}(G_m)` -/

/-- `lintegral` form of the `H_{1/2}(G_m) → L_{1/2}(G_m)` boundedness of the logarithmic maximal
Vilenkin--Fej\'er operator `logFejerMaxMg` on any bounded Vilenkin group. -/
theorem theorem_1_lintegral {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m) :
    ∃ C > 0, ∀ f : ℕ → Vilenkin.Group m → ℂ, IsMartingaleHardy m hm (1 / 2) f →
      ∫⁻ x, (logFejerMaxMg m hm f x) ^ (1 / 2 : ℝ) ∂(haarMeasure m hm) ≤
        ENNReal.ofReal C * martingaleHardyLinteg m hm (1 / 2) f := by
  obtain ⟨M, hM⟩ := (isBounded_iff m).1 hbdd
  obtain ⟨c_tail, _, htail⟩ := lintegral_logFejerMax_atom_tail_le hm hbdd
  have := isProbabilityMeasure_haarMeasure m hm
  refine lemma_1 hm hbdd (by norm_num) (by norm_num) (logFejerMax m hm)
    (fun h _ _ ↦ measurable_logFejerMax m hm h)
    (fun h₁ h₂ hh₁ hh₂ ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩ x ↦
      logFejerMax_add_le hm
        (Integrable.of_bound hh₁.aestronglyMeasurable B₁ (ae_of_all _ hB₁))
        (Integrable.of_bound hh₂.aestronglyMeasurable B₂ (ae_of_all _ hB₂)) x)
    (fun c h _ _ x ↦ logFejerMax_smul_le m hm c h x)
    (C_inf := fejerL1Const M / (Real.log 2) ^ 2) (c_tail := c_tail)
    (fun h B hh hB x ↦ logFejerMax_le_of_bound hm hM hh hB x)
    htail (logFejerMaxMg m hm)
    (fun f hf ↦ Filter.Eventually.of_forall fun x ↦
      logFejerMaxMg_le_liminf hm (isMartingaleHardy_iff.mp hf).1 x)

/-- Boundedness of the logarithmic maximal Vilenkin--Fej\'er operator `logFejerMaxMg` from
the Hardy space `H_{1/2}(G_m)` to `L_{1/2}(G_m)` on any bounded Vilenkin group:
`‖σ̃^* f‖_{L_{1/2}} ≤ C * ‖f‖_{H_{1/2}} < ∞`. -/
theorem theorem_1 {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m) :
    ∃ C > 0, ∀ f : ℕ → Vilenkin.Group m → ℂ, IsMartingaleHardy m hm (1 / 2) f →
      (∫⁻ x, (logFejerMaxMg m hm f x) ^ (1 / 2 : ℝ) ∂(haarMeasure m hm)) ^ (2 : ℝ) ≤
        ENNReal.ofReal C * martingaleHardyNorm m hm (1 / 2) f ∧
        (∫⁻ x, (logFejerMaxMg m hm f x) ^ (1 / 2 : ℝ) ∂(haarMeasure m hm)) ^ (2 : ℝ) < ⊤ := by
  obtain ⟨C₀, hC₀, hlin⟩ := theorem_1_lintegral hm hbdd
  refine ⟨C₀ ^ 2, sq_pos_of_pos hC₀, fun f hf ↦ ?_⟩
  have hnorm_lt : martingaleHardyNorm m hm (1 / 2) f < ⊤ := (isMartingaleHardy_iff.mp hf).2
  have hpow : (∫⁻ x, (logFejerMaxMg m hm f x) ^ (1 / 2 : ℝ) ∂(haarMeasure m hm)) ^ (2 : ℝ) ≤
      ENNReal.ofReal (C₀ ^ 2) * martingaleHardyNorm m hm (1 / 2) f := by
    calc (∫⁻ x, (logFejerMaxMg m hm f x) ^ (1 / 2 : ℝ) ∂(haarMeasure m hm)) ^ (2 : ℝ)
        ≤ (ENNReal.ofReal C₀ * martingaleHardyLinteg m hm (1 / 2) f) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow (hlin f hf) (by norm_num)
      _ = (ENNReal.ofReal C₀) ^ (2 : ℝ) * (martingaleHardyLinteg m hm (1 / 2) f) ^ (2 : ℝ) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      _ = ENNReal.ofReal (C₀ ^ 2) * martingaleHardyNorm m hm (1 / 2) f := by
          rw [ENNReal.ofReal_rpow_of_pos hC₀, Real.rpow_two, martingaleHardyNorm_def,
            show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num]
  exact ⟨hpow, hpow.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hnorm_lt)⟩

/-- Intended-domain non-vacuity witness for `H_{1/2}(G_m) → L_{1/2}(G_m)` boundedness: for any
Vilenkin radix `m`, the partial-sum martingale `f n := S_{M_n} ψ_1` belongs to `H_{1/2}(G_m)`
with strictly positive `H_{1/2}` norm and strictly positive `L^{1/2}` integral of
`logFejerMaxMg m hm f`. -/
theorem theorem_1_nonvacuous {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) :
    let f : ℕ → Vilenkin.Group m → ℂ :=
      fun n ↦ partialSum m hm (radix m n) (vilenkinFun m 1)
    IsMartingaleHardy m hm (1 / 2) f ∧
      0 < martingaleHardyNorm m hm (1 / 2) f ∧
      0 < ∫⁻ x, (logFejerMaxMg m hm f x) ^ (1 / 2 : ℝ) ∂(haarMeasure m hm) := by
  intro f
  have := isProbabilityMeasure_haarMeasure m hm
  have hg_int : Integrable (vilenkinFun m 1) (haarMeasure m hm) :=
    (memLp_vilenkinFun hm 1 1).integrable le_rfl
  have hmg : Martingale f (filtration m) (haarMeasure m hm) :=
    martingale_partialSum hm hg_int
  have hfc : ∀ k, fourierCoeff m hm (vilenkinFun m 1) k = if 1 = k then 1 else 0 := fun k ↦ by
    rw [fourierCoeff_def]
    exact integral_vilenkinFun_mul_conj hm 1 k
  have hps : ∀ K x, partialSum m hm K (vilenkinFun m 1) x =
      if 1 < K then vilenkinFun m 1 x else 0 := fun K x ↦ by
    rw [partialSum_def]
    simp_rw [hfc]
    by_cases h1K : 1 < K
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd h1K hnot, Finset.sum_eq_single 1]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro hmem; exact absurd (Finset.mem_range.mpr h1K) hmem
    · rw [ite_eq_right_iff.mpr fun hnot ↦ absurd hnot h1K]
      exact Finset.sum_eq_zero fun b hb ↦ by
        have hb_lt := Finset.mem_range.mp hb
        have hne : 1 ≠ b := by omega
        simp [hne]
  have hf_zero : ∀ x, f 0 x = 0 := fun x ↦ by
    dsimp only [f]
    rw [radix_zero, hps]
    simp
  have hf_succ : ∀ n x, f (n + 1) x = vilenkinFun m 1 x := fun n x ↦ by
    dsimp only [f]
    have hlt : 1 < radix m (n + 1) := by
      have h2 : 2 ≤ 2 ^ (n + 1) := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (Nat.succ_pos n)
      exact lt_of_lt_of_le (by decide) (h2.trans (two_pow_le_radix hm (n + 1)))
    rw [hps, ite_eq_left_iff.mpr fun hnot ↦ absurd hlt hnot]
  have hmax : ∀ x, martingaleMax f x = 1 := fun x ↦ by
    refine le_antisymm ?_ ?_
    · rw [martingaleMax_def]
      refine iSup_le fun n ↦ ?_
      cases n with
      | zero => rw [hf_zero x]; simp
      | succ n =>
        rw [hf_succ n x, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, norm_vilenkinFun,
          ENNReal.ofReal_one]
    · have hle := norm_le_martingaleMax f 1 x
      rw [hf_succ 0 x, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, norm_vilenkinFun,
        ENNReal.ofReal_one] at hle
      exact hle
  have hlinteg : martingaleHardyLinteg m hm (1 / 2) f = 1 := by
    rw [martingaleHardyLinteg_def]
    simp_rw [hmax, ENNReal.one_rpow, lintegral_one, measure_univ]
  have hnorm : martingaleHardyNorm m hm (1 / 2) f = 1 := by
    rw [martingaleHardyNorm_def, hlinteg, ENNReal.one_rpow]
  refine ⟨isMartingaleHardy_iff.mpr ⟨hmg, by rw [hnorm]; exact ENNReal.one_lt_top⟩,
    by rw [hnorm]; exact zero_lt_one, ?_⟩
  have hfc_mg : ∀ k, fourierCoeffMg m hm f k = if 1 = k then 1 else 0 := fun k ↦ by
    rw [fourierCoeffMg_def, show f (k + 1) = vilenkinFun m 1 from funext (hf_succ k), hfc k]
  have hps_mg : ∀ j x, partialSumMg m hm j f x =
      if 1 < j then vilenkinFun m 1 x else 0 := fun j x ↦ by
    rw [partialSumMg_def]
    simp_rw [hfc_mg]
    by_cases h1j : 1 < j
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd h1j hnot, Finset.sum_eq_single 1]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro hmem; exact absurd (Finset.mem_range.mpr h1j) hmem
    · rw [ite_eq_right_iff.mpr fun hnot ↦ absurd hnot h1j]
      exact Finset.sum_eq_zero fun b hb ↦ by
        have hb_lt := Finset.mem_range.mp hb
        have hne : 1 ≠ b := by omega
        simp [hne]
  have hfej3 : ∀ x, ‖fejerMeanMg m hm 3 f x‖ = (3 : ℝ)⁻¹ := fun x ↦ by
    rw [fejerMeanMg_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hps_mg 0 x, hps_mg 1 x, hps_mg 2 x]
    simp [norm_vilenkinFun]
  have hlog4 : 0 < Real.log ((3 : ℝ) + 1) := Real.log_pos (by norm_num)
  have hlog4_sq : 0 < (Real.log ((3 : ℝ) + 1)) ^ 2 := sq_pos_of_pos hlog4
  have hc0_pos : 0 < ((3 : ℝ)⁻¹ / (Real.log ((3 : ℝ) + 1)) ^ 2) ^ (1 / 2 : ℝ) := by positivity
  let c0 : ℝ≥0∞ := ENNReal.ofReal (((3 : ℝ)⁻¹ / (Real.log ((3 : ℝ) + 1)) ^ 2) ^ (1 / 2 : ℝ))
  have hlb : ∀ x, c0 ≤ (logFejerMaxMg m hm f x) ^ (1 / 2 : ℝ) := fun x ↦ by
    have hsup : ENNReal.ofReal ((3 : ℝ)⁻¹ / (Real.log ((3 : ℝ) + 1)) ^ 2) ≤
        logFejerMaxMg m hm f x := by
      rw [logFejerMaxMg_def]
      refine le_trans ?_ (le_iSup (fun n : ℕ+ ↦
        (‖fejerMeanMg m hm n f x‖₊ : ℝ≥0∞) / ENNReal.ofReal ((Real.log ((n : ℝ) + 1)) ^ 2))
        ⟨3, by decide⟩)
      change ENNReal.ofReal ((3 : ℝ)⁻¹ / (Real.log ((3 : ℝ) + 1)) ^ 2) ≤
        (‖fejerMeanMg m hm 3 f x‖₊ : ℝ≥0∞) / ENNReal.ofReal ((Real.log ((3 : ℝ) + 1)) ^ 2)
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, hfej3 x,
        ← ENNReal.ofReal_div_of_pos hlog4_sq]
    have heq : c0 = (ENNReal.ofReal ((3 : ℝ)⁻¹ / (Real.log ((3 : ℝ) + 1)) ^ 2)) ^ (1 / 2 : ℝ) := by
      dsimp [c0]
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    rw [heq]
    exact ENNReal.rpow_le_rpow hsup (by norm_num)
  calc (0 : ℝ≥0∞) < c0 := ENNReal.ofReal_pos.mpr hc0_pos
    _ = ∫⁻ _, c0 ∂(haarMeasure m hm) := by rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ x, (logFejerMaxMg m hm f x) ^ (1 / 2 : ℝ) ∂(haarMeasure m hm) :=
        lintegral_mono hlb

/-- Non-constant bounded Vilenkin radix non-vacuity witness on the alternating radix
`altTwoThree k = if k % 2 = 0 then 2 else 3`. -/
theorem theorem_1_nonvacuous_altTwoThree :
    let altTwoThree : ℕ → ℕ := fun k ↦ if k % 2 = 0 then 2 else 3
    ∃ hm : ∀ k, 2 ≤ altTwoThree k, IsBounded altTwoThree ∧
      altTwoThree 0 ≠ altTwoThree 1 ∧
      let f : ℕ → Vilenkin.Group altTwoThree → ℂ :=
        fun n ↦ partialSum altTwoThree hm (radix altTwoThree n) (vilenkinFun altTwoThree 1)
      IsMartingaleHardy altTwoThree hm (1 / 2) f ∧
        0 < martingaleHardyNorm altTwoThree hm (1 / 2) f ∧
        0 < ∫⁻ x, (logFejerMaxMg altTwoThree hm f x) ^ (1 / 2 : ℝ)
          ∂(haarMeasure altTwoThree hm) := by
  let altTwoThree : ℕ → ℕ := fun k ↦ if k % 2 = 0 then 2 else 3
  have hm : ∀ k, 2 ≤ altTwoThree k := fun k ↦ by dsimp [altTwoThree]; split_ifs <;> decide
  have hbdd : IsBounded altTwoThree :=
    (isBounded_iff altTwoThree).mpr ⟨3, fun k ↦ by dsimp [altTwoThree]; split_ifs <;> decide⟩
  exact ⟨hm, hbdd, by decide, theorem_1_nonvacuous hm⟩

end Papers.arxiv_1410_6416
