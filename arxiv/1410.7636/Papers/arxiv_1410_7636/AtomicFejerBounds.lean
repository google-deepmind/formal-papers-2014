module

public import PaperLib.Analysis.WalshSeries.AtomicCriterion
public import Papers.arxiv_1410_7636.KernelEstimates

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Weisz's $L^\infty$ Atomic Criterion, Fejér Atom Estimates, and Strong $H_p \to L^p$ Bounds

Atomic $H_p(G) \to L^p(G)$ boundedness and strong Cesàro–Fejér convergence estimates for
Walsh–Fejér means on the Cantor dyadic group $G = (\mathbb{Z}/2\mathbb{Z})^{\mathbb{N}}$ for
`arXiv:1410.7636v1`:

1. **Weisz's $L^\infty$ + off-support atomic boundedness criterion**: uniform constant bound
   `Papers.«arxiv-1410.7636».DyadicMartingale.exists_const_lemma_weisz` and single-operator
   corollary
   `Papers.«arxiv-1410.7636».DyadicMartingale.exists_eLpNorm_le_hardyENNorm_of_lemma_weisz`
   controlling $\|T F\|_{L^p(G)} \le C \|F\|_{H_p(G)}$ ($0 < p \le 1$) from $L^\infty \to L^\infty$
   boundedness on regular functions and uniform $L^p$ integrability off zero-mean atom supports.
2. **Pointwise and off-support Walsh–Fejér atom bounds**: pointwise bounds for $\sigma_m a(x)$
   ($2^M < m$) on double-bit cylinders $I_{l+1}(e_k + e_l)$ ($0 \le k < l < M$) and single-bit
   cylinders $I_M(e_k)$ ($0 \le k < M$), together with the off-support integral estimate
   $\int_{(I_M)^c} |\sigma_m a|^p \, d\mu \le c 2^{M(1-p)} M^{\lfloor 1/2 + p \rfloor} / m^p + c$
   for $0 < p \le 1 / 2$.
3. **Strong $L^p$ convergence of Walsh–Fejér means for $0 < p \le 1 / 2$**: level-$1$ contraction
   $\|\sigma_1 F\|_{L^p(G)} \le \|F\|_{H_p(G)}$ and the weighted strong Cesàro–Fejér inequality
   $$\frac{1}{\log^{\lfloor 1/2 + p \rfloor} n} \sum_{m=1}^n \frac{\|\sigma_m F\|_p^p}{m^{2 - 2p}}
     \le c_p \|F\|_{H_p}^p \qquad (n \ge 2)$$
   in both extended-real `eLpNorm` and real Bochner-integral forms.
4. **Uniform $H_p(G) \to L^p(G)$ Fejér bound for $1 / 2 < p \le 1$**: uniform bound
   $\|\sigma_m F\|_{L^p(G)} \le c_p \|F\|_{H_p(G)}$ across all $F$ and $m \in \mathbb{N}$ via
   Weisz's $L^\infty$ atomic criterion.

## Main declarations

* `Papers.«arxiv-1410.7636».DyadicMartingale.exists_const_lemma_weisz`,
  `Papers.«arxiv-1410.7636».DyadicMartingale.exists_eLpNorm_le_hardyENNorm_of_lemma_weisz`.
* `Papers.«arxiv-1410.7636».abs_walshFejerMean_atom_le_of_bitPair`,
  `Papers.«arxiv-1410.7636».abs_walshFejerMean_atom_le_of_bitVec`,
  `Papers.«arxiv-1410.7636».exists_setIntegral_compl_abs_walshFejerMean_atom_rpow_le`.
* `Papers.«arxiv-1410.7636».DyadicMartingale.eLpNorm_fejerMean_one_le_hardyENNorm`,
  `Papers.«arxiv-1410.7636».DyadicMartingale.exists_sum_eLpNorm_fejerMean_le_hardyENNorm`,
  `Papers.«arxiv-1410.7636».DyadicMartingale.exists_sum_integral_abs_fejerMean_le_hardyNorm`,
  `DyadicMartingale.exists_eLpNorm_fejerMean_le_hardyENNorm_of_gt_half_le_one`.

## Source correspondence

* `arXiv:1410.7636v1` (`main.tex`):
  - Theorem W1 ($L^p$ ingredient, lines 82–86):
    `DyadicMartingale.exists_eLpNorm_fejerMean_le_hardyENNorm_of_gt_half_le_one`.
  - Lemma 1 (Weisz, lines 436–450):
    `DyadicMartingale.exists_const_lemma_weisz`,
    `DyadicMartingale.exists_eLpNorm_le_hardyENNorm_of_lemma_weisz`.
  - Equations `(18)`, `(19)`, `(20)` (lines 604–645):
    `abs_walshFejerMean_atom_le_of_bitPair`,
    `abs_walshFejerMean_atom_le_of_bitVec`,
    `exists_setIntegral_compl_abs_walshFejerMean_atom_rpow_le`.
  - First part of Theorem 1 (lines 550–554 and 578–658):
    `DyadicMartingale.eLpNorm_fejerMean_one_le_hardyENNorm`,
    `DyadicMartingale.exists_sum_eLpNorm_fejerMean_le_hardyENNorm`,
    `DyadicMartingale.exists_sum_integral_abs_fejerMean_le_hardyNorm`.

## Formalization notes

* Lemma 1 (lines 436–450) explicitly assumes Borel measurability and countable atomic
  $p$-subadditivity (`hT_sub`, matching Weisz's $\sigma$-sublinear convention) rather than bare
  finite sublinearity on non-regular $H_p(G)$ dyadic martingales ($0 < p \le 1$).
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_1410_7636

private lemma eLpNorm_top_le_of_forall {g : CantorGroup → ℝ} (hg : Measurable g) {M : ℝ}
    (h : ∀ x, |g x| ≤ M) : eLpNorm g ⊤ cantorMeasure ≤ ENNReal.ofReal M := by
  rw [eLpNorm_exponent_top hg.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun x ↦ by
    rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (h x))

private lemma ae_eNorm_le_eLpNorm_top {g : CantorGroup → ℝ}
    (hg : AEStronglyMeasurable g cantorMeasure) :
    ∀ᵐ x ∂cantorMeasure, ‖g x‖ₑ ≤ eLpNorm g ⊤ cantorMeasure := by
  rw [eLpNorm_exponent_top hg]; exact ae_le_eLpNormEssSup

private lemma eLpNorm_rpow_eq_lintegral {p : ℝ} (hp : 0 < p) {g : CantorGroup → ℝ}
    (hg : Measurable g) :
    eLpNorm g (ENNReal.ofReal p) cantorMeasure ^ p = ∫⁻ x, ‖g x‖ₑ ^ p ∂cantorMeasure := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hg.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le,
    ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

/-! ### 1. Weisz's $L^\infty$ + Off-Support Atomic Criterion -/

namespace DyadicMartingale

/-- Uniform-constant version of Weisz's $L^\infty$ and off-support atomic boundedness criterion for
$0 < p \le 1$: given $A, B \ge 0$, there exists $C > 0$ depending only on $(p, A, B)$ such that
every Borel-measurable, countably $p$-subadditive operator $T$ with
$\|T(\mathrm{regular}(f))\|_\infty \le A \|f\|_\infty$ on $L^\infty(G)$ and
$\int_{(I_m(x_0))^c} |T(\mathrm{regular}(a))|^p \, d\mu \le B$ on zero-mean dyadic $p$-atoms
satisfies $\|T F\|_{L^p(G)} \le C \|F\|_{H_p(G)}$ for all dyadic martingales $F$. -/
theorem exists_const_lemma_weisz {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ (T : DyadicMartingale → CantorGroup → ℝ),
      (∀ F, Measurable (T F)) →
      (∀ (a : ℕ → CantorGroup → ℝ) (μ_seq : ℕ → ℝ) (F : DyadicMartingale),
        (∀ k, IsSimpleDyadicAtom p (a k)) → Summable (fun k ↦ |μ_seq k| ^ p) →
        (∀ n x, HasSum (fun k ↦ μ_seq k * walshPartialSum (2 ^ n) (a k) x) (F n x)) →
        ∀ x, ENNReal.ofReal (|T F x| ^ p) ≤
          ∑' k, ENNReal.ofReal (|μ_seq k| ^ p) *
            ENNReal.ofReal (|T (DyadicMartingale.regular (a k)) x| ^ p)) →
      (∀ f : CantorGroup → ℝ, MemLp f ⊤ cantorMeasure →
        eLpNorm (T (DyadicMartingale.regular f)) ⊤ cantorMeasure ≤
          ENNReal.ofReal A * eLpNorm f ⊤ cantorMeasure) →
      (∀ (m : ℕ) (x₀ : CantorGroup) (a : CantorGroup → ℝ),
        IsZeroMeanDyadicAtom p m x₀ a →
        ∫⁻ x in (dyadicCylinder m x₀)ᶜ, ‖T (DyadicMartingale.regular a) x‖ₑ ^ p ∂cantorMeasure ≤
          ENNReal.ofReal B) →
      ∀ F : DyadicMartingale,
        eLpNorm (T F) (ENNReal.ofReal p) cantorMeasure ≤
          ENNReal.ofReal C * F.hardyENNorm p := by
  obtain ⟨C_p, hC_p_pos, hex⟩ :=
    MeasureTheory.DyadicMartingale.exists_atomic_decomp_of_memHardy hp hp1
  let K₀ : ℝ := max 1 (A ^ p + B)
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C : ℝ := (K₀ * C_p) ^ (1 / p)
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (mul_pos hK₀_pos hC_p_pos) _
  refine ⟨C, hC_pos, fun T hT_meas hT_sub hT_Linf hT_compl F ↦ ?_⟩
  by_cases hF : F.MemHardy p
  · obtain ⟨a, μ_seq, ha, hμ, hsum, hbound⟩ := hex F hF
    have h_atom : ∀ k,
        ∫⁻ x, ‖T (DyadicMartingale.regular (a k)) x‖ₑ ^ p ∂cantorMeasure ≤ ENNReal.ofReal K₀ := by
      intro k
      rcases (isSimpleDyadicAtom_def p (a k)).mp (ha k) with h1 | ⟨m, x₀, hz⟩
      · rw [show a k = fun _ ↦ (1 : ℝ) from funext h1]
        have heLp1 : eLpNorm (fun _ : CantorGroup ↦ (1 : ℝ)) ⊤ cantorMeasure ≤ 1 := by
          simpa using eLpNorm_top_le_of_forall measurable_const (M := 1) fun _ ↦ by simp
        have htop :
            eLpNorm (T (DyadicMartingale.regular (fun _ ↦ 1))) ⊤ cantorMeasure ≤ ENNReal.ofReal A :=
          (hT_Linf _ (memLp_const 1)).trans (by simpa using mul_le_mul_of_nonneg_left heLp1 zero_le)
        have hae : ∀ᵐ x ∂cantorMeasure,
            ‖T (DyadicMartingale.regular (fun _ ↦ 1)) x‖ₑ ^ p ≤ ENNReal.ofReal (A ^ p) := by
          filter_upwards [ae_eNorm_le_eLpNorm_top (hT_meas _).aestronglyMeasurable] with x hx
          exact (ENNReal.rpow_le_rpow (hx.trans htop) hp.le).trans_eq
            (ENNReal.ofReal_rpow_of_nonneg hA hp.le)
        refine (lintegral_mono_ae hae).trans ?_
        rw [lintegral_const, measure_univ, mul_one]
        exact ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right hB).trans (le_max_right _ _))
      · have htop : eLpNorm (T (DyadicMartingale.regular (a k))) ⊤ cantorMeasure ≤
            ENNReal.ofReal (A * (2 : ℝ) ^ ((m : ℝ) / p)) := by
          refine (hT_Linf (a k) (hz.memLp ⊤)).trans ?_
          rw [ENNReal.ofReal_mul hA]
          exact mul_le_mul_of_nonneg_left (eLpNorm_top_le_of_forall hz.measurable hz.abs_le) zero_le
        have hae_in : ∀ᵐ x ∂cantorMeasure.restrict (dyadicCylinder m x₀),
            ‖T (DyadicMartingale.regular (a k)) x‖ₑ ^ p ≤
              ENNReal.ofReal (A ^ p) * (2 : ℝ≥0∞) ^ m := by
          refine ae_restrict_of_ae ?_
          filter_upwards [ae_eNorm_le_eLpNorm_top (hT_meas _).aestronglyMeasurable] with x hx
          refine (ENNReal.rpow_le_rpow (hx.trans htop) hp.le).trans_eq ?_
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le, Real.mul_rpow hA (by positivity),
            ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hp.ne', Real.rpow_natCast,
            ENNReal.ofReal_mul (Real.rpow_nonneg hA p), ENNReal.ofReal_pow zero_le_two,
            ENNReal.ofReal_ofNat]
        have h_in :
            ∫⁻ x in dyadicCylinder m x₀,
              ‖T (DyadicMartingale.regular (a k)) x‖ₑ ^ p ∂cantorMeasure ≤
              ENNReal.ofReal (A ^ p) :=
          (lintegral_mono_ae hae_in).trans_eq <| by
            rw [setLIntegral_const, cantorMeasure_dyadicCylinder, mul_assoc, ← mul_pow,
              ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, mul_one]
        rw [← lintegral_add_compl _ (measurableSet_dyadicCylinder m x₀)]
        exact (add_le_add h_in (hT_compl m x₀ (a k) hz)).trans <|
          (ENNReal.ofReal_add (Real.rpow_nonneg hA p) hB).symm.trans_le
            (ENNReal.ofReal_le_ofReal (le_max_right _ _))
    have hpt : ∀ x, ‖T F x‖ₑ ^ p ≤
        ∑' k, ENNReal.ofReal (|μ_seq k| ^ p) * ‖T (DyadicMartingale.regular (a k)) x‖ₑ ^ p :=
      fun x ↦ by
      simpa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le] using
        hT_sub a μ_seq F ha hμ hsum x
    have hlint_le : eLpNorm (T F) (ENNReal.ofReal p) cantorMeasure ^ p ≤
        (ENNReal.ofReal C * F.hardyENNorm p) ^ p := by
      rw [eLpNorm_rpow_eq_lintegral hp (hT_meas F), ENNReal.mul_rpow_of_nonneg _ _ hp.le,
        ENNReal.ofReal_rpow_of_nonneg hC_pos.le hp.le]
      calc ∫⁻ x, ‖T F x‖ₑ ^ p ∂cantorMeasure
          ≤ ∑' k, ∫⁻ x, ENNReal.ofReal (|μ_seq k| ^ p) * ‖T (DyadicMartingale.regular (a k)) x‖ₑ ^ p
              ∂cantorMeasure := (lintegral_mono hpt).trans_eq <|
              lintegral_tsum fun k ↦ ((hT_meas _).eNorm.pow_const p |>.const_mul _).aemeasurable
        _ ≤ ∑' k, ENNReal.ofReal (|μ_seq k| ^ p) * ENNReal.ofReal K₀ :=
              tsum_le_tsum fun k ↦ by
                rw [lintegral_const_mul _ ((hT_meas _).eNorm.pow_const p)]
                exact mul_le_mul_of_nonneg_left (h_atom k) zero_le
        _ ≤ ENNReal.ofReal K₀ * ENNReal.ofReal (C_p * F.hardyNorm p ^ p) := by
              rw [ENNReal.tsum_mul_right, mul_comm,
                ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hμ]
              exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hbound) zero_le
        _ = ENNReal.ofReal (C ^ p) * F.hardyENNorm p ^ p := by
              have hF_nn : 0 ≤ F.hardyNorm p := by rw [DyadicMartingale.hardyNorm_def]; positivity
              rw [← ENNReal.ofReal_mul hK₀_pos.le,
                show K₀ * (C_p * F.hardyNorm p ^ p) = (K₀ * C_p) * F.hardyNorm p ^ p by ring,
                ENNReal.ofReal_mul (mul_nonneg hK₀_pos.le hC_p_pos.le),
                ← ENNReal.ofReal_rpow_of_nonneg hF_nn hp.le, F.ofReal_hardyNorm hF]
              congr 2; dsimp only [C]
              rw [← Real.rpow_mul (mul_nonneg hK₀_pos.le hC_p_pos.le),
                one_div_mul_cancel hp.ne', Real.rpow_one]
    have h1 := ENNReal.rpow_le_rpow hlint_le (one_div_nonneg.mpr hp.le)
    rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one,
      ENNReal.rpow_one] at h1
  · rw [eq_top_iff.mpr (not_lt.mp (mt (DyadicMartingale.memHardy_iff p F).mpr hF)),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']
    exact le_top

/-- Single-operator form of Weisz's $L^\infty$ and off-support atomic boundedness criterion for
$0 < p \le 1$: any Borel-measurable, countably $p$-subadditive operator $T$ bounded on
$L^\infty(G)$ and uniformly $L^p$-integrable off zero-mean dyadic $p$-atom supports satisfies
$\|T F\|_{L^p(G)} \le C \|F\|_{H_p(G)}$ for all dyadic martingales $F$. -/
theorem exists_eLpNorm_le_hardyENNorm_of_lemma_weisz
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (T : DyadicMartingale → CantorGroup → ℝ)
    (hT_meas : ∀ F, Measurable (T F))
    (hT_sub : ∀ (a : ℕ → CantorGroup → ℝ) (μ_seq : ℕ → ℝ) (F : DyadicMartingale),
      (∀ k, IsSimpleDyadicAtom p (a k)) → Summable (fun k ↦ |μ_seq k| ^ p) →
      (∀ n x, HasSum (fun k ↦ μ_seq k * walshPartialSum (2 ^ n) (a k) x) (F n x)) →
      ∀ x, ENNReal.ofReal (|T F x| ^ p) ≤
        ∑' k, ENNReal.ofReal (|μ_seq k| ^ p) *
          ENNReal.ofReal (|T (DyadicMartingale.regular (a k)) x| ^ p))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hT_Linf : ∀ f : CantorGroup → ℝ, MemLp f ⊤ cantorMeasure →
      eLpNorm (T (DyadicMartingale.regular f)) ⊤ cantorMeasure ≤
        ENNReal.ofReal A * eLpNorm f ⊤ cantorMeasure)
    (hT_atom_compl : ∀ (m : ℕ) (x₀ : CantorGroup) (a : CantorGroup → ℝ),
      IsZeroMeanDyadicAtom p m x₀ a →
      ∫⁻ x in (dyadicCylinder m x₀)ᶜ, ‖T (DyadicMartingale.regular a) x‖ₑ ^ p ∂cantorMeasure ≤
        ENNReal.ofReal B) :
    ∃ C > 0, ∀ F : DyadicMartingale,
      eLpNorm (T F) (ENNReal.ofReal p) cantorMeasure ≤
        ENNReal.ofReal C * F.hardyENNorm p := by
  obtain ⟨C, hC_pos, hC⟩ := exists_const_lemma_weisz hp hp1 hA hB
  exact ⟨C, hC_pos, hC T hT_meas hT_sub hT_Linf hT_atom_compl⟩

end DyadicMartingale

/-! ### 2. Pointwise and Off-Support Walsh–Fejér Atom Estimates -/

private lemma abs_walshFejerMean_atom_le_mul_setIntegral {p : ℝ} {M m : ℕ} {a : CantorGroup → ℝ}
    (ha : IsZeroMeanDyadicAtom p M 0 a) (x : CantorGroup) :
    |walshFejerMean m a x| ≤ (2 : ℝ) ^ ((M : ℝ) / p) *
      ∫ t in originDyadicCylinder M, |walshFejerKernel m (x + t)| ∂cantorMeasure := by
  have hind : (originDyadicCylinder M).indicator (fun t ↦ a t * walshFejerKernel m (x + t)) =
      fun t ↦ a t * walshFejerKernel m (x + t) := funext fun t ↦ by
    by_cases ht : t ∈ originDyadicCylinder M
    · exact Set.indicator_of_mem ht _
    · have ht0 : t ∉ dyadicCylinder M 0 := by rwa [← originDyadicCylinder_def]
      rw [Set.indicator_of_notMem ht, ha.apply_eq_zero_of_notMem ht0, zero_mul]
  have hint_ker : Integrable (fun t ↦ |walshFejerKernel m (x + t)|) cantorMeasure :=
    (measurePreserving_add_left_cantorMeasure x).integrable_comp_of_integrable
      (integrable_walshFejerKernel m).abs
  have hint_prod : IntegrableOn (fun t ↦ |a t * walshFejerKernel m (x + t)|)
      (originDyadicCylinder M) cantorMeasure :=
    (Integrable.mono' (hint_ker.const_mul ((2 : ℝ) ^ ((M : ℝ) / p)))
      (continuous_abs.measurable.comp (ha.measurable.mul
        ((measurable_walshFejerKernel m).comp (measurable_const_add x)))).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by
        simp only [Real.norm_eq_abs, Function.comp_apply, Pi.mul_apply, abs_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (ha.abs_le t) (abs_nonneg _))).integrableOn
  rw [walshFejerMean_eq_integral_fejer m ha.integrable x, ← hind,
    integral_indicator (measurableSet_originDyadicCylinder M)]
  exact abs_integral_le_integral_abs.trans <|
    (setIntegral_mono_on hint_prod (hint_ker.const_mul _).integrableOn
      (measurableSet_originDyadicCylinder M) fun t _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (ha.abs_le t) (abs_nonneg _)).trans_eq
      (integral_const_mul _ _)

private lemma two_rpow_div_two_pow_eq (p : ℝ) (M : ℕ) :
    (2 : ℝ) ^ ((M : ℝ) / p) / (2 : ℝ) ^ M = (2 : ℝ) ^ ((M : ℝ) * (1 / p - 1)) := by
  rw [← Real.rpow_natCast 2 M, ← Real.rpow_sub two_pos]; exact congrArg ((2 : ℝ) ^ ·) (by ring)

/-- Pointwise Walsh–Fejér mean bound on double-bit complement cylinders $I_{l+1}(e_k + e_l)$
($0 \le k < l < M$ and $2^M < m$) for an origin-centered zero-mean dyadic $p$-atom:
$|\sigma_m a(x)| \le 5 \cdot 2^{k + l} \cdot 2^{M(1 / p - 1)} / m$. -/
theorem abs_walshFejerMean_atom_le_of_bitPair {p : ℝ} {M k l m : ℕ} {a : CantorGroup → ℝ}
    (ha : IsZeroMeanDyadicAtom p M 0 a) (hkl : k < l) (hlM : l < M) (hm : 2 ^ M < m)
    {x : CantorGroup} (hx : x ∈ dyadicCylinder (l + 1) (cantorBitVec k + cantorBitVec l)) :
    |walshFejerMean m a x| ≤
      5 * (2 : ℝ) ^ (k + l) * (2 : ℝ) ^ ((M : ℝ) * (1 / p - 1)) / (m : ℝ) := by
  refine (abs_walshFejerMean_atom_le_mul_setIntegral ha x).trans <|
    (mul_le_mul_of_nonneg_left
      (integral_originDyadicCylinder_abs_walshFejerKernel_le_of_bitPair hkl hlM hm hx)
      (by positivity)).trans_eq ?_
  rw [add_comm l k, ← two_rpow_div_two_pow_eq p M]; ring

/-- Pointwise Walsh–Fejér mean bound on single-bit complement cylinders $I_M(e_k)$
($0 \le k < M$ and $2^M < m$) for an origin-centered zero-mean dyadic $p$-atom:
$|\sigma_m a(x)| \le 6 \cdot 2^{M(1 / p - 1)} \cdot 2^k$. -/
theorem abs_walshFejerMean_atom_le_of_bitVec {p : ℝ} {M k m : ℕ} {a : CantorGroup → ℝ}
    (ha : IsZeroMeanDyadicAtom p M 0 a) (hkM : k < M) (hm : 2 ^ M < m)
    {x : CantorGroup} (hx : x ∈ dyadicCylinder M (cantorBitVec k)) :
    |walshFejerMean m a x| ≤ 6 * (2 : ℝ) ^ ((M : ℝ) * (1 / p - 1)) * (2 : ℝ) ^ k := by
  refine (abs_walshFejerMean_atom_le_mul_setIntegral ha x).trans <|
    (mul_le_mul_of_nonneg_left
      (integral_originDyadicCylinder_abs_walshFejerKernel_le_of_bitVec hkM hm hx)
      (by positivity)).trans_eq ?_
  rw [← two_rpow_div_two_pow_eq p M]; ring

private lemma sum_bitPair_swap : ∀ (M : ℕ) (g : ℕ → ℕ → ℝ),
    (∑ k ∈ Finset.range (M - 1), ∑ l ∈ Finset.Ico (k + 1) M, g k l) =
      ∑ l ∈ Finset.range M, ∑ k ∈ Finset.range l, g k l
  | 0, _ => by simp
  | 1, _ => by simp
  | N + 2, g => by
    rw [show N + 2 - 1 = N + 1 by omega, Finset.sum_range_succ (n := N),
      Finset.sum_range_succ (n := N + 1), ← sum_bitPair_swap (N + 1) g,
      show N + 1 - 1 = N by omega,
      show ∑ l ∈ Finset.Ico (N + 1) (N + 2), g N l = g N (N + 1) by simp,
      Finset.sum_range_succ (n := N), ← add_assoc, ← Finset.sum_add_distrib]
    exact congrArg (· + g N (N + 1)) (Finset.sum_congr rfl fun k hk ↦
      Finset.sum_Ico_succ_top (Nat.succ_le_succ (Finset.mem_range.mp hk).le) (g k))

private lemma geom_sum_le_of_one_lt {r : ℝ} (hr : 1 < r) (K : ℕ) :
    ∑ k ∈ Finset.range K, r ^ k ≤ r ^ K / (r - 1) := by
  rw [geom_sum_eq hr.ne', div_le_div_iff_of_pos_right (by linarith)]; linarith

private lemma integrable_abs_fejerMean_rpow {p : ℝ} (hp : 0 < p) (F : DyadicMartingale) (m : ℕ) :
    Integrable (fun x ↦ |F.fejerMean m x| ^ p) cantorMeasure := by
  obtain ⟨B, -, hB⟩ := exists_abs_le_of_measurable_dyadicMeasurableSpace
    (F.measurable_dyadicMeasurableSpace_fejerMean Nat.lt_two_pow_self.le)
  exact Integrable.of_bound ((F.measurable_fejerMean m).norm.pow_const p).aestronglyMeasurable
    (B ^ p) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow (abs_nonneg _) (hB x) hp.le)

private lemma integrable_abs_walshFejerMean_rpow {p : ℝ} (hp : 0 < p) (m : ℕ)
    (f : CantorGroup → ℝ) : Integrable (fun x ↦ |walshFejerMean m f x| ^ p) cantorMeasure := by
  simpa only [DyadicMartingale.fejerMean_regular] using
    integrable_abs_fejerMean_rpow hp (DyadicMartingale.regular f) m

private lemma setIntegral_compl_abs_walshFejerMean_atom_rpow_le_aux {p : ℝ} (hp : 0 < p)
    {M m : ℕ} {a : CantorGroup → ℝ} (ha : IsZeroMeanDyadicAtom p M 0 a) (hm : 2 ^ M < m) :
    ∫ x in (originDyadicCylinder M)ᶜ, |walshFejerMean m a x| ^ p ∂cantorMeasure ≤
      (5 ^ p / (2 * ((2 : ℝ) ^ p - 1))) * ((2 : ℝ) ^ ((M : ℝ) * (1 - p)) / (m : ℝ) ^ p) *
        (∑ l ∈ Finset.range M, ((2 : ℝ) ^ (2 * p - 1)) ^ l) +
      6 ^ p / ((2 : ℝ) ^ p - 1) := by
  have hint := integrable_abs_walshFejerMean_rpow hp m a
  have h2p_gt : 1 < (2 : ℝ) ^ p := Real.one_lt_rpow one_lt_two hp
  have h2p_pos : 0 < (2 : ℝ) ^ p - 1 := sub_pos.mpr h2p_gt
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast lt_trans (Nat.two_pow_pos M) hm
  have hexp_M : ((M : ℝ) * (1 / p - 1)) * p = (M : ℝ) * (1 - p) := by field_simp [hp.ne']
  rw [setIntegral_compl_originDyadicCylinder M hint.integrableOn, sum_bitPair_swap]
  have h_single : (∑ k ∈ Finset.range M,
      ∫ x in dyadicCylinder M (cantorBitVec k), |walshFejerMean m a x| ^ p ∂cantorMeasure) ≤
      6 ^ p / ((2 : ℝ) ^ p - 1) := by
    have hcell : ∀ k ∈ Finset.range M,
        ∫ x in dyadicCylinder M (cantorBitVec k), |walshFejerMean m a x| ^ p ∂cantorMeasure ≤
          6 ^ p * (2 : ℝ) ^ (-((M : ℝ) * p)) * ((2 : ℝ) ^ p) ^ k := fun k hk ↦ by
      have hmono := setIntegral_mono_on hint.integrableOn
        (integrableOn_const (hs := measure_ne_top _ _)) (measurableSet_dyadicCylinder M _)
        fun x hx ↦ Real.rpow_le_rpow (abs_nonneg _)
          (abs_walshFejerMean_atom_le_of_bitVec ha (Finset.mem_range.mp hk) hm hx) hp.le
      rw [setIntegral_const, smul_eq_mul, cantorMeasure_real_dyadicCylinder] at hmono
      refine hmono.trans_eq ?_
      rw [inv_pow, ← Real.rpow_natCast 2 M, ← Real.rpow_neg two_pos.le,
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul two_pos.le, hexp_M,
        ← Real.rpow_natCast 2 k, ← Real.rpow_natCast ((2 : ℝ) ^ p) k,
        ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le, mul_comm p (k : ℝ),
        show (2 : ℝ) ^ (-(M : ℝ)) * (6 ^ p * (2 : ℝ) ^ ((M : ℝ) * (1 - p)) *
            (2 : ℝ) ^ ((k : ℝ) * p)) = 6 ^ p * ((2 : ℝ) ^ (-(M : ℝ)) *
            (2 : ℝ) ^ ((M : ℝ) * (1 - p))) * (2 : ℝ) ^ ((k : ℝ) * p) by ring,
        ← Real.rpow_add two_pos, show -(M : ℝ) + (M : ℝ) * (1 - p) = -((M : ℝ) * p) by ring]
    refine (Finset.sum_le_sum hcell).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (geom_sum_le_of_one_lt h2p_gt M) (by positivity)).trans_eq ?_
    rw [← Real.rpow_natCast ((2 : ℝ) ^ p) M, ← Real.rpow_mul two_pos.le, mul_comm p (M : ℝ),
      ← mul_div_assoc, mul_assoc (6 ^ p), ← Real.rpow_add two_pos, neg_add_cancel,
      Real.rpow_zero, mul_one]
  have h_double : (∑ l ∈ Finset.range M, ∑ k ∈ Finset.range l,
      ∫ x in dyadicCylinder (l + 1) (cantorBitVec k + cantorBitVec l),
        |walshFejerMean m a x| ^ p ∂cantorMeasure) ≤
      (5 ^ p / (2 * ((2 : ℝ) ^ p - 1))) * ((2 : ℝ) ^ ((M : ℝ) * (1 - p)) / (m : ℝ) ^ p) *
        (∑ l ∈ Finset.range M, ((2 : ℝ) ^ (2 * p - 1)) ^ l) := by
    have houter : ∀ l ∈ Finset.range M,
        (∑ k ∈ Finset.range l, ∫ x in dyadicCylinder (l + 1) (cantorBitVec k + cantorBitVec l),
          |walshFejerMean m a x| ^ p ∂cantorMeasure) ≤
        (5 ^ p / (2 * ((2 : ℝ) ^ p - 1))) * ((2 : ℝ) ^ ((M : ℝ) * (1 - p)) / (m : ℝ) ^ p) *
          ((2 : ℝ) ^ (2 * p - 1)) ^ l := fun l hl ↦ by
      have hlM : l < M := Finset.mem_range.mp hl
      have hinner : ∀ k ∈ Finset.range l,
          ∫ x in dyadicCylinder (l + 1) (cantorBitVec k + cantorBitVec l),
            |walshFejerMean m a x| ^ p ∂cantorMeasure ≤
          ((5 ^ p / 2) * ((2 : ℝ) ^ ((M : ℝ) * (1 - p)) / (m : ℝ) ^ p) *
            ((2 : ℝ) ^ (p - 1)) ^ l) * ((2 : ℝ) ^ p) ^ k := fun k hk ↦ by
        have hmono := setIntegral_mono_on hint.integrableOn
          (integrableOn_const (hs := measure_ne_top _ _)) (measurableSet_dyadicCylinder (l + 1) _)
          fun x hx ↦ Real.rpow_le_rpow (abs_nonneg _)
            (abs_walshFejerMean_atom_le_of_bitPair ha (Finset.mem_range.mp hk) hlM hm hx) hp.le
        rw [setIntegral_const, smul_eq_mul, cantorMeasure_real_dyadicCylinder] at hmono
        refine hmono.trans_eq ?_
        rw [pow_succ, inv_pow, Real.div_rpow (by positivity) hm_pos.le,
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul two_pos.le, hexp_M,
          pow_add 2 k l, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast 2 k, ← Real.rpow_mul two_pos.le, mul_comm (k : ℝ) p,
          Real.rpow_mul two_pos.le, Real.rpow_natCast, ← Real.rpow_natCast 2 l,
          ← Real.rpow_mul two_pos.le, ← Real.rpow_neg two_pos.le,
          ← Real.rpow_natCast ((2 : ℝ) ^ (p - 1)) l, ← Real.rpow_mul two_pos.le,
          show ((2 : ℝ) ^ (-(l : ℝ)) * 2⁻¹) *
              (5 ^ p * (((2 : ℝ) ^ p) ^ k * (2 : ℝ) ^ ((l : ℝ) * p)) *
                (2 : ℝ) ^ ((M : ℝ) * (1 - p)) / (m : ℝ) ^ p) =
            ((5 ^ p / 2) * ((2 : ℝ) ^ ((M : ℝ) * (1 - p)) / (m : ℝ) ^ p) *
              ((2 : ℝ) ^ (-(l : ℝ)) * (2 : ℝ) ^ ((l : ℝ) * p))) * ((2 : ℝ) ^ p) ^ k by ring,
          ← Real.rpow_add two_pos, show -(l : ℝ) + (l : ℝ) * p = (p - 1) * (l : ℝ) by ring]
      refine (Finset.sum_le_sum hinner).trans ?_
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (geom_sum_le_of_one_lt h2p_gt l) (by positivity)).trans_eq
        ?_
      have hll : ((2 : ℝ) ^ (p - 1)) ^ l * ((2 : ℝ) ^ p) ^ l = ((2 : ℝ) ^ (2 * p - 1)) ^ l := by
        rw [← mul_pow, ← Real.rpow_add two_pos]
        exact congrArg (· ^ l) (congrArg ((2 : ℝ) ^ ·) (by ring))
      rw [← hll]; field_simp [h2p_pos.ne', hm_pos.ne']
    exact (Finset.sum_le_sum houter).trans_eq (Finset.mul_sum _ _ _).symm
  exact add_le_add h_double h_single

/-- Off-support $L^p$ integral bound on $(I_M)^c$ for Walsh–Fejér means of an origin-centered
zero-mean dyadic $p$-atom when $0 < p \le 1 / 2$ and $2^M < m$:
$\int_{(I_M)^c} |\sigma_m a(x)|^p \, d\mu(x) \le
c \, 2^{M(1 - p)} M^{\lfloor 1 / 2 + p \rfloor} / m^p + c$. -/
theorem exists_setIntegral_compl_abs_walshFejerMean_atom_rpow_le {p : ℝ} (hp : 0 < p)
    (hp_half : p ≤ 1 / 2) :
    ∃ c > 0, ∀ {M m : ℕ} {a : CantorGroup → ℝ},
      IsZeroMeanDyadicAtom p M 0 a → 2 ^ M < m →
        ∫ x in (originDyadicCylinder M)ᶜ, |walshFejerMean m a x| ^ p ∂cantorMeasure ≤
          c * (2 : ℝ) ^ ((M : ℝ) * (1 - p)) * (M : ℝ) ^ (⌊(1 / 2 + p : ℝ)⌋₊) / (m : ℝ) ^ p + c := by
  have h2p_pos : 0 < (2 : ℝ) ^ p - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hp)
  let c₁ : ℝ := 5 ^ p / (2 * ((2 : ℝ) ^ p - 1))
  let c₂ : ℝ := 6 ^ p / ((2 : ℝ) ^ p - 1)
  have hc₁_pos : 0 < c₁ := by positivity
  rcases lt_or_eq_of_le hp_half with hp_lt | rfl
  · let q : ℝ := (2 : ℝ) ^ (2 * p - 1)
    have hq_pos : 0 < q := by positivity
    have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have h1q : 0 < 1 - q := sub_pos.mpr hq_lt
    let c : ℝ := max (c₁ / (1 - q)) c₂
    refine ⟨c, lt_of_lt_of_le (div_pos hc₁_pos h1q) (le_max_left _ _), fun {M m a} ha hm ↦ ?_⟩
    have haux := setIntegral_compl_abs_walshFejerMean_atom_rpow_le_aux hp ha hm
    have hsum_q : ∑ l ∈ Finset.range M, q ^ l ≤ 1 / (1 - q) := by
      have hne : q - 1 ≠ 0 := by linarith
      rw [geom_sum_eq hq_lt.ne,
        show (q ^ M - 1) / (q - 1) = (1 - q ^ M) / (1 - q) by field_simp [hne, h1q.ne']; ring,
        div_le_div_iff_of_pos_right h1q]
      linarith [pow_nonneg hq_pos.le M]
    rw [Nat.floor_eq_zero.mpr (by linarith : (1 / 2 + p : ℝ) < 1), pow_zero, mul_one]
    refine haux.trans (add_le_add ?_ (le_max_right _ _))
    calc c₁ * ((2 : ℝ) ^ ((M : ℝ) * (1 - p)) / (m : ℝ) ^ p) * (∑ l ∈ Finset.range M, q ^ l)
        ≤ (c₁ / (1 - q)) * ((2 : ℝ) ^ ((M : ℝ) * (1 - p)) / (m : ℝ) ^ p) :=
          (mul_le_mul_of_nonneg_left hsum_q (by positivity)).trans_eq (by ring)
      _ ≤ c * (2 : ℝ) ^ ((M : ℝ) * (1 - p)) / (m : ℝ) ^ p := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · let c : ℝ := max c₁ c₂
    refine ⟨c, lt_of_lt_of_le hc₁_pos (le_max_left _ _), fun {M m a} ha hm ↦ ?_⟩
    have haux := setIntegral_compl_abs_walshFejerMean_atom_rpow_le_aux hp ha hm
    rw [show ∑ l ∈ Finset.range M, ((2 : ℝ) ^ (2 * (1 / 2 : ℝ) - 1)) ^ l = (M : ℝ) by norm_num]
      at haux
    rw [show ⌊(1 / 2 + (1 / 2 : ℝ))⌋₊ = 1 by norm_num, pow_one]
    refine haux.trans (add_le_add ?_ (le_max_right _ _))
    rw [show c₁ * ((2 : ℝ) ^ ((M : ℝ) * (1 - 1 / 2)) / (m : ℝ) ^ (1 / 2 : ℝ)) * (M : ℝ) =
        c₁ * ((2 : ℝ) ^ ((M : ℝ) * (1 - 1 / 2)) * (M : ℝ) / (m : ℝ) ^ (1 / 2 : ℝ)) by ring,
      show c * (2 : ℝ) ^ ((M : ℝ) * (1 - 1 / 2)) * (M : ℝ) / (m : ℝ) ^ (1 / 2 : ℝ) =
        c * ((2 : ℝ) ^ ((M : ℝ) * (1 - 1 / 2)) * (M : ℝ) / (m : ℝ) ^ (1 / 2 : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-! ### 3. Shared Fejér Atomic Subadditivity, $L^\infty$ Contraction, and Tail Sums -/

private lemma ennreal_tsum_rpow_le_aux {ι : Type*} (u : ι → ℝ≥0∞) {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) : (∑' k, u k) ^ p ≤ ∑' k, u k ^ p := by
  rw [tsum_eq_iSup_sum, ENNReal.iSup_rpow_of_pos hp]
  refine iSup_le fun s ↦ (?_ : (∑ k ∈ s, u k) ^ p ≤ ∑ k ∈ s, u k ^ p).trans (sum_le_tsum s)
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hp]
  | insert i t hit ih =>
    rw [Finset.sum_insert hit, Finset.sum_insert hit]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1).trans (add_le_add_right ih _)

private lemma abs_walshFejerMean_le_two_mul_toReal_eLpNorm_top {f : CantorGroup → ℝ}
    (hf : MemLp f ⊤ cantorMeasure) (m : ℕ) (x : CantorGroup) :
    |walshFejerMean m f x| ≤ 2 * (eLpNorm f ⊤ cantorMeasure).toReal := by
  let R : ℝ := (eLpNorm f ⊤ cantorMeasure).toReal
  have hR_nn : 0 ≤ R := ENNReal.toReal_nonneg
  have hae : ∀ᵐ t ∂cantorMeasure, |f t| ≤ R := by
    filter_upwards [ae_eNorm_le_eLpNorm_top hf.aestronglyMeasurable] with t ht
    rw [← ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne, Real.eNorm_eq_ofReal_abs] at ht
    exact (ENNReal.ofReal_le_ofReal_iff hR_nn).mp ht
  have hint_f : Integrable f cantorMeasure := hf.integrable le_top
  have hint_ker : Integrable (fun t ↦ |walshFejerKernel m (x + t)|) cantorMeasure :=
    (measurePreserving_add_left_cantorMeasure x).integrable_comp_of_integrable
      (integrable_walshFejerKernel m).abs
  have hint_prod : Integrable (fun t ↦ |f t * walshFejerKernel m (x + t)|) cantorMeasure := by
    refine Integrable.mono' (hint_ker.const_mul R)
      (hint_f.aestronglyMeasurable.mul
        ((measurable_walshFejerKernel m).comp (measurable_const_add x)).aestronglyMeasurable).norm
      ?_
    filter_upwards [hae] with t ht
    rw [Real.norm_eq_abs, abs_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
  rw [walshFejerMean_eq_integral_fejer m hint_f x]
  refine abs_integral_le_integral_abs.trans <|
    (integral_mono_ae hint_prod (hint_ker.const_mul R) ?_).trans ?_
  · filter_upwards [hae] with t ht
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
  · rw [integral_const_mul, integral_add_left_cantorMeasure x (fun t ↦ |walshFejerKernel m t|),
      mul_comm 2 R]
    exact mul_le_mul_of_nonneg_left (integral_abs_walshFejerKernel_le_two m) hR_nn

private lemma eLpNorm_walshFejerMean_top_le (m : ℕ) {f : CantorGroup → ℝ}
    (hf : MemLp f ⊤ cantorMeasure) :
    eLpNorm (walshFejerMean m f) ⊤ cantorMeasure ≤
      ENNReal.ofReal 2 * eLpNorm f ⊤ cantorMeasure :=
  (eLpNorm_top_le_of_forall (measurable_walshFejerMean m f)
    (abs_walshFejerMean_le_two_mul_toReal_eLpNorm_top hf m)).trans_eq <| by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne]

private lemma ofReal_abs_fejerMean_rpow_le_of_atomic {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    {a : ℕ → CantorGroup → ℝ} (ha : ∀ k, IsSimpleDyadicAtom p (a k)) {μ_seq : ℕ → ℝ}
    (hμ : Summable (fun k ↦ |μ_seq k| ^ p)) {F : DyadicMartingale}
    (hF : ∀ n x, HasSum (fun k ↦ μ_seq k * walshPartialSum (2 ^ n) (a k) x) (F n x))
    (m : ℕ) (x : CantorGroup) :
    ENNReal.ofReal (|F.fejerMean m x| ^ p) ≤
      ∑' k, ENNReal.ofReal (|μ_seq k| ^ p) * ENNReal.ofReal (|walshFejerMean m (a k) x| ^ p) := by
  have hsum := DyadicMartingale.hasSum_fejerMean_of_atomic hp hp1 ha hμ hF m x
  have hsum1 := summable_abs_of_summable_rpow hp hp1 hμ
  have hatom_bdd : ∀ k, |walshFejerMean m (a k) x| ≤ 2 * (2 : ℝ) ^ ((m : ℝ) / p) := fun k ↦ by
    have hm_le : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
    rw [show walshFejerMean m (a k) x = walshFejerMean m (walshPartialSum (2 ^ m) (a k)) x by
      rw [walshFejerMean_def, walshFejerMean_def]
      exact congrArg (_ * ·) (Finset.sum_congr rfl fun j hj ↦ by
        rw [walshPartialSum_walshPartialSum, min_eq_left ((Finset.mem_Icc.mp hj).2.trans hm_le)])]
    have hmem : MemLp (walshPartialSum (2 ^ m) (a k)) ⊤ cantorMeasure :=
      MemLp.of_bound (measurable_walshPartialSum (2 ^ m) (a k)).aestronglyMeasurable
        ((2 : ℝ) ^ ((m : ℝ) / p)) (Eventually.of_forall fun y ↦ by
          simpa [Real.norm_eq_abs] using (ha k).abs_walshPartialSum_two_pow_le hp m y)
    exact (abs_walshFejerMean_le_two_mul_toReal_eLpNorm_top hmem m x).trans
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (by positivity)
        (eLpNorm_top_le_of_forall (measurable_walshPartialSum _ _)
          ((ha k).abs_walshPartialSum_two_pow_le hp m))) zero_le_two)
  have habs_sum : Summable (fun k ↦ |μ_seq k * walshFejerMean m (a k) x|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun k ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hatom_bdd k) (abs_nonneg _))
      (hsum1.mul_right _)
  have habs : |F.fejerMean m x| ≤ ∑' k, |μ_seq k * walshFejerMean m (a k) x| := by
    change ‖F.fejerMean m x‖ ≤ ∑' k, ‖μ_seq k * walshFejerMean m (a k) x‖
    rw [← hsum.tsum_eq]; exact norm_tsum_le_tsum_norm habs_sum
  have hle_ofReal : ENNReal.ofReal |F.fejerMean m x| ≤
      ∑' k, ENNReal.ofReal |μ_seq k| * ENNReal.ofReal |walshFejerMean m (a k) x| := by
    refine (ENNReal.ofReal_le_ofReal habs).trans_eq ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) habs_sum]
    exact tsum_congr fun k ↦ by rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
  rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  exact (ENNReal.rpow_le_rpow hle_ofReal hp.le).trans <|
    (ennreal_tsum_rpow_le_aux _ hp hp1).trans_eq <| tsum_congr fun k ↦ by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]

private lemma setLIntegral_compl_dyadicCylinder_eq_origin (M : ℕ) (x₀ : CantorGroup)
    (g : CantorGroup → ℝ≥0∞) :
    ∫⁻ x in (dyadicCylinder M x₀)ᶜ, g x ∂cantorMeasure =
      ∫⁻ y in (originDyadicCylinder M)ᶜ, g (x₀ + y) ∂cantorMeasure := by
  rw [← lintegral_indicator (measurableSet_dyadicCylinder M x₀).compl,
    ← lintegral_add_left_cantorMeasure x₀ ((dyadicCylinder M x₀)ᶜ.indicator g),
    ← lintegral_indicator (measurableSet_originDyadicCylinder M).compl]
  refine lintegral_congr fun y ↦ ?_
  have hmem : x₀ + y ∈ dyadicCylinder M x₀ ↔ y ∈ originDyadicCylinder M := by
    rw [← Set.mem_preimage, preimage_add_left_dyadicCylinder, CantorGroup.add_self_eq_zero,
      originDyadicCylinder_def]
  by_cases hy : y ∈ originDyadicCylinder M
  · rw [Set.indicator_of_notMem (fun h : x₀ + y ∈ (dyadicCylinder M x₀)ᶜ ↦ h (hmem.mpr hy)),
      Set.indicator_of_notMem (fun h : y ∈ (originDyadicCylinder M)ᶜ ↦ h hy)]
  · rw [Set.indicator_of_mem (Set.mem_compl hy),
      Set.indicator_of_mem (Set.mem_compl (mt hmem.mp hy))]

private lemma walshFejerMean_add_left_eq (m : ℕ) (f : CantorGroup → ℝ) (x₀ y : CantorGroup) :
    walshFejerMean m f (x₀ + y) = walshFejerMean m (fun z ↦ f (x₀ + z)) y := by
  have h := walshFejerMean_comp_add m f x₀ y; simp_rw [add_comm _ x₀] at h; exact h.symm

private lemma sum_Icc_inv_le_one_add_log : ∀ {n : ℕ}, 1 ≤ n →
    ∑ m ∈ Finset.Icc 1 n, ((m : ℝ)⁻¹) ≤ 1 + Real.log (n : ℝ)
  | 0, hn => absurd hn (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := sum_Icc_inv_le_one_add_log (n := k + 1) (by omega)
    rw [show Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
    have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hk2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk1 hk2)
    rw [Real.log_div hk1.ne' hk2.ne',
      show ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 = -(((k + 2 : ℕ) : ℝ)⁻¹) by
        push_cast; field_simp [hk2.ne']; ring] at hlog
    linarith

private lemma sum_Icc_rpow_neg_one_sub_le {r : ℝ} (hr : 0 < r) {K : ℕ} (hK : 1 ≤ K) (n : ℕ) :
    ∑ m ∈ Finset.Icc (K + 1) n, 1 / (m : ℝ) ^ (1 + r) ≤ (K : ℝ) ^ (-r) / r := by
  rcases lt_or_ge n (K + 1) with hlt | hge
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · have hterm : ∀ m ∈ Finset.Icc (K + 1) n,
        1 / (m : ℝ) ^ (1 + r) ≤ (((m - 1 : ℕ) : ℝ) ^ (-r) - (m : ℝ) ^ (-r)) / r := fun m hm ↦ by
      have hm_ge : K + 1 ≤ m := (Finset.mem_Icc.mp hm).1
      let a : ℝ := ((m - 1 : ℕ) : ℝ)
      have ha_pos : 0 < a := by dsimp only [a]; exact_mod_cast (show 0 < m - 1 by omega)
      have ham : a + 1 = (m : ℝ) := by
        dsimp only [a]; rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (-r)) _
        (by linarith : a < a + 1)
        (continuousOn_id.rpow_const fun t ht ↦ Or.inl (lt_of_lt_of_le ha_pos ht.1).ne')
        (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_trans ha_pos ht.1).ne'))
      have heq : (a ^ (-r) - (a + 1) ^ (-r)) / r = c ^ (-r - 1) := by
        rw [add_sub_cancel_left, div_one] at hslope; field_simp [hr.ne']; linarith
      rw [← ham, one_div, ← Real.rpow_neg (by positivity), show -(1 + r) = -r - 1 by ring, heq]
      exact Real.rpow_le_rpow_of_nonpos (lt_trans ha_pos hc.1) hc.2.le (by linarith)
    have htele : ∀ d : ℕ,
        ∑ m ∈ Finset.Icc (K + 1) (K + 1 + d), (((m - 1 : ℕ) : ℝ) ^ (-r) - (m : ℝ) ^ (-r)) =
          (K : ℝ) ^ (-r) - ((K + 1 + d : ℕ) : ℝ) ^ (-r) := fun d ↦ by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [show Finset.Icc (K + 1) (K + 1 + (d + 1)) =
            insert (K + 1 + d + 1) (Finset.Icc (K + 1) (K + 1 + d)) by
              ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), ih, Nat.add_sub_cancel,
          show K + 1 + d + 1 = K + 1 + (d + 1) by omega]; ring
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_div, htele d, div_le_div_iff_of_pos_right hr]
    linarith [Real.rpow_nonneg (Nat.cast_nonneg (K + 1 + d)) (-r)]

/-! ### 4. Strong $L^p$ Convergence of Walsh–Fejér Means for $0 < p \le 1 / 2$ -/

namespace DyadicMartingale

/-- Level-$1$ Fejér mean contraction $\|\sigma_1 F\|_{L^p(G)} \le \|F\|_{H_p(G)}$ for $0 < p$. -/
theorem eLpNorm_fejerMean_one_le_hardyENNorm {p : ℝ} (hp : 0 < p) (F : DyadicMartingale) :
    eLpNorm (F.fejerMean 1) (ENNReal.ofReal p) cantorMeasure ≤ F.hardyENNorm p := by
  have hfejer : F.fejerMean 1 = F 0 := funext fun x ↦ by
    rw [DyadicMartingale.fejerMean_def, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one,
      inv_one, one_mul, ← pow_zero 2, F.partialSum_two_pow 0]
  have hle : eLpNorm (F.fejerMean 1) (ENNReal.ofReal p) cantorMeasure ^ p ≤
      F.hardyENNorm p ^ p := by
    rw [hfejer, eLpNorm_rpow_eq_lintegral hp (F.measurable 0), F.hardyENNorm_rpow_eq_lintegral hp]
    exact lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (F.le_maximalFun 0 x) hp.le
  have h1 := ENNReal.rpow_le_rpow hle (one_div_nonneg.mpr hp.le)
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one,
    ENNReal.rpow_one] at h1

private lemma tsum_finsetSum_ennreal {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ≥0∞) :
    (∑ i ∈ s, ∑' k, f i k) = ∑' k, ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, ih, ← tsum_add]; simp [hat]

/-- Strong $L^p$ Cesàro–Fejér convergence bound on $H_p(G)$ for $0 < p \le 1 / 2$: there exists
$c > 0$ depending only on $p$ such that for every dyadic martingale $F$ and every $n \ge 2$,
$$\frac{1}{\log^{\lfloor 1 / 2 + p \rfloor} n} \sum_{m=1}^n \frac{\|\sigma_m F\|_{L^p(G)}^p}
  {m^{2 - 2p}} \le c \, \|F\|_{H_p(G)}^p.$$ -/
theorem exists_sum_eLpNorm_fejerMean_le_hardyENNorm {p : ℝ} (hp : 0 < p)
    (hp_half : p ≤ 1 / 2) :
    ∃ c > 0, ∀ (F : DyadicMartingale) (n : ℕ), 2 ≤ n →
      (∑ m ∈ Finset.Icc 1 n,
          eLpNorm (F.fejerMean m) (ENNReal.ofReal p) cantorMeasure ^ p /
            ENNReal.ofReal ((m : ℝ) ^ (2 - 2 * p))) /
        ENNReal.ofReal (Real.log (n : ℝ) ^ (⌊(1 / 2 + p : ℝ)⌋₊)) ≤
      ENNReal.ofReal c * F.hardyENNorm p ^ p := by
  have hp1 : p ≤ 1 := hp_half.trans (by norm_num)
  let e : ℕ := ⌊(1 / 2 + p : ℝ)⌋₊
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := exists_setIntegral_compl_abs_walshFejerMean_atom_rpow_le hp hp_half
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C₁ : ℝ := if p < 1 / 2 then 1 + 1 / (1 - 2 * p) else (Real.log 2)⁻¹ + 1
  have hC₁_pos : 0 < C₁ := by
    dsimp only [C₁]; split_ifs with hlt
    · have : 0 < 1 - 2 * p := by linarith
      positivity
    · positivity
  have hC₁_bound : ∀ {n : ℕ}, 2 ≤ n →
      (Real.log (n : ℝ) ^ e)⁻¹ * (∑ m ∈ Finset.Icc 1 n, 1 / (m : ℝ) ^ (2 - 2 * p)) ≤ C₁ := by
    intro n hn
    have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log two_pos (by exact_mod_cast hn)
    have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2_pos hlog_ge
    dsimp only [C₁]; split_ifs with hlt
    · rw [show e = 0 from Nat.floor_eq_zero.mpr (by linarith), pow_zero, inv_one, one_mul,
        show Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow, div_one]
      have htail := sum_Icc_rpow_neg_one_sub_le (by linarith : 0 < 1 - 2 * p) (le_rfl : 1 ≤ 1) n
      rw [Nat.cast_one, Real.one_rpow, show (1 : ℝ) + (1 - 2 * p) = 2 - 2 * p by ring] at htail
      linarith
    · have hp_eq : p = 1 / 2 := le_antisymm hp_half (not_lt.mp hlt)
      rw [show e = 1 by dsimp only [e]; rw [hp_eq]; norm_num, pow_one, hp_eq,
        show (2 : ℝ) - 2 * (1 / 2 : ℝ) = 1 by ring]
      simp_rw [Real.rpow_one, one_div]
      have hstep : (Real.log (n : ℝ))⁻¹ * ∑ m ∈ Finset.Icc 1 n, ((m : ℝ)⁻¹) ≤
          (Real.log (n : ℝ))⁻¹ + 1 :=
        (mul_le_mul_of_nonneg_left (sum_Icc_inv_le_one_add_log (by omega))
          (inv_nonneg.mpr hlog_pos.le)).trans_eq (by field_simp [hlog_pos.ne'])
      linarith [inv_anti₀ hlog2_pos hlog_ge]
  let A : ℝ := 2 * C₁ ^ (1 / p)
  have hA : 0 ≤ A := by positivity
  let B : ℝ := (c₀ / (1 - p)) * ((Real.log 2)⁻¹) ^ e + c₀ * C₁
  have hB : 0 ≤ B := by
    have : 0 < 1 - p := by linarith
    positivity
  obtain ⟨C, hC_pos, hweisz⟩ := exists_const_lemma_weisz hp hp1 hA hB
  refine ⟨C ^ p, Real.rpow_pos_of_pos hC_pos p, fun F n hn ↦ ?_⟩
  let Ln : ℝ := Real.log (n : ℝ) ^ e
  have hlog2_le : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log two_pos (by exact_mod_cast hn)
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2_pos hlog2_le
  have hLn_pos : 0 < Ln := pow_pos hlog_pos e
  let Sn : DyadicMartingale → CantorGroup → ℝ := fun G x ↦
    Ln⁻¹ * ∑ m ∈ Finset.Icc 1 n, |G.fejerMean m x| ^ p / (m : ℝ) ^ (2 - 2 * p)
  let Tn : DyadicMartingale → CantorGroup → ℝ := fun G x ↦ (Sn G x) ^ (1 / p)
  have hSn_nn : ∀ G x, 0 ≤ Sn G x := fun G x ↦
    mul_nonneg (inv_nonneg.mpr hLn_pos.le)
      (Finset.sum_nonneg fun m _ ↦ div_nonneg (by positivity) (by positivity))
  have hTn_rpow : ∀ G x, |Tn G x| ^ p = Sn G x := fun G x ↦ by
    dsimp only [Tn]
    rw [abs_of_nonneg (Real.rpow_nonneg (hSn_nn G x) _), ← Real.rpow_mul (hSn_nn G x),
      one_div_mul_cancel hp.ne', Real.rpow_one]
  have hTn_meas : ∀ G, Measurable (Tn G) := fun G ↦
    (measurable_const.mul (Finset.measurable_sum _ fun m _ ↦
      ((G.measurable_fejerMean m).norm.pow_const p).div_const _)).pow_const (1 / p)
  have hweisz_Tn : eLpNorm (Tn F) (ENNReal.ofReal p) cantorMeasure ≤
      ENNReal.ofReal C * F.hardyENNorm p := by
    refine hweisz Tn hTn_meas ?_ ?_ ?_ F
    · intro a μ_seq G ha hμ hG x
      simp_rw [hTn_rpow]
      have hofSn : ∀ H : DyadicMartingale, ENNReal.ofReal (Sn H x) =
          ENNReal.ofReal Ln⁻¹ * ∑ m ∈ Finset.Icc 1 n,
            ENNReal.ofReal (((m : ℝ) ^ (2 - 2 * p))⁻¹) * ENNReal.ofReal (|H.fejerMean m x| ^ p) :=
        fun H ↦ by
          dsimp only [Sn]
          rw [ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
          exact congrArg (_ * ·) (Finset.sum_congr rfl fun m _ ↦ by
            rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity)])
      rw [hofSn G, Finset.mul_sum]
      have hpt_m : ∀ m ∈ Finset.Icc 1 n,
          ENNReal.ofReal Ln⁻¹ * (ENNReal.ofReal (((m : ℝ) ^ (2 - 2 * p))⁻¹) *
            ENNReal.ofReal (|G.fejerMean m x| ^ p)) ≤
          ∑' k, ENNReal.ofReal (|μ_seq k| ^ p) *
            (ENNReal.ofReal Ln⁻¹ * (ENNReal.ofReal (((m : ℝ) ^ (2 - 2 * p))⁻¹) *
              ENNReal.ofReal
                (|(DyadicMartingale.regular (a k)).fejerMean m x| ^ p))) := fun m _ ↦ by
        have hsub_m := ofReal_abs_fejerMean_rpow_le_of_atomic hp hp1 ha hμ hG m x
        simp_rw [← DyadicMartingale.fejerMean_regular] at hsub_m
        refine (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsub_m zero_le) zero_le).trans_eq ?_
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun k ↦ by ring
      refine (Finset.sum_le_sum hpt_m).trans_eq ?_
      rw [tsum_finsetSum_ennreal]
      exact tsum_congr fun k ↦ by
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← hofSn (DyadicMartingale.regular (a k))]
    · intro f hf
      let R : ℝ := (eLpNorm f ⊤ cantorMeasure).toReal
      have hpt : ∀ x, |Tn (DyadicMartingale.regular f) x| ≤ A * R := fun x ↦ by
        have hSn_le : Sn (DyadicMartingale.regular f) x ≤ C₁ * (2 * R) ^ p := by
          dsimp only [Sn]
          have hterm : ∀ m ∈ Finset.Icc 1 n,
              |(DyadicMartingale.regular f).fejerMean m x| ^ p / (m : ℝ) ^ (2 - 2 * p) ≤
                (2 * R) ^ p * (1 / (m : ℝ) ^ (2 - 2 * p)) := fun m _ ↦ by
            rw [DyadicMartingale.fejerMean_regular, mul_one_div]
            exact div_le_div_of_nonneg_right
              (Real.rpow_le_rpow (abs_nonneg _)
                (abs_walshFejerMean_le_two_mul_toReal_eLpNorm_top hf m x) hp.le) (by positivity)
          calc Ln⁻¹ * ∑ m ∈ Finset.Icc 1 n,
                  |(DyadicMartingale.regular f).fejerMean m x| ^ p / (m : ℝ) ^ (2 - 2 * p)
              ≤ (2 * R) ^ p * (Ln⁻¹ * ∑ m ∈ Finset.Icc 1 n, 1 / (m : ℝ) ^ (2 - 2 * p)) := by
                refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm)
                  (by positivity)).trans_eq ?_
                rw [← Finset.mul_sum]; ring
            _ ≤ C₁ * (2 * R) ^ p := by
                rw [mul_comm C₁]
                exact mul_le_mul_of_nonneg_left (hC₁_bound hn) (by positivity)
        rw [abs_of_nonneg (Real.rpow_nonneg (hSn_nn _ x) _)]
        refine (Real.rpow_le_rpow (hSn_nn _ x) hSn_le (one_div_nonneg.mpr hp.le)).trans_eq ?_
        rw [Real.mul_rpow hC₁_pos.le (by positivity), ← Real.rpow_mul (by positivity),
          mul_one_div_cancel hp.ne', Real.rpow_one]
        dsimp only [A]; ring
      refine (eLpNorm_top_le_of_forall (hTn_meas (DyadicMartingale.regular f)) hpt).trans_eq ?_
      rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne]
    · intro M x₀ a ha
      let a₀ : CantorGroup → ℝ := fun y ↦ a (x₀ + y)
      have ha₀ : IsZeroMeanDyadicAtom p M 0 a₀ := ha.comp_add_self
      rw [setLIntegral_compl_dyadicCylinder_eq_origin M x₀]
      have hshift : ∀ y,
          ‖Tn (DyadicMartingale.regular a) (x₀ + y)‖ₑ ^ p =
            ENNReal.ofReal (Sn (DyadicMartingale.regular a₀) y) := fun y ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le,
          hTn_rpow]
        congr 1; dsimp only [Sn]; congr 1
        exact Finset.sum_congr rfl fun m _ ↦ by
          rw [DyadicMartingale.fejerMean_regular, DyadicMartingale.fejerMean_regular,
            walshFejerMean_add_left_eq]
      simp_rw [hshift]
      have hint_Sn :
          IntegrableOn (Sn (DyadicMartingale.regular a₀)) (originDyadicCylinder M)ᶜ
            cantorMeasure :=
        ((integrable_finsetSum _ fun m _ ↦
          (integrable_abs_fejerMean_rpow hp (DyadicMartingale.regular a₀) m).div_const _).const_mul
          _).integrableOn
      rw [← ofReal_integral_eq_lintegral_ofReal hint_Sn
        (Eventually.of_forall fun y ↦ hSn_nn (DyadicMartingale.regular a₀) y)]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [Sn]
      rw [integral_const_mul, integral_finsetSum _ fun m _ ↦
        ((integrable_abs_fejerMean_rpow hp (DyadicMartingale.regular a₀) m).div_const
          _).integrableOn]
      simp_rw [DyadicMartingale.fejerMean_regular, integral_div]
      rcases le_or_gt n (2 ^ M) with hn_le | hn_gt
      · rw [Finset.sum_eq_zero fun m hm ↦ by
          rw [ha₀.walshFejerMean_eq_zero_of_le ((Finset.mem_Icc.mp hm).2.trans hn_le)]
          simp [Real.zero_rpow hp.ne'], mul_zero]
        exact hB
      · have h2M_pos : 0 < 2 ^ M := Nat.two_pow_pos M
        have hsplit : Finset.Icc 1 n = Finset.Icc 1 (2 ^ M) ∪ Finset.Icc (2 ^ M + 1) n := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc 1 (2 ^ M)) (Finset.Icc (2 ^ M + 1) n) := by
          rw [Finset.disjoint_left]; simp only [Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_union hdisj, Finset.sum_eq_zero fun m hm ↦ by
          rw [ha₀.walshFejerMean_eq_zero_of_le (Finset.mem_Icc.mp hm).2]
          simp [Real.zero_rpow hp.ne'], zero_add]
        have hterm_le : ∀ m ∈ Finset.Icc (2 ^ M + 1) n,
            (∫ y in (originDyadicCylinder M)ᶜ, |walshFejerMean m a₀ y| ^ p ∂cantorMeasure) /
              (m : ℝ) ^ (2 - 2 * p) ≤
            c₀ * (2 : ℝ) ^ ((M : ℝ) * (1 - p)) * (M : ℝ) ^ e * (1 / (m : ℝ) ^ (2 - p)) +
              c₀ * (1 / (m : ℝ) ^ (2 - 2 * p)) := fun m hm ↦ by
          have hm_gt : 2 ^ M < m := by have := (Finset.mem_Icc.mp hm).1; omega
          have hm_pos : (0 : ℝ) < m := by exact_mod_cast lt_trans h2M_pos hm_gt
          refine (div_le_div_of_nonneg_right (hc₀ ha₀ hm_gt) (by positivity)).trans_eq ?_
          rw [add_div, div_div, ← Real.rpow_add hm_pos, show p + (2 - 2 * p) = 2 - p by ring]; ring
        have hsum_le := (Finset.sum_le_sum hterm_le).trans_eq Finset.sum_add_distrib
        rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
        have htail1 := sum_Icc_rpow_neg_one_sub_le (by linarith : 0 < 1 - p)
          (Nat.one_le_two_pow (n := M)) n
        rw [show (1 : ℝ) + (1 - p) = 2 - p by ring, Nat.cast_pow, Nat.cast_ofNat,
          ← Real.rpow_natCast 2 M, ← Real.rpow_mul two_pos.le] at htail1
        have hcancel_M : (2 : ℝ) ^ ((M : ℝ) * (1 - p)) *
            ((2 : ℝ) ^ ((M : ℝ) * -(1 - p)) / (1 - p)) = 1 / (1 - p) := by
          rw [mul_div_assoc', ← Real.rpow_add two_pos,
            show (M : ℝ) * (1 - p) + (M : ℝ) * -(1 - p) = 0 by ring, Real.rpow_zero]
        have hM_log : (M : ℝ) / Real.log (n : ℝ) ≤ (Real.log 2)⁻¹ := by
          have h2M_lt : (2 : ℝ) ^ M < (n : ℝ) := by exact_mod_cast hn_gt
          have hlog_pow : (M : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
            simpa [Real.log_pow] using Real.log_le_log (by positivity) h2M_lt.le
          rw [div_le_iff₀ hlog_pos, show (M : ℝ) = ((M : ℝ) * Real.log 2) * (Real.log 2)⁻¹ by
              field_simp [hlog2_pos.ne'], mul_comm (Real.log 2)⁻¹]
          exact mul_le_mul_of_nonneg_right hlog_pow (by positivity)
        have hMe_le : Ln⁻¹ * (M : ℝ) ^ e ≤ ((Real.log 2)⁻¹) ^ e := by
          dsimp only [Ln]; rw [← inv_pow, ← mul_pow, ← div_eq_inv_mul]
          exact pow_le_pow_left₀ (by positivity) hM_log e
        have hpart1 : Ln⁻¹ * (c₀ * (2 : ℝ) ^ ((M : ℝ) * (1 - p)) * (M : ℝ) ^ e *
              ∑ m ∈ Finset.Icc (2 ^ M + 1) n, 1 / (m : ℝ) ^ (2 - p)) ≤
            (c₀ / (1 - p)) * ((Real.log 2)⁻¹) ^ e := by
          refine ((mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left htail1 (by positivity)) (by positivity)).trans_eq
            (show _ = c₀ * ((2 : ℝ) ^ ((M : ℝ) * (1 - p)) *
              ((2 : ℝ) ^ ((M : ℝ) * -(1 - p)) / (1 - p))) * (Ln⁻¹ * (M : ℝ) ^ e) by ring)).trans ?_
          rw [hcancel_M, show c₀ * (1 / (1 - p)) = c₀ / (1 - p) by ring]
          exact mul_le_mul_of_nonneg_left hMe_le (by positivity)
        have hsub_Icc : Finset.Icc (2 ^ M + 1) n ⊆ Finset.Icc 1 n := fun m hm ↦ by
          simp only [Finset.mem_Icc] at hm ⊢; omega
        have hpart2 : Ln⁻¹ * (c₀ * ∑ m ∈ Finset.Icc (2 ^ M + 1) n, 1 / (m : ℝ) ^ (2 - 2 * p)) ≤
            c₀ * C₁ := by
          rw [show Ln⁻¹ * (c₀ * ∑ m ∈ Finset.Icc (2 ^ M + 1) n, 1 / (m : ℝ) ^ (2 - 2 * p)) =
              c₀ * (Ln⁻¹ * ∑ m ∈ Finset.Icc (2 ^ M + 1) n, 1 / (m : ℝ) ^ (2 - 2 * p)) by ring]
          exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun _ _ _ ↦ by positivity)
            (by positivity)).trans (hC₁_bound hn)) hc₀_pos.le
        exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans
          (by rw [mul_add]; exact add_le_add hpart1 hpart2)
  have hmain := ENNReal.rpow_le_rpow hweisz_Tn hp.le
  have hlhs_eq : eLpNorm (Tn F) (ENNReal.ofReal p) cantorMeasure ^ p =
      (∑ m ∈ Finset.Icc 1 n,
          eLpNorm (F.fejerMean m) (ENNReal.ofReal p) cantorMeasure ^ p /
            ENNReal.ofReal ((m : ℝ) ^ (2 - 2 * p))) / ENNReal.ofReal Ln := by
    rw [eLpNorm_rpow_eq_lintegral hp (hTn_meas F)]
    have hpt_eq : ∀ x, ‖Tn F x‖ₑ ^ p =
        (ENNReal.ofReal Ln)⁻¹ * ∑ m ∈ Finset.Icc 1 n,
          (ENNReal.ofReal ((m : ℝ) ^ (2 - 2 * p)))⁻¹ * ‖F.fejerMean m x‖ₑ ^ p := fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le, hTn_rpow]
      dsimp only [Sn]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hLn_pos,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
      refine congrArg (_ * ·) (Finset.sum_congr rfl fun m hm ↦ ?_)
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hm_pos _),
        Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
    simp_rw [hpt_eq]
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun m _ ↦
        ((F.measurable_fejerMean m).eNorm.pow_const p).const_mul _),
      lintegral_finsetSum _ fun m _ ↦ ((F.measurable_fejerMean m).eNorm.pow_const p).const_mul _,
      div_eq_mul_inv, mul_comm]
    refine congrArg (· * _) (Finset.sum_congr rfl fun m _ ↦ ?_)
    rw [lintegral_const_mul _ ((F.measurable_fejerMean m).eNorm.pow_const p),
      ← eLpNorm_rpow_eq_lintegral hp (F.measurable_fejerMean m), div_eq_mul_inv, mul_comm]
  rwa [hlhs_eq, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ENNReal.ofReal_rpow_of_nonneg hC_pos.le hp.le] at hmain

/-- Real Bochner-integral form of the strong $L^p$ Cesàro–Fejér convergence bound on $H_p(G)$ for
$0 < p \le 1 / 2$ and $n \ge 2$:
$(\log^{\lfloor 1 / 2 + p \rfloor} n)^{-1} \sum_{m=1}^n (\int_G |\sigma_m F|^p \, d\mu) / m^{2 - 2p}
\le c \, \|F\|_{H_p(G)}^p$. -/
theorem exists_sum_integral_abs_fejerMean_le_hardyNorm {p : ℝ} (hp : 0 < p)
    (hp_half : p ≤ 1 / 2) :
    ∃ c > 0, ∀ (F : DyadicMartingale), F.MemHardy p → ∀ (n : ℕ), 2 ≤ n →
      (∑ m ∈ Finset.Icc 1 n,
          (∫ x, |F.fejerMean m x| ^ p ∂cantorMeasure) / (m : ℝ) ^ (2 - 2 * p)) /
        (Real.log (n : ℝ) ^ (⌊(1 / 2 + p : ℝ)⌋₊)) ≤
      c * F.hardyNorm p ^ p := by
  obtain ⟨c, hc_pos, hc⟩ := exists_sum_eLpNorm_fejerMean_le_hardyENNorm hp hp_half
  refine ⟨c, hc_pos, fun F hF n hn ↦ ?_⟩
  have hlog_pos : 0 < Real.log (n : ℝ) ^ (⌊(1 / 2 + p : ℝ)⌋₊) :=
    pow_pos (Real.log_pos (by exact_mod_cast (show 1 < n by omega))) _
  have heLp_eq : ∀ m ∈ Finset.Icc 1 n,
      eLpNorm (F.fejerMean m) (ENNReal.ofReal p) cantorMeasure ^ p /
          ENNReal.ofReal ((m : ℝ) ^ (2 - 2 * p)) =
        ENNReal.ofReal ((∫ x, |F.fejerMean m x| ^ p ∂cantorMeasure) / (m : ℝ) ^ (2 - 2 * p)) :=
    fun m hm ↦ by
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      rw [eLpNorm_rpow_eq_lintegral hp (F.measurable_fejerMean m),
        ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hm_pos _),
        ofReal_integral_eq_lintegral_ofReal (integrable_abs_fejerMean_rpow hp F m)
          (Eventually.of_forall fun _ ↦ by positivity)]
      congr 1; exact lintegral_congr fun x ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  have hbound := hc F n hn
  have hF_nn : 0 ≤ F.hardyNorm p := by rw [DyadicMartingale.hardyNorm_def]; positivity
  rw [Finset.sum_congr rfl heLp_eq,
    ← ENNReal.ofReal_sum_of_nonneg fun m _ ↦
      div_nonneg (integral_nonneg fun _ ↦ by positivity) (by positivity),
    ← ENNReal.ofReal_div_of_pos hlog_pos, ← F.ofReal_hardyNorm hF,
    ENNReal.ofReal_rpow_of_nonneg hF_nn hp.le, ← ENNReal.ofReal_mul hc_pos.le] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbound

/-! ### 5. Uniform $L^p$ Boundedness of Walsh–Fejér Means for $1 / 2 < p \le 1$ -/

/-- Uniform $H_p(G) \to L^p(G)$ boundedness of Walsh–Fejér means for $1 / 2 < p \le 1$: there
exists $c > 0$ depending only on $p$ such that $\|\sigma_m F\|_{L^p(G)} \le c \, \|F\|_{H_p(G)}$
for all dyadic martingales $F$ and all $m \in \mathbb{N}$. -/
theorem exists_eLpNorm_fejerMean_le_hardyENNorm_of_gt_half_le_one {p : ℝ}
    (hp_half : 1 / 2 < p) (hp1 : p ≤ 1) :
    ∃ c > 0, ∀ (F : DyadicMartingale) (m : ℕ),
      eLpNorm (F.fejerMean m) (ENNReal.ofReal p) cantorMeasure ≤
        ENNReal.ofReal c * F.hardyENNorm p := by
  have hp : 0 < p := by linarith
  have h2p_pos : 0 < (2 : ℝ) ^ p - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hp)
  have h2p1_gt : 1 < (2 : ℝ) ^ (2 * p - 1) := Real.one_lt_rpow one_lt_two (by linarith)
  have h2p1_pos : 0 < (2 : ℝ) ^ (2 * p - 1) - 1 := sub_pos.mpr h2p1_gt
  let B : ℝ := 5 ^ p / (2 * ((2 : ℝ) ^ p - 1) * ((2 : ℝ) ^ (2 * p - 1) - 1)) +
    6 ^ p / ((2 : ℝ) ^ p - 1)
  have hB : 0 ≤ B := by positivity
  obtain ⟨c, hc_pos, hweisz⟩ := exists_const_lemma_weisz hp hp1 zero_le_two hB
  refine ⟨c, hc_pos, fun F m ↦ hweisz (fun G ↦ G.fejerMean m) (fun G ↦ G.measurable_fejerMean m)
    (fun a μ_seq G ha hμ hG x ↦ by
      simp_rw [DyadicMartingale.fejerMean_regular]
      exact ofReal_abs_fejerMean_rpow_le_of_atomic hp hp1 ha hμ hG m x)
    (fun f hf ↦ by
      rw [DyadicMartingale.fejerMean_regular]; exact eLpNorm_walshFejerMean_top_le m hf) ?_ F⟩
  intro M x₀ a ha
  rw [DyadicMartingale.fejerMean_regular, setLIntegral_compl_dyadicCylinder_eq_origin M x₀]
  let a₀ : CantorGroup → ℝ := fun y ↦ a (x₀ + y)
  have ha₀ : IsZeroMeanDyadicAtom p M 0 a₀ := ha.comp_add_self
  simp_rw [show ∀ y, ‖walshFejerMean m a (x₀ + y)‖ₑ ^ p =
      ENNReal.ofReal (|walshFejerMean m a₀ y| ^ p) from fun y ↦ by
    rw [walshFejerMean_add_left_eq, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_abs_walshFejerMean_rpow hp m a₀).integrableOn
    (Eventually.of_forall fun _ ↦ by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_or_gt m (2 ^ M) with hm_le | hm_gt
  · rw [ha₀.walshFejerMean_eq_zero_of_le hm_le]; simp [Real.zero_rpow hp.ne', hB]
  · refine (setIntegral_compl_abs_walshFejerMean_atom_rpow_le_aux hp ha₀ hm_gt).trans ?_
    have hgeom := geom_sum_le_of_one_lt h2p1_gt M
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (2 * p - 1)) M,
      ← Real.rpow_mul two_pos.le, mul_comm (2 * p - 1) (M : ℝ)] at hgeom
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast lt_trans (Nat.two_pow_pos M) hm_gt
    have hm_ge : (2 : ℝ) ^ ((M : ℝ) * p) ≤ (m : ℝ) ^ p := by
      rw [Real.rpow_mul two_pos.le, Real.rpow_natCast]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm_gt.le) hp.le
    have hratio : ((2 : ℝ) ^ ((M : ℝ) * (1 - p)) / (m : ℝ) ^ p) *
        (2 : ℝ) ^ ((M : ℝ) * (2 * p - 1)) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hm_ge)
        (by positivity)).trans_eq ?_
      rw [← Real.rpow_sub two_pos, ← Real.rpow_add two_pos,
        show (M : ℝ) * (1 - p) - (M : ℝ) * p + (M : ℝ) * (2 * p - 1) = 0 by ring, Real.rpow_zero]
    refine add_le_add ((mul_le_mul_of_nonneg_left hgeom (by positivity)).trans ?_) le_rfl
    rw [show (5 ^ p / (2 * ((2 : ℝ) ^ p - 1))) *
          ((2 : ℝ) ^ ((M : ℝ) * (1 - p)) / (m : ℝ) ^ p) *
          ((2 : ℝ) ^ ((M : ℝ) * (2 * p - 1)) / ((2 : ℝ) ^ (2 * p - 1) - 1)) =
        (5 ^ p / (2 * ((2 : ℝ) ^ p - 1) * ((2 : ℝ) ^ (2 * p - 1) - 1))) *
          (((2 : ℝ) ^ ((M : ℝ) * (1 - p)) / (m : ℝ) ^ p) *
            (2 : ℝ) ^ ((M : ℝ) * (2 * p - 1))) by
      field_simp [h2p_pos.ne', h2p1_pos.ne', hm_pos.ne']]
    exact mul_le_of_le_one_right (by positivity) hratio

end DyadicMartingale

end Papers.arxiv_1410_7636
