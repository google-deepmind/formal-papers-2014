module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Tephnadze, "Strong convergence of
   two-dimensional Walsh-Fourier series", arXiv:1410.7205v1, https://arxiv.org/abs/1410.7205.
   Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1410_7205.Defs

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Martingale.Convergence

/-!
# Atomic Decomposition of Two-Dimensional Dyadic Martingale Hardy Spaces

This module formalizes the atomic decomposition and quasi-norm equivalence for the diagonal
two-dimensional dyadic martingale Hardy space `H_p(G × G)` (`0 < p ≤ 1`) from Section 4 of George
Tephnadze, *Strong convergence of two-dimensional Walsh-Fourier series* (`arXiv:1410.7205v1`), in
standard Lean axioms on `CantorDyadicGroup × CantorDyadicGroup`.

## Main declarations

* **Atomic decomposition predicates and termwise series identities**:
  `IsAtomDecomp`, `isAtomDecomp_def`, `isAtomDecomp_iff`, `IsMeanZeroAtomDecomp`,
  `isMeanZeroAtomDecomp_def`, `isMeanZeroAtomDecomp_iff`, `summable_abs_of_summable_rpow`,
  `IsAtom.abs_condExp_dyadicFiltration_le`, `IsAtomDecomp.martingale`,
  `IsAtomDecomp.hasSum_martingaleWalshCoeff`, and `IsAtomDecomp.hasSum_martingalePartialSum2D`.
* **Mean-zero obstruction at level zero**:
  `condExp_dyadicFiltration_zero_of_isMeanZeroAtom`, `IsMeanZeroAtomDecomp.apply_zero`, and
  `not_exists_meanZeroAtomDecomp_const_one`.
* **Upper Hardy quasi-norm bounds from atomic decompositions**:
  `lintegral_eMartingaleMaximal_condExp_le_one_of_isAtom`, `IsAtomDecomp.memHardyMartingale`,
  `IsAtomDecomp.hardyMartingaleNorm_rpow_le_tsum`, and `IsAtomDecomp.hardyMartingaleNorm_le`.
* **Stopping-time construction, atomic characterization, and quasi-norm equivalence**:
  `exists_meanZeroAtomDecomp_tsum_le`, `exists_atomDecomp_tsum_le`,
  `memHardyMartingale_and_zero_iff_exists_meanZeroAtomDecomp`,
  `memHardyMartingale_iff_exists_atomDecomp`, `eHardyMartingaleNorm_lt_top_iff_exists_atomDecomp`,
  `atomDecompQuasiNorm`, `atomDecompQuasiNorm_def`, and
  `exists_constants_hardyMartingaleNorm_equiv_atomDecompQuasiNorm`.

## Source correspondence

* Section 2 (*Definitions and Notations*, lines 321–331) and Section 4 (*Auxiliary Propositions*,
  Lemma 1 and equation (5), lines 355–375) of `main.tex`
  (`arXiv:1410.7205v1`).

## Formalization notes

In `arXiv:1410.7205v1`, the `p`-atom definition in Section 2 (lines 321–331) requires mean zero
`∫_{I × I} a dμ = 0` on a dyadic square without including the exceptional constant function `a ≡ 1`
on `G × G` (as in F. Weisz, *Martingale Hardy Spaces and Their Applications in Fourier Analysis*,
Lecture Notes in Math. 1568, Springer, 1994). For every mean-zero atom `a`, the level-`0`
conditional expectation `E_{0,0} a` vanishes identically, so no series of mean-zero atoms can
represent the nonzero constant martingale `f ≡ 1 ∈ H_p(G × G)`
(`not_exists_meanZeroAtomDecomp_const_one`). Including `a ≡ 1` in `IsAtom` yields the full
characterization of `H_p(G × G)` (`memHardyMartingale_iff_exists_atomDecomp`), while
`IsMeanZeroAtomDecomp` characterizes the mean-zero subspace `{f ∈ H_p(G × G) | f_0 = 0}`
(`memHardyMartingale_and_zero_iff_exists_meanZeroAtomDecomp`).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_1410_7205

open CantorDyadicGroup

local notation "G²" => CantorDyadicGroup × CantorDyadicGroup

/-! ### 1. Elementary Power Subadditivity and `ℓ^p ↪ ℓ^1` Helpers -/

private theorem real_add_rpow_le {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp0 : 0 < p)
    (hp1 : p ≤ 1) : (x + y) ^ p ≤ x ^ p + y ^ p := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos; · simp [Real.zero_rpow hp0.ne']
  rcases eq_or_lt_of_le hy with rfl | hy_pos; · simp [Real.zero_rpow hp0.ne']
  let s : ℝ := x + y
  have hs : 0 < s := add_pos hx_pos hy_pos
  have hxs : x / s ≤ x ^ p / s ^ p := by
    rw [← Real.div_rpow hx_pos.le hs.le]
    simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hx_pos hs)
      (div_le_one_of_le₀ (by linarith) hs.le) hp1
  have hys : y / s ≤ y ^ p / s ^ p := by
    rw [← Real.div_rpow hy_pos.le hs.le]
    simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hy_pos hs)
      (div_le_one_of_le₀ (by linarith) hs.le) hp1
  have hsum : 1 ≤ (x ^ p + y ^ p) / s ^ p := by
    linarith [div_self hs.ne', add_div (x ^ p) (y ^ p) (s ^ p), add_div x y s]
  simpa [s] using (le_div_iff₀ (Real.rpow_pos_of_pos hs p)).mp hsum

private theorem ennreal_add_rpow_le {a b : ℝ≥0∞} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (a + b) ^ p ≤ a ^ p + b ^ p := by
  cases a with
  | top => simp [ENNReal.top_rpow_of_pos hp0]
  | coe x =>
    cases b with
    | top => simp [ENNReal.top_rpow_of_pos hp0]
    | coe y =>
      have hcoe : ((x : ℝ≥0∞) + (y : ℝ≥0∞)) = ENNReal.ofReal ((x : ℝ) + (y : ℝ)) := by
        rw [ENNReal.ofReal_add x.coe_nonneg y.coe_nonneg, ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_coe_nnreal]
      rw [hcoe, ← ENNReal.ofReal_coe_nnreal (p := x), ← ENNReal.ofReal_coe_nnreal (p := y),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
        ENNReal.ofReal_rpow_of_nonneg x.coe_nonneg hp0.le,
        ENNReal.ofReal_rpow_of_nonneg y.coe_nonneg hp0.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (real_add_rpow_le x.coe_nonneg y.coe_nonneg hp0 hp1)

private theorem ennreal_finset_sum_rpow_le {ι : Type*} (S : Finset ι) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) (c : ι → ℝ≥0∞) : (∑ k ∈ S, c k) ^ p ≤ ∑ k ∈ S, c k ^ p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hp0]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (ennreal_add_rpow_le hp0 hp1).trans (by gcongr)
private theorem ennreal_tsum_rpow_le {ι : Type*} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (c : ι → ℝ≥0∞) : (∑' k, c k) ^ p ≤ ∑' k, c k ^ p := by
  rw [tsum_eq_iSup_sum, ENNReal.iSup_rpow_of_pos hp0]
  exact iSup_le fun S ↦ (ennreal_finset_sum_rpow_le S hp0 hp1 c).trans (sum_le_tsum S)

/-- Embedding `ℓ^p(ℕ) ↪ ℓ^1(ℕ)` for `0 < p ≤ 1`: if `∑_k |μ_seq k| ^ p < ∞`, then
`∑_k |μ_seq k| < ∞`. -/
theorem summable_abs_of_summable_rpow {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {μ_seq : ℕ → ℝ}
    (hsum : Summable (fun k ↦ |μ_seq k| ^ p)) : Summable (fun k ↦ |μ_seq k|) := by
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)))
  refine (summable_nat_add_iff K).mp <| Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun m ↦ ?_) ((summable_nat_add_iff K).mpr hsum)
  rcases eq_or_lt_of_le (abs_nonneg (μ_seq (m + K))) with h0 | hpos
  · rw [← h0, Real.zero_rpow hp0.ne']
  · have hlt1 : |μ_seq (m + K)| ^ p < 1 := hK (m + K) (Nat.le_add_left K m)
    have hle1 : |μ_seq (m + K)| ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hge1 : (1 : ℝ) < |μ_seq (m + K)| ^ p := by
        simpa using Real.rpow_lt_rpow zero_le_one hgt hp0
      linarith
    simpa using Real.rpow_le_rpow_of_exponent_ge hpos hle1 hp1

/-! ### 2. Atomic Decomposition Predicates and Conditional Expectation Estimates -/

/-- Atomic decomposition of a sequence `f : ℕ → G² → ℝ` into `p`-atoms `a k` with `ℓ^p`-summable
coefficients `μ_seq k`, converging pointwise at each dyadic filtration level `n` and point `z`. -/
def IsAtomDecomp (p : ℝ) (f : ℕ → G² → ℝ) (a : ℕ → G² → ℝ) (μ_seq : ℕ → ℝ) : Prop :=
  (∀ k, IsAtom p (a k)) ∧ Summable (fun k ↦ |μ_seq k| ^ p) ∧
    ∀ n z, HasSum (fun k ↦ μ_seq k * (haarProd[a k | dyadicFiltration n]) z) (f n z)
theorem isAtomDecomp_def (p : ℝ) (f : ℕ → G² → ℝ) (a : ℕ → G² → ℝ) (μ_seq : ℕ → ℝ) :
    IsAtomDecomp p f a μ_seq = ((∀ k, IsAtom p (a k)) ∧ Summable (fun k ↦ |μ_seq k| ^ p) ∧
      ∀ n z, HasSum (fun k ↦ μ_seq k * (haarProd[a k | dyadicFiltration n]) z) (f n z)) := by rfl
@[simp, grind =]
theorem isAtomDecomp_iff {p : ℝ} {f : ℕ → G² → ℝ} {a : ℕ → G² → ℝ} {μ_seq : ℕ → ℝ} :
    IsAtomDecomp p f a μ_seq ↔ (∀ k, IsAtom p (a k)) ∧ Summable (fun k ↦ |μ_seq k| ^ p) ∧
      ∀ n z, HasSum (fun k ↦ μ_seq k * (haarProd[a k | dyadicFiltration n]) z) (f n z) := by rfl

/-- Atomic decomposition of `f : ℕ → G² → ℝ` using strictly mean-zero `p`-atoms `a k`. -/
def IsMeanZeroAtomDecomp (p : ℝ) (f : ℕ → G² → ℝ) (a : ℕ → G² → ℝ) (μ_seq : ℕ → ℝ) : Prop :=
  (∀ k, IsMeanZeroAtom p (a k)) ∧ Summable (fun k ↦ |μ_seq k| ^ p) ∧
    ∀ n z, HasSum (fun k ↦ μ_seq k * (haarProd[a k | dyadicFiltration n]) z) (f n z)
theorem isMeanZeroAtomDecomp_def (p : ℝ) (f : ℕ → G² → ℝ) (a : ℕ → G² → ℝ) (μ_seq : ℕ → ℝ) :
    IsMeanZeroAtomDecomp p f a μ_seq =
      ((∀ k, IsMeanZeroAtom p (a k)) ∧ Summable (fun k ↦ |μ_seq k| ^ p) ∧
        ∀ n z, HasSum (fun k ↦ μ_seq k * (haarProd[a k | dyadicFiltration n]) z) (f n z)) := by
  rfl
@[simp, grind =]
theorem isMeanZeroAtomDecomp_iff {p : ℝ} {f : ℕ → G² → ℝ} {a : ℕ → G² → ℝ} {μ_seq : ℕ → ℝ} :
    IsMeanZeroAtomDecomp p f a μ_seq ↔
      (∀ k, IsMeanZeroAtom p (a k)) ∧ Summable (fun k ↦ |μ_seq k| ^ p) ∧
        ∀ n z, HasSum (fun k ↦ μ_seq k * (haarProd[a k | dyadicFiltration n]) z) (f n z) := by
  rfl
/-- Every mean-zero atomic decomposition is in particular an atomic decomposition. -/
theorem IsMeanZeroAtomDecomp.isAtomDecomp {p : ℝ} {f : ℕ → G² → ℝ} {a : ℕ → G² → ℝ}
    {μ_seq : ℕ → ℝ} (h : IsMeanZeroAtomDecomp p f a μ_seq) : IsAtomDecomp p f a μ_seq := by
  obtain ⟨ha, hμ, hsum⟩ := isMeanZeroAtomDecomp_iff.mp h
  exact isAtomDecomp_iff.mpr ⟨fun k ↦ isAtom_iff.mpr (.inr (ha k)), hμ, hsum⟩

private theorem condExp_const_one_apply (n : ℕ) (z : G²) :
    (haarProd[fun _ : G² ↦ (1 : ℝ) | dyadicFiltration n]) z = 1 := by
  rw [condExp_dyadicFiltration_apply (integrable_const 1) n z, setIntegral_const, smul_eq_mul,
    mul_one, haarProdReal_dyadicSquare, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
private theorem condExp_eq_zero_of_le_support {a : G² → ℝ} (hint : Integrable a haarProd)
    {N n : ℕ} {z₀ : G²} (hsupp : ∀ z ∉ dyadicSquare N z₀, a z = 0)
    (hmean : ∫ z in dyadicSquare N z₀, a z ∂haarProd = 0) (hnN : n ≤ N) (z : G²) :
    (haarProd[a | dyadicFiltration n]) z = 0 := by
  rw [condExp_dyadicFiltration_apply hint n z]
  rcases dyadicSquare_subset_or_disjoint hnN z z₀ with hsub | hdisj
  · have hind : (dyadicSquare n z).indicator a = (dyadicSquare N z₀).indicator a :=
      funext fun w ↦ by
        by_cases hw : w ∈ dyadicSquare N z₀
        · rw [indicator_of_mem (hsub hw), indicator_of_mem hw]
        · rw [indicator_of_notMem hw]
          by_cases hwn : w ∈ dyadicSquare n z
          · rw [indicator_of_mem hwn, hsupp w hw]
          · rw [indicator_of_notMem hwn]
    rw [← integral_indicator (measurableSet_dyadicSquare n z), hind,
      integral_indicator (measurableSet_dyadicSquare N z₀), hmean, mul_zero]
  · rw [setIntegral_eq_zero_of_forall_eq_zero fun w hw ↦
      hsupp w fun hwN ↦ disjoint_left.mp hdisj hwN hw, mul_zero]
private theorem condExp_eq_zero_of_notMem_support {a : G² → ℝ} (hint : Integrable a haarProd)
    {N : ℕ} {z₀ z : G²} (hsupp : ∀ w ∉ dyadicSquare N z₀, a w = 0)
    (hmean : ∫ w in dyadicSquare N z₀, a w ∂haarProd = 0) (hz : z ∉ dyadicSquare N z₀) (n : ℕ) :
    (haarProd[a | dyadicFiltration n]) z = 0 := by
  rcases le_or_gt n N with hnN | hNn
  · exact condExp_eq_zero_of_le_support hint hsupp hmean hnN z
  · rw [condExp_dyadicFiltration_apply hint n z]
    rcases dyadicSquare_subset_or_disjoint hNn.le z₀ z with hsub | hdisj
    · exact absurd (hsub (self_mem_dyadicSquare n z)) hz
    · rw [setIntegral_eq_zero_of_forall_eq_zero fun w hw ↦
        hsupp w fun hwN ↦ disjoint_left.mp hdisj hw hwN, mul_zero]
private theorem abs_condExp_le_of_ae_abs_le {p : ℝ} {a : G² → ℝ} (hint : Integrable a haarProd)
    {N : ℕ} (hae : ∀ᵐ w ∂haarProd, |a w| ≤ (4 : ℝ) ^ ((N : ℝ) / p)) (n : ℕ) (z : G²) :
    |(haarProd[a | dyadicFiltration n]) z| ≤ (4 : ℝ) ^ ((N : ℝ) / p) := by
  rw [condExp_dyadicFiltration_apply hint n z, abs_mul, abs_of_nonneg (by positivity)]
  have hnorm : ‖∫ w in dyadicSquare n z, a w ∂haarProd‖ ≤
      (4 : ℝ) ^ ((N : ℝ) / p) * haarProd.real (dyadicSquare n z) := by
    refine norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top haarProd _) ?_
    filter_upwards [ae_restrict_of_ae hae] with w hw; rwa [Real.norm_eq_abs]
  rw [Real.norm_eq_abs, haarProdReal_dyadicSquare] at hnorm
  calc
    (4 : ℝ) ^ n * |∫ w in dyadicSquare n z, a w ∂haarProd| ≤
        (4 : ℝ) ^ n * ((4 : ℝ) ^ ((N : ℝ) / p) * (4 : ℝ)⁻¹ ^ n) := by gcongr
    _ = (4 : ℝ) ^ ((N : ℝ) / p) := by
      rw [mul_comm ((4 : ℝ) ^ ((N : ℝ) / p)), ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ (by norm_num), one_pow, one_mul]
/-- Uniform level-`n` pointwise bound `|(haarProd[a | dyadicFiltration n]) z| ≤ 4 ^ (n / p)` for any
`p`-atom `a` when `0 < p`. -/
theorem IsAtom.abs_condExp_dyadicFiltration_le {p : ℝ} (hp0 : 0 < p) {a : G² → ℝ}
    (ha : IsAtom p a) (n : ℕ) (z : G²) :
    |(haarProd[a | dyadicFiltration n]) z| ≤ (4 : ℝ) ^ ((n : ℝ) / p) := by
  rcases isAtom_iff.mp ha with h1 | hmz
  · rw [funext h1, condExp_const_one_apply, abs_one]
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
      (div_nonneg (Nat.cast_nonneg n) hp0.le)
  · obtain ⟨N, z₀, hsupp, hmean, hae⟩ := hmz.exists_ae_abs_le
    rcases le_or_gt n N with hnN | hNn
    · rw [condExp_eq_zero_of_le_support hmz.integrable hsupp hmean hnN z, abs_zero]; positivity
    · exact (abs_condExp_le_of_ae_abs_le hmz.integrable hae n z).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr hNn.le) hp0.le))

/-- Every sequence admitting a `p`-atomic decomposition (`0 < p ≤ 1`) is automatically a martingale
with respect to `dyadicFiltration` and `haarProd`. -/
theorem IsAtomDecomp.martingale {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {f : ℕ → G² → ℝ}
    {a : ℕ → G² → ℝ} {μ_seq : ℕ → ℝ} (h : IsAtomDecomp p f a μ_seq) :
    MeasureTheory.Martingale f dyadicFiltration haarProd := by
  obtain ⟨ha, hμp, hsum⟩ := isAtomDecomp_iff.mp h
  have hμ1 := summable_abs_of_summable_rpow hp0 hp1 hμp
  have hadapt : StronglyAdapted dyadicFiltration f := fun n ↦
    stronglyMeasurable_dyadicFiltration_iff.mpr fun z w hw ↦ by
      have hterm : (fun k ↦ μ_seq k * (haarProd[a k | dyadicFiltration n]) w) =
          fun k ↦ μ_seq k * (haarProd[a k | dyadicFiltration n]) z := funext fun _ ↦ by
        rw [stronglyMeasurable_dyadicFiltration_iff.mp stronglyMeasurable_condExp z w hw]
      exact (hsum n w).unique (hterm ▸ hsum n z)
  refine ⟨hadapt, fun i j hij ↦ Filter.EventuallyEq.of_eq (funext fun z ↦ ?_)⟩
  rw [condExp_dyadicFiltration_apply
    (integrable_of_stronglyMeasurable_dyadicFiltration (hadapt j)) i z]
  let ν : Measure G² := haarProd.restrict (dyadicSquare i z)
  let F : ℕ → G² → ℝ := fun k w ↦ μ_seq k * (haarProd[a k | dyadicFiltration j]) w
  let bnd : ℕ → ℝ := fun k ↦ |μ_seq k| * (4 : ℝ) ^ ((j : ℝ) / p)
  have hdom := (hasSum_integral_of_dominated_convergence (F := F) (μ := ν) (fun k _ ↦ bnd k)
    (fun _ ↦ (measurable_of_stronglyMeasurable_dyadicFiltration
      (stronglyMeasurable_condExp.const_mul _)).aestronglyMeasurable)
    (fun k ↦ Eventually.of_forall fun w ↦ by
      dsimp [F]; rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((ha k).abs_condExp_dyadicFiltration_le hp0 j w)
        (abs_nonneg _))
    (Eventually.of_forall fun _ ↦ hμ1.mul_right _) (integrable_const (∑' k, bnd k))
    (Eventually.of_forall fun w ↦ hsum j w)).mul_left ((4 : ℝ) ^ i)
  have hterm_eq : ∀ k, (4 : ℝ) ^ i * ∫ w, F k w ∂ν =
      μ_seq k * (haarProd[a k | dyadicFiltration i]) z := fun k ↦ by
    dsimp [F, ν]; rw [integral_const_mul,
      martingale_setIntegral_dyadicSquare_eq (martingale_condExp (a k) dyadicFiltration haarProd)
        hij z]
    calc
      (4 : ℝ) ^ i * (μ_seq k * ((4 : ℝ)⁻¹ ^ i * (haarProd[a k | dyadicFiltration i]) z)) =
          ((4 : ℝ) ^ i * (4 : ℝ)⁻¹ ^ i) * (μ_seq k * (haarProd[a k | dyadicFiltration i]) z) := by
        ring
      _ = μ_seq k * (haarProd[a k | dyadicFiltration i]) z := by
        rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul]
  simp_rw [hterm_eq] at hdom; exact hdom.unique (hsum i z)

/-- Termwise Walsh–Fourier coefficient identity for an atomic decomposition (`0 < p ≤ 1`). -/
theorem IsAtomDecomp.hasSum_martingaleWalshCoeff {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {f : ℕ → G² → ℝ} {a : ℕ → G² → ℝ} {μ_seq : ℕ → ℝ} (h : IsAtomDecomp p f a μ_seq)
    (i j : ℕ) : HasSum (fun k ↦ μ_seq k * walshCoeff2D (a k) i j)
      (martingaleWalshCoeff f i j) := by
  have hf_mart := h.martingale hp0 hp1
  obtain ⟨ha, hμp, hsum⟩ := isAtomDecomp_iff.mp h
  have hμ1 := summable_abs_of_summable_rpow hp0 hp1 hμp
  let m : ℕ := max (Nat.log 2 i + 1) (Nat.log 2 j + 1)
  have hi : i < 2 ^ m := (Nat.lt_pow_succ_log_self (by decide) i).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hj : j < 2 ^ m := (Nat.lt_pow_succ_log_self (by decide) j).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  rw [martingaleWalshCoeff_eq_of_lt_two_pow hf_mart hi hj, walshCoeff2D_def]
  let F : ℕ → G² → ℝ := fun k z ↦ (μ_seq k * (haarProd[a k | dyadicFiltration m]) z) * walsh2D i j z
  let bnd : ℕ → ℝ := fun k ↦ |μ_seq k| * (4 : ℝ) ^ ((m : ℝ) / p)
  have hdom := hasSum_integral_of_dominated_convergence (F := F) (μ := haarProd) (fun k _ ↦ bnd k)
    (fun _ ↦ ((measurable_of_stronglyMeasurable_dyadicFiltration
      (stronglyMeasurable_condExp.const_mul _)).mul (measurable_walsh2D i j)).aestronglyMeasurable)
    (fun k ↦ Eventually.of_forall fun z ↦ by
      dsimp [F]; rw [abs_mul, abs_walsh2D, mul_one, abs_mul]
      exact mul_le_mul_of_nonneg_left ((ha k).abs_condExp_dyadicFiltration_le hp0 m z)
        (abs_nonneg _))
    (Eventually.of_forall fun _ ↦ hμ1.mul_right _) (integrable_const (∑' k, bnd k))
    (Eventually.of_forall fun z ↦ (hsum m z).mul_right (walsh2D i j z))
  have hterm : (fun k ↦ ∫ z, F k z ∂haarProd) = fun k ↦ μ_seq k * walshCoeff2D (a k) i j :=
    funext fun k ↦ by
      have hint : ∫ z, F k z ∂haarProd =
          μ_seq k * walshCoeff2D (haarProd[a k | dyadicFiltration m]) i j := by
        dsimp [F]; simp_rw [mul_assoc, integral_const_mul, ← walshCoeff2D_def]
      rw [hint, condExp_dyadicFiltration_eq_partialSum2D (ha k).integrable m,
        walshCoeff2D_partialSum2D, ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hi, hj⟩ hnot]
  rwa [hterm] at hdom

/-- Termwise rectangular Walsh–Fourier partial sum identity for an atomic decomposition
(`0 < p ≤ 1`). -/
theorem IsAtomDecomp.hasSum_martingalePartialSum2D {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {f : ℕ → G² → ℝ} {a : ℕ → G² → ℝ} {μ_seq : ℕ → ℝ} (h : IsAtomDecomp p f a μ_seq)
    (M N : ℕ) (z : G²) :
    HasSum (fun k ↦ μ_seq k * partialSum2D M N (a k) z) (martingalePartialSum2D M N f z) := by
  rw [martingalePartialSum2D_def]
  have hsum := hasSum_sum (s := Finset.range M) fun i _ ↦ hasSum_sum (s := Finset.range N)
    fun j _ ↦ (h.hasSum_martingaleWalshCoeff hp0 hp1 i j).mul_right (walsh2D i j z)
  have hrew : (fun k ↦ ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N,
        (μ_seq k * walshCoeff2D (a k) i j) * walsh2D i j z) =
      fun k ↦ μ_seq k * partialSum2D M N (a k) z := funext fun k ↦ by
    rw [partialSum2D_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rwa [hrew] at hsum

/-! ### 3. Level-Zero Obstruction for Mean-Zero Atoms -/

/-- Every mean-zero `p`-atom has identically zero conditional expectation at level `0`. -/
theorem condExp_dyadicFiltration_zero_of_isMeanZeroAtom {p : ℝ} {a : G² → ℝ}
    (ha : IsMeanZeroAtom p a) : haarProd[a | dyadicFiltration 0] = 0 := by
  funext z
  rw [Pi.zero_apply, condExp_dyadicFiltration_apply ha.integrable 0 z, dyadicSquare_zero,
    setIntegral_univ, ha.integral_eq_zero, mul_zero]

/-- Any sequence admitting a mean-zero atomic decomposition vanishes everywhere at level `0`. -/
theorem IsMeanZeroAtomDecomp.apply_zero {p : ℝ} {f : ℕ → G² → ℝ} {a : ℕ → G² → ℝ}
    {μ_seq : ℕ → ℝ} (h : IsMeanZeroAtomDecomp p f a μ_seq) (z : G²) : f 0 z = 0 := by
  obtain ⟨ha, _, hsum⟩ := isMeanZeroAtomDecomp_iff.mp h
  have hz := hsum 0 z
  simp_rw [condExp_dyadicFiltration_zero_of_isMeanZeroAtom (ha _), Pi.zero_apply, mul_zero] at hz
  exact hz.unique hasSum_zero

/-- The constant-`1` martingale belongs to `H_p(G × G)` with unit Hardy quasinorm, yet admits no
mean-zero atomic decomposition for any `0 < p`. -/
theorem not_exists_meanZeroAtomDecomp_const_one {p : ℝ} (hp0 : 0 < p) :
    MemHardyMartingale p (fun _ _ ↦ (1 : ℝ)) ∧
      hardyMartingaleNorm p (fun _ _ ↦ (1 : ℝ)) = 1 ∧
      ¬ ∃ (a : ℕ → G² → ℝ) (μ_seq : ℕ → ℝ),
          IsMeanZeroAtomDecomp p (fun _ _ ↦ (1 : ℝ)) a μ_seq := by
  refine ⟨memHardyMartingale_const hp0 1, ?_, ?_⟩
  · have hmax : eMartingaleMaximal (fun _ _ ↦ (1 : ℝ)) = fun _ ↦ 1 :=
      funext fun _ ↦ by simp [eMartingaleMaximal_def]
    rw [hardyMartingaleNorm_def, eHardyMartingaleNorm_def, hmax,
      eLpNorm_const (1 : ℝ≥0∞) (ENNReal.ofReal_pos.mpr hp0).ne'
        (IsProbabilityMeasure.ne_zero haarProd)]
    simp
  · rintro ⟨_, _, hdecomp⟩
    have h0 : (1 : ℝ) = 0 := hdecomp.apply_zero 0
    norm_num at h0

/-! ### 4. Direction `(⇐)` and Upper Hardy Quasi-Norm Bound -/

/-- Uniform maximal `L^p` bound `∫⁻ z, eMartingaleMaximal (E_n a) z ^ p ∂haarProd ≤ 1` for every
`p`-atom `a` (`0 < p`). -/
theorem lintegral_eMartingaleMaximal_condExp_le_one_of_isAtom {p : ℝ} (hp0 : 0 < p)
    {a : G² → ℝ} (ha : IsAtom p a) :
    ∫⁻ z, eMartingaleMaximal (fun n ↦ haarProd[a | dyadicFiltration n]) z ^ p ∂haarProd ≤ 1 := by
  rcases isAtom_iff.mp ha with h1 | hmz
  · have hmax : eMartingaleMaximal (fun n ↦ haarProd[a | dyadicFiltration n]) = fun _ ↦ 1 :=
      funext fun _ ↦ by rw [eMartingaleMaximal_def]; simp [funext h1, condExp_const_one_apply]
    simp [hmax, ENNReal.one_rpow]
  · obtain ⟨N, z₀, hsupp, hmean, hae⟩ := hmz.exists_ae_abs_le
    let C : ℝ≥0∞ := ENNReal.ofReal ((4 : ℝ) ^ ((N : ℝ) / p))
    have hpt : ∀ z, eMartingaleMaximal (fun n ↦ haarProd[a | dyadicFiltration n]) z ^ p ≤
        (dyadicSquare N z₀).indicator (fun _ ↦ C ^ p) z := fun z ↦ by
      by_cases hz : z ∈ dyadicSquare N z₀
      · rw [indicator_of_mem hz]
        refine ENNReal.rpow_le_rpow ?_ hp0.le
        rw [eMartingaleMaximal_def]; refine iSup_le fun n ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (abs_condExp_le_of_ae_abs_le hmz.integrable hae n z)
      · rw [indicator_of_notMem hz]
        have hzero : eMartingaleMaximal (fun n ↦ haarProd[a | dyadicFiltration n]) z = 0 := by
          rw [eMartingaleMaximal_def]
          simp [condExp_eq_zero_of_notMem_support hmz.integrable hsupp hmean hz]
        rw [hzero, ENNReal.zero_rpow_of_pos hp0]
    calc
      ∫⁻ z, eMartingaleMaximal (fun n ↦ haarProd[a | dyadicFiltration n]) z ^ p ∂haarProd ≤
          ∫⁻ z, (dyadicSquare N z₀).indicator (fun _ ↦ C ^ p) z ∂haarProd := lintegral_mono hpt
      _ = C ^ p * haarProd (dyadicSquare N z₀) := by
        rw [lintegral_indicator (measurableSet_dyadicSquare N z₀), setLIntegral_const]
      _ = 1 := by
        have hCp : C ^ p = (4 : ℝ≥0∞) ^ N := by
          dsimp [C]
          rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul (by positivity),
            div_mul_cancel₀ _ hp0.ne', Real.rpow_natCast, ENNReal.ofReal_pow (by positivity),
            ENNReal.ofReal_ofNat]
        rw [hCp, haarProd_dyadicSquare, ← mul_pow,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]

private theorem lintegral_eMartingaleMaximal_rpow_le_tsum_of_isAtomDecomp {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) {f : ℕ → G² → ℝ} {a : ℕ → G² → ℝ} {μ_seq : ℕ → ℝ}
    (h : IsAtomDecomp p f a μ_seq) :
    ∫⁻ z, eMartingaleMaximal f z ^ p ∂haarProd ≤ ENNReal.ofReal (∑' k, |μ_seq k| ^ p) := by
  obtain ⟨ha, hμp, hsum⟩ := isAtomDecomp_iff.mp h
  let M_atom : ℕ → G² → ℝ≥0∞ :=
    fun k z ↦ eMartingaleMaximal (fun n ↦ haarProd[a k | dyadicFiltration n]) z
  have hM_meas : ∀ k, Measurable (M_atom k) := fun _ ↦
    measurable_eMartingaleMaximal fun _ ↦
      measurable_of_stronglyMeasurable_dyadicFiltration stronglyMeasurable_condExp
  have hpt : ∀ z, eMartingaleMaximal f z ^ p ≤ ∑' k, ‖μ_seq k‖ₑ ^ p * M_atom k z ^ p := fun z ↦ by
    have hsup : eMartingaleMaximal f z ≤ ∑' k, ‖μ_seq k‖ₑ * M_atom k z := by
      rw [eMartingaleMaximal_def]; refine iSup_le fun n ↦ ?_
      rw [(hsum n z).tsum_eq.symm]
      refine (eNorm_tsum_le_tsum_eNorm (f := fun k ↦
        μ_seq k * (haarProd[a k | dyadicFiltration n]) z)).trans (tsum_le_tsum fun k ↦ ?_)
      rw [eNorm_mul]
      have hle : ‖(haarProd[a k | dyadicFiltration n]) z‖ₑ ≤ M_atom k z := by
        dsimp [M_atom]; rw [eMartingaleMaximal_def]
        exact le_iSup (fun m ↦ ‖(haarProd[a k | dyadicFiltration m]) z‖ₑ) n
      gcongr
    exact (ENNReal.rpow_le_rpow hsup hp0.le).trans
      ((ennreal_tsum_rpow_le hp0 hp1 _).trans
        (le_of_eq (tsum_congr fun _ ↦ ENNReal.mul_rpow_of_nonneg _ _ hp0.le)))
  calc
    ∫⁻ z, eMartingaleMaximal f z ^ p ∂haarProd ≤
        ∫⁻ z, (∑' k, ‖μ_seq k‖ₑ ^ p * M_atom k z ^ p) ∂haarProd := lintegral_mono hpt
    _ = ∑' k, ‖μ_seq k‖ₑ ^ p * ∫⁻ z, M_atom k z ^ p ∂haarProd := by
      rw [lintegral_tsum fun k ↦ ((hM_meas k).pow_const p).const_mul _ |>.aemeasurable]
      exact tsum_congr fun k ↦ lintegral_const_mul _ ((hM_meas k).pow_const p)
    _ ≤ ∑' k, ‖μ_seq k‖ₑ ^ p * 1 := by
      gcongr with k; exact lintegral_eMartingaleMaximal_condExp_le_one_of_isAtom hp0 (ha k)
    _ = ENNReal.ofReal (∑' k, |μ_seq k| ^ p) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hμp]
      refine tsum_congr fun k ↦ ?_
      rw [mul_one, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]

/-- Every sequence admitting a `p`-atomic decomposition (`0 < p ≤ 1`) belongs to
`MemHardyMartingale p`. -/
theorem IsAtomDecomp.memHardyMartingale {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {f : ℕ → G² → ℝ}
    {a : ℕ → G² → ℝ} {μ_seq : ℕ → ℝ} (h : IsAtomDecomp p f a μ_seq) :
    MemHardyMartingale p f := by
  have hf_mart := h.martingale hp0 hp1
  refine memHardyMartingale_iff.mpr ⟨hp0, hf_mart, ?_⟩
  have hrpow : eHardyMartingaleNorm p f ^ p < ∞ := by
    rw [eHardyMartingaleNorm_rpow_eq_lintegral hp0 fun n ↦
      measurable_of_stronglyMeasurable_dyadicFiltration (hf_mart.stronglyMeasurable n)]
    exact (lintegral_eMartingaleMaximal_rpow_le_tsum_of_isAtomDecomp hp0 hp1 h).trans_lt
      ENNReal.ofReal_lt_top
  by_contra htop; rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.top_rpow_of_pos hp0] at hrpow; exact lt_irrefl _ hrpow

/-- Upper `p`-power Hardy norm estimate `(hardyMartingaleNorm p f) ^ p ≤ ∑' k, |μ_seq k| ^ p` for
any `p`-atomic decomposition (`0 < p ≤ 1`). -/
theorem IsAtomDecomp.hardyMartingaleNorm_rpow_le_tsum {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {f : ℕ → G² → ℝ} {a : ℕ → G² → ℝ} {μ_seq : ℕ → ℝ} (h : IsAtomDecomp p f a μ_seq) :
    (hardyMartingaleNorm p f) ^ p ≤ ∑' k, |μ_seq k| ^ p := by
  obtain ⟨_, hf_mart, hfin⟩ := memHardyMartingale_iff.mp (h.memHardyMartingale hp0 hp1)
  have henn : ENNReal.ofReal ((hardyMartingaleNorm p f) ^ p) ≤
      ENNReal.ofReal (∑' k, |μ_seq k| ^ p) := by
    rw [hardyMartingaleNorm_def, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
      ENNReal.ofReal_toReal hfin.ne,
      eHardyMartingaleNorm_rpow_eq_lintegral hp0 fun n ↦
        measurable_of_stronglyMeasurable_dyadicFiltration (hf_mart.stronglyMeasurable n)]
    exact lintegral_eMartingaleMaximal_rpow_le_tsum_of_isAtomDecomp hp0 hp1 h
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ ↦ by positivity)).mp henn

/-- Upper Hardy quasinorm estimate `hardyMartingaleNorm p f ≤ (∑' k, |μ_seq k| ^ p) ^ (1 / p)` for
any `p`-atomic decomposition (`0 < p ≤ 1`). -/
theorem IsAtomDecomp.hardyMartingaleNorm_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {f : ℕ → G² → ℝ}
    {a : ℕ → G² → ℝ} {μ_seq : ℕ → ℝ} (h : IsAtomDecomp p f a μ_seq) :
    hardyMartingaleNorm p f ≤ (∑' k, |μ_seq k| ^ p) ^ (1 / p) := by
  have hle := h.hardyMartingaleNorm_rpow_le_tsum hp0 hp1
  have hnn : 0 ≤ hardyMartingaleNorm p f := by rw [hardyMartingaleNorm_def]; positivity
  calc
    hardyMartingaleNorm p f = ((hardyMartingaleNorm p f) ^ p) ^ (1 / p) := by
      rw [← Real.rpow_mul hnn, mul_one_div_cancel hp0.ne', Real.rpow_one]
    _ ≤ (∑' k, |μ_seq k| ^ p) ^ (1 / p) :=
      Real.rpow_le_rpow (by positivity) hle (one_div_pos.mpr hp0).le

/-! ### 5. Predictable Child-Maximal Function and Level-Set Measure Estimate -/

private def childCoord (m : ℕ) (x : CantorDyadicGroup) (b : ZMod 2) : CantorDyadicGroup :=
  ofSeq fun i ↦ if i < m then x i else if i = m then b else 0
private def childPoint (m : ℕ) (z : G²) (ab : ZMod 2 × ZMod 2) : G² :=
  (childCoord m z.1 ab.1, childCoord m z.2 ab.2)
private theorem childPoint_mem_dyadicSquare (m : ℕ) (z : G²) (ab : ZMod 2 × ZMod 2) :
    childPoint m z ab ∈ dyadicSquare m z := by
  rw [mem_dyadicSquare_iff, mem_dyadicCoset_iff, mem_dyadicCoset_iff]
  exact ⟨fun i hi ↦ by simp [childPoint, childCoord, hi],
    fun i hi ↦ by simp [childPoint, childCoord, hi]⟩
private theorem childPoint_eq_of_mem_dyadicSquare {m : ℕ} {z w : G²} (hw : w ∈ dyadicSquare m z)
    (ab : ZMod 2 × ZMod 2) : childPoint m w ab = childPoint m z ab := by
  obtain ⟨hw1, hw2⟩ := mem_dyadicSquare_iff.mp hw; rw [mem_dyadicCoset_iff] at hw1 hw2
  refine Prod.ext (CantorDyadicGroup.ext fun i ↦ ?_) (CantorDyadicGroup.ext fun i ↦ ?_)
  · simp only [childPoint, childCoord, ofSeq_apply]
    split_ifs with him; · exact hw1 i him
    all_goals rfl
  · simp only [childPoint, childCoord, ofSeq_apply]
    split_ifs with him; · exact hw2 i him
    all_goals rfl
private theorem self_mem_dyadicSquare_succ_childPoint (m : ℕ) (z : G²) :
    z ∈ dyadicSquare (m + 1) (childPoint m z (z.1 m, z.2 m)) := by
  rw [mem_dyadicSquare_iff, mem_dyadicCoset_iff, mem_dyadicCoset_iff]
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩ <;> simp only [childPoint, childCoord, ofSeq_apply] <;>
    (rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with him | rfl <;> simp [*])

private noncomputable def childMax (g : ℕ → G² → ℝ) (m : ℕ) (z : G²) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun ab : ZMod 2 × ZMod 2 ↦ |g (m + 1) (childPoint m z ab)|
private theorem childMax_nonneg (g : ℕ → G² → ℝ) (m : ℕ) (z : G²) : 0 ≤ childMax g m z :=
  (abs_nonneg _).trans (Finset.le_sup'
    (fun ab : ZMod 2 × ZMod 2 ↦ |g (m + 1) (childPoint m z ab)|) (Finset.mem_univ (0, 0)))
private theorem childMax_eq_of_mem_dyadicSquare (g : ℕ → G² → ℝ) {m : ℕ} {z w : G²}
    (hw : w ∈ dyadicSquare m z) : childMax g m w = childMax g m z := by
  dsimp [childMax]; congr 1; funext ab; rw [childPoint_eq_of_mem_dyadicSquare hw ab]
private theorem stronglyMeasurable_childMax (g : ℕ → G² → ℝ) (m : ℕ) :
    StronglyMeasurable[dyadicFiltration m] (childMax g m) :=
  stronglyMeasurable_dyadicFiltration_iff.mpr fun _ _ hw ↦ childMax_eq_of_mem_dyadicSquare g hw
private theorem measurable_childMax (g : ℕ → G² → ℝ) (m : ℕ) : Measurable (childMax g m) :=
  measurable_of_stronglyMeasurable_dyadicFiltration (stronglyMeasurable_childMax g m)
private theorem abs_succ_le_childMax {g : ℕ → G² → ℝ}
    (hg : MeasureTheory.Martingale g dyadicFiltration haarProd) (m : ℕ) (z : G²) :
    |g (m + 1) z| ≤ childMax g m z := by
  rw [stronglyMeasurable_dyadicFiltration_iff.mp (hg.stronglyMeasurable (m + 1)) _ z
    (self_mem_dyadicSquare_succ_childPoint m z)]
  exact Finset.le_sup' (fun ab : ZMod 2 × ZMod 2 ↦ |g (m + 1) (childPoint m z ab)|)
    (Finset.mem_univ (z.1 m, z.2 m))

private noncomputable def enumRep2D (m : ℕ) (jk : Fin (2 ^ m) × Fin (2 ^ m)) : G² :=
  (dyadicEnumRep m jk.1, dyadicEnumRep m jk.2)
private def firstHitSet (g : ℕ → G² → ℝ) (t : ℝ) (m : ℕ) : Set G² :=
  {z | (∀ r < m, childMax g r z ≤ t) ∧ t < childMax g m z}
private theorem firstHitSet_mem_iff_of_mem_dyadicSquare (g : ℕ → G² → ℝ) (t : ℝ) {m : ℕ}
    {z w : G²} (hw : w ∈ dyadicSquare m z) : w ∈ firstHitSet g t m ↔ z ∈ firstHitSet g t m := by
  have hr_eq : ∀ r ≤ m, childMax g r w = childMax g r z := fun r hr ↦
    childMax_eq_of_mem_dyadicSquare g (dyadicSquare_antitone z hr hw)
  simp only [firstHitSet, Set.mem_ofPred_eq]; rw [hr_eq m le_rfl]
  exact and_congr_left' (forall_congr' fun r ↦ imp_congr_right fun hrm ↦ by rw [hr_eq r hrm.le])
private theorem pairwise_disjoint_firstHitSet (g : ℕ → G² → ℝ) (t : ℝ) :
    Pairwise (fun m₁ m₂ ↦ Disjoint (firstHitSet g t m₁) (firstHitSet g t m₂)) := by
  intro m₁ m₂ hne; rw [disjoint_left]; intro z hz₁ hz₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hz₂.1 m₁ hlt, hz₁.2]
  · linarith [hz₁.1 m₂ hgt, hz₂.2]
private theorem firstHitSet_eq_biUnion_filter (g : ℕ → G² → ℝ) (t : ℝ) (m : ℕ)
    [DecidablePred (fun jk : Fin (2 ^ m) × Fin (2 ^ m) ↦ enumRep2D m jk ∈ firstHitSet g t m)] :
    firstHitSet g t m =
      ⋃ jk ∈ Finset.univ.filter (fun jk ↦ enumRep2D m jk ∈ firstHitSet g t m),
        dyadicEnumSquare m jk := by
  ext z; simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hz
    have huniv : z ∈ ⋃ jk : Fin (2 ^ m) × Fin (2 ^ m), dyadicEnumSquare m jk := by
      rw [iUnion_dyadicEnumSquare]; trivial
    obtain ⟨jk, hjk⟩ := mem_iUnion.mp huniv
    have hjk' : z ∈ dyadicSquare m (enumRep2D m jk) := by
      rwa [dyadicEnumSquare_eq_dyadicSquare] at hjk
    exact ⟨jk, (firstHitSet_mem_iff_of_mem_dyadicSquare g t hjk').mp hz, hjk⟩
  · rintro ⟨jk, hrep, hjk⟩; rw [dyadicEnumSquare_eq_dyadicSquare] at hjk
    exact (firstHitSet_mem_iff_of_mem_dyadicSquare g t hjk).mpr hrep
private theorem measurableSet_firstHitSet (g : ℕ → G² → ℝ) (t : ℝ) (m : ℕ) :
    MeasurableSet (firstHitSet g t m) := by
  classical
  rw [firstHitSet_eq_biUnion_filter g t m]
  exact Finset.measurableSet_biUnion _ fun jk _ ↦
    dyadicEnumSquare_eq_dyadicSquare m jk ▸ measurableSet_dyadicSquare m _
private noncomputable def ePredictableMax (g : ℕ → G² → ℝ) (z : G²) : ℝ≥0∞ :=
  ⨆ m : ℕ, ‖childMax g m z‖ₑ
private theorem iUnion_firstHitSet_eq (g : ℕ → G² → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (⋃ m : ℕ, firstHitSet g t m) = {z | ENNReal.ofReal t < ePredictableMax g z} := by
  classical
  ext z; simp only [mem_iUnion, firstHitSet, Set.mem_ofPred_eq, ePredictableMax, lt_iSup_iff]
  constructor
  · rintro ⟨m, _, hm⟩; refine ⟨m, ?_⟩; rw [Real.eNorm_eq_ofReal (childMax_nonneg g m z)]
    exact (ENNReal.ofReal_lt_ofReal_iff (ht.trans_lt hm)).mpr hm
  · rintro ⟨m, hm⟩
    rw [Real.eNorm_eq_ofReal (childMax_nonneg g m z),
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht] at hm
    have hex : ∃ k, t < childMax g k z := ⟨m, hm⟩
    exact ⟨Nat.find hex, fun r hr ↦ not_lt.mp (Nat.find_min hex hr), Nat.find_spec hex⟩

private theorem haarProd_ePredictableMax_gt_le {g : ℕ → G² → ℝ}
    (hg : MeasureTheory.Martingale g dyadicFiltration haarProd) {t : ℝ} (ht : 0 ≤ t) :
    haarProd {z | ENNReal.ofReal t < ePredictableMax g z} ≤
      4 * haarProd {z | ENNReal.ofReal t < eMartingaleMaximal g z} := by
  classical
  have hset_eq : {z | ENNReal.ofReal t < ePredictableMax g z} =
      ⋃ M : ℕ, ⋃ m ∈ Finset.range M, firstHitSet g t m := by
    rw [← iUnion_firstHitSet_eq g ht]; ext z; simp only [mem_iUnion, Finset.mem_range]
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨m + 1, m, Nat.lt_succ_self m, hm⟩, fun ⟨_, m, _, hm⟩ ↦ ⟨m, hm⟩⟩
  rw [hset_eq, (Monotone.measure_iUnion fun _ _ hM ↦
    biUnion_subset_biUnion_left (Finset.range_mono hM))]
  refine iSup_le fun M ↦ ?_
  let S : ∀ m : ℕ, Finset (Fin (2 ^ m) × Fin (2 ^ m)) :=
    fun m ↦ Finset.univ.filter fun jk ↦ enumRep2D m jk ∈ firstHitSet g t m
  let subSq : ∀ m : ℕ, Fin (2 ^ m) × Fin (2 ^ m) → Set G² := fun m jk ↦
    if h : enumRep2D m jk ∈ firstHitSet g t m then
      let hab : ∃ ab : ZMod 2 × ZMod 2, t < |g (m + 1) (childPoint m (enumRep2D m jk) ab)| := by
        simpa [childMax, Finset.lt_sup'_iff] using h.2
      dyadicSquare (m + 1) (childPoint m (enumRep2D m jk) hab.choose)
    else ∅
  have hsub_meas : ∀ m jk, MeasurableSet (subSq m jk) := fun m jk ↦ by
    dsimp [subSq]; split_ifs; · exact measurableSet_dyadicSquare _ _
    · exact MeasurableSet.empty
  have hsub_subset_enum : ∀ m, ∀ jk ∈ S m, subSq m jk ⊆ dyadicEnumSquare m jk := by
    intro m jk hjk
    have hrep : enumRep2D m jk ∈ firstHitSet g t m := (Finset.mem_filter.mp hjk).2
    have hsq : dyadicEnumSquare m jk = dyadicSquare m (enumRep2D m jk) :=
      dyadicEnumSquare_eq_dyadicSquare m jk
    dsimp [subSq]; rw [dite_eq_left hrep, hsq]; intro w hw
    have hw_m : w ∈ dyadicSquare m (childPoint m (enumRep2D m jk) _) :=
      dyadicSquare_antitone _ (Nat.le_succ m) hw
    rwa [← dyadicSquare_eq_iff.mpr (childPoint_mem_dyadicSquare m (enumRep2D m jk) _)] at hw_m
  have hsub_subset_max : ∀ m, ∀ jk ∈ S m,
      subSq m jk ⊆ {z | ENNReal.ofReal t < eMartingaleMaximal g z} := by
    intro m jk hjk w hw
    have hrep : enumRep2D m jk ∈ firstHitSet g t m := (Finset.mem_filter.mp hjk).2
    have hab : ∃ ab : ZMod 2 × ZMod 2, t < |g (m + 1) (childPoint m (enumRep2D m jk) ab)| := by
      simpa [childMax, Finset.lt_sup'_iff] using hrep.2
    dsimp [subSq] at hw; rw [dite_eq_left hrep] at hw
    have hgw := stronglyMeasurable_dyadicFiltration_iff.mp (hg.stronglyMeasurable (m + 1)) _ w hw
    have hlt : t < |g (m + 1) w| := by rw [hgw]; exact hab.choose_spec
    simp only [Set.mem_ofPred_eq, eMartingaleMaximal_def]
    refine lt_iSup_iff.mpr ⟨m + 1, ?_⟩; rw [Real.eNorm_eq_ofReal_abs]
    exact (ENNReal.ofReal_lt_ofReal_iff (ht.trans_lt hlt)).mpr hlt
  have hsub_meas_eq : ∀ m, ∀ jk ∈ S m,
      haarProd (dyadicEnumSquare m jk) = 4 * haarProd (subSq m jk) := by
    intro m jk hjk
    have hrep : enumRep2D m jk ∈ firstHitSet g t m := (Finset.mem_filter.mp hjk).2
    dsimp [subSq]; rw [dite_eq_left hrep, dyadicEnumSquare_eq_dyadicSquare, haarProd_dyadicSquare,
      haarProd_dyadicSquare, pow_succ', ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  let U : ℕ → Set G² := fun m ↦ ⋃ jk ∈ S m, subSq m jk
  have hU_meas : ∀ m, MeasurableSet (U m) := fun m ↦
    (S m).measurableSet_biUnion fun jk _ ↦ hsub_meas m jk
  have hU_subset_F : ∀ m, U m ⊆ firstHitSet g t m := fun m w hw ↦ by
    obtain ⟨jk, hjk, hw_sub⟩ := mem_iUnion₂.mp hw
    rw [firstHitSet_eq_biUnion_filter g t m]
    exact mem_biUnion hjk (hsub_subset_enum m jk hjk hw_sub)
  have hU_disj : Pairwise (fun m₁ m₂ ↦ Disjoint (U m₁) (U m₂)) := fun m₁ m₂ hne ↦
    (pairwise_disjoint_firstHitSet g t hne).mono (hU_subset_F m₁) (hU_subset_F m₂)
  have hFM_eq : ∀ m, haarProd (firstHitSet g t m) = 4 * haarProd (U m) := fun m ↦ by
    rw [firstHitSet_eq_biUnion_filter g t m,
      measure_biUnion_finset (fun _ _ _ _ hne ↦ pairwise_disjoint_dyadicEnumSquare m hne)
        (fun jk _ ↦ dyadicEnumSquare_eq_dyadicSquare m jk ▸ measurableSet_dyadicSquare m _),
      measure_biUnion_finset (fun jk₁ h₁ jk₂ h₂ hne ↦
        (pairwise_disjoint_dyadicEnumSquare m hne).mono
          (hsub_subset_enum m jk₁ h₁) (hsub_subset_enum m jk₂ h₂))
        (fun jk _ ↦ hsub_meas m jk),
      Finset.mul_sum]
    exact Finset.sum_congr rfl (hsub_meas_eq m)
  rw [measure_biUnion_finset (fun _ _ _ _ hne ↦ pairwise_disjoint_firstHitSet g t hne)
    (fun m _ ↦ measurableSet_firstHitSet g t m)]
  simp_rw [hFM_eq, ← Finset.mul_sum,
    ← measure_biUnion_finset (fun _ _ _ _ hne ↦ hU_disj hne) (fun m _ ↦ hU_meas m)]
  have hsub_all : (⋃ m ∈ Finset.range M, U m) ⊆
      {z | ENNReal.ofReal t < eMartingaleMaximal g z} :=
    iUnion₂_subset fun m _ ↦ iUnion₂_subset fun jk hjk ↦ hsub_subset_max m jk hjk
  gcongr

private theorem tsum_two_zpow_rpow_mul_meas_gt_le {p : ℝ} (hp0 : 0 < p) {M : G² → ℝ≥0∞}
    (hM : Measurable M) :
    (∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) *
        haarProd {z | ENNReal.ofReal ((2 : ℝ) ^ j) < M z}) ≤
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (-p))⁻¹) * ∫⁻ z, M z ^ p ∂haarProd := by
  let q : ℝ := (2 : ℝ) ^ (-p)
  have hq0 : 0 < q := Real.rpow_pos_of_pos two_pos _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let c : ℝ := (1 - q)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (sub_pos.mpr hq1)
  let fn : ℤ → G² → ℝ≥0∞ := fun j ↦
    {z | ENNReal.ofReal ((2 : ℝ) ^ j) < M z}.indicator (fun _ ↦ ENNReal.ofReal (((2 : ℝ) ^ j) ^ p))
  have hfn_meas : ∀ j, Measurable (fn j) := fun _ ↦
    measurable_const.indicator (measurableSet_lt measurable_const hM)
  have hfn_int : ∀ j, ∫⁻ z, fn j z ∂haarProd = ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) *
      haarProd {z | ENNReal.ofReal ((2 : ℝ) ^ j) < M z} := fun _ ↦ by
    rw [lintegral_indicator (measurableSet_lt measurable_const hM), setLIntegral_const]
  simp_rw [← hfn_int]
  rw [← lintegral_tsum fun j ↦ (hfn_meas j).aemeasurable, ← lintegral_const_mul _ (hM.pow_const p)]
  refine lintegral_mono fun z ↦ ?_
  cases hMz : M z with
  | top =>
    rw [ENNReal.top_rpow_of_pos hp0, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne']
    exact le_top
  | coe y =>
    rcases eq_or_lt_of_le (zero_le : 0 ≤ (y : ℝ≥0∞)) with hy0 | hy_pos
    · simp [show ∀ j : ℤ, fn j z = 0 from fun _ ↦
        indicator_of_notMem (by simp [Set.mem_ofPred_eq, hMz, ← hy0]) _]
    · have hy_real_pos : 0 < (y : ℝ) := by exact_mod_cast hy_pos
      have hy_rpow : ((y : ℝ≥0∞) ^ p) = ENNReal.ofReal ((y : ℝ) ^ p) := by
        rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_pos hy_real_pos]
      rw [hy_rpow, ← ENNReal.ofReal_mul hc_pos.le, tsum_eq_iSup_sum]; refine iSup_le fun S ↦ ?_
      classical
      let S' : Finset ℤ := S.filter fun j ↦ (2 : ℝ) ^ j < (y : ℝ)
      have hsum_eq : ∑ j ∈ S, fn j z = ∑ j ∈ S', ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [fn]
        have hiff : z ∈ {w | ENNReal.ofReal ((2 : ℝ) ^ j) < M w} ↔ (2 : ℝ) ^ j < (y : ℝ) := by
          simp only [Set.mem_ofPred_eq, hMz, ← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_lt_ofReal_iff hy_real_pos
        by_cases hj : (2 : ℝ) ^ j < (y : ℝ)
        · rw [indicator_of_mem (hiff.mpr hj), ite_eq_left_iff.mpr fun h ↦ absurd hj h]
        · rw [indicator_of_notMem (mt hiff.mp hj), ite_eq_right_iff.mpr fun h ↦ absurd h hj]
      rw [hsum_eq]; rcases S'.eq_empty_or_nonempty with hS'_emp | hS'_ne
      · rw [hS'_emp, Finset.sum_empty]; exact zero_le
      · let J : ℤ := S'.max' hS'_ne
        have hJ_rpow : ((2 : ℝ) ^ J) ^ p ≤ (y : ℝ) ^ p := Real.rpow_le_rpow (zpow_pos two_pos J).le
          (Finset.mem_filter.mp (Finset.max'_mem S' hS'_ne)).2.le hp0.le
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
        refine ENNReal.ofReal_le_ofReal ?_
        let kOf : ℤ → ℕ := fun j ↦ (J - j).toNat
        have hterm : ∀ j ∈ S', ((2 : ℝ) ^ j) ^ p = ((2 : ℝ) ^ J) ^ p * q ^ kOf j := fun j hj ↦ by
          have hj_eq : (j : ℝ) = (J : ℝ) - (kOf j : ℝ) := by
            have hk : ((kOf j : ℤ) : ℝ) = ((J - j : ℤ) : ℝ) := by
              exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.le_max' S' j hj))
            push_cast at hk; linarith
          rw [← Real.rpow_intCast (2 : ℝ) j, ← Real.rpow_intCast (2 : ℝ) J, hj_eq,
            ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le]; dsimp [q]
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (-p)) (kOf j), ← Real.rpow_mul two_pos.le,
            ← Real.rpow_add two_pos]; congr 1; ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        have hinj : Set.InjOn kOf S' := fun j₁ hj₁ j₂ hj₂ heq ↦ by
          dsimp [kOf] at heq; have h := congrArg (Nat.cast : ℕ → ℤ) heq
          rw [Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.le_max' S' j₁ hj₁)),
            Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.le_max' S' j₂ hj₂))] at h; linarith
        have hgeom : ∑ j ∈ S', q ^ kOf j ≤ c := by
          rw [← Finset.sum_image hinj]
          exact ((summable_geometric_of_lt_one hq0.le hq1).sum_le_tsum (S'.image kOf)
            fun _ _ ↦ by positivity).trans_eq (tsum_geometric_of_lt_one hq0.le hq1)
        exact (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans
          ((mul_le_mul_of_nonneg_right hJ_rpow hc_pos.le).trans_eq (mul_comm _ _))

/-! ### 6. Stopped Martingales, Limit Processes, and Mean-Zero Atomic Decomposition -/

private noncomputable def gStopped (g : ℕ → G² → ℝ) (j : ℤ) (n : ℕ) (z : G²) : ℝ := by
  classical
  exact if h : ∃ m, (2 : ℝ) ^ j < childMax g m z then g (min n (Nat.find h)) z else g n z

private theorem gStopped_eq_dite_lt (g : ℕ → G² → ℝ) (j : ℤ) (n : ℕ) (z : G²) :
    gStopped g j n z = by
      classical
      exact if h : ∃ m < n, (2 : ℝ) ^ j < childMax g m z then g (Nat.find h) z else g n z := by
  classical
  dsimp [gStopped]; by_cases hlt : ∃ m < n, (2 : ℝ) ^ j < childMax g m z
  · have hex : ∃ k, (2 : ℝ) ^ j < childMax g k z := ⟨Nat.find hlt, (Nat.find_spec hlt).2⟩
    have hfind_lt : Nat.find hex < n :=
      (Nat.find_min' hex (Nat.find_spec hlt).2).trans_lt (Nat.find_spec hlt).1
    have hfind_eq : Nat.find hex = Nat.find hlt := le_antisymm
      (Nat.find_min' hex (Nat.find_spec hlt).2) (Nat.find_min' hlt ⟨hfind_lt, Nat.find_spec hex⟩)
    rw [dite_eq_left hex, dite_eq_left hlt, min_eq_right hfind_lt.le, hfind_eq]
  · rw [dite_eq_right hlt]; split_ifs with hex
    · rw [min_eq_left (not_lt.mp fun hlt' ↦ hlt ⟨Nat.find hex, hlt', Nat.find_spec hex⟩)]
    · rfl
private theorem gStopped_of_forall_lt_le {g : ℕ → G² → ℝ} {j : ℤ} {n : ℕ} {z : G²}
    (h : ∀ m < n, childMax g m z ≤ (2 : ℝ) ^ j) : gStopped g j n z = g n z := by
  classical
  rw [gStopped_eq_dite_lt, dite_eq_right]; rintro ⟨m, hmn, hgt⟩; linarith [h m hmn]
private theorem stronglyMeasurable_gStopped {g : ℕ → G² → ℝ}
    (hg : MeasureTheory.Martingale g dyadicFiltration haarProd) (j : ℤ) (n : ℕ) :
    StronglyMeasurable[dyadicFiltration n] (gStopped g j n) := by
  classical
  refine stronglyMeasurable_dyadicFiltration_iff.mpr fun z w hw ↦ ?_
  rw [gStopped_eq_dite_lt, gStopped_eq_dite_lt]
  have hchild : ∀ m < n, childMax g m w = childMax g m z := fun m hmn ↦
    childMax_eq_of_mem_dyadicSquare g (dyadicSquare_antitone z hmn.le hw)
  have hg_eq : ∀ m ≤ n, g m w = g m z := fun m hmn ↦
    stronglyMeasurable_dyadicFiltration_iff.mp (hg.stronglyMeasurable m) z w
      (dyadicSquare_antitone z hmn hw)
  by_cases hz : ∃ m < n, (2 : ℝ) ^ j < childMax g m z
  · have hw' : ∃ m < n, (2 : ℝ) ^ j < childMax g m w := ⟨Nat.find hz, (Nat.find_spec hz).1, by
      rw [hchild _ (Nat.find_spec hz).1]; exact (Nat.find_spec hz).2⟩
    have hfind : Nat.find hw' = Nat.find hz := le_antisymm
      (Nat.find_min' hw' ⟨(Nat.find_spec hz).1, by
        rw [hchild _ (Nat.find_spec hz).1]; exact (Nat.find_spec hz).2⟩)
      (Nat.find_min' hz ⟨(Nat.find_spec hw').1, by
        rw [← hchild _ (Nat.find_spec hw').1]; exact (Nat.find_spec hw').2⟩)
    rw [dite_eq_left hw', dite_eq_left hz, hfind]
    exact hg_eq (Nat.find hz) (Nat.find_spec hz).1.le
  · have hw' : ¬ ∃ m < n, (2 : ℝ) ^ j < childMax g m w := by
      rintro ⟨m, hmn, hm⟩; rw [hchild m hmn] at hm; exact hz ⟨m, hmn, hm⟩
    rw [dite_eq_right hw', dite_eq_right hz, hg_eq n le_rfl]
private theorem abs_gStopped_le {g : ℕ → G² → ℝ}
    (hg : MeasureTheory.Martingale g dyadicFiltration haarProd) (hg0 : ∀ z, g 0 z = 0)
    (j : ℤ) (n : ℕ) (z : G²) : |gStopped g j n z| ≤ (2 : ℝ) ^ j := by
  classical
  dsimp [gStopped]; split_ifs with hex
  · cases hk : min n (Nat.find hex) with
    | zero => rw [hg0 z, abs_zero]; exact (zpow_pos two_pos j).le
    | succ r =>
      have hr_lt : r < Nat.find hex := by have := min_le_right n (Nat.find hex); omega
      exact (abs_succ_le_childMax hg r z).trans (not_lt.mp (Nat.find_min hex hr_lt))
  · push Not at hex; cases n with
    | zero => rw [hg0 z, abs_zero]; exact (zpow_pos two_pos j).le
    | succ r => exact (abs_succ_le_childMax hg r z).trans (hex r)
private theorem martingale_gStopped {g : ℕ → G² → ℝ}
    (hg : MeasureTheory.Martingale g dyadicFiltration haarProd) (j : ℤ) :
    MeasureTheory.Martingale (gStopped g j) dyadicFiltration haarProd := by
  classical
  have hadapt : StronglyAdapted dyadicFiltration (gStopped g j) := stronglyMeasurable_gStopped hg j
  have hint : ∀ n, Integrable (gStopped g j n) haarProd := fun n ↦
    integrable_of_stronglyMeasurable_dyadicFiltration (hadapt n)
  refine martingale_nat hadapt hint fun n ↦ Filter.EventuallyEq.of_eq (funext fun z ↦ ?_)
  symm; rw [condExp_dyadicFiltration_apply (hint (n + 1)) n z]
  by_cases hhit : ∃ m ≤ n, (2 : ℝ) ^ j < childMax g m z
  · have hconst : ∀ w ∈ dyadicSquare n z, gStopped g j (n + 1) w = gStopped g j n z := by
      intro w hw; obtain ⟨m, hmn, hm⟩ := hhit
      have hmw : (2 : ℝ) ^ j < childMax g m w := by
        rwa [childMax_eq_of_mem_dyadicSquare g (dyadicSquare_antitone z hmn hw)]
      have hex_w : ∃ k, (2 : ℝ) ^ j < childMax g k w := ⟨m, hmw⟩
      have hfind_le : Nat.find hex_w ≤ n := (Nat.find_min' hex_w hmw).trans hmn
      have heq_w : gStopped g j (n + 1) w = gStopped g j n w := by
        dsimp [gStopped]; rw [dite_eq_left hex_w, dite_eq_left hex_w,
          min_eq_right (Nat.le_succ_of_le hfind_le), min_eq_right hfind_le]
      rw [heq_w, stronglyMeasurable_dyadicFiltration_iff.mp (hadapt n) z w hw]
    rw [setIntegral_congr_fun (measurableSet_dyadicSquare n z) hconst, setIntegral_const,
      smul_eq_mul, haarProdReal_dyadicSquare, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ (by norm_num), one_pow, one_mul]
  · push Not at hhit
    have hg_eq : ∀ w ∈ dyadicSquare n z, gStopped g j (n + 1) w = g (n + 1) w := fun w hw ↦
      gStopped_of_forall_lt_le fun m hm ↦ by
        rw [childMax_eq_of_mem_dyadicSquare g (dyadicSquare_antitone z (Nat.le_of_lt_succ hm) hw)]
        exact hhit m (Nat.le_of_lt_succ hm)
    rw [setIntegral_congr_fun (measurableSet_dyadicSquare n z) hg_eq,
      martingale_setIntegral_dyadicSquare_eq hg (Nat.le_succ n) z,
      gStopped_of_forall_lt_le fun m hm ↦ hhit m hm.le, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ (by norm_num), one_pow, one_mul]
private theorem exists_int_bounds_gStopped {g : ℕ → G² → ℝ}
    (hg : MeasureTheory.Martingale g dyadicFiltration haarProd) (hg0 : ∀ z, g 0 z = 0)
    (n : ℕ) (z : G²) :
    ∃ (J_lo J_hi : ℤ), J_lo ≤ J_hi ∧
      (∀ j ≤ J_lo, gStopped g j n z = 0) ∧ (∀ j ≥ J_hi, gStopped g j n z = g n z) := by
  classical
  let B : ℝ := ∑ m ∈ Finset.range n, childMax g m z
  let kHi : ℕ := Nat.ceil B
  let J_hi : ℤ := (kHi : ℤ)
  have hhi : ∀ j ≥ J_hi, gStopped g j n z = g n z := fun j hj ↦
    gStopped_of_forall_lt_le fun m hmn ↦ by
      have hmB := Finset.single_le_sum (fun r _ ↦ childMax_nonneg g r z) (Finset.mem_range.mpr hmn)
      have hk2 : (kHi : ℝ) ≤ (2 : ℝ) ^ kHi := by exact_mod_cast Nat.lt_two_pow_self.le
      have hJj : (2 : ℝ) ^ J_hi ≤ (2 : ℝ) ^ j := zpow_le_zpow_right₀ (by norm_num) hj
      linarith [Nat.le_ceil B, zpow_natCast (2 : ℝ) kHi]
  by_cases hpos : ∃ m < n, 0 < childMax g m z
  · let m₀ : ℕ := Nat.find hpos
    have hm₀_lt : m₀ < n := (Nat.find_spec hpos).1
    have hgm₀ : g m₀ z = 0 := by
      cases hm₀_eq : m₀ with
      | zero => exact hg0 z
      | succ r =>
        have hr_lt : r < m₀ := by omega
        have hr_le : childMax g r z ≤ 0 := by
          by_contra hgt; exact Nat.find_min hpos hr_lt ⟨hr_lt.trans hm₀_lt, not_le.mp hgt⟩
        exact abs_nonpos_iff.mp ((abs_succ_le_childMax hg r z).trans hr_le)
    obtain ⟨kLo, hkLo⟩ : ∃ k : ℕ, (2 : ℝ)⁻¹ ^ k < childMax g m₀ z :=
      exists_pow_lt_of_lt_one (Nat.find_spec hpos).2 (by norm_num)
    let J_lo : ℤ := -(kLo : ℤ)
    refine ⟨min J_lo J_hi, J_hi, min_le_right _ _, fun j hj ↦ ?_, hhi⟩
    have h2j_lt : (2 : ℝ) ^ j < childMax g m₀ z := by
      have h1 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ J_lo :=
        zpow_le_zpow_right₀ (by norm_num) (hj.trans (min_le_left _ _))
      have h2 : (2 : ℝ) ^ J_lo = (2 : ℝ)⁻¹ ^ kLo := by
        dsimp [J_lo]; rw [zpow_neg, zpow_natCast, inv_pow]
      linarith
    have hex : ∃ m < n, (2 : ℝ) ^ j < childMax g m z := ⟨m₀, hm₀_lt, h2j_lt⟩
    have hfind : Nat.find hex = m₀ := by
      refine le_antisymm (Nat.find_min' hex ⟨hm₀_lt, h2j_lt⟩) ?_; by_contra hlt'
      have hlt_m₀ : Nat.find hex < m₀ := not_le.mp hlt'
      have hr0 : childMax g (Nat.find hex) z ≤ 0 := by
        by_contra hgt; exact Nat.find_min hpos hlt_m₀ ⟨(Nat.find_spec hex).1, not_le.mp hgt⟩
      linarith [(Nat.find_spec hex).2, zpow_pos (by norm_num : (0 : ℝ) < 2) j]
    rw [gStopped_eq_dite_lt, dite_eq_left hex, hfind, hgm₀]
  · push Not at hpos
    have hgn : g n z = 0 := by
      cases n with
      | zero => exact hg0 z
      | succ r =>
        exact abs_nonpos_iff.mp ((abs_succ_le_childMax hg r z).trans (hpos r (Nat.lt_succ_self r)))
    refine ⟨J_hi, J_hi, le_rfl, fun j _ ↦ ?_, hhi⟩
    rw [gStopped_of_forall_lt_le fun m hm ↦
      (hpos m hm).trans (zpow_pos (by norm_num : (0 : ℝ) < 2) j).le, hgn]

private noncomputable def rawLim (g : ℕ → G² → ℝ) (j : ℤ) : G² → ℝ :=
  dyadicFiltration.limitProcess (gStopped g j) haarProd
private def goodLimSet (g : ℕ → G² → ℝ) : Set G² :=
  ⋂ j : ℤ, ({z | ‖rawLim g j z‖ ≤ (2 : ℝ) ^ j} ∩
    ({z | ∃ m : ℕ, (2 : ℝ) ^ j < childMax g m z} ∪ {z | rawLim g (j + 1) z = rawLim g j z}))
private theorem measurable_rawLim (g : ℕ → G² → ℝ) (j : ℤ) : Measurable (rawLim g j) :=
  (Filtration.stronglyMeasurable_limit_process' (X := gStopped g j)
    (𝓕 := dyadicFiltration) (P := haarProd)).measurable
private theorem measurableSet_goodLimSet (g : ℕ → G² → ℝ) : MeasurableSet (goodLimSet g) := by
  refine MeasurableSet.iInter fun j ↦ MeasurableSet.inter ?_ (MeasurableSet.union ?_ ?_)
  · exact measurableSet_le (measurable_rawLim g j).norm measurable_const
  · have hu : {z | ∃ m : ℕ, (2 : ℝ) ^ j < childMax g m z} =
        ⋃ m : ℕ, {z | (2 : ℝ) ^ j < childMax g m z} := by ext z; simp
    rw [hu]; exact MeasurableSet.iUnion fun m ↦
      measurableSet_lt measurable_const (measurable_childMax g m)
  · exact measurableSet_eq_fun (measurable_rawLim g (j + 1)) (measurable_rawLim g j)
private theorem ae_tendsto_rawLim {g : ℕ → G² → ℝ}
    (hg : MeasureTheory.Martingale g dyadicFiltration haarProd) (hg0 : ∀ z, g 0 z = 0) (j : ℤ) :
    ∀ᵐ z ∂haarProd, Tendsto (fun n ↦ gStopped g j n z) atTop (𝓝 (rawLim g j z)) := by
  let R : ℝ≥0 := ⟨(2 : ℝ) ^ j, (zpow_pos two_pos j).le⟩
  have hbdd : ∀ n, eLpNorm (gStopped g j n) 1 haarProd ≤ R := fun n ↦ by
    have hmeas : AEStronglyMeasurable (gStopped g j n) haarProd :=
      (measurable_of_stronglyMeasurable_dyadicFiltration
        (stronglyMeasurable_gStopped hg j n)).aestronglyMeasurable
    have hpt : ∀ᵐ z ∂haarProd, ‖gStopped g j n z‖ ≤ (R : ℝ) :=
      Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact abs_gStopped_le hg hg0 j n z
    simpa [ENNReal.ofReal_coe_nnreal] using eLpNorm_le_of_ae_bound (p := 1) hmeas hpt
  exact (martingale_gStopped hg j).submartingale.ae_tendsto_limitProcess
    ((iSup_le hbdd).trans_lt ENNReal.coe_lt_top)
private theorem ae_mem_goodLimSet {g : ℕ → G² → ℝ}
    (hg : MeasureTheory.Martingale g dyadicFiltration haarProd) (hg0 : ∀ z, g 0 z = 0) :
    ∀ᵐ z ∂haarProd, z ∈ goodLimSet g := by
  filter_upwards [ae_all_iff.mpr (ae_tendsto_rawLim hg hg0)] with z hz
  simp only [goodLimSet, mem_iInter, mem_inter_iff, mem_union, Set.mem_ofPred_eq, Real.norm_eq_abs]
  intro j; refine ⟨le_of_tendsto' (hz j).abs fun n ↦ abs_gStopped_le hg hg0 j n z, ?_⟩
  by_cases hex : ∃ m : ℕ, (2 : ℝ) ^ j < childMax g m z
  · exact .inl hex
  · refine .inr ?_; push Not at hex
    have heq_j : ∀ n, gStopped g j n z = g n z := fun _ ↦ gStopped_of_forall_lt_le fun m _ ↦ hex m
    have heq_j1 : ∀ n, gStopped g (j + 1) n z = g n z := fun _ ↦
      gStopped_of_forall_lt_le fun m _ ↦
        (hex m).trans (zpow_le_zpow_right₀ (by norm_num) (Int.le_add_one le_rfl))
    exact tendsto_nhds_unique (by simpa [heq_j1] using hz (j + 1)) (by simpa [heq_j] using hz j)

private noncomputable def gLim (g : ℕ → G² → ℝ) (j : ℤ) : G² → ℝ :=
  (goodLimSet g).indicator (rawLim g j)
private theorem measurable_gLim (g : ℕ → G² → ℝ) (j : ℤ) : Measurable (gLim g j) :=
  (measurable_rawLim g j).indicator (measurableSet_goodLimSet g)
private theorem abs_gLim_le (g : ℕ → G² → ℝ) (j : ℤ) (z : G²) : |gLim g j z| ≤ (2 : ℝ) ^ j := by
  dsimp [gLim]
  by_cases hz : z ∈ goodLimSet g
  · rw [indicator_of_mem hz, ← Real.norm_eq_abs]; exact (mem_iInter.mp hz j).1
  · rw [indicator_of_notMem hz, abs_zero]; exact (zpow_pos two_pos j).le
private theorem integrable_gLim (g : ℕ → G² → ℝ) (j : ℤ) : Integrable (gLim g j) haarProd :=
  (MemLp.of_bound (measurable_gLim g j).aestronglyMeasurable ((2 : ℝ) ^ j)
    (Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs]; exact abs_gLim_le g j z)).integrable le_rfl

private theorem setIntegral_gLim_dyadicSquare_eq {g : ℕ → G² → ℝ}
    (hg : MeasureTheory.Martingale g dyadicFiltration haarProd) (hg0 : ∀ z, g 0 z = 0)
    (j : ℤ) (n : ℕ) (z : G²) :
    ∫ w in dyadicSquare n z, gLim g j w ∂haarProd = (4 : ℝ)⁻¹ ^ n * gStopped g j n z := by
  have hae_tend : ∀ᵐ w ∂haarProd, Tendsto (fun k ↦ gStopped g j k w) atTop (𝓝 (gLim g j w)) := by
    filter_upwards [ae_tendsto_rawLim hg hg0 j, ae_mem_goodLimSet hg hg0] with w hw hgood
    dsimp [gLim]; rwa [indicator_of_mem hgood]
  let ν : Measure G² := haarProd.restrict (dyadicSquare n z)
  have hdom : Tendsto (fun k ↦ ∫ w, gStopped g j k w ∂ν) atTop (𝓝 (∫ w, gLim g j w ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (2 : ℝ) ^ j)
      (fun k ↦ (measurable_of_stronglyMeasurable_dyadicFiltration
        (stronglyMeasurable_gStopped hg j k)).aestronglyMeasurable)
      (integrable_const _)
      (fun k ↦ Eventually.of_forall fun w ↦ by
        rw [Real.norm_eq_abs]; exact abs_gStopped_le hg hg0 j k w)
      (ae_restrict_of_ae hae_tend)
  have hconst_ev : (fun _ ↦ (4 : ℝ)⁻¹ ^ n * gStopped g j n z) =ᶠ[atTop]
      fun k ↦ ∫ w, gStopped g j k w ∂ν :=
    (eventually_ge_atTop n).mono fun _ hnk ↦
      (martingale_setIntegral_dyadicSquare_eq (martingale_gStopped hg j) hnk z).symm
  exact tendsto_nhds_unique hdom (tendsto_const_nhds.congr' hconst_ev)

private abbrev AtomIdx : Type := ℤ × Σ m : ℕ, Fin (2 ^ m) × Fin (2 ^ m)
private def isActiveAtom (g : ℕ → G² → ℝ) (idx : AtomIdx) : Prop :=
  enumRep2D idx.2.1 idx.2.2 ∈ firstHitSet g ((2 : ℝ) ^ idx.1) idx.2.1
private noncomputable def rawAtomCoeff (p : ℝ) (g : ℕ → G² → ℝ) (idx : AtomIdx) : ℝ := by
  classical
  exact if isActiveAtom g idx then 3 * (2 : ℝ) ^ idx.1 * (4 : ℝ) ^ (-(idx.2.1 : ℝ) / p) else 0
private noncomputable def rawAtomFun (p : ℝ) (g : ℕ → G² → ℝ) (idx : AtomIdx) : G² → ℝ := by
  classical
  exact if isActiveAtom g idx then
    (dyadicEnumSquare idx.2.1 idx.2.2).indicator fun z ↦
      (rawAtomCoeff p g idx)⁻¹ * (gLim g (idx.1 + 1) z - gLim g idx.1 z)
  else 0

private theorem setIntegral_gLim_sub_eq_zero_of_active {g : ℕ → G² → ℝ}
    (hg : MeasureTheory.Martingale g dyadicFiltration haarProd) (hg0 : ∀ z, g 0 z = 0)
    {j : ℤ} {m : ℕ} {z₀ : G²} (hact : z₀ ∈ firstHitSet g ((2 : ℝ) ^ j) m) :
    ∫ z in dyadicSquare m z₀, (gLim g (j + 1) z - gLim g j z) ∂haarProd = 0 := by
  rw [integral_sub (integrable_gLim g (j + 1)).integrableOn (integrable_gLim g j).integrableOn,
    setIntegral_gLim_dyadicSquare_eq hg hg0 (j + 1) m z₀,
    setIntegral_gLim_dyadicSquare_eq hg hg0 j m z₀, gStopped_of_forall_lt_le hact.1,
    gStopped_of_forall_lt_le fun r hr ↦
      (hact.1 r hr).trans (zpow_le_zpow_right₀ (by norm_num) (Int.le_add_one le_rfl)), sub_self]

private theorem isMeanZeroAtom_rawAtomFun {p : ℝ} {g : ℕ → G² → ℝ}
    (hg : MeasureTheory.Martingale g dyadicFiltration haarProd) (hg0 : ∀ z, g 0 z = 0)
    (idx : AtomIdx) : IsMeanZeroAtom p (rawAtomFun p g idx) := by
  classical
  rcases idx with ⟨j, ⟨m, jk⟩⟩; dsimp [rawAtomFun]; split_ifs with hact
  · let z₀ : G² := enumRep2D m jk
    have hsq : dyadicEnumSquare m jk = dyadicSquare m z₀ := dyadicEnumSquare_eq_dyadicSquare m jk
    have hmu_eq : rawAtomCoeff p g (j, ⟨m, jk⟩) =
        3 * (2 : ℝ) ^ j * (4 : ℝ) ^ (-(m : ℝ) / p) := by
      dsimp [rawAtomCoeff]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd hact hnot
    rw [hsq]
    refine IsMeanZeroAtom.of_forall_abs_le
      ((((measurable_gLim g (j + 1)).sub (measurable_gLim g j)).const_mul _).indicator
        (measurableSet_dyadicSquare m z₀))
      m z₀ (fun _ hz ↦ indicator_of_notMem hz _) ?_ ?_
    · rw [setIntegral_indicator (measurableSet_dyadicSquare m z₀), inter_self, integral_const_mul,
        setIntegral_gLim_sub_eq_zero_of_active hg hg0 hact, mul_zero]
    · intro z
      by_cases hz : z ∈ dyadicSquare m z₀
      · rw [indicator_of_mem hz, hmu_eq, abs_mul]
        have hmu_pos : 0 < 3 * (2 : ℝ) ^ j * (4 : ℝ) ^ (-(m : ℝ) / p) :=
          mul_pos (mul_pos (by norm_num) (zpow_pos two_pos j))
            (Real.rpow_pos_of_pos (by norm_num) _)
        rw [abs_of_pos (inv_pos.mpr hmu_pos)]
        have hdiff : |gLim g (j + 1) z - gLim g j z| ≤ 3 * (2 : ℝ) ^ j := by
          have hpow : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by
            rw [zpow_add_one₀ two_ne_zero]; ring
          linarith [abs_gLim_le g (j + 1) z, abs_gLim_le g j z,
            abs_sub (gLim g (j + 1) z) (gLim g j z)]
        calc
          (3 * (2 : ℝ) ^ j * (4 : ℝ) ^ (-(m : ℝ) / p))⁻¹ *
              |gLim g (j + 1) z - gLim g j z| ≤
              (3 * (2 : ℝ) ^ j * (4 : ℝ) ^ (-(m : ℝ) / p))⁻¹ * (3 * (2 : ℝ) ^ j) := by gcongr
          _ = ((4 : ℝ) ^ (-(m : ℝ) / p))⁻¹ := by
            have h3pos : (3 * (2 : ℝ) ^ j) ≠ 0 :=
              (mul_pos (by norm_num) (zpow_pos two_pos j)).ne'
            rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ h3pos, mul_one]
          _ = (4 : ℝ) ^ ((m : ℝ) / p) := by rw [neg_div, Real.rpow_neg (by positivity), inv_inv]
      · rw [indicator_of_notMem hz, abs_zero]; positivity
  · exact IsMeanZeroAtom.zero p

private theorem rawAtomCoeff_mul_condExp_eq {p : ℝ} {g : ℕ → G² → ℝ}
    (hg : MeasureTheory.Martingale g dyadicFiltration haarProd) (hg0 : ∀ z, g 0 z = 0)
    (j : ℤ) (m : ℕ) (jk : Fin (2 ^ m) × Fin (2 ^ m)) (n : ℕ) (z : G²) :
    rawAtomCoeff p g (j, ⟨m, jk⟩) *
        (haarProd[rawAtomFun p g (j, ⟨m, jk⟩) | dyadicFiltration n]) z = by
      classical
      exact if m < n ∧ z ∈ dyadicEnumSquare m jk ∧ z ∈ firstHitSet g ((2 : ℝ) ^ j) m then
        gStopped g (j + 1) n z - gStopped g j n z
      else 0 := by
  classical
  let idx : AtomIdx := (j, ⟨m, jk⟩)
  let z₀ : G² := enumRep2D m jk
  have hsq : dyadicEnumSquare m jk = dyadicSquare m z₀ := dyadicEnumSquare_eq_dyadicSquare m jk
  have ha_mz : IsMeanZeroAtom p (rawAtomFun p g idx) := isMeanZeroAtom_rawAtomFun hg hg0 idx
  by_cases hact : isActiveAtom g idx
  · have hmu_pos : 0 < rawAtomCoeff p g idx := by
      dsimp [rawAtomCoeff, idx]; rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hact hnot]
      exact mul_pos (mul_pos (by norm_num) (zpow_pos two_pos j))
        (Real.rpow_pos_of_pos (by norm_num) _)
    have hprod_eq : ∀ w, rawAtomCoeff p g idx * rawAtomFun p g idx w =
        (dyadicSquare m z₀).indicator (fun u ↦ gLim g (j + 1) u - gLim g j u) w := fun w ↦ by
      dsimp [rawAtomFun, idx]; rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hact hnot, hsq]
      by_cases hw : w ∈ dyadicSquare m z₀
      · rw [indicator_of_mem hw, indicator_of_mem hw, ← mul_assoc, mul_inv_cancel₀ hmu_pos.ne',
          one_mul]
      · rw [indicator_of_notMem hw, indicator_of_notMem hw, mul_zero]
    rw [condExp_dyadicFiltration_apply ha_mz.integrable n z, ← mul_assoc,
      mul_comm (rawAtomCoeff p g idx), mul_assoc, ← integral_const_mul]
    simp_rw [hprod_eq, setIntegral_indicator (measurableSet_dyadicSquare m z₀)]
    rcases le_or_gt n m with hnm | hmn
    · symm; rw [ite_eq_right_iff.mpr fun ⟨hlt, _⟩ ↦ absurd hlt (not_lt.mpr hnm)]
      rcases dyadicSquare_subset_or_disjoint hnm z z₀ with hsub | hdisj
      · rw [inter_eq_self_of_subset_right hsub,
          setIntegral_gLim_sub_eq_zero_of_active hg hg0 hact, mul_zero]
      · rw [disjoint_iff_inter_eq_empty.mp hdisj.symm, setIntegral_empty, mul_zero]
    · by_cases hz_sq : z ∈ dyadicEnumSquare m jk
      · have hz_sq' : z ∈ dyadicSquare m z₀ := hsq ▸ hz_sq
        have hz_hit : z ∈ firstHitSet g ((2 : ℝ) ^ j) m :=
          (firstHitSet_mem_iff_of_mem_dyadicSquare g ((2 : ℝ) ^ j) hz_sq').mpr hact
        have hsub : dyadicSquare n z ⊆ dyadicSquare m z₀ :=
          (dyadicSquare_eq_iff.mpr hz_sq') ▸ dyadicSquare_antitone z hmn.le
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hmn, hz_sq, hz_hit⟩ hnot,
          inter_eq_self_of_subset_left hsub,
          integral_sub (integrable_gLim g (j + 1)).integrableOn (integrable_gLim g j).integrableOn,
          setIntegral_gLim_dyadicSquare_eq hg hg0 (j + 1) n z,
          setIntegral_gLim_dyadicSquare_eq hg hg0 j n z]
        calc
          (4 : ℝ) ^ n *
              ((4 : ℝ)⁻¹ ^ n * gStopped g (j + 1) n z - (4 : ℝ)⁻¹ ^ n * gStopped g j n z) =
              ((4 : ℝ) ^ n * (4 : ℝ)⁻¹ ^ n) *
                (gStopped g (j + 1) n z - gStopped g j n z) := by ring
          _ = gStopped g (j + 1) n z - gStopped g j n z := by
            rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul]
      · have hdisj : Disjoint (dyadicSquare n z) (dyadicSquare m z₀) := by
          rcases dyadicSquare_subset_or_disjoint hmn.le z₀ z with hsub | hd
          · exact absurd (hsq.symm ▸ hsub (self_mem_dyadicSquare n z)) hz_sq
          · exact hd
        rw [disjoint_iff_inter_eq_empty.mp hdisj, setIntegral_empty, mul_zero]
        symm; exact ite_eq_right_iff.mpr fun ⟨_, hz', _⟩ ↦ absurd hz' hz_sq
  · have hmu0 : rawAtomCoeff p g idx = 0 := by
      dsimp [rawAtomCoeff, idx]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hact
    rw [hmu0, zero_mul]; symm; rw [ite_eq_right_iff]
    rintro ⟨_, hz_sq, hz_hit⟩; rw [hsq] at hz_sq
    exact absurd ((firstHitSet_mem_iff_of_mem_dyadicSquare g _ hz_sq).mp hz_hit) hact

private theorem hasSum_rawAtom_condExp {p : ℝ} {g : ℕ → G² → ℝ}
    (hg : MeasureTheory.Martingale g dyadicFiltration haarProd) (hg0 : ∀ z, g 0 z = 0)
    (n : ℕ) (z : G²) :
    HasSum (fun idx : AtomIdx ↦
      rawAtomCoeff p g idx * (haarProd[rawAtomFun p g idx | dyadicFiltration n]) z) (g n z) := by
  classical
  obtain ⟨J_lo, J_hi, hJ_le, hJ_lo, hJ_hi⟩ := exists_int_bounds_gStopped hg hg0 n z
  let jkOf : ∀ m : ℕ, Fin (2 ^ m) × Fin (2 ^ m) := fun m ↦ by
    have huniv : z ∈ ⋃ jk : Fin (2 ^ m) × Fin (2 ^ m), dyadicEnumSquare m jk := by
      rw [iUnion_dyadicEnumSquare]; trivial
    exact (mem_iUnion.mp huniv).choose
  have hjkOf_mem : ∀ m : ℕ, z ∈ dyadicEnumSquare m (jkOf m) := fun m ↦ by
    have huniv : z ∈ ⋃ jk : Fin (2 ^ m) × Fin (2 ^ m), dyadicEnumSquare m jk := by
      rw [iUnion_dyadicEnumSquare]; trivial
    exact (mem_iUnion.mp huniv).choose_spec
  let S : Finset AtomIdx :=
    (Finset.Ico J_lo J_hi) ×ˢ ((Finset.range n).biUnion fun m ↦ {⟨m, jkOf m⟩})
  let term : AtomIdx → ℝ := fun idx ↦
    rawAtomCoeff p g idx * (haarProd[rawAtomFun p g idx | dyadicFiltration n]) z
  have hzero_out : ∀ idx ∉ S, term idx = 0 := by
    rintro ⟨j, ⟨m, jk⟩⟩ hnotMem; dsimp [term]
    rw [rawAtomCoeff_mul_condExp_eq hg hg0 j m jk n z]; split_ifs with hcond
    · obtain ⟨hmn, hz_sq, _⟩ := hcond
      have hjk_eq : jk = jkOf m := by
        by_contra hne
        exact disjoint_left.mp (pairwise_disjoint_dyadicEnumSquare m hne) hz_sq (hjkOf_mem m)
      by_cases hj_mem : j ∈ Finset.Ico J_lo J_hi
      · exfalso; apply hnotMem
        refine Finset.mem_product.mpr ⟨hj_mem, Finset.mem_biUnion.mpr ⟨m, ?_, ?_⟩⟩
        · exact Finset.mem_range.mpr hmn
        · simp [hjk_eq]
      · rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hj_mem
        rcases hj_mem with hj_lt | hj_ge
        · rw [hJ_lo (j + 1) (by omega), hJ_lo j (by omega), sub_self]
        · rw [hJ_hi (j + 1) (by omega), hJ_hi j hj_ge, sub_self]
    · rfl
  have hsum_eq : ∑ b ∈ S, term b = g n z := by
    rw [Finset.sum_product]
    have hinner : ∀ j ∈ Finset.Ico J_lo J_hi,
        ∑ x ∈ (Finset.range n).biUnion (fun m ↦ ({⟨m, jkOf m⟩} : Finset _)), term (j, x) =
          gStopped g (j + 1) n z - gStopped g j n z := by
      intro j _
      rw [Finset.sum_biUnion fun _ _ _ _ hne ↦
        Finset.disjoint_singleton.mpr fun heq ↦ hne (congrArg Sigma.fst heq)]
      simp only [Finset.sum_singleton]
      by_cases hhit : ∃ m < n, (2 : ℝ) ^ j < childMax g m z
      · let m₀ : ℕ := Nat.find hhit
        have hm₀_lt : m₀ < n := (Nat.find_spec hhit).1
        have hz_hit₀ : z ∈ firstHitSet g ((2 : ℝ) ^ j) m₀ :=
          ⟨fun r hr ↦ not_lt.mp fun hgt ↦ Nat.find_min hhit hr ⟨hr.trans hm₀_lt, hgt⟩,
            (Nat.find_spec hhit).2⟩
        rw [Finset.sum_eq_single m₀]
        · dsimp [term]
          rw [rawAtomCoeff_mul_condExp_eq hg hg0 j m₀ (jkOf m₀) n z,
            ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hm₀_lt, hjkOf_mem m₀, hz_hit₀⟩ hnot]
        · intro m _ hne; dsimp [term]
          rw [rawAtomCoeff_mul_condExp_eq hg hg0 j m (jkOf m) n z, ite_eq_right_iff]
          rintro ⟨_, _, hz_hit⟩
          exact absurd hz_hit₀
            (disjoint_left.mp (pairwise_disjoint_firstHitSet g ((2 : ℝ) ^ j) hne) hz_hit)
        · intro hnot; exact absurd (Finset.mem_range.mpr hm₀_lt) hnot
      · have hzero : ∀ m ∈ Finset.range n, term (j, ⟨m, jkOf m⟩) = 0 := fun m _ ↦ by
          dsimp [term]
          rw [rawAtomCoeff_mul_condExp_eq hg hg0 j m (jkOf m) n z, ite_eq_right_iff]
          rintro ⟨hmn, _, hz_hit⟩; exact absurd ⟨m, hmn, hz_hit.2⟩ hhit
        push Not at hhit
        rw [Finset.sum_eq_zero hzero, gStopped_of_forall_lt_le hhit,
          gStopped_of_forall_lt_le fun m hm ↦
            (hhit m hm).trans (zpow_le_zpow_right₀ (by norm_num) (Int.le_add_one le_rfl)), sub_self]
    rw [Finset.sum_congr rfl hinner]
    let K : ℕ := (J_hi - J_lo).toNat
    have hJ_eq : J_hi = J_lo + (K : ℤ) := by
      have hk := Int.toNat_of_nonneg (sub_nonneg.mpr hJ_le); omega
    have hIco_eq : Finset.Ico J_lo J_hi = (Finset.range K).image (fun k : ℕ ↦ J_lo + (k : ℤ)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨(j - J_lo).toNat, ?_, ?_⟩, fun ⟨_, _, h⟩ ↦ ?_⟩
      · rw [hJ_eq] at h2; omega
      · have hk := Int.toNat_of_nonneg (sub_nonneg.mpr h1); omega
      · subst h; rw [hJ_eq]; omega
    rw [hIco_eq, Finset.sum_image fun _ _ _ _ hab ↦ by omega]
    have htel : ∑ k ∈ Finset.range K,
          (gStopped g (J_lo + (k : ℤ) + 1) n z - gStopped g (J_lo + (k : ℤ)) n z) =
        gStopped g (J_lo + (K : ℤ)) n z - gStopped g J_lo n z := by
      have harg : ∀ k : ℕ, J_lo + ((k : ℤ) + 1) = J_lo + (k : ℤ) + 1 := fun _ ↦ by ring
      simpa [Nat.cast_add, Nat.cast_one, harg] using
        Finset.sum_range_sub (fun k : ℕ ↦ gStopped g (J_lo + (k : ℤ)) n z) K
    rw [htel, ← hJ_eq, hJ_hi J_hi le_rfl, hJ_lo J_lo le_rfl, sub_zero]
  exact hsum_eq ▸ hasSum_sum_of_ne_finset_zero hzero_out

private theorem tsum_rawAtomCoeff_rpow_le {p : ℝ} (hp0 : 0 < p) {g : ℕ → G² → ℝ}
    (hg : MeasureTheory.Martingale g dyadicFiltration haarProd) :
    (∑' idx : AtomIdx, ENNReal.ofReal (|rawAtomCoeff p g idx| ^ p)) ≤
      ENNReal.ofReal (4 * 3 ^ p * (1 - (2 : ℝ) ^ (-p))⁻¹) * eHardyMartingaleNorm p g ^ p := by
  classical
  rw [tsum_prod']
  have hrow : ∀ j : ℤ,
      (∑' x : (Σ m : ℕ, Fin (2 ^ m) × Fin (2 ^ m)),
          ENNReal.ofReal (|rawAtomCoeff p g (j, x)| ^ p)) =
        ENNReal.ofReal (3 ^ p) * ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) *
          haarProd {z | ENNReal.ofReal ((2 : ℝ) ^ j) < ePredictableMax g z} := by
    intro j; rw [tsum_sigma']
    have hm_sum : ∀ m : ℕ,
        (∑' jk : Fin (2 ^ m) × Fin (2 ^ m),
            ENNReal.ofReal (|rawAtomCoeff p g (j, ⟨m, jk⟩)| ^ p)) =
          ENNReal.ofReal (3 ^ p) * ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) *
            haarProd (firstHitSet g ((2 : ℝ) ^ j) m) := by
      intro m; rw [tsum_fintype, firstHitSet_eq_biUnion_filter g ((2 : ℝ) ^ j) m,
        measure_biUnion_finset (fun _ _ _ _ hne ↦ pairwise_disjoint_dyadicEnumSquare m hne)
          (fun jk _ ↦ dyadicEnumSquare_eq_dyadicSquare m jk ▸ measurableSet_dyadicSquare m _),
        Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun jk ↦ isActiveAtom g (j, ⟨m, jk⟩))]
      have hnot_zero : ∑ jk ∈ Finset.univ.filter (fun jk ↦ ¬ isActiveAtom g (j, ⟨m, jk⟩)),
          ENNReal.ofReal (|rawAtomCoeff p g (j, ⟨m, jk⟩)| ^ p) = 0 :=
        Finset.sum_eq_zero fun jk hjk ↦ by
          have hna : ¬ isActiveAtom g (j, ⟨m, jk⟩) := (Finset.mem_filter.mp hjk).2
          dsimp [rawAtomCoeff]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hna, abs_zero,
            Real.zero_rpow hp0.ne', ENNReal.ofReal_zero]
      rw [hnot_zero, add_zero]; refine Finset.sum_congr rfl fun jk hjk ↦ ?_
      have hact : isActiveAtom g (j, ⟨m, jk⟩) := (Finset.mem_filter.mp hjk).2
      dsimp [rawAtomCoeff]; rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hact hnot]
      have hpos1 : 0 < (3 : ℝ) * (2 : ℝ) ^ j := mul_pos (by norm_num) (zpow_pos two_pos j)
      have hpos2 : 0 < (4 : ℝ) ^ (-(m : ℝ) / p) := Real.rpow_pos_of_pos (by norm_num) _
      rw [abs_of_pos (mul_pos hpos1 hpos2), Real.mul_rpow hpos1.le hpos2.le,
        Real.mul_rpow (by positivity) (zpow_pos two_pos j).le,
        ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hp0.ne',
        Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        dyadicEnumSquare_eq_dyadicSquare, haarProd_dyadicSquare,
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_ofNat]
    simp_rw [hm_sum, ENNReal.tsum_mul_left]
    rw [← measure_iUnion (pairwise_disjoint_firstHitSet g ((2 : ℝ) ^ j))
        (measurableSet_firstHitSet g ((2 : ℝ) ^ j)),
      iUnion_firstHitSet_eq g (zpow_pos two_pos j).le]
  simp_rw [hrow, mul_assoc, ENNReal.tsum_mul_left]
  have hmax_meas := measurable_eMartingaleMaximal_of_stronglyAdapted hg.stronglyAdapted
  calc
    ENNReal.ofReal (3 ^ p) * ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) *
          haarProd {z | ENNReal.ofReal ((2 : ℝ) ^ j) < ePredictableMax g z} ≤
      ENNReal.ofReal (3 ^ p) * ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) *
          (4 * haarProd {z | ENNReal.ofReal ((2 : ℝ) ^ j) < eMartingaleMaximal g z}) := by
      gcongr with j; exact haarProd_ePredictableMax_gt_le hg (zpow_pos two_pos j).le
    _ = 4 * ENNReal.ofReal (3 ^ p) * ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) *
          haarProd {z | ENNReal.ofReal ((2 : ℝ) ^ j) < eMartingaleMaximal g z} := by
      have hcomm : ∀ j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) *
            (4 * haarProd {z | ENNReal.ofReal ((2 : ℝ) ^ j) < eMartingaleMaximal g z}) =
          4 * (ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) *
            haarProd {z | ENNReal.ofReal ((2 : ℝ) ^ j) < eMartingaleMaximal g z}) := fun _ ↦ by
        ring
      simp_rw [hcomm, ENNReal.tsum_mul_left]; ring
    _ ≤ 4 * ENNReal.ofReal (3 ^ p) *
        (ENNReal.ofReal ((1 - (2 : ℝ) ^ (-p))⁻¹) * ∫⁻ z, eMartingaleMaximal g z ^ p ∂haarProd) := by
      gcongr; exact tsum_two_zpow_rpow_mul_meas_gt_le hp0 hmax_meas
    _ = ENNReal.ofReal (4 * (3 ^ p * (1 - (2 : ℝ) ^ (-p))⁻¹)) * eHardyMartingaleNorm p g ^ p := by
      have h4c : 4 * ENNReal.ofReal (3 ^ p) * ENNReal.ofReal ((1 - (2 : ℝ) ^ (-p))⁻¹) =
          ENNReal.ofReal (4 * (3 ^ p * (1 - (2 : ℝ) ^ (-p))⁻¹)) := by
        rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      rw [← mul_assoc, h4c, eHardyMartingaleNorm_rpow_eq_lintegral hp0 fun n ↦
        measurable_of_stronglyMeasurable_dyadicFiltration (hg.stronglyMeasurable n)]

/-- Uniform mean-zero atomic decomposition bound for `0 < p`: there exists `C > 0` such that every
`g ∈ H_p(G × G)` with `g 0 = 0` admits a mean-zero atomic decomposition satisfying
`∑' k, |μ_seq k| ^ p ≤ C * (hardyMartingaleNorm p g) ^ p`. -/
theorem exists_meanZeroAtomDecomp_tsum_le {p : ℝ} (hp0 : 0 < p) :
    ∃ C > 0, ∀ g : ℕ → G² → ℝ, MemHardyMartingale p g → (∀ z, g 0 z = 0) →
      ∃ (a : ℕ → G² → ℝ) (μ_seq : ℕ → ℝ), IsMeanZeroAtomDecomp p g a μ_seq ∧
        (∑' k, |μ_seq k| ^ p) ≤ C * (hardyMartingaleNorm p g) ^ p := by
  let C₀ : ℝ := 4 * 3 ^ p * (1 - (2 : ℝ) ^ (-p))⁻¹
  have hq_lt : (2 : ℝ) ^ (-p) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hC₀_pos : 0 < C₀ := mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) p))
    (inv_pos.mpr (sub_pos.mpr hq_lt))
  refine ⟨C₀, hC₀_pos, fun g hg hg0 ↦ ?_⟩
  obtain ⟨_, hg_mart, hg_fin⟩ := memHardyMartingale_iff.mp hg
  have hg_norm_nn : 0 ≤ hardyMartingaleNorm p g := by rw [hardyMartingaleNorm_def]; positivity
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat AtomIdx
  let a : ℕ → G² → ℝ := Function.extend enc (rawAtomFun p g) 0
  let μ_seq : ℕ → ℝ := Function.extend enc (rawAtomCoeff p g) 0
  have ha_mz : ∀ k, IsMeanZeroAtom p (a k) := fun k ↦ by
    classical
    by_cases hk : k ∈ Set.range enc
    · obtain ⟨idx, rfl⟩ := hk; dsimp [a]; rw [henc.extend_apply]
      exact isMeanZeroAtom_rawAtomFun hg_mart hg0 idx
    · dsimp [a]; rw [Function.extend_apply' _ _ _ hk, Pi.zero_apply]; exact IsMeanZeroAtom.zero p
  have henn_bound : (∑' k : ℕ, ENNReal.ofReal (|μ_seq k| ^ p)) ≤
      ENNReal.ofReal (C₀ * (hardyMartingaleNorm p g) ^ p) := by
    have hsupp : Function.support (fun k : ℕ ↦ ENNReal.ofReal (|μ_seq k| ^ p)) ⊆ Set.range enc := by
      intro k hk; by_contra hnot; apply hk; dsimp [μ_seq]
      rw [Function.extend_apply' _ _ _ hnot, Pi.zero_apply, abs_zero, Real.zero_rpow hp0.ne',
        ENNReal.ofReal_zero]
    have hnorm_eq : ENNReal.ofReal C₀ * eHardyMartingaleNorm p g ^ p =
        ENNReal.ofReal (C₀ * (hardyMartingaleNorm p g) ^ p) := by
      rw [hardyMartingaleNorm_def, ENNReal.ofReal_mul hC₀_pos.le,
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
        ENNReal.ofReal_toReal hg_fin.ne]
    rw [← henc.tsum_eq hsupp, ← hnorm_eq]
    simp_rw [μ_seq, henc.extend_apply]
    exact tsum_rawAtomCoeff_rpow_le hp0 hg_mart
  have hsum_bdd : ∀ S : Finset ℕ, ∑ k ∈ S, |μ_seq k| ^ p ≤
      C₀ * (hardyMartingaleNorm p g) ^ p := fun S ↦ by
    have henn : ENNReal.ofReal (∑ k ∈ S, |μ_seq k| ^ p) ≤
        ENNReal.ofReal (C₀ * (hardyMartingaleNorm p g) ^ p) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      exact (sum_le_tsum S).trans henn_bound
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp henn
  have hμ_sum : Summable (fun k : ℕ ↦ |μ_seq k| ^ p) :=
    summable_of_sum_le (fun _ ↦ by positivity) hsum_bdd
  have htsum_le : (∑' k : ℕ, |μ_seq k| ^ p) ≤ C₀ * (hardyMartingaleNorm p g) ^ p := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hμ_sum] at henn_bound
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp henn_bound
  have hcond_sum : ∀ n z,
      HasSum (fun k ↦ μ_seq k * (haarProd[a k | dyadicFiltration n]) z) (g n z) := fun n z ↦ by
    have hcomp : (fun k : ℕ ↦ μ_seq k * (haarProd[a k | dyadicFiltration n]) z) ∘ enc =
        fun idx ↦ rawAtomCoeff p g idx * (haarProd[rawAtomFun p g idx | dyadicFiltration n]) z :=
      funext fun idx ↦ by simp [Function.comp_apply, μ_seq, a, henc.extend_apply]
    have hout : ∀ k ∉ Set.range enc,
        μ_seq k * (haarProd[a k | dyadicFiltration n]) z = 0 := fun k hk ↦ by
      dsimp [μ_seq]; rw [Function.extend_apply' _ _ _ hk, Pi.zero_apply, zero_mul]
    rw [← henc.hasSum_iff hout, hcomp]; exact hasSum_rawAtom_condExp hg_mart hg0 n z
  exact ⟨a, μ_seq, isMeanZeroAtomDecomp_iff.mpr ⟨ha_mz, hμ_sum, hcond_sum⟩, htsum_le⟩

/-! ### 7. Full Atomic Decomposition Theorem and Quasi-Norm Equivalence -/

/-- Uniform atomic decomposition bound for `0 < p ≤ 1`: there exists `C > 0` such that every
`f ∈ H_p(G × G)` admits a `p`-atomic decomposition satisfying
`∑' k, |μ_seq k| ^ p ≤ C * (hardyMartingaleNorm p f) ^ p`. -/
theorem exists_atomDecomp_tsum_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ C > 0, ∀ f : ℕ → G² → ℝ, MemHardyMartingale p f →
      ∃ (a : ℕ → G² → ℝ) (μ_seq : ℕ → ℝ), IsAtomDecomp p f a μ_seq ∧
        (∑' k, |μ_seq k| ^ p) ≤ C * (hardyMartingaleNorm p f) ^ p := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_meanZeroAtomDecomp_tsum_le hp0
  refine ⟨1 + 2 * C₀, by positivity, fun f hf ↦ ?_⟩
  obtain ⟨_, hf_mart, hf_fin⟩ := memHardyMartingale_iff.mp hf
  have hf_norm_nn : 0 ≤ hardyMartingaleNorm p f := by rw [hardyMartingaleNorm_def]; positivity
  let c₀ : ℝ := f 0 0
  have hf0_eq : ∀ z, f 0 z = c₀ := fun z ↦
    stronglyMeasurable_dyadicFiltration_iff.mp (hf_mart.stronglyMeasurable 0) 0 z
      (by simp [dyadicSquare_zero])
  have hc₀_le : ‖c₀‖ₑ ^ p ≤ eHardyMartingaleNorm p f ^ p := by
    rw [eHardyMartingaleNorm_rpow_eq_lintegral hp0 fun n ↦
      measurable_of_stronglyMeasurable_dyadicFiltration (hf_mart.stronglyMeasurable n)]
    have hconst : ‖c₀‖ₑ ^ p = ∫⁻ _z, ‖c₀‖ₑ ^ p ∂haarProd := by simp
    rw [hconst]; refine lintegral_mono fun z ↦ ENNReal.rpow_le_rpow ?_ hp0.le
    rw [eMartingaleMaximal_def, ← hf0_eq z]; exact le_iSup (fun n ↦ ‖f n z‖ₑ) 0
  have hc₀_real : |c₀| ^ p ≤ (hardyMartingaleNorm p f) ^ p := by
    have henn : ENNReal.ofReal (|c₀| ^ p) ≤ ENNReal.ofReal ((hardyMartingaleNorm p f) ^ p) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg c₀) hp0.le, ← Real.eNorm_eq_ofReal_abs,
        hardyMartingaleNorm_def, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
        ENNReal.ofReal_toReal hf_fin.ne]
      exact hc₀_le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp henn
  let g : ℕ → G² → ℝ := f - fun _ _ ↦ c₀
  have hg_mart : MeasureTheory.Martingale g dyadicFiltration haarProd :=
    hf_mart.sub (MeasureTheory.martingale_const dyadicFiltration haarProd c₀)
  have hg0 : ∀ z, g 0 z = 0 := fun z ↦ by change f 0 z - c₀ = 0; rw [hf0_eq z, sub_self]
  have hg_rpow_le : eHardyMartingaleNorm p g ^ p ≤ 2 * eHardyMartingaleNorm p f ^ p := by
    rw [eHardyMartingaleNorm_rpow_eq_lintegral hp0 fun n ↦
        measurable_of_stronglyMeasurable_dyadicFiltration (hg_mart.stronglyMeasurable n)]
    have hpt : ∀ z, eMartingaleMaximal g z ^ p ≤ eMartingaleMaximal f z ^ p + ‖c₀‖ₑ ^ p :=
      fun z ↦ by
        have hsup : eMartingaleMaximal g z ≤ eMartingaleMaximal f z + ‖c₀‖ₑ := by
          rw [eMartingaleMaximal_def]; refine iSup_le fun n ↦ ?_
          change ‖f n z - c₀‖ₑ ≤ eMartingaleMaximal f z + ‖c₀‖ₑ
          have hle_max : ‖f n z‖ₑ ≤ eMartingaleMaximal f z := by
            rw [eMartingaleMaximal_def]; exact le_iSup (fun m ↦ ‖f m z‖ₑ) n
          exact (eNorm_sub_le : ‖f n z - c₀‖ₑ ≤ ‖f n z‖ₑ + ‖c₀‖ₑ).trans (by gcongr)
        exact (ENNReal.rpow_le_rpow hsup hp0.le).trans (ennreal_add_rpow_le hp0 hp1)
    calc
      ∫⁻ z, eMartingaleMaximal g z ^ p ∂haarProd ≤
          ∫⁻ z, (eMartingaleMaximal f z ^ p + ‖c₀‖ₑ ^ p) ∂haarProd := lintegral_mono hpt
      _ = (∫⁻ z, eMartingaleMaximal f z ^ p ∂haarProd) + ‖c₀‖ₑ ^ p := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      _ = eHardyMartingaleNorm p f ^ p + ‖c₀‖ₑ ^ p := by
        rw [eHardyMartingaleNorm_rpow_eq_lintegral hp0 fun n ↦
          measurable_of_stronglyMeasurable_dyadicFiltration (hf_mart.stronglyMeasurable n)]
      _ ≤ eHardyMartingaleNorm p f ^ p + eHardyMartingaleNorm p f ^ p := by gcongr
      _ = 2 * eHardyMartingaleNorm p f ^ p := (two_mul _).symm
  have hg_fin : eHardyMartingaleNorm p g < ∞ := by
    have hrpow_lt : eHardyMartingaleNorm p g ^ p < ∞ := hg_rpow_le.trans_lt
      (ENNReal.mul_lt_top (by norm_num) (ENNReal.rpow_lt_top_of_nonneg hp0.le hf_fin.ne))
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos hp0] at hrpow_lt; exact lt_irrefl _ hrpow_lt
  have hg_real_le : (hardyMartingaleNorm p g) ^ p ≤ 2 * (hardyMartingaleNorm p f) ^ p := by
    have henn : ENNReal.ofReal ((hardyMartingaleNorm p g) ^ p) ≤
        ENNReal.ofReal (2 * (hardyMartingaleNorm p f) ^ p) := by
      rw [hardyMartingaleNorm_def, hardyMartingaleNorm_def,
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
        ENNReal.ofReal_toReal hg_fin.ne, ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
        ENNReal.ofReal_toReal hf_fin.ne, ENNReal.ofReal_ofNat]
      exact hg_rpow_le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp henn
  obtain ⟨a_mz, μ_mz, hdecomp_mz, htsum_mz⟩ :=
    hC₀ g (memHardyMartingale_iff.mpr ⟨hp0, hg_mart, hg_fin⟩) hg0
  obtain ⟨ha_mz, hμ_mz_sum, hcond_mz⟩ := isMeanZeroAtomDecomp_iff.mp hdecomp_mz
  let a : ℕ → G² → ℝ := fun k ↦ Nat.casesOn k (fun _ ↦ 1) a_mz
  let μ_seq : ℕ → ℝ := fun k ↦ Nat.casesOn k c₀ μ_mz
  have ha_atom : ∀ k, IsAtom p (a k) := fun k ↦ by
    cases k with
    | zero => exact IsAtom.const_one p
    | succ m => exact isAtom_iff.mpr (.inr (ha_mz m))
  have hμ_sum : Summable (fun k ↦ |μ_seq k| ^ p) := (summable_nat_add_iff 1).mp hμ_mz_sum
  have htsum_total : (∑' k, |μ_seq k| ^ p) ≤ (1 + 2 * C₀) * (hardyMartingaleNorm p f) ^ p := by
    rw [hμ_sum.tsum_eq_zero_add]
    change |c₀| ^ p + ∑' k, |μ_mz k| ^ p ≤ (1 + 2 * C₀) * (hardyMartingaleNorm p f) ^ p
    nlinarith
  have hcond_total : ∀ n z,
      HasSum (fun k ↦ μ_seq k * (haarProd[a k | dyadicFiltration n]) z) (f n z) := fun n z ↦ by
    let term : ℕ → ℝ := fun k ↦ μ_seq k * (haarProd[a k | dyadicFiltration n]) z
    have h0 : ∑ i ∈ Finset.range 1, term i = c₀ := by simp [term, μ_seq, a, condExp_const_one_apply]
    have hshift : HasSum (fun k ↦ term (k + 1)) (f n z - ∑ i ∈ Finset.range 1, term i) := by
      rw [h0]; exact hcond_mz n z
    exact (hasSum_nat_add_iff' 1).mp hshift
  exact ⟨a, μ_seq, isAtomDecomp_iff.mpr ⟨ha_atom, hμ_sum, hcond_total⟩, htsum_total⟩

/-- Characterization of the mean-zero martingale Hardy subspace `{f ∈ H_p(G × G) | f_0 = 0}`
(`0 < p ≤ 1`) via mean-zero atomic decompositions. -/
theorem memHardyMartingale_and_zero_iff_exists_meanZeroAtomDecomp {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) {f : ℕ → G² → ℝ} :
    (MemHardyMartingale p f ∧ ∀ z, f 0 z = 0) ↔
      ∃ (a : ℕ → G² → ℝ) (μ_seq : ℕ → ℝ), IsMeanZeroAtomDecomp p f a μ_seq :=
  ⟨fun ⟨hf, hf0⟩ ↦ let ⟨_, _, hC⟩ := exists_meanZeroAtomDecomp_tsum_le hp0
    let ⟨a, μ_seq, hdecomp, _⟩ := hC f hf hf0; ⟨a, μ_seq, hdecomp⟩,
   fun ⟨_, _, hdecomp⟩ ↦ ⟨hdecomp.isAtomDecomp.memHardyMartingale hp0 hp1, hdecomp.apply_zero⟩⟩

/-- Atomic decomposition characterization of `MemHardyMartingale p f` (`0 < p ≤ 1`): `f` belongs to
`H_p(G × G)` if and only if `f` admits a `p`-atomic decomposition. -/
theorem memHardyMartingale_iff_exists_atomDecomp {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {f : ℕ → G² → ℝ} :
    MemHardyMartingale p f ↔
      ∃ (a : ℕ → G² → ℝ) (μ_seq : ℕ → ℝ), IsAtomDecomp p f a μ_seq :=
  ⟨fun hmem ↦ let ⟨_, _, hC⟩ := exists_atomDecomp_tsum_le hp0 hp1
    let ⟨a, μ_seq, hdecomp, _⟩ := hC f hmem; ⟨a, μ_seq, hdecomp⟩,
   fun ⟨_, _, hdecomp⟩ ↦ hdecomp.memHardyMartingale hp0 hp1⟩

/-- For a `dyadicFiltration`-martingale `f` and `0 < p ≤ 1`, `eHardyMartingaleNorm p f < ∞` holds if
and only if `f` admits a `p`-atomic decomposition. -/
theorem eHardyMartingaleNorm_lt_top_iff_exists_atomDecomp {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {f : ℕ → G² → ℝ} (hf : MeasureTheory.Martingale f dyadicFiltration haarProd) :
    eHardyMartingaleNorm p f < ∞ ↔
      ∃ (a : ℕ → G² → ℝ) (μ_seq : ℕ → ℝ), IsAtomDecomp p f a μ_seq := by
  rw [← memHardyMartingale_iff_exists_atomDecomp hp0 hp1, memHardyMartingale_iff]
  exact ⟨fun hfin ↦ ⟨hp0, hf, hfin⟩, fun ⟨_, _, hfin⟩ ↦ hfin⟩

/-- The infimal atomic decomposition quasi-norm
`inf { (∑_k |μ_seq k| ^ p) ^ (1 / p) | IsAtomDecomp p f a μ_seq }` on `H_p(G × G)`. -/
noncomputable def atomDecompQuasiNorm (p : ℝ) (f : ℕ → G² → ℝ) : ℝ :=
  sInf {q : ℝ | ∃ (a : ℕ → G² → ℝ) (μ_seq : ℕ → ℝ),
    IsAtomDecomp p f a μ_seq ∧ q = (∑' k, |μ_seq k| ^ p) ^ (1 / p)}
theorem atomDecompQuasiNorm_def (p : ℝ) (f : ℕ → G² → ℝ) :
    atomDecompQuasiNorm p f = sInf {q : ℝ | ∃ (a : ℕ → G² → ℝ) (μ_seq : ℕ → ℝ),
      IsAtomDecomp p f a μ_seq ∧ q = (∑' k, |μ_seq k| ^ p) ^ (1 / p)} := by rfl

/-- Equivalence of `hardyMartingaleNorm p` and `atomDecompQuasiNorm p` on `MemHardyMartingale p`
for `0 < p ≤ 1`: there exist constants `c₁ > 0` and `c₂ > 0` independent of `f` such that
`c₁ * atomDecompQuasiNorm p f ≤ hardyMartingaleNorm p f ≤ c₂ * atomDecompQuasiNorm p f`. -/
theorem exists_constants_hardyMartingaleNorm_equiv_atomDecompQuasiNorm {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ f : ℕ → G² → ℝ, MemHardyMartingale p f →
      c₁ * atomDecompQuasiNorm p f ≤ hardyMartingaleNorm p f ∧
        hardyMartingaleNorm p f ≤ c₂ * atomDecompQuasiNorm p f := by
  obtain ⟨C, hC_pos, hC⟩ := exists_atomDecomp_tsum_le hp0 hp1
  let K : ℝ := C ^ (1 / p)
  have hK_pos : 0 < K := Real.rpow_pos_of_pos hC_pos _
  refine ⟨K⁻¹, inv_pos.mpr hK_pos, 1, zero_lt_one, fun f hf ↦ ?_⟩
  let S : Set ℝ := {q : ℝ | ∃ (a : ℕ → G² → ℝ) (μ_seq : ℕ → ℝ),
    IsAtomDecomp p f a μ_seq ∧ q = (∑' k, |μ_seq k| ^ p) ^ (1 / p)}
  obtain ⟨a₀, μ₀, hdecomp₀, htsum₀⟩ := hC f hf
  have hS_ne : S.Nonempty := ⟨(∑' k, |μ₀ k| ^ p) ^ (1 / p), a₀, μ₀, hdecomp₀, rfl⟩
  have hS_lb : ∀ q ∈ S, hardyMartingaleNorm p f ≤ q := by
    rintro q ⟨a, μ_seq, hdecomp, rfl⟩; exact hdecomp.hardyMartingaleNorm_le hp0 hp1
  have hS_bdd : BddBelow S := ⟨hardyMartingaleNorm p f, hS_lb⟩
  constructor
  · have hnorm_nn : 0 ≤ hardyMartingaleNorm p f := by rw [hardyMartingaleNorm_def]; positivity
    have hinf_le : atomDecompQuasiNorm p f ≤ K * hardyMartingaleNorm p f := by
      rw [atomDecompQuasiNorm_def]
      refine (csInf_le hS_bdd ⟨a₀, μ₀, hdecomp₀, rfl⟩).trans ?_
      calc
        (∑' k, |μ₀ k| ^ p) ^ (1 / p) ≤ (C * (hardyMartingaleNorm p f) ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) htsum₀ (one_div_pos.mpr hp0).le
        _ = K * hardyMartingaleNorm p f := by
          rw [Real.mul_rpow hC_pos.le (by positivity), ← Real.rpow_mul hnorm_nn,
            mul_one_div_cancel hp0.ne', Real.rpow_one]
    calc
      K⁻¹ * atomDecompQuasiNorm p f ≤ K⁻¹ * (K * hardyMartingaleNorm p f) := by gcongr
      _ = hardyMartingaleNorm p f := inv_mul_cancel_left₀ hK_pos.ne' _
  · rw [one_mul, atomDecompQuasiNorm_def]; exact le_csInf hS_ne hS_lb

end Papers.arxiv_1410_7205
