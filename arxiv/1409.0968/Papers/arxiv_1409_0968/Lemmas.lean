module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodong Cao, Hongmin Xu, Xu You,
   "Multiple-correction and Faster Approximation", arXiv:1409.0968,
   https://arxiv.org/abs/1409.0968. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CentralBinom
public import Mathlib.Algebra.ContinuedFractions.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Algebra.ContinuedFractions.Convergence
import PaperLib.Algebra.ContinuedFractions.Equivalence
import PaperLib.Analysis.SpecificLimits.StolzCesaro
import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Algebra.ContinuedFractions.ConvergentsEquiv
import Mathlib.Algebra.ContinuedFractions.Translations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.EReal.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Foundational Lemmas for Multiple-Correction Approximation

Formalizes Section 2 ("Some Lemmas") and asymptotic transfer helpers for `arXiv:1409.0968`:

* **Lemma 1** (`lemma1_finite`, `lemma1_atTop`, `lemma1_atBot`, `lemma1_ereal`): Mortici's
  convergence-rate criterion (`s > 1`, `x n → 0`, `n^s (x n - x (n + 1)) → l ∈ [-∞, +∞]` implies
  `n^(s - 1) x n → l / (s - 1)`).
* **Lemma 2** (`q`, `qApprox`, `brounckerGCF`): Brouncker's continued fraction
  for `q(n) = (Γ(n + 1/2) / Γ(n + 1))^2`, together with the alternating convergent inequalities
  `strictMono_qApprox_even`, `strictAnti_qApprox_odd`, `qApprox_even_lt_q`, `q_lt_qApprox_odd`, and
  `tendsto_qApprox_atTop`.
* **Lemma 3** (`lemma3`): Midpoint integral inequality `f (a + 1/2) < ∫ x in a..a+1, f x` when
  `f''` is continuous and strictly positive on `[a, a + 1]`.
* **Asymptotic helpers**: `isBigO_log_one_add_mul_inv_sub_taylor` and
  `tendsto_sub_limit_of_diff_isBigO` reducing rational-logarithmic telescoping asymptotics to
  polynomial identities.

## Source correspondence

* `main.tex`:
  - Lemma 1, Eqs. `(2.1)`–`(2.2)`: `lemma1_finite`, `lemma1_atTop`, `lemma1_atBot`,
    `lemma1_ereal`.
  - Lemma 2, Eqs. `(2.3)`–`(2.6)`, and Eq. `(4.32)`: `q`, `qApprox`, `brounckerGCF`,
    `strictMono_qApprox_even`, `strictAnti_qApprox_odd`, `qApprox_even_lt_q`, `q_lt_qApprox_odd`,
    `tendsto_qApprox_atTop`.
  - Lemma 3, Eq. `(2.7)`: `lemma3`.
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped Nat

namespace Papers.arxiv_1409_0968

/-! ### Lemma 1: Mortici's Convergence-Rate Criterion -/

private lemma rpow_one_sub_diff_tendsto {s : ℝ} (_hs : 1 < s) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ s * (((n : ℝ) + 1) ^ (1 - s) - ((n : ℝ) + 2) ^ (1 - s)))
      atTop (𝓝 (s - 1)) := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (1 - s)) (1 - s) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) + t) 1 0 := (hasDerivAt_id 0).const_add 1
    simpa using h1.rpow_const (p := 1 - s) (by norm_num)
  have hslope : Tendsto (fun t : ℝ ↦ ((1 + t) ^ (1 - s) - 1) / t) (𝓝[≠] 0) (𝓝 (1 - s)) := by
    have hs0 := hderiv.tendsto_slope_zero
    refine hs0.congr fun t ↦ ?_
    simp [div_eq_inv_mul]
  have hinv_tend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    · exact Eventually.of_forall fun n ↦ inv_ne_zero (by positivity)
  have hdiff_factor : Tendsto (fun n : ℕ ↦
      ((n : ℝ) + 1) * (1 - (1 + ((n : ℝ) + 1)⁻¹) ^ (1 - s))) atTop (𝓝 (s - 1)) := by
    have hneg : Tendsto (fun t : ℝ ↦ -(((1 + t) ^ (1 - s) - 1) / t)) (𝓝[≠] 0) (𝓝 (-(1 - s))) :=
      hslope.neg
    rw [show -(1 - s) = s - 1 by ring] at hneg
    refine (hneg.comp hinv_tend).congr' ?_
    filter_upwards with n
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [Function.comp_def]
    field_simp [hn1]
    ring
  have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) ^ s) atTop (𝓝 1) := by
    have hbase : Tendsto (fun n : ℕ ↦ (1 + (n : ℝ)⁻¹)⁻¹) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      simpa using h.inv₀ (by norm_num)
    have hrpow : Tendsto (fun n : ℕ ↦ ((1 + (n : ℝ)⁻¹)⁻¹) ^ s) atTop (𝓝 ((1 : ℝ) ^ s)) :=
      hbase.rpow_const (Or.inl (by norm_num))
    rw [Real.one_rpow] at hrpow
    refine hrpow.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    congr 1
    field_simp [hn_ne]
  have hprod := hratio.mul hdiff_factor
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (n : ℝ) + 2 = ((n : ℝ) + 1) * (1 + ((n : ℝ) + 1)⁻¹) := by
    field_simp [hn1_pos.ne']
    ring
  rw [hn2, Real.mul_rpow hn1_pos.le (by positivity), Real.div_rpow hn_pos.le hn1_pos.le]
  have hpow_split : ((n : ℝ) + 1) ^ (-s) * ((n : ℝ) + 1) = ((n : ℝ) + 1) ^ (1 - s) := by
    rw [← Real.rpow_add_one hn1_pos.ne' (-s)]
    congr 1; ring
  calc ((n : ℝ) ^ s / ((n : ℝ) + 1) ^ s) *
        (((n : ℝ) + 1) * (1 - (1 + ((n : ℝ) + 1)⁻¹) ^ (1 - s)))
      = (n : ℝ) ^ s * (((n : ℝ) + 1) ^ (-s) * ((n : ℝ) + 1) *
          (1 - (1 + ((n : ℝ) + 1)⁻¹) ^ (1 - s))) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hn1_pos.le]; ring
    _ = (n : ℝ) ^ s * (((n : ℝ) + 1) ^ (1 - s) -
          ((n : ℝ) + 1) ^ (1 - s) * (1 + ((n : ℝ) + 1)⁻¹) ^ (1 - s)) := by
        rw [hpow_split]; ring

/-- Convergence-rate criterion (finite limit case): if `s > 1`, `x n → 0`, and
`n^s * (x n - x (n + 1)) → l`, then `n^(s - 1) * x n → l / (s - 1)`. -/
theorem lemma1_finite {x : ℕ → ℝ} {s l : ℝ} (hs : 1 < s) (hx : Tendsto x atTop (𝓝 0))
    (hdiff : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ s * (x n - x (n + 1))) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (s - 1) * x n) atTop (𝓝 (l / (s - 1))) := by
  let b : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (1 - s)
  have hb_anti : StrictAnti b := fun m n hmn ↦ by
    dsimp [b]
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlt : (m : ℝ) + 1 < (n : ℝ) + 1 := by exact_mod_cast Nat.add_lt_add_right hmn 1
    rw [show (1 - s : ℝ) = -(s - 1) by ring, Real.rpow_neg hm.le, Real.rpow_neg hn.le]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hm _)
      (Real.rpow_lt_rpow hm.le hlt (by linarith))
  have hb_zero : Tendsto b atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(s - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact h.congr fun n ↦ by dsimp [b]; congr 1; ring
  have hb_diff := rpow_one_sub_diff_tendsto hs
  have hs1 : (s - 1) ≠ 0 := by linarith
  have hquot : Tendsto (fun n : ℕ ↦ (b n - b (n + 1))⁻¹ • (x n - x (n + 1)))
      atTop (𝓝 (l / (s - 1))) := by
    have hdiv := hdiff.div hb_diff hs1
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ s := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) s
    have hbd : b n - b (n + 1) ≠ 0 := (sub_pos.mpr (hb_anti (Nat.lt_succ_self n))).ne'
    dsimp [b]
    rw [inv_mul_eq_div]
    push_cast
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
    field_simp [hn_pos.ne', hbd]
  have hsc := (Filter.tendsto_stolz_cesaro_zero hb_anti hb_zero hx hquot).2
  have hfac : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) ^ (s - 1)) atTop (𝓝 1) := by
    have hbase : Tendsto (fun n : ℕ ↦ (1 + (n : ℝ)⁻¹)⁻¹) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      simpa using h.inv₀ (by norm_num)
    have hrpow := hbase.rpow_const (p := s - 1) (Or.inl (by norm_num))
    rw [Real.one_rpow] at hrpow
    refine hrpow.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    congr 1
    field_simp [hn_ne]
  have hprod := hfac.mul hsc
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  dsimp [b]
  rw [Real.div_rpow hn_pos.le hn1_pos.le, show (1 - s) = -(s - 1) by ring,
    Real.rpow_neg hn1_pos.le, inv_inv]
  have hpow_ne : ((n : ℝ) + 1) ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos hn1_pos _).ne'
  field_simp [hpow_ne]

/-- Convergence-rate criterion (`+∞` limit case): if `s > 1`, `x n → 0`, and
`n^s * (x n - x (n + 1)) → +∞`, then `n^(s - 1) * x n → +∞`. -/
theorem lemma1_atTop {x : ℕ → ℝ} {s : ℝ} (hs : 1 < s) (hx : Tendsto x atTop (𝓝 0))
    (hdiff : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ s * (x n - x (n + 1))) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (s - 1) * x n) atTop atTop := by
  let b : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (1 - s)
  have hb_zero : Tendsto b atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(s - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact h.congr fun n ↦ by dsimp [b]; congr 1; ring
  have hb_diff := rpow_one_sub_diff_tendsto hs
  have hbd_upper : ∀ᶠ (n : ℕ) in atTop,
      (n : ℝ) ^ s * (b n - b (n + 1)) ≤ 2 * (s - 1) := by
    filter_upwards [hb_diff.eventually (Iio_mem_nhds (by linarith : s - 1 < 2 * (s - 1)))] with n hn
    dsimp [b]
    push_cast
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
    exact hn.le
  rw [tendsto_atTop_atTop]
  intro M
  let M' : ℝ := max (2 * M) 1
  have hM'_pos : 0 < M' := lt_max_of_lt_right one_pos
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hdiff.eventually_ge_atTop (M' * (2 * (s - 1))))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hbd_upper
  let N : ℕ := max (max N₁ N₂) 1
  have hstep : ∀ k : ℕ, N ≤ k → M' * (b k - b (k + 1)) ≤ x k - x (k + 1) := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hks : (0 : ℝ) < (k : ℝ) ^ s := Real.rpow_pos_of_pos hk_pos s
    have h1 := hN₁ k (by omega)
    have h2 := hN₂ k (by omega)
    have h3 : M' * ((k : ℝ) ^ s * (b k - b (k + 1))) ≤ M' * (2 * (s - 1)) :=
      mul_le_mul_of_nonneg_left h2 hM'_pos.le
    have h4 : (k : ℝ) ^ s * (M' * (b k - b (k + 1))) ≤ (k : ℝ) ^ s * (x k - x (k + 1)) := by
      linarith
    exact le_of_mul_le_mul_left h4 hks
  have htel : ∀ n : ℕ, N ≤ n → ∀ d : ℕ, M' * (b n - b (n + d)) ≤ x n - x (n + d) := by
    intro n hn d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc]
      linarith [hstep (n + d) (by omega)]
  have hlower : ∀ n : ℕ, N ≤ n → M' * b n ≤ x n := fun n hn ↦ by
    have hlhs : Tendsto (fun d ↦ M' * (b n - b (n + d))) atTop (𝓝 (M' * b n)) := by
      have hbn : Tendsto (fun d ↦ b (n + d)) atTop (𝓝 0) :=
        ((tendsto_add_atTop_iff_nat n).mpr hb_zero).congr fun d ↦ by rw [Nat.add_comm]
      simpa using (tendsto_const_nhds.sub hbn).const_mul M'
    have hrhs : Tendsto (fun d ↦ x n - x (n + d)) atTop (𝓝 (x n)) := by
      have hxn : Tendsto (fun d ↦ x (n + d)) atTop (𝓝 0) :=
        ((tendsto_add_atTop_iff_nat n).mpr hx).congr fun d ↦ by rw [Nat.add_comm]
      simpa using tendsto_const_nhds.sub hxn
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall (htel n hn))
  have hfac : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) ^ (s - 1)) atTop (𝓝 1) := by
    have hbase : Tendsto (fun n : ℕ ↦ (1 + (n : ℝ)⁻¹)⁻¹) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      simpa using h.inv₀ (by norm_num)
    have hrpow := hbase.rpow_const (p := s - 1) (Or.inl (by norm_num))
    rw [Real.one_rpow] at hrpow
    refine hrpow.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    congr 1; field_simp [hn_ne]
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp
    (hfac.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  refine ⟨max N N₃, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hns : 0 < (n : ℝ) ^ (s - 1) := Real.rpow_pos_of_pos hn_pos _
  have hmul : M' * ((n : ℝ) ^ (s - 1) * b n) ≤ (n : ℝ) ^ (s - 1) * x n := by
    calc M' * ((n : ℝ) ^ (s - 1) * b n) = (n : ℝ) ^ (s - 1) * (M' * b n) := by ring
      _ ≤ (n : ℝ) ^ (s - 1) * x n := mul_le_mul_of_nonneg_left (hlower n (by omega)) hns.le
  have hnb : (n : ℝ) ^ (s - 1) * b n = ((n : ℝ) / ((n : ℝ) + 1)) ^ (s - 1) := by
    dsimp [b]
    rw [Real.div_rpow hn_pos.le hn1_pos.le, show (1 - s) = -(s - 1) by ring,
      Real.rpow_neg hn1_pos.le, div_eq_mul_inv]
  rw [hnb] at hmul
  have hhalf := hN₃ n (by omega)
  have hM'M : M ≤ M' * (1 / 2) := by
    dsimp [M']
    nlinarith [le_max_left (2 * M) 1]
  exact hM'M.trans ((mul_le_mul_of_nonneg_left hhalf.le hM'_pos.le).trans hmul)

/-- Convergence-rate criterion (`-∞` limit case): if `s > 1`, `x n → 0`, and
`n^s * (x n - x (n + 1)) → -∞`, then `n^(s - 1) * x n → -∞`. -/
theorem lemma1_atBot {x : ℕ → ℝ} {s : ℝ} (hs : 1 < s) (hx : Tendsto x atTop (𝓝 0))
    (hdiff : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ s * (x n - x (n + 1))) atTop atBot) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (s - 1) * x n) atTop atBot := by
  have hx' : Tendsto (fun n ↦ -x n) atTop (𝓝 0) := by simpa using hx.neg
  have hdiff' : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ s * (-x n - -x (n + 1))) atTop atTop := by
    have h := tendsto_neg_atBot_atTop.comp hdiff
    refine h.congr fun n ↦ ?_
    simp only [Function.comp_def]; ring
  have hres := lemma1_atTop hs hx' hdiff'
  have hneg := tendsto_neg_atTop_atBot.comp hres
  refine hneg.congr fun n ↦ ?_
  simp only [Function.comp_def]; ring

/-- Convergence-rate criterion for extended real limits `l ∈ [-∞, +∞]`. -/
theorem lemma1_ereal {x : ℕ → ℝ} {s : ℝ} {l : EReal} (hs : 1 < s) (hx : Tendsto x atTop (𝓝 0))
    (hdiff : Tendsto (fun n : ℕ ↦ (((n : ℝ) ^ s * (x n - x (n + 1)) : ℝ) : EReal)) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ ↦ (((n : ℝ) ^ (s - 1) * x n : ℝ) : EReal)) atTop
      (𝓝 (l / ((s - 1 : ℝ) : EReal))) := by
  cases l using EReal.rec with
  | bot =>
    have hs_pos : (0 : EReal) < ((s - 1 : ℝ) : EReal) := by
      exact_mod_cast (by linarith : 0 < s - 1)
    have hdiv : (⊥ : EReal) / ((s - 1 : ℝ) : EReal) = ⊥ :=
      EReal.bot_div_of_pos_ne_top hs_pos (EReal.coe_ne_top _)
    rw [hdiv]
    rw [EReal.tendsto_nhds_bot_iff_real] at hdiff ⊢
    intro r
    have hreal : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ s * (x n - x (n + 1))) atTop atBot := by
      rw [tendsto_atTop_atBot]
      intro M
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hdiff M)
      exact ⟨N, fun n hn ↦ by exact_mod_cast (hN n hn).le⟩
    have hres := lemma1_atBot hs hx hreal
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hres.eventually_lt_atBot r)
    exact eventually_atTop.mpr ⟨N, fun n hn ↦ by exact_mod_cast hN n hn⟩
  | top =>
    have hs_pos : (0 : EReal) < ((s - 1 : ℝ) : EReal) := by
      exact_mod_cast (by linarith : 0 < s - 1)
    have hdiv : (⊤ : EReal) / ((s - 1 : ℝ) : EReal) = ⊤ :=
      EReal.top_div_of_pos_ne_top hs_pos (EReal.coe_ne_top _)
    rw [hdiv]
    rw [EReal.tendsto_nhds_top_iff_real] at hdiff ⊢
    intro r
    have hreal : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ s * (x n - x (n + 1))) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro M
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hdiff M)
      exact ⟨N, fun n hn ↦ by exact_mod_cast (hN n hn).le⟩
    have hres := lemma1_atTop hs hx hreal
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hres.eventually_gt_atTop r)
    exact eventually_atTop.mpr ⟨N, fun n hn ↦ by exact_mod_cast hN n hn⟩
  | coe r =>
    have hreal : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ s * (x n - x (n + 1))) atTop (𝓝 r) :=
      EReal.tendsto_coe.mp hdiff
    have hres := lemma1_finite hs hx hreal
    simpa only [← EReal.coe_div] using EReal.tendsto_coe.mpr hres

/-! ### Lemma 2: Brouncker's Continued Fraction and Alternating Approximants -/

/-- Exact gamma ratio `q(n) = (Γ(n + 1/2) / Γ(n + 1))²`. -/
noncomputable def q (n : ℕ) : ℝ :=
  (Real.Gamma ((n : ℝ) + 1 / 2) / Real.Gamma ((n : ℝ) + 1)) ^ 2

theorem q_def (n : ℕ) :
    q n = (Real.Gamma ((n : ℝ) + 1 / 2) / Real.Gamma ((n : ℝ) + 1)) ^ 2 := (rfl)

theorem q_zero : q 0 = Real.pi := by
  have hhalf : Real.Gamma (1 / 2 : ℝ) ^ 2 = Real.pi := by
    have h := Real.Gamma_mul_Gamma_one_sub (1 / 2 : ℝ)
    norm_num at h
    rw [mul_one_div, Real.sin_pi_div_two, div_one, ← sq] at h
    exact h
  simpa [q_def, Real.Gamma_one] using hhalf

theorem q_succ (n : ℕ) :
    q (n + 1) = (((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) ^ 2) * q n := by
  have hn1 : ((n : ℝ) + 1 / 2) ≠ 0 := by positivity
  have hn2 : ((n : ℝ) + 1) ≠ 0 := by positivity
  simp only [q_def, Nat.cast_add, Nat.cast_one]
  rw [show (n : ℝ) + 1 + 1 / 2 = ((n : ℝ) + 1 / 2) + 1 by ring,
    Real.Gamma_add_one hn1, Real.Gamma_add_one hn2]
  have h1 : Real.Gamma ((n : ℝ) + 1 / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h2 : Real.Gamma ((n : ℝ) + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hn2, h1, h2]

/-- Identity `q(n) = π * (centralBinomHalf n)² = π * ((2n)! / (4ⁿ (n!)²))²`. -/
theorem q_eq_pi_mul_centralBinomHalf_sq (n : ℕ) :
    q n = Real.pi * Real.centralBinomHalf n ^ 2 := by
  induction n with
  | zero => simp [q_zero]
  | succ n ih =>
    rw [q_succ, ih, Real.centralBinomHalf_succ]
    ring

theorem q_pos (n : ℕ) : 0 < q n := by
  rw [q_eq_pi_mul_centralBinomHalf_sq]
  exact mul_pos Real.pi_pos (sq_pos_of_pos (Real.centralBinomHalf_pos n))

/-- Brouncker's generalized continued fraction `x + K_{j=1}^∞ (2j - 1)² / (2x)`. -/
@[expose] noncomputable def brounckerGCF (x : ℝ) : GenContFract ℝ :=
  ⟨x, ⟨fun j : ℕ ↦ some ⟨((2 * j + 1 : ℕ) : ℝ) ^ 2, 2 * x⟩, fun h ↦ by simp at h⟩⟩

theorem brounckerGCF_def (x : ℝ) :
    brounckerGCF x =
      ⟨x, ⟨fun j : ℕ ↦ some ⟨((2 * j + 1 : ℕ) : ℝ) ^ 2, 2 * x⟩, fun h ↦ by simp at h⟩⟩ := (rfl)

@[simp]
theorem brounckerGCF_h (x : ℝ) : (brounckerGCF x).h = x := (rfl)

@[simp]
theorem brounckerGCF_s_get? (x : ℝ) (j : ℕ) :
    (brounckerGCF x).s.get? j = some ⟨((2 * j + 1 : ℕ) : ℝ) ^ 2, 2 * x⟩ := (rfl)

@[simp]
theorem brounckerGCF_not_terminatedAt (x : ℝ) (j : ℕ) :
    ¬ (brounckerGCF x).TerminatedAt j := by
  simp [GenContFract.TerminatedAt, Stream'.Seq.TerminatedAt]

/-- Finite `k`-th Brouncker continued fraction approximant `q_k(n)` (`k ≥ 1`). -/
@[expose] noncomputable def qApprox (k n : ℕ) : ℝ :=
  4 / (brounckerGCF (4 * (n : ℝ) + 1)).convs (k - 1)

theorem qApprox_def (k n : ℕ) :
    qApprox k n = 4 / (brounckerGCF (4 * (n : ℝ) + 1)).convs (k - 1) := (rfl)

/-- Explicit finite continued fraction tail `brounckerDen j m x` of length `m`
starting at index `j`. -/
noncomputable def brounckerDen : ℕ → ℕ → ℝ → ℝ
  | _, 0, _ => 0
  | j, m + 1, x => ((2 * j + 1 : ℕ) : ℝ) ^ 2 / (2 * x + brounckerDen (j + 1) m x)

@[simp]
theorem brounckerDen_zero (j : ℕ) (x : ℝ) : brounckerDen j 0 x = 0 := (rfl)

@[simp]
theorem brounckerDen_succ (j m : ℕ) (x : ℝ) :
    brounckerDen j (m + 1) x = ((2 * j + 1 : ℕ) : ℝ) ^ 2 / (2 * x + brounckerDen (j + 1) m x) :=
  (rfl)

private lemma convs'Aux_drop_brouncker (x : ℝ) (m j : ℕ) :
    GenContFract.convs'Aux ((brounckerGCF x).s.drop j) m = brounckerDen j m x := by
  induction m generalizing j with
  | zero => simp [GenContFract.zeroth_conv'Aux_eq_zero, brounckerDen_zero]
  | succ m ih =>
    have hhead : ((brounckerGCF x).s.drop j).head =
        some ⟨((2 * j + 1 : ℕ) : ℝ) ^ 2, 2 * x⟩ := by
      rw [Stream'.Seq.head_dropn, brounckerGCF_s_get?]
    rw [GenContFract.convs'Aux_succ_some hhead, brounckerDen_succ]
    have htail : ((brounckerGCF x).s.drop j).tail = (brounckerGCF x).s.drop (j + 1) := by
      ext1 k
      simp [Stream'.Seq.drop_get?]
      ring
    rw [htail, ih (j + 1)]

theorem brounckerGCF_convs_eq_add_brounckerDen {x : ℝ} (hx : 0 < x) (m : ℕ) :
    (brounckerGCF x).convs m = x + brounckerDen 0 m x := by
  rw [GenContFract.convs_eq_convs' (fun {gp k} _ hk ↦ by
    rw [brounckerGCF_s_get?] at hk
    cases hk
    exact ⟨by positivity, by positivity⟩)]
  simpa [GenContFract.convs', brounckerGCF_h, Stream'.Seq.drop_zero] using
    congrArg (x + ·) (convs'Aux_drop_brouncker x m 0)

theorem qApprox_eq_four_div_add_brounckerDen (k n : ℕ) :
    qApprox k n = 4 / (1 + 4 * (n : ℝ) + brounckerDen 0 (k - 1) (4 * (n : ℝ) + 1)) := by
  rw [qApprox_def, brounckerGCF_convs_eq_add_brounckerDen (by positivity)]
  ring_nf

theorem qApprox_one (n : ℕ) : qApprox 1 n = 4 / (1 + 4 * (n : ℝ)) := by
  simp [qApprox_eq_four_div_add_brounckerDen]

private noncomputable def bNum : ℕ → ℝ → ℝ
  | 0, x => x
  | 1, x => 2 * x ^ 2 + 1
  | k + 2, x => 2 * x * bNum (k + 1) x + ((2 * k + 3 : ℕ) : ℝ) ^ 2 * bNum k x

private noncomputable def bDen : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => 2 * x
  | k + 2, x => 2 * x * bDen (k + 1) x + ((2 * k + 3 : ℕ) : ℝ) ^ 2 * bDen k x

private noncomputable def bSignSq : ℕ → ℝ
  | 0 => -1
  | k + 1 => -(((2 * k + 3 : ℕ) : ℝ) ^ 2) * bSignSq k

private lemma bNum_eq_nums (x : ℝ) (k : ℕ) : (brounckerGCF x).nums k = bNum k x := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp [GenContFract.zeroth_num_eq_h, bNum]
    · rw [GenContFract.first_num_eq (brounckerGCF_s_get? x 0)]
      simp [bNum]; ring
    · have hs : (brounckerGCF x).s.get? (k + 1) =
          some ⟨((2 * (k + 1) + 1 : ℕ) : ℝ) ^ 2, 2 * x⟩ := brounckerGCF_s_get? x (k + 1)
      have hrec := GenContFract.nums_recurrence hs rfl rfl
      rw [hrec, ih k (by omega), ih (k + 1) (by omega)]
      simp only [bNum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      ring

private lemma bDen_eq_dens (x : ℝ) (k : ℕ) : (brounckerGCF x).dens k = bDen k x := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp [GenContFract.zeroth_den_eq_one, bDen]
    · rw [GenContFract.first_den_eq (brounckerGCF_s_get? x 0)]
      simp [bDen]
    · have hs : (brounckerGCF x).s.get? (k + 1) =
          some ⟨((2 * (k + 1) + 1 : ℕ) : ℝ) ^ 2, 2 * x⟩ := brounckerGCF_s_get? x (k + 1)
      have hrec := GenContFract.dens_recurrence hs rfl rfl
      rw [hrec, ih k (by omega), ih (k + 1) (by omega)]
      simp only [bDen, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      ring

private lemma bDen_pos {x : ℝ} (hx : 0 < x) (k : ℕ) : 0 < bDen k x := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp [bDen]
    · simpa [bDen] using mul_pos two_pos hx
    · have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      simp only [bDen]
      positivity

private lemma bSignSq_even_neg (m : ℕ) : bSignSq (2 * m) < 0 := by
  induction m with
  | zero => simp [bSignSq]
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, bSignSq, bSignSq]
    have hpos : (0 : ℝ) < (((2 * (2 * m) + 3 : ℕ) : ℝ) ^ 2) *
        (((2 * (2 * m + 1) + 3 : ℕ) : ℝ) ^ 2) := by positivity
    nlinarith

private lemma bSignSq_odd_pos (m : ℕ) : 0 < bSignSq (2 * m + 1) := by
  rw [bSignSq]
  have hneg := bSignSq_even_neg m
  have hpos : (0 : ℝ) < ((2 * (2 * m) + 3 : ℕ) : ℝ) ^ 2 := by positivity
  nlinarith

private lemma brouncker_cross_invariant (x : ℝ) (k : ℕ) :
    (bNum k x * bNum k (x + 2) - (x + 1) ^ 2 * bDen k x * bDen k (x + 2) = bSignSq k) ∧
    (bNum (k + 1) x * bNum (k + 1) (x + 2) -
      (x + 1) ^ 2 * bDen (k + 1) x * bDen (k + 1) (x + 2) = bSignSq (k + 1)) ∧
    (bNum (k + 1) x * bNum k (x + 2) -
      (x + 1) ^ 2 * bDen (k + 1) x * bDen k (x + 2) = bSignSq k * (x - 2 * k - 2)) ∧
    (bNum k x * bNum (k + 1) (x + 2) -
      (x + 1) ^ 2 * bDen k x * bDen (k + 1) (x + 2) = bSignSq k * (x + 2 * k + 4)) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [bNum, bDen, bSignSq] <;> ring
  | succ k ih =>
    rcases ih with ⟨hPk, hPk1, hQk, hRk⟩
    refine ⟨hPk1, ?_, ?_, ?_⟩
    · simp only [bNum, bDen]
      have hPk2_id : bSignSq (k + 2) = -(((2 * k + 5 : ℕ) : ℝ) ^ 2) *
          (-(((2 * k + 3 : ℕ) : ℝ) ^ 2) * bSignSq k) := by
        rw [bSignSq, bSignSq, show 2 * (k + 1) + 3 = 2 * k + 5 by ring]
      rw [hPk2_id]
      have hid : -((2 * (k : ℝ) + 5) ^ 2) * (-((2 * (k : ℝ) + 3) ^ 2) * bSignSq k) =
          4 * x * (x + 2) * (-((2 * (k : ℝ) + 3) ^ 2) * bSignSq k) +
            2 * x * ((2 * (k : ℝ) + 3) ^ 2) * (bSignSq k * (x - 2 * k - 2)) +
            2 * (x + 2) * ((2 * (k : ℝ) + 3) ^ 2) * (bSignSq k * (x + 2 * k + 4)) +
            ((2 * (k : ℝ) + 3) ^ 4) * bSignSq k := by ring
      have hPk' : bNum k x * bNum k (x + 2) -
          (x + 1) ^ 2 * bDen k x * bDen k (x + 2) = bSignSq k := hPk
      have hPk1' : bNum (k + 1) x * bNum (k + 1) (x + 2) -
          (x + 1) ^ 2 * bDen (k + 1) x * bDen (k + 1) (x + 2) =
          -((2 * (k : ℝ) + 3) ^ 2) * bSignSq k := by
        rw [bSignSq] at hPk1
        push_cast at hPk1
        exact hPk1
      have hQk' : bNum (k + 1) x * bNum k (x + 2) -
          (x + 1) ^ 2 * bDen (k + 1) x * bDen k (x + 2) =
          bSignSq k * (x - 2 * k - 2) := hQk
      have hRk' : bNum k x * bNum (k + 1) (x + 2) -
          (x + 1) ^ 2 * bDen k x * bDen (k + 1) (x + 2) =
          bSignSq k * (x + 2 * k + 4) := hRk
      push_cast
      linear_combination (4 * x * (x + 2)) * hPk1' +
        (2 * x * (2 * (k : ℝ) + 3) ^ 2) * hQk' +
        (2 * (x + 2) * (2 * (k : ℝ) + 3) ^ 2) * hRk' +
        ((2 * (k : ℝ) + 3) ^ 4) * hPk' - hid
    · simp only [bNum, bDen]
      rw [bSignSq] at hPk1 ⊢
      push_cast at hPk1 ⊢
      linear_combination (2 * x) * hPk1 + ((2 * (k : ℝ) + 3) ^ 2) * hRk
    · simp only [bNum, bDen]
      rw [bSignSq] at hPk1 ⊢
      push_cast at hPk1 ⊢
      linear_combination (2 * (x + 2)) * hPk1 + ((2 * (k : ℝ) + 3) ^ 2) * hQk

private lemma brouncker_convs_prod_even_lt {x : ℝ} (hx : 0 < x) (m : ℕ) :
    (brounckerGCF x).convs (2 * m) * (brounckerGCF (x + 2)).convs (2 * m) < (x + 1) ^ 2 := by
  rw [GenContFract.conv_eq_num_div_den, GenContFract.conv_eq_num_div_den,
    bNum_eq_nums, bDen_eq_dens, bNum_eq_nums, bDen_eq_dens]
  have hb1 : 0 < bDen (2 * m) x := bDen_pos hx (2 * m)
  have hb2 : 0 < bDen (2 * m) (x + 2) := bDen_pos (by linarith) (2 * m)
  have hcross := (brouncker_cross_invariant x (2 * m)).1
  have hneg := bSignSq_even_neg m
  rw [div_mul_div_comm, div_lt_iff₀ (mul_pos hb1 hb2)]
  nlinarith

private lemma brouncker_convs_prod_odd_gt {x : ℝ} (hx : 0 < x) (m : ℕ) :
    (x + 1) ^ 2 <
      (brounckerGCF x).convs (2 * m + 1) * (brounckerGCF (x + 2)).convs (2 * m + 1) := by
  rw [GenContFract.conv_eq_num_div_den, GenContFract.conv_eq_num_div_den,
    bNum_eq_nums, bDen_eq_dens, bNum_eq_nums, bDen_eq_dens]
  have hb1 : 0 < bDen (2 * m + 1) x := bDen_pos hx (2 * m + 1)
  have hb2 : 0 < bDen (2 * m + 1) (x + 2) := bDen_pos (by linarith) (2 * m + 1)
  have hcross := (brouncker_cross_invariant x (2 * m + 1)).1
  have hpos := bSignSq_odd_pos m
  rw [div_mul_div_comm, lt_div_iff₀ (mul_pos hb1 hb2)]
  nlinarith

private noncomputable def brounckerSimpDen (x : ℝ) (j : ℕ) : ℝ :=
  (brounckerGCF x).simpScale j * (2 * x)

private lemma brounckerGCF_toSimp_partNums_one (x : ℝ) :
    ∀ n a, (brounckerGCF x).partNums.get? n = some a → a ≠ 0 := by
  intro n a ha
  rw [GenContFract.partNum_eq_s_a (brounckerGCF_s_get? x n)] at ha
  cases ha
  positivity

private lemma brounckerSimpScale_pos (x : ℝ) (j : ℕ) :
    0 < (brounckerGCF x).simpScale j := by
  induction j with
  | zero =>
    rw [GenContFract.simpScale_zero, GenContFract.partNum_eq_s_a (brounckerGCF_s_get? x 0)]
    norm_num
  | succ j ih =>
    rw [GenContFract.simpScale_succ, GenContFract.partNum_eq_s_a (brounckerGCF_s_get? x (j + 1))]
    dsimp only [Option.getD_some]
    exact inv_pos.mpr (mul_pos ih (by positivity))

private lemma brouncker_toSimp_partDen {x : ℝ} (j : ℕ) :
    ((brounckerGCF x).toSimp).partDens.get? j = some (brounckerSimpDen x j) := by
  rw [GenContFract.toSimp_def]
  cases j with
  | zero =>
    rw [GenContFract.partDen_equivTransform_zero,
      GenContFract.partDen_eq_s_b (brounckerGCF_s_get? x 0)]
    rfl
  | succ j =>
    rw [GenContFract.partDen_equivTransform_succ,
      GenContFract.partDen_eq_s_b (brounckerGCF_s_get? x (j + 1))]
    rfl

private noncomputable def brounckerCF {x : ℝ} (hx : 0 < x) : ContFract ℝ :=
  ⟨⟨(brounckerGCF x).toSimp,
    GenContFract.isSimpContFract_toSimp (brounckerGCF_toSimp_partNums_one x)⟩,
    fun j b hb ↦ by
      rw [brouncker_toSimp_partDen j] at hb
      cases hb
      exact mul_pos (brounckerSimpScale_pos x j) (mul_pos two_pos hx)⟩

private lemma brounckerCF_convs_eq {x : ℝ} (hx : 0 < x) (k : ℕ) :
    ((brounckerCF hx : GenContFract ℝ)).convs k = (brounckerGCF x).convs k := by
  change (brounckerGCF x).toSimp.convs k = (brounckerGCF x).convs k
  rw [GenContFract.convs_toSimp (brounckerGCF_toSimp_partNums_one x)]

private lemma brounckerCF_not_summable_partDens {x : ℝ} (hx : 0 < x) :
    ¬ Summable (brounckerSimpDen x) := by
  have hprod : ∀ m : ℕ, brounckerSimpDen x (2 * m) * brounckerSimpDen x (2 * m + 1) =
      (2 * x) ^ 2 / (((2 * (2 * m + 1) + 1 : ℕ) : ℝ) ^ 2) := fun m ↦ by
    dsimp [brounckerSimpDen]
    rw [GenContFract.simpScale_succ,
      GenContFract.partNum_eq_s_a (brounckerGCF_s_get? x (2 * m + 1))]
    dsimp only [Option.getD_some]
    have hs_pos : (brounckerGCF x).simpScale (2 * m) ≠ 0 := (brounckerSimpScale_pos x _).ne'
    have hden_ne : (((2 * (2 * m + 1) + 1 : ℕ) : ℝ) ^ 2) ≠ 0 := by positivity
    field_simp [hs_pos, hden_ne]
  have hsum_pair : ∀ m : ℕ, 4 * x / (4 * (m : ℝ) + 3) ≤
      brounckerSimpDen x (2 * m) + brounckerSimpDen x (2 * m + 1) := fun m ↦ by
    have h0 : 0 < brounckerSimpDen x (2 * m) :=
      mul_pos (brounckerSimpScale_pos x (2 * m)) (mul_pos two_pos hx)
    have h1 : 0 < brounckerSimpDen x (2 * m + 1) :=
      mul_pos (brounckerSimpScale_pos x (2 * m + 1)) (mul_pos two_pos hx)
    have hsq : 0 ≤ (brounckerSimpDen x (2 * m) - brounckerSimpDen x (2 * m + 1)) ^ 2 :=
      sq_nonneg _
    have ham : 4 * (brounckerSimpDen x (2 * m) * brounckerSimpDen x (2 * m + 1)) ≤
        (brounckerSimpDen x (2 * m) + brounckerSimpDen x (2 * m + 1)) ^ 2 := by nlinarith
    rw [hprod m] at ham
    have hcast : ((2 * (2 * m + 1) + 1 : ℕ) : ℝ) = 4 * (m : ℝ) + 3 := by push_cast; ring
    rw [hcast] at ham
    have hgoal_sq : (4 * x / (4 * (m : ℝ) + 3)) ^ 2 ≤
        (brounckerSimpDen x (2 * m) + brounckerSimpDen x (2 * m + 1)) ^ 2 := by
      have hring : (4 * x / (4 * (m : ℝ) + 3)) ^ 2 =
          4 * ((2 * x) ^ 2 / (4 * (m : ℝ) + 3) ^ 2) := by
        field_simp; ring
      linarith
    nlinarith [div_nonneg (mul_nonneg (by positivity) hx.le) (by positivity : (0 : ℝ) ≤ 4 * m + 3)]
  intro hsum
  have hsum_even : Summable (fun m : ℕ ↦ brounckerSimpDen x (2 * m)) :=
    hsum.comp_injective (fun a b h ↦ by omega)
  have hsum_odd : Summable (fun m : ℕ ↦ brounckerSimpDen x (2 * m + 1)) :=
    hsum.comp_injective (fun a b h ↦ by omega)
  have hsum_add : Summable (fun m : ℕ ↦
      brounckerSimpDen x (2 * m) + brounckerSimpDen x (2 * m + 1)) := hsum_even.add hsum_odd
  have hcomp : Summable (fun m : ℕ ↦ 4 * x / (4 * (m : ℝ) + 3)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hsum_pair hsum_add
  have hinv_le : ∀ m : ℕ, (x / 2) * ((m : ℝ) + 1)⁻¹ ≤ 4 * x / (4 * (m : ℝ) + 3) := fun m ↦ by
    rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hx]
  have hharm : Summable (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) := by
    have hmul : Summable (fun m : ℕ ↦ (x / 2) * ((m : ℝ) + 1)⁻¹) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) hinv_le hcomp
    have hdiv := hmul.mul_left (x / 2)⁻¹
    refine hdiv.congr fun m ↦ ?_
    have hx2 : x / 2 ≠ 0 := (half_pos hx).ne'
    field_simp [hx2]
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp <|
    hharm.congr fun m ↦ by push_cast; simp)

private lemma brouncker_exists_limit {x : ℝ} (hx : 0 < x) :
    ∃ L : ℝ, Tendsto (brounckerGCF x).convs atTop (𝓝 L) := by
  have hex := (ContFract.exists_tendsto_convs_iff_not_summable
    (c := brounckerCF hx) (b := brounckerSimpDen x)
    (fun n ↦ brouncker_toSimp_partDen n)).mpr (brounckerCF_not_summable_partDens hx)
  rcases hex with ⟨L, hL⟩
  exact ⟨L, hL.congr (brounckerCF_convs_eq hx)⟩

private noncomputable def brounckerLimit (x : ℝ) : ℝ :=
  if hx : 0 < x then (brounckerCF hx).evenLimit else 0

private lemma tendsto_brouncker_convs {x : ℝ} (hx : 0 < x) :
    Tendsto (brounckerGCF x).convs atTop (𝓝 (brounckerLimit x)) := by
  have hconv := (ContFract.exists_tendsto_convs_iff_evenLimit_eq_oddLimit (brounckerCF hx)).mp
    (by
      obtain ⟨L, hL⟩ := brouncker_exists_limit hx
      exact ⟨L, hL.congr (fun k ↦ (brounckerCF_convs_eq hx k).symm)⟩)
  have ht := (ContFract.tendsto_convs_evenLimit_iff (brounckerCF hx)).mpr hconv
  have hlim : brounckerLimit x = (brounckerCF hx).evenLimit := by
    simp only [brounckerLimit, hx, ↓reduceDIte]
  rw [hlim]
  exact ht.congr (brounckerCF_convs_eq hx)

private lemma brouncker_det_succ (x : ℝ) (k : ℕ) :
    bNum (k + 1) x * bDen k x - bNum k x * bDen (k + 1) x =
      (-1 : ℝ) ^ k * ∏ i ∈ Finset.range (k + 1), ((2 * i + 1 : ℕ) : ℝ) ^ 2 := by
  induction k with
  | zero => simp [bNum, bDen]; ring
  | succ k ih =>
    rw [Finset.prod_range_succ, pow_succ]
    simp only [bNum, bDen]
    have hstep : (2 * x * bNum (k + 1) x + ((2 * k + 3 : ℕ) : ℝ) ^ 2 * bNum k x) * bDen (k + 1) x -
        bNum (k + 1) x * (2 * x * bDen (k + 1) x + ((2 * k + 3 : ℕ) : ℝ) ^ 2 * bDen k x) =
        -((2 * k + 3 : ℕ) : ℝ) ^ 2 * (bNum (k + 1) x * bDen k x - bNum k x * bDen (k + 1) x) := by
      ring
    rw [hstep, ih, show 2 * (k + 1) + 1 = 2 * k + 3 by ring]
    ring

private lemma brouncker_convs_add_two_sub (x : ℝ) (hx : 0 < x) (k : ℕ) :
    (brounckerGCF x).convs (k + 2) - (brounckerGCF x).convs k =
      2 * x * (-1 : ℝ) ^ k * (∏ i ∈ Finset.range (k + 1), ((2 * i + 1 : ℕ) : ℝ) ^ 2) /
        (bDen k x * bDen (k + 2) x) := by
  rw [GenContFract.conv_eq_num_div_den, GenContFract.conv_eq_num_div_den,
    bNum_eq_nums, bDen_eq_dens, bNum_eq_nums, bDen_eq_dens]
  have hd0 := (bDen_pos hx k).ne'
  have hd2 := (bDen_pos hx (k + 2)).ne'
  rw [div_sub_div _ _ hd2 hd0]
  have hnum : bNum (k + 2) x * bDen k x - bDen (k + 2) x * bNum k x =
      2 * x * (bNum (k + 1) x * bDen k x - bNum k x * bDen (k + 1) x) := by
    simp only [bNum, bDen]; ring
  rw [hnum, brouncker_det_succ]
  field_simp [hd0, hd2]

private lemma brouncker_convs_even_strictMono {x : ℝ} (hx : 0 < x) :
    StrictMono (fun m : ℕ ↦ (brounckerGCF x).convs (2 * m)) := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  rw [show 2 * (m + 1) = 2 * m + 2 by ring, ← sub_pos, brouncker_convs_add_two_sub x hx (2 * m)]
  rw [pow_mul, neg_one_sq, one_pow, mul_one]
  have hprod : 0 < ∏ i ∈ Finset.range (2 * m + 1), ((2 * i + 1 : ℕ) : ℝ) ^ 2 :=
    Finset.prod_pos fun _ _ ↦ by positivity
  have hd0 := bDen_pos hx (2 * m)
  have hd2 := bDen_pos hx (2 * m + 2)
  positivity

private lemma brouncker_convs_odd_strictAnti {x : ℝ} (hx : 0 < x) :
    StrictAnti (fun m : ℕ ↦ (brounckerGCF x).convs (2 * m + 1)) := by
  refine strictAnti_nat_of_succ_lt fun m ↦ ?_
  rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring]
  have hneg :
      (brounckerGCF x).convs ((2 * m + 1) + 2) - (brounckerGCF x).convs (2 * m + 1) < 0 := by
    rw [brouncker_convs_add_two_sub x hx (2 * m + 1), pow_succ, pow_mul, neg_one_sq, one_pow,
      one_mul]
    have hprod : 0 < ∏ i ∈ Finset.range (2 * m + 1 + 1), ((2 * i + 1 : ℕ) : ℝ) ^ 2 :=
      Finset.prod_pos fun _ _ ↦ by positivity
    have hd1 := bDen_pos hx (2 * m + 1)
    have hd3 := bDen_pos hx (2 * m + 1 + 2)
    have hpos : 0 < 2 * x * (∏ i ∈ Finset.range (2 * m + 1 + 1), ((2 * i + 1 : ℕ) : ℝ) ^ 2) /
        (bDen (2 * m + 1) x * bDen (2 * m + 1 + 2) x) := by positivity
    have hneg_eq :
        2 * x * (-1 : ℝ) * (∏ i ∈ Finset.range (2 * m + 1 + 1), ((2 * i + 1 : ℕ) : ℝ) ^ 2) /
          (bDen (2 * m + 1) x * bDen (2 * m + 1 + 2) x) =
        -(2 * x * (∏ i ∈ Finset.range (2 * m + 1 + 1), ((2 * i + 1 : ℕ) : ℝ) ^ 2) /
          (bDen (2 * m + 1) x * bDen (2 * m + 1 + 2) x)) := by ring
    rw [hneg_eq]
    linarith
  linarith

private lemma brouncker_convs_even_lt_limit {x : ℝ} (hx : 0 < x) (m : ℕ) :
    (brounckerGCF x).convs (2 * m) < brounckerLimit x := by
  have heven : Tendsto (fun k : ℕ ↦ (brounckerGCF x).convs (2 * k)) atTop
      (𝓝 (brounckerLimit x)) :=
    (tendsto_brouncker_convs hx).comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩)
  have h1 : (brounckerGCF x).convs (2 * m) < (brounckerGCF x).convs (2 * (m + 1)) :=
    brouncker_convs_even_strictMono hx (Nat.lt_succ_self m)
  have h2 : (brounckerGCF x).convs (2 * (m + 1)) ≤ brounckerLimit x :=
    ge_of_tendsto heven ((eventually_ge_atTop (m + 1)).mono fun _ hk ↦
      (brouncker_convs_even_strictMono hx).monotone hk)
  exact h1.trans_le h2

private lemma brouncker_limit_lt_convs_odd {x : ℝ} (hx : 0 < x) (m : ℕ) :
    brounckerLimit x < (brounckerGCF x).convs (2 * m + 1) := by
  have hodd : Tendsto (fun k : ℕ ↦ (brounckerGCF x).convs (2 * k + 1)) atTop
      (𝓝 (brounckerLimit x)) :=
    (tendsto_brouncker_convs hx).comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩)
  have h1 : (brounckerGCF x).convs (2 * (m + 1) + 1) < (brounckerGCF x).convs (2 * m + 1) :=
    brouncker_convs_odd_strictAnti hx (Nat.lt_succ_self m)
  have h2 : brounckerLimit x ≤ (brounckerGCF x).convs (2 * (m + 1) + 1) :=
    le_of_tendsto hodd ((eventually_ge_atTop (m + 1)).mono fun _ hk ↦
      (brouncker_convs_odd_strictAnti hx).antitone hk)
  exact h2.trans_lt h1

private lemma brouncker_convs_pos {x : ℝ} (hx : 0 < x) (k : ℕ) :
    0 < (brounckerGCF x).convs k := by
  rw [GenContFract.conv_eq_num_div_den, bNum_eq_nums, bDen_eq_dens]
  have hnum : 0 < bNum k x := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | k
      · simpa [bNum] using hx
      · simp only [bNum]; positivity
      · have h1 := ih (k + 1) (by omega)
        have h0 := ih k (by omega)
        simp only [bNum]; positivity
  exact div_pos hnum (bDen_pos hx k)

private lemma brounckerLimit_mul_add_two {x : ℝ} (hx : 0 < x) :
    brounckerLimit x * brounckerLimit (x + 2) = (x + 1) ^ 2 := by
  have ht1 := tendsto_brouncker_convs hx
  have ht2 := tendsto_brouncker_convs (by linarith : 0 < x + 2)
  have heven : Tendsto (fun m : ℕ ↦ (brounckerGCF x).convs (2 * m) *
      (brounckerGCF (x + 2)).convs (2 * m)) atTop
      (𝓝 (brounckerLimit x * brounckerLimit (x + 2))) :=
    (ht1.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩)).mul
      (ht2.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩))
  have hodd : Tendsto (fun m : ℕ ↦ (brounckerGCF x).convs (2 * m + 1) *
      (brounckerGCF (x + 2)).convs (2 * m + 1)) atTop
      (𝓝 (brounckerLimit x * brounckerLimit (x + 2))) :=
    (ht1.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩)).mul
      (ht2.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩))
  have hle : brounckerLimit x * brounckerLimit (x + 2) ≤ (x + 1) ^ 2 :=
    le_of_tendsto heven (Eventually.of_forall fun m ↦ (brouncker_convs_prod_even_lt hx m).le)
  have hge : (x + 1) ^ 2 ≤ brounckerLimit x * brounckerLimit (x + 2) :=
    ge_of_tendsto hodd (Eventually.of_forall fun m ↦ (brouncker_convs_prod_odd_gt hx m).le)
  linarith

private lemma brounckerLimit_bounds {x : ℝ} (hx : 0 < x) :
    x < brounckerLimit x ∧ brounckerLimit x < x + 1 / (2 * x) := by
  have hlo : (brounckerGCF x).convs 0 < brounckerLimit x :=
    brouncker_convs_even_lt_limit hx 0
  have hhi : brounckerLimit x < (brounckerGCF x).convs 1 :=
    brouncker_limit_lt_convs_odd hx 0
  rw [GenContFract.zeroth_conv_eq_h, brounckerGCF_h] at hlo
  rw [GenContFract.conv_eq_num_div_den, GenContFract.first_num_eq (brounckerGCF_s_get? x 0),
    GenContFract.first_den_eq (brounckerGCF_s_get? x 0), brounckerGCF_h] at hhi
  refine ⟨hlo, hhi.trans_eq ?_⟩
  simp; field_simp [hx.ne']

private noncomputable def brounckerGammaRatio (x : ℝ) : ℝ :=
  4 * (Real.Gamma ((x + 3) / 4) / Real.Gamma ((x + 1) / 4)) ^ 2

private lemma brounckerGammaRatio_pos {x : ℝ} (hx : 0 < x) : 0 < brounckerGammaRatio x := by
  have h1 : 0 < Real.Gamma ((x + 3) / 4) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.Gamma ((x + 1) / 4) := Real.Gamma_pos_of_pos (by linarith)
  dsimp [brounckerGammaRatio]
  positivity

private lemma brounckerGammaRatio_mul_add_two {x : ℝ} (hx : 0 < x) :
    brounckerGammaRatio x * brounckerGammaRatio (x + 2) = (x + 1) ^ 2 := by
  dsimp [brounckerGammaRatio]
  have h5 : (x + 2 + 3) / 4 = (x + 1) / 4 + 1 := by ring
  have h3 : (x + 2 + 1) / 4 = (x + 3) / 4 := by ring
  have hne0 : (x + 1) / 4 ≠ 0 := by linarith
  have h1 : Real.Gamma ((x + 3) / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h2 : Real.Gamma ((x + 1) / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [h5, h3, Real.Gamma_add_one hne0]
  field_simp [h1, h2]

private lemma brounckerGammaRatio_le {x : ℝ} (hx : 0 < x) :
    brounckerGammaRatio x ≤ x + 1 := by
  have hmid := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
    (s := (x + 1) / 4) (t := (x + 1) / 4 + 1) (a := 1 / 2) (b := 1 / 2)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  have harg : (1 / 2 : ℝ) * ((x + 1) / 4) + (1 / 2 : ℝ) * ((x + 1) / 4 + 1) = (x + 3) / 4 := by
    ring
  rw [harg, Real.Gamma_add_one (by linarith)] at hmid
  have hg1 : 0 < Real.Gamma ((x + 1) / 4) := Real.Gamma_pos_of_pos (by linarith)
  have hsq : Real.Gamma ((x + 3) / 4) ^ 2 ≤ ((x + 1) / 4) * Real.Gamma ((x + 1) / 4) ^ 2 := by
    have hrhs : (Real.Gamma ((x + 1) / 4) ^ (1 / 2 : ℝ) *
        (((x + 1) / 4 * Real.Gamma ((x + 1) / 4)) ^ (1 / 2 : ℝ))) ^ 2 =
        ((x + 1) / 4) * Real.Gamma ((x + 1) / 4) ^ 2 := by
      rw [mul_pow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hg1.le,
        Real.sq_sqrt (by positivity)]
      ring
    nlinarith [Real.Gamma_pos_of_pos (by linarith : 0 < (x + 3) / 4)]
  dsimp [brounckerGammaRatio]
  rw [div_pow, mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hg1)]
  linarith

private lemma brounckerGammaRatio_eq_brounckerLimit {x : ℝ} (hx : 0 < x) :
    brounckerLimit x = brounckerGammaRatio x := by
  let r : ℝ → ℝ := fun y ↦ brounckerLimit y / brounckerGammaRatio y
  have hr_step : ∀ y : ℝ, 0 < y → r (y + 4) = r y := fun y hy ↦ by
    have hL1 := brounckerLimit_mul_add_two hy
    have hL2 := brounckerLimit_mul_add_two (by linarith : 0 < y + 2)
    have hG1 := brounckerGammaRatio_mul_add_two hy
    have hG2 := brounckerGammaRatio_mul_add_two (by linarith : 0 < y + 2)
    have hLy2 : brounckerLimit (y + 2) ≠ 0 :=
      ((brounckerLimit_bounds (by linarith)).1.trans_le' (by linarith)).ne'
    have hGy : brounckerGammaRatio y ≠ 0 := (brounckerGammaRatio_pos hy).ne'
    have hGy2 : brounckerGammaRatio (y + 2) ≠ 0 := (brounckerGammaRatio_pos (by linarith)).ne'
    have hL_eq : brounckerLimit (y + 4) = ((y + 3) ^ 2 / (y + 1) ^ 2) * brounckerLimit y := by
      have h1 : (y + 2) + 2 = y + 4 := by ring
      have h2 : (y + 2) + 1 = y + 3 := by ring
      rw [h1, h2] at hL2
      apply mul_right_cancel₀ hLy2
      have hy1 : (y + 1) ^ 2 ≠ 0 := by positivity
      calc brounckerLimit (y + 4) * brounckerLimit (y + 2)
          = (y + 3) ^ 2 := by rw [← hL2, mul_comm]
        _ = ((y + 3) ^ 2 / (y + 1) ^ 2) * (brounckerLimit y * brounckerLimit (y + 2)) := by
            rw [hL1]; field_simp [hy1]
        _ = ((y + 3) ^ 2 / (y + 1) ^ 2) * brounckerLimit y * brounckerLimit (y + 2) := by ring
    have hG_eq :
        brounckerGammaRatio (y + 4) = ((y + 3) ^ 2 / (y + 1) ^ 2) * brounckerGammaRatio y := by
      have h1 : (y + 2) + 2 = y + 4 := by ring
      have h2 : (y + 2) + 1 = y + 3 := by ring
      rw [h1, h2] at hG2
      apply mul_right_cancel₀ hGy2
      have hy1 : (y + 1) ^ 2 ≠ 0 := by positivity
      calc brounckerGammaRatio (y + 4) * brounckerGammaRatio (y + 2)
          = (y + 3) ^ 2 := by rw [← hG2, mul_comm]
        _ = ((y + 3) ^ 2 / (y + 1) ^ 2) *
            (brounckerGammaRatio y * brounckerGammaRatio (y + 2)) := by
            rw [hG1]; field_simp [hy1]
        _ = ((y + 3) ^ 2 / (y + 1) ^ 2) * brounckerGammaRatio y *
            brounckerGammaRatio (y + 2) := by ring
    dsimp [r]
    rw [hL_eq, hG_eq]
    have hy3 : (y + 3) ^ 2 ≠ 0 := by positivity
    have hy1 : (y + 1) ^ 2 ≠ 0 := by positivity
    field_simp [hy3, hy1, hGy]
  have hr_shift : ∀ m : ℕ, r (x + 4 * (m : ℝ)) = r x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show x + 4 * ((m + 1 : ℕ) : ℝ) = (x + 4 * (m : ℝ)) + 4 by push_cast; ring,
        hr_step _ (by positivity), ih]
  have h_lin : Tendsto (fun m : ℕ ↦ x + 4 * (m : ℝ)) atTop atTop :=
    tendsto_const_nhds.add_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
  have hL_tend : Tendsto (fun m : ℕ ↦ brounckerLimit (x + 4 * (m : ℝ)) / (x + 4 * (m : ℝ)))
      atTop (𝓝 1) := by
    have hupper : Tendsto (fun m : ℕ ↦ 1 + (2 * (x + 4 * (m : ℝ)) ^ 2)⁻¹) atTop (𝓝 1) := by
      have ht : Tendsto (fun m : ℕ ↦ (2 * (x + 4 * (m : ℝ)) ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h_lin).const_mul_atTop zero_lt_two)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper ?_ ?_
    · intro m
      have hm_pos : 0 < x + 4 * (m : ℝ) := by positivity
      exact (le_div_iff₀ hm_pos).mpr (by linarith [(brounckerLimit_bounds hm_pos).1])
    · intro m
      have hm_pos : 0 < x + 4 * (m : ℝ) := by positivity
      rw [div_le_iff₀ hm_pos]
      have hb := (brounckerLimit_bounds hm_pos).2
      have hring : (1 + (2 * (x + 4 * (m : ℝ)) ^ 2)⁻¹) * (x + 4 * (m : ℝ)) =
          (x + 4 * (m : ℝ)) + 1 / (2 * (x + 4 * (m : ℝ))) := by
        field_simp [hm_pos.ne']
      linarith
  have hG_tend : Tendsto (fun m : ℕ ↦ brounckerGammaRatio (x + 4 * (m : ℝ)) / (x + 4 * (m : ℝ)))
      atTop (𝓝 1) := by
    have hinv : Tendsto (fun m : ℕ ↦ (x + 4 * (m : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp h_lin
    have hlo : Tendsto (fun m : ℕ ↦ (x + 4 * (m : ℝ) + 1) ^ 2 /
        ((x + 4 * (m : ℝ) + 3) * (x + 4 * (m : ℝ)))) atTop (𝓝 1) := by
      have ht : Tendsto (fun m : ℕ ↦ (1 + (x + 4 * (m : ℝ))⁻¹) ^ 2 /
          (1 + 3 * (x + 4 * (m : ℝ))⁻¹)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) + (x + 4 * (m : ℝ))⁻¹) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
        have h2 : Tendsto (fun m : ℕ ↦ (1 : ℝ) + 3 * (x + 4 * (m : ℝ))⁻¹) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul 3)
        have hdiv := (h1.pow 2).div h2 (by norm_num)
        simpa [Pi.div_def] using hdiv
      refine ht.congr fun m ↦ ?_
      have hm_ne : x + 4 * (m : ℝ) ≠ 0 := by positivity
      field_simp [hm_ne]
    have hhi : Tendsto (fun m : ℕ ↦ (x + 4 * (m : ℝ) + 1) / (x + 4 * (m : ℝ))) atTop (𝓝 1) := by
      have ht : Tendsto (fun m : ℕ ↦ 1 + (x + 4 * (m : ℝ))⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
      refine ht.congr fun m ↦ ?_
      have hm_ne : x + 4 * (m : ℝ) ≠ 0 := by positivity
      field_simp [hm_ne]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi ?_ ?_
    · intro m
      have hm_pos : 0 < x + 4 * (m : ℝ) := by positivity
      have hm2_pos : 0 < x + 4 * (m : ℝ) + 2 := by linarith
      have hG_mul := brounckerGammaRatio_mul_add_two hm_pos
      have hG_upper := brounckerGammaRatio_le hm2_pos
      have hge : (x + 4 * (m : ℝ) + 1) ^ 2 / (x + 4 * (m : ℝ) + 3) ≤
          brounckerGammaRatio (x + 4 * (m : ℝ)) := by
        rw [div_le_iff₀ (by linarith)]
        calc (x + 4 * (m : ℝ) + 1) ^ 2
            = brounckerGammaRatio (x + 4 * (m : ℝ)) * brounckerGammaRatio (x + 4 * (m : ℝ) + 2) :=
              hG_mul.symm
          _ ≤ brounckerGammaRatio (x + 4 * (m : ℝ)) * (x + 4 * (m : ℝ) + 3) :=
              mul_le_mul_of_nonneg_left (by linarith [hG_upper]) (brounckerGammaRatio_pos hm_pos).le
      rw [div_le_iff₀ (by linarith)] at hge
      rw [div_le_div_iff₀ (by positivity) hm_pos]
      nlinarith [hm_pos]
    · intro m
      have hm_pos : 0 < x + 4 * (m : ℝ) := by positivity
      exact div_le_div_of_nonneg_right (brounckerGammaRatio_le hm_pos) hm_pos.le
  have hr_tend : Tendsto (fun m : ℕ ↦ r (x + 4 * (m : ℝ))) atTop (𝓝 1) := by
    have hdiv := hL_tend.div hG_tend one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr fun m ↦ ?_
    have hm_ne : x + 4 * (m : ℝ) ≠ 0 := by positivity
    dsimp [r]
    field_simp [hm_ne]
  have hr_const : Tendsto (fun _ : ℕ ↦ r x) atTop (𝓝 1) := by
    simpa [hr_shift] using hr_tend
  have hr1 : r x = 1 := tendsto_nhds_unique tendsto_const_nhds hr_const
  exact (div_eq_one_iff_eq (brounckerGammaRatio_pos hx).ne').mp hr1

/-- Convergence of Brouncker's continued fraction approximants `q_k(n) → q(n)` as `k → ∞`. -/
theorem tendsto_qApprox_atTop (n : ℕ) :
    Tendsto (fun k : ℕ ↦ qApprox k n) atTop (𝓝 (q n)) := by
  have hx : (0 : ℝ) < 4 * (n : ℝ) + 1 := by positivity
  have hlim_val : 4 / brounckerLimit (4 * (n : ℝ) + 1) = q n := by
    rw [brounckerGammaRatio_eq_brounckerLimit hx]
    dsimp [brounckerGammaRatio, q]
    have h1 : (4 * (n : ℝ) + 1 + 3) / 4 = (n : ℝ) + 1 := by ring
    have h2 : (4 * (n : ℝ) + 1 + 1) / 4 = (n : ℝ) + 1 / 2 := by ring
    rw [h1, h2]
    have g1 : Real.Gamma ((n : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have g2 : Real.Gamma ((n : ℝ) + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    field_simp [g1, g2]
  have hL_ne : brounckerLimit (4 * (n : ℝ) + 1) ≠ 0 :=
    ((brounckerLimit_bounds hx).1.trans_le' hx.le).ne'
  have hdiv : Tendsto (fun k : ℕ ↦ 4 / (brounckerGCF (4 * (n : ℝ) + 1)).convs (k - 1))
      atTop (𝓝 (4 / brounckerLimit (4 * (n : ℝ) + 1))) := by
    have ht : Tendsto (fun k : ℕ ↦ (brounckerGCF (4 * (n : ℝ) + 1)).convs (k - 1))
        atTop (𝓝 (brounckerLimit (4 * (n : ℝ) + 1))) :=
      (tendsto_brouncker_convs hx).comp
        (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun a ha ↦ by omega⟩)
    exact tendsto_const_nhds.div ht hL_ne
  rw [hlim_val] at hdiv
  simpa only [qApprox_def] using hdiv

/-- Strict monotonicity of even Brouncker convergents `q₂(n) < q₄(n) < q₆(n) < ...`. -/
theorem strictMono_qApprox_even (n : ℕ) :
    StrictMono (fun j : ℕ ↦ qApprox (2 * (j + 1)) n) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  have hx : (0 : ℝ) < 4 * (n : ℝ) + 1 := by positivity
  rw [qApprox_def, qApprox_def]
  have h1 : (2 * (j + 1) - 1 : ℕ) = 2 * j + 1 := by omega
  have h2 : (2 * (j + 1 + 1) - 1 : ℕ) = 2 * (j + 1) + 1 := by omega
  rw [h1, h2]
  exact div_lt_div_of_pos_left (by norm_num) (brouncker_convs_pos hx _)
    (brouncker_convs_odd_strictAnti hx (Nat.lt_succ_self j))

/-- Strict antitonicity of odd Brouncker convergents `... < q₃(n) < q₁(n)`. -/
theorem strictAnti_qApprox_odd (n : ℕ) :
    StrictAnti (fun j : ℕ ↦ qApprox (2 * j + 1) n) := by
  refine strictAnti_nat_of_succ_lt fun j ↦ ?_
  have hx : (0 : ℝ) < 4 * (n : ℝ) + 1 := by positivity
  rw [qApprox_def, qApprox_def]
  have h1 : (2 * j + 1 - 1 : ℕ) = 2 * j := by omega
  have h2 : (2 * (j + 1) + 1 - 1 : ℕ) = 2 * (j + 1) := by omega
  rw [h1, h2]
  exact div_lt_div_of_pos_left (by norm_num) (brouncker_convs_pos hx _)
    (brouncker_convs_even_strictMono hx (Nat.lt_succ_self j))

/-- Every even Brouncker convergent strictly underestimates `q(n)`. -/
theorem qApprox_even_lt_q (j n : ℕ) : qApprox (2 * (j + 1)) n < q n := by
  have h1 : qApprox (2 * (j + 1)) n < qApprox (2 * ((j + 1) + 1)) n :=
    strictMono_qApprox_even n (Nat.lt_succ_self j)
  have h2 : qApprox (2 * ((j + 1) + 1)) n ≤ q n := by
    have heven : Tendsto (fun m : ℕ ↦ qApprox (2 * (m + 1)) n) atTop (𝓝 (q n)) :=
      (tendsto_qApprox_atTop n).comp
        (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩)
    exact ge_of_tendsto heven ((eventually_ge_atTop (j + 1)).mono fun _ hk ↦
      (strictMono_qApprox_even n).monotone hk)
  exact h1.trans_le h2

/-- Every odd Brouncker convergent strictly overestimates `q(n)`. -/
theorem q_lt_qApprox_odd (j n : ℕ) : q n < qApprox (2 * j + 1) n := by
  have h1 : qApprox (2 * (j + 1) + 1) n < qApprox (2 * j + 1) n :=
    strictAnti_qApprox_odd n (Nat.lt_succ_self j)
  have h2 : q n ≤ qApprox (2 * (j + 1) + 1) n := by
    have hodd : Tendsto (fun m : ℕ ↦ qApprox (2 * m + 1) n) atTop (𝓝 (q n)) :=
      (tendsto_qApprox_atTop n).comp
        (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩)
    exact le_of_tendsto hodd ((eventually_ge_atTop (j + 1)).mono fun _ hk ↦
      (strictAnti_qApprox_odd n).antitone hk)
  exact h2.trans_lt h1

/-- Combined alternating Brouncker convergent chain:
`q_{2j}(n) < q(n) < q_{2k+1}(n)` for `1 ≤ j` and `k ≥ 0`. -/
theorem qApprox_even_lt_q_lt_qApprox_odd {j : ℕ} (hj : 1 ≤ j) (k n : ℕ) :
    qApprox (2 * j) n < q n ∧ q n < qApprox (2 * k + 1) n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  exact ⟨qApprox_even_lt_q m n, q_lt_qApprox_odd k n⟩

/-! ### Midpoint Integral Inequality -/

/-- Midpoint integral inequality: if `f''` is continuous and strictly positive on `[a, a + 1]`,
then `f (a + 1 / 2) < ∫ x in a..(a + 1), f x`. -/
theorem lemma3 {a : ℝ} {f f' f'' : ℝ → ℝ}
    (hf' : ∀ x ∈ Icc a (a + 1), HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ Icc a (a + 1), HasDerivAt f' (f'' x) x)
    (_hf''_cont : ContinuousOn f'' (Icc a (a + 1)))
    (hf''_pos : ∀ x ∈ Icc a (a + 1), 0 < f'' x) :
    f (a + 1 / 2) < ∫ x in a..(a + 1), f x := by
  let x₀ : ℝ := a + 1 / 2
  let g : ℝ → ℝ := fun t ↦ f (x₀ + t) + f (x₀ - t) - 2 * f x₀
  let g' : ℝ → ℝ := fun t ↦ f' (x₀ + t) - f' (x₀ - t)
  have hf_cont : ContinuousOn f (Icc a (a + 1)) := fun x hx ↦
    (hf' x hx).continuousAt.continuousWithinAt
  have hf'_cont : ContinuousOn f' (Icc a (a + 1)) := fun x hx ↦
    (hf'' x hx).continuousAt.continuousWithinAt
  have hx_add : ∀ t ∈ Icc (0 : ℝ) (1 / 2), x₀ + t ∈ Icc a (a + 1) := fun t ht ↦
    ⟨by dsimp [x₀]; linarith [ht.1], by dsimp [x₀]; linarith [ht.2]⟩
  have hx_sub : ∀ t ∈ Icc (0 : ℝ) (1 / 2), x₀ - t ∈ Icc a (a + 1) := fun t ht ↦
    ⟨by dsimp [x₀]; linarith [ht.2], by dsimp [x₀]; linarith [ht.1]⟩
  have hg_cont : ContinuousOn g (Icc 0 (1 / 2)) :=
    ((hf_cont.comp (by fun_prop) hx_add).add
      (hf_cont.comp (by fun_prop) hx_sub)).sub continuousOn_const
  have hg'_cont : ContinuousOn g' (Icc 0 (1 / 2)) :=
    (hf'_cont.comp (by fun_prop) hx_add).sub
      (hf'_cont.comp (by fun_prop) hx_sub)
  have hg'_deriv : ∀ t ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt g' (f'' (x₀ + t) + f'' (x₀ - t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s ↦ f' (x₀ + s)) (f'' (x₀ + t)) t := by
      have hc := (hf'' (x₀ + t) (hx_add t ht)).comp t ((hasDerivAt_id t).const_add x₀)
      simpa [Function.comp_def] using hc
    have h2 : HasDerivAt (fun s ↦ f' (x₀ - s)) (-f'' (x₀ - t)) t := by
      have hc := (hf'' (x₀ - t) (hx_sub t ht)).comp t
        ((hasDerivAt_const t x₀).sub (hasDerivAt_id t))
      simpa [Function.comp_def] using hc
    convert h1.sub h2 using 1
    ring
  have hg'_mono : StrictMonoOn g' (Icc 0 (1 / 2)) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun t ↦ f'' (x₀ + t) + f'' (x₀ - t))
      (convex_Icc 0 (1 / 2)) hg'_cont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hg'_deriv t ⟨ht.1.le, ht.2.le⟩).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hp1 := hf''_pos (x₀ + t) (hx_add t ⟨ht.1.le, ht.2.le⟩)
      have hp2 := hf''_pos (x₀ - t) (hx_sub t ⟨ht.1.le, ht.2.le⟩)
      linarith
  have hg'_pos : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), 0 < g' t := fun t ht ↦ by
    have h0 : g' 0 = 0 := by simp [g']
    rw [← h0]
    exact hg'_mono ⟨le_rfl, by norm_num⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt g (g' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s ↦ f (x₀ + s)) (f' (x₀ + t)) t := by
      have hc := (hf' (x₀ + t) (hx_add t ht)).comp t ((hasDerivAt_id t).const_add x₀)
      simpa [Function.comp_def] using hc
    have h2 : HasDerivAt (fun s ↦ f (x₀ - s)) (-f' (x₀ - t)) t := by
      have hc := (hf' (x₀ - t) (hx_sub t ht)).comp t
        ((hasDerivAt_const t x₀).sub (hasDerivAt_id t))
      simpa [Function.comp_def] using hc
    convert (h1.add h2).sub_const (2 * f x₀) using 1
  have hg_mono : StrictMonoOn g (Icc 0 (1 / 2)) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := g')
      (convex_Icc 0 (1 / 2)) hg_cont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hg_deriv t ⟨ht.1.le, ht.2.le⟩).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact hg'_pos t ht
  have hg_pos : ∀ t ∈ Ioc (0 : ℝ) (1 / 2), 0 < g t := fun t ht ↦ by
    have h0 : g 0 = 0 := by dsimp [g]; simp; ring
    rw [← h0]
    exact hg_mono ⟨le_rfl, by norm_num⟩ ⟨ht.1.le, ht.2⟩ ht.1
  have hg_int_pos : 0 < ∫ t in (0 : ℝ)..(1 / 2), g t := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
      (hg_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).mpr ?_
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
      exact (hg_pos t ht).le
    · have hsub : Ioc (0 : ℝ) (1 / 2) ⊆ Function.support g ∩ Ioc (0 : ℝ) (1 / 2) := fun t ht ↦
        ⟨(hg_pos t ht).ne', ht⟩
      exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  have hf_int1 : IntervalIntegrable (fun t ↦ f (x₀ + t)) volume 0 (1 / 2) :=
    (hf_cont.comp (by fun_prop) fun t ht ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      exact hx_add t ht).intervalIntegrable
  have hf_int2 : IntervalIntegrable (fun t ↦ f (x₀ - t)) volume 0 (1 / 2) :=
    (hf_cont.comp (by fun_prop) fun t ht ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      exact hx_sub t ht).intervalIntegrable
  have h1 : (∫ t in (0 : ℝ)..(1 / 2), f (x₀ + t)) = ∫ x in x₀..(a + 1), f x := by
    rw [intervalIntegral.integral_comp_add_left f x₀]
    congr 1 <;> ring
  have h2 : (∫ t in (0 : ℝ)..(1 / 2), f (x₀ - t)) = ∫ x in a..x₀, f x := by
    rw [intervalIntegral.integral_comp_sub_left f x₀]
    congr 1 <;> ring
  have hf_int_all : IntervalIntegrable f volume a (a + 1) := by
    have hcont := hf_cont
    rw [← Set.uIcc_of_le (by linarith : a ≤ a + 1)] at hcont
    exact hcont.intervalIntegrable
  have hx_mem : x₀ ∈ Set.uIcc a (a + 1) := by
    rw [Set.uIcc_of_le (by linarith : a ≤ a + 1)]
    exact ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  have hf_left : IntervalIntegrable f volume a x₀ :=
    hf_int_all.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hx_mem)
  have hf_right : IntervalIntegrable f volume x₀ (a + 1) :=
    hf_int_all.mono_set (Set.uIcc_subset_uIcc hx_mem Set.right_mem_uIcc)
  have hg_split : (∫ t in (0 : ℝ)..(1 / 2), g t) = (∫ x in a..(a + 1), f x) - f x₀ := by
    dsimp [g]
    rw [intervalIntegral.integral_sub (hf_int1.add hf_int2) intervalIntegrable_const,
      intervalIntegral.integral_add hf_int1 hf_int2, h1, h2, add_comm,
      intervalIntegral.integral_add_adjacent_intervals hf_left hf_right,
      intervalIntegral.integral_const]
    norm_num
    ring
  linarith

/-! ### Asymptotic Helpers for `log (1 + a / n)` and Rational Functions -/

/-- Big-O Taylor bound for `log (1 + u n)` up to degree `M` when `u = O(n⁻¹)`:
`log (1 + u n) - ∑ j < M, (-1)^j * (u n)^(j + 1) / (j + 1) = O(n^(-(M + 1)))`. -/
theorem isBigO_log_one_add_sub_taylor {u : ℕ → ℝ}
    (hu : u =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹)) (M : ℕ) :
    (fun n : ℕ ↦ Real.log (1 + u n) -
      ∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * (u n) ^ (j + 1) / ((j : ℝ) + 1)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ (M + 1)) := by
  have hlog_eq : ∀ z : ℂ, Complex.logTaylor (M + 1) z =
      ∑ j ∈ Finset.range M, (-1 : ℂ) ^ j * z ^ (j + 1) / ((j : ℂ) + 1) := by
    intro z
    induction M with
    | zero => simp [Complex.logTaylor_zero, Complex.logTaylor_succ]
    | succ M ih =>
      rw [Complex.logTaylor_succ, Finset.sum_range_succ, Pi.add_apply, ih]
      push_cast
      have hpow : (-1 : ℂ) ^ (M + 1 + 1) = (-1 : ℂ) ^ M := by
        rw [pow_succ, pow_succ]; ring
      rw [hpow]
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hu
  have hu0 : Tendsto u atTop (𝓝 0) :=
    Asymptotics.IsBigO.trans_tendsto hu (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hev : ∀ᶠ n : ℕ in atTop, |u n| ≤ 1 / 2 := by
    have h0 : Tendsto (fun n : ℕ ↦ |u n|) atTop (𝓝 0) := by simpa using hu0.abs
    exact h0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  refine Asymptotics.isBigO_iff.mpr ⟨(|C| ^ (M + 1)) * 2 / ((M : ℝ) + 1), ?_⟩
  filter_upwards [hev, hC] with n hn hCn
  set z : ℂ := ((u n : ℝ) : ℂ)
  have hznorm : ‖z‖ ≤ 1 / 2 := by simpa [z, Complex.norm_real] using hn
  have hlt1 : ‖z‖ < 1 := lt_of_le_of_lt hznorm (by norm_num)
  have hbound := Complex.norm_log_sub_logTaylor_le M hlt1
  have hreal_pos : 0 < 1 + u n := by linarith [(abs_le.mp hn).1]
  have hc_log : Complex.log (1 + z) = ((Real.log (1 + u n) : ℝ) : ℂ) := by
    rw [show (1 : ℂ) + z = ((1 + u n : ℝ) : ℂ) by push_cast [z]; rfl]
    exact (Complex.ofReal_log hreal_pos.le).symm
  have hc_tay : Complex.logTaylor (M + 1) z =
      ((∑ j ∈ Finset.range M,
        (-1 : ℝ) ^ j * (u n) ^ (j + 1) / ((j : ℝ) + 1) : ℝ) : ℂ) := by
    rw [hlog_eq]
    push_cast [z]
    rfl
  rw [hc_log, hc_tay, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hbound
  have hinv_le : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hzn : ‖z‖ = |u n| := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hCn
  have hCn' : |u n| ≤ |C| * |(n : ℝ)⁻¹| :=
    hCn.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg _))
  have hpow_le : ‖z‖ ^ (M + 1) ≤ |C| ^ (M + 1) * |(n : ℝ)⁻¹| ^ (M + 1) := by
    rw [hzn, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hCn' (M + 1)
  have hrhs_le : ‖z‖ ^ (M + 1) * (1 - ‖z‖)⁻¹ / ((M : ℝ) + 1) ≤
      (|C| ^ (M + 1) * 2 / ((M : ℝ) + 1)) * |(n : ℝ)⁻¹ ^ (M + 1)| := by
    rw [abs_pow]
    calc ‖z‖ ^ (M + 1) * (1 - ‖z‖)⁻¹ / ((M : ℝ) + 1)
        ≤ (|C| ^ (M + 1) * |(n : ℝ)⁻¹| ^ (M + 1)) * 2 / ((M : ℝ) + 1) := by gcongr
      _ = (|C| ^ (M + 1) * 2 / ((M : ℝ) + 1)) * |(n : ℝ)⁻¹| ^ (M + 1) := by ring
  simpa [Real.norm_eq_abs] using hbound.trans hrhs_le

/-- Big-O Taylor bound for `log (1 + a * n⁻¹)` up to degree `M`:
`log (1 + a / n) - ∑ j < M, (-1)^j * (a / n)^(j + 1) / (j + 1) = O(n^(-(M + 1)))`. -/
theorem isBigO_log_one_add_mul_inv_sub_taylor (a : ℝ) (M : ℕ) :
    (fun n : ℕ ↦ Real.log (1 + a * (n : ℝ)⁻¹) -
      ∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * (a * (n : ℝ)⁻¹) ^ (j + 1) / ((j : ℝ) + 1)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ (M + 1)) :=
  isBigO_log_one_add_sub_taylor ((Asymptotics.isBigO_refl _ _).const_mul_left a) M

/-- Transfer from `f(n) = c * n^(-k) + O(n^(-(k+1)))` to `n^k * f(n) → c`. -/
theorem tendsto_nat_pow_mul_of_sub_isBigO {f : ℕ → ℝ} {k : ℕ} {c : ℝ}
    (hf : (fun n : ℕ ↦ f n - c * (n : ℝ)⁻¹ ^ k) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ (k + 1))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * f n) atTop (𝓝 c) := by
  have hdiff : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * (f n - c * (n : ℝ)⁻¹ ^ k)) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hf
    have hpow : Tendsto (fun n : ℕ ↦ |C| * (n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul |C|
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hpow (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [hC, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hn_pos k)]
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (pow_pos (inv_pos.mpr hn_pos) (k + 1))] at hn
    calc (n : ℝ) ^ k * |f n - c * (n : ℝ)⁻¹ ^ k|
        ≤ (n : ℝ) ^ k * (C * (n : ℝ)⁻¹ ^ (k + 1)) := mul_le_mul_of_nonneg_left hn (by positivity)
      _ ≤ (n : ℝ) ^ k * (|C| * (n : ℝ)⁻¹ ^ (k + 1)) := by
          gcongr; exact le_abs_self C
      _ = |C| * (n : ℝ)⁻¹ := by
          rw [pow_succ]
          have hnk : (n : ℝ) ^ k * (n : ℝ)⁻¹ ^ k = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ hn_pos.ne', one_pow]
          calc (n : ℝ) ^ k * (|C| * ((n : ℝ)⁻¹ ^ k * (n : ℝ)⁻¹))
              = |C| * (((n : ℝ) ^ k * (n : ℝ)⁻¹ ^ k) * (n : ℝ)⁻¹) := by ring
            _ = |C| * (n : ℝ)⁻¹ := by rw [hnk, one_mul]
  have hadd := hdiff.add (tendsto_const_nhds (x := c))
  rw [zero_add] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnk : (n : ℝ) ^ k * (n : ℝ)⁻¹ ^ k = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hn_ne, one_pow]
  calc (n : ℝ) ^ k * (f n - c * (n : ℝ)⁻¹ ^ k) + c
      = (n : ℝ) ^ k * f n - c * ((n : ℝ) ^ k * (n : ℝ)⁻¹ ^ k) + c := by ring
    _ = (n : ℝ) ^ k * f n := by rw [hnk, mul_one]; ring

/-- Combined convergence-rate and asymptotic difference transfer:
if `x n → L`, `2 ≤ k`, and `x n - x (n + 1) = c * n^(-k) + O(n^(-(k+1)))`, then:
1. `n^k * (x n - x (n + 1)) → c`, and
2. `n^(k - 1) * (x n - L) → c / (k - 1)`. -/
theorem tendsto_sub_limit_of_diff_isBigO {x : ℕ → ℝ} {L c : ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hx : Tendsto x atTop (𝓝 L))
    (hdiff : (fun n : ℕ ↦ (x n - x (n + 1)) - c * (n : ℝ)⁻¹ ^ k) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ (k + 1))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * (x n - x (n + 1))) atTop (𝓝 c) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (k - 1) * (x n - L)) atTop (𝓝 (c / ((k : ℝ) - 1))) := by
  have h1 := tendsto_nat_pow_mul_of_sub_isBigO hdiff
  refine ⟨h1, ?_⟩
  have h1_rpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (k : ℝ) * ((x n - L) - (x (n + 1) - L)))
      atTop (𝓝 c) := by
    refine h1.congr fun n ↦ ?_
    rw [Real.rpow_natCast]
    ring
  have hx0 : Tendsto (fun n : ℕ ↦ x n - L) atTop (𝓝 0) := by
    simpa using hx.sub (tendsto_const_nhds (x := L))
  have hk_gt : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hres := lemma1_finite hk_gt hx0 h1_rpow
  refine hres.congr fun n ↦ ?_
  have hpow : (n : ℝ) ^ ((k : ℝ) - 1) = (n : ℝ) ^ (k - 1) := by
    rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  rw [hpow]

/-- Big-O helper for bounded rational remainders of the form `(n⁻¹)^(M) * N(n⁻¹) / D(n⁻¹)`
where `D(n⁻¹)` stays bounded away from `0`. -/
theorem isBigO_natCast_inv_pow_mul_div {num den : ℕ → ℝ} {M : ℕ} {C D : ℝ} (hD : 0 < D)
    (hnum : ∀ᶠ n : ℕ in atTop, |num n| ≤ C)
    (hden : ∀ᶠ n : ℕ in atTop, D ≤ |den n|) :
    (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ M * (num n / den n)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ M) := by
  refine Asymptotics.isBigO_iff.mpr ⟨max C 0 / D, ?_⟩
  filter_upwards [hnum, hden] with n h1 h2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_div]
  have hC : |num n| ≤ max C 0 := h1.trans (le_max_left C 0)
  have hdiv : |num n| / |den n| ≤ max C 0 / D := div_le_div₀ (by positivity) hC hD h2
  calc |(n : ℝ)⁻¹ ^ M| * (|num n| / |den n|)
      ≤ |(n : ℝ)⁻¹ ^ M| * (max C 0 / D) := mul_le_mul_of_nonneg_left hdiv (abs_nonneg _)
    _ = max C 0 / D * |(n : ℝ)⁻¹ ^ M| := by ring

end Papers.arxiv_1409_0968
