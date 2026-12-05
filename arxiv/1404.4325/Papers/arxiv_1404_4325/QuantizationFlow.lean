module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei B. Rutkevich, "On the spectrum of
   the discrete $1d$ Schr\"odinger operator with an arbitrary even potential", arXiv:1404.4325
   (v1), https://arxiv.org/abs/1404.4325. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_1404_4325.FiniteQuantization
public import Papers.arxiv_1404_4325.PrincipalValueCauchy

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Jordan-Inequality Difference Quotients and Smooth Quantization Flow

Jordan-inequality difference-quotient regularity on $[0, \pi]$, the smooth inverse quantization
flow $\varphi_\varepsilon(k)$ solving $p + 2\varepsilon\eta(p) = k$, its symmetries, derivatives,
$C^\infty$ smoothness, and uniform $O(|\varepsilon|^3)$ / $O(M^{-3})$ asymptotic expansion
(Eq. (4.6)), proved under standard Lean axioms.

## Main declarations

- `abs_sub_le_mul_abs_realDispersion_sub`, `abs_sub_div_realDispersion_sub_le`:
  Jordan-inequality difference-quotient bounds on $[0, \pi]$.
- `contDiff_iteratedDeriv_scatteringPhase`, `periodic_iteratedDeriv_scatteringPhase`,
  `exists_bound_iteratedDeriv_scatteringPhase`,
  `exists_pos_two_mul_deriv_scatteringPhase_le_half`: uniform periodic derivative bounds on
  $\eta(p)$.
- `quantizationFlow`, `quantizationFlow_def`, `exists_pos_quantizationFlow_deriv_ge_half`,
  `quantizationFlow_eq`, `quantizationFlow_unique`, `quantizationFlow_eq_iff`,
  `quantizationFlow_deriv_pos_of_ge`, `quantizationFlow_eq_quantizedMomentum`,
  `quantizationFlow_neg`, `quantizationFlow_add_two_pi`, `quantizationFlow_zero`,
  `quantizationFlow_pi`, `quantizationFlow_strictMono`, `quantizationFlow_mem_Icc`,
  `quantizationFlow_continuous`, `quantizationFlow_deriv`, `quantizationFlow_second_deriv`,
  `contDiff_quantizationFlow`: smooth quantization flow API.
- `exists_quantizationFlow_expansion_bounds`, `abs_quantizationFlow_expansion_le`,
  `abs_quantizedMomentum_expansion_le`: uniform $O(|\varepsilon|^3)$ and $O(M^{-3})$ expansions
  (Eq. (4.6)).

## Source correspondence

Corresponds to Section 4 (Eq. (4.6), lines 446–450) of
`main.tex` (`arXiv:1404.4325v1`).
-/

public section

noncomputable section

open scoped BigOperators ContDiff Topology
open Filter

namespace Papers.arxiv_1404_4325

/-! ### 1. Jordan-Inequality Difference-Quotient Lemma on $[0, \pi]$ -/

private lemma abs_deriv_le_of_vanish_endpoints {f : ℝ → ℝ} {B : ℝ}
    (hf : ContDiff ℝ 2 f) (hf0 : deriv f 0 = 0) (hfpi : deriv f Real.pi = 0)
    (hB : ∀ x ∈ Set.Icc 0 Real.pi, |deriv (deriv f) x| ≤ B)
    {t : ℝ} (ht : t ∈ Set.Icc 0 Real.pi) :
    |deriv f t| ≤ (Real.pi / 2) * B * Real.sin t := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0 ⟨le_rfl, Real.pi_pos.le⟩)
  have hf2 : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  have hmvtOn : ∀ a b, a ∈ Set.Icc 0 Real.pi → b ∈ Set.Icc 0 Real.pi →
      |deriv f b - deriv f a| ≤ B * |b - a| := fun a b ha hb ↦ by
    simpa [Real.norm_eq_abs] using (convex_Icc 0 Real.pi).norm_image_sub_le_of_norm_deriv_le
      (fun x _ ↦ hf2.differentiableAt)
      (fun x hx ↦ by simpa [Real.norm_eq_abs] using hB x hx) ha hb
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rcases le_total t (Real.pi / 2) with hle | hge
  · have h1 := hmvtOn 0 t ⟨le_rfl, Real.pi_pos.le⟩ ht
    rw [hf0, sub_zero, sub_zero, abs_of_nonneg ht.1] at h1
    have hjor : t ≤ (Real.pi / 2) * Real.sin t := by
      have hmul :=
        mul_le_mul_of_nonneg_left (Real.mul_le_sin ht.1 hle) (by positivity : 0 ≤ Real.pi / 2)
      calc t = (Real.pi / 2) * ((2 / Real.pi) * t) := by field_simp [hpi]
        _ ≤ (Real.pi / 2) * Real.sin t := hmul
    exact h1.trans ((mul_le_mul_of_nonneg_left hjor hB0).trans_eq (by ring))
  · have h1 := hmvtOn t Real.pi ht ⟨Real.pi_pos.le, le_rfl⟩
    rw [hfpi, zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr ht.2)] at h1
    have hjor := Real.mul_le_sin (sub_nonneg.mpr ht.2) (by linarith)
    rw [Real.sin_pi_sub] at hjor
    have hpt : Real.pi - t ≤ (Real.pi / 2) * Real.sin t := by
      have hmul := mul_le_mul_of_nonneg_left hjor (by positivity : 0 ≤ Real.pi / 2)
      calc Real.pi - t = (Real.pi / 2) * ((2 / Real.pi) * (Real.pi - t)) := by field_simp [hpi]
        _ ≤ (Real.pi / 2) * Real.sin t := hmul
    exact h1.trans ((mul_le_mul_of_nonneg_left hpt hB0).trans_eq (by ring))

private lemma abs_sub_le_mul_realDispersion_sub_of_le {f : ℝ → ℝ} {B : ℝ}
    (hf : ContDiff ℝ 2 f) (hf0 : deriv f 0 = 0) (hfpi : deriv f Real.pi = 0)
    (hB : ∀ x ∈ Set.Icc 0 Real.pi, |deriv (deriv f) x| ≤ B)
    {a b : ℝ} (ha : a ∈ Set.Icc 0 Real.pi) (hb : b ∈ Set.Icc 0 Real.pi) (hab : a ≤ b) :
    |f b - f a| ≤ (Real.pi / 4) * B * |realDispersion b - realDispersion a| := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0 ⟨le_rfl, Real.pi_pos.le⟩)
  have hI1 : ∫ t in a..b, deriv f t = f b - f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (hf.differentiable (by norm_num)).differentiableAt.hasDerivAt)
      ((hf.continuous_deriv (by norm_num)).intervalIntegrable a b)
  have hI2 : ∫ t in a..b, (Real.pi / 2) * B * Real.sin t =
      (Real.pi / 4) * B * (realDispersion b - realDispersion a) := by
    have hω := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_realDispersion x)
      ((continuous_const.mul Real.continuous_sin).intervalIntegrable a b)
    rw [show (fun t : ℝ ↦ (Real.pi / 2) * B * Real.sin t) =
        fun t ↦ ((Real.pi / 4) * B) * (2 * Real.sin t) by ext t; ring,
      intervalIntegral.integral_const_mul, hω]
  have hmono : ∫ t in a..b, |deriv f t| ≤ ∫ t in a..b, (Real.pi / 2) * B * Real.sin t :=
    intervalIntegral.integral_mono_on hab
      ((hf.continuous_deriv (by norm_num)).abs.intervalIntegrable a b)
      ((continuous_const.mul Real.continuous_sin).intervalIntegrable a b) fun t ht ↦
      abs_deriv_le_of_vanish_endpoints hf hf0 hfpi hB ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
  have habs : |f b - f a| ≤ (Real.pi / 4) * B * (realDispersion b - realDispersion a) := by
    rw [← hI1, ← hI2]; exact (intervalIntegral.abs_integral_le_integral_abs hab).trans hmono
  exact habs.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))

/-- Jordan-inequality difference-quotient bound on $[0, \pi]$: if $f \in C^2$ satisfies
$f'(0) = f'(\pi) = 0$ and $|f''| \le B$ on $[0, \pi]$, then
$|f(q) - f(k)| \le \frac{\pi}{4} B |\omega(q) - \omega(k)|$ for all $q, k \in [0, \pi]$. -/
theorem abs_sub_le_mul_abs_realDispersion_sub {f : ℝ → ℝ} {B : ℝ}
    (hf : ContDiff ℝ 2 f) (hf0 : deriv f 0 = 0) (hfpi : deriv f Real.pi = 0)
    (hB : ∀ x ∈ Set.Icc 0 Real.pi, |deriv (deriv f) x| ≤ B)
    {q k : ℝ} (hq : q ∈ Set.Icc 0 Real.pi) (hk : k ∈ Set.Icc 0 Real.pi) :
    |f q - f k| ≤ (Real.pi / 4) * B * |realDispersion q - realDispersion k| := by
  rcases le_total k q with hkq | hqk
  · exact abs_sub_le_mul_realDispersion_sub_of_le hf hf0 hfpi hB hk hq hkq
  · rw [abs_sub_comm (f q) (f k), abs_sub_comm (realDispersion q) (realDispersion k)]
    exact abs_sub_le_mul_realDispersion_sub_of_le hf hf0 hfpi hB hq hk hqk

/-- Quotient form of `abs_sub_le_mul_abs_realDispersion_sub` on $[0, \pi]$. -/
theorem abs_sub_div_realDispersion_sub_le {f : ℝ → ℝ} {B : ℝ}
    (hf : ContDiff ℝ 2 f) (hf0 : deriv f 0 = 0) (hfpi : deriv f Real.pi = 0)
    (hB : ∀ x ∈ Set.Icc 0 Real.pi, |deriv (deriv f) x| ≤ B)
    {q k : ℝ} (hq : q ∈ Set.Icc 0 Real.pi) (hk : k ∈ Set.Icc 0 Real.pi) :
    |(f q - f k) / (realDispersion q - realDispersion k)| ≤ (Real.pi / 4) * B := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0 ⟨le_rfl, Real.pi_pos.le⟩)
  by_cases h0 : realDispersion q - realDispersion k = 0
  · rw [h0, div_zero, abs_zero]; positivity
  · rw [abs_div, div_le_iff₀ (abs_pos.mpr h0)]
    exact abs_sub_le_mul_abs_realDispersion_sub hf hf0 hfpi hB hq hk

/-! ### 2. Periodic Scattering-Phase Derivative Bounds and Quantization Flow -/

private lemma periodic_abs_bound {f : ℝ → ℝ} (hc : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |f x| ≤ B := by
  have hT : 0 < 2 * Real.pi := by positivity
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, le_rfl, hT.le⟩ : (Set.Icc 0 (2 * Real.pi)).Nonempty) hc.abs.continuousOn
  refine ⟨|f x₀|, abs_nonneg _, fun x ↦ ?_⟩
  let m : ℤ := ⌊x / (2 * Real.pi)⌋
  have hlo : (m : ℝ) * (2 * Real.pi) ≤ x := (le_div_iff₀ hT).mp (Int.floor_le _)
  have hhi : x < ((m : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one _)
  have heq : f x = f (x - (m : ℝ) * (2 * Real.pi)) := by
    have h1 := (hper.int_mul m) (x - (m : ℝ) * (2 * Real.pi))
    rwa [show x - (m : ℝ) * (2 * Real.pi) + (m : ℝ) * (2 * Real.pi) = x by ring] at h1
  rw [heq]; exact hx₀ ⟨by linarith, by linarith⟩

private lemma periodic_deriv {f : ℝ → ℝ} {T : ℝ} (hf : Differentiable ℝ f)
    (hper : Function.Periodic f T) : Function.Periodic (deriv f) T := fun x ↦ by
  have h1 : HasDerivAt (fun t ↦ f (t + T)) (deriv f (x + T)) x := by
    simpa [Function.comp_def, one_mul] using
      (hf.differentiableAt (x := x + T)).hasDerivAt.comp x ((hasDerivAt_id' x).add_const T)
  have h2 : HasDerivAt (fun t ↦ f (t + T)) (deriv f x) x :=
    hf.differentiableAt.hasDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall hper)
  exact h1.unique h2

private lemma mvt_abs_sub_le {f : ℝ → ℝ} {B : ℝ} (hf : Differentiable ℝ f)
    (hB : ∀ x : ℝ, |deriv f x| ≤ B) (x y : ℝ) : |f y - f x| ≤ B * |y - x| := by
  simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ hf.differentiableAt) (fun z _ ↦ by simpa [Real.norm_eq_abs] using hB z)
    (Set.mem_univ x) (Set.mem_univ y)

private lemma abs_le_of_deriv_le_ball {g g' : ℝ → ℝ} {M x y : ℝ}
    (hd : ∀ z, |z - x| ≤ |y - x| → HasDerivAt g (g' z) z)
    (hb : ∀ z, |z - x| ≤ |y - x| → |g' z| ≤ M) (hx0 : g x = 0) :
    |g y| ≤ M * |y - x| := by
  let s := Set.Icc (x - |y - x|) (x + |y - x|)
  have hx : x ∈ s := ⟨by linarith [abs_nonneg (y - x)], by linarith [abs_nonneg (y - x)]⟩
  have hy : y ∈ s := ⟨by linarith [neg_abs_le (y - x)], by linarith [le_abs_self (y - x)]⟩
  have hball : ∀ z ∈ s, |z - x| ≤ |y - x| :=
    fun z hz ↦ abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hmvt := (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
    (fun z hz ↦ (hd z (hball z hz)).differentiableAt)
    (fun z hz ↦ by rw [Real.norm_eq_abs, (hd z (hball z hz)).deriv]; exact hb z (hball z hz)) hx hy
  rwa [hx0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt

private lemma taylor1_abs_sub_le {f : ℝ → ℝ} {B : ℝ} (hf : ContDiff ℝ 2 f)
    (hB : ∀ x : ℝ, |deriv (deriv f) x| ≤ B) (x y : ℝ) :
    |f y - f x - deriv f x * (y - x)| ≤ B * |y - x| ^ 2 := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have h := abs_le_of_deriv_le_ball (g := fun t ↦ f t - f x - deriv f x * (t - x))
    (g' := fun t ↦ deriv f t - deriv f x) (M := B * |y - x|) (x := x) (y := y)
    (fun z _ ↦ (((hf.differentiable (by norm_num)).differentiableAt.hasDerivAt.sub_const _).sub
      (((hasDerivAt_id' z).sub_const x).const_mul _)).congr_deriv (by ring))
    (fun z hz ↦ (mvt_abs_sub_le hf.differentiable_deriv_two hB x z).trans (by gcongr))
    (by simp)
  simpa only [mul_assoc, ← sq] using h

/-- Smoothness ($C^\infty$) of all iterated derivatives of `scatteringPhase v J`. -/
theorem contDiff_iteratedDeriv_scatteringPhase {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv^[n] (scatteringPhase v J)) := by
  induction n with
  | zero => exact contDiff_scatteringPhase hv
  | succ n ih => rw [Function.iterate_succ']; exact (contDiff_infty_iff_deriv.mp ih).2

/-- $2\pi$-periodicity of all iterated derivatives of `scatteringPhase v J`. -/
theorem periodic_iteratedDeriv_scatteringPhase {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) (n : ℕ) :
    Function.Periodic (deriv^[n] (scatteringPhase v J)) (2 * Real.pi) := by
  induction n with
  | zero => exact scatteringPhase_periodic v J
  | succ n ih =>
    rw [Function.iterate_succ']
    exact periodic_deriv
      ((contDiff_iteratedDeriv_scatteringPhase hv n).differentiable (by simp)) ih

/-- Uniform global bound on every iterated derivative of `scatteringPhase v J`. -/
theorem exists_bound_iteratedDeriv_scatteringPhase {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℝ, |deriv^[n] (scatteringPhase v J) p| ≤ B :=
  periodic_abs_bound (contDiff_iteratedDeriv_scatteringPhase hv n).continuous
    (periodic_iteratedDeriv_scatteringPhase hv n)

/-- Threshold $\varepsilon_0 > 0$ ensuring $|2\varepsilon\eta'(p)| \le 1/2$ uniformly for all
$|\varepsilon| \le \varepsilon_0$ and $p \in \mathbb{R}$. -/
theorem exists_pos_two_mul_deriv_scatteringPhase_le_half {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, |ε| ≤ ε₀ → ∀ p : ℝ, |2 * ε * deriv (scatteringPhase v J) p| ≤ 1 / 2 := by
  obtain ⟨B₁, _, hb1⟩ := exists_bound_iteratedDeriv_scatteringPhase hv 1
  refine ⟨1 / (4 * (B₁ + 1)), by positivity, fun ε hε p ↦ ?_⟩
  have h1 : |deriv (scatteringPhase v J) p| ≤ B₁ + 1 := (hb1 p).trans (by linarith)
  calc |2 * ε * deriv (scatteringPhase v J) p|
      = 2 * |ε| * |deriv (scatteringPhase v J) p| := by
          rw [abs_mul, abs_mul, abs_of_pos (by positivity)]
    _ ≤ 2 * (1 / (4 * (B₁ + 1))) * (B₁ + 1) := by gcongr
    _ = 1 / 2 := by
      have hne : B₁ + 1 ≠ 0 := by positivity
      field_simp; norm_num

/-- Quantization flow map $\varphi_\varepsilon(k)$ solving
$p + 2\varepsilon\eta(p) = k$ when a unique real solution exists (default $0$ otherwise). -/
def quantizationFlow (v : ℕ → ℝ) (J : ℕ) (ε k : ℝ) : ℝ := by
  classical
  exact if h : ∃! p : ℝ, p + 2 * ε * scatteringPhase v J p = k
    then h.exists.choose else 0

/-- Definitional formula for `quantizationFlow`. -/
theorem quantizationFlow_def (v : ℕ → ℝ) (J : ℕ) (ε k : ℝ) :
    quantizationFlow v J ε k = by
      classical
      exact if h : ∃! p : ℝ, p + 2 * ε * scatteringPhase v J p = k
        then h.exists.choose else 0 := by rfl

/-- Threshold $\varepsilon_0 > 0$ ensuring $1 + 2\varepsilon\eta'(p) \ge 1/2$ uniformly for all
$|\varepsilon| \le \varepsilon_0$ and $p \in \mathbb{R}$. -/
theorem exists_pos_quantizationFlow_deriv_ge_half {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, |ε| ≤ ε₀ → ∀ p : ℝ, (1 / 2 : ℝ) ≤ 1 + 2 * ε * deriv (scatteringPhase v J) p := by
  obtain ⟨ε₀, hε₀, hhalf⟩ := exists_pos_two_mul_deriv_scatteringPhase_le_half hv
  exact ⟨ε₀, hε₀, fun ε hε p ↦ by linarith [(abs_le.mp (hhalf ε hε p)).1]⟩

private lemma hasDerivAt_quantizationMap {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J)
    (ε p : ℝ) :
    HasDerivAt (fun q : ℝ ↦ q + 2 * ε * scatteringPhase v J q)
      (1 + 2 * ε * deriv (scatteringPhase v J) p) p := by
  have hd : DifferentiableAt ℝ (scatteringPhase v J) p :=
    ((contDiff_scatteringPhase hv).differentiable (by simp)).differentiableAt
  exact (hasDerivAt_id' p).add (hd.hasDerivAt.const_mul (2 * ε)) |>.congr_deriv (by ring)

private lemma strictMono_quantizationMap {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J)
    {ε : ℝ} (hpos : ∀ p : ℝ, 0 < 1 + 2 * ε * deriv (scatteringPhase v J) p) :
    StrictMono (fun q : ℝ ↦ q + 2 * ε * scatteringPhase v J q) :=
  strictMono_of_deriv_pos fun p ↦ by rw [(hasDerivAt_quantizationMap hv ε p).deriv]; exact hpos p

private lemma existsUnique_quantizationMap {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J)
    {ε : ℝ} (hpos : ∀ p : ℝ, 0 < 1 + 2 * ε * deriv (scatteringPhase v J) p) (k : ℝ) :
    ∃! p : ℝ, p + 2 * ε * scatteringPhase v J p = k := by
  obtain ⟨B₀, hB₀, hb0⟩ := exists_bound_iteratedDeriv_scatteringPhase hv 0
  let Φ : ℝ → ℝ := fun q ↦ q + 2 * ε * scatteringPhase v J q
  have hbd : ∀ q : ℝ, |2 * ε * scatteringPhase v J q| ≤ 2 * |ε| * B₀ := fun q ↦ by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (hb0 q) (by positivity)
  let a := k - 2 * |ε| * B₀ - 1
  let b := k + 2 * |ε| * B₀ + 1
  have hab : a ≤ b := by dsimp [a, b]; linarith [mul_nonneg (by positivity : 0 ≤ 2 * |ε|) hB₀]
  have hmem : k ∈ Set.Icc (Φ a) (Φ b) :=
    ⟨by dsimp [Φ, a]; linarith [(abs_le.mp (hbd a)).2],
     by dsimp [Φ, b]; linarith [(abs_le.mp (hbd b)).1]⟩
  obtain ⟨p, _, hp⟩ := intermediate_value_Icc hab
    (continuous_id.add (continuous_const.mul (contDiff_scatteringPhase hv).continuous)).continuousOn
    hmem
  exact ⟨p, hp, fun q hq ↦ (strictMono_quantizationMap hv hpos).injective (hq.trans hp.symm)⟩

/-- Defining equation $\varphi_\varepsilon(k) + 2\varepsilon\eta(\varphi_\varepsilon(k)) = k$. -/
theorem quantizationFlow_eq {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) {ε : ℝ}
    (hpos : ∀ p : ℝ, 0 < 1 + 2 * ε * deriv (scatteringPhase v J) p) (k : ℝ) :
    quantizationFlow v J ε k + 2 * ε * scatteringPhase v J (quantizationFlow v J ε k) = k := by
  classical
  have hex := existsUnique_quantizationMap hv hpos k
  simpa only [quantizationFlow_def, hex, ↓reduceDIte] using hex.exists.choose_spec

/-- Uniqueness characterization of `quantizationFlow`. -/
theorem quantizationFlow_unique {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) {ε : ℝ}
    (hpos : ∀ p : ℝ, 0 < 1 + 2 * ε * deriv (scatteringPhase v J) p) {k p : ℝ}
    (hp : p + 2 * ε * scatteringPhase v J p = k) :
    quantizationFlow v J ε k = p :=
  (strictMono_quantizationMap hv hpos).injective ((quantizationFlow_eq hv hpos k).trans hp.symm)

/-- Equivalence $\varphi_\varepsilon(k) = p \iff p + 2\varepsilon\eta(p) = k$. -/
theorem quantizationFlow_eq_iff {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) {ε : ℝ}
    (hpos : ∀ p : ℝ, 0 < 1 + 2 * ε * deriv (scatteringPhase v J) p) (k p : ℝ) :
    quantizationFlow v J ε k = p ↔ p + 2 * ε * scatteringPhase v J p = k :=
  ⟨fun h ↦ h ▸ quantizationFlow_eq hv hpos k, quantizationFlow_unique hv hpos⟩

/-- Positivity of $1 + \frac{2}{2M + 1}\eta'(p)$ for all $M \ge J$ and $p \in \mathbb{R}$. -/
theorem quantizationFlow_deriv_pos_of_ge {v : ℕ → ℝ} {J M : ℕ}
    (hv : IsAdmissiblePotential v J) (hJM : J ≤ M) (p : ℝ) :
    0 < 1 + 2 * (1 / (2 * (M : ℝ) + 1)) * deriv (scatteringPhase v J) p := by
  have hden : 0 < 2 * (M : ℝ) + 1 := by positivity
  have hJM' : (J : ℝ) ≤ (M : ℝ) := by exact_mod_cast hJM
  have hpos' : 0 < (2 * (M : ℝ) + 1) + 2 * deriv (scatteringPhase v J) p := by
    linarith [quantization_deriv_lower_bound (M := M) hv p]
  rw [show 1 + 2 * (1 / (2 * (M : ℝ) + 1)) * deriv (scatteringPhase v J) p =
      ((2 * (M : ℝ) + 1) + 2 * deriv (scatteringPhase v J) p) / (2 * (M : ℝ) + 1) by
    field_simp [hden.ne']]
  exact div_pos hpos' hden

/-- Agreement between `quantizedMomentum` and `quantizationFlow` at $\varepsilon = 1 / (2M + 1)$
for all $M \ge J$ and $1 \le l \le 2M$. -/
theorem quantizationFlow_eq_quantizedMomentum {v : ℕ → ℝ} {J M : ℕ}
    (hv : IsAdmissiblePotential v J) (hJM : J ≤ M) {l : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ 2 * M) :
    quantizedMomentum v J M l =
      quantizationFlow v J (1 / (2 * (M : ℝ) + 1)) (unperturbedMomentum (2 * M) l) := by
  have hden : (2 * (M : ℝ) + 1) ≠ 0 := by positivity
  have hq := congrArg (· / (2 * (M : ℝ) + 1)) (quantizedMomentum_eq hv hJM hl1 hl2)
  have hq' : quantizedMomentum v J M l +
      2 * (1 / (2 * (M : ℝ) + 1)) * scatteringPhase v J (quantizedMomentum v J M l) =
      unperturbedMomentum (2 * M) l := by
    calc quantizedMomentum v J M l +
          2 * (1 / (2 * (M : ℝ) + 1)) * scatteringPhase v J (quantizedMomentum v J M l)
        = ((2 * (M : ℝ) + 1) * quantizedMomentum v J M l +
            2 * scatteringPhase v J (quantizedMomentum v J M l)) / (2 * (M : ℝ) + 1) := by
            field_simp [hden]
      _ = ((2 * (M : ℝ) + 1) * unperturbedMomentum (2 * M) l) / (2 * (M : ℝ) + 1) := hq
      _ = unperturbedMomentum (2 * M) l := by field_simp [hden]
  exact (quantizationFlow_unique hv (quantizationFlow_deriv_pos_of_ge hv hJM) hq').symm

/-- Odd symmetry $\varphi_\varepsilon(-k) = -\varphi_\varepsilon(k)$. -/
theorem quantizationFlow_neg {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) {ε : ℝ}
    (hpos : ∀ p : ℝ, 0 < 1 + 2 * ε * deriv (scatteringPhase v J) p) (k : ℝ) :
    quantizationFlow v J ε (-k) = -quantizationFlow v J ε k := by
  refine quantizationFlow_unique hv hpos ?_
  rw [scatteringPhase_neg hv]; linarith [quantizationFlow_eq hv hpos k]

/-- Quasi-periodicity $\varphi_\varepsilon(k + 2\pi) = \varphi_\varepsilon(k) + 2\pi$. -/
theorem quantizationFlow_add_two_pi {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) {ε : ℝ}
    (hpos : ∀ p : ℝ, 0 < 1 + 2 * ε * deriv (scatteringPhase v J) p) (k : ℝ) :
    quantizationFlow v J ε (k + 2 * Real.pi) = quantizationFlow v J ε k + 2 * Real.pi := by
  refine quantizationFlow_unique hv hpos ?_
  rw [scatteringPhase_periodic v J]; linarith [quantizationFlow_eq hv hpos k]

/-- Fixed-point normalization $\varphi_\varepsilon(0) = 0$. -/
theorem quantizationFlow_zero {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) {ε : ℝ}
    (hpos : ∀ p : ℝ, 0 < 1 + 2 * ε * deriv (scatteringPhase v J) p) :
    quantizationFlow v J ε 0 = 0 :=
  quantizationFlow_unique hv hpos (by simp [scatteringPhase_zero hv])

/-- Fixed-point normalization $\varphi_\varepsilon(\pi) = \pi$. -/
theorem quantizationFlow_pi {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) {ε : ℝ}
    (hpos : ∀ p : ℝ, 0 < 1 + 2 * ε * deriv (scatteringPhase v J) p) :
    quantizationFlow v J ε Real.pi = Real.pi :=
  quantizationFlow_unique hv hpos (by simp [scatteringPhase_pi hv])

/-- Strict monotonicity of `quantizationFlow v J ε`. -/
theorem quantizationFlow_strictMono {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) {ε : ℝ}
    (hpos : ∀ p : ℝ, 0 < 1 + 2 * ε * deriv (scatteringPhase v J) p) :
    StrictMono (quantizationFlow v J ε) := fun _ _ hlt ↦
  (strictMono_quantizationMap hv hpos).lt_iff_lt.mp (by simpa only [quantizationFlow_eq hv hpos])

/-- Invariance of $[0, \pi]$ under `quantizationFlow v J ε`. -/
theorem quantizationFlow_mem_Icc {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) {ε : ℝ}
    (hpos : ∀ p : ℝ, 0 < 1 + 2 * ε * deriv (scatteringPhase v J) p)
    {k : ℝ} (hk : k ∈ Set.Icc 0 Real.pi) :
    quantizationFlow v J ε k ∈ Set.Icc 0 Real.pi :=
  ⟨quantizationFlow_zero hv hpos ▸ (quantizationFlow_strictMono hv hpos).monotone hk.1,
   quantizationFlow_pi hv hpos ▸ (quantizationFlow_strictMono hv hpos).monotone hk.2⟩

/-- Continuity of `quantizationFlow v J ε` on $\mathbb{R}$. -/
theorem quantizationFlow_continuous {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) {ε : ℝ}
    (hpos : ∀ p : ℝ, 0 < 1 + 2 * ε * deriv (scatteringPhase v J) p) :
    Continuous (quantizationFlow v J ε) := by
  rw [continuous_iff_continuousAt]; intro k; rw [Metric.continuousAt_iff]; intro δ hδ
  let Φ : ℝ → ℝ := fun q ↦ q + 2 * ε * scatteringPhase v J q
  have hmono := strictMono_quantizationMap hv hpos
  let p := quantizationFlow v J ε k
  have hp : Φ p = k := quantizationFlow_eq hv hpos k
  refine ⟨min (k - Φ (p - δ)) (Φ (p + δ) - k),
    lt_min (sub_pos.mpr (hp ▸ hmono (by linarith))) (sub_pos.mpr (hp ▸ hmono (by linarith))),
    fun {y} hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hy' := abs_lt.mp hy
  have h1 : Φ (p - δ) < Φ (quantizationFlow v J ε y) := by
    dsimp only [Φ]; rw [quantizationFlow_eq hv hpos]
    linarith [hy'.1, min_le_left (k - Φ (p - δ)) (Φ (p + δ) - k)]
  have h2 : Φ (quantizationFlow v J ε y) < Φ (p + δ) := by
    dsimp only [Φ]; rw [quantizationFlow_eq hv hpos]
    linarith [hy'.2, min_le_right (k - Φ (p - δ)) (Φ (p + δ) - k)]
  exact abs_lt.mpr ⟨by linarith [hmono.lt_iff_lt.mp h1], by linarith [hmono.lt_iff_lt.mp h2]⟩

/-- First derivative of `quantizationFlow` via `HasDerivAt.of_local_left_inverse`. -/
theorem quantizationFlow_deriv {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) {ε : ℝ}
    (hpos : ∀ p : ℝ, 0 < 1 + 2 * ε * deriv (scatteringPhase v J) p) (k : ℝ) :
    HasDerivAt (quantizationFlow v J ε)
      (1 / (1 + 2 * ε * deriv (scatteringPhase v J) (quantizationFlow v J ε k))) k := by
  rw [one_div]
  exact HasDerivAt.of_local_left_inverse (quantizationFlow_continuous hv hpos).continuousAt
    (hasDerivAt_quantizationMap hv ε (quantizationFlow v J ε k)) (hpos _).ne'
    (Filter.Eventually.of_forall (quantizationFlow_eq hv hpos))

/-- Second derivative of `quantizationFlow`. -/
theorem quantizationFlow_second_deriv {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) {ε : ℝ}
    (hpos : ∀ p : ℝ, 0 < 1 + 2 * ε * deriv (scatteringPhase v J) p) (k : ℝ) :
    HasDerivAt (deriv (quantizationFlow v J ε))
      (-(2 * ε * deriv (deriv (scatteringPhase v J)) (quantizationFlow v J ε k) *
        deriv (quantizationFlow v J ε) k /
        (1 + 2 * ε * deriv (scatteringPhase v J) (quantizationFlow v J ε k)) ^ 2)) k := by
  have hderiv_eq : deriv (quantizationFlow v J ε) = fun t : ℝ ↦
      (1 + 2 * ε * deriv (scatteringPhase v J) (quantizationFlow v J ε t))⁻¹ :=
    funext fun t ↦ by rw [(quantizationFlow_deriv hv hpos t).deriv, one_div]
  have hη2 : Differentiable ℝ (deriv (scatteringPhase v J)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_scatteringPhase hv)).2.differentiable (by simp)
  have hφ : HasDerivAt (quantizationFlow v J ε) (deriv (quantizationFlow v J ε) k) k := by
    have h := quantizationFlow_deriv hv hpos k; rwa [← h.deriv] at h
  have hden : HasDerivAt
      (fun t : ℝ ↦ 1 + 2 * ε * deriv (scatteringPhase v J) (quantizationFlow v J ε t))
      (2 * ε * deriv (deriv (scatteringPhase v J)) (quantizationFlow v J ε k) *
        deriv (quantizationFlow v J ε) k) k :=
    (((hη2.differentiableAt (x := quantizationFlow v J ε k)).hasDerivAt.comp k
      hφ).const_mul (2 * ε)).const_add 1 |>.congr_deriv (by ring)
  exact ((hden.inv (hpos _).ne').congr_of_eventuallyEq
    (Filter.Eventually.of_forall (congrFun hderiv_eq))).congr_deriv (by ring)

/-- Smoothness ($C^\infty$) of `quantizationFlow v J ε` on $\mathbb{R}$. -/
theorem contDiff_quantizationFlow {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) {ε : ℝ}
    (hpos : ∀ p : ℝ, 0 < 1 + 2 * ε * deriv (scatteringPhase v J) p) :
    ContDiff ℝ (⊤ : ℕ∞) (quantizationFlow v J ε) := by
  rw [contDiff_infty]
  have hη1 := (contDiff_infty_iff_deriv.mp (contDiff_scatteringPhase hv)).2
  intro n; induction n with
  | zero => exact contDiff_zero.mpr (quantizationFlow_continuous hv hpos)
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun k ↦ (quantizationFlow_deriv hv hpos k).differentiableAt, fun h ↦ by simp at h, ?_⟩
    rw [show deriv (quantizationFlow v J ε) = fun t : ℝ ↦
        (1 + 2 * ε * deriv (scatteringPhase v J) (quantizationFlow v J ε t))⁻¹ from
      funext fun t ↦ by rw [(quantizationFlow_deriv hv hpos t).deriv, one_div]]
    exact (contDiff_const.add (contDiff_const.mul ((hη1.of_le (by simp)).comp ih))).inv
      fun t ↦ (hpos _).ne'

/-! ### 3. Uniform Taylor Expansions (Eq. (4.6)) -/

/-- Joint first-, second-, and third-order uniform Taylor bounds for `quantizationFlow v J ε k`
together with $|2\varepsilon\eta'(p)| \le 1/2$ for $|\varepsilon| \le \varepsilon_0$. -/
theorem exists_quantizationFlow_expansion_bounds {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) :
    ∃ ε₀ K₁ K₂ K₃ : ℝ, 0 < ε₀ ∧ 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ 0 ≤ K₃ ∧
      (∀ ε : ℝ, |ε| ≤ ε₀ → ∀ p : ℝ, |2 * ε * deriv (scatteringPhase v J) p| ≤ 1 / 2) ∧
      (∀ ε : ℝ, |ε| ≤ ε₀ → ∀ k : ℝ,
        |quantizationFlow v J ε k - k| ≤ K₁ * |ε| ∧
        |quantizationFlow v J ε k - k - (-2 * scatteringPhase v J k) * ε| ≤ K₂ * ε ^ 2 ∧
        |quantizationFlow v J ε k - k - (-2 * scatteringPhase v J k * ε +
            4 * scatteringPhase v J k * deriv (scatteringPhase v J) k * ε ^ 2)| ≤
          K₃ * |ε| ^ 3) := by
  obtain ⟨ε₀, hε₀, hhalf⟩ := exists_pos_two_mul_deriv_scatteringPhase_le_half hv
  obtain ⟨B₀, _, hb0⟩ := exists_bound_iteratedDeriv_scatteringPhase hv 0
  obtain ⟨B₁, _, hb1⟩ := exists_bound_iteratedDeriv_scatteringPhase hv 1
  obtain ⟨B₂, _, hb2⟩ := exists_bound_iteratedDeriv_scatteringPhase hv 2
  have hη1 := (contDiff_scatteringPhase hv).differentiable (by simp)
  have hη2 : ContDiff ℝ 2 (scatteringPhase v J) := (contDiff_scatteringPhase hv).of_le (by simp)
  refine ⟨ε₀, 2 * B₀, 2 * B₁ * (2 * B₀), 2 * B₂ * (2 * B₀) ^ 2 + 2 * B₁ * (2 * B₁ * (2 * B₀)),
    hε₀, by positivity, by positivity, by positivity, hhalf, fun ε hε k ↦ ?_⟩
  have hpos : ∀ p : ℝ, 0 < 1 + 2 * ε * deriv (scatteringPhase v J) p := fun p ↦ by
    linarith [(abs_le.mp (hhalf ε hε p)).1]
  set p := quantizationFlow v J ε k
  have hp1 : |p - k| ≤ 2 * B₀ * |ε| := by
    rw [show p - k = -2 * ε * scatteringPhase v J p by linarith [quantizationFlow_eq hv hpos k],
      abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_left (hb0 p) (by positivity)).trans_eq (by ring)
  have hp2 : |p - k - (-2 * scatteringPhase v J k) * ε| ≤ 2 * B₁ * (2 * B₀) * ε ^ 2 := by
    rw [show p - k - (-2 * scatteringPhase v J k) * ε =
        -2 * ε * (scatteringPhase v J p - scatteringPhase v J k) by
          linarith [quantizationFlow_eq hv hpos k],
      abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    calc 2 * |ε| * |scatteringPhase v J p - scatteringPhase v J k|
        ≤ 2 * |ε| * (B₁ * |p - k|) := by gcongr; exact mvt_abs_sub_le hη1 hb1 k p
      _ ≤ 2 * |ε| * (B₁ * (2 * B₀ * |ε|)) := by gcongr
      _ = 2 * B₁ * (2 * B₀) * ε ^ 2 := by rw [← sq_abs ε]; ring
  refine ⟨hp1, hp2, ?_⟩
  rw [show p - k - (-2 * scatteringPhase v J k * ε +
        4 * scatteringPhase v J k * deriv (scatteringPhase v J) k * ε ^ 2) =
      -2 * ε * (scatteringPhase v J p - scatteringPhase v J k -
        deriv (scatteringPhase v J) k * (p - k)) +
      (-2 * ε * deriv (scatteringPhase v J) k) * (p - k - (-2 * scatteringPhase v J k) * ε) by
        linarith [quantizationFlow_eq hv hpos k]]
  have h1 : |-2 * ε * (scatteringPhase v J p - scatteringPhase v J k -
        deriv (scatteringPhase v J) k * (p - k))| ≤ 2 * B₂ * (2 * B₀) ^ 2 * |ε| ^ 3 := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    calc 2 * |ε| * |scatteringPhase v J p - scatteringPhase v J k -
            deriv (scatteringPhase v J) k * (p - k)|
        ≤ 2 * |ε| * (B₂ * |p - k| ^ 2) := by gcongr; exact taylor1_abs_sub_le hη2 hb2 k p
      _ ≤ 2 * |ε| * (B₂ * (2 * B₀ * |ε|) ^ 2) := by gcongr
      _ = 2 * B₂ * (2 * B₀) ^ 2 * |ε| ^ 3 := by ring
  have h2 : |(-2 * ε * deriv (scatteringPhase v J) k) *
        (p - k - (-2 * scatteringPhase v J k) * ε)| ≤
      2 * B₁ * (2 * B₁ * (2 * B₀)) * |ε| ^ 3 := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    calc 2 * |ε| * |deriv (scatteringPhase v J) k| * |p - k - (-2 * scatteringPhase v J k) * ε|
        ≤ 2 * |ε| * B₁ * (2 * B₁ * (2 * B₀) * ε ^ 2) := by gcongr; exact hb1 k
      _ = 2 * B₁ * (2 * B₁ * (2 * B₀)) * |ε| ^ 3 := by rw [← sq_abs ε]; ring
  exact (abs_add_le _ _).trans (by linarith)

/-- Uniform $O(|\varepsilon|^3)$ asymptotic expansion of `quantizationFlow v J ε k`. -/
theorem abs_quantizationFlow_expansion_le {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧ ∀ ε : ℝ, |ε| ≤ ε₀ → ∀ k : ℝ,
      |quantizationFlow v J ε k -
        (k - 2 * scatteringPhase v J k * ε +
          4 * scatteringPhase v J k * deriv (scatteringPhase v J) k * ε ^ 2)| ≤ C * |ε| ^ 3 := by
  obtain ⟨ε₀, _, _, K₃, hε₀, _, _, hK₃, _, hexp⟩ := exists_quantizationFlow_expansion_bounds hv
  refine ⟨ε₀, K₃, hε₀, hK₃, fun ε hε k ↦ ?_⟩
  rw [show quantizationFlow v J ε k - (k - 2 * scatteringPhase v J k * ε +
      4 * scatteringPhase v J k * deriv (scatteringPhase v J) k * ε ^ 2) =
    quantizationFlow v J ε k - k - (-2 * scatteringPhase v J k * ε +
      4 * scatteringPhase v J k * deriv (scatteringPhase v J) k * ε ^ 2) by ring]
  exact (hexp ε hε k).2.2

/-- Uniform $O(M^{-3})$ asymptotic expansion of `quantizedMomentum` (Eq. (4.6)). -/
theorem abs_quantizedMomentum_expansion_le {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) :
    ∃ M₀ : ℕ, ∃ C : ℝ, ∀ M ≥ M₀, ∀ l ∈ Finset.Icc 1 (2 * M),
      |quantizedMomentum v J M l -
        (unperturbedMomentum (2 * M) l -
          2 * scatteringPhase v J (unperturbedMomentum (2 * M) l) / (2 * (M : ℝ) + 1) +
          4 * scatteringPhase v J (unperturbedMomentum (2 * M) l) *
            deriv (scatteringPhase v J) (unperturbedMomentum (2 * M) l) /
            (2 * (M : ℝ) + 1) ^ 2)| ≤ C / (2 * (M : ℝ) + 1) ^ 3 := by
  obtain ⟨ε₀, C, hε₀, _, hexp⟩ := abs_quantizationFlow_expansion_le hv
  refine ⟨max J ⌈ε₀⁻¹⌉₊, C, fun M hM l hl ↦ ?_⟩
  rw [Finset.mem_Icc] at hl
  have hJM : J ≤ M := le_trans (le_max_left _ _) hM
  have hMceil : (⌈ε₀⁻¹⌉₊ : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hM
  have hden : 0 < 2 * (M : ℝ) + 1 := by positivity
  set ε : ℝ := 1 / (2 * (M : ℝ) + 1)
  have hε0 : 0 < ε := by positivity
  have hεle : ε ≤ ε₀ := by
    dsimp [ε]; rw [one_div, inv_le_comm₀ hden hε₀]; exact (Nat.le_ceil _).trans (by linarith)
  have h := hexp ε (by rwa [abs_of_pos hε0]) (unperturbedMomentum (2 * M) l)
  rw [← quantizationFlow_eq_quantizedMomentum hv hJM hl.1 hl.2, abs_of_pos hε0] at h
  have hdiv1 : ∀ a : ℝ, a / (2 * (M : ℝ) + 1) = a * ε := fun a ↦ by
    dsimp [ε]; rw [one_div, div_eq_mul_inv]
  have hdiv2 : ∀ a : ℝ, a / (2 * (M : ℝ) + 1) ^ 2 = a * ε ^ 2 := fun a ↦ by
    dsimp [ε]; rw [one_div, inv_pow, div_eq_mul_inv]
  have hdiv3 : C * ε ^ 3 = C / (2 * (M : ℝ) + 1) ^ 3 := by
    dsimp [ε]; rw [one_div, inv_pow, div_eq_mul_inv]
  rw [hdiv1, hdiv2, ← hdiv3]; exact h

end Papers.arxiv_1404_4325
