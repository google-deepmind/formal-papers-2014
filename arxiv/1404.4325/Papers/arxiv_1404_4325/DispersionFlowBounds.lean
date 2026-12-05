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
public import Papers.arxiv_1404_4325.QuantizationFlow

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Dispersion-Flow Shift and Second-Derivative Taylor Remainder Bounds

Uniform $O(\varepsilon)$ difference bounds for the dispersion shift
$\omega(\varphi_\varepsilon(q)) - \omega(q)$ and uniform $O(\varepsilon^3)$ difference and
second-derivative bounds for the Taylor remainder $W_\varepsilon + \varepsilon D_1 -
\varepsilon^2 D_2$ on $[0, \pi]$, proved under standard Lean axioms.

## Main declarations

- `dispersionFlowFirstTerm`, `dispersionFlowSecondTerm`, `contDiff_dispersionFlowFirstTerm`,
  `contDiff_dispersionFlowSecondTerm`, `deriv_dispersionFlowFirstTerm_zero`,
  `deriv_dispersionFlowFirstTerm_pi`, `deriv_dispersionFlowSecondTerm_zero`,
  `deriv_dispersionFlowSecondTerm_pi`, `exists_bound_second_deriv_dispersionFlowTerms`:
  smooth first- and second-order dispersion-flow coefficients $D_1$ and $D_2$.
- `abs_second_deriv_dispersion_flow_remainder_le`: uniform $O(\varepsilon^3)$ bound on
  $(W_\varepsilon + \varepsilon D_1 - \varepsilon^2 D_2)''$ on $[0, \pi]$.
- `abs_dispersion_flow_shift_sub_le`, `abs_dispersion_flow_remainder_sub_le`: uniform
  $O(\varepsilon |\omega(q) - \omega(k)|)$ and $O(\varepsilon^3 |\omega(q) - \omega(k)|)$
  difference bounds on $[0, \pi]$.

## Source correspondence

Corresponds to Section 4 (Eqs. (4.6)–(4.11), lines 448–477) of
`main.tex` (`arXiv:1404.4325v1`).
-/

public section

noncomputable section

open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_1404_4325

/-! ### 1. Taylor Remainder Helpers and Uniform Approximation Algebra -/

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

private lemma taylor2_abs_sub_le {f : ℝ → ℝ} {B : ℝ} (hf : ContDiff ℝ 3 f)
    (hB : ∀ x : ℝ, |deriv (deriv (deriv f)) x| ≤ B) (x y : ℝ) :
    |f y - f x - deriv f x * (y - x) - deriv (deriv f) x / 2 * (y - x) ^ 2| ≤ B * |y - x| ^ 3 := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hf2 : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have h := abs_le_of_deriv_le_ball
    (g := fun t ↦ f t - f x - deriv f x * (t - x) - deriv (deriv f) x / 2 * (t - x) ^ 2)
    (g' := fun t ↦ deriv f t - deriv f x - deriv (deriv f) x * (t - x))
    (M := B * |y - x| ^ 2) (x := x) (y := y)
    (fun z _ ↦ (((((hf.differentiable (by norm_num)).differentiableAt.hasDerivAt.sub_const _).sub
      (((hasDerivAt_id' z).sub_const x).const_mul _)).sub
      ((((hasDerivAt_id' z).sub_const x).pow 2).const_mul _))).congr_deriv (by norm_num; ring))
    (fun z hz ↦ (taylor1_abs_sub_le hf2 hB x z).trans
      (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by simpa [abs_abs] using hz)) hB0))
    (by ring)
  simpa only [← sq_abs (y - x), mul_assoc, ← pow_succ] using h

private def IsBound (f : ℝ → ℝ) : Prop := ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |f x| ≤ B

private lemma isBound_const (c : ℝ) : IsBound (fun _ ↦ c) := ⟨|c|, abs_nonneg c, fun _ ↦ le_rfl⟩
private lemma isBound_sin : IsBound Real.sin := ⟨1, by positivity, Real.abs_sin_le_one⟩
private lemma isBound_cos : IsBound Real.cos := ⟨1, by positivity, Real.abs_cos_le_one⟩
private lemma isBound_neg {f : ℝ → ℝ} (hf : IsBound f) : IsBound (fun x ↦ -f x) :=
  let ⟨B, hB, h⟩ := hf; ⟨B, hB, fun x ↦ by simpa using h x⟩
private lemma isBound_add {f g : ℝ → ℝ} (hf : IsBound f) (hg : IsBound g) :
    IsBound (fun x ↦ f x + g x) :=
  let ⟨A, hA, ha⟩ := hf; let ⟨B, hB, hb⟩ := hg
  ⟨A + B, add_nonneg hA hB, fun x ↦ (abs_add_le _ _).trans (add_le_add (ha x) (hb x))⟩
private lemma isBound_sub {f g : ℝ → ℝ} (hf : IsBound f) (hg : IsBound g) :
    IsBound (fun x ↦ f x - g x) := by
  simpa only [sub_eq_add_neg] using isBound_add hf (isBound_neg hg)
private lemma isBound_mul {f g : ℝ → ℝ} (hf : IsBound f) (hg : IsBound g) :
    IsBound (fun x ↦ f x * g x) :=
  let ⟨A, hA, ha⟩ := hf; let ⟨B, hB, hb⟩ := hg
  ⟨A * B, mul_nonneg hA hB, fun x ↦ by
    rw [abs_mul]; exact mul_le_mul (ha x) (hb x) (abs_nonneg _) hA⟩
private lemma isBound_div_const {f : ℝ → ℝ} (hf : IsBound f) (c : ℝ) :
    IsBound (fun x ↦ f x / c) := by
  simpa only [div_eq_mul_inv] using isBound_mul hf (isBound_const c⁻¹)
private lemma isBound_pow {f : ℝ → ℝ} (hf : IsBound f) (n : ℕ) : IsBound (fun x ↦ f x ^ n) :=
  let ⟨B, hB, h⟩ := hf
  ⟨B ^ n, pow_nonneg hB n, fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h x) n⟩

private def Approx1 (ε₀ : ℝ) (f : ℝ → ℝ → ℝ) (a₀ a₁ : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Set.Icc 0 ε₀, ∀ k : ℝ, |f ε k - (a₀ k + a₁ k * ε)| ≤ C * ε ^ 2

private def Approx2 (ε₀ : ℝ) (f : ℝ → ℝ → ℝ) (a₀ a₁ a₂ : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Set.Icc 0 ε₀, ∀ k : ℝ,
    |f ε k - (a₀ k + a₁ k * ε + a₂ k * ε ^ 2)| ≤ C * ε ^ 3

private lemma approx2_congr {ε₀ : ℝ} {f : ℝ → ℝ → ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ → ℝ}
    (hf : Approx2 ε₀ f a₀ a₁ a₂) (h0 : ∀ k, a₀ k = b₀ k) (h1 : ∀ k, a₁ k = b₁ k)
    (h2 : ∀ k, a₂ k = b₂ k) : Approx2 ε₀ f b₀ b₁ b₂ := by
  have e0 : a₀ = b₀ := funext h0; have e1 : a₁ = b₁ := funext h1; have e2 : a₂ = b₂ := funext h2
  subst e0 e1 e2; exact hf

private lemma approx1_const_mul {ε₀ : ℝ} (c : ℝ) {f : ℝ → ℝ → ℝ} {a₀ a₁ : ℝ → ℝ}
    (hf : Approx1 ε₀ f a₀ a₁) :
    Approx1 ε₀ (fun ε k ↦ c * f ε k) (fun k ↦ c * a₀ k) (fun k ↦ c * a₁ k) := by
  obtain ⟨C, hC, hfa⟩ := hf
  refine ⟨|c| * C, by positivity, fun ε hε k ↦ ?_⟩
  rw [show c * f ε k - (c * a₀ k + c * a₁ k * ε) = c * (f ε k - (a₀ k + a₁ k * ε)) by ring,
    abs_mul]
  exact (mul_le_mul_of_nonneg_left (hfa ε hε k) (abs_nonneg c)).trans_eq (by ring)

private lemma approx2_const {ε₀ : ℝ} (a₀ : ℝ → ℝ) :
    Approx2 ε₀ (fun _ k ↦ a₀ k) a₀ (fun _ ↦ 0) (fun _ ↦ 0) :=
  ⟨0, le_rfl, fun _ _ k ↦ by simp⟩

private lemma approx2_add {ε₀ : ℝ} {f g : ℝ → ℝ → ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ → ℝ}
    (hf : Approx2 ε₀ f a₀ a₁ a₂) (hg : Approx2 ε₀ g b₀ b₁ b₂) :
    Approx2 ε₀ (fun ε k ↦ f ε k + g ε k) (fun k ↦ a₀ k + b₀ k) (fun k ↦ a₁ k + b₁ k)
      (fun k ↦ a₂ k + b₂ k) := by
  obtain ⟨Cf, hCf, hfa⟩ := hf; obtain ⟨Cg, hCg, hgb⟩ := hg
  refine ⟨Cf + Cg, add_nonneg hCf hCg, fun ε hε k ↦ ?_⟩
  rw [show (f ε k + g ε k) - ((a₀ k + b₀ k) + (a₁ k + b₁ k) * ε + (a₂ k + b₂ k) * ε ^ 2) =
      (f ε k - (a₀ k + a₁ k * ε + a₂ k * ε ^ 2)) +
      (g ε k - (b₀ k + b₁ k * ε + b₂ k * ε ^ 2)) by ring]
  exact (abs_add_le _ _).trans (by linarith [hfa ε hε k, hgb ε hε k])

private lemma approx2_sub {ε₀ : ℝ} {f g : ℝ → ℝ → ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ → ℝ}
    (hf : Approx2 ε₀ f a₀ a₁ a₂) (hg : Approx2 ε₀ g b₀ b₁ b₂) :
    Approx2 ε₀ (fun ε k ↦ f ε k - g ε k) (fun k ↦ a₀ k - b₀ k) (fun k ↦ a₁ k - b₁ k)
      (fun k ↦ a₂ k - b₂ k) := by
  obtain ⟨Cf, hCf, hfa⟩ := hf; obtain ⟨Cg, hCg, hgb⟩ := hg
  refine ⟨Cf + Cg, add_nonneg hCf hCg, fun ε hε k ↦ ?_⟩
  rw [show (f ε k - g ε k) - ((a₀ k - b₀ k) + (a₁ k - b₁ k) * ε + (a₂ k - b₂ k) * ε ^ 2) =
      (f ε k - (a₀ k + a₁ k * ε + a₂ k * ε ^ 2)) -
      (g ε k - (b₀ k + b₁ k * ε + b₂ k * ε ^ 2)) by ring]
  exact (abs_sub _ _).trans (by linarith [hfa ε hε k, hgb ε hε k])

private lemma approx2_const_mul {ε₀ : ℝ} (c : ℝ) {f : ℝ → ℝ → ℝ} {a₀ a₁ a₂ : ℝ → ℝ}
    (hf : Approx2 ε₀ f a₀ a₁ a₂) :
    Approx2 ε₀ (fun ε k ↦ c * f ε k) (fun k ↦ c * a₀ k) (fun k ↦ c * a₁ k)
      (fun k ↦ c * a₂ k) := by
  obtain ⟨C, hC, hfa⟩ := hf
  refine ⟨|c| * C, by positivity, fun ε hε k ↦ ?_⟩
  rw [show c * f ε k - (c * a₀ k + c * a₁ k * ε + c * a₂ k * ε ^ 2) =
      c * (f ε k - (a₀ k + a₁ k * ε + a₂ k * ε ^ 2)) by ring, abs_mul]
  exact (mul_le_mul_of_nonneg_left (hfa ε hε k) (abs_nonneg c)).trans_eq (by ring)

private lemma approx2_of_eps_mul_approx1 {ε₀ : ℝ} {f : ℝ → ℝ → ℝ} {a₀ a₁ : ℝ → ℝ}
    (hf : Approx1 ε₀ f a₀ a₁) :
    Approx2 ε₀ (fun ε k ↦ ε * f ε k) (fun _ ↦ 0) a₀ a₁ := by
  obtain ⟨C, hC, hfa⟩ := hf
  refine ⟨C, hC, fun ε hε k ↦ ?_⟩
  rw [show ε * f ε k - (0 + a₀ k * ε + a₁ k * ε ^ 2) = ε * (f ε k - (a₀ k + a₁ k * ε)) by ring,
    abs_mul, abs_of_nonneg hε.1]
  exact (mul_le_mul_of_nonneg_left (hfa ε hε k) hε.1).trans_eq (by ring)

private lemma approx1_mul {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) {f g : ℝ → ℝ → ℝ} {a₀ a₁ b₀ b₁ : ℝ → ℝ}
    (hf : Approx1 ε₀ f a₀ a₁) (hg : Approx1 ε₀ g b₀ b₁)
    (ha0 : IsBound a₀) (ha1 : IsBound a₁) (hb0 : IsBound b₀) (hb1 : IsBound b₁) :
    Approx1 ε₀ (fun ε k ↦ f ε k * g ε k) (fun k ↦ a₀ k * b₀ k)
      (fun k ↦ a₀ k * b₁ k + a₁ k * b₀ k) := by
  obtain ⟨Ca, hCa, ha⟩ := hf; obtain ⟨Cb, hCb, hb⟩ := hg
  obtain ⟨A₀, hA0, ha0b⟩ := ha0; obtain ⟨A₁, hA1, ha1b⟩ := ha1
  obtain ⟨B₀, hB0, hb0b⟩ := hb0; obtain ⟨B₁, hB1, hb1b⟩ := hb1
  let Mf := A₀ + A₁ * ε₀ + Ca * ε₀ ^ 2
  let Mg := B₀ + B₁ * ε₀
  have hMf : 0 ≤ Mf := by dsimp [Mf]; positivity
  have hMg : 0 ≤ Mg := by dsimp [Mg]; positivity
  refine ⟨Mf * Cb + Ca * Mg + A₁ * B₁, by positivity, fun ε hε k ↦ ?_⟩
  have hε2 : ε ^ 2 ≤ ε₀ ^ 2 := pow_le_pow_left₀ hε.1 hε.2 2
  have ha_lin : |a₀ k + a₁ k * ε| ≤ A₀ + A₁ * ε₀ :=
    (abs_add_le _ _).trans (add_le_add (ha0b k)
      (by rw [abs_mul, abs_of_nonneg hε.1]; exact mul_le_mul (ha1b k) hε.2 hε.1 hA1))
  have hf_bd : |f ε k| ≤ Mf := by
    calc |f ε k| = |(a₀ k + a₁ k * ε) + (f ε k - (a₀ k + a₁ k * ε))| := by congr 1; ring
      _ ≤ |a₀ k + a₁ k * ε| + |f ε k - (a₀ k + a₁ k * ε)| := abs_add_le _ _
      _ ≤ (A₀ + A₁ * ε₀) + Ca * ε ^ 2 := add_le_add ha_lin (ha ε hε k)
      _ ≤ Mf := by dsimp [Mf]; gcongr
  have hg_lin : |b₀ k + b₁ k * ε| ≤ Mg :=
    (abs_add_le _ _).trans (add_le_add (hb0b k)
      (by rw [abs_mul, abs_of_nonneg hε.1]; exact mul_le_mul (hb1b k) hε.2 hε.1 hB1))
  rw [show f ε k * g ε k - (a₀ k * b₀ k + (a₀ k * b₁ k + a₁ k * b₀ k) * ε) =
      f ε k * (g ε k - (b₀ k + b₁ k * ε)) + (f ε k - (a₀ k + a₁ k * ε)) * (b₀ k + b₁ k * ε) +
      (a₁ k * b₁ k) * ε ^ 2 by ring]
  have h1 : |f ε k * (g ε k - (b₀ k + b₁ k * ε))| ≤ Mf * Cb * ε ^ 2 := by
    rw [abs_mul]; exact (mul_le_mul hf_bd (hb ε hε k) (abs_nonneg _) hMf).trans_eq (by ring)
  have h2 : |(f ε k - (a₀ k + a₁ k * ε)) * (b₀ k + b₁ k * ε)| ≤ Ca * Mg * ε ^ 2 := by
    rw [abs_mul]
    exact (mul_le_mul (ha ε hε k) hg_lin (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h3 : |(a₁ k * b₁ k) * ε ^ 2| ≤ A₁ * B₁ * ε ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (ha1b k) (hb1b k) (abs_nonneg _) hA1) (sq_nonneg ε)
  exact ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)).trans_eq (by ring)

private lemma approx2_mul {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) {f g : ℝ → ℝ → ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ → ℝ}
    (hf : Approx2 ε₀ f a₀ a₁ a₂) (hg : Approx2 ε₀ g b₀ b₁ b₂)
    (ha0 : IsBound a₀) (ha1 : IsBound a₁) (ha2 : IsBound a₂)
    (hb0 : IsBound b₀) (hb1 : IsBound b₁) (hb2 : IsBound b₂) :
    Approx2 ε₀ (fun ε k ↦ f ε k * g ε k) (fun k ↦ a₀ k * b₀ k)
      (fun k ↦ a₀ k * b₁ k + a₁ k * b₀ k)
      (fun k ↦ a₀ k * b₂ k + a₁ k * b₁ k + a₂ k * b₀ k) := by
  obtain ⟨Ca, hCa, ha⟩ := hf; obtain ⟨Cb, hCb, hb⟩ := hg
  obtain ⟨A₀, hA0, ha0b⟩ := ha0; obtain ⟨A₁, hA1, ha1b⟩ := ha1; obtain ⟨A₂, hA2, ha2b⟩ := ha2
  obtain ⟨B₀, hB0, hb0b⟩ := hb0; obtain ⟨B₁, hB1, hb1b⟩ := hb1; obtain ⟨B₂, hB2, hb2b⟩ := hb2
  let Mf := A₀ + A₁ * ε₀ + A₂ * ε₀ ^ 2 + Ca * ε₀ ^ 3
  let Mg := B₀ + B₁ * ε₀ + B₂ * ε₀ ^ 2
  have hMf : 0 ≤ Mf := by dsimp [Mf]; positivity
  have hMg : 0 ≤ Mg := by dsimp [Mg]; positivity
  refine ⟨Mf * Cb + Ca * Mg + (A₁ * B₂ + A₂ * B₁) + A₂ * B₂ * ε₀, by positivity, fun ε hε k ↦ ?_⟩
  have hε0' : 0 ≤ ε := hε.1
  have hε2 : ε ^ 2 ≤ ε₀ ^ 2 := pow_le_pow_left₀ hε.1 hε.2 2
  have hε3 : ε ^ 3 ≤ ε₀ ^ 3 := pow_le_pow_left₀ hε.1 hε.2 3
  have ha_lin : |a₀ k + a₁ k * ε + a₂ k * ε ^ 2| ≤ A₀ + A₁ * ε₀ + A₂ * ε₀ ^ 2 :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (ha0b k)
      (by rw [abs_mul, abs_of_nonneg hε.1]; exact mul_le_mul (ha1b k) hε.2 hε.1 hA1)))
      (by rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
          exact mul_le_mul (ha2b k) hε2 (sq_nonneg ε) hA2))
  have hf_bd : |f ε k| ≤ Mf := by
    calc |f ε k| = |(a₀ k + a₁ k * ε + a₂ k * ε ^ 2) +
            (f ε k - (a₀ k + a₁ k * ε + a₂ k * ε ^ 2))| := by congr 1; ring
      _ ≤ |a₀ k + a₁ k * ε + a₂ k * ε ^ 2| +
            |f ε k - (a₀ k + a₁ k * ε + a₂ k * ε ^ 2)| := abs_add_le _ _
      _ ≤ (A₀ + A₁ * ε₀ + A₂ * ε₀ ^ 2) + Ca * ε ^ 3 := add_le_add ha_lin (ha ε hε k)
      _ ≤ Mf := by dsimp [Mf]; gcongr
  have hg_lin : |b₀ k + b₁ k * ε + b₂ k * ε ^ 2| ≤ Mg :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hb0b k)
      (by rw [abs_mul, abs_of_nonneg hε.1]; exact mul_le_mul (hb1b k) hε.2 hε.1 hB1)))
      (by rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
          exact mul_le_mul (hb2b k) hε2 (sq_nonneg ε) hB2))
  rw [show f ε k * g ε k - (a₀ k * b₀ k + (a₀ k * b₁ k + a₁ k * b₀ k) * ε +
        (a₀ k * b₂ k + a₁ k * b₁ k + a₂ k * b₀ k) * ε ^ 2) =
      f ε k * (g ε k - (b₀ k + b₁ k * ε + b₂ k * ε ^ 2)) +
      (f ε k - (a₀ k + a₁ k * ε + a₂ k * ε ^ 2)) * (b₀ k + b₁ k * ε + b₂ k * ε ^ 2) +
      ((a₁ k * b₂ k + a₂ k * b₁ k) + a₂ k * b₂ k * ε) * ε ^ 3 by ring]
  have h1 : |f ε k * (g ε k - (b₀ k + b₁ k * ε + b₂ k * ε ^ 2))| ≤ Mf * Cb * ε ^ 3 := by
    rw [abs_mul]; exact (mul_le_mul hf_bd (hb ε hε k) (abs_nonneg _) hMf).trans_eq (by ring)
  have h2 : |(f ε k - (a₀ k + a₁ k * ε + a₂ k * ε ^ 2)) *
        (b₀ k + b₁ k * ε + b₂ k * ε ^ 2)| ≤ Ca * Mg * ε ^ 3 := by
    rw [abs_mul]
    exact (mul_le_mul (ha ε hε k) hg_lin (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h3 : |((a₁ k * b₂ k + a₂ k * b₁ k) + a₂ k * b₂ k * ε) * ε ^ 3| ≤
      ((A₁ * B₂ + A₂ * B₁) + A₂ * B₂ * ε₀) * ε ^ 3 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hε.1 3)]
    refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) (pow_nonneg hε.1 3)
    · rw [abs_mul]; exact mul_le_mul (ha1b k) (hb2b k) (abs_nonneg _) hA1
    · rw [abs_mul]; exact mul_le_mul (ha2b k) (hb1b k) (abs_nonneg _) hA2
    · rw [abs_mul, abs_mul, abs_of_nonneg hε.1]
      exact mul_le_mul (mul_le_mul (ha2b k) (hb2b k) (abs_nonneg _) hA2) hε.2 hε.1
        (mul_nonneg hA2 hB2)
  exact ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)).trans_eq (by ring)

private lemma approx1_comp {ε₀ K₁ K₂ : ℝ} (hK2 : 0 ≤ K₂) {φ : ℝ → ℝ → ℝ} {d₁ f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hb1 : IsBound (deriv f)) (hb2 : IsBound (deriv (deriv f)))
    (hp1 : ∀ ε ∈ Set.Icc 0 ε₀, ∀ k, |φ ε k - k| ≤ K₁ * ε)
    (hp2 : ∀ ε ∈ Set.Icc 0 ε₀, ∀ k, |φ ε k - k - d₁ k * ε| ≤ K₂ * ε ^ 2) :
    Approx1 ε₀ (fun ε k ↦ f (φ ε k)) f (fun k ↦ deriv f k * d₁ k) := by
  obtain ⟨B₁, hB₁, hf1⟩ := hb1; obtain ⟨B₂, hB₂, hf2⟩ := hb2
  refine ⟨B₂ * K₁ ^ 2 + B₁ * K₂, by positivity, fun ε hε k ↦ ?_⟩
  have h1 : |f (φ ε k) - f k - deriv f k * (φ ε k - k)| ≤ B₂ * K₁ ^ 2 * ε ^ 2 := by
    have hsq : |φ ε k - k| ^ 2 ≤ K₁ ^ 2 * ε ^ 2 :=
      (pow_le_pow_left₀ (abs_nonneg _) (hp1 ε hε k) 2).trans_eq (by ring)
    exact (taylor1_abs_sub_le hf hf2 k (φ ε k)).trans
      ((mul_le_mul_of_nonneg_left hsq hB₂).trans_eq (by ring))
  have h2 : |deriv f k * (φ ε k - k - d₁ k * ε)| ≤ B₁ * K₂ * ε ^ 2 := by
    rw [abs_mul]; exact (mul_le_mul (hf1 k) (hp2 ε hε k) (abs_nonneg _) hB₁).trans_eq (by ring)
  rw [show f (φ ε k) - (f k + deriv f k * d₁ k * ε) =
      (f (φ ε k) - f k - deriv f k * (φ ε k - k)) + deriv f k * (φ ε k - k - d₁ k * ε) by ring]
  exact (abs_add_le _ _).trans (by linarith)

private lemma approx2_comp {ε₀ K₁ K₂ K₃ : ℝ} (hK1 : 0 ≤ K₁) (hK2 : 0 ≤ K₂) (hK3 : 0 ≤ K₃)
    {φ : ℝ → ℝ → ℝ} {d₁ d₂ f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    (hb1 : IsBound (deriv f)) (hb2 : IsBound (deriv (deriv f)))
    (hb3 : IsBound (deriv (deriv (deriv f)))) (hd1 : IsBound d₁)
    (hp1 : ∀ ε ∈ Set.Icc 0 ε₀, ∀ k, |φ ε k - k| ≤ K₁ * ε)
    (hp2 : ∀ ε ∈ Set.Icc 0 ε₀, ∀ k, |φ ε k - k - d₁ k * ε| ≤ K₂ * ε ^ 2)
    (hp3 : ∀ ε ∈ Set.Icc 0 ε₀, ∀ k, |φ ε k - k - (d₁ k * ε + d₂ k * ε ^ 2)| ≤ K₃ * ε ^ 3) :
    Approx2 ε₀ (fun ε k ↦ f (φ ε k)) f (fun k ↦ deriv f k * d₁ k)
      (fun k ↦ deriv f k * d₂ k + deriv (deriv f) k / 2 * d₁ k ^ 2) := by
  obtain ⟨B₁, hB₁, hf1⟩ := hb1; obtain ⟨B₂, hB₂, hf2⟩ := hb2
  obtain ⟨B₃, hB₃, hf3⟩ := hb3; obtain ⟨D₁, hD₁, hd1b⟩ := hd1
  refine ⟨B₃ * K₁ ^ 3 + B₁ * K₃ + (B₂ / 2) * K₂ * (K₁ + D₁), by positivity, fun ε hε k ↦ ?_⟩
  have h1 : |f (φ ε k) - f k - deriv f k * (φ ε k - k) -
        deriv (deriv f) k / 2 * (φ ε k - k) ^ 2| ≤ B₃ * K₁ ^ 3 * ε ^ 3 := by
    have hcube : |φ ε k - k| ^ 3 ≤ K₁ ^ 3 * ε ^ 3 :=
      (pow_le_pow_left₀ (abs_nonneg _) (hp1 ε hε k) 3).trans_eq (by ring)
    exact (taylor2_abs_sub_le hf hf3 k (φ ε k)).trans
      ((mul_le_mul_of_nonneg_left hcube hB₃).trans_eq (by ring))
  have h2 : |deriv f k * (φ ε k - k - (d₁ k * ε + d₂ k * ε ^ 2))| ≤ B₁ * K₃ * ε ^ 3 := by
    rw [abs_mul]; exact (mul_le_mul (hf1 k) (hp3 ε hε k) (abs_nonneg _) hB₁).trans_eq (by ring)
  have hsum : |φ ε k - k + d₁ k * ε| ≤ (K₁ + D₁) * ε := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hε.1]
    exact (add_le_add (hp1 ε hε k) (mul_le_mul_of_nonneg_right (hd1b k) hε.1)).trans_eq (by ring)
  have hsq : |(φ ε k - k) ^ 2 - (d₁ k * ε) ^ 2| ≤ K₂ * (K₁ + D₁) * ε ^ 3 := by
    rw [show (φ ε k - k) ^ 2 - (d₁ k * ε) ^ 2 =
        (φ ε k - k - d₁ k * ε) * (φ ε k - k + d₁ k * ε) by ring, abs_mul]
    exact (mul_le_mul (hp2 ε hε k) hsum (abs_nonneg _)
      (le_trans (abs_nonneg _) (hp2 ε hε k))).trans_eq (by ring)
  have h3 : |(deriv (deriv f) k / 2) * ((φ ε k - k) ^ 2 - (d₁ k * ε) ^ 2)| ≤
      (B₂ / 2) * K₂ * (K₁ + D₁) * ε ^ 3 := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    exact (mul_le_mul (div_le_div_of_nonneg_right (hf2 k) (by positivity)) hsq (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  rw [show f (φ ε k) - (f k + deriv f k * d₁ k * ε +
        (deriv f k * d₂ k + deriv (deriv f) k / 2 * d₁ k ^ 2) * ε ^ 2) =
      (f (φ ε k) - f k - deriv f k * (φ ε k - k) - deriv (deriv f) k / 2 * (φ ε k - k) ^ 2) +
      deriv f k * (φ ε k - k - (d₁ k * ε + d₂ k * ε ^ 2)) +
      (deriv (deriv f) k / 2) * ((φ ε k - k) ^ 2 - (d₁ k * ε) ^ 2) by ring]
  exact ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)).trans_eq (by ring)

private lemma approx_inv_poly {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) {u : ℝ → ℝ → ℝ} {u₁ u₂ : ℝ → ℝ}
    (hu2 : Approx2 ε₀ u (fun _ ↦ 0) u₁ u₂) (hu1b : IsBound u₁) (hu2b : IsBound u₂)
    (hu_le : ∃ U : ℝ, 0 ≤ U ∧ ∀ ε ∈ Set.Icc 0 ε₀, ∀ k, |u ε k| ≤ U * ε)
    (hu_half : ∀ ε ∈ Set.Icc 0 ε₀, ∀ k, |u ε k| ≤ 1 / 2) :
    Approx2 ε₀ (fun ε k ↦ (1 + u ε k)⁻¹ ^ 2) (fun _ ↦ 1) (fun k ↦ -2 * u₁ k)
        (fun k ↦ -2 * u₂ k + 3 * u₁ k ^ 2) ∧
      Approx1 ε₀ (fun ε k ↦ (1 + u ε k)⁻¹ ^ 3) (fun _ ↦ 1) (fun k ↦ -3 * u₁ k) := by
  obtain ⟨U, hU, huU⟩ := hu_le
  have hsq : Approx2 ε₀ (fun ε k ↦ u ε k * u ε k) (fun _ ↦ 0) (fun _ ↦ 0) (fun k ↦ u₁ k ^ 2) :=
    approx2_congr (approx2_mul hε₀ hu2 hu2 (isBound_const 0) hu1b hu2b (isBound_const 0) hu1b hu2b)
      (fun _ ↦ by ring) (fun _ ↦ by ring) (fun _ ↦ by ring)
  have hpoly2 : Approx2 ε₀ (fun ε k ↦ 1 - 2 * u ε k + 3 * (u ε k * u ε k))
      (fun _ ↦ 1) (fun k ↦ -2 * u₁ k) (fun k ↦ -2 * u₂ k + 3 * u₁ k ^ 2) :=
    approx2_congr (approx2_add (approx2_sub (approx2_const (fun _ ↦ (1 : ℝ)))
      (approx2_const_mul 2 hu2)) (approx2_const_mul 3 hsq))
      (fun _ ↦ by ring) (fun _ ↦ by ring) (fun _ ↦ by ring)
  obtain ⟨Cp2, hCp2, hp2⟩ := hpoly2
  have hinv2 : Approx2 ε₀ (fun ε k ↦ (1 + u ε k)⁻¹ ^ 2) (fun _ ↦ 1) (fun k ↦ -2 * u₁ k)
      (fun k ↦ -2 * u₂ k + 3 * u₁ k ^ 2) := by
    refine ⟨22 * U ^ 3 + Cp2, by positivity, fun ε hε k ↦ ?_⟩
    have hε0' : 0 ≤ ε := hε.1
    have h1u : 1 / 2 ≤ 1 + u ε k := by linarith [(abs_le.mp (hu_half ε hε k)).1]
    have hrem : |(1 + u ε k)⁻¹ ^ 2 - (1 - 2 * u ε k + 3 * u ε k ^ 2)| ≤ 22 * U ^ 3 * ε ^ 3 := by
      have hne : 1 + u ε k ≠ 0 := by linarith
      rw [show (1 + u ε k)⁻¹ ^ 2 - (1 - 2 * u ε k + 3 * u ε k ^ 2) =
          -(u ε k ^ 3 * (4 + 3 * u ε k)) / (1 + u ε k) ^ 2 by field_simp [hne]; ring,
        abs_div, abs_neg, abs_mul, abs_pow, abs_of_nonneg (sq_nonneg (1 + u ε k))]
      have hnum : |4 + 3 * u ε k| ≤ 11 / 2 := (abs_add_le _ _).trans (by
        rw [abs_mul, abs_of_pos (by positivity)]; norm_num; linarith [hu_half ε hε k])
      calc |u ε k| ^ 3 * |4 + 3 * u ε k| / (1 + u ε k) ^ 2
          ≤ (U * ε) ^ 3 * (11 / 2) / (1 / 2) ^ 2 :=
            div_le_div₀ (by positivity) (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _)
              (huU ε hε k) 3) hnum (abs_nonneg _) (by positivity)) (by positivity) (by nlinarith)
        _ = 22 * U ^ 3 * ε ^ 3 := by ring
    rw [show (1 + u ε k)⁻¹ ^ 2 - (1 + -2 * u₁ k * ε + (-2 * u₂ k + 3 * u₁ k ^ 2) * ε ^ 2) =
        ((1 + u ε k)⁻¹ ^ 2 - (1 - 2 * u ε k + 3 * u ε k ^ 2)) +
        ((1 - 2 * u ε k + 3 * (u ε k * u ε k)) -
          (1 + -2 * u₁ k * ε + (-2 * u₂ k + 3 * u₁ k ^ 2) * ε ^ 2)) by ring]
    exact (abs_add_le _ _).trans (by linarith [hp2 ε hε k])
  obtain ⟨Cu, hCu, hu2_err⟩ := hu2
  obtain ⟨U₁, hU₁, hu1_bd⟩ := hu1b; obtain ⟨U₂, hU₂, hu2_bd⟩ := hu2b
  refine ⟨hinv2, 86 * U ^ 2 + 3 * (U₂ + Cu * ε₀), by positivity, fun ε hε k ↦ ?_⟩
  have h1u : 1 / 2 ≤ 1 + u ε k := by linarith [(abs_le.mp (hu_half ε hε k)).1]
  have hrem : |(1 + u ε k)⁻¹ ^ 3 - (1 - 3 * u ε k)| ≤ 86 * U ^ 2 * ε ^ 2 := by
    have hne : 1 + u ε k ≠ 0 := by linarith
    have hpos3 : 0 < (1 + u ε k) ^ 3 := pow_pos (by linarith) 3
    rw [show (1 + u ε k)⁻¹ ^ 3 - (1 - 3 * u ε k) =
        u ε k ^ 2 * (6 + 8 * u ε k + 3 * u ε k ^ 2) / (1 + u ε k) ^ 3 by
          field_simp [hne]; ring,
      abs_div, abs_mul, abs_pow, abs_of_pos hpos3]
    have hnum : |6 + 8 * u ε k + 3 * u ε k ^ 2| ≤ 43 / 4 := by
      have h1 : |6 + 8 * u ε k| ≤ 10 := (abs_add_le _ _).trans
        (by rw [abs_mul]; norm_num; linarith [hu_half ε hε k])
      have h2 : |3 * u ε k ^ 2| ≤ 3 / 4 := by
        rw [abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < 3)]
        calc 3 * |u ε k| ^ 2 ≤ 3 * (1 / 2) ^ 2 := by gcongr; exact hu_half ε hε k
          _ = 3 / 4 := by norm_num
      exact (abs_add_le _ _).trans (by linarith)
    calc |u ε k| ^ 2 * |6 + 8 * u ε k + 3 * u ε k ^ 2| / (1 + u ε k) ^ 3
        ≤ (U * ε) ^ 2 * (43 / 4) / (1 / 2) ^ 3 :=
          div_le_div₀ (by positivity) (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _)
            (huU ε hε k) 2) hnum (abs_nonneg _) (by positivity)) (by positivity)
            (pow_le_pow_left₀ (by positivity) h1u 3)
      _ = 86 * U ^ 2 * ε ^ 2 := by ring
  have hu_lin : |u ε k - u₁ k * ε| ≤ (U₂ + Cu * ε₀) * ε ^ 2 := by
    rw [show u ε k - u₁ k * ε = (u ε k - (0 + u₁ k * ε + u₂ k * ε ^ 2)) + u₂ k * ε ^ 2 by ring]
    refine (abs_add_le _ _).trans ?_
    have h2 : |u₂ k * ε ^ 2| ≤ U₂ * ε ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
      exact mul_le_mul_of_nonneg_right (hu2_bd k) (sq_nonneg ε)
    have h1 : |u ε k - (0 + u₁ k * ε + u₂ k * ε ^ 2)| ≤ Cu * ε₀ * ε ^ 2 := by
      calc |u ε k - (0 + u₁ k * ε + u₂ k * ε ^ 2)| ≤ Cu * ε ^ 3 := hu2_err ε hε k
        _ = Cu * ε * ε ^ 2 := by ring
        _ ≤ Cu * ε₀ * ε ^ 2 := by gcongr; exact hε.2
    linarith
  rw [show (1 + u ε k)⁻¹ ^ 3 - (1 + -3 * u₁ k * ε) =
      ((1 + u ε k)⁻¹ ^ 3 - (1 - 3 * u ε k)) - 3 * (u ε k - u₁ k * ε) by ring]
  exact (abs_sub _ _).trans (by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3)]; linarith)

/-! ### 2. Dispersion-Flow Coefficients $D_1, D_2$ and Uniform Remainder Bounds -/

private abbrev flowW (v : ℕ → ℝ) (J : ℕ) (ε t : ℝ) : ℝ :=
  realDispersion (quantizationFlow v J ε t) - realDispersion t

/-- First-order dispersion-flow coefficient $D_1(t) = 2\omega'(t)\eta(t)$. -/
def dispersionFlowFirstTerm (v : ℕ → ℝ) (J : ℕ) (t : ℝ) : ℝ :=
  2 * (2 * Real.sin t) * scatteringPhase v J t

/-- Definitional formula for `dispersionFlowFirstTerm`. -/
theorem dispersionFlowFirstTerm_def (v : ℕ → ℝ) (J : ℕ) :
    dispersionFlowFirstTerm v J = fun t ↦ 2 * (2 * Real.sin t) * scatteringPhase v J t := by rfl

/-- Evaluation formula for `dispersionFlowFirstTerm`. -/
@[simp, grind =]
theorem dispersionFlowFirstTerm_apply (v : ℕ → ℝ) (J : ℕ) (t : ℝ) :
    dispersionFlowFirstTerm v J t = 2 * (2 * Real.sin t) * scatteringPhase v J t := by rfl

/-- Second-order dispersion-flow coefficient $D_2(t) = 2(\omega'\eta^2)'(t)$. -/
def dispersionFlowSecondTerm (v : ℕ → ℝ) (J : ℕ) (t : ℝ) : ℝ :=
  2 * deriv (fun s : ℝ ↦ (2 * Real.sin s) * scatteringPhase v J s ^ 2) t

/-- Definitional formula for `dispersionFlowSecondTerm`. -/
theorem dispersionFlowSecondTerm_def (v : ℕ → ℝ) (J : ℕ) :
    dispersionFlowSecondTerm v J =
      fun t ↦ 2 * deriv (fun s : ℝ ↦ (2 * Real.sin s) * scatteringPhase v J s ^ 2) t := by rfl

/-- Evaluation formula for `dispersionFlowSecondTerm`. -/
@[simp, grind =]
theorem dispersionFlowSecondTerm_apply (v : ℕ → ℝ) (J : ℕ) (t : ℝ) :
    dispersionFlowSecondTerm v J t =
      2 * deriv (fun s : ℝ ↦ (2 * Real.sin s) * scatteringPhase v J s ^ 2) t := by rfl

private lemma flowD2_eq {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) :
    dispersionFlowSecondTerm v J = fun t : ℝ ↦ 4 * Real.cos t * scatteringPhase v J t ^ 2 +
      8 * Real.sin t * scatteringPhase v J t * deriv (scatteringPhase v J) t := by
  ext t
  have hd := ((contDiff_scatteringPhase hv).differentiable (by simp)).differentiableAt (x := t)
  have hsq : HasDerivAt (fun s : ℝ ↦ scatteringPhase v J s ^ 2)
      (2 * scatteringPhase v J t * deriv (scatteringPhase v J) t) t :=
    (hd.hasDerivAt.fun_pow 2).congr_deriv (by norm_num)
  have h : HasDerivAt (fun s : ℝ ↦ (2 * Real.sin s) * scatteringPhase v J s ^ 2)
      (2 * Real.cos t * scatteringPhase v J t ^ 2 +
        4 * Real.sin t * scatteringPhase v J t * deriv (scatteringPhase v J) t) t :=
    (((Real.hasDerivAt_sin t).const_mul 2).fun_mul hsq).congr_deriv (by ring)
  rw [dispersionFlowSecondTerm_apply, h.deriv]; ring

/-- Smoothness ($C^\infty$) of `dispersionFlowFirstTerm v J`. -/
theorem contDiff_dispersionFlowFirstTerm {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) :
    ContDiff ℝ (⊤ : ℕ∞) (dispersionFlowFirstTerm v J) := by
  rw [dispersionFlowFirstTerm_def]
  exact (contDiff_const.mul (contDiff_const.mul Real.contDiff_sin)).mul
    (contDiff_scatteringPhase hv)

/-- Smoothness ($C^\infty$) of `dispersionFlowSecondTerm v J`. -/
theorem contDiff_dispersionFlowSecondTerm {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) :
    ContDiff ℝ (⊤ : ℕ∞) (dispersionFlowSecondTerm v J) := by
  have hη := contDiff_scatteringPhase hv
  rw [flowD2_eq hv]
  exact ((contDiff_const.mul Real.contDiff_cos).mul (hη.pow 2)).add
    (((contDiff_const.mul Real.contDiff_sin).mul hη).mul (contDiff_infty_iff_deriv.mp hη).2)

private lemma deriv_D1_D2_eq {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) (t : ℝ) :
    deriv (dispersionFlowFirstTerm v J) t = 4 * Real.cos t * scatteringPhase v J t +
      4 * Real.sin t * deriv (scatteringPhase v J) t ∧
    deriv (dispersionFlowSecondTerm v J) t = -4 * Real.sin t * scatteringPhase v J t ^ 2 +
      16 * Real.cos t * scatteringPhase v J t * deriv (scatteringPhase v J) t +
      8 * Real.sin t * (deriv (scatteringPhase v J) t ^ 2 +
        scatteringPhase v J t * deriv (deriv (scatteringPhase v J)) t) := by
  have hη0 := (contDiff_scatteringPhase hv).differentiable (by simp)
  have hη1 := (contDiff_infty_iff_deriv.mp (contDiff_scatteringPhase hv)).2.differentiable (by simp)
  have hd1 : HasDerivAt (fun s : ℝ ↦ 4 * Real.sin s * scatteringPhase v J s)
      (4 * Real.cos t * scatteringPhase v J t + 4 * Real.sin t * deriv (scatteringPhase v J) t) t :=
    (((Real.hasDerivAt_sin t).const_mul 4).fun_mul
      (hη0.differentiableAt (x := t)).hasDerivAt).congr_deriv (by ring)
  have hsq : HasDerivAt (fun s : ℝ ↦ scatteringPhase v J s ^ 2)
      (2 * scatteringPhase v J t * deriv (scatteringPhase v J) t) t :=
    ((hη0.differentiableAt (x := t)).hasDerivAt.fun_pow 2).congr_deriv (by norm_num)
  have hd2 : HasDerivAt (fun s : ℝ ↦ 4 * Real.cos s * scatteringPhase v J s ^ 2 +
      8 * Real.sin s * scatteringPhase v J s * deriv (scatteringPhase v J) s)
      (-4 * Real.sin t * scatteringPhase v J t ^ 2 +
        16 * Real.cos t * scatteringPhase v J t * deriv (scatteringPhase v J) t +
        8 * Real.sin t * (deriv (scatteringPhase v J) t ^ 2 +
          scatteringPhase v J t * deriv (deriv (scatteringPhase v J)) t)) t :=
    ((((Real.hasDerivAt_cos t).const_mul 4).fun_mul hsq).fun_add
      ((((Real.hasDerivAt_sin t).const_mul 8).fun_mul (hη0.differentiableAt (x := t)).hasDerivAt
        ).fun_mul (hη1.differentiableAt (x := t)).hasDerivAt)).congr_deriv (by ring)
  exact ⟨by rw [show dispersionFlowFirstTerm v J = fun s ↦ 4 * Real.sin s * scatteringPhase v J s
      from funext fun s ↦ by rw [dispersionFlowFirstTerm_apply]; ring, hd1.deriv],
    by rw [flowD2_eq hv, hd2.deriv]⟩

/-- Vanishing of `deriv (dispersionFlowFirstTerm v J)` at the endpoints $0$ and $\pi$. -/
theorem deriv_dispersionFlowFirstTerm_endpoints {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) :
    deriv (dispersionFlowFirstTerm v J) 0 = 0 ∧
      deriv (dispersionFlowFirstTerm v J) Real.pi = 0 :=
  ⟨by rw [(deriv_D1_D2_eq hv 0).1]; simp [scatteringPhase_zero hv],
   by rw [(deriv_D1_D2_eq hv Real.pi).1]; simp [scatteringPhase_pi hv]⟩

/-- Vanishing of `deriv (dispersionFlowSecondTerm v J)` at the endpoints $0$ and $\pi$. -/
theorem deriv_dispersionFlowSecondTerm_endpoints {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) :
    deriv (dispersionFlowSecondTerm v J) 0 = 0 ∧
      deriv (dispersionFlowSecondTerm v J) Real.pi = 0 :=
  ⟨by rw [(deriv_D1_D2_eq hv 0).2]; simp [scatteringPhase_zero hv],
   by rw [(deriv_D1_D2_eq hv Real.pi).2]; simp [scatteringPhase_pi hv]⟩

private lemma second_deriv_D1_D2_eq {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) (k : ℝ) :
    deriv (deriv (dispersionFlowFirstTerm v J)) k = -4 * Real.sin k * scatteringPhase v J k +
      8 * Real.cos k * deriv (scatteringPhase v J) k +
      4 * Real.sin k * deriv (deriv (scatteringPhase v J)) k ∧
    deriv (deriv (dispersionFlowSecondTerm v J)) k = -4 * Real.cos k * scatteringPhase v J k ^ 2 -
      24 * Real.sin k * scatteringPhase v J k * deriv (scatteringPhase v J) k +
      24 * Real.cos k * deriv (scatteringPhase v J) k ^ 2 +
      24 * Real.cos k * scatteringPhase v J k * deriv (deriv (scatteringPhase v J)) k +
      24 * Real.sin k * deriv (scatteringPhase v J) k * deriv (deriv (scatteringPhase v J)) k +
      8 * Real.sin k * scatteringPhase v J k * deriv (deriv (deriv (scatteringPhase v J))) k := by
  have hη0c := contDiff_scatteringPhase hv
  have hη1c := (contDiff_infty_iff_deriv.mp hη0c).2
  have hη0 := hη0c.differentiable (by simp)
  have hη1 := hη1c.differentiable (by simp)
  have hη2 := (contDiff_infty_iff_deriv.mp hη1c).2.differentiable (by simp)
  have hs1 : HasDerivAt (fun t : ℝ ↦ 4 * Real.cos t * scatteringPhase v J t +
      4 * Real.sin t * deriv (scatteringPhase v J) t)
      (-4 * Real.sin k * scatteringPhase v J k + 8 * Real.cos k * deriv (scatteringPhase v J) k +
        4 * Real.sin k * deriv (deriv (scatteringPhase v J)) k) k :=
    ((((Real.hasDerivAt_cos k).const_mul 4).fun_mul
      (hη0.differentiableAt (x := k)).hasDerivAt).fun_add
      (((Real.hasDerivAt_sin k).const_mul 4).fun_mul
        (hη1.differentiableAt (x := k)).hasDerivAt)).congr_deriv (by ring)
  have hsq0 : HasDerivAt (fun s : ℝ ↦ scatteringPhase v J s ^ 2)
      (2 * scatteringPhase v J k * deriv (scatteringPhase v J) k) k :=
    ((hη0.differentiableAt (x := k)).hasDerivAt.fun_pow 2).congr_deriv (by norm_num)
  have hsq1 : HasDerivAt (fun s : ℝ ↦ deriv (scatteringPhase v J) s ^ 2)
      (2 * deriv (scatteringPhase v J) k * deriv (deriv (scatteringPhase v J)) k) k :=
    ((hη1.differentiableAt (x := k)).hasDerivAt.fun_pow 2).congr_deriv (by norm_num)
  have hs2 : HasDerivAt (fun t : ℝ ↦ -4 * Real.sin t * scatteringPhase v J t ^ 2 +
      16 * Real.cos t * scatteringPhase v J t * deriv (scatteringPhase v J) t +
      8 * Real.sin t * (deriv (scatteringPhase v J) t ^ 2 +
        scatteringPhase v J t * deriv (deriv (scatteringPhase v J)) t))
      (-4 * Real.cos k * scatteringPhase v J k ^ 2 -
        24 * Real.sin k * scatteringPhase v J k * deriv (scatteringPhase v J) k +
        24 * Real.cos k * deriv (scatteringPhase v J) k ^ 2 +
        24 * Real.cos k * scatteringPhase v J k * deriv (deriv (scatteringPhase v J)) k +
        24 * Real.sin k * deriv (scatteringPhase v J) k * deriv (deriv (scatteringPhase v J)) k +
        8 * Real.sin k * scatteringPhase v J k *
          deriv (deriv (deriv (scatteringPhase v J))) k) k :=
    (((((Real.hasDerivAt_sin k).const_mul (-4)).fun_mul hsq0).fun_add
      ((((Real.hasDerivAt_cos k).const_mul 16).fun_mul
        (hη0.differentiableAt (x := k)).hasDerivAt).fun_mul
        (hη1.differentiableAt (x := k)).hasDerivAt)).fun_add
      (((Real.hasDerivAt_sin k).const_mul 8).fun_mul
        (hsq1.fun_add ((hη0.differentiableAt (x := k)).hasDerivAt.fun_mul
          (hη2.differentiableAt (x := k)).hasDerivAt)))).congr_deriv (by ring)
  exact ⟨by
      rw [show deriv (dispersionFlowFirstTerm v J) = _ from
        funext fun t ↦ (deriv_D1_D2_eq hv t).1, hs1.deriv],
    by
      rw [show deriv (dispersionFlowSecondTerm v J) = _ from
        funext fun t ↦ (deriv_D1_D2_eq hv t).2, hs2.deriv]⟩

/-- Uniform global bounds on the second derivatives of `dispersionFlowFirstTerm v J` and
`dispersionFlowSecondTerm v J`. -/
theorem exists_bound_second_deriv_dispersionFlowTerms {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) :
    ∃ B₁ B₂ : ℝ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
      (∀ t : ℝ, |deriv (deriv (dispersionFlowFirstTerm v J)) t| ≤ B₁) ∧
      (∀ t : ℝ, |deriv (deriv (dispersionFlowSecondTerm v J)) t| ≤ B₂) := by
  have hb0 : IsBound (scatteringPhase v J) := exists_bound_iteratedDeriv_scatteringPhase hv 0
  have hb1 : IsBound (deriv (scatteringPhase v J)) :=
    exists_bound_iteratedDeriv_scatteringPhase hv 1
  have hb2 : IsBound (deriv (deriv (scatteringPhase v J))) :=
    exists_bound_iteratedDeriv_scatteringPhase hv 2
  have hb3 : IsBound (deriv (deriv (deriv (scatteringPhase v J)))) :=
    exists_bound_iteratedDeriv_scatteringPhase hv 3
  have h1 : IsBound (deriv (deriv (dispersionFlowFirstTerm v J))) := by
    rw [show deriv (deriv (dispersionFlowFirstTerm v J)) = _ from
      funext fun k ↦ (second_deriv_D1_D2_eq hv k).1]
    exact isBound_add (isBound_add (isBound_mul (isBound_mul (isBound_const (-4)) isBound_sin) hb0)
      (isBound_mul (isBound_mul (isBound_const 8) isBound_cos) hb1))
      (isBound_mul (isBound_mul (isBound_const 4) isBound_sin) hb2)
  have h2 : IsBound (deriv (deriv (dispersionFlowSecondTerm v J))) := by
    rw [show deriv (deriv (dispersionFlowSecondTerm v J)) = _ from
      funext fun k ↦ (second_deriv_D1_D2_eq hv k).2]
    exact isBound_add (isBound_add (isBound_add (isBound_add (isBound_sub
      (isBound_mul (isBound_mul (isBound_const (-4)) isBound_cos) (isBound_pow hb0 2))
      (isBound_mul (isBound_mul (isBound_mul (isBound_const 24) isBound_sin) hb0) hb1))
      (isBound_mul (isBound_mul (isBound_const 24) isBound_cos) (isBound_pow hb1 2)))
      (isBound_mul (isBound_mul (isBound_mul (isBound_const 24) isBound_cos) hb0) hb2))
      (isBound_mul (isBound_mul (isBound_mul (isBound_const 24) isBound_sin) hb1) hb2))
      (isBound_mul (isBound_mul (isBound_mul (isBound_const 8) isBound_sin) hb0) hb3)
  obtain ⟨B₁, hB₁, hb1'⟩ := h1; obtain ⟨B₂, hB₂, hb2'⟩ := h2
  exact ⟨B₁, B₂, hB₁, hB₂, hb1', hb2'⟩

private lemma second_deriv_W {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) {ε : ℝ}
    (hpos : ∀ p : ℝ, 0 < 1 + 2 * ε * deriv (scatteringPhase v J) p) (k : ℝ) :
    deriv (deriv (flowW v J ε)) k =
      2 * Real.cos (quantizationFlow v J ε k) *
          (1 + 2 * ε * deriv (scatteringPhase v J) (quantizationFlow v J ε k))⁻¹ ^ 2 -
        2 * ε * (2 * Real.sin (quantizationFlow v J ε k) *
          deriv (deriv (scatteringPhase v J)) (quantizationFlow v J ε k) *
          (1 + 2 * ε * deriv (scatteringPhase v J) (quantizationFlow v J ε k))⁻¹ ^ 3) -
        2 * Real.cos k := by
  have h1 : ∀ t, HasDerivAt (flowW v J ε)
      (2 * Real.sin (quantizationFlow v J ε t) /
        (1 + 2 * ε * deriv (scatteringPhase v J) (quantizationFlow v J ε t)) - 2 * Real.sin t) t :=
    fun t ↦ (((hasDerivAt_realDispersion _).comp t (quantizationFlow_deriv hv hpos t)).sub
      (hasDerivAt_realDispersion t)).congr_deriv (by ring)
  have hη2 := (contDiff_infty_iff_deriv.mp (contDiff_scatteringPhase hv)).2.differentiable (by simp)
  have hφ := quantizationFlow_deriv hv hpos k
  have hnum := ((Real.hasDerivAt_sin (quantizationFlow v J ε k)).comp k hφ).const_mul 2
  have hden := (((hη2.differentiableAt (x := quantizationFlow v J ε k)).hasDerivAt.comp k
    hφ).const_mul (2 * ε)).const_add 1
  let dW := ((2 * (Real.cos (quantizationFlow v J ε k) *
      (1 / (1 + 2 * ε * deriv (scatteringPhase v J) (quantizationFlow v J ε k)))) *
      (1 + 2 * ε * (deriv (scatteringPhase v J) ∘ quantizationFlow v J ε) k) -
    2 * (Real.sin ∘ quantizationFlow v J ε) k * (2 * ε * (deriv (deriv (scatteringPhase v J))
      (quantizationFlow v J ε k) * (1 / (1 + 2 * ε * deriv (scatteringPhase v J)
        (quantizationFlow v J ε k)))))) / (1 + 2 * ε *
      (deriv (scatteringPhase v J) ∘ quantizationFlow v J ε) k) ^ 2 - 2 * Real.cos k)
  have hsub : HasDerivAt (fun t ↦ 2 * Real.sin (quantizationFlow v J ε t) /
      (1 + 2 * ε * deriv (scatteringPhase v J) (quantizationFlow v J ε t)) - 2 * Real.sin t)
      dW k := (hnum.fun_div hden (hpos _).ne').fun_sub ((Real.hasDerivAt_sin k).const_mul 2)
  rw [show deriv (flowW v J ε) = _ from funext fun t ↦ (h1 t).deriv, hsub.deriv]
  have hne : 1 + 2 * ε * deriv (scatteringPhase v J) (quantizationFlow v J ε k) ≠ 0 := (hpos _).ne'
  dsimp [dW, Function.comp_def]; field_simp [hne]

private lemma deriv_linear_comb {f₁ f₂ f₃ : ℝ → ℝ} (c₁ c₂ : ℝ)
    (h₁ : Differentiable ℝ f₁) (h₂ : Differentiable ℝ f₂) (h₃ : Differentiable ℝ f₃) (k : ℝ) :
    deriv (fun t : ℝ ↦ f₁ t + c₁ * f₂ t - c₂ * f₃ t) k =
      deriv f₁ k + c₁ * deriv f₂ k - c₂ * deriv f₃ k :=
  ((((h₁.differentiableAt (x := k)).hasDerivAt.fun_add
    ((h₂.differentiableAt (x := k)).hasDerivAt.const_mul c₁)).fun_sub
    ((h₃.differentiableAt (x := k)).hasDerivAt.const_mul c₂)).congr_deriv (by ring)).deriv

private lemma second_deriv_linear_comb {f₁ f₂ f₃ : ℝ → ℝ} (c₁ c₂ : ℝ)
    (h₁ : ContDiff ℝ 2 f₁) (h₂ : ContDiff ℝ 2 f₂) (h₃ : ContDiff ℝ 2 f₃) (k : ℝ) :
    deriv (deriv (fun t : ℝ ↦ f₁ t + c₁ * f₂ t - c₂ * f₃ t)) k =
      deriv (deriv f₁) k + c₁ * deriv (deriv f₂) k - c₂ * deriv (deriv f₃) k := by
  have hfun : deriv (fun t : ℝ ↦ f₁ t + c₁ * f₂ t - c₂ * f₃ t) =
      fun t : ℝ ↦ deriv f₁ t + c₁ * deriv f₂ t - c₂ * deriv f₃ t := funext fun t ↦
    deriv_linear_comb c₁ c₂ (h₁.differentiable (by norm_num)) (h₂.differentiable (by norm_num))
      (h₃.differentiable (by norm_num)) t
  have hd := ((h₁.differentiable_deriv_two.differentiableAt (x := k)).hasDerivAt.fun_add
    ((h₂.differentiable_deriv_two.differentiableAt (x := k)).hasDerivAt.const_mul c₁)).fun_sub
    ((h₃.differentiable_deriv_two.differentiableAt (x := k)).hasDerivAt.const_mul c₂)
  rw [hfun, hd.deriv]

/-- Uniform $O(\varepsilon^3)$ bound on the second derivative of the dispersion-flow Taylor
remainder $W_\varepsilon + \varepsilon D_1 - \varepsilon^2 D_2$ on $[0, \pi]$. -/
theorem abs_second_deriv_dispersion_flow_remainder_le {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧ ∀ ε ∈ Set.Icc 0 ε₀, ∀ k ∈ Set.Icc 0 Real.pi,
      |deriv (deriv (fun t : ℝ ↦
        (realDispersion (quantizationFlow v J ε t) - realDispersion t) +
          ε * (2 * (2 * Real.sin t) * scatteringPhase v J t) -
          ε ^ 2 * (2 * deriv (fun s : ℝ ↦ (2 * Real.sin s) * scatteringPhase v J s ^ 2) t)))
        k| ≤ C * ε ^ 3 := by
  obtain ⟨ε₀, K₁, K₂, K₃, hε₀, hK₁, hK₂, hK₃, hhalf, hexp⟩ :=
    exists_quantizationFlow_expansion_bounds hv
  have hbη0 : IsBound (scatteringPhase v J) := exists_bound_iteratedDeriv_scatteringPhase hv 0
  have hbη1 : IsBound (deriv (scatteringPhase v J)) :=
    exists_bound_iteratedDeriv_scatteringPhase hv 1
  have hbη2 : IsBound (deriv (deriv (scatteringPhase v J))) :=
    exists_bound_iteratedDeriv_scatteringPhase hv 2
  have hbη3 : IsBound (deriv (deriv (deriv (scatteringPhase v J)))) :=
    exists_bound_iteratedDeriv_scatteringPhase hv 3
  have hbη4 : IsBound (deriv (deriv (deriv (deriv (scatteringPhase v J))))) :=
    exists_bound_iteratedDeriv_scatteringPhase hv 4
  have hη1c : ContDiff ℝ 2 (deriv (scatteringPhase v J)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_scatteringPhase hv)).2.of_le (by simp)
  have hη2c : ContDiff ℝ 2 (deriv (deriv (scatteringPhase v J))) :=
    (contDiff_infty_iff_deriv.mp
      (contDiff_infty_iff_deriv.mp (contDiff_scatteringPhase hv)).2).2.of_le (by simp)
  have hcos1 : deriv Real.cos = fun s ↦ -Real.sin s := funext fun s ↦ (Real.hasDerivAt_cos s).deriv
  have hcos2 : deriv (deriv Real.cos) = fun s ↦ -Real.cos s :=
    hcos1 ▸ funext fun s ↦ (Real.hasDerivAt_sin s).neg.deriv
  have hcos3 : deriv (deriv (deriv Real.cos)) = Real.sin :=
    hcos2 ▸ funext fun s ↦ ((Real.hasDerivAt_cos s).neg.congr_deriv (by ring)).deriv
  have hsin1 : deriv Real.sin = Real.cos := funext fun s ↦ (Real.hasDerivAt_sin s).deriv
  have hsin2 : deriv (deriv Real.sin) = fun s ↦ -Real.sin s :=
    hsin1 ▸ funext fun s ↦ (Real.hasDerivAt_cos s).deriv
  have hbc1 : IsBound (deriv Real.cos) := by rw [hcos1]; exact isBound_neg isBound_sin
  have hbc2 : IsBound (deriv (deriv Real.cos)) := by rw [hcos2]; exact isBound_neg isBound_cos
  have hbc3 : IsBound (deriv (deriv (deriv Real.cos))) := by rw [hcos3]; exact isBound_sin
  have hbs1 : IsBound (deriv Real.sin) := by rw [hsin1]; exact isBound_cos
  have hbs2 : IsBound (deriv (deriv Real.sin)) := by rw [hsin2]; exact isBound_neg isBound_sin
  have hp1 : ∀ ε ∈ Set.Icc 0 ε₀, ∀ k, |quantizationFlow v J ε k - k| ≤ K₁ * ε := fun ε hε k ↦ by
    have h := (hexp ε (by rw [abs_of_nonneg hε.1]; exact hε.2) k).1
    rwa [abs_of_nonneg hε.1] at h
  have hp2 : ∀ ε ∈ Set.Icc 0 ε₀, ∀ k,
      |quantizationFlow v J ε k - k - (-2 * scatteringPhase v J k) * ε| ≤ K₂ * ε ^ 2 :=
    fun ε hε k ↦ (hexp ε (by rw [abs_of_nonneg hε.1]; exact hε.2) k).2.1
  have hp3 : ∀ ε ∈ Set.Icc 0 ε₀, ∀ k,
      |quantizationFlow v J ε k - k - (-2 * scatteringPhase v J k * ε +
        4 * scatteringPhase v J k * deriv (scatteringPhase v J) k * ε ^ 2)| ≤ K₃ * ε ^ 3 :=
    fun ε hε k ↦ by
      have h := (hexp ε (by rw [abs_of_nonneg hε.1]; exact hε.2) k).2.2
      rwa [abs_of_nonneg hε.1] at h
  have hd1b : IsBound (fun k ↦ -2 * scatteringPhase v J k) := isBound_mul (isBound_const (-2)) hbη0
  have hcos := approx2_const_mul 2 (approx2_comp hK₁ hK₂ hK₃ (f := Real.cos) Real.contDiff_cos
    hbc1 hbc2 hbc3 hd1b hp1 hp2 hp3)
  have hη1 := approx1_comp hK₂ (f := deriv (scatteringPhase v J)) hη1c hbη2 hbη3 hp1 hp2
  have hu : Approx2 ε₀ (fun ε k ↦ 2 * ε * deriv (scatteringPhase v J) (quantizationFlow v J ε k))
      (fun _ ↦ 0) (fun k ↦ 2 * deriv (scatteringPhase v J) k)
      (fun k ↦ 2 * (deriv (deriv (scatteringPhase v J)) k * (-2 * scatteringPhase v J k))) := by
    simpa only [mul_assoc, mul_zero] using approx2_const_mul 2 (approx2_of_eps_mul_approx1 hη1)
  have h2B1 : ∃ U, 0 ≤ U ∧ ∀ ε ∈ Set.Icc 0 ε₀, ∀ k,
      |2 * ε * deriv (scatteringPhase v J) (quantizationFlow v J ε k)| ≤ U * ε := by
    obtain ⟨B₁, hB₁, hb1⟩ := hbη1
    exact ⟨2 * B₁, by positivity, fun ε hε k ↦ by
      have hε0' : 0 ≤ ε := hε.1
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_nonneg hε.1]
      exact (mul_le_mul_of_nonneg_left (hb1 _) (by positivity)).trans_eq (by ring)⟩
  have hu1b : IsBound (fun k ↦ 2 * deriv (scatteringPhase v J) k) :=
    isBound_mul (isBound_const 2) hbη1
  have hu2b : IsBound (fun k ↦ 2 * (deriv (deriv (scatteringPhase v J)) k *
      (-2 * scatteringPhase v J k))) :=
    isBound_mul (isBound_const 2) (isBound_mul hbη2 hd1b)
  obtain ⟨hu2, hu3⟩ := approx_inv_poly hε₀.le hu hu1b hu2b h2B1
    fun ε hε k ↦ hhalf ε (by rw [abs_of_nonneg hε.1]; exact hε.2) _
  have hprod1 := approx2_mul hε₀.le hcos hu2 (isBound_mul (isBound_const 2) isBound_cos)
    (isBound_mul (isBound_const 2) (isBound_mul hbc1 hd1b))
    (isBound_mul (isBound_const 2) (isBound_add
      (isBound_mul hbc1 (isBound_mul (isBound_mul (isBound_const 4) hbη0) hbη1))
      (isBound_mul (isBound_div_const hbc2 2) (isBound_pow hd1b 2))))
    (isBound_const 1) (isBound_mul (isBound_const (-2)) hu1b)
    (isBound_add (isBound_mul (isBound_const (-2)) hu2b)
      (isBound_mul (isBound_const 3) (isBound_pow hu1b 2)))
  have hsin := approx1_const_mul 2 (approx1_comp hK₂ (f := Real.sin) Real.contDiff_sin
    hbs1 hbs2 hp1 hp2)
  have hη2 := approx1_comp hK₂ (f := deriv (deriv (scatteringPhase v J))) hη2c hbη3 hbη4 hp1 hp2
  have hsη := approx1_mul hε₀.le hsin hη2 (isBound_mul (isBound_const 2) isBound_sin)
    (isBound_mul (isBound_const 2) (isBound_mul hbs1 hd1b)) hbη2 (isBound_mul hbη3 hd1b)
  have hsηu := approx1_mul hε₀.le hsη hu3
    (isBound_mul (isBound_mul (isBound_const 2) isBound_sin) hbη2)
    (isBound_add (isBound_mul (isBound_mul (isBound_const 2) isBound_sin) (isBound_mul hbη3 hd1b))
      (isBound_mul (isBound_mul (isBound_const 2) (isBound_mul hbs1 hd1b)) hbη2))
    (isBound_const 1) (isBound_mul (isBound_const (-3)) hu1b)
  have hprod2 := approx2_const_mul 2 (approx2_of_eps_mul_approx1 hsηu)
  rw [show (fun ε k ↦ 2 * (ε * (2 * Real.sin (quantizationFlow v J ε k) *
        deriv (deriv (scatteringPhase v J)) (quantizationFlow v J ε k) *
        (1 + 2 * ε * deriv (scatteringPhase v J) (quantizationFlow v J ε k))⁻¹ ^ 3))) =
      fun ε k ↦ 2 * ε * (2 * Real.sin (quantizationFlow v J ε k) *
        deriv (deriv (scatteringPhase v J)) (quantizationFlow v J ε k) *
        (1 + 2 * ε * deriv (scatteringPhase v J) (quantizationFlow v J ε k))⁻¹ ^ 3) from
      funext₂ fun _ _ ↦ (mul_assoc _ _ _).symm] at hprod2
  have hW_id : Approx2 ε₀
      (fun ε k ↦ 2 * Real.cos (quantizationFlow v J ε k) *
          (1 + 2 * ε * deriv (scatteringPhase v J) (quantizationFlow v J ε k))⁻¹ ^ 2 -
        2 * ε * (2 * Real.sin (quantizationFlow v J ε k) *
          deriv (deriv (scatteringPhase v J)) (quantizationFlow v J ε k) *
          (1 + 2 * ε * deriv (scatteringPhase v J) (quantizationFlow v J ε k))⁻¹ ^ 3) -
        2 * Real.cos k)
      (fun _ ↦ 0) (fun k ↦ -deriv (deriv (dispersionFlowFirstTerm v J)) k)
      (fun k ↦ deriv (deriv (dispersionFlowSecondTerm v J)) k) :=
    approx2_congr (approx2_sub (approx2_sub hprod1 hprod2) (approx2_const (fun k ↦ 2 * Real.cos k)))
      (fun _ ↦ by ring) (fun k ↦ by rw [(second_deriv_D1_D2_eq hv k).1, hcos1]; ring)
      (fun k ↦ by rw [(second_deriv_D1_D2_eq hv k).2, hcos2, hcos1, hsin1]; ring)
  obtain ⟨C, hC, hW_bd⟩ := hW_id
  refine ⟨ε₀, C, hε₀, hC, fun ε hε k _ ↦ ?_⟩
  have hpos : ∀ p : ℝ, 0 < 1 + 2 * ε * deriv (scatteringPhase v J) p := fun p ↦ by
    linarith [(abs_le.mp (hhalf ε (by rw [abs_of_nonneg hε.1]; exact hε.2) p)).1]
  have hW_c : ContDiff ℝ 2 (flowW v J ε) :=
    ((contDiff_realDispersion.comp (contDiff_quantizationFlow hv hpos)).sub
      contDiff_realDispersion).of_le (by simp)
  change |deriv (deriv (fun t ↦ flowW v J ε t + ε * dispersionFlowFirstTerm v J t -
      ε ^ 2 * dispersionFlowSecondTerm v J t)) k| ≤ _
  rw [second_deriv_linear_comb ε (ε ^ 2) hW_c
      ((contDiff_dispersionFlowFirstTerm hv).of_le (by simp))
      ((contDiff_dispersionFlowSecondTerm hv).of_le (by simp)) k,
    second_deriv_W hv hpos k]
  calc |2 * Real.cos (quantizationFlow v J ε k) *
          (1 + 2 * ε * deriv (scatteringPhase v J) (quantizationFlow v J ε k))⁻¹ ^ 2 -
        2 * ε * (2 * Real.sin (quantizationFlow v J ε k) *
          deriv (deriv (scatteringPhase v J)) (quantizationFlow v J ε k) *
          (1 + 2 * ε * deriv (scatteringPhase v J) (quantizationFlow v J ε k))⁻¹ ^ 3) -
        2 * Real.cos k + ε * deriv (deriv (dispersionFlowFirstTerm v J)) k -
          ε ^ 2 * deriv (deriv (dispersionFlowSecondTerm v J)) k|
      = |(fun ε k ↦ 2 * Real.cos (quantizationFlow v J ε k) *
            (1 + 2 * ε * deriv (scatteringPhase v J) (quantizationFlow v J ε k))⁻¹ ^ 2 -
          2 * ε * (2 * Real.sin (quantizationFlow v J ε k) *
            deriv (deriv (scatteringPhase v J)) (quantizationFlow v J ε k) *
            (1 + 2 * ε * deriv (scatteringPhase v J) (quantizationFlow v J ε k))⁻¹ ^ 3) -
          2 * Real.cos k) ε k -
          ((fun _ ↦ 0) k + (fun k ↦ -deriv (deriv (dispersionFlowFirstTerm v J)) k) k * ε +
            (fun k ↦ deriv (deriv (dispersionFlowSecondTerm v J)) k) k * ε ^ 2)| := by
          congr 1; ring
    _ ≤ C * ε ^ 3 := hW_bd ε hε k

private lemma flowW_regularity {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J)
    {ε : ℝ} (hpos : ∀ p : ℝ, 0 < 1 + 2 * ε * deriv (scatteringPhase v J) p) :
    ContDiff ℝ 2 (flowW v J ε) ∧ deriv (flowW v J ε) 0 = 0 ∧ deriv (flowW v J ε) Real.pi = 0 := by
  have hW_c : ContDiff ℝ 2 (flowW v J ε) :=
    ((contDiff_realDispersion.comp (contDiff_quantizationFlow hv hpos)).sub
      contDiff_realDispersion).of_le (by simp)
  have hW_d : ∀ t, HasDerivAt (flowW v J ε)
      (2 * Real.sin (quantizationFlow v J ε t) /
        (1 + 2 * ε * deriv (scatteringPhase v J) (quantizationFlow v J ε t)) - 2 * Real.sin t) t :=
    fun t ↦ (((hasDerivAt_realDispersion _).comp t (quantizationFlow_deriv hv hpos t)).sub
      (hasDerivAt_realDispersion t)).congr_deriv (by ring)
  exact ⟨hW_c,
    by rw [(hW_d 0).deriv, quantizationFlow_zero hv hpos]; simp,
    by rw [(hW_d Real.pi).deriv, quantizationFlow_pi hv hpos]; simp⟩

/-- Uniform $O(\varepsilon)$ difference bound on the dispersion flow shift
$W_\varepsilon(q) - W_\varepsilon(k)$ across $[0, \pi]$. -/
theorem abs_dispersion_flow_shift_sub_le {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧ ∀ ε ∈ Set.Icc 0 ε₀, ∀ q ∈ Set.Icc 0 Real.pi,
      ∀ k ∈ Set.Icc 0 Real.pi,
        |(realDispersion (quantizationFlow v J ε q) - realDispersion q) -
          (realDispersion (quantizationFlow v J ε k) - realDispersion k)| ≤
          C * ε * |realDispersion q - realDispersion k| := by
  obtain ⟨ε₀, C_R, hε₀, hCR, hR⟩ := abs_second_deriv_dispersion_flow_remainder_le hv
  obtain ⟨B₁, B₂, hB₁, hB₂, hD1, hD2⟩ := exists_bound_second_deriv_dispersionFlowTerms hv
  obtain ⟨ε₁, hε₁, hhalf⟩ := exists_pos_two_mul_deriv_scatteringPhase_le_half hv
  let εStar := min ε₀ ε₁
  let B_W := C_R * εStar ^ 2 + B₁ + εStar * B₂
  refine ⟨εStar, (Real.pi / 4) * B_W, lt_min hε₀ hε₁, by positivity, fun ε hε q hq k hk ↦ ?_⟩
  have hpos : ∀ p : ℝ, 0 < 1 + 2 * ε * deriv (scatteringPhase v J) p := fun p ↦ by
    linarith [(abs_le.mp
      (hhalf ε (by rw [abs_of_nonneg hε.1]; exact hε.2.trans (min_le_right _ _)) p)).1]
  have hreg := flowW_regularity hv hpos
  have hB_W : ∀ t ∈ Set.Icc 0 Real.pi, |deriv (deriv (flowW v J ε)) t| ≤ B_W * ε := fun t ht ↦ by
    have hcomb := second_deriv_linear_comb ε (ε ^ 2) hreg.1
      ((contDiff_dispersionFlowFirstTerm hv).of_le (by simp))
      ((contDiff_dispersionFlowSecondTerm hv).of_le (by simp)) t
    simp only [dispersionFlowFirstTerm_apply, dispersionFlowSecondTerm_apply] at hcomb
    have hR' := hR ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ t ht
    rw [hcomb] at hR'
    have h1 : |ε * deriv (deriv (dispersionFlowFirstTerm v J)) t| ≤ B₁ * ε := by
      rw [abs_mul, abs_of_nonneg hε.1]
      exact (mul_le_mul_of_nonneg_left (hD1 t) hε.1).trans_eq (by ring)
    have h2 : |ε ^ 2 * deriv (deriv (dispersionFlowSecondTerm v J)) t| ≤ εStar * B₂ * ε := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
      calc ε ^ 2 * |deriv (deriv (dispersionFlowSecondTerm v J)) t| ≤ ε ^ 2 * B₂ :=
            mul_le_mul_of_nonneg_left (hD2 t) (sq_nonneg ε)
        _ = ε * (B₂ * ε) := by ring
        _ ≤ εStar * (B₂ * ε) := mul_le_mul_of_nonneg_right hε.2 (mul_nonneg hB₂ hε.1)
        _ = εStar * B₂ * ε := by ring
    have hR'' : |deriv (deriv (flowW v J ε)) t +
        ε * deriv (deriv (dispersionFlowFirstTerm v J)) t -
        ε ^ 2 * deriv (deriv (dispersionFlowSecondTerm v J)) t| ≤ C_R * εStar ^ 2 * ε :=
      hR'.trans (by
        calc C_R * ε ^ 3 = ε ^ 2 * (C_R * ε) := by ring
          _ ≤ εStar ^ 2 * (C_R * ε) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε.1 hε.2 2) (mul_nonneg hCR hε.1)
          _ = C_R * εStar ^ 2 * ε := by ring)
    rw [show deriv (deriv (flowW v J ε)) t =
        (deriv (deriv (flowW v J ε)) t + ε * deriv (deriv (dispersionFlowFirstTerm v J)) t -
          ε ^ 2 * deriv (deriv (dispersionFlowSecondTerm v J)) t) -
        ε * deriv (deriv (dispersionFlowFirstTerm v J)) t +
        ε ^ 2 * deriv (deriv (dispersionFlowSecondTerm v J)) t by ring]
    exact ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hR'' h1))
      h2)).trans_eq (by dsimp [B_W]; ring)
  exact (abs_sub_le_mul_abs_realDispersion_sub hreg.1 hreg.2.1 hreg.2.2 hB_W hq hk).trans_eq
    (by ring)

/-- Uniform $O(\varepsilon^3)$ difference bound on the dispersion-flow Taylor remainder across
$[0, \pi]$. -/
theorem abs_dispersion_flow_remainder_sub_le {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧ ∀ ε ∈ Set.Icc 0 ε₀, ∀ q ∈ Set.Icc 0 Real.pi,
      ∀ k ∈ Set.Icc 0 Real.pi,
        |((realDispersion (quantizationFlow v J ε q) - realDispersion q) +
            ε * (2 * (2 * Real.sin q) * scatteringPhase v J q) -
            ε ^ 2 * (2 * deriv (fun s : ℝ ↦ (2 * Real.sin s) * scatteringPhase v J s ^ 2) q)) -
          ((realDispersion (quantizationFlow v J ε k) - realDispersion k) +
            ε * (2 * (2 * Real.sin k) * scatteringPhase v J k) -
            ε ^ 2 * (2 * deriv (fun s : ℝ ↦ (2 * Real.sin s) * scatteringPhase v J s ^ 2) k))| ≤
          C * ε ^ 3 * |realDispersion q - realDispersion k| := by
  obtain ⟨ε₀, C_R, hε₀, hCR, hR⟩ := abs_second_deriv_dispersion_flow_remainder_le hv
  obtain ⟨ε₁, hε₁, hhalf⟩ := exists_pos_two_mul_deriv_scatteringPhase_le_half hv
  refine ⟨min ε₀ ε₁, (Real.pi / 4) * C_R, lt_min hε₀ hε₁, by positivity, fun ε hε q hq k hk ↦ ?_⟩
  have hpos : ∀ p : ℝ, 0 < 1 + 2 * ε * deriv (scatteringPhase v J) p := fun p ↦ by
    linarith [(abs_le.mp
      (hhalf ε (by rw [abs_of_nonneg hε.1]; exact hε.2.trans (min_le_right _ _)) p)).1]
  have hreg := flowW_regularity hv hpos
  have hd1_ep := deriv_dispersionFlowFirstTerm_endpoints hv
  have hd2_ep := deriv_dispersionFlowSecondTerm_endpoints hv
  have hD1_c : ContDiff ℝ 2 (dispersionFlowFirstTerm v J) :=
    (contDiff_dispersionFlowFirstTerm hv).of_le (by simp)
  have hD2_c : ContDiff ℝ 2 (dispersionFlowSecondTerm v J) :=
    (contDiff_dispersionFlowSecondTerm hv).of_le (by simp)
  have hR_c : ContDiff ℝ 2 (fun t : ℝ ↦
      flowW v J ε t + ε * dispersionFlowFirstTerm v J t - ε ^ 2 * dispersionFlowSecondTerm v J t) :=
    (hreg.1.add (contDiff_const.mul hD1_c)).sub (contDiff_const.mul hD2_c)
  have hR0 : deriv (fun t : ℝ ↦ flowW v J ε t + ε * dispersionFlowFirstTerm v J t -
      ε ^ 2 * dispersionFlowSecondTerm v J t) 0 = 0 := by
    rw [deriv_linear_comb ε (ε ^ 2) (hreg.1.differentiable (by norm_num))
      (hD1_c.differentiable (by norm_num)) (hD2_c.differentiable (by norm_num)) 0,
      hreg.2.1, hd1_ep.1, hd2_ep.1]; ring
  have hRpi : deriv (fun t : ℝ ↦ flowW v J ε t + ε * dispersionFlowFirstTerm v J t -
      ε ^ 2 * dispersionFlowSecondTerm v J t) Real.pi = 0 := by
    rw [deriv_linear_comb ε (ε ^ 2) (hreg.1.differentiable (by norm_num))
      (hD1_c.differentiable (by norm_num)) (hD2_c.differentiable (by norm_num)) Real.pi,
      hreg.2.2, hd1_ep.2, hd2_ep.2]; ring
  simpa only [flowW, dispersionFlowFirstTerm_apply, dispersionFlowSecondTerm_apply] using
    (abs_sub_le_mul_abs_realDispersion_sub hR_c hR0 hRpi
      (fun t ht ↦ by
        simpa only [flowW, dispersionFlowFirstTerm_apply, dispersionFlowSecondTerm_apply] using
          hR ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ t ht) hq hk).trans_eq (by ring)

end Papers.arxiv_1404_4325
