module

/- Source paper provenance (adapted work):
Adapted (AI-generated Lean 4 formalization) from: George Tephnadze, "On the maximal operators of
Riesz logarithmic means of Vilenkin-Fourier series", arXiv:1410.7975 (v1),
https://arxiv.org/abs/1410.7975. Dedicated to the public domain under the Creative Commons Public
Domain Dedication (CC-PDDC, https://creativecommons.org/licenses/publicdomain/), provided without
warranties. Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.Vilenkin.FejerKernelBound
public import PaperLib.Analysis.Vilenkin.MartingaleFourier
public import Mathlib.NumberTheory.Harmonic.Defs

import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Riesz Logarithmic Means, Kernels, and Maximal Operators on Vilenkin Groups

Riesz logarithmic means $R_n f$, logarithmic kernels $L_n$, unweighted and weighted maximal Riesz
logarithmic operators $R^*, \widetilde{R}^*, \widetilde{R}_p^*$, exact Abel summation in terms of
Fejér means and kernels, and uniform $L^1(G_m)$ / $L^\infty(G_m)$ boundedness on bounded Vilenkin
groups $G_m = \prod_{k \in \mathbb{N}} \mathbb{Z}_{m_k}$, formalizing Section 2 and the first part
of Section 5 of G. Tephnadze, *On the maximal operators of Riesz logarithmic means of
Vilenkin-Fourier series* (`arXiv:1410.7975v1`).

## Main declarations

* `Papers.«arxiv-1410.7975».vilenkinRieszLogMean`,
  `Papers.«arxiv-1410.7975».vilenkinRieszLogKernel`,
  `Papers.«arxiv-1410.7975».vilenkinMartingaleRieszLogMean`:
  Riesz logarithmic means $R_n f(x) = \frac{1}{l_n} \sum_{k=1}^n \frac{S_k f(x)}{k}$, kernels
  $L_n(x) = \frac{1}{l_n} \sum_{k=1}^n \frac{D_k(x)}{k}$, and martingale Riesz logarithmic means,
  with convolution representation, martingale stabilization, linearity, low-frequency atom
  vanishing, and right-translation equivariance.
* `Papers.«arxiv-1410.7975».vilenkinMartingaleRieszLogMax`,
  `Papers.«arxiv-1410.7975».vilenkinWeightedRieszLogMax`,
  `Papers.«arxiv-1410.7975».vilenkinSubcritRieszLogMax`,
  `Papers.«arxiv-1410.7975».vilenkinPhiRieszLogMax`:
  maximal operators $R^* f$, $\widetilde{R}^* f$, $\widetilde{R}_p^* f$, and
  $\sup_{n \ge 1} |R_n f| / \varphi(n)$, together with constant-martingale bounds and termwise
  $\sigma$-sublinearity on simple Vilenkin $p$-atomic series ($0 < p \le 1$).
* `Papers.«arxiv-1410.7975».vilenkinMartingaleRieszLogMean_eq_abel_fejerMean`,
  `Papers.«arxiv-1410.7975».vilenkinRieszLogMean_eq_abel_fejerMean`,
  `Papers.«arxiv-1410.7975».vilenkinRieszLogKernel_eq_abel_fejerKernel`,
  `Papers.«arxiv-1410.7975».vilenkinMartingaleRieszLogMax_le_two_mul_fejerMax`,
  `Papers.«arxiv-1410.7975».integral_norm_vilenkinRieszLogKernel_le`,
  `Papers.«arxiv-1410.7975».norm_vilenkinRieszLogMean_le_of_norm_le`:
  exact 0-indexed Abel summation identities, sharp maximal comparison $R^* f \le 2 \sigma^* f$,
  and uniform $L^1(G_m)$ / $L^\infty(G_m)$ bounds.

## Source correspondence

* `arXiv:1410.7975v1`, Section 2 (Definitions and Notations, lines 348–374):
  `vilenkinRieszLogMean`, `vilenkinRieszLogKernel`, `vilenkinMartingaleRieszLogMean`,
  `vilenkinMartingaleRieszLogMax`, `vilenkinWeightedRieszLogMax`,
  `vilenkinSubcritRieszLogMax`, `vilenkinPhiRieszLogMax`.
* `arXiv:1410.7975v1`, Section 5, Abel summation (Equations (10)–(12), lines 548–567):
  `vilenkinMartingaleRieszLogMean_eq_abel_fejerMean`,
  `vilenkinRieszLogMean_eq_abel_fejerMean`,
  `vilenkinRieszLogKernel_eq_abel_fejerKernel`,
  `vilenkinMartingaleRieszLogMax_le_two_mul_fejerMax`.

## Formalization Notes

* Section 5, Equations (10) and (12) (`main.tex` lines 548–567): under the paper's 0-indexed
  convention $S_0 f = 0$ and $\sigma_n f = \frac{1}{n} \sum_{k=0}^{n-1} S_k f$ ($\sigma_1 f = 0$),
  we have $S_k f = (k + 1) \sigma_{k+1} f - k \sigma_k f$, so Abel summation yields
  $R_n f = \frac{1}{l_n} \sum_{j=2}^n \frac{\sigma_j f}{j - 1} + \frac{n + 1}{n l_n} \sigma_{n+1} f$
  rather than $\frac{1}{l_n} \sum_{j=1}^{n-1} \frac{\sigma_j f}{j + 1} + \frac{\sigma_n f}{l_n}$
  (which evaluates to $0 \ne 1$ at $n = 1$ for $f \equiv 1$); see
  `vilenkinMartingaleRieszLogMean_eq_abel_fejerMean` and
  `walshPaley_compl_one_and_abel_index_discrepancy` (in `Kernels.lean`).
-/

@[expose] public section

namespace Papers.arxiv_1410_7975

open VilenkinHarmonic MeasureTheory Measure Set Finset Filter
open scoped BigOperators ENNReal NNReal Topology Function

/-! ### 1. Riesz Logarithmic Means, Kernels, and Martingale Operators -/

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {g : ι → X → ℂ} (hg : ∀ i ∈ s, Continuous (g i)) : Continuous (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma measurable_sub_left_vilenkin {m : ℕ → ℕ} (x : VilenkinGroup m) :
    Measurable (fun t : VilenkinGroup m ↦ x - t) :=
  Measurable.of_eval fun j ↦
    (Measurable.of_discrete (f := fun u : ZMod (m j) ↦ x j - u)).comp (measurable_pi_apply j)

private lemma one_le_harmonic_real {n : ℕ} (hn : 1 ≤ n) : (1 : ℝ) ≤ (harmonic n : ℝ) := by
  have hmem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  have hrat : (1 : ℚ) ≤ harmonic n := by
    rw [harmonic_eq_sum_Icc]
    refine (show (1 : ℚ) = ((1 : ℕ) : ℚ)⁻¹ by norm_num).trans_le ?_
    exact Finset.single_le_sum (f := fun i : ℕ ↦ (i : ℚ)⁻¹) (fun _ _ ↦ by positivity) hmem
  exact_mod_cast hrat

private lemma harmonic_real_pos {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) < (harmonic n : ℝ) :=
  zero_lt_one.trans_le (one_le_harmonic_real hn)

private lemma harmonic_real_nonneg (n : ℕ) : (0 : ℝ) ≤ (harmonic n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact (harmonic_real_pos (Nat.pos_of_ne_zero hn)).le

private lemma harmonic_complex_eq_sum_Icc (n : ℕ) :
    ((harmonic n : ℝ) : ℂ) = ∑ k ∈ Finset.Icc 1 n, (k : ℂ)⁻¹ := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  rfl

private lemma log_le_rpow_div {u r : ℝ} (hu : 1 ≤ u) (hr : 0 < r) :
    Real.log u ≤ u ^ r / r := by
  have hu_pos : 0 < u := zero_lt_one.trans_le hu
  have hur_pos : 0 < u ^ r := Real.rpow_pos_of_pos hu_pos r
  have hlog : r * Real.log u < u ^ r := by
    rw [← Real.log_rpow hu_pos r]
    linarith [Real.log_le_sub_one_of_pos hur_pos]
  exact (le_div_iff₀ hr).mpr (by linarith)

private lemma two_lt_one_div_of_lt_half {p : ℝ} (hp₀ : 0 < p) (hp₂ : p < 1 / 2) :
    2 < 1 / p := by
  rw [lt_div_iff₀ hp₀]
  linarith

/-- The `n`-th Riesz logarithmic mean
`R_n f(x) = l_n⁻¹ * ∑ k ∈ Finset.Icc 1 n, k⁻¹ * S_k f(x)` of a Vilenkin–Fourier series, where
`l_n = harmonic n`. -/
noncomputable def vilenkinRieszLogMean (m : ℕ → ℕ) (n : ℕ) (f : VilenkinGroup m → ℂ)
    (x : VilenkinGroup m) : ℂ :=
  ((harmonic n : ℝ) : ℂ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, (k : ℂ)⁻¹ * vilenkinPartialSum m k f x

theorem vilenkinRieszLogMean_def (m : ℕ → ℕ) (n : ℕ) (f : VilenkinGroup m → ℂ)
    (x : VilenkinGroup m) :
    vilenkinRieszLogMean m n f x =
      ((harmonic n : ℝ) : ℂ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, (k : ℂ)⁻¹ * vilenkinPartialSum m k f x :=
  rfl

@[simp, grind =] theorem vilenkinRieszLogMean_zero (m : ℕ → ℕ) (f : VilenkinGroup m → ℂ)
    (x : VilenkinGroup m) : vilenkinRieszLogMean m 0 f x = 0 := by
  simp [vilenkinRieszLogMean_def]

@[simp, grind =] theorem vilenkinRieszLogMean_one (m : ℕ → ℕ) (f : VilenkinGroup m → ℂ)
    (x : VilenkinGroup m) : vilenkinRieszLogMean m 1 f x = vilenkinPartialSum m 1 f x := by
  simp [vilenkinRieszLogMean_def, harmonic_succ]

@[simp, grind =] theorem vilenkinRieszLogMean_zero_fun (m : ℕ → ℕ) (n : ℕ) (x : VilenkinGroup m) :
    vilenkinRieszLogMean m n 0 x = 0 := by simp [vilenkinRieszLogMean_def]

/-- Continuity of `vilenkinRieszLogMean m n f` on `VilenkinGroup m`. -/
@[fun_prop] theorem continuous_vilenkinRieszLogMean (m : ℕ → ℕ) (n : ℕ)
    (f : VilenkinGroup m → ℂ) : Continuous (vilenkinRieszLogMean m n f) :=
  continuous_const.mul
    (continuous_sum_finset _ fun k _ ↦ continuous_const.mul (continuous_vilenkinPartialSum m k f))

/-- Measurability of `vilenkinRieszLogMean m n f` on `VilenkinGroup m`. -/
@[fun_prop] theorem measurable_vilenkinRieszLogMean (m : ℕ → ℕ) (n : ℕ)
    (f : VilenkinGroup m → ℂ) : Measurable (vilenkinRieszLogMean m n f) :=
  (Finset.measurable_sum _ fun k _ ↦
    (measurable_vilenkinPartialSum m k f).const_mul _).const_mul _

/-- The `n`-th Riesz logarithmic kernel
`L_n(x) = l_n⁻¹ * ∑ k ∈ Finset.Icc 1 n, k⁻¹ * D_k(x)` on `VilenkinGroup m`. -/
noncomputable def vilenkinRieszLogKernel (m : ℕ → ℕ) (n : ℕ) (x : VilenkinGroup m) : ℂ :=
  ((harmonic n : ℝ) : ℂ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, (k : ℂ)⁻¹ * vilenkinDirichletKernel m k x

theorem vilenkinRieszLogKernel_def (m : ℕ → ℕ) (n : ℕ) (x : VilenkinGroup m) :
    vilenkinRieszLogKernel m n x =
      ((harmonic n : ℝ) : ℂ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, (k : ℂ)⁻¹ * vilenkinDirichletKernel m k x :=
  rfl

@[simp, grind =] theorem vilenkinRieszLogKernel_zero (m : ℕ → ℕ) (x : VilenkinGroup m) :
    vilenkinRieszLogKernel m 0 x = 0 := by simp [vilenkinRieszLogKernel_def]

@[simp, grind =] theorem vilenkinRieszLogKernel_one (m : ℕ → ℕ) (x : VilenkinGroup m) :
    vilenkinRieszLogKernel m 1 x = 1 := by simp [vilenkinRieszLogKernel_def, harmonic_succ]

/-- Continuity of `vilenkinRieszLogKernel m n` on `VilenkinGroup m`. -/
@[fun_prop] theorem continuous_vilenkinRieszLogKernel (m : ℕ → ℕ) (n : ℕ) :
    Continuous (vilenkinRieszLogKernel m n) :=
  continuous_const.mul (continuous_sum_finset _ fun k _ ↦
    continuous_const.mul (continuous_vilenkinDirichletKernel m k))

/-- Measurability of `vilenkinRieszLogKernel m n` on `VilenkinGroup m`. -/
@[fun_prop] theorem measurable_vilenkinRieszLogKernel (m : ℕ → ℕ) (n : ℕ) :
    Measurable (vilenkinRieszLogKernel m n) :=
  (Finset.measurable_sum _ fun k _ ↦
    (measurable_vilenkinDirichletKernel m k).const_mul _).const_mul _

private lemma norm_vilenkinRieszLogKernel_le_natCast (m : ℕ → ℕ) (n : ℕ) (x : VilenkinGroup m) :
    ‖vilenkinRieszLogKernel m n x‖ ≤ (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hl1 : (1 : ℝ) ≤ (harmonic n : ℝ) := one_le_harmonic_real hn1
    rw [vilenkinRieszLogKernel_def, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (harmonic_real_nonneg n)]
    have hsum : ‖∑ k ∈ Finset.Icc 1 n, (k : ℂ)⁻¹ * vilenkinDirichletKernel m k x‖ ≤ (n : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun k hk ↦ ?_).trans_eq (by simp)
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      exact (mul_le_mul_of_nonneg_left (norm_vilenkinDirichletKernel_le m k x)
        (inv_nonneg.mpr hk_pos.le)).trans_eq (inv_mul_cancel₀ hk_pos.ne')
    exact (mul_le_mul (inv_le_one_of_one_le₀ hl1) hsum (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)

/-- Every Riesz logarithmic kernel `vilenkinRieszLogKernel m n` is integrable with respect to
`vilenkinMeasure m`. -/
theorem integrable_vilenkinRieszLogKernel {m : ℕ → ℕ} [∀ k, NeZero (m k)] (n : ℕ) :
    Integrable (vilenkinRieszLogKernel m n) (vilenkinMeasure m) :=
  Integrable.of_bound (measurable_vilenkinRieszLogKernel m n).aestronglyMeasurable (n : ℝ)
    (Eventually.of_forall (norm_vilenkinRieszLogKernel_le_natCast m n))

private lemma integrable_mul_vilenkinDirichletKernel_sub {m : ℕ → ℕ} {f : VilenkinGroup m → ℂ}
    (hf : Integrable f (vilenkinMeasure m)) (k : ℕ) (x : VilenkinGroup m) :
    Integrable (fun t ↦ f t * vilenkinDirichletKernel m k (x - t)) (vilenkinMeasure m) := by
  have hsub := measurable_sub_left_vilenkin x
  refine (hf.norm.const_mul (k : ℝ)).mono'
    (hf.aestronglyMeasurable.mul
      ((measurable_vilenkinDirichletKernel m k).comp hsub).aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, mul_comm (k : ℝ)]
  exact mul_le_mul_of_nonneg_left (norm_vilenkinDirichletKernel_le m k (x - t)) (norm_nonneg _)

/-- Riesz logarithmic kernel convolution identity `R_n f(x) = ∫ t, f t * L_n(x - t) ∂μ`. -/
theorem vilenkinRieszLogMean_eq_integral_rieszLogKernel {m : ℕ → ℕ} (n : ℕ)
    {f : VilenkinGroup m → ℂ} (hf : Integrable f (vilenkinMeasure m)) (x : VilenkinGroup m) :
    vilenkinRieszLogMean m n f x =
      ∫ t, f t * vilenkinRieszLogKernel m n (x - t) ∂(vilenkinMeasure m) := by
  rw [vilenkinRieszLogMean_def]
  simp_rw [vilenkinPartialSum_eq_integral_dirichletKernel _ hf x, ← integral_const_mul]
  rw [← integral_finsetSum _ fun k _ ↦
    (integrable_mul_vilenkinDirichletKernel_sub hf k x).const_mul _, ← integral_const_mul]
  congr 1; ext t
  simp only [vilenkinRieszLogKernel_def, Finset.mul_sum]; ring_nf
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- The `n`-th Vilenkin martingale Riesz logarithmic mean
`R_n f(x) = l_n⁻¹ * ∑ k ∈ Finset.Icc 1 n, k⁻¹ * S_k f(x)`. -/
noncomputable def vilenkinMartingaleRieszLogMean (m : ℕ → ℕ) (n : ℕ)
    (f : ℕ → VilenkinGroup m → ℂ) (x : VilenkinGroup m) : ℂ :=
  ((harmonic n : ℝ) : ℂ)⁻¹ *
    ∑ k ∈ Finset.Icc 1 n, (k : ℂ)⁻¹ * vilenkinMartingalePartialSum m k f x

theorem vilenkinMartingaleRieszLogMean_def (m : ℕ → ℕ) (n : ℕ)
    (f : ℕ → VilenkinGroup m → ℂ) (x : VilenkinGroup m) :
    vilenkinMartingaleRieszLogMean m n f x =
      ((harmonic n : ℝ) : ℂ)⁻¹ *
        ∑ k ∈ Finset.Icc 1 n, (k : ℂ)⁻¹ * vilenkinMartingalePartialSum m k f x := rfl

@[simp, grind =] theorem vilenkinMartingaleRieszLogMean_zero (m : ℕ → ℕ)
    (f : ℕ → VilenkinGroup m → ℂ) (x : VilenkinGroup m) :
    vilenkinMartingaleRieszLogMean m 0 f x = 0 := by simp [vilenkinMartingaleRieszLogMean_def]

@[simp, grind =] theorem vilenkinMartingaleRieszLogMean_one (m : ℕ → ℕ)
    (f : ℕ → VilenkinGroup m → ℂ) (x : VilenkinGroup m) :
    vilenkinMartingaleRieszLogMean m 1 f x = vilenkinMartingalePartialSum m 1 f x := by
  simp [vilenkinMartingaleRieszLogMean_def, harmonic_succ]

@[simp, grind =] theorem vilenkinMartingaleRieszLogMean_zero_fun (m : ℕ → ℕ) (n : ℕ)
    (x : VilenkinGroup m) : vilenkinMartingaleRieszLogMean m n 0 x = 0 := by
  simp [vilenkinMartingaleRieszLogMean_def]

/-- Continuity of `vilenkinMartingaleRieszLogMean m n f` on `VilenkinGroup m`. -/
@[fun_prop] theorem continuous_vilenkinMartingaleRieszLogMean (m : ℕ → ℕ) (n : ℕ)
    (f : ℕ → VilenkinGroup m → ℂ) : Continuous (vilenkinMartingaleRieszLogMean m n f) :=
  continuous_const.mul (continuous_sum_finset _ fun k _ ↦
    continuous_const.mul (continuous_vilenkinMartingalePartialSum m k f))

/-- Measurability of `vilenkinMartingaleRieszLogMean m n f` on `VilenkinGroup m`. -/
@[fun_prop] theorem measurable_vilenkinMartingaleRieszLogMean (m : ℕ → ℕ) (n : ℕ)
    (f : ℕ → VilenkinGroup m → ℂ) : Measurable (vilenkinMartingaleRieszLogMean m n f) :=
  (Finset.measurable_sum _ fun k _ ↦
    (measurable_vilenkinMartingalePartialSum m k f).const_mul _).const_mul _

section MartingaleRieszStabilization

variable {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j)
include hm

/-- For `n ≤ M_k`, the martingale Riesz logarithmic mean `R_n f` equals `R_n (f k)`. -/
theorem vilenkinMartingaleRieszLogMean_eq_of_le {f : ℕ → VilenkinGroup m → ℂ}
    (hf : Martingale f (vilenkinFiltration m) (vilenkinMeasure m)) {n k : ℕ}
    (hn : n ≤ vilenkinModulus m k) (x : VilenkinGroup m) :
    vilenkinMartingaleRieszLogMean m n f x = vilenkinRieszLogMean m n (f k) x := by
  rw [vilenkinMartingaleRieszLogMean_def, vilenkinRieszLogMean_def]
  exact congrArg _ (Finset.sum_congr rfl fun j hj ↦ by
    rw [vilenkinMartingalePartialSum_eq_of_le hm hf ((Finset.mem_Icc.mp hj).2.trans hn) x])

/-- Additivity of `vilenkinMartingaleRieszLogMean` on Vilenkin martingales. -/
theorem vilenkinMartingaleRieszLogMean_add (n : ℕ) {f g : ℕ → VilenkinGroup m → ℂ}
    (hf : Martingale f (vilenkinFiltration m) (vilenkinMeasure m))
    (hg : Martingale g (vilenkinFiltration m) (vilenkinMeasure m)) (x : VilenkinGroup m) :
    vilenkinMartingaleRieszLogMean m n (f + g) x =
      vilenkinMartingaleRieszLogMean m n f x + vilenkinMartingaleRieszLogMean m n g x := by
  simp only [vilenkinMartingaleRieszLogMean_def, ← mul_add, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by
    rw [vilenkinMartingalePartialSum_add hm k hf hg x, mul_add])

/-- Subtractive linearity of `vilenkinMartingaleRieszLogMean` on Vilenkin martingales. -/
theorem vilenkinMartingaleRieszLogMean_sub (n : ℕ) {f g : ℕ → VilenkinGroup m → ℂ}
    (hf : Martingale f (vilenkinFiltration m) (vilenkinMeasure m))
    (hg : Martingale g (vilenkinFiltration m) (vilenkinMeasure m)) (x : VilenkinGroup m) :
    vilenkinMartingaleRieszLogMean m n (f - g) x =
      vilenkinMartingaleRieszLogMean m n f x - vilenkinMartingaleRieszLogMean m n g x := by
  simp only [vilenkinMartingaleRieszLogMean_def, ← mul_sub, ← Finset.sum_sub_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by
    rw [vilenkinMartingalePartialSum_sub hm k hf hg x, mul_sub])

/-- Scalar linearity of `vilenkinMartingaleRieszLogMean` on Vilenkin martingales. -/
theorem vilenkinMartingaleRieszLogMean_smul (n : ℕ) (c : ℂ) {f : ℕ → VilenkinGroup m → ℂ}
    (hf : Martingale f (vilenkinFiltration m) (vilenkinMeasure m)) (x : VilenkinGroup m) :
    vilenkinMartingaleRieszLogMean m n (c • f) x = c * vilenkinMartingaleRieszLogMean m n f x := by
  rw [vilenkinMartingaleRieszLogMean_def, vilenkinMartingaleRieszLogMean_def]
  have hsum : ∑ k ∈ Finset.Icc 1 n, (k : ℂ)⁻¹ * vilenkinMartingalePartialSum m k (c • f) x =
      c * ∑ k ∈ Finset.Icc 1 n, (k : ℂ)⁻¹ * vilenkinMartingalePartialSum m k f x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [vilenkinMartingalePartialSum_smul hm k c hf x]; ring
  rw [hsum]; ring

@[simp] theorem vilenkinMartingaleRieszLogMean_vilenkinIntervalAvg (n : ℕ)
    {g : VilenkinGroup m → ℂ} (hg : Integrable g (vilenkinMeasure m)) (x : VilenkinGroup m) :
    vilenkinMartingaleRieszLogMean m n (fun k ↦ vilenkinIntervalAvg m k g) x =
      vilenkinRieszLogMean m n g x := by
  simp [vilenkinMartingaleRieszLogMean_def, vilenkinRieszLogMean_def, hm, hg]

@[simp] theorem vilenkinMartingaleRieszLogMean_vilenkinPartialSum_vilenkinModulus (n : ℕ)
    {g : VilenkinGroup m → ℂ} (hg : Integrable g (vilenkinMeasure m)) (x : VilenkinGroup m) :
    vilenkinMartingaleRieszLogMean m n
        (fun k ↦ vilenkinPartialSum m (vilenkinModulus m k) g) x =
      vilenkinRieszLogMean m n g x := by
  simp [vilenkinMartingaleRieszLogMean_def, vilenkinRieszLogMean_def, hm, hg]

/-- Riesz logarithmic means of the constant Vilenkin martingale `fun _ _ ↦ c` equal `c` for
`1 ≤ n`. -/
theorem vilenkinMartingaleRieszLogMean_const {n : ℕ} (hn : 1 ≤ n) (c : ℂ)
    (x : VilenkinGroup m) : vilenkinMartingaleRieszLogMean m n (fun _ _ ↦ c) x = c := by
  have hl_ne : ((harmonic n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (harmonic_real_pos hn).ne'
  rw [vilenkinMartingaleRieszLogMean_def]
  have hsum : ∑ k ∈ Finset.Icc 1 n, (k : ℂ)⁻¹ * vilenkinMartingalePartialSum m k (fun _ _ ↦ c) x =
      ((harmonic n : ℝ) : ℂ) * c := by
    have hcongr : ∑ k ∈ Finset.Icc 1 n,
          (k : ℂ)⁻¹ * vilenkinMartingalePartialSum m k (fun _ _ ↦ c) x =
        ∑ k ∈ Finset.Icc 1 n, (k : ℂ)⁻¹ * c :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [vilenkinMartingalePartialSum_const hm (Finset.mem_Icc.mp hk).1 c x]
    rw [hcongr, ← Finset.sum_mul, harmonic_complex_eq_sum_Icc]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hl_ne, one_mul]

end MartingaleRieszStabilization

/-- Vanishing of `R_n a` for `n ≤ M_N` when `a` is supported in `I_N(z)` with mean zero. -/
theorem vilenkinRieszLogMean_eq_zero_of_le_of_support_vilenkinInterval {m : ℕ → ℕ} {n N : ℕ}
    (hn : n ≤ vilenkinModulus m N) {z : VilenkinGroup m} {a : VilenkinGroup m → ℂ}
    (hsupp : ∀ x ∉ vilenkinInterval m N z, a x = 0)
    (hmean : ∫ x in vilenkinInterval m N z, a x ∂(vilenkinMeasure m) = 0)
    (x : VilenkinGroup m) : vilenkinRieszLogMean m n a x = 0 := by
  rw [vilenkinRieszLogMean_def, Finset.sum_eq_zero fun k hk ↦ by
    rw [vilenkinPartialSum_eq_zero_of_le_of_support_vilenkinInterval
      ((Finset.mem_Icc.mp hk).2.trans hn) hsupp hmean x, mul_zero], mul_zero]

/-- Right-translation equivariance `R_n (f(· + z))(x) = R_n f(x + z)`. -/
theorem vilenkinRieszLogMean_comp_add_right {m : ℕ → ℕ} [∀ j, NeZero (m j)] (n : ℕ)
    (f : VilenkinGroup m → ℂ) (z x : VilenkinGroup m) :
    vilenkinRieszLogMean m n (fun t ↦ f (t + z)) x = vilenkinRieszLogMean m n f (x + z) := by
  simp only [vilenkinRieszLogMean_def, vilenkinPartialSum_comp_add_right _ f z x]

/-! ### 2. Maximal Riesz Logarithmic Operators and Atomic Series Commutation -/

/-- The unweighted maximal Vilenkin martingale Riesz logarithmic operator
`R^* f(x) = ⨆ n : ℕ, ‖R_n f(x)‖ₑ`. -/
noncomputable def vilenkinMartingaleRieszLogMax (m : ℕ → ℕ)
    (f : ℕ → VilenkinGroup m → ℂ) (x : VilenkinGroup m) : ℝ≥0∞ :=
  ⨆ n : ℕ, ‖vilenkinMartingaleRieszLogMean m n f x‖ₑ

theorem vilenkinMartingaleRieszLogMax_def (m : ℕ → ℕ) (f : ℕ → VilenkinGroup m → ℂ) :
    vilenkinMartingaleRieszLogMax m f =
      fun x ↦ ⨆ n : ℕ, ‖vilenkinMartingaleRieszLogMean m n f x‖ₑ := rfl

@[simp, grind =] theorem vilenkinMartingaleRieszLogMax_apply (m : ℕ → ℕ)
    (f : ℕ → VilenkinGroup m → ℂ) (x : VilenkinGroup m) :
    vilenkinMartingaleRieszLogMax m f x = ⨆ n : ℕ, ‖vilenkinMartingaleRieszLogMean m n f x‖ₑ :=
  rfl

@[simp] theorem vilenkinMartingaleRieszLogMax_zero (m : ℕ → ℕ) :
    vilenkinMartingaleRieszLogMax m 0 = 0 := by ext x; simp

/-- Each Riesz logarithmic mean norm `‖R_n f(x)‖ₑ` is bounded by
`vilenkinMartingaleRieszLogMax m f x`. -/
theorem le_vilenkinMartingaleRieszLogMax (m : ℕ → ℕ) (f : ℕ → VilenkinGroup m → ℂ) (n : ℕ)
    (x : VilenkinGroup m) :
    ‖vilenkinMartingaleRieszLogMean m n f x‖ₑ ≤ vilenkinMartingaleRieszLogMax m f x :=
  le_iSup (fun k ↦ ‖vilenkinMartingaleRieszLogMean m k f x‖ₑ) n

/-- Since `R_0 f = 0`, the supremum in `vilenkinMartingaleRieszLogMax` agrees with `⨆ n ≥ 1`. -/
theorem vilenkinMartingaleRieszLogMax_eq_iSup_Ici_one (m : ℕ → ℕ)
    (f : ℕ → VilenkinGroup m → ℂ) (x : VilenkinGroup m) :
    vilenkinMartingaleRieszLogMax m f x =
      ⨆ n ≥ 1, ‖vilenkinMartingaleRieszLogMean m n f x‖ₑ := by
  refine le_antisymm (iSup_le fun n ↦ ?_)
    (iSup₂_le fun n _ ↦ le_vilenkinMartingaleRieszLogMax m f n x)
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact le_iSup₂ (f := fun k _ ↦ ‖vilenkinMartingaleRieszLogMean m k f x‖ₑ) n
      (Nat.pos_of_ne_zero hn)

/-- Measurability of `vilenkinMartingaleRieszLogMax m f` on `VilenkinGroup m`. -/
@[fun_prop] theorem measurable_vilenkinMartingaleRieszLogMax (m : ℕ → ℕ)
    (f : ℕ → VilenkinGroup m → ℂ) : Measurable (vilenkinMartingaleRieszLogMax m f) :=
  .iSup fun n ↦ (measurable_vilenkinMartingaleRieszLogMean m n f).eNorm

/-- Maximal Riesz logarithmic bound `R^*(c)(x) ≤ ‖c‖ₑ` for any constant Vilenkin martingale. -/
theorem vilenkinMartingaleRieszLogMax_const_le {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) (c : ℂ)
    (x : VilenkinGroup m) : vilenkinMartingaleRieszLogMax m (fun _ _ ↦ c) x ≤ ‖c‖ₑ :=
  iSup_le fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [vilenkinMartingaleRieszLogMean_const hm (Nat.pos_of_ne_zero hn0) c x]

/-- The critical-index (`p = 1 / 2`) weighted maximal Riesz logarithmic operator
`R̃^* f(x) = ⨆ n ≥ 1, ‖R_n f(x)‖ₑ / ENNReal.ofReal (Real.log (n + 1))`. -/
noncomputable def vilenkinWeightedRieszLogMax (m : ℕ → ℕ)
    (f : ℕ → VilenkinGroup m → ℂ) (x : VilenkinGroup m) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (_ : 1 ≤ n),
    ‖vilenkinMartingaleRieszLogMean m n f x‖ₑ / ENNReal.ofReal (Real.log ((n : ℝ) + 1))

theorem vilenkinWeightedRieszLogMax_def (m : ℕ → ℕ) (f : ℕ → VilenkinGroup m → ℂ) :
    vilenkinWeightedRieszLogMax m f = fun x ↦
      ⨆ (n : ℕ) (_ : 1 ≤ n),
        ‖vilenkinMartingaleRieszLogMean m n f x‖ₑ / ENNReal.ofReal (Real.log ((n : ℝ) + 1)) := rfl

@[simp, grind =] theorem vilenkinWeightedRieszLogMax_apply (m : ℕ → ℕ)
    (f : ℕ → VilenkinGroup m → ℂ) (x : VilenkinGroup m) :
    vilenkinWeightedRieszLogMax m f x =
      ⨆ (n : ℕ) (_ : 1 ≤ n),
        ‖vilenkinMartingaleRieszLogMean m n f x‖ₑ / ENNReal.ofReal (Real.log ((n : ℝ) + 1)) := rfl

@[simp] theorem vilenkinWeightedRieszLogMax_zero (m : ℕ → ℕ) :
    vilenkinWeightedRieszLogMax m 0 = 0 := by ext x; simp

/-- Each weighted Riesz logarithmic ratio for `1 ≤ n` is bounded by
`vilenkinWeightedRieszLogMax m f x`. -/
theorem le_vilenkinWeightedRieszLogMax (m : ℕ → ℕ) (f : ℕ → VilenkinGroup m → ℂ) {n : ℕ}
    (hn : 1 ≤ n) (x : VilenkinGroup m) :
    ‖vilenkinMartingaleRieszLogMean m n f x‖ₑ / ENNReal.ofReal (Real.log ((n : ℝ) + 1)) ≤
      vilenkinWeightedRieszLogMax m f x :=
  le_iSup₂ (f := fun k (_ : 1 ≤ k) ↦
    ‖vilenkinMartingaleRieszLogMean m k f x‖ₑ / ENNReal.ofReal (Real.log ((k : ℝ) + 1))) n hn

/-- Measurability of `vilenkinWeightedRieszLogMax m f` on `VilenkinGroup m`. -/
@[fun_prop] theorem measurable_vilenkinWeightedRieszLogMax (m : ℕ → ℕ)
    (f : ℕ → VilenkinGroup m → ℂ) : Measurable (vilenkinWeightedRieszLogMax m f) :=
  .iSup fun n ↦ .iSup fun _ ↦ (measurable_vilenkinMartingaleRieszLogMean m n f).eNorm.div_const _

/-- Constant-martingale bound `R̃^*(c)(x) ≤ ‖c‖ₑ / ENNReal.ofReal (Real.log 2)`. -/
theorem vilenkinWeightedRieszLogMax_const_le {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) (c : ℂ)
    (x : VilenkinGroup m) :
    vilenkinWeightedRieszLogMax m (fun _ _ ↦ c) x ≤ ‖c‖ₑ / ENNReal.ofReal (Real.log 2) := by
  refine iSup₂_le fun n hn ↦ ?_
  rw [vilenkinMartingaleRieszLogMean_const hm hn c x]
  have h2le : (2 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact ENNReal.div_le_div_left
    (ENNReal.ofReal_le_ofReal (Real.log_le_log (by norm_num) h2le)) ‖c‖ₑ

/-- The subcritical (`0 < p < 1 / 2`) weighted maximal Riesz logarithmic operator
`R̃_p^* f(x) = ⨆ n ≥ 1, log(n + 1) * ‖R_n f(x)‖ₑ / (n + 1) ^ (1 / p - 2)`. -/
noncomputable def vilenkinSubcritRieszLogMax (m : ℕ → ℕ) (p : ℝ)
    (f : ℕ → VilenkinGroup m → ℂ) (x : VilenkinGroup m) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (_ : 1 ≤ n),
    ENNReal.ofReal (Real.log ((n : ℝ) + 1)) * ‖vilenkinMartingaleRieszLogMean m n f x‖ₑ /
      ENNReal.ofReal (((n : ℝ) + 1) ^ (1 / p - 2))

theorem vilenkinSubcritRieszLogMax_def (m : ℕ → ℕ) (p : ℝ) (f : ℕ → VilenkinGroup m → ℂ) :
    vilenkinSubcritRieszLogMax m p f = fun x ↦
      ⨆ (n : ℕ) (_ : 1 ≤ n),
        ENNReal.ofReal (Real.log ((n : ℝ) + 1)) * ‖vilenkinMartingaleRieszLogMean m n f x‖ₑ /
          ENNReal.ofReal (((n : ℝ) + 1) ^ (1 / p - 2)) := rfl

@[simp, grind =] theorem vilenkinSubcritRieszLogMax_apply (m : ℕ → ℕ) (p : ℝ)
    (f : ℕ → VilenkinGroup m → ℂ) (x : VilenkinGroup m) :
    vilenkinSubcritRieszLogMax m p f x =
      ⨆ (n : ℕ) (_ : 1 ≤ n),
        ENNReal.ofReal (Real.log ((n : ℝ) + 1)) * ‖vilenkinMartingaleRieszLogMean m n f x‖ₑ /
          ENNReal.ofReal (((n : ℝ) + 1) ^ (1 / p - 2)) := rfl

@[simp] theorem vilenkinSubcritRieszLogMax_zero (m : ℕ → ℕ) (p : ℝ) :
    vilenkinSubcritRieszLogMax m p 0 = 0 := by ext x; simp

/-- Each subcritical weighted Riesz logarithmic ratio for `1 ≤ n` is bounded by
`vilenkinSubcritRieszLogMax m p f x`. -/
theorem le_vilenkinSubcritRieszLogMax (m : ℕ → ℕ) (p : ℝ) (f : ℕ → VilenkinGroup m → ℂ)
    {n : ℕ} (hn : 1 ≤ n) (x : VilenkinGroup m) :
    ENNReal.ofReal (Real.log ((n : ℝ) + 1)) * ‖vilenkinMartingaleRieszLogMean m n f x‖ₑ /
        ENNReal.ofReal (((n : ℝ) + 1) ^ (1 / p - 2)) ≤
      vilenkinSubcritRieszLogMax m p f x :=
  le_iSup₂ (f := fun (k : ℕ) (_ : 1 ≤ k) ↦
    ENNReal.ofReal (Real.log ((k : ℝ) + 1)) * ‖vilenkinMartingaleRieszLogMean m k f x‖ₑ /
      ENNReal.ofReal (((k : ℝ) + 1) ^ (1 / p - 2))) n hn

/-- Measurability of `vilenkinSubcritRieszLogMax m p f` on `VilenkinGroup m`. -/
@[fun_prop] theorem measurable_vilenkinSubcritRieszLogMax (m : ℕ → ℕ) (p : ℝ)
    (f : ℕ → VilenkinGroup m → ℂ) : Measurable (vilenkinSubcritRieszLogMax m p f) :=
  .iSup fun n ↦ .iSup fun _ ↦
    ((measurable_vilenkinMartingaleRieszLogMean m n f).eNorm.const_mul _).div_const _

/-- Constant-martingale bound `R̃_p^*(c)(x) ≤ ENNReal.ofReal ((1 / p - 2)⁻¹) * ‖c‖ₑ` for
`0 < p < 1 / 2`. -/
theorem vilenkinSubcritRieszLogMax_const_le {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) {p : ℝ}
    (hp₀ : 0 < p) (hp₂ : p < 1 / 2) (c : ℂ) (x : VilenkinGroup m) :
    vilenkinSubcritRieszLogMax m p (fun _ _ ↦ c) x ≤
      ENNReal.ofReal ((1 / p - 2)⁻¹) * ‖c‖ₑ := by
  have hr : 0 < 1 / p - 2 := sub_pos.mpr (two_lt_one_div_of_lt_half hp₀ hp₂)
  refine iSup₂_le fun n hn ↦ ?_
  rw [vilenkinMartingaleRieszLogMean_const hm hn c x]
  have hu1 : 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hur_pos : 0 < ((n : ℝ) + 1) ^ (1 / p - 2) :=
    Real.rpow_pos_of_pos (zero_lt_one.trans_le hu1) _
  have hlog_le : Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ (1 / p - 2) ≤ (1 / p - 2)⁻¹ := by
    rw [div_le_iff₀ hur_pos, inv_mul_eq_div]
    exact log_le_rpow_div hu1 hr
  rw [mul_comm (ENNReal.ofReal (Real.log ((n : ℝ) + 1))), mul_div_assoc,
    ← ENNReal.ofReal_div_of_pos hur_pos, mul_comm]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hlog_le) zero_le

/-- General $\varphi$-weighted maximal Riesz logarithmic operator
`⨆ n ≥ 1, ‖R_n f(x)‖ₑ / ENNReal.ofReal (φ n)`. -/
noncomputable def vilenkinPhiRieszLogMax (m : ℕ → ℕ) (φ : ℕ → ℝ)
    (f : ℕ → VilenkinGroup m → ℂ) (x : VilenkinGroup m) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (_ : 1 ≤ n), ‖vilenkinMartingaleRieszLogMean m n f x‖ₑ / ENNReal.ofReal (φ n)

theorem vilenkinPhiRieszLogMax_def (m : ℕ → ℕ) (φ : ℕ → ℝ) (f : ℕ → VilenkinGroup m → ℂ) :
    vilenkinPhiRieszLogMax m φ f = fun x ↦
      ⨆ (n : ℕ) (_ : 1 ≤ n), ‖vilenkinMartingaleRieszLogMean m n f x‖ₑ / ENNReal.ofReal (φ n) :=
  rfl

@[simp, grind =] theorem vilenkinPhiRieszLogMax_apply (m : ℕ → ℕ) (φ : ℕ → ℝ)
    (f : ℕ → VilenkinGroup m → ℂ) (x : VilenkinGroup m) :
    vilenkinPhiRieszLogMax m φ f x =
      ⨆ (n : ℕ) (_ : 1 ≤ n), ‖vilenkinMartingaleRieszLogMean m n f x‖ₑ / ENNReal.ofReal (φ n) :=
  rfl

@[simp] theorem vilenkinPhiRieszLogMax_zero (m : ℕ → ℕ) (φ : ℕ → ℝ) :
    vilenkinPhiRieszLogMax m φ 0 = 0 := by ext x; simp

/-- Each $\varphi$-weighted Riesz logarithmic ratio for `1 ≤ n` is bounded by
`vilenkinPhiRieszLogMax m φ f x`. -/
theorem le_vilenkinPhiRieszLogMax (m : ℕ → ℕ) (φ : ℕ → ℝ) (f : ℕ → VilenkinGroup m → ℂ)
    {n : ℕ} (hn : 1 ≤ n) (x : VilenkinGroup m) :
    ‖vilenkinMartingaleRieszLogMean m n f x‖ₑ / ENNReal.ofReal (φ n) ≤
      vilenkinPhiRieszLogMax m φ f x :=
  le_iSup₂ (f := fun k (_ : 1 ≤ k) ↦
    ‖vilenkinMartingaleRieszLogMean m k f x‖ₑ / ENNReal.ofReal (φ k)) n hn

/-- Measurability of `vilenkinPhiRieszLogMax m φ f` on `VilenkinGroup m`. -/
@[fun_prop] theorem measurable_vilenkinPhiRieszLogMax (m : ℕ → ℕ) (φ : ℕ → ℝ)
    (f : ℕ → VilenkinGroup m → ℂ) : Measurable (vilenkinPhiRieszLogMax m φ f) :=
  .iSup fun n ↦ .iSup fun _ ↦ (measurable_vilenkinMartingaleRieszLogMean m n f).eNorm.div_const _

section AtomicRieszCommutation

variable {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
include hm hp₀ hp₁

/-- Summability of `∑' j, μseq j * R_n (a j)(x)` for simple Vilenkin `p`-atoms (`0 < p ≤ 1`). -/
theorem summable_mul_vilenkinRieszLogMean_of_isSimpleVilenkinAtom {μseq : ℕ → ℂ}
    (hμ : Summable (fun j : ℕ ↦ ‖μseq j‖ ^ p)) {a : ℕ → VilenkinGroup m → ℂ}
    (ha : ∀ j, IsSimpleVilenkinAtom m p (a j)) (n : ℕ) (x : VilenkinGroup m) :
    Summable (fun j : ℕ ↦ μseq j * vilenkinRieszLogMean m n (a j) x) := by
  rw [show (fun j ↦ μseq j * vilenkinRieszLogMean m n (a j) x) =
      fun j ↦ ((harmonic n : ℝ) : ℂ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
        (k : ℂ)⁻¹ * (μseq j * vilenkinPartialSum m k (a j) x) by
    ext j; rw [vilenkinRieszLogMean_def, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring]
  exact (summable_sum fun k _ ↦
    (summable_mul_vilenkinPartialSum_of_isSimpleVilenkinAtom hm hp₀ hp₁ hμ ha k x).mul_left
      _).mul_left _

/-- Termwise Riesz logarithmic mean commutation `R_n f(x) = ∑' j, μseq j * R_n (a j)(x)` on
simple Vilenkin `p`-atomic series (`0 < p ≤ 1`). -/
theorem vilenkinMartingaleRieszLogMean_eq_tsum_of_isSimpleVilenkinAtom {μseq : ℕ → ℂ}
    (hμ : Summable (fun j : ℕ ↦ ‖μseq j‖ ^ p)) {a : ℕ → VilenkinGroup m → ℂ}
    (ha : ∀ j, IsSimpleVilenkinAtom m p (a j)) {f : ℕ → VilenkinGroup m → ℂ}
    (hf : Martingale f (vilenkinFiltration m) (vilenkinMeasure m))
    (hrep : ∀ k x, f k x = ∑' j, μseq j * vilenkinIntervalAvg m k (a j) x)
    (n : ℕ) (x : VilenkinGroup m) :
    vilenkinMartingaleRieszLogMean m n f x =
      ∑' j, μseq j * vilenkinRieszLogMean m n (a j) x := by
  have hpart : ∀ k : ℕ, HasSum (fun j ↦ (k : ℂ)⁻¹ * (μseq j * vilenkinPartialSum m k (a j) x))
      ((k : ℂ)⁻¹ * vilenkinMartingalePartialSum m k f x) := fun k ↦ by
    rw [vilenkinMartingalePartialSum_eq_tsum_of_isSimpleVilenkinAtom hm hp₀ hp₁ hμ ha hf hrep k x]
    exact ((summable_mul_vilenkinPartialSum_of_isSimpleVilenkinAtom
      hm hp₀ hp₁ hμ ha k x).hasSum).mul_left _
  refine (((hasSum_sum (s := Finset.Icc 1 n) fun k _ ↦ hpart k).mul_left
    ((harmonic n : ℝ) : ℂ)⁻¹).congr_fun fun j ↦ ?_).tsum_eq.symm
  rw [vilenkinRieszLogMean_def, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma enorm_martingaleRieszLogMean_le_tsum_of_isSimpleVilenkinAtom {μseq : ℕ → ℂ}
    (hμ : Summable (fun j : ℕ ↦ ‖μseq j‖ ^ p)) {a : ℕ → VilenkinGroup m → ℂ}
    (ha : ∀ j, IsSimpleVilenkinAtom m p (a j)) {f : ℕ → VilenkinGroup m → ℂ}
    (hf : Martingale f (vilenkinFiltration m) (vilenkinMeasure m))
    (hrep : ∀ k x, f k x = ∑' j, μseq j * vilenkinIntervalAvg m k (a j) x)
    (n : ℕ) (x : VilenkinGroup m) :
    ‖vilenkinMartingaleRieszLogMean m n f x‖ₑ ≤
      ∑' j, ‖μseq j‖ₑ *
        ‖vilenkinMartingaleRieszLogMean m n (fun k ↦ vilenkinIntervalAvg m k (a j)) x‖ₑ := by
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by have := hm j; omega⟩
  rw [vilenkinMartingaleRieszLogMean_eq_tsum_of_isSimpleVilenkinAtom hm hp₀ hp₁ hμ ha hf hrep n x]
  refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun j ↦ ?_)
  rw [eNorm_mul, vilenkinMartingaleRieszLogMean_vilenkinIntervalAvg hm n (ha j).integrable x]

/-- Pointwise $\sigma$-sublinearity of `vilenkinMartingaleRieszLogMax` on simple Vilenkin
`p`-atomic series (`0 < p ≤ 1`). -/
theorem vilenkinMartingaleRieszLogMax_le_tsum_of_isSimpleVilenkinAtom {μseq : ℕ → ℂ}
    (hμ : Summable (fun j : ℕ ↦ ‖μseq j‖ ^ p)) {a : ℕ → VilenkinGroup m → ℂ}
    (ha : ∀ j, IsSimpleVilenkinAtom m p (a j)) {f : ℕ → VilenkinGroup m → ℂ}
    (hf : Martingale f (vilenkinFiltration m) (vilenkinMeasure m))
    (hrep : ∀ k x, f k x = ∑' j, μseq j * vilenkinIntervalAvg m k (a j) x)
    (x : VilenkinGroup m) :
    vilenkinMartingaleRieszLogMax m f x ≤
      ∑' j, ‖μseq j‖ₑ *
        vilenkinMartingaleRieszLogMax m (fun k ↦ vilenkinIntervalAvg m k (a j)) x := by
  refine iSup_le fun n ↦ (enorm_martingaleRieszLogMean_le_tsum_of_isSimpleVilenkinAtom
    hm hp₀ hp₁ hμ ha hf hrep n x).trans ?_
  exact tsum_le_tsum fun j ↦
    mul_le_mul_of_nonneg_left (le_vilenkinMartingaleRieszLogMax m _ n x) zero_le

/-- Pointwise $\sigma$-sublinearity of `vilenkinWeightedRieszLogMax` on simple Vilenkin
`p`-atomic series (`0 < p ≤ 1`). -/
theorem vilenkinWeightedRieszLogMax_le_tsum_of_isSimpleVilenkinAtom {μseq : ℕ → ℂ}
    (hμ : Summable (fun j : ℕ ↦ ‖μseq j‖ ^ p)) {a : ℕ → VilenkinGroup m → ℂ}
    (ha : ∀ j, IsSimpleVilenkinAtom m p (a j)) {f : ℕ → VilenkinGroup m → ℂ}
    (hf : Martingale f (vilenkinFiltration m) (vilenkinMeasure m))
    (hrep : ∀ k x, f k x = ∑' j, μseq j * vilenkinIntervalAvg m k (a j) x)
    (x : VilenkinGroup m) :
    vilenkinWeightedRieszLogMax m f x ≤
      ∑' j, ‖μseq j‖ₑ *
        vilenkinWeightedRieszLogMax m (fun k ↦ vilenkinIntervalAvg m k (a j)) x := by
  refine iSup₂_le fun n hn ↦ ?_
  calc ‖vilenkinMartingaleRieszLogMean m n f x‖ₑ / ENNReal.ofReal (Real.log ((n : ℝ) + 1))
      ≤ (∑' j, ‖μseq j‖ₑ *
          ‖vilenkinMartingaleRieszLogMean m n (fun k ↦ vilenkinIntervalAvg m k (a j)) x‖ₑ) /
            ENNReal.ofReal (Real.log ((n : ℝ) + 1)) :=
        ENNReal.div_le_div_right (enorm_martingaleRieszLogMean_le_tsum_of_isSimpleVilenkinAtom
          hm hp₀ hp₁ hμ ha hf hrep n x) _
    _ = ∑' j, ‖μseq j‖ₑ *
          (‖vilenkinMartingaleRieszLogMean m n (fun k ↦ vilenkinIntervalAvg m k (a j)) x‖ₑ /
            ENNReal.ofReal (Real.log ((n : ℝ) + 1))) := by
        simp_rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right, mul_assoc]
    _ ≤ ∑' j, ‖μseq j‖ₑ *
          vilenkinWeightedRieszLogMax m (fun k ↦ vilenkinIntervalAvg m k (a j)) x :=
        tsum_le_tsum fun j ↦
          mul_le_mul_of_nonneg_left (le_vilenkinWeightedRieszLogMax m _ hn x) zero_le

/-- Pointwise $\sigma$-sublinearity of `vilenkinSubcritRieszLogMax` on simple Vilenkin
`p`-atomic series (`0 < p ≤ 1`). -/
theorem vilenkinSubcritRieszLogMax_le_tsum_of_isSimpleVilenkinAtom {μseq : ℕ → ℂ}
    (hμ : Summable (fun j : ℕ ↦ ‖μseq j‖ ^ p)) {a : ℕ → VilenkinGroup m → ℂ}
    (ha : ∀ j, IsSimpleVilenkinAtom m p (a j)) {f : ℕ → VilenkinGroup m → ℂ}
    (hf : Martingale f (vilenkinFiltration m) (vilenkinMeasure m))
    (hrep : ∀ k x, f k x = ∑' j, μseq j * vilenkinIntervalAvg m k (a j) x)
    (q : ℝ) (x : VilenkinGroup m) :
    vilenkinSubcritRieszLogMax m q f x ≤
      ∑' j, ‖μseq j‖ₑ *
        vilenkinSubcritRieszLogMax m q (fun k ↦ vilenkinIntervalAvg m k (a j)) x := by
  refine iSup₂_le fun n hn ↦ ?_
  set w : ℝ≥0∞ := ENNReal.ofReal (Real.log ((n : ℝ) + 1))
  set d : ℝ≥0∞ := ENNReal.ofReal (((n : ℝ) + 1) ^ (1 / q - 2))
  calc w * ‖vilenkinMartingaleRieszLogMean m n f x‖ₑ / d
      ≤ w * (∑' j, ‖μseq j‖ₑ *
          ‖vilenkinMartingaleRieszLogMean m n (fun k ↦ vilenkinIntervalAvg m k (a j)) x‖ₑ) / d :=
        ENNReal.div_le_div_right (mul_le_mul_of_nonneg_left
          (enorm_martingaleRieszLogMean_le_tsum_of_isSimpleVilenkinAtom
            hm hp₀ hp₁ hμ ha hf hrep n x) zero_le) d
    _ = ∑' j, ‖μseq j‖ₑ *
          (w * ‖vilenkinMartingaleRieszLogMean m n (fun k ↦ vilenkinIntervalAvg m k (a j)) x‖ₑ /
            d) := by
        have h1 : w * (∑' j : ℕ, ‖μseq j‖ₑ *
              ‖vilenkinMartingaleRieszLogMean m n (fun k ↦ vilenkinIntervalAvg m k (a j)) x‖ₑ) =
            ∑' j : ℕ, w * (‖μseq j‖ₑ *
              ‖vilenkinMartingaleRieszLogMean m n (fun k ↦ vilenkinIntervalAvg m k (a j)) x‖ₑ) :=
          ENNReal.tsum_mul_left.symm
        have h2 : (∑' j : ℕ, w * (‖μseq j‖ₑ *
              ‖vilenkinMartingaleRieszLogMean m n
                (fun k ↦ vilenkinIntervalAvg m k (a j)) x‖ₑ)) / d =
            ∑' j : ℕ, (w * (‖μseq j‖ₑ *
              ‖vilenkinMartingaleRieszLogMean m n
                (fun k ↦ vilenkinIntervalAvg m k (a j)) x‖ₑ)) / d := by
          simp_rw [div_eq_mul_inv]; exact ENNReal.tsum_mul_right.symm
        rw [h1, h2]
        exact tsum_congr fun j ↦ by simp only [div_eq_mul_inv]; rw [mul_left_comm, mul_assoc]
    _ ≤ ∑' j, ‖μseq j‖ₑ *
          vilenkinSubcritRieszLogMax m q (fun k ↦ vilenkinIntervalAvg m k (a j)) x :=
        tsum_le_tsum fun j ↦
          mul_le_mul_of_nonneg_left (le_vilenkinSubcritRieszLogMax m q _ hn x) zero_le

end AtomicRieszCommutation

/-! ### 3. Exact 0-Indexed Abel Summation and Maximal / $L^1$ Bounds -/

private lemma abel_sum_Icc_cesaro {S σ : ℕ → ℂ} (hσ1 : σ 1 = 0)
    (hrec : ∀ k : ℕ, S k = ((k + 1 : ℕ) : ℂ) * σ (k + 1) - (k : ℂ) * σ k)
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℂ)⁻¹ * S k =
      (∑ j ∈ Finset.Icc 2 n, ((j - 1 : ℕ) : ℂ)⁻¹ * σ j) +
        ((n + 1 : ℕ) : ℂ) / (n : ℂ) * σ (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    have hIcc1 : Finset.Icc 1 (0 + 1) = {1} := rfl
    have hIcc2 : Finset.Icc 2 (0 + 1) = ∅ := rfl
    rw [hIcc1, hIcc2, Finset.sum_singleton, Finset.sum_empty, zero_add, hrec 1, hσ1]
    norm_num
  | succ m ih =>
    have h1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    have hsplit1 : Finset.Icc 1 (m + 1 + 1) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplit2 : Finset.Icc 2 (m + 1 + 1) = insert (m + 2) (Finset.Icc 2 (m + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : m + 2 ∉ Finset.Icc 1 (m + 1) := by simp
    have hnot2 : m + 2 ∉ Finset.Icc 2 (m + 1) := by simp
    have hm1_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hm2_ne : ((m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (m + 1))
    rw [hsplit1, Finset.sum_insert hnot1, ih h1, hsplit2, Finset.sum_insert hnot2, hrec (m + 2)]
    simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 + 1 = m + 2 by omega]
    set a : ℂ := ((m + 1 : ℕ) : ℂ)
    set b : ℂ := ((m + 2 : ℕ) : ℂ)
    set c : ℂ := ((m + 2 + 1 : ℕ) : ℂ)
    have hbc : b = a + 1 := by dsimp only [a, b]; push_cast; ring
    have hcb : c = b + 1 := by dsimp only [b, c]; push_cast; ring
    have hb_ne : b ≠ 0 := hm2_ne
    have ha_ne : a ≠ 0 := hm1_ne
    rw [hcb, hbc] at *
    field_simp [ha_ne, hb_ne]
    ring

/-- Exact 0-indexed Abel summation identity expressing `vilenkinMartingaleRieszLogMean m n f` in
terms of `vilenkinMartingaleFejerMean` for `1 ≤ n`. -/
theorem vilenkinMartingaleRieszLogMean_eq_abel_fejerMean (m : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n)
    (f : ℕ → VilenkinGroup m → ℂ) (x : VilenkinGroup m) :
    vilenkinMartingaleRieszLogMean m n f x =
      ((harmonic n : ℝ) : ℂ)⁻¹ *
        ((∑ j ∈ Finset.Icc 2 n, ((j - 1 : ℕ) : ℂ)⁻¹ * vilenkinMartingaleFejerMean m j f x) +
          ((n + 1 : ℕ) : ℂ) / (n : ℂ) * vilenkinMartingaleFejerMean m (n + 1) f x) := by
  rw [vilenkinMartingaleRieszLogMean_def]; congr 1
  refine abel_sum_Icc_cesaro (vilenkinMartingaleFejerMean_one m f x) (fun k ↦ ?_) hn
  have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have h1 : ((k + 1 : ℕ) : ℂ) * vilenkinMartingaleFejerMean m (k + 1) f x =
      (∑ j ∈ Finset.range k, vilenkinMartingalePartialSum m j f x) +
        vilenkinMartingalePartialSum m k f x := by
    rw [vilenkinMartingaleFejerMean_def, ← mul_assoc, mul_inv_cancel₀ hk1, one_mul,
      Finset.sum_range_succ]
  have h2 : (k : ℂ) * vilenkinMartingaleFejerMean m k f x =
      ∑ j ∈ Finset.range k, vilenkinMartingalePartialSum m j f x := by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · rw [vilenkinMartingaleFejerMean_def, ← mul_assoc,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk0), one_mul]
  rw [h1, h2]; ring

/-- Exact 0-indexed Abel summation identity expressing `vilenkinRieszLogMean m n f` in terms of
`vilenkinFejerMean` for `1 ≤ n`. -/
theorem vilenkinRieszLogMean_eq_abel_fejerMean (m : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n)
    (f : VilenkinGroup m → ℂ) (x : VilenkinGroup m) :
    vilenkinRieszLogMean m n f x =
      ((harmonic n : ℝ) : ℂ)⁻¹ *
        ((∑ j ∈ Finset.Icc 2 n, ((j - 1 : ℕ) : ℂ)⁻¹ * vilenkinFejerMean m j f x) +
          ((n + 1 : ℕ) : ℂ) / (n : ℂ) * vilenkinFejerMean m (n + 1) f x) := by
  rw [vilenkinRieszLogMean_def]; congr 1
  refine abel_sum_Icc_cesaro (vilenkinFejerMean_one m f x) (fun k ↦ ?_) hn
  have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have h1 : ((k + 1 : ℕ) : ℂ) * vilenkinFejerMean m (k + 1) f x =
      (∑ j ∈ Finset.range k, vilenkinPartialSum m j f x) + vilenkinPartialSum m k f x := by
    rw [vilenkinFejerMean_def, ← mul_assoc, mul_inv_cancel₀ hk1, one_mul, Finset.sum_range_succ]
  have h2 : (k : ℂ) * vilenkinFejerMean m k f x =
      ∑ j ∈ Finset.range k, vilenkinPartialSum m j f x := by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · rw [vilenkinFejerMean_def, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk0), one_mul]
  rw [h1, h2]; ring

/-- Exact 0-indexed Abel summation identity expressing `vilenkinRieszLogKernel m n` in terms of
`vilenkinFejerKernel` for `1 ≤ n`. -/
theorem vilenkinRieszLogKernel_eq_abel_fejerKernel (m : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n)
    (x : VilenkinGroup m) :
    vilenkinRieszLogKernel m n x =
      ((harmonic n : ℝ) : ℂ)⁻¹ *
        ((∑ j ∈ Finset.Icc 2 n, ((j - 1 : ℕ) : ℂ)⁻¹ * vilenkinFejerKernel m j x) +
          ((n + 1 : ℕ) : ℂ) / (n : ℂ) * vilenkinFejerKernel m (n + 1) x) := by
  rw [vilenkinRieszLogKernel_def]; congr 1
  refine abel_sum_Icc_cesaro (vilenkinFejerKernel_one m x) (fun k ↦ ?_) hn
  have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have h1 : ((k + 1 : ℕ) : ℂ) * vilenkinFejerKernel m (k + 1) x =
      (∑ j ∈ Finset.range k, vilenkinDirichletKernel m j x) + vilenkinDirichletKernel m k x := by
    rw [vilenkinFejerKernel_def, ← mul_assoc, mul_inv_cancel₀ hk1, one_mul, Finset.sum_range_succ]
  have h2 : (k : ℂ) * vilenkinFejerKernel m k x =
      ∑ j ∈ Finset.range k, vilenkinDirichletKernel m j x := by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · rw [vilenkinFejerKernel_def, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk0), one_mul]
  rw [h1, h2]; ring

private lemma sum_Icc_two_inv_sub_one_add_succ_div_le_two_harmonic {n : ℕ} (hn : 1 ≤ n) :
    (∑ j ∈ Finset.Icc 2 n, ((j - 1 : ℕ) : ℝ)⁻¹) + ((n + 1 : ℕ) : ℝ) / (n : ℝ) ≤
      2 * (harmonic n : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hbij : ∑ j ∈ Finset.Icc 2 (m + 1), ((j - 1 : ℕ) : ℝ)⁻¹ = (harmonic m : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast
    refine Finset.sum_bij (fun j _ ↦ j - 1) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
      (fun i hi ↦ ⟨i + 1, ?_, by omega⟩) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_Icc] at hj ⊢; omega
    · simp only [Finset.mem_Icc] at hj₁ hj₂; omega
    · simp only [Finset.mem_Icc] at hi ⊢; omega
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hdiv : ((m + 1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 + (((m + 1 : ℕ) : ℝ))⁻¹ := by
    push_cast; field_simp [hm1_pos.ne']
  have hharm : (harmonic (m + 1) : ℝ) = (harmonic m : ℝ) + (((m + 1 : ℕ) : ℝ))⁻¹ := by
    rw [harmonic_succ]; push_cast; rfl
  have h1le : (1 : ℝ) ≤ (harmonic (m + 1) : ℝ) := one_le_harmonic_real (Nat.le_add_left 1 m)
  rw [hbij, hdiv, hharm]
  linarith

/-- Pointwise bound `‖R_n f(x)‖ₑ ≤ 2 * σ^* f(x)` for every `n : ℕ`. -/
theorem norm_vilenkinMartingaleRieszLogMean_le_two_mul_fejerMax (m : ℕ → ℕ) (n : ℕ)
    (f : ℕ → VilenkinGroup m → ℂ) (x : VilenkinGroup m) :
    ‖vilenkinMartingaleRieszLogMean m n f x‖ₑ ≤ 2 * vilenkinMartingaleFejerMax m f x := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hl_pos : 0 < (harmonic n : ℝ) := harmonic_real_pos hn1
    rw [vilenkinMartingaleRieszLogMean_eq_abel_fejerMean m hn1 f x, ← ofReal_norm, norm_mul,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg hl_pos.le]
    set M := vilenkinMartingaleFejerMax m f x
    have hterm_j : ∀ j : ℕ, ‖vilenkinMartingaleFejerMean m j f x‖ₑ ≤ M :=
      fun j ↦ le_vilenkinMartingaleFejerMax m f j x
    have hnorm_le : ENNReal.ofReal
          (‖(∑ j ∈ Finset.Icc 2 n, ((j - 1 : ℕ) : ℂ)⁻¹ * vilenkinMartingaleFejerMean m j f x) +
            ((n + 1 : ℕ) : ℂ) / (n : ℂ) * vilenkinMartingaleFejerMean m (n + 1) f x‖) ≤
        ENNReal.ofReal
          ((∑ j ∈ Finset.Icc 2 n, ((j - 1 : ℕ) : ℝ)⁻¹) + ((n + 1 : ℕ) : ℝ) / (n : ℝ)) * M := by
      have htri : ‖(∑ j ∈ Finset.Icc 2 n,
              ((j - 1 : ℕ) : ℂ)⁻¹ * vilenkinMartingaleFejerMean m j f x) +
            ((n + 1 : ℕ) : ℂ) / (n : ℂ) * vilenkinMartingaleFejerMean m (n + 1) f x‖ ≤
          (∑ j ∈ Finset.Icc 2 n, ((j - 1 : ℕ) : ℝ)⁻¹ * ‖vilenkinMartingaleFejerMean m j f x‖) +
            ((n + 1 : ℕ) : ℝ) / (n : ℝ) * ‖vilenkinMartingaleFejerMean m (n + 1) f x‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [norm_mul, norm_inv, Complex.norm_natCast]
        · rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
      refine (ENNReal.ofReal_le_ofReal htri).trans ?_
      rw [ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity),
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      have hsum_le : (∑ j ∈ Finset.Icc 2 n,
            ENNReal.ofReal (((j - 1 : ℕ) : ℝ)⁻¹ * ‖vilenkinMartingaleFejerMean m j f x‖)) ≤
          (∑ j ∈ Finset.Icc 2 n, ENNReal.ofReal (((j - 1 : ℕ) : ℝ)⁻¹)) * M := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [ENNReal.ofReal_mul (by positivity), ofReal_norm]
        exact mul_le_mul_of_nonneg_left (hterm_j j) zero_le
      have hbd_le : ENNReal.ofReal
            (((n + 1 : ℕ) : ℝ) / (n : ℝ) * ‖vilenkinMartingaleFejerMean m (n + 1) f x‖) ≤
          ENNReal.ofReal (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * M := by
        rw [ENNReal.ofReal_mul (by positivity), ofReal_norm]
        exact mul_le_mul_of_nonneg_left (hterm_j (n + 1)) zero_le
      refine (add_le_add hsum_le hbd_le).trans_eq ?_
      rw [← add_mul, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),
        ← ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)]
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hl_pos.le)]
    calc ENNReal.ofReal ((harmonic n : ℝ)⁻¹) * ENNReal.ofReal _
        ≤ ENNReal.ofReal ((harmonic n : ℝ)⁻¹) *
            (ENNReal.ofReal
              ((∑ j ∈ Finset.Icc 2 n, ((j - 1 : ℕ) : ℝ)⁻¹) +
                ((n + 1 : ℕ) : ℝ) / (n : ℝ)) * M) :=
          mul_le_mul_of_nonneg_left hnorm_le zero_le
      _ = ENNReal.ofReal ((harmonic n : ℝ)⁻¹ *
            ((∑ j ∈ Finset.Icc 2 n, ((j - 1 : ℕ) : ℝ)⁻¹) + ((n + 1 : ℕ) : ℝ) / (n : ℝ))) * M := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hl_pos.le)]
      _ ≤ ENNReal.ofReal 2 * M := by
          refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
          have h := sum_Icc_two_inv_sub_one_add_succ_div_le_two_harmonic hn1
          calc (harmonic n : ℝ)⁻¹ *
                ((∑ j ∈ Finset.Icc 2 n, ((j - 1 : ℕ) : ℝ)⁻¹) + ((n + 1 : ℕ) : ℝ) / (n : ℝ))
              ≤ (harmonic n : ℝ)⁻¹ * (2 * (harmonic n : ℝ)) :=
                mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hl_pos.le)
            _ = 2 := by field_simp [hl_pos.ne']
      _ = 2 * M := by rw [ENNReal.ofReal_ofNat]

/-- Pointwise maximal operator domination `R^* f(x) ≤ 2 * σ^* f(x)`. -/
theorem vilenkinMartingaleRieszLogMax_le_two_mul_fejerMax (m : ℕ → ℕ)
    (f : ℕ → VilenkinGroup m → ℂ) (x : VilenkinGroup m) :
    vilenkinMartingaleRieszLogMax m f x ≤ 2 * vilenkinMartingaleFejerMax m f x :=
  iSup_le fun n ↦ norm_vilenkinMartingaleRieszLogMean_le_two_mul_fejerMax m n f x

private lemma norm_vilenkinRieszLogKernel_le_abel (m : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n)
    (x : VilenkinGroup m) :
    ‖vilenkinRieszLogKernel m n x‖ ≤
      (harmonic n : ℝ)⁻¹ *
        ((∑ j ∈ Finset.Icc 2 n, ((j - 1 : ℕ) : ℝ)⁻¹ * ‖vilenkinFejerKernel m j x‖) +
          ((n + 1 : ℕ) : ℝ) / (n : ℝ) * ‖vilenkinFejerKernel m (n + 1) x‖) := by
  have hl_pos : 0 < (harmonic n : ℝ) := harmonic_real_pos hn
  rw [vilenkinRieszLogKernel_eq_abel_fejerKernel m hn x, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hl_pos.le]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_))
    (inv_nonneg.mpr hl_pos.le)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul, norm_inv, Complex.norm_natCast]
  · rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]

/-- Uniform $L^1(G_m)$ boundedness of Riesz logarithmic kernels:
`∫ x, ‖L_n(x)‖ ∂μ ≤ 2 * (9 / 4 * B^2 + 3 / 2)` on any bounded Vilenkin group (`2 ≤ m k ≤ B`). -/
theorem integral_norm_vilenkinRieszLogKernel_le {m : ℕ → ℕ} {B : ℕ}
    (hm : ∀ k, 2 ≤ m k) (hB : ∀ k, m k ≤ B) (n : ℕ) :
    ∫ x, ‖vilenkinRieszLogKernel m n x‖ ∂(vilenkinMeasure m) ≤
      2 * (9 / 4 * (B : ℝ) ^ 2 + 3 / 2) := by
  have : ∀ k, NeZero (m k) := fun k ↦ ⟨by have := hm k; omega⟩
  set C_K : ℝ := 9 / 4 * (B : ℝ) ^ 2 + 3 / 2
  have hCK_pos : 0 ≤ C_K := by positivity
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [vilenkinRieszLogKernel_zero, norm_zero, integral_zero]; positivity
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hl_pos : 0 < (harmonic n : ℝ) := harmonic_real_pos hn1
    let maj : VilenkinGroup m → ℝ := fun x ↦
      (harmonic n : ℝ)⁻¹ *
        ((∑ j ∈ Finset.Icc 2 n, ((j - 1 : ℕ) : ℝ)⁻¹ * ‖vilenkinFejerKernel m j x‖) +
          ((n + 1 : ℕ) : ℝ) / (n : ℝ) * ‖vilenkinFejerKernel m (n + 1) x‖)
    have hmaj_int : Integrable maj (vilenkinMeasure m) :=
      ((integrable_finsetSum _ fun j _ ↦
        (integrable_vilenkinFejerKernel (m := m) j).norm.const_mul _).add
          ((integrable_vilenkinFejerKernel (m := m) (n + 1)).norm.const_mul _)).const_mul _
    refine (integral_mono (integrable_vilenkinRieszLogKernel n).norm hmaj_int
      (norm_vilenkinRieszLogKernel_le_abel m hn1)).trans ?_
    dsimp only [maj]
    rw [integral_const_mul, integral_add
      (integrable_finsetSum _ fun j _ ↦
        (integrable_vilenkinFejerKernel (m := m) j).norm.const_mul _)
      ((integrable_vilenkinFejerKernel (m := m) (n + 1)).norm.const_mul _),
      integral_finsetSum _ fun j _ ↦
        (integrable_vilenkinFejerKernel (m := m) j).norm.const_mul _,
      integral_const_mul]
    have hsum_le : (∑ j ∈ Finset.Icc 2 n, ∫ x, ((j - 1 : ℕ) : ℝ)⁻¹ *
          ‖vilenkinFejerKernel m j x‖ ∂(vilenkinMeasure m)) ≤
        (∑ j ∈ Finset.Icc 2 n, ((j - 1 : ℕ) : ℝ)⁻¹) * C_K := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_norm_vilenkinFejerKernel_le hm hB j) (by positivity)
    have hbd_le : ((n + 1 : ℕ) : ℝ) / (n : ℝ) *
          ∫ x, ‖vilenkinFejerKernel m (n + 1) x‖ ∂(vilenkinMeasure m) ≤
        ((n + 1 : ℕ) : ℝ) / (n : ℝ) * C_K :=
      mul_le_mul_of_nonneg_left (integral_norm_vilenkinFejerKernel_le hm hB (n + 1)) (by positivity)
    calc (harmonic n : ℝ)⁻¹ * ((∑ j ∈ Finset.Icc 2 n, _) + _)
        ≤ (harmonic n : ℝ)⁻¹ * (((∑ j ∈ Finset.Icc 2 n, ((j - 1 : ℕ) : ℝ)⁻¹) +
            ((n + 1 : ℕ) : ℝ) / (n : ℝ)) * C_K) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hl_pos.le)
          linarith
      _ ≤ (harmonic n : ℝ)⁻¹ * ((2 * (harmonic n : ℝ)) * C_K) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (sum_Icc_two_inv_sub_one_add_succ_div_le_two_harmonic hn1) hCK_pos)
            (inv_nonneg.mpr hl_pos.le)
      _ = 2 * C_K := by field_simp [hl_pos.ne']

/-- Uniform $L^\infty(G_m)$ boundedness of Riesz logarithmic means: if `f` is integrable and
satisfies `‖f t‖ ≤ C` everywhere, then `‖R_n f(x)‖ ≤ 2 * (9 / 4 * B^2 + 3 / 2) * C`. -/
theorem norm_vilenkinRieszLogMean_le_of_norm_le {m : ℕ → ℕ} {B : ℕ}
    (hm : ∀ k, 2 ≤ m k) (hB : ∀ k, m k ≤ B) (n : ℕ)
    {f : VilenkinGroup m → ℂ} (hf : Integrable f (vilenkinMeasure m))
    {C : ℝ} (hC : ∀ t, ‖f t‖ ≤ C) (x : VilenkinGroup m) :
    ‖vilenkinRieszLogMean m n f x‖ ≤ 2 * (9 / 4 * (B : ℝ) ^ 2 + 3 / 2) * C := by
  have : ∀ k, NeZero (m k) := fun k ↦ ⟨by have := hm k; omega⟩
  have hC0 : 0 ≤ C := (norm_nonneg (f 0)).trans (hC 0)
  rw [vilenkinRieszLogMean_eq_integral_rieszLogKernel n hf x]
  have hsub := measurable_sub_left_vilenkin x
  have hint_sub : Integrable (fun t ↦ vilenkinRieszLogKernel m n (x - t)) (vilenkinMeasure m) :=
    Integrable.of_bound ((measurable_vilenkinRieszLogKernel m n).comp hsub).aestronglyMeasurable
      (n : ℝ) (Eventually.of_forall fun t ↦ norm_vilenkinRieszLogKernel_le_natCast m n (x - t))
  have hint_prod : Integrable (fun t ↦ f t * vilenkinRieszLogKernel m n (x - t))
      (vilenkinMeasure m) := by
    refine (hf.norm.const_mul (n : ℝ)).mono'
      (hf.aestronglyMeasurable.mul
        ((measurable_vilenkinRieszLogKernel m n).comp hsub).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ ?_)
    rw [norm_mul, mul_comm (n : ℝ)]
    exact mul_le_mul_of_nonneg_left (norm_vilenkinRieszLogKernel_le_natCast m n (x - t))
      (norm_nonneg _)
  have hshift : ∫ t, ‖vilenkinRieszLogKernel m n (x - t)‖ ∂(vilenkinMeasure m) =
      ∫ y, ‖vilenkinRieszLogKernel m n y‖ ∂(vilenkinMeasure m) := by
    have hmap := integral_map (μ := vilenkinMeasure m) hsub.aemeasurable
      (measurable_vilenkinRieszLogKernel m n).norm.aestronglyMeasurable
    rwa [(measurePreserving_sub_left_vilenkinMeasure m x).map_eq, eq_comm] at hmap
  calc ‖∫ t, f t * vilenkinRieszLogKernel m n (x - t) ∂(vilenkinMeasure m)‖
      ≤ ∫ t, ‖f t * vilenkinRieszLogKernel m n (x - t)‖ ∂(vilenkinMeasure m) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t, C * ‖vilenkinRieszLogKernel m n (x - t)‖ ∂(vilenkinMeasure m) :=
        integral_mono hint_prod.norm (hint_sub.norm.const_mul C) fun t ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _)
    _ = C * ∫ y, ‖vilenkinRieszLogKernel m n y‖ ∂(vilenkinMeasure m) := by
        rw [integral_const_mul, hshift]
    _ ≤ 2 * (9 / 4 * (B : ℝ) ^ 2 + 3 / 2) * C := by
        rw [mul_comm (2 * (9 / 4 * (B : ℝ) ^ 2 + 3 / 2))]
        exact mul_le_mul_of_nonneg_left (integral_norm_vilenkinRieszLogKernel_le hm hB n) hC0

end Papers.arxiv_1410_7975
