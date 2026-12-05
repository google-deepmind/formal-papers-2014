module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Van Tien Nguyen, "Numerical analysis of the rescaling method for parabolic problems with blow-up
in finite time", arXiv:1403.7547 (Phys. D: Nonlinear Phenomena 339, 2016, pp. 49-62, DOI:
10.1016/j.physd.2016.09.002), https://arxiv.org/abs/1403.7547. Original paper copyright (c) 2014
Van Tien Nguyen, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.IntegralEquation.Volterra.SingularGronwall
public import PaperLib.Probability.JumpDirichletHeatKernel.IntervalHeatKernel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dirichlet Heat Semigroup and Weakly Singular Volterra–Gronwall
(`arXiv:1403.7547`, Appendix A)

This module provides the contraction and singular Volterra–Gronwall ingredients for Appendix A
Proposition A.1 (`\label{prop:reg}`, `Num14.tex` lines 1028–1109) of Van Tien Nguyen,
*"Numerical analysis of the rescaling method for parabolic problems with blow-up in finite time"*
(`arXiv:1403.7547`, `Num14.tex`), together with a counterexample to
the explicit exponential Volterra constants printed on lines 1066, 1088, and 1107:

1. `dirichletHeatSemigroup` and `dirichletHeatSemigroup_sup_le`: the 1D Dirichlet heat semigroup
   $e^{t \Delta}$ on $\Omega = (-a, a)$ constructed from `ProbabilityTheory.dirichlet1DKernel`,
   and its $L^\infty$ contraction estimate `\eqref{eq:rePa}`.
2. `singular_volterra_gronwall` and `singular_volterra_gronwall_le`: the weakly singular
   $(t - s)^{-1/2}$ Volterra–Gronwall inequality used in `Num14.tex` lines 1065, 1088, and 1107,
   including uniformity over truncated intervals $[0, T'] \subseteq [0, T_0]$.
3. `integral_inv_sqrt_sub_le`: bound $\int_0^t (t - s)^{-1/2}\,ds \le 2\sqrt{T_0}$.
4. `counterexample_appendixA_volterra_constant`: explicit counterexample to the printed
   exponential constants on `Num14.tex` lines 1066, 1088, and 1107.

## Main declarations

* `Papers.«arxiv-1403.7547».dirichletHeatSemigroup`: 1D Dirichlet heat semigroup $e^{t \Delta}$ on
  $(-a, a)$.
* `Papers.«arxiv-1403.7547».dirichletHeatSemigroup_sup_le`: $L^\infty$ contraction
  $\|e^{t \Delta} \varphi\|_{L^\infty(-a, a)} \le \|\varphi\|_{L^\infty([-a, a])}$
  (`\eqref{eq:rePa}`).
* `Papers.«arxiv-1403.7547».singular_volterra_gronwall`: weakly singular $(t - s)^{-1/2}$
  Volterra–Gronwall inequality.
* `Papers.«arxiv-1403.7547».singular_volterra_gronwall_le`: uniform version over sub-intervals
  $[0, T'] \subseteq [0, T_0]$.
* `Papers.«arxiv-1403.7547».integral_inv_sqrt_sub_le`: bound $\int_0^t (t - s)^{-1/2}\,ds \le
  2\sqrt{T_0}$.
* `Papers.«arxiv-1403.7547».counterexample_appendixA_volterra_constant`: explicit counterexample to
  the printed exponential constants on `Num14.tex` lines 1066, 1088, and 1107.

## Source correspondence

* `Num14.tex`:
  * Appendix A, Proposition A.1 `\label{prop:reg}`, Eq. (64) (`\label{eq:rePa}`, lines 1050–1109).

## Formalization notes

* In `Num14.tex` lines 1066, 1088, and 1107, the proof writes explicit exponential constants
  $2 C_1 e^{C_1 \sqrt{T_0}}$ and $2 C_2 e^{C_2 (T_0 + 2\sqrt{T_0})}$ for the singular Volterra
  inequalities $f(t) \le C_1 + C_1 \int_0^t \frac{f(s)}{\sqrt{t - s}}\,ds$ and
  $f(t) \le C_2 + C_2 \int_0^t (1 + \frac{1}{\sqrt{t - s}}) f(s)\,ds$; as verified by
  `counterexample_appendixA_volterra_constant`, $C = 10$, $T_0 = 1$, $f(t) = 10 e^{50 t}$
  satisfies both Volterra inequalities on $[0, 1]$ while $20 e^{10} < 20 e^{30} < 10 e^{50} =
  f(1)$. The proposition statement itself (lines 1040, 1042) claims only existence of a uniform
  bound $C = C(C_0, C_u, T_0, p, q, \beta)$, which holds unconditionally via
  `singular_volterra_gronwall`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1403_7547

open Filter MeasureTheory ProbabilityTheory Real Set Topology

section HeatSemigroup

/-- The 1D Dirichlet heat semigroup $(e^{t \Delta} \varphi)(x)$ on $\Omega = (-a, a)$ for
$\partial_t u = \partial_{xx} u$, defined via the Brownian Dirichlet kernel
`ProbabilityTheory.dirichlet1DKernel` evaluated at variance $2 t$. -/
def dirichletHeatSemigroup (a t : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < t then
    ∫ y in (-a)..a, ProbabilityTheory.dirichlet1DKernel a (2 * t) x y * φ y
  else
    φ x

/-- Full-line integral of the variance-$2t$ Gaussian kernel equals $1$. -/
private lemma integral_gauss1D_two_mul_sub {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ∫ y : ℝ, ProbabilityTheory.gauss1D (2 * t) (x - y) = 1 := by
  have ht2 : 0 < 2 * t := by positivity
  have hrew : (fun y : ℝ ↦ ProbabilityTheory.gauss1D (2 * t) (x - y)) =
      fun y : ℝ ↦ (2 * Real.pi * (2 * t)) ^ (-(1 : ℝ) / 2) *
        Real.exp (-((4 * t)⁻¹) * (y - x) ^ 2) := by
    ext y
    rw [ProbabilityTheory.gauss1D_formula ht2]
    congr 2
    field_simp [ht.ne']
    ring
  rw [hrew, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub_right_eq_self
      (f := fun y : ℝ ↦ Real.exp (-((4 * t)⁻¹) * y ^ 2)) x,
    integral_gaussian]
  have h1 : (2 * Real.pi * (2 * t)) ^ (-(1 : ℝ) / 2) = (Real.sqrt (4 * Real.pi * t))⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow]
    congr 1; ring_nf
  have h2 : Real.sqrt (Real.pi / (4 * t)⁻¹) = Real.sqrt (4 * Real.pi * t) := by
    congr 1; field_simp [ht.ne']
  rw [h1, h2, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']

/-- **Dirichlet heat semigroup $L^\infty$ contraction (`\eqref{eq:rePa}`, `Num14.tex` line 1061)**:
$\|e^{t \Delta} \varphi\|_{L^\infty(-a, a)} \le \|\varphi\|_{L^\infty([-a, a])}$ for all $a > 0$,
$t \ge 0$, and continuous $\varphi : [-a, a] \to \mathbb{R}$. -/
theorem dirichletHeatSemigroup_sup_le {a t M : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (hM : 0 ≤ M)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Set.Icc (-a) a))
    (hφ_bd : ∀ y ∈ Set.Icc (-a) a, |φ y| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Ioo (-a) a) :
    |dirichletHeatSemigroup a t φ x| ≤ M := by
  dsimp [dirichletHeatSemigroup]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [lt_self_iff_false, ↓reduceIte]
    exact hφ_bd x (Ioo_subset_Icc_self hx)
  · simp only [ht_pos, ↓reduceIte]
    have ht2 : 0 < 2 * t := by positivity
    have hgauss_nn : ∀ y : ℝ, 0 ≤ ProbabilityTheory.gauss1D (2 * t) (x - y) := by
      intro y; rw [ProbabilityTheory.gauss1D_formula ht2]; positivity
    have hK_cont : ContinuousOn (fun y ↦ ProbabilityTheory.dirichlet1DKernel a (2 * t) x y)
        (Set.Icc (-a) a) :=
      (ProbabilityTheory.continuousOn_dirichlet1DKernel ha).comp
        (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
        (fun _ _ ↦ ⟨ht2, trivial, trivial⟩)
    have hprod_int : IntervalIntegrable
        (fun y ↦ |ProbabilityTheory.dirichlet1DKernel a (2 * t) x y * φ y|) volume (-a) a := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      exact (hK_cont.mul hφ_cont).abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hg_int :
        Integrable (fun y : ℝ ↦ M * ProbabilityTheory.gauss1D (2 * t) (x - y)) volume := by
      have hrew : (fun y : ℝ ↦ M * ProbabilityTheory.gauss1D (2 * t) (x - y)) =
          fun y : ℝ ↦ (M * (2 * Real.pi * (2 * t)) ^ (-(1 : ℝ) / 2)) *
            Real.exp (-((4 * t)⁻¹) * (y - x) ^ 2) := by
        ext y
        rw [ProbabilityTheory.gauss1D_formula ht2]
        have hexp : -(x - y) ^ 2 / (2 * (2 * t)) = -((4 * t)⁻¹) * (y - x) ^ 2 := by
          field_simp [ht_pos.ne']; ring
        rw [hexp, ← mul_assoc]
      rw [hrew]
      have hgauss_int := integrable_exp_neg_mul_sq (by positivity : 0 < (4 * t)⁻¹)
      exact (hgauss_int.comp_sub_right x).const_mul _
    have habs_int : |∫ y in (-a)..a, ProbabilityTheory.dirichlet1DKernel a (2 * t) x y * φ y| ≤
        ∫ y in (-a)..a, |ProbabilityTheory.dirichlet1DKernel a (2 * t) x y * φ y| :=
      intervalIntegral.abs_integral_le_integral_abs (by linarith)
    have hae_le : ∀ᵐ y ∂volume, y ∈ Set.Ioc (-a) a →
        |ProbabilityTheory.dirichlet1DKernel a (2 * t) x y * φ y| ≤
          M * ProbabilityTheory.gauss1D (2 * t) (x - y) := by
      have hae_ne : ∀ᵐ y ∂volume, y ≠ a := ae_iff.mpr (by simp)
      filter_upwards [hae_ne] with y hya hy
      have hy_oo : y ∈ Set.Ioo (-a) a := ⟨hy.1, lt_of_le_of_ne hy.2 hya⟩
      have hK_nn : 0 ≤ ProbabilityTheory.dirichlet1DKernel a (2 * t) x y :=
        ProbabilityTheory.dirichlet1DKernel_nonneg ha ht2 hx hy_oo
      have hK_le : ProbabilityTheory.dirichlet1DKernel a (2 * t) x y ≤
          ProbabilityTheory.gauss1D (2 * t) (x - y) :=
        ProbabilityTheory.dirichlet1DKernel_le_gauss1D ha ht2 hx hy_oo
      rw [abs_mul, abs_of_nonneg hK_nn]
      calc
        ProbabilityTheory.dirichlet1DKernel a (2 * t) x y * |φ y|
          ≤ ProbabilityTheory.gauss1D (2 * t) (x - y) * M :=
            mul_le_mul hK_le (hφ_bd y (Ioo_subset_Icc_self hy_oo)) (abs_nonneg _) (hgauss_nn y)
        _ = M * ProbabilityTheory.gauss1D (2 * t) (x - y) := by ring
    have hmono1 : ∫ y in (-a)..a, |ProbabilityTheory.dirichlet1DKernel a (2 * t) x y * φ y| ≤
        ∫ y in (-a)..a, M * ProbabilityTheory.gauss1D (2 * t) (x - y) := by
      have ha_le : (-a) ≤ a := by linarith
      rw [intervalIntegral.integral_of_le ha_le, intervalIntegral.integral_of_le ha_le]
      exact setIntegral_mono_ae_restrict hprod_int.1 hg_int.integrableOn
        ((ae_restrict_iff' measurableSet_Ioc).mpr hae_le)
    have hmono2 : ∫ y in (-a)..a, M * ProbabilityTheory.gauss1D (2 * t) (x - y) ≤
        ∫ y : ℝ, M * ProbabilityTheory.gauss1D (2 * t) (x - y) := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_le_integral hg_int (Eventually.of_forall fun y ↦ ?_)
      exact mul_nonneg hM (hgauss_nn y)
    calc
      |∫ y in (-a)..a, ProbabilityTheory.dirichlet1DKernel a (2 * t) x y * φ y|
        ≤ ∫ y : ℝ, M * ProbabilityTheory.gauss1D (2 * t) (x - y) :=
          habs_int.trans (hmono1.trans hmono2)
      _ = M * ∫ y : ℝ, ProbabilityTheory.gauss1D (2 * t) (x - y) :=
          MeasureTheory.integral_const_mul _ _
      _ = M := by rw [integral_gauss1D_two_mul_sub ht_pos x, mul_one]

end HeatSemigroup

section SingularGronwall

/-- Picard iteration sequence
$K_0(t) = 0$, $K_{n+1}(t) = B \int_0^t \frac{A + K_n(s)}{\sqrt{t - s}}\,ds$
for the weakly singular Volterra–Gronwall inequality. -/
private noncomputable def singularPicardIter (A B : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, t => B * ∫ s in (0 : ℝ)..t, (A + singularPicardIter A B n s) / Real.sqrt (t - s)

private lemma singularPicardIter_nonneg {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∀ (n : ℕ) {t : ℝ}, 0 ≤ t → 0 ≤ singularPicardIter A B n t
  | 0, _, _ => le_rfl
  | n + 1, t, ht => by
      dsimp [singularPicardIter]
      refine mul_nonneg hB (intervalIntegral.integral_nonneg ht fun s hs ↦ ?_)
      exact div_nonneg (add_nonneg hA (singularPicardIter_nonneg hA hB n hs.1))
        (Real.sqrt_nonneg _)

private lemma singularPicardIter_mono_time {T₀ A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∀ n : ℕ, MonotoneOn (singularPicardIter A B n) (Set.Icc 0 T₀)
  | 0 => fun _ _ _ _ _ ↦ le_rfl
  | n + 1 => by
      have ih := singularPicardIter_mono_time (T₀ := T₀) hA hB n
      have h_inner_nn : ∀ s ∈ Set.Icc 0 T₀, 0 ≤ A + singularPicardIter A B n s := fun s hs ↦
        add_nonneg hA (singularPicardIter_nonneg hA hB n hs.1)
      have h_inner_mono :
          MonotoneOn (fun s ↦ A + singularPicardIter A B n s) (Set.Icc 0 T₀) :=
        fun _ hs₁ _ hs₂ h12 ↦ add_le_add_right (ih hs₁ hs₂ h12) A
      intro t₁ ht₁ t₂ ht₂ h12
      dsimp [singularPicardIter]
      exact mul_le_mul_of_nonneg_left
        (MeasureTheory.integral_inv_sqrt_mul_le_of_monotone
          h_inner_nn h_inner_mono ht₁.1 h12 ht₂.2)
        hB

private lemma singularPicardIter_mono_nat {T₀ A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∀ (n : ℕ) {t : ℝ}, t ∈ Set.Icc 0 T₀ →
      singularPicardIter A B n t ≤ singularPicardIter A B (n + 1) t
  | 0, t, ht => singularPicardIter_nonneg hA hB 1 ht.1
  | n + 1, t, ht => by
      dsimp [singularPicardIter]
      refine mul_le_mul_of_nonneg_left ?_ hB
      have hn_mono : MonotoneOn (fun s ↦ A + singularPicardIter A B n s) (Set.Icc 0 T₀) :=
        fun _ hs₁ _ hs₂ h12 ↦
          add_le_add_right (singularPicardIter_mono_time hA hB n hs₁ hs₂ h12) A
      have hn1_mono :
          MonotoneOn (fun s ↦ A + singularPicardIter A B (n + 1) s) (Set.Icc 0 T₀) :=
        fun _ hs₁ _ hs₂ h12 ↦
          add_le_add_right (singularPicardIter_mono_time hA hB (n + 1) hs₁ hs₂ h12) A
      have h_sub_Icc : Set.uIcc 0 t ⊆ Set.Icc 0 T₀ := by
        rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
      have h_meas1 : AEStronglyMeasurable (fun s ↦ A + singularPicardIter A B n s)
          (volume.restrict (Set.Ioc 0 t)) := by
        have hm := ((hn_mono.mono h_sub_Icc).intervalIntegrable (μ := volume)).aestronglyMeasurable
        simpa [uIoc_of_le ht.1] using hm
      have h_meas2 : AEStronglyMeasurable (fun s ↦ A + singularPicardIter A B (n + 1) s)
          (volume.restrict (Set.Ioc 0 t)) := by
        have hm :=
          ((hn1_mono.mono h_sub_Icc).intervalIntegrable (μ := volume)).aestronglyMeasurable
        simpa [uIoc_of_le ht.1] using hm
      have h_int1 := MeasureTheory.intervalIntegrable_div_sqrt_sub_of_bounded ht.1
        (B := A + singularPicardIter A B n t) h_meas1
        (fun s hs ↦ by
          have hs_nn := add_nonneg hA (singularPicardIter_nonneg hA hB n hs.1.le)
          rw [Real.norm_eq_abs, abs_of_nonneg hs_nn]
          exact hn_mono ⟨hs.1.le, hs.2.trans ht.2⟩ ht hs.2)
      have h_int2 := MeasureTheory.intervalIntegrable_div_sqrt_sub_of_bounded ht.1
        (B := A + singularPicardIter A B (n + 1) t) h_meas2
        (fun s hs ↦ by
          have hs_nn := add_nonneg hA (singularPicardIter_nonneg hA hB (n + 1) hs.1.le)
          rw [Real.norm_eq_abs, abs_of_nonneg hs_nn]
          exact hn1_mono ⟨hs.1.le, hs.2.trans ht.2⟩ ht hs.2)
      refine intervalIntegral.integral_mono_on ht.1 h_int1 h_int2 fun s hs ↦ ?_
      refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      exact add_le_add_right
        (singularPicardIter_mono_nat hA hB n ⟨hs.1, hs.2.trans ht.2⟩) A

/-- **Uniform weakly singular $(t - s)^{-1/2}$ Volterra–Gronwall inequality** across sub-intervals
$[0, T'] \subseteq [0, T_0]$: the uniform bound $M \ge 0$ depends only on $(T_0, A, B)$ and holds
simultaneously for every $T' \in (0, T_0]$ and every $f \in C([0, T'], \mathbb{R}_{\ge 0})$
satisfying $f(t) \le A + B \int_0^t \frac{f(s)}{\sqrt{t - s}}\,ds$ on $[0, T']$. -/
theorem singular_volterra_gronwall_le {T₀ A B : ℝ} (hT₀ : 0 < T₀) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {T' : ℝ}, 0 < T' → T' ≤ T₀ → ∀ {f : ℝ → ℝ},
      ContinuousOn f (Set.Icc 0 T') →
      (∀ t ∈ Set.Icc 0 T', 0 ≤ f t) →
      (∀ t ∈ Set.Icc 0 T', f t ≤ A + B * ∫ s in (0 : ℝ)..t, f s / Real.sqrt (t - s)) →
      ∀ t ∈ Set.Icc 0 T', f t ≤ M := by
  obtain ⟨B_pic, hB_pic_nn, hB_pic⟩ := MeasureTheory.exists_uniform_bound_of_singular_picard_ineq
    hT₀.le hB hA (K := singularPicardIter A B)
    (fun _ _ ↦ rfl)
    (fun n _ ht ↦ singularPicardIter_nonneg hA hB n ht.1)
    (fun n ↦ singularPicardIter_mono_time hA hB n)
    (fun _ _ _ ↦ le_rfl)
  refine ⟨A + B_pic, add_nonneg hA hB_pic_nn, ?_⟩
  intro T' hT' hT'_le f hf_cont hf_nn hf_ineq
  let K_lim : ℝ → ℝ := fun t ↦ ⨆ n : ℕ, singularPicardIter A B n t
  have hK_bdd :
      ∀ t ∈ Set.Icc 0 T', BddAbove (Set.range fun n : ℕ ↦ singularPicardIter A B n t) := by
    intro t ht; exact ⟨B_pic, by rintro _ ⟨n, rfl⟩; exact hB_pic n t ⟨ht.1, ht.2.trans hT'_le⟩⟩
  have hK_lim_nn : ∀ t ∈ Set.Icc 0 T', 0 ≤ K_lim t := fun t ht ↦
    (singularPicardIter_nonneg hA hB 0 ht.1).trans (le_ciSup (hK_bdd t ht) 0)
  have hK_lim_le : ∀ t ∈ Set.Icc 0 T', K_lim t ≤ B_pic := fun t ht ↦
    ciSup_le fun n ↦ hB_pic n t ⟨ht.1, ht.2.trans hT'_le⟩
  have hK_lim_mono : MonotoneOn K_lim (Set.Icc 0 T') := fun t₁ ht₁ t₂ ht₂ h12 ↦
    ciSup_le fun n ↦ (singularPicardIter_mono_time hA hB n ht₁ ht₂ h12).trans
      (le_ciSup (hK_bdd t₂ ht₂) n)
  have hK_lim_fixed : ∀ t ∈ Set.Icc 0 T',
      K_lim t = B * ∫ s in (0 : ℝ)..t, (A + K_lim s) / Real.sqrt (t - s) := by
    intro t ht
    have htend_lhs :
        Tendsto (fun n : ℕ ↦ singularPicardIter A B (n + 1) t) atTop (𝓝 (K_lim t)) :=
      (tendsto_atTop_ciSup (fun m n hmn ↦ by
        induction hmn with
        | refl => exact le_rfl
        | step _ ih => exact ih.trans (singularPicardIter_mono_nat hA hB _ ht))
        (hK_bdd t ht)).comp (tendsto_add_atTop_nat 1)
    have htend_int : Tendsto
        (fun n : ℕ ↦ ∫ s in (0 : ℝ)..t, (A + singularPicardIter A B n s) / Real.sqrt (t - s))
        atTop (𝓝 (∫ s in (0 : ℝ)..t, (A + K_lim s) / Real.sqrt (t - s))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun s ↦ (A + B_pic) / Real.sqrt (t - s))
        (Eventually.of_forall fun n ↦ ?_)
        (Eventually.of_forall fun n ↦ ?_)
        ((MeasureTheory.intervalIntegrable_inv_sqrt_sub ht.1).const_mul (A + B_pic) |>.congr
          fun s _ ↦ by ring)
        ?_
      · have hn_mono : MonotoneOn (fun s ↦ A + singularPicardIter A B n s) (Set.Icc 0 T') :=
          fun _ hs₁ _ hs₂ h12 ↦
            add_le_add_right (singularPicardIter_mono_time hA hB n hs₁ hs₂ h12) A
        have h_sub_Icc : Set.uIcc 0 t ⊆ Set.Icc 0 T' := by
          rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
        have h_meas : AEStronglyMeasurable (fun s ↦ A + singularPicardIter A B n s)
            (volume.restrict (Set.Ioc 0 t)) := by
          have hm :=
            ((hn_mono.mono h_sub_Icc).intervalIntegrable (μ := volume)).aestronglyMeasurable
          simpa [uIoc_of_le ht.1] using hm
        have h_sub_int := MeasureTheory.intervalIntegrable_div_sqrt_sub_of_bounded ht.1
          (B := A + singularPicardIter A B n t) h_meas
          (fun s hs ↦ by
            have hs_nn := add_nonneg hA (singularPicardIter_nonneg hA hB n hs.1.le)
            rw [Real.norm_eq_abs, abs_of_nonneg hs_nn]
            exact hn_mono ⟨hs.1.le, hs.2.trans ht.2⟩ ht hs.2)
        simpa [uIoc_of_le ht.1] using h_sub_int.aestronglyMeasurable
      · filter_upwards with s hs
        rw [uIoc_of_le ht.1] at hs
        have hs_mem : s ∈ Set.Icc 0 T' := ⟨hs.1.le, hs.2.trans ht.2⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg
          (add_nonneg hA (singularPicardIter_nonneg hA hB n hs_mem.1)) (Real.sqrt_nonneg _))]
        exact div_le_div_of_nonneg_right
          (add_le_add_right (hB_pic n s ⟨hs_mem.1, hs_mem.2.trans hT'_le⟩) A)
          (Real.sqrt_nonneg _)
      · filter_upwards with s hs
        rw [uIoc_of_le ht.1] at hs
        have hs_mem : s ∈ Set.Icc 0 T' := ⟨hs.1.le, hs.2.trans ht.2⟩
        have hpt := tendsto_atTop_ciSup (fun m n hmn ↦ by
          induction hmn with
          | refl => exact le_rfl
          | step _ ih => exact ih.trans (singularPicardIter_mono_nat hA hB _ hs_mem))
          (hK_bdd s hs_mem)
        exact (tendsto_const_nhds.add hpt).div_const _
    exact tendsto_nhds_unique htend_lhs (htend_int.const_mul B)
  -- Excess function u(t) = max(f(t) - (A + K_lim(t)), 0) satisfies homogeneous singular Volterra
  let u : ℝ → ℝ := fun t ↦ max (f t - (A + K_lim t)) 0
  have hu_nn : ∀ t ∈ Set.Icc 0 T', 0 ≤ u t := fun _ _ ↦ le_max_right _ _
  obtain ⟨M_f, hM_f⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := T')).exists_bound_of_continuousOn hf_cont
  simp only [Real.norm_eq_abs] at hM_f
  have hu_bdd : ∀ t ∈ Set.Icc 0 T', u t ≤ max M_f 0 := fun t ht ↦
    max_le (by linarith [(abs_le.mp (hM_f t ht)).2, hA, hK_lim_nn t ht, le_max_left M_f 0])
      (le_max_right _ _)
  have hK_lim_int : IntervalIntegrable K_lim volume 0 T' :=
    (hK_lim_mono.mono (by rw [uIcc_of_le hT'.le])).intervalIntegrable (μ := volume)
  have hf_int : IntervalIntegrable f volume 0 T' :=
    (hf_cont.mono (by rw [uIcc_of_le hT'.le])).intervalIntegrable
  have hu_int : IntervalIntegrable u volume 0 T' := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT'.le]
    exact (hf_int.1.sub (intervalIntegrable_const.add hK_lim_int).1).sup
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
  have hu_ineq : ∀ t ∈ Set.Icc 0 T', u t ≤ B * ∫ s in (0 : ℝ)..t, u s / Real.sqrt (t - s) := by
    intro t ht
    refine max_le ?_ (mul_nonneg hB (intervalIntegral.integral_nonneg ht.1 fun s _ ↦
      div_nonneg (le_max_right _ _) (Real.sqrt_nonneg _)))
    have hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 t)) := by
      have hm := (hf_int.mono_set
        (uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ht.1 ht.2))).aestronglyMeasurable
      simpa [uIoc_of_le ht.1] using hm
    have hf_sub_int : IntervalIntegrable (fun s ↦ f s / Real.sqrt (t - s)) volume 0 t :=
      MeasureTheory.intervalIntegrable_div_sqrt_sub_of_bounded ht.1
        (B := max M_f 0) hf_meas
        (fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn s ⟨hs.1.le, hs.2.trans ht.2⟩)]
          exact ((abs_le.mp (hM_f s ⟨hs.1.le, hs.2.trans ht.2⟩)).2).trans (le_max_left _ _))
    have hK_sub_mono : MonotoneOn (fun s ↦ A + K_lim s) (Set.Icc 0 T') :=
      fun _ hs₁ _ hs₂ h12 ↦ add_le_add_right (hK_lim_mono hs₁ hs₂ h12) A
    have hK_sub_Icc : Set.uIcc 0 t ⊆ Set.Icc 0 T' := by
      rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
    have hK_meas :
        AEStronglyMeasurable (fun s ↦ A + K_lim s) (volume.restrict (Set.Ioc 0 t)) := by
      have hm :=
        ((hK_sub_mono.mono hK_sub_Icc).intervalIntegrable (μ := volume)).aestronglyMeasurable
      simpa [uIoc_of_le ht.1] using hm
    have hK_sub_int :
        IntervalIntegrable (fun s ↦ (A + K_lim s) / Real.sqrt (t - s)) volume 0 t :=
      MeasureTheory.intervalIntegrable_div_sqrt_sub_of_bounded ht.1
        (B := A + B_pic) hK_meas
        (fun s hs ↦ by
          have hs_nn := add_nonneg hA (hK_lim_nn s ⟨hs.1.le, hs.2.trans ht.2⟩)
          rw [Real.norm_eq_abs, abs_of_nonneg hs_nn]
          exact add_le_add_right (hK_lim_le s ⟨hs.1.le, hs.2.trans ht.2⟩) A)
    have hu_meas : AEStronglyMeasurable u (volume.restrict (Set.Ioc 0 t)) := by
      have hm := (hu_int.mono_set
        (uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ht.1 ht.2))).aestronglyMeasurable
      simpa [uIoc_of_le ht.1] using hm
    have hu_sub_int : IntervalIntegrable (fun s ↦ u s / Real.sqrt (t - s)) volume 0 t :=
      MeasureTheory.intervalIntegrable_div_sqrt_sub_of_bounded ht.1
        (B := max M_f 0) hu_meas
        (fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hu_nn s ⟨hs.1.le, hs.2.trans ht.2⟩)]
          exact hu_bdd s ⟨hs.1.le, hs.2.trans ht.2⟩)
    have hdiff_int : (∫ s in (0 : ℝ)..t, f s / Real.sqrt (t - s)) -
        (∫ s in (0 : ℝ)..t, (A + K_lim s) / Real.sqrt (t - s)) ≤
        ∫ s in (0 : ℝ)..t, u s / Real.sqrt (t - s) := by
      rw [← intervalIntegral.integral_sub hf_sub_int hK_sub_int]
      refine intervalIntegral.integral_mono_on ht.1 (hf_sub_int.sub hK_sub_int) hu_sub_int
        fun s _ ↦ ?_
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
    calc
      f t - (A + K_lim t)
        ≤ (A + B * ∫ s in (0 : ℝ)..t, f s / Real.sqrt (t - s)) -
            (A + B * ∫ s in (0 : ℝ)..t, (A + K_lim s) / Real.sqrt (t - s)) :=
          sub_le_sub (hf_ineq t ht) (by rw [hK_lim_fixed t ht])
      _ = B * ((∫ s in (0 : ℝ)..t, f s / Real.sqrt (t - s)) -
            (∫ s in (0 : ℝ)..t, (A + K_lim s) / Real.sqrt (t - s))) := by ring
      _ ≤ B * ∫ s in (0 : ℝ)..t, u s / Real.sqrt (t - s) :=
          mul_le_mul_of_nonneg_left hdiff_int hB
  intro t ht
  have hu0 : u t = 0 := MeasureTheory.eq_zero_of_le_mul_integral_div_sqrt
    hB hu_nn hu_int hu_bdd hu_ineq t ht
  have hle0 : f t - (A + K_lim t) ≤ 0 := (max_eq_right_iff.mp hu0)
  linarith [hK_lim_le t ht]

/-- **Weakly singular $(t - s)^{-1/2}$ Volterra–Gronwall inequality** (`Num14.tex` lines 1065,
1088, 1107): if $T_0 > 0$, $A \ge 0$, $B \ge 0$, and $f \in C([0, T_0], \mathbb{R}_{\ge 0})$
satisfies $f(t) \le A + B \int_0^t \frac{f(s)}{\sqrt{t - s}}\,ds$ for all $t \in [0, T_0]$, then
there exists a uniform bound $M \ge 0$ (depending only on $A, B, T_0$) such that $f(t) \le M$ for
all $t \in [0, T_0]$. -/
theorem singular_volterra_gronwall {T₀ A B : ℝ} (hT₀ : 0 < T₀) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {f : ℝ → ℝ},
      ContinuousOn f (Set.Icc 0 T₀) →
      (∀ t ∈ Set.Icc 0 T₀, 0 ≤ f t) →
      (∀ t ∈ Set.Icc 0 T₀, f t ≤ A + B * ∫ s in (0 : ℝ)..t, f s / Real.sqrt (t - s)) →
      ∀ t ∈ Set.Icc 0 T₀, f t ≤ M :=
  let ⟨M, hM, hall⟩ := singular_volterra_gronwall_le hT₀ hA hB
  ⟨M, hM, hall hT₀ le_rfl⟩

end SingularGronwall

/-- Exact integral $\int_a^t (t - s)^{-1/2}\,ds = 2 \sqrt{t - a}$ for $a \le t$. -/
private lemma integral_inv_sqrt_sub_eq {a t : ℝ} (hat : a ≤ t) :
    ∫ s in a..t, (Real.sqrt (t - s))⁻¹ = 2 * Real.sqrt (t - a) := by
  rcases eq_or_lt_of_le hat with rfl | h_lt
  · simp
  · have hab : min a t < max a t := by
      simpa [min_eq_left hat, max_eq_right hat] using h_lt
    have hderiv : ∀ s ∈ Set.Ioo (min a t) (max a t),
        HasDerivAt (fun r ↦ -2 * Real.sqrt (t - r)) ((Real.sqrt (t - s))⁻¹) s := by
      intro s hs
      rw [min_eq_left hat, max_eq_right hat] at hs
      have hts : 0 < t - s := sub_pos.mpr hs.2
      have hsqrt_ne : Real.sqrt (t - s) ≠ 0 := (Real.sqrt_pos.mpr hts).ne'
      have hd1 : HasDerivAt (fun r ↦ t - r) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub t
      have hd2 : HasDerivAt (fun r ↦ Real.sqrt (t - r))
          ((1 / (2 * Real.sqrt (t - s))) * (-1)) s :=
        (Real.hasDerivAt_sqrt hts.ne').comp s hd1
      refine (hd2.const_mul (-2 : ℝ)).congr_deriv ?_
      field_simp [hsqrt_ne]
    have hcont : Continuous (fun r ↦ -2 * Real.sqrt (t - r)) :=
      continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_id))
    have hint_raw : IntervalIntegrable (fun u ↦ (Real.sqrt ((t - a) - u))⁻¹) volume 0 (t - a) :=
      MeasureTheory.intervalIntegrable_inv_sqrt_sub (sub_nonneg.mpr hat)
    have hint_shift : IntervalIntegrable (fun s ↦ (Real.sqrt (t - s))⁻¹) volume a t := by
      have h1 := hint_raw.comp_sub_right a
      simp only [zero_add, sub_add_cancel] at h1
      refine h1.congr fun s _ ↦ ?_
      congr 2; ring
    have hint_mm : IntervalIntegrable (fun x ↦ (Real.sqrt (t - x))⁻¹) volume
        (min a t) (max a t) := by
      simpa [min_eq_left hat, max_eq_right hat] using hint_shift
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hab hderiv
      hint_mm
      ((hcont.tendsto _).mono_left nhdsWithin_le_nhds)
      ((hcont.tendsto _).mono_left nhdsWithin_le_nhds)
    simp only [min_eq_left hat, max_eq_right hat, sub_self, Real.sqrt_zero,
      mul_zero, zero_sub] at hftc
    linarith only [hftc]

/-- Explicit integral bound $\int_0^t (t - s)^{-1/2}\,ds \le 2 \sqrt{T_0}$ for $0 \le t \le T_0$.
-/
theorem integral_inv_sqrt_sub_le {t T₀ : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T₀) :
    ∫ s in (0 : ℝ)..t, (Real.sqrt (t - s))⁻¹ ≤ 2 * Real.sqrt T₀ := by
  have h_val : ∫ s in (0 : ℝ)..t, (Real.sqrt (t - s))⁻¹ = 2 * Real.sqrt t := by
    simpa [sub_zero] using integral_inv_sqrt_sub_eq ht0
  calc
    ∫ s in (0 : ℝ)..t, (Real.sqrt (t - s))⁻¹ = 2 * Real.sqrt t := h_val
    _ ≤ 2 * Real.sqrt T₀ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htT) two_pos.le

/-- **Proof-step counterexample (`Num14.tex` lines 1066, 1088, 1107)**:
taking $C = 10$, $T_0 = 1$, and $f(t) = 10 e^{50 t}$ on $[0, 1]$, the continuous non-negative
function $f$ satisfies both singular Volterra inequalities
$f(t) \le C + C \int_0^t \frac{f(s)}{\sqrt{t - s}}\,ds$ (line 1064) and
$f(t) \le C + C \int_0^t \left(1 + \frac{1}{\sqrt{t - s}}\right) f(s)\,ds$ (lines 1088, 1107)
for every $t \in [0, 1]$, yet strictly exceeds both printed exponential bounds
$2 C e^{C \sqrt{T_0}} = 20 e^{10}$ (line 1066) and
$2 C e^{C (T_0 + 2 \sqrt{T_0})} = 20 e^{30}$ (lines 1088, 1107) at $t = 1$. -/
theorem counterexample_appendixA_volterra_constant :
    let C : ℝ := 10
    let T₀ : ℝ := 1
    let f : ℝ → ℝ := fun t ↦ 10 * Real.exp (50 * t)
    ContinuousOn f (Set.Icc 0 T₀) ∧
      (∀ t ∈ Set.Icc 0 T₀, 0 ≤ f t) ∧
      (∀ t ∈ Set.Icc 0 T₀, f t ≤ C + C * ∫ s in (0 : ℝ)..t, f s / Real.sqrt (t - s)) ∧
      (∀ t ∈ Set.Icc 0 T₀,
        f t ≤ C + C * ∫ s in (0 : ℝ)..t, (1 + 1 / Real.sqrt (t - s)) * f s) ∧
      2 * C * Real.exp (C * Real.sqrt T₀) < f T₀ ∧
      2 * C * Real.exp (C * (T₀ + 2 * Real.sqrt T₀)) < f T₀ := by
  intro C T₀ f
  have hf_cont : Continuous f :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hf_nn : ∀ t : ℝ, 0 ≤ f t := fun t ↦ by dsimp [f]; positivity
  have hexp_half_lt : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hlt4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith only [hsq, hpos, hlt4]
  have hexp_neg_half_gt : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    rw [Real.exp_neg]
    have hinv := inv_strictAnti₀ (Real.exp_pos (1 / 2 : ℝ)) hexp_half_lt
    linarith only [hinv]
  have hexp_lin : ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 / 2 → Real.exp x ≤ 1 + 2 * x := by
    intro x hx0 hx12
    have h1 : 1 - x ≤ Real.exp (-x) := by linarith only [Real.add_one_le_exp (-x)]
    have h1mx : 0 < 1 - x := by linarith only [hx12]
    have h2 : Real.exp x ≤ (1 - x)⁻¹ := by
      rw [← inv_inv (Real.exp x), ← Real.exp_neg]
      exact inv_anti₀ h1mx h1
    have h3 : (1 - x)⁻¹ ≤ 1 + 2 * x := by
      rw [inv_eq_one_div, div_le_iff₀ h1mx]
      nlinarith only [hx0, hx12]
    exact h2.trans h3
  have hf_int_0t : ∀ {t : ℝ}, 0 ≤ t →
      IntervalIntegrable (fun s ↦ f s / Real.sqrt (t - s)) volume 0 t := by
    intro t ht0
    have h_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 t)) :=
      hf_cont.continuousOn.aestronglyMeasurable measurableSet_Ioc
    exact MeasureTheory.intervalIntegrable_div_sqrt_sub_of_bounded ht0
      (B := f t) h_meas (fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn s)]
        dsimp [f]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hs.2]))
          (by norm_num))
  have hf_ineq1 : ∀ t ∈ Set.Icc 0 T₀,
      f t ≤ C + C * ∫ s in (0 : ℝ)..t, f s / Real.sqrt (t - s) := by
    intro t ht
    by_cases ht_small : t ≤ 1 / 100
    · have hf_upper : f t ≤ 10 + 1000 * t := by
        have hlin := hexp_lin (by linarith only [ht.1] : 0 ≤ 50 * t)
          (by linarith only [ht_small] : 50 * t ≤ 1 / 2)
        dsimp [f]
        linarith only [hlin]
      have hker_lower : 2 * Real.sqrt t ≤ ∫ s in (0 : ℝ)..t, (Real.sqrt (t - s))⁻¹ := by
        rw [integral_inv_sqrt_sub_eq ht.1, sub_zero]
      have hint_ge : 10 * (2 * Real.sqrt t) ≤
          ∫ s in (0 : ℝ)..t, f s / Real.sqrt (t - s) := by
        calc
          10 * (2 * Real.sqrt t)
            ≤ 10 * ∫ s in (0 : ℝ)..t, (Real.sqrt (t - s))⁻¹ :=
                mul_le_mul_of_nonneg_left hker_lower (by norm_num)
          _ = ∫ s in (0 : ℝ)..t, 10 * (Real.sqrt (t - s))⁻¹ :=
                (intervalIntegral.integral_const_mul 10 _).symm
          _ ≤ ∫ s in (0 : ℝ)..t, f s / Real.sqrt (t - s) := by
                refine intervalIntegral.integral_mono_on ht.1
                  ((MeasureTheory.intervalIntegrable_inv_sqrt_sub ht.1).const_mul 10)
                  (hf_int_0t ht.1) fun s hs ↦ ?_
                rw [div_eq_mul_inv]
                refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
                dsimp [f]
                have hexp1 : 1 ≤ Real.exp (50 * s) := Real.one_le_exp (by linarith only [hs.1])
                linarith only [hexp1]
      have hsqrt_le : Real.sqrt t ≤ 1 / 10 := by
        have h := Real.sqrt_le_sqrt ht_small
        have h100 : Real.sqrt (1 / 100 : ℝ) = 1 / 10 := by
          rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        linarith only [h, h100]
      have ht_sq : t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt ht.1).symm
      have h1000 : 1000 * t ≤ 200 * Real.sqrt t := by
        have hsqrt_nn : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
        nlinarith only [ht_sq, hsqrt_le, hsqrt_nn]
      dsimp [C]
      linarith only [hf_upper, h1000, hint_ge]
    · have ht_gt : 1 / 100 < t := lt_of_not_ge ht_small
      set a : ℝ := t - 1 / 100 with ha_def
      have ha0 : 0 < a := by linarith only [ht_gt, ha_def]
      have hat : a ≤ t := by linarith only [ha_def]
      have h_int_0a :
          IntervalIntegrable (fun s ↦ f s / Real.sqrt (t - s)) volume 0 a :=
        (hf_int_0t ht.1).mono_set (by
          rw [uIcc_of_le ha0.le, uIcc_of_le ht.1]
          exact Icc_subset_Icc_right hat)
      have h_int_at :
          IntervalIntegrable (fun s ↦ f s / Real.sqrt (t - s)) volume a t :=
        (hf_int_0t ht.1).mono_set (by
          rw [uIcc_of_le hat, uIcc_of_le ht.1]
          exact Icc_subset_Icc_left ha0.le)
      have hsplit : ∫ s in (0 : ℝ)..t, f s / Real.sqrt (t - s) =
          (∫ s in (0 : ℝ)..a, f s / Real.sqrt (t - s)) +
            ∫ s in a..t, f s / Real.sqrt (t - s) :=
        (intervalIntegral.integral_add_adjacent_intervals h_int_0a h_int_at).symm
      have hfirst_nn : 0 ≤ ∫ s in (0 : ℝ)..a, f s / Real.sqrt (t - s) :=
        intervalIntegral.integral_nonneg ha0.le fun s _ ↦
          div_nonneg (hf_nn s) (Real.sqrt_nonneg _)
      have hint_ker : ∫ s in a..t, (Real.sqrt (t - s))⁻¹ = 1 / 5 := by
        rw [integral_inv_sqrt_sub_eq hat, show t - a = (1 / 10 : ℝ) ^ 2 by dsimp [a]; norm_num,
          Real.sqrt_sq (by norm_num)]
        norm_num
      have hint_tail : (f a) * (1 / 5 : ℝ) ≤ ∫ s in a..t, f s / Real.sqrt (t - s) := by
        calc
          f a * (1 / 5 : ℝ)
            = f a * ∫ s in a..t, (Real.sqrt (t - s))⁻¹ := by rw [hint_ker]
          _ = ∫ s in a..t, f a * (Real.sqrt (t - s))⁻¹ :=
                (intervalIntegral.integral_const_mul (f a) _).symm
          _ ≤ ∫ s in a..t, f s / Real.sqrt (t - s) := by
                have hint_ker_int :
                    IntervalIntegrable (fun s ↦ f a * (Real.sqrt (t - s))⁻¹) volume a t := by
                  have hint_raw :=
                    MeasureTheory.intervalIntegrable_inv_sqrt_sub (sub_nonneg.mpr hat)
                  have h1 := hint_raw.comp_sub_right a
                  simp only [zero_add, sub_add_cancel] at h1
                  exact (h1.congr fun s _ ↦ by congr 2; ring).const_mul (f a)
                refine intervalIntegral.integral_mono_on hat hint_ker_int h_int_at fun s hs ↦ ?_
                rw [div_eq_mul_inv]
                refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
                dsimp [f]
                exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hs.1]))
                  (by norm_num)
      have hfa_eq : f a = Real.exp (-(1 / 2 : ℝ)) * f t := by
        dsimp [f, a]
        rw [show 50 * (t - 1 / 100) = -(1 / 2 : ℝ) + 50 * t by ring, Real.exp_add]
        ring
      have hprod_gt : f t ≤ 10 * (f a * (1 / 5 : ℝ)) := by
        rw [hfa_eq]
        have hft_pos : 0 < 10 * Real.exp (50 * t) := by positivity
        nlinarith only [hexp_neg_half_gt, hft_pos]
      dsimp [C]
      linarith only [hsplit, hfirst_nn, hint_tail, hprod_gt]
  refine ⟨hf_cont.continuousOn, fun t _ ↦ hf_nn t, hf_ineq1, ?_, ?_, ?_⟩
  · intro t ht
    have h1 := hf_ineq1 t ht
    have hf_cont_int : IntervalIntegrable f volume 0 t :=
      hf_cont.intervalIntegrable 0 t
    have hmono : ∫ s in (0 : ℝ)..t, f s / Real.sqrt (t - s) ≤
        ∫ s in (0 : ℝ)..t, (1 + 1 / Real.sqrt (t - s)) * f s := by
      have hsum_int :
          IntervalIntegrable (fun s ↦ f s + f s / Real.sqrt (t - s)) volume 0 t :=
        hf_cont_int.add (hf_int_0t ht.1)
      have hrhs_int :
          IntervalIntegrable (fun s ↦ (1 + 1 / Real.sqrt (t - s)) * f s) volume 0 t :=
        hsum_int.congr fun s _ ↦ by ring
      refine intervalIntegral.integral_mono_on ht.1 (hf_int_0t ht.1) hrhs_int
        fun s _ ↦ ?_
      have hs_nn : 0 ≤ f s := hf_nn s
      calc
        f s / Real.sqrt (t - s) = (1 / Real.sqrt (t - s)) * f s := by ring
        _ ≤ (1 + 1 / Real.sqrt (t - s)) * f s :=
            mul_le_mul_of_nonneg_right (by linarith) hs_nn
    dsimp [C] at h1 ⊢
    linarith only [h1, hmono]
  · have hexp1_gt2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hexp40 : (2 : ℝ) < Real.exp 40 :=
      lt_of_lt_of_le hexp1_gt2 (Real.exp_le_exp.mpr (by norm_num))
    have hsplit :
        10 * Real.exp (50 * T₀) = Real.exp 40 * (10 * Real.exp (C * Real.sqrt T₀)) := by
      dsimp [C, T₀]
      rw [Real.sqrt_one]
      simp only [mul_one]
      rw [show (50 : ℝ) = 40 + 10 by norm_num, Real.exp_add]
      ring
    dsimp [f]
    rw [hsplit]
    have hpos : 0 < 10 * Real.exp (C * Real.sqrt T₀) := by positivity
    nlinarith only [hexp40, hpos]
  · have hexp1_gt2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hexp20 : (2 : ℝ) < Real.exp 20 :=
      lt_of_lt_of_le hexp1_gt2 (Real.exp_le_exp.mpr (by norm_num))
    have hsplit : 10 * Real.exp (50 * T₀) =
        Real.exp 20 * (10 * Real.exp (C * (T₀ + 2 * Real.sqrt T₀))) := by
      dsimp [C, T₀]
      rw [Real.sqrt_one]
      simp only [mul_one]
      rw [show (50 : ℝ) = 20 + 10 * (1 + 2) by norm_num, Real.exp_add]
      ring
    dsimp [f]
    rw [hsplit]
    have hpos : 0 < 10 * Real.exp (C * (T₀ + 2 * Real.sqrt T₀)) := by positivity
    nlinarith only [hexp20, hpos]

end Papers.arxiv_1403_7547
