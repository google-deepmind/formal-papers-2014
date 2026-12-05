module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Van Tien Nguyen, "Numerical analysis of the rescaling method for parabolic problems with blow-up
in finite time", arXiv:1403.7547 (Phys. D: Nonlinear Phenomena 339, 2016, pp. 49-62, DOI:
10.1016/j.physd.2016.09.002), https://arxiv.org/abs/1403.7547. Original paper copyright (c) 2014
Van Tien Nguyen, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1403_7547.ScaleInvariance
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Self-Similar Profile ODE, Asymptotic Profile Identities, and Errata Witnesses (`arXiv:1403.7547`)

This module formalizes the self-similar profile ODE (`\eqref{equ:sesi}`, Section 2 lines 124–130)
and the analytical profile-matching derivations of Section 5 of Van Tien Nguyen, *"Numerical
analysis of the rescaling method for parabolic problems with blow-up in finite time"*
(`arXiv:1403.7547`, `Num14.tex`), together with Lean counterexamples
and sharp repairs for the compiled statement discrepancies in `Num14.tex`.

## Main declarations

* `Papers.«arxiv-1403.7547».selfSimilarProfile_ode_iff`,
  `Papers.«arxiv-1403.7547».counterexample_selfSimilar_pAddOne`: exact self-similar profile ODE
  equivalence (`\eqref{equ:sesi}`) and disproof of the printed `1 / (p + 1)` coefficient at line
  129.
* `Papers.«arxiv-1403.7547».tauStar_tendsto`,
  `Papers.«arxiv-1403.7547».counterexample_line630_littleO`: asymptotic limit of `\tau_k^*`
  (`\eqref{equ:limintoftauk}`) and counterexample showing `o(1)` at line 630 must be
  `o(\lambda^{2k})`.
* `Papers.«arxiv-1403.7547».rescaled_heat_profile_match`,
  `Papers.«arxiv-1403.7547».counterexample_line743_outer_rpow`: profile-matching algebra
  (`\eqref{equ:Azeta}`, `\eqref{equ:profnumSHE}`) and counterexample to the extraneous outer
  exponent at line 743.
* `Papers.«arxiv-1403.7547».counterexample_zeta_limit_lines_912_920`,
  `Papers.«arxiv-1403.7547».zeta_limit_repaired`: counterexample to the printed
  `\kappa (p - 1)` / `\kappa` factor at lines 912, 918, and 920 and repaired $\zeta_k$ limits.
* `Papers.«arxiv-1403.7547».gl_rescaled_profile_norm`,
  `Papers.«arxiv-1403.7547».gl_rescaled_profile_repaired`,
  `Papers.«arxiv-1403.7547».gl_rescaled_phase_repaired`,
  `Papers.«arxiv-1403.7547».counterexample_gl_profile_line965`,
  `Papers.«arxiv-1403.7547».counterexample_gl_phase_line975`: Ginzburg–Landau rescaled profile
  repaired substitution, modulus (`\eqref{equ:modulusGL}`), polar phase (`\eqref{equ:phaseGL}`),
  and counterexamples to lines 965 and 975.

## Source correspondence

* `Num14.tex`:
  * Section 2, `\label{equ:sesi}` (lines 124–130).
  * Section 5.1, `\label{equ:T_tk}`, `\label{equ:limintoftauk}`, `\label{equ:Azeta}`,
    `\label{equ:profnumSHE}` (lines 629–746).
  * Section 5.2.2, lines 912–920.
  * Section 5.3, `\label{equ:profnumGL}`, `\label{equ:modulusGL}`, `\label{equ:phaseGL}`
    (lines 964–978).

## Formalization notes

See `Papers/arxiv-1403.7547/README.md` (`## Formalization Notes`) for the complete list of six
compiled discrepancies demonstrated by the counterexamples in this module.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1403_7547

open Complex Filter Finset Real Set Topology

/-! ### 5. Self-Similar ODE (`\eqref{equ:sesi}`) and Section 5 Asymptotic Derivations & Errata -/

section AsymptoticsAndErrata

/-- **Repaired self-similar ODE (`\eqref{equ:sesi}`, `Num14.tex` lines 124–130)**: for $p > 1$,
$T > 0$, $q = \frac{2p}{p + 1}$, and $v \in C^2(\mathbb{R})$, the backward self-similar ansatz
$u(x, t) = (T - t)^{-1/(p-1)} v(x / \sqrt{T - t})$ solves `\eqref{equ:semiHeatEqu}` for
$t \in (0, T)$ if and only if $v$ satisfies
$$v''(\xi) + \beta |v'(\xi)|^q - \left(\frac{\xi}{2} v'(\xi) + \frac{1}{p - 1} v(\xi)\right) +
  |v(\xi)|^{p - 1} v(\xi) = 0$$
(note the linear coefficient is $\frac{1}{p - 1}$, not $\frac{1}{p + 1}$ as printed on line 129). -/
theorem selfSimilarProfile_ode_iff {T p β : ℝ} (hT : 0 < T) (hp : 1 < p)
    {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v) :
    let u : ℝ → ℝ → ℝ := fun x t ↦ (T - t) ^ (-(1 / (p - 1))) * v (x / √(T - t))
    (∀ x : ℝ, ∀ t ∈ Ioo 0 T,
      deriv (fun s ↦ u x s) t = deriv (deriv (fun y ↦ u y t)) x +
        |u x t| ^ (p - 1) * u x t +
        β * |deriv (fun y ↦ u y t) x| ^ SemilinearHeat.criticalGradientExponent p) ↔
    (∀ ξ : ℝ, deriv (deriv v) ξ + β * |deriv v ξ| ^ SemilinearHeat.criticalGradientExponent p -
      (ξ / 2 * deriv v ξ + 1 / (p - 1) * v ξ) + |v ξ| ^ (p - 1) * v ξ = 0) := by
  intro u
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hp1_ne : p - 1 ≠ 0 := hp1_pos.ne'
  have hp_add_pos : 0 < p + 1 := by linarith
  have hpde_at : ∀ (x t : ℝ), t ∈ Ioo 0 T →
      let ξ := x / √(T - t)
      deriv (fun s ↦ u x s) t - (deriv (deriv (fun y ↦ u y t)) x +
        |u x t| ^ (p - 1) * u x t +
        β * |deriv (fun y ↦ u y t) x| ^ SemilinearHeat.criticalGradientExponent p) =
      -(T - t) ^ (-(p / (p - 1))) *
        (deriv (deriv v) ξ + β * |deriv v ξ| ^ SemilinearHeat.criticalGradientExponent p -
          (ξ / 2 * deriv v ξ + 1 / (p - 1) * v ξ) + |v ξ| ^ (p - 1) * v ξ) := by
    intro x t ht ξ
    have hTt : 0 < T - t := sub_pos.mpr ht.2
    have hsqrt : 0 < √(T - t) := Real.sqrt_pos.mpr hTt
    have hux_all : ∀ y, deriv (fun z ↦ u z t) y =
        (T - t) ^ (-(1 / (p - 1))) * (√(T - t))⁻¹ * deriv v (y / √(T - t)) := by
      intro y
      have haff : HasDerivAt (fun z : ℝ ↦ z / √(T - t)) (√(T - t))⁻¹ y := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id y).div_const √(T - t)
      have hv_d : HasDerivAt v (deriv v (y / √(T - t))) (y / √(T - t)) :=
        (hv.differentiable (by decide) _).hasDerivAt
      have h2 : HasDerivAt (fun z ↦ u z t)
          ((T - t) ^ (-(1 / (p - 1))) * (deriv v (y / √(T - t)) * (√(T - t))⁻¹)) y :=
        (hv_d.comp y haff).const_mul _
      rw [h2.deriv]; ring
    have hux : deriv (fun z ↦ u z t) x =
        (T - t) ^ (-(1 / (p - 1))) * (√(T - t))⁻¹ * deriv v ξ := hux_all x
    have huxx : deriv (deriv (fun z ↦ u z t)) x =
        (T - t) ^ (-(p / (p - 1))) * deriv (deriv v) ξ := by
      have hcongr : deriv (fun z ↦ u z t) =
          fun z ↦ (T - t) ^ (-(1 / (p - 1))) * (√(T - t))⁻¹ * deriv v (z / √(T - t)) :=
        funext hux_all
      rw [hcongr]
      have hdv_diff : Differentiable ℝ (deriv v) := hv.differentiable_deriv_two
      have haff : HasDerivAt (fun z : ℝ ↦ z / √(T - t)) (√(T - t))⁻¹ x := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id x).div_const √(T - t)
      have h2 : HasDerivAt
          (fun z ↦ (T - t) ^ (-(1 / (p - 1))) * (√(T - t))⁻¹ * deriv v (z / √(T - t)))
          ((T - t) ^ (-(1 / (p - 1))) * (√(T - t))⁻¹ * (deriv (deriv v) ξ * (√(T - t))⁻¹)) x :=
        ((hdv_diff ξ).hasDerivAt.comp x haff).const_mul _
      rw [h2.deriv]
      have hpow : (T - t) ^ (-(1 / (p - 1))) * ((√(T - t))⁻¹ * (√(T - t))⁻¹) =
          (T - t) ^ (-(p / (p - 1))) := by
        rw [← mul_inv, Real.mul_self_sqrt hTt.le, ← Real.rpow_neg_one (T - t),
          ← Real.rpow_add hTt]
        congr 1; field_simp [hp1_ne]; ring
      linear_combination deriv (deriv v) ξ * hpow
    have hut : deriv (fun s ↦ u x s) t =
        (T - t) ^ (-(p / (p - 1))) * (1 / (p - 1) * v ξ + ξ / 2 * deriv v ξ) := by
      have hsub : HasDerivAt (fun s : ℝ ↦ T - s) (-1 : ℝ) t := by
        simpa using (hasDerivAt_id t).const_sub T
      have hpref : HasDerivAt (fun s : ℝ ↦ (T - s) ^ (-(1 / (p - 1))))
          ((-(1 / (p - 1))) * (T - t) ^ (-(1 / (p - 1)) - 1) * (-1)) t :=
        (hsub.rpow_const (p := -(1 / (p - 1))) (Or.inl hTt.ne')).congr_deriv (by ring)
      have hsqrt_d : HasDerivAt (fun s : ℝ ↦ √(T - s)) (-1 / (2 * √(T - t))) t := by
        have h1 := (hsub.rpow_const (p := (1 / 2 : ℝ)) (Or.inl hTt.ne')).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s ↦ Real.sqrt_eq_rpow (T - s))
        refine h1.congr_deriv ?_
        rw [Real.sqrt_eq_rpow]
        have hexp : (T - t) ^ ((1 / 2 : ℝ) - 1) = ((T - t) ^ (1 / 2 : ℝ))⁻¹ := by
          rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hTt.le]
        rw [hexp]; field_simp [(Real.rpow_pos_of_pos hTt _).ne']
      have harg_d : HasDerivAt (fun s : ℝ ↦ x / √(T - s))
          ((0 * √(T - t) - x * (-1 / (2 * √(T - t)))) / (√(T - t)) ^ 2) t :=
        (hasDerivAt_const t x).div hsqrt_d hsqrt.ne'
      have hv_d : HasDerivAt (fun s ↦ v (x / √(T - s)))
          (deriv v ξ * ((x / (2 * √(T - t))) / (T - t))) t := by
        have hc := ((hv.differentiable (by decide) ξ).hasDerivAt).comp t harg_d
        refine hc.congr_deriv ?_
        rw [Real.sq_sqrt hTt.le]
        ring
      have hmul := hpref.mul hv_d
      rw [show (fun s ↦ u x s) =
          ((fun s ↦ (T - s) ^ (-(1 / (p - 1)))) * fun s ↦ v (x / √(T - s))) from rfl,
        hmul.deriv]
      have hexp1 : -(1 / (p - 1)) - 1 = -(p / (p - 1)) := by field_simp [hp1_ne]; ring
      have hpow2 : (T - t) ^ (-(1 / (p - 1))) * (x / (2 * √(T - t)) / (T - t)) =
          (T - t) ^ (-(p / (p - 1))) * (ξ / 2) := by
        have h1 : (T - t) ^ (-(1 / (p - 1))) * (T - t)⁻¹ = (T - t) ^ (-(p / (p - 1))) := by
          rw [← Real.rpow_neg_one (T - t), ← Real.rpow_add hTt, ← sub_eq_add_neg, hexp1]
        dsimp [ξ]
        linear_combination (x / (2 * √(T - t))) * h1
      rw [hexp1]
      linear_combination deriv v ξ * hpow2
    have hpow_u : |u x t| ^ (p - 1) * u x t =
        (T - t) ^ (-(p / (p - 1))) * (|v ξ| ^ (p - 1) * v ξ) := by
      dsimp [u]
      have hc : 0 < (T - t) ^ (-(1 / (p - 1))) := Real.rpow_pos_of_pos hTt _
      rw [abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _)]
      have hc_p : ((T - t) ^ (-(1 / (p - 1)))) ^ (p - 1) * (T - t) ^ (-(1 / (p - 1))) =
          (T - t) ^ (-(p / (p - 1))) := by
        rw [← Real.rpow_mul hTt.le, ← Real.rpow_add hTt]
        congr 1; field_simp [hp1_ne]; ring
      linear_combination (|v ξ| ^ (p - 1) * v ξ) * hc_p
    have hpow_ux : |deriv (fun y ↦ u y t) x| ^ SemilinearHeat.criticalGradientExponent p =
        (T - t) ^ (-(p / (p - 1))) * |deriv v ξ| ^ SemilinearHeat.criticalGradientExponent p := by
      rw [hux]
      have hc : 0 < (T - t) ^ (-(1 / (p - 1))) * (√(T - t))⁻¹ :=
        mul_pos (Real.rpow_pos_of_pos hTt _) (inv_pos.mpr hsqrt)
      rw [abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _)]
      congr 1
      have hc_eq : (T - t) ^ (-(1 / (p - 1))) * (√(T - t))⁻¹ =
          (T - t) ^ (-((p + 1) / (2 * (p - 1)))) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hTt.le, ← Real.rpow_add hTt]
        congr 1; field_simp [hp1_ne]; ring
      rw [hc_eq, ← Real.rpow_mul hTt.le, SemilinearHeat.criticalGradientExponent_apply]
      congr 1; field_simp [hp1_ne, hp_add_pos.ne']
    rw [hut, huxx, hpow_u, hpow_ux]
    ring
  constructor
  · intro h ξ
    have ht : T / 2 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
    have hTt : 0 < T - T / 2 := by linarith
    have hneq : -(T - T / 2) ^ (-(p / (p - 1))) ≠ 0 :=
      neg_ne_zero.mpr (Real.rpow_pos_of_pos hTt _).ne'
    have heq := h (ξ * √(T - T / 2)) (T / 2) ht
    have hξ' : ξ * √(T - T / 2) / √(T - T / 2) = ξ :=
      mul_div_cancel_right₀ ξ (Real.sqrt_pos.mpr hTt).ne'
    have h0 := hpde_at (ξ * √(T - T / 2)) (T / 2) ht
    rw [heq, sub_self, hξ'] at h0
    exact mul_left_cancel₀ hneq (by linarith)
  · intro hv_ode x t ht
    have h0 := hpde_at x t ht
    dsimp only at h0
    rw [hv_ode (x / √(T - t)), mul_zero] at h0
    linarith

/-- **Statement-discrepancy counterexample (`Num14.tex` line 129, `\eqref{equ:sesi}`)**:
for $p = 3, \beta = 0, T = 1$, the constant function $v(\xi) \equiv (p - 1)^{-1/(p-1)} = 1/\sqrt{2}$
produces the exact positive classical solution $u(x, t) = (1 - t)^{-1/2} / \sqrt{2}$ of
$u_t = u_{xx} + |u|^{p - 1} u + \beta |u_x|^q$ for $t \in (0, 1)$, yet
$\Delta v + \beta |\nabla v|^q - (\frac{\xi}{2} v' + \frac{1}{p+1} v) + |v|^{p-1} v =
\frac{1}{4\sqrt{2}} \ne 0$. -/
theorem counterexample_selfSimilar_pAddOne :
    let p : ℝ := 3
    let β : ℝ := 0
    let T : ℝ := 1
    let c : ℝ := (p - 1) ^ (-(1 / (p - 1)))
    let v : ℝ → ℝ := fun _ ↦ c
    let u : ℝ → ℝ → ℝ := fun x t ↦ (T - t) ^ (-(1 / (p - 1))) * v (x / √(T - t))
    ContDiff ℝ 2 v ∧
      (∀ x : ℝ, ∀ t ∈ Ioo 0 T,
        deriv (fun s ↦ u x s) t = deriv (deriv (fun y ↦ u y t)) x +
          |u x t| ^ (p - 1) * u x t +
          β * |deriv (fun y ↦ u y t) x| ^ SemilinearHeat.criticalGradientExponent p) ∧
      (∃ ξ : ℝ, deriv (deriv v) ξ + β * |deriv v ξ| ^ SemilinearHeat.criticalGradientExponent p -
        (ξ / 2 * deriv v ξ + 1 / (p + 1) * v ξ) + |v ξ| ^ (p - 1) * v ξ ≠ 0) := by
  refine ⟨contDiff_const, ?_, ⟨0, ?_⟩⟩
  · refine (selfSimilarProfile_ode_iff zero_lt_one (by norm_num : (1 : ℝ) < 3)
      contDiff_const).mpr fun ξ ↦ ?_
    have hd1 : deriv (fun _ : ℝ ↦ (3 - 1 : ℝ) ^ (-(1 / (3 - 1 : ℝ)))) = fun _ ↦ 0 := by
      ext y; exact deriv_const y _
    rw [hd1, deriv_const ξ (0 : ℝ)]
    simp only [mul_zero, zero_add]
    have hc : (0 : ℝ) < (2 : ℝ) ^ (-(1 / (2 : ℝ))) := by positivity
    have hc2 : ((2 : ℝ) ^ (-(1 / (2 : ℝ)))) ^ (2 : ℝ) = 1 / 2 := by
      rw [← Real.rpow_mul zero_le_two]
      norm_num
    rw [show (3 : ℝ) - 1 = 2 by ring, abs_of_pos hc, hc2]
    ring
  · have hd1 : deriv (fun _ : ℝ ↦ (3 - 1 : ℝ) ^ (-(1 / (3 - 1 : ℝ)))) = fun _ ↦ 0 := by
      ext y; exact deriv_const y _
    rw [hd1, deriv_const (0 : ℝ) (0 : ℝ)]
    simp only [mul_zero, zero_add]
    have hc : (0 : ℝ) < (2 : ℝ) ^ (-(1 / (2 : ℝ))) := by positivity
    have hc2 : ((2 : ℝ) ^ (-(1 / (2 : ℝ)))) ^ (2 : ℝ) = 1 / 2 := by
      rw [← Real.rpow_mul zero_le_two]
      norm_num
    rw [show (3 : ℝ) - 1 = 2 by ring, abs_of_pos hc, hc2]
    nlinarith

/-- **Section 5.1 asymptotic limit `\eqref{equ:limintoftauk}` (lines 634–642)**: assuming the
sharp asymptotic expansion $T - t_k = \lambda^{2k} M^{1-p} (p - 1)^{-1} + o(\lambda^{2k})$ as
$k \to \infty$ (where $t_k - t_{k-1} = \lambda^{2k} \tau_k^*$ and $0 < \lambda < 1$), we obtain
$t_k \to T$, $M^{1-p} (p - 1)^{-1} (\lambda^{-2} - 1) > 0$, and
$\lim_{k \to \infty} \tau_k^* = M^{1-p} (p - 1)^{-1} (\lambda^{-2} - 1)$. -/
theorem tauStar_tendsto {p M lam : ℝ} (hp : 1 < p) (hM : 0 < M)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {t : ℕ → ℝ} {T : ℝ} {tauStar : ℕ → ℝ}
    (ht_step : ∀ k ≥ 1, t k - t (k - 1) = lam ^ (2 * k) * tauStar k)
    (hT_asymp : Tendsto (fun k : ℕ ↦ (T - t k) / lam ^ (2 * k)) atTop
      (𝓝 (M ^ (1 - p) * (p - 1)⁻¹))) :
    Tendsto t atTop (𝓝 T) ∧
      0 < M ^ (1 - p) * (p - 1)⁻¹ * (lam ^ (-(2 : ℤ)) - 1) ∧
      Tendsto tauStar atTop (𝓝 (M ^ (1 - p) * (p - 1)⁻¹ * (lam ^ (-(2 : ℤ)) - 1))) := by
  have hlam_ne : lam ≠ 0 := hlam0.ne'
  set L : ℝ := M ^ (1 - p) * (p - 1)⁻¹
  have hlam2_nn : 0 ≤ lam ^ 2 := sq_nonneg lam
  have hlam2_lt : lam ^ 2 < 1 := by nlinarith only [hlam0, hlam1]
  have hlam2_tendsto : Tendsto (fun k : ℕ ↦ lam ^ (2 * k)) atTop (𝓝 0) := by
    have hpow : (fun k : ℕ ↦ lam ^ (2 * k)) = fun k : ℕ ↦ (lam ^ 2) ^ k := by
      ext k; rw [pow_mul]
    rw [hpow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one hlam2_nn hlam2_lt
  have ht_tendsto : Tendsto t atTop (𝓝 T) := by
    have hsub : Tendsto (fun k : ℕ ↦ T - t k) atTop (𝓝 0) := by
      have hcongr : (fun k : ℕ ↦ lam ^ (2 * k) * ((T - t k) / lam ^ (2 * k))) =
          fun k : ℕ ↦ T - t k := by
        ext k
        exact mul_div_cancel₀ _ (pow_ne_zero (2 * k) hlam_ne)
      rw [← hcongr]
      simpa only [zero_mul] using hlam2_tendsto.mul hT_asymp
    have hadd := tendsto_const_nhds (x := T) |>.sub hsub
    simpa only [sub_sub_cancel, sub_zero] using hadd
  have hpos_lim : 0 < M ^ (1 - p) * (p - 1)⁻¹ * (lam ^ (-(2 : ℤ)) - 1) := by
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    have hMpow : 0 < M ^ (1 - p) := Real.rpow_pos_of_pos hM _
    have hlam_inv_gt : 1 < lam ^ (-(2 : ℤ)) := by
      rw [zpow_neg, show lam ^ (2 : ℤ) = lam ^ 2 by norm_cast, one_lt_inv₀ (sq_pos_of_pos hlam0)]
      exact hlam2_lt
    have hfac : 0 < lam ^ (-(2 : ℤ)) - 1 := sub_pos.mpr hlam_inv_gt
    positivity
  have hshift : Tendsto (fun k : ℕ ↦ (T - t (k - 1)) / lam ^ (2 * (k - 1))) atTop (𝓝 L) :=
    hT_asymp.comp (Filter.tendsto_sub_atTop_nat 1)
  have hdiv : Tendsto (fun k : ℕ ↦ (T - t (k - 1)) / lam ^ (2 * k) - (T - t k) / lam ^ (2 * k))
      atTop (𝓝 (lam ^ (-(2 : ℤ)) * L - L)) := by
    refine ((tendsto_const_nhds (x := lam ^ (-(2 : ℤ)))).mul hshift |>.congr' ?_).sub hT_asymp
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hpow : lam ^ (2 * k) = lam ^ 2 * lam ^ (2 * (k - 1)) := by
      have : 2 * k = 2 + 2 * (k - 1) := by omega
      rw [this, pow_add]
    rw [hpow, zpow_neg, zpow_two]
    field_simp [hlam_ne]
  have hcongr : (fun k : ℕ ↦ (T - t (k - 1)) / lam ^ (2 * k) - (T - t k) / lam ^ (2 * k)) =ᶠ[atTop]
      tauStar := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hstep := ht_step k hk
    have heq : (T - t (k - 1)) / lam ^ (2 * k) - (T - t k) / lam ^ (2 * k) =
        (t k - t (k - 1)) / lam ^ (2 * k) := by ring
    rw [heq, hstep]
    field_simp [pow_ne_zero (2 * k) hlam_ne]
  have hlim_eq : lam ^ (-(2 : ℤ)) * L - L = M ^ (1 - p) * (p - 1)⁻¹ * (lam ^ (-(2 : ℤ)) - 1) := by
    dsimp [L]; ring
  rw [hlim_eq] at hdiv
  exact ⟨ht_tendsto, hpos_lim, hdiv.congr' hcongr⟩

/-- **Statement-discrepancy counterexample (`Num14.tex` lines 630 & 637, `\eqref{equ:T_tk}`)**:
if $T - t_k = \lambda^{2k} M^{1-p}(p - 1)^{-1} + r_k$ only satisfies $r_k = o(1)$ (as written in
`\eqref{equ:T_tk}`, line 630) rather than $r_k = o(\lambda^{2k})$, dividing by $\lambda^{2k}$
does not yield $\tau_k^* \to M^{1-p}(p - 1)^{-1}(\lambda^{-2} - 1)$: with $\lambda = 1/2$, $p = 3$,
$M = 1$, $T = 0$, $r_k = 1/(k + 1) = o(1)$, we have $T - t_k = 4^{-k}/2 + 1/(k+1) \to 0$, yet
$\lambda^{-2k}(t_k - t_{k-1}) \to +\infty$. -/
theorem counterexample_line630_littleO :
    let lam : ℝ := 1 / 2
    let p : ℝ := 3
    let M : ℝ := 1
    let T : ℝ := 0
    let t : ℕ → ℝ := fun k ↦ -(lam ^ (2 * k) * M ^ (1 - p) * (p - 1)⁻¹ + 1 / ((k : ℝ) + 1))
    Tendsto (fun k : ℕ ↦ (T - t k) - lam ^ (2 * k) * M ^ (1 - p) * (p - 1)⁻¹) atTop (𝓝 0) ∧
      ¬ Tendsto (fun k : ℕ ↦ lam ^ (-(2 * (k : ℤ))) * (t k - t (k - 1))) atTop
          (𝓝 (M ^ (1 - p) * (p - 1)⁻¹ * (lam ^ (-(2 : ℤ)) - 1))) := by
  intro lam p M T t
  constructor
  · have heq : (fun k : ℕ ↦ (T - t k) - lam ^ (2 * k) * M ^ (1 - p) * (p - 1)⁻¹) =
        fun k : ℕ ↦ 1 / ((k : ℝ) + 1) := by
      ext k; simp only [t, T]; ring
    rw [heq]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  · intro hlim
    have h4lower : ∀ k : ℕ, 5 ≤ k →
        (5 : ℝ) ≤ (1 / 2 : ℝ) ^ (-(2 * (k : ℤ))) * (t k - t (k - 1)) := by
      intro k hk
      have hk1 : k - 1 + 1 = k := by omega
      have hlam_p : (1 / 2 : ℝ) ^ (-(2 * (k : ℤ))) = (4 : ℝ) ^ k := by
        have hexp : -(2 * (k : ℤ)) = -((2 * k : ℕ) : ℤ) := by push_cast; ring
        rw [hexp, zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv, pow_mul]; norm_num
      have ht_k : t k = -((4 : ℝ) ^ (-(k : ℤ)) / 2 + 1 / ((k : ℝ) + 1)) := by
        simp only [t, lam, p, M, Real.one_rpow]
        have : (1 / 2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ (-(k : ℤ)) := by
          rw [zpow_neg, zpow_natCast, pow_mul, show (1 / 2 : ℝ) ^ 2 = (4 : ℝ)⁻¹ by norm_num,
            inv_pow]
        rw [this]; ring
      have ht_km1 : t (k - 1) = -((4 : ℝ) ^ (-((k - 1 : ℕ) : ℤ)) / 2 + 1 / (k : ℝ)) := by
        simp only [t, lam, p, M, Real.one_rpow]
        have : (1 / 2 : ℝ) ^ (2 * (k - 1)) = (4 : ℝ) ^ (-((k - 1 : ℕ) : ℤ)) := by
          rw [zpow_neg, zpow_natCast, pow_mul, show (1 / 2 : ℝ) ^ 2 = (4 : ℝ)⁻¹ by norm_num,
            inv_pow]
        rw [this, show ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) by exact_mod_cast hk1]; ring
      rw [hlam_p, ht_k, ht_km1]
      have h4k : (4 : ℝ) ^ k * (4 : ℝ) ^ (-((k - 1 : ℕ) : ℤ)) = 4 := by
        have hk_eq : (k : ℤ) = ((k - 1 : ℕ) : ℤ) + 1 := by omega
        rw [← zpow_natCast, hk_eq, ← zpow_add₀ (by norm_num)]
        have : ((k - 1 : ℕ) : ℤ) + 1 + -((k - 1 : ℕ) : ℤ) = 1 := by ring
        rw [this, zpow_one]
      have h40 : (4 : ℝ) ^ k * (4 : ℝ) ^ (-(k : ℤ)) = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
      have hfrac : 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) = 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
        have hk0 : (k : ℝ) ≠ 0 := by positivity
        have hk1' : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hk0, hk1']; ring
      have hexp : (4 : ℝ) ^ k * (-((4 : ℝ) ^ (-(k : ℤ)) / 2 + 1 / ((k : ℝ) + 1)) -
          -((4 : ℝ) ^ (-((k - 1 : ℕ) : ℤ)) / 2 + 1 / (k : ℝ))) =
          ((4 : ℝ) ^ k * (4 : ℝ) ^ (-((k - 1 : ℕ) : ℤ))) / 2 -
            ((4 : ℝ) ^ k * (4 : ℝ) ^ (-(k : ℤ))) / 2 +
            (4 : ℝ) ^ k * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by ring
      rw [hexp, h4k, h40, hfrac]
      have hpow_ge : 4 * ((k : ℝ) * ((k : ℝ) + 1)) ≤ (4 : ℝ) ^ k := by
        clear * - hk
        induction k, hk using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          have hm5 : (5 : ℝ) ≤ m := by exact_mod_cast hm
          have : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
          rw [this, pow_succ]
          nlinarith
      have hden_pos : 0 < (k : ℝ) * ((k : ℝ) + 1) := by positivity
      have hterm : 4 ≤ (4 : ℝ) ^ k * (1 / ((k : ℝ) * ((k : ℝ) + 1))) := by
        rw [mul_one_div, le_div_iff₀ hden_pos]
        exact hpow_ge
      linarith
    have hlim_val : M ^ (1 - p) * (p - 1)⁻¹ * (lam ^ (-(2 : ℤ)) - 1) = 3 / 2 := by
      simp only [lam, p, M, Real.one_rpow]
      norm_num
    rw [hlim_val] at hlim
    have hev := (hlim.eventually (gt_mem_nhds (by norm_num : (3 / 2 : ℝ) < 5))).and
      (eventually_ge_atTop (5 : ℕ))
    obtain ⟨k, hk_lt, hk5⟩ := hev.exists
    linarith [h4lower k hk5]

/-- **Section 5.1 profile matching (`\eqref{equ:Azeta}`, `\eqref{equ:profnumSHE}`, lines 730–746)**:
if $(p - 1)^{1/(p-1)} (p - 1 + \frac{(p-1)^2}{4p} A_\zeta^2)^{-1/(p-1)} = \alpha$ with $\alpha > 0$,
then $\frac{(p-1)^2}{4p} A_\zeta^2 = (p - 1)(\alpha^{1-p} - 1)$ and the rescaled profile evaluates
explicitly to $M (1 + (\alpha^{1-p} - 1) \lambda^{-2} z^2)^{-1/(p-1)}$. -/
theorem rescaled_heat_profile_match {p α lam M Aζ z : ℝ} (hp : 1 < p) (hα : 0 < α)
    (hmatch : (p - 1) ^ (1 / (p - 1)) *
      (p - 1 + (p - 1) ^ 2 / (4 * p) * Aζ ^ 2) ^ (-(1 / (p - 1))) = α) :
    (p - 1) ^ 2 / (4 * p) * Aζ ^ 2 = (p - 1) * (α ^ (1 - p) - 1) ∧
      M * (p - 1) ^ (1 / (p - 1)) *
        SemilinearHeat.gradientHeatProfile p ((p - 1) ^ 2 / (4 * p)) (lam⁻¹ * z * Aζ) =
      M * (1 + (α ^ (1 - p) - 1) * lam ^ (-(2 : ℤ)) * z ^ 2) ^ (-(1 / (p - 1))) := by
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hp1_ne : p - 1 ≠ 0 := hp1_pos.ne'
  have hbase_pos : 0 < p - 1 + (p - 1) ^ 2 / (4 * p) * Aζ ^ 2 := by positivity
  have hp_add_pos : 0 < p + 1 := by linarith
  have hpow : (α / (p - 1) ^ (1 / (p - 1))) ^ (1 - p) =
      ((p - 1 + (p - 1) ^ 2 / (4 * p) * Aζ ^ 2) ^ (-(1 / (p - 1)))) ^ (1 - p) := by
    congr 1
    rw [div_eq_iff (Real.rpow_pos_of_pos hp1_pos _).ne']
    linarith
  have hrhs_pow : ((p - 1 + (p - 1) ^ 2 / (4 * p) * Aζ ^ 2) ^ (-(1 / (p - 1)))) ^ (1 - p) =
      p - 1 + (p - 1) ^ 2 / (4 * p) * Aζ ^ 2 := by
    rw [← Real.rpow_mul hbase_pos.le]
    have hexp : -(1 / (p - 1)) * (1 - p) = 1 := by field_simp [hp1_ne]; ring
    rw [hexp, Real.rpow_one]
  have hlhs_pow : (α / (p - 1) ^ (1 / (p - 1))) ^ (1 - p) = (p - 1) * α ^ (1 - p) := by
    rw [Real.div_rpow hα.le (Real.rpow_pos_of_pos hp1_pos _).le,
      ← Real.rpow_mul hp1_pos.le]
    have hexp : 1 / (p - 1) * (1 - p) = -1 := by field_simp [hp1_ne]; ring
    rw [hexp, Real.rpow_neg_one, div_inv_eq_mul, mul_comm]
  have hquad : (p - 1) ^ 2 / (4 * p) * Aζ ^ 2 = (p - 1) * (α ^ (1 - p) - 1) := by
    linarith [hpow, hrhs_pow, hlhs_pow]
  refine ⟨hquad, ?_⟩
  rw [SemilinearHeat.gradientHeatProfile_apply]
  have hlam2 : lam⁻¹ ^ 2 = lam ^ (-(2 : ℤ)) := by
    rw [zpow_neg, zpow_two, inv_pow, sq]
  have harg : p - 1 + (p - 1) ^ 2 / (4 * p) * (lam⁻¹ * z * Aζ) ^ 2 =
      (p - 1) * (1 + (α ^ (1 - p) - 1) * lam ^ (-(2 : ℤ)) * z ^ 2) := by
    calc
      p - 1 + (p - 1) ^ 2 / (4 * p) * (lam⁻¹ * z * Aζ) ^ 2
          = p - 1 + ((p - 1) ^ 2 / (4 * p) * Aζ ^ 2) * lam⁻¹ ^ 2 * z ^ 2 := by ring
      _ = p - 1 + (p - 1) * (α ^ (1 - p) - 1) * lam ^ (-(2 : ℤ)) * z ^ 2 := by
            rw [hquad, hlam2]
      _ = (p - 1) * (1 + (α ^ (1 - p) - 1) * lam ^ (-(2 : ℤ)) * z ^ 2) := by ring
  have hfactor_nn : 0 ≤ 1 + (α ^ (1 - p) - 1) * lam ^ (-(2 : ℤ)) * z ^ 2 := by
    have hmul : 0 ≤ (p - 1) * (1 + (α ^ (1 - p) - 1) * lam ^ (-(2 : ℤ)) * z ^ 2) := by
      rw [← harg]
      positivity
    exact nonneg_of_mul_nonneg_right hmul hp1_pos
  rw [harg, Real.mul_rpow hp1_pos.le hfactor_nn]
  have hcancel : (p - 1) ^ (1 / (p - 1)) * (p - 1) ^ (-(1 / (p - 1))) = 1 := by
    rw [← Real.rpow_add hp1_pos, add_neg_cancel, Real.rpow_zero]
  calc
    M * (p - 1) ^ (1 / (p - 1)) *
        ((p - 1) ^ (-(1 / (p - 1))) *
          (1 + (α ^ (1 - p) - 1) * lam ^ (-(2 : ℤ)) * z ^ 2) ^ (-(1 / (p - 1))))
        = M * ((p - 1) ^ (1 / (p - 1)) * (p - 1) ^ (-(1 / (p - 1)))) *
            (1 + (α ^ (1 - p) - 1) * lam ^ (-(2 : ℤ)) * z ^ 2) ^ (-(1 / (p - 1))) := by ring
    _ = M * (1 + (α ^ (1 - p) - 1) * lam ^ (-(2 : ℤ)) * z ^ 2) ^ (-(1 / (p - 1))) := by
          rw [hcancel, mul_one]

/-- **Statement-discrepancy counterexample (`Num14.tex` line 743)**:
line 743 writes an extra outer exponent `^{-1/(p-1)}` on `f(\lambda^{-1} z (A\zeta))` instead of
`f(\lambda^{-1} z (A\zeta))` itself (`f(w) = (p-1 + b w^2)^{-1/(p-1)}` already carries the
exponent). For `p = 5`, `M = 1`, `z = 0`, `\alpha = 2/5`, the literal line-743 RHS evaluates to
`4^{1/16} ≠ 1`, whereas `M (p-1)^{1/(p-1)} f(\lambda^{-1} z (A\zeta)) = 1`. -/
theorem counterexample_line743_outer_rpow :
    let p : ℝ := 5
    let M : ℝ := 1
    let α : ℝ := 2 / 5
    let lam : ℝ := 1 / 2
    let z : ℝ := 0
    M * (p - 1) ^ (1 / (p - 1)) *
        (SemilinearHeat.gradientHeatProfile p ((p - 1) ^ 2 / (4 * p)) (lam⁻¹ * z * 1)) ^
          (-(1 / (p - 1))) ≠
      M * (1 + (α ^ (1 - p) - 1) * lam ^ (-(2 : ℤ)) * z ^ 2) ^ (-(1 / (p - 1))) := by
  intro p M α lam z h
  simp only [p, M, α, lam, z, SemilinearHeat.gradientHeatProfile_apply, mul_zero, zero_mul,
    zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, add_zero, one_mul,
    Real.one_rpow] at h
  have h1 : (4 : ℝ) ^ (4 : ℝ)⁻¹ * ((4 : ℝ) ^ (-(4 : ℝ)⁻¹)) ^ (-(4 : ℝ)⁻¹) =
      (4 : ℝ) ^ (5 / (16 : ℝ)) := by
    rw [← Real.rpow_mul zero_le_four, ← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
    congr 1; norm_num
  have hpow : (4 : ℝ) ^ (5 / (16 : ℝ)) = 1 := by
    rw [← h1]
    simpa [show (5 : ℝ) - 1 = 4 by norm_num] using h
  have hgt : (1 : ℝ) < (4 : ℝ) ^ (5 / (16 : ℝ)) :=
    Real.one_lt_rpow (by norm_num) (by norm_num)
  linarith

/-- **Statement-discrepancy counterexample (`Num14.tex` lines 912, 918, 920)**:
on lines 912–920, writing `[u^{(k)}]^{1-p} = \lambda^{-2k}(T - t_k)\kappa^{1-p}(1 + \dots)` gives
$\kappa^{1-p} = p - 1$ rather than $\kappa(p - 1)$. Consequently, using the true relation
$u^{(k)}(\xi_{k-1}^+, \tau_k^*) \sim M \alpha$ and $T - t_k \sim \lambda^{2k} M^{1-p} (p - 1)^{-1}$:
- the true identity gives $(M \alpha)^{1-p} / (\kappa^{1-p} M^{1-p} (p - 1)^{-1}) - 1 =
  \alpha^{1-p} - 1$, whereas
- the formula printed on line 920, $M^{1-p}((p - 1)\kappa \alpha^{1-p} - 1)$, differs whenever
  $p \ne 2$ (for $p = 5$, $\kappa = 4^{-1/4} \ne 1/4 = (p - 1)^{-1}$, so $(p - 1)\kappa \ne 1$). -/
theorem counterexample_zeta_limit_lines_912_920 :
    let p : ℝ := 5
    let M : ℝ := 1
    let α : ℝ := 2 / 5
    let κ : ℝ := (p - 1) ^ (-(1 / (p - 1)))
    (p - 1) * (κ * (M * α) ^ (1 - p) - M ^ (1 - p) * (p - 1)⁻¹) =
        M ^ (1 - p) * ((p - 1) * κ * α ^ (1 - p) - 1) ∧
      ((M * α) ^ (1 - p)) / (κ ^ (1 - p) * (M ^ (1 - p) * (p - 1)⁻¹)) - 1 =
        α ^ (1 - p) - 1 ∧
      M ^ (1 - p) * ((p - 1) * κ * α ^ (1 - p) - 1) ≠ M ^ (1 - p) * (α ^ (1 - p) - 1) := by
  intro p M α κ
  refine ⟨?_, ?_, ?_⟩
  · simp only [M, Real.one_rpow, one_mul]
    field_simp [show p - 1 ≠ 0 by norm_num]
  · have hκp : κ ^ (1 - p) = p - 1 := by
      dsimp [κ, p]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5 - 1)]
      norm_num
    rw [hκp]
    simp only [M, Real.one_rpow, one_mul]
    field_simp [show p - 1 ≠ 0 by norm_num]
  · intro h
    simp only [M, Real.one_rpow, one_mul] at h
    have hα_ne : α ^ (1 - p) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < α) _).ne'
    have hκ_eq : (p - 1) * κ = 1 := by
      have : ((p - 1) * κ - 1) * α ^ (1 - p) = 0 := by linear_combination h
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hα_ne)
    have hκ4 : κ = (4 : ℝ) ^ (-(1 / (4 : ℝ))) := by simp [κ, p]; norm_num
    rw [hκ4, show p - 1 = (4 : ℝ) by norm_num] at hκ_eq
    have h4 : (4 : ℝ) * (4 : ℝ) ^ (-(1 / (4 : ℝ))) = (4 : ℝ) ^ (3 / (4 : ℝ)) := by
      nth_rw 1 [← Real.rpow_one (4 : ℝ)]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
      congr 1; norm_num
    have hgt : (1 : ℝ) < (4 : ℝ) ^ (3 / (4 : ℝ)) :=
      Real.one_lt_rpow (by norm_num) (by norm_num)
    linarith

/-- **Repaired $\zeta_k$ limit (`Num14.tex` Section 5.2.2, lines 912–920)**: for arbitrary
$p > 1$, $M > 0$, $\alpha > 0$, $\lambda > 0$, and $\kappa = (p - 1)^{-1/(p-1)}$, assuming
$u_{\mathrm{val}}(k) \to M \alpha$ and $(T - t_k)/\lambda^{2k} \to M^{1-p}(p - 1)^{-1}$, we have
$\kappa^{1-p} = p - 1$, $\kappa^{p-1} = (p - 1)^{-1}$, the repaired difference
$(p - 1)(\kappa^{p-1} u_{\mathrm{val}}(k)^{1-p} - \lambda^{-2k}(T - t_k))$ converges to
$M^{1-p}(\alpha^{1-p} - 1)$, and the normalized ratio
$u_{\mathrm{val}}(k)^{1-p} / (\kappa^{1-p}((T - t_k)/\lambda^{2k})) - 1$ converges to
$\alpha^{1-p} - 1$. -/
theorem zeta_limit_repaired {p M α lam : ℝ} (hp : 1 < p) (hM : 0 < M) (hα : 0 < α)
    (hlam0 : 0 < lam) {u_val t : ℕ → ℝ} {T : ℝ}
    (hu_lim : Tendsto u_val atTop (𝓝 (M * α)))
    (hT_asymp : Tendsto (fun k : ℕ ↦ (T - t k) / lam ^ (2 * k)) atTop
      (𝓝 (M ^ (1 - p) * (p - 1)⁻¹))) :
    let κ : ℝ := (p - 1) ^ (-(1 / (p - 1)))
    κ ^ (1 - p) = p - 1 ∧
      κ ^ (p - 1) = (p - 1)⁻¹ ∧
      Tendsto
        (fun k : ℕ ↦ (p - 1) * (κ ^ (p - 1) * (u_val k) ^ (1 - p) -
          lam ^ (-(2 * (k : ℤ))) * (T - t k)))
        atTop (𝓝 (M ^ (1 - p) * (α ^ (1 - p) - 1))) ∧
      Tendsto
        (fun k : ℕ ↦ (u_val k) ^ (1 - p) / (κ ^ (1 - p) * ((T - t k) / lam ^ (2 * k))) - 1)
        atTop (𝓝 (α ^ (1 - p) - 1)) := by
  intro κ
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hp1_ne : p - 1 ≠ 0 := hp1_pos.ne'
  have hκ1 : κ ^ (1 - p) = p - 1 := by
    dsimp only [κ]
    rw [← Real.rpow_mul hp1_pos.le]
    have hexp : -(1 / (p - 1)) * (1 - p) = 1 := by field_simp [hp1_ne]; ring
    rw [hexp, Real.rpow_one]
  have hκ2 : κ ^ (p - 1) = (p - 1)⁻¹ := by
    dsimp only [κ]
    rw [← Real.rpow_mul hp1_pos.le]
    have hexp : -(1 / (p - 1)) * (p - 1) = -1 := by field_simp [hp1_ne]
    rw [hexp, Real.rpow_neg_one]
  have hMa_pos : 0 < M * α := mul_pos hM hα
  have hu_rpow : Tendsto (fun k : ℕ ↦ (u_val k) ^ (1 - p)) atTop
      (𝓝 (M ^ (1 - p) * α ^ (1 - p))) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (1 - p)) (M * α) :=
      Real.continuousAt_rpow_const (M * α) (1 - p) (Or.inl hMa_pos.ne')
    rw [← Real.mul_rpow hM.le hα.le]
    exact hcont.tendsto.comp hu_lim
  refine ⟨hκ1, hκ2, ?_, ?_⟩
  · have hcongr :
        (fun k : ℕ ↦ (p - 1) * (κ ^ (p - 1) * (u_val k) ^ (1 - p) -
          lam ^ (-(2 * (k : ℤ))) * (T - t k))) =
        (fun k : ℕ ↦ (u_val k) ^ (1 - p) - (p - 1) * ((T - t k) / lam ^ (2 * k))) := by
      ext k
      have hlam_z : lam ^ (-(2 * (k : ℤ))) = (lam ^ (2 * k))⁻¹ := by
        have hexp : -(2 * (k : ℤ)) = -((2 * k : ℕ) : ℤ) := by push_cast; ring
        rw [hexp, zpow_neg, zpow_natCast]
      rw [hκ2, hlam_z]
      field_simp [hp1_ne, (pow_pos hlam0 (2 * k)).ne']
    rw [hcongr]
    have hsub : Tendsto (fun k : ℕ ↦ (p - 1) * ((T - t k) / lam ^ (2 * k))) atTop
        (𝓝 (M ^ (1 - p))) := by
      have hlim_eq : (p - 1) * (M ^ (1 - p) * (p - 1)⁻¹) = M ^ (1 - p) := by
        field_simp [hp1_ne]
      rw [← hlim_eq]
      exact (tendsto_const_nhds (x := p - 1)).mul hT_asymp
    have hlim_eq : M ^ (1 - p) * α ^ (1 - p) - M ^ (1 - p) =
        M ^ (1 - p) * (α ^ (1 - p) - 1) := by ring
    rw [← hlim_eq]
    exact hu_rpow.sub hsub
  · have hden : Tendsto (fun k : ℕ ↦ κ ^ (1 - p) * ((T - t k) / lam ^ (2 * k))) atTop
        (𝓝 (M ^ (1 - p))) := by
      rw [hκ1]
      have hlim_eq : (p - 1) * (M ^ (1 - p) * (p - 1)⁻¹) = M ^ (1 - p) := by
        field_simp [hp1_ne]
      rw [← hlim_eq]
      exact (tendsto_const_nhds (x := p - 1)).mul hT_asymp
    have hMp_ne : M ^ (1 - p) ≠ 0 := (Real.rpow_pos_of_pos hM _).ne'
    have hdiv : Tendsto
        (fun k : ℕ ↦ (u_val k) ^ (1 - p) / (κ ^ (1 - p) * ((T - t k) / lam ^ (2 * k))))
        atTop (𝓝 (α ^ (1 - p))) := by
      have hlim_eq : M ^ (1 - p) * α ^ (1 - p) / M ^ (1 - p) = α ^ (1 - p) := by
        field_simp [hMp_ne]
      rw [← hlim_eq]
      exact hu_rpow.div hden hMp_ne
    exact hdiv.sub tendsto_const_nhds

/-- **Repaired Ginzburg–Landau profile substitution (`Num14.tex` line 965,
`\eqref{equ:profnumGL}`)**: for arbitrary $k \in \mathbb{N}$, $p > 1$, $M, \lambda > 0$, and
$\alpha, \delta, \theta, z \in \mathbb{R}$ with
$\mathrm{base} = 1 + (\alpha^{1-p} - 1)\lambda^{-2} z^2 > 0$, substituting
$T_{\mathrm{sub}} = \lambda^{2k} M^{1-p}(p - 1)^{-1}$ cancels the $(p - 1)$ prefactor completely
via $((p - 1)^{-1})^{-(1+i\delta)/(p-1)} (p - 1)^{-(1+i\delta)/(p-1)} = 1$, leaving
$M^{1+i\delta} \lambda^{-2ik\delta/(p-1)} e^{i\theta} \mathrm{base}^{-(1+i\delta)/(p-1)}$ with
no $(p - 1)^{i\delta/(p-1)}$ factor. -/
theorem gl_rescaled_profile_repaired (k : ℕ) {p M lam α δ θ z : ℝ}
    (hp : 1 < p) (hM : 0 < M) (hlam : 0 < lam) :
    let base : ℝ := 1 + (α ^ (1 - p) - 1) * lam ^ (-(2 : ℤ)) * z ^ 2
    let T_sub : ℝ := lam ^ (2 * k) * M ^ (1 - p) * (p - 1)⁻¹
    0 < base →
      ((lam : ℂ) ^ (2 * (k : ℂ) / ((p - 1 : ℝ) : ℂ))) *
          ((T_sub : ℂ) ^ (-(1 + Complex.I * (δ : ℂ)) / ((p - 1 : ℝ) : ℂ))) *
          Complex.exp (Complex.I * (θ : ℂ)) *
          (((((p - 1) * base : ℝ) : ℂ)) ^
            (-(1 + Complex.I * (δ : ℂ)) / ((p - 1 : ℝ) : ℂ))) =
        ((M : ℂ) ^ (1 + Complex.I * (δ : ℂ))) *
          ((lam : ℂ) ^ (-(2 * (k : ℂ) * Complex.I * (δ : ℂ) / ((p - 1 : ℝ) : ℂ)))) *
          Complex.exp (Complex.I * (θ : ℂ)) *
          ((base : ℂ) ^ (-(1 + Complex.I * (δ : ℂ)) / ((p - 1 : ℝ) : ℂ))) := by
  intro base T_sub hbase
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hp1_ne : p - 1 ≠ 0 := hp1_pos.ne'
  have hT_pos : 0 < T_sub := by dsimp [T_sub]; positivity
  have hpb_pos : 0 < (p - 1) * base := mul_pos hp1_pos hbase
  have hlogT : Real.log T_sub =
      2 * (k : ℝ) * Real.log lam + (1 - p) * Real.log M - Real.log (p - 1) := by
    dsimp [T_sub]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_rpow hM, Real.log_inv]
    push_cast; ring
  have hlogpb : Real.log ((p - 1) * base) = Real.log (p - 1) + Real.log base :=
    Real.log_mul hp1_ne hbase.ne'
  have hp1c_ne : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hp.ne')
  simp_rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hlam.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hT_pos.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpb_pos.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hM.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hbase.ne')]
  rw [← Complex.ofReal_log hlam.le, ← Complex.ofReal_log hT_pos.le,
    ← Complex.ofReal_log hpb_pos.le, ← Complex.ofReal_log hM.le,
    ← Complex.ofReal_log hbase.le, hlogT, hlogpb]
  simp only [← Complex.exp_add]
  congr 1
  push_cast
  field_simp [hp1c_ne]
  ring

/-- **Repaired Ginzburg–Landau polar factorization (`Num14.tex` line 975,
`\eqref{equ:phaseGL}`)**: for arbitrary $k \in \mathbb{N}$, $p > 1$, $M, \lambda > 0$,
$\delta, \theta \in \mathbb{R}$, and $\mathrm{base} > 0$, the repaired `\eqref{equ:profnumGL}`
right-hand side factors as
$$M \cdot \mathrm{base}^{-\frac{1}{p - 1}}
  \exp\!\left(i \left(\theta + \frac{\delta}{p - 1}\bigl((p - 1)\ln M - 2k\ln \lambda -
    \ln \mathrm{base}\bigr)\right)\right),$$
confirming that the phase contains $-2k \ln \lambda$ (not $-2k \ln \alpha$), no $\ln(p - 1)$
term, and $\delta \ln M = \frac{\delta}{p - 1}(p - 1)\ln M$ from $M^{1 + i\delta}$ (whereas line
975 also omits the $(p - 1)$ factor on $\ln M$). -/
theorem gl_rescaled_phase_repaired (k : ℕ) {p M lam δ θ base : ℝ}
    (hp : 1 < p) (hM : 0 < M) (hlam : 0 < lam) (hbase : 0 < base) :
    ((M : ℂ) ^ (1 + Complex.I * (δ : ℂ))) *
        ((lam : ℂ) ^ (-(2 * (k : ℂ) * Complex.I * (δ : ℂ) / ((p - 1 : ℝ) : ℂ)))) *
        Complex.exp (Complex.I * (θ : ℂ)) *
        ((base : ℂ) ^ (-(1 + Complex.I * (δ : ℂ)) / ((p - 1 : ℝ) : ℂ))) =
      ((M * base ^ (-(1 / (p - 1))) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((θ + (δ / (p - 1)) *
          ((p - 1) * Real.log M - 2 * (k : ℝ) * Real.log lam - Real.log base) : ℝ) : ℂ)) := by
  have hp1c_ne : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hp.ne')
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hM.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hlam.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hbase.ne'),
    ← Complex.ofReal_log hM.le, ← Complex.ofReal_log hlam.le, ← Complex.ofReal_log hbase.le]
  conv_rhs =>
    rw [show M * base ^ (-(1 / (p - 1))) =
        Real.exp (Real.log M) * Real.exp (Real.log base * -(1 / (p - 1))) by
      rw [Real.exp_log hM, ← Real.rpow_def_of_pos hbase]]
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_exp]
  simp only [← Complex.exp_add]
  congr 1
  push_cast
  field_simp [hp1c_ne]
  ring

/-- **Section 5.3 modulus profile (`\eqref{equ:modulusGL}`, line 972)**: taking the norm of the
repaired `\eqref{equ:profnumGL}` profile
$M^{1 + i \delta} \lambda^{-2 i k \delta / (p - 1)} e^{i \theta}
(1 + (\alpha^{1-p} - 1)\lambda^{-2} z^2)^{-(1 + i \delta)/(p - 1)}$ eliminates all pure phase
factors and leaves $M (1 + (\alpha^{1-p} - 1)\lambda^{-2} z^2)^{-1/(p-1)}$. -/
theorem gl_rescaled_profile_norm (k : ℕ) {M α lam p δ θ z : ℝ}
    (hM : 0 < M) (hlam : 0 < lam) (hp : 1 < p) :
    let base : ℝ := 1 + (α ^ (1 - p) - 1) * lam ^ (-(2 : ℤ)) * z ^ 2
    let rhs : ℂ := ((M : ℂ) ^ (1 + Complex.I * (δ : ℂ))) *
      ((lam : ℂ) ^ (-(2 * (k : ℂ) * Complex.I * (δ : ℂ) / ((p - 1 : ℝ) : ℂ)))) *
      Complex.exp (Complex.I * (θ : ℂ)) *
      ((base : ℂ) ^ (-(1 + Complex.I * (δ : ℂ)) / ((p - 1 : ℝ) : ℂ)))
    0 < base → ‖rhs‖ = M * base ^ (-(1 / (p - 1))) := by
  intro base rhs hbase
  dsimp [rhs]
  rw [gl_rescaled_phase_repaired k hp hM hlam hbase, norm_mul, Complex.norm_real]
  have hmod : 0 ≤ M * base ^ (-(1 / (p - 1))) :=
    mul_nonneg hM.le (Real.rpow_nonneg hbase.le _)
  have hexp :
      ‖Complex.exp (Complex.I * ((θ + (δ / (p - 1)) *
        ((p - 1) * Real.log M - 2 * (k : ℝ) * Real.log lam - Real.log base) : ℝ) : ℂ))‖ =
      1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [Real.norm_eq_abs, abs_of_nonneg hmod, hexp, mul_one]

/-- **Statement-discrepancy counterexample (`Num14.tex` line 965, `\eqref{equ:profnumGL}`)**:
substituting $T - t_k = \lambda^{2k} M^{1-p}(p - 1)^{-1}$ into
$\lambda^{2k/(p-1)} (T - t_k)^{-(1+i\delta)/(p-1)} (p - 1 + (\dots))^{(-(1+i\delta)/(p-1))}$
makes the $(p - 1)$ prefactor cancel:
$((p-1)^{-1})^{-(1+i\delta)/(p-1)} (p-1)^{-(1+i\delta)/(p-1)} = 1$, leaving
$M^{1+i\delta} \lambda^{-2ik\delta/(p-1)}
(1 + (\alpha^{1-p}-1)\lambda^{-2}z^2)^{-(1+i\delta)/(p-1)}$
with **no** $(p - 1)^{i\delta/(p-1)}$ factor. When $\delta = 1$, $p = 5$, $k = 0$, $M = 1$,
$\theta = 0$, $z = 0$, the extra factor $(p-1)^{i\delta/(p-1)} = 4^{i/4} \ne 1$. -/
theorem counterexample_gl_profile_line965 :
    let p : ℝ := 5
    let δ : ℝ := 1
    ((p - 1 : ℝ) : ℂ) ^ (Complex.I * (δ : ℂ) / ((p - 1 : ℝ) : ℂ)) ≠ 1 := by
  intro p δ h
  have hlog : ((p - 1 : ℝ) : ℂ) ^ (Complex.I * (δ : ℂ) / ((p - 1 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((Real.log 4 / 4 : ℝ) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((p - 1 : ℝ) : ℂ) ≠ 0)]
    have h4 : ((p - 1 : ℝ) : ℂ) = ((4 : ℝ) : ℂ) := by norm_num [p]
    rw [h4, ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 4)]
    congr 1
    push_cast [δ, p]; ring
  rw [hlog, Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have him : Real.log 4 / 4 = k * (2 * Real.pi) := by
    have h1 := congrArg Complex.im hk
    have h2 : (2 * (Real.pi : ℂ) * Complex.I).im = 2 * Real.pi := by
      simp [Complex.mul_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]
    simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
      Complex.intCast_re, Complex.intCast_im, h2] at h1
    linarith
  have hpos : 0 < Real.log 4 / 4 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hlt : Real.log 4 / 4 < 2 * Real.pi := by
    have hlog4 : Real.log 4 < 4 := by
      have : Real.log 4 ≤ 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    have hpi : 2 ≤ Real.pi := Real.two_le_pi
    linarith
  rcases Int.lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
    nlinarith [Real.pi_pos]
  · simp at him; linarith
  · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    nlinarith [Real.pi_pos]

/-- **Statement-discrepancy counterexample (`Num14.tex` line 975, `\eqref{equ:phaseGL}`)**:
taking the phase of `\eqref{equ:profnumGL}` replaces $\lambda^{-2ik\delta/(p-1)} =
\exp(-i \frac{2k\delta}{p-1}\ln \lambda)$ by $-2k\ln \lambda$ inside the $\delta/(p-1)$ term,
not $-2k\ln \alpha$ as printed in line 975: for $\lambda = 1/2$, $\alpha = 2/5$, $k = 1$,
$\frac{-2k\delta}{p-1} \ln \lambda \ne \frac{-2k\delta}{p-1} \ln \alpha$. -/
theorem counterexample_gl_phase_line975 :
    let p : ℝ := 5
    let δ : ℝ := 1
    let lam : ℝ := 1 / 2
    let α : ℝ := 2 / 5
    let k : ℕ := 1
    (δ / (p - 1)) * (-2 * (k : ℝ) * Real.log lam) ≠
      (δ / (p - 1)) * (-2 * (k : ℝ) * Real.log α) := by
  intro p δ lam α k h
  have hlog : Real.log lam = Real.log α := by
    have h1 : (δ / (p - 1)) * (-2 * (k : ℝ)) ≠ 0 := by norm_num [p, δ, k]
    have h' : (δ / (p - 1)) * (-2 * (k : ℝ)) * Real.log lam =
        (δ / (p - 1)) * (-2 * (k : ℝ)) * Real.log α := by linear_combination h
    exact mul_left_cancel₀ h1 h'
  have heq : lam = α := Real.log_injOn_pos (by norm_num [lam]) (by norm_num [α]) hlog
  norm_num [lam, α] at heq

end AsymptoticsAndErrata

end Papers.arxiv_1403_7547
