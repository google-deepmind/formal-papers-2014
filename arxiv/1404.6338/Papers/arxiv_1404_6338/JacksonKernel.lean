module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. G. Pleshakov, "One Counterexample of
   Comonotone Approximation of $2\pi$-periodic Function on Trigonometric Polynomials",
   arXiv:1404.6338 (v1), https://arxiv.org/abs/1404.6338. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1404_6338.Preliminaries

import PaperLib.Analysis.Approximation.Jackson.Direct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Jackson Kernel and Alternation Grid Constants

This module formalizes the fourth-power Jackson kernel `jacksonKernel N` and all grid and kernel
constants from Section 1 of Pleshakov (`arXiv:1404.6338`, equations (1)–(10)):

* Bridge from `AddCircle.trigPolySubspace (2 * Real.pi) n` to `IsTrigPoly n` and periodic
  interval integrals on `[-π, π]` and `[0, 2π]`.
* The Jackson kernel
  `jacksonKernel N t = 3 / (2 * N * (2 * N ^ 2 + 1)) * (sin(Nt/2) / sin(t/2))^4`
  (`1 / 2` times the real part of `AddCircle.circleJacksonKernel (T := 2 * Real.pi) N`), together
  with evenness, nonnegativity, degree `2 * N - 2`, unit normalization
  `(1 / π) * ∫_{-π}^π J_N = 1` (eq. (7)), and Jackson's $C^1$ deviation inequality
  `(1 / π) * |∫ (g(t) - g(x)) J_N(t - x)| ≤ (5 / N) * ‖g'‖` (eq. (8)).
* Grid products `Π(x)` and `Π_*(x)`, nearest-node half-distance `d ≤ π / 2` with `Π_*(x) > 0` on
  `(-2d, 2d)` (eqs. (1)–(2)), extrema `M`, `M₁`, `m`, Jackson degree `N` (eqs. (3)–(5)),
  quadrature shift `d^* ∈ (d/2, d]` (eq. (6)), kernel bounds `M̃`, `m̃ > 0`,
  constant `M̄ > 2 + π^3`, and the parameter regime `0 < b < π / (2 * N * M̄)` (eqs. (9)–(10)).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Finset Real

namespace Papers.arxiv_1404_6338

private lemma two_pi_pos' : 0 < 2 * Real.pi := by positivity

local instance instFactTwoPiPos' : Fact (0 < 2 * Real.pi) := ⟨two_pi_pos'⟩

/-! ### 1. Trigonometric Subspace Bridge and Periodic Integrals -/

section PeriodicHelpers

private lemma isTrigPoly_cos_nat' (k : ℕ) :
    IsTrigPoly k (fun x ↦ Real.cos ((k : ℝ) * x)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using isTrigPoly_const 0 1
  · refine ⟨0, fun j ↦ if j = k then 1 else 0, fun _ ↦ 0, fun x ↦ ?_⟩
    simp only [zero_mul, add_zero, zero_add]
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj])
      (fun h ↦ False.elim (h (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)))]
    simp

private lemma isTrigPoly_sin_nat' (k : ℕ) :
    IsTrigPoly k (fun x ↦ Real.sin ((k : ℝ) * x)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using isTrigPoly_const 0 0
  · refine ⟨0, fun _ ↦ 0, fun j ↦ if j = k then 1 else 0, fun x ↦ ?_⟩
    simp only [zero_mul, zero_add]
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj])
      (fun h ↦ False.elim (h (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)))]
    simp

private lemma isTrigPoly_re_and_im_of_mem_subspace {n : ℕ}
    {F : C(AddCircle (2 * Real.pi), ℂ)}
    (hF : F ∈ AddCircle.trigPolySubspace (2 * Real.pi) n) :
    IsTrigPoly n (fun x : ℝ ↦ (F (x : AddCircle (2 * Real.pi))).re) ∧
      IsTrigPoly n (fun x : ℝ ↦ (F (x : AddCircle (2 * Real.pi))).im) := by
  rw [AddCircle.trigPolySubspace_def] at hF
  induction hF using Submodule.span_induction with
  | mem _ hg =>
    rcases hg with ⟨k, hk, rfl⟩
    rw [Finset.mem_coe, Finset.mem_Icc] at hk
    have hre : (fun x : ℝ ↦
        (fourier (T := 2 * Real.pi) k (x : AddCircle (2 * Real.pi))).re) =
        fun x : ℝ ↦ Real.cos ((k : ℝ) * x) := by
      ext x
      rw [fourier_coe_apply,
        show 2 * (Real.pi : ℂ) * Complex.I * k * x / ((2 * Real.pi : ℝ) : ℂ) =
          (((k : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; field_simp [Real.pi_ne_zero],
        Complex.exp_ofReal_mul_I_re]
    have him : (fun x : ℝ ↦
        (fourier (T := 2 * Real.pi) k (x : AddCircle (2 * Real.pi))).im) =
        fun x : ℝ ↦ Real.sin ((k : ℝ) * x) := by
      ext x
      rw [fourier_coe_apply,
        show 2 * (Real.pi : ℂ) * Complex.I * k * x / ((2 * Real.pi : ℝ) : ℂ) =
          (((k : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; field_simp [Real.pi_ne_zero],
        Complex.exp_ofReal_mul_I_im]
    rw [hre, him]
    rcases le_or_gt 0 k with hk0 | hk0
    · set m : ℕ := k.toNat
      have hm_eq : (k : ℝ) = (m : ℝ) := by
        exact_mod_cast (Int.toNat_of_nonneg hk0).symm
      have hmn : m ≤ n := by omega
      simp_rw [hm_eq]
      exact ⟨(isTrigPoly_cos_nat' m).mono hmn, (isTrigPoly_sin_nat' m).mono hmn⟩
    · set m : ℕ := (-k).toNat
      have hm_eq : (k : ℝ) = -((m : ℝ)) := by
        have : -k = (m : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
        exact_mod_cast (by omega : k = -(m : ℤ))
      have hmn : m ≤ n := by omega
      simp_rw [hm_eq, neg_mul, Real.cos_neg, Real.sin_neg]
      exact ⟨(isTrigPoly_cos_nat' m).mono hmn, ((isTrigPoly_sin_nat' m).mono hmn).neg⟩
  | zero =>
    simp only [ContinuousMap.coe_zero, Pi.zero_apply, Complex.zero_re, Complex.zero_im]
    exact ⟨isTrigPoly_const n 0, isTrigPoly_const n 0⟩
  | add F₁ F₂ _ _ ih₁ ih₂ =>
    simp only [ContinuousMap.coe_add, Pi.add_apply, Complex.add_re, Complex.add_im]
    exact ⟨ih₁.1.add ih₂.1, ih₁.2.add ih₂.2⟩
  | smul c F _ ih =>
    have hre : (fun x : ℝ ↦ ((c • F) (x : AddCircle (2 * Real.pi))).re) =
        fun x : ℝ ↦ c.re * (F (x : AddCircle (2 * Real.pi))).re -
          c.im * (F (x : AddCircle (2 * Real.pi))).im := by
      ext x; simp [Complex.mul_re]
    have him : (fun x : ℝ ↦ ((c • F) (x : AddCircle (2 * Real.pi))).im) =
        fun x : ℝ ↦ c.re * (F (x : AddCircle (2 * Real.pi))).im +
          c.im * (F (x : AddCircle (2 * Real.pi))).re := by
      ext x; simp [Complex.mul_im]
    rw [hre, him]
    exact ⟨(ih.1.smul c.re).sub (ih.2.smul c.im), (ih.2.smul c.re).add (ih.1.smul c.im)⟩

/-- Any real-valued function on `ℝ` lifted from `AddCircle.trigPolySubspace (2 * Real.pi) n`
belongs to `IsTrigPoly n`. -/
theorem isTrigPoly_of_mem_trigPolySubspace {n : ℕ}
    {F : C(AddCircle (2 * Real.pi), ℂ)}
    (hF : F ∈ AddCircle.trigPolySubspace (2 * Real.pi) n)
    {f : ℝ → ℝ} (hf : ∀ x : ℝ, (f x : ℂ) = F (x : AddCircle (2 * Real.pi))) :
    IsTrigPoly n f := by
  have heq : f = fun x : ℝ ↦ (F (x : AddCircle (2 * Real.pi))).re := by
    ext x; rw [← hf x, Complex.ofReal_re]
  rw [heq]
  exact (isTrigPoly_re_and_im_of_mem_subspace hF).1

/-- Interval integral of a continuous `2π`-periodic function over `[a, a + 2π]` equals
`2π` times its Haar integral on `AddCircle (2 * π)`. -/
theorem intervalIntegral_periodic_eq_haar {f : ℝ → ℝ}
    (hper : Function.Periodic f (2 * Real.pi)) (hcont : Continuous f) (a : ℝ) :
    ∫ x in a..(a + 2 * Real.pi), f x =
      (2 * Real.pi) *
        ∫ u : AddCircle (2 * Real.pi),
          (AddCircle.liftPeriodic (T := 2 * Real.pi) (fun x ↦ (f x : ℂ))
            (fun x ↦ by simp [hper x]) (Complex.continuous_ofReal.comp hcont) u).re
          ∂AddCircle.haarAddCircle := by
  have hp : Function.Periodic (fun x ↦ (f x : ℂ)) (2 * Real.pi) :=
    fun x ↦ by simp [hper x]
  set F : C(AddCircle (2 * Real.pi), ℂ) :=
    AddCircle.liftPeriodic (T := 2 * Real.pi) (fun x ↦ (f x : ℂ)) hp
      (Complex.continuous_ofReal.comp hcont)
  have hhaar : (∫ u : AddCircle (2 * Real.pi), (F u).re ∂AddCircle.haarAddCircle) =
      (2 * Real.pi)⁻¹ * ∫ u : AddCircle (2 * Real.pi), (F u).re := by
    rw [AddCircle.integral_haarAddCircle, smul_eq_mul]
  have hpre := AddCircle.intervalIntegral_preimage (2 * Real.pi) a
    (fun u : AddCircle (2 * Real.pi) ↦ (F u).re)
  rw [hhaar, ← hpre, mul_inv_cancel_left₀ two_pi_pos'.ne']
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  dsimp only [F]
  rw [AddCircle.liftPeriodic_coe, Complex.ofReal_re]

/-- For any continuous `2π`-periodic function `f`, `∫ x in (-π)..π, f x = ∫ x in 0..(2π), f x`. -/
theorem intervalIntegral_neg_pi_pi_eq_zero_two_pi {f : ℝ → ℝ}
    (hper : Function.Periodic f (2 * Real.pi)) (hcont : Continuous f) :
    ∫ x in (-Real.pi)..Real.pi, f x = ∫ x in (0 : ℝ)..(2 * Real.pi), f x := by
  have h1 := intervalIntegral_periodic_eq_haar hper hcont (-Real.pi)
  have h2 := intervalIntegral_periodic_eq_haar hper hcont 0
  have hp : Function.Periodic (fun x ↦ (f x : ℂ)) (2 * Real.pi) :=
    fun x ↦ by simp [hper x]
  have hhaar :
      (∫ u : AddCircle (2 * Real.pi),
        (AddCircle.liftPeriodic (T := 2 * Real.pi) (fun x ↦ (f x : ℂ))
          (fun x ↦ by simp [hper x]) (Complex.continuous_ofReal.comp hcont) u).re
        ∂AddCircle.haarAddCircle) =
      (∫ u : AddCircle (2 * Real.pi),
        (AddCircle.liftPeriodic (T := 2 * Real.pi) (fun x ↦ (f x : ℂ))
          hp (Complex.continuous_ofReal.comp hcont) u).re
        ∂AddCircle.haarAddCircle) := rfl
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at h1
  rw [zero_add] at h2
  exact h1.trans (by rw [hhaar, h2])

/-- Translation invariance of `∫ x in a..(a + 2π), f x` for continuous `2π`-periodic `f`. -/
theorem intervalIntegral_periodic_sub_const {f : ℝ → ℝ}
    (hper : Function.Periodic f (2 * Real.pi)) (hcont : Continuous f) (a c : ℝ) :
    ∫ x in a..(a + 2 * Real.pi), f (x - c) = ∫ x in a..(a + 2 * Real.pi), f x := by
  have hper_c : Function.Periodic (fun x ↦ f (x - c)) (2 * Real.pi) :=
    fun x ↦ by dsimp only; rw [add_sub_right_comm, hper (x - c)]
  have hcont_c : Continuous (fun x ↦ f (x - c)) :=
    hcont.comp (continuous_id.sub continuous_const)
  rw [intervalIntegral_periodic_eq_haar hper_c hcont_c a,
    intervalIntegral_periodic_eq_haar hper hcont a]
  congr 1
  have hp : Function.Periodic (fun x ↦ (f x : ℂ)) (2 * Real.pi) :=
    fun x ↦ by simp [hper x]
  have hp_c : Function.Periodic (fun x ↦ (f (x - c) : ℂ)) (2 * Real.pi) :=
    fun x ↦ by simp [hper_c x]
  set F : C(AddCircle (2 * Real.pi), ℂ) :=
    AddCircle.liftPeriodic (T := 2 * Real.pi) (fun x ↦ (f x : ℂ)) hp
      (Complex.continuous_ofReal.comp hcont)
  set Fc : C(AddCircle (2 * Real.pi), ℂ) :=
    AddCircle.liftPeriodic (T := 2 * Real.pi) (fun x ↦ (f (x - c) : ℂ)) hp_c
      (Complex.continuous_ofReal.comp hcont_c)
  have hFc_eq : (fun u : AddCircle (2 * Real.pi) ↦ (Fc u).re) =
      fun u : AddCircle (2 * Real.pi) ↦ (F (u - (c : AddCircle (2 * Real.pi)))).re := by
    ext u
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective u
    dsimp only [Fc, F]
    rw [← QuotientAddGroup.mk_sub, AddCircle.liftPeriodic_coe, AddCircle.liftPeriodic_coe]
  have hlift_eq :
      (∫ u : AddCircle (2 * Real.pi),
        (AddCircle.liftPeriodic (T := 2 * Real.pi) (fun x ↦ (f (x - c) : ℂ))
          (fun x ↦ by simp [hper_c x]) (Complex.continuous_ofReal.comp hcont_c) u).re
        ∂AddCircle.haarAddCircle) =
      ∫ u : AddCircle (2 * Real.pi), (Fc u).re ∂AddCircle.haarAddCircle := rfl
  have hlift_eq2 :
      (∫ u : AddCircle (2 * Real.pi),
        (AddCircle.liftPeriodic (T := 2 * Real.pi) (fun x ↦ (f x : ℂ))
          (fun x ↦ by simp [hper x]) (Complex.continuous_ofReal.comp hcont) u).re
        ∂AddCircle.haarAddCircle) =
      ∫ u : AddCircle (2 * Real.pi), (F u).re ∂AddCircle.haarAddCircle := rfl
  rw [hlift_eq, hlift_eq2, hFc_eq]
  exact integral_sub_right_eq_self
    (fun u : AddCircle (2 * Real.pi) ↦ (F u).re) (c : AddCircle (2 * Real.pi))

end PeriodicHelpers

/-! ### 2. The Jackson Kernel $J_N$ and Properties (a), (b), (c) -/

section JacksonKernel

/-- The `N`-th Jackson kernel `J_N(t) = 3 / (2N(2N^2 + 1)) * (sin(Nt/2) / sin(t/2))^4`
normalized so that `(1 / π) * ∫_{-π}^π J_N(t) dt = 1`. -/
def jacksonKernel (N : ℕ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (AddCircle.circleJacksonKernel (T := 2 * Real.pi) N (t : AddCircle (2 * Real.pi))).re

/-- Definitional formula for `jacksonKernel`. -/
theorem jacksonKernel_def (N : ℕ) (t : ℝ) :
    jacksonKernel N t =
      (1 / 2 : ℝ) *
        (AddCircle.circleJacksonKernel (T := 2 * Real.pi) N (t : AddCircle (2 * Real.pi))).re :=
  rfl

/-- `jacksonKernel N` is `2π`-periodic. -/
theorem jacksonKernel_periodic (N : ℕ) :
    Function.Periodic (jacksonKernel N) (2 * Real.pi) := by
  intro t
  simp only [jacksonKernel_def, AddCircle.coe_add, AddCircle.coe_period, add_zero]

/-- `jacksonKernel N` is even (`J_N(-t) = J_N(t)`). -/
@[simp] theorem jacksonKernel_even (N : ℕ) (t : ℝ) :
    jacksonKernel N (-t) = jacksonKernel N t := by
  simp only [jacksonKernel_def, QuotientAddGroup.mk_neg, AddCircle.circleJacksonKernel_neg]

/-- `jacksonKernel N` is everywhere nonnegative (`J_N(t) ≥ 0`). -/
theorem jacksonKernel_nonneg (N : ℕ) (t : ℝ) :
    0 ≤ jacksonKernel N t :=
  mul_nonneg (by norm_num) (AddCircle.circleJacksonKernel_re_nonneg N _)

/-- Property (a): for `1 ≤ N`, `jacksonKernel N` is an even nonnegative trigonometric
polynomial of degree `≤ 2 * N - 2`. -/
theorem isTrigPoly_jacksonKernel {N : ℕ} (hN : 1 ≤ N) :
    IsTrigPoly (2 * N - 2) (jacksonKernel N) := by
  let F : C(AddCircle (2 * Real.pi), ℂ) :=
    ((1 / 2 : ℝ) : ℂ) • ⟨AddCircle.circleJacksonKernel (T := 2 * Real.pi) N,
      AddCircle.continuous_circleJacksonKernel N⟩
  have hF_mem : F ∈ AddCircle.trigPolySubspace (2 * Real.pi) (2 * N - 2) :=
    Submodule.smul_mem _ _ (AddCircle.circleJacksonKernel_mem_trigPolySubspace hN)
  refine isTrigPoly_of_mem_trigPolySubspace hF_mem fun x ↦ ?_
  dsimp only [F, jacksonKernel]
  rw [ContinuousMap.smul_apply, ContinuousMap.coe_mk, smul_eq_mul,
    ← AddCircle.ofReal_re_circleJacksonKernel]
  push_cast
  rfl

/-- Continuity of `jacksonKernel N`. -/
@[fun_prop] theorem continuous_jacksonKernel (N : ℕ) :
    Continuous (jacksonKernel N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h0 : jacksonKernel 0 = fun _ ↦ 0 := by ext t; simp [jacksonKernel]
    rw [h0]; exact continuous_zero
  · exact (isTrigPoly_jacksonKernel hN).contDiff 0 |>.continuous

/-- Smoothness (`C^∞`) of `jacksonKernel N`. -/
theorem contDiff_jacksonKernel (N : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (jacksonKernel N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h0 : jacksonKernel 0 = fun _ ↦ 0 := by ext t; simp [jacksonKernel]
    rw [h0]; exact contDiff_const
  · rw [contDiff_infty]
    exact fun m ↦ (isTrigPoly_jacksonKernel hN).contDiff m

/-- Closed-form trigonometric quotient `J_N(t) = 3 / (2N(2N^2 + 1)) * (sin(Nt/2) / sin(t/2))^4`
for `1 ≤ N` whenever `sin(t / 2) ≠ 0`. -/
theorem jacksonKernel_eq_div {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : Real.sin (t / 2) ≠ 0) :
    jacksonKernel N t =
      3 / (2 * (N : ℝ) * (2 * (N : ℝ) ^ 2 + 1)) *
        (Real.sin ((N : ℝ) * t / 2) / Real.sin (t / 2)) ^ 4 := by
  have hsin : Real.sin (Real.pi * t / (2 * Real.pi)) ≠ 0 := by
    rwa [show Real.pi * t / (2 * Real.pi) = t / 2 by field_simp [Real.pi_ne_zero]]
  have hfej := AddCircle.circleFejerKernel_coe_of_sin_ne_zero (T := 2 * Real.pi) hN hsin
  rw [show Real.pi * t / (2 * Real.pi) = t / 2 by field_simp [Real.pi_ne_zero],
    show (N : ℝ) * Real.pi * t / (2 * Real.pi) = (N : ℝ) * t / 2 by
      field_simp [Real.pi_ne_zero]] at hfej
  rw [jacksonKernel_def, AddCircle.circleJacksonKernel_of_one_le hN, hfej,
    AddCircle.jacksonNormConst_def, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hN_ne, ht]

/-- Value of `jacksonKernel N` at `t = 0` for `1 ≤ N`:
`J_N(0) = 3 * N^3 / (2 * (2 * N^2 + 1)) > 0`. -/
theorem jacksonKernel_zero {N : ℕ} (hN : 1 ≤ N) :
    jacksonKernel N 0 = 3 * (N : ℝ) ^ 3 / (2 * (2 * (N : ℝ) ^ 2 + 1)) := by
  have hfej : AddCircle.circleFejerKernel (T := 2 * Real.pi) N (0 : AddCircle (2 * Real.pi)) =
      ((N : ℝ) : ℂ) := AddCircle.circleFejerKernel_zero_right (T := 2 * Real.pi) N
  rw [jacksonKernel_def, show ((0 : ℝ) : AddCircle (2 * Real.pi)) = 0 from rfl,
    AddCircle.circleJacksonKernel_of_one_le hN, hfej, AddCircle.jacksonNormConst_def,
    ← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hN_ne]

/-- Strict positivity of `jacksonKernel N t` when `1 ≤ N`, `sin(t / 2) ≠ 0`, and
`sin(N * t / 2) ≠ 0`. -/
theorem jacksonKernel_pos_of_sin_ne_zero {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht1 : Real.sin (t / 2) ≠ 0) (ht2 : Real.sin ((N : ℝ) * t / 2) ≠ 0) :
    0 < jacksonKernel N t := by
  rw [jacksonKernel_eq_div hN ht1]
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hdiv : (Real.sin ((N : ℝ) * t / 2) / Real.sin (t / 2)) ^ 4 =
      ((Real.sin ((N : ℝ) * t / 2) / Real.sin (t / 2)) ^ 2) ^ 2 := by ring
  rw [hdiv]
  have hsq : 0 < (Real.sin ((N : ℝ) * t / 2) / Real.sin (t / 2)) ^ 2 :=
    sq_pos_of_ne_zero (div_ne_zero ht2 ht1)
  positivity

/-- Property (b), eq. (7): `(1 / π) * ∫_{-π}^π J_N(t) dt = 1` for `1 ≤ N`. -/
theorem integral_jacksonKernel_eq_pi {N : ℕ} (hN : 1 ≤ N) :
    (1 / Real.pi) * ∫ t in (-Real.pi)..Real.pi, jacksonKernel N t = 1 := by
  have hper := jacksonKernel_periodic N
  have hcont := continuous_jacksonKernel N
  have hint := intervalIntegral_periodic_eq_haar hper hcont (-Real.pi)
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hint
  have hp : Function.Periodic (fun x ↦ (jacksonKernel N x : ℂ)) (2 * Real.pi) :=
    fun x ↦ by simp [hper x]
  have heq : (fun u : AddCircle (2 * Real.pi) ↦
      (AddCircle.liftPeriodic (T := 2 * Real.pi) (fun x ↦ (jacksonKernel N x : ℂ))
        (fun x ↦ by simp [hper x]) (Complex.continuous_ofReal.comp hcont) u).re) =
      fun u : AddCircle (2 * Real.pi) ↦
        (1 / 2 : ℝ) * (AddCircle.circleJacksonKernel (T := 2 * Real.pi) N u).re := by
    ext u
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective u
    rw [show AddCircle.liftPeriodic (T := 2 * Real.pi) (fun x ↦ (jacksonKernel N x : ℂ))
        (fun x ↦ by simp [hper x]) (Complex.continuous_ofReal.comp hcont)
        (x : AddCircle (2 * Real.pi)) = (jacksonKernel N x : ℂ)
      from AddCircle.liftPeriodic_coe _ hp _ x, Complex.ofReal_re, jacksonKernel_def]
  rw [hint, heq, integral_const_mul,
    AddCircle.integral_re_circleJacksonKernel (T := 2 * Real.pi) hN]
  field_simp [Real.pi_ne_zero]

/-- Integral of `jacksonKernel N` over `[0, 2π]` equals `π` for `1 ≤ N`. -/
theorem integral_jacksonKernel_zero_two_pi {N : ℕ} (hN : 1 ≤ N) :
    (1 / Real.pi) * ∫ t in (0 : ℝ)..(2 * Real.pi), jacksonKernel N t = 1 := by
  rw [← intervalIntegral_neg_pi_pi_eq_zero_two_pi
    (jacksonKernel_periodic N) (continuous_jacksonKernel N)]
  exact integral_jacksonKernel_eq_pi hN

/-- Property (c), eq. (8): for any `2π`-periodic `C^1` function `g` and `1 ≤ N`,
`(1 / π) * |∫_{-π}^π (g(t) - g(x)) J_N(t - x) dt| ≤ (5 / N) * ‖g'‖`. -/
theorem abs_integral_sub_mul_jacksonKernel_le {N : ℕ} (hN : 1 ≤ N)
    {g : ℝ → ℝ} (hg_per : Function.Periodic g (2 * Real.pi)) (hg_cd : ContDiff ℝ 1 g)
    (x : ℝ) :
    (1 / Real.pi) *
        |∫ t in (-Real.pi)..Real.pi, (g t - g x) * jacksonKernel N (t - x)| ≤
      (5 / (N : ℝ)) * supNormPeriodic (deriv g) := by
  have hg_cont : Continuous g := (hg_cd.of_le le_rfl).continuous
  have hg'_per : Function.Periodic (deriv g) (2 * Real.pi) := fun t ↦ by
    have hd1 : HasDerivAt (fun u ↦ g (u + 2 * Real.pi)) (deriv g (t + 2 * Real.pi)) t := by
      simpa using (hg_cd.differentiable (by decide) (t + 2 * Real.pi)).hasDerivAt.comp_add_const
        t (2 * Real.pi)
    rw [show (fun u ↦ g (u + 2 * Real.pi)) = g from funext hg_per] at hd1
    exact hd1.unique (hg_cd.differentiable (by decide) t).hasDerivAt
  have hg'_cont : Continuous (deriv g) := hg_cd.continuous_deriv le_rfl
  have hp : Function.Periodic (fun t ↦ (g t : ℂ)) (2 * Real.pi) :=
    fun t ↦ by simp [hg_per t]
  set F : C(AddCircle (2 * Real.pi), ℂ) :=
    AddCircle.liftPeriodic (T := 2 * Real.pi) (fun t ↦ (g t : ℂ)) hp
      (Complex.continuous_ofReal.comp hg_cont)
  set δ : ℝ := (5 - Real.pi * Real.sqrt 2) / (N : ℝ)
  have hpi_sqrt2 : Real.pi * Real.sqrt 2 < 5 := by
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hsqrt2_lt : Real.sqrt 2 < 1.42 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    nlinarith [Real.pi_pos, Real.sqrt_pos.mpr two_pos]
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hpi_sqrt2) hN_pos
  have hjack := AddCircle.norm_sub_circleJacksonMean_le (T := 2 * Real.pi) hN hδ_pos F
  have hmod : AddCircle.supModulus F δ ≤ supNormPeriodic (deriv g) * δ := by
    have hpow := AddCircle.supModulus_le_of_norm_sub_le_mul_dist_rpow zero_le_one
      (supNormPeriodic_nonneg (deriv g)) (f := ⇑F) (fun u v ↦ ?_) hδ_pos.le
    · simpa only [Real.rpow_one] using hpow
    · obtain ⟨u₀, rfl⟩ := QuotientAddGroup.mk_surjective u
      obtain ⟨v₀, rfl⟩ := QuotientAddGroup.mk_surjective v
      obtain ⟨w, hw_coe, hw_norm, _⟩ :=
        AddCircle.exists_coe_eq_and_abs_eq_norm
          ((u₀ : AddCircle (2 * Real.pi)) - (v₀ : AddCircle (2 * Real.pi)))
      have hu_eq : (u₀ : AddCircle (2 * Real.pi)) =
          ((v₀ + w : ℝ) : AddCircle (2 * Real.pi)) := by
        rw [QuotientAddGroup.mk_add, hw_coe, add_sub_cancel]
      rw [hu_eq]
      dsimp only [F]
      rw [AddCircle.liftPeriodic_coe, AddCircle.liftPeriodic_coe, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun t _ ↦ (hg_cd.differentiable (by decide)) t)
        (fun t _ ↦ (Real.norm_eq_abs _).trans_le (abs_le_supNormPeriodic hg'_per hg'_cont t))
        convex_univ (Set.mem_univ v₀) (Set.mem_univ (v₀ + w))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, show (v₀ + w) - v₀ = w by ring, hw_norm,
        ← dist_eq_norm] at hmvt
      simpa only [Real.rpow_one, ← hu_eq] using hmvt
  have hmean_val :
      ((F - AddCircle.circleJacksonMean (T := 2 * Real.pi) N F)
        (x : AddCircle (2 * Real.pi))).re =
      (1 / Real.pi) *
        ∫ t in (-Real.pi)..Real.pi, (g x - g t) * jacksonKernel N (t - x) := by
    have hF_int : Integrable (⇑F) AddCircle.haarAddCircle :=
      F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hconst : AddCircle.circleConv
        (AddCircle.circleJacksonKernel (T := 2 * Real.pi) N) (fun _ ↦ F x) x = F x := by
      rw [AddCircle.circleConv_const, AddCircle.integral_circleJacksonKernel hN, one_smul]
    have hsub := congr_fun (AddCircle.circleConv_sub_right_of_continuous_left
      (AddCircle.continuous_circleJacksonKernel N) (integrable_const (F x)) hF_int) x
    rw [Pi.sub_apply, hconst, AddCircle.circleConv_eq_swap] at hsub
    have hdiff_eq : (F - AddCircle.circleJacksonMean (T := 2 * Real.pi) N F)
        (x : AddCircle (2 * Real.pi)) =
        ∫ y : AddCircle (2 * Real.pi),
          AddCircle.circleJacksonKernel (T := 2 * Real.pi) N
            ((x : AddCircle (2 * Real.pi)) - y) •
            (F (x : AddCircle (2 * Real.pi)) - F y) ∂AddCircle.haarAddCircle := by
      simpa only [ContinuousMap.sub_apply, AddCircle.coe_circleJacksonMean, Pi.sub_apply] using
        hsub.symm
    rw [hdiff_eq]
    set integrandC : AddCircle (2 * Real.pi) → ℂ := fun y ↦
      AddCircle.circleJacksonKernel (T := 2 * Real.pi) N
        ((x : AddCircle (2 * Real.pi)) - y) • (F (x : AddCircle (2 * Real.pi)) - F y)
    have hintC : Integrable integrandC AddCircle.haarAddCircle :=
      (Continuous.smul ((AddCircle.continuous_circleJacksonKernel N).comp
        (continuous_const.sub continuous_id))
        (continuous_const.sub F.continuous)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hre_comm : (∫ y : AddCircle (2 * Real.pi), integrandC y ∂AddCircle.haarAddCircle).re =
        ∫ y : AddCircle (2 * Real.pi), (integrandC y).re ∂AddCircle.haarAddCircle := by
      simpa using (Complex.reCLM.integral_comp_comm hintC).symm
    rw [hre_comm]
    set h : ℝ → ℝ := fun t ↦ (g x - g t) * jacksonKernel N (t - x)
    have hh_per : Function.Periodic h (2 * Real.pi) := fun t ↦ by
      dsimp only [h]
      rw [hg_per t, show (t + 2 * Real.pi) - x = (t - x) + 2 * Real.pi by ring,
        jacksonKernel_periodic N (t - x)]
    have hh_cont : Continuous h := by
      dsimp only [h]
      exact (continuous_const.sub hg_cont).mul
        ((continuous_jacksonKernel N).comp (continuous_id.sub continuous_const))
    have hhaar := intervalIntegral_periodic_eq_haar hh_per hh_cont (-Real.pi)
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hhaar
    have hhp : Function.Periodic (fun t ↦ (h t : ℂ)) (2 * Real.pi) :=
      fun t ↦ by simp [hh_per t]
    have hLift_eq : (fun y : AddCircle (2 * Real.pi) ↦ (integrandC y).re) =
        fun y : AddCircle (2 * Real.pi) ↦
          2 * (AddCircle.liftPeriodic (T := 2 * Real.pi) (fun t ↦ (h t : ℂ))
            hhp (Complex.continuous_ofReal.comp hh_cont) y).re := by
      ext y
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
      dsimp only [integrandC, F, h]
      rw [← QuotientAddGroup.mk_sub, AddCircle.liftPeriodic_coe, AddCircle.liftPeriodic_coe,
        AddCircle.liftPeriodic_coe, smul_eq_mul, ← Complex.ofReal_sub,
        ← AddCircle.ofReal_re_circleJacksonKernel, ← Complex.ofReal_mul, Complex.ofReal_re,
        Complex.ofReal_re, show (x : ℝ) - t = -(t - x) by ring,
        AddCircle.coe_neg, AddCircle.circleJacksonKernel_neg, jacksonKernel_def]
      ring
    have hLift_congr :
        (∫ y : AddCircle (2 * Real.pi), (integrandC y).re ∂AddCircle.haarAddCircle) =
        2 * ∫ u : AddCircle (2 * Real.pi),
          (AddCircle.liftPeriodic (T := 2 * Real.pi) (fun t ↦ (h t : ℂ))
            (fun t ↦ by simp [hh_per t]) (Complex.continuous_ofReal.comp hh_cont) u).re
          ∂AddCircle.haarAddCircle := by
      rw [hLift_eq, integral_const_mul]
    rw [hLift_congr, hhaar]
    field_simp [Real.pi_ne_zero]
  have hpoint : (1 / Real.pi) *
      |∫ t in (-Real.pi)..Real.pi, (g t - g x) * jacksonKernel N (t - x)| ≤
      ‖F - AddCircle.circleJacksonMean (T := 2 * Real.pi) N F‖ := by
    have hneg_int : (∫ t in (-Real.pi)..Real.pi, (g t - g x) * jacksonKernel N (t - x)) =
        -(∫ t in (-Real.pi)..Real.pi, (g x - g t) * jacksonKernel N (t - x)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hneg_int, abs_neg, ← abs_of_pos (by positivity : 0 < 1 / Real.pi), ← abs_mul,
      ← hmean_val]
    exact (Complex.abs_re_le_norm _).trans
      ((F - AddCircle.circleJacksonMean (T := 2 * Real.pi) N F).norm_coe_le_norm _)
  refine hpoint.trans (hjack.trans ?_)
  refine (mul_le_mul_of_nonneg_left hmod (by positivity)).trans_eq ?_
  have h5_ne : (5 - Real.pi * Real.sqrt 2) ≠ 0 := (sub_pos.mpr hpi_sqrt2).ne'
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
  dsimp only [δ]
  field_simp [hN_pos.ne', h5_ne]
  linear_combination -Real.pi * supNormPeriodic (deriv g) * hs2

end JacksonKernel

/-! ### 3. Alternation Grid Products, Extrema, Degree `N`, and Constants `M̃, m̃, M̄` -/

section GridConstants

/-- Trigonometric grid polynomial `Π(x) = ∏_{i=1}^{2s} sin((x - y_i) / 2)` (order `≤ s`). -/
def prodSinHalf (s : ℕ) (y : ℤ → ℝ) (x : ℝ) : ℝ :=
  ∏ i ∈ Finset.Icc (1 : ℤ) (2 * (s : ℤ)), Real.sin ((x - y i) / 2)

/-- Definitional formula for `prodSinHalf`. -/
theorem prodSinHalf_def (s : ℕ) (y : ℤ → ℝ) (x : ℝ) :
    prodSinHalf s y x =
      ∏ i ∈ Finset.Icc (1 : ℤ) (2 * (s : ℤ)), Real.sin ((x - y i) / 2) :=
  rfl

/-- Punctured product `Π_*(x) = ∏_{i=1, i ≠ i₀}^{2s} sin((x - y_i) / 2)`. -/
def prodSinHalfPunctured (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) (x : ℝ) : ℝ :=
  ∏ i ∈ (Finset.Icc (1 : ℤ) (2 * (s : ℤ))).erase i₀, Real.sin ((x - y i) / 2)

/-- `Π(x)` is a trigonometric polynomial of degree `≤ s`. -/
theorem isTrigPoly_prodSinHalf (s : ℕ) (y : ℤ → ℝ) :
    IsTrigPoly s (prodSinHalf s y) :=
  isTrigPoly_prod_sin_half s y

/-- `Π(x)` is `2π`-periodic. -/
theorem prodSinHalf_periodic (s : ℕ) (y : ℤ → ℝ) :
    Function.Periodic (prodSinHalf s y) (2 * Real.pi) :=
  (isTrigPoly_prodSinHalf s y).periodic

/-- `Π(x)` is `C^∞`. -/
theorem prodSinHalf_contDiff (s : ℕ) (y : ℤ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (prodSinHalf s y) := by
  rw [contDiff_infty]
  exact fun m ↦ (isTrigPoly_prodSinHalf s y).contDiff m

/-- `Π_*(x)` is `C^∞`. -/
theorem prodSinHalfPunctured_contDiff (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (prodSinHalfPunctured s i₀ y) := by
  classical
  have hprod : ∀ S : Finset ℤ,
      ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ ∏ i ∈ S, Real.sin ((x - y i) / 2)) := by
    intro S
    induction S using Finset.induction with
    | empty => simpa using contDiff_const
    | insert a S ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (Real.contDiff_sin.comp ((contDiff_id.sub contDiff_const).div_const 2)).mul ih
  exact hprod _

/-- Continuity of `Π_*(x)`. -/
@[fun_prop] theorem continuous_prodSinHalfPunctured (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) :
    Continuous (prodSinHalfPunctured s i₀ y) :=
  (prodSinHalfPunctured_contDiff s i₀ y).continuous

/-- `Π_*(x)` is `2π`-antiperiodic when `1 ≤ i₀ ≤ 2s` (`Π_*(x + 2π) = -Π_*(x)`), because it has
`2s - 1` (an odd number of) half-angle sine factors. -/
theorem prodSinHalfPunctured_antiperiodic {s : ℕ} (hs : 0 < s) {i₀ : ℤ}
    (hi1 : 1 ≤ i₀) (hi2 : i₀ ≤ 2 * (s : ℤ)) (y : ℤ → ℝ) (x : ℝ) :
    prodSinHalfPunctured s i₀ y (x + 2 * Real.pi) = -prodSinHalfPunctured s i₀ y x := by
  simp only [prodSinHalfPunctured]
  have hsin (i : ℤ) :
      Real.sin (((x + 2 * Real.pi) - y i) / 2) = -Real.sin ((x - y i) / 2) := by
    rw [show ((x + 2 * Real.pi) - y i) / 2 = (x - y i) / 2 + Real.pi by ring,
      Real.sin_add_pi]
  simp_rw [hsin, Finset.prod_neg]
  have hi_mem : i₀ ∈ Finset.Icc (1 : ℤ) (2 * (s : ℤ)) := Finset.mem_Icc.mpr ⟨hi1, hi2⟩
  have hcard : ((Finset.Icc (1 : ℤ) (2 * (s : ℤ))).erase i₀).card = 2 * s - 1 := by
    rw [Finset.card_erase_of_mem hi_mem, Int.card_Icc]
    have : ((2 * (s : ℤ) + 1 - 1 : ℤ).toNat) = 2 * s := by omega
    rw [this]
  rw [hcard]
  have hpow : (-1 : ℝ) ^ (2 * s - 1) = -1 := by
    rw [show 2 * s - 1 = 2 * (s - 1) + 1 by omega, pow_succ, pow_mul]
    norm_num
  rw [hpow, neg_one_mul]

/-- `|Π_*(x)|` is `2π`-periodic when `1 ≤ i₀ ≤ 2s`. -/
theorem abs_prodSinHalfPunctured_periodic {s : ℕ} (hs : 0 < s) {i₀ : ℤ}
    (hi1 : 1 ≤ i₀) (hi2 : i₀ ≤ 2 * (s : ℤ)) (y : ℤ → ℝ) :
    Function.Periodic (fun x ↦ |prodSinHalfPunctured s i₀ y x|) (2 * Real.pi) :=
  fun x ↦ by dsimp only; rw [prodSinHalfPunctured_antiperiodic hs hi1 hi2 y x, abs_neg]

/-- `|deriv Π_*(x)|` is `2π`-periodic when `1 ≤ i₀ ≤ 2s`. -/
theorem abs_deriv_prodSinHalfPunctured_periodic {s : ℕ} (hs : 0 < s) {i₀ : ℤ}
    (hi1 : 1 ≤ i₀) (hi2 : i₀ ≤ 2 * (s : ℤ)) (y : ℤ → ℝ) :
    Function.Periodic (fun x ↦ |deriv (prodSinHalfPunctured s i₀ y) x|) (2 * Real.pi) := by
  intro x
  dsimp only
  have hfn : (fun t ↦ prodSinHalfPunctured s i₀ y (t + 2 * Real.pi)) =
      fun t ↦ -prodSinHalfPunctured s i₀ y t :=
    funext (prodSinHalfPunctured_antiperiodic hs hi1 hi2 y)
  have hd : deriv (prodSinHalfPunctured s i₀ y) (x + 2 * Real.pi) =
      -deriv (prodSinHalfPunctured s i₀ y) x := by
    have hd1 : HasDerivAt (fun t ↦ prodSinHalfPunctured s i₀ y (t + 2 * Real.pi))
        (deriv (prodSinHalfPunctured s i₀ y) (x + 2 * Real.pi)) x := by
      simpa using ((prodSinHalfPunctured_contDiff s i₀ y).differentiable (by decide)
        (x + 2 * Real.pi)).hasDerivAt.comp_add_const x (2 * Real.pi)
    rw [hfn] at hd1
    have hd2 : HasDerivAt (fun t ↦ -prodSinHalfPunctured s i₀ y t)
        (-deriv (prodSinHalfPunctured s i₀ y) x) x :=
      ((prodSinHalfPunctured_contDiff s i₀ y).differentiable (by decide) x).hasDerivAt.neg
    exact hd1.unique hd2
  rw [hd, abs_neg]

/-- Factorization `Π(x) = Π_*(x) * sin(x / 2)` for a normalized grid centered at `y i₀ = 0`. -/
theorem prodSinHalf_eq_punctured_mul_sin_half {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) (x : ℝ) :
    prodSinHalf s y x = prodSinHalfPunctured s i₀ y x * Real.sin (x / 2) := by
  rcases hy with ⟨_, hi1, hi2, _, hy0, _⟩
  have hi_mem : i₀ ∈ Finset.Icc (1 : ℤ) (2 * (s : ℤ)) := Finset.mem_Icc.mpr ⟨hi1, hi2⟩
  rw [prodSinHalf, ← Finset.mul_prod_erase (Finset.Icc (1 : ℤ) (2 * (s : ℤ)))
    (fun i ↦ Real.sin ((x - y i) / 2)) hi_mem, hy0, sub_zero, mul_comm]
  rfl

/-- Half-distance `d = (1 / 2) * min(y_{i₀ - 1}, -y_{i₀ + 1})` from `y_{i₀} = 0` to the nearest
other node of `Y`. -/
def gridHalfNearestDist (i₀ : ℤ) (y : ℤ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * min (y (i₀ - 1)) (-y (i₀ + 1))

/-- Definitional formula for `gridHalfNearestDist`. -/
theorem gridHalfNearestDist_def (i₀ : ℤ) (y : ℤ → ℝ) :
    gridHalfNearestDist i₀ y = (1 / 2 : ℝ) * min (y (i₀ - 1)) (-y (i₀ + 1)) :=
  rfl

/-- Positivity `0 < d` for any normalized grid. -/
theorem gridHalfNearestDist_pos {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) : 0 < gridHalfNearestDist i₀ y := by
  have hanti : StrictAnti y := hy.strictAnti
  have hy0 : y i₀ = 0 := hy.2.2.2.2.1
  have h1 : 0 < y (i₀ - 1) := by rw [← hy0]; exact hanti (by omega)
  have h2 : 0 < -y (i₀ + 1) := by rw [← hy0]; linarith [hanti (by omega : i₀ < i₀ + 1)]
  exact mul_pos (by norm_num) (lt_min h1 h2)

/-- Upper bound `d ≤ π / 2` for any normalized grid. -/
theorem gridHalfNearestDist_le_pi_div_two {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) : gridHalfNearestDist i₀ y ≤ Real.pi / 2 := by
  have hanti : StrictAnti y := hy.strictAnti
  rcases hy with ⟨hs, _, _, _, _, _, _, _, _, hper⟩
  have hle_per : y (i₀ + 2 * (s : ℤ) - 1) ≤ y (i₀ + 1) := by
    by_cases hs1 : s = 1
    · subst hs1
      have heq : i₀ + 2 * ((1 : ℕ) : ℤ) - 1 = i₀ + 1 := by ring
      rw [heq]
    · exact (hanti (by omega : i₀ + 1 < i₀ + 2 * (s : ℤ) - 1)).le
  have hper_shift : y (i₀ - 1) = y ((i₀ - 1) + 2 * (s : ℤ)) + 2 * Real.pi := hper (i₀ - 1)
  have hsum : y (i₀ - 1) - y (i₀ + 1) ≤ 2 * Real.pi := by
    rw [show (i₀ - 1) + 2 * (s : ℤ) = i₀ + 2 * (s : ℤ) - 1 by ring] at hper_shift
    linarith
  have hmin : 2 * min (y (i₀ - 1)) (-y (i₀ + 1)) ≤ 2 * Real.pi := by
    linarith [min_le_left (y (i₀ - 1)) (-y (i₀ + 1)),
      min_le_right (y (i₀ - 1)) (-y (i₀ + 1))]
  dsimp only [gridHalfNearestDist]
  linarith

/-- Inequality (2): `Π_*(x) > 0` for all `x ∈ (-2d, 2d)`. -/
theorem prodSinHalfPunctured_pos_of_mem_Ioo {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {x : ℝ}
    (hx : x ∈ Set.Ioo (-2 * gridHalfNearestDist i₀ y) (2 * gridHalfNearestDist i₀ y)) :
    0 < prodSinHalfPunctured s i₀ y x := by
  have hanti : StrictAnti y := hy.strictAnti
  rcases hy with ⟨hs, hi1, hi2, hi0_odd, hy0, hy2s, hy1, hspan, hdec, hper⟩
  set d : ℝ := gridHalfNearestDist i₀ y
  have hd_left : 2 * d ≤ y (i₀ - 1) := by
    dsimp only [d, gridHalfNearestDist]
    linarith [min_le_left (y (i₀ - 1)) (-y (i₀ + 1))]
  have hd_right : 2 * d ≤ -y (i₀ + 1) := by
    dsimp only [d, gridHalfNearestDist]
    linarith [min_le_right (y (i₀ - 1)) (-y (i₀ + 1))]
  have hi2_lt : i₀ < 2 * (s : ℤ) := by
    rcases eq_or_lt_of_le hi2 with h | h
    · exfalso; rw [h] at hi0_odd
      obtain ⟨k, hk⟩ := hi0_odd
      omega
    · exact h
  set S_lt := (Finset.Icc (1 : ℤ) (2 * (s : ℤ))).filter (· < i₀)
  set S_gt := (Finset.Icc (1 : ℤ) (2 * (s : ℤ))).filter (i₀ < ·)
  have hpart : (Finset.Icc (1 : ℤ) (2 * (s : ℤ))).erase i₀ = S_lt ∪ S_gt := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_filter,
      S_lt, S_gt]
    omega
  have hdisj : Disjoint S_lt S_gt := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, S_lt, S_gt] at h1 h2
    omega
  rw [prodSinHalfPunctured, hpart, Finset.prod_union hdisj]
  have hS_lt_eq : S_lt = Finset.Icc (1 : ℤ) (i₀ - 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, S_lt]
    omega
  have hprod_lt_pos : 0 < ∏ i ∈ S_lt, Real.sin ((x - y i) / 2) := by
    rw [hS_lt_eq]
    have hneg : ∀ i ∈ Finset.Icc (1 : ℤ) (i₀ - 1), Real.sin ((x - y i) / 2) < 0 := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hy_ge : y (i₀ - 1) ≤ y i := by
        rcases eq_or_lt_of_le hi.2 with rfl | hlt
        · exact le_rfl
        · exact (hanti hlt).le
      have hy_le : y i ≤ y 1 := by
        rcases eq_or_lt_of_le hi.1 with rfl | hlt
        · exact le_rfl
        · exact (hanti hlt).le
      have hy_i1 : y (2 * (s : ℤ)) ≤ y (i₀ + 1) := by
        rcases eq_or_lt_of_le (by omega : i₀ + 1 ≤ 2 * (s : ℤ)) with heq | hlt
        · rw [heq]
        · exact (hanti hlt).le
      have harg_lt : (x - y i) / 2 < 0 := by linarith [hx.2, hd_left, hy_ge]
      have harg_gt : -Real.pi < (x - y i) / 2 := by
        linarith [hx.1, hd_right, hy_le, hy_i1, hspan]
      exact Real.sin_neg_of_neg_of_neg_pi_lt harg_lt harg_gt
    have hneg_prod :
        (∏ i ∈ Finset.Icc (1 : ℤ) (i₀ - 1), Real.sin ((x - y i) / 2)) =
        (-1 : ℝ) ^ (Finset.Icc (1 : ℤ) (i₀ - 1)).card *
          ∏ i ∈ Finset.Icc (1 : ℤ) (i₀ - 1), (-Real.sin ((x - y i) / 2)) := by
      rw [← Finset.prod_neg]
      simp
    rw [hneg_prod]
    obtain ⟨m₀, hm₀⟩ := hi0_odd
    have hcard : (Finset.Icc (1 : ℤ) (i₀ - 1)).card = 2 * m₀.toNat := by
      rw [Int.card_Icc]
      omega
    rw [hcard, pow_mul, neg_one_sq, one_pow, one_mul]
    exact Finset.prod_pos fun i hi ↦ neg_pos.mpr (hneg i hi)
  have hprod_gt_pos : 0 < ∏ i ∈ S_gt, Real.sin ((x - y i) / 2) := by
    refine Finset.prod_pos fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_Icc, S_gt] at hi
    have hy_le : y i ≤ y (i₀ + 1) := by
      rcases eq_or_lt_of_le (by omega : i₀ + 1 ≤ i) with rfl | hlt
      · exact le_rfl
      · exact (hanti hlt).le
    have hy_ge : y (2 * (s : ℤ)) ≤ y i := by
      rcases eq_or_lt_of_le hi.1.2 with rfl | hlt
      · exact le_rfl
      · exact (hanti hlt).le
    have hy_im1 : y (i₀ - 1) ≤ y 0 := by
      rcases eq_or_lt_of_le (by omega : 0 ≤ i₀ - 1) with heq | hlt
      · rw [← heq]
      · exact (hanti hlt).le
    have hy0_eq : y 0 = y (2 * (s : ℤ)) + 2 * Real.pi := by
      simpa using hper 0
    have harg_pos : 0 < (x - y i) / 2 := by linarith [hx.1, hd_right, hy_le]
    have harg_lt : (x - y i) / 2 < Real.pi := by
      linarith [hx.2, hd_left, hy_ge, hy_im1, hy0_eq]
    exact Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt
  exact mul_pos hprod_lt_pos hprod_gt_pos

/-- Inequality (1): `Π_*(0) > 0` for any normalized grid. -/
theorem prodSinHalfPunctured_zero_pos {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) : 0 < prodSinHalfPunctured s i₀ y 0 := by
  have hd := gridHalfNearestDist_pos hy
  exact prodSinHalfPunctured_pos_of_mem_Ioo hy ⟨by linarith, by linarith⟩

/-- Minimum `m = min_{x ∈ [-d, d]} Π_*(x)` on `[-d, d]`. -/
def gridPuncturedMin (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) : ℝ :=
  sInf (prodSinHalfPunctured s i₀ y ''
    Set.Icc (-gridHalfNearestDist i₀ y) (gridHalfNearestDist i₀ y))

/-- Maximum `M = sup_{x ∈ ℝ} |Π_*(x)|`. -/
def gridPuncturedMax (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) : ℝ :=
  supNormPeriodic (prodSinHalfPunctured s i₀ y)

/-- Derivative maximum `M₁ = sup_{x ∈ ℝ} |Π_*'(x)|`. -/
def gridPuncturedDerivMax (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) : ℝ :=
  supNormPeriodic (deriv (prodSinHalfPunctured s i₀ y))

/-- Positivity `0 < m` for any normalized grid. -/
theorem gridPuncturedMin_pos {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) : 0 < gridPuncturedMin s i₀ y := by
  set d : ℝ := gridHalfNearestDist i₀ y
  have hd_pos : 0 < d := gridHalfNearestDist_pos hy
  have hne : (Set.Icc (-d) d).Nonempty := ⟨0, by linarith, by linarith⟩
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne
    (continuous_prodSinHalfPunctured s i₀ y).continuousOn
  have him_ne : (prodSinHalfPunctured s i₀ y '' Set.Icc (-d) d).Nonempty := ⟨_, ⟨x₀, hx₀, rfl⟩⟩
  have heq : gridPuncturedMin s i₀ y = prodSinHalfPunctured s i₀ y x₀ := by
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨prodSinHalfPunctured s i₀ y x₀, by rintro _ ⟨x, hx, rfl⟩; exact hmin hx⟩
        ⟨x₀, hx₀, rfl⟩
    · exact le_csInf him_ne (by rintro _ ⟨x, hx, rfl⟩; exact hmin hx)
  rw [heq]
  exact prodSinHalfPunctured_pos_of_mem_Ioo hy ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩

/-- Lower bound `m ≤ Π_*(x)` for all `x ∈ [-d, d]`. -/
theorem gridPuncturedMin_le {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (_hy : IsNormalizedGrid s i₀ y) {x : ℝ}
    (hx : x ∈ Set.Icc (-gridHalfNearestDist i₀ y) (gridHalfNearestDist i₀ y)) :
    gridPuncturedMin s i₀ y ≤ prodSinHalfPunctured s i₀ y x := by
  have hbdd : BddBelow (prodSinHalfPunctured s i₀ y ''
      Set.Icc (-gridHalfNearestDist i₀ y) (gridHalfNearestDist i₀ y)) := by
    obtain ⟨_, _, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨x, hx⟩
      (continuous_prodSinHalfPunctured s i₀ y).continuousOn
    exact ⟨_, by rintro _ ⟨t, ht, rfl⟩; exact hmin ht⟩
  exact csInf_le hbdd ⟨x, hx, rfl⟩

/-- Pointwise bound `|Π_*(x)| ≤ M` for all `x ∈ ℝ`. -/
theorem abs_prodSinHalfPunctured_le {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) (x : ℝ) :
    |prodSinHalfPunctured s i₀ y x| ≤ gridPuncturedMax s i₀ y := by
  have hper := abs_prodSinHalfPunctured_periodic hy.1 hy.2.1 hy.2.2.1 y
  have hcont : Continuous (fun t ↦ |prodSinHalfPunctured s i₀ y t|) :=
    (continuous_prodSinHalfPunctured s i₀ y).abs
  have hbdd : BddAbove (Set.range fun t ↦ |prodSinHalfPunctured s i₀ y t|) := by
    simpa only [abs_abs] using bddAbove_abs_range_of_periodic hper hcont
  exact le_csSup hbdd ⟨x, rfl⟩

/-- Pointwise bound `|Π_*'(x)| ≤ M₁` for all `x ∈ ℝ`. -/
theorem abs_deriv_prodSinHalfPunctured_le {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) (x : ℝ) :
    |deriv (prodSinHalfPunctured s i₀ y) x| ≤ gridPuncturedDerivMax s i₀ y := by
  have hper := abs_deriv_prodSinHalfPunctured_periodic hy.1 hy.2.1 hy.2.2.1 y
  have hcont : Continuous (fun t ↦ |deriv (prodSinHalfPunctured s i₀ y) t|) :=
    ((prodSinHalfPunctured_contDiff s i₀ y).continuous_deriv (by decide)).abs
  have hbdd : BddAbove (Set.range fun t ↦ |deriv (prodSinHalfPunctured s i₀ y) t|) := by
    simpa only [abs_abs] using bddAbove_abs_range_of_periodic hper hcont
  exact le_csSup hbdd ⟨x, rfl⟩

/-- Inequality `0 < m ≤ M` for any normalized grid. -/
theorem gridPuncturedMin_le_max {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) :
    gridPuncturedMin s i₀ y ≤ gridPuncturedMax s i₀ y := by
  have hd_pos := gridHalfNearestDist_pos hy
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-gridHalfNearestDist i₀ y) (gridHalfNearestDist i₀ y) :=
    ⟨by linarith, by linarith⟩
  exact (gridPuncturedMin_le hy h0_mem).trans
    ((le_abs_self _).trans (abs_prodSinHalfPunctured_le hy 0))

/-- Nonnegativity `0 ≤ M₁`. -/
theorem gridPuncturedDerivMax_nonneg (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) :
    0 ≤ gridPuncturedDerivMax s i₀ y :=
  supNormPeriodic_nonneg _

/-- Existence of a positive integer `N ≥ 1` satisfying inequality (3). -/
theorem exists_gridJacksonDegree {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) :
    ∃ N : ℕ, 1 ≤ N ∧
      (5 / (N : ℝ)) * (gridPuncturedMax s i₀ y + gridPuncturedDerivMax s i₀ y) ≤
        gridPuncturedMin s i₀ y * Real.sin (gridHalfNearestDist i₀ y / 8) ^ 3 := by
  have hd_pos := gridHalfNearestDist_pos hy
  have hd_le := gridHalfNearestDist_le_pi_div_two hy
  have hsin_pos : 0 < Real.sin (gridHalfNearestDist i₀ y / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  set rhs : ℝ := gridPuncturedMin s i₀ y * Real.sin (gridHalfNearestDist i₀ y / 8) ^ 3
  have hrhs_pos : 0 < rhs := mul_pos (gridPuncturedMin_pos hy) (pow_pos hsin_pos 3)
  set num : ℝ := 5 * (gridPuncturedMax s i₀ y + gridPuncturedDerivMax s i₀ y)
  have hnum_nonneg : 0 ≤ num :=
    mul_nonneg (by norm_num) (add_nonneg (supNormPeriodic_nonneg _) (supNormPeriodic_nonneg _))
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (num / rhs)
  refine ⟨max N₀ 1, le_max_right _ _, ?_⟩
  have hN_pos : (0 : ℝ) < (max N₀ 1 : ℕ) := by positivity
  have hN_ge : num / rhs ≤ ((max N₀ 1 : ℕ) : ℝ) :=
    hN₀.trans (by exact_mod_cast le_max_left N₀ 1)
  rw [div_le_iff₀ hrhs_pos] at hN_ge
  rw [show (5 / ((max N₀ 1 : ℕ) : ℝ)) * (gridPuncturedMax s i₀ y + gridPuncturedDerivMax s i₀ y) =
      num / ((max N₀ 1 : ℕ) : ℝ) by dsimp only [num]; ring,
    div_le_iff₀ hN_pos]
  linarith

/-- The Jackson kernel degree `N ≥ 1` chosen as the smallest positive integer satisfying eq. (3):
`m * sin^3(d / 8) ≥ (5 / N) * (M + M₁)`. -/
def gridJacksonDegree (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) : ℕ := by
  classical
  exact if h : IsNormalizedGrid s i₀ y then Nat.find (exists_gridJacksonDegree h) else 1

/-- `1 ≤ N` for any normalized grid. -/
theorem one_le_gridJacksonDegree {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) : 1 ≤ gridJacksonDegree s i₀ y := by
  classical
  simp only [gridJacksonDegree, hy, ↓reduceDIte]
  exact (Nat.find_spec (exists_gridJacksonDegree hy)).1

/-- Eq. (3): `m * sin^3(d / 8) ≥ (5 / N) * (M + M₁)`. -/
theorem gridJacksonDegree_spec {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) :
    (5 / (gridJacksonDegree s i₀ y : ℝ)) *
        (gridPuncturedMax s i₀ y + gridPuncturedDerivMax s i₀ y) ≤
      gridPuncturedMin s i₀ y * Real.sin (gridHalfNearestDist i₀ y / 8) ^ 3 := by
  classical
  simp only [gridJacksonDegree, hy, ↓reduceDIte]
  exact (Nat.find_spec (exists_gridJacksonDegree hy)).2

/-- Eq. (4): `m * sin(d / 8) ≥ (5 / N) * (M + M₁)`. -/
theorem gridPuncturedMin_mul_sin_ge {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) :
    (5 / (gridJacksonDegree s i₀ y : ℝ)) *
        (gridPuncturedMax s i₀ y + gridPuncturedDerivMax s i₀ y) ≤
      gridPuncturedMin s i₀ y * Real.sin (gridHalfNearestDist i₀ y / 8) := by
  have hd_pos := gridHalfNearestDist_pos hy
  have hd_le := gridHalfNearestDist_le_pi_div_two hy
  have hsin_nonneg : 0 ≤ Real.sin (gridHalfNearestDist i₀ y / 8) :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).le
  have hsin_le : Real.sin (gridHalfNearestDist i₀ y / 8) ≤ 1 := Real.sin_le_one _
  have hpow : Real.sin (gridHalfNearestDist i₀ y / 8) ^ 3 ≤
      Real.sin (gridHalfNearestDist i₀ y / 8) := by
    calc Real.sin (gridHalfNearestDist i₀ y / 8) ^ 3
        = Real.sin (gridHalfNearestDist i₀ y / 8) *
            Real.sin (gridHalfNearestDist i₀ y / 8) ^ 2 := by ring
      _ ≤ Real.sin (gridHalfNearestDist i₀ y / 8) * 1 :=
          mul_le_mul_of_nonneg_left (by nlinarith) hsin_nonneg
      _ = Real.sin (gridHalfNearestDist i₀ y / 8) := mul_one _
  exact (gridJacksonDegree_spec hy).trans
    (mul_le_mul_of_nonneg_left hpow (gridPuncturedMin_pos hy).le)

/-- Eq. (5): `d > 40 / N` (and in particular `26 ≤ N`). -/
theorem gridHalfNearestDist_gt_forty_div {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) :
    40 / (gridJacksonDegree s i₀ y : ℝ) < gridHalfNearestDist i₀ y := by
  set d : ℝ := gridHalfNearestDist i₀ y
  set m : ℝ := gridPuncturedMin s i₀ y
  set M : ℝ := gridPuncturedMax s i₀ y
  set M₁ : ℝ := gridPuncturedDerivMax s i₀ y
  set N : ℕ := gridJacksonDegree s i₀ y
  have hd_pos : 0 < d := gridHalfNearestDist_pos hy
  have hm_pos : 0 < m := gridPuncturedMin_pos hy
  have hm_le : m ≤ M + M₁ := by
    linarith [gridPuncturedMin_le_max hy, gridPuncturedDerivMax_nonneg s i₀ y]
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast one_le_gridJacksonDegree hy
  have hsin_lt : Real.sin (d / 8) < d / 8 := Real.sin_lt (by positivity)
  have h4 : (5 / (N : ℝ)) * (M + M₁) ≤ m * Real.sin (d / 8) :=
    gridPuncturedMin_mul_sin_ge hy
  have h5Div : 5 / (N : ℝ) ≤ Real.sin (d / 8) := by
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 5) hN_pos]
  have h5lt : 5 / (N : ℝ) < d / 8 := lt_of_le_of_lt h5Div hsin_lt
  have h40 := mul_lt_mul_of_pos_left h5lt (by norm_num : (0 : ℝ) < 8)
  rwa [show 8 * (5 / (N : ℝ)) = 40 / (N : ℝ) by ring, show 8 * (d / 8) = d by ring] at h40

/-- Lower bound `26 ≤ N` for any normalized grid. -/
theorem twenty_six_le_gridJacksonDegree {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) : 26 ≤ gridJacksonDegree s i₀ y := by
  have hd_le := gridHalfNearestDist_le_pi_div_two hy
  have hd_gt := gridHalfNearestDist_gt_forty_div hy
  have hN_pos : (0 : ℝ) < gridJacksonDegree s i₀ y :=
    by exact_mod_cast one_le_gridJacksonDegree hy
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hlt : 40 / (gridJacksonDegree s i₀ y : ℝ) < 3.15 / 2 := by linarith
  rw [div_lt_iff₀ hN_pos] at hlt
  exact_mod_cast (by linarith : (25 : ℝ) < gridJacksonDegree s i₀ y)

/-- Integer node index `j^* = ⌊(N d - π) / (2π)⌋` so that
`π / N + j^* * (2π / N) ≤ d < π / N + (j^* + 1) * (2π / N)`. -/
def gridNodeMult (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) : ℕ :=
  Nat.floor
    (((gridJacksonDegree s i₀ y : ℝ) * gridHalfNearestDist i₀ y - Real.pi) / (2 * Real.pi))

/-- Shifted quadrature point `d^* = π / N + j^* * (2π / N)`. -/
def gridTargetDist (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) : ℝ :=
  Real.pi / (gridJacksonDegree s i₀ y : ℝ) +
    (gridNodeMult s i₀ y : ℝ) * (2 * Real.pi / (gridJacksonDegree s i₀ y : ℝ))

/-- Definitional formula for `gridTargetDist`. -/
theorem gridTargetDist_def (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) :
    gridTargetDist s i₀ y = Real.pi / (gridJacksonDegree s i₀ y : ℝ) +
      (gridNodeMult s i₀ y : ℝ) * (2 * Real.pi / (gridJacksonDegree s i₀ y : ℝ)) :=
  rfl

/-- Lower bound `π / N + j^* * (2π / N) ≤ d`. -/
theorem gridTargetDist_le {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) :
    gridTargetDist s i₀ y ≤ gridHalfNearestDist i₀ y := by
  have hN_pos : (0 : ℝ) < gridJacksonDegree s i₀ y :=
    by exact_mod_cast one_le_gridJacksonDegree hy
  have hd_gt := gridHalfNearestDist_gt_forty_div hy
  have hpi : Real.pi < 4 := by linarith [Real.pi_lt_d2]
  have harg_pos : 0 ≤
      ((gridJacksonDegree s i₀ y : ℝ) * gridHalfNearestDist i₀ y - Real.pi) / (2 * Real.pi) := by
    rw [div_lt_iff₀ hN_pos] at hd_gt
    exact div_nonneg (by linarith) two_pi_pos'.le
  have hfl := Nat.floor_le harg_pos
  rw [le_div_iff₀ two_pi_pos'] at hfl
  have hnum : Real.pi + (gridNodeMult s i₀ y : ℝ) * (2 * Real.pi) ≤
      (gridJacksonDegree s i₀ y : ℝ) * gridHalfNearestDist i₀ y := by
    dsimp only [gridNodeMult]; linarith
  have hdiv := div_le_div_of_nonneg_right hnum hN_pos.le
  rw [mul_div_cancel_left₀ _ hN_pos.ne'] at hdiv
  refine le_trans ?_ hdiv
  dsimp only [gridTargetDist]
  ring_nf
  exact le_rfl

/-- Upper bound `d < π / N + (j^* + 1) * (2π / N)`. -/
theorem gridHalfNearestDist_lt_targetDist_add {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) :
    gridHalfNearestDist i₀ y <
      Real.pi / (gridJacksonDegree s i₀ y : ℝ) +
        ((gridNodeMult s i₀ y : ℝ) + 1) * (2 * Real.pi / (gridJacksonDegree s i₀ y : ℝ)) := by
  have hN_pos : (0 : ℝ) < gridJacksonDegree s i₀ y :=
    by exact_mod_cast one_le_gridJacksonDegree hy
  have hlt := Nat.lt_floor_add_one
    (((gridJacksonDegree s i₀ y : ℝ) * gridHalfNearestDist i₀ y - Real.pi) / (2 * Real.pi))
  rw [div_lt_iff₀ two_pi_pos'] at hlt
  have hnum : (gridJacksonDegree s i₀ y : ℝ) * gridHalfNearestDist i₀ y <
      Real.pi + ((gridNodeMult s i₀ y : ℝ) + 1) * (2 * Real.pi) := by
    dsimp only [gridNodeMult]; linarith
  have hdiv := div_lt_div_of_pos_right hnum hN_pos
  rw [mul_div_cancel_left₀ _ hN_pos.ne'] at hdiv
  refine lt_of_lt_of_eq hdiv ?_
  ring

/-- Eq. (6): `(1 / 2) * d < d^* ≤ d`. -/
theorem half_gridHalfNearestDist_lt_targetDist {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) :
    (1 / 2 : ℝ) * gridHalfNearestDist i₀ y < gridTargetDist s i₀ y := by
  have hN_pos : (0 : ℝ) < gridJacksonDegree s i₀ y :=
    by exact_mod_cast one_le_gridJacksonDegree hy
  have hd_gt := gridHalfNearestDist_gt_forty_div hy
  have hlt := gridHalfNearestDist_lt_targetDist_add hy
  have hpi : 4 * Real.pi < 40 := by linarith [Real.pi_lt_d2]
  have hstep : 2 * Real.pi / (gridJacksonDegree s i₀ y : ℝ) <
      (1 / 2 : ℝ) * gridHalfNearestDist i₀ y := by
    rw [div_lt_iff₀ hN_pos] at hd_gt ⊢
    linarith
  dsimp only [gridTargetDist] at hlt ⊢
  linarith

/-- Positivity `0 < d^*` for any normalized grid. -/
theorem gridTargetDist_pos {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) : 0 < gridTargetDist s i₀ y :=
  lt_trans (mul_pos (by norm_num) (gridHalfNearestDist_pos hy))
    (half_gridHalfNearestDist_lt_targetDist hy)

/-- Kernel supremum `M̃ = (1 / π) * sup_{t ∈ ℝ} |J_N(t)|`. -/
def gridKernelMax (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) : ℝ :=
  (1 / Real.pi) * supNormPeriodic (jacksonKernel (gridJacksonDegree s i₀ y))

/-- Kernel local minimum `m̃ = (1 / π) * min_{t ∈ [-π/(2N), π/(2N)]} J_N(t - d^*)`. -/
def gridKernelMin (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) : ℝ :=
  sInf ((fun t : ℝ ↦ (1 / Real.pi) * jacksonKernel (gridJacksonDegree s i₀ y)
      (t - gridTargetDist s i₀ y)) ''
    Set.Icc (-(Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ))))
      (Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ))))

/-- Positivity `0 < m̃` for any normalized grid. -/
theorem gridKernelMin_pos {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) : 0 < gridKernelMin s i₀ y := by
  set N : ℕ := gridJacksonDegree s i₀ y
  set j : ℕ := gridNodeMult s i₀ y
  set d : ℝ := gridHalfNearestDist i₀ y
  set dStar : ℝ := gridTargetDist s i₀ y
  have hN1 : 1 ≤ N := one_le_gridJacksonDegree hy
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  set r : ℝ := Real.pi / (2 * (N : ℝ))
  have hr_pos : 0 < r := by positivity
  have hne : (Set.Icc (-r) r).Nonempty := ⟨0, by linarith, by linarith⟩
  set f : ℝ → ℝ := fun t ↦ (1 / Real.pi) * jacksonKernel N (t - dStar)
  have hf_cont : Continuous f :=
    continuous_const.mul ((continuous_jacksonKernel N).comp (continuous_id.sub continuous_const))
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hf_cont.continuousOn
  have heq : gridKernelMin s i₀ y = f t₀ := by
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨f t₀, by rintro _ ⟨t, ht, rfl⟩; exact hmin ht⟩ ⟨t₀, ht₀, rfl⟩
    · exact le_csInf ⟨f t₀, ⟨t₀, ht₀, rfl⟩⟩ (by rintro _ ⟨t, ht, rfl⟩; exact hmin ht)
  rw [heq]
  have hd_gt : 40 / (N : ℝ) < d := gridHalfNearestDist_gt_forty_div hy
  have hd_le : d ≤ Real.pi / 2 := gridHalfNearestDist_le_pi_div_two hy
  have hdStar_ge : (1 / 2 : ℝ) * d < dStar := half_gridHalfNearestDist_lt_targetDist hy
  have hdStar_le : dStar ≤ d := gridTargetDist_le hy
  have hr_lt_half_d : r < (1 / 2 : ℝ) * d := by
    dsimp only [r]
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hN_pos] at hd_gt
    linarith [Real.pi_lt_d2]
  have harg1_neg : (t₀ - dStar) / 2 < 0 := by linarith [ht₀.2]
  have harg1_gt : -Real.pi < (t₀ - dStar) / 2 := by
    linarith [ht₀.1]
  have hsin1_ne : Real.sin ((t₀ - dStar) / 2) ≠ 0 :=
    (Real.sin_neg_of_neg_of_neg_pi_lt harg1_neg harg1_gt).ne
  set θ : ℝ := Real.pi / 2 - (N : ℝ) * t₀ / 2
  have hθ_ge : Real.pi / 4 ≤ θ := by
    have h1 : (N : ℝ) * t₀ ≤ Real.pi / 2 := by
      have := mul_le_mul_of_nonneg_left ht₀.2 hN_pos.le
      have hrw : (N : ℝ) * r = Real.pi / 2 := by
        dsimp only [r]; field_simp [hN_pos.ne']
      linarith
    dsimp only [θ]; linarith
  have hθ_le : θ ≤ 3 * Real.pi / 4 := by
    have h1 : -(Real.pi / 2) ≤ (N : ℝ) * t₀ := by
      have := mul_le_mul_of_nonneg_left ht₀.1 hN_pos.le
      have hrw : (N : ℝ) * (-r) = -(Real.pi / 2) := by
        dsimp only [r]; field_simp [hN_pos.ne']
      linarith
    dsimp only [θ]; linarith
  have hθ_pos : 0 < θ := by linarith [Real.pi_pos]
  have hθ_lt_pi : θ < Real.pi := by linarith [Real.pi_pos]
  have harg2_eq : (N : ℝ) * (t₀ - dStar) / 2 = -(((j : ℝ) * Real.pi) + θ) := by
    have hN_ne : (gridJacksonDegree s i₀ y : ℝ) ≠ 0 := hN_pos.ne'
    dsimp only [dStar, gridTargetDist, θ, N, j]
    field_simp [hN_ne]
    ring
  have hsin2_eq : Real.sin ((N : ℝ) * (t₀ - dStar) / 2) = -((-1 : ℝ) ^ j * Real.sin θ) := by
    rw [harg2_eq, Real.sin_neg, add_comm, Real.sin_add_nat_mul_pi]
  have hsin2_ne : Real.sin ((N : ℝ) * (t₀ - dStar) / 2) ≠ 0 := by
    rw [hsin2_eq]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero j (by norm_num))
      (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi).ne')
  exact mul_pos (by positivity) (jacksonKernel_pos_of_sin_ne_zero hN1 hsin1_ne hsin2_ne)

/-- Lower bound `m̃ ≤ (1 / π) * J_N(t - d^*)` for `t ∈ [-π/(2N), π/(2N)]`. -/
theorem gridKernelMin_le_sub {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (_hy : IsNormalizedGrid s i₀ y) {t : ℝ}
    (ht : t ∈ Set.Icc (-(Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ))))
      (Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ)))) :
    gridKernelMin s i₀ y ≤
      (1 / Real.pi) * jacksonKernel (gridJacksonDegree s i₀ y) (t - gridTargetDist s i₀ y) := by
  set r : ℝ := Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ))
  have hbdd : BddBelow ((fun u : ℝ ↦ (1 / Real.pi) *
      jacksonKernel (gridJacksonDegree s i₀ y) (u - gridTargetDist s i₀ y)) '' Set.Icc (-r) r) :=
    ⟨0, by rintro _ ⟨u, -, rfl⟩; exact mul_nonneg (by positivity) (jacksonKernel_nonneg _ _)⟩
  exact csInf_le hbdd ⟨t, ht, rfl⟩

/-- Lower bound `m̃ ≤ (1 / π) * J_N(t + d^*)` for `t ∈ [-π/(2N), π/(2N)]`. -/
theorem gridKernelMin_le_add {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {t : ℝ}
    (ht : t ∈ Set.Icc (-(Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ))))
      (Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ)))) :
    gridKernelMin s i₀ y ≤
      (1 / Real.pi) * jacksonKernel (gridJacksonDegree s i₀ y) (t + gridTargetDist s i₀ y) := by
  have hneg_mem : -t ∈ Set.Icc (-(Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ))))
      (Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ))) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h1 := gridKernelMin_le_sub hy hneg_mem
  rw [show -t - gridTargetDist s i₀ y = -(t + gridTargetDist s i₀ y) by ring,
    jacksonKernel_even] at h1
  exact h1

/-- Pointwise upper bound `(1 / π) * J_N(t) ≤ M̃` for all `t ∈ ℝ`. -/
theorem one_div_pi_mul_jacksonKernel_le {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (t : ℝ) :
    (1 / Real.pi) * jacksonKernel (gridJacksonDegree s i₀ y) t ≤ gridKernelMax s i₀ y := by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (le_abs_self _).trans (abs_le_supNormPeriodic (jacksonKernel_periodic _)
    (continuous_jacksonKernel _) t)

/-- Inequality `0 < m̃ ≤ M̃` for any normalized grid. -/
theorem gridKernelMin_le_max {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) :
    gridKernelMin s i₀ y ≤ gridKernelMax s i₀ y := by
  have hN_pos : (0 : ℝ) < gridJacksonDegree s i₀ y :=
    by exact_mod_cast one_le_gridJacksonDegree hy
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-(Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ))))
      (Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ))) :=
    ⟨by linarith [show 0 < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ)) by positivity],
     by positivity⟩
  exact (gridKernelMin_le_sub hy h0_mem).trans (one_div_pi_mul_jacksonKernel_le _)

/-- Constant `M̄ = 2 + π^3 * √((M * M̃) / (m * m̃))`. -/
def gridMbar (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) : ℝ :=
  2 + Real.pi ^ 3 * Real.sqrt
    ((gridPuncturedMax s i₀ y * gridKernelMax s i₀ y) /
      (gridPuncturedMin s i₀ y * gridKernelMin s i₀ y))

/-- Definitional formula for `gridMbar`. -/
theorem gridMbar_def (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) :
    gridMbar s i₀ y = 2 + Real.pi ^ 3 * Real.sqrt
      ((gridPuncturedMax s i₀ y * gridKernelMax s i₀ y) /
        (gridPuncturedMin s i₀ y * gridKernelMin s i₀ y)) :=
  rfl

/-- Lower bound `2 + π^3 ≤ M̄` (and hence `M̄ > 2` and `M̄ > π`). -/
theorem two_add_pi_cube_le_gridMbar {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) :
    2 + Real.pi ^ 3 ≤ gridMbar s i₀ y := by
  have hm_pos := gridPuncturedMin_pos hy
  have hmT_pos := gridKernelMin_pos hy
  have hm_le := gridPuncturedMin_le_max hy
  have hmT_le := gridKernelMin_le_max hy
  have hden_pos : 0 < gridPuncturedMin s i₀ y * gridKernelMin s i₀ y :=
    mul_pos hm_pos hmT_pos
  have hone_le : 1 ≤ (gridPuncturedMax s i₀ y * gridKernelMax s i₀ y) /
      (gridPuncturedMin s i₀ y * gridKernelMin s i₀ y) := by
    rw [one_le_div hden_pos]
    exact mul_le_mul hm_le hmT_le hmT_pos.le (hm_pos.le.trans hm_le)
  have hsqrt_ge : 1 ≤ Real.sqrt ((gridPuncturedMax s i₀ y * gridKernelMax s i₀ y) /
      (gridPuncturedMin s i₀ y * gridKernelMin s i₀ y)) :=
    Real.one_le_sqrt.mpr hone_le
  dsimp only [gridMbar]
  nlinarith [pow_pos Real.pi_pos 3]

/-- Strict lower bound `2 < M̄`. -/
theorem two_lt_gridMbar {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) : 2 < gridMbar s i₀ y := by
  linarith [two_add_pi_cube_le_gridMbar hy, pow_pos Real.pi_pos 3]

/-- Strict lower bound `π < M̄` (relevant to the Definition 2 interval `[M̄, π]` misprint). -/
theorem pi_lt_gridMbar {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) : Real.pi < gridMbar s i₀ y := by
  have h1 : 3 < Real.pi := Real.pi_gt_three
  have h2 : Real.pi < 4 := by linarith [Real.pi_lt_d2]
  have h3 : 27 < Real.pi ^ 3 := by
    calc (27 : ℝ) = 3 ^ 3 := by norm_num
      _ < Real.pi ^ 3 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have h29 : (29 : ℝ) < gridMbar s i₀ y := by linarith [two_add_pi_cube_le_gridMbar hy]
  linarith

/-- Eq. (10): for `0 < b < π / (2 * N * M̄)`, we have `(d^* - 2b) / 2 > d / 8`. -/
theorem gridHalfNearestDist_div_eight_lt {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ}
    (hb : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y)) :
    gridHalfNearestDist i₀ y / 8 < (gridTargetDist s i₀ y - 2 * b) / 2 := by
  have hN_pos : (0 : ℝ) < gridJacksonDegree s i₀ y :=
    by exact_mod_cast one_le_gridJacksonDegree hy
  have hMbar_gt := two_lt_gridMbar hy
  have hd_gt := gridHalfNearestDist_gt_forty_div hy
  have hdStar_gt := half_gridHalfNearestDist_lt_targetDist hy
  have h2b_lt_pi : 2 * b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ)) := by
    rw [lt_div_iff₀ (by positivity)] at hb ⊢
    nlinarith [Real.pi_pos]
  have hpi_lt_d : Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ)) <
      gridHalfNearestDist i₀ y / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    rw [div_lt_iff₀ hN_pos] at hd_gt
    linarith [Real.pi_lt_d2]
  linarith

end GridConstants

end Papers.arxiv_1404_6338
