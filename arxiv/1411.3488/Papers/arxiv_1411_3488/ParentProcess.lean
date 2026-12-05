module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Long Shi, Zu-Guo Yu, Hai-Lan Huang, Zhi
   Mao, Ai-Guo Xiao, "The subordinated processes controlled by a family of subordinators and
   corresponding Fokker-Planck type equations", arXiv:1411.3488 (v1),
   https://arxiv.org/abs/1411.3488, DOI: https://doi.org/10.1088/1742-5468/2014/12/P12002.
   Original paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import PaperLib.Analysis.LaplaceTransform.SecondOrderTransfer
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import PaperLib.Probability.Diffusion.FokkerPlanckPotential
public import Mathlib.Basic.Real.Basic
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import PaperLib.Analysis.FractionalCalculus.PrabhakarOperator
import PaperLib.Analysis.LaplaceTransform.VolterraConvolution
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.Derivatives

/-!
# 1D Fokker–Planck Operator, Free-Field Parent Kernel, Subordination, and Laplace Bridges

Parent-process, subordination, MSD, and Laplace-transform infrastructure for Sections 1–4 of
Shi, Yu, Huang, Mao, and Xiao (`arXiv:1411.3488v1`).
-/

public section

namespace Papers.arxiv_1411_3488

open MeasureTheory Set Filter ProbabilityTheory LaplaceTransform
open scoped Topology

/-! ### 1. One-Dimensional Fokker–Planck Operator and Laplace Commutation -/
section FokkerPlanck1D

/-- 1D Fokker–Planck operator $(L_{\mathrm{FP}} u)(x) = -(F u)'(x) + u''(x)$ (Eq. (7)). -/
noncomputable def fokkerPlanck1D (F u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (fun y ↦ F y * u y) x + deriv (deriv u) x
/-- Function-level unfolding of `fokkerPlanck1D`. -/
lemma fokkerPlanck1D_def (F u : ℝ → ℝ) : fokkerPlanck1D F u =
    fun x ↦ -deriv (fun y ↦ F y * u y) x + deriv (deriv u) x := by rfl
/-- Pointwise evaluation of `fokkerPlanck1D`. -/
@[simp, grind =] lemma fokkerPlanck1D_apply (F u : ℝ → ℝ) (x : ℝ) :
    fokkerPlanck1D F u x = -deriv (fun y ↦ F y * u y) x + deriv (deriv u) x := by rfl
/-- `fokkerPlanck1D` vanishes on the zero density. -/
theorem fokkerPlanck1D_zero_fun (F : ℝ → ℝ) (x : ℝ) : fokkerPlanck1D F 0 x = 0 := by
  simp [show deriv (0 : ℝ → ℝ) = 0 from funext fun _ ↦ deriv_const _ 0]
/-- Scalar homogeneity of `fokkerPlanck1D`. -/
theorem fokkerPlanck1D_const_mul (F : ℝ → ℝ) (c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    fokkerPlanck1D F (fun y ↦ c * u y) x = c * fokkerPlanck1D F u x := by
  simp only [fokkerPlanck1D_apply, mul_left_comm _ c, show deriv (fun y ↦ c * u y) =
    fun y ↦ c * deriv u y from funext fun _ ↦ deriv_const_mul_field c, deriv_const_mul_field]
  ring
/-- Negation rule for `fokkerPlanck1D`. -/
theorem fokkerPlanck1D_neg (F u : ℝ → ℝ) (x : ℝ) :
    fokkerPlanck1D F (-u) x = -fokkerPlanck1D F u x := by
  simpa [neg_one_mul] using fokkerPlanck1D_const_mul F (-1) u x
/-- Additivity of `fokkerPlanck1D` under pointwise differentiability at `x`. -/
theorem fokkerPlanck1D_add (F u v : ℝ → ℝ) {x : ℝ}
    (hFu : DifferentiableAt ℝ (fun y ↦ F y * u y) x)
    (hFv : DifferentiableAt ℝ (fun y ↦ F y * v y) x) (hu : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y)
    (hv : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ v y) (hu' : DifferentiableAt ℝ (deriv u) x)
    (hv' : DifferentiableAt ℝ (deriv v) x) :
    fokkerPlanck1D F (fun y ↦ u y + v y) x = fokkerPlanck1D F u x + fokkerPlanck1D F v x := by
  have hd : deriv (fun y ↦ u y + v y) =ᶠ[𝓝 x] fun y ↦ deriv u y + deriv v y :=
    (hu.and hv).mono fun _ hy ↦ deriv_fun_add hy.1 hy.2
  simp only [fokkerPlanck1D_apply, mul_add, deriv_fun_add hFu hFv, hd.deriv_eq,
    deriv_fun_add hu' hv']; ring
/-- In a free force field (`F = 0`), `fokkerPlanck1D 0 u x = deriv (deriv u) x`. -/
theorem fokkerPlanck1D_zero_force (u : ℝ → ℝ) (x : ℝ) :
    fokkerPlanck1D 0 u x = deriv (deriv u) x := by simp
/-- Bridge from `fokkerPlanck1D` to `ProbabilityTheory.fokkerPlanckOperator` on `Fin 1 → ℝ`. -/
theorem fokkerPlanck1D_eq_fokkerPlanckOperator (F u : ℝ → ℝ) (x : ℝ) :
    fokkerPlanck1D F u x = ProbabilityTheory.fokkerPlanckOperator (fun p _ ↦ F (p 0))
      (fun _ ↦ Matrix.diagonal (fun _ ↦ (2 : ℝ))) (fun p ↦ u (p 0)) (fun _ : Fin 1 ↦ x) := by
  rw [fokkerPlanckOperator_diagonal, fokkerPlanck1D_apply]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    coordPartial_eq_deriv_update, Function.update_self, deriv_const_mul_field]; ring

/-- Complex-valued 1D Fokker–Planck operator for $u : \mathbb{R} \to \mathbb{C}$. -/
noncomputable def complexFokkerPlanck1D (F : ℝ → ℝ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  -deriv (fun y ↦ (F y : ℂ) * u y) x + deriv (deriv u) x
/-- Function-level unfolding of `complexFokkerPlanck1D`. -/
lemma complexFokkerPlanck1D_def (F : ℝ → ℝ) (u : ℝ → ℂ) : complexFokkerPlanck1D F u =
    fun x ↦ -deriv (fun y ↦ (F y : ℂ) * u y) x + deriv (deriv u) x := by rfl
/-- Pointwise evaluation of `complexFokkerPlanck1D`. -/
@[simp, grind =] lemma complexFokkerPlanck1D_apply (F : ℝ → ℝ) (u : ℝ → ℂ) (x : ℝ) :
    complexFokkerPlanck1D F u x =
      -deriv (fun y ↦ (F y : ℂ) * u y) x + deriv (deriv u) x := by rfl
private lemma deriv_ofReal_comp (g : ℝ → ℝ) (x : ℝ) :
    deriv (fun y ↦ (g y : ℂ)) x = ((deriv g x : ℝ) : ℂ) := by
  by_cases hg : DifferentiableAt ℝ g x
  · exact hg.hasDerivAt.ofReal_comp.deriv
  · simp [deriv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt
      (fun hc ↦ hg (Complex.reCLM.differentiableAt.comp x hc) :
        ¬DifferentiableAt ℝ (fun y ↦ (g y : ℂ)) x)]
/-- On real profiles coerced to `ℂ`, `complexFokkerPlanck1D` agrees with `fokkerPlanck1D`. -/
theorem complexFokkerPlanck1D_ofReal (F u : ℝ → ℝ) (x : ℝ) :
    complexFokkerPlanck1D F (fun y ↦ (u y : ℂ)) x = (fokkerPlanck1D F u x : ℂ) := by
  simp only [complexFokkerPlanck1D_apply, fokkerPlanck1D_apply, ← Complex.ofReal_mul,
    show deriv (fun y ↦ (u y : ℂ)) = fun y ↦ ((deriv u y : ℝ) : ℂ) from
      funext fun y ↦ deriv_ofReal_comp u y, deriv_ofReal_comp]; push_cast; ring

private lemma hasDerivAt_complexLaplace_param {g : ℝ → ℝ → ℂ} {s : ℂ} {x : ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hx : x ∈ U) {b : ℝ → ℝ}
    (hg_m : ∀ y ∈ U, AEStronglyMeasurable (g y) (volume.restrict (Ioi 0)))
    (hg_i : IntegrableOn (fun τ : ℝ ↦ Complex.exp (-s * (↑τ : ℂ)) * g x τ) (Ioi 0))
    (hg'_m : AEStronglyMeasurable (fun τ ↦ deriv (fun z ↦ g z τ) x) (volume.restrict (Ioi 0)))
    (hg_d : ∀ τ ∈ Ioi (0 : ℝ), ∀ y ∈ U, DifferentiableAt ℝ (fun z ↦ g z τ) y)
    (hb_i : IntegrableOn (fun τ ↦ Real.exp (-s.re * τ) * b τ) (Ioi 0))
    (hb_le : ∀ τ ∈ Ioi (0 : ℝ), ∀ y ∈ U, ‖deriv (fun z ↦ g z τ) y‖ ≤ b τ) :
    IntegrableOn (fun τ : ℝ ↦ Complex.exp (-s * (↑τ : ℂ)) * deriv (fun z ↦ g z τ) x) (Ioi 0) ∧
      HasDerivAt (fun y ↦ complexLaplace (g y) s)
        (complexLaplace (fun τ : ℝ ↦ deriv (fun z ↦ g z τ) x) s) x := by
  have hexp : Continuous (fun τ : ℝ ↦ Complex.exp (-s * (↑τ : ℂ))) := by fun_prop
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y τ ↦ Complex.exp (-s * (↑τ : ℂ)) * g y τ)
    (F' := fun y τ ↦ Complex.exp (-s * (↑τ : ℂ)) * deriv (fun z ↦ g z τ) y)
    (bound := fun τ ↦ Real.exp (-s.re * τ) * b τ) (hs := hU.mem_nhds hx)
    (Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ hexp.aestronglyMeasurable.mul
      (hg_m y hy)) hg_i (hexp.aestronglyMeasurable.mul hg'_m)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ y hy ↦ by
      rw [norm_mul, Complex.norm_exp, show (-s * (↑τ : ℂ)).re = -s.re * τ by simp]
      exact mul_le_mul_of_nonneg_left (hb_le τ hτ y hy) (Real.exp_pos _).le)
    hb_i (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ y hy ↦
      (hg_d τ hτ y hy).hasDerivAt.const_mul _)
  exact ⟨h.1, by simpa only [complexLaplace_def] using h.2⟩

/-- Commutation of `complexFokkerPlanck1D` with `complexLaplace` under dominated spatial
differentiation up to order $2$. -/
theorem complexLaplace_fokkerPlanck1D {F : ℝ → ℝ} {f : ℝ → ℝ → ℂ} {s : ℂ} {x : ℝ}
    {s₀ : Set ℝ} {b₁ b₂ : ℝ → ℝ} (hs₀ : s₀ ∈ 𝓝 x) (hF : DifferentiableAt ℝ F x)
    (hf_m : ∀ y ∈ s₀, AEStronglyMeasurable (f y) (volume.restrict (Ioi 0)))
    (hf_i : IntegrableOn (fun τ : ℝ ↦ Complex.exp (-s * (↑τ : ℂ)) * f x τ) (Ioi 0))
    (hf₁_m : ∀ y ∈ s₀, AEStronglyMeasurable (fun τ ↦ deriv (fun z ↦ f z τ) y)
      (volume.restrict (Ioi 0))) (hf₂_m : AEStronglyMeasurable
      (fun τ ↦ deriv (deriv (fun z ↦ f z τ)) x) (volume.restrict (Ioi 0)))
    (hf₁_d : ∀ τ ∈ Ioi (0 : ℝ), ∀ y ∈ s₀, DifferentiableAt ℝ (fun z ↦ f z τ) y)
    (hf₂_d : ∀ τ ∈ Ioi (0 : ℝ), ∀ y ∈ s₀, DifferentiableAt ℝ (fun z ↦ deriv (fun w ↦ f w τ) z) y)
    (hb₁_i : IntegrableOn (fun τ ↦ Real.exp (-s.re * τ) * b₁ τ) (Ioi 0))
    (hb₁_le : ∀ τ ∈ Ioi (0 : ℝ), ∀ y ∈ s₀, ‖deriv (fun z ↦ f z τ) y‖ ≤ b₁ τ)
    (hb₂_i : IntegrableOn (fun τ ↦ Real.exp (-s.re * τ) * b₂ τ) (Ioi 0))
    (hb₂_le : ∀ τ ∈ Ioi (0 : ℝ), ∀ y ∈ s₀, ‖deriv (deriv (fun z ↦ f z τ)) y‖ ≤ b₂ τ) :
    complexFokkerPlanck1D F (fun y ↦ complexLaplace (f y) s) x =
      complexLaplace (fun τ : ℝ ↦ complexFokkerPlanck1D F (fun y ↦ f y τ) x) s := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs₀
  have hexp : Continuous (fun τ : ℝ ↦ Complex.exp (-s * (↑τ : ℂ))) := by fun_prop
  have hnorm (τ : ℝ) : ‖Complex.exp (-s * (↑τ : ℂ))‖ = Real.exp (-s.re * τ) := by
    rw [Complex.norm_exp]; simp
  have hx_B : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  have hf_int_B : ∀ y ∈ Metric.ball x r, IntegrableOn (fun τ : ℝ ↦
      Complex.exp (-s * (↑τ : ℂ)) * f y τ) (Ioi 0) := fun y hy ↦ by
    refine (hf_i.norm.add (hb₁_i.const_mul r)).mono' (hexp.aestronglyMeasurable.mul
      (hf_m y (hball hy))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hmvt := ((convex_ball x r).norm_image_sub_le_of_norm_deriv_le (fun z hz ↦
      hf₁_d τ hτ z (hball hz)) (fun z hz ↦ hb₁_le τ hτ z (hball hz)) hx_B hy).trans
      (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hy).le ((norm_nonneg _).trans
        (hb₁_le τ hτ x (hball hx_B))))
    rw [Pi.add_apply, norm_mul, hnorm]; exact (mul_le_mul_of_nonneg_left
      ((norm_le_norm_add_norm_sub' (f y τ) (f x τ)).trans (add_le_add_right hmvt _))
      (Real.exp_pos _).le).trans_eq (by rw [norm_mul, hnorm]; ring)
  have hderiv1 : ∀ y ∈ Metric.ball x r, IntegrableOn (fun τ : ℝ ↦ Complex.exp (-s * (↑τ : ℂ)) *
      deriv (fun z ↦ f z τ) y) (Ioi 0) ∧ HasDerivAt (fun z ↦ complexLaplace (f z) s)
      (complexLaplace (fun τ : ℝ ↦ deriv (fun z ↦ f z τ) y) s) y := fun y hy ↦
    hasDerivAt_complexLaplace_param Metric.isOpen_ball hy (fun z hz ↦ hf_m z (hball hz))
      (hf_int_B y hy) (hf₁_m y (hball hy)) (fun τ hτ z hz ↦ hf₁_d τ hτ z (hball hz))
      hb₁_i (fun τ hτ z hz ↦ hb₁_le τ hτ z (hball hz))
  obtain ⟨hf₁_i_x, hL_diff_x⟩ := hderiv1 x hx_B
  obtain ⟨hf₂_i_x, hL₁_diff_x⟩ := hasDerivAt_complexLaplace_param Metric.isOpen_ball hx_B
    (fun y hy ↦ hf₁_m y (hball hy)) hf₁_i_x hf₂_m
    (fun τ hτ y hy ↦ hf₂_d τ hτ y (hball hy)) hb₂_i (fun τ hτ y hy ↦ hb₂_le τ hτ y (hball hy))
  let hFc := hF.hasDerivAt.ofReal_comp
  have hFc_i : IntegrableOn (fun τ : ℝ ↦ Complex.exp (-s * ↑τ) * (↑(deriv F x) * f x τ))
      (Ioi 0) := (hf_i.const_mul _).congr (Eventually.of_forall fun _ ↦ by ring)
  have hF_i : IntegrableOn (fun τ : ℝ ↦
      Complex.exp (-s * ↑τ) * (↑(F x) * deriv (fun z ↦ f z τ) x)) (Ioi 0) :=
    (hf₁_i_x.const_mul _).congr (Eventually.of_forall fun _ ↦ by ring)
  have hmul : deriv (fun y ↦ (F y : ℂ) * complexLaplace (f y) s) x =
      complexLaplace (fun τ : ℝ ↦ deriv (fun z ↦ (F z : ℂ) * f z τ) x) s := by
    rw [(hFc.fun_mul hL_diff_x).deriv, ← complexLaplace_const_mul ((deriv F x : ℝ) : ℂ),
      ← complexLaplace_const_mul (F x : ℂ), ← complexLaplace_add hFc_i hF_i]
    exact complexLaplace_congr_Ioi fun τ hτ ↦
      (hFc.fun_mul (hf₁_d τ hτ x (hball hx_B)).hasDerivAt).deriv.symm
  have hev1 : deriv (fun y ↦ complexLaplace (f y) s) =ᶠ[𝓝 x]
      fun y ↦ complexLaplace (fun τ : ℝ ↦ deriv (fun z ↦ f z τ) y) s :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx_B) fun y hy ↦ (hderiv1 y hy).2.deriv
  have hneg_i : IntegrableOn (fun τ : ℝ ↦ Complex.exp (-s * ↑τ) *
      ((-1 : ℂ) * deriv (fun z ↦ (F z : ℂ) * f z τ) x)) (Ioi 0) :=
    IntegrableOn.congr_fun ((hFc_i.add hF_i).const_mul (-1 : ℂ)) (fun τ hτ ↦ by
      dsimp only [Pi.add_apply]
      rw [(hFc.fun_mul (hf₁_d τ hτ x (hball hx_B)).hasDerivAt).deriv]; ring) measurableSet_Ioi
  rw [complexFokkerPlanck1D_apply, hmul, hev1.deriv_eq, hL₁_diff_x.deriv, ← neg_one_mul,
    ← complexLaplace_const_mul (-1 : ℂ), ← complexLaplace_add hneg_i hf₂_i_x]
  exact complexLaplace_congr_Ioi fun _ _ ↦ by
    dsimp only [Pi.add_apply]; rw [complexFokkerPlanck1D_apply]; ring

/-- Coercion identity relating `complexLaplace` at `(u : ℂ)` and `realLaplaceTransform`. -/
theorem complexLaplace_ofReal (f : ℝ → ℝ) (u : ℝ) :
    complexLaplace (fun t ↦ (f t : ℂ)) (u : ℂ) = (realLaplaceTransform f u : ℂ) := by
  rw [complexLaplace_def, realLaplaceTransform_def, ← integral_complex_ofReal]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp [Complex.ofReal_exp]

/-- Real Laplace commutation lemma for `fokkerPlanck1D` under dominated spatial differentiation
up to order $2$. -/
theorem realLaplaceTransform_fokkerPlanck1D {F : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {u x : ℝ}
    {s₀ : Set ℝ} {b₁ b₂ : ℝ → ℝ} (hs₀ : s₀ ∈ 𝓝 x) (hF : DifferentiableAt ℝ F x)
    (hf_m : ∀ y ∈ s₀, AEStronglyMeasurable (f y) (volume.restrict (Ioi 0)))
    (hf_i : IntegrableOn (fun τ ↦ Real.exp (-u * τ) * f x τ) (Ioi 0))
    (hf₁_m : ∀ y ∈ s₀, AEStronglyMeasurable (fun τ ↦ deriv (fun z ↦ f z τ) y)
      (volume.restrict (Ioi 0))) (hf₂_m : AEStronglyMeasurable
      (fun τ ↦ deriv (deriv (fun z ↦ f z τ)) x) (volume.restrict (Ioi 0)))
    (hf₁_d : ∀ τ ∈ Ioi (0 : ℝ), ∀ y ∈ s₀, DifferentiableAt ℝ (fun z ↦ f z τ) y)
    (hf₂_d : ∀ τ ∈ Ioi (0 : ℝ), ∀ y ∈ s₀, DifferentiableAt ℝ (fun z ↦ deriv (fun w ↦ f w τ) z) y)
    (hb₁_i : IntegrableOn (fun τ ↦ Real.exp (-u * τ) * b₁ τ) (Ioi 0))
    (hb₁_le : ∀ τ ∈ Ioi (0 : ℝ), ∀ y ∈ s₀, |deriv (fun z ↦ f z τ) y| ≤ b₁ τ)
    (hb₂_i : IntegrableOn (fun τ ↦ Real.exp (-u * τ) * b₂ τ) (Ioi 0))
    (hb₂_le : ∀ τ ∈ Ioi (0 : ℝ), ∀ y ∈ s₀, |deriv (deriv (fun z ↦ f z τ)) y| ≤ b₂ τ) :
    fokkerPlanck1D F (fun y ↦ realLaplaceTransform (f y) u) x =
      realLaplaceTransform (fun τ ↦ fokkerPlanck1D F (fun y ↦ f y τ) x) u := by
  have h1 (τ : ℝ) : deriv (fun z ↦ (f z τ : ℂ)) = fun z ↦ ((deriv (fun w ↦ f w τ) z : ℝ) : ℂ) :=
    funext fun z ↦ deriv_ofReal_comp (fun w ↦ f w τ) z
  apply Complex.ofReal_injective
  simp only [← complexLaplace_ofReal, ← complexFokkerPlanck1D_ofReal]
  exact complexLaplace_fokkerPlanck1D (F := F) (f := fun y τ ↦ (f y τ : ℂ)) (s := (u : ℂ)) hs₀ hF
    (fun y hy ↦ Complex.continuous_ofReal.comp_aestronglyMeasurable (hf_m y hy))
    (hf_i.ofReal.congr_fun (fun _ _ ↦ by simp [Complex.ofReal_exp]) measurableSet_Ioi)
    (fun y hy ↦ (Complex.continuous_ofReal.comp_aestronglyMeasurable (hf₁_m y hy)).congr
      (Eventually.of_forall fun τ ↦ (congr_fun (h1 τ) y).symm))
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hf₂_m).congr
      (Eventually.of_forall fun τ ↦ by dsimp only; rw [h1 τ, deriv_ofReal_comp]))
    (fun τ hτ y hy ↦ (hf₁_d τ hτ y hy).hasDerivAt.ofReal_comp.differentiableAt)
    (fun τ hτ y hy ↦ h1 τ ▸ (hf₂_d τ hτ y hy).hasDerivAt.ofReal_comp.differentiableAt)
    (by simpa using hb₁_i) (fun τ hτ y hy ↦ by simp [congr_fun (h1 τ) y, hb₁_le τ hτ y hy])
    (by simpa using hb₂_i) (fun τ hτ y hy ↦ by simp [h1 τ, deriv_ofReal_comp, hb₂_le τ hτ y hy])

end FokkerPlanck1D

/-! ### 2. Subordination PDF, Mean Square Displacement, and Diffusive Regimes -/
section SubordinationAndMSD

/-- Subordinated PDF $W(x, t) = \int_0^\infty f(x, \tau) g(\tau, t)\,\mathrm{d}\tau$ (Eq. (3)). -/
noncomputable def subordinatedPDF (f g : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ τ in Ioi (0 : ℝ), f x τ * g τ t
/-- Function-level unfolding of `subordinatedPDF`. -/
lemma subordinatedPDF_def (f g : ℝ → ℝ → ℝ) :
    subordinatedPDF f g = fun x t ↦ ∫ τ in Ioi (0 : ℝ), f x τ * g τ t := by rfl
/-- Pointwise evaluation of `subordinatedPDF`. -/
@[simp, grind =] lemma subordinatedPDF_apply (f g : ℝ → ℝ → ℝ) (x t : ℝ) :
    subordinatedPDF f g x t = ∫ τ in Ioi (0 : ℝ), f x τ * g τ t := by rfl
/-- `subordinatedPDF` is nonnegative when both kernels are nonnegative on $(0, \infty)$. -/
theorem subordinatedPDF_nonneg {f g : ℝ → ℝ → ℝ} {x t : ℝ} (hf : ∀ τ ∈ Ioi (0 : ℝ), 0 ≤ f x τ)
    (hg : ∀ τ ∈ Ioi (0 : ℝ), 0 ≤ g τ t) : 0 ≤ subordinatedPDF f g x t :=
  setIntegral_nonneg measurableSet_Ioi fun τ hτ ↦ mul_nonneg (hf τ hτ) (hg τ hτ)
/-- `subordinatedPDF` vanishes when the parent density is zero. -/
theorem subordinatedPDF_zero_left (g : ℝ → ℝ → ℝ) (x t : ℝ) :
    subordinatedPDF 0 g x t = 0 := by simp
/-- `subordinatedPDF` vanishes when the subordinator density is zero. -/
theorem subordinatedPDF_zero_right (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    subordinatedPDF f 0 x t = 0 := by simp
/-- `subordinatedPDF` depends only on the subordinator density on $(0, \infty)$. -/
theorem subordinatedPDF_congr_right {f g₁ g₂ : ℝ → ℝ → ℝ} {x t : ℝ}
    (h : ∀ τ ∈ Ioi (0 : ℝ), g₁ τ t = g₂ τ t) :
    subordinatedPDF f g₁ x t = subordinatedPDF f g₂ x t :=
  setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ by rw [h τ hτ]

/-- Mean square displacement $\langle x^2 \rangle(t) = \int_{-\infty}^\infty x^2 W(x, t)\,
\mathrm{d}x$ (Eqs. (18), (44)). -/
noncomputable def msd (W : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := ∫ x : ℝ, x ^ 2 * W x t
/-- Function-level unfolding of `msd`. -/
lemma msd_def (W : ℝ → ℝ → ℝ) : msd W = fun t ↦ ∫ x : ℝ, x ^ 2 * W x t := by rfl
/-- Pointwise evaluation of `msd`. -/
@[simp, grind =] lemma msd_apply (W : ℝ → ℝ → ℝ) (t : ℝ) :
    msd W t = ∫ x : ℝ, x ^ 2 * W x t := by rfl
/-- `msd` is nonnegative for nonnegative densities. -/
theorem msd_nonneg {W : ℝ → ℝ → ℝ} {t : ℝ} (hW : ∀ x : ℝ, 0 ≤ W x t) : 0 ≤ msd W t :=
  integral_nonneg fun x ↦ mul_nonneg (sq_nonneg x) (hW x)
/-- `msd` of the zero density vanishes. -/
theorem msd_zero (t : ℝ) : msd 0 t = 0 := by simp
/-- Scalar homogeneity of `msd`. -/
theorem msd_const_mul (c : ℝ) (W : ℝ → ℝ → ℝ) (t : ℝ) :
    msd (fun x s ↦ c * W x s) t = c * msd W t := by
  simp only [msd_apply, mul_left_comm _ c, integral_const_mul]

/-- Classification of diffusive regimes by MSD power-law exponent $\gamma$ in Eq. (1). -/
inductive DiffusiveRegime : Type | subdiffusive | normalDiffusive | superdiffusive
  deriving DecidableEq, Repr
/-- Diffusive regime determined by MSD scaling exponent $\gamma$. -/
noncomputable def diffusiveRegimeOfExponent (γ : ℝ) : DiffusiveRegime :=
  if γ < 1 then .subdiffusive else if γ = 1 then .normalDiffusive else .superdiffusive
/-- Definitional unfolding of `diffusiveRegimeOfExponent`. -/
lemma diffusiveRegimeOfExponent_def (γ : ℝ) : diffusiveRegimeOfExponent γ =
    if γ < 1 then .subdiffusive else if γ = 1 then .normalDiffusive else .superdiffusive := by rfl
/-- Characterization of subdiffusive exponents ($\gamma < 1$). -/
@[simp] theorem diffusiveRegimeOfExponent_eq_subdiffusive_iff (γ : ℝ) :
    diffusiveRegimeOfExponent γ = .subdiffusive ↔ γ < 1 := by
  rw [diffusiveRegimeOfExponent_def]; split_ifs with h1 <;> simp [h1]
/-- Characterization of normal-diffusion exponents ($\gamma = 1$). -/
@[simp] theorem diffusiveRegimeOfExponent_eq_normalDiffusive_iff (γ : ℝ) :
    diffusiveRegimeOfExponent γ = .normalDiffusive ↔ γ = 1 := by
  rw [diffusiveRegimeOfExponent_def]; split_ifs with h1 h2 <;> simp_all [ne_of_lt]
/-- Characterization of superdiffusive exponents ($1 < \gamma$). -/
@[simp] theorem diffusiveRegimeOfExponent_eq_superdiffusive_iff (γ : ℝ) :
    diffusiveRegimeOfExponent γ = .superdiffusive ↔ 1 < γ := by
  rw [diffusiveRegimeOfExponent_def]; split_ifs with h1 h2 <;>
    (try exact iff_of_false (by simp) (by linarith));
    exact iff_of_true rfl (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2))

end SubordinationAndMSD

/-! ### 3. Free-Field Parent PDF (`TauCeti.heatKernel` in 1D) and Fubini MSD Reduction -/
section FreeParentKernel

/-- Free-field parent PDF $f(x, \tau) = (4\pi \tau)^{-1/2} \exp(-x^2 / (4\tau))$ backed by
`TauCeti.heatKernel` on $\mathbb{R}$. -/
noncomputable def freeParentPDF (x τ : ℝ) : ℝ := TauCeti.heatKernel τ x
/-- Function-level unfolding of `freeParentPDF`. -/
lemma freeParentPDF_def : freeParentPDF = fun x τ ↦ TauCeti.heatKernel τ x := by rfl
/-- Explicit Gaussian formula for `freeParentPDF`. -/
@[simp, grind =] theorem freeParentPDF_apply (x τ : ℝ) :
    freeParentPDF x τ = (4 * Real.pi * τ) ^ (-1 / 2 : ℝ) * Real.exp (-x ^ 2 / (4 * τ)) := by
  rw [freeParentPDF, TauCeti.heatKernel_apply]; simp [Module.finrank_self, neg_div]
/-- Positivity of `freeParentPDF` for $\tau > 0$. -/
theorem freeParentPDF_pos {τ : ℝ} (hτ : 0 < τ) (x : ℝ) : 0 < freeParentPDF x τ :=
  TauCeti.heatKernel_pos hτ x
/-- Nonnegativity of `freeParentPDF` for $\tau > 0$. -/
theorem freeParentPDF_nonneg {τ : ℝ} (hτ : 0 < τ) (x : ℝ) : 0 ≤ freeParentPDF x τ :=
  (freeParentPDF_pos hτ x).le
/-- Pointwise upper bound on `freeParentPDF` for $\tau > 0$. -/
theorem freeParentPDF_le {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    freeParentPDF x τ ≤ (4 * Real.pi * τ) ^ (-1 / 2 : ℝ) := by
  simpa [freeParentPDF, Module.finrank_self, neg_div] using TauCeti.heatKernel_le (E := ℝ) hτ x
/-- Even symmetry of `freeParentPDF` in space. -/
theorem freeParentPDF_neg (x τ : ℝ) : freeParentPDF (-x) τ = freeParentPDF x τ :=
  TauCeti.heatKernel_neg τ x
/-- Smoothness of `freeParentPDF` in space. -/
theorem contDiff_freeParentPDF (τ : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun x ↦ freeParentPDF x τ) := TauCeti.contDiff_heatKernel τ
/-- Free-field Fokker–Planck equation $\partial_\tau f(x, \tau) = \partial_x^2 f(x, \tau)$. -/
theorem hasDerivAt_freeParentPDF {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    HasDerivAt (freeParentPDF x) (fokkerPlanck1D 0 (fun y ↦ freeParentPDF y τ) x) τ := by
  have h := TauCeti.hasDerivAt_heatKernel (E := ℝ) hτ x
  rwa [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one,
    ← fokkerPlanck1D_zero_force] at h
/-- Unit total spatial mass of `freeParentPDF` for $\tau > 0$. -/
theorem integral_freeParentPDF {τ : ℝ} (hτ : 0 < τ) : ∫ x : ℝ, freeParentPDF x τ = 1 :=
  TauCeti.integral_heatKernel (E := ℝ) hτ
/-- Spatial integrability of `freeParentPDF` for $\tau > 0$. -/
theorem integrable_freeParentPDF {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun x ↦ freeParentPDF x τ) := TauCeti.integrable_heatKernel (E := ℝ) hτ
/-- First spatial derivative of `freeParentPDF`. -/
theorem hasDerivAt_freeParentPDF_space (x τ : ℝ) :
    HasDerivAt (fun y ↦ freeParentPDF y τ) (-(x / (2 * τ)) * freeParentPDF x τ) x := by
  have hsq : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / (4 * τ)) (-(x / (2 * τ))) x :=
    (((hasDerivAt_pow 2 x).fun_neg).div_const (4 * τ)).congr_deriv (by ring)
  simp_rw [freeParentPDF_apply]; exact (hsq.exp.const_mul _).congr_deriv (by ring)
/-- Spatial derivative formula for `freeParentPDF`. -/
theorem deriv_freeParentPDF_space (x τ : ℝ) : deriv (fun y ↦ freeParentPDF y τ) x =
    -(x / (2 * τ)) * freeParentPDF x τ := (hasDerivAt_freeParentPDF_space x τ).deriv
/-- Second spatial derivative formula for `freeParentPDF`. -/
theorem deriv_deriv_freeParentPDF_space (x τ : ℝ) : deriv (deriv (fun y ↦ freeParentPDF y τ)) x =
    (x ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)) * freeParentPDF x τ := by
  have hlin : HasDerivAt (fun y : ℝ ↦ -(y / (2 * τ))) (-(1 / (2 * τ))) x := by
    simpa using ((hasDerivAt_id x).div_const (2 * τ)).fun_neg
  rw [show deriv (fun y ↦ freeParentPDF y τ) = fun y ↦ -(y / (2 * τ)) * freeParentPDF y τ from
    funext fun y ↦ deriv_freeParentPDF_space y τ,
    (hlin.fun_mul (hasDerivAt_freeParentPDF_space x τ)).deriv]; ring
/-- Integrability of $x \mapsto x^2 f(x, \tau)$ for $\tau > 0$. -/
theorem integrable_sq_mul_freeParentPDF {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun x : ℝ ↦ x ^ 2 * freeParentPDF x τ) := by
  simpa [freeParentPDF, Real.norm_eq_abs, sq_abs] using
    TauCeti.integrable_norm_rpow_mul_heatKernel (E := ℝ) hτ (α := 2) (by norm_num)
/-- Exact second moment $\int_{\mathbb{R}} x^2 f(x, \tau)\,\mathrm{d}x = 2\tau$ for $\tau > 0$. -/
theorem integral_sq_mul_freeParentPDF {τ : ℝ} (hτ : 0 < τ) :
    ∫ x : ℝ, x ^ 2 * freeParentPDF x τ = 2 * τ := by
  have hlim : Tendsto (fun x ↦ x * freeParentPDF x τ) (cocompact ℝ) (𝓝 0) := by
    have h0 := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := (4 * τ)⁻¹)
      (by positivity) 1).const_mul ((4 * Real.pi * τ) ^ (-1 / 2 : ℝ))
    rw [mul_zero] at h0; refine tendsto_zero_iff_norm_tendsto_zero.mpr (h0.congr fun x ↦ ?_)
    simp only [Real.rpow_one, freeParentPDF_apply, Real.norm_eq_abs, abs_mul, Real.abs_exp,
      abs_of_pos (by positivity : 0 < (4 * Real.pi * τ) ^ (-1 / 2 : ℝ))]; ring_nf
  have hzero := integral_of_hasDerivAt_of_tendsto
    (f' := fun x ↦ freeParentPDF x τ - (2 * τ)⁻¹ * (x ^ 2 * freeParentPDF x τ))
    (fun x ↦ ((hasDerivAt_id x).mul (hasDerivAt_freeParentPDF_space x τ)).congr_deriv
      (by simp only [id_eq]; ring))
    ((integrable_freeParentPDF hτ).sub ((integrable_sq_mul_freeParentPDF hτ).const_mul _))
    (hlim.mono_left atBot_le_cocompact) (hlim.mono_left atTop_le_cocompact)
  rw [sub_self, integral_sub (integrable_freeParentPDF hτ)
    ((integrable_sq_mul_freeParentPDF hτ).const_mul _), integral_const_mul,
    integral_freeParentPDF hτ] at hzero
  rw [← mul_one (2 * τ), ← inv_mul_eq_iff_eq_mul₀ (by positivity)]; linarith
/-- Mean square displacement of the free-field parent process: $\mathrm{msd}(f)(\tau) = 2\tau$. -/
theorem msd_freeParentPDF {τ : ℝ} (hτ : 0 < τ) : msd freeParentPDF τ = 2 * τ :=
  integral_sq_mul_freeParentPDF hτ
/-- Half-line Laplace integrability of $\tau \mapsto f(x, \tau)$ for $u > 0$. -/
theorem integrableOn_exp_neg_mul_freeParentPDF {u : ℝ} (hu : 0 < u) (x : ℝ) :
    IntegrableOn (fun τ ↦ Real.exp (-u * τ) * freeParentPDF x τ) (Ioi 0) := by
  have hle (τ : ℝ) (hτ : 0 < τ) :
      freeParentPDF x τ ≤ (4 * Real.pi) ^ (-1 / 2 : ℝ) * τ ^ (-1 / 2 : ℝ) :=
    (freeParentPDF_le hτ x).trans_eq (Real.mul_rpow (by positivity) hτ.le)
  refine integrableOn_exp_neg_mul_of_rpow_Ioi (C := (4 * Real.pi) ^ (-1 / 2 : ℝ)) (σ := 0)
    ?_ (fun τ hτ ↦ by rw [abs_of_nonneg (freeParentPDF_nonneg hτ.1 x)]; exact hle τ hτ.1)
    (fun τ hτ ↦ by
      have hτp : 0 < τ := lt_of_lt_of_le zero_lt_one hτ
      rw [abs_of_nonneg (freeParentPDF_nonneg hτp x), zero_mul, Real.exp_zero, mul_one]
      exact (hle τ hτp).trans (mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos hτ (by norm_num)))) hu
  change AEStronglyMeasurable (fun τ ↦ freeParentPDF x τ) (volume.restrict (Ioi 0))
  simp_rw [freeParentPDF_apply]; exact (((measurable_const.mul measurable_id).pow_const _).mul
    ((measurable_const.div (measurable_const.mul measurable_id)).exp)).aestronglyMeasurable
/-- Away from $x = 0$, $f(x, \tau) \to 0$ as $\tau \to 0^+$. -/
theorem tendsto_freeParentPDF_nhdsGT_zero {x : ℝ} (hx : x ≠ 0) :
    Tendsto (freeParentPDF x) (𝓝[>] 0) (𝓝 0) := by
  have hx2 : 0 < x ^ 2 / 4 := div_pos (sq_pos_iff.mpr hx) (by norm_num)
  have hmul := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2 : ℝ) (x ^ 2 / 4) hx2).comp
    tendsto_inv_nhdsGT_zero).const_mul ((4 * Real.pi) ^ (-1 / 2 : ℝ))
  rw [mul_zero] at hmul; refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
  rw [Function.comp_apply, freeParentPDF_apply, Real.mul_rpow (by positivity) hτ.le,
    Real.inv_rpow hτ.le, ← Real.rpow_neg hτ.le, show -(1 / 2 : ℝ) = -1 / 2 by norm_num,
    neg_mul, show -x ^ 2 / (4 * τ) = -(x ^ 2 / 4 * τ⁻¹) by ring, mul_assoc]
/-- Dirac-delta approximate-identity limit for `freeParentPDF`. -/
theorem tendsto_integral_freeParentPDF_mul {φ : ℝ → ℝ} (hφ_meas : AEStronglyMeasurable φ)
    {M : ℝ} (hM : ∀ᵐ y, ‖φ y‖ ≤ M) {x₀ : ℝ} (hφ_cont : ContinuousAt φ x₀) :
    Tendsto (fun τ ↦ ∫ y : ℝ, freeParentPDF (x₀ - y) τ * φ y) (𝓝[>] 0) (𝓝 (φ x₀)) := by
  refine ((TauCeti.tendsto_heatKernel_convolution hφ_meas hM hφ_cont).comp
    (tendsto_id.prodMk tendsto_const_nhds)).congr fun τ ↦ ?_
  simp only [Function.comp_apply, id_eq, convolution_def, ContinuousLinearMap.lsmul_apply,
    smul_eq_mul, freeParentPDF]
  rw [← integral_sub_left_eq_self (fun y ↦ TauCeti.heatKernel τ y * φ (x₀ - y)) volume x₀]
  simp_rw [sub_sub_cancel]

/-- Time-shifted free-field parent density $(x, \tau) \mapsto f(x, \tau + \tau_0)$ with
$\tau_0 > 0$, globally smooth and bounded on $\mathbb{R} \times [0, \infty)$. -/
noncomputable def shiftedFreeParentPDF (τ₀ x τ : ℝ) : ℝ := TauCeti.heatKernel (τ + τ₀) x
/-- Function-level unfolding of `shiftedFreeParentPDF`. -/
lemma shiftedFreeParentPDF_def (τ₀ : ℝ) :
    shiftedFreeParentPDF τ₀ = fun x τ ↦ TauCeti.heatKernel (τ + τ₀) x := by rfl
/-- Pointwise evaluation of `shiftedFreeParentPDF` in terms of `freeParentPDF`. -/
@[simp, grind =] lemma shiftedFreeParentPDF_apply (τ₀ x τ : ℝ) :
    shiftedFreeParentPDF τ₀ x τ = freeParentPDF x (τ + τ₀) := by rfl
/-- Initial value of `shiftedFreeParentPDF` at $\tau = 0$. -/
theorem shiftedFreeParentPDF_zero (τ₀ x : ℝ) :
    shiftedFreeParentPDF τ₀ x 0 = freeParentPDF x τ₀ := by simp
/-- Positivity of `shiftedFreeParentPDF` for $\tau + \tau_0 > 0$. -/
theorem shiftedFreeParentPDF_pos {τ₀ τ : ℝ} (hτ : 0 < τ + τ₀) (x : ℝ) :
    0 < shiftedFreeParentPDF τ₀ x τ := freeParentPDF_pos hτ x
/-- Nonnegativity of `shiftedFreeParentPDF` for $\tau + \tau_0 > 0$. -/
theorem shiftedFreeParentPDF_nonneg {τ₀ τ : ℝ} (hτ : 0 < τ + τ₀) (x : ℝ) :
    0 ≤ shiftedFreeParentPDF τ₀ x τ := (shiftedFreeParentPDF_pos hτ x).le
/-- Uniform global upper bound on `shiftedFreeParentPDF` on $\mathbb{R} \times [0, \infty)$. -/
theorem shiftedFreeParentPDF_le {τ₀ τ : ℝ} (hτ₀ : 0 < τ₀) (hτ : 0 ≤ τ) (x : ℝ) :
    shiftedFreeParentPDF τ₀ x τ ≤ (4 * Real.pi * τ₀) ^ (-1 / 2 : ℝ) :=
  (freeParentPDF_le (by linarith) x).trans
    (Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos]) (by norm_num))
/-- Joint smoothness of `shiftedFreeParentPDF τ₀` on $\mathbb{R} \times (-\tau_0, \infty)$. -/
theorem contDiffOn_shiftedFreeParentPDF_Ioi (τ₀ : ℝ) {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (fun p : ℝ × ℝ ↦ shiftedFreeParentPDF τ₀ p.1 p.2) (univ ×ˢ Ioi (-τ₀)) := by
  have hpos : ∀ p : ℝ × ℝ, p ∈ univ ×ˢ Ioi (-τ₀) → 0 < p.2 + τ₀ :=
    fun p hp ↦ by linarith [mem_Ioi.mp hp.2]
  simp_rw [shiftedFreeParentPDF_apply, freeParentPDF_apply]
  exact ((contDiff_const.mul (contDiff_snd.add contDiff_const)).contDiffOn.rpow_const_of_ne
    fun p hp ↦ (mul_pos (by positivity) (hpos p hp)).ne').mul (ContDiffOn.exp
      ((contDiff_fst.pow 2).neg.contDiffOn.div (contDiff_const.mul (contDiff_snd.add
        contDiff_const)).contDiffOn fun p hp ↦ (mul_pos (by norm_num) (hpos p hp)).ne'))
/-- Joint smoothness of `shiftedFreeParentPDF τ₀` on $\mathbb{R} \times [0, \infty)$. -/
theorem contDiffOn_shiftedFreeParentPDF {τ₀ : ℝ} (hτ₀ : 0 < τ₀) {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (fun p : ℝ × ℝ ↦ shiftedFreeParentPDF τ₀ p.1 p.2) (univ ×ˢ Ici 0) :=
  (contDiffOn_shiftedFreeParentPDF_Ioi τ₀).mono
    (prod_mono_right (Ici_subset_Ioi.mpr (by linarith)))
/-- Temporal smoothness of `shiftedFreeParentPDF τ₀ x` on $[0, \infty)$. -/
theorem contDiffOn_shiftedFreeParentPDF_time {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (x : ℝ) {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (shiftedFreeParentPDF τ₀ x) (Ici 0) :=
  (contDiffOn_shiftedFreeParentPDF hτ₀).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hτ ↦ ⟨mem_univ x, hτ⟩
/-- Spatial smoothness of `shiftedFreeParentPDF τ₀`. -/
theorem contDiff_shiftedFreeParentPDF_space (τ₀ τ : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun x ↦ shiftedFreeParentPDF τ₀ x τ) := contDiff_freeParentPDF (τ + τ₀)
/-- `shiftedFreeParentPDF τ₀` solves the free-field Fokker–Planck equation on $[0, \infty)$. -/
theorem hasDerivAt_shiftedFreeParentPDF {τ₀ τ : ℝ} (hτ₀ : 0 < τ₀) (hτ : 0 ≤ τ) (x : ℝ) :
    HasDerivAt (shiftedFreeParentPDF τ₀ x)
      (fokkerPlanck1D 0 (fun y ↦ shiftedFreeParentPDF τ₀ y τ) x) τ := by
  rw [show shiftedFreeParentPDF τ₀ x = fun s ↦ freeParentPDF x (s + τ₀) by ext s; simp]
  simpa only [Function.comp_def, id_eq, shiftedFreeParentPDF_apply, mul_one] using
    (hasDerivAt_freeParentPDF (by linarith) x).comp τ ((hasDerivAt_id' τ).add_const τ₀)
/-- Unit total mass of `shiftedFreeParentPDF τ₀` for $\tau_0 > 0$ and $\tau \ge 0$. -/
theorem integral_shiftedFreeParentPDF {τ₀ τ : ℝ} (hτ₀ : 0 < τ₀) (hτ : 0 ≤ τ) :
    ∫ x : ℝ, shiftedFreeParentPDF τ₀ x τ = 1 := integral_freeParentPDF (by linarith)
/-- Integrability of $x \mapsto x^2 f(x, \tau + \tau_0)$ for $\tau_0 > 0$ and $\tau \ge 0$. -/
theorem integrable_sq_mul_shiftedFreeParentPDF {τ₀ τ : ℝ} (hτ₀ : 0 < τ₀) (hτ : 0 ≤ τ) :
    Integrable (fun x : ℝ ↦ x ^ 2 * shiftedFreeParentPDF τ₀ x τ) :=
  integrable_sq_mul_freeParentPDF (by linarith)
/-- Mean square displacement of `shiftedFreeParentPDF τ₀`: $2(\tau + \tau_0)$. -/
theorem msd_shiftedFreeParentPDF {τ₀ τ : ℝ} (hτ₀ : 0 < τ₀) (hτ : 0 ≤ τ) :
    msd (shiftedFreeParentPDF τ₀) τ = 2 * (τ + τ₀) := msd_freeParentPDF (by linarith)

private lemma integrable_msd_subordinated_prod {g : ℝ → ℝ → ℝ} {t : ℝ}
    (hg_nn : ∀ τ ∈ Ioi (0 : ℝ), 0 ≤ g τ t)
    (hg_int : IntegrableOn (fun τ ↦ τ * g τ t) (Ioi (0 : ℝ))) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 * freeParentPDF p.1 p.2 * g p.2 t)
      (volume.prod (volume.restrict (Ioi 0))) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hf_m : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.1 ^ 2 * freeParentPDF p.1 p.2)
      (volume.prod μ) := by
    simp_rw [freeParentPDF_apply]; exact ((measurable_fst.pow_const 2).mul
      (((measurable_const.mul measurable_snd).pow_const _).mul ((measurable_fst.pow_const
        2).neg.div (measurable_const.mul measurable_snd)).exp)).aestronglyMeasurable
  have hg_m : AEStronglyMeasurable (fun τ ↦ g τ t) μ := by
    refine (measurable_id.inv.aestronglyMeasurable.mul hg_int.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    simp [inv_mul_cancel_left₀ hτ.ne']
  have hH : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.1 ^ 2 * freeParentPDF p.1 p.2 * g p.2 t)
      (volume.prod μ) := hf_m.mul hg_m.comp_snd
  refine (integrable_prod_iff' hH).mpr ⟨ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦
    (integrable_sq_mul_freeParentPDF hτ).mul_const (g τ t),
    (hg_int.const_mul 2).mono' hH.norm.prod_swap.integral_prod_right' ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
    integral_congr_ae (Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans (abs_of_nonneg
      (mul_nonneg (mul_nonneg (sq_nonneg x) (freeParentPDF_nonneg hτ x)) (hg_nn τ hτ)))),
    integral_mul_const, integral_sq_mul_freeParentPDF hτ]; exact le_of_eq (by ring)

/-- Integrability of $x \mapsto x^2 W(x, t)$ for `subordinatedPDF freeParentPDF g`. -/
theorem integrable_sq_mul_subordinated_freeParentPDF {g : ℝ → ℝ → ℝ} {t : ℝ}
    (hg_nn : ∀ τ ∈ Ioi (0 : ℝ), 0 ≤ g τ t) (hg_int : IntegrableOn (fun τ ↦ τ * g τ t) (Ioi 0)) :
    Integrable (fun x : ℝ ↦ x ^ 2 * subordinatedPDF freeParentPDF g x t) :=
  (integrable_msd_subordinated_prod hg_nn hg_int).integral_prod_left.congr
    (Eventually.of_forall fun x ↦ by
      dsimp only; rw [subordinatedPDF_apply, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by ring)

/-- Fubini MSD reduction (Eq. (44)):
$\mathrm{msd}(W)(t) = 2 \int_0^\infty \tau g(\tau, t)\,\mathrm{d}\tau$. -/
theorem msd_subordinated_freeParentPDF {g : ℝ → ℝ → ℝ} {t : ℝ}
    (hg_nn : ∀ τ ∈ Ioi (0 : ℝ), 0 ≤ g τ t) (hg_int : IntegrableOn (fun τ ↦ τ * g τ t) (Ioi 0)) :
    msd (subordinatedPDF freeParentPDF g) t = 2 * ∫ τ in Ioi (0 : ℝ), τ * g τ t := by
  rw [msd_apply, show (∫ x : ℝ, x ^ 2 * subordinatedPDF freeParentPDF g x t) =
      ∫ x : ℝ, ∫ τ in Ioi (0 : ℝ), x ^ 2 * freeParentPDF x τ * g τ t from
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [subordinatedPDF_apply, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by ring),
    integral_integral_swap (integrable_msd_subordinated_prod hg_nn hg_int), ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ by
    rw [integral_mul_const, integral_sq_mul_freeParentPDF hτ]; ring

end FreeParentKernel

/-! ### 4. Laplace Transform Bridges for `deriv` and `riemannLiouvilleDeriv` (Eqs. (14)–(18)) -/
section LaplaceAndRiemannLiouville

/-- Laplace transform of the derivative assuming right-hand limit `c₀` at `0⁺`. -/
theorem realLaplaceTransform_deriv_of_tendsto {w w' : ℝ → ℝ} {u c₀ : ℝ}
    (hw_tend : Tendsto w (𝓝[>] 0) (𝓝 c₀)) (hw_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt w (w' t) t)
    (hw_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-u * t) * w t) (Ioi 0))
    (hw'_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-u * t) * w' t) (Ioi 0)) :
    realLaplaceTransform w' u = u * realLaplaceTransform w u - c₀ := by
  let w₀ : ℝ → ℝ := fun t ↦ if t = 0 then c₀ else w t
  have hev : ∀ t > (0 : ℝ), w₀ =ᶠ[𝓝 t] w := fun t ht ↦
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦ by simp [w₀, hs.ne']
  have hw₀_cont : ContinuousOn w₀ (Ici 0) := fun t ht ↦ by
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
    · rw [ContinuousWithinAt, show w₀ 0 = c₀ by simp [w₀], show 𝓝[Ici (0 : ℝ)] 0 =
        pure 0 ⊔ 𝓝[>] 0 by rw [← insert_Ioi, nhdsWithin_insert], tendsto_sup]
      refine ⟨tendsto_const_nhds.congr' (eventually_pure.mpr (by simp [w₀])), hw_tend.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s); simp [w₀, hs.ne']
    · exact ((hw_deriv t ht_pos).continuousAt.congr_of_eventuallyEq
        (hev t ht_pos)).continuousWithinAt
  have hcl := complexLaplace_deriv_eq (f := fun t ↦ (w₀ t : ℂ)) (f' := fun t ↦ (w' t : ℂ))
    (s := (u : ℂ)) (Complex.continuous_ofReal.comp_continuousOn hw₀_cont)
    (fun t ht ↦ ((hw_deriv t ht).congr_of_eventuallyEq (hev t ht)).ofReal_comp)
    (hw_int.ofReal.congr_fun (fun t ht ↦ by simp [w₀, (mem_Ioi.mp ht).ne', Complex.ofReal_exp])
      measurableSet_Ioi)
    (hw'_int.ofReal.congr_fun (fun t _ ↦ by simp [Complex.ofReal_exp]) measurableSet_Ioi)
  rw [complexLaplace_congr_Ioi (f := fun t ↦ (w₀ t : ℂ)) (g := fun t ↦ (w t : ℂ))
    (fun t ht ↦ by simp [w₀, (mem_Ioi.mp ht).ne']),
    complexLaplace_ofReal, complexLaplace_ofReal] at hcl
  apply Complex.ofReal_injective; simpa [w₀] using hcl

/-- Laplace transform of the derivative (Eq. (14)):
$\mathcal{L}_{\mathbb{R}}\{w'\}(u) = u\,\mathcal{L}_{\mathbb{R}}\{w\}(u) - w(0)$. -/
theorem realLaplaceTransform_deriv {w w' : ℝ → ℝ} {u : ℝ} (hw_cont : ContinuousOn w (Ici 0))
    (hw_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt w (w' t) t)
    (hw_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-u * t) * w t) (Ioi 0))
    (hw'_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-u * t) * w' t) (Ioi 0)) :
    realLaplaceTransform w' u = u * realLaplaceTransform w u - w 0 :=
  realLaplaceTransform_deriv_of_tendsto ((hw_cont 0 le_rfl).mono_left
    (nhdsWithin_mono 0 Ioi_subset_Ici_self)) hw_deriv hw_int hw'_int

/-- Exponential-weighted half-line integrability of $I_{0^+}^\alpha h$ for $\alpha, u > 0$. -/
theorem integrableOn_exp_neg_mul_riemannLiouvilleIntegral {α u : ℝ} {h : ℝ → ℝ}
    (hα : 0 < α) (hu : 0 < u)
    (hh_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-u * t) * h t) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-u * t) * riemannLiouvilleIntegral α 0 h t) (Ioi 0) := by
  have hP := integrableOn_cexp_neg_mul_complexPrabhakarIntegral_zero (ρ := 1)
    (μ := (α : ℂ)) (ω := 0) (γ := 0) (s := (u : ℂ)) (f := fun t ↦ (h t : ℂ)) (by simp)
    (by simpa using hα) (by simpa using hu) (by simpa using hu)
    (hh_int.ofReal.congr_fun (fun _ _ ↦ by simp [Complex.ofReal_exp]) measurableSet_Ioi)
  refine IntegrableOn.congr_fun (Complex.reCLM.integrable_comp hP)
    (fun t _ ↦ ?_) measurableSet_Ioi
  have hre := Complex.ofReal_prabhakarIntegral 1 α 0 0 0 h t
  simp only [Complex.ofReal_one, Complex.ofReal_zero] at hre
  rw [← hre, prabhakarIntegral_zero_omega]; simp [Complex.exp_re]

/-- Real Laplace transform of the Riemann–Liouville fractional integral. -/
theorem realLaplaceTransform_riemannLiouvilleIntegral {α u : ℝ} {h : ℝ → ℝ}
    (hα : 0 < α) (hu : 0 < u)
    (hh_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-u * t) * h t) (Ioi 0)) :
    realLaplaceTransform (riemannLiouvilleIntegral α 0 h) u =
      u ^ (-α) * realLaplaceTransform h u := by
  simpa [show prabhakarIntegral 1 α 0 0 0 h = riemannLiouvilleIntegral α 0 h from
    funext (prabhakarIntegral_zero_omega 1 α 0 0 h)] using realLaplaceTransform_prabhakarIntegral
    (ρ := 1) (μ := α) (ω := 0) (γ := 0) (s := u) one_pos hα hu (by simpa using hu) hh_int

/-- If `h` is bounded on `(0, δ)`, then $I_{0^+}^\alpha h(t) \to 0$ as $t \to 0^+$. -/
theorem tendsto_riemannLiouvilleIntegral_nhdsGT_zero_of_bdd {α : ℝ} (hα : 0 < α) {h : ℝ → ℝ}
    (hbdd : ∃ δ > 0, ∃ M : ℝ, ∀ t ∈ Ioo (0 : ℝ) δ, |h t| ≤ M) :
    Tendsto (riemannLiouvilleIntegral α 0 h) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨δ, hδ, M, hM⟩ := hbdd
  have hlim : Tendsto (fun t : ℝ ↦ M * t ^ α / Real.Gamma (α + 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hα.ne'] using (((continuousAt_id.rpow_const
      (Or.inr hα.le)).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).const_mul
        M).div_const (Real.Gamma (α + 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hlim.neg) hlim ?_ ?_ <;>
  · filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    have hn := norm_riemannLiouvilleIntegral_le (a := (0 : ℝ)) (x := t) (f := h)
      hα ht.1.le (fun s hs ↦ hM s ⟨hs.1, hs.2.trans ht.2⟩)
    rw [sub_zero, Real.norm_eq_abs] at hn
    first | exact neg_le_of_abs_le hn | exact (le_abs_self _).trans hn

/-- Continuity on $[0, \infty)$ of $I_{0^+}^\alpha h$ for continuous $h$ on $[0, \infty)$. -/
theorem continuousOn_riemannLiouvilleIntegral_Ici {α : ℝ} (hα : 0 < α) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Ici 0)) : ContinuousOn (riemannLiouvilleIntegral α 0 h) (Ici 0) :=
  fun t ht ↦ ((continuousOn_riemannLiouvilleIntegral hα (show (0 : ℝ) ≤ t + 1 by
      linarith [mem_Ici.mp ht]) (hh.mono Icc_subset_Ici_self)) t
    ⟨mem_Ici.mp ht, by linarith⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset
      (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (by linarith))) fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩)

/-- Real Laplace transform of ${}_0 D_t^{1-\alpha} h$ (Eqs. (15)–(17)). -/
theorem realLaplaceTransform_riemannLiouvilleDeriv {α u : ℝ} {h : ℝ → ℝ}
    (hα : 0 < α) (hu : 0 < u) (hh_int : IntegrableOn (fun t ↦ Real.exp (-u * t) * h t) (Ioi 0))
    (h_diff : DifferentiableOn ℝ (riemannLiouvilleIntegral α 0 h) (Ioi 0))
    (h_tend : Tendsto (riemannLiouvilleIntegral α 0 h) (𝓝[>] 0) (𝓝 0))
    (hD_int : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-u * t) * riemannLiouvilleDeriv (1 - α) 0 h t) (Ioi 0)) :
    realLaplaceTransform (riemannLiouvilleDeriv (1 - α) 0 h) u =
      u ^ (1 - α) * realLaplaceTransform h u := by
  rw [realLaplaceTransform_deriv_of_tendsto h_tend (fun t ht ↦ by
      rw [riemannLiouvilleDeriv_def, show 1 - (1 - α) = α by ring]
      exact (h_diff.differentiableAt (Ioi_mem_nhds ht)).hasDerivAt)
      (integrableOn_exp_neg_mul_riemannLiouvilleIntegral hα hu hh_int) hD_int, sub_zero,
    realLaplaceTransform_riemannLiouvilleIntegral hα hu hh_int, ← mul_assoc]
  congr 1; nth_rw 1 [← Real.rpow_one u]; rw [← Real.rpow_add hu]; ring_nf

/-- Continuous-input specialization of `realLaplaceTransform_riemannLiouvilleDeriv`. -/
theorem realLaplaceTransform_riemannLiouvilleDeriv_of_continuousOn {α u : ℝ} {h : ℝ → ℝ}
    (hα : 0 < α) (hu : 0 < u) (hh_cont : ContinuousOn h (Ici 0))
    (hh_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-u * t) * h t) (Ioi 0))
    (h_diff : DifferentiableOn ℝ (riemannLiouvilleIntegral α 0 h) (Ioi 0))
    (hD_int : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-u * t) * riemannLiouvilleDeriv (1 - α) 0 h t) (Ioi 0)) :
    realLaplaceTransform (riemannLiouvilleDeriv (1 - α) 0 h) u =
      u ^ (1 - α) * realLaplaceTransform h u :=
  realLaplaceTransform_riemannLiouvilleDeriv hα hu hh_int h_diff (by
    simpa [riemannLiouvilleIntegral_same] using ((continuousOn_riemannLiouvilleIntegral_Ici hα
      hh_cont) 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)) hD_int

/-- Riemann–Liouville derivative of a constant function (used in Eq. (18)). -/
theorem riemannLiouvilleDeriv_const {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (c : ℝ) :
    riemannLiouvilleDeriv (1 - α) 0 (fun _ ↦ c) t = c * t ^ (α - 1) / Real.Gamma α := by
  rw [riemannLiouvilleDeriv_def, sub_sub_cancel, EventuallyEq.deriv_eq
      (f := fun y ↦ (y ^ α / Real.Gamma (α + 1)) * c)
      (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun y (hy : 0 < y) ↦ by
        rw [riemannLiouvilleIntegral_const hα hy.le c, sub_zero, smul_eq_mul]),
    ((((hasDerivAt_id' t).rpow_const (p := α) (Or.inl ht.ne')).div_const
      (Real.Gamma (α + 1))).mul_const c).deriv, Real.Gamma_add_one hα.ne']
  field_simp [hα.ne', (Real.Gamma_pos_of_pos hα).ne']

end LaplaceAndRiemannLiouville

end Papers.arxiv_1411_3488
