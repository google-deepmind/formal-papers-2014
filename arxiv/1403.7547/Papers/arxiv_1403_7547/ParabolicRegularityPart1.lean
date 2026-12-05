module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Van Tien Nguyen, "Numerical analysis of the rescaling method for parabolic problems with blow-up
in finite time", arXiv:1403.7547 (Phys. D: Nonlinear Phenomena 339, 2016, pp. 49-62, DOI:
10.1016/j.physd.2016.09.002), https://arxiv.org/abs/1403.7547. Original paper copyright (c) 2014
Van Tien Nguyen, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1403_7547.DuhamelSpatialDeriv

import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Parabolic Regularity Estimates, Part (i) (`arXiv:1403.7547v2`, Appendix A, Proposition A.1)

This module formalizes Part (i) of Appendix A Proposition A.1 (`\label{prop:reg}`, `Num14.tex`
lines 1028–1067) of Van Tien Nguyen, *"Numerical analysis of the rescaling method for parabolic
problems with blow-up in finite time"* (`arXiv:1403.7547v2`,
`Num14.tex`), and is re-exported by `ParabolicRegularity`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-1403.7547».proposition_7_parabolic_regularity_part1`: Appendix A
  Proposition A.1(i).

## Source correspondence

* `Num14.tex`:
  * Appendix A, Proposition A.1(i) `\label{prop:reg}` (lines 1028–1040, 1050–1067).

## Formalization notes

* In `Num14.tex` line 1066, the proof writes the explicit exponential constant
  $2 C_1 e^{C_1 \sqrt{T_0}}$; `DirichletHeatVolterra.lean` provides
  `counterexample_appendixA_volterra_constant` and proves the sharp existential bound via
  `singular_volterra_gronwall`.
-/

public section

noncomputable section

namespace Papers.arxiv_1403_7547

open Filter MeasureTheory ProbabilityTheory Real Set Topology

open scoped Convolution

section CalculusAndSemigroupHelpers

private lemma continuous_abs_rpow {q : ℝ} (hq : 0 < q) :
    Continuous (fun r : ℝ ↦ |r| ^ q) :=
  continuous_abs.rpow_const fun _ ↦ Or.inr hq.le

private lemma continuous_abs_rpow_sub_two_mul {q : ℝ} (hq : 1 < q) :
    Continuous (fun r : ℝ ↦ |r| ^ (q - 2) * r) := by
  rw [continuous_iff_continuousAt]
  intro r
  by_cases hr : r = 0
  · subst hr
    rw [ContinuousAt, abs_zero, mul_zero]
    have hnorm : Tendsto (fun z : ℝ ↦ ‖|z| ^ (q - 2) * z‖) (𝓝 0) (𝓝 0) := by
      have h_eq : (fun z : ℝ ↦ ‖|z| ^ (q - 2) * z‖) = fun z : ℝ ↦ |z| ^ (q - 1) := by
        ext z
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        by_cases hz : z = 0
        · subst hz; simp [Real.zero_rpow (sub_pos.mpr hq).ne']
        · have hz_pos : 0 < |z| := abs_pos.mpr hz
          rw [← Real.rpow_add_one hz_pos.ne', show q - 2 + 1 = q - 1 by ring]
      rw [h_eq]
      have hc := (continuous_abs_rpow (sub_pos.mpr hq)).continuousAt (x := (0 : ℝ))
      simpa [Real.zero_rpow (sub_pos.mpr hq).ne'] using hc.tendsto
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  · exact ((continuousAt_id.abs.rpow_const (Or.inl (abs_ne_zero.mpr hr))).mul continuousAt_id)

private lemma hasDerivAt_abs_rpow_mul {p : ℝ} (hp : 1 < p) (r : ℝ) :
    HasDerivAt (fun z : ℝ ↦ |z| ^ (p - 1) * z) (p * |r| ^ (p - 1)) r := by
  have hcont_f : Continuous (fun z : ℝ ↦ |z| ^ (p - 1) * z) :=
    (continuous_abs_rpow (sub_pos.mpr hp)).mul continuous_id
  have hcont_g : Continuous (fun z : ℝ ↦ p * |z| ^ (p - 1)) :=
    continuous_const.mul (continuous_abs_rpow (sub_pos.mpr hp))
  refine hasDerivAt_of_hasDerivAt_of_ne' (x := (0 : ℝ)) (fun z hz ↦ ?_)
    hcont_f.continuousAt hcont_g.continuousAt r
  rcases lt_or_gt_of_ne hz with hz_neg | hz_pos
  · have hderiv : HasDerivAt (fun w : ℝ ↦ -((-w) ^ p)) (p * |z| ^ (p - 1)) z := by
      have h1 := (Real.hasDerivAt_rpow_const (x := -z) (p := p)
        (Or.inl (neg_pos.mpr hz_neg).ne')).comp z (hasDerivAt_id z).neg
      exact h1.neg.congr_deriv (by rw [abs_of_neg hz_neg]; ring)
    refine hderiv.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hz_neg] with w hw
    have hwp : 0 < -w := neg_pos.mpr hw
    rw [abs_of_neg hw]
    calc
      (-w) ^ (p - 1) * w = -((-w) ^ (p - 1) * (-w)) := by ring
      _ = -(-w) ^ p := by rw [← Real.rpow_add_one hwp.ne', show p - 1 + 1 = p by ring]
  · have hderiv : HasDerivAt (fun w : ℝ ↦ w ^ p) (p * |z| ^ (p - 1)) z := by
      simpa [abs_of_pos hz_pos] using
        Real.hasDerivAt_rpow_const (x := z) (p := p) (Or.inl hz_pos.ne')
    refine hderiv.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hz_pos] with w hw
    rw [abs_of_pos hw, ← Real.rpow_add_one hw.ne', show p - 1 + 1 = p by ring]

private lemma hasDerivAt_abs_rpow {q : ℝ} (hq : 1 < q) (r : ℝ) :
    HasDerivAt (fun z : ℝ ↦ |z| ^ q) (q * |r| ^ (q - 2) * r) r := by
  have hcont_f : Continuous (fun z : ℝ ↦ |z| ^ q) :=
    continuous_abs_rpow (lt_trans zero_lt_one hq)
  have hcont_g : Continuous (fun z : ℝ ↦ q * |z| ^ (q - 2) * z) :=
    ((continuous_const (y := q)).mul (continuous_abs_rpow_sub_two_mul hq)).congr fun z ↦ by
      simp only [Pi.mul_apply]; ring
  refine hasDerivAt_of_hasDerivAt_of_ne' (x := (0 : ℝ)) (fun z hz ↦ ?_)
    hcont_f.continuousAt hcont_g.continuousAt r
  rcases lt_or_gt_of_ne hz with hz_neg | hz_pos
  · have hderiv : HasDerivAt (fun w : ℝ ↦ (-w) ^ q) (q * |z| ^ (q - 2) * z) z := by
      have h1 := (Real.hasDerivAt_rpow_const (x := -z) (p := q)
        (Or.inl (neg_pos.mpr hz_neg).ne')).comp z (hasDerivAt_id z).neg
      refine h1.congr_deriv ?_
      have hzp : 0 < -z := neg_pos.mpr hz_neg
      rw [abs_of_neg hz_neg, show q - 1 = (q - 2) + 1 by ring, Real.rpow_add hzp,
        Real.rpow_one]
      ring
    refine hderiv.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hz_neg] with w hw
    rw [abs_of_neg hw]
  · have hderiv : HasDerivAt (fun w : ℝ ↦ w ^ q) (q * |z| ^ (q - 2) * z) z := by
      have h1 := Real.hasDerivAt_rpow_const (x := z) (p := q) (Or.inl hz_pos.ne')
      refine h1.congr_deriv ?_
      rw [abs_of_pos hz_pos, show q - 1 = (q - 2) + 1 by ring, Real.rpow_add hz_pos,
        Real.rpow_one]
      ring
    refine hderiv.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hz_pos] with w hw
    rw [abs_of_pos hw]

private lemma abs_le_of_Ioo_of_continuousOn {a M : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Set.Icc (-a) a)) (hbd : ∀ y ∈ Set.Ioo (-a) a, |ψ y| ≤ M) :
    ∀ y ∈ Set.Icc (-a) a, |ψ y| ≤ M := fun y hy ↦ by
  have himg := (closure_Ioo (by linarith : -a ≠ a) ▸ hψ.abs :
    ContinuousOn (fun z ↦ |ψ z|) (closure (Set.Ioo (-a) a))).image_closure
  rw [closure_Ioo (by linarith : -a ≠ a)] at himg
  exact (isClosed_Iic.closure_subset_iff.mpr (Set.image_subset_iff.mpr fun z hz ↦
    by simpa using hbd z hz)) (himg ⟨y, hy, rfl⟩)

private lemma continuousOn_slice {a T₀ : ℝ} {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀))
    (s : ℝ) (hs : s ∈ Set.Icc 0 T₀) : ContinuousOn (fun y ↦ G y s) (Set.Icc (-a) a) :=
  hG.comp (continuousOn_id.prodMk continuousOn_const) fun _ hy ↦ ⟨hy, hs⟩

private lemma derivWithin_Icc_eq_deriv {a : ℝ} {φ : ℝ → ℝ} {x : ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hx : x ∈ Set.Ioo (-a) a) :
    derivWithin φ (Set.Icc (-a) a) x = deriv φ x :=
  (hφ.hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc (by linarith [hx.1, hx.2]) x (Ioo_subset_Icc_self hx))).trans rfl

private lemma iteratedDerivWithin_eq_iteratedDeriv_Ioo {a : ℝ} {n m : ℕ} {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ n φ (Set.Icc (-a) a)) (hm : m ≤ n) {x : ℝ} (hx : x ∈ Set.Ioo (-a) a) :
    iteratedDerivWithin m φ (Set.Icc (-a) a) x = iteratedDeriv m φ x := by
  have ha : -a < a := by linarith [hx.1, hx.2]
  have hca : ContDiffAt ℝ m φ x :=
    (hφ.contDiffAt (Icc_mem_nhds hx.1 hx.2)).of_le (by exact_mod_cast hm)
  exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ha) hca (Ioo_subset_Icc_self hx)

private lemma contDiff_dirichletHeatSemigroup {a r : ℝ} (ha : 0 < a) (hr : 0 < r) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc (-a) a)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ dirichletHeatSemigroup a r φ z) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -a) (b := a)).exists_bound_of_continuousOn hφ
  simp only [Real.norm_eq_abs] at hM
  have heq : (fun z ↦ dirichletHeatSemigroup a r φ z) =
      TauCeti.heatKernel r ⋆ oddPeriodicExt a φ :=
    funext fun z ↦ dirichletHeatSemigroup_eq_heatKernel_conv ha hr hφ z
  rw [heq]
  exact TauCeti.contDiff_heatKernel_convolution (E := ℝ) (M := M) hr
    (ae_of_all _ fun y ↦ Real.norm_eq_abs _ ▸ abs_oddPeriodicExt_le ha hM y)

end CalculusAndSemigroupHelpers

section Proposition7

/-- **Appendix A Proposition A.1, part (i) (`\label{prop:reg}`, `Num14.tex` lines 1028–1040,
proof lines 1050–1067)**: let $\Omega = (-a, a)$ ($a > 0$), $T_0 > 0$, $p, q > 1$, $\beta \in
\mathbb{R}$, and suppose $u$ is a classical solution of Eq. (61) (`\eqref{eq:p}`)
$u_t = u_{xx} + |u|^{p - 1} u + \beta |u_x|^q$ on $(-a, a) \times (0, T_0)$ with Dirichlet boundary
condition $u(\pm a, t) = 0$. Assuming $\|u_0\|_{\mathcal{C}^2([-a, a])} \le C_0$ and
$\|u\|_{\mathcal{C}([-a, a] \times [0, T_0])} + \|u_x\|_{\mathcal{C}([-a, a] \times [0, T_0])}
\le C_u$, there exists $C > 0$ depending only on $(a, T_0, p, q, \beta, C_0, C_u)$ such that
$$\|u_{xx}(t)\|_{L^\infty(-a, a)} + \|u_t(t)\|_{L^\infty(-a, a)} \le C
  \qquad \forall t \in [0, T_0].$$ -/
theorem proposition_7_parabolic_regularity_part1 {a T₀ p q β C₀ Cu : ℝ}
    (ha : 0 < a) (hT₀ : 0 < T₀) (hp : 1 < p) (hq : 1 < q)
    (hC₀ : 0 ≤ C₀) (hCu : 0 ≤ Cu) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {u u_t : ℝ → ℝ → ℝ},
        (∀ t ∈ Set.Icc 0 T₀, u (-a) t = 0 ∧ u a t = 0) →
        (∀ t ∈ Set.Icc 0 T₀, ∀ x ∈ Set.Ioo (-a) a,
          u_t x t = iteratedDeriv 2 (fun y ↦ u y t) x +
            |u x t| ^ (p - 1) * u x t + β * |deriv (fun y ↦ u y t) x| ^ q) →
        (∀ t ∈ Set.Icc 0 T₀, ContDiffOn ℝ 2 (fun y ↦ u y t) (Set.Icc (-a) a)) →
        (∀ x ∈ Set.Ioo (-a) a, ∀ t ∈ Set.Ioo 0 T₀,
          HasDerivAt (fun s ↦ u x s) (u_t x t) t) →
        ContinuousOn (Function.uncurry u) (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀) →
        ContinuousOn (Function.uncurry fun y s ↦
            derivWithin (fun z ↦ u z s) (Set.Icc (-a) a) y)
          (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀) →
        ContinuousOn (Function.uncurry fun y s ↦
            iteratedDerivWithin 2 (fun z ↦ u z s) (Set.Icc (-a) a) y)
          (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀) →
        ContinuousOn (Function.uncurry u_t) (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀) →
        (∀ x ∈ Set.Icc (-a) a,
          |iteratedDerivWithin 2 (fun y ↦ u y 0) (Set.Icc (-a) a) x| ≤ C₀) →
        (∀ t ∈ Set.Icc 0 T₀, ∀ x ∈ Set.Icc (-a) a,
          |u x t| + |derivWithin (fun y ↦ u y t) (Set.Icc (-a) a) x| ≤ Cu) →
        ∀ t ∈ Set.Icc 0 T₀, ∀ x ∈ Set.Ioo (-a) a,
          |iteratedDeriv 2 (fun y ↦ u y t) x| + |u_t x t| ≤ C := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hud := uniqueDiffOn_Icc (by linarith : -a < a)
  obtain ⟨C_grad, hCg_pos, hCg_bd⟩ := dirichletHeatSemigroupGrad_sup_le
  let M_Gbd : ℝ := Cu ^ p + |β| * Cu ^ q
  let A₁ : ℝ := C₀ + 2 * M_Gbd + 2 * Real.sqrt T₀ * (C_grad * (p * Cu ^ p + M_Gbd / a))
  let B₁ : ℝ := C_grad * (q * |β| * Cu ^ (q - 1))
  have hM_Gbd_nn : 0 ≤ M_Gbd := by positivity
  have hA₁_nn : 0 ≤ A₁ := by positivity
  have hB₁_nn : 0 ≤ B₁ := by positivity
  obtain ⟨M_h, hM_h_nn, hM_h_all⟩ := singular_volterra_gronwall hT₀ hA₁_nn hB₁_nn
  refine ⟨2 * M_h + Cu ^ p + |β| * Cu ^ q + 1, by positivity,
    fun {u u_t} hbdry hpde hu_c2 hu_dt hu_cont hux_cont huxx_cont hut_cont hu0_c2 hu_bd ↦ ?_⟩
  let u_x : ℝ → ℝ → ℝ := fun y s ↦ derivWithin (fun z ↦ u z s) (Set.Icc (-a) a) y
  let u_xx : ℝ → ℝ → ℝ := fun y s ↦ iteratedDerivWithin 2 (fun z ↦ u z s) (Set.Icc (-a) a) y
  have hux_eq : ∀ s ∈ Set.Icc 0 T₀, ∀ y ∈ Set.Ioo (-a) a,
      u_x y s = deriv (fun z ↦ u z s) y := fun s hs y hy ↦ by
    have hd := (hu_c2 s hs).contDiffAt (Icc_mem_nhds hy.1 hy.2) |>.differentiableAt
      (by norm_num)
    exact derivWithin_Icc_eq_deriv hd hy
  have huxx_eq : ∀ s ∈ Set.Icc 0 T₀, ∀ y ∈ Set.Ioo (-a) a,
      u_xx y s = iteratedDeriv 2 (fun z ↦ u z s) y := fun s hs y hy ↦
    iteratedDerivWithin_eq_iteratedDeriv_Ioo (hu_c2 s hs) le_rfl hy
  let G : ℝ → ℝ → ℝ := fun y s ↦ |u y s| ^ (p - 1) * u y s + β * |u_x y s| ^ q
  let G_y : ℝ → ℝ → ℝ := fun y s ↦
    p * |u y s| ^ (p - 1) * u_x y s + β * q * |u_x y s| ^ (q - 2) * u_x y s * u_xx y s
  have hG_cont : ContinuousOn (Function.uncurry G) (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀) := by
    have h1 : ContinuousOn (fun p0 : ℝ × ℝ ↦ |u p0.1 p0.2| ^ (p - 1) * u p0.1 p0.2)
        (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀) :=
      ((continuous_abs_rpow (sub_pos.mpr hp)).mul continuous_id).comp_continuousOn hu_cont
    have h2 : ContinuousOn (fun p0 : ℝ × ℝ ↦ β * |u_x p0.1 p0.2| ^ q)
        (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀) :=
      continuousOn_const.mul ((continuous_abs_rpow hq_pos).comp_continuousOn hux_cont)
    exact h1.add h2
  have hGy_cont : ContinuousOn (Function.uncurry G_y) (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀) := by
    have h1 : ContinuousOn (fun p0 : ℝ × ℝ ↦ p * |u p0.1 p0.2| ^ (p - 1) * u_x p0.1 p0.2)
        (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀) :=
      (continuousOn_const.mul ((continuous_abs_rpow (sub_pos.mpr hp)).comp_continuousOn
        hu_cont)).mul hux_cont
    have h2 : ContinuousOn (fun p0 : ℝ × ℝ ↦
        β * q * (|u_x p0.1 p0.2| ^ (q - 2) * u_x p0.1 p0.2) * u_xx p0.1 p0.2)
        (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀) :=
      (continuousOn_const.mul ((continuous_abs_rpow_sub_two_mul hq).comp_continuousOn
        hux_cont)).mul huxx_cont
    exact (h1.add h2).congr fun p0 _ ↦ by
      dsimp only [Function.uncurry, G_y, Pi.add_apply]; ring
  have hG_deriv : ∀ s ∈ Set.Icc 0 T₀, ∀ y ∈ Set.Icc (-a) a,
      HasDerivWithinAt (fun z ↦ G z s) (G_y y s) (Set.Icc (-a) a) y := by
    intro s hs y hy
    have hdu : HasDerivWithinAt (fun z ↦ u z s) (u_x y s) (Set.Icc (-a) a) y :=
      ((hu_c2 s hs).differentiableOn (by norm_num) y hy).hasDerivWithinAt
    have hdux : HasDerivWithinAt (fun z ↦ u_x z s) (u_xx y s) (Set.Icc (-a) a) y := by
      have hd1 : DifferentiableOn ℝ (iteratedDerivWithin 1 (fun z ↦ u z s) (Set.Icc (-a) a))
          (Set.Icc (-a) a) :=
        (hu_c2 s hs).differentiableOn_iteratedDerivWithin (by norm_num) hud
      have hd1' : DifferentiableWithinAt ℝ (fun z ↦ u_x z s) (Set.Icc (-a) a) y := by
        simpa only [iteratedDerivWithin_one] using hd1 y hy
      have hdv : derivWithin (fun z ↦ u_x z s) (Set.Icc (-a) a) y = u_xx y s := by
        change derivWithin (derivWithin (fun z ↦ u z s) (Set.Icc (-a) a)) (Set.Icc (-a) a) y =
          iteratedDerivWithin 2 (fun z ↦ u z s) (Set.Icc (-a) a) y
        rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
      exact hdv ▸ hd1'.hasDerivWithinAt
    have hd_t1 : HasDerivWithinAt (fun z ↦ |u z s| ^ (p - 1) * u z s)
        (p * |u y s| ^ (p - 1) * u_x y s) (Set.Icc (-a) a) y := by
      simpa only [Function.comp_def] using
        (hasDerivAt_abs_rpow_mul hp (u y s)).comp_hasDerivWithinAt y hdu
    have hd_t2 : HasDerivWithinAt (fun z ↦ β * |u_x z s| ^ q)
        (β * (q * |u_x y s| ^ (q - 2) * u_x y s * u_xx y s)) (Set.Icc (-a) a) y := by
      simpa only [Function.comp_def] using
        ((hasDerivAt_abs_rpow hq (u_x y s)).comp_hasDerivWithinAt y hdux).const_mul β
    exact (hd_t1.add hd_t2).congr_deriv (by dsimp only [G_y]; ring)
  have hduh : ∀ t ∈ Set.Icc 0 T₀, ∀ x ∈ Set.Ioo (-a) a,
      u x t = dirichletHeatSemigroup a t (fun y ↦ u y 0) x +
        ∫ s in (0 : ℝ)..t, dirichletHeatSemigroup a (t - s) (fun y ↦ G y s) x :=
    duhamel_formula_of_dirichlet ha hu_cont (fun s hs ↦ (hbdry s hs).1)
      (fun s hs ↦ (hbdry s hs).2) (fun s hs ↦ hu_c2 s (Ioo_subset_Icc_self hs)) hu_dt
      hut_cont hG_cont fun s hs y hy ↦ by
        have hs_cc := Ioo_subset_Icc_self hs
        rw [hpde s hs_cc y hy]
        dsimp only [G]
        rw [hux_eq s hs_cc y hy]
        ring
  let H : ℝ → ℝ := fun t ↦ sSup (Set.image (fun x ↦ |u_xx x t|) (Set.Ioo (-a) a))
  have hH_cont : ContinuousOn H (Set.Icc 0 T₀) :=
    continuousOn_sSup_abs_of_continuousOn_prod ha huxx_cont
  have hH_bdd : ∀ t ∈ Set.Icc 0 T₀,
      BddAbove (Set.image (fun x ↦ |u_xx x t|) (Set.Ioo (-a) a)) := fun t ht ↦
    bddAbove_image_abs_of_continuousOn (continuousOn_slice huxx_cont t ht)
  have hne_oo : (Set.Ioo (-a) a).Nonempty := ⟨0, by linarith, by linarith⟩
  have hH_nn : ∀ t ∈ Set.Icc 0 T₀, 0 ≤ H t := fun t ht ↦
    (abs_nonneg _).trans (le_csSup (hH_bdd t ht) ⟨0, ⟨by linarith, by linarith⟩, rfl⟩)
  have hH_cc_le : ∀ t ∈ Set.Icc 0 T₀, ∀ y ∈ Set.Icc (-a) a, |u_xx y t| ≤ H t := fun t ht y hy ↦
    abs_le_of_Ioo_of_continuousOn ha (continuousOn_slice huxx_cont t ht)
      (fun z hz ↦ le_csSup (hH_bdd t ht) ⟨z, hz, rfl⟩) y hy
  have hH_int_T0 : IntervalIntegrable H volume 0 T₀ :=
    (hH_cont.mono (by rw [uIcc_of_le hT₀.le])).intervalIntegrable
  have hu_ab_pow : ∀ {r : ℝ}, |r| ≤ Cu → |r| ^ (p - 1) * |r| ≤ Cu ^ p := fun {r} hr ↦ by
    by_cases hr0 : r = 0
    · simp [hr0, Real.rpow_nonneg hCu]
    · have hr_pos : 0 < |r| := abs_pos.mpr hr0
      have heq : |r| ^ (p - 1) * |r| = |r| ^ p := by
        nth_rw 2 [← Real.rpow_one |r|]; rw [← Real.rpow_add hr_pos]; congr 1; ring
      rw [heq]; exact Real.rpow_le_rpow (abs_nonneg _) hr hp_pos.le
  have hux_q_pow : ∀ {r : ℝ}, |r| ≤ Cu → |r| ^ (q - 2) * |r| ≤ Cu ^ (q - 1) :=
      fun {r} hr ↦ by
    by_cases hr0 : r = 0
    · simp [hr0, Real.rpow_nonneg hCu]
    · have hr_pos : 0 < |r| := abs_pos.mpr hr0
      have heq : |r| ^ (q - 2) * |r| = |r| ^ (q - 1) := by
        nth_rw 2 [← Real.rpow_one |r|]; rw [← Real.rpow_add hr_pos]; congr 1; ring
      rw [heq]; exact Real.rpow_le_rpow (abs_nonneg _) hr (sub_nonneg.mpr hq.le)
  have hG_sup_bd : ∀ s ∈ Set.Icc 0 T₀, ∀ y ∈ Set.Icc (-a) a, |G y s| ≤ M_Gbd := by
    intro s hs y hy
    have huy : |u y s| ≤ Cu := by linarith [hu_bd s hs y hy, abs_nonneg (u_x y s)]
    have huxy : |u_x y s| ≤ Cu := by linarith [hu_bd s hs y hy, abs_nonneg (u y s)]
    have ht1 : |(|u y s| ^ (p - 1) * u y s)| ≤ Cu ^ p := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact hu_ab_pow huy
    have ht2 : |β * |u_x y s| ^ q| ≤ |β| * Cu ^ q := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) huxy hq_pos.le) (abs_nonneg β)
    exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
  have hH_ineq : ∀ t ∈ Set.Icc 0 T₀,
      H t ≤ A₁ + B₁ * ∫ s in (0 : ℝ)..t, H s / Real.sqrt (t - s) := by
    intro t ht
    dsimp [H]
    refine csSup_le (hne_oo.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have h0 := hu0_c2 x (Ioo_subset_Icc_self hx)
      have h_rhs_nn : 0 ≤ 2 * M_Gbd + 2 * Real.sqrt T₀ * (C_grad * (p * Cu ^ p + M_Gbd / a)) +
          B₁ * ∫ s in (0 : (ℝ))..0, H s / Real.sqrt (0 - s) := by
        rw [intervalIntegral.integral_same, mul_zero, add_zero]; positivity
      dsimp only [A₁] at h_rhs_nn ⊢
      linarith
    · rw [huxx_eq t ht x hx]
      have h_eq_oo : Set.EqOn (fun z ↦ u z t)
          (fun z ↦ dirichletHeatSemigroup a t (fun y ↦ u y 0) z +
            ∫ s in (0 : ℝ)..t, dirichletHeatSemigroup a (t - s) (fun y ↦ G y s) z)
          (Set.Ioo (-a) a) := fun z hz ↦ hduh t ht z hz
      have hcd0 := contDiff_dirichletHeatSemigroup ha ht_pos
        (continuousOn_slice hu_cont 0 ⟨le_rfl, hT₀.le⟩)
      have hd1_oo : ∀ z ∈ Set.Ioo (-a) a,
          deriv (fun w ↦ u w t) z =
            deriv (fun w ↦ dirichletHeatSemigroup a t (fun y ↦ u y 0) w) z +
              ∫ s in (0 : ℝ)..t,
                deriv (fun w ↦ dirichletHeatSemigroup a (t - s) (fun y ↦ G y s) w) z := by
        intro z hz
        have hhd_int := (hasDerivAt_integral_dirichletHeatSemigroup ha ht_pos ht.2 hG_cont hz).2
        have hhd_0 := (hcd0.differentiable (by simp) z).hasDerivAt
        have hhd_sum := hhd_0.add hhd_int
        have h_ev : (fun w ↦ u w t) =ᶠ[𝓝 z] fun w ↦
            dirichletHeatSemigroup a t (fun y ↦ u y 0) w +
              ∫ s in (0 : ℝ)..t, dirichletHeatSemigroup a (t - s) (fun y ↦ G y s) w :=
          Filter.eventually_of_mem (Ioo_mem_nhds hz.1 hz.2) h_eq_oo
        rw [h_ev.deriv_eq]
        exact hhd_sum.deriv
      have hd2_x : iteratedDeriv 2 (fun y ↦ u y t) x =
          dirichletHeatSemigroup a t (fun y ↦ u_xx y 0) x +
            ∫ s in (0 : ℝ)..t, iteratedDeriv 2
              (fun z ↦ dirichletHeatSemigroup a (t - s) (fun y ↦ G y s) z) x := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        have h_ev : deriv (fun w ↦ u w t) =ᶠ[𝓝 x] fun w ↦
            deriv (fun z ↦ dirichletHeatSemigroup a t (fun y ↦ u y 0) z) w +
              ∫ s in (0 : ℝ)..t,
                deriv (fun z ↦ dirichletHeatSemigroup a (t - s) (fun y ↦ G y s) z) w :=
          Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) hd1_oo
        rw [h_ev.deriv_eq]
        have hhd_0 : HasDerivAt (deriv (fun z ↦ dirichletHeatSemigroup a t (fun y ↦ u y 0) z))
            (iteratedDeriv 2 (fun z ↦ dirichletHeatSemigroup a t (fun y ↦ u y 0) z) x) x := by
          have hd := (by simpa only [iteratedDeriv_one] using
            hcd0.differentiable_iteratedDeriv 1 (by simp) :
            Differentiable ℝ (deriv (fun z ↦ dirichletHeatSemigroup a t (fun y ↦ u y 0) z)))
          rw [iteratedDeriv_succ, iteratedDeriv_one]
          exact (hd x).hasDerivAt
        have hhd_int := (hasDerivAt_integral_deriv_dirichletHeatSemigroup ha ht_pos ht.2 hG_cont
          hGy_cont hG_deriv hx).2.2.2.2
        have hinit_eq : iteratedDeriv 2 (fun z ↦ dirichletHeatSemigroup a t (fun y ↦ u y 0) z) x =
            dirichletHeatSemigroup a t (fun y ↦ u_xx y 0) x := by
          rw [iteratedDeriv_two_dirichletHeatSemigroup_eq ha ht_pos
            (hu_c2 0 ⟨le_rfl, hT₀.le⟩) (hbdry 0 ⟨le_rfl, hT₀.le⟩).1
            (hbdry 0 ⟨le_rfl, hT₀.le⟩).2 x]
          exact dirichletHeatSemigroup_congr_Ioo ha ht_pos
            (fun y hy ↦ (huxx_eq 0 ⟨le_rfl, hT₀.le⟩ y hy).symm) x
        rw [← hinit_eq]
        exact (hhd_0.add hhd_int).deriv
      rw [hd2_x]
      have hinit_bd : |dirichletHeatSemigroup a t (fun y ↦ u_xx y 0) x| ≤ C₀ :=
        dirichletHeatSemigroup_sup_le ha ht.1 hC₀
          (continuousOn_slice huxx_cont 0 ⟨le_rfl, hT₀.le⟩) hu0_c2 hx
      obtain ⟨hI_all, hI_grad, hI_M, hI_P, _⟩ :=
        hasDerivAt_integral_deriv_dirichletHeatSemigroup ha ht_pos ht.2 hG_cont hGy_cont hG_deriv hx
      let ellMinus : ℝ → ℝ := fun y ↦ (a + (-1) * y) / (2 * a)
      let ellPlus : ℝ → ℝ := fun y ↦ (a + 1 * y) / (2 * a)
      let GTilde_y : ℝ → ℝ → ℝ := fun y s ↦ G_y y s - (G a s - G (-a) s) / (2 * a)
      have hae_ne : ∀ᵐ s ∂volume, s ≠ t := ae_iff.mpr (by simp)
      have hsplit_int : ∫ s in (0 : ℝ)..t, iteratedDeriv 2
            (fun z ↦ dirichletHeatSemigroup a (t - s) (fun y ↦ G y s) z) x =
          (∫ s in (0 : ℝ)..t,
              dirichletHeatSemigroupGrad a (t - s) (fun y ↦ GTilde_y y s) x) +
            (∫ s in (0 : ℝ)..t, G (-a) s * iteratedDeriv 2
              (fun z ↦ dirichletHeatSemigroup a (t - s) ellMinus z) x) +
            (∫ s in (0 : ℝ)..t, G a s * iteratedDeriv 2
              (fun z ↦ dirichletHeatSemigroup a (t - s) ellPlus z) x) := by
        rw [← intervalIntegral.integral_add hI_grad hI_M,
          ← intervalIntegral.integral_add (hI_grad.add hI_M) hI_P]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hae_ne] with s hst hs
        rw [uIoc_of_le ht.1] at hs
        have hts : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
        have hsT : s ∈ Set.Icc 0 T₀ := ⟨hs.1.le, hs.2.trans ht.2⟩
        exact iteratedDeriv_two_dirichletHeatSemigroup_decomp ha hts (hG_deriv s hsT)
          (continuousOn_slice hGy_cont s hsT) x
      have h_bd_M : |∫ s in (0 : ℝ)..t, G (-a) s * iteratedDeriv 2
            (fun z ↦ dirichletHeatSemigroup a (t - s) ellMinus z) x| ≤ M_Gbd := by
        obtain ⟨hker_int, hker_le⟩ :=
          integral_abs_iteratedDeriv_two_dirichletHeatSemigroup_affine_le ha ht_pos (Or.inr rfl) hx
        calc
          |∫ s in (0 : ℝ)..t, G (-a) s * iteratedDeriv 2
              (fun z ↦ dirichletHeatSemigroup a (t - s) ellMinus z) x|
            ≤ ∫ s in (0 : ℝ)..t, |G (-a) s * iteratedDeriv 2
                (fun z ↦ dirichletHeatSemigroup a (t - s) ellMinus z) x| :=
              intervalIntegral.abs_integral_le_integral_abs ht.1
          _ ≤ ∫ s in (0 : ℝ)..t, M_Gbd * |iteratedDeriv 2
                (fun z ↦ dirichletHeatSemigroup a (t - s) ellMinus z) x| := by
              refine intervalIntegral.integral_mono_on ht.1 hI_M.abs (hker_int.const_mul M_Gbd)
                fun s hs ↦ ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right
                (hG_sup_bd s ⟨hs.1, hs.2.trans ht.2⟩ (-a) ⟨le_rfl, by linarith⟩) (abs_nonneg _)
          _ = M_Gbd * ∫ s in (0 : ℝ)..t, |iteratedDeriv 2
                (fun z ↦ dirichletHeatSemigroup a (t - s) ellMinus z) x| :=
              intervalIntegral.integral_const_mul _ _
          _ ≤ M_Gbd * 1 := mul_le_mul_of_nonneg_left hker_le hM_Gbd_nn
          _ = M_Gbd := mul_one _
      have h_bd_P : |∫ s in (0 : ℝ)..t, G a s * iteratedDeriv 2
            (fun z ↦ dirichletHeatSemigroup a (t - s) ellPlus z) x| ≤ M_Gbd := by
        obtain ⟨hker_int, hker_le⟩ :=
          integral_abs_iteratedDeriv_two_dirichletHeatSemigroup_affine_le ha ht_pos (Or.inl rfl) hx
        calc
          |∫ s in (0 : ℝ)..t, G a s * iteratedDeriv 2
              (fun z ↦ dirichletHeatSemigroup a (t - s) ellPlus z) x|
            ≤ ∫ s in (0 : ℝ)..t, |G a s * iteratedDeriv 2
                (fun z ↦ dirichletHeatSemigroup a (t - s) ellPlus z) x| :=
              intervalIntegral.abs_integral_le_integral_abs ht.1
          _ ≤ ∫ s in (0 : ℝ)..t, M_Gbd * |iteratedDeriv 2
                (fun z ↦ dirichletHeatSemigroup a (t - s) ellPlus z) x| := by
              refine intervalIntegral.integral_mono_on ht.1 hI_P.abs (hker_int.const_mul M_Gbd)
                fun s hs ↦ ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right
                (hG_sup_bd s ⟨hs.1, hs.2.trans ht.2⟩ a ⟨by linarith, le_rfl⟩) (abs_nonneg _)
          _ = M_Gbd * ∫ s in (0 : ℝ)..t, |iteratedDeriv 2
                (fun z ↦ dirichletHeatSemigroup a (t - s) ellPlus z) x| :=
              intervalIntegral.integral_const_mul _ _
          _ ≤ M_Gbd * 1 := mul_le_mul_of_nonneg_left hker_le hM_Gbd_nn
          _ = M_Gbd := mul_one _
      have hGT_cont : ContinuousOn (Function.uncurry GTilde_y)
          (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀) := by
        have hGa : ContinuousOn (fun p0 : ℝ × ℝ ↦ G a p0.2) (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀) :=
          hG_cont.comp (continuousOn_const.prodMk continuousOn_snd) fun _ hp0 ↦
            ⟨⟨by linarith, le_rfl⟩, hp0.2⟩
        have hGna : ContinuousOn (fun p0 : ℝ × ℝ ↦ G (-a) p0.2)
            (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀) :=
          hG_cont.comp (continuousOn_const.prodMk continuousOn_snd) fun _ hp0 ↦
            ⟨⟨le_rfl, by linarith⟩, hp0.2⟩
        exact hGy_cont.sub ((hGa.sub hGna).div_const _)
      obtain ⟨MH, hMH⟩ :=
        (isCompact_Icc (a := (0 : ℝ)) (b := T₀)).exists_bound_of_continuousOn hH_cont
      simp only [Real.norm_eq_abs] at hMH
      have hH_meas : AEStronglyMeasurable H (volume.restrict (Set.Ioc 0 t)) := by
        have hm := (hH_int_T0.mono_set
          (uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ht.1 ht.2))).aestronglyMeasurable
        simpa [uIoc_of_le ht.1] using hm
      have hH_sub_int : IntervalIntegrable (fun s ↦ H s / Real.sqrt (t - s)) volume 0 t :=
        MeasureTheory.intervalIntegrable_div_sqrt_sub_of_bounded ht.1 (B := max MH 0) hH_meas
          (fun s hs ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hH_nn s ⟨hs.1.le, hs.2.trans ht.2⟩)]
            exact ((abs_le.mp (hMH s ⟨hs.1.le, hs.2.trans ht.2⟩)).2).trans (le_max_left _ _))
      let C_c := C_grad * (p * Cu ^ p + M_Gbd / a)
      have hC_c_nn : 0 ≤ C_c := by positivity
      have hrhs_int : IntervalIntegrable
          (fun s ↦ C_c / Real.sqrt (t - s) + B₁ * (H s / Real.sqrt (t - s))) volume 0 t :=
        (((MeasureTheory.intervalIntegrable_inv_sqrt_sub ht.1).const_mul C_c).congr
          fun _ _ ↦ by ring).add (hH_sub_int.const_mul B₁)
      have hpt_grad : ∀ᵐ s ∂volume, s ∈ Set.Ioc 0 t →
          |dirichletHeatSemigroupGrad a (t - s) (fun y ↦ GTilde_y y s) x| ≤
            C_c / Real.sqrt (t - s) + B₁ * (H s / Real.sqrt (t - s)) := by
        filter_upwards [hae_ne] with s hst hs
        have hts : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
        have hsT : s ∈ Set.Icc 0 T₀ := ⟨hs.1.le, hs.2.trans ht.2⟩
        have hHs : 0 ≤ H s := hH_nn s hsT
        have hGT_bd : ∀ y ∈ Set.Icc (-a) a,
            |GTilde_y y s| ≤ p * Cu ^ p + M_Gbd / a + q * |β| * Cu ^ (q - 1) * H s := by
          intro y hy
          have huy : |u y s| ≤ Cu := by linarith [hu_bd s hsT y hy, abs_nonneg (u_x y s)]
          have huxy : |u_x y s| ≤ Cu := by linarith [hu_bd s hsT y hy, abs_nonneg (u y s)]
          have hhy : |u_xx y s| ≤ H s := hH_cc_le s hsT y hy
          have ht1 : |p * |u y s| ^ (p - 1) * u_x y s| ≤ p * Cu ^ p := by
            rw [abs_mul, abs_mul, abs_of_pos hp_pos,
              abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
            have h1 : |u y s| ^ (p - 1) ≤ Cu ^ (p - 1) :=
              Real.rpow_le_rpow (abs_nonneg _) huy (sub_nonneg.mpr hp.le)
            have h2 := mul_le_mul (mul_le_mul_of_nonneg_left h1 hp_pos.le) huxy
              (abs_nonneg _) (by positivity)
            by_cases hCu0 : Cu = 0
            · subst hCu0
              simp only [Real.zero_rpow (sub_pos.mpr hp).ne', Real.zero_rpow hp_pos.ne',
                mul_zero] at h2 ⊢
              exact h2
            · have hCu_pos : 0 < Cu := lt_of_le_of_ne hCu (Ne.symm hCu0)
              have hpow : Cu ^ (p - 1) * Cu = Cu ^ p := by
                nth_rw 2 [← Real.rpow_one Cu]; rw [← Real.rpow_add hCu_pos]; congr 1; ring
              calc
                p * |u y s| ^ (p - 1) * |u_x y s| ≤ p * Cu ^ (p - 1) * Cu := h2
                _ = p * (Cu ^ (p - 1) * Cu) := by ring
                _ = p * Cu ^ p := by rw [hpow]
          have ht2 : |β * q * |u_x y s| ^ (q - 2) * u_x y s * u_xx y s| ≤
              q * |β| * Cu ^ (q - 1) * H s := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hq_pos,
              abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
            calc
              |β| * q * |u_x y s| ^ (q - 2) * |u_x y s| * |u_xx y s|
                = q * |β| * (|u_x y s| ^ (q - 2) * |u_x y s|) * |u_xx y s| := by ring
              _ ≤ q * |β| * Cu ^ (q - 1) * H s :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (hux_q_pow huxy) (by positivity))
                    hhy (abs_nonneg _) (by positivity)
          have hbd_bnd : |(G a s - G (-a) s) / (2 * a)| ≤ M_Gbd / a := by
            rw [abs_div, abs_of_pos (by positivity : 0 < 2 * a),
              div_le_div_iff₀ (by positivity) ha]
            have ha1 := hG_sup_bd s hsT a ⟨by linarith, le_rfl⟩
            have ha2 := hG_sup_bd s hsT (-a) ⟨le_rfl, by linarith⟩
            nlinarith [abs_sub (G a s) (G (-a) s)]
          have hGy_bd : |G_y y s| ≤ p * Cu ^ p + q * |β| * Cu ^ (q - 1) * H s :=
            (abs_add_le _ _).trans (add_le_add ht1 ht2)
          exact ((abs_sub _ _).trans (add_le_add hGy_bd hbd_bnd)).trans_eq (by ring)
        have hM_nn : 0 ≤ p * Cu ^ p + M_Gbd / a + q * |β| * Cu ^ (q - 1) * H s := by
          have : 0 ≤ q - 1 := sub_nonneg.mpr hq.le
          positivity
        have hsg := hCg_bd ha hts hM_nn (continuousOn_slice hGT_cont s hsT) hGT_bd x hx
        exact hsg.trans_eq (by dsimp [C_c, B₁]; ring)
      have h_grad_int : |∫ s in (0 : ℝ)..t,
            dirichletHeatSemigroupGrad a (t - s) (fun y ↦ GTilde_y y s) x| ≤
          2 * Real.sqrt T₀ * C_c + B₁ * ∫ s in (0 : ℝ)..t, H s / Real.sqrt (t - s) := by
        have hmono : ∫ s in (0 : ℝ)..t,
              |dirichletHeatSemigroupGrad a (t - s) (fun y ↦ GTilde_y y s) x| ≤
            ∫ s in (0 : ℝ)..t, (C_c / Real.sqrt (t - s) + B₁ * (H s / Real.sqrt (t - s))) := by
          rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
          exact setIntegral_mono_ae_restrict hI_grad.abs.1 hrhs_int.1
            ((ae_restrict_iff' measurableSet_Ioc).mpr hpt_grad)
        have hsplit : ∫ s in (0 : ℝ)..t,
              (C_c / Real.sqrt (t - s) + B₁ * (H s / Real.sqrt (t - s))) =
            (C_c * ∫ s in (0 : ℝ)..t, (Real.sqrt (t - s))⁻¹) +
              B₁ * ∫ s in (0 : ℝ)..t, H s / Real.sqrt (t - s) := by
          have h1 : IntervalIntegrable (fun s ↦ C_c / Real.sqrt (t - s)) volume 0 t :=
            ((MeasureTheory.intervalIntegrable_inv_sqrt_sub ht.1).const_mul C_c).congr
              fun _ _ ↦ by ring
          have h1_eq : ∫ s in (0 : ℝ)..t, C_c / Real.sqrt (t - s) =
              C_c * ∫ s in (0 : ℝ)..t, (Real.sqrt (t - s))⁻¹ := by
            rw [← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr fun _ _ ↦ by ring
          rw [intervalIntegral.integral_add h1 (hH_sub_int.const_mul B₁), h1_eq,
            intervalIntegral.integral_const_mul]
        have h_inv_sqrt : ∫ s in (0 : ℝ)..t, (Real.sqrt (t - s))⁻¹ ≤ 2 * Real.sqrt T₀ :=
          integral_inv_sqrt_sub_le ht.1 ht.2
        have habs_int := intervalIntegral.abs_integral_le_integral_abs (μ := volume) ht.1
          (f := fun s ↦ dirichletHeatSemigroupGrad a (t - s) (fun y ↦ GTilde_y y s) x)
        have hmul_le := mul_le_mul_of_nonneg_left h_inv_sqrt hC_c_nn
        have hcomm : C_c * (2 * Real.sqrt T₀) = 2 * Real.sqrt T₀ * C_c := mul_comm _ _
        linarith only [habs_int, hmono, hsplit, hmul_le, hcomm]
      rw [hsplit_int]
      have ha1 := abs_add_le (dirichletHeatSemigroup a t (fun y ↦ u_xx y 0) x)
        ((∫ s in (0 : ℝ)..t, dirichletHeatSemigroupGrad a (t - s) (fun y ↦ GTilde_y y s) x) +
          (∫ s in (0 : ℝ)..t, G (-a) s * iteratedDeriv 2
            (fun z ↦ dirichletHeatSemigroup a (t - s) ellMinus z) x) +
          ∫ s in (0 : ℝ)..t, G a s * iteratedDeriv 2
            (fun z ↦ dirichletHeatSemigroup a (t - s) ellPlus z) x)
      have ha2 := abs_add_le
        ((∫ s in (0 : ℝ)..t, dirichletHeatSemigroupGrad a (t - s) (fun y ↦ GTilde_y y s) x) +
          ∫ s in (0 : ℝ)..t, G (-a) s * iteratedDeriv 2
            (fun z ↦ dirichletHeatSemigroup a (t - s) ellMinus z) x)
        (∫ s in (0 : ℝ)..t, G a s * iteratedDeriv 2
          (fun z ↦ dirichletHeatSemigroup a (t - s) ellPlus z) x)
      have ha3 := abs_add_le
        (∫ s in (0 : ℝ)..t, dirichletHeatSemigroupGrad a (t - s) (fun y ↦ GTilde_y y s) x)
        (∫ s in (0 : ℝ)..t, G (-a) s * iteratedDeriv 2
          (fun z ↦ dirichletHeatSemigroup a (t - s) ellMinus z) x)
      have h_eq_rhs : C₀ + (2 * Real.sqrt T₀ * C_c +
          B₁ * ∫ s in (0 : ℝ)..t, H s / Real.sqrt (t - s)) + M_Gbd + M_Gbd =
          A₁ + B₁ * ∫ s in (0 : ℝ)..t, H s / Real.sqrt (t - s) := by
        dsimp [A₁, C_c]; ring
      linarith only [ha1, ha2, ha3, hinit_bd, h_grad_int, h_bd_M, h_bd_P, h_eq_rhs]
  have hM_h := hM_h_all hH_cont hH_nn hH_ineq
  intro t ht x hx
  have hxx : |iteratedDeriv 2 (fun y ↦ u y t) x| ≤ M_h := by
    rw [← huxx_eq t ht x hx]
    exact (le_csSup (hH_bdd t ht) ⟨x, hx, rfl⟩).trans (hM_h t ht)
  have hu_x : |u x t| ≤ Cu := by
    linarith [hu_bd t ht x (Ioo_subset_Icc_self hx), abs_nonneg (u_x x t)]
  have hux_x : |deriv (fun y ↦ u y t) x| ≤ Cu := by
    rw [← hux_eq t ht x hx]
    linarith [hu_bd t ht x (Ioo_subset_Icc_self hx), abs_nonneg (u x t)]
  have hut : |u_t x t| ≤ M_h + Cu ^ p + |β| * Cu ^ q := by
    rw [hpde t ht x hx]
    have h1 : |iteratedDeriv 2 (fun y ↦ u y t) x + |u x t| ^ (p - 1) * u x t +
        β * |deriv (fun y ↦ u y t) x| ^ q| ≤
        |iteratedDeriv 2 (fun y ↦ u y t) x| + |(|u x t| ^ (p - 1) * u x t)| +
          |β * |deriv (fun y ↦ u y t) x| ^ q| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    have h2 : |(|u x t| ^ (p - 1) * u x t)| ≤ Cu ^ p := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact hu_ab_pow hu_x
    have h3 : |β * |deriv (fun y ↦ u y t) x| ^ q| ≤ |β| * Cu ^ q := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) hux_x hq_pos.le) (abs_nonneg β)
    linarith
  linarith

end Proposition7

end Papers.arxiv_1403_7547
