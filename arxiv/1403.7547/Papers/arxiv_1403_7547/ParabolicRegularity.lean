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
public import Papers.arxiv_1403_7547.ParabolicRegularityPart1

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Parabolic Regularity Estimates (`arXiv:1403.7547v2`, Appendix A, Proposition A.1)

This module formalizes Appendix A Proposition A.1 (`\label{prop:reg}`, `Num14.tex` lines
1028–1109) of Van Tien Nguyen, *"Numerical analysis of the rescaling method for parabolic problems
with blow-up in finite time"* (`arXiv:1403.7547v2`, `Num14.tex`).

Given a classical solution $u$ of the 1D Dirichlet semilinear parabolic problem `\eqref{eq:p}`
on $\Omega \times [0, T_0]$ with $\Omega = (-a, a)$, $p, q > 1$, $\beta \in \mathbb{R}$, and
uniform bounds $\|u\|_{\mathcal{C}(\bar{\Omega} \times [0, T_0])} +
\|u_x\|_{\mathcal{C}(\bar{\Omega} \times [0, T_0])} \le C_u$:

* **Part (i)** (`proposition_7_parabolic_regularity_part1`, re-exported from
  `ParabolicRegularityPart1`): assuming $\|u_0\|_{\mathcal{C}^2(\bar{\Omega})} \le C_0$, the 1D
  Dirichlet Duhamel representation `duhamel_formula_of_dirichlet` differentiated twice in space via
  `hasDerivAt_integral_dirichletHeatSemigroup` and
  `hasDerivAt_integral_deriv_dirichletHeatSemigroup`, together with the boundary-affine kernel
  estimate `integral_abs_iteratedDeriv_two_dirichletHeatSemigroup_affine_le`, gradient smoothing
  `dirichletHeatSemigroupGrad_sup_le`, and `singular_volterra_gronwall`, yields uniform
  $L^\infty$ bounds on $u_{xx}$ and $u_t$ on $(-a, a) \times [0, T_0]$.
* **Part (ii)** (`proposition_7_parabolic_regularity_part2`): assuming additionally $p, q \ge 2$,
  $C^{4, 2}$ regularity, and $\|u_0\|_{\mathcal{C}^4(\bar{\Omega})} \le C_0$, applying Duhamel
  and `singular_volterra_gronwall` first to $w = u_t$ to bound $u_{tx}$ and hence $u_{xxx}$,
  then to the temporal difference quotients $\theta^\delta(x, t) = (u_t(x, t + \delta) -
  u_t(x, t)) / \delta$ via `singular_volterra_gronwall_le` and passing $\delta \to 0^+$ to
  bound $u_{tt}$, and finally differentiating the PDE twice in $x$ (handling $p = 2$ at zeros of
  $u$) yields uniform $L^\infty$ bounds on $u_{xxx}$, $u_{xxxx}$, and $u_{tt}$ on
  $(-a, a) \times [0, T_0]$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-1403.7547».proposition_7_parabolic_regularity_part1`: Appendix A
  Proposition A.1(i) (re-exported from `ParabolicRegularityPart1`).
* `Papers.«arxiv-1403.7547».proposition_7_parabolic_regularity_part2`: Appendix A
  Proposition A.1(ii).

## Source correspondence

* `Num14.tex`:
  * Appendix A, Proposition A.1 `\label{prop:reg}` (lines 1028–1109).

## Formalization notes

* In `Num14.tex` lines 1066, 1088, and 1107, the proof writes explicit exponential constants
  $2 C_1 e^{C_1 \sqrt{T_0}}$ and $2 C_2 e^{C_2 (T_0 + 2\sqrt{T_0})}$ for the singular Volterra
  inequalities; `DirichletHeatVolterra.lean` provides `counterexample_appendixA_volterra_constant`
  and proves the sharp existential bound via `singular_volterra_gronwall` and
  `singular_volterra_gronwall_le`.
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
  rw [continuous_iff_continuousAt]; intro r
  by_cases hr : r = 0
  · subst hr
    rw [ContinuousAt, abs_zero, mul_zero]
    have h_eq : (fun z : ℝ ↦ ‖|z| ^ (q - 2) * z‖) = fun z : ℝ ↦ |z| ^ (q - 1) := by
      ext z
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      by_cases hz : z = 0
      · subst hz; simp [Real.zero_rpow (sub_pos.mpr hq).ne']
      · rw [← Real.rpow_add_one (abs_pos.mpr hz).ne', show q - 2 + 1 = q - 1 by ring]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (h_eq ▸ ?_)
    have hc := (continuous_abs_rpow (sub_pos.mpr hq)).continuousAt (x := (0 : ℝ))
    simpa [Real.zero_rpow (sub_pos.mpr hq).ne'] using hc.tendsto
  · exact (continuousAt_id.abs.rpow_const (Or.inl (abs_ne_zero.mpr hr))).mul continuousAt_id

private lemma hasDerivAt_abs_rpow_mul {p : ℝ} (hp : 1 < p) (r : ℝ) :
    HasDerivAt (fun z : ℝ ↦ |z| ^ (p - 1) * z) (p * |r| ^ (p - 1)) r := by
  have hcf : Continuous (fun z : ℝ ↦ |z| ^ (p - 1) * z) :=
    (continuous_abs_rpow (sub_pos.mpr hp)).mul continuous_id
  have hcg : Continuous (fun z : ℝ ↦ p * |z| ^ (p - 1)) :=
    continuous_const.mul (continuous_abs_rpow (sub_pos.mpr hp))
  refine hasDerivAt_of_hasDerivAt_of_ne' (x := (0 : ℝ)) (fun z hz ↦ ?_)
    hcf.continuousAt hcg.continuousAt r
  rcases lt_or_gt_of_ne hz with hz_neg | hz_pos
  · have h1 := (Real.hasDerivAt_rpow_const (x := -z) (p := p)
      (Or.inl (neg_pos.mpr hz_neg).ne')).comp z (hasDerivAt_id z).neg
    refine (h1.neg.congr_deriv (by rw [abs_of_neg hz_neg]; ring)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hz_neg] with w hw
    dsimp only [Function.comp_def, Pi.neg_apply]
    rw [abs_of_neg hw, show (-w) ^ (p - 1) * w = -((-w) ^ (p - 1) * (-w)) by ring,
      ← Real.rpow_add_one (neg_pos.mpr hw).ne', show p - 1 + 1 = p by ring]
  · have h1 : HasDerivAt (fun w : ℝ ↦ w ^ p) (p * |z| ^ (p - 1)) z := by
      simpa [abs_of_pos hz_pos] using Real.hasDerivAt_rpow_const (Or.inl hz_pos.ne')
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hz_pos] with w hw
    rw [abs_of_pos hw, ← Real.rpow_add_one hw.ne', show p - 1 + 1 = p by ring]

private lemma hasDerivAt_abs_rpow {q : ℝ} (hq : 1 < q) (r : ℝ) :
    HasDerivAt (fun z : ℝ ↦ |z| ^ q) (q * |r| ^ (q - 2) * r) r := by
  have hcf : Continuous (fun z : ℝ ↦ |z| ^ q) := continuous_abs_rpow (lt_trans zero_lt_one hq)
  have hcg : Continuous (fun z : ℝ ↦ q * |z| ^ (q - 2) * z) :=
    ((continuous_const (y := q)).mul (continuous_abs_rpow_sub_two_mul hq)).congr
      fun _ ↦ by simp only [Pi.mul_apply]; ring
  refine hasDerivAt_of_hasDerivAt_of_ne' (x := (0 : ℝ)) (fun z hz ↦ ?_)
    hcf.continuousAt hcg.continuousAt r
  rcases lt_or_gt_of_ne hz with hz_neg | hz_pos
  · have h1 := (Real.hasDerivAt_rpow_const (x := -z) (p := q)
      (Or.inl (neg_pos.mpr hz_neg).ne')).comp z (hasDerivAt_id z).neg
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [abs_of_neg hz_neg, show q - 1 = (q - 2) + 1 by ring,
        Real.rpow_add (neg_pos.mpr hz_neg), Real.rpow_one]; ring
    · filter_upwards [Iio_mem_nhds hz_neg] with w hw
      dsimp only [Function.comp_def]; rw [abs_of_neg hw]
  · have h1 := Real.hasDerivAt_rpow_const (x := z) (p := q) (Or.inl hz_pos.ne')
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [abs_of_pos hz_pos, show q - 1 = (q - 2) + 1 by ring, Real.rpow_add hz_pos,
        Real.rpow_one]; ring
    · filter_upwards [Ioi_mem_nhds hz_pos] with w hw; rw [abs_of_pos hw]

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

private lemma hasDerivAt_iteratedDeriv_of_contDiffOn {a : ℝ} {n m : ℕ} {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ n φ (Set.Icc (-a) a)) (hm : m < n) {x : ℝ} (hx : x ∈ Set.Ioo (-a) a) :
    HasDerivAt (iteratedDeriv m φ) (iteratedDeriv (m + 1) φ x) x := by
  have hd_oo : DifferentiableOn ℝ (iteratedDerivWithin m φ (Set.Ioo (-a) a)) (Set.Ioo (-a) a) :=
    (hφ.mono Ioo_subset_Icc_self).differentiableOn_iteratedDerivWithin (by exact_mod_cast hm)
      isOpen_Ioo.uniqueDiffOn
  have heq : Set.EqOn (iteratedDerivWithin m φ (Set.Ioo (-a) a)) (iteratedDeriv m φ)
      (Set.Ioo (-a) a) := iteratedDerivWithin_of_isOpen isOpen_Ioo
  rw [iteratedDeriv_succ]
  exact ((hd_oo.congr fun _ hy ↦ (heq hy).symm).differentiableAt
    (Ioo_mem_nhds hx.1 hx.2)).hasDerivAt

private lemma contDiff_dirichletHeatSemigroup {a r : ℝ} (ha : 0 < a) (hr : 0 < r) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc (-a) a)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ dirichletHeatSemigroup a r φ z) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -a) (b := a)).exists_bound_of_continuousOn hφ
  simp only [Real.norm_eq_abs] at hM
  have heq : (fun z ↦ dirichletHeatSemigroup a r φ z) = TauCeti.heatKernel r ⋆ oddPeriodicExt a φ :=
    funext fun z ↦ dirichletHeatSemigroup_eq_heatKernel_conv ha hr hφ z
  rw [heq]
  exact TauCeti.contDiff_heatKernel_convolution (E := ℝ) (M := M) hr
    (ae_of_all _ fun y ↦ Real.norm_eq_abs _ ▸ abs_oddPeriodicExt_le ha hM y)

private lemma abs_deriv_dirichletHeatSemigroup_le_of_derivWithin {a t M : ℝ} (ha : 0 < a)
    (ht : 0 ≤ t) {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Set.Icc (-a) a))
    (hneg : φ (-a) = 0) (hpos : φ a = 0)
    (hφ'_bd : ∀ y ∈ Set.Icc (-a) a, |derivWithin φ (Set.Icc (-a) a) y| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Ioo (-a) a) :
    |deriv (fun z ↦ dirichletHeatSemigroup a t φ z) x| ≤ M := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hzero : (fun z ↦ dirichletHeatSemigroup a 0 φ z) = φ := funext fun _ ↦ by
      rw [dirichletHeatSemigroup_def]; simp
    rw [hzero, ← derivWithin_Icc_eq_deriv ((hφ.contDiffAt (Icc_mem_nhds hx.1 hx.2)).differentiableAt
      one_ne_zero) hx]
    exact hφ'_bd x (Ioo_subset_Icc_self hx)
  · have hd : ∀ y ∈ Set.Icc (-a) a,
        HasDerivWithinAt φ (derivWithin φ (Set.Icc (-a) a) y) (Set.Icc (-a) a) y := fun y hy ↦
      (hφ.differentiableOn one_ne_zero y hy).hasDerivWithinAt
    have hc : ContinuousOn (derivWithin φ (Set.Icc (-a) a)) (Set.Icc (-a) a) :=
      hφ.continuousOn_derivWithin (uniqueDiffOn_Icc (by linarith : -a < a)) le_rfl
    rw [deriv_dirichletHeatSemigroup_eq_neumann_of_hasDerivWithinAt ha ht_pos hd hc hneg hpos x]
    exact neumannHeatSemigroup_sup_le ha ht_pos.le hc hφ'_bd hx

private lemma abs_rpow_sub_rpow_le {m M x y : ℝ} (hm : 1 ≤ m)
    (hx0 : 0 ≤ x) (hxM : x ≤ M) (hy0 : 0 ≤ y) (hyM : y ≤ M) :
    |x ^ m - y ^ m| ≤ m * M ^ (m - 1) * |x - y| := by
  have hlt : ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ M →
      |a ^ m - b ^ m| ≤ m * M ^ (m - 1) * (b - a) := by
    intro a b ha0 hab hbM
    have hcont : ContinuousOn (fun r : ℝ ↦ r ^ m) (Set.Icc a b) :=
      continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)
    have hdrv : ∀ r ∈ Set.Ioo a b, HasDerivAt (fun z : ℝ ↦ z ^ m) (m * r ^ (m - 1)) r :=
      fun r hr ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_le_of_lt ha0 hr.1).ne')
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun r ↦ r ^ m)
      (fun r ↦ m * r ^ (m - 1)) hab hcont hdrv
    have hc_le : m * c ^ (m - 1) ≤ m * M ^ (m - 1) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (ha0.trans hc.1.le) (hc.2.le.trans hbM) (sub_nonneg.mpr hm))
      (by linarith)
    have hc_nn : 0 ≤ m * c ^ (m - 1) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg (ha0.trans hc.1.le) _)
    rw [eq_div_iff (sub_pos.mpr hab).ne'] at hslope
    rw [abs_sub_comm, ← hslope, abs_mul, abs_of_nonneg hc_nn, abs_of_pos (sub_pos.mpr hab)]
    exact mul_le_mul_of_nonneg_right hc_le (sub_pos.mpr hab).le
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · simpa [abs_of_neg (sub_neg.mpr hxy)] using hlt hx0 hxy hyM
  · simp
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hyx)]; exact hlt hy0 hyx hxM

private lemma continuous_abs_rpow_sub_two {q : ℝ} (hq2 : 2 ≤ q) :
    Continuous (fun r : ℝ ↦ |r| ^ (q - 2)) := by
  rcases eq_or_lt_of_le hq2 with rfl | hq_gt
  · simp only [sub_self, Real.rpow_zero]; exact continuous_const
  · exact continuous_abs_rpow (sub_pos.mpr hq_gt)

private lemma hasDerivAt_abs_rpow_sub_two_mul {q : ℝ} (hq2 : 2 ≤ q) (r : ℝ) :
    HasDerivAt (fun z : ℝ ↦ |z| ^ (q - 2) * z) ((q - 1) * |r| ^ (q - 2)) r := by
  rcases eq_or_lt_of_le hq2 with rfl | hq_gt
  · exact ((hasDerivAt_id r).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by norm_num)).congr_deriv (by norm_num)
  · simpa only [show (q - 1) - 1 = q - 2 by ring] using
      hasDerivAt_abs_rpow_mul (p := q - 1) (by linarith) r

private lemma abs_rpow_sub_two_mul_sub_le {q M x y : ℝ} (hq2 : 2 ≤ q) (_hM : 0 ≤ M)
    (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |(|x| ^ (q - 2) * x - |y| ^ (q - 2) * y)| ≤ (q - 1) * M ^ (q - 2) * |x - y| := by
  have hbd : ∀ z ∈ Set.Icc (-M) M,
      ‖(q - 1) * |z| ^ (q - 2)‖ ≤ (q - 1) * M ^ (q - 2) := fun z hz ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) (abs_le.mpr hz) (sub_nonneg.mpr hq2)) (by linarith)
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (s := Set.Icc (-M) M)
    (f := fun z : ℝ ↦ |z| ^ (q - 2) * z) (C := (q - 1) * M ^ (q - 2))
    (fun z _ ↦ (hasDerivAt_abs_rpow_sub_two_mul hq2 z).differentiableAt)
    (fun z hz ↦ by rw [(hasDerivAt_abs_rpow_sub_two_mul hq2 z).deriv]; exact hbd z hz)
    (convex_Icc (-M) M) (abs_le.mp hy) (abs_le.mp hx)

private lemma eq_zero_of_hasDerivWithinAt_Icc_zero {T₀ : ℝ} (hT₀ : 0 < T₀) {φ φ' : ℝ → ℝ}
    (h0 : ∀ t ∈ Set.Icc 0 T₀, φ t = 0)
    (hd : ∀ t ∈ Set.Icc 0 T₀, HasDerivWithinAt φ (φ' t) (Set.Icc 0 T₀) t) :
    ∀ t ∈ Set.Icc 0 T₀, φ' t = 0 := fun t ht ↦ by
  have hc := hasDerivWithinAt_const t (Set.Icc 0 T₀) (0 : ℝ)
  have hd' := (hd t ht).congr_of_eventuallyEq
    (eventually_nhdsWithin_of_forall fun s hs ↦ (h0 s hs).symm) (h0 t ht).symm
  exact (hd'.derivWithin (uniqueDiffOn_Icc hT₀ t ht)).symm.trans
    (hc.derivWithin (uniqueDiffOn_Icc hT₀ t ht))

private lemma differentiableAt_deriv_of_contDiffAt_two {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (deriv f) x := by
  simpa [fderiv_eq_smul_deriv] using
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const (1 : ℝ))

private lemma deriv_eq_zero_and_iteratedDeriv_two_abs_mul_self_eq_zero {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiffAt ℝ 2 f x₀) (hf0 : f x₀ = 0)
    (hd2 : DifferentiableAt ℝ (deriv (fun y : ℝ ↦ |f y| * f y)) x₀) :
    deriv f x₀ = 0 ∧ iteratedDeriv 2 (fun y : ℝ ↦ |f y| * f y) x₀ = 0 := by
  let φ : ℝ → ℝ := fun y ↦ |f y| * f y
  let d : ℝ := deriv f x₀
  have hderiv_φ : ∀ y : ℝ, DifferentiableAt ℝ f y → deriv φ y = 2 * |f y| * deriv f y :=
      fun y hy ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ |z| * z) (2 * |f y|) (f y) := by
      simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using
        hasDerivAt_abs_rpow_mul (p := 2) (by norm_num) (f y)
    exact ((h1.comp y hy.hasDerivAt).congr_deriv (by ring)).deriv
  have hderiv_φ_ev : ∀ᶠ y in 𝓝 x₀, deriv φ y = 2 * |f y| * deriv f y :=
    (hf.eventually (by simp)).mono fun y hy ↦ hderiv_φ y (hy.differentiableAt (by simp))
  have hφ'0 : deriv φ x₀ = 0 := by
    rw [hderiv_φ x₀ (hf.differentiableAt (by simp)), hf0, abs_zero, mul_zero, zero_mul]
  have hf_slope := hasDerivAt_iff_tendsto_slope.mp (hf.differentiableAt (by simp)).hasDerivAt
  have hdf_cont := (differentiableAt_deriv_of_contDiffAt_two hf).continuousAt
  have hL_sl := hasDerivAt_iff_tendsto_slope_left_right.mp hd2.hasDerivAt
  have hR_lim : Tendsto (slope (deriv φ) x₀) (𝓝[>] x₀) (𝓝 (2 * |d| * d)) := by
    refine ((tendsto_const_nhds.mul (hf_slope.mono_left (nhdsGT_le_nhdsNE x₀)).abs).mul
      (hdf_cont.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
    filter_upwards [nhdsWithin_le_nhds hderiv_φ_ev, self_mem_nhdsWithin] with y hy_eq hy_gt
    rw [slope_def_field, slope_def_field, hy_eq, hφ'0, sub_zero, hf0, sub_zero, abs_div,
      abs_of_pos (sub_pos.mpr hy_gt)]; ring
  have hL_lim : Tendsto (slope (deriv φ) x₀) (𝓝[<] x₀) (𝓝 (-(2 * |d| * d))) := by
    refine (((tendsto_const_nhds.mul (hf_slope.mono_left (nhdsLT_le_nhdsNE x₀)).abs).mul
      (hdf_cont.tendsto.mono_left nhdsWithin_le_nhds)).neg).congr' ?_
    filter_upwards [nhdsWithin_le_nhds hderiv_φ_ev, self_mem_nhdsWithin] with y hy_eq hy_lt
    rw [slope_def_field, slope_def_field, hy_eq, hφ'0, sub_zero, hf0, sub_zero, abs_div,
      abs_of_neg (sub_neg.mpr hy_lt), div_neg]; ring
  have hL_pos := tendsto_nhds_unique hL_sl.2 hR_lim
  have hL_neg := tendsto_nhds_unique hL_sl.1 hL_lim
  have hd_zero : d = 0 := by
    by_contra hd_ne
    exact mul_ne_zero two_ne_zero (mul_ne_zero (abs_ne_zero.mpr hd_ne) hd_ne) (by linarith)
  exact ⟨hd_zero, by rw [iteratedDeriv_succ, iteratedDeriv_one, hL_pos]; simp [d, hd_zero]⟩

private lemma iteratedDeriv_two_abs_rpow_mul_self {p : ℝ} (hp2 : 2 ≤ p) {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x)
    (hp2_diff : p = 2 → DifferentiableAt ℝ (deriv (fun y ↦ |f y| ^ (p - 1) * f y)) x) :
    iteratedDeriv 2 (fun y ↦ |f y| ^ (p - 1) * f y) x =
      p * (p - 1) * |f x| ^ (p - 3) * f x * (deriv f x) ^ 2 +
        p * |f x| ^ (p - 1) * iteratedDeriv 2 f x := by
  rcases eq_or_lt_of_le hp2 with rfl | hp_gt
  · have heq : (fun y : ℝ ↦ |f y| ^ ((2 : ℝ) - 1) * f y) = fun y ↦ |f y| * f y := by
      ext y; norm_num
    rw [heq]
    rcases lt_trichotomy (f x) 0 with hneg | hz | hpos
    · have hloc : (fun y ↦ |f y| * f y) =ᶠ[𝓝 x] fun y ↦ -(f y * f y) :=
        (hf.continuousAt.eventually (Iio_mem_nhds hneg)).mono fun y hy ↦ by
          dsimp only; rw [abs_of_neg hy]; ring
      have hderiv_ev : deriv (fun y ↦ -(f y * f y)) =ᶠ[𝓝 x] fun y ↦ -(2 * f y * deriv f y) :=
        (hf.eventually (by simp)).mono fun y hy ↦
          (((hy.differentiableAt (by simp)).hasDerivAt.mul
            (hy.differentiableAt (by simp)).hasDerivAt).neg.congr_deriv (by ring)).deriv
      have hd_x : HasDerivAt (fun y ↦ -(2 * f y * deriv f y))
          (-(2 * deriv f x * deriv f x + 2 * f x * deriv (deriv f) x)) x :=
        (((hf.differentiableAt (by simp)).hasDerivAt.const_mul (2 : ℝ)).mul
          (differentiableAt_deriv_of_contDiffAt_two hf).hasDerivAt).neg
      rw [hloc.iteratedDeriv 2 |>.eq_of_nhds, iteratedDeriv_succ, iteratedDeriv_one,
        hderiv_ev.deriv_eq, hd_x.deriv, iteratedDeriv_succ, iteratedDeriv_one]
      have hfxp : |f x| ^ ((2 : ℝ) - 3) * f x = -1 := by
        rw [abs_of_neg hneg, show (2 : ℝ) - 3 = -1 by norm_num, Real.rpow_neg_one]
        field_simp [hneg.ne]
      have hfx1 : |f x| ^ ((2 : ℝ) - 1) = -f x := by
        rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, abs_of_neg hneg]
      rw [show (2 : ℝ) * ((2 : ℝ) - 1) * |f x| ^ ((2 : ℝ) - 3) * f x * (deriv f x) ^ 2 +
          (2 : ℝ) * |f x| ^ ((2 : ℝ) - 1) * deriv (deriv f) x =
          2 * (|f x| ^ ((2 : ℝ) - 3) * f x) * (deriv f x) ^ 2 +
            2 * |f x| ^ ((2 : ℝ) - 1) * deriv (deriv f) x by ring, hfxp, hfx1]; ring
    · obtain ⟨hd0, hL0⟩ := deriv_eq_zero_and_iteratedDeriv_two_abs_mul_self_eq_zero hf hz
        (by simpa only [← heq] using hp2_diff rfl)
      simp [hL0, hd0, hz, show (2 : ℝ) - 1 = 1 by norm_num]
    · have hloc : (fun y ↦ |f y| * f y) =ᶠ[𝓝 x] fun y ↦ f y * f y :=
        (hf.continuousAt.eventually (Ioi_mem_nhds hpos)).mono fun y hy ↦ by
          dsimp only; rw [abs_of_pos hy]
      have hderiv_ev : deriv (fun y ↦ f y * f y) =ᶠ[𝓝 x] fun y ↦ 2 * f y * deriv f y :=
        (hf.eventually (by simp)).mono fun y hy ↦
          (((hy.differentiableAt (by simp)).hasDerivAt.mul
            (hy.differentiableAt (by simp)).hasDerivAt).congr_deriv (by ring)).deriv
      have hd_x : HasDerivAt (fun y ↦ 2 * f y * deriv f y)
          (2 * deriv f x * deriv f x + 2 * f x * deriv (deriv f) x) x :=
        ((hf.differentiableAt (by simp)).hasDerivAt.const_mul (2 : ℝ)).mul
          (differentiableAt_deriv_of_contDiffAt_two hf).hasDerivAt
      rw [hloc.iteratedDeriv 2 |>.eq_of_nhds, iteratedDeriv_succ, iteratedDeriv_one,
        hderiv_ev.deriv_eq, hd_x.deriv, iteratedDeriv_succ, iteratedDeriv_one]
      have hfxp : |f x| ^ ((2 : ℝ) - 3) * f x = 1 := by
        rw [abs_of_pos hpos, show (2 : ℝ) - 3 = -1 by norm_num, Real.rpow_neg_one,
          inv_mul_cancel₀ hpos.ne']
      have hfx1 : |f x| ^ ((2 : ℝ) - 1) = f x := by
        rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, abs_of_pos hpos]
      rw [show (2 : ℝ) * ((2 : ℝ) - 1) * |f x| ^ ((2 : ℝ) - 3) * f x * (deriv f x) ^ 2 +
          (2 : ℝ) * |f x| ^ ((2 : ℝ) - 1) * deriv (deriv f) x =
          2 * (|f x| ^ ((2 : ℝ) - 3) * f x) * (deriv f x) ^ 2 +
            2 * |f x| ^ ((2 : ℝ) - 1) * deriv (deriv f) x by ring, hfxp, hfx1]; ring
  · have hderiv_ev : deriv (fun z ↦ |f z| ^ (p - 1) * f z) =ᶠ[𝓝 x]
        fun y ↦ p * |f y| ^ (p - 1) * deriv f y :=
      (hf.eventually (by simp)).mono fun y hy ↦ ((hasDerivAt_abs_rpow_mul (by linarith) (f y)).comp
        y (hy.differentiableAt (by simp)).hasDerivAt).deriv
    have hfx1 := (hf.differentiableAt (by simp)).hasDerivAt
    have hfx2 : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (differentiableAt_deriv_of_contDiffAt_two hf).hasDerivAt
    have hrpow : HasDerivAt (fun z : ℝ ↦ |z| ^ (p - 1)) ((p - 1) * |f x| ^ (p - 3) * f x) (f x) :=
      by simpa only [show (p - 1) - 2 = p - 3 by ring] using
        hasDerivAt_abs_rpow (q := p - 1) (by linarith) (f x)
    have hprod := ((hrpow.comp x hfx1).const_mul p).mul hfx2
    have h_eq : (fun y ↦ p * |f y| ^ (p - 1) * deriv f y) =
        ((fun y ↦ p * ((fun z : ℝ ↦ |z| ^ (p - 1)) ∘ f) y) * deriv f) := rfl
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_ev.deriv_eq, h_eq, hprod.deriv]
    dsimp only [Function.comp_def]; ring

private lemma iteratedDeriv_two_abs_rpow_comp {q : ℝ} (hq2 : 2 ≤ q) {g : ℝ → ℝ} {x : ℝ}
    (hg1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y) (hg2 : DifferentiableAt ℝ (deriv g) x) :
    (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ |g z| ^ q) y) ∧
    DifferentiableAt ℝ (deriv (fun y ↦ |g y| ^ q)) x ∧
    iteratedDeriv 2 (fun y ↦ |g y| ^ q) x =
      q * (q - 1) * |g x| ^ (q - 2) * (deriv g x) ^ 2 +
        q * |g x| ^ (q - 2) * g x * deriv (deriv g) x := by
  have hdiff_ev : ∀ᶠ y in 𝓝 x,
      HasDerivAt (fun z ↦ |g z| ^ q) (q * |g y| ^ (q - 2) * g y * deriv g y) y :=
    hg1.mono fun y hy ↦ (hasDerivAt_abs_rpow (by linarith) (g y)).comp y hy.hasDerivAt
  have hev : deriv (fun z ↦ |g z| ^ q) =ᶠ[𝓝 x] fun y ↦ q * ((|g y| ^ (q - 2) * g y) * deriv g y) :=
    hdiff_ev.mono fun y hy ↦ by rw [hy.deriv]; ring
  have h1 := (hasDerivAt_abs_rpow_sub_two_mul hq2 (g x)).comp x hg1.self_of_nhds.hasDerivAt
  have hmain := (((h1.mul hg2.hasDerivAt).const_mul q).congr_of_eventuallyEq hev).congr_deriv
    (by ring : q * ((q - 1) * |g x| ^ (q - 2) * deriv g x * deriv g x +
      |g x| ^ (q - 2) * g x * deriv (deriv g) x) = q * (q - 1) * |g x| ^ (q - 2) * (deriv g x) ^ 2 +
        q * |g x| ^ (q - 2) * g x * deriv (deriv g) x)
  exact ⟨hdiff_ev.mono fun _ h ↦ h.differentiableAt, hmain.differentiableAt, by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hmain.deriv⟩

private lemma iteratedDeriv_two_add_of_nhds {f g : ℝ → ℝ} {x : ℝ}
    (hf1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hg1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y)
    (hf2 : DifferentiableAt ℝ (deriv f) x) (hg2 : DifferentiableAt ℝ (deriv g) x) :
    (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ f z + g z) y) ∧
    DifferentiableAt ℝ (deriv (fun y ↦ f y + g y)) x ∧
    iteratedDeriv 2 (fun y ↦ f y + g y) x = iteratedDeriv 2 f x + iteratedDeriv 2 g x := by
  have hd := (hf2.hasDerivAt.add hg2.hasDerivAt).congr_of_eventuallyEq
    ((hf1.and hg1).mono fun _ ⟨hfy, hgy⟩ ↦ deriv_add hfy hgy)
  exact ⟨(hf1.and hg1).mono fun _ ⟨hfy, hgy⟩ ↦ hfy.add hgy, hd.differentiableAt,
    by simp only [iteratedDeriv_succ]; exact hd.deriv⟩

private lemma iteratedDeriv_two_sub_of_nhds {f g : ℝ → ℝ} {x : ℝ}
    (hf1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hg1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y)
    (hf2 : DifferentiableAt ℝ (deriv f) x) (hg2 : DifferentiableAt ℝ (deriv g) x) :
    (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ f z - g z) y) ∧
    DifferentiableAt ℝ (deriv (fun y ↦ f y - g y)) x ∧
    iteratedDeriv 2 (fun y ↦ f y - g y) x = iteratedDeriv 2 f x - iteratedDeriv 2 g x := by
  have hd := (hf2.hasDerivAt.sub hg2.hasDerivAt).congr_of_eventuallyEq
    ((hf1.and hg1).mono fun _ ⟨hfy, hgy⟩ ↦ deriv_sub hfy hgy)
  exact ⟨(hf1.and hg1).mono fun _ ⟨hfy, hgy⟩ ↦ hfy.sub hgy, hd.differentiableAt,
    by simp only [iteratedDeriv_succ]; exact hd.deriv⟩

private lemma iteratedDeriv_two_const_mul_of_nhds {c : ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hf1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hf2 : DifferentiableAt ℝ (deriv f) x) :
    (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ c * f z) y) ∧
    DifferentiableAt ℝ (deriv (fun y ↦ c * f y)) x ∧
    iteratedDeriv 2 (fun y ↦ c * f y) x = c * iteratedDeriv 2 f x := by
  have hd := (hf2.hasDerivAt.const_mul c).congr_of_eventuallyEq
    (hf1.mono fun _ hfy ↦ deriv_const_mul c hfy)
  exact ⟨hf1.mono fun _ hfy ↦ hfy.const_mul c, hd.differentiableAt,
    by simp only [iteratedDeriv_succ]; exact hd.deriv⟩

private lemma intervalIntegrable_dirichletHeatSemigroup_sub {a T' t : ℝ} (ha : 0 < a)
    (ht0 : 0 ≤ t) (ht_le : t ≤ T') {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Set.Icc (-a) a ×ˢ Set.Icc 0 T'))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo (-a) a) :
    IntervalIntegrable (fun s ↦ dirichletHeatSemigroup a (t - s) (fun y ↦ G y s) x₀)
      volume 0 t := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · exact IntervalIntegrable.refl
  obtain ⟨MG, hMG⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hG
  simp only [Real.norm_eq_abs] at hMG
  let M : ℝ := max MG 0
  have hM : 0 ≤ M := le_max_right _ _
  have hG_bd : ∀ s ∈ Set.Icc 0 T', ∀ y ∈ Set.Icc (-a) a, |G y s| ≤ M := fun s hs y hy ↦
    (hMG (y, s) ⟨hy, hs⟩).trans (le_max_left _ _)
  have hcont_oo : ContinuousOn (fun s ↦ dirichletHeatSemigroup a (t - s) (fun y ↦ G y s) x₀)
      (Set.Ioo 0 t) := by
    intro s₀ hs₀
    let δ : ℝ := min (s₀ / 2) ((t - s₀) / 2)
    have hδ : 0 < δ := lt_min (half_pos hs₀.1) (half_pos (sub_pos.mpr hs₀.2))
    let lo : ℝ := s₀ - δ; let hi : ℝ := s₀ + δ
    have hsub_oo : Set.Icc lo hi ⊆ Set.Ioo 0 t := fun _ hs ↦
      ⟨lt_of_lt_of_le (by dsimp [lo, δ]; linarith [min_le_left (s₀ / 2) ((t - s₀) / 2)]) hs.1,
        lt_of_le_of_lt hs.2 (by dsimp [hi, δ]; linarith [min_le_right (s₀ / 2) ((t - s₀) / 2)])⟩
    let K_int : ℝ → ℝ → ℝ := fun s y ↦
      ProbabilityTheory.dirichlet1DKernel a (2 * (t - s)) x₀ y * G y s
    have hK_cont : ContinuousOn (Function.uncurry K_int) (Set.Icc lo hi ×ˢ Set.Icc (-a) a) :=
      ((ProbabilityTheory.continuousOn_dirichlet1DKernel ha).comp
        (((continuousOn_const.mul (continuousOn_const.sub continuousOn_fst)).prodMk
          (continuousOn_const.prodMk continuousOn_snd)))
        fun p hp ↦ ⟨Set.mem_Ioi.mpr (by dsimp; linarith [(hsub_oo hp.1).2]), trivial, trivial⟩).mul
      (hG.comp (continuousOn_snd.prodMk continuousOn_fst) fun p hp ↦
        ⟨hp.2, (hsub_oo hp.1).1.le, (hsub_oo hp.1).2.le.trans ht_le⟩)
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK_cont
    simp only [Real.norm_eq_abs] at hB
    have hev_mem : ∀ᶠ s in 𝓝[Set.Ioo 0 t] s₀, s ∈ Set.Icc lo hi :=
      mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
    have htend : Tendsto (fun s ↦ ∫ y in Set.Ioc (-a) a, K_int s y) (𝓝[Set.Ioo 0 t] s₀)
        (𝓝 (∫ y in Set.Ioc (-a) a, K_int s₀ y)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max B 0) ?_ ?_
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
      · filter_upwards [hev_mem] with s hs
        exact ((hK_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy ↦
          ⟨hs, hy⟩).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [hev_mem] with s hs
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        exact (Real.norm_eq_abs _ ▸ hB (s, y) ⟨hs, Ioc_subset_Icc_self hy⟩).trans (le_max_left _ _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        have hcomp : Tendsto (fun s ↦ (s, y)) (𝓝[Set.Ioo 0 t] s₀)
            (𝓝[Set.Icc lo hi ×ˢ Set.Icc (-a) a] (s₀, y)) :=
          tendsto_nhdsWithin_iff.mpr ⟨continuousWithinAt_id.prodMk continuousWithinAt_const,
            hev_mem.mono fun s hs ↦ ⟨hs, Ioc_subset_Icc_self hy⟩⟩
        exact (hK_cont.continuousWithinAt ⟨⟨by linarith, by linarith⟩,
          Ioc_subset_Icc_self hy⟩).tendsto.comp hcomp
    change Tendsto (fun s ↦ dirichletHeatSemigroup a (t - s) (fun y ↦ G y s) x₀)
      (𝓝[Set.Ioo 0 t] s₀) (𝓝 (dirichletHeatSemigroup a (t - s₀) (fun y ↦ G y s₀) x₀))
    rw [dirichletHeatSemigroup_def]; dsimp only
    simp only [sub_pos.mpr hs₀.2, ↓reduceIte,
      intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
    refine Tendsto.congr' ?_ htend
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [sub_pos.mpr hs.2, ↓reduceIte]; rfl
  have hmeas : AEStronglyMeasurable
      (fun s ↦ dirichletHeatSemigroup a (t - s) (fun y ↦ G y s) x₀)
      (volume.restrict (Set.uIoc 0 t)) := by
    have h1 := hcont_oo.aestronglyMeasurable (μ := volume) measurableSet_Ioo
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← uIoc_of_le ht_pos.le] at h1
  refine (intervalIntegrable_const (c := M)).mono_fun' hmeas
    (ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦ ?_)
  rw [uIoc_of_le ht_pos.le] at hs; dsimp only; rw [Real.norm_eq_abs]
  exact dirichletHeatSemigroup_sup_le ha (sub_nonneg.mpr hs.2) hM
    (continuousOn_slice hG s ⟨hs.1.le, hs.2.trans ht_le⟩)
    (hG_bd s ⟨hs.1.le, hs.2.trans ht_le⟩) hx₀

private lemma abs_rpow_sub_one_mul_le {m Cu r : ℝ} (hm : 0 ≤ m) (hCu : 0 ≤ Cu)
    (hr : |r| ≤ Cu) : |(|r| ^ (m - 1) * r)| ≤ Cu ^ m := by
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  by_cases hr0 : r = 0
  · simp [hr0, Real.rpow_nonneg hCu]
  · rw [← Real.rpow_add_one (abs_pos.mpr hr0).ne', show m - 1 + 1 = m by ring]
    exact Real.rpow_le_rpow (abs_nonneg _) hr hm

private lemma rpow_sub_one_mul_self_le {m r : ℝ} (hm : 0 < m) (_hr : 0 ≤ r) :
    r ^ (m - 1) * r ≤ r ^ m := by
  by_cases hr0 : r = 0
  · simp [hr0, Real.zero_rpow hm.ne']
  · rw [← Real.rpow_add_one hr0, show m - 1 + 1 = m by ring]

private lemma abs_sub_le_of_hasDerivWithinAt_Icc {T₀ M c d : ℝ}
    (hc0 : 0 ≤ c) (hcd : c ≤ d) (hdT : d ≤ T₀) {φ φ' : ℝ → ℝ}
    (hd : ∀ t ∈ Set.Icc 0 T₀, HasDerivWithinAt φ (φ' t) (Set.Icc 0 T₀) t)
    (hbd : ∀ t ∈ Set.Icc c d, |φ' t| ≤ M) :
    |φ d - φ c| ≤ M * (d - c) := by
  rcases eq_or_lt_of_le hcd with rfl | hlt
  · simp
  have hcont : ContinuousOn φ (Set.Icc c d) := fun t ht ↦
    (hd t ⟨hc0.trans ht.1, ht.2.trans hdT⟩).continuousWithinAt.mono (Set.Icc_subset_Icc hc0 hdT)
  have hdrv : ∀ t ∈ Set.Ioo c d, HasDerivAt φ (φ' t) t := fun t ht ↦
    (hd t ⟨hc0.trans ht.1.le, ht.2.le.trans hdT⟩).hasDerivAt
      (Icc_mem_nhds (hc0.trans_lt ht.1) (ht.2.trans_le hdT))
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hlt hcont hdrv
  have hd_pos : 0 < d - c := sub_pos.mpr hlt
  rw [eq_div_iff hd_pos.ne'] at hslope
  rw [← hslope, abs_mul, abs_of_pos hd_pos]
  exact mul_le_mul_of_nonneg_right (hbd ξ (Ioo_subset_Icc_self hξ)) hd_pos.le

private lemma pde_iteratedDeriv_two_eq {a p q β : ℝ} (hp2 : 2 ≤ p) (hq2 : 2 ≤ q)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ 4 f (Set.Icc (-a) a))
    (hg : ContDiffOn ℝ 2 g (Set.Icc (-a) a))
    (heq : ∀ y ∈ Set.Ioo (-a) a,
      g y = iteratedDeriv 2 f y + |f y| ^ (p - 1) * f y + β * |deriv f y| ^ q)
    {x : ℝ} (hx : x ∈ Set.Ioo (-a) a) :
    iteratedDeriv 2 g x = iteratedDeriv 4 f x +
      (p * (p - 1) * |f x| ^ (p - 3) * f x * (deriv f x) ^ 2 +
        p * |f x| ^ (p - 1) * iteratedDeriv 2 f x) +
      β * (q * (q - 1) * |deriv f x| ^ (q - 2) * (iteratedDeriv 2 f x) ^ 2 +
        q * |deriv f x| ^ (q - 2) * deriv f x * iteratedDeriv 3 f x) := by
  have hT1_1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (iteratedDeriv 2 f) y :=
    Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦
      (hasDerivAt_iteratedDeriv_of_contDiffOn hf (by norm_num : 2 < 4) hy).differentiableAt
  have hT1_deriv_ev : deriv (iteratedDeriv 2 f) =ᶠ[𝓝 x] iteratedDeriv 3 f :=
    Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦
      (hasDerivAt_iteratedDeriv_of_contDiffOn hf (by norm_num : 2 < 4) hy).deriv
  have hT1_3 := hasDerivAt_iteratedDeriv_of_contDiffOn hf (by norm_num : 3 < 4) hx
  have hT1_2 := hT1_3.differentiableAt.congr_of_eventuallyEq hT1_deriv_ev
  have hT1_id2 : iteratedDeriv 2 (iteratedDeriv 2 f) x = iteratedDeriv 4 f x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hT1_deriv_ev.deriv_eq, hT1_3.deriv]
  have hdf_1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (deriv f) y :=
    Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ by
      simpa only [iteratedDeriv_one] using
        (hasDerivAt_iteratedDeriv_of_contDiffOn hf (by norm_num : 1 < 4) hy).differentiableAt
  have hddf_ev : deriv (deriv f) =ᶠ[𝓝 x] iteratedDeriv 2 f :=
    Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ by
      rw [← iteratedDeriv_one (f := f)]
      exact (hasDerivAt_iteratedDeriv_of_contDiffOn hf (by norm_num : 1 < 4) hy).deriv
  have hdf_2 := (hasDerivAt_iteratedDeriv_of_contDiffOn hf (by norm_num : 2 < 4)
    hx).differentiableAt.congr_of_eventuallyEq hddf_ev
  have hddf_x : deriv (deriv (deriv f)) x = iteratedDeriv 3 f x := by
    rw [hddf_ev.deriv_eq, hT1_deriv_ev.self_of_nhds]
  obtain ⟨hT30_1, hT30_2, hT30_id2⟩ := iteratedDeriv_two_abs_rpow_comp hq2 hdf_1 hdf_2
  obtain ⟨hT3_1, hT3_2, hT3_id2⟩ := iteratedDeriv_two_const_mul_of_nhds (c := β) hT30_1 hT30_2
  obtain ⟨hS_1, hS_2, hS_id2⟩ := iteratedDeriv_two_add_of_nhds hT1_1 hT3_1 hT1_2 hT3_2
  have hg_at := hg.contDiffAt (Icc_mem_nhds hx.1 hx.2)
  have hg_1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
    (hg_at.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp)
  obtain ⟨_, hD_2, hD_id2⟩ := iteratedDeriv_two_sub_of_nhds hg_1 hS_1
    (differentiableAt_deriv_of_contDiffAt_two hg_at) hS_2
  have hT2_eq : (fun y ↦ |f y| ^ (p - 1) * f y) =ᶠ[𝓝 x]
      fun y ↦ g y - (iteratedDeriv 2 f y + β * |deriv f y| ^ q) :=
    Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ by
      dsimp only; linarith [heq y hy]
  have hT2_id2_eq : iteratedDeriv 2 (fun y ↦ |f y| ^ (p - 1) * f y) x =
      iteratedDeriv 2 g x - (iteratedDeriv 2 (iteratedDeriv 2 f) x +
        β * iteratedDeriv 2 (fun y ↦ |deriv f y| ^ q) x) := by
    rw [(hT2_eq.iteratedDeriv 2).eq_of_nhds, hD_id2, hS_id2, hT3_id2]
  have hT2_formula := iteratedDeriv_two_abs_rpow_mul_self hp2
    ((hf.contDiffAt (Icc_mem_nhds hx.1 hx.2)).of_le (by norm_num))
    (fun _ ↦ hD_2.congr_of_eventuallyEq hT2_eq.deriv)
  rw [hT1_id2, hT30_id2, hddf_ev.self_of_nhds, hddf_x] at hT2_id2_eq
  linarith

private lemma pde_space_deriv_eq {a p q β : ℝ} (hp2 : 2 ≤ p) (hq2 : 2 ≤ q)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ 4 f (Set.Icc (-a) a))
    (hg : ContDiffOn ℝ 2 g (Set.Icc (-a) a))
    (heq : ∀ y ∈ Set.Ioo (-a) a,
      g y = iteratedDeriv 2 f y + |f y| ^ (p - 1) * f y + β * |deriv f y| ^ q)
    {x : ℝ} (hx : x ∈ Set.Ioo (-a) a) :
    deriv g x = iteratedDeriv 3 f x + p * |f x| ^ (p - 1) * deriv f x +
      β * q * |deriv f x| ^ (q - 2) * deriv f x * iteratedDeriv 2 f x := by
  have hg_d := ((hg.contDiffAt (Icc_mem_nhds hx.1 hx.2)).differentiableAt (by norm_num)).hasDerivAt
  have hf_d := ((hf.contDiffAt (Icc_mem_nhds hx.1 hx.2)).differentiableAt (by norm_num)).hasDerivAt
  have hf1_d : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
    simpa only [iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_of_contDiffOn hf (by norm_num : 1 < 4) hx
  have hf2_d := hasDerivAt_iteratedDeriv_of_contDiffOn hf (by norm_num : 2 < 4) hx
  have hrhs := (hf2_d.add ((hasDerivAt_abs_rpow_mul (p := p) (by linarith) (f x)).comp x
    hf_d)).add (((hasDerivAt_abs_rpow (q := q) (by linarith) (deriv f x)).comp x hf1_d).const_mul β)
  exact ((hg_d.unique (hrhs.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ by
      dsimp only [Pi.add_apply, Function.comp_def]; exact heq y hy)))).trans (by ring)

private lemma pde_time_deriv_eq {a T₀ p q β : ℝ} (hT₀ : 0 < T₀) (hp2 : 2 ≤ p) (hq2 : 2 ≤ q)
    {u u_t u_tt : ℝ → ℝ → ℝ}
    (hpde : ∀ s ∈ Set.Icc 0 T₀, ∀ y ∈ Set.Ioo (-a) a,
      u_t y s = iteratedDeriv 2 (fun z ↦ u z s) y +
        |u y s| ^ (p - 1) * u y s + β * |deriv (fun z ↦ u z s) y| ^ q)
    (hu_dt : ∀ y ∈ Set.Icc (-a) a, ∀ s ∈ Set.Icc 0 T₀,
      HasDerivWithinAt (fun τ ↦ u y τ) (u_t y s) (Set.Icc 0 T₀) s)
    (hut_dt : ∀ y ∈ Set.Icc (-a) a, ∀ s ∈ Set.Icc 0 T₀,
      HasDerivWithinAt (fun τ ↦ u_t y τ) (u_tt y s) (Set.Icc 0 T₀) s)
    (hux_dt : ∀ y ∈ Set.Ioo (-a) a, ∀ s ∈ Set.Icc 0 T₀,
      HasDerivWithinAt (fun τ ↦ deriv (fun z ↦ u z τ) y)
        (deriv (fun z ↦ u_t z s) y) (Set.Icc 0 T₀) s)
    (huxx_dt : ∀ y ∈ Set.Ioo (-a) a, ∀ s ∈ Set.Icc 0 T₀,
      HasDerivWithinAt (fun τ ↦ iteratedDeriv 2 (fun z ↦ u z τ) y)
        (iteratedDeriv 2 (fun z ↦ u_t z s) y) (Set.Icc 0 T₀) s)
    {x t : ℝ} (hx : x ∈ Set.Ioo (-a) a) (ht : t ∈ Set.Icc 0 T₀) :
    u_tt x t = iteratedDeriv 2 (fun y ↦ u_t y t) x +
      p * |u x t| ^ (p - 1) * u_t x t +
      β * q * |deriv (fun y ↦ u y t) x| ^ (q - 2) *
        deriv (fun y ↦ u y t) x * deriv (fun y ↦ u_t y t) x := by
  have h2 := (hasDerivAt_abs_rpow_mul (by linarith : 1 < p) (u x t)).comp_hasDerivWithinAt t
    (hu_dt x (Ioo_subset_Icc_self hx) t ht)
  have h3 := ((hasDerivAt_abs_rpow (by linarith : 1 < q)
    (deriv (fun y ↦ u y t) x)).comp_hasDerivWithinAt t (hux_dt x hx t ht)).const_mul β
  have hrhs' := (((huxx_dt x hx t ht).add h2).add h3).congr_of_eventuallyEq
    (eventually_nhdsWithin_of_forall fun s hs ↦ hpde s hs x hx) (hpde t ht x hx)
  exact (((hut_dt x (Ioo_subset_Icc_self hx) t ht).derivWithin
    (uniqueDiffOn_Icc hT₀ t ht)).symm.trans
    (hrhs'.derivWithin (uniqueDiffOn_Icc hT₀ t ht))).trans (by ring)

private lemma abs_Fw_le {p q β Cu U₁ U₂ u ux ut utx : ℝ}
    (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (hCu : 0 ≤ Cu) (_hU₁ : 0 ≤ U₁) (_hU₂ : 0 ≤ U₂)
    (hu : |u| ≤ Cu) (hux : |ux| ≤ Cu) (hut : |ut| ≤ U₁) (hutx : |utx| ≤ U₂) :
    |p * |u| ^ (p - 1) * ut + β * q * |ux| ^ (q - 2) * ux * utx| ≤
      p * Cu ^ (p - 1) * U₁ + q * |β| * Cu ^ (q - 1) * U₂ := by
  have ht1 : |p * |u| ^ (p - 1) * ut| ≤ p * Cu ^ (p - 1) * U₁ := by
    rw [abs_mul, abs_mul, abs_of_pos (by linarith),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) hu (by linarith)) (by linarith))
      hut (abs_nonneg _) (mul_nonneg (by linarith) (Real.rpow_nonneg hCu _))
  have ht2 : |β * q * |ux| ^ (q - 2) * ux * utx| ≤ q * |β| * Cu ^ (q - 1) * U₂ := by
    have hab : |(|ux| ^ (q - 2) * ux)| ≤ Cu ^ (q - 1) := by
      simpa only [show (q - 1) - 1 = q - 2 by ring] using
        abs_rpow_sub_one_mul_le (m := q - 1) (by linarith) hCu hux
    rw [show β * q * |ux| ^ (q - 2) * ux * utx = q * β * (|ux| ^ (q - 2) * ux) * utx by ring,
      abs_mul, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < q)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hab (mul_nonneg (by linarith) (abs_nonneg β)))
      hutx (abs_nonneg _) (mul_nonneg (mul_nonneg (by linarith) (abs_nonneg β))
        (Real.rpow_nonneg hCu _))).trans_eq (by ring)
  exact (abs_add_le _ _).trans (add_le_add ht1 ht2)

private lemma abs_pde_d2_terms_le {p q β Cu C₁_bd M_3 f0 f1 f2 f3 : ℝ}
    (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (hCu : 0 ≤ Cu) (_hC₁ : 0 ≤ C₁_bd) (_hM₃ : 0 ≤ M_3)
    (hf0 : |f0| ≤ Cu) (hf1 : |f1| ≤ Cu) (hf2 : |f2| ≤ C₁_bd) (hf3 : |f3| ≤ M_3) :
    |(p * (p - 1) * |f0| ^ (p - 3) * f0 * f1 ^ 2 + p * |f0| ^ (p - 1) * f2) +
      β * (q * (q - 1) * |f1| ^ (q - 2) * f2 ^ 2 + q * |f1| ^ (q - 2) * f1 * f3)| ≤
      p * (p - 1) * Cu ^ (p - 2) * Cu ^ 2 + p * Cu ^ (p - 1) * C₁_bd +
        |β| * (q * (q - 1) * Cu ^ (q - 2) * C₁_bd ^ 2 + q * Cu ^ (q - 1) * M_3) := by
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by linarith
  have ht_p1 : |p * (p - 1) * |f0| ^ (p - 3) * f0 * f1 ^ 2| ≤
      p * (p - 1) * Cu ^ (p - 2) * Cu ^ 2 := by
    have hab : |(|f0| ^ (p - 3) * f0)| ≤ Cu ^ (p - 2) := by
      simpa only [show (p - 2) - 1 = p - 3 by ring] using
        abs_rpow_sub_one_mul_le (m := p - 2) (by linarith) hCu hf0
    rw [show p * (p - 1) * |f0| ^ (p - 3) * f0 * f1 ^ 2 =
        (p * (p - 1)) * (|f0| ^ (p - 3) * f0) * f1 ^ 2 by ring,
      abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hp_pos.le (by linarith)), abs_pow]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hab (mul_nonneg hp_pos.le (by linarith)))
      (pow_le_pow_left₀ (abs_nonneg _) hf1 2) (pow_nonneg (abs_nonneg _) 2)
      (mul_nonneg (mul_nonneg hp_pos.le (by linarith)) (Real.rpow_nonneg hCu _))
  have ht_p2 : |p * |f0| ^ (p - 1) * f2| ≤ p * Cu ^ (p - 1) * C₁_bd := by
    rw [abs_mul, abs_mul, abs_of_pos hp_pos, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hf0
      (by linarith)) hp_pos.le) hf2 (abs_nonneg _) (mul_nonneg hp_pos.le (Real.rpow_nonneg hCu _))
  have ht_q1 : |q * (q - 1) * |f1| ^ (q - 2) * f2 ^ 2| ≤
      q * (q - 1) * Cu ^ (q - 2) * C₁_bd ^ 2 := by
    rw [show q * (q - 1) * |f1| ^ (q - 2) * f2 ^ 2 = (q * (q - 1)) * |f1| ^ (q - 2) * f2 ^ 2 by
      ring, abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hq_pos.le (by linarith)),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_pow]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hf1
      (by linarith)) (mul_nonneg hq_pos.le (by linarith))) (pow_le_pow_left₀ (abs_nonneg _) hf2 2)
      (pow_nonneg (abs_nonneg _) 2)
      (mul_nonneg (mul_nonneg hq_pos.le (by linarith)) (Real.rpow_nonneg hCu _))
  have ht_q2 : |q * |f1| ^ (q - 2) * f1 * f3| ≤ q * Cu ^ (q - 1) * M_3 := by
    have hab : |(|f1| ^ (q - 2) * f1)| ≤ Cu ^ (q - 1) := by
      simpa only [show (q - 1) - 1 = q - 2 by ring] using
        abs_rpow_sub_one_mul_le (m := q - 1) (by linarith) hCu hf1
    rw [show q * |f1| ^ (q - 2) * f1 * f3 = q * (|f1| ^ (q - 2) * f1) * f3 by ring,
      abs_mul, abs_mul, abs_of_pos hq_pos]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hab hq_pos.le) hf3 (abs_nonneg _)
      (mul_nonneg hq_pos.le (Real.rpow_nonneg hCu _))
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ht_p1 ht_p2)) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ht_q1 ht_q2)) (abs_nonneg β)

private lemma intervalIntegrable_div_sqrt_sub_of_continuousOn {T' t : ℝ} (ht0 : 0 ≤ t)
    (htT' : t ≤ T') {H : ℝ → ℝ} (hH_cont : ContinuousOn H (Set.Icc 0 T'))
    (hH_nn : ∀ s ∈ Set.Icc 0 T', 0 ≤ H s) :
    IntervalIntegrable H volume 0 t ∧
      IntervalIntegrable (fun s ↦ H s / Real.sqrt (t - s)) volume 0 t := by
  have hH_int_T' : IntervalIntegrable H volume 0 T' :=
    (hH_cont.mono (by rw [uIcc_of_le (ht0.trans htT')])).intervalIntegrable
  have hH_int_t : IntervalIntegrable H volume 0 t :=
    hH_int_T'.mono_set (uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ht0 htT'))
  obtain ⟨MH, hMH⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := T')).exists_bound_of_continuousOn hH_cont
  simp only [Real.norm_eq_abs] at hMH
  have hH_meas : AEStronglyMeasurable H (volume.restrict (Set.Ioc 0 t)) := by
    simpa [uIoc_of_le ht0] using hH_int_t.aestronglyMeasurable
  refine ⟨hH_int_t, MeasureTheory.intervalIntegrable_div_sqrt_sub_of_bounded ht0 (B := max MH 0)
    hH_meas fun s hs ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (hH_nn s ⟨hs.1.le, hs.2.trans htT'⟩)]
  exact ((abs_le.mp (hMH s ⟨hs.1.le, hs.2.trans htT'⟩)).2).trans (le_max_left _ _)

private lemma integral_abs_le_sqrt_volterra {T₀ T' t C_c B : ℝ}
    (ht0 : 0 ≤ t) (htT' : t ≤ T') (hT'T : T' ≤ T₀) (hC_c : 0 ≤ C_c)
    {f H : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 t)
    (hH_cont : ContinuousOn H (Set.Icc 0 T')) (hH_nn : ∀ s ∈ Set.Icc 0 T', 0 ≤ H s)
    (hpt : ∀ᵐ s ∂volume, s ∈ Set.Ioc 0 t →
      |f s| ≤ C_c / Real.sqrt (t - s) + B * (H s / Real.sqrt (t - s))) :
    |∫ s in (0 : ℝ)..t, f s| ≤
      2 * Real.sqrt T₀ * C_c + B * ∫ s in (0 : ℝ)..t, H s / Real.sqrt (t - s) := by
  obtain ⟨_, hH_sub_int⟩ := intervalIntegrable_div_sqrt_sub_of_continuousOn ht0 htT' hH_cont hH_nn
  have h1 : IntervalIntegrable (fun s ↦ C_c / Real.sqrt (t - s)) volume 0 t :=
    ((MeasureTheory.intervalIntegrable_inv_sqrt_sub ht0).const_mul C_c).congr fun _ _ ↦ by ring
  have hmono : ∫ s in (0 : ℝ)..t, |f s| ≤
      ∫ s in (0 : ℝ)..t, (C_c / Real.sqrt (t - s) + B * (H s / Real.sqrt (t - s))) := by
    rw [intervalIntegral.integral_of_le ht0, intervalIntegral.integral_of_le ht0]
    exact setIntegral_mono_ae_restrict hf.abs.1 (h1.add (hH_sub_int.const_mul B)).1
      ((ae_restrict_iff' measurableSet_Ioc).mpr hpt)
  have h1_eq : ∫ s in (0 : ℝ)..t, C_c / Real.sqrt (t - s) =
      C_c * ∫ s in (0 : ℝ)..t, (Real.sqrt (t - s))⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hsplit : ∫ s in (0 : ℝ)..t, (C_c / Real.sqrt (t - s) + B * (H s / Real.sqrt (t - s))) =
      (C_c * ∫ s in (0 : ℝ)..t, (Real.sqrt (t - s))⁻¹) +
        B * ∫ s in (0 : ℝ)..t, H s / Real.sqrt (t - s) := by
    rw [intervalIntegral.integral_add h1 (hH_sub_int.const_mul B), h1_eq,
      intervalIntegral.integral_const_mul]
  have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume) ht0 (f := f)
  have hmul := mul_le_mul_of_nonneg_left (integral_inv_sqrt_sub_le ht0 (htT'.trans hT'T)) hC_c
  linarith only [habs, hmono, hsplit, hmul, mul_comm C_c (2 * Real.sqrt T₀)]

private lemma integral_abs_le_const_add_sqrt_volterra {T₀ T' t C_0 C_1 : ℝ}
    (ht0 : 0 ≤ t) (htT' : t ≤ T') (hT'T : T' ≤ T₀) (hC_0 : 0 ≤ C_0) (hC_1 : 0 ≤ C_1)
    {f H : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 t)
    (hH_cont : ContinuousOn H (Set.Icc 0 T')) (hH_nn : ∀ s ∈ Set.Icc 0 T', 0 ≤ H s)
    (hpt : ∀ s ∈ Set.Icc 0 t, |f s| ≤ C_0 + C_1 * H s) :
    |∫ s in (0 : ℝ)..t, f s| ≤
      T₀ * C_0 + Real.sqrt T₀ * C_1 * ∫ s in (0 : ℝ)..t, H s / Real.sqrt (t - s) := by
  obtain ⟨hH_int_t, hH_sub_int⟩ :=
    intervalIntegrable_div_sqrt_sub_of_continuousOn ht0 htT' hH_cont hH_nn
  have hmono := intervalIntegral.integral_mono_on ht0 hf.abs
    (intervalIntegrable_const.add (hH_int_t.const_mul C_1)) hpt
  have hadd : ∫ s in (0 : ℝ)..t, (C_0 + C_1 * H s) = t * C_0 + C_1 * ∫ s in (0 : ℝ)..t, H s := by
    rw [intervalIntegral.integral_add intervalIntegrable_const (hH_int_t.const_mul _),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, intervalIntegral.integral_const_mul]
  have hae_ne : ∀ᵐ s ∂volume, s ≠ t := ae_iff.mpr (by simp)
  have h_sqrt : ∫ s in (0 : ℝ)..t, H s ≤
      Real.sqrt T₀ * ∫ s in (0 : ℝ)..t, H s / Real.sqrt (t - s) := by
    have hpt_s : ∀ᵐ s ∂volume, s ∈ Set.Ioc 0 t →
        H s ≤ Real.sqrt T₀ * (H s / Real.sqrt (t - s)) := by
      filter_upwards [hae_ne] with s hst hs
      have hsq_pos : 0 < Real.sqrt (t - s) :=
        Real.sqrt_pos.mpr (sub_pos.mpr (lt_of_le_of_ne hs.2 hst))
      exact (mul_div_cancel₀ _ hsq_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (by linarith [hs.1, htT', hT'T]))
        (div_nonneg (hH_nn s ⟨hs.1.le, hs.2.trans htT'⟩) hsq_pos.le))
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht0,
      intervalIntegral.integral_of_le ht0]
    exact setIntegral_mono_ae_restrict hH_int_t.1 (hH_sub_int.const_mul (Real.sqrt T₀)).1
      ((ae_restrict_iff' measurableSet_Ioc).mpr hpt_s)
  have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume) ht0 (f := f)
  linarith only [habs, hmono, hadd, mul_le_mul_of_nonneg_right (htT'.trans hT'T) hC_0,
    mul_le_mul_of_nonneg_left h_sqrt hC_1]

private lemma sSup_abs_Ioo_props {a T' : ℝ} (ha : 0 < a)
    {G : ℝ → ℝ → ℝ} (hG : ContinuousOn (Function.uncurry G) (Set.Icc (-a) a ×ˢ Set.Icc 0 T')) :
    ContinuousOn (fun t ↦ sSup ((fun x ↦ |G x t|) '' Set.Ioo (-a) a)) (Set.Icc 0 T') ∧
      (∀ t ∈ Set.Icc 0 T', 0 ≤ sSup ((fun x ↦ |G x t|) '' Set.Ioo (-a) a)) ∧
      (∀ t ∈ Set.Icc 0 T', ∀ y ∈ Set.Icc (-a) a,
        |G y t| ≤ sSup ((fun x ↦ |G x t|) '' Set.Ioo (-a) a)) ∧
      (∀ t ∈ Set.Icc 0 T', ∀ {B : ℝ}, (∀ x ∈ Set.Ioo (-a) a, |G x t| ≤ B) →
        sSup ((fun x ↦ |G x t|) '' Set.Ioo (-a) a) ≤ B) := by
  have hne : (Set.Ioo (-a) a).Nonempty := ⟨0, by linarith, by linarith⟩
  have hbdd : ∀ t ∈ Set.Icc 0 T', BddAbove ((fun x ↦ |G x t|) '' Set.Ioo (-a) a) := fun t ht ↦
    bddAbove_image_abs_of_continuousOn (continuousOn_slice hG t ht)
  refine ⟨continuousOn_sSup_abs_of_continuousOn_prod ha hG,
    fun t ht ↦ (abs_nonneg _).trans (le_csSup (hbdd t ht) ⟨0, ⟨by linarith, by linarith⟩, rfl⟩),
    fun t ht y hy ↦ abs_le_of_Ioo_of_continuousOn ha (continuousOn_slice hG t ht)
      (fun z hz ↦ le_csSup (hbdd t ht) ⟨z, hz, rfl⟩) y hy,
    fun t _ _ hbd ↦ csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hbd x hx)⟩

end CalculusAndSemigroupHelpers

section Proposition7

private lemma step1_bound_utx_uxxx {a T₀ p q β C₀ Cu C₁_bd : ℝ}
    (ha : 0 < a) (hT₀ : 0 < T₀) (hp2 : 2 ≤ p) (hq2 : 2 ≤ q)
    (hC₀ : 0 ≤ C₀) (hCu : 0 ≤ Cu) (hC₁ : 0 ≤ C₁_bd) :
    ∃ M_w M_v : ℝ, 0 ≤ M_w ∧ 0 ≤ M_v ∧ ∀ {u u_t u_tt : ℝ → ℝ → ℝ},
      (∀ t ∈ Set.Icc 0 T₀, u (-a) t = 0 ∧ u a t = 0) →
      (∀ t ∈ Set.Icc 0 T₀, ∀ x ∈ Set.Ioo (-a) a,
        u_t x t = iteratedDeriv 2 (fun y ↦ u y t) x +
          |u x t| ^ (p - 1) * u x t + β * |deriv (fun y ↦ u y t) x| ^ q) →
      (∀ t ∈ Set.Icc 0 T₀, ContDiffOn ℝ 4 (fun y ↦ u y t) (Set.Icc (-a) a)) →
      (∀ t ∈ Set.Icc 0 T₀, ContDiffOn ℝ 2 (fun y ↦ u_t y t) (Set.Icc (-a) a)) →
      (∀ x ∈ Set.Icc (-a) a, ∀ t ∈ Set.Icc 0 T₀,
        HasDerivWithinAt (fun s ↦ u x s) (u_t x t) (Set.Icc 0 T₀) t) →
      (∀ x ∈ Set.Icc (-a) a, ∀ t ∈ Set.Icc 0 T₀,
        HasDerivWithinAt (fun s ↦ u_t x s) (u_tt x t) (Set.Icc 0 T₀) t) →
      (∀ x ∈ Set.Ioo (-a) a, ∀ t ∈ Set.Icc 0 T₀,
        HasDerivWithinAt (fun s ↦ deriv (fun y ↦ u y s) x)
          (deriv (fun y ↦ u_t y t) x) (Set.Icc 0 T₀) t) →
      (∀ x ∈ Set.Ioo (-a) a, ∀ t ∈ Set.Icc 0 T₀,
        HasDerivWithinAt (fun s ↦ iteratedDeriv 2 (fun y ↦ u y s) x)
          (iteratedDeriv 2 (fun y ↦ u_t y t) x) (Set.Icc 0 T₀) t) →
      ContinuousOn (Function.uncurry u) (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀) →
      ContinuousOn (Function.uncurry fun y s ↦ derivWithin (fun z ↦ u z s) (Set.Icc (-a) a) y)
        (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀) →
      ContinuousOn (Function.uncurry u_t) (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀) →
      ContinuousOn (Function.uncurry fun y s ↦ derivWithin (fun z ↦ u_t z s) (Set.Icc (-a) a) y)
        (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀) →
      ContinuousOn (Function.uncurry u_tt) (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀) →
      (∀ x ∈ Set.Ioo (-a) a,
        |iteratedDeriv 3 (fun y ↦ u y 0) x| ≤ C₀ ∧
        |iteratedDeriv 4 (fun y ↦ u y 0) x| ≤ C₀) →
      (∀ t ∈ Set.Icc 0 T₀, ∀ x ∈ Set.Icc (-a) a,
        |u x t| ≤ Cu ∧ |derivWithin (fun y ↦ u y t) (Set.Icc (-a) a) x| ≤ Cu ∧
        |iteratedDerivWithin 2 (fun y ↦ u y t) (Set.Icc (-a) a) x| ≤ C₁_bd ∧
        |u_t x t| ≤ C₁_bd) →
      (∀ t ∈ Set.Icc 0 T₀, ∀ y ∈ Set.Icc (-a) a,
        |derivWithin (fun z ↦ u_t z t) (Set.Icc (-a) a) y| ≤ M_w) ∧
      (∀ t ∈ Set.Icc 0 T₀, ∀ x ∈ Set.Ioo (-a) a,
        |iteratedDeriv 3 (fun y ↦ u y t) x| ≤ M_v) := by
  have hp_pos : 0 < p := by linarith
  let M_w0 : ℝ := C₀ + p * Cu ^ p + q * |β| * Cu ^ (q - 1) * C₁_bd
  have hM_w0_nn : 0 ≤ M_w0 := by positivity
  obtain ⟨C_grad, hCg_pos, hCg_bd⟩ := deriv_dirichletHeatSemigroup_le
  let C_c : ℝ := C_grad * (p * Cu ^ (p - 1) * C₁_bd)
  let A₁ : ℝ := M_w0 + 2 * Real.sqrt T₀ * C_c
  let B₁ : ℝ := C_grad * (q * |β| * Cu ^ (q - 1))
  have ⟨hC_c_nn, hA₁_nn, hB₁_nn⟩ : 0 ≤ C_c ∧ 0 ≤ A₁ ∧ 0 ≤ B₁ :=
    ⟨by positivity, by positivity, by positivity⟩
  obtain ⟨M_w, hM_w_nn, hM_w_all⟩ := singular_volterra_gronwall hT₀ hA₁_nn hB₁_nn
  let M_v : ℝ := M_w + p * Cu ^ p + q * |β| * Cu ^ (q - 1) * C₁_bd
  refine ⟨M_w, M_v, hM_w_nn, by positivity, fun {u u_t u_tt} hbdry hpde hu_c4 hut_c2 hu_dt
      hut_dt hux_dt huxx_dt hu_cont hux_cont hut_cont hutx_cont hutt_cont hu0_c4 hu_c2_bd ↦ ?_⟩
  let u_x : ℝ → ℝ → ℝ := fun y s ↦ derivWithin (fun z ↦ u z s) (Set.Icc (-a) a) y
  let u_xx : ℝ → ℝ → ℝ := fun y s ↦ iteratedDerivWithin 2 (fun z ↦ u z s) (Set.Icc (-a) a) y
  let u_tx : ℝ → ℝ → ℝ := fun y s ↦ derivWithin (fun z ↦ u_t z s) (Set.Icc (-a) a) y
  have hux_eq : ∀ s ∈ Set.Icc 0 T₀, ∀ y ∈ Set.Ioo (-a) a, u_x y s = deriv (fun z ↦ u z s) y :=
    fun s hs y hy ↦ derivWithin_Icc_eq_deriv
      ((hu_c4 s hs).contDiffAt (Icc_mem_nhds hy.1 hy.2) |>.differentiableAt (by norm_num)) hy
  have huxx_eq : ∀ s ∈ Set.Icc 0 T₀, ∀ y ∈ Set.Ioo (-a) a,
      u_xx y s = iteratedDeriv 2 (fun z ↦ u z s) y :=
    fun s hs y hy ↦ iteratedDerivWithin_eq_iteratedDeriv_Ioo (hu_c4 s hs) (by norm_num) hy
  have hutx_eq : ∀ s ∈ Set.Icc 0 T₀, ∀ y ∈ Set.Ioo (-a) a, u_tx y s = deriv (fun z ↦ u_t z s) y :=
    fun s hs y hy ↦ derivWithin_Icc_eq_deriv
      ((hut_c2 s hs).contDiffAt (Icc_mem_nhds hy.1 hy.2) |>.differentiableAt (by norm_num)) hy
  have hut_neg : ∀ s ∈ Set.Icc 0 T₀, u_t (-a) s = 0 := eq_zero_of_hasDerivWithinAt_Icc_zero hT₀
    (fun s hs ↦ (hbdry s hs).1) (hu_dt (-a) ⟨le_rfl, by linarith⟩)
  have hut_pos : ∀ s ∈ Set.Icc 0 T₀, u_t a s = 0 := eq_zero_of_hasDerivWithinAt_Icc_zero hT₀
    (fun s hs ↦ (hbdry s hs).2) (hu_dt a ⟨by linarith, le_rfl⟩)
  let F_w : ℝ → ℝ → ℝ := fun y s ↦
    p * |u y s| ^ (p - 1) * u_t y s + β * q * |u_x y s| ^ (q - 2) * u_x y s * u_tx y s
  have hFw_cont : ContinuousOn (Function.uncurry F_w) (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀) := by
    have h1 := ((continuousOn_const (c := p)).mul ((continuous_abs_rpow
      (by linarith : 0 < p - 1)).comp_continuousOn hu_cont)).mul hut_cont
    have h2 := ((continuousOn_const (c := β * q)).mul ((continuous_abs_rpow_sub_two_mul
      (by linarith : 1 < q)).comp_continuousOn hux_cont)).mul hutx_cont
    exact (h1.add h2).congr fun _ _ ↦ by
      dsimp only [Function.uncurry, F_w, u_x, u_tx, Pi.add_apply, Pi.mul_apply, Function.comp_def]
      ring
  have hduh_w : ∀ t ∈ Set.Icc 0 T₀, ∀ x ∈ Set.Ioo (-a) a,
      u_t x t = dirichletHeatSemigroup a t (fun y ↦ u_t y 0) x +
        ∫ s in (0 : ℝ)..t, dirichletHeatSemigroup a (t - s) (fun y ↦ F_w y s) x :=
    duhamel_formula_of_dirichlet ha hut_cont hut_neg hut_pos
      (fun s hs ↦ hut_c2 s (Ioo_subset_Icc_self hs))
      (fun y hy s hs ↦ (hut_dt y (Ioo_subset_Icc_self hy) s (Ioo_subset_Icc_self hs)).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2))
      hutt_cont hFw_cont fun s hs y hy ↦ by
        have hs_cc := Ioo_subset_Icc_self hs
        have hpt := pde_time_deriv_eq hT₀ hp2 hq2 hpde hu_dt hut_dt hux_dt huxx_dt hy hs_cc
        dsimp only [F_w]; rw [hux_eq s hs_cc y hy, hutx_eq s hs_cc y hy]; linarith only [hpt]
  have hutx_diff_bd : ∀ s ∈ Set.Icc 0 T₀, ∀ y ∈ Set.Ioo (-a) a,
      |p * |u y s| ^ (p - 1) * u_x y s +
        β * q * |u_x y s| ^ (q - 2) * u_x y s * u_xx y s| ≤
      p * Cu ^ p + q * |β| * Cu ^ (q - 1) * C₁_bd := fun s hs y hy ↦ by
    obtain ⟨huy, huxy, huxxy, _⟩ := hu_c2_bd s hs y (Ioo_subset_Icc_self hy)
    have h1 := abs_Fw_le (β := β) hp2 hq2 hCu hCu hC₁ huy huxy huxy huxxy
    have h2 := mul_le_mul_of_nonneg_left (rpow_sub_one_mul_self_le hp_pos hCu) hp_pos.le
    linarith only [h1, h2]
  have hutx0_bd : ∀ y ∈ Set.Icc (-a) a, |u_tx y 0| ≤ M_w0 := by
    refine abs_le_of_Ioo_of_continuousOn ha
      (continuousOn_slice hutx_cont 0 ⟨le_rfl, hT₀.le⟩) fun y hy ↦ ?_
    have h0 : (0 : ℝ) ∈ Set.Icc 0 T₀ := ⟨le_rfl, hT₀.le⟩
    rw [hutx_eq 0 h0 y hy, pde_space_deriv_eq hp2 hq2 (hu_c4 0 h0) (hut_c2 0 h0) (hpde 0 h0) hy,
      ← hux_eq 0 h0 y hy, ← huxx_eq 0 h0 y hy, add_assoc]
    exact ((abs_add_le _ _).trans (add_le_add (hu0_c4 y hy).1
      (hutx_diff_bd 0 h0 y hy))).trans_eq (by dsimp [M_w0]; ring)
  let W : ℝ → ℝ := fun t ↦ sSup ((fun x ↦ |u_tx x t|) '' Set.Ioo (-a) a)
  obtain ⟨hW_cont, hW_nn, hW_cc_le, hW_le⟩ := sSup_abs_Ioo_props ha hutx_cont
  have hW_ineq : ∀ t ∈ Set.Icc 0 T₀,
      W t ≤ A₁ + B₁ * ∫ s in (0 : ℝ)..t, W s / Real.sqrt (t - s) := by
    refine fun t ht ↦ hW_le t ht fun x hx ↦ ?_
    change |u_tx x t| ≤ A₁ + B₁ * ∫ s in (0 : ℝ)..t, W s / Real.sqrt (t - s)
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [intervalIntegral.integral_same, mul_zero, add_zero]
      dsimp only [A₁]
      linarith only [hutx0_bd x (Ioo_subset_Icc_self hx),
        show 0 ≤ 2 * Real.sqrt T₀ * C_c by positivity]
    · rw [hutx_eq t ht x hx]
      have hcd0 := contDiff_dirichletHeatSemigroup ha ht_pos
        (continuousOn_slice hut_cont 0 ⟨le_rfl, hT₀.le⟩)
      obtain ⟨hI_int, hI_deriv⟩ :=
        hasDerivAt_integral_dirichletHeatSemigroup ha ht_pos ht.2 hFw_cont hx
      have hhd_sum : HasDerivAt (fun w ↦ dirichletHeatSemigroup a t (fun y ↦ u_t y 0) w +
            ∫ s in (0 : ℝ)..t, dirichletHeatSemigroup a (t - s) (fun y ↦ F_w y s) w) _ x :=
        ((hcd0.differentiable (by simp) x).hasDerivAt).add hI_deriv
      have h_ev : (fun w ↦ u_t w t) =ᶠ[𝓝 x] fun w ↦
          dirichletHeatSemigroup a t (fun y ↦ u_t y 0) w +
            ∫ s in (0 : ℝ)..t, dirichletHeatSemigroup a (t - s) (fun y ↦ F_w y s) w :=
        Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun z hz ↦ hduh_w t ht z hz
      rw [h_ev.deriv_eq, hhd_sum.deriv]
      have hinit_bd : |deriv (fun z ↦ dirichletHeatSemigroup a t (fun y ↦ u_t y 0) z) x| ≤ M_w0 :=
        abs_deriv_dirichletHeatSemigroup_le_of_derivWithin ha ht.1
          ((hut_c2 0 ⟨le_rfl, hT₀.le⟩).of_le (by norm_num)) (hut_neg 0 ⟨le_rfl, hT₀.le⟩)
          (hut_pos 0 ⟨le_rfl, hT₀.le⟩) hutx0_bd hx
      have hae_ne : ∀ᵐ s ∂volume, s ≠ t := ae_iff.mpr (by simp)
      have hpt_grad : ∀ᵐ s ∂volume, s ∈ Set.Ioc 0 t →
          |deriv (fun z ↦ dirichletHeatSemigroup a (t - s) (fun y ↦ F_w y s) z) x| ≤
            C_c / Real.sqrt (t - s) + B₁ * (W s / Real.sqrt (t - s)) := by
        filter_upwards [hae_ne] with s hst hs
        have hsT : s ∈ Set.Icc 0 T₀ := ⟨hs.1.le, hs.2.trans ht.2⟩
        have hFw_bd : ∀ y ∈ Set.Icc (-a) a,
            |F_w y s| ≤ p * Cu ^ (p - 1) * C₁_bd + q * |β| * Cu ^ (q - 1) * W s := fun y hy ↦ by
          obtain ⟨huy, huxy, _, huty⟩ := hu_c2_bd s hsT y hy
          exact abs_Fw_le hp2 hq2 hCu hC₁ (hW_nn s hsT) huy huxy huty (hW_cc_le s hsT y hy)
        have hWs := hW_nn s hsT
        exact (hCg_bd ha (sub_pos.mpr (lt_of_le_of_ne hs.2 hst)) (by positivity)
          (continuousOn_slice hFw_cont s hsT) hFw_bd x hx).trans_eq (by dsimp [C_c, B₁]; ring)
      have h_int_bd := integral_abs_le_sqrt_volterra ht.1 ht.2 le_rfl hC_c_nn hI_int
        hW_cont hW_nn hpt_grad
      have ha1 := (abs_add_le _ _).trans (add_le_add hinit_bd h_int_bd)
      dsimp only [A₁]; linarith only [ha1]
  have hM_w := hM_w_all hW_cont hW_nn hW_ineq
  have hutx_bd : ∀ t ∈ Set.Icc 0 T₀, ∀ y ∈ Set.Icc (-a) a, |u_tx y t| ≤ M_w := fun t ht y hy ↦
    (hW_cc_le t ht y hy).trans (hM_w t ht)
  refine ⟨hutx_bd, fun t ht x hx ↦ ?_⟩
  have h_eq := pde_space_deriv_eq hp2 hq2 (hu_c4 t ht) (hut_c2 t ht) (hpde t ht) hx
  have h_uxxx : iteratedDeriv 3 (fun y ↦ u y t) x = u_tx x t -
      (p * |u x t| ^ (p - 1) * u_x x t + β * q * |u_x x t| ^ (q - 2) * u_x x t * u_xx x t) := by
    rw [hutx_eq t ht x hx, hux_eq t ht x hx, huxx_eq t ht x hx]; linarith only [h_eq]
  rw [h_uxxx]
  exact (abs_sub _ _).trans (by
    dsimp [M_v]; linarith only [hutx_bd t ht x (Ioo_subset_Icc_self hx), hutx_diff_bd t ht x hx])

/-- **Appendix A Proposition A.1, part (ii) (`\label{prop:reg}`, `Num14.tex` lines 1028–1042,
proof lines 1069–1109)**: let $\Omega = (-a, a)$ ($a > 0$), $T_0 > 0$, $p, q \ge 2$, $\beta \in
\mathbb{R}$, and suppose $u$ is a classical $C^{4, 2}$ solution of Eq. (61) (`\eqref{eq:p}`)
$u_t = u_{xx} + |u|^{p - 1} u + \beta |u_x|^q$ on $(-a, a) \times (0, T_0)$ with Dirichlet boundary
condition $u(\pm a, t) = 0$. Assuming $\|u_0\|_{\mathcal{C}^4([-a, a])} \le C_0$ and
$\|u\|_{\mathcal{C}([-a, a] \times [0, T_0])} + \|u_x\|_{\mathcal{C}([-a, a] \times [0, T_0])}
\le C_u$, there exists $C > 0$ depending only on $(a, T_0, p, q, \beta, C_0, C_u)$ such that
$$\|u_{xxx}(t)\|_{L^\infty(-a, a)} + \|u_{xxxx}(t)\|_{L^\infty(-a, a)} +
  \|u_{tt}(t)\|_{L^\infty(-a, a)} \le C \qquad \forall t \in [0, T_0].$$ -/
theorem proposition_7_parabolic_regularity_part2 {a T₀ p q β C₀ Cu : ℝ}
    (ha : 0 < a) (hT₀ : 0 < T₀) (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (hC₀ : 0 ≤ C₀) (hCu : 0 ≤ Cu) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u u_t u_tt : ℝ → ℝ → ℝ},
      (∀ t ∈ Set.Icc 0 T₀, u (-a) t = 0 ∧ u a t = 0) →
      (∀ t ∈ Set.Icc 0 T₀, ∀ x ∈ Set.Ioo (-a) a,
        u_t x t = iteratedDeriv 2 (fun y ↦ u y t) x +
          |u x t| ^ (p - 1) * u x t + β * |deriv (fun y ↦ u y t) x| ^ q) →
      (∀ t ∈ Set.Icc 0 T₀, ContDiffOn ℝ 4 (fun y ↦ u y t) (Set.Icc (-a) a)) →
      (∀ t ∈ Set.Icc 0 T₀, ContDiffOn ℝ 2 (fun y ↦ u_t y t) (Set.Icc (-a) a)) →
      (∀ x ∈ Set.Icc (-a) a, ∀ t ∈ Set.Icc 0 T₀,
        HasDerivWithinAt (fun s ↦ u x s) (u_t x t) (Set.Icc 0 T₀) t) →
      (∀ x ∈ Set.Icc (-a) a, ∀ t ∈ Set.Icc 0 T₀,
        HasDerivWithinAt (fun s ↦ u_t x s) (u_tt x t) (Set.Icc 0 T₀) t) →
      (∀ x ∈ Set.Ioo (-a) a, ∀ t ∈ Set.Icc 0 T₀,
        HasDerivWithinAt (fun s ↦ deriv (fun y ↦ u y s) x)
          (deriv (fun y ↦ u_t y t) x) (Set.Icc 0 T₀) t) →
      (∀ x ∈ Set.Ioo (-a) a, ∀ t ∈ Set.Icc 0 T₀,
        HasDerivWithinAt (fun s ↦ iteratedDeriv 2 (fun y ↦ u y s) x)
          (iteratedDeriv 2 (fun y ↦ u_t y t) x) (Set.Icc 0 T₀) t) →
      ContinuousOn (Function.uncurry u) (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀) →
      ContinuousOn (Function.uncurry fun y s ↦ derivWithin (fun z ↦ u z s) (Set.Icc (-a) a) y)
        (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀) →
      ContinuousOn (Function.uncurry fun y s ↦
          iteratedDerivWithin 2 (fun z ↦ u z s) (Set.Icc (-a) a) y)
        (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀) →
      ContinuousOn (Function.uncurry u_t) (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀) →
      ContinuousOn (Function.uncurry fun y s ↦ derivWithin (fun z ↦ u_t z s) (Set.Icc (-a) a) y)
        (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀) →
      ContinuousOn (Function.uncurry u_tt) (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀) →
      ((∀ x ∈ Set.Icc (-a) a,
          |iteratedDerivWithin 2 (fun y ↦ u y 0) (Set.Icc (-a) a) x| ≤ C₀) ∧
        (∀ x ∈ Set.Ioo (-a) a,
          |iteratedDeriv 3 (fun y ↦ u y 0) x| ≤ C₀ ∧
          |iteratedDeriv 4 (fun y ↦ u y 0) x| ≤ C₀)) →
      (∀ t ∈ Set.Icc 0 T₀, ∀ x ∈ Set.Icc (-a) a,
        |u x t| + |derivWithin (fun y ↦ u y t) (Set.Icc (-a) a) x| ≤ Cu) →
      ∀ t ∈ Set.Icc 0 T₀, ∀ x ∈ Set.Ioo (-a) a,
        |iteratedDeriv 3 (fun y ↦ u y t) x| + |iteratedDeriv 4 (fun y ↦ u y t) x| +
          |u_tt x t| ≤ C := by
  obtain ⟨C₁_bd, hC₁_pos, hpart1⟩ := proposition_7_parabolic_regularity_part1
    (p := p) (q := q) (β := β) ha hT₀ (by linarith) (by linarith) hC₀ hCu
  have hC₁ : 0 ≤ C₁_bd := hC₁_pos.le
  obtain ⟨M_w, M_v, hM_w, hM_v, hstep1⟩ := step1_bound_utx_uxxx ha hT₀ hp2 hq2 hC₀ hCu hC₁
  have ⟨hp_pos, hq_pos, hp1_nn, hq1_nn, hq2_nn⟩ :
      0 < p ∧ 0 < q ∧ 0 ≤ p - 1 ∧ 0 ≤ q - 1 ∧ 0 ≤ q - 2 :=
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨C_grad, hCg_pos, hCg_bd⟩ := dirichletHeatSemigroupGrad_sup_le
  let M_θ0 : ℝ := C₀ + p * (p - 1) * Cu ^ (p - 2) * Cu ^ 2 + p * Cu ^ (p - 1) * C₁_bd +
    |β| * (q * (q - 1) * Cu ^ (q - 2) * C₁_bd ^ 2 + q * Cu ^ (q - 1) * C₀) +
    (p * Cu ^ (p - 1) * C₁_bd + q * |β| * Cu ^ (q - 1) * M_w)
  have hM_θ0_nn : 0 ≤ M_θ0 := by
    have h1 : 0 ≤ q * (q - 1) * Cu ^ (q - 2) * C₁_bd ^ 2 + q * Cu ^ (q - 1) * C₀ := by positivity
    positivity
  let C_F2_const : ℝ :=
    p * (p - 1) * Cu ^ (p - 2) * C₁_bd ^ 2 + |β| * q * (q - 1) * Cu ^ (q - 2) * M_w ^ 2
  let C_F2_lin : ℝ := p * Cu ^ (p - 1) + |β| * q * (q - 1) * Cu ^ (q - 2) * C₁_bd
  let A₂ : ℝ := (M_θ0 + 1) + T₀ * C_F2_const
  let B₂ : ℝ := C_grad * (q * |β| * Cu ^ (q - 1)) + Real.sqrt T₀ * C_F2_lin
  have hC_F2_const_nn : 0 ≤ C_F2_const := by positivity
  have hC_F2_lin_nn : 0 ≤ C_F2_lin := by positivity
  obtain ⟨M_θ, hM_θ_nn, hM_θ_all⟩ := singular_volterra_gronwall_le hT₀
    (by positivity : 0 ≤ A₂) (by positivity : 0 ≤ B₂)
  let M_4 : ℝ := M_θ + p * Cu ^ (p - 1) * C₁_bd + q * |β| * Cu ^ (q - 1) * M_w +
    p * (p - 1) * Cu ^ (p - 2) * Cu ^ 2 + p * Cu ^ (p - 1) * C₁_bd +
    |β| * (q * (q - 1) * Cu ^ (q - 2) * C₁_bd ^ 2 + q * Cu ^ (q - 1) * M_v)
  have hM_4_nn : 0 ≤ M_4 := by
    have h1 : 0 ≤ q * (q - 1) * Cu ^ (q - 2) * C₁_bd ^ 2 + q * Cu ^ (q - 1) * M_v := by positivity
    positivity
  refine ⟨M_v + M_4 + M_θ + 1, by positivity,
    fun {u u_t u_tt} hbdry hpde hu_c4 hut_c2 hu_dt hut_dt hux_dt huxx_dt
      hu_cont hux_cont huxx_cont hut_cont hutx_cont hutt_cont hu0_c4 hu_bd ↦ ?_⟩
  have hpart1_bd : ∀ t ∈ Set.Icc 0 T₀, ∀ x ∈ Set.Ioo (-a) a,
      |iteratedDeriv 2 (fun y ↦ u y t) x| + |u_t x t| ≤ C₁_bd :=
    hpart1 hbdry hpde (fun t ht ↦ (hu_c4 t ht).of_le (by norm_num))
      (fun x hx t ht ↦ (hu_dt x (Ioo_subset_Icc_self hx)
        t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      hu_cont hux_cont huxx_cont hut_cont hu0_c4.1 hu_bd
  have hu_c2_bd : ∀ t ∈ Set.Icc 0 T₀, ∀ x ∈ Set.Icc (-a) a,
      |u x t| ≤ Cu ∧ |derivWithin (fun y ↦ u y t) (Set.Icc (-a) a) x| ≤ Cu ∧
      |iteratedDerivWithin 2 (fun y ↦ u y t) (Set.Icc (-a) a) x| ≤ C₁_bd ∧
      |u_t x t| ≤ C₁_bd := fun t ht x hx ↦ by
    refine ⟨by linarith [hu_bd t ht x hx,
        abs_nonneg (derivWithin (fun y ↦ u y t) (Set.Icc (-a) a) x)],
      by linarith [hu_bd t ht x hx, abs_nonneg (u x t)], ?_, ?_⟩
    · refine abs_le_of_Ioo_of_continuousOn ha (continuousOn_slice huxx_cont t ht)
        (fun y hy ↦ ?_) x hx
      rw [iteratedDerivWithin_eq_iteratedDeriv_Ioo (hu_c4 t ht) (by norm_num) hy]
      linarith [hpart1_bd t ht y hy, abs_nonneg (u_t y t)]
    · refine abs_le_of_Ioo_of_continuousOn ha (continuousOn_slice hut_cont t ht)
        (fun y hy ↦ ?_) x hx
      linarith [hpart1_bd t ht y hy, abs_nonneg (iteratedDeriv 2 (fun z ↦ u z t) y)]
  obtain ⟨hutx_bd, huxxx_bd⟩ := hstep1 hbdry hpde hu_c4 hut_c2 hu_dt hut_dt hux_dt huxx_dt
    hu_cont hux_cont hut_cont hutx_cont hutt_cont hu0_c4.2 hu_c2_bd
  have hud := uniqueDiffOn_Icc (by linarith : -a < a)
  let u_x : ℝ → ℝ → ℝ := fun y s ↦ derivWithin (fun z ↦ u z s) (Set.Icc (-a) a) y
  let u_xx : ℝ → ℝ → ℝ := fun y s ↦ iteratedDerivWithin 2 (fun z ↦ u z s) (Set.Icc (-a) a) y
  let u_tx : ℝ → ℝ → ℝ := fun y s ↦ derivWithin (fun z ↦ u_t z s) (Set.Icc (-a) a) y
  have hux_eq : ∀ s ∈ Set.Icc 0 T₀, ∀ y ∈ Set.Ioo (-a) a, u_x y s = deriv (fun z ↦ u z s) y :=
    fun s hs y hy ↦ derivWithin_Icc_eq_deriv
      ((hu_c4 s hs).contDiffAt (Icc_mem_nhds hy.1 hy.2) |>.differentiableAt (by norm_num)) hy
  have huxx_eq : ∀ s ∈ Set.Icc 0 T₀, ∀ y ∈ Set.Ioo (-a) a,
      u_xx y s = iteratedDeriv 2 (fun z ↦ u z s) y :=
    fun s hs y hy ↦ iteratedDerivWithin_eq_iteratedDeriv_Ioo (hu_c4 s hs) (by norm_num) hy
  have hutx_eq : ∀ s ∈ Set.Icc 0 T₀, ∀ y ∈ Set.Ioo (-a) a, u_tx y s = deriv (fun z ↦ u_t z s) y :=
    fun s hs y hy ↦ derivWithin_Icc_eq_deriv
      ((hut_c2 s hs).contDiffAt (Icc_mem_nhds hy.1 hy.2) |>.differentiableAt (by norm_num)) hy
  have hutt_bd : ∀ t ∈ Set.Icc 0 T₀, ∀ x ∈ Set.Ioo (-a) a, |u_tt x t| ≤ M_θ := by
    have hut_neg : ∀ s ∈ Set.Icc 0 T₀, u_t (-a) s = 0 := eq_zero_of_hasDerivWithinAt_Icc_zero hT₀
      (fun s hs ↦ (hbdry s hs).1) (hu_dt (-a) ⟨le_rfl, by linarith⟩)
    have hut_pos : ∀ s ∈ Set.Icc 0 T₀, u_t a s = 0 := eq_zero_of_hasDerivWithinAt_Icc_zero hT₀
      (fun s hs ↦ (hbdry s hs).2) (hu_dt a ⟨by linarith, le_rfl⟩)
    let F_w : ℝ → ℝ → ℝ := fun y s ↦
      p * |u y s| ^ (p - 1) * u_t y s + β * q * |u_x y s| ^ (q - 2) * u_x y s * u_tx y s
    have hFw_bd : ∀ s ∈ Set.Icc 0 T₀, ∀ y ∈ Set.Icc (-a) a,
        |F_w y s| ≤ p * Cu ^ (p - 1) * C₁_bd + q * |β| * Cu ^ (q - 1) * M_w := fun s hs y hy ↦ by
      obtain ⟨huy, huxy, _, huty⟩ := hu_c2_bd s hs y hy
      exact abs_Fw_le hp2 hq2 hCu hC₁ hM_w huy huxy huty (hutx_bd s hs y hy)
    have hutt0_bd : ∀ y ∈ Set.Icc (-a) a, |u_tt y 0| ≤ M_θ0 := by
      refine abs_le_of_Ioo_of_continuousOn ha
        (continuousOn_slice hutt_cont 0 ⟨le_rfl, hT₀.le⟩) fun x hx ↦ ?_
      have h0 : (0 : ℝ) ∈ Set.Icc 0 T₀ := ⟨le_rfl, hT₀.le⟩
      have hx_cc := Ioo_subset_Icc_self hx
      obtain ⟨hux0, huxx0_x, huxx0_xx, _⟩ := hu_c2_bd 0 h0 x hx_cc
      obtain ⟨hu3_0, hu4_0⟩ := hu0_c4.2 x hx
      have hw0 := pde_time_deriv_eq hT₀ hp2 hq2 hpde hu_dt hut_dt hux_dt huxx_dt hx h0
      have hutxx0 := pde_iteratedDeriv_two_eq hp2 hq2 (hu_c4 0 h0) (hut_c2 0 h0) (hpde 0 h0) hx
      rw [hw0, hutxx0, ← hux_eq 0 h0 x hx, ← huxx_eq 0 h0 x hx, ← hutx_eq 0 h0 x hx]
      have hd2 := abs_pde_d2_terms_le (β := β) hp2 hq2 hCu hC₁ hC₀ hux0 huxx0_x huxx0_xx hu3_0
      have hFw0 := hFw_bd 0 h0 x hx_cc
      rw [add_assoc _ (p * |u x 0| ^ (p - 1) * u_t x 0),
        show p * |u x 0| ^ (p - 1) * u_t x 0 +
          β * q * |u_x x 0| ^ (q - 2) * u_x x 0 * u_tx x 0 = F_w x 0 from rfl]
      have ha1 := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hu4_0 hd2))
        hFw0)
      rw [add_assoc (iteratedDeriv 4 (fun y ↦ u y 0) x)]
      dsimp only [M_θ0, u_x, u_xx]; linarith only [ha1]
    obtain ⟨δ₁, hδ₁, hunif⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hutt_cont) 1 one_pos
    let δ₀ : ℝ := min (δ₁ / 2) (T₀ / 2)
    have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hδ₁) (half_pos hT₀)
    have hδ₀_lt₁ : δ₀ < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁)
    have hδ₀_ltT : δ₀ < T₀ := (min_le_right _ _).trans_lt (half_lt_self hT₀)
    have hθ0_bd : ∀ δ ∈ Set.Ioo 0 δ₀, ∀ y ∈ Set.Icc (-a) a,
        |(u_t y δ - u_t y 0) / δ| ≤ M_θ0 + 1 := fun δ hδ y hy ↦ by
      have h_s_bd : ∀ s ∈ Set.Icc 0 δ, |u_tt y s| ≤ M_θ0 + 1 := fun s hs ↦ by
        have hdist : dist (y, s) (y, (0 : ℝ)) < δ₁ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, sub_zero,
            abs_of_nonneg hs.1]
          exact hs.2.trans_lt (hδ.2.trans hδ₀_lt₁)
        have hdiff : |u_tt y s - u_tt y 0| < 1 := by
          simpa [Real.dist_eq] using hunif (y, s) ⟨hy, hs.1, hs.2.trans (hδ.2.le.trans hδ₀_ltT.le)⟩
            (y, 0) ⟨hy, le_rfl, hT₀.le⟩ hdist
        linarith [(abs_sub_abs_le_abs_sub (u_tt y s) (u_tt y 0)).trans_lt hdiff, hutt0_bd y hy]
      have hmvt := abs_sub_le_of_hasDerivWithinAt_Icc le_rfl hδ.1.le
        (hδ.2.le.trans hδ₀_ltT.le) (hut_dt y hy) h_s_bd
      rw [sub_zero] at hmvt; rw [abs_div, abs_of_pos hδ.1, div_le_iff₀ hδ.1]; exact hmvt
    have hδ_bound : ∀ δ ∈ Set.Ioo 0 δ₀, ∀ t ∈ Set.Icc 0 (T₀ - δ), ∀ x ∈ Set.Ioo (-a) a,
        |(u_t x (t + δ) - u_t x t) / δ| ≤ M_θ := by
      intro δ hδ
      let T' : ℝ := T₀ - δ
      have hT' : 0 < T' := sub_pos.mpr (hδ.2.trans hδ₀_ltT)
      have hT'_le : T' ≤ T₀ := by dsimp [T']; linarith [hδ.1]
      have hshift : ∀ s ∈ Set.Icc 0 T', s ∈ Set.Icc 0 T₀ ∧ s + δ ∈ Set.Icc 0 T₀ := fun s hs ↦
        ⟨⟨hs.1, hs.2.trans hT'_le⟩, ⟨by linarith [hs.1, hδ.1], by linarith [hs.2]⟩⟩
      let θδ : ℝ → ℝ → ℝ := fun y s ↦ (u_t y (s + δ) - u_t y s) / δ
      let θδ_s : ℝ → ℝ → ℝ := fun y s ↦ (u_tt y (s + δ) - u_tt y s) / δ
      let θδ_x : ℝ → ℝ → ℝ := fun y s ↦ (u_tx y (s + δ) - u_tx y s) / δ
      let F₁δ : ℝ → ℝ → ℝ := fun y s ↦ β * q * (|u_x y s| ^ (q - 2) * u_x y s) * θδ y s
      let F₁δ' : ℝ → ℝ → ℝ := fun y s ↦
        β * q * (q - 1) * |u_x y s| ^ (q - 2) * u_xx y s * θδ y s +
          β * q * (|u_x y s| ^ (q - 2) * u_x y s) * θδ_x y s
      let F₂δ : ℝ → ℝ → ℝ := fun y s ↦
        p * |u y (s + δ)| ^ (p - 1) * θδ y s +
        p * ((|u y (s + δ)| ^ (p - 1) - |u y s| ^ (p - 1)) / δ) * u_t y s +
        β * q * ((|u_x y (s + δ)| ^ (q - 2) * u_x y (s + δ) -
          |u_x y s| ^ (q - 2) * u_x y s) / δ) * u_tx y (s + δ) -
        β * q * (q - 1) * |u_x y s| ^ (q - 2) * u_xx y s * θδ y s
      let S : Set (ℝ × ℝ) := Set.Icc (-a) a ×ˢ Set.Icc 0 T'
      have sh_c : ∀ {G : ℝ → ℝ → ℝ},
          ContinuousOn (Function.uncurry G) (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀) →
          ContinuousOn (fun p0 : ℝ × ℝ ↦ G p0.1 (p0.2 + δ)) S := fun hG ↦
        hG.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
          fun p0 hp0 ↦ ⟨hp0.1, (hshift p0.2 hp0.2).2⟩
      have sub_c : ∀ {G : ℝ → ℝ → ℝ},
          ContinuousOn (Function.uncurry G) (Set.Icc (-a) a ×ˢ Set.Icc 0 T₀) →
          ContinuousOn (Function.uncurry G) S := fun hG ↦
        hG.mono (prod_mono_right (Icc_subset_Icc_right hT'_le))
      have hθδ_cont : ContinuousOn (Function.uncurry θδ) S :=
        ((sh_c hut_cont).sub (sub_c hut_cont)).div_const δ
      have hθδs_cont : ContinuousOn (Function.uncurry θδ_s) S :=
        ((sh_c hutt_cont).sub (sub_c hutt_cont)).div_const δ
      have hθδx_cont : ContinuousOn (Function.uncurry θδ_x) S :=
        ((sh_c hutx_cont).sub (sub_c hutx_cont)).div_const δ
      have hq2_c : ContinuousOn (fun p0 : ℝ × ℝ ↦ |u_x p0.1 p0.2| ^ (q - 2)) S :=
        (continuous_abs_rpow_sub_two hq2).comp_continuousOn (sub_c hux_cont)
      have hq2m_c : ContinuousOn (fun p0 : ℝ × ℝ ↦ |u_x p0.1 p0.2| ^ (q - 2) * u_x p0.1 p0.2) S :=
        (continuous_abs_rpow_sub_two_mul (by linarith)).comp_continuousOn (sub_c hux_cont)
      have hq2m_sh_c : ContinuousOn
          (fun p0 : ℝ × ℝ ↦ |u_x p0.1 (p0.2 + δ)| ^ (q - 2) * u_x p0.1 (p0.2 + δ)) S :=
        (continuous_abs_rpow_sub_two_mul (by linarith)).comp_continuousOn (sh_c hux_cont)
      have hF₁δ_cont : ContinuousOn (Function.uncurry F₁δ) S :=
        (continuousOn_const.mul hq2m_c).mul hθδ_cont
      have hF₁δ'_cont : ContinuousOn (Function.uncurry F₁δ') S :=
        (((continuousOn_const.mul hq2_c).mul (sub_c huxx_cont)).mul hθδ_cont).add
          ((continuousOn_const.mul hq2m_c).mul hθδx_cont)
      have hF₂δ_cont : ContinuousOn (Function.uncurry F₂δ) S := by
        have hp1_sh_c := (continuous_abs_rpow (by linarith : 0 < p - 1)).comp_continuousOn
          (sh_c hu_cont)
        have hp1_0_c := (continuous_abs_rpow (by linarith : 0 < p - 1)).comp_continuousOn
          (sub_c hu_cont)
        exact ((((continuousOn_const.mul hp1_sh_c).mul hθδ_cont).add
          ((continuousOn_const.mul ((hp1_sh_c.sub hp1_0_c).div_const δ)).mul (sub_c hut_cont))).add
          ((continuousOn_const.mul ((hq2m_sh_c.sub hq2m_c).div_const δ)).mul
            (sh_c hutx_cont))).sub
          (((continuousOn_const.mul hq2_c).mul (sub_c huxx_cont)).mul hθδ_cont)
      have hF₁δ_deriv : ∀ s ∈ Set.Icc 0 T', ∀ y ∈ Set.Icc (-a) a,
          HasDerivWithinAt (fun z ↦ F₁δ z s) (F₁δ' y s) (Set.Icc (-a) a) y := by
        intro s hs y hy; obtain ⟨hs0, hs1⟩ := hshift s hs
        have hdux : HasDerivWithinAt (fun z ↦ u_x z s) (u_xx y s) (Set.Icc (-a) a) y := by
          have hd1 : DifferentiableOn ℝ (iteratedDerivWithin 1 (fun z ↦ u z s) (Set.Icc (-a) a))
              (Set.Icc (-a) a) :=
            (hu_c4 s hs0).differentiableOn_iteratedDerivWithin (by norm_num) hud
          rw [iteratedDerivWithin_one] at hd1
          have hdv : derivWithin (fun z ↦ u_x z s) (Set.Icc (-a) a) y = u_xx y s := by
            dsimp only [u_x, u_xx]; rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
          exact hdv ▸ (hd1 y hy).hasDerivWithinAt
        have hdθ : HasDerivWithinAt (fun z ↦ θδ z s) (θδ_x y s) (Set.Icc (-a) a) y :=
          ((((hut_c2 (s + δ) hs1).differentiableOn (by norm_num) y hy).hasDerivWithinAt).sub
            (((hut_c2 s hs0).differentiableOn (by norm_num) y hy).hasDerivWithinAt)).div_const δ
        have hd_q : HasDerivWithinAt (fun z ↦ |u_x z s| ^ (q - 2) * u_x z s)
            ((q - 1) * |u_x y s| ^ (q - 2) * u_xx y s) (Set.Icc (-a) a) y := by
          simpa only [Function.comp_def] using
            (hasDerivAt_abs_rpow_sub_two_mul hq2 (u_x y s)).comp_hasDerivWithinAt y hdux
        exact ((hd_q.const_mul (β * q)).mul hdθ).congr_deriv (by dsimp [F₁δ']; ring)
      have hduh_θ : ∀ t ∈ Set.Icc 0 T', ∀ x ∈ Set.Ioo (-a) a,
          θδ x t = dirichletHeatSemigroup a t (fun y ↦ θδ y 0) x +
            ∫ s in (0 : ℝ)..t, dirichletHeatSemigroup a (t - s) (fun y ↦ F₁δ' y s + F₂δ y s) x := by
        refine duhamel_formula_of_dirichlet ha hθδ_cont
          (fun s hs ↦ by dsimp [θδ]; rw [hut_neg _ (hshift s hs).2, hut_neg _ (hshift s hs).1,
            sub_zero, zero_div])
          (fun s hs ↦ by dsimp [θδ]; rw [hut_pos _ (hshift s hs).2, hut_pos _ (hshift s hs).1,
            sub_zero, zero_div])
          (fun s hs ↦ ((hut_c2 (s + δ) (hshift s (Ioo_subset_Icc_self hs)).2).sub
            (hut_c2 s (hshift s (Ioo_subset_Icc_self hs)).1)).div_const δ)
          (fun y hy s hs ↦ by
            have hs_sh : s + δ ∈ Set.Ioo 0 T₀ := ⟨by linarith [hs.1, hδ.1], by linarith [hs.2]⟩
            have hs_0 : s ∈ Set.Ioo 0 T₀ := ⟨hs.1, hs.2.trans_le hT'_le⟩
            have hd_sh := ((hut_dt y (Ioo_subset_Icc_self hy) (s + δ)
              (Ioo_subset_Icc_self hs_sh)).hasDerivAt (Icc_mem_nhds hs_sh.1 hs_sh.2)).comp s
              ((hasDerivAt_id s).add_const δ)
            have hd_0 := (hut_dt y (Ioo_subset_Icc_self hy) s
              (Ioo_subset_Icc_self hs_0)).hasDerivAt (Icc_mem_nhds hs_0.1 hs_0.2)
            exact ((hd_sh.sub hd_0).div_const δ).congr_deriv (by dsimp [θδ_s]; ring))
          hθδs_cont (hF₁δ'_cont.add hF₂δ_cont) ?_
        intro s hs y hy
        obtain ⟨hs0, hs1⟩ := hshift s (Ioo_subset_Icc_self hs)
        have h_id2 : iteratedDeriv 2 (fun z ↦ θδ z s) y =
            (iteratedDeriv 2 (fun z ↦ u_t z (s + δ)) y -
              iteratedDeriv 2 (fun z ↦ u_t z s) y) / δ := by
          have hcd1 := (hut_c2 (s + δ) hs1).contDiffAt (Icc_mem_nhds hy.1 hy.2)
          have hcd0 := (hut_c2 s hs0).contDiffAt (Icc_mem_nhds hy.1 hy.2)
          obtain ⟨hsf, hsd, hs_id⟩ := iteratedDeriv_two_sub_of_nhds
            ((hcd1.eventually (by simp)).mono fun _ h ↦ h.differentiableAt (by simp))
            ((hcd0.eventually (by simp)).mono fun _ h ↦ h.differentiableAt (by simp))
            (differentiableAt_deriv_of_contDiffAt_two hcd1)
            (differentiableAt_deriv_of_contDiffAt_two hcd0)
          obtain ⟨_, _, hm_id⟩ := iteratedDeriv_two_const_mul_of_nhds hsf hsd (c := δ⁻¹)
          rw [show (fun z ↦ θδ z s) = fun z ↦ δ⁻¹ * (u_t z (s + δ) - u_t z s) from
            funext fun z ↦ by dsimp [θδ]; ring, hm_id, hs_id]; ring
        have hp1 := pde_time_deriv_eq hT₀ hp2 hq2 hpde hu_dt hut_dt hux_dt huxx_dt hy hs1
        have hp0 := pde_time_deriv_eq hT₀ hp2 hq2 hpde hu_dt hut_dt hux_dt huxx_dt hy hs0
        rw [h_id2]; dsimp only [θδ_s, F₁δ', F₂δ, θδ, θδ_x]
        rw [hux_eq s hs0 y hy, hux_eq (s + δ) hs1 y hy, hutx_eq s hs0 y hy,
          hutx_eq (s + δ) hs1 y hy, hp1, hp0]
        field_simp [hδ.1.ne']; ring
      let Θ : ℝ → ℝ := fun t ↦ sSup ((fun x ↦ |θδ x t|) '' Set.Ioo (-a) a)
      obtain ⟨hΘ_cont, hΘ_nn, hΘ_cc_le, hΘ_le⟩ := sSup_abs_Ioo_props ha hθδ_cont
      have hΘ_ineq : ∀ t ∈ Set.Icc 0 T',
          Θ t ≤ A₂ + B₂ * ∫ s in (0 : ℝ)..t, Θ s / Real.sqrt (t - s) := by
        refine fun t ht ↦ hΘ_le t ht fun x hx ↦ ?_
        rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
        · rw [intervalIntegral.integral_same, mul_zero, add_zero]; dsimp only [A₂, θδ] at *
          rw [zero_add]
          linarith only [hθ0_bd δ hδ x (Ioo_subset_Icc_self hx), mul_nonneg hT₀.le hC_F2_const_nn]
        · rw [hduh_θ t ht x hx]
          have hinit_bd : |dirichletHeatSemigroup a t (fun y ↦ θδ y 0) x| ≤ M_θ0 + 1 :=
            dirichletHeatSemigroup_sup_le ha ht.1 (by positivity)
              (continuousOn_slice hθδ_cont 0 ⟨le_rfl, hT'.le⟩)
              (fun y hy ↦ by simpa [θδ] using hθ0_bd δ hδ y hy) hx
          have hI₁ := intervalIntegrable_dirichletHeatSemigroup_sub ha ht.1 ht.2 hF₁δ'_cont hx
          have hI₂ := intervalIntegrable_dirichletHeatSemigroup_sub ha ht.1 ht.2 hF₂δ_cont hx
          have hsplit_int : ∫ s in (0 : ℝ)..t,
                dirichletHeatSemigroup a (t - s) (fun y ↦ F₁δ' y s + F₂δ y s) x =
              (∫ s in (0 : ℝ)..t, dirichletHeatSemigroup a (t - s) (fun y ↦ F₁δ' y s) x) +
                ∫ s in (0 : ℝ)..t, dirichletHeatSemigroup a (t - s) (fun y ↦ F₂δ y s) x := by
            rw [← intervalIntegral.integral_add hI₁ hI₂]
            refine intervalIntegral.integral_congr fun s hs ↦ ?_
            have hs' : s ∈ Set.Icc 0 T' :=
              ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩
            exact dirichletHeatSemigroup_add ha (sub_nonneg.mpr (uIcc_of_le ht.1 ▸ hs).2)
              (continuousOn_slice hF₁δ'_cont s hs') (continuousOn_slice hF₂δ_cont s hs') x
          have hae_ne : ∀ᵐ s ∂volume, s ≠ t := ae_iff.mpr (by simp)
          let B₂₁ : ℝ := C_grad * (q * |β| * Cu ^ (q - 1))
          have hpt₁ : ∀ᵐ s ∂volume, s ∈ Set.Ioc 0 t →
              |dirichletHeatSemigroup a (t - s) (fun y ↦ F₁δ' y s) x| ≤
                0 / Real.sqrt (t - s) + B₂₁ * (Θ s / Real.sqrt (t - s)) := by
            filter_upwards [hae_ne] with s hst hs
            have hsT' : s ∈ Set.Icc 0 T' := ⟨hs.1.le, hs.2.trans ht.2⟩
            rw [dirichletHeatSemigroup_hasDerivWithinAt_eq_grad ha
              (sub_pos.mpr (lt_of_le_of_ne hs.2 hst)) (hF₁δ_deriv s hsT')
              (continuousOn_slice hF₁δ'_cont s hsT') x]
            have hF₁_bd : ∀ y ∈ Set.Icc (-a) a, |F₁δ y s| ≤ q * |β| * Cu ^ (q - 1) * Θ s := by
              intro y hy
              have hab : |(|u_x y s| ^ (q - 2) * u_x y s)| ≤ Cu ^ (q - 1) := by
                simpa only [show (q - 1) - 1 = q - 2 by ring] using
                  abs_rpow_sub_one_mul_le hq1_nn hCu (hu_c2_bd s (hshift s hsT').1 y hy).2.1
              rw [show F₁δ y s = q * β * (|u_x y s| ^ (q - 2) * u_x y s) * θδ y s by
                  dsimp [F₁δ]; ring, abs_mul, abs_mul, abs_mul, abs_of_pos hq_pos]
              exact mul_le_mul (mul_le_mul_of_nonneg_left hab (by positivity))
                (hΘ_cc_le s hsT' y hy) (abs_nonneg _) (by positivity)
            have hΘs : 0 ≤ Θ s := hΘ_nn s hsT'
            have hsg := hCg_bd ha (sub_pos.mpr (lt_of_le_of_ne hs.2 hst)) (by positivity)
              (continuousOn_slice hF₁δ_cont s hsT') hF₁_bd x hx
            rw [zero_div, zero_add]; exact hsg.trans_eq (by dsimp [B₂₁]; ring)
          have h_int₁_bd := integral_abs_le_sqrt_volterra ht.1 ht.2 hT'_le le_rfl hI₁
            hΘ_cont hΘ_nn hpt₁
          have hpt₂ : ∀ s ∈ Set.Icc 0 t,
              |dirichletHeatSemigroup a (t - s) (fun y ↦ F₂δ y s) x| ≤
                C_F2_const + C_F2_lin * Θ s := fun s hs ↦ by
            have hsT' : s ∈ Set.Icc 0 T' := ⟨hs.1, hs.2.trans ht.2⟩
            obtain ⟨hs0, hs1⟩ := hshift s hsT'
            have hΘs : 0 ≤ Θ s := hΘ_nn s hsT'
            refine dirichletHeatSemigroup_sup_le ha (sub_nonneg.mpr hs.2) (by positivity)
              (continuousOn_slice hF₂δ_cont s hsT') (fun y hy ↦ ?_) hx
            obtain ⟨huy0, huxy0, huxxy0, huty0⟩ := hu_c2_bd s hs0 y hy
            obtain ⟨huy1, huxy1, _, _⟩ := hu_c2_bd (s + δ) hs1 y hy
            have hutxy1 := hutx_bd (s + δ) hs1 y hy
            have hθys := hΘ_cc_le s hsT' y hy
            have hu_diff : |u y (s + δ) - u y s| ≤ C₁_bd * δ := by
              have hm := abs_sub_le_of_hasDerivWithinAt_Icc hs0.1 (by linarith [hδ.1]) hs1.2
                (hu_dt y hy) fun τ hτ ↦ (hu_c2_bd τ ⟨hs0.1.trans hτ.1, hτ.2.trans hs1.2⟩ y hy).2.2.2
              linarith only [hm]
            have hux_diff : |u_x y (s + δ) - u_x y s| ≤ M_w * δ := by
              refine abs_le_of_Ioo_of_continuousOn ha
                ((continuousOn_slice hux_cont (s + δ) hs1).sub (continuousOn_slice hux_cont s hs0))
                (fun z hz ↦ ?_) y hy
              change |u_x z (s + δ) - u_x z s| ≤ M_w * δ
              rw [hux_eq (s + δ) hs1 z hz, hux_eq s hs0 z hz]
              have hm := abs_sub_le_of_hasDerivWithinAt_Icc hs0.1 (by linarith [hδ.1]) hs1.2
                (hux_dt z hz) fun τ hτ ↦ by
                  have hτT : τ ∈ Set.Icc 0 T₀ := ⟨hs0.1.trans hτ.1, hτ.2.trans hs1.2⟩
                  rw [← hutx_eq τ hτT z hz]; exact hutx_bd τ hτT z (Ioo_subset_Icc_self hz)
              linarith only [hm]
            have ht1 : |p * |u y (s + δ)| ^ (p - 1) * θδ y s| ≤ p * Cu ^ (p - 1) * Θ s := by
              rw [abs_mul, abs_mul, abs_of_pos hp_pos,
                abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
              exact mul_le_mul (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (abs_nonneg _) huy1 hp1_nn) hp_pos.le)
                hθys (abs_nonneg _) (by positivity)
            have ht2 : |p * ((|u y (s + δ)| ^ (p - 1) - |u y s| ^ (p - 1)) / δ) * u_t y s| ≤
                p * (p - 1) * Cu ^ (p - 2) * C₁_bd ^ 2 := by
              have hrp' : |(|u y (s + δ)| ^ (p - 1) - |u y s| ^ (p - 1)) / δ| ≤
                  (p - 1) * Cu ^ (p - 2) * C₁_bd := by
                rw [abs_div, abs_of_pos hδ.1, div_le_iff₀ hδ.1]
                have h1 := (abs_rpow_sub_rpow_le (m := p - 1) (by linarith) (abs_nonneg _) huy1
                  (abs_nonneg _) huy0).trans (mul_le_mul_of_nonneg_left
                  ((abs_abs_sub_abs_le_abs_sub _ _).trans hu_diff) (by positivity))
                rw [show p - 1 - 1 = p - 2 by ring] at h1; linarith only [h1]
              rw [abs_mul, abs_mul, abs_of_pos hp_pos]
              exact (mul_le_mul (mul_le_mul_of_nonneg_left hrp' hp_pos.le)
                huty0 (abs_nonneg _) (by positivity)).trans_eq (by ring)
            have ht3 : |β * q * ((|u_x y (s + δ)| ^ (q - 2) * u_x y (s + δ) -
                  |u_x y s| ^ (q - 2) * u_x y s) / δ) * u_tx y (s + δ)| ≤
                |β| * q * (q - 1) * Cu ^ (q - 2) * M_w ^ 2 := by
              have hrp' : |(|u_x y (s + δ)| ^ (q - 2) * u_x y (s + δ) -
                    |u_x y s| ^ (q - 2) * u_x y s) / δ| ≤ (q - 1) * Cu ^ (q - 2) * M_w := by
                rw [abs_div, abs_of_pos hδ.1, div_le_iff₀ hδ.1]
                have h1 := (abs_rpow_sub_two_mul_sub_le hq2 hCu huxy1 huxy0).trans
                  (mul_le_mul_of_nonneg_left hux_diff (by positivity))
                linarith only [h1]
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos hq_pos]
              exact (mul_le_mul (mul_le_mul_of_nonneg_left hrp' (by positivity))
                hutxy1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
            have ht4 : |β * q * (q - 1) * |u_x y s| ^ (q - 2) * u_xx y s * θδ y s| ≤
                |β| * q * (q - 1) * Cu ^ (q - 2) * C₁_bd * Θ s := by
              rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hq_pos,
                abs_of_nonneg hq1_nn, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
              exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (abs_nonneg _) huxy0 hq2_nn) (by positivity))
                huxxy0 (abs_nonneg _) (by positivity)) hθys (abs_nonneg _) (by positivity)
            dsimp only [F₂δ, C_F2_const, C_F2_lin]
            linarith only [(abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
              (add_le_add ((abs_add_le _ _).trans (add_le_add ht1 ht2)) ht3)) ht4)]
          have h_int₂_bd := integral_abs_le_const_add_sqrt_volterra ht.1 ht.2 hT'_le
            hC_F2_const_nn hC_F2_lin_nn hI₂ hΘ_cont hΘ_nn hpt₂
          rw [hsplit_int]
          have ha1 := (abs_add_le _ _).trans (add_le_add hinit_bd
            ((abs_add_le _ _).trans (add_le_add h_int₁_bd h_int₂_bd)))
          have h_eq_rhs : (M_θ0 + 1) + (2 * Real.sqrt T₀ * 0 +
                B₂₁ * ∫ s in (0 : ℝ)..t, Θ s / Real.sqrt (t - s)) + (T₀ * C_F2_const +
                Real.sqrt T₀ * C_F2_lin * ∫ s in (0 : ℝ)..t, Θ s / Real.sqrt (t - s)) =
              A₂ + B₂ * ∫ s in (0 : ℝ)..t, Θ s / Real.sqrt (t - s) := by dsimp [A₂, B₂, B₂₁]; ring
          linarith only [ha1, h_eq_rhs]
      have hM_θ := hM_θ_all hT' hT'_le hΘ_cont hΘ_nn hΘ_ineq
      exact fun t ht x hx ↦ (hΘ_cc_le t ht x (Ioo_subset_Icc_self hx)).trans (hM_θ t ht)
    have h_ico : ∀ t ∈ Set.Ico 0 T₀, ∀ x ∈ Set.Ioo (-a) a, |u_tt x t| ≤ M_θ := fun t ht x hx ↦ by
      let δ₂ : ℝ := min δ₀ (T₀ - t)
      have hδ₂_pos : 0 < δ₂ := lt_min hδ₀_pos (sub_pos.mpr ht.2)
      have hne_δ : (𝓝[Set.Ioo 0 δ₂] (0 : ℝ)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo hδ₂_pos.ne ▸ ⟨le_rfl, hδ₂_pos.le⟩)
      have hdrv := hasDerivWithinAt_iff_tendsto_slope.mp
        (hut_dt x (Ioo_subset_Icc_self hx) t ⟨ht.1, ht.2.le⟩)
      have hmap : Tendsto (fun δ ↦ t + δ) (𝓝[Set.Ioo 0 δ₂] (0 : ℝ)) (𝓝[Set.Icc 0 T₀ \ {t}] t) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · exact (by simpa using ((continuous_const_add t).continuousAt (x := (0 : ℝ))).tendsto :
            Tendsto (fun δ : ℝ ↦ t + δ) (𝓝 (0 : ℝ)) (𝓝 t)).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with δ hδ
          have hδ_lt : δ < T₀ - t := hδ.2.trans_le (min_le_right _ _)
          exact ⟨⟨by linarith [ht.1, hδ.1], by linarith⟩, by simp [hδ.1.ne']⟩
      have htend : Tendsto (fun δ ↦ |(u_t x (t + δ) - u_t x t) / δ|)
          (𝓝[Set.Ioo 0 δ₂] (0 : ℝ)) (𝓝 |u_tt x t|) := by
        refine ((hdrv.comp hmap).abs).congr' (Eventually.of_forall fun δ ↦ ?_)
        dsimp only [Function.comp_apply]; rw [slope_def_field]; ring_nf
      refine le_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact hδ_bound δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩ t
        ⟨ht.1, by linarith [hδ.2.trans_le (min_le_right _ _)]⟩ x hx
    intro t ht x hx
    rcases lt_or_eq_of_le ht.2 with ht_lt | h_eq
    · exact h_ico t ⟨ht.1, ht_lt⟩ x hx
    · rw [h_eq]
      have hne_t : (𝓝[Set.Ioo 0 T₀] T₀).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo hT₀.ne ▸ ⟨hT₀.le, le_rfl⟩)
      have hcont : ContinuousWithinAt (fun s ↦ |u_tt x s|) (Set.Ioo 0 T₀) T₀ :=
        ((hutt_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hs ↦
          ⟨Ioo_subset_Icc_self hx, hs⟩).abs T₀ ⟨hT₀.le, le_rfl⟩).mono Ioo_subset_Icc_self
      exact le_of_tendsto hcont.tendsto
        (eventually_nhdsWithin_of_forall fun s hs ↦ h_ico s ⟨hs.1.le, hs.2⟩ x hx)
  intro t ht x hx
  have h1 := huxxx_bd t ht x hx
  have h3 := hutt_bd t ht x hx
  have h2 : |iteratedDeriv 4 (fun y ↦ u y t) x| ≤ M_4 := by
    have hx_cc := Ioo_subset_Icc_self hx
    obtain ⟨hux0, huxx0, huxxx0, hut0⟩ := hu_c2_bd t ht x hx_cc
    have hw := pde_time_deriv_eq hT₀ hp2 hq2 hpde hu_dt hut_dt hux_dt huxx_dt hx ht
    have h2eq := pde_iteratedDeriv_two_eq hp2 hq2 (hu_c4 t ht) (hut_c2 t ht) (hpde t ht) hx
    have h_uxxxx : iteratedDeriv 4 (fun y ↦ u y t) x = u_tt x t -
        (p * |u x t| ^ (p - 1) * u_t x t +
          β * q * |u_x x t| ^ (q - 2) * u_x x t * u_tx x t) -
        ((p * (p - 1) * |u x t| ^ (p - 3) * u x t * u_x x t ^ 2 +
            p * |u x t| ^ (p - 1) * u_xx x t) +
          β * (q * (q - 1) * |u_x x t| ^ (q - 2) * u_xx x t ^ 2 +
            q * |u_x x t| ^ (q - 2) * u_x x t * iteratedDeriv 3 (fun y ↦ u y t) x)) := by
      rw [hux_eq t ht x hx, huxx_eq t ht x hx, hutx_eq t ht x hx]; linarith only [hw, h2eq]
    rw [h_uxxxx]
    have hfw := abs_Fw_le (β := β) hp2 hq2 hCu hC₁ hM_w hux0 huxx0 hut0 (hutx_bd t ht x hx_cc)
    have hd2 := abs_pde_d2_terms_le (β := β) hp2 hq2 hCu hC₁ hM_v hux0 huxx0 huxxx0 h1
    exact ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h3 hfw))
      hd2)).trans_eq (by dsimp [M_4]; ring)
  linarith

end Proposition7

end Papers.arxiv_1403_7547
