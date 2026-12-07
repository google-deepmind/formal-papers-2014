module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruyun Ma, Hongliang Gao, Tianlan Chen,
   "Spectrum structure for eigenvalue problems involving mean curvature operators in Euclidean
   and Minkowski spaces", arXiv:1411.6182 (v1), https://arxiv.org/abs/1411.6182. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1411_6182.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# ODE Formulations, Elliptic Constant `B`, and Spectrum Curves for `arXiv:1411.6182v1`

This module embeds `ContDiffIcc 2 0 1 ℝ` boundary-vanishing functions into `C1Zero`, defines
the mean-curvature Dirichlet problem in divergence form (1.1), quasilinear form (1.3), and
standard form (1.4) (`IsDivCurvatureSolOn`, `IsQuasilinearCurvatureSolOn`, `IsCurvatureSolOn`),
proves their unconditional equivalence (including automatic spacelike positivity
`0 < 1 + κ (u')^2` when `κ < 0`), defines `IsNodalCurvatureSol`, the constant
`constB = ∫_0^1 (θ^{-4} - 1)^{-1/2} dθ` with `0 < constB` and `8 * constB ^ 2 < π ^ 2`, the
bifurcation sets `spectrumCurve`, the Minkowski quadrature integral `quadratureJ`, and shows
`not_isOpen_naiveNodalSet` when endpoint simplicity is omitted.

## Main declarations

* `toC1Zero`: embedding of boundary-vanishing `ContDiffIcc 2 0 1 ℝ` functions into `C1Zero`.
* `IsCurvatureSolOn`, `IsQuasilinearCurvatureSolOn`, `IsDivCurvatureSolOn`: forms (1.4), (1.3),
  and (1.1) on `[a, b]`.
* `spacelike_pos_of_isCurvatureSolOn`, `isCurvatureSolOn_iff_quasilinear`,
  `isCurvatureSolOn_iff_div`: automatic spacelike regularity and equivalence of (1.1), (1.3), (1.4).
* `IsCurvatureSol`, `IsNodalCurvatureSol`: solutions and $S^\nu_n$-solutions on `[0, 1]`.
* `constB`, `constB_pos`, `eight_constB_sq_lt_pi_sq`: constant $B$ from (1.5) and $8B^2 < \pi^2$.
* `spectrumCurve`, `spectrumCurvePos`, `quadratureJ`: curves $\mathfrak{S}^\nu_n$, $\mathcal{S}_1$,
  and Minkowski quadrature $J(\lambda, \xi)$ from (5.6).
* `naiveNodalSet`, `not_isOpen_naiveNodalSet`: counterexample demonstrating why openness in
  $E = C^1_0[0,1]$ (`main.tex:271`) requires simple zeros at the endpoints $0$ and $1$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1411.6182v1`):
* Section 1 (`main.tex:75-272`): problems (1.1), (1.3), (1.4), constant $B$ in (1.5), and $S^\nu_n$.
* Section 3 (`main.tex:468-505`): $\mathcal{S}_1$ and $\mathfrak{S}^\nu_n$.
* Section 5 (`main.tex:650-719`): $\mathfrak{S}^+_1$ and $J(\lambda, \xi)$ in (5.6).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Real Topology

namespace Papers.arxiv_1411_6182

/-! ### Embedding `ContDiffIcc 2 0 1 ℝ` into `C1Zero` -/

/-- Embed a $C^2([0,1])$ function vanishing at `0` and `1` into `C1Zero = C¹₀[0,1]`. -/
noncomputable def toC1Zero (u : ContDiffIcc 2 0 1 ℝ)
    (h0 : u ⟨0, by norm_num⟩ = 0) (h1 : u ⟨1, by norm_num⟩ = 0) : C1Zero :=
  C1Zero.ofContDiffOn u.extend (u.contDiffOn_extend.of_le (by norm_num))
    (by rw [ContDiffIcc.extend_of_mem _ (by norm_num)]; exact h0)
    (by rw [ContDiffIcc.extend_of_mem _ (by norm_num)]; exact h1)

@[simp]
theorem toC1Zero_apply (u : ContDiffIcc 2 0 1 ℝ)
    (h0 : u ⟨0, by norm_num⟩ = 0) (h1 : u ⟨1, by norm_num⟩ = 0)
    (x : Set.Icc (0 : ℝ) 1) :
    (toC1Zero u h0 h1).1 x = u x := by
  rw [toC1Zero, C1Zero.ofContDiffOn_apply, ContDiffIcc.extend_coe]

theorem toC1Zero_derivMap_one (u : ContDiffIcc 2 0 1 ℝ)
    (h0 : u ⟨0, by norm_num⟩ = 0) (h1 : u ⟨1, by norm_num⟩ = 0)
    (x : Set.Icc (0 : ℝ) 1) :
    (toC1Zero u h0 h1).1.derivMap 1 x = u.derivMap 1 x := by
  rw [toC1Zero, C1Zero.ofContDiffOn_derivMap_one, ContDiffIcc.derivMap_apply_eq_iteratedDerivWithin,
    Fin.val_one, iteratedDerivWithin_one]

theorem toC1Zero_inj {u v : ContDiffIcc 2 0 1 ℝ}
    {hu0 : u ⟨0, by norm_num⟩ = 0} {hu1 : u ⟨1, by norm_num⟩ = 0}
    {hv0 : v ⟨0, by norm_num⟩ = 0} {hv1 : v ⟨1, by norm_num⟩ = 0}
    (h : toC1Zero u hu0 hu1 = toC1Zero v hv0 hv1) : u = v := by
  ext x
  have hx := congr_arg (fun w : C1Zero ↦ w.1 x) h
  simpa [toC1Zero_apply] using hx

/-! ### Internal Derivative Helpers for `ContDiffIcc 2 a b ℝ` -/

private lemma hasDerivWithinAt_extend_Icc2 {a b : ℝ} (hab : a < b) (u : ContDiffIcc 2 a b ℝ)
    (x : Set.Icc a b) :
    HasDerivWithinAt u.extend (u.derivMap 1 x) (Set.Icc a b) x := by
  have hdiff : DifferentiableWithinAt ℝ (iteratedDerivWithin 0 u.extend (Set.Icc a b))
      (Set.Icc a b) x :=
    u.contDiffOn_extend.differentiableOn_iteratedDerivWithin (by norm_num)
      (uniqueDiffOn_Icc hab) x x.2
  simpa [iteratedDerivWithin_zero, iteratedDerivWithin_one,
    ContDiffIcc.derivMap_apply_eq_iteratedDerivWithin] using hdiff.hasDerivWithinAt

private lemma hasDerivAt_extend_Ioo2 {a b : ℝ} (hab : a < b) (u : ContDiffIcc 2 a b ℝ)
    {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    HasDerivAt u.extend (u.derivMap 1 ⟨x, Set.Ioo_subset_Icc_self hx⟩) x :=
  (hasDerivWithinAt_extend_Icc2 hab u ⟨x, Set.Ioo_subset_Icc_self hx⟩).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

private lemma hasDerivWithinAt_derivMap1_Icc {a b : ℝ} (hab : a < b) (u : ContDiffIcc 2 a b ℝ)
    (x : Set.Icc a b) :
    HasDerivWithinAt (fun t ↦ u.derivMap 1 (Set.projIcc a b hab.le t)) (u.derivMap 2 x)
      (Set.Icc a b) x := by
  have hdiff : DifferentiableWithinAt ℝ (iteratedDerivWithin 1 u.extend (Set.Icc a b))
      (Set.Icc a b) x :=
    u.contDiffOn_extend.differentiableOn_iteratedDerivWithin (by norm_num)
      (uniqueDiffOn_Icc hab) x x.2
  have hdrv : HasDerivWithinAt (iteratedDerivWithin 1 u.extend (Set.Icc a b)) (u.derivMap 2 x)
      (Set.Icc a b) x := by
    simpa [ContDiffIcc.derivMap_apply_eq_iteratedDerivWithin, Fin.val_two, Fin.val_one,
      iteratedDerivWithin_succ] using hdiff.hasDerivWithinAt
  refine hdrv.congr (fun s hs ↦ ?_) ?_
  · rw [Set.projIcc_of_mem hab.le hs, ContDiffIcc.derivMap_apply_eq_iteratedDerivWithin,
      Fin.val_one]
  · rw [Set.projIcc_of_mem hab.le x.2, ContDiffIcc.derivMap_apply_eq_iteratedDerivWithin,
      Fin.val_one]

private lemma hasDerivAt_derivMap1_Ioo {a b : ℝ} (hab : a < b) (u : ContDiffIcc 2 a b ℝ)
    {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (fun t ↦ u.derivMap 1 (Set.projIcc a b hab.le t))
      (u.derivMap 2 ⟨x, Set.Ioo_subset_Icc_self hx⟩) x :=
  (hasDerivWithinAt_derivMap1_Icc hab u ⟨x, Set.Ioo_subset_Icc_self hx⟩).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

/-! ### Equations (1.1), (1.3), and (1.4) and Their Equivalence -/

/-- Classical $C^2([a, b])$ solution to the mean-curvature Dirichlet problem (1.4):
`-u''(x) = λ u(x) [1 + κ (u'(x))^2]^{3/2}` on `[a, b]`, `u(a) = u(b) = 0`, with
`0 ≤ 1 + κ (u'(x))^2` on `[a, b]`. -/
def IsCurvatureSolOn {a b : ℝ} (κ lam : ℝ) (u : ContDiffIcc 2 a b ℝ) : Prop :=
  ∃ hab : a < b,
    (∀ x : Set.Icc a b, 0 ≤ 1 + κ * (u.derivMap 1 x) ^ 2) ∧
    (∀ x : Set.Icc a b,
      -(u.derivMap 2 x) = lam * u x * (1 + κ * (u.derivMap 1 x) ^ 2) ^ (3 / 2 : ℝ)) ∧
    u ⟨a, Set.left_mem_Icc.mpr hab.le⟩ = 0 ∧
    u ⟨b, Set.right_mem_Icc.mpr hab.le⟩ = 0

theorem isCurvatureSolOn_def {a b : ℝ} (κ lam : ℝ) (u : ContDiffIcc 2 a b ℝ) :
    IsCurvatureSolOn κ lam u ↔
      ∃ hab : a < b,
        (∀ x : Set.Icc a b, 0 ≤ 1 + κ * (u.derivMap 1 x) ^ 2) ∧
        (∀ x : Set.Icc a b,
          -(u.derivMap 2 x) = lam * u x * (1 + κ * (u.derivMap 1 x) ^ 2) ^ (3 / 2 : ℝ)) ∧
        u ⟨a, Set.left_mem_Icc.mpr hab.le⟩ = 0 ∧
        u ⟨b, Set.right_mem_Icc.mpr hab.le⟩ = 0 := by
  rfl

theorem IsCurvatureSolOn.hab {a b κ lam : ℝ} {u : ContDiffIcc 2 a b ℝ}
    (h : IsCurvatureSolOn κ lam u) : a < b := h.1

theorem IsCurvatureSolOn.spacelike {a b κ lam : ℝ} {u : ContDiffIcc 2 a b ℝ}
    (h : IsCurvatureSolOn κ lam u) :
    ∀ x : Set.Icc a b, 0 ≤ 1 + κ * (u.derivMap 1 x) ^ 2 := h.2.1

theorem IsCurvatureSolOn.ode {a b κ lam : ℝ} {u : ContDiffIcc 2 a b ℝ}
    (h : IsCurvatureSolOn κ lam u) :
    ∀ x : Set.Icc a b,
      -(u.derivMap 2 x) = lam * u x * (1 + κ * (u.derivMap 1 x) ^ 2) ^ (3 / 2 : ℝ) :=
  h.2.2.1

theorem IsCurvatureSolOn.bc_left {a b κ lam : ℝ} {u : ContDiffIcc 2 a b ℝ}
    (h : IsCurvatureSolOn κ lam u) :
    u ⟨a, Set.left_mem_Icc.mpr h.hab.le⟩ = 0 := h.2.2.2.1

theorem IsCurvatureSolOn.bc_right {a b κ lam : ℝ} {u : ContDiffIcc 2 a b ℝ}
    (h : IsCurvatureSolOn κ lam u) :
    u ⟨b, Set.right_mem_Icc.mpr h.hab.le⟩ = 0 := h.2.2.2.2

/-- Construct `IsCurvatureSolOn` when the ODE holds on the open interval `(a, b)`. -/
theorem IsCurvatureSolOn.of_Ioo {a b κ lam : ℝ} {u : ContDiffIcc 2 a b ℝ}
    (hab : a < b)
    (hsp : ∀ x : Set.Icc a b, 0 ≤ 1 + κ * (u.derivMap 1 x) ^ 2)
    (hode : ∀ (x : ℝ) (hx : x ∈ Set.Ioo a b),
      -(u.derivMap 2 ⟨x, Set.Ioo_subset_Icc_self hx⟩) =
        lam * u ⟨x, Set.Ioo_subset_Icc_self hx⟩ *
          (1 + κ * (u.derivMap 1 ⟨x, Set.Ioo_subset_Icc_self hx⟩) ^ 2) ^ (3 / 2 : ℝ))
    (ha : u ⟨a, Set.left_mem_Icc.mpr hab.le⟩ = 0)
    (hb : u ⟨b, Set.right_mem_Icc.mpr hab.le⟩ = 0) :
    IsCurvatureSolOn κ lam u := by
  refine ⟨hab, hsp, fun x ↦ ?_, ha, hb⟩
  let lhs : Set.Icc a b → ℝ := fun y ↦ -(u.derivMap 2 y)
  let rhs : Set.Icc a b → ℝ := fun y ↦
    lam * u y * (1 + κ * (u.derivMap 1 y) ^ 2) ^ (3 / 2 : ℝ)
  have hcl : Continuous lhs := (u.derivMap 2).continuous.neg
  have hcr : Continuous rhs := by
    refine ((continuous_const.mul (map_continuous u)).mul ?_)
    exact (continuous_const.add (continuous_const.mul ((u.derivMap 1).continuous.pow 2))).rpow_const
      fun _ ↦ Or.inr (by norm_num)
  have hclo : IsClosed {y : Set.Icc a b | lhs y = rhs y} := isClosed_eq hcl hcr
  have hsub : {y : Set.Icc a b | y.1 ∈ Set.Ioo a b} ⊆ {y : Set.Icc a b | lhs y = rhs y} :=
    fun y hy ↦ hode y.1 hy
  have hdens : Dense {y : Set.Icc a b | y.1 ∈ Set.Ioo a b} := by
    rw [dense_iff_closure_eq, eq_univ_iff_forall]
    intro y
    have hy_cl : y.1 ∈ closure (Set.Ioo a b) := by
      rw [closure_Ioo hab.ne]
      exact y.2
    rw [Metric.mem_closure_iff] at hy_cl ⊢
    intro ε hε
    obtain ⟨t, ht, hdist⟩ := hy_cl ε hε
    exact ⟨⟨t, Set.Ioo_subset_Icc_self ht⟩, ht, hdist⟩
  have huniv : {y : Set.Icc a b | lhs y = rhs y} = Set.univ :=
    hclo.closure_eq ▸ (Set.univ_subset_iff.mp ((hdens.closure_eq ▸ closure_mono hsub)))
  have hxmem : x ∈ {y : Set.Icc a b | lhs y = rhs y} := by rw [huniv]; trivial
  exact hxmem

/-- Quasilinear form (1.3): `-u''(x) / [1 + κ (u'(x))^2]^{3/2} = λ u(x)` with strict
spacelike condition `0 < 1 + κ (u'(x))^2`. -/
def IsQuasilinearCurvatureSolOn {a b : ℝ} (κ lam : ℝ) (u : ContDiffIcc 2 a b ℝ) : Prop :=
  ∃ hab : a < b,
    (∀ x : Set.Icc a b, 0 < 1 + κ * (u.derivMap 1 x) ^ 2) ∧
    (∀ x : Set.Icc a b,
      -(u.derivMap 2 x) / (1 + κ * (u.derivMap 1 x) ^ 2) ^ (3 / 2 : ℝ) = lam * u x) ∧
    u ⟨a, Set.left_mem_Icc.mpr hab.le⟩ = 0 ∧
    u ⟨b, Set.right_mem_Icc.mpr hab.le⟩ = 0

/-- Divergence form (1.1): `-(u'(x) / √(1 + κ (u'(x))^2))' = λ u(x)` on `(a, b)` with
strict spacelike condition `0 < 1 + κ (u'(x))^2`. -/
def IsDivCurvatureSolOn {a b : ℝ} (κ lam : ℝ) (u : ContDiffIcc 2 a b ℝ) : Prop :=
  ∃ hab : a < b,
    (∀ x : Set.Icc a b, 0 < 1 + κ * (u.derivMap 1 x) ^ 2) ∧
    (∀ (x : ℝ) (hx : x ∈ Set.Ioo a b),
      HasDerivAt
        (fun t ↦ u.derivMap 1 (Set.projIcc a b hab.le t) /
          Real.sqrt (1 + κ * (u.derivMap 1 (Set.projIcc a b hab.le t)) ^ 2))
        (-(lam * u ⟨x, Set.Ioo_subset_Icc_self hx⟩)) x) ∧
    u ⟨a, Set.left_mem_Icc.mpr hab.le⟩ = 0 ∧
    u ⟨b, Set.right_mem_Icc.mpr hab.le⟩ = 0

/-- Any solution of (1.4) automatically satisfies the strict spacelike bound
`0 < 1 + κ (u'(x))^2` on `[a, b]` (`κ ≥ 0` is immediate; `κ < 0` uses Grönwall + Rolle). -/
theorem spacelike_pos_of_isCurvatureSolOn {a b κ lam : ℝ} {u : ContDiffIcc 2 a b ℝ}
    (h : IsCurvatureSolOn κ lam u) :
    ∀ x : Set.Icc a b, 0 < 1 + κ * (u.derivMap 1 x) ^ 2 := by
  rcases le_or_gt 0 κ with hκ | hκ
  · intro x
    have hnn : 0 ≤ κ * (u.derivMap 1 x) ^ 2 := mul_nonneg hκ (sq_nonneg _)
    linarith
  · by_contra hnot
    push Not at hnot
    obtain ⟨x0, hx0⟩ := hnot
    have hx0_eq : 1 + κ * (u.derivMap 1 x0) ^ 2 = 0 :=
      le_antisymm hx0 (h.spacelike x0)
    let hab := h.hab
    let w : ℝ → ℝ := fun t ↦ 1 + κ * (u.derivMap 1 (Set.projIcc a b hab.le t)) ^ 2
    let w' : ℝ → ℝ := fun t ↦
      2 * κ * u.derivMap 1 (Set.projIcc a b hab.le t) * u.derivMap 2 (Set.projIcc a b hab.le t)
    have hw_cont : Continuous w :=
      continuous_const.add (continuous_const.mul
        (((u.derivMap 1).continuous.comp continuous_projIcc).pow 2))
    have hw_deriv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt w (w' t) (Set.Icc a b) t := by
      intro t ht
      have hd1 := hasDerivWithinAt_derivMap1_Icc hab u ⟨t, ht⟩
      have hsq := (hd1.pow 2).const_mul κ |>.const_add 1
      refine hsq.congr_deriv ?_
      simp only [w', Set.projIcc_of_mem hab.le ht, Nat.cast_ofNat]
      ring
    let M0 : ℝ := ‖u‖
    let K : ℝ := 2 * |κ| * |lam| * M0 ^ 2 + 1
    have hK_nn : 0 ≤ K := by positivity
    have hw_bound : ∀ t ∈ Set.Icc a b, |w' t| ≤ K * |w t| := by
      intro t ht
      let pt : Set.Icc a b := ⟨t, ht⟩
      have hode := h.ode pt
      have hsp := h.spacelike pt
      have hw_eq : w t = 1 + κ * (u.derivMap 1 pt) ^ 2 := by
        simp [w, pt, Set.projIcc_of_mem hab.le ht]
      have hw_le1 : w t ≤ 1 := by
        rw [hw_eq]
        have hle0 : κ * (u.derivMap 1 pt) ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hκ.le (sq_nonneg _)
        linarith
      have hw_nn : 0 ≤ w t := hw_eq ▸ hsp
      have hrpow_le : (w t) ^ (3 / 2 : ℝ) ≤ |w t| := by
        have h32 : (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) := by norm_num
        rw [h32, Real.rpow_add' hw_nn (by norm_num), Real.rpow_one, abs_of_nonneg hw_nn]
        have hsqrt : (w t) ^ (1 / 2 : ℝ) ≤ 1 := by
          rw [← Real.sqrt_eq_rpow]
          exact Real.sqrt_le_one.mpr hw_le1
        nlinarith
      have h2_eq : u.derivMap 2 pt = -(lam * u pt * (w t) ^ (3 / 2 : ℝ)) := by
        rw [← hw_eq] at hode
        linarith
      have hwp_eq : w' t = -2 * κ * lam * u pt * u.derivMap 1 pt * (w t) ^ (3 / 2 : ℝ) := by
        simp only [w', Set.projIcc_of_mem hab.le ht]
        change 2 * κ * u.derivMap 1 pt * u.derivMap 2 pt = _
        rw [h2_eq]
        ring
      have hu_le : |u pt| ≤ M0 := by
        change |u pt| ≤ ‖u‖
        exact u.norm_apply_le pt
      have hup_le : |u.derivMap 1 pt| ≤ M0 := by
        change |u.derivMap 1 pt| ≤ ‖u‖
        exact u.norm_derivMap_apply_le 1 pt
      calc |w' t|
          = (2 * |κ| * |lam|) * |u pt| * |u.derivMap 1 pt| * |(w t) ^ (3 / 2 : ℝ)| := by
            rw [hwp_eq]
            simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ (2 * |κ| * |lam|) * M0 * M0 * |w t| := by
            rw [abs_of_nonneg (Real.rpow_nonneg hw_nn _)]
            gcongr
        _ ≤ K * |w t| := by
            have heq : (2 * |κ| * |lam|) * M0 * M0 = K - 1 := by simp [K]; ring
            rw [heq]
            nlinarith [abs_nonneg (w t)]
    have hw_zero_right : ∀ t ∈ Set.Icc x0.1 b, w t = 0 := by
      refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := K) (f' := w')
        hw_cont.continuousOn (fun t ht ↦ ?_) ?_ fun t ht ↦ ?_
      · have ht_icc : t ∈ Set.Icc a b := ⟨x0.2.1.trans ht.1, ht.2.le⟩
        have hmem : Set.Icc t b ∈ 𝓝[Set.Ici t] t := Icc_mem_nhdsGE ht.2
        exact (hw_deriv t ht_icc).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset hmem fun s hs ↦ ⟨x0.2.1.trans (ht.1.trans hs.1), hs.2⟩)
      · simp [w, Set.projIcc_of_mem hab.le x0.2, hx0_eq]
      · exact hw_bound t ⟨x0.2.1.trans ht.1, ht.2.le⟩
    have hw_zero_left : ∀ t ∈ Set.Icc a x0.1, w t = 0 := by
      let g : ℝ → ℝ := fun s ↦ w (a + x0.1 - s)
      let g' : ℝ → ℝ := fun s ↦ -(w' (a + x0.1 - s))
      have hg_cont : ContinuousOn g (Set.Icc a x0.1) :=
        (hw_cont.comp (continuous_const.sub continuous_id)).continuousOn
      have hg_deriv : ∀ s ∈ Set.Ico a x0.1, HasDerivWithinAt g (g' s) (Set.Ici s) s := by
        intro s hs
        have hmap : a + x0.1 - s ∈ Set.Icc a b := ⟨by linarith [hs.2], by linarith [hs.1, x0.2.2]⟩
        have hderiv := hw_deriv (a + x0.1 - s) hmap
        have hmem : Set.Icc s x0.1 ∈ 𝓝[Set.Ici s] s := Icc_mem_nhdsGE hs.2
        have hlin : HasDerivWithinAt (fun y ↦ a + x0.1 - y) (-1) (Set.Icc s x0.1) s :=
          (hasDerivAt_id s).const_sub (a + x0.1) |>.hasDerivWithinAt
        have hcomp := hderiv.scomp s hlin
          fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1, hs.1, x0.2.2]⟩
        refine (hcomp.congr_deriv (by simp [g'])).mono_of_mem_nhdsWithin hmem
      have hg_bound : ∀ s ∈ Set.Ico a x0.1, ‖g' s‖ ≤ K * ‖g s‖ := by
        intro s hs
        simpa [g, g', Real.norm_eq_abs] using hw_bound (a + x0.1 - s)
          ⟨by linarith [hs.2], by linarith [hs.1, x0.2.2]⟩
      have hg0 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hg_cont hg_deriv
        (by simp [g, w, Set.projIcc_of_mem hab.le x0.2, hx0_eq]) hg_bound
      intro t ht
      have hs := hg0 (a + x0.1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      simpa [g] using hs
    have hw_zero : ∀ t ∈ Set.Icc a b, w t = 0 := fun t ht ↦ by
      rcases le_total t x0.1 with hle | hge
      · exact hw_zero_left t ⟨ht.1, hle⟩
      · exact hw_zero_right t ⟨hge, ht.2⟩
    have hrolle : ∃ (c : ℝ) (hc : c ∈ Set.Ioo a b),
        u.derivMap 1 ⟨c, Set.Ioo_subset_Icc_self hc⟩ = 0 := by
      have hc : ContinuousOn u.extend (Set.Icc a b) := u.continuous_extend.continuousOn
      have heq : u.extend a = u.extend b := by
        rw [u.extend_of_mem (Set.left_mem_Icc.mpr hab.le), h.bc_left,
          u.extend_of_mem (Set.right_mem_Icc.mpr hab.le), h.bc_right]
      let f' : ℝ → ℝ := fun t ↦ u.derivMap 1 (Set.projIcc a b hab.le t)
      have hrol := exists_hasDerivAt_eq_zero hab hc heq (f' := f') fun x hx ↦ by
        refine (hasDerivAt_extend_Ioo2 hab u hx).congr_deriv ?_
        dsimp [f']
        rw [Set.projIcc_of_mem hab.le (Set.Ioo_subset_Icc_self hx)]
      obtain ⟨c, hc_ioo, hc_eq⟩ := hrol
      refine ⟨c, hc_ioo, ?_⟩
      dsimp [f'] at hc_eq
      rwa [Set.projIcc_of_mem hab.le (Set.Ioo_subset_Icc_self hc_ioo)] at hc_eq
    obtain ⟨c, hc, hce⟩ := hrolle
    have hwc := hw_zero c (Set.Ioo_subset_Icc_self hc)
    simp only [w, Set.projIcc_of_mem hab.le (Set.Ioo_subset_Icc_self hc), hce, sq, mul_zero,
      add_zero] at hwc
    norm_num at hwc

theorem isCurvatureSolOn_iff_quasilinear {a b κ lam : ℝ} {u : ContDiffIcc 2 a b ℝ} :
    IsCurvatureSolOn κ lam u ↔ IsQuasilinearCurvatureSolOn κ lam u := by
  constructor
  · intro h
    have hpos := spacelike_pos_of_isCurvatureSolOn h
    refine ⟨h.hab, hpos, fun x ↦ ?_, h.bc_left, h.bc_right⟩
    have hpow_pos : 0 < (1 + κ * (u.derivMap 1 x) ^ 2) ^ (3 / 2 : ℝ) :=
      Real.rpow_pos_of_pos (hpos x) _
    rw [div_eq_iff hpow_pos.ne']
    exact h.ode x
  · rintro ⟨hab, hpos, hode, ha, hb⟩
    refine ⟨hab, fun x ↦ (hpos x).le, fun x ↦ ?_, ha, hb⟩
    have hpow_pos : 0 < (1 + κ * (u.derivMap 1 x) ^ 2) ^ (3 / 2 : ℝ) :=
      Real.rpow_pos_of_pos (hpos x) _
    exact (div_eq_iff hpow_pos.ne').mp (hode x)

theorem isCurvatureSolOn_iff_div {a b κ lam : ℝ} {u : ContDiffIcc 2 a b ℝ} :
    IsCurvatureSolOn κ lam u ↔ IsDivCurvatureSolOn κ lam u := by
  rw [isCurvatureSolOn_iff_quasilinear]
  have hdrv_fn : ∀ (hab : a < b) (hpos : ∀ x : Set.Icc a b, 0 < 1 + κ * (u.derivMap 1 x) ^ 2)
      {x : ℝ} (hx : x ∈ Set.Ioo a b),
      HasDerivAt
        (fun t ↦ u.derivMap 1 (Set.projIcc a b hab.le t) /
          Real.sqrt (1 + κ * (u.derivMap 1 (Set.projIcc a b hab.le t)) ^ 2))
        (u.derivMap 2 ⟨x, Set.Ioo_subset_Icc_self hx⟩ /
          (1 + κ * (u.derivMap 1 ⟨x, Set.Ioo_subset_Icc_self hx⟩) ^ 2) ^ (3 / 2 : ℝ)) x := by
    intro hab hpos x hx
    let px : Set.Icc a b := ⟨x, Set.Ioo_subset_Icc_self hx⟩
    have hsp : 0 < 1 + κ * (u.derivMap 1 px) ^ 2 := hpos px
    have hproj : Set.projIcc a b hab.le x = px :=
      Set.projIcc_of_mem hab.le (Set.Ioo_subset_Icc_self hx)
    have hd1 : HasDerivAt (fun t ↦ u.derivMap 1 (Set.projIcc a b hab.le t))
        (u.derivMap 2 px) x := hasDerivAt_derivMap1_Ioo hab u hx
    have hinner : HasDerivAt (fun t ↦ 1 + κ * (u.derivMap 1 (Set.projIcc a b hab.le t)) ^ 2)
        (2 * κ * u.derivMap 1 px * u.derivMap 2 px) x := by
      have h := ((hd1.pow 2).const_mul κ).const_add 1
      refine h.congr_deriv ?_
      simp only [hproj, Nat.cast_ofNat]
      ring
    have hsqrt : HasDerivAt
        (fun t ↦ Real.sqrt (1 + κ * (u.derivMap 1 (Set.projIcc a b hab.le t)) ^ 2))
        ((2 * κ * u.derivMap 1 px * u.derivMap 2 px) /
          (2 * Real.sqrt (1 + κ * (u.derivMap 1 px) ^ 2))) x := by
      refine (HasDerivAt.sqrt hinner (by rw [hproj]; exact hsp.ne')).congr_deriv ?_
      rw [hproj, div_eq_mul_inv, mul_comm]
    have hsqrt_ne : Real.sqrt (1 + κ * (u.derivMap 1 (Set.projIcc a b hab.le x)) ^ 2) ≠ 0 := by
      rw [hproj]
      exact (Real.sqrt_pos.mpr hsp).ne'
    have hq := hd1.div hsqrt hsqrt_ne
    refine hq.congr_deriv ?_
    rw [hproj]
    change (u.derivMap 2 px * √(1 + κ * u.derivMap 1 px ^ 2) -
        u.derivMap 1 px * (2 * κ * u.derivMap 1 px * u.derivMap 2 px /
          (2 * √(1 + κ * u.derivMap 1 px ^ 2)))) /
        √(1 + κ * u.derivMap 1 px ^ 2) ^ 2 =
      u.derivMap 2 px / (1 + κ * u.derivMap 1 px ^ 2) ^ (3 / 2 : ℝ)
    have hr : √(1 + κ * u.derivMap 1 px ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsp).ne'
    have hpow : (1 + κ * u.derivMap 1 px ^ 2) ^ (3 / 2 : ℝ) =
        (1 + κ * u.derivMap 1 px ^ 2) * √(1 + κ * u.derivMap 1 px ^ 2) := by
      have h32 : (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) := by norm_num
      rw [h32, Real.rpow_add hsp, Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hpow, Real.sq_sqrt hsp.le]
    field_simp [hr, hsp.ne']
    rw [Real.sq_sqrt hsp.le]
    ring
  constructor
  · rintro ⟨hab, hpos, hode, ha, hb⟩
    refine ⟨hab, hpos, fun x hx ↦ ?_, ha, hb⟩
    have hd := hdrv_fn hab hpos hx
    refine hd.congr_deriv ?_
    have hxode := hode ⟨x, Set.Ioo_subset_Icc_self hx⟩
    rw [neg_div] at hxode
    linarith
  · rintro ⟨hab, hpos, hdiv, ha, hb⟩
    refine ⟨hab, hpos, fun x ↦ ?_, ha, hb⟩
    let lhs : Set.Icc a b → ℝ := fun y ↦
      -(u.derivMap 2 y) / (1 + κ * (u.derivMap 1 y) ^ 2) ^ (3 / 2 : ℝ)
    let rhs : Set.Icc a b → ℝ := fun y ↦ lam * u y
    have hcl : Continuous lhs := by
      refine (u.derivMap 2).continuous.neg.div ?_ fun y ↦
        (Real.rpow_pos_of_pos (hpos y) _).ne'
      exact (continuous_const.add
        (continuous_const.mul ((u.derivMap 1).continuous.pow 2))).rpow_const
        fun y ↦ Or.inl (hpos y).ne'
    have hcr : Continuous rhs := continuous_const.mul (map_continuous u)
    have hclo : IsClosed {y : Set.Icc a b | lhs y = rhs y} := isClosed_eq hcl hcr
    have hsub : {y : Set.Icc a b | y.1 ∈ Set.Ioo a b} ⊆ {y : Set.Icc a b | lhs y = rhs y} := by
      intro y hy
      have hd1 := hdrv_fn hab hpos hy
      have hd2 := hdiv y.1 hy
      have heq := hd1.unique hd2
      have h1 : lhs y = -(u.derivMap 2 y / (1 + κ * (u.derivMap 1 y) ^ 2) ^ (3 / 2 : ℝ)) :=
        neg_div _ _
      change lhs y = rhs y
      rw [h1, heq, neg_neg]
    have hdens : Dense {y : Set.Icc a b | y.1 ∈ Set.Ioo a b} := by
      rw [dense_iff_closure_eq, eq_univ_iff_forall]
      intro y
      have hy_cl : y.1 ∈ closure (Set.Ioo a b) := by
        rw [closure_Ioo hab.ne]
        exact y.2
      rw [Metric.mem_closure_iff] at hy_cl ⊢
      intro ε hε
      obtain ⟨t, ht, hdist⟩ := hy_cl ε hε
      exact ⟨⟨t, Set.Ioo_subset_Icc_self ht⟩, ht, hdist⟩
    have huniv : {y : Set.Icc a b | lhs y = rhs y} = Set.univ :=
      hclo.closure_eq ▸ (Set.univ_subset_iff.mp ((hdens.closure_eq ▸ closure_mono hsub)))
    have hxmem : x ∈ {y : Set.Icc a b | lhs y = rhs y} := by rw [huniv]; trivial
    exact hxmem

/-! ### Curvature Solutions and Nodal Solutions on `[0, 1]` -/

/-- Classical solution to (1.4) on `[0, 1]`. -/
def IsCurvatureSol (κ lam : ℝ) (u : ContDiffIcc 2 0 1 ℝ) : Prop :=
  IsCurvatureSolOn κ lam u

@[simp]
theorem isCurvatureSol_iff {κ lam : ℝ} {u : ContDiffIcc 2 0 1 ℝ} :
    IsCurvatureSol κ lam u ↔ IsCurvatureSolOn κ lam u := by rfl

theorem IsCurvatureSol.hab {κ lam : ℝ} {u : ContDiffIcc 2 0 1 ℝ} (_h : IsCurvatureSol κ lam u) :
    (0 : ℝ) < 1 := zero_lt_one

theorem IsCurvatureSol.spacelike {κ lam : ℝ} {u : ContDiffIcc 2 0 1 ℝ}
    (h : IsCurvatureSol κ lam u) :
    ∀ x : Set.Icc (0 : ℝ) 1, 0 ≤ 1 + κ * (u.derivMap 1 x) ^ 2 :=
  IsCurvatureSolOn.spacelike h

theorem IsCurvatureSol.ode {κ lam : ℝ} {u : ContDiffIcc 2 0 1 ℝ}
    (h : IsCurvatureSol κ lam u) :
    ∀ x : Set.Icc (0 : ℝ) 1,
      -(u.derivMap 2 x) = lam * u x * (1 + κ * (u.derivMap 1 x) ^ 2) ^ (3 / 2 : ℝ) :=
  IsCurvatureSolOn.ode h

theorem IsCurvatureSol.bc_left {κ lam : ℝ} {u : ContDiffIcc 2 0 1 ℝ}
    (h : IsCurvatureSol κ lam u) : u ⟨0, by norm_num⟩ = 0 :=
  IsCurvatureSolOn.bc_left h

theorem IsCurvatureSol.bc_right {κ lam : ℝ} {u : ContDiffIcc 2 0 1 ℝ}
    (h : IsCurvatureSol κ lam u) : u ⟨1, by norm_num⟩ = 0 :=
  IsCurvatureSolOn.bc_right h

/-- An $S^\nu_n$-solution of (1.4) on `[0, 1]`. -/
def IsNodalCurvatureSol (κ : ℝ) (ν : Sign) (n : ℕ) (lam : ℝ)
    (u : ContDiffIcc 2 0 1 ℝ) : Prop :=
  IsCurvatureSol κ lam u ∧ ∃ v : C1Zero, (∀ x : Set.Icc (0 : ℝ) 1, v.1 x = u x) ∧ v ∈ nodalClass ν n

theorem isNodalCurvatureSol_def (κ : ℝ) (ν : Sign) (n : ℕ) (lam : ℝ)
    (u : ContDiffIcc 2 0 1 ℝ) :
    IsNodalCurvatureSol κ ν n lam u ↔
      IsCurvatureSol κ lam u ∧
        ∃ v : C1Zero, (∀ x : Set.Icc (0 : ℝ) 1, v.1 x = u x) ∧ v ∈ nodalClass ν n := by
  rfl

theorem IsNodalCurvatureSol.to_sol {κ : ℝ} {ν : Sign} {n : ℕ} {lam : ℝ} {u : ContDiffIcc 2 0 1 ℝ}
    (h : IsNodalCurvatureSol κ ν n lam u) : IsCurvatureSol κ lam u := h.1

theorem IsNodalCurvatureSol.toC1Zero_mem {κ : ℝ} {ν : Sign} {n : ℕ} {lam : ℝ}
    {u : ContDiffIcc 2 0 1 ℝ} (h : IsNodalCurvatureSol κ ν n lam u) :
    toC1Zero u h.to_sol.bc_left h.to_sol.bc_right ∈ nodalClass ν n := by
  rcases h with ⟨hsol, v, hv_eq, hv_mem⟩
  have hveq : toC1Zero u hsol.bc_left hsol.bc_right = v := by
    ext x
    rw [toC1Zero_apply, hv_eq]
  rwa [hveq]

theorem IsNodalCurvatureSol.of_sol_mem {κ : ℝ} {ν : Sign} {n : ℕ} {lam : ℝ}
    {u : ContDiffIcc 2 0 1 ℝ} (hsol : IsCurvatureSol κ lam u)
    (hmem : toC1Zero u hsol.bc_left hsol.bc_right ∈ nodalClass ν n) :
    IsNodalCurvatureSol κ ν n lam u :=
  ⟨hsol, toC1Zero u hsol.bc_left hsol.bc_right, fun x ↦ toC1Zero_apply u _ _ x, hmem⟩

/-! ### The Elliptic Constant `B`, Spectrum Curves, and Minkowski Quadrature `J` -/

/-- Elliptic constant $B = \int_0^1 \frac{d\theta}{\sqrt{\theta^{-4} - 1}}$ from `(1.5)`. -/
noncomputable def constB : ℝ :=
  ∫ θ in (0 : ℝ)..1, (Real.sqrt (θ ^ (-4 : ℝ) - 1))⁻¹

theorem constB_def :
    constB = ∫ θ in (0 : ℝ)..1, (Real.sqrt (θ ^ (-4 : ℝ) - 1))⁻¹ := by rfl

/-- Equivalent non-singular representation
$B = \int_0^1 \frac{\theta^2}{\sqrt{1 - \theta^4}}\,d\theta$. -/
theorem constB_eq_integral_sq_div :
    constB = ∫ θ in (0 : ℝ)..1, θ ^ 2 / Real.sqrt (1 - θ ^ 4) := by
  rw [constB_def, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  have hθ_pos : 0 < θ := hθ.1
  have h4 : θ ^ (-4 : ℝ) - 1 = (1 - θ ^ 4) / (θ ^ 2) ^ 2 := by
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hθ_pos.le, Real.rpow_natCast]
    field_simp [hθ_pos.ne']
  rw [h4, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (sq_nonneg θ), inv_div]

private lemma integrable_inv_sqrt_one_sub_sq :
    IntervalIntegrable (fun θ : ℝ ↦ (Real.sqrt (1 - θ ^ 2))⁻¹) volume 0 1 := by
  have hrpow : IntervalIntegrable (fun θ : ℝ ↦ (1 - θ) ^ (-1 / 2 : ℝ)) volume 0 1 := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) (r := (-1 / 2 : ℝ))
      (by norm_num)
    simpa [sub_zero] using (h.comp_sub_left 1).symm
  have hcont : ContinuousOn (fun θ : ℝ ↦ (Real.sqrt (1 + θ))⁻¹) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    refine ContinuousOn.inv₀ (ContinuousOn.sqrt (by fun_prop)) fun θ hθ ↦ ?_
    exact (Real.sqrt_pos.mpr (by linarith [hθ.1])).ne'
  have hmul := hrpow.mul_continuousOn hcont
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hmul ⊢
  refine hmul.congr_fun (fun θ hθ ↦ ?_) measurableSet_Ioc
  have h1m : 0 ≤ 1 - θ := by linarith [hθ.2]
  have hfac : 1 - θ ^ 2 = (1 - θ) * (1 + θ) := by ring
  have hneg : (-1 / 2 : ℝ) = -((1 / 2 : ℝ)) := by norm_num
  rw [hfac, Real.sqrt_mul h1m, mul_inv, hneg]
  dsimp only
  rw [Real.rpow_neg h1m, ← Real.sqrt_eq_rpow]

private lemma integral_inv_sqrt_one_sub_sq :
    ∫ θ in (0 : ℝ)..1, (Real.sqrt (1 - θ ^ 2))⁻¹ = π / 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := (0 : ℝ)) (b := 1)
    zero_le_one Real.continuous_arcsin.continuousOn
    (fun θ hθ ↦ by
      simpa only [one_div] using Real.hasDerivAt_arcsin (by linarith [hθ.1]) (by linarith [hθ.2]))
    integrable_inv_sqrt_one_sub_sq
  simpa [Real.arcsin_one, Real.arcsin_zero] using h

private lemma integrable_sq_div_sqrt_one_sub_pow4 :
    IntervalIntegrable (fun θ : ℝ ↦ θ ^ 2 / Real.sqrt (1 - θ ^ 4)) volume 0 1 := by
  have hcont : ContinuousOn (fun θ : ℝ ↦ θ ^ 2 / Real.sqrt (1 + θ ^ 2)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    refine (continuousOn_pow 2).div (ContinuousOn.sqrt (by fun_prop)) fun θ _ ↦ ?_
    exact (Real.sqrt_pos.mpr (by positivity)).ne'
  have hmul := integrable_inv_sqrt_one_sub_sq.mul_continuousOn hcont
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hmul ⊢
  refine hmul.congr_fun (fun θ hθ ↦ ?_) measurableSet_Ioc
  have h1m : 0 ≤ 1 - θ ^ 2 := by nlinarith [hθ.1, hθ.2]
  have hfac : 1 - θ ^ 4 = (1 - θ ^ 2) * (1 + θ ^ 2) := by ring
  dsimp only
  rw [hfac, Real.sqrt_mul h1m, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

theorem constB_pos : 0 < constB := by
  rw [constB_eq_integral_sq_div]
  let f : ℝ → ℝ := fun θ ↦ θ ^ 2 / Real.sqrt (1 - θ ^ 4)
  have hint : IntervalIntegrable f volume 0 1 := integrable_sq_div_sqrt_one_sub_pow4
  have h01 : (∫ θ in (0 : ℝ)..(1 / 2), f θ) + (∫ θ in (1 / 2 : ℝ)..1, f θ) =
      ∫ θ in (0 : ℝ)..1, f θ :=
    intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num)))
      (hint.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num)))
  have h123 : (∫ θ in (1 / 2 : ℝ)..(3 / 4), f θ) + (∫ θ in (3 / 4 : ℝ)..1, f θ) =
      ∫ θ in (1 / 2 : ℝ)..1, f θ :=
    intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num)))
      (hint.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num)))
  have hnonneg1 : 0 ≤ ∫ θ in (0 : ℝ)..(1 / 2), f θ :=
    intervalIntegral.integral_nonneg (by norm_num) fun θ _ ↦ div_nonneg (sq_nonneg _)
      (Real.sqrt_nonneg _)
  have hnonneg2 : 0 ≤ ∫ θ in (3 / 4 : ℝ)..1, f θ :=
    intervalIntegral.integral_nonneg (by norm_num) fun θ _ ↦ div_nonneg (sq_nonneg _)
      (Real.sqrt_nonneg _)
  have hmid : (1 / 16 : ℝ) ≤ ∫ θ in (1 / 2 : ℝ)..(3 / 4), f θ := by
    have hconst : (∫ _ in (1 / 2 : ℝ)..(3 / 4), (1 / 4 : ℝ)) = 1 / 16 := by
      simp only [intervalIntegral.integral_const, smul_eq_mul]
      norm_num
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (hint.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))) fun θ hθ ↦ ?_
    have hθ_nn : 0 ≤ θ := by linarith [hθ.1]
    have hθ_le : θ ≤ 3 / 4 := hθ.2
    have hθ4 : θ ^ 4 ≤ (3 / 4 : ℝ) ^ 4 := by gcongr
    have hden_pos : 0 < Real.sqrt (1 - θ ^ 4) := Real.sqrt_pos.mpr (by linarith)
    have hden_le : Real.sqrt (1 - θ ^ 4) ≤ 1 :=
      Real.sqrt_le_one.mpr (by linarith [pow_nonneg hθ_nn 4])
    have hnum_ge : (1 / 4 : ℝ) ≤ θ ^ 2 := by
      have h1 : (1 / 2 : ℝ) ≤ θ := hθ.1
      nlinarith
    have hf_ge : (1 / 4 : ℝ) ≤ θ ^ 2 / Real.sqrt (1 - θ ^ 4) := by
      rw [le_div_iff₀ hden_pos]
      nlinarith
    exact hf_ge
  linarith

theorem eight_constB_sq_lt_pi_sq : 8 * constB ^ 2 < π ^ 2 := by
  let f : ℝ → ℝ := fun θ ↦ θ ^ 2 / Real.sqrt (1 - θ ^ 4)
  let g : ℝ → ℝ := fun θ ↦ (Real.sqrt 2)⁻¹ * (Real.sqrt (1 - θ ^ 2))⁻¹
  have hf_int : IntervalIntegrable f volume 0 1 := integrable_sq_div_sqrt_one_sub_pow4
  have hg_int : IntervalIntegrable g volume 0 1 :=
    integrable_inv_sqrt_one_sub_sq.const_mul (Real.sqrt 2)⁻¹
  have hf_int_0h : IntervalIntegrable f volume 0 (1 / 2) :=
    hf_int.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))
  have hg_int_0h : IntervalIntegrable g volume 0 (1 / 2) :=
    hg_int.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))
  have hf_int_h1 : IntervalIntegrable f volume (1 / 2) 1 :=
    hf_int.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))
  have hg_int_h1 : IntervalIntegrable g volume (1 / 2) 1 :=
    hg_int.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))
  have hfg_le : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, f θ < g θ := by
    intro θ hθ
    have h1m : 0 < 1 - θ ^ 2 := by nlinarith [hθ.1, hθ.2]
    have h1p : 0 < 1 + θ ^ 2 := by positivity
    have hfac : 1 - θ ^ 4 = (1 - θ ^ 2) * (1 + θ ^ 2) := by ring
    have hf_eq : f θ = (θ ^ 2 / Real.sqrt (1 + θ ^ 2)) * (Real.sqrt (1 - θ ^ 2))⁻¹ := by
      simp only [f, hfac, Real.sqrt_mul h1m.le]
      ring
    rw [hf_eq]
    have hcomp : θ ^ 2 / Real.sqrt (1 + θ ^ 2) < (Real.sqrt 2)⁻¹ := by
      have hsq : θ ^ 2 < 1 := by nlinarith [hθ.1, hθ.2]
      have hsq_eq : θ ^ 2 * Real.sqrt 2 = Real.sqrt (θ ^ 4 * 2) := by
        rw [← Real.sqrt_sq (sq_nonneg θ), ← Real.sqrt_mul (by positivity)]
        ring_nf
      have hmul : θ ^ 2 * Real.sqrt 2 < Real.sqrt (1 + θ ^ 2) := by
        rw [hsq_eq]
        refine Real.sqrt_lt_sqrt (by positivity) ?_
        nlinarith [sq_nonneg θ]
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr h1p), ← div_eq_inv_mul,
        lt_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
      exact hmul
    exact mul_lt_mul_of_pos_right hcomp (inv_pos.mpr (Real.sqrt_pos.mpr h1m))
  have hhalf_lt : (∫ θ in (0 : ℝ)..(1 / 2), f θ) < ∫ θ in (0 : ℝ)..(1 / 2), g θ := by
    have hgap : (1 / 6 : ℝ) ≤ ∫ θ in (0 : ℝ)..(1 / 2), (g θ - f θ) := by
      have hdiff_int : IntervalIntegrable (fun θ ↦ g θ - f θ) volume 0 (1 / 2) :=
        hg_int_0h.sub hf_int_0h
      have hconst : (∫ _ in (0 : ℝ)..(1 / 2), (1 / 3 : ℝ)) = 1 / 6 := by
        simp only [intervalIntegral.integral_const, smul_eq_mul]
        norm_num
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hdiff_int
        fun θ hθ ↦ ?_
      have h1m_ge : 3 / 4 ≤ 1 - θ ^ 2 := by nlinarith [hθ.1, hθ.2]
      have h1m_pos : 0 < 1 - θ ^ 2 := by linarith
      have hg_ge : (Real.sqrt 2)⁻¹ ≤ g θ := by
        have hsq_le : Real.sqrt (1 - θ ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [hθ.1])
        have hinv_ge : 1 ≤ (Real.sqrt (1 - θ ^ 2))⁻¹ :=
          one_le_inv₀ (Real.sqrt_pos.mpr h1m_pos) |>.mpr hsq_le
        simpa [g] using mul_le_mul_of_nonneg_left hinv_ge (inv_nonneg.mpr (Real.sqrt_nonneg 2))
      have hf_le : f θ ≤ (1 / 4 : ℝ) / Real.sqrt (3 / 4) := by
        have hnum_le : θ ^ 2 ≤ 1 / 4 := by nlinarith [hθ.1, hθ.2]
        have hden_ge : Real.sqrt (3 / 4) ≤ Real.sqrt (1 - θ ^ 4) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg θ, hθ.1, hθ.2])
        exact div_le_div₀ (by positivity) hnum_le (Real.sqrt_pos.mpr (by norm_num)) hden_ge
      have hs2 : Real.sqrt 2 < 15 / 10 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      have hs34 : 8 / 10 < Real.sqrt (3 / 4) := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      have h1 : (2 / 3 : ℝ) < (Real.sqrt 2)⁻¹ := by
        rw [← one_div, lt_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
        linarith
      have h2 : (1 / 4 : ℝ) / Real.sqrt (3 / 4) < (1 / 3 : ℝ) := by
        rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
        linarith
      linarith
    have hsub := intervalIntegral.integral_sub hg_int_0h hf_int_0h
    linarith
  have htail_le : (∫ θ in (1 / 2 : ℝ)..1, f θ) ≤ ∫ θ in (1 / 2 : ℝ)..1, g θ := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    have hf_on : IntegrableOn f (Set.Ioo (1 / 2) 1) := by
      rwa [← integrableOn_Ioc_iff_integrableOn_Ioo,
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    have hg_on : IntegrableOn g (Set.Ioo (1 / 2) 1) := by
      rwa [← integrableOn_Ioc_iff_integrableOn_Ioo,
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    refine setIntegral_mono_on hf_on hg_on measurableSet_Ioo fun θ hθ ↦ ?_
    exact (hfg_le θ ⟨by linarith [hθ.1], hθ.2⟩).le
  have hf_add := intervalIntegral.integral_add_adjacent_intervals hf_int_0h hf_int_h1
  have hg_add := intervalIntegral.integral_add_adjacent_intervals hg_int_0h hg_int_h1
  have hg_val : ∫ θ in (0 : ℝ)..1, g θ = (Real.sqrt 2)⁻¹ * (π / 2) := by
    simp only [g, intervalIntegral.integral_const_mul, integral_inv_sqrt_one_sub_sq]
  have hB_lt : constB < (Real.sqrt 2)⁻¹ * (π / 2) := by
    rw [constB_eq_integral_sq_div, ← hg_val]
    linarith
  have hsq : constB ^ 2 < ((Real.sqrt 2)⁻¹ * (π / 2)) ^ 2 :=
    sq_lt_sq' (by linarith [constB_pos]) hB_lt
  have heq : ((Real.sqrt 2)⁻¹ * (π / 2)) ^ 2 = π ^ 2 / 8 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt zero_le_two]
    ring
  linarith

/-- The bifurcation curve $\mathfrak{S}^\nu_n := \{(\lambda, \|u_\lambda\|_\infty) :
(\lambda, u_\lambda) \text{ is an } S^\nu_n\text{-solution of } (1.4),\, \lambda > 0\}$. -/
def spectrumCurve (κ : ℝ) (ν : Sign) (n : ℕ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ ∃ u : ContDiffIcc 2 0 1 ℝ,
    IsNodalCurvatureSol κ ν n p.1 u ∧ p.2 = ‖u.derivMap 0‖}

theorem spectrumCurve_def (κ : ℝ) (ν : Sign) (n : ℕ) :
    spectrumCurve κ ν n =
      {p | 0 < p.1 ∧ ∃ u : ContDiffIcc 2 0 1 ℝ,
        IsNodalCurvatureSol κ ν n p.1 u ∧ p.2 = ‖u.derivMap 0‖} := by rfl

theorem mem_spectrumCurve_iff (κ : ℝ) (ν : Sign) (n : ℕ) (p : ℝ × ℝ) :
    p ∈ spectrumCurve κ ν n ↔
      0 < p.1 ∧ ∃ u : ContDiffIcc 2 0 1 ℝ,
        IsNodalCurvatureSol κ ν n p.1 u ∧ p.2 = ‖u.derivMap 0‖ := by rfl

/-- The first positive symmetric solution curve $\mathcal{S}_1 = \mathfrak{S}^+_1$. -/
def spectrumCurvePos (κ : ℝ) : Set (ℝ × ℝ) :=
  spectrumCurve κ .pos 1

theorem spectrumCurvePos_def (κ : ℝ) :
    spectrumCurvePos κ = spectrumCurve κ .pos 1 := by rfl

/-- Minkowski quadrature time map $J(\lambda, \xi)$ from `(5.6)` (`main.tex:714`). -/
noncomputable def quadratureJ (κ lam ξ : ℝ) : ℝ :=
  Real.sqrt (-κ) * ∫ θ in (0 : ℝ)..1,
    ξ / Real.sqrt (1 - (1 - lam * (κ / 2) * ξ ^ 2 * (1 - θ ^ 2)) ^ (-2 : ℝ))

theorem quadratureJ_def (κ lam ξ : ℝ) :
    quadratureJ κ lam ξ = Real.sqrt (-κ) * ∫ θ in (0 : ℝ)..1,
      ξ / Real.sqrt (1 - (1 - lam * (κ / 2) * ξ ^ 2 * (1 - θ ^ 2)) ^ (-2 : ℝ)) := by rfl

/-! ### Endpoint-Simplicity Counterexample for `S^ν_n` Openness -/

/-- Literal wording from `main.tex:188-190` requiring simplicity of zeros only on `(0, 1)` rather
than on all of `[0, 1]`. -/
def naiveNodalSet (ν : Sign) (n : ℕ) : Set C1Zero :=
  {u | 0 < n ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ hx : x ∈ Set.Icc (0 : ℝ) 1,
      u.1 ⟨x, hx⟩ = 0 → u.1.derivMap 1 ⟨x, hx⟩ ≠ 0) ∧
    ({x : ℝ | ∃ hx : x ∈ Set.Ioo (0 : ℝ) 1,
      u.1 ⟨x, Set.Ioo_subset_Icc_self hx⟩ = 0}).Finite ∧
    ({x : ℝ | ∃ hx : x ∈ Set.Ioo (0 : ℝ) 1,
      u.1 ⟨x, Set.Ioo_subset_Icc_self hx⟩ = 0}).ncard = n - 1 ∧
    (∃ δ > 0, ∀ x ∈ Set.Ioo (0 : ℝ) δ,
      ∀ hx : x ∈ Set.Icc (0 : ℝ) 1, 0 < ν.toReal * u.1 ⟨x, hx⟩)}

theorem mem_naiveNodalSet_iff {ν : Sign} {n : ℕ} {u : C1Zero} :
    u ∈ naiveNodalSet ν n ↔
      0 < n ∧
        (∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ hx : x ∈ Set.Icc (0 : ℝ) 1,
          u.1 ⟨x, hx⟩ = 0 → u.1.derivMap 1 ⟨x, hx⟩ ≠ 0) ∧
        ({x : ℝ | ∃ hx : x ∈ Set.Ioo (0 : ℝ) 1,
          u.1 ⟨x, Set.Ioo_subset_Icc_self hx⟩ = 0}).Finite ∧
        ({x : ℝ | ∃ hx : x ∈ Set.Ioo (0 : ℝ) 1,
          u.1 ⟨x, Set.Ioo_subset_Icc_self hx⟩ = 0}).ncard = n - 1 ∧
        (∃ δ > 0, ∀ x ∈ Set.Ioo (0 : ℝ) δ,
          ∀ hx : x ∈ Set.Icc (0 : ℝ) 1, 0 < ν.toReal * u.1 ⟨x, hx⟩) := by rfl

/-- Without requiring simple zeros at the endpoints `0` and `1`, `naiveNodalSet .pos 1` is NOT
open in `C1Zero` (`main.tex:188-190` vs `main.tex:271`), as witnessed by `u(x) = x(1 - x)^2`. -/
theorem not_isOpen_naiveNodalSet : ¬ IsOpen (naiveNodalSet .pos 1) := by
  intro hopen
  let uf : ℝ → ℝ := fun x ↦ x * (1 - x) ^ 2
  have huf_cd : ContDiffOn ℝ 1 uf (Set.Icc 0 1) := by fun_prop
  let u : C1Zero := C1Zero.ofContDiffOn uf huf_cd (by simp [uf]) (by simp [uf])
  have hu_mem : u ∈ naiveNodalSet .pos 1 := by
    have hemp : {x : ℝ | ∃ hx : x ∈ Set.Ioo (0 : ℝ) 1,
        u.1 ⟨x, Set.Ioo_subset_Icc_self hx⟩ = 0} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      intro hx hzx
      have hpos : 0 < x * (1 - x) ^ 2 := mul_pos hx.1 (sq_pos_of_pos (sub_pos.mpr hx.2))
      change uf x = 0 at hzx
      linarith
    refine ⟨one_pos, ?_, ?_, ?_, 1, zero_lt_one, ?_⟩
    · intro x hx _ hzx
      have hpos : 0 < x * (1 - x) ^ 2 := mul_pos hx.1 (sq_pos_of_pos (sub_pos.mpr hx.2))
      change uf x = 0 at hzx
      linarith
    · rw [hemp]; exact Set.finite_empty
    · rw [hemp]; simp
    · intro x hx _
      simp only [Sign.toReal_pos, one_mul, C1Zero.ofContDiffOn_apply, u, uf]
      exact mul_pos hx.1 (sq_pos_of_pos (sub_pos.mpr hx.2))
  rw [Metric.isOpen_iff] at hopen
  obtain ⟨r, hr, hball⟩ := hopen u hu_mem
  let ε : ℝ := min (r / 4) (1 / 2)
  have hε_pos : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε_half : ε ≤ 1 / 2 := min_le_right _ _
  have hε_r : ε < r := (min_le_left _ _).trans_lt (by linarith)
  let vf : ℝ → ℝ := fun x ↦ x * (1 - x) * (1 - x - ε)
  have hvf_cd : ContDiffOn ℝ 1 vf (Set.Icc 0 1) := by fun_prop
  let v : C1Zero := C1Zero.ofContDiffOn vf hvf_cd (by simp [vf]) (by simp [vf])
  have hdist : v ∈ Metric.ball u r := by
    rw [Metric.mem_ball, dist_eq_norm, C1Zero.norm_eq_max]
    have h0 : ‖(v - u).1.derivMap 0‖ ≤ ε := by
      rw [ContinuousMap.norm_le _ hε_pos.le]
      intro x
      rw [Real.norm_eq_abs, ContDiffIcc.derivMap_zero_apply]
      have hval : (v - u).1 x = -ε * (x.1 * (1 - x.1)) := by
        change vf x.1 - uf x.1 = _
        simp only [vf, uf]
        ring
      rw [hval, abs_mul, abs_neg, abs_of_pos hε_pos]
      have hbd : |x.1 * (1 - x.1)| ≤ 1 := by
        rw [abs_of_nonneg (mul_nonneg x.2.1 (sub_nonneg.mpr x.2.2))]
        nlinarith [x.2.1, x.2.2]
      nlinarith
    have h1 : ‖(v - u).1.derivMap 1‖ ≤ ε := by
      rw [ContinuousMap.norm_le _ hε_pos.le]
      intro x
      have hdv : (v - u).1.derivMap 1 x = v.1.derivMap 1 x - u.1.derivMap 1 x := by
        rw [← ContDiffIcc.derivMapCLM_apply, ← ContDiffIcc.derivMapCLM_apply,
          ← ContDiffIcc.derivMapCLM_apply]
        change (ContDiffIcc.derivMapCLM 1 (v.1 - u.1)) x = _
        rw [map_sub, ContinuousMap.sub_apply]
      have hu_d : HasDerivAt uf ((1 - x.1) ^ 2 - 2 * x.1 * (1 - x.1)) x.1 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) * (1 - t))
            ((-1) * (1 - x.1) + (1 - x.1) * (-1)) x.1 :=
          ((hasDerivAt_id' x.1).const_sub 1).mul ((hasDerivAt_id' x.1).const_sub 1)
        have hmul := (hasDerivAt_id' x.1).mul h1
        refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv
          (by ring)
        simp only [Pi.mul_apply, uf]
        ring
      have hv_d : HasDerivAt vf
          ((1 - x.1) * (1 - x.1 - ε) - x.1 * (1 - x.1 - ε) - x.1 * (1 - x.1)) x.1 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t * (1 - t)) (1 * (1 - x.1) + x.1 * (-1)) x.1 :=
          (hasDerivAt_id' x.1).mul ((hasDerivAt_id' x.1).const_sub 1)
        have h2 : HasDerivAt (fun t : ℝ ↦ 1 - t - ε) (-1) x.1 :=
          ((hasDerivAt_id' x.1).const_sub 1).sub_const ε
        have hmul := h1.mul h2
        change HasDerivAt vf _ x.1 at hmul
        exact hmul.congr_deriv (by ring)
      have hsub_d : (v - u).1.derivMap 1 x = -ε * (1 - 2 * x.1) := by
        rw [hdv]
        change (C1Zero.ofContDiffOn vf hvf_cd _ _).1.derivMap 1 x -
          (C1Zero.ofContDiffOn uf huf_cd _ _).1.derivMap 1 x = _
        rw [C1Zero.ofContDiffOn_derivMap_one, C1Zero.ofContDiffOn_derivMap_one]
        rw [hu_d.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one _ x.2),
          hv_d.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one _ x.2)]
        ring
      change |(v - u).1.derivMap 1 x| ≤ ε
      rw [hsub_d, abs_mul, abs_neg, abs_of_pos hε_pos]
      have hbd : |1 - 2 * x.1| ≤ 1 := abs_le.mpr ⟨by linarith [x.2.2], by linarith [x.2.1]⟩
      nlinarith
    exact (max_le h0 h1).trans_lt hε_r
  have hv_mem := hball hdist
  have hzeros : {x : ℝ | ∃ hx : x ∈ Set.Ioo (0 : ℝ) 1,
      v.1 ⟨x, Set.Ioo_subset_Icc_self hx⟩ = 0} = {1 - ε} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, C1Zero.ofContDiffOn_apply, v, vf]
    constructor
    · rintro ⟨hx, hzx⟩
      have hne1 : x ≠ 0 := hx.1.ne'
      have hne2 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
      rcases mul_eq_zero.mp hzx with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact absurd h1 hne1
        · exact absurd h2 hne2
      · linarith
    · rintro rfl
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      ring
  obtain ⟨_, _, _, hcard, _⟩ := hv_mem
  rw [hzeros, Set.ncard_singleton] at hcard
  norm_num at hcard

end Papers.arxiv_1411_6182
