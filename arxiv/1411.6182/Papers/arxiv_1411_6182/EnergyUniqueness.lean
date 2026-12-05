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

public import Papers.arxiv_1411_6182.Equations

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Energy Conservation, IVP Uniqueness, and Non-Degenerate Zeros for `arXiv:1411.6182v1`

This module proves the first-integral energy identity `(2.4)`/`(5.2)`, local Lipschitz
uniqueness for initial-value problems of the mean-curvature ODE `(1.4)` via Grönwall's
inequality on `ℝ × ℝ`, strict positivity of the eigenvalue parameter $\lambda > 0$ for any
nontrivial solution, and Lemma 2.1 (every nontrivial solution has only finitely many simple zeros
in $[0, 1]$ and lies in $S^\nu_n$ for some $\nu \in \{+, -\}$ and $n \ge 1$).

## Main declarations

* `IsCurvatureODEOn`: equation `(1.4)` on `[a, b]` without Dirichlet boundary conditions.
* `first_integral_curvature_ode`, `first_integral_curvature_on`: conservation of
  $\lambda \frac{\kappa}{2} u(x)^2 - (1 + \kappa (u'(x))^2)^{-1/2}$ along solutions.
* `curvature_ivp_unique`, `eq_zero_of_isCurvatureODEOn_zero`: Grönwall IVP uniqueness.
* `simple_zeros_of_isCurvatureSol`, `lam_pos_of_isCurvatureSol`, `lemma_2_1`: zero-simplicity,
  eigenvalue positivity, and membership in some nodal class $S^\nu_n$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1411.6182v1`):
* Section 2 (`main.tex:307-390`): Lemma 2.1, IVP `(2.1)`, and first integral `(2.4)`.
* Section 5 (`main.tex:684-688`): first integral `(5.2)` for $\kappa < 0$.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Real Topology

namespace Papers.arxiv_1411_6182

/-! ### Derivative Helpers for `ContDiffIcc 2 a b ℝ` -/

theorem hasDerivWithinAt_extend_Icc {a b : ℝ} (hab : a < b) (u : ContDiffIcc 2 a b ℝ)
    (x : Set.Icc a b) :
    HasDerivWithinAt u.extend (u.derivMap 1 x) (Set.Icc a b) x := by
  have hdiff : DifferentiableWithinAt ℝ (iteratedDerivWithin 0 u.extend (Set.Icc a b))
      (Set.Icc a b) x :=
    u.contDiffOn_extend.differentiableOn_iteratedDerivWithin (by norm_num)
      (uniqueDiffOn_Icc hab) x x.2
  simpa [iteratedDerivWithin_zero, iteratedDerivWithin_one,
    ContDiffIcc.derivMap_apply_eq_iteratedDerivWithin] using hdiff.hasDerivWithinAt

theorem hasDerivAt_extend_Ioo {a b : ℝ} (hab : a < b) (u : ContDiffIcc 2 a b ℝ)
    {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    HasDerivAt u.extend (u.derivMap 1 ⟨x, Set.Ioo_subset_Icc_self hx⟩) x :=
  (hasDerivWithinAt_extend_Icc hab u ⟨x, Set.Ioo_subset_Icc_self hx⟩).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

theorem hasDerivWithinAt_derivMap1_Icc {a b : ℝ} (hab : a < b) (u : ContDiffIcc 2 a b ℝ)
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

theorem hasDerivAt_derivMap1_Ioo {a b : ℝ} (hab : a < b) (u : ContDiffIcc 2 a b ℝ)
    {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (fun t ↦ u.derivMap 1 (Set.projIcc a b hab.le t))
      (u.derivMap 2 ⟨x, Set.Ioo_subset_Icc_self hx⟩) x :=
  (hasDerivWithinAt_derivMap1_Icc hab u ⟨x, Set.Ioo_subset_Icc_self hx⟩).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

/-! ### Mean-Curvature ODE Without Boundary Conditions and Symmetries -/

/-- Classical $C^2([a, b])$ solution to the mean-curvature ODE `-u'' = λ u [1 + κ (u')^2]^{3/2}`
on `[a, b]` with `0 ≤ 1 + κ (u')^2` (without boundary conditions). -/
def IsCurvatureODEOn {a b : ℝ} (κ lam : ℝ) (u : ContDiffIcc 2 a b ℝ) : Prop :=
  a < b ∧
    (∀ x : Set.Icc a b, 0 ≤ 1 + κ * (u.derivMap 1 x) ^ 2) ∧
    (∀ x : Set.Icc a b,
      -(u.derivMap 2 x) = lam * u x * (1 + κ * (u.derivMap 1 x) ^ 2) ^ (3 / 2 : ℝ))

theorem isCurvatureODEOn_def {a b : ℝ} (κ lam : ℝ) (u : ContDiffIcc 2 a b ℝ) :
    IsCurvatureODEOn κ lam u ↔
      a < b ∧
        (∀ x : Set.Icc a b, 0 ≤ 1 + κ * (u.derivMap 1 x) ^ 2) ∧
        (∀ x : Set.Icc a b,
          -(u.derivMap 2 x) = lam * u x * (1 + κ * (u.derivMap 1 x) ^ 2) ^ (3 / 2 : ℝ)) := by
  rfl

theorem IsCurvatureODEOn.hab {a b κ lam : ℝ} {u : ContDiffIcc 2 a b ℝ}
    (h : IsCurvatureODEOn κ lam u) : a < b := h.1

theorem IsCurvatureODEOn.spacelike {a b κ lam : ℝ} {u : ContDiffIcc 2 a b ℝ}
    (h : IsCurvatureODEOn κ lam u) :
    ∀ x : Set.Icc a b, 0 ≤ 1 + κ * (u.derivMap 1 x) ^ 2 := h.2.1

theorem IsCurvatureODEOn.ode {a b κ lam : ℝ} {u : ContDiffIcc 2 a b ℝ}
    (h : IsCurvatureODEOn κ lam u) :
    ∀ x : Set.Icc a b,
      -(u.derivMap 2 x) = lam * u x * (1 + κ * (u.derivMap 1 x) ^ 2) ^ (3 / 2 : ℝ) := h.2.2

theorem IsCurvatureSolOn.to_ode {a b κ lam : ℝ} {u : ContDiffIcc 2 a b ℝ}
    (h : IsCurvatureSolOn κ lam u) : IsCurvatureODEOn κ lam u :=
  ⟨h.hab, h.spacelike, h.ode⟩

theorem IsCurvatureSol.to_ode {κ lam : ℝ} {u : ContDiffIcc 2 0 1 ℝ}
    (h : IsCurvatureSol κ lam u) : IsCurvatureODEOn κ lam u :=
  (isCurvatureSol_iff.mp h).to_ode

theorem isCurvatureODEOn_zero {a b : ℝ} (hab : a < b) (κ lam : ℝ) :
    IsCurvatureODEOn κ lam (0 : ContDiffIcc 2 a b ℝ) := by
  refine ⟨hab, fun x ↦ ?_, fun x ↦ ?_⟩
  · simp [ContDiffIcc.derivMap_zero]
  · simp [ContDiffIcc.derivMap_zero, ContDiffIcc.zero_apply]

theorem IsCurvatureODEOn.of_Ioo {a b κ lam : ℝ} {u : ContDiffIcc 2 a b ℝ}
    (hab : a < b)
    (hsp : ∀ x : Set.Icc a b, 0 ≤ 1 + κ * (u.derivMap 1 x) ^ 2)
    (hode : ∀ (x : ℝ) (hx : x ∈ Set.Ioo a b),
      -(u.derivMap 2 ⟨x, Set.Ioo_subset_Icc_self hx⟩) =
        lam * u ⟨x, Set.Ioo_subset_Icc_self hx⟩ *
          (1 + κ * (u.derivMap 1 ⟨x, Set.Ioo_subset_Icc_self hx⟩) ^ 2) ^ (3 / 2 : ℝ)) :
    IsCurvatureODEOn κ lam u := by
  refine ⟨hab, hsp, fun x ↦ ?_⟩
  let lhs : Set.Icc a b → ℝ := fun y ↦ -(u.derivMap 2 y)
  let rhs : Set.Icc a b → ℝ := fun y ↦
    lam * u y * (1 + κ * (u.derivMap 1 y) ^ 2) ^ (3 / 2 : ℝ)
  have hcl : Continuous lhs := (u.derivMap 2).continuous.neg
  have hcr : Continuous rhs := by
    refine (continuous_const.mul (map_continuous u)).mul ?_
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

theorem IsCurvatureODEOn.restrict {a b c d κ lam : ℝ} {u : ContDiffIcc 2 a b ℝ}
    (hu : IsCurvatureODEOn κ lam u) (hac : a ≤ c) (hdb : d ≤ b) (hcd : c < d) :
    IsCurvatureODEOn κ lam (ContDiffIcc.restrictCLM hac hdb u) := by
  refine ⟨hcd, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [ContDiffIcc.restrictCLM_derivMap_apply_of_lt hac hdb hcd]
    exact hu.spacelike ⟨x.1, Set.Icc_subset_Icc hac hdb x.2⟩
  · rw [ContDiffIcc.restrictCLM_derivMap_apply_of_lt hac hdb hcd,
      ContDiffIcc.restrictCLM_derivMap_apply_of_lt hac hdb hcd, ContDiffIcc.restrictCLM_apply]
    exact hu.ode ⟨x.1, Set.Icc_subset_Icc hac hdb x.2⟩

theorem IsCurvatureODEOn.neg {a b κ lam : ℝ} {u : ContDiffIcc 2 a b ℝ}
    (hu : IsCurvatureODEOn κ lam u) : IsCurvatureODEOn κ lam (-u) := by
  refine ⟨hu.hab, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [ContDiffIcc.derivMap_neg, ContinuousMap.neg_apply, neg_sq]
    exact hu.spacelike x
  · rw [ContDiffIcc.derivMap_neg, ContDiffIcc.derivMap_neg, ContinuousMap.neg_apply,
      ContinuousMap.neg_apply, ContDiffIcc.neg_apply, neg_sq, neg_neg]
    have hode := hu.ode x
    linarith

theorem IsCurvatureSolOn.neg {a b κ lam : ℝ} {u : ContDiffIcc 2 a b ℝ}
    (hu : IsCurvatureSolOn κ lam u) : IsCurvatureSolOn κ lam (-u) := by
  have hode := hu.to_ode.neg
  refine IsCurvatureSolOn.of_Ioo hode.hab hode.spacelike
    (fun x hx ↦ hode.ode ⟨x, Set.Ioo_subset_Icc_self hx⟩) ?_ ?_
  · rw [ContDiffIcc.neg_apply, hu.bc_left, neg_zero]
  · rw [ContDiffIcc.neg_apply, hu.bc_right, neg_zero]

theorem IsCurvatureSol.neg {κ lam : ℝ} {u : ContDiffIcc 2 0 1 ℝ}
    (hu : IsCurvatureSol κ lam u) : IsCurvatureSol κ lam (-u) :=
  isCurvatureSol_iff.mpr (isCurvatureSol_iff.mp hu).neg

@[simp]
theorem isNodalCurvatureSol_flip_iff {κ lam : ℝ} {ν : Sign} {n : ℕ} {u : ContDiffIcc 2 0 1 ℝ} :
    IsNodalCurvatureSol κ ν.flip n lam u ↔ IsNodalCurvatureSol κ ν n lam (-u) := by
  have hneg : ∀ (w : ContDiffIcc 2 0 1 ℝ) (μ : Sign),
      ∀ (hw0 : w ⟨0, by norm_num⟩ = 0) (hw1 : w ⟨1, by norm_num⟩ = 0),
      IsNodalCurvatureSol κ μ.flip n lam w →
        IsNodalCurvatureSol κ μ n lam (-w) := by
    intro w μ hw0 hw1 hw
    have hsol' : IsCurvatureSol κ lam (-w) := hw.to_sol.neg
    refine IsNodalCurvatureSol.of_sol_mem hsol' ?_
    have hmem := mem_nodalClass_iff_deriv_pos.mp hw.toC1Zero_mem
    rcases hmem with ⟨hn, hsimp, hncard, hν0⟩
    refine mem_nodalClass_iff_deriv_pos.mpr ⟨hn, fun x hzx ↦ ?_, ?_, ?_⟩
    · rw [toC1Zero_derivMap_one, ContDiffIcc.derivMap_neg, ContinuousMap.neg_apply, neg_ne_zero]
      rw [toC1Zero_apply, ContDiffIcc.neg_apply, neg_eq_zero] at hzx
      have hx := hsimp x (by rw [toC1Zero_apply]; exact hzx)
      rwa [toC1Zero_derivMap_one] at hx
    · have heq : {x : ℝ | ∃ hx : x ∈ Set.Ioo (0 : ℝ) 1,
          (toC1Zero (-w) hsol'.bc_left hsol'.bc_right).1 ⟨x, Set.Ioo_subset_Icc_self hx⟩ = 0} =
          {x : ℝ | ∃ hx : x ∈ Set.Ioo (0 : ℝ) 1,
            (toC1Zero w hw0 hw1).1 ⟨x, Set.Ioo_subset_Icc_self hx⟩ = 0} := by
        ext x
        simp only [Set.mem_ofPred_eq, toC1Zero_apply, ContDiffIcc.neg_apply, neg_eq_zero]
      rwa [heq]
    · rw [toC1Zero_derivMap_one, Set.Icc.mk_zero, ContDiffIcc.derivMap_neg,
        ContinuousMap.neg_apply]
      rw [toC1Zero_derivMap_one, Set.Icc.mk_zero, Sign.toReal_flip] at hν0
      linarith
  constructor
  · intro hw
    exact hneg u ν hw.to_sol.bc_left hw.to_sol.bc_right hw
  · intro hnw
    have heq : -(-u) = u := neg_neg u
    have hfl : ν.flip.flip = ν := by cases ν <;> rfl
    have h := hneg (-u) ν.flip hnw.to_sol.bc_left hnw.to_sol.bc_right
      (by simpa [hfl] using hnw)
    simpa [heq] using h

theorem isNodalCurvatureSol_neg_iff {κ lam : ℝ} {n : ℕ} {u : ContDiffIcc 2 0 1 ℝ} :
    IsNodalCurvatureSol κ .neg n lam u ↔ IsNodalCurvatureSol κ .pos n lam (-u) := by
  simpa using isNodalCurvatureSol_flip_iff (ν := .pos) (u := u)

/-! ### First Integral `(2.4)` / `(5.2)` -/

/-- Conservation of the first integral `(2.4)` / `(5.2)` along any strictly spacelike
solution of the mean-curvature ODE `(1.4)` on `[a, b]`. -/
theorem first_integral_curvature_ode {a b κ lam : ℝ} {u : ContDiffIcc 2 a b ℝ}
    (h : IsCurvatureODEOn κ lam u)
    (hsp : ∀ x : Set.Icc a b, 0 < 1 + κ * (u.derivMap 1 x) ^ 2)
    (x y : Set.Icc a b) :
    lam * (κ / 2) * (u x) ^ 2 - (Real.sqrt (1 + κ * (u.derivMap 1 x) ^ 2))⁻¹ =
      lam * (κ / 2) * (u y) ^ 2 - (Real.sqrt (1 + κ * (u.derivMap 1 y) ^ 2))⁻¹ := by
  let hab := h.hab
  let H : ℝ → ℝ := fun t ↦
    lam * (κ / 2) * (u.extend t) ^ 2 -
      (Real.sqrt (1 + κ * (u.derivMap 1 (Set.projIcc a b hab.le t)) ^ 2))⁻¹
  have hH_cont : ContinuousOn H (Set.Icc a b) := by
    have hsq : Continuous
        (fun t ↦ Real.sqrt (1 + κ * (u.derivMap 1 (Set.projIcc a b hab.le t)) ^ 2)) :=
      (continuous_const.add (continuous_const.mul
        (((u.derivMap 1).continuous.comp continuous_projIcc).pow 2))).sqrt
    refine ((continuous_const.mul (u.continuous_extend.pow 2)).continuousOn.sub ?_)
    refine hsq.continuousOn.inv₀ fun t ht ↦ ?_
    rw [Set.projIcc_of_mem hab.le ht]
    exact (Real.sqrt_pos.mpr (hsp ⟨t, ht⟩)).ne'
  have hH_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt H 0 t := by
    intro t ht
    let pt : Set.Icc a b := ⟨t, Set.Ioo_subset_Icc_self ht⟩
    have hproj : Set.projIcc a b hab.le t = pt :=
      Set.projIcc_of_mem hab.le (Set.Ioo_subset_Icc_self ht)
    have hd0 : HasDerivAt u.extend (u.derivMap 1 pt) t := hasDerivAt_extend_Ioo hab u ht
    have hd1 : HasDerivAt (fun s ↦ u.derivMap 1 (Set.projIcc a b hab.le s))
        (u.derivMap 2 pt) t := hasDerivAt_derivMap1_Ioo hab u ht
    have ht1 : HasDerivAt (fun s ↦ lam * (κ / 2) * (u.extend s) ^ 2)
        (lam * κ * u pt * u.derivMap 1 pt) t := by
      have hsm := (hd0.mul hd0).const_mul (lam * (κ / 2))
      refine (hsm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
      · simp only [Pi.mul_def, sq]
      · rw [u.extend_of_mem pt.2]
        ring
    let rad : ℝ → ℝ := fun s ↦ 1 + κ * (u.derivMap 1 (Set.projIcc a b hab.le s)) ^ 2
    have hrad_pos : 0 < rad t := by
      dsimp [rad]
      rw [hproj]
      exact hsp pt
    have hrad : HasDerivAt rad (2 * κ * u.derivMap 1 pt * u.derivMap 2 pt) t := by
      have hsm := ((hd1.mul hd1).const_mul κ).const_add 1
      refine (hsm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
      · simp only [rad, Pi.mul_def, sq]
      · rw [hproj]
        ring
    have hsq_rad : HasDerivAt (fun s ↦ Real.sqrt (rad s))
        ((2 * κ * u.derivMap 1 pt * u.derivMap 2 pt) / (2 * Real.sqrt (rad t))) t := by
      refine (HasDerivAt.sqrt hrad hrad_pos.ne').congr_deriv ?_
      rw [div_eq_mul_inv, mul_comm]
    have hinv : HasDerivAt (fun s ↦ (Real.sqrt (rad s))⁻¹)
        (-(((2 * κ * u.derivMap 1 pt * u.derivMap 2 pt) / (2 * Real.sqrt (rad t)))) /
          (Real.sqrt (rad t)) ^ 2) t :=
      hsq_rad.inv (Real.sqrt_pos.mpr hrad_pos).ne'
    have hsub := ht1.sub hinv
    refine hsub.congr_deriv ?_
    have hrad_eq : rad t = 1 + κ * (u.derivMap 1 pt) ^ 2 := by simp [rad, hproj]
    have hode := h.ode pt
    have hrne : Real.sqrt (rad t) ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
    have h32 : (1 + κ * (u.derivMap 1 pt) ^ 2) ^ (3 / 2 : ℝ) =
        rad t * Real.sqrt (rad t) := by
      have he32 : (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) := by norm_num
      rw [← hrad_eq, he32, Real.rpow_add hrad_pos, Real.rpow_one, Real.sqrt_eq_rpow]
    have hu2 : u.derivMap 2 pt = -(lam * u pt * (rad t * Real.sqrt (rad t))) := by
      rw [← h32]
      linarith
    rw [hu2, Real.sq_sqrt hrad_pos.le]
    field_simp [hrne, hrad_pos.ne']
    ring
  have hconst : ∀ s t, s ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ t → H s = H t := by
    intro s t hs ht hst
    rcases eq_or_lt_of_le hst with rfl | hlt
    · rfl
    · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope H (fun _ ↦ 0) hlt
        (hH_cont.mono (Set.Icc_subset_Icc hs.1 ht.2))
        fun z hz ↦ hH_deriv z ⟨hs.1.trans_lt hz.1, hz.2.trans_le ht.2⟩
      have hne : t - s ≠ 0 := (sub_pos.mpr hlt).ne'
      have hdiff : H t - H s = 0 := by
        calc H t - H s = ((H t - H s) / (t - s)) * (t - s) := by field_simp [hne]
          _ = 0 * (t - s) := by rw [hce]
          _ = 0 := zero_mul _
      linarith
  have hx_eq_Hy : H x.1 = H y.1 := by
    rcases le_total x.1 y.1 with hxy | hyx
    · exact hconst x.1 y.1 x.2 y.2 hxy
    · exact (hconst y.1 x.1 y.2 x.2 hyx).symm
  simpa [H, u.extend_of_mem x.2, u.extend_of_mem y.2,
    Set.projIcc_of_mem hab.le x.2, Set.projIcc_of_mem hab.le y.2] using hx_eq_Hy

theorem first_integral_curvature_on {a b κ lam : ℝ} {u : ContDiffIcc 2 a b ℝ}
    (h : IsCurvatureSolOn κ lam u) (x y : Set.Icc a b) :
    lam * (κ / 2) * (u x) ^ 2 - (Real.sqrt (1 + κ * (u.derivMap 1 x) ^ 2))⁻¹ =
      lam * (κ / 2) * (u y) ^ 2 - (Real.sqrt (1 + κ * (u.derivMap 1 y) ^ 2))⁻¹ :=
  first_integral_curvature_ode h.to_ode (spacelike_pos_of_isCurvatureSolOn h) x y

/-- At any two zeros of a solution with `κ ≠ 0`, the squared first derivatives agree. -/
theorem sq_deriv_eq_of_zero_eq {a b κ lam : ℝ} {u : ContDiffIcc 2 a b ℝ}
    (h : IsCurvatureODEOn κ lam u) (hsp : ∀ x : Set.Icc a b, 0 < 1 + κ * (u.derivMap 1 x) ^ 2)
    (hκ : κ ≠ 0) {x y : Set.Icc a b} (hx : u x = 0) (hy : u y = 0) :
    (u.derivMap 1 x) ^ 2 = (u.derivMap 1 y) ^ 2 := by
  have hfi := first_integral_curvature_ode h hsp x y
  rw [hx, hy] at hfi
  simp only [sq, mul_zero, zero_sub, neg_inj] at hfi
  have hinv := inv_inj.mp hfi
  have hsq : Real.sqrt (1 + κ * (u.derivMap 1 x * u.derivMap 1 x)) ^ 2 =
      Real.sqrt (1 + κ * (u.derivMap 1 y * u.derivMap 1 y)) ^ 2 := by rw [hinv]
  rw [Real.sq_sqrt (by simpa [sq] using hsp x |>.le),
    Real.sq_sqrt (by simpa [sq] using hsp y |>.le)] at hsq
  have hmul : κ * (u.derivMap 1 x * u.derivMap 1 x) =
      κ * (u.derivMap 1 y * u.derivMap 1 y) := by linarith
  have hres := mul_left_cancel₀ hκ hmul
  simpa [sq] using hres

/-! ### Grönwall IVP Uniqueness for `(1.4)` -/

private lemma rpow_three_halves_sub_abs_le {y z R : ℝ}
    (hy0 : 0 ≤ y) (hyR : y ≤ R) (hz0 : 0 ≤ z) (hzR : z ≤ R) :
    |y ^ (3 / 2 : ℝ) - z ^ (3 / 2 : ℝ)| ≤ 2 * Real.sqrt R * |y - z| := by
  have hmono : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ R →
      0 ≤ v ^ (3 / 2 : ℝ) - u ^ (3 / 2 : ℝ) ∧
        v ^ (3 / 2 : ℝ) - u ^ (3 / 2 : ℝ) ≤ 2 * Real.sqrt R * (v - u) := by
    intro u v hu0 huv hvR
    have hv0 : 0 ≤ v := hu0.trans huv
    have h32 : (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) := by norm_num
    have hu_eq : u ^ (3 / 2 : ℝ) = Real.sqrt u ^ 3 := by
      rw [h32, Real.rpow_add' hu0 (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
      calc u * Real.sqrt u = Real.sqrt u ^ 2 * Real.sqrt u := by rw [Real.sq_sqrt hu0]
        _ = Real.sqrt u ^ 3 := by ring
    have hv_eq : v ^ (3 / 2 : ℝ) = Real.sqrt v ^ 3 := by
      rw [h32, Real.rpow_add' hv0 (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
      calc v * Real.sqrt v = Real.sqrt v ^ 2 * Real.sqrt v := by rw [Real.sq_sqrt hv0]
        _ = Real.sqrt v ^ 3 := by ring
    let s : ℝ := Real.sqrt v
    let t : ℝ := Real.sqrt u
    have ht0 : 0 ≤ t := Real.sqrt_nonneg u
    have hts : t ≤ s := Real.sqrt_le_sqrt huv
    have hsR : s ≤ Real.sqrt R := Real.sqrt_le_sqrt hvR
    have htR : t ≤ Real.sqrt R := hts.trans hsR
    have hst_nn : 0 ≤ s - t := sub_nonneg.mpr hts
    have hpow_fac : s ^ 3 - t ^ 3 = (s - t) * (s ^ 2 + s * t + t ^ 2) := by ring
    have hpoly_le : s ^ 2 + s * t + t ^ 2 ≤ (s + t) ^ 2 := by
      nlinarith [mul_nonneg ht0 (ht0.trans hts)]
    have hdiff_le : s ^ 3 - t ^ 3 ≤ (s - t) * (s + t) ^ 2 := by
      rw [hpow_fac]
      exact mul_le_mul_of_nonneg_left hpoly_le hst_nn
    have hdiff_eq : (s - t) * (s + t) ^ 2 = (s ^ 2 - t ^ 2) * (s + t) := by ring
    have hs2 : s ^ 2 = v := Real.sq_sqrt hv0
    have ht2 : t ^ 2 = u := Real.sq_sqrt hu0
    have hvu : s ^ 2 - t ^ 2 = v - u := by rw [hs2, ht2]
    have hst_le : s + t ≤ 2 * Real.sqrt R := by linarith
    refine ⟨?_, ?_⟩
    · rw [hv_eq, hu_eq, hpow_fac]
      exact mul_nonneg hst_nn (by positivity)
    · rw [hv_eq, hu_eq]
      calc s ^ 3 - t ^ 3
          ≤ (v - u) * (s + t) := by rw [← hvu, ← hdiff_eq]; exact hdiff_le
        _ ≤ (v - u) * (2 * Real.sqrt R) :=
            mul_le_mul_of_nonneg_left hst_le (sub_nonneg.mpr huv)
        _ = 2 * Real.sqrt R * (v - u) := by ring
  rcases le_total y z with hyz | hzy
  · obtain ⟨hnn, hle⟩ := hmono hy0 hyz hzR
    rw [abs_sub_comm (y ^ (3 / 2 : ℝ)), abs_of_nonneg hnn, abs_sub_comm y z,
      abs_of_nonneg (sub_nonneg.mpr hyz)]
    exact hle
  · obtain ⟨hnn, hle⟩ := hmono hz0 hzy hyR
    rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hzy)]
    exact hle

/-- Initial-value uniqueness for the mean-curvature ODE `(1.4)` on `[a, b]`: two $C^2([a, b])$
solutions agreeing in value and first derivative at any $t_0 \in [a, b]$ coincide on `[a, b]`. -/
theorem curvature_ivp_unique {a b κ lam : ℝ} {u v : ContDiffIcc 2 a b ℝ}
    (hu : IsCurvatureODEOn κ lam u) (hv : IsCurvatureODEOn κ lam v)
    (t0 : Set.Icc a b) (h0 : u t0 = v t0) (h1 : u.derivMap 1 t0 = v.derivMap 1 t0) :
    u = v := by
  let hab : a < b := hu.hab
  let F : ℝ → ℝ × ℝ := fun t ↦
    (u.extend t - v.extend t,
      u.derivMap 1 (Set.projIcc a b hab.le t) - v.derivMap 1 (Set.projIcc a b hab.le t))
  let F' : ℝ → ℝ × ℝ := fun t ↦
    (u.derivMap 1 (Set.projIcc a b hab.le t) - v.derivMap 1 (Set.projIcc a b hab.le t),
      u.derivMap 2 (Set.projIcc a b hab.le t) - v.derivMap 2 (Set.projIcc a b hab.le t))
  have hF_cont : Continuous F := by
    refine Continuous.prodMk (u.continuous_extend.sub v.continuous_extend) ?_
    exact ((u.derivMap 1).continuous.comp continuous_projIcc).sub
      ((v.derivMap 1).continuous.comp continuous_projIcc)
  have hF_deriv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt F (F' t) (Set.Icc a b) t := by
    intro t ht
    have hd0 : HasDerivWithinAt (fun s ↦ u.extend s - v.extend s)
        (u.derivMap 1 ⟨t, ht⟩ - v.derivMap 1 ⟨t, ht⟩) (Set.Icc a b) t :=
      (hasDerivWithinAt_extend_Icc hab u ⟨t, ht⟩).sub (hasDerivWithinAt_extend_Icc hab v ⟨t, ht⟩)
    have hd1 : HasDerivWithinAt
        (fun s ↦ u.derivMap 1 (Set.projIcc a b hab.le s) -
          v.derivMap 1 (Set.projIcc a b hab.le s))
        (u.derivMap 2 ⟨t, ht⟩ - v.derivMap 2 ⟨t, ht⟩) (Set.Icc a b) t :=
      (hasDerivWithinAt_derivMap1_Icc hab u ⟨t, ht⟩).sub
        (hasDerivWithinAt_derivMap1_Icc hab v ⟨t, ht⟩)
    have hclm :
        (ContinuousLinearMap.toSpanSingleton ℝ
            (u.derivMap 1 ⟨t, ht⟩ - v.derivMap 1 ⟨t, ht⟩)).prod
          (ContinuousLinearMap.toSpanSingleton ℝ
            (u.derivMap 2 ⟨t, ht⟩ - v.derivMap 2 ⟨t, ht⟩)) =
          ContinuousLinearMap.toSpanSingleton ℝ (F' t) :=
      ContinuousLinearMap.ext fun x ↦ Prod.ext
        (by simp [F', Set.projIcc_of_mem hab.le ht])
        (by simp [F', Set.projIcc_of_mem hab.le ht])
    change HasFDerivWithinAt F (ContinuousLinearMap.toSpanSingleton ℝ (F' t)) (Set.Icc a b) t
    exact hclm ▸ hd0.hasFDerivWithinAt.prodMk hd1.hasFDerivWithinAt
  let M0 : ℝ := max ‖u‖ ‖v‖
  let M1 : ℝ := max ‖u.derivMap 1‖ ‖v.derivMap 1‖
  have hM0_nn : 0 ≤ M0 := le_max_of_le_left (norm_nonneg u)
  have hM1_nn : 0 ≤ M1 := le_max_of_le_left (norm_nonneg (u.derivMap 1))
  let R : ℝ := 1 + |κ| * M1 ^ 2
  have hR_pos : 0 < R := by positivity
  let K : ℝ := max 1 (|lam| * (R ^ (3 / 2 : ℝ) + 4 * M0 * Real.sqrt R * |κ| * M1))
  have hK_ge1 : 1 ≤ K := le_max_left _ _
  have hF_bound : ∀ t ∈ Set.Icc a b, ‖F' t‖ ≤ K * ‖F t‖ := by
    intro t ht
    let pt : Set.Icc a b := ⟨t, ht⟩
    have hproj : Set.projIcc a b hab.le t = pt := Set.projIcc_of_mem hab.le ht
    have hF_norm : ‖F t‖ =
        max |u pt - v pt| |u.derivMap 1 pt - v.derivMap 1 pt| := by
      simp [F, Prod.norm_def, Real.norm_eq_abs, u.extend_of_mem ht, v.extend_of_mem ht, hproj, pt]
    have h1_le : |u.derivMap 1 pt - v.derivMap 1 pt| ≤ ‖F t‖ := by
      rw [hF_norm]
      exact le_max_right _ _
    have h0_le : |u pt - v pt| ≤ ‖F t‖ := by
      rw [hF_norm]
      exact le_max_left _ _
    have hu1_le : |u.derivMap 1 pt| ≤ M1 :=
      (Real.norm_eq_abs _ ▸ (u.derivMap 1).norm_coe_le_norm pt).trans (le_max_left _ _)
    have hv1_le : |v.derivMap 1 pt| ≤ M1 :=
      (Real.norm_eq_abs _ ▸ (v.derivMap 1).norm_coe_le_norm pt).trans (le_max_right _ _)
    have hv0_le : |v pt| ≤ M0 :=
      (v.norm_apply_le pt).trans (le_max_right _ _)
    let au : ℝ := 1 + κ * (u.derivMap 1 pt) ^ 2
    let av : ℝ := 1 + κ * (v.derivMap 1 pt) ^ 2
    have hau_nn : 0 ≤ au := hu.spacelike pt
    have hav_nn : 0 ≤ av := hv.spacelike pt
    have hau_le : au ≤ R := by
      have h1 : κ * (u.derivMap 1 pt) ^ 2 ≤ |κ| * M1 ^ 2 := by
        calc κ * (u.derivMap 1 pt) ^ 2
            ≤ |κ * (u.derivMap 1 pt) ^ 2| := le_abs_self _
          _ = |κ| * |u.derivMap 1 pt| ^ 2 := by rw [abs_mul, abs_pow]
          _ ≤ |κ| * M1 ^ 2 := by gcongr
      dsimp [au, R]
      linarith
    have hav_le : av ≤ R := by
      have h1 : κ * (v.derivMap 1 pt) ^ 2 ≤ |κ| * M1 ^ 2 := by
        calc κ * (v.derivMap 1 pt) ^ 2
            ≤ |κ * (v.derivMap 1 pt) ^ 2| := le_abs_self _
          _ = |κ| * |v.derivMap 1 pt| ^ 2 := by rw [abs_mul, abs_pow]
          _ ≤ |κ| * M1 ^ 2 := by gcongr
      dsimp [av, R]
      linarith
    have hode_u := hu.ode pt
    have hode_v := hv.ode pt
    have hu2_eq : u.derivMap 2 pt = -(lam * u pt * au ^ (3 / 2 : ℝ)) := by
      dsimp [au]
      linarith
    have hv2_eq : v.derivMap 2 pt = -(lam * v pt * av ^ (3 / 2 : ℝ)) := by
      dsimp [av]
      linarith
    have hdiff2 : u.derivMap 2 pt - v.derivMap 2 pt =
        lam * ((v pt - u pt) * au ^ (3 / 2 : ℝ) +
          v pt * (av ^ (3 / 2 : ℝ) - au ^ (3 / 2 : ℝ))) := by
      rw [hu2_eq, hv2_eq]
      ring
    have harpow_le : au ^ (3 / 2 : ℝ) ≤ R ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow hau_nn hau_le (by norm_num)
    have hlip_av : |av ^ (3 / 2 : ℝ) - au ^ (3 / 2 : ℝ)| ≤ 2 * Real.sqrt R * |av - au| :=
      rpow_three_halves_sub_abs_le hav_nn hav_le hau_nn hau_le
    have havu_le : |av - au| ≤ 2 * |κ| * M1 * ‖F t‖ := by
      have hfac : av - au = κ * (v.derivMap 1 pt + u.derivMap 1 pt) *
          (v.derivMap 1 pt - u.derivMap 1 pt) := by
        dsimp [av, au]
        ring
      have hsum_le : |v.derivMap 1 pt + u.derivMap 1 pt| ≤ 2 * M1 := by
        calc |v.derivMap 1 pt + u.derivMap 1 pt|
            ≤ |v.derivMap 1 pt| + |u.derivMap 1 pt| := abs_add_le _ _
          _ ≤ M1 + M1 := add_le_add hv1_le hu1_le
          _ = 2 * M1 := by ring
      calc |av - au|
          = |κ| * |v.derivMap 1 pt + u.derivMap 1 pt| * |v.derivMap 1 pt - u.derivMap 1 pt| := by
            rw [hfac, abs_mul, abs_mul]
        _ ≤ |κ| * (2 * M1) * |u.derivMap 1 pt - v.derivMap 1 pt| := by
            rw [abs_sub_comm (v.derivMap 1 pt)]
            gcongr
        _ ≤ |κ| * (2 * M1) * ‖F t‖ := by gcongr
        _ = 2 * |κ| * M1 * ‖F t‖ := by ring
    have h2_le : |u.derivMap 2 pt - v.derivMap 2 pt| ≤ K * ‖F t‖ := by
      rw [hdiff2, abs_mul]
      calc |lam| * |(v pt - u pt) * au ^ (3 / 2 : ℝ) +
              v pt * (av ^ (3 / 2 : ℝ) - au ^ (3 / 2 : ℝ))|
          ≤ |lam| * (|v pt - u pt| * |au ^ (3 / 2 : ℝ)| +
              |v pt| * |av ^ (3 / 2 : ℝ) - au ^ (3 / 2 : ℝ)|) := by
            gcongr
            exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
        _ ≤ |lam| * (‖F t‖ * R ^ (3 / 2 : ℝ) +
              M0 * (2 * Real.sqrt R * (2 * |κ| * M1 * ‖F t‖))) := by
            rw [abs_sub_comm (v pt), abs_of_nonneg (Real.rpow_nonneg hau_nn _)]
            gcongr
            exact hlip_av.trans (mul_le_mul_of_nonneg_left havu_le (by positivity))
        _ = (|lam| * (R ^ (3 / 2 : ℝ) + 4 * M0 * Real.sqrt R * |κ| * M1)) * ‖F t‖ := by ring
        _ ≤ K * ‖F t‖ := by
            gcongr
            exact le_max_right _ _
    have h1K : |u.derivMap 1 pt - v.derivMap 1 pt| ≤ K * ‖F t‖ :=
      h1_le.trans (le_mul_of_one_le_left (norm_nonneg _) hK_ge1)
    change max ‖(F' t).1‖ ‖(F' t).2‖ ≤ K * ‖F t‖
    simp only [F', hproj, Real.norm_eq_abs]
    exact max_le h1K h2_le
  have hFt0 : F t0.1 = 0 := by
    simp [F, u.extend_of_mem t0.2, v.extend_of_mem t0.2, Set.projIcc_of_mem hab.le t0.2, h0, h1]
  have hzero_right : ∀ t ∈ Set.Icc t0.1 b, F t = 0 := by
    refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := K) (f' := F')
      hF_cont.continuousOn (fun t ht ↦ ?_) hFt0 fun t ht ↦ ?_
    · have ht_icc : t ∈ Set.Icc a b := ⟨t0.2.1.trans ht.1, ht.2.le⟩
      have hmem : Set.Icc t b ∈ 𝓝[Set.Ici t] t := Icc_mem_nhdsGE ht.2
      exact (hF_deriv t ht_icc).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset hmem fun s hs ↦ ⟨t0.2.1.trans (ht.1.trans hs.1), hs.2⟩)
    · exact hF_bound t ⟨t0.2.1.trans ht.1, ht.2.le⟩
  have hzero_left : ∀ t ∈ Set.Icc a t0.1, F t = 0 := by
    let g : ℝ → ℝ × ℝ := fun s ↦ F (a + t0.1 - s)
    let g' : ℝ → ℝ × ℝ := fun s ↦ -(F' (a + t0.1 - s))
    have hg_cont : ContinuousOn g (Set.Icc a t0.1) :=
      (hF_cont.comp (continuous_const.sub continuous_id)).continuousOn
    have hg_deriv : ∀ s ∈ Set.Ico a t0.1, HasDerivWithinAt g (g' s) (Set.Ici s) s := by
      intro s hs
      have hmap : a + t0.1 - s ∈ Set.Icc a b := ⟨by linarith [hs.2], by linarith [hs.1, t0.2.2]⟩
      have hderiv := hF_deriv (a + t0.1 - s) hmap
      have hmem : Set.Icc s t0.1 ∈ 𝓝[Set.Ici s] s := Icc_mem_nhdsGE hs.2
      have hlin : HasDerivWithinAt (fun y ↦ a + t0.1 - y) (-1) (Set.Icc s t0.1) s :=
        (hasDerivAt_id s).const_sub (a + t0.1) |>.hasDerivWithinAt
      have hcomp := hderiv.scomp s hlin
        fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1, hs.1, t0.2.2]⟩
      refine (hcomp.congr_deriv ?_).mono_of_mem_nhdsWithin hmem
      simp [g']
    have hg_bound : ∀ s ∈ Set.Ico a t0.1, ‖g' s‖ ≤ K * ‖g s‖ := by
      intro s hs
      simpa [g, g', norm_neg] using hF_bound (a + t0.1 - s)
        ⟨by linarith [hs.2], by linarith [hs.1, t0.2.2]⟩
    have hg0 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hg_cont hg_deriv
      (by simp [g, hFt0]) hg_bound
    intro t ht
    have hs := hg0 (a + t0.1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa [g] using hs
  ext x
  have hFx0 : F x.1 = 0 := by
    rcases le_total x.1 t0.1 with hle | hge
    · exact hzero_left x.1 ⟨x.2.1, hle⟩
    · exact hzero_right x.1 ⟨hge, x.2.2⟩
  have hx1 := congr_arg Prod.fst hFx0
  dsimp [F] at hx1
  rw [u.extend_of_mem x.2, v.extend_of_mem x.2] at hx1
  exact sub_eq_zero.mp hx1

theorem eq_zero_of_isCurvatureODEOn_zero {a b κ lam : ℝ} {u : ContDiffIcc 2 a b ℝ}
    (hu : IsCurvatureODEOn κ lam u) (t0 : Set.Icc a b)
    (h0 : u t0 = 0) (h1 : u.derivMap 1 t0 = 0) : u = 0 :=
  curvature_ivp_unique hu (isCurvatureODEOn_zero hu.hab κ lam) t0
    (by simpa [ContDiffIcc.zero_apply] using h0) (by simpa [ContDiffIcc.derivMap_zero] using h1)

/-- Every zero of a nontrivial solution of `(1.4)` on `[0, 1]` is simple. -/
theorem simple_zeros_of_isCurvatureSol {κ lam : ℝ} {u : ContDiffIcc 2 0 1 ℝ}
    (hsol : IsCurvatureSol κ lam u) (hne : u ≠ 0) :
    ∀ x : Set.Icc (0 : ℝ) 1, u x = 0 → u.derivMap 1 x ≠ 0 := by
  intro x hzx hdx
  exact hne (eq_zero_of_isCurvatureODEOn_zero hsol.to_ode x hzx hdx)

/-! ### Eigenvalue Positivity and Lemma 2.1 -/

/-- Any nontrivial solution of `(1.4)` on `[a, b]` has strictly positive parameter `λ > 0`. -/
theorem lam_pos_of_isCurvatureSolOn {a b κ lam : ℝ} {u : ContDiffIcc 2 a b ℝ}
    (hsol : IsCurvatureSolOn κ lam u) (hne : u ≠ 0) : 0 < lam := by
  by_contra hle
  push Not at hle
  let hab := hsol.hab
  have hsp := spacelike_pos_of_isCurvatureSolOn hsol
  let Q : ℝ → ℝ := fun t ↦
    u.derivMap 1 (Set.projIcc a b hab.le t) /
      Real.sqrt (1 + κ * (u.derivMap 1 (Set.projIcc a b hab.le t)) ^ 2)
  let G : ℝ → ℝ := fun t ↦ u.extend t * Q t
  let g : ℝ → ℝ := fun t ↦
    (u.derivMap 1 (Set.projIcc a b hab.le t)) ^ 2 /
      Real.sqrt (1 + κ * (u.derivMap 1 (Set.projIcc a b hab.le t)) ^ 2) -
    lam * (u.extend t) ^ 2
  have hQ_cont : Continuous Q := by
    refine ((u.derivMap 1).continuous.comp continuous_projIcc).div ?_ fun t ↦ ?_
    · exact (continuous_const.add (continuous_const.mul
        (((u.derivMap 1).continuous.comp continuous_projIcc).pow 2))).sqrt
    · exact (Real.sqrt_pos.mpr (hsp _)).ne'
  have hG_cont : ContinuousOn G (Set.Icc a b) := (u.continuous_extend.mul hQ_cont).continuousOn
  have hg_cont : Continuous g := by
    refine (((((u.derivMap 1).continuous.comp continuous_projIcc).pow 2).div ?_ fun t ↦ ?_)).sub
      (continuous_const.mul (u.continuous_extend.pow 2))
    · exact (continuous_const.add (continuous_const.mul
        (((u.derivMap 1).continuous.comp continuous_projIcc).pow 2))).sqrt
    · exact (Real.sqrt_pos.mpr (hsp _)).ne'
  have hG_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt G (g t) t := by
    intro t ht
    let pt : Set.Icc a b := ⟨t, Set.Ioo_subset_Icc_self ht⟩
    have hproj : Set.projIcc a b hab.le t = pt :=
      Set.projIcc_of_mem hab.le (Set.Ioo_subset_Icc_self ht)
    have hd0 := hasDerivAt_extend_Ioo hab u ht
    have hd1 := hasDerivAt_derivMap1_Ioo hab u ht
    let rad : ℝ → ℝ := fun s ↦ 1 + κ * (u.derivMap 1 (Set.projIcc a b hab.le s)) ^ 2
    have hrad_pos : 0 < rad t := by dsimp [rad]; rw [hproj]; exact hsp pt
    have hrad : HasDerivAt rad (2 * κ * u.derivMap 1 pt * u.derivMap 2 pt) t := by
      have hsm := ((hd1.mul hd1).const_mul κ).const_add 1
      refine (hsm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
      · simp only [rad, Pi.mul_def, sq]
      · rw [hproj]; ring
    have hsq_rad : HasDerivAt (fun s ↦ Real.sqrt (rad s))
        ((2 * κ * u.derivMap 1 pt * u.derivMap 2 pt) / (2 * Real.sqrt (rad t))) t := by
      refine (HasDerivAt.sqrt hrad hrad_pos.ne').congr_deriv ?_
      rw [div_eq_mul_inv, mul_comm]
    have hdQ : HasDerivAt Q (-(lam * u pt)) t := by
      refine (hd1.div hsq_rad (Real.sqrt_pos.mpr hrad_pos).ne').congr_deriv ?_
      have hrad_eq : rad t = 1 + κ * (u.derivMap 1 pt) ^ 2 := by simp [rad, hproj]
      have hode := hsol.ode pt
      have hrne : Real.sqrt (rad t) ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
      have h32 : (1 + κ * (u.derivMap 1 pt) ^ 2) ^ (3 / 2 : ℝ) =
          rad t * Real.sqrt (rad t) := by
        have he32 : (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) := by norm_num
        rw [← hrad_eq, he32, Real.rpow_add hrad_pos, Real.rpow_one, Real.sqrt_eq_rpow]
      have hu2 : u.derivMap 2 pt = -(lam * u pt * (rad t * Real.sqrt (rad t))) := by
        rw [← h32]
        linarith
      rw [hproj, hu2, Real.sq_sqrt hrad_pos.le]
      field_simp [hrne, hrad_pos.ne']
      rw [Real.sq_sqrt hrad_pos.le, hrad_eq]
      ring
    refine (hd0.mul hdQ).congr_deriv ?_
    dsimp [g, Q]
    rw [u.extend_of_mem pt.2, hproj]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hG_cont hG_deriv
    (hg_cont.intervalIntegrable a b)
  have hGa : G a = 0 := by
    simp [G, u.extend_of_mem (Set.left_mem_Icc.mpr hab.le), hsol.bc_left]
  have hGb : G b = 0 := by
    simp [G, u.extend_of_mem (Set.right_mem_Icc.mpr hab.le), hsol.bc_right]
  rw [hGa, hGb, sub_zero] at hftc
  let p1 : ℝ → ℝ := fun t ↦
    (u.derivMap 1 (Set.projIcc a b hab.le t)) ^ 2 /
      Real.sqrt (1 + κ * (u.derivMap 1 (Set.projIcc a b hab.le t)) ^ 2)
  let p2 : ℝ → ℝ := fun t ↦ lam * (u.extend t) ^ 2
  have hp1_cont : Continuous p1 := by
    refine (((u.derivMap 1).continuous.comp continuous_projIcc).pow 2).div ?_ fun t ↦ ?_
    · exact (continuous_const.add (continuous_const.mul
        (((u.derivMap 1).continuous.comp continuous_projIcc).pow 2))).sqrt
    · exact (Real.sqrt_pos.mpr (hsp _)).ne'
  have hp2_cont : Continuous p2 := continuous_const.mul (u.continuous_extend.pow 2)
  have hsub := intervalIntegral.integral_sub (hp1_cont.intervalIntegrable (μ := volume) a b)
    (hp2_cont.intervalIntegrable (μ := volume) a b)
  have hint_eq : ∫ t in a..b, p1 t = ∫ t in a..b, p2 t := by
    have heq : (fun t ↦ p1 t - p2 t) = g := rfl
    rw [heq, hftc] at hsub
    linarith
  have hp2_le : ∫ t in a..b, p2 t ≤ 0 := by
    have hnn : 0 ≤ ∫ t in a..b, -p2 t :=
      intervalIntegral.integral_nonneg hab.le fun t _ ↦
        neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg _))
    rw [intervalIntegral.integral_neg] at hnn
    linarith
  have hp1_le : ∫ t in a..b, p1 t ≤ 0 := hint_eq ▸ hp2_le
  have hp1_zero : ∀ (t : ℝ) (ht : t ∈ Set.Icc a b), u.derivMap 1 ⟨t, ht⟩ = 0 := by
    have hp1_pt_zero : ∀ t ∈ Set.Icc a b, p1 t = 0 := by
      intro t ht
      by_contra hne_p
      have hp1_nn : ∀ s ∈ Set.Ioc a b, 0 ≤ p1 s := fun s _ ↦
        div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
      have hp1_pos : 0 < p1 t := lt_of_le_of_ne
        (div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)) (Ne.symm hne_p)
      have hpos := intervalIntegral.integral_pos hab hp1_cont.continuousOn hp1_nn ⟨t, ht, hp1_pos⟩
      linarith
    intro t ht
    have hpt := hp1_pt_zero t ht
    dsimp [p1] at hpt
    rw [Set.projIcc_of_mem hab.le ht, div_eq_zero_iff] at hpt
    rcases hpt with hsq0 | hsqrt0
    · exact sq_eq_zero_iff.mp hsq0
    · exact absurd hsqrt0 (Real.sqrt_pos.mpr (hsp ⟨t, ht⟩)).ne'
  apply hne
  ext x
  rw [ContDiffIcc.zero_apply]
  rcases eq_or_lt_of_le x.2.1 with hax | hax
  · have hx_eq : x = ⟨a, Set.left_mem_Icc.mpr hab.le⟩ := Subtype.ext hax.symm
    rw [hx_eq, hsol.bc_left]
  · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope u.extend
      (fun t ↦ u.derivMap 1 (Set.projIcc a b hab.le t)) hax
      (u.continuous_extend.continuousOn.mono (Set.Icc_subset_Icc le_rfl x.2.2))
      fun t ht ↦ by
        have ht_ioo : t ∈ Set.Ioo a b := ⟨ht.1, ht.2.trans_le x.2.2⟩
        refine (hasDerivAt_extend_Ioo hab u ht_ioo).congr_deriv ?_
        rw [Set.projIcc_of_mem hab.le (Set.Ioo_subset_Icc_self ht_ioo)]
    have hc_icc : c ∈ Set.Icc a b := ⟨hc.1.le, hc.2.le.trans x.2.2⟩
    have hc0 : u.derivMap 1 (Set.projIcc a b hab.le c) = 0 := by
      rw [Set.projIcc_of_mem hab.le hc_icc]
      exact hp1_zero c hc_icc
    rw [hc0, eq_comm, div_eq_zero_iff] at hce
    rcases hce with hdiff | hsub0
    · rw [u.extend_of_mem x.2, u.extend_of_mem (Set.left_mem_Icc.mpr hab.le), hsol.bc_left,
        sub_zero] at hdiff
      exact hdiff
    · linarith

theorem lam_pos_of_isCurvatureSol {κ lam : ℝ} {u : ContDiffIcc 2 0 1 ℝ}
    (hsol : IsCurvatureSol κ lam u) (hne : u ≠ 0) : 0 < lam :=
  lam_pos_of_isCurvatureSolOn (isCurvatureSol_iff.mp hsol) hne

theorem lam_pos_of_isNodalCurvatureSol {κ lam : ℝ} {ν : Sign} {n : ℕ}
    {u : ContDiffIcc 2 0 1 ℝ} (h : IsNodalCurvatureSol κ ν n lam u) : 0 < lam := by
  have hne : u ≠ 0 := by
    intro hu0
    have hmem := mem_nodalClass_iff_deriv_pos.mp h.toC1Zero_mem
    have h0 := hmem.2.2.2
    rw [toC1Zero_derivMap_one, Set.Icc.mk_zero, hu0, ContDiffIcc.derivMap_zero,
      ContinuousMap.zero_apply, mul_zero] at h0
    exact lt_irrefl 0 h0
  exact lam_pos_of_isCurvatureSol h.to_sol hne

/-- **Lemma 2.1** (`main.tex:307-328`): any nontrivial solution `u` of `(1.4)` on `[0, 1]` lies
in `nodalClass ν n` for some `ν : Sign` and `n ≥ 1`. -/
theorem lemma_2_1 {κ lam : ℝ} {u : ContDiffIcc 2 0 1 ℝ}
    (hsol : IsCurvatureSol κ lam u) (hne : u ≠ 0) :
    ∃ (ν : Sign) (n : ℕ), 0 < n ∧ IsNodalCurvatureSol κ ν n lam u := by
  have hsimp := simple_zeros_of_isCurvatureSol hsol hne
  let v : C1Zero := toC1Zero u hsol.bc_left hsol.bc_right
  have hv_simp : ∀ x : Set.Icc (0 : ℝ) 1, v.1 x = 0 → v.1.derivMap 1 x ≠ 0 := by
    intro x hzx
    rw [toC1Zero_apply] at hzx
    rw [toC1Zero_derivMap_one]
    exact hsimp x hzx
  let Zint : Set ℝ := {x : ℝ | ∃ hx : x ∈ Set.Ioo (0 : ℝ) 1,
    v.1 ⟨x, Set.Ioo_subset_Icc_self hx⟩ = 0}
  let n : ℕ := Zint.ncard + 1
  have hn_pos : 0 < n := Nat.succ_pos _
  have h0_ne : v.1.derivMap 1 ⟨0, by norm_num⟩ ≠ 0 := by
    rw [Set.Icc.mk_zero]
    exact hv_simp 0 v.zero_left
  let ν : Sign := if 0 < v.1.derivMap 1 ⟨0, by norm_num⟩ then .pos else .neg
  have hν_pos : 0 < ν.toReal * v.1.derivMap 1 ⟨0, by norm_num⟩ := by
    dsimp [ν]
    split_ifs with hgt
    · simpa using hgt
    · have hlt : v.1.derivMap 1 ⟨0, by norm_num⟩ < 0 := lt_of_le_of_ne (not_lt.mp hgt) h0_ne
      simp only [Sign.toReal_neg, neg_one_mul, neg_pos]
      exact hlt
  refine ⟨ν, n, hn_pos, IsNodalCurvatureSol.of_sol_mem hsol ?_⟩
  refine mem_nodalClass_iff_deriv_pos.mpr ⟨hn_pos, hv_simp, ?_, ?_⟩
  · simp only [Zint, n, Nat.add_sub_cancel, v, toC1Zero_apply]
  · simpa [Set.Icc.mk_zero] using hν_pos

end Papers.arxiv_1411_6182
