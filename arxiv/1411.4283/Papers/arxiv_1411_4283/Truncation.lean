module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Devendran, D. T. Graves, H. Johansen, "A
   higher-order finite-volume discretization method for Poisson's equation in cut cell
   geometries", arXiv:1411.4283v1, https://arxiv.org/abs/1411.4283. Public domain dedication under
   CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1411_4283.CurvedCutCell
public import Papers.arxiv_1411_4283.FluxStencil

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Truncation Error Analysis, Convergence-Rate Norms, and Concrete Witnesses (`arXiv:1411.4283v1`)

This module formalizes Subsection 2.3 (order-of-accuracy truncation bounds with approximate
moments and $L_1$ vs. $L_\infty$ norm scaling), Subsection 3.3 (discrete flux and
$\kappa_v$-weighted truncation error norms and manufactured trigonometric solutions), and concrete
non-degenerate 1D, 2D, and curved embedded-boundary witnesses for Devendran, Graves, and Johansen
(`arXiv:1411.4283v1`).

## Main declarations

* **Approximate moments and truncation error bounds (`method.tex` Subsection 2.3)**:
  `Papers.«arxiv-1411.4283».approxNormalFlux`, `approxNormalFlux_exact`,
  `approxKappaLaplacian`, `abs_normalFlux_sub_approxNormalFlux_le`,
  `abs_kappaAvgLaplacian_sub_approxKappaLaplacian_le`,
  `abs_kappaAvgLaplacian_sub_approxKappaLaplacian_order`,
  `l1_truncation_scaling_2D`.
* **Convergence-rate error norms and manufactured solutions (`tests.tex` Subsections 3.3 & 3.6)**:
  `Papers.«arxiv-1411.4283».faceFluxError`, `faceFluxError_eq_zero_of_polyInterp`,
  `kappaTruncationError`, `l1FluxError`, `l1TruncationError`,
  `manufacturedSol2D`, `laplacian_manufacturedSol2D`,
  `manufacturedSol3D`, `laplacian_manufacturedSol3D`.
* **Concrete non-degenerate intended-domain witnesses**:
  `Papers.«arxiv-1411.4283».twoCellCenteredFlux_1D_stencil_eq`,
  `regularTwoCell1D_momentMatrix_mulVec_injective`,
  `regularThreeCell2D_momentMatrix_mulVec_injective`,
  `parabolicCutCell2D`, `parabolicCutCell2D_vol_eq`.

## Source correspondence

* `method.tex`, Subsection 2.3 (`Order of Accuracy`, lines 284–329):
  `approxNormalFlux`, `approxNormalFlux_exact`, `approxKappaLaplacian`,
  `abs_normalFlux_sub_approxNormalFlux_le`, `abs_kappaAvgLaplacian_sub_approxKappaLaplacian_le`,
  `abs_kappaAvgLaplacian_sub_approxKappaLaplacian_order`, `l1_truncation_scaling_2D`.
* `tests.tex`, Subsection 3.3 (`Computing Convergence Rates`,
  lines 23–53) and Subsection 3.6 (`Sphere`, lines 530–535):
  `faceFluxError`, `faceFluxError_eq_zero_of_polyInterp`, `kappaTruncationError`, `l1FluxError`,
  `l1TruncationError`, `manufacturedSol2D`, `laplacian_manufacturedSol2D`, `manufacturedSol3D`,
  `laplacian_manufacturedSol3D`.
* Concrete intended-domain witnesses: `twoCellCenteredFlux_1D_stencil_eq`,
  `regularTwoCell1D_momentMatrix_mulVec_injective`,
  `regularThreeCell2D_momentMatrix_mulVec_injective`, `parabolicCutCell2D`,
  `parabolicCutCell2D_vol_eq`.

## Formalization notes

See `Papers/arxiv-1411.4283/README.md` (`## Formalization Notes`) for details on the minor
typographical repairs in `method.tex` line 313 ($+ O(h^{R-D}) + O(h^{P-2})$ after dividing by
$h^D$) and `tests.tex` line 51 ($x$ and $y$ arguments in `manufacturedSol2D`) of
`arXiv:1411.4283v1`.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Matrix Interval

namespace Papers.arxiv_1411_4283

/-! ### 1. Approximate Moments and Truncation Error Analysis (`method.tex` Subsection 2.3) -/

section TruncationError

/-- Approximate face normal flux $\sum_{d=1}^D \sum_{|\boldsymbol{p}| < P} p_d c_{\boldsymbol{p}}
M_{d,f}^{\boldsymbol{p} - \boldsymbol{e}^d}(\boldsymbol{x}_0)$ computed using approximate
normal-weighted face moments $M_{d,f}^{\boldsymbol{q}}$ (`method.tex` line 307). -/
def approxNormalFlux {D P : ℕ} (c : MultiIndexLt D P → ℝ)
    (approxMom : Fin D → (Fin D → ℕ) → ℝ) : ℝ :=
  ∑ d : Fin D, ∑ p : MultiIndexLt D P,
    if p.1 d = 0 then 0
    else (p.1 d : ℝ) * c p * approxMom d (Function.update p.1 d (p.1 d - 1))

/-- Definitional formula for `approxNormalFlux`. -/
theorem approxNormalFlux_def {D P : ℕ} (c : MultiIndexLt D P → ℝ)
    (approxMom : Fin D → (Fin D → ℕ) → ℝ) :
    approxNormalFlux c approxMom =
      ∑ d : Fin D, ∑ p : MultiIndexLt D P,
        if p.1 d = 0 then 0
        else (p.1 d : ℝ) * c p * approxMom d (Function.update p.1 d (p.1 d - 1)) := rfl

/-- When $M_{d,f}^{\boldsymbol{q}}$ equals the exact normal face moment
$m_{d,f}^{\boldsymbol{q}}(\boldsymbol{x}_0)$, `approxNormalFlux` reproduces the exact normal
flux $\int_{\mathcal{A}_f} \nabla \psi \cdot \boldsymbol{n}\,\mathrm{d}\mathcal{A}$. -/
theorem approxNormalFlux_exact {D P : ℕ} (f : BoundaryFace D) (x₀ : Fin D → ℝ)
    (c : MultiIndexLt D P → ℝ) :
    approxNormalFlux c (fun d q ↦ normalFaceMoment f d q x₀) =
      f.normalFlux (gradVec (polyInterp x₀ c)) := by
  rw [approxNormalFlux_def, normalFlux_gradVec_polyInterp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [fluxMomentVec_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  by_cases hpd : p.1 d = 0
  · simp [hpd]
  · simp only [hpd, ↓reduceIte]; ring

/-- Approximate $\kappa_v$-weighted discrete Laplacian
$h^{-D} \sum_j \widetilde{\mathcal{F}}_{f_j}(c^{(j)}, M^{(j)})$ (`method.tex` line 313). -/
noncomputable def approxKappaLaplacian {D P m : ℕ} (h : ℝ)
    (cFace : Fin m → MultiIndexLt D P → ℝ)
    (approxMomFace : Fin m → Fin D → (Fin D → ℕ) → ℝ) : ℝ :=
  (h ^ D)⁻¹ * ∑ j : Fin m, approxNormalFlux (cFace j) (approxMomFace j)

/-- Definitional formula for `approxKappaLaplacian`. -/
theorem approxKappaLaplacian_def {D P m : ℕ} (h : ℝ)
    (cFace : Fin m → MultiIndexLt D P → ℝ)
    (approxMomFace : Fin m → Fin D → (Fin D → ℕ) → ℝ) :
    approxKappaLaplacian h cFace approxMomFace =
      (h ^ D)⁻¹ * ∑ j : Fin m, approxNormalFlux (cFace j) (approxMomFace j) := rfl

private lemma abs_dot_outNormal_le_norm {D : ℕ} (f : BoundaryFace D) {x : Fin D → ℝ}
    (hx : x ∈ f.region) (v : Fin D → ℝ) :
    |∑ d : Fin D, v d * f.outNormal x d| ≤ ‖WithLp.toLp 2 v‖ := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin D)) v (f.outNormal x)
  have hcs_neg :=
    Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin D)) (-v) (f.outNormal x)
  have hunit : Real.sqrt (∑ d : Fin D, f.outNormal x d ^ 2) = 1 := by
    rw [f.outNormal_unit x hx, Real.sqrt_one]
  have hnorm : Real.sqrt (∑ d : Fin D, v d ^ 2) = ‖WithLp.toLp 2 v‖ := by
    rw [EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun d _ ↦ ?_)
    simp [Real.norm_eq_abs, sq_abs]
  rw [hunit, mul_one, hnorm] at hcs
  have hnorm_neg : Real.sqrt (∑ d : Fin D, (-v) d ^ 2) = ‖WithLp.toLp 2 v‖ := by
    simp only [Pi.neg_apply, neg_sq]; exact hnorm
  rw [hunit, mul_one, hnorm_neg] at hcs_neg
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at hcs_neg
  exact abs_le.mpr ⟨by linarith, hcs⟩

private lemma integrable_normalFlux_diff_of_contDiff {D : ℕ} (f : BoundaryFace D)
    {φ ψ : (Fin D → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ) :
    Integrable (fun x ↦ ∑ d : Fin D, (gradVec φ d x - gradVec ψ d x) * f.outNormal x d)
      (f.surfMeasure.restrict f.region) := by
  have hfin : IsFiniteMeasure (f.surfMeasure.restrict f.region) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact f.surfMeasure_lt_top⟩
  have hcont_norm : Continuous (fun x ↦ ‖WithLp.toLp 2 (fun d ↦ gradVec φ d x - gradVec ψ d x)‖) :=
    continuous_norm.comp
      ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun d ↦
          (continuous_coordPartial d hφ (by norm_num)).sub
            (continuous_coordPartial d hψ (by norm_num))))
  obtain ⟨C, hC⟩ := f.isBounded_region.isCompact_closure.exists_bound_of_continuousOn
    hcont_norm.continuousOn
  have hmeas : Measurable
      (fun x ↦ ∑ d : Fin D, (gradVec φ d x - gradVec ψ d x) * f.outNormal x d) :=
    Finset.measurable_sum Finset.univ fun d _ ↦
      ((continuous_coordPartial d hφ (by norm_num)).sub
        (continuous_coordPartial d hψ (by norm_num))).measurable.mul
        ((measurable_pi_iff.mp f.measurable_outNormal) d)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (max C 0) ?_
  filter_upwards [ae_restrict_mem f.measurableSet_region] with x hx
  rw [Real.norm_eq_abs]
  exact (abs_dot_outNormal_le_norm f hx _).trans
    ((le_abs_self _).trans ((hC x (subset_closure hx)).trans (le_max_left C 0)))

/-- **Face-flux truncation error bound (`method.tex` lines 302–308)**: if
$\|\nabla\phi(x) - \nabla\psi(x)\|_2 \le C_{\mathrm{int}} \|x - x_0\|_2^{P-1}$ and
$\|x - x_0\|_2 \le C_{\mathrm{geom}} h$ on $\mathcal{A}_f$ ($D \ge 1$, $P \ge 1$, $h > 0$), and the
approximate normal face moments satisfy $|M_{d,f}^{\boldsymbol{q}} - m_{d,f}^{\boldsymbol{q}}(x_0)|
\le C_{\mathrm{mom}} h^R$, then the face normal-flux error is bounded by
$C_1 h^{P+D-2} + C_2 h^R$. -/
theorem abs_normalFlux_sub_approxNormalFlux_le {D P R : ℕ} (hD : 1 ≤ D) (hP : 1 ≤ P)
    {h C_geom C_int C_mom : ℝ} (hh : 0 < h) (hCg : 0 ≤ C_geom) (hCi : 0 ≤ C_int)
    (f : BoundaryFace D) (x₀ : Fin D → ℝ) {φ : (Fin D → ℝ) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (c : MultiIndexLt D P → ℝ)
    (approxMom : Fin D → (Fin D → ℕ) → ℝ)
    (hgeom : ∀ x ∈ f.region, ‖WithLp.toLp 2 (x - x₀)‖ ≤ C_geom * h)
    (hgrad : ∀ x ∈ f.region,
      ‖WithLp.toLp 2 (fun d ↦ gradVec φ d x - gradVec (polyInterp x₀ c) d x)‖ ≤
        C_int * ‖WithLp.toLp 2 (x - x₀)‖ ^ (P - 1))
    (hmom : ∀ (d : Fin D) (p : MultiIndexLt D P), p.1 d ≠ 0 →
      |approxMom d (Function.update p.1 d (p.1 d - 1)) -
          normalFaceMoment f d (Function.update p.1 d (p.1 d - 1)) x₀| ≤ C_mom * h ^ R) :
    |f.normalFlux (gradVec φ) - approxNormalFlux c approxMom| ≤
      (C_int * C_geom ^ (P - 1) * f.areaFraction h) * h ^ (P + D - 2) +
        (C_mom * ∑ d : Fin D, ∑ p : MultiIndexLt D P, (p.1 d : ℝ) * |c p|) * h ^ R := by
  have hsplit : f.normalFlux (gradVec φ) - approxNormalFlux c approxMom =
      (f.normalFlux (gradVec φ) - f.normalFlux (gradVec (polyInterp x₀ c))) +
        (f.normalFlux (gradVec (polyInterp x₀ c)) - approxNormalFlux c approxMom) := by ring
  have hdiff_flux : f.normalFlux (gradVec φ) - f.normalFlux (gradVec (polyInterp x₀ c)) =
      ∫ x in f.region,
        (∑ d : Fin D, (gradVec φ d x - gradVec (polyInterp x₀ c) d x) * f.outNormal x d)
        ∂f.surfMeasure := by
    rw [BoundaryFace.normalFlux_def, BoundaryFace.normalFlux_def,
      ← MeasureTheory.integral_sub
        (integrable_mul_outNormal_of_continuous_sum f hφ)
        (integrable_mul_outNormal_of_continuous_sum f
          ((contDiff_polyInterp x₀ c).of_le (by simp)))]
    refine MeasureTheory.setIntegral_congr_fun f.measurableSet_region fun x _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ by ring
  have hbound_int :
      |f.normalFlux (gradVec φ) - f.normalFlux (gradVec (polyInterp x₀ c))| ≤
        (C_int * C_geom ^ (P - 1) * f.areaFraction h) * h ^ (P + D - 2) := by
    rw [hdiff_flux, ← Real.norm_eq_abs]
    have hconst_nn : 0 ≤ C_int * (C_geom * h) ^ (P - 1) := by positivity
    have hpt : ∀ x ∈ f.region,
        ‖∑ d : Fin D, (gradVec φ d x - gradVec (polyInterp x₀ c) d x) * f.outNormal x d‖ ≤
          C_int * (C_geom * h) ^ (P - 1) := by
      intro x hx
      rw [Real.norm_eq_abs]
      calc |∑ d : Fin D, (gradVec φ d x - gradVec (polyInterp x₀ c) d x) * f.outNormal x d|
          ≤ ‖WithLp.toLp 2 (fun d ↦ gradVec φ d x - gradVec (polyInterp x₀ c) d x)‖ :=
            abs_dot_outNormal_le_norm f hx _
        _ ≤ C_int * ‖WithLp.toLp 2 (x - x₀)‖ ^ (P - 1) := hgrad x hx
        _ ≤ C_int * (C_geom * h) ^ (P - 1) := by
            gcongr; exact hgeom x hx
    have hnorm_le := MeasureTheory.norm_setIntegral_le_of_norm_le_const f.surfMeasure_lt_top hpt
    rw [← BoundaryFace.area_def, f.area_eq_areaFraction_mul_pow hh.ne'] at hnorm_le
    have hexp : P - 1 + (D - 1) = P + D - 2 := by omega
    calc ‖∫ x in f.region,
            (∑ d : Fin D, (gradVec φ d x - gradVec (polyInterp x₀ c) d x) * f.outNormal x d)
            ∂f.surfMeasure‖
        ≤ (C_int * (C_geom * h) ^ (P - 1)) * (f.areaFraction h * h ^ (D - 1)) := hnorm_le
      _ = (C_int * C_geom ^ (P - 1) * f.areaFraction h) * (h ^ (P - 1) * h ^ (D - 1)) := by
            rw [mul_pow]; ring
      _ = (C_int * C_geom ^ (P - 1) * f.areaFraction h) * h ^ (P + D - 2) := by
            rw [← pow_add, hexp]
  have hbound_mom :
      |f.normalFlux (gradVec (polyInterp x₀ c)) - approxNormalFlux c approxMom| ≤
        (C_mom * ∑ d : Fin D, ∑ p : MultiIndexLt D P, (p.1 d : ℝ) * |c p|) * h ^ R := by
    rw [← approxNormalFlux_exact f x₀ c, approxNormalFlux_def, approxNormalFlux_def,
      ← Finset.sum_sub_distrib]
    calc |∑ d : Fin D, ((∑ p : MultiIndexLt D P,
            if p.1 d = 0 then 0
            else (p.1 d : ℝ) * c p * normalFaceMoment f d (Function.update p.1 d (p.1 d - 1)) x₀) -
          (∑ p : MultiIndexLt D P,
            if p.1 d = 0 then 0
            else (p.1 d : ℝ) * c p * approxMom d (Function.update p.1 d (p.1 d - 1))))|
        ≤ ∑ d : Fin D, |(∑ p : MultiIndexLt D P,
            if p.1 d = 0 then 0
            else (p.1 d : ℝ) * c p * normalFaceMoment f d (Function.update p.1 d (p.1 d - 1)) x₀) -
          (∑ p : MultiIndexLt D P,
            if p.1 d = 0 then 0
            else (p.1 d : ℝ) * c p * approxMom d (Function.update p.1 d (p.1 d - 1)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d : Fin D, ∑ p : MultiIndexLt D P,
            |(if p.1 d = 0 then (0 : ℝ)
              else (p.1 d : ℝ) * c p *
                normalFaceMoment f d (Function.update p.1 d (p.1 d - 1)) x₀) -
             (if p.1 d = 0 then (0 : ℝ)
              else (p.1 d : ℝ) * c p * approxMom d (Function.update p.1 d (p.1 d - 1)))| := by
          refine Finset.sum_le_sum fun d _ ↦ ?_
          rw [← Finset.sum_sub_distrib]
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d : Fin D, ∑ p : MultiIndexLt D P, (p.1 d : ℝ) * |c p| * (C_mom * h ^ R) := by
          refine Finset.sum_le_sum fun d _ ↦ Finset.sum_le_sum fun p _ ↦ ?_
          by_cases hpd : p.1 d = 0
          · simp [hpd]
          · simp only [hpd, ↓reduceIte, ← mul_sub, abs_mul, Nat.abs_cast]
            rw [abs_sub_comm]
            have hcoeff_nn : 0 ≤ (p.1 d : ℝ) * |c p| := by positivity
            exact mul_le_mul_of_nonneg_left (hmom d p hpd) hcoeff_nn
      _ = (C_mom * ∑ d : Fin D, ∑ p : MultiIndexLt D P, (p.1 d : ℝ) * |c p|) * h ^ R := by
          simp_rw [← mul_assoc]
          simp_rw [← Finset.sum_mul]
          ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add hbound_int hbound_mom)
where
  integrable_mul_outNormal_of_continuous_sum {D : ℕ} (f : BoundaryFace D)
      {ψ : (Fin D → ℝ) → ℝ} (hψ : ContDiff ℝ 2 ψ) :
      Integrable (fun x ↦ ∑ d : Fin D, gradVec ψ d x * f.outNormal x d)
        (f.surfMeasure.restrict f.region) := by
    have hfin : IsFiniteMeasure (f.surfMeasure.restrict f.region) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact f.surfMeasure_lt_top⟩
    have hcont : Continuous (fun x ↦ ‖WithLp.toLp 2 (fun d ↦ gradVec ψ d x)‖) :=
      continuous_norm.comp
        ((PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun d ↦ continuous_coordPartial d hψ (by norm_num)))
    obtain ⟨C, hC⟩ := f.isBounded_region.isCompact_closure.exists_bound_of_continuousOn
      hcont.continuousOn
    have hmeas : Measurable (fun x ↦ ∑ d : Fin D, gradVec ψ d x * f.outNormal x d) :=
      Finset.measurable_sum Finset.univ fun d _ ↦
        (continuous_coordPartial d hψ (by norm_num)).measurable.mul
          ((measurable_pi_iff.mp f.measurable_outNormal) d)
    refine Integrable.of_bound hmeas.aestronglyMeasurable (max C 0) ?_
    filter_upwards [ae_restrict_mem f.measurableSet_region] with x hx
    rw [Real.norm_eq_abs]
    exact (abs_dot_outNormal_le_norm f hx _).trans
      ((le_abs_self _).trans ((hC x (subset_closure hx)).trans (le_max_left C 0)))

/-- **$\kappa_v$-weighted Laplacian truncation error bound (`method.tex` lines 310–314)**:
summing the face normal-flux truncation bounds over all faces of a control volume $\mathcal{V}_v$
($|\mathcal{V}_v| \ne 0$, $h > 0$, $P \ge 2$, $R \ge D$) and scaling by
$\kappa_v / |\mathcal{V}_v| = h^{-D}$ yields truncation error
$O(h^{P-2}) + O(h^{R-D})$. -/
theorem abs_kappaAvgLaplacian_sub_approxKappaLaplacian_le {D P R : ℕ} (hP : 2 ≤ P) (hRD : D ≤ R)
    {h : ℝ} (hh : 0 < h) (Ωv : CutCellVolume D) (hΩ : Ωv.vol ≠ 0)
    {φ : (Fin D → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (cFace : Fin Ωv.faceCount → MultiIndexLt D P → ℝ)
    (approxMomFace : Fin Ωv.faceCount → Fin D → (Fin D → ℕ) → ℝ)
    (C₁ C₂ : Fin Ωv.faceCount → ℝ)
    (hface : ∀ j : Fin Ωv.faceCount,
      |(Ωv.faces j).normalFlux (gradVec φ) - approxNormalFlux (cFace j) (approxMomFace j)| ≤
        C₁ j * h ^ (P + D - 2) + C₂ j * h ^ R) :
    |Ωv.volFraction h * Ωv.avg (laplacian φ) -
        approxKappaLaplacian h cFace approxMomFace| ≤
      (∑ j : Fin Ωv.faceCount, C₁ j) * h ^ (P - 2) +
        (∑ j : Fin Ωv.faceCount, C₂ j) * h ^ (R - D) := by
  have hhD : 0 < h ^ D := pow_pos hh D
  rw [Ωv.avg_laplacian_eq_inv_vol_sum_face_flux hφ, ← mul_assoc, ← div_eq_mul_inv,
    Ωv.volFraction_div_vol_eq_inv_pow hΩ h, approxKappaLaplacian_def, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.mpr hhD), ← Finset.sum_sub_distrib]
  have hsum_le : |∑ j : Fin Ωv.faceCount,
      ((Ωv.faces j).normalFlux (gradVec φ) - approxNormalFlux (cFace j) (approxMomFace j))| ≤
      (∑ j : Fin Ωv.faceCount, C₁ j) * h ^ (P + D - 2) +
        (∑ j : Fin Ωv.faceCount, C₂ j) * h ^ R := by
    calc |∑ j : Fin Ωv.faceCount,
            ((Ωv.faces j).normalFlux (gradVec φ) - approxNormalFlux (cFace j) (approxMomFace j))|
        ≤ ∑ j : Fin Ωv.faceCount,
            |(Ωv.faces j).normalFlux (gradVec φ) - approxNormalFlux (cFace j) (approxMomFace j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin Ωv.faceCount, (C₁ j * h ^ (P + D - 2) + C₂ j * h ^ R) :=
          Finset.sum_le_sum fun j _ ↦ hface j
      _ = (∑ j : Fin Ωv.faceCount, C₁ j) * h ^ (P + D - 2) +
            (∑ j : Fin Ωv.faceCount, C₂ j) * h ^ R := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  have hexp₁ : P + D - 2 = (P - 2) + D := by omega
  have hexp₂ : R = (R - D) + D := by omega
  calc (h ^ D)⁻¹ * |∑ j : Fin Ωv.faceCount,
          ((Ωv.faces j).normalFlux (gradVec φ) - approxNormalFlux (cFace j) (approxMomFace j))|
      ≤ (h ^ D)⁻¹ * ((∑ j : Fin Ωv.faceCount, C₁ j) * h ^ (P + D - 2) +
          (∑ j : Fin Ωv.faceCount, C₂ j) * h ^ R) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hhD.le)
    _ = (∑ j : Fin Ωv.faceCount, C₁ j) * h ^ (P - 2) +
          (∑ j : Fin Ωv.faceCount, C₂ j) * h ^ (R - D) := by
        conv_lhs => rw [hexp₁, hexp₂, pow_add, pow_add]
        field_simp [hhD.ne']

/-- **Order $O(h^{P-2})$ truncation theorem (`method.tex` line 300)**: when the moment accuracy
order is $R = P + D - 2$ ($P \ge 2$), the $\kappa_v$-weighted Laplacian truncation error is
$O(h^{P-2})$. -/
theorem abs_kappaAvgLaplacian_sub_approxKappaLaplacian_order {D P : ℕ} (hP : 2 ≤ P)
    {h : ℝ} (hh : 0 < h) (Ωv : CutCellVolume D) (hΩ : Ωv.vol ≠ 0)
    {φ : (Fin D → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (cFace : Fin Ωv.faceCount → MultiIndexLt D P → ℝ)
    (approxMomFace : Fin Ωv.faceCount → Fin D → (Fin D → ℕ) → ℝ)
    (C₁ C₂ : Fin Ωv.faceCount → ℝ)
    (hface : ∀ j : Fin Ωv.faceCount,
      |(Ωv.faces j).normalFlux (gradVec φ) - approxNormalFlux (cFace j) (approxMomFace j)| ≤
        C₁ j * h ^ (P + D - 2) + C₂ j * h ^ (P + D - 2)) :
    |Ωv.volFraction h * Ωv.avg (laplacian φ) -
        approxKappaLaplacian h cFace approxMomFace| ≤
      (∑ j : Fin Ωv.faceCount, (C₁ j + C₂ j)) * h ^ (P - 2) := by
  have hRD : D ≤ P + D - 2 := by omega
  have hbound := abs_kappaAvgLaplacian_sub_approxKappaLaplacian_le hP hRD hh Ωv hΩ hφ
    cFace approxMomFace C₁ C₂ hface
  have hexp : P + D - 2 - D = P - 2 := by omega
  rw [hexp, ← add_mul, ← Finset.sum_add_distrib] at hbound
  exact hbound

/-- **Two-dimensional $L_1$ vs. $L_\infty$ truncation-norm scaling (`method.tex` lines 318–325)**:
on a grid with $N = 1/h$ ($N h = 1$), $N$ near-boundary cells with $O(h^{P-2})$ truncation error
and $N^2$ interior cells with $O(h^{P-1})$ truncation error combine in the $L_1$ volume-weighted
norm to $N^2 (C_i h^{P-1}) h^2 + N (C_b h^{P-2}) h^2 = (C_i + C_b) h^{P-1}$. -/
theorem l1_truncation_scaling_2D {P : ℕ} (hP : 2 ≤ P) {N h C_int C_bdy : ℝ} (hNh : N * h = 1) :
    N ^ 2 * (C_int * h ^ (P - 1)) * h ^ 2 + N * (C_bdy * h ^ (P - 2)) * h ^ 2 =
      (C_int + C_bdy) * h ^ (P - 1) := by
  have hexp : P - 1 = (P - 2) + 1 := by omega
  calc N ^ 2 * (C_int * h ^ (P - 1)) * h ^ 2 + N * (C_bdy * h ^ (P - 2)) * h ^ 2
      = C_int * (N * h) ^ 2 * h ^ (P - 1) + C_bdy * (N * h) * (h ^ (P - 2) * h) := by ring
    _ = C_int * 1 ^ 2 * h ^ (P - 1) + C_bdy * 1 * h ^ ((P - 2) + 1) := by rw [hNh, ← pow_succ]
    _ = (C_int + C_bdy) * h ^ (P - 1) := by rw [← hexp]; ring

end TruncationError

/-! ### 2. Convergence-Rate Error Norms and Manufactured Solutions (`tests.tex` §§3.3, 3.6) -/

section ConvergenceRates

/-- Face normal-flux error
$e^{\mathrm{flux}}_f = |\mathcal{A}_f|^{-1} (s_f \cdot \Phi) -
|\mathcal{A}_f|^{-1} \int_{\mathcal{A}_f} \nabla \phi \cdot \boldsymbol{n}\,\mathrm{d}\mathcal{A}$
(`tests.tex` line 27). -/
noncomputable def faceFluxError {D : ℕ} {ι : Type*} [Fintype ι] (f : BoundaryFace D)
    (s : ι → ℝ) (Φ : ι → ℝ) (φ : (Fin D → ℝ) → ℝ) : ℝ :=
  f.area⁻¹ * (s ⬝ᵥ Φ) - f.area⁻¹ * f.normalFlux (gradVec φ)

/-- Definitional formula for `faceFluxError`. -/
theorem faceFluxError_def {D : ℕ} {ι : Type*} [Fintype ι] (f : BoundaryFace D)
    (s : ι → ℝ) (Φ : ι → ℝ) (φ : (Fin D → ℝ) → ℝ) :
    faceFluxError f s Φ φ = f.area⁻¹ * (s ⬝ᵥ Φ) - f.area⁻¹ * f.normalFlux (gradVec φ) := rfl

/-- Exact polynomial reproduction implies zero `faceFluxError` (`tests.tex` line 27). -/
theorem faceFluxError_eq_zero_of_polyInterp {D P : ℕ}
    {ιVol ιDir ιNeu : Type*} [Fintype ιVol] [Fintype ιDir] [Fintype ιNeu]
    [DecidableEq ιVol] [DecidableEq ιDir] [DecidableEq ιNeu]
    {vols : ιVol → CutCellVolume D} {dirFaces : ιDir → BoundaryFace D}
    (neuFaces : ιNeu → BoundaryFace D) (hvols : ∀ v, (vols v).vol ≠ 0)
    (hdir : ∀ fd, (dirFaces fd).area ≠ 0) (x₀ : Fin D → ℝ)
    {W : Matrix (ιVol ⊕ ιDir ⊕ ιNeu) (ιVol ⊕ ιDir ⊕ ιNeu) ℝ} (hW : IsUnit W)
    (hA : Function.Injective
      (momentMatrix (D := D) (P := P) vols dirFaces neuFaces x₀).mulVec)
    (f : BoundaryFace D) (c : MultiIndexLt D P → ℝ) :
    faceFluxError f
      (fluxStencil W (momentMatrix (D := D) (P := P) vols dirFaces neuFaces x₀)
        (fluxMomentVec f x₀))
      (exactPotentialRhsVec vols dirFaces neuFaces (polyInterp x₀ c))
      (polyInterp x₀ c) = 0 := by
  rw [faceFluxError_def,
    fluxStencil_dotProduct_exactPotentialRhsVec_polyInterp neuFaces hvols hdir x₀ hW hA f c,
    sub_self]

/-- $\kappa_v$-weighted operator truncation error
$e^{\mathrm{lapl}}_v = \frac{\kappa_v}{|\mathcal{V}_v|} \sum_{f(v)} (s_f \cdot \Phi_f) -
\frac{\kappa_v}{|\mathcal{V}_v|} \int_{\mathcal{V}_v} \Delta \phi\,\mathrm{d}\mathcal{V}$
(`tests.tex` line 32). -/
noncomputable def kappaTruncationError {D : ℕ} (h : ℝ) (Ωv : CutCellVolume D)
    (stencilFluxSum : ℝ) (φ : (Fin D → ℝ) → ℝ) : ℝ :=
  (Ωv.volFraction h / Ωv.vol) * stencilFluxSum -
    (Ωv.volFraction h / Ωv.vol) * ∫ x in Ωv.region, laplacian φ x

/-- Definitional formula for `kappaTruncationError`. -/
theorem kappaTruncationError_def {D : ℕ} (h : ℝ) (Ωv : CutCellVolume D)
    (stencilFluxSum : ℝ) (φ : (Fin D → ℝ) → ℝ) :
    kappaTruncationError h Ωv stencilFluxSum φ =
      (Ωv.volFraction h / Ωv.vol) * stencilFluxSum -
        (Ωv.volFraction h / Ωv.vol) * ∫ x in Ωv.region, laplacian φ x := rfl

/-- When the stencil face-flux sum equals the exact boundary flux sum of a $C^2$ potential $\phi$,
`kappaTruncationError` vanishes identically. -/
theorem kappaTruncationError_eq_zero_of_exact_flux {D : ℕ} (h : ℝ) (Ωv : CutCellVolume D)
    {φ : (Fin D → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ) :
    kappaTruncationError h Ωv
      (∑ j : Fin Ωv.faceCount, (Ωv.faces j).normalFlux (gradVec φ)) φ = 0 := by
  rw [kappaTruncationError_def, Ωv.integral_laplacian_eq_sum_face_flux hφ, sub_self]

/-- Area-fraction-weighted $L_1$ face-flux error
$e^{\mathrm{flux}}_{L_1} = \left(\sum_f \alpha_f\right)^{-1} \sum_f |e^{\mathrm{flux}}_f| \alpha_f$
(`tests.tex` line 39). -/
noncomputable def l1FluxError {ιF : Type*} [Fintype ιF] (alpha : ιF → ℝ) (err : ιF → ℝ) : ℝ :=
  (∑ f : ιF, alpha f)⁻¹ * ∑ f : ιF, |err f| * alpha f

/-- Definitional formula for `l1FluxError`. -/
theorem l1FluxError_def {ιF : Type*} [Fintype ιF] (alpha : ιF → ℝ) (err : ιF → ℝ) :
    l1FluxError alpha err = (∑ f : ιF, alpha f)⁻¹ * ∑ f : ιF, |err f| * alpha f := rfl

/-- Volume-weighted $L_1$ cell error
$e^{\mathrm{lapl}}_{L_1} = \sum_{\mathcal{V}_v} |e^{\mathrm{lapl}}_v| |\mathcal{V}_v|$
(`tests.tex` line 44). -/
def l1TruncationError {ιV : Type*} [Fintype ιV] (vol : ιV → ℝ) (err : ιV → ℝ) : ℝ :=
  ∑ v : ιV, |err v| * vol v

/-- Definitional formula for `l1TruncationError`. -/
theorem l1TruncationError_def {ιV : Type*} [Fintype ιV] (vol : ιV → ℝ) (err : ιV → ℝ) :
    l1TruncationError vol err = ∑ v : ιV, |err v| * vol v := rfl

/-- Two-dimensional manufactured test potential
$\phi(x_0, x_1) = \sin(2\pi(x_0 - c_0))\sin(2\pi(x_1 - c_1))$ (`tests.tex` line 51). -/
noncomputable def manufacturedSol2D (c₀ c₁ : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  Real.sin (2 * Real.pi * (x 0 - c₀)) * Real.sin (2 * Real.pi * (x 1 - c₁))

/-- Definitional formula for `manufacturedSol2D`. -/
theorem manufacturedSol2D_def (c₀ c₁ : ℝ) (x : Fin 2 → ℝ) :
    manufacturedSol2D c₀ c₁ x =
      Real.sin (2 * Real.pi * (x 0 - c₀)) * Real.sin (2 * Real.pi * (x 1 - c₁)) := rfl

private lemma hasDerivAt_sin_two_pi_shift (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * (s - c)))
      (2 * Real.pi * Real.cos (2 * Real.pi * (t - c))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * (s - c)) (2 * Real.pi) t := by
    simpa using ((hasDerivAt_id' t).sub_const c).const_mul (2 * Real.pi)
  have h2 := (Real.hasDerivAt_sin (2 * Real.pi * (t - c))).comp t h1
  exact h2.congr_deriv (show Real.cos (2 * Real.pi * (t - c)) * (2 * Real.pi) =
    2 * Real.pi * Real.cos (2 * Real.pi * (t - c)) by ring)

private lemma hasDerivAt_cos_two_pi_shift (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (2 * Real.pi * (s - c)))
      (-2 * Real.pi * Real.sin (2 * Real.pi * (t - c))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * (s - c)) (2 * Real.pi) t := by
    simpa using ((hasDerivAt_id' t).sub_const c).const_mul (2 * Real.pi)
  have h2 := (Real.hasDerivAt_cos (2 * Real.pi * (t - c))).comp t h1
  exact h2.congr_deriv (show -Real.sin (2 * Real.pi * (t - c)) * (2 * Real.pi) =
    -2 * Real.pi * Real.sin (2 * Real.pi * (t - c)) by ring)

private lemma coordPartial_eq_of_hasDerivAt_line {D : ℕ} {d : Fin D} {φ : (Fin D → ℝ) → ℝ}
    {x : Fin D → ℝ} {v : ℝ} (hφ : DifferentiableAt ℝ φ x)
    (h : HasDerivAt (fun s : ℝ ↦ φ (x + s • Pi.single d 1)) v 0) : coordPartial d φ x = v := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • Pi.single d (1 : ℝ)) (Pi.single d 1) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single d (1 : ℝ))).const_add x
  have hfd : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • Pi.single d 1) := by
    simpa using hφ.hasFDerivAt
  rw [coordPartial_def]; exact (hfd.comp_hasDerivAt 0 hline).unique h

/-- Exact Laplacian of `manufacturedSol2D`: $\Delta \phi = -8\pi^2 \phi$. -/
theorem laplacian_manufacturedSol2D (c₀ c₁ : ℝ) (x : Fin 2 → ℝ) :
    laplacian (manufacturedSol2D c₀ c₁) x = -8 * Real.pi ^ 2 * manufacturedSol2D c₀ c₁ x := by
  have hdiff_sin : ∀ (j : Fin 2) (c : ℝ),
      Differentiable ℝ (fun y : Fin 2 → ℝ ↦ Real.sin (2 * Real.pi * (y j - c))) := fun j c ↦
    Real.differentiable_sin.comp
      ((differentiable_const _).mul ((differentiable_pi.mp differentiable_id j).fun_sub
        (differentiable_const c)))
  have hdiff_cos : ∀ (j : Fin 2) (c : ℝ),
      Differentiable ℝ (fun y : Fin 2 → ℝ ↦ Real.cos (2 * Real.pi * (y j - c))) := fun j c ↦
    Real.differentiable_cos.comp
      ((differentiable_const _).mul ((differentiable_pi.mp differentiable_id j).fun_sub
        (differentiable_const c)))
  have hc0 : coordPartial 0 (manufacturedSol2D c₀ c₁) = fun y : Fin 2 → ℝ ↦
      2 * Real.pi * Real.cos (2 * Real.pi * (y 0 - c₀)) * Real.sin (2 * Real.pi * (y 1 - c₁)) :=
    funext fun y ↦ coordPartial_eq_of_hasDerivAt_line
      ((hdiff_sin 0 c₀ y).mul (hdiff_sin 1 c₁ y)) <| by
      have hfun : (fun s : ℝ ↦ manufacturedSol2D c₀ c₁ (y + s • Pi.single 0 1)) =
          fun s ↦ Real.sin (2 * Real.pi * (y 0 + s - c₀)) * Real.sin (2 * Real.pi * (y 1 - c₁)) :=
        funext fun _ ↦ by simp [manufacturedSol2D_def]
      rw [hfun]
      have harg : HasDerivAt (fun s : ℝ ↦ y 0 + s) 1 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_add (y 0)
      have h1 := ((hasDerivAt_sin_two_pi_shift c₀ (y 0 + 0)).comp 0 harg).mul_const
        (Real.sin (2 * Real.pi * (y 1 - c₁)))
      simpa using h1
  have hc1 : coordPartial 1 (manufacturedSol2D c₀ c₁) = fun y : Fin 2 → ℝ ↦
      Real.sin (2 * Real.pi * (y 0 - c₀)) * (2 * Real.pi * Real.cos (2 * Real.pi * (y 1 - c₁))) :=
    funext fun y ↦ coordPartial_eq_of_hasDerivAt_line
      ((hdiff_sin 0 c₀ y).mul (hdiff_sin 1 c₁ y)) <| by
      have hfun : (fun s : ℝ ↦ manufacturedSol2D c₀ c₁ (y + s • Pi.single 1 1)) =
          fun s ↦ Real.sin (2 * Real.pi * (y 0 - c₀)) * Real.sin (2 * Real.pi * (y 1 + s - c₁)) :=
        funext fun _ ↦ by simp [manufacturedSol2D_def]
      rw [hfun]
      have harg : HasDerivAt (fun s : ℝ ↦ y 1 + s) 1 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_add (y 1)
      have h1 := ((hasDerivAt_sin_two_pi_shift c₁ (y 1 + 0)).comp 0 harg).const_mul
        (Real.sin (2 * Real.pi * (y 0 - c₀)))
      simpa using h1
  have h00 : coordPartial 0 (fun y : Fin 2 → ℝ ↦
      2 * Real.pi * Real.cos (2 * Real.pi * (y 0 - c₀)) * Real.sin (2 * Real.pi * (y 1 - c₁))) x =
      -4 * Real.pi ^ 2 * manufacturedSol2D c₀ c₁ x :=
    coordPartial_eq_of_hasDerivAt_line
      (((hdiff_cos 0 c₀ x).const_mul _).mul (hdiff_sin 1 c₁ x)) <| by
      have hfun : (fun s : ℝ ↦ 2 * Real.pi *
          Real.cos (2 * Real.pi * ((x + s • (Pi.single 0 1 : Fin 2 → ℝ)) 0 - c₀)) *
          Real.sin (2 * Real.pi * ((x + s • (Pi.single 0 1 : Fin 2 → ℝ)) 1 - c₁))) =
          fun s ↦ (2 * Real.pi * Real.sin (2 * Real.pi * (x 1 - c₁))) *
            Real.cos (2 * Real.pi * (x 0 + s - c₀)) :=
        funext fun _ ↦ by simp; ring
      rw [hfun]
      have harg : HasDerivAt (fun s : ℝ ↦ x 0 + s) 1 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_add (x 0)
      have h1 := ((hasDerivAt_cos_two_pi_shift c₀ (x 0 + 0)).comp 0 harg).const_mul
        (2 * Real.pi * Real.sin (2 * Real.pi * (x 1 - c₁)))
      refine h1.congr_deriv ?_
      simp only [add_zero, mul_one, manufacturedSol2D_def]; ring
  have h11 : coordPartial 1 (fun y : Fin 2 → ℝ ↦
      Real.sin (2 * Real.pi * (y 0 - c₀)) * (2 * Real.pi * Real.cos (2 * Real.pi * (y 1 - c₁)))) x =
      -4 * Real.pi ^ 2 * manufacturedSol2D c₀ c₁ x :=
    coordPartial_eq_of_hasDerivAt_line
      ((hdiff_sin 0 c₀ x).mul ((hdiff_cos 1 c₁ x).const_mul _)) <| by
      have hfun : (fun s : ℝ ↦
          Real.sin (2 * Real.pi * ((x + s • (Pi.single 1 1 : Fin 2 → ℝ)) 0 - c₀)) *
          (2 * Real.pi * Real.cos (2 * Real.pi * ((x + s • (Pi.single 1 1 : Fin 2 → ℝ)) 1 - c₁)))) =
          fun s ↦ (2 * Real.pi * Real.sin (2 * Real.pi * (x 0 - c₀))) *
            Real.cos (2 * Real.pi * (x 1 + s - c₁)) :=
        funext fun _ ↦ by simp; ring
      rw [hfun]
      have harg : HasDerivAt (fun s : ℝ ↦ x 1 + s) 1 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_add (x 1)
      have h1 := ((hasDerivAt_cos_two_pi_shift c₁ (x 1 + 0)).comp 0 harg).const_mul
        (2 * Real.pi * Real.sin (2 * Real.pi * (x 0 - c₀)))
      refine h1.congr_deriv ?_
      simp only [add_zero, mul_one, manufacturedSol2D_def]; ring
  rw [laplacian_def, Fin.sum_univ_two, hc0, hc1, h00, h11]; ring

/-- Three-dimensional manufactured test potential
$\phi(x_0, x_1, x_2) = \sin(2\pi(x_0 - c_0))\sin(2\pi(x_1 - c_1))\sin(2\pi(x_2 - c_2))$
(`tests.tex` line 533). -/
noncomputable def manufacturedSol3D (c₀ c₁ c₂ : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  Real.sin (2 * Real.pi * (x 0 - c₀)) *
    Real.sin (2 * Real.pi * (x 1 - c₁)) *
    Real.sin (2 * Real.pi * (x 2 - c₂))

/-- Definitional formula for `manufacturedSol3D`. -/
theorem manufacturedSol3D_def (c₀ c₁ c₂ : ℝ) (x : Fin 3 → ℝ) :
    manufacturedSol3D c₀ c₁ c₂ x =
      Real.sin (2 * Real.pi * (x 0 - c₀)) *
        Real.sin (2 * Real.pi * (x 1 - c₁)) *
        Real.sin (2 * Real.pi * (x 2 - c₂)) := rfl

/-- Exact Laplacian of `manufacturedSol3D`: $\Delta \phi = -12\pi^2 \phi$. -/
theorem laplacian_manufacturedSol3D (c₀ c₁ c₂ : ℝ) (x : Fin 3 → ℝ) :
    laplacian (manufacturedSol3D c₀ c₁ c₂) x =
      -12 * Real.pi ^ 2 * manufacturedSol3D c₀ c₁ c₂ x := by
  have hdiff_sin : ∀ (j : Fin 3) (c : ℝ),
      Differentiable ℝ (fun y : Fin 3 → ℝ ↦ Real.sin (2 * Real.pi * (y j - c))) := fun j c ↦
    Real.differentiable_sin.comp
      ((differentiable_const _).mul ((differentiable_pi.mp differentiable_id j).fun_sub
        (differentiable_const c)))
  have hdiff_cos : ∀ (j : Fin 3) (c : ℝ),
      Differentiable ℝ (fun y : Fin 3 → ℝ ↦ Real.cos (2 * Real.pi * (y j - c))) := fun j c ↦
    Real.differentiable_cos.comp
      ((differentiable_const _).mul ((differentiable_pi.mp differentiable_id j).fun_sub
        (differentiable_const c)))
  have hc0 : coordPartial 0 (manufacturedSol3D c₀ c₁ c₂) = fun y : Fin 3 → ℝ ↦
      (2 * Real.pi * Real.sin (2 * Real.pi * (y 1 - c₁)) *
        Real.sin (2 * Real.pi * (y 2 - c₂))) * Real.cos (2 * Real.pi * (y 0 - c₀)) :=
    funext fun y ↦ coordPartial_eq_of_hasDerivAt_line
      (((hdiff_sin 0 c₀ y).mul (hdiff_sin 1 c₁ y)).mul (hdiff_sin 2 c₂ y)) <| by
      have hfun : (fun s : ℝ ↦ manufacturedSol3D c₀ c₁ c₂ (y + s • Pi.single 0 1)) =
          fun s ↦ (Real.sin (2 * Real.pi * (y 1 - c₁)) * Real.sin (2 * Real.pi * (y 2 - c₂))) *
            Real.sin (2 * Real.pi * (y 0 + s - c₀)) :=
        funext fun _ ↦ by simp [manufacturedSol3D_def]; ring
      rw [hfun]
      have harg : HasDerivAt (fun s : ℝ ↦ y 0 + s) 1 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_add (y 0)
      have h1 := ((hasDerivAt_sin_two_pi_shift c₀ (y 0 + 0)).comp 0 harg).const_mul
        (Real.sin (2 * Real.pi * (y 1 - c₁)) * Real.sin (2 * Real.pi * (y 2 - c₂)))
      refine h1.congr_deriv ?_; simp only [add_zero, mul_one]; ring
  have hc1 : coordPartial 1 (manufacturedSol3D c₀ c₁ c₂) = fun y : Fin 3 → ℝ ↦
      (2 * Real.pi * Real.sin (2 * Real.pi * (y 0 - c₀)) *
        Real.sin (2 * Real.pi * (y 2 - c₂))) * Real.cos (2 * Real.pi * (y 1 - c₁)) :=
    funext fun y ↦ coordPartial_eq_of_hasDerivAt_line
      (((hdiff_sin 0 c₀ y).mul (hdiff_sin 1 c₁ y)).mul (hdiff_sin 2 c₂ y)) <| by
      have hfun : (fun s : ℝ ↦ manufacturedSol3D c₀ c₁ c₂ (y + s • Pi.single 1 1)) =
          fun s ↦ (Real.sin (2 * Real.pi * (y 0 - c₀)) * Real.sin (2 * Real.pi * (y 2 - c₂))) *
            Real.sin (2 * Real.pi * (y 1 + s - c₁)) :=
        funext fun _ ↦ by simp [manufacturedSol3D_def]; ring
      rw [hfun]
      have harg : HasDerivAt (fun s : ℝ ↦ y 1 + s) 1 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_add (y 1)
      have h1 := ((hasDerivAt_sin_two_pi_shift c₁ (y 1 + 0)).comp 0 harg).const_mul
        (Real.sin (2 * Real.pi * (y 0 - c₀)) * Real.sin (2 * Real.pi * (y 2 - c₂)))
      refine h1.congr_deriv ?_; simp only [add_zero, mul_one]; ring
  have hc2 : coordPartial 2 (manufacturedSol3D c₀ c₁ c₂) = fun y : Fin 3 → ℝ ↦
      (2 * Real.pi * Real.sin (2 * Real.pi * (y 0 - c₀)) *
        Real.sin (2 * Real.pi * (y 1 - c₁))) * Real.cos (2 * Real.pi * (y 2 - c₂)) :=
    funext fun y ↦ coordPartial_eq_of_hasDerivAt_line
      (((hdiff_sin 0 c₀ y).mul (hdiff_sin 1 c₁ y)).mul (hdiff_sin 2 c₂ y)) <| by
      have hfun : (fun s : ℝ ↦ manufacturedSol3D c₀ c₁ c₂ (y + s • Pi.single 2 1)) =
          fun s ↦ (Real.sin (2 * Real.pi * (y 0 - c₀)) * Real.sin (2 * Real.pi * (y 1 - c₁))) *
            Real.sin (2 * Real.pi * (y 2 + s - c₂)) :=
        funext fun _ ↦ by simp [manufacturedSol3D_def]
      rw [hfun]
      have harg : HasDerivAt (fun s : ℝ ↦ y 2 + s) 1 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_add (y 2)
      have h1 := ((hasDerivAt_sin_two_pi_shift c₂ (y 2 + 0)).comp 0 harg).const_mul
        (Real.sin (2 * Real.pi * (y 0 - c₀)) * Real.sin (2 * Real.pi * (y 1 - c₁)))
      refine h1.congr_deriv ?_; simp only [add_zero, mul_one]; ring
  have h00 : coordPartial 0 (fun y : Fin 3 → ℝ ↦
      (2 * Real.pi * Real.sin (2 * Real.pi * (y 1 - c₁)) *
        Real.sin (2 * Real.pi * (y 2 - c₂))) * Real.cos (2 * Real.pi * (y 0 - c₀))) x =
      -4 * Real.pi ^ 2 * manufacturedSol3D c₀ c₁ c₂ x :=
    coordPartial_eq_of_hasDerivAt_line
      ((((hdiff_sin 1 c₁ x).const_mul _).mul (hdiff_sin 2 c₂ x)).mul (hdiff_cos 0 c₀ x)) <| by
      have hfun : (fun s : ℝ ↦
          (2 * Real.pi * Real.sin (2 * Real.pi * ((x + s • (Pi.single 0 1 : Fin 3 → ℝ)) 1 - c₁)) *
            Real.sin (2 * Real.pi * ((x + s • (Pi.single 0 1 : Fin 3 → ℝ)) 2 - c₂))) *
          Real.cos (2 * Real.pi * ((x + s • (Pi.single 0 1 : Fin 3 → ℝ)) 0 - c₀))) =
          fun s ↦ (2 * Real.pi * Real.sin (2 * Real.pi * (x 1 - c₁)) *
            Real.sin (2 * Real.pi * (x 2 - c₂))) * Real.cos (2 * Real.pi * (x 0 + s - c₀)) :=
        funext fun _ ↦ by simp
      rw [hfun]
      have harg : HasDerivAt (fun s : ℝ ↦ x 0 + s) 1 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_add (x 0)
      have h1 := ((hasDerivAt_cos_two_pi_shift c₀ (x 0 + 0)).comp 0 harg).const_mul
        (2 * Real.pi * Real.sin (2 * Real.pi * (x 1 - c₁)) * Real.sin (2 * Real.pi * (x 2 - c₂)))
      refine h1.congr_deriv ?_; simp only [add_zero, mul_one, manufacturedSol3D_def]; ring
  have h11 : coordPartial 1 (fun y : Fin 3 → ℝ ↦
      (2 * Real.pi * Real.sin (2 * Real.pi * (y 0 - c₀)) *
        Real.sin (2 * Real.pi * (y 2 - c₂))) * Real.cos (2 * Real.pi * (y 1 - c₁))) x =
      -4 * Real.pi ^ 2 * manufacturedSol3D c₀ c₁ c₂ x :=
    coordPartial_eq_of_hasDerivAt_line
      ((((hdiff_sin 0 c₀ x).const_mul _).mul (hdiff_sin 2 c₂ x)).mul (hdiff_cos 1 c₁ x)) <| by
      have hfun : (fun s : ℝ ↦
          (2 * Real.pi * Real.sin (2 * Real.pi * ((x + s • (Pi.single 1 1 : Fin 3 → ℝ)) 0 - c₀)) *
            Real.sin (2 * Real.pi * ((x + s • (Pi.single 1 1 : Fin 3 → ℝ)) 2 - c₂))) *
          Real.cos (2 * Real.pi * ((x + s • (Pi.single 1 1 : Fin 3 → ℝ)) 1 - c₁))) =
          fun s ↦ (2 * Real.pi * Real.sin (2 * Real.pi * (x 0 - c₀)) *
            Real.sin (2 * Real.pi * (x 2 - c₂))) * Real.cos (2 * Real.pi * (x 1 + s - c₁)) :=
        funext fun _ ↦ by simp
      rw [hfun]
      have harg : HasDerivAt (fun s : ℝ ↦ x 1 + s) 1 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_add (x 1)
      have h1 := ((hasDerivAt_cos_two_pi_shift c₁ (x 1 + 0)).comp 0 harg).const_mul
        (2 * Real.pi * Real.sin (2 * Real.pi * (x 0 - c₀)) * Real.sin (2 * Real.pi * (x 2 - c₂)))
      refine h1.congr_deriv ?_; simp only [add_zero, mul_one, manufacturedSol3D_def]; ring
  have h22 : coordPartial 2 (fun y : Fin 3 → ℝ ↦
      (2 * Real.pi * Real.sin (2 * Real.pi * (y 0 - c₀)) *
        Real.sin (2 * Real.pi * (y 1 - c₁))) * Real.cos (2 * Real.pi * (y 2 - c₂))) x =
      -4 * Real.pi ^ 2 * manufacturedSol3D c₀ c₁ c₂ x :=
    coordPartial_eq_of_hasDerivAt_line
      ((((hdiff_sin 0 c₀ x).const_mul _).mul (hdiff_sin 1 c₁ x)).mul (hdiff_cos 2 c₂ x)) <| by
      have hfun : (fun s : ℝ ↦
          (2 * Real.pi * Real.sin (2 * Real.pi * ((x + s • (Pi.single 2 1 : Fin 3 → ℝ)) 0 - c₀)) *
            Real.sin (2 * Real.pi * ((x + s • (Pi.single 2 1 : Fin 3 → ℝ)) 1 - c₁))) *
          Real.cos (2 * Real.pi * ((x + s • (Pi.single 2 1 : Fin 3 → ℝ)) 2 - c₂))) =
          fun s ↦ (2 * Real.pi * Real.sin (2 * Real.pi * (x 0 - c₀)) *
            Real.sin (2 * Real.pi * (x 1 - c₁))) * Real.cos (2 * Real.pi * (x 2 + s - c₂)) :=
        funext fun _ ↦ by simp
      rw [hfun]
      have harg : HasDerivAt (fun s : ℝ ↦ x 2 + s) 1 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_add (x 2)
      have h1 := ((hasDerivAt_cos_two_pi_shift c₂ (x 2 + 0)).comp 0 harg).const_mul
        (2 * Real.pi * Real.sin (2 * Real.pi * (x 0 - c₀)) * Real.sin (2 * Real.pi * (x 1 - c₁)))
      refine h1.congr_deriv ?_; simp only [add_zero, mul_one, manufacturedSol3D_def]; ring
  rw [laplacian_def, Fin.sum_univ_three, hc0, hc1, hc2, h00, h11, h22]; ring

end ConvergenceRates

/-! ### 3. Concrete Non-Degenerate Intended-Domain Witnesses -/

section ConcreteWitnesses

/-- Degree bound $P = 2$ multi-index enumeration for `D = 1`: `(0)` and `(1)`. -/
private def multiIndex1D2Equiv : MultiIndexLt 1 2 ≃ Fin 2 where
  toFun p := ⟨p.1 0, by
    have hp := p.2
    rw [multiIndexDeg_def, Fin.sum_univ_one] at hp
    exact hp⟩
  invFun k := ⟨fun _ ↦ k.1, by
    rw [multiIndexDeg_def, Fin.sum_univ_one]
    exact k.2⟩
  left_inv p := by
    ext j
    fin_cases j
    rfl
  right_inv k := by
    ext
    rfl

private lemma integral_regularCell_1D_x {h : ℝ} (hh : 0 < h) (k : ℤ) (g : ℝ → ℝ) :
    ∫ x in regularCell h (fun _ : Fin 1 ↦ k), g (x 0) =
      ∫ t in ((k : ℝ) * h)..(((k : ℝ) + 1) * h), g t := by
  have hle : (k : ℝ) * h ≤ ((k : ℝ) + 1) * h := by linarith
  have hv := (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
  have hpre : ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm ⁻¹'
      regularCell h (fun _ : Fin 1 ↦ k)) = Set.Icc ((k : ℝ) * h) (((k : ℝ) + 1) * h) := by
    ext t
    simp only [Set.mem_preimage, regularCell_def, Set.mem_Icc, Pi.le_def, Fin.forall_fin_one,
      cellLower_apply, cellUpper_apply]
    rfl
  have hint : ∫ t in ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm ⁻¹'
      regularCell h (fun _ : Fin 1 ↦ k)),
      g ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm t 0) =
      ∫ x in regularCell h (fun _ : Fin 1 ↦ k), g (x 0) :=
    hv.setIntegral_preimage_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding
      (fun x : Fin 1 → ℝ ↦ g (x 0)) (regularCell h (fun _ : Fin 1 ↦ k))
  rw [← hint, hpre, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hle]
  rfl

private lemma volMoment_regularCutCell1D_zero {h : ℝ} (hh : 0 < h) (k : ℤ) (x₀ : Fin 1 → ℝ) :
    volMoment (regularCutCellVolume 0 hh (fun _ ↦ k)) 0 x₀ = h := by
  rw [volMoment_zero, regularCutCellVolume_vol hh, pow_one]

private lemma volMoment_regularCutCell1D_one {h : ℝ} (hh : 0 < h) (k : ℤ) (x₀ : Fin 1 → ℝ) :
    volMoment (regularCutCellVolume 0 hh (fun _ ↦ k)) (fun _ ↦ 1) x₀ =
      (((k : ℝ) + 1 / 2) * h - x₀ 0) * h := by
  rw [volMoment_def, regularCutCellVolume_region]
  have hfn : (fun x : Fin 1 → ℝ ↦ shiftedMonomial x₀ (fun _ ↦ 1) x) =
      fun x : Fin 1 → ℝ ↦ x 0 - x₀ 0 := by
    funext x
    simp [shiftedMonomial_def, multiPow_def]
  rw [hfn, integral_regularCell_1D_x hh k (fun t ↦ t - x₀ 0),
    intervalIntegral.integral_sub (f := fun t : ℝ ↦ t) (g := fun _ ↦ x₀ 0)
      continuous_id.continuousOn.intervalIntegrable
      continuous_const.continuousOn.intervalIntegrable,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma fluxMomentVec_gridUpper1D_zero (x₀ : Fin 1 → ℝ) (h : ℝ) :
    fluxMomentVec (gridUpperBoundaryFace 0 h 0 0) x₀ (multiIndex1D2Equiv.symm 0) = 0 := by
  rw [fluxMomentVec_apply, Fin.sum_univ_one]
  simp [multiIndex1D2Equiv]

private lemma fluxMomentVec_gridUpper1D_one {h : ℝ} (hh : 0 < h) (x₀ : Fin 1 → ℝ) :
    fluxMomentVec (gridUpperBoundaryFace 0 h 0 0) x₀ (multiIndex1D2Equiv.symm 1) = 1 := by
  rw [fluxMomentVec_apply, Fin.sum_univ_one]
  have hp : (multiIndex1D2Equiv.symm 1).1 0 = 1 := rfl
  simp only [hp, one_ne_zero, ↓reduceIte, Nat.cast_one, one_mul, normalFaceMoment_def,
    gridUpperBoundaryFace_region, gridUpperBoundaryFace_outNormal, Pi.single_eq_same, mul_one]
  have hzero : Function.update (multiIndex1D2Equiv.symm 1).1 0 0 = 0 := by
    funext j; fin_cases j; simp
  rw [hzero]
  have hshift : (fun x : Fin 1 → ℝ ↦ shiftedMonomial x₀ 0 x) = fun _ ↦ (1 : ℝ) := by
    funext x; simp
  rw [hshift, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
    ← gridUpperBoundaryFace_region 0 h 0 0, ← BoundaryFace.area_def,
    gridUpperBoundaryFace_area hh.le, pow_zero]

/-- **Concrete 1D two-cell centered-difference witness ($D = 1, P = 2$)**: on two adjacent
regular cells $\mathcal{V}_0 = [0, h]$ and $\mathcal{V}_1 = [h, 2h]$ ($h > 0$) centered at the
shared face center $x_0 = \mathrm{gridUpperFaceCenter}\,h\,0\,0 = (h)$, the moment matrix $A$ has
full column rank (`Function.Injective A.mulVec`), the distance weight matrix $W$ equals $I_2$
(`PosDef`, `IsUnit`), the stencil $s$ satisfies $A^T s = F$, and $s \cdot \Phi$ equals the exact
second-order centered flux $(\Phi_1 - \Phi_0) / h$. -/
theorem twoCellCenteredFlux_1D_stencil_eq {h : ℝ} (hh : 0 < h) :
    let vols : Fin 2 → CutCellVolume 1 := fun k ↦ regularCutCellVolume 0 hh (fun _ ↦ (k : ℤ))
    let dirFaces : Empty → BoundaryFace 1 := Empty.elim
    let neuFaces : Empty → BoundaryFace 1 := Empty.elim
    let x₀ : Fin 1 → ℝ := gridUpperFaceCenter h 0 0
    let A := momentMatrix (P := 2) vols dirFaces neuFaces x₀
    let W := stencilWeightMatrix h x₀ (Sum.elim (fun k : Fin 2 ↦ cellCenter h (fun _ ↦ (k : ℤ)))
      (Sum.elim Empty.elim Empty.elim))
    let f := gridUpperBoundaryFace 0 h 0 0
    let F : MultiIndexLt 1 2 → ℝ := fluxMomentVec f x₀
    let s := fluxStencil W A F
    Function.Injective A.mulVec ∧ W.PosDef ∧ Aᵀ *ᵥ s = F ∧
      (∀ Φ : Fin 2 ⊕ Empty ⊕ Empty → ℝ,
        s ⬝ᵥ Φ = (Φ (Sum.inl 1) - Φ (Sum.inl 0)) / h) := by
  intro vols dirFaces neuFaces x₀ A W f F s
  have hx₀ : x₀ 0 = h := by
    simp [x₀, gridUpperFaceCenter_def]
  have hA00 : A (Sum.inl 0) (multiIndex1D2Equiv.symm 0) = 1 := by
    have hp : (multiIndex1D2Equiv.symm 0).1 = 0 := by ext j; fin_cases j; rfl
    simp only [A, momentMatrix_inl, volMomentRow_apply, hp, vols]
    rw [volMoment_regularCutCell1D_zero hh]
    exact div_self hh.ne'
  have hA10 : A (Sum.inl 1) (multiIndex1D2Equiv.symm 0) = 1 := by
    have hp : (multiIndex1D2Equiv.symm 0).1 = 0 := by ext j; fin_cases j; rfl
    simp only [A, momentMatrix_inl, volMomentRow_apply, hp, vols]
    rw [volMoment_regularCutCell1D_zero hh]
    exact div_self hh.ne'
  have hA01 : A (Sum.inl 0) (multiIndex1D2Equiv.symm 1) = -h / 2 := by
    have hp : (multiIndex1D2Equiv.symm 1).1 = fun _ ↦ 1 := rfl
    simp only [A, momentMatrix_inl, volMomentRow_apply, hp, vols]
    rw [volMoment_regularCutCell1D_one hh, volMoment_regularCutCell1D_zero hh]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, hx₀]
    field_simp [hh.ne']
    ring
  have hA11 : A (Sum.inl 1) (multiIndex1D2Equiv.symm 1) = h / 2 := by
    have hp : (multiIndex1D2Equiv.symm 1).1 = fun _ ↦ 1 := rfl
    simp only [A, momentMatrix_inl, volMomentRow_apply, hp, vols]
    rw [volMoment_regularCutCell1D_one hh, volMoment_regularCutCell1D_zero hh]
    simp only [Fin.coe_ofNat_eq_mod, Nat.mod_succ, hx₀]
    field_simp [hh.ne']
    ring
  have hA_inj : Function.Injective A.mulVec := by
    intro c₁ c₂ hceq
    have h0 := congrFun hceq (Sum.inl 0)
    have h1 := congrFun hceq (Sum.inl 1)
    have hsum : ∀ (v : Fin 2) (c : MultiIndexLt 1 2 → ℝ),
        (A *ᵥ c) (Sum.inl v) =
          A (Sum.inl v) (multiIndex1D2Equiv.symm 0) * c (multiIndex1D2Equiv.symm 0) +
          A (Sum.inl v) (multiIndex1D2Equiv.symm 1) * c (multiIndex1D2Equiv.symm 1) := by
      intro v c
      rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp multiIndex1D2Equiv.symm, Fin.sum_univ_two]
    rw [hsum 0 c₁, hsum 0 c₂, hA00, hA01] at h0
    rw [hsum 1 c₁, hsum 1 c₂, hA10, hA11] at h1
    have hdiff1 : h * c₁ (multiIndex1D2Equiv.symm 1) = h * c₂ (multiIndex1D2Equiv.symm 1) := by
      linarith
    have hc1 : c₁ (multiIndex1D2Equiv.symm 1) = c₂ (multiIndex1D2Equiv.symm 1) :=
      mul_left_cancel₀ hh.ne' hdiff1
    have hc0 : c₁ (multiIndex1D2Equiv.symm 0) = c₂ (multiIndex1D2Equiv.symm 0) := by linarith
    ext p
    have hp : p = multiIndex1D2Equiv.symm (multiIndex1D2Equiv p) :=
      (multiIndex1D2Equiv.symm_apply_apply p).symm
    rw [hp]
    have hfin : ∀ k : Fin 2, c₁ (multiIndex1D2Equiv.symm k) = c₂ (multiIndex1D2Equiv.symm k) := by
      intro k; fin_cases k <;> [exact hc0; exact hc1]
    exact hfin (multiIndex1D2Equiv p)
  have hW_pd : W.PosDef := stencilWeightMatrix_posDef h x₀ _
  have hAt_s : Aᵀ *ᵥ s = F := transpose_mulVec_fluxStencil hW_pd.isUnit hA_inj F
  have hs_val : s (Sum.inl 0) = -1 / h ∧ s (Sum.inl 1) = 1 / h := by
    have hF0 : F (multiIndex1D2Equiv.symm 0) = 0 := fluxMomentVec_gridUpper1D_zero x₀ h
    have hF1 : F (multiIndex1D2Equiv.symm 1) = 1 := fluxMomentVec_gridUpper1D_one hh x₀
    have hrow0 := congrFun hAt_s (multiIndex1D2Equiv.symm 0)
    have hrow1 := congrFun hAt_s (multiIndex1D2Equiv.symm 1)
    have hsumT : ∀ p : MultiIndexLt 1 2,
        (Aᵀ *ᵥ s) p = s (Sum.inl 0) * A (Sum.inl 0) p + s (Sum.inl 1) * A (Sum.inl 1) p := by
      intro p
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fin.sum_univ_two]
      simp [Matrix.transpose_apply, mul_comm]
    rw [hsumT _, hA00, hA10, hF0] at hrow0
    rw [hsumT _, hA01, hA11, hF1] at hrow1
    have hs_sum : s (Sum.inl 0) + s (Sum.inl 1) = 0 := by linarith
    have hs_diff : (h / 2) * (s (Sum.inl 1) - s (Sum.inl 0)) = 1 := by linarith
    have hs1_mul : h * s (Sum.inl 1) = 1 := by
      have hs0_eq : s (Sum.inl 0) = -s (Sum.inl 1) := by linarith
      rw [hs0_eq, sub_neg_eq_add] at hs_diff
      linarith
    have hs1 : s (Sum.inl 1) = 1 / h := by
      rw [eq_div_iff hh.ne']
      linarith
    have hs0 : s (Sum.inl 0) = -1 / h := by
      rw [eq_div_iff hh.ne']
      linarith
    exact ⟨hs0, hs1⟩
  refine ⟨hA_inj, hW_pd, hAt_s, fun Φ ↦ ?_⟩
  rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_two]
  simp only [Fintype.sum_empty, add_zero, hs_val.1, hs_val.2]
  ring

/-- Regular 1D cell injection witness as a standalone injectivity check for `(D = 1, P = 2)`. -/
theorem regularTwoCell1D_momentMatrix_mulVec_injective {h : ℝ} (hh : 0 < h) :
    Function.Injective (momentMatrix (P := 2)
      (fun k : Fin 2 ↦ regularCutCellVolume 0 hh (fun _ ↦ (k : ℤ)))
      (Empty.elim : Empty → BoundaryFace 1)
      (Empty.elim : Empty → BoundaryFace 1)
      (gridUpperFaceCenter h 0 0)).mulVec :=
  (twoCellCenteredFlux_1D_stencil_eq hh).1

/-- Degree bound $P = 2$ multi-index enumeration for `D = 2`: `(0,0)`, `(1,0)`, and `(0,1)`. -/
private def multiIndex2D2Equiv : MultiIndexLt 2 2 ≃ Fin 3 where
  toFun p :=
    if p.1 0 = 1 then 1
    else if p.1 1 = 1 then 2
    else 0
  invFun k := match k with
    | 0 => ⟨![0, 0], by rw [multiIndexDeg_def, Fin.sum_univ_two]; norm_num⟩
    | 1 => ⟨![1, 0], by rw [multiIndexDeg_def, Fin.sum_univ_two]; norm_num⟩
    | 2 => ⟨![0, 1], by rw [multiIndexDeg_def, Fin.sum_univ_two]; norm_num⟩
  left_inv p := by
    have hp := p.2
    rw [multiIndexDeg_def, Fin.sum_univ_two] at hp
    ext j
    fin_cases j
    · by_cases h0 : p.1 0 = 1
      · simp [h0]
      · have hp0 : p.1 0 = 0 := by omega
        by_cases h1 : p.1 1 = 1 <;> simp [h1, hp0]
    · by_cases h0 : p.1 0 = 1
      · have hp1 : p.1 1 = 0 := by omega
        simp [h0, hp1]
      · by_cases h1 : p.1 1 = 1
        · simp [h0, h1]
        · have hp1 : p.1 1 = 0 := by omega
          simp [h0, hp1]
  right_inv k := by
    fin_cases k <;> simp

private lemma integral_regularCell_2D {h : ℝ} (hh : 0 < h) (i : Fin 2 → ℤ)
    (g : ℝ → ℝ → ℝ) (hg : Continuous (fun p : ℝ × ℝ ↦ g p.1 p.2)) :
    ∫ x in regularCell h i, g (x 0) (x 1) =
      ∫ s in ((i 0 : ℝ) * h)..(((i 0 : ℝ) + 1) * h),
        ∫ t in ((i 1 : ℝ) * h)..(((i 1 : ℝ) + 1) * h), g s t := by
  have hv := (MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm
  have hpre : ((MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm ⁻¹' regularCell h i) =
      Set.Icc ((i 0 : ℝ) * h) (((i 0 : ℝ) + 1) * h) ×ˢ
        Set.Icc ((i 1 : ℝ) * h) (((i 1 : ℝ) + 1) * h) := by
    ext ⟨s, t⟩
    simp only [Set.mem_preimage, regularCell_def, Set.mem_Icc, Set.mem_prod, Pi.le_def,
      Fin.forall_fin_two, cellLower_apply, cellUpper_apply, MeasurableEquiv.piFinTwo_symm_apply,
      Fin.cons_zero, Fin.cons_one]
    exact ⟨fun ⟨hlo, hhi⟩ ↦ ⟨⟨hlo.1, hhi 0⟩, ⟨hlo.2, hhi 1⟩⟩,
      fun ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩ ↦ ⟨⟨hs0, ht0⟩, fun j ↦ by fin_cases j <;> assumption⟩⟩
  have hint0 : ∫ p in ((MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm ⁻¹' regularCell h i),
      g ((MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm p 0)
        ((MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm p 1) =
      ∫ x in regularCell h i, g (x 0) (x 1) :=
    hv.setIntegral_preimage_emb
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm.measurableEmbedding
      (fun x : Fin 2 → ℝ ↦ g (x 0) (x 1)) (regularCell h i)
  have hint : MeasureTheory.IntegrableOn (fun p : ℝ × ℝ ↦ g p.1 p.2)
      (Set.Icc ((i 0 : ℝ) * h) (((i 0 : ℝ) + 1) * h) ×ˢ
        Set.Icc ((i 1 : ℝ) * h) (((i 1 : ℝ) + 1) * h)) :=
    hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hfun : (fun p : ℝ × ℝ ↦
      g ((MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm p 0)
        ((MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm p 1)) =
      fun p : ℝ × ℝ ↦ g p.1 p.2 := rfl
  rw [← hint0, hpre, hfun, MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod _ hint]
  have hle0 : (i 0 : ℝ) * h ≤ ((i 0 : ℝ) + 1) * h := by nlinarith
  have hle1 : (i 1 : ℝ) * h ≤ ((i 1 : ℝ) + 1) * h := by nlinarith
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle0]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle1]

private lemma volMoment_regularCutCell2D_coord0 {h : ℝ} (hh : 0 < h) (i : Fin 2 → ℤ)
    (x₀ : Fin 2 → ℝ) :
    volMoment (regularCutCellVolume 1 hh i) ![1, 0] x₀ =
      (((i 0 : ℝ) + 1 / 2) * h - x₀ 0) * h ^ 2 := by
  rw [volMoment_def, regularCutCellVolume_region]
  have hfn : (fun x : Fin 2 → ℝ ↦ shiftedMonomial x₀ ![1, 0] x) =
      fun x : Fin 2 → ℝ ↦ x 0 - x₀ 0 := by
    funext x
    simp [shiftedMonomial_def, multiPow_def, Fin.prod_univ_two]
  rw [hfn, integral_regularCell_2D hh i (fun s _ ↦ s - x₀ 0) (continuous_fst.sub continuous_const)]
  have hinner : ∀ s : ℝ, (∫ _ in ((i 1 : ℝ) * h)..(((i 1 : ℝ) + 1) * h), s - x₀ 0) =
      h * (s - x₀ 0) := fun s ↦ by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (f := fun s : ℝ ↦ s) (g := fun _ ↦ x₀ 0)
      continuous_id.continuousOn.intervalIntegrable
      continuous_const.continuousOn.intervalIntegrable,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma volMoment_regularCutCell2D_coord1 {h : ℝ} (hh : 0 < h) (i : Fin 2 → ℤ)
    (x₀ : Fin 2 → ℝ) :
    volMoment (regularCutCellVolume 1 hh i) ![0, 1] x₀ =
      (((i 1 : ℝ) + 1 / 2) * h - x₀ 1) * h ^ 2 := by
  rw [volMoment_def, regularCutCellVolume_region]
  have hfn : (fun x : Fin 2 → ℝ ↦ shiftedMonomial x₀ ![0, 1] x) =
      fun x : Fin 2 → ℝ ↦ x 1 - x₀ 1 := by
    funext x
    simp [shiftedMonomial_def, multiPow_def, Fin.prod_univ_two]
  rw [hfn, integral_regularCell_2D hh i (fun _ t ↦ t - x₀ 1) (continuous_snd.sub continuous_const),
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_sub (f := fun t : ℝ ↦ t) (g := fun _ ↦ x₀ 1)
      continuous_id.continuousOn.intervalIntegrable
      continuous_const.continuousOn.intervalIntegrable,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- **Concrete 2D three-cell non-degenerate witness ($D = 2, P = 2$)**: on the three regular cells
$\mathcal{V}_0 = [0, h]^2$, $\mathcal{V}_1 = [h, 2h] \times [0, h]$, and
$\mathcal{V}_2 = [0, h] \times [h, 2h]$ ($h > 0$) with expansion center
$\boldsymbol{x}_0 = \mathrm{gridUpperFaceCenter}\,h\,0\,0 = (h, h/2)$, the moment matrix $A$ is
square $3 \times 3$ and invertible (`Function.Injective A.mulVec`), the weight matrix $W$ is
positive definite and invertible, and the flux stencil solves $A^T s = F$ and reproduces exact
normal fluxes for all linear polynomials. -/
theorem regularThreeCell2D_momentMatrix_mulVec_injective {h : ℝ} (hh : 0 < h) :
    let cellIdx : Fin 3 → Fin 2 → ℤ := ![ ![0, 0], ![1, 0], ![0, 1] ]
    let vols : Fin 3 → CutCellVolume 2 := fun k ↦ regularCutCellVolume 1 hh (cellIdx k)
    let dirFaces : Empty → BoundaryFace 2 := Empty.elim
    let neuFaces : Empty → BoundaryFace 2 := Empty.elim
    let x₀ : Fin 2 → ℝ := gridUpperFaceCenter h 0 0
    let A := momentMatrix (P := 2) vols dirFaces neuFaces x₀
    let W := stencilWeightMatrix h x₀ (Sum.elim (fun k ↦ cellCenter h (cellIdx k))
      (Sum.elim Empty.elim Empty.elim))
    let f := gridUpperBoundaryFace 1 h 0 0
    let F : MultiIndexLt 2 2 → ℝ := fluxMomentVec f x₀
    Function.Injective A.mulVec ∧ W.PosDef ∧ Aᵀ *ᵥ fluxStencil W A F = F ∧
      (∀ c : MultiIndexLt 2 2 → ℝ,
        fluxStencil W A F ⬝ᵥ exactPotentialRhsVec vols dirFaces neuFaces (polyInterp x₀ c) =
          f.normalFlux (gradVec (polyInterp x₀ c))) := by
  intro cellIdx vols dirFaces neuFaces x₀ A W f F
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh.ne'
  have hx₀0 : x₀ 0 = h := by simp [x₀, gridUpperFaceCenter_def]
  have hx₀1 : x₀ 1 = h / 2 := by
    simp [x₀, gridUpperFaceCenter_def, cellCenter_apply]
    ring
  have hvol_eq : ∀ k : Fin 3, volMoment (vols k) 0 x₀ = h ^ 2 := fun k ↦ by
    simp [vols, volMoment_zero, regularCutCellVolume_vol hh]
  have hA_col0 : ∀ k : Fin 3, A (Sum.inl k) (multiIndex2D2Equiv.symm 0) = 1 := fun k ↦ by
    have hp : (multiIndex2D2Equiv.symm 0).1 = 0 := by ext j; fin_cases j <;> rfl
    simp only [A, momentMatrix_inl, volMomentRow_apply, hp, volMoment_zero,
      regularCutCellVolume_vol hh, vols]
    exact div_self hh2
  have hA0_col1 : A (Sum.inl 0) (multiIndex2D2Equiv.symm 1) = -h / 2 := by
    have hp : (multiIndex2D2Equiv.symm 1).1 = ![1, 0] := rfl
    simp only [A, momentMatrix_inl, volMomentRow_apply, hp, hvol_eq 0, vols]
    rw [volMoment_regularCutCell2D_coord0 hh]
    simp only [cellIdx, Matrix.cons_val_zero, Int.cast_zero, zero_add, hx₀0]
    field_simp [hh2]
    ring
  have hA1_col1 : A (Sum.inl 1) (multiIndex2D2Equiv.symm 1) = h / 2 := by
    have hp : (multiIndex2D2Equiv.symm 1).1 = ![1, 0] := rfl
    simp only [A, momentMatrix_inl, volMomentRow_apply, hp, hvol_eq 1, vols]
    rw [volMoment_regularCutCell2D_coord0 hh]
    simp only [cellIdx, Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_one, hx₀0]
    field_simp [hh2]
    ring
  have hA2_col1 : A (Sum.inl 2) (multiIndex2D2Equiv.symm 1) = -h / 2 := by
    have hp : (multiIndex2D2Equiv.symm 1).1 = ![1, 0] := rfl
    simp only [A, momentMatrix_inl, volMomentRow_apply, hp, hvol_eq 2, vols]
    rw [volMoment_regularCutCell2D_coord0 hh]
    simp only [cellIdx, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Matrix.cons_val_zero, Int.cast_zero, zero_add, hx₀0]
    field_simp [hh2]
    ring
  have hA0_col2 : A (Sum.inl 0) (multiIndex2D2Equiv.symm 2) = 0 := by
    have hp : (multiIndex2D2Equiv.symm 2).1 = ![0, 1] := rfl
    simp only [A, momentMatrix_inl, volMomentRow_apply, hp, hvol_eq 0, vols]
    rw [volMoment_regularCutCell2D_coord1 hh]
    simp only [cellIdx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Int.cast_zero, zero_add, hx₀1]
    ring
  have hA1_col2 : A (Sum.inl 1) (multiIndex2D2Equiv.symm 2) = 0 := by
    have hp : (multiIndex2D2Equiv.symm 2).1 = ![0, 1] := rfl
    simp only [A, momentMatrix_inl, volMomentRow_apply, hp, hvol_eq 1, vols]
    rw [volMoment_regularCutCell2D_coord1 hh]
    have hidx : cellIdx 1 1 = 0 := rfl
    rw [hidx, Int.cast_zero, zero_add, hx₀1]
    ring
  have hA2_col2 : A (Sum.inl 2) (multiIndex2D2Equiv.symm 2) = h := by
    have hp : (multiIndex2D2Equiv.symm 2).1 = ![0, 1] := rfl
    simp only [A, momentMatrix_inl, volMomentRow_apply, hp, hvol_eq 2, vols]
    rw [volMoment_regularCutCell2D_coord1 hh]
    have hidx : cellIdx 2 1 = 1 := rfl
    rw [hidx, Int.cast_one, hx₀1]
    field_simp [hh2]
    ring
  have hA_inj : Function.Injective A.mulVec := by
    intro c₁ c₂ hceq
    have hsum : ∀ (v : Fin 3) (c : MultiIndexLt 2 2 → ℝ),
        (A *ᵥ c) (Sum.inl v) =
          A (Sum.inl v) (multiIndex2D2Equiv.symm 0) * c (multiIndex2D2Equiv.symm 0) +
          A (Sum.inl v) (multiIndex2D2Equiv.symm 1) * c (multiIndex2D2Equiv.symm 1) +
          A (Sum.inl v) (multiIndex2D2Equiv.symm 2) * c (multiIndex2D2Equiv.symm 2) := by
      intro v c
      rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp multiIndex2D2Equiv.symm, Fin.sum_univ_three]
    have h0 := congrFun hceq (Sum.inl 0)
    have h1 := congrFun hceq (Sum.inl 1)
    have h2 := congrFun hceq (Sum.inl 2)
    rw [hsum 0 c₁, hsum 0 c₂, hA_col0 0, hA0_col1, hA0_col2] at h0
    rw [hsum 1 c₁, hsum 1 c₂, hA_col0 1, hA1_col1, hA1_col2] at h1
    rw [hsum 2 c₁, hsum 2 c₂, hA_col0 2, hA2_col1, hA2_col2] at h2
    have hdiff1 : h * c₁ (multiIndex2D2Equiv.symm 1) = h * c₂ (multiIndex2D2Equiv.symm 1) := by
      linarith
    have hc1 : c₁ (multiIndex2D2Equiv.symm 1) = c₂ (multiIndex2D2Equiv.symm 1) :=
      mul_left_cancel₀ hh.ne' hdiff1
    have hc0 : c₁ (multiIndex2D2Equiv.symm 0) = c₂ (multiIndex2D2Equiv.symm 0) := by linarith
    have hdiff2 : h * c₁ (multiIndex2D2Equiv.symm 2) = h * c₂ (multiIndex2D2Equiv.symm 2) := by
      linarith [hc0, hc1]
    have hc2 : c₁ (multiIndex2D2Equiv.symm 2) = c₂ (multiIndex2D2Equiv.symm 2) :=
      mul_left_cancel₀ hh.ne' hdiff2
    ext p
    have hp : p = multiIndex2D2Equiv.symm (multiIndex2D2Equiv p) :=
      (multiIndex2D2Equiv.symm_apply_apply p).symm
    rw [hp]
    have hfin : ∀ k : Fin 3, c₁ (multiIndex2D2Equiv.symm k) = c₂ (multiIndex2D2Equiv.symm k) := by
      intro k; fin_cases k <;> [exact hc0; exact hc1; exact hc2]
    exact hfin (multiIndex2D2Equiv p)
  have hW_pd : W.PosDef := stencilWeightMatrix_posDef h x₀ _
  have hvols_ne : ∀ v, (vols v).vol ≠ 0 := fun v ↦ by
    simp [vols, regularCutCellVolume_vol hh, hh2]
  have hdir_ne : ∀ fd : Empty, (dirFaces fd).area ≠ 0 := fun fd ↦ Empty.elim fd
  refine ⟨hA_inj, hW_pd, transpose_mulVec_fluxStencil hW_pd.isUnit hA_inj F, fun c ↦ ?_⟩
  exact fluxStencil_dotProduct_exactPotentialRhsVec_polyInterp neuFaces hvols_ne hdir_ne x₀
    hW_pd.isUnit hA_inj f c

/-- **Concrete curved 2D embedded-boundary cut-cell witness**: the subgraph region
$\{(x_0, x_1) \in [0, 1] \times [0, \frac{1}{2} + x_0(1 - x_0)]\}$ bounded above by the smooth
parabolic arc $\gamma(s) = \frac{1}{2} + s(1 - s)$ forms a genuine `CutCellVolume 2` satisfying
Gauss–Green flux balance with exact volume $\frac{2}{3} > 0$. -/
noncomputable def parabolicCutCell2D : CutCellVolume 2 :=
  curvedGraphCutCell2D (yB := 0) (zero_lt_one : (0 : ℝ) < 1)
    ((contDiff_const.add (contDiff_id.mul (contDiff_const.sub contDiff_id))) :
      ContDiff ℝ 1 (fun s : ℝ ↦ 1 / 2 + s * (1 - s)))
    (fun s hs ↦ by nlinarith [hs.1, hs.2])

/-- The curved embedded-boundary cut cell `parabolicCutCell2D` has exact volume $2/3$. -/
theorem parabolicCutCell2D_vol_eq : parabolicCutCell2D.vol = 2 / 3 := by
  rw [parabolicCutCell2D, curvedGraphCutCell2D_vol_eq_integral]
  simp only [sub_zero]
  have hftc : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ t / 2 + t ^ 2 / 2 - t ^ 3 / 3) (1 / 2 + s * (1 - s)) s :=
    fun s _ ↦ by
      have h1 := ((hasDerivAt_id' s).div_const 2).add (((hasDerivAt_id' s).pow 2).div_const 2)
      have h2 := h1.sub (((hasDerivAt_id' s).pow 3).div_const 3)
      exact h2.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc
    ((continuous_const.add (continuous_id.mul
      (continuous_const.sub continuous_id))).intervalIntegrable 0 1)]
  norm_num

end ConcreteWitnesses

end Papers.arxiv_1411_4283
