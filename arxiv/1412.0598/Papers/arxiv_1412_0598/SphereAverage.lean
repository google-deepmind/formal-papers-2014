module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saidakhmat N. Lakaev, Maslina Darus, Said
   T. Dustov, "Threshold phenomenon for a family of the Generalized Generalized Friedrichs
   models with the perturbation of rank one", arXiv:1412.0598 (v1),
   https://arxiv.org/abs/1412.0598v1. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_1412_0598.CriticalPointAndMorse
public import Papers.arxiv_1412_0598.RadialIntegrals
public import TauCeti.Analysis.Complex.ParameterSeries
public import TauCeti.MeasureTheory.Constructions.HaarToSphere

import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Analytic.Complexification.Basic
import TauCeti.Analysis.Analytic.ContinuousMap
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.PowerSeries.FourierCoeff

/-!
# Spherical Averages and Pizzetti Series Coefficients

This module establishes spherical integration over $S^2 \subset \mathbb{R}^3$, antipodal
symmetry, the spherical surface area $4\pi$, the $L^1_{\mathrm{loc}}$ radial singularity bound
$\int_{B(0, \gamma)} \|y\|^{-2} dy < \infty$, and the real-analytic Pizzetti expansion Eq. (2.9)
together with the regular sum $F_{\mathrm{reg}}(u, \zeta)$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1412_0598.sphereAvg`: spherical surface integral of
  $\varphi^2(\psi_{\mathrm{Lift}}(u, r\nu)) \det D_y\psi_{\mathrm{Lift}}(u, r\nu)$ over
  $S^2 \subset \mathbb{R}^3$.
* `Papers.arxiv_1412_0598.toSphere_real_univ_E3`,
  `Papers.arxiv_1412_0598.integral_toSphere_neg`: unit sphere surface area $4\pi$ and antipodal
  invariance.
* `Papers.arxiv_1412_0598.lintegral_ball_inv_norm_sq_lt_top`: finiteness of
  $\int_{B(0, \gamma)} B \|y\|^{-2} dy$ in $\mathbb{R}^3$.
* `Papers.arxiv_1412_0598.exists_pizzetti_series_data`: analytic Pizzetti coefficients $\tau_n$,
  uniform convergence Eq. (2.9), exact $\tau_0(u)$ formula with $4\pi$, and jointly
  real-analytic regular sum $F_{\mathrm{reg}}(u, \zeta)$.

## Source correspondence

* `arXiv:1412.0598v1`, `LDD_JMAA.tex`, Section 2, Lemma 2.4 (lines 668–699,
  Eqs. (2.9)–(2.10)).

## Formalization notes

Eq. (2.10) and Lemma 2.8 (`LDD_JMAA.tex` lines 684, 820) omit the
unit sphere area factor $4\pi$ in $\tau_0(p)$ and write $J(\mathbf{q}_0(p))$ in place of
$\det D_y\psi(0, p)$; `exists_pizzetti_series_data` establishes the exact formula with $4\pi$ and
$\det D_y\psi_{\mathrm{Lift}}(u, 0)$.
See `Papers/arxiv_1412_0598/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_1412_0598

open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ContDiff Manifold ENNReal NNReal InnerProductSpace

/-! ### Unit sphere measure, antipodal symmetry, and spherical average -/

/-- Spherical surface integral over the unit sphere $S^2 \subset \mathbb{R}^3$ appearing in
Eq. (2.9) (label: `iii`):
$\int_{S^2} \varphi^2(\mathrm{torusCoverE}(\psi_{\mathrm{Lift}}(u, r\nu)))
\det D_y\psi_{\mathrm{Lift}}(u, r\nu) \, d\sigma(\nu)$. -/
def sphereAvg (φ : Torus3 → ℝ) (ψLift : E3 × E3 → E3) (u : E3) (r : ℝ) : ℝ :=
  ∫ ν : Metric.sphere (0 : E3) 1,
    (φ (torusCoverE (ψLift (u, r • ν.1)))) ^ 2 *
      (fderiv ℝ (fun y' ↦ ψLift (u, y')) (r • ν.1)).toLinearMap.det
    ∂(volume : Measure E3).toSphere

theorem sphereAvg_def (φ : Torus3 → ℝ) (ψLift : E3 × E3 → E3) (u : E3) (r : ℝ) :
    sphereAvg φ ψLift u r =
      ∫ ν : Metric.sphere (0 : E3) 1,
        (φ (torusCoverE (ψLift (u, r • ν.1)))) ^ 2 *
          (fderiv ℝ (fun y' ↦ ψLift (u, y')) (r • ν.1)).toLinearMap.det
        ∂(volume : Measure E3).toSphere := by
  rfl

/-- Total surface area of the unit sphere $S^2 \subset \mathbb{R}^3$ with respect to
`(volume : Measure E3).toSphere` is $4\pi$. -/
theorem toSphere_real_univ_E3 :
    (volume : Measure E3).toSphere.real Set.univ = 4 * Real.pi := by
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
  have hvol : (volume : Measure E3) (Metric.ball 0 1) = ENNReal.ofReal (Real.pi * 4 / 3) := by
    simp [EuclideanSpace.volume_ball_fin_three]
  rw [Measure.real, hvol, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Antipodal invariance of integration against `(volume : Measure E3).toSphere`. -/
theorem integral_toSphere_neg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Metric.sphere (0 : E3) 1 → F) :
    (∫ ν : Metric.sphere (0 : E3) 1, f ⟨-ν.1, by simp⟩
        ∂(volume : Measure E3).toSphere) =
      ∫ ν : Metric.sphere (0 : E3) 1, f ν ∂(volume : Measure E3).toSphere := by
  let negMap : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometryEquiv.neg ℝ
  let g : Metric.sphere (0 : E3) 1 → Metric.sphere (0 : E3) 1 :=
    Subtype.map negMap fun _ hx ↦ by simpa using hx
  let e : Metric.sphere (0 : E3) 1 ≃ᵐ Metric.sphere (0 : E3) 1 :=
    { toFun := g
      invFun := g
      left_inv := fun ν ↦ Subtype.ext (neg_neg ν.1)
      right_inv := fun ν ↦ Subtype.ext (neg_neg ν.1)
      measurable_toFun := negMap.continuous.measurable.subtype_map fun _ hx ↦ by simpa using hx
      measurable_invFun := negMap.continuous.measurable.subtype_map fun _ hx ↦ by simpa using hx }
  have hmap_vol : (volume : Measure E3).map negMap = (volume : Measure E3) :=
    (Measure.measurePreserving_neg (volume : Measure E3)).map_eq
  have hmap_sph : (volume : Measure E3).toSphere.map e = (volume : Measure E3).toSphere := by
    have h := LinearIsometryEquiv.map_toSphere negMap (volume : Measure E3)
    rwa [hmap_vol] at h
  have hmp : MeasurePreserving e (volume : Measure E3).toSphere (volume : Measure E3).toSphere :=
    ⟨e.measurable, hmap_sph⟩
  have hint : (∫ ν : Metric.sphere (0 : E3) 1, f (e ν) ∂(volume : Measure E3).toSphere) =
      ∫ ν : Metric.sphere (0 : E3) 1, f ν ∂(volume : Measure E3).toSphere :=
    hmp.integral_comp' f
  rw [← hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ν ↦ ?_)
  rfl

/-- Finiteness of the inverse-square Lebesgue integral $\int_{B(0, \gamma)} B \|y\|^{-2} dy$ in
$\mathbb{R}^3$. -/
theorem lintegral_ball_inv_norm_sq_lt_top (γ B : ℝ) :
    (∫⁻ y in Metric.ball (0 : E3) γ, ENNReal.ofReal (B / ‖y‖ ^ 2) ∂volume) < ⊤ := by
  let H : E3 → ℝ≥0∞ := (Metric.ball (0 : E3) γ).indicator fun y ↦ ENNReal.ofReal (B / ‖y‖ ^ 2)
  have hH_meas : Measurable H :=
    Measurable.indicator
      (Measurable.ennreal_ofReal (measurable_const.div (continuous_norm.pow 2).measurable))
      Metric.isOpen_ball.measurableSet
  rw [← MeasureTheory.lintegral_indicator Metric.isOpen_ball.measurableSet,
    TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hH_meas]
  have hinner : ∀ ν : Metric.sphere (0 : E3) 1,
      (∫⁻ r : ℝ in Set.Ioi 0,
        ENNReal.ofReal (r ^ (Module.finrank ℝ E3 - 1)) * H (r • ν.1)) =
        ENNReal.ofReal B * ENNReal.ofReal γ := by
    intro ν
    have hcongr : (Set.Ioi (0 : ℝ)).indicator
          (fun r : ℝ ↦ ENNReal.ofReal (r ^ (Module.finrank ℝ E3 - 1)) * H (r • ν.1)) =
        (Set.Ioo 0 γ).indicator (fun _ ↦ ENNReal.ofReal B) := by
      ext r
      by_cases hoo : r ∈ Set.Ioo 0 γ
      · have hnorm : ‖r • ν.1‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hoo.1.le, norm_eq_of_mem_sphere ν, mul_one]
        have hmem : r • ν.1 ∈ Metric.ball (0 : E3) γ := by
          simpa [Metric.mem_ball, dist_zero_right, hnorm] using hoo.2
        have hfin : Module.finrank ℝ E3 - 1 = 2 := by simp
        rw [Set.indicator_of_mem (show r ∈ Set.Ioi 0 from hoo.1), Set.indicator_of_mem hoo]
        dsimp only [H]
        rw [Set.indicator_of_mem hmem, hfin, hnorm, ← ENNReal.ofReal_mul (sq_nonneg r),
          show r ^ 2 * (B / r ^ 2) = B by field_simp [hoo.1.ne']]
      · rw [Set.indicator_of_notMem hoo]
        by_cases hpos : r ∈ Set.Ioi 0
        · have hge : γ ≤ r := by
            by_contra hlt
            exact hoo ⟨hpos, not_le.mp hlt⟩
          have hnorm : ‖r • ν.1‖ = r := by
            rw [norm_smul, Real.norm_of_nonneg (Set.mem_Ioi.mp hpos).le, norm_eq_of_mem_sphere ν,
              mul_one]
          have hnmem : r • ν.1 ∉ Metric.ball (0 : E3) γ := by
            simpa [Metric.mem_ball, dist_zero_right, hnorm] using hge
          simp [H, Set.indicator_of_notMem hnmem]
        · rw [Set.indicator_of_notMem hpos]
    rw [← MeasureTheory.lintegral_indicator measurableSet_Ioi, hcongr,
      MeasureTheory.lintegral_indicator measurableSet_Ioo, MeasureTheory.setLIntegral_const,
      Real.volume_Ioo, sub_zero]
  simp_rw [hinner, lintegral_const]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    (MeasureTheory.measure_lt_top _ _)

/-! ### Private determinant, analyticity, and Fourier coefficient helpers -/

private def det3R (A : Fin 3 → Fin 3 → ℝ) : ℝ :=
  A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2 +
    A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0

private theorem analyticAt_det3R {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Fin 3 → Fin 3 → ℝ} {x : E}
    (hA : ∀ i j : Fin 3, AnalyticAt ℝ (fun y ↦ A y i j) x) :
    AnalyticAt ℝ (fun y ↦ det3R (A y)) x := by
  dsimp only [det3R]
  exact ((((((hA 0 0).mul (hA 1 1)).mul (hA 2 2)).sub
    (((hA 0 0).mul (hA 1 2)).mul (hA 2 1))).sub
    (((hA 0 1).mul (hA 1 0)).mul (hA 2 2))).add
    (((hA 0 1).mul (hA 1 2)).mul (hA 2 0))).add
    (((hA 0 2).mul (hA 1 0)).mul (hA 2 1)) |>.sub
    (((hA 0 2).mul (hA 1 1)).mul (hA 2 0))

private theorem det3R_eq_det_toMatrix (L : E3 →L[ℝ] E3) :
    det3R (fun i j ↦ L (euclidToFin3.symm (Pi.single j 1)) i) = L.toLinearMap.det := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hdet : L.toLinearMap.det = Matrix.det (LinearMap.toMatrix b b L.toLinearMap) :=
    (LinearMap.det_toMatrix b L.toLinearMap).symm
  rw [hdet, Matrix.det_fin_three]
  have hentry : ∀ i j : Fin 3,
      LinearMap.toMatrix b b L.toLinearMap i j = L (euclidToFin3.symm (Pi.single j 1)) i := by
    intro i j
    rw [LinearMap.toMatrix_apply]
    simp only [b, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe]
    have hbasis : EuclideanSpace.single j (1 : ℝ) = euclidToFin3.symm (Pi.single j 1) := by
      ext k; simp [PiLp.single_apply, Pi.single_apply]
    rw [hbasis]
  simp only [hentry, det3R]

private def evalCoordE3 (i j : Fin 3) : (E3 →L[ℝ] E3) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp
    (ContinuousLinearMap.apply ℝ E3 (euclidToFin3.symm (Pi.single j 1)))

private def projL3R : (Fin 3 ⊕ Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) where
  toFun q i := q (Sum.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun i ↦ continuous_apply (Sum.inl i)

private def projR3R : (Fin 3 ⊕ Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) where
  toFun q i := q (Sum.inr i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun i ↦ continuous_apply (Sum.inr i)

private def inlReal3CLM : (Fin 3 ⊕ Fin 3 → ℝ) →L[ℝ] E3 :=
  (euclidToFin3.symm : (Fin 3 → ℝ) →L[ℝ] E3).comp projL3R

private def inrReal3CLM : (Fin 3 ⊕ Fin 3 → ℝ) →L[ℝ] E3 :=
  (euclidToFin3.symm : (Fin 3 → ℝ) →L[ℝ] E3).comp projR3R

private def ofRealE3C : E3 →L[ℝ] (Fin 3 → ℂ) :=
  (ContinuousLinearMap.pi fun i ↦ Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)).comp
    (euclidToFin3 : E3 →L[ℝ] (Fin 3 → ℝ))

private lemma ofRealE3C_apply (x : E3) (i : Fin 3) : ofRealE3C x i = (x i : ℂ) := by
  simp [ofRealE3C]

private lemma norm_ofRealE3C_le (x : E3) : ‖ofRealE3C x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro i
  rw [ofRealE3C_apply, Complex.norm_real]
  exact PiLp.norm_apply_le x i

private def sumElim3C : (Fin 3 → ℂ) × (Fin 3 → ℂ) →L[ℂ] (Fin 3 ⊕ Fin 3 → ℂ) where
  toFun p := Sum.elim p.1 p.2
  map_add' _ _ := by ext k; cases k <;> rfl
  map_smul' _ _ := by ext k; cases k <;> rfl
  cont := continuous_pi fun k ↦ by
    cases k with
    | inl i => exact (continuous_apply i).comp continuous_fst
    | inr i => exact (continuous_apply i).comp continuous_snd

private def sphereIntegralCLM : C(Metric.sphere (0 : E3) 1, ℂ) →L[ℂ] ℂ :=
  let σ : Measure (Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ ν, f ν ∂σ
      map_add' := fun f g ↦
        integral_add
          (integrableOn_univ.mp (f.continuous.continuousOn.integrableOn_compact isCompact_univ))
          (integrableOn_univ.mp (g.continuous.continuousOn.integrableOn_compact isCompact_univ))
      map_smul' := fun c f ↦ integral_smul c f }
    (σ.real Set.univ) fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      simpa only [mul_comm (σ.real Set.univ) ‖f‖] using
        norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun ν ↦ f.norm_coe_le_norm ν)

private def fin4ToProd3C : (Fin 4 → ℂ) ≃L[ℂ] ((Fin 3 → ℂ) × ℂ) where
  toFun z := (Fin.tail z, z 0)
  invFun p := Fin.cons p.2 p.1
  left_inv z := Fin.cons_self_tail z
  right_inv p := by ext i <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := (continuous_pi fun i ↦ continuous_apply i.succ).prodMk (continuous_apply 0)
  continuous_invFun := continuous_pi fun i ↦ Fin.cases continuous_snd
    (fun j ↦ (continuous_apply j).comp continuous_fst) i

private def incSph (ν : Metric.sphere (0 : E3) 1) (i : Fin 3) : ℂ := (ν.1 i : ℂ)

private lemma continuous_incSph : Continuous incSph :=
  continuous_pi fun i ↦ Complex.continuous_ofReal.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp continuous_subtype_val)

private lemma norm_incSph_le (ν : Metric.sphere (0 : E3) 1) : ‖incSph ν‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  simpa [incSph, Complex.norm_real, Real.norm_eq_abs, norm_eq_of_mem_sphere ν] using
    (PiLp.norm_apply_le ν.1 i).trans_eq (norm_eq_of_mem_sphere ν)

private theorem contDiffAt_chartDensityPhiSq_E3 (φ : Torus3 → ℝ)
    (hφ : ContMDiff torusModel 𝓘(ℝ) ω φ) {uBase : E3} {r_m γ_m : ℝ} {ψLift : E3 × E3 → E3}
    (hψ_an : AnalyticOnNhd ℝ ψLift (Metric.ball uBase r_m ×ˢ Metric.ball 0 γ_m))
    (uy : E3 × E3) (huy : uy ∈ Metric.ball uBase r_m ×ˢ Metric.ball (0 : E3) γ_m) :
    ContDiffAt ℝ ω (fun p : E3 × E3 ↦ (φ (torusCoverE (ψLift p))) ^ 2) uy := by
  have hφ_at : AnalyticAt ℝ (φ ∘ torusCoverE) (ψLift uy) :=
    contMDiffAt_comp_torusCoverE_iff.mpr (hφ (torusCoverE (ψLift uy)))
  exact (hφ_at.contDiffAt.comp uy (hψ_an uy huy).contDiffAt).pow 2

private theorem contDiffAt_chartDensityDet_E3 {uBase : E3} {r_m γ_m : ℝ} {ψLift : E3 × E3 → E3}
    (hψ_an : AnalyticOnNhd ℝ ψLift (Metric.ball uBase r_m ×ˢ Metric.ball 0 γ_m))
    (uy : E3 × E3) (huy : uy ∈ Metric.ball uBase r_m ×ˢ Metric.ball (0 : E3) γ_m) :
    ContDiffAt ℝ ω (fun p : E3 × E3 ↦
      (fderiv ℝ (fun y' ↦ ψLift (p.1, y')) p.2).toLinearMap.det) uy := by
  have hD : ContDiffAt ℝ ω (fun p : E3 × E3 ↦
      fderiv ℝ (fun y' ↦ ψLift (p.1, y')) p.2) uy := by
    refine ContDiffAt.fderiv (n := ω) (f := fun (p : E3 × E3) (y' : E3) ↦ ψLift (p.1, y'))
      ?_ contDiffAt_snd (by simp)
    exact (hψ_an uy huy).contDiffAt.comp (uy, uy.2)
      ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  have hdet_an : AnalyticAt ℝ (fun p : E3 × E3 ↦
      det3R fun i j ↦ evalCoordE3 i j (fderiv ℝ (fun y' ↦ ψLift (p.1, y')) p.2)) uy :=
    analyticAt_det3R fun i j ↦ ((evalCoordE3 i j).contDiff.contDiffAt.comp uy hD).analyticAt
  exact (hdet_an.congr (Filter.Eventually.of_forall fun p ↦ det3R_eq_det_toMatrix _)).contDiffAt

private theorem analyticAt_chartDensityFin (φ : Torus3 → ℝ)
    (hφ : ContMDiff torusModel 𝓘(ℝ) ω φ) {uBase : E3} {r_m γ_m : ℝ} {ψLift : E3 × E3 → E3}
    (hψ_an : AnalyticOnNhd ℝ ψLift (Metric.ball uBase r_m ×ˢ Metric.ball 0 γ_m))
    (q : Fin 3 ⊕ Fin 3 → ℝ)
    (hq : inlReal3CLM q ∈ Metric.ball uBase r_m ∧ inrReal3CLM q ∈ Metric.ball (0 : E3) γ_m) :
    AnalyticAt ℝ (fun q' : Fin 3 ⊕ Fin 3 → ℝ ↦
      (φ (torusCoverE (ψLift (inlReal3CLM q', inrReal3CLM q')))) ^ 2 *
        (fderiv ℝ (fun y' ↦ ψLift (inlReal3CLM q', y'))
          (inrReal3CLM q')).toLinearMap.det) q := by
  have h1 := contDiffAt_chartDensityPhiSq_E3 φ hφ hψ_an (inlReal3CLM q, inrReal3CLM q) hq
  have h2 := contDiffAt_chartDensityDet_E3 hψ_an (inlReal3CLM q, inrReal3CLM q) hq
  have hpair : ContDiffAt ℝ ω
      (fun q' : Fin 3 ⊕ Fin 3 → ℝ ↦ (inlReal3CLM q', inrReal3CLM q')) q :=
    (inlReal3CLM.contDiff.prodMk inrReal3CLM.contDiff).contDiffAt
  exact ((h1.mul h2).comp q hpair).analyticAt

private theorem cauchyPowerSeries_coeff_odd_eq_zero {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf_cont : ContinuousOn f (Metric.sphere 0 R))
    (hf_even : ∀ z ∈ Metric.sphere (0 : ℂ) R, f (-z) = f z) (k : ℕ) :
    cauchyPowerSeries f 0 R (2 * k + 1) (fun _ ↦ 1) = 0 := by
  have h1 : cauchyPowerSeries f 0 R (2 * k + 1) (fun _ ↦ 1) =
      (cauchyPowerSeries f 0 R).coeff (2 * k + 1) := by
    rw [(cauchyPowerSeries f 0 R).apply_eq_pow_smul_coeff (n := 2 * k + 1) (z := 1),
      one_pow, one_smul]
  rw [h1, TauCeti.coeff_cauchyPowerSeries f 0 hR.ne']
  let g : ℝ → ℂ := fun θ ↦ circleMap 0 R θ ^ (-((2 * k + 1 : ℕ) : ℤ)) • f (circleMap 0 R θ)
  have hg_cont : Continuous g :=
    Continuous.smul ((continuous_circleMap 0 R).zpow₀ _ fun _ ↦ Or.inl (circleMap_ne_center hR.ne'))
      (hf_cont.comp_continuous (continuous_circleMap 0 R) fun θ ↦ circleMap_mem_sphere 0 hR.le θ)
  have hint : (∫ θ in (0 : ℝ)..2 * Real.pi, g θ) =
      (∫ θ in (0 : ℝ)..Real.pi, g θ) + (∫ θ in Real.pi..2 * Real.pi, g θ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 Real.pi)
      (hg_cont.intervalIntegrable Real.pi (2 * Real.pi))).symm
  have hshift : (∫ θ in Real.pi..2 * Real.pi, g θ) =
      ∫ θ in (0 : ℝ)..Real.pi, g (θ + Real.pi) := by
    rw [show (2 : ℝ) * Real.pi = Real.pi + Real.pi by ring]
    simp [intervalIntegral.integral_comp_add_right]
  have hneg : ∀ θ : ℝ, g (θ + Real.pi) = -g θ := fun θ ↦ by
    have hcm : circleMap 0 R (θ + Real.pi) = -circleMap 0 R θ := by
      simp only [circleMap, zero_add, Complex.ofReal_add, add_mul, Complex.exp_add,
        Complex.exp_pi_mul_I]
      ring
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    have hzpow : (-circleMap 0 R θ) ^ (-((2 * k + 1 : ℕ) : ℤ)) =
        -(circleMap 0 R θ ^ (-((2 * k + 1 : ℕ) : ℤ))) := by
      rw [zpow_neg, zpow_natCast, hodd.neg_pow, inv_neg, ← zpow_natCast, ← zpow_neg]
    dsimp only [g]
    rw [hcm, hzpow, hf_even _ (circleMap_mem_sphere 0 hR.le θ), neg_smul]
  rw [hint, hshift, intervalIntegral.integral_congr (fun θ _ ↦ hneg θ),
    intervalIntegral.integral_neg, add_neg_cancel, smul_zero]

private theorem cauchyPowerSeries_coeff_im_eq_zero {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf_star : ∀ z ∈ Metric.sphere (0 : ℂ) R, f (star z) = star (f z)) (n : ℕ) :
    (cauchyPowerSeries f 0 R n (fun _ ↦ 1)).im = 0 := by
  have h1 : cauchyPowerSeries f 0 R n (fun _ ↦ 1) = (cauchyPowerSeries f 0 R).coeff n := by
    rw [(cauchyPowerSeries f 0 R).apply_eq_pow_smul_coeff (n := n) (z := 1), one_pow, one_smul]
  rw [h1, TauCeti.coeff_cauchyPowerSeries f 0 hR.ne']
  let g : ℝ → ℂ := fun θ ↦ circleMap 0 R θ ^ (-(n : ℤ)) • f (circleMap 0 R θ)
  have hg_flip : ∀ θ : ℝ, g (2 * Real.pi - θ) = star (g θ) := fun θ ↦ by
    have hcm : circleMap 0 R (2 * Real.pi - θ) = star (circleMap 0 R θ) := by
      simp only [circleMap, zero_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat,
        sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, one_div, ← Complex.exp_neg]
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
        Complex.star_def, ← Complex.exp_conj]
      simp [Complex.conj_I]
    have hzp : (star (circleMap 0 R θ)) ^ (-(n : ℤ)) = star (circleMap 0 R θ ^ (-(n : ℤ))) :=
      (star_zpow₀ _ _).symm
    dsimp only [g]
    rw [hcm, hzp, hf_star _ (circleMap_mem_sphere 0 hR.le θ), smul_eq_mul, smul_eq_mul,
      star_mul, mul_comm]
  have hflip : (∫ θ in (0 : ℝ)..2 * Real.pi, g θ) =
      ∫ θ in (0 : ℝ)..2 * Real.pi, star (g θ) := by
    have hsub := intervalIntegral.integral_comp_sub_left g (2 * Real.pi) (a := 0) (b := 2 * Real.pi)
    simp only [sub_self, sub_zero] at hsub
    rw [← hsub]
    exact intervalIntegral.integral_congr fun θ _ ↦ hg_flip θ
  have hconj : star ((2 * Real.pi : ℂ)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, g θ) =
      (2 * Real.pi : ℂ)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, g θ := by
    have hstar_int : star (∫ θ in (0 : ℝ)..2 * Real.pi, g θ) =
        ∫ θ in (0 : ℝ)..2 * Real.pi, star (g θ) := by
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
        intervalIntegral.integral_of_le Real.two_pi_pos.le]
      exact (integral_conj (𝕜 := ℂ)).symm
    have hpi_conj : star ((2 * Real.pi : ℂ)⁻¹) = (2 * Real.pi : ℂ)⁻¹ := by
      rw [Complex.star_def, map_inv₀, map_mul, Complex.conj_ofReal, map_ofNat]
    change star ((2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, g θ) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, g θ
    rw [star_mul, mul_comm (star (∫ θ in (0 : ℝ)..2 * Real.pi, g θ)), hstar_int, hpi_conj,
      ← hflip]
  exact Complex.conj_eq_iff_im.mp hconj

private lemma sum_range_two_mul_of_odd_eq_zero {M : Type*} [AddCommMonoid M] (a : ℕ → M)
    (hodd : ∀ k : ℕ, a (2 * k + 1) = 0) (N : ℕ) :
    ∑ m ∈ Finset.range (2 * N), a m = ∑ k ∈ Finset.range N, a (2 * k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, hodd N, add_zero, Finset.sum_range_succ]

/-! ### Complexified spherical average, Pizzetti coefficients, and regular sum -/

private def sphereAvgC (HC : (Fin 3 ⊕ Fin 3 → ℂ) → ℂ) (uz : (Fin 3 → ℂ) × ℂ) : ℂ :=
  sphereIntegralCLM (ContinuousMap.mkD
    (fun ν : Metric.sphere (0 : E3) 1 ↦ HC (sumElim3C (uz.1, uz.2 • incSph ν))) 0)

private lemma mem_ball_complex_chart {a₀ : Fin 3 ⊕ Fin 3 → ℝ} {uBase : E3}
    {r_H R : ℝ} (hr_H : 0 < r_H) (hR_lt : R < r_H)
    (ha₀_l : ∀ i : Fin 3, (a₀ (Sum.inl i) : ℂ) = ofRealE3C uBase i)
    (ha₀_r : ∀ i : Fin 3, a₀ (Sum.inr i) = 0)
    {uℂ : Fin 3 → ℂ} (huℂ : uℂ ∈ Metric.ball (ofRealE3C uBase) (r_H / 2))
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) R) (ν : Metric.sphere (0 : E3) 1) :
    sumElim3C (uℂ, z • incSph ν) ∈ Metric.ball (fun k ↦ (a₀ k : ℂ)) r_H := by
  rw [Metric.mem_ball, dist_pi_lt_iff hr_H]
  rintro (i | i)
  · have hi := (dist_le_pi_dist uℂ (ofRealE3C uBase) i).trans_lt (Metric.mem_ball.mp huℂ)
    change dist (uℂ i) (a₀ (Sum.inl i) : ℂ) < r_H
    rw [ha₀_l i]
    exact hi.trans (half_lt_self hr_H)
  · have hnorm_z : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hnorm_v : ‖(z • incSph ν) i‖ ≤ R := by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul]
      have hi : ‖incSph ν i‖ ≤ 1 := (norm_le_pi_norm (incSph ν) i).trans (norm_incSph_le ν)
      exact (mul_le_of_le_one_right (norm_nonneg z) hi).trans hnorm_z
    change dist ((z • incSph ν) i) (a₀ (Sum.inr i) : ℂ) < r_H
    rw [ha₀_r i, Complex.ofReal_zero, dist_zero_right]
    exact hnorm_v.trans_lt hR_lt

private theorem analyticOnNhd_sphereAvgC {HC : (Fin 3 ⊕ Fin 3 → ℂ) → ℂ}
    {a₀ : Fin 3 ⊕ Fin 3 → ℝ} {uBase : E3} {r_H R : ℝ} (hr_H : 0 < r_H) (hR_lt : R < r_H)
    (ha₀_l : ∀ i : Fin 3, (a₀ (Sum.inl i) : ℂ) = ofRealE3C uBase i)
    (ha₀_r : ∀ i : Fin 3, a₀ (Sum.inr i) = 0)
    (hHC_an : AnalyticOnNhd ℂ HC (Metric.ball (fun k ↦ (a₀ k : ℂ)) r_H)) :
    AnalyticOnNhd ℂ (sphereAvgC HC)
      (Metric.ball (ofRealE3C uBase) (r_H / 2) ×ˢ Metric.closedBall 0 R) := by
  rintro ⟨uℂ, z⟩ ⟨huℂ, hz⟩
  have hF_an : ∀ ν : Metric.sphere (0 : E3) 1, AnalyticAt ℂ
      (fun uzw : ((Fin 3 → ℂ) × ℂ) × (Fin 3 → ℂ) ↦ HC (sumElim3C (uzw.1.1, uzw.1.2 • uzw.2)))
      ((uℂ, z), incSph ν) := fun ν ↦ by
    have h1 : AnalyticAt ℂ (fun p : ((Fin 3 → ℂ) × ℂ) × (Fin 3 → ℂ) ↦ p.1.1)
        ((uℂ, z), incSph ν) :=
      AnalyticAt.comp analyticAt_fst analyticAt_fst
    have h2 : AnalyticAt ℂ (fun p : ((Fin 3 → ℂ) × ℂ) × (Fin 3 → ℂ) ↦ p.1.2)
        ((uℂ, z), incSph ν) :=
      AnalyticAt.comp analyticAt_snd analyticAt_fst
    have harg : AnalyticAt ℂ
        (fun p : ((Fin 3 → ℂ) × ℂ) × (Fin 3 → ℂ) ↦ sumElim3C (p.1.1, p.1.2 • p.2))
        ((uℂ, z), incSph ν) :=
      (sumElim3C.analyticAt _).comp_of_eq (h1.prod (h2.smul analyticAt_snd)) rfl
    exact (hHC_an _ (mem_ball_complex_chart hr_H hR_lt ha₀_l ha₀_r huℂ hz ν)).comp_of_eq harg rfl
  exact (sphereIntegralCLM.analyticAt _).comp
    (TauCeti.analyticAt_mkD_of_analyticAt continuous_incSph hF_an)

private theorem sphereAvgC_eval {HC : (Fin 3 ⊕ Fin 3 → ℂ) → ℂ}
    {a₀ : Fin 3 ⊕ Fin 3 → ℝ} {uBase : E3} {r_H R : ℝ} (hr_H : 0 < r_H) (hR_lt : R < r_H)
    (ha₀_l : ∀ i : Fin 3, (a₀ (Sum.inl i) : ℂ) = ofRealE3C uBase i)
    (ha₀_r : ∀ i : Fin 3, a₀ (Sum.inr i) = 0)
    (hHC_an : AnalyticOnNhd ℂ HC (Metric.ball (fun k ↦ (a₀ k : ℂ)) r_H))
    {uℂ : Fin 3 → ℂ} (huℂ : uℂ ∈ Metric.ball (ofRealE3C uBase) (r_H / 2))
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) R) :
    sphereAvgC HC (uℂ, z) =
      ∫ ν : Metric.sphere (0 : E3) 1, HC (sumElim3C (uℂ, z • incSph ν))
        ∂(volume : Measure E3).toSphere := by
  have hcont : Continuous
      (fun ν : Metric.sphere (0 : E3) 1 ↦ HC (sumElim3C (uℂ, z • incSph ν))) :=
    hHC_an.continuousOn.comp_continuous
      (sumElim3C.continuous.comp
        (continuous_const.prodMk (Continuous.const_smul continuous_incSph z)))
      fun ν ↦ mem_ball_complex_chart hr_H hR_lt ha₀_l ha₀_r huℂ hz ν
  dsimp only [sphereAvgC]
  rw [ContinuousMap.mkD_of_continuous hcont]
  rfl

private theorem sphereAvgC_even {HC : (Fin 3 ⊕ Fin 3 → ℂ) → ℂ}
    {a₀ : Fin 3 ⊕ Fin 3 → ℝ} {uBase : E3} {r_H R : ℝ} (hr_H : 0 < r_H) (hR_lt : R < r_H)
    (ha₀_l : ∀ i : Fin 3, (a₀ (Sum.inl i) : ℂ) = ofRealE3C uBase i)
    (ha₀_r : ∀ i : Fin 3, a₀ (Sum.inr i) = 0)
    (hHC_an : AnalyticOnNhd ℂ HC (Metric.ball (fun k ↦ (a₀ k : ℂ)) r_H))
    {uℂ : Fin 3 → ℂ} (huℂ : uℂ ∈ Metric.ball (ofRealE3C uBase) (r_H / 2))
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) R) :
    sphereAvgC HC (uℂ, -z) = sphereAvgC HC (uℂ, z) := by
  have hnegz : -z ∈ Metric.closedBall (0 : ℂ) R := by simpa using hz
  rw [sphereAvgC_eval hr_H hR_lt ha₀_l ha₀_r hHC_an huℂ hnegz,
    sphereAvgC_eval hr_H hR_lt ha₀_l ha₀_r hHC_an huℂ hz]
  have hfn : ∀ ν : Metric.sphere (0 : E3) 1,
      HC (sumElim3C (uℂ, (-z) • incSph ν)) = HC (sumElim3C (uℂ, z • incSph ⟨-ν.1, by simp⟩)) :=
    fun ν ↦ by congr 2; ext (i | i) <;> simp [incSph]
  simp_rw [hfn]
  exact integral_toSphere_neg fun ν ↦ HC (sumElim3C (uℂ, z • incSph ν))

private theorem sphereAvgC_star {HC : (Fin 3 ⊕ Fin 3 → ℂ) → ℂ}
    {a₀ : Fin 3 ⊕ Fin 3 → ℝ} {uBase : E3} {r_H R : ℝ} (hr_H : 0 < r_H) (hR_lt : R < r_H)
    (ha₀_l : ∀ i : Fin 3, (a₀ (Sum.inl i) : ℂ) = ofRealE3C uBase i)
    (ha₀_r : ∀ i : Fin 3, a₀ (Sum.inr i) = 0)
    (hHC_an : AnalyticOnNhd ℂ HC (Metric.ball (fun k ↦ (a₀ k : ℂ)) r_H))
    (hHC_star : ∀ z : Fin 3 ⊕ Fin 3 → ℂ, HC (star z) = star (HC z))
    {u : E3} (hu : u ∈ Metric.ball uBase (r_H / 2))
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) R) :
    sphereAvgC HC (ofRealE3C u, star z) = star (sphereAvgC HC (ofRealE3C u, z)) := by
  have huC : ofRealE3C u ∈ Metric.ball (ofRealE3C uBase) (r_H / 2) := by
    rw [Metric.mem_ball, dist_eq_norm, ← map_sub]
    exact (norm_ofRealE3C_le (u - uBase)).trans_lt (Metric.mem_ball.mp hu)
  have hsz : star z ∈ Metric.closedBall (0 : ℂ) R := by simpa using hz
  rw [sphereAvgC_eval hr_H hR_lt ha₀_l ha₀_r hHC_an huC hsz,
    sphereAvgC_eval hr_H hR_lt ha₀_l ha₀_r hHC_an huC hz]
  have hfn : ∀ ν : Metric.sphere (0 : E3) 1,
      HC (sumElim3C (ofRealE3C u, star z • incSph ν)) =
        star (HC (sumElim3C (ofRealE3C u, z • incSph ν))) := fun ν ↦ by
    rw [← hHC_star]
    congr 1; ext (i | i)
    · simp [sumElim3C, ofRealE3C_apply]
    · simp [sumElim3C, incSph]
  simp_rw [hfn]
  exact integral_conj

private theorem sphereAvgC_real_eq {φ : Torus3 → ℝ} {ψLift : E3 × E3 → E3}
    {HC : (Fin 3 ⊕ Fin 3 → ℂ) → ℂ} {a₀ : Fin 3 ⊕ Fin 3 → ℝ} {uBase : E3} {r_H R r₀ : ℝ}
    (hr_H : 0 < r_H) (hR_pos : 0 < R) (hR_lt : R < r_H) (hr₀_h : r₀ ≤ r_H / 2)
    (ha₀_l : ∀ i : Fin 3, (a₀ (Sum.inl i) : ℂ) = ofRealE3C uBase i)
    (ha₀_r : ∀ i : Fin 3, a₀ (Sum.inr i) = 0)
    (ha₀_lR : inlReal3CLM a₀ = uBase)
    (hHC_an : AnalyticOnNhd ℂ HC (Metric.ball (fun k ↦ (a₀ k : ℂ)) r_H))
    (hHC_real : ∀ q ∈ Metric.ball a₀ r_H,
      (HC fun k ↦ (q k : ℂ)) =
        (((φ (torusCoverE (ψLift (inlReal3CLM q, inrReal3CLM q)))) ^ 2 *
          (fderiv ℝ (fun y' ↦ ψLift (inlReal3CLM q, y'))
            (inrReal3CLM q)).toLinearMap.det : ℝ) : ℂ))
    {u : E3} (hu : u ∈ Metric.ball uBase r₀) {r : ℝ} (hr : r ∈ Set.Icc (-R) R) :
    sphereAvgC HC (ofRealE3C u, (r : ℂ)) = (sphereAvg φ ψLift u r : ℂ) := by
  have hu_h : u ∈ Metric.ball uBase (r_H / 2) := Metric.ball_subset_ball hr₀_h hu
  have huC : ofRealE3C u ∈ Metric.ball (ofRealE3C uBase) (r_H / 2) := by
    rw [Metric.mem_ball, dist_eq_norm, ← map_sub]
    exact (norm_ofRealE3C_le (u - uBase)).trans_lt (Metric.mem_ball.mp hu_h)
  have hrC : (r : ℂ) ∈ Metric.closedBall (0 : ℂ) R := by
    simpa [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_le]
      using hr
  rw [sphereAvgC_eval hr_H hR_lt ha₀_l ha₀_r hHC_an huC hrC]
  have hfn : ∀ ν : Metric.sphere (0 : E3) 1,
      HC (sumElim3C (ofRealE3C u, (r : ℂ) • incSph ν)) =
        (((φ (torusCoverE (ψLift (u, r • ν.1)))) ^ 2 *
          (fderiv ℝ (fun y' ↦ ψLift (u, y')) (r • ν.1)).toLinearMap.det : ℝ) : ℂ) := fun ν ↦ by
    let x : Fin 3 ⊕ Fin 3 → ℝ := Sum.elim (euclidToFin3 u) (euclidToFin3 (r • ν.1))
    have hx_mem : x ∈ Metric.ball a₀ r_H := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr_H]
      rintro (i | i)
      · have hi := (PiLp.norm_apply_le (u - uBase) i).trans_lt (Metric.mem_ball.mp hu_h)
        have ha : a₀ (Sum.inl i) = uBase i := by
          have := congrFun (congrArg (fun z : E3 ↦ (z : Fin 3 → ℝ)) ha₀_lR) i
          simpa [inlReal3CLM, projL3R] using this
        simpa [x, ha, Real.dist_eq] using hi.trans (half_lt_self hr_H)
      · have hni : ‖ν.1‖ = 1 := norm_eq_of_mem_sphere ν
        have hri : |r * ν.1 i| ≤ R := by
          rw [abs_mul]
          have h1 := abs_le.mpr hr
          have h2 := (PiLp.norm_apply_le ν.1 i).trans_eq hni
          simpa [Real.norm_eq_abs] using mul_le_mul h1 h2 (abs_nonneg _) hR_pos.le
        simpa [x, ha₀_r i, Real.dist_eq] using hri.trans_lt hR_lt
    have hx_eq : sumElim3C (ofRealE3C u, (r : ℂ) • incSph ν) = fun k ↦ (x k : ℂ) := by
      ext (i | i) <;> simp [sumElim3C, x, ofRealE3C_apply, incSph]
    have hxl : inlReal3CLM x = u := by ext i; simp [inlReal3CLM, projL3R, x]
    have hxr : inrReal3CLM x = r • ν.1 := by ext i; simp [inrReal3CLM, projR3R, x]
    rw [hx_eq, hHC_real x hx_mem, hxl, hxr]
  simp_rw [hfn]
  rw [integral_complex_ofReal, sphereAvg_def]

private def tauC (HC : (Fin 3 ⊕ Fin 3 → ℂ) → ℂ) (R : ℝ) (n : ℕ) (uℂ : Fin 3 → ℂ) : ℂ :=
  cauchyPowerSeries (fun z ↦ sphereAvgC HC (uℂ, z)) 0 R (2 * n) (fun _ ↦ 1)

private def tauR (HC : (Fin 3 ⊕ Fin 3 → ℂ) → ℂ) (R : ℝ) (n : ℕ) (u : E3) : ℝ :=
  (tauC HC R n (ofRealE3C u)).re

private theorem norm_tauC_le {HC : (Fin 3 ⊕ Fin 3 → ℂ) → ℂ} {R M_τ : ℝ} (hR : 0 < R)
    {S : Set (Fin 3 → ℂ)}
    (hbd : ∀ uℂ ∈ S, ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖sphereAvgC HC (uℂ, z)‖ ≤ M_τ)
    {uℂ : Fin 3 → ℂ} (huℂ : uℂ ∈ S) (n : ℕ) :
    ‖tauC HC R n uℂ‖ ≤ M_τ * R⁻¹ ^ (2 * n) := by
  have hnorm := TauCeti.norm_cauchyPowerSeries_le_of_bound hR (hbd uℂ huℂ) (2 * n)
  have h1 : ‖(fun _ : Fin (2 * n) ↦ (1 : ℂ))‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro _; simp
  have happly :=
    (cauchyPowerSeries (fun z ↦ sphereAvgC HC (uℂ, z)) 0 R (2 * n)).le_opNorm_mul_pow_of_le h1
  rw [one_pow, mul_one] at happly
  exact happly.trans hnorm

private lemma analyticAt_update_fin4 (y : Fin 4 → ℂ) (i : Fin 4) (z₀ : ℂ) :
    AnalyticAt ℂ (fun z ↦ Function.update y i z) z₀ := by
  have heq :
      (fun z ↦ Function.update y i z) = fun z ↦ y + (z - y i) • Pi.single i (1 : ℂ) := by
    ext z j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [heq]
  exact analyticAt_const.add ((analyticAt_id.sub analyticAt_const).smul analyticAt_const)

private def F_reg_C (HC : (Fin 3 ⊕ Fin 3 → ℂ) → ℂ) (R γ₁ : ℝ) (uζ : (Fin 3 → ℂ) × ℂ) : ℂ :=
  ∑' n : ℕ, tauC HC R n uζ.1 * radialRegularPartC γ₁ (n + 1) uζ.2

private def F_reg_R (HC : (Fin 3 ⊕ Fin 3 → ℂ) → ℂ) (R γ₁ : ℝ) (uζ : E3 × ℝ) : ℝ :=
  (F_reg_C HC R γ₁ (ofRealE3C uζ.1, (uζ.2 : ℂ))).re

private theorem analyticOnNhd_F_reg_C {HC : (Fin 3 ⊕ Fin 3 → ℂ) → ℂ} {uBase : E3}
    {r_c r_H R γ₁ M_τ : ℝ} (hγ₁ : 0 < γ₁) (hγ₁_R : γ₁ < R) (hR_pos : 0 < R)
    (hr_c_le : r_c ≤ r_H / 2)
    (htau_an : ∀ n : ℕ, AnalyticOnNhd ℂ (tauC HC R n) (Metric.ball (ofRealE3C uBase) (r_H / 2)))
    (htau_bd : ∀ uℂ ∈ Metric.closedBall (ofRealE3C uBase) r_c,
      ∀ n : ℕ, ‖tauC HC R n uℂ‖ ≤ M_τ * R⁻¹ ^ (2 * n)) :
    AnalyticOnNhd ℂ (F_reg_C HC R γ₁)
      (Metric.ball (ofRealE3C uBase) r_c ×ˢ Metric.ball (0 : ℂ) (γ₁ ^ 2 / 2)) := by
  let M_reg : ℝ := 4 * M_τ * γ₁
  let ρ_ratio : ℝ := (γ₁ / R) ^ 2
  have hρ_nn : 0 ≤ ρ_ratio := sq_nonneg _
  have hρ_lt : ρ_ratio < 1 := by
    have hlt : γ₁ / R < 1 := (div_lt_one hR_pos).mpr hγ₁_R
    have hnn : 0 ≤ γ₁ / R := div_nonneg hγ₁.le hR_pos.le
    dsimp [ρ_ratio]; nlinarith
  have hterm_bd : ∀ uℂ ∈ Metric.closedBall (ofRealE3C uBase) r_c,
      ∀ ζ ∈ Metric.ball (0 : ℂ) (γ₁ ^ 2 / 2), ∀ n : ℕ,
      ‖tauC HC R n uℂ * radialRegularPartC γ₁ (n + 1) ζ‖ ≤ M_reg * ρ_ratio ^ n := by
    intro uℂ huℂ ζ hζ n
    have hζ_cb : ‖ζ‖ ≤ γ₁ ^ 2 / 2 :=
      (by simpa [Metric.mem_ball, dist_zero_right] using hζ : ‖ζ‖ < γ₁ ^ 2 / 2).le
    have hrad := norm_radialRegularPartC_le hγ₁ (Nat.le_add_left 1 n) hζ_cb
    have hexp : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
    rw [hexp, pow_succ] at hrad
    rw [norm_mul]
    calc ‖tauC HC R n uℂ‖ * ‖radialRegularPartC γ₁ (n + 1) ζ‖
        ≤ (M_τ * R⁻¹ ^ (2 * n)) * (4 * (γ₁ ^ (2 * n) * γ₁)) :=
          mul_le_mul (htau_bd uℂ huℂ n) hrad (norm_nonneg _)
            ((norm_nonneg _).trans (htau_bd uℂ huℂ n))
      _ = M_reg * ρ_ratio ^ n := by
          dsimp [M_reg, ρ_ratio]
          rw [← pow_mul, div_pow, div_eq_mul_inv, inv_pow]
          ring
  let U4 : Set (Fin 4 → ℂ) :=
    fin4ToProd3C ⁻¹' (Metric.ball (ofRealE3C uBase) r_c ×ˢ Metric.ball (0 : ℂ) (γ₁ ^ 2 / 2))
  have hU4_open : IsOpen U4 :=
    (Metric.isOpen_ball.prod Metric.isOpen_ball).preimage fin4ToProd3C.continuous
  let G : ℕ → (Fin 4 → ℂ) → ℂ := fun n x ↦
    tauC HC R n (fin4ToProd3C x).1 * radialRegularPartC γ₁ (n + 1) (fin4ToProd3C x).2
  have hG_an : ∀ n : ℕ, AnalyticOnNhd ℂ (G n) U4 := fun n x hx ↦ by
    have hx1 : (fin4ToProd3C x).1 ∈ Metric.ball (ofRealE3C uBase) (r_H / 2) :=
      Metric.ball_subset_ball hr_c_le hx.1
    have h1 : AnalyticAt ℂ (fun y ↦ tauC HC R n (fin4ToProd3C y).1) x :=
      (htau_an n _ hx1).comp_of_eq
        (((ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) ℂ).comp
          fin4ToProd3C.toContinuousLinearMap).analyticAt x) rfl
    have hx2 : (fin4ToProd3C x).2 ∈ Metric.ball (0 : ℂ) (γ₁ ^ 2) :=
      Metric.ball_subset_ball (by have := sq_pos_of_pos hγ₁; linarith) hx.2
    have h2 : AnalyticAt ℂ (fun y ↦ radialRegularPartC γ₁ (n + 1) (fin4ToProd3C y).2) x :=
      ((differentiableOn_radialRegularPartC hγ₁ (n + 1)).analyticOnNhd
        Metric.isOpen_ball _ hx2).comp_of_eq
        (((ContinuousLinearMap.snd ℂ (Fin 3 → ℂ) ℂ).comp
          fin4ToProd3C.toContinuousLinearMap).analyticAt x) rfl
    exact h1.mul h2
  have hG_cont : ContinuousOn (fun x ↦ ∑' n : ℕ, G n x) U4 :=
    continuousOn_tsum (fun n ↦ (hG_an n).continuousOn)
      ((summable_geometric_of_lt_one hρ_nn hρ_lt).mul_left M_reg)
      fun n x hx ↦ hterm_bd _ (Metric.ball_subset_closedBall hx.1) _ hx.2 n
  have hG_diff : ∀ y ∈ U4, ∀ i : Fin 4,
      DifferentiableAt ℂ (fun z ↦ ∑' n : ℕ, G n (Function.update y i z)) (y i) := by
    intro y hy i
    have hopen_s : IsOpen {z : ℂ | Function.update y i z ∈ U4} :=
      hU4_open.preimage (continuous_const.update i continuous_id)
    have hmem_s : y i ∈ {z : ℂ | Function.update y i z ∈ U4} := by simpa using hy
    obtain ⟨ε, hε, hball_s⟩ := Metric.isOpen_iff.mp hopen_s (y i) hmem_s
    have hd_slice : DifferentiableOn ℂ
        (fun z ↦ ∑' n : ℕ, G n (Function.update y i z)) (Metric.ball (y i) ε) :=
      Complex.differentiableOn_tsum_of_summable_norm
        ((summable_geometric_of_lt_one hρ_nn hρ_lt).mul_left M_reg)
        (fun n z hz ↦ ((hG_an n _ (hball_s hz)).comp
          (analyticAt_update_fin4 y i z)).differentiableAt.differentiableWithinAt)
        Metric.isOpen_ball
        fun n z hz ↦ hterm_bd _ (Metric.ball_subset_closedBall (hball_s hz).1) _
          (hball_s hz).2 n
    exact hd_slice.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))
  have hG_sum_an : AnalyticOnNhd ℂ (fun x ↦ ∑' n : ℕ, G n x) U4 :=
    hG_cont.analyticOnNhd_of_differentiableAt_update hU4_open hG_diff
  intro uζ huζ
  have hmem4 : fin4ToProd3C.symm uζ ∈ U4 := by simpa [U4] using huζ
  have hcomp := (hG_sum_an _ hmem4).comp_of_eq
    (fin4ToProd3C.symm.toContinuousLinearMap.analyticAt uζ) rfl
  exact hcomp.congr (Filter.Eventually.of_forall fun p ↦ by simp [G, F_reg_C])

private theorem analyticAt_re_comp_ofRealE3C {fC : (Fin 3 → ℂ) → ℂ} {u : E3}
    (hfC : AnalyticAt ℂ fC (ofRealE3C u)) :
    AnalyticAt ℝ (fun x : E3 ↦ (fC (ofRealE3C x)).re) u :=
  (Complex.reCLM.analyticAt _).comp_of_eq
    ((hfC.restrictScalars (𝕜 := ℝ)).comp_of_eq (ofRealE3C.analyticAt u) rfl) rfl

private theorem analyticAt_re_comp_ofRealProd {fC : (Fin 3 → ℂ) × ℂ → ℂ} {u : E3} {ζ : ℝ}
    (hfC : AnalyticAt ℂ fC (ofRealE3C u, (ζ : ℂ))) :
    AnalyticAt ℝ (fun p : E3 × ℝ ↦ (fC (ofRealE3C p.1, (p.2 : ℂ))).re) (u, ζ) := by
  let emb : E3 × ℝ →L[ℝ] (Fin 3 → ℂ) × ℂ := ofRealE3C.prodMap Complex.ofRealCLM
  exact (Complex.reCLM.analyticAt _).comp_of_eq
    ((hfC.restrictScalars (𝕜 := ℝ)).comp_of_eq (emb.analyticAt (u, ζ)) rfl) rfl

/-- Local real-analytic Pizzetti expansion Eq. (2.9) (label: `iii`, used in Eq. (2.10)
label: `x`) of `sphereAvg φ ψLift u r` and joint real-analyticity of the regular sum
$F_{\mathrm{reg}}(u, \zeta)$ around `uBase : E3`. -/
theorem exists_pizzetti_series_data {φ : Torus3 → ℝ}
    (hφ_an : ContMDiff torusModel 𝓘(ℝ) ω φ) {w : Torus3 × Torus3 → ℝ} {uBase : E3}
    {r_m γ_m : ℝ} (hr_m : 0 < r_m) (hγ_m : 0 < γ_m) {ψLift : E3 × E3 → E3}
    (hψ_an : AnalyticOnNhd ℝ ψLift (Metric.ball uBase r_m ×ˢ Metric.ball 0 γ_m))
    (hψ_0 : ∀ u ∈ Metric.ball uBase r_m,
      torusCoverE (ψLift (u, 0)) = canonicalMaxPoint w (torusCoverE u)) :
    ∃ r_c > 0, ∃ γ > 0, ∃ R > γ, ∃ M_τ > 0,
      ∃ (τ : ℕ → E3 → ℝ) (F_reg : E3 × ℝ → ℝ),
      r_c ≤ r_m ∧ γ < γ_m ∧
      AnalyticOnNhd ℝ F_reg (Metric.ball uBase r_c ×ˢ Metric.ball 0 (γ ^ 2 / 2)) ∧
      (∀ n : ℕ, AnalyticOnNhd ℝ (τ n) (Metric.ball uBase r_c)) ∧
      (∀ u ∈ Metric.ball uBase r_c, ∀ n : ℕ, |τ n u| ≤ M_τ * R⁻¹ ^ (2 * n)) ∧
      (∀ u ∈ Metric.ball uBase r_c,
        τ 0 u = (4 * Real.pi) * (φ (canonicalMaxPoint w (torusCoverE u))) ^ 2 *
          (fderiv ℝ (fun y' ↦ ψLift (u, y')) 0).toLinearMap.det) ∧
      (∀ u ∈ Metric.ball uBase r_c,
        TendstoUniformlyOn (fun N r ↦ ∑ n ∈ Finset.range N, τ n u * r ^ (2 * n))
          (sphereAvg φ ψLift u) atTop (Set.Icc 0 γ) ∧
        ∀ r ∈ Set.Icc (-γ) γ, HasSum (fun n ↦ τ n u * r ^ (2 * n)) (sphereAvg φ ψLift u r)) ∧
      (∀ u ∈ Metric.ball uBase r_c,
        ∀ ζ ∈ Metric.ball (0 : ℝ) (γ ^ 2 / 2),
        Summable (fun n ↦ τ n u * radialRegularPart γ (n + 1) ζ) ∧
        F_reg (u, ζ) = ∑' n : ℕ, τ n u * radialRegularPart γ (n + 1) ζ) ∧
      (∀ u ∈ Metric.ball uBase r_c,
        F_reg (u, 0) = ∑' n : ℕ, τ n u * (γ ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ))) := by
  let a₀ : Fin 3 ⊕ Fin 3 → ℝ := Sum.elim (euclidToFin3 uBase) 0
  have ha₀_l : inlReal3CLM a₀ = uBase := by ext i; simp [inlReal3CLM, projL3R, a₀]
  have ha₀_r : inrReal3CLM a₀ = 0 := by ext i; simp [inrReal3CLM, projR3R, a₀]
  have ha₀_lC : ∀ i : Fin 3, (a₀ (Sum.inl i) : ℂ) = ofRealE3C uBase i := fun i ↦ by
    simp [a₀, ofRealE3C_apply]
  have ha₀_r0 : ∀ i : Fin 3, a₀ (Sum.inr i) = 0 := fun _ ↦ rfl
  have hH_at := analyticAt_chartDensityFin φ hφ_an hψ_an a₀
    ⟨ha₀_l ▸ Metric.mem_ball_self hr_m, ha₀_r ▸ Metric.mem_ball_self hγ_m⟩
  obtain ⟨r_H, hr_H_pos, HC, hHC_an, hHC_real, hHC_star⟩ := hH_at.exists_complexification
  let R : ℝ := min (r_H / 2) (γ_m / 2)
  have hR_pos : 0 < R := lt_min (half_pos hr_H_pos) (half_pos hγ_m)
  have hR_lt : R < r_H := (min_le_left _ _).trans_lt (half_lt_self hr_H_pos)
  let γ₁ : ℝ := R / 2
  have hγ₁_pos : 0 < γ₁ := half_pos hR_pos
  have hγ₁_R : γ₁ < R := half_lt_self hR_pos
  have hγ₁_m : γ₁ < γ_m := by have h1 : R ≤ γ_m / 2 := min_le_right _ _; dsimp [γ₁]; linarith
  let r_c : ℝ := min r_m (r_H / 4)
  have hr_c_pos : 0 < r_c := lt_min hr_m (by positivity)
  have hr_c_m : r_c ≤ r_m := min_le_left _ _
  have hr_c_4 : r_c ≤ r_H / 4 := min_le_right _ _
  have hr_c_2 : r_c ≤ r_H / 2 := hr_c_4.trans (by linarith)
  have hsphereAvgC_an := analyticOnNhd_sphereAvgC hr_H_pos hR_lt ha₀_lC ha₀_r0 hHC_an
  let τC := tauC HC R
  let τ := tauR HC R
  have hτC_an : ∀ n : ℕ, AnalyticOnNhd ℂ (τC n) (Metric.ball (ofRealE3C uBase) (r_H / 2)) :=
    fun n ↦ TauCeti.analyticOnNhd_cauchyPowerSeries_apply_one hR_pos
      (hsphereAvgC_an.mono (Set.prod_mono Subset.rfl Metric.sphere_subset_closedBall)) (2 * n)
  have hτ_an : ∀ n : ℕ, AnalyticOnNhd ℝ (τ n) (Metric.ball uBase r_c) := fun n u hu ↦ by
    have huC : ofRealE3C u ∈ Metric.ball (ofRealE3C uBase) (r_H / 2) := by
      rw [Metric.mem_ball, dist_eq_norm, ← map_sub]
      exact (norm_ofRealE3C_le (u - uBase)).trans_lt
        (Metric.mem_ball.mp (Metric.ball_subset_ball hr_c_2 hu))
    exact analyticAt_re_comp_ofRealE3C (hτC_an n (ofRealE3C u) huC)
  let S_c : Set (Fin 3 → ℂ) := Metric.closedBall (ofRealE3C uBase) r_c
  have hS_sub : S_c ⊆ Metric.ball (ofRealE3C uBase) (r_H / 2) :=
    Metric.closedBall_subset_ball (hr_c_4.trans_lt (by linarith))
  obtain ⟨M₀, hM₀⟩ :=
    ((isCompact_closedBall _ _).prod (isCompact_sphere _ _)).exists_bound_of_continuousOn
      (hsphereAvgC_an.continuousOn.mono (Set.prod_mono hS_sub Metric.sphere_subset_closedBall))
  let M_τ : ℝ := max M₀ 1
  have hM_τ_pos : 0 < M_τ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hτC_bd : ∀ uℂ ∈ S_c, ∀ n : ℕ, ‖τC n uℂ‖ ≤ M_τ * R⁻¹ ^ (2 * n) :=
    fun uℂ huℂ n ↦ norm_tauC_le hR_pos
      (fun w' hw' z hz ↦ (hM₀ (w', z) ⟨hw', hz⟩).trans (le_max_left _ _)) huℂ n
  have hτ_bd : ∀ u ∈ Metric.ball uBase r_c, ∀ n : ℕ, |τ n u| ≤ M_τ * R⁻¹ ^ (2 * n) := by
    intro u hu n
    have huS : ofRealE3C u ∈ S_c := by
      rw [Metric.mem_closedBall, dist_eq_norm, ← map_sub]
      exact (norm_ofRealE3C_le (u - uBase)).trans (Metric.mem_ball.mp hu).le
    exact (Complex.abs_re_le_norm _).trans (hτC_bd (ofRealE3C u) huS n)
  have hτC_real : ∀ u ∈ Metric.ball uBase r_c, ∀ n : ℕ, (τ n u : ℂ) = τC n (ofRealE3C u) := by
    intro u hu n
    have hu_h : u ∈ Metric.ball uBase (r_H / 2) := Metric.ball_subset_ball hr_c_2 hu
    have him : (τC n (ofRealE3C u)).im = 0 :=
      cauchyPowerSeries_coeff_im_eq_zero hR_pos (fun z hz ↦ sphereAvgC_star hr_H_pos hR_lt
        ha₀_lC ha₀_r0 hHC_an hHC_star hu_h (Metric.sphere_subset_closedBall hz)) (2 * n)
    exact Complex.ext rfl (by simp [τ, τC, him])
  have hτ0 : ∀ u ∈ Metric.ball uBase r_c,
      τ 0 u = (4 * Real.pi) * (φ (canonicalMaxPoint w (torusCoverE u))) ^ 2 *
        (fderiv ℝ (fun y' ↦ ψLift (u, y')) 0).toLinearMap.det := by
    intro u hu
    have huC : ofRealE3C u ∈ Metric.ball (ofRealE3C uBase) (r_H / 2) := by
      rw [Metric.mem_ball, dist_eq_norm, ← map_sub]
      exact (norm_ofRealE3C_le (u - uBase)).trans_lt
        (Metric.mem_ball.mp (Metric.ball_subset_ball hr_c_2 hu))
    have hd : DifferentiableOn ℂ (fun z ↦ sphereAvgC HC (ofRealE3C u, z))
        (Metric.closedBall (0 : ℂ) R) := fun z hz ↦
      ((hsphereAvgC_an (ofRealE3C u, z) ⟨huC, hz⟩).comp
        (analyticAt_const.prod analyticAt_id)).differentiableAt.differentiableWithinAt
    have hs := hasSum_cauchyPowerSeries_integral (w := (0 : ℂ))
      ((hd.continuousOn.mono Metric.sphere_subset_closedBall).circleIntegrable hR_pos.le)
      (by simp [hR_pos])
    have hcauchy : (2 * ↑Real.pi * Complex.I : ℂ)⁻¹ •
        ∮ z in C(0, R), (z - (0 + (0 : ℂ)))⁻¹ • sphereAvgC HC (ofRealE3C u, z) =
        sphereAvgC HC (ofRealE3C u, 0) := by
      simpa using (hd.mono Metric.closure_ball_subset_closedBall).diffContOnCl
        |>.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (Metric.mem_ball_self hR_pos)
    rw [hcauchy] at hs
    have hts : cauchyPowerSeries (fun z ↦ sphereAvgC HC (ofRealE3C u, z)) 0 R 0 (fun _ ↦ 0) =
        sphereAvgC HC (ofRealE3C u, 0) := by
      have hts' := hs.tsum_eq
      rw [tsum_eq_single 0 fun m hm ↦ by
        rw [(cauchyPowerSeries _ 0 R).apply_eq_pow_smul_coeff, zero_pow hm, zero_smul]] at hts'
      exact hts'
    have h0_eq : τC 0 (ofRealE3C u) = sphereAvgC HC (ofRealE3C u, 0) := by
      dsimp only [τC, tauC]
      rw [Nat.mul_zero, ← hts]
      exact congrArg _ (Subsingleton.elim _ _)
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨neg_nonpos.mpr hR_pos.le, hR_pos.le⟩
    have hre_0 := congrArg Complex.re (h0_eq.trans (sphereAvgC_real_eq hr_H_pos hR_pos hR_lt hr_c_2
      ha₀_lC ha₀_r0 ha₀_l hHC_an hHC_real hu h0_mem))
    change τ 0 u = sphereAvg φ ψLift u 0 at hre_0
    rw [hre_0, sphereAvg_def]
    have hconst : ∀ ν : Metric.sphere (0 : E3) 1,
        (φ (torusCoverE (ψLift (u, (0 : ℝ) • ν.1)))) ^ 2 *
          (fderiv ℝ (fun y' ↦ ψLift (u, y')) ((0 : ℝ) • ν.1)).toLinearMap.det =
        (φ (canonicalMaxPoint w (torusCoverE u))) ^ 2 *
          (fderiv ℝ (fun y' ↦ ψLift (u, y')) 0).toLinearMap.det := fun ν ↦ by
      rw [zero_smul, hψ_0 u (Metric.ball_subset_ball hr_c_m hu)]
    simp_rw [hconst]
    rw [integral_const, smul_eq_mul, toSphere_real_univ_E3]
    ring
  have hseries_sph : ∀ u ∈ Metric.ball uBase r_c,
      TendstoUniformlyOn (fun N r ↦ ∑ n ∈ Finset.range N, τ n u * r ^ (2 * n))
        (sphereAvg φ ψLift u) atTop (Set.Icc 0 γ₁) ∧
      ∀ r ∈ Set.Icc (-γ₁) γ₁, HasSum (fun n ↦ τ n u * r ^ (2 * n)) (sphereAvg φ ψLift u r) := by
    intro u hu
    have huC : ofRealE3C u ∈ Metric.ball (ofRealE3C uBase) (r_H / 2) := by
      rw [Metric.mem_ball, dist_eq_norm, ← map_sub]
      exact (norm_ofRealE3C_le (u - uBase)).trans_lt
        (Metric.mem_ball.mp (Metric.ball_subset_ball hr_c_2 hu))
    have hunif_c := isCompact_singleton.tendstoUniformlyOn_cauchyPowerSeries_of_analyticOnNhd
      (f := sphereAvgC HC) (c := (0 : ℂ)) (S := {ofRealE3C u}) hγ₁_R
      (hsphereAvgC_an.mono (Set.prod_mono (Set.singleton_subset_iff.mpr huC) Subset.rfl))
    have hodd : ∀ k : ℕ, ∀ z : ℂ,
        cauchyPowerSeries (fun z' ↦ sphereAvgC HC (ofRealE3C u, z')) 0 R (2 * k + 1) (fun _ ↦ z) =
          0 := fun k z ↦ by
      rw [(cauchyPowerSeries _ 0 R).apply_eq_pow_smul_coeff]
      have hcont : ContinuousOn (fun z' ↦ sphereAvgC HC (ofRealE3C u, z')) (Metric.sphere 0 R) :=
        hsphereAvgC_an.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun z' hz' ↦ ⟨huC, Metric.sphere_subset_closedBall hz'⟩
      have hev : ∀ z' ∈ Metric.sphere (0 : ℂ) R,
          sphereAvgC HC (ofRealE3C u, -z') = sphereAvgC HC (ofRealE3C u, z') := fun z' hz' ↦
        sphereAvgC_even hr_H_pos hR_lt ha₀_lC ha₀_r0 hHC_an huC
          (Metric.sphere_subset_closedBall hz')
      have hc0 := cauchyPowerSeries_coeff_odd_eq_zero hR_pos hcont hev k
      rw [(cauchyPowerSeries _ 0 R).apply_eq_pow_smul_coeff, one_pow, one_smul] at hc0
      rw [hc0, smul_zero]
    have heven_term : ∀ n : ℕ, ∀ r : ℝ,
        (cauchyPowerSeries (fun z' ↦ sphereAvgC HC (ofRealE3C u, z')) 0 R (2 * n)
          (fun _ ↦ (r : ℂ))).re = τ n u * r ^ (2 * n) := fun n r ↦ by
      rw [(cauchyPowerSeries _ 0 R).apply_eq_pow_smul_coeff]
      have hcoeff :
          (cauchyPowerSeries (fun z' ↦ sphereAvgC HC (ofRealE3C u, z')) 0 R).coeff (2 * n) =
            τC n (ofRealE3C u) := by
        dsimp only [τC, tauC]
        rw [(cauchyPowerSeries _ 0 R).apply_eq_pow_smul_coeff, one_pow, one_smul]
      rw [hcoeff, ← hτC_real u hu n, smul_eq_mul, mul_comm, ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have hunif_Icc : TendstoUniformlyOn
        (fun N r ↦ ∑ n ∈ Finset.range N, τ n u * r ^ (2 * n))
        (sphereAvg φ ψLift u) atTop (Set.Icc (-γ₁) γ₁) := by
      rw [Metric.tendstoUniformlyOn_iff] at hunif_c ⊢
      intro ε hε
      have htwo : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
      filter_upwards [htwo.eventually (hunif_c ε hε)] with N hN r hr
      have hr_R : r ∈ Set.Icc (-R) R := ⟨by linarith [hr.1, hγ₁_R], by linarith [hr.2, hγ₁_R]⟩
      have hrC : (r : ℂ) ∈ Metric.closedBall (0 : ℂ) γ₁ := by
        simpa [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_le]
          using hr
      have hbound := hN (ofRealE3C u, (r : ℂ)) ⟨rfl, hrC⟩
      have hsum_eq : (∑ n ∈ Finset.range N, τ n u * r ^ (2 * n)) =
          (∑ m ∈ Finset.range (2 * N),
            cauchyPowerSeries (fun z' ↦ sphereAvgC HC (ofRealE3C u, z')) 0 R m
              (fun _ ↦ (r : ℂ) - 0)).re := by
        rw [sub_zero, sum_range_two_mul_of_odd_eq_zero _ (fun k ↦ hodd k (r : ℂ)) N,
          Complex.re_sum]
        refine Finset.sum_congr rfl fun n _ ↦ (heven_term n r).symm
      rw [Real.dist_eq]
      rw [dist_eq_norm] at hbound
      have hdiff : sphereAvg φ ψLift u r - ∑ n ∈ Finset.range N, τ n u * r ^ (2 * n) =
          (sphereAvgC HC (ofRealE3C u, (r : ℂ)) - ∑ m ∈ Finset.range (2 * N),
            cauchyPowerSeries (fun z' ↦ sphereAvgC HC (ofRealE3C u, z')) 0 R m
              (fun _ ↦ (r : ℂ) - 0)).re := by
        rw [Complex.sub_re, sphereAvgC_real_eq hr_H_pos hR_pos hR_lt hr_c_2 ha₀_lC ha₀_r0 ha₀_l
          hHC_an hHC_real hu hr_R, Complex.ofReal_re, hsum_eq]
      rw [hdiff]
      exact (Complex.abs_re_le_norm _).trans_lt hbound
    refine ⟨hunif_Icc.mono (Set.Icc_subset_Icc (by linarith) le_rfl), fun r hr ↦ ?_⟩
    have hsumm : Summable fun n : ℕ ↦ τ n u * r ^ (2 * n) := by
      have hratio : (γ₁ / R) ^ 2 < 1 := by
        have hlt : γ₁ / R < 1 := (div_lt_one hR_pos).mpr hγ₁_R
        have hnn : 0 ≤ γ₁ / R := div_nonneg hγ₁_pos.le hR_pos.le
        nlinarith
      refine Summable.of_norm_bounded
        ((summable_geometric_of_lt_one (sq_nonneg _) hratio).mul_left M_τ) fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      calc |τ n u| * |r| ^ (2 * n)
          ≤ (M_τ * R⁻¹ ^ (2 * n)) * γ₁ ^ (2 * n) :=
            mul_le_mul (hτ_bd u hu n) (pow_le_pow_left₀ (abs_nonneg r) (abs_le.mpr hr) _)
              (pow_nonneg (abs_nonneg r) _) (by positivity)
        _ = M_τ * ((γ₁ / R) ^ 2) ^ n := by
            rw [mul_assoc, ← mul_pow, div_eq_mul_inv, mul_comm γ₁ R⁻¹, pow_mul]
    rw [hsumm.hasSum_iff_tendsto_nat]
    exact hunif_Icc.tendsto_at hr
  have hF_reg_C_an := analyticOnNhd_F_reg_C hγ₁_pos hγ₁_R hR_pos hr_c_2 hτC_an hτC_bd
  let F_reg := F_reg_R HC R γ₁
  have hF_reg_an : AnalyticOnNhd ℝ F_reg (Metric.ball uBase r_c ×ˢ Metric.ball 0 (γ₁ ^ 2 / 2)) := by
    rintro ⟨u, ζ⟩ ⟨hu, hζ⟩
    have huC : ofRealE3C u ∈ Metric.ball (ofRealE3C uBase) r_c := by
      rw [Metric.mem_ball, dist_eq_norm, ← map_sub]
      exact (norm_ofRealE3C_le (u - uBase)).trans_lt (dist_eq_norm u uBase ▸ Metric.mem_ball.mp hu)
    have hζC : (ζ : ℂ) ∈ Metric.ball (0 : ℂ) (γ₁ ^ 2 / 2) := by simpa using hζ
    exact analyticAt_re_comp_ofRealProd (hF_reg_C_an _ ⟨huC, hζC⟩)
  let ρ_ratio : ℝ := (γ₁ / R) ^ 2
  have hρ_ratio_nn : 0 ≤ ρ_ratio := sq_nonneg _
  have hρ_ratio_lt : ρ_ratio < 1 := by
    have hlt : γ₁ / R < 1 := (div_lt_one hR_pos).mpr hγ₁_R
    have hnn : 0 ≤ γ₁ / R := div_nonneg hγ₁_pos.le hR_pos.le
    dsimp [ρ_ratio]; nlinarith
  have hF_reg_series : ∀ u ∈ Metric.ball uBase r_c, ∀ ζ ∈ Metric.ball (0 : ℝ) (γ₁ ^ 2 / 2),
      Summable (fun n ↦ τ n u * radialRegularPart γ₁ (n + 1) ζ) ∧
      F_reg (u, ζ) = ∑' n : ℕ, τ n u * radialRegularPart γ₁ (n + 1) ζ := by
    intro u hu ζ hζ
    have hζ_abs : |ζ| < γ₁ ^ 2 := by
      have h1 : |ζ| < γ₁ ^ 2 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hζ
      linarith [sq_pos_of_pos hγ₁_pos]
    have huS : ofRealE3C u ∈ S_c := by
      rw [Metric.mem_closedBall, dist_eq_norm, ← map_sub]
      exact (norm_ofRealE3C_le (u - uBase)).trans (Metric.mem_ball.mp hu).le
    have hζC : (ζ : ℂ) ∈ Metric.ball (0 : ℂ) (γ₁ ^ 2 / 2) := by simpa using hζ
    have hsummC :
        Summable fun n : ℕ ↦ τC n (ofRealE3C u) * radialRegularPartC γ₁ (n + 1) (ζ : ℂ) :=
      Summable.of_norm_bounded ((summable_geometric_of_lt_one hρ_ratio_nn hρ_ratio_lt).mul_left
        (4 * M_τ * γ₁)) fun n ↦ by
        have hζ_cb : ‖(ζ : ℂ)‖ ≤ γ₁ ^ 2 / 2 :=
          (by simpa [Metric.mem_ball, dist_zero_right] using hζC : ‖(ζ : ℂ)‖ < γ₁ ^ 2 / 2).le
        have hrad := norm_radialRegularPartC_le hγ₁_pos (Nat.le_add_left 1 n) hζ_cb
        rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, pow_succ] at hrad
        rw [norm_mul]
        calc ‖τC n (ofRealE3C u)‖ * ‖radialRegularPartC γ₁ (n + 1) (ζ : ℂ)‖
            ≤ (M_τ * R⁻¹ ^ (2 * n)) * (4 * (γ₁ ^ (2 * n) * γ₁)) :=
              mul_le_mul (hτC_bd (ofRealE3C u) huS n) hrad (norm_nonneg _) (by positivity)
          _ = (4 * M_τ * γ₁) * ρ_ratio ^ n := by
              dsimp [ρ_ratio]
              rw [← pow_mul, show γ₁ / R = (2 : ℝ)⁻¹ by dsimp [γ₁]; field_simp [hR_pos.ne'],
                inv_pow]
              rw [show γ₁ ^ (2 * n) = (R / 2) ^ (2 * n) from rfl, div_pow, inv_pow]
              field_simp [hR_pos.ne']
    have hterm_eq : ∀ n : ℕ, τC n (ofRealE3C u) * radialRegularPartC γ₁ (n + 1) (ζ : ℂ) =
        ((τ n u * radialRegularPart γ₁ (n + 1) ζ : ℝ) : ℂ) := fun n ↦ by
      rw [← hτC_real u hu n, ← ofReal_radialRegularPart hγ₁_pos (n + 1) hζ_abs, Complex.ofReal_mul]
    have hsummR : Summable fun n : ℕ ↦ τ n u * radialRegularPart γ₁ (n + 1) ζ := by
      refine (Complex.reCLM.summable hsummC).congr fun n ↦ ?_
      rw [hterm_eq n, Complex.reCLM_apply, Complex.ofReal_re]
    refine ⟨hsummR, ?_⟩
    dsimp only [F_reg, F_reg_R, F_reg_C]
    change (Complex.reCLM (∑' n : ℕ, τC n (ofRealE3C u) * radialRegularPartC γ₁ (n + 1) (ζ : ℂ))) =
      ∑' n : ℕ, τ n u * radialRegularPart γ₁ (n + 1) ζ
    rw [Complex.reCLM.map_tsum hsummC]
    refine tsum_congr fun n ↦ ?_
    rw [hterm_eq n, Complex.reCLM_apply, Complex.ofReal_re]
  have hF_reg_zero : ∀ u ∈ Metric.ball uBase r_c,
      F_reg (u, 0) = ∑' n : ℕ, τ n u * (γ₁ ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ)) := by
    intro u hu
    rw [(hF_reg_series u hu 0 (Metric.mem_ball_self (by positivity))).2]
    refine tsum_congr fun n ↦ ?_
    rw [radialRegularPart_zero γ₁ (Nat.le_add_left 1 n), show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
  exact ⟨r_c, hr_c_pos, γ₁, hγ₁_pos, R, hγ₁_R, M_τ, hM_τ_pos, τ, F_reg,
    hr_c_m, hγ₁_m, hF_reg_an, hτ_an, hτ_bd, hτ0, hseries_sph, hF_reg_series, hF_reg_zero⟩

end Papers.arxiv_1412_0598

end
