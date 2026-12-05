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

public import Papers.arxiv_1412_0598.RadialBlending
public import Papers.arxiv_1412_0598.SpectrumAndDeterminant

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Analytic.Complexification.Neighborhood
import TauCeti.Analysis.Analytic.ContinuousMap
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Fixed-Boundary Outer Resolvent and Joint Analyticity

This module constructs the fixed-boundary decomposition of the resolvent integral $\Omega(p; z)$
away from the moving Morse chart neighborhood $U(\mathbf{q}_0(p))$ and proves joint
real-analyticity of the outer piece $\Omega_2(p, z)$ near $(p_*, M(p_*))$, proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_1412_0598.setIntegral_torusCoverE_morseBall`: change-of-variables formula on
  the local Morse ball $\mathrm{torusCoverE}(\psi_{\mathrm{Lift}}(u, B(0, \gamma)))$.
* `Papers.arxiv_1412_0598.exists_analytic_outer_resolvent`: splits $\Omega(p; z)$ into the
  local Morse-ball integral and an outer integral $\Omega_2(u, z)$ jointly real-analytic in
  $(u, z)$ on a neighborhood of $(u_*, M(p_*))$.

## Source correspondence

* `arXiv:1412.0598v1`, `LDD_JMAA.tex`, Section 2, Eq. (2.6) and the analyticity of
  $\Omega_2(p, z)$ at $z = M(p)$ in Lemma 2.4 (lines 630–644) and Lemma 2.8 (lines 833–840).
-/

public section

noncomputable section

namespace Papers.arxiv_1412_0598

open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ContDiff Manifold ENNReal NNReal InnerProductSpace

/-! ### Fundamental cube, annular compactum, and complement integration on `Torus3` -/

private def cubeBox (c : E3) : Set E3 :=
  {x : E3 | ∀ i : Fin 3, x i ∈ Set.Icc (c i - Real.pi) (c i - Real.pi + 2 * Real.pi)}

private def halfOpenBox (c : E3) : Set E3 :=
  {x : E3 | ∀ i : Fin 3, x i ∈ Set.Ioc (c i - Real.pi) (c i - Real.pi + 2 * Real.pi)}

private theorem isCompact_cubeBox (c : E3) : IsCompact (cubeBox c) := by
  have heq : cubeBox c =
      euclidToFin3 ⁻¹'
        Set.Icc (fun i ↦ c i - Real.pi) (fun i ↦ c i - Real.pi + 2 * Real.pi) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Icc, cubeBox, Set.mem_ofPred_eq, Pi.le_def,
      euclidToFin3_apply, forall_and]
  rw [heq]
  exact euclidToFin3.toHomeomorph.isClosedEmbedding.isCompact_preimage isCompact_Icc

private theorem ball_subset_halfOpenBox {c : E3} {r : ℝ} (hr : r ≤ Real.pi) :
    Metric.ball c r ⊆ halfOpenBox c := by
  intro x hx i
  have hpi : |x i - c i| < Real.pi :=
    ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - c) i :
      |x i - c i| ≤ ‖x - c‖).trans_lt hx).trans_le hr
  have h1 := abs_lt.mp hpi
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

private theorem halfOpenBox_subset_cubeBox (c : E3) : halfOpenBox c ⊆ cubeBox c :=
  fun _ hx i ↦ Set.Ioc_subset_Icc_self (hx i)

private theorem measurableSet_halfOpenBox (c : E3) : MeasurableSet (halfOpenBox c) := by
  have heq : halfOpenBox c =
      ⋂ i : Fin 3,
        {x : E3 | x i ∈ Set.Ioc (c i - Real.pi) (c i - Real.pi + 2 * Real.pi)} := by
    ext x; simp [halfOpenBox]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ioc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).measurable

private theorem eq_of_mem_cubeBox_and_ball_of_torusCoverE_eq {c x x' : E3}
    (hx : x ∈ cubeBox c) (hx' : x' ∈ Metric.ball c Real.pi)
    (heq : torusCoverE x = torusCoverE x') : x = x' := by
  ext i
  have hcoe : ((x i : ℝ) : AddCircle (2 * Real.pi)) = (x' i : AddCircle (2 * Real.pi)) := by
    simpa [torusCoverE_apply] using congrFun heq i
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hcoe.symm)
  have hmem := hx i
  have hpi1 : |x i - c i| ≤ Real.pi :=
    abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hpi2 : |x' i - c i| < Real.pi :=
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x' - c) i :
      |x' i - c i| ≤ ‖x' - c‖).trans_lt hx'
  have h2pi : |x i - x' i| < 2 * Real.pi := by
    calc |x i - x' i| = |(x i - c i) - (x' i - c i)| := by ring_nf
      _ ≤ |x i - c i| + |x' i - c i| := abs_sub _ _
      _ < Real.pi + Real.pi := add_lt_add_of_le_of_lt hpi1 hpi2
      _ = 2 * Real.pi := by ring
  have hsub : x i - x' i = k • (2 * Real.pi) := by linarith
  rw [hsub, zsmul_eq_mul, abs_mul, abs_of_pos Real.two_pi_pos] at h2pi
  have hk_real : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
  have hk_bd : (-1 : ℤ) < k ∧ k < 1 := by
    obtain ⟨hl, hr⟩ := abs_lt.mp hk_real
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩
  have hk0 : k = 0 := by omega
  simp only [hk0, zero_smul] at hsub
  linarith

private def halfOpenBoxEquiv (c : E3) : halfOpenBox c ≃ᵐ Torus3 where
  toFun x := torusCoverE x.1
  invFun q := ⟨euclidToFin3.symm fun i ↦
      (AddCircle.equivIoc (2 * Real.pi) (c i - Real.pi) (q i) : ℝ),
    fun i ↦ by
      rw [euclidToFin3_symm_apply]
      exact (AddCircle.equivIoc (2 * Real.pi) (c i - Real.pi) (q i)).2⟩
  left_inv x := by
    ext i
    simp only [euclidToFin3_symm_apply, torusCoverE_apply]
    exact AddCircle.equivIoc_coe_of_mem (x.2 i)
  right_inv q := by
    ext i
    simp only [torusCoverE_apply, euclidToFin3_symm_apply]
    exact AddCircle.coe_equivIoc
  measurable_toFun := (continuous_torusCoverE.comp continuous_subtype_val).measurable
  measurable_invFun := by
    refine Measurable.subtype_mk (euclidToFin3.symm.continuous.measurable.comp ?_)
    exact measurable_pi_iff.mpr fun i ↦ measurable_subtype_coe.comp
      ((AddCircle.measurableEquivIoc (2 * Real.pi) (c i - Real.pi)).measurable.comp
        (measurable_pi_apply i))

private theorem measurePreserving_euclidToFin3 :
    MeasurePreserving euclidToFin3 (volume : Measure E3) (volume : Measure (Fin 3 → ℝ)) := by
  rw [euclidToFin3_def]
  exact PiLp.volume_preserving_ofLp (Fin 3)

private theorem measurePreserving_halfOpenBoxEquiv (c : E3) :
    MeasurePreserving (halfOpenBoxEquiv c)
      ((volume : Measure E3).comap Subtype.val) (volume : Measure Torus3) := by
  refine ⟨(halfOpenBoxEquiv c).measurable, ?_⟩
  let S : Set (Fin 3 → ℝ) :=
    Set.univ.pi fun i ↦ Set.Ioc (c i - Real.pi) (c i - Real.pi + 2 * Real.pi)
  have hpre : euclidToFin3 ⁻¹' S = halfOpenBox c := by ext x; simp [S, halfOpenBox]
  have heq : (halfOpenBoxEquiv c : halfOpenBox c → Torus3) = torusCoverE ∘ Subtype.val := rfl
  have hmap1 : Measure.map (Subtype.val : halfOpenBox c → E3)
      ((volume : Measure E3).comap Subtype.val) =
      (volume : Measure E3).restrict (halfOpenBox c) :=
    map_comap_subtype_coe (measurableSet_halfOpenBox c) volume
  have hemb_lp : MeasurableEmbedding euclidToFin3 :=
    (Homeomorph.toMeasurableEquiv euclidToFin3.toHomeomorph).measurableEmbedding
  have hmp_res : MeasurePreserving euclidToFin3
      ((volume : Measure E3).restrict (halfOpenBox c))
      ((volume : Measure (Fin 3 → ℝ)).restrict S) := by
    rw [← hpre]
    exact measurePreserving_euclidToFin3.restrict_preimage_emb hemb_lp S
  have hmp_cov : MeasurePreserving torusCover
      ((volume : Measure (Fin 3 → ℝ)).restrict S) (volume : Measure Torus3) := by
    have hvol : (volume : Measure (Fin 3 → ℝ)).restrict S =
        Measure.pi fun i : Fin 3 ↦ (volume : Measure ℝ).restrict
          (Set.Ioc (c i - Real.pi) (c i - Real.pi + 2 * Real.pi)) := by
      rw [MeasureTheory.volume_pi]
      exact Measure.restrict_pi_pi (fun _ ↦ volume) _
    have hpi : MeasurePreserving (fun t : Fin 3 → ℝ ↦ fun i : Fin 3 ↦
          (t i : AddCircle (2 * Real.pi)))
        (Measure.pi fun i : Fin 3 ↦ (volume : Measure ℝ).restrict
          (Set.Ioc (c i - Real.pi) (c i - Real.pi + 2 * Real.pi)))
        (Measure.pi fun _ : Fin 3 ↦ (volume : Measure (AddCircle (2 * Real.pi)))) :=
      MeasureTheory.measurePreserving_pi _ _ fun i ↦
        AddCircle.measurePreserving_mk (2 * Real.pi) (c i - Real.pi)
    rw [hvol]
    convert hpi using 1
    ext t i
    exact torusCover_apply t i
  rw [heq, ← Measure.map_map continuous_torusCoverE.measurable measurable_subtype_coe, hmap1,
    torusCoverE_def, ← Measure.map_map ((contMDiff_torusCover 0).continuous).measurable
      euclidToFin3.continuous.measurable, hmp_res.map_eq, hmp_cov.map_eq]

private theorem halfOpenBox_diff_ae_eq_cubeBox_diff (c : E3) (W : Set E3) :
    (halfOpenBox c \ W : Set E3) =ᵐ[volume] (cubeBox c \ W : Set E3) := by
  let S_Ioc : Set (Fin 3 → ℝ) :=
    Set.univ.pi fun i ↦ Set.Ioc (c i - Real.pi) (c i - Real.pi + 2 * Real.pi)
  let S_Icc : Set (Fin 3 → ℝ) :=
    Set.Icc (fun i ↦ c i - Real.pi) (fun i ↦ c i - Real.pi + 2 * Real.pi)
  have hae_pi : S_Ioc =ᵐ[volume] S_Icc := by
    rw [MeasureTheory.volume_pi]
    exact MeasureTheory.Measure.univ_pi_Ioc_ae_eq_Icc
  have hdiff0 : (volume : Measure (Fin 3 → ℝ)) (S_Icc \ S_Ioc) = 0 :=
    (MeasureTheory.ae_eq_set.mp hae_pi).2
  have hmeas_d : MeasurableSet (S_Icc \ S_Ioc) :=
    measurableSet_Icc.diff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)
  have hpre_d : euclidToFin3 ⁻¹' (S_Icc \ S_Ioc) = cubeBox c \ halfOpenBox c := by
    ext x
    simp only [Set.mem_preimage, Set.mem_sdiff, S_Icc, S_Ioc, cubeBox, halfOpenBox,
      Set.mem_Icc, Set.mem_Ioc, Set.mem_univ_pi, Set.mem_ofPred_eq, Pi.le_def,
      euclidToFin3_apply, forall_and]
  have hbox0 : (volume : Measure E3) (cubeBox c \ halfOpenBox c) = 0 := by
    rw [← hpre_d, measurePreserving_euclidToFin3.measure_preimage hmeas_d.nullMeasurableSet]
    exact hdiff0
  rw [MeasureTheory.ae_eq_set]
  refine ⟨measure_mono_null (fun x hx ↦
      False.elim (hx.2 ⟨halfOpenBox_subset_cubeBox c hx.1.1, hx.1.2⟩)) measure_empty,
    measure_mono_null ?_ hbox0⟩
  rintro x ⟨⟨hxC, hxW⟩, hxnot⟩
  exact ⟨hxC, fun hxH ↦ hxnot ⟨hxH, hxW⟩⟩

private theorem setIntegral_compl_image_torusCoverE {c : E3} {W : Set E3}
    (hW : W ⊆ Metric.ball c Real.pi) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Torus3 → F) :
    ∫ q in (torusCoverE '' W)ᶜ, g q ∂volume =
      ∫ x in cubeBox c \ W, g (torusCoverE x) ∂volume := by
  have hWB : W ⊆ halfOpenBox c := hW.trans (ball_subset_halfOpenBox le_rfl)
  have himg_compl : (torusCoverE '' W)ᶜ =
      (halfOpenBoxEquiv c) '' (Subtype.val ⁻¹' (halfOpenBox c \ W)) := by
    have himgW : torusCoverE '' W = (halfOpenBoxEquiv c) '' (Subtype.val ⁻¹' W) := by
      ext q
      simp only [mem_image, mem_preimage, Subtype.exists, halfOpenBoxEquiv,
        MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      exact ⟨fun ⟨x, hxW, hxq⟩ ↦ ⟨x, hWB hxW, hxW, hxq⟩, fun ⟨x, _, hxW, hxq⟩ ↦ ⟨x, hxW, hxq⟩⟩
    rw [himgW]
    ext q
    constructor
    · intro hq
      obtain ⟨x, rfl⟩ := (halfOpenBoxEquiv c).surjective q
      exact ⟨x, ⟨x.2, fun hxW ↦ hq ⟨x, hxW, rfl⟩⟩, rfl⟩
    · rintro ⟨x, hxnot, rfl⟩ ⟨y, hyW, hyx⟩
      exact hxnot.2 (((halfOpenBoxEquiv c).injective hyx) ▸ hyW)
  have hemb := MeasurableEmbedding.subtype_coe (measurableSet_halfOpenBox c)
  have hmp_sub : MeasurePreserving (Subtype.val : halfOpenBox c → E3)
      ((volume : Measure E3).comap Subtype.val)
      ((volume : Measure E3).restrict (halfOpenBox c)) :=
    ⟨measurable_subtype_coe, map_comap_subtype_coe (measurableSet_halfOpenBox c) volume⟩
  have hrestrict_inter :
      ((volume : Measure E3).restrict (halfOpenBox c)).restrict (halfOpenBox c \ W) =
        (volume : Measure E3).restrict (cubeBox c \ W) := by
    rw [Measure.restrict_restrict_of_subset Set.sdiff_subset,
      Measure.restrict_congr_set (halfOpenBox_diff_ae_eq_cubeBox_diff c W)]
  rw [himg_compl, (measurePreserving_halfOpenBoxEquiv c).setIntegral_image_emb
    (halfOpenBoxEquiv c).measurableEmbedding g (Subtype.val ⁻¹' (halfOpenBox c \ W))]
  calc ∫ x in Subtype.val ⁻¹' (halfOpenBox c \ W), g (halfOpenBoxEquiv c x)
        ∂((volume : Measure E3).comap Subtype.val)
      = ∫ x in Subtype.val ⁻¹' (halfOpenBox c \ W), (g ∘ torusCoverE) x.1
          ∂((volume : Measure E3).comap Subtype.val) := rfl
    _ = ∫ x in halfOpenBox c \ W, (g ∘ torusCoverE) x
          ∂((volume : Measure E3).restrict (halfOpenBox c)) :=
        hmp_sub.setIntegral_preimage_emb hemb (g ∘ torusCoverE) (halfOpenBox c \ W)
    _ = ∫ x in cubeBox c \ W, g (torusCoverE x) ∂volume := by
        rw [hrestrict_inter]
        rfl

/-! ### Change-of-variables lemmas on local Morse balls and blending annuli -/

/-- Change of variables on a local Morse ball
$\mathrm{torusCoverE}(\psi_{\mathrm{Lift}}(u, B(0, \gamma)))$. -/
theorem setIntegral_torusCoverE_morseBall {ψ : E3 → E3} {v₀ : E3} {γ : ℝ}
    (hψ_ball : ψ '' Metric.ball 0 γ ⊆ Metric.ball v₀ Real.pi)
    (hψ_inj : Set.InjOn ψ (Metric.ball 0 γ))
    (hψ_diff : ∀ y ∈ Metric.ball (0 : E3) γ,
      HasFDerivAt ψ (fderiv ℝ ψ y) y ∧ 0 < (fderiv ℝ ψ y).toLinearMap.det)
    (g : Torus3 → ℝ) :
    ∫ s in torusCoverE '' (ψ '' Metric.ball 0 γ), g s ∂volume =
      ∫ y in Metric.ball (0 : E3) γ, (fderiv ℝ ψ y).toLinearMap.det * g (torusCoverE (ψ y)) := by
  rw [setIntegral_image_torusCoverE le_rfl hψ_ball g,
    MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      Metric.isOpen_ball.measurableSet (fun y hy ↦ (hψ_diff y hy).1.hasFDerivWithinAt) hψ_inj]
  refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y hy ↦ ?_
  rw [ContinuousLinearMap.det, abs_of_pos (hψ_diff y hy).2, smul_eq_mul]

private theorem setIntegral_torusCoverE_blendAnnulus {T : E3 → E3} {v₀ : E3} {γ₁ γ₃ : ℝ}
    (hT_ball : T '' (Metric.ball 0 γ₃ \ Metric.ball 0 γ₁) ⊆ Metric.ball v₀ Real.pi)
    (hT_inj : Set.InjOn T (Metric.ball 0 γ₃ \ Metric.ball 0 γ₁))
    (hT_diff : ∀ y ∈ Metric.ball (0 : E3) γ₃ \ Metric.ball (0 : E3) γ₁,
      HasFDerivAt T (fderiv ℝ T y) y ∧ 0 < (fderiv ℝ T y).toLinearMap.det)
    (g : Torus3 → ℝ) :
    ∫ s in torusCoverE '' (T '' (Metric.ball 0 γ₃ \ Metric.ball 0 γ₁)), g s ∂volume =
      ∫ y in Metric.closedBall (0 : E3) γ₃ \ Metric.ball 0 γ₁,
        (fderiv ℝ T y).toLinearMap.det * g (torusCoverE (T y)) := by
  rw [setIntegral_image_torusCoverE le_rfl hT_ball g,
    MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet)
      (fun y hy ↦ (hT_diff y hy).1.hasFDerivWithinAt) hT_inj]
  have hconv : ∫ y in Metric.ball (0 : E3) γ₃ \ Metric.ball 0 γ₁,
        |(fderiv ℝ T y).det| • g (torusCoverE (T y)) =
      ∫ y in Metric.ball (0 : E3) γ₃ \ Metric.ball 0 γ₁,
        (fderiv ℝ T y).toLinearMap.det * g (torusCoverE (T y)) := by
    refine setIntegral_congr_fun
      (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet) fun y hy ↦ ?_
    rw [ContinuousLinearMap.det, abs_of_pos (hT_diff y hy).2, smul_eq_mul]
  have hae_ann :
      (Metric.ball (0 : E3) γ₃ \ Metric.ball (0 : E3) γ₁) =ᵐ[volume]
        (Metric.closedBall (0 : E3) γ₃ \ Metric.ball (0 : E3) γ₁) := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨measure_mono_null (fun y hy ↦
        (hy.2 ⟨Metric.ball_subset_closedBall hy.1.1, hy.1.2⟩).elim) measure_empty,
      measure_mono_null ?_
        (MeasureTheory.Measure.addHaar_sphere (μ := (volume : Measure E3)) 0 γ₃)⟩
    rintro y ⟨⟨hy_cb, hy_nb1⟩, hy_not⟩
    have hy_nb3 : y ∉ Metric.ball (0 : E3) γ₃ := fun hy3 ↦ hy_not ⟨hy3, hy_nb1⟩
    rw [Metric.mem_closedBall] at hy_cb
    rw [Metric.mem_ball] at hy_nb3
    change y ∈ Metric.sphere (0 : E3) γ₃
    rw [Metric.mem_sphere]
    exact le_antisymm hy_cb (not_lt.mp hy_nb3)
  rw [hconv]
  change (∫ y, _ ∂((volume : Measure E3).restrict (Metric.ball 0 γ₃ \ Metric.ball 0 γ₁))) =
    ∫ y, _ ∂((volume : Measure E3).restrict (Metric.closedBall 0 γ₃ \ Metric.ball 0 γ₁))
  rw [Measure.restrict_congr_set hae_ann.symm]

/-! ### Complexified 3x3 determinant and analytic outer integrands -/

private def det3C (A : Fin 3 → Fin 3 → ℂ) : ℂ :=
  A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2 +
    A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0

private theorem analyticAt_det3C {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E → Fin 3 → Fin 3 → ℂ} {x : E} (hA : ∀ i j : Fin 3, AnalyticAt ℂ (fun y ↦ A y i j) x) :
    AnalyticAt ℂ (fun y ↦ det3C (A y)) x := by
  dsimp only [det3C]
  exact ((((((hA 0 0).mul (hA 1 1)).mul (hA 2 2)).sub
    (((hA 0 0).mul (hA 1 2)).mul (hA 2 1))).sub
    (((hA 0 1).mul (hA 1 0)).mul (hA 2 2))).add
    (((hA 0 1).mul (hA 1 2)).mul (hA 2 0))).add
    (((hA 0 2).mul (hA 1 0)).mul (hA 2 1)) |>.sub
    (((hA 0 2).mul (hA 1 1)).mul (hA 2 0))

private theorem det3C_eq_det_toMatrix (L : E3 →L[ℝ] E3) :
    det3C (fun i j ↦ (L (euclidToFin3.symm (Pi.single j 1)) i : ℂ)) =
      (L.toLinearMap.det : ℂ) := by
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
      ext k
      simp [PiLp.single_apply, Pi.single_apply]
    rw [hbasis]
  simp only [hentry, det3C, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]

private def sumElimC : (Fin 3 → ℂ) × (Fin 3 → ℂ) →L[ℂ] (Fin 3 ⊕ Fin 3 → ℂ) where
  toFun p := Sum.elim p.1 p.2
  map_add' _ _ := by ext k; cases k <;> rfl
  map_smul' _ _ := by ext k; cases k <;> rfl
  cont := continuous_pi fun k ↦ by
    cases k with
    | inl i => exact (continuous_apply i).comp continuous_fst
    | inr i => exact (continuous_apply i).comp continuous_snd

private def inlRealCLM : (Fin 3 ⊕ Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) where
  toFun q i := q (Sum.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun i ↦ continuous_apply (Sum.inl i)

private def inrRealCLM : (Fin 3 ⊕ Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) where
  toFun q i := q (Sum.inr i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun i ↦ continuous_apply (Sum.inr i)

private def ofRealPiCLM : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℂ) :=
  ContinuousLinearMap.pi fun i ↦ Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

private lemma ofRealPiCLM_apply (x : Fin 3 → ℝ) (i : Fin 3) :
    ofRealPiCLM x i = (x i : ℂ) :=
  rfl

private def ofRealE3CLM : E3 →L[ℝ] (Fin 3 → ℂ) :=
  ofRealPiCLM.comp (euclidToFin3 : E3 →L[ℝ] (Fin 3 → ℝ))

private lemma ofRealE3CLM_apply (x : E3) (i : Fin 3) :
    ofRealE3CLM x i = (x i : ℂ) := by
  simp [ofRealE3CLM, ofRealPiCLM]

private lemma continuous_realToC_subtype {S : Set E3} :
    Continuous (fun x : S ↦ ofRealE3CLM x.1) :=
  ofRealE3CLM.continuous.comp continuous_subtype_val

private def compactIntegralCLM {S : Set E3} (hSc : IsCompact S) : C(S, ℂ) →L[ℂ] ℂ :=
  have : CompactSpace S := isCompact_iff_compactSpace.mp hSc
  let μ : Measure S := (volume : Measure E3).comap Subtype.val
  have : IsFiniteMeasure μ := ⟨by
    rw [MeasurableEmbedding.comap_apply
        (MeasurableEmbedding.subtype_coe hSc.isClosed.measurableSet),
      Set.image_univ, Subtype.range_coe_subtype]
    exact hSc.measure_lt_top⟩
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ x : S, f x ∂μ
      map_add' := fun f g ↦ integral_add (f.integrable μ) (g.integrable μ)
      map_smul' := fun c f ↦ integral_smul c f }
    (μ.real Set.univ) fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      simpa only [mul_comm (μ.real Set.univ) ‖f‖] using
        norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x ↦ f.norm_coe_le_norm x)

private theorem compactIntegralCLM_eq_setIntegral_ofReal {S : Set E3} (hSc : IsCompact S)
    (F : S → ℂ) (g : E3 → ℝ) (hF : ∀ x : S, F x = (g x.1 : ℂ))
    (hg : Continuous (fun x : S ↦ g x.1)) :
    compactIntegralCLM hSc (ContinuousMap.mkD F 0) = ((∫ x in S, g x ∂volume : ℝ) : ℂ) := by
  have hF_cont : Continuous F := by
    rw [show F = fun x : S ↦ (g x.1 : ℂ) from funext hF]
    exact Complex.continuous_ofReal.comp hg
  change (∫ x : S, ContinuousMap.mkD F 0 x ∂((volume : Measure E3).comap Subtype.val)) = _
  rw [ContinuousMap.mkD_of_continuous hF_cont]
  change (∫ x : S, F x ∂((volume : Measure E3).comap Subtype.val)) = _
  rw [integral_congr_ae (Filter.Eventually.of_forall hF), integral_complex_ofReal,
    integral_subtype_comap hSc.isClosed.measurableSet]

private def complexOuterIntegrand (ΦC : (Fin 3 → ℂ) → ℂ) (WC : (Fin 3 ⊕ Fin 3 → ℂ) → ℂ)
    (arg : ((Fin 3 → ℂ) × ℂ) × (Fin 3 → ℂ)) : ℂ :=
  (ΦC arg.2) ^ 2 / (arg.1.2 - WC (sumElimC (arg.1.1, arg.2)))

private theorem analyticAt_complexOuterIntegrand {ΦC : (Fin 3 → ℂ) → ℂ}
    {WC : (Fin 3 ⊕ Fin 3 → ℂ) → ℂ} {Wφ : Set (Fin 3 → ℂ)} {Ww : Set (Fin 3 ⊕ Fin 3 → ℂ)}
    (hΦC : AnalyticOnNhd ℂ ΦC Wφ) (hWC : AnalyticOnNhd ℂ WC Ww)
    {a : (Fin 3 → ℂ) × ℂ} {x : Fin 3 → ℂ} (hxφ : x ∈ Wφ) (hxw : sumElimC (a.1, x) ∈ Ww)
    (hden : a.2 - WC (sumElimC (a.1, x)) ≠ 0) :
    AnalyticAt ℂ (complexOuterIntegrand ΦC WC) (a, x) := by
  have hΦ : AnalyticAt ℂ (fun p : ((Fin 3 → ℂ) × ℂ) × (Fin 3 → ℂ) ↦ ΦC p.2) (a, x) :=
    (hΦC x hxφ).comp analyticAt_snd
  have h11 : AnalyticAt ℂ (fun p : ((Fin 3 → ℂ) × ℂ) × (Fin 3 → ℂ) ↦ p.1.1) (a, x) :=
    AnalyticAt.comp analyticAt_fst analyticAt_fst
  have h12 : AnalyticAt ℂ (fun p : ((Fin 3 → ℂ) × ℂ) × (Fin 3 → ℂ) ↦ p.1.2) (a, x) :=
    AnalyticAt.comp analyticAt_snd analyticAt_fst
  have hW : AnalyticAt ℂ
      (fun p : ((Fin 3 → ℂ) × ℂ) × (Fin 3 → ℂ) ↦ WC (sumElimC (p.1.1, p.2))) (a, x) :=
    (hWC _ hxw).comp_of_eq ((sumElimC.analyticAt _).comp_of_eq (h11.prod analyticAt_snd) rfl) rfl
  exact (hΦ.pow 2).div (h12.sub hW) hden

private def complexAnnularIntegrand (ΦC : (Fin 3 → ℂ) → ℂ) (WC : (Fin 3 ⊕ Fin 3 → ℂ) → ℂ)
    (ΨC2 : (Fin 3 → ℂ) × (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Jψ : (Fin 3 → ℂ) × (Fin 3 → ℂ) → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ))
    (uBaseℂ : Fin 3 → ℂ) (arg : ((Fin 3 → ℂ) × ℂ) × ((Fin 3 → ℂ) × ℂ × (Fin 3 → ℂ))) : ℂ :=
  let uℂ := arg.1.1; let zℂ := arg.1.2
  let yℂ := arg.2.1; let cℂ := arg.2.2.1; let gℂ := arg.2.2.2
  let blendℂ := cℂ • ΨC2 (uℂ, yℂ) + (1 - cℂ) • ΨC2 (uBaseℂ, yℂ)
  let M_mat : Fin 3 → Fin 3 → ℂ := fun i j ↦
    cℂ * Jψ (uℂ, yℂ) (Pi.single j 1) i + (1 - cℂ) * Jψ (uBaseℂ, yℂ) (Pi.single j 1) i +
      gℂ j * (ΨC2 (uℂ, yℂ) i - ΨC2 (uBaseℂ, yℂ) i)
  (ΦC blendℂ) ^ 2 * det3C M_mat / (zℂ - WC (sumElimC (uℂ, blendℂ)))

private def evalCoordCLM (i j : Fin 3) : ((Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.apply ℂ (Fin 3 → ℂ) (Pi.single j 1))

private theorem analyticAt_complexAnnularIntegrand
    {ΦC : (Fin 3 → ℂ) → ℂ} {WC : (Fin 3 ⊕ Fin 3 → ℂ) → ℂ}
    {ΨC2 : (Fin 3 → ℂ) × (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {Jψ : (Fin 3 → ℂ) × (Fin 3 → ℂ) → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)}
    {Wφ : Set (Fin 3 → ℂ)} {Ww : Set (Fin 3 ⊕ Fin 3 → ℂ)}
    (hΦC : AnalyticOnNhd ℂ ΦC Wφ) (hWC : AnalyticOnNhd ℂ WC Ww)
    {uBaseℂ : Fin 3 → ℂ} {zℂ : ℂ} {yℂ : Fin 3 → ℂ} {cℂ : ℂ} {gℂ : Fin 3 → ℂ}
    (hΨ : AnalyticAt ℂ ΨC2 (uBaseℂ, yℂ)) (hJ : AnalyticAt ℂ Jψ (uBaseℂ, yℂ))
    (hmemφ : cℂ • ΨC2 (uBaseℂ, yℂ) + (1 - cℂ) • ΨC2 (uBaseℂ, yℂ) ∈ Wφ)
    (hmemw : sumElimC (uBaseℂ, cℂ • ΨC2 (uBaseℂ, yℂ) + (1 - cℂ) • ΨC2 (uBaseℂ, yℂ)) ∈ Ww)
    (hden : zℂ - WC (sumElimC (uBaseℂ,
      cℂ • ΨC2 (uBaseℂ, yℂ) + (1 - cℂ) • ΨC2 (uBaseℂ, yℂ))) ≠ 0) :
    AnalyticAt ℂ (complexAnnularIntegrand ΦC WC ΨC2 Jψ uBaseℂ)
      ((uBaseℂ, zℂ), (yℂ, cℂ, gℂ)) := by
  let pt := ((uBaseℂ, zℂ), (yℂ, cℂ, gℂ))
  have h11 : AnalyticAt ℂ
      (fun p : ((Fin 3 → ℂ) × ℂ) × ((Fin 3 → ℂ) × ℂ × (Fin 3 → ℂ)) ↦ p.1.1) pt :=
    AnalyticAt.comp analyticAt_fst analyticAt_fst
  have h12 : AnalyticAt ℂ
      (fun p : ((Fin 3 → ℂ) × ℂ) × ((Fin 3 → ℂ) × ℂ × (Fin 3 → ℂ)) ↦ p.1.2) pt :=
    AnalyticAt.comp analyticAt_snd analyticAt_fst
  have h21 : AnalyticAt ℂ
      (fun p : ((Fin 3 → ℂ) × ℂ) × ((Fin 3 → ℂ) × ℂ × (Fin 3 → ℂ)) ↦ p.2.1) pt :=
    AnalyticAt.comp analyticAt_fst analyticAt_snd
  have h221 : AnalyticAt ℂ
      (fun p : ((Fin 3 → ℂ) × ℂ) × ((Fin 3 → ℂ) × ℂ × (Fin 3 → ℂ)) ↦ p.2.2.1) pt :=
    AnalyticAt.comp analyticAt_fst (AnalyticAt.comp analyticAt_snd analyticAt_snd)
  have h222 : AnalyticAt ℂ
      (fun p : ((Fin 3 → ℂ) × ℂ) × ((Fin 3 → ℂ) × ℂ × (Fin 3 → ℂ)) ↦ p.2.2.2) pt :=
    AnalyticAt.comp analyticAt_snd (AnalyticAt.comp analyticAt_snd analyticAt_snd)
  have hΨu := hΨ.comp_of_eq (h11.prod h21) rfl
  have hΨb := hΨ.comp_of_eq ((analyticAt_const (v := uBaseℂ)).prod h21) rfl
  have hJu := hJ.comp_of_eq (h11.prod h21) rfl
  have hJb := hJ.comp_of_eq ((analyticAt_const (v := uBaseℂ)).prod h21) rfl
  have hbl := (h221.smul hΨu).add (((analyticAt_const (v := (1 : ℂ))).sub h221).smul hΨb)
  have hΦ := (hΦC _ hmemφ).comp_of_eq hbl rfl
  have hdet : AnalyticAt ℂ (fun p ↦ det3C fun i j ↦
      p.2.2.1 * Jψ (p.1.1, p.2.1) (Pi.single j 1) i +
        (1 - p.2.2.1) * Jψ (uBaseℂ, p.2.1) (Pi.single j 1) i +
        p.2.2.2 j * (ΨC2 (p.1.1, p.2.1) i - ΨC2 (uBaseℂ, p.2.1) i)) pt := by
    refine analyticAt_det3C fun i j ↦ ?_
    have hJu_ij := ((evalCoordCLM i j).analyticAt _).comp_of_eq hJu rfl
    have hJb_ij := ((evalCoordCLM i j).analyticAt _).comp_of_eq hJb rfl
    have hgj := ((ContinuousLinearMap.proj j).analyticAt _).comp_of_eq h222 rfl
    have hΨui := ((ContinuousLinearMap.proj i).analyticAt _).comp_of_eq hΨu rfl
    have hΨbi := ((ContinuousLinearMap.proj i).analyticAt _).comp_of_eq hΨb rfl
    exact ((h221.mul hJu_ij).add (((analyticAt_const (v := (1 : ℂ))).sub h221).mul hJb_ij)).add
      (hgj.mul (hΨui.sub hΨbi))
  have hW := (hWC _ hmemw).comp_of_eq ((sumElimC.analyticAt _).comp_of_eq (h11.prod hbl) rfl) rfl
  exact ((hΦ.pow 2).mul hdet).div (h12.sub hW) hden

/-! ### Complexification helper lemmas for the outer and annular parts -/

private def lE3CLM : (Fin 3 ⊕ Fin 3 → ℝ) →L[ℝ] E3 :=
  (euclidToFin3.symm : (Fin 3 → ℝ) →L[ℝ] E3).comp inlRealCLM

private def rE3CLM : (Fin 3 ⊕ Fin 3 → ℝ) →L[ℝ] E3 :=
  (euclidToFin3.symm : (Fin 3 → ℝ) →L[ℝ] E3).comp inrRealCLM

private theorem chart_jacobian_real_aux {uBase : E3} {r_m γ_m : ℝ} {ψLift : E3 × E3 → E3}
    (hψ_an : AnalyticOnNhd ℝ ψLift (Metric.ball uBase r_m ×ˢ Metric.ball 0 γ_m))
    (ΨC2 : (Fin 3 → ℂ) × (Fin 3 → ℂ) → (Fin 3 → ℂ))
    {u : E3} (hu : u ∈ Metric.ball uBase r_m)
    (hΨ_loc : ∀ y ∈ Metric.ball (0 : E3) γ_m,
      AnalyticAt ℂ ΨC2 (ofRealE3CLM u, ofRealE3CLM y) ∧
      ΨC2 (ofRealE3CLM u, ofRealE3CLM y) = ofRealE3CLM (ψLift (u, y)))
    {y : E3} (hy : y ∈ Metric.ball (0 : E3) γ_m) (i j : Fin 3) :
    (fderiv ℂ ΨC2 (ofRealE3CLM u, ofRealE3CLM y) ∘L
        ContinuousLinearMap.inr ℂ (Fin 3 → ℂ) (Fin 3 → ℂ)) (Pi.single j 1) i =
      ((fderiv ℝ (fun y' ↦ ψLift (u, y')) y
        (euclidToFin3.symm (Pi.single j 1)) i : ℝ) : ℂ) := by
  let J := (fderiv ℂ ΨC2 (ofRealE3CLM u, ofRealE3CLM y)).comp
    (ContinuousLinearMap.inr ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))
  have hd1 : HasFDerivAt (fun y' : Fin 3 → ℝ ↦ ΨC2 (ofRealE3CLM u, ofRealPiCLM y'))
      (J.restrictScalars ℝ ∘L ofRealPiCLM) (euclidToFin3 y) := by
    have hC : HasFDerivAt (fun yℂ : Fin 3 → ℂ ↦ ΨC2 (ofRealE3CLM u, yℂ))
        J (ofRealE3CLM y) :=
      (hΨ_loc y hy).1.differentiableAt.hasFDerivAt.comp (ofRealE3CLM y)
        (hasFDerivAt_prodMk_right _ _)
    exact (hC.restrictScalars ℝ).comp (euclidToFin3 y) ofRealPiCLM.hasFDerivAt
  have h1 : HasFDerivAt (fun y' : Fin 3 → ℝ ↦ ψLift (u, euclidToFin3.symm y'))
      ((fderiv ℝ (fun z ↦ ψLift (u, z)) y).comp
        (euclidToFin3.symm : (Fin 3 → ℝ) →L[ℝ] E3)) (euclidToFin3 y) := by
    have hψu : AnalyticAt ℝ (fun z ↦ ψLift (u, z)) y :=
      (hψ_an (u, y) ⟨hu, hy⟩).comp_of_eq ((analyticAt_const (v := u)).prod analyticAt_id) rfl
    have hψu' : HasFDerivAt (fun z ↦ ψLift (u, z))
        (fderiv ℝ (fun z ↦ ψLift (u, z)) y) (euclidToFin3.symm (euclidToFin3 y)) := by
      simpa using hψu.differentiableAt.hasFDerivAt
    exact hψu'.comp (euclidToFin3 y) (euclidToFin3.symm : (Fin 3 → ℝ) →L[ℝ] E3).hasFDerivAt
  have hd2 : HasFDerivAt
      (fun y' : Fin 3 → ℝ ↦ ofRealPiCLM (euclidToFin3 (ψLift (u, euclidToFin3.symm y'))))
      (ofRealPiCLM ∘L (euclidToFin3 : E3 →L[ℝ] (Fin 3 → ℝ)) ∘L
        fderiv ℝ (fun z ↦ ψLift (u, z)) y ∘L (euclidToFin3.symm : (Fin 3 → ℝ) →L[ℝ] E3))
      (euclidToFin3 y) :=
    ofRealPiCLM.hasFDerivAt.comp (euclidToFin3 y)
      ((euclidToFin3 : E3 →L[ℝ] (Fin 3 → ℝ)).hasFDerivAt.comp (euclidToFin3 y) h1)
  have hev : (fun y' : Fin 3 → ℝ ↦ ofRealPiCLM (euclidToFin3 (ψLift (u, euclidToFin3.symm y'))))
      =ᶠ[𝓝 (euclidToFin3 y)]
      (fun y' : Fin 3 → ℝ ↦ ΨC2 (ofRealE3CLM u, ofRealPiCLM y')) := by
    have hball_y : euclidToFin3 y ∈ (euclidToFin3.symm : (Fin 3 → ℝ) →L[ℝ] E3) ⁻¹'
        Metric.ball (0 : E3) γ_m := by simpa using hy
    filter_upwards [(Metric.isOpen_ball.preimage
      (euclidToFin3.symm : (Fin 3 → ℝ) →L[ℝ] E3).continuous).mem_nhds hball_y] with y' hy'
    have h1' := (hΨ_loc (euclidToFin3.symm y') hy').2
    have h2 : ofRealE3CLM (euclidToFin3.symm y') = ofRealPiCLM y' := by
      ext k; simp [ofRealE3CLM_apply, ofRealPiCLM_apply]
    have h3 : ofRealE3CLM (ψLift (u, euclidToFin3.symm y')) =
        ofRealPiCLM (euclidToFin3 (ψLift (u, euclidToFin3.symm y'))) := by
      ext k; simp [ofRealE3CLM_apply, ofRealPiCLM_apply]
    rw [← h3, ← h1', h2]
  have hfeq := (hd1.congr_of_eventuallyEq hev).unique hd2
  have hcoord := congrFun (DFunLike.congr_fun hfeq (Pi.single j 1)) i
  have hL : ofRealPiCLM (Pi.single j (1 : ℝ)) = Pi.single j (1 : ℂ) := by
    ext k
    by_cases hk : k = j
    · subst hk; simp [ofRealPiCLM_apply]
    · simp [ofRealPiCLM_apply, hk]
  dsimp only [ContinuousLinearMap.comp_apply] at hcoord
  rw [hL] at hcoord
  change J (Pi.single j 1) i = _ at hcoord
  rw [hcoord, ofRealPiCLM_apply, ContinuousLinearEquiv.coe_coe, euclidToFin3_apply,
    ContinuousLinearEquiv.coe_coe]

private def precompInrC :
    ((Fin 3 → ℂ) × (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) →L[ℂ] ((Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) :=
  (ContinuousLinearMap.compL ℂ (Fin 3 → ℂ) ((Fin 3 → ℂ) × (Fin 3 → ℂ)) (Fin 3 → ℂ)).flip
    (ContinuousLinearMap.inr ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))

private theorem analyticAt_inrDeriv_of_analyticOnNhd
    {ΨC : (Fin 3 ⊕ Fin 3 → ℂ) → (Fin 3 → ℂ)} {Wψ : Set (Fin 3 ⊕ Fin 3 → ℂ)}
    (hΨC : AnalyticOnNhd ℂ ΨC Wψ) {uℂ yℂ : Fin 3 → ℂ} (hm : sumElimC (uℂ, yℂ) ∈ Wψ) :
    AnalyticAt ℂ (fun uy ↦ (fderiv ℂ (fun p ↦ ΨC (sumElimC p)) uy).comp
      (ContinuousLinearMap.inr ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))) (uℂ, yℂ) := by
  have hfd : AnalyticAt ℂ (fderiv ℂ fun p ↦ ΨC (sumElimC p)) (uℂ, yℂ) :=
    (AnalyticOnNhd.fderiv (𝕜 := ℂ) (f := fun p ↦ ΨC (sumElimC p)) (s := sumElimC ⁻¹' Wψ)
      (fun p hp ↦ (hΨC _ hp).comp (sumElimC.analyticAt p))) (uℂ, yℂ) hm
  exact (precompInrC.analyticAt _).comp_of_eq hfd rfl

private theorem exists_complex_chart_data_of_complexification
    {uBase : E3} {r_m γ_m : ℝ} {ψLift : E3 × E3 → E3}
    (hψ_an : AnalyticOnNhd ℝ ψLift (Metric.ball uBase r_m ×ˢ Metric.ball 0 γ_m))
    (Wψ : Set (Fin 3 ⊕ Fin 3 → ℂ)) (ΨC : (Fin 3 ⊕ Fin 3 → ℂ) → (Fin 3 → ℂ))
    (hWψ_real : ∀ q : Fin 3 ⊕ Fin 3 → ℝ,
      (fun k ↦ (q k : ℂ)) ∈ Wψ ↔
        lE3CLM q ∈ Metric.ball uBase r_m ∧ rE3CLM q ∈ Metric.ball (0 : E3) γ_m)
    (hΨC : AnalyticOnNhd ℂ ΨC Wψ)
    (hΨC_real : ∀ q : Fin 3 ⊕ Fin 3 → ℝ,
      lE3CLM q ∈ Metric.ball uBase r_m → rE3CLM q ∈ Metric.ball (0 : E3) γ_m →
      ΨC (fun k ↦ (q k : ℂ)) =
        fun i ↦ ((euclidToFin3 (ψLift (lE3CLM q, rE3CLM q)) i : ℝ) : ℂ)) :
    ∃ (Wψ' : Set (Fin 3 ⊕ Fin 3 → ℂ))
      (ΨC2 : (Fin 3 → ℂ) × (Fin 3 → ℂ) → (Fin 3 → ℂ))
      (Jψ : (Fin 3 → ℂ) × (Fin 3 → ℂ) → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)),
      (∀ u ∈ Metric.ball uBase r_m, ∀ y ∈ Metric.ball (0 : E3) γ_m,
        sumElimC (ofRealE3CLM u, ofRealE3CLM y) ∈ Wψ') ∧
      (∀ uℂ yℂ : Fin 3 → ℂ, sumElimC (uℂ, yℂ) ∈ Wψ' →
        AnalyticAt ℂ ΨC2 (uℂ, yℂ) ∧ AnalyticAt ℂ Jψ (uℂ, yℂ)) ∧
      (∀ u ∈ Metric.ball uBase r_m, ∀ y ∈ Metric.ball (0 : E3) γ_m,
        ΨC2 (ofRealE3CLM u, ofRealE3CLM y) = ofRealE3CLM (ψLift (u, y))) ∧
      (∀ u ∈ Metric.ball uBase r_m, ∀ y ∈ Metric.ball (0 : E3) γ_m, ∀ i j : Fin 3,
        Jψ (ofRealE3CLM u, ofRealE3CLM y) (Pi.single j 1) i =
          ((fderiv ℝ (fun y' ↦ ψLift (u, y')) y
            (euclidToFin3.symm (Pi.single j 1)) i : ℝ) : ℂ)) := by
  let ΨC2 : (Fin 3 → ℂ) × (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun uy ↦ ΨC (sumElimC uy)
  have hΨC2_an : ∀ uℂ yℂ : Fin 3 → ℂ, sumElimC (uℂ, yℂ) ∈ Wψ → AnalyticAt ℂ ΨC2 (uℂ, yℂ) :=
    fun uℂ yℂ hm ↦ (hΨC _ hm).comp (sumElimC.analyticAt (uℂ, yℂ))
  let Jψ : (Fin 3 → ℂ) × (Fin 3 → ℂ) → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) :=
    fun uy ↦ (fderiv ℂ ΨC2 uy).comp (ContinuousLinearMap.inr ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))
  have hJψ_an : ∀ uℂ yℂ : Fin 3 → ℂ, sumElimC (uℂ, yℂ) ∈ Wψ → AnalyticAt ℂ Jψ (uℂ, yℂ) :=
    fun uℂ yℂ hm ↦ analyticAt_inrDeriv_of_analyticOnNhd hΨC hm
  have hmemU_fn : ∀ u ∈ Metric.ball uBase r_m, ∀ y ∈ Metric.ball (0 : E3) γ_m,
      lE3CLM (Sum.elim (euclidToFin3 u) (euclidToFin3 y)) ∈ Metric.ball uBase r_m ∧
      rE3CLM (Sum.elim (euclidToFin3 u) (euclidToFin3 y)) ∈ Metric.ball (0 : E3) γ_m := by
    intro u hu y hy
    have hl : lE3CLM (Sum.elim (euclidToFin3 u) (euclidToFin3 y)) = u := by
      ext i; simp [lE3CLM, inlRealCLM]
    have hr : rE3CLM (Sum.elim (euclidToFin3 u) (euclidToFin3 y)) = y := by
      ext i; simp [rE3CLM, inrRealCLM]
    rw [hl, hr]
    exact ⟨hu, hy⟩
  have hsum_fn : ∀ u y : E3, sumElimC (ofRealE3CLM u, ofRealE3CLM y) =
      fun k ↦ ((Sum.elim (euclidToFin3 u) (euclidToFin3 y) k : ℝ) : ℂ) := fun u y ↦ by
    ext k; cases k <;> rfl
  have hΨ_mem : ∀ u ∈ Metric.ball uBase r_m, ∀ y ∈ Metric.ball (0 : E3) γ_m,
      sumElimC (ofRealE3CLM u, ofRealE3CLM y) ∈ Wψ := fun u hu y hy ↦ by
    rw [hsum_fn u y, hWψ_real]
    exact hmemU_fn u hu y hy
  have hΨ_real_eq : ∀ u ∈ Metric.ball uBase r_m, ∀ y ∈ Metric.ball (0 : E3) γ_m,
      ΨC2 (ofRealE3CLM u, ofRealE3CLM y) = ofRealE3CLM (ψLift (u, y)) := fun u hu y hy ↦ by
    dsimp only [ΨC2]
    have hm := hmemU_fn u hu y hy
    rw [hsum_fn u y, hΨC_real _ hm.1 hm.2]
    have hl : lE3CLM (Sum.elim (euclidToFin3 u) (euclidToFin3 y)) = u := by
      ext i; simp [lE3CLM, inlRealCLM]
    have hr : rE3CLM (Sum.elim (euclidToFin3 u) (euclidToFin3 y)) = y := by
      ext i; simp [rE3CLM, inrRealCLM]
    ext i
    simp only [hl, hr, ofRealE3CLM_apply, euclidToFin3_apply]
  refine ⟨Wψ, ΨC2, Jψ, hΨ_mem, fun uℂ yℂ hm ↦ ⟨hΨC2_an uℂ yℂ hm, hJψ_an uℂ yℂ hm⟩,
    hΨ_real_eq, fun u hu y hy i j ↦ ?_⟩
  exact chart_jacobian_real_aux hψ_an ΨC2 hu
    (fun y' hy' ↦ ⟨hΨC2_an _ _ (hΨ_mem u hu y' hy'), hΨ_real_eq u hu y' hy'⟩) hy i j

private theorem analyticOnNhd_chartLift (uBase : E3) (r_m γ_m : ℝ) {ψLift : E3 × E3 → E3}
    (hψ_an : AnalyticOnNhd ℝ ψLift (Metric.ball uBase r_m ×ˢ Metric.ball 0 γ_m)) :
    AnalyticOnNhd ℝ (fun q ↦ euclidToFin3 (ψLift (lE3CLM q, rE3CLM q)))
      ((lE3CLM ⁻¹' Metric.ball uBase r_m) ∩ (rE3CLM ⁻¹' Metric.ball 0 γ_m)) := by
  intro q hq
  have hpair : AnalyticAt ℝ (fun q' ↦ (lE3CLM q', rE3CLM q')) q :=
    (lE3CLM.analyticAt q).prod (rE3CLM.analyticAt q)
  have hcomp1 : AnalyticAt ℝ (fun q' ↦ ψLift (lE3CLM q', rE3CLM q')) q :=
    (hψ_an (lE3CLM q, rE3CLM q) ⟨hq.1, hq.2⟩).comp_of_eq hpair rfl
  exact ((euclidToFin3 : E3 →L[ℝ] (Fin 3 → ℝ)).analyticAt _).comp_of_eq hcomp1 rfl

private theorem exists_complex_chart_data {uBase : E3} {r_m γ_m : ℝ} {ψLift : E3 × E3 → E3}
    (hψ_an : AnalyticOnNhd ℝ ψLift (Metric.ball uBase r_m ×ˢ Metric.ball 0 γ_m)) :
    ∃ (Wψ : Set (Fin 3 ⊕ Fin 3 → ℂ))
      (ΨC2 : (Fin 3 → ℂ) × (Fin 3 → ℂ) → (Fin 3 → ℂ))
      (Jψ : (Fin 3 → ℂ) × (Fin 3 → ℂ) → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)),
      (∀ u ∈ Metric.ball uBase r_m, ∀ y ∈ Metric.ball (0 : E3) γ_m,
        sumElimC (ofRealE3CLM u, ofRealE3CLM y) ∈ Wψ) ∧
      (∀ uℂ yℂ : Fin 3 → ℂ, sumElimC (uℂ, yℂ) ∈ Wψ →
        AnalyticAt ℂ ΨC2 (uℂ, yℂ) ∧ AnalyticAt ℂ Jψ (uℂ, yℂ)) ∧
      (∀ u ∈ Metric.ball uBase r_m, ∀ y ∈ Metric.ball (0 : E3) γ_m,
        ΨC2 (ofRealE3CLM u, ofRealE3CLM y) = ofRealE3CLM (ψLift (u, y))) ∧
      (∀ u ∈ Metric.ball uBase r_m, ∀ y ∈ Metric.ball (0 : E3) γ_m, ∀ i j : Fin 3,
        Jψ (ofRealE3CLM u, ofRealE3CLM y) (Pi.single j 1) i =
          ((fderiv ℝ (fun y' ↦ ψLift (u, y')) y
            (euclidToFin3.symm (Pi.single j 1)) i : ℝ) : ℂ)) := by
  have hUψ_open : IsOpen ((lE3CLM ⁻¹' Metric.ball uBase r_m) ∩ (rE3CLM ⁻¹' Metric.ball 0 γ_m)) :=
    (Metric.isOpen_ball.preimage lE3CLM.continuous).inter
      (Metric.isOpen_ball.preimage rE3CLM.continuous)
  obtain ⟨Wψ, _, hWψ_real, -, ΨC, hΨC, hΨC_real, -⟩ :=
    (analyticOnNhd_chartLift uBase r_m γ_m hψ_an).exists_complexification_pi hUψ_open
  exact exists_complex_chart_data_of_complexification hψ_an Wψ ΨC
    (fun q ↦ hWψ_real q) hΨC (fun q hq1 hq2 ↦ hΨC_real q ⟨hq1, hq2⟩)

private theorem exists_complex_outer_part {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    (hφ : ContMDiff torusModel 𝓘(ℝ) ω φ)
    (hw : ContMDiff (torusModel.prod torusModel) 𝓘(ℝ) ω w)
    {ΦC : (Fin 3 → ℂ) → ℂ} {WC : (Fin 3 ⊕ Fin 3 → ℂ) → ℂ}
    {Wφ : Set (Fin 3 → ℂ)} {Ww : Set (Fin 3 ⊕ Fin 3 → ℂ)}
    (hΦC : AnalyticOnNhd ℂ ΦC Wφ) (hWC : AnalyticOnNhd ℂ WC Ww)
    (hWφ_real : ∀ x : Fin 3 → ℝ, (fun i ↦ (x i : ℂ)) ∈ Wφ)
    (hΦC_real : ∀ x : Fin 3 → ℝ, ΦC (fun i ↦ (x i : ℂ)) = (φ (torusCover x) : ℂ))
    (hWw_real : ∀ q : Fin 3 ⊕ Fin 3 → ℝ, (fun k ↦ (q k : ℂ)) ∈ Ww)
    (hWC_real : ∀ q : Fin 3 ⊕ Fin 3 → ℝ,
      WC (fun k ↦ (q k : ℂ)) = (w (torusCover (q ∘ Sum.inl), torusCover (q ∘ Sum.inr)) : ℂ))
    {uBase vBase : E3} {W₃ : Set E3} (hW₃_open : IsOpen W₃)
    (hW₃_sub : W₃ ⊆ Metric.ball vBase Real.pi)
    (hBase_ne : ∀ x ∈ cubeBox vBase \ W₃,
      w (torusCoverE uBase, torusCoverE x) < spectralMax w (torusCoverE uBase)) :
    ∃ outerC : (Fin 3 → ℂ) × ℂ → ℂ,
      AnalyticAt ℂ outerC (ofRealE3CLM uBase, (spectralMax w (torusCoverE uBase) : ℂ)) ∧
      ∀ (u : E3) (z : ℝ), (∀ x ∈ cubeBox vBase \ W₃, z - w (torusCoverE u, torusCoverE x) ≠ 0) →
        outerC (ofRealE3CLM u, (z : ℂ)) =
          (∫ s in (torusCoverE '' W₃)ᶜ, (φ s) ^ 2 / (z - w (torusCoverE u, s)) ∂volume : ℂ) := by
  let S_out : Set E3 := cubeBox vBase \ W₃
  have hSout_comp : IsCompact S_out := (isCompact_cubeBox vBase).diff hW₃_open
  have : CompactSpace S_out := isCompact_iff_compactSpace.mp hSout_comp
  let incOut : S_out → Fin 3 → ℂ := fun x ↦ ofRealE3CLM x.1
  let outerC : (Fin 3 → ℂ) × ℂ → ℂ := fun uz ↦
    compactIntegralCLM hSout_comp
      (ContinuousMap.mkD (fun x : S_out ↦ complexOuterIntegrand ΦC WC (uz, incOut x)) 0)
  have han : AnalyticAt ℂ outerC
      (ofRealE3CLM uBase, (spectralMax w (torusCoverE uBase) : ℂ)) := by
    refine ((compactIntegralCLM hSout_comp).analyticAt _).comp
      (TauCeti.analyticAt_mkD_of_analyticAt continuous_realToC_subtype fun x ↦ ?_)
    have hsum : sumElimC (ofRealE3CLM uBase, incOut x) =
        fun k ↦ ((Sum.elim (euclidToFin3 uBase) (euclidToFin3 x.1) k : ℝ) : ℂ) := by
      ext k; cases k <;> rfl
    have hinc : incOut x = fun i ↦ (euclidToFin3 x.1 i : ℂ) := by ext i; rfl
    refine analyticAt_complexOuterIntegrand hΦC hWC
      (hinc ▸ hWφ_real (euclidToFin3 x.1)) ?_ ?_
    · rw [hsum]; exact hWw_real _
    · rw [hsum, hWC_real]
      have hw_eq :
          w (torusCover (Sum.elim (euclidToFin3 uBase) (euclidToFin3 x.1) ∘ Sum.inl),
            torusCover (Sum.elim (euclidToFin3 uBase) (euclidToFin3 x.1) ∘ Sum.inr)) =
          w (torusCoverE uBase, torusCoverE x.1) := by
        have h1 : Sum.elim (euclidToFin3 uBase) (euclidToFin3 x.1) ∘ Sum.inl = euclidToFin3 uBase :=
          rfl
        have h2 : Sum.elim (euclidToFin3 uBase) (euclidToFin3 x.1) ∘ Sum.inr = euclidToFin3 x.1 :=
          rfl
        rw [torusCoverE_def, h1, h2]
        rfl
      dsimp only
      rw [hw_eq]
      exact_mod_cast (sub_pos.mpr (hBase_ne x.1 x.2)).ne'
  refine ⟨outerC, han, fun u z hne ↦ ?_⟩
  let g : Torus3 → ℝ := fun s ↦ (φ s) ^ 2 / (z - w (torusCoverE u, s))
  have hval : ∀ x : S_out,
      complexOuterIntegrand ΦC WC ((ofRealE3CLM u, (z : ℂ)), incOut x) =
        (g (torusCoverE x.1) : ℂ) := fun x ↦ by
    have hinc : incOut x = fun i ↦ (euclidToFin3 x.1 i : ℂ) := by ext i; rfl
    have hsum : sumElimC (ofRealE3CLM u, incOut x) =
        fun k ↦ ((Sum.elim (euclidToFin3 u) (euclidToFin3 x.1) k : ℝ) : ℂ) := by
      ext k; cases k <;> rfl
    dsimp only [complexOuterIntegrand]
    rw [hsum, hinc, hΦC_real (euclidToFin3 x.1), hWC_real]
    simp only [g, Function.comp_def, torusCoverE_def]
    push_cast; rfl
  have hcont : Continuous (fun x : S_out ↦ g (torusCoverE x.1)) :=
    ((hφ.continuous.comp continuous_torusCoverE).comp continuous_subtype_val).pow 2 |>.div
      (continuous_const.sub (hw.continuous.comp (continuous_const.prodMk
        (continuous_torusCoverE.comp continuous_subtype_val)))) (fun x ↦ hne x.1 x.2)
  have hC : (∫ s in (torusCoverE '' W₃)ᶜ,
        ((φ s : ℂ) ^ 2 / ((z : ℂ) - w (torusCoverE u, s)))) =
      ((∫ s in (torusCoverE '' W₃)ᶜ, g s ∂volume : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    congr 1; ext s; simp only [g]; push_cast; rfl
  rw [hC, setIntegral_compl_image_torusCoverE hW₃_sub g]
  exact compactIntegralCLM_eq_setIntegral_ofReal hSout_comp _
    (fun x ↦ g (torusCoverE x)) hval hcont

private theorem exists_complex_annular_part {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    (hφ : ContMDiff torusModel 𝓘(ℝ) ω φ)
    (hw : ContMDiff (torusModel.prod torusModel) 𝓘(ℝ) ω w)
    {ΦC : (Fin 3 → ℂ) → ℂ} {WC : (Fin 3 ⊕ Fin 3 → ℂ) → ℂ}
    {Wφ : Set (Fin 3 → ℂ)} {Ww : Set (Fin 3 ⊕ Fin 3 → ℂ)}
    (hΦC : AnalyticOnNhd ℂ ΦC Wφ) (hWC : AnalyticOnNhd ℂ WC Ww)
    (hWφ_real : ∀ x : Fin 3 → ℝ, (fun i ↦ (x i : ℂ)) ∈ Wφ)
    (hΦC_real : ∀ x : Fin 3 → ℝ, ΦC (fun i ↦ (x i : ℂ)) = (φ (torusCover x) : ℂ))
    (hWw_real : ∀ q : Fin 3 ⊕ Fin 3 → ℝ, (fun k ↦ (q k : ℂ)) ∈ Ww)
    (hWC_real : ∀ q : Fin 3 ⊕ Fin 3 → ℝ,
      WC (fun k ↦ (q k : ℂ)) = (w (torusCover (q ∘ Sum.inl), torusCover (q ∘ Sum.inr)) : ℂ))
    {uBase : E3} {r_m γ_m γ₁ γ₂ γ₃ : ℝ} (hr_m : 0 < r_m) (hγ₁ : 0 < γ₁)
    (hγ₁₂ : γ₁ < γ₂) (hγ₂₃ : γ₂ < γ₃) (hγ₃m : γ₃ < γ_m)
    {ψLift : E3 × E3 → E3}
    (hψ_an : AnalyticOnNhd ℝ ψLift (Metric.ball uBase r_m ×ˢ Metric.ball 0 γ_m))
    (hψ_chart : ∀ u ∈ Metric.ball uBase r_m,
      torusCoverE (ψLift (u, 0)) = canonicalMaxPoint w (torusCoverE u) ∧
      Set.InjOn (fun y ↦ ψLift (u, y)) (Metric.ball 0 γ_m) ∧
      (fun y ↦ ψLift (u, y)) '' Metric.ball 0 γ_m ⊆ Metric.ball (ψLift (u, 0)) Real.pi ∧
      IsOpen ((fun y ↦ ψLift (u, y)) '' Metric.ball 0 γ_m) ∧
      (∀ y ∈ Metric.ball 0 γ_m,
        w (torusCoverE u, torusCoverE (ψLift (u, y))) =
          spectralMax w (torusCoverE u) - ‖y‖ ^ 2) ∧
      (∀ y ∈ Metric.ball 0 γ_m,
        (fderiv ℝ (fun y' ↦ ψLift (u, y')) y).IsInvertible ∧
        0 < (fderiv ℝ (fun y' ↦ ψLift (u, y')) y).toLinearMap.det) ∧
      (∀ q : Torus3, q ≠ canonicalMaxPoint w (torusCoverE u) →
        w (torusCoverE u, q) < spectralMax w (torusCoverE u)))
    {Wψ : Set (Fin 3 ⊕ Fin 3 → ℂ)}
    {ΨC2 : (Fin 3 → ℂ) × (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {Jψ : (Fin 3 → ℂ) × (Fin 3 → ℂ) → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)}
    (hΨ_mem : ∀ u ∈ Metric.ball uBase r_m, ∀ y ∈ Metric.ball (0 : E3) γ_m,
      sumElimC (ofRealE3CLM u, ofRealE3CLM y) ∈ Wψ)
    (hΨJ_an : ∀ uℂ yℂ : Fin 3 → ℂ, sumElimC (uℂ, yℂ) ∈ Wψ →
      AnalyticAt ℂ ΨC2 (uℂ, yℂ) ∧ AnalyticAt ℂ Jψ (uℂ, yℂ))
    (hΨ_real_eq : ∀ u ∈ Metric.ball uBase r_m, ∀ y ∈ Metric.ball (0 : E3) γ_m,
      ΨC2 (ofRealE3CLM u, ofRealE3CLM y) = ofRealE3CLM (ψLift (u, y)))
    (hJψ_real : ∀ u ∈ Metric.ball uBase r_m, ∀ y ∈ Metric.ball (0 : E3) γ_m, ∀ i j : Fin 3,
      Jψ (ofRealE3CLM u, ofRealE3CLM y) (Pi.single j 1) i =
        ((fderiv ℝ (fun y' ↦ ψLift (u, y')) y
          (euclidToFin3.symm (Pi.single j 1)) i : ℝ) : ℂ)) :
    ∃ annularC : (Fin 3 → ℂ) × ℂ → ℂ,
      AnalyticAt ℂ annularC (ofRealE3CLM uBase, (spectralMax w (torusCoverE uBase) : ℂ)) ∧
      ∀ (u : E3) (z : ℝ), u ∈ Metric.ball uBase r_m → spectralMax w (torusCoverE u) ≤ z →
        Set.InjOn (blendMap ψLift uBase γ₁ γ₂ u) (Metric.ball 0 γ₃) →
        blendMap ψLift uBase γ₁ γ₂ u '' Metric.ball 0 γ₃ =
          (fun y ↦ ψLift (uBase, y)) '' Metric.ball 0 γ₃ →
        blendMap ψLift uBase γ₁ γ₂ u '' (Metric.ball 0 γ₃ \ Metric.ball 0 γ₁) =
          (fun y ↦ ψLift (uBase, y)) '' Metric.ball 0 γ₃ \
            (fun y ↦ ψLift (u, y)) '' Metric.ball 0 γ₁ →
        (∀ y ∈ Metric.closedBall (0 : E3) γ₃,
          0 < (fderiv ℝ (blendMap ψLift uBase γ₁ γ₂ u) y).toLinearMap.det) →
        annularC (ofRealE3CLM u, (z : ℂ)) =
          (∫ s in torusCoverE '' ((fun y ↦ ψLift (uBase, y)) '' Metric.ball 0 γ₃ \
              (fun y ↦ ψLift (u, y)) '' Metric.ball 0 γ₁),
            (φ s) ^ 2 / (z - w (torusCoverE u, s)) ∂volume : ℂ) := by
  let vBase : E3 := ψLift (uBase, 0)
  let ψStar : E3 → E3 := fun y ↦ ψLift (uBase, y)
  let W₃ : Set E3 := ψStar '' Metric.ball 0 γ₃
  have hW₃_sub : W₃ ⊆ Metric.ball vBase Real.pi :=
    (Set.image_mono (Metric.ball_subset_ball hγ₃m.le)).trans
      (hψ_chart uBase (Metric.mem_ball_self hr_m)).2.2.1
  let S_ann : Set E3 := Metric.closedBall (0 : E3) γ₃ \ Metric.ball (0 : E3) γ₁
  have hSann_comp : IsCompact S_ann := (isCompact_closedBall 0 γ₃).diff Metric.isOpen_ball
  have : CompactSpace S_ann := isCompact_iff_compactSpace.mp hSann_comp
  let incAnn : S_ann → (Fin 3 → ℂ) × ℂ × (Fin 3 → ℂ) := fun y ↦
    (ofRealE3CLM y.1, (radialBlend γ₁ γ₂ y.1 : ℂ),
      fun j ↦ (fderiv ℝ (radialBlend γ₁ γ₂) y.1 (euclidToFin3.symm (Pi.single j 1)) : ℂ))
  have hbl := differentiable_and_continuous_fderiv_radialBlend hγ₁ hγ₁₂
  have hincAnn_cont : Continuous incAnn :=
    continuous_realToC_subtype.prodMk
      ((Complex.continuous_ofReal.comp (hbl.1.continuous.comp continuous_subtype_val)).prodMk
        (continuous_pi fun j ↦ Complex.continuous_ofReal.comp
          ((hbl.2.comp continuous_subtype_val).clm_apply continuous_const)))
  let annularC : (Fin 3 → ℂ) × ℂ → ℂ := fun uz ↦
    compactIntegralCLM hSann_comp (ContinuousMap.mkD
      (fun y : S_ann ↦
        complexAnnularIntegrand ΦC WC ΨC2 Jψ (ofRealE3CLM uBase) (uz, incAnn y)) 0)
  have han : AnalyticAt ℂ annularC
      (ofRealE3CLM uBase, (spectralMax w (torusCoverE uBase) : ℂ)) := by
    refine ((compactIntegralCLM hSann_comp).analyticAt _).comp
      (TauCeti.analyticAt_mkD_of_analyticAt hincAnn_cont fun y ↦ ?_)
    have hy_m : y.1 ∈ Metric.ball (0 : E3) γ_m := Metric.closedBall_subset_ball hγ₃m y.2.1
    have huψ := hΨ_mem uBase (Metric.mem_ball_self hr_m) y.1 hy_m
    have hΨ_val : ΨC2 (ofRealE3CLM uBase, (incAnn y).1) = ofRealE3CLM (ψStar y.1) :=
      hΨ_real_eq uBase (Metric.mem_ball_self hr_m) y.1 hy_m
    have hblend_val : (incAnn y).2.1 • ΨC2 (ofRealE3CLM uBase, (incAnn y).1) +
        (1 - (incAnn y).2.1) • ΨC2 (ofRealE3CLM uBase, (incAnn y).1) =
          ofRealE3CLM (ψStar y.1) := by
      rw [← add_smul, add_sub_cancel, one_smul, hΨ_val]
    have hsum : sumElimC (ofRealE3CLM uBase, ofRealE3CLM (ψStar y.1)) =
        fun k ↦ ((Sum.elim (euclidToFin3 uBase) (euclidToFin3 (ψStar y.1)) k : ℝ) : ℂ) := by
      ext k; cases k <;> rfl
    refine analyticAt_complexAnnularIntegrand hΦC hWC (hΨJ_an _ _ huψ).1 (hΨJ_an _ _ huψ).2
      (by rw [hblend_val]; exact hWφ_real (euclidToFin3 (ψStar y.1)))
      (by rw [hblend_val, hsum]; exact hWw_real _) ?_
    rw [hblend_val, hsum, hWC_real]
    have hw_val :
        w (torusCover (Sum.elim (euclidToFin3 uBase) (euclidToFin3 (ψStar y.1)) ∘ Sum.inl),
          torusCover (Sum.elim (euclidToFin3 uBase) (euclidToFin3 (ψStar y.1)) ∘ Sum.inr)) =
        w (torusCoverE uBase, torusCoverE (ψStar y.1)) := by
      simp only [torusCoverE_def, Function.comp_def]; rfl
    rw [hw_val, (hψ_chart uBase (Metric.mem_ball_self hr_m)).2.2.2.2.1 y.1 hy_m]
    have hy_ge : γ₁ ≤ ‖y.1‖ := not_lt.mp (by simpa using y.2.2)
    have hnorm_pos : 0 < ‖y.1‖ ^ 2 := sq_pos_of_pos (hγ₁.trans_le hy_ge)
    change (spectralMax w (torusCoverE uBase) : ℂ) -
        ((spectralMax w (torusCoverE uBase) - ‖y.1‖ ^ 2 : ℝ) : ℂ) ≠ 0
    rw [← Complex.ofReal_sub, sub_sub_cancel]
    exact_mod_cast hnorm_pos.ne'
  refine ⟨annularC, han, fun u z hu_rm hzM hT_inj hT_img hT_diff hT_det ↦ ?_⟩
  let T_u := blendMap ψLift uBase γ₁ γ₂ u
  let W₁ := (fun y ↦ ψLift (u, y)) '' Metric.ball (0 : E3) γ₁
  have hW₁_eq_T : W₁ = T_u '' Metric.ball 0 γ₁ := Set.image_congr fun y hy ↦
    (blendMap_eq_of_norm_le hγ₁₂ u (le_of_lt (by simpa using hy))).symm
  have hW₁₃_sub : W₁ ⊆ W₃ := by
    rw [hW₁_eq_T]
    change T_u '' Metric.ball 0 γ₁ ⊆ ψStar '' Metric.ball 0 γ₃
    rw [← hT_img]
    exact Set.image_mono (Metric.ball_subset_ball (hγ₁₂.trans hγ₂₃).le)
  have hW₁_sub : W₁ ⊆ Metric.ball vBase Real.pi := hW₁₃_sub.trans hW₃_sub
  let g : Torus3 → ℝ := fun s ↦ (φ s) ^ 2 / (z - w (torusCoverE u, s))
  rw [show (W₃ \ W₁ : Set E3) = T_u '' (Metric.ball 0 γ₃ \ Metric.ball 0 γ₁) from hT_diff.symm]
  have hT_sub_pi : T_u '' (Metric.ball 0 γ₃ \ Metric.ball 0 γ₁) ⊆ Metric.ball vBase Real.pi :=
    hT_diff ▸ Set.sdiff_subset.trans hW₃_sub
  have hT_diff_on : ∀ y ∈ Metric.ball (0 : E3) γ₃ \ Metric.ball (0 : E3) γ₁,
      HasFDerivAt T_u (fderiv ℝ T_u y) y ∧ 0 < (fderiv ℝ T_u y).toLinearMap.det := fun y hy ↦
    ⟨(blendMap_hasFDerivAt hγ₁ hγ₁₂ hψ_an hu_rm
        (Metric.ball_subset_ball hγ₃m.le hy.1)).fderiv ▸
      blendMap_hasFDerivAt hγ₁ hγ₁₂ hψ_an hu_rm (Metric.ball_subset_ball hγ₃m.le hy.1),
      hT_det y (Metric.ball_subset_closedBall hy.1)⟩
  have hC_ann : (∫ s in torusCoverE '' (T_u '' (Metric.ball 0 γ₃ \ Metric.ball 0 γ₁)),
        ((φ s : ℂ) ^ 2 / ((z : ℂ) - w (torusCoverE u, s)))) =
      ((∫ s in torusCoverE '' (T_u '' (Metric.ball 0 γ₃ \ Metric.ball 0 γ₁)),
        g s ∂volume : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    congr 1; ext s; simp only [g]; push_cast; rfl
  rw [hC_ann,
    setIntegral_torusCoverE_blendAnnulus hT_sub_pi (hT_inj.mono Set.sdiff_subset) hT_diff_on g]
  have hval_ann : ∀ y : S_ann,
      complexAnnularIntegrand ΦC WC ΨC2 Jψ (ofRealE3CLM uBase)
          ((ofRealE3CLM u, (z : ℂ)), incAnn y) =
        (((fderiv ℝ T_u y.1).toLinearMap.det * g (torusCoverE (T_u y.1)) : ℝ) : ℂ) := by
    intro y
    have hy_m : y.1 ∈ Metric.ball (0 : E3) γ_m := Metric.closedBall_subset_ball hγ₃m y.2.1
    have hΨu := hΨ_real_eq u hu_rm y.1 hy_m
    have hΨb := hΨ_real_eq uBase (Metric.mem_ball_self hr_m) y.1 hy_m
    have hblendC : (incAnn y).2.1 • ΨC2 (ofRealE3CLM u, (incAnn y).1) +
        (1 - (incAnn y).2.1) • ΨC2 (ofRealE3CLM uBase, (incAnn y).1) =
          ofRealE3CLM (T_u y.1) := by
      change (incAnn y).2.1 • ΨC2 (ofRealE3CLM u, ofRealE3CLM y.1) +
          (1 - (incAnn y).2.1) • ΨC2 (ofRealE3CLM uBase, ofRealE3CLM y.1) = _
      rw [hΨu, hΨb]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofRealE3CLM_apply, incAnn,
        T_u, blendMap_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      push_cast; rfl
    have hmatC :
        (fun i j : Fin 3 ↦
          (incAnn y).2.1 * Jψ (ofRealE3CLM u, (incAnn y).1) (Pi.single j 1) i +
          (1 - (incAnn y).2.1) * Jψ (ofRealE3CLM uBase, (incAnn y).1) (Pi.single j 1) i +
          (incAnn y).2.2 j * (ΨC2 (ofRealE3CLM u, (incAnn y).1) i -
            ΨC2 (ofRealE3CLM uBase, (incAnn y).1) i)) =
        (fun i j : Fin 3 ↦
          ((fderiv ℝ T_u y.1 (euclidToFin3.symm (Pi.single j 1)) i : ℝ) : ℂ)) := by
      ext i j
      change (incAnn y).2.1 * Jψ (ofRealE3CLM u, ofRealE3CLM y.1) (Pi.single j 1) i +
          (1 - (incAnn y).2.1) * Jψ (ofRealE3CLM uBase, ofRealE3CLM y.1) (Pi.single j 1) i +
          (incAnn y).2.2 j * (ΨC2 (ofRealE3CLM u, ofRealE3CLM y.1) i -
            ΨC2 (ofRealE3CLM uBase, ofRealE3CLM y.1) i) = _
      rw [hJψ_real u hu_rm y.1 hy_m i j,
        hJψ_real uBase (Metric.mem_ball_self hr_m) y.1 hy_m i j, hΨu, hΨb,
        (blendMap_hasFDerivAt hγ₁ hγ₁₂ hψ_an hu_rm hy_m).fderiv]
      simp only [incAnn, ofRealE3CLM_apply, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul]
      push_cast; ring
    have hsum_w : sumElimC (ofRealE3CLM u, ofRealE3CLM (T_u y.1)) =
        fun k ↦ ((Sum.elim (euclidToFin3 u) (euclidToFin3 (T_u y.1)) k : ℝ) : ℂ) := by
      ext k; cases k <;> rfl
    have hofR_Tu : ofRealE3CLM (T_u y.1) = fun i ↦ (euclidToFin3 (T_u y.1) i : ℂ) := by
      ext i; rfl
    dsimp only [complexAnnularIntegrand]
    rw [hblendC, hmatC, det3C_eq_det_toMatrix (fderiv ℝ T_u y.1), hsum_w, hofR_Tu,
      hΦC_real (euclidToFin3 (T_u y.1)), hWC_real]
    have hφ_v : φ (torusCover (euclidToFin3 (T_u y.1))) = φ (torusCoverE (T_u y.1)) := by
      simp only [torusCoverE_def, Function.comp_def]
    have hw_v :
        w (torusCover (Sum.elim (euclidToFin3 u) (euclidToFin3 (T_u y.1)) ∘ Sum.inl),
          torusCover (Sum.elim (euclidToFin3 u) (euclidToFin3 (T_u y.1)) ∘ Sum.inr)) =
        w (torusCoverE u, torusCoverE (T_u y.1)) := by
      simp only [torusCoverE_def, Function.comp_def]; rfl
    rw [hφ_v, hw_v]
    simp only [g]
    push_cast; ring
  have hcont_ann : Continuous (fun y : S_ann ↦
      (fderiv ℝ T_u y.1).toLinearMap.det * g (torusCoverE (T_u y.1))) := by
    have hψ_u_c : ContinuousOn (fun y : E3 ↦ ψLift (u, y)) S_ann :=
      hψ_an.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy ↦ ⟨hu_rm, Metric.closedBall_subset_ball hγ₃m hy.1⟩
    have hψ_s_c : ContinuousOn (fun y : E3 ↦ ψLift (uBase, y)) S_ann :=
      hψ_an.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy ↦ ⟨Metric.mem_ball_self hr_m, Metric.closedBall_subset_ball hγ₃m hy.1⟩
    have hT_c : ContinuousOn T_u S_ann := by
      have hT_eq : T_u = fun y ↦
          radialBlend γ₁ γ₂ y • ψLift (u, y) +
            (1 - radialBlend γ₁ γ₂ y) • ψLift (uBase, y) :=
        funext fun y ↦ blendMap_def _ _ _ _ _ _
      rw [hT_eq]
      exact ((hbl.1.continuous.continuousOn).smul hψ_u_c).add
        ((continuousOn_const.sub hbl.1.continuous.continuousOn).smul hψ_s_c)
    have hDT_c : ContinuousOn (fderiv ℝ T_u) S_ann := by
      have hψu_an : AnalyticOnNhd ℝ (fun y' ↦ ψLift (u, y')) (Metric.ball 0 γ_m) :=
        fun y' hy' ↦ (hψ_an (u, y') ⟨hu_rm, hy'⟩).comp_of_eq
          ((analyticAt_const (v := u)).prod analyticAt_id) rfl
      have hψs_an : AnalyticOnNhd ℝ (fun y' ↦ ψLift (uBase, y')) (Metric.ball 0 γ_m) :=
        fun y' hy' ↦ (hψ_an (uBase, y') ⟨Metric.mem_ball_self hr_m, hy'⟩).comp_of_eq
          ((analyticAt_const (v := uBase)).prod analyticAt_id) rfl
      have hsub : S_ann ⊆ Metric.ball 0 γ_m := fun y hy ↦ Metric.closedBall_subset_ball hγ₃m hy.1
      have heq : Set.EqOn (fderiv ℝ T_u) (fun y ↦
          (radialBlend γ₁ γ₂ y • fderiv ℝ (fun y' ↦ ψLift (u, y')) y +
            (1 - radialBlend γ₁ γ₂ y) • fderiv ℝ (fun y' ↦ ψLift (uBase, y')) y) +
            (fderiv ℝ (radialBlend γ₁ γ₂) y).smulRight (ψLift (u, y) - ψLift (uBase, y)))
          S_ann := fun y hy ↦ (blendMap_hasFDerivAt hγ₁ hγ₁₂ hψ_an hu_rm (hsub hy)).fderiv
      refine ContinuousOn.congr ?_ heq
      have hsmulR : Continuous (fun p : (E3 →L[ℝ] ℝ) × E3 ↦ p.1.smulRight p.2) :=
        ((ContinuousLinearMap.smulRightL ℝ E3 E3).continuous.comp continuous_fst).clm_apply
          continuous_snd
      exact ((hbl.1.continuous.continuousOn.smul (hψu_an.fderiv.continuousOn.mono hsub)).add
        ((continuousOn_const.sub hbl.1.continuous.continuousOn).smul
          (hψs_an.fderiv.continuousOn.mono hsub))).add
        (hsmulR.continuousOn.comp (hbl.2.continuousOn.prodMk (hψ_u_c.sub hψ_s_c))
          fun _ _ ↦ Set.mem_univ _)
    have hdet_c : Continuous (fun y : S_ann ↦ (fderiv ℝ T_u y.1).toLinearMap.det) :=
      ContinuousLinearMap.continuous_det.comp (continuousOn_iff_continuous_domRestrict.mp hDT_c)
    have hT_k : Continuous (fun y : S_ann ↦ T_u y.1) :=
      continuousOn_iff_continuous_domRestrict.mp hT_c
    have hne : ∀ y : S_ann, z - w (torusCoverE u, torusCoverE (T_u y.1)) ≠ 0 := fun y ↦ by
      have hcov_ne : torusCoverE (T_u y.1) ≠ canonicalMaxPoint w (torusCoverE u) := by
        intro hmax_s
        have hψu0_mem : ψLift (u, 0) ∈ Metric.ball vBase Real.pi :=
          hW₁_sub ⟨0, Metric.mem_ball_self hγ₁, rfl⟩
        by_cases hy3 : ‖y.1‖ < γ₃
        · have hy_b : T_u y.1 ∈ W₃ \ W₁ :=
            hT_diff ▸ ⟨y.1, ⟨by simpa using hy3, y.2.2⟩, rfl⟩
          have hpt_eq : T_u y.1 = ψLift (u, 0) :=
            torusCoverE_injOn_ball vBase le_rfl (hW₃_sub hy_b.1) hψu0_mem
              (hmax_s.trans (hψ_chart u hu_rm).1.symm)
          exact hy_b.2 ⟨0, Metric.mem_ball_self hγ₁, hpt_eq.symm⟩
        · have hy_ge2 : γ₂ ≤ ‖y.1‖ := hγ₂₃.le.trans (not_lt.mp hy3)
          have hball_y : y.1 ∈ Metric.ball (0 : E3) γ_m :=
            Metric.closedBall_subset_ball hγ₃m y.2.1
          have hW₃_y : ψStar y.1 ∈ Metric.ball vBase Real.pi :=
            (hψ_chart uBase (Metric.mem_ball_self hr_m)).2.2.1 ⟨y.1, hball_y, rfl⟩
          have hcov_eq : torusCoverE (ψStar y.1) = torusCoverE (ψLift (u, 0)) := by
            have hbl_eq : T_u y.1 = ψStar y.1 := blendMap_eq_of_le_norm hγ₁₂ u hy_ge2
            rw [← hbl_eq, hmax_s, (hψ_chart u hu_rm).1]
          have hpt_eq : ψStar y.1 = ψLift (u, 0) :=
            torusCoverE_injOn_ball vBase le_rfl hW₃_y hψu0_mem hcov_eq
          obtain ⟨y', hy', hy'_eq⟩ := hW₁₃_sub ⟨0, Metric.mem_ball_self hγ₁, rfl⟩
          have hy_eq_y' : y.1 = y' :=
            (hψ_chart uBase (Metric.mem_ball_self hr_m)).2.1 hball_y
              (Metric.ball_subset_ball hγ₃m.le hy') (hpt_eq.trans hy'_eq.symm)
          exact hy3 (by simpa [hy_eq_y'] using hy')
      exact (sub_pos.mpr
        (((hψ_chart u hu_rm).2.2.2.2.2.2 (torusCoverE (T_u y.1)) hcov_ne).trans_le hzM)).ne'
    exact hdet_c.mul (((hφ.continuous.comp (continuous_torusCoverE.comp hT_k)).pow 2).div
      (continuous_const.sub (hw.continuous.comp
        (continuous_const.prodMk (continuous_torusCoverE.comp hT_k)))) hne)
  exact compactIntegralCLM_eq_setIntegral_ofReal hSann_comp _
    (fun y ↦ (fderiv ℝ T_u y).toLinearMap.det * g (torusCoverE (T_u y))) hval_ann hcont_ann

/-! ### Main fixed-boundary outer resolvent splitting -/

/-- Construction and joint real-analyticity of the fixed-boundary outer resolvent $\Omega_2(u, z)$
around $(u_*, M(p_*))$, supporting Lemma 2.4 and Lemma 2.8. -/
theorem exists_analytic_outer_resolvent {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    (hφ : ContMDiff torusModel 𝓘(ℝ) ω φ)
    (hw : ContMDiff (torusModel.prod torusModel) 𝓘(ℝ) ω w)
    {uBase : E3} {r_m γ_m γ₁ : ℝ} (hr_m : 0 < r_m) (hγ₁ : 0 < γ₁) (hγ₁m : γ₁ < γ_m)
    {ψLift : E3 × E3 → E3}
    (hψ_an : AnalyticOnNhd ℝ ψLift (Metric.ball uBase r_m ×ˢ Metric.ball 0 γ_m))
    (hψ_chart : ∀ u ∈ Metric.ball uBase r_m,
      torusCoverE (ψLift (u, 0)) = canonicalMaxPoint w (torusCoverE u) ∧
      Set.InjOn (fun y ↦ ψLift (u, y)) (Metric.ball 0 γ_m) ∧
      (fun y ↦ ψLift (u, y)) '' Metric.ball 0 γ_m ⊆ Metric.ball (ψLift (u, 0)) Real.pi ∧
      IsOpen ((fun y ↦ ψLift (u, y)) '' Metric.ball 0 γ_m) ∧
      (∀ y ∈ Metric.ball 0 γ_m,
        w (torusCoverE u, torusCoverE (ψLift (u, y))) =
          spectralMax w (torusCoverE u) - ‖y‖ ^ 2) ∧
      (∀ y ∈ Metric.ball 0 γ_m,
        (fderiv ℝ (fun y' ↦ ψLift (u, y')) y).IsInvertible ∧
        0 < (fderiv ℝ (fun y' ↦ ψLift (u, y')) y).toLinearMap.det) ∧
      (∀ q : Torus3, q ≠ canonicalMaxPoint w (torusCoverE u) →
        w (torusCoverE u, q) < spectralMax w (torusCoverE u))) :
    ∃ r₀ > 0, ∃ ρ_z > 0, ∃ Ω₂ : E3 × ℝ → ℝ,
      r₀ ≤ r_m ∧
      AnalyticOnNhd ℝ Ω₂
        (Metric.ball uBase r₀ ×ˢ Metric.ball (spectralMax w (torusCoverE uBase)) ρ_z) ∧
      (∀ u ∈ Metric.ball uBase r₀,
        spectralMax w (torusCoverE u) ∈ Metric.ball (spectralMax w (torusCoverE uBase)) ρ_z) ∧
      (∀ u ∈ Metric.ball uBase r₀,
        ∀ z ∈ Metric.ball (spectralMax w (torusCoverE uBase)) ρ_z,
        spectralMax w (torusCoverE u) ≤ z →
        IntegrableOn (fun s : Torus3 ↦ (φ s) ^ 2 / (z - w (torusCoverE u, s)))
          (torusCoverE '' ((fun y ↦ ψLift (u, y)) '' Metric.ball 0 γ₁))ᶜ volume ∧
        Ω₂ (u, z) =
          ∫ s in (torusCoverE '' ((fun y ↦ ψLift (u, y)) '' Metric.ball 0 γ₁))ᶜ,
            (φ s) ^ 2 / (z - w (torusCoverE u, s))) ∧
      (∀ u ∈ Metric.ball uBase r₀,
        ∀ z ∈ Metric.ball (spectralMax w (torusCoverE uBase)) ρ_z,
        spectralMax w (torusCoverE u) < z →
        omegaReal φ w (torusCoverE u) z =
          (∫ y in Metric.ball (0 : E3) γ₁,
            ((φ (torusCoverE (ψLift (u, y)))) ^ 2 *
              (fderiv ℝ (fun y' ↦ ψLift (u, y')) y).toLinearMap.det) /
              (‖y‖ ^ 2 + (z - spectralMax w (torusCoverE u)))) +
            Ω₂ (u, z)) := by
  let γ₂ : ℝ := (2 * γ₁ + γ_m) / 3
  let γ₃ : ℝ := (γ₁ + 2 * γ_m) / 3
  have hγ₁₂ : γ₁ < γ₂ := by dsimp [γ₂]; linarith
  have hγ₂₃ : γ₂ < γ₃ := by dsimp [γ₂, γ₃]; linarith
  have hγ₃m : γ₃ < γ_m := by dsimp [γ₃]; linarith
  let vBase : E3 := ψLift (uBase, 0)
  let ψStar : E3 → E3 := fun y ↦ ψLift (uBase, y)
  let W₃ : Set E3 := ψStar '' Metric.ball 0 γ₃
  have hψStar_open : IsOpen W₃ := by
    have hψStar_an : AnalyticOnNhd ℝ ψStar (Metric.ball 0 γ_m) := fun y hy ↦
      (hψ_an (uBase, y) ⟨Metric.mem_ball_self hr_m, hy⟩).comp_of_eq
        ((analyticAt_const (v := uBase)).prod (analyticAt_id (z := y))) rfl
    exact isOpen_image_of_analytic Metric.isOpen_ball
      (hψStar_an.mono (Metric.ball_subset_ball hγ₃m.le)) fun y hy ↦
      ((hψ_chart uBase (Metric.mem_ball_self hr_m)).2.2.2.2.2.1 y
        (Metric.ball_subset_ball hγ₃m.le hy)).1
  have hW₃_sub : W₃ ⊆ Metric.ball vBase Real.pi :=
    (Set.image_mono (Metric.ball_subset_ball hγ₃m.le)).trans
      (hψ_chart uBase (Metric.mem_ball_self hr_m)).2.2.1
  let φL : (Fin 3 → ℝ) → ℝ := φ ∘ torusCover
  let wL : (Fin 3 ⊕ Fin 3 → ℝ) → ℝ :=
    fun q ↦ w (torusCover (q ∘ Sum.inl), torusCover (q ∘ Sum.inr))
  have hφL_an : AnalyticOnNhd ℝ φL Set.univ :=
    contDiff_omega_iff_analyticOnNhd.mp
      (contMDiff_iff_contDiff.mp (hφ.comp (contMDiff_torusCover ω)))
  have hwL_an : AnalyticOnNhd ℝ wL Set.univ := by
    have hcm : ContMDiff 𝓘(ℝ, Fin 3 ⊕ Fin 3 → ℝ) 𝓘(ℝ) ω
        (fun q ↦ w (torusCover (inlRealCLM q), torusCover (inrRealCLM q))) :=
      hw.comp (((contMDiff_torusCover ω).comp (inlRealCLM.contDiff (n := ω)).contMDiff).prodMk
        ((contMDiff_torusCover ω).comp (inrRealCLM.contDiff (n := ω)).contMDiff))
    exact contDiff_omega_iff_analyticOnNhd.mp (contMDiff_iff_contDiff.mp hcm)
  obtain ⟨Wφ, _, hWφ_real, -, ΦC, hΦC, hΦC_real, -⟩ :=
    hφL_an.exists_complexification isOpen_univ
  obtain ⟨Ww, _, hWw_real, -, WC, hWC, hWC_real, -⟩ :=
    hwL_an.exists_complexification isOpen_univ
  obtain ⟨Wψ, ΨC2, Jψ, hΨ_mem, hΨJ_an, hΨ_real_eq, hJψ_real⟩ :=
    exists_complex_chart_data hψ_an
  have hBase_ne : ∀ x ∈ cubeBox vBase \ W₃,
      w (torusCoverE uBase, torusCoverE x) < spectralMax w (torusCoverE uBase) := by
    intro x hx
    have hx_ne : torusCoverE x ≠ canonicalMaxPoint w (torusCoverE uBase) := by
      intro hcov
      have hv0 : torusCoverE vBase = canonicalMaxPoint w (torusCoverE uBase) :=
        (hψ_chart uBase (Metric.mem_ball_self hr_m)).1
      have hxeq : x = vBase := eq_of_mem_cubeBox_and_ball_of_torusCoverE_eq hx.1
        (Metric.mem_ball_self Real.pi_pos) (hcov.trans hv0.symm)
      exact hx.2 (hxeq ▸ ⟨0, Metric.mem_ball_self (by linarith), rfl⟩)
    exact (hψ_chart uBase (Metric.mem_ball_self hr_m)).2.2.2.2.2.2 (torusCoverE x) hx_ne
  obtain ⟨outerC, houterC_an, houterC_eq⟩ := exists_complex_outer_part hφ hw hΦC hWC
    (fun x ↦ (hWφ_real x).mpr (Set.mem_univ _)) (fun x ↦ hΦC_real x (Set.mem_univ _))
    (fun q ↦ (hWw_real q).mpr (Set.mem_univ _)) (fun q ↦ hWC_real q (Set.mem_univ _))
    hψStar_open hW₃_sub hBase_ne
  obtain ⟨annularC, hannularC_an, hannularC_eq⟩ := exists_complex_annular_part hφ hw hΦC hWC
    (fun x ↦ (hWφ_real x).mpr (Set.mem_univ _)) (fun x ↦ hΦC_real x (Set.mem_univ _))
    (fun q ↦ (hWw_real q).mpr (Set.mem_univ _)) (fun q ↦ hWC_real q (Set.mem_univ _))
    hr_m hγ₁ hγ₁₂ hγ₂₃ hγ₃m hψ_an hψ_chart hΨ_mem hΨJ_an hΨ_real_eq hJψ_real
  let realEmbed : E3 × ℝ →L[ℝ] (Fin 3 → ℂ) × ℂ := ofRealE3CLM.prodMap Complex.ofRealCLM
  let Ω₂ : E3 × ℝ → ℝ := fun uz ↦ (outerC (realEmbed uz) + annularC (realEmbed uz)).re
  have hΩ₂_an : AnalyticAt ℝ Ω₂ (uBase, spectralMax w (torusCoverE uBase)) :=
    (Complex.reCLM.analyticAt _).comp
      (((houterC_an.add hannularC_an).restrictScalars (𝕜 := ℝ)).comp_of_eq
        (realEmbed.analyticAt _) rfl)
  obtain ⟨r_b, hr_b_pos, hr_b_le, hblend⟩ := exists_blend_ball_bijection hr_m hγ₁ hγ₁₂ hγ₂₃ hγ₃m
    hψ_an (hψ_chart uBase (Metric.mem_ball_self hr_m)).2.1
    (hψ_chart uBase (Metric.mem_ball_self hr_m)).2.2.2.2.2.1
  have hev_an : ∀ᶠ uz in 𝓝 (uBase, spectralMax w (torusCoverE uBase)), AnalyticAt ℝ Ω₂ uz :=
    (isOpen_analyticAt ℝ Ω₂).mem_nhds hΩ₂_an
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := Metric.mem_nhds_iff.mp hev_an
  let ρ_z : ℝ := ε₀ / 2
  have hρ_z_pos : 0 < ρ_z := half_pos hε₀_pos
  have hM_cont : ContinuousAt (fun u : E3 ↦ spectralMax w (torusCoverE u)) uBase :=
    (continuous_spectralMax hw.continuous).continuousAt.comp continuous_torusCoverE.continuousAt
  obtain ⟨r_M, hr_M_pos, hr_M_sub⟩ := Metric.mem_nhds_iff.mp
    (hM_cont.tendsto.eventually (Metric.ball_mem_nhds _ hρ_z_pos))
  let r₀ : ℝ := min r_b (min (ε₀ / 2) r_M)
  have hr₀_pos : 0 < r₀ := lt_min hr_b_pos (lt_min (half_pos hε₀_pos) hr_M_pos)
  have hr₀_rm : r₀ ≤ r_m := (min_le_left _ _).trans hr_b_le
  have hcompl_eq : ∀ u ∈ Metric.ball uBase r₀,
      ∀ z ∈ Metric.ball (spectralMax w (torusCoverE uBase)) ρ_z,
      spectralMax w (torusCoverE u) ≤ z →
      IntegrableOn (fun s : Torus3 ↦ (φ s) ^ 2 / (z - w (torusCoverE u, s)))
        (torusCoverE '' ((fun y ↦ ψLift (u, y)) '' Metric.ball 0 γ₁))ᶜ volume ∧
      Ω₂ (u, z) =
        ∫ s in (torusCoverE '' ((fun y ↦ ψLift (u, y)) '' Metric.ball 0 γ₁))ᶜ,
          (φ s) ^ 2 / (z - w (torusCoverE u, s)) := by
    intro u hu z _ hzM
    have hu_rb : u ∈ Metric.ball uBase r_b := Metric.ball_subset_ball (min_le_left _ _) hu
    have hu_rm : u ∈ Metric.ball uBase r_m := Metric.ball_subset_ball hr₀_rm hu
    obtain ⟨hT_inj, hT_img, hT_diff, hT_det⟩ := hblend u hu_rb
    let T_u := blendMap ψLift uBase γ₁ γ₂ u
    let W₁ := (fun y ↦ ψLift (u, y)) '' Metric.ball (0 : E3) γ₁
    have hW₁_eq_T : W₁ = T_u '' Metric.ball 0 γ₁ := Set.image_congr fun y hy ↦
      (blendMap_eq_of_norm_le hγ₁₂ u (le_of_lt (by simpa using hy))).symm
    have hW₁₃_sub : W₁ ⊆ W₃ := by
      rw [hW₁_eq_T]
      change T_u '' Metric.ball 0 γ₁ ⊆ ψStar '' Metric.ball 0 γ₃
      rw [← hT_img]
      exact Set.image_mono (Metric.ball_subset_ball (hγ₁₂.trans hγ₂₃).le)
    have hW₁_open : IsOpen W₁ := by
      have hψu_an : AnalyticOnNhd ℝ (fun y ↦ ψLift (u, y)) (Metric.ball 0 γ_m) := fun y hy ↦
        (hψ_an (u, y) ⟨hu_rm, hy⟩).comp_of_eq ((analyticAt_const (v := u)).prod analyticAt_id) rfl
      exact isOpen_image_of_analytic Metric.isOpen_ball
        (hψu_an.mono (Metric.ball_subset_ball hγ₁m.le))
        fun y hy ↦ ((hψ_chart u hu_rm).2.2.2.2.2.1 y (Metric.ball_subset_ball hγ₁m.le hy)).1
    let g : Torus3 → ℝ := fun s ↦ (φ s) ^ 2 / (z - w (torusCoverE u, s))
    have hden_compl_ne : ∀ s ∈ (torusCoverE '' W₁)ᶜ, z - w (torusCoverE u, s) ≠ 0 := fun s hs ↦ by
      have hs_ne : s ≠ canonicalMaxPoint w (torusCoverE u) := fun heq ↦
        hs ⟨ψLift (u, 0), ⟨0, Metric.mem_ball_self hγ₁, rfl⟩, by rw [(hψ_chart u hu_rm).1, heq]⟩
      exact (sub_pos.mpr
        (((hψ_chart u hu_rm).2.2.2.2.2.2 s hs_ne).trans_le hzM)).ne'
    have hg_int_compl : IntegrableOn g (torusCoverE '' W₁)ᶜ volume :=
      (ContinuousOn.div (hφ.continuous.pow 2).continuousOn
        (continuous_const.sub
          (hw.continuous.comp (continuous_const.prodMk continuous_id))).continuousOn
        hden_compl_ne).integrableOn_compact
          (isOpen_image_torusCoverE hW₁_open).isClosed_compl.isCompact
    have hcov_inj3 : Set.InjOn torusCoverE W₃ := (torusCoverE_injOn_ball vBase le_rfl).mono hW₃_sub
    have hcompl_split : (torusCoverE '' W₁)ᶜ =
        (torusCoverE '' W₃)ᶜ ∪ torusCoverE '' (W₃ \ W₁) := by
      rw [Set.InjOn.image_sdiff hcov_inj3, Set.inter_eq_self_of_subset_right hW₁₃_sub]
      ext s
      have hsub_cov := Set.image_mono (f := torusCoverE) hW₁₃_sub
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_sdiff]
      refine ⟨fun h ↦ (em (s ∈ torusCoverE '' W₃)).elim (fun h3 ↦ Or.inr ⟨h3, h⟩) Or.inl,
        fun h h1 ↦ ?_⟩
      rcases h with h3 | ⟨_, h1'⟩
      · exact h3 (hsub_cov h1)
      · exact h1' h1
    have hg_split : ∫ s in (torusCoverE '' W₁)ᶜ, g s ∂volume =
        ∫ s in (torusCoverE '' W₃)ᶜ, g s ∂volume +
          ∫ s in torusCoverE '' (W₃ \ W₁), g s ∂volume := by
      have hdisj : Disjoint (torusCoverE '' W₃)ᶜ (torusCoverE '' (W₃ \ W₁)) :=
        (disjoint_iff_inter_eq_empty.mpr (Set.compl_inter_self (torusCoverE '' W₃))).mono_right
          (by rw [Set.InjOn.image_sdiff hcov_inj3]; exact Set.sdiff_subset)
      have hmeas : MeasurableSet (torusCoverE '' (W₃ \ W₁)) :=
        measurableSet_image_torusCoverE_of_subset_ball le_rfl
          (hψStar_open.measurableSet.diff hW₁_open.measurableSet) (Set.sdiff_subset.trans hW₃_sub)
      rw [hcompl_split, MeasureTheory.setIntegral_union hdisj hmeas
        (hg_int_compl.mono_set (hcompl_split ▸ Set.subset_union_left))
        (hg_int_compl.mono_set (hcompl_split ▸ Set.subset_union_right))]
    have hne_out : ∀ x ∈ cubeBox vBase \ W₃, z - w (torusCoverE u, torusCoverE x) ≠ 0 := by
      intro x hx heq
      have hcov : torusCoverE x = canonicalMaxPoint w (torusCoverE u) := by
        by_contra hne_max
        linarith [(hψ_chart u hu_rm).2.2.2.2.2.2 (torusCoverE x) hne_max, sub_eq_zero.mp heq]
      obtain ⟨x', hx', hx'_eq⟩ := hW₁₃_sub ⟨0, Metric.mem_ball_self hγ₁, rfl⟩
      dsimp only at hx'_eq
      have hcov_eq : torusCoverE x = torusCoverE (ψStar x') := by
        rw [hcov, ← (hψ_chart u hu_rm).1, ← hx'_eq]
      have hxeq : x = ψStar x' :=
        eq_of_mem_cubeBox_and_ball_of_torusCoverE_eq hx.1 (hW₃_sub ⟨x', hx', rfl⟩) hcov_eq
      exact hx.2 (hxeq ▸ ⟨x', hx', rfl⟩)
    have hsumC : ((∫ s in (torusCoverE '' W₁)ᶜ, g s ∂volume : ℝ) : ℂ) =
        outerC (realEmbed (u, z)) + annularC (realEmbed (u, z)) := by
      have hout := houterC_eq u z hne_out
      have hann := hannularC_eq u z hu_rm hzM hT_inj hT_img hT_diff hT_det
      have hout' : outerC (ofRealE3CLM u, (z : ℂ)) =
          ((∫ s in (torusCoverE '' W₃)ᶜ, g s ∂volume : ℝ) : ℂ) := by
        rw [hout, ← integral_complex_ofReal]
        congr 1; ext s; simp only [g]; push_cast; rfl
      have hann' : annularC (ofRealE3CLM u, (z : ℂ)) =
          ((∫ s in torusCoverE '' (W₃ \ W₁), g s ∂volume : ℝ) : ℂ) := by
        rw [hann, ← integral_complex_ofReal]
        congr 1; ext s; simp only [g]; push_cast; rfl
      change _ = outerC (ofRealE3CLM u, (z : ℂ)) + annularC (ofRealE3CLM u, (z : ℂ))
      rw [hout', hann', ← Complex.ofReal_add, ← hg_split]
    refine ⟨hg_int_compl, ?_⟩
    dsimp only [Ω₂]
    rw [← hsumC, Complex.ofReal_re]
  refine ⟨r₀, hr₀_pos, ρ_z, hρ_z_pos, Ω₂, hr₀_rm, fun uz huz ↦ ?_, fun u hu ↦ ?_, hcompl_eq, ?_⟩
  · apply hε₀_sub
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(Metric.mem_ball.mp huz.1).trans_le
        ((min_le_right _ _).trans ((min_le_left _ _).trans (half_le_self hε₀_pos.le))),
      (Metric.mem_ball.mp huz.2).trans (by dsimp [ρ_z]; linarith)⟩
  · exact hr_M_sub (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hu)
  · intro u hu z hz hzM
    have hu_rm : u ∈ Metric.ball uBase r_m := Metric.ball_subset_ball hr₀_rm hu
    let W₁ := (fun y ↦ ψLift (u, y)) '' Metric.ball (0 : E3) γ₁
    have hW₁_open : IsOpen W₁ := by
      have hψu_an : AnalyticOnNhd ℝ (fun y ↦ ψLift (u, y)) (Metric.ball 0 γ_m) := fun y hy ↦
        (hψ_an (u, y) ⟨hu_rm, hy⟩).comp_of_eq ((analyticAt_const (v := u)).prod analyticAt_id) rfl
      exact isOpen_image_of_analytic Metric.isOpen_ball
        (hψu_an.mono (Metric.ball_subset_ball hγ₁m.le))
        fun y hy ↦ ((hψ_chart u hu_rm).2.2.2.2.2.1 y (Metric.ball_subset_ball hγ₁m.le hy)).1
    let g : Torus3 → ℝ := fun s ↦ (φ s) ^ 2 / (z - w (torusCoverE u, s))
    have hnot : z ∉ Set.Icc (spectralMin w (torusCoverE u)) (spectralMax w (torusCoverE u)) :=
      fun h ↦ not_lt_of_ge h.2 hzM
    have hw_slice : Continuous (dispersionSlice w (torusCoverE u)) := by
      rw [dispersionSlice_def]
      exact hw.continuous.comp (continuous_const.prodMk continuous_id)
    have hint_all : Integrable g volume :=
      integrable_omegaReal_of_notMem_Icc hφ.continuous hw_slice hnot
    rw [omegaReal_def,
      ← integral_add_compl (isOpen_image_torusCoverE hW₁_open).measurableSet hint_all,
      (hcompl_eq u hu z hz hzM.le).2]
    congr 1
    have hW₁_pi : W₁ ⊆ Metric.ball (ψLift (u, 0)) Real.pi :=
      (Set.image_mono (Metric.ball_subset_ball hγ₁m.le)).trans (hψ_chart u hu_rm).2.2.1
    have hW₁_inj : Set.InjOn (fun y ↦ ψLift (u, y)) (Metric.ball 0 γ₁) :=
      (hψ_chart u hu_rm).2.1.mono (Metric.ball_subset_ball hγ₁m.le)
    have hW₁_diff : ∀ y ∈ Metric.ball (0 : E3) γ₁,
        HasFDerivAt (fun y' ↦ ψLift (u, y')) (fderiv ℝ (fun y' ↦ ψLift (u, y')) y) y ∧
          0 < (fderiv ℝ (fun y' ↦ ψLift (u, y')) y).toLinearMap.det := fun y hy ↦ by
      have hy_m : y ∈ Metric.ball (0 : E3) γ_m := Metric.ball_subset_ball hγ₁m.le hy
      have hψu_an : AnalyticAt ℝ (fun y' ↦ ψLift (u, y')) y :=
        (hψ_an (u, y) ⟨hu_rm, hy_m⟩).comp_of_eq ((analyticAt_const (v := u)).prod analyticAt_id) rfl
      exact ⟨hψu_an.differentiableAt.hasFDerivAt, ((hψ_chart u hu_rm).2.2.2.2.2.1 y hy_m).2⟩
    rw [setIntegral_torusCoverE_morseBall hW₁_pi hW₁_inj hW₁_diff g]
    refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y hy ↦ ?_
    have hnorm := (hψ_chart u hu_rm).2.2.2.2.1 y (Metric.ball_subset_ball hγ₁m.le hy)
    dsimp only [g]
    rw [hnorm]
    ring_nf

end Papers.arxiv_1412_0598

end
