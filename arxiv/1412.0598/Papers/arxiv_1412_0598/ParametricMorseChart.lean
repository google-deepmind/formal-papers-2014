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

public import Papers.arxiv_1412_0598.CriticalPointAndMorse
public import TauCeti.Analysis.Calculus.Morse.NormalForm

import Mathlib.Analysis.Analytic.ChangeOrigin
import TauCeti.Analysis.Analytic.IntervalIntegral
import TauCeti.Analysis.Analytic.Inverse

/-!
# Parametric Real-Analytic Morse Chart

This module establishes the parametric real-analytic Morse lemma used in Lemma 2.4
of the paper: near any point $p_* = \mathrm{torusCoverE}(u_*)$ in the neighborhood
$U_\delta(p_0)$ of Lemma 2.1, there is a jointly real-analytic local
coordinate chart $\psi_{\mathrm{Lift}}(u, y)$ mapping $(u, 0)$ to a lift of $\mathbf{q}_0(p)$ with
strictly positive Jacobian determinant such that
$w(\mathrm{torusCoverE}(u), \mathrm{torusCoverE}(\psi_{\mathrm{Lift}}(u, y))) = M(p) - \|y\|^2$.

## Main declarations

* `Papers.arxiv_1412_0598.analyticAt_hessianAverage_param`: joint real-analyticity of the
  parameterized averaged Hessian.
* `Papers.arxiv_1412_0598.exists_parametric_analytic_morse_chart`: the parametric real-analytic
  Morse chart with positive Jacobian determinant and canonical quadratic normal form
  $M(p) - \|y\|^2$.

## Source correspondence

* `arXiv:1412.0598v1`, `LDD_JMAA.tex`, Section 2, Proof of Lemma 2.4
  (lines 645–657).
-/

public section

noncomputable section

namespace Papers.arxiv_1412_0598

open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ContDiff Manifold ENNReal InnerProductSpace

/-- Joint real-analyticity of the parameterized averaged Hessian: if `g : P × E → F` is
real-analytic at `(a, x)` between Banach spaces, then
`(p, v) ↦ TauCeti.hessianAverage (fun y ↦ g (pv.1, y)) x pv.2` is real-analytic at `(a, 0)`. -/
theorem analyticAt_hessianAverage_param {P E F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : P × E → F} {a : P} {x : E} (hg : AnalyticAt ℝ g (a, x)) :
    AnalyticAt ℝ (fun pv : P × E ↦ TauCeti.hessianAverage (fun y ↦ g (pv.1, y)) x pv.2)
      (a, 0) := by
  let H : P × E → (E →L[ℝ] E →L[ℝ] F) :=
    fun py ↦ fderiv ℝ (fderiv ℝ (fun y ↦ g (py.1, y))) py.2
  have hD : ContDiffAt ℝ ω (fun py : P × E ↦ fderiv ℝ (fun y ↦ g (py.1, y)) py.2) (a, x) := by
    refine ContDiffAt.fderiv (n := ω) (f := fun py : P × E ↦ fun y : E ↦ g (py.1, y)) ?_
      contDiffAt_snd (by simp)
    exact (hg.contDiffAt (n := ω)).comp ((a, x), x)
      ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  have hDD : ContDiffAt ℝ ω H (a, x) := by
    refine ContDiffAt.fderiv (n := ω) (f := fun py : P × E ↦ fderiv ℝ (fun y ↦ g (py.1, y))) ?_
      contDiffAt_snd (by simp)
    exact hD.comp ((a, x), x)
      ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  have hH_an : AnalyticAt ℝ H (a, x) := hDD.analyticAt
  let f : ℝ × (P × E) → (E →L[ℝ] E →L[ℝ] F) := fun sq ↦ sq.1 • H sq.2
  have hf_an : AnalyticAt ℝ f (0, (a, x)) :=
    (analyticAt_fst (p := ((0 : ℝ), (a, x)))).smul
      (hH_an.comp_of_eq (analyticAt_snd (p := ((0 : ℝ), (a, x)))) rfl)
  obtain ⟨ps, r, hps⟩ := hf_an
  let L₁ : (ℝ × (P × E)) →L[ℝ] (ℝ × (P × E)) :=
    (ContinuousLinearMap.fst ℝ ℝ (P × E)).prod 0
  let L₀ : (ℝ × (P × E)) →L[ℝ] (ℝ × (P × E)) :=
    (0 : (ℝ × (P × E)) →L[ℝ] ℝ).prod
      (((ContinuousLinearMap.fst ℝ P E).comp (ContinuousLinearMap.snd ℝ ℝ (P × E))).prod 0)
  let L₂ : (ℝ × (P × E)) →L[ℝ] (ℝ × (P × E)) :=
    (0 : (ℝ × (P × E)) →L[ℝ] ℝ).prod
      ((0 : (ℝ × (P × E)) →L[ℝ] P).prod
        ((ContinuousLinearMap.snd ℝ P E).comp (ContinuousLinearMap.snd ℝ ℝ (P × E))))
  let L : ℝ → (ℝ × (P × E)) →L[ℝ] (ℝ × (P × E)) := fun t ↦ (1 - t) • L₁ + L₀ + t • L₂
  have hL_cont : Continuous L :=
    (((continuous_const.sub continuous_id).smul continuous_const).add continuous_const).add
      (continuous_id.smul continuous_const)
  have hL_meas : AEStronglyMeasurable L (volume.restrict (Set.uIoc 0 1)) :=
    hL_cont.aestronglyMeasurable
  have hL_norm : ∀ᵐ t, t ∈ Set.uIoc (0 : ℝ) 1 → ‖L t‖ ≤ 1 := by
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    rw [one_mul]
    have hL_apply : L t z = ((1 - t) * z.1, (z.2.1, t • z.2.2)) := by
      ext <;> simp [L, L₁, L₀, L₂, smul_eq_mul]
    rw [hL_apply]
    have hfst : ‖(1 - t) * z.1‖ ≤ ‖z‖ := by
      calc ‖(1 - t) * z.1‖ = |1 - t| * ‖z.1‖ := by simp [Real.norm_eq_abs]
        _ ≤ 1 * ‖z.1‖ := mul_le_mul_of_nonneg_right
            (by rw [abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1]) (norm_nonneg _)
        _ = ‖z.1‖ := one_mul _
        _ ≤ ‖z‖ := norm_fst_le z
    have hsnd : ‖(z.2.1, t • z.2.2)‖ ≤ ‖z‖ := by
      have h2 : ‖t • z.2.2‖ ≤ ‖z.2‖ := by
        calc ‖t • z.2.2‖ = |t| * ‖z.2.2‖ := norm_smul t z.2.2
          _ ≤ 1 * ‖z.2.2‖ := mul_le_mul_of_nonneg_right
              (by rw [abs_of_nonneg ht.1.le]; exact ht.2) (norm_nonneg _)
          _ = ‖z.2.2‖ := one_mul _
          _ ≤ ‖z.2‖ := norm_snd_le z.2
      exact (max_le (norm_fst_le z.2) h2).trans (norm_snd_le z)
    exact max_le hfst hsnd
  have hInt := hps.intervalIntegral_comp hL_meas hL_norm
  obtain ⟨ε_nn, hε_pos_nn, hε_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hInt.r_pos
  have hε_coe_pos : 0 < (ε_nn : ℝ) := by exact_mod_cast hε_pos_nn
  let ε : ℝ := (ε_nn : ℝ) / 2
  have hε_pos : 0 < ε := half_pos hε_coe_pos
  have hmem : (ε, (a, x)) ∈ Metric.eball ((0 : ℝ), (a, x)) r := by
    rw [Metric.mem_eball, edist_dist]
    have hd : dist (ε, (a, x)) ((0 : ℝ), (a, x)) = ε := by
      simp [Prod.dist_eq, abs_of_pos hε_pos, hε_pos.le]
    rw [hd]
    calc ENNReal.ofReal ε < ENNReal.ofReal (ε_nn : ℝ) :=
          (ENNReal.ofReal_lt_ofReal_iff hε_coe_pos).mpr (half_lt_self hε_coe_pos)
      _ = (ε_nn : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
      _ < r := hε_lt
  have han_eval : AnalyticAt ℝ
      (fun sq ↦ ∫ t in (0 : ℝ)..1, f ((0, (a, x)) + L t (sq - (0, (a, x))))) (ε, (a, x)) :=
    hInt.analyticAt_of_mem hmem
  let emb : P × E → ℝ × (P × E) := fun pv ↦ (ε, (pv.1, x + pv.2))
  have hemb_an : AnalyticAt ℝ emb (a, 0) :=
    analyticAt_const.prod (analyticAt_fst.prod (analyticAt_const.add analyticAt_snd))
  have hemb_val : emb (a, 0) = (ε, (a, x)) := by simp [emb]
  have han_comp : AnalyticAt ℝ
      (fun pv : P × E ↦ (2 * ε⁻¹) •
        ∫ t in (0 : ℝ)..1, f ((0, (a, x)) + L t (emb pv - (0, (a, x))))) (a, 0) :=
    (analyticAt_const (v := 2 * ε⁻¹)).smul (han_eval.comp_of_eq hemb_an hemb_val)
  refine han_comp.congr ?_
  filter_upwards with pv
  rw [← intervalIntegral.integral_smul, TauCeti.hessianAverage_eq_integral_Icc]
  dsimp only
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have harg : (0, (a, x)) + L t (emb pv - (0, (a, x))) =
      ((1 - t) * ε, (pv.1, x + t • pv.2)) := by
    ext <;> simp [L, L₁, L₀, L₂, emb, smul_eq_mul]
  rw [harg]
  dsimp only [f, H]
  rw [smul_smul]
  have hcoef : 2 * ε⁻¹ * ((1 - t) * ε) = 2 * (1 - t) := by
    field_simp [hε_pos.ne']
  rw [hcoef]

private def coord0Reflect : E3 ≃L[ℝ] E3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ euclidToFin3.symm fun i ↦ if i = 0 then -x i else x i
      invFun := fun x ↦ euclidToFin3.symm fun i ↦ if i = 0 then -x i else x i
      left_inv := fun x ↦ by ext i; simp only [euclidToFin3_symm_apply]; split_ifs <;> simp
      right_inv := fun x ↦ by ext i; simp only [euclidToFin3_symm_apply]; split_ifs <;> simp
      map_add' := fun x y ↦ by
        ext i; simp only [euclidToFin3_symm_apply, PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun c x ↦ by
        ext i
        simp only [euclidToFin3_symm_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }

@[simp]
private theorem coord0Reflect_apply (x : E3) (i : Fin 3) :
    coord0Reflect x i = if i = 0 then -x i else x i := by
  change (euclidToFin3.symm fun j ↦ if j = 0 then -x j else x j) i = _
  rw [euclidToFin3_symm_apply]

private theorem norm_coord0Reflect (x : E3) : ‖coord0Reflect x‖ = ‖x‖ := by
  have hsq : ‖coord0Reflect x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coord0Reflect_apply]
    split_ifs <;> ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem det_coord0Reflect : (coord0Reflect : E3 →L[ℝ] E3).toLinearMap.det = -1 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b (coord0Reflect : E3 →L[ℝ] E3).toLinearMap =
      Matrix.diagonal ![(-1 : ℝ), 1, 1] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp only [b, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe,
      ContinuousLinearEquiv.coe_coe, coord0Reflect_apply, PiLp.single_apply, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;> simp
  rw [hmat, Matrix.det_diagonal]
  simp [Fin.prod_univ_three]

private theorem isInvertible_of_det_pos {L : E3 →L[ℝ] E3} (hdet : 0 < L.toLinearMap.det) :
    L.IsInvertible := by
  have hunit : IsUnit L.toLinearMap :=
    (LinearMap.isUnit_iff_isUnit_det L.toLinearMap).mpr (isUnit_iff_ne_zero.mpr hdet.ne')
  obtain ⟨u, hu⟩ := hunit
  have hbij : Function.Bijective L.toLinearMap := by
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨(u⁻¹ : (E3 →ₗ[ℝ] E3)ˣ).val y, ?_⟩⟩
    · have h1 : ((u⁻¹ : (E3 →ₗ[ℝ] E3)ˣ).val) (L.toLinearMap x) =
          ((u⁻¹ : (E3 →ₗ[ℝ] E3)ˣ).val) (L.toLinearMap y) := congrArg _ hxy
      rw [← hu] at h1
      change ((u⁻¹ * u : (E3 →ₗ[ℝ] E3)ˣ).val) x = ((u⁻¹ * u : (E3 →ₗ[ℝ] E3)ˣ).val) y at h1
      simpa using h1
    · rw [← hu]
      change ((u * u⁻¹ : (E3 →ₗ[ℝ] E3)ˣ).val) y = y
      simp
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap hbij).toContinuousLinearEquiv, rfl⟩

private theorem exists_positive_det_sylvester_equiv {B₀ : E3 →L[ℝ] E3 →L[ℝ] ℝ}
    (hsymm : ∀ x y, B₀ x y = B₀ y x)
    (hpos : ∀ x : E3, x ≠ 0 → 0 < B₀ x x) :
    ∃ T₀ : E3 ≃L[ℝ] E3,
      0 < (T₀ : E3 →L[ℝ] E3).toLinearMap.det ∧
      ∀ v : E3, (2 : ℝ)⁻¹ * B₀ v v = ‖T₀ v‖ ^ 2 := by
  let g : E3 → ℝ := fun x ↦ (2 : ℝ)⁻¹ * B₀ x x
  have hsymm' : B₀.flip = B₀ := by ext x y; exact hsymm y x
  have hg_cd : ContDiff ℝ 2 g := contDiff_const.mul (B₀.contDiff.clm_apply contDiff_id)
  have hfd1 : ∀ x : E3, HasFDerivAt g (B₀ x) x := fun x ↦ by
    have h1 : HasFDerivAt (fun y : E3 ↦ B₀ y y)
        ((B₀ x).comp (ContinuousLinearMap.id ℝ E3) + B₀.flip x) x :=
      (B₀.hasFDerivAt).clm_apply (hasFDerivAt_id x)
    convert h1.const_mul ((2 : ℝ)⁻¹) using 1
    ext v
    simp only [hsymm', add_apply, ContinuousLinearMap.comp_id, smul_apply, smul_eq_mul]
    ring
  have hfd2 : fderiv ℝ (fderiv ℝ g) 0 = B₀ := by
    rw [show fderiv ℝ g = fun x ↦ B₀ x from funext fun x ↦ (hfd1 x).fderiv]
    exact B₀.fderiv
  have hidx : TauCeti.morseIndex g 0 = 0 := by
    refine TauCeti.morseIndex_eq_zero_of_posDef fun x hx ↦ ?_
    rw [TauCeti.hessianQuadraticForm_apply, hfd2]
    exact hpos x hx
  have hinv : (fderiv ℝ (fderiv ℝ g) 0).IsInvertible := by
    rw [hfd2]
    exact ContinuousLinearMap.isInvertible_of_pos hpos
  obtain ⟨T₁, hT₁⟩ :=
    TauCeti.exists_continuousLinearEquiv_inv_two_mul_fderiv_fderiv_eq_sum hg_cd.contDiffAt hinv
  have hfr3 : Module.finrank ℝ E3 = 3 := by simp
  let eFin : EuclideanSpace ℝ (Fin (Module.finrank ℝ E3)) ≃L[ℝ] E3 :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun x ↦ euclidToFin3.symm fun i ↦ x (Fin.cast hfr3.symm i)
        invFun := fun y ↦ (PiLp.continuousLinearEquiv 2 ℝ
          (fun _ : Fin (Module.finrank ℝ E3) ↦ ℝ)).symm fun j ↦ y (Fin.cast hfr3 j)
        left_inv := fun x ↦ by ext j; simp
        right_inv := fun y ↦ by ext i; simp
        map_add' := fun x y ↦ by ext i; simp
        map_smul' := fun c x ↦ by ext i; simp }
  let T₂ : E3 ≃L[ℝ] E3 := T₁.trans eFin
  have hT₂_norm : ∀ v : E3, (2 : ℝ)⁻¹ * B₀ v v = ‖T₂ v‖ ^ 2 := fun v ↦ by
    have h1 := hT₁ v
    rw [hfd2, hidx] at h1
    simp only [not_lt_zero, ↓reduceIte, one_mul] at h1
    rw [h1, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_bij (fun j _ ↦ Fin.cast hfr3 j) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.cast_injective hfr3 h)
      (fun i _ ↦ ⟨Fin.cast hfr3.symm i, Finset.mem_univ _, by simp⟩) fun j _ ↦ ?_
    simp [T₂, eFin]
  have hdet_ne : (T₂ : E3 →L[ℝ] E3).toLinearMap.det ≠ 0 := by
    intro h0
    have hmul : (T₂ : E3 →L[ℝ] E3).toLinearMap.det *
        (T₂.symm : E3 →L[ℝ] E3).toLinearMap.det = 1 := by
      rw [← LinearMap.det_comp]
      have hcomp : (T₂ : E3 →L[ℝ] E3).toLinearMap.comp (T₂.symm : E3 →L[ℝ] E3).toLinearMap =
          LinearMap.id := by ext x; simp
      rw [hcomp, LinearMap.det_id]
    rw [h0, zero_mul] at hmul
    exact zero_ne_one hmul
  rcases lt_or_gt_of_ne hdet_ne with hneg | hpos_det
  · refine ⟨T₂.trans coord0Reflect, ?_, fun v ↦ ?_⟩
    · have hcomp : ((T₂.trans coord0Reflect : E3 ≃L[ℝ] E3) : E3 →L[ℝ] E3).toLinearMap =
          (coord0Reflect : E3 →L[ℝ] E3).toLinearMap.comp (T₂ : E3 →L[ℝ] E3).toLinearMap := rfl
      rw [hcomp, LinearMap.det_comp, det_coord0Reflect]
      linarith
    · simp only [ContinuousLinearEquiv.trans_apply, norm_coord0Reflect, hT₂_norm v]
  · exact ⟨T₂, hpos_det, hT₂_norm⟩

/-- Constructs an analytic local coordinate map `Φ : E3 × E3 → E3` sending `(u, 0) ↦ 0` with
positive-determinant vertical derivative `T₀` at `(uBase, 0)` such that `f (u, v) = ‖Φ (u, v)‖ ^ 2`
near `(uBase, 0)`. -/
private theorem exists_analytic_morse_forward_map {f : E3 × E3 → ℝ} {uBase : E3}
    (hf_an : AnalyticAt ℝ f (uBase, 0))
    (hf_cd2 : ∀ u : E3, ContDiff ℝ 2 (fun v ↦ f (u, v)))
    (hf_zero : ∀ᶠ u in 𝓝 uBase, f (u, 0) = 0 ∧ fderiv ℝ (fun v ↦ f (u, v)) 0 = 0)
    (hpos : ∀ y : E3, y ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (fun v ↦ f (uBase, v))) 0 y y) :
    ∃ (T₀ : E3 ≃L[ℝ] E3) (Φ : E3 × E3 → E3),
      0 < (T₀ : E3 →L[ℝ] E3).toLinearMap.det ∧
      AnalyticAt ℝ Φ (uBase, 0) ∧
      (∀ u : E3, Φ (u, 0) = 0) ∧
      HasFDerivAt (fun v ↦ Φ (uBase, v)) (T₀ : E3 →L[ℝ] E3) 0 ∧
      ∀ᶠ uv in 𝓝 (uBase, (0 : E3)), f uv = ‖Φ uv‖ ^ 2 := by
  let B : E3 × E3 → (E3 →L[ℝ] E3 →L[ℝ] ℝ) :=
    fun uv ↦ TauCeti.hessianAverage (fun v ↦ f (uv.1, v)) 0 uv.2
  have hB_an : AnalyticAt ℝ B (uBase, 0) := analyticAt_hessianAverage_param hf_an
  let H : E3 → (E3 →L[ℝ] E3 →L[ℝ] ℝ) := fun u ↦ B (u, 0)
  have hH_an : AnalyticAt ℝ H uBase :=
    hB_an.comp_of_eq ((analyticAt_id (z := uBase)).prod (analyticAt_const (v := (0 : E3)))) rfl
  have hB_symm : ∀ uv : E3 × E3, ∀ x y : E3, B uv x y = B uv y x :=
    fun uv x y ↦ TauCeti.hessianAverage_symm (hf_cd2 uv.1) 0 uv.2 x y
  have hH_pos : ∀ y : E3, y ≠ 0 → 0 < H uBase y y := by
    intro y hy
    change 0 < TauCeti.hessianAverage (fun v ↦ f (uBase, v)) 0 0 y y
    rw [TauCeti.hessianAverage_zero]
    exact hpos y hy
  have hH_inv : (H uBase).IsInvertible := ContinuousLinearMap.isInvertible_of_pos hH_pos
  obtain ⟨T₀, hT₀_det, hT₀_norm⟩ :=
    exists_positive_det_sylvester_equiv (hB_symm (uBase, 0)) hH_pos
  let R : E3 × E3 → (E3 →L[ℝ] E3) := fun uv ↦ TauCeti.morseCongruence (H uv.1) (B uv)
  let S : E3 → (E3 →L[ℝ] E3) := fun u ↦ TauCeti.morseCongruence (H uBase) (H u)
  have hmorse_an : AnalyticAt ℝ
      (fun p : (E3 →L[ℝ] E3 →L[ℝ] ℝ) × (E3 →L[ℝ] E3 →L[ℝ] ℝ) ↦
        TauCeti.morseCongruence p.1 p.2) (H uBase, H uBase) :=
    ((TauCeti.eventually_contDiffAt_morseCongruence hH_inv (n := ω)).self_of_nhds).analyticAt
  have hR_an : AnalyticAt ℝ R (uBase, 0) := by
    have hH1 : AnalyticAt ℝ (fun uv : E3 × E3 ↦ H uv.1) (uBase, 0) :=
      hH_an.comp_of_eq (analyticAt_fst (p := (uBase, (0 : E3)))) rfl
    exact hmorse_an.comp_of_eq (hH1.prod hB_an) rfl
  have hS_an : AnalyticAt ℝ S uBase :=
    hmorse_an.comp_of_eq ((analyticAt_const (v := H uBase)).prod hH_an) rfl
  let Φ : E3 × E3 → E3 := fun uv ↦ T₀ (S uv.1 (R uv uv.2))
  have hΦ_an : AnalyticAt ℝ Φ (uBase, 0) := by
    have hS1 : ContDiffAt ℝ ω (fun uv : E3 × E3 ↦ S uv.1) (uBase, 0) :=
      (hS_an.comp_of_eq (analyticAt_fst (p := (uBase, (0 : E3)))) rfl).contDiffAt (n := ω)
    have hR1 : ContDiffAt ℝ ω (fun uv : E3 × E3 ↦ R uv uv.2) (uBase, 0) :=
      (hR_an.contDiffAt (n := ω)).clm_apply contDiffAt_snd
    exact (((T₀ : E3 →L[ℝ] E3).contDiff.contDiffAt (n := ω)).comp (uBase, 0)
      (hS1.clm_apply hR1)).analyticAt
  have hR_zero : R (uBase, 0) = 1 := TauCeti.morseCongruence_self hH_inv
  have hS_base : S uBase = 1 := TauCeti.morseCongruence_self hH_inv
  have hΦ_zero : ∀ u : E3, Φ (u, 0) = 0 := fun u ↦ by
    dsimp only [Φ]
    rw [map_zero, map_zero, map_zero]
  have hΦ_v_fderiv : HasFDerivAt (fun v ↦ Φ (uBase, v)) (T₀ : E3 →L[ℝ] E3) 0 := by
    have hR_v : HasFDerivAt (fun v ↦ R (uBase, v) v) (ContinuousLinearMap.id ℝ E3) 0 := by
      have hdR : DifferentiableAt ℝ (fun v ↦ R (uBase, v)) 0 :=
        (hR_an.comp_of_eq ((analyticAt_const (v := uBase)).prod (analyticAt_id (z := (0 : E3))))
          rfl).differentiableAt
      have hc : HasFDerivAt (fun y : E3 ↦ R (uBase, y) y)
          ((R (uBase, 0)).comp (ContinuousLinearMap.id ℝ E3) +
            (fderiv ℝ (fun v ↦ R (uBase, v)) 0).flip 0) 0 :=
        hdR.hasFDerivAt.clm_apply (hasFDerivAt_id (0 : E3))
      have heq : (R (uBase, 0)).comp (ContinuousLinearMap.id ℝ E3) +
          (fderiv ℝ (fun v ↦ R (uBase, v)) 0).flip 0 = ContinuousLinearMap.id ℝ E3 := by
        rw [hR_zero]
        ext x
        simp
      rwa [heq] at hc
    have hS_eq : (fun v ↦ Φ (uBase, v)) = fun v ↦ T₀ (R (uBase, v) v) := by
      ext v
      dsimp only [Φ]
      rw [hS_base, one_apply_eq_self]
    rw [hS_eq]
    have hc := (T₀ : E3 →L[ℝ] E3).hasFDerivAt.comp (0 : E3) hR_v
    rwa [ContinuousLinearMap.comp_id] at hc
  have hev_R_cong : ∀ᶠ uv in 𝓝 (uBase, (0 : E3)),
      ∀ x y, H uv.1 (R uv x) (R uv y) = B uv x y := by
    have hH1_cont : ContinuousAt (fun uv : E3 × E3 ↦ H uv.1) (uBase, 0) := by
      change ContinuousAt (H ∘ Prod.fst) (uBase, (0 : E3))
      exact hH_an.continuousAt.comp continuousAt_fst
    have ht : Tendsto (fun uv : E3 × E3 ↦ (H uv.1, B uv))
        (𝓝 (uBase, 0)) (𝓝 (H uBase, H uBase)) :=
      (hH1_cont.prodMk hB_an.continuousAt).tendsto
    filter_upwards [ht.eventually (TauCeti.eventually_morseCongruence_apply hH_inv)] with uv huv
    exact huv (hB_symm (uv.1, 0)) (hB_symm uv)
  have hev_S_cong : ∀ᶠ uv in 𝓝 (uBase, (0 : E3)),
      ∀ x y, H uBase (S uv.1 x) (S uv.1 y) = H uv.1 x y := by
    have ht : Tendsto (fun u : E3 ↦ (H uBase, H u)) (𝓝 uBase) (𝓝 (H uBase, H uBase)) :=
      (continuousAt_const.prodMk hH_an.continuousAt).tendsto
    have hev_u : ∀ᶠ u in 𝓝 uBase, ∀ x y, H uBase (S u x) (S u y) = H u x y := by
      filter_upwards [ht.eventually (TauCeti.eventually_morseCongruence_apply hH_inv)] with u hu
      exact hu (hB_symm (uBase, 0)) (hB_symm (u, 0))
    exact (continuousAt_fst (p := (uBase, (0 : E3)))).tendsto.eventually hev_u
  have hev_zero_uv : ∀ᶠ uv in 𝓝 (uBase, (0 : E3)),
      f (uv.1, 0) = 0 ∧ fderiv ℝ (fun v ↦ f (uv.1, v)) 0 = 0 :=
    (continuousAt_fst (p := (uBase, (0 : E3)))).tendsto.eventually hf_zero
  refine ⟨T₀, Φ, hT₀_det, hΦ_an, hΦ_zero, hΦ_v_fderiv, ?_⟩
  filter_upwards [hev_zero_uv, hev_R_cong, hev_S_cong] with uv ⟨hf0, hfd0⟩ hR hS
  have htaylor := TauCeti.map_add_eq_add_hessianAverage (hf_cd2 uv.1) 0 uv.2
  rw [zero_add, hf0, hfd0, zero_apply, add_zero, zero_add] at htaylor
  have hB_eq : B uv uv.2 uv.2 = H uBase (S uv.1 (R uv uv.2)) (S uv.1 (R uv uv.2)) := by
    rw [hS (R uv uv.2) (R uv uv.2), hR uv.2 uv.2]
  have hf_eq : f uv = (2 : ℝ)⁻¹ * B uv uv.2 uv.2 := by
    simpa only [B, smul_eq_mul] using htaylor
  rw [hf_eq, hB_eq, hT₀_norm]

/-- Extracts the local analytic vertical inverse `vFun` of `Φ` near `(uBase, 0)` behind an
existential quantifier so downstream proofs avoid unfolding `implicitFunctionOfProdDomain`. -/
private theorem exists_local_analytic_inverse_branch {uBase : E3} {T₀ : E3 ≃L[ℝ] E3}
    {Φ : E3 × E3 → E3} (hΦ_an : AnalyticAt ℝ Φ (uBase, 0)) (hΦ_zero : ∀ u : E3, Φ (u, 0) = 0)
    (hΦ_v_fderiv : HasFDerivAt (fun v ↦ Φ (uBase, v)) (T₀ : E3 →L[ℝ] E3) 0) :
    ∃ vFun : E3 × E3 → E3,
      AnalyticAt ℝ vFun (uBase, 0) ∧
      vFun (uBase, 0) = 0 ∧
      (∀ᶠ uy in 𝓝 (uBase, (0 : E3)), Φ (uy.1, vFun uy) = uy.2) ∧
      (∀ᶠ u in 𝓝 uBase, vFun (u, 0) = 0) ∧
      fderiv ℝ (fun y ↦ vFun (uBase, y)) 0 = (T₀.symm : E3 →L[ℝ] E3) := by
  let F : (E3 × E3) × E3 → E3 := fun uyv ↦ Φ (uyv.1.1, uyv.2) - uyv.1.2
  have hF_an : AnalyticAt ℝ F ((uBase, 0), 0) := by
    have hp1 : AnalyticAt ℝ (fun uyv : (E3 × E3) × E3 ↦ uyv.1) ((uBase, 0), 0) :=
      analyticAt_fst (p := ((uBase, (0 : E3)), (0 : E3)))
    have hp2 : AnalyticAt ℝ (fun uyv : (E3 × E3) × E3 ↦ (uyv.1.1, uyv.2)) ((uBase, 0), 0) :=
      ((analyticAt_fst (p := (uBase, (0 : E3)))).comp_of_eq hp1 rfl).prod
        (analyticAt_snd (p := ((uBase, (0 : E3)), (0 : E3))))
    exact (hΦ_an.comp_of_eq hp2 rfl).sub
      ((analyticAt_snd (p := (uBase, (0 : E3)))).comp_of_eq hp1 rfl)
  have hdfF : HasStrictFDerivAt F (fderiv ℝ F ((uBase, 0), 0)) ((uBase, 0), 0) :=
    hF_an.hasStrictFDerivAt
  have hF_part : fderiv ℝ F ((uBase, 0), 0) ∘L ContinuousLinearMap.inr ℝ (E3 × E3) E3 =
      (T₀ : E3 →L[ℝ] E3) := by
    have hd : HasFDerivAt (fun v ↦ F ((uBase, 0), v))
        (fderiv ℝ F ((uBase, 0), 0) ∘L ContinuousLinearMap.inr ℝ (E3 × E3) E3) 0 :=
      hF_an.differentiableAt.hasFDerivAt.comp (0 : E3) (hasFDerivAt_prodMk_right (uBase, 0) 0)
    have hd' : HasFDerivAt (fun v ↦ F ((uBase, 0), v)) (T₀ : E3 →L[ℝ] E3) 0 := by
      simpa only [F, sub_zero] using hΦ_v_fderiv
    exact hd.unique hd'
  have hifF : (fderiv ℝ F ((uBase, 0), 0) ∘L ContinuousLinearMap.inr ℝ (E3 × E3) E3).IsInvertible :=
    ⟨T₀, hF_part.symm⟩
  let vFun : E3 × E3 → E3 := hdfF.implicitFunctionOfProdDomain hifF
  have hv_an0 : AnalyticAt ℝ vFun (uBase, 0) :=
    hdfF.analyticAt_implicitFunctionOfProdDomain hifF hF_an
  have hv_base : vFun (uBase, 0) = 0 :=
    eq_of_tendsto_nhds (hdfF.tendsto_implicitFunctionOfProdDomain hifF)
  have hF_base0 : F ((uBase, 0), 0) = 0 := by
    dsimp only [F]
    rw [hΦ_zero, sub_self]
  have hev_Fv : ∀ᶠ uy in 𝓝 (uBase, (0 : E3)), Φ (uy.1, vFun uy) = uy.2 := by
    filter_upwards [hdfF.eventually_apply_implicitFunctionOfProdDomain hifF] with uy huy
    rw [hF_base0] at huy
    exact sub_eq_zero.mp huy
  have hev_F_iff : ∀ᶠ uyv in 𝓝 ((uBase, (0 : E3)), (0 : E3)),
      Φ (uyv.1.1, uyv.2) = uyv.1.2 ↔ vFun uyv.1 = uyv.2 := by
    filter_upwards [hdfF.eventually_apply_eq_iff_implicitFunctionOfProdDomain hifF] with uyv huyv
    rw [hF_base0] at huyv
    have h1 : F uyv = Φ (uyv.1.1, uyv.2) - uyv.1.2 := rfl
    have h2 : hdfF.implicitFunctionOfProdDomain hifF uyv.1 = vFun uyv.1 := rfl
    rw [h1, h2, sub_eq_zero] at huyv
    exact huyv
  have hev_v0 : ∀ᶠ u in 𝓝 uBase, vFun (u, 0) = 0 := by
    have hcont0 : ContinuousAt (fun u : E3 ↦ ((u, (0 : E3)), (0 : E3))) uBase :=
      (continuousAt_id.prodMk continuousAt_const).prodMk continuousAt_const
    filter_upwards [hcont0.tendsto.eventually hev_F_iff] with u hu
    exact hu.mp (hΦ_zero u)
  have hv_fderiv_base : fderiv ℝ (fun y ↦ vFun (uBase, y)) 0 = (T₀.symm : E3 →L[ℝ] E3) := by
    have hv_diff : DifferentiableAt ℝ (fun y ↦ vFun (uBase, y)) 0 :=
      (hv_an0.comp_of_eq ((analyticAt_const (v := uBase)).prod (analyticAt_id (z := (0 : E3))))
        rfl).differentiableAt
    have hcomp_id : (fun y ↦ Φ (uBase, vFun (uBase, y))) =ᶠ[𝓝 (0 : E3)] id := by
      have hcont_y : ContinuousAt (fun y : E3 ↦ (uBase, y)) 0 :=
        continuousAt_const.prodMk continuousAt_id
      exact (hcont_y.tendsto.eventually hev_Fv).mono fun y hy ↦ hy
    have hΦ_diff : HasFDerivAt (fun v ↦ Φ (uBase, v)) (T₀ : E3 →L[ℝ] E3) (vFun (uBase, 0)) := by
      rw [hv_base]
      exact hΦ_v_fderiv
    have hchain : HasFDerivAt (fun y ↦ Φ (uBase, vFun (uBase, y)))
        ((T₀ : E3 →L[ℝ] E3).comp (fderiv ℝ (fun y ↦ vFun (uBase, y)) 0)) 0 :=
      HasFDerivAt.comp (g := fun v ↦ Φ (uBase, v)) (f := fun y ↦ vFun (uBase, y))
        0 hΦ_diff hv_diff.hasFDerivAt
    have hid_eq : (T₀ : E3 →L[ℝ] E3).comp (fderiv ℝ (fun y ↦ vFun (uBase, y)) 0) =
        ContinuousLinearMap.id ℝ E3 :=
      (hchain.congr_of_eventuallyEq hcomp_id.symm).unique (hasFDerivAt_id 0)
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hx := congr($hid_eq x)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe] at hx
    exact T₀.injective (by simpa using hx)
  exact ⟨vFun, hv_an0, hv_base, hev_Fv, hev_v0, hv_fderiv_base⟩

/-- Local Euclidean parametric Morse normal form for an analytic family `f : E3 × E3 → ℝ` vanishing
to first order along `v = 0` with positive-definite Hessian at `(uBase, 0)`. -/
private theorem exists_local_analytic_morse_normal_form {f : E3 × E3 → ℝ} {uBase : E3}
    (hf_an : AnalyticAt ℝ f (uBase, 0))
    (hf_cd2 : ∀ u : E3, ContDiff ℝ 2 (fun v ↦ f (u, v)))
    (hf_zero : ∀ᶠ u in 𝓝 uBase, f (u, 0) = 0 ∧ fderiv ℝ (fun v ↦ f (u, v)) 0 = 0)
    (hpos : ∀ y : E3, y ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (fun v ↦ f (uBase, v))) 0 y y) :
    ∃ r_f > 0, ∃ γ > 0, ∃ vFun : E3 × E3 → E3,
      AnalyticOnNhd ℝ vFun (Metric.ball uBase r_f ×ˢ Metric.ball 0 γ) ∧
      (∀ u ∈ Metric.ball uBase r_f, vFun (u, 0) = 0) ∧
      (∀ u ∈ Metric.ball uBase r_f, Set.InjOn (fun y ↦ vFun (u, y)) (Metric.ball 0 γ)) ∧
      (∀ u ∈ Metric.ball uBase r_f, ∀ y ∈ Metric.ball (0 : E3) γ,
        ‖vFun (u, y)‖ < Real.pi ∧
        f (u, vFun (u, y)) = ‖y‖ ^ 2 ∧
        (fderiv ℝ (fun y' ↦ vFun (u, y')) y).IsInvertible ∧
        0 < (fderiv ℝ (fun y' ↦ vFun (u, y')) y).toLinearMap.det) := by
  obtain ⟨T₀, Φ, hT₀_det, hΦ_an, hΦ_zero, hΦ_v_fderiv, hev_sq⟩ :=
    exists_analytic_morse_forward_map hf_an hf_cd2 hf_zero hpos
  obtain ⟨vFun, hv_an0, hv_base, hev_Fv, hev_v0, hv_fderiv_base⟩ :=
    exists_local_analytic_inverse_branch hΦ_an hΦ_zero hΦ_v_fderiv
  have hdet_symm_pos : 0 < ((T₀.symm : E3 →L[ℝ] E3).toLinearMap).det := by
    have hmul : (T₀ : E3 →L[ℝ] E3).toLinearMap.det *
        (T₀.symm : E3 →L[ℝ] E3).toLinearMap.det = 1 := by
      rw [← LinearMap.det_comp]
      have hcomp : (T₀ : E3 →L[ℝ] E3).toLinearMap.comp (T₀.symm : E3 →L[ℝ] E3).toLinearMap =
          LinearMap.id := by ext x; simp
      rw [hcomp, LinearMap.det_id]
    nlinarith
  let J : E3 × E3 → (E3 →L[ℝ] E3) := fun uy ↦ fderiv ℝ (fun y' ↦ vFun (uy.1, y')) uy.2
  have hJ_cont : ContinuousAt J (uBase, 0) := by
    have hJ_cd : ContDiffAt ℝ ω J (uBase, 0) := by
      refine ContDiffAt.fderiv (n := ω) (f := fun uy : E3 × E3 ↦ fun y' : E3 ↦ vFun (uy.1, y')) ?_
        contDiffAt_snd (by simp)
      exact (hv_an0.contDiffAt (n := ω)).comp ((uBase, 0), 0)
        ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
    exact hJ_cd.continuousAt
  have hev_det_pos : ∀ᶠ uy in 𝓝 (uBase, (0 : E3)),
      (J uy).IsInvertible ∧ 0 < (J uy).toLinearMap.det := by
    have hdet_cont : ContinuousAt (fun uy ↦ (J uy).toLinearMap.det) (uBase, 0) :=
      ContinuousLinearMap.continuous_det.continuousAt.comp hJ_cont
    have hJ0 : (J (uBase, 0)).toLinearMap.det = ((T₀.symm : E3 →L[ℝ] E3).toLinearMap).det := by
      dsimp only [J]
      rw [hv_fderiv_base]
    have hev_pos : ∀ᶠ uy in 𝓝 (uBase, (0 : E3)), 0 < (J uy).toLinearMap.det := by
      have ht := hdet_cont.tendsto
      rw [hJ0] at ht
      exact ht.eventually (lt_mem_nhds hdet_symm_pos)
    exact hev_pos.mono fun uy huy ↦ ⟨isInvertible_of_det_pos huy, huy⟩
  have hev_v_small_and_sq : ∀ᶠ uy in 𝓝 (uBase, (0 : E3)),
      ‖vFun uy‖ < Real.pi ∧ f (uy.1, vFun uy) = ‖Φ (uy.1, vFun uy)‖ ^ 2 := by
    have h1 : Tendsto (fun uy : E3 × E3 ↦ ‖vFun uy‖) (𝓝 (uBase, 0)) (𝓝 0) := by
      simpa [hv_base] using hv_an0.continuousAt.norm.tendsto
    have h2 : Tendsto (fun uy : E3 × E3 ↦ (uy.1, vFun uy)) (𝓝 (uBase, 0)) (𝓝 (uBase, 0)) := by
      have hp := ((continuousAt_fst (p := (uBase, (0 : E3)))).prodMk hv_an0.continuousAt).tendsto
      simpa [hv_base] using hp
    exact (h1.eventually (gt_mem_nhds Real.pi_pos)).and (h2.eventually hev_sq)
  have hev_v_an : ∀ᶠ uy in 𝓝 (uBase, (0 : E3)), AnalyticAt ℝ vFun uy :=
    (isOpen_analyticAt ℝ vFun).mem_nhds hv_an0
  obtain ⟨ε_uy, hε_uy_pos, huy_sub⟩ := Metric.mem_nhds_iff.mp
    (hev_v_an.and (hev_Fv.and (hev_det_pos.and hev_v_small_and_sq)))
  obtain ⟨r_u, hr_u_pos, hu_sub⟩ := Metric.mem_nhds_iff.mp hev_v0
  let r_f : ℝ := min r_u (ε_uy / 2)
  let γ : ℝ := ε_uy / 2
  have hr_f_pos : 0 < r_f := lt_min hr_u_pos (half_pos hε_uy_pos)
  have hγ_pos : 0 < γ := half_pos hε_uy_pos
  have hprod_sub : Metric.ball uBase r_f ×ˢ Metric.ball (0 : E3) γ ⊆
      Metric.ball (uBase, 0) ε_uy := by
    rintro ⟨u, y⟩ ⟨hu, hy⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    have hu' : dist u uBase < ε_uy / 2 :=
      (Metric.mem_ball.mp hu).trans_le (min_le_right _ _)
    have hy' : dist y 0 < ε_uy / 2 := Metric.mem_ball.mp hy
    exact ⟨hu'.trans (by linarith), hy'.trans (by linarith)⟩
  refine ⟨r_f, hr_f_pos, γ, hγ_pos, vFun, fun uy huy ↦ (huy_sub (hprod_sub huy)).1,
    fun u hu ↦ hu_sub (Metric.ball_subset_ball (min_le_left _ _) hu),
    fun u hu y₁ hy₁ y₂ hy₂ heq ↦ ?_, fun u hu y hy ↦ ?_⟩
  · have hΦ1 : Φ (u, vFun (u, y₁)) = y₁ :=
      (huy_sub (hprod_sub (Set.mk_mem_prod hu hy₁))).2.1
    have hΦ2 : Φ (u, vFun (u, y₂)) = y₂ :=
      (huy_sub (hprod_sub (Set.mk_mem_prod hu hy₂))).2.1
    dsimp only at heq
    rw [← hΦ1, ← hΦ2, heq]
  · obtain ⟨-, hΦ_y, ⟨hinv_y, hdet_y⟩, hv_pi, hfsq⟩ :=
      huy_sub (hprod_sub (Set.mk_mem_prod hu hy))
    refine ⟨hv_pi, ?_, hinv_y, hdet_y⟩
    rw [hfsq, hΦ_y]

/-- **Parametric Real-Analytic Morse Chart** (used in Lemma 2.4):
Under `Hypothesis1 φ w p₀ q₀`, let $U_\delta(p_0)$ be a neighborhood on which `canonicalMaxPoint w`
gives the unique non-degenerate global maximum of $w_p$ with negative-definite Hessian, and let
$u_* \in \mathbb{R}^3$ lift $p_* = \mathrm{torusCoverE}(u_*) \in U_\delta(p_0)$. Then there exist
radii $r_0 > 0$ and $\gamma > 0$ and a jointly real-analytic map
$\psi_{\mathrm{Lift}} : \mathbb{R}^3 \times \mathbb{R}^3 \to \mathbb{R}^3$ on
$B(u_*, r_0) \times B(0, \gamma)$ such that for every $u \in B(u_*, r_0)$:
* $\mathrm{torusCoverE}(u) \in U_\delta(p_0)$ and
  $\mathrm{torusCoverE}(\psi_{\mathrm{Lift}}(u, 0)) = \mathbf{q}_0(\mathrm{torusCoverE}(u))$;
* $y \mapsto \psi_{\mathrm{Lift}}(u, y)$ is injective on $B(0, \gamma)$, maps open subsets of
  $B(0, \gamma)$ to open sets, and takes values in $B(\psi_{\mathrm{Lift}}(u, 0), \pi)$ (so its
  composition with `torusCoverE` is injective on $B(0, \gamma)$ with open image in $\mathbb{T}^3$);
* $w(\mathrm{torusCoverE}(u), \mathrm{torusCoverE}(\psi_{\mathrm{Lift}}(u, y))) =
  M(\mathrm{torusCoverE}(u)) - \|y\|^2$ for all $y \in B(0, \gamma)$;
* the Jacobian determinant $\det D_y \psi_{\mathrm{Lift}}(u, y)$ is strictly positive (and
  $D_y \psi_{\mathrm{Lift}}(u, y)$ is invertible) for all $y \in B(0, \gamma)$. -/
theorem exists_parametric_analytic_morse_chart {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀)
    {δ : ℝ} {uBase : E3} (hp_mem : torusCoverE uBase ∈ Metric.ball p₀ δ)
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w (torusCoverE uBase) →
      w (torusCoverE uBase, q) < w (torusCoverE uBase, canonicalMaxPoint w (torusCoverE uBase)))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w (torusCoverE uBase)), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w (torusCoverE uBase))
        (canonicalMaxPoint w (torusCoverE uBase)) v v < 0) :
    ∃ r₀ > 0, ∃ γ > 0, ∃ ψLift : E3 × E3 → E3,
      torusCoverE '' Metric.ball uBase r₀ ⊆ Metric.ball p₀ δ ∧
      AnalyticOnNhd ℝ ψLift (Metric.ball uBase r₀ ×ˢ Metric.ball 0 γ) ∧
      ∀ u ∈ Metric.ball uBase r₀,
        torusCoverE (ψLift (u, 0)) = canonicalMaxPoint w (torusCoverE u) ∧
        Set.InjOn (fun y ↦ ψLift (u, y)) (Metric.ball 0 γ) ∧
        (fun y ↦ ψLift (u, y)) '' Metric.ball 0 γ ⊆ Metric.ball (ψLift (u, 0)) Real.pi ∧
        Set.InjOn (fun y ↦ torusCoverE (ψLift (u, y))) (Metric.ball 0 γ) ∧
        IsOpen ((fun y ↦ ψLift (u, y)) '' Metric.ball 0 γ) ∧
        IsOpen (torusCoverE '' ((fun y ↦ ψLift (u, y)) '' Metric.ball 0 γ)) ∧
        (∀ y ∈ Metric.ball 0 γ,
          w (torusCoverE u, torusCoverE (ψLift (u, y))) =
            spectralMax w (torusCoverE u) - ‖y‖ ^ 2) ∧
        (∀ y ∈ Metric.ball 0 γ,
          (fderiv ℝ (fun y' ↦ ψLift (u, y')) y).IsInvertible ∧
          0 < (fderiv ℝ (fun y' ↦ ψLift (u, y')) y).toLinearMap.det) := by
  have hH_orig := hH
  rw [hypothesis1_iff] at hH
  obtain ⟨-, -, hw_an, -, -⟩ := hH
  obtain ⟨r₁, hr₁_pos, qLift, hq_an, hq_spec⟩ :=
    exists_local_max_branch_lift hH_orig hmax_p hhess_p
  let wLift : E3 × E3 → ℝ := fun uv ↦ w (torusCoverE uv.1, torusCoverE uv.2)
  have hwL : ContDiff ℝ ω wLift := contDiff_prod_torusCoverE_comp hw_an
  let f : E3 × E3 → ℝ := fun uv ↦ wLift (uv.1, qLift uv.1) - wLift (uv.1, qLift uv.1 + uv.2)
  have hf_an : AnalyticAt ℝ f (uBase, 0) := by
    have hq_uB : AnalyticAt ℝ qLift uBase := hq_an uBase (Metric.mem_ball_self hr₁_pos)
    have hp1 : AnalyticAt ℝ (fun uv : E3 × E3 ↦ uv.1) (uBase, 0) :=
      analyticAt_fst (p := (uBase, (0 : E3)))
    have h1 : AnalyticAt ℝ (fun uv : E3 × E3 ↦ (uv.1, qLift uv.1)) (uBase, 0) :=
      hp1.prod (hq_uB.comp_of_eq hp1 rfl)
    have h2 : AnalyticAt ℝ (fun uv : E3 × E3 ↦ (uv.1, qLift uv.1 + uv.2)) (uBase, 0) :=
      hp1.prod ((hq_uB.comp_of_eq hp1 rfl).add (analyticAt_snd (p := (uBase, (0 : E3)))))
    have hw1 : AnalyticAt ℝ wLift (uBase, qLift uBase) :=
      (hwL.contDiffAt (n := ω)).analyticAt
    exact (hw1.comp_of_eq h1 rfl).sub (hw1.comp_of_eq h2 (by simp))
  have hwL_slice : ∀ u : E3, ContDiff ℝ ω (fun y ↦ wLift (u, y)) :=
    fun u ↦ hwL.comp (contDiff_const.prodMk contDiff_id)
  have hf_cd2 : ∀ u : E3, ContDiff ℝ 2 (fun v ↦ f (u, v)) := fun u ↦ by
    have h2 : ContDiff ℝ 2 (fun y ↦ wLift (u, y)) := (hwL_slice u).of_le (by simp)
    exact (contDiff_const (c := wLift (u, qLift u))).sub
      (h2.comp ((contDiff_const (c := qLift u)).add contDiff_id))
  have hf_fd1 : ∀ u v : E3,
      HasFDerivAt (fun z ↦ f (u, z)) (-fderiv ℝ (fun y ↦ wLift (u, y)) (qLift u + v)) v :=
    fun u v ↦ by
      have hdiff : DifferentiableAt ℝ (fun y ↦ wLift (u, y)) (qLift u + v) :=
        ((hwL_slice u).of_le (by simp : (1 : ℕ∞ω) ≤ ω)).differentiable one_ne_zero (qLift u + v)
      have hc := hdiff.hasFDerivAt.comp v ((hasFDerivAt_id v).const_add (qLift u))
      rw [ContinuousLinearMap.comp_id] at hc
      have hd := (hasFDerivAt_const (wLift (u, qLift u)) v).sub hc
      rwa [zero_sub] at hd
  have hf_zero : ∀ᶠ u in 𝓝 uBase, f (u, 0) = 0 ∧ fderiv ℝ (fun v ↦ f (u, v)) 0 = 0 := by
    filter_upwards [Metric.ball_mem_nhds uBase hr₁_pos] with u hu
    refine ⟨by dsimp only [f]; rw [add_zero, sub_self], ?_⟩
    rw [(hf_fd1 u 0).fderiv, add_zero, (hq_spec u hu).2.2.1, neg_zero]
  have hf_pos : ∀ y : E3, y ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (fun v ↦ f (uBase, v))) 0 y y := by
    have hfd_eq : fderiv ℝ (fun v ↦ f (uBase, v)) =
        fun v ↦ -fderiv ℝ (fun y ↦ wLift (uBase, y)) (qLift uBase + v) :=
      funext fun v ↦ (hf_fd1 uBase v).fderiv
    have hdiff2 : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ wLift (uBase, y))) (qLift uBase + 0) :=
      ((hwL_slice uBase).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero _
    have hc : HasFDerivAt (fun v ↦ -fderiv ℝ (fun y ↦ wLift (uBase, y)) (qLift uBase + v))
        (-((fderiv ℝ (fderiv ℝ (fun y ↦ wLift (uBase, y))) (qLift uBase + 0)).comp
          (ContinuousLinearMap.id ℝ E3))) 0 :=
      (hdiff2.hasFDerivAt.comp (0 : E3) ((hasFDerivAt_id (0 : E3)).const_add (qLift uBase))).neg
    rw [ContinuousLinearMap.comp_id, add_zero] at hc
    have hfd2 : fderiv ℝ (fderiv ℝ (fun v ↦ f (uBase, v))) 0 =
        -fderiv ℝ (fderiv ℝ (fun y ↦ wLift (uBase, y))) (qLift uBase) := by
      rw [hfd_eq]
      exact hc.fderiv
    intro y hy
    rw [hfd2]
    exact (hq_spec uBase (Metric.mem_ball_self hr₁_pos)).2.2.2 y hy
  obtain ⟨r_f, hr_f_pos, γ, hγ_pos, vFun, hv_an, hv_zero, hv_inj, hv_spec⟩ :=
    exists_local_analytic_morse_normal_form hf_an hf_cd2 hf_zero hf_pos
  obtain ⟨r_p, hr_p_pos, hp_ball⟩ := Metric.mem_nhds_iff.mp
    (continuous_torusCoverE.continuousAt.tendsto.eventually (Metric.isOpen_ball.mem_nhds hp_mem))
  let r₀ : ℝ := min r₁ (min r_f r_p)
  have hr₀_pos : 0 < r₀ := lt_min hr₁_pos (lt_min hr_f_pos hr_p_pos)
  let ψLift : E3 × E3 → E3 := fun uy ↦ qLift uy.1 + vFun uy
  have hψ_an : AnalyticOnNhd ℝ ψLift (Metric.ball uBase r₀ ×ˢ Metric.ball 0 γ) := by
    rintro ⟨u, y⟩ ⟨hu, hy⟩
    have hu₁ : u ∈ Metric.ball uBase r₁ := Metric.ball_subset_ball (min_le_left _ _) hu
    have huf : u ∈ Metric.ball uBase r_f :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hu
    exact ((hq_an u hu₁).comp_of_eq (analyticAt_fst (p := (u, y))) rfl).add (hv_an (u, y) ⟨huf, hy⟩)
  refine ⟨r₀, hr₀_pos, γ, hγ_pos, ψLift, ?_, hψ_an, fun u hu ↦ ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact hp_ball (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hu)
  · have hu₁ : u ∈ Metric.ball uBase r₁ := Metric.ball_subset_ball (min_le_left _ _) hu
    have huf : u ∈ Metric.ball uBase r_f :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hu
    obtain ⟨hcanon_u, hmax_u, -, -⟩ := hq_spec u hu₁
    have hψ_u0 : ψLift (u, 0) = qLift u := by simp [ψLift, hv_zero u huf]
    have hcov_u0 : torusCoverE (ψLift (u, 0)) = canonicalMaxPoint w (torusCoverE u) := by
      rw [hψ_u0]
      exact hcanon_u
    have hinj_ψ : Set.InjOn (fun y ↦ ψLift (u, y)) (Metric.ball 0 γ) :=
      fun y₁ hy₁ y₂ hy₂ heq ↦ hv_inj u huf hy₁ hy₂ (add_left_cancel heq)
    have himg_ball : (fun y ↦ ψLift (u, y)) '' Metric.ball 0 γ ⊆
        Metric.ball (ψLift (u, 0)) Real.pi := by
      rintro _ ⟨y, hy, rfl⟩
      rw [hψ_u0, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact (hv_spec u huf y hy).1
    have hinj_cov : Set.InjOn (fun y ↦ torusCoverE (ψLift (u, y))) (Metric.ball 0 γ) :=
      fun y₁ hy₁ y₂ hy₂ hcov_eq ↦ hinj_ψ hy₁ hy₂ <|
        torusCoverE_injOn_ball (ψLift (u, 0)) le_rfl
          (himg_ball ⟨y₁, hy₁, rfl⟩) (himg_ball ⟨y₂, hy₂, rfl⟩) hcov_eq
    have hfd_ψ_eq : ∀ y ∈ Metric.ball (0 : E3) γ,
        fderiv ℝ (fun y' ↦ ψLift (u, y')) y = fderiv ℝ (fun y' ↦ vFun (u, y')) y := by
      intro y hy
      have hv_y_an : AnalyticAt ℝ (fun y' ↦ vFun (u, y')) y :=
        (hv_an (u, y) ⟨huf, hy⟩).comp_of_eq
          ((analyticAt_const (v := u)).prod (analyticAt_id (z := y))) rfl
      have hd := (hasFDerivAt_const (qLift u) y).add hv_y_an.differentiableAt.hasFDerivAt
      rw [zero_add] at hd
      exact hd.fderiv
    have hopen_ψ : IsOpen ((fun y ↦ ψLift (u, y)) '' Metric.ball 0 γ) := by
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨y, hy, rfl⟩
      have han_y : AnalyticAt ℝ (fun y' ↦ ψLift (u, y')) y :=
        (hψ_an (u, y) ⟨hu, hy⟩).comp_of_eq
          ((analyticAt_const (v := u)).prod (analyticAt_id (z := y))) rfl
      obtain ⟨L_eq, hL_eq⟩ : (fderiv ℝ (fun y' ↦ ψLift (u, y')) y).IsInvertible := by
        rw [hfd_ψ_eq y hy]
        exact (hv_spec u huf y hy).2.2.1
      obtain ⟨Θ, hΘ_coe, hy_src, hΘ_sub, -, -⟩ :=
        han_y.exists_openPartialHomeomorph hL_eq.symm (Metric.isOpen_ball.mem_nhds hy)
      have hΘ_y : Θ y = ψLift (u, y) := congrFun hΘ_coe y
      have htgt_nhds : Θ.target ∈ 𝓝 (ψLift (u, y)) := by
        rw [← hΘ_y]
        exact Θ.open_target.mem_nhds (Θ.map_source hy_src)
      refine mem_of_superset htgt_nhds fun z hz ↦ ⟨Θ.symm z, hΘ_sub (Θ.map_target hz), ?_⟩
      simpa [hΘ_coe] using Θ.right_inv hz
    have hopen_cov : IsOpen (torusCoverE '' ((fun y ↦ ψLift (u, y)) '' Metric.ball 0 γ)) :=
      isOpen_image_torusCoverE hopen_ψ
    have hM_eq : spectralMax w (torusCoverE u) = wLift (u, qLift u) :=
      spectralMax_eq_of_max fun q ↦ by
        by_cases h : q = torusCoverE (qLift u)
        · rw [h]
        · exact (hmax_u q h).le
    have hnorm_form : ∀ y ∈ Metric.ball (0 : E3) γ,
        w (torusCoverE u, torusCoverE (ψLift (u, y))) =
          spectralMax w (torusCoverE u) - ‖y‖ ^ 2 := by
      intro y hy
      have hf_val := (hv_spec u huf y hy).2.1
      dsimp only [f, wLift] at hf_val
      rw [hM_eq]
      dsimp only [ψLift, wLift]
      linarith
    have hdet_y : ∀ y ∈ Metric.ball (0 : E3) γ,
        (fderiv ℝ (fun y' ↦ ψLift (u, y')) y).IsInvertible ∧
        0 < (fderiv ℝ (fun y' ↦ ψLift (u, y')) y).toLinearMap.det := by
      intro y hy
      rw [hfd_ψ_eq y hy]
      exact (hv_spec u huf y hy).2.2
    exact ⟨hcov_u0, hinj_ψ, himg_ball, hinj_cov, hopen_ψ, hopen_cov, hnorm_form, hdet_y⟩

end Papers.arxiv_1412_0598

end
