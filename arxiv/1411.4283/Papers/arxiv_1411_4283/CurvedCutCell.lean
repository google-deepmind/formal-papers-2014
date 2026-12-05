module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Devendran, D. T. Graves, H. Johansen, "A
   higher-order finite-volume discretization method for Poisson's equation in cut cell
   geometries", arXiv:1411.4283v1, https://arxiv.org/abs/1411.4283. Public domain dedication under
   CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1411_4283.Defs

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Planar Curved Embedded-Boundary Cut-Cell Control Volumes

This module constructs the genuine two-dimensional curved embedded-boundary cut-cell family
`curvedGraphCutCell2D` for the higher-order cut-cell finite-volume method of Devendran, Graves,
and Johansen (`arXiv:1411.4283v1`), proving the Gauss–Green divergence identity on planar control
volumes bounded by three grid-aligned straight segments and a smooth curved boundary arc
$y = \gamma(x)$ via Fubini's theorem and Leibniz differentiation under the integral sign.

## Main declarations

* `Papers.«arxiv-1411.4283».curvedFlatSegmentFace2D`, `curvedBotFace2D`,
  `curvedLeftFace2D`, `curvedRightFace2D`: straight grid-aligned boundary segments of a planar
  cut cell with outward unit normals $(0, -1)$, $(-1, 0)$, and $(1, 0)$.
* `Papers.«arxiv-1411.4283».curvedTopArcFace2D`: curved embedded-boundary arc
  $\{(x_0, \gamma(x_0)) : x_0 \in [x_L, x_R]\}$ equipped with arc-length surface measure
  $\sqrt{1 + \gamma'(s)^2}\,\mathrm{d}s$ and upward unit normal
  $(-\gamma'(x_0), 1) / \sqrt{1 + \gamma'(x_0)^2}$.
* `Papers.«arxiv-1411.4283».isCompact_curvedGraphRegion2D`, `curvedGraphCutCell2D`,
  `curvedGraphCutCell2D_vol_pos`, `curvedGraphCutCell2D_vol_eq_integral`: compactness, proved
  Gauss–Green `CutCellVolume 2` instance, strict volume positivity, and exact 1D integral volume
  formula $\int_{x_L}^{x_R} (\gamma(s) - y_B)\,\mathrm{d}s$.

## Source correspondence

* `method.tex`, Section 2:
  * Eq. (2.1) (lines 15–18) and lines 49–58, 104–109 (cut-cell control volumes $\mathcal{V}_v$
    with grid-aligned faces $\mathcal{A}_{v \pm \frac{1}{2}\boldsymbol{e}^d}$ and curved embedded
    boundary face $\mathcal{A}^b_v = \partial \Omega \cap \partial \mathcal{V}_v$):
    `curvedFlatSegmentFace2D`, `curvedBotFace2D`, `curvedLeftFace2D`, `curvedRightFace2D`,
    `curvedTopArcFace2D`, `curvedGraphCutCell2D`, `curvedGraphCutCell2D_vol_pos`,
    `curvedGraphCutCell2D_vol_eq_integral`.
* `tests.tex`, Subsection 3.5.1 (subgraph region underneath a smooth
  curve $y = \gamma(x)$): `curvedGraphCutCell2D`.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Interval

namespace Papers.arxiv_1411_4283

private theorem measurableEmbedding_graph (g : ℝ → ℝ) (hg : Measurable g) :
    MeasurableEmbedding (fun s : ℝ ↦ (![s, g s] : Fin 2 → ℝ)) := by
  refine ⟨fun s₁ s₂ h ↦ by simpa using congr_fun h 0,
    measurable_pi_iff.mpr (Fin.forall_fin_two.mpr ⟨measurable_id, hg⟩), fun A hA ↦ ?_⟩
  have himg : (fun s : ℝ ↦ (![s, g s] : Fin 2 → ℝ)) '' A =
      ((fun x : Fin 2 → ℝ ↦ x 0) ⁻¹' A) ∩ {x : Fin 2 → ℝ | x 1 = g (x 0)} := by
    ext x; constructor
    · rintro ⟨s, hs, rfl⟩; exact ⟨hs, rfl⟩
    · rintro ⟨hx₀, hx₁⟩; exact ⟨x 0, hx₀, funext (Fin.forall_fin_two.mpr ⟨rfl, hx₁.symm⟩)⟩
  rw [himg]
  exact (hA.preimage (continuous_apply 0).measurable).inter
    (measurableSet_eq_fun (continuous_apply 1).measurable (hg.comp (continuous_apply 0).measurable))

private theorem measurableEmbedding_vert (x₀ : ℝ) :
    MeasurableEmbedding (fun t : ℝ ↦ (![x₀, t] : Fin 2 → ℝ)) := by
  refine ⟨fun t₁ t₂ h ↦ by simpa using congr_fun h 1,
    measurable_pi_iff.mpr (Fin.forall_fin_two.mpr ⟨measurable_const, measurable_id⟩),
    fun A hA ↦ ?_⟩
  have himg : (fun t : ℝ ↦ (![x₀, t] : Fin 2 → ℝ)) '' A =
      {x : Fin 2 → ℝ | x 0 = x₀} ∩ ((fun x : Fin 2 → ℝ ↦ x 1) ⁻¹' A) := by
    ext x; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨rfl, ht⟩
    · rintro ⟨hx₀, hx₁⟩; exact ⟨x 1, hx₁, funext (Fin.forall_fin_two.mpr ⟨hx₀.symm, rfl⟩)⟩
  rw [himg]
  exact (isClosed_eq (continuous_apply 0) continuous_const).measurableSet.inter
    (hA.preimage (continuous_apply 1).measurable)

/-- Straight line-segment boundary face in $\mathbb{R}^2$ parametrized by `emb : ℝ → Fin 2 → ℝ`
on $[a, b]$ with constant outward unit normal `nrm`. -/
noncomputable def curvedFlatSegmentFace2D (emb : ℝ → Fin 2 → ℝ) (nrm : Fin 2 → ℝ)
    (a b : ℝ) (hemb : MeasurableEmbedding emb) (hcont : Continuous emb)
    (hunit : nrm 0 ^ 2 + nrm 1 ^ 2 = 1) : BoundaryFace 2 where
  region := emb '' Set.Icc a b
  surfMeasure := (MeasureTheory.volume.restrict (Set.Icc a b)).map emb
  outNormal := fun _ ↦ nrm
  measurableSet_region := by exact hemb.measurableSet_image.mpr measurableSet_Icc
  isBounded_region := by exact (isCompact_Icc.image hcont).isBounded
  surfMeasure_lt_top := by
    rw [Measure.map_apply hemb.measurable (hemb.measurableSet_image.mpr measurableSet_Icc),
      Set.preimage_image_eq _ hemb.injective, Measure.restrict_apply_self]
    exact isCompact_Icc.measure_lt_top
  measurable_outNormal := measurable_const
  outNormal_unit := fun _ _ ↦ by rwa [Fin.sum_univ_two]

@[simp]
theorem curvedFlatSegmentFace2D_region (emb : ℝ → Fin 2 → ℝ) (nrm : Fin 2 → ℝ)
    (a b : ℝ) (hemb : MeasurableEmbedding emb) (hcont : Continuous emb)
    (hunit : nrm 0 ^ 2 + nrm 1 ^ 2 = 1) :
    (curvedFlatSegmentFace2D emb nrm a b hemb hcont hunit).region = emb '' Set.Icc a b := rfl

@[simp]
theorem curvedFlatSegmentFace2D_outNormal (emb : ℝ → Fin 2 → ℝ) (nrm : Fin 2 → ℝ)
    (a b : ℝ) (hemb : MeasurableEmbedding emb) (hcont : Continuous emb)
    (hunit : nrm 0 ^ 2 + nrm 1 ^ 2 = 1) (x : Fin 2 → ℝ) :
    (curvedFlatSegmentFace2D emb nrm a b hemb hcont hunit).outNormal x = nrm := rfl

/-- Bottom horizontal boundary segment $[x_L, x_R] \times \{y_B\}$ of a 2D graph cut cell. -/
noncomputable def curvedBotFace2D (xL xR yB : ℝ) : BoundaryFace 2 :=
  curvedFlatSegmentFace2D (fun s ↦ ![s, yB]) ![0, -1] xL xR
    (by exact measurableEmbedding_graph (fun _ ↦ yB) measurable_const)
    (by exact continuous_pi (Fin.forall_fin_two.mpr ⟨continuous_id, continuous_const⟩))
    (by norm_num)

@[simp]
theorem curvedBotFace2D_outNormal (xL xR yB : ℝ) (x : Fin 2 → ℝ) :
    (curvedBotFace2D xL xR yB).outNormal x = ![0, -1] := rfl

/-- Left vertical boundary segment $\{x_L\} \times [y_B, y_{\mathrm{top}}]$ of a 2D graph cut
cell. -/
noncomputable def curvedLeftFace2D (xL yB yTop : ℝ) : BoundaryFace 2 :=
  curvedFlatSegmentFace2D (fun t ↦ ![xL, t]) ![-1, 0] yB yTop
    (by exact measurableEmbedding_vert xL)
    (by exact continuous_pi (Fin.forall_fin_two.mpr ⟨continuous_const, continuous_id⟩))
    (by norm_num)

@[simp]
theorem curvedLeftFace2D_outNormal (xL yB yTop : ℝ) (x : Fin 2 → ℝ) :
    (curvedLeftFace2D xL yB yTop).outNormal x = ![-1, 0] := rfl

/-- Right vertical boundary segment $\{x_R\} \times [y_B, y_{\mathrm{top}}]$ of a 2D graph cut
cell. -/
noncomputable def curvedRightFace2D (xR yB yTop : ℝ) : BoundaryFace 2 :=
  curvedFlatSegmentFace2D (fun t ↦ ![xR, t]) ![1, 0] yB yTop
    (by exact measurableEmbedding_vert xR)
    (by exact continuous_pi (Fin.forall_fin_two.mpr ⟨continuous_const, continuous_id⟩))
    (by norm_num)

@[simp]
theorem curvedRightFace2D_outNormal (xR yB yTop : ℝ) (x : Fin 2 → ℝ) :
    (curvedRightFace2D xR yB yTop).outNormal x = ![1, 0] := rfl

private theorem normalFlux_curvedFlatSegmentFace2D {emb : ℝ → Fin 2 → ℝ} {nrm : Fin 2 → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hemb : MeasurableEmbedding emb) (hcont : Continuous emb)
    (hunit : nrm 0 ^ 2 + nrm 1 ^ 2 = 1) (V : Fin 2 → (Fin 2 → ℝ) → ℝ) :
    (curvedFlatSegmentFace2D emb nrm a b hemb hcont hunit).normalFlux V =
      ∫ s in a..b, (V 0 (emb s) * nrm 0 + V 1 (emb s) * nrm 1) := by
  rw [BoundaryFace.normalFlux_def, curvedFlatSegmentFace2D, hemb.setIntegral_map]
  change ∫ s in emb ⁻¹' (emb '' Set.Icc a b), (∑ d : Fin 2, V d (emb s) * nrm d)
      ∂(MeasureTheory.volume.restrict (Set.Icc a b)) =
      ∫ s in a..b, (V 0 (emb s) * nrm 0 + V 1 (emb s) * nrm 1)
  rw [Set.preimage_image_eq _ hemb.injective, Measure.restrict_restrict measurableSet_Icc,
    Set.inter_self, intervalIntegral.integral_of_le hab,
    MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
  rw [Fin.sum_univ_two]

/-- Top curved embedded-boundary arc $\{(x_0, \gamma(x_0)) : x_0 \in [x_L, x_R]\}$ equipped with
arc-length pushforward measure $\sqrt{1 + \gamma'(s)^2}\,\mathrm{d}s$ and upward unit normal. -/
noncomputable def curvedTopArcFace2D (xL xR : ℝ) {γ : ℝ → ℝ} (hγ : ContDiff ℝ 1 γ) :
    BoundaryFace 2 where
  region := {x : Fin 2 → ℝ | x 0 ∈ Set.Icc xL xR ∧ x 1 = γ (x 0)}
  surfMeasure :=
    ((MeasureTheory.volume.restrict (Set.Icc xL xR)).withDensity
      (fun s ↦ ENNReal.ofReal (Real.sqrt (1 + deriv γ s ^ 2)))).map (fun s ↦ ![s, γ s])
  outNormal := fun x ↦
    ![-deriv γ (x 0) / Real.sqrt (1 + deriv γ (x 0) ^ 2),
      1 / Real.sqrt (1 + deriv γ (x 0) ^ 2)]
  measurableSet_region :=
    (measurableSet_Icc.preimage (continuous_apply 0).measurable).inter
      (isClosed_eq (continuous_apply 1) (hγ.continuous.comp (continuous_apply 0))).measurableSet
  isBounded_region := by
    have himg : {x : Fin 2 → ℝ | x 0 ∈ Set.Icc xL xR ∧ x 1 = γ (x 0)} =
        (fun s : ℝ ↦ (![s, γ s] : Fin 2 → ℝ)) '' Set.Icc xL xR := by
      ext x; constructor
      · rintro ⟨hx₀, hx₁⟩; exact ⟨x 0, hx₀, funext (Fin.forall_fin_two.mpr ⟨rfl, hx₁.symm⟩)⟩
      · rintro ⟨s, hs, rfl⟩; exact ⟨hs, rfl⟩
    rw [himg]
    exact (isCompact_Icc.image
      (continuous_pi (Fin.forall_fin_two.mpr ⟨continuous_id, hγ.continuous⟩))).isBounded
  surfMeasure_lt_top := by
    have hemb := measurableEmbedding_graph γ hγ.continuous.measurable
    have hmeas : MeasurableSet {x : Fin 2 → ℝ | x 0 ∈ Set.Icc xL xR ∧ x 1 = γ (x 0)} :=
      (measurableSet_Icc.preimage (continuous_apply 0).measurable).inter
        (isClosed_eq (continuous_apply 1) (hγ.continuous.comp (continuous_apply 0))).measurableSet
    rw [Measure.map_apply hemb.measurable hmeas]
    have hpre : (fun s : ℝ ↦ (![s, γ s] : Fin 2 → ℝ)) ⁻¹'
        {x : Fin 2 → ℝ | x 0 ∈ Set.Icc xL xR ∧ x 1 = γ (x 0)} = Set.Icc xL xR := by ext s; simp
    rw [hpre, withDensity_apply _ measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
      Set.inter_self]
    have hw_int : IntegrableOn (fun s ↦ Real.sqrt (1 + deriv γ s ^ 2)) (Set.Icc xL xR) :=
      (Real.continuous_sqrt.comp
        (continuous_const.add (hγ.continuous_deriv_one.pow 2))).integrableOn_Icc
    have heq : (fun s ↦ ENNReal.ofReal (Real.sqrt (1 + deriv γ s ^ 2))) =
        (fun s ↦ ‖Real.sqrt (1 + deriv γ s ^ 2)‖ₑ) :=
      funext fun s ↦ (Real.eNorm_eq_ofReal (Real.sqrt_nonneg _)).symm
    rw [heq]; exact hw_int.2
  measurable_outNormal := by
    have hd : Continuous (fun x : Fin 2 → ℝ ↦ deriv γ (x 0)) :=
      hγ.continuous_deriv_one.comp (continuous_apply 0)
    have hden : Continuous (fun x : Fin 2 → ℝ ↦ Real.sqrt (1 + deriv γ (x 0) ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.add (hd.pow 2))
    have hne : ∀ x : Fin 2 → ℝ, Real.sqrt (1 + deriv γ (x 0) ^ 2) ≠ 0 :=
      fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
    exact (continuous_pi (Fin.forall_fin_two.mpr
      ⟨hd.neg.div hden hne, continuous_const.div hden hne⟩)).measurable
  outNormal_unit := fun x _ ↦ by
    rw [Fin.sum_univ_two]
    have hpos : 0 < 1 + deriv γ (x 0) ^ 2 := by positivity
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_pow, neg_sq, one_pow,
      Real.sq_sqrt hpos.le]
    rw [← add_div, add_comm, div_self hpos.ne']

@[simp]
theorem curvedTopArcFace2D_region (xL xR : ℝ) {γ : ℝ → ℝ} (hγ : ContDiff ℝ 1 γ) :
    (curvedTopArcFace2D xL xR hγ).region =
      {x : Fin 2 → ℝ | x 0 ∈ Set.Icc xL xR ∧ x 1 = γ (x 0)} := rfl

private theorem normalFlux_curvedTopArcFace2D {xL xR : ℝ} (hx : xL ≤ xR) {γ : ℝ → ℝ}
    (hγ : ContDiff ℝ 1 γ) (V : Fin 2 → (Fin 2 → ℝ) → ℝ) :
    (curvedTopArcFace2D xL xR hγ).normalFlux V =
      ∫ s in xL..xR, (-V 0 ![s, γ s] * deriv γ s + V 1 ![s, γ s]) := by
  have hemb := measurableEmbedding_graph γ hγ.continuous.measurable
  have hpre : (fun s : ℝ ↦ (![s, γ s] : Fin 2 → ℝ)) ⁻¹' (curvedTopArcFace2D xL xR hγ).region =
      Set.Icc xL xR := by ext s; simp [curvedTopArcFace2D]
  set w : ℝ → ℝ := fun s ↦ Real.sqrt (1 + deriv γ s ^ 2)
  have hw_meas : Measurable (fun s ↦ ENNReal.ofReal (w s)) :=
    (Real.continuous_sqrt.comp
      (continuous_const.add (hγ.continuous_deriv_one.pow 2))).measurable.ennreal_ofReal
  have hw_top : ∀ᵐ s ∂(MeasureTheory.volume.restrict (Set.Icc xL xR)).restrict (Set.Icc xL xR),
      ENNReal.ofReal (w s) < ⊤ := Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [BoundaryFace.normalFlux_def, curvedTopArcFace2D, hemb.setIntegral_map]
  change ∫ s in (fun s : ℝ ↦ (![s, γ s] : Fin 2 → ℝ)) ⁻¹' (curvedTopArcFace2D xL xR hγ).region,
      (∑ d : Fin 2, V d ![s, γ s] * (![-deriv γ s / w s, 1 / w s] : Fin 2 → ℝ) d)
      ∂((MeasureTheory.volume.restrict (Set.Icc xL xR)).withDensity
        (fun s ↦ ENNReal.ofReal (w s)))
      = ∫ s in xL..xR, (-V 0 ![s, γ s] * deriv γ s + V 1 ![s, γ s])
  rw [hpre, setIntegral_withDensity_eq_setIntegral_toReal_smul hw_meas hw_top _ measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc, Set.inter_self,
    intervalIntegral.integral_of_le hx, MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
  have hw_pos : 0 < w s := Real.sqrt_pos.mpr (by positivity)
  rw [ENNReal.toReal_ofReal hw_pos.le, smul_eq_mul, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hw_pos.ne']

/-- Compactness of the planar subgraph cut-cell region
$\{(x_0, x_1) \in \mathbb{R}^2 : x_0 \in [x_L, x_R],\, x_1 \in [y_B, \gamma(x_0)]\}$ for any
continuous boundary curve $\gamma$. -/
theorem isCompact_curvedGraphRegion2D (xL xR yB : ℝ) {γ : ℝ → ℝ} (hγ : Continuous γ) :
    IsCompact {x : Fin 2 → ℝ | x 0 ∈ Set.Icc xL xR ∧ x 1 ∈ Set.Icc yB (γ (x 0))} := by
  by_cases hx : xL ≤ xR
  · obtain ⟨pM, _, hpM⟩ := (isCompact_Icc (a := xL) (b := xR)).exists_isMaxOn
      ⟨xL, le_rfl, hx⟩ hγ.continuousOn
    have hclosed : IsClosed {x : Fin 2 → ℝ | x 0 ∈ Set.Icc xL xR ∧ x 1 ∈ Set.Icc yB (γ (x 0))} := by
      have heq : {x : Fin 2 → ℝ | x 0 ∈ Set.Icc xL xR ∧ x 1 ∈ Set.Icc yB (γ (x 0))} =
          ((fun x : Fin 2 → ℝ ↦ x 0) ⁻¹' Set.Icc xL xR) ∩
            ({x | yB ≤ x 1} ∩ {x | x 1 ≤ γ (x 0)}) := by ext x; simp [Set.mem_Icc, and_assoc]
      rw [heq]
      exact (isClosed_Icc.preimage (continuous_apply 0)).inter
        ((isClosed_le continuous_const (continuous_apply 1)).inter
          (isClosed_le (continuous_apply 1) (hγ.comp (continuous_apply 0))))
    refine IsCompact.of_isClosed_subset (isCompact_Icc (a := ![xL, yB]) (b := ![xR, max yB (γ pM)]))
      hclosed fun x hx_mem ↦ ⟨Fin.forall_fin_two.mpr ⟨hx_mem.1.1, hx_mem.2.1⟩,
        Fin.forall_fin_two.mpr ⟨hx_mem.1.2,
          hx_mem.2.2.trans ((isMaxOn_iff.mp hpM (x 0) hx_mem.1).trans (le_max_right yB (γ pM)))⟩⟩
  · have hemp : {x : Fin 2 → ℝ | x 0 ∈ Set.Icc xL xR ∧ x 1 ∈ Set.Icc yB (γ (x 0))} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
      exact fun ⟨⟨h1, h2⟩, _⟩ ↦ hx (h1.trans h2)
    rw [hemp]; exact isCompact_empty

private theorem hasDerivAt_pair_fst (f : (Fin 2 → ℝ) → ℝ) {s t : ℝ}
    (hf : DifferentiableAt ℝ f ![s, t]) :
    HasDerivAt (fun τ ↦ f ![τ, t]) (coordPartial 0 f ![s, t]) s := by
  rw [coordPartial_def]
  refine hf.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_pi.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩))
  · simp only [Matrix.cons_val_zero, Pi.single_eq_same]; exact hasDerivAt_id' s
  · simp only [Matrix.cons_val_one]; rw [Pi.single_eq_of_ne (by decide)]; exact hasDerivAt_const s t

private theorem hasDerivAt_pair_snd (f : (Fin 2 → ℝ) → ℝ) {s t : ℝ}
    (hf : DifferentiableAt ℝ f ![s, t]) :
    HasDerivAt (fun τ ↦ f ![s, τ]) (coordPartial 1 f ![s, t]) t := by
  rw [coordPartial_def]
  refine hf.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩))
  · simp only [Matrix.cons_val_zero]; rw [Pi.single_eq_of_ne (by decide)]
    exact hasDerivAt_const t s
  · simp only [Matrix.cons_val_one, Pi.single_eq_same]; exact hasDerivAt_id' t

private theorem setIntegral_curvedGraphRegion2D_eq_iterated {xL xR yB : ℝ} (hx : xL ≤ xR)
    {γ : ℝ → ℝ} (hγ : Continuous γ) (hy : ∀ s ∈ Set.Icc xL xR, yB ≤ γ s)
    {g : (Fin 2 → ℝ) → ℝ} (hg : Continuous g) :
    ∫ x in {x : Fin 2 → ℝ | x 0 ∈ Set.Icc xL xR ∧ x 1 ∈ Set.Icc yB (γ (x 0))}, g x =
      ∫ s in xL..xR, ∫ t in yB..(γ s), g ![s, t] := by
  set R₂ : Set (Fin 2 → ℝ) :=
    {x : Fin 2 → ℝ | x 0 ∈ Set.Icc xL xR ∧ x 1 ∈ Set.Icc yB (γ (x 0))}
  set Rp : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Set.Icc xL xR ∧ p.2 ∈ Set.Icc yB (γ p.1)}
  let e : (ℝ × ℝ) ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
  have he_vol : MeasurePreserving e MeasureTheory.volume MeasureTheory.volume :=
    (volume_preserving_finTwoArrow ℝ).symm
  have he_pre : e ⁻¹' R₂ = Rp := by ext ⟨s, t⟩; simp [e, R₂, Rp]
  have hRp_meas : MeasurableSet Rp := by
    rw [← he_pre]
    exact (isCompact_curvedGraphRegion2D xL xR yB hγ).isClosed.measurableSet.preimage e.measurable
  have hg_int_R₂ : IntegrableOn g R₂ :=
    hg.continuousOn.integrableOn_compact (isCompact_curvedGraphRegion2D xL xR yB hγ)
  have hg_prod : Integrable (Rp.indicator (fun p ↦ g (e p)))
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
    rw [← Measure.volume_eq_prod, integrable_indicator_iff hRp_meas, ← he_pre]
    exact (he_vol.integrableOn_comp_preimage e.measurableEmbedding).mpr hg_int_R₂
  rw [← he_vol.setIntegral_preimage_emb e.measurableEmbedding g R₂, he_pre,
    ← MeasureTheory.integral_indicator hRp_meas, Measure.volume_eq_prod,
    MeasureTheory.integral_prod _ hg_prod]
  have houter : (fun s ↦ ∫ t, Rp.indicator (fun p ↦ g (e p)) (s, t)) =
      (Set.Icc xL xR).indicator (fun s ↦ ∫ t in yB..(γ s), g ![s, t]) := by
    funext s; by_cases hs : s ∈ Set.Icc xL xR
    · have hslice : (fun t ↦ Rp.indicator (fun p ↦ g (e p)) (s, t)) =
          (Set.Icc yB (γ s)).indicator (fun t ↦ g ![s, t]) := by
        funext t; by_cases ht : t ∈ Set.Icc yB (γ s)
        · have hp : (s, t) ∈ Rp := ⟨hs, ht⟩; simp [hp, ht, e]
        · have hp : (s, t) ∉ Rp := fun h ↦ ht h.2; simp [hp, ht]
      rw [Set.indicator_of_mem hs, hslice, MeasureTheory.integral_indicator measurableSet_Icc,
        intervalIntegral.integral_of_le (hy s hs),
        MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc]
    · have hslice : (fun t ↦ Rp.indicator (fun p ↦ g (e p)) (s, t)) = 0 := by
        funext t; have hp : (s, t) ∉ Rp := fun h ↦ hs h.1; simp [hp]
      rw [Set.indicator_of_notMem hs, hslice, Pi.zero_def, MeasureTheory.integral_zero]
  rw [houter, MeasureTheory.integral_indicator measurableSet_Icc,
    intervalIntegral.integral_of_le hx, MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc]

/-- Genuine 2D cut-cell control volume
$\{(x_0, x_1) \in \mathbb{R}^2 : x_0 \in [x_L, x_R],\, x_1 \in [y_B, \gamma(x_0)]\}$ bounded by
three grid-aligned segments and a curved $C^1$ embedded-boundary arc $y = \gamma(x)$. -/
noncomputable def curvedGraphCutCell2D {xL xR yB : ℝ} (hx : xL < xR) {γ : ℝ → ℝ}
    (hγ : ContDiff ℝ 1 γ) (hy : ∀ x ∈ Set.Icc xL xR, yB < γ x) : CutCellVolume 2 where
  region := {x : Fin 2 → ℝ | x 0 ∈ Set.Icc xL xR ∧ x 1 ∈ Set.Icc yB (γ (x 0))}
  measurableSet_region := by
    exact (isCompact_curvedGraphRegion2D xL xR yB hγ.continuous).isClosed.measurableSet
  isBounded_region := by exact (isCompact_curvedGraphRegion2D xL xR yB hγ.continuous).isBounded
  volume_lt_top := by exact (isCompact_curvedGraphRegion2D xL xR yB hγ.continuous).measure_lt_top
  faceCount := 4
  faces := ![curvedBotFace2D xL xR yB, curvedLeftFace2D xL yB (γ xL),
    curvedRightFace2D xR yB (γ xR), curvedTopArcFace2D xL xR hγ]
  gaussGreen := fun V hV ↦ by
    have hy_le : ∀ s ∈ Set.Icc xL xR, yB ≤ γ s := fun s hs ↦ (hy s hs).le
    have hV0_diff : Differentiable ℝ (V 0) := (hV 0).differentiable one_ne_zero
    have hV1_diff : Differentiable ℝ (V 1) := (hV 1).differentiable one_ne_zero
    have hd0_cont : Continuous (coordPartial 0 (V 0)) :=
      continuous_coordPartial 0 (hV 0) one_ne_zero
    have hd1_cont : Continuous (coordPartial 1 (V 1)) :=
      continuous_coordPartial 1 (hV 1) one_ne_zero
    have hdiv_cont : Continuous (divVec V) := by
      have heq : divVec V = fun x ↦ coordPartial 0 (V 0) x + coordPartial 1 (V 1) x := by
        funext x; simp [divVec_def, Fin.sum_univ_two]
      rw [heq]; exact hd0_cont.add hd1_cont
    rw [setIntegral_curvedGraphRegion2D_eq_iterated hx.le hγ.continuous hy_le hdiv_cont]
    obtain ⟨pM, hpM_mem, hpM⟩ := (isCompact_Icc (a := xL) (b := xR)).exists_isMaxOn
      ⟨xL, le_rfl, hx.le⟩ hγ.continuous.continuousOn
    set M := γ pM
    have hyBM : yB ≤ M := (hy pM hpM_mem).le
    have hγ_mem : MapsTo γ (Set.Icc xL xR) (Set.Icc yB M) :=
      fun s hs ↦ ⟨hy_le s hs, isMaxOn_iff.mp hpM s hs⟩
    set F₀ : ℝ → ℝ → ℝ := fun t s ↦ V 0 ![s, t]
    set Ft₀ : ℝ → ℝ → ℝ := fun t s ↦ coordPartial 0 (V 0) ![s, t]
    have hF₀_cont : ContinuousOn (Function.uncurry F₀) (Set.Icc yB M ×ˢ Set.Icc xL xR) :=
      ((hV 0).continuous.comp
        (continuous_pi (Fin.forall_fin_two.mpr ⟨continuous_snd, continuous_fst⟩))).continuousOn
    have hFt₀_cont : ContinuousOn (Function.uncurry Ft₀) (Set.Icc yB M ×ˢ Set.Icc xL xR) :=
      (hd0_cont.comp
        (continuous_pi (Fin.forall_fin_two.mpr ⟨continuous_snd, continuous_fst⟩))).continuousOn
    have hΨ_cont : ContinuousOn (fun s ↦ ∫ t in yB..(γ s), F₀ t s) (Set.Icc xL xR) :=
      intervalIntegral.continuousOn_integral_upper_of_continuousOn hF₀_cont ⟨le_rfl, hyBM⟩
        hγ.continuous.continuousOn hγ_mem
    have hΨ'_cont : ContinuousOn
        (fun s ↦ F₀ (γ s) s * deriv γ s + ∫ t in yB..(γ s), Ft₀ t s) (Set.Icc xL xR) :=
      (((hV 0).continuous.comp
        (continuous_pi (Fin.forall_fin_two.mpr ⟨continuous_id, hγ.continuous⟩))).mul
        hγ.continuous_deriv_one).continuousOn.add
        (intervalIntegral.continuousOn_integral_upper_of_continuousOn hFt₀_cont ⟨le_rfl, hyBM⟩
          hγ.continuous.continuousOn hγ_mem)
    have hΨ_deriv : ∀ s ∈ Set.Ioo xL xR \ (∅ : Set ℝ),
        HasDerivAt (fun τ ↦ ∫ t in yB..(γ τ), F₀ t τ)
          (F₀ (γ s) s * deriv γ s + ∫ t in yB..(γ s), Ft₀ t s) s := by
      rintro s ⟨hs_ioo, -⟩
      have hw := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
        hF₀_cont hFt₀_cont
        (fun t _ τ _ ↦ (hasDerivAt_pair_fst (V 0) (hV0_diff ![τ, t])).hasDerivWithinAt)
        ⟨le_rfl, hyBM⟩ (Set.Ioo_subset_Icc_self hs_ioo)
        (eventually_mem_nhdsWithin.mono fun τ hτ ↦ hγ_mem hτ)
        (hγ.differentiable one_ne_zero s).hasDerivAt.hasDerivWithinAt
      exact hw.hasDerivAt (Icc_mem_nhds hs_ioo.1 hs_ioo.2)
    have hFTC₀ := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le
      (fun s ↦ ∫ t in yB..(γ s), F₀ t s)
      (fun s ↦ F₀ (γ s) s * deriv γ s + ∫ t in yB..(γ s), Ft₀ t s)
      hx.le Set.countable_empty hΨ_cont hΨ_deriv
      (hΨ'_cont.intervalIntegrable_of_Icc hx.le)
    have hinner : ∀ s ∈ Set.Icc xL xR,
        (∫ t in yB..(γ s), divVec V ![s, t]) =
          (∫ t in yB..(γ s), Ft₀ t s) + (V 1 ![s, γ s] - V 1 ![s, yB]) := fun s _ ↦ by
      have hi0 : IntervalIntegrable (fun t ↦ Ft₀ t s) MeasureTheory.volume yB (γ s) :=
        (hd0_cont.comp (continuous_pi
          (Fin.forall_fin_two.mpr ⟨continuous_const, continuous_id⟩))).intervalIntegrable _ _
      have hi1 : IntervalIntegrable (fun t ↦ coordPartial 1 (V 1) ![s, t])
          MeasureTheory.volume yB (γ s) :=
        (hd1_cont.comp (continuous_pi
          (Fin.forall_fin_two.mpr ⟨continuous_const, continuous_id⟩))).intervalIntegrable _ _
      have hdiv_eq : (fun t ↦ divVec V ![s, t]) =
          fun t ↦ Ft₀ t s + coordPartial 1 (V 1) ![s, t] := by
        funext t; simp [divVec_def, Fin.sum_univ_two, Ft₀]
      rw [hdiv_eq, intervalIntegral.integral_add hi0 hi1,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ hasDerivAt_pair_snd (V 1) (hV1_diff ![s, t])) hi1]
    have hcongr : (∫ s in xL..xR, ∫ t in yB..(γ s), divVec V ![s, t]) =
        ∫ s in xL..xR, ((∫ t in yB..(γ s), Ft₀ t s) + (V 1 ![s, γ s] - V 1 ![s, yB])) :=
      intervalIntegral.integral_congr (by rwa [Set.uIcc_of_le hx.le])
    have hi_Ft₀ : IntervalIntegrable (fun s ↦ ∫ t in yB..(γ s), Ft₀ t s)
        MeasureTheory.volume xL xR :=
      (intervalIntegral.continuousOn_integral_upper_of_continuousOn hFt₀_cont ⟨le_rfl, hyBM⟩
        hγ.continuous.continuousOn hγ_mem).intervalIntegrable_of_Icc hx.le
    have hi_bdy₀ : IntervalIntegrable (fun s ↦ F₀ (γ s) s * deriv γ s)
        MeasureTheory.volume xL xR :=
      (((hV 0).continuous.comp
        (continuous_pi (Fin.forall_fin_two.mpr ⟨continuous_id, hγ.continuous⟩))).mul
        hγ.continuous_deriv_one).intervalIntegrable _ _
    have hi_top₁ : IntervalIntegrable (fun s ↦ V 1 ![s, γ s]) MeasureTheory.volume xL xR :=
      ((hV 1).continuous.comp
        (continuous_pi
          (Fin.forall_fin_two.mpr ⟨continuous_id, hγ.continuous⟩))).intervalIntegrable _ _
    have hi_bot₁ : IntervalIntegrable (fun s ↦ V 1 ![s, yB]) MeasureTheory.volume xL xR :=
      ((hV 1).continuous.comp
        (continuous_pi
          (Fin.forall_fin_two.mpr ⟨continuous_id, continuous_const⟩))).intervalIntegrable _ _
    have hFTC₀' : (∫ s in xL..xR, F₀ (γ s) s * deriv γ s) +
        (∫ s in xL..xR, ∫ t in yB..(γ s), Ft₀ t s) =
        (∫ t in yB..(γ xR), F₀ t xR) - ∫ t in yB..(γ xL), F₀ t xL := by
      rwa [intervalIntegral.integral_add hi_bdy₀ hi_Ft₀] at hFTC₀
    rw [hcongr, intervalIntegral.integral_add hi_Ft₀ (hi_top₁.sub hi_bot₁),
      intervalIntegral.integral_sub hi_top₁ hi_bot₁]
    have hsum4 : (∑ j : Fin 4,
        (![curvedBotFace2D xL xR yB, curvedLeftFace2D xL yB (γ xL),
          curvedRightFace2D xR yB (γ xR), curvedTopArcFace2D xL xR hγ] j).normalFlux V) =
        (curvedBotFace2D xL xR yB).normalFlux V +
          (curvedLeftFace2D xL yB (γ xL)).normalFlux V +
          (curvedRightFace2D xR yB (γ xR)).normalFlux V +
          (curvedTopArcFace2D xL xR hγ).normalFlux V := by
      rw [Fin.sum_univ_four]; simp [add_assoc]
    have hbot_flux : (curvedBotFace2D xL xR yB).normalFlux V = -∫ s in xL..xR, V 1 ![s, yB] := by
      rw [curvedBotFace2D, normalFlux_curvedFlatSegmentFace2D hx.le]
      simp [intervalIntegral.integral_neg]
    have hleft_flux :
        (curvedLeftFace2D xL yB (γ xL)).normalFlux V = -∫ t in yB..(γ xL), V 0 ![xL, t] := by
      rw [curvedLeftFace2D, normalFlux_curvedFlatSegmentFace2D (hy xL ⟨le_rfl, hx.le⟩).le]
      simp [intervalIntegral.integral_neg]
    have hright_flux :
        (curvedRightFace2D xR yB (γ xR)).normalFlux V = ∫ t in yB..(γ xR), V 0 ![xR, t] := by
      rw [curvedRightFace2D, normalFlux_curvedFlatSegmentFace2D (hy xR ⟨hx.le, le_rfl⟩).le]; simp
    have htop_split : (curvedTopArcFace2D xL xR hγ).normalFlux V =
        (∫ s in xL..xR, V 1 ![s, γ s]) - ∫ s in xL..xR, F₀ (γ s) s * deriv γ s := by
      rw [normalFlux_curvedTopArcFace2D hx.le hγ]
      have hsub_eq : (fun s ↦ -V 0 ![s, γ s] * deriv γ s + V 1 ![s, γ s]) =
          fun s ↦ V 1 ![s, γ s] - F₀ (γ s) s * deriv γ s := by funext s; simp only [F₀]; ring
      rw [hsub_eq, intervalIntegral.integral_sub hi_top₁ hi_bdy₀]
    rw [hsum4, hbot_flux, hleft_flux, hright_flux, htop_split]
    dsimp only [F₀] at hFTC₀'
    linarith

@[simp]
theorem curvedGraphCutCell2D_region {xL xR yB : ℝ} (hx : xL < xR) {γ : ℝ → ℝ}
    (hγ : ContDiff ℝ 1 γ) (hy : ∀ x ∈ Set.Icc xL xR, yB < γ x) :
    (curvedGraphCutCell2D hx hγ hy).region =
      {x : Fin 2 → ℝ | x 0 ∈ Set.Icc xL xR ∧ x 1 ∈ Set.Icc yB (γ (x 0))} := rfl

@[simp]
theorem curvedGraphCutCell2D_faceCount {xL xR yB : ℝ} (hx : xL < xR) {γ : ℝ → ℝ}
    (hγ : ContDiff ℝ 1 γ) (hy : ∀ x ∈ Set.Icc xL xR, yB < γ x) :
    (curvedGraphCutCell2D hx hγ hy).faceCount = 4 := rfl

/-- Exact iterated-integral volume formula
$|\mathcal{V}_v| = \int_{x_L}^{x_R} (\gamma(s) - y_B)\,\mathrm{d}s$ for `curvedGraphCutCell2D`. -/
theorem curvedGraphCutCell2D_vol_eq_integral {xL xR yB : ℝ} (hx : xL < xR) {γ : ℝ → ℝ}
    (hγ : ContDiff ℝ 1 γ) (hy : ∀ x ∈ Set.Icc xL xR, yB < γ x) :
    (curvedGraphCutCell2D hx hγ hy).vol = ∫ s in xL..xR, (γ s - yB) := by
  have h1 : (curvedGraphCutCell2D hx hγ hy).vol =
      ∫ _ in (curvedGraphCutCell2D hx hγ hy).region, (1 : ℝ) := by
    rw [CutCellVolume.vol_def, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
  rw [h1, curvedGraphCutCell2D_region,
    setIntegral_curvedGraphRegion2D_eq_iterated hx.le hγ.continuous (fun s hs ↦ (hy s hs).le)
      continuous_const]
  exact intervalIntegral.integral_congr fun s _ ↦ by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]

/-- Strict positivity $0 < |\mathcal{V}_v|$ of the 2D curved embedded-boundary cut cell volume. -/
theorem curvedGraphCutCell2D_vol_pos {xL xR yB : ℝ} (hx : xL < xR) {γ : ℝ → ℝ}
    (hγ : ContDiff ℝ 1 γ) (hy : ∀ x ∈ Set.Icc xL xR, yB < γ x) :
    0 < (curvedGraphCutCell2D hx hγ hy).vol := by
  obtain ⟨pm, hpm_mem, hpm⟩ := (isCompact_Icc (a := xL) (b := xR)).exists_isMinOn
    ⟨xL, le_rfl, hx.le⟩ hγ.continuous.continuousOn
  have hy_min : yB < γ pm := hy pm hpm_mem
  have hsub : Set.Icc (![xL, yB] : Fin 2 → ℝ) ![xR, γ pm] ⊆
      (curvedGraphCutCell2D hx hγ hy).region := fun x hx_mem ↦ by
    have h0 := Fin.forall_fin_two.mp hx_mem.1
    have h1 := Fin.forall_fin_two.mp hx_mem.2
    exact ⟨⟨h0.1, h1.1⟩, ⟨h0.2, h1.2.trans (isMinOn_iff.mp hpm (x 0) ⟨h0.1, h1.1⟩)⟩⟩
  have hle_box : (![xL, yB] : Fin 2 → ℝ) ≤ ![xR, γ pm] :=
    Fin.forall_fin_two.mpr ⟨hx.le, hy_min.le⟩
  have hbox_pos : 0 < MeasureTheory.volume.real (Set.Icc (![xL, yB] : Fin 2 → ℝ) ![xR, γ pm]) := by
    rw [Measure.real_def, Real.volume_Icc_pi_toReal hle_box, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy_min)
  exact hbox_pos.trans_le
    (MeasureTheory.measureReal_mono hsub (curvedGraphCutCell2D hx hγ hy).volume_lt_top.ne)

end Papers.arxiv_1411_4283
