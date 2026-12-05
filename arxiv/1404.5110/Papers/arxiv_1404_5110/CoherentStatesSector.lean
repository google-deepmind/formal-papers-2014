module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Fakhri, B. Mojaveri, "Generalized
   Coherent States for the Spherical Harmonics $Y_{m}^{m}(\theta,\phi)$", arXiv:1404.5110v1,
   https://arxiv.org/abs/1404.5110, DOI: https://doi.org/10.1142/S0217751X10048226. Original
   paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.SurfaceMeasure
public import Papers.arxiv_1404_5110.Defs

import PaperLib.Analysis.Polynomial.BernsteinEnvelope
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Papers.arxiv_1404_5110.GeneratingFunctions

/-!
# Generalized Coherent States for Sector Hilbert Spaces $\mathcal{H}_k$

Formalizes the first part of Section 3 (Equations (7)–(9)) of H. Fakhri and B. Mojaveri
(`arXiv:1404.5110v1`) under standard Lean axioms:

* **Equations (7)–(8)**: Identification of the $L^2(\Omega)$ inner product on `solidAngleMeasure`
  with the iterated angular integral $\int_0^\pi \int_0^{2\pi} f^*(\theta,\phi) g(\theta,\phi)
  \sin\theta\,d\phi\,d\theta$, pushforward of `solidAngleMeasure` onto the canonical surface
  measure `volume.toSphere` on $\mathbb{S}^2 \subset \mathbb{R}^3$, and full spherical harmonic
  ket orthonormality $\langle l, m \mid l', m'\rangle = \delta_{l,l'}\delta_{m,m'}$.
* **Sector Hilbert spaces $\mathcal{H}_k$**: Orthonormality of $\{|2k+m, m\rangle\}_{m \ge -k}$,
  infinite-dimensionality of `coherentSubspace k`, canonical `HilbertBasis` structure
  `sectorHilbertBasis k`, and the completeness expansion
  $\sum_{m = -k}^\infty |2k+m, m\rangle\langle 2k+m, m| = I_{\mathcal{H}_k}$ (together with its
  $k = 0$ specialization).
* **Equation (9)**: Coefficient $\ell^2$ and Hilbert-space summability of the generalized
  coherent states $|z\rangle_k$, basis inner product `inner_sectorBasis_coherentStateKet`,
  reduction to Equation (4)'s generating function `evenGenFun`
  (`coherentStateWavefun_eq_mul_evenGenFun`), pointwise convergence to
  `coherentStateCompactWavefun`, and $L^2(\Omega)$ identification.

## Main declarations

* `Papers.«arxiv-1404.5110».inner_toLp_solidAngleMeasure`,
  `Papers.«arxiv-1404.5110».map_solidAngleMeasure_eq_toSphere`,
  `Papers.«arxiv-1404.5110».inner_sphericalKetLp`.
* `Papers.«arxiv-1404.5110».orthonormal_sectorBasis`,
  `Papers.«arxiv-1404.5110».not_finiteDimensional_coherentSubspace`,
  `Papers.«arxiv-1404.5110».sectorHilbertBasis`,
  `Papers.«arxiv-1404.5110».hasSum_ketBra_coherentSubspace`,
  `Papers.«arxiv-1404.5110».hasSum_ketBra_coherentSubspace_zero`.
* `Papers.«arxiv-1404.5110».summable_coherentSeriesCoeff_smul`,
  `Papers.«arxiv-1404.5110».inner_sectorBasis_coherentStateKet`,
  `Papers.«arxiv-1404.5110».coherentStateWavefun_eq_mul_evenGenFun`,
  `Papers.«arxiv-1404.5110».coherentStateWavefun_eq_compact`,
  `Papers.«arxiv-1404.5110».toLp_coherentStateCompactWavefun`.

## Source correspondence

* `main.tex` (`arXiv:1404.5110v1`), Section 3 (lines 171–210, 231).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_1404_5110


/-! ## Equations (7) & (8): Solid-Angle Inner Product, $\mathbb{S}^2$ Bridge, and Orthonormality -/

/-- Iterated solid-angle integral representation of the $L^2(\Omega)$ inner product on continuous
representatives, matching Section 3, Equation (8). -/
theorem inner_toLp_solidAngleMeasure {f g : ℝ → ℝ → ℂ}
    (hf : MemLp (fun p : ℝ × ℝ ↦ f p.1 p.2) 2 solidAngleMeasure)
    (hg : MemLp (fun p : ℝ × ℝ ↦ g p.1 p.2) 2 solidAngleMeasure)
    (hcont_f : Continuous (fun p : ℝ × ℝ ↦ f p.1 p.2))
    (hcont_g : Continuous (fun p : ℝ × ℝ ↦ g p.1 p.2)) :
    ⟪hf.toLp (fun p : ℝ × ℝ ↦ f p.1 p.2), hg.toLp (fun p : ℝ × ℝ ↦ g p.1 p.2)⟫_ℂ =
      ∫ θ in (0 : ℝ)..π,
        (∫ φ in (0 : ℝ)..(2 * π), star (f θ φ) * g θ φ) * (Real.sin θ : ℂ) := by
  let U : Set (ℝ × ℝ) := Ioo 0 π ×ˢ Ioo 0 (2 * π)
  have hUm : MeasurableSet U := measurableSet_Ioo.prod measurableSet_Ioo
  rw [L2.inner_def]
  have hae : (fun p : ℝ × ℝ ↦ ⟪(hf.toLp fun q : ℝ × ℝ ↦ f q.1 q.2) p,
      (hg.toLp fun q : ℝ × ℝ ↦ g q.1 q.2) p⟫_ℂ) =ᵐ[solidAngleMeasure]
      fun p ↦ star (f p.1 p.2) * g p.1 p.2 := by
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with p hpf hpg
    rw [hpf, hpg, RCLike.inner_apply, starRingEnd_apply, mul_comm]
  rw [integral_congr_ae hae, solidAngleMeasure_def]
  have hdm : Measurable fun p : ℝ × ℝ ↦ Real.toNNReal (Real.sin p.1) := by fun_prop
  have hsin : ∀ p ∈ U, Real.toNNReal (Real.sin p.1) • (star (f p.1 p.2) * g p.1 p.2) =
      Real.sin p.1 • (star (f p.1 p.2) * g p.1 p.2) := fun p hp ↦ by
    have hsp : 0 < Real.sin p.1 := Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2
    simp [NNReal.smul_def, Real.coe_toNNReal _ hsp.le]
  rw [show (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.sin p.1)) =
      fun p ↦ (Real.toNNReal (Real.sin p.1) : ℝ≥0∞) from rfl,
    integral_withDensity_eq_integral_smul hdm _, setIntegral_congr_fun hUm hsin]
  have hcont_prod : Continuous fun p : ℝ × ℝ ↦
      Real.sin p.1 • (star (f p.1 p.2) * g p.1 p.2) :=
    (Real.continuous_sin.comp continuous_fst).smul ((continuous_star.comp hcont_f).mul hcont_g)
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ Real.sin p.1 • (star (f p.1 p.2) * g p.1 p.2))
      (volume.restrict U) :=
    (hcont_prod.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [show volume.restrict U =
      (volume.restrict (Ioo 0 π)).prod (volume.restrict (Ioo 0 (2 * π))) by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]] at hint_prod ⊢
  rw [integral_prod _ hint_prod, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  dsimp only
  rw [integral_smul, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π),
    Complex.real_smul, mul_comm]

/-- Identification of the `solidAngleMeasure` inner product with `SphericalHarmonic.sphericalInner`
in swapped `(φ, θ)` argument order. -/
theorem inner_toLp_eq_sphericalInner {f g : ℝ → ℝ → ℂ}
    (hf : MemLp (fun p : ℝ × ℝ ↦ f p.1 p.2) 2 solidAngleMeasure)
    (hg : MemLp (fun p : ℝ × ℝ ↦ g p.1 p.2) 2 solidAngleMeasure)
    (hcont_f : Continuous (fun p : ℝ × ℝ ↦ f p.1 p.2))
    (hcont_g : Continuous (fun p : ℝ × ℝ ↦ g p.1 p.2)) :
    ⟪hf.toLp (fun p : ℝ × ℝ ↦ f p.1 p.2), hg.toLp (fun p : ℝ × ℝ ↦ g p.1 p.2)⟫_ℂ =
      SphericalHarmonic.sphericalInner (fun φ θ ↦ g θ φ) (fun φ θ ↦ f θ φ) := by
  rw [inner_toLp_solidAngleMeasure hf hg hcont_f hcont_g, SphericalHarmonic.sphericalInner_def]
  simp_rw [mul_comm (g _ _)]

/-- Equality of $2\pi$-periodic Lebesgue integrals on $(-\pi, \pi)$ and $(0, 2\pi)$. -/
theorem setLIntegral_Ioo_neg_pi_pi_eq_zero_two_pi {g : ℝ → ℝ≥0∞}
    (hper : Function.Periodic g (2 * π)) :
    ∫⁻ φ in Ioo (-π) π, g φ = ∫⁻ φ in Ioo 0 (2 * π), g φ := by
  have hpi : 0 < π := Real.pi_pos
  have h1 : Ioo (-π) 0 ∪ Ico 0 π = Ioo (-π) π :=
    Ioo_union_Ico_eq_Ioo (by linarith) hpi.le
  have h2 : Ioo 0 π ∪ Ico π (2 * π) = Ioo 0 (2 * π) :=
    Ioo_union_Ico_eq_Ioo hpi (by linarith)
  have hd1 : Disjoint (Ioo (-π) 0) (Ico 0 π) :=
    disjoint_iff_inf_le.mpr fun x ⟨hx1, hx2⟩ ↦ hx1.2.not_ge hx2.1
  have hd2 : Disjoint (Ioo 0 π) (Ico π (2 * π)) :=
    disjoint_iff_inf_le.mpr fun x ⟨hx1, hx2⟩ ↦ hx1.2.not_ge hx2.1
  rw [← h1, ← h2, lintegral_union measurableSet_Ico hd1, lintegral_union measurableSet_Ico hd2,
    setLIntegral_congr Ioo_ae_eq_Ico.symm, setLIntegral_congr Ioo_ae_eq_Ico.symm, add_comm]
  congr 1
  have hmp : MeasurePreserving (fun φ : ℝ ↦ φ - 2 * π) volume volume :=
    measurePreserving_sub_right volume (2 * π)
  have hemb : MeasurableEmbedding (fun φ : ℝ ↦ φ - 2 * π) :=
    (Homeomorph.subRight (2 * π)).measurableEmbedding
  have hpre : (fun φ : ℝ ↦ φ - 2 * π) ⁻¹' Ioo (-π) 0 = Ioo π (2 * π) := by
    ext φ; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨ha, hb⟩ <;>
      exact ⟨by linarith, by linarith⟩
  rw [← hmp.setLIntegral_comp_preimage_emb hemb g (Ioo (-π) 0), hpre]
  refine setLIntegral_congr_fun measurableSet_Ioo fun φ _ ↦ ?_
  simpa using (hper (φ - 2 * π)).symm

open PaperLib in
/-- Pushforward of `solidAngleMeasure` to the canonical surface measure `volume.toSphere` on the
unit sphere $\mathbb{S}^2 \subset \mathbb{R}^3$ in colatitude $\theta \in (0, \pi)$ and azimuth
$\phi \in (0, 2\pi)$. -/
theorem map_solidAngleMeasure_eq_toSphere :
    solidAngleMeasure.map
      (fun p : ℝ × ℝ ↦ SphericalHarmonic.sphereParamSphere p.2 (π / 2 - p.1)) =
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  rw [← SphericalHarmonic.map_sphereParamSphere_eq_toSphere]
  let Φ : ℝ × ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun p ↦ SphericalHarmonic.sphereParamSphere p.2 (π / 2 - p.1)
  let Ψ : ℝ × ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun q ↦ SphericalHarmonic.sphereParamSphere q.1 q.2
  have hΦm : Measurable Φ :=
    (SphericalHarmonic.continuous_sphereParamSphere.comp
      (continuous_snd.prodMk (continuous_const.sub continuous_fst))).measurable
  have hΨm : Measurable Ψ := SphericalHarmonic.continuous_sphereParamSphere.measurable
  ext s hs
  rw [Measure.map_apply hΦm hs, Measure.map_apply hΨm hs, solidAngleMeasure_def,
    SphericalHarmonic.sphereParamMeasure_apply (hΨm hs),
    withDensity_apply _ (hΦm hs), ← lintegral_indicator (hΦm hs),
    ← Measure.restrict_restrict (hΨm hs), ← lintegral_indicator (hΨm hs)]
  have hLHS : ∫⁻ p in Ioo 0 π ×ˢ Ioo 0 (2 * π),
      (Φ ⁻¹' s).indicator (fun p ↦ ENNReal.ofReal (Real.sin p.1)) p =
      ∫⁻ θ in Ioo 0 π, ∫⁻ φ in Ioo 0 (2 * π),
        s.indicator (fun _ ↦ ENNReal.ofReal (Real.sin θ))
          (SphericalHarmonic.sphereParamSphere φ (π / 2 - θ)) := by
    have hm1 : Measurable fun p : ℝ × ℝ ↦
        (Φ ⁻¹' s).indicator (fun p ↦ ENNReal.ofReal (Real.sin p.1)) p :=
      Measurable.indicator (by fun_prop) (hΦm hs)
    rw [show volume.restrict (Ioo 0 π ×ˢ Ioo 0 (2 * π)) =
        (volume.restrict (Ioo 0 π)).prod (volume.restrict (Ioo 0 (2 * π))) by
        rw [Measure.volume_eq_prod, Measure.prod_restrict],
      lintegral_prod _ hm1.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    refine setLIntegral_congr_fun measurableSet_Ioo fun φ _ ↦ ?_
    by_cases hmem : SphericalHarmonic.sphereParamSphere φ (π / 2 - θ) ∈ s <;>
      simp [Φ, indicator, hmem]
  have hRHS : ∫⁻ q in Ioo (-π) π ×ˢ Ioo (-π / 2) (π / 2),
      (Ψ ⁻¹' s).indicator (fun q ↦ ENNReal.ofReal (Real.cos q.2)) q =
      ∫⁻ α in Ioo (-π / 2) (π / 2), ∫⁻ φ in Ioo (-π) π,
        s.indicator (fun _ ↦ ENNReal.ofReal (Real.cos α))
          (SphericalHarmonic.sphereParamSphere φ α) := by
    have hm2 : Measurable fun q : ℝ × ℝ ↦
        (Ψ ⁻¹' s).indicator (fun q ↦ ENNReal.ofReal (Real.cos q.2)) q :=
      Measurable.indicator (by fun_prop) (hΨm hs)
    rw [show volume.restrict (Ioo (-π) π ×ˢ Ioo (-π / 2) (π / 2)) =
        (volume.restrict (Ioo (-π) π)).prod (volume.restrict (Ioo (-π / 2) (π / 2))) by
        rw [Measure.volume_eq_prod, Measure.prod_restrict],
      lintegral_prod_symm _ hm2.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun α _ ↦ ?_
    refine setLIntegral_congr_fun measurableSet_Ioo fun φ _ ↦ ?_
    by_cases hmem : SphericalHarmonic.sphereParamSphere φ α ∈ s <;>
      simp [Ψ, indicator, hmem]
  rw [hLHS, hRHS]
  let G : ℝ → ℝ≥0∞ := fun α ↦ ∫⁻ φ in Ioo (-π) π,
    s.indicator (fun _ ↦ ENNReal.ofReal (Real.cos α)) (SphericalHarmonic.sphereParamSphere φ α)
  have hmp : MeasurePreserving (fun θ : ℝ ↦ π / 2 - θ) volume volume := by
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_left volume (π / 2)).comp (Measure.measurePreserving_neg volume)
  have hemb : MeasurableEmbedding (fun θ : ℝ ↦ π / 2 - θ) :=
    (Homeomorph.subLeft (π / 2)).measurableEmbedding
  have hpre : (fun θ : ℝ ↦ π / 2 - θ) ⁻¹' Ioo (-π / 2) (π / 2) = Ioo 0 π := by
    ext θ; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨ha, hb⟩ <;>
      exact ⟨by linarith, by linarith⟩
  rw [← hmp.setLIntegral_comp_preimage_emb hemb G (Ioo (-π / 2) (π / 2)), hpre]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
  dsimp only [G, Function.comp_apply]
  rw [Real.cos_pi_div_two_sub]
  symm
  refine setLIntegral_Ioo_neg_pi_pi_eq_zero_two_pi fun φ ↦ ?_
  have hsp : SphericalHarmonic.sphereParamSphere (φ + 2 * π) (π / 2 - θ) =
      SphericalHarmonic.sphereParamSphere φ (π / 2 - θ) := by
    apply Subtype.ext
    change SphericalHarmonic.sphereParam (φ + 2 * π) (π / 2 - θ) =
      SphericalHarmonic.sphereParam φ (π / 2 - θ)
    rw [SphericalHarmonic.sphereParam_colatitude, SphericalHarmonic.sphereParam_colatitude,
      Real.cos_add_two_pi, Real.sin_add_two_pi]
  rw [hsp]

/-- Orthonormality of the spherical harmonic kets $|l, m\rangle$ in $L^2(\Omega)$ (Equation (8)). -/
theorem inner_sphericalKetLp {l l' : ℕ} {m m' : ℤ}
    (hm : |m| ≤ (l : ℤ)) (hm' : |m'| ≤ (l' : ℤ)) :
    ⟪sphericalKetLp l m, sphericalKetLp l' m'⟫_ℂ =
      if l = l' ∧ m = m' then 1 else 0 := by
  rw [sphericalKetLp_def, sphericalKetLp_def,
    inner_toLp_eq_sphericalInner (memLp_sphericalKetWavefun l m) (memLp_sphericalKetWavefun l' m')
      (continuous_uncurry_sphericalKetWavefun l m)
      (continuous_uncurry_sphericalKetWavefun l' m')]
  simp only [sphericalKetWavefun_def]
  rw [SphericalHarmonic.sphericalInner_sphericalHarmonic hm' hm]
  by_cases h : l = l' ∧ m = m'
  · rcases h with ⟨rfl, rfl⟩; simp
  · have hne : (l', m') ≠ (l, m) :=
      fun heq ↦ h ⟨(Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩
    simp [h, hne]

/-! ## Sector Hilbert Spaces $\mathcal{H}_k$, Infinite-Dimensionality, and Completeness -/

private lemma abs_le_two_mul_add {k : ℕ} (m : {m : ℤ // -(k : ℤ) ≤ m}) :
    |m.1| ≤ ((2 * k + m.1).toNat : ℤ) := by
  have _hm := m.2
  rw [Int.toNat_of_nonneg (by omega), abs_le]
  omega

/-- Orthonormality of the sector basis $\{|2k+m, m\rangle\}_{m \ge -k}$ in `coherentSubspace k`. -/
theorem orthonormal_sectorBasis (k : ℕ) : Orthonormal ℂ (sectorBasis k) := by
  rw [orthonormal_iff_ite]
  intro m₁ m₂
  rw [Submodule.coe_inner, coe_sectorBasis, coe_sectorBasis, sectorBasisLp_def, sectorBasisLp_def,
    inner_sphericalKetLp (abs_le_two_mul_add m₁) (abs_le_two_mul_add m₂)]
  by_cases h : m₁ = m₂
  · subst h; simp
  · have hne : m₁.1 ≠ m₂.1 := fun heq ↦ h (Subtype.ext heq)
    simp [h, hne]

/-- Infinite-dimensionality of every sector Hilbert space $\mathcal{H}_k$. -/
theorem not_finiteDimensional_coherentSubspace (k : ℕ) :
    ¬ FiniteDimensional ℂ (coherentSubspace k) := by
  intro _
  have _ : Infinite {m : ℤ // -(k : ℤ) ≤ m} :=
    Infinite.of_injective (sectorIndexEquiv k) (sectorIndexEquiv k).injective
  have _ : Finite {m : ℤ // -(k : ℤ) ≤ m} :=
    (orthonormal_sectorBasis k).linearIndependent.finite
  exact _root_.not_finite {m : ℤ // -(k : ℤ) ≤ m}

/-- Canonical `HilbertBasis` $\{|2k+m, m\rangle\}_{m \ge -k}$ of the closed sector Hilbert space
`coherentSubspace k`. -/
def sectorHilbertBasis (k : ℕ) : HilbertBasis {m : ℤ // -(k : ℤ) ≤ m} ℂ (coherentSubspace k) :=
  HilbertBasis.mk (orthonormal_sectorBasis k) (by
    intro ψ _
    change ψ ∈ closure (Submodule.span ℂ (range (sectorBasis k)) : Set (coherentSubspace k))
    rw [closure_subtype]
    have himg : Subtype.val ''
        (Submodule.span ℂ (range (sectorBasis k)) : Set (coherentSubspace k)) =
        (Submodule.span ℂ (range (sectorBasisLp k)) : Set (Lp ℂ 2 solidAngleMeasure)) := by
      rw [← Submodule.coe_subtype (coherentSubspace k), ← Submodule.map_coe, Submodule.map_span,
        ← range_comp]
      exact congrArg (fun f ↦ (Submodule.span ℂ (range f) : Set (Lp ℂ 2 solidAngleMeasure)))
        (funext fun m ↦ coe_sectorBasis k m)
    rw [himg]
    let v : Lp ℂ 2 solidAngleMeasure := ψ
    have hv : v ∈ coherentSubspace k := ψ.2
    rw [coherentSubspace_def] at hv
    exact hv)

@[simp, grind =]
theorem sectorHilbertBasis_apply (k : ℕ) (m : {m : ℤ // -(k : ℤ) ≤ m}) :
    sectorHilbertBasis k m = sectorBasis k m := by
  rw [sectorHilbertBasis, HilbertBasis.coe_mk]

/-- Completeness relation $\sum_{m = -k}^\infty |2k+m, m\rangle\langle 2k+m, m| = I_{\mathcal{H}_k}$
on `coherentSubspace k` (Section 3, lines 193–194). -/
theorem hasSum_ketBra_coherentSubspace (k : ℕ) (ψ : coherentSubspace k) :
    HasSum (fun m : {m : ℤ // -(k : ℤ) ≤ m} ↦ ⟪sectorBasis k m, ψ⟫_ℂ • sectorBasis k m) ψ := by
  simpa [sectorHilbertBasis_apply, HilbertBasis.repr_apply_apply] using
    (sectorHilbertBasis k).hasSum_repr ψ

/-- Completeness relation $\sum_{m = 0}^\infty |m, m\rangle\langle m, m| = I_{\mathcal{H}_0}$ on
`coherentSubspace 0` indexed over `m : ℕ` (Section 3, line 231). -/
theorem hasSum_ketBra_coherentSubspace_zero (ψ : coherentSubspace 0) :
    HasSum (fun m : ℕ ↦
      ⟪sectorBasis 0 (sectorIndexEquiv 0 m), ψ⟫_ℂ • sectorBasis 0 (sectorIndexEquiv 0 m)) ψ :=
  (sectorIndexEquiv 0).hasSum_iff.mpr (hasSum_ketBra_coherentSubspace 0 ψ)

/-! ## Equation (9): Generalized Coherent States $|z\rangle_k$ and Compact Differential Form -/

/-- Reindexed expansion coefficient `coherentSeriesCoeff k z (sectorIndexEquiv k n)`. -/
theorem coherentSeriesCoeff_index_eq (k n : ℕ) (z : ℂ) :
    coherentSeriesCoeff k z (sectorIndexEquiv k n) =
      (((k + n).factorial : ℂ) / (n.factorial : ℂ)) *
        (z ^ ((n : ℤ) - k) /
          (Real.sqrt ((2 * (n : ℝ) + 2 * (k : ℝ) + 1) * ((2 * n).factorial : ℝ)) : ℂ)) := by
  rw [coherentSeriesCoeff_def, sectorIndexEquiv_apply_coe]
  have h1 : (2 * (k : ℤ) + ((n : ℤ) - k)).toNat = k + n := by omega
  have h2 : ((k : ℤ) + ((n : ℤ) - k)).toNat = n := by omega
  have h3 : (2 * (k : ℤ) + 2 * ((n : ℤ) - k)).toNat = 2 * n := by omega
  have h4 : 4 * (k : ℝ) + 2 * (((n : ℤ) - k : ℤ) : ℝ) + 1 =
      2 * (n : ℝ) + 2 * (k : ℝ) + 1 := by push_cast; ring
  rw [h1, h2, h3, h4]

private lemma summable_norm_coherentSeriesCoeff_nat (k : ℕ) {z : ℂ} (hz : z ≠ 0 ∨ k = 0) :
    Summable (fun n : ℕ ↦ ‖coherentSeriesCoeff k z (sectorIndexEquiv k n)‖) := by
  have hfac_ratio (n : ℕ) :
      ((k + n).factorial : ℝ) / (n.factorial : ℝ) ≤ (2 ^ k * k.factorial : ℝ) * (2 : ℝ) ^ n := by
    have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k n)
    rw [Nat.add_sub_cancel_left] at hc
    have hle : (k + n).factorial ≤ 2 ^ (k + n) * k.factorial * n.factorial := by
      rw [← hc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow (k + n) k))
    have hcast : ((k + n).factorial : ℝ) ≤ (2 ^ k * k.factorial : ℝ) * (2 : ℝ) ^ n *
        (n.factorial : ℝ) := by
      have hle' : ((k + n).factorial : ℝ) ≤ ((2 ^ (k + n) * k.factorial * n.factorial : ℕ) : ℝ) :=
        Nat.cast_le.mpr hle
      simpa [pow_add, mul_assoc, mul_comm, mul_left_comm] using hle'
    exact (div_le_iff₀ (by positivity)).mpr hcast
  have hdenom (n : ℕ) :
      (n.factorial : ℝ) ≤
        Real.sqrt ((2 * (n : ℝ) + 2 * (k : ℝ) + 1) * ((2 * n).factorial : ℝ)) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hc2 := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
    rw [show 2 * n - n = n by omega] at hc2
    have hpos : 1 ≤ (2 * n).choose n := Nat.choose_pos (by omega)
    have hsq : n.factorial * n.factorial ≤ (2 * n).factorial := by
      calc n.factorial * n.factorial = 1 * n.factorial * n.factorial := by ring
        _ ≤ (2 * n).choose n * n.factorial * n.factorial :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpos)
        _ = (2 * n).factorial := hc2
    have hsq' : (n.factorial : ℝ) ^ 2 ≤ ((2 * n).factorial : ℝ) := by
      simpa [sq] using (Nat.cast_le (α := ℝ)).mpr hsq
    have _h1 : (1 : ℝ) ≤ 2 * (n : ℝ) + 2 * (k : ℝ) + 1 := by
      have : (0 : ℝ) ≤ 2 * (n : ℝ) + 2 * (k : ℝ) := by positivity
      linarith
    nlinarith [show (0 : ℝ) ≤ ((2 * n).factorial : ℝ) by positivity]
  rcases hz with hz | rfl
  · have hnorm_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((Real.summable_pow_div_factorial (2 * ‖z‖)).mul_left
        ((2 ^ k * k.factorial : ℝ) / ‖z‖ ^ k))
    rw [coherentSeriesCoeff_index_eq, norm_mul, norm_div, norm_div, Complex.norm_natCast,
      Complex.norm_natCast, norm_zpow, zpow_sub₀ hnorm_ne, zpow_natCast, zpow_natCast,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h1 := hfac_ratio n
    have h2 := hdenom n
    have _hfn : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    calc (((k + n).factorial : ℝ) / (n.factorial : ℝ)) *
          ((‖z‖ ^ n / ‖z‖ ^ k) /
            Real.sqrt ((2 * (n : ℝ) + 2 * (k : ℝ) + 1) * ((2 * n).factorial : ℝ)))
        ≤ ((2 ^ k * k.factorial : ℝ) * (2 : ℝ) ^ n) *
          ((‖z‖ ^ n / ‖z‖ ^ k) / (n.factorial : ℝ)) := by
          gcongr
      _ = ((2 ^ k * k.factorial : ℝ) / ‖z‖ ^ k) * ((2 * ‖z‖) ^ n / (n.factorial : ℝ)) := by
          rw [mul_pow]; ring
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((Real.summable_pow_div_factorial (2 * ‖z‖)).mul_left 1)
    rw [coherentSeriesCoeff_index_eq, Nat.zero_add, Nat.cast_zero, sub_zero, zpow_natCast,
      norm_mul, norm_div, Complex.norm_natCast, div_self (by positivity), one_mul, norm_div,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h2 := hdenom n
    have _hfn : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    calc ‖z‖ ^ n / Real.sqrt ((2 * (n : ℝ) + 2 * (0 : ℕ) + 1) * ((2 * n).factorial : ℝ))
        ≤ ‖z‖ ^ n / (n.factorial : ℝ) := by gcongr
      _ ≤ 1 * ((2 * ‖z‖) ^ n / (n.factorial : ℝ)) := by
          rw [one_mul, mul_pow]
          gcongr
          exact le_mul_of_one_le_left (pow_nonneg (norm_nonneg z) n) (one_le_pow₀ (by norm_num))

/-- Absolute $\ell^1$ summability of the expansion coefficients `coherentSeriesCoeff k z` for
`z ≠ 0 ∨ k = 0`. -/
theorem summable_norm_coherentSeriesCoeff (k : ℕ) {z : ℂ} (hz : z ≠ 0 ∨ k = 0) :
    Summable (fun m : {m : ℤ // -(k : ℤ) ≤ m} ↦ ‖coherentSeriesCoeff k z m‖) :=
  (sectorIndexEquiv k).summable_iff.mp (summable_norm_coherentSeriesCoeff_nat k hz)

/-- Square-summability ($\ell^2$) of `coherentSeriesCoeff k z` for `z ≠ 0 ∨ k = 0`. -/
theorem summable_norm_sq_coherentSeriesCoeff (k : ℕ) {z : ℂ} (hz : z ≠ 0 ∨ k = 0) :
    Summable (fun m : {m : ℤ // -(k : ℤ) ≤ m} ↦ ‖coherentSeriesCoeff k z m‖ ^ 2) := by
  rw [← (sectorIndexEquiv k).summable_iff]
  have h1 := summable_norm_coherentSeriesCoeff_nat k hz
  refine Summable.of_norm_bounded_eventually_nat h1 ?_
  filter_upwards [h1.tendsto_atTop_zero.eventually (ge_mem_nhds zero_lt_one)] with n hn
  change ‖‖coherentSeriesCoeff k z (sectorIndexEquiv k n)‖ ^ 2‖ ≤
    ‖coherentSeriesCoeff k z (sectorIndexEquiv k n)‖
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_of_le_one_right (norm_nonneg _) hn

/-- Norm-summability in `coherentSubspace k` of the coherent-state series
$\sum_{m = -k}^\infty c_{k,m}(z)\,|2k+m, m\rangle$ for `z ≠ 0 ∨ k = 0` (Equation (9)). -/
theorem summable_coherentSeriesCoeff_smul (k : ℕ) {z : ℂ} (hz : z ≠ 0 ∨ k = 0) :
    Summable (fun m : {m : ℤ // -(k : ℤ) ≤ m} ↦ coherentSeriesCoeff k z m • sectorBasis k m) := by
  refine Summable.of_norm ?_
  have heq : (fun m : {m : ℤ // -(k : ℤ) ≤ m} ↦ ‖coherentSeriesCoeff k z m • sectorBasis k m‖) =
      fun m ↦ ‖coherentSeriesCoeff k z m‖ := by
    ext m
    rw [norm_smul, (orthonormal_sectorBasis k).1 m, mul_one]
  rw [heq]
  exact summable_norm_coherentSeriesCoeff k hz

private lemma iteratedDeriv_poly_eval (p : Polynomial ℝ) (j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun u : ℝ ↦ p.eval u) x = (Polynomial.derivative^[j] p).eval x := by
  induction j generalizing p with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hd : deriv (fun u : ℝ ↦ p.eval u) = fun u : ℝ ↦ (Polynomial.derivative p).eval u :=
      funext fun u ↦ (p.hasDerivAt u).deriv
    rw [hd, ih]

private lemma iteratedDeriv_one_add_pow (l j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun u : ℝ ↦ (1 + u) ^ l) x = (l.descFactorial j : ℝ) * (1 + x) ^ (l - j) := by
  have h := congrFun (iteratedDeriv_comp_const_add j (fun u : ℝ ↦ u ^ l) (1 : ℝ)) x
  rw [iteratedDeriv_pow] at h
  exact h

private lemma iteratedDeriv_one_sub_pow (l i : ℕ) (x : ℝ) :
    iteratedDeriv i (fun u : ℝ ↦ (1 - u) ^ l) x =
      (-1 : ℝ) ^ i * (l.descFactorial i : ℝ) * (1 - x) ^ (l - i) := by
  have h := congrFun (iteratedDeriv_comp_const_sub i (fun u : ℝ ↦ u ^ l) (1 : ℝ)) x
  rw [smul_eq_mul, iteratedDeriv_pow] at h
  rw [h]; ring

private lemma one_sub_sq_pow_mul_iteratedDeriv_add {l r : ℕ} (hr : r ≤ l) (x : ℝ) :
    (1 - x ^ 2) ^ r * iteratedDeriv (l + r) (fun u : ℝ ↦ (1 - u ^ 2) ^ l) x =
      (-1 : ℝ) ^ r * (((l + r).factorial : ℝ) / ((l - r).factorial : ℝ)) *
        iteratedDeriv (l - r) (fun u : ℝ ↦ (1 - u ^ 2) ^ l) x := by
  have hfg : (fun u : ℝ ↦ (1 - u ^ 2) ^ l) =
      (fun u : ℝ ↦ (1 - u) ^ l) * (fun u : ℝ ↦ (1 + u) ^ l) := by
    ext u; simp only [Pi.mul_apply, ← mul_pow]; congr 1; ring
  rw [hfg, iteratedDeriv_mul (by fun_prop) (by fun_prop),
    iteratedDeriv_mul (by fun_prop) (by fun_prop)]
  let S : Finset ℕ := (Finset.range (l - r + 1)).image (fun s ↦ r + s)
  have hsub : S ⊆ Finset.range (l + r + 1) := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨s, hs, rfl⟩
    rw [Finset.mem_range] at hs ⊢
    omega
  have hzero : ∀ i ∈ Finset.range (l + r + 1), i ∉ S →
      ((l + r).choose i : ℝ) * iteratedDeriv i (fun u : ℝ ↦ (1 - u) ^ l) x *
        iteratedDeriv (l + r - i) (fun u : ℝ ↦ (1 + u) ^ l) x = 0 := by
    intro i _ hiS
    rw [iteratedDeriv_one_sub_pow, iteratedDeriv_one_add_pow]
    by_cases hir : i < r
    · have h0 : l.descFactorial (l + r - i) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [h0]
    · have hil : l < i := by
        by_contra hle
        exact hiS (Finset.mem_image.mpr ⟨i - r, Finset.mem_range.mpr (by omega), by omega⟩)
      have h0 : l.descFactorial i = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hil
      simp [h0]
  rw [← Finset.sum_subset hsub hzero,
    Finset.sum_image (fun s₁ _ s₂ _ h ↦ Nat.add_left_cancel h), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_range] at hs
  rw [iteratedDeriv_one_sub_pow, iteratedDeriv_one_add_pow, iteratedDeriv_one_sub_pow,
    iteratedDeriv_one_add_pow]
  have hsub1 : l + r - (r + s) = l - s := by omega
  have hsub2 : l - (l - s) = s := by omega
  have hsub3 : l - (l - r - s) = r + s := by omega
  rw [hsub1, hsub2, hsub3,
    show (1 - x ^ 2) ^ r = (1 - x) ^ r * (1 + x) ^ r by rw [← mul_pow]; congr 1; ring]
  have hp1 : (1 - x) ^ r * (1 - x) ^ (l - (r + s)) = (1 - x) ^ (l - s) := by
    rw [← pow_add]; congr 1; omega
  have hp2 : (1 + x) ^ r * (1 + x) ^ s = (1 + x) ^ (r + s) := (pow_add _ r s).symm
  have hc1 := Nat.choose_mul_factorial_mul_factorial (by omega : r + s ≤ l + r)
  rw [hsub1] at hc1
  have hc2 := Nat.choose_mul_factorial_mul_factorial (by omega : s ≤ l - r)
  have hd1 := Nat.factorial_mul_descFactorial (by omega : r + s ≤ l)
  have hd2 := Nat.factorial_mul_descFactorial (by omega : l - s ≤ l)
  rw [hsub2] at hd2
  have hd3 := Nat.factorial_mul_descFactorial (by omega : s ≤ l)
  have hd4 := Nat.factorial_mul_descFactorial (by omega : l - r - s ≤ l)
  rw [hsub3] at hd4
  have hscalar : (((l + r).choose (r + s) : ℝ) * (l.descFactorial (r + s) : ℝ) *
        (l.descFactorial (l - s) : ℝ)) =
      (((l + r).factorial : ℝ) / ((l - r).factorial : ℝ)) *
        (((l - r).choose s : ℝ) * (l.descFactorial s : ℝ) *
          (l.descFactorial (l - r - s) : ℝ)) := by
    have hne : ((r + s).factorial : ℝ) * ((l - s).factorial : ℝ) *
        ((l - (r + s)).factorial : ℝ) * (s.factorial : ℝ) ≠ 0 := by positivity
    have hflr : ((l - r).factorial : ℝ) ≠ 0 := by positivity
    apply mul_right_cancel₀ hne
    have hL : (((l + r).choose (r + s) : ℝ) * (l.descFactorial (r + s) : ℝ) *
          (l.descFactorial (l - s) : ℝ)) *
          (((r + s).factorial : ℝ) * ((l - s).factorial : ℝ) *
            ((l - (r + s)).factorial : ℝ) * (s.factorial : ℝ)) =
        ((l + r).factorial : ℝ) * (l.factorial : ℝ) * (l.factorial : ℝ) := by
      calc _ = (((l + r).choose (r + s) * (r + s).factorial * (l - s).factorial : ℕ) : ℝ) *
            (((l - (r + s)).factorial * l.descFactorial (r + s) : ℕ) : ℝ) *
            ((s.factorial * l.descFactorial (l - s) : ℕ) : ℝ) := by push_cast; ring
        _ = ((l + r).factorial : ℝ) * (l.factorial : ℝ) * (l.factorial : ℝ) := by
            rw [hc1, hd1, hd2]
    have hR : (((l - r).choose s : ℝ) * (l.descFactorial s : ℝ) *
          (l.descFactorial (l - r - s) : ℝ)) *
          (((r + s).factorial : ℝ) * ((l - s).factorial : ℝ) *
            ((l - (r + s)).factorial : ℝ) * (s.factorial : ℝ)) =
        ((l - r).factorial : ℝ) * (l.factorial : ℝ) * (l.factorial : ℝ) := by
      rw [show l - (r + s) = l - r - s by omega]
      calc _ = (((l - r).choose s * s.factorial * (l - r - s).factorial : ℕ) : ℝ) *
            (((l - s).factorial * l.descFactorial s : ℕ) : ℝ) *
            (((r + s).factorial * l.descFactorial (l - r - s) : ℕ) : ℝ) := by push_cast; ring
        _ = ((l - r).factorial : ℝ) * (l.factorial : ℝ) * (l.factorial : ℝ) := by
            rw [hc2, hd3, hd4]
    calc _ = ((l + r).factorial : ℝ) * (l.factorial : ℝ) * (l.factorial : ℝ) := hL
      _ = (((l + r).factorial : ℝ) / ((l - r).factorial : ℝ)) *
            (((l - r).factorial : ℝ) * (l.factorial : ℝ) * (l.factorial : ℝ)) := by
          field_simp [hflr]
      _ = _ := by rw [← hR]; ring
  calc (1 - x) ^ r * (1 + x) ^ r *
        (((l + r).choose (r + s) : ℝ) *
          ((-1 : ℝ) ^ (r + s) * (l.descFactorial (r + s) : ℝ) * (1 - x) ^ (l - (r + s))) *
          ((l.descFactorial (l - s) : ℝ) * (1 + x) ^ s))
      = ((-1 : ℝ) ^ (r + s) *
          (((l + r).choose (r + s) : ℝ) * (l.descFactorial (r + s) : ℝ) *
            (l.descFactorial (l - s) : ℝ))) *
          (((1 - x) ^ r * (1 - x) ^ (l - (r + s))) * ((1 + x) ^ r * (1 + x) ^ s)) := by ring
    _ = (-1 : ℝ) ^ r * (((l + r).factorial : ℝ) / ((l - r).factorial : ℝ)) *
        (((l - r).choose s : ℝ) * ((-1 : ℝ) ^ s * (l.descFactorial s : ℝ) * (1 - x) ^ (l - s)) *
          ((l.descFactorial (l - r - s) : ℝ) * (1 + x) ^ (r + s))) := by
        rw [hp1, hp2, hscalar, pow_add (-1 : ℝ) r s]; ring

private lemma iterate_derivative_legendre_eval_eq_iteratedDeriv (l r : ℕ) (x : ℝ) :
    (Polynomial.derivative^[r] (Polynomial.legendre l)).eval x =
      (-1 : ℝ) ^ l / ((2 : ℝ) ^ l * (l.factorial : ℝ)) *
        iteratedDeriv (l + r) (fun u : ℝ ↦ (1 - u ^ 2) ^ l) x := by
  have hp_neg : (Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ l =
      Polynomial.C ((-1 : ℝ) ^ l) * (1 - Polynomial.X ^ 2) ^ l := by
    rw [map_pow, ← mul_pow]
    congr 1
    simp [Polynomial.C_neg, Polynomial.C_1]
  have hp : Polynomial.derivative^[r] (Polynomial.legendre l) =
      Polynomial.C ((-1 : ℝ) ^ l / ((2 : ℝ) ^ l * (l.factorial : ℝ))) *
        Polynomial.derivative^[l + r] ((1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ l) := by
    rw [Polynomial.legendre_eq_rodrigues_real l, hp_neg, Polynomial.iterate_derivative_C_mul,
      Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_C_mul, ← mul_assoc,
      ← Polynomial.C_mul, ← Function.iterate_add_apply, add_comm r l, div_eq_mul_inv,
      mul_comm ((-1 : ℝ) ^ l)]
  have hfun : (fun u : ℝ ↦ (1 - u ^ 2) ^ l) =
      fun u : ℝ ↦ ((1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ l).eval u := by ext u; simp
  rw [hp, Polynomial.eval_mul, Polynomial.eval_C, hfun, iteratedDeriv_poly_eval]

private lemma assocLegendre_cos_eq_rodrigues {l : ℕ} {m : ℤ} (hm : |m| ≤ (l : ℤ))
    {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    Real.assocLegendre l m (Real.cos θ) =
      rodriguesNormCoeff l m * Real.sin θ ^ (-m) *
        iteratedDeriv (l - m).toNat (fun u : ℝ ↦ (1 - u ^ 2) ^ l) (Real.cos θ) := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  rw [Real.assocLegendre_cos l m ⟨hθ.1.le, hθ.2.le⟩, rodriguesNormCoeff_of_abs_le hm]
  rcases le_or_gt 0 m with hm0 | hm0
  · obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
    have hrl : r ≤ l := by rw [abs_of_nonneg hm0] at hm; exact_mod_cast hm
    simp only [hm0, ↓reduceIte, Int.natAbs_natCast]
    have hsin_split : Real.sin θ ^ r =
        Real.sin θ ^ (-(r : ℤ)) * (1 - Real.cos θ ^ 2) ^ r := by
      rw [← Real.sin_sq θ, ← pow_mul, zpow_neg, zpow_natCast,
        inv_mul_eq_div, eq_div_iff (pow_ne_zero r hsin_pos.ne')]
      ring
    rw [iterate_derivative_legendre_eval_eq_iteratedDeriv, hsin_split]
    have hleib := one_sub_sq_pow_mul_iteratedDeriv_add hrl (Real.cos θ)
    have h1 : ((l : ℤ) + (r : ℤ)).toNat = l + r := by omega
    have h2 : ((l : ℤ) - (r : ℤ)).toNat = l - r := by omega
    rw [h1, h2]
    have hsign : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-1 : ℝ) ^ r * ((-1 : ℝ) ^ l / ((2 : ℝ) ^ l * (l.factorial : ℝ))) *
      Real.sin θ ^ (-(r : ℤ)) * hleib +
      ((-1 : ℝ) ^ l / ((2 : ℝ) ^ l * (l.factorial : ℝ))) *
        (((l + r).factorial : ℝ) / ((l - r).factorial : ℝ)) * Real.sin θ ^ (-(r : ℤ)) *
        iteratedDeriv (l - r) (fun u : ℝ ↦ (1 - u ^ 2) ^ l) (Real.cos θ) * hsign
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = -(r : ℤ) := ⟨(-m).toNat, by omega⟩
    have hrl : r ≤ l := by rw [abs_le] at hm; omega
    simp only [not_le_of_gt hm0, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast, neg_neg,
      zpow_natCast]
    rw [iterate_derivative_legendre_eval_eq_iteratedDeriv]
    have h1 : ((l : ℤ) + -(r : ℤ)).toNat = l - r := by omega
    have h2 : ((l : ℤ) - -(r : ℤ)).toNat = l + r := by omega
    rw [h1, h2]; ring

private lemma iteratedDeriv_comp_ofReal {F : ℂ → ℂ} (hF : Differentiable ℂ F) (M : ℕ) (x : ℝ) :
    iteratedDeriv M (fun u : ℝ ↦ F (u : ℂ)) x = iteratedDeriv M F (x : ℂ) := by
  induction M generalizing F with
  | zero => simp
  | succ M ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hderiv : deriv (fun u : ℝ ↦ F (u : ℂ)) = fun u : ℝ ↦ deriv F (u : ℂ) := by
      ext u
      exact (((hF (u : ℂ)).hasDerivAt.comp u Complex.ofRealCLM.hasDerivAt).congr_deriv
        (by simp)).deriv
    rw [hderiv, ih (ContDiff.differentiable_deriv_two (hF.contDiff (n := 2)))]

private lemma ofReal_iteratedDeriv_real {f : ℝ → ℝ} (M : ℕ) (hf : ContDiff ℝ M f) (x : ℝ) :
    ((iteratedDeriv M f x : ℝ) : ℂ) = iteratedDeriv M (fun u : ℝ ↦ (f u : ℂ)) x := by
  induction M generalizing f with
  | zero => simp
  | succ M ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hderiv : deriv (fun u : ℝ ↦ (f u : ℂ)) = fun u : ℝ ↦ ((deriv f u : ℝ) : ℂ) := by
      ext u
      have hf1 : DifferentiableAt ℝ f u := hf.differentiable (by norm_cast) u
      exact hf1.hasDerivAt.ofReal_comp.deriv
    rw [hderiv]
    exact ih ((hf.of_le (by norm_cast)).deriv' (n := M))

/-- Term-by-term integration of a uniformly dominated series on a finite-measure real set. -/
theorem setIntegral_tsum_of_norm_le {s : Set ℝ} (hs : MeasurableSet s) (hfin : volume s ≠ ⊤)
    {g : ℕ → ℝ → ℂ} {B : ℕ → ℝ} (hcont : ∀ n, Continuous (g n)) (hB : Summable B)
    (hle : ∀ n, ∀ t ∈ s, ‖g n t‖ ≤ B n) :
    ∫ t in s, (∑' n : ℕ, g n t) = ∑' n : ℕ, ∫ t in s, g n t := by
  refine MeasureTheory.integral_tsum (fun n ↦ (hcont n).aestronglyMeasurable) ?_
  have hB_nn (n : ℕ) : ∫⁻ t in s, ‖g n t‖ₑ ≤ ENNReal.ofReal (B n) * volume s := by
    calc ∫⁻ t in s, ‖g n t‖ₑ ≤ ∫⁻ _ in s, ENNReal.ofReal (B n) := by
          refine setLIntegral_mono' hs fun t hts ↦ ?_
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hle n t hts)
      _ = ENNReal.ofReal (B n) * volume s := by
          rw [lintegral_const, Measure.restrict_apply_univ]
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hnn (n : ℕ) : 0 ≤ B n := by
      obtain ⟨t₀, ht₀⟩ := hne
      exact (norm_nonneg _).trans (hle n t₀ ht₀)
    have hle_sum : (∑' n : ℕ, ∫⁻ t in s, ‖g n t‖ₑ) ≤
        (∑' n : ℕ, ENNReal.ofReal (B n)) * volume s := by
      rw [← ENNReal.tsum_mul_right]
      exact tsum_le_tsum hB_nn
    refine ne_top_of_le_ne_top ?_ hle_sum
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hB]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin

private lemma hasSum_iteratedDeriv_one_sub_sq_pow (k : ℕ) (w : ℂ) (x : ℝ) :
    HasSum (fun n : ℕ ↦ w ^ n / (n.factorial : ℂ) *
      ((iteratedDeriv (2 * k) (fun u : ℝ ↦ (1 - u ^ 2) ^ (k + n)) x : ℝ) : ℂ))
      (iteratedDeriv (2 * k)
        (fun u : ℝ ↦ ((1 - u ^ 2 : ℝ) : ℂ) ^ k *
          Complex.exp (w * ((1 - u ^ 2 : ℝ) : ℂ))) x) := by
  let G : ℕ → ℂ → ℂ := fun n ζ ↦ w ^ n / (n.factorial : ℂ) * (1 - ζ ^ 2) ^ (k + n)
  let F : ℂ → ℂ := fun ζ ↦ (1 - ζ ^ 2) ^ k * Complex.exp (w * (1 - ζ ^ 2))
  have hGd (n : ℕ) : Differentiable ℂ (G n) := by fun_prop
  have hFd : Differentiable ℂ F := by fun_prop
  have hterm (n : ℕ) : w ^ n / (n.factorial : ℂ) *
      ((iteratedDeriv (2 * k) (fun u : ℝ ↦ (1 - u ^ 2) ^ (k + n)) x : ℝ) : ℂ) =
      iteratedDeriv (2 * k) (G n) (x : ℂ) := by
    let P : ℂ → ℂ := fun ζ ↦ (1 - ζ ^ 2) ^ (k + n)
    have hPd : Differentiable ℂ P := by fun_prop
    have hreal : ((iteratedDeriv (2 * k) (fun u : ℝ ↦ (1 - u ^ 2) ^ (k + n)) x : ℝ) : ℂ) =
        iteratedDeriv (2 * k) (fun u : ℝ ↦ P (u : ℂ)) x := by
      rw [ofReal_iteratedDeriv_real (2 * k) (by fun_prop)]
      have heq : (fun u : ℝ ↦ (((1 - u ^ 2) ^ (k + n) : ℝ) : ℂ)) =
          fun u : ℝ ↦ P (u : ℂ) := by ext u; simp [P]
      rw [heq]
    rw [hreal, iteratedDeriv_comp_ofReal hPd]
    have hcm := iteratedDeriv_const_mul (n := 2 * k) (x := (x : ℂ)) (w ^ n / (n.factorial : ℂ))
      ((hPd.contDiff (n := (2 * k : ℕ))).contDiffAt)
    exact hcm.symm
  have hRHS : iteratedDeriv (2 * k)
      (fun u : ℝ ↦ ((1 - u ^ 2 : ℝ) : ℂ) ^ k *
        Complex.exp (w * ((1 - u ^ 2 : ℝ) : ℂ))) x = iteratedDeriv (2 * k) F (x : ℂ) := by
    have heq : (fun u : ℝ ↦ ((1 - u ^ 2 : ℝ) : ℂ) ^ k *
        Complex.exp (w * ((1 - u ^ 2 : ℝ) : ℂ))) = fun u : ℝ ↦ F (u : ℂ) := by
      ext u; simp [F]
    rw [heq, iteratedDeriv_comp_ofReal hFd]
  simp_rw [hterm, hRHS]
  let c : ℂ := (2 * (π : ℂ) * Complex.I) / ((2 * k).factorial : ℂ)
  have hc_ne : c ≠ 0 := div_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero)
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hcauchy_G (n : ℕ) : c * iteratedDeriv (2 * k) (G n) (x : ℂ) =
      ∮ ζ in C((x : ℂ), 1), (1 / (ζ - (x : ℂ)) ^ (2 * k + 1)) • G n ζ := by
    simpa [c, smul_eq_mul] using
      ((hGd n).differentiableOn.circleIntegral_one_div_sub_pow_smul (2 * k)
        (Metric.mem_ball_self zero_lt_one)).symm
  have hcauchy_F : c * iteratedDeriv (2 * k) F (x : ℂ) =
      ∮ ζ in C((x : ℂ), 1), (1 / (ζ - (x : ℂ)) ^ (2 * k + 1)) • F ζ := by
    simpa [c, smul_eq_mul] using
      (hFd.differentiableOn.circleIntegral_one_div_sub_pow_smul (2 * k)
        (Metric.mem_ball_self zero_lt_one)).symm
  let K : ℝ := 1 + (|x| + 1) ^ 2
  let g : ℕ → ℝ → ℂ := fun n t ↦ deriv (circleMap (x : ℂ) 1) t •
    ((1 / (circleMap (x : ℂ) 1 t - (x : ℂ)) ^ (2 * k + 1)) • G n (circleMap (x : ℂ) 1 t))
  let B : ℕ → ℝ := fun n ↦ K ^ k * ((‖w‖ * K) ^ n / (n.factorial : ℝ))
  have hB : Summable B := (Real.summable_pow_div_factorial (‖w‖ * K)).mul_left (K ^ k)
  have hcont (n : ℕ) : Continuous (g n) := by
    have hcm : Continuous (circleMap (x : ℂ) 1) := continuous_circleMap (x : ℂ) 1
    have hd : Continuous (deriv (circleMap (x : ℂ) 1)) := by
      have hdeq : deriv (circleMap (x : ℂ) 1) = fun t ↦ circleMap 0 1 t * Complex.I :=
        funext fun t ↦ deriv_circleMap (x : ℂ) 1 t
      rw [hdeq]; exact (continuous_circleMap 0 1).mul continuous_const
    have hsub : Continuous fun t : ℝ ↦ (1 / (circleMap (x : ℂ) 1 t - (x : ℂ)) ^ (2 * k + 1)) := by
      simp_rw [circleMap_sub_center]
      refine continuous_const.div ((continuous_circleMap 0 1).pow _) fun t ↦ pow_ne_zero _ ?_
      exact circleMap_ne_center zero_lt_one.ne'
    exact hd.smul (hsub.smul ((hGd n).continuous.comp hcm))
  have hbound (n : ℕ) (t : ℝ) : ‖g n t‖ ≤ B n := by
    have h1 : ‖deriv (circleMap (x : ℂ) 1) t‖ = 1 := by
      rw [deriv_circleMap, norm_mul, norm_circleMap_zero, Complex.norm_I, abs_one, mul_one]
    have h2 : ‖circleMap (x : ℂ) 1 t - (x : ℂ)‖ = 1 := by
      rw [circleMap_sub_center, norm_circleMap_zero, abs_one]
    have h3 : ‖1 - (circleMap (x : ℂ) 1 t) ^ 2‖ ≤ K := by
      have hcm : ‖circleMap (x : ℂ) 1 t‖ ≤ |x| + 1 := by
        calc ‖circleMap (x : ℂ) 1 t‖ = ‖(x : ℂ) + (circleMap (x : ℂ) 1 t - (x : ℂ))‖ := by
              ring_nf
          _ ≤ ‖(x : ℂ)‖ + ‖circleMap (x : ℂ) 1 t - (x : ℂ)‖ := norm_add_le _ _
          _ = |x| + 1 := by rw [Complex.norm_real, Real.norm_eq_abs, h2]
      calc ‖1 - (circleMap (x : ℂ) 1 t) ^ 2‖
          ≤ ‖(1 : ℂ)‖ + ‖(circleMap (x : ℂ) 1 t) ^ 2‖ := norm_sub_le _ _
        _ = 1 + ‖circleMap (x : ℂ) 1 t‖ ^ 2 := by rw [norm_one, norm_pow]
        _ ≤ 1 + (|x| + 1) ^ 2 := by gcongr
    simp only [g, G, B, smul_eq_mul, norm_mul, norm_div, norm_one, norm_pow, h1, h2, one_pow,
      div_one, one_mul, Complex.norm_natCast, pow_add]
    calc ‖w‖ ^ n / (n.factorial : ℝ) *
          (‖1 - circleMap (x : ℂ) 1 t ^ 2‖ ^ k * ‖1 - circleMap (x : ℂ) 1 t ^ 2‖ ^ n)
        ≤ ‖w‖ ^ n / (n.factorial : ℝ) * (K ^ k * K ^ n) := by gcongr
      _ = K ^ k * ((‖w‖ * K) ^ n / (n.factorial : ℝ)) := by rw [mul_pow]; ring
  have hsum_G (ζ : ℂ) : HasSum (fun n : ℕ ↦ G n ζ) (F ζ) := by
    have hs_norm : Summable fun n : ℕ ↦ ‖(w * (1 - ζ ^ 2)) ^ n / (n.factorial : ℂ)‖ := by
      have heq : (fun n : ℕ ↦ ‖(w * (1 - ζ ^ 2)) ^ n / (n.factorial : ℂ)‖) =
          fun n : ℕ ↦ ‖w * (1 - ζ ^ 2)‖ ^ n / (n.factorial : ℝ) := by
        ext n; rw [norm_div, norm_pow, Complex.norm_natCast]
      rw [heq]
      exact Real.summable_pow_div_factorial _
    have hexp : HasSum (fun n : ℕ ↦ (w * (1 - ζ ^ 2)) ^ n / (n.factorial : ℂ))
        (Complex.exp (w * (1 - ζ ^ 2))) := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
      exact (Summable.of_norm hs_norm).hasSum
    have hmul := hexp.mul_left ((1 - ζ ^ 2) ^ k)
    have hfun : (fun n : ℕ ↦ (1 - ζ ^ 2) ^ k * ((w * (1 - ζ ^ 2)) ^ n / (n.factorial : ℂ))) =
        fun n : ℕ ↦ G n ζ := by
      ext n; simp only [G, mul_pow, pow_add]; ring
    rwa [hfun] at hmul
  have hsum_int : HasSum (fun n : ℕ ↦ ∫ t in Icc 0 (2 * π), g n t)
      (∫ t in Icc 0 (2 * π), deriv (circleMap (x : ℂ) 1) t •
        ((1 / (circleMap (x : ℂ) 1 t - (x : ℂ)) ^ (2 * k + 1)) • F (circleMap (x : ℂ) 1 t))) := by
    have htsum_eq := setIntegral_tsum_of_norm_le (s := Icc (0 : ℝ) (2 * π)) measurableSet_Icc
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) hcont hB (fun n t _ ↦ hbound n t)
    have hpt (t : ℝ) : (∑' n : ℕ, g n t) =
        deriv (circleMap (x : ℂ) 1) t •
          ((1 / (circleMap (x : ℂ) 1 t - (x : ℂ)) ^ (2 * k + 1)) •
            F (circleMap (x : ℂ) 1 t)) :=
      (((hsum_G (circleMap (x : ℂ) 1 t)).const_smul _).const_smul _).tsum_eq
    simp_rw [hpt] at htsum_eq
    have hsumm : Summable fun n : ℕ ↦ ∫ t in Icc 0 (2 * π), g n t := by
      refine Summable.of_norm_bounded (hB.mul_right (2 * π)) fun n ↦ ?_
      calc ‖∫ t in Icc 0 (2 * π), g n t‖
          ≤ B n * volume.real (Icc (0 : ℝ) (2 * π)) :=
            norm_setIntegral_le_of_norm_le_const
              (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
              fun t _ ↦ hbound n t
        _ = B n * (2 * π) := by
            rw [Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (by positivity)]
    exact htsum_eq ▸ hsumm.hasSum
  have hsum_c : HasSum (fun n : ℕ ↦ c * iteratedDeriv (2 * k) (G n) (x : ℂ))
      (c * iteratedDeriv (2 * k) F (x : ℂ)) := by
    simpa [hcauchy_G, hcauchy_F, circleIntegral_def_Icc, g] using hsum_int
  simpa [inv_mul_cancel_left₀ hc_ne] using hsum_c.mul_left c⁻¹

private lemma coherentStateWavefun_term_eq (k n : ℕ) {z : ℂ} (hz : z ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (φ : ℝ) :
    coherentSeriesCoeff k z (sectorIndexEquiv k n) *
        sphericalKetWavefun (2 * k + (sectorIndexEquiv k n).1).toNat
          (sectorIndexEquiv k n).1 θ φ =
      (((-(Real.sin θ : ℂ)) / (2 * Complex.exp (Complex.I * (φ : ℂ)) * z)) ^ k /
        (Real.sqrt (4 * π * ((2 * k).factorial : ℝ)) : ℂ)) *
        ((-(z * Complex.exp (Complex.I * (φ : ℂ)) / (2 * (Real.sin θ : ℂ)))) ^ n /
          (n.factorial : ℂ) *
          ((iteratedDeriv (2 * k) (fun u : ℝ ↦ (1 - u ^ 2) ^ (k + n)) (Real.cos θ) : ℝ) : ℂ)) := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hsin_ne : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_pos.ne'
  have hexp_ne : Complex.exp (Complex.I * (φ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hm := abs_le_two_mul_add (sectorIndexEquiv k n)
  rw [coherentSeriesCoeff_index_eq, sphericalKetWavefun_of_abs_le hm,
    assocLegendre_cos_eq_rodrigues hm hθ, rodriguesNormCoeff_of_abs_le hm]
  simp only [sectorIndexEquiv_apply_coe]
  have h1 : (2 * (k : ℤ) + ((n : ℤ) - k)).toNat = k + n := by omega
  have h2 : (((k + n : ℕ) : ℤ) - ((n : ℤ) - k)).toNat = 2 * k := by omega
  have h3 : (((k + n : ℕ) : ℤ) + ((n : ℤ) - k)).toNat = 2 * n := by omega
  rw [h1, h2, h3]
  have hsqrt : Real.sqrt (((2 * ((k + n : ℕ) : ℝ) + 1) / (4 * π)) *
        (((2 * k).factorial : ℝ) / ((2 * n).factorial : ℝ))) /
      Real.sqrt ((2 * (n : ℝ) + 2 * (k : ℝ) + 1) * ((2 * n).factorial : ℝ)) *
      (((2 * n).factorial : ℝ) / ((2 * k).factorial : ℝ)) =
      1 / Real.sqrt (4 * π * ((2 * k).factorial : ℝ)) := by
    set A : ℝ := 2 * (n : ℝ) + 2 * (k : ℝ) + 1
    set B : ℝ := ((2 * n).factorial : ℝ)
    set C : ℝ := ((2 * k).factorial : ℝ)
    have hA : 0 < A := by positivity
    have hB : 0 < B := by positivity
    have hC : 0 < C := by positivity
    have h4pi : 0 < 4 * π := by positivity
    have hAeq : 2 * ((k + n : ℕ) : ℝ) + 1 = A := by simp [A]; ring
    rw [hAeq, Real.sqrt_mul (by positivity), Real.sqrt_div hA.le, Real.sqrt_div hC.le,
      Real.sqrt_mul hA.le, Real.sqrt_mul h4pi.le]
    have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
    have hsB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB).ne'
    have hsC : Real.sqrt C ≠ 0 := (Real.sqrt_pos.mpr hC).ne'
    have hsP : Real.sqrt (4 * π) ≠ 0 := (Real.sqrt_pos.mpr h4pi).ne'
    field_simp [hsA, hsB, hsC, hsP, hB.ne', hC.ne']
    rw [Real.sq_sqrt hC.le, Real.sq_sqrt hB.le]; ring
  have hexp_sub : Complex.exp (Complex.I * (((n : ℤ) - k : ℤ) : ℂ) * (φ : ℂ)) =
      Complex.exp (Complex.I * (φ : ℂ)) ^ n / Complex.exp (Complex.I * (φ : ℂ)) ^ k := by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
      show Complex.I * ((n : ℂ) - (k : ℂ)) * (φ : ℂ) =
        (n : ℂ) * (Complex.I * (φ : ℂ)) - (k : ℂ) * (Complex.I * (φ : ℂ)) by ring,
      Complex.exp_sub, Complex.exp_nat_mul, Complex.exp_nat_mul]
  have hz_sub : z ^ ((n : ℤ) - k) = z ^ n / z ^ k := by
    rw [zpow_sub₀ hz, zpow_natCast, zpow_natCast]
  have hsin_sub : Real.sin θ ^ (-((n : ℤ) - k)) = Real.sin θ ^ k / Real.sin θ ^ n := by
    rw [show -((n : ℤ) - k) = (k : ℤ) - (n : ℤ) by omega,
      zpow_sub₀ hsin_pos.ne', zpow_natCast, zpow_natCast]
  rw [hexp_sub, hz_sub, hsin_sub]
  have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
  have hsqrt_c := congrArg (Complex.ofReal : ℝ → ℂ) hsqrt
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_natCast] at hsqrt_c ⊢
  have hrad_ne : (Real.sqrt ((2 * (n : ℝ) + 2 * (k : ℝ) + 1) * ((2 * n).factorial : ℝ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have h2k_ne : (((2 * k).factorial : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hkn_ne' : (((k + n).factorial : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn_ne' : ((n.factorial : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [pow_add (-1 : ℂ) k n, pow_add (2 : ℂ) k n]
  calc (((k + n).factorial : ℂ) / (n.factorial : ℂ)) *
        ((z ^ n / z ^ k) /
          (Real.sqrt ((2 * (n : ℝ) + 2 * (k : ℝ) + 1) * ((2 * n).factorial : ℝ)) : ℂ)) *
        ((Real.sqrt ((2 * ((k + n : ℕ) : ℝ) + 1) / (4 * π) *
            (((2 * k).factorial : ℝ) / ((2 * n).factorial : ℝ))) : ℂ) *
          (Complex.exp (Complex.I * (φ : ℂ)) ^ n / Complex.exp (Complex.I * (φ : ℂ)) ^ k) *
          (((-1 : ℂ) ^ k * (-1 : ℂ) ^ n) /
            (((2 : ℂ) ^ k * (2 : ℂ) ^ n) * ((k + n).factorial : ℂ)) *
            (((2 * n).factorial : ℂ) / ((2 * k).factorial : ℂ)) *
            ((Real.sin θ : ℂ) ^ k / (Real.sin θ : ℂ) ^ n) *
            ((iteratedDeriv (2 * k) (fun u : ℝ ↦ (1 - u ^ 2) ^ (k + n)) (Real.cos θ) : ℝ) : ℂ)))
      = ((Real.sqrt ((2 * ((k + n : ℕ) : ℝ) + 1) / (4 * π) *
            (((2 * k).factorial : ℝ) / ((2 * n).factorial : ℝ))) : ℂ) /
          (Real.sqrt ((2 * (n : ℝ) + 2 * (k : ℝ) + 1) * ((2 * n).factorial : ℝ)) : ℂ) *
          (((2 * n).factorial : ℂ) / ((2 * k).factorial : ℂ))) *
        ((((k + n).factorial : ℂ) / ((k + n).factorial : ℂ)) *
          ((-(Real.sin θ : ℂ)) / (2 * Complex.exp (Complex.I * (φ : ℂ)) * z)) ^ k *
          ((-(z * Complex.exp (Complex.I * (φ : ℂ)) / (2 * (Real.sin θ : ℂ)))) ^ n /
            (n.factorial : ℂ)) *
          ((iteratedDeriv (2 * k) (fun u : ℝ ↦ (1 - u ^ 2) ^ (k + n)) (Real.cos θ) : ℝ) : ℂ)) := by
        rw [div_pow, mul_pow, mul_pow, neg_pow (Real.sin θ : ℂ) k,
          neg_pow (z * Complex.exp (Complex.I * (φ : ℂ)) / (2 * (Real.sin θ : ℂ))) n,
          div_pow, mul_pow, mul_pow]
        field_simp [hz, hsin_ne, hexp_ne, hn_ne', hrad_ne, h2k_ne, hkn_ne', h2_ne]
    _ = (((-(Real.sin θ : ℂ)) / (2 * Complex.exp (Complex.I * (φ : ℂ)) * z)) ^ k /
          (Real.sqrt (4 * π * ((2 * k).factorial : ℝ)) : ℂ)) *
        ((-(z * Complex.exp (Complex.I * (φ : ℂ)) / (2 * (Real.sin θ : ℂ)))) ^ n /
          (n.factorial : ℂ) *
          ((iteratedDeriv (2 * k) (fun u : ℝ ↦ (1 - u ^ 2) ^ (k + n)) (Real.cos θ) : ℝ) : ℂ)) := by
        rw [hsqrt_c, div_self hkn_ne']; ring

private lemma hasSum_coherentStateWavefun_nat (k : ℕ) (N : ℝ) {z : ℂ} (hz : z ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (φ : ℝ) :
    HasSum (fun n : ℕ ↦ (N : ℂ) *
      (coherentSeriesCoeff k z (sectorIndexEquiv k n) *
        sphericalKetWavefun (2 * k + (sectorIndexEquiv k n).1).toNat
          (sectorIndexEquiv k n).1 θ φ))
      (coherentStateCompactWavefun k N z θ φ) := by
  simp_rw [coherentStateWavefun_term_eq k _ hz hθ φ]
  let w : ℂ := -(z * Complex.exp (Complex.I * (φ : ℂ)) / (2 * (Real.sin θ : ℂ)))
  have hexp_eq : (fun u : ℝ ↦ ((1 - u ^ 2 : ℝ) : ℂ) ^ k *
      Complex.exp (w * ((1 - u ^ 2 : ℝ) : ℂ))) =
      (fun u : ℝ ↦ ((1 - u ^ 2 : ℝ) : ℂ) ^ k *
        Complex.exp (-(z * ((1 - u ^ 2 : ℝ) : ℂ) / (2 * (Real.sin θ : ℂ))) *
          Complex.exp (Complex.I * (φ : ℂ)))) := by
    ext u; congr 2; simp only [w]; ring
  have hmain := (hasSum_iteratedDeriv_one_sub_sq_pow k w (Real.cos θ)).mul_left
    ((N : ℂ) * (((-(Real.sin θ : ℂ)) / (2 * Complex.exp (Complex.I * (φ : ℂ)) * z)) ^ k /
      (Real.sqrt (4 * π * ((2 * k).factorial : ℝ)) : ℂ)))
  rw [hexp_eq, ← coherentStateCompactWavefun_def] at hmain
  simpa [w, mul_assoc] using hmain

/-- Pointwise summability of the angular series for `coherentStateWavefun k N z θ φ` on
`θ ∈ Set.Ioo 0 π` and `z ≠ 0` (Equation (9)). -/
theorem summable_coherentStateWavefun_term (k : ℕ) {z : ℂ} (hz : z ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (φ : ℝ) :
    Summable (fun m : {m : ℤ // -(k : ℤ) ≤ m} ↦
      coherentSeriesCoeff k z m * sphericalKetWavefun (2 * k + m.1).toNat m.1 θ φ) := by
  rw [← (sectorIndexEquiv k).summable_iff]
  have hs := (hasSum_coherentStateWavefun_nat k 1 hz hθ φ).summable
  have hfun : (fun n : ℕ ↦ ((1 : ℝ) : ℂ) *
      (coherentSeriesCoeff k z (sectorIndexEquiv k n) *
        sphericalKetWavefun (2 * k + (sectorIndexEquiv k n).1).toNat
          (sectorIndexEquiv k n).1 θ φ)) =
      (fun m : {m : ℤ // -(k : ℤ) ≤ m} ↦
        coherentSeriesCoeff k z m * sphericalKetWavefun (2 * k + m.1).toNat m.1 θ φ) ∘
        sectorIndexEquiv k := by
    ext n; simp
  rwa [hfun] at hs

/-- Pointwise convergence of the coherent-state angular expansion `coherentStateWavefun` to the
explicit compact differential form `coherentStateCompactWavefun` (Equation (9)). -/
theorem coherentStateWavefun_eq_compact (k : ℕ) (N : ℝ) {z : ℂ} (hz : z ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (φ : ℝ) :
    coherentStateWavefun k N z θ φ = coherentStateCompactWavefun k N z θ φ := by
  rw [coherentStateWavefun_def, ← (sectorIndexEquiv k).tsum_eq, ← tsum_mul_left]
  exact (hasSum_coherentStateWavefun_nat k N hz hθ φ).tsum_eq

/-- Reduction of the generalized coherent-state angular wavefunction `coherentStateWavefun` to
the even-parity associated Legendre generating function `evenGenFun` from Equation (4)
(`arXiv:1404.5110v1`, Section 3, lines 187–204). -/
theorem coherentStateWavefun_eq_mul_evenGenFun (k : ℕ) (N : ℝ) {z : ℂ} (hz : z ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (φ : ℝ) :
    coherentStateWavefun k N z θ φ =
      (N : ℂ) *
        (((-1 : ℂ) / (2 * Complex.exp (Complex.I * (φ : ℂ)) * z)) ^ k /
          (Real.sqrt (4 * π * ((2 * k).factorial : ℝ)) : ℂ)) *
        evenGenFun k (Real.cos θ) (-(z * Complex.exp (Complex.I * (φ : ℂ)) / 2)) := by
  have hcos_lt : Real.cos θ < 1 := by
    simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hθ.1.le, hθ.2.le⟩ hθ.1
  have hcos_gt : -1 < Real.cos θ := by
    simpa [Real.cos_pi] using Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩
      ⟨Real.pi_pos.le, le_rfl⟩ hθ.2
  have hcos : Real.cos θ ∈ Ioo (-1 : ℝ) 1 := ⟨hcos_gt, hcos_lt⟩
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have h1c : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hsqrt : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
    rw [h1c, Real.sqrt_sq hsin_pos.le]
  have hrpow : (1 - Real.cos θ ^ 2) ^ ((k : ℝ) / 2) = Real.sin θ ^ k := by
    rw [h1c, ← Real.rpow_natCast (Real.sin θ) 2, ← Real.rpow_mul hsin_pos.le,
      show ((2 : ℕ) : ℝ) * ((k : ℝ) / 2) = (k : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hgen := evenGenFun_eq_iteratedDeriv_real k hcos
    (-(z * Complex.exp (Complex.I * (φ : ℂ)) / 2))
  rw [hgen, hsqrt, hrpow, coherentStateWavefun_eq_compact k N hz hθ φ,
    coherentStateCompactWavefun_def]
  have hexp_fun :
      (fun u : ℝ ↦ ((1 - u ^ 2 : ℝ) : ℂ) ^ k *
        Complex.exp (-(z * Complex.exp (Complex.I * (φ : ℂ)) / 2) *
          ((1 - u ^ 2 : ℝ) : ℂ) / (Real.sin θ : ℂ))) =
      fun u : ℝ ↦ ((1 - u ^ 2 : ℝ) : ℂ) ^ k *
        Complex.exp (-(z * ((1 - u ^ 2 : ℝ) : ℂ) / (2 * (Real.sin θ : ℂ))) *
          Complex.exp (Complex.I * (φ : ℂ))) := by
    ext u
    congr 2
    ring
  rw [hexp_fun]
  have hpow : ((-(Real.sin θ : ℂ)) / (2 * Complex.exp (Complex.I * (φ : ℂ)) * z)) ^ k =
      ((-1 : ℂ) / (2 * Complex.exp (Complex.I * (φ : ℂ)) * z)) ^ k * (Real.sin θ : ℂ) ^ k := by
    rw [← mul_pow]
    congr 1
    ring
  rw [hpow, Complex.ofReal_pow]
  ring

/-- Almost-everywhere equality between the Hilbert-space ket `coherentStateKet k N z` in
$L^2(\Omega)$ and the explicit compact wavefunction `coherentStateCompactWavefun k N z`
(Equation (9)). -/
theorem coherentStateKet_ae_eq_compact (k : ℕ) (N : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ((coherentStateKet k N z : coherentSubspace k) : ℝ × ℝ → ℂ) =ᵐ[solidAngleMeasure]
      fun p : ℝ × ℝ ↦ coherentStateCompactWavefun k N z p.1 p.2 := by
  have hsum : HasSum (fun n : ℕ ↦ (N : ℂ) •
      (coherentSeriesCoeff k z (sectorIndexEquiv k n) •
        sectorBasis k (sectorIndexEquiv k n))) (coherentStateKet k N z) := by
    rw [coherentStateKet_def]
    exact ((sectorIndexEquiv k).hasSum_iff.mpr
      (summable_coherentSeriesCoeff_smul k (Or.inl hz)).hasSum).const_smul (N : ℂ)
  have hsum_Lp : HasSum (fun n : ℕ ↦ (N : ℂ) •
      (coherentSeriesCoeff k z (sectorIndexEquiv k n) •
        sectorBasisLp k (sectorIndexEquiv k n)))
      (coherentStateKet k N z : Lp ℂ 2 solidAngleMeasure) := by
    have h := (coherentSubspace k).subtypeL.hasSum hsum
    have hfun : (fun n : ℕ ↦ (coherentSubspace k).subtypeL ((N : ℂ) •
        (coherentSeriesCoeff k z (sectorIndexEquiv k n) •
          sectorBasis k (sectorIndexEquiv k n)))) =
        fun n : ℕ ↦ (N : ℂ) •
          (coherentSeriesCoeff k z (sectorIndexEquiv k n) •
            sectorBasisLp k (sectorIndexEquiv k n)) := by
      funext n
      simp only [map_smul, Submodule.subtypeL_apply, coe_sectorBasis]
    rwa [hfun] at h
  have htend_Lp : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range M, (N : ℂ) •
      (coherentSeriesCoeff k z (sectorIndexEquiv k n) •
        sectorBasisLp k (sectorIndexEquiv k n))) atTop
      (𝓝 (coherentStateKet k N z : Lp ℂ 2 solidAngleMeasure)) :=
    hsum_Lp.tendsto_sum_nat
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (MeasureTheory.tendstoInMeasure_of_tendsto_Lp htend_Lp).exists_seq_tendsto_ae
  have hae_ket : ∀ᵐ p ∂solidAngleMeasure, ∀ n : ℕ,
      (sectorBasisLp k (sectorIndexEquiv k n) : ℝ × ℝ → ℂ) p =
        sphericalKetWavefun (2 * k + (sectorIndexEquiv k n).1).toNat
          (sectorIndexEquiv k n).1 p.1 p.2 := by
    rw [ae_all_iff]
    intro n
    rw [sectorBasisLp_def]
    exact coeFn_sphericalKetLp _ _
  have hae_sum : ∀ M : ℕ, (↑(∑ n ∈ Finset.range M, (N : ℂ) •
      (coherentSeriesCoeff k z (sectorIndexEquiv k n) •
        sectorBasisLp k (sectorIndexEquiv k n))) : ℝ × ℝ → ℂ) =ᵐ[solidAngleMeasure]
      fun p : ℝ × ℝ ↦ ∑ n ∈ Finset.range M, (N : ℂ) *
        (coherentSeriesCoeff k z (sectorIndexEquiv k n) *
          sphericalKetWavefun (2 * k + (sectorIndexEquiv k n).1).toNat
            (sectorIndexEquiv k n).1 p.1 p.2) := by
    intro M
    induction M with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact Lp.coeFn_zero ℂ 2 solidAngleMeasure
    | succ M ih =>
      simp only [Finset.sum_range_succ]
      filter_upwards [
        Lp.coeFn_add
          (∑ n ∈ Finset.range M, (N : ℂ) •
            (coherentSeriesCoeff k z (sectorIndexEquiv k n) •
              sectorBasisLp k (sectorIndexEquiv k n)))
          ((N : ℂ) •
            (coherentSeriesCoeff k z (sectorIndexEquiv k M) •
              sectorBasisLp k (sectorIndexEquiv k M))),
        ih,
        Lp.coeFn_smul (N : ℂ)
          (coherentSeriesCoeff k z (sectorIndexEquiv k M) •
            sectorBasisLp k (sectorIndexEquiv k M)),
        Lp.coeFn_smul (coherentSeriesCoeff k z (sectorIndexEquiv k M))
          (sectorBasisLp k (sectorIndexEquiv k M)),
        hae_ket] with p hadd hM hsm1 hsm2 hket
      rw [hadd, Pi.add_apply, hM, hsm1, Pi.smul_apply, hsm2, Pi.smul_apply, hket M,
        smul_eq_mul, smul_eq_mul]
  have hae_all_sum : ∀ᵐ p ∂solidAngleMeasure, ∀ M : ℕ,
      (↑(∑ n ∈ Finset.range M, (N : ℂ) •
        (coherentSeriesCoeff k z (sectorIndexEquiv k n) •
          sectorBasisLp k (sectorIndexEquiv k n))) : ℝ × ℝ → ℂ) p =
        ∑ n ∈ Finset.range M, (N : ℂ) *
          (coherentSeriesCoeff k z (sectorIndexEquiv k n) *
            sphericalKetWavefun (2 * k + (sectorIndexEquiv k n).1).toNat
              (sectorIndexEquiv k n).1 p.1 p.2) :=
    ae_all_iff.mpr hae_sum
  filter_upwards [ae_mem_box_solidAngleMeasure, hns_ae, hae_all_sum] with p hp hlim hall
  have hlim_pt : Tendsto (fun i : ℕ ↦ ∑ n ∈ Finset.range (ns i), (N : ℂ) *
      (coherentSeriesCoeff k z (sectorIndexEquiv k n) *
        sphericalKetWavefun (2 * k + (sectorIndexEquiv k n).1).toNat
          (sectorIndexEquiv k n).1 p.1 p.2)) atTop
      (𝓝 (coherentStateCompactWavefun k N z p.1 p.2)) :=
    (hasSum_coherentStateWavefun_nat k N hz hp.1 p.2).tendsto_sum_nat.comp hns_mono.tendsto_atTop
  have hlim' : Tendsto (fun i : ℕ ↦ ∑ n ∈ Finset.range (ns i), (N : ℂ) *
      (coherentSeriesCoeff k z (sectorIndexEquiv k n) *
        sphericalKetWavefun (2 * k + (sectorIndexEquiv k n).1).toNat
          (sectorIndexEquiv k n).1 p.1 p.2)) atTop
      (𝓝 (((coherentStateKet k N z : coherentSubspace k) : ℝ × ℝ → ℂ) p)) := by
    simpa only [hall] using hlim
  exact tendsto_nhds_unique hlim' hlim_pt

/-- Square-integrability of `coherentStateCompactWavefun k N z` with respect to
`solidAngleMeasure` for `z ≠ 0`. -/
theorem memLp_coherentStateCompactWavefun (k : ℕ) (N : ℝ) {z : ℂ} (hz : z ≠ 0) :
    MemLp (fun p : ℝ × ℝ ↦ coherentStateCompactWavefun k N z p.1 p.2) 2 solidAngleMeasure :=
  (Lp.memLp (coherentStateKet k N z : Lp ℂ 2 solidAngleMeasure)).ae_eq
    (coherentStateKet_ae_eq_compact k N hz)

/-- Exact $L^2(\Omega)$ equality between `.toLp` of `coherentStateCompactWavefun k N z` and
`coherentStateKet k N z` for `z ≠ 0` (Equation (9)). -/
theorem toLp_coherentStateCompactWavefun (k : ℕ) (N : ℝ) {z : ℂ} (hz : z ≠ 0) :
    (memLp_coherentStateCompactWavefun k N hz).toLp
        (fun p : ℝ × ℝ ↦ coherentStateCompactWavefun k N z p.1 p.2) =
      (coherentStateKet k N z : Lp ℂ 2 solidAngleMeasure) := by
  rw [MemLp.toLp_congr _ (Lp.memLp (coherentStateKet k N z : Lp ℂ 2 solidAngleMeasure))
      (coherentStateKet_ae_eq_compact k N hz).symm,
    Lp.toLp_coeFn]


/-- Basis inner product $\langle 2k + m, m \mid z\rangle_k = N\,c_{k,m}(z)$ for `z ≠ 0 ∨ k = 0`. -/
theorem inner_sectorBasis_coherentStateKet (k : ℕ) (N : ℝ) {z : ℂ} (hz : z ≠ 0 ∨ k = 0)
    (m : {m : ℤ // -(k : ℤ) ≤ m}) :
    ⟪sectorBasis k m, coherentStateKet k N z⟫_ℂ = (N : ℂ) * coherentSeriesCoeff k z m := by
  rw [coherentStateKet_def, inner_smul_right (x := sectorBasis k m) (r := (N : ℂ))]
  congr 1
  have hsum := (innerSL ℂ (sectorBasis k m)).hasSum
    (summable_coherentSeriesCoeff_smul k hz).hasSum
  have heq : (fun m' : {m : ℤ // -(k : ℤ) ≤ m} ↦
      innerSL ℂ (sectorBasis k m) (coherentSeriesCoeff k z m' • sectorBasis k m')) =
      fun m' ↦ if m' = m then coherentSeriesCoeff k z m else 0 := by
    ext m'
    rw [innerSL_apply_apply, inner_smul_right (x := sectorBasis k m),
      orthonormal_iff_ite.mp (orthonormal_sectorBasis k) m m']
    by_cases h : m' = m
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [heq] at hsum
  exact hsum.tsum_eq.symm.trans (tsum_ite_eq m (fun _ ↦ coherentSeriesCoeff k z m))

end Papers.arxiv_1404_5110
