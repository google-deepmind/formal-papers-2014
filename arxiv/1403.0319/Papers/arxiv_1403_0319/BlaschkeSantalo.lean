module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youjiang Lin, Gangsong Leng, Lujun Guo, "A
   new approach to Steiner symmetrization of coercive convex functions", arXiv:1403.0319v1,
   https://arxiv.org/abs/1403.0319. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_1403_0319.BlaschkeSantaloLemmas
public import Papers.arxiv_1403_0319.Defs
public import Papers.arxiv_1403_0319.HigherDimProps
public import Papers.arxiv_1403_0319.LevelSetEquiv
public import Papers.arxiv_1403_0319.RadialRearrangement
public import TauCeti.MeasureTheory.Measure.Lebesgue.Steiner.Convergence
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Functional Blaschke–Santaló Inequality via Functional Steiner Symmetrization

Formalization of Section 4 of Youjiang Lin, Gangsong Leng, and Lujun Guo, *A new approach to
Steiner symmetrization of coercive convex functions* (`arXiv:1403.0319v1`), including Legendre and
polarity biconjugation, automatic coercivity of integrable log-concave functions, iterated
functional Steiner symmetrization convergence to a radially symmetric convex function (Property 7
of Table 1), K. Ball's functional Blaschke–Santaló inequality for even convex functions
(Theorem 4.1), and the Gaussian equality witness, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1403.0319».legendreTransformAbout_involutive`,
  `Papers.«arxiv-1403.0319».legendreTransformAbout_involutive_real`,
  `Papers.«arxiv-1403.0319».polarFuncAboutENNReal`,
  `Papers.«arxiv-1403.0319».polarFuncAboutENNReal_involutive`: biconjugation identities
  `\mathcal{L}^z(\mathcal{L}^z φ) = φ` and `(f^z)^z = f`.
- `Papers.«arxiv-1403.0319».isCoerciveConvexReal_of_convex_integrable_exp_neg`: any finite-valued
  convex function `f : E → ℝ` with `∫ e^{-f} < ∞` is norm-coercive.
- `Papers.«arxiv-1403.0319».seqSteinerSymmReal`,
  `Papers.«arxiv-1403.0319».exists_steinerSymm_tendsto_radial`: iterated functional Steiner
  symmetrization along a sequence of unit directions converges pointwise and in `L¹` (at the
  exponential level) to a radial nondecreasing convex function `h ‖·‖` with the same integral
  (Table 1, Property 7).
- `Papers.«arxiv-1403.0319».functional_blaschke_santalo`,
  `Papers.«arxiv-1403.0319».theorem_c91_euclidean`,
  `Papers.«arxiv-1403.0319».functional_blaschke_santalo_polar_euclidean`: K. Ball's functional
  Blaschke–Santaló inequality `∫ e^{-f} ∫ e^{-\mathcal{L} f} ≤ (2π)^n` (Theorem 4.1).
- `Papers.«arxiv-1403.0319».gaussian_blaschke_santalo_equality_fin2`: non-vacuity and equality
  witness `f(x) = ‖x‖^2 / 2` on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

- `new3.tex` (`arXiv:1403.0319v1`):
  - Table 1, Property 7 (lines 212–218, 1463–1468): `seqSteinerSymmReal`,
    `exists_steinerSymm_tendsto_radial`
  - Section 4 biconjugation remarks (lines 1291–1298): `legendreTransformAbout_involutive`,
    `legendreTransformAbout_involutive_real`, `polarFuncAboutENNReal_involutive`
  - Theorem 4.1 (eqs. (4.2), (4.12)–(4.13)): `functional_blaschke_santalo`,
    `theorem_c91_euclidean`, `functional_blaschke_santalo_polar_euclidean`
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal RealInnerProductSpace Topology symmDiff

namespace Papers.arxiv_1403_0319

section Biconjugation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Translation identity relating `legendreTransformAbout z` to `legendreTransform`. -/
theorem legendreTransformAbout_eq_legendreTransform_shift (z : E) (f : E → EReal) (x : E) :
    legendreTransformAbout z f x = legendreTransform (fun w ↦ f (z + w)) (x - z) := by
  rw [legendreTransformAbout_def, legendreTransform_apply]
  apply le_antisymm
  · refine iSup_le fun y ↦ ?_
    have hy : z + (y - z) = y := add_sub_cancel z y
    have hin : ⟪x - z, y - z⟫ = ⟪y - z, x - z⟫ := real_inner_comm _ _
    rw [hin]
    exact (le_of_eq (by rw [hy])).trans
      (le_iSup (fun w : E ↦ ((⟪w, x - z⟫ : EReal) - f (z + w))) (y - z))
  · refine iSup_le fun w ↦ ?_
    have hw : (z + w) - z = w := add_sub_cancel_left z w
    have hin : ⟪w, x - z⟫ = ⟪x - z, (z + w) - z⟫ := by rw [hw, real_inner_comm]
    rw [hin]
    exact le_iSup (fun y : E ↦ ((⟪x - z, y - z⟫ : EReal) - f y)) (z + w)

/-- Fenchel–Moreau biconjugation for `legendreTransformAbout z` on complete inner product spaces:
`\mathcal{L}^z(\mathcal{L}^z f) = f` for any lower semicontinuous convex `f : E → EReal` never
taking `⊥`. -/
theorem legendreTransformAbout_involutive [CompleteSpace E] (z : E) {f : E → EReal}
    (hconv : Convex ℝ (epigraph f)) (hlsc : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥) :
    legendreTransformAbout z (legendreTransformAbout z f) = f := by
  ext x
  rw [legendreTransformAbout_eq_legendreTransform_shift]
  have hinner : (fun w : E ↦ legendreTransformAbout z f (z + w)) =
      TauCeti.fenchelConjugate (innerₗ E) (fun v : E ↦ f (z + v)) := by
    ext w
    rw [legendreTransformAbout_eq_legendreTransform_shift, add_sub_cancel_left,
      legendreTransform_def]
  rw [hinner, legendreTransform_def]
  set g : E → EReal := fun v ↦ f (z + v)
  have hg_conv : Convex ℝ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)} := by
    intro ⟨u₁, r₁⟩ h₁ ⟨u₂, r₂⟩ h₂ a b ha hb hab
    have hcomb : z + (a • u₁ + b • u₂) = a • (z + u₁) + b • (z + u₂) := by
      calc z + (a • u₁ + b • u₂) = (a + b) • z + (a • u₁ + b • u₂) := by rw [hab, one_smul]
        _ = a • (z + u₁) + b • (z + u₂) := by module
    have h₁' : (z + u₁, r₁) ∈ epigraph f := mem_epigraph_iff.mpr h₁
    have h₂' : (z + u₂, r₂) ∈ epigraph f := mem_epigraph_iff.mpr h₂
    have hm := mem_epigraph_iff.mp (hconv h₁' h₂' ha hb hab)
    change f (z + (a • u₁ + b • u₂)) ≤ ((a * r₁ + b * r₂ : ℝ) : EReal)
    simpa only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, hcomb]
      using hm
  have hg_lsc : LowerSemicontinuous g := hlsc.comp (continuous_const.add continuous_id)
  have hg_bot : ∀ v, g v ≠ ⊥ := fun v ↦ hbot (z + v)
  have hfm := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hg_conv hg_lsc hg_bot
  have hx := congrFun hfm (x - z)
  simpa only [g, add_sub_cancel] using hx

/-- Real-valued convex specialization of `\mathcal{L}^z(\mathcal{L}^z φ) = φ` on finite-dimensional
real inner product spaces. -/
theorem legendreTransformAbout_involutive_real [FiniteDimensional ℝ E] (z : E) {φ : E → ℝ}
    (hφ : ConvexOn ℝ univ φ) :
    legendreTransformAbout z (legendreTransformAbout z (fun y ↦ (φ y : EReal))) =
      fun y ↦ (φ y : EReal) := by
  have hcont : Continuous φ := by
    rw [← continuousOn_univ]
    simpa [interior_univ] using hφ.continuousOn_interior
  have hlsc : LowerSemicontinuous (fun y : E ↦ (φ y : EReal)) :=
    (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous
  have hconv : Convex ℝ (epigraph (fun y : E ↦ (φ y : EReal))) := by
    have hc := hφ.convex_epigraph
    convert hc using 1
    ext ⟨x, r⟩
    simp [epigraph_def]
  exact legendreTransformAbout_involutive z hconv hlsc (fun y ↦ EReal.coe_ne_bot (φ y))

/-- Extended-nonnegative polar operator `G ↦ G^z` on `E → ℝ≥0∞` (allowing `+∞` values in
`\mathcal{L}^z φ`, where `G y = 0`). -/
def polarFuncAboutENNReal (z : E) (G : E → ℝ≥0∞) (x : E) : ℝ≥0∞ :=
  ⨅ y : E, ENNReal.ofReal (Real.exp (-⟪x - z, y - z⟫)) / G y

theorem polarFuncAboutENNReal_def (z : E) (G : E → ℝ≥0∞) (x : E) :
    polarFuncAboutENNReal z G x =
      ⨅ y : E, ENNReal.ofReal (Real.exp (-⟪x - z, y - z⟫)) / G y := by rfl

/-- `polarFuncAbout` coincides with `polarFuncAboutENNReal` on `ENNReal.ofReal ∘ F`. -/
theorem polarFuncAbout_eq_polarFuncAboutENNReal (z : E) (F : E → ℝ) (x : E) :
    polarFuncAbout z F x = polarFuncAboutENNReal z (fun y ↦ ENNReal.ofReal (F y)) x := by
  rw [polarFuncAbout_def, polarFuncAboutENNReal_def]

/-- Polarity–Legendre duality on extended-real functions never taking `⊥`. -/
theorem polarFuncAboutENNReal_ennrealExpNegEReal (z : E) {ψ : E → EReal} (hbot : ∀ y, ψ y ≠ ⊥)
    (x : E) :
    polarFuncAboutENNReal z (fun y ↦ ennrealExpNegEReal (ψ y)) x =
      ennrealExpNegEReal (legendreTransformAbout z ψ x) := by
  rw [polarFuncAboutENNReal_def, legendreTransformAbout_def]
  by_cases hall_top : ∀ y : E, ψ y = ⊤
  · have hlhs : ∀ y : E,
        ENNReal.ofReal (Real.exp (-⟪x - z, y - z⟫)) / ennrealExpNegEReal (ψ y) = ∞ := fun y ↦ by
      rw [hall_top y, ennrealExpNegEReal_top]
      exact ENNReal.div_zero (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hrhs : (⨆ y : E, ((⟪x - z, y - z⟫ : EReal) - ψ y)) = ⊥ := by
      simp [hall_top, EReal.sub_top]
    simp_rw [hlhs, hrhs]
    simp
  · push Not at hall_top
    obtain ⟨y₀, hy₀_top⟩ := hall_top
    have hsup_ne_bot : (⨆ y : E, ((⟪x - z, y - z⟫ : EReal) - ψ y)) ≠ ⊥ := by
      intro h
      have hle := le_iSup (fun y : E ↦ ((⟪x - z, y - z⟫ : EReal) - ψ y)) y₀
      rw [h, ← EReal.coe_toReal hy₀_top (hbot y₀), ← EReal.coe_sub] at hle
      exact EReal.coe_ne_bot _ (le_antisymm hle bot_le)
    rw [ennrealExpNegEReal_eq_ofReal hsup_ne_bot]
    have hterm : ∀ y : E, ψ y ≠ ⊤ →
        ENNReal.ofReal (Real.exp (-⟪x - z, y - z⟫)) / ennrealExpNegEReal (ψ y) =
          ENNReal.ofReal (Real.exp (-(⟪x - z, y - z⟫ - (ψ y).toReal))) := fun y hy ↦ by
      rw [← EReal.coe_toReal hy (hbot y), ennrealExpNegEReal_coe, EReal.toReal_coe,
        ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
      congr 2; ring
    rcases eq_or_ne (⨆ y : E, ((⟪x - z, y - z⟫ : EReal) - ψ y)) ⊤ with htop | htop
    · rw [htop, expNegEReal_top, ENNReal.ofReal_zero]
      refine le_antisymm ?_ zero_le
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      rw [zero_add]
      have hM : ((-Real.log (ε : ℝ) : ℝ) : EReal) < ⊤ := EReal.coe_lt_top _
      rw [← htop] at hM
      obtain ⟨y, hy⟩ := lt_iSup_iff.mp hM
      have hy_top : ψ y ≠ ⊤ := fun ht ↦ by rw [ht, EReal.sub_top] at hy; exact not_lt_bot hy
      rw [← EReal.coe_toReal hy_top (hbot y), ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hy
      have hexp : Real.exp (-(⟪x - z, y - z⟫ - (ψ y).toReal)) ≤ (ε : ℝ) := by
        calc Real.exp (-(⟪x - z, y - z⟫ - (ψ y).toReal))
            ≤ Real.exp (Real.log (ε : ℝ)) := Real.exp_le_exp.mpr (by linarith)
          _ = (ε : ℝ) := Real.exp_log (NNReal.coe_pos.mpr hε)
      refine (iInf_le _ y).trans ?_
      rw [hterm y hy_top]
      exact (ENNReal.ofReal_le_ofReal hexp).trans (by simp)
    · set L : ℝ := (⨆ y : E, ((⟪x - z, y - z⟫ : EReal) - ψ y)).toReal
      have hL : (L : EReal) = ⨆ y : E, ((⟪x - z, y - z⟫ : EReal) - ψ y) :=
        EReal.coe_toReal htop hsup_ne_bot
      rw [← hL, expNegEReal_coe]
      apply le_antisymm
      · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
        have hpos : 0 < Real.exp (-L) + (ε : ℝ) := add_pos (Real.exp_pos _) (NNReal.coe_pos.mpr hε)
        have hlt : -Real.log (Real.exp (-L) + (ε : ℝ)) < L := by
          have h1 : Real.exp (-L) < Real.exp (-L) + (ε : ℝ) :=
            lt_add_of_pos_right _ (NNReal.coe_pos.mpr hε)
          have h2 := Real.log_lt_log (Real.exp_pos _) h1
          rw [Real.log_exp] at h2; linarith
        have hlt' : ((-Real.log (Real.exp (-L) + (ε : ℝ)) : ℝ) : EReal) <
            ⨆ y : E, ((⟪x - z, y - z⟫ : EReal) - ψ y) := by
          rw [← hL]; exact EReal.coe_lt_coe_iff.mpr hlt
        obtain ⟨y, hy⟩ := lt_iSup_iff.mp hlt'
        have hy_top : ψ y ≠ ⊤ := fun ht ↦ by rw [ht, EReal.sub_top] at hy; exact not_lt_bot hy
        rw [← EReal.coe_toReal hy_top (hbot y), ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hy
        refine (iInf_le _ y).trans ?_
        rw [hterm y hy_top]
        have hexp : Real.exp (-(⟪x - z, y - z⟫ - (ψ y).toReal)) ≤ Real.exp (-L) + (ε : ℝ) := by
          calc Real.exp (-(⟪x - z, y - z⟫ - (ψ y).toReal))
              ≤ Real.exp (Real.log (Real.exp (-L) + (ε : ℝ))) := Real.exp_le_exp.mpr (by linarith)
            _ = Real.exp (-L) + (ε : ℝ) := Real.exp_log hpos
        exact (ENNReal.ofReal_le_ofReal hexp).trans (by
          rw [ENNReal.ofReal_add (Real.exp_pos _).le (NNReal.coe_nonneg _),
            ENNReal.ofReal_coe_nnreal])
      · refine le_iInf fun y ↦ ?_
        rcases eq_or_ne (ψ y) ⊤ with hy_top | hy_top
        · rw [hy_top, ennrealExpNegEReal_top,
            ENNReal.div_zero (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']
          exact le_top
        · rw [hterm y hy_top]
          have hy : ((⟪x - z, y - z⟫ - (ψ y).toReal : ℝ) : EReal) ≤ (L : EReal) := by
            rw [hL, EReal.coe_sub, EReal.coe_toReal hy_top (hbot y)]
            exact le_iSup (fun w : E ↦ ((⟪x - z, w - z⟫ : EReal) - ψ w)) y
          exact ENNReal.ofReal_le_ofReal
            (Real.exp_le_exp.mpr (neg_le_neg (EReal.coe_le_coe_iff.mp hy)))

/-- Polarity biconjugation `(F^z)^z = F` for log-concave functions `F = e^{-φ}` with convex
`φ : E → ℝ` on a finite-dimensional real inner product space (`new3.tex`, line 1297). -/
theorem polarFuncAboutENNReal_involutive [FiniteDimensional ℝ E] (z : E) {φ : E → ℝ}
    (hφ : ConvexOn ℝ univ φ) (x : E) :
    polarFuncAboutENNReal z (polarFuncAbout z (fun y ↦ Real.exp (-φ y))) x =
      ENNReal.ofReal (Real.exp (-φ x)) := by
  have heq : polarFuncAbout z (fun y ↦ Real.exp (-φ y)) =
      fun y ↦ ennrealExpNegEReal (legendreTransformAbout z (fun w ↦ (φ w : EReal)) y) := by
    ext y; exact polarFuncAbout_exp_neg z φ y
  have hbot : ∀ y : E, legendreTransformAbout z (fun w ↦ (φ w : EReal)) y ≠ ⊥ := fun y ↦ by
    rw [legendreTransformAbout_eq_legendreTransform_shift, legendreTransform_def]
    exact TauCeti.fenchelConjugate_ne_bot (innerₗ E) (EReal.coe_ne_top (φ (z + 0))) (y - z)
  rw [heq, polarFuncAboutENNReal_ennrealExpNegEReal z hbot x,
    legendreTransformAbout_involutive_real z hφ, ennrealExpNegEReal_coe]

end Biconjugation

section CoercivityFromIntegrability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Every finite-valued convex function `f : E → ℝ` on a finite-dimensional real inner product
space satisfies `0 < ∫ x, Real.exp (-f x)` whenever `Real.exp (-f ·)` is integrable. -/
theorem integral_exp_neg_pos_of_integrable {f : E → ℝ} (hf_conv : ConvexOn ℝ univ f)
    (hf_int : Integrable (fun x : E ↦ Real.exp (-f x)) volume) :
    0 < ∫ x : E, Real.exp (-f x) := by
  by_cases hnt : Nontrivial E
  · have : Nontrivial E := hnt
    have hcont : Continuous f := by
      rw [← continuousOn_univ]
      simpa [interior_univ] using hf_conv.continuousOn_interior
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) 1).bddAbove_image hcont.continuousOn
    have hle_int : ∫ _ in Metric.ball (0 : E) 1, Real.exp (-M) ≤ ∫ x : E, Real.exp (-f x) := by
      calc ∫ _ in Metric.ball (0 : E) 1, Real.exp (-M)
          ≤ ∫ x in Metric.ball (0 : E) 1, Real.exp (-f x) := by
            refine setIntegral_mono_on (integrableOn_const (measure_ball_lt_top.ne))
              hf_int.integrableOn measurableSet_ball fun x hx ↦ ?_
            exact Real.exp_le_exp.mpr (neg_le_neg (hM ⟨x, Metric.ball_subset_closedBall hx, rfl⟩))
        _ ≤ ∫ x : E, Real.exp (-f x) :=
            setIntegral_le_integral hf_int (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    rw [setIntegral_const, smul_eq_mul] at hle_int
    have hvol_pos : 0 < volume.real (Metric.ball (0 : E) 1) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E) zero_lt_one).ne'
        measure_ball_lt_top.ne
    exact lt_of_lt_of_le (mul_pos hvol_pos (Real.exp_pos _)) hle_int
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have h0 : Module.finrank ℝ E = 0 := Module.finrank_zero_of_subsingleton
    let b := (stdOrthonormalBasis ℝ E).repr
    have hmp : MeasurePreserving
        ((MeasurableEquiv.toLp 2 (Fin (Module.finrank ℝ E) → ℝ)).symm ∘ b) volume volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
        (ι := Fin (Module.finrank ℝ E))).comp b.measurePreserving
    have hvol : volume (univ : Set E) = 1 := by
      have hpre : ((MeasurableEquiv.toLp 2 (Fin (Module.finrank ℝ E) → ℝ)).symm ∘ b) ⁻¹' univ =
          (univ : Set E) := rfl
      rw [← hpre, hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet]
      change (Measure.pi (fun _ : Fin (Module.finrank ℝ E) ↦ (volume : Measure ℝ))) univ = 1
      have : IsEmpty (Fin (Module.finrank ℝ E)) := by rw [h0]; infer_instance
      simp
    have hconst : (fun x : E ↦ Real.exp (-f x)) = fun _ : E ↦ Real.exp (-f 0) := by
      ext x; rw [Subsingleton.elim x 0]
    rw [hconst, integral_const, Measure.real_def, hvol, ENNReal.toReal_one, one_smul]
    exact Real.exp_pos _

/-- Any finite-valued convex function `f : E → ℝ` with `∫ e^{-f} < ∞` on a finite-dimensional real
inner product space is norm-coercive (`IsCoerciveConvexReal f`). -/
theorem isCoerciveConvexReal_of_convex_integrable_exp_neg {f : E → ℝ}
    (hf_conv : ConvexOn ℝ univ f)
    (hf_int : Integrable (fun x : E ↦ Real.exp (-f x)) volume) :
    IsCoerciveConvexReal f := by
  rw [isCoerciveConvexReal_def]
  refine ⟨hf_conv, ?_⟩
  intro t
  by_cases hnt : Nontrivial E
  · have : Nontrivial E := hnt
    have hcont : Continuous f := by
      rw [← continuousOn_univ]
      simpa [interior_univ] using hf_conv.continuousOn_interior
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : E) 1).bddAbove_image hcont.continuousOn
    set C : ℝ := max t M₀
    set K : Set E := {x : E | f x ≤ C}
    have hsub_K : {x : E | (f x : EReal) ≤ (t : EReal)} ⊆ K := fun x hx ↦
      le_trans (EReal.coe_le_coe_iff.mp hx) (le_max_left t M₀)
    have hball_sub_K : Metric.closedBall (0 : E) 1 ⊆ K := fun x hx ↦
      le_trans (hM₀ ⟨x, hx, rfl⟩) (le_max_right t M₀)
    have hK_conv : Convex ℝ K := by
      simpa only [mem_univ, true_and] using hf_conv.convex_le C
    have hK_meas : MeasurableSet K := (isClosed_le hcont continuous_const).measurableSet
    have hK_vol_lt : volume K < ∞ := by
      have hlin_lt : (∫⁻ x : E, ENNReal.ofReal (Real.exp (-f x))) < ∞ := by
        have heq : (fun x : E ↦ ENNReal.ofReal (Real.exp (-f x))) =
            fun x : E ↦ ‖Real.exp (-f x)‖ₑ := by
          ext x; exact (Real.eNorm_eq_ofReal (Real.exp_pos _).le).symm
        rw [heq]; exact hf_int.2
      have hmarkov : ENNReal.ofReal (Real.exp (-C)) * volume K ≤
          ∫⁻ x : E, ENNReal.ofReal (Real.exp (-f x)) := by
        calc ENNReal.ofReal (Real.exp (-C)) * volume K
            = ∫⁻ _ in K, ENNReal.ofReal (Real.exp (-C)) := by
              rw [setLIntegral_const]
          _ ≤ ∫⁻ x in K, ENNReal.ofReal (Real.exp (-f x)) := by
              refine setLIntegral_mono' hK_meas fun x hx ↦ ?_
              exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hx))
          _ ≤ ∫⁻ x : E, ENNReal.ofReal (Real.exp (-f x)) := setLIntegral_le_lintegral K _
      have hc_pos : 0 < ENNReal.ofReal (Real.exp (-C)) :=
        ENNReal.ofReal_pos.mpr (Real.exp_pos _)
      by_contra htop
      have hK_top : volume K = ∞ := top_unique (not_lt.mp htop)
      rw [hK_top, ENNReal.mul_top hc_pos.ne'] at hmarkov
      exact not_top_lt (lt_of_le_of_lt hmarkov hlin_lt)
    set v₀ : ℝ≥0∞ := volume (Metric.ball (0 : E) (1 / 2))
    have hv₀_pos : 0 < v₀ := Metric.measure_ball_pos volume (0 : E) (by norm_num)
    have hv₀_lt : v₀ < ∞ := measure_ball_lt_top
    by_contra hunbdd
    have hK_unbdd : ¬ Bornology.IsBounded K := fun hKb ↦ hunbdd (hKb.subset hsub_K)
    obtain ⟨k, hk_gt⟩ : ∃ k : ℕ, 1 ≤ k ∧ volume K < (k : ℝ≥0∞) * v₀ := by
      have hv₀_real_pos : 0 < v₀.toReal := ENNReal.toReal_pos hv₀_pos.ne' hv₀_lt.ne
      obtain ⟨k, hk⟩ := exists_nat_gt ((volume K).toReal / v₀.toReal + 1)
      have hk1 : 1 ≤ k := by
        have h1le : (1 : ℝ) ≤ (volume K).toReal / v₀.toReal + 1 :=
          le_add_of_nonneg_left (div_nonneg ENNReal.toReal_nonneg hv₀_real_pos.le)
        have h1lt : (1 : ℝ) < (k : ℝ) := lt_of_le_of_lt h1le hk
        exact_mod_cast h1lt.le
      refine ⟨k, hk1, ?_⟩
      have hmul_real : (volume K).toReal < (k : ℝ) * v₀.toReal := by
        have := (div_lt_iff₀ hv₀_real_pos).mp (show (volume K).toReal / v₀.toReal < (k : ℝ) by
          linarith)
        linarith
      rw [← ENNReal.ofReal_toReal hK_vol_lt.ne, ← ENNReal.ofReal_toReal hv₀_lt.ne,
        ← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
      exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by exact_mod_cast hk1) hv₀_real_pos)).mpr
        hmul_real
    have hnot_sub : ¬ K ⊆ Metric.closedBall (0 : E) (2 * (k : ℝ)) := fun hsub ↦
      hK_unbdd ((Metric.isBounded_closedBall (x := (0 : E)) (r := 2 * (k : ℝ))).subset hsub)
    obtain ⟨xR, hxR_K, hxR_out⟩ := Set.not_subset.mp hnot_sub
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hxR_out
    have hk_pos_real : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_gt.1
    set B : Fin k → Set E := fun j ↦
      Metric.ball (((j.1 : ℝ) / (2 * (k : ℝ))) • xR) (1 / 2)
    have hB_sub : ∀ j : Fin k, B j ⊆ K := fun j y hy ↦ by
      set τ : ℝ := (j.1 : ℝ) / (2 * (k : ℝ))
      have hj_lt : (j.1 : ℝ) < (k : ℝ) := by exact_mod_cast j.2
      have hτ_nn : 0 ≤ τ := div_nonneg (Nat.cast_nonneg j.1) (by positivity)
      have hτ_half : τ ≤ 1 / 2 := by
        dsimp only [τ]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have h1τ_pos : 0 < 1 - τ := by linarith
      set z : E := (1 / (1 - τ)) • (y - τ • xR)
      have hy_dist : ‖y - τ • xR‖ < 1 / 2 := by
        simpa only [B, Metric.mem_ball, dist_eq_norm] using hy
      have hz_norm : ‖z‖ ≤ 1 := by
        dsimp only [z]
        rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr h1τ_pos.le)]
        have hlt : (1 / (1 - τ)) * ‖y - τ • xR‖ < (1 / (1 - τ)) * (1 - τ) :=
          mul_lt_mul_of_pos_left (by linarith) (one_div_pos.mpr h1τ_pos)
        rw [one_div_mul_cancel h1τ_pos.ne'] at hlt
        exact hlt.le
      have hz_K : z ∈ K := hball_sub_K (by simpa [Metric.mem_closedBall, dist_zero_right] using
        hz_norm)
      have hcomb : (1 - τ) • z + τ • xR = y := by
        dsimp only [z]
        rw [smul_smul, mul_one_div_cancel h1τ_pos.ne', one_smul, sub_add_cancel]
      rw [← hcomb]
      exact hK_conv hz_K hxR_K h1τ_pos.le hτ_nn (by ring)
    have hB_disj : Pairwise (fun i j : Fin k ↦ Disjoint (B i) (B j)) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro y hyi hyj
      have hne_nat : (i.1 : ℤ) ≠ (j.1 : ℤ) := by
        intro h; exact hij (Fin.ext (Int.ofNat.inj h))
      have habs_ge : (1 : ℝ) ≤ |(i.1 : ℝ) - (j.1 : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |(i.1 : ℤ) - (j.1 : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hne_nat)
        have h2 : ((|(i.1 : ℤ) - (j.1 : ℤ)| : ℤ) : ℝ) = |(i.1 : ℝ) - (j.1 : ℝ)| := by
          push_cast; rfl
        exact h2 ▸ (by exact_mod_cast h1)
      set ci : E := ((i.1 : ℝ) / (2 * (k : ℝ))) • xR
      set cj : E := ((j.1 : ℝ) / (2 * (k : ℝ))) • xR
      have hdist_lt : ‖ci - cj‖ < 1 := by
        have h1 : ‖y - ci‖ < 1 / 2 := by simpa only [B, Metric.mem_ball, dist_eq_norm] using hyi
        have h2 : ‖y - cj‖ < 1 / 2 := by simpa only [B, Metric.mem_ball, dist_eq_norm] using hyj
        have htri : ‖ci - cj‖ ≤ ‖y - ci‖ + ‖y - cj‖ := by
          calc ‖ci - cj‖ = ‖(y - cj) - (y - ci)‖ := by congr 1; abel
            _ ≤ ‖y - cj‖ + ‖y - ci‖ := norm_sub_le _ _
            _ = ‖y - ci‖ + ‖y - cj‖ := add_comm _ _
        linarith
      have hdiff_eq : ci - cj = (((i.1 : ℝ) - (j.1 : ℝ)) / (2 * (k : ℝ))) • xR := by
        dsimp only [ci, cj]
        rw [← sub_smul, sub_div]
      have hdist_gt : 1 < ‖ci - cj‖ := by
        rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_div,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * (k : ℝ))]
        calc (1 : ℝ) = (1 / (2 * (k : ℝ))) * (2 * (k : ℝ)) := by
              field_simp [hk_pos_real.ne']
          _ < (|(i.1 : ℝ) - (j.1 : ℝ)| / (2 * (k : ℝ))) * ‖xR‖ := by
              have hdiv_le : 1 / (2 * (k : ℝ)) ≤ |(i.1 : ℝ) - (j.1 : ℝ)| / (2 * (k : ℝ)) :=
                div_le_div_of_nonneg_right habs_ge (by positivity)
              exact lt_of_le_of_lt
                (mul_le_mul_of_nonneg_right hdiv_le (by positivity))
                (mul_lt_mul_of_pos_left hxR_out
                  (div_pos (lt_of_lt_of_le zero_lt_one habs_ge) (by positivity)))
      linarith
    have hvol_sum : (k : ℝ≥0∞) * v₀ ≤ volume K := by
      have hB_meas : ∀ j : Fin k, MeasurableSet (B j) := fun _ ↦ measurableSet_ball
      have hbi : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint B :=
        fun i _ j _ hij ↦ hB_disj hij
      have hunion_sub : (⋃ j ∈ (Finset.univ : Finset (Fin k)), B j) ⊆ K :=
        iUnion₂_subset fun j _ ↦ hB_sub j
      calc (k : ℝ≥0∞) * v₀
          = ∑ j : Fin k, volume (B j) := by
            have hcenter : ∀ j : Fin k, volume (B j) = v₀ := fun j ↦
              Measure.addHaar_ball_center volume _ (1 / 2)
            simp [hcenter]
        _ = volume (⋃ j ∈ (Finset.univ : Finset (Fin k)), B j) :=
            (measure_biUnion_finset hbi (fun j _ ↦ hB_meas j)).symm
        _ ≤ volume K := measure_mono hunion_sub
    exact not_lt_of_ge hvol_sum hk_gt.2
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine (Metric.isBounded_closedBall (x := (0 : E)) (r := 1)).subset fun x _ ↦ ?_
    rw [Subsingleton.elim x 0]
    exact Metric.mem_closedBall_self zero_le_one

end CoercivityFromIntegrability

section BlaschkeSantaloTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Theorem 4.1 (`\label{c91}`, eq. `\label{d49}`, K. Ball): for any even convex function
`f : E → ℝ` on a finite-dimensional real inner product space `E` with `Integrable (e^{-f})`
(so automatically `0 < ∫ e^{-f} < ∞` by `integral_exp_neg_pos_of_integrable`, without requiring
`0 ≤ f`), we have `(∫ e^{-f}) * (∫ e^{-\mathcal{L} f}) ≤ (2π)^{\dim E}`. -/
theorem functional_blaschke_santalo {f : E → ℝ}
    (hf_even : Function.Even f) (hf_conv : ConvexOn ℝ univ f)
    (hf_int : Integrable (fun x : E ↦ Real.exp (-f x)) volume) :
    (∫ x : E, Real.exp (-f x)) *
        (∫ x : E, expNegEReal (legendreTransform (fun y ↦ (f y : EReal)) x)) ≤
      (2 * Real.pi) ^ Module.finrank ℝ E := by
  by_cases hnt : Nontrivial E
  · have : Nontrivial E := hnt
    have hf_cc : IsCoerciveConvexReal f :=
      isCoerciveConvexReal_of_convex_integrable_exp_neg hf_conv hf_int
    obtain ⟨u, hu, h, hh_mono, hh_conv, hh_int, hpt, _, hint_eq, ⟨N₁, M₁, hball_M₁⟩⟩ :=
      exists_steinerSymm_tendsto_radial hf_cc hf_even
    set Fk : ℕ → E → ℝ≥0∞ := fun k y ↦
      ennrealExpNegEReal
        (legendreTransform (fun x ↦ (seqSteinerSymmReal u f (k + N₁) x : EReal)) y)
    set G : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Real.exp M₁ * Real.exp (-1 * ‖y‖))
    have hFk_meas : ∀ k : ℕ, Measurable (Fk k) := fun k ↦
      measurable_ennrealExpNegEReal_legendreTransform _
    have hFk_bound : ∀ k : ℕ, Fk k ≤ᵐ[volume] G := fun k ↦ Eventually.of_forall fun y ↦ by
      obtain ⟨x₀, hx₀_ball, hinner⟩ : ∃ x₀ ∈ Metric.closedBall (0 : E) 1, ⟪x₀, y⟫ = ‖y‖ := by
        rcases eq_or_ne y 0 with rfl | hy
        · exact ⟨0, Metric.mem_closedBall_self zero_le_one, by simp⟩
        · refine ⟨‖y‖⁻¹ • y, ?_, ?_⟩
          · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
          · rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq,
              ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy), one_mul]
      have hL_ge : ((‖y‖ - M₁ : ℝ) : EReal) ≤
          legendreTransform (fun x ↦ (seqSteinerSymmReal u f (k + N₁) x : EReal)) y := by
        rw [legendreTransform_apply]
        refine le_trans ?_
          (le_iSup (fun z : E ↦ ((⟪z, y⟫ : EReal) -
            (seqSteinerSymmReal u f (k + N₁) z : EReal))) x₀)
        rw [hinner, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith [hball_M₁ (k + N₁) (Nat.le_add_left N₁ k) x₀ hx₀_ball]
      have hanti := ennrealExpNegEReal_antitone hL_ge
      rw [ennrealExpNegEReal_coe] at hanti
      refine hanti.trans (le_of_eq ?_)
      dsimp only [G]
      congr 1
      rw [← Real.exp_add]; congr 1; ring
    have hG_fin : ∫⁻ y : E, G y ≠ ∞ := by
      have hG_int : Integrable (fun y : E ↦ Real.exp M₁ * Real.exp (-1 * ‖y‖)) volume :=
        (integrable_exp_neg_mul_norm (E := E) zero_lt_one).const_mul (Real.exp M₁)
      have hlt : (∫⁻ y : E, ENNReal.ofReal (Real.exp M₁ * Real.exp (-1 * ‖y‖))) < ∞ := by
        have heq : (fun y : E ↦ ENNReal.ofReal (Real.exp M₁ * Real.exp (-1 * ‖y‖))) =
            fun y : E ↦ ‖Real.exp M₁ * Real.exp (-1 * ‖y‖)‖ₑ := by
          ext y; exact (Real.eNorm_eq_ofReal (by positivity)).symm
        rw [heq]; exact hG_int.2
      exact hlt.ne
    have hpt_limsup : ∀ y : E,
        Filter.limsup (fun k : ℕ ↦ Fk k y) atTop ≤
          ennrealExpNegEReal (legendreTransform (fun x ↦ (h ‖x‖ : EReal)) y) := by
      intro y
      have hpolar_eq :
          ennrealExpNegEReal (legendreTransform (fun x : E ↦ (h ‖x‖ : EReal)) y) =
            ⨅ z : E, ENNReal.ofReal (Real.exp (-⟪y, z⟫)) /
              ENNReal.ofReal (Real.exp (-h ‖z‖)) := by
        rw [← legendreTransformAbout_zero, ← polarFuncAbout_exp_neg 0 (fun x : E ↦ h ‖x‖) y,
          polarFuncAbout_def]
        simp only [sub_zero]
      rw [hpolar_eq]
      refine le_iInf fun z ↦ ?_
      have hterm_le : ∀ k : ℕ, Fk k y ≤
          ENNReal.ofReal (Real.exp (-⟪y, z⟫)) /
            ENNReal.ofReal (Real.exp (-seqSteinerSymmReal u f (k + N₁) z)) := fun k ↦ by
        have hle : ((⟪z, y⟫ - seqSteinerSymmReal u f (k + N₁) z : ℝ) : EReal) ≤
            legendreTransform (fun x ↦ (seqSteinerSymmReal u f (k + N₁) x : EReal)) y := by
          rw [legendreTransform_apply, EReal.coe_sub]
          exact le_iSup
            (fun w : E ↦ ((⟪w, y⟫ : EReal) - (seqSteinerSymmReal u f (k + N₁) w : EReal))) z
        refine (ennrealExpNegEReal_antitone hle).trans (le_of_eq ?_)
        rw [ennrealExpNegEReal_coe, ← ENNReal.ofReal_div_of_pos (Real.exp_pos _),
          ← Real.exp_sub, real_inner_comm]
        congr 2; ring
      have htend_rhs : Tendsto (fun k : ℕ ↦
          ENNReal.ofReal (Real.exp (-(⟪y, z⟫ - seqSteinerSymmReal u f (k + N₁) z))))
          atTop (𝓝 (ENNReal.ofReal (Real.exp (-(⟪y, z⟫ - h ‖z‖))))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((Real.continuous_exp.tendsto _).comp
            ((tendsto_const_nhds.sub ((hpt z).comp (tendsto_add_atTop_nat N₁))).neg))
      have hrhs_eq : ∀ r : ℝ,
          ENNReal.ofReal (Real.exp (-⟪y, z⟫)) / ENNReal.ofReal (Real.exp (-r)) =
            ENNReal.ofReal (Real.exp (-(⟪y, z⟫ - r))) := fun r ↦ by
        rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
        congr 2; ring
      simp_rw [hrhs_eq] at hterm_le ⊢
      rw [← htend_rhs.limsup_eq]
      exact Filter.limsup_le_limsup (Eventually.of_forall hterm_le)
    have hrev_fatou :
        Filter.limsup (fun k : ℕ ↦ ∫⁻ y : E, Fk k y) atTop ≤
          ∫⁻ y : E, ennrealExpNegEReal (legendreTransform (fun x ↦ (h ‖x‖ : EReal)) y) :=
      (limsup_lintegral_le G hFk_meas hFk_bound hG_fin).trans (lintegral_mono hpt_limsup)
    have hconst_le : ∀ k : ℕ,
        (∫⁻ y : E, ennrealExpNegEReal (legendreTransform (fun x ↦ (f x : EReal)) y)) ≤
          ∫⁻ y : E, Fk k y := fun k ↦ by
      have hint_f := integrable_expNegEReal_legendreTransform_of_convex hf_conv
      have hint_k := integrable_expNegEReal_legendreTransform_of_convex
        ((isCoerciveConvexReal_def _).mp
          (seqSteinerSymmReal_isCoerciveConvexReal hu hf_cc (k + N₁))).1
      have hbot_f : ∀ y : E, legendreTransform (fun x ↦ (f x : EReal)) y ≠ ⊥ := fun y ↦ by
        rw [legendreTransform_def]
        exact TauCeti.fenchelConjugate_ne_bot (innerₗ E) (EReal.coe_ne_top (f 0)) y
      have hbot_k : ∀ y : E,
          legendreTransform (fun x ↦ (seqSteinerSymmReal u f (k + N₁) x : EReal)) y ≠ ⊥ :=
        fun y ↦ by
          rw [legendreTransform_def]
          exact TauCeti.fenchelConjugate_ne_bot (innerₗ E)
            (EReal.coe_ne_top (seqSteinerSymmReal u f (k + N₁) 0)) y
      have heq_f : (∫⁻ y : E, ennrealExpNegEReal (legendreTransform (fun x ↦ (f x : EReal)) y)) =
          ENNReal.ofReal
            (∫ y : E, expNegEReal (legendreTransform (fun x ↦ (f x : EReal)) y)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_f
          (Eventually.of_forall fun _ ↦ expNegEReal_nonneg _)]
        exact lintegral_congr fun y ↦ ennrealExpNegEReal_eq_ofReal (hbot_f y)
      have heq_k : (∫⁻ y : E, Fk k y) = ENNReal.ofReal
          (∫ y : E, expNegEReal
            (legendreTransform (fun x ↦ (seqSteinerSymmReal u f (k + N₁) x : EReal)) y)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_k
          (Eventually.of_forall fun _ ↦ expNegEReal_nonneg _)]
        exact lintegral_congr fun y ↦ ennrealExpNegEReal_eq_ofReal (hbot_k y)
      rw [heq_f, heq_k]
      exact ENNReal.ofReal_le_ofReal
        (integral_legendre_le_seqSteinerSymmReal hu hf_cc hf_even (k + N₁))
    have hlin_leg_le :
        (∫⁻ y : E, ennrealExpNegEReal (legendreTransform (fun x ↦ (f x : EReal)) y)) ≤
          ∫⁻ y : E, ennrealExpNegEReal (legendreTransform (fun x ↦ (h ‖x‖ : EReal)) y) := by
      have hconst_limsup :
          Filter.limsup (fun _ : ℕ ↦
            ∫⁻ y : E, ennrealExpNegEReal (legendreTransform (fun x ↦ (f x : EReal)) y)) atTop =
            ∫⁻ y : E, ennrealExpNegEReal (legendreTransform (fun x ↦ (f x : EReal)) y) :=
        limsup_const _
      exact (hconst_limsup ▸ Filter.limsup_le_limsup (Eventually.of_forall hconst_le)).trans
        hrev_fatou
    have hleg_bochner_le :
        ∫ y : E, expNegEReal (legendreTransform (fun x ↦ (f x : EReal)) y) ≤
          ∫ y : E, expNegEReal (legendreTransform (fun x ↦ (h ‖x‖ : EReal)) y) := by
      have hint_f := integrable_expNegEReal_legendreTransform_of_convex hf_conv
      have hint_h := integrable_expNegEReal_legendreTransform_comp_norm (E := E) hh_mono
      have hbot_f : ∀ y : E, legendreTransform (fun x ↦ (f x : EReal)) y ≠ ⊥ := fun y ↦ by
        rw [legendreTransform_def]
        exact TauCeti.fenchelConjugate_ne_bot (innerₗ E) (EReal.coe_ne_top (f 0)) y
      have hbot_h : ∀ y : E, legendreTransform (fun x : E ↦ (h ‖x‖ : EReal)) y ≠ ⊥ := fun y ↦ by
        rw [legendreTransform_def]
        exact TauCeti.fenchelConjugate_ne_bot (innerₗ E) (EReal.coe_ne_top (h ‖(0 : E)‖)) y
      have heq_f : (∫⁻ y : E, ennrealExpNegEReal (legendreTransform (fun x ↦ (f x : EReal)) y)) =
          ENNReal.ofReal
            (∫ y : E, expNegEReal (legendreTransform (fun x ↦ (f x : EReal)) y)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_f
          (Eventually.of_forall fun _ ↦ expNegEReal_nonneg _)]
        exact lintegral_congr fun y ↦ ennrealExpNegEReal_eq_ofReal (hbot_f y)
      have heq_h :
          (∫⁻ y : E, ennrealExpNegEReal (legendreTransform (fun x ↦ (h ‖x‖ : EReal)) y)) =
            ENNReal.ofReal
              (∫ y : E, expNegEReal (legendreTransform (fun x ↦ (h ‖x‖ : EReal)) y)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_h
          (Eventually.of_forall fun _ ↦ expNegEReal_nonneg _)]
        exact lintegral_congr fun y ↦ ennrealExpNegEReal_eq_ofReal (hbot_h y)
      rw [heq_f, heq_h] at hlin_leg_le
      exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ expNegEReal_nonneg _)).mp
        hlin_leg_le
    calc (∫ x : E, Real.exp (-f x)) *
            (∫ x : E, expNegEReal (legendreTransform (fun y ↦ (f y : EReal)) x))
        = (∫ x : E, Real.exp (-h ‖x‖)) *
            (∫ x : E, expNegEReal (legendreTransform (fun y ↦ (f y : EReal)) x)) := by
          rw [hint_eq]
      _ ≤ (∫ x : E, Real.exp (-h ‖x‖)) *
            (∫ x : E, expNegEReal (legendreTransform (fun y ↦ (h ‖y‖ : EReal)) x)) :=
          mul_le_mul_of_nonneg_left hleg_bochner_le
            (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      _ ≤ (2 * Real.pi) ^ Module.finrank ℝ E :=
          radial_blaschke_santalo hh_mono hh_conv hh_int
  · rw [not_nontrivial_iff_subsingleton] at hnt
    let h0_fun : ℝ → ℝ := fun _ ↦ f 0
    have hh0_mono : MonotoneOn h0_fun (Ici 0) := fun _ _ _ _ _ ↦ le_rfl
    have hfeq : f = fun x : E ↦ h0_fun ‖x‖ := by
      ext x; dsimp only [h0_fun]; rw [Subsingleton.elim x 0]
    have h0_rank : Module.finrank ℝ E = 0 := Module.finrank_zero_of_subsingleton
    let b := (stdOrthonormalBasis ℝ E).repr
    have hmp : MeasurePreserving
        ((MeasurableEquiv.toLp 2 (Fin (Module.finrank ℝ E) → ℝ)).symm ∘ b) volume volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
        (ι := Fin (Module.finrank ℝ E))).comp b.measurePreserving
    have hvol : volume (univ : Set E) = 1 := by
      have hpre : ((MeasurableEquiv.toLp 2 (Fin (Module.finrank ℝ E) → ℝ)).symm ∘ b) ⁻¹' univ =
          (univ : Set E) := rfl
      rw [← hpre, hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet]
      change (Measure.pi (fun _ : Fin (Module.finrank ℝ E) ↦ (volume : Measure ℝ))) univ = 1
      have : IsEmpty (Fin (Module.finrank ℝ E)) := by rw [h0_rank]; infer_instance
      simp
    have hI1 : ∫ x : E, Real.exp (-f x) = Real.exp (-f 0) := by
      have hc : (fun x : E ↦ Real.exp (-f x)) = fun _ : E ↦ Real.exp (-f 0) := by
        ext x; rw [Subsingleton.elim x 0]
      rw [hc, integral_const, Measure.real_def, hvol, ENNReal.toReal_one, one_smul]
    have hL0 : legendreTransform (fun y : E ↦ (f y : EReal)) 0 = ((-f 0 : ℝ) : EReal) := by
      rw [hfeq, legendreTransform_comp_norm hh0_mono 0, norm_zero, radialLegendre_def]
      apply le_antisymm
      · refine iSup_le fun t ↦ ?_; simp [h0_fun]
      · simp [h0_fun]
    have hI2 : ∫ x : E, expNegEReal (legendreTransform (fun y ↦ (f y : EReal)) x) =
        Real.exp (f 0) := by
      have hc : (fun x : E ↦ expNegEReal (legendreTransform (fun y ↦ (f y : EReal)) x)) =
          fun _ : E ↦ Real.exp (f 0) := by
        ext x; rw [Subsingleton.elim x 0, hL0, expNegEReal_coe, neg_neg]
      rw [hc, integral_const, Measure.real_def, hvol, ENNReal.toReal_one, one_smul]
    rw [h0_rank, pow_zero, hI1, hI2, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Theorem 4.1 (`\label{c91}`, eq. `\label{d49}`, K. Ball) on `EuclideanSpace ℝ (Fin n)`:
for any even convex function `f : ℝ^n → ℝ` with `Integrable (e^{-f})` (including every
`f : ℝ^n → [0, ∞)` with `0 < ∫ e^{-f} < ∞`), `(∫ e^{-f}) * (∫ e^{-\mathcal{L} f}) ≤ (2π)^n`. -/
theorem theorem_c91_euclidean {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_even : Function.Even f) (hf_conv : ConvexOn ℝ univ f)
    (hf_int : Integrable (fun x ↦ Real.exp (-f x)) volume) :
    (∫ x : EuclideanSpace ℝ (Fin n), Real.exp (-f x)) *
        (∫ x : EuclideanSpace ℝ (Fin n),
          expNegEReal (legendreTransform (fun y ↦ (f y : EReal)) x)) ≤
      (2 * Real.pi) ^ n := by
  simpa [finrank_euclideanSpace_fin] using
    functional_blaschke_santalo hf_even hf_conv hf_int

/-- Polarity formulation of Theorem 4.1 (`new3.tex`, lines 1309–1310): for `F = e^{-f}` with
even convex `f : ℝ^n → ℝ` and `Integrable F`, `(∫ F) * (∫ F^0) ≤ (2π)^n`. -/
theorem functional_blaschke_santalo_polar_euclidean {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_even : Function.Even f) (hf_conv : ConvexOn ℝ univ f)
    (hf_int : Integrable (fun x ↦ Real.exp (-f x)) volume) :
    (∫ x : EuclideanSpace ℝ (Fin n), Real.exp (-f x)) *
        (∫ y : EuclideanSpace ℝ (Fin n),
          (polarFuncAbout 0 (fun x ↦ Real.exp (-f x)) y).toReal) ≤
      (2 * Real.pi) ^ n := by
  have hpolar : ∀ y : EuclideanSpace ℝ (Fin n),
      (polarFuncAbout 0 (fun x ↦ Real.exp (-f x)) y).toReal =
        expNegEReal (legendreTransform (fun x ↦ (f x : EReal)) y) := fun y ↦ by
    have hbot : legendreTransform (fun x ↦ (f x : EReal)) y ≠ ⊥ := by
      rw [legendreTransform_def]
      exact TauCeti.fenchelConjugate_ne_bot (innerₗ (EuclideanSpace ℝ (Fin n)))
        (EReal.coe_ne_top (f 0)) y
    rw [polarFuncAbout_exp_neg, legendreTransformAbout_zero, ennrealExpNegEReal_eq_ofReal hbot,
      ENNReal.toReal_ofReal (expNegEReal_nonneg _)]
  simp_rw [hpolar]
  exact theorem_c91_euclidean hf_even hf_conv hf_int

/-- Non-vacuity and sharpness witness for Theorem 4.1 on `EuclideanSpace ℝ (Fin 2)`:
the standard Gaussian potential `f(x) = ‖x‖^2 / 2` satisfies all hypotheses of
`theorem_c91_euclidean` and achieves exact equality `(∫ e^{-f}) * (∫ e^{-\mathcal{L} f}) = (2π)^2`.
-/
theorem gaussian_blaschke_santalo_equality_fin2 :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    (∀ x, 0 ≤ f x) ∧
      Function.Even f ∧
      ConvexOn ℝ univ f ∧
      0 < ∫ x, Real.exp (-f x) ∧
      Integrable (fun x ↦ Real.exp (-f x)) volume ∧
      (∫ x, Real.exp (-f x)) *
          (∫ x, expNegEReal (legendreTransform (fun y ↦ (f y : EReal)) x)) =
        (2 * Real.pi) ^ 2 := by
  intro f
  have hf_nn : ∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ f x := fun x ↦ by dsimp only [f]; positivity
  have hf_even : Function.Even f := fun x ↦ by dsimp only [f]; rw [norm_neg]
  have hf_conv : ConvexOn ℝ univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp only [f]
    simp only [smul_eq_mul]
    have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
      calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq_le : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * b * (‖x‖ - ‖y‖) ^ 2 := by
      have hb_eq : b = 1 - a := by linarith
      rw [hb_eq]; ring
    have hnn_diff : 0 ≤ a * b * (‖x‖ - ‖y‖) ^ 2 := by positivity
    linarith
  have hI_val : ∫ x : EuclideanSpace ℝ (Fin 2), Real.exp (-f x) = 2 * Real.pi := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-f x)) =
        fun x ↦ Real.exp (-‖x‖ ^ 2 / 2) := by
      ext x; dsimp only [f]; congr 1; ring
    rw [heq, integral_exp_neg_norm_sq_div_two, finrank_euclideanSpace_fin,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hf_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), Real.exp (-f x) := by
    rw [hI_val]; positivity
  have hf_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-f x)) volume := by
    have hdom : Integrable
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (1 / 2) * Real.exp (-1 * ‖x‖)) volume :=
      (integrable_exp_neg_mul_norm (E := EuclideanSpace ℝ (Fin 2)) zero_lt_one).const_mul
        (Real.exp (1 / 2))
    have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-f x)) :=
      Real.measurable_exp.comp (((continuous_norm.pow 2).div_const 2).neg).measurable
    refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    dsimp only [f]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (‖x‖ - 1)])
  have hL_self : ∀ x : EuclideanSpace ℝ (Fin 2),
      legendreTransform (fun y ↦ (f y : EReal)) x = (f x : EReal) := fun x ↦ by
    rw [legendreTransform_apply]
    apply le_antisymm
    · refine iSup_le fun y ↦ ?_
      dsimp only [f]
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hcs : ⟪y, x⟫ ≤ ‖y‖ * ‖x‖ := real_inner_le_norm y x
      have hsq : 0 ≤ (‖y‖ - ‖x‖) ^ 2 := sq_nonneg _
      linarith
    · refine le_trans ?_
        (le_iSup (fun y : EuclideanSpace ℝ (Fin 2) ↦ ((⟪y, x⟫ : EReal) - (f y : EReal))) x)
      dsimp only [f]
      rw [real_inner_self_eq_norm_sq, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
  have hIL_val : ∫ x : EuclideanSpace ℝ (Fin 2),
      expNegEReal (legendreTransform (fun y ↦ (f y : EReal)) x) = 2 * Real.pi := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        expNegEReal (legendreTransform (fun y ↦ (f y : EReal)) x)) =
        fun x ↦ Real.exp (-f x) := by
      ext x; rw [hL_self x, expNegEReal_coe]
    rw [heq, hI_val]
  refine ⟨hf_nn, hf_even, hf_conv, hf_pos, hf_int, ?_⟩
  rw [hI_val, hIL_val, sq]

end BlaschkeSantaloTheorem

end Papers.arxiv_1403_0319

