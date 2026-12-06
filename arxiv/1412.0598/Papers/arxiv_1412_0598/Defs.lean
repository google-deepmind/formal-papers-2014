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

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.AddCircle
public import TauCeti.Geometry.Manifold.ContMDiff.Analytic
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Torus
public import TauCeti.Geometry.Manifold.IsManifold.Pi
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.MeasureTheory.Function.Lp.Multiplication

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Generalized Friedrichs Models on the Three-Torus: Core Definitions

This module sets up the canonical mathematical carriers, operators, standing real-analytic
model assumptions, Fredholm determinant, coupling-constant threshold, and threshold spectral
predicates for the family of rank-one perturbed Generalized Friedrichs models $H_\mu(p)$ acting
on $L^2(\mathbb{T}^3)$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1412_0598.Torus3`, `Papers.arxiv_1412_0598.torusModel`,
  `Papers.arxiv_1412_0598.TorusL2`, `Papers.arxiv_1412_0598.TorusL1`: the three-dimensional
  torus $\mathbb{T}^3 = (\mathbb{R}/2\pi\mathbb{Z})^3$, its real-analytic manifold model, and
  the complex spaces $L^2(\mathbb{T}^3)$ and $L^1(\mathbb{T}^3)$.
* `Papers.arxiv_1412_0598.freeOperator`, `Papers.arxiv_1412_0598.rankOneFunctional`,
  `Papers.arxiv_1412_0598.rankOneAdjoint`, `Papers.arxiv_1412_0598.friedrichsOperator`,
  `Papers.arxiv_1412_0598.friedrichsActionL1`: the multiplication operator $H_0(p)$, the
  functional $\Phi : L^2(\mathbb{T}^3) \to \mathbb{C}$ and its Hilbert adjoint $\Phi^*$, and the
  perturbed Generalized Friedrichs operator $H_\mu(p) = H_0(p) + \mu \Phi^* \Phi$ on $L^2$ and
  its integral action on $L^1$.
* `Papers.arxiv_1412_0598.Hypothesis1`: the standing real-analyticity and unique
  non-degenerate global maximum assumptions on $\varphi$ and $w$.
* `Papers.arxiv_1412_0598.spectralMin`, `Papers.arxiv_1412_0598.spectralMax`,
  `Papers.arxiv_1412_0598.omegaComplex`, `Papers.arxiv_1412_0598.fredholmDet`,
  `Papers.arxiv_1412_0598.thresholdOmega`, `Papers.arxiv_1412_0598.thresholdFredholmDet`,
  `Papers.arxiv_1412_0598.couplingThreshold`: spectral edges $m(p), M(p)$, Cauchy-type
  integral $\Omega(p; z)$, Fredholm determinant $\Delta(\mu, p; z)$, boundary value $\Omega(p)$,
  and coupling constant threshold $\mu(p)$.
* `Papers.arxiv_1412_0598.IsRegularThreshold`,
  `Papers.arxiv_1412_0598.IsL2RegularThreshold`,
  `Papers.arxiv_1412_0598.IsResonanceState`, `Papers.arxiv_1412_0598.IsEnergyResonance`,
  `Papers.arxiv_1412_0598.eigenfunctionProfile`,
  `Papers.arxiv_1412_0598.thresholdStateProfile`: threshold regularity predicates, energy
  resonances, and explicit eigenfunction and resonance profiles.

## Source correspondence

* `arXiv:1412.0598v1`, `LDD_JMAA.tex`, Section 1 (Eq. (1.1), Hypothesis 1.1,
  Definitions 1.2–1.3) and Section 2 (Eqs. (2.1)–(2.3), Eq. (2.12), Eq. (2.17)).

## Formalization notes

Definition 1.2 in `LDD_JMAA.tex` writes $f \in L^2(\mathbb{T}^3)$ in place of
$f \in L^1(\mathbb{T}^3)$ when defining a regular threshold point; both the literal $L^2$
predicate (`IsL2RegularThreshold`) and the $L^1$ regularity predicate (`IsRegularThreshold`,
neither eigenvalue nor resonance) are defined here. See `Papers/arxiv_1412_0598/README.md`
(`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_1412_0598

open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ContDiff Manifold ENNReal InnerProductSpace

/-- Positive-period fact `0 < 2π` equipping `AddCircle (2 * Real.pi)` with its Haar measure,
metric, and real-analytic manifold structure. -/
scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

/-- The three-dimensional torus $\mathbb{T}^3 = (\mathbb{R}/2\pi\mathbb{Z})^3$. -/
abbrev Torus3 : Type :=
  Fin 3 → AddCircle (2 * Real.pi)

/-- The product model with corners on $\mathbb{T}^3$, making `Torus3` a boundaryless
real-analytic manifold modelled on `Fin 3 → ℝ`. -/
abbrev torusModel : ModelWithCorners ℝ (Fin 3 → ℝ) (ModelPi fun _ : Fin 3 ↦ ℝ) :=
  ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)

/-- The complex Hilbert space $L^2(\mathbb{T}^3)$ with respect to the Haar/Lebesgue volume
measure on $\mathbb{T}^3$. -/
abbrev TorusL2 : Type :=
  Lp ℂ 2 (volume : Measure Torus3)

/-- The complex Banach space $L^1(\mathbb{T}^3)$ with respect to the Haar/Lebesgue volume
measure on $\mathbb{T}^3$. -/
abbrev TorusL1 : Type :=
  Lp ℂ 1 (volume : Measure Torus3)

/-- The covering quotient map `(Fin 3 → ℝ) → Torus3` sending coordinates modulo $2\pi$. -/
def torusCover (t : Fin 3 → ℝ) : Torus3 :=
  fun i ↦ (t i : AddCircle (2 * Real.pi))

theorem torusCover_def :
    torusCover = fun (t : Fin 3 → ℝ) (i : Fin 3) ↦ (t i : AddCircle (2 * Real.pi)) := by
  rfl

@[simp]
theorem torusCover_apply (t : Fin 3 → ℝ) (i : Fin 3) :
    torusCover t i = (t i : AddCircle (2 * Real.pi)) := by
  rfl

@[simp]
theorem torusCover_zero : torusCover 0 = 0 := by
  ext i
  simp [torusCover]

/-- The covering map `torusCover` is smooth/real-analytic of every order `n : ℕ∞ω`. -/
theorem contMDiff_torusCover (n : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) torusModel n torusCover := by
  rw [contMDiff_pi_iff]
  intro i
  exact (AddCircle.contMDiff_coe (2 * Real.pi) n).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contMDiff

/-- The dispersion slice $w_p(q) := w(p, q)$ on $\mathbb{T}^3$ for fixed quasi-momentum
$p \in \mathbb{T}^3$. -/
def dispersionSlice (w : Torus3 × Torus3 → ℝ) (p : Torus3) : Torus3 → ℝ :=
  fun q ↦ w (p, q)

theorem dispersionSlice_def (w : Torus3 × Torus3 → ℝ) (p : Torus3) :
    dispersionSlice w p = fun q ↦ w (p, q) := by
  rfl

@[simp]
theorem dispersionSlice_apply (w : Torus3 × Torus3 → ℝ) (p q : Torus3) :
    dispersionSlice w p q = w (p, q) := by
  rfl

private lemma memLp_ofReal_top_of_continuous {g : Torus3 → ℝ} (hg : Continuous g) :
    MemLp (fun q ↦ (g q : ℂ)) ∞ (volume : Measure Torus3) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  refine memLp_top_of_bound (Complex.continuous_ofReal.comp hg).aestronglyMeasurable C ?_
  exact Filter.Eventually.of_forall fun q ↦ by simpa using hC q (mem_univ q)

private lemma memLp_ofReal_two_of_continuous {g : Torus3 → ℝ} (hg : Continuous g) :
    MemLp (fun q ↦ (g q : ℂ)) 2 (volume : Measure Torus3) :=
  (memLp_ofReal_top_of_continuous hg).mono_exponent le_top

/-- The $L^\infty(\mathbb{T}^3)$ symbol associated to $q \mapsto (w(p, q) : \mathbb{C})$ when
essentially bounded, and $0$ otherwise. -/
def dispersionSymbol (w : Torus3 × Torus3 → ℝ) (p : Torus3) :
    Lp ℂ ∞ (volume : Measure Torus3) := by
  classical
  exact if hw : MemLp (fun q ↦ (w (p, q) : ℂ)) ∞ (volume : Measure Torus3) then
    hw.toLp (fun q ↦ (w (p, q) : ℂ))
  else 0

/-- When $q \mapsto w(p, q)$ is continuous on $\mathbb{T}^3$, `dispersionSymbol w p` agrees
almost everywhere with $q \mapsto (w(p, q) : \mathbb{C})$. -/
theorem dispersionSymbol_coeFn_of_continuous {w : Torus3 × Torus3 → ℝ} {p : Torus3}
    (hw : Continuous (dispersionSlice w p)) :
    (dispersionSymbol w p : Torus3 → ℂ) =ᵐ[volume] fun q ↦ (w (p, q) : ℂ) := by
  have hm : MemLp (fun q ↦ (w (p, q) : ℂ)) ∞ (volume : Measure Torus3) :=
    memLp_ofReal_top_of_continuous hw
  simp only [dispersionSymbol, hm, ↓reduceDIte]
  exact hm.coeFn_toLp

/-- The unperturbed multiplication operator $H_0(p) : L^2(\mathbb{T}^3) \to L^2(\mathbb{T}^3)$
acting by $(H_0(p) f)(q) = w_p(q) f(q)$ (Eq. (1.1), label: `h0`). -/
def freeOperator (w : Torus3 × Torus3 → ℝ) (p : Torus3) : TorusL2 →L[ℂ] TorusL2 :=
  Lp.multiplicationOperator (dispersionSymbol w p)

theorem freeOperator_def (w : Torus3 × Torus3 → ℝ) (p : Torus3) :
    freeOperator w p = Lp.multiplicationOperator (dispersionSymbol w p) := by
  rfl

/-- Almost-everywhere evaluation of $(H_0(p) f)(q) = w(p, q) f(q)$ for continuous $w_p$
(Eq. (1.1), label: `h0`). -/
theorem freeOperator_ae_of_continuous {w : Torus3 × Torus3 → ℝ} {p : Torus3}
    (hw : Continuous (dispersionSlice w p)) (f : TorusL2) :
    (freeOperator w p f : Torus3 → ℂ) =ᵐ[volume] fun q ↦ (w (p, q) : ℂ) * f q := by
  filter_upwards [Lp.multiplicationOperator_ae (dispersionSymbol w p) f,
    dispersionSymbol_coeFn_of_continuous hw] with q hmul hsym
  rw [freeOperator_def]
  simpa [smul_eq_mul, hsym] using hmul

/-- The $L^2(\mathbb{T}^3)$ vector representing the real-valued form factor $\varphi$, or $0$ if
not square-integrable. -/
def formFactorL2 (φ : Torus3 → ℝ) : TorusL2 := by
  classical
  exact if hφ : MemLp (fun q ↦ (φ q : ℂ)) 2 (volume : Measure Torus3) then
    hφ.toLp (fun q ↦ (φ q : ℂ))
  else 0

/-- Almost-everywhere evaluation of `formFactorL2 φ` for continuous $\varphi$. -/
theorem formFactorL2_coeFn_of_continuous {φ : Torus3 → ℝ} (hφ : Continuous φ) :
    (formFactorL2 φ : Torus3 → ℂ) =ᵐ[volume] fun q ↦ (φ q : ℂ) := by
  have hm : MemLp (fun q ↦ (φ q : ℂ)) 2 (volume : Measure Torus3) :=
    memLp_ofReal_two_of_continuous hφ
  simp only [formFactorL2, hm, ↓reduceDIte]
  exact hm.coeFn_toLp

/-- The bounded linear functional $\Phi : L^2(\mathbb{T}^3) \to \mathbb{C}$ given by inner
product against $\varphi$. -/
def rankOneFunctional (φ : Torus3 → ℝ) : TorusL2 →L[ℂ] ℂ :=
  innerSL ℂ (formFactorL2 φ)

theorem rankOneFunctional_def (φ : Torus3 → ℝ) :
    rankOneFunctional φ = innerSL ℂ (formFactorL2 φ) := by
  rfl

@[simp]
theorem rankOneFunctional_apply (φ : Torus3 → ℝ) (f : TorusL2) :
    rankOneFunctional φ f = ⟪formFactorL2 φ, f⟫_ℂ := by
  rfl

/-- Integral formula $\Phi f = \int_{\mathbb{T}^3} \varphi(t) f(t) \, dt$ for continuous real
$\varphi$. -/
theorem rankOneFunctional_eq_integral_of_continuous {φ : Torus3 → ℝ} (hφ : Continuous φ)
    (f : TorusL2) :
    rankOneFunctional φ f = ∫ t : Torus3, (φ t : ℂ) * f t := by
  rw [rankOneFunctional_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [formFactorL2_coeFn_of_continuous hφ] with t ht
  simp [ht, RCLike.inner_apply, mul_comm]

/-- The Hilbert-space adjoint $\Phi^* : \mathbb{C} \to L^2(\mathbb{T}^3)$ of $\Phi$. -/
def rankOneAdjoint (φ : Torus3 → ℝ) : ℂ →L[ℂ] TorusL2 :=
  ContinuousLinearMap.adjoint (rankOneFunctional φ)

theorem rankOneAdjoint_def (φ : Torus3 → ℝ) :
    rankOneAdjoint φ = ContinuousLinearMap.adjoint (rankOneFunctional φ) := by
  rfl

/-- Action $\Phi^*(g_0) = g_0 \cdot \varphi$ in $L^2(\mathbb{T}^3)$. -/
@[simp]
theorem rankOneAdjoint_apply (φ : Torus3 → ℝ) (g₀ : ℂ) :
    rankOneAdjoint φ g₀ = g₀ • formFactorL2 φ := by
  rw [rankOneAdjoint_def, rankOneFunctional_def, adjoint_innerSL_apply, toSpanSingleton_apply]

/-- Adjoint duality $\langle \Phi f, g_0 \rangle_{\mathbb{C}} = \langle f, \Phi^* g_0 \rangle$
for all $f \in L^2(\mathbb{T}^3)$ and $g_0 \in \mathbb{C}$. -/
theorem inner_rankOneFunctional_eq (φ : Torus3 → ℝ) (f : TorusL2) (g₀ : ℂ) :
    ⟪rankOneFunctional φ f, g₀⟫_ℂ = ⟪f, rankOneAdjoint φ g₀⟫_ℂ := by
  rw [rankOneAdjoint_def, adjoint_inner_right]

/-- The rank-one positive perturbation operator $V = \Phi^* \Phi$ on $L^2(\mathbb{T}^3)$. -/
def rankOnePerturbation (φ : Torus3 → ℝ) : TorusL2 →L[ℂ] TorusL2 :=
  (rankOneAdjoint φ).comp (rankOneFunctional φ)

theorem rankOnePerturbation_def (φ : Torus3 → ℝ) :
    rankOnePerturbation φ = (rankOneAdjoint φ).comp (rankOneFunctional φ) := by
  rfl

@[simp]
theorem rankOnePerturbation_apply (φ : Torus3 → ℝ) (f : TorusL2) :
    rankOnePerturbation φ f = (rankOneFunctional φ f) • formFactorL2 φ := by
  simp [rankOnePerturbation_def]

/-- The family of Generalized Friedrichs operators $H_\mu(p) = H_0(p) + \mu \Phi^* \Phi$ acting
in $L^2(\mathbb{T}^3)$. -/
def friedrichsOperator (φ : Torus3 → ℝ) (w : Torus3 × Torus3 → ℝ) (μ : ℝ) (p : Torus3) :
    TorusL2 →L[ℂ] TorusL2 :=
  freeOperator w p + (μ : ℂ) • rankOnePerturbation φ

theorem friedrichsOperator_def (φ : Torus3 → ℝ) (w : Torus3 × Torus3 → ℝ) (μ : ℝ)
    (p : Torus3) :
    friedrichsOperator φ w μ p = freeOperator w p + (μ : ℂ) • rankOnePerturbation φ := by
  rfl

@[simp]
theorem friedrichsOperator_apply (φ : Torus3 → ℝ) (w : Torus3 × Torus3 → ℝ) (μ : ℝ)
    (p : Torus3) (f : TorusL2) :
    friedrichsOperator φ w μ p f =
      freeOperator w p f + ((μ : ℂ) * rankOneFunctional φ f) • formFactorL2 φ := by
  rw [friedrichsOperator_def, add_apply, smul_apply, rankOnePerturbation_apply, smul_smul]

/-- Pointwise a.e. action $(H_\mu(p) f)(q) = w(p, q) f(q) + \mu \varphi(q) \int \varphi(t) f(t) dt$
for continuous $\varphi$ and $w_p$. -/
theorem friedrichsOperator_ae_of_continuous {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p : Torus3} (hφ : Continuous φ) (hw : Continuous (dispersionSlice w p)) (μ : ℝ)
    (f : TorusL2) :
    (friedrichsOperator φ w μ p f : Torus3 → ℂ) =ᵐ[volume] fun q ↦
      (w (p, q) : ℂ) * f q +
        (μ : ℂ) * (φ q : ℂ) * (∫ t : Torus3, (φ t : ℂ) * f t) := by
  filter_upwards [Lp.coeFn_add (freeOperator w p f)
      (((μ : ℂ) * rankOneFunctional φ f) • formFactorL2 φ),
    freeOperator_ae_of_continuous hw f,
    Lp.coeFn_smul ((μ : ℂ) * rankOneFunctional φ f) (formFactorL2 φ),
    formFactorL2_coeFn_of_continuous hφ] with q hadd hfree hsmul hφq
  rw [friedrichsOperator_apply, hadd, Pi.add_apply, hfree, hsmul, Pi.smul_apply, hφq,
    smul_eq_mul, rankOneFunctional_eq_integral_of_continuous hφ f]
  ring

/-- Canonical continuous linear inclusion $L^2(\mathbb{T}^3) \hookrightarrow L^1(\mathbb{T}^3)$
on the finite-measure torus $\mathbb{T}^3$. -/
def torusL2ToL1 : TorusL2 →L[ℂ] TorusL1 := by
  refine LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).mono_exponent one_le_two).toLp f
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [((Lp.memLp (f + g)).mono_exponent one_le_two).coeFn_toLp,
          Lp.coeFn_add (((Lp.memLp f).mono_exponent one_le_two).toLp f)
            (((Lp.memLp g).mono_exponent one_le_two).toLp g),
          ((Lp.memLp f).mono_exponent one_le_two).coeFn_toLp,
          ((Lp.memLp g).mono_exponent one_le_two).coeFn_toLp,
          Lp.coeFn_add f g] with q hfg hadd hf hg hfg2
        rw [hfg, hadd, Pi.add_apply, hf, hg, hfg2, Pi.add_apply]
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [((Lp.memLp (c • f)).mono_exponent one_le_two).coeFn_toLp,
          Lp.coeFn_smul c (((Lp.memLp f).mono_exponent one_le_two).toLp f),
          ((Lp.memLp f).mono_exponent one_le_two).coeFn_toLp,
          Lp.coeFn_smul c f] with q hcf hsmul hf hcf2
        rw [RingHom.id_apply, hcf, hsmul, Pi.smul_apply, hf, hcf2, Pi.smul_apply] }
    ((volume (univ : Set Torus3)).toReal ^ ((2 : ℝ)⁻¹))
    (fun f ↦ ?_)
  have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := (volume : Measure Torus3))
    one_le_two (Lp.aestronglyMeasurable f)
  rw [Lp.norm_def, Lp.norm_def]
  have hcongr : eLpNorm (((Lp.memLp f).mono_exponent one_le_two).toLp f) 1 volume =
      eLpNorm f 1 volume :=
    eLpNorm_congr_ae ((Lp.memLp f).mono_exponent one_le_two).coeFn_toLp
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [hcongr]
  have hfin : eLpNorm f 2 volume ≠ ⊤ := Lp.eLpNorm_ne_top f
  have hvol : volume (univ : Set Torus3) ≠ ⊤ := measure_ne_top volume univ
  have hexp : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (2 : ℝ)⁻¹ := by norm_num
  rw [hexp] at hle
  have hrpow : (volume (univ : Set Torus3)) ^ ((2 : ℝ)⁻¹) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hvol
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin hrpow) hle
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at htoReal
  linarith [mul_comm (eLpNorm f 2 volume).toReal ((volume (univ : Set Torus3)).toReal ^ (2 : ℝ)⁻¹)]

/-- `torusL2ToL1 f` agrees almost everywhere with `f`. -/
theorem torusL2ToL1_coeFn (f : TorusL2) :
    (torusL2ToL1 f : Torus3 → ℂ) =ᵐ[volume] (f : Torus3 → ℂ) :=
  ((Lp.memLp f).mono_exponent one_le_two).coeFn_toLp

/-- The canonical inclusion $L^2(\mathbb{T}^3) \hookrightarrow L^1(\mathbb{T}^3)$ is injective. -/
theorem torusL2ToL1_injective : Function.Injective torusL2ToL1 := by
  intro f g hfg
  have hae : (torusL2ToL1 f : Torus3 → ℂ) =ᵐ[volume] (torusL2ToL1 g : Torus3 → ℂ) := by
    rw [hfg]
  exact Lp.ext ((torusL2ToL1_coeFn f).symm.trans (hae.trans (torusL2ToL1_coeFn g)))

/-- The $L^1(\mathbb{T}^3)$ vector representing the real-valued form factor $\varphi$, or $0$ if
not integrable. -/
def formFactorL1 (φ : Torus3 → ℝ) : TorusL1 := by
  classical
  exact if hφ : MemLp (fun q ↦ (φ q : ℂ)) 1 (volume : Measure Torus3) then
    hφ.toLp (fun q ↦ (φ q : ℂ))
  else 0

/-- Almost-everywhere evaluation of `formFactorL1 φ` for continuous $\varphi$. -/
theorem formFactorL1_coeFn_of_continuous {φ : Torus3 → ℝ} (hφ : Continuous φ) :
    (formFactorL1 φ : Torus3 → ℂ) =ᵐ[volume] fun q ↦ (φ q : ℂ) := by
  have hm : MemLp (fun q ↦ (φ q : ℂ)) 1 (volume : Measure Torus3) :=
    (memLp_ofReal_top_of_continuous hφ).mono_exponent le_top
  simp only [formFactorL1, hm, ↓reduceDIte]
  exact hm.coeFn_toLp

/-- Action of the Generalized Friedrichs expression
$(H_\mu^{(1)}(p) f)(q) = w(p, q) f(q) + \mu \varphi(q) \int_{\mathbb{T}^3} \varphi(t) f(t) \, dt$
on $f \in L^1(\mathbb{T}^3)$. -/
def friedrichsActionL1 (φ : Torus3 → ℝ) (w : Torus3 × Torus3 → ℝ) (μ : ℝ) (p : Torus3)
    (f : TorusL1) : TorusL1 := by
  classical
  exact if h : MemLp (fun q ↦ (w (p, q) : ℂ) * f q) 1 (volume : Measure Torus3) then
    h.toLp (fun q ↦ (w (p, q) : ℂ) * f q) +
      ((μ : ℂ) * ∫ t : Torus3, (φ t : ℂ) * f t) • formFactorL1 φ
  else 0

/-- Pointwise a.e. evaluation of `friedrichsActionL1` for continuous $\varphi$ and $w_p$. -/
theorem friedrichsActionL1_ae_of_continuous {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p : Torus3} (hφ : Continuous φ) (hw : Continuous (dispersionSlice w p)) (μ : ℝ)
    (f : TorusL1) :
    (friedrichsActionL1 φ w μ p f : Torus3 → ℂ) =ᵐ[volume] fun q ↦
      (w (p, q) : ℂ) * f q +
        (μ : ℂ) * (φ q : ℂ) * (∫ t : Torus3, (φ t : ℂ) * f t) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  have hwf : MemLp (fun q ↦ (w (p, q) : ℂ) * f q) 1 (volume : Measure Torus3) := by
    rw [memLp_one_iff_integrable]
    exact ((Lp.memLp f).integrable le_rfl).bdd_mul
      (Complex.continuous_ofReal.comp hw).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q ↦ by simpa using hC q (mem_univ q))
  simp only [friedrichsActionL1, hwf, ↓reduceDIte]
  filter_upwards [Lp.coeFn_add (hwf.toLp (fun q ↦ (w (p, q) : ℂ) * f q))
      (((μ : ℂ) * ∫ t : Torus3, (φ t : ℂ) * f t) • formFactorL1 φ),
    hwf.coeFn_toLp,
    Lp.coeFn_smul ((μ : ℂ) * ∫ t : Torus3, (φ t : ℂ) * f t) (formFactorL1 φ),
    formFactorL1_coeFn_of_continuous hφ] with q hadd hmul hsmul hφq
  rw [hadd, Pi.add_apply, hmul, hsmul, Pi.smul_apply, hφq, smul_eq_mul]
  ring

/-- The $L^1$ Friedrichs action extends the $L^2$ Friedrichs operator via `torusL2ToL1`. -/
theorem torusL2ToL1_friedrichsOperator_of_continuous {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p : Torus3} (hφ : Continuous φ) (hw : Continuous (dispersionSlice w p)) (μ : ℝ)
    (f : TorusL2) :
    torusL2ToL1 (friedrichsOperator φ w μ p f) =
      friedrichsActionL1 φ w μ p (torusL2ToL1 f) := by
  apply Lp.ext
  have hint : (∫ t : Torus3, (φ t : ℂ) * (torusL2ToL1 f) t) =
      ∫ t : Torus3, (φ t : ℂ) * f t := by
    refine integral_congr_ae ?_
    filter_upwards [torusL2ToL1_coeFn f] with t ht
    rw [ht]
  filter_upwards [torusL2ToL1_coeFn (friedrichsOperator φ w μ p f),
    friedrichsOperator_ae_of_continuous hφ hw μ f,
    friedrichsActionL1_ae_of_continuous hφ hw μ (torusL2ToL1 f),
    torusL2ToL1_coeFn f] with q h1 h2 h3 h4
  rw [h1, h2, h3, h4, hint]

/-- **Hypothesis 1.1** (label: `Hyp1`):
(i) $\varphi$ is a nontrivial real-analytic function on $\mathbb{T}^3$;
(ii) $w$ is a real-analytic function on $\mathbb{T}^3 \times \mathbb{T}^3$ having a unique
non-degenerate global maximum at $(p_0, q_0) \in \mathbb{T}^3 \times \mathbb{T}^3$. -/
def Hypothesis1 (φ : Torus3 → ℝ) (w : Torus3 × Torus3 → ℝ) (p₀ q₀ : Torus3) : Prop :=
  ContMDiff torusModel 𝓘(ℝ) ω φ ∧
    (∃ q : Torus3, φ q ≠ 0) ∧
    ContMDiff (torusModel.prod torusModel) 𝓘(ℝ) ω w ∧
    (∀ pq : Torus3 × Torus3, pq ≠ (p₀, q₀) → w pq < w (p₀, q₀)) ∧
    TauCeti.IsManifoldNondegenerateCriticalPoint (torusModel.prod torusModel) w (p₀, q₀)

theorem hypothesis1_def (φ : Torus3 → ℝ) (w : Torus3 × Torus3 → ℝ) (p₀ q₀ : Torus3) :
    Hypothesis1 φ w p₀ q₀ =
      (ContMDiff torusModel 𝓘(ℝ) ω φ ∧
        (∃ q : Torus3, φ q ≠ 0) ∧
        ContMDiff (torusModel.prod torusModel) 𝓘(ℝ) ω w ∧
        (∀ pq : Torus3 × Torus3, pq ≠ (p₀, q₀) → w pq < w (p₀, q₀)) ∧
        TauCeti.IsManifoldNondegenerateCriticalPoint (torusModel.prod torusModel) w (p₀, q₀)) := by
  rfl

@[simp]
theorem hypothesis1_iff {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ} {p₀ q₀ : Torus3} :
    Hypothesis1 φ w p₀ q₀ ↔
      ContMDiff torusModel 𝓘(ℝ) ω φ ∧
        (∃ q : Torus3, φ q ≠ 0) ∧
        ContMDiff (torusModel.prod torusModel) 𝓘(ℝ) ω w ∧
        (∀ pq : Torus3 × Torus3, pq ≠ (p₀, q₀) → w pq < w (p₀, q₀)) ∧
        TauCeti.IsManifoldNondegenerateCriticalPoint (torusModel.prod torusModel) w (p₀, q₀) := by
  rfl

/-- Lower spectral edge $m(p) = \min_{q \in \mathbb{T}^3} w_p(q)$. -/
def spectralMin (w : Torus3 × Torus3 → ℝ) (p : Torus3) : ℝ :=
  sInf (Set.range (dispersionSlice w p))

theorem spectralMin_def (w : Torus3 × Torus3 → ℝ) (p : Torus3) :
    spectralMin w p = sInf (Set.range (dispersionSlice w p)) := by
  rfl

/-- Upper spectral edge (threshold) $M(p) = \max_{q \in \mathbb{T}^3} w_p(q)$. -/
def spectralMax (w : Torus3 × Torus3 → ℝ) (p : Torus3) : ℝ :=
  sSup (Set.range (dispersionSlice w p))

theorem spectralMax_def (w : Torus3 × Torus3 → ℝ) (p : Torus3) :
    spectralMax w p = sSup (Set.range (dispersionSlice w p)) := by
  rfl

/-- For continuous $w_p$ on the compact torus $\mathbb{T}^3$, $m(p) \le w(p, q) \le M(p)$ for
all $q \in \mathbb{T}^3$, and both extrema are attained. -/
theorem spectralMin_le_and_le_spectralMax_of_continuous {w : Torus3 × Torus3 → ℝ} {p : Torus3}
    (hw : Continuous (dispersionSlice w p)) :
    (∃ qMin : Torus3, w (p, qMin) = spectralMin w p) ∧
      (∃ qMax : Torus3, w (p, qMax) = spectralMax w p) ∧
      ∀ q : Torus3, spectralMin w p ≤ w (p, q) ∧ w (p, q) ≤ spectralMax w p := by
  have hK : IsCompact (Set.range (dispersionSlice w p)) := isCompact_range hw
  have hne : (Set.range (dispersionSlice w p)).Nonempty := range_nonempty _
  obtain ⟨qMin, hqMin⟩ := hK.sInf_mem hne
  obtain ⟨qMax, hqMax⟩ := hK.sSup_mem hne
  refine ⟨⟨qMin, hqMin⟩, ⟨qMax, hqMax⟩, fun q ↦ ?_⟩
  exact ⟨csInf_le hK.bddBelow ⟨q, rfl⟩, le_csSup hK.bddAbove ⟨q, rfl⟩⟩

/-- Complex resolvent integral
$\Omega(p; z) = \int_{\mathbb{T}^3} \frac{\varphi^2(s)}{z - w_p(s)} \, ds$
(Eq. (2.2), label: `eq3.1`). -/
def omegaComplex (φ : Torus3 → ℝ) (w : Torus3 × Torus3 → ℝ) (p : Torus3) (z : ℂ) : ℂ :=
  ∫ s : Torus3, ((φ s : ℂ) ^ 2) / (z - (w (p, s) : ℂ))

theorem omegaComplex_def (φ : Torus3 → ℝ) (w : Torus3 × Torus3 → ℝ) (p : Torus3) (z : ℂ) :
    omegaComplex φ w p z = ∫ s : Torus3, ((φ s : ℂ) ^ 2) / (z - (w (p, s) : ℂ)) := by
  rfl

/-- Real resolvent integral $\Omega(p; x) = \int_{\mathbb{T}^3} \frac{\varphi^2(s)}{x - w_p(s)} ds$
for real $x$. -/
def omegaReal (φ : Torus3 → ℝ) (w : Torus3 × Torus3 → ℝ) (p : Torus3) (x : ℝ) : ℝ :=
  ∫ s : Torus3, (φ s) ^ 2 / (x - w (p, s))

theorem omegaReal_def (φ : Torus3 → ℝ) (w : Torus3 × Torus3 → ℝ) (p : Torus3) (x : ℝ) :
    omegaReal φ w p x = ∫ s : Torus3, (φ s) ^ 2 / (x - w (p, s)) := by
  rfl

@[simp]
theorem ofReal_omegaReal (φ : Torus3 → ℝ) (w : Torus3 × Torus3 → ℝ) (p : Torus3) (x : ℝ) :
    (omegaReal φ w p x : ℂ) = omegaComplex φ w p (x : ℂ) := by
  rw [omegaReal_def, omegaComplex_def]
  have h := (integral_ofReal (𝕜 := ℂ) (μ := (volume : Measure Torus3))
    (f := fun s : Torus3 ↦ (φ s) ^ 2 / (x - w (p, s)))).symm
  convert h using 2
  push_cast
  rfl

/-- Fredholm determinant $\Delta(\mu, p; z) = 1 - \mu \Omega(p; z)$
(Eq. (2.1), label: `Det.H.lamb`). -/
def fredholmDet (φ : Torus3 → ℝ) (w : Torus3 × Torus3 → ℝ) (μ : ℝ) (p : Torus3) (z : ℂ) : ℂ :=
  1 - (μ : ℂ) * omegaComplex φ w p z

theorem fredholmDet_def (φ : Torus3 → ℝ) (w : Torus3 × Torus3 → ℝ) (μ : ℝ) (p : Torus3)
    (z : ℂ) :
    fredholmDet φ w μ p z = 1 - (μ : ℂ) * omegaComplex φ w p z := by
  rfl

/-- Real Fredholm determinant $\Delta(\mu, p; x) = 1 - \mu \Omega(p; x)$ for real $x$. -/
def fredholmDetReal (φ : Torus3 → ℝ) (w : Torus3 × Torus3 → ℝ) (μ : ℝ) (p : Torus3)
    (x : ℝ) : ℝ :=
  1 - μ * omegaReal φ w p x

theorem fredholmDetReal_def (φ : Torus3 → ℝ) (w : Torus3 × Torus3 → ℝ) (μ : ℝ) (p : Torus3)
    (x : ℝ) :
    fredholmDetReal φ w μ p x = 1 - μ * omegaReal φ w p x := by
  rfl

@[simp]
theorem ofReal_fredholmDetReal (φ : Torus3 → ℝ) (w : Torus3 × Torus3 → ℝ) (μ : ℝ)
    (p : Torus3) (x : ℝ) :
    (fredholmDetReal φ w μ p x : ℂ) = fredholmDet φ w μ p (x : ℂ) := by
  simp [fredholmDetReal_def, fredholmDet_def]

/-- Boundary integral
$\Omega(p) = \Omega(p, M(p)) = \int_{\mathbb{T}^3} \frac{\varphi^2(s)}{M(p) - w_p(s)} \, ds$. -/
def thresholdOmega (φ : Torus3 → ℝ) (w : Torus3 × Torus3 → ℝ) (p : Torus3) : ℝ :=
  omegaReal φ w p (spectralMax w p)

theorem thresholdOmega_def (φ : Torus3 → ℝ) (w : Torus3 × Torus3 → ℝ) (p : Torus3) :
    thresholdOmega φ w p = ∫ s : Torus3, (φ s) ^ 2 / (spectralMax w p - w (p, s)) := by
  rfl

@[simp]
theorem omegaReal_spectralMax (φ : Torus3 → ℝ) (w : Torus3 × Torus3 → ℝ) (p : Torus3) :
    omegaReal φ w p (spectralMax w p) = thresholdOmega φ w p := by
  rfl

/-- Boundary Fredholm determinant $\Delta(\mu, p; M(p)) = 1 - \mu \Omega(p)$. -/
def thresholdFredholmDet (φ : Torus3 → ℝ) (w : Torus3 × Torus3 → ℝ) (μ : ℝ) (p : Torus3) :
    ℝ :=
  1 - μ * thresholdOmega φ w p

theorem thresholdFredholmDet_def (φ : Torus3 → ℝ) (w : Torus3 × Torus3 → ℝ) (μ : ℝ)
    (p : Torus3) :
    thresholdFredholmDet φ w μ p = 1 - μ * thresholdOmega φ w p := by
  rfl

@[simp]
theorem fredholmDetReal_spectralMax (φ : Torus3 → ℝ) (w : Torus3 × Torus3 → ℝ) (μ : ℝ)
    (p : Torus3) :
    fredholmDetReal φ w μ p (spectralMax w p) = thresholdFredholmDet φ w μ p := by
  rfl

/-- Coupling constant threshold $\mu(p) = (\Omega(p))^{-1}$ satisfying
$\frac{1}{\mu(p)} = \int_{\mathbb{T}^3} \frac{\varphi^2(s)}{M(p) - w_p(s)} ds$. -/
def couplingThreshold (φ : Torus3 → ℝ) (w : Torus3 × Torus3 → ℝ) (p : Torus3) : ℝ :=
  (thresholdOmega φ w p)⁻¹

theorem couplingThreshold_def (φ : Torus3 → ℝ) (w : Torus3 × Torus3 → ℝ) (p : Torus3) :
    couplingThreshold φ w p = (thresholdOmega φ w p)⁻¹ := by
  rfl

/-- Literal $L^2$ threshold triviality predicate from **Definition 1.2** (label: `defregular`):
every $f \in L^2(\mathbb{T}^3)$ satisfying $H_\mu(p) f = M(p) f$ is zero. -/
def IsL2RegularThreshold (φ : Torus3 → ℝ) (w : Torus3 × Torus3 → ℝ) (μ : ℝ) (p : Torus3) :
    Prop :=
  ∀ f : TorusL2, friedrichsOperator φ w μ p f = (spectralMax w p : ℂ) • f → f = 0

@[simp]
theorem isL2RegularThreshold_iff {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ} {μ : ℝ}
    {p : Torus3} :
    IsL2RegularThreshold φ w μ p ↔
      ∀ f : TorusL2, friedrichsOperator φ w μ p f = (spectralMax w p : ℂ) • f → f = 0 := by
  rfl

/-- Threshold regularity predicate in $L^1(\mathbb{T}^3)$ (repaired **Definition 1.2**,
label: `defregular`, excluding both threshold eigenvalues and threshold resonances): every
$f \in L^1(\mathbb{T}^3)$ satisfying $H_\mu(p) f = M(p) f$ is zero. -/
def IsRegularThreshold (φ : Torus3 → ℝ) (w : Torus3 × Torus3 → ℝ) (μ : ℝ) (p : Torus3) :
    Prop :=
  ∀ f : TorusL1, friedrichsActionL1 φ w μ p f = (spectralMax w p : ℂ) • f → f = 0

@[simp]
theorem isRegularThreshold_iff {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ} {μ : ℝ}
    {p : Torus3} :
    IsRegularThreshold φ w μ p ↔
      ∀ f : TorusL1, friedrichsActionL1 φ w μ p f = (spectralMax w p : ℂ) • f → f = 0 := by
  rfl

/-- Predicate that $f \in L^1(\mathbb{T}^3) \setminus L^2(\mathbb{T}^3)$ is a resonance state of
$H_\mu(p)$ at the threshold $z = M(p)$ (**Definition 1.3**, label: `defvirtual`). -/
def IsResonanceState (φ : Torus3 → ℝ) (w : Torus3 × Torus3 → ℝ) (μ : ℝ) (p : Torus3)
    (f : TorusL1) : Prop :=
  f ≠ 0 ∧ ¬ MemLp f 2 (volume : Measure Torus3) ∧
    friedrichsActionL1 φ w μ p f = (spectralMax w p : ℂ) • f

@[simp]
theorem isResonanceState_iff {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ} {μ : ℝ} {p : Torus3}
    {f : TorusL1} :
    IsResonanceState φ w μ p f ↔
      f ≠ 0 ∧ ¬ MemLp f 2 (volume : Measure Torus3) ∧
        friedrichsActionL1 φ w μ p f = (spectralMax w p : ℂ) • f := by
  rfl

/-- Predicate that the threshold $z = M(p)$ is an $M(p)$ energy resonance (virtual level) of
$H_\mu(p)$ (**Definition 1.3**, label: `defvirtual`). -/
def IsEnergyResonance (φ : Torus3 → ℝ) (w : Torus3 × Torus3 → ℝ) (μ : ℝ) (p : Torus3) :
    Prop :=
  ∃ f : TorusL1, IsResonanceState φ w μ p f

@[simp]
theorem isEnergyResonance_iff {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ} {μ : ℝ}
    {p : Torus3} :
    IsEnergyResonance φ w μ p ↔ ∃ f : TorusL1, IsResonanceState φ w μ p f := by
  rfl

/-- Explicit eigenfunction profile $\Psi(\mu; p, q, z) = \frac{C \mu \varphi(q)}{z - w_p(q)}$
outside the essential spectrum (Eq. (2.3), label: `f`). -/
def eigenfunctionProfile (φ : Torus3 → ℝ) (w : Torus3 × Torus3 → ℝ) (μ : ℝ) (p : Torus3)
    (z C : ℂ) (q : Torus3) : ℂ :=
  (C * (μ : ℂ) * (φ q : ℂ)) / (z - (w (p, q) : ℂ))

theorem eigenfunctionProfile_def (φ : Torus3 → ℝ) (w : Torus3 × Torus3 → ℝ) (μ : ℝ)
    (p : Torus3) (z C : ℂ) :
    eigenfunctionProfile φ w μ p z C =
      fun q ↦ (C * (μ : ℂ) * (φ q : ℂ)) / (z - (w (p, q) : ℂ)) := by
  rfl

@[simp]
theorem eigenfunctionProfile_apply (φ : Torus3 → ℝ) (w : Torus3 × Torus3 → ℝ) (μ : ℝ)
    (p : Torus3) (z C : ℂ) (q : Torus3) :
    eigenfunctionProfile φ w μ p z C q = (C * (μ : ℂ) * (φ q : ℂ)) / (z - (w (p, q) : ℂ)) := by
  rfl

/-- Explicit threshold state profile $f(q) = \frac{C \mu(p) \varphi(q)}{M(p) - w_p(q)}$ at
$z = M(p)$ (Eq. (1.2) label: `kkk`, Eq. (2.12) label: `ressolution`,
Eq. (2.17) label: `eigsolution`). -/
def thresholdStateProfile (φ : Torus3 → ℝ) (w : Torus3 × Torus3 → ℝ) (p : Torus3) (C : ℂ)
    (q : Torus3) : ℂ :=
  (C * (couplingThreshold φ w p : ℂ) * (φ q : ℂ)) /
    ((spectralMax w p : ℂ) - (w (p, q) : ℂ))

theorem thresholdStateProfile_def (φ : Torus3 → ℝ) (w : Torus3 × Torus3 → ℝ) (p : Torus3)
    (C : ℂ) :
    thresholdStateProfile φ w p C = fun q ↦
      (C * (couplingThreshold φ w p : ℂ) * (φ q : ℂ)) /
        ((spectralMax w p : ℂ) - (w (p, q) : ℂ)) := by
  rfl

@[simp]
theorem thresholdStateProfile_apply (φ : Torus3 → ℝ) (w : Torus3 × Torus3 → ℝ) (p : Torus3)
    (C : ℂ) (q : Torus3) :
    thresholdStateProfile φ w p C q =
      (C * (couplingThreshold φ w p : ℂ) * (φ q : ℂ)) /
        ((spectralMax w p : ℂ) - (w (p, q) : ℂ)) := by
  rfl

end Papers.arxiv_1412_0598

end
