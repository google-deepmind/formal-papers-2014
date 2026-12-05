module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kirac, "On the Riesz Basisness
   of Systems Composed of Root Functions of Periodic Boundary Value Problems", arXiv:1407.0216,
   https://arxiv.org/abs/1407.0216. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.LinearAlgebra.LinearPMap.Shift

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Function.Lp.Star
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Nonself-Adjoint Periodic and Antiperiodic Sturm–Liouville Operators: Core Definitions

Foundational spaces, trigonometric Hilbert bases, oscillatory Fourier moduli, asymptotic
equivalence predicates, and the unbounded Carathéodory Sturm–Liouville (Hill) differential
operators on $L^2([0, 1]; \mathbb{C})$ for Alp Arslan Kıraç, *On the Riesz Basisness of Systems
Composed of Root Functions of Periodic Boundary Value Problems* (`arXiv:1407.0216v1`,
https://arxiv.org/abs/1407.0216).

## Main declarations

* `SturmLiouville.HillSpace`, `SturmLiouville.unitAddCircleL2Equiv`: the ambient Hilbert space
  $L^2([0, 1]; \mathbb{C})$ and its canonical linear isometric equivalence with
  $L^2(\mathbb{R}/\mathbb{Z}; \mathbb{C})$.
* `SturmLiouville.hillModeFun`, `SturmLiouville.hillMode`, `SturmLiouville.hillModeBasis`:
  the exponential modes $e_{k,\nu}(x) = \exp(i (2k + \nu) \pi x)$ for parity $\nu \in \mathbb{N}$
  and frequency $k \in \mathbb{Z}$, together with their `HilbertBasis` structure and Parseval
  identity `SturmLiouville.hasSum_sq_inner_hillMode`.
* `SturmLiouville.hillBilinear`: the symmetric non-Hermitian $L^2([0, 1])$ pairing
  $\int_0^1 f(x) g(x)\,dx$, its Cauchy–Schwarz estimate, and its mode pairing table.
* `SturmLiouville.potentialFourierCoeff`, `SturmLiouville.potentialFourierSup`,
  `SturmLiouville.oscillatoryIntegral`, `SturmLiouville.oscillatoryModulus`,
  `SturmLiouville.periodicRho`, `SturmLiouville.antiperiodicRho`: potential Fourier coefficients
  $q_m$, uniform coefficient bound $M = \sup_{m \in \mathbb{Z}} |q_m|$, indefinite oscillatory
  integrals, and the uniform oscillatory moduli $\rho(m)$ for periodic and antiperiodic problems.
* `SturmLiouville.AsympSim`, `SturmLiouville.AsympSimOn`: two-sided asymptotic equivalence
  $a_m \sim b_m$ globally and restricted to index subsets.
* `SturmLiouville.IsHillCaratheodoryPair`, `SturmLiouville.hillOperator`,
  `SturmLiouville.periodicHillOperator`, `SturmLiouville.antiperiodicHillOperator`,
  `SturmLiouville.hillRep`, `SturmLiouville.hillDerivRep`: the genuine unbounded Sturm–Liouville
  differential operator $L y = -y'' + q y$ on Carathéodory $W^{2,1}$-type domains with multiplier
  boundary conditions $y(1) = \varepsilon y(0)$, $y'(1) = \varepsilon y'(0)$, together with its
  unperturbed eigenmodes, Fourier integration-by-parts identity
  `SturmLiouville.inner_hillMode_hillOperator_apply`, scalar potential shift
  `SturmLiouville.hillOperator_add_const`, and symmetric Lagrange Green identity
  `SturmLiouville.hillBilinear_hillOperator_eq`.

## Source correspondence

* Eqs. (1), (2), (3) (lines 101–113): `SturmLiouville.HillSpace`,
  `SturmLiouville.IsHillCaratheodoryPair`, `SturmLiouville.hillOperator`,
  `SturmLiouville.periodicHillOperator`, `SturmLiouville.antiperiodicHillOperator`,
  `SturmLiouville.hillRep`, `SturmLiouville.hillDerivRep`.
* Potential Fourier coefficients, mean-zero shift, and two-sided asymptotic equivalence
  (lines 133–138, 241): `SturmLiouville.potentialFourierCoeff`,
  `SturmLiouville.potentialFourierSup`, `SturmLiouville.hillOperator_add_const`,
  `SturmLiouville.AsympSim`, `SturmLiouville.AsympSimOn`.
* Unperturbed Fourier basis, Fourier Sturm–Liouville pairing Eq. (12), Parseval expansion
  Eqs. (28)–(29), and non-Hermitian pairing (lines 201–205, 225–229, 321–331, 527–531):
  `SturmLiouville.hillModeFun`, `SturmLiouville.hillMode`, `SturmLiouville.hillModeBasis`,
  `SturmLiouville.hasSum_sq_inner_hillMode`, `SturmLiouville.inner_hillMode_hillOperator_apply`,
  `SturmLiouville.hillBilinear`, `SturmLiouville.hillBilinear_hillOperator_eq`.
* Uniform oscillatory modulus Eq. (30) and antiperiodic counterpart (lines 333–335, 541):
  `SturmLiouville.oscillatoryIntegral`, `SturmLiouville.oscillatoryModulus`,
  `SturmLiouville.periodicRho`, `SturmLiouville.antiperiodicRho`.
-/

public section

noncomputable section

namespace Papers.arxiv_1407_0216.SturmLiouville

open Complex Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Real Topology

/-! ### Ambient Hilbert space $L^2([0, 1]; \mathbb{C})$ and exponential modes -/

/-- The Hilbert space $L^2([0, 1]; \mathbb{C})$ with respect to Lebesgue measure restricted to
$[0, 1]$. -/
abbrev HillSpace : Type :=
  MeasureTheory.Lp ℂ 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))

private lemma unitAddCircle_volume_eq_haar :
    (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

private lemma measurePreserving_mk_hill :
    MeasurePreserving ((↑) : ℝ → UnitAddCircle)
      (volume.restrict (Icc (0 : ℝ) 1)) (AddCircle.haarAddCircle : Measure UnitAddCircle) := by
  have h := UnitAddCircle.measurePreserving_mk 0
  rwa [zero_add, restrict_Ioc_eq_restrict_Icc, unitAddCircle_volume_eq_haar] at h

private lemma measurePreserving_equivIoc_hill :
    MeasurePreserving (fun θ : UnitAddCircle ↦ (AddCircle.equivIoc (1 : ℝ) 0 θ : ℝ))
      (AddCircle.haarAddCircle : Measure UnitAddCircle) (volume.restrict (Icc (0 : ℝ) 1)) := by
  have h := (measurePreserving_subtype_coe measurableSet_Ioc).comp
    (AddCircle.measurePreserving_equivIoc (1 : ℝ) (a := 0))
  have hvol : volume.restrict (Ioc (0 : ℝ) (0 + 1)) = volume.restrict (Icc (0 : ℝ) 1) := by
    rw [zero_add, restrict_Ioc_eq_restrict_Icc]
  rwa [hvol, unitAddCircle_volume_eq_haar] at h

private lemma mk_comp_equivIoc_ae :
    (((↑) : ℝ → UnitAddCircle) ∘ fun θ : UnitAddCircle ↦ (AddCircle.equivIoc (1 : ℝ) 0 θ : ℝ)) =ᵐ[
      (AddCircle.haarAddCircle : Measure UnitAddCircle)] id :=
  Eventually.of_forall fun θ ↦ AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := 0) (y := θ)

/-- Canonical linear isometric equivalence between $L^2(\mathbb{R}/\mathbb{Z}; \mathbb{C})$ and
`HillSpace`, induced by pulling back along $\mathbb{R} \to \mathbb{R}/\mathbb{Z}$. -/
def unitAddCircleL2Equiv :
    MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle : MeasureTheory.Measure UnitAddCircle) ≃ₗᵢ[ℂ]
      HillSpace :=
  MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv ℂ
    measurePreserving_mk_hill measurePreserving_equivIoc_hill mk_comp_equivIoc_ae

/-- Almost-everywhere evaluation of `unitAddCircleL2Equiv` via
$\mathbb{R} \to \mathbb{R}/\mathbb{Z}$. -/
theorem coeFn_unitAddCircleL2Equiv
    (F : MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle : MeasureTheory.Measure UnitAddCircle)) :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)),
      unitAddCircleL2Equiv F x = F (x : UnitAddCircle) :=
  MeasureTheory.Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
    measurePreserving_mk_hill measurePreserving_equivIoc_hill mk_comp_equivIoc_ae F

/-- Almost-everywhere evaluation of `unitAddCircleL2Equiv.symm` via $(0, 1]$ representatives. -/
theorem coeFn_unitAddCircleL2Equiv_symm (f : HillSpace) :
    ∀ᵐ θ ∂(AddCircle.haarAddCircle : MeasureTheory.Measure UnitAddCircle),
      unitAddCircleL2Equiv.symm f θ = f (AddCircle.equivIoc (1 : ℝ) 0 θ : ℝ) :=
  MeasureTheory.Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℂ
    measurePreserving_mk_hill measurePreserving_equivIoc_hill mk_comp_equivIoc_ae f

private lemma norm_exp_I_real_mul (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I r

private lemma hasDerivAt_cexp_const_mul (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) (c * Complex.exp (c * (x : ℂ))) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
  rw [mul_comm c (Complex.exp (c * (x : ℂ)))]
  exact hlin.cexp

/-- The complex exponential mode $x \mapsto \exp(i (2k + \nu) \pi x)$ for parity
$\nu \in \mathbb{N}$ and frequency $k \in \mathbb{Z}$. -/
def hillModeFun (ν : ℕ) (k : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2 * k + (ν : ℤ) : ℤ) : ℂ) * Real.pi * x)

theorem hillModeFun_def (ν : ℕ) (k : ℤ) (x : ℝ) :
    hillModeFun ν k x = Complex.exp (Complex.I * ((2 * k + (ν : ℤ) : ℤ) : ℂ) * Real.pi * x) := by
  rfl

/-- Every mode `hillModeFun ν k` has pointwise modulus $1$ on $\mathbb{R}$. -/
@[simp, grind =]
theorem norm_hillModeFun (ν : ℕ) (k : ℤ) (x : ℝ) : ‖hillModeFun ν k x‖ = 1 := by
  rw [hillModeFun_def]
  have h : Complex.I * ((2 * k + (ν : ℤ) : ℤ) : ℂ) * Real.pi * x =
      Complex.I * ((((2 * k + (ν : ℤ) : ℤ) : ℝ) * Real.pi * x : ℝ) : ℂ) := by push_cast; ring
  rw [h]
  exact norm_exp_I_real_mul _

@[simp, grind =]
theorem hillModeFun_zero_eval (ν : ℕ) (k : ℤ) : hillModeFun ν k 0 = 1 := by
  simp [hillModeFun_def]

/-- At $x = 1$, `hillModeFun ν k` evaluates to $(-1)^\nu$. -/
@[simp, grind =]
theorem hillModeFun_one_eval (ν : ℕ) (k : ℤ) : hillModeFun ν k 1 = (-1 : ℂ) ^ ν := by
  rw [hillModeFun_def, Complex.ofReal_one, mul_one]
  have h : Complex.I * ((2 * k + (ν : ℤ) : ℤ) : ℂ) * Real.pi =
      (k : ℂ) * (2 * Real.pi * Complex.I) + (ν : ℂ) * (Real.pi * Complex.I) := by push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_nat_mul,
    Complex.exp_pi_mul_I]

/-- Continuity of `hillModeFun ν k` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_hillModeFun (ν : ℕ) (k : ℤ) : Continuous (hillModeFun ν k) := by
  unfold hillModeFun
  have hcoe : Continuous (fun x : ℝ ↦ (x : ℂ)) := Complex.continuous_ofReal
  fun_prop

/-- Pointwise complex derivative of `hillModeFun ν k` on $\mathbb{R}$. -/
theorem hasDerivAt_hillModeFun (ν : ℕ) (k : ℤ) (x : ℝ) :
    HasDerivAt (hillModeFun ν k)
      (Complex.I * ((2 * k + (ν : ℤ) : ℤ) : ℂ) * Real.pi * hillModeFun ν k x) x :=
  hasDerivAt_cexp_const_mul (Complex.I * ((2 * k + (ν : ℤ) : ℤ) : ℂ) * Real.pi) x

/-- Square-integrability of `hillModeFun ν k` on $[0, 1]$. -/
theorem memLp_hillModeFun (ν : ℕ) (k : ℤ) :
    MeasureTheory.MemLp (hillModeFun ν k) 2
      (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  MemLp.of_bound (continuous_hillModeFun ν k).aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ (norm_hillModeFun ν k x).le)

/-- The $L^2([0, 1]; \mathbb{C})$ element represented by `hillModeFun ν k`. -/
def hillMode (ν : ℕ) (k : ℤ) : HillSpace :=
  (memLp_hillModeFun ν k).toLp (hillModeFun ν k)

theorem hillMode_def (ν : ℕ) (k : ℤ) :
    hillMode ν k = (memLp_hillModeFun ν k).toLp (hillModeFun ν k) := by rfl

/-- Almost-everywhere representative formula for `hillMode`. -/
theorem coeFn_hillMode (ν : ℕ) (k : ℤ) :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)),
      hillMode ν k x = hillModeFun ν k x :=
  (memLp_hillModeFun ν k).coeFn_toLp

private def phaseTwistFun (s : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (s : ℂ) * Real.pi * x)

private lemma continuous_phaseTwistFun (s : ℤ) : Continuous (phaseTwistFun s) := by
  unfold phaseTwistFun
  have hcoe : Continuous (fun x : ℝ ↦ (x : ℂ)) := Complex.continuous_ofReal
  fun_prop

private lemma norm_phaseTwistFun (s : ℤ) (x : ℝ) : ‖phaseTwistFun s x‖ = 1 := by
  unfold phaseTwistFun
  have h : Complex.I * (s : ℂ) * Real.pi * x =
      Complex.I * (((s : ℝ) * Real.pi * x : ℝ) : ℂ) := by push_cast; ring
  rw [h]
  exact norm_exp_I_real_mul _

private lemma phaseTwistFun_mul_neg (s : ℤ) (x : ℝ) :
    phaseTwistFun s x * phaseTwistFun (-s) x = 1 := by
  unfold phaseTwistFun
  rw [← Complex.exp_add]
  have h : Complex.I * (s : ℂ) * Real.pi * x + Complex.I * ((-s : ℤ) : ℂ) * Real.pi * x = 0 := by
    push_cast; ring
  rw [h, Complex.exp_zero]

private lemma memLp_phaseTwist_mul (s : ℤ) (f : HillSpace) :
    MemLp (fun x ↦ phaseTwistFun s x * f x) 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
  (Lp.memLp f).of_le_mul (c := 1)
    ((continuous_phaseTwistFun s).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun x ↦ by simp [norm_phaseTwistFun])

private def phaseTwistLinearMap (s : ℤ) : HillSpace →ₗ[ℂ] HillSpace where
  toFun f := (memLp_phaseTwist_mul s f).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_add f g] with x hx
    rw [hx, Pi.add_apply, Pi.add_apply, mul_add]
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_smul c f] with x hx
    rw [hx, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

private lemma coeFn_phaseTwistLinearMap (s : ℤ) (f : HillSpace) :
    ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)),
      phaseTwistLinearMap s f x = phaseTwistFun s x * f x :=
  (memLp_phaseTwist_mul s f).coeFn_toLp

private def phaseTwistEquiv (ν : ℕ) : HillSpace ≃ₗᵢ[ℂ] HillSpace where
  toLinearEquiv :=
    { toLinearMap := phaseTwistLinearMap (ν : ℤ)
      invFun := phaseTwistLinearMap (-(ν : ℤ))
      left_inv f := Lp.ext <| by
        filter_upwards [coeFn_phaseTwistLinearMap (-(ν : ℤ)) (phaseTwistLinearMap (ν : ℤ) f),
          coeFn_phaseTwistLinearMap (ν : ℤ) f] with x h₁ h₂
        change phaseTwistLinearMap (-(ν : ℤ)) (phaseTwistLinearMap (ν : ℤ) f) x = f x
        rw [h₁, h₂, ← mul_assoc, mul_comm (phaseTwistFun (-(ν : ℤ)) x),
          phaseTwistFun_mul_neg, one_mul]
      right_inv f := Lp.ext <| by
        filter_upwards [coeFn_phaseTwistLinearMap (ν : ℤ) (phaseTwistLinearMap (-(ν : ℤ)) f),
          coeFn_phaseTwistLinearMap (-(ν : ℤ)) f] with x h₁ h₂
        change phaseTwistLinearMap (ν : ℤ) (phaseTwistLinearMap (-(ν : ℤ)) f) x = f x
        rw [h₁, h₂, ← mul_assoc, phaseTwistFun_mul_neg, one_mul] }
  norm_map' f := by
    have hae : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)),
        ‖phaseTwistLinearMap (ν : ℤ) f x‖ = ‖f x‖ := by
      filter_upwards [coeFn_phaseTwistLinearMap (ν : ℤ) f] with x hx
      rw [hx, norm_mul, norm_phaseTwistFun, one_mul]
    exact le_antisymm (Lp.norm_le_norm_of_ae_le (hae.mono fun _ h ↦ h.le))
      (Lp.norm_le_norm_of_ae_le (hae.mono fun _ h ↦ h.ge))

/-- The orthonormal Hilbert basis $\{e_{k,\nu}\}_{k \in \mathbb{Z}}$ of `HillSpace` with
$e_{k,\nu}(x) = \exp(i (2k + \nu) \pi x)$, transported from `fourierBasis` on `UnitAddCircle`. -/
def hillModeBasis (ν : ℕ) : HilbertBasis ℤ ℂ HillSpace :=
  ((fourierBasis (T := (1 : ℝ))).mapₗᵢ unitAddCircleL2Equiv).mapₗᵢ (phaseTwistEquiv ν)

@[simp, grind =]
theorem hillModeBasis_apply (ν : ℕ) (k : ℤ) : hillModeBasis ν k = hillMode ν k := by
  rw [hillModeBasis, HilbertBasis.mapₗᵢ_apply, HilbertBasis.mapₗᵢ_apply, coe_fourierBasis]
  refine Lp.ext ?_
  have hfour_circle :
      (fourierLp (T := (1 : ℝ)) 2 k : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle]
        (fourier (T := (1 : ℝ)) k : UnitAddCircle → ℂ) :=
    coeFn_fourierLp (T := (1 : ℝ)) 2 k
  have hfour := measurePreserving_mk_hill.quasiMeasurePreserving.ae_eq_comp hfour_circle
  filter_upwards [coeFn_phaseTwistLinearMap (ν : ℤ)
      (unitAddCircleL2Equiv (fourierLp (T := (1 : ℝ)) 2 k)),
    coeFn_unitAddCircleL2Equiv (fourierLp (T := (1 : ℝ)) 2 k),
    hfour, coeFn_hillMode ν k] with x h₁ h₂ h₃ h₄
  change phaseTwistLinearMap (ν : ℤ)
    (unitAddCircleL2Equiv (fourierLp (T := (1 : ℝ)) 2 k)) x = hillMode ν k x
  change fourierLp (T := (1 : ℝ)) 2 k (x : UnitAddCircle) =
    fourier (T := (1 : ℝ)) k (x : UnitAddCircle) at h₃
  rw [h₁, h₂, h₃, h₄, fourier_coe_apply, phaseTwistFun, hillModeFun_def, ← Complex.exp_add]
  congr 1; push_cast; ring

@[simp, grind =]
theorem norm_hillMode (ν : ℕ) (k : ℤ) : ‖hillMode ν k‖ = 1 := by
  rw [← hillModeBasis_apply]
  exact (hillModeBasis ν).orthonormal.1 k

@[simp, grind =]
theorem hillModeBasis_repr_apply (ν : ℕ) (f : HillSpace) (k : ℤ) :
    (hillModeBasis ν).repr f k = ⟪hillMode ν k, f⟫_ℂ := by
  rw [HilbertBasis.repr_apply_apply, hillModeBasis_apply]

/-- Integral formula for the $L^2([0, 1]; \mathbb{C})$ inner product against `hillMode ν k`:
$\langle e_{k,\nu}, f \rangle = \int_0^1 f(x) \exp(-i (2k + \nu) \pi x)\,dx$. -/
theorem inner_hillMode_left (ν : ℕ) (k : ℤ) (f : HillSpace) :
    ⟪hillMode ν k, f⟫_ℂ =
      ∫ x in Set.Icc (0 : ℝ) 1,
        f x * Complex.exp (-Complex.I * ((2 * k + (ν : ℤ) : ℤ) : ℂ) * Real.pi * x) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_hillMode ν k] with x hx
  rw [hx, RCLike.inner_apply, hillModeFun_def, ← Complex.exp_conj]
  congr 2
  rw [map_mul, map_mul, map_mul, Complex.conj_I, map_intCast, Complex.conj_ofReal,
    Complex.conj_ofReal]

/-- Parseval's identity for the orthonormal basis `hillModeBasis ν` on $L^2([0, 1]; \mathbb{C})$:
$\sum_{k \in \mathbb{Z}} |\langle e_{k,\nu}, f \rangle|^2 = \|f\|_{L^2}^2$. -/
theorem hasSum_sq_inner_hillMode (ν : ℕ) (f : HillSpace) :
    HasSum (fun k : ℤ ↦ ‖⟪hillMode ν k, f⟫_ℂ‖ ^ 2) (‖f‖ ^ 2) := by
  simp_rw [← hillModeBasis_repr_apply]
  have hsum : HasSum (fun k : ℤ ↦ ‖(hillModeBasis ν).repr f k‖ ^ 2)
      (‖(hillModeBasis ν).repr f‖ ^ 2) := by
    apply_mod_cast lp.hasSum_norm ?_ ((hillModeBasis ν).repr f); simp
  rwa [LinearIsometryEquiv.norm_map] at hsum

/-! ### Non-Hermitian symmetric bilinear pairing on $L^2([0, 1]; \mathbb{C})$ -/

/-- The symmetric $\mathbb{C}$-bilinear pairing $(f, g) \mapsto \int_0^1 f(x) g(x)\,dx$ on
`HillSpace`, corresponding to the Hermitian inner product $(f, \overline{g})$. -/
def hillBilinear (f g : HillSpace) : ℂ :=
  ∫ x in Set.Icc (0 : ℝ) 1, f x * g x

theorem hillBilinear_def (f g : HillSpace) :
    hillBilinear f g = ∫ x in Set.Icc (0 : ℝ) 1, f x * g x := by rfl

/-- Representation of `hillBilinear` via the $L^2$ inner product and pointwise conjugation
`star`. -/
theorem hillBilinear_eq_inner_star_left (f g : HillSpace) :
    hillBilinear f g = ⟪star f, g⟫_ℂ := by
  rw [hillBilinear_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star f] with x hx
  rw [hx, Pi.star_apply, RCLike.inner_apply, RCLike.star_def, RingHomCompTriple.comp_apply,
    RingHom.id_apply, mul_comm]

/-- Symmetry of the bilinear pairing `hillBilinear`. -/
theorem hillBilinear_comm (f g : HillSpace) : hillBilinear f g = hillBilinear g f := by
  simp_rw [hillBilinear_def, mul_comm]

@[simp, grind =]
theorem hillBilinear_zero_left (g : HillSpace) : hillBilinear 0 g = 0 := by
  simp [hillBilinear_eq_inner_star_left]

@[simp, grind =]
theorem hillBilinear_zero_right (f : HillSpace) : hillBilinear f 0 = 0 := by
  simp [hillBilinear_eq_inner_star_left]

@[simp, grind =]
theorem hillBilinear_add_left (f₁ f₂ g : HillSpace) :
    hillBilinear (f₁ + f₂) g = hillBilinear f₁ g + hillBilinear f₂ g := by
  simp [hillBilinear_eq_inner_star_left, inner_add_left]

@[simp, grind =]
theorem hillBilinear_smul_left (c : ℂ) (f g : HillSpace) :
    hillBilinear (c • f) g = c * hillBilinear f g := by
  simp [hillBilinear_eq_inner_star_left, star_smul, inner_smul_left]

@[simp, grind =]
theorem hillBilinear_add_right (f g₁ g₂ : HillSpace) :
    hillBilinear f (g₁ + g₂) = hillBilinear f g₁ + hillBilinear f g₂ := by
  simp [hillBilinear_eq_inner_star_left, inner_add_right]

@[simp, grind =]
theorem hillBilinear_smul_right (c : ℂ) (f g : HillSpace) :
    hillBilinear f (c • g) = c * hillBilinear f g := by
  simp [hillBilinear_eq_inner_star_left, inner_smul_right]

@[simp, grind =]
theorem hillBilinear_neg_left (f g : HillSpace) : hillBilinear (-f) g = -hillBilinear f g := by
  simpa using hillBilinear_smul_left (-1) f g

@[simp, grind =]
theorem hillBilinear_neg_right (f g : HillSpace) : hillBilinear f (-g) = -hillBilinear f g := by
  simpa using hillBilinear_smul_right (-1) f g

@[simp, grind =]
theorem hillBilinear_sub_left (f₁ f₂ g : HillSpace) :
    hillBilinear (f₁ - f₂) g = hillBilinear f₁ g - hillBilinear f₂ g := by
  rw [sub_eq_add_neg, hillBilinear_add_left, hillBilinear_neg_left, sub_eq_add_neg]

@[simp, grind =]
theorem hillBilinear_sub_right (f g₁ g₂ : HillSpace) :
    hillBilinear f (g₁ - g₂) = hillBilinear f g₁ - hillBilinear f g₂ := by
  rw [sub_eq_add_neg, hillBilinear_add_right, hillBilinear_neg_right, sub_eq_add_neg]

/-- Cauchy–Schwarz inequality for `hillBilinear`:
$|\int_0^1 f(x) g(x)\,dx| \le \|f\|_{L^2} \|g\|_{L^2}$. -/
theorem norm_hillBilinear_le (f g : HillSpace) : ‖hillBilinear f g‖ ≤ ‖f‖ * ‖g‖ := by
  rw [hillBilinear_eq_inner_star_left]
  simpa only [norm_star] using norm_inner_le_norm (star f) g

/-- Evaluation of `hillBilinear` on pairs of exponential modes `hillMode ν k` and `hillMode ν l`. -/
@[simp, grind =]
theorem hillBilinear_hillMode (ν : ℕ) (k l : ℤ) :
    hillBilinear (hillMode ν k) (hillMode ν l) =
      if (2 * k + (ν : ℤ)) + (2 * l + (ν : ℤ)) = 0 then 1 else 0 := by
  have heq : hillBilinear (hillMode ν k) (hillMode ν l) =
      ⟪hillMode 0 0, hillMode 0 (k + l + (ν : ℤ))⟫_ℂ := by
    rw [hillBilinear_def, inner_hillMode_left]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_hillMode ν k, coeFn_hillMode ν l,
      coeFn_hillMode 0 (k + l + (ν : ℤ))] with x hk hl hkl
    rw [hk, hl, hkl, hillModeFun_def, hillModeFun_def, hillModeFun_def, ← Complex.exp_add]
    have hexp0 : Complex.exp (-Complex.I * ((2 * (0 : ℤ) + ((0 : ℕ) : ℤ) : ℤ) : ℂ) *
        Real.pi * x) = 1 := by simp
    rw [hexp0, mul_one]; congr 1; push_cast; ring
  rw [heq, ← hillModeBasis_apply 0 0, ← hillModeBasis_apply 0 (k + l + (ν : ℤ)),
    orthonormal_iff_ite.mp (hillModeBasis 0).orthonormal]
  have hiff : ((0 : ℤ) = k + l + (ν : ℤ)) ↔ (2 * k + (ν : ℤ)) + (2 * l + (ν : ℤ)) = 0 := by omega
  simp [hiff]

/-! ### Potential Fourier coefficients, uniform oscillatory modulus $\rho$, and `AsympSim` -/

/-- The $m$-th Fourier coefficient $q_m = \int_0^1 q(x) e^{-i 2 m \pi x}\,dx$ of a potential
$q : \mathbb{R} \to \mathbb{C}$ on $[0, 1]$. -/
def potentialFourierCoeff (q : ℝ → ℂ) (m : ℤ) : ℂ :=
  fourierCoeffOn zero_lt_one q m

theorem potentialFourierCoeff_def (q : ℝ → ℂ) (m : ℤ) :
    potentialFourierCoeff q m = fourierCoeffOn zero_lt_one q m := by rfl

/-- Interval-integral representation of `potentialFourierCoeff`. -/
theorem potentialFourierCoeff_eq_intervalIntegral (q : ℝ → ℂ) (m : ℤ) :
    potentialFourierCoeff q m =
      ∫ x in (0 : ℝ)..1, q x * Complex.exp (-Complex.I * 2 * (m : ℂ) * Real.pi * x) := by
  rw [potentialFourierCoeff_def, fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul, smul_eq_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [fourier_coe_apply, mul_comm]; congr 2; push_cast; ring

/-- Set-integral representation of `potentialFourierCoeff` over $[0, 1]$. -/
theorem potentialFourierCoeff_eq_setIntegral (q : ℝ → ℂ) (m : ℤ) :
    potentialFourierCoeff q m =
      ∫ x in Set.Icc (0 : ℝ) 1, q x * Complex.exp (-Complex.I * 2 * (m : ℂ) * Real.pi * x) := by
  rw [potentialFourierCoeff_eq_intervalIntegral, intervalIntegral.integral_of_le zero_le_one,
    restrict_Ioc_eq_restrict_Icc]

@[simp, grind =]
theorem potentialFourierCoeff_zero (m : ℤ) : potentialFourierCoeff 0 m = 0 := by
  simp [potentialFourierCoeff_eq_setIntegral]

private lemma intervalIntegrable_zero_one_of_integrableOn {E : Type*} [NormedAddCommGroup E]
    {q : ℝ → E} (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume) : IntervalIntegrable q volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact hq.mono_set Ioc_subset_Icc_self

/-- Additivity of `potentialFourierCoeff` for potentials integrable on $[0, 1]$. -/
theorem potentialFourierCoeff_add {p q : ℝ → ℂ}
    (hp : IntegrableOn p (Set.Icc (0 : ℝ) 1) volume)
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) (m : ℤ) :
    potentialFourierCoeff (fun x ↦ p x + q x) m =
      potentialFourierCoeff p m + potentialFourierCoeff q m :=
  TauCeti.fourierCoeffOn_add zero_lt_one (intervalIntegrable_zero_one_of_integrableOn hp)
    (intervalIntegrable_zero_one_of_integrableOn hq) m

/-- Subtractivity of `potentialFourierCoeff` for potentials integrable on $[0, 1]$. -/
theorem potentialFourierCoeff_sub {p q : ℝ → ℂ}
    (hp : IntegrableOn p (Set.Icc (0 : ℝ) 1) volume)
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) (m : ℤ) :
    potentialFourierCoeff (fun x ↦ p x - q x) m =
      potentialFourierCoeff p m - potentialFourierCoeff q m :=
  TauCeti.fourierCoeffOn_sub zero_lt_one (intervalIntegrable_zero_one_of_integrableOn hp)
    (intervalIntegrable_zero_one_of_integrableOn hq) m

/-- Scalar homogeneity of `potentialFourierCoeff`. -/
theorem potentialFourierCoeff_const_mul (c : ℂ) (q : ℝ → ℂ) (m : ℤ) :
    potentialFourierCoeff (fun x ↦ c * q x) m = c * potentialFourierCoeff q m :=
  fourierCoeffOn.const_mul q c m zero_lt_one

@[simp, grind =]
theorem potentialFourierCoeff_smul (c : ℂ) (q : ℝ → ℂ) (m : ℤ) :
    potentialFourierCoeff (c • q) m = c * potentialFourierCoeff q m :=
  fourierCoeffOn.const_smul q c m zero_lt_one

@[simp, grind =]
theorem potentialFourierCoeff_neg (q : ℝ → ℂ) (m : ℤ) :
    potentialFourierCoeff (-q) m = -potentialFourierCoeff q m := by
  simpa using potentialFourierCoeff_smul (-1) q m

private lemma norm_exp_two_pi_int_mul (n : ℤ) (x : ℝ) :
    ‖Complex.exp (Complex.I * 2 * (n : ℂ) * Real.pi * x)‖ = 1 := by
  have h : Complex.I * 2 * (n : ℂ) * Real.pi * x =
      Complex.I * ((2 * (n : ℝ) * Real.pi * x : ℝ) : ℂ) := by push_cast; ring
  rw [h]
  exact norm_exp_I_real_mul _

/-- Every Fourier coefficient $q_m$ of $q \in L^1([0, 1])$ is bounded in modulus by
$\|q\|_{L^1([0, 1])}$. -/
theorem norm_potentialFourierCoeff_le_l1 {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) (m : ℤ) :
    ‖potentialFourierCoeff q m‖ ≤ ∫ x in Set.Icc (0 : ℝ) 1, ‖q x‖ := by
  rw [potentialFourierCoeff_eq_setIntegral]
  refine norm_integral_le_of_norm_le hq.norm (Eventually.of_forall fun x ↦ ?_)
  have hexp : -Complex.I * 2 * (m : ℂ) * Real.pi * x =
      Complex.I * 2 * ((-m : ℤ) : ℂ) * Real.pi * x := by push_cast; ring
  rw [norm_mul, hexp, norm_exp_two_pi_int_mul, mul_one]

/-- The uniform supremum $M = \sup_{m \in \mathbb{Z}} |q_m|$ of the Fourier coefficients of $q$. -/
def potentialFourierSup (q : ℝ → ℂ) : ℝ :=
  sSup (Set.range fun m : ℤ ↦ ‖potentialFourierCoeff q m‖)

theorem potentialFourierSup_def (q : ℝ → ℂ) :
    potentialFourierSup q = sSup (Set.range fun m : ℤ ↦ ‖potentialFourierCoeff q m‖) := by rfl

/-- Nonnegativity of `potentialFourierSup`. -/
theorem potentialFourierSup_nonneg (q : ℝ → ℂ) : 0 ≤ potentialFourierSup q := by
  rw [potentialFourierSup_def]
  exact Real.sSup_nonneg (by rintro _ ⟨m, rfl⟩; exact norm_nonneg _)

/-- For $q \in L^1([0, 1])$, $\{|q_m|\}_{m \in \mathbb{Z}}$ is bounded above. -/
theorem bddAbove_range_norm_potentialFourierCoeff {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) :
    BddAbove (Set.range fun m : ℤ ↦ ‖potentialFourierCoeff q m‖) :=
  ⟨∫ x in Set.Icc (0 : ℝ) 1, ‖q x‖, by
    rintro _ ⟨m, rfl⟩; exact norm_potentialFourierCoeff_le_l1 hq m⟩

/-- Every Fourier coefficient $q_m$ of $q \in L^1([0, 1])$ satisfies $|q_m| \le M$. -/
theorem norm_potentialFourierCoeff_le_sup {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) (m : ℤ) :
    ‖potentialFourierCoeff q m‖ ≤ potentialFourierSup q :=
  le_csSup (bddAbove_range_norm_potentialFourierCoeff hq) ⟨m, rfl⟩

/-- The uniform Fourier coefficient bound $M = \sup_{m \in \mathbb{Z}} |q_m|$ is at most
$\|q\|_{L^1([0, 1])}$ for $q \in L^1([0, 1])$. -/
theorem potentialFourierSup_le_l1 {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) :
    potentialFourierSup q ≤ ∫ x in Set.Icc (0 : ℝ) 1, ‖q x‖ :=
  csSup_le (Set.range_nonempty _) (by
    rintro _ ⟨m, rfl⟩; exact norm_potentialFourierCoeff_le_l1 hq m)

/-- The indefinite oscillatory integral $\int_0^x q(t) e^{i 2 n \pi t}\,dt$ of $q$ at frequency
$n \in \mathbb{Z}$. -/
def oscillatoryIntegral (q : ℝ → ℂ) (n : ℤ) (x : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..x, q t * Complex.exp (Complex.I * 2 * (n : ℂ) * Real.pi * t)

theorem oscillatoryIntegral_def (q : ℝ → ℂ) (n : ℤ) (x : ℝ) :
    oscillatoryIntegral q n x =
      ∫ t in (0 : ℝ)..x, q t * Complex.exp (Complex.I * 2 * (n : ℂ) * Real.pi * t) := by rfl

@[simp, grind =]
theorem oscillatoryIntegral_zero_right (q : ℝ → ℂ) (n : ℤ) :
    oscillatoryIntegral q n 0 = 0 :=
  intervalIntegral.integral_same

/-- At $x = 1$ and frequency $-m$, `oscillatoryIntegral` equals `potentialFourierCoeff q m`. -/
theorem oscillatoryIntegral_one_eq_potentialFourierCoeff (q : ℝ → ℂ) (m : ℤ) :
    oscillatoryIntegral q (-m) 1 = potentialFourierCoeff q m := by
  rw [oscillatoryIntegral_def, potentialFourierCoeff_eq_intervalIntegral]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  congr 2; push_cast; ring

private lemma intervalIntegrable_oscillatoryIntegrand {q : ℝ → ℂ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume) (n : ℤ) :
    IntervalIntegrable (fun t ↦ q t * Complex.exp (Complex.I * 2 * (n : ℂ) * Real.pi * t))
      volume 0 1 := by
  have hcont : Continuous (fun t : ℝ ↦ Complex.exp (Complex.I * 2 * (n : ℂ) * Real.pi * t)) := by
    have hcoe : Continuous (fun t : ℝ ↦ (t : ℂ)) := Complex.continuous_ofReal
    fun_prop
  exact (intervalIntegrable_zero_one_of_integrableOn hq).mul_continuousOn hcont.continuousOn

/-- For $q \in L^1([0, 1])$, `oscillatoryIntegral q n` is absolutely continuous on $[0, 1]$. -/
theorem absolutelyContinuousOnInterval_oscillatoryIntegral {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) (n : ℤ) :
    AbsolutelyContinuousOnInterval (oscillatoryIntegral q n) 0 1 :=
  (intervalIntegrable_oscillatoryIntegrand hq n).absolutelyContinuousOnInterval_intervalIntegral'
    Set.left_mem_uIcc

/-- Almost-everywhere derivative of `oscillatoryIntegral q n` on $[0, 1]$ for
$q \in L^1([0, 1])$. -/
theorem ae_hasDerivAt_oscillatoryIntegral {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) (n : ℤ) :
    ∀ᵐ x, x ∈ Set.Icc (0 : ℝ) 1 →
      HasDerivAt (oscillatoryIntegral q n)
        (q x * Complex.exp (Complex.I * 2 * (n : ℂ) * Real.pi * x)) x := by
  filter_upwards [(intervalIntegrable_oscillatoryIntegrand hq n).ae_hasDerivAt_integral] with x hx
    hxIcc
  rw [uIcc_of_le zero_le_one] at hx
  exact hx hxIcc 0 (left_mem_Icc.mpr zero_le_one)

/-- For $q \in L^1([0, 1])$, `oscillatoryIntegral q n` is continuous on $[0, 1]$. -/
theorem continuousOn_oscillatoryIntegral {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) (n : ℤ) :
    ContinuousOn (oscillatoryIntegral q n) (Set.Icc (0 : ℝ) 1) := by
  simpa only [uIcc_of_le zero_le_one] using
    (absolutelyContinuousOnInterval_oscillatoryIntegral hq n).continuousOn

/-- Compactness of the image of $[0, 1]$ under $x \mapsto |\int_0^x q(t) e^{i 2 n \pi t}\,dt|$. -/
theorem isCompact_image_norm_oscillatoryIntegral {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) (n : ℤ) :
    IsCompact ((fun x ↦ ‖oscillatoryIntegral q n x‖) '' Set.Icc (0 : ℝ) 1) :=
  isCompact_Icc.image_of_continuousOn
    (continuous_norm.comp_continuousOn (continuousOn_oscillatoryIntegral hq n))

/-- Boundedness above of $\{|\int_0^x q(t) e^{i 2 n \pi t}\,dt| : x \in [0, 1]\}$. -/
theorem bddAbove_image_norm_oscillatoryIntegral {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) (n : ℤ) :
    BddAbove ((fun x ↦ ‖oscillatoryIntegral q n x‖) '' Set.Icc (0 : ℝ) 1) :=
  (isCompact_image_norm_oscillatoryIntegral hq n).bddAbove

/-- Uniform oscillatory modulus at frequency $K \in \mathbb{N}$:
$\max\{\sup_{0 \le x \le 1} |\int_0^x q(t) e^{-i 2 K \pi t}\,dt|,
\sup_{0 \le x \le 1} |\int_0^x q(t) e^{i 2 K \pi t}\,dt|\}$. -/
def oscillatoryModulus (q : ℝ → ℂ) (K : ℕ) : ℝ :=
  max (sSup ((fun x ↦ ‖oscillatoryIntegral q (-(K : ℤ)) x‖) '' Set.Icc (0 : ℝ) 1))
    (sSup ((fun x ↦ ‖oscillatoryIntegral q (K : ℤ) x‖) '' Set.Icc (0 : ℝ) 1))

theorem oscillatoryModulus_def (q : ℝ → ℂ) (K : ℕ) :
    oscillatoryModulus q K =
      max (sSup ((fun x ↦ ‖oscillatoryIntegral q (-(K : ℤ)) x‖) '' Set.Icc (0 : ℝ) 1))
        (sSup ((fun x ↦ ‖oscillatoryIntegral q (K : ℤ) x‖) '' Set.Icc (0 : ℝ) 1)) := by rfl

/-- Periodic oscillatory modulus $\rho(m)$ at frequency $2m$. -/
def periodicRho (q : ℝ → ℂ) (m : ℕ) : ℝ := oscillatoryModulus q (2 * m)

theorem periodicRho_def (q : ℝ → ℂ) (m : ℕ) :
    periodicRho q m = oscillatoryModulus q (2 * m) := by rfl

/-- Antiperiodic oscillatory modulus $\rho(m)$ at odd frequency $2m + 1$. -/
def antiperiodicRho (q : ℝ → ℂ) (m : ℕ) : ℝ := oscillatoryModulus q (2 * m + 1)

theorem antiperiodicRho_def (q : ℝ → ℂ) (m : ℕ) :
    antiperiodicRho q m = oscillatoryModulus q (2 * m + 1) := by rfl

/-- Nonnegativity of `oscillatoryModulus`. -/
theorem oscillatoryModulus_nonneg (q : ℝ → ℂ) (K : ℕ) : 0 ≤ oscillatoryModulus q K := by
  rw [oscillatoryModulus_def]
  exact le_max_of_le_left (Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg _))

/-- Nonnegativity of `periodicRho`. -/
theorem periodicRho_nonneg (q : ℝ → ℂ) (m : ℕ) : 0 ≤ periodicRho q m :=
  oscillatoryModulus_nonneg q (2 * m)

/-- Nonnegativity of `antiperiodicRho`. -/
theorem antiperiodicRho_nonneg (q : ℝ → ℂ) (m : ℕ) : 0 ≤ antiperiodicRho q m :=
  oscillatoryModulus_nonneg q (2 * m + 1)

/-- Pointwise bound $|\int_0^x q(t) e^{-i 2 K \pi t}\,dt| \le \mathrm{oscillatoryModulus}(q, K)$
for $x \in [0, 1]$ and $q \in L^1([0, 1])$. -/
theorem norm_oscillatoryIntegral_neg_le_oscillatoryModulus {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) (K : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ‖oscillatoryIntegral q (-(K : ℤ)) x‖ ≤ oscillatoryModulus q K := by
  rw [oscillatoryModulus_def]
  exact (le_csSup (bddAbove_image_norm_oscillatoryIntegral hq (-(K : ℤ))) ⟨x, hx, rfl⟩).trans
    (le_max_left _ _)

/-- Pointwise bound $|\int_0^x q(t) e^{i 2 K \pi t}\,dt| \le \mathrm{oscillatoryModulus}(q, K)$
for $x \in [0, 1]$ and $q \in L^1([0, 1])$. -/
theorem norm_oscillatoryIntegral_pos_le_oscillatoryModulus {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) (K : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ‖oscillatoryIntegral q (K : ℤ) x‖ ≤ oscillatoryModulus q K := by
  rw [oscillatoryModulus_def]
  exact (le_csSup (bddAbove_image_norm_oscillatoryIntegral hq (K : ℤ)) ⟨x, hx, rfl⟩).trans
    (le_max_right _ _)

/-- Positive-frequency Fourier coefficient bound $|q_K| \le \mathrm{oscillatoryModulus}(q, K)$. -/
theorem norm_potentialFourierCoeff_le_oscillatoryModulus {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) (K : ℕ) :
    ‖potentialFourierCoeff q (K : ℤ)‖ ≤ oscillatoryModulus q K := by
  rw [← oscillatoryIntegral_one_eq_potentialFourierCoeff]
  exact norm_oscillatoryIntegral_neg_le_oscillatoryModulus hq K (right_mem_Icc.mpr zero_le_one)

/-- Negative-frequency Fourier coefficient bound
$|q_{-K}| \le \mathrm{oscillatoryModulus}(q, K)$. -/
theorem norm_potentialFourierCoeff_neg_le_oscillatoryModulus {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) (K : ℕ) :
    ‖potentialFourierCoeff q (-(K : ℤ))‖ ≤ oscillatoryModulus q K := by
  rw [← oscillatoryIntegral_one_eq_potentialFourierCoeff, neg_neg]
  exact norm_oscillatoryIntegral_pos_le_oscillatoryModulus hq K (right_mem_Icc.mpr zero_le_one)

private lemma sSup_oscillatoryIntegral_le_add_l1 {p q : ℝ → ℂ}
    (hp : IntegrableOn p (Icc (0 : ℝ) 1) volume)
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume) (n : ℤ) :
    sSup ((fun x ↦ ‖oscillatoryIntegral p n x‖) '' Icc (0 : ℝ) 1) ≤
      sSup ((fun x ↦ ‖oscillatoryIntegral q n x‖) '' Icc (0 : ℝ) 1) +
        ∫ t in Icc (0 : ℝ) 1, ‖p t - q t‖ := by
  refine csSup_le ((nonempty_Icc.mpr zero_le_one).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hsub_uIcc : uIcc 0 x ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right hx.2
  have hp_int := (intervalIntegrable_oscillatoryIntegrand hp n).mono_set hsub_uIcc
  have hq_int := (intervalIntegrable_oscillatoryIntegrand hq n).mono_set hsub_uIcc
  have hdiff : ‖oscillatoryIntegral p n x - oscillatoryIntegral q n x‖ ≤
      ∫ t in Icc (0 : ℝ) 1, ‖p t - q t‖ := by
    rw [oscillatoryIntegral_def, oscillatoryIntegral_def,
      ← intervalIntegral.integral_sub hp_int hq_int]
    have hnorm_eq : ∀ t : ℝ,
        ‖p t * Complex.exp (Complex.I * 2 * (n : ℂ) * Real.pi * t) -
          q t * Complex.exp (Complex.I * 2 * (n : ℂ) * Real.pi * t)‖ = ‖p t - q t‖ := fun t ↦ by
      rw [← sub_mul, norm_mul, norm_exp_two_pi_int_mul, mul_one]
    have hnorm_int : IntervalIntegrable (fun t ↦ ‖p t - q t‖) volume 0 1 :=
      intervalIntegrable_zero_one_of_integrableOn (Integrable.norm (hp.sub hq))
    calc
      ‖∫ t in (0 : ℝ)..x, (p t * Complex.exp (Complex.I * 2 * (n : ℂ) * Real.pi * t) -
          q t * Complex.exp (Complex.I * 2 * (n : ℂ) * Real.pi * t))‖
          ≤ ∫ t in (0 : ℝ)..x, ‖p t * Complex.exp (Complex.I * 2 * (n : ℂ) * Real.pi * t) -
              q t * Complex.exp (Complex.I * 2 * (n : ℂ) * Real.pi * t)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hx.1
      _ = ∫ t in (0 : ℝ)..x, ‖p t - q t‖ := by simp_rw [hnorm_eq]
      _ ≤ ∫ t in (0 : ℝ)..1, ‖p t - q t‖ :=
        intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
          (Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_int
      _ = ∫ t in Icc (0 : ℝ) 1, ‖p t - q t‖ := by
        rw [intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc]
  have hq_le : ‖oscillatoryIntegral q n x‖ ≤
      sSup ((fun y ↦ ‖oscillatoryIntegral q n y‖) '' Icc (0 : ℝ) 1) :=
    le_csSup (bddAbove_image_norm_oscillatoryIntegral hq n) ⟨x, hx, rfl⟩
  linarith [norm_sub_rev (oscillatoryIntegral q n x) (oscillatoryIntegral p n x),
    norm_sub_norm_le (oscillatoryIntegral p n x) (oscillatoryIntegral q n x)]

private lemma oscillatoryModulus_le_add_l1 {p q : ℝ → ℂ}
    (hp : IntegrableOn p (Icc (0 : ℝ) 1) volume)
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume) (K : ℕ) :
    oscillatoryModulus p K ≤ oscillatoryModulus q K + ∫ t in Icc (0 : ℝ) 1, ‖p t - q t‖ := by
  rw [oscillatoryModulus_def, oscillatoryModulus_def]
  refine max_le ?_ ?_
  · linarith [sSup_oscillatoryIntegral_le_add_l1 hp hq (-(K : ℤ)),
      le_max_left (sSup ((fun x ↦ ‖oscillatoryIntegral q (-(K : ℤ)) x‖) '' Icc (0 : ℝ) 1))
        (sSup ((fun x ↦ ‖oscillatoryIntegral q (K : ℤ) x‖) '' Icc (0 : ℝ) 1))]
  · linarith [sSup_oscillatoryIntegral_le_add_l1 hp hq (K : ℤ),
      le_max_right (sSup ((fun x ↦ ‖oscillatoryIntegral q (-(K : ℤ)) x‖) '' Icc (0 : ℝ) 1))
        (sSup ((fun x ↦ ‖oscillatoryIntegral q (K : ℤ) x‖) '' Icc (0 : ℝ) 1))]

/-- $L^1([0, 1])$ Lipschitz continuity of `oscillatoryModulus` in the potential:
$|\mathrm{oscillatoryModulus}(p, K) - \mathrm{oscillatoryModulus}(q, K)| \le \|p - q\|_{L^1}$. -/
theorem abs_oscillatoryModulus_sub_le {p q : ℝ → ℂ}
    (hp : IntegrableOn p (Set.Icc (0 : ℝ) 1) volume)
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) (K : ℕ) :
    |oscillatoryModulus p K - oscillatoryModulus q K| ≤
      ∫ x in Set.Icc (0 : ℝ) 1, ‖p x - q x‖ := by
  rw [abs_sub_le_iff]
  refine ⟨by linarith [oscillatoryModulus_le_add_l1 hp hq K], ?_⟩
  have hqp := oscillatoryModulus_le_add_l1 hq hp K
  have hsymm : (∫ t in Icc (0 : ℝ) 1, ‖q t - p t‖) = ∫ t in Icc (0 : ℝ) 1, ‖p t - q t‖ := by
    simp_rw [norm_sub_rev]
  linarith

/-- Upper bound $\mathrm{oscillatoryModulus}(q, K) \le \|q\|_{L^1([0, 1])}$ for
$q \in L^1([0, 1])$. -/
theorem oscillatoryModulus_le_l1 {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) (K : ℕ) :
    oscillatoryModulus q K ≤ ∫ x in Set.Icc (0 : ℝ) 1, ‖q x‖ := by
  have h0 : oscillatoryModulus (fun _ ↦ 0) K = 0 := by
    simp [oscillatoryModulus_def, oscillatoryIntegral_def]
  have h := abs_oscillatoryModulus_sub_le hq integrableOn_zero K
  rw [h0, sub_zero, abs_of_nonneg (oscillatoryModulus_nonneg q K)] at h
  simpa only [sub_zero] using h

/-- Two-sided asymptotic equivalence $a_m \sim b_m$ for complex sequences: there exist constants
$0 < c_1 < c_2$ such that $c_1 < |a_m / b_m| < c_2$ for all sufficiently large $m$. -/
def AsympSim (a b : ℕ → ℂ) : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧ ∀ᶠ m in Filter.atTop, c₁ < ‖a m / b m‖ ∧ ‖a m / b m‖ < c₂

/-- Two-sided asymptotic equivalence $a_m \sim b_m$ restricted to indices $m \in S$ for large
$m$. -/
def AsympSimOn (S : Set ℕ) (a b : ℕ → ℂ) : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧
    ∀ᶠ m in Filter.atTop, m ∈ S → c₁ < ‖a m / b m‖ ∧ ‖a m / b m‖ < c₂

theorem asympSim_def (a b : ℕ → ℂ) :
    AsympSim a b =
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧
        ∀ᶠ m in Filter.atTop, c₁ < ‖a m / b m‖ ∧ ‖a m / b m‖ < c₂) := by rfl

theorem asympSimOn_def (S : Set ℕ) (a b : ℕ → ℂ) :
    AsympSimOn S a b =
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧
        ∀ᶠ m in Filter.atTop, m ∈ S → c₁ < ‖a m / b m‖ ∧ ‖a m / b m‖ < c₂) := by rfl

@[simp, grind =]
theorem asympSim_iff (a b : ℕ → ℂ) :
    AsympSim a b ↔
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧
        ∀ᶠ m in Filter.atTop, c₁ < ‖a m / b m‖ ∧ ‖a m / b m‖ < c₂ := by rfl

@[simp, grind =]
theorem asympSimOn_iff (S : Set ℕ) (a b : ℕ → ℂ) :
    AsympSimOn S a b ↔
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧
        ∀ᶠ m in Filter.atTop, m ∈ S → c₁ < ‖a m / b m‖ ∧ ‖a m / b m‖ < c₂ := by rfl

/-- `AsympSim` coincides with `AsympSimOn Set.univ`. -/
theorem asympSim_iff_asympSimOn_univ (a b : ℕ → ℂ) :
    AsympSim a b ↔ AsympSimOn Set.univ a b := by simp

/-- Antitonicity of `AsympSimOn` in the index set $S$. -/
theorem AsympSimOn.mono {S T : Set ℕ} {a b : ℕ → ℂ}
    (h : AsympSimOn T a b) (hST : S ⊆ T) : AsympSimOn S a b := by
  rcases h with ⟨c₁, c₂, hc₁, hc₁₂, hev⟩
  exact ⟨c₁, c₂, hc₁, hc₁₂, hev.mono fun m hm hmS ↦ hm (hST hmS)⟩

/-- Under `AsympSimOn S a b`, the numerator $a_m$ is eventually nonzero on $S$. -/
theorem AsympSimOn.eventually_ne_zero_left {S : Set ℕ} {a b : ℕ → ℂ}
    (h : AsympSimOn S a b) : ∀ᶠ m in Filter.atTop, m ∈ S → a m ≠ 0 := by
  rcases h with ⟨c₁, _, hc₁, _, hev⟩
  filter_upwards [hev] with m hm hmS ha0
  have hlt := (hm hmS).1; simp [ha0] at hlt; linarith

/-- Under `AsympSimOn S a b`, the denominator $b_m$ is eventually nonzero on $S$. -/
theorem AsympSimOn.eventually_ne_zero_right {S : Set ℕ} {a b : ℕ → ℂ}
    (h : AsympSimOn S a b) : ∀ᶠ m in Filter.atTop, m ∈ S → b m ≠ 0 := by
  rcases h with ⟨c₁, _, hc₁, _, hev⟩
  filter_upwards [hev] with m hm hmS hb0
  have hlt := (hm hmS).1; simp [hb0] at hlt; linarith

/-- Under `AsympSim a b`, the sequence $a_m$ is eventually nonzero. -/
theorem AsympSim.eventually_ne_zero_left {a b : ℕ → ℂ} (h : AsympSim a b) :
    ∀ᶠ m in Filter.atTop, a m ≠ 0 := by
  simpa using ((asympSim_iff_asympSimOn_univ a b).mp h).eventually_ne_zero_left

/-- Under `AsympSim a b`, the sequence $b_m$ is eventually nonzero. -/
theorem AsympSim.eventually_ne_zero_right {a b : ℕ → ℂ} (h : AsympSim a b) :
    ∀ᶠ m in Filter.atTop, b m ≠ 0 := by
  simpa using ((asympSim_iff_asympSimOn_univ a b).mp h).eventually_ne_zero_right

/-- Symmetry of `AsympSimOn`. -/
theorem AsympSimOn.symm {S : Set ℕ} {a b : ℕ → ℂ} (h : AsympSimOn S a b) :
    AsympSimOn S b a := by
  rcases h with ⟨c₁, c₂, hc₁, hc₁₂, hev⟩
  refine ⟨c₂⁻¹, c₁⁻¹, inv_pos.mpr (hc₁.trans hc₁₂), inv_strictAnti₀ hc₁ hc₁₂, ?_⟩
  filter_upwards [hev] with m hm hmS
  obtain ⟨hlow, hhigh⟩ := hm hmS
  rw [← inv_div, norm_inv]
  exact ⟨inv_strictAnti₀ (hc₁.trans hlow) hhigh, inv_strictAnti₀ hc₁ hlow⟩

/-- Transitivity of `AsympSimOn`. -/
theorem AsympSimOn.trans {S : Set ℕ} {a b c : ℕ → ℂ}
    (hab : AsympSimOn S a b) (hbc : AsympSimOn S b c) : AsympSimOn S a c := by
  have hb_ne := hab.eventually_ne_zero_right
  rcases hab with ⟨d₁, d₂, hd₁, hd₁₂, hev₁⟩
  rcases hbc with ⟨e₁, e₂, he₁, he₁₂, hev₂⟩
  refine ⟨d₁ * e₁, d₂ * e₂, mul_pos hd₁ he₁, mul_lt_mul'' hd₁₂ he₁₂ hd₁.le he₁.le, ?_⟩
  filter_upwards [hev₁, hev₂, hb_ne] with m hm₁ hm₂ hbm hmS
  obtain ⟨hd_low, hd_high⟩ := hm₁ hmS
  obtain ⟨he_low, he_high⟩ := hm₂ hmS
  have hmul : a m / c m = (a m / b m) * (b m / c m) := by field_simp [hbm hmS]
  rw [hmul, norm_mul]
  exact ⟨mul_lt_mul'' hd_low he_low hd₁.le he₁.le,
    mul_lt_mul'' hd_high he_high (hd₁.trans hd_low).le (he₁.trans he_low).le⟩

/-- Symmetry of `AsympSim`. -/
theorem AsympSim.symm {a b : ℕ → ℂ} (h : AsympSim a b) : AsympSim b a :=
  (asympSim_iff_asympSimOn_univ b a).mpr (((asympSim_iff_asympSimOn_univ a b).mp h).symm)

/-- Transitivity of `AsympSim`. -/
theorem AsympSim.trans {a b c : ℕ → ℂ} (hab : AsympSim a b) (hbc : AsympSim b c) :
    AsympSim a c :=
  (asympSim_iff_asympSimOn_univ a c).mpr
    (((asympSim_iff_asympSimOn_univ a b).mp hab).trans
      ((asympSim_iff_asympSimOn_univ b c).mp hbc))

/-! ### Unbounded Carathéodory Sturm–Liouville / Hill operators on $L^2([0, 1]; \mathbb{C})$ -/

/-- Carathéodory graph relation $L_{q,\varepsilon} f = g$ on $L^2([0, 1]; \mathbb{C})$:
$f$ admits an absolutely continuous representative $y$ on $[0, 1]$ with absolutely continuous
quasi-derivative $y_1 = y'$ satisfying $-y'' + q y = g$ almost everywhere on $(0, 1]$ and
multiplier boundary conditions $y(1) = \varepsilon y(0)$, $y'(1) = \varepsilon y'(0)$. -/
def IsHillCaratheodoryPair (q : ℝ → ℂ) (ε : ℂ) (f g : HillSpace) : Prop :=
  ∃ y y₁ : ℝ → ℂ,
    (∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)), f x = y x) ∧
    AbsolutelyContinuousOnInterval y 0 1 ∧
    AbsolutelyContinuousOnInterval y₁ 0 1 ∧
    (∀ᵐ x, x ∈ Set.Ioc (0 : ℝ) 1 → HasDerivAt y (y₁ x) x) ∧
    (∀ᵐ x, x ∈ Set.Ioc (0 : ℝ) 1 → HasDerivAt y₁ (q x * y x - g x) x) ∧
    y 1 = ε * y 0 ∧ y₁ 1 = ε * y₁ 0

theorem isHillCaratheodoryPair_def (q : ℝ → ℂ) (ε : ℂ) (f g : HillSpace) :
    IsHillCaratheodoryPair q ε f g =
      (∃ y y₁ : ℝ → ℂ,
        (∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)), f x = y x) ∧
        AbsolutelyContinuousOnInterval y 0 1 ∧
        AbsolutelyContinuousOnInterval y₁ 0 1 ∧
        (∀ᵐ x, x ∈ Set.Ioc (0 : ℝ) 1 → HasDerivAt y (y₁ x) x) ∧
        (∀ᵐ x, x ∈ Set.Ioc (0 : ℝ) 1 → HasDerivAt y₁ (q x * y x - g x) x) ∧
        y 1 = ε * y 0 ∧ y₁ 1 = ε * y₁ 0) := by rfl

@[simp, grind =]
theorem isHillCaratheodoryPair_iff (q : ℝ → ℂ) (ε : ℂ) (f g : HillSpace) :
    IsHillCaratheodoryPair q ε f g ↔
      ∃ y y₁ : ℝ → ℂ,
        (∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)), f x = y x) ∧
        AbsolutelyContinuousOnInterval y 0 1 ∧
        AbsolutelyContinuousOnInterval y₁ 0 1 ∧
        (∀ᵐ x, x ∈ Set.Ioc (0 : ℝ) 1 → HasDerivAt y (y₁ x) x) ∧
        (∀ᵐ x, x ∈ Set.Ioc (0 : ℝ) 1 → HasDerivAt y₁ (q x * y x - g x) x) ∧
        y 1 = ε * y 0 ∧ y₁ 1 = ε * y₁ 0 := by rfl

private lemma ae_Icc_of_ae_Ioo {P : ℝ → Prop} (h : ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → P x) :
    ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), P x := by
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [h, Measure.ae_ne volume (0 : ℝ), Measure.ae_ne volume (1 : ℝ)] with x hx hx0 hx1
    hxIcc
  exact hx ⟨lt_of_le_of_ne hxIcc.1 hx0.symm, lt_of_le_of_ne hxIcc.2 hx1⟩

private lemma eqOn_witnesses_of_caratheodory {f : HillSpace} {y y₁ z z₁ : ℝ → ℂ}
    (hfy : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), f x = y x)
    (hy : AbsolutelyContinuousOnInterval y 0 1)
    (hy₁ : AbsolutelyContinuousOnInterval y₁ 0 1)
    (hyd : ∀ᵐ x, x ∈ Ioc (0 : ℝ) 1 → HasDerivAt y (y₁ x) x)
    (hfz : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), f x = z x)
    (hz : AbsolutelyContinuousOnInterval z 0 1)
    (hz₁ : AbsolutelyContinuousOnInterval z₁ 0 1)
    (hzd : ∀ᵐ x, x ∈ Ioc (0 : ℝ) 1 → HasDerivAt z (z₁ x) x) :
    EqOn y z (Icc (0 : ℝ) 1) ∧ EqOn y₁ z₁ (Icc (0 : ℝ) 1) := by
  have hy_cont : ContinuousOn y (Icc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one] using hy.continuousOn
  have hz_cont : ContinuousOn z (Icc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one] using hz.continuousOn
  have hyz : EqOn y z (Icc (0 : ℝ) 1) := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one
    (by filter_upwards [hfy, hfz] with x h₁ h₂; exact h₁.symm.trans h₂) hy_cont hz_cont
  have hy₁z₁_oo : ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → y₁ x = z₁ x := by
    filter_upwards [hyd, hzd] with x hyx hzx hxoo
    have hev : y =ᶠ[𝓝 x] z := Filter.eventuallyEq_of_mem (Ioo_mem_nhds hxoo.1 hxoo.2) fun t ht ↦
      hyz (Ioo_subset_Icc_self ht)
    exact ((hyx (Ioo_subset_Ioc_self hxoo)).congr_of_eventuallyEq hev.symm).unique
      (hzx (Ioo_subset_Ioc_self hxoo))
  have hy₁_cont : ContinuousOn y₁ (Icc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one] using hy₁.continuousOn
  have hz₁_cont : ContinuousOn z₁ (Icc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one] using hz₁.continuousOn
  exact ⟨hyz, Measure.eqOn_Icc_of_ae_eq volume zero_ne_one (ae_Icc_of_ae_Ioo hy₁z₁_oo)
    hy₁_cont hz₁_cont⟩

/-- Single-valuedness of `IsHillCaratheodoryPair`: each $f \in L^2([0, 1]; \mathbb{C})$ has at most
one Carathéodory Sturm–Liouville image $g \in L^2([0, 1]; \mathbb{C})$. -/
theorem IsHillCaratheodoryPair.unique {q : ℝ → ℂ} {ε : ℂ} {f g₁ g₂ : HillSpace}
    (h₁ : IsHillCaratheodoryPair q ε f g₁) (h₂ : IsHillCaratheodoryPair q ε f g₂) :
    g₁ = g₂ := by
  rcases h₁ with ⟨y, y₁, hfy, hy, hy₁, hyd, hy₁d, _, _⟩
  rcases h₂ with ⟨z, z₁, hfz, hz, hz₁, hzd, hz₁d, _, _⟩
  obtain ⟨hyz, hy₁z₁⟩ := eqOn_witnesses_of_caratheodory hfy hy hy₁ hyd hfz hz hz₁ hzd
  have hg_oo : ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → g₁ x = g₂ x := by
    filter_upwards [hy₁d, hz₁d] with x hy₁x hz₁x hxoo
    have hev : y₁ =ᶠ[𝓝 x] z₁ := Filter.eventuallyEq_of_mem (Ioo_mem_nhds hxoo.1 hxoo.2) fun t ht ↦
      hy₁z₁ (Ioo_subset_Icc_self ht)
    have hsub := ((hy₁x (Ioo_subset_Ioc_self hxoo)).congr_of_eventuallyEq hev.symm).unique
      (hz₁x (Ioo_subset_Ioc_self hxoo))
    rw [hyz (Ioo_subset_Icc_self hxoo)] at hsub
    linear_combination -hsub
  exact Lp.ext (ae_Icc_of_ae_Ioo hg_oo)

/-- The zero pair $(0, 0)$ satisfies `IsHillCaratheodoryPair q ε`. -/
theorem IsHillCaratheodoryPair.zero (q : ℝ → ℂ) (ε : ℂ) :
    IsHillCaratheodoryPair q ε 0 0 := by
  have hac0 : AbsolutelyContinuousOnInterval (0 : ℝ → ℂ) 0 1 :=
    (LipschitzWith.const (0 : ℂ)).lipschitzOnWith.absolutelyContinuousOnInterval
  refine ⟨0, 0, Lp.coeFn_zero ℂ 2 _, hac0, hac0,
    Eventually.of_forall fun x _ ↦ hasDerivAt_const x (0 : ℂ), ?_, by simp, by simp⟩
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
    (Lp.coeFn_zero ℂ 2 (volume.restrict (Icc (0 : ℝ) 1)))] with x hx hxIoc
  rw [hx (Ioc_subset_Icc_self hxIoc)]; simp

/-- Closure of `IsHillCaratheodoryPair q ε` under addition. -/
theorem IsHillCaratheodoryPair.add {q : ℝ → ℂ} {ε : ℂ} {f₁ f₂ g₁ g₂ : HillSpace}
    (h₁ : IsHillCaratheodoryPair q ε f₁ g₁) (h₂ : IsHillCaratheodoryPair q ε f₂ g₂) :
    IsHillCaratheodoryPair q ε (f₁ + f₂) (g₁ + g₂) := by
  rcases h₁ with ⟨y, y₁, hfy, hy, hy₁, hyd, hy₁d, hy1, hy₁1⟩
  rcases h₂ with ⟨z, z₁, hfz, hz, hz₁, hzd, hz₁d, hz1, hz₁1⟩
  refine ⟨fun x ↦ y x + z x, fun x ↦ y₁ x + z₁ x, ?_, hy.add hz, hy₁.add hz₁, ?_, ?_,
    by dsimp only; rw [hy1, hz1, mul_add], by dsimp only; rw [hy₁1, hz₁1, mul_add]⟩
  · filter_upwards [Lp.coeFn_add f₁ f₂, hfy, hfz] with x hadd hyx hzx
    rw [hadd, Pi.add_apply, hyx, hzx]
  · filter_upwards [hyd, hzd] with x hyx hzx hxIoc
    exact (hyx hxIoc).add (hzx hxIoc)
  · filter_upwards [hy₁d, hz₁d, (ae_restrict_iff' measurableSet_Icc).mp (Lp.coeFn_add g₁ g₂)]
      with x hy₁x hz₁x hg hxIoc
    convert (hy₁x hxIoc).add (hz₁x hxIoc) using 1
    rw [hg (Ioc_subset_Icc_self hxIoc), Pi.add_apply]; ring

/-- Closure of `IsHillCaratheodoryPair q ε` under complex scalar multiplication. -/
theorem IsHillCaratheodoryPair.smul {q : ℝ → ℂ} {ε : ℂ} (c : ℂ) {f g : HillSpace}
    (h : IsHillCaratheodoryPair q ε f g) :
    IsHillCaratheodoryPair q ε (c • f) (c • g) := by
  rcases h with ⟨y, y₁, hfy, hy, hy₁, hyd, hy₁d, hy1, hy₁1⟩
  refine ⟨fun x ↦ c • y x, fun x ↦ c • y₁ x, ?_, hy.const_smul c, hy₁.const_smul c, ?_, ?_,
    by dsimp only; simp only [smul_eq_mul, hy1, mul_left_comm],
    by dsimp only; simp only [smul_eq_mul, hy₁1, mul_left_comm]⟩
  · filter_upwards [Lp.coeFn_smul c f, hfy] with x hsmul hyx
    rw [hsmul, Pi.smul_apply, hyx]
  · filter_upwards [hyd] with x hyx hxIoc
    exact (hyx hxIoc).const_smul c
  · filter_upwards [hy₁d, (ae_restrict_iff' measurableSet_Icc).mp (Lp.coeFn_smul c g)]
      with x hy₁x hg hxIoc
    convert (hy₁x hxIoc).const_smul c using 1
    rw [hg (Ioc_subset_Icc_self hxIoc), Pi.smul_apply]; simp only [smul_eq_mul]; ring

/-- The unbounded Sturm–Liouville / Hill partial linear operator $L_{q,\varepsilon} : y \mapsto
-y'' + q y$ on `HillSpace` with multiplier boundary conditions
$y(1) = \varepsilon y(0)$, $y'(1) = \varepsilon y'(0)$. -/
def hillOperator (q : ℝ → ℂ) (ε : ℂ) : HillSpace →ₗ.[ℂ] HillSpace where
  domain :=
    { carrier := {f : HillSpace | ∃ g : HillSpace, IsHillCaratheodoryPair q ε f g}
      zero_mem' := ⟨0, IsHillCaratheodoryPair.zero q ε⟩
      add_mem' := fun {_ _} ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ ↦ ⟨g₁ + g₂, h₁.add h₂⟩
      smul_mem' := fun c {_} ⟨g, h⟩ ↦ ⟨c • g, h.smul c⟩ }
  toFun :=
    { toFun f := f.2.choose
      map_add' f₁ f₂ := (f₁ + f₂).2.choose_spec.unique (f₁.2.choose_spec.add f₂.2.choose_spec)
      map_smul' c f := by
        rw [RingHom.id_apply]
        exact (c • f).2.choose_spec.unique (f.2.choose_spec.smul c) }

/-- The periodic Sturm–Liouville / Hill operator ($y(1) = y(0)$, $y'(1) = y'(0)$). -/
def periodicHillOperator (q : ℝ → ℂ) : HillSpace →ₗ.[ℂ] HillSpace := hillOperator q 1

theorem periodicHillOperator_def (q : ℝ → ℂ) :
    periodicHillOperator q = hillOperator q 1 := by rfl

/-- The antiperiodic Sturm–Liouville / Hill operator ($y(1) = -y(0)$, $y'(1) = -y'(0)$). -/
def antiperiodicHillOperator (q : ℝ → ℂ) : HillSpace →ₗ.[ℂ] HillSpace := hillOperator q (-1)

theorem antiperiodicHillOperator_def (q : ℝ → ℂ) :
    antiperiodicHillOperator q = hillOperator q (-1) := by rfl

@[simp, grind =]
theorem mem_hillOperator_domain_iff {q : ℝ → ℂ} {ε : ℂ} {f : HillSpace} :
    f ∈ (hillOperator q ε).domain ↔ ∃ g : HillSpace, IsHillCaratheodoryPair q ε f g := by rfl

/-- Every $f \in \mathrm{dom}(L_{q,\varepsilon})$ forms a Carathéodory pair with
$L_{q,\varepsilon} f$. -/
theorem isHillCaratheodoryPair_hillOperator_apply {q : ℝ → ℂ} {ε : ℂ}
    (f : (hillOperator q ε).domain) :
    IsHillCaratheodoryPair q ε (f : HillSpace) (hillOperator q ε f) :=
  f.2.choose_spec

/-- Graph characterization of `hillOperator q ε f = g`. -/
theorem hillOperator_apply_iff {q : ℝ → ℂ} {ε : ℂ}
    (f : (hillOperator q ε).domain) (g : HillSpace) :
    hillOperator q ε f = g ↔ IsHillCaratheodoryPair q ε (f : HillSpace) g :=
  ⟨fun h ↦ h ▸ isHillCaratheodoryPair_hillOperator_apply f,
    fun h ↦ (isHillCaratheodoryPair_hillOperator_apply f).unique h⟩

/-- Canonical absolutely continuous representative $y : \mathbb{R} \to \mathbb{C}$ of an element
$f$ in `(hillOperator q ε).domain`. -/
def hillRep {q : ℝ → ℂ} {ε : ℂ} (f : (hillOperator q ε).domain) : ℝ → ℂ :=
  (isHillCaratheodoryPair_hillOperator_apply f).choose

/-- Canonical absolutely continuous derivative representative $y_1 : \mathbb{R} \to \mathbb{C}$ of
an element $f$ in `(hillOperator q ε).domain`. -/
def hillDerivRep {q : ℝ → ℂ} {ε : ℂ} (f : (hillOperator q ε).domain) : ℝ → ℂ :=
  (isHillCaratheodoryPair_hillOperator_apply f).choose_spec.choose

/-- Joint Carathéodory specification of `hillRep f` and `hillDerivRep f`. -/
theorem hillRep_spec {q : ℝ → ℂ} {ε : ℂ} (f : (hillOperator q ε).domain) :
    (∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)),
      (f : HillSpace) x = hillRep f x) ∧
    AbsolutelyContinuousOnInterval (hillRep f) 0 1 ∧
    AbsolutelyContinuousOnInterval (hillDerivRep f) 0 1 ∧
    (∀ᵐ x, x ∈ Set.Ioc (0 : ℝ) 1 → HasDerivAt (hillRep f) (hillDerivRep f x) x) ∧
    (∀ᵐ x, x ∈ Set.Ioc (0 : ℝ) 1 →
      HasDerivAt (hillDerivRep f) (q x * hillRep f x - hillOperator q ε f x) x) ∧
    hillRep f 1 = ε * hillRep f 0 ∧
    hillDerivRep f 1 = ε * hillDerivRep f 0 :=
  (isHillCaratheodoryPair_hillOperator_apply f).choose_spec.choose_spec

theorem coeFn_eq_hillRep {q : ℝ → ℂ} {ε : ℂ} (f : (hillOperator q ε).domain) :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)),
      (f : HillSpace) x = hillRep f x := (hillRep_spec f).1

theorem absolutelyContinuousOnInterval_hillRep {q : ℝ → ℂ} {ε : ℂ}
    (f : (hillOperator q ε).domain) : AbsolutelyContinuousOnInterval (hillRep f) 0 1 :=
  (hillRep_spec f).2.1

theorem absolutelyContinuousOnInterval_hillDerivRep {q : ℝ → ℂ} {ε : ℂ}
    (f : (hillOperator q ε).domain) : AbsolutelyContinuousOnInterval (hillDerivRep f) 0 1 :=
  (hillRep_spec f).2.2.1

theorem continuousOn_hillRep {q : ℝ → ℂ} {ε : ℂ} (f : (hillOperator q ε).domain) :
    ContinuousOn (hillRep f) (Set.Icc (0 : ℝ) 1) := by
  simpa only [uIcc_of_le zero_le_one] using (absolutelyContinuousOnInterval_hillRep f).continuousOn

theorem continuousOn_hillDerivRep {q : ℝ → ℂ} {ε : ℂ} (f : (hillOperator q ε).domain) :
    ContinuousOn (hillDerivRep f) (Set.Icc (0 : ℝ) 1) := by
  simpa only [uIcc_of_le zero_le_one] using
    (absolutelyContinuousOnInterval_hillDerivRep f).continuousOn

theorem ae_hasDerivAt_hillRep {q : ℝ → ℂ} {ε : ℂ} (f : (hillOperator q ε).domain) :
    ∀ᵐ x, x ∈ Set.Ioc (0 : ℝ) 1 → HasDerivAt (hillRep f) (hillDerivRep f x) x :=
  (hillRep_spec f).2.2.2.1

theorem ae_hasDerivAt_hillDerivRep {q : ℝ → ℂ} {ε : ℂ} (f : (hillOperator q ε).domain) :
    ∀ᵐ x, x ∈ Set.Ioc (0 : ℝ) 1 →
      HasDerivAt (hillDerivRep f) (q x * hillRep f x - hillOperator q ε f x) x :=
  (hillRep_spec f).2.2.2.2.1

theorem hillRep_one {q : ℝ → ℂ} {ε : ℂ} (f : (hillOperator q ε).domain) :
    hillRep f 1 = ε * hillRep f 0 := (hillRep_spec f).2.2.2.2.2.1

theorem hillDerivRep_one {q : ℝ → ℂ} {ε : ℂ} (f : (hillOperator q ε).domain) :
    hillDerivRep f 1 = ε * hillDerivRep f 0 := (hillRep_spec f).2.2.2.2.2.2

/-- Uniqueness of `hillRep f` and `hillDerivRep f` on $[0, 1]$ among absolutely continuous pairs
representing $f$ and its derivative. -/
theorem eqOn_hillRep_and_hillDerivRep {q : ℝ → ℂ} {ε : ℂ} (f : (hillOperator q ε).domain)
    {y y₁ : ℝ → ℂ}
    (hfy : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)), (f : HillSpace) x = y x)
    (hy : AbsolutelyContinuousOnInterval y 0 1)
    (hy₁ : AbsolutelyContinuousOnInterval y₁ 0 1)
    (hyd : ∀ᵐ x, x ∈ Set.Ioc (0 : ℝ) 1 → HasDerivAt y (y₁ x) x) :
    Set.EqOn (hillRep f) y (Set.Icc (0 : ℝ) 1) ∧
      Set.EqOn (hillDerivRep f) y₁ (Set.Icc (0 : ℝ) 1) :=
  eqOn_witnesses_of_caratheodory (coeFn_eq_hillRep f) (absolutelyContinuousOnInterval_hillRep f)
    (absolutelyContinuousOnInterval_hillDerivRep f) (ae_hasDerivAt_hillRep f) hfy hy hy₁ hyd

private lemma isHillCaratheodoryPair_hillMode_zero (ν : ℕ) (k : ℤ) :
    IsHillCaratheodoryPair 0 ((-1 : ℂ) ^ ν) (hillMode ν k)
      ((((2 * k + (ν : ℤ) : ℤ) : ℂ) * Real.pi) ^ 2 • hillMode ν k) := by
  set ω : ℂ := ((2 * k + (ν : ℤ) : ℤ) : ℂ) * Real.pi
  have hcont : ContDiff ℝ 1 (hillModeFun ν k) := by
    unfold hillModeFun
    have hcoe : ContDiff ℝ 1 (fun x : ℝ ↦ (x : ℂ)) := Complex.ofRealCLM.contDiff
    fun_prop
  have hac : AbsolutelyContinuousOnInterval (hillModeFun ν k) 0 1 :=
    hcont.contDiffOn.absolutelyContinuousOnInterval
  refine ⟨hillModeFun ν k, fun x ↦ (Complex.I * ω) • hillModeFun ν k x,
    coeFn_hillMode ν k, hac, hac.const_smul (Complex.I * ω), ?_, ?_, by simp,
    by dsimp only; rw [hillModeFun_one_eval, hillModeFun_zero_eval]; simp only [smul_eq_mul]; ring⟩
  · exact Eventually.of_forall fun x _ ↦ by
      simpa only [ω, smul_eq_mul, mul_assoc] using hasDerivAt_hillModeFun ν k x
  · filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (Lp.coeFn_smul (ω ^ 2) (hillMode ν k)),
      (ae_restrict_iff' measurableSet_Icc).mp (coeFn_hillMode ν k)] with x hgx hmx hxIoc
    convert (hasDerivAt_hillModeFun ν k x).const_smul (Complex.I * ω) using 1
    have hxIcc := Ioc_subset_Icc_self hxIoc
    rw [Pi.zero_apply, zero_mul, zero_sub, hgx hxIcc, Pi.smul_apply, hmx hxIcc]
    dsimp only [ω]
    have hi2 : (Complex.I : ℂ) * Complex.I = -1 := Complex.I_mul_I
    simp only [smul_eq_mul]
    linear_combination ((((2 * k + (ν : ℤ) : ℤ) : ℂ) * Real.pi) ^ 2 * hillModeFun ν k x) * hi2.symm

/-- Every exponential mode `hillMode ν k` belongs to the domain of `hillOperator 0 ((-1) ^ ν)`. -/
theorem hillMode_mem_hillOperator_zero_domain (ν : ℕ) (k : ℤ) :
    hillMode ν k ∈ (hillOperator 0 ((-1 : ℂ) ^ ν)).domain :=
  ⟨_, isHillCaratheodoryPair_hillMode_zero ν k⟩

/-- Eigenmode action of the unperturbed Hill operator:
$L_{0, (-1)^\nu} e_{k,\nu} = ((2k + \nu)\pi)^2 e_{k,\nu}$. -/
@[simp, grind =]
theorem hillOperator_zero_apply_hillMode (ν : ℕ) (k : ℤ) :
    hillOperator 0 ((-1 : ℂ) ^ ν) ⟨hillMode ν k, hillMode_mem_hillOperator_zero_domain ν k⟩ =
      (((2 * k + (ν : ℤ) : ℤ) : ℂ) * Real.pi) ^ 2 • hillMode ν k :=
  (hillOperator_apply_iff _ _).mpr (isHillCaratheodoryPair_hillMode_zero ν k)

private lemma intervalIntegrable_lp_hill (g : HillSpace) : IntervalIntegrable g volume 0 1 :=
  intervalIntegrable_zero_one_of_integrableOn ((Lp.memLp g).integrable one_le_two)

/-- Fourier integration-by-parts identity for $L_{q, (-1)^\nu}$: for $q \in L^1([0, 1])$ and
$f \in \mathrm{dom}(L_{q, (-1)^\nu})$,
$\langle e_{k,\nu}, L_{q, (-1)^\nu} f \rangle = ((2k + \nu)\pi)^2 \langle e_{k,\nu}, f \rangle
+ \int_0^1 q(x) y(x) e^{-i (2k + \nu) \pi x}\,dx$. -/
theorem inner_hillMode_hillOperator_apply (ν : ℕ) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (f : (hillOperator q ((-1 : ℂ) ^ ν)).domain) (k : ℤ) :
    ⟪hillMode ν k, hillOperator q ((-1 : ℂ) ^ ν) f⟫_ℂ =
      (((2 * k + (ν : ℤ) : ℤ) : ℂ) * Real.pi) ^ 2 * ⟪hillMode ν k, (f : HillSpace)⟫_ℂ +
        ∫ x in Set.Icc (0 : ℝ) 1,
          q x * hillRep f x *
            Complex.exp (-Complex.I * ((2 * k + (ν : ℤ) : ℤ) : ℂ) * Real.pi * x) := by
  set ω : ℂ := ((2 * k + (ν : ℤ) : ℤ) : ℂ) * Real.pi
  let e : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * ω * x)
  have he_conj : ∀ x, e x = starRingEnd ℂ (hillModeFun ν k x) := fun x ↦ by
    dsimp only [e, ω]
    rw [hillModeFun_def, ← Complex.exp_conj]; congr 1
    rw [map_mul, map_mul, map_mul, Complex.conj_I, map_intCast, Complex.conj_ofReal,
      Complex.conj_ofReal]
    ring
  have he0 : e 0 = 1 := by simp [he_conj]
  have he1 : e 1 = (-1 : ℂ) ^ ν := by simp [he_conj]
  have he_ac : AbsolutelyContinuousOnInterval e 0 1 := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    apply ContDiff.contDiffOn (𝕜 := ℝ) (n := 1)
    have hcoe : ContDiff ℝ 1 (fun x : ℝ ↦ (x : ℂ)) := Complex.ofRealCLM.contDiff
    fun_prop
  have he_deriv : ∀ᵐ x, x ∈ uIoc (0 : ℝ) 1 → HasDerivAt e (-Complex.I * ω * e x) x :=
    Eventually.of_forall fun x _ ↦ by
      simpa only [e, mul_assoc] using hasDerivAt_cexp_const_mul (-Complex.I * ω) x
  have hy_deriv : ∀ᵐ x, x ∈ uIoc (0 : ℝ) 1 → HasDerivAt (hillRep f) (hillDerivRep f x) x := by
    simpa only [uIoc_of_le zero_le_one] using ae_hasDerivAt_hillRep f
  have hy₁_deriv : ∀ᵐ x, x ∈ uIoc (0 : ℝ) 1 →
      HasDerivAt (hillDerivRep f)
        (q x * hillRep f x - hillOperator q ((-1 : ℂ) ^ ν) f x) x := by
    simpa only [uIoc_of_le zero_le_one] using ae_hasDerivAt_hillDerivRep f
  have hsign : ((-1 : ℂ) ^ ν) * ((-1 : ℂ) ^ ν) = 1 := by rw [← mul_pow]; norm_num
  have hibp₁ := he_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    (absolutelyContinuousOnInterval_hillDerivRep f) he_deriv hy₁_deriv
  rw [he1, he0, hillDerivRep_one f, ← mul_assoc, hsign, one_mul, sub_self, zero_sub] at hibp₁
  have hibp₂ := he_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    (absolutelyContinuousOnInterval_hillRep f) he_deriv hy_deriv
  rw [he1, he0, hillRep_one f, ← mul_assoc, hsign, one_mul, sub_self, zero_sub] at hibp₂
  have hpull₁ : (∫ t in (0 : ℝ)..1, (-Complex.I * ω * e t) * hillDerivRep f t) =
      (-Complex.I * ω) * ∫ t in (0 : ℝ)..1, e t * hillDerivRep f t := by
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
  have hpull₂ : (∫ t in (0 : ℝ)..1, (-Complex.I * ω * e t) * hillRep f t) =
      (-Complex.I * ω) * ∫ t in (0 : ℝ)..1, e t * hillRep f t := by
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
  rw [hpull₁, hibp₂, hpull₂] at hibp₁
  have hi2 : (Complex.I : ℂ) * Complex.I = -1 := Complex.I_mul_I
  have hcomb : (∫ t in (0 : ℝ)..1, e t * (q t * hillRep f t -
        hillOperator q ((-1 : ℂ) ^ ν) f t)) =
      -(ω ^ 2) * ∫ t in (0 : ℝ)..1, e t * hillRep f t := by
    rw [hibp₁]
    linear_combination (ω ^ 2 * ∫ t in (0 : ℝ)..1, e t * hillRep f t) * hi2
  have hq_int : IntervalIntegrable (fun t ↦ e t * (q t * hillRep f t)) volume 0 1 := by
    have he_cont : ContinuousOn e (Icc (0 : ℝ) 1) := by
      simpa only [uIcc_of_le zero_le_one] using he_ac.continuousOn
    have hcont : ContinuousOn (fun t ↦ e t * hillRep f t) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      exact he_cont.mul (continuousOn_hillRep f)
    exact (intervalIntegrable_congr (fun t _ ↦ by ring)).mp
      ((intervalIntegrable_zero_one_of_integrableOn hq).continuousOn_mul hcont)
  have hLf_int : IntervalIntegrable
      (fun t ↦ e t * hillOperator q ((-1 : ℂ) ^ ν) f t) volume 0 1 :=
    (intervalIntegrable_lp_hill (hillOperator q ((-1 : ℂ) ^ ν) f)).continuousOn_mul
      he_ac.continuousOn
  simp_rw [mul_sub] at hcomb
  rw [intervalIntegral.integral_sub hq_int hLf_int] at hcomb
  simp only [intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc] at hcomb
  have he_val : ∀ t : ℝ,
      e t = Complex.exp (-Complex.I * ((2 * k + (ν : ℤ) : ℤ) : ℂ) * Real.pi * t) := fun t ↦ by
    dsimp only [e, ω]; congr 1; ring
  have hinner_Lf : ⟪hillMode ν k, hillOperator q ((-1 : ℂ) ^ ν) f⟫_ℂ =
      ∫ t in Icc (0 : ℝ) 1, e t * hillOperator q ((-1 : ℂ) ^ ν) f t := by
    rw [inner_hillMode_left]
    exact setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by rw [he_val, mul_comm]
  have hinner_f : ⟪hillMode ν k, (f : HillSpace)⟫_ℂ =
      ∫ t in Icc (0 : ℝ) 1, e t * hillRep f t := by
    rw [inner_hillMode_left]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_eq_hillRep f] with t ht
    rw [ht, he_val, mul_comm]
  have hq_comm : (∫ t in Icc (0 : ℝ) 1, e t * (q t * hillRep f t)) =
      ∫ t in Icc (0 : ℝ) 1, q t * hillRep f t *
        Complex.exp (-Complex.I * ((2 * k + (ν : ℤ) : ℤ) : ℂ) * Real.pi * t) :=
    setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by rw [he_val]; ring
  rw [hinner_Lf, hinner_f]; rw [hq_comm] at hcomb
  linear_combination -hcomb

private lemma isHillCaratheodoryPair_add_const_iff (q : ℝ → ℂ) (c ε : ℂ) (f g : HillSpace) :
    IsHillCaratheodoryPair (fun x ↦ q x + c) ε f g ↔
      IsHillCaratheodoryPair q ε f (g - c • f) := by
  have hgf : ∀ᵐ x ∂volume, x ∈ Icc (0 : ℝ) 1 → (g - c • f : HillSpace) x = g x - c * f x := by
    refine (ae_restrict_iff' measurableSet_Icc).mp ?_
    filter_upwards [Lp.coeFn_sub g (c • f), Lp.coeFn_smul c f] with x hsub hsmul
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul]
  constructor <;> rintro ⟨y, y₁, hfy, hy, hy₁, hyd, hy₁d, hy1, hy₁1⟩ <;>
    refine ⟨y, y₁, hfy, hy, hy₁, hyd, ?_, hy1, hy₁1⟩ <;>
    (filter_upwards [hy₁d, hgf, (ae_restrict_iff' measurableSet_Icc).mp hfy] with x hy₁x hgx hfyx
      hxIoc
     have hxIcc := Ioc_subset_Icc_self hxIoc
     convert hy₁x hxIoc using 1
     rw [hgx hxIcc, hfyx hxIcc]; ring)

/-- Shifting the potential $q$ by an additive constant $c \in \mathbb{C}$ leaves the domain of
`hillOperator` unchanged. -/
@[simp]
theorem hillOperator_add_const_domain (q : ℝ → ℂ) (c ε : ℂ) :
    (hillOperator (fun x ↦ q x + c) ε).domain = (hillOperator q ε).domain := by
  ext f
  simp only [mem_hillOperator_domain_iff, isHillCaratheodoryPair_add_const_iff]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨g - c • f, hg⟩, fun ⟨g, hg⟩ ↦ ⟨g + c • f, by simpa using hg⟩⟩

/-- Shifting the potential $q$ by an additive constant $c \in \mathbb{C}$ shifts `hillOperator`
by $+c I$, i.e. `LinearPMap.subScalar (hillOperator q ε) (-c)`. -/
theorem hillOperator_add_const (q : ℝ → ℂ) (c ε : ℂ) :
    hillOperator (fun x ↦ q x + c) ε = LinearPMap.subScalar (hillOperator q ε) (-c) := by
  refine LinearPMap.ext (by simp) fun f hf₁ hf₂ ↦ ?_
  rw [LinearPMap.subScalar_apply, neg_smul, sub_neg_eq_add]
  refine (hillOperator_apply_iff ⟨f, hf₁⟩ _).mpr ?_
  rw [isHillCaratheodoryPair_add_const_iff, add_sub_cancel_right]
  exact isHillCaratheodoryPair_hillOperator_apply ⟨f, _⟩

/-- Pointwise evaluation of `hillOperator (fun x ↦ q x + c) ε`. -/
theorem hillOperator_add_const_apply (q : ℝ → ℂ) (c ε : ℂ)
    (f : (hillOperator (fun x ↦ q x + c) ε).domain) :
    hillOperator (fun x ↦ q x + c) ε f =
      hillOperator q ε ⟨f, (hillOperator_add_const_domain q c ε) ▸ f.2⟩ + c • (f : HillSpace) := by
  refine (hillOperator_apply_iff f _).mpr ?_
  rw [isHillCaratheodoryPair_add_const_iff, add_sub_cancel_right]
  exact isHillCaratheodoryPair_hillOperator_apply
    ⟨f, (hillOperator_add_const_domain q c ε) ▸ f.2⟩

/-- Symmetric Lagrange Green identity for `hillOperator q ε` with respect to `hillBilinear`:
whenever $\varepsilon^2 = 1$ (covering both periodic $\varepsilon = 1$ and antiperiodic
$\varepsilon = -1$ boundary conditions) and $q \in L^1([0, 1])$,
$\int_0^1 (L_{q,\varepsilon} f)(x) g(x)\,dx = \int_0^1 f(x) (L_{q,\varepsilon} g)(x)\,dx$. -/
theorem hillBilinear_hillOperator_eq {q : ℝ → ℂ} {ε : ℂ} (hε : ε ^ 2 = 1)
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (f g : (hillOperator q ε).domain) :
    hillBilinear (hillOperator q ε f) (g : HillSpace) =
      hillBilinear (f : HillSpace) (hillOperator q ε g) := by
  have hy_deriv : ∀ᵐ x, x ∈ uIoc (0 : ℝ) 1 → HasDerivAt (hillRep f) (hillDerivRep f x) x := by
    simpa only [uIoc_of_le zero_le_one] using ae_hasDerivAt_hillRep f
  have hy₁_deriv : ∀ᵐ x, x ∈ uIoc (0 : ℝ) 1 →
      HasDerivAt (hillDerivRep f) (q x * hillRep f x - hillOperator q ε f x) x := by
    simpa only [uIoc_of_le zero_le_one] using ae_hasDerivAt_hillDerivRep f
  have hz_deriv : ∀ᵐ x, x ∈ uIoc (0 : ℝ) 1 → HasDerivAt (hillRep g) (hillDerivRep g x) x := by
    simpa only [uIoc_of_le zero_le_one] using ae_hasDerivAt_hillRep g
  have hz₁_deriv : ∀ᵐ x, x ∈ uIoc (0 : ℝ) 1 →
      HasDerivAt (hillDerivRep g) (q x * hillRep g x - hillOperator q ε g x) x := by
    simpa only [uIoc_of_le zero_le_one] using ae_hasDerivAt_hillDerivRep g
  have hbnd₁ : hillRep g 1 * hillDerivRep f 1 - hillRep g 0 * hillDerivRep f 0 = 0 := by
    rw [hillRep_one g, hillDerivRep_one f]
    linear_combination (hillRep g 0 * hillDerivRep f 0) * hε
  have hbnd₂ : hillRep f 1 * hillDerivRep g 1 - hillRep f 0 * hillDerivRep g 0 = 0 := by
    rw [hillRep_one f, hillDerivRep_one g]
    linear_combination (hillRep f 0 * hillDerivRep g 0) * hε
  have hibp₁ :=
    (absolutelyContinuousOnInterval_hillRep g).integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      (absolutelyContinuousOnInterval_hillDerivRep f) hz_deriv hy₁_deriv
  rw [hbnd₁, zero_sub] at hibp₁
  have hibp₂ :=
    (absolutelyContinuousOnInterval_hillRep f).integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      (absolutelyContinuousOnInterval_hillDerivRep g) hy_deriv hz₁_deriv
  rw [hbnd₂, zero_sub] at hibp₂
  have hcomm_deriv : (∫ t in (0 : ℝ)..1, hillDerivRep g t * hillDerivRep f t) =
      ∫ t in (0 : ℝ)..1, hillDerivRep f t * hillDerivRep g t := by simp_rw [mul_comm]
  have heq_int : (∫ t in (0 : ℝ)..1, hillRep g t * (q t * hillRep f t - hillOperator q ε f t)) =
      ∫ t in (0 : ℝ)..1, hillRep f t * (q t * hillRep g t - hillOperator q ε g t) := by
    rw [hibp₁, hibp₂, hcomm_deriv]
  have hq_int₁ : IntervalIntegrable (fun t ↦ hillRep g t * (q t * hillRep f t)) volume 0 1 := by
    have hcont : ContinuousOn (fun t ↦ hillRep g t * hillRep f t) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      exact (continuousOn_hillRep g).mul (continuousOn_hillRep f)
    exact (intervalIntegrable_congr (fun t _ ↦ by ring)).mp
      ((intervalIntegrable_zero_one_of_integrableOn hq).continuousOn_mul hcont)
  have hq_int₂ : IntervalIntegrable (fun t ↦ hillRep f t * (q t * hillRep g t)) volume 0 1 :=
    (intervalIntegrable_congr (fun t _ ↦ by ring)).mp hq_int₁
  have hLf_int : IntervalIntegrable (fun t ↦ hillRep g t * hillOperator q ε f t) volume 0 1 :=
    (intervalIntegrable_lp_hill (hillOperator q ε f)).continuousOn_mul
      (absolutelyContinuousOnInterval_hillRep g).continuousOn
  have hLg_int : IntervalIntegrable (fun t ↦ hillRep f t * hillOperator q ε g t) volume 0 1 :=
    (intervalIntegrable_lp_hill (hillOperator q ε g)).continuousOn_mul
      (absolutelyContinuousOnInterval_hillRep f).continuousOn
  simp_rw [mul_sub] at heq_int
  rw [intervalIntegral.integral_sub hq_int₁ hLf_int,
    intervalIntegral.integral_sub hq_int₂ hLg_int] at heq_int
  have hq_eq : (∫ t in (0 : ℝ)..1, hillRep g t * (q t * hillRep f t)) =
      ∫ t in (0 : ℝ)..1, hillRep f t * (q t * hillRep g t) :=
    intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hq_eq] at heq_int
  have hmain : (∫ t in (0 : ℝ)..1, hillRep g t * hillOperator q ε f t) =
      ∫ t in (0 : ℝ)..1, hillRep f t * hillOperator q ε g t := by linear_combination -heq_int
  simp only [intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc] at hmain
  rw [hillBilinear_def, hillBilinear_def]
  have hlhs : (∫ x in Icc (0 : ℝ) 1, hillOperator q ε f x * (g : HillSpace) x) =
      ∫ t in Icc (0 : ℝ) 1, hillRep g t * hillOperator q ε f t := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_eq_hillRep g] with t ht; rw [ht, mul_comm]
  have hrhs : (∫ x in Icc (0 : ℝ) 1, (f : HillSpace) x * hillOperator q ε g x) =
      ∫ t in Icc (0 : ℝ) 1, hillRep f t * hillOperator q ε g t := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_eq_hillRep f] with t ht; rw [ht]
  rw [hlhs, hrhs, hmain]

end Papers.arxiv_1407_0216.SturmLiouville

end
