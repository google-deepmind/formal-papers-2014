module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Dehghani, B. Mojaveri, "Generalized
   $su(2)$ coherent states for the Landau levels and their nonclassical properties",
   arXiv:1404.3838 (v1), https://arxiv.org/abs/1404.3838, DOI:
   https://doi.org/10.1140/epjd/e2013-40550-2. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1404_3838.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Papers.arxiv_1404_3838.CoherentStates
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Field Quadratures `x, pₓ`, Heisenberg Uncertainty & Quadrature Squeezing (`arXiv:1404.3838v1`)

Formalization of Section 4, Part 1 (`Text.TEX:400-465`, Eqs. 22–26b) and the statement
clarifications documented in `README.md` (`## Formalization Notes`) for Eqs. (22) and (26a–b):
* Polar-coordinate quadrature operators `quadXDiff`, literal `quadPxDiff`, and canonical
  `quadPxDiffCanonical`, together with the literal commutation identity `[x, pₓ_lit] = 0` and the
  repaired canonical commutation relation `[x, pₓ_can]ψ = i ħ ψ` (`Text.TEX:415-420`, Eq. 22).
* Sector orthogonality and vanishing expectations `⟨a⟩ = ⟨b⟩ = ⟨a²⟩ = ⟨b²⟩ = ⟨ab⟩ = 0` for
  degree-shifting ladder monomials in the Hilbert direct sum `ℋ = ⨁_{m=0}^∞ ℋₘ` (Eq. 25).
* Position variance `σ_{xx}`, momentum variance `σ_{pₓ pₓ}`, vanishing covariance `σ_{x pₓ} = 0`
  for all states in `LandauSubspace n`, and the Heisenberg uncertainty relation
  `σ_{xx} σ_{pₓ pₓ} ≥ ħ² / 4` (Eq. 23).
* Repaired quadrature squeezing parameters `Sₓ, S_{pₓ}` for arbitrary unit-norm states and arbitrary
  `z : ℂ` on `genSu2CoherentState n r z`, plus explicit witnesses refuting Eq. (26a–b)
  (`Sₓ ≠ S_{pₓ}`, the printed `Mω/ħ` prefactor and missing `-1` offset, and the missing
  `Γ(n+1)/Γ(n+r-1)` factor) (`Text.TEX:455-463`, Eqs. 26a–b).
-/

namespace Papers.arxiv_1404_3838

open scoped InnerProductSpace ComplexConjugate
open RepresentationTheory.SU2.SchwingerBoson Finset

noncomputable section

public section

private theorem csqrt_eq_ofReal_sqrt (m : ℕ) :
    csqrt m = ((Real.sqrt m : ℝ) : ℂ) := rfl

/-! ### 1. Field Quadratures `x, pₓ`, Heisenberg Uncertainty & Quadrature Squeezing -/

/-- Polar-coordinate field quadrature `x = √(ħ / (2 M ω)) (b + b† - a - a†)` (`Text.TEX:416`). -/
def quadXDiff (ħ M ω : ℝ) (ψ : ℝ → ℝ → ℂ) (r φ : ℝ) : ℂ :=
  ((Real.sqrt (ħ / (2 * M * ω)) : ℝ) : ℂ) *
    (landauDiffB ħ M ω ψ r φ + landauDiffBDag ħ M ω ψ r φ -
      landauDiffA ħ M ω ψ r φ - landauDiffADag ħ M ω ψ r φ)

@[simp]
theorem quadXDiff_def (ħ M ω : ℝ) (ψ : ℝ → ℝ → ℂ) (r φ : ℝ) :
    quadXDiff ħ M ω ψ r φ =
      ((Real.sqrt (ħ / (2 * M * ω)) : ℝ) : ℂ) *
        (landauDiffB ħ M ω ψ r φ + landauDiffBDag ħ M ω ψ r φ -
          landauDiffA ħ M ω ψ r φ - landauDiffADag ħ M ω ψ r φ) := by rfl

/-- Literal polar-coordinate conjugate momentum `pₓ` from single-numbered Eq. (22)
(`Text.TEX:417`). -/
def quadPxDiff (ħ M ω : ℝ) (ψ : ℝ → ℝ → ℂ) (r φ : ℝ) : ℂ :=
  (Complex.I / 2) * ((Real.sqrt (M * ħ * ω / 2) : ℝ) : ℂ) *
    (landauDiffB ħ M ω ψ r φ - landauDiffBDag ħ M ω ψ r φ +
      landauDiffA ħ M ω ψ r φ - landauDiffADag ħ M ω ψ r φ)

@[simp]
theorem quadPxDiff_def (ħ M ω : ℝ) (ψ : ℝ → ℝ → ℂ) (r φ : ℝ) :
    quadPxDiff ħ M ω ψ r φ =
      (Complex.I / 2) * ((Real.sqrt (M * ħ * ω / 2) : ℝ) : ℂ) *
        (landauDiffB ħ M ω ψ r φ - landauDiffBDag ħ M ω ψ r φ +
          landauDiffA ħ M ω ψ r φ - landauDiffADag ħ M ω ψ r φ) := by rfl

/-- Canonical conjugate momentum `pₓ = -(i / 2) √(M ħ ω / 2) (b - b† - a + a†) = -i ħ ∂ₓ`. -/
def quadPxDiffCanonical (ħ M ω : ℝ) (ψ : ℝ → ℝ → ℂ) (r φ : ℝ) : ℂ :=
  -(Complex.I / 2) * ((Real.sqrt (M * ħ * ω / 2) : ℝ) : ℂ) *
    (landauDiffB ħ M ω ψ r φ - landauDiffBDag ħ M ω ψ r φ -
      landauDiffA ħ M ω ψ r φ + landauDiffADag ħ M ω ψ r φ)

@[simp]
theorem quadPxDiffCanonical_def (ħ M ω : ℝ) (ψ : ℝ → ℝ → ℂ) (r φ : ℝ) :
    quadPxDiffCanonical ħ M ω ψ r φ =
      -(Complex.I / 2) * ((Real.sqrt (M * ħ * ω / 2) : ℝ) : ℂ) *
        (landauDiffB ħ M ω ψ r φ - landauDiffBDag ħ M ω ψ r φ -
          landauDiffA ħ M ω ψ r φ + landauDiffADag ħ M ω ψ r φ) := by rfl

private theorem cos_eq_exp_add (φ : ℝ) :
    ((Real.cos φ : ℝ) : ℂ) =
      (Complex.exp (Complex.I * (φ : ℂ)) + Complex.exp (-Complex.I * (φ : ℂ))) / 2 := by
  have h1 := Complex.exp_mul_I (φ : ℂ)
  have h2 := Complex.exp_mul_I (-(φ : ℂ))
  rw [Complex.cos_neg, Complex.sin_neg] at h2
  rw [mul_comm Complex.I (φ : ℂ),
    show -Complex.I * (φ : ℂ) = -(φ : ℂ) * Complex.I by ring, h1, h2, ← Complex.ofReal_cos]
  ring

private theorem sin_eq_exp_sub (φ : ℝ) :
    ((Real.sin φ : ℝ) : ℂ) =
      (Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (-Complex.I * (φ : ℂ))) /
        (2 * Complex.I) := by
  have h1 := Complex.exp_mul_I (φ : ℂ)
  have h2 := Complex.exp_mul_I (-(φ : ℂ))
  rw [Complex.cos_neg, Complex.sin_neg] at h2
  rw [mul_comm Complex.I (φ : ℂ),
    show -Complex.I * (φ : ℂ) = -(φ : ℂ) * Complex.I by ring, h1, h2, ← Complex.ofReal_sin]
  field_simp [Complex.I_ne_zero]
  ring

private theorem sqrt_momentum_mul_sqrt_pos {ħ M ω : ℝ} (hħ : 0 < ħ) (hM : 0 < M) (hω : 0 < ω) :
    ((Real.sqrt (M * ħ * ω / 2) : ℝ) : ℂ) * ((Real.sqrt (ħ / (2 * M * ω)) : ℝ) : ℂ) =
      ((ħ / 2 : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity),
    show M * ħ * ω / 2 * (ħ / (2 * M * ω)) = (ħ / 2) ^ 2 by field_simp [hħ.ne', hM.ne', hω.ne'],
    Real.sqrt_sq (by positivity)]

/-- In polar coordinates `(r, φ)`, `quadXDiff` acts as multiplication by `x = r cos φ`. -/
theorem quadXDiff_eq_mul {ħ M ω : ℝ} (hħ : 0 < ħ) (hM : 0 < M) (hω : 0 < ω)
    (ψ : ℝ → ℝ → ℂ) (r φ : ℝ) :
    quadXDiff ħ M ω ψ r φ = ((r * Real.cos φ : ℝ) : ℂ) * ψ r φ := by
  have hpref :
      ((Real.sqrt (ħ / (2 * M * ω)) : ℝ) : ℂ) * ((Real.sqrt (ħ / (2 * M * ω)) : ℝ) : ℂ) *
        ((M * ω / (2 * ħ) * r : ℝ) : ℂ) * 2 = (r : ℂ) / 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg hħ.le (by positivity)),
      ← Complex.ofReal_mul]
    exact_mod_cast (by field_simp [hħ.ne', hM.ne', hω.ne'] :
      ħ / (2 * M * ω) * (M * ω / (2 * ħ) * r) * 2 = r / 2)
  simp only [quadXDiff_def, landauDiffB_def, landauDiffBDag_def, landauDiffA_def,
    landauDiffADag_def]
  conv_rhs => rw [Complex.ofReal_mul, cos_eq_exp_add]
  linear_combination
    (Complex.exp (Complex.I * (φ : ℂ)) + Complex.exp (-Complex.I * (φ : ℂ))) * ψ r φ * hpref

private theorem quadPxDiff_eq_mul {ħ M ω : ℝ} (hħ : 0 < ħ) (hM : 0 < M) (hω : 0 < ω)
    (ψ : ℝ → ℝ → ℂ) (r φ : ℝ) :
    quadPxDiff ħ M ω ψ r φ = ((M * ω / 2 * r * Real.sin φ : ℝ) : ℂ) * ψ r φ := by
  have hs := sqrt_momentum_mul_sqrt_pos hħ hM hω
  have hcast : ((ħ / 2 : ℝ) : ℂ) * ((M * ω / (2 * ħ) * r : ℝ) : ℂ) =
      ((M * ω / 2 * r : ℝ) : ℂ) / 2 := by
    rw [← Complex.ofReal_mul]
    exact_mod_cast (by field_simp [hħ.ne'] : ħ / 2 * (M * ω / (2 * ħ) * r) = M * ω / 2 * r / 2)
  have hcoeff : ∀ A : ℂ, -Complex.I * (A / 2) = A / (2 * Complex.I) := by
    intro A
    field_simp [Complex.I_ne_zero]
    linear_combination (-A) * Complex.I_mul_I
  simp only [quadPxDiff_def, landauDiffB_def, landauDiffBDag_def, landauDiffA_def,
    landauDiffADag_def]
  calc
    (Complex.I / 2) * ((Real.sqrt (M * ħ * ω / 2) : ℝ) : ℂ) * _
      = -Complex.I *
          (((Real.sqrt (M * ħ * ω / 2) : ℝ) : ℂ) *
            ((Real.sqrt (ħ / (2 * M * ω)) : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (-Complex.I * (φ : ℂ))) *
          ((M * ω / (2 * ħ) * r : ℝ) : ℂ) * ψ r φ := by ring
    _ = (-Complex.I * (((ħ / 2 : ℝ) : ℂ) * ((M * ω / (2 * ħ) * r : ℝ) : ℂ))) *
          (Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (-Complex.I * (φ : ℂ))) * ψ r φ := by
          rw [hs]; ring
    _ = (((M * ω / 2 * r : ℝ) : ℂ) / (2 * Complex.I)) *
          (Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (-Complex.I * (φ : ℂ))) * ψ r φ := by
          rw [hcast, hcoeff]
    _ = ((M * ω / 2 * r * Real.sin φ : ℝ) : ℂ) * ψ r φ := by
          conv_rhs => rw [Complex.ofReal_mul, sin_eq_exp_sub]
          ring

/-- The literal `pₓ` expression in Eq. (22) (`Text.TEX:417`) commutes with `quadXDiff`. -/
theorem quadXDiff_comm_quadPxDiff_literal_zero {ħ M ω : ℝ} (hħ : 0 < ħ) (hM : 0 < M) (hω : 0 < ω)
    (ψ : ℝ → ℝ → ℂ) (r φ : ℝ) :
    quadXDiff ħ M ω (quadPxDiff ħ M ω ψ) r φ -
      quadPxDiff ħ M ω (quadXDiff ħ M ω ψ) r φ = 0 := by
  simp only [quadXDiff_eq_mul hħ hM hω, quadPxDiff_eq_mul hħ hM hω]
  ring

private theorem quadPxDiffCanonical_eq_cartesian {ħ M ω : ℝ} (hħ : 0 < ħ) (hM : 0 < M) (hω : 0 < ω)
    (ψ : ℝ → ℝ → ℂ) (r φ : ℝ) :
    quadPxDiffCanonical ħ M ω ψ r φ =
      -Complex.I * (ħ : ℂ) *
        (((Real.cos φ : ℝ) : ℂ) * deriv (fun r' ↦ ψ r' φ) r -
          ((Real.sin φ : ℝ) : ℂ) / (r : ℂ) * deriv (fun φ' ↦ ψ r φ') φ) := by
  have hs := sqrt_momentum_mul_sqrt_pos hħ hM hω
  have hħdiv : ((ħ / 2 : ℝ) : ℂ) = (ħ : ℂ) / 2 := by push_cast; rfl
  have hI2 : -Complex.I * ((ħ : ℂ) / 2) * Complex.I =
      -Complex.I * (ħ : ℂ) * -(1 / (2 * Complex.I)) := by
    field_simp [Complex.I_ne_zero]
    rw [show Complex.I ^ 2 = -1 from Complex.I_sq]
    ring
  simp only [quadPxDiffCanonical_def, landauDiffB_def, landauDiffBDag_def, landauDiffA_def,
    landauDiffADag_def]
  calc
    -(Complex.I / 2) * ((Real.sqrt (M * ħ * ω / 2) : ℝ) : ℂ) * _
      = -Complex.I *
          (((Real.sqrt (M * ħ * ω / 2) : ℝ) : ℂ) *
            ((Real.sqrt (ħ / (2 * M * ω)) : ℝ) : ℂ)) *
          ((Complex.exp (Complex.I * (φ : ℂ)) + Complex.exp (-Complex.I * (φ : ℂ))) *
            deriv (fun r' ↦ ψ r' φ) r +
            (Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (-Complex.I * (φ : ℂ))) *
              (Complex.I / (r : ℂ)) * deriv (fun φ' ↦ ψ r φ') φ) := by ring
    _ = -Complex.I * ((ħ : ℂ) / 2) *
          ((Complex.exp (Complex.I * (φ : ℂ)) + Complex.exp (-Complex.I * (φ : ℂ))) *
            deriv (fun r' ↦ ψ r' φ) r) +
        ((-Complex.I * ((ħ : ℂ) / 2) * Complex.I) *
          ((Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (-Complex.I * (φ : ℂ))) / (r : ℂ))) *
          deriv (fun φ' ↦ ψ r φ') φ := by
          rw [hs, hħdiv]; ring
    _ = -Complex.I * (ħ : ℂ) *
          (((Complex.exp (Complex.I * (φ : ℂ)) + Complex.exp (-Complex.I * (φ : ℂ))) / 2) *
            deriv (fun r' ↦ ψ r' φ) r -
            ((Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (-Complex.I * (φ : ℂ))) /
              (2 * Complex.I)) / (r : ℂ) * deriv (fun φ' ↦ ψ r φ') φ) := by
          rw [hI2]; ring
    _ = _ := by rw [cos_eq_exp_add, sin_eq_exp_sub]

/-- Canonical commutation relation `[x, pₓ]ψ = i ħ ψ` (`Text.TEX:419`) on `C²` wavefunctions
away from `r = 0`. -/
theorem quadXDiff_comm_quadPxDiffCanonical {ħ M ω : ℝ} (hħ : 0 < ħ) (hM : 0 < M) (hω : 0 < ω)
    {ψ : ℝ → ℝ → ℂ} (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) {r : ℝ} (hr : r ≠ 0) (φ : ℝ) :
    quadXDiff ħ M ω (quadPxDiffCanonical ħ M ω ψ) r φ -
      quadPxDiffCanonical ħ M ω (quadXDiff ħ M ω ψ) r φ =
      Complex.I * (ħ : ℂ) * ψ r φ := by
  have hdiff_r : DifferentiableAt ℝ (fun r' ↦ ψ r' φ) r :=
    ((hψ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by decide)).differentiableAt
  have hdiff_φ : DifferentiableAt ℝ (fun φ' ↦ ψ r φ') φ :=
    ((hψ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide)).differentiableAt
  have hr_has : HasDerivAt (fun r' : ℝ ↦ ((r' * Real.cos φ : ℝ) : ℂ))
      ((Real.cos φ : ℝ) : ℂ) r := by
    simpa using ((hasDerivAt_id r).mul_const (Real.cos φ)).ofReal_comp
  have hφ_has : HasDerivAt (fun φ' : ℝ ↦ ((r * Real.cos φ' : ℝ) : ℂ))
      ((-(r * Real.sin φ) : ℝ) : ℂ) φ := by
    simpa [mul_neg] using ((Real.hasDerivAt_cos φ).const_mul r).ofReal_comp
  rw [quadXDiff_eq_mul hħ hM hω, quadPxDiffCanonical_eq_cartesian hħ hM hω,
    quadPxDiffCanonical_eq_cartesian hħ hM hω]
  simp only [quadXDiff_eq_mul hħ hM hω]
  rw [deriv_fun_mul hr_has.differentiableAt hdiff_r, hr_has.deriv,
    deriv_fun_mul hφ_has.differentiableAt hdiff_φ, hφ_has.deriv]
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_cos, Complex.ofReal_sin]
  have htrig : Complex.cos (φ : ℂ) ^ 2 + Complex.sin (φ : ℂ) ^ 2 = 1 :=
    Complex.cos_sq_add_sin_sq (φ : ℂ)
  field_simp [Complex.ofReal_ne_zero.mpr hr]
  linear_combination (ħ : ℂ) * ψ r φ * htrig

/-- Orthogonality of distinct Landau sectors in the Hilbert direct sum `ℋ = ⨁_{m=0}^∞ ℋₘ`
(`Text.TEX:225-228`). -/
theorem inner_lp_single_ne {n m : ℕ} (hnm : n ≠ m) (ψ : LandauSubspace n)
    (φ : LandauSubspace m) :
    ⟪lp.single (E := fun k ↦ LandauSubspace k) 2 n ψ,
      lp.single (E := fun k ↦ LandauSubspace k) 2 m φ⟫_ℂ = 0 := by
  rw [lp.inner_single_left, lp.single_apply_ne 2 m φ hnm, inner_zero_right]

/-- Vanishing expectations `⟨a⟩ = ⟨b⟩ = ⟨a²⟩ = ⟨b²⟩ = ⟨ab⟩ = 0` for degree-shifting ladder
monomials on generalized `su(2)` coherent states `|z⟩ᵣ ∈ ℋₙ` (`Text.TEX:448-449`, Eq. 25). -/
theorem expect_ladder_monomials_eq_zero (n r : ℕ) (z : ℂ) :
    let embed : lp (fun k ↦ LandauSubspace k) 2 := lp.single 2 n (genSu2CoherentState n r z)
    let aψ : lp (fun k ↦ LandauSubspace k) 2 := match n with
      | 0 => 0
      | m + 1 => lp.single 2 m (opA m (genSu2CoherentState (m + 1) r z))
    let bψ : lp (fun k ↦ LandauSubspace k) 2 := match n with
      | 0 => 0
      | m + 1 => lp.single 2 m (opB m (genSu2CoherentState (m + 1) r z))
    let aaψ : lp (fun k ↦ LandauSubspace k) 2 := match n with
      | 0 | 1 => 0
      | m + 2 => lp.single 2 m (opA m (opA (m + 1) (genSu2CoherentState (m + 2) r z)))
    let bbψ : lp (fun k ↦ LandauSubspace k) 2 := match n with
      | 0 | 1 => 0
      | m + 2 => lp.single 2 m (opB m (opB (m + 1) (genSu2CoherentState (m + 2) r z)))
    let abψ : lp (fun k ↦ LandauSubspace k) 2 := match n with
      | 0 | 1 => 0
      | m + 2 => lp.single 2 m (opA m (opB (m + 1) (genSu2CoherentState (m + 2) r z)))
    ⟪embed, aψ⟫_ℂ = 0 ∧ ⟪embed, bψ⟫_ℂ = 0 ∧
      ⟪embed, aaψ⟫_ℂ = 0 ∧ ⟪embed, bbψ⟫_ℂ = 0 ∧ ⟪embed, abψ⟫_ℂ = 0 := by
  cases n with
  | zero => simp
  | succ k =>
    cases k with
    | zero =>
      refine ⟨inner_lp_single_ne (by decide) _ _, inner_lp_single_ne (by decide) _ _, ?_⟩
      simp
    | succ m =>
      exact ⟨inner_lp_single_ne (by omega) _ _, inner_lp_single_ne (by omega) _ _,
        inner_lp_single_ne (by omega) _ _, inner_lp_single_ne (by omega) _ _,
        inner_lp_single_ne (by omega) _ _⟩

private theorem inner_numA_left (n : ℕ) (u v : LandauSubspace n) :
    ⟪numA n u, v⟫_ℂ = ⟪u, numA n v⟫_ℂ := by
  simp only [PiLp.inner_apply, numA_def, numberA_apply, RCLike.inner_apply, map_mul,
    Complex.conj_natCast]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private theorem inner_numB_left (n : ℕ) (u v : LandauSubspace n) :
    ⟪numB n u, v⟫_ℂ = ⟪u, numB n v⟫_ℂ := by
  simp only [PiLp.inner_apply, numB_def, numberB_apply, RCLike.inner_apply, map_mul,
    Complex.conj_natCast]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private theorem inner_opA_self (m : ℕ) (ψ : LandauSubspace (m + 1)) :
    ⟪opA m ψ, opA m ψ⟫_ℂ = ⟪ψ, numA (m + 1) ψ⟫_ℂ := by
  rw [opA_def, numA_def, ← inner_createA_left, ← LinearMap.comp_apply,
    createA_comp_annihilateA_eq_numberA]
  exact inner_numA_left (m + 1) ψ ψ

private theorem inner_opB_self (m : ℕ) (ψ : LandauSubspace (m + 1)) :
    ⟪opB m ψ, opB m ψ⟫_ℂ = ⟪ψ, numB (m + 1) ψ⟫_ℂ := by
  rw [opB_def, numB_def, ← inner_createB_left, ← LinearMap.comp_apply,
    createB_comp_annihilateB_eq_numberB]
  exact inner_numB_left (m + 1) ψ ψ

private theorem annihilateA_comp_createA_eq (n : ℕ) :
    annihilateA n ∘ₗ createA n = numberA n + LinearMap.id := by
  cases n with
  | zero =>
    ext u j
    fin_cases j
    simp [annihilateA_apply, createA_apply, numberA_apply, csqrt_eq_ofReal_sqrt]
  | succ m =>
    rw [sub_eq_iff_eq_add.mp (annihilateA_comp_createA_sub_createA_comp_annihilateA m),
      createA_comp_annihilateA_eq_numberA, add_comm (LinearMap.id)]

private theorem annihilateB_comp_createB_eq (n : ℕ) :
    annihilateB n ∘ₗ createB n = numberB n + LinearMap.id := by
  cases n with
  | zero =>
    ext u j
    fin_cases j
    simp [annihilateB_apply, createB_apply, numberB_apply, csqrt_eq_ofReal_sqrt]
  | succ m =>
    rw [sub_eq_iff_eq_add.mp (annihilateB_comp_createB_sub_createB_comp_annihilateB m),
      createB_comp_annihilateB_eq_numberB, add_comm (LinearMap.id)]

private theorem inner_opADag_self (n : ℕ) (ψ : LandauSubspace n) :
    ⟪opADag n ψ, opADag n ψ⟫_ℂ = ⟪ψ, numA n ψ⟫_ℂ + ⟪ψ, ψ⟫_ℂ := by
  rw [opADag_def, numA_def, inner_createA_left, ← LinearMap.comp_apply,
    annihilateA_comp_createA_eq, LinearMap.add_apply, LinearMap.id_apply, inner_add_right]

private theorem inner_opBDag_self (n : ℕ) (ψ : LandauSubspace n) :
    ⟪opBDag n ψ, opBDag n ψ⟫_ℂ = ⟪ψ, numB n ψ⟫_ℂ + ⟪ψ, ψ⟫_ℂ := by
  rw [opBDag_def, numB_def, inner_createB_left, ← LinearMap.comp_apply,
    annihilateB_comp_createB_eq, LinearMap.add_apply, LinearMap.id_apply, inner_add_right]

private theorem inner_opB_opA (m : ℕ) (ψ : LandauSubspace (m + 1)) :
    ⟪opB m ψ, opA m ψ⟫_ℂ = ⟪ψ, genPlus (m + 1) ψ⟫_ℂ := by
  rw [opB_def, opA_def, genPlus_def, ← inner_conj_symm, ← inner_createB_left,
    ← LinearMap.comp_apply, ← annihilateA_comp_createB_eq_createB_comp_annihilateA,
    inner_conj_symm]
  rfl

private theorem inner_opADag_opBDag (n : ℕ) (ψ : LandauSubspace n) :
    ⟪opADag n ψ, opBDag n ψ⟫_ℂ = ⟪ψ, genPlus n ψ⟫_ℂ := by
  rw [opADag_def, opBDag_def, genPlus_def, inner_createA_left]
  rfl

private theorem inner_numA_add_numB (n : ℕ) (ψ : LandauSubspace n) :
    ⟪ψ, numA n ψ⟫_ℂ + ⟪ψ, numB n ψ⟫_ℂ = (n : ℂ) * ⟪ψ, ψ⟫_ℂ := by
  rw [numA_def, numB_def, ← inner_add_right, ← LinearMap.add_apply, numberA_add_numberB,
    LinearMap.smul_apply, LinearMap.id_apply, inner_smul_right]

private theorem add_star_expect_genPlus (n : ℕ) (ψ : LandauSubspace n) :
    ⟪ψ, genPlus n ψ⟫_ℂ + (starRingEnd ℂ) ⟪ψ, genPlus n ψ⟫_ℂ =
      2 * ((expectOp n (genPlus n) ψ).re : ℂ) := by
  rw [expectOp_def, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]

private theorem expectOp_zero_genPlus (ψ : LandauSubspace 0) :
    expectOp 0 (genPlus 0) ψ = 0 := by
  rw [expectOp_def, PiLp.inner_apply, Fin.sum_univ_one]
  simp [genPlus_def, schwingerPlus_apply]

private theorem inner_opB_sub_opA_self (m : ℕ) (ψ : LandauSubspace (m + 1)) :
    ⟪opB m ψ - opA m ψ, opB m ψ - opA m ψ⟫_ℂ =
      ((m + 1 : ℕ) : ℂ) * ⟪ψ, ψ⟫_ℂ - 2 * ((expectOp (m + 1) (genPlus (m + 1)) ψ).re : ℂ) := by
  simp only [inner_sub_left, inner_sub_right, inner_opB_self, inner_opA_self,
    ← inner_conj_symm (opA m ψ) (opB m ψ), inner_opB_opA]
  linear_combination inner_numA_add_numB (m + 1) ψ - add_star_expect_genPlus (m + 1) ψ

private theorem inner_opBDag_sub_opADag_self (n : ℕ) (ψ : LandauSubspace n) :
    ⟪opBDag n ψ - opADag n ψ, opBDag n ψ - opADag n ψ⟫_ℂ =
      ((n + 2 : ℕ) : ℂ) * ⟪ψ, ψ⟫_ℂ - 2 * ((expectOp n (genPlus n) ψ).re : ℂ) := by
  simp only [inner_sub_left, inner_sub_right, inner_opBDag_self, inner_opADag_self,
    ← inner_conj_symm (opBDag n ψ) (opADag n ψ), inner_opADag_opBDag]
  push_cast
  linear_combination inner_numA_add_numB n ψ - add_star_expect_genPlus n ψ

private theorem inner_self_re_eq (n : ℕ) (u : LandauSubspace n) :
    (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := by
  exact inner_self_eq_norm_sq (𝕜 := ℂ) u

/-- Exact position variance `σ_{xx}` on unit-norm states in `LandauSubspace n`. -/
theorem varXX_eq_expect_genPlus {ħ M ω : ℝ} (hħ : 0 < ħ) (hM : 0 < M) (hω : 0 < ω)
    (n : ℕ) {ψ : LandauSubspace n} (hψ : ‖ψ‖ = 1) :
    varXX ħ M ω n ψ = (ħ / (M * ω)) * ((n : ℝ) + 1 - 2 * (expectOp n (genPlus n) ψ).re) := by
  have hinner1 : ⟪ψ, ψ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ]; norm_num
  have hcsq : ‖((Real.sqrt (ħ / (2 * M * ω)) : ℝ) : ℂ)‖ ^ 2 = ħ / (2 * M * ω) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (div_nonneg hħ.le (by positivity))]
  have h2 : ‖opBDag n ψ - opADag n ψ‖ ^ 2 = (n : ℝ) + 2 - 2 * (expectOp n (genPlus n) ψ).re := by
    have hre := congrArg Complex.re (inner_opBDag_sub_opADag_self n ψ)
    rw [inner_self_re_eq, hinner1] at hre
    simpa [Nat.cast_add] using hre
  cases n with
  | zero =>
    have h0 := expectOp_zero_genPlus ψ
    simp only [varXX_def, quadXVec_def, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add, norm_smul, mul_pow, hcsq, h2, h0, Complex.zero_re, CharP.cast_eq_zero]
    field_simp [hħ.ne', hM.ne', hω.ne']
    ring
  | succ m =>
    have h1 : ‖opB m ψ - opA m ψ‖ ^ 2 =
        (m : ℝ) + 1 - 2 * (expectOp (m + 1) (genPlus (m + 1)) ψ).re := by
      have hre := congrArg Complex.re (inner_opB_sub_opA_self m ψ)
      rw [inner_self_re_eq, hinner1] at hre
      simpa [Nat.cast_add] using hre
    simp only [varXX_def, quadXVec_def, norm_smul, mul_pow, hcsq, h1, h2, Nat.cast_add,
      Nat.cast_one]
    field_simp [hħ.ne', hM.ne', hω.ne']
    ring

/-- Exact canonical momentum variance `σ_{pₓ pₓ}` on unit-norm states in `LandauSubspace n`. -/
theorem varPxPx_eq_expect_genPlus {ħ M ω : ℝ} (hħ : 0 < ħ) (hM : 0 < M) (hω : 0 < ω)
    (n : ℕ) {ψ : LandauSubspace n} (hψ : ‖ψ‖ = 1) :
    varPxPx ħ M ω n ψ =
      (M * ħ * ω / 4) * ((n : ℝ) + 1 - 2 * (expectOp n (genPlus n) ψ).re) := by
  have hinner1 : ⟪ψ, ψ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ]; norm_num
  have hcsq : ‖-(Complex.I / 2) * ((Real.sqrt (M * ħ * ω / 2) : ℝ) : ℂ)‖ ^ 2 =
      M * ħ * ω / 8 := by
    rw [norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hcsq_neg : ‖-(-(Complex.I / 2) * ((Real.sqrt (M * ħ * ω / 2) : ℝ) : ℂ))‖ ^ 2 =
      M * ħ * ω / 8 := by
    rw [norm_neg, hcsq]
  have h2 : ‖opBDag n ψ - opADag n ψ‖ ^ 2 = (n : ℝ) + 2 - 2 * (expectOp n (genPlus n) ψ).re := by
    have hre := congrArg Complex.re (inner_opBDag_sub_opADag_self n ψ)
    rw [inner_self_re_eq, hinner1] at hre
    simpa [Nat.cast_add] using hre
  cases n with
  | zero =>
    have h0 := expectOp_zero_genPlus ψ
    simp only [varPxPx_def, quadPxVec_def, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add, norm_smul, mul_pow]
    rw [hcsq_neg, h2, h0]
    simp
    ring
  | succ m =>
    have h1 : ‖opB m ψ - opA m ψ‖ ^ 2 =
        (m : ℝ) + 1 - 2 * (expectOp (m + 1) (genPlus (m + 1)) ψ).re := by
      have hre := congrArg Complex.re (inner_opB_sub_opA_self m ψ)
      rw [inner_self_re_eq, hinner1] at hre
      simpa [Nat.cast_add] using hre
    simp only [varPxPx_def, quadPxVec_def, norm_smul, mul_pow]
    rw [hcsq, hcsq_neg, h1, h2]
    push_cast
    ring

/-- Exact vanishing covariance `σ_{x pₓ} = 0` for the canonical `(x, pₓ)` quadrature pair
on all states in `LandauSubspace n`. -/
theorem covXPx_eq_zero (ħ M ω : ℝ) (n : ℕ) (ψ : LandauSubspace n) :
    covXPx ħ M ω n ψ = 0 := by
  have himag : ∀ (k : ℕ) (α β : ℝ) (u : LandauSubspace k),
      (-(Complex.I / 2) * ((β : ℝ) : ℂ) * (((α : ℝ) : ℂ) * ⟪u, u⟫_ℂ)).re = 0 := by
    intro k α β u
    rw [inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  have himag_neg : ∀ (k : ℕ) (α β : ℝ) (u : LandauSubspace k),
      (-(-(Complex.I / 2) * ((β : ℝ) : ℂ)) * (((α : ℝ) : ℂ) * ⟪u, u⟫_ℂ)).re = 0 := by
    intro k α β u
    have hEq :
        -(-(Complex.I / 2) * ((β : ℝ) : ℂ)) * (((α : ℝ) : ℂ) * ⟪u, u⟫_ℂ) =
          -(-(Complex.I / 2) * ((β : ℝ) : ℂ) * (((α : ℝ) : ℂ) * ⟪u, u⟫_ℂ)) := by
      ring
    rw [hEq, Complex.neg_re, himag k, neg_zero]
  cases n with
  | zero =>
    simp only [covXPx_def, quadXVec_def, quadPxVec_def, inner_zero_left, zero_add,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    exact himag_neg 1 _ _ _
  | succ m =>
    simp only [covXPx_def, quadXVec_def, quadPxVec_def, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, Complex.add_re]
    rw [himag m, himag_neg (m + 2), add_zero]

private theorem two_mul_re_expect_genPlus_le (n : ℕ) {ψ : LandauSubspace n} (hψ : ‖ψ‖ = 1) :
    2 * (expectOp n (genPlus n) ψ).re ≤ (n : ℝ) := by
  have hinner1 : ⟪ψ, ψ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ]; norm_num
  cases n with
  | zero =>
    rw [expectOp_zero_genPlus]
    simp
  | succ m =>
    have hre := congrArg Complex.re (inner_opB_sub_opA_self m ψ)
    rw [inner_self_re_eq, hinner1] at hre
    have hre' : ‖opB m ψ - opA m ψ‖ ^ 2 =
        (m : ℝ) + 1 - 2 * (expectOp (m + 1) (genPlus (m + 1)) ψ).re := by
      simpa [Nat.cast_add] using hre
    have hnonneg : 0 ≤ ‖opB m ψ - opA m ψ‖ ^ 2 := sq_nonneg _
    rw [hre'] at hnonneg
    push_cast
    linarith

/-- Heisenberg uncertainty relation `σ_{xx} σ_{pₓ pₓ} ≥ ħ² / 4` (Eq. 23, `Text.TEX:423`). -/
theorem heisenberg_uncertainty_quadXPx {ħ M ω : ℝ} (hħ : 0 < ħ) (hM : 0 < M) (hω : 0 < ω)
    (n : ℕ) {ψ : LandauSubspace n} (hψ : ‖ψ‖ = 1) :
    varXX ħ M ω n ψ * varPxPx ħ M ω n ψ ≥ ħ ^ 2 / 4 := by
  rw [varXX_eq_expect_genPlus hħ hM hω n hψ, varPxPx_eq_expect_genPlus hħ hM hω n hψ]
  set y : ℝ := (expectOp n (genPlus n) ψ).re
  have hy_le : 2 * y ≤ (n : ℝ) := two_mul_re_expect_genPlus_le n hψ
  have h1_le : (1 : ℝ) ≤ (n : ℝ) + 1 - 2 * y := by linarith
  have hfac : (1 : ℝ) ≤ ((n : ℝ) + 1 - 2 * y) ^ 2 := by nlinarith
  have hprod :
      (ħ / (M * ω) * ((n : ℝ) + 1 - 2 * y)) * (M * ħ * ω / 4 * ((n : ℝ) + 1 - 2 * y)) =
        (ħ ^ 2 / 4) * ((n : ℝ) + 1 - 2 * y) ^ 2 := by
    field_simp [hM.ne', hω.ne']
  rw [hprod]
  nlinarith [sq_pos_of_pos hħ]

/-- Repaired position quadrature squeezing parameter `Sₓ` for all unit-norm states
`ψ : LandauSubspace n` (Eq. 26a). -/
theorem quadSqueezingX_eq {ħ M ω : ℝ} (hħ : 0 < ħ) (hM : 0 < M) (hω : 0 < ω)
    (n : ℕ) {ψ : LandauSubspace n} (hψ : ‖ψ‖ = 1) :
    quadSqueezingX ħ M ω n ψ =
      (2 / (M * ω)) * ((n : ℝ) + 1 - 2 * (expectOp n (genPlus n) ψ).re) - 1 := by
  simp only [quadSqueezingX_def, covXPx_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero, Real.sqrt_sq hħ.le, varXX_eq_expect_genPlus hħ hM hω n hψ]
  field_simp [hħ.ne', hM.ne', hω.ne']

/-- Repaired canonical momentum quadrature squeezing parameter `S_{pₓ}` for all unit-norm
states `ψ : LandauSubspace n` (Eq. 26b). -/
theorem quadSqueezingPx_eq {ħ M ω : ℝ} (hħ : 0 < ħ) (hM : 0 < M) (hω : 0 < ω)
    (n : ℕ) {ψ : LandauSubspace n} (hψ : ‖ψ‖ = 1) :
    quadSqueezingPx ħ M ω n ψ =
      (M * ω / 2) * ((n : ℝ) + 1 - 2 * (expectOp n (genPlus n) ψ).re) - 1 := by
  simp only [quadSqueezingPx_def, covXPx_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero, Real.sqrt_sq hħ.le, varPxPx_eq_expect_genPlus hħ hM hω n hψ]
  field_simp [hħ.ne', hM.ne', hω.ne']
  ring

/-- Repaired position quadrature squeezing parameter `Sₓ` for generalized `su(2)` coherent states
`genSu2CoherentState n r z` with `1 ≤ n`, `1 ≤ r`, and arbitrary `z : ℂ` (Eq. 26a). -/
theorem quadSqueezingX_genSu2_eq {ħ M ω : ℝ} (hħ : 0 < ħ) (hM : 0 < M) (hω : 0 < ω)
    {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (z : ℂ) :
    quadSqueezingX ħ M ω n (genSu2CoherentState n r z) =
      (2 / (M * ω)) *
        ((n : ℝ) + 1 - 2 * (expectOp n (genPlus n) (genSu2CoherentState n r z)).re) - 1 :=
  quadSqueezingX_eq hħ hM hω n (norm_genSu2CoherentState hn hr z)

/-- Repaired canonical momentum quadrature squeezing parameter `S_{pₓ}` for generalized `su(2)`
coherent states `genSu2CoherentState n r z` with `1 ≤ n`, `1 ≤ r`, and arbitrary `z : ℂ`
(Eq. 26b). -/
theorem quadSqueezingPx_genSu2_eq {ħ M ω : ℝ} (hħ : 0 < ħ) (hM : 0 < M) (hω : 0 < ω)
    {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (z : ℂ) :
    quadSqueezingPx ħ M ω n (genSu2CoherentState n r z) =
      (M * ω / 2) *
        ((n : ℝ) + 1 - 2 * (expectOp n (genPlus n) (genSu2CoherentState n r z)).re) - 1 :=
  quadSqueezingPx_eq hħ hM hω n (norm_genSu2CoherentState hn hr z)

/-- Repaired formulas and counterexamples for Eqs. (26a–b) (`Text.TEX:455-463`; see
`README.md ## Formalization Notes`):
1. Repaired formulas for `quadSqueezingX` and `quadSqueezingPx` on arbitrary unit-norm states.
2. Refutation of literal Eqs. (26a–b) at `ħ = M = ω = n = r = 1, z = 1` (`φ = 0`, matching
   compiled Figure 2(a–b), plotted from `Fig5.eps`): `Sₓ = 1`, `S_{pₓ} = -1 / 2 ∈ (-1, 0)`
   (momentum squeezing), `Sₓ ≠ S_{pₓ}`, refutation of the literal Eqs. (26a–b) printed RHS
   `1 + n - 2 Re⟨K₊⟩ = 1` against `S_{pₓ} = -1 / 2`, and refutation of
   `(Mω/ħ) * Sₓ = 1 + n - 2 Re⟨K₊⟩` at `M = ω = 2`.
3. Witness of the missing `Γ(n + 1) / Γ(n + r - 1)` prefactor in literal Eqs. (26a–b) at
   `n = 1, r = 3, z = 1`: `Re⟨K₊⟩ = 2 / 5` (since `c₁ = Γ(1)/Γ(2) * Γ(2)/Γ(3) = 1 / 2` and
   `M₃(1) = 5 / 4`), whereas omitting `Γ(2) / Γ(3) = 1 / 2` gives `4 / 5 ≠ 2 / 5`. -/
theorem erratum_eq26_repaired_and_counterexample :
    (∀ {ħ M ω : ℝ}, 0 < ħ → 0 < M → 0 < ω → ∀ (n : ℕ) {ψ : LandauSubspace n}, ‖ψ‖ = 1 →
      quadSqueezingX ħ M ω n ψ =
        (2 / (M * ω)) * ((n : ℝ) + 1 - 2 * (expectOp n (genPlus n) ψ).re) - 1 ∧
      quadSqueezingPx ħ M ω n ψ =
        (M * ω / 2) * ((n : ℝ) + 1 - 2 * (expectOp n (genPlus n) ψ).re) - 1) ∧
    (quadSqueezingX 1 1 1 1 (genSu2CoherentState 1 1 1) = 1 ∧
      quadSqueezingPx 1 1 1 1 (genSu2CoherentState 1 1 1) = -1 / 2 ∧
      quadSqueezingX 1 1 1 1 (genSu2CoherentState 1 1 1) ≠
        quadSqueezingPx 1 1 1 1 (genSu2CoherentState 1 1 1) ∧
      -1 < quadSqueezingPx 1 1 1 1 (genSu2CoherentState 1 1 1) ∧
      quadSqueezingPx 1 1 1 1 (genSu2CoherentState 1 1 1) < 0 ∧
      quadSqueezingPx 1 1 1 1 (genSu2CoherentState 1 1 1) ≠
        ((1 : ℝ) + 1 - 2 * (expectOp 1 (genPlus 1) (genSu2CoherentState 1 1 1)).re) ∧
      ((2 : ℝ) * 2 / 1) * quadSqueezingX 1 2 2 1 (genSu2CoherentState 1 1 1) ≠
        ((1 : ℝ) + 1 - 2 * (expectOp 1 (genPlus 1) (genSu2CoherentState 1 1 1)).re)) ∧
    ((expectOp 1 (genPlus 1) (genSu2CoherentState 1 3 1)).re = 2 / 5 ∧
      (1 : ℝ) / normConstM 1 3 (‖(1 : ℂ)‖ ^ 2) ≠
        (expectOp 1 (genPlus 1) (genSu2CoherentState 1 3 1)).re) := by
  refine ⟨fun hħ hM hω n ψ hn ↦
    ⟨quadSqueezingX_eq hħ hM hω n hn, quadSqueezingPx_eq hħ hM hω n hn⟩, ?_, ?_⟩
  · have hp0 : pochhammerRatio 1 1 0 = 1 := pochhammerRatio_zero (by decide) 1
    have hp1 : pochhammerRatio 1 1 1 = 1 := by simp [pochhammerRatio_def]
    have hc0 : genCoherentCoeff 1 1 0 = 1 := by simp [genCoherentCoeff_def, hp0]
    have hc1 : genCoherentCoeff 1 1 1 = 1 := by simp [genCoherentCoeff_def, hp1]
    have hM11 : normConstM 1 1 (‖(1 : ℂ)‖ ^ 2) = 2 := by
      rw [normConstM_def, Finset.sum_range_succ, Finset.sum_range_one, hc0, hc1]
      norm_num
    have hMsqC :
        (((normConstM 1 1 (‖(1 : ℂ)‖ ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (((normConstM 1 1 (‖(1 : ℂ)‖ ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = (1 / 2 : ℂ) := by
      rw [← Complex.ofReal_mul, hM11, ← Real.rpow_add (by norm_num)]
      norm_num
    have hexp : (expectOp 1 (genPlus 1) (genSu2CoherentState 1 1 1)).re = 1 / 2 := by
      rw [expectOp_def, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [genPlus_def, schwingerPlus_apply, Fin.val_zero, lt_self_iff_false, ↓reduceDIte,
        Fin.val_one, Nat.lt_add_one, Nat.add_sub_cancel_left, Nat.sub_self, csqrt_eq_ofReal_sqrt,
        Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, one_mul, genSu2CoherentState_apply,
        RCLike.inner_apply, pow_one, pow_zero, hc1, hc0, mul_one, zero_mul, zero_add,
        Complex.conj_ofReal]
      rw [hMsqC]
      norm_num
    have hSx1 : quadSqueezingX 1 1 1 1 (genSu2CoherentState 1 1 1) = 1 := by
      rw [quadSqueezingX_genSu2_eq zero_lt_one zero_lt_one zero_lt_one (by decide) (by decide) 1,
        hexp]
      norm_num
    have hSpx1 : quadSqueezingPx 1 1 1 1 (genSu2CoherentState 1 1 1) = -1 / 2 := by
      rw [quadSqueezingPx_genSu2_eq zero_lt_one zero_lt_one zero_lt_one (by decide) (by decide) 1,
        hexp]
      norm_num
    have hSx2 : quadSqueezingX 1 2 2 1 (genSu2CoherentState 1 1 1) = -1 / 2 := by
      rw [quadSqueezingX_genSu2_eq zero_lt_one (by norm_num) (by norm_num) (by decide)
        (by decide) 1,
        hexp]
      norm_num
    rw [hSx1, hSpx1, hSx2, hexp]
    norm_num
  · have hg1 : Real.Gamma (1 : ℝ) = 1 := Real.Gamma_one
    have hg2 : Real.Gamma (2 : ℝ) = 1 := by
      rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    have hg3 : Real.Gamma (3 : ℝ) = 2 := by
      rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    have hIcc12 : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
    have hp0 : pochhammerRatio 1 3 0 = 1 := pochhammerRatio_zero (by decide) 3
    have hp1 : pochhammerRatio 1 3 1 = 1 / 2 := by
      rw [pochhammerRatio_def, hIcc12, Finset.prod_pair (by decide)]
      norm_num [hg1, hg2, hg3]
    have hc0 : genCoherentCoeff 1 3 0 = 1 := by simp [genCoherentCoeff_def, hp0]
    have hc1 : genCoherentCoeff 1 3 1 = 1 / 2 := by simp [genCoherentCoeff_def, hp1]
    have hM13 : normConstM 1 3 (‖(1 : ℂ)‖ ^ 2) = 5 / 4 := by
      rw [normConstM_def, Finset.sum_range_succ, Finset.sum_range_one, hc0, hc1]
      norm_num
    have hMsqC :
        (((normConstM 1 3 (‖(1 : ℂ)‖ ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (((normConstM 1 3 (‖(1 : ℂ)‖ ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = (4 / 5 : ℂ) := by
      rw [← Complex.ofReal_mul, hM13, ← Real.rpow_add (by norm_num)]
      norm_num
    have hexp13 : (expectOp 1 (genPlus 1) (genSu2CoherentState 1 3 1)).re = 2 / 5 := by
      rw [expectOp_def, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [genPlus_def, schwingerPlus_apply, Fin.val_zero, lt_self_iff_false, ↓reduceDIte,
        Fin.val_one, Nat.lt_add_one, Nat.add_sub_cancel_left, Nat.sub_self, csqrt_eq_ofReal_sqrt,
        Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, one_mul, genSu2CoherentState_apply,
        RCLike.inner_apply, pow_one, pow_zero, hc1, hc0, mul_one, zero_mul, zero_add, map_mul,
        Complex.conj_ofReal]
      have hterm :
          (((normConstM 1 3 (‖(1 : ℂ)‖ ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              (((normConstM 1 3 (‖(1 : ℂ)‖ ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = (4 / 5 : ℂ) :=
        hMsqC
      calc
        ((((normConstM 1 3 (‖(1 : ℂ)‖ ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            ((((normConstM 1 3 (‖(1 : ℂ)‖ ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              ((1 / 2 : ℝ) : ℂ))).re
          = (((((normConstM 1 3 (‖(1 : ℂ)‖ ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              (((normConstM 1 3 (‖(1 : ℂ)‖ ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
              ((1 / 2 : ℝ) : ℂ)).re := by ring_nf
        _ = ((4 / 5 : ℂ) * ((1 / 2 : ℝ) : ℂ)).re := by rw [hterm]
        _ = 2 / 5 := by norm_num
    rw [hexp13, hM13]
    norm_num

/-- Under repaired Eq. (26b), standard `r = 1` `su(2)` coherent states also exhibit `pₓ`-squeezing
for `n > 1`: at `ħ = M = ω = 1`, `n = 2`, `r = 1`, `z = 1`, we have `S_{pₓ} = -1 / 2 < 0`
(contrasting with the Figure 2 prose at `Text.TEX:471-475`). -/
theorem quadSqueezingPx_r_one_n_two_neg :
    quadSqueezingPx 1 1 1 2 (genSu2CoherentState 2 1 1) = -1 / 2 ∧
      quadSqueezingPx 1 1 1 2 (genSu2CoherentState 2 1 1) < 0 := by
  have hp0 : pochhammerRatio 2 1 0 = 1 := pochhammerRatio_zero (by omega) 1
  have hp1 : pochhammerRatio 2 1 1 = 1 := by simp [pochhammerRatio_def]
  have hp2 : pochhammerRatio 2 1 2 = 1 := by simp [pochhammerRatio_def]
  have hc0 : genCoherentCoeff 2 1 0 = 1 := by simp [genCoherentCoeff_def, hp0]
  have hc1 : genCoherentCoeff 2 1 1 = Real.sqrt 2 := by
    simp [genCoherentCoeff_def, hp1, Nat.factorial]
  have hc2 : genCoherentCoeff 2 1 2 = 1 := by simp [genCoherentCoeff_def, hp2]
  have hM21 : normConstM 2 1 (‖(1 : ℂ)‖ ^ 2) = 4 := by
    rw [normConstM_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hc0, hc1, hc2]
    norm_num
  have hMsqC :
      (((normConstM 2 1 (‖(1 : ℂ)‖ ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (((normConstM 2 1 (‖(1 : ℂ)‖ ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = (1 / 4 : ℂ) := by
    rw [← Complex.ofReal_mul, hM21, ← Real.rpow_add (by norm_num)]
    norm_num
  have hexp : (expectOp 2 (genPlus 2) (genSu2CoherentState 2 1 1)).re = 1 := by
    rw [expectOp_def, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [genPlus_def, schwingerPlus_apply, Fin.val_zero, lt_self_iff_false, ↓reduceDIte,
      Fin.val_one, Fin.val_two, Nat.lt_add_one, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd,
      csqrt_eq_ofReal_sqrt, Nat.cast_one, Nat.cast_ofNat, Real.sqrt_one, Complex.ofReal_one,
      one_mul, mul_one, genSu2CoherentState_apply, RCLike.inner_apply, pow_zero, pow_one,
      pow_two, hc0, hc1, hc2, zero_mul, zero_add, map_mul, Complex.conj_ofReal]
    have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = (2 : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    set p : ℂ := (((normConstM 2 1 (‖(1 : ℂ)‖ ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
    have hp2_eq : p * p = (1 / 4 : ℂ) := hMsqC
    have hsum :
        ((Real.sqrt 2 : ℝ) : ℂ) * (p * ((Real.sqrt 2 : ℝ) : ℂ)) * p +
          ((Real.sqrt 2 : ℝ) : ℂ) * p * (p * ((Real.sqrt 2 : ℝ) : ℂ)) = (1 : ℂ) := by
      calc
        ((Real.sqrt 2 : ℝ) : ℂ) * (p * ((Real.sqrt 2 : ℝ) : ℂ)) * p +
            ((Real.sqrt 2 : ℝ) : ℂ) * p * (p * ((Real.sqrt 2 : ℝ) : ℂ))
          = (p * p) * (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) +
              ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) := by ring
        _ = (1 / 4 : ℂ) * (2 + 2) := by rw [hp2_eq, hsq2]
        _ = 1 := by norm_num
    simpa [p, add_comm, mul_comm, mul_left_comm, mul_assoc] using congrArg Complex.re hsum
  have hsq := quadSqueezingPx_genSu2_eq (ħ := 1) (M := 1) (ω := 1) (n := 2) (r := 1)
    (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (1 : ℂ)
  rw [hsq, hexp]
  norm_num

end

end

end Papers.arxiv_1404_3838
