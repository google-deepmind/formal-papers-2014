module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos R. Handy, Daniel Vrinceanu, Rahul
   Gupta, "A Moments' Analysis of Quasi-Exactly Solvable Systems: A New Perspective on the
   Sextic Anharmonic and Bender-Dunne Potentials", arXiv:1402.5868v1 (17 Feb 2014),
   https://arxiv.org/abs/1402.5868, DOI: https://doi.org/10.1088/1751-8113/47/29/295203.
   Original paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1402_5868.SexticPsi

import Papers.arxiv_1402_5868.OppqGeneral

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Polynomial

/-!
# Configuration-Space QES Analysis and Reverse-Recurrence Duality for the Sextic Oscillator

Formalization under standard Lean axioms of the configuration-space quasi-exactly solvable (QES)
analysis and its reverse-recurrence continuant duality with the Bessis energy polynomials for the
sextic anharmonic oscillator $V(x) = g x^6 + b x^4 + m x^2$:

1. **Configuration-space differential equation**: extraction of the asymptotic Gaussian--quartic
   factor `configFactor`, the configuration-space differential operator `configDiffOp`, the exact
   operator identity `sextic_config_ode`, and reduction of any decaying $C^2$ sextic eigenstate to
   a solution of `configDiffOp g b m E (configFactor g b Ψ) = 0`
   (`configDiffOp_eq_zero_of_eigenstate`).
2. **Power-series energy polynomials and QES truncation**: the configuration-space energy
   polynomials `configSeriesPoly` ($c_i(E)$), upper degree bound `configSeriesPoly_natDegree_le`,
   exact polynomial divisibility `configSeriesPoly_dvd_of_ge` and shared root truncation under
   `IsSexticQesParams`, and construction of parity-adapted QES eigenstates from roots of
   `configSeriesPoly g b m σ_star (n_star + 1)` (`isSexticEigenstate_of_configSeriesPoly_root`).
3. **Reverse-recurrence duality with Bessis energy polynomials**: the configuration-space moment
   step `configMomentStep`, vanishing on `configSeriesPoly`, exact index-reversal transposition
   `(k - 1, k, k + 1) ↔ (k + 1, k, k - 1)` with the Bessis moment recurrence, the continuant
   polynomial identity `bessis_config_continuant_duality`, and exact root equivalence
   `bessis_config_root_iff`.

## Main declarations

* `Papers.arxiv_1402_5868.configFactor`, `configFactor_def`, `configFactor_apply`,
  `psi_eq_configFactor_mul_sexticAsymp`: asymptotic quotient factor
  $P(x) = \Psi(x) / \mathcal{A}(x)$.
* `Papers.arxiv_1402_5868.configDiffOp`, `configDiffOp_def`, `configDiffOp_apply`,
  `sextic_config_ode`, `configDiffOp_eq_zero_of_eigenstate`: configuration-space differential
  operator and Schrödinger equivalence.
* `Papers.arxiv_1402_5868.configSeriesPoly`, `configSeriesPoly_def`, `configSeriesPoly_zero`,
  `configSeriesPoly_one`, `configSeriesPoly_add_two`, `configSeriesPoly_natDegree_le`,
  `configSeriesPoly_dvd_of_ge`, `isSexticEigenstate_of_configSeriesPoly_root`: configuration-space
  power-series energy polynomials, QES divisibility/truncation, and QES eigenstate construction.
* `Papers.arxiv_1402_5868.configMomentStep`, `configMomentStep_def`, `configMomentStep_apply`,
  `bessis_config_continuant_duality`, `bessis_config_root_iff`: reverse-recurrence duality and
  continuant equivalence with the Bessis QES energy polynomials.

## Source correspondence

Section 6, Eqs. (64)--(66) (and Section 4.1, Eqs. (40)--(43)) of `arXiv:1402.5868v1`:

* Eq. (64): `configFactor`, `configDiffOp`, `sextic_config_ode`,
  `configDiffOp_eq_zero_of_eigenstate`.
* Eq. (65): `configSeriesPoly`, `configSeriesPoly_dvd_of_ge`,
  `isSexticEigenstate_of_configSeriesPoly_root`.
* Eq. (66) and Section 4.1, Eqs. (40)--(43): `configMomentStep`,
  `bessis_config_continuant_duality`, `bessis_config_root_iff`.
-/

public section

open Finset Filter Polynomial Real
open scoped ContDiff Topology

namespace Papers.arxiv_1402_5868

/-! ### 1. Configuration-Space Differential Equation -/

/-- The configuration-space quotient factor `P(x) = Ψ(x) / sexticAsymp g b 4 x`. -/
@[expose]
noncomputable def configFactor (g b : ℝ) (Ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  Ψ x / sexticAsymp g b 4 x

/-- Definitional unfolding of `configFactor`. -/
theorem configFactor_def (g b : ℝ) (Ψ : ℝ → ℝ) (x : ℝ) :
    configFactor g b Ψ x = Ψ x / sexticAsymp g b 4 x :=
  rfl

/-- Pointwise evaluation formula for `configFactor`. -/
@[simp, grind =]
theorem configFactor_apply (g b : ℝ) (Ψ : ℝ → ℝ) (x : ℝ) :
    configFactor g b Ψ x = Ψ x / sexticAsymp g b 4 x :=
  rfl

/-- Factorization `Ψ x = configFactor g b Ψ x * sexticAsymp g b 4 x`. -/
theorem psi_eq_configFactor_mul_sexticAsymp (g b : ℝ) (Ψ : ℝ → ℝ) (x : ℝ) :
    Ψ x = configFactor g b Ψ x * sexticAsymp g b 4 x := by
  rw [configFactor_apply, div_mul_cancel₀ _ (sexticAsymp_pos g b 4 x).ne']

/-- The configuration-space differential operator acting on `P : ℝ → ℝ`:
`-P''(x) + ((b / √g) x + 2 √g x^3) P'(x) + ((m + 3 √g - b^2/(4g)) x^2 - (E - b/(2√g))) P(x)`. -/
@[expose]
noncomputable def configDiffOp (g b m E : ℝ) (P : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (deriv P) x +
    ((b / Real.sqrt g) * x + 2 * Real.sqrt g * x ^ 3) * deriv P x +
    ((m + 3 * Real.sqrt g - b ^ 2 / (4 * g)) * x ^ 2 - (E - b / (2 * Real.sqrt g))) * P x

/-- Definitional unfolding of `configDiffOp`. -/
theorem configDiffOp_def (g b m E : ℝ) (P : ℝ → ℝ) (x : ℝ) :
    configDiffOp g b m E P x =
      -deriv (deriv P) x +
        ((b / Real.sqrt g) * x + 2 * Real.sqrt g * x ^ 3) * deriv P x +
        ((m + 3 * Real.sqrt g - b ^ 2 / (4 * g)) * x ^ 2 - (E - b / (2 * Real.sqrt g))) * P x :=
  rfl

/-- Pointwise evaluation formula for `configDiffOp`. -/
@[simp, grind =]
theorem configDiffOp_apply (g b m E : ℝ) (P : ℝ → ℝ) (x : ℝ) :
    configDiffOp g b m E P x =
      -deriv (deriv P) x +
        ((b / Real.sqrt g) * x + 2 * Real.sqrt g * x ^ 3) * deriv P x +
        ((m + 3 * Real.sqrt g - b ^ 2 / (4 * g)) * x ^ 2 - (E - b / (2 * Real.sqrt g))) * P x :=
  rfl

private lemma contDiff_sexticAsymp (g b : ℝ) :
    ContDiff ℝ 2 (sexticAsymp g b 4) := by
  have hfn : sexticAsymp g b 4 = fun x : ℝ ↦
      Real.exp (-(Real.sqrt g / 4) * (x ^ 4 + (b / g) * x ^ 2)) :=
    funext (sexticAsymp_apply g b 4)
  rw [hfn]
  have hid : ContDiff ℝ 2 (fun x : ℝ ↦ x) := contDiff_id
  exact (contDiff_const.mul ((hid.pow 4).add (contDiff_const.mul (hid.pow 2)))).exp

private lemma hasDerivAt_sexticAsymp (g b : ℝ) (hg : 0 < g) (x : ℝ) :
    HasDerivAt (sexticAsymp g b 4)
      (-((b / (2 * Real.sqrt g)) * x + Real.sqrt g * x ^ 3) * sexticAsymp g b 4 x) x := by
  have hsqrt_pos : 0 < Real.sqrt g := Real.sqrt_pos.mpr hg
  have hsqrt_sq : Real.sqrt g * Real.sqrt g = g := Real.mul_self_sqrt hg.le
  have harg : HasDerivAt (fun t : ℝ ↦ -(Real.sqrt g / 4) * (t ^ 4 + (b / g) * t ^ 2))
      (-((b / (2 * Real.sqrt g)) * x + Real.sqrt g * x ^ 3)) x := by
    have h4 : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * x ^ 3) x := by
      simpa using hasDerivAt_pow 4 x
    have h2 : HasDerivAt (fun t : ℝ ↦ (b / g) * t ^ 2) ((b / g) * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul (b / g)
    convert (h4.add h2).const_mul (-(Real.sqrt g / 4)) using 1
    calc
      -((b / (2 * Real.sqrt g)) * x + Real.sqrt g * x ^ 3)
          = -((Real.sqrt g * b / (2 * (Real.sqrt g * Real.sqrt g))) * x + Real.sqrt g * x ^ 3) := by
              field_simp [hsqrt_pos.ne']
      _ = -(Real.sqrt g / 4) * (4 * x ^ 3 + (b / g) * (2 * x)) := by
            rw [hsqrt_sq]
            ring
  have hfn : sexticAsymp g b 4 = fun t : ℝ ↦
      Real.exp (-(Real.sqrt g / 4) * (t ^ 4 + (b / g) * t ^ 2)) :=
    funext (sexticAsymp_apply g b 4)
  rw [hfn]
  convert harg.exp using 1
  ring

/-- Configuration-space differential operator identity: for `0 < g` and `ContDiff ℝ 2 P`,
`-Ψ''(x) + V(x) Ψ(x) - E Ψ(x) = configDiffOp g b m E P x * sexticAsymp g b 4 x` where
`Ψ x = P x * sexticAsymp g b 4 x`. -/
theorem sextic_config_ode {g b m E : ℝ} (hg : 0 < g) {P : ℝ → ℝ} (hP : ContDiff ℝ 2 P)
    (x : ℝ) :
    let Ψ : ℝ → ℝ := fun y ↦ P y * sexticAsymp g b 4 y;
    -deriv (deriv Ψ) x + sexticPotential g b m x * Ψ x - E * Ψ x =
      configDiffOp g b m E P x * sexticAsymp g b 4 x := by
  intro Ψ
  have h2 : (2 : ℕ∞ω) = 1 + 1 := by decide
  have hP_succ : ContDiff ℝ (1 + 1) P := h2 ▸ hP
  have hP_diff : Differentiable ℝ P := hP.differentiable (by decide)
  have hP'_diff : Differentiable ℝ (deriv P) :=
    (contDiff_succ_iff_deriv.mp hP_succ).2.2.differentiable (by decide)
  let u : ℝ → ℝ := fun y ↦ -((b / (2 * Real.sqrt g)) * y + Real.sqrt g * y ^ 3)
  let du : ℝ → ℝ := fun y ↦ -(b / (2 * Real.sqrt g) + 3 * Real.sqrt g * y ^ 2)
  have hu_deriv : ∀ y : ℝ, HasDerivAt u (du y) y := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ ↦ (b / (2 * Real.sqrt g)) * t) (b / (2 * Real.sqrt g)) y := by
      simpa using (hasDerivAt_id y).const_mul (b / (2 * Real.sqrt g))
    have h3 : HasDerivAt (fun t : ℝ ↦ Real.sqrt g * t ^ 3) (Real.sqrt g * (3 * y ^ 2)) y := by
      simpa using (hasDerivAt_pow 3 y).const_mul (Real.sqrt g)
    convert (h1.add h3).neg using 1
    dsimp [du]
    ring
  have hΨ_deriv : ∀ y : ℝ,
      deriv Ψ y = (deriv P y + u y * P y) * sexticAsymp g b 4 y := by
    intro y
    have hd : HasDerivAt Ψ
        (deriv P y * sexticAsymp g b 4 y + P y * (u y * sexticAsymp g b 4 y)) y :=
      (hP_diff y).hasDerivAt.mul (hasDerivAt_sexticAsymp g b hg y)
    rw [hd.deriv]
    ring
  have hΨ_fun : deriv Ψ = fun y : ℝ ↦ (deriv P y + u y * P y) * sexticAsymp g b 4 y :=
    funext hΨ_deriv
  have hinner : HasDerivAt (fun y : ℝ ↦ deriv P y + u y * P y)
      (deriv (deriv P) x + (du x * P x + u x * deriv P x)) x :=
    (hP'_diff x).hasDerivAt.add ((hu_deriv x).mul (hP_diff x).hasDerivAt)
  have hΨ'' : HasDerivAt (deriv Ψ)
      ((deriv (deriv P) x + (du x * P x + u x * deriv P x)) * sexticAsymp g b 4 x +
        (deriv P x + u x * P x) * (u x * sexticAsymp g b 4 x)) x := by
    rw [hΨ_fun]
    exact hinner.mul (hasDerivAt_sexticAsymp g b hg x)
  have hsqrt_pos : 0 < Real.sqrt g := Real.sqrt_pos.mpr hg
  have hsqrt_sq : Real.sqrt g ^ 2 = g := Real.sq_sqrt hg.le
  rw [hΨ''.deriv]
  simp only [Ψ, sexticPotential_apply, configDiffOp_apply, u, du]
  have hu_sq : ((b / (2 * Real.sqrt g)) * x + Real.sqrt g * x ^ 3) ^ 2 =
      (b ^ 2 / (4 * g)) * x ^ 2 + b * x ^ 4 + g * x ^ 6 := by
    calc
      ((b / (2 * Real.sqrt g)) * x + Real.sqrt g * x ^ 3) ^ 2
          = (b ^ 2 / (4 * Real.sqrt g ^ 2)) * x ^ 2 +
              (b * Real.sqrt g / Real.sqrt g) * x ^ 4 + Real.sqrt g ^ 2 * x ^ 6 := by ring
      _ = (b ^ 2 / (4 * g)) * x ^ 2 + b * x ^ 4 + g * x ^ 6 := by
            rw [hsqrt_sq, mul_div_cancel_right₀ _ hsqrt_pos.ne']
  calc
    -((deriv (deriv P) x +
        (-(b / (2 * Real.sqrt g) + 3 * Real.sqrt g * x ^ 2) * P x +
          -((b / (2 * Real.sqrt g)) * x + Real.sqrt g * x ^ 3) * deriv P x)) *
          sexticAsymp g b 4 x +
        (deriv P x + -((b / (2 * Real.sqrt g)) * x + Real.sqrt g * x ^ 3) * P x) *
          (-((b / (2 * Real.sqrt g)) * x + Real.sqrt g * x ^ 3) * sexticAsymp g b 4 x)) +
      (g * x ^ 6 + b * x ^ 4 + m * x ^ 2) * (P x * sexticAsymp g b 4 x) -
      E * (P x * sexticAsymp g b 4 x)
        = (-deriv (deriv P) x +
            ((b / Real.sqrt g) * x + 2 * Real.sqrt g * x ^ 3) * deriv P x +
            ((m + 3 * Real.sqrt g) * x ^ 2 - (E - b / (2 * Real.sqrt g)) -
              ((b / (2 * Real.sqrt g)) * x + Real.sqrt g * x ^ 3) ^ 2 +
              (g * x ^ 6 + b * x ^ 4)) * P x) * sexticAsymp g b 4 x := by
            ring
    _ = (-deriv (deriv P) x +
          ((b / Real.sqrt g) * x + 2 * Real.sqrt g * x ^ 3) * deriv P x +
          ((m + 3 * Real.sqrt g - b ^ 2 / (4 * g)) * x ^ 2 -
            (E - b / (2 * Real.sqrt g))) * P x) * sexticAsymp g b 4 x := by
          rw [hu_sq]
          ring

/-- Every decaying $C^2$ sextic eigenstate `Ψ` has a $C^2$ configuration-space quotient factor
`configFactor g b Ψ` that annihilates `configDiffOp g b m E` everywhere on `ℝ`. -/
theorem configDiffOp_eq_zero_of_eigenstate {g b m E : ℝ} {Ψ : ℝ → ℝ}
    (hΨ : IsSexticEigenstate g b m E Ψ) (hg : 0 < g) :
    ContDiff ℝ 2 (configFactor g b Ψ) ∧
      ∀ x : ℝ, configDiffOp g b m E (configFactor g b Ψ) x = 0 := by
  have hcd : ContDiff ℝ 2 (configFactor g b Ψ) := by
    have hfun : configFactor g b Ψ = fun x ↦ Ψ x / sexticAsymp g b 4 x := rfl
    rw [hfun]
    exact hΨ.1.div (contDiff_sexticAsymp g b) (fun x ↦ (sexticAsymp_pos g b 4 x).ne')
  refine ⟨hcd, fun x ↦ ?_⟩
  have hode := sextic_config_ode (b := b) (m := m) (E := E) hg hcd x
  have hΨ_eq : (fun y ↦ configFactor g b Ψ y * sexticAsymp g b 4 y) = Ψ :=
    funext fun y ↦ (psi_eq_configFactor_mul_sexticAsymp g b Ψ y).symm
  have hΨ_pt : configFactor g b Ψ x * sexticAsymp g b 4 x = Ψ x :=
    (psi_eq_configFactor_mul_sexticAsymp g b Ψ x).symm
  change -deriv (deriv (fun y ↦ configFactor g b Ψ y * sexticAsymp g b 4 y)) x +
      sexticPotential g b m x * (configFactor g b Ψ x * sexticAsymp g b 4 x) -
      E * (configFactor g b Ψ x * sexticAsymp g b 4 x) =
      configDiffOp g b m E (configFactor g b Ψ) x * sexticAsymp g b 4 x at hode
  rw [hΨ_eq, hΨ_pt] at hode
  have hsch : -deriv (deriv Ψ) x + sexticPotential g b m x * Ψ x - E * Ψ x = 0 :=
    sub_eq_zero.mpr (hΨ.2.1 x)
  rw [hsch] at hode
  exact (mul_eq_zero.mp hode.symm).resolve_right (sexticAsymp_pos g b 4 x).ne'

/-! ### 2. Power-Series Energy Polynomials & QES Truncation -/

/-- The `i`-th configuration-space power-series energy polynomial `c_i(E)`. -/
@[expose]
noncomputable def configSeriesPoly (g b m : ℝ) (σ : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 =>
      Polynomial.C (1 / (2 * (1 + 2 * (σ : ℝ)))) *
        (Polynomial.C ((b / Real.sqrt g) * (1 / 2 + (σ : ℝ))) - Polynomial.X)
  | i + 2 =>
      Polynomial.C
          (1 / (2 * ((i + 2 : ℕ) : ℝ) * (2 * ((i + 1 : ℕ) : ℝ) + 1 + 2 * (σ : ℝ)))) *
        ((Polynomial.C ((b / Real.sqrt g) * (2 * ((i + 1 : ℕ) : ℝ) + 1 / 2 + (σ : ℝ))) -
            Polynomial.X) * configSeriesPoly g b m σ (i + 1) +
          Polynomial.C
              (m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * (i : ℝ) + 3 + 2 * (σ : ℝ))) *
            configSeriesPoly g b m σ i)

/-- Definitional unfolding of `configSeriesPoly`. -/
theorem configSeriesPoly_def (g b m : ℝ) (σ i : ℕ) :
    configSeriesPoly g b m σ i =
      match i with
      | 0 => 1
      | 1 =>
          Polynomial.C (1 / (2 * (1 + 2 * (σ : ℝ)))) *
            (Polynomial.C ((b / Real.sqrt g) * (1 / 2 + (σ : ℝ))) - Polynomial.X)
      | j + 2 =>
          Polynomial.C
              (1 / (2 * ((j + 2 : ℕ) : ℝ) * (2 * ((j + 1 : ℕ) : ℝ) + 1 + 2 * (σ : ℝ)))) *
            ((Polynomial.C ((b / Real.sqrt g) * (2 * ((j + 1 : ℕ) : ℝ) + 1 / 2 + (σ : ℝ))) -
                Polynomial.X) * configSeriesPoly g b m σ (j + 1) +
              Polynomial.C
                  (m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * (j : ℝ) + 3 + 2 * (σ : ℝ))) *
                configSeriesPoly g b m σ j) := by
  cases i with
  | zero => rfl
  | succ j => cases j <;> rfl

/-- Zero-index value `configSeriesPoly g b m σ 0 = 1`. -/
@[simp, grind =]
theorem configSeriesPoly_zero (g b m : ℝ) (σ : ℕ) :
    configSeriesPoly g b m σ 0 = 1 :=
  rfl

/-- First-index value `configSeriesPoly g b m σ 1`. -/
@[simp, grind =]
theorem configSeriesPoly_one (g b m : ℝ) (σ : ℕ) :
    configSeriesPoly g b m σ 1 =
      Polynomial.C (1 / (2 * (1 + 2 * (σ : ℝ)))) *
        (Polynomial.C ((b / Real.sqrt g) * (1 / 2 + (σ : ℝ))) - Polynomial.X) :=
  rfl

/-- Recurrence relation for `configSeriesPoly` at index `i + 2`. -/
@[simp, grind =]
theorem configSeriesPoly_add_two (g b m : ℝ) (σ i : ℕ) :
    configSeriesPoly g b m σ (i + 2) =
      Polynomial.C
          (1 / (2 * ((i + 2 : ℕ) : ℝ) * (2 * ((i + 1 : ℕ) : ℝ) + 1 + 2 * (σ : ℝ)))) *
        ((Polynomial.C ((b / Real.sqrt g) * (2 * ((i + 1 : ℕ) : ℝ) + 1 / 2 + (σ : ℝ))) -
            Polynomial.X) * configSeriesPoly g b m σ (i + 1) +
          Polynomial.C
              (m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * (i : ℝ) + 3 + 2 * (σ : ℝ))) *
            configSeriesPoly g b m σ i) :=
  rfl

private lemma natDegree_C_sub_X_le (a : ℝ) :
    (Polynomial.C a - Polynomial.X).natDegree ≤ 1 :=
  (natDegree_sub_le (Polynomial.C a) Polynomial.X).trans
    (max_le (by rw [natDegree_C]; exact zero_le_one) natDegree_X_le)

/-- Upper bound `(configSeriesPoly g b m σ i).natDegree ≤ i` on the energy polynomial degree. -/
theorem configSeriesPoly_natDegree_le (g b m : ℝ) (σ i : ℕ) :
    (configSeriesPoly g b m σ i).natDegree ≤ i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases i with _ | _ | k
    · simp
    · rw [configSeriesPoly_one]
      exact (natDegree_C_mul_le _ _).trans (natDegree_C_sub_X_le _)
    · have hk1 : (configSeriesPoly g b m σ (k + 1)).natDegree ≤ k + 1 := ih (k + 1) (by omega)
      have hk0 : (configSeriesPoly g b m σ k).natDegree ≤ k := ih k (by omega)
      have hterm1_deg :
          ((Polynomial.C
              ((b / Real.sqrt g) * (2 * ((k + 1 : ℕ) : ℝ) + 1 / 2 + (σ : ℝ))) -
              Polynomial.X) * configSeriesPoly g b m σ (k + 1)).natDegree ≤ 1 + (k + 1) :=
        natDegree_mul_le.trans (add_le_add (natDegree_C_sub_X_le _) hk1)
      have hterm2_deg :
          (Polynomial.C
              (m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * (k : ℝ) + 3 + 2 * (σ : ℝ))) *
            configSeriesPoly g b m σ k).natDegree ≤ k :=
        (natDegree_C_mul_le _ _).trans hk0
      calc
        (configSeriesPoly g b m σ (k + 2)).natDegree
            ≤ ((Polynomial.C
                  ((b / Real.sqrt g) * (2 * ((k + 1 : ℕ) : ℝ) + 1 / 2 + (σ : ℝ))) -
                  Polynomial.X) * configSeriesPoly g b m σ (k + 1) +
                Polynomial.C
                    (m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * (k : ℝ) + 3 + 2 * (σ : ℝ))) *
                  configSeriesPoly g b m σ k).natDegree := by
              rw [configSeriesPoly_add_two]
              exact natDegree_C_mul_le _ _
        _ ≤ max
              ((Polynomial.C
                  ((b / Real.sqrt g) * (2 * ((k + 1 : ℕ) : ℝ) + 1 / 2 + (σ : ℝ))) -
                  Polynomial.X) * configSeriesPoly g b m σ (k + 1)).natDegree
              (Polynomial.C
                  (m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * (k : ℝ) + 3 + 2 * (σ : ℝ))) *
                configSeriesPoly g b m σ k).natDegree := natDegree_add_le _ _
        _ ≤ max (1 + (k + 1)) k := max_le_max hterm1_deg hterm2_deg
        _ = k + 2 := by omega

private lemma configSeriesPoly_eval_recurrence (g b m E : ℝ) (σ i : ℕ) :
    2 * ((i + 1 : ℕ) : ℝ) * (2 * (i : ℝ) + 1 + 2 * (σ : ℝ)) *
        (configSeriesPoly g b m σ (i + 1)).eval E -
      ((b / Real.sqrt g) * (2 * (i : ℝ) + 1 / 2 + (σ : ℝ)) - E) *
        (configSeriesPoly g b m σ i).eval E -
      (if i = 0 then 0 else
        (m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * ((i - 1 : ℕ) : ℝ) + 3 + 2 * (σ : ℝ))) *
          (configSeriesPoly g b m σ (i - 1)).eval E) = 0 := by
  cases i with
  | zero =>
    simp only [configSeriesPoly_zero, configSeriesPoly_one, eval_mul, eval_C, eval_sub, eval_X,
      eval_one, ↓reduceIte, CharP.cast_eq_zero, zero_add, mul_one, sub_zero]
    have hden : (2 : ℝ) * (1 + 2 * (σ : ℝ)) ≠ 0 := by positivity
    field_simp [hden]
    ring
  | succ j =>
    simp only [configSeriesPoly_add_two, eval_mul, eval_C, eval_add, eval_sub, eval_X,
      Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hden :
        (2 : ℝ) * ((j + 2 : ℕ) : ℝ) * (2 * ((j + 1 : ℕ) : ℝ) + 1 + 2 * (σ : ℝ)) ≠ 0 := by
      positivity
    field_simp [hden]
    push_cast
    ring

/-- Polynomial divisibility under the QES parameter constraint: for every `k ≥ n_star + 1`,
`configSeriesPoly g b m σ_star (n_star + 1) ∣ configSeriesPoly g b m σ_star k`. -/
theorem configSeriesPoly_dvd_of_ge {g b m : ℝ} {n_star σ_star : ℕ}
    (hqes : IsSexticQesParams g b m n_star σ_star) :
    ∀ k : ℕ, n_star + 1 ≤ k →
      configSeriesPoly g b m σ_star (n_star + 1) ∣ configSeriesPoly g b m σ_star k := by
  have hσ := hqes.1
  have hg := hqes.2.1
  have hqes_div :
      m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * (n_star : ℝ) + 3 + 2 * (σ_star : ℝ)) = 0 :=
    (isSexticQesParams_iff_div hg hσ).mp hqes
  intro k hk
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact dvd_refl _
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      rw [configSeriesPoly_add_two]
      rcases eq_or_lt_of_le (show n_star ≤ j by omega) with rfl | hj_gt
      · rw [hqes_div, map_zero, zero_mul, add_zero]
        exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
      · exact dvd_mul_of_dvd_right
          (dvd_add (dvd_mul_of_dvd_right (ih (j + 1) (by omega) (by omega)) _)
            (dvd_mul_of_dvd_right (ih j (by omega) (by omega)) _)) _

/-- Power-series root truncation under the QES parameter constraint: any root `E` of
`configSeriesPoly g b m σ_star (n_star + 1)` is also a root of `configSeriesPoly g b m σ_star k`
for every `k ≥ n_star + 1`. -/
theorem configSeriesPoly_eval_eq_zero_of_ge {g b m E : ℝ} {n_star σ_star : ℕ}
    (hqes : IsSexticQesParams g b m n_star σ_star)
    (hroot : (configSeriesPoly g b m σ_star (n_star + 1)).eval E = 0) :
    ∀ k : ℕ, n_star + 1 ≤ k → (configSeriesPoly g b m σ_star k).eval E = 0 := by
  intro k hk
  exact eval_eq_zero_of_dvd_of_eval_eq_zero (configSeriesPoly_dvd_of_ge hqes k hk) hroot

private lemma pow_mul_exp_neg_le_cfg (q : ℕ) {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t) :
    t ^ q * Real.exp (-a * t) ≤ (q / a : ℝ) ^ q := by
  cases q with
  | zero =>
    simp only [pow_zero, one_mul, CharP.cast_eq_zero, zero_div]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  | succ k =>
    have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hu_exp : a * t / (k + 1 : ℕ) ≤ Real.exp (a * t / (k + 1 : ℕ)) :=
      le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)
    have hpow : (a * t / (k + 1 : ℕ)) ^ (k + 1) ≤ Real.exp (a * t) := by
      calc
        (a * t / (k + 1 : ℕ)) ^ (k + 1)
            ≤ (Real.exp (a * t / (k + 1 : ℕ))) ^ (k + 1) :=
                pow_le_pow_left₀ (by positivity) hu_exp (k + 1)
        _ = Real.exp ((k + 1 : ℕ) * (a * t / (k + 1 : ℕ))) :=
            (Real.exp_nat_mul _ (k + 1)).symm
        _ = Real.exp (a * t) := by rw [mul_div_cancel₀ _ hk_pos.ne']
    calc
      t ^ (k + 1) * Real.exp (-a * t)
          = ((k + 1 : ℕ) / a : ℝ) ^ (k + 1) *
              ((a * t / (k + 1 : ℕ)) ^ (k + 1) * Real.exp (-a * t)) := by
              rw [div_pow, div_pow, mul_pow]
              field_simp [ha.ne', hk_pos.ne']
      _ ≤ ((k + 1 : ℕ) / a : ℝ) ^ (k + 1) * (Real.exp (a * t) * Real.exp (-a * t)) := by
            gcongr
      _ = ((k + 1 : ℕ) / a : ℝ) ^ (k + 1) := by
            rw [← Real.exp_add, show a * t + -a * t = 0 by ring, Real.exp_zero, mul_one]

private lemma exists_poly_mul_sexticAsymp_bound {g : ℝ} (hg : 0 < g) (b : ℝ) (R : ℝ[X]) :
    ∃ C > 0, ∃ a > 0, ∀ x : ℝ, |R.eval x * sexticAsymp g b 4 x| ≤ C * Real.exp (-a * |x|) := by
  have hsqrt : 0 < Real.sqrt g := Real.sqrt_pos.mpr hg
  let κ : ℝ := Real.sqrt g / 2
  have hκ : 0 < κ := by positivity
  let c : ℝ := b / g
  let C₀ : ℝ := Real.exp ((Real.sqrt g / 4) * ((c ^ 2 + 3) / 2))
  have hC₀ : 0 < C₀ := Real.exp_pos _
  have hA : ∀ x : ℝ, sexticAsymp g b 4 x ≤ C₀ * Real.exp (-κ * |x|) := by
    intro x
    have hpoly : 2 * |x| - (c ^ 2 + 3) / 2 ≤ x ^ 4 + c * x ^ 2 := by
      have h1 : 0 ≤ (x ^ 2 + c) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ (x ^ 2 - 1) ^ 2 := sq_nonneg _
      have h3 : 0 ≤ (|x| - 1) ^ 2 := sq_nonneg _
      have habs2 : |x| ^ 2 = x ^ 2 := sq_abs x
      nlinarith
    have hexp_le :
        -(Real.sqrt g / 4) * (x ^ 4 + c * x ^ 2) ≤
          (Real.sqrt g / 4) * ((c ^ 2 + 3) / 2) + -κ * |x| := by
      have hrate : 0 < Real.sqrt g / 4 := by positivity
      dsimp [κ]
      nlinarith
    calc
      sexticAsymp g b 4 x
          = Real.exp (-(Real.sqrt g / 4) * (x ^ 4 + c * x ^ 2)) := rfl
      _ ≤ Real.exp ((Real.sqrt g / 4) * ((c ^ 2 + 3) / 2) + -κ * |x|) :=
            Real.exp_le_exp.mpr hexp_le
      _ = C₀ * Real.exp (-κ * |x|) := Real.exp_add _ _
  have ha : 0 < κ / 2 := by positivity
  let M : ℝ := ∑ k ∈ Finset.range (R.natDegree + 1), |R.coeff k| * (k / (κ / 2) : ℝ) ^ k
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun k _ ↦ by positivity
  refine ⟨C₀ * (M + 1), by positivity, κ / 2, ha, fun x ↦ ?_⟩
  have hR_bound : |R.eval x| * Real.exp (-(κ / 2) * |x|) ≤ M + 1 := by
    rw [R.eval_eq_sum_range]
    have hexp_abs : |Real.exp (-(κ / 2) * |x|)| = Real.exp (-(κ / 2) * |x|) :=
      abs_of_pos (Real.exp_pos _)
    calc
      |∑ k ∈ Finset.range (R.natDegree + 1), R.coeff k * x ^ k| * Real.exp (-(κ / 2) * |x|)
          = |∑ k ∈ Finset.range (R.natDegree + 1), R.coeff k * x ^ k| *
              |Real.exp (-(κ / 2) * |x|)| := by
            rw [hexp_abs]
      _ = |(∑ k ∈ Finset.range (R.natDegree + 1), R.coeff k * x ^ k) *
              Real.exp (-(κ / 2) * |x|)| :=
            (abs_mul _ _).symm
      _ = |∑ k ∈ Finset.range (R.natDegree + 1),
              R.coeff k * x ^ k * Real.exp (-(κ / 2) * |x|)| := by
            rw [Finset.sum_mul]
      _ ≤ ∑ k ∈ Finset.range (R.natDegree + 1),
            |R.coeff k * x ^ k * Real.exp (-(κ / 2) * |x|)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.range (R.natDegree + 1),
            |R.coeff k| * (|x| ^ k * Real.exp (-(κ / 2) * |x|)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [abs_mul, abs_mul, abs_pow, hexp_abs]
          ring
      _ ≤ ∑ k ∈ Finset.range (R.natDegree + 1), |R.coeff k| * (k / (κ / 2) : ℝ) ^ k := by
          gcongr with k _
          exact pow_mul_exp_neg_le_cfg k ha (abs_nonneg x)
      _ ≤ M + 1 := by
          dsimp [M]
          linarith
  have hA_pos : 0 < sexticAsymp g b 4 x := sexticAsymp_pos g b 4 x
  rw [abs_mul, abs_of_pos hA_pos]
  calc
    |R.eval x| * sexticAsymp g b 4 x
        ≤ |R.eval x| * (C₀ * Real.exp (-κ * |x|)) :=
            mul_le_mul_of_nonneg_left (hA x) (abs_nonneg _)
    _ = C₀ * (|R.eval x| * Real.exp (-(κ / 2) * |x|)) * Real.exp (-(κ / 2) * |x|) := by
          have hexp : Real.exp (-κ * |x|) =
              Real.exp (-(κ / 2) * |x|) * Real.exp (-(κ / 2) * |x|) := by
            rw [← Real.exp_add]
            ring_nf
          rw [hexp]
          ring
    _ ≤ C₀ * (M + 1) * Real.exp (-(κ / 2) * |x|) := by
          gcongr

/-- **Exact QES eigenstate construction from configuration-space power series**: for any `0 < g`,
`σ_star ∈ {0, 1}`, `IsSexticQesParams g b m n_star σ_star`, and root `E` of
`configSeriesPoly g b m σ_star (n_star + 1)`, the truncated polynomial
`Q = ∑ i ∈ range (n_star + 1), C ((configSeriesPoly g b m σ_star i).eval E) * X ^ i` yields a
nontrivial parity-adapted decaying eigenstate
`Ψ x = x ^ σ_star * Q.eval (x ^ 2) * sexticAsymp g b 4 x` with `Q.eval 0 = 1`, `Ψ ≠ 0`, and
`Ψ (-x) = (-1) ^ σ_star * Ψ x`. -/
theorem isSexticEigenstate_of_configSeriesPoly_root {g b m E : ℝ} {n_star σ_star : ℕ}
    (hg : 0 < g) (hσ : σ_star = 0 ∨ σ_star = 1)
    (hqes : IsSexticQesParams g b m n_star σ_star)
    (hroot : (configSeriesPoly g b m σ_star (n_star + 1)).eval E = 0) :
    let Q : ℝ[X] := ∑ i ∈ Finset.range (n_star + 1),
      Polynomial.C ((configSeriesPoly g b m σ_star i).eval E) * Polynomial.X ^ i
    let Ψ : ℝ → ℝ := fun x ↦ x ^ σ_star * Q.eval (x ^ 2) * sexticAsymp g b 4 x
    IsSexticEigenstate g b m E Ψ ∧ Q.eval 0 = 1 ∧ Ψ ≠ 0 ∧
      ∀ x : ℝ, Ψ (-x) = (-1 : ℝ) ^ σ_star * Ψ x := by
  intro Q Ψ
  let c : ℕ → ℝ := fun i ↦ (configSeriesPoly g b m σ_star i).eval E
  let P_poly : ℝ[X] := Polynomial.X ^ σ_star * Q.comp (Polynomial.X ^ 2)
  have hP_eval : ∀ x : ℝ, P_poly.eval x = x ^ σ_star * Q.eval (x ^ 2) := fun x ↦ by
    simp [P_poly]
  have hP_sum : ∀ x : ℝ,
      P_poly.eval x = ∑ i ∈ Finset.range (n_star + 1), c i * x ^ (2 * i + σ_star) := by
    intro x
    rw [hP_eval, ← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X, c]
    rw [← pow_mul, pow_add]
    ring
  have hP_fun : (fun y : ℝ ↦ P_poly.eval y) =
      fun y : ℝ ↦ ∑ i ∈ Finset.range (n_star + 1), c i * y ^ (2 * i + σ_star) :=
    funext hP_sum
  have hcd_P : ContDiff ℝ 2 (fun x : ℝ ↦ P_poly.eval x) := by
    rw [hP_fun]
    exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow _)
  have hΨ_eq : Ψ = fun x : ℝ ↦ P_poly.eval x * sexticAsymp g b 4 x :=
    funext fun x ↦ by rw [hP_eval x]
  have hcd_Ψ : ContDiff ℝ 2 Ψ := by
    rw [hΨ_eq]
    exact hcd_P.mul (contDiff_sexticAsymp g b)
  have hd1 : ∀ y : ℝ,
      deriv (fun z : ℝ ↦ P_poly.eval z) y =
        ∑ i ∈ Finset.range (n_star + 1),
          c i * ((2 * i + σ_star : ℕ) : ℝ) * y ^ (2 * i + σ_star - 1) := by
    intro y
    rw [hP_fun]
    have hterm : ∀ i ∈ Finset.range (n_star + 1),
        HasDerivAt (fun z : ℝ ↦ c i * z ^ (2 * i + σ_star))
          (c i * ((2 * i + σ_star : ℕ) : ℝ) * y ^ (2 * i + σ_star - 1)) y := by
      intro i _
      convert (hasDerivAt_pow (2 * i + σ_star) y).const_mul (c i) using 1
      ring
    have hsum_fn :
        (∑ i ∈ Finset.range (n_star + 1), fun z : ℝ ↦ c i * z ^ (2 * i + σ_star)) =
          fun y : ℝ ↦ ∑ i ∈ Finset.range (n_star + 1), c i * y ^ (2 * i + σ_star) :=
      funext fun z ↦ Finset.sum_apply z _ _
    have hd := (HasDerivAt.sum hterm).deriv
    rw [hsum_fn] at hd
    exact hd
  have hode_P : ∀ x : ℝ, configDiffOp g b m E (fun y ↦ P_poly.eval y) x = 0 := by
    intro x
    have hd2 :
        deriv (deriv (fun z : ℝ ↦ P_poly.eval z)) x =
          ∑ i ∈ Finset.range (n_star + 1),
            c i * ((2 * i + σ_star : ℕ) : ℝ) * ((2 * i + σ_star - 1 : ℕ) : ℝ) *
              x ^ (2 * i + σ_star - 2) := by
      rw [funext hd1]
      have hterm : ∀ i ∈ Finset.range (n_star + 1),
          HasDerivAt
            (fun z : ℝ ↦ c i * ((2 * i + σ_star : ℕ) : ℝ) * z ^ (2 * i + σ_star - 1))
            (c i * ((2 * i + σ_star : ℕ) : ℝ) * ((2 * i + σ_star - 1 : ℕ) : ℝ) *
              x ^ (2 * i + σ_star - 2)) x := by
        intro i _
        convert (hasDerivAt_pow (2 * i + σ_star - 1) x).const_mul
          (c i * ((2 * i + σ_star : ℕ) : ℝ)) using 1
        have hsub : 2 * i + σ_star - 1 - 1 = 2 * i + σ_star - 2 := by omega
        rw [hsub]
        ring
      have hsum_fn :
          (∑ i ∈ Finset.range (n_star + 1),
              fun z : ℝ ↦ c i * ((2 * i + σ_star : ℕ) : ℝ) * z ^ (2 * i + σ_star - 1)) =
            fun y : ℝ ↦ ∑ i ∈ Finset.range (n_star + 1),
              c i * ((2 * i + σ_star : ℕ) : ℝ) * y ^ (2 * i + σ_star - 1) :=
        funext fun z ↦ Finset.sum_apply z _ _
      have hd := (HasDerivAt.sum hterm).deriv
      rw [hsum_fn] at hd
      exact hd
    let g₂ : ℕ → ℝ := fun i ↦
      -(c i * ((2 * i + σ_star : ℕ) : ℝ) * ((2 * i + σ_star - 1 : ℕ) : ℝ) *
        x ^ (2 * i + σ_star - 2))
    have hg₂_zero : g₂ 0 = 0 := by
      dsimp [g₂]
      rcases hσ with rfl | rfl <;> simp
    have hg₂_top : g₂ (n_star + 1) = 0 := by
      dsimp [g₂]
      have hc_top : c (n_star + 1) = 0 := hroot
      rw [hc_top]
      ring
    have hg₂_succ : ∀ i : ℕ,
        g₂ (i + 1) =
          -(2 * ((i + 1 : ℕ) : ℝ) * (2 * (i : ℝ) + 1 + 2 * (σ_star : ℝ)) * c (i + 1)) *
            x ^ (2 * i + σ_star) := by
      intro i
      dsimp [g₂]
      have hpow : x ^ (2 * (i + 1) + σ_star - 2) = x ^ (2 * i + σ_star) := by
        congr 1
        omega
      rw [hpow]
      rcases hσ with rfl | rfl
      · have hsub : 2 * (i + 1) + 0 - 1 = 2 * i + 1 := by omega
        rw [hsub]
        push_cast
        ring
      · have hsub : 2 * (i + 1) + 1 - 1 = 2 * i + 2 := by omega
        rw [hsub]
        push_cast
        ring
    have hsum_d2 : -deriv (deriv (fun z : ℝ ↦ P_poly.eval z)) x =
        ∑ i ∈ Finset.range (n_star + 1),
          -(2 * ((i + 1 : ℕ) : ℝ) * (2 * (i : ℝ) + 1 + 2 * (σ_star : ℝ)) * c (i + 1)) *
            x ^ (2 * i + σ_star) := by
      rw [hd2, ← Finset.sum_neg_distrib]
      have hshift : ∑ i ∈ Finset.range (n_star + 1), g₂ i =
          ∑ i ∈ Finset.range (n_star + 1), g₂ (i + 1) := by
        have hs1 := Finset.sum_range_succ g₂ (n_star + 1)
        have hs2 := Finset.sum_range_succ' g₂ (n_star + 1)
        rw [hg₂_top, add_zero] at hs1
        rw [hg₂_zero, add_zero] at hs2
        exact hs1.symm.trans hs2
      change ∑ i ∈ Finset.range (n_star + 1), g₂ i = _
      rw [hshift]
      exact Finset.sum_congr rfl fun i _ ↦ hg₂_succ i
    have hmul_x : ∀ k : ℕ, x * ((k : ℝ) * x ^ (k - 1)) = (k : ℝ) * x ^ k := by
      intro k
      cases k with
      | zero => simp
      | succ k' =>
        rw [Nat.add_sub_cancel]
        ring
    have hmul_x3 : ∀ k : ℕ, x ^ 3 * ((k : ℝ) * x ^ (k - 1)) = (k : ℝ) * x ^ (k + 2) := by
      intro k
      cases k with
      | zero => simp
      | succ k' =>
        rw [Nat.add_sub_cancel]
        ring
    have hsum_mid :
        ((b / Real.sqrt g) * x + 2 * Real.sqrt g * x ^ 3) * deriv (fun z : ℝ ↦ P_poly.eval z) x +
          ((m + 3 * Real.sqrt g - b ^ 2 / (4 * g)) * x ^ 2 - (E - b / (2 * Real.sqrt g))) *
            P_poly.eval x =
        (∑ i ∈ Finset.range (n_star + 1),
          ((b / Real.sqrt g) * (2 * (i : ℝ) + 1 / 2 + (σ_star : ℝ)) - E) * c i *
            x ^ (2 * i + σ_star)) +
        ∑ i ∈ Finset.range (n_star + 1),
          (m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * (i : ℝ) + 3 + 2 * (σ_star : ℝ))) * c i *
            x ^ (2 * i + σ_star + 2) := by
      rw [hd1 x, hP_sum x, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hx1 : x * (((2 * i + σ_star : ℕ) : ℝ) * x ^ (2 * i + σ_star - 1)) =
          ((2 * i + σ_star : ℕ) : ℝ) * x ^ (2 * i + σ_star) :=
        hmul_x (2 * i + σ_star)
      have hx3 : x ^ 3 * (((2 * i + σ_star : ℕ) : ℝ) * x ^ (2 * i + σ_star - 1)) =
          ((2 * i + σ_star : ℕ) : ℝ) * x ^ (2 * i + σ_star + 2) :=
        hmul_x3 (2 * i + σ_star)
      have hp2 : x ^ 2 * x ^ (2 * i + σ_star) = x ^ (2 * i + σ_star + 2) := by ring
      calc
        ((b / Real.sqrt g) * x + 2 * Real.sqrt g * x ^ 3) *
            (c i * ((2 * i + σ_star : ℕ) : ℝ) * x ^ (2 * i + σ_star - 1)) +
          ((m + 3 * Real.sqrt g - b ^ 2 / (4 * g)) * x ^ 2 - (E - b / (2 * Real.sqrt g))) *
            (c i * x ^ (2 * i + σ_star))
            = (b / Real.sqrt g) * c i *
                  (x * (((2 * i + σ_star : ℕ) : ℝ) * x ^ (2 * i + σ_star - 1))) +
                2 * Real.sqrt g * c i *
                  (x ^ 3 * (((2 * i + σ_star : ℕ) : ℝ) * x ^ (2 * i + σ_star - 1))) +
                (m + 3 * Real.sqrt g - b ^ 2 / (4 * g)) * c i * (x ^ 2 * x ^ (2 * i + σ_star)) -
                (E - b / (2 * Real.sqrt g)) * c i * x ^ (2 * i + σ_star) := by ring
        _ = (b / Real.sqrt g) * c i * (((2 * i + σ_star : ℕ) : ℝ) * x ^ (2 * i + σ_star)) +
              2 * Real.sqrt g * c i * (((2 * i + σ_star : ℕ) : ℝ) * x ^ (2 * i + σ_star + 2)) +
              (m + 3 * Real.sqrt g - b ^ 2 / (4 * g)) * c i * x ^ (2 * i + σ_star + 2) -
              (E - b / (2 * Real.sqrt g)) * c i * x ^ (2 * i + σ_star) := by
              rw [hx1, hx3, hp2]
        _ = ((b / Real.sqrt g) * (2 * (i : ℝ) + 1 / 2 + (σ_star : ℝ)) - E) * c i *
                x ^ (2 * i + σ_star) +
              (m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * (i : ℝ) + 3 + 2 * (σ_star : ℝ))) * c i *
                x ^ (2 * i + σ_star + 2) := by
              push_cast
              ring
    let h_up : ℕ → ℝ := fun i ↦
      (m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * (i : ℝ) + 3 + 2 * (σ_star : ℝ))) * c i *
        x ^ (2 * i + σ_star + 2)
    let h_dn : ℕ → ℝ := fun i ↦
      (if i = 0 then 0 else
        (m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * ((i - 1 : ℕ) : ℝ) + 3 + 2 * (σ_star : ℝ))) *
          c (i - 1)) * x ^ (2 * i + σ_star)
    have hqes_div :
        m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * (n_star : ℝ) + 3 + 2 * (σ_star : ℝ)) = 0 :=
      (isSexticQesParams_iff_div hg hσ).mp hqes
    have h_up_top : h_up n_star = 0 := by
      dsimp [h_up]
      rw [hqes_div]
      ring
    have hsum_up_dn :
        ∑ i ∈ Finset.range (n_star + 1), h_up i = ∑ i ∈ Finset.range (n_star + 1), h_dn i := by
      have hs1 : ∑ i ∈ Finset.range (n_star + 1), h_up i = ∑ i ∈ Finset.range n_star, h_up i := by
        rw [Finset.sum_range_succ, h_up_top, add_zero]
      have hs2 : ∑ i ∈ Finset.range (n_star + 1), h_dn i =
          ∑ i ∈ Finset.range n_star, h_dn (i + 1) := by
        rw [Finset.sum_range_succ']
        have h0 : h_dn 0 = 0 := by
          dsimp [h_dn]
          exact zero_mul _
        rw [h0, add_zero]
      rw [hs1, hs2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [h_up, h_dn]
      have hp : 2 * (i + 1) + σ_star = 2 * i + σ_star + 2 := by omega
      rw [hp]
    rw [configDiffOp_apply, hsum_d2, add_assoc, hsum_mid]
    change (∑ i ∈ Finset.range (n_star + 1),
        -(2 * ((i + 1 : ℕ) : ℝ) * (2 * (i : ℝ) + 1 + 2 * (σ_star : ℝ)) * c (i + 1)) *
          x ^ (2 * i + σ_star)) +
      ((∑ i ∈ Finset.range (n_star + 1),
        ((b / Real.sqrt g) * (2 * (i : ℝ) + 1 / 2 + (σ_star : ℝ)) - E) * c i *
          x ^ (2 * i + σ_star)) +
      ∑ i ∈ Finset.range (n_star + 1), h_up i) = 0
    rw [hsum_up_dn, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    dsimp [h_dn]
    have hrec := configSeriesPoly_eval_recurrence g b m E σ_star i
    change 2 * ((i + 1 : ℕ) : ℝ) * (2 * (i : ℝ) + 1 + 2 * (σ_star : ℝ)) * c (i + 1) -
        ((b / Real.sqrt g) * (2 * (i : ℝ) + 1 / 2 + (σ_star : ℝ)) - E) * c i -
        (if i = 0 then 0 else
          (m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * ((i - 1 : ℕ) : ℝ) + 3 + 2 * (σ_star : ℝ))) *
            c (i - 1)) = 0 at hrec
    calc
      -(2 * ((i + 1 : ℕ) : ℝ) * (2 * (i : ℝ) + 1 + 2 * (σ_star : ℝ)) * c (i + 1)) *
          x ^ (2 * i + σ_star) +
        (((b / Real.sqrt g) * (2 * (i : ℝ) + 1 / 2 + (σ_star : ℝ)) - E) * c i *
            x ^ (2 * i + σ_star) +
          (if i = 0 then 0 else
            (m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * ((i - 1 : ℕ) : ℝ) + 3 + 2 * (σ_star : ℝ))) *
              c (i - 1)) * x ^ (2 * i + σ_star))
          = -(2 * ((i + 1 : ℕ) : ℝ) * (2 * (i : ℝ) + 1 + 2 * (σ_star : ℝ)) * c (i + 1) -
              ((b / Real.sqrt g) * (2 * (i : ℝ) + 1 / 2 + (σ_star : ℝ)) - E) * c i -
              (if i = 0 then 0 else
                (m - b ^ 2 / (4 * g) +
                  Real.sqrt g * (4 * ((i - 1 : ℕ) : ℝ) + 3 + 2 * (σ_star : ℝ))) * c (i - 1))) *
              x ^ (2 * i + σ_star) := by ring
      _ = 0 := by rw [hrec, neg_zero, zero_mul]
  have hsch : ∀ x : ℝ, -deriv (deriv Ψ) x + sexticPotential g b m x * Ψ x = E * Ψ x := by
    intro x
    have hode := sextic_config_ode (b := b) (m := m) (E := E) hg hcd_P x
    have hΨ_pt : P_poly.eval x * sexticAsymp g b 4 x = Ψ x := by
      dsimp [Ψ]
      rw [hP_eval x]
    change -deriv (deriv (fun y ↦ P_poly.eval y * sexticAsymp g b 4 y)) x +
        sexticPotential g b m x * (P_poly.eval x * sexticAsymp g b 4 x) -
        E * (P_poly.eval x * sexticAsymp g b 4 x) =
        configDiffOp g b m E (fun y ↦ P_poly.eval y) x * sexticAsymp g b 4 x at hode
    rw [← hΨ_eq, hΨ_pt, hode_P x, zero_mul] at hode
    exact sub_eq_zero.mp hode
  have hdecay : ∃ C > 0, ∃ a > 0, ∀ x : ℝ,
      |Ψ x| ≤ C * Real.exp (-a * |x|) ∧ |deriv Ψ x| ≤ C * Real.exp (-a * |x|) := by
    obtain ⟨C₁, hC₁, a₁, ha₁, hb₁⟩ := exists_poly_mul_sexticAsymp_bound hg b P_poly
    let D_poly : ℝ[X] :=
      (∑ i ∈ Finset.range (n_star + 1),
        Polynomial.C (c i * ((2 * i + σ_star : ℕ) : ℝ)) *
          Polynomial.X ^ (2 * i + σ_star - 1)) -
        (Polynomial.C (b / (2 * Real.sqrt g)) * Polynomial.X +
          Polynomial.C (Real.sqrt g) * Polynomial.X ^ 3) * P_poly
    obtain ⟨C₂, hC₂, a₂, ha₂, hb₂⟩ := exists_poly_mul_sexticAsymp_bound hg b D_poly
    have hderiv_eq : ∀ x : ℝ, deriv Ψ x = D_poly.eval x * sexticAsymp g b 4 x := by
      intro x
      have hP_at : HasDerivAt (fun y : ℝ ↦ P_poly.eval y)
          (deriv (fun y : ℝ ↦ P_poly.eval y) x) x :=
        (hcd_P.differentiable (by decide) x).hasDerivAt
      have hd : HasDerivAt Ψ
          (deriv (fun y : ℝ ↦ P_poly.eval y) x * sexticAsymp g b 4 x +
            P_poly.eval x * (-((b / (2 * Real.sqrt g)) * x + Real.sqrt g * x ^ 3) *
              sexticAsymp g b 4 x)) x := by
        rw [hΨ_eq]
        exact hP_at.mul (hasDerivAt_sexticAsymp g b hg x)
      have hsum_eval :
          (∑ i ∈ Finset.range (n_star + 1),
            Polynomial.C (c i * ((2 * i + σ_star : ℕ) : ℝ)) *
              Polynomial.X ^ (2 * i + σ_star - 1)).eval x =
            ∑ i ∈ Finset.range (n_star + 1),
              c i * ((2 * i + σ_star : ℕ) : ℝ) * x ^ (2 * i + σ_star - 1) := by
        rw [← Polynomial.coe_evalRingHom, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp
      rw [hd.deriv, hd1 x]
      simp only [D_poly, eval_sub, eval_mul, eval_add, eval_C, eval_X, eval_pow, hsum_eval]
      ring
    let C : ℝ := max C₁ C₂
    let a : ℝ := min a₁ a₂
    have hC : 0 < C := lt_of_lt_of_le hC₁ (le_max_left _ _)
    have ha : 0 < a := lt_min ha₁ ha₂
    refine ⟨C, hC, a, ha, fun x ↦ ?_⟩
    have hexp1 : Real.exp (-a₁ * |x|) ≤ Real.exp (-a * |x|) :=
      Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (abs_nonneg x))
    have hexp2 : Real.exp (-a₂ * |x|) ≤ Real.exp (-a * |x|) :=
      Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (abs_nonneg x))
    refine ⟨?_, ?_⟩
    · rw [hΨ_eq]
      exact (hb₁ x).trans (mul_le_mul (le_max_left _ _) hexp1 (Real.exp_pos _).le hC.le)
    · rw [hderiv_eq x]
      exact (hb₂ x).trans (mul_le_mul (le_max_right _ _) hexp2 (Real.exp_pos _).le hC.le)
  have hQ0 : Q.eval 0 = 1 := by
    dsimp [Q]
    rw [← Polynomial.coe_evalRingHom, map_sum, Finset.sum_range_succ']
    have h0 : ∑ k ∈ Finset.range n_star,
        (Polynomial.evalRingHom 0)
          (Polynomial.C ((configSeriesPoly g b m σ_star (k + 1)).eval E) *
            Polynomial.X ^ (k + 1)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp
    rw [h0, zero_add]
    simp
  have hΨ_ne : Ψ ≠ 0 := by
    have hcont : Continuous (fun x : ℝ ↦ Q.eval (x ^ 2)) :=
      Q.continuous.comp (continuous_pow 2)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont.continuousAt 1 zero_lt_one
    let x₀ : ℝ := min (1 / 2) (δ / 2)
    have hx₀_pos : 0 < x₀ := lt_min (by norm_num) (by positivity)
    have hx₀_lt : dist x₀ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx₀_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hQ_pos : 0 < Q.eval (x₀ ^ 2) := by
      have hd := hδ hx₀_lt
      rw [Real.dist_eq, show (0 : ℝ) ^ 2 = 0 by norm_num, hQ0, abs_sub_lt_iff] at hd
      linarith
    have hΨ_pos : 0 < Ψ x₀ :=
      mul_pos (mul_pos (pow_pos hx₀_pos σ_star) hQ_pos) (sexticAsymp_pos g b 4 x₀)
    intro h0
    have hval : Ψ x₀ = 0 := congrFun h0 x₀
    linarith
  have hparity : ∀ x : ℝ, Ψ (-x) = (-1 : ℝ) ^ σ_star * Ψ x := by
    intro x
    dsimp only [Ψ]
    rw [neg_pow, neg_sq, sexticAsymp_even]
    ring
  exact ⟨⟨hcd_Ψ, hsch, hdecay⟩, hQ0, hΨ_ne, hparity⟩

/-! ### 3. Reverse-Recurrence Duality & Bessis Energy Polynomial Equivalence -/

/-- The configuration-space moment-equation step operator at index `i`:
`2 * (i + 1) * (2 * i + 1 + 2 * σ) * c_next - ((b / √g) * (2 * i + 1 / 2 + σ) - E) * c_curr -
(if i = 0 then 0 else (m - b^2 / (4 * g) + √g * (4 * (i - 1) + 3 + 2 * σ)) * c_prev)`. -/
@[expose]
noncomputable def configMomentStep (g b m E : ℝ) (σ i : ℕ)
    (c_prev c_curr c_next : ℝ) : ℝ :=
  2 * ((i + 1 : ℕ) : ℝ) * (2 * (i : ℝ) + 1 + 2 * (σ : ℝ)) * c_next -
    ((b / Real.sqrt g) * (2 * (i : ℝ) + 1 / 2 + (σ : ℝ)) - E) * c_curr -
    (if i = 0 then 0 else
      (m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * ((i - 1 : ℕ) : ℝ) + 3 + 2 * (σ : ℝ))) *
        c_prev)

/-- Definitional unfolding of `configMomentStep`. -/
theorem configMomentStep_def (g b m E : ℝ) (σ i : ℕ) (c_prev c_curr c_next : ℝ) :
    configMomentStep g b m E σ i c_prev c_curr c_next =
      2 * ((i + 1 : ℕ) : ℝ) * (2 * (i : ℝ) + 1 + 2 * (σ : ℝ)) * c_next -
        ((b / Real.sqrt g) * (2 * (i : ℝ) + 1 / 2 + (σ : ℝ)) - E) * c_curr -
        (if i = 0 then 0 else
          (m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * ((i - 1 : ℕ) : ℝ) + 3 + 2 * (σ : ℝ))) *
            c_prev) :=
  rfl

/-- Pointwise evaluation formula for `configMomentStep`. -/
@[simp, grind =]
theorem configMomentStep_apply (g b m E : ℝ) (σ i : ℕ) (c_prev c_curr c_next : ℝ) :
    configMomentStep g b m E σ i c_prev c_curr c_next =
      2 * ((i + 1 : ℕ) : ℝ) * (2 * (i : ℝ) + 1 + 2 * (σ : ℝ)) * c_next -
        ((b / Real.sqrt g) * (2 * (i : ℝ) + 1 / 2 + (σ : ℝ)) - E) * c_curr -
        (if i = 0 then 0 else
          (m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * ((i - 1 : ℕ) : ℝ) + 3 + 2 * (σ : ℝ))) *
            c_prev) :=
  rfl

/-- Vanishing of `configMomentStep` along the evaluated configuration-space power-series
energy polynomials `(configSeriesPoly g b m σ i).eval E`. -/
theorem configMomentStep_eval_configSeriesPoly (g b m E : ℝ) (σ i : ℕ) :
    configMomentStep g b m E σ i
      ((configSeriesPoly g b m σ (i - 1)).eval E)
      ((configSeriesPoly g b m σ i).eval E)
      ((configSeriesPoly g b m σ (i + 1)).eval E) = 0 := by
  rw [configMomentStep_apply]
  exact configSeriesPoly_eval_recurrence g b m E σ i

/-- Index-reversal transposition `(k - 1, k, k + 1) ↔ (k + 1, k, k - 1)` between
`configMomentStep` and the Bessis moment recurrence for `1 ≤ k`. -/
theorem configMomentStep_reversal (g b m E : ℝ) (σ : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (c_prev c_curr c_next : ℝ) :
    configMomentStep g b m E σ k c_prev c_curr c_next =
      (2 * ((k + 1 : ℕ) : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) - 1 + 2 * (σ : ℝ))) * c_next +
        (E - (b / Real.sqrt g) * (2 * (k : ℝ) + 1 / 2 + (σ : ℝ))) * c_curr -
        (m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * ((k - 1 : ℕ) : ℝ) + 3 + 2 * (σ : ℝ))) *
          c_prev := by
  rw [configMomentStep_apply]
  split_ifs
  · omega
  · push_cast
    ring

/-- Discrete summation-by-parts (adjoint) identity pairing `configMomentStep` with the Bessis
moment recurrence over `k ∈ Finset.range (n_star + 1)`. -/
theorem configMomentStep_bessis_adjoint (g b m E : ℝ) (σ n_star : ℕ) (c v : ℕ → ℝ) :
    ∑ k ∈ Finset.range (n_star + 1),
      v k * configMomentStep g b m E σ k (c (k - 1)) (c k) (c (k + 1)) =
      2 * ((n_star + 1 : ℕ) : ℝ) * (2 * (n_star : ℝ) + 1 + 2 * (σ : ℝ)) *
          v n_star * c (n_star + 1) +
        (m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * (n_star : ℝ) + 3 + 2 * (σ : ℝ))) *
          v (n_star + 1) * c n_star -
      ∑ ρ ∈ Finset.range (n_star + 1),
        ((m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * (ρ : ℝ) + 3 + 2 * (σ : ℝ))) * v (ρ + 1) -
          (E - (b / Real.sqrt g) * (2 * (ρ : ℝ) + 1 / 2 + (σ : ℝ))) * v ρ -
          2 * (ρ : ℝ) * (2 * (ρ : ℝ) - 1 + 2 * (σ : ℝ)) * v (ρ - 1)) * c ρ := by
  induction n_star with
  | zero =>
    simp [configMomentStep_apply]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (n + 1)]
    have hstep :
        configMomentStep g b m E σ (n + 1) (c n) (c (n + 1)) (c (n + 2)) =
          2 * ((n + 2 : ℕ) : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) + 1 + 2 * (σ : ℝ)) * c (n + 2) -
            ((b / Real.sqrt g) * (2 * ((n + 1 : ℕ) : ℝ) + 1 / 2 + (σ : ℝ)) - E) * c (n + 1) -
            (m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * (n : ℝ) + 3 + 2 * (σ : ℝ))) * c n := by
      rw [configMomentStep_apply, ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel]
    rw [Nat.add_sub_cancel, hstep]
    push_cast
    ring

private lemma bessis_duality_factor_pos (σ j : ℕ) :
    0 < 2 * ((j + 1 : ℕ) : ℝ) * (2 * ((j + 1 : ℕ) : ℝ) - 1 + 2 * (σ : ℝ)) := by
  have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
  have hσ0 : (0 : ℝ) ≤ (σ : ℝ) := Nat.cast_nonneg σ
  nlinarith

private lemma bessis_U_step_algebra (PB Br Dr : ℝ) (A_next L_curr L_prev : ℝ[X]) :
    Polynomial.C (PB * Br) * (A_next * L_curr + Polynomial.C Dr * L_prev) =
      A_next * (Polynomial.C (PB * Br) * L_curr) +
        Polynomial.C (Dr * Br) * (Polynomial.C PB * L_prev) := by
  simp only [map_mul]
  ring

/-- **Exact continuant duality between Bessis and configuration-space energy polynomials**:
for any polynomial sequence `Λ : ℕ → ℝ[X]` and `P_top : ℝ[X]` satisfying the Bessis recurrence,
`(∏ j ∈ range n_star, (m - b^2/(4*g) + √g * (4*j + 3 + 2*σ))) • P_top` equals
`((-1)^(n_star + 1) * ∏ j ∈ range (n_star + 1), 2*(j+1)*(2*(j+1) - 1 + 2*σ)) •
configSeriesPoly g b m σ (n_star + 1)`. -/
theorem bessis_config_continuant_duality (g b m : ℝ) (n_star σ : ℕ)
    (Λ : ℕ → ℝ[X]) (P_top : ℝ[X])
    (hΛ0 : Λ 0 = 1)
    (hΛ1 : 0 < n_star →
      Polynomial.C (m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * 0 + 3 + 2 * (σ : ℝ))) * Λ 1 =
        (Polynomial.X - Polynomial.C ((b / Real.sqrt g) * (1 / 2 + (σ : ℝ)))) * Λ 0)
    (hΛ_rec : ∀ k : ℕ, 1 ≤ k → k < n_star →
      Polynomial.C
          (m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * (k : ℝ) + 3 + 2 * (σ : ℝ))) *
        Λ (k + 1) =
        (Polynomial.X -
            Polynomial.C ((b / Real.sqrt g) * (2 * (k : ℝ) + 1 / 2 + (σ : ℝ)))) * Λ k +
          Polynomial.C (2 * (k : ℝ) * (2 * (k : ℝ) - 1 + 2 * (σ : ℝ))) * Λ (k - 1))
    (hP_top : P_top =
      (Polynomial.X -
          Polynomial.C ((b / Real.sqrt g) * (2 * (n_star : ℝ) + 1 / 2 + (σ : ℝ)))) *
        Λ n_star +
      (if n_star = 0 then 0 else
        Polynomial.C
            (2 * (n_star : ℝ) * (2 * (n_star : ℝ) - 1 + 2 * (σ : ℝ))) *
          Λ (n_star - 1))) :
    (∏ j ∈ Finset.range n_star,
        (m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * (j : ℝ) + 3 + 2 * (σ : ℝ)))) • P_top =
      ((-1 : ℝ) ^ (n_star + 1) *
        ∏ j ∈ Finset.range (n_star + 1),
          (2 * ((j + 1 : ℕ) : ℝ) * (2 * ((j + 1 : ℕ) : ℝ) - 1 + 2 * (σ : ℝ)))) •
        configSeriesPoly g b m σ (n_star + 1) := by
  let B : ℕ → ℝ := fun j ↦
    m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * (j : ℝ) + 3 + 2 * (σ : ℝ))
  let A : ℕ → ℝ[X] := fun j ↦
    Polynomial.X - Polynomial.C ((b / Real.sqrt g) * (2 * (j : ℝ) + 1 / 2 + (σ : ℝ)))
  let D : ℕ → ℝ := fun j ↦
    2 * ((j + 1 : ℕ) : ℝ) * (2 * ((j + 1 : ℕ) : ℝ) - 1 + 2 * (σ : ℝ))
  let U : ℕ → ℝ[X] := fun k ↦
    if k ≤ n_star then (∏ j ∈ Finset.range k, B j) • Λ k
    else (∏ j ∈ Finset.range n_star, B j) • P_top
  let V : ℕ → ℝ[X] := fun k ↦
    ((-1 : ℝ) ^ k * ∏ j ∈ Finset.range k, D j) • configSeriesPoly g b m σ k
  have hUV : ∀ k : ℕ, k ≤ n_star + 1 → U k = V k := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases k with _ | _ | r
      · simp [U, V, hΛ0]
      · have hV1 : V 1 = A 0 := by
          change ((-1 : ℝ) ^ 1 * ∏ j ∈ Finset.range 1, D j) • configSeriesPoly g b m σ 1 = A 0
          rw [Finset.prod_range_one, configSeriesPoly_one, smul_eq_C_mul, ← mul_assoc, ← map_mul]
          have hD0 : D 0 ≠ 0 := (bessis_duality_factor_pos σ 0).ne'
          have hcoef : ((-1 : ℝ) ^ 1 * D 0) * (1 / (2 * (1 + 2 * (σ : ℝ)))) = -1 := by
            dsimp [D]
            field_simp [hD0]
            ring
          rw [hcoef]
          simp only [map_neg, map_one, neg_one_mul]
          dsimp [A]
          simp
        rcases eq_or_lt_of_le (Nat.zero_le n_star) with hn0 | hn_pos
        · have hn0' : n_star = 0 := hn0.symm
          have hU1 : U 1 = A 0 := by
            change (if 1 ≤ n_star then (∏ j ∈ Finset.range 1, B j) • Λ 1
              else (∏ j ∈ Finset.range n_star, B j) • P_top) = A 0
            rw [hn0']
            split_ifs with h1
            · omega
            · rw [Finset.range_zero, Finset.prod_empty, one_smul, hP_top, hn0']
              split_ifs with h0
              · rw [hΛ0]
                simp [A]
              · exact absurd rfl h0
          exact hU1.trans hV1.symm
        · have hU1 : U 1 = A 0 := by
            change (if 1 ≤ n_star then (∏ j ∈ Finset.range 1, B j) • Λ 1
              else (∏ j ∈ Finset.range n_star, B j) • P_top) = A 0
            split_ifs with h1
            · rw [Finset.prod_range_one, smul_eq_C_mul]
              have h1' := hΛ1 hn_pos
              have hB0 : B 0 = m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * 0 + 3 + 2 * (σ : ℝ)) := by
                dsimp [B]
                rw [CharP.cast_eq_zero, mul_zero, zero_add]
              rw [hB0, h1', hΛ0, mul_one]
              simp [A]
            · omega
          exact hU1.trans hV1.symm
      · have hV_rec : V (r + 2) = A (r + 1) * V (r + 1) + Polynomial.C (D r * B r) * V r := by
          change ((-1 : ℝ) ^ (r + 2) * ∏ j ∈ Finset.range (r + 2), D j) •
              configSeriesPoly g b m σ (r + 2) =
            A (r + 1) * V (r + 1) + Polynomial.C (D r * B r) * V r
          rw [configSeriesPoly_add_two, Finset.prod_range_succ _ (r + 1)]
          dsimp [V]
          have hDr1 : D (r + 1) ≠ 0 := (bessis_duality_factor_pos σ (r + 1)).ne'
          have hDr1_eq :
              D (r + 1) =
                2 * ((r + 2 : ℕ) : ℝ) * (2 * ((r + 1 : ℕ) : ℝ) + 1 + 2 * (σ : ℝ)) := by
            dsimp [D]
            push_cast
            ring
          have hterm1 :
              Polynomial.C
                  ((-1 : ℝ) ^ (r + 2) * ((∏ j ∈ Finset.range (r + 1), D j) * D (r + 1))) *
                (Polynomial.C
                    (1 / (2 * ((r + 2 : ℕ) : ℝ) * (2 * ((r + 1 : ℕ) : ℝ) + 1 + 2 * (σ : ℝ)))) *
                  ((Polynomial.C
                      ((b / Real.sqrt g) * (2 * ((r + 1 : ℕ) : ℝ) + 1 / 2 + (σ : ℝ))) -
                      Polynomial.X) *
                    configSeriesPoly g b m σ (r + 1))) =
                A (r + 1) *
                  (Polynomial.C ((-1 : ℝ) ^ (r + 1) * ∏ j ∈ Finset.range (r + 1), D j) *
                    configSeriesPoly g b m σ (r + 1)) := by
            rw [← mul_assoc, ← mul_assoc, ← map_mul]
            have hc1 :
                ((-1 : ℝ) ^ (r + 2) * ((∏ j ∈ Finset.range (r + 1), D j) * D (r + 1))) *
                    (1 / (2 * ((r + 2 : ℕ) : ℝ) * (2 * ((r + 1 : ℕ) : ℝ) + 1 + 2 * (σ : ℝ)))) =
                  -((-1 : ℝ) ^ (r + 1) * ∏ j ∈ Finset.range (r + 1), D j) := by
              rw [← hDr1_eq, pow_succ]
              field_simp [hDr1]
            rw [hc1, map_neg]
            dsimp [A]
            push_cast
            ring
          have hterm2 :
              Polynomial.C
                  ((-1 : ℝ) ^ (r + 2) * ((∏ j ∈ Finset.range (r + 1), D j) * D (r + 1))) *
                (Polynomial.C
                    (1 / (2 * ((r + 2 : ℕ) : ℝ) * (2 * ((r + 1 : ℕ) : ℝ) + 1 + 2 * (σ : ℝ)))) *
                  (Polynomial.C
                      (m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * (r : ℝ) + 3 + 2 * (σ : ℝ))) *
                    configSeriesPoly g b m σ r)) =
                Polynomial.C (D r * B r) *
                  (Polynomial.C ((-1 : ℝ) ^ r * ∏ j ∈ Finset.range r, D j) *
                    configSeriesPoly g b m σ r) := by
            rw [Finset.prod_range_succ _ r, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
            have hc2 :
                ((-1 : ℝ) ^ (r + 2) *
                    (((∏ j ∈ Finset.range r, D j) * D r) * D (r + 1))) *
                    (1 / (2 * ((r + 2 : ℕ) : ℝ) * (2 * ((r + 1 : ℕ) : ℝ) + 1 + 2 * (σ : ℝ)))) *
                    (m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * (r : ℝ) + 3 + 2 * (σ : ℝ))) =
                  (D r * B r) * ((-1 : ℝ) ^ r * ∏ j ∈ Finset.range r, D j) := by
              rw [← hDr1_eq, show (-1 : ℝ) ^ (r + 2) = (-1 : ℝ) ^ r * (-1) ^ 2 by rw [pow_add]]
              dsimp [B]
              field_simp [hDr1]
            rw [hc2, map_mul, mul_assoc]
          rw [smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, mul_add, mul_add, hterm1, hterm2]
        have hU_rec : U (r + 2) = A (r + 1) * U (r + 1) + Polynomial.C (D r * B r) * U r := by
          have hr1_le : r + 1 ≤ n_star := by omega
          have hr_le : r ≤ n_star := by omega
          have hU_r1 : U (r + 1) = (∏ j ∈ Finset.range (r + 1), B j) • Λ (r + 1) := by
            dsimp [U]
            split_ifs
            rfl
          have hU_r : U r = (∏ j ∈ Finset.range r, B j) • Λ r := by
            dsimp [U]
            split_ifs
            rfl
          rw [hU_r1, hU_r]
          have hDr_eq :
              2 * ((r + 1 : ℕ) : ℝ) * (2 * ((r + 1 : ℕ) : ℝ) - 1 + 2 * (σ : ℝ)) = D r := rfl
          rcases lt_or_eq_of_le hr1_le with hr1_lt | hr1_eq
          · have hU_r2 : U (r + 2) = (∏ j ∈ Finset.range (r + 2), B j) • Λ (r + 2) := by
              dsimp [U]
              split_ifs
              · rfl
              · omega
            have hrec := hΛ_rec (r + 1) (by omega) hr1_lt
            rw [hU_r2, Finset.prod_range_succ _ (r + 1), ← smul_smul,
              smul_eq_C_mul (B (r + 1))]
            change (∏ j ∈ Finset.range (r + 1), B j) •
                (Polynomial.C (m - b ^ 2 / (4 * g) +
                  Real.sqrt g * (4 * ((r + 1 : ℕ) : ℝ) + 3 + 2 * (σ : ℝ))) * Λ (r + 2)) = _
            rw [hrec, Nat.add_sub_cancel, hDr_eq, Finset.prod_range_succ _ r]
            simp only [smul_eq_C_mul]
            exact bessis_U_step_algebra (∏ j ∈ Finset.range r, B j) (B r) (D r)
              (A (r + 1)) (Λ (r + 1)) (Λ r)
          · have hU_r2 : U (r + 2) = (∏ j ∈ Finset.range n_star, B j) • P_top := by
              dsimp [U]
              split_ifs
              · omega
              · rfl
            have hn_ne : n_star ≠ 0 := by omega
            rw [hU_r2, hP_top]
            split_ifs with h0
            · exact absurd h0 hn_ne
            · rw [← hr1_eq, Nat.add_sub_cancel, hDr_eq, Finset.prod_range_succ _ r]
              simp only [smul_eq_C_mul]
              exact bessis_U_step_algebra (∏ j ∈ Finset.range r, B j) (B r) (D r)
                (A (r + 1)) (Λ (r + 1)) (Λ r)
        rw [hU_rec, hV_rec, ih (r + 1) (by omega) (by omega), ih r (by omega) (by omega)]
  have htop := hUV (n_star + 1) le_rfl
  dsimp [U, V] at htop
  split_ifs at htop
  · omega
  · exact htop

/-- **Exact root equivalence between Bessis and configuration-space QES energy polynomials**:
under `IsSexticQesParams g b m n_star σ`, `E` is a root of the top Bessis energy polynomial
`P_top` if and only if `E` is a root of `configSeriesPoly g b m σ (n_star + 1)`. -/
theorem bessis_config_root_iff {g b m E : ℝ} {n_star σ : ℕ}
    (hqes : IsSexticQesParams g b m n_star σ)
    (Λ : ℕ → ℝ[X]) (P_top : ℝ[X])
    (hΛ0 : Λ 0 = 1)
    (hΛ1 : 0 < n_star →
      Polynomial.C (m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * 0 + 3 + 2 * (σ : ℝ))) * Λ 1 =
        (Polynomial.X - Polynomial.C ((b / Real.sqrt g) * (1 / 2 + (σ : ℝ)))) * Λ 0)
    (hΛ_rec : ∀ k : ℕ, 1 ≤ k → k < n_star →
      Polynomial.C
          (m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * (k : ℝ) + 3 + 2 * (σ : ℝ))) *
        Λ (k + 1) =
        (Polynomial.X -
            Polynomial.C ((b / Real.sqrt g) * (2 * (k : ℝ) + 1 / 2 + (σ : ℝ)))) * Λ k +
          Polynomial.C (2 * (k : ℝ) * (2 * (k : ℝ) - 1 + 2 * (σ : ℝ))) * Λ (k - 1))
    (hP_top : P_top =
      (Polynomial.X -
          Polynomial.C ((b / Real.sqrt g) * (2 * (n_star : ℝ) + 1 / 2 + (σ : ℝ)))) *
        Λ n_star +
      (if n_star = 0 then 0 else
        Polynomial.C
            (2 * (n_star : ℝ) * (2 * (n_star : ℝ) - 1 + 2 * (σ : ℝ))) *
          Λ (n_star - 1))) :
    P_top.eval E = 0 ↔ (configSeriesPoly g b m σ (n_star + 1)).eval E = 0 := by
  have hdual := congrArg (eval E)
    (bessis_config_continuant_duality g b m n_star σ Λ P_top hΛ0 hΛ1 hΛ_rec hP_top)
  simp only [smul_eq_C_mul, eval_mul, eval_C] at hdual
  have hσ := hqes.1
  have hg := hqes.2.1
  have hsqrt_pos : 0 < Real.sqrt g := Real.sqrt_pos.mpr hg
  have hqes_div :
      m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * (n_star : ℝ) + 3 + 2 * (σ : ℝ)) = 0 :=
    (isSexticQesParams_iff_div hg hσ).mp hqes
  have hB_ne :
      (∏ j ∈ Finset.range n_star,
        (m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * (j : ℝ) + 3 + 2 * (σ : ℝ)))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    rw [Finset.mem_range] at hj
    have hj_lt : (j : ℝ) < (n_star : ℝ) := Nat.cast_lt.mpr hj
    have hdiff :
        m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * (j : ℝ) + 3 + 2 * (σ : ℝ)) =
          4 * Real.sqrt g * ((j : ℝ) - (n_star : ℝ)) := by
      linarith
    rw [hdiff]
    exact mul_ne_zero (by positivity) (sub_ne_zero.mpr hj_lt.ne)
  have hD_ne :
      ((-1 : ℝ) ^ (n_star + 1) *
        ∏ j ∈ Finset.range (n_star + 1),
          (2 * ((j + 1 : ℕ) : ℝ) * (2 * ((j + 1 : ℕ) : ℝ) - 1 + 2 * (σ : ℝ)))) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact (bessis_duality_factor_pos σ j).ne'
  constructor
  · intro hP
    rw [hP, mul_zero] at hdual
    exact (mul_eq_zero.mp hdual.symm).resolve_left hD_ne
  · intro hc
    rw [hc, mul_zero] at hdual
    exact (mul_eq_zero.mp hdual).resolve_left hB_ne

end Papers.arxiv_1402_5868

end
