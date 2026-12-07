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

public import PaperLib.Analysis.OrthogonalPolynomials.MomentProjection.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.MomentProjection.Quantization
public import Papers.arxiv_1402_5868.BenderDunneBessis

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Polynomial

/-!
# The Bender–Dunne Sextic Potential: QES Dichotomy & `2 × 2` OPPQ Factorization

This module formalizes the Bender–Dunne QES energy polynomials `bdEnergyPoly γ n₀`, the QES
moment dichotomy `bd_qes_dichotomy`, nodal-count and QES-form quantization theorems
(`bd_qes_root_of_nodal_count`, `bd_qes_root_of_qes_form`), exact equivalence with Hill truncation
(`bdEnergyPoly_eval_eq_zero_iff`), and the $2 \times 2$ OPPQ determinant polynomial factorization
(`bd_two_by_two_factorization`, `bd_two_by_two_factorization_eq_mul`) for the Bender–Dunne sextic
potential.

## Main declarations

* `bdLambda`, `bdEnergyPoly`: recursive energy-polynomial multipliers $\Lambda_\rho(E)$ and the
  degree-$(n_0 + 1)$ Bender–Dunne energy polynomial $P_{n_0}(E)$.
* `bd_qes_dichotomy`, `bd_qes_moments_eq_zero_of_energyPoly_ne_zero`: Bessis moment dichotomy
  `P_{n₀}(E) * ν 0 = 0` and vanishing of lower moments `ν ρ = 0` (`0 ≤ ρ ≤ n₀`) away from roots.
* `bd_qes_root_of_nodal_count`, `bd_qes_root_of_qes_form`, `bdEnergyPoly_eval_eq_zero_iff`:
  nodal-count and QES-form quantization proofs showing all QES eigenstates have energies solving
  $P_{n_0}(E) = 0$, and equivalence with Hill series truncation $c_{n_0 + 1}(E) = 0$.
* `bdTailPolyA`, `bdTailPolyB`, `bdMomentPolyMatrix`, `bdOrthonormalCoeff`,
  `bd_two_by_two_factorization`, `bd_two_by_two_factorization_eq_mul`: two-column missing-moment
  polynomial reduction and exact divisibility $P_{n_0}(E) \mid D_N(E)$ of the $2 \times 2$ OPPQ
  determinant for all $N \ge n_0 + 1$.

## Source correspondence

Section 7, Eqs. (78)--(84) (analogous to Sections 4.1--5.1, Eqs. (41)--(63)) of `arXiv:1402.5868v1`.
-/

public section

open Filter MeasureTheory Polynomial Set
open scoped Topology

namespace Papers.arxiv_1402_5868

private lemma bd_deriv_eqOn_open {U : Set ℝ} (hU : IsOpen U) {f g : ℝ → ℝ}
    (hfg : ∀ y ∈ U, f y = g y) {x : ℝ} (hx : x ∈ U) :
    deriv f x = deriv g x :=
  Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hfg)

/-! ### 5. Bender–Dunne QES Dichotomy & Nodal Quantization -/

/-- Recursive energy-polynomial multiplier `Λ_ρ(E)` expressing `ν(ρ) = Λ_ρ(E) * ν(0)` for
`0 ≤ ρ ≤ n₀` under the QES constraint `4 * n₀ + 2 * γ + m + 3 = 0`. -/
@[expose]
noncomputable def bdLambda (γ : ℝ) (n₀ : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | ρ + 1 =>
      C ((4 * (ρ : ℝ) - 4 * (n₀ : ℝ))⁻¹) *
        (X * bdLambda γ n₀ ρ +
          C ((ρ : ℝ) * (4 * (ρ : ℝ) - 2 + 4 * γ)) * bdLambda γ n₀ (ρ - 1))

/-- Zero-index value `bdLambda γ n₀ 0 = 1`. -/
@[simp, grind =]
theorem bdLambda_zero (γ : ℝ) (n₀ : ℕ) :
    bdLambda γ n₀ 0 = 1 := by
  simp [bdLambda]

/-- Step recurrence for `bdLambda` at index `ρ + 1`. -/
@[simp, grind =]
theorem bdLambda_succ (γ : ℝ) (n₀ : ℕ) (ρ : ℕ) :
    bdLambda γ n₀ (ρ + 1) =
      C ((4 * (ρ : ℝ) - 4 * (n₀ : ℝ))⁻¹) *
        (X * bdLambda γ n₀ ρ +
          C ((ρ : ℝ) * (4 * (ρ : ℝ) - 2 + 4 * γ)) * bdLambda γ n₀ (ρ - 1)) := by
  simp [bdLambda]

/-- Definitional unfolding of `bdLambda`. -/
theorem bdLambda_def (γ : ℝ) (n₀ : ℕ) (ρ : ℕ) :
    bdLambda γ n₀ ρ =
      match ρ with
      | 0 => 1
      | k + 1 =>
          C ((4 * (k : ℝ) - 4 * (n₀ : ℝ))⁻¹) *
            (X * bdLambda γ n₀ k +
              C ((k : ℝ) * (4 * (k : ℝ) - 2 + 4 * γ)) * bdLambda γ n₀ (k - 1)) := by
  cases ρ with
  | zero => exact bdLambda_zero γ n₀
  | succ k => exact bdLambda_succ γ n₀ k

/-- The Bender–Dunne QES energy polynomial `P_{n₀}(E)` of degree `n₀ + 1`. -/
@[expose]
noncomputable def bdEnergyPoly (γ : ℝ) (n₀ : ℕ) : ℝ[X] :=
  X * bdLambda γ n₀ n₀ +
    C ((n₀ : ℝ) * (4 * (n₀ : ℝ) - 2 + 4 * γ)) * bdLambda γ n₀ (n₀ - 1)

/-- Definitional unfolding of `bdEnergyPoly`. -/
theorem bdEnergyPoly_def (γ : ℝ) (n₀ : ℕ) :
    bdEnergyPoly γ n₀ =
      X * bdLambda γ n₀ n₀ +
        C ((n₀ : ℝ) * (4 * (n₀ : ℝ) - 2 + 4 * γ)) * bdLambda γ n₀ (n₀ - 1) :=
  rfl

/-- Application lemma for `bdEnergyPoly`. -/
@[simp, grind =]
theorem bdEnergyPoly_apply (γ : ℝ) (n₀ : ℕ) :
    bdEnergyPoly γ n₀ =
      X * bdLambda γ n₀ n₀ +
        C ((n₀ : ℝ) * (4 * (n₀ : ℝ) - 2 + 4 * γ)) * bdLambda γ n₀ (n₀ - 1) :=
  rfl

private lemma bdLambda_natDegree_leadingCoeff (γ : ℝ) (n₀ : ℕ) :
    ∀ ρ : ℕ, ρ ≤ n₀ →
      (bdLambda γ n₀ ρ).natDegree = ρ ∧ (bdLambda γ n₀ ρ).leadingCoeff ≠ 0 := by
  intro ρ hρ
  induction ρ using Nat.strong_induction_on with
  | _ ρ ih =>
    rcases ρ with _ | k
    · simp
    · obtain ⟨hd1, hlc1⟩ := ih k (by omega) (by omega)
      obtain ⟨hd0, _⟩ := ih (k - 1) (by omega) (by omega)
      have hne1 : bdLambda γ n₀ k ≠ 0 := leadingCoeff_ne_zero.mp hlc1
      have hden : (4 * (k : ℝ) - 4 * (n₀ : ℝ))⁻¹ ≠ 0 := by
        have hk_lt : (k : ℝ) < (n₀ : ℝ) := Nat.cast_lt.mpr (by omega)
        exact inv_ne_zero (by linarith)
      have hxd : (X * bdLambda γ n₀ k).natDegree = k + 1 := by
        rw [natDegree_mul X_ne_zero hne1, natDegree_X, hd1, add_comm]
      have hxlc : (X * bdLambda γ n₀ k).leadingCoeff = (bdLambda γ n₀ k).leadingCoeff := by
        rw [leadingCoeff_mul, leadingCoeff_X, one_mul]
      have hcd : (C ((k : ℝ) * (4 * (k : ℝ) - 2 + 4 * γ)) * bdLambda γ n₀ (k - 1)).natDegree <
          (X * bdLambda γ n₀ k).natDegree := by
        rw [hxd]
        exact (natDegree_C_mul_le _ _).trans_lt (by omega)
      have hsum_deg :
          (X * bdLambda γ n₀ k +
            C ((k : ℝ) * (4 * (k : ℝ) - 2 + 4 * γ)) * bdLambda γ n₀ (k - 1)).natDegree =
          k + 1 :=
        (natDegree_add_eq_left_of_natDegree_lt hcd).trans hxd
      have hsum_lc :
          (X * bdLambda γ n₀ k +
            C ((k : ℝ) * (4 * (k : ℝ) - 2 + 4 * γ)) * bdLambda γ n₀ (k - 1)).leadingCoeff ≠ 0 := by
        rw [add_comm, leadingCoeff_add_of_degree_lt (degree_lt_degree hcd), hxlc]
        exact hlc1
      rw [bdLambda_succ]
      refine ⟨?_, ?_⟩
      · rw [natDegree_C_mul hden, hsum_deg]
      · rw [leadingCoeff_mul, leadingCoeff_C]
        exact mul_ne_zero hden hsum_lc

/-- Degree `n₀ + 1` and nonvanishing leading coefficient of `bdEnergyPoly γ n₀`. -/
theorem bdEnergyPoly_natDegree_leadingCoeff (γ : ℝ) (n₀ : ℕ) :
    (bdEnergyPoly γ n₀).natDegree = n₀ + 1 ∧ (bdEnergyPoly γ n₀).leadingCoeff ≠ 0 := by
  obtain ⟨hd1, hlc1⟩ := bdLambda_natDegree_leadingCoeff γ n₀ n₀ le_rfl
  obtain ⟨hd0, _⟩ := bdLambda_natDegree_leadingCoeff γ n₀ (n₀ - 1) (Nat.sub_le n₀ 1)
  have hne1 : bdLambda γ n₀ n₀ ≠ 0 := leadingCoeff_ne_zero.mp hlc1
  have hxd : (X * bdLambda γ n₀ n₀).natDegree = n₀ + 1 := by
    rw [natDegree_mul X_ne_zero hne1, natDegree_X, hd1, add_comm]
  have hxlc : (X * bdLambda γ n₀ n₀).leadingCoeff = (bdLambda γ n₀ n₀).leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_X, one_mul]
  have hcd :
      (C ((n₀ : ℝ) * (4 * (n₀ : ℝ) - 2 + 4 * γ)) * bdLambda γ n₀ (n₀ - 1)).natDegree <
        (X * bdLambda γ n₀ n₀).natDegree := by
    rw [hxd]
    exact (natDegree_C_mul_le _ _).trans_lt (by omega)
  rw [bdEnergyPoly_apply]
  refine ⟨(natDegree_add_eq_left_of_natDegree_lt hcd).trans hxd, ?_⟩
  rw [add_comm, leadingCoeff_add_of_degree_lt (degree_lt_degree hcd), hxlc]
  exact hlc1

private lemma bdLambda_moment_eq {γ m E : ℝ} {n₀ : ℕ}
    (hqes : 4 * (n₀ : ℝ) + 2 * γ + m + 3 = 0) {ν : ℕ → ℝ}
    (hrec : ∀ ρ : ℕ, (4 * (ρ : ℝ) + 2 * γ + m + 3) * ν (ρ + 1) =
      E * ν ρ + (ρ : ℝ) * (4 * (ρ : ℝ) - 2 + 4 * γ) * ν (ρ - 1)) :
    ∀ ρ : ℕ, ρ ≤ n₀ → ν ρ = (bdLambda γ n₀ ρ).eval E * ν 0 := by
  intro ρ hρ
  induction ρ using Nat.strong_induction_on with
  | _ ρ ih =>
    rcases ρ with _ | k
    · simp
    · have hk_lt : k < n₀ := by omega
      have hk_real : (k : ℝ) < (n₀ : ℝ) := Nat.cast_lt.mpr hk_lt
      have hden : 4 * (k : ℝ) - 4 * (n₀ : ℝ) ≠ 0 := by linarith
      have hk_eq : ν k = (bdLambda γ n₀ k).eval E * ν 0 := ih k (by omega) (by omega)
      have hk1_eq : ν (k - 1) = (bdLambda γ n₀ (k - 1)).eval E * ν 0 :=
        ih (k - 1) (by omega) (by omega)
      have hr := hrec k
      have hcoef : 4 * (k : ℝ) + 2 * γ + m + 3 = 4 * (k : ℝ) - 4 * (n₀ : ℝ) := by linarith
      rw [hcoef, hk_eq, hk1_eq] at hr
      rw [bdLambda_succ]
      simp only [eval_mul, eval_C, eval_add, eval_X]
      have hmul := congrArg ((4 * (k : ℝ) - 4 * (n₀ : ℝ))⁻¹ * ·) hr
      have hinv : (4 * (k : ℝ) - 4 * (n₀ : ℝ))⁻¹ *
          ((4 * (k : ℝ) - 4 * (n₀ : ℝ)) * ν (k + 1)) = ν (k + 1) := by
        rw [← mul_assoc, inv_mul_cancel₀ hden, one_mul]
      rw [hinv] at hmul
      linear_combination hmul

private lemma bdEnergyPoly_eval_eq_of_moment_eq {γ m E : ℝ} {n₀ : ℕ}
    (hqes : 4 * (n₀ : ℝ) + 2 * γ + m + 3 = 0) {ν : ℕ → ℝ}
    (hrec : ∀ ρ : ℕ, (4 * (ρ : ℝ) + 2 * γ + m + 3) * ν (ρ + 1) =
      E * ν ρ + (ρ : ℝ) * (4 * (ρ : ℝ) - 2 + 4 * γ) * ν (ρ - 1)) :
    (bdEnergyPoly γ n₀).eval E * ν 0 = 0 := by
  have h1 : ν n₀ = (bdLambda γ n₀ n₀).eval E * ν 0 :=
    bdLambda_moment_eq hqes hrec n₀ le_rfl
  have h2 : ν (n₀ - 1) = (bdLambda γ n₀ (n₀ - 1)).eval E * ν 0 :=
    bdLambda_moment_eq hqes hrec (n₀ - 1) (Nat.sub_le n₀ 1)
  have hr := hrec n₀
  rw [hqes, zero_mul, h1, h2] at hr
  simp only [bdEnergyPoly_apply, eval_add, eval_mul, eval_X, eval_C]
  linear_combination -hr

/-- Bender–Dunne QES dichotomy: under `4 * n₀ + 2 * γ + m + 3 = 0`, every regular decaying
solution `Φ` of the Bessis differential equation satisfies
`(bdEnergyPoly γ n₀).eval E * ν 0 = 0`. -/
theorem bd_qes_dichotomy {γ m E : ℝ} (hγ : -1 / 2 < γ) (n₀ : ℕ)
    (hqes : 4 * (n₀ : ℝ) + 2 * γ + m + 3 = 0) {Φ Ft : ℝ → ℝ}
    (hΦ : ∀ x ∈ Set.Ioi (0 : ℝ), Φ x = x ^ (2 * γ) * Ft x)
    (hFt_cd : ContDiffOn ℝ 2 Ft (Set.Ici (0 : ℝ)))
    (hFt_d0 : derivWithin Ft (Set.Icc (0 : ℝ) 1) 0 = 0)
    (hΦ_decay : ∃ C a : ℝ, 0 < a ∧ ∀ x ∈ Set.Ici (1 : ℝ),
      |Φ x| ≤ C * Real.exp (-a * x) ∧ |deriv Φ x| ≤ C * Real.exp (-a * x))
    (hΦ_ode : ∀ x ∈ Set.Ioi (0 : ℝ),
      x * deriv (deriv Φ) x + 2 * (-γ + x ^ 4) * deriv Φ x +
        (-2 * γ - m + 3) * x ^ 3 * Φ x + E * x * Φ x + (2 * γ / x) * Φ x = 0) :
    let ν : ℕ → ℝ := fun k ↦ ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * k) * Φ x
    (bdEnergyPoly γ n₀).eval E * ν 0 = 0 := by
  let ν : ℕ → ℝ := fun k ↦ ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * k) * Φ x
  have hrec : ∀ ρ : ℕ, (4 * (ρ : ℝ) + 2 * γ + m + 3) * ν (ρ + 1) =
      E * ν ρ + (ρ : ℝ) * (4 * (ρ : ℝ) - 2 + 4 * γ) * ν (ρ - 1) :=
    bd_bessis_moment_eq hγ hΦ hFt_cd hFt_d0 hΦ_decay hΦ_ode
  exact bdEnergyPoly_eval_eq_of_moment_eq hqes hrec

/-- Vanishing of all moments `ν ρ` (`0 ≤ ρ ≤ n₀`) when `(bdEnergyPoly γ n₀).eval E ≠ 0`. -/
theorem bd_qes_moments_eq_zero_of_energyPoly_ne_zero {γ m E : ℝ} (hγ : -1 / 2 < γ) (n₀ : ℕ)
    (hqes : 4 * (n₀ : ℝ) + 2 * γ + m + 3 = 0) {Φ Ft : ℝ → ℝ}
    (hΦ : ∀ x ∈ Set.Ioi (0 : ℝ), Φ x = x ^ (2 * γ) * Ft x)
    (hFt_cd : ContDiffOn ℝ 2 Ft (Set.Ici (0 : ℝ)))
    (hFt_d0 : derivWithin Ft (Set.Icc (0 : ℝ) 1) 0 = 0)
    (hΦ_decay : ∃ C a : ℝ, 0 < a ∧ ∀ x ∈ Set.Ici (1 : ℝ),
      |Φ x| ≤ C * Real.exp (-a * x) ∧ |deriv Φ x| ≤ C * Real.exp (-a * x))
    (hΦ_ode : ∀ x ∈ Set.Ioi (0 : ℝ),
      x * deriv (deriv Φ) x + 2 * (-γ + x ^ 4) * deriv Φ x +
        (-2 * γ - m + 3) * x ^ 3 * Φ x + E * x * Φ x + (2 * γ / x) * Φ x = 0)
    (hE : (bdEnergyPoly γ n₀).eval E ≠ 0) :
    ∀ ρ : ℕ, ρ ≤ n₀ → (∫ x in Set.Ioi (0 : ℝ), x ^ (2 * ρ) * Φ x) = 0 := by
  intro ρ hρ
  let ν : ℕ → ℝ := fun k ↦ ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * k) * Φ x
  have hrec : ∀ ρ : ℕ, (4 * (ρ : ℝ) + 2 * γ + m + 3) * ν (ρ + 1) =
      E * ν ρ + (ρ : ℝ) * (4 * (ρ : ℝ) - 2 + 4 * γ) * ν (ρ - 1) :=
    bd_bessis_moment_eq hγ hΦ hFt_cd hFt_d0 hΦ_decay hΦ_ode
  have hdich := bdEnergyPoly_eval_eq_of_moment_eq hqes hrec
  have hν0 : ν 0 = 0 := (mul_eq_zero.mp hdich).resolve_left hE
  change ν ρ = 0
  rw [bdLambda_moment_eq hqes hrec ρ hρ, hν0, mul_zero]

/-- **Nodal-count quantization theorem**: under `-1 / 2 < γ` and `4 * n₀ + 2 * γ + m + 3 = 0`,
any nontrivial regular decaying solution `Φ` of the Bessis differential equation whose nodes on
`(0, ∞)` are annihilated by a nonzero polynomial `Q` of degree `≤ n₀` (`0 ≤ Φ x * Q.eval (x ^ 2)`
on `(0, ∞)`) has energy `E` satisfying `(bdEnergyPoly γ n₀).eval E = 0`. -/
theorem bd_qes_root_of_nodal_count {γ m E : ℝ} (hγ : -1 / 2 < γ) (n₀ : ℕ)
    (hqes : 4 * (n₀ : ℝ) + 2 * γ + m + 3 = 0) {Φ Ft : ℝ → ℝ}
    (hΦ : ∀ x ∈ Set.Ioi (0 : ℝ), Φ x = x ^ (2 * γ) * Ft x)
    (hFt_cd : ContDiffOn ℝ 2 Ft (Set.Ici (0 : ℝ)))
    (hFt_d0 : derivWithin Ft (Set.Icc (0 : ℝ) 1) 0 = 0)
    (hΦ_decay : ∃ C a : ℝ, 0 < a ∧ ∀ x ∈ Set.Ici (1 : ℝ),
      |Φ x| ≤ C * Real.exp (-a * x) ∧ |deriv Φ x| ≤ C * Real.exp (-a * x))
    (hΦ_ode : ∀ x ∈ Set.Ioi (0 : ℝ),
      x * deriv (deriv Φ) x + 2 * (-γ + x ^ 4) * deriv Φ x +
        (-2 * γ - m + 3) * x ^ 3 * Φ x + E * x * Φ x + (2 * γ / x) * Φ x = 0)
    (hΦ_ne : ∃ x₀ ∈ Set.Ioi (0 : ℝ), Φ x₀ ≠ 0)
    {Q : ℝ[X]} (hQ_ne : Q ≠ 0) (hQ_deg : Q.natDegree ≤ n₀)
    (hsign : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ Φ x * Q.eval (x ^ 2)) :
    (bdEnergyPoly γ n₀).eval E = 0 := by
  by_contra hE
  obtain ⟨C, a, ha, hdec⟩ := hΦ_decay
  have hΦ_ioi : ContDiffOn ℝ 2 Φ (Set.Ioi (0 : ℝ)) :=
    ((contDiffOn_fun_id.rpow_const_of_ne fun x hx ↦ (mem_Ioi.mp hx).ne').mul
      (hFt_cd.mono Ioi_subset_Ici_self)).congr hΦ
  have hmom_zero : ∀ k ≤ n₀, (∫ x in Set.Ioi (0 : ℝ), x ^ (2 * k) * Φ x) = 0 :=
    bd_qes_moments_eq_zero_of_energyPoly_ne_zero hγ n₀ hqes hΦ hFt_cd hFt_d0
      ⟨C, a, ha, hdec⟩ hΦ_ode hE
  have hint_k : ∀ k : ℕ, IntegrableOn (fun x : ℝ ↦ x ^ (2 * k) * Φ x) (Set.Ioi (0 : ℝ)) :=
    fun k ↦ bd_integrableOn_Ioi_bessis_moment hγ hΦ
      (hFt_cd.continuousOn.mono Icc_subset_Ici_self) hΦ_ioi.continuousOn ha
      (fun x hx ↦ (hdec x hx).1) k
  let f : ℝ → ℝ := fun x ↦ Φ x * Q.eval (x ^ 2)
  have hf_eq : f = fun x : ℝ ↦
      ∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k * (x ^ (2 * k) * Φ x) := by
    ext x
    dsimp only [f]
    rw [Q.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← pow_mul]
    ring
  have hf_int : IntegrableOn f (Set.Ioi (0 : ℝ)) := by
    rw [hf_eq]
    exact integrable_finsetSum _ fun k _ ↦ (hint_k k).const_mul (Q.coeff k)
  have hf_integral_zero : ∫ x in Set.Ioi (0 : ℝ), f x = 0 := by
    rw [hf_eq, integral_finsetSum _ fun k _ ↦ (hint_k k).const_mul (Q.coeff k)]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_le : k ≤ n₀ := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hQ_deg
    rw [integral_const_mul, hmom_zero k hk_le, mul_zero]
  obtain ⟨x₀, hx₀, hx₀_ne⟩ := hΦ_ne
  have hopen : ∀ᶠ x in 𝓝 x₀, Φ x ≠ 0 ∧ x ∈ Set.Ioi (0 : ℝ) :=
    ((hΦ_ioi.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hx₀)).eventually_ne hx₀_ne).and
      (isOpen_Ioi.mem_nhds hx₀)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hopen
  have h1_ioi : 0 < x₀ - δ / 2 :=
    (hδ (by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith)).2
  have hlt_sq : (x₀ - δ / 2) ^ 2 < (x₀ + δ / 2) ^ 2 := by nlinarith
  have hinf : (Set.Ioo ((x₀ - δ / 2) ^ 2) ((x₀ + δ / 2) ^ 2)).Infinite :=
    Set.Ioo_infinite hlt_sq
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_not_root⟩ := (hinf.sdiff Q.roots.toFinset.finite_toSet).nonempty
  have hξ₁_ne : Q.eval ξ₁ ≠ 0 := fun heval ↦
    hξ₁_not_root (by simp [Multiset.mem_toFinset, mem_roots hQ_ne, heval])
  let x₁ : ℝ := Real.sqrt ξ₁
  have hx₁_nonneg : 0 ≤ x₁ := Real.sqrt_nonneg ξ₁
  have hξ₁_nonneg : 0 ≤ ξ₁ := le_trans (sq_nonneg _) hξ₁_mem.1.le
  have hx₁_sq : x₁ ^ 2 = ξ₁ := Real.sq_sqrt hξ₁_nonneg
  have hx₁_dist : dist x₁ x₀ < δ := by
    have hlo : x₀ - δ / 2 < x₁ := by
      by_contra hle
      push Not at hle
      have hsq : x₁ ^ 2 ≤ (x₀ - δ / 2) ^ 2 := sq_le_sq' (by linarith) hle
      linarith [hξ₁_mem.1]
    have hhi : x₁ < x₀ + δ / 2 := by
      by_contra hle
      push Not at hle
      have hsq : (x₀ + δ / 2) ^ 2 ≤ x₁ ^ 2 := sq_le_sq' (by linarith) hle
      linarith [hξ₁_mem.2]
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith
  have hx₁_ioi : x₁ ∈ Set.Ioi (0 : ℝ) := (hδ hx₁_dist).2
  have hx₁_ne : Φ x₁ ≠ 0 := (hδ hx₁_dist).1
  have hf_cont : ContinuousOn f (Set.Ioi (0 : ℝ)) :=
    hΦ_ioi.continuousOn.mul (Q.continuous.comp (continuous_pow 2)).continuousOn
  have hf_pos : 0 < ∫ x in Set.Ioi (0 : ℝ), f x := by
    refine bd_integral_Ioi_pos_of_nonneg_of_pos hf_int hf_cont hsign hx₁_ioi ?_
    refine lt_of_le_of_ne (hsign x₁ hx₁_ioi) (Ne.symm ?_)
    dsimp only [f]
    rw [hx₁_sq]
    exact mul_ne_zero hx₁_ne hξ₁_ne
  linarith

private lemma bd_qes_form_properties {γ : ℝ} (hγ : -1 / 2 < γ)
    {Q : ℝ[X]} (hQ_ne : Q ≠ 0) :
    let Ft : ℝ → ℝ := fun y ↦ Real.exp (-(y ^ 4 / 2)) * Q.eval (y ^ 2)
    let Φ : ℝ → ℝ := fun y ↦ y ^ (2 * γ) * Real.exp (-(y ^ 4 / 2)) * Q.eval (y ^ 2)
    (∀ x ∈ Set.Ioi (0 : ℝ), Φ x = x ^ (2 * γ) * Ft x) ∧
      ContDiffOn ℝ 2 Ft (Set.Ici (0 : ℝ)) ∧
      derivWithin Ft (Set.Icc (0 : ℝ) 1) 0 = 0 ∧
      (∃ C a : ℝ, 0 < a ∧ ∀ x ∈ Set.Ici (1 : ℝ),
        |Φ x| ≤ C * Real.exp (-a * x) ∧ |deriv Φ x| ≤ C * Real.exp (-a * x)) ∧
      (∀ i : ℕ, IntegrableOn (fun x : ℝ ↦ x ^ (2 * i) * Φ x) (Set.Ioi (0 : ℝ))) ∧
      0 < ∫ x in Set.Ioi (0 : ℝ), Q.eval (x ^ 2) * Φ x := by
  intro Ft Φ
  let d := Q.natDegree
  let g : ℝ → ℝ := fun y ↦ ∑ k ∈ Finset.range (d + 1), Q.coeff k * y ^ (2 * k)
  let g₁ : ℝ → ℝ := fun y ↦
    ∑ k ∈ Finset.range (d + 1), Q.coeff k * ((2 * k : ℕ) : ℝ) * y ^ (2 * k - 1)
  have hg_eq : ∀ y : ℝ, Q.eval (y ^ 2) = g y := fun y ↦ by
    rw [Q.eval_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← pow_mul]
  have hΦ_eq : ∀ x ∈ Set.Ioi (0 : ℝ), Φ x = x ^ (2 * γ) * Ft x := fun x _ ↦ by
    dsimp only [Φ, Ft]; ring
  have hw : ∀ y : ℝ,
      HasDerivAt (fun z : ℝ ↦ Real.exp (-(z ^ 4 / 2)))
        (-2 * y ^ 3 * Real.exp (-(y ^ 4 / 2))) y := by
    intro y
    have hp : HasDerivAt (fun z : ℝ ↦ -(z ^ 4 / 2)) (-2 * y ^ 3) y := by
      convert ((hasDerivAt_pow 4 y).div_const 2).neg using 1
      ring
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (-(y ^ 4 / 2))).comp y hp
  have hg₁ : ∀ y : ℝ, HasDerivAt g (g₁ y) y := fun y ↦ by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    convert (hasDerivAt_pow (2 * k) y).const_mul (Q.coeff k) using 1
    ring
  have hFt_eq : ∀ y : ℝ, Ft y = Real.exp (-(y ^ 4 / 2)) * g y := fun y ↦ by
    dsimp only [Ft]; rw [hg_eq y]
  have hFt_cd : ContDiffOn ℝ 2 Ft (Set.Ici (0 : ℝ)) := by
    have h1 : ContDiff ℝ 2 (fun y : ℝ ↦ Real.exp (-(y ^ 4 / 2))) :=
      Real.contDiff_exp.comp (((contDiff_id.pow 4).div_const 2).neg)
    have h2 : ContDiff ℝ 2 g :=
      ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_id.pow (2 * k))
    exact (h1.mul h2).contDiffOn.congr fun y _ ↦ hFt_eq y
  have hFt_d0 : derivWithin Ft (Set.Icc (0 : ℝ) 1) 0 = 0 := by
    have hw0 : HasDerivAt (fun z : ℝ ↦ Real.exp (-(z ^ 4 / 2))) 0 0 := by
      simpa using hw 0
    have hg0 : HasDerivAt g 0 0 := by
      have hg₁0 : g₁ 0 = 0 := by
        dsimp only [g₁]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rcases k with _ | j
        · simp
        · simp [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
      simpa [hg₁0] using hg₁ 0
    have hFt0 : HasDerivAt Ft 0 0 := by
      have h := (hw0.mul hg0).congr_of_eventuallyEq (Eventually.of_forall hFt_eq)
      simpa using h
    exact hFt0.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one))
  have hFt_deriv : ∀ y : ℝ,
      deriv Ft y = Real.exp (-(y ^ 4 / 2)) * (g₁ y - 2 * y ^ 3 * g y) := fun y ↦ by
    have hd := ((hw y).mul (hg₁ y)).congr_of_eventuallyEq (Eventually.of_forall hFt_eq)
    exact hd.deriv.trans (by ring)
  let M : ℕ := Nat.ceil (max (2 * γ + 2 * (d : ℝ) + 3) 0)
  have hpow_le : ∀ (p : ℝ) (hp : p ≤ (M : ℝ)) {x : ℝ} (hx : 1 ≤ x),
      x ^ p * Real.exp (-(x ^ 4 / 2)) ≤
        ((M : ℝ) / (1 / 4 : ℝ)) ^ M * Real.exp (-(1 / 4 : ℝ) * x) := by
    intro p hp x hx
    have hx0 : 0 ≤ x := by linarith
    have hexp1 : Real.exp (-(x ^ 4 / 2)) ≤ Real.exp (-(1 / 2 : ℝ) * x) := by
      refine Real.exp_le_exp.mpr ?_
      have hdiff : 0 ≤ x * (x - 1) * (x ^ 2 + x + 1) := by positivity
      linarith
    have hxp : x ^ p ≤ x ^ M := by
      calc x ^ p ≤ x ^ (M : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hp
      _ = x ^ M := Real.rpow_natCast x M
    have hbm := bd_pow_mul_exp_neg_le_const M (by norm_num : (0 : ℝ) < 1 / 4) hx0
    calc x ^ p * Real.exp (-(x ^ 4 / 2))
        ≤ x ^ M * Real.exp (-(1 / 2 : ℝ) * x) :=
          mul_le_mul hxp hexp1 (Real.exp_pos _).le (by positivity)
    _ = (x ^ M * Real.exp (-(1 / 4 : ℝ) * x)) * Real.exp (-(1 / 4 : ℝ) * x) := by
          rw [mul_assoc, ← Real.exp_add]
          ring_nf
    _ ≤ ((M : ℝ) / (1 / 4 : ℝ)) ^ M * Real.exp (-(1 / 4 : ℝ) * x) :=
          mul_le_mul_of_nonneg_right hbm (Real.exp_pos _).le
  let K : ℝ := ((M : ℝ) / (1 / 4 : ℝ)) ^ M
  let C₁ : ℝ := ∑ k ∈ Finset.range (d + 1), |Q.coeff k| * K
  let C_g1 : ℝ := ∑ k ∈ Finset.range (d + 1), |Q.coeff k| * ((2 * k : ℕ) : ℝ) * K
  let C₂ : ℝ := (2 * |γ| + 2) * C₁ + C_g1
  have hdecay : ∃ C a : ℝ, 0 < a ∧ ∀ x ∈ Set.Ici (1 : ℝ),
      |Φ x| ≤ C * Real.exp (-a * x) ∧ |deriv Φ x| ≤ C * Real.exp (-a * x) := by
    refine ⟨max C₁ C₂, 1 / 4, by norm_num, fun x hx ↦ ?_⟩
    have hx1 : 1 ≤ x := hx
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hM_ge : 2 * γ + 2 * (d : ℝ) + 3 ≤ (M : ℝ) :=
      (le_max_left _ _).trans (Nat.le_ceil _)
    have hΦ_bound : |Φ x| ≤ C₁ * Real.exp (-(1 / 4 : ℝ) * x) := by
      have hsum : Φ x = ∑ k ∈ Finset.range (d + 1),
          Q.coeff k * (x ^ (2 * γ + 2 * (k : ℝ)) * Real.exp (-(x ^ 4 / 2))) := by
        dsimp only [Φ]
        rw [hg_eq x]
        dsimp only [g]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hp : x ^ (2 * γ) * x ^ (2 * k) = x ^ (2 * γ + 2 * (k : ℝ)) := by
          rw [← Real.rpow_natCast x (2 * k), ← Real.rpow_add hx0]
          push_cast; rfl
        calc x ^ (2 * γ) * Real.exp (-(x ^ 4 / 2)) * (Q.coeff k * x ^ (2 * k))
            = Q.coeff k * ((x ^ (2 * γ) * x ^ (2 * k)) * Real.exp (-(x ^ 4 / 2))) := by ring
        _ = Q.coeff k * (x ^ (2 * γ + 2 * (k : ℝ)) * Real.exp (-(x ^ 4 / 2))) := by rw [hp]
      rw [hsum]
      calc |∑ k ∈ Finset.range (d + 1),
              Q.coeff k * (x ^ (2 * γ + 2 * (k : ℝ)) * Real.exp (-(x ^ 4 / 2)))|
          ≤ ∑ k ∈ Finset.range (d + 1),
              |Q.coeff k * (x ^ (2 * γ + 2 * (k : ℝ)) * Real.exp (-(x ^ 4 / 2)))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (d + 1), |Q.coeff k| * (K * Real.exp (-(1 / 4 : ℝ) * x)) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_le : (k : ℝ) ≤ (d : ℝ) :=
              Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
            rw [abs_mul, abs_of_pos (mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.exp_pos _))]
            exact mul_le_mul_of_nonneg_left (hpow_le _ (by linarith) hx1) (abs_nonneg _)
      _ = ∑ k ∈ Finset.range (d + 1), (|Q.coeff k| * K) * Real.exp (-(1 / 4 : ℝ) * x) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
      _ = C₁ * Real.exp (-(1 / 4 : ℝ) * x) := (Finset.sum_mul _ _ _).symm
    have hx3Φ_bound : |2 * x ^ 3 * Φ x| ≤ (2 * C₁) * Real.exp (-(1 / 4 : ℝ) * x) := by
      have hsum : 2 * x ^ 3 * Φ x = ∑ k ∈ Finset.range (d + 1),
          (2 * Q.coeff k) * (x ^ (2 * γ + 2 * (k : ℝ) + 3) * Real.exp (-(x ^ 4 / 2))) := by
        dsimp only [Φ]
        rw [hg_eq x]
        dsimp only [g]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hp : x ^ 3 * (x ^ (2 * γ) * x ^ (2 * k)) = x ^ (2 * γ + 2 * (k : ℝ) + 3) := by
          rw [← Real.rpow_natCast x 3, ← Real.rpow_natCast x (2 * k),
            ← Real.rpow_add hx0, ← Real.rpow_add hx0]
          push_cast; congr 1; ring
        calc 2 * x ^ 3 * (x ^ (2 * γ) * Real.exp (-(x ^ 4 / 2)) * (Q.coeff k * x ^ (2 * k)))
            = (2 * Q.coeff k) *
                ((x ^ 3 * (x ^ (2 * γ) * x ^ (2 * k))) * Real.exp (-(x ^ 4 / 2))) := by
              ring
        _ = (2 * Q.coeff k) * (x ^ (2 * γ + 2 * (k : ℝ) + 3) * Real.exp (-(x ^ 4 / 2))) := by
              rw [hp]
      rw [hsum]
      calc |∑ k ∈ Finset.range (d + 1),
              (2 * Q.coeff k) * (x ^ (2 * γ + 2 * (k : ℝ) + 3) * Real.exp (-(x ^ 4 / 2)))|
          ≤ ∑ k ∈ Finset.range (d + 1),
              |(2 * Q.coeff k) * (x ^ (2 * γ + 2 * (k : ℝ) + 3) * Real.exp (-(x ^ 4 / 2)))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (d + 1),
              (2 * |Q.coeff k|) * (K * Real.exp (-(1 / 4 : ℝ) * x)) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_le : (k : ℝ) ≤ (d : ℝ) :=
              Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
            rw [abs_mul, abs_mul, abs_of_pos two_pos,
              abs_of_pos (mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.exp_pos _))]
            exact mul_le_mul_of_nonneg_left (hpow_le _ (by linarith) hx1) (by positivity)
      _ = ∑ k ∈ Finset.range (d + 1), (2 * (|Q.coeff k| * K)) * Real.exp (-(1 / 4 : ℝ) * x) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
      _ = (2 * C₁) * Real.exp (-(1 / 4 : ℝ) * x) := by
            dsimp only [C₁]; rw [← Finset.sum_mul, Finset.mul_sum]
    have hg1_bound : |x ^ (2 * γ) * Real.exp (-(x ^ 4 / 2)) * g₁ x| ≤
        C_g1 * Real.exp (-(1 / 4 : ℝ) * x) := by
      have hsum : x ^ (2 * γ) * Real.exp (-(x ^ 4 / 2)) * g₁ x =
          ∑ k ∈ Finset.range (d + 1),
            (Q.coeff k * ((2 * k : ℕ) : ℝ)) *
              (x ^ (2 * γ + ((2 * k - 1 : ℕ) : ℝ)) * Real.exp (-(x ^ 4 / 2))) := by
        dsimp only [g₁]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hp : x ^ (2 * γ) * x ^ (2 * k - 1) = x ^ (2 * γ + ((2 * k - 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast x (2 * k - 1), ← Real.rpow_add hx0]
        calc x ^ (2 * γ) * Real.exp (-(x ^ 4 / 2)) *
              (Q.coeff k * ((2 * k : ℕ) : ℝ) * x ^ (2 * k - 1))
            = (Q.coeff k * ((2 * k : ℕ) : ℝ)) *
                ((x ^ (2 * γ) * x ^ (2 * k - 1)) * Real.exp (-(x ^ 4 / 2))) := by
              ring
        _ = (Q.coeff k * ((2 * k : ℕ) : ℝ)) *
              (x ^ (2 * γ + ((2 * k - 1 : ℕ) : ℝ)) * Real.exp (-(x ^ 4 / 2))) := by
              rw [hp]
      rw [hsum]
      calc |∑ k ∈ Finset.range (d + 1),
              (Q.coeff k * ((2 * k : ℕ) : ℝ)) *
                (x ^ (2 * γ + ((2 * k - 1 : ℕ) : ℝ)) * Real.exp (-(x ^ 4 / 2)))|
          ≤ ∑ k ∈ Finset.range (d + 1),
              |(Q.coeff k * ((2 * k : ℕ) : ℝ)) *
                (x ^ (2 * γ + ((2 * k - 1 : ℕ) : ℝ)) * Real.exp (-(x ^ 4 / 2)))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (d + 1),
              (|Q.coeff k| * ((2 * k : ℕ) : ℝ)) * (K * Real.exp (-(1 / 4 : ℝ) * x)) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have h2k_le : ((2 * k - 1 : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by
              have hnat : 2 * k - 1 ≤ 2 * d := by omega
              exact_mod_cast hnat
            rw [abs_mul, abs_mul]
            rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 * k : ℕ) : ℝ)),
              abs_of_pos (mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.exp_pos _))]
            exact mul_le_mul_of_nonneg_left (hpow_le _ (by linarith) hx1) (by positivity)
      _ = ∑ k ∈ Finset.range (d + 1),
              (|Q.coeff k| * ((2 * k : ℕ) : ℝ) * K) * Real.exp (-(1 / 4 : ℝ) * x) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
      _ = C_g1 * Real.exp (-(1 / 4 : ℝ) * x) := (Finset.sum_mul _ _ _).symm
    have hΦ'_bound : |deriv Φ x| ≤ C₂ * Real.exp (-(1 / 4 : ℝ) * x) := by
      have hFt_ioi : ContDiffOn ℝ 2 Ft (Set.Ioi (0 : ℝ)) := hFt_cd.mono Ioi_subset_Ici_self
      rw [bd_deriv_eqOn_open isOpen_Ioi hΦ_eq hx0, bd_deriv_rpow_mul hFt_ioi hx0, hFt_deriv x]
      have h1 : |2 * γ * x ^ (2 * γ - 1) * Ft x| = (2 * |γ|) * (|Φ x| / x) := by
        have hFt_eq_phi : x ^ (2 * γ) * Ft x = Φ x := (hΦ_eq x hx0).symm
        have hrp : |x ^ (2 * γ) * Ft x| = x ^ (2 * γ) * |Ft x| := by
          rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 (2 * γ))]
        rw [bd_rpow_sub_eq_div hx0, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos,
          abs_div, abs_of_pos (Real.rpow_pos_of_pos hx0 (2 * γ)), abs_of_pos hx0,
          ← hFt_eq_phi, hrp]
        ring
      have h1_le : |2 * γ * x ^ (2 * γ - 1) * Ft x| ≤
          (2 * |γ|) * (C₁ * Real.exp (-(1 / 4 : ℝ) * x)) := by
        rw [h1]
        have hdiv : |Φ x| / x ≤ |Φ x| := div_le_self (abs_nonneg _) hx1
        exact mul_le_mul_of_nonneg_left (hdiv.trans hΦ_bound) (by positivity)
      have h2_eq : x ^ (2 * γ) * (Real.exp (-(x ^ 4 / 2)) * (g₁ x - 2 * x ^ 3 * g x)) =
          x ^ (2 * γ) * Real.exp (-(x ^ 4 / 2)) * g₁ x - 2 * x ^ 3 * Φ x := by
        dsimp only [Φ]; rw [hg_eq x]; ring
      rw [h2_eq]
      have htri1 := abs_add_le
        (2 * γ * x ^ (2 * γ - 1) * Ft x)
        (x ^ (2 * γ) * Real.exp (-(x ^ 4 / 2)) * g₁ x - 2 * x ^ 3 * Φ x)
      have htri2 := abs_sub
        (x ^ (2 * γ) * Real.exp (-(x ^ 4 / 2)) * g₁ x)
        (2 * x ^ 3 * Φ x)
      have hC₂ : C₂ * Real.exp (-(1 / 4 : ℝ) * x) =
          (2 * |γ|) * (C₁ * Real.exp (-(1 / 4 : ℝ) * x)) +
            (C_g1 * Real.exp (-(1 / 4 : ℝ) * x) + (2 * C₁) * Real.exp (-(1 / 4 : ℝ) * x)) := by
        dsimp only [C₂]; ring
      linarith
    exact ⟨hΦ_bound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le),
      hΦ'_bound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)⟩
  have hΦ_ioi : ContDiffOn ℝ 2 Φ (Set.Ioi (0 : ℝ)) :=
    ((contDiffOn_fun_id.rpow_const_of_ne fun x hx ↦ (mem_Ioi.mp hx).ne').mul
      (hFt_cd.mono Ioi_subset_Ici_self)).congr hΦ_eq
  have ⟨C, a, ha, hdec⟩ := hdecay
  have hint_i : ∀ i : ℕ, IntegrableOn (fun x : ℝ ↦ x ^ (2 * i) * Φ x) (Set.Ioi (0 : ℝ)) :=
    fun i ↦ bd_integrableOn_Ioi_bessis_moment hγ hΦ_eq
      (hFt_cd.continuousOn.mono Icc_subset_Ici_self) hΦ_ioi.continuousOn ha
      (fun x hx ↦ (hdec x hx).1) i
  have hpos : 0 < ∫ x in Set.Ioi (0 : ℝ), Q.eval (x ^ 2) * Φ x := by
    have hf_eq : (fun x : ℝ ↦ Q.eval (x ^ 2) * Φ x) =
        fun x : ℝ ↦ ∑ k ∈ Finset.range (d + 1), Q.coeff k * (x ^ (2 * k) * Φ x) := by
      ext x
      rw [Q.eval_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← pow_mul]
      ring
    have hf_int : IntegrableOn (fun x : ℝ ↦ Q.eval (x ^ 2) * Φ x) (Set.Ioi (0 : ℝ)) := by
      rw [hf_eq]
      exact integrable_finsetSum _ fun k _ ↦ (hint_i k).const_mul (Q.coeff k)
    have hf_cont : ContinuousOn (fun x : ℝ ↦ Q.eval (x ^ 2) * Φ x) (Set.Ioi (0 : ℝ)) :=
      (Q.continuous.comp (continuous_pow 2)).continuousOn.mul hΦ_ioi.continuousOn
    have hf_nonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ Q.eval (x ^ 2) * Φ x := by
      intro x hx
      have hsq : Q.eval (x ^ 2) * Φ x =
          x ^ (2 * γ) * Real.exp (-(x ^ 4 / 2)) * (Q.eval (x ^ 2)) ^ 2 := by
        dsimp only [Φ]; ring
      rw [hsq]
      exact mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hx _).le (Real.exp_pos _).le)
        (sq_nonneg _)
    have hinf : (Set.Ioo (1 : ℝ) 2).Infinite := Set.Ioo_infinite one_lt_two
    obtain ⟨ξ₀, hξ₀_mem, hξ₀_not_root⟩ := (hinf.sdiff Q.roots.toFinset.finite_toSet).nonempty
    have hξ₀_ne : Q.eval ξ₀ ≠ 0 := fun heval ↦
      hξ₀_not_root (by simp [Multiset.mem_toFinset, mem_roots hQ_ne, heval])
    let x₀ : ℝ := Real.sqrt ξ₀
    have hx₀_pos : x₀ ∈ Set.Ioi (0 : ℝ) := Real.sqrt_pos.mpr (lt_trans zero_lt_one hξ₀_mem.1)
    have hx₀_sq : x₀ ^ 2 = ξ₀ := Real.sq_sqrt (lt_trans zero_lt_one hξ₀_mem.1).le
    have hval_pos : 0 < Q.eval (x₀ ^ 2) * Φ x₀ := by
      have hsq : Q.eval (x₀ ^ 2) * Φ x₀ =
          x₀ ^ (2 * γ) * Real.exp (-(x₀ ^ 4 / 2)) * (Q.eval (x₀ ^ 2)) ^ 2 := by
        dsimp only [Φ]; ring
      rw [hsq, hx₀_sq]
      exact mul_pos (mul_pos (Real.rpow_pos_of_pos hx₀_pos _) (Real.exp_pos _))
        (sq_pos_of_ne_zero hξ₀_ne)
    exact bd_integral_Ioi_pos_of_nonneg_of_pos hf_int hf_cont hf_nonneg hx₀_pos hval_pos
  exact ⟨hΦ_eq, hFt_cd, hFt_d0, hdecay, hint_i, hpos⟩

/-- **QES-form quantization theorem**: under `-1 / 2 < γ` and `4 * n₀ + 2 * γ + m + 3 = 0`,
if a nonzero polynomial `Q` with `Q.natDegree ≤ n₀` yields a solution
`Φ x = x ^ (2 * γ) * exp (-(x ^ 4 / 2)) * Q.eval (x ^ 2)` of the Bessis differential equation
on `(0, ∞)`, then `(bdEnergyPoly γ n₀).eval E = 0`. -/
theorem bd_qes_root_of_qes_form {γ m E : ℝ} (hγ : -1 / 2 < γ) (n₀ : ℕ)
    (hqes : 4 * (n₀ : ℝ) + 2 * γ + m + 3 = 0)
    {Q : ℝ[X]} (hQ_ne : Q ≠ 0) (hQ_deg : Q.natDegree ≤ n₀)
    (hQ_ode : ∀ x ∈ Set.Ioi (0 : ℝ),
      let Φ : ℝ → ℝ := fun y ↦ y ^ (2 * γ) * Real.exp (-(y ^ 4 / 2)) * Q.eval (y ^ 2)
      x * deriv (deriv Φ) x + 2 * (-γ + x ^ 4) * deriv Φ x +
        (-2 * γ - m + 3) * x ^ 3 * Φ x + E * x * Φ x + (2 * γ / x) * Φ x = 0) :
    (bdEnergyPoly γ n₀).eval E = 0 := by
  obtain ⟨hΦ_eq, hFt_cd, hFt_d0, hdecay, hint_i, hpos⟩ := bd_qes_form_properties hγ hQ_ne
  by_contra hE
  have hmom := bd_qes_moments_eq_zero_of_energyPoly_ne_zero hγ n₀ hqes hΦ_eq hFt_cd hFt_d0
    hdecay hQ_ode hE
  let Φ : ℝ → ℝ := fun y ↦ y ^ (2 * γ) * Real.exp (-(y ^ 4 / 2)) * Q.eval (y ^ 2)
  have hfun : (fun x : ℝ ↦ Q.eval (x ^ 2) * Φ x) =
      fun x : ℝ ↦ ∑ k ∈ Finset.range (Q.natDegree + 1),
        Q.coeff k * (x ^ (2 * k) * Φ x) := by
    ext x
    rw [Q.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← pow_mul]
    ring
  have hzero : ∫ x in Set.Ioi (0 : ℝ), Q.eval (x ^ 2) * Φ x = 0 := by
    rw [hfun, integral_finsetSum _ fun k _ ↦ (hint_i k).const_mul (Q.coeff k)]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [integral_const_mul,
      hmom k ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hQ_deg), mul_zero]
  linarith

private lemma prod_X_sub_C_dvd_of_roots {P : ℝ[X]} {n : ℕ} {r : Fin n → ℝ}
    (hr_mono : StrictMono r) (hr_root : ∀ i : Fin n, P.eval (r i) = 0) :
    (∏ i : Fin n, (X - C (r i))) ∣ P := by
  refine Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ ?_)
    (fun i _ ↦ dvd_iff_isRoot.mpr (hr_root i))
  refine ⟨-C ((r i - r j)⁻¹), C ((r i - r j)⁻¹), ?_⟩
  dsimp only
  calc (-C ((r i - r j)⁻¹)) * (X - C (r i)) + C ((r i - r j)⁻¹) * (X - C (r j))
      = C ((r i - r j)⁻¹) * (C (r i) - C (r j)) := by ring
  _ = C ((r i - r j)⁻¹ * (r i - r j)) := by rw [← C_sub, ← C_mul]
  _ = 1 := by rw [inv_mul_cancel₀ (sub_ne_zero.mpr (hr_mono.injective.ne hij)), C_1]

/-- Proportionality `bdEnergyPoly γ n₀ = C c₀ * bdHillPoly γ m (n₀ + 1)` (`c₀ ≠ 0`) under
`-1 / 2 < γ` and `4 * n₀ + 2 * γ + m + 3 = 0`. -/
theorem bdEnergyPoly_eq_mul_hillPoly {γ m : ℝ} (hγ : -1 / 2 < γ) (n₀ : ℕ)
    (hqes : 4 * (n₀ : ℝ) + 2 * γ + m + 3 = 0) :
    ∃ c₀ : ℝ, c₀ ≠ 0 ∧ bdEnergyPoly γ n₀ = C c₀ * bdHillPoly γ m (n₀ + 1) := by
  obtain ⟨hQ_deg, hQ_lc, r, hr_mono, hr_root⟩ := bdHillPoly_distinct_roots hγ n₀ hqes
  set Q_H := bdHillPoly γ m (n₀ + 1)
  have hQ_ne : Q_H ≠ 0 := leadingCoeff_ne_zero.mp hQ_lc
  let P_prod : ℝ[X] := ∏ i : Fin (n₀ + 1), (X - C (r i))
  have hP_monic : P_prod.Monic := monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (r i)
  have hP_deg : P_prod.natDegree = n₀ + 1 := by
    rw [natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (r i)]
    simp
  have hP_dvd_QH : P_prod ∣ Q_H := prod_X_sub_C_dvd_of_roots hr_mono hr_root
  obtain ⟨D, hD⟩ := hP_dvd_QH
  have hQH_ne : Q_H ≠ 0 := hQ_ne
  rw [hD] at hQH_ne
  have hD_ne : D ≠ 0 := right_ne_zero_of_mul hQH_ne
  have hD_deg : D.natDegree = 0 := by
    have h : Q_H.natDegree = n₀ + 1 := hQ_deg
    rw [hD, natDegree_mul hP_monic.ne_zero hD_ne, hP_deg] at h
    omega
  set cD : ℝ := D.coeff 0
  have hD_eq : D = C cD := eq_C_of_natDegree_eq_zero hD_deg
  have hQH_eq : Q_H = C cD * P_prod := by
    rw [hD, hD_eq, mul_comm]
  have hDc_ne : cD ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul] at hQH_eq
    exact hQ_ne hQH_eq
  have hE_roots : ∀ i : Fin (n₀ + 1), (bdEnergyPoly γ n₀).eval (r i) = 0 := by
    intro i
    have hzero : bdHillCoeff γ m (r i) (n₀ + 1) = 0 := by
      have h := hr_root i
      dsimp only [Q_H] at h
      rw [bdHillPoly_eval] at h
      exact h
    obtain ⟨hH_ne, hH_deg, hH_ode⟩ := bdHillPoly_qes_bessis_ode hγ n₀ hqes hzero
    exact bd_qes_root_of_qes_form hγ n₀ hqes hH_ne hH_deg hH_ode
  have hP_dvd_E : P_prod ∣ bdEnergyPoly γ n₀ := prod_X_sub_C_dvd_of_roots hr_mono hE_roots
  obtain ⟨F, hF⟩ := hP_dvd_E
  obtain ⟨hE_deg, hE_lc⟩ := bdEnergyPoly_natDegree_leadingCoeff γ n₀
  have hE_ne : bdEnergyPoly γ n₀ ≠ 0 := leadingCoeff_ne_zero.mp hE_lc
  have hE_ne' : P_prod * F ≠ 0 := hF ▸ hE_ne
  have hF_ne : F ≠ 0 := right_ne_zero_of_mul hE_ne'
  have hF_deg : F.natDegree = 0 := by
    have h := hE_deg
    rw [hF, natDegree_mul hP_monic.ne_zero hF_ne, hP_deg] at h
    omega
  set cF : ℝ := F.coeff 0
  have hF_eq : F = C cF := eq_C_of_natDegree_eq_zero hF_deg
  have hE_eq : bdEnergyPoly γ n₀ = C cF * P_prod := by
    rw [hF, hF_eq, mul_comm]
  have hFc_ne : cF ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul] at hE_eq
    exact hE_ne hE_eq
  refine ⟨cF * cD⁻¹, mul_ne_zero hFc_ne (inv_ne_zero hDc_ne), ?_⟩
  rw [hE_eq, hQH_eq, ← mul_assoc, ← C_mul]
  congr 2
  field_simp [hDc_ne]

/-- Exact equivalence between roots of `bdEnergyPoly γ n₀` and Hill series truncation
`bdHillCoeff γ m E (n₀ + 1) = 0` under `-1 / 2 < γ` and `4 * n₀ + 2 * γ + m + 3 = 0`. -/
theorem bdEnergyPoly_eval_eq_zero_iff {γ m : ℝ} (hγ : -1 / 2 < γ) (n₀ : ℕ)
    (hqes : 4 * (n₀ : ℝ) + 2 * γ + m + 3 = 0) (E : ℝ) :
    (bdEnergyPoly γ n₀).eval E = 0 ↔ bdHillCoeff γ m E (n₀ + 1) = 0 := by
  obtain ⟨c₀, hc₀, heq⟩ := bdEnergyPoly_eq_mul_hillPoly hγ n₀ hqes
  rw [heq, eval_mul, eval_C, mul_eq_zero, or_iff_right hc₀, bdHillPoly_eval]

/-- Existence of `n₀ + 1` strictly increasing real roots of `bdEnergyPoly γ n₀` for `-1 / 2 < γ`.
-/
theorem bdEnergyPoly_distinct_roots {γ : ℝ} (hγ : -1 / 2 < γ) (n₀ : ℕ) :
    ∃ r : Fin (n₀ + 1) → ℝ, StrictMono r ∧
      ∀ i : Fin (n₀ + 1), (bdEnergyPoly γ n₀).eval (r i) = 0 := by
  let m : ℝ := -(4 * (n₀ : ℝ) + 2 * γ + 3)
  have hqes : 4 * (n₀ : ℝ) + 2 * γ + m + 3 = 0 := by dsimp only [m]; ring
  obtain ⟨_, _, r, hr_mono, hr_root⟩ := bdHillPoly_distinct_roots hγ n₀ hqes
  refine ⟨r, hr_mono, fun i ↦ ?_⟩
  rw [bdEnergyPoly_eval_eq_zero_iff hγ n₀ hqes]
  have h := hr_root i
  rwa [bdHillPoly_eval] at h

/-! ### 6. Two-Column Moment Reduction & `2 × 2` OPPQ Determinant Factorization -/

/-- First tail-moment multiplier sequence `bdTailPolyA γ n₀ k` expressing the `ν (n₀ + 1)`
component of `ν (n₀ + 1 + k)` for `k : ℕ`. -/
@[expose]
noncomputable def bdTailPolyA (γ : ℝ) (n₀ : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => C (1 / 4 : ℝ) * X
  | k + 2 =>
      C ((4 * ((k + 2 : ℕ) : ℝ))⁻¹) *
        (X * bdTailPolyA γ n₀ (k + 1) +
          C (((n₀ + k + 2 : ℕ) : ℝ) *
            (4 * (n₀ : ℝ) + 4 * ((k + 1 : ℕ) : ℝ) + 2 + 4 * γ)) *
            bdTailPolyA γ n₀ k)

/-- Zero-index value `bdTailPolyA γ n₀ 0 = 1`. -/
@[simp, grind =]
theorem bdTailPolyA_zero (γ : ℝ) (n₀ : ℕ) :
    bdTailPolyA γ n₀ 0 = 1 := by
  simp [bdTailPolyA]

/-- First-index value `bdTailPolyA γ n₀ 1 = C (1 / 4) * X`. -/
@[simp, grind =]
theorem bdTailPolyA_one (γ : ℝ) (n₀ : ℕ) :
    bdTailPolyA γ n₀ 1 = C (1 / 4 : ℝ) * X := by
  simp [bdTailPolyA]

/-- Recurrence relation for `bdTailPolyA` at index `k + 2`. -/
@[simp, grind =]
theorem bdTailPolyA_add_two (γ : ℝ) (n₀ k : ℕ) :
    bdTailPolyA γ n₀ (k + 2) =
      C ((4 * ((k + 2 : ℕ) : ℝ))⁻¹) *
        (X * bdTailPolyA γ n₀ (k + 1) +
          C (((n₀ + k + 2 : ℕ) : ℝ) *
            (4 * (n₀ : ℝ) + 4 * ((k + 1 : ℕ) : ℝ) + 2 + 4 * γ)) *
            bdTailPolyA γ n₀ k) := by
  simp [bdTailPolyA]

/-- Definitional unfolding of `bdTailPolyA`. -/
theorem bdTailPolyA_def (γ : ℝ) (n₀ k : ℕ) :
    bdTailPolyA γ n₀ k =
      match k with
      | 0 => 1
      | 1 => C (1 / 4 : ℝ) * X
      | j + 2 =>
          C ((4 * ((j + 2 : ℕ) : ℝ))⁻¹) *
            (X * bdTailPolyA γ n₀ (j + 1) +
              C (((n₀ + j + 2 : ℕ) : ℝ) *
                (4 * (n₀ : ℝ) + 4 * ((j + 1 : ℕ) : ℝ) + 2 + 4 * γ)) *
                bdTailPolyA γ n₀ j) := by
  rcases k with _ | _ | j
  · exact bdTailPolyA_zero γ n₀
  · exact bdTailPolyA_one γ n₀
  · exact bdTailPolyA_add_two γ n₀ j

/-- Second tail-moment multiplier sequence `bdTailPolyB γ n₀ k` expressing the `ν 0`
component of `ν (n₀ + 1 + k)` for `k : ℕ`. -/
@[expose]
noncomputable def bdTailPolyB (γ : ℝ) (n₀ : ℕ) : ℕ → ℝ[X]
  | 0 => 0
  | 1 =>
      C (((n₀ + 1 : ℕ) : ℝ) * (4 * (n₀ : ℝ) + 2 + 4 * γ) / 4) * bdLambda γ n₀ n₀
  | k + 2 =>
      C ((4 * ((k + 2 : ℕ) : ℝ))⁻¹) *
        (X * bdTailPolyB γ n₀ (k + 1) +
          C (((n₀ + k + 2 : ℕ) : ℝ) *
            (4 * (n₀ : ℝ) + 4 * ((k + 1 : ℕ) : ℝ) + 2 + 4 * γ)) *
            bdTailPolyB γ n₀ k)

/-- Zero-index value `bdTailPolyB γ n₀ 0 = 0`. -/
@[simp, grind =]
theorem bdTailPolyB_zero (γ : ℝ) (n₀ : ℕ) :
    bdTailPolyB γ n₀ 0 = 0 := by
  simp [bdTailPolyB]

/-- First-index value `bdTailPolyB γ n₀ 1`. -/
@[simp, grind =]
theorem bdTailPolyB_one (γ : ℝ) (n₀ : ℕ) :
    bdTailPolyB γ n₀ 1 =
      C (((n₀ + 1 : ℕ) : ℝ) * (4 * (n₀ : ℝ) + 2 + 4 * γ) / 4) * bdLambda γ n₀ n₀ := by
  simp [bdTailPolyB]

/-- Recurrence relation for `bdTailPolyB` at index `k + 2`. -/
@[simp, grind =]
theorem bdTailPolyB_add_two (γ : ℝ) (n₀ k : ℕ) :
    bdTailPolyB γ n₀ (k + 2) =
      C ((4 * ((k + 2 : ℕ) : ℝ))⁻¹) *
        (X * bdTailPolyB γ n₀ (k + 1) +
          C (((n₀ + k + 2 : ℕ) : ℝ) *
            (4 * (n₀ : ℝ) + 4 * ((k + 1 : ℕ) : ℝ) + 2 + 4 * γ)) *
            bdTailPolyB γ n₀ k) := by
  simp [bdTailPolyB]

/-- Definitional unfolding of `bdTailPolyB`. -/
theorem bdTailPolyB_def (γ : ℝ) (n₀ k : ℕ) :
    bdTailPolyB γ n₀ k =
      match k with
      | 0 => 0
      | 1 =>
          C (((n₀ + 1 : ℕ) : ℝ) * (4 * (n₀ : ℝ) + 2 + 4 * γ) / 4) * bdLambda γ n₀ n₀
      | j + 2 =>
          C ((4 * ((j + 2 : ℕ) : ℝ))⁻¹) *
            (X * bdTailPolyB γ n₀ (j + 1) +
              C (((n₀ + j + 2 : ℕ) : ℝ) *
                (4 * (n₀ : ℝ) + 4 * ((j + 1 : ℕ) : ℝ) + 2 + 4 * γ)) *
                bdTailPolyB γ n₀ j) := by
  rcases k with _ | _ | j
  · exact bdTailPolyB_zero γ n₀
  · exact bdTailPolyB_one γ n₀
  · exact bdTailPolyB_add_two γ n₀ j

/-- Two-column polynomial moment-reduction matrix `bdMomentPolyMatrix γ n₀ i ℓ` expressing
every moment `ν i` as `bdMomentPolyMatrix γ n₀ i 0 * ν 0 + bdMomentPolyMatrix γ n₀ i 1 * ν (n₀ + 1)`
under `4 * n₀ + 2 * γ + m + 3 = 0`. -/
@[expose]
noncomputable def bdMomentPolyMatrix (γ : ℝ) (n₀ i : ℕ) (ℓ : Fin 2) : ℝ[X] :=
  if i ≤ n₀ then
    if ℓ.1 = 0 then bdLambda γ n₀ i else 0
  else
    if ℓ.1 = 0 then bdTailPolyB γ n₀ (i - (n₀ + 1)) else bdTailPolyA γ n₀ (i - (n₀ + 1))

/-- Definitional unfolding of `bdMomentPolyMatrix`. -/
theorem bdMomentPolyMatrix_def (γ : ℝ) (n₀ i : ℕ) (ℓ : Fin 2) :
    bdMomentPolyMatrix γ n₀ i ℓ =
      if i ≤ n₀ then
        if ℓ.1 = 0 then bdLambda γ n₀ i else 0
      else
        if ℓ.1 = 0 then bdTailPolyB γ n₀ (i - (n₀ + 1)) else bdTailPolyA γ n₀ (i - (n₀ + 1)) :=
  rfl

/-- Application lemma for `bdMomentPolyMatrix`. -/
@[simp, grind =]
theorem bdMomentPolyMatrix_apply (γ : ℝ) (n₀ i : ℕ) (ℓ : Fin 2) :
    bdMomentPolyMatrix γ n₀ i ℓ =
      if i ≤ n₀ then
        if ℓ.1 = 0 then bdLambda γ n₀ i else 0
      else
        if ℓ.1 = 0 then bdTailPolyB γ n₀ (i - (n₀ + 1)) else bdTailPolyA γ n₀ (i - (n₀ + 1)) :=
  rfl

/-- Coefficient `bdOrthonormalCoeff s j i` of `ξ ^ i` in the `j`-th orthonormal polynomial for
the reduced Bender–Dunne weight `bdWeight s` on `(0, ∞)`. -/
@[expose]
noncomputable def bdOrthonormalCoeff (s : ℝ) (j i : ℕ) : ℝ :=
  (orthonormalPoly
    (gramSchmidtMonicPoly (Set.Ioi (0 : ℝ)) (bdWeight s))
    (gramSchmidtNormSq (Set.Ioi (0 : ℝ)) (bdWeight s)) j).coeff i

/-- Definitional unfolding of `bdOrthonormalCoeff`. -/
theorem bdOrthonormalCoeff_def (s : ℝ) (j i : ℕ) :
    bdOrthonormalCoeff s j i =
      (orthonormalPoly
        (gramSchmidtMonicPoly (Set.Ioi (0 : ℝ)) (bdWeight s))
        (gramSchmidtNormSq (Set.Ioi (0 : ℝ)) (bdWeight s)) j).coeff i :=
  rfl

/-- Application lemma for `bdOrthonormalCoeff`. -/
@[simp, grind =]
theorem bdOrthonormalCoeff_apply (s : ℝ) (j i : ℕ) :
    bdOrthonormalCoeff s j i =
      (orthonormalPoly
        (gramSchmidtMonicPoly (Set.Ioi (0 : ℝ)) (bdWeight s))
        (gramSchmidtNormSq (Set.Ioi (0 : ℝ)) (bdWeight s)) j).coeff i :=
  rfl

private lemma bdTailPoly_moment_eq {γ m E : ℝ} {n₀ : ℕ}
    (hqes : 4 * (n₀ : ℝ) + 2 * γ + m + 3 = 0) {ν : ℕ → ℝ}
    (hrec : ∀ ρ : ℕ, (4 * (ρ : ℝ) + 2 * γ + m + 3) * ν (ρ + 1) =
      E * ν ρ + (ρ : ℝ) * (4 * (ρ : ℝ) - 2 + 4 * γ) * ν (ρ - 1)) :
    ∀ k : ℕ, ν (n₀ + 1 + k) =
      (bdTailPolyB γ n₀ k).eval E * ν 0 + (bdTailPolyA γ n₀ k).eval E * ν (n₀ + 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | j
    · simp
    · have hr := hrec (n₀ + 1)
      have hcoef : 4 * ((n₀ + 1 : ℕ) : ℝ) + 2 * γ + m + 3 = 4 := by push_cast; linarith
      have hn0 : ν n₀ = (bdLambda γ n₀ n₀).eval E * ν 0 :=
        bdLambda_moment_eq hqes hrec n₀ le_rfl
      rw [show (n₀ + 1 : ℕ) - 1 = n₀ by rfl, hcoef, hn0] at hr
      rw [show n₀ + 1 + (0 + 1) = n₀ + 1 + 1 by rfl, bdTailPolyB_one, bdTailPolyA_one]
      simp only [eval_mul, eval_C, eval_X]
      have hcast : ((n₀ + 1 : ℕ) : ℝ) = (n₀ : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hr ⊢
      linear_combination (1 / 4 : ℝ) * hr
    · have hr := hrec (n₀ + 1 + (j + 1))
      have hden : 4 * ((j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hcoef : 4 * ((n₀ + 1 + (j + 1) : ℕ) : ℝ) + 2 * γ + m + 3 =
          4 * ((j + 2 : ℕ) : ℝ) := by
        push_cast; linarith
      have ih1 := ih (j + 1) (by omega)
      have ih0 := ih j (by omega)
      rw [show n₀ + 1 + (j + 1) - 1 = n₀ + 1 + j by omega, hcoef, ih1, ih0] at hr
      rw [show n₀ + 1 + (j + 1 + 1) = n₀ + 1 + (j + 1) + 1 by rfl,
        bdTailPolyB_add_two, bdTailPolyA_add_two]
      simp only [eval_mul, eval_C, eval_add, eval_X]
      have hmul := congrArg ((4 * ((j + 2 : ℕ) : ℝ))⁻¹ * ·) hr
      have hinv : (4 * ((j + 2 : ℕ) : ℝ))⁻¹ *
          ((4 * ((j + 2 : ℕ) : ℝ)) * ν (n₀ + 1 + (j + 1) + 1)) =
          ν (n₀ + 1 + (j + 1) + 1) := by
        rw [← mul_assoc, inv_mul_cancel₀ hden, one_mul]
      rw [hinv] at hmul
      have hsub_coef :
          ((n₀ + 1 + (j + 1) : ℕ) : ℝ) * (4 * ((n₀ + 1 + (j + 1) : ℕ) : ℝ) - 2 + 4 * γ) =
            ((n₀ + j + 2 : ℕ) : ℝ) * (4 * (n₀ : ℝ) + 4 * ((j + 1 : ℕ) : ℝ) + 2 + 4 * γ) := by
        push_cast; ring
      rw [hsub_coef] at hmul
      linear_combination hmul

private lemma bdMomentPolyMatrix_moment_eq {γ m E : ℝ} {n₀ : ℕ}
    (hqes : 4 * (n₀ : ℝ) + 2 * γ + m + 3 = 0) {ν : ℕ → ℝ}
    (hrec : ∀ ρ : ℕ, (4 * (ρ : ℝ) + 2 * γ + m + 3) * ν (ρ + 1) =
      E * ν ρ + (ρ : ℝ) * (4 * (ρ : ℝ) - 2 + 4 * γ) * ν (ρ - 1)) :
    ∀ i : ℕ, ν i =
      (bdMomentPolyMatrix γ n₀ i 0).eval E * ν 0 +
        (bdMomentPolyMatrix γ n₀ i 1).eval E * ν (n₀ + 1) := by
  intro i
  by_cases hi : i ≤ n₀
  · simp only [bdMomentPolyMatrix_apply, hi, ↓reduceIte, Fin.val_zero, Fin.val_one, one_ne_zero,
      eval_zero, zero_mul, add_zero]
    exact bdLambda_moment_eq hqes hrec i hi
  · have hi_gt : n₀ + 1 ≤ i := by omega
    have hi_eq : n₀ + 1 + (i - (n₀ + 1)) = i := Nat.add_sub_cancel' hi_gt
    simp only [bdMomentPolyMatrix_apply, hi, ↓reduceIte, Fin.val_zero, Fin.val_one, one_ne_zero]
    have htail := bdTailPoly_moment_eq hqes hrec (i - (n₀ + 1))
    rwa [hi_eq] at htail

/-- **Exact `2 × 2` OPPQ determinant factorization (`bd_two_by_two_factorization`)**: for every
`0 < s`, `n₀ : ℕ`, and `N ≥ n₀ + 1`, the Bender–Dunne QES energy polynomial
`bdEnergyPoly (2 * s - 1 / 2) n₀` divides the `2 × 2` OPPQ determinant
`oppqTwoByTwoDet (bdOrthonormalCoeff s) (bdMomentPolyMatrix (2 * s - 1 / 2) n₀) N` in `ℝ[X]`.
-/
theorem bd_two_by_two_factorization {s : ℝ} (hs : 0 < s) (n₀ : ℕ) :
    ∀ N : ℕ, n₀ + 1 ≤ N →
      bdEnergyPoly (2 * s - 1 / 2) n₀ ∣
        oppqTwoByTwoDet (bdOrthonormalCoeff s) (bdMomentPolyMatrix (2 * s - 1 / 2) n₀) N := by
  intro N hN
  let γ : ℝ := 2 * s - 1 / 2
  have hγ : -1 / 2 < γ := by dsimp only [γ]; linarith
  let m : ℝ := -(4 * (n₀ : ℝ) + 2 * γ + 3)
  have hqes : 4 * (n₀ : ℝ) + 2 * γ + m + 3 = 0 := by dsimp only [m]; ring
  let M := bdMomentPolyMatrix γ n₀
  let Ξ := bdOrthonormalCoeff s
  let D := oppqTwoByTwoDet Ξ M N
  obtain ⟨_, _, r, hr_mono, hr_root⟩ := bdHillPoly_distinct_roots hγ n₀ hqes
  obtain ⟨c₀, hc₀, heq⟩ := bdEnergyPoly_eq_mul_hillPoly hγ n₀ hqes
  let P_prod : ℝ[X] := ∏ k : Fin (n₀ + 1), (X - C (r k))
  have hP_monic : P_prod.Monic := monic_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C (r k)
  have hP_deg : P_prod.natDegree = n₀ + 1 := by
    rw [natDegree_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C (r k)]
    simp
  obtain ⟨hQH_deg, hQH_lc, _⟩ := bdHillPoly_distinct_roots hγ n₀ hqes
  have hQH_ne : bdHillPoly γ m (n₀ + 1) ≠ 0 := leadingCoeff_ne_zero.mp hQH_lc
  obtain ⟨Q_rem, hQ_rem⟩ := prod_X_sub_C_dvd_of_roots hr_mono hr_root
  have hQH_ne' : P_prod * Q_rem ≠ 0 := hQ_rem ▸ hQH_ne
  have hQ_rem_ne : Q_rem ≠ 0 := right_ne_zero_of_mul hQH_ne'
  have hQ_rem_deg : Q_rem.natDegree = 0 := by
    have h := hQH_deg
    rw [hQ_rem, natDegree_mul hP_monic.ne_zero hQ_rem_ne, hP_deg] at h
    omega
  set cQ : ℝ := Q_rem.coeff 0
  have hQ_rem_eq : Q_rem = C cQ := eq_C_of_natDegree_eq_zero hQ_rem_deg
  have hQH_prod : bdHillPoly γ m (n₀ + 1) = C cQ * P_prod := by
    rw [hQ_rem, hQ_rem_eq, mul_comm]
  have hE_prod : bdEnergyPoly γ n₀ = C (c₀ * cQ) * P_prod := by
    rw [heq, hQH_prod, ← mul_assoc, ← C_mul]
  have hP_dvd_D : P_prod ∣ D := by
    refine prod_X_sub_C_dvd_of_roots hr_mono fun k ↦ ?_
    let E := r k
    have hzero : bdHillCoeff γ m E (n₀ + 1) = 0 := by
      have h := hr_root k
      rwa [bdHillPoly_eval] at h
    obtain ⟨hH_ne, hH_deg, hH_ode⟩ := bdHillPoly_qes_bessis_ode hγ n₀ hqes hzero
    let H : ℝ[X] := ∑ j ∈ Finset.range (n₀ + 1), C (bdHillCoeff γ m E j) * X ^ j
    let Φ : ℝ → ℝ := fun y ↦ y ^ (2 * γ) * Real.exp (-(y ^ 4 / 2)) * H.eval (y ^ 2)
    obtain ⟨hΦ_eq, hFt_cd, hFt_d0, hdecay, hint_i, hpos⟩ := bd_qes_form_properties hγ hH_ne
    let ν : ℕ → ℝ := fun i ↦ ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * i) * Φ x
    have hrec : ∀ ρ : ℕ, (4 * (ρ : ℝ) + 2 * γ + m + 3) * ν (ρ + 1) =
        E * ν ρ + (ρ : ℝ) * (4 * (ρ : ℝ) - 2 + 4 * γ) * ν (ρ - 1) :=
      bd_bessis_moment_eq hγ hΦ_eq hFt_cd hFt_d0 hdecay hH_ode
    have hν_repr : ∀ i : ℕ,
        ν i = (M i 0).eval E * ν 0 + (M i 1).eval E * ν (n₀ + 1) :=
      bdMomentPolyMatrix_moment_eq hqes hrec
    let P_orth := orthonormalPoly
      (gramSchmidtMonicPoly (Set.Ioi (0 : ℝ)) (bdWeight s))
      (gramSchmidtNormSq (Set.Ioi (0 : ℝ)) (bdWeight s))
    have hO : IsOrthonormalOn (Set.Ioi (0 : ℝ)) (bdWeight s) P_orth :=
      (bdWeight_orthogonal hs).isOrthonormalOn_orthonormalPoly
    have hrow_zero : ∀ j : ℕ, n₀ + 1 ≤ j →
        (∑ i ∈ Finset.range (j + 1), C (Ξ j i) * M i 0).eval E * ν 0 +
          (∑ i ∈ Finset.range (j + 1), C (Ξ j i) * M i 1).eval E * ν (n₀ + 1) = 0 := by
      intro j hj
      have horth := hO.orthoProjCoeff_eq_zero_of_mul_weight
        (Ψ := fun ξ ↦ H.eval ξ * bdWeight s ξ) (Q := H) (d := n₀)
        (fun _ _ ↦ rfl) (Or.inr (by change H.natDegree ≤ n₀ at hH_deg; exact hH_deg))
        (by omega : n₀ + 1 ≤ j)
      have hInt_j : ∀ i ≤ (P_orth j).natDegree,
          IntegrableOn (fun ξ : ℝ ↦ ξ ^ i * (H.eval ξ * bdWeight s ξ)) (Set.Ioi (0 : ℝ)) := by
        intro i _
        have hfun : (fun ξ : ℝ ↦ ξ ^ i * (H.eval ξ * bdWeight s ξ)) =
            fun ξ : ℝ ↦ ∑ r' ∈ Finset.range (H.natDegree + 1),
              H.coeff r' * (ξ ^ (i + r') * bdWeight s ξ) := by
          ext ξ
          rw [H.eval_eq_sum_range, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r' _ ↦ ?_
          rw [pow_add]
          ring
        rw [hfun]
        exact integrable_finsetSum _ fun r' _ ↦
          (integrableOn_Ioi_pow_mul_bdWeight hs (i + r')).const_mul (H.coeff r')
      have hexp := orthoProjCoeff_eq_sum_coeff_mul_integral hInt_j
      rw [horth, hO.natDegree j] at hexp
      have hsum_ν : ∑ i ∈ Finset.range (j + 1), Ξ j i * ν i = 0 := by
        trans ∑ i ∈ Finset.range (j + 1),
            (P_orth j).coeff i * ∫ x in Set.Ioi (0 : ℝ), x ^ i * (H.eval x * bdWeight s x)
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [Ξ, P_orth, bdOrthonormalCoeff, ν, Φ]
          congr 1
          have hchg := bdWeight_moment_mul_poly_eq (s := s) H i
          have h2s : 2 * (2 * s - 1 / 2) = 2 * γ := rfl
          rw [h2s] at hchg
          rw [← hchg]
          simp_rw [mul_assoc]
        · exact hexp.symm
      have hlin : ∑ i ∈ Finset.range (j + 1), Ξ j i * ν i =
          (∑ i ∈ Finset.range (j + 1), C (Ξ j i) * M i 0).eval E * ν 0 +
            (∑ i ∈ Finset.range (j + 1), C (Ξ j i) * M i 1).eval E * ν (n₀ + 1) := by
        simp only [← Polynomial.coe_evalRingHom, map_sum, map_mul, Finset.sum_mul]
        simp only [Polynomial.coe_evalRingHom, eval_C]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hν_repr i]
        ring
      linarith
    have hν0_ne : ν 0 ≠ 0 := by
      intro hν0
      have hzero_int : ∫ x in Set.Ioi (0 : ℝ), H.eval (x ^ 2) * Φ x = 0 := by
        have hfun : (fun x : ℝ ↦ H.eval (x ^ 2) * Φ x) =
            fun x : ℝ ↦ ∑ i ∈ Finset.range (H.natDegree + 1),
              H.coeff i * (x ^ (2 * i) * Φ x) := by
          ext x
          rw [H.eval_eq_sum_range, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← pow_mul]
          ring
        rw [hfun, integral_finsetSum _ fun i _ ↦ (hint_i i).const_mul (H.coeff i)]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi_le : i ≤ n₀ := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hH_deg
        have hνi : ν i = 0 := by
          rw [bdLambda_moment_eq hqes hrec i hi_le, hν0, mul_zero]
        rw [integral_const_mul]
        change H.coeff i * ν i = 0
        rw [hνi, mul_zero]
      linarith
    have hr0 := hrow_zero N hN
    have hr1 := hrow_zero (N + 1) (Nat.le_succ_of_le hN)
    dsimp only [D]
    rw [oppqTwoByTwoDet_eq]
    simp only [oppqTwoByTwoMatrix_apply, Fin.val_zero, Fin.val_one, add_zero,
      eval_sub, eval_mul]
    set a₀₀ := (∑ i ∈ Finset.range (N + 1), C (Ξ N i) * M i 0).eval E
    set a₀₁ := (∑ i ∈ Finset.range (N + 1), C (Ξ N i) * M i 1).eval E
    set a₁₀ := (∑ i ∈ Finset.range (N + 1 + 1), C (Ξ (N + 1) i) * M i 0).eval E
    set a₁₁ := (∑ i ∈ Finset.range (N + 1 + 1), C (Ξ (N + 1) i) * M i 1).eval E
    have hprod_det : (a₀₀ * a₁₁ - a₀₁ * a₁₀) * ν 0 = 0 := by
      calc (a₀₀ * a₁₁ - a₀₁ * a₁₀) * ν 0
          = (a₀₀ * ν 0 + a₀₁ * ν (n₀ + 1)) * a₁₁ - a₀₁ * (a₁₀ * ν 0 + a₁₁ * ν (n₀ + 1)) := by
            ring
      _ = 0 * a₁₁ - a₀₁ * 0 := by rw [hr0, hr1]
      _ = 0 := by ring
    exact (mul_eq_zero.mp hprod_det).resolve_right hν0_ne
  obtain ⟨Q_D, hQ_D⟩ := hP_dvd_D
  have hQ_rem_c : cQ ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul] at hQH_prod
    exact hQH_ne hQH_prod
  have hdenom_ne : c₀ * cQ ≠ 0 := mul_ne_zero hc₀ hQ_rem_c
  refine ⟨C ((c₀ * cQ)⁻¹) * Q_D, ?_⟩
  rw [hE_prod, show oppqTwoByTwoDet (bdOrthonormalCoeff s)
      (bdMomentPolyMatrix (2 * s - 1 / 2) n₀) N = D from rfl, hQ_D]
  calc P_prod * Q_D
      = (C (c₀ * cQ) * C ((c₀ * cQ)⁻¹)) * (P_prod * Q_D) := by
        rw [← C_mul, mul_inv_cancel₀ hdenom_ne, C_1, one_mul]
  _ = (C (c₀ * cQ) * P_prod) * (C ((c₀ * cQ)⁻¹) * Q_D) := by
        ring

/-- Explicit polynomial quotient factorization of the `2 × 2` OPPQ determinant for the
Bender–Dunne sextic potential: for all `0 < s`, `n₀ : ℕ`, and `N ≥ n₀ + 1`,
`oppqTwoByTwoDet Ξ M N = bdEnergyPoly γ n₀ * oppqTwoByTwoQuot (bdEnergyPoly γ n₀) Ξ M N`. -/
theorem bd_two_by_two_factorization_eq_mul {s : ℝ} (hs : 0 < s) (n₀ : ℕ) :
    ∀ N : ℕ, n₀ + 1 ≤ N →
      let γ := 2 * s - 1 / 2
      oppqTwoByTwoDet (bdOrthonormalCoeff s) (bdMomentPolyMatrix γ n₀) N =
        bdEnergyPoly γ n₀ *
          oppqTwoByTwoQuot
            (bdEnergyPoly γ n₀) (bdOrthonormalCoeff s) (bdMomentPolyMatrix γ n₀) N := by
  intro N hN γ
  have hdvd := bd_two_by_two_factorization hs n₀ N hN
  rw [oppqTwoByTwoQuot_def]
  have hne : bdEnergyPoly γ n₀ ≠ 0 :=
    leadingCoeff_ne_zero.mp (bdEnergyPoly_natDegree_leadingCoeff γ n₀).2
  exact (EuclideanDomain.mul_div_cancel' hne hdvd).symm

end Papers.arxiv_1402_5868
end
