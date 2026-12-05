module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei B. Rutkevich, "On the spectrum of
   the discrete $1d$ Schr\"odinger operator with an arbitrary even potential", arXiv:1404.4325
   (v1), https://arxiv.org/abs/1404.4325. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1404_4325.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Half-Line Discrete Wronskian, Regular and Jost Solutions, and Bound States

Basic half-line discrete Schrödinger scattering theory for compactly supported real potentials
$v_j = 0$ ($j > J$), proved under standard Lean axioms:

- Wronskian constancy and general solution representation in terms of two linearly independent
  solutions.
- Regular solution $\varphi(j, z)$, regular polynomials $P_j(z) = z^{j-1}\varphi(j, z)$, degree
  $\deg P_j = 2(j - 1)$, monicity, and constant term normalization.
- Backward Jost solution $f(j, z)$, Green's identity $f(0, z) = \hat{F}(z)$, Wronskian
  $W[f(\cdot, z), f(\cdot, z^{-1})] = z^{-1} - z$, representation of $\varphi(j, p)$ in terms of
  the Jost function $F(p)$ and $f(j, \pm p)$, degree and root factorization of `jostPoly v J`, and
  equivalence between open-unit-disk zeros of $\hat{F}(z)$ and $\ell^2(\mathbb{N})$ bound states
  of `halfLineSchrodingerOp`.

## Main declarations

- `discreteWronskian_const_of_halfLineAction_eq`, `eq_linear_comb_of_discreteWronskian_ne_zero`:
  Wronskian invariance and two-solution basis representation.
- `halfLineAction_regularSol`, `regularSol_inv`, `aeval_regularPoly_eq_pow_mul_regularSol`,
  `monic_regularPoly`, `natDegree_regularPoly_eq`, `natDegree_regularPoly_le`,
  `regularPoly_eval_zero`: regular solution and polynomial properties.
- `halfLineAction_jostSol`, `jostSol_eq_of_le`, `jostPoly_eq_of_le`,
  `discreteWronskian_jostSol_inv`, `jostSol_zero_eq_aeval_jostPoly`, `jostFun`, `jostFun_neg`,
  `regularSol_eq_linear_comb_jostSol`, `regularSol_exp_eq_jostFun`, `jostPoly_eval_zero`,
  `jostPoly_ne_zero`, `natDegree_jostPoly_le`, `natDegree_jostPoly_le_two_mul`,
  `natDegree_and_leadingCoeff_jostPoly`: Jost solutions, Green's identity, and Jost polynomial.
- `potentialToLp`, `exists_boundState_of_aeval_jostPoly_eq_zero`,
  `exists_boundState_of_not_hasNoBoundStates`: $\ell^2$ bound states from zeros inside $|z| < 1$.

## Source correspondence

Corresponds to Section 3 (Eqs. (3.1)–(3.11), lines 276–390) of
`main.tex` (`arXiv:1404.4325v1`).
-/

public section

noncomputable section

open scoped BigOperators
open Polynomial

namespace Papers.arxiv_1404_4325

/-! ### 1. Discrete Schrödinger Equation and Wronskian Constancy -/

private lemma discreteWronskian_step {v : ℕ → ℂ} {lam : ℂ} {ψ₁ ψ₂ : ℕ → ℂ} {j : ℕ}
    (h₁ : halfLineAction v ψ₁ (j + 1) = lam * ψ₁ (j + 1))
    (h₂ : halfLineAction v ψ₂ (j + 1) = lam * ψ₂ (j + 1)) :
    discreteWronskian ψ₁ ψ₂ (j + 1) = discreteWronskian ψ₁ ψ₂ j := by
  simp only [halfLineAction_apply, Nat.add_sub_cancel] at h₁ h₂
  simp only [discreteWronskian_apply]
  linear_combination ψ₂ (j + 1) * h₁ - ψ₁ (j + 1) * h₂

/-- Constancy of `discreteWronskian` along the half-line for two solutions with the same
spectral parameter. -/
theorem discreteWronskian_const_of_halfLineAction_eq {v : ℕ → ℂ} {lam : ℂ} {ψ₁ ψ₂ : ℕ → ℂ}
    (h₁ : ∀ j, 1 ≤ j → halfLineAction v ψ₁ j = lam * ψ₁ j)
    (h₂ : ∀ j, 1 ≤ j → halfLineAction v ψ₂ j = lam * ψ₂ j) (j : ℕ) :
    discreteWronskian ψ₁ ψ₂ j = discreteWronskian ψ₁ ψ₂ 0 := by
  induction j with
  | zero => rfl
  | succ k ih =>
    rw [discreteWronskian_step (h₁ (k + 1) (by omega)) (h₂ (k + 1) (by omega)), ih]

/-- General solution representation as a linear combination of two solutions with non-vanishing
Wronskian. -/
theorem eq_linear_comb_of_discreteWronskian_ne_zero {v : ℕ → ℂ} {lam : ℂ} {ψ₁ ψ₂ ψ : ℕ → ℂ}
    (h₁ : ∀ j, 1 ≤ j → halfLineAction v ψ₁ j = lam * ψ₁ j)
    (h₂ : ∀ j, 1 ≤ j → halfLineAction v ψ₂ j = lam * ψ₂ j)
    (hψ : ∀ j, 1 ≤ j → halfLineAction v ψ j = lam * ψ j)
    (hW : discreteWronskian ψ₁ ψ₂ 0 ≠ 0) (j : ℕ) :
    ψ j = (discreteWronskian ψ ψ₂ 0 / discreteWronskian ψ₁ ψ₂ 0) * ψ₁ j +
      (discreteWronskian ψ₁ ψ 0 / discreteWronskian ψ₁ ψ₂ 0) * ψ₂ j := by
  have hrel : discreteWronskian ψ ψ₂ j * ψ₁ j + discreteWronskian ψ₁ ψ j * ψ₂ j =
      ψ j * discreteWronskian ψ₁ ψ₂ j := by simp only [discreteWronskian_apply]; ring
  rw [discreteWronskian_const_of_halfLineAction_eq h₁ h₂ j,
    discreteWronskian_const_of_halfLineAction_eq hψ h₂ j,
    discreteWronskian_const_of_halfLineAction_eq h₁ hψ j] at hrel
  field_simp [hW]; linear_combination -hrel

/-! ### 2. Regular Solution and Regular Polynomials -/

/-- The regular solution satisfies the half-line discrete Schrödinger equation with spectral
parameter `dispersion z` at every site $j \ge 1$. -/
theorem halfLineAction_regularSol (v : ℕ → ℂ) (z : ℂ) {j : ℕ} (hj : 1 ≤ j) :
    halfLineAction v (regularSol v z) j = dispersion z * regularSol v z j := by
  rcases j with _ | k
  · omega
  · simp only [halfLineAction_apply, Nat.add_sub_cancel, regularSol_succ_succ, dispersion_def]
    ring

/-- Inversion symmetry $\varphi(j, z^{-1}) = \varphi(j, z)$ of `regularSol`. -/
theorem regularSol_inv (v : ℕ → ℂ) (z : ℂ) (j : ℕ) :
    regularSol v z⁻¹ j = regularSol v z j := by
  induction j using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 => simp
    | k + 2 =>
      rw [regularSol_succ_succ, regularSol_succ_succ, ih (k + 1) (by omega), ih k (by omega),
        inv_inv]; ring

/-- Polynomial evaluation identity $P_j(z) = z^{j-1}\varphi(j, z)$ for $z \ne 0$ and $j \ge 1$. -/
theorem aeval_regularPoly_eq_pow_mul_regularSol (v : ℕ → ℝ) {z : ℂ} (hz : z ≠ 0) {j : ℕ}
    (hj : 1 ≤ j) :
    Polynomial.aeval z (regularPoly v j) =
      z ^ (j - 1) * regularSol (fun k ↦ (v k : ℂ)) z j := by
  induction j using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => simp
    | 2 =>
      rw [show (2 : ℕ) = 0 + 2 from rfl, regularPoly_succ_succ, regularSol_succ_succ,
        Nat.zero_add, regularPoly_one, regularPoly_zero, regularSol_one, regularSol_zero]
      simp only [mul_one, mul_zero, sub_zero, map_add, map_mul, aeval_C, aeval_X, map_pow,
        map_one, Complex.coe_algebraMap, show (0 + 2 - 1 : ℕ) = 1 from rfl, pow_one]
      field_simp [hz]
    | k + 3 =>
      have hk1 := ih (k + 2) (by omega) (by omega)
      have hk0 := ih (k + 1) (by omega) (by omega)
      rw [show k + 3 = (k + 1) + 2 from rfl, regularPoly_succ_succ, regularSol_succ_succ,
        show (k + 1) + 1 = k + 2 from rfl]
      simp only [map_sub, map_mul, map_add, map_pow, aeval_C, aeval_X, map_one,
        Complex.coe_algebraMap]
      rw [hk1, hk0, show (k + 1) + 2 - 1 = k + 2 by omega, show k + 2 - 1 = k + 1 by omega,
        show k + 1 - 1 = k by omega]
      linear_combination
        (z ^ (k + 1) * regularSol (fun m ↦ (v m : ℂ)) z (k + 2)) * (mul_inv_cancel₀ hz).symm

private lemma quad_monic_and_natDegree (c : ℝ) :
    (C c * X + X ^ 2 + 1 : ℝ[X]).Monic ∧ (C c * X + X ^ 2 + 1 : ℝ[X]).natDegree = 2 := by
  have hlt : (C c * X + (1 : ℝ[X])).natDegree < (X ^ 2 : ℝ[X]).natDegree := by
    calc (C c * X + (1 : ℝ[X])).natDegree
        ≤ max (C c * X).natDegree (1 : ℝ[X]).natDegree := natDegree_add_le _ _
      _ ≤ max 1 0 := max_le_max (natDegree_mul_le.trans (by simp)) (by simp)
      _ < (X ^ 2 : ℝ[X]).natDegree := by simp
  rw [show C c * X + X ^ 2 + (1 : ℝ[X]) = X ^ 2 + (C c * X + 1) by ring]
  exact ⟨(monic_X_pow 2).add_of_left (degree_lt_degree hlt),
    by rw [natDegree_add_eq_left_of_natDegree_lt hlt]; simp⟩

private lemma regularPoly_monic_and_natDegree (v : ℕ → ℝ) {j : ℕ} (hj : 1 ≤ j) :
    (regularPoly v j).Monic ∧ (regularPoly v j).natDegree = 2 * (j - 1) := by
  induction j using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => simp
    | 2 =>
      rw [show (2 : ℕ) = 0 + 2 from rfl, regularPoly_succ_succ, Nat.zero_add,
        regularPoly_one, regularPoly_zero, mul_one, mul_zero, sub_zero]
      exact quad_monic_and_natDegree (v 1)
    | k + 3 =>
      obtain ⟨hm1, hd1⟩ := ih (k + 2) (by omega) (by omega)
      obtain ⟨hm0, hd0⟩ := ih (k + 1) (by omega) (by omega)
      obtain ⟨hqm, hqd⟩ := quad_monic_and_natDegree (v (k + 2))
      have hpd : ((C (v (k + 2)) * X + X ^ 2 + 1) * regularPoly v (k + 2)).natDegree =
          2 * (k + 2) := by rw [hqm.natDegree_mul hm1, hqd, hd1]; omega
      have hlt : (X ^ 2 * regularPoly v (k + 1)).natDegree <
          ((C (v (k + 2)) * X + X ^ 2 + 1) * regularPoly v (k + 2)).natDegree := by
        rw [(monic_X_pow 2).natDegree_mul hm0, hpd, natDegree_X_pow, hd0]; omega
      rw [show k + 3 = (k + 1) + 2 from rfl, regularPoly_succ_succ,
        show (k + 1) + 1 = k + 2 from rfl]
      exact ⟨(hqm.mul hm1).sub_of_left (degree_lt_degree hlt),
        by rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hpd]; omega⟩

/-- Each regular polynomial `regularPoly v j` ($j \ge 1$) is monic. -/
theorem monic_regularPoly (v : ℕ → ℝ) {j : ℕ} (hj : 1 ≤ j) : (regularPoly v j).Monic :=
  (regularPoly_monic_and_natDegree v hj).1

/-- Exact degree $\deg P_j = 2(j - 1)$ of `regularPoly v j` for $j \ge 1$. -/
theorem natDegree_regularPoly_eq (v : ℕ → ℝ) {j : ℕ} (hj : 1 ≤ j) :
    (regularPoly v j).natDegree = 2 * (j - 1) :=
  (regularPoly_monic_and_natDegree v hj).2

/-- Degree upper bound $\deg P_j \le 2(j - 1)$ of `regularPoly v j` for $j \ge 1$. -/
theorem natDegree_regularPoly_le (v : ℕ → ℝ) {j : ℕ} (hj : 1 ≤ j) :
    (regularPoly v j).natDegree ≤ 2 * (j - 1) :=
  (natDegree_regularPoly_eq v hj).le

/-- Constant term normalization $P_j(0) = 1$ of `regularPoly v j` for $j \ge 1$. -/
theorem regularPoly_eval_zero (v : ℕ → ℝ) {j : ℕ} (hj : 1 ≤ j) :
    (regularPoly v j).eval 0 = 1 := by
  induction j using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => simp
    | k + 2 => rw [regularPoly_succ_succ]; simp [ih (k + 1) (by omega) (by omega)]

/-! ### 3. Jost Solutions, Jost Polynomial, and Bound States -/

/-- For a potential compactly supported on $\{1, \dots, J\}$ and $z \ne 0$, the backward Jost
solution satisfies the half-line discrete Schrödinger equation at every site $j \ge 1$. -/
theorem halfLineAction_jostSol {v : ℕ → ℝ} {J : ℕ} (hv : HasCompactSupportAt v J) {z : ℂ}
    (hz : z ≠ 0) {j : ℕ} (hj : 1 ≤ j) :
    halfLineAction (fun k ↦ (v k : ℂ)) (jostSol (fun k ↦ (v k : ℂ)) J z) j =
      dispersion z * jostSol (fun k ↦ (v k : ℂ)) J z j := by
  rcases j with _ | k
  · omega
  · by_cases hk : k < J
    · have hstep := jostSol_step (fun m ↦ (v m : ℂ)) J z hk
      simp only [halfLineAction_apply, Nat.add_sub_cancel, dispersion_def]
      linear_combination -hstep
    · have hv0 : v (k + 1) = 0 := (hasCompactSupportAt_iff v J).mp hv (k + 1) (by omega)
      simp only [halfLineAction_apply, Nat.add_sub_cancel, hv0, Complex.ofReal_zero, zero_mul,
        zero_add, jostSol_of_ge _ _ _ (not_lt.mp hk), jostSol_of_ge _ _ _ (by omega : J ≤ k + 1),
        jostSol_of_ge _ _ _ (by omega : J ≤ k + 2), dispersion_def]
      field_simp [hz]; ring

/-- Cutoff independence of the Jost solution for $J \le J'$. -/
theorem jostSol_eq_of_le {v : ℕ → ℝ} {J J' : ℕ} (hv : HasCompactSupportAt v J) (hJJ' : J ≤ J')
    {z : ℂ} (hz : z ≠ 0) (j : ℕ) :
    jostSol (fun k ↦ (v k : ℂ)) J' z j = jostSol (fun k ↦ (v k : ℂ)) J z j := by
  generalize hd : J' - j = d
  induction d using Nat.strong_induction_on generalizing j with
  | ind d ih =>
    by_cases hj : J' ≤ j
    · rw [jostSol_of_ge _ _ _ hj, jostSol_of_ge _ _ _ (hJJ'.trans hj)]
    · have hstep' := jostSol_step (fun k ↦ (v k : ℂ)) J' z (not_le.mp hj)
      have hact := halfLineAction_jostSol hv hz (j := j + 1) (by omega)
      simp only [halfLineAction_apply, Nat.add_sub_cancel, dispersion_def] at hact
      have hstep : jostSol (fun k ↦ (v k : ℂ)) J z j =
          ((v (j + 1) : ℂ) + z + z⁻¹) * jostSol (fun k ↦ (v k : ℂ)) J z (j + 1) -
            jostSol (fun k ↦ (v k : ℂ)) J z (j + 2) := by linear_combination -hact
      rw [hstep', hstep, ih (J' - (j + 1)) (by omega) (j + 1) rfl,
        ih (J' - (j + 2)) (by omega) (j + 2) rfl]

/-- Cutoff independence of the Jost polynomial for $J \le J'$. -/
theorem jostPoly_eq_of_le {v : ℕ → ℝ} {J J' : ℕ} (hv : HasCompactSupportAt v J) (hJJ' : J ≤ J') :
    jostPoly v J' = jostPoly v J := by
  rw [jostPoly_def, jostPoly_def]; congr 1; symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hJJ') fun j hj hjnot ↦ ?_
  simp only [Finset.mem_Icc] at hj hjnot; simp [(hasCompactSupportAt_iff v J).mp hv j (by omega)]

/-- Wronskian of the outgoing and incoming Jost solutions $W[f(\cdot, z), f(\cdot, z^{-1})]_j =
z^{-1} - z$. -/
theorem discreteWronskian_jostSol_inv {v : ℕ → ℝ} {J : ℕ} (hv : HasCompactSupportAt v J) {z : ℂ}
    (hz : z ≠ 0) (j : ℕ) :
    discreteWronskian (jostSol (fun k ↦ (v k : ℂ)) J z)
      (jostSol (fun k ↦ (v k : ℂ)) J z⁻¹) j = z⁻¹ - z := by
  let vc : ℕ → ℂ := fun m ↦ (v m : ℂ)
  have h1 : ∀ k, 1 ≤ k → halfLineAction vc (jostSol vc J z) k = dispersion z * jostSol vc J z k :=
    fun k hk ↦ halfLineAction_jostSol hv hz hk
  have h2 : ∀ k, 1 ≤ k →
      halfLineAction vc (jostSol vc J z⁻¹) k = dispersion z * jostSol vc J z⁻¹ k := fun k hk ↦ by
    rw [← dispersion_inv z]; exact halfLineAction_jostSol hv (inv_ne_zero hz) hk
  rw [discreteWronskian_const_of_halfLineAction_eq h1 h2 j,
    ← discreteWronskian_const_of_halfLineAction_eq h1 h2 J, discreteWronskian_apply,
    jostSol_of_ge _ _ _ le_rfl, jostSol_of_ge _ _ _ (by omega : J ≤ J + 1),
    jostSol_of_ge _ _ _ le_rfl, jostSol_of_ge _ _ _ (by omega : J ≤ J + 1), pow_succ, pow_succ']
  linear_combination (z⁻¹ - z) * (by rw [← mul_pow, mul_inv_cancel₀ hz, one_pow] :
    z ^ J * (z⁻¹) ^ J = 1)

/-- Green's identity expressing the boundary value $f(0, z)$ of the Jost solution as the Jost
polynomial $\hat{F}(z) = 1 + \sum_{j=1}^J v_j z^j \varphi(j, z)$. -/
theorem jostSol_zero_eq_aeval_jostPoly (v : ℕ → ℝ) (J : ℕ) {z : ℂ} (hz : z ≠ 0) :
    jostSol (fun k ↦ (v k : ℂ)) J z 0 = Polynomial.aeval z (jostPoly v J) := by
  let vc : ℕ → ℂ := fun k ↦ (v k : ℂ)
  let φ : ℕ → ℂ := regularSol vc z
  let f : ℕ → ℂ := jostSol vc J z
  let u : ℕ → ℂ := fun j ↦ z ^ j
  have hWf : ∀ k ≤ J, discreteWronskian φ f k = discreteWronskian φ f 0 := by
    intro k hk; induction k with
    | zero => rfl
    | succ m ih =>
      have hfs : halfLineAction vc f (m + 1) = dispersion z * f (m + 1) := by
        have hs := jostSol_step vc J z (by omega : m < J)
        simp only [halfLineAction_apply, Nat.add_sub_cancel, dispersion_def]
        linear_combination -hs
      rw [discreteWronskian_step (halfLineAction_regularSol vc z (by omega)) hfs, ih (by omega)]
  have htele : ∀ n : ℕ, discreteWronskian φ u n - discreteWronskian φ u 0 =
      -∑ j ∈ Finset.Icc 1 n, vc j * z ^ j * φ j := by
    intro n; induction n with
    | zero => simp
    | succ m ih =>
      have hact := halfLineAction_regularSol vc z (j := m + 1) (by omega)
      simp only [halfLineAction_apply, Nat.add_sub_cancel, dispersion_def] at hact
      have hinv : z⁻¹ * z ^ (m + 1) = z ^ m := by
        rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
      have hstep : discreteWronskian φ u (m + 1) - discreteWronskian φ u m =
          -vc (m + 1) * z ^ (m + 1) * φ (m + 1) := by
        simp only [discreteWronskian_apply, u]; rw [pow_succ z (m + 1)]
        linear_combination z ^ (m + 1) * hact - φ (m + 1) * hinv
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), neg_add]; linear_combination ih + hstep
  have hWuJ : discreteWronskian φ u J = -f 0 := by
    have hEq : discreteWronskian φ u J = discreteWronskian φ f J := by
      simp only [discreteWronskian_apply, u, f, jostSol_of_ge _ _ _ le_rfl,
        jostSol_of_ge _ _ _ (by omega : J ≤ J + 1)]
    rw [hEq, hWf J le_rfl, discreteWronskian_apply]; simp [φ]
  have hf0 : f 0 = 1 + ∑ j ∈ Finset.Icc 1 J, vc j * z ^ j * φ j := by
    have ht := htele J
    rw [hWuJ, show discreteWronskian φ u 0 = -1 by simp [discreteWronskian_apply, φ, u]] at ht
    linear_combination -ht
  rw [jostPoly_def, map_add, map_one, map_sum]; change f 0 = _; rw [hf0]; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [map_mul, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap,
    aeval_regularPoly_eq_pow_mul_regularSol v hz hj1]
  have hpow : z * z ^ (j - 1) = z ^ j := by conv_rhs => rw [← Nat.sub_add_cancel hj1, pow_succ']
  linear_combination -(vc j * φ j) * hpow

/-- Momentum-variable Jost function $F(p) = \hat{F}(\mathrm{e}^{\mathrm{i}p})$. -/
def jostFun (v : ℕ → ℝ) (J : ℕ) (p : ℝ) : ℂ :=
  Polynomial.aeval (Complex.exp (Complex.I * (p : ℂ))) (jostPoly v J)

/-- Definitional formula for `jostFun`. -/
theorem jostFun_def (v : ℕ → ℝ) (J : ℕ) :
    jostFun v J =
      fun p : ℝ ↦ Polynomial.aeval (Complex.exp (Complex.I * (p : ℂ))) (jostPoly v J) := by rfl

/-- Pointwise evaluation formula for `jostFun`. -/
@[simp, grind =] theorem jostFun_apply (v : ℕ → ℝ) (J : ℕ) (p : ℝ) :
    jostFun v J p = Polynomial.aeval (Complex.exp (Complex.I * (p : ℂ))) (jostPoly v J) := by rfl

/-- Conjugation symmetry $F(-p) = \overline{F(p)}$ of the Jost function. -/
theorem jostFun_neg (v : ℕ → ℝ) (J : ℕ) (p : ℝ) :
    jostFun v J (-p) = starRingEnd ℂ (jostFun v J p) := by
  rw [jostFun_apply, jostFun_apply, ← Polynomial.aeval_conj]; congr 1
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring_nf

/-- Representation of the regular solution in terms of outgoing and incoming Jost solutions for
$z \ne 0$ and $z^2 \ne 1$. -/
theorem regularSol_eq_linear_comb_jostSol {v : ℕ → ℝ} {J : ℕ} (hv : HasCompactSupportAt v J)
    {z : ℂ} (hz : z ≠ 0) (hz2 : z ^ 2 ≠ 1) (j : ℕ) :
    regularSol (fun k ↦ (v k : ℂ)) z j =
      (z⁻¹ - z)⁻¹ * (Polynomial.aeval z (jostPoly v J) *
          jostSol (fun k ↦ (v k : ℂ)) J z⁻¹ j -
        Polynomial.aeval z⁻¹ (jostPoly v J) * jostSol (fun k ↦ (v k : ℂ)) J z j) := by
  let vc : ℕ → ℂ := fun k ↦ (v k : ℂ)
  have hWne : discreteWronskian (jostSol vc J z) (jostSol vc J z⁻¹) 0 ≠ 0 := by
    rw [discreteWronskian_jostSol_inv hv hz 0]
    intro h0
    have heq : z⁻¹ = z := sub_eq_zero.mp h0
    exact hz2 (calc z ^ 2 = z * z := sq z
      _ = z⁻¹ * z := congrArg (· * z) heq.symm
      _ = 1 := inv_mul_cancel₀ hz)
  have hlin := eq_linear_comb_of_discreteWronskian_ne_zero
    (fun k hk ↦ halfLineAction_jostSol hv hz hk)
    (fun k hk ↦ by rw [← dispersion_inv z]; exact halfLineAction_jostSol hv (inv_ne_zero hz) hk)
    (fun k hk ↦ halfLineAction_regularSol vc z hk) hWne j
  rw [discreteWronskian_jostSol_inv hv hz 0,
    show discreteWronskian (regularSol vc z) (jostSol vc J z⁻¹) 0 =
      -Polynomial.aeval z⁻¹ (jostPoly v J) by
        rw [discreteWronskian_apply, regularSol_zero, regularSol_one,
          jostSol_zero_eq_aeval_jostPoly v J (inv_ne_zero hz)]; ring,
    show discreteWronskian (jostSol vc J z) (regularSol vc z) 0 =
      Polynomial.aeval z (jostPoly v J) by
        rw [discreteWronskian_apply, regularSol_zero, regularSol_one,
          jostSol_zero_eq_aeval_jostPoly v J hz]; ring] at hlin
  rw [hlin]; ring

/-- Momentum-variable representation of the regular solution in terms of the Jost function and
Jost solutions for $\sin p \ne 0$. -/
theorem regularSol_exp_eq_jostFun {v : ℕ → ℝ} {J : ℕ} (hv : HasCompactSupportAt v J) {p : ℝ}
    (hsin : Real.sin p ≠ 0) (j : ℕ) :
    regularSol (fun k ↦ (v k : ℂ)) (Complex.exp (Complex.I * (p : ℂ))) j =
      (Complex.I / (2 * (Real.sin p : ℂ))) *
        (jostFun v J p * jostSol (fun k ↦ (v k : ℂ)) J (Complex.exp (Complex.I * (-p : ℂ))) j -
          jostFun v J (-p) *
            jostSol (fun k ↦ (v k : ℂ)) J (Complex.exp (Complex.I * (p : ℂ))) j) := by
  let z := Complex.exp (Complex.I * (p : ℂ))
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hzinv : z⁻¹ = Complex.exp (Complex.I * (-p : ℂ)) := by
    rw [← Complex.exp_neg]; congr 1; ring
  have hdiff : z⁻¹ - z = -2 * Complex.I * (Real.sin p : ℂ) := by
    dsimp only [z]
    rw [hzinv, Complex.ofReal_sin, Complex.sin,
      show Complex.I * (-p : ℂ) = -(p : ℂ) * Complex.I by ring,
      show Complex.I * (p : ℂ) = (p : ℂ) * Complex.I by ring]
    linear_combination (Complex.exp (-(p : ℂ) * Complex.I) -
      Complex.exp ((p : ℂ) * Complex.I)) * Complex.I_sq
  have hsC : (Real.sin p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hz2 : z ^ 2 ≠ 1 := fun hsq ↦ by
    have h0 : z⁻¹ - z = 0 := sub_eq_zero.mpr (by rw [← mul_one z⁻¹, ← hsq]; field_simp [hz])
    rw [hdiff] at h0
    have h0' : ((-2 * Complex.I) * (Real.sin p : ℂ)) = 0 := by linear_combination h0
    exact hsC ((mul_eq_zero.mp h0').resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero))
  have hinv_eq : (z⁻¹ - z)⁻¹ = Complex.I / (2 * (Real.sin p : ℂ)) := by
    rw [hdiff]; field_simp [hsC, Complex.I_ne_zero]; simp [Complex.I_sq]
  rw [regularSol_eq_linear_comb_jostSol hv hz hz2 j, hinv_eq, hzinv]
  simp only [jostFun_apply, Complex.ofReal_neg, z]

/-- Constant term normalization $\hat{F}(0) = 1$ of `jostPoly`. -/
@[simp] theorem jostPoly_eval_zero (v : ℕ → ℝ) (J : ℕ) : (jostPoly v J).eval 0 = 1 := by
  rw [jostPoly_def, eval_add, eval_one, ← Polynomial.coe_evalRingHom, map_sum]; simp

/-- The Jost polynomial `jostPoly v J` is always non-zero. -/
theorem jostPoly_ne_zero (v : ℕ → ℝ) (J : ℕ) : jostPoly v J ≠ 0 := fun h ↦ by
  have := jostPoly_eval_zero v J; rw [h, eval_zero] at this; norm_num at this

private lemma natDegree_sum_jostTerms_le (v : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.Icc 1 n, C (v j) * X * regularPoly v j).natDegree ≤ 2 * n - 1 := by
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨by omega, fun j hj ↦ ?_⟩
  obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hj
  have h1 : (C (v j) * X * regularPoly v j).natDegree ≤
      ((C (v j)).natDegree + X.natDegree) + 2 * (j - 1) :=
    natDegree_mul_le.trans (add_le_add natDegree_mul_le (natDegree_regularPoly_le v hj1))
  simp only [natDegree_C, natDegree_X, zero_add] at h1
  dsimp only [Function.comp_def]; omega

/-- Degree bound $\deg \hat{F} \le 2J - 1$ for all $J \in \mathbb{N}$ (when $J = 0$, $2J - 1 = 0$
in $\mathbb{N}$). -/
theorem natDegree_jostPoly_le (v : ℕ → ℝ) (J : ℕ) :
    (jostPoly v J).natDegree ≤ 2 * J - 1 := by
  rw [jostPoly_def]
  exact (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_sum_jostTerms_le v J))

/-- Degree bound $\deg \hat{F} \le 2J$ valid for all $J \in \mathbb{N}$ including $J = 0$. -/
theorem natDegree_jostPoly_le_two_mul (v : ℕ → ℝ) (J : ℕ) :
    (jostPoly v J).natDegree ≤ 2 * J :=
  (natDegree_jostPoly_le v J).trans (by omega)

/-- Exact degree $\deg \hat{F} = 2J - 1$ and leading coefficient $v_J$ when $J \ge 1$ and
$v_J \ne 0$. -/
theorem natDegree_and_leadingCoeff_jostPoly (v : ℕ → ℝ) {J : ℕ} (hJ : 1 ≤ J) (hvJ : v J ≠ 0) :
    (jostPoly v J).natDegree = 2 * J - 1 ∧ (jostPoly v J).leadingCoeff = v J := by
  have hsplit : jostPoly v J =
      (1 + ∑ j ∈ Finset.Icc 1 (J - 1), C (v j) * X * regularPoly v j) +
        C (v J) * X * regularPoly v J := by
    rw [jostPoly_def]
    have hIcc : Finset.Icc 1 J = insert J (Finset.Icc 1 (J - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp; omega)]; ring
  have htop_deg : (C (v J) * X * regularPoly v J).natDegree = 2 * J - 1 := by
    rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr hvJ) X_ne_zero)
      (monic_regularPoly v hJ).ne_zero, natDegree_C_mul_X _ hvJ,
      natDegree_regularPoly_eq v hJ]; omega
  have htop_lc : (C (v J) * X * regularPoly v J).leadingCoeff = v J := by
    rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X,
      (monic_regularPoly v hJ).leadingCoeff]; ring
  have hrem_lt : (1 + ∑ j ∈ Finset.Icc 1 (J - 1), C (v j) * X * regularPoly v j).natDegree <
      (C (v J) * X * regularPoly v J).natDegree := by
    rw [htop_deg]
    exact (natDegree_add_le _ _).trans_lt (max_lt (by simp; omega)
      ((natDegree_sum_jostTerms_le v (J - 1)).trans_lt (by omega)))
  rw [hsplit]
  exact ⟨by rw [natDegree_add_eq_right_of_natDegree_lt hrem_lt, htop_deg],
    by rw [leadingCoeff_add_of_degree_lt (degree_lt_degree hrem_lt), htop_lc]⟩

private lemma memℓp_infty_potentialToLp {v : ℕ → ℝ} {J : ℕ} (hv : HasCompactSupportAt v J) :
    Memℓp (fun n : ℤ ↦ if 0 < n then v n.natAbs else 0) ⊤ := by
  refine memℓp_infty ⟨∑ j ∈ Finset.Icc 1 J, |v j|, ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : 0 < n
  · simp only [hn, ↓reduceIte, Real.norm_eq_abs]
    by_cases hle : n.natAbs ≤ J
    · exact Finset.single_le_sum (f := fun j ↦ |v j|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_Icc.mpr ⟨by omega, hle⟩)
    · rw [(hasCompactSupportAt_iff v J).mp hv n.natAbs (by omega), abs_zero]
      exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  · simp only [hn, ↓reduceIte, norm_zero]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Embedding of a compactly supported half-line potential $v : \mathbb{N} \to \mathbb{R}$ into
$\ell^\infty(\mathbb{Z}; \mathbb{R})$ supported on positive integers. -/
def potentialToLp (v : ℕ → ℝ) (J : ℕ) (hv : HasCompactSupportAt v J) : lp (fun _ : ℤ ↦ ℝ) ⊤ :=
  ⟨fun n ↦ if 0 < n then v n.natAbs else 0, memℓp_infty_potentialToLp hv⟩

/-- Pointwise evaluation of `potentialToLp`. -/
@[simp, grind =] theorem potentialToLp_apply (v : ℕ → ℝ) (J : ℕ) (hv : HasCompactSupportAt v J)
    (n : ℤ) : potentialToLp v J hv n = if 0 < n then v n.natAbs else 0 := by rfl

/-- Any zero $a$ of $\hat{F}(z)$ with $0 < \|a\| < 1$ produces a non-zero $\ell^2(\mathbb{N};
\mathbb{C})$ bound state of `halfLineSchrodingerOp` with real eigenvalue
$\lambda = 2 - a - a^{-1} \notin [0, 4]$ (and real $a$). -/
theorem exists_boundState_of_aeval_jostPoly_eq_zero {v : ℕ → ℝ} {J : ℕ}
    (hv : HasCompactSupportAt v J) {a : ℂ} (ha0 : 0 < ‖a‖) (ha1 : ‖a‖ < 1)
    (hroot : Polynomial.aeval a (jostPoly v J) = 0) :
    ∃ ψ : lp (fun _ : ℕ ↦ ℂ) 2, ψ ≠ 0 ∧
      halfLineSchrodingerOp (potentialToLp v J hv) ψ = dispersion a • ψ ∧
      a.im = 0 ∧ (dispersion a).im = 0 ∧
      ((dispersion a).re < 0 ∨ 4 < (dispersion a).re) := by
  let f : ℕ → ℂ := jostSol (fun m ↦ (v m : ℂ)) J a
  let u : lp (fun _ : ℤ ↦ ℝ) ⊤ := potentialToLp v J hv
  have hane : a ≠ 0 := norm_pos_iff.mp ha0
  have hf0 : f 0 = 0 := by rw [show f 0 = _ from jostSol_zero_eq_aeval_jostPoly v J hane, hroot]
  have hmem : Memℓp (fun k : ℕ ↦ f (k + 1)) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    simp only [ENNReal.toReal_ofNat]; rw [← summable_nat_add_iff J]
    refine ((summable_geometric_of_lt_one (sq_nonneg _)
      (by nlinarith [norm_nonneg a])).mul_left ((‖a‖ ^ 2) ^ (J + 1))).congr fun k ↦ ?_
    rw [show f (k + J + 1) = a ^ (k + J + 1) from jostSol_of_ge _ _ _ (by omega), norm_pow,
      Real.rpow_ofNat, ← pow_add, ← pow_mul, ← pow_mul]; congr 1; ring
  let ψ : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun k ↦ f (k + 1), hmem⟩
  have hψne : ψ ≠ 0 := fun h0 ↦ by
    have hJ : f (J + 1) = 0 := congrFun (congrArg Subtype.val h0) J
    rw [show f (J + 1) = a ^ (J + 1) from jostSol_of_ge _ _ _ (by omega)] at hJ
    exact pow_ne_zero _ hane hJ
  have heig : halfLineSchrodingerOp u ψ = dispersion a • ψ := by
    ext k; rw [halfLineSchrodingerOp_def, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    have hneg1 : ∀ n : ℤ, ((-1 : lp (fun _ : ℤ ↦ ℝ) ⊤) n : ℝ) = -1 := fun _ ↦ rfl
    match k with
    | 0 =>
      rw [JacobiOperator.halfLineJacobi_apply_zero]
      have hact := halfLineAction_jostSol hv hane (j := 1) (by omega)
      simp only [halfLineAction_apply, Nat.sub_self] at hact
      have hdiag : (shiftedDiagLp u 0 : ℝ) = 2 + v 1 := by simp [u]
      change ((-1 : lp (fun _ : ℤ ↦ ℝ) ⊤) 0 : ℂ) * f 2 + (shiftedDiagLp u 0 : ℂ) * f 1 =
        dispersion a * f 1
      rw [hneg1, hdiag]; push_cast
      have hact' : (v 1 : ℂ) * f 1 + (2 * f 1 - f 0 - f 2) = dispersion a * f 1 := hact
      rw [hf0, sub_zero] at hact'
      linear_combination hact'
    | m + 1 =>
      rw [JacobiOperator.halfLineJacobi_apply_succ]
      have hact := halfLineAction_jostSol hv hane (j := m + 2) (by omega)
      simp only [halfLineAction_apply, show m + 2 - 1 = m + 1 by omega] at hact
      have hdiag : (shiftedDiagLp u ((m + 1 : ℕ) : ℤ) : ℝ) = 2 + v (m + 2) := by
        rw [shiftedDiagLp_apply, potentialToLp_apply]
        simp only [(by omega : (0 : ℤ) < ((m + 1 : ℕ) : ℤ) + 1), ↓reduceIte,
          (by omega : (((m + 1 : ℕ) : ℤ) + 1).natAbs = m + 2)]
      change ((-1 : lp (fun _ : ℤ ↦ ℝ) ⊤) ((m + 1 : ℕ) : ℤ) : ℂ) * f (m + 3) +
          (shiftedDiagLp u ((m + 1 : ℕ) : ℤ) : ℂ) * f (m + 2) +
          ((-1 : lp (fun _ : ℤ ↦ ℝ) ⊤) (m : ℤ) : ℂ) * f (m + 1) = dispersion a * f (m + 2)
      rw [hneg1, hneg1, hdiag]; push_cast; linear_combination hact
  have hlam_im : (dispersion a).im = 0 := by
    have h1 : inner ℂ (halfLineSchrodingerOp u ψ) ψ = inner ℂ ψ (halfLineSchrodingerOp u ψ) := by
      conv_lhs => rw [← (isSelfAdjoint_halfLineSchrodingerOp u).adjoint_eq]
      exact ContinuousLinearMap.adjoint_inner_left _ ψ ψ
    rw [heig, inner_smul_left, inner_smul_right] at h1
    have him := congrArg Complex.im (mul_right_cancel₀ (inner_self_ne_zero.mpr hψne) h1)
    simp only [Complex.conj_im] at him; linarith
  have ha_im : a.im = 0 := by
    have hdisp_im : (dispersion a).im = -a.im - (-a.im / Complex.normSq a) := by
      rw [dispersion_def]; simp [Complex.inv_im, neg_div]
    rw [hlam_im] at hdisp_im
    have hnsq_pos : 0 < Complex.normSq a := Complex.normSq_pos.mpr hane
    have hnsq_lt : Complex.normSq a < 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg a]
    have hfac : a.im * (1 - Complex.normSq a) = 0 := by
      have hne := hnsq_pos.ne'
      have h2 := congrArg (· * Complex.normSq a) hdisp_im
      field_simp [hne] at h2; linarith
    exact (mul_eq_zero.mp hfac).resolve_right (by linarith)
  have hout : (dispersion a).re < 0 ∨ 4 < (dispersion a).re := by
    have ha_eq : a = (a.re : ℂ) := Complex.ext rfl (by simpa using ha_im)
    have hre_ne : a.re ≠ 0 := fun h0 ↦ hane (by rw [ha_eq, h0]; simp)
    have hre_abs : |a.re| < 1 := by
      have ha1' : ‖(a.re : ℂ)‖ < 1 := ha_eq ▸ ha1
      simpa [Complex.norm_real, Real.norm_eq_abs] using ha1'
    rw [show (dispersion a).re = 2 - a.re - (a.re)⁻¹ by rw [ha_eq, dispersion_def]; norm_cast]
    rcases lt_or_gt_of_ne hre_ne with hneg | hpos
    · right
      have hgt : -1 < a.re := (abs_lt.mp hre_abs).1
      have h2 : 2 - a.re - (a.re)⁻¹ - 4 = (1 + a.re) ^ 2 / (-a.re) := by field_simp [hre_ne]; ring
      have hpos' : 0 < (1 + a.re) ^ 2 / (-a.re) :=
        div_pos (sq_pos_of_ne_zero (by linarith)) (by linarith)
      linarith
    · left
      have hlt : a.re < 1 := (abs_lt.mp hre_abs).2
      have h2 : 2 - a.re - (a.re)⁻¹ = -((1 - a.re) ^ 2 / a.re) := by field_simp [hre_ne]; ring
      have hpos' : 0 < (1 - a.re) ^ 2 / a.re := div_pos (sq_pos_of_ne_zero (by linarith)) hpos
      linarith
  exact ⟨ψ, hψne, heig, ha_im, hlam_im, hout⟩

/-- Absence of bound states (`HasNoBoundStates`) is genuinely witnessed by $\ell^2$ eigenstates:
whenever `¬ HasNoBoundStates v J`, `halfLineSchrodingerOp` possesses a non-zero $\ell^2(\mathbb{N})$
eigenstate with real eigenvalue outside $[0, 4]$. -/
theorem exists_boundState_of_not_hasNoBoundStates {v : ℕ → ℝ} {J : ℕ}
    (hv : HasCompactSupportAt v J) (hfail : ¬ HasNoBoundStates v J) :
    ∃ (a : ℂ) (ψ : lp (fun _ : ℕ ↦ ℂ) 2),
      0 < ‖a‖ ∧ ‖a‖ < 1 ∧ ψ ≠ 0 ∧
      halfLineSchrodingerOp (potentialToLp v J hv) ψ = dispersion a • ψ ∧
      ((dispersion a).re < 0 ∨ 4 < (dispersion a).re) := by
  rw [hasNoBoundStates_iff] at hfail
  push Not at hfail
  rcases hfail with ⟨a, ha1, hroot⟩
  have hane : a ≠ 0 := fun ha0 ↦ by
    subst ha0
    rw [show (0 : ℂ) = algebraMap ℝ ℂ 0 by simp,
      Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, jostPoly_eval_zero, map_one] at hroot
    exact one_ne_zero hroot
  have ha0 : 0 < ‖a‖ := norm_pos_iff.mpr hane
  obtain ⟨ψ, hψne, heig, _, _, hout⟩ := exists_boundState_of_aeval_jostPoly_eq_zero hv ha0 ha1 hroot
  exact ⟨a, ψ, ha0, ha1, hψne, heig, hout⟩

end Papers.arxiv_1404_4325
