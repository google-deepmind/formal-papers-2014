module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Llibre, R. Ramírez, N. Sadovskaia, "A
   new approach to the vakonomic mechanics", arXiv:1402.5827 (v1),
   https://arxiv.org/abs/1402.5827. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1402_5827.Defs
public import Papers.arxiv_1402_5827.VariationalPrinciples

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Main Theorems of Modified Vakonomic Mechanics

Theorems 1, 2, and 3, the shift invariance corollary (Corollary 18), the gauge-equivalence remark
(Remark 17), Remark 19 on multiplier transformations and equivalences Eqs. (42)--(43), the
Section 6 classical vakonomic specialization (Eq. (3)), and the Section 7.1 unconstrained
Lagrangian specialization. All results are proved under standard Lean axioms.

## Source correspondence

- `main.tex` (`arXiv:1402.5827v1`):
  - Sections 2 & 5: Theorem 1 (Eqs. (8), (9), (39)), Theorem 2 (Eqs. (10)--(13)), Theorem 3
    (Eqs. (14)--(17)), Corollary 18 (Shift Invariance), and Remark 19(1)--(3) (Eqs. (42)--(43)).
  - Section 4 (Remark 17, lines 1552--1570): gauge-equivalence remark `L ≃ Lhat`.
  - Section 6 (lines 2081--2100): classical vakonomic specialization (`A = 0`, `lam0 = 0`).
  - Section 7.1 (lines 2388--2418): unconstrained Lagrangian specialization
    (`M = 0`, `L_j = v_j`).

## Formalization notes

- In `main.tex` (`arXiv:1402.5827v1`), Eqs. (8), (40), and (41) print transposed entries
  `A_{ν j}` / `A_{k j}` / `A_{ν k}` in place of `A_{j ν}` / `A_{j k}` / `A_{k ν}` (`Aᵀ *ᵥ ∂L/∂v`)
  required by integration by parts with Eq. (7) and matching Eqs. (11) and (12). In addition,
  the second display of Eq. (9) and Eq. (39) print a dangling free index `j` in `A_{j k}` instead
  of `A_{k ν}`.
- In Remark 19(2) (`main.tex`, lines 1792--1794), the displayed multiplier relation contains a
  spurious factor `W₂⁻¹` inside the parentheses before `Ω₁ᵀ W₁⁻ᵀ ∂_v L₀`; the true relation is
  `pad dlam̃ = (W₂⁻¹)ᵀ (W₁ᵀ (pad dlam) + (W₁⁻¹ Ω₁)ᵀ ∂_v L₀)`, and
  `remark_R1_printed_formula_counterexample` exhibits a genuine `N = 2, M = 1` counterexample.
- In Remark 19(3) (`main.tex`, lines 1808--1817), the equivalence Eq. (42) between Eqs. (12) and
  (16) requires `(W₁⁻¹ Ω₁)ᵀ ∂_v L₀ ∈ span{∂_v L_α : α < M}` (equivalently, the last `N - M`
  entries of `(W₂⁻¹)ᵀ (W₁⁻¹ Ω₁)ᵀ ∂_v L₀` vanish); `remark_R1_HH_counterexample` gives a genuine
  `N = 2, M = 1` counterexample with a linear-in-velocity constraint and `|W₁| = |W₂| = 1`.
-/

public section

open Filter Function Matrix MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_1402_5827

variable {N M : ℕ}
  {A : ℝ → Matrix (Fin N) (Fin N) ℝ}
  {L L₀ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
  {Lfam : Fin N → ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
  {lam : Fin M → ℝ → ℝ} {lam0 : Fin N → ℝ}
  {γ δx δv : ℝ → EuclideanSpace ℝ (Fin N)}
  {t t₀ t₁ : ℝ}

private lemma fderiv_coord_proj (k : Fin N) (v : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (fun u : EuclideanSpace ℝ (Fin N) ↦ u k) v = EuclideanSpace.proj k :=
  (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).hasFDerivAt.fderiv

private lemma fderiv_coord_proj_add_const (k : Fin N) (c : ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (fun u : EuclideanSpace ℝ (Fin N) ↦ u k + c) v = EuclideanSpace.proj k := by
  have h : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin N) ↦ u k + c)
      ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) + 0) v :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).hasFDerivAt.add
      (hasFDerivAt_const c v)
  simpa using h.fderiv

private lemma fderiv_const_add_coord_proj (k : Fin N) (c : ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (fun u : EuclideanSpace ℝ (Fin N) ↦ c + u k) v = EuclideanSpace.proj k := by
  have h : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin N) ↦ c + u k)
      (0 + (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)) v :=
    (hasFDerivAt_const c v).add
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).hasFDerivAt
  simpa using h.fderiv

/-! ### 1. Theorem `A`: Generalized Constrained Hamilton's Principle -/

/-- The modified Euler--Lagrange derivative of any constant Lagrangian vanishes (`D_ν a = 0`). -/
@[simp]
theorem modifiedEulerLagrange_const (A : ℝ → Matrix (Fin N) (Fin N) ℝ) (a : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ) (ν : Fin N) :
    modifiedEulerLagrange A (fun _ _ ↦ a) γ t ν = 0 := by
  simp [modifiedEulerLagrange_def, eulerLagrange_def]

/-- `C²` regularity of `extendedLagrangian` along `(t, γ t, deriv γ t)`. -/
theorem contDiffAt_extendedLagrangian (hMN : M ≤ N) (lam0 : Fin N → ℝ)
    (hL₀ : ContDiffAt ℝ 2 (uncurry L₀) (t, (γ t, deriv γ t)))
    (hLfam : ∀ j : Fin N, ContDiffAt ℝ 2 (uncurry (Lfam j)) (t, (γ t, deriv γ t)))
    (hlam : ∀ α : Fin M, ContDiffAt ℝ 2 (lam α) t) :
    ContDiffAt ℝ 2 (uncurry (extendedLagrangian hMN L₀ Lfam lam lam0))
      (t, (γ t, deriv γ t)) := by
  have h1 : ContDiffAt ℝ 2
      (fun p : ℝ × (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) ↦
        ∑ α : Fin M, lam α p.1 * Lfam (Fin.castLE hMN α) p.1 p.2)
      (t, (γ t, deriv γ t)) :=
    ContDiffAt.sum fun α _ ↦
      ((hlam α).comp (t, (γ t, deriv γ t)) contDiffAt_fst).mul (hLfam (Fin.castLE hMN α))
  have h2 : ContDiffAt ℝ 2
      (fun p : ℝ × (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) ↦
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ M ≤ j.1), lam0 j * Lfam j p.1 p.2)
      (t, (γ t, deriv γ t)) :=
    ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul (hLfam j)
  exact (hL₀.sub h1).sub h2

/-- Under the transpositional relation `δv - d(δx)/dt = A δx` and vanishing endpoints, the action
first variation equals `- ∫_{t₀}^{t₁} ∑_ν (D_ν L) δx_ν dt`. -/
theorem actionVariation_eq_neg_integral_modifiedEulerLagrange
    (hγ : ∀ t ∈ uIcc t₀ t₁, ContDiffAt ℝ 2 γ t)
    (hL : ∀ t ∈ uIcc t₀ t₁, ContDiffAt ℝ 2 (uncurry L) (t, (γ t, deriv γ t)))
    (hδx : ∀ t ∈ uIcc t₀ t₁, ContDiffAt ℝ 1 δx t)
    (hδv : ContinuousOn δv (uIcc t₀ t₁)) (h0 : δx t₀ = 0) (h1 : δx t₁ = 0)
    (hrel : ∀ t ∈ uIcc t₀ t₁, SatisfiesTranspositionalRel A δx δv t) :
    actionVariation L γ δx δv t₀ t₁ =
      - ∫ t in t₀..t₁, ∑ ν : Fin N, modifiedEulerLagrange A L γ t ν * δx t ν := by
  rw [actionVariation_eq_neg_integral_with_defect hγ hL hδx hδv h0 h1]
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have hswap : ∑ k : Fin N, velPartial L t (γ t) (deriv γ t) k * transpositionalDefect δx δv t k =
      ∑ ν : Fin N, (∑ k : Fin N, A t k ν * velPartial L t (γ t) (deriv γ t) k) * δx t ν := by
    calc ∑ k : Fin N, velPartial L t (γ t) (deriv γ t) k * transpositionalDefect δx δv t k
        = ∑ k : Fin N, ∑ ν : Fin N,
            velPartial L t (γ t) (deriv γ t) k * (A t k ν * δx t ν) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [hrel t ht k, Matrix.mulVec, dotProduct, Finset.mul_sum]
      _ = ∑ ν : Fin N, ∑ k : Fin N,
            velPartial L t (γ t) (deriv γ t) k * (A t k ν * δx t ν) := Finset.sum_comm
      _ = ∑ ν : Fin N,
            (∑ k : Fin N, A t k ν * velPartial L t (γ t) (deriv γ t) k) * δx t ν :=
          Finset.sum_congr rfl fun ν _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [Finset.sum_sub_distrib, hswap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [modifiedEulerLagrange_def]; dsimp only; ring

private theorem continuousOn_modifiedEulerLagrange {s : Set ℝ}
    (hA : ∀ i j : Fin N, ContinuousOn (fun t ↦ A t i j) s)
    (hγ : ∀ t ∈ s, ContDiffAt ℝ 2 γ t)
    (hL : ∀ t ∈ s, ContDiffAt ℝ 2 (uncurry L) (t, (γ t, deriv γ t))) (ν : Fin N) :
    ContinuousOn (fun t ↦ modifiedEulerLagrange A L γ t ν) s := fun t ht ↦ by
  simp only [modifiedEulerLagrange_def]
  exact (continuousAt_eulerLagrange (hγ t ht) (hL t ht) ν).continuousWithinAt.sub <|
    tendsto_finsetSum Finset.univ fun j _ ↦
      (hA j ν t ht).mul
        (contDiffAt_velPartial (hγ t ht) (hL t ht) j).continuousAt.continuousWithinAt

/-- General variational equivalence under `δv - d(δx)/dt = A δx`: vanishing of `actionVariation`
for all `C²` zero-endpoint variations satisfying `\eqref{23}` holds iff `D_ν L = 0` on
`[t₀, t₁]`. -/
theorem actionVariation_transpositional_eq_zero_iff_modifiedEulerLagrange (ht : t₀ < t₁)
    (hA : ∀ i j : Fin N, ContinuousOn (fun t ↦ A t i j) (Icc t₀ t₁))
    (hγ : ∀ t ∈ Icc t₀ t₁, ContDiffAt ℝ 2 γ t)
    (hL : ∀ t ∈ Icc t₀ t₁, ContDiffAt ℝ 2 (uncurry L) (t, (γ t, deriv γ t))) :
    (∀ δx δv : ℝ → EuclideanSpace ℝ (Fin N),
      ContDiff ℝ 2 δx → ContinuousOn δv (Icc t₀ t₁) → δx t₀ = 0 → δx t₁ = 0 →
      (∀ t ∈ Icc t₀ t₁, SatisfiesTranspositionalRel A δx δv t) →
      actionVariation L γ δx δv t₀ t₁ = 0) ↔
      ∀ t ∈ Icc t₀ t₁, ∀ ν : Fin N, modifiedEulerLagrange A L γ t ν = 0 := by
  have hu : uIcc t₀ t₁ = Icc t₀ t₁ := uIcc_of_le ht.le
  refine ⟨fun hstat ↦ lagrange_lemma_vec_contDiff ht
    (fun ν ↦ continuousOn_modifiedEulerLagrange hA hγ hL ν) fun δx hδx h0 h1 ↦ ?_,
    fun hD δx δv hδx hδv h0 h1 hrel ↦ ?_⟩
  · let δv : ℝ → EuclideanSpace ℝ (Fin N) :=
      fun t ↦ deriv δx t + WithLp.toLp 2 (A t *ᵥ (δx t).ofLp)
    have hδv : ContinuousOn δv (Icc t₀ t₁) :=
      (hδx.continuous_deriv one_le_two).continuousOn.add <|
        (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℝ)).comp_continuousOn <|
          continuousOn_pi.mpr fun i t htI ↦ tendsto_finsetSum Finset.univ fun j _ ↦
            (hA i j t htI).mul
              (((EuclideanSpace.proj j).continuous.comp
                hδx.continuous).continuousAt.continuousWithinAt)
    have hrel : ∀ t ∈ Icc t₀ t₁, SatisfiesTranspositionalRel A δx δv t := fun t _ j ↦ by
      simp [δv, transpositionalDefect_apply]
    have hvar := hstat δx δv hδx hδv h0 h1 hrel
    rw [actionVariation_eq_neg_integral_modifiedEulerLagrange (by rwa [hu]) (by rwa [hu])
      (fun _ _ ↦ (hδx.of_le one_le_two).contDiffAt) (by rwa [hu]) h0 h1 (by rwa [hu]),
      neg_eq_zero] at hvar
    exact hvar
  · rw [actionVariation_eq_neg_integral_modifiedEulerLagrange (by rwa [hu]) (by rwa [hu])
      (fun _ _ ↦ (hδx.of_le one_le_two).contDiffAt) (by rwa [hu]) h0 h1 (by rwa [hu]),
      intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t htI ↦
        Finset.sum_eq_zero fun ν _ ↦ by rw [hD t (hu ▸ htI) ν, zero_mul],
      intervalIntegral.integral_zero, neg_zero]

/-- Expansion of `D_ν L` for `L = extendedLagrangian hMN L₀ Lfam lam lam0`. -/
theorem modifiedEulerLagrange_extendedLagrangian (hMN : M ≤ N)
    (A : ℝ → Matrix (Fin N) (Fin N) ℝ) (lam0 : Fin N → ℝ)
    (hγ : ContDiffAt ℝ 2 γ t)
    (hL₀ : ContDiffAt ℝ 2 (uncurry L₀) (t, (γ t, deriv γ t)))
    (hLfam : ∀ j : Fin N, ContDiffAt ℝ 2 (uncurry (Lfam j)) (t, (γ t, deriv γ t)))
    (hlam : ∀ α : Fin M, ContDiffAt ℝ 2 (lam α) t) (ν : Fin N) :
    modifiedEulerLagrange A (extendedLagrangian hMN L₀ Lfam lam lam0) γ t ν =
      modifiedEulerLagrange A L₀ γ t ν -
        (∑ α : Fin M,
          (lam α t * modifiedEulerLagrange A (Lfam (Fin.castLE hMN α)) γ t ν +
            deriv (lam α) t * velPartial (Lfam (Fin.castLE hMN α)) t (γ t) (deriv γ t) ν)) -
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ M ≤ j.1),
          lam0 j * modifiedEulerLagrange A (Lfam j) γ t ν := by
  have h1' : ∀ α : Fin M, ContDiffAt ℝ 2
      (uncurry fun s xv ↦ lam α s * Lfam (Fin.castLE hMN α) s xv) (t, (γ t, deriv γ t)) :=
    fun α ↦ ((hlam α).comp (t, (γ t, deriv γ t)) contDiffAt_fst).mul (hLfam (Fin.castLE hMN α))
  have h2' : ∀ j : Fin N, ContDiffAt ℝ 2
      (uncurry fun s xv ↦ lam0 j * Lfam j s xv) (t, (γ t, deriv γ t)) :=
    fun j ↦ contDiffAt_const.mul (hLfam j)
  have h1 : ContDiffAt ℝ 2
      (uncurry fun s xv ↦ ∑ α : Fin M, lam α s * Lfam (Fin.castLE hMN α) s xv)
      (t, (γ t, deriv γ t)) := ContDiffAt.sum fun α _ ↦ h1' α
  have h2 : ContDiffAt ℝ 2
      (uncurry fun s xv ↦
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ M ≤ j.1), lam0 j * Lfam j s xv)
      (t, (γ t, deriv γ t)) := ContDiffAt.sum fun j _ ↦ h2' j
  have hsub : ContDiffAt ℝ 2
      (uncurry fun s xv ↦ L₀ s xv - ∑ α : Fin M, lam α s * Lfam (Fin.castLE hMN α) s xv)
      (t, (γ t, deriv γ t)) := hL₀.sub h1
  have heq : extendedLagrangian hMN L₀ Lfam lam lam0 = fun s xv ↦
      (L₀ s xv - ∑ α : Fin M, lam α s * Lfam (Fin.castLE hMN α) s xv) -
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ M ≤ j.1), lam0 j * Lfam j s xv := rfl
  rw [heq, modifiedEulerLagrange_sub A hγ hsub h2 ν, modifiedEulerLagrange_sub A hγ hL₀ h1 ν,
    modifiedEulerLagrange_sum A Finset.univ hγ (fun α _ ↦ h1' α) ν,
    modifiedEulerLagrange_sum A (Finset.univ.filter (fun j : Fin N ↦ M ≤ j.1)) hγ
      (fun j _ ↦ h2' j) ν]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun α _ ↦
      modifiedEulerLagrange_mul_timeFn A ((hlam α).differentiableAt two_ne_zero) hγ
        (hLfam (Fin.castLE hMN α)) ν
  · exact Finset.sum_congr rfl fun j _ ↦ modifiedEulerLagrange_const_mul A (lam0 j) hγ (hLfam j) ν

/-- Equivalence between `D_ν L = 0` (`\eqref{24}`) and the first display of `\eqref{D24}`. -/
theorem modifiedEulerLagrange_extendedLagrangian_eq_zero_iff (hMN : M ≤ N)
    (A : ℝ → Matrix (Fin N) (Fin N) ℝ) (lam0 : Fin N → ℝ)
    (hγ : ContDiffAt ℝ 2 γ t)
    (hL₀ : ContDiffAt ℝ 2 (uncurry L₀) (t, (γ t, deriv γ t)))
    (hLfam : ∀ j : Fin N, ContDiffAt ℝ 2 (uncurry (Lfam j)) (t, (γ t, deriv γ t)))
    (hlam : ∀ α : Fin M, ContDiffAt ℝ 2 (lam α) t) (ν : Fin N) :
    modifiedEulerLagrange A (extendedLagrangian hMN L₀ Lfam lam lam0) γ t ν = 0 ↔
      modifiedEulerLagrange A L₀ γ t ν =
        (∑ α : Fin M,
          (lam α t * modifiedEulerLagrange A (Lfam (Fin.castLE hMN α)) γ t ν +
            deriv (lam α) t * velPartial (Lfam (Fin.castLE hMN α)) t (γ t) (deriv γ t) ν)) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ M ≤ j.1),
          lam0 j * modifiedEulerLagrange A (Lfam j) γ t ν := by
  rw [modifiedEulerLagrange_extendedLagrangian hMN A lam0 hγ hL₀ hLfam hlam ν]
  constructor <;> intro h <;> linarith

/-- Equivalence between `D_ν L = 0` (`\eqref{24}`) and the Euler--Lagrange form `\eqref{25}`
(second display of `\eqref{D24}`, with corrected transpose entry `A t k ν`). -/
theorem modifiedEulerLagrange_extendedLagrangian_eq_zero_iff_eulerLagrange (hMN : M ≤ N)
    (A : ℝ → Matrix (Fin N) (Fin N) ℝ) (lam0 : Fin N → ℝ)
    (hγ : ContDiffAt ℝ 2 γ t)
    (hL₀ : ContDiffAt ℝ 2 (uncurry L₀) (t, (γ t, deriv γ t)))
    (hLfam : ∀ j : Fin N, ContDiffAt ℝ 2 (uncurry (Lfam j)) (t, (γ t, deriv γ t)))
    (hlam : ∀ α : Fin M, ContDiffAt ℝ 2 (lam α) t) (ν : Fin N) :
    modifiedEulerLagrange A (extendedLagrangian hMN L₀ Lfam lam lam0) γ t ν = 0 ↔
      eulerLagrange L₀ γ t ν =
        (∑ k : Fin N, A t k ν * velPartial L₀ t (γ t) (deriv γ t) k) +
        (∑ α : Fin M,
          (lam α t * modifiedEulerLagrange A (Lfam (Fin.castLE hMN α)) γ t ν +
            deriv (lam α) t * velPartial (Lfam (Fin.castLE hMN α)) t (γ t) (deriv γ t) ν)) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ M ≤ j.1),
          lam0 j * modifiedEulerLagrange A (Lfam j) γ t ν := by
  rw [modifiedEulerLagrange_extendedLagrangian_eq_zero_iff hMN A lam0 hγ hL₀ hLfam hlam ν,
    modifiedEulerLagrange_def]
  dsimp only; constructor <;> intro h <;> linarith

/-- **Theorem `A` (constrained curve, fixed `L_α = 0`).** Along a curve `γ` satisfying the
constraints `L_α = 0` on `[t₀, t₁]`, the Hamiltonian principle `\eqref{023}` with transpositional
relation `\eqref{23}` holds for arbitrary `C²` zero-endpoint `δx` iff `D_ν L = 0` (`\eqref{24}`),
equivalently `\eqref{D24}` / `\eqref{25}`. -/
theorem theorem_A_constrained (hMN : M ≤ N) (lam0 : Fin N → ℝ) (ht : t₀ < t₁)
    (hA : ∀ i j : Fin N, ContinuousOn (fun t ↦ A t i j) (Icc t₀ t₁))
    (hγ : ∀ t ∈ Icc t₀ t₁, ContDiffAt ℝ 2 γ t)
    (hL₀ : ∀ t ∈ Icc t₀ t₁, ContDiffAt ℝ 2 (uncurry L₀) (t, (γ t, deriv γ t)))
    (hLfam : ∀ j : Fin N, ∀ t ∈ Icc t₀ t₁,
      ContDiffAt ℝ 2 (uncurry (Lfam j)) (t, (γ t, deriv γ t)))
    (hlam : ∀ α : Fin M, ∀ t ∈ Icc t₀ t₁, ContDiffAt ℝ 2 (lam α) t)
    (hconstr : ∀ t ∈ Icc t₀ t₁, ∀ α : Fin M, Lfam (Fin.castLE hMN α) t (γ t, deriv γ t) = 0) :
    ((∀ δx δv : ℝ → EuclideanSpace ℝ (Fin N),
        ContDiff ℝ 2 δx → ContinuousOn δv (Icc t₀ t₁) → δx t₀ = 0 → δx t₁ = 0 →
        (∀ t ∈ Icc t₀ t₁, SatisfiesTranspositionalRel A δx δv t) →
        actionVariation (extendedLagrangian hMN L₀ Lfam lam lam0) γ δx δv t₀ t₁ = 0) ↔
      (∀ t ∈ Icc t₀ t₁, ∀ ν : Fin N,
        modifiedEulerLagrange A (extendedLagrangian hMN L₀ Lfam lam lam0) γ t ν = 0)) ∧
    ((∀ t ∈ Icc t₀ t₁, ∀ ν : Fin N,
        modifiedEulerLagrange A (extendedLagrangian hMN L₀ Lfam lam lam0) γ t ν = 0) ↔
      (∀ t ∈ Icc t₀ t₁, ∀ ν : Fin N,
        modifiedEulerLagrange A L₀ γ t ν =
          (∑ α : Fin M,
            (lam α t * modifiedEulerLagrange A (Lfam (Fin.castLE hMN α)) γ t ν +
              deriv (lam α) t * velPartial (Lfam (Fin.castLE hMN α)) t (γ t) (deriv γ t) ν)) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ M ≤ j.1),
            lam0 j * modifiedEulerLagrange A (Lfam j) γ t ν)) ∧
    (∀ t ∈ Icc t₀ t₁, ∀ δx δv : ℝ → EuclideanSpace ℝ (Fin N), ∀ δlam : Fin M → ℝ → ℝ,
      extendedLagrangianVariation hMN L₀ Lfam lam lam0 γ δx δv δlam t =
        lagrangianVariation (extendedLagrangian hMN L₀ Lfam lam lam0) γ δx δv t) := by
  have hL : ∀ t ∈ Icc t₀ t₁,
      ContDiffAt ℝ 2 (uncurry (extendedLagrangian hMN L₀ Lfam lam lam0)) (t, (γ t, deriv γ t)) :=
    fun t htI ↦ contDiffAt_extendedLagrangian hMN lam0 (hL₀ t htI)
      (fun j ↦ hLfam j t htI) (fun α ↦ hlam α t htI)
  refine ⟨actionVariation_transpositional_eq_zero_iff_modifiedEulerLagrange ht hA hγ hL,
    ⟨fun h t htI ν ↦
      (modifiedEulerLagrange_extendedLagrangian_eq_zero_iff hMN A lam0 (hγ t htI) (hL₀ t htI)
        (fun j ↦ hLfam j t htI) (fun α ↦ hlam α t htI) ν).mp (h t htI ν),
     fun h t htI ν ↦
      (modifiedEulerLagrange_extendedLagrangian_eq_zero_iff hMN A lam0 (hγ t htI) (hL₀ t htI)
        (fun j ↦ hLfam j t htI) (fun α ↦ hlam α t htI) ν).mpr (h t htI ν)⟩,
    fun t htI δx δv δlam ↦ ?_⟩
  rw [extendedLagrangianVariation_def]
  have hzero : ∑ α : Fin M, -(Lfam (Fin.castLE hMN α) t (γ t, deriv γ t)) * δlam α t = 0 :=
    Finset.sum_eq_zero fun α _ ↦ by rw [hconstr t htI α]; ring
  rw [hzero, zero_add]

/-- **Theorem `A` (joint `(δx, δv, δlam)` variational characterization).** The integral of the
total variation `extendedLagrangianVariation` vanishes for all `C²` zero-endpoint `(δx, δv)`
satisfying `\eqref{23}` and all continuous multiplier variations `δlam` iff BOTH `D_ν L = 0`
(`\eqref{24}`) and the constraint equations `L_α = 0` hold on `[t₀, t₁]`. -/
theorem theorem_A (hMN : M ≤ N) (lam0 : Fin N → ℝ) (ht : t₀ < t₁)
    (hA : ∀ i j : Fin N, ContinuousOn (fun t ↦ A t i j) (Icc t₀ t₁))
    (hγ : ∀ t ∈ Icc t₀ t₁, ContDiffAt ℝ 2 γ t)
    (hL₀ : ∀ t ∈ Icc t₀ t₁, ContDiffAt ℝ 2 (uncurry L₀) (t, (γ t, deriv γ t)))
    (hLfam : ∀ j : Fin N, ∀ t ∈ Icc t₀ t₁,
      ContDiffAt ℝ 2 (uncurry (Lfam j)) (t, (γ t, deriv γ t)))
    (hlam : ∀ α : Fin M, ∀ t ∈ Icc t₀ t₁, ContDiffAt ℝ 2 (lam α) t) :
    (∀ (δx δv : ℝ → EuclideanSpace ℝ (Fin N)) (δlam : Fin M → ℝ → ℝ),
      ContDiff ℝ 2 δx → ContinuousOn δv (Icc t₀ t₁) →
      (∀ α : Fin M, ContinuousOn (δlam α) (Icc t₀ t₁)) →
      δx t₀ = 0 → δx t₁ = 0 →
      (∀ t ∈ Icc t₀ t₁, SatisfiesTranspositionalRel A δx δv t) →
      ∫ t in t₀..t₁, extendedLagrangianVariation hMN L₀ Lfam lam lam0 γ δx δv δlam t = 0) ↔
    (∀ t ∈ Icc t₀ t₁,
      (∀ ν : Fin N,
        modifiedEulerLagrange A (extendedLagrangian hMN L₀ Lfam lam lam0) γ t ν = 0) ∧
      (∀ α : Fin M, Lfam (Fin.castLE hMN α) t (γ t, deriv γ t) = 0)) := by
  classical
  have hu : uIcc t₀ t₁ = Icc t₀ t₁ := uIcc_of_le ht.le
  have hL : ∀ t ∈ Icc t₀ t₁,
      ContDiffAt ℝ 2 (uncurry (extendedLagrangian hMN L₀ Lfam lam lam0)) (t, (γ t, deriv γ t)) :=
    fun t htI ↦ contDiffAt_extendedLagrangian hMN lam0 (hL₀ t htI)
      (fun j ↦ hLfam j t htI) (fun α ↦ hlam α t htI)
  have hcont_constr : ∀ α : Fin M,
      ContinuousOn (fun t ↦ Lfam (Fin.castLE hMN α) t (γ t, deriv γ t)) (Icc t₀ t₁) := by
    intro α t htI
    have hcurve : ContinuousAt (fun s ↦ (s, (γ s, deriv γ s))) t :=
      continuousAt_id.prodMk
        ((hγ t htI).continuousAt.prodMk (((hγ t htI).derivWithin (m := 1) le_rfl).continuousAt))
    have hLcont : ContinuousAt (uncurry (Lfam (Fin.castLE hMN α))) (t, (γ t, deriv γ t)) :=
      (hLfam (Fin.castLE hMN α) t htI).continuousAt
    exact (hLcont.comp (f := fun s ↦ (s, (γ s, deriv γ s))) hcurve).continuousWithinAt
  constructor
  · intro hstat
    have hD : ∀ t ∈ Icc t₀ t₁, ∀ ν : Fin N,
        modifiedEulerLagrange A (extendedLagrangian hMN L₀ Lfam lam lam0) γ t ν = 0 :=
      (actionVariation_transpositional_eq_zero_iff_modifiedEulerLagrange ht hA hγ hL).mp
        fun δx δv hδx hδv h0 h1 hrel ↦ by
          simpa [extendedLagrangianVariation_def, actionVariation_def] using
            hstat δx δv (fun _ _ ↦ 0) hδx hδv (fun _ ↦ continuousOn_const) h0 h1 hrel
    have hC : ∀ t ∈ Icc t₀ t₁, ∀ α : Fin M, Lfam (Fin.castLE hMN α) t (γ t, deriv γ t) = 0 := by
      intro t htI α
      refine neg_eq_zero.mp <|
        lagrange_lemma ht (hcont_constr α).neg (fun ζ hζ hζ0 hζ1 ↦ ?_) t htI
      let δlam : Fin M → ℝ → ℝ := fun β s ↦ if β = α then ζ s else 0
      have hδlam : ∀ β : Fin M, ContinuousOn (δlam β) (Icc t₀ t₁) := fun β ↦ by
        by_cases hβα : β = α
        · subst hβα; simpa [δlam] using hζ
        · simpa [δlam, hβα] using (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) _)
      have hzero := hstat 0 0 δlam contDiff_const continuousOn_const hδlam rfl rfl
        (fun s _ j ↦ by simp [transpositionalDefect_apply])
      have heq : (fun s ↦ extendedLagrangianVariation hMN L₀ Lfam lam lam0 γ 0 0 δlam s) =
          fun s ↦ -(Lfam (Fin.castLE hMN α) s (γ s, deriv γ s)) * ζ s := by
        funext s; simp [extendedLagrangianVariation_def, lagrangianVariation_def, δlam]
      rwa [heq] at hzero
    exact fun t htI ↦ ⟨hD t htI, hC t htI⟩
  · intro hsol δx δv δlam hδx hδv hδlam h0 h1 hrel
    have hzero_action :=
      (actionVariation_transpositional_eq_zero_iff_modifiedEulerLagrange ht hA hγ hL).mpr
        (fun t htI ↦ (hsol t htI).1) δx δv hδx hδv h0 h1 hrel
    rw [actionVariation_def] at hzero_action
    rw [← hzero_action]
    refine intervalIntegral.integral_congr fun t htI ↦ ?_
    rw [extendedLagrangianVariation_def]
    have hsum : ∑ α : Fin M, -(Lfam (Fin.castLE hMN α) t (γ t, deriv γ t)) * δlam α t = 0 :=
      Finset.sum_eq_zero fun α _ ↦ by rw [(hsol t (hu ▸ htI)).2 α]; ring
    rw [hsum, zero_add]

/-! ### 2. Theorem `A1` and Shift Invariance Corollary -/

/-- **Equation `\eqref{219}`.** `W₁ A = Ω₁` (`\eqref{a1}`) holds iff `D_ν L_i = 0` for all
`i, ν : Fin N`. -/
theorem velocityJacobian_mul_eq_eulerLagrangeMatrix_iff
    (A : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (Lfam : Fin N → ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    velocityJacobian Lfam t (γ t) (deriv γ t) * A t = eulerLagrangeMatrix Lfam γ t ↔
      ∀ i ν : Fin N, modifiedEulerLagrange A (Lfam i) γ t ν = 0 := by
  constructor
  · intro h i ν
    have hij := congrFun (congrFun h i) ν
    simp only [Matrix.mul_apply, velocityJacobian_apply, eulerLagrangeMatrix_apply] at hij
    rw [modifiedEulerLagrange_def]; dsimp only
    rw [← hij, sub_eq_zero]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  · intro h
    ext i ν
    simp only [Matrix.mul_apply, velocityJacobian_apply, eulerLagrangeMatrix_apply]
    have hi := h i ν
    rw [modifiedEulerLagrange_def, sub_eq_zero] at hi
    rw [hi]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- When `W` is nonsingular (`IsUnit W.det`), `W * A = Ω` is equivalent to `A = W⁻¹ * Ω`. -/
theorem matrix_mul_eq_iff_eq_inv_mul {W A Ω : Matrix (Fin N) (Fin N) ℝ} (hW : IsUnit W.det) :
    W * A = Ω ↔ A = W⁻¹ * Ω := by
  constructor
  · intro h
    calc A = 1 * A := (Matrix.one_mul A).symm
      _ = (W⁻¹ * W) * A := by rw [Matrix.nonsing_inv_mul W hW]
      _ = W⁻¹ * (W * A) := Matrix.mul_assoc _ _ _
      _ = W⁻¹ * Ω := by rw [h]
  · intro h; rw [h, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv W hW, Matrix.one_mul]

/-- **Theorem `A1` (component form, Eq. `\eqref{210}`).** Under `W₁ A = Ω₁`, Eq. `\eqref{D24}`
reduces to `D_ν L₀ = ∑_{α < M} λ̇_α ∂L_α/∂v_ν`. -/
theorem theorem_A1_component (hMN : M ≤ N) (lam : Fin M → ℝ → ℝ) (lam0 : Fin N → ℝ)
    (hWA : velocityJacobian Lfam t (γ t) (deriv γ t) * A t = eulerLagrangeMatrix Lfam γ t)
    (ν : Fin N) :
    (modifiedEulerLagrange A L₀ γ t ν =
      (∑ α : Fin M,
        (lam α t * modifiedEulerLagrange A (Lfam (Fin.castLE hMN α)) γ t ν +
          deriv (lam α) t * velPartial (Lfam (Fin.castLE hMN α)) t (γ t) (deriv γ t) ν)) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ M ≤ j.1),
        lam0 j * modifiedEulerLagrange A (Lfam j) γ t ν) ↔
    modifiedEulerLagrange A L₀ γ t ν =
      ∑ α : Fin M, deriv (lam α) t *
        velPartial (Lfam (Fin.castLE hMN α)) t (γ t) (deriv γ t) ν := by
  have hD := (velocityJacobian_mul_eq_eulerLagrangeMatrix_iff A Lfam γ t).mp hWA
  simp [hD]

/-- **Theorem `A1` (`\eqref{a1}`, `\eqref{210}`, `\eqref{211}`).** If `W₁` is nonsingular and
`W₁ A = Ω₁`, then `A(t) = W₁⁻¹ Ω₁`, Eq. `\eqref{D24}` is equivalent to both the component and
vector forms of Eq. `\eqref{210}`, the transpositional relation becomes `\eqref{211}`, and
`\eqref{ff1}` holds identically. -/
theorem theorem_A1 (hMN : M ≤ N) (lam : Fin M → ℝ → ℝ) (lam0 : Fin N → ℝ)
    (hW₁ : IsUnit (velocityJacobian Lfam t (γ t) (deriv γ t)).det)
    (hWA : velocityJacobian Lfam t (γ t) (deriv γ t) * A t = eulerLagrangeMatrix Lfam γ t) :
    let W₁ := velocityJacobian Lfam t (γ t) (deriv γ t)
    let Ω₁ := eulerLagrangeMatrix Lfam γ t
    A t = W₁⁻¹ * Ω₁ ∧
    ((∀ ν : Fin N,
        modifiedEulerLagrange A L₀ γ t ν =
          (∑ α : Fin M,
            (lam α t * modifiedEulerLagrange A (Lfam (Fin.castLE hMN α)) γ t ν +
              deriv (lam α) t * velPartial (Lfam (Fin.castLE hMN α)) t (γ t) (deriv γ t) ν)) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ M ≤ j.1),
            lam0 j * modifiedEulerLagrange A (Lfam j) γ t ν) ↔
      (∀ ν : Fin N,
        modifiedEulerLagrange A L₀ γ t ν =
          ∑ α : Fin M, deriv (lam α) t *
            velPartial (Lfam (Fin.castLE hMN α)) t (γ t) (deriv γ t) ν)) ∧
    ((∀ ν : Fin N,
        modifiedEulerLagrange A L₀ γ t ν =
          ∑ α : Fin M, deriv (lam α) t *
            velPartial (Lfam (Fin.castLE hMN α)) t (γ t) (deriv γ t) ν) ↔
      eulerLagrangeVec L₀ γ t =
        ((W₁⁻¹ * Ω₁)ᵀ *ᵥ velGrad L₀ t (γ t) (deriv γ t)) +
          W₁ᵀ *ᵥ padMultipliers hMN (fun α ↦ deriv (lam α) t)) ∧
    (∀ δx δv : ℝ → EuclideanSpace ℝ (Fin N),
      SatisfiesTranspositionalRel A δx δv t ↔
        ∀ j : Fin N, transpositionalDefect δx δv t j = ((W₁⁻¹ * Ω₁) *ᵥ (δx t).ofLp) j) ∧
    (∀ i : Fin N, ∀ w : Fin N → ℝ,
      ∑ m : Fin N, w m * modifiedEulerLagrange A (Lfam i) γ t m = 0) := by
  intro W₁ Ω₁
  have hAeq : A t = W₁⁻¹ * Ω₁ := (matrix_mul_eq_iff_eq_inv_mul hW₁).mp hWA
  have hD := (velocityJacobian_mul_eq_eulerLagrangeMatrix_iff A Lfam γ t).mp hWA
  refine ⟨hAeq,
    ⟨fun h ν ↦ (theorem_A1_component hMN lam lam0 hWA ν).mp (h ν),
     fun h ν ↦ (theorem_A1_component hMN lam lam0 hWA ν).mpr (h ν)⟩,
    ?_, fun δx δv ↦ by simp only [satisfiesTranspositionalRel_def, hAeq],
    fun i w ↦ Finset.sum_eq_zero fun m _ ↦ by rw [hD i m, mul_zero]⟩
  constructor
  · intro h; ext ν
    have hν := h ν
    have hvec := congrFun (modifiedEulerLagrangeVec_eq_sub_transpose_mulVec A L₀ γ t) ν
    rw [modifiedEulerLagrangeVec_apply, Pi.sub_apply, hAeq] at hvec
    rw [Pi.add_apply, transpose_mulVec_padMultipliers hMN W₁]
    simp only [W₁, velocityJacobian_apply]
    linarith
  · intro h ν
    have hν := congrFun h ν
    have hvec := congrFun (modifiedEulerLagrangeVec_eq_sub_transpose_mulVec A L₀ γ t) ν
    rw [modifiedEulerLagrangeVec_apply, Pi.sub_apply, hAeq] at hvec
    rw [Pi.add_apply, transpose_mulVec_padMultipliers hMN W₁] at hν
    simp only [W₁, velocityJacobian_apply] at hν
    linarith

/-- Under `W₁ A = Ω₁`, subtracting `∑_j a_j L_j` from `L₀` leaves `D_ν L₀` invariant. -/
theorem modifiedEulerLagrange_sub_const_linearComb (a : Fin N → ℝ)
    (hγ : ContDiffAt ℝ 2 γ t)
    (hL₀ : ContDiffAt ℝ 2 (uncurry L₀) (t, (γ t, deriv γ t)))
    (hLfam : ∀ j : Fin N, ContDiffAt ℝ 2 (uncurry (Lfam j)) (t, (γ t, deriv γ t)))
    (hWA : velocityJacobian Lfam t (γ t) (deriv γ t) * A t = eulerLagrangeMatrix Lfam γ t)
    (ν : Fin N) :
    modifiedEulerLagrange A (fun s xv ↦ L₀ s xv - ∑ j : Fin N, a j * Lfam j s xv) γ t ν =
      modifiedEulerLagrange A L₀ γ t ν := by
  have hsum_cd : ContDiffAt ℝ 2 (uncurry fun s xv ↦ ∑ j : Fin N, a j * Lfam j s xv)
      (t, (γ t, deriv γ t)) :=
    ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul (hLfam j)
  have hD := (velocityJacobian_mul_eq_eulerLagrangeMatrix_iff A Lfam γ t).mp hWA
  rw [modifiedEulerLagrange_sub A hγ hL₀ hsum_cd ν,
    modifiedEulerLagrange_sum A Finset.univ hγ (fun j _ ↦ contDiffAt_const.mul (hLfam j)) ν]
  have hzero : ∑ j : Fin N, modifiedEulerLagrange A (fun s xv ↦ a j * Lfam j s xv) γ t ν = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [modifiedEulerLagrange_const_mul A (a j) hγ (hLfam j) ν, hD j ν, mul_zero]
  rw [hzero, sub_zero]

/-- **Shift Invariance Corollary.** Under `W₁ A = Ω₁`, Eq. `\eqref{210}` is invariant under
`L₀ ↦ L₀ - ∑_{j : Fin N} a_j L_j` for arbitrary constants `a_j`. -/
theorem theorem_A1_shift_invariance (hMN : M ≤ N) (lam : Fin M → ℝ → ℝ) (a : Fin N → ℝ)
    (hγ : ContDiffAt ℝ 2 γ t)
    (hL₀ : ContDiffAt ℝ 2 (uncurry L₀) (t, (γ t, deriv γ t)))
    (hLfam : ∀ j : Fin N, ContDiffAt ℝ 2 (uncurry (Lfam j)) (t, (γ t, deriv γ t)))
    (hWA : velocityJacobian Lfam t (γ t) (deriv γ t) * A t = eulerLagrangeMatrix Lfam γ t) :
    (∀ ν : Fin N,
      modifiedEulerLagrange A (fun s xv ↦ L₀ s xv - ∑ j : Fin N, a j * Lfam j s xv) γ t ν =
        ∑ α : Fin M, deriv (lam α) t *
          velPartial (Lfam (Fin.castLE hMN α)) t (γ t) (deriv γ t) ν) ↔
    (∀ ν : Fin N,
      modifiedEulerLagrange A L₀ γ t ν =
        ∑ α : Fin M, deriv (lam α) t *
          velPartial (Lfam (Fin.castLE hMN α)) t (γ t) (deriv γ t) ν) := by
  simp only [modifiedEulerLagrange_sub_const_linearComb a hγ hL₀ hLfam hWA]

/-! ### 3. Theorem `A2` and Gauge-Equivalence Remark -/

/-- The `N × N` matrix `Ω₂` of Theorem `A2` (`\eqref{a2}`): rows `i < N - 1` carry `E_j L_i`,
while the last row `i = N - 1` is identically zero. -/
noncomputable def eulerLagrangeMatrixZeroLast
    (Lfam : Fin N → ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i.1 + 1 < N then eulerLagrange (Lfam i) γ t j else 0

/-- Definitional formula for `eulerLagrangeMatrixZeroLast`. -/
theorem eulerLagrangeMatrixZeroLast_def
    (Lfam : Fin N → ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    eulerLagrangeMatrixZeroLast Lfam γ t =
      Matrix.of fun i j ↦ if i.1 + 1 < N then eulerLagrange (Lfam i) γ t j else 0 := by
  rfl

/-- Entrywise evaluation of `eulerLagrangeMatrixZeroLast`. -/
@[simp, grind =]
theorem eulerLagrangeMatrixZeroLast_apply
    (Lfam : Fin N → ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ) (i j : Fin N) :
    eulerLagrangeMatrixZeroLast Lfam γ t i j =
      if i.1 + 1 < N then eulerLagrange (Lfam i) γ t j else 0 := by
  rfl

/-- **Equation `\eqref{b2}`.** When `lam0 (N - 1) = 0`, `extendedLagrangian` omits `j = N - 1`. -/
theorem extendedLagrangian_eq_of_lam0_last_eq_zero (hMN : M < N)
    (hlam0 : ∀ i : Fin N, i.1 + 1 = N → lam0 i = 0)
    (t : ℝ) (xv : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :
    extendedLagrangian hMN.le L₀ Lfam lam lam0 t xv =
      L₀ t xv -
        (∑ α : Fin M, lam α t * Lfam (Fin.castLE hMN.le α) t xv) -
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ M ≤ j.1 ∧ j.1 + 1 < N),
          lam0 j * Lfam j t xv := by
  rw [extendedLagrangian_def]
  congr 1; symm
  refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.1⟩
  · have hge : M ≤ j.1 := (Finset.mem_filter.mp hj).2
    have hlt : ¬ (j.1 + 1 < N) := fun h ↦
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hge, h⟩)
    rw [hlam0 j (by omega), zero_mul]

/-- Characterization of `W₂ A = Ω₂` (`\eqref{a2}`) when `Lfam` has `L₀` in its last row. -/
theorem velocityJacobian_mul_eq_zeroLast_iff
    (A : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (hlast : ∀ i : Fin N, i.1 + 1 = N → Lfam i = L₀)
    (γ : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    velocityJacobian Lfam t (γ t) (deriv γ t) * A t = eulerLagrangeMatrixZeroLast Lfam γ t ↔
      (∀ i : Fin N, i.1 + 1 < N → ∀ ν : Fin N, modifiedEulerLagrange A (Lfam i) γ t ν = 0) ∧
      (∀ ν : Fin N, ∑ j : Fin N, A t j ν * velPartial L₀ t (γ t) (deriv γ t) j = 0) := by
  constructor
  · intro h
    refine ⟨fun i hi ν ↦ ?_, fun ν ↦ ?_⟩
    · have hij := congrFun (congrFun h i) ν
      simp only [Matrix.mul_apply, velocityJacobian_apply, eulerLagrangeMatrixZeroLast_apply,
        hi, ↓reduceIte] at hij
      rw [modifiedEulerLagrange_def]; dsimp only
      rw [← hij, sub_eq_zero]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    · by_cases hN : 0 < N
      · let ilast : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
        have hlast_eq : ilast.1 + 1 = N := Nat.sub_add_cancel hN
        have hnot : ¬ (ilast.1 + 1 < N) := by omega
        have hij := congrFun (congrFun h ilast) ν
        simp only [Matrix.mul_apply, velocityJacobian_apply, eulerLagrangeMatrixZeroLast_apply,
          hnot, ↓reduceIte, hlast ilast hlast_eq] at hij
        rw [← hij]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      · have hN0 : N = 0 := Nat.eq_zero_of_not_pos hN
        subst hN0; exact Fin.elim0 ν
  · rintro ⟨hD, hL0⟩
    ext i ν
    simp only [Matrix.mul_apply, velocityJacobian_apply, eulerLagrangeMatrixZeroLast_apply]
    by_cases hi : i.1 + 1 < N
    · simp only [hi, ↓reduceIte]
      have hDi := hD i hi ν
      rw [modifiedEulerLagrange_def, sub_eq_zero] at hDi
      rw [hDi]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    · simp only [hi, ↓reduceIte, hlast i (by omega)]
      rw [← hL0 ν]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- **Theorem `A2` (`\eqref{b2}`, `\eqref{a2}`, `\eqref{0210}`, `\eqref{0211}`).** If `M < N`,
`Lfam (N - 1) = L₀`, `lam0 (N - 1) = 0`, `W₂` is nonsingular, and `W₂ A = Ω₂`, then
`A(t) = W₂⁻¹ Ω₂`, `D_ν L₀ = E_ν L₀`, Eq. `\eqref{D24}` is equivalent to `\eqref{0210}`, and
`\eqref{23}` becomes `\eqref{0211}`. -/
theorem theorem_A2 (hMN : M < N) (lam : Fin M → ℝ → ℝ)
    (hlast : ∀ i : Fin N, i.1 + 1 = N → Lfam i = L₀)
    (hlam0 : ∀ i : Fin N, i.1 + 1 = N → lam0 i = 0)
    (hW₂ : IsUnit (velocityJacobian Lfam t (γ t) (deriv γ t)).det)
    (hWA : velocityJacobian Lfam t (γ t) (deriv γ t) * A t =
      eulerLagrangeMatrixZeroLast Lfam γ t) :
    let W₂ := velocityJacobian Lfam t (γ t) (deriv γ t)
    let Ω₂ := eulerLagrangeMatrixZeroLast Lfam γ t
    A t = W₂⁻¹ * Ω₂ ∧
    (∀ ν : Fin N, modifiedEulerLagrange A L₀ γ t ν = eulerLagrange L₀ γ t ν) ∧
    ((∀ ν : Fin N,
        modifiedEulerLagrange A L₀ γ t ν =
          (∑ α : Fin M,
            (lam α t * modifiedEulerLagrange A (Lfam (Fin.castLE hMN.le α)) γ t ν +
              deriv (lam α) t * velPartial (Lfam (Fin.castLE hMN.le α)) t (γ t) (deriv γ t) ν)) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ M ≤ j.1),
            lam0 j * modifiedEulerLagrange A (Lfam j) γ t ν) ↔
      eulerLagrangeVec L₀ γ t = W₂ᵀ *ᵥ padMultipliers hMN.le (fun α ↦ deriv (lam α) t)) ∧
    (∀ δx δv : ℝ → EuclideanSpace ℝ (Fin N),
      SatisfiesTranspositionalRel A δx δv t ↔
        ∀ j : Fin N, transpositionalDefect δx δv t j = ((W₂⁻¹ * Ω₂) *ᵥ (δx t).ofLp) j) := by
  intro W₂ Ω₂
  have hAeq : A t = W₂⁻¹ * Ω₂ := (matrix_mul_eq_iff_eq_inv_mul hW₂).mp hWA
  obtain ⟨hD, hL0⟩ := (velocityJacobian_mul_eq_zeroLast_iff A hlast γ t).mp hWA
  have hDL0 : ∀ ν : Fin N, modifiedEulerLagrange A L₀ γ t ν = eulerLagrange L₀ γ t ν := fun ν ↦ by
    rw [modifiedEulerLagrange_def]; dsimp only; rw [hL0 ν, sub_zero]
  have haux : ∀ ν : Fin N,
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ M ≤ j.1),
        lam0 j * modifiedEulerLagrange A (Lfam j) γ t ν = 0 := fun ν ↦
    Finset.sum_eq_zero fun j _ ↦ by
      by_cases hj : j.1 + 1 < N
      · rw [hD j hj ν, mul_zero]
      · rw [hlam0 j (by omega), zero_mul]
  have hDα : ∀ (α : Fin M) (ν : Fin N),
      modifiedEulerLagrange A (Lfam (Fin.castLE hMN.le α)) γ t ν = 0 := fun α ν ↦
    hD (Fin.castLE hMN.le α) (by change α.1 + 1 < N; omega) ν
  refine ⟨hAeq, hDL0, ?_, fun δx δv ↦ by simp only [satisfiesTranspositionalRel_def, hAeq]⟩
  constructor
  · intro h; ext ν
    have hν := h ν
    rw [hDL0 ν, haux ν, add_zero] at hν
    rw [eulerLagrangeVec_apply, hν, transpose_mulVec_padMultipliers hMN.le W₂]
    exact Finset.sum_congr rfl fun α _ ↦ by simp [W₂, hDα α ν]
  · intro h ν
    have hν := congrFun h ν
    rw [eulerLagrangeVec_apply, transpose_mulVec_padMultipliers hMN.le W₂] at hν
    rw [hDL0 ν, haux ν, add_zero, hν]
    exact Finset.sum_congr rfl fun α _ ↦ by simp [W₂, hDα α ν]

private theorem totalTimeDeriv_sum_const_mul {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    {g : ι → ℝ → EuclideanSpace ℝ (Fin N) → ℝ} {x v : EuclideanSpace ℝ (Fin N)}
    (hg : ∀ i ∈ s, ContDiff ℝ 2 (uncurry (g i))) :
    totalTimeDeriv (fun r y ↦ ∑ i ∈ s, c i * g i r y) t (x, v) =
      ∑ i ∈ s, c i * totalTimeDeriv (g i) t (x, v) := by
  have hd_time : ∀ i ∈ s, DifferentiableAt ℝ (fun r ↦ g i r x) t := fun i hi ↦ by
    change DifferentiableAt ℝ (uncurry (g i) ∘ fun r : ℝ ↦ (r, x)) t
    exact ((hg i hi).differentiable two_ne_zero (t, x)).comp t
      (differentiableAt_id.prodMk (differentiableAt_const x))
  have hd_space : ∀ i ∈ s, DifferentiableAt ℝ (g i t) x := fun i hi ↦ by
    change DifferentiableAt ℝ (uncurry (g i) ∘ fun y : EuclideanSpace ℝ (Fin N) ↦ (t, y)) x
    exact ((hg i hi).differentiable two_ne_zero (t, x)).comp x
      ((differentiableAt_const t).prodMk differentiableAt_id)
  have htime : deriv (fun r ↦ ∑ i ∈ s, c i * g i r x) t =
      ∑ i ∈ s, c i * deriv (fun r ↦ g i r x) t :=
    (HasDerivAt.fun_sum fun i hi ↦ (hd_time i hi).hasDerivAt.const_mul (c i)).deriv
  have hspace : ∀ j : Fin N,
      partialDeriv (fun y ↦ ∑ i ∈ s, c i * g i t y) x j =
        ∑ i ∈ s, c i * partialDeriv (g i t) x j := fun j ↦ by
    have h := HasFDerivAt.fun_sum fun i hi ↦ (hd_space i hi).hasFDerivAt.const_mul (c i)
    simp only [partialDeriv_apply, h.fderiv, sum_apply, smul_apply, smul_eq_mul]
  simp only [totalTimeDeriv_def, htime, hspace, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  calc ∑ j : Fin N, (∑ i ∈ s, c i * partialDeriv (g i t) x j) * v j
      = ∑ j : Fin N, ∑ i ∈ s, c i * (partialDeriv (g i t) x j * v j) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i ∈ s, ∑ j : Fin N, c i * (partialDeriv (g i t) x j * v j) :=
        Finset.sum_comm

/-- **Gauge-Equivalence Remark (Section 4).** `L ≃ Lhat` (where `Lhat` has `lam0 = 0`) whenever
every auxiliary index `j ≥ M` satisfies either `lam0 j = 0` or `L_j = df_j/dt` for a `C²`
function `f_j(t, x)`. -/
theorem extendedLagrangian_lagrangianEquiv_classical (hMN : M ≤ N)
    (L₀ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (Lfam : Fin N → ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (lam : Fin M → ℝ → ℝ) (lam0 : Fin N → ℝ)
    (haux : ∀ j : Fin N, M ≤ j.1 →
      lam0 j = 0 ∨ ∃ f : ℝ → EuclideanSpace ℝ (Fin N) → ℝ,
        ContDiff ℝ 2 (uncurry f) ∧ Lfam j = totalTimeDeriv f) :
    LagrangianEquiv (extendedLagrangian hMN L₀ Lfam lam lam0)
      (extendedLagrangian hMN L₀ Lfam lam 0) := by
  classical
  have hchoice : ∀ j : Fin N, ∃ g : ℝ → EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ 2 (uncurry g) ∧ (M ≤ j.1 → lam0 j ≠ 0 → Lfam j = totalTimeDeriv g) := fun j ↦ by
    by_cases hge : M ≤ j.1
    · rcases haux j hge with h0 | ⟨f, hf, hEq⟩
      · exact ⟨fun _ _ ↦ 0, contDiff_const, fun _ hne ↦ absurd h0 hne⟩
      · exact ⟨f, hf, fun _ _ ↦ hEq⟩
    · exact ⟨fun _ _ ↦ 0, contDiff_const, fun h ↦ absurd h hge⟩
  choose g hg hEq using hchoice
  let S := Finset.univ.filter (fun j : Fin N ↦ M ≤ j.1)
  refine ⟨fun s y ↦ ∑ j ∈ S, (-lam0 j) * g j s y,
    ContDiff.sum fun j _ ↦ contDiff_const.mul (hg j), fun t x v ↦ ?_⟩
  rw [totalTimeDeriv_sum_const_mul S (fun j ↦ -lam0 j) (fun j _ ↦ hg j),
    extendedLagrangian_def, extendedLagrangian_def]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
  have hdiff : ∀ a b : ℝ, a - b - a = -b := fun a b ↦ by ring
  rw [hdiff, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  by_cases h0 : lam0 j = 0
  · simp [h0]
  · rw [hEq j (Finset.mem_filter.mp hj).2 h0]; ring

/-! ### 4. Remark `R1`: Multiplier Transformation, `\eqref{HH}`, `\eqref{HHH}`, and Errata -/

/-- **Remark `R1`(1) (auxiliary function counts and specialization).** For `M < N`, Theorem `A1`
has `N - M` auxiliary slots (`M ≤ j < N`) while Theorem `A2` has `N - M - 1` free auxiliary slots
(`M ≤ j < N - 1`), and whenever `A` annihilates `∂L₀/∂v` (`Aᵀ ∂L₀/∂v = 0`), Theorem `A1`'s
equation `\eqref{210}` reduces directly to Theorem `A2`'s equation `\eqref{0210}`. -/
theorem remark_R1_auxiliary_counts (hMN : M < N)
    (hA0 : (A t)ᵀ *ᵥ velGrad L₀ t (γ t) (deriv γ t) = 0) :
    (Finset.univ.filter (fun j : Fin N ↦ M ≤ j.1)).card = N - M ∧
    (Finset.univ.filter (fun j : Fin N ↦ M ≤ j.1 ∧ j.1 + 1 < N)).card = N - M - 1 ∧
    (∀ dlam : Fin M → ℝ,
      (∀ ν : Fin N, modifiedEulerLagrange A L₀ γ t ν =
        ∑ α : Fin M, dlam α * velPartial (Lfam (Fin.castLE hMN.le α)) t (γ t) (deriv γ t) ν) ↔
      eulerLagrangeVec L₀ γ t =
        (velocityJacobian Lfam t (γ t) (deriv γ t))ᵀ *ᵥ padMultipliers hMN.le dlam) := by
  have hcard1 : (Finset.univ.filter (fun j : Fin N ↦ M ≤ j.1)).card = N - M := by
    rw [← Fintype.card_fin (N - M)]
    refine Finset.card_bij (fun j _ ↦ ⟨j.1 - M, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun k _ ↦ ?_)
    · have h1 : M ≤ j₁.1 := (Finset.mem_filter.mp hj₁).2
      have h2 : M ≤ j₂.1 := (Finset.mem_filter.mp hj₂).2
      have hval := congrArg Fin.val h; dsimp only at hval
      exact Fin.ext (by omega)
    · refine ⟨⟨M + k.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
        Fin.ext (by dsimp only; omega)⟩
  have hcard2 : (Finset.univ.filter (fun j : Fin N ↦ M ≤ j.1 ∧ j.1 + 1 < N)).card =
      N - M - 1 := by
    rw [← Fintype.card_fin (N - M - 1)]
    refine Finset.card_bij (fun j hj ↦ ⟨j.1 - M, by
        have h := (Finset.mem_filter.mp hj).2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun k _ ↦ ?_)
    · have h1 := (Finset.mem_filter.mp hj₁).2
      have h2 := (Finset.mem_filter.mp hj₂).2
      have hval := congrArg Fin.val h; dsimp only at hval
      exact Fin.ext (by omega)
    · refine ⟨⟨M + k.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
        Fin.ext (by dsimp only; omega)⟩
  refine ⟨hcard1, hcard2, fun dlam ↦ ?_⟩
  have hDL0 : modifiedEulerLagrangeVec A L₀ γ t = eulerLagrangeVec L₀ γ t := by
    rw [modifiedEulerLagrangeVec_eq_sub_transpose_mulVec, hA0, sub_zero]
  constructor
  · intro h; ext ν
    have hν := h ν
    rw [← modifiedEulerLagrangeVec_apply, hDL0, eulerLagrangeVec_apply] at hν
    simpa [eulerLagrangeVec_apply, transpose_mulVec_padMultipliers] using hν
  · intro h ν
    have hν := congrFun h ν
    rw [← modifiedEulerLagrangeVec_apply, hDL0, eulerLagrangeVec_apply]
    simpa [eulerLagrangeVec_apply, transpose_mulVec_padMultipliers] using hν

/-- If `W₁` and `W₂` agree on their first `M` rows, then `W₁ᵀ` and `W₂ᵀ` agree on every
zero-padded multiplier vector `padMultipliers hMN μ`. -/
theorem transpose_mulVec_padMultipliers_eq_of_eq_first (hMN : M ≤ N)
    {W₁ W₂ : Matrix (Fin N) (Fin N) ℝ}
    (heq : ∀ (α : Fin M) (j : Fin N), W₁ (Fin.castLE hMN α) j = W₂ (Fin.castLE hMN α) j)
    (μ : Fin M → ℝ) :
    W₁ᵀ *ᵥ padMultipliers hMN μ = W₂ᵀ *ᵥ padMultipliers hMN μ := by
  ext ν
  rw [transpose_mulVec_padMultipliers hMN W₁, transpose_mulVec_padMultipliers hMN W₂]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [heq α ν]

/-- **Remark `R1`(2) (exact multiplier transformation).** If `W₁` and `W₂` share their first `M`
rows, `W₂` is nonsingular, and `e` satisfies both `\eqref{210}` (with `dlam`) and `\eqref{0210}`
(with `dlamTilde`), then `pad dlamTilde = (W₂⁻¹)ᵀ (W₁ᵀ (pad dlam) + (W₁⁻¹ Ω₁)ᵀ vL₀) = pad dlam +
(W₂⁻¹)ᵀ (W₁⁻¹ Ω₁)ᵀ vL₀`, the last `N - M` components of `(W₂⁻¹)ᵀ (W₁⁻¹ Ω₁)ᵀ vL₀` vanish, and
`(W₁⁻¹ Ω₁)ᵀ vL₀` lies in the span of the first `M` rows of `W₂`. -/
theorem remark_R1_multiplier_relation (hMN : M ≤ N)
    {W₁ W₂ Ω₁ : Matrix (Fin N) (Fin N) ℝ} {e vL₀ : Fin N → ℝ} {dlam dlamTilde : Fin M → ℝ}
    (heq : ∀ (α : Fin M) (j : Fin N), W₁ (Fin.castLE hMN α) j = W₂ (Fin.castLE hMN α) j)
    (hW₂ : IsUnit W₂.det)
    (hA1 : e = (W₁⁻¹ * Ω₁)ᵀ *ᵥ vL₀ + W₁ᵀ *ᵥ padMultipliers hMN dlam)
    (hA2 : e = W₂ᵀ *ᵥ padMultipliers hMN dlamTilde) :
    padMultipliers hMN dlamTilde =
      (W₂⁻¹)ᵀ *ᵥ (W₁ᵀ *ᵥ padMultipliers hMN dlam + (W₁⁻¹ * Ω₁)ᵀ *ᵥ vL₀) ∧
    padMultipliers hMN dlamTilde =
      padMultipliers hMN dlam + (W₂⁻¹)ᵀ *ᵥ ((W₁⁻¹ * Ω₁)ᵀ *ᵥ vL₀) ∧
    (∀ j : Fin N, M ≤ j.1 → ((W₂⁻¹)ᵀ *ᵥ ((W₁⁻¹ * Ω₁)ᵀ *ᵥ vL₀)) j = 0) ∧
    (∃ η : Fin M → ℝ, (W₁⁻¹ * Ω₁)ᵀ *ᵥ vL₀ = W₂ᵀ *ᵥ padMultipliers hMN η) := by
  have hinvT : (W₂⁻¹)ᵀ * W₂ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv W₂ hW₂, Matrix.transpose_one]
  have h1 : padMultipliers hMN dlamTilde =
      (W₂⁻¹)ᵀ *ᵥ (W₁ᵀ *ᵥ padMultipliers hMN dlam + (W₁⁻¹ * Ω₁)ᵀ *ᵥ vL₀) := by
    calc padMultipliers hMN dlamTilde
        = 1 *ᵥ padMultipliers hMN dlamTilde := (Matrix.one_mulVec _).symm
      _ = ((W₂⁻¹)ᵀ * W₂ᵀ) *ᵥ padMultipliers hMN dlamTilde := by rw [hinvT]
      _ = (W₂⁻¹)ᵀ *ᵥ (W₂ᵀ *ᵥ padMultipliers hMN dlamTilde) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (W₂⁻¹)ᵀ *ᵥ (W₁ᵀ *ᵥ padMultipliers hMN dlam + (W₁⁻¹ * Ω₁)ᵀ *ᵥ vL₀) := by
        rw [← hA2, hA1, add_comm]
  have h2 : padMultipliers hMN dlamTilde =
      padMultipliers hMN dlam + (W₂⁻¹)ᵀ *ᵥ ((W₁⁻¹ * Ω₁)ᵀ *ᵥ vL₀) := by
    rw [h1, Matrix.mulVec_add, transpose_mulVec_padMultipliers_eq_of_eq_first hMN heq dlam,
      Matrix.mulVec_mulVec, hinvT, Matrix.one_mulVec]
  have htail : ∀ j : Fin N, M ≤ j.1 → ((W₂⁻¹)ᵀ *ᵥ ((W₁⁻¹ * Ω₁)ᵀ *ᵥ vL₀)) j = 0 := fun j hj ↦ by
    have hjEq := congrFun h2 j
    rw [padMultipliers_of_ge hMN dlamTilde hj, Pi.add_apply,
      padMultipliers_of_ge hMN dlam hj, zero_add] at hjEq
    exact hjEq.symm
  have hspan : ∃ η : Fin M → ℝ, (W₁⁻¹ * Ω₁)ᵀ *ᵥ vL₀ = W₂ᵀ *ᵥ padMultipliers hMN η := by
    refine ⟨fun α ↦ dlamTilde α - dlam α, ?_⟩
    have hpad_sub : padMultipliers hMN (fun α ↦ dlamTilde α - dlam α) =
        padMultipliers hMN dlamTilde - padMultipliers hMN dlam := by
      ext j; by_cases hj : j.1 < M <;> simp [padMultipliers_def, hj]
    rw [hpad_sub, Matrix.mulVec_sub, ← hA2,
      ← transpose_mulVec_padMultipliers_eq_of_eq_first hMN heq, hA1]
    abel
  exact ⟨h1, h2, htail, hspan⟩

/-- Three-way equivalence between `u ∈ span{∂_v L_α : α < M}`, `u = W₂ᵀ (pad η)`, and vanishing
of the last `N - M` entries of `(W₂⁻¹)ᵀ u`. -/
theorem mem_span_velGrad_iff_tail_zero (hMN : M ≤ N)
    {W₂ : Matrix (Fin N) (Fin N) ℝ} (hW₂ : IsUnit W₂.det) (u : Fin N → ℝ) :
    ((u ∈ Submodule.span ℝ (Set.range fun α : Fin M ↦ fun j : Fin N ↦ W₂ (Fin.castLE hMN α) j)) ↔
      (∃ η : Fin M → ℝ, u = W₂ᵀ *ᵥ padMultipliers hMN η)) ∧
    ((∃ η : Fin M → ℝ, u = W₂ᵀ *ᵥ padMultipliers hMN η) ↔
      (∀ j : Fin N, M ≤ j.1 → ((W₂⁻¹)ᵀ *ᵥ u) j = 0)) := by
  have hinvT : (W₂⁻¹)ᵀ * W₂ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv W₂ hW₂, Matrix.transpose_one]
  have hTinv : W₂ᵀ * (W₂⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul W₂ hW₂, Matrix.transpose_one]
  constructor
  · rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun ⟨η, hη⟩ ↦ ⟨η, ?_⟩, fun ⟨η, hη⟩ ↦ ⟨η, ?_⟩⟩
    · ext ν; rw [transpose_mulVec_padMultipliers hMN W₂]
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using (congrFun hη ν).symm
    · ext ν; have hν := congrFun hη ν; rw [transpose_mulVec_padMultipliers hMN W₂] at hν
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hν.symm
  · constructor
    · rintro ⟨η, hη⟩ j hj
      rw [hη, Matrix.mulVec_mulVec, hinvT, Matrix.one_mulVec, padMultipliers_of_ge hMN η hj]
    · intro htail
      refine ⟨fun α ↦ ((W₂⁻¹)ᵀ *ᵥ u) (Fin.castLE hMN α), ?_⟩
      have hpad : padMultipliers hMN (fun α ↦ ((W₂⁻¹)ᵀ *ᵥ u) (Fin.castLE hMN α)) =
          (W₂⁻¹)ᵀ *ᵥ u := by
        ext j; by_cases hj : j.1 < M
        · simp [padMultipliers_def, hj]
        · rw [padMultipliers_of_ge hMN _ (Nat.le_of_not_lt hj), htail j (Nat.le_of_not_lt hj)]
      rw [hpad, Matrix.mulVec_mulVec, hTinv, Matrix.one_mulVec]

/-- **Remark `R1`(3) (exact condition for `\eqref{HH}`).** When `W₁` and `W₂` agree on their first
`M` rows and `(W₁⁻¹ Ω₁)ᵀ vL₀ ∈ span{∂_v L_α : α < M}`, Eqs. `\eqref{210}`, `\eqref{0210}`, and
`\eqref{35}` are mutually equivalent. -/
theorem remark_R1_HH_iff_of_mem_span (hMN : M ≤ N)
    {W₁ W₂ Ω₁ : Matrix (Fin N) (Fin N) ℝ} {e vL₀ : Fin N → ℝ}
    (heq : ∀ (α : Fin M) (j : Fin N), W₁ (Fin.castLE hMN α) j = W₂ (Fin.castLE hMN α) j)
    (hmem : (W₁⁻¹ * Ω₁)ᵀ *ᵥ vL₀ ∈
      Submodule.span ℝ (Set.range fun α : Fin M ↦ fun j : Fin N ↦ W₁ (Fin.castLE hMN α) j)) :
    ((∃ dlam : Fin M → ℝ, e = (W₁⁻¹ * Ω₁)ᵀ *ᵥ vL₀ + W₁ᵀ *ᵥ padMultipliers hMN dlam) ↔
      (∃ dlamTilde : Fin M → ℝ, e = W₂ᵀ *ᵥ padMultipliers hMN dlamTilde)) ∧
    ((∃ dlamTilde : Fin M → ℝ, e = W₂ᵀ *ᵥ padMultipliers hMN dlamTilde) ↔
      (∃ μ : Fin M → ℝ, ∀ ν : Fin N, e ν = ∑ α : Fin M, μ α * W₁ (Fin.castLE hMN α) ν)) := by
  obtain ⟨η, hη⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).mp hmem
  have hu : (W₁⁻¹ * Ω₁)ᵀ *ᵥ vL₀ = W₁ᵀ *ᵥ padMultipliers hMN η := by
    ext ν; rw [transpose_mulVec_padMultipliers hMN W₁]
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using (congrFun hη ν).symm
  have hpad_add : ∀ a b : Fin M → ℝ,
      padMultipliers hMN (fun α ↦ a α + b α) = padMultipliers hMN a + padMultipliers hMN b :=
    fun a b ↦ by ext j; by_cases hj : j.1 < M <;> simp [padMultipliers_def, hj]
  have hpad_sub : ∀ a b : Fin M → ℝ,
      padMultipliers hMN (fun α ↦ a α - b α) = padMultipliers hMN a - padMultipliers hMN b :=
    fun a b ↦ by ext j; by_cases hj : j.1 < M <;> simp [padMultipliers_def, hj]
  refine ⟨⟨fun ⟨dlam, h⟩ ↦ ⟨fun α ↦ η α + dlam α, ?_⟩,
    fun ⟨dlamTilde, h⟩ ↦ ⟨fun α ↦ dlamTilde α - η α, ?_⟩⟩,
    ⟨fun ⟨dlamTilde, h⟩ ↦ ⟨dlamTilde, fun ν ↦ by
      rw [h, transpose_mulVec_padMultipliers hMN W₂]
      exact Finset.sum_congr rfl fun α _ ↦ by rw [heq α ν]⟩,
    fun ⟨μ, h⟩ ↦ ⟨μ, by
      ext ν; rw [h ν, transpose_mulVec_padMultipliers hMN W₂]
      exact Finset.sum_congr rfl fun α _ ↦ by rw [heq α ν]⟩⟩⟩
  · rw [← transpose_mulVec_padMultipliers_eq_of_eq_first hMN heq, hpad_add, Matrix.mulVec_add,
      ← hu, ← h]
  · rw [hpad_sub, Matrix.mulVec_sub, ← hu, transpose_mulVec_padMultipliers_eq_of_eq_first hMN heq,
      ← h]
    abel

/-- **Remark `R1`(3), Eq. `\eqref{HHH}` (pointwise).** For general constraints, Eq. `\eqref{0210}`
is equivalent pointwise to the d'Alembert--Lagrange multiplier equation `\eqref{35}`. -/
theorem remark_R1_HHH_pointwise (hMN : M ≤ N) :
    (∃ dlamTilde : Fin M → ℝ,
      eulerLagrangeVec L₀ γ t =
        (velocityJacobian Lfam t (γ t) (deriv γ t))ᵀ *ᵥ padMultipliers hMN dlamTilde) ↔
    (∃ μ : Fin M → ℝ, ∀ ν : Fin N,
      eulerLagrange L₀ γ t ν =
        ∑ α : Fin M, μ α * velPartial (Lfam (Fin.castLE hMN α)) t (γ t) (deriv γ t) ν) := by
  constructor
  · rintro ⟨dlam, h⟩
    exact ⟨dlam, fun ν ↦ by
      simpa [eulerLagrangeVec_apply, transpose_mulVec_padMultipliers] using congrFun h ν⟩
  · rintro ⟨μ, h⟩
    exact ⟨μ, by ext ν; simpa [eulerLagrangeVec_apply, transpose_mulVec_padMultipliers] using h ν⟩

/-- **Remark `R1`(3), Eq. `\eqref{HHH}` (interval version).** On `[t₀, t₁]` (`t₀ ≤ t₁`), there
exist `C¹` multipliers `lam̃` solving `\eqref{0210}` iff there exist continuous multipliers `μ`
solving `\eqref{35}` (setting `μ t α = deriv (lam̃ α) t` forward, and integrating a clamped
extension `lam̃ α t = ∫_{t₀}^t μ_ext` backward). -/
theorem remark_R1_HHH_Icc (hMN : M ≤ N) (ht : t₀ ≤ t₁) :
    (∃ lamTilde : Fin M → ℝ → ℝ,
      (∀ α : Fin M, ContDiff ℝ 1 (lamTilde α)) ∧
      ∀ t ∈ Icc t₀ t₁,
        eulerLagrangeVec L₀ γ t =
          (velocityJacobian Lfam t (γ t) (deriv γ t))ᵀ *ᵥ
            padMultipliers hMN (fun α ↦ deriv (lamTilde α) t)) ↔
    (∃ μ : ℝ → Fin M → ℝ,
      (∀ α : Fin M, ContinuousOn (fun t ↦ μ t α) (Icc t₀ t₁)) ∧
      ∀ t ∈ Icc t₀ t₁, ∀ ν : Fin N,
        eulerLagrange L₀ γ t ν =
          ∑ α : Fin M, μ t α * velPartial (Lfam (Fin.castLE hMN α)) t (γ t) (deriv γ t) ν) := by
  constructor
  · rintro ⟨lamTilde, hcd, heq⟩
    refine ⟨fun t α ↦ deriv (lamTilde α) t,
      fun α ↦ ((hcd α).continuous_deriv le_rfl).continuousOn, fun t htI ν ↦ ?_⟩
    simpa [eulerLagrangeVec_apply, transpose_mulVec_padMultipliers] using congrFun (heq t htI) ν
  · rintro ⟨μ, hμ, heq⟩
    let clamp : ℝ → ℝ := fun s ↦ max t₀ (min t₁ s)
    have hclamp_cont : Continuous clamp :=
      continuous_const.max (continuous_const.min continuous_id)
    have hclamp_mem : ∀ s : ℝ, clamp s ∈ Icc t₀ t₁ := fun s ↦
      ⟨le_max_left _ _, max_le ht (min_le_left _ _)⟩
    have hclamp_eq : ∀ s ∈ Icc t₀ t₁, clamp s = s := fun s hs ↦ by
      simp [clamp, min_eq_right hs.2, max_eq_right hs.1]
    let μext : Fin M → ℝ → ℝ := fun α s ↦ μ (clamp s) α
    have hμext_cont : ∀ α : Fin M, Continuous (μext α) := fun α ↦
      (hμ α).comp_continuous hclamp_cont hclamp_mem
    let lamTilde : Fin M → ℝ → ℝ := fun α t ↦ ∫ s in t₀..t, μext α s
    have hderiv : ∀ (α : Fin M) (t : ℝ), HasDerivAt (lamTilde α) (μext α t) t := fun α t ↦
      intervalIntegral.integral_hasDerivAt_right ((hμext_cont α).intervalIntegrable t₀ t)
        ((hμext_cont α).stronglyMeasurableAtFilter volume (𝓝 t)) (hμext_cont α).continuousAt
    refine ⟨lamTilde, fun α ↦ contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hderiv α t).differentiableAt,
      by simpa [show deriv (lamTilde α) = μext α from funext fun t ↦ (hderiv α t).deriv] using
        hμext_cont α⟩, fun t htI ↦ ?_⟩
    ext ν
    have hd : ∀ α : Fin M, deriv (lamTilde α) t = μ t α := fun α ↦ by
      rw [(hderiv α t).deriv]; change μ (clamp t) α = μ t α; rw [hclamp_eq t htI]
    simpa [eulerLagrangeVec_apply, transpose_mulVec_padMultipliers, hd] using heq t htI ν

private lemma deriv_unitLine (s : ℝ) :
    deriv (fun r ↦ r • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) s =
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  simpa using ((hasDerivAt_id s).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).deriv

private lemma velPartial_quad_kinetic (t : ℝ) (x v : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    velPartial (fun _ xv ↦ (1 / 2 : ℝ) * (xv.2 0 ^ 2 + xv.2 1 ^ 2)) t x v k = v k := by
  have h0 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0 ^ 2)
      ((2 * v 0) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) v := by
    have h := ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
      (x := v)).pow 2
    simpa [pow_one, mul_comm] using h
  have h1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1 ^ 2)
      ((2 * v 1) • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) v := by
    have h := ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
      (x := v)).pow 2
    simpa [pow_one, mul_comm] using h
  have hsum : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (u 0 ^ 2 + u 1 ^ 2))
      ((1 / 2 : ℝ) • ((2 * v 0) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (2 * v 1) • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))) v :=
    (h0.add h1).const_mul (1 / 2 : ℝ)
  rw [velPartial_apply]; dsimp only; rw [hsum.fderiv]
  fin_cases k <;> simp [EuclideanSpace.single]

private lemma eulerLagrange_quad_kinetic_line (t : ℝ) (k : Fin 2) :
    eulerLagrange (fun _ xv ↦ (1 / 2 : ℝ) * (xv.2 0 ^ 2 + xv.2 1 ^ 2))
      (fun s ↦ s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t k = 0 := by
  rw [eulerLagrange_def]; dsimp only
  simp_rw [velPartial_quad_kinetic, deriv_unitLine]
  simp [posPartial_apply]

/-- **Counterexample to unconditioned `\eqref{HH}` (Remark `R1`(3) erratum).** For `N = 2, M = 1`,
`L₀ = (v₀² + v₁²)/2`, linear-in-velocity constraint `L₁ = v₀ = 0`, and auxiliary function
`L₂ = v₁ + x₁`, both `|W₁| = 1` and `|W₂| = 1` are nonzero along `γ(t) = (0, t)`, which satisfies
`\eqref{0210}` (`E L₀ = 0`), yet `(W₁⁻¹ Ω₁)ᵀ ∂_v L₀ = (0, -1) ∉ span{∂_v L₁}` and `\eqref{210}`
has no multiplier solution `dlam`. -/
theorem remark_R1_HH_counterexample :
    let hMN : 1 ≤ 2 := by omega
    let L₀ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ xv ↦ (1 / 2 : ℝ) * (xv.2 0 ^ 2 + xv.2 1 ^ 2)
    let Lfam₁ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i ↦ if i = 0 then (fun _ xv ↦ xv.2 0) else (fun _ xv ↦ xv.2 1 + xv.1 1)
    let Lfam₂ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i ↦ if i = 0 then (fun _ xv ↦ xv.2 0) else L₀
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t • EuclideanSpace.single 1 1
    let W₁ := velocityJacobian Lfam₁ 0 (γ 0) (deriv γ 0)
    let Ω₁ := eulerLagrangeMatrix Lfam₁ γ 0
    let W₂ := velocityJacobian Lfam₂ 0 (γ 0) (deriv γ 0)
    (∀ t : ℝ, Lfam₁ 0 t (γ t, deriv γ t) = 0) ∧
    W₁.det = 1 ∧ W₂.det = 1 ∧
    (∃ dlamTilde : Fin 1 → ℝ, eulerLagrangeVec L₀ γ 0 = W₂ᵀ *ᵥ padMultipliers hMN dlamTilde) ∧
    ¬ ∃ dlam : Fin 1 → ℝ,
      eulerLagrangeVec L₀ γ 0 =
        (W₁⁻¹ * Ω₁)ᵀ *ᵥ velGrad L₀ 0 (γ 0) (deriv γ 0) + W₁ᵀ *ᵥ padMultipliers hMN dlam := by
  intro hMN L₀ Lfam₁ Lfam₂ γ W₁ Ω₁ W₂
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hL1v : ∀ s x v k, velPartial (Lfam₁ 0) s x v k = if k = 0 then 1 else 0 := fun s x v k ↦ by
    simp only [Lfam₁, ↓reduceIte, velPartial_apply, fderiv_coord_proj]
    fin_cases k <;> simp [EuclideanSpace.single]
  have hL2v : ∀ s x v k, velPartial (Lfam₁ 1) s x v k = if k = 1 then 1 else 0 := fun s x v k ↦ by
    simp only [Lfam₁, h10, ↓reduceIte, velPartial_apply, fderiv_coord_proj_add_const]
    fin_cases k <;> simp [EuclideanSpace.single]
  have hvL0 : ∀ k : Fin 2,
      velPartial L₀ 0 (γ 0) (deriv γ 0) k = if k = 1 then 1 else 0 := fun k ↦ by
    change velPartial (fun _ xv ↦ (1 / 2 : ℝ) * (xv.2 0 ^ 2 + xv.2 1 ^ 2)) _ _ _ k = _
    rw [velPartial_quad_kinetic, deriv_unitLine]
    fin_cases k <;> simp [EuclideanSpace.single]
  have hvGrad : velGrad L₀ 0 (γ 0) (deriv γ 0) = ![0, 1] := by
    ext k; rw [velGrad_apply, hvL0]; fin_cases k <;> simp
  have hW₁_eq : W₁ = 1 := by
    ext i j; fin_cases i
    · change velPartial (Lfam₁ 0) 0 (γ 0) (deriv γ 0) j = _; rw [hL1v]; fin_cases j <;> simp
    · change velPartial (Lfam₁ 1) 0 (γ 0) (deriv γ 0) j = _; rw [hL2v]; fin_cases j <;> simp
  have hW₂_eq : W₂ = 1 := by
    ext i j; fin_cases i
    · change velPartial (Lfam₁ 0) 0 (γ 0) (deriv γ 0) j = _; rw [hL1v]; fin_cases j <;> simp
    · change velPartial L₀ 0 (γ 0) (deriv γ 0) j = _; rw [hvL0]; fin_cases j <;> simp
  have hΩ₁_eq : Ω₁ = !![(0 : ℝ), 0; 0, -1] := by
    ext i j; fin_cases i
    · change eulerLagrange (Lfam₁ 0) γ 0 j = _
      rw [eulerLagrange_def]; dsimp only; simp_rw [hL1v]
      simp only [deriv_const, posPartial_apply, Lfam₁, ↓reduceIte]
      fin_cases j <;> simp
    · change eulerLagrange (Lfam₁ 1) γ 0 j = _
      rw [eulerLagrange_def]; dsimp only; simp_rw [hL2v]
      simp only [deriv_const, posPartial_apply, Lfam₁, h10, ↓reduceIte,
        fderiv_const_add_coord_proj]
      fin_cases j <;> simp [EuclideanSpace.single]
  have hEL0 : eulerLagrangeVec L₀ γ 0 = 0 := by ext k; exact eulerLagrange_quad_kinetic_line 0 k
  have hinv1 : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  refine ⟨fun t ↦ by simp [Lfam₁, γ, deriv_unitLine, EuclideanSpace.single],
    by rw [hW₁_eq, Matrix.det_one], by rw [hW₂_eq, Matrix.det_one],
    ⟨0, by rw [hEL0]; ext k; simp [padMultipliers_def, Matrix.mulVec, dotProduct]⟩, ?_⟩
  rintro ⟨dlam, h⟩
  rw [hEL0, hW₁_eq, hinv1, Matrix.one_mul, hΩ₁_eq, hvGrad] at h
  have h1 := congrFun h 1
  simp only [Pi.zero_apply, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.one_apply, padMultipliers_def] at h1
  norm_num at h1

/-- **Counterexample to the printed Remark `R1`(2) formula (spurious `W₂⁻¹` erratum).** For
`N = 2, M = 1`, `L₀ = (v₀² + v₁²)/2`, `L₁ = 2 v₀`, and `L₂ = v₁ + x₀`, along `γ(t) = (0, t)` both
`\eqref{210}` (with `dlam = 1/2`) and `\eqref{0210}` (with `dlam̃ = 0`) hold and
`W₁ = W₂ = diag(2, 1)` is nonsingular, yet the printed formula with the spurious extra `W₂⁻¹`
evaluates to `(1/4, 0) ≠ (0, 0) = pad dlam̃`. -/
theorem remark_R1_printed_formula_counterexample :
    let hMN : 1 ≤ 2 := by omega
    let L₀ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ xv ↦ (1 / 2 : ℝ) * (xv.2 0 ^ 2 + xv.2 1 ^ 2)
    let Lfam₁ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i ↦ if i = 0 then (fun _ xv ↦ 2 * xv.2 0) else (fun _ xv ↦ xv.2 1 + xv.1 0)
    let Lfam₂ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i ↦ if i = 0 then (fun _ xv ↦ 2 * xv.2 0) else L₀
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t • EuclideanSpace.single 1 1
    let W₁ := velocityJacobian Lfam₁ 0 (γ 0) (deriv γ 0)
    let Ω₁ := eulerLagrangeMatrix Lfam₁ γ 0
    let W₂ := velocityJacobian Lfam₂ 0 (γ 0) (deriv γ 0)
    let dlam : Fin 1 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let dlamTilde : Fin 1 → ℝ := 0
    (∀ t : ℝ, Lfam₁ 0 t (γ t, deriv γ t) = 0) ∧
    W₁.det = 2 ∧ W₂.det = 2 ∧
    eulerLagrangeVec L₀ γ 0 =
      (W₁⁻¹ * Ω₁)ᵀ *ᵥ velGrad L₀ 0 (γ 0) (deriv γ 0) + W₁ᵀ *ᵥ padMultipliers hMN dlam ∧
    eulerLagrangeVec L₀ γ 0 = W₂ᵀ *ᵥ padMultipliers hMN dlamTilde ∧
    padMultipliers hMN dlamTilde ≠
      (W₂⁻¹)ᵀ *ᵥ
        (W₁ᵀ *ᵥ padMultipliers hMN dlam +
          W₂⁻¹ *ᵥ (Ω₁ᵀ *ᵥ ((W₁⁻¹)ᵀ *ᵥ velGrad L₀ 0 (γ 0) (deriv γ 0)))) := by
  intro hMN L₀ Lfam₁ Lfam₂ γ W₁ Ω₁ W₂ dlam dlamTilde
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hD2 : ∀ (v : EuclideanSpace ℝ (Fin 2)),
      fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) * u 0) v =
        (2 : ℝ) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := fun v ↦
    ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.const_mul
      2).fderiv
  have hL1v : ∀ s x v k, velPartial (Lfam₁ 0) s x v k = if k = 0 then 2 else 0 := fun s x v k ↦ by
    simp only [Lfam₁, ↓reduceIte, velPartial_apply, hD2]
    fin_cases k <;> simp [EuclideanSpace.single]
  have hL2v : ∀ s x v k, velPartial (Lfam₁ 1) s x v k = if k = 1 then 1 else 0 := fun s x v k ↦ by
    simp only [Lfam₁, h10, ↓reduceIte, velPartial_apply, fderiv_coord_proj_add_const]
    fin_cases k <;> simp [EuclideanSpace.single]
  have hvL0 : ∀ k : Fin 2,
      velPartial L₀ 0 (γ 0) (deriv γ 0) k = if k = 1 then 1 else 0 := fun k ↦ by
    change velPartial (fun _ xv ↦ (1 / 2 : ℝ) * (xv.2 0 ^ 2 + xv.2 1 ^ 2)) _ _ _ k = _
    rw [velPartial_quad_kinetic, deriv_unitLine]
    fin_cases k <;> simp [EuclideanSpace.single]
  have hvGrad : velGrad L₀ 0 (γ 0) (deriv γ 0) = ![0, 1] := by
    ext k; rw [velGrad_apply, hvL0]; fin_cases k <;> simp
  have hW₁_eq : W₁ = !![(2 : ℝ), 0; 0, 1] := by
    ext i j; fin_cases i
    · change velPartial (Lfam₁ 0) 0 (γ 0) (deriv γ 0) j = _; rw [hL1v]; fin_cases j <;> simp
    · change velPartial (Lfam₁ 1) 0 (γ 0) (deriv γ 0) j = _; rw [hL2v]; fin_cases j <;> simp
  have hW₂_eq : W₂ = !![(2 : ℝ), 0; 0, 1] := by
    ext i j; fin_cases i
    · change velPartial (Lfam₁ 0) 0 (γ 0) (deriv γ 0) j = _; rw [hL1v]; fin_cases j <;> simp
    · change velPartial L₀ 0 (γ 0) (deriv γ 0) j = _; rw [hvL0]; fin_cases j <;> simp
  have hdet : (!![(2 : ℝ), 0; 0, 1]).det = 2 := by rw [Matrix.det_fin_two]; norm_num
  have hinv_diag : (!![(2 : ℝ), 0; 0, 1])⁻¹ = !![(1 / 2 : ℝ), 0; 0, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hΩ₁_eq : Ω₁ = !![(0 : ℝ), 0; -1, 0] := by
    ext i j; fin_cases i
    · change eulerLagrange (Lfam₁ 0) γ 0 j = _
      rw [eulerLagrange_def]; dsimp only; simp_rw [hL1v]
      simp only [deriv_const, posPartial_apply, Lfam₁, ↓reduceIte]
      fin_cases j <;> simp
    · change eulerLagrange (Lfam₁ 1) γ 0 j = _
      rw [eulerLagrange_def]; dsimp only; simp_rw [hL2v]
      simp only [deriv_const, posPartial_apply, Lfam₁, h10, ↓reduceIte,
        fderiv_const_add_coord_proj]
      fin_cases j <;> simp [EuclideanSpace.single]
  have hEL0 : eulerLagrangeVec L₀ γ 0 = 0 := by ext k; exact eulerLagrange_quad_kinetic_line 0 k
  refine ⟨fun t ↦ by simp [Lfam₁, γ, deriv_unitLine, EuclideanSpace.single],
    by rw [hW₁_eq, hdet], by rw [hW₂_eq, hdet], ?_,
    by rw [hEL0]; ext k; simp [dlamTilde, padMultipliers_def, Matrix.mulVec, dotProduct], ?_⟩
  · rw [hEL0, hW₁_eq, hinv_diag, hΩ₁_eq, hvGrad]
    ext k; fin_cases k <;>
      simp [dlam, Matrix.mulVec, dotProduct, padMultipliers_def]
  · intro heq
    rw [hW₁_eq, hW₂_eq, hinv_diag, hΩ₁_eq, hvGrad] at heq
    have hs1 : !![(1 / 2 : ℝ), 0; 0, 1]ᵀ *ᵥ ![(0 : ℝ), 1] = ![0, 1] := by
      ext k; fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hs2 : !![(0 : ℝ), 0; -1, 0]ᵀ *ᵥ ![(0 : ℝ), 1] = ![-1, 0] := by
      ext k; fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hs3 : !![(1 / 2 : ℝ), 0; 0, 1] *ᵥ ![(-1 : ℝ), 0] = ![-(1 / 2), 0] := by
      ext k; fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hs4 : !![(2 : ℝ), 0; 0, 1]ᵀ *ᵥ padMultipliers hMN dlam = ![1, 0] := by
      ext k; fin_cases k <;> simp [dlam, Matrix.mulVec, dotProduct, padMultipliers_def]
    rw [hs1, hs2, hs3, hs4] at heq
    have h0 := congrFun heq 0
    simp [dlamTilde, Matrix.mulVec, dotProduct, Fin.sum_univ_two, padMultipliers_def] at h0
    norm_num at h0

/-! ### 5. Section 6: Classical Vakonomic Specialization (`\eqref{K1}`) -/

/-- **Section 6 (classical vakonomic specialization, Eq. `\eqref{K1}`).** Setting `A = 0` and
`lam0 = 0` reduces `D_ν L = 0` to `E_ν L₀ = ∑_{α < M} (λ_α E_ν L_α + λ̇_α ∂L_α/∂v_ν)`. -/
theorem vakonomic_specialization_eq (hMN : M ≤ N)
    (hγ : ContDiffAt ℝ 2 γ t)
    (hL₀ : ContDiffAt ℝ 2 (uncurry L₀) (t, (γ t, deriv γ t)))
    (hLfam : ∀ j : Fin N, ContDiffAt ℝ 2 (uncurry (Lfam j)) (t, (γ t, deriv γ t)))
    (hlam : ∀ α : Fin M, ContDiffAt ℝ 2 (lam α) t) (ν : Fin N) :
    modifiedEulerLagrange (fun _ ↦ 0) (extendedLagrangian hMN L₀ Lfam lam 0) γ t ν = 0 ↔
      eulerLagrange L₀ γ t ν =
        ∑ α : Fin M,
          (lam α t * eulerLagrange (Lfam (Fin.castLE hMN α)) γ t ν +
            deriv (lam α) t * velPartial (Lfam (Fin.castLE hMN α)) t (γ t) (deriv γ t) ν) := by
  rw [modifiedEulerLagrange_extendedLagrangian_eq_zero_iff hMN (fun _ ↦ 0) 0 hγ hL₀ hLfam hlam ν]
  simp

/-- **Section 6 (variational characterization of classical vakonomic mechanics).** Under zero
transpositional defect (`δv = d(δx)/dt`) and `lam0 = 0`, Theorem `A` is equivalent to the
classical vakonomic equations `\eqref{K1}` together with `L_α = 0` on `[t₀, t₁]`. -/
theorem vakonomic_variational_iff (hMN : M ≤ N) (ht : t₀ < t₁)
    (hγ : ∀ t ∈ Icc t₀ t₁, ContDiffAt ℝ 2 γ t)
    (hL₀ : ∀ t ∈ Icc t₀ t₁, ContDiffAt ℝ 2 (uncurry L₀) (t, (γ t, deriv γ t)))
    (hLfam : ∀ j : Fin N, ∀ t ∈ Icc t₀ t₁,
      ContDiffAt ℝ 2 (uncurry (Lfam j)) (t, (γ t, deriv γ t)))
    (hlam : ∀ α : Fin M, ∀ t ∈ Icc t₀ t₁, ContDiffAt ℝ 2 (lam α) t) :
    (∀ (δx : ℝ → EuclideanSpace ℝ (Fin N)) (δlam : Fin M → ℝ → ℝ),
      ContDiff ℝ 2 δx → (∀ α : Fin M, ContinuousOn (δlam α) (Icc t₀ t₁)) →
      δx t₀ = 0 → δx t₁ = 0 →
      ∫ t in t₀..t₁, extendedLagrangianVariation hMN L₀ Lfam lam 0 γ δx (deriv δx) δlam t = 0) ↔
    (∀ t ∈ Icc t₀ t₁,
      (∀ ν : Fin N,
        eulerLagrange L₀ γ t ν =
          ∑ α : Fin M,
            (lam α t * eulerLagrange (Lfam (Fin.castLE hMN α)) γ t ν +
              deriv (lam α) t * velPartial (Lfam (Fin.castLE hMN α)) t (γ t) (deriv γ t) ν)) ∧
      (∀ α : Fin M, Lfam (Fin.castLE hMN α) t (γ t, deriv γ t) = 0)) := by
  have hA := theorem_A hMN (A := fun _ ↦ 0) (0 : Fin N → ℝ) ht
    (fun _ _ ↦ continuousOn_const) hγ hL₀ hLfam hlam
  have hrel0 : ∀ (δx δv : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ),
      SatisfiesTranspositionalRel (fun _ ↦ 0) δx δv t ↔ δv t = deriv δx t := fun δx δv t ↦ by
    rw [satisfiesTranspositionalRel_iff]
    simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, sub_eq_zero]
    exact ⟨fun h ↦ by ext j; exact h j, fun h j ↦ congrFun (congrArg WithLp.ofLp h) j⟩
  have hlhs :
      (∀ (δx : ℝ → EuclideanSpace ℝ (Fin N)) (δlam : Fin M → ℝ → ℝ),
        ContDiff ℝ 2 δx → (∀ α : Fin M, ContinuousOn (δlam α) (Icc t₀ t₁)) →
        δx t₀ = 0 → δx t₁ = 0 →
        ∫ t in t₀..t₁,
          extendedLagrangianVariation hMN L₀ Lfam lam 0 γ δx (deriv δx) δlam t = 0) ↔
      (∀ (δx δv : ℝ → EuclideanSpace ℝ (Fin N)) (δlam : Fin M → ℝ → ℝ),
        ContDiff ℝ 2 δx → ContinuousOn δv (Icc t₀ t₁) →
        (∀ α : Fin M, ContinuousOn (δlam α) (Icc t₀ t₁)) →
        δx t₀ = 0 → δx t₁ = 0 →
        (∀ t ∈ Icc t₀ t₁, SatisfiesTranspositionalRel (fun _ ↦ 0) δx δv t) →
        ∫ t in t₀..t₁, extendedLagrangianVariation hMN L₀ Lfam lam 0 γ δx δv δlam t = 0) := by
    refine ⟨fun h δx δv δlam hδx _ hδlam h0 h1 hrel ↦ ?_,
      fun h δx δlam hδx hδlam h0 h1 ↦ h δx (deriv δx) δlam hδx
        (hδx.continuous_deriv one_le_two).continuousOn hδlam h0 h1
        (fun t _ ↦ (hrel0 δx (deriv δx) t).mpr rfl)⟩
    have hcongr : ∫ t in t₀..t₁,
        extendedLagrangianVariation hMN L₀ Lfam lam 0 γ δx δv δlam t =
      ∫ t in t₀..t₁,
        extendedLagrangianVariation hMN L₀ Lfam lam 0 γ δx (deriv δx) δlam t :=
      intervalIntegral.integral_congr fun t htI ↦ by
        have htIcc : t ∈ Icc t₀ t₁ := (uIcc_of_le ht.le) ▸ htI
        simp [extendedLagrangianVariation_def, lagrangianVariation_def,
          (hrel0 δx δv t).mp (hrel t htIcc)]
    rw [hcongr]; exact h δx δlam hδx hδlam h0 h1
  rw [hlhs, hA]
  constructor <;> intro h t htI
  · exact ⟨fun ν ↦ (vakonomic_specialization_eq hMN (hγ t htI) (hL₀ t htI)
      (fun j ↦ hLfam j t htI) (fun α ↦ hlam α t htI) ν).mp ((h t htI).1 ν), (h t htI).2⟩
  · exact ⟨fun ν ↦ (vakonomic_specialization_eq hMN (hγ t htI) (hL₀ t htI)
      (fun j ↦ hLfam j t htI) (fun α ↦ hlam α t htI) ν).mpr ((h t htI).1 ν), (h t htI).2⟩

/-! ### 6. Section 7.1: Unconstrained Lagrangian Specialization (`M = 0`) -/

/-- The `j`-th coordinate velocity Lagrangian `L_j(t, x, v) = v_j = dx_j/dt`. -/
def coordVelLagrangian (j : Fin N) :
    ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ :=
  fun _ xv ↦ xv.2 j

/-- Definitional formula for `coordVelLagrangian`. -/
theorem coordVelLagrangian_def (j : Fin N) :
    coordVelLagrangian j = fun _ xv ↦ xv.2 j := by
  rfl

/-- Evaluation of `coordVelLagrangian`. -/
@[simp, grind =]
theorem coordVelLagrangian_apply (j : Fin N) (t : ℝ)
    (xv : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :
    coordVelLagrangian j t xv = xv.2 j := by
  rfl

/-- Each coordinate velocity Lagrangian `v_j` equals the total time derivative `d(x_j)/dt`. -/
theorem coordVelLagrangian_eq_totalTimeDeriv (j : Fin N) :
    coordVelLagrangian j = totalTimeDeriv (fun _ (x : EuclideanSpace ℝ (Fin N)) ↦ x j) := by
  ext t ⟨x, v⟩
  simp [coordVelLagrangian_apply, totalTimeDeriv_def, partialDeriv_apply,
    fderiv_coord_proj, EuclideanSpace.single]

/-- For `L_j = v_j`, the velocity Jacobian `W₁` is the identity matrix `1`. -/
theorem velocityJacobian_coordVelLagrangian (t : ℝ) (x v : EuclideanSpace ℝ (Fin N)) :
    velocityJacobian (coordVelLagrangian (N := N)) t x v = 1 := by
  ext i j
  rw [velocityJacobian_apply, coordVelLagrangian_eq_totalTimeDeriv, velPartial_totalTimeDeriv,
    partialDeriv_apply, fderiv_coord_proj]
  simp [EuclideanSpace.single, Matrix.one_apply]

/-- For `L_j = v_j`, the Euler--Lagrange matrix `Ω₁` vanishes identically along any differentiable
curve `γ`. -/
theorem eulerLagrangeMatrix_coordVelLagrangian (hγ : DifferentiableAt ℝ γ t) :
    eulerLagrangeMatrix (coordVelLagrangian (N := N)) γ t = 0 := by
  ext i j
  rw [eulerLagrangeMatrix_apply, coordVelLagrangian_eq_totalTimeDeriv]
  have hcd : ContDiffAt ℝ 2
      (uncurry fun _ (x : EuclideanSpace ℝ (Fin N)) ↦ x i) (t, γ t) :=
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff.comp
      contDiff_snd).contDiffAt
  exact eulerLagrange_totalTimeDeriv_eq_zero hγ hcd j

/-- For an unconstrained system (`M = 0`) with `L_j = v_j`, `L = L₀ - ∑_j λ⁰_j v_j ≃ L₀`. -/
theorem extendedLagrangian_unconstrained_lagrangianEquiv
    (L₀ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (lam : Fin 0 → ℝ → ℝ) (lam0 : Fin N → ℝ) :
    LagrangianEquiv
      (extendedLagrangian (Nat.zero_le N) L₀ coordVelLagrangian lam lam0) L₀ := by
  have heq0 : extendedLagrangian (Nat.zero_le N) L₀ coordVelLagrangian lam 0 = L₀ := by
    ext t xv; simp [extendedLagrangian_def]
  conv_rhs => rw [← heq0]
  refine extendedLagrangian_lagrangianEquiv_classical (Nat.zero_le N) L₀ coordVelLagrangian
    lam lam0 fun j _ ↦ Or.inr ⟨fun _ x ↦ x j, ?_, coordVelLagrangian_eq_totalTimeDeriv j⟩
  change ContDiff ℝ 2 ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) ∘ Prod.snd)
  exact (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff.comp contDiff_snd

/-- **Section 7.1 (unconstrained Lagrangian specialization).** For `M = 0` and `L_j = v_j`,
Theorem `A1` yields `|W₁| = 1`, `Ω₁ = 0`, `A = 0`, the unconstrained Euler--Lagrange equations
`E_ν L₀ = 0`, and zero transpositional defect `δv = d(δx)/dt` (`\eqref{1313}`). -/
theorem mvm_unconstrained_lagrangian_specialization
    (lam : Fin 0 → ℝ → ℝ) (hγ : ContDiffAt ℝ 2 γ t)
    (hWA : velocityJacobian coordVelLagrangian t (γ t) (deriv γ t) * A t =
      eulerLagrangeMatrix coordVelLagrangian γ t) :
    (velocityJacobian (coordVelLagrangian (N := N)) t (γ t) (deriv γ t)).det = 1 ∧
    eulerLagrangeMatrix (coordVelLagrangian (N := N)) γ t = 0 ∧
    A t = 0 ∧
    ((∀ ν : Fin N,
        modifiedEulerLagrange A L₀ γ t ν =
          ∑ α : Fin 0, deriv (lam α) t *
            velPartial (coordVelLagrangian (Fin.castLE (Nat.zero_le N) α)) t
              (γ t) (deriv γ t) ν) ↔
      ∀ ν : Fin N, eulerLagrange L₀ γ t ν = 0) ∧
    (∀ δx δv : ℝ → EuclideanSpace ℝ (Fin N),
      SatisfiesTranspositionalRel A δx δv t ↔ transpositionalDefect δx δv t = 0) := by
  have hW : velocityJacobian (coordVelLagrangian (N := N)) t (γ t) (deriv γ t) = 1 :=
    velocityJacobian_coordVelLagrangian t (γ t) (deriv γ t)
  have hΩ : eulerLagrangeMatrix (coordVelLagrangian (N := N)) γ t = 0 :=
    eulerLagrangeMatrix_coordVelLagrangian (hγ.differentiableAt two_ne_zero)
  have hWdet :
      IsUnit (velocityJacobian (coordVelLagrangian (N := N)) t (γ t) (deriv γ t)).det := by
    rw [hW, Matrix.det_one]; exact isUnit_one
  have hA1 := theorem_A1 (Nat.zero_le N) (L₀ := L₀) lam 0 hWdet hWA
  have hA0 : A t = 0 := by simpa [hW, hΩ] using hA1.1
  refine ⟨by rw [hW, Matrix.det_one], hΩ, hA0, by simp [modifiedEulerLagrange_def, hA0],
    fun δx δv ↦ ?_⟩
  simp only [satisfiesTranspositionalRel_def, hA0, Matrix.zero_mulVec, Pi.zero_apply]
  exact ⟨fun h ↦ by ext j; exact h j, fun h j ↦ by rw [h]; rfl⟩

end Papers.arxiv_1402_5827
