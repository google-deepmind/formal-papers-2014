module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy E. Kozdon, Lucas C. Wilcox, "Stable
   Coupling of Nonconforming, High-Order Finite Difference Methods", arXiv:1410.5746v3,
   https://arxiv.org/abs/1410.5746v3, DOI: https://doi.org/10.1137/15M1022823. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1410_5746.CurvilinearSBPDiscretization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Single-Block Curvilinear SBP-SAT Energy Stability and Exterior/Conforming Interfaces

Formalization of the single-block energy estimates, edge dissipation decomposition, exterior
boundary treatment, and conforming interface coupling from Section 3 (Sections 3.1--3.2) and
Appendix A of Jeremy E. Kozdon and Lucas C. Wilcox, *Stable Coupling of Nonconforming, High-Order
Finite Difference Methods* (`arXiv:1410.5746v3`):

1. **Single-block energy, multiblock stability, and single-block edge dissipation**
   (Section 3, lines 804--863, and Appendix A, lines 2402--2512): single-block discrete energy
   `sbpBlockEnergy` (Eq. (3.20)) with non-negativity and strict positivity, multiblock energy
   `totalBlockEnergy` and `IsEnergyStable` (Definition 3.1), general symmetric-weight edge
   dissipation `weightedEdgeDissipation` and diagonal SBP specialization `sbpEdgeDissipation`
   (Eq. (3.24)), the single-block energy rate decomposition in both instantaneous algebraic form
   (`sbpBlockEnergyRate_eq_sum_edgeDissipation`) and time-derivative form
   (`hasDerivAt_sbpBlockEnergy`, Lemma 3.2, Eqs. (3.23)--(3.24)), and concrete $2 \times 2$
   counterexamples (`erratum1_transposedNormal_dissipation_ne` and
   `erratum2_duplicateLambda_dissipation_ne`) demonstrating why the two typographical discrepancies
   fail the dissipation identity.
2. **Exterior boundary and conforming interface dissipation** (Sections 3.1--3.2,
   lines 864--1007): acoustic impedance `acousticImpedance`, zero-pressure exterior fluxes
   `exteriorFluxP`, `exteriorFluxV` (Eq. (3.25)) with non-positive edge dissipation (Lemma 3.3,
   Eq. (3.26)) and single-block exterior stability, and conforming interface fluxes
   `conformingFluxP`, `conformingFluxV` (Eqs. (3.29)--(3.30)) with general symmetric-weight
   interface dissipation identities (`weightedEdgeDissipation_conforming_minus`,
   `weightedEdgeDissipation_conforming_add`, `weightedEdgeDissipation_conforming_add_nonpos`) and
   diagonal SBP specializations (Lemma 3.4, Eq. (3.31)).

## Main declarations

- `Papers.arxiv_1410_5746`: `sbpBlockEnergy`, `totalBlockEnergy`, `IsEnergyStable`,
  `weightedEdgeDissipation`, `sbpEdgeDissipation`, `sbpBlockEnergyRate`,
  `sbpBlockEnergyRate_eq_sum_edgeDissipation`, `hasDerivAt_sbpBlockEnergy`,
  `erratum1_transposedNormal_dissipation_ne`, `erratum2_duplicateLambda_dissipation_ne`
- `Papers.arxiv_1410_5746`: `acousticImpedance`, `exteriorFluxP`, `exteriorFluxV`,
  `sbpEdgeDissipation_exterior`, `sbpEdgeDissipation_exterior_nonpos`,
  `hasDerivAt_sbpBlockEnergy_exterior_nonpos`, `conformingFluxP`, `conformingFluxV`,
  `weightedEdgeDissipation_conforming_minus`, `weightedEdgeDissipation_conforming_add`,
  `weightedEdgeDissipation_conforming_add_nonpos`, `sbpEdgeDissipation_conforming_add`,
  `sbpEdgeDissipation_conforming_add_nonpos`

## Source correspondence

- `sbp_projection.tex` (`arXiv:1410.5746v3`):
  - Section 3 (Eq. (3.20), Definition 3.1, Lemma 3.2, Eqs. (3.23)--(3.24), lines 808--850) &
    Appendix A (Eqs. (A.1)--(A.6), lines 2402--2512): `sbpBlockEnergy`, `totalBlockEnergy`,
    `IsEnergyStable`, `weightedEdgeDissipation`, `sbpEdgeDissipation`, `sbpBlockEnergyRate`,
    `sbpBlockEnergyRate_eq_sum_edgeDissipation`, `hasDerivAt_sbpBlockEnergy`.
  - Section 3.1 (Eq. (3.25), Lemma 3.3, Eq. (3.26), lines 864--907): `acousticImpedance`,
    `exteriorFluxP`, `exteriorFluxV`, `weightedEdgeDissipation_exterior`,
    `sbpEdgeDissipation_exterior`, `sbpEdgeDissipation_exterior_nonpos`,
    `hasDerivAt_sbpBlockEnergy_exterior_nonpos`.
  - Section 3.2 (Eqs. (3.29)--(3.30), Lemma 3.4, Eq. (3.31), Eqs. (3.34)--(3.35),
    lines 909--1007): `conformingFluxP`, `conformingFluxV`,
    `weightedEdgeDissipation_conforming_minus`, `weightedEdgeDissipation_conforming_add`,
    `weightedEdgeDissipation_conforming_add_nonpos`, `sbpEdgeDissipation_conforming_add`,
    `sbpEdgeDissipation_conforming_add_nonpos`.

## Formalization Notes

Two typographical discrepancies in Section 3 and Appendix A of `sbp_projection.tex`
(`arXiv:1410.5746v3`) are witnessed here on the non-degenerate $2 \times 2$ trapezoidal SBP block
`refTrapWeights`, `refTrapDiff` (`CurvilinearSBPDiscretization`):

1. **Transposed coordinate subscripts in outward normal formulas** (Eq. (3.8), lines 633--634,
   and Appendix A, Eq. (A.3), lines 2457--2460): theorem
   `erratum1_transposedNormal_dissipation_ne` shows on $[-1, 1]^2$ with the identity map that the
   literal transposed formula $n_1 = \pm (J / S_J) \partial \xi_i / \partial x_2$,
   $n_2 = \pm (J / S_J) \partial \xi_i / \partial x_1$ fails Eq. (3.23) (Lemma 3.2).
2. **Duplicate factor of $\lambda$ in the pressure edge penalty** (Eq. (3.19), lines 787--789):
   theorem `erratum2_duplicateLambda_dissipation_ne` verifies on $[-1, 1]^2$ with $\lambda = 2$
   and upwind exterior fluxes that retaining the extra $\lambda$ factor inside $\mathcal{F}_p^K$
   breaks Eq. (3.23) (Lemma 3.2).
-/

@[expose] public section

namespace Papers.arxiv_1410_5746

open NumericalAnalysis.SummationByParts
open scoped Kronecker Matrix

/-! ### 1. Single-Block Energy, Multiblock Stability, and Edge Dissipation -/

section SingleBlockEnergyAndDissipation

/-- Discrete acoustic energy
$E = \frac{\rho}{2} \mathbf{v}_1^T \mathbf{J} \mathbf{H} \mathbf{v}_1 +
\frac{\rho}{2} \mathbf{v}_2^T \mathbf{J} \mathbf{H} \mathbf{v}_2 +
\frac{1}{2 \lambda} \mathbf{p}^T \mathbf{J} \mathbf{H} \mathbf{p}$ in a single 2D SBP block. -/
noncomputable def sbpBlockEnergy {n₁ n₂ : ℕ} (ρ lam : ℝ) (J : Fin n₁ × Fin n₂ → ℝ)
    (h₁ : Fin n₁ → ℝ) (h₂ : Fin n₂ → ℝ) (v₁ v₂ p : Fin n₁ × Fin n₂ → ℝ) : ℝ :=
  (ρ / 2) * (v₁ ⬝ᵥ ((Matrix.diagonal J * sbpNorm2D h₁ h₂) *ᵥ v₁)) +
    (ρ / 2) * (v₂ ⬝ᵥ ((Matrix.diagonal J * sbpNorm2D h₁ h₂) *ᵥ v₂)) +
    (1 / (2 * lam)) * (p ⬝ᵥ ((Matrix.diagonal J * sbpNorm2D h₁ h₂) *ᵥ p))

theorem sbpBlockEnergy_def {n₁ n₂ : ℕ} (ρ lam : ℝ) (J : Fin n₁ × Fin n₂ → ℝ)
    (h₁ : Fin n₁ → ℝ) (h₂ : Fin n₂ → ℝ) (v₁ v₂ p : Fin n₁ × Fin n₂ → ℝ) :
    sbpBlockEnergy ρ lam J h₁ h₂ v₁ v₂ p =
      (ρ / 2) * (v₁ ⬝ᵥ ((Matrix.diagonal J * sbpNorm2D h₁ h₂) *ᵥ v₁)) +
        (ρ / 2) * (v₂ ⬝ᵥ ((Matrix.diagonal J * sbpNorm2D h₁ h₂) *ᵥ v₂)) +
        (1 / (2 * lam)) * (p ⬝ᵥ ((Matrix.diagonal J * sbpNorm2D h₁ h₂) *ᵥ p)) := rfl

private theorem dotProduct_diag_sbpNorm2D_self {n₁ n₂ : ℕ} (J : Fin n₁ × Fin n₂ → ℝ)
    (h₁ : Fin n₁ → ℝ) (h₂ : Fin n₂ → ℝ) (u : Fin n₁ × Fin n₂ → ℝ) :
    u ⬝ᵥ ((Matrix.diagonal J * sbpNorm2D h₁ h₂) *ᵥ u) =
      ∑ q : Fin n₁ × Fin n₂, J q * h₁ q.1 * h₂ q.2 * u q ^ 2 := by
  rw [sbpNorm2D_eq_diagonal, Matrix.diagonal_mul_diagonal]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  ring

/-- Non-negativity of `sbpBlockEnergy` when $\rho, \lambda \ge 0$ and the Jacobian and quadrature
weights are non-negative. -/
theorem sbpBlockEnergy_nonneg {n₁ n₂ : ℕ} {ρ lam : ℝ} {J : Fin n₁ × Fin n₂ → ℝ}
    {h₁ : Fin n₁ → ℝ} {h₂ : Fin n₂ → ℝ} (hρ : 0 ≤ ρ) (hlam : 0 ≤ lam)
    (hJ : ∀ q, 0 ≤ J q) (hh₁ : ∀ i, 0 ≤ h₁ i) (hh₂ : ∀ j, 0 ≤ h₂ j)
    (v₁ v₂ p : Fin n₁ × Fin n₂ → ℝ) :
    0 ≤ sbpBlockEnergy ρ lam J h₁ h₂ v₁ v₂ p := by
  rw [sbpBlockEnergy_def, dotProduct_diag_sbpNorm2D_self, dotProduct_diag_sbpNorm2D_self,
    dotProduct_diag_sbpNorm2D_self]
  have hterm (u : Fin n₁ × Fin n₂ → ℝ) :
      0 ≤ ∑ q : Fin n₁ × Fin n₂, J q * h₁ q.1 * h₂ q.2 * u q ^ 2 :=
    Finset.sum_nonneg fun q _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (hJ q) (hh₁ q.1)) (hh₂ q.2)) (sq_nonneg (u q))
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact mul_nonneg (div_nonneg hρ zero_le_two) (hterm v₁)
  · exact mul_nonneg (div_nonneg hρ zero_le_two) (hterm v₂)
  · exact mul_nonneg (div_nonneg zero_le_one (mul_nonneg zero_le_two hlam)) (hterm p)

/-- Strict positivity of `sbpBlockEnergy` whenever $\rho > 0$, $\lambda > 0$, $J_q > 0$,
$h_{1,i} > 0$, $h_{2,j} > 0$, and at least one state vector $(v_1, v_2, p)$ is nonzero. -/
theorem sbpBlockEnergy_pos {n₁ n₂ : ℕ} {ρ lam : ℝ} {J : Fin n₁ × Fin n₂ → ℝ}
    {h₁ : Fin n₁ → ℝ} {h₂ : Fin n₂ → ℝ} (hρ : 0 < ρ) (hlam : 0 < lam)
    (hJ : ∀ q, 0 < J q) (hh₁ : ∀ i, 0 < h₁ i) (hh₂ : ∀ j, 0 < h₂ j)
    {v₁ v₂ p : Fin n₁ × Fin n₂ → ℝ} (hne : v₁ ≠ 0 ∨ v₂ ≠ 0 ∨ p ≠ 0) :
    0 < sbpBlockEnergy ρ lam J h₁ h₂ v₁ v₂ p := by
  by_contra hle
  push Not at hle
  have hge := sbpBlockEnergy_nonneg hρ.le hlam.le (fun q ↦ (hJ q).le) (fun i ↦ (hh₁ i).le)
    (fun j ↦ (hh₂ j).le) v₁ v₂ p
  have heq : sbpBlockEnergy ρ lam J h₁ h₂ v₁ v₂ p = 0 := le_antisymm hle hge
  rw [sbpBlockEnergy_def, dotProduct_diag_sbpNorm2D_self, dotProduct_diag_sbpNorm2D_self,
    dotProduct_diag_sbpNorm2D_self] at heq
  have hterm_nonneg (u : Fin n₁ × Fin n₂ → ℝ) :
      0 ≤ ∑ q : Fin n₁ × Fin n₂, J q * h₁ q.1 * h₂ q.2 * u q ^ 2 :=
    Finset.sum_nonneg fun q _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (hJ q).le (hh₁ q.1).le) (hh₂ q.2).le) (sq_nonneg (u q))
  have hc1 : 0 < ρ / 2 := div_pos hρ zero_lt_two
  have hc2 : 0 < 1 / (2 * lam) := div_pos zero_lt_one (mul_pos zero_lt_two hlam)
  have hsum_zero {u : Fin n₁ × Fin n₂ → ℝ}
      (hz : (∑ q : Fin n₁ × Fin n₂, J q * h₁ q.1 * h₂ q.2 * u q ^ 2) = 0) : u = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun q _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (hJ q).le (hh₁ q.1).le) (hh₂ q.2).le) (sq_nonneg (u q)))]
      at hz
    ext q
    have hq := hz q (Finset.mem_univ q)
    have hw : J q * h₁ q.1 * h₂ q.2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hJ q).ne' (hh₁ q.1).ne') (hh₂ q.2).ne'
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hq).resolve_left hw)
  have hv₁0 : v₁ = 0 := hsum_zero (by nlinarith [hterm_nonneg v₁, hterm_nonneg v₂, hterm_nonneg p])
  have hv₂0 : v₂ = 0 := hsum_zero (by nlinarith [hterm_nonneg v₁, hterm_nonneg v₂, hterm_nonneg p])
  have hp0 : p = 0 := hsum_zero (by nlinarith [hterm_nonneg v₁, hterm_nonneg v₂, hterm_nonneg p])
  rcases hne with h | h | h
  · exact h hv₁0
  · exact h hv₂0
  · exact h hp0

/-- Total multiblock discrete energy $\mathcal{E} = \sum_b E_b$ across a finite family of blocks. -/
def totalBlockEnergy {B : Type*} [Fintype B] (E : B → ℝ) : ℝ :=
  ∑ b : B, E b

theorem totalBlockEnergy_def {B : Type*} [Fintype B] (E : B → ℝ) :
    totalBlockEnergy E = ∑ b : B, E b := rfl

/-- Energy stability predicate asserting that the time derivative of total discrete energy is
non-positive: $d\mathcal{E}/dt \le 0$. -/
def IsEnergyStable (dEdt : ℝ) : Prop :=
  dEdt ≤ 0

theorem isEnergyStable_def (dEdt : ℝ) : IsEnergyStable dEdt = (dEdt ≤ 0) := rfl

@[simp, grind =]
theorem isEnergyStable_iff (dEdt : ℝ) : IsEnergyStable dEdt ↔ dEdt ≤ 0 := Iff.rfl

/-- Global multiblock energy stability holds whenever each interface/boundary contribution is
individually energy stable. -/
theorem isEnergyStable_sum {ι : Type*} [Fintype ι] {D : ι → ℝ}
    (hD : ∀ i, IsEnergyStable (D i)) : IsEnergyStable (∑ i : ι, D i) :=
  Finset.sum_nonpos fun i _ ↦ hD i

/-- General weighted edge dissipation rate
$\mathcal{D}_W(v, p, v^*, p^*) = -v^T W p^* + v^T W p - (v^*)^T W p$ for a weight matrix
$W \in \mathbb{R}^{m \times m}$. -/
def weightedEdgeDissipation {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (v p vStar pStar : Fin m → ℝ) : ℝ :=
  -(v ⬝ᵥ (W *ᵥ pStar)) + v ⬝ᵥ (W *ᵥ p) - vStar ⬝ᵥ (W *ᵥ p)

theorem weightedEdgeDissipation_def {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (v p vStar pStar : Fin m → ℝ) :
    weightedEdgeDissipation W v p vStar pStar =
      -(v ⬝ᵥ (W *ᵥ pStar)) + v ⬝ᵥ (W *ᵥ p) - vStar ⬝ᵥ (W *ᵥ p) := rfl

@[simp, grind =]
theorem weightedEdgeDissipation_zero_matrix {m : ℕ} (v p vStar pStar : Fin m → ℝ) :
    weightedEdgeDissipation (0 : Matrix (Fin m) (Fin m) ℝ) v p vStar pStar = 0 := by
  simp [weightedEdgeDissipation]

@[simp, grind =]
theorem weightedEdgeDissipation_zero_flux {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (v p : Fin m → ℝ) :
    weightedEdgeDissipation W v p 0 0 = v ⬝ᵥ (W *ᵥ p) := by
  simp [weightedEdgeDissipation]

@[simp, grind =]
theorem weightedEdgeDissipation_zero_state {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (vStar pStar : Fin m → ℝ) :
    weightedEdgeDissipation W 0 0 vStar pStar = 0 := by
  simp [weightedEdgeDissipation]

/-- For symmetric $W$, `weightedEdgeDissipation` rewrites as
$-v^T W p - v^T W (p^* - p) - p^T W (v^* - v)$. -/
theorem weightedEdgeDissipation_eq_diff_of_isSymm {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : W.IsSymm) (v p vStar pStar : Fin m → ℝ) :
    weightedEdgeDissipation W v p vStar pStar =
      -(v ⬝ᵥ (W *ᵥ p)) - v ⬝ᵥ (W *ᵥ (pStar - p)) - p ⬝ᵥ (W *ᵥ (vStar - v)) := by
  have hsym : vStar ⬝ᵥ (W *ᵥ p) = p ⬝ᵥ (W *ᵥ vStar) := by
    rw [← Matrix.dotProduct_transpose_mulVec, hW.eq]
  have hsym_vp : v ⬝ᵥ (W *ᵥ p) = p ⬝ᵥ (W *ᵥ v) := by
    rw [← Matrix.dotProduct_transpose_mulVec, hW.eq]
  rw [weightedEdgeDissipation_def, Matrix.mulVec_sub, dotProduct_sub, Matrix.mulVec_sub,
    dotProduct_sub, hsym, ← hsym_vp]
  ring

/-- Single-block SBP edge dissipation rate
$\mathcal{D}_K = -\mathbf{v}_K^T \mathbf{H}_K \mathbf{S}_{JK} \mathbf{p}_K^* +
\mathbf{v}_K^T \mathbf{H}_K \mathbf{S}_{JK} \mathbf{p}_K -
(\mathbf{v}_K^*)^T \mathbf{H}_K \mathbf{S}_{JK} \mathbf{p}_K$. -/
def sbpEdgeDissipation {m : ℕ} (h sJ v p vStar pStar : Fin m → ℝ) : ℝ :=
  weightedEdgeDissipation (Matrix.diagonal h * Matrix.diagonal sJ) v p vStar pStar

theorem sbpEdgeDissipation_def {m : ℕ} (h sJ v p vStar pStar : Fin m → ℝ) :
    sbpEdgeDissipation h sJ v p vStar pStar =
      weightedEdgeDissipation (Matrix.diagonal h * Matrix.diagonal sJ) v p vStar pStar := rfl

/-- Nodal sum representation of `sbpEdgeDissipation`. -/
theorem sbpEdgeDissipation_eq_sum {m : ℕ} (h sJ v p vStar pStar : Fin m → ℝ) :
    sbpEdgeDissipation h sJ v p vStar pStar =
      ∑ k : Fin m, h k * sJ k * (-v k * pStar k + v k * p k - vStar k * p k) := by
  rw [sbpEdgeDissipation_def, weightedEdgeDissipation_def, Matrix.diagonal_mul_diagonal]
  simp only [dotProduct, Matrix.mulVec_diagonal, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    sub_eq_add_neg]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Instantaneous single-block discrete energy rate
$\rho \mathbf{v}_1^T \mathbf{J} \mathbf{H} \mathbf{v}_1' +
\rho \mathbf{v}_2^T \mathbf{J} \mathbf{H} \mathbf{v}_2' +
\lambda^{-1} \mathbf{p}^T \mathbf{J} \mathbf{H} \mathbf{p}'$. -/
noncomputable def sbpBlockEnergyRate {n₁ n₂ : ℕ} (ρ lam : ℝ) (J : Fin n₁ × Fin n₂ → ℝ)
    (h₁ : Fin n₁ → ℝ) (h₂ : Fin n₂ → ℝ) (v₁ v₂ p v₁' v₂' p' : Fin n₁ × Fin n₂ → ℝ) : ℝ :=
  ρ * (v₁ ⬝ᵥ ((Matrix.diagonal J * sbpNorm2D h₁ h₂) *ᵥ v₁')) +
    ρ * (v₂ ⬝ᵥ ((Matrix.diagonal J * sbpNorm2D h₁ h₂) *ᵥ v₂')) +
    (1 / lam) * (p ⬝ᵥ ((Matrix.diagonal J * sbpNorm2D h₁ h₂) *ᵥ p'))

theorem sbpBlockEnergyRate_def {n₁ n₂ : ℕ} (ρ lam : ℝ) (J : Fin n₁ × Fin n₂ → ℝ)
    (h₁ : Fin n₁ → ℝ) (h₂ : Fin n₂ → ℝ) (v₁ v₂ p v₁' v₂' p' : Fin n₁ × Fin n₂ → ℝ) :
    sbpBlockEnergyRate ρ lam J h₁ h₂ v₁ v₂ p v₁' v₂' p' =
      ρ * (v₁ ⬝ᵥ ((Matrix.diagonal J * sbpNorm2D h₁ h₂) *ᵥ v₁')) +
        ρ * (v₂ ⬝ᵥ ((Matrix.diagonal J * sbpNorm2D h₁ h₂) *ᵥ v₂')) +
        (1 / lam) * (p ⬝ᵥ ((Matrix.diagonal J * sbpNorm2D h₁ h₂) *ᵥ p')) := rfl

private theorem hasDerivAt_quadForm_isSymm {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) {u : ℝ → ι → ℝ} {u' : ι → ℝ} {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun τ ↦ u τ ⬝ᵥ (A *ᵥ u τ)) (2 * (u t ⬝ᵥ (A *ᵥ u'))) t := by
  have hu_coord : ∀ i : ι, HasDerivAt (fun τ ↦ u τ i) (u' i) t :=
    hasDerivAt_pi.mp hu
  have hmulVec : ∀ i : ι, HasDerivAt (fun τ ↦ ∑ j : ι, A i j * u τ j)
      (∑ j : ι, A i j * u' j) t :=
    fun i ↦ HasDerivAt.fun_sum fun j _ ↦ (hu_coord j).const_mul (A i j)
  have hprod : HasDerivAt (fun τ ↦ ∑ i : ι, u τ i * ∑ j : ι, A i j * u τ j)
      (∑ i : ι, (u' i * ∑ j : ι, A i j * u t j + u t i * ∑ j : ι, A i j * u' j)) t :=
    HasDerivAt.fun_sum fun i _ ↦ (hu_coord i).mul (hmulVec i)
  have hval :
      (∑ i : ι, (u' i * ∑ j : ι, A i j * u t j + u t i * ∑ j : ι, A i j * u' j)) =
        2 * (u t ⬝ᵥ (A *ᵥ u')) := by
    rw [Finset.sum_add_distrib]
    have h1 : (∑ i : ι, u' i * ∑ j : ι, A i j * u t j) = u' ⬝ᵥ (A *ᵥ u t) := rfl
    have h2 : (∑ i : ι, u t i * ∑ j : ι, A i j * u' j) = u t ⬝ᵥ (A *ᵥ u') := rfl
    have hsym : u' ⬝ᵥ (A *ᵥ u t) = u t ⬝ᵥ (A *ᵥ u') := by
      rw [← Matrix.dotProduct_transpose_mulVec, hA.eq]
    rw [h1, h2, hsym]
    ring
  rw [hval] at hprod
  exact hprod

/-- Time derivative of `sbpBlockEnergy` along differentiable state trajectories equals
`sbpBlockEnergyRate`. -/
theorem hasDerivAt_sbpBlockEnergy_rate {n₁ n₂ : ℕ} (ρ lam : ℝ) (J : Fin n₁ × Fin n₂ → ℝ)
    (h₁ : Fin n₁ → ℝ) (h₂ : Fin n₂ → ℝ) {v₁ v₂ p : ℝ → Fin n₁ × Fin n₂ → ℝ}
    {v₁' v₂' p' : Fin n₁ × Fin n₂ → ℝ} {t : ℝ}
    (hv₁ : HasDerivAt v₁ v₁' t) (hv₂ : HasDerivAt v₂ v₂' t) (hp : HasDerivAt p p' t) :
    HasDerivAt (fun τ ↦ sbpBlockEnergy ρ lam J h₁ h₂ (v₁ τ) (v₂ τ) (p τ))
      (sbpBlockEnergyRate ρ lam J h₁ h₂ (v₁ t) (v₂ t) (p t) v₁' v₂' p') t := by
  have hsym : (Matrix.diagonal J * sbpNorm2D h₁ h₂).IsSymm := by
    rw [sbpNorm2D_eq_diagonal, Matrix.diagonal_mul_diagonal]
    exact Matrix.isSymm_diagonal _
  have hd1 := (hasDerivAt_quadForm_isSymm hsym hv₁).const_mul (ρ / 2)
  have hd2 := (hasDerivAt_quadForm_isSymm hsym hv₂).const_mul (ρ / 2)
  have hd3 := (hasDerivAt_quadForm_isSymm hsym hp).const_mul (1 / (2 * lam))
  have hsum := (hd1.add hd2).add hd3
  have hval :
      (ρ / 2) * (2 * (v₁ t ⬝ᵥ ((Matrix.diagonal J * sbpNorm2D h₁ h₂) *ᵥ v₁'))) +
        (ρ / 2) * (2 * (v₂ t ⬝ᵥ ((Matrix.diagonal J * sbpNorm2D h₁ h₂) *ᵥ v₂'))) +
        (1 / (2 * lam)) * (2 * (p t ⬝ᵥ ((Matrix.diagonal J * sbpNorm2D h₁ h₂) *ᵥ p'))) =
      sbpBlockEnergyRate ρ lam J h₁ h₂ (v₁ t) (v₂ t) (p t) v₁' v₂' p' := by
    rw [sbpBlockEnergyRate_def]
    obtain rfl | hlam := eq_or_ne lam 0
    · simp; ring
    · field_simp [hlam]
  rw [hval] at hsum
  exact hsum

private theorem dotProduct_sbpBoundary1_kronecker {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁)
    (h₂ : Fin (N₂ + 1) → ℝ) (u w : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) :
    u ⬝ᵥ ((sbpBoundaryOp (N₁ + 1) ⊗ₖ Matrix.diagonal h₂) *ᵥ w) =
      ∑ l : Fin (N₂ + 1),
        h₂ l * (u (Fin.last N₁, l) * w (Fin.last N₁, l) - u (0, l) * w (0, l)) := by
  have h2le : 2 ≤ N₁ + 1 := Nat.succ_le_succ hN₁
  rw [sbpBoundaryOp_eq_diagonal h2le]
  have hdiag :
      (Matrix.diagonal (fun i : Fin (N₁ + 1) ↦
        if i.1 = 0 then (-1 : ℝ) else if i.1 = N₁ + 1 - 1 then 1 else 0) ⊗ₖ Matrix.diagonal h₂) =
      Matrix.diagonal (fun q : Fin (N₁ + 1) × Fin (N₂ + 1) ↦
        (if q.1.1 = 0 then (-1 : ℝ) else if q.1.1 = N₁ then 1 else 0) * h₂ q.2) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;>
      simp [Matrix.kroneckerMap_apply, Prod.mk.injEq, h1, h2]
  rw [hdiag]
  simp only [dotProduct, Matrix.mulVec_diagonal, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hN1_ne : N₁ ≠ 0 := by omega
  have hsum_k :
      (∑ k : Fin (N₁ + 1),
        u (k, l) * (((if k.1 = 0 then -1 else if k.1 = N₁ then 1 else 0) * h₂ l) * w (k, l))) =
      (∑ k : Fin (N₁ + 1), if k = 0 then -(h₂ l * (u (0, l) * w (0, l))) else 0) +
        (∑ k : Fin (N₁ + 1),
          if k = Fin.last N₁ then h₂ l * (u (Fin.last N₁, l) * w (Fin.last N₁, l)) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk0 : k = 0
    · subst hk0; simp [Fin.ext_iff, Fin.val_last, hN1_ne.symm]; ring
    · have hk0_val : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
      by_cases hkN : k = Fin.last N₁
      · subst hkN; simp [Fin.val_last, hN1_ne]; ring
      · have hkN_val : k.1 ≠ N₁ := fun h ↦ hkN (Fin.ext h)
        simp [hk0, hk0_val, hkN, hkN_val]
  rw [hsum_k]
  simp [Finset.sum_ite_eq']
  ring

private theorem dotProduct_kronecker_sbpBoundary2 {N₁ N₂ : ℕ} (hN₂ : 1 ≤ N₂)
    (h₁ : Fin (N₁ + 1) → ℝ) (u w : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) :
    u ⬝ᵥ ((Matrix.diagonal h₁ ⊗ₖ sbpBoundaryOp (N₂ + 1)) *ᵥ w) =
      ∑ k : Fin (N₁ + 1),
        h₁ k * (u (k, Fin.last N₂) * w (k, Fin.last N₂) - u (k, 0) * w (k, 0)) := by
  have h2le : 2 ≤ N₂ + 1 := Nat.succ_le_succ hN₂
  rw [sbpBoundaryOp_eq_diagonal h2le]
  have hdiag :
      (Matrix.diagonal h₁ ⊗ₖ Matrix.diagonal (fun j : Fin (N₂ + 1) ↦
        if j.1 = 0 then (-1 : ℝ) else if j.1 = N₂ + 1 - 1 then 1 else 0)) =
      Matrix.diagonal (fun q : Fin (N₁ + 1) × Fin (N₂ + 1) ↦
        h₁ q.1 * (if q.2.1 = 0 then (-1 : ℝ) else if q.2.1 = N₂ then 1 else 0)) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;>
      simp [Matrix.kroneckerMap_apply, Prod.mk.injEq, h1, h2]
  rw [hdiag]
  simp only [dotProduct, Matrix.mulVec_diagonal, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hN2_ne : N₂ ≠ 0 := by omega
  have hsum_l :
      (∑ l : Fin (N₂ + 1),
        u (k, l) * ((h₁ k * (if l.1 = 0 then -1 else if l.1 = N₂ then 1 else 0)) * w (k, l))) =
      (∑ l : Fin (N₂ + 1), if l = 0 then -(h₁ k * (u (k, 0) * w (k, 0))) else 0) +
        (∑ l : Fin (N₂ + 1),
          if l = Fin.last N₂ then h₁ k * (u (k, Fin.last N₂) * w (k, Fin.last N₂)) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hl0 : l = 0
    · subst hl0; simp [Fin.ext_iff, Fin.val_last, hN2_ne.symm]; ring
    · have hl0_val : l.1 ≠ 0 := fun h ↦ hl0 (Fin.ext h)
      by_cases hlN : l = Fin.last N₂
      · subst hlN; simp [Fin.val_last, hN2_ne]; ring
      · have hlN_val : l.1 ≠ N₂ := fun h ↦ hlN (Fin.ext h)
        simp [hl0, hl0_val, hlN, hlN_val]
  rw [hsum_l]
  simp [Finset.sum_ite_eq']
  ring

private theorem volume_pair_stiff1 {N₁ N₂ : ℕ} {h₁ : Fin (N₁ + 1) → ℝ} (h₂ : Fin (N₂ + 1) → ℝ)
    {D₁ : Matrix (Fin (N₁ + 1)) (Fin (N₁ + 1)) ℝ} (hD₁ : IsDiagSBPOperator h₁ D₁) (hN₁ : 1 ≤ N₁)
    (m u p : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) :
    -(u ⬝ᵥ (sbpNorm2D h₁ h₂ *ᵥ (sbpDiff1 (N₂ + 1) D₁ *ᵥ (Matrix.diagonal m *ᵥ p)))) -
      p ⬝ᵥ (sbpNorm2D h₁ h₂ *ᵥ (Matrix.diagonal m *ᵥ (sbpDiff1 (N₂ + 1) D₁ *ᵥ u))) =
    -(∑ l : Fin (N₂ + 1), h₂ l *
      (u (Fin.last N₁, l) * (m (Fin.last N₁, l) * p (Fin.last N₁, l)) -
        u (0, l) * (m (0, l) * p (0, l)))) := by
  have hcomm : sbpNorm2D h₁ h₂ * Matrix.diagonal m = Matrix.diagonal m * sbpNorm2D h₁ h₂ := by
    rw [sbpNorm2D_eq_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp only [mul_comm]
  have ht1 : u ⬝ᵥ (sbpNorm2D h₁ h₂ *ᵥ (sbpDiff1 (N₂ + 1) D₁ *ᵥ (Matrix.diagonal m *ᵥ p))) =
      u ⬝ᵥ (sbpStiff1 h₁ h₂ D₁ *ᵥ (Matrix.diagonal m *ᵥ p)) := by
    rw [Matrix.mulVec_mulVec, sbpNorm2D_mul_sbpDiff1]
  have hmul : sbpNorm2D h₁ h₂ *ᵥ (sbpDiff1 (N₂ + 1) D₁ *ᵥ u) = sbpStiff1 h₁ h₂ D₁ *ᵥ u := by
    rw [Matrix.mulVec_mulVec, sbpNorm2D_mul_sbpDiff1]
  have ht2 : p ⬝ᵥ (sbpNorm2D h₁ h₂ *ᵥ (Matrix.diagonal m *ᵥ (sbpDiff1 (N₂ + 1) D₁ *ᵥ u))) =
      u ⬝ᵥ ((sbpStiff1 h₁ h₂ D₁)ᵀ *ᵥ (Matrix.diagonal m *ᵥ p)) := by
    calc
      p ⬝ᵥ (sbpNorm2D h₁ h₂ *ᵥ (Matrix.diagonal m *ᵥ (sbpDiff1 (N₂ + 1) D₁ *ᵥ u)))
        = p ⬝ᵥ ((sbpNorm2D h₁ h₂ * Matrix.diagonal m) *ᵥ (sbpDiff1 (N₂ + 1) D₁ *ᵥ u)) := by
            rw [Matrix.mulVec_mulVec]
      _ = p ⬝ᵥ ((Matrix.diagonal m * sbpNorm2D h₁ h₂) *ᵥ (sbpDiff1 (N₂ + 1) D₁ *ᵥ u)) := by
            rw [hcomm]
      _ = p ⬝ᵥ (Matrix.diagonal m *ᵥ (sbpNorm2D h₁ h₂ *ᵥ (sbpDiff1 (N₂ + 1) D₁ *ᵥ u))) := by
            rw [← Matrix.mulVec_mulVec]
      _ = p ⬝ᵥ (Matrix.diagonal m *ᵥ (sbpStiff1 h₁ h₂ D₁ *ᵥ u)) := by rw [hmul]
      _ = (sbpStiff1 h₁ h₂ D₁ *ᵥ u) ⬝ᵥ (Matrix.diagonal m *ᵥ p) := by
            rw [← Matrix.diagonal_transpose m, Matrix.dotProduct_transpose_mulVec,
              Matrix.diagonal_transpose]
      _ = u ⬝ᵥ ((sbpStiff1 h₁ h₂ D₁)ᵀ *ᵥ (Matrix.diagonal m *ᵥ p)) := by
            rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec]
  rw [ht1, ht2, ← neg_add', ← dotProduct_add, ← Matrix.add_mulVec, sbpStiff1_add_transpose h₂ hD₁,
    dotProduct_sbpBoundary1_kronecker hN₁]
  simp [Matrix.mulVec_diagonal]

private theorem volume_pair_stiff2 {N₁ N₂ : ℕ} (h₁ : Fin (N₁ + 1) → ℝ) {h₂ : Fin (N₂ + 1) → ℝ}
    {D₂ : Matrix (Fin (N₂ + 1)) (Fin (N₂ + 1)) ℝ} (hD₂ : IsDiagSBPOperator h₂ D₂) (hN₂ : 1 ≤ N₂)
    (m u p : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) :
    -(u ⬝ᵥ (sbpNorm2D h₁ h₂ *ᵥ (sbpDiff2 (N₁ + 1) D₂ *ᵥ (Matrix.diagonal m *ᵥ p)))) -
      p ⬝ᵥ (sbpNorm2D h₁ h₂ *ᵥ (Matrix.diagonal m *ᵥ (sbpDiff2 (N₁ + 1) D₂ *ᵥ u))) =
    -(∑ k : Fin (N₁ + 1), h₁ k *
      (u (k, Fin.last N₂) * (m (k, Fin.last N₂) * p (k, Fin.last N₂)) -
        u (k, 0) * (m (k, 0) * p (k, 0)))) := by
  have hcomm : sbpNorm2D h₁ h₂ * Matrix.diagonal m = Matrix.diagonal m * sbpNorm2D h₁ h₂ := by
    rw [sbpNorm2D_eq_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp only [mul_comm]
  have ht1 : u ⬝ᵥ (sbpNorm2D h₁ h₂ *ᵥ (sbpDiff2 (N₁ + 1) D₂ *ᵥ (Matrix.diagonal m *ᵥ p))) =
      u ⬝ᵥ (sbpStiff2 h₁ h₂ D₂ *ᵥ (Matrix.diagonal m *ᵥ p)) := by
    rw [Matrix.mulVec_mulVec, sbpNorm2D_mul_sbpDiff2]
  have hmul : sbpNorm2D h₁ h₂ *ᵥ (sbpDiff2 (N₁ + 1) D₂ *ᵥ u) = sbpStiff2 h₁ h₂ D₂ *ᵥ u := by
    rw [Matrix.mulVec_mulVec, sbpNorm2D_mul_sbpDiff2]
  have ht2 : p ⬝ᵥ (sbpNorm2D h₁ h₂ *ᵥ (Matrix.diagonal m *ᵥ (sbpDiff2 (N₁ + 1) D₂ *ᵥ u))) =
      u ⬝ᵥ ((sbpStiff2 h₁ h₂ D₂)ᵀ *ᵥ (Matrix.diagonal m *ᵥ p)) := by
    calc
      p ⬝ᵥ (sbpNorm2D h₁ h₂ *ᵥ (Matrix.diagonal m *ᵥ (sbpDiff2 (N₁ + 1) D₂ *ᵥ u)))
        = p ⬝ᵥ ((sbpNorm2D h₁ h₂ * Matrix.diagonal m) *ᵥ (sbpDiff2 (N₁ + 1) D₂ *ᵥ u)) := by
            rw [Matrix.mulVec_mulVec]
      _ = p ⬝ᵥ ((Matrix.diagonal m * sbpNorm2D h₁ h₂) *ᵥ (sbpDiff2 (N₁ + 1) D₂ *ᵥ u)) := by
            rw [hcomm]
      _ = p ⬝ᵥ (Matrix.diagonal m *ᵥ (sbpNorm2D h₁ h₂ *ᵥ (sbpDiff2 (N₁ + 1) D₂ *ᵥ u))) := by
            rw [← Matrix.mulVec_mulVec]
      _ = p ⬝ᵥ (Matrix.diagonal m *ᵥ (sbpStiff2 h₁ h₂ D₂ *ᵥ u)) := by rw [hmul]
      _ = (sbpStiff2 h₁ h₂ D₂ *ᵥ u) ⬝ᵥ (Matrix.diagonal m *ᵥ p) := by
            rw [← Matrix.diagonal_transpose m, Matrix.dotProduct_transpose_mulVec,
              Matrix.diagonal_transpose]
      _ = u ⬝ᵥ ((sbpStiff2 h₁ h₂ D₂)ᵀ *ᵥ (Matrix.diagonal m *ᵥ p)) := by
            rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec]
  rw [ht1, ht2, ← neg_add', ← dotProduct_add, ← Matrix.add_mulVec, sbpStiff2_add_transpose h₁ hD₂,
    dotProduct_kronecker_sbpBoundary2 hN₂]
  simp [Matrix.mulVec_diagonal]

/-- Instantaneous algebraic energy-rate decomposition for a single curvilinear 2D SBP-SAT acoustic
block: the discrete energy rate equals the sum of the west, east, south, and north edge
dissipations $\mathcal{D}_W + \mathcal{D}_E + \mathcal{D}_S + \mathcal{D}_N$. -/
theorem sbpBlockEnergyRate_eq_sum_edgeDissipation {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
    {ρ lam : ℝ} (hρ : 0 < ρ) (hlam : 0 < lam)
    {J ξ₁x₁ ξ₁x₂ ξ₂x₁ ξ₂x₂ : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ} (hJ : ∀ q, 0 < J q)
    {h₁ : Fin (N₁ + 1) → ℝ} {h₂ : Fin (N₂ + 1) → ℝ}
    {D₁ : Matrix (Fin (N₁ + 1)) (Fin (N₁ + 1)) ℝ}
    {D₂ : Matrix (Fin (N₂ + 1)) (Fin (N₂ + 1)) ℝ}
    (hD₁ : IsDiagSBPOperator h₁ D₁) (hD₂ : IsDiagSBPOperator h₂ D₂)
    {sJW n₁W n₂W pStarW vStarW sJE n₁E n₂E pStarE vStarE : Fin (N₂ + 1) → ℝ}
    {sJS n₁S n₂S pStarS vStarS sJN n₁N n₂N pStarN vStarN : Fin (N₁ + 1) → ℝ}
    (hJW₁ : ∀ l, J (0, l) * ξ₁x₁ (0, l) = -n₁W l * sJW l)
    (hJW₂ : ∀ l, J (0, l) * ξ₁x₂ (0, l) = -n₂W l * sJW l)
    (hJE₁ : ∀ l, J (Fin.last N₁, l) * ξ₁x₁ (Fin.last N₁, l) = n₁E l * sJE l)
    (hJE₂ : ∀ l, J (Fin.last N₁, l) * ξ₁x₂ (Fin.last N₁, l) = n₂E l * sJE l)
    (hJS₁ : ∀ k, J (k, 0) * ξ₂x₁ (k, 0) = -n₁S k * sJS k)
    (hJS₂ : ∀ k, J (k, 0) * ξ₂x₂ (k, 0) = -n₂S k * sJS k)
    (hJN₁ : ∀ k, J (k, Fin.last N₂) * ξ₂x₁ (k, Fin.last N₂) = n₁N k * sJN k)
    (hJN₂ : ∀ k, J (k, Fin.last N₂) * ξ₂x₂ (k, Fin.last N₂) = n₂N k * sJN k)
    (v₁ v₂ p : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) :
    let pW := westTrace p; let pE := eastTrace p
    let pS := southTrace p; let pN := northTrace p
    let vW := edgeNormalVel n₁W n₂W (westTrace v₁) (westTrace v₂)
    let vE := edgeNormalVel n₁E n₂E (eastTrace v₁) (eastTrace v₂)
    let vS := edgeNormalVel n₁S n₂S (southTrace v₁) (southTrace v₂)
    let vN := edgeNormalVel n₁N n₂N (northTrace v₁) (northTrace v₂)
    let Fv₁ := liftedPenalty2D (edgeVelPenalty h₂ sJW n₁W pStarW pW)
      (edgeVelPenalty h₂ sJE n₁E pStarE pE) (edgeVelPenalty h₁ sJS n₁S pStarS pS)
      (edgeVelPenalty h₁ sJN n₁N pStarN pN)
    let Fv₂ := liftedPenalty2D (edgeVelPenalty h₂ sJW n₂W pStarW pW)
      (edgeVelPenalty h₂ sJE n₂E pStarE pE) (edgeVelPenalty h₁ sJS n₂S pStarS pS)
      (edgeVelPenalty h₁ sJN n₂N pStarN pN)
    let Fp := liftedPenalty2D (edgePresPenalty h₂ sJW vStarW vW)
      (edgePresPenalty h₂ sJE vStarE vE) (edgePresPenalty h₁ sJS vStarS vS)
      (edgePresPenalty h₁ sJN vStarN vN)
    sbpBlockEnergyRate ρ lam J h₁ h₂ v₁ v₂ p
      (sbpAcousticVelRHS ρ J ξ₁x₁ ξ₂x₁ h₁ h₂ D₁ D₂ p Fv₁)
      (sbpAcousticVelRHS ρ J ξ₁x₂ ξ₂x₂ h₁ h₂ D₁ D₂ p Fv₂)
      (sbpAcousticPresRHS lam J ξ₁x₁ ξ₁x₂ ξ₂x₁ ξ₂x₂ h₁ h₂ D₁ D₂ v₁ v₂ Fp) =
    sbpEdgeDissipation h₂ sJW vW pW vStarW pStarW +
      sbpEdgeDissipation h₂ sJE vE pE vStarE pStarE +
      sbpEdgeDissipation h₁ sJS vS pS vStarS pStarS +
      sbpEdgeDissipation h₁ sJN vN pN vStarN pStarN := by
  intro pW pE pS pN vW vE vS vN Fv₁ Fv₂ Fp
  have hH_unit : IsUnit (sbpNorm2D h₁ h₂).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_sbpNorm2D hD₁.weight_pos hD₂.weight_pos).isUnit
  have hH_inv : ∀ w : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ,
      sbpNorm2D h₁ h₂ *ᵥ ((sbpNorm2D h₁ h₂)⁻¹ *ᵥ w) = w := fun w ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hH_unit, Matrix.one_mulVec]
  have hJ_ne : ∀ q, J q ≠ 0 := fun q ↦ (hJ q).ne'
  have hcommJH : Matrix.diagonal J * sbpNorm2D h₁ h₂ = sbpNorm2D h₁ h₂ * Matrix.diagonal J := by
    rw [sbpNorm2D_eq_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp only [mul_comm]
  have hvel (ξ₁xᵢ ξ₂xᵢ u Fvᵢ : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) :
      ρ * (u ⬝ᵥ ((Matrix.diagonal J * sbpNorm2D h₁ h₂) *ᵥ
        sbpAcousticVelRHS ρ J ξ₁xᵢ ξ₂xᵢ h₁ h₂ D₁ D₂ p Fvᵢ)) =
      -(u ⬝ᵥ (sbpNorm2D h₁ h₂ *ᵥ (sbpDiff1 (N₂ + 1) D₁ *ᵥ
          (Matrix.diagonal (fun q ↦ J q * ξ₁xᵢ q) *ᵥ p)))) -
        u ⬝ᵥ (sbpNorm2D h₁ h₂ *ᵥ (sbpDiff2 (N₁ + 1) D₂ *ᵥ
          (Matrix.diagonal (fun q ↦ J q * ξ₂xᵢ q) *ᵥ p))) -
        u ⬝ᵥ Fvᵢ := by
    have hcons := (consmon_iff_eq_sbpAcousticVelRHS hρ.ne' hJ_ne h₁ h₂ D₁ D₂
      (sbpAcousticVelRHS ρ J ξ₁xᵢ ξ₂xᵢ h₁ h₂ D₁ D₂ p Fvᵢ) p Fvᵢ).mpr rfl
    have hmul : ρ • (Matrix.diagonal J *ᵥ sbpAcousticVelRHS ρ J ξ₁xᵢ ξ₂xᵢ h₁ h₂ D₁ D₂ p Fvᵢ) =
        -(sbpDiff1 (N₂ + 1) D₁ *ᵥ (Matrix.diagonal (fun q ↦ J q * ξ₁xᵢ q) *ᵥ p) +
          sbpDiff2 (N₁ + 1) D₂ *ᵥ (Matrix.diagonal (fun q ↦ J q * ξ₂xᵢ q) *ᵥ p) +
          (sbpNorm2D h₁ h₂)⁻¹ *ᵥ Fvᵢ) := by
      ext q
      have hq := congr_fun hcons q
      simp only [Pi.add_apply, Pi.neg_apply] at hq ⊢
      linarith
    calc
      ρ * (u ⬝ᵥ ((Matrix.diagonal J * sbpNorm2D h₁ h₂) *ᵥ
          sbpAcousticVelRHS ρ J ξ₁xᵢ ξ₂xᵢ h₁ h₂ D₁ D₂ p Fvᵢ))
        = u ⬝ᵥ (sbpNorm2D h₁ h₂ *ᵥ
            (ρ • (Matrix.diagonal J *ᵥ sbpAcousticVelRHS ρ J ξ₁xᵢ ξ₂xᵢ h₁ h₂ D₁ D₂ p Fvᵢ))) := by
            rw [hcommJH, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      _ = -(u ⬝ᵥ (sbpNorm2D h₁ h₂ *ᵥ (sbpDiff1 (N₂ + 1) D₁ *ᵥ
            (Matrix.diagonal (fun q ↦ J q * ξ₁xᵢ q) *ᵥ p)))) -
          u ⬝ᵥ (sbpNorm2D h₁ h₂ *ᵥ (sbpDiff2 (N₁ + 1) D₂ *ᵥ
            (Matrix.diagonal (fun q ↦ J q * ξ₂xᵢ q) *ᵥ p))) -
          u ⬝ᵥ Fvᵢ := by
            rw [hmul, Matrix.mulVec_neg, dotProduct_neg, Matrix.mulVec_add, Matrix.mulVec_add,
              hH_inv, dotProduct_add, dotProduct_add]
            ring
  have hpres :
      (1 / lam) * (p ⬝ᵥ ((Matrix.diagonal J * sbpNorm2D h₁ h₂) *ᵥ
        sbpAcousticPresRHS lam J ξ₁x₁ ξ₁x₂ ξ₂x₁ ξ₂x₂ h₁ h₂ D₁ D₂ v₁ v₂ Fp)) =
      -(p ⬝ᵥ (sbpNorm2D h₁ h₂ *ᵥ (Matrix.diagonal (fun q ↦ J q * ξ₁x₁ q) *ᵥ
          (sbpDiff1 (N₂ + 1) D₁ *ᵥ v₁)))) -
        p ⬝ᵥ (sbpNorm2D h₁ h₂ *ᵥ (Matrix.diagonal (fun q ↦ J q * ξ₂x₁ q) *ᵥ
          (sbpDiff2 (N₁ + 1) D₂ *ᵥ v₁))) -
        p ⬝ᵥ (sbpNorm2D h₁ h₂ *ᵥ (Matrix.diagonal (fun q ↦ J q * ξ₁x₂ q) *ᵥ
          (sbpDiff1 (N₂ + 1) D₁ *ᵥ v₂))) -
        p ⬝ᵥ (sbpNorm2D h₁ h₂ *ᵥ (Matrix.diagonal (fun q ↦ J q * ξ₂x₂ q) *ᵥ
          (sbpDiff2 (N₁ + 1) D₂ *ᵥ v₂))) -
        p ⬝ᵥ Fp := by
    have hhook := (hookes_iff_eq_sbpAcousticPresRHS lam hJ_ne h₁ h₂ D₁ D₂
      (sbpAcousticPresRHS lam J ξ₁x₁ ξ₁x₂ ξ₂x₁ ξ₂x₂ h₁ h₂ D₁ D₂ v₁ v₂ Fp) v₁ v₂ Fp).mpr rfl
    have hmul : Matrix.diagonal J *ᵥ
        sbpAcousticPresRHS lam J ξ₁x₁ ξ₁x₂ ξ₂x₁ ξ₂x₂ h₁ h₂ D₁ D₂ v₁ v₂ Fp =
        -(lam • (Matrix.diagonal (fun q ↦ J q * ξ₁x₁ q) *ᵥ (sbpDiff1 (N₂ + 1) D₁ *ᵥ v₁) +
          Matrix.diagonal (fun q ↦ J q * ξ₂x₁ q) *ᵥ (sbpDiff2 (N₁ + 1) D₂ *ᵥ v₁) +
          Matrix.diagonal (fun q ↦ J q * ξ₁x₂ q) *ᵥ (sbpDiff1 (N₂ + 1) D₁ *ᵥ v₂) +
          Matrix.diagonal (fun q ↦ J q * ξ₂x₂ q) *ᵥ (sbpDiff2 (N₁ + 1) D₂ *ᵥ v₂) +
          (sbpNorm2D h₁ h₂)⁻¹ *ᵥ Fp)) := by
      ext q
      have hq := congr_fun hhook q
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hq ⊢
      linarith
    calc
      (1 / lam) * (p ⬝ᵥ ((Matrix.diagonal J * sbpNorm2D h₁ h₂) *ᵥ
          sbpAcousticPresRHS lam J ξ₁x₁ ξ₁x₂ ξ₂x₁ ξ₂x₂ h₁ h₂ D₁ D₂ v₁ v₂ Fp))
        = (1 / lam) * (p ⬝ᵥ (sbpNorm2D h₁ h₂ *ᵥ
            (Matrix.diagonal J *ᵥ
              sbpAcousticPresRHS lam J ξ₁x₁ ξ₁x₂ ξ₂x₁ ξ₂x₂ h₁ h₂ D₁ D₂ v₁ v₂ Fp))) := by
            rw [hcommJH, ← Matrix.mulVec_mulVec]
      _ = -(p ⬝ᵥ (sbpNorm2D h₁ h₂ *ᵥ (Matrix.diagonal (fun q ↦ J q * ξ₁x₁ q) *ᵥ
            (sbpDiff1 (N₂ + 1) D₁ *ᵥ v₁)))) -
          p ⬝ᵥ (sbpNorm2D h₁ h₂ *ᵥ (Matrix.diagonal (fun q ↦ J q * ξ₂x₁ q) *ᵥ
            (sbpDiff2 (N₁ + 1) D₂ *ᵥ v₁))) -
          p ⬝ᵥ (sbpNorm2D h₁ h₂ *ᵥ (Matrix.diagonal (fun q ↦ J q * ξ₁x₂ q) *ᵥ
            (sbpDiff1 (N₂ + 1) D₁ *ᵥ v₂))) -
          p ⬝ᵥ (sbpNorm2D h₁ h₂ *ᵥ (Matrix.diagonal (fun q ↦ J q * ξ₂x₂ q) *ᵥ
            (sbpDiff2 (N₁ + 1) D₂ *ᵥ v₂))) -
          p ⬝ᵥ Fp := by
            rw [hmul, Matrix.mulVec_neg, Matrix.mulVec_smul, dotProduct_neg, dotProduct_smul,
              smul_eq_mul]
            simp only [Matrix.mulVec_add, hH_inv, dotProduct_add]
            have hinv : (1 / lam) * -(lam * (
                p ⬝ᵥ (sbpNorm2D h₁ h₂ *ᵥ (Matrix.diagonal (fun q ↦ J q * ξ₁x₁ q) *ᵥ
                  (sbpDiff1 (N₂ + 1) D₁ *ᵥ v₁))) +
                p ⬝ᵥ (sbpNorm2D h₁ h₂ *ᵥ (Matrix.diagonal (fun q ↦ J q * ξ₂x₁ q) *ᵥ
                  (sbpDiff2 (N₁ + 1) D₂ *ᵥ v₁))) +
                p ⬝ᵥ (sbpNorm2D h₁ h₂ *ᵥ (Matrix.diagonal (fun q ↦ J q * ξ₁x₂ q) *ᵥ
                  (sbpDiff1 (N₂ + 1) D₁ *ᵥ v₂))) +
                p ⬝ᵥ (sbpNorm2D h₁ h₂ *ᵥ (Matrix.diagonal (fun q ↦ J q * ξ₂x₂ q) *ᵥ
                  (sbpDiff2 (N₁ + 1) D₂ *ᵥ v₂))) +
                p ⬝ᵥ Fp)) =
                -(p ⬝ᵥ (sbpNorm2D h₁ h₂ *ᵥ (Matrix.diagonal (fun q ↦ J q * ξ₁x₁ q) *ᵥ
                    (sbpDiff1 (N₂ + 1) D₁ *ᵥ v₁)))) -
                  p ⬝ᵥ (sbpNorm2D h₁ h₂ *ᵥ (Matrix.diagonal (fun q ↦ J q * ξ₂x₁ q) *ᵥ
                    (sbpDiff2 (N₁ + 1) D₂ *ᵥ v₁))) -
                  p ⬝ᵥ (sbpNorm2D h₁ h₂ *ᵥ (Matrix.diagonal (fun q ↦ J q * ξ₁x₂ q) *ᵥ
                    (sbpDiff1 (N₂ + 1) D₁ *ᵥ v₂))) -
                  p ⬝ᵥ (sbpNorm2D h₁ h₂ *ᵥ (Matrix.diagonal (fun q ↦ J q * ξ₂x₂ q) *ᵥ
                    (sbpDiff2 (N₁ + 1) D₂ *ᵥ v₂))) -
                  p ⬝ᵥ Fp := by
              field_simp [hlam.ne']
              ring
            exact hinv
  rw [sbpBlockEnergyRate_def, hvel ξ₁x₁ ξ₂x₁ v₁ Fv₁, hvel ξ₁x₂ ξ₂x₂ v₂ Fv₂, hpres]
  have hp11 := volume_pair_stiff1 h₂ hD₁ hN₁ (fun q ↦ J q * ξ₁x₁ q) v₁ p
  have hp12 := volume_pair_stiff1 h₂ hD₁ hN₁ (fun q ↦ J q * ξ₁x₂ q) v₂ p
  have hp21 := volume_pair_stiff2 h₁ hD₂ hN₂ (fun q ↦ J q * ξ₂x₁ q) v₁ p
  have hp22 := volume_pair_stiff2 h₁ hD₂ hN₂ (fun q ↦ J q * ξ₂x₂ q) v₂ p
  have hpen1 : v₁ ⬝ᵥ Fv₁ =
      westTrace v₁ ⬝ᵥ edgeVelPenalty h₂ sJW n₁W pStarW pW +
        eastTrace v₁ ⬝ᵥ edgeVelPenalty h₂ sJE n₁E pStarE pE +
        southTrace v₁ ⬝ᵥ edgeVelPenalty h₁ sJS n₁S pStarS pS +
        northTrace v₁ ⬝ᵥ edgeVelPenalty h₁ sJN n₁N pStarN pN :=
    dotProduct_liftedPenalty2D v₁ _ _ _ _
  have hpen2 : v₂ ⬝ᵥ Fv₂ =
      westTrace v₂ ⬝ᵥ edgeVelPenalty h₂ sJW n₂W pStarW pW +
        eastTrace v₂ ⬝ᵥ edgeVelPenalty h₂ sJE n₂E pStarE pE +
        southTrace v₂ ⬝ᵥ edgeVelPenalty h₁ sJS n₂S pStarS pS +
        northTrace v₂ ⬝ᵥ edgeVelPenalty h₁ sJN n₂N pStarN pN :=
    dotProduct_liftedPenalty2D v₂ _ _ _ _
  have hpenP : p ⬝ᵥ Fp =
      pW ⬝ᵥ edgePresPenalty h₂ sJW vStarW vW +
        pE ⬝ᵥ edgePresPenalty h₂ sJE vStarE vE +
        pS ⬝ᵥ edgePresPenalty h₁ sJS vStarS vS +
        pN ⬝ᵥ edgePresPenalty h₁ sJN vStarN vN :=
    dotProduct_liftedPenalty2D p _ _ _ _
  have hWE :
      -(∑ l : Fin (N₂ + 1), h₂ l *
          (v₁ (Fin.last N₁, l) *
              ((J (Fin.last N₁, l) * ξ₁x₁ (Fin.last N₁, l)) * p (Fin.last N₁, l)) -
            v₁ (0, l) * ((J (0, l) * ξ₁x₁ (0, l)) * p (0, l)))) +
      -(∑ l : Fin (N₂ + 1), h₂ l *
          (v₂ (Fin.last N₁, l) *
              ((J (Fin.last N₁, l) * ξ₁x₂ (Fin.last N₁, l)) * p (Fin.last N₁, l)) -
            v₂ (0, l) * ((J (0, l) * ξ₁x₂ (0, l)) * p (0, l)))) -
      (westTrace v₁ ⬝ᵥ edgeVelPenalty h₂ sJW n₁W pStarW pW +
        eastTrace v₁ ⬝ᵥ edgeVelPenalty h₂ sJE n₁E pStarE pE) -
      (westTrace v₂ ⬝ᵥ edgeVelPenalty h₂ sJW n₂W pStarW pW +
        eastTrace v₂ ⬝ᵥ edgeVelPenalty h₂ sJE n₂E pStarE pE) -
      (pW ⬝ᵥ edgePresPenalty h₂ sJW vStarW vW + pE ⬝ᵥ edgePresPenalty h₂ sJE vStarE vE) =
      sbpEdgeDissipation h₂ sJW vW pW vStarW pStarW +
        sbpEdgeDissipation h₂ sJE vE pE vStarE pStarE := by
    simp only [sbpEdgeDissipation_eq_sum, dotProduct, westTrace_apply, eastTrace_apply,
      edgeVelPenalty_apply, edgePresPenalty_apply, hJW₁, hJW₂, hJE₁, hJE₂]
    simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, sub_eq_add_neg]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [vW, vE, pW, pE, edgeNormalVel_apply, westTrace_apply, eastTrace_apply]
    ring
  have hSN :
      -(∑ k : Fin (N₁ + 1), h₁ k *
          (v₁ (k, Fin.last N₂) *
              ((J (k, Fin.last N₂) * ξ₂x₁ (k, Fin.last N₂)) * p (k, Fin.last N₂)) -
            v₁ (k, 0) * ((J (k, 0) * ξ₂x₁ (k, 0)) * p (k, 0)))) +
      -(∑ k : Fin (N₁ + 1), h₁ k *
          (v₂ (k, Fin.last N₂) *
              ((J (k, Fin.last N₂) * ξ₂x₂ (k, Fin.last N₂)) * p (k, Fin.last N₂)) -
            v₂ (k, 0) * ((J (k, 0) * ξ₂x₂ (k, 0)) * p (k, 0)))) -
      (southTrace v₁ ⬝ᵥ edgeVelPenalty h₁ sJS n₁S pStarS pS +
        northTrace v₁ ⬝ᵥ edgeVelPenalty h₁ sJN n₁N pStarN pN) -
      (southTrace v₂ ⬝ᵥ edgeVelPenalty h₁ sJS n₂S pStarS pS +
        northTrace v₂ ⬝ᵥ edgeVelPenalty h₁ sJN n₂N pStarN pN) -
      (pS ⬝ᵥ edgePresPenalty h₁ sJS vStarS vS + pN ⬝ᵥ edgePresPenalty h₁ sJN vStarN vN) =
      sbpEdgeDissipation h₁ sJS vS pS vStarS pStarS +
        sbpEdgeDissipation h₁ sJN vN pN vStarN pStarN := by
    simp only [sbpEdgeDissipation_eq_sum, dotProduct, southTrace_apply, northTrace_apply,
      edgeVelPenalty_apply, edgePresPenalty_apply, hJS₁, hJS₂, hJN₁, hJN₂]
    simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, sub_eq_add_neg]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [vS, vN, pS, pN, edgeNormalVel_apply, southTrace_apply, northTrace_apply]
    ring
  linarith [hp11, hp12, hp21, hp22, hpen1, hpen2, hpenP, hWE, hSN]

/-- Single-block energy dissipation theorem: along any differentiable solution $(v_1, v_2, p)$ of
the semi-discrete 2D curvilinear SBP-SAT acoustic wave equations, the time derivative of
`sbpBlockEnergy` equals $\mathcal{D}_W + \mathcal{D}_E + \mathcal{D}_S + \mathcal{D}_N$. -/
theorem hasDerivAt_sbpBlockEnergy {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
    {ρ lam : ℝ} (hρ : 0 < ρ) (hlam : 0 < lam)
    {J ξ₁x₁ ξ₁x₂ ξ₂x₁ ξ₂x₂ : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ} (hJ : ∀ q, 0 < J q)
    {h₁ : Fin (N₁ + 1) → ℝ} {h₂ : Fin (N₂ + 1) → ℝ}
    {D₁ : Matrix (Fin (N₁ + 1)) (Fin (N₁ + 1)) ℝ}
    {D₂ : Matrix (Fin (N₂ + 1)) (Fin (N₂ + 1)) ℝ}
    (hD₁ : IsDiagSBPOperator h₁ D₁) (hD₂ : IsDiagSBPOperator h₂ D₂)
    {sJW n₁W n₂W pStarW vStarW sJE n₁E n₂E pStarE vStarE : Fin (N₂ + 1) → ℝ}
    {sJS n₁S n₂S pStarS vStarS sJN n₁N n₂N pStarN vStarN : Fin (N₁ + 1) → ℝ}
    (hJW₁ : ∀ l, J (0, l) * ξ₁x₁ (0, l) = -n₁W l * sJW l)
    (hJW₂ : ∀ l, J (0, l) * ξ₁x₂ (0, l) = -n₂W l * sJW l)
    (hJE₁ : ∀ l, J (Fin.last N₁, l) * ξ₁x₁ (Fin.last N₁, l) = n₁E l * sJE l)
    (hJE₂ : ∀ l, J (Fin.last N₁, l) * ξ₁x₂ (Fin.last N₁, l) = n₂E l * sJE l)
    (hJS₁ : ∀ k, J (k, 0) * ξ₂x₁ (k, 0) = -n₁S k * sJS k)
    (hJS₂ : ∀ k, J (k, 0) * ξ₂x₂ (k, 0) = -n₂S k * sJS k)
    (hJN₁ : ∀ k, J (k, Fin.last N₂) * ξ₂x₁ (k, Fin.last N₂) = n₁N k * sJN k)
    (hJN₂ : ∀ k, J (k, Fin.last N₂) * ξ₂x₂ (k, Fin.last N₂) = n₂N k * sJN k)
    {v₁ v₂ p : ℝ → Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ}
    {v₁' v₂' p' : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ} {t : ℝ}
    (hv₁ : HasDerivAt v₁ v₁' t) (hv₂ : HasDerivAt v₂ v₂' t) (hp : HasDerivAt p p' t)
    (hv₁_eq : v₁' = sbpAcousticVelRHS ρ J ξ₁x₁ ξ₂x₁ h₁ h₂ D₁ D₂ (p t)
      (liftedPenalty2D
        (edgeVelPenalty h₂ sJW n₁W pStarW (westTrace (p t)))
        (edgeVelPenalty h₂ sJE n₁E pStarE (eastTrace (p t)))
        (edgeVelPenalty h₁ sJS n₁S pStarS (southTrace (p t)))
        (edgeVelPenalty h₁ sJN n₁N pStarN (northTrace (p t)))))
    (hv₂_eq : v₂' = sbpAcousticVelRHS ρ J ξ₁x₂ ξ₂x₂ h₁ h₂ D₁ D₂ (p t)
      (liftedPenalty2D
        (edgeVelPenalty h₂ sJW n₂W pStarW (westTrace (p t)))
        (edgeVelPenalty h₂ sJE n₂E pStarE (eastTrace (p t)))
        (edgeVelPenalty h₁ sJS n₂S pStarS (southTrace (p t)))
        (edgeVelPenalty h₁ sJN n₂N pStarN (northTrace (p t)))))
    (hp_eq : p' = sbpAcousticPresRHS lam J ξ₁x₁ ξ₁x₂ ξ₂x₁ ξ₂x₂ h₁ h₂ D₁ D₂ (v₁ t) (v₂ t)
      (liftedPenalty2D
        (edgePresPenalty h₂ sJW vStarW
          (edgeNormalVel n₁W n₂W (westTrace (v₁ t)) (westTrace (v₂ t))))
        (edgePresPenalty h₂ sJE vStarE
          (edgeNormalVel n₁E n₂E (eastTrace (v₁ t)) (eastTrace (v₂ t))))
        (edgePresPenalty h₁ sJS vStarS
          (edgeNormalVel n₁S n₂S (southTrace (v₁ t)) (southTrace (v₂ t))))
        (edgePresPenalty h₁ sJN vStarN
          (edgeNormalVel n₁N n₂N (northTrace (v₁ t)) (northTrace (v₂ t)))))) :
    HasDerivAt (fun τ ↦ sbpBlockEnergy ρ lam J h₁ h₂ (v₁ τ) (v₂ τ) (p τ))
      (sbpEdgeDissipation h₂ sJW
          (edgeNormalVel n₁W n₂W (westTrace (v₁ t)) (westTrace (v₂ t))) (westTrace (p t))
          vStarW pStarW +
        sbpEdgeDissipation h₂ sJE
          (edgeNormalVel n₁E n₂E (eastTrace (v₁ t)) (eastTrace (v₂ t))) (eastTrace (p t))
          vStarE pStarE +
        sbpEdgeDissipation h₁ sJS
          (edgeNormalVel n₁S n₂S (southTrace (v₁ t)) (southTrace (v₂ t))) (southTrace (p t))
          vStarS pStarS +
        sbpEdgeDissipation h₁ sJN
          (edgeNormalVel n₁N n₂N (northTrace (v₁ t)) (northTrace (v₂ t))) (northTrace (p t))
          vStarN pStarN) t := by
  have hdr := hasDerivAt_sbpBlockEnergy_rate ρ lam J h₁ h₂ hv₁ hv₂ hp
  rw [hv₁_eq, hv₂_eq, hp_eq,
    sbpBlockEnergyRate_eq_sum_edgeDissipation hN₁ hN₂ hρ hlam hJ hD₁ hD₂
      hJW₁ hJW₂ hJE₁ hJE₂ hJS₁ hJS₂ hJN₁ hJN₂ (v₁ t) (v₂ t) (p t)] at hdr
  exact hdr

/-- Two-node trapezoidal quadrature weights $[1, 1]^T$ on the reference interval $[-1, 1]$. -/
def refTrapWeights : Fin 2 → ℝ := ![1, 1]

/-- Two-node first-order SBP differentiation matrix
$\begin{pmatrix} -1/2 & 1/2 \\ -1/2 & 1/2 \end{pmatrix}$ on the reference interval $[-1, 1]$. -/
noncomputable def refTrapDiff : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ j : Fin 2 ↦ if j = 0 then -2⁻¹ else 2⁻¹

theorem refTrapWeights_def : refTrapWeights = ![1, 1] := rfl

theorem refTrapDiff_def :
    refTrapDiff = Matrix.of fun _ j : Fin 2 ↦ if j = 0 then -2⁻¹ else 2⁻¹ := rfl

/-- `(refTrapWeights, refTrapDiff)` is a valid 1D diagonal-norm SBP operator on `Fin 2`. -/
theorem isDiagSBPOperator_refTrap : IsDiagSBPOperator refTrapWeights refTrapDiff := by
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i <;> simp [refTrapWeights]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [stiffnessMatrix_apply, refTrapWeights, refTrapDiff,
        sbpBoundaryOp_apply_of_two_le (N := 2) le_rfl] <;>
      norm_num

private theorem sbpNorm2D_refTrapWeights_eq_one :
    sbpNorm2D refTrapWeights refTrapWeights = 1 := by
  rw [sbpNorm2D_eq_diagonal]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [refTrapWeights]

private theorem sbpNorm2D_refTrapWeights_inv :
    (sbpNorm2D refTrapWeights refTrapWeights)⁻¹ = 1 := by
  rw [sbpNorm2D_refTrapWeights_eq_one]
  exact Matrix.inv_eq_right_inv (Matrix.one_mul 1)

private theorem sbpDiff1_refTrapDiff_mulVec (u : Fin 2 × Fin 2 → ℝ) (i j : Fin 2) :
    (sbpDiff1 2 refTrapDiff *ᵥ u) (i, j) = (u (1, j) - u (0, j)) / 2 := by
  simp only [sbpDiff1_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.kroneckerMap_apply, refTrapDiff_def, Matrix.of_apply, Matrix.one_apply, Fin.isValue]
  fin_cases i <;> fin_cases j <;> simp <;> ring

private theorem sbpDiff2_refTrapDiff_mulVec (u : Fin 2 × Fin 2 → ℝ) (i j : Fin 2) :
    (sbpDiff2 2 refTrapDiff *ᵥ u) (i, j) = (u (i, 1) - u (i, 0)) / 2 := by
  simp only [sbpDiff2_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.kroneckerMap_apply, refTrapDiff_def, Matrix.of_apply, Matrix.one_apply, Fin.isValue]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Counterexample witness for the transposed normal subscripts: on the $2 \times 2$ reference
trapezoidal SBP block $[-1, 1]^2$ with the identity coordinate map ($J = 1 > 0$,
$\xi_{1,x_1} = 1$, $\xi_{1,x_2} = 0$, $\xi_{2,x_1} = 0$, $\xi_{2,x_2} = 1$, $S_J = 1 > 0$),
material parameters $\rho = 1 > 0$, $\lambda = 1 > 0$, state $v_1(k, l) = k$, $v_2 = 0$,
$p = 1$, and zero target fluxes $p^* = 0$, $v^* = 0$, substituting the transposed normal
formulas $n_1^{\mathrm{lit}} = \pm (J / S_J) \xi_{i, x_2}$ and
$n_2^{\mathrm{lit}} = \pm (J / S_J) \xi_{i, x_1}$ makes the true ODE energy rate strictly
unequal to $\mathcal{D}_W + \mathcal{D}_E + \mathcal{D}_S + \mathcal{D}_N$. -/
theorem erratum1_transposedNormal_dissipation_ne :
    let J : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1
    let ξ₁x₁ : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1
    let ξ₁x₂ : Fin 2 × Fin 2 → ℝ := fun _ ↦ 0
    let ξ₂x₁ : Fin 2 × Fin 2 → ℝ := fun _ ↦ 0
    let ξ₂x₂ : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1
    let sJ : Fin 2 → ℝ := fun _ ↦ 1
    let n₁W_lit : Fin 2 → ℝ := fun l ↦ -1 * (J (0, l) / sJ l) * ξ₁x₂ (0, l)
    let n₂W_lit : Fin 2 → ℝ := fun l ↦ -1 * (J (0, l) / sJ l) * ξ₁x₁ (0, l)
    let n₁E_lit : Fin 2 → ℝ := fun l ↦ 1 * (J (Fin.last 1, l) / sJ l) * ξ₁x₂ (Fin.last 1, l)
    let n₂E_lit : Fin 2 → ℝ := fun l ↦ 1 * (J (Fin.last 1, l) / sJ l) * ξ₁x₁ (Fin.last 1, l)
    let n₁S_lit : Fin 2 → ℝ := fun k ↦ -1 * (J (k, 0) / sJ k) * ξ₂x₂ (k, 0)
    let n₂S_lit : Fin 2 → ℝ := fun k ↦ -1 * (J (k, 0) / sJ k) * ξ₂x₁ (k, 0)
    let n₁N_lit : Fin 2 → ℝ := fun k ↦ 1 * (J (k, Fin.last 1) / sJ k) * ξ₂x₂ (k, Fin.last 1)
    let n₂N_lit : Fin 2 → ℝ := fun k ↦ 1 * (J (k, Fin.last 1) / sJ k) * ξ₂x₁ (k, Fin.last 1)
    let v₁ : Fin 2 × Fin 2 → ℝ := fun q ↦ (q.1.1 : ℝ)
    let v₂ : Fin 2 × Fin 2 → ℝ := 0
    let p : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1
    let vW := edgeNormalVel n₁W_lit n₂W_lit (westTrace v₁) (westTrace v₂)
    let vE := edgeNormalVel n₁E_lit n₂E_lit (eastTrace v₁) (eastTrace v₂)
    let vS := edgeNormalVel n₁S_lit n₂S_lit (southTrace v₁) (southTrace v₂)
    let vN := edgeNormalVel n₁N_lit n₂N_lit (northTrace v₁) (northTrace v₂)
    let Fv₁ := liftedPenalty2D (edgeVelPenalty refTrapWeights sJ n₁W_lit 0 (westTrace p))
      (edgeVelPenalty refTrapWeights sJ n₁E_lit 0 (eastTrace p))
      (edgeVelPenalty refTrapWeights sJ n₁S_lit 0 (southTrace p))
      (edgeVelPenalty refTrapWeights sJ n₁N_lit 0 (northTrace p))
    let Fv₂ := liftedPenalty2D (edgeVelPenalty refTrapWeights sJ n₂W_lit 0 (westTrace p))
      (edgeVelPenalty refTrapWeights sJ n₂E_lit 0 (eastTrace p))
      (edgeVelPenalty refTrapWeights sJ n₂S_lit 0 (southTrace p))
      (edgeVelPenalty refTrapWeights sJ n₂N_lit 0 (northTrace p))
    let Fp := liftedPenalty2D (edgePresPenalty refTrapWeights sJ 0 vW)
      (edgePresPenalty refTrapWeights sJ 0 vE)
      (edgePresPenalty refTrapWeights sJ 0 vS)
      (edgePresPenalty refTrapWeights sJ 0 vN)
    sbpBlockEnergyRate 1 1 J refTrapWeights refTrapWeights v₁ v₂ p
      (sbpAcousticVelRHS 1 J ξ₁x₁ ξ₂x₁ refTrapWeights refTrapWeights refTrapDiff refTrapDiff p Fv₁)
      (sbpAcousticVelRHS 1 J ξ₁x₂ ξ₂x₂ refTrapWeights refTrapWeights refTrapDiff refTrapDiff p Fv₂)
      (sbpAcousticPresRHS 1 J ξ₁x₁ ξ₁x₂ ξ₂x₁ ξ₂x₂ refTrapWeights refTrapWeights
        refTrapDiff refTrapDiff v₁ v₂ Fp) ≠
    sbpEdgeDissipation refTrapWeights sJ vW (westTrace p) 0 0 +
      sbpEdgeDissipation refTrapWeights sJ vE (eastTrace p) 0 0 +
      sbpEdgeDissipation refTrapWeights sJ vS (southTrace p) 0 0 +
      sbpEdgeDissipation refTrapWeights sJ vN (northTrace p) 0 0 := by
  dsimp only
  intro hEq
  simp only [sbpBlockEnergyRate_def, sbpAcousticVelRHS_def, sbpAcousticPresRHS_def] at hEq
  simp only [sbpNorm2D_refTrapWeights_inv] at hEq
  simp only [sbpNorm2D_refTrapWeights_eq_one, Matrix.mul_one, Matrix.one_mulVec] at hEq
  simp only [Matrix.mulVec_diagonal, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, sbpDiff1_refTrapDiff_mulVec,
    sbpDiff2_refTrapDiff_mulVec, sbpEdgeDissipation_eq_sum] at hEq
  simp only [liftedPenalty2D_apply, edgeVelPenalty_apply, edgePresPenalty_apply,
    edgeNormalVel_apply, westTrace_apply, eastTrace_apply, southTrace_apply, northTrace_apply,
    refTrapWeights, Pi.zero_apply] at hEq
  norm_num [Fin.last] at hEq

/-- Counterexample witness for the duplicate $\lambda$ factor in the pressure penalty: on the
$2 \times 2$ reference trapezoidal SBP block $[-1, 1]^2$ with the identity coordinate map
($J = 1 > 0$, $S_J = 1 > 0$), true outward unit normals, material parameters $\rho = 1 > 0$,
$\lambda = 2 > 0$, state $v_1 = 0$, $v_2 = 0$, $p = 1$, and upwind exterior fluxes ($p^* = 0$,
$v^* = p / \sqrt{\rho / \lambda}$), multiplying the pressure edge penalty by an additional factor
of $\lambda$ makes the ODE energy rate strictly unequal to
$\mathcal{D}_W + \mathcal{D}_E + \mathcal{D}_S + \mathcal{D}_N$. -/
theorem erratum2_duplicateLambda_dissipation_ne :
    let lam : ℝ := 2
    let Z : ℝ := Real.sqrt (1 / lam)
    let J : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1
    let ξ₁x₁ : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1
    let ξ₁x₂ : Fin 2 × Fin 2 → ℝ := fun _ ↦ 0
    let ξ₂x₁ : Fin 2 × Fin 2 → ℝ := fun _ ↦ 0
    let ξ₂x₂ : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1
    let sJ : Fin 2 → ℝ := fun _ ↦ 1
    let v₁ : Fin 2 × Fin 2 → ℝ := 0
    let v₂ : Fin 2 × Fin 2 → ℝ := 0
    let p : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1
    let vStar : Fin 2 → ℝ := fun _ ↦ 1 / Z
    let Fv₁ := liftedPenalty2D (edgeVelPenalty refTrapWeights sJ (fun _ ↦ -1) 0 (westTrace p))
      (edgeVelPenalty refTrapWeights sJ (fun _ ↦ 1) 0 (eastTrace p))
      (edgeVelPenalty refTrapWeights sJ 0 0 (southTrace p))
      (edgeVelPenalty refTrapWeights sJ 0 0 (northTrace p))
    let Fv₂ := liftedPenalty2D (edgeVelPenalty refTrapWeights sJ 0 0 (westTrace p))
      (edgeVelPenalty refTrapWeights sJ 0 0 (eastTrace p))
      (edgeVelPenalty refTrapWeights sJ (fun _ ↦ -1) 0 (southTrace p))
      (edgeVelPenalty refTrapWeights sJ (fun _ ↦ 1) 0 (northTrace p))
    let Fp_lit := liftedPenalty2D (lam • edgePresPenalty refTrapWeights sJ vStar 0)
      (lam • edgePresPenalty refTrapWeights sJ vStar 0)
      (lam • edgePresPenalty refTrapWeights sJ vStar 0)
      (lam • edgePresPenalty refTrapWeights sJ vStar 0)
    sbpBlockEnergyRate 1 lam J refTrapWeights refTrapWeights v₁ v₂ p
      (sbpAcousticVelRHS 1 J ξ₁x₁ ξ₂x₁ refTrapWeights refTrapWeights refTrapDiff refTrapDiff p Fv₁)
      (sbpAcousticVelRHS 1 J ξ₁x₂ ξ₂x₂ refTrapWeights refTrapWeights refTrapDiff refTrapDiff p Fv₂)
      (sbpAcousticPresRHS lam J ξ₁x₁ ξ₁x₂ ξ₂x₁ ξ₂x₂ refTrapWeights refTrapWeights
        refTrapDiff refTrapDiff v₁ v₂ Fp_lit) ≠
    sbpEdgeDissipation refTrapWeights sJ 0 (westTrace p) vStar 0 +
      sbpEdgeDissipation refTrapWeights sJ 0 (eastTrace p) vStar 0 +
      sbpEdgeDissipation refTrapWeights sJ 0 (southTrace p) vStar 0 +
      sbpEdgeDissipation refTrapWeights sJ 0 (northTrace p) vStar 0 := by
  dsimp only
  intro hEq
  simp only [sbpBlockEnergyRate_def, sbpAcousticVelRHS_def, sbpAcousticPresRHS_def] at hEq
  simp only [sbpNorm2D_refTrapWeights_inv] at hEq
  simp only [sbpNorm2D_refTrapWeights_eq_one, Matrix.mul_one, Matrix.one_mulVec] at hEq
  simp only [Matrix.mulVec_diagonal, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, sbpDiff1_refTrapDiff_mulVec,
    sbpDiff2_refTrapDiff_mulVec, sbpEdgeDissipation_eq_sum] at hEq
  simp only [liftedPenalty2D_apply, edgeVelPenalty_apply, edgePresPenalty_apply,
    westTrace_apply, eastTrace_apply, southTrace_apply, northTrace_apply, refTrapWeights,
    Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hEq
  norm_num [Fin.last] at hEq
  exact (Real.sqrt_pos.mpr zero_lt_two).ne' (by linarith)

end SingleBlockEnergyAndDissipation

/-! ### 2. Exterior Boundary and Conforming Interface Dissipation -/

section ExteriorAndConformingInterfaces

/-- Acoustic material impedance $Z = \sqrt{\rho / \lambda}$. -/
noncomputable def acousticImpedance (ρ lam : ℝ) : ℝ :=
  Real.sqrt (ρ / lam)

theorem acousticImpedance_def (ρ lam : ℝ) :
    acousticImpedance ρ lam = Real.sqrt (ρ / lam) := rfl

/-- Strict positivity of `acousticImpedance` when $\rho > 0$ and $\lambda > 0$. -/
theorem acousticImpedance_pos {ρ lam : ℝ} (hρ : 0 < ρ) (hlam : 0 < lam) :
    0 < acousticImpedance ρ lam :=
  Real.sqrt_pos_of_pos (div_pos hρ hlam)

/-- Zero-pressure exterior boundary target pressure $\mathbf{p}_K^* = 0$. -/
def exteriorFluxP {m : ℕ} : Fin m → ℝ := 0

/-- Zero-pressure exterior boundary target normal velocity
$\mathbf{v}_K^* = \mathbf{v}_K + (\alpha / Z) \mathbf{p}_K$. -/
noncomputable def exteriorFluxV {m : ℕ} (α Z : ℝ) (v p : Fin m → ℝ) : Fin m → ℝ :=
  v + (α / Z) • p

theorem exteriorFluxP_def {m : ℕ} : (exteriorFluxP : Fin m → ℝ) = 0 := rfl

theorem exteriorFluxV_def {m : ℕ} (α Z : ℝ) (v p : Fin m → ℝ) :
    exteriorFluxV α Z v p = v + (α / Z) • p := rfl

@[simp, grind =]
theorem exteriorFluxP_apply {m : ℕ} (k : Fin m) : exteriorFluxP k = 0 := rfl

@[simp, grind =]
theorem exteriorFluxV_apply {m : ℕ} (α Z : ℝ) (v p : Fin m → ℝ) (k : Fin m) :
    exteriorFluxV α Z v p k = v k + (α / Z) * p k := rfl

/-- General weighted edge dissipation for the zero-pressure exterior boundary flux evaluates to
$-(\alpha / Z) \mathbf{p}^T W \mathbf{p}$. -/
theorem weightedEdgeDissipation_exterior {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (α Z : ℝ) (v p : Fin m → ℝ) :
    weightedEdgeDissipation W v p (exteriorFluxV α Z v p) exteriorFluxP =
      -(α / Z) * (p ⬝ᵥ (W *ᵥ p)) := by
  rw [weightedEdgeDissipation_def, exteriorFluxP_def, exteriorFluxV_def, Matrix.mulVec_zero,
    dotProduct_zero, add_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

/-- Non-positivity of `weightedEdgeDissipation` for exterior boundary fluxes when $W$ is positive
semidefinite, $\alpha \ge 0$, and $Z > 0$. -/
theorem weightedEdgeDissipation_exterior_nonpos {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : W.PosSemidef) {α Z : ℝ} (hα : 0 ≤ α) (hZ : 0 < Z) (v p : Fin m → ℝ) :
    weightedEdgeDissipation W v p (exteriorFluxV α Z v p) exteriorFluxP ≤ 0 := by
  rw [weightedEdgeDissipation_exterior]
  have hquad : 0 ≤ p ⬝ᵥ (W *ᵥ p) := hW.dotProduct_mulVec_nonneg p
  have hcoef : 0 ≤ α / Z := div_nonneg hα hZ.le
  linarith [mul_nonneg hcoef hquad]

/-- Diagonal SBP edge dissipation for the zero-pressure exterior boundary flux:
$\mathcal{D}_K = -(\alpha / Z) \mathbf{p}_K^T \mathbf{H}_K \mathbf{S}_{JK} \mathbf{p}_K$. -/
theorem sbpEdgeDissipation_exterior {m : ℕ} (h sJ : Fin m → ℝ) (α Z : ℝ) (v p : Fin m → ℝ) :
    sbpEdgeDissipation h sJ v p (exteriorFluxV α Z v p) exteriorFluxP =
      -(α / Z) * (p ⬝ᵥ ((Matrix.diagonal h * Matrix.diagonal sJ) *ᵥ p)) :=
  weightedEdgeDissipation_exterior (Matrix.diagonal h * Matrix.diagonal sJ) α Z v p

/-- Non-positivity of `sbpEdgeDissipation` for exterior boundary fluxes when $\alpha \ge 0$,
$Z > 0$, $h_i \ge 0$, and $S_{J,i} \ge 0$. -/
theorem sbpEdgeDissipation_exterior_nonpos {m : ℕ} {h sJ : Fin m → ℝ} {α Z : ℝ}
    (hα : 0 ≤ α) (hZ : 0 < Z) (hh : ∀ i, 0 ≤ h i) (hsJ : ∀ i, 0 ≤ sJ i)
    (v p : Fin m → ℝ) :
    sbpEdgeDissipation h sJ v p (exteriorFluxV α Z v p) exteriorFluxP ≤ 0 := by
  rw [sbpEdgeDissipation_exterior, Matrix.diagonal_mul_diagonal]
  have hquad : 0 ≤ p ⬝ᵥ (Matrix.diagonal (fun i ↦ h i * sJ i) *ᵥ p) := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hsq : 0 ≤ p i * p i := mul_self_nonneg (p i)
    have hw : 0 ≤ h i * sJ i := mul_nonneg (hh i) (hsJ i)
    nlinarith
  have hcoef : 0 ≤ α / Z := div_nonneg hα hZ.le
  linarith [mul_nonneg hcoef hquad]

/-- Central exterior boundary fluxes ($\alpha = 0$) conserve energy ($\mathcal{D}_K = 0$). -/
@[simp, grind =]
theorem sbpEdgeDissipation_exterior_zero {m : ℕ} (h sJ : Fin m → ℝ) (Z : ℝ) (v p : Fin m → ℝ) :
    sbpEdgeDissipation h sJ v p (exteriorFluxV 0 Z v p) exteriorFluxP = 0 := by
  rw [sbpEdgeDissipation_exterior]
  simp

/-- Single-block energy stability when all four edges enforce the zero-pressure exterior boundary
condition with non-negative upwind parameters $\alpha_W, \alpha_E, \alpha_S, \alpha_N \ge 0$. -/
theorem hasDerivAt_sbpBlockEnergy_exterior_nonpos {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
    {ρ lam αW αE αS αN : ℝ} (hρ : 0 < ρ) (hlam : 0 < lam)
    (hαW : 0 ≤ αW) (hαE : 0 ≤ αE) (hαS : 0 ≤ αS) (hαN : 0 ≤ αN)
    {J ξ₁x₁ ξ₁x₂ ξ₂x₁ ξ₂x₂ : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ} (hJ : ∀ q, 0 < J q)
    {h₁ : Fin (N₁ + 1) → ℝ} {h₂ : Fin (N₂ + 1) → ℝ}
    {D₁ : Matrix (Fin (N₁ + 1)) (Fin (N₁ + 1)) ℝ}
    {D₂ : Matrix (Fin (N₂ + 1)) (Fin (N₂ + 1)) ℝ}
    (hD₁ : IsDiagSBPOperator h₁ D₁) (hD₂ : IsDiagSBPOperator h₂ D₂)
    {sJW n₁W n₂W sJE n₁E n₂E : Fin (N₂ + 1) → ℝ}
    {sJS n₁S n₂S sJN n₁N n₂N : Fin (N₁ + 1) → ℝ}
    (hsJW : ∀ l, 0 ≤ sJW l) (hsJE : ∀ l, 0 ≤ sJE l)
    (hsJS : ∀ k, 0 ≤ sJS k) (hsJN : ∀ k, 0 ≤ sJN k)
    (hJW₁ : ∀ l, J (0, l) * ξ₁x₁ (0, l) = -n₁W l * sJW l)
    (hJW₂ : ∀ l, J (0, l) * ξ₁x₂ (0, l) = -n₂W l * sJW l)
    (hJE₁ : ∀ l, J (Fin.last N₁, l) * ξ₁x₁ (Fin.last N₁, l) = n₁E l * sJE l)
    (hJE₂ : ∀ l, J (Fin.last N₁, l) * ξ₁x₂ (Fin.last N₁, l) = n₂E l * sJE l)
    (hJS₁ : ∀ k, J (k, 0) * ξ₂x₁ (k, 0) = -n₁S k * sJS k)
    (hJS₂ : ∀ k, J (k, 0) * ξ₂x₂ (k, 0) = -n₂S k * sJS k)
    (hJN₁ : ∀ k, J (k, Fin.last N₂) * ξ₂x₁ (k, Fin.last N₂) = n₁N k * sJN k)
    (hJN₂ : ∀ k, J (k, Fin.last N₂) * ξ₂x₂ (k, Fin.last N₂) = n₂N k * sJN k)
    {v₁ v₂ p : ℝ → Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ}
    {v₁' v₂' p' : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ} {t : ℝ}
    (hv₁ : HasDerivAt v₁ v₁' t) (hv₂ : HasDerivAt v₂ v₂' t) (hp : HasDerivAt p p' t)
    (hv₁_eq : v₁' = sbpAcousticVelRHS ρ J ξ₁x₁ ξ₂x₁ h₁ h₂ D₁ D₂ (p t)
      (liftedPenalty2D
        (edgeVelPenalty h₂ sJW n₁W exteriorFluxP (westTrace (p t)))
        (edgeVelPenalty h₂ sJE n₁E exteriorFluxP (eastTrace (p t)))
        (edgeVelPenalty h₁ sJS n₁S exteriorFluxP (southTrace (p t)))
        (edgeVelPenalty h₁ sJN n₁N exteriorFluxP (northTrace (p t)))))
    (hv₂_eq : v₂' = sbpAcousticVelRHS ρ J ξ₁x₂ ξ₂x₂ h₁ h₂ D₁ D₂ (p t)
      (liftedPenalty2D
        (edgeVelPenalty h₂ sJW n₂W exteriorFluxP (westTrace (p t)))
        (edgeVelPenalty h₂ sJE n₂E exteriorFluxP (eastTrace (p t)))
        (edgeVelPenalty h₁ sJS n₂S exteriorFluxP (southTrace (p t)))
        (edgeVelPenalty h₁ sJN n₂N exteriorFluxP (northTrace (p t)))))
    (hp_eq : p' = sbpAcousticPresRHS lam J ξ₁x₁ ξ₁x₂ ξ₂x₁ ξ₂x₂ h₁ h₂ D₁ D₂ (v₁ t) (v₂ t)
      (liftedPenalty2D
        (edgePresPenalty h₂ sJW
          (exteriorFluxV αW (acousticImpedance ρ lam)
            (edgeNormalVel n₁W n₂W (westTrace (v₁ t)) (westTrace (v₂ t))) (westTrace (p t)))
          (edgeNormalVel n₁W n₂W (westTrace (v₁ t)) (westTrace (v₂ t))))
        (edgePresPenalty h₂ sJE
          (exteriorFluxV αE (acousticImpedance ρ lam)
            (edgeNormalVel n₁E n₂E (eastTrace (v₁ t)) (eastTrace (v₂ t))) (eastTrace (p t)))
          (edgeNormalVel n₁E n₂E (eastTrace (v₁ t)) (eastTrace (v₂ t))))
        (edgePresPenalty h₁ sJS
          (exteriorFluxV αS (acousticImpedance ρ lam)
            (edgeNormalVel n₁S n₂S (southTrace (v₁ t)) (southTrace (v₂ t))) (southTrace (p t)))
          (edgeNormalVel n₁S n₂S (southTrace (v₁ t)) (southTrace (v₂ t))))
        (edgePresPenalty h₁ sJN
          (exteriorFluxV αN (acousticImpedance ρ lam)
            (edgeNormalVel n₁N n₂N (northTrace (v₁ t)) (northTrace (v₂ t))) (northTrace (p t)))
          (edgeNormalVel n₁N n₂N (northTrace (v₁ t)) (northTrace (v₂ t)))))) :
    ∃ dEdt : ℝ,
      HasDerivAt (fun τ ↦ sbpBlockEnergy ρ lam J h₁ h₂ (v₁ τ) (v₂ τ) (p τ)) dEdt t ∧
        IsEnergyStable dEdt := by
  refine ⟨_, hasDerivAt_sbpBlockEnergy hN₁ hN₂ hρ hlam hJ hD₁ hD₂
    hJW₁ hJW₂ hJE₁ hJE₂ hJS₁ hJS₂ hJN₁ hJN₂ hv₁ hv₂ hp hv₁_eq hv₂_eq hp_eq, ?_⟩
  have hZ : 0 < acousticImpedance ρ lam := acousticImpedance_pos hρ hlam
  rw [isEnergyStable_iff]
  linarith [sbpEdgeDissipation_exterior_nonpos hαW hZ (fun j ↦ (hD₂.weight_pos j).le) hsJW
      (edgeNormalVel n₁W n₂W (westTrace (v₁ t)) (westTrace (v₂ t))) (westTrace (p t)),
    sbpEdgeDissipation_exterior_nonpos hαE hZ (fun j ↦ (hD₂.weight_pos j).le) hsJE
      (edgeNormalVel n₁E n₂E (eastTrace (v₁ t)) (eastTrace (v₂ t))) (eastTrace (p t)),
    sbpEdgeDissipation_exterior_nonpos hαS hZ (fun i ↦ (hD₁.weight_pos i).le) hsJS
      (edgeNormalVel n₁S n₂S (southTrace (v₁ t)) (southTrace (v₂ t))) (southTrace (p t)),
    sbpEdgeDissipation_exterior_nonpos hαN hZ (fun i ↦ (hD₁.weight_pos i).le) hsJN
      (edgeNormalVel n₁N n₂N (northTrace (v₁ t)) (northTrace (v₂ t))) (northTrace (p t))]

/-- Conforming interface numerical pressure flux
$\mathbf{p}^* = \frac{1}{2}(\mathbf{p}^+ + \mathbf{p}^-) +
\frac{\alpha Z}{2}(\mathbf{v}^+ + \mathbf{v}^-)$ on the minus side of an interface. -/
noncomputable def conformingFluxP {m : ℕ} (α Z : ℝ) (pM pP vM vP : Fin m → ℝ) : Fin m → ℝ :=
  (1 / 2 : ℝ) • (pP + pM) + (α * Z / 2) • (vP + vM)

/-- Conforming interface numerical normal-velocity flux
$\mathbf{v}^* = \frac{1}{2}(\mathbf{v}^- - \mathbf{v}^+) +
\frac{\alpha}{2 Z}(\mathbf{p}^- - \mathbf{p}^+)$ on the minus side of an interface. -/
noncomputable def conformingFluxV {m : ℕ} (α Z : ℝ) (pM pP vM vP : Fin m → ℝ) : Fin m → ℝ :=
  (1 / 2 : ℝ) • (vM - vP) + (α / (2 * Z)) • (pM - pP)

theorem conformingFluxP_def {m : ℕ} (α Z : ℝ) (pM pP vM vP : Fin m → ℝ) :
    conformingFluxP α Z pM pP vM vP =
      (1 / 2 : ℝ) • (pP + pM) + (α * Z / 2) • (vP + vM) := rfl

theorem conformingFluxV_def {m : ℕ} (α Z : ℝ) (pM pP vM vP : Fin m → ℝ) :
    conformingFluxV α Z pM pP vM vP =
      (1 / 2 : ℝ) • (vM - vP) + (α / (2 * Z)) • (pM - pP) := rfl

@[simp, grind =]
theorem conformingFluxP_apply {m : ℕ} (α Z : ℝ) (pM pP vM vP : Fin m → ℝ) (k : Fin m) :
    conformingFluxP α Z pM pP vM vP k =
      (1 / 2 : ℝ) * (pP k + pM k) + (α * Z / 2) * (vP k + vM k) := rfl

@[simp, grind =]
theorem conformingFluxV_apply {m : ℕ} (α Z : ℝ) (pM pP vM vP : Fin m → ℝ) (k : Fin m) :
    conformingFluxV α Z pM pP vM vP k =
      (1 / 2 : ℝ) * (vM k - vP k) + (α / (2 * Z)) * (pM k - pP k) := rfl

/-- Symmetry of the conforming pressure flux under swapping the minus and plus interface sides. -/
theorem conformingFluxP_swap {m : ℕ} (α Z : ℝ) (pM pP vM vP : Fin m → ℝ) :
    conformingFluxP α Z pP pM vP vM = conformingFluxP α Z pM pP vM vP := by
  ext k
  simp only [conformingFluxP_apply]
  ring

/-- Skew-symmetry of the conforming normal-velocity flux under swapping the minus and plus
interface sides (reflecting opposite outward unit normals across the interface). -/
theorem conformingFluxV_swap {m : ℕ} (α Z : ℝ) (pM pP vM vP : Fin m → ℝ) :
    conformingFluxV α Z pP pM vP vM = -conformingFluxV α Z pM pP vM vP := by
  ext k
  simp only [conformingFluxV_apply, Pi.neg_apply]
  ring

/-- Minus-side weighted edge dissipation under conforming interface fluxes for any symmetric
weight matrix $W$:
$\mathcal{D}^- = -\frac{1}{2} (\mathbf{v}^-)^T W \mathbf{p}^+ -
\frac{\alpha Z}{2} (\mathbf{v}^-)^T W (\mathbf{v}^+ + \mathbf{v}^-) +
\frac{1}{2} (\mathbf{p}^-)^T W \mathbf{v}^+ +
\frac{\alpha}{2 Z} (\mathbf{p}^-)^T W (\mathbf{p}^+ - \mathbf{p}^-)$. -/
theorem weightedEdgeDissipation_conforming_minus {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : W.IsSymm) (α Z : ℝ) (pM pP vM vP : Fin m → ℝ) :
    weightedEdgeDissipation W vM pM
      (conformingFluxV α Z pM pP vM vP) (conformingFluxP α Z pM pP vM vP) =
    -(1 / 2 : ℝ) * (vM ⬝ᵥ (W *ᵥ pP)) - (α * Z / 2) * (vM ⬝ᵥ (W *ᵥ (vP + vM))) +
      (1 / 2 : ℝ) * (pM ⬝ᵥ (W *ᵥ vP)) + (α / (2 * Z)) * (pM ⬝ᵥ (W *ᵥ (pP - pM))) := by
  have hsym_vMpM : vM ⬝ᵥ (W *ᵥ pM) = pM ⬝ᵥ (W *ᵥ vM) := by
    rw [← Matrix.dotProduct_transpose_mulVec, hW.eq]
  have hsym_vStar :
      conformingFluxV α Z pM pP vM vP ⬝ᵥ (W *ᵥ pM) =
        pM ⬝ᵥ (W *ᵥ conformingFluxV α Z pM pP vM vP) := by
    rw [← Matrix.dotProduct_transpose_mulVec, hW.eq]
  rw [weightedEdgeDissipation_def, hsym_vStar, conformingFluxP_def, conformingFluxV_def]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul,
    Matrix.mulVec_sub, dotProduct_sub]
  linarith [hsym_vMpM]

/-- Sum of minus-side and plus-side weighted edge dissipations across a conforming interface for
any symmetric weight matrix $W$: conservative coupling terms cancel identically, leaving
$-(\alpha Z / 2) (\mathbf{v}^- + \mathbf{v}^+)^T W (\mathbf{v}^- + \mathbf{v}^+) -
(\alpha / (2 Z)) (\mathbf{p}^- - \mathbf{p}^+)^T W (\mathbf{p}^- - \mathbf{p}^+)$. -/
theorem weightedEdgeDissipation_conforming_add {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : W.IsSymm) (α Z : ℝ) (pM pP vM vP : Fin m → ℝ) :
    weightedEdgeDissipation W vM pM
        (conformingFluxV α Z pM pP vM vP) (conformingFluxP α Z pM pP vM vP) +
      weightedEdgeDissipation W vP pP
        (conformingFluxV α Z pP pM vP vM) (conformingFluxP α Z pP pM vP vM) =
    -(α * Z / 2) * ((vM + vP) ⬝ᵥ (W *ᵥ (vM + vP))) -
      (α / (2 * Z)) * ((pM - pP) ⬝ᵥ (W *ᵥ (pM - pP))) := by
  rw [weightedEdgeDissipation_conforming_minus hW α Z pM pP vM vP,
    weightedEdgeDissipation_conforming_minus hW α Z pP pM vP vM]
  have hsym1 : pP ⬝ᵥ (W *ᵥ vM) = vM ⬝ᵥ (W *ᵥ pP) := by
    rw [← Matrix.dotProduct_transpose_mulVec, hW.eq]
  have hsym2 : pM ⬝ᵥ (W *ᵥ vP) = vP ⬝ᵥ (W *ᵥ pM) := by
    rw [← Matrix.dotProduct_transpose_mulVec, hW.eq]
  have hv_comm : vP + vM = vM + vP := add_comm vP vM
  rw [hv_comm]
  simp only [add_dotProduct, sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub]
  linarith [hsym1, hsym2]

/-- Non-positivity of total weighted conforming interface dissipation when $W$ is positive
semidefinite, $\alpha \ge 0$, and $Z > 0$. -/
theorem weightedEdgeDissipation_conforming_add_nonpos {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : W.PosSemidef) {α Z : ℝ} (hα : 0 ≤ α) (hZ : 0 < Z) (pM pP vM vP : Fin m → ℝ) :
    weightedEdgeDissipation W vM pM
        (conformingFluxV α Z pM pP vM vP) (conformingFluxP α Z pM pP vM vP) +
      weightedEdgeDissipation W vP pP
        (conformingFluxV α Z pP pM vP vM) (conformingFluxP α Z pP pM vP vM) ≤ 0 := by
  rw [weightedEdgeDissipation_conforming_add hW.isHermitian.isSymm]
  have hq1 : 0 ≤ (vM + vP) ⬝ᵥ (W *ᵥ (vM + vP)) := hW.dotProduct_mulVec_nonneg (vM + vP)
  have hq2 : 0 ≤ (pM - pP) ⬝ᵥ (W *ᵥ (pM - pP)) := hW.dotProduct_mulVec_nonneg (pM - pP)
  have hc1 : 0 ≤ α * Z / 2 := div_nonneg (mul_nonneg hα hZ.le) zero_le_two
  have hc2 : 0 ≤ α / (2 * Z) := div_nonneg hα (mul_nonneg zero_le_two hZ.le)
  linarith [mul_nonneg hc1 hq1, mul_nonneg hc2 hq2]

/-- Central conforming interface fluxes ($\alpha = 0$) conserve interface energy exactly. -/
@[simp, grind =]
theorem weightedEdgeDissipation_conforming_add_zero {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : W.IsSymm) (Z : ℝ) (pM pP vM vP : Fin m → ℝ) :
    weightedEdgeDissipation W vM pM
        (conformingFluxV 0 Z pM pP vM vP) (conformingFluxP 0 Z pM pP vM vP) +
      weightedEdgeDissipation W vP pP
        (conformingFluxV 0 Z pP pM vP vM) (conformingFluxP 0 Z pP pM vP vM) = 0 := by
  rw [weightedEdgeDissipation_conforming_add hW]
  simp

/-- Conforming interface dissipation identity specialized to diagonal SBP edge weights
$\mathbf{H} \mathbf{S}_J$. -/
theorem sbpEdgeDissipation_conforming_add {m : ℕ} (h sJ : Fin m → ℝ) (α Z : ℝ)
    (pM pP vM vP : Fin m → ℝ) :
    sbpEdgeDissipation h sJ vM pM
        (conformingFluxV α Z pM pP vM vP) (conformingFluxP α Z pM pP vM vP) +
      sbpEdgeDissipation h sJ vP pP
        (conformingFluxV α Z pP pM vP vM) (conformingFluxP α Z pP pM vP vM) =
    -(α * Z / 2) * ((vM + vP) ⬝ᵥ ((Matrix.diagonal h * Matrix.diagonal sJ) *ᵥ (vM + vP))) -
      (α / (2 * Z)) * ((pM - pP) ⬝ᵥ ((Matrix.diagonal h * Matrix.diagonal sJ) *ᵥ (pM - pP))) := by
  have hsym : (Matrix.diagonal h * Matrix.diagonal sJ).IsSymm := by
    rw [Matrix.diagonal_mul_diagonal]
    exact Matrix.isSymm_diagonal _
  exact weightedEdgeDissipation_conforming_add hsym α Z pM pP vM vP

/-- Non-positivity of diagonal SBP conforming interface dissipation when $\alpha \ge 0$, $Z > 0$,
$h_i \ge 0$, and $S_{J,i} \ge 0$. -/
theorem sbpEdgeDissipation_conforming_add_nonpos {m : ℕ} {h sJ : Fin m → ℝ} {α Z : ℝ}
    (hα : 0 ≤ α) (hZ : 0 < Z) (hh : ∀ i, 0 ≤ h i) (hsJ : ∀ i, 0 ≤ sJ i)
    (pM pP vM vP : Fin m → ℝ) :
    sbpEdgeDissipation h sJ vM pM
        (conformingFluxV α Z pM pP vM vP) (conformingFluxP α Z pM pP vM vP) +
      sbpEdgeDissipation h sJ vP pP
        (conformingFluxV α Z pP pM vP vM) (conformingFluxP α Z pP pM vP vM) ≤ 0 := by
  rw [sbpEdgeDissipation_conforming_add, Matrix.diagonal_mul_diagonal]
  have hquad (u : Fin m → ℝ) : 0 ≤ u ⬝ᵥ (Matrix.diagonal (fun i ↦ h i * sJ i) *ᵥ u) := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hsq : 0 ≤ u i * u i := mul_self_nonneg (u i)
    have hw : 0 ≤ h i * sJ i := mul_nonneg (hh i) (hsJ i)
    nlinarith
  have hc1 : 0 ≤ α * Z / 2 := div_nonneg (mul_nonneg hα hZ.le) zero_le_two
  have hc2 : 0 ≤ α / (2 * Z) := div_nonneg hα (mul_nonneg zero_le_two hZ.le)
  linarith [mul_nonneg hc1 (hquad (vM + vP)), mul_nonneg hc2 (hquad (pM - pP))]

end ExteriorAndConformingInterfaces

end Papers.arxiv_1410_5746
