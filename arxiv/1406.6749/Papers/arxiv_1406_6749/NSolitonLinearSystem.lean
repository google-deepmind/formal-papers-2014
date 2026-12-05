module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyi Zhu, Yonghui Kuang, "Cusp solitons to
   the long-short waves equation and the $\bar\partial$-dressing method", arXiv:1406.6749,
   https://arxiv.org/abs/1406.6749, DOI: https://doi.org/10.1016/S0034-4877(15)30003-3. Original
   paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1406_6749.MatrixSplitting
public import Papers.arxiv_1406_6749.CauchyBinetMinors

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Topology.Instances.Matrix

/-!
# $N$-Soliton Linear System, Explicit Dressing Matrix, and Hermitian Reduction

This module formalizes the discrete $N$-soliton algebraic linear system, the $3 \times 3$
rational dressing wave matrix $\psi(z)$, the Sherman–Morrison–Woodbury and rank-one determinant
representations of $(u, v, w)$, and the unconditional Hermitian conjugation identities from
Section 4 of Junyi Zhu and Yonghui Kuang, *Cusp solitons to the long-short waves equation and
the $\bar\partial$-dressing method* (`arXiv:1406.6749`).

## Main declarations

All declarations reside in `Papers.arxiv_1406_6749` and depend only on standard Lean axioms:

- **Discrete phases and derivatives**: `solitonPhaseG`, `solitonPhaseH`,
  `hasDerivAt_solitonPhaseG_x`, `hasDerivAt_solitonPhaseG_t`, `hasDerivAt_solitonPhaseH_x`,
  `hasDerivAt_solitonPhaseH_t`, `solitonPhaseH_eq_star_solitonPhaseG`,
  `solitonPhaseG_eq_exp_neg_add_I_mul`.
- **Cauchy vectors, system matrices, and explicit inverse solutions**: `solitonCalG`,
  `solitonCalGtilde`, `solitonMtilde`, `solitonM`, `solitonN`, `solitonPhiHat`,
  `solitonPsi12Tilde`, `solitonPsi12Hat`, `solitonPsi22Tilde`, `solitonU`, `solitonV`,
  `solitonW`, `solitonPsi`.
- **System equivalences, $\mathcal{A}$-symmetry, and Cauchy–Binet ratios**:
  `solitonPhiHat_vec_eq_iff`, `solitonPsi12_vec_eq_iff`, `solitonPsi22_vec_eq_iff`,
  `solitonPhiHat_eq_sub_vecMul`, `solitonPsi12_solves_system`, `solitonPsi_eval_eq`,
  `flipMatrix_mul_solitonPsi_mul_flipMatrix`, `solitonU_eq_neg_I_mul_det_sub_div`,
  `solitonU_eq_neg_I_mul_cauchyBinet_div`, `solitonV_eq_det_sub_div_sub`,
  `det_one_add_solitonM_add_vecMulVec_sub_eq`.
- **Hermitian reduction**: `diagonal_star_mul_one_add_solitonMtilde_conjTranspose`,
  `det_one_sub_solitonN_eq_star_det_one_add_solitonM`, `solitonW_eq_sigma_star_solitonU`,
  `det_one_sub_solitonN_add_vecMulVec_sub_eq_neg_star`, `solitonV_eq_two_re`.

## Source correspondence

- Section 3 (`\label{c14}`, first symmetry): `flipMatrix_mul_solitonPsi_mul_flipMatrix`.
- Section 4 (`\label{d2}`–`\label{d12}`): `solitonPhaseG`, `solitonPhaseH`, `solitonU`,
  `solitonV`, `solitonW`, `solitonPsi`, `solitonPhiHat_vec_eq_iff`, `solitonPsi12_vec_eq_iff`,
  `solitonPsi_eval_eq`, `solitonU_eq_neg_I_mul_det_sub_div`, `solitonV_eq_det_sub_div_sub`.
- Section 4 (`\label{d21}`–`\label{d30}`): `det_one_add_solitonMtilde_eq_det_one_add_solitonM`,
  `solitonU_eq_neg_I_mul_cauchyBinet_div`, `det_one_add_solitonM_add_vecMulVec_sub_eq`,
  `det_one_sub_solitonN_eq_star_det_one_add_solitonM`,
  `det_one_sub_solitonN_add_vecMulVec_sub_eq_neg_star`, `solitonV_eq_two_re`.

## Formalization Notes

- In `\label{d7}` (line 270 of `cusp_LSW.tex`), `\phi(k_j) = 1 + \sum_{n,m} \dots` is printed
  with `+`, whereas substituting `\label{d6}` gives `-`, matching `\hat\phi = E - \hat\phi
  (\tilde{G} - G) H` in `\label{d8}` (line 287).
-/

public section
noncomputable section
namespace Papers.arxiv_1406_6749
open Matrix

section Phases
variable {N : ℕ}

/-- Discrete spatial-temporal phase `g_j(x, t) = exp(i (k_j x - k_j^2 t + ξ_j))`. -/
def solitonPhaseG (k ξ : Fin N → ℂ) (x t : ℝ) (j : Fin N) : ℂ :=
  Complex.exp (Complex.I * (k j * x - k j ^ 2 * t + ξ j))
/-- Definitional expansion of `solitonPhaseG`. -/
theorem solitonPhaseG_def (k ξ : Fin N → ℂ) : solitonPhaseG k ξ = fun (x t : ℝ) j ↦
    Complex.exp (Complex.I * (k j * x - k j ^ 2 * t + ξ j)) := by rfl
/-- Evaluation of `solitonPhaseG`. -/
@[simp, grind =] theorem solitonPhaseG_apply (k ξ : Fin N → ℂ) (x t : ℝ) (j : Fin N) :
    solitonPhaseG k ξ x t j = Complex.exp (Complex.I * (k j * x - k j ^ 2 * t + ξ j)) := by rfl
/-- `solitonPhaseG` never vanishes. -/
theorem solitonPhaseG_ne_zero (k ξ : Fin N → ℂ) (x t : ℝ) (j : Fin N) :
    solitonPhaseG k ξ x t j ≠ 0 := Complex.exp_ne_zero _

private lemma hasDerivAt_cexp_lin (a b c : ℂ) (x : ℝ) :
    HasDerivAt (fun x' : ℝ ↦ Complex.exp (a * (b * x' + c)))
      (a * b * Complex.exp (a * (b * x + c))) x := by
  have hlin : HasDerivAt (fun x' : ℝ ↦ ((x' : ℂ))) (1 : ℂ) x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have harg : HasDerivAt (fun x' : ℝ ↦ a * (b * x' + c)) (a * b) x := by
    convert ((hlin.const_mul b).add_const c).const_mul a using 1; ring
  convert harg.cexp using 1; ring
/-- Spatial `HasDerivAt` of `solitonPhaseG`: `g_{j,x} = i k_j g_j`. -/
theorem hasDerivAt_solitonPhaseG_x (k ξ : Fin N → ℂ) (x t : ℝ) (j : Fin N) :
    HasDerivAt (fun x' ↦ solitonPhaseG k ξ x' t j)
      (Complex.I * k j * solitonPhaseG k ξ x t j) x := by
  convert hasDerivAt_cexp_lin Complex.I (k j) (-k j ^ 2 * t + ξ j) x using 1 <;>
    (try ext) <;> rw [solitonPhaseG_apply] <;> ring_nf
/-- Spatial derivative of `solitonPhaseG`. -/
theorem deriv_solitonPhaseG_x (k ξ : Fin N → ℂ) (x t : ℝ) (j : Fin N) :
    deriv (fun x' ↦ solitonPhaseG k ξ x' t j) x =
      Complex.I * k j * solitonPhaseG k ξ x t j := (hasDerivAt_solitonPhaseG_x k ξ x t j).deriv
/-- Temporal `HasDerivAt` of `solitonPhaseG`: `g_{j,t} = -i k_j^2 g_j`. -/
theorem hasDerivAt_solitonPhaseG_t (k ξ : Fin N → ℂ) (x t : ℝ) (j : Fin N) :
    HasDerivAt (fun t' ↦ solitonPhaseG k ξ x t' j)
      (-Complex.I * k j ^ 2 * solitonPhaseG k ξ x t j) t := by
  convert hasDerivAt_cexp_lin Complex.I (-k j ^ 2) (k j * x + ξ j) t using 1 <;>
    (try ext) <;> rw [solitonPhaseG_apply] <;> ring_nf
/-- Temporal derivative of `solitonPhaseG`. -/
theorem deriv_solitonPhaseG_t (k ξ : Fin N → ℂ) (x t : ℝ) (j : Fin N) :
    deriv (fun t' ↦ solitonPhaseG k ξ x t' j) t = -Complex.I * k j ^ 2 *
      solitonPhaseG k ξ x t j := (hasDerivAt_solitonPhaseG_t k ξ x t j).deriv
/-- Discrete spatial-temporal phase `h_j(x, t) = exp(-i (l_j x - l_j^2 t + η_j))`. -/
def solitonPhaseH (l η : Fin N → ℂ) (x t : ℝ) (j : Fin N) : ℂ :=
  Complex.exp (-Complex.I * (l j * x - l j ^ 2 * t + η j))
/-- Definitional expansion of `solitonPhaseH`. -/
theorem solitonPhaseH_def (l η : Fin N → ℂ) : solitonPhaseH l η = fun (x t : ℝ) j ↦
    Complex.exp (-Complex.I * (l j * x - l j ^ 2 * t + η j)) := by rfl
/-- Evaluation of `solitonPhaseH`. -/
@[simp, grind =] theorem solitonPhaseH_apply (l η : Fin N → ℂ) (x t : ℝ) (j : Fin N) :
    solitonPhaseH l η x t j = Complex.exp (-Complex.I * (l j * x - l j ^ 2 * t + η j)) := by rfl
/-- `solitonPhaseH` never vanishes. -/
theorem solitonPhaseH_ne_zero (l η : Fin N → ℂ) (x t : ℝ) (j : Fin N) :
    solitonPhaseH l η x t j ≠ 0 := Complex.exp_ne_zero _
/-- Spatial `HasDerivAt` of `solitonPhaseH`: `h_{j,x} = -i l_j h_j`. -/
theorem hasDerivAt_solitonPhaseH_x (l η : Fin N → ℂ) (x t : ℝ) (j : Fin N) :
    HasDerivAt (fun x' ↦ solitonPhaseH l η x' t j)
      (-Complex.I * l j * solitonPhaseH l η x t j) x := by
  convert hasDerivAt_cexp_lin (-Complex.I) (l j) (-l j ^ 2 * t + η j) x using 1 <;>
    (try ext) <;> rw [solitonPhaseH_apply] <;> ring_nf
/-- Spatial derivative of `solitonPhaseH`. -/
theorem deriv_solitonPhaseH_x (l η : Fin N → ℂ) (x t : ℝ) (j : Fin N) :
    deriv (fun x' ↦ solitonPhaseH l η x' t j) x =
      -Complex.I * l j * solitonPhaseH l η x t j := (hasDerivAt_solitonPhaseH_x l η x t j).deriv
/-- Temporal `HasDerivAt` of `solitonPhaseH`: `h_{j,t} = i l_j^2 h_j`. -/
theorem hasDerivAt_solitonPhaseH_t (l η : Fin N → ℂ) (x t : ℝ) (j : Fin N) :
    HasDerivAt (fun t' ↦ solitonPhaseH l η x t' j)
      (Complex.I * l j ^ 2 * solitonPhaseH l η x t j) t := by
  convert hasDerivAt_cexp_lin (-Complex.I) (-l j ^ 2) (l j * x + η j) t using 1 <;>
    (try ext) <;> rw [solitonPhaseH_apply] <;> ring_nf
/-- Temporal derivative of `solitonPhaseH`. -/
theorem deriv_solitonPhaseH_t (l η : Fin N → ℂ) (x t : ℝ) (j : Fin N) :
    deriv (fun t' ↦ solitonPhaseH l η x t' j) t = Complex.I * l j ^ 2 *
      solitonPhaseH l η x t j := (hasDerivAt_solitonPhaseH_t l η x t j).deriv
/-- Hermitian conjugation of discrete phases when `l j = conj (k j)` and `η j = conj (ξ j)`. -/
theorem solitonPhaseH_eq_star_solitonPhaseG {k ξ l η : Fin N → ℂ} {j : Fin N}
    (hl : l j = starRingEnd ℂ (k j)) (hη : η j = starRingEnd ℂ (ξ j)) (x t : ℝ) :
    solitonPhaseH l η x t j = starRingEnd ℂ (solitonPhaseG k ξ x t j) := by
  rw [solitonPhaseH_apply, solitonPhaseG_apply, ← Complex.exp_conj]
  congr 1; simp [hl, hη, Complex.conj_I, Complex.conj_ofReal]
/-- Scaled Hermitian relation `(σ : ℂ) * h_j = (σ : ℂ) * conj g_j`. -/
theorem sigma_mul_solitonPhaseH_eq_sigma_mul_star_solitonPhaseG (σ : ℝ) {k ξ l η : Fin N → ℂ}
    {j : Fin N} (hl : l j = starRingEnd ℂ (k j)) (hη : η j = starRingEnd ℂ (ξ j)) (x t : ℝ) :
    (σ : ℂ) * solitonPhaseH l η x t j = (σ : ℂ) * starRingEnd ℂ (solitonPhaseG k ξ x t j) := by
  rw [solitonPhaseH_eq_star_solitonPhaseG hl hη]
/-- Real-imaginary decomposition `g_j(x, t) = exp(-z_j + i φ_j)`. -/
theorem solitonPhaseG_eq_exp_neg_add_I_mul {k ξ : Fin N → ℂ} {j : Fin N} {ξ₀ η₀ φ₀ z₀ : ℝ}
    (hk : k j = (ξ₀ : ℂ) + Complex.I * η₀) (hξ : ξ j = (φ₀ : ℂ) + Complex.I * z₀) (x t : ℝ) :
    solitonPhaseG k ξ x t j = Complex.exp (-((η₀ * x - 2 * ξ₀ * η₀ * t + z₀ : ℝ) : ℂ) +
      Complex.I * ((ξ₀ * x - (ξ₀ ^ 2 - η₀ ^ 2) * t + φ₀ : ℝ) : ℂ)) := by
  rw [solitonPhaseG_apply, hk, hξ]; congr 1; push_cast; ring_nf; simp [Complex.I_sq]; ring
end Phases

section LinearSystem
variable {N : ℕ}

/-- Column-sum Cauchy vector `\mathcal{G}_j = ∑ n, g_n / (k_n - l_j)`. -/
def solitonCalG (k l g : Fin N → ℂ) (j : Fin N) : ℂ := ∑ n : Fin N, g n / (k n - l j)
/-- Definitional expansion of `solitonCalG`. -/
theorem solitonCalG_def (k l g : Fin N → ℂ) :
    solitonCalG k l g = fun j ↦ ∑ n : Fin N, g n / (k n - l j) := by rfl
/-- Evaluation of `solitonCalG`. -/
@[simp, grind =] theorem solitonCalG_apply (k l g : Fin N → ℂ) (j : Fin N) :
    solitonCalG k l g j = ∑ n : Fin N, g n / (k n - l j) := by rfl
/-- Column-sum Cauchy vector `\tilde{\mathcal{G}}_j = ∑ n, g_n / (k_n + l_j)`. -/
def solitonCalGtilde (k l g : Fin N → ℂ) (j : Fin N) : ℂ := ∑ n : Fin N, g n / (k n + l j)
/-- Definitional expansion of `solitonCalGtilde`. -/
theorem solitonCalGtilde_def (k l g : Fin N → ℂ) :
    solitonCalGtilde k l g = fun j ↦ ∑ n : Fin N, g n / (k n + l j) := by rfl
/-- Evaluation of `solitonCalGtilde`. -/
@[simp, grind =] theorem solitonCalGtilde_apply (k l g : Fin N → ℂ) (j : Fin N) :
    solitonCalGtilde k l g j = ∑ n : Fin N, g n / (k n + l j) := by rfl
/-- Vector-matrix identity `(1, ..., 1) ᵥ* G = \mathcal{G}`. -/
theorem ones_vecMul_solitonG (k l g : Fin N → ℂ) :
    (fun _ : Fin N ↦ (1 : ℂ)) ᵥ* solitonG k l g = solitonCalG k l g := by
  ext j; simp [vecMul, dotProduct]
/-- Vector-matrix identity `(1, ..., 1) ᵥ* \tilde{G} = \tilde{\mathcal{G}}`. -/
theorem ones_vecMul_solitonGtilde (k l g : Fin N → ℂ) :
    (fun _ : Fin N ↦ (1 : ℂ)) ᵥ* solitonGtilde k l g = solitonCalGtilde k l g := by
  ext j; simp [vecMul, dotProduct]
/-- The `N × N` soliton system matrix `\tilde{M} = \tilde{H} H = (\tilde{G} - G) H`. -/
def solitonMtilde (k l g h : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  solitonHtilde k l g * solitonH k l h
/-- Definitional expansion of `solitonMtilde`. -/
theorem solitonMtilde_def (k l g h : Fin N → ℂ) :
    solitonMtilde k l g h = solitonHtilde k l g * solitonH k l h := by rfl
/-- Entry evaluation of `solitonMtilde`. -/
@[simp, grind =] theorem solitonMtilde_apply (k l g h : Fin N → ℂ) (n j : Fin N) :
    solitonMtilde k l g h n j =
      ∑ m : Fin N, (g n / (k n + l m) - g n / (k n - l m)) * (h m / (l m - k j)) := by
  rw [solitonMtilde_def, Matrix.mul_apply]; simp only [solitonHtilde_apply, solitonH_apply]
/-- The `N × N` dual soliton system matrix `M = H \tilde{H} = H (\tilde{G} - G)`. -/
def solitonM (k l g h : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  solitonH k l h * solitonHtilde k l g
/-- Definitional expansion of `solitonM`. -/
theorem solitonM_def (k l g h : Fin N → ℂ) :
    solitonM k l g h = solitonH k l h * solitonHtilde k l g := by rfl
/-- Entry evaluation of `solitonM`. -/
@[simp, grind =] theorem solitonM_apply (k l g h : Fin N → ℂ) (m j : Fin N) :
    solitonM k l g h m j =
      ∑ n : Fin N, (h m / (l m - k n)) * (g n / (k n + l j) - g n / (k n - l j)) := by
  rw [solitonM_def, Matrix.mul_apply]; simp only [solitonH_apply, solitonHtilde_apply]
/-- The `N × N` sum soliton system matrix `N = H (\tilde{G} + G)`. -/
def solitonN (k l g h : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  solitonH k l h * (solitonGtilde k l g + solitonG k l g)
/-- Definitional expansion of `solitonN`. -/
theorem solitonN_def (k l g h : Fin N → ℂ) :
    solitonN k l g h = solitonH k l h * (solitonGtilde k l g + solitonG k l g) := by rfl
/-- Entry evaluation of `solitonN`. -/
@[simp, grind =] theorem solitonN_apply (k l g h : Fin N → ℂ) (m j : Fin N) :
    solitonN k l g h m j =
      ∑ n : Fin N, (h m / (l m - k n)) * (g n / (k n + l j) + g n / (k n - l j)) := by
  rw [solitonN_def, Matrix.mul_apply]; simp [solitonH_apply, solitonGtilde_apply, solitonG_apply]
/-- Sylvester determinant equality `(1 + \tilde{M}).det = (1 + M).det`. -/
theorem det_one_add_solitonMtilde_eq_det_one_add_solitonM (k l g h : Fin N → ℂ) :
    (1 + solitonMtilde k l g h).det = (1 + solitonM k l g h).det := by
  rw [solitonMtilde_def, solitonM_def]; exact det_one_add_solitonHtilde_mul_solitonH k l g h
/-- Explicit row-vector solution `\hat{\phi} = E (I + \tilde{M})⁻¹`. -/
def solitonPhiHat (k l g h : Fin N → ℂ) : Fin N → ℂ :=
  (fun _ ↦ 1) ᵥ* (1 + solitonMtilde k l g h)⁻¹
/-- Definitional expansion of `solitonPhiHat`. -/
theorem solitonPhiHat_def (k l g h : Fin N → ℂ) :
    solitonPhiHat k l g h = (fun _ ↦ 1) ᵥ* (1 + solitonMtilde k l g h)⁻¹ := by rfl
/-- Evaluation of `solitonPhiHat`. -/
@[simp, grind =] theorem solitonPhiHat_apply (k l g h : Fin N → ℂ) (n : Fin N) :
    solitonPhiHat k l g h n = ((fun _ ↦ 1) ᵥ* (1 + solitonMtilde k l g h)⁻¹) n := by rfl
/-- Explicit row-vector solution `\tilde{\psi}_{12}` of the coupled `(l_j, -l_j)` system. -/
def solitonPsi12Tilde (k l g h : Fin N → ℂ) : Fin N → ℂ :=
  (2 : ℂ)⁻¹ • ((solitonCalG k l g - solitonCalGtilde k l g) ᵥ* (1 + solitonM k l g h)⁻¹ -
    (solitonCalG k l g + solitonCalGtilde k l g) ᵥ* (1 - solitonN k l g h)⁻¹)
/-- Definitional expansion of `solitonPsi12Tilde`. -/
theorem solitonPsi12Tilde_def (k l g h : Fin N → ℂ) : solitonPsi12Tilde k l g h =
    (2 : ℂ)⁻¹ • ((solitonCalG k l g - solitonCalGtilde k l g) ᵥ* (1 + solitonM k l g h)⁻¹ -
      (solitonCalG k l g + solitonCalGtilde k l g) ᵥ* (1 - solitonN k l g h)⁻¹) := by rfl
/-- Evaluation of `solitonPsi12Tilde`. -/
@[simp, grind =] theorem solitonPsi12Tilde_apply (k l g h : Fin N → ℂ) (j : Fin N) :
    solitonPsi12Tilde k l g h j = (2 : ℂ)⁻¹ *
      (((solitonCalG k l g - solitonCalGtilde k l g) ᵥ* (1 + solitonM k l g h)⁻¹) j -
        ((solitonCalG k l g + solitonCalGtilde k l g) ᵥ* (1 - solitonN k l g h)⁻¹) j) := by rfl
/-- Explicit row-vector solution `\hat{\psi}_{12}` of the coupled `(l_j, -l_j)` system. -/
def solitonPsi12Hat (k l g h : Fin N → ℂ) : Fin N → ℂ :=
  -(2 : ℂ)⁻¹ • ((solitonCalG k l g - solitonCalGtilde k l g) ᵥ* (1 + solitonM k l g h)⁻¹ +
    (solitonCalG k l g + solitonCalGtilde k l g) ᵥ* (1 - solitonN k l g h)⁻¹)
/-- Definitional expansion of `solitonPsi12Hat`. -/
theorem solitonPsi12Hat_def (k l g h : Fin N → ℂ) : solitonPsi12Hat k l g h =
    -(2 : ℂ)⁻¹ • ((solitonCalG k l g - solitonCalGtilde k l g) ᵥ* (1 + solitonM k l g h)⁻¹ +
      (solitonCalG k l g + solitonCalGtilde k l g) ᵥ* (1 - solitonN k l g h)⁻¹) := by rfl
/-- Evaluation of `solitonPsi12Hat`. -/
@[simp, grind =] theorem solitonPsi12Hat_apply (k l g h : Fin N → ℂ) (j : Fin N) :
    solitonPsi12Hat k l g h j = -(2 : ℂ)⁻¹ *
      (((solitonCalG k l g - solitonCalGtilde k l g) ᵥ* (1 + solitonM k l g h)⁻¹) j +
        ((solitonCalG k l g + solitonCalGtilde k l g) ᵥ* (1 - solitonN k l g h)⁻¹) j) := by rfl
/-- Explicit row-vector solution `\tilde{\psi}_{22} = \hat{\psi}_{22} = E (I - N)⁻¹`. -/
def solitonPsi22Tilde (k l g h : Fin N → ℂ) : Fin N → ℂ := (fun _ ↦ 1) ᵥ* (1 - solitonN k l g h)⁻¹
/-- Definitional expansion of `solitonPsi22Tilde`. -/
theorem solitonPsi22Tilde_def (k l g h : Fin N → ℂ) :
    solitonPsi22Tilde k l g h = (fun _ ↦ 1) ᵥ* (1 - solitonN k l g h)⁻¹ := by rfl
/-- Evaluation of `solitonPsi22Tilde`. -/
@[simp, grind =] theorem solitonPsi22Tilde_apply (k l g h : Fin N → ℂ) (j : Fin N) :
    solitonPsi22Tilde k l g h j = ((fun _ ↦ 1) ᵥ* (1 - solitonN k l g h)⁻¹) j := by rfl
/-- Explicit `N`-soliton short-wave envelope `u = -i (\hat{\phi} ⬝ᵥ g)`. -/
def solitonU (k l g h : Fin N → ℂ) : ℂ := -Complex.I * (solitonPhiHat k l g h ⬝ᵥ g)
/-- Definitional expansion of `solitonU`. -/
theorem solitonU_def (k l g h : Fin N → ℂ) :
    solitonU k l g h = -Complex.I * (solitonPhiHat k l g h ⬝ᵥ g) := by rfl
/-- Explicit `N`-soliton long-wave amplitude `v = 2 (\tilde{\psi}_{12} ⬝ᵥ h)`. -/
def solitonV (k l g h : Fin N → ℂ) : ℂ := 2 * (solitonPsi12Tilde k l g h ⬝ᵥ h)
/-- Definitional expansion of `solitonV`. -/
theorem solitonV_def (k l g h : Fin N → ℂ) :
    solitonV k l g h = 2 * (solitonPsi12Tilde k l g h ⬝ᵥ h) := by rfl
/-- Explicit `N`-soliton auxiliary field `w = i (\tilde{\psi}_{22} ⬝ᵥ h)`. -/
def solitonW (k l g h : Fin N → ℂ) : ℂ := Complex.I * (solitonPsi22Tilde k l g h ⬝ᵥ h)
/-- Definitional expansion of `solitonW`. -/
theorem solitonW_def (k l g h : Fin N → ℂ) :
    solitonW k l g h = Complex.I * (solitonPsi22Tilde k l g h ⬝ᵥ h) := by rfl
/-- Matrix-vector form of `solitonV`. -/
theorem solitonV_eq_sub_dotProduct (k l g h : Fin N → ℂ) : solitonV k l g h =
    (((solitonCalG k l g - solitonCalGtilde k l g) ᵥ* (1 + solitonM k l g h)⁻¹ -
        (solitonCalG k l g + solitonCalGtilde k l g) ᵥ* (1 - solitonN k l g h)⁻¹) ⬝ᵥ h) := by
  rw [solitonV_def, solitonPsi12Tilde_def, smul_dotProduct, smul_eq_mul, ← mul_assoc]; norm_num
/-- Explicit `3 × 3` rational dressing matrix `ψ(z)`. -/
def solitonPsi (k l g h : Fin N → ℂ) (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let a (n : Fin N) := 1 - ∑ m, h m * solitonPsi12Hat k l g h m / (l m - k n)
  let c (n : Fin N) := -∑ m, h m * solitonPsi12Tilde k l g h m / (l m - k n)
  let b (n : Fin N) := -∑ m, h m * solitonPsi22Tilde k l g h m / (l m - k n)
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 - ∑ m, h m * solitonPsi12Hat k l g h m / (l m - z)
    else if i = 0 ∧ j = 1 then -(∑ n, g n * a n / (k n - z) + ∑ n, g n * c n / (k n + z))
    else if i = 0 ∧ j = 2 then -∑ m, h m * solitonPsi12Tilde k l g h m / (l m + z)
    else if i = 1 ∧ j = 0 then -∑ m, h m * solitonPsi22Tilde k l g h m / (l m - z)
    else if i = 1 ∧ j = 1 then 1 - (∑ n, g n * b n / (k n - z) + ∑ n, g n * b n / (k n + z))
    else if i = 1 ∧ j = 2 then -∑ m, h m * solitonPsi22Tilde k l g h m / (l m + z)
    else if i = 2 ∧ j = 0 then -∑ m, h m * solitonPsi12Tilde k l g h m / (l m - z)
    else if i = 2 ∧ j = 1 then -(∑ n, g n * a n / (k n + z) + ∑ n, g n * c n / (k n - z))
    else 1 - ∑ m, h m * solitonPsi12Hat k l g h m / (l m + z)
/-- Entry evaluation of `solitonPsi`. -/
@[simp, grind =] theorem solitonPsi_apply (k l g h : Fin N → ℂ) (z : ℂ) (i j : Fin 3) :
    solitonPsi k l g h z i j =
      let a (n : Fin N) := 1 - ∑ m, h m * solitonPsi12Hat k l g h m / (l m - k n)
      let c (n : Fin N) := -∑ m, h m * solitonPsi12Tilde k l g h m / (l m - k n)
      let b (n : Fin N) := -∑ m, h m * solitonPsi22Tilde k l g h m / (l m - k n)
      if i = 0 ∧ j = 0 then 1 - ∑ m, h m * solitonPsi12Hat k l g h m / (l m - z)
      else if i = 0 ∧ j = 1 then -(∑ n, g n * a n / (k n - z) + ∑ n, g n * c n / (k n + z))
      else if i = 0 ∧ j = 2 then -∑ m, h m * solitonPsi12Tilde k l g h m / (l m + z)
      else if i = 1 ∧ j = 0 then -∑ m, h m * solitonPsi22Tilde k l g h m / (l m - z)
      else if i = 1 ∧ j = 1 then 1 - (∑ n, g n * b n / (k n - z) + ∑ n, g n * b n / (k n + z))
      else if i = 1 ∧ j = 2 then -∑ m, h m * solitonPsi22Tilde k l g h m / (l m + z)
      else if i = 2 ∧ j = 0 then -∑ m, h m * solitonPsi12Tilde k l g h m / (l m - z)
      else if i = 2 ∧ j = 1 then -(∑ n, g n * a n / (k n + z) + ∑ n, g n * c n / (k n - z))
      else 1 - ∑ m, h m * solitonPsi12Hat k l g h m / (l m + z) := by rfl
/-- Definitional expansion of `solitonPsi`. -/
theorem solitonPsi_def (k l g h : Fin N → ℂ) (z : ℂ) : solitonPsi k l g h z =
    let a (n : Fin N) := 1 - ∑ m, h m * solitonPsi12Hat k l g h m / (l m - k n)
    let c (n : Fin N) := -∑ m, h m * solitonPsi12Tilde k l g h m / (l m - k n)
    let b (n : Fin N) := -∑ m, h m * solitonPsi22Tilde k l g h m / (l m - k n)
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1 - ∑ m, h m * solitonPsi12Hat k l g h m / (l m - z)
      else if i = 0 ∧ j = 1 then -(∑ n, g n * a n / (k n - z) + ∑ n, g n * c n / (k n + z))
      else if i = 0 ∧ j = 2 then -∑ m, h m * solitonPsi12Tilde k l g h m / (l m + z)
      else if i = 1 ∧ j = 0 then -∑ m, h m * solitonPsi22Tilde k l g h m / (l m - z)
      else if i = 1 ∧ j = 1 then 1 - (∑ n, g n * b n / (k n - z) + ∑ n, g n * b n / (k n + z))
      else if i = 1 ∧ j = 2 then -∑ m, h m * solitonPsi22Tilde k l g h m / (l m + z)
      else if i = 2 ∧ j = 0 then -∑ m, h m * solitonPsi12Tilde k l g h m / (l m - z)
      else if i = 2 ∧ j = 1 then -(∑ n, g n * a n / (k n + z) + ∑ n, g n * c n / (k n - z))
      else 1 - ∑ m, h m * solitonPsi12Hat k l g h m / (l m + z) := by rfl
/-- Exact equivalence between the repaired scalar double-sum equation for `\phi` (with `-` sign)
and the vector equation `\hat{\phi} = E - \hat{\phi} (\tilde{G} - G) H`. -/
theorem solitonPhiHat_vec_eq_iff (k l g h φ : Fin N → ℂ) :
    (∀ j : Fin N, φ j = 1 - ∑ n : Fin N, ∑ m : Fin N,
        φ n * (g n / (k n + l m) - g n / (k n - l m)) * (h m / (l m - k j))) ↔
      φ = (fun _ ↦ 1) - φ ᵥ* solitonMtilde k l g h := by
  have hsum (j : Fin N) : (φ ᵥ* solitonMtilde k l g h) j = ∑ n : Fin N, ∑ m : Fin N,
      φ n * (g n / (k n + l m) - g n / (k n - l m)) * (h m / (l m - k j)) := by
    simp only [vecMul, dotProduct, solitonMtilde_apply, Finset.mul_sum, mul_assoc]
  exact ⟨fun hφ ↦ funext fun j ↦ by rw [hφ j, Pi.sub_apply, hsum],
    fun hφ j ↦ by simpa only [Pi.sub_apply, hsum] using congrFun hφ j⟩
/-- Exact equivalence between the scalar double-sum equations for `(\tilde{\psi}_{12},
\hat{\psi}_{12})` and the coupled vector system. -/
theorem solitonPsi12_vec_eq_iff (k l g h ψtilde ψhat : Fin N → ℂ) :
    ((∀ j : Fin N, ψtilde j = -∑ n : Fin N, g n / (k n + l j) +
          ∑ m : Fin N, ∑ n : Fin N, ψhat m * (h m / (l m - k n)) * (g n / (k n + l j)) +
          ∑ m : Fin N, ∑ n : Fin N, ψtilde m * (h m / (l m - k n)) * (g n / (k n - l j))) ∧
      (∀ j : Fin N, ψhat j = -∑ n : Fin N, g n / (k n - l j) +
          ∑ m : Fin N, ∑ n : Fin N, ψhat m * (h m / (l m - k n)) * (g n / (k n - l j)) +
          ∑ m : Fin N, ∑ n : Fin N, ψtilde m * (h m / (l m - k n)) * (g n / (k n + l j)))) ↔
      (ψtilde = -solitonCalGtilde k l g + ψhat ᵥ* (solitonH k l h * solitonGtilde k l g) +
          ψtilde ᵥ* (solitonH k l h * solitonG k l g) ∧
       ψhat = -solitonCalG k l g + ψhat ᵥ* (solitonH k l h * solitonG k l g) +
          ψtilde ᵥ* (solitonH k l h * solitonGtilde k l g)) := by
  have hterm (v : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (j : Fin N) :
      (v ᵥ* (solitonH k l h * A)) j = ∑ m : Fin N, ∑ n : Fin N, v m * (h m / (l m - k n)) *
        A n j := by simp only [vecMul, dotProduct, Matrix.mul_apply, solitonH_apply,
          Finset.mul_sum, mul_assoc]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨funext fun j ↦ by simpa only [Pi.add_apply, Pi.neg_apply,
        solitonCalGtilde_apply, hterm, solitonG_apply, solitonGtilde_apply] using h1 j,
      funext fun j ↦ by simpa only [Pi.add_apply, Pi.neg_apply, solitonCalG_apply, hterm,
        solitonG_apply, solitonGtilde_apply] using h2 j⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun j ↦ by simpa only [Pi.add_apply, Pi.neg_apply, solitonCalGtilde_apply,
        hterm, solitonG_apply, solitonGtilde_apply] using congrFun h1 j,
      fun j ↦ by simpa only [Pi.add_apply, Pi.neg_apply, solitonCalG_apply, hterm,
        solitonG_apply, solitonGtilde_apply] using congrFun h2 j⟩⟩
/-- Exact equivalence for the `ψ_{22}` system when `(1 + M).det ≠ 0` and `(1 - N).det ≠ 0`. -/
theorem solitonPsi22_vec_eq_iff {k l g h : Fin N → ℂ} (hM : (1 + solitonM k l g h).det ≠ 0)
    (hN : (1 - solitonN k l g h).det ≠ 0) (ψtilde ψhat : Fin N → ℂ) :
    (ψtilde = (fun _ ↦ 1) + ψhat ᵥ* (solitonH k l h * solitonGtilde k l g) +
        ψtilde ᵥ* (solitonH k l h * solitonG k l g) ∧
      ψhat = (fun _ ↦ 1) + ψhat ᵥ* (solitonH k l h * solitonG k l g) +
        ψtilde ᵥ* (solitonH k l h * solitonGtilde k l g)) ↔
      (ψtilde = solitonPsi22Tilde k l g h ∧ ψhat = solitonPsi22Tilde k l g h) := by
  have hMu : IsUnit (1 + solitonM k l g h).det := isUnit_iff_ne_zero.mpr hM
  have hNu : IsUnit (1 - solitonN k l g h).det := isUnit_iff_ne_zero.mpr hN
  constructor
  · rintro ⟨h1, h2⟩
    have hdiff : (ψtilde - ψhat) ᵥ* (1 + solitonM k l g h) = 0 := by
      rw [vecMul_add, vecMul_one, solitonM_def, solitonHtilde_def, Matrix.mul_sub, vecMul_sub,
        sub_vecMul, sub_vecMul]; ext j; have hj1 := congrFun h1 j; have hj2 := congrFun h2 j
      simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hj1 hj2 ⊢
      linear_combination hj1 - hj2
    have heq : ψhat = ψtilde := (sub_eq_zero.mp <| by
      rw [← vecMul_one (ψtilde - ψhat), ← Matrix.mul_nonsing_inv _ hMu, ← vecMul_vecMul,
        hdiff, zero_vecMul]).symm
    subst heq
    have hsum : ψhat ᵥ* (1 - solitonN k l g h) = (fun _ ↦ 1) := by
      rw [vecMul_sub, vecMul_one, solitonN_def, Matrix.mul_add, vecMul_add]; ext j
      have hj1 := congrFun h1 j; simp only [Pi.sub_apply, Pi.add_apply] at hj1 ⊢
      linear_combination hj1
    have hsol : ψhat = solitonPsi22Tilde k l g h := by
      rw [solitonPsi22Tilde_def, ← hsum, vecMul_vecMul, Matrix.mul_nonsing_inv _ hNu, vecMul_one]
    exact ⟨hsol, hsol⟩
  · rintro ⟨rfl, rfl⟩
    have hinv : solitonPsi22Tilde k l g h ᵥ* (1 - solitonN k l g h) = (fun _ ↦ 1) := by
      rw [solitonPsi22Tilde_def, vecMul_vecMul, Matrix.nonsing_inv_mul _ hNu, vecMul_one]
    rw [vecMul_sub, vecMul_one, solitonN_def, Matrix.mul_add, vecMul_add] at hinv
    constructor <;> ext j <;>
      (have hj := congrFun hinv j; simp only [Pi.sub_apply, Pi.add_apply] at hj ⊢
       linear_combination hj)
/-- `solitonPhiHat` solves `\hat{\phi} = E - \hat{\phi} \tilde{M}` when `(1 + \tilde{M}).det ≠ 0`.
-/
theorem solitonPhiHat_eq_sub_vecMul {k l g h : Fin N → ℂ}
    (hMt : (1 + solitonMtilde k l g h).det ≠ 0) :
    solitonPhiHat k l g h = (fun _ ↦ 1) - solitonPhiHat k l g h ᵥ* solitonMtilde k l g h := by
  have hinv : solitonPhiHat k l g h ᵥ* (1 + solitonMtilde k l g h) = (fun _ ↦ 1) := by
    rw [solitonPhiHat_def, vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hMt),
      vecMul_one]
  rw [vecMul_add, vecMul_one] at hinv; ext j; have hj := congrFun hinv j
  simp only [Pi.add_apply, Pi.sub_apply] at hj ⊢; linear_combination hj
/-- `solitonPsi12Tilde` and `solitonPsi12Hat` solve the coupled matrix linear system when
`(1 + M).det ≠ 0` and `(1 - N).det ≠ 0`. -/
theorem solitonPsi12_solves_system {k l g h : Fin N → ℂ}
    (hM : (1 + solitonM k l g h).det ≠ 0) (hN : (1 - solitonN k l g h).det ≠ 0) :
    solitonPsi12Tilde k l g h = -solitonCalGtilde k l g +
        solitonPsi12Hat k l g h ᵥ* (solitonH k l h * solitonGtilde k l g) +
        solitonPsi12Tilde k l g h ᵥ* (solitonH k l h * solitonG k l g) ∧
      solitonPsi12Hat k l g h = -solitonCalG k l g +
        solitonPsi12Hat k l g h ᵥ* (solitonH k l h * solitonG k l g) +
        solitonPsi12Tilde k l g h ᵥ* (solitonH k l h * solitonGtilde k l g) := by
  let d := (solitonCalG k l g - solitonCalGtilde k l g) ᵥ* (1 + solitonM k l g h)⁻¹
  let s := (solitonCalG k l g + solitonCalGtilde k l g) ᵥ* (1 - solitonN k l g h)⁻¹
  have hd : d + d ᵥ* solitonM k l g h = solitonCalG k l g - solitonCalGtilde k l g := by
    nth_rw 1 [← vecMul_one d]; rw [← vecMul_add]
    simp [d, vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM)]
  have hs : s - s ᵥ* solitonN k l g h = solitonCalG k l g + solitonCalGtilde k l g := by
    nth_rw 1 [← vecMul_one s]; rw [← vecMul_sub]
    simp [s, vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hN)]
  have hd_sub : solitonPsi12Tilde k l g h - solitonPsi12Hat k l g h = d := by
    ext j; simp only [solitonPsi12Tilde_apply, solitonPsi12Hat_apply, Pi.sub_apply, d]; ring
  have hs_add : solitonPsi12Tilde k l g h + solitonPsi12Hat k l g h = -s := by
    ext j; simp only [solitonPsi12Tilde_apply, solitonPsi12Hat_apply, Pi.add_apply,
      Pi.neg_apply, s]; ring
  rw [← hd_sub, solitonM_def, solitonHtilde_def, Matrix.mul_sub, vecMul_sub, sub_vecMul,
    sub_vecMul] at hd
  have hs' : (solitonPsi12Tilde k l g h + solitonPsi12Hat k l g h) -
      (solitonPsi12Tilde k l g h + solitonPsi12Hat k l g h) ᵥ* solitonN k l g h =
      -(solitonCalG k l g + solitonCalGtilde k l g) := by
    rw [hs_add, neg_vecMul, sub_neg_eq_add]; ext j; have hj := congrFun hs j
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at hj ⊢; linear_combination -hj
  rw [solitonN_def, Matrix.mul_add, vecMul_add, add_vecMul, add_vecMul] at hs'
  constructor <;> ext j <;>
    (have hdj := congrFun hd j; have hsj := congrFun hs' j
     simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hdj hsj ⊢)
  · linear_combination (hdj + hsj) / 2
  · linear_combination (hsj - hdj) / 2
/-- Evaluation of `solitonPsi` at `±k_n, ±l_j` matches `solitonPhiHat`, `solitonPsi12Hat`,
`solitonPsi12Tilde`, and `solitonPsi22Tilde`, satisfying the rational partial-fraction system. -/
theorem solitonPsi_eval_eq {k l g h : Fin N → ℂ}
    (hMt : (1 + solitonMtilde k l g h).det ≠ 0) (hN : (1 - solitonN k l g h).det ≠ 0) :
    let ψ := solitonPsi k l g h
    (∀ n : Fin N, ψ (k n) 0 0 - ψ (-k n) 0 2 = solitonPhiHat k l g h n) ∧
    (∀ j : Fin N, ψ (l j) 0 1 = solitonPsi12Hat k l g h j) ∧
    (∀ j : Fin N, ψ (-l j) 0 1 = solitonPsi12Tilde k l g h j) ∧
    (∀ j : Fin N, ψ (-l j) 1 1 = solitonPsi22Tilde k l g h j) ∧
    (∀ j : Fin N, ψ (l j) 1 1 = solitonPsi22Tilde k l g h j) ∧
    (∀ z : ℂ, ψ z 0 0 = 1 - ∑ m : Fin N, h m * ψ (l m) 0 1 / (l m - z) ∧
      ψ z 0 1 = -(∑ n : Fin N, g n * ψ (k n) 0 0 / (k n - z) +
        ∑ n : Fin N, g n * ψ (-k n) 0 2 / (k n + z)) ∧
      ψ z 0 2 = -∑ m : Fin N, h m * ψ (-l m) 0 1 / (l m + z)) := by
  have hM : (1 + solitonM k l g h).det ≠ 0 := by
    rwa [← det_one_add_solitonMtilde_eq_det_one_add_solitonM]
  have hMtu : IsUnit (1 + solitonMtilde k l g h) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hMt)
  obtain ⟨h12t, h12h⟩ := solitonPsi12_solves_system hM hN
  obtain ⟨_, h22h⟩ := (solitonPsi22_vec_eq_iff hM hN
    (solitonPsi22Tilde k l g h) (solitonPsi22Tilde k l g h)).mpr ⟨rfl, rfl⟩
  have hwood : (1 + solitonMtilde k l g h)⁻¹ =
      1 - solitonHtilde k l g * (1 + solitonM k l g h)⁻¹ * solitonH k l h := by
    rw [solitonMtilde_def, solitonM_def]
    simpa only [inv_one, Matrix.one_mul, Matrix.mul_one] using
      Matrix.woodbury_inv_add_mul_of_isUnit (A₁ := (1 : Matrix (Fin N) (Fin N) ℂ))
        (A₂ := solitonHtilde k l g) (A₄ := solitonH k l h) isUnit_one hMtu
  have hvecH (v : Fin N → ℂ) (n : Fin N) :
      (∑ m : Fin N, h m * v m / (l m - k n)) = (v ᵥ* solitonH k l h) n := by
    simp only [vecMul, dotProduct, solitonH_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hvecG (v : Fin N → ℂ) (j : Fin N) :
      (∑ n : Fin N, g n * v n / (k n - l j)) = (v ᵥ* solitonG k l g) j := by
    simp only [vecMul, dotProduct, solitonG_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hvecGt (v : Fin N → ℂ) (j : Fin N) :
      (∑ n : Fin N, g n * v n / (k n + l j)) = (v ᵥ* solitonGtilde k l g) j := by
    simp only [vecMul, dotProduct, solitonGtilde_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsub_fn (v : Fin N → ℂ) : (fun n ↦ 1 - (v ᵥ* solitonH k l h) n) =
      ((fun _ ↦ 1) - v ᵥ* solitonH k l h) := rfl
  have hneg_fn (v : Fin N → ℂ) :
      (fun n ↦ -(v ᵥ* solitonH k l h) n) = -(v ᵥ* solitonH k l h) := rfl
  have hphi (n : Fin N) : solitonPsi k l g h (k n) 0 0 - solitonPsi k l g h (-k n) 0 2 =
      solitonPhiHat k l g h n := by
    have hsub12 : solitonPsi12Hat k l g h - solitonPsi12Tilde k l g h =
        -((solitonCalG k l g - solitonCalGtilde k l g) ᵥ* (1 + solitonM k l g h)⁻¹) := by
      ext m; simp only [Pi.sub_apply, Pi.neg_apply, solitonPsi12Hat_apply,
        solitonPsi12Tilde_apply]; ring
    have heval : solitonPsi k l g h (k n) 0 0 - solitonPsi k l g h (-k n) 0 2 =
        1 - ((solitonPsi12Hat k l g h - solitonPsi12Tilde k l g h) ᵥ* solitonH k l h) n := by
      simp only [solitonPsi_apply, ↓reduceIte, and_self, Fin.reduceEq, and_false,
        sub_neg_eq_add, ← sub_eq_add_neg, hvecH, sub_vecMul, Pi.sub_apply]; ring
    have hcal : solitonCalG k l g - solitonCalGtilde k l g =
        -((fun _ : Fin N ↦ (1 : ℂ)) ᵥ* solitonHtilde k l g) := by
      rw [solitonHtilde_def, vecMul_sub, ones_vecMul_solitonGtilde, ones_vecMul_solitonG]
      ext m; simp
    rw [heval, hsub12, hcal, neg_vecMul, neg_vecMul, neg_vecMul, Pi.neg_apply, Pi.neg_apply,
      sub_neg_eq_add, ← sub_eq_add_neg, solitonPhiHat_def, hwood, vecMul_sub, vecMul_one,
      Pi.sub_apply]; simp only [vecMul_vecMul, Matrix.mul_assoc]
  have hpsi01_l (j : Fin N) : solitonPsi k l g h (l j) 0 1 = solitonPsi12Hat k l g h j := by
    simp only [solitonPsi_apply, Fin.reduceEq, and_false, and_self, ↓reduceIte]; simp_rw [hvecH]
    rw [hvecG _ j, hvecGt _ j, hsub_fn, hneg_fn, sub_vecMul, ones_vecMul_solitonG, neg_vecMul,
      vecMul_vecMul, vecMul_vecMul, Pi.sub_apply, Pi.neg_apply]
    have hj := congrFun h12h j; simp only [Pi.add_apply, Pi.neg_apply] at hj
    linear_combination -hj
  have hpsi01_negl (j : Fin N) : solitonPsi k l g h (-l j) 0 1 = solitonPsi12Tilde k l g h j := by
    simp only [solitonPsi_apply, Fin.reduceEq, and_false, and_self, ↓reduceIte,
      sub_neg_eq_add, ← sub_eq_add_neg]; simp_rw [hvecH]
    rw [hvecGt _ j, hvecG _ j, hsub_fn, hneg_fn, sub_vecMul, ones_vecMul_solitonGtilde,
      neg_vecMul, vecMul_vecMul, vecMul_vecMul, Pi.sub_apply, Pi.neg_apply]
    have hj := congrFun h12t j; simp only [Pi.add_apply, Pi.neg_apply] at hj
    linear_combination -hj
  have hpsi11_l (j : Fin N) : solitonPsi k l g h (l j) 1 1 = solitonPsi22Tilde k l g h j := by
    simp only [solitonPsi_apply, Fin.reduceEq, and_false, false_and, and_self, ↓reduceIte]
    simp_rw [hvecH]; rw [hvecG _ j, hvecGt _ j, hneg_fn, neg_vecMul, neg_vecMul, vecMul_vecMul,
      vecMul_vecMul, Pi.neg_apply, Pi.neg_apply]
    have hj := congrFun h22h j; simp only [Pi.add_apply] at hj; linear_combination -hj
  have hpsi11_negl (j : Fin N) : solitonPsi k l g h (-l j) 1 1 = solitonPsi22Tilde k l g h j := by
    rw [← hpsi11_l j]; simp only [solitonPsi_apply, Fin.reduceEq, and_false, false_and, and_self,
      ↓reduceIte, sub_neg_eq_add, ← sub_eq_add_neg]; ring
  refine ⟨hphi, hpsi01_l, hpsi01_negl, hpsi11_negl, hpsi11_l, fun z ↦ ?_⟩
  simp_rw [hpsi01_l, hpsi01_negl]
  exact ⟨by simp [solitonPsi_apply], by simp [solitonPsi_apply, ← sub_eq_add_neg],
    by simp [solitonPsi_apply]⟩
private lemma flipMatrix_conj_apply (M : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
    (flipMatrix * M * flipMatrix) i j = M i.rev j.rev := by
  have hmul (A B : Matrix (Fin 3) (Fin 3) ℂ) (a b : Fin 3) :
      (A * B) a b = A a 0 * B 0 b + A a 1 * B 1 b + A a 2 * B 2 b := by
    rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [hmul, Fin.rev]
/-- Involution symmetry `\mathcal{A} \psi(z) \mathcal{A} = \psi(-z)`. -/
theorem flipMatrix_mul_solitonPsi_mul_flipMatrix (k l g h : Fin N → ℂ) (z : ℂ) :
    flipMatrix * solitonPsi k l g h z * flipMatrix = solitonPsi k l g h (-z) := by
  have hr0 : (0 : Fin 3).rev = 2 := rfl; have hr1 : (1 : Fin 3).rev = 1 := rfl
  have hr2 : (2 : Fin 3).rev = 0 := rfl; have h2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
  ext i j; rw [flipMatrix_conj_apply]; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, h2, hr0, hr1, hr2, solitonPsi_apply, Fin.reduceEq,
      and_self, and_false, false_and, ↓reduceIte, sub_neg_eq_add, ← sub_eq_add_neg]
  ring
/-- Rank-one trace and determinant ratio formula for `solitonU`. -/
theorem solitonU_eq_neg_I_mul_det_sub_div {k l g h : Fin N → ℂ}
    (hMt : (1 + solitonMtilde k l g h).det ≠ 0) :
    solitonU k l g h =
        -Complex.I * ((1 + solitonMtilde k l g h)⁻¹ * Matrix.vecMulVec g (fun _ ↦ 1)).trace ∧
      solitonU k l g h = -Complex.I * (((1 + solitonMtilde k l g h +
        Matrix.vecMulVec g (fun _ ↦ 1)).det - (1 + solitonMtilde k l g h).det) /
          (1 + solitonMtilde k l g h).det) := by
  have htr := trace_inv_mul_vecMulVec_eq_det_sub_div hMt g (fun _ ↦ 1)
  have hdet := dotProduct_inv_mulVec_eq_det_sub_div hMt g (fun _ ↦ 1)
  rw [solitonU_def, solitonPhiHat_def, ← dotProduct_mulVec]
  exact ⟨by rw [htr, hdet], by rw [hdet]⟩
/-- Explicit Cauchy–Binet rational ratio expansion for `solitonU`. -/
theorem solitonU_eq_neg_I_mul_cauchyBinet_div {k l g h : Fin N → ℂ} (hsub : ∀ n j, k n - l j ≠ 0)
    (hadd : ∀ n j, k n + l j ≠ 0) (hMt : (1 + solitonMtilde k l g h).det ≠ 0) :
    solitonU k l g h = -Complex.I *
      ((∑ μ ∈ Finset.range N, ∑ J : Fin (μ + 1) ↪o Fin N, ∑ R' : Fin μ ↪o Fin N,
          (2 : ℂ) ^ μ * (∏ a : Fin (μ + 1), g (J a)) * (∏ b : Fin μ, l (R' b) * h (R' b)) *
            ((∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a, (k (J a) ^ 2 - k (J b) ^ 2) *
                (k (J a) - k (J b))) * (∏ a : Fin μ, ∏ b ∈ Finset.Ioi a,
                (l (R' a) ^ 2 - l (R' b) ^ 2) * (l (R' a) - l (R' b)))) /
            (∏ a : Fin (μ + 1), ∏ b : Fin μ,
              (k (J a) ^ 2 - l (R' b) ^ 2) * (k (J a) - l (R' b)))) /
        (1 + ∑ ν ∈ Finset.Icc 1 N, ∑ J : Fin ν ↪o Fin N, ∑ R_emb : Fin ν ↪o Fin N,
          (2 : ℂ) ^ ν * (∏ a : Fin ν, g (J a)) * (∏ b : Fin ν, l (R_emb b) * h (R_emb b)) *
            (∏ a : Fin ν, ∏ b ∈ Finset.Ioi a, (k (J a) ^ 2 - k (J b) ^ 2) * (k (J a) - k (J b)) *
              (l (R_emb a) ^ 2 - l (R_emb b) ^ 2) * (l (R_emb a) - l (R_emb b))) /
            (∏ a : Fin ν, ∏ b : Fin ν,
              (k (J a) ^ 2 - l (R_emb b) ^ 2) * (k (J a) - l (R_emb b))))) := by
  rw [(solitonU_eq_neg_I_mul_det_sub_div hMt).2, solitonMtilde_def,
    det_one_add_solitonHtilde_mul_solitonH_add_vecMulVec_sub g h hsub hadd,
    det_one_add_solitonHtilde_mul_solitonH_eq g h hsub hadd]
/-- Rank-one trace and determinant ratio formula for `solitonV`. -/
theorem solitonV_eq_det_sub_div_sub {k l g h : Fin N → ℂ}
    (hM : (1 + solitonM k l g h).det ≠ 0) (hN : (1 - solitonN k l g h).det ≠ 0) :
    let dG := solitonCalG k l g - solitonCalGtilde k l g
    let sG := solitonCalG k l g + solitonCalGtilde k l g
    solitonV k l g h = ((1 + solitonM k l g h)⁻¹ * Matrix.vecMulVec h dG).trace -
        ((1 - solitonN k l g h)⁻¹ * Matrix.vecMulVec h sG).trace ∧
      solitonV k l g h =
        ((1 + solitonM k l g h + Matrix.vecMulVec h dG).det - (1 + solitonM k l g h).det) /
          (1 + solitonM k l g h).det -
        ((1 - solitonN k l g h + Matrix.vecMulVec h sG).det - (1 - solitonN k l g h).det) /
          (1 - solitonN k l g h).det := by
  dsimp only; rw [solitonV_eq_sub_dotProduct, sub_dotProduct,
    ← dotProduct_mulVec _ (1 + solitonM k l g h)⁻¹ h,
    ← dotProduct_mulVec _ (1 - solitonN k l g h)⁻¹ h]
  rw [dotProduct_inv_mulVec_eq_det_sub_div hM, dotProduct_inv_mulVec_eq_det_sub_div hN]
  exact ⟨by rw [trace_inv_mul_vecMulVec_eq_det_sub_div hM,
    trace_inv_mul_vecMulVec_eq_det_sub_div hN], rfl⟩
/-- Bordered Cauchy–Binet expansion for the numerator `\tilde{\Omega}_1` of `solitonV`. -/
theorem det_one_add_solitonM_add_vecMulVec_sub_eq {k l : Fin N → ℂ} (g h : Fin N → ℂ)
    (hsub : ∀ n j, k n - l j ≠ 0) (hadd : ∀ n j, k n + l j ≠ 0) :
    (1 + solitonM k l g h +
          Matrix.vecMulVec h (solitonCalG k l g - solitonCalGtilde k l g)).det -
        (1 + solitonM k l g h).det =
      ∑ μ ∈ Finset.range N, ∑ J : Fin (μ + 1) ↪o Fin N, ∑ n₀ : Fin N, ∑ R' : Fin μ ↪o Fin N,
        (2 : ℂ) ^ (μ + 1) * (∏ b : Fin (μ + 1), h (J b) * l (J b)) *
          (g n₀ * ∏ a : Fin μ, g (R' a)) *
          (((∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a, (l (J a) - l (J b))) *
              (∏ a : Fin μ, ∏ b ∈ Finset.Ioi a, (k (R' a) - k (R' b)))) /
            (∏ b : Fin (μ + 1), ∏ a : Fin μ, (k (R' a) - l (J b)))) *
          (((∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a,
              ((Fin.cons (k n₀) (k ∘ R') : Fin (μ + 1) → ℂ) a ^ 2 -
                (Fin.cons (k n₀) (k ∘ R') : Fin (μ + 1) → ℂ) b ^ 2)) *
              (∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a, (l (J a) ^ 2 - l (J b) ^ 2))) /
            (∏ a : Fin (μ + 1), ∏ b : Fin (μ + 1),
              ((Fin.cons (k n₀) (k ∘ R') : Fin (μ + 1) → ℂ) a ^ 2 - l (J b) ^ 2))) := by
  have he : solitonCalG k l g - solitonCalGtilde k l g =
      fun j ↦ (∑ n : Fin N, g n / (k n - l j)) - ∑ n : Fin N, g n / (k n + l j) := by ext j; rfl
  rw [solitonM_def, he]
  exact det_one_add_solitonH_mul_solitonHtilde_add_vecMulVec_sub g h hsub hadd
end LinearSystem

section HermitianReduction
variable {N : ℕ}
private lemma polyDet_eval (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    (Matrix.of fun i j : Fin N ↦ (if i = j then (1 : Polynomial ℂ) else 0) +
        Polynomial.X * Polynomial.C (A i j)).det.eval z = (1 + z • A).det := by
  have hm := RingHom.map_det (Polynomial.evalRingHom z) (Matrix.of fun i j : Fin N ↦
    (if i = j then (1 : Polynomial ℂ) else 0) + Polynomial.X * Polynomial.C (A i j))
  rw [Polynomial.coe_evalRingHom] at hm; rw [hm]; congr 1; ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.add_apply,
    Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.coe_evalRingHom]
  split_ifs <;> simp <;> ring
private lemma polyDet_eq_of_small_real (B₁ B₂ C₁ C₂ : Matrix (Fin N) (Fin N) ℂ) {ε : ℝ}
    (hε : 0 < ε) (heq : ∀ r ∈ Set.Ioo 0 (ε / 2),
      (1 + ((r : ℂ) ^ 2) • B₁).det - (1 + ((r : ℂ) ^ 2) • B₂).det =
        -((1 + ((r : ℂ) ^ 2) • C₁).det - (1 + ((r : ℂ) ^ 2) • C₂).det)) :
    (1 + B₁).det - (1 + B₂).det = -((1 + C₁).det - (1 + C₂).det) := by
  let poly (A : Matrix (Fin N) (Fin N) ℂ) : Polynomial ℂ := (Matrix.of fun i j : Fin N ↦
    (if i = j then (1 : Polynomial ℂ) else 0) + Polynomial.X * Polynomial.C (A i j)).det
  have hPQ : poly B₁ - poly B₂ = -(poly C₁ - poly C₂) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.Infinite.mono ?_ (Set.Infinite.image (s := Set.Ioo (0 : ℝ) (ε / 2))
      (f := fun r : ℝ ↦ ((r : ℂ) ^ 2)) (fun x hx y hy hxy ↦ ?_) (Set.Ioo_infinite (by linarith)))
    · rintro _ ⟨r, hr, rfl⟩
      change (poly B₁ - poly B₂).eval ((r : ℂ) ^ 2) = (-(poly C₁ - poly C₂)).eval ((r : ℂ) ^ 2)
      simp only [poly, Polynomial.eval_sub, Polynomial.eval_neg, polyDet_eval]; exact heq r hr
    · dsimp at hxy; have hre := congrArg Complex.re hxy; norm_cast at hre; nlinarith [hx.1, hy.1]
  simpa only [poly, Polynomial.eval_sub, Polynomial.eval_neg, polyDet_eval, one_smul] using
    congrArg (Polynomial.eval 1) hPQ
/-- Unconditional intertwining relation
`diagonal (star ∘ g) * (1 + \tilde{M})ᴴ = (1 - N) * diagonal (star ∘ g)`. -/
theorem diagonal_star_mul_one_add_solitonMtilde_conjTranspose {σ : ℝ} {k l g h : Fin N → ℂ}
    (hl : ∀ j, l j = starRingEnd ℂ (k j)) (hh : ∀ j, h j = (σ : ℂ) * starRingEnd ℂ (g j))
    (hsub : ∀ n j, k n - starRingEnd ℂ (k j) ≠ 0) (hadd : ∀ n j, k n + starRingEnd ℂ (k j) ≠ 0) :
    Matrix.diagonal (star ∘ g) * (1 + solitonMtilde k l g h)ᴴ =
      (1 - solitonN k l g h) * Matrix.diagonal (star ∘ g) := by
  have hmat : Matrix.diagonal (star ∘ g) * (solitonMtilde k l g h)ᴴ =
      -(solitonN k l g h * Matrix.diagonal (star ∘ g)) := by
    ext i j; rw [Matrix.diagonal_mul, Matrix.neg_apply, Matrix.mul_diagonal]
    simp only [Function.comp_apply, RCLike.star_def, Matrix.conjTranspose_apply,
      solitonMtilde_apply, solitonN_apply, map_sum, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [hl, hh, map_mul, map_sub, map_add, map_div₀, Complex.conj_ofReal,
      starRingEnd_self_apply]
    have h1' : starRingEnd ℂ (k j) - k m ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp (hsub m j)).symm
    have h2' : starRingEnd ℂ (k j) + k m ≠ 0 := by rw [add_comm]; exact hadd m j
    have h3' : starRingEnd ℂ (k i) - k m ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp (hsub m i)).symm
    have h3 := hsub m i; have h1 := hsub m j; have h2 := hadd m j; field_simp; ring
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.mul_add, Matrix.sub_mul,
    Matrix.mul_one, Matrix.one_mul, hmat, sub_eq_add_neg]
private lemma exists_shift_ne_zero (g : Fin N → ℂ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ j : Fin N, g j + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) ≠ 0 := by
  refine Filter.eventually_atTop.mpr
    ⟨Nat.ceil (∑ j : Fin N, ‖g j‖⁻¹) + 1, fun n hn j hj_zero ↦ ?_⟩
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hinv_eq : ‖g j‖⁻¹ = (n : ℝ) + 1 := by
    rw [eq_neg_of_add_eq_zero_left hj_zero, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_inv]
  have hle := Finset.single_le_sum (fun i _ ↦ inv_nonneg.mpr (norm_nonneg (g i)))
    (Finset.mem_univ j)
  have hnR : (Nat.ceil (∑ i : Fin N, ‖g i‖⁻¹) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
  linarith [Nat.le_ceil (∑ i : Fin N, ‖g i‖⁻¹)]
/-- Unconditional Hermitian determinant identity: `(1 - N).det = conj ((1 + M).det)` holds for all
`g : Fin N → ℂ`. -/
theorem det_one_sub_solitonN_eq_star_det_one_add_solitonM {σ : ℝ} {k l g h : Fin N → ℂ}
    (hl : ∀ j, l j = starRingEnd ℂ (k j)) (hh : ∀ j, h j = (σ : ℂ) * starRingEnd ℂ (g j))
    (hsub : ∀ n j, k n - starRingEnd ℂ (k j) ≠ 0) (hadd : ∀ n j, k n + starRingEnd ℂ (k j) ≠ 0) :
    (1 - solitonN k l g h).det = starRingEnd ℂ ((1 + solitonM k l g h).det) := by
  let gs (w : ℂ) (j : Fin N) : ℂ := g j + w
  let hs (w : ℂ) (j : Fin N) : ℂ := (σ : ℂ) * (starRingEnd ℂ (g j) + w)
  let f (r : ℝ) : ℂ := (1 - solitonN k l (gs r) (hs r)).det -
    starRingEnd ℂ ((1 + solitonM k l (gs r) (hs r)).det)
  have hcont : Continuous f := by
    refine (Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)).sub
      (Complex.continuous_conj.comp (Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)))
    · simp only [Matrix.sub_apply, Matrix.one_apply, solitonN_apply, gs, hs]; fun_prop
    · simp only [Matrix.add_apply, Matrix.one_apply, solitonM_apply, gs, hs]; fun_prop
  let seq (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hseq : Filter.Tendsto seq Filter.atTop (nhds 0) := tendsto_inv_atTop_zero.comp
    (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
  have hev : (fun n ↦ f (seq n)) =ᶠ[Filter.atTop] 0 := by
    filter_upwards [exists_shift_ne_zero g] with n hn
    have hhs (j : Fin N) : hs (seq n) j = (σ : ℂ) * starRingEnd ℂ (gs (seq n) j) := by
      simp [hs, gs, Complex.conj_ofReal]
    have hdet_eq := congrArg Matrix.det
      (diagonal_star_mul_one_add_solitonMtilde_conjTranspose hl hhs hsub hadd)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_conjTranspose,
      det_one_add_solitonMtilde_eq_det_one_add_solitonM] at hdet_eq
    have hprod_ne : (∏ i : Fin N, (star ∘ gs (seq n)) i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ star_ne_zero.mpr (hn i)
    simp only [f, Pi.zero_apply, sub_eq_zero, ← RCLike.star_def]
    apply mul_right_cancel₀ hprod_ne; linear_combination -hdet_eq
  have heq0 : f 0 = 0 := tendsto_nhds_unique ((hcont.tendsto 0).comp hseq)
    (tendsto_const_nhds.congr' hev.symm)
  have hg0 : gs 0 = g := funext fun j ↦ by simp [gs]
  have hh0 : hs 0 = h := funext fun j ↦ by simp [hs, hh j]
  simpa only [f, Complex.ofReal_zero, hg0, hh0, sub_eq_zero] using heq0
private lemma inv_one_sub_solitonN_mulVec_h {σ : ℝ} {k l g h : Fin N → ℂ}
    (hl : ∀ j, l j = starRingEnd ℂ (k j)) (hh : ∀ j, h j = (σ : ℂ) * starRingEnd ℂ (g j))
    (hsub : ∀ n j, k n - starRingEnd ℂ (k j) ≠ 0) (hadd : ∀ n j, k n + starRingEnd ℂ (k j) ≠ 0)
    (hMt : (1 + solitonMtilde k l g h).det ≠ 0) :
    (1 - solitonN k l g h).det ≠ 0 ∧ (1 - solitonN k l g h)⁻¹ *ᵥ h =
      (σ : ℂ) • (Matrix.diagonal (star ∘ g) *ᵥ
        (((1 + solitonMtilde k l g h)⁻¹)ᴴ *ᵥ (fun _ ↦ 1))) := by
  have hM : (1 + solitonM k l g h).det ≠ 0 := by
    rwa [← det_one_add_solitonMtilde_eq_det_one_add_solitonM]
  have hN : (1 - solitonN k l g h).det ≠ 0 := by
    rw [det_one_sub_solitonN_eq_star_det_one_add_solitonM hl hh hsub hadd]
    exact (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hM
  have hint := diagonal_star_mul_one_add_solitonMtilde_conjTranspose hl hh hsub hadd
  have hMtH : (1 + solitonMtilde k l g h)ᴴ.det ≠ 0 := by
    rw [Matrix.det_conjTranspose]; exact star_ne_zero.mpr hMt
  have hint_inv : (1 - solitonN k l g h)⁻¹ * Matrix.diagonal (star ∘ g) =
      Matrix.diagonal (star ∘ g) * ((1 + solitonMtilde k l g h)ᴴ)⁻¹ := by
    have h1 := congrArg ((1 - solitonN k l g h)⁻¹ * · * ((1 + solitonMtilde k l g h)ᴴ)⁻¹) hint
    rw [Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hMtH), Matrix.mul_one] at h1
    rwa [← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hN), Matrix.one_mul] at h1
  have hh_eq : h = (σ : ℂ) • (Matrix.diagonal (star ∘ g) *ᵥ (fun _ ↦ 1)) := by
    ext j; simp [hh j, Matrix.mulVec_diagonal]
  refine ⟨hN, (congrArg ((1 - solitonN k l g h)⁻¹ *ᵥ ·) hh_eq).trans ?_⟩
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hint_inv, ← Matrix.mulVec_mulVec,
    Matrix.conjTranspose_nonsing_inv]
/-- Under Hermitian reduction `l_j = conj k_j` and `h_j = σ * conj g_j` (with `(1 + \tilde{M}).det
≠ 0`), `(1 - N).det ≠ 0` holds automatically and `solitonW = σ * conj solitonU`. -/
theorem solitonW_eq_sigma_star_solitonU {σ : ℝ} {k l g h : Fin N → ℂ}
    (hl : ∀ j, l j = starRingEnd ℂ (k j)) (hh : ∀ j, h j = (σ : ℂ) * starRingEnd ℂ (g j))
    (hsub : ∀ n j, k n - starRingEnd ℂ (k j) ≠ 0) (hadd : ∀ n j, k n + starRingEnd ℂ (k j) ≠ 0)
    (hMt : (1 + solitonMtilde k l g h).det ≠ 0) :
    (1 - solitonN k l g h).det ≠ 0 ∧
      solitonW k l g h = (σ : ℂ) * starRingEnd ℂ (solitonU k l g h) := by
  obtain ⟨hN, hvec⟩ := inv_one_sub_solitonN_mulVec_h hl hh hsub hadd hMt
  refine ⟨hN, ?_⟩
  rw [solitonW_def, solitonPsi22Tilde_def, ← dotProduct_mulVec, hvec, dotProduct_smul,
    smul_eq_mul]
  have hdiag (v w : Fin N → ℂ) : Matrix.diagonal v *ᵥ w = fun i ↦ v i * w i :=
    funext (Matrix.mulVec_diagonal v w)
  have hdot_eq : (fun _ : Fin N ↦ (1 : ℂ)) ⬝ᵥ
      (Matrix.diagonal (star ∘ g) *ᵥ (((1 + solitonMtilde k l g h)⁻¹)ᴴ *ᵥ (fun _ ↦ 1))) =
      starRingEnd ℂ (solitonPhiHat k l g h ⬝ᵥ g) := by
    rw [solitonPhiHat_def, hdiag]
    simp only [dotProduct, Function.comp_apply, RCLike.star_def, Matrix.mulVec, Matrix.vecMul,
      Matrix.conjTranspose_apply, one_mul, mul_one, map_sum, map_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hdot_eq, solitonU_def]; simp only [map_mul, map_neg, Complex.conj_I]; ring
private lemma det_one_sub_solitonN_add_vecMulVec_sub_of_det_ne_zero {σ : ℝ} {k l g h : Fin N → ℂ}
    (hl : ∀ j, l j = starRingEnd ℂ (k j)) (hh : ∀ j, h j = (σ : ℂ) * starRingEnd ℂ (g j))
    (hsub : ∀ n j, k n - starRingEnd ℂ (k j) ≠ 0) (hadd : ∀ n j, k n + starRingEnd ℂ (k j) ≠ 0)
    (hMt : (1 + solitonMtilde k l g h).det ≠ 0) :
    (1 - solitonN k l g h + Matrix.vecMulVec h (solitonCalG k l g + solitonCalGtilde k l g)).det -
        (1 - solitonN k l g h).det = -starRingEnd ℂ ((1 + solitonM k l g h +
          Matrix.vecMulVec h (solitonCalG k l g - solitonCalGtilde k l g)).det -
        (1 + solitonM k l g h).det) := by
  have hM : (1 + solitonM k l g h).det ≠ 0 := by
    rwa [← det_one_add_solitonMtilde_eq_det_one_add_solitonM]
  obtain ⟨hN, hvec⟩ := inv_one_sub_solitonN_mulVec_h hl hh hsub hadd hMt
  have hMtu : IsUnit (1 + solitonMtilde k l g h) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hMt)
  let sG := solitonCalG k l g + solitonCalGtilde k l g
  let dG := solitonCalG k l g - solitonCalGtilde k l g
  have hHtilde_h : solitonHtilde k l g *ᵥ h = (σ : ℂ) • (Matrix.diagonal g *ᵥ star sG) := by
    ext n; rw [Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul]
    simp only [Matrix.mulVec, dotProduct, solitonHtilde_apply, Pi.star_apply, RCLike.star_def, sG,
      Pi.add_apply, solitonCalG_apply, solitonCalGtilde_apply, map_add, map_sub, map_sum,
      map_div₀]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; simp only [hl, hh, starRingEnd_self_apply]
    have h1 := hadd n m; have h2 := hsub n m
    have h2' : starRingEnd ℂ (k m) - k n ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp h2).symm
    have h1' : starRingEnd ℂ (k m) + k n ≠ 0 := by rw [add_comm]; exact h1
    field_simp; ring
  have hpush : solitonHtilde k l g * (1 + solitonM k l g h)⁻¹ =
      (1 + solitonMtilde k l g h)⁻¹ * solitonHtilde k l g := by
    rw [solitonMtilde_def, solitonM_def]; exact (Matrix.one_add_mul_inv_mul_eq hMtu).symm
  have hdG_eq : dG = -((fun _ : Fin N ↦ (1 : ℂ)) ᵥ* solitonHtilde k l g) := by
    change solitonCalG k l g - solitonCalGtilde k l g = _
    rw [solitonHtilde_def, vecMul_sub, ones_vecMul_solitonGtilde, ones_vecMul_solitonG]
    ext j; simp
  have hdot_M : dG ⬝ᵥ ((1 + solitonM k l g h)⁻¹ *ᵥ h) = -(σ : ℂ) *
      ((fun _ : Fin N ↦ (1 : ℂ)) ⬝ᵥ ((1 + solitonMtilde k l g h)⁻¹ *ᵥ
        (Matrix.diagonal g *ᵥ star sG))) := by
    rw [hdG_eq, neg_dotProduct, ← dotProduct_mulVec, Matrix.mulVec_mulVec, hpush,
      ← Matrix.mulVec_mulVec, hHtilde_h, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
      neg_mul]
  have hdiag (v w : Fin N → ℂ) : Matrix.diagonal v *ᵥ w = fun i ↦ v i * w i :=
    funext (Matrix.mulVec_diagonal v w)
  have hdot_eq : sG ⬝ᵥ ((1 - solitonN k l g h)⁻¹ *ᵥ h) =
      -starRingEnd ℂ (dG ⬝ᵥ ((1 + solitonM k l g h)⁻¹ *ᵥ h)) := by
    rw [hvec, hdot_M, dotProduct_smul, smul_eq_mul, map_mul, map_neg, Complex.conj_ofReal]
    have hinner : sG ⬝ᵥ (Matrix.diagonal (star ∘ g) *ᵥ
        (((1 + solitonMtilde k l g h)⁻¹)ᴴ *ᵥ (fun _ ↦ 1))) =
        starRingEnd ℂ ((fun _ : Fin N ↦ (1 : ℂ)) ⬝ᵥ
          ((1 + solitonMtilde k l g h)⁻¹ *ᵥ (Matrix.diagonal g *ᵥ star sG))) := by
      rw [hdiag, hdiag]
      simp only [dotProduct, Function.comp_apply, Pi.star_apply, RCLike.star_def, Matrix.mulVec,
        Matrix.conjTranspose_apply, one_mul, mul_one, map_sum, map_mul, starRingEnd_self_apply,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hinner]; ring
  rw [dotProduct_inv_mulVec_eq_det_sub_div hN h sG, dotProduct_inv_mulVec_eq_det_sub_div hM h dG,
    map_div₀, ← det_one_sub_solitonN_eq_star_det_one_add_solitonM hl hh hsub hadd] at hdot_eq
  have hmul := congrArg (· * (1 - solitonN k l g h).det) hdot_eq
  rwa [div_mul_cancel₀ _ hN, neg_mul, div_mul_cancel₀ _ hN] at hmul
/-- Unconditional Hermitian conjugation of bordered rank-one determinant differences. -/
theorem det_one_sub_solitonN_add_vecMulVec_sub_eq_neg_star {σ : ℝ} {k l g h : Fin N → ℂ}
    (hl : ∀ j, l j = starRingEnd ℂ (k j)) (hh : ∀ j, h j = (σ : ℂ) * starRingEnd ℂ (g j))
    (hsub : ∀ n j, k n - starRingEnd ℂ (k j) ≠ 0) (hadd : ∀ n j, k n + starRingEnd ℂ (k j) ≠ 0) :
    (1 - solitonN k l g h +
          Matrix.vecMulVec h (solitonCalG k l g + solitonCalGtilde k l g)).det -
        (1 - solitonN k l g h).det =
      -starRingEnd ℂ ((1 + solitonM k l g h +
          Matrix.vecMulVec h (solitonCalG k l g - solitonCalGtilde k l g)).det -
        (1 + solitonM k l g h).det) := by
  have hconj_det (A : Matrix (Fin N) (Fin N) ℂ) (r : ℝ) :
      (1 + ((r : ℂ) ^ 2) • A.map (starRingEnd ℂ)).det =
        starRingEnd ℂ (1 + ((r : ℂ) ^ 2) • A).det := by
    rw [RingHom.map_det (starRingEnd ℂ)]; congr 1; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp [Complex.conj_ofReal]
  have hcont : Continuous (fun r : ℝ ↦ (1 + ((r : ℂ) ^ 2) • solitonMtilde k l g h).det) := by
    refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop
  have h0 : (1 + (((0 : ℝ) : ℂ) ^ 2) • solitonMtilde k l g h).det ≠ 0 := by simp
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.continuousAt.eventually_ne h0)
  have hscG (c : ℂ) : solitonCalG k l (c • g) = c • solitonCalG k l g := by
    ext; simp [Finset.mul_sum, mul_div_assoc]
  have hscGt (c : ℂ) : solitonCalGtilde k l (c • g) = c • solitonCalGtilde k l g := by
    ext; simp [Finset.mul_sum, mul_div_assoc]
  let B₁ := -solitonN k l g h + Matrix.vecMulVec h (solitonCalG k l g + solitonCalGtilde k l g)
  let B₂ := -solitonN k l g h; let A₂ := solitonM k l g h
  let A₁ := solitonM k l g h + Matrix.vecMulVec h (solitonCalG k l g - solitonCalGtilde k l g)
  have hpoly := polyDet_eq_of_small_real B₁ B₂ (A₁.map (starRingEnd ℂ)) (A₂.map (starRingEnd ℂ))
    hε fun r ⟨hr0, hrε⟩ ↦ by
      have hr_dist : dist r 0 < ε := by rw [Real.dist_eq, sub_zero, abs_of_pos hr0]; linarith
      let c : ℂ := r
      have hhr (j : Fin N) : (c • h) j = (σ : ℂ) * starRingEnd ℂ ((c • g) j) := by
        simp only [Pi.smul_apply, smul_eq_mul, hh j, map_mul, c, Complex.conj_ofReal]; ring
      have hMt_c : solitonMtilde k l (c • g) (c • h) = (c ^ 2) • solitonMtilde k l g h := by
        ext i j; simp only [solitonMtilde_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hM_c : solitonM k l (c • g) (c • h) = (c ^ 2) • solitonM k l g h := by
        ext i j; simp only [solitonM_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hN_c : solitonN k l (c • g) (c • h) = (c ^ 2) • solitonN k l g h := by
        ext i j; simp only [solitonN_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hb1 : 1 + (c ^ 2) • B₁ = 1 - solitonN k l (c • g) (c • h) +
          Matrix.vecMulVec (c • h) (solitonCalG k l (c • g) + solitonCalGtilde k l (c • g)) := by
        ext i j; simp only [B₁, hN_c, hscG, hscGt, Matrix.add_apply, Matrix.sub_apply,
          Matrix.neg_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]; ring
      have hb2 : 1 + (c ^ 2) • B₂ = 1 - solitonN k l (c • g) (c • h) := by
        ext i j; simp [B₂, hN_c, sub_eq_add_neg]
      have ha1 : 1 + (c ^ 2) • A₁ = 1 + solitonM k l (c • g) (c • h) +
          Matrix.vecMulVec (c • h) (solitonCalG k l (c • g) - solitonCalGtilde k l (c • g)) := by
        ext i j; simp only [A₁, hM_c, hscG, hscGt, Matrix.add_apply, Matrix.smul_apply,
          Matrix.vecMulVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      have ha2 : 1 + (c ^ 2) • A₂ = 1 + solitonM k l (c • g) (c • h) := by
        ext i j; simp [A₂, hM_c]
      rw [hconj_det, hconj_det, ← map_sub, show ((r : ℂ) ^ 2) = c ^ 2 from rfl,
        hb1, hb2, ha1, ha2]
      exact det_one_sub_solitonN_add_vecMulVec_sub_of_det_ne_zero hl hhr hsub hadd
        (by rw [hMt_c]; exact hball hr_dist)
  have hc1 := hconj_det A₁ 1; have hc2 := hconj_det A₂ 1
  simp only [Complex.ofReal_one, one_pow, one_smul] at hc1 hc2; rw [hc1, hc2, ← map_sub] at hpoly
  simpa only [B₁, B₂, A₁, A₂, sub_eq_add_neg, add_assoc] using hpoly
/-- Real-valued formula for `solitonV` under Hermitian reduction. -/
theorem solitonV_eq_two_re {σ : ℝ} {k l g h : Fin N → ℂ}
    (hl : ∀ j, l j = starRingEnd ℂ (k j)) (hh : ∀ j, h j = (σ : ℂ) * starRingEnd ℂ (g j))
    (hsub : ∀ n j, k n - starRingEnd ℂ (k j) ≠ 0) (hadd : ∀ n j, k n + starRingEnd ℂ (k j) ≠ 0)
    (hM : (1 + solitonM k l g h).det ≠ 0) :
    solitonV k l g h = ((2 * (((1 + solitonM k l g h +
          Matrix.vecMulVec h (solitonCalG k l g - solitonCalGtilde k l g)).det -
        (1 + solitonM k l g h).det) / (1 + solitonM k l g h).det).re : ℝ) : ℂ) ∧
      (solitonV k l g h).im = 0 := by
  have hdetN := det_one_sub_solitonN_eq_star_det_one_add_solitonM hl hh hsub hadd
  have hN : (1 - solitonN k l g h).det ≠ 0 := by
    rw [hdetN]; exact (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hM
  rw [(solitonV_eq_det_sub_div_sub hM hN).2,
    det_one_sub_solitonN_add_vecMulVec_sub_eq_neg_star hl hh hsub hadd, hdetN, neg_div,
    sub_neg_eq_add, ← map_div₀, Complex.add_conj]
  exact ⟨by push_cast; rfl, by simp⟩
end HermitianReduction
end Papers.arxiv_1406_6749
end
