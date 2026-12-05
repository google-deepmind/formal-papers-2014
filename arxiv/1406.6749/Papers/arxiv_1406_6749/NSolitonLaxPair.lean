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

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Papers.arxiv_1406_6749.MatrixSplitting
public import Papers.arxiv_1406_6749.NSolitonLinearSystem

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Regularity Loci, Smoothness, and $N$-Soliton Lax Pair Verification

Formalizes the regularity loci, $C^\infty$ smoothness, homogeneous linear systems, and spatial and
temporal Lax equations for the $N$-soliton dressing wave matrix of
Junyi Zhu and Yonghui Kuang, *Cusp solitons to the long-short waves equation and the
$\bar\partial$-dressing method* (`arXiv:1406.6749`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Loci, fields, smoothness**: `solitonRegularLocus`, `lswSolitonRegularLocus`,
  `isOpen_solitonRegularLocus`, `isOpen_lswSolitonRegularLocus`, `solitonFieldU`, `solitonFieldV`,
  `solitonFieldW`, `solitonWave`, `solitonPsi_entries`, `contDiffOn_solitonFieldU`,
  `contDiffOn_solitonFieldV`, `contDiffOn_solitonFieldW`, `contDiffOn_solitonWave`.
- **Linear systems and Lax pair**: `solitonHomNSystem_eq_zero`, `solitonHomSystem_eq_zero`,
  `solitonPsi_at_eval`, `solitonWave_derivX`, `solitonWave_derivT`.

## Source correspondence

- `\label{b19}`, `\label{b31}`: `solitonWave_derivX`, `solitonWave_derivT`.
- `\label{d3}`–`\label{d11}`: `solitonFieldU`, `solitonFieldV`, `solitonFieldW`, `solitonWave`,
  `solitonPsi_entries`, `solitonPsi_at_eval`, `solitonHomNSystem_eq_zero`,
  `solitonHomSystem_eq_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_1406_6749

open Bornology Filter Matrix Topology

/-! ### 1. Regularity loci, soliton fields, openness, and $C^\infty$ smoothness -/

section FieldsAndRegularity
variable {N : ℕ}

/-- Regularity locus in `ℝ × ℝ` where both `1 + \tilde{M}` and `1 - N` are invertible. -/
def solitonRegularLocus (k l ξ η : Fin N → ℂ) : Set (ℝ × ℝ) :=
  {p | (1 + solitonMtilde k l (solitonPhaseG k ξ p.1 p.2) (solitonPhaseH l η p.1 p.2)).det ≠ 0 ∧
        (1 - solitonN k l (solitonPhaseG k ξ p.1 p.2) (solitonPhaseH l η p.1 p.2)).det ≠ 0}
/-- Definitional expansion of `solitonRegularLocus`. -/
theorem solitonRegularLocus_def (k l ξ η : Fin N → ℂ) : solitonRegularLocus k l ξ η =
    {p | (1 + solitonMtilde k l (solitonPhaseG k ξ p.1 p.2) (solitonPhaseH l η p.1 p.2)).det ≠ 0 ∧
      (1 - solitonN k l (solitonPhaseG k ξ p.1 p.2) (solitonPhaseH l η p.1 p.2)).det ≠ 0} := by rfl
/-- Membership characterization for `solitonRegularLocus`. -/
@[simp, grind =] theorem mem_solitonRegularLocus_iff (k l ξ η : Fin N → ℂ) (p : ℝ × ℝ) :
    p ∈ solitonRegularLocus k l ξ η ↔
      (1 + solitonMtilde k l (solitonPhaseG k ξ p.1 p.2) (solitonPhaseH l η p.1 p.2)).det ≠ 0 ∧
      (1 - solitonN k l (solitonPhaseG k ξ p.1 p.2) (solitonPhaseH l η p.1 p.2)).det ≠ 0 := Iff.rfl
/-- Regularity locus in `ℝ × ℝ` for the Hermitian-reduced `N`-soliton solution. -/
def lswSolitonRegularLocus (σ : ℝ) (k ξ : Fin N → ℂ) : Set (ℝ × ℝ) :=
  {p | (1 + solitonMtilde k (star ∘ k) (solitonPhaseG k ξ p.1 p.2)
    (fun j ↦ (σ : ℂ) * starRingEnd ℂ (solitonPhaseG k ξ p.1 p.2 j))).det ≠ 0}
/-- Definitional expansion of `lswSolitonRegularLocus`. -/
theorem lswSolitonRegularLocus_def (σ : ℝ) (k ξ : Fin N → ℂ) : lswSolitonRegularLocus σ k ξ =
    {p | (1 + solitonMtilde k (star ∘ k) (solitonPhaseG k ξ p.1 p.2)
      (fun j ↦ (σ : ℂ) * starRingEnd ℂ (solitonPhaseG k ξ p.1 p.2 j))).det ≠ 0} := by rfl
/-- Membership characterization for `lswSolitonRegularLocus`. -/
@[simp, grind =] theorem mem_lswSolitonRegularLocus_iff (σ : ℝ) (k ξ : Fin N → ℂ) (p : ℝ × ℝ) :
    p ∈ lswSolitonRegularLocus σ k ξ ↔
      (1 + solitonMtilde k (star ∘ k) (solitonPhaseG k ξ p.1 p.2)
        (fun j ↦ (σ : ℂ) * starRingEnd ℂ (solitonPhaseG k ξ p.1 p.2 j))).det ≠ 0 := Iff.rfl
/-- Explicit `N`-soliton short-wave field `u(x, t)` at `solitonPhaseG` and `solitonPhaseH`. -/
def solitonFieldU (k l ξ η : Fin N → ℂ) (x t : ℝ) : ℂ :=
  solitonU k l (solitonPhaseG k ξ x t) (solitonPhaseH l η x t)
/-- Definitional expansion of `solitonFieldU`. -/
theorem solitonFieldU_def (k l ξ η : Fin N → ℂ) : solitonFieldU k l ξ η =
    fun x t ↦ solitonU k l (solitonPhaseG k ξ x t) (solitonPhaseH l η x t) := by rfl
/-- Evaluation of `solitonFieldU`. -/
@[simp, grind =] theorem solitonFieldU_apply (k l ξ η : Fin N → ℂ) (x t : ℝ) :
    solitonFieldU k l ξ η x t =
      solitonU k l (solitonPhaseG k ξ x t) (solitonPhaseH l η x t) := by rfl
/-- Explicit `N`-soliton long-wave field `v(x, t)` at `solitonPhaseG` and `solitonPhaseH`. -/
def solitonFieldV (k l ξ η : Fin N → ℂ) (x t : ℝ) : ℂ :=
  solitonV k l (solitonPhaseG k ξ x t) (solitonPhaseH l η x t)
/-- Definitional expansion of `solitonFieldV`. -/
theorem solitonFieldV_def (k l ξ η : Fin N → ℂ) : solitonFieldV k l ξ η =
    fun x t ↦ solitonV k l (solitonPhaseG k ξ x t) (solitonPhaseH l η x t) := by rfl
/-- Evaluation of `solitonFieldV`. -/
@[simp, grind =] theorem solitonFieldV_apply (k l ξ η : Fin N → ℂ) (x t : ℝ) :
    solitonFieldV k l ξ η x t =
      solitonV k l (solitonPhaseG k ξ x t) (solitonPhaseH l η x t) := by rfl
/-- Explicit `N`-soliton auxiliary field `w(x, t)` at `solitonPhaseG` and `solitonPhaseH`. -/
def solitonFieldW (k l ξ η : Fin N → ℂ) (x t : ℝ) : ℂ :=
  solitonW k l (solitonPhaseG k ξ x t) (solitonPhaseH l η x t)
/-- Definitional expansion of `solitonFieldW`. -/
theorem solitonFieldW_def (k l ξ η : Fin N → ℂ) : solitonFieldW k l ξ η =
    fun x t ↦ solitonW k l (solitonPhaseG k ξ x t) (solitonPhaseH l η x t) := by rfl
/-- Evaluation of `solitonFieldW`. -/
@[simp, grind =] theorem solitonFieldW_apply (k l ξ η : Fin N → ℂ) (x t : ℝ) :
    solitonFieldW k l ξ η x t =
      solitonW k l (solitonPhaseG k ξ x t) (solitonPhaseH l η x t) := by rfl
/-- Explicit `N`-soliton $3 \times 3$ dressing wave matrix `\psi(x, t, z)`. -/
def solitonWave (k l ξ η : Fin N → ℂ) (x t : ℝ) (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  solitonPsi k l (solitonPhaseG k ξ x t) (solitonPhaseH l η x t) z
/-- Definitional expansion of `solitonWave`. -/
theorem solitonWave_def (k l ξ η : Fin N → ℂ) : solitonWave k l ξ η =
    fun x t z ↦ solitonPsi k l (solitonPhaseG k ξ x t) (solitonPhaseH l η x t) z := by rfl
/-- Evaluation of `solitonWave`. -/
@[simp, grind =] theorem solitonWave_apply (k l ξ η : Fin N → ℂ) (x t : ℝ) (z : ℂ) :
    solitonWave k l ξ η x t z =
      solitonPsi k l (solitonPhaseG k ξ x t) (solitonPhaseH l η x t) z := by rfl
/-- Explicit entrywise formulas for the $N$-soliton dressing wave matrix `\psi(z)`
(`\label{d6}`–`\label{d8}`). -/
theorem solitonPsi_entries (k l g h : Fin N → ℂ) (z : ℂ) :
    let a n := 1 - ∑ m, h m * solitonPsi12Hat k l g h m / (l m - k n)
    let c n := -∑ m, h m * solitonPsi12Tilde k l g h m / (l m - k n)
    let b n := -∑ m, h m * solitonPsi22Tilde k l g h m / (l m - k n)
    solitonPsi k l g h z 0 0 = 1 - ∑ m, h m * solitonPsi12Hat k l g h m / (l m - z) ∧
    solitonPsi k l g h z 0 1 = -(∑ n, g n * a n / (k n - z) + ∑ n, g n * c n / (k n + z)) ∧
    solitonPsi k l g h z 0 2 = -∑ m, h m * solitonPsi12Tilde k l g h m / (l m + z) ∧
    solitonPsi k l g h z 1 0 = -∑ m, h m * solitonPsi22Tilde k l g h m / (l m - z) ∧
    solitonPsi k l g h z 1 1 = 1 - (∑ n, g n * b n / (k n - z) + ∑ n, g n * b n / (k n + z)) ∧
    solitonPsi k l g h z 1 2 = -∑ m, h m * solitonPsi22Tilde k l g h m / (l m + z) ∧
    solitonPsi k l g h z 2 0 = -∑ m, h m * solitonPsi12Tilde k l g h m / (l m - z) ∧
    solitonPsi k l g h z 2 1 = -(∑ n, g n * a n / (k n + z) + ∑ n, g n * c n / (k n - z)) ∧
    solitonPsi k l g h z 2 2 = 1 - ∑ m, h m * solitonPsi12Hat k l g h m / (l m + z) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [solitonPsi_apply]
private lemma contDiff_cexp_phase (s a c : ℂ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Complex.exp (s * (a * p.1 - a ^ 2 * p.2 + c))) :=
  ContDiff.cexp <| contDiff_const.mul <| ((contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp contDiff_fst)).sub
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd))).add contDiff_const
private lemma contDiff_solitonPhaseG (k ξ : Fin N → ℂ) (j : Fin N) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ solitonPhaseG k ξ p.1 p.2 j) := by
  simpa only [solitonPhaseG_apply] using contDiff_cexp_phase Complex.I (k j) (ξ j)
private lemma contDiff_solitonPhaseH (l η : Fin N → ℂ) (j : Fin N) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ solitonPhaseH l η p.1 p.2 j) := by
  simpa only [solitonPhaseH_apply] using contDiff_cexp_phase (-Complex.I) (l j) (η j)
private lemma contDiff_matrix_det {A : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hA : ∀ i j, ContDiff ℝ ⊤ (fun p ↦ A p i j)) : ContDiff ℝ ⊤ (fun p ↦ (A p).det) := by
  simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  refine ContDiff.sum fun σ _ ↦ contDiff_const.mul ?_
  have hAi (i : Fin N) := hA (σ i) i; fun_prop
private lemma contDiffAt_matrix_inv_entry {A : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hA : ∀ i j, ContDiff ℝ ⊤ (fun p ↦ A p i j)) {p₀ : ℝ × ℝ} (hdet : (A p₀).det ≠ 0)
    (i j : Fin N) : ContDiffAt ℝ ⊤ (fun p ↦ (A p)⁻¹ i j) p₀ := by
  rw [show (fun p ↦ (A p)⁻¹ i j) = fun p ↦
      ((A p).det)⁻¹ * ((A p).updateRow j (Pi.single i 1)).det from funext fun p ↦ by
    by_cases hp : (A p).det = 0
    · simp [Matrix.nonsing_inv_apply_not_isUnit _ (fun hu ↦ hu.ne_zero hp), hp]
    · simp [Matrix.nonsing_inv_apply _ (isUnit_iff_ne_zero.2 hp), Matrix.adjugate_apply]]
  refine ((contDiff_matrix_det hA).contDiffAt.inv hdet).mul (contDiff_matrix_det fun r s ↦ by
    by_cases hr : r = j
    · subst hr; simpa using contDiff_const
    · simp [hr, hA r s]).contDiffAt
private lemma contDiffAt_vecMul_inv {v : ℝ × ℝ → Fin N → ℂ} {A : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hv : ∀ i, ContDiff ℝ ⊤ (fun p ↦ v p i)) (hA : ∀ i j, ContDiff ℝ ⊤ (fun p ↦ A p i j))
    {p₀ : ℝ × ℝ} (hdet : (A p₀).det ≠ 0) (j : Fin N) :
    ContDiffAt ℝ ⊤ (fun p ↦ (v p ᵥ* (A p)⁻¹) j) p₀ := by
  simpa only [vecMul, dotProduct] using
    ContDiffAt.sum fun i _ ↦ (hv i).contDiffAt.mul (contDiffAt_matrix_inv_entry hA hdet i j)
private lemma contDiff_one_add_solitonMtilde {g h : ℝ × ℝ → Fin N → ℂ} (k l : Fin N → ℂ)
    (hg : ∀ i, ContDiff ℝ ⊤ (fun p ↦ g p i)) (hh : ∀ i, ContDiff ℝ ⊤ (fun p ↦ h p i))
    (i j : Fin N) : ContDiff ℝ ⊤ (fun p ↦ (1 + solitonMtilde k l (g p) (h p)) i j) := by
  simp only [Matrix.add_apply, Matrix.one_apply, solitonMtilde_apply]; exact contDiff_const.add <|
    ContDiff.sum fun m _ ↦ (((hg i).div_const _).sub ((hg i).div_const _)).mul ((hh m).div_const _)
private lemma contDiff_one_sub_solitonN {g h : ℝ × ℝ → Fin N → ℂ} (k l : Fin N → ℂ)
    (hg : ∀ i, ContDiff ℝ ⊤ (fun p ↦ g p i)) (hh : ∀ i, ContDiff ℝ ⊤ (fun p ↦ h p i))
    (i j : Fin N) : ContDiff ℝ ⊤ (fun p ↦ (1 - solitonN k l (g p) (h p)) i j) := by
  simp only [Matrix.sub_apply, Matrix.one_apply, solitonN_apply]; exact contDiff_const.sub <|
    ContDiff.sum fun n _ ↦ ((hh i).div_const _).mul (((hg n).div_const _).add ((hg n).div_const _))
private lemma isOpen_det_ne_zero {A : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hA : ∀ i j, Continuous (fun p ↦ A p i j)) : IsOpen {p | (A p).det ≠ 0} :=
  isClosed_singleton.isOpen_compl.preimage (Continuous.matrix_det (continuous_matrix hA))
/-- `solitonRegularLocus k l ξ η` is open in `ℝ × ℝ`. -/
theorem isOpen_solitonRegularLocus (k l ξ η : Fin N → ℂ) :
    IsOpen (solitonRegularLocus k l ξ η) :=
  (isOpen_det_ne_zero fun i j ↦ (contDiff_one_add_solitonMtilde k l
    (contDiff_solitonPhaseG k ξ) (contDiff_solitonPhaseH l η) i j).continuous).inter
    (isOpen_det_ne_zero fun i j ↦ (contDiff_one_sub_solitonN k l
      (contDiff_solitonPhaseG k ξ) (contDiff_solitonPhaseH l η) i j).continuous)
/-- `lswSolitonRegularLocus σ k ξ` is open in `ℝ × ℝ`. -/
theorem isOpen_lswSolitonRegularLocus (σ : ℝ) (k ξ : Fin N → ℂ) :
    IsOpen (lswSolitonRegularLocus σ k ξ) :=
  isOpen_det_ne_zero fun i j ↦ (contDiff_one_add_solitonMtilde k (star ∘ k)
    (contDiff_solitonPhaseG k ξ) (fun j ↦ contDiff_const.mul
      (Complex.conjCLE.contDiff.comp (contDiff_solitonPhaseG k ξ j))) i j).continuous
private lemma contDiffAt_soliton_vecs {k l ξ η : Fin N → ℂ} {p : ℝ × ℝ}
    (hp : p ∈ solitonRegularLocus k l ξ η) :
    let G (q : ℝ × ℝ) := solitonPhaseG k ξ q.1 q.2
    let H (q : ℝ × ℝ) := solitonPhaseH l η q.1 q.2
    (∀ n, ContDiffAt ℝ ⊤ (fun q ↦ solitonPhiHat k l (G q) (H q) n) p) ∧
      (∀ m, ContDiffAt ℝ ⊤ (fun q ↦ solitonPsi12Tilde k l (G q) (H q) m) p) ∧
      (∀ m, ContDiffAt ℝ ⊤ (fun q ↦ solitonPsi12Hat k l (G q) (H q) m) p) ∧
      (∀ m, ContDiffAt ℝ ⊤ (fun q ↦ solitonPsi22Tilde k l (G q) (H q) m) p) := by
  obtain ⟨hMt, hN⟩ := (mem_solitonRegularLocus_iff k l ξ η p).1 hp
  have hM : (1 + solitonM k l (solitonPhaseG k ξ p.1 p.2) (solitonPhaseH l η p.1 p.2)).det ≠ 0 :=
    by rwa [← det_one_add_solitonMtilde_eq_det_one_add_solitonM]
  have hg := contDiff_solitonPhaseG k ξ; have hh := contDiff_solitonPhaseH l η
  let G (q : ℝ × ℝ) := solitonPhaseG k ξ q.1 q.2; let H (q : ℝ × ℝ) := solitonPhaseH l η q.1 q.2
  have hcG j : ContDiff ℝ ⊤ (fun q ↦ solitonCalG k l (G q) j) := by
    simp only [solitonCalG_apply]; exact ContDiff.sum fun n _ ↦ (hg n).div_const _
  have hcGt j : ContDiff ℝ ⊤ (fun q ↦ solitonCalGtilde k l (G q) j) := by
    simp only [solitonCalGtilde_apply]; exact ContDiff.sum fun n _ ↦ (hg n).div_const _
  have hMcd i j : ContDiff ℝ ⊤ (fun q ↦ (1 + solitonM k l (G q) (H q)) i j) := by
    simp only [Matrix.add_apply, Matrix.one_apply, solitonM_apply]; exact contDiff_const.add <|
      ContDiff.sum fun n _ ↦
        ((hh i).div_const _).mul (((hg n).div_const _).sub ((hg n).div_const _))
  have hNcd := contDiff_one_sub_solitonN k l hg hh
  have hd := contDiffAt_vecMul_inv (fun i ↦ (hcG i).sub (hcGt i)) hMcd hM
  have hs := contDiffAt_vecMul_inv (fun i ↦ (hcG i).add (hcGt i)) hNcd hN
  have h1 : ∀ _ : Fin N, ContDiff ℝ ⊤ (fun _ : ℝ × ℝ ↦ (1 : ℂ)) := fun _ ↦ contDiff_const
  refine ⟨fun n ↦ by simpa only [solitonPhiHat_apply] using
      contDiffAt_vecMul_inv h1 (contDiff_one_add_solitonMtilde k l hg hh) hMt n,
    fun m ↦ by simp only [solitonPsi12Tilde_apply]; exact contDiffAt_const.mul ((hd m).sub (hs m)),
    fun m ↦ by simp only [solitonPsi12Hat_apply]; exact contDiffAt_const.mul ((hd m).add (hs m)),
    fun m ↦ by simpa only [solitonPsi22Tilde_apply] using contDiffAt_vecMul_inv h1 hNcd hN m⟩
private lemma contDiffOn_const_mul_sum_mul {Ω : Set (ℝ × ℝ)} (c : ℂ) {v f : ℝ × ℝ → Fin N → ℂ}
    (hv : ∀ p ∈ Ω, ∀ m, ContDiffAt ℝ ⊤ (fun q ↦ v q m) p)
    (hf : ∀ m, ContDiff ℝ ⊤ (fun q ↦ f q m)) :
    ContDiffOn ℝ ⊤ (fun q ↦ c * ∑ m : Fin N, v q m * f q m) Ω := fun p hp ↦
  (contDiffAt_const.mul
    (ContDiffAt.sum fun m _ ↦ (hv p hp m).mul (hf m).contDiffAt)).contDiffWithinAt
/-- On `solitonRegularLocus`, `solitonFieldU` is `ContDiffOn ℝ ⊤`. -/
theorem contDiffOn_solitonFieldU (k l ξ η : Fin N → ℂ) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ solitonFieldU k l ξ η p.1 p.2)
      (solitonRegularLocus k l ξ η) := by
  simpa only [solitonFieldU_def, solitonU_def, dotProduct] using contDiffOn_const_mul_sum_mul
    (-Complex.I) (fun _ hp ↦ (contDiffAt_soliton_vecs hp).1) (contDiff_solitonPhaseG k ξ)
/-- On `solitonRegularLocus`, `solitonFieldV` is `ContDiffOn ℝ ⊤`. -/
theorem contDiffOn_solitonFieldV (k l ξ η : Fin N → ℂ) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ solitonFieldV k l ξ η p.1 p.2)
      (solitonRegularLocus k l ξ η) := by
  simpa only [solitonFieldV_def, solitonV_def, dotProduct] using contDiffOn_const_mul_sum_mul
    2 (fun _ hp ↦ (contDiffAt_soliton_vecs hp).2.1) (contDiff_solitonPhaseH l η)
/-- On `solitonRegularLocus`, `solitonFieldW` is `ContDiffOn ℝ ⊤`. -/
theorem contDiffOn_solitonFieldW (k l ξ η : Fin N → ℂ) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ solitonFieldW k l ξ η p.1 p.2)
      (solitonRegularLocus k l ξ η) := by
  simpa only [solitonFieldW_def, solitonW_def, dotProduct] using contDiffOn_const_mul_sum_mul
    Complex.I (fun _ hp ↦ (contDiffAt_soliton_vecs hp).2.2.2) (contDiff_solitonPhaseH l η)
/-- On `solitonRegularLocus`, every entry `(i, j)` of `solitonWave k l ξ η · · z` is
`ContDiffOn ℝ ⊤`. -/
theorem contDiffOn_solitonWave (k l ξ η : Fin N → ℂ) (z : ℂ) (i j : Fin 3) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ solitonWave k l ξ η p.1 p.2 z i j)
      (solitonRegularLocus k l ξ η) := fun p hp ↦ by
  obtain ⟨_, h12t, h12h, h22⟩ := contDiffAt_soliton_vecs hp
  have hs {c v : ℝ × ℝ → Fin N → ℂ} (hc : ∀ m, ContDiffAt ℝ ⊤ (fun q ↦ c q m) p)
      (hv : ∀ m, ContDiffAt ℝ ⊤ (fun q ↦ v q m) p) (d : Fin N → ℂ) :
      ContDiffAt ℝ ⊤ (fun q ↦ ∑ m : Fin N, c q m * v q m / d m) p :=
    ContDiffAt.sum fun m _ ↦ ((hc m).mul (hv m)).div_const (d m)
  have hH := fun m ↦ (contDiff_solitonPhaseH l η m).contDiffAt (x := p)
  have hG := fun n ↦ (contDiff_solitonPhaseG k ξ n).contDiffAt (x := p)
  have ha n := contDiffAt_const (c := (1 : ℂ)).sub (hs hH h12h fun m ↦ l m - k n)
  have hc n := (hs hH h12t fun m ↦ l m - k n).neg
  have hb n := (hs hH h22 fun m ↦ l m - k n).neg
  have hE := fun g h ↦ solitonPsi_entries k l g h z
  refine ContDiffAt.contDiffWithinAt ?_; simp only [solitonWave_apply]; match i, j with
  | 0, 0 => simpa only [(hE _ _).1] using contDiffAt_const.sub (hs hH h12h _)
  | 0, 1 => simpa only [(hE _ _).2.1] using ((hs hG ha _).add (hs hG hc _)).neg
  | 0, 2 => simpa only [(hE _ _).2.2.1] using (hs hH h12t _).neg
  | 1, 0 => simpa only [(hE _ _).2.2.2.1] using (hs hH h22 _).neg
  | 1, 1 => simpa only [(hE _ _).2.2.2.2.1] using
      contDiffAt_const.sub ((hs hG hb _).add (hs hG hb _))
  | 1, 2 => simpa only [(hE _ _).2.2.2.2.2.1] using (hs hH h22 _).neg
  | 2, 0 => simpa only [(hE _ _).2.2.2.2.2.2.1] using (hs hH h12t _).neg
  | 2, 1 => simpa only [(hE _ _).2.2.2.2.2.2.2.1] using ((hs hG ha _).add (hs hG hc _)).neg
  | 2, 2 => simpa only [(hE _ _).2.2.2.2.2.2.2.2] using contDiffAt_const.sub (hs hH h12h _)
end FieldsAndRegularity

/-! ### 2. Homogeneous linear systems -/

section HomSystems
variable {N : ℕ}
private lemma vecMul_eq_zero_of_det_ne_zero {v : Fin N → ℂ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hdet : M.det ≠ 0) (hv : v ᵥ* M = 0) : v = 0 := by
  rw [← vecMul_one v, ← Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet),
    ← vecMul_vecMul, hv, zero_vecMul]
/-- Homogeneous `(B_hat, B)` system for row 1 vanishes whenever `(1 - N).det ≠ 0`. -/
theorem solitonHomNSystem_eq_zero {k l g h : Fin N → ℂ} (hN : (1 - solitonN k l g h).det ≠ 0)
    {B_hat B : Fin N → ℂ} (h1 : B_hat + B ᵥ* solitonH k l h = 0)
    (h2 : B + B_hat ᵥ* (solitonG k l g + solitonGtilde k l g) = 0) : B_hat = 0 ∧ B = 0 := by
  have hBhat := eq_neg_of_add_eq_zero_left h1
  have hB0 : B = 0 := vecMul_eq_zero_of_det_ne_zero hN <| by
    rw [vecMul_sub, vecMul_one, solitonN_def, ← vecMul_vecMul, add_comm (solitonGtilde k l g)]
    simpa [hBhat, neg_vecMul, sub_eq_add_neg] using h2
  exact ⟨by simpa [hB0] using h1, hB0⟩
/-- Homogeneous `(A, C, P, Q)` system vanishes whenever `(1 + \tilde{M}).det ≠ 0` and
`(1 - N).det ≠ 0`. -/
theorem solitonHomSystem_eq_zero {k l g h : Fin N → ℂ}
    (hMt : (1 + solitonMtilde k l g h).det ≠ 0) (hN : (1 - solitonN k l g h).det ≠ 0)
    {A C P Q_vec : Fin N → ℂ} (h1 : A + P ᵥ* solitonH k l h = 0)
    (h2 : C + Q_vec ᵥ* solitonH k l h = 0)
    (h3 : P + A ᵥ* solitonG k l g + C ᵥ* solitonGtilde k l g = 0)
    (h4 : Q_vec + A ᵥ* solitonGtilde k l g + C ᵥ* solitonG k l g = 0) :
    A = 0 ∧ C = 0 ∧ P = 0 ∧ Q_vec = 0 := by
  have hM : (1 + solitonM k l g h).det ≠ 0 := by
    rwa [← det_one_add_solitonMtilde_eq_det_one_add_solitonM]
  have hAC_sub : A - C = -((P - Q_vec) ᵥ* solitonH k l h) := by
    ext n; have e1 := congrFun h1 n; have e2 := congrFun h2 n
    simp only [Pi.sub_apply, Pi.neg_apply, sub_vecMul, Pi.add_apply, Pi.zero_apply] at e1 e2 ⊢
    linear_combination e1 - e2
  have hPQ_eq : P = Q_vec := sub_eq_zero.mp <| vecMul_eq_zero_of_det_ne_zero hM <| by
    rw [vecMul_add, vecMul_one, solitonM_def, solitonHtilde_def, Matrix.mul_sub, vecMul_sub,
      ← vecMul_vecMul, ← vecMul_vecMul]; ext j
    have e3 := congrFun h3 j; have e4 := congrFun h4 j
    have hs := congrFun (congrArg (· ᵥ* solitonG k l g) hAC_sub) j
    have hst := congrFun (congrArg (· ᵥ* solitonGtilde k l g) hAC_sub) j
    rw [sub_vecMul, neg_vecMul] at hs hst
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at e3 e4 hs hst ⊢
    linear_combination e3 - e4 - hs + hst
  have hAC_eq : A = C := (eq_neg_of_add_eq_zero_left h1).trans (by
    have h2' := h2; rw [← hPQ_eq] at h2'; exact (eq_neg_of_add_eq_zero_left h2').symm)
  obtain ⟨hA0, hP0⟩ := solitonHomNSystem_eq_zero hN h1
    (by simpa [← hAC_eq, vecMul_add, add_assoc] using h3)
  exact ⟨hA0, hAC_eq.symm.trans hA0, hP0, hPQ_eq.symm.trans hP0⟩
end HomSystems

/-! ### 3. Spatial and temporal Lax equations -/

section LaxVerification
open Complex (I)
variable {N : ℕ}
private lemma neg_sum_mul_div_sub_add (w F G d : Fin N → ℂ) (r : ℂ) :
    (-∑ m, w m * G m / d m - r) + ∑ m, w m * F m / d m = ∑ m, w m * (F m - G m) / d m - r := by
  rw [sub_add_eq_add_sub, add_comm (-_), ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma neg_add_sum_mul_div_sub_add (w₁ F₁ G₁ d₁ w₂ F₂ G₂ d₂ : Fin N → ℂ) (r : ℂ) :
    (-(∑ n, w₁ n * G₁ n / d₁ n + ∑ n, w₂ n * G₂ n / d₂ n) - r) + ∑ n, w₁ n * F₁ n / d₁ n +
      ∑ n, w₂ n * F₂ n / d₂ n =
        ∑ n, w₁ n * (F₁ n - G₁ n) / d₁ n + ∑ n, w₂ n * (F₂ n - G₂ n) / d₂ n - r := by
  linear_combination neg_sum_mul_div_sub_add w₁ F₁ G₁ d₁ 0 + neg_sum_mul_div_sub_add w₂ F₂ G₂ d₂ 0
private lemma sum_add_div (g x y d : Fin N → ℂ) :
    ∑ n, g n * (x n + y n) / d n = ∑ n, g n * x n / d n + ∑ n, g n * y n / d n := by
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma sum_mul_const_div (w d : Fin N → ℂ) (α : ℂ) {c : Fin N → ℂ} (f : Fin N → ℂ)
    (h : ∀ n, c n = α * f n) : ∑ n, w n * c n / d n = α * ∑ n, w n * f n / d n := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by rw [h n]; ring
private lemma sum_mul_div2 (w d : Fin N → ℂ) (α₁ α₂ : ℂ) {c : Fin N → ℂ} (f₁ f₂ : Fin N → ℂ)
    (h : ∀ n, c n = α₁ * f₁ n + α₂ * f₂ n) : ∑ n, w n * c n / d n =
      α₁ * ∑ n, w n * f₁ n / d n + α₂ * ∑ n, w n * f₂ n / d n := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [h n]; ring
private lemma sum_mul_div3 (w d : Fin N → ℂ) (α₁ α₂ α₃ : ℂ) {c : Fin N → ℂ} (f₁ f₂ f₃ : Fin N → ℂ)
    (h : ∀ n, c n = α₁ * f₁ n + α₂ * f₂ n + α₃ * f₃ n) : ∑ n, w n * c n / d n =
      α₁ * ∑ n, w n * f₁ n / d n + α₂ * ∑ n, w n * f₂ n / d n + α₃ * ∑ n, w n * f₃ n / d n := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [h n]; ring
private lemma sum_mul_div4 (w d : Fin N → ℂ) (α₁ α₂ α₃ α₄ : ℂ) {c : Fin N → ℂ}
    (f₁ f₂ f₃ f₄ : Fin N → ℂ) (h : ∀ n, c n = α₁ * f₁ n + α₂ * f₂ n + α₃ * f₃ n + α₄ * f₄ n) :
    ∑ n, w n * c n / d n = α₁ * ∑ n, w n * f₁ n / d n + α₂ * ∑ n, w n * f₂ n / d n +
      α₃ * ∑ n, w n * f₃ n / d n + α₄ * ∑ n, w n * f₄ n / d n := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [h n]; ring
private lemma sum_mul_div5 (w d : Fin N → ℂ) (α₁ α₂ α₃ α₄ α₅ : ℂ) {c : Fin N → ℂ}
    (f₁ f₂ f₃ f₄ f₅ : Fin N → ℂ)
    (h : ∀ n, c n = α₁ * f₁ n + α₂ * f₂ n + α₃ * f₃ n + α₄ * f₄ n + α₅ * f₅ n) :
    ∑ n, w n * c n / d n = α₁ * ∑ n, w n * f₁ n / d n + α₂ * ∑ n, w n * f₂ n / d n +
      α₃ * ∑ n, w n * f₃ n / d n + α₄ * ∑ n, w n * f₄ n / d n + α₅ * ∑ n, w n * f₅ n / d n := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [h n]; ring
private lemma sum_mul_lin_div_sub (c : ℂ) (a g f : Fin N → ℂ) (hne : ∀ n, a n - c ≠ 0) :
    ∑ n, g n * (a n * f n) / (a n - c) = ∑ n, g n * f n + c * ∑ n, g n * f n / (a n - c) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ by have := hne n; field_simp; ring
private lemma sum_mul_lin_div_add (c : ℂ) (a g f : Fin N → ℂ) (hne : ∀ n, a n + c ≠ 0) :
    ∑ n, g n * (a n * f n) / (a n + c) = ∑ n, g n * f n - c * ∑ n, g n * f n / (a n + c) := by
  simpa [sub_neg_eq_add, neg_mul, sub_eq_add_neg] using
    sum_mul_lin_div_sub (-c) a g f (by simpa [sub_neg_eq_add])
private lemma sum_mul_sq_div_sub (c : ℂ) (a g f : Fin N → ℂ) (hne : ∀ n, a n - c ≠ 0) :
    ∑ n, g n * (a n ^ 2 * f n) / (a n - c) =
      ∑ n, a n * (g n * f n) + c * ∑ n, g n * f n + c ^ 2 * ∑ n, g n * f n / (a n - c) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ by have := hne n; field_simp; ring
private lemma sum_mul_sq_div_add (c : ℂ) (a g f : Fin N → ℂ) (hne : ∀ n, a n + c ≠ 0) :
    ∑ n, g n * (a n ^ 2 * f n) / (a n + c) =
      ∑ n, a n * (g n * f n) - c * ∑ n, g n * f n + c ^ 2 * ∑ n, g n * f n / (a n + c) := by
  simpa [sub_neg_eq_add, neg_mul, sub_eq_add_neg] using
    sum_mul_sq_div_sub (-c) a g f (by simpa [sub_neg_eq_add])
private lemma deriv_sum_phase_mul_div {f g : ℝ → Fin N → ℂ} (α c : Fin N → ℂ) {s : ℝ}
    (hf : ∀ m, HasDerivAt (fun r ↦ f r m) (α m * f s m) s)
    (hg : ∀ m, DifferentiableAt ℝ (fun r ↦ g r m) s) :
    deriv (fun r ↦ ∑ m : Fin N, f r m * g r m / c m) s =
      ∑ m : Fin N, f s m * (α m * g s m + deriv (fun r ↦ g r m) s) / c m := by
  rw [deriv_fun_sum fun m _ ↦ ((hf m).differentiableAt.fun_mul (hg m)).div_const (c m)]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [deriv_div_const, deriv_fun_mul (hf m).differentiableAt (hg m), (hf m).deriv]; ring
private lemma deriv_neg_add_sum_phase_mul_div {f₁ g₁ f₂ g₂ : ℝ → Fin N → ℂ}
    (α₁ c₁ α₂ c₂ : Fin N → ℂ) {s : ℝ} (hf₁ : ∀ n, HasDerivAt (fun r ↦ f₁ r n) (α₁ n * f₁ s n) s)
    (hg₁ : ∀ n, DifferentiableAt ℝ (fun r ↦ g₁ r n) s)
    (hf₂ : ∀ n, HasDerivAt (fun r ↦ f₂ r n) (α₂ n * f₂ s n) s)
    (hg₂ : ∀ n, DifferentiableAt ℝ (fun r ↦ g₂ r n) s) :
    deriv (fun r ↦ -(∑ n : Fin N, f₁ r n * g₁ r n / c₁ n + ∑ n, f₂ r n * g₂ r n / c₂ n)) s =
      -(∑ n : Fin N, f₁ s n * (α₁ n * g₁ s n + deriv (fun r ↦ g₁ r n) s) / c₁ n +
        ∑ n : Fin N, f₂ s n * (α₂ n * g₂ s n + deriv (fun r ↦ g₂ r n) s) / c₂ n) := by
  have hd {f g : ℝ → Fin N → ℂ} {α c : Fin N → ℂ}
      (hf : ∀ n, HasDerivAt (fun r ↦ f r n) (α n * f s n) s)
      (hg : ∀ n, DifferentiableAt ℝ (fun r ↦ g r n) s) :=
    DifferentiableAt.fun_sum (u := Finset.univ) fun n _ ↦
      ((hf n).differentiableAt.fun_mul (hg n)).div_const (c n)
  rw [deriv.fun_neg, deriv_fun_add (hd hf₁ hg₁) (hd hf₂ hg₂),
    deriv_sum_phase_mul_div α₁ c₁ hf₁ hg₁, deriv_sum_phase_mul_div α₂ c₂ hf₂ hg₂]
private lemma vecMul_solitonH_entry (k l h v : Fin N → ℂ) (n : Fin N) :
    (v ᵥ* solitonH k l h) n = ∑ m : Fin N, h m * v m / (l m - k n) := by
  simp only [vecMul, dotProduct, solitonH_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma vecMul_solitonG_entry (k l g v : Fin N → ℂ) (m : Fin N) :
    (v ᵥ* solitonG k l g) m = ∑ n : Fin N, g n * v n / (k n - l m) := by
  simp only [vecMul, dotProduct, solitonG_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma vecMul_solitonGtilde_entry (k l g v : Fin N → ℂ) (m : Fin N) :
    (v ᵥ* solitonGtilde k l g) m = ∑ n : Fin N, g n * v n / (k n + l m) := by
  simp only [vecMul, dotProduct, solitonGtilde_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma flipMatrix_conj_entry (M : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
    (flipMatrix * M * flipMatrix) i j = M i.rev j.rev := by
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, Fin.rev]
private lemma flipMatrix_conj_mul (A B : Matrix (Fin 3) (Fin 3) ℂ) : flipMatrix * (A * B) *
    flipMatrix = (flipMatrix * A * flipMatrix) * (flipMatrix * B * flipMatrix) := by
  calc flipMatrix * (A * B) * flipMatrix = flipMatrix * A * 1 * B * flipMatrix := by
        simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by rw [← flipMatrix_mul_self]; simp only [Matrix.mul_assoc]
private lemma flipMatrix_conj_laxJ : flipMatrix * laxJ * flipMatrix = -laxJ := by
  ext i j; rw [flipMatrix_conj_entry]; fin_cases i <;> fin_cases j <;> simp [Fin.rev]
private lemma flipMatrix_conj_laxJtilde : flipMatrix * laxJtilde * flipMatrix = laxJtilde := by
  ext i j; rw [flipMatrix_conj_entry]; fin_cases i <;> fin_cases j <;> simp [Fin.rev]
/-- Evaluated entrywise identities for `\psi(z)` in terms of pole values `\psi(\pm k_n)` and
`\psi(\pm l_m)` (`\label{d6}`–`\label{d8}`). -/
theorem solitonPsi_at_eval {k l g h : Fin N → ℂ}
    (hMt : (1 + solitonMtilde k l g h).det ≠ 0) (hN : (1 - solitonN k l g h).det ≠ 0) (z : ℂ) :
    let ψ := solitonPsi k l g h
    ψ z 0 0 = 1 - ∑ m, h m * ψ (l m) 0 1 / (l m - z) ∧
    ψ z 0 1 = -(∑ n, g n * ψ (k n) 0 0 / (k n - z) + ∑ n, g n * ψ (-k n) 0 2 / (k n + z)) ∧
    ψ z 0 2 = -∑ m, h m * ψ (-l m) 0 1 / (l m + z) ∧
    ψ z 1 0 = -∑ m, h m * ψ (l m) 1 1 / (l m - z) ∧
    ψ z 1 1 = 1 - (∑ n, g n * ψ (k n) 1 0 / (k n - z) + ∑ n, g n * ψ (k n) 1 0 / (k n + z)) ∧
    ψ z 1 2 = -∑ m, h m * ψ (l m) 1 1 / (l m + z) ∧
    ψ z 2 0 = -∑ m, h m * ψ (-l m) 0 1 / (l m - z) ∧
    ψ z 2 1 = -(∑ n, g n * ψ (k n) 0 0 / (k n + z) + ∑ n, g n * ψ (-k n) 0 2 / (k n - z)) ∧
    ψ z 2 2 = 1 - ∑ m, h m * ψ (l m) 0 1 / (l m + z) := by
  obtain ⟨_, _, _, _, hbl, hrow0⟩ := solitonPsi_eval_eq hMt hN
  have hEnt := solitonPsi_entries k l g h z
  have hbh n : solitonPsi k l g h (k n) 1 0 =
      -∑ m, h m * solitonPsi k l g h (l m) 1 1 / (l m - k n) := by
    rw [(solitonPsi_entries k l g h (k n)).2.2.2.1]; simp_rw [← hbl]
  have hf (i j : Fin 3) : solitonPsi k l g h z i j = solitonPsi k l g h (-z) i.rev j.rev := by
    have h0 := congrArg (· i.rev j.rev) (flipMatrix_mul_solitonPsi_mul_flipMatrix k l g h z)
    rwa [flipMatrix_conj_entry, Fin.rev_rev, Fin.rev_rev] at h0
  have h21 := (hf 2 1).trans (hrow0 (-z)).2.1; simp only [sub_neg_eq_add] at h21
  exact ⟨(hrow0 z).1, (hrow0 z).2.1, (hrow0 z).2.2, by rw [hEnt.2.2.2.1]; simp_rw [← hbl],
    by rw [hEnt.2.2.2.2.1]; simp_rw [← hbl, ← hbh], by rw [hEnt.2.2.2.2.2.1]; simp_rw [← hbl],
    by simpa only [← sub_eq_add_neg] using (hf 2 0).trans (hrow0 (-z)).2.2,
    by simpa only [← sub_eq_add_neg] using h21,
    by simpa only [sub_neg_eq_add] using (hf 2 2).trans (hrow0 (-z)).1⟩
private lemma solitonWave_coeff_ids {k l : Fin N → ℂ} (ξ η : Fin N → ℂ) {x t : ℝ}
    (hreg : (x, t) ∈ solitonRegularLocus k l ξ η) :
    let g := solitonPhaseG k ξ x t; let h := solitonPhaseH l η x t
    let ψ := solitonWave k l ξ η x t
    (∀ n, ψ (k n) 0 0 = 1 - ∑ m, h m * ψ (l m) 0 1 / (l m - k n)) ∧
    (∀ n, ψ (-k n) 0 2 = -∑ m, h m * ψ (-l m) 0 1 / (l m - k n)) ∧
    (∀ m, ψ (l m) 0 1 = -(∑ n, g n * ψ (k n) 0 0 / (k n - l m) +
      ∑ n, g n * ψ (-k n) 0 2 / (k n + l m))) ∧
    (∀ m, ψ (-l m) 0 1 = -(∑ n, g n * ψ (k n) 0 0 / (k n + l m) +
      ∑ n, g n * ψ (-k n) 0 2 / (k n - l m))) ∧
    (∀ n, ψ (k n) 1 0 = -∑ m, h m * ψ (l m) 1 1 / (l m - k n)) ∧
    (∀ m, ψ (l m) 1 1 = 1 - (∑ n, g n * ψ (k n) 1 0 / (k n - l m) +
      ∑ n, g n * ψ (k n) 1 0 / (k n + l m))) ∧
    -I * (∑ n, g n * ψ (k n) 0 0 - ∑ n, g n * ψ (-k n) 0 2) = solitonFieldU k l ξ η x t ∧
    2 * ∑ m, h m * ψ (-l m) 0 1 = solitonFieldV k l ξ η x t ∧
    I * ∑ m, h m * ψ (l m) 1 1 = solitonFieldW k l ξ η x t := by
  obtain ⟨hMt, hN⟩ := (mem_solitonRegularLocus_iff k l ξ η (x, t)).1 hreg
  obtain ⟨hphi, _, hq, _, hbl, _⟩ := solitonPsi_eval_eq hMt hN
  have hE := solitonPsi_at_eval hMt hN
  simp only [solitonWave_apply, solitonFieldU_apply, solitonFieldV_apply, solitonFieldW_apply]
  refine ⟨fun n ↦ (hE (k n)).1, fun n ↦ by simpa only [← sub_eq_add_neg] using (hE (-k n)).2.2.1,
    fun m ↦ (hE (l m)).2.1,
    fun m ↦ by simpa only [← sub_eq_add_neg, sub_neg_eq_add] using (hE (-l m)).2.1,
    fun n ↦ (hE (k n)).2.2.2.1, fun m ↦ (hE (l m)).2.2.2.2.1, ?_, ?_, ?_⟩
  · rw [solitonU_def, ← Finset.sum_sub_distrib]; congr 1
    exact Finset.sum_congr rfl fun n _ ↦ by rw [← mul_sub, hphi n, mul_comm]
  · rw [solitonV_def]; congr 1; exact Finset.sum_congr rfl fun m _ ↦ by rw [hq m]; ring
  · rw [solitonW_def]; congr 1; exact Finset.sum_congr rfl fun m _ ↦ by rw [hbl m]; ring
private lemma solitonWave_slice_diffAt {k l : Fin N → ℂ} (ξ η : Fin N → ℂ)
    {x t : ℝ} (hreg : (x, t) ∈ solitonRegularLocus k l ξ η) (z : ℂ) (i j : Fin 3) :
    DifferentiableAt ℝ (fun x' ↦ solitonWave k l ξ η x' t z i j) x ∧
      DifferentiableAt ℝ (fun t' ↦ solitonWave k l ξ η x t' z i j) t :=
  have hf := (contDiffOn_solitonWave k l ξ η z i j).contDiffAt
    ((isOpen_solitonRegularLocus k l ξ η).mem_nhds hreg)
  ⟨(hf.comp x (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp),
   (hf.comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)⟩
private lemma solitonWave_curve_derivs {k l : Fin N → ℂ} (ξ η : Fin N → ℂ) (γ : ℝ → ℝ × ℝ)
    {s₀ : ℝ} (hγ : ContinuousAt γ s₀) (hreg : γ s₀ ∈ solitonRegularLocus k l ξ η)
    {α β : Fin N → ℂ} (hg_d : ∀ n, HasDerivAt (fun s ↦ solitonPhaseG k ξ (γ s).1 (γ s).2 n)
      (α n * solitonPhaseG k ξ (γ s₀).1 (γ s₀).2 n) s₀)
    (hh_d : ∀ m, HasDerivAt (fun s ↦ solitonPhaseH l η (γ s).1 (γ s).2 m)
      (β m * solitonPhaseH l η (γ s₀).1 (γ s₀).2 m) s₀)
    (hd : ∀ w i j, DifferentiableAt ℝ (fun s ↦ solitonWave k l ξ η (γ s).1 (γ s).2 w i j) s₀)
    (z : ℂ) : let g := solitonPhaseG k ξ (γ s₀).1 (γ s₀).2
    let h := solitonPhaseH l η (γ s₀).1 (γ s₀).2
    let ψ (s : ℝ) w := solitonWave k l ξ η (γ s).1 (γ s).2 w
    deriv (fun s ↦ ψ s z 0 0) s₀ =
      -∑ m, h m * (β m * ψ s₀ (l m) 0 1 + deriv (fun s ↦ ψ s (l m) 0 1) s₀) / (l m - z) ∧
    deriv (fun s ↦ ψ s z 0 1) s₀ =
      -(∑ n, g n * (α n * ψ s₀ (k n) 0 0 + deriv (fun s ↦ ψ s (k n) 0 0) s₀) / (k n - z) +
        ∑ n, g n * (α n * ψ s₀ (-k n) 0 2 + deriv (fun s ↦ ψ s (-k n) 0 2) s₀) / (k n + z)) ∧
    deriv (fun s ↦ ψ s z 0 2) s₀ =
      -∑ m, h m * (β m * ψ s₀ (-l m) 0 1 + deriv (fun s ↦ ψ s (-l m) 0 1) s₀) / (l m + z) ∧
    deriv (fun s ↦ ψ s z 1 0) s₀ =
      -∑ m, h m * (β m * ψ s₀ (l m) 1 1 + deriv (fun s ↦ ψ s (l m) 1 1) s₀) / (l m - z) ∧
    deriv (fun s ↦ ψ s z 1 1) s₀ =
      -(∑ n, g n * (α n * ψ s₀ (k n) 1 0 + deriv (fun s ↦ ψ s (k n) 1 0) s₀) / (k n - z) +
        ∑ n, g n * (α n * ψ s₀ (k n) 1 0 + deriv (fun s ↦ ψ s (k n) 1 0) s₀) / (k n + z)) := by
  dsimp only
  have hev := (hγ.eventually ((isOpen_solitonRegularLocus k l ξ η).mem_nhds hreg)).mono fun s hs ↦
    by obtain ⟨hMt, hN⟩ := (mem_solitonRegularLocus_iff k l ξ η (γ s)).1 hs
       simpa only [← solitonWave_apply] using solitonPsi_at_eval hMt hN z
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Filter.EventuallyEq.deriv_eq (hev.mono fun _ h ↦ h.1), deriv_const_sub,
      deriv_sum_phase_mul_div β _ hh_d (fun m ↦ hd (l m) 0 1)]
  · rw [Filter.EventuallyEq.deriv_eq (hev.mono fun _ h ↦ h.2.1),
      deriv_neg_add_sum_phase_mul_div α _ α _ hg_d (fun n ↦ hd (k n) 0 0) hg_d
        (fun n ↦ hd (-k n) 0 2)]
  · rw [Filter.EventuallyEq.deriv_eq (hev.mono fun _ h ↦ h.2.2.1), deriv.fun_neg,
      deriv_sum_phase_mul_div β _ hh_d (fun m ↦ hd (-l m) 0 1)]
  · rw [Filter.EventuallyEq.deriv_eq (hev.mono fun _ h ↦ h.2.2.2.1), deriv.fun_neg,
      deriv_sum_phase_mul_div β _ hh_d (fun m ↦ hd (l m) 1 1)]
  · rw [Filter.EventuallyEq.deriv_eq (hev.mono fun _ h ↦ h.2.2.2.2.1), deriv_const_sub,
      ← deriv.fun_neg, deriv_neg_add_sum_phase_mul_div α _ α _ hg_d (fun n ↦ hd (k n) 1 0) hg_d
        (fun n ↦ hd (k n) 1 0)]
private lemma sum_mul_pair_eq (α : ℂ) {f₁ f₂ : Fin N → ℂ} {d₁ d₂ : Fin N → ℂ} {S : ℂ}
    (hS : S = -(∑ n, f₁ n / d₁ n + ∑ n, f₂ n / d₂ n)) :
    α * ∑ n, f₁ n / d₁ n + α * ∑ n, f₂ n / d₂ n = -(α * S) := by rw [hS]; ring
private lemma sum_mul_pair_sub_eq (α : ℂ) {f d₁ d₂ : Fin N → ℂ} {S : ℂ}
    (hS : S = 1 - (∑ n, f n / d₁ n + ∑ n, f n / d₂ n)) :
    α * ∑ n, f n / d₁ n + α * ∑ n, f n / d₂ n = α * (1 - S) := by rw [hS]; ring
private lemma pole_ne_zero {k l : Fin N → ℂ} {z : ℂ}
    (hz : ∀ j, z ≠ k j ∧ z ≠ -k j ∧ z ≠ l j ∧ z ≠ -l j) :
    (∀ m, l m - z ≠ 0) ∧ (∀ m, l m + z ≠ 0) ∧ (∀ n, k n - z ≠ 0) ∧ (∀ n, k n + z ≠ 0) :=
  ⟨fun m ↦ sub_ne_zero.mpr (hz m).2.2.1.symm,
   fun m h ↦ (hz m).2.2.2 (eq_neg_of_add_eq_zero_right h),
   fun n ↦ sub_ne_zero.mpr (hz n).1.symm, fun n h ↦ (hz n).2.1 (eq_neg_of_add_eq_zero_right h)⟩
private lemma hz_neg {k l : Fin N → ℂ} {z : ℂ}
    (hz : ∀ j, z ≠ k j ∧ z ≠ -k j ∧ z ≠ l j ∧ z ≠ -l j) :
    ∀ m, -z ≠ k m ∧ -z ≠ -k m ∧ -z ≠ l m ∧ -z ≠ -l m := fun m ↦
  ⟨fun h ↦ (hz m).2.1 (neg_eq_iff_eq_neg.mp h), fun h ↦ (hz m).1 (neg_inj.mp h),
   fun h ↦ (hz m).2.2.2 (neg_eq_iff_eq_neg.mp h), fun h ↦ (hz m).2.2.1 (neg_inj.mp h)⟩
private lemma solitonSpatialResiduals_eq_zero {k l : Fin N → ℂ} (ξ η : Fin N → ℂ)
    (hsub : ∀ n m, k n - l m ≠ 0) (hadd : ∀ n m, k n + l m ≠ 0)
    {x t : ℝ} (hreg : (x, t) ∈ solitonRegularLocus k l ξ η) :
    let ψ := fun x' z ↦ solitonWave k l ξ η x' t z
    let u := solitonFieldU k l ξ η x t; let v := solitonFieldV k l ξ η x t
    let w := solitonFieldW k l ξ η x t
    (∀ n, deriv (fun x' ↦ ψ x' (k n) 0 0) x = u * ψ x (k n) 1 0 + I * v * ψ x (-k n) 0 2) ∧
    (∀ n, deriv (fun x' ↦ ψ x' (-k n) 0 2) x = -2 * I * k n * ψ x (-k n) 0 2 +
      u * ψ x (k n) 1 0 + I * v * ψ x (k n) 0 0) ∧
    (∀ m, deriv (fun x' ↦ ψ x' (l m) 0 1) x =
      I * l m * ψ x (l m) 0 1 + u * ψ x (l m) 1 1 + I * v * ψ x (-l m) 0 1) ∧
    (∀ m, deriv (fun x' ↦ ψ x' (-l m) 0 1) x =
      -I * l m * ψ x (-l m) 0 1 + u * ψ x (l m) 1 1 + I * v * ψ x (l m) 0 1) ∧
    (∀ m, deriv (fun x' ↦ ψ x' (l m) 1 1) x = w * (ψ x (l m) 0 1 + ψ x (-l m) 0 1)) ∧
    (∀ n, deriv (fun x' ↦ ψ x' (k n) 1 0) x =
      -I * k n * ψ x (k n) 1 0 + w * (ψ x (k n) 0 0 + ψ x (-k n) 0 2)) := by
  dsimp only; obtain ⟨hMt, hN⟩ := (mem_solitonRegularLocus_iff k l ξ η (x, t)).1 hreg
  let g := solitonPhaseG k ξ x t; let h := solitonPhaseH l η x t
  let ψ (x' : ℝ) z := solitonWave k l ξ η x' t z; let a n := ψ x (k n) 0 0
  let c n := ψ x (-k n) 0 2; let p m := ψ x (l m) 0 1; let q m := ψ x (-l m) 0 1
  let b m := ψ x (l m) 1 1; let bh n := ψ x (k n) 1 0; let u := solitonFieldU k l ξ η x t
  let v := solitonFieldV k l ξ η x t; let w := solitonFieldW k l ξ η x t
  let ka n := k n * a n; let kc n := k n * c n; let lq m := l m * q m; let lb m := l m * b m
  have hD := solitonWave_curve_derivs ξ η (fun x' ↦ (x', t)) (by fun_prop) hreg
    (hasDerivAt_solitonPhaseG_x k ξ x t) (hasDerivAt_solitonPhaseH_x l η x t)
    (fun w' i j ↦ (solitonWave_slice_diffAt ξ η hreg w' i j).1)
  dsimp only at hD
  have ha_dx n := (hD (k n)).1; have hc_dx n := (hD (-k n)).2.2.1
  have hp_dx m := (hD (l m)).2.1; have hq_dx m := (hD (-l m)).2.1
  have hbh_dx n := (hD (k n)).2.2.2.1; have hb_dx m := (hD (l m)).2.2.2.2
  simp only [← sub_eq_add_neg] at hc_dx; simp only [sub_neg_eq_add, ← sub_eq_add_neg] at hq_dx
  obtain ⟨ha_id, hc_id, hp_id, hq_id, hbh_id, hb_id, hu_id, hv_id, hw_id⟩ :=
    solitonWave_coeff_ids ξ η hreg
  have hsub' (n m : Fin N) : l m - k n ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp (hsub n m)).symm
  let Ax n := deriv (fun x' ↦ ψ x' (k n) 0 0) x - (u * bh n + I * v * c n)
  let Cx n := deriv (fun x' ↦ ψ x' (-k n) 0 2) x - (-2 * I * k n * c n + u * bh n + I * v * a n)
  let Px m := deriv (fun x' ↦ ψ x' (l m) 0 1) x - (I * l m * p m + u * b m + I * v * q m)
  let Qx m := deriv (fun x' ↦ ψ x' (-l m) 0 1) x - (-I * l m * q m + u * b m + I * v * p m)
  have hE1 : Ax + Px ᵥ* solitonH k l h = 0 := by
    ext n; simp only [Pi.add_apply, Pi.zero_apply, vecMul_solitonH_entry, Ax]
    rw [ha_dx n, neg_sum_mul_div_sub_add, sum_mul_div2 h (l · - k n) (-u) (-I * v) b q
      (fun _ ↦ by dsimp only [Px]; ring)]; linear_combination -u * hbh_id n - I * v * hc_id n
  have hE2 : Cx + Qx ᵥ* solitonH k l h = 0 := by
    ext n; simp only [Pi.add_apply, Pi.zero_apply, vecMul_solitonH_entry, Cx]
    rw [hc_dx n, neg_sum_mul_div_sub_add, sum_mul_div3 h (l · - k n) (2 * I) (-u) (-I * v) lq b p
      (fun _ ↦ by dsimp only [Qx, lq]; ring), sum_mul_lin_div_sub (k n) l h q (hsub' n)]
    linear_combination I * hv_id + 2 * I * k n * hc_id n - u * hbh_id n - I * v * ha_id n
  have hE3 : Px + Ax ᵥ* solitonG k l g + Cx ᵥ* solitonGtilde k l g = 0 := by
    ext m; simp only [Pi.add_apply, Pi.zero_apply, vecMul_solitonG_entry,
      vecMul_solitonGtilde_entry, Px]
    rw [hp_dx m, neg_add_sum_mul_div_sub_add, sum_mul_div3 g (k · - l m) (-I) (-u) (-I * v) ka bh
      c (fun _ ↦ by dsimp only [Ax, ka]; ring), sum_mul_div3 g (k · + l m) I (-u) (-I * v) kc bh a
      (fun _ ↦ by dsimp only [Cx, kc]; ring), sum_mul_lin_div_sub (l m) k g a (hsub · m),
      sum_mul_lin_div_add (l m) k g c (hadd · m)]
    linear_combination -sum_mul_pair_sub_eq u (hb_id m) - sum_mul_pair_eq (I * v) (hq_id m) +
      hu_id - I * l m * hp_id m
  have hE4 : Qx + Ax ᵥ* solitonGtilde k l g + Cx ᵥ* solitonG k l g = 0 := by
    ext m; simp only [Pi.add_apply, Pi.zero_apply, vecMul_solitonG_entry,
      vecMul_solitonGtilde_entry, Qx]
    rw [hq_dx m, neg_add_sum_mul_div_sub_add, sum_mul_div3 g (k · + l m) (-I) (-u) (-I * v) ka bh
      c (fun _ ↦ by dsimp only [Ax, ka]; ring), sum_mul_div3 g (k · - l m) I (-u) (-I * v) kc bh a
      (fun _ ↦ by dsimp only [Cx, kc]; ring), sum_mul_lin_div_add (l m) k g a (hadd · m),
      sum_mul_lin_div_sub (l m) k g c (hsub · m)]
    linear_combination -sum_mul_pair_sub_eq u (hb_id m) - sum_mul_pair_eq (I * v) (hp_id m) +
      hu_id + I * l m * hq_id m
  obtain ⟨hAx0, hCx0, hPx0, hQx0⟩ := solitonHomSystem_eq_zero hMt hN hE1 hE2 hE3 hE4
  let Bx m := deriv (fun x' ↦ ψ x' (l m) 1 1) x - w * (p m + q m)
  let Bhat_x n := deriv (fun x' ↦ ψ x' (k n) 1 0) x - (-I * k n * bh n + w * (a n + c n))
  have hB1 : Bhat_x + Bx ᵥ* solitonH k l h = 0 := by
    ext n; simp only [Pi.add_apply, Pi.zero_apply, vecMul_solitonH_entry, Bhat_x]
    rw [hbh_dx n, neg_sum_mul_div_sub_add, sum_mul_div2 h (l · - k n) I (-w) lb (fun m ↦ p m +
      q m) (fun _ ↦ by dsimp only [Bx, lb]; ring), sum_mul_lin_div_sub (k n) l h b (hsub' n),
      sum_add_div h p q (l · - k n), mul_add, hw_id]
    linear_combination -w * ha_id n - w * hc_id n + I * k n * hbh_id n
  have hB2 : Bx + Bhat_x ᵥ* (solitonG k l g + solitonGtilde k l g) = 0 := by
    ext m; simp only [Pi.add_apply, Pi.zero_apply, vecMul_add, vecMul_solitonG_entry,
      vecMul_solitonGtilde_entry, Bx]
    rw [hb_dx m, ← add_assoc, neg_add_sum_mul_div_sub_add, sum_mul_const_div g (k · - l m) (-w)
      (fun n ↦ a n + c n) (fun _ ↦ by dsimp only [Bhat_x]; ring), sum_mul_const_div g (k · + l m)
      (-w) (fun n ↦ a n + c n) (fun _ ↦ by dsimp only [Bhat_x]; ring),
      sum_add_div g a c (k · - l m), sum_add_div g a c (k · + l m)]
    dsimp only [p, q, ψ]; rw [hp_id m, hq_id m]; ring
  obtain ⟨hBhat0, hBx0⟩ := solitonHomNSystem_eq_zero hN hB1 hB2
  exact ⟨fun n ↦ sub_eq_zero.mp (congrFun hAx0 n), fun n ↦ sub_eq_zero.mp (congrFun hCx0 n),
    fun m ↦ sub_eq_zero.mp (congrFun hPx0 m), fun m ↦ sub_eq_zero.mp (congrFun hQx0 m),
    fun m ↦ sub_eq_zero.mp (congrFun hBx0 m), fun n ↦ sub_eq_zero.mp (congrFun hBhat0 n)⟩
private lemma mat_deriv_eq_of_core {k l : Fin N → ℂ} (ξ η : Fin N → ℂ)
    {γ : ℝ → ℝ × ℝ} {s₀ : ℝ} {z : ℂ} {L C : ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    (hL : flipMatrix * L z * flipMatrix = L (-z)) (hC : flipMatrix * C z * flipMatrix = C (-z))
    (hcore : ∀ {z'}, (∀ j, z' ≠ k j ∧ z' ≠ -k j ∧ z' ≠ l j ∧ z' ≠ -l j) → ∀ i j,
      i = 0 ∨ (i = 1 ∧ (j = 0 ∨ j = 1)) → deriv (fun s ↦ solitonWave k l ξ η (γ s).1 (γ s).2 z'
        i j) s₀ = (L z' * solitonWave k l ξ η (γ s₀).1 (γ s₀).2 z' -
          solitonWave k l ξ η (γ s₀).1 (γ s₀).2 z' * C z') i j)
    (hz : ∀ j, z ≠ k j ∧ z ≠ -k j ∧ z ≠ l j ∧ z ≠ -l j) :
    Matrix.of (fun i j ↦ deriv (fun s ↦ solitonWave k l ξ η (γ s).1 (γ s).2 z i j) s₀) =
      L z * solitonWave k l ξ η (γ s₀).1 (γ s₀).2 z -
        solitonWave k l ξ η (γ s₀).1 (γ s₀).2 z * C z := by
  let ψ s w := solitonWave k l ξ η (γ s).1 (γ s).2 w
  have hrev {i j : Fin 3} (hi' : i.rev = 0 ∨ (i.rev = 1 ∧ (j.rev = 0 ∨ j.rev = 1))) :
      deriv (fun s ↦ ψ s z i j) s₀ = (L z * ψ s₀ z - ψ s₀ z * C z) i j := by
    have hd_rev : deriv (fun s ↦ ψ s z i j) s₀ = deriv (fun s ↦ ψ s (-z) i.rev j.rev) s₀ := by
      congr 1; ext s
      have hf := congrArg (· i.rev j.rev) (flipMatrix_mul_solitonPsi_mul_flipMatrix k l
        (solitonPhaseG k ξ (γ s).1 (γ s).2) (solitonPhaseH l η (γ s).1 (γ s).2) z)
      rwa [flipMatrix_conj_entry, Fin.rev_rev, Fin.rev_rev] at hf
    have hf := congrArg (· i.rev j.rev) (show flipMatrix * (L z * ψ s₀ z - ψ s₀ z * C z) *
        flipMatrix = L (-z) * ψ s₀ (-z) - ψ s₀ (-z) * C (-z) by
      simp only [ψ, Matrix.sub_mul, Matrix.mul_sub, flipMatrix_conj_mul, hL, hC,
        solitonWave_apply, flipMatrix_mul_solitonPsi_mul_flipMatrix])
    rw [flipMatrix_conj_entry, Fin.rev_rev, Fin.rev_rev] at hf
    rw [hd_rev, hf]; exact hcore (hz_neg hz) i.rev j.rev hi'
  have hmk1 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl; have hmk2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, Fin.zero_eta, hmk1, hmk2]
  exacts [hcore hz 0 0 (Or.inl rfl), hcore hz 0 1 (Or.inl rfl), hcore hz 0 2 (Or.inl rfl),
    hcore hz 1 0 (Or.inr ⟨rfl, Or.inl rfl⟩), hcore hz 1 1 (Or.inr ⟨rfl, Or.inr rfl⟩),
    hrev (by decide), hrev (by decide), hrev (by decide), hrev (by decide)]
private lemma laxSpatialOp_mul_sub_entry (z u v w : ℂ) (ψ : Matrix (Fin 3) (Fin 3) ℂ) :
    let R := laxSpatialOp z (potentialMatrix u v w) * ψ - (I * z) • (ψ * laxJ)
    R 0 0 = u * ψ 1 0 + I * v * ψ 2 0 ∧ R 0 1 = I * z * ψ 0 1 + u * ψ 1 1 + I * v * ψ 2 1 ∧
    R 0 2 = 2 * I * z * ψ 0 2 + u * ψ 1 2 + I * v * ψ 2 2 ∧
    R 1 0 = -I * z * ψ 1 0 + w * (ψ 0 0 + ψ 2 0) ∧ R 1 1 = w * (ψ 0 1 + ψ 2 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [laxSpatialOp_def, Matrix.mul_apply, Fin.sum_univ_three,
    laxJ_apply, potentialMatrix_apply] <;> ring
private lemma solitonWave_derivX_core {k l : Fin N → ℂ} (ξ η : Fin N → ℂ)
    (hsub : ∀ n m, k n - l m ≠ 0) (hadd : ∀ n m, k n + l m ≠ 0)
    {x t : ℝ} (hreg : (x, t) ∈ solitonRegularLocus k l ξ η)
    {z : ℂ} (hz : ∀ j, z ≠ k j ∧ z ≠ -k j ∧ z ≠ l j ∧ z ≠ -l j)
    (i j : Fin 3) (hij : i = 0 ∨ (i = 1 ∧ (j = 0 ∨ j = 1))) :
    deriv (fun x' ↦ solitonWave k l ξ η x' t z i j) x =
      (laxSpatialOp z (potentialMatrix (solitonFieldU k l ξ η x t)
          (solitonFieldV k l ξ η x t) (solitonFieldW k l ξ η x t)) *
        solitonWave k l ξ η x t z - (I * z) • (solitonWave k l ξ η x t z * laxJ)) i j := by
  obtain ⟨hMt, hN⟩ := (mem_solitonRegularLocus_iff k l ξ η (x, t)).1 hreg
  let g := solitonPhaseG k ξ x t; let h := solitonPhaseH l η x t
  let u := solitonFieldU k l ξ η x t; let v := solitonFieldV k l ξ η x t
  let w := solitonFieldW k l ξ η x t; let a n := solitonWave k l ξ η x t (k n) 0 0
  let c n := solitonWave k l ξ η x t (-k n) 0 2; let p m := solitonWave k l ξ η x t (l m) 0 1
  let q m := solitonWave k l ξ η x t (-l m) 0 1; let b m := solitonWave k l ξ η x t (l m) 1 1
  let bh n := solitonWave k l ξ η x t (k n) 1 0
  have hR := solitonSpatialResiduals_eq_zero ξ η hsub hadd hreg
  obtain ⟨_, _, _, _, _, _, hu_sum, hv_id, hw_id⟩ := solitonWave_coeff_ids ξ η hreg
  obtain ⟨hlm_sub, hlm_add, hkn_sub, hkn_add⟩ := pole_ne_zero hz
  have hD := solitonWave_curve_derivs ξ η (fun x' ↦ (x', t)) (by fun_prop) hreg
    (hasDerivAt_solitonPhaseG_x k ξ x t) (hasDerivAt_solitonPhaseH_x l η x t)
    (fun w' a' b' ↦ (solitonWave_slice_diffAt ξ η hreg w' a' b').1) z
  have hpsi := solitonPsi_at_eval hMt hN z
  dsimp only at hR hu_sum hv_id hw_id hD hpsi; simp only [← solitonWave_apply] at hpsi
  have hL := laxSpatialOp_mul_sub_entry z u v w (solitonWave k l ξ η x t z)
  have hmk1 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl; have hmk2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
  rcases hij with rfl | ⟨rfl, rfl | rfl⟩
  · fin_cases j <;> simp only [Fin.zero_eta, hmk1, hmk2]
    · rw [hL.1, hD.1, sum_mul_div2 h (l · - z) u (I * v) b q (fun m ↦ by rw [hR.2.2.1 m]; ring),
        neg_add, ← mul_neg, ← mul_neg, hpsi.2.2.2.1, hpsi.2.2.2.2.2.2.1]
    · rw [hL.2.1, hD.2.1, sum_mul_div3 g (k · - z) I u (I * v) (fun n ↦ k n * a n) bh c
        (fun n ↦ by rw [hR.1 n]; ring), sum_mul_div3 g (k · + z) (-I) u (I * v)
        (fun n ↦ k n * c n) bh a (fun n ↦ by rw [hR.2.1 n]; ring), sum_mul_lin_div_sub z k g a
        hkn_sub, sum_mul_lin_div_add z k g c hkn_add, hpsi.2.1, hpsi.2.2.2.2.1,
        hpsi.2.2.2.2.2.2.2.1]; linear_combination hu_sum
    · rw [hL.2.2.1, hD.2.2.1, sum_mul_div3 h (l · + z) (-2 * I) u (I * v) (fun m ↦ l m * q m) b p
        (fun m ↦ by rw [hR.2.2.2.1 m]; ring), sum_mul_lin_div_add z l h q hlm_add, hpsi.2.2.1,
        hpsi.2.2.2.2.2.1, hpsi.2.2.2.2.2.2.2.2]; linear_combination I * hv_id
  · rw [hL.2.2.2.1, hD.2.2.2.1, sum_mul_div2 h (l · - z) (-I) w (fun m ↦ l m * b m) (fun m ↦
      p m + q m) (fun m ↦ by rw [hR.2.2.2.2.1 m]; ring), sum_mul_lin_div_sub z l h b hlm_sub,
      sum_add_div h p q (l · - z), hpsi.1, hpsi.2.2.2.1, hpsi.2.2.2.2.2.2.1]
    linear_combination hw_id
  · rw [hL.2.2.2.2, hD.2.2.2.2, sum_mul_const_div g (k · - z) w (fun n ↦ a n + c n)
      (fun n ↦ by rw [hR.2.2.2.2.2 n]; ring), sum_mul_const_div g (k · + z) w (fun n ↦ a n + c n)
      (fun n ↦ by rw [hR.2.2.2.2.2 n]; ring), sum_add_div g a c (k · - z),
      sum_add_div g a c (k · + z), hpsi.2.1, hpsi.2.2.2.2.2.2.2.1]; ring
/-- Spatial Lax pair equation `\psi_x = (i z J + Q) \psi - i z \psi J` on
`solitonRegularLocus`. -/
theorem solitonWave_derivX {k l : Fin N → ℂ} (ξ η : Fin N → ℂ)
    (hsub : ∀ n m, k n - l m ≠ 0) (hadd : ∀ n m, k n + l m ≠ 0)
    {x t : ℝ} (hreg : (x, t) ∈ solitonRegularLocus k l ξ η)
    {z : ℂ} (hz : ∀ j, z ≠ k j ∧ z ≠ -k j ∧ z ≠ l j ∧ z ≠ -l j) :
    let u := solitonFieldU k l ξ η x t; let v := solitonFieldV k l ξ η x t
    let w := solitonFieldW k l ξ η x t
    Matrix.of (fun i j ↦ deriv (fun x' ↦ solitonWave k l ξ η x' t z i j) x) =
      laxSpatialOp z (potentialMatrix u v w) * solitonWave k l ξ η x t z -
        (Complex.I * z) • (solitonWave k l ξ η x t z * laxJ) := by
  dsimp only; rw [← Matrix.mul_smul]
  refine mat_deriv_eq_of_core (γ := fun x' ↦ (x', t)) ξ η (L := fun z' ↦ laxSpatialOp z' _)
    (C := fun z' ↦ (I * z') • laxJ) ?_ ?_ (fun {z'} hz' i j hij ↦ ?_) hz
  · simp [laxSpatialOp_def, Matrix.mul_add, Matrix.add_mul, flipMatrix_conj_laxJ,
      flipMatrix_mul_potentialMatrix_mul_flipMatrix, smul_neg, mul_neg]
  · simp [flipMatrix_conj_laxJ, smul_neg, mul_neg]
  · simpa only [Matrix.mul_smul] using solitonWave_derivX_core ξ η hsub hadd hreg hz' i j hij
private lemma laxTemporalOp_mul_sub_entry (z u v w ux vx wx : ℂ) (ψ : Matrix (Fin 3) (Fin 3) ℂ) :
    let α := I * ux - u * v; let β := I * wx + v * w
    let R := laxTemporalOp z u v w (potentialMatrix u v w) (potentialMatrix ux vx wx) * ψ -
      (I * z ^ 2) • (ψ * laxJtilde)
    R 0 0 = (-I * u * w) * ψ 0 0 + (-z * u + α) * ψ 1 0 + (I * u * w) * ψ 2 0 ∧
    R 0 1 = (-I * z ^ 2 - I * u * w) * ψ 0 1 + (-z * u + α) * ψ 1 1 + (I * u * w) * ψ 2 1 ∧
    R 0 2 = (-I * u * w) * ψ 0 2 + (-z * u + α) * ψ 1 2 + (I * u * w) * ψ 2 2 ∧
    R 1 0 = (-z * w - β) * ψ 0 0 + (I * z ^ 2 + 2 * I * u * w) * ψ 1 0 + (z * w - β) * ψ 2 0 ∧
    R 1 1 = (-z * w - β) * ψ 0 1 + (2 * I * u * w) * ψ 1 1 + (z * w - β) * ψ 2 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [laxTemporalOp_def, laxTemporalM0_def, sq,
    Matrix.mul_apply, Fin.sum_univ_three, laxJ_apply, laxJtilde_apply, potentialMatrix_apply,
    semiOffPart_apply] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
private lemma soliton_temporal_aux_ids {k l : Fin N → ℂ} (ξ η : Fin N → ℂ)
    (hsub : ∀ n m, k n - l m ≠ 0) (hadd : ∀ n m, k n + l m ≠ 0)
    {x t : ℝ} (hreg : (x, t) ∈ solitonRegularLocus k l ξ η) :
    let g := solitonPhaseG k ξ x t; let h := solitonPhaseH l η x t
    let ψ := solitonWave k l ξ η x t; let u := solitonFieldU k l ξ η x t
    let v := solitonFieldV k l ξ η x t; let w := solitonFieldW k l ξ η x t
    let α := I * deriv (fun x' ↦ solitonFieldU k l ξ η x' t) x - u * v
    let β := I * deriv (fun x' ↦ solitonFieldW k l ξ η x' t) x + v * w;
    -I * (∑ n, g n * ψ (k n) 0 0 - ∑ n, g n * ψ (-k n) 0 2) = u ∧
    I * u = ∑ n, g n * ψ (k n) 0 0 - ∑ n, g n * ψ (-k n) 0 2 ∧ I * w = -(∑ m, h m * ψ (l m) 1 1) ∧
    I * (∑ n, k n * (g n * ψ (k n) 0 0)) + I * (∑ n, k n * (g n * ψ (-k n) 0 2)) = α ∧
    I * (∑ m, l m * (h m * ψ (l m) 1 1)) -
      w * (∑ m, h m * ψ (l m) 0 1 - ∑ m, h m * ψ (-l m) 0 1) = β := by
  dsimp only
  obtain ⟨ha_dx, hc_dx, _, _, hb_dx, _⟩ := solitonSpatialResiduals_eq_zero ξ η hsub hadd hreg
  obtain ⟨_, _, _, _, _, _, hu_sum, hv_id, hw_id⟩ := solitonWave_coeff_ids ξ η hreg
  have hevX : ∀ᶠ x' in 𝓝 x, (x', t) ∈ solitonRegularLocus k l ξ η := (continuous_id.prodMk
    continuous_const).continuousAt.preimage_mem_nhds
      ((isOpen_solitonRegularLocus k l ξ η).mem_nhds hreg)
  have hg_d n := (hasDerivAt_solitonPhaseG_x k ξ x t n).differentiableAt
  have hh_d m := (hasDerivAt_solitonPhaseH_x l η x t m).differentiableAt
  have hd z i j := (solitonWave_slice_diffAt ξ η hreg z i j).1
  have hu_I : I * solitonFieldU k l ξ η x t =
      ∑ n, solitonPhaseG k ξ x t n * solitonWave k l ξ η x t (k n) 0 0 -
        ∑ n, solitonPhaseG k ξ x t n * solitonWave k l ξ η x t (-k n) 0 2 := by
    rw [← hu_sum, ← mul_assoc]; simp [Complex.I_mul_I]
  have hw_I : I * solitonFieldW k l ξ η x t =
      -(∑ m, solitonPhaseH l η x t m * solitonWave k l ξ η x t (l m) 1 1) := by
    rw [← hw_id, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
  have dG (f : Fin N → ℂ) i j : DifferentiableAt ℝ
      (fun x' ↦ ∑ n, solitonPhaseG k ξ x' t n * solitonWave k l ξ η x' t (f n) i j) x :=
    DifferentiableAt.fun_sum fun n _ ↦ (hg_d n).fun_mul (hd (f n) i j)
  have hα : I * (∑ n, k n * (solitonPhaseG k ξ x t n * solitonWave k l ξ η x t (k n) 0 0)) +
      I * (∑ n, k n * (solitonPhaseG k ξ x t n * solitonWave k l ξ η x t (-k n) 0 2)) =
      I * deriv (fun x' ↦ solitonFieldU k l ξ η x' t) x -
        solitonFieldU k l ξ η x t * solitonFieldV k l ξ η x t := by
    rw [Filter.EventuallyEq.deriv_eq (hevX.mono fun x' hx' ↦ (solitonWave_coeff_ids ξ η
        hx').2.2.2.2.2.2.1.symm), deriv_const_mul_field,
      deriv_fun_sub (dG k 0 0) (dG (fun n ↦ -k n) 0 2),
      deriv_fun_sum fun n _ ↦ (hg_d n).fun_mul (hd (k n) 0 0),
      deriv_fun_sum fun n _ ↦ (hg_d n).fun_mul (hd (-k n) 0 2)]
    simp_rw [deriv_fun_mul (hg_d _) (hd _ _ _), deriv_solitonPhaseG_x]
    dsimp only at ha_dx hc_dx; simp_rw [ha_dx, hc_dx]
    rw [← mul_assoc I (-I), mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    have huv : solitonFieldU k l ξ η x t * solitonFieldV k l ξ η x t = -(I * solitonFieldV k l
        ξ η x t * (∑ n, solitonPhaseG k ξ x t n * solitonWave k l ξ η x t (k n) 0 0 -
          ∑ n, solitonPhaseG k ξ x t n * solitonWave k l ξ η x t (-k n) 0 2)) := by
      rw [← hu_I]; ring_nf; simp [Complex.I_sq]
    rw [huv]; simp only [mul_sub, Finset.mul_sum, sub_neg_eq_add, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hβ : I * (∑ m, l m * (solitonPhaseH l η x t m * solitonWave k l ξ η x t (l m) 1 1)) -
      solitonFieldW k l ξ η x t *
        (∑ m, solitonPhaseH l η x t m * solitonWave k l ξ η x t (l m) 0 1 -
          ∑ m, solitonPhaseH l η x t m * solitonWave k l ξ η x t (-l m) 0 1) =
      I * deriv (fun x' ↦ solitonFieldW k l ξ η x' t) x +
        solitonFieldV k l ξ η x t * solitonFieldW k l ξ η x t := by
    rw [Filter.EventuallyEq.deriv_eq (hevX.mono fun x' hx' ↦ (solitonWave_coeff_ids ξ η
        hx').2.2.2.2.2.2.2.2.symm), deriv_const_mul_field, deriv_fun_sum fun m _ ↦
        (hh_d m).fun_mul (hd (l m) 1 1)]
    simp_rw [deriv_fun_mul (hh_d _) (hd _ 1 1), deriv_solitonPhaseH_x]
    dsimp only at hb_dx; simp_rw [hb_dx]; rw [← mul_assoc I I, Complex.I_mul_I, neg_one_mul]
    rw [← hv_id]; simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  exact ⟨hu_sum, hu_I, hw_I, hα, hβ⟩
private lemma solitonTemporalResiduals_eq_zero {k l : Fin N → ℂ} (ξ η : Fin N → ℂ)
    (hsub : ∀ n m, k n - l m ≠ 0) (hadd : ∀ n m, k n + l m ≠ 0)
    {x t : ℝ} (hreg : (x, t) ∈ solitonRegularLocus k l ξ η) :
    let ψ := fun t' z ↦ solitonWave k l ξ η x t' z; let u := solitonFieldU k l ξ η x t
    let v := solitonFieldV k l ξ η x t; let w := solitonFieldW k l ξ η x t
    let α := I * deriv (fun x' ↦ solitonFieldU k l ξ η x' t) x - u * v
    let β := I * deriv (fun x' ↦ solitonFieldW k l ξ η x' t) x + v * w
    (∀ n, deriv (fun t' ↦ ψ t' (k n) 0 0) t = -u * k n * ψ t (k n) 1 0 -
      I * u * w * (ψ t (k n) 0 0 - ψ t (-k n) 0 2) + α * ψ t (k n) 1 0) ∧
    (∀ n, deriv (fun t' ↦ ψ t' (-k n) 0 2) t = u * k n * ψ t (k n) 1 0 +
      I * u * w * (ψ t (k n) 0 0 - ψ t (-k n) 0 2) + α * ψ t (k n) 1 0) ∧
    (∀ m, deriv (fun t' ↦ ψ t' (l m) 0 1) t = -I * l m ^ 2 * ψ t (l m) 0 1 - u * l m *
      ψ t (l m) 1 1 - I * u * w * (ψ t (l m) 0 1 - ψ t (-l m) 0 1) + α * ψ t (l m) 1 1) ∧
    (∀ m, deriv (fun t' ↦ ψ t' (-l m) 0 1) t = -I * l m ^ 2 * ψ t (-l m) 0 1 + u * l m *
      ψ t (l m) 1 1 + I * u * w * (ψ t (l m) 0 1 - ψ t (-l m) 0 1) + α * ψ t (l m) 1 1) ∧
    (∀ m, deriv (fun t' ↦ ψ t' (l m) 1 1) t = -w * l m * (ψ t (l m) 0 1 - ψ t (-l m) 0 1) +
      2 * I * u * w * ψ t (l m) 1 1 - β * (ψ t (l m) 0 1 + ψ t (-l m) 0 1)) ∧
    (∀ n, deriv (fun t' ↦ ψ t' (k n) 1 0) t = I * k n ^ 2 * ψ t (k n) 1 0 - w * k n *
      (ψ t (k n) 0 0 - ψ t (-k n) 0 2) + 2 * I * u * w * ψ t (k n) 1 0 -
      β * (ψ t (k n) 0 0 + ψ t (-k n) 0 2)) := by
  dsimp only; obtain ⟨hMt, hN⟩ := (mem_solitonRegularLocus_iff k l ξ η (x, t)).1 hreg
  let g := solitonPhaseG k ξ x t; let h := solitonPhaseH l η x t
  let ψ (t' : ℝ) z := solitonWave k l ξ η x t' z; let a n := ψ t (k n) 0 0
  let c n := ψ t (-k n) 0 2; let p m := ψ t (l m) 0 1; let q m := ψ t (-l m) 0 1
  let b m := ψ t (l m) 1 1; let bh n := ψ t (k n) 1 0; let u := solitonFieldU k l ξ η x t
  let v := solitonFieldV k l ξ η x t; let w := solitonFieldW k l ξ η x t
  let α := I * deriv (fun x' ↦ solitonFieldU k l ξ η x' t) x - u * v
  let β := I * deriv (fun x' ↦ solitonFieldW k l ξ η x' t) x + v * w
  let k2a n := k n ^ 2 * a n; let k2c n := k n ^ 2 * c n; let kbh n := k n * bh n
  let l2b m := l m ^ 2 * b m; let lp m := l m * p m; let lq m := l m * q m
  let lb m := l m * b m; let ka n := k n * a n; let kc n := k n * c n
  have hD := solitonWave_curve_derivs ξ η (fun t' ↦ (x, t')) (by fun_prop) hreg
    (hasDerivAt_solitonPhaseG_t k ξ x t) (hasDerivAt_solitonPhaseH_t l η x t)
    (fun w' i j ↦ (solitonWave_slice_diffAt ξ η hreg w' i j).2)
  dsimp only at hD
  have ha_dt n := (hD (k n)).1; have hc_dt n := (hD (-k n)).2.2.1
  have hp_dt m := (hD (l m)).2.1; have hq_dt m := (hD (-l m)).2.1
  have hbh_dt n := (hD (k n)).2.2.2.1; have hb_dt m := (hD (l m)).2.2.2.2
  simp only [← sub_eq_add_neg] at hc_dt; simp only [sub_neg_eq_add, ← sub_eq_add_neg] at hq_dt
  obtain ⟨ha_id, hc_id, hp_id, hq_id, hbh_id, hb_id, _, _, hw_id⟩ := solitonWave_coeff_ids ξ η hreg
  obtain ⟨hu_sum, hu_I, hw_I, hα_sum, hβ_sum⟩ := soliton_temporal_aux_ids ξ η hsub hadd hreg
  have hsub' (n m : Fin N) : l m - k n ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp (hsub n m)).symm
  let At n := deriv (fun t' ↦ ψ t' (k n) 0 0) t -
    (-u * k n * bh n - I * u * w * (a n - c n) + α * bh n)
  let Ct n := deriv (fun t' ↦ ψ t' (-k n) 0 2) t -
    (u * k n * bh n + I * u * w * (a n - c n) + α * bh n)
  let Pt m := deriv (fun t' ↦ ψ t' (l m) 0 1) t -
    (-I * l m ^ 2 * p m - u * l m * b m - I * u * w * (p m - q m) + α * b m)
  let Qt m := deriv (fun t' ↦ ψ t' (-l m) 0 1) t -
    (-I * l m ^ 2 * q m + u * l m * b m + I * u * w * (p m - q m) + α * b m)
  have hAt n : At n - (-I * k n ^ 2 * a n + deriv (fun t' ↦ ψ t' (k n) 0 0) t) =
      I * k2a n + u * kbh n + I * u * w * a n + (-I * u * w) * c n + (-α) * bh n := by
    dsimp [At, k2a, kbh]; ring
  have hCt n : Ct n - (-I * k n ^ 2 * c n + deriv (fun t' ↦ ψ t' (-k n) 0 2) t) =
      I * k2c n + (-u) * kbh n + (-I * u * w) * a n + (I * u * w) * c n + (-α) * bh n := by
    dsimp [Ct, k2c, kbh]; ring
  have hE1 : At + Pt ᵥ* solitonH k l h = 0 := by
    ext n; simp only [Pi.add_apply, Pi.zero_apply, vecMul_solitonH_entry, At]
    rw [ha_dt n, neg_sum_mul_div_sub_add, sum_mul_div4 h (l · - k n) u (I * u * w) (-I * u * w)
      (-α) lb p q b (fun _ ↦ by dsimp only [Pt, lb]; ring),
      sum_mul_lin_div_sub (k n) l h b (hsub' n)]
    linear_combination u * hw_I + I * u * w * ha_id n - I * u * w * hc_id n +
      (u * k n - α) * hbh_id n
  have hE2 : Ct + Qt ᵥ* solitonH k l h = 0 := by
    ext n; simp only [Pi.add_apply, Pi.zero_apply, vecMul_solitonH_entry, Ct]
    rw [hc_dt n, neg_sum_mul_div_sub_add, sum_mul_div4 h (l · - k n) (-u) (I * u * w) (-I * u * w)
      (-α) lb q p b (fun _ ↦ by dsimp only [Qt, lb]; ring),
      sum_mul_lin_div_sub (k n) l h b (hsub' n)]
    linear_combination -u * hw_I - I * u * w * ha_id n + I * u * w * hc_id n -
      (u * k n + α) * hbh_id n
  have hE3 : Pt + At ᵥ* solitonG k l g + Ct ᵥ* solitonGtilde k l g = 0 := by
    ext m; simp only [Pi.add_apply, Pi.zero_apply, vecMul_solitonG_entry,
      vecMul_solitonGtilde_entry, Pt]
    rw [hp_dt m, neg_add_sum_mul_div_sub_add, sum_mul_div5 g (k · - l m) I u (I * u * w)
      (-I * u * w) (-α) k2a kbh a c bh hAt, sum_mul_div5 g (k · + l m) I (-u) (-I * u * w)
      (I * u * w) (-α) k2c kbh a c bh hCt, sum_mul_sq_div_sub (l m) k g a (hsub · m),
      sum_mul_sq_div_add (l m) k g c (hadd · m), sum_mul_lin_div_sub (l m) k g bh (hsub · m),
      sum_mul_lin_div_add (l m) k g bh (hadd · m)]
    linear_combination hα_sum - l m * hu_sum - α * hb_id m + u * l m * hb_id m +
      I * l m ^ 2 * hp_id m + I * u * w * hp_id m - I * u * w * hq_id m
  have hE4 : Qt + At ᵥ* solitonGtilde k l g + Ct ᵥ* solitonG k l g = 0 := by
    ext m; simp only [Pi.add_apply, Pi.zero_apply, vecMul_solitonG_entry,
      vecMul_solitonGtilde_entry, Qt]
    rw [hq_dt m, neg_add_sum_mul_div_sub_add, sum_mul_div5 g (k · + l m) I u (I * u * w)
      (-I * u * w) (-α) k2a kbh a c bh hAt, sum_mul_div5 g (k · - l m) I (-u) (-I * u * w)
      (I * u * w) (-α) k2c kbh a c bh hCt, sum_mul_sq_div_add (l m) k g a (hadd · m),
      sum_mul_sq_div_sub (l m) k g c (hsub · m), sum_mul_lin_div_add (l m) k g bh (hadd · m),
      sum_mul_lin_div_sub (l m) k g bh (hsub · m)]
    linear_combination hα_sum + l m * hu_sum - α * hb_id m - u * l m * hb_id m +
      I * l m ^ 2 * hq_id m - I * u * w * hp_id m + I * u * w * hq_id m
  obtain ⟨hAt0, hCt0, hPt0, hQx0⟩ := solitonHomSystem_eq_zero hMt hN hE1 hE2 hE3 hE4
  let Bt m := deriv (fun t' ↦ ψ t' (l m) 1 1) t -
    (-w * l m * (p m - q m) + 2 * I * u * w * b m - β * (p m + q m))
  let Bhat_t n := deriv (fun t' ↦ ψ t' (k n) 1 0) t -
    (I * k n ^ 2 * bh n - w * k n * (a n - c n) + 2 * I * u * w * bh n - β * (a n + c n))
  have hBht n : Bhat_t n - (-I * k n ^ 2 * bh n + deriv (fun t' ↦ ψ t' (k n) 1 0) t) =
      w * ka n + (-w) * kc n + (-2 * I * u * w) * bh n + β * (a n + c n) := by
    dsimp [Bhat_t, ka, kc]; ring
  have hB1 : Bhat_t + Bt ᵥ* solitonH k l h = 0 := by
    ext n; simp only [Pi.add_apply, Pi.zero_apply, vecMul_solitonH_entry, Bhat_t]
    rw [hbh_dt n, neg_sum_mul_div_sub_add, sum_mul_div5 h (l · - k n) (-I) w (-w) (-2 * I * u * w)
      β l2b lp lq b (fun m ↦ p m + q m) (fun _ ↦ by dsimp only [Bt, l2b, lp, lq]; ring),
      sum_mul_sq_div_sub (k n) l h b (hsub' n), sum_mul_lin_div_sub (k n) l h p (hsub' n),
      sum_mul_lin_div_sub (k n) l h q (hsub' n), sum_add_div h p q (l · - k n)]
    linear_combination -hβ_sum - k n * hw_id + w * k n * ha_id n - w * k n * hc_id n -
      2 * I * u * w * hbh_id n - I * k n ^ 2 * hbh_id n + β * ha_id n + β * hc_id n
  have hB2 : Bt + Bhat_t ᵥ* (solitonG k l g + solitonGtilde k l g) = 0 := by
    ext m; simp only [Pi.add_apply, Pi.zero_apply, vecMul_add, vecMul_solitonG_entry,
      vecMul_solitonGtilde_entry, Bt]
    rw [hb_dt m, ← add_assoc, neg_add_sum_mul_div_sub_add, sum_mul_div4 g (k · - l m) w (-w)
      (-2 * I * u * w) β ka kc bh (fun n ↦ a n + c n) hBht, sum_mul_div4 g (k · + l m) w (-w)
      (-2 * I * u * w) β ka kc bh (fun n ↦ a n + c n) hBht, sum_mul_lin_div_sub (l m) k g a
      (hsub · m), sum_mul_lin_div_sub (l m) k g c (hsub · m), sum_mul_lin_div_add (l m) k g a
      (hadd · m), sum_mul_lin_div_add (l m) k g c (hadd · m), sum_add_div g a c (k · - l m),
      sum_add_div g a c (k · + l m)]; linear_combination -2 * w * hu_I - 2 * I * u * w * hb_id m +
      w * l m * hp_id m - w * l m * hq_id m + β * hp_id m + β * hq_id m
  obtain ⟨hBhat0, hBt0⟩ := solitonHomNSystem_eq_zero hN hB1 hB2
  exact ⟨fun _ ↦ sub_eq_zero.mp (congrFun hAt0 _), fun _ ↦ sub_eq_zero.mp (congrFun hCt0 _),
    fun _ ↦ sub_eq_zero.mp (congrFun hPt0 _), fun _ ↦ sub_eq_zero.mp (congrFun hQx0 _),
    fun _ ↦ sub_eq_zero.mp (congrFun hBt0 _), fun _ ↦ sub_eq_zero.mp (congrFun hBhat0 _)⟩
private lemma solitonWave_derivT_core {k l : Fin N → ℂ} (ξ η : Fin N → ℂ)
    (hsub : ∀ n m, k n - l m ≠ 0) (hadd : ∀ n m, k n + l m ≠ 0)
    {x t : ℝ} (hreg : (x, t) ∈ solitonRegularLocus k l ξ η)
    {z : ℂ} (hz : ∀ j, z ≠ k j ∧ z ≠ -k j ∧ z ≠ l j ∧ z ≠ -l j)
    (i j : Fin 3) (hij : i = 0 ∨ (i = 1 ∧ (j = 0 ∨ j = 1))) :
    deriv (fun t' ↦ solitonWave k l ξ η x t' z i j) t =
      (laxTemporalOp z (solitonFieldU k l ξ η x t) (solitonFieldV k l ξ η x t)
          (solitonFieldW k l ξ η x t) (potentialMatrix (solitonFieldU k l ξ η x t)
            (solitonFieldV k l ξ η x t) (solitonFieldW k l ξ η x t))
          (potentialMatrix (deriv (fun x' ↦ solitonFieldU k l ξ η x' t) x)
            (deriv (fun x' ↦ solitonFieldV k l ξ η x' t) x)
            (deriv (fun x' ↦ solitonFieldW k l ξ η x' t) x)) *
        solitonWave k l ξ η x t z -
          (I * z ^ 2) • (solitonWave k l ξ η x t z * laxJtilde)) i j := by
  obtain ⟨hMt, hN⟩ := (mem_solitonRegularLocus_iff k l ξ η (x, t)).1 hreg
  let g := solitonPhaseG k ξ x t; let h := solitonPhaseH l η x t
  let u := solitonFieldU k l ξ η x t; let v := solitonFieldV k l ξ η x t
  let w := solitonFieldW k l ξ η x t; let ux := deriv (fun x' ↦ solitonFieldU k l ξ η x' t) x
  let wx := deriv (fun x' ↦ solitonFieldW k l ξ η x' t) x; let α := I * ux - u * v
  let β := I * wx + v * w; let a n := solitonWave k l ξ η x t (k n) 0 0
  let c n := solitonWave k l ξ η x t (-k n) 0 2; let p m := solitonWave k l ξ η x t (l m) 0 1
  let q m := solitonWave k l ξ η x t (-l m) 0 1; let b m := solitonWave k l ξ η x t (l m) 1 1
  let bh n := solitonWave k l ξ η x t (k n) 1 0
  obtain ⟨hT1, hT2, hT3, hT4, hT5, hT6⟩ := solitonTemporalResiduals_eq_zero ξ η hsub hadd hreg
  obtain ⟨_, _, _, _, _, _, _, _, hw_id⟩ := solitonWave_coeff_ids ξ η hreg
  obtain ⟨hu_sum, hu_I, hw_I, hα_sum, hβ_sum⟩ := soliton_temporal_aux_ids ξ η hsub hadd hreg
  obtain ⟨hlm_sub, hlm_add, hkn_sub, hkn_add⟩ := pole_ne_zero hz
  have hD := solitonWave_curve_derivs ξ η (fun t' ↦ (x, t')) (by fun_prop) hreg
    (hasDerivAt_solitonPhaseG_t k ξ x t) (hasDerivAt_solitonPhaseH_t l η x t)
    (fun w' a' b' ↦ (solitonWave_slice_diffAt ξ η hreg w' a' b').2) z
  obtain ⟨p00, p01, p02, p10, p11, p12, p20, p21, p22⟩ := solitonPsi_at_eval hMt hN z
  have hR := laxTemporalOp_mul_sub_entry z u v w ux
    (deriv (fun x' ↦ solitonFieldV k l ξ η x' t) x) wx (solitonWave k l ξ η x t z)
  dsimp only at *; simp only [← solitonWave_apply] at p00 p01 p02 p10 p11 p12 p20 p21 p22
  have hmk1 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl; have hmk2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
  rcases hij with rfl | ⟨rfl, rfl | rfl⟩
  · fin_cases j <;> simp only [Fin.zero_eta, hmk1, hmk2]
    · rw [hR.1, hD.1, sum_mul_div4 h (l · - z) (-u) (-I * u * w) (I * u * w) α
        (fun m ↦ l m * b m) p q b (fun m ↦ by rw [hT3 m]; ring),
        sum_mul_lin_div_sub z l h b hlm_sub, p00, p10, p20]; linear_combination u * hw_I
    · rw [hR.2.1, hD.2.1, sum_mul_div5 g (k · - z) (-I) (-u) (-I * u * w) (I * u * w) α
        (fun n ↦ k n ^ 2 * a n) (fun n ↦ k n * bh n) a c bh (fun n ↦ by rw [hT1 n]; ring),
        sum_mul_div5 g (k · + z) (-I) u (I * u * w) (-I * u * w) α (fun n ↦ k n ^ 2 * c n)
        (fun n ↦ k n * bh n) a c bh (fun n ↦ by rw [hT2 n]; ring),
        sum_mul_sq_div_sub z k g a hkn_sub, sum_mul_sq_div_add z k g c hkn_add,
        sum_mul_lin_div_sub z k g bh hkn_sub, sum_mul_lin_div_add z k g bh hkn_add,
        p01, p11, p21]; linear_combination hα_sum - z * hu_sum
    · rw [hR.2.2.1, hD.2.2.1, sum_mul_div4 h (l · + z) u (I * u * w) (-I * u * w) α
        (fun m ↦ l m * b m) p q b (fun m ↦ by rw [hT4 m]; ring),
        sum_mul_lin_div_add z l h b hlm_add, p02, p12, p22]; linear_combination -u * hw_I
  · rw [hR.2.2.2.1, hD.2.2.2.1, sum_mul_div5 h (l · - z) I (-w) w (2 * I * u * w) (-β)
      (fun m ↦ l m ^ 2 * b m) (fun m ↦ l m * p m) (fun m ↦ l m * q m) b (fun m ↦ p m + q m)
      (fun m ↦ by rw [hT5 m]; ring), sum_mul_sq_div_sub z l h b hlm_sub,
      sum_mul_lin_div_sub z l h p hlm_sub, sum_mul_lin_div_sub z l h q hlm_sub,
      sum_add_div h p q (l · - z), p00, p10, p20]; linear_combination -hβ_sum - z * hw_id
  · rw [hR.2.2.2.2, hD.2.2.2.2, sum_mul_div4 g (k · - z) (-w) w (2 * I * u * w) (-β)
      (fun n ↦ k n * a n) (fun n ↦ k n * c n) bh (fun n ↦ a n + c n)
      (fun n ↦ by rw [hT6 n]; ring), sum_mul_div4 g (k · + z) (-w) w (2 * I * u * w) (-β)
      (fun n ↦ k n * a n) (fun n ↦ k n * c n) bh (fun n ↦ a n + c n)
      (fun n ↦ by rw [hT6 n]; ring), sum_mul_lin_div_sub z k g a hkn_sub,
      sum_mul_lin_div_sub z k g c hkn_sub, sum_mul_lin_div_add z k g a hkn_add,
      sum_mul_lin_div_add z k g c hkn_add, sum_add_div g a c (k · - z),
      sum_add_div g a c (k · + z), p01, p11, p21]; linear_combination -2 * w * hu_I
/-- Temporal Lax pair equation `\psi_t = M(z) \psi - i z^2 \psi \tilde{J}` on
`solitonRegularLocus`. -/
theorem solitonWave_derivT {k l : Fin N → ℂ} (ξ η : Fin N → ℂ)
    (hsub : ∀ n m, k n - l m ≠ 0) (hadd : ∀ n m, k n + l m ≠ 0)
    {x t : ℝ} (hreg : (x, t) ∈ solitonRegularLocus k l ξ η)
    {z : ℂ} (hz : ∀ j, z ≠ k j ∧ z ≠ -k j ∧ z ≠ l j ∧ z ≠ -l j) :
    let u := solitonFieldU k l ξ η x t; let v := solitonFieldV k l ξ η x t
    let w := solitonFieldW k l ξ η x t; let Q := potentialMatrix u v w
    let Qx := potentialMatrix (deriv (fun x' ↦ solitonFieldU k l ξ η x' t) x)
      (deriv (fun x' ↦ solitonFieldV k l ξ η x' t) x)
      (deriv (fun x' ↦ solitonFieldW k l ξ η x' t) x)
    Matrix.of (fun i j ↦ deriv (fun t' ↦ solitonWave k l ξ η x t' z i j) t) =
      laxTemporalOp z u v w Q Qx * solitonWave k l ξ η x t z -
        (Complex.I * z ^ 2) • (solitonWave k l ξ η x t z * laxJtilde) := by
  dsimp only; rw [← Matrix.mul_smul]
  refine mat_deriv_eq_of_core (γ := fun t' ↦ (x, t')) ξ η
    (L := fun z' ↦ laxTemporalOp z' _ _ _ _ _)
    (C := fun z' ↦ (I * z' ^ 2) • laxJtilde) ?_ ?_ (fun {z'} hz' i j hij ↦ ?_) hz
  · ext a b; rw [flipMatrix_conj_entry]; fin_cases a <;> fin_cases b <;>
      simp [laxTemporalOp_def, laxTemporalM0_def, sq, Matrix.mul_apply, Fin.sum_univ_three,
        laxJ_apply, laxJtilde_apply, potentialMatrix_apply, semiOffPart_apply, Fin.rev] <;> ring
  · simp [flipMatrix_conj_laxJtilde]
  · simpa only [Matrix.mul_smul] using solitonWave_derivT_core ξ η hsub hadd hreg hz' i j hij
end LaxVerification

end Papers.arxiv_1406_6749

end
