module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamil P Michnicki, "3-d topological quantum
   memory with a power-law energy barrier", arXiv:1406.4227, https://arxiv.org/abs/1406.4227,
   DOI: https://doi.org/10.1103/PhysRevLett.113.130501. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.StabilizerCode.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith

/-!
# Stabilizer Code Hamiltonians, Energy Barriers, and CSS Factorization

This module formalizes the stabilizer Hamiltonian $H = -\sum_{h \in R} h$, its exact ground-state
subspace and excited-state Pauli eigenvalues on `InformationTheory.Coding.QubitHilbert`,
single-qubit Pauli error paths and energy barriers (`main.tex:60-72`), and exact CSS factorization
$\Delta_R = \min(\Delta_R^Z, \Delta_R^X)$ (`main.tex:140`).

## Main definitions

* `Papers.«arxiv-1406.4227».stabilizerHamiltonian`, `Papers.«arxiv-1406.4227».defectCount`:
  the commuting Pauli Hamiltonian $H = -\sum_{j} h_j$ on `QubitHilbert ι` and defect counter.
* `Papers.«arxiv-1406.4227».IsSingleQubitStep`, `Papers.«arxiv-1406.4227».IsPauliPath`,
  `Papers.«arxiv-1406.4227».IsLogicalPath`, `Papers.«arxiv-1406.4227».pathPeakEnergy`,
  `Papers.«arxiv-1406.4227».energyBarrier`: single-qubit Pauli error paths and energy barrier.
* `Papers.«arxiv-1406.4227».cssGenerators`, `Papers.«arxiv-1406.4227».xDefectCount`,
  `Papers.«arxiv-1406.4227».zDefectCount`, `Papers.«arxiv-1406.4227».zEnergyBarrier`,
  `Papers.«arxiv-1406.4227».xEnergyBarrier`: directional CSS energy barriers.

## Main results

* `Papers.«arxiv-1406.4227».stabilizerHamiltonian_apply_pauli`:
  $H (E \ket{\psi}) = (-|R| + 2 \varepsilon_R(E)) E \ket{\psi}$ for $\ket{\psi} \in \mathcal{H}_c$.
* `Papers.«arxiv-1406.4227».mem_codeSubspace_iff_hamiltonian_ground`:
  the ground-state eigenspace of $H$ equals `C.codeSubspace`.
* `Papers.«arxiv-1406.4227».css_energyBarrier_eq_min`:
  for any CSS code with $k > 0$, $\Delta = \min(\Delta^Z, \Delta^X)$.
-/

public section

noncomputable section

open Finset InformationTheory.Coding
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_1406_4227

/-! ### 1. Stabilizer Code Hamiltonian and Spectral Defect Energy -/

section Hamiltonian

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma zmod2_anticomm_phase :
    ∀ a b : ZMod 2, a + b = 1 → (2 * (a.val : ZMod 4)) = 2 + 2 * (b.val : ZMod 4) := by
  decide

/-- Two Pauli operators either commute or anticommute: `Commute P Q ∨ P * Q = negOne * (Q * P)`.
-/
theorem pauli_commute_or_anticommute {ι : Type*} [Fintype ι] (P Q : PauliOp ι) :
    Commute P Q ∨ P * Q = PauliOp.negOne * (Q * P) := by
  by_cases hc : Commute P Q
  · exact .inl hc
  · right
    rw [PauliOp.commute_iff_symplecticInner_eq_zero] at hc
    have h1 : PauliOp.symplecticInner P.symplecticVec Q.symplecticVec = 1 :=
      (zmod2_cases _).resolve_left hc
    ext
    · simp only [PauliOp.phase_mul, PauliOp.phase_negOne, PauliOp.zVec_negOne,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, ZMod.val_zero, Nat.cast_zero,
        mul_zero, add_zero]
      have hdiff :
          2 * ((∑ i : ι, P.zVec i * Q.xVec i).val : ZMod 4) =
            2 + 2 * ((∑ i : ι, Q.zVec i * P.xVec i).val : ZMod 4) := by
        have hsum : (∑ i : ι, P.zVec i * Q.xVec i) + ∑ i : ι, Q.zVec i * P.xVec i = 1 := by
          rw [← Finset.sum_add_distrib]
          simpa [PauliOp.symplecticInner_def, PauliOp.symplecticVec_apply, mul_comm, add_comm]
            using h1
        exact zmod2_anticomm_phase _ _ hsum
      rw [hdiff]; ring
    · simp [PauliOp.xVec_mul, add_comm]
    · simp [PauliOp.zVec_mul, add_comm]

/-- The stabilizer code Hamiltonian $H = -\sum_{j \in \gamma} h_j$ acting on `QubitHilbert ι`
(`main.tex:68, 96`). -/
def stabilizerHamiltonian {ι γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ]
    (gen : γ → PauliOp ι) : QubitHilbert ι →ₗ[ℂ] QubitHilbert ι :=
  -∑ j : γ, (gen j).toLin

/-- Number of Hamiltonian terms `gen j` violated by (anticommuting with) a Pauli error `E`
(`main.tex:106`). -/
def defectCount {ι γ : Type*} [Fintype ι] [Fintype γ]
    (gen : γ → PauliOp ι) (E : PauliOp ι) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : γ ↦ ¬ Commute E (gen j)).card

/-- The identity operator creates zero defects. -/
@[simp] theorem defectCount_one {ι γ : Type*} [Fintype ι] [Fintype γ]
    (gen : γ → PauliOp ι) : defectCount gen 1 = 0 := by
  classical
  simp [defectCount, Commute.one_left]

/-- Exact spectral eigenvalue of $H = -\sum_j h_j$ on an error-corrupted ground state
$E \ket{\psi}$ ($\ket{\psi} \in \mathcal{H}_c$):
$H(E \ket{\psi}) = (-|\gamma| + 2 \cdot \mathrm{defectCount}(\mathrm{gen}, E)) \cdot E \ket{\psi}$.
-/
theorem stabilizerHamiltonian_apply_pauli {ι γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ]
    {C : StabilizerCode ι} (gen : γ → PauliOp ι)
    (hgen : ∀ j, gen j ∈ C.stabilizer) (E : PauliOp ι) {ψ : QubitHilbert ι}
    (hψ : ψ ∈ C.codeSubspace) :
    stabilizerHamiltonian gen (E.toLin ψ) =
      (-(Fintype.card γ : ℂ) + 2 * (defectCount gen E : ℂ)) • (E.toLin ψ) := by
  classical
  have hterm : ∀ j : γ, (gen j).toLin (E.toLin ψ) =
      (if Commute E (gen j) then (1 : ℂ) else (-1 : ℂ)) • (E.toLin ψ) := by
    intro j
    have hcomp : (gen j).toLin (E.toLin ψ) = (gen j * E).toLin ψ := by
      rw [PauliOp.toLin_mul]; rfl
    rw [hcomp]
    rcases pauli_commute_or_anticommute (gen j) E with hc | hac
    · simp only [hc.symm, ↓reduceIte, one_smul]
      rw [hc.eq, PauliOp.toLin_mul, LinearMap.comp_apply,
        StabilizerCode.mem_codeSubspace_iff.mp hψ (gen j) (hgen j)]
    · have hnot : ¬ Commute E (gen j) := by
        intro hc
        have heq : E * gen j = PauliOp.negOne * (E * gen j) := hc.eq.trans hac
        have h1 : (1 : PauliOp ι) = PauliOp.negOne := by
          have := congrArg (· * (E * gen j)⁻¹) heq
          simpa [mul_assoc] using this
        exact PauliOp.negOne_ne_one h1.symm
      simp only [hnot, ↓reduceIte]
      rw [hac, PauliOp.toLin_mul, PauliOp.toLin_mul, LinearMap.comp_apply,
        LinearMap.comp_apply, StabilizerCode.mem_codeSubspace_iff.mp hψ (gen j) (hgen j)]
      have hnegLin : (PauliOp.negOne : PauliOp ι).toLin = -LinearMap.id := by
        rw [PauliOp.toLin_def, PauliOp.toMatrix_negOne, map_neg, ← PauliOp.toMatrix_one,
          ← PauliOp.toLin_def, PauliOp.toLin_one]
      rw [hnegLin, LinearMap.neg_apply, LinearMap.id_apply, neg_one_smul]
  have hsum : (∑ j : γ, (gen j).toLin) (E.toLin ψ) =
      (∑ j : γ, if Commute E (gen j) then (1 : ℂ) else (-1 : ℂ)) • (E.toLin ψ) := by
    rw [LinearMap.sum_apply, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ ↦ hterm j
  rw [stabilizerHamiltonian, LinearMap.neg_apply, hsum, ← neg_smul]
  congr 1
  have hsplit : (∑ j : γ, if Commute E (gen j) then (1 : ℂ) else (-1 : ℂ)) =
      (Fintype.card γ : ℂ) - 2 * (defectCount gen E : ℂ) := by
    have hrew : ∀ j : γ, (if Commute E (gen j) then (1 : ℂ) else (-1 : ℂ)) =
        (1 : ℂ) - if ¬ Commute E (gen j) then (2 : ℂ) else 0 := fun j ↦ by
      by_cases hc : Commute E (gen j) <;> simp [hc]; norm_num
    simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    simp only [defectCount, mul_comm]
  rw [hsplit]; ring

private lemma norm_sub_toLin_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : StabilizerCode ι} {h : PauliOp ι} (hh : h ∈ C.stabilizer) (ψ : QubitHilbert ι) :
    ‖ψ - h.toLin ψ‖ ^ 2 = 2 * Complex.re ⟪ψ, ψ - h.toLin ψ⟫_ℂ := by
  have hsq : h * h = 1 := C.mul_self_eq_one hh
  have hct : h.toMatrix.conjTranspose = h.toMatrix := by
    have h1 : h.toMatrix.conjTranspose * h.toMatrix = 1 :=
      PauliOp.toMatrix_conjTranspose_mul_self h
    calc h.toMatrix.conjTranspose
        = h.toMatrix.conjTranspose * (h * h).toMatrix := by
            rw [hsq, PauliOp.toMatrix_one, Matrix.mul_one]
      _ = (h.toMatrix.conjTranspose * h.toMatrix) * h.toMatrix := by
            rw [PauliOp.toMatrix_mul, Matrix.mul_assoc]
      _ = h.toMatrix := by rw [h1, Matrix.one_mul]
  have hadj : h.toLin.adjoint = h.toLin := by
    rw [PauliOp.toLin_def, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hct]
  have hisom : ‖h.toLin ψ‖ = ‖ψ‖ := by
    have hinner : ⟪h.toLin ψ, h.toLin ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
      rw [← LinearMap.adjoint_inner_right, hadj]
      have hcomp : h.toLin (h.toLin ψ) = ψ := by
        change (h.toLin ∘ₗ h.toLin) ψ = ψ
        rw [← PauliOp.toLin_mul, hsq, PauliOp.toLin_one, LinearMap.id_apply]
      rw [hcomp]
    have hsqn : ‖h.toLin ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
      exact_mod_cast hinner
    nlinarith [norm_nonneg (h.toLin ψ), norm_nonneg ψ]
  rw [norm_sub_sq (𝕜 := ℂ), hisom, ← RCLike.re_to_complex, inner_sub_right,
    inner_self_eq_norm_sq_to_K, map_sub, ← map_pow, RCLike.ofReal_re]
  ring

/-- **Ground-State Subspace Theorem (`main.tex:68`)**: When `gen : γ → PauliOp ι` generates
`C.stabilizer`, the ground-state eigenspace `{ψ | H ψ = -|γ| ψ}` of `stabilizerHamiltonian gen`
equals `C.codeSubspace`. -/
theorem mem_codeSubspace_iff_hamiltonian_ground {ι γ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype γ] {C : StabilizerCode ι} (gen : γ → PauliOp ι)
    (hgen_mem : ∀ j, gen j ∈ C.stabilizer)
    (hgen_span : Subgroup.closure (Set.range gen) = C.stabilizer) (ψ : QubitHilbert ι) :
    ψ ∈ C.codeSubspace ↔
      stabilizerHamiltonian gen ψ = (-(Fintype.card γ : ℂ)) • ψ := by
  constructor
  · intro hψ
    have h1 := stabilizerHamiltonian_apply_pauli gen hgen_mem 1 hψ
    simpa using h1
  · intro hground
    have hsum_zero : ∑ j : γ, (ψ - (gen j).toLin ψ) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
      have hH : ∑ j : γ, (gen j).toLin ψ = (Fintype.card γ : ℂ) • ψ := by
        have hg : -(∑ j : γ, (gen j).toLin ψ) = -(Fintype.card γ : ℂ) • ψ := by
          simpa [stabilizerHamiltonian, LinearMap.sum_apply] using hground
        rw [neg_smul] at hg
        exact neg_injective hg
      rw [hH, Nat.cast_smul_eq_nsmul, sub_self]
    have hnorm_sum : ∑ j : γ, ‖ψ - (gen j).toLin ψ‖ ^ 2 = 0 := by
      have hre : ∑ j : γ, Complex.re ⟪ψ, ψ - (gen j).toLin ψ⟫_ℂ = 0 := by
        rw [← Complex.re_sum, ← inner_sum, hsum_zero, inner_zero_right, Complex.zero_re]
      calc ∑ j : γ, ‖ψ - (gen j).toLin ψ‖ ^ 2
          = ∑ j : γ, 2 * Complex.re ⟪ψ, ψ - (gen j).toLin ψ⟫_ℂ :=
              Finset.sum_congr rfl fun j _ ↦ norm_sub_toLin_sq (hgen_mem j) ψ
        _ = 2 * ∑ j : γ, Complex.re ⟪ψ, ψ - (gen j).toLin ψ⟫_ℂ := by rw [Finset.mul_sum]
        _ = 0 := by rw [hre, mul_zero]
    have hfix_gen : ∀ j : γ, (gen j).toLin ψ = ψ := by
      intro j
      have h0 : ‖ψ - (gen j).toLin ψ‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hnorm_sum j (Finset.mem_univ j)
      have hn0 : ‖ψ - (gen j).toLin ψ‖ = 0 := sq_eq_zero_iff.mp h0
      exact (sub_eq_zero.mp (norm_eq_zero.mp hn0)).symm
    rw [StabilizerCode.mem_codeSubspace_iff]
    intro P hP
    rw [← hgen_span] at hP
    induction hP using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact hfix_gen j
    | one => simp
    | mul _ _ _ _ ha hb => rw [PauliOp.toLin_mul, LinearMap.comp_apply, hb, ha]
    | inv a ha_cl ha =>
      have haS : a ∈ C.stabilizer := hgen_span ▸ ha_cl
      rw [C.inv_eq_self haS]; exact ha

end Hamiltonian

/-! ### 2. Single-Qubit Pauli Paths, Energy Barrier, and CSS Factorization -/

section EnergyBarrier

/-- A single-qubit Pauli step changes the operator on at most one qubit:
`(P⁻¹ * Q).weight ≤ 1` (`main.tex:68, 106`). -/
def IsSingleQubitStep {ι : Type*} [Fintype ι] (P Q : PauliOp ι) : Prop :=
  (P⁻¹ * Q).weight ≤ 1

/-- A finite sequence of Pauli operators starting at `1` where consecutive operators differ by
at most a single-qubit Pauli operator. -/
def IsPauliPath {ι : Type*} [Fintype ι] (path : List (PauliOp ι)) : Prop :=
  path ≠ [] ∧ path.head? = some 1 ∧ path.IsChain IsSingleQubitStep

/-- A local single-qubit Pauli path enacting a nontrivial logical operator of `C`
(`main.tex:68`). -/
def IsLogicalPath {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : StabilizerCode ι) (path : List (PauliOp ι)) : Prop :=
  IsPauliPath path ∧ ∃ L, path.getLast? = some L ∧ C.IsNontrivialLogical L

/-- Maximum number of violated Hamiltonian terms along a Pauli path. -/
def pathPeakEnergy {ι γ : Type*} [Fintype ι] [Fintype γ]
    (gen : γ → PauliOp ι) (path : List (PauliOp ι)) : ℕ :=
  (path.map (defectCount gen)).foldr max 0

theorem defectCount_le_pathPeakEnergy {ι γ : Type*} [Fintype ι] [Fintype γ]
    (gen : γ → PauliOp ι) {path : List (PauliOp ι)} {E : PauliOp ι} (hE : E ∈ path) :
    defectCount gen E ≤ pathPeakEnergy gen path := by
  induction path with
  | nil => simp at hE
  | cons a t ih =>
    simp only [pathPeakEnergy, List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hE with rfl | ht
    · exact le_max_left _ _
    · exact (ih ht).trans (le_max_right _ _)

theorem pathPeakEnergy_le_iff {ι γ : Type*} [Fintype ι] [Fintype γ]
    (gen : γ → PauliOp ι) {path : List (PauliOp ι)} {B : ℕ} :
    pathPeakEnergy gen path ≤ B ↔ ∀ E ∈ path, defectCount gen E ≤ B := by
  induction path with
  | nil => simp [pathPeakEnergy]
  | cons a t ih =>
    simp only [pathPeakEnergy, List.map_cons, List.foldr_cons, max_le_iff, List.mem_cons,
      forall_eq_or_imp]
    exact and_congr_right fun _ ↦ ih

/-- The energy barrier $\Delta_R$ of a stabilizer Hamiltonian `(C, gen)`: the minimum peak
energy over all single-qubit Pauli paths from `1` to any nontrivial logical operator
(`main.tex:68`). -/
def energyBarrier {ι γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ]
    (C : StabilizerCode ι) (gen : γ → PauliOp ι) : ℕ :=
  sInf {e : ℕ | ∃ path, IsLogicalPath C path ∧ pathPeakEnergy gen path = e}

/-- A single-bit-flip step on binary vectors `ι → ZMod 2`. -/
def IsSingleBitStep {ι : Type*} [Fintype ι] (u v : ι → ZMod 2) : Prop :=
  hammingDist u v ≤ 1

theorem isSingleBitStep_iff {ι : Type*} [Fintype ι] {u v : ι → ZMod 2} :
    IsSingleBitStep u v ↔ hammingDist u v ≤ 1 :=
  Iff.rfl

/-- A finite sequence of binary vectors starting at `0` with single-bit-flip steps. -/
def IsBinaryPath {ι : Type*} [Fintype ι] (path : List (ι → ZMod 2)) : Prop :=
  path ≠ [] ∧ path.head? = some 0 ∧ path.IsChain IsSingleBitStep

theorem isBinaryPath_iff {ι : Type*} [Fintype ι] {path : List (ι → ZMod 2)} :
    IsBinaryPath path ↔ path ≠ [] ∧ path.head? = some 0 ∧ path.IsChain IsSingleBitStep :=
  Iff.rfl

/-- Maximum energy along a binary path for a given energy functional `E : (ι → ZMod 2) → ℕ`. -/
def binaryPeakEnergy {ι : Type*} (E : (ι → ZMod 2) → ℕ) (path : List (ι → ZMod 2)) : ℕ :=
  (path.map E).foldr max 0

theorem energy_le_binaryPeakEnergy {ι : Type*} (E : (ι → ZMod 2) → ℕ)
    {path : List (ι → ZMod 2)} {v : ι → ZMod 2} (hv : v ∈ path) :
    E v ≤ binaryPeakEnergy E path := by
  induction path with
  | nil => simp at hv
  | cons a t ih =>
    simp only [binaryPeakEnergy, List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hv with rfl | ht
    · exact le_max_left _ _
    · exact (ih ht).trans (le_max_right _ _)

theorem binaryPeakEnergy_le_iff {ι : Type*} (E : (ι → ZMod 2) → ℕ)
    {path : List (ι → ZMod 2)} {B : ℕ} :
    binaryPeakEnergy E path ≤ B ↔ ∀ v ∈ path, E v ≤ B := by
  induction path with
  | nil => simp [binaryPeakEnergy]
  | cons a t ih =>
    simp only [binaryPeakEnergy, List.map_cons, List.foldr_cons, max_le_iff, List.mem_cons,
      forall_eq_or_imp]
    exact and_congr_right fun _ ↦ ih

/-- Any binary vector `v : ι → ZMod 2` can be reached from `0` by a single-bit-flip binary path.
-/
theorem exists_isBinaryPath_to {ι : Type*} [Fintype ι] (v : ι → ZMod 2) :
    ∃ path : List (ι → ZMod 2), IsBinaryPath path ∧ path.getLast? = some v := by
  classical
  have aux : ∀ (s : Finset ι), ∃ path : List (ι → ZMod 2),
      IsBinaryPath path ∧ path.getLast? = some (fun q ↦ if q ∈ s then v q else 0) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      refine ⟨[0], ⟨by simp, rfl, by simp⟩, ?_⟩
      simp; rfl
    | insert a t ha ih =>
      obtain ⟨path, ⟨hne, hhead, hchain⟩, hlast⟩ := ih
      let w : ι → ZMod 2 := fun q ↦ if q ∈ insert a t then v q else 0
      refine ⟨path ++ [w], ⟨by simp, ?_, ?_⟩, by simp [w]⟩
      · cases path with
        | nil => exact (hne rfl).elim
        | cons x xs => simpa using hhead
      · rw [List.isChain_append]
        refine ⟨hchain, by simp, fun x hx y hy ↦ ?_⟩
        rw [hlast] at hx
        injection hx with hx_eq
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hx_eq; subst hy
        rw [IsSingleBitStep, hammingDist]
        have hsub : (Finset.univ.filter fun q : ι ↦
            (if q ∈ t then v q else 0) ≠ (if q ∈ insert a t then v q else 0)) ⊆ {a} := by
          intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hq ⊢
          by_contra hqa
          exact hq (by simp [Finset.mem_insert, hqa])
        exact (Finset.card_le_card hsub).trans (by simp)
  obtain ⟨path, hp, hlast⟩ := aux Finset.univ
  exact ⟨path, hp, by simpa using hlast⟩

section CSSFactorization

variable {ι rowX rowZ : Type*} [Fintype ι] [DecidableEq ι] [Fintype rowX] [Fintype rowZ]

/-- Indexed generator family `rowX ⊕ rowZ → PauliOp ι` of a CSS code `C`. -/
def cssGenerators (C : CSSCode rowX rowZ ι) : rowX ⊕ rowZ → PauliOp ι :=
  Sum.elim (fun i ↦ PauliOp.pauliX (C.hX i)) (fun j ↦ PauliOp.pauliZ (C.hZ j))

theorem cssGenerators_inl (C : CSSCode rowX rowZ ι) (i : rowX) :
    cssGenerators C (.inl i) = PauliOp.pauliX (C.hX i) := by rfl

theorem cssGenerators_inr (C : CSSCode rowX rowZ ι) (j : rowZ) :
    cssGenerators C (.inr j) = PauliOp.pauliZ (C.hZ j) := by rfl

/-- Number of violated $X$-checks for a $Z$-error vector `z : ι → ZMod 2`:
`hammingNorm (C.hX *ᵥ z)`. -/
def xDefectCount (C : CSSCode rowX rowZ ι) (z : ι → ZMod 2) : ℕ :=
  hammingNorm (C.hX *ᵥ z)

theorem xDefectCount_eq (C : CSSCode rowX rowZ ι) (z : ι → ZMod 2) :
    xDefectCount C z = hammingNorm (C.hX *ᵥ z) := by rfl

/-- Number of violated $Z$-checks for an $X$-error vector `x : ι → ZMod 2`:
`hammingNorm (C.hZ *ᵥ x)`. -/
def zDefectCount (C : CSSCode rowX rowZ ι) (x : ι → ZMod 2) : ℕ :=
  hammingNorm (C.hZ *ᵥ x)

theorem zDefectCount_eq (C : CSSCode rowX rowZ ι) (x : ι → ZMod 2) :
    zDefectCount C x = hammingNorm (C.hZ *ᵥ x) := by rfl

/-- Exact CSS defect decomposition: total defects of a Pauli error `E` equal the sum of its
$X$-check defects (from `E.zVec`) and $Z$-check defects (from `E.xVec`). -/
theorem defectCount_cssGenerators (C : CSSCode rowX rowZ ι) (E : PauliOp ι) :
    defectCount (cssGenerators C) E = xDefectCount C E.zVec + zDefectCount C E.xVec := by
  classical
  have hX : ∀ i : rowX, ¬ Commute E (PauliOp.pauliX (C.hX i)) ↔ (C.hX *ᵥ E.zVec) i ≠ 0 := by
    intro i
    rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
    simp [PauliOp.symplecticVec_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hZ : ∀ j : rowZ, ¬ Commute E (PauliOp.pauliZ (C.hZ j)) ↔ (C.hZ *ᵥ E.xVec) j ≠ 0 := by
    intro j
    rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
    simp [PauliOp.symplecticVec_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [defectCount, xDefectCount, zDefectCount, hammingNorm, hammingNorm]
  let e : {a : rowX ⊕ rowZ // ¬ Commute E (cssGenerators C a)} ≃
      {i : rowX // (C.hX *ᵥ E.zVec) i ≠ 0} ⊕ {j : rowZ // (C.hZ *ᵥ E.xVec) j ≠ 0} :=
    { toFun := fun ⟨a, ha⟩ ↦ match a, ha with
        | .inl i, hi => .inl ⟨i, (hX i).mp hi⟩
        | .inr j, hj => .inr ⟨j, (hZ j).mp hj⟩
      invFun := fun s ↦ match s with
        | .inl ⟨i, hi⟩ => ⟨.inl i, (hX i).mpr hi⟩
        | .inr ⟨j, hj⟩ => ⟨.inr j, (hZ j).mpr hj⟩
      left_inv := fun ⟨a, _⟩ ↦ by cases a <;> rfl
      right_inv := fun s ↦ by rcases s with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }
  have hc := Fintype.card_congr e
  simp only [Fintype.card_subtype, Fintype.card_sum] at hc
  exact hc

/-- A binary $Z$-logical path of a CSS code `C`: single-bit-flip path from `0` to a nontrivial
$Z$-logical vector in `ker hX \ rowSpan hZ`. -/
def IsZLogicalPath (C : CSSCode rowX rowZ ι) (path : List (ι → ZMod 2)) : Prop :=
  IsBinaryPath path ∧ ∃ z, path.getLast? = some z ∧ C.hX *ᵥ z = 0 ∧ z ∉ C.hZ.generatedBy

theorem isZLogicalPath_iff {C : CSSCode rowX rowZ ι} {path : List (ι → ZMod 2)} :
    IsZLogicalPath C path ↔
      IsBinaryPath path ∧ ∃ z, path.getLast? = some z ∧ C.hX *ᵥ z = 0 ∧ z ∉ C.hZ.generatedBy :=
  Iff.rfl

/-- A binary $X$-logical path of a CSS code `C`: single-bit-flip path from `0` to a nontrivial
$X$-logical vector in `ker hZ \ rowSpan hX`. -/
def IsXLogicalPath (C : CSSCode rowX rowZ ι) (path : List (ι → ZMod 2)) : Prop :=
  IsBinaryPath path ∧ ∃ x, path.getLast? = some x ∧ C.hZ *ᵥ x = 0 ∧ x ∉ C.hX.generatedBy

theorem isXLogicalPath_iff {C : CSSCode rowX rowZ ι} {path : List (ι → ZMod 2)} :
    IsXLogicalPath C path ↔
      IsBinaryPath path ∧ ∃ x, path.getLast? = some x ∧ C.hZ *ᵥ x = 0 ∧ x ∉ C.hX.generatedBy :=
  Iff.rfl

/-- The $Z$-logical energy barrier $\Delta^Z(C)$: minimum peak $X$-check defect count over all
single-qubit $Z$-paths implementing a nontrivial $Z$-logical operator. -/
def zEnergyBarrier (C : CSSCode rowX rowZ ι) : ℕ :=
  sInf {e : ℕ | ∃ path, IsZLogicalPath C path ∧ binaryPeakEnergy (xDefectCount C) path = e}

theorem zEnergyBarrier_eq (C : CSSCode rowX rowZ ι) :
    zEnergyBarrier C =
      sInf {e : ℕ | ∃ path, IsZLogicalPath C path ∧ binaryPeakEnergy (xDefectCount C) path = e} :=
  by rfl

/-- The $X$-logical energy barrier $\Delta^X(C)$: minimum peak $Z$-check defect count over all
single-qubit $X$-paths implementing a nontrivial $X$-logical operator. -/
def xEnergyBarrier (C : CSSCode rowX rowZ ι) : ℕ :=
  sInf {e : ℕ | ∃ path, IsXLogicalPath C path ∧ binaryPeakEnergy (zDefectCount C) path = e}

theorem xEnergyBarrier_eq (C : CSSCode rowX rowZ ι) :
    xEnergyBarrier C =
      sInf {e : ℕ | ∃ path, IsXLogicalPath C path ∧ binaryPeakEnergy (zDefectCount C) path = e} :=
  by rfl

private lemma isChain_map_of_imp {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    {f : α → β} (hf : ∀ a b, R a b → S (f a) (f b)) {l : List α} (hl : l.IsChain R) :
    (l.map f).IsChain S := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b bs =>
      rw [List.isChain_cons_cons] at hl
      rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
      exact ⟨hf a b hl.1, ih hl.2⟩

private lemma pauliZ_isLogicalPath_of_isZLogicalPath {C : CSSCode rowX rowZ ι}
    {path : List (ι → ZMod 2)} (hp : IsZLogicalPath C path) :
    IsLogicalPath C.toStabilizerCode (path.map PauliOp.pauliZ) ∧
      pathPeakEnergy (cssGenerators C) (path.map PauliOp.pauliZ) =
        binaryPeakEnergy (xDefectCount C) path := by
  obtain ⟨⟨hne, hhead, hchain⟩, z, hlast, hker, hnot⟩ := hp
  have hstep : ∀ u v : ι → ZMod 2,
      IsSingleBitStep u v → IsSingleQubitStep (PauliOp.pauliZ u) (PauliOp.pauliZ v) := by
    intro u v huv
    rw [IsSingleQubitStep, PauliOp.weight_def]
    have hinv : (PauliOp.pauliZ u)⁻¹ = PauliOp.pauliZ u := by ext <;> simp
    rw [hinv, PauliOp.pauliZ_mul_pauliZ]
    have hcard : (PauliOp.pauliZ (u + v)).support.card = hammingDist u v := by
      rw [hammingDist, PauliOp.support_def]
      congr 1; ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, PauliOp.xVec_pauliZ,
        PauliOp.zVec_pauliZ, Pi.zero_apply, ne_eq, not_true_eq_false, false_or, Pi.add_apply]
      have hz2 : ∀ a b : ZMod 2, a + b ≠ 0 ↔ a ≠ b := by decide
      exact hz2 (u q) (v q)
    rw [hcard]; exact huv
  have hL : C.toStabilizerCode.IsNontrivialLogical (PauliOp.pauliZ z) := by
    rw [StabilizerCode.isNontrivialLogical_def, StabilizerCode.mem_centralizer_iff_symplecticInner]
    refine ⟨fun v hv ↦ ?_, fun hm ↦ ?_⟩
    · rw [C.mem_symplecticSubspace_toStabilizerCode_iff] at hv
      obtain ⟨a, ha⟩ := Matrix.mem_generatedBy_iff.mp hv.1
      rw [PauliOp.symplecticInner_def]
      have hdot : (∑ q : ι, (v q).1 * z q) = 0 := by
        change (fun q ↦ (v q).1) ⬝ᵥ z = 0
        rw [← ha, ← Matrix.dotProduct_mulVec, hker, dotProduct_zero]
      simpa [PauliOp.symplecticVec_apply] using hdot
    · rw [C.mem_symplecticSubspace_toStabilizerCode_iff] at hm
      exact hnot (by simpa using hm.2)
  refine ⟨⟨⟨by simpa using hne, by simp [hhead], isChain_map_of_imp hstep hchain⟩,
    PauliOp.pauliZ z, by simp [List.getLast?_map, hlast], hL⟩, ?_⟩
  simp only [pathPeakEnergy, binaryPeakEnergy, List.map_map]
  congr 2; ext u
  simp [defectCount_cssGenerators, zDefectCount]

private lemma pauliX_isLogicalPath_of_isXLogicalPath {C : CSSCode rowX rowZ ι}
    {path : List (ι → ZMod 2)} (hp : IsXLogicalPath C path) :
    IsLogicalPath C.toStabilizerCode (path.map PauliOp.pauliX) ∧
      pathPeakEnergy (cssGenerators C) (path.map PauliOp.pauliX) =
        binaryPeakEnergy (zDefectCount C) path := by
  obtain ⟨⟨hne, hhead, hchain⟩, x, hlast, hker, hnot⟩ := hp
  have hstep : ∀ u v : ι → ZMod 2,
      IsSingleBitStep u v → IsSingleQubitStep (PauliOp.pauliX u) (PauliOp.pauliX v) := by
    intro u v huv
    rw [IsSingleQubitStep, PauliOp.weight_def]
    have hinv : (PauliOp.pauliX u)⁻¹ = PauliOp.pauliX u := by ext <;> simp
    rw [hinv, PauliOp.pauliX_mul_pauliX]
    have hcard : (PauliOp.pauliX (u + v)).support.card = hammingDist u v := by
      rw [hammingDist, PauliOp.support_def]
      congr 1; ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, PauliOp.xVec_pauliX,
        PauliOp.zVec_pauliX, Pi.zero_apply, ne_eq, not_true_eq_false, or_false, Pi.add_apply]
      have hz2 : ∀ a b : ZMod 2, a + b ≠ 0 ↔ a ≠ b := by decide
      exact hz2 (u q) (v q)
    rw [hcard]; exact huv
  have hL : C.toStabilizerCode.IsNontrivialLogical (PauliOp.pauliX x) := by
    rw [StabilizerCode.isNontrivialLogical_def, StabilizerCode.mem_centralizer_iff_symplecticInner]
    refine ⟨fun v hv ↦ ?_, fun hm ↦ ?_⟩
    · rw [C.mem_symplecticSubspace_toStabilizerCode_iff] at hv
      obtain ⟨b, hb⟩ := Matrix.mem_generatedBy_iff.mp hv.2
      rw [PauliOp.symplecticInner_def]
      have hdot : (∑ q : ι, (v q).2 * x q) = 0 := by
        change (fun q ↦ (v q).2) ⬝ᵥ x = 0
        rw [← hb, ← Matrix.dotProduct_mulVec, hker, dotProduct_zero]
      simpa [PauliOp.symplecticVec_apply] using hdot
    · rw [C.mem_symplecticSubspace_toStabilizerCode_iff] at hm
      exact hnot (by simpa using hm.1)
  refine ⟨⟨⟨by simpa using hne, by simp [hhead], isChain_map_of_imp hstep hchain⟩,
    PauliOp.pauliX x, by simp [List.getLast?_map, hlast], hL⟩, ?_⟩
  simp only [pathPeakEnergy, binaryPeakEnergy, List.map_map]
  congr 2; ext u
  simp [defectCount_cssGenerators, xDefectCount]

/-- **CSS Energy Barrier Factorization (`main.tex:140`)**:
For any CSS stabilizer code with at least one logical qubit (`0 < numLogicalQubits`), the full
single-qubit Pauli energy barrier equals `min (zEnergyBarrier C) (xEnergyBarrier C)`. -/
theorem css_energyBarrier_eq_min {C : CSSCode rowX rowZ ι}
    (hk : 0 < C.toStabilizerCode.numLogicalQubits) :
    energyBarrier C.toStabilizerCode (cssGenerators C) =
      min (zEnergyBarrier C) (xEnergyBarrier C) := by
  have hZne : {e : ℕ | ∃ path, IsZLogicalPath C path ∧
      binaryPeakEnergy (xDefectCount C) path = e}.Nonempty := by
    obtain ⟨z, hker, hnot⟩ := C.exists_mem_ker_HX_notMem_generatedBy_HZ hk
    obtain ⟨path, hp, hlast⟩ := exists_isBinaryPath_to z
    exact ⟨binaryPeakEnergy (xDefectCount C) path, path, ⟨hp, z, hlast, hker, hnot⟩, rfl⟩
  have hXne : {e : ℕ | ∃ path, IsXLogicalPath C path ∧
      binaryPeakEnergy (zDefectCount C) path = e}.Nonempty := by
    obtain ⟨x, hker, hnot⟩ := C.exists_mem_ker_HZ_notMem_generatedBy_HX hk
    obtain ⟨path, hp, hlast⟩ := exists_isBinaryPath_to x
    exact ⟨binaryPeakEnergy (zDefectCount C) path, path, ⟨hp, x, hlast, hker, hnot⟩, rfl⟩
  refine le_antisymm (le_min ?_ ?_) ?_
  · obtain ⟨path, hp, hpk⟩ := Nat.sInf_mem hZne
    have ⟨hlog, hpeq⟩ := pauliZ_isLogicalPath_of_isZLogicalPath hp
    exact Nat.sInf_le ⟨path.map PauliOp.pauliZ, hlog, hpeq.trans hpk⟩
  · obtain ⟨path, hp, hpk⟩ := Nat.sInf_mem hXne
    have ⟨hlog, hpeq⟩ := pauliX_isLogicalPath_of_isXLogicalPath hp
    exact Nat.sInf_le ⟨path.map PauliOp.pauliX, hlog, hpeq.trans hpk⟩
  · have hPne : {e : ℕ | ∃ path, IsLogicalPath C.toStabilizerCode path ∧
        pathPeakEnergy (cssGenerators C) path = e}.Nonempty := by
      obtain ⟨e, path, hp, hpk⟩ := hZne
      have ⟨hlog, hpeq⟩ := pauliZ_isLogicalPath_of_isZLogicalPath hp
      exact ⟨e, path.map PauliOp.pauliZ, hlog, hpeq.trans hpk⟩
    obtain ⟨path, ⟨⟨hne, hhead, hchain⟩, L, hlast, hL⟩, hpk⟩ := Nat.sInf_mem hPne
    rw [StabilizerCode.isNontrivialLogical_def,
      StabilizerCode.mem_centralizer_iff_symplecticInner] at hL
    have hkerZ : C.hX *ᵥ L.zVec = 0 := by
      ext i
      have hi := hL.1 (fun q ↦ (C.hX i q, 0))
        (C.mem_symplecticSubspace_toStabilizerCode_iff.mpr
          ⟨C.hX.row_mem_generatedBy i, C.hZ.generatedBy.zero_mem⟩)
      simpa [PauliOp.symplecticInner_def, Matrix.mulVec, dotProduct] using hi
    have hkerX : C.hZ *ᵥ L.xVec = 0 := by
      ext j
      have hj := hL.1 (fun q ↦ (0, C.hZ j q))
        (C.mem_symplecticSubspace_toStabilizerCode_iff.mpr
          ⟨C.hX.generatedBy.zero_mem, C.hZ.row_mem_generatedBy j⟩)
      simpa [PauliOp.symplecticInner_def, Matrix.mulVec, dotProduct] using hj
    have hnot_both := hL.2
    rw [C.mem_symplecticSubspace_toStabilizerCode_iff] at hnot_both
    simp only [PauliOp.symplecticVec_apply, not_and_or] at hnot_both
    have hstepZ : ∀ P Q : PauliOp ι, IsSingleQubitStep P Q → IsSingleBitStep P.zVec Q.zVec := by
      intro P Q hPQ
      rw [IsSingleQubitStep, PauliOp.weight_def] at hPQ
      rw [IsSingleBitStep, hammingDist]
      have hsub : (Finset.univ.filter fun q ↦ P.zVec q ≠ Q.zVec q) ⊆ (P⁻¹ * Q).support := by
        intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, PauliOp.mem_support_iff,
          PauliOp.zVec_mul, PauliOp.zVec_inv, Pi.add_apply] at hq ⊢
        right
        have hz2 : ∀ a b : ZMod 2, a ≠ b → a + b ≠ 0 := by decide
        exact hz2 _ _ hq
      exact (Finset.card_le_card hsub).trans hPQ
    have hstepX : ∀ P Q : PauliOp ι, IsSingleQubitStep P Q → IsSingleBitStep P.xVec Q.xVec := by
      intro P Q hPQ
      rw [IsSingleQubitStep, PauliOp.weight_def] at hPQ
      rw [IsSingleBitStep, hammingDist]
      have hsub : (Finset.univ.filter fun q ↦ P.xVec q ≠ Q.xVec q) ⊆ (P⁻¹ * Q).support := by
        intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, PauliOp.mem_support_iff,
          PauliOp.xVec_mul, PauliOp.xVec_inv, Pi.add_apply] at hq ⊢
        left
        have hz2 : ∀ a b : ZMod 2, a ≠ b → a + b ≠ 0 := by decide
        exact hz2 _ _ hq
      exact (Finset.card_le_card hsub).trans hPQ
    rcases hnot_both with hnotX | hnotZ
    · have hXpath : IsXLogicalPath C (path.map PauliOp.xVec) :=
        ⟨⟨by simpa using hne, by simp [hhead], isChain_map_of_imp hstepX hchain⟩,
          L.xVec, by simp [List.getLast?_map, hlast], hkerX, hnotX⟩
      have hle : binaryPeakEnergy (zDefectCount C) (path.map PauliOp.xVec) ≤
          pathPeakEnergy (cssGenerators C) path := by
        rw [binaryPeakEnergy_le_iff]
        intro v hv
        obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hv
        have h1 : zDefectCount C E.xVec ≤ defectCount (cssGenerators C) E := by
          rw [defectCount_cssGenerators]; omega
        exact h1.trans (defectCount_le_pathPeakEnergy (cssGenerators C) hE)
      have hmem : binaryPeakEnergy (zDefectCount C) (path.map PauliOp.xVec) ∈
          {e : ℕ | ∃ p, IsXLogicalPath C p ∧ binaryPeakEnergy (zDefectCount C) p = e} :=
        ⟨path.map PauliOp.xVec, hXpath, rfl⟩
      exact (min_le_right _ _).trans ((Nat.sInf_le hmem).trans (hle.trans (le_of_eq hpk)))
    · have hZpath : IsZLogicalPath C (path.map PauliOp.zVec) :=
        ⟨⟨by simpa using hne, by simp [hhead], isChain_map_of_imp hstepZ hchain⟩,
          L.zVec, by simp [List.getLast?_map, hlast], hkerZ, hnotZ⟩
      have hle : binaryPeakEnergy (xDefectCount C) (path.map PauliOp.zVec) ≤
          pathPeakEnergy (cssGenerators C) path := by
        rw [binaryPeakEnergy_le_iff]
        intro v hv
        obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hv
        have h1 : xDefectCount C E.zVec ≤ defectCount (cssGenerators C) E := by
          rw [defectCount_cssGenerators]; omega
        exact h1.trans (defectCount_le_pathPeakEnergy (cssGenerators C) hE)
      have hmem : binaryPeakEnergy (xDefectCount C) (path.map PauliOp.zVec) ∈
          {e : ℕ | ∃ p, IsZLogicalPath C p ∧ binaryPeakEnergy (xDefectCount C) p = e} :=
        ⟨path.map PauliOp.zVec, hZpath, rfl⟩
      exact (min_le_left _ _).trans ((Nat.sInf_le hmem).trans (hle.trans (le_of_eq hpk)))

end CSSFactorization

end EnergyBarrier

end Papers.arxiv_1406_4227
