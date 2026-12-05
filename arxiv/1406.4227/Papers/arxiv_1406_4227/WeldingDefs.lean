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

import Mathlib.Data.Finset.SymmDiff

/-!
# Appendix: CSS Stabilizer Subgroups, Qubit Restriction, and Welded Stabilizer Codes

This module formalizes the foundational definitions and Observations 1 and 2 of the appendix
("Appendix: the Theory of Welding", `main.tex:160-255`) of Kamil P. Michnicki, *"3-d topological
quantum memory with a power-law energy barrier"* (`arXiv:1406.4227`), built directly on
`InformationTheory.Coding.PauliOp` and `InformationTheory.Coding.StabilizerCode`.

## Main definitions

* `Papers.«arxiv-1406.4227».xTypeSubgroup`, `Papers.«arxiv-1406.4227».zTypeSubgroup`:
  the subgroups of `+1`-phased pure $X$-type and pure $Z$-type Pauli operators (`main.tex:177-185`).
* `Papers.«arxiv-1406.4227».zProd`: commutative product of a finite set of $Z$-type operators.
* `Papers.«arxiv-1406.4227».xStabilizers`, `Papers.«arxiv-1406.4227».zStabilizers`,
  `Papers.«arxiv-1406.4227».IsCSSStabilizerCode`, `Papers.«arxiv-1406.4227».zNormalizer`,
  `Papers.«arxiv-1406.4227».zTypeOn`, `Papers.«arxiv-1406.4227».zNormalizerOn`,
  `Papers.«arxiv-1406.4227».IsMinimalZLogicalGen` (`main.tex:173-214`).
* `Papers.«arxiv-1406.4227».activeQubits`, `Papers.«arxiv-1406.4227».restrictOp`:
  nontrivial qubit support $Q(S)$ and restriction operator $\theta_Q(O)$ (`main.tex:218-224`).
* `Papers.«arxiv-1406.4227».weldedXStabilizers`, `Papers.«arxiv-1406.4227».weldedZStabilizers`,
  `Papers.«arxiv-1406.4227».weldedStabilizerCode` (`main.tex:236-245`).

## Main results

* `Papers.«arxiv-1406.4227».isCSSStabilizerCode_toStabilizerCode`,
  `Papers.«arxiv-1406.4227».isCSSStabilizerCode_weldedStabilizerCode`.
* `Papers.«arxiv-1406.4227».restrictOp_mem_zNormalizer_of_welded` (Observation 1,
  `main.tex:228-233`).
* `Papers.«arxiv-1406.4227».restrictOp_nontrivial_of_welded_nontrivial` (Observation 2,
  `main.tex:249-254`).
-/

public section

noncomputable section

open Finset InformationTheory.Coding

namespace Papers.arxiv_1406_4227

/-! ### 1. Pure $X$-type and $Z$-type subgroups and subset products -/

section Helpers

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

private lemma fun_zmod2_add_self {ι : Type*} (f : ι → ZMod 2) : f + f = 0 :=
  funext fun q ↦ zmod2_add_self (f q)

end Helpers

section PureTypes

/-- The subgroup $\langle X_1, \dots, X_n \rangle$ of `+1`-phased pure $X$-type Pauli operators
(`main.tex:177-185`). -/
def xTypeSubgroup (ι : Type*) [Fintype ι] : Subgroup (PauliOp ι) where
  carrier := {P | P.phase = 0 ∧ P.zVec = 0}
  mul_mem' := by
    rintro P Q ⟨hPp, hPz⟩ ⟨hQp, hQz⟩
    exact ⟨by simp [PauliOp.phase_mul, hPp, hQp, hPz], by simp [PauliOp.zVec_mul, hPz, hQz]⟩
  one_mem' := ⟨PauliOp.phase_one, PauliOp.zVec_one⟩
  inv_mem' := by
    rintro P ⟨hPp, hPz⟩
    exact ⟨by simp [PauliOp.phase_inv, hPp, hPz], by simp [PauliOp.zVec_inv, hPz]⟩

/-- The subgroup $\langle Z_1, \dots, Z_n \rangle$ of `+1`-phased pure $Z$-type Pauli operators
(`main.tex:181-185`). -/
def zTypeSubgroup (ι : Type*) [Fintype ι] : Subgroup (PauliOp ι) where
  carrier := {P | P.phase = 0 ∧ P.xVec = 0}
  mul_mem' := by
    rintro P Q ⟨hPp, hPx⟩ ⟨hQp, hQx⟩
    exact ⟨by simp [PauliOp.phase_mul, hPp, hQp, hQx], by simp [PauliOp.xVec_mul, hPx, hQx]⟩
  one_mem' := ⟨PauliOp.phase_one, PauliOp.xVec_one⟩
  inv_mem' := by
    rintro P ⟨hPp, hPx⟩
    exact ⟨by simp [PauliOp.phase_inv, hPp, hPx], by simp [PauliOp.xVec_inv, hPx]⟩

variable {ι : Type*} [Fintype ι]

/-- Membership in `xTypeSubgroup ι`. -/
theorem mem_xTypeSubgroup_iff {P : PauliOp ι} :
    P ∈ xTypeSubgroup ι ↔ P.phase = 0 ∧ P.zVec = 0 :=
  Iff.rfl

/-- Every pure $X$-operator `PauliOp.pauliX x` belongs to `xTypeSubgroup ι`. -/
@[simp] theorem pauliX_mem_xTypeSubgroup (x : ι → ZMod 2) :
    PauliOp.pauliX x ∈ xTypeSubgroup ι :=
  ⟨PauliOp.phase_pauliX x, PauliOp.zVec_pauliX x⟩

/-- Every element of `xTypeSubgroup ι` equals `PauliOp.pauliX P.xVec`. -/
theorem eq_pauliX_of_mem_xTypeSubgroup {P : PauliOp ι} (hP : P ∈ xTypeSubgroup ι) :
    P = PauliOp.pauliX P.xVec := by
  ext <;> simp [hP.1, hP.2]

/-- Membership in `zTypeSubgroup ι`. -/
theorem mem_zTypeSubgroup_iff {P : PauliOp ι} :
    P ∈ zTypeSubgroup ι ↔ P.phase = 0 ∧ P.xVec = 0 :=
  Iff.rfl

/-- Every pure $Z$-operator `PauliOp.pauliZ z` belongs to `zTypeSubgroup ι`. -/
@[simp] theorem pauliZ_mem_zTypeSubgroup (z : ι → ZMod 2) :
    PauliOp.pauliZ z ∈ zTypeSubgroup ι :=
  ⟨PauliOp.phase_pauliZ z, PauliOp.xVec_pauliZ z⟩

/-- Every element of `zTypeSubgroup ι` equals `PauliOp.pauliZ P.zVec`. -/
theorem eq_pauliZ_of_mem_zTypeSubgroup {P : PauliOp ι} (hP : P ∈ zTypeSubgroup ι) :
    P = PauliOp.pauliZ P.zVec := by
  ext <;> simp [hP.1, hP.2]

/-- Elements of `zTypeSubgroup ι` commute pairwise. -/
theorem commute_of_mem_zTypeSubgroup {P Q : PauliOp ι}
    (hP : P ∈ zTypeSubgroup ι) (hQ : Q ∈ zTypeSubgroup ι) : Commute P Q := by
  rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
  simp [hP.2, hQ.2]

/-- Elements of `zTypeSubgroup ι` square to `1`. -/
theorem mul_self_of_mem_zTypeSubgroup {P : PauliOp ι} (hP : P ∈ zTypeSubgroup ι) :
    P * P = 1 := by
  rw [eq_pauliZ_of_mem_zTypeSubgroup hP, PauliOp.pauliZ_mul_pauliZ, fun_zmod2_add_self,
    PauliOp.pauliZ_zero]

/-- Elements of `zTypeSubgroup ι` equal their own inverses. -/
theorem inv_eq_self_of_mem_zTypeSubgroup {P : PauliOp ι} (hP : P ∈ zTypeSubgroup ι) :
    P⁻¹ = P :=
  inv_eq_of_mul_eq_one_right (mul_self_of_mem_zTypeSubgroup hP)

/-- Elements of `xTypeSubgroup ι` commute pairwise. -/
theorem commute_of_mem_xTypeSubgroup {P Q : PauliOp ι}
    (hP : P ∈ xTypeSubgroup ι) (hQ : Q ∈ xTypeSubgroup ι) : Commute P Q := by
  rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
  simp [hP.2, hQ.2]

/-- Elements of `xTypeSubgroup ι` square to `1`. -/
theorem mul_self_of_mem_xTypeSubgroup {P : PauliOp ι} (hP : P ∈ xTypeSubgroup ι) :
    P * P = 1 := by
  rw [eq_pauliX_of_mem_xTypeSubgroup hP, PauliOp.pauliX_mul_pauliX, fun_zmod2_add_self,
    PauliOp.pauliX_zero]

end PureTypes

section ZProd

/-- Commutative product of a finite set of $Z$-type Pauli operators:
$\prod_{h \in Y} h = Z^{\sum_{h \in Y} h.\mathrm{zVec}}$. -/
def zProd {ι : Type*} (Y : Finset (PauliOp ι)) : PauliOp ι :=
  PauliOp.pauliZ (∑ h ∈ Y, h.zVec)

theorem zProd_eq_pauliZ {ι : Type*} (Y : Finset (PauliOp ι)) :
    zProd Y = PauliOp.pauliZ (∑ h ∈ Y, h.zVec) := by rfl

@[simp] theorem zProd_empty {ι : Type*} : zProd (∅ : Finset (PauliOp ι)) = 1 := by
  simp [zProd]

@[simp] theorem phase_zProd {ι : Type*} (Y : Finset (PauliOp ι)) : (zProd Y).phase = 0 := by
  simp [zProd]

@[simp] theorem xVec_zProd {ι : Type*} (Y : Finset (PauliOp ι)) : (zProd Y).xVec = 0 := by
  simp [zProd]

@[simp] theorem zVec_zProd {ι : Type*} (Y : Finset (PauliOp ι)) :
    (zProd Y).zVec = ∑ h ∈ Y, h.zVec := by
  simp [zProd]

@[simp] theorem zProd_mem_zTypeSubgroup {ι : Type*} [Fintype ι] (Y : Finset (PauliOp ι)) :
    zProd Y ∈ zTypeSubgroup ι :=
  pauliZ_mem_zTypeSubgroup _

theorem zProd_singleton {ι : Type*} [Fintype ι] {P : PauliOp ι} (hP : P ∈ zTypeSubgroup ι) :
    zProd ({P} : Finset (PauliOp ι)) = P := by
  simp only [zProd, Finset.sum_singleton]
  exact (eq_pauliZ_of_mem_zTypeSubgroup hP).symm

theorem zProd_insert {ι : Type*} [Fintype ι] {h : PauliOp ι} {Y : Finset (PauliOp ι)}
    (hh : h ∈ zTypeSubgroup ι) (hnot : h ∉ Y) :
    zProd (insert h Y) = h * zProd Y := by
  rw [zProd, Finset.sum_insert hnot, ← PauliOp.pauliZ_mul_pauliZ,
    ← eq_pauliZ_of_mem_zTypeSubgroup hh, zProd]

theorem zProd_union_disjoint {ι : Type*} [Fintype ι] {A B : Finset (PauliOp ι)}
    (hd : Disjoint A B) : zProd (A ∪ B) = zProd A * zProd B := by
  rw [zProd, Finset.sum_union hd, ← PauliOp.pauliZ_mul_pauliZ, zProd, zProd]

theorem zProd_mul_zProd {ι : Type*} [Fintype ι] (A B : Finset (PauliOp ι)) :
    zProd A * zProd B = zProd (symmDiff A B) := by
  classical
  rw [zProd, zProd, PauliOp.pauliZ_mul_pauliZ, zProd]
  congr 1
  have hdA : Disjoint (A \ B) (A ∩ B) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hdB : Disjoint (B \ A) (A ∩ B) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
  have hdAB : Disjoint (A \ B) (B \ A) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hA : (∑ h ∈ A, h.zVec) = (∑ h ∈ A \ B, h.zVec) + ∑ h ∈ A ∩ B, h.zVec := by
    rw [← Finset.sum_union hdA, Finset.sdiff_union_inter]
  have hB : (∑ h ∈ B, h.zVec) = (∑ h ∈ B \ A, h.zVec) + ∑ h ∈ A ∩ B, h.zVec := by
    rw [← Finset.sum_union hdB, Finset.inter_comm, Finset.sdiff_union_inter]
  have hsymm : symmDiff A B = (A \ B) ∪ (B \ A) := rfl
  rw [hA, hB, hsymm, Finset.sum_union hdAB]
  have hcancel : (∑ h ∈ A ∩ B, h.zVec) + ∑ h ∈ A ∩ B, h.zVec = 0 := fun_zmod2_add_self _
  calc
    (∑ h ∈ A \ B, h.zVec) + (∑ h ∈ A ∩ B, h.zVec) +
        ((∑ h ∈ B \ A, h.zVec) + ∑ h ∈ A ∩ B, h.zVec)
      = ((∑ h ∈ A \ B, h.zVec) + ∑ h ∈ B \ A, h.zVec) +
          ((∑ h ∈ A ∩ B, h.zVec) + ∑ h ∈ A ∩ B, h.zVec) := by abel
    _ = (∑ h ∈ A \ B, h.zVec) + ∑ h ∈ B \ A, h.zVec := by rw [hcancel, add_zero]

/-- Characterization of `Subgroup.closure H` for a set `H ⊆ zTypeSubgroup ι`: every element of
$\langle H \rangle$ is a finite subset product `zProd Y` with `↑Y ⊆ H`. -/
theorem mem_closure_zType_iff {ι : Type*} [Fintype ι] {H : Set (PauliOp ι)}
    (hH : ∀ h ∈ H, h ∈ zTypeSubgroup ι) {g : PauliOp ι} :
    g ∈ Subgroup.closure H ↔ ∃ Y : Finset (PauliOp ι), (∀ h ∈ Y, h ∈ H) ∧ zProd Y = g := by
  classical
  let K : Subgroup (PauliOp ι) :=
    { carrier := {g | ∃ Y : Finset (PauliOp ι), (∀ h ∈ Y, h ∈ H) ∧ zProd Y = g}
      mul_mem' := by
        rintro a b ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
        refine ⟨symmDiff A B, fun h hh ↦ ?_, (zProd_mul_zProd A B).symm⟩
        rcases Finset.mem_symmDiff.mp hh with ⟨ha, _⟩ | ⟨hb, _⟩
        · exact hA h ha
        · exact hB h hb
      one_mem' := ⟨∅, by simp, zProd_empty⟩
      inv_mem' := by
        rintro a ⟨A, hA, rfl⟩
        exact ⟨A, hA, (inv_eq_self_of_mem_zTypeSubgroup (zProd_mem_zTypeSubgroup A)).symm⟩ }
  constructor
  · intro hg
    have hle : Subgroup.closure H ≤ K := (Subgroup.closure_le K).mpr fun h hh ↦
      ⟨{h}, by simp [hh], zProd_singleton (hH h hh)⟩
    exact hle hg
  · rintro ⟨Y, hY, rfl⟩
    induction Y using Finset.induction with
    | empty => rw [zProd_empty]; exact (Subgroup.closure H).one_mem
    | insert a s ha ih =>
      rw [zProd_insert (hH a (hY a (Finset.mem_insert_self a s))) ha]
      exact (Subgroup.closure H).mul_mem
        (Subgroup.subset_closure (hY a (Finset.mem_insert_self a s)))
        (ih fun h hs ↦ hY h (Finset.mem_insert_of_mem hs))

/-- Every element of `Subgroup.closure (A ∪ B)` for $Z$-type sets `A`, `B` factors as `u * v`
with `u ∈ Subgroup.closure A` and `v ∈ Subgroup.closure B`. -/
theorem mem_closure_union_zType_iff {ι : Type*} [Fintype ι] {A B : Set (PauliOp ι)}
    (hA : ∀ h ∈ A, h ∈ zTypeSubgroup ι) (hB : ∀ h ∈ B, h ∈ zTypeSubgroup ι) {g : PauliOp ι} :
    g ∈ Subgroup.closure (A ∪ B) ↔
      ∃ u ∈ Subgroup.closure A, ∃ v ∈ Subgroup.closure B, u * v = g := by
  classical
  constructor
  · intro hg
    have hAB : ∀ h ∈ A ∪ B, h ∈ zTypeSubgroup ι := fun h hh ↦ hh.elim (hA h) (hB h)
    obtain ⟨Y, hY, rfl⟩ := (mem_closure_zType_iff hAB).mp hg
    let YA := Y.filter (· ∈ A)
    let YB := Y.filter (· ∉ A)
    have hpart : Y = YA ∪ YB := by
      ext h; simp only [YA, YB, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint YA YB :=
      Finset.disjoint_left.mpr fun h h1 h2 ↦ (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    refine ⟨zProd YA, (mem_closure_zType_iff hA).mpr ⟨YA, fun h hh ↦ (Finset.mem_filter.mp hh).2,
      rfl⟩, zProd YB, (mem_closure_zType_iff hB).mpr ⟨YB, fun h hh ↦ ?_, rfl⟩, ?_⟩
    · have ⟨hYmem, hnotA⟩ := Finset.mem_filter.mp hh
      exact (hY h hYmem).resolve_left hnotA
    · rw [← zProd_union_disjoint hdisj, ← hpart]
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.closure_mono Set.subset_union_left hu)
      (Subgroup.closure_mono Set.subset_union_right hv)

end ZProd

/-! ### 2. Qubit Restriction, CSS Subgroups, and Active Qubits -/

section RestrictOps

/-- Restriction $\theta_Q(O)$ of a product Pauli operator $O$ to qubits $Q \subseteq \iota$:
keeps the $X$ and $Z$ Pauli factors on $q \in Q$, replaces factors on $q \notin Q$ by $I$,
and sets phase to `0` (`main.tex:222-224`). -/
def restrictOp {ι : Type*} [DecidableEq ι] (Q : Finset ι) (P : PauliOp ι) : PauliOp ι :=
  ⟨0, fun q ↦ if q ∈ Q then P.xVec q else 0, fun q ↦ if q ∈ Q then P.zVec q else 0⟩

@[simp] theorem phase_restrictOp {ι : Type*} [DecidableEq ι] (Q : Finset ι) (P : PauliOp ι) :
    (restrictOp Q P).phase = 0 := by rfl

@[simp] theorem xVec_restrictOp {ι : Type*} [DecidableEq ι] (Q : Finset ι) (P : PauliOp ι)
    (q : ι) :
    (restrictOp Q P).xVec q = if q ∈ Q then P.xVec q else 0 := by rfl

@[simp] theorem zVec_restrictOp {ι : Type*} [DecidableEq ι] (Q : Finset ι) (P : PauliOp ι)
    (q : ι) :
    (restrictOp Q P).zVec q = if q ∈ Q then P.zVec q else 0 := by rfl

@[simp] theorem restrictOp_one {ι : Type*} [DecidableEq ι] (Q : Finset ι) :
    restrictOp Q (1 : PauliOp ι) = 1 := by
  ext <;> simp

@[simp] theorem restrictOp_pauliZ {ι : Type*} [DecidableEq ι] (Q : Finset ι)
    (z : ι → ZMod 2) :
    restrictOp Q (PauliOp.pauliZ z) = PauliOp.pauliZ (fun q ↦ if q ∈ Q then z q else 0) := by
  ext <;> simp

/-- Support of `restrictOp Q P` is `P.support ∩ Q`. -/
@[simp] theorem support_restrictOp {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Finset ι)
    (P : PauliOp ι) :
    (restrictOp Q P).support = P.support ∩ Q := by
  ext q
  simp only [PauliOp.mem_support_iff, xVec_restrictOp, zVec_restrictOp, Finset.mem_inter]
  by_cases hq : q ∈ Q <;> simp [hq]

/-- Iterated restriction intersects the qubit subsets: $\theta_{Q_1}(\theta_{Q_2}(P)) =
\theta_{Q_1 \cap Q_2}(P)$. -/
theorem restrictOp_restrictOp {ι : Type*} [DecidableEq ι] (Q₁ Q₂ : Finset ι) (P : PauliOp ι) :
    restrictOp Q₁ (restrictOp Q₂ P) = restrictOp (Q₁ ∩ Q₂) P := by
  ext q
  · simp
  · by_cases h1 : q ∈ Q₁ <;> by_cases h2 : q ∈ Q₂ <;> simp [h1, h2]
  · by_cases h1 : q ∈ Q₁ <;> by_cases h2 : q ∈ Q₂ <;> simp [h1, h2]

/-- Restriction of a `zProd` equals `PauliOp.pauliZ` of the sum of restricted $Z$-vectors. -/
theorem restrictOp_zProd {ι : Type*} [DecidableEq ι] (Q : Finset ι) (Y : Finset (PauliOp ι)) :
    restrictOp Q (zProd Y) = PauliOp.pauliZ (∑ h ∈ Y, (restrictOp Q h).zVec) := by
  ext q
  · simp
  · simp [zProd]
  · simp only [zVec_restrictOp, zVec_zProd, PauliOp.zVec_pauliZ, Finset.sum_apply]
    by_cases hq : q ∈ Q <;> simp [hq]

end RestrictOps

section CodeSubgroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The subgroup $S_i^X = S_i \cap \langle X_1, \dots, X_n \rangle$ of $X$-type stabilizers
(`main.tex:177-179`). -/
def xStabilizers (C : StabilizerCode ι) : Subgroup (PauliOp ι) :=
  C.stabilizer ⊓ xTypeSubgroup ι

theorem mem_xStabilizers_iff {C : StabilizerCode ι} {P : PauliOp ι} :
    P ∈ xStabilizers C ↔ P ∈ C.stabilizer ∧ P ∈ xTypeSubgroup ι :=
  Iff.rfl

/-- The subgroup $S_i^Z = S_i \cap \langle Z_1, \dots, Z_n \rangle$ of $Z$-type stabilizers
(`main.tex:181-183`). -/
def zStabilizers (C : StabilizerCode ι) : Subgroup (PauliOp ι) :=
  C.stabilizer ⊓ zTypeSubgroup ι

theorem mem_zStabilizers_iff {C : StabilizerCode ι} {P : PauliOp ι} :
    P ∈ zStabilizers C ↔ P ∈ C.stabilizer ∧ P ∈ zTypeSubgroup ι :=
  Iff.rfl

/-- A stabilizer code is of the CSS type when $S = \langle S^X \cup S^Z \rangle$
(`main.tex:173-175`). -/
def IsCSSStabilizerCode (C : StabilizerCode ι) : Prop :=
  C.stabilizer = Subgroup.closure ((xStabilizers C : Set (PauliOp ι)) ∪ zStabilizers C)

/-- Every `InformationTheory.Coding.CSSCode` converts to a CSS `StabilizerCode`. -/
theorem isCSSStabilizerCode_toStabilizerCode {rowX rowZ : Type*}
    [Fintype rowX] [Fintype rowZ] (C : CSSCode rowX rowZ ι) :
    IsCSSStabilizerCode C.toStabilizerCode := by
  rw [IsCSSStabilizerCode]
  refine le_antisymm ?_ ((Subgroup.closure_le _).mpr ?_)
  · intro P hP
    rw [C.mem_stabilizer_toStabilizerCode_iff] at hP
    have hX : PauliOp.pauliX P.xVec ∈ xStabilizers C.toStabilizerCode :=
      ⟨C.mem_stabilizer_toStabilizerCode_iff.mpr
        ⟨PauliOp.phase_pauliX _, by simpa using hP.2.1, by simp⟩,
        pauliX_mem_xTypeSubgroup _⟩
    have hZ : PauliOp.pauliZ P.zVec ∈ zStabilizers C.toStabilizerCode :=
      ⟨C.mem_stabilizer_toStabilizerCode_iff.mpr
        ⟨PauliOp.phase_pauliZ _, by simp, by simpa using hP.2.2⟩,
        pauliZ_mem_zTypeSubgroup _⟩
    have hmul : P = PauliOp.pauliX P.xVec * PauliOp.pauliZ P.zVec := by ext <;> simp [hP.1]
    rw [hmul]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (.inl hX))
      (Subgroup.subset_closure (.inr hZ))
  · rintro P (hX | hZ)
    · exact hX.1
    · exact hZ.1

/-- The group $N_i^Z = N_i \cap \langle Z_1, \dots, Z_n \rangle$ of $Z$-type operators commuting
with every stabilizer of `C` (`main.tex:203-205`). -/
def zNormalizer (C : StabilizerCode ι) : Subgroup (PauliOp ι) :=
  C.centralizer ⊓ zTypeSubgroup ι

theorem mem_zNormalizer_iff {C : StabilizerCode ι} {P : PauliOp ι} :
    P ∈ zNormalizer C ↔ P ∈ C.centralizer ∧ P ∈ zTypeSubgroup ι :=
  Iff.rfl

/-- The subgroup of $Z$-type operators supported on a qubit subset `Q : Finset ι`. -/
def zTypeOn (Q : Finset ι) : Subgroup (PauliOp ι) where
  carrier := {P | P ∈ zTypeSubgroup ι ∧ P.support ⊆ Q}
  mul_mem' := by
    rintro P R ⟨hPz, hPs⟩ ⟨hRz, hRs⟩
    exact ⟨(zTypeSubgroup ι).mul_mem hPz hRz,
      (PauliOp.support_mul_subset P R).trans (Finset.union_subset hPs hRs)⟩
  one_mem' := ⟨(zTypeSubgroup ι).one_mem, by intro q hq; simp at hq⟩
  inv_mem' := by
    rintro P ⟨hPz, hPs⟩
    exact ⟨(zTypeSubgroup ι).inv_mem hPz, by simpa using hPs⟩

theorem mem_zTypeOn_iff {Q : Finset ι} {P : PauliOp ι} :
    P ∈ zTypeOn Q ↔ P ∈ zTypeSubgroup ι ∧ P.support ⊆ Q :=
  Iff.rfl

theorem zTypeOn_mono {Q₁ Q₂ : Finset ι} (h : Q₁ ⊆ Q₂) : zTypeOn Q₁ ≤ zTypeOn Q₂ :=
  fun _ hP ↦ ⟨hP.1, hP.2.trans h⟩

/-- The group of $Z$-type normalizer operators of `C` supported on qubits `Q` (`main.tex:203-205`,
localized to the code's qubit set `Q`). -/
def zNormalizerOn (C : StabilizerCode ι) (Q : Finset ι) : Subgroup (PauliOp ι) :=
  zNormalizer C ⊓ zTypeOn Q

theorem mem_zNormalizerOn_iff {C : StabilizerCode ι} {Q : Finset ι} {P : PauliOp ι} :
    P ∈ zNormalizerOn C Q ↔ P ∈ zNormalizer C ∧ P ∈ zTypeOn Q :=
  Iff.rfl

/-- A set $L$ is a minimal generating set for $Z$-type logical operators on qubits `Q` when
$\langle L \cup S^Z \rangle = N^Z(Q)$ and $\langle L \rangle \cap S^Z = \{1\}$
(`main.tex:212-214`). -/
def IsMinimalZLogicalGen (C : StabilizerCode ι) (Q : Finset ι) (L : Set (PauliOp ι)) : Prop :=
  Subgroup.closure (L ∪ (zStabilizers C : Set (PauliOp ι))) = zNormalizerOn C Q ∧
    Subgroup.closure L ⊓ zStabilizers C = ⊥

theorem isMinimalZLogicalGen_iff {C : StabilizerCode ι} {Q : Finset ι} {L : Set (PauliOp ι)} :
    IsMinimalZLogicalGen C Q L ↔
      Subgroup.closure (L ∪ (zStabilizers C : Set (PauliOp ι))) = zNormalizerOn C Q ∧
        Subgroup.closure L ⊓ zStabilizers C = ⊥ :=
  Iff.rfl

/-- The set $Q(S)$ of qubits on which a set of Pauli operators `S` acts non-trivially
(`main.tex:218-220`; for a Pauli operator $h$, $\mathrm{tr}_q h = 0 \iff q \in h.\mathrm{support}$).
-/
def activeQubits (S : Set (PauliOp ι)) : Finset ι := by
  classical
  exact Finset.univ.filter fun q ↦ ∃ h ∈ S, q ∈ h.support

/-- Membership in `activeQubits S`. -/
@[simp] theorem mem_activeQubits_iff {S : Set (PauliOp ι)} {q : ι} :
    q ∈ activeQubits S ↔ ∃ h ∈ S, q ∈ h.support := by
  classical
  simp [activeQubits]

/-- Every element of `S` has support contained in `activeQubits S`. -/
theorem support_subset_activeQubits {S : Set (PauliOp ι)} {h : PauliOp ι}
    (hh : h ∈ S) : h.support ⊆ activeQubits S :=
  fun _ hq ↦ mem_activeQubits_iff.mpr ⟨h, hh, hq⟩

/-- Restriction of a $Z$-type operator stays $Z$-type. -/
theorem restrictOp_mem_zTypeSubgroup {Q : Finset ι} {P : PauliOp ι}
    (hP : P ∈ zTypeSubgroup ι) : restrictOp Q P ∈ zTypeSubgroup ι := by
  refine ⟨phase_restrictOp Q P, funext fun q ↦ ?_⟩
  simp [hP.2]

/-- Restriction of a $Z$-type operator belongs to `zTypeOn Q`. -/
theorem restrictOp_mem_zTypeOn {Q : Finset ι} {P : PauliOp ι}
    (hP : P ∈ zTypeSubgroup ι) : restrictOp Q P ∈ zTypeOn Q :=
  ⟨restrictOp_mem_zTypeSubgroup hP, by rw [support_restrictOp]; exact Finset.inter_subset_right⟩

/-- If `P` is $Z$-type and supported on `Q`, then `restrictOp Q P = P`. -/
theorem restrictOp_eq_self_of_mem_zTypeOn {Q : Finset ι} {P : PauliOp ι}
    (hP : P ∈ zTypeOn Q) : restrictOp Q P = P := by
  ext q
  · exact hP.1.1.symm
  · simp [hP.1.2]
  · by_cases hq : q ∈ Q
    · simp [hq]
    · simp only [zVec_restrictOp, hq, ↓reduceIte]
      by_contra hne
      have hmem : q ∈ P.support := PauliOp.mem_support_iff.mpr (.inr (Ne.symm hne))
      exact hq (hP.2 hmem)

/-- Restriction is multiplicative on $Z$-type operators. -/
theorem restrictOp_mul_of_zType (Q : Finset ι) {P R : PauliOp ι}
    (hP : P ∈ zTypeSubgroup ι) (hR : R ∈ zTypeSubgroup ι) :
    restrictOp Q (P * R) = restrictOp Q P * restrictOp Q R := by
  ext q
  · simp [PauliOp.phase_mul, hR.2]
  · simp [PauliOp.xVec_mul, hP.2, hR.2]
  · by_cases hq : q ∈ Q <;> simp [PauliOp.zVec_mul, hq]

/-- Commutation with an operator supported on `Q` depends only on `restrictOp Q`. -/
theorem commute_restrictOp_iff {Q : Finset ι} {A B : PauliOp ι} (hA : A.support ⊆ Q) :
    Commute A (restrictOp Q B) ↔ Commute A B := by
  rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.commute_iff_symplecticInner_eq_zero,
    PauliOp.symplecticInner_def, PauliOp.symplecticInner_def]
  suffices h : (∑ q : ι, ((A.symplecticVec q).1 * ((restrictOp Q B).symplecticVec q).2 +
      (A.symplecticVec q).2 * ((restrictOp Q B).symplecticVec q).1)) =
      ∑ q : ι, ((A.symplecticVec q).1 * (B.symplecticVec q).2 +
      (A.symplecticVec q).2 * (B.symplecticVec q).1) by rw [h]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hq : q ∈ Q
  · simp [PauliOp.symplecticVec_apply, hq]
  · have hqA : q ∉ A.support := fun hm ↦ hq (hA hm)
    rw [PauliOp.mem_support_iff] at hqA
    push Not at hqA
    simp [PauliOp.symplecticVec_apply, hqA.1, hqA.2]

/-- If a $Z$-type operator supported on `Q₁ ∪ Q₂` has trivial restriction to `Q₁`, it is supported
on `Q₂` and equals its restriction to `Q₂`. -/
theorem eq_restrictOp_right_of_restrictOp_left_eq_one {Q₁ Q₂ : Finset ι} {P : PauliOp ι}
    (hP : P ∈ zTypeOn (Q₁ ∪ Q₂)) (h1 : restrictOp Q₁ P = 1) :
    P ∈ zTypeOn Q₂ ∧ restrictOp Q₂ P = P := by
  have hsub : P.support ⊆ Q₂ := by
    intro q hq
    rcases Finset.mem_union.mp (hP.2 hq) with hq1 | hq2
    · exfalso
      have hmem : q ∈ (restrictOp Q₁ P).support := by
        rw [support_restrictOp]; exact Finset.mem_inter.mpr ⟨hq, hq1⟩
      rw [h1] at hmem
      simp at hmem
    · exact hq2
  have hP2 : P ∈ zTypeOn Q₂ := ⟨hP.1, hsub⟩
  exact ⟨hP2, restrictOp_eq_self_of_mem_zTypeOn hP2⟩

/-- Symmetric version: trivial restriction to `Q₂` implies support on `Q₁`. -/
theorem eq_restrictOp_left_of_restrictOp_right_eq_one {Q₁ Q₂ : Finset ι} {P : PauliOp ι}
    (hP : P ∈ zTypeOn (Q₁ ∪ Q₂)) (h2 : restrictOp Q₂ P = 1) :
    P ∈ zTypeOn Q₁ ∧ restrictOp Q₁ P = P := by
  rw [Finset.union_comm] at hP
  exact eq_restrictOp_right_of_restrictOp_left_eq_one hP h2

/-- Left restriction of a welded product `h₁ * h₂ * restrictOp (Q₁ ∩ Q₂) h₁` equals `h₁`. -/
theorem restrictOp_left_weld_mul {Q₁ Q₂ : Finset ι} {h₁ h₂ : PauliOp ι}
    (hh₁ : h₁ ∈ zTypeOn Q₁) (hh₂ : h₂ ∈ zTypeOn Q₂)
    (heq : restrictOp (Q₁ ∩ Q₂) h₁ = restrictOp (Q₁ ∩ Q₂) h₂) :
    restrictOp Q₁ (h₁ * h₂ * restrictOp (Q₁ ∩ Q₂) h₁) = h₁ := by
  have h12z : restrictOp (Q₁ ∩ Q₂) h₁ ∈ zTypeSubgroup ι :=
    restrictOp_mem_zTypeSubgroup hh₁.1
  rw [restrictOp_mul_of_zType Q₁ ((zTypeSubgroup ι).mul_mem hh₁.1 hh₂.1) h12z,
    restrictOp_mul_of_zType Q₁ hh₁.1 hh₂.1, restrictOp_eq_self_of_mem_zTypeOn hh₁]
  have hr2 : restrictOp Q₁ h₂ = restrictOp (Q₁ ∩ Q₂) h₂ := by
    conv_lhs => rw [← restrictOp_eq_self_of_mem_zTypeOn hh₂]
    exact restrictOp_restrictOp Q₁ Q₂ h₂
  have hr12 : restrictOp Q₁ (restrictOp (Q₁ ∩ Q₂) h₁) = restrictOp (Q₁ ∩ Q₂) h₁ := by
    rw [restrictOp_restrictOp, Finset.inter_eq_right.mpr Finset.inter_subset_left]
  rw [hr2, ← heq, hr12, mul_assoc, mul_self_of_mem_zTypeSubgroup h12z, mul_one]

/-- Right restriction of a welded product `h₁ * h₂ * restrictOp (Q₁ ∩ Q₂) h₁` equals `h₂`. -/
theorem restrictOp_right_weld_mul {Q₁ Q₂ : Finset ι} {h₁ h₂ : PauliOp ι}
    (hh₁ : h₁ ∈ zTypeOn Q₁) (hh₂ : h₂ ∈ zTypeOn Q₂) :
    restrictOp Q₂ (h₁ * h₂ * restrictOp (Q₁ ∩ Q₂) h₁) = h₂ := by
  have h12z : restrictOp (Q₁ ∩ Q₂) h₁ ∈ zTypeSubgroup ι :=
    restrictOp_mem_zTypeSubgroup hh₁.1
  rw [restrictOp_mul_of_zType Q₂ ((zTypeSubgroup ι).mul_mem hh₁.1 hh₂.1) h12z,
    restrictOp_mul_of_zType Q₂ hh₁.1 hh₂.1, restrictOp_eq_self_of_mem_zTypeOn hh₂]
  have hr1 : restrictOp Q₂ h₁ = restrictOp (Q₁ ∩ Q₂) h₁ := by
    conv_lhs => rw [← restrictOp_eq_self_of_mem_zTypeOn hh₁]
    rw [restrictOp_restrictOp, Finset.inter_comm]
  have hr12 : restrictOp Q₂ (restrictOp (Q₁ ∩ Q₂) h₁) = restrictOp (Q₁ ∩ Q₂) h₁ := by
    rw [restrictOp_restrictOp, Finset.inter_eq_right.mpr Finset.inter_subset_right]
  rw [hr1, hr12, (commute_of_mem_zTypeSubgroup h12z hh₂.1).eq, mul_assoc,
    mul_self_of_mem_zTypeSubgroup h12z, mul_one]

/-- Support of a welded product `h₁ * h₂ * restrictOp (Q₁ ∩ Q₂) h₁` is `h₁.support ∪ h₂.support`.
-/
theorem support_weld_mul {Q₁ Q₂ : Finset ι} {h₁ h₂ : PauliOp ι}
    (hh₁ : h₁ ∈ zTypeOn Q₁) (hh₂ : h₂ ∈ zTypeOn Q₂)
    (heq : restrictOp (Q₁ ∩ Q₂) h₁ = restrictOp (Q₁ ∩ Q₂) h₂) :
    (h₁ * h₂ * restrictOp (Q₁ ∩ Q₂) h₁).support = h₁.support ∪ h₂.support := by
  ext q
  simp only [PauliOp.mem_support_iff, PauliOp.xVec_mul, PauliOp.zVec_mul, Pi.add_apply,
    hh₁.1.2, hh₂.1.2, xVec_restrictOp, zVec_restrictOp, Pi.zero_apply, add_zero,
    Finset.mem_union]
  by_cases hq12 : q ∈ Q₁ ∩ Q₂
  · have hz_eq : h₁.zVec q = h₂.zVec q := by
      have h := congrFun (congrArg PauliOp.zVec heq) q
      simpa [hq12] using h
    simp [hq12, hz_eq, zmod2_add_self]
  · simp only [hq12, ↓reduceIte, add_zero]
    by_cases hq1 : q ∈ Q₁
    · have hq2 : q ∉ Q₂ := fun h2 ↦ hq12 (Finset.mem_inter.mpr ⟨hq1, h2⟩)
      have hz2 : h₂.zVec q = 0 := by
        by_contra hne
        exact hq2 (hh₂.2 (PauliOp.mem_support_iff.mpr (.inr hne)))
      simp [hz2]
    · have hz1 : h₁.zVec q = 0 := by
        by_contra hne
        exact hq1 (hh₁.2 (PauliOp.mem_support_iff.mpr (.inr hne)))
      simp [hz1]

/-- A welded product of `h₁ ∈ zTypeOn Q₁` and `h₂ ∈ zTypeOn Q₂` lies in `zTypeOn (Q₁ ∪ Q₂)`. -/
theorem weld_mul_mem_zTypeOn {Q₁ Q₂ : Finset ι} {h₁ h₂ : PauliOp ι}
    (hh₁ : h₁ ∈ zTypeOn Q₁) (hh₂ : h₂ ∈ zTypeOn Q₂)
    (heq : restrictOp (Q₁ ∩ Q₂) h₁ = restrictOp (Q₁ ∩ Q₂) h₂) :
    h₁ * h₂ * restrictOp (Q₁ ∩ Q₂) h₁ ∈ zTypeOn (Q₁ ∪ Q₂) :=
  ⟨(zTypeSubgroup ι).mul_mem ((zTypeSubgroup ι).mul_mem hh₁.1 hh₂.1)
      (restrictOp_mem_zTypeSubgroup hh₁.1),
    by rw [support_weld_mul hh₁ hh₂ heq]; exact Finset.union_subset_union hh₁.2 hh₂.2⟩

end CodeSubgroups

/-! ### 3. Welded CSS Stabilizer Code and Observations 1 & 2 -/

section WeldedCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The welded $Z$-stabilizer subgroup
$S_3^Z = \{h \in \langle Z_q : q \in Q_1 \cup Q_2 \rangle : \theta_1(h) \in S_1^Z, \theta_2(h) \in
S_2^Z\}$ (`main.tex:242`). -/
def weldedZStabilizers (C₁ C₂ : StabilizerCode ι) (Q₁ Q₂ : Finset ι) : Subgroup (PauliOp ι) where
  carrier := {h | h ∈ zTypeOn (Q₁ ∪ Q₂) ∧
    restrictOp Q₁ h ∈ zStabilizers C₁ ∧ restrictOp Q₂ h ∈ zStabilizers C₂}
  mul_mem' := by
    rintro a b ⟨ha, ha1, ha2⟩ ⟨hb, hb1, hb2⟩
    refine ⟨(zTypeOn (Q₁ ∪ Q₂)).mul_mem ha hb, ?_, ?_⟩
    · rw [restrictOp_mul_of_zType Q₁ ha.1 hb.1]; exact (zStabilizers C₁).mul_mem ha1 hb1
    · rw [restrictOp_mul_of_zType Q₂ ha.1 hb.1]; exact (zStabilizers C₂).mul_mem ha2 hb2
  one_mem' := ⟨(zTypeOn (Q₁ ∪ Q₂)).one_mem,
    by rw [restrictOp_one]; exact (zStabilizers C₁).one_mem,
    by rw [restrictOp_one]; exact (zStabilizers C₂).one_mem⟩
  inv_mem' := by
    rintro a ⟨ha, ha1, ha2⟩
    rw [inv_eq_self_of_mem_zTypeSubgroup ha.1]
    exact ⟨ha, ha1, ha2⟩

/-- Membership in `weldedZStabilizers`. -/
theorem mem_weldedZStabilizers_iff {C₁ C₂ : StabilizerCode ι} {Q₁ Q₂ : Finset ι} {h : PauliOp ι} :
    h ∈ weldedZStabilizers C₁ C₂ Q₁ Q₂ ↔
      h ∈ zTypeOn (Q₁ ∪ Q₂) ∧
        restrictOp Q₁ h ∈ zStabilizers C₁ ∧ restrictOp Q₂ h ∈ zStabilizers C₂ :=
  Iff.rfl

/-- The welded $X$-stabilizer subgroup $S_3^X = \langle S_1^X \cup S_2^X \rangle$
(`main.tex:239`). -/
def weldedXStabilizers (C₁ C₂ : StabilizerCode ι) : Subgroup (PauliOp ι) :=
  Subgroup.closure ((xStabilizers C₁ : Set (PauliOp ι)) ∪ xStabilizers C₂)

theorem weldedXStabilizers_eq (C₁ C₂ : StabilizerCode ι) :
    weldedXStabilizers C₁ C₂ = xStabilizers C₁ ⊔ xStabilizers C₂ := by
  rw [weldedXStabilizers, Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq]

/-- Every element of `weldedXStabilizers C₁ C₂` is pure $X$-type. -/
theorem weldedXStabilizers_le_xType (C₁ C₂ : StabilizerCode ι) :
    weldedXStabilizers C₁ C₂ ≤ xTypeSubgroup ι :=
  (Subgroup.closure_le _).mpr (Set.union_subset (fun _ h ↦ h.2) (fun _ h ↦ h.2))

/-- Every $X$-stabilizer of `C₁` or `C₂` commutes with every element of `weldedZStabilizers`. -/
theorem commute_weldedX_weldedZ {C₁ C₂ : StabilizerCode ι} {Q₁ Q₂ : Finset ι}
    (hQ₁ : ∀ x ∈ xStabilizers C₁, x.support ⊆ Q₁)
    (hQ₂ : ∀ x ∈ xStabilizers C₂, x.support ⊆ Q₂)
    {x z : PauliOp ι} (hx : x ∈ weldedXStabilizers C₁ C₂)
    (hz : z ∈ weldedZStabilizers C₁ C₂ Q₁ Q₂) : Commute x z := by
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with hx1 | hx2
    · rw [← commute_restrictOp_iff (hQ₁ y hx1)]
      exact C₁.comm_stabilizer hx1.1 hz.2.1.1
    · rw [← commute_restrictOp_iff (hQ₂ y hx2)]
      exact C₂.comm_stabilizer hx2.1 hz.2.2.1
  | one => exact Commute.one_left z
  | mul _ _ _ _ ha hb => exact ha.mul_left hb
  | inv _ _ ha => exact ha.inv_left

private def weldedProductSubgroup (C₁ C₂ : StabilizerCode ι) (Q₁ Q₂ : Finset ι)
    (hQ₁ : ∀ x ∈ xStabilizers C₁, x.support ⊆ Q₁)
    (hQ₂ : ∀ x ∈ xStabilizers C₂, x.support ⊆ Q₂) : Subgroup (PauliOp ι) where
  carrier := {P | P.phase = 0 ∧
    PauliOp.pauliX P.xVec ∈ weldedXStabilizers C₁ C₂ ∧
    PauliOp.pauliZ P.zVec ∈ weldedZStabilizers C₁ C₂ Q₁ Q₂}
  mul_mem' := by
    rintro P Q ⟨hPp, hPx, hPz⟩ ⟨hQp, hQx, hQz⟩
    have hcomm : Commute (PauliOp.pauliX Q.xVec) (PauliOp.pauliZ P.zVec) :=
      commute_weldedX_weldedZ hQ₁ hQ₂ hQx hPz
    have hdot : (∑ q : ι, P.zVec q * Q.xVec q) = 0 := by
      rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def] at hcomm
      simpa [PauliOp.symplecticVec_apply, mul_comm] using hcomm
    refine ⟨by simp [PauliOp.phase_mul, hPp, hQp, hdot], ?_, ?_⟩
    · rw [PauliOp.xVec_mul, ← PauliOp.pauliX_mul_pauliX]
      exact (weldedXStabilizers C₁ C₂).mul_mem hPx hQx
    · rw [PauliOp.zVec_mul, ← PauliOp.pauliZ_mul_pauliZ]
      exact (weldedZStabilizers C₁ C₂ Q₁ Q₂).mul_mem hPz hQz
  one_mem' := ⟨PauliOp.phase_one,
    by rw [PauliOp.xVec_one, PauliOp.pauliX_zero]; exact (weldedXStabilizers C₁ C₂).one_mem,
    by rw [PauliOp.zVec_one, PauliOp.pauliZ_zero]; exact (weldedZStabilizers C₁ C₂ Q₁ Q₂).one_mem⟩
  inv_mem' := by
    rintro P ⟨hPp, hPx, hPz⟩
    have hcomm : Commute (PauliOp.pauliX P.xVec) (PauliOp.pauliZ P.zVec) :=
      commute_weldedX_weldedZ hQ₁ hQ₂ hPx hPz
    have hdot : (∑ q : ι, P.zVec q * P.xVec q) = 0 := by
      rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def] at hcomm
      simpa [PauliOp.symplecticVec_apply, mul_comm] using hcomm
    exact ⟨by simp [PauliOp.phase_inv, hPp, hdot], hPx, hPz⟩

/-- The welded stabilizer code $S_3 = \langle H_3^X \cup S_3^Z \rangle$ of two CSS codes
`C₁` on `Q₁` and `C₂` on `Q₂` (`main.tex:236-245`). -/
def weldedStabilizerCode (C₁ C₂ : StabilizerCode ι) (Q₁ Q₂ : Finset ι)
    (hQ₁ : ∀ x ∈ xStabilizers C₁, x.support ⊆ Q₁)
    (hQ₂ : ∀ x ∈ xStabilizers C₂, x.support ⊆ Q₂) : StabilizerCode ι where
  stabilizer :=
    Subgroup.closure
      ((weldedXStabilizers C₁ C₂ : Set (PauliOp ι)) ∪ weldedZStabilizers C₁ C₂ Q₁ Q₂)
  comm_stabilizer := by
    have hgen : ∀ P ∈ (weldedXStabilizers C₁ C₂ : Set (PauliOp ι)) ∪ weldedZStabilizers C₁ C₂ Q₁ Q₂,
        ∀ Q ∈ (weldedXStabilizers C₁ C₂ : Set (PauliOp ι)) ∪ weldedZStabilizers C₁ C₂ Q₁ Q₂,
          Commute P Q := by
      rintro P (hPx | hPz) Q (hQx | hQz)
      · exact commute_of_mem_xTypeSubgroup (weldedXStabilizers_le_xType C₁ C₂ hPx)
          (weldedXStabilizers_le_xType C₁ C₂ hQx)
      · exact commute_weldedX_weldedZ hQ₁ hQ₂ hPx hQz
      · exact (commute_weldedX_weldedZ hQ₁ hQ₂ hQx hPz).symm
      · exact commute_of_mem_zTypeSubgroup hPz.1.1 hQz.1.1
    intro P Q hP hQ
    induction hP using Subgroup.closure_induction with
    | mem a ha =>
      induction hQ using Subgroup.closure_induction with
      | mem b hb => exact hgen a ha b hb
      | one => exact Commute.one_right a
      | mul _ _ _ _ hb hc => exact hb.mul_right hc
      | inv _ _ hb => exact hb.inv_right
    | one => exact Commute.one_left Q
    | mul _ _ _ _ ha hb => exact ha.mul_left hb
    | inv _ _ ha => exact ha.inv_left
  negOne_notMem := by
    have hle : Subgroup.closure
        ((weldedXStabilizers C₁ C₂ : Set (PauliOp ι)) ∪ weldedZStabilizers C₁ C₂ Q₁ Q₂) ≤
        weldedProductSubgroup C₁ C₂ Q₁ Q₂ hQ₁ hQ₂ := by
      refine (Subgroup.closure_le _).mpr ?_
      rintro P (hPx | hPz)
      · have hx := weldedXStabilizers_le_xType C₁ C₂ hPx
        refine ⟨hx.1, ?_, ?_⟩
        · rwa [← eq_pauliX_of_mem_xTypeSubgroup hx]
        · rw [hx.2, PauliOp.pauliZ_zero]; exact (weldedZStabilizers C₁ C₂ Q₁ Q₂).one_mem
      · refine ⟨hPz.1.1.1, ?_, ?_⟩
        · rw [hPz.1.1.2, PauliOp.pauliX_zero]; exact (weldedXStabilizers C₁ C₂).one_mem
        · rwa [← eq_pauliZ_of_mem_zTypeSubgroup hPz.1.1]
    intro hneg
    have hph : (PauliOp.negOne : PauliOp ι).phase = 0 := (hle hneg).1
    rw [PauliOp.phase_negOne] at hph
    exact absurd hph (by decide)

/-- Every element of `weldedStabilizerCode` factors as a product of an element of
`weldedXStabilizers` and an element of `weldedZStabilizers`. -/
theorem mem_weldedStabilizerCode_iff {C₁ C₂ : StabilizerCode ι} {Q₁ Q₂ : Finset ι}
    (hQ₁ : ∀ x ∈ xStabilizers C₁, x.support ⊆ Q₁)
    (hQ₂ : ∀ x ∈ xStabilizers C₂, x.support ⊆ Q₂) {P : PauliOp ι} :
    P ∈ (weldedStabilizerCode C₁ C₂ Q₁ Q₂ hQ₁ hQ₂).stabilizer ↔
      P.phase = 0 ∧
        PauliOp.pauliX P.xVec ∈ weldedXStabilizers C₁ C₂ ∧
        PauliOp.pauliZ P.zVec ∈ weldedZStabilizers C₁ C₂ Q₁ Q₂ := by
  constructor
  · intro hP
    have hle : (weldedStabilizerCode C₁ C₂ Q₁ Q₂ hQ₁ hQ₂).stabilizer ≤
        weldedProductSubgroup C₁ C₂ Q₁ Q₂ hQ₁ hQ₂ := by
      refine (Subgroup.closure_le _).mpr ?_
      rintro R (hRx | hRz)
      · have hx := weldedXStabilizers_le_xType C₁ C₂ hRx
        exact ⟨hx.1, (eq_pauliX_of_mem_xTypeSubgroup hx) ▸ hRx,
          by rw [hx.2, PauliOp.pauliZ_zero]; exact (weldedZStabilizers C₁ C₂ Q₁ Q₂).one_mem⟩
      · exact ⟨hRz.1.1.1,
          by rw [hRz.1.1.2, PauliOp.pauliX_zero]; exact (weldedXStabilizers C₁ C₂).one_mem,
          (eq_pauliZ_of_mem_zTypeSubgroup hRz.1.1) ▸ hRz⟩
    exact hle hP
  · rintro ⟨hPp, hPx, hPz⟩
    have hmul : P = PauliOp.pauliX P.xVec * PauliOp.pauliZ P.zVec := by ext <;> simp [hPp]
    rw [hmul]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (.inl hPx))
      (Subgroup.subset_closure (.inr hPz))

/-- The $X$-stabilizer subgroup of `weldedStabilizerCode` is `weldedXStabilizers C₁ C₂`. -/
theorem xStabilizers_weldedStabilizerCode {C₁ C₂ : StabilizerCode ι} {Q₁ Q₂ : Finset ι}
    (hQ₁ : ∀ x ∈ xStabilizers C₁, x.support ⊆ Q₁)
    (hQ₂ : ∀ x ∈ xStabilizers C₂, x.support ⊆ Q₂) :
    xStabilizers (weldedStabilizerCode C₁ C₂ Q₁ Q₂ hQ₁ hQ₂) = weldedXStabilizers C₁ C₂ := by
  ext P
  simp only [xStabilizers, Subgroup.mem_inf, mem_weldedStabilizerCode_iff, mem_xTypeSubgroup_iff]
  constructor
  · rintro ⟨⟨hPp, hPx, _⟩, _, hPz⟩
    have heq : PauliOp.pauliX P.xVec = P := (eq_pauliX_of_mem_xTypeSubgroup ⟨hPp, hPz⟩).symm
    rwa [← heq]
  · intro hP
    have hx := weldedXStabilizers_le_xType C₁ C₂ hP
    refine ⟨⟨hx.1, (eq_pauliX_of_mem_xTypeSubgroup hx) ▸ hP, ?_⟩, hx⟩
    rw [hx.2, PauliOp.pauliZ_zero]; exact (weldedZStabilizers C₁ C₂ Q₁ Q₂).one_mem

/-- The $Z$-stabilizer subgroup of `weldedStabilizerCode` is `weldedZStabilizers C₁ C₂ Q₁ Q₂`. -/
theorem zStabilizers_weldedStabilizerCode {C₁ C₂ : StabilizerCode ι} {Q₁ Q₂ : Finset ι}
    (hQ₁ : ∀ x ∈ xStabilizers C₁, x.support ⊆ Q₁)
    (hQ₂ : ∀ x ∈ xStabilizers C₂, x.support ⊆ Q₂) :
    zStabilizers (weldedStabilizerCode C₁ C₂ Q₁ Q₂ hQ₁ hQ₂) = weldedZStabilizers C₁ C₂ Q₁ Q₂ := by
  ext P
  simp only [zStabilizers, Subgroup.mem_inf, mem_weldedStabilizerCode_iff, mem_zTypeSubgroup_iff]
  constructor
  · rintro ⟨⟨hPp, _, hPz⟩, _, hPx⟩
    have heq : PauliOp.pauliZ P.zVec = P := (eq_pauliZ_of_mem_zTypeSubgroup ⟨hPp, hPx⟩).symm
    rwa [← heq]
  · intro hP
    refine ⟨⟨hP.1.1.1, ?_, (eq_pauliZ_of_mem_zTypeSubgroup hP.1.1) ▸ hP⟩, hP.1.1⟩
    rw [hP.1.1.2, PauliOp.pauliX_zero]; exact (weldedXStabilizers C₁ C₂).one_mem

/-- The welded stabilizer code is of CSS type (`main.tex:236-245`). -/
theorem isCSSStabilizerCode_weldedStabilizerCode {C₁ C₂ : StabilizerCode ι} {Q₁ Q₂ : Finset ι}
    (hQ₁ : ∀ x ∈ xStabilizers C₁, x.support ⊆ Q₁)
    (hQ₂ : ∀ x ∈ xStabilizers C₂, x.support ⊆ Q₂) :
    IsCSSStabilizerCode (weldedStabilizerCode C₁ C₂ Q₁ Q₂ hQ₁ hQ₂) := by
  rw [IsCSSStabilizerCode, xStabilizers_weldedStabilizerCode, zStabilizers_weldedStabilizerCode]
  rfl

/-- For a CSS code, a $Z$-type operator lies in `zNormalizer C` iff it commutes with all
$X$-stabilizers of `C`. -/
theorem mem_zNormalizer_iff_commute_xStabilizers {C : StabilizerCode ι}
    (hCSS : IsCSSStabilizerCode C) {h : PauliOp ι} (hh : h ∈ zTypeSubgroup ι) :
    h ∈ zNormalizer C ↔ ∀ x ∈ xStabilizers C, Commute x h := by
  constructor
  · intro hm x hx
    have hcent : h ∈ Subgroup.centralizer (C.stabilizer : Set (PauliOp ι)) := by
      rw [← StabilizerCode.centralizer_def]; exact hm.1
    exact Subgroup.mem_centralizer_iff.mp hcent x hx.1
  · intro hcomm
    refine ⟨?_, hh⟩
    change h ∈ C.centralizer
    rw [StabilizerCode.centralizer_def, Subgroup.mem_centralizer_iff]
    intro g hg
    rw [hCSS] at hg
    induction hg using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with hgx | hgz
      · exact (hcomm y hgx).eq
      · exact (commute_of_mem_zTypeSubgroup hgz.2 hh).eq
    | one => simp
    | mul _ _ _ _ ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
    | inv a _ ha =>
      have hc : Commute a h := ha
      exact hc.inv_left.eq

/-- **Observation 1 (`main.tex:228-233`)**: If $h \in N_3^Z$ (a $Z$-type operator commuting with
all stabilizers of the welded code $S_3$), then $\theta_1(h) \in N_1^Z$ and $\theta_2(h) \in
N_2^Z$ (supported on $Q_1$ and $Q_2$ respectively). -/
theorem restrictOp_mem_zNormalizer_of_welded {C₁ C₂ : StabilizerCode ι} {Q₁ Q₂ : Finset ι}
    (hCSS₁ : IsCSSStabilizerCode C₁) (hCSS₂ : IsCSSStabilizerCode C₂)
    (hQ₁ : ∀ x ∈ xStabilizers C₁, x.support ⊆ Q₁)
    (hQ₂ : ∀ x ∈ xStabilizers C₂, x.support ⊆ Q₂)
    {h : PauliOp ι} (hh : h ∈ zNormalizer (weldedStabilizerCode C₁ C₂ Q₁ Q₂ hQ₁ hQ₂)) :
    restrictOp Q₁ h ∈ zNormalizerOn C₁ Q₁ ∧ restrictOp Q₂ h ∈ zNormalizerOn C₂ Q₂ := by
  have h1z : restrictOp Q₁ h ∈ zTypeOn Q₁ := restrictOp_mem_zTypeOn hh.2
  have h2z : restrictOp Q₂ h ∈ zTypeOn Q₂ := restrictOp_mem_zTypeOn hh.2
  have hcent : h ∈ Subgroup.centralizer
      ((weldedStabilizerCode C₁ C₂ Q₁ Q₂ hQ₁ hQ₂).stabilizer : Set (PauliOp ι)) := by
    rw [← StabilizerCode.centralizer_def]; exact hh.1
  refine ⟨⟨(mem_zNormalizer_iff_commute_xStabilizers hCSS₁ h1z.1).mpr fun x hx ↦ ?_, h1z⟩,
    ⟨(mem_zNormalizer_iff_commute_xStabilizers hCSS₂ h2z.1).mpr fun x hx ↦ ?_, h2z⟩⟩
  · rw [commute_restrictOp_iff (hQ₁ x hx)]
    have hx3 : x ∈ (weldedStabilizerCode C₁ C₂ Q₁ Q₂ hQ₁ hQ₂).stabilizer :=
      Subgroup.subset_closure (.inl (Subgroup.subset_closure (.inl hx)))
    exact Subgroup.mem_centralizer_iff.mp hcent x hx3
  · rw [commute_restrictOp_iff (hQ₂ x hx)]
    have hx3 : x ∈ (weldedStabilizerCode C₁ C₂ Q₁ Q₂ hQ₁ hQ₂).stabilizer :=
      Subgroup.subset_closure (.inl (Subgroup.subset_closure (.inr hx)))
    exact Subgroup.mem_centralizer_iff.mp hcent x hx3

/-- Converse characterization of `zNormalizerOn` for the welded code: $h \in N_3^Z(Q_1 \cup Q_2)$
iff $h$ is $Z$-type on $Q_1 \cup Q_2$ and $\theta_1(h) \in N_1^Z(Q_1)$,
$\theta_2(h) \in N_2^Z(Q_2)$. -/
theorem mem_zNormalizerOn_welded_iff {C₁ C₂ : StabilizerCode ι} {Q₁ Q₂ : Finset ι}
    (hCSS₁ : IsCSSStabilizerCode C₁) (hCSS₂ : IsCSSStabilizerCode C₂)
    (hQ₁ : ∀ x ∈ xStabilizers C₁, x.support ⊆ Q₁)
    (hQ₂ : ∀ x ∈ xStabilizers C₂, x.support ⊆ Q₂) {h : PauliOp ι} :
    h ∈ zNormalizerOn (weldedStabilizerCode C₁ C₂ Q₁ Q₂ hQ₁ hQ₂) (Q₁ ∪ Q₂) ↔
      h ∈ zTypeOn (Q₁ ∪ Q₂) ∧
        restrictOp Q₁ h ∈ zNormalizerOn C₁ Q₁ ∧ restrictOp Q₂ h ∈ zNormalizerOn C₂ Q₂ := by
  constructor
  · intro hh
    exact ⟨hh.2, restrictOp_mem_zNormalizer_of_welded hCSS₁ hCSS₂ hQ₁ hQ₂ hh.1⟩
  · rintro ⟨hht, h1, h2⟩
    refine ⟨?_, hht⟩
    change h ∈ zNormalizer (weldedStabilizerCode C₁ C₂ Q₁ Q₂ hQ₁ hQ₂)
    rw [mem_zNormalizer_iff_commute_xStabilizers (isCSSStabilizerCode_weldedStabilizerCode hQ₁ hQ₂)
      hht.1, xStabilizers_weldedStabilizerCode]
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with hx1 | hx2
      · rw [← commute_restrictOp_iff (hQ₁ y hx1)]
        have hc1 : restrictOp Q₁ h ∈ Subgroup.centralizer (C₁.stabilizer : Set (PauliOp ι)) := by
          rw [← StabilizerCode.centralizer_def]; exact h1.1.1
        exact Subgroup.mem_centralizer_iff.mp hc1 y hx1.1
      · rw [← commute_restrictOp_iff (hQ₂ y hx2)]
        have hc2 : restrictOp Q₂ h ∈ Subgroup.centralizer (C₂.stabilizer : Set (PauliOp ι)) := by
          rw [← StabilizerCode.centralizer_def]; exact h2.1.1
        exact Subgroup.mem_centralizer_iff.mp hc2 y hx2.1
    | one => exact Commute.one_left h
    | mul _ _ _ _ ha hb => exact ha.mul_left hb
    | inv _ _ ha => exact ha.inv_left

/-- **Observation 2 (`main.tex:249-254`)**: If $l \in N_3^Z(Q_1 \cup Q_2) \setminus S_3^Z$ is a
nontrivial $Z$-type logical operator of the welded code, then either
$\theta_1(l) \in N_1^Z(Q_1) \setminus S_1^Z$ or $\theta_2(l) \in N_2^Z(Q_2) \setminus S_2^Z$
(or both). -/
theorem restrictOp_nontrivial_of_welded_nontrivial {C₁ C₂ : StabilizerCode ι} {Q₁ Q₂ : Finset ι}
    (hCSS₁ : IsCSSStabilizerCode C₁) (hCSS₂ : IsCSSStabilizerCode C₂)
    (hQ₁ : ∀ x ∈ xStabilizers C₁, x.support ⊆ Q₁)
    (hQ₂ : ∀ x ∈ xStabilizers C₂, x.support ⊆ Q₂)
    {l : PauliOp ι}
    (hlN : l ∈ zNormalizerOn (weldedStabilizerCode C₁ C₂ Q₁ Q₂ hQ₁ hQ₂) (Q₁ ∪ Q₂))
    (hlS : l ∉ zStabilizers (weldedStabilizerCode C₁ C₂ Q₁ Q₂ hQ₁ hQ₂)) :
    (restrictOp Q₁ l ∈ zNormalizerOn C₁ Q₁ ∧ restrictOp Q₁ l ∉ zStabilizers C₁) ∨
      (restrictOp Q₂ l ∈ zNormalizerOn C₂ Q₂ ∧ restrictOp Q₂ l ∉ zStabilizers C₂) := by
  have ⟨h1, h2⟩ := restrictOp_mem_zNormalizer_of_welded hCSS₁ hCSS₂ hQ₁ hQ₂ hlN.1
  by_cases hs1 : restrictOp Q₁ l ∈ zStabilizers C₁
  · right
    refine ⟨h2, fun hs2 ↦ hlS ?_⟩
    rw [zStabilizers_weldedStabilizerCode]
    exact ⟨hlN.2, hs1, hs2⟩
  · exact .inl ⟨h1, hs1⟩

end WeldedCode

end Papers.arxiv_1406_4227
