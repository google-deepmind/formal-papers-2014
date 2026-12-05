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

public import Papers.arxiv_1406_4227.Welding

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Formalization-Note Counterexamples and Joint Non-Vacuity Witness for Appendix Welding

This module provides compiling standard-Lean-axioms counterexamples witnessing the three
formalization notes for the Appendix of `arXiv:1406.4227` (`main.tex:262-322`), together with
a concrete non-degenerate joint non-vacuity witness for Theorem `\label{weldingtheorem}` and
Corollary `\label{distance}`.

## Main results

* `Papers.«arxiv-1406.4227».counterexample_literal_indepOnWeld`:
  8-qubit CSS codes showing literal Definition 15 (`LiteralIndepOnWeld`) is insufficient for
  Lemma `\label{gen1}` and Theorem `\label{weldingtheorem}`.
* `Papers.«arxiv-1406.4227».counterexample_missing_identity_in_gen`:
  3-qubit CSS codes showing `literalWeldedGen` omits bulk stabilizers when `1 ∉ H₁Z, H₂Z`.
* `Papers.«arxiv-1406.4227».counterexample_literal_weldedGen_locality`:
  3-qubit metric example showing `literalWeldedGen` includes disconnected bulk pairs violating
  Corollary `\label{distance}`.
* `Papers.«arxiv-1406.4227».witness_welding_theorem_nonvacuous`:
  non-degenerate 5-qubit welded CSS code (`k₁ = k₂ = k₃ = 1`) jointly inhabiting all hypotheses
  of Theorem `\label{weldingtheorem}` and Corollary `\label{distance}`.
-/

public section

noncomputable section

open Finset InformationTheory.Coding

namespace Papers.arxiv_1406_4227

private def singleZ {n : ℕ} (q : Fin n) : PauliOp (Fin n) :=
  PauliOp.pauliZ (Pi.single q 1)

/-- Helper: every `zStabilizers` element of `css.toStabilizerCode` lies in the subgroup generated
by the rows of `css.hZ`. -/
private lemma zStabilizers_cssCode_eq_closure_rows {rowX rowZ ι : Type*}
    [Fintype rowX] [Fintype rowZ] [Fintype ι] [DecidableEq ι]
    (css : CSSCode rowX rowZ ι) :
    Subgroup.closure (Set.range fun j : rowZ ↦ PauliOp.pauliZ (css.hZ j)) =
      zStabilizers css.toStabilizerCode := by
  classical
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ?_
  · rintro _ ⟨j, rfl⟩
    exact mem_zStabilizers_iff.mpr ⟨css.mem_stabilizer_toStabilizerCode_iff.mpr
      ⟨PauliOp.phase_pauliZ _, by simp, by
        rw [PauliOp.zVec_pauliZ]; exact css.hZ.row_mem_generatedBy j⟩,
      pauliZ_mem_zTypeSubgroup _⟩
  · intro P hPmem
    obtain ⟨hP, hPz⟩ := mem_zStabilizers_iff.mp hPmem
    have hP' : P ∈ css.toStabilizerCode.stabilizer := hP
    rw [css.mem_stabilizer_toStabilizerCode_iff] at hP'
    obtain ⟨c, hc⟩ := Matrix.mem_generatedBy_iff.mp hP'.2.2
    have hvec : P.zVec = ∑ j : rowZ, c j • css.hZ j := by
      rw [← hc]; ext q; simp [Matrix.vecMul, dotProduct]
    rw [eq_pauliZ_of_mem_zTypeSubgroup hPz, hvec]
    have hsum : ∀ s : Finset rowZ,
        PauliOp.pauliZ (∑ j ∈ s, c j • css.hZ j) ∈
          Subgroup.closure (Set.range fun j : rowZ ↦ PauliOp.pauliZ (css.hZ j)) := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, ← PauliOp.pauliZ_mul_pauliZ]
        refine Subgroup.mul_mem _ ?_ ih
        rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (c a) with h0 | h1
        · simp [h0]
        · rw [h1, one_smul]; exact Subgroup.subset_closure ⟨a, rfl⟩
    exact hsum Finset.univ

private abbrev cex1HX₁ : Matrix (Fin 2) (Fin 8) (ZMod 2) :=
  Matrix.of fun i q ↦ match i.val, q.val with
    | 0, 0 | 0, 2 | 0, 4 => 1
    | 1, 1 | 1, 3 | 1, 4 => 1
    | _, _ => 0

private abbrev cex1HZ₁ : Matrix (Fin 3) (Fin 8) (ZMod 2) :=
  Matrix.of fun j q ↦ match j.val, q.val with
    | 0, 0 | 0, 2 => 1
    | 1, 1 | 1, 3 => 1
    | 2, 0 | 2, 1 | 2, 4 => 1
    | _, _ => 0

private abbrev cex1HX₂ : Matrix (Fin 2) (Fin 8) (ZMod 2) :=
  Matrix.of fun i q ↦ match i.val, q.val with
    | 0, 0 | 0, 5 | 0, 7 => 1
    | 1, 1 | 1, 6 | 1, 7 => 1
    | _, _ => 0

private abbrev cex1HZ₂ : Matrix (Fin 3) (Fin 8) (ZMod 2) :=
  Matrix.of fun j q ↦ match j.val, q.val with
    | 0, 0 | 0, 5 => 1
    | 1, 1 | 1, 6 => 1
    | 2, 0 | 2, 1 | 2, 7 => 1
    | _, _ => 0

private def cex1Css₁ : CSSCode (Fin 2) (Fin 3) (Fin 8) :=
  { hX := cex1HX₁
    hZ := cex1HZ₁
    orth := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [cex1HX₁, cex1HZ₁, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          Fin.sum_univ_eight, Matrix.zero_apply] <;>
        decide }

private def cex1Css₂ : CSSCode (Fin 2) (Fin 3) (Fin 8) :=
  { hX := cex1HX₂
    hZ := cex1HZ₂
    orth := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [cex1HX₂, cex1HZ₂, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          Fin.sum_univ_eight, Matrix.zero_apply] <;>
        decide }

private lemma cex1Css₁_hX : cex1Css₁.hX = cex1HX₁ := rfl
private lemma cex1Css₁_hZ : cex1Css₁.hZ = cex1HZ₁ := rfl
private lemma cex1Css₂_hX : cex1Css₂.hX = cex1HX₂ := rfl
private lemma cex1Css₂_hZ : cex1Css₂.hZ = cex1HZ₂ := rfl

private lemma cex1_hMin₁ : IsMinimalZLogicalGen cex1Css₁.toStabilizerCode {0, 1, 2, 3, 4} ∅ := by
  let Q₁ : Finset (Fin 8) := {0, 1, 2, 3, 4}
  let C₁ := cex1Css₁.toStabilizerCode
  rw [isMinimalZLogicalGen_iff]
  refine ⟨?_, by simp⟩
  rw [Set.empty_union, Subgroup.closure_eq]
  refine le_antisymm (fun P hP ↦ mem_zNormalizerOn_iff.mpr
    ⟨mem_zNormalizer_iff.mpr ⟨C₁.stabilizer_le_centralizer (mem_zStabilizers_iff.mp hP).1,
      (mem_zStabilizers_iff.mp hP).2⟩, ?_⟩) ?_
  · rw [← zStabilizers_cssCode_eq_closure_rows cex1Css₁] at hP
    refine ((Subgroup.closure_le _).mpr ?_) hP
    rintro _ ⟨j, rfl⟩
    refine mem_zTypeOn_iff.mpr ⟨pauliZ_mem_zTypeSubgroup _, fun q hq ↦ ?_⟩
    rw [cex1Css₁_hZ] at hq
    fin_cases j <;> fin_cases q <;> simp at hq ⊢
  · intro P hPmem
    obtain ⟨hPN, hPt⟩ := mem_zNormalizerOn_iff.mp hPmem
    obtain ⟨hPz, hPsupp⟩ := mem_zTypeOn_iff.mp hPt
    obtain ⟨hPph, hPx0⟩ := mem_zTypeSubgroup_iff.mp hPz
    have hcomm := (mem_zNormalizer_iff_commute_xStabilizers
      (isCSSStabilizerCode_toStabilizerCode cex1Css₁) hPz).mp hPN
    have h0 : P.zVec 0 + P.zVec 2 + P.zVec 4 = 0 := by
      have hc := hcomm (PauliOp.pauliX (cex1Css₁.hX 0))
        (mem_xStabilizers_iff.mpr ⟨cex1Css₁.mem_stabilizer_toStabilizerCode_iff.mpr
          ⟨PauliOp.phase_pauliX _, by
              rw [PauliOp.xVec_pauliX]; exact cex1Css₁.hX.row_mem_generatedBy 0,
            by simp⟩,
          pauliX_mem_xTypeSubgroup _⟩)
      rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def] at hc
      simpa [PauliOp.symplecticVec_apply, Fin.sum_univ_eight, cex1Css₁_hX, hPx0] using hc
    have h1 : P.zVec 1 + P.zVec 3 + P.zVec 4 = 0 := by
      have hc := hcomm (PauliOp.pauliX (cex1Css₁.hX 1))
        (mem_xStabilizers_iff.mpr ⟨cex1Css₁.mem_stabilizer_toStabilizerCode_iff.mpr
          ⟨PauliOp.phase_pauliX _, by
              rw [PauliOp.xVec_pauliX]; exact cex1Css₁.hX.row_mem_generatedBy 1,
            by simp⟩,
          pauliX_mem_xTypeSubgroup _⟩)
      rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def] at hc
      simpa [PauliOp.symplecticVec_apply, Fin.sum_univ_eight, cex1Css₁_hX, hPx0] using hc
    have h5 : P.zVec 5 = 0 := by
      by_contra hne; exact absurd (hPsupp (PauliOp.mem_support_iff.mpr (.inr hne))) (by decide)
    have h6 : P.zVec 6 = 0 := by
      by_contra hne; exact absurd (hPsupp (PauliOp.mem_support_iff.mpr (.inr hne))) (by decide)
    have h7 : P.zVec 7 = 0 := by
      by_contra hne; exact absurd (hPsupp (PauliOp.mem_support_iff.mpr (.inr hne))) (by decide)
    refine mem_zStabilizers_iff.mpr ⟨cex1Css₁.mem_stabilizer_toStabilizerCode_iff.mpr
      ⟨hPph, by rw [hPx0]; exact cex1Css₁.hX.generatedBy.zero_mem, ?_⟩, hPz⟩
    rw [Matrix.mem_generatedBy_iff]
    refine ⟨fun j ↦ match j.val with | 0 => P.zVec 2 | 1 => P.zVec 3 | _ => P.zVec 4, ?_⟩
    ext q
    have hz2 : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
    have h0' : P.zVec 0 = P.zVec 2 + P.zVec 4 := hz2 _ _ (by linear_combination h0)
    have h1' : P.zVec 1 = P.zVec 3 + P.zVec 4 := hz2 _ _ (by linear_combination h1)
    rw [cex1Css₁_hZ]
    fin_cases q
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, h0']
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, h1']
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    · simp [Matrix.vecMul, dotProduct, h5]
    · simp [Matrix.vecMul, dotProduct, h6]
    · simp [Matrix.vecMul, dotProduct, h7]

private lemma cex1_hMin₂ : IsMinimalZLogicalGen cex1Css₂.toStabilizerCode {0, 1, 5, 6, 7} ∅ := by
  let Q₂ : Finset (Fin 8) := {0, 1, 5, 6, 7}
  let C₂ := cex1Css₂.toStabilizerCode
  rw [isMinimalZLogicalGen_iff]
  refine ⟨?_, by simp⟩
  rw [Set.empty_union, Subgroup.closure_eq]
  refine le_antisymm (fun P hP ↦ mem_zNormalizerOn_iff.mpr
    ⟨mem_zNormalizer_iff.mpr ⟨C₂.stabilizer_le_centralizer (mem_zStabilizers_iff.mp hP).1,
      (mem_zStabilizers_iff.mp hP).2⟩, ?_⟩) ?_
  · rw [← zStabilizers_cssCode_eq_closure_rows cex1Css₂] at hP
    refine ((Subgroup.closure_le _).mpr ?_) hP
    rintro _ ⟨j, rfl⟩
    refine mem_zTypeOn_iff.mpr ⟨pauliZ_mem_zTypeSubgroup _, fun q hq ↦ ?_⟩
    rw [cex1Css₂_hZ] at hq
    fin_cases j <;> fin_cases q <;> simp at hq ⊢
  · intro P hPmem
    obtain ⟨hPN, hPt⟩ := mem_zNormalizerOn_iff.mp hPmem
    obtain ⟨hPz, hPsupp⟩ := mem_zTypeOn_iff.mp hPt
    obtain ⟨hPph, hPx0⟩ := mem_zTypeSubgroup_iff.mp hPz
    have hcomm := (mem_zNormalizer_iff_commute_xStabilizers
      (isCSSStabilizerCode_toStabilizerCode cex1Css₂) hPz).mp hPN
    have h0 : P.zVec 0 + P.zVec 5 + P.zVec 7 = 0 := by
      have hc := hcomm (PauliOp.pauliX (cex1Css₂.hX 0))
        (mem_xStabilizers_iff.mpr ⟨cex1Css₂.mem_stabilizer_toStabilizerCode_iff.mpr
          ⟨PauliOp.phase_pauliX _, by
              rw [PauliOp.xVec_pauliX]; exact cex1Css₂.hX.row_mem_generatedBy 0,
            by simp⟩,
          pauliX_mem_xTypeSubgroup _⟩)
      rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def] at hc
      simpa [PauliOp.symplecticVec_apply, Fin.sum_univ_eight, cex1Css₂_hX, hPx0] using hc
    have h1 : P.zVec 1 + P.zVec 6 + P.zVec 7 = 0 := by
      have hc := hcomm (PauliOp.pauliX (cex1Css₂.hX 1))
        (mem_xStabilizers_iff.mpr ⟨cex1Css₂.mem_stabilizer_toStabilizerCode_iff.mpr
          ⟨PauliOp.phase_pauliX _, by
              rw [PauliOp.xVec_pauliX]; exact cex1Css₂.hX.row_mem_generatedBy 1,
            by simp⟩,
          pauliX_mem_xTypeSubgroup _⟩)
      rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def] at hc
      simpa [PauliOp.symplecticVec_apply, Fin.sum_univ_eight, cex1Css₂_hX, hPx0] using hc
    have h2 : P.zVec 2 = 0 := by
      by_contra hne; exact absurd (hPsupp (PauliOp.mem_support_iff.mpr (.inr hne))) (by decide)
    have h3 : P.zVec 3 = 0 := by
      by_contra hne; exact absurd (hPsupp (PauliOp.mem_support_iff.mpr (.inr hne))) (by decide)
    have h4 : P.zVec 4 = 0 := by
      by_contra hne; exact absurd (hPsupp (PauliOp.mem_support_iff.mpr (.inr hne))) (by decide)
    refine mem_zStabilizers_iff.mpr ⟨cex1Css₂.mem_stabilizer_toStabilizerCode_iff.mpr
      ⟨hPph, by rw [hPx0]; exact cex1Css₂.hX.generatedBy.zero_mem, ?_⟩, hPz⟩
    rw [Matrix.mem_generatedBy_iff]
    refine ⟨fun j ↦ match j.val with | 0 => P.zVec 5 | 1 => P.zVec 6 | _ => P.zVec 7, ?_⟩
    ext q
    have hz2 : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
    have h0' : P.zVec 0 = P.zVec 5 + P.zVec 7 := hz2 _ _ (by linear_combination h0)
    have h1' : P.zVec 1 = P.zVec 6 + P.zVec 7 := hz2 _ _ (by linear_combination h1)
    rw [cex1Css₂_hZ]
    fin_cases q
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, h0']
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, h1']
    · simp [Matrix.vecMul, dotProduct, h2]
    · simp [Matrix.vecMul, dotProduct, h3]
    · simp [Matrix.vecMul, dotProduct, h4]
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]

/-- **Counterexample 1 (`## Formalization Notes`, `main.tex:262-264`)**:
Under the literal wording of Definition 15 ($\prod_{h \in Y} h \neq I$ rather than
$\theta_{12}(\prod_{h \in Y} h) \neq I$), there exist valid 8-qubit CSS stabilizer codes `C₁`, `C₂`
(with $1 \in H_1^Z, H_2^Z$, $L_1^Z = L_2^Z = \emptyset$, and `WellMatchedOn`) satisfying
`LiteralIndepOnWeld`, for which both `literalWeldedGen` and `localWeldedGen` fail to generate
$S_3^Z$. -/
theorem counterexample_literal_indepOnWeld :
    ∃ (C₁ C₂ : StabilizerCode (Fin 8)) (Q₁ Q₂ : Finset (Fin 8))
      (hQ₁ : ∀ x ∈ xStabilizers C₁, x.support ⊆ Q₁)
      (hQ₂ : ∀ x ∈ xStabilizers C₂, x.support ⊆ Q₂)
      (H₁Z H₂Z : Set (PauliOp (Fin 8))),
      IsCSSStabilizerCode C₁ ∧ IsCSSStabilizerCode C₂ ∧
      (∀ h ∈ H₁Z, h ∈ zTypeOn Q₁) ∧ (∀ h ∈ H₂Z, h ∈ zTypeOn Q₂) ∧
      Subgroup.closure H₁Z = zStabilizers C₁ ∧ Subgroup.closure H₂Z = zStabilizers C₂ ∧
      IsMinimalZLogicalGen C₁ Q₁ ∅ ∧ IsMinimalZLogicalGen C₂ Q₂ ∅ ∧
      WellMatchedOn (Q₁ ∩ Q₂) H₁Z H₂Z ∧
      LiteralIndepOnWeld (Q₁ ∩ Q₂) H₁Z ∧ LiteralIndepOnWeld (Q₁ ∩ Q₂) H₂Z ∧
      ∃ g ∈ zStabilizers (weldedStabilizerCode C₁ C₂ Q₁ Q₂ hQ₁ hQ₂),
        g ∉ Subgroup.closure (literalWeldedGen (Q₁ ∩ Q₂) H₁Z H₂Z) ∧
        g ∉ Subgroup.closure (localWeldedGen (Q₁ ∩ Q₂) H₁Z H₂Z) := by
  classical
  let Q₁ : Finset (Fin 8) := {0, 1, 2, 3, 4}
  let Q₂ : Finset (Fin 8) := {0, 1, 5, 6, 7}
  let hZ₁ := cex1HZ₁
  let hZ₂ := cex1HZ₂
  let css₁ := cex1Css₁
  let css₂ := cex1Css₂
  let C₁ := css₁.toStabilizerCode
  let C₂ := css₂.toStabilizerCode
  have hQ₁ : ∀ x ∈ xStabilizers C₁, x.support ⊆ Q₁ := by
    intro x hx q hq
    obtain ⟨hx1, hx2⟩ := mem_xStabilizers_iff.mp hx
    have hxC := css₁.mem_stabilizer_toStabilizerCode_iff.mp hx1
    obtain ⟨c, hc⟩ := Matrix.mem_generatedBy_iff.mp hxC.2.1
    have hxq : x.xVec q ≠ 0 :=
      (PauliOp.mem_support_iff.mp hq).resolve_right (by rw [(mem_xTypeSubgroup_iff.mp hx2).2]; simp)
    rw [← hc] at hxq
    fin_cases q <;>
      first | decide | (exfalso; apply hxq; simp [Matrix.vecMul, dotProduct, css₁, cex1Css₁_hX])
  have hQ₂ : ∀ x ∈ xStabilizers C₂, x.support ⊆ Q₂ := by
    intro x hx q hq
    obtain ⟨hx1, hx2⟩ := mem_xStabilizers_iff.mp hx
    have hxC := css₂.mem_stabilizer_toStabilizerCode_iff.mp hx1
    obtain ⟨c, hc⟩ := Matrix.mem_generatedBy_iff.mp hxC.2.1
    have hxq : x.xVec q ≠ 0 :=
      (PauliOp.mem_support_iff.mp hq).resolve_right (by rw [(mem_xTypeSubgroup_iff.mp hx2).2]; simp)
    rw [← hc] at hxq
    fin_cases q <;>
      first | decide | (exfalso; apply hxq; simp [Matrix.vecMul, dotProduct, css₂, cex1Css₂_hX])
  let a₀ := PauliOp.pauliZ (hZ₁ 0)
  let a₁ := PauliOp.pauliZ (hZ₁ 1)
  let a₂ := PauliOp.pauliZ (hZ₁ 2)
  let b₀ := PauliOp.pauliZ (hZ₂ 0)
  let b₁ := PauliOp.pauliZ (hZ₂ 1)
  let b₂ := PauliOp.pauliZ (hZ₂ 2)
  let H₁Z : Set (PauliOp (Fin 8)) := {1, a₀, a₁, a₂}
  let H₂Z : Set (PauliOp (Fin 8)) := {1, b₀, b₁, b₂}
  have hH₁_supp : ∀ h ∈ H₁Z, h ∈ zTypeOn Q₁ := by
    rintro h (rfl | rfl | rfl | rfl)
    · exact (zTypeOn Q₁).one_mem
    · refine mem_zTypeOn_iff.mpr ⟨pauliZ_mem_zTypeSubgroup _, fun q hq ↦ ?_⟩
      fin_cases q <;> simp [a₀, hZ₁, Q₁] at hq ⊢
    · refine mem_zTypeOn_iff.mpr ⟨pauliZ_mem_zTypeSubgroup _, fun q hq ↦ ?_⟩
      fin_cases q <;> simp [a₁, hZ₁, Q₁] at hq ⊢
    · refine mem_zTypeOn_iff.mpr ⟨pauliZ_mem_zTypeSubgroup _, fun q hq ↦ ?_⟩
      fin_cases q <;> simp [a₂, hZ₁, Q₁] at hq ⊢
  have hH₂_supp : ∀ h ∈ H₂Z, h ∈ zTypeOn Q₂ := by
    rintro h (rfl | rfl | rfl | rfl)
    · exact (zTypeOn Q₂).one_mem
    · refine mem_zTypeOn_iff.mpr ⟨pauliZ_mem_zTypeSubgroup _, fun q hq ↦ ?_⟩
      fin_cases q <;> simp [b₀, hZ₂, Q₂] at hq ⊢
    · refine mem_zTypeOn_iff.mpr ⟨pauliZ_mem_zTypeSubgroup _, fun q hq ↦ ?_⟩
      fin_cases q <;> simp [b₁, hZ₂, Q₂] at hq ⊢
    · refine mem_zTypeOn_iff.mpr ⟨pauliZ_mem_zTypeSubgroup _, fun q hq ↦ ?_⟩
      fin_cases q <;> simp [b₂, hZ₂, Q₂] at hq ⊢
  have hH₁_gen : Subgroup.closure H₁Z = zStabilizers C₁ := by
    rw [← zStabilizers_cssCode_eq_closure_rows css₁]
    refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ((Subgroup.closure_le _).mpr ?_)
    · rintro h (rfl | rfl | rfl | rfl)
      · exact (Subgroup.closure _).one_mem
      · exact Subgroup.subset_closure ⟨0, rfl⟩
      · exact Subgroup.subset_closure ⟨1, rfl⟩
      · exact Subgroup.subset_closure ⟨2, rfl⟩
    · rintro _ ⟨j, rfl⟩
      fin_cases j
      · exact Subgroup.subset_closure (.inr (.inl rfl))
      · exact Subgroup.subset_closure (.inr (.inr (.inl rfl)))
      · exact Subgroup.subset_closure (.inr (.inr (.inr rfl)))
  have hH₂_gen : Subgroup.closure H₂Z = zStabilizers C₂ := by
    rw [← zStabilizers_cssCode_eq_closure_rows css₂]
    refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ((Subgroup.closure_le _).mpr ?_)
    · rintro h (rfl | rfl | rfl | rfl)
      · exact (Subgroup.closure _).one_mem
      · exact Subgroup.subset_closure ⟨0, rfl⟩
      · exact Subgroup.subset_closure ⟨1, rfl⟩
      · exact Subgroup.subset_closure ⟨2, rfl⟩
    · rintro _ ⟨j, rfl⟩
      fin_cases j
      · exact Subgroup.subset_closure (.inr (.inl rfl))
      · exact Subgroup.subset_closure (.inr (.inr (.inl rfl)))
      · exact Subgroup.subset_closure (.inr (.inr (.inr rfl)))
  have hMin₁ : IsMinimalZLogicalGen C₁ Q₁ ∅ := cex1_hMin₁
  have hMin₂ : IsMinimalZLogicalGen C₂ Q₂ ∅ := cex1_hMin₂
  have hQ12 : Q₁ ∩ Q₂ = ({0, 1} : Finset (Fin 8)) := by decide
  have hr_eq0 : restrictOp (Q₁ ∩ Q₂) a₀ = restrictOp (Q₁ ∩ Q₂) b₀ := by
    rw [hQ12]; ext q <;> [simp; simp [a₀, b₀]; (fin_cases q <;> simp [a₀, b₀, hZ₁, hZ₂])]
  have hr_eq1 : restrictOp (Q₁ ∩ Q₂) a₁ = restrictOp (Q₁ ∩ Q₂) b₁ := by
    rw [hQ12]; ext q <;> [simp; simp [a₁, b₁]; (fin_cases q <;> simp [a₁, b₁, hZ₁, hZ₂])]
  have hr_eq2 : restrictOp (Q₁ ∩ Q₂) a₂ = restrictOp (Q₁ ∩ Q₂) b₂ := by
    rw [hQ12]; ext q <;> [simp; simp [a₂, b₂]; (fin_cases q <;> simp [a₂, b₂, hZ₁, hZ₂])]
  have hMatch : WellMatchedOn (Q₁ ∩ Q₂) H₁Z H₂Z := by
    rw [wellMatchedOn_iff]
    constructor
    · rintro h (rfl | rfl | rfl | rfl)
      · exact ⟨1, by simp [H₂Z], rfl⟩
      · exact ⟨b₀, by simp [H₂Z], hr_eq0⟩
      · exact ⟨b₁, by simp [H₂Z], hr_eq1⟩
      · exact ⟨b₂, by simp [H₂Z], hr_eq2⟩
    · rintro h (rfl | rfl | rfl | rfl)
      · exact ⟨1, by simp [H₁Z], rfl⟩
      · exact ⟨a₀, by simp [H₁Z], hr_eq0.symm⟩
      · exact ⟨a₁, by simp [H₁Z], hr_eq1.symm⟩
      · exact ⟨a₂, by simp [H₁Z], hr_eq2.symm⟩
  have hLit₁ : LiteralIndepOnWeld (Q₁ ∩ Q₂) H₁Z := by
    rw [literalIndepOnWeld_iff]
    intro Y hY ⟨x, hxY⟩ hprod
    have hsub : Y ⊆ ({a₀, a₁, a₂} : Finset (PauliOp (Fin 8))) := by
      intro y hy
      rcases (hY y hy).1 with rfl | rfl | rfl | rfl
      · exact absurd (restrictOp_one _) (hY 1 hy).2
      · simp
      · simp
      · simp
    have heval : ∀ (q : Fin 8), (∑ y ∈ Y, y.zVec q) = 0 := fun q ↦ by
      have h := congrArg (fun P : PauliOp (Fin 8) ↦ P.zVec q) hprod
      simpa [zVec_zProd, Finset.sum_apply] using h
    rcases (hY x hxY).1 with rfl | rfl | rfl | rfl
    · exact (hY 1 hxY).2 (restrictOp_one _)
    · have h2 := heval 2
      rw [Finset.sum_eq_single a₀ (fun y hy hne ↦ by
        have := hsub hy; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl
        · exact (hne rfl).elim
        · simp [a₁, hZ₁]
        · simp [a₂, hZ₁]) (fun h ↦ (h hxY).elim)] at h2
      simp [a₀, hZ₁] at h2
    · have h3 := heval 3
      rw [Finset.sum_eq_single a₁ (fun y hy hne ↦ by
        have := hsub hy; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl
        · simp [a₀, hZ₁]
        · exact (hne rfl).elim
        · simp [a₂, hZ₁]) (fun h ↦ (h hxY).elim)] at h3
      simp [a₁, hZ₁] at h3
    · have h4 := heval 4
      rw [Finset.sum_eq_single a₂ (fun y hy hne ↦ by
        have := hsub hy; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl
        · simp [a₀, hZ₁]
        · simp [a₁, hZ₁]
        · exact (hne rfl).elim) (fun h ↦ (h hxY).elim)] at h4
      simp [a₂, hZ₁] at h4
  have hLit₂ : LiteralIndepOnWeld (Q₁ ∩ Q₂) H₂Z := by
    rw [literalIndepOnWeld_iff]
    intro Y hY ⟨x, hxY⟩ hprod
    have hsub : Y ⊆ ({b₀, b₁, b₂} : Finset (PauliOp (Fin 8))) := by
      intro y hy
      rcases (hY y hy).1 with rfl | rfl | rfl | rfl
      · exact absurd (restrictOp_one _) (hY 1 hy).2
      · simp
      · simp
      · simp
    have heval : ∀ (q : Fin 8), (∑ y ∈ Y, y.zVec q) = 0 := fun q ↦ by
      have h := congrArg (fun P : PauliOp (Fin 8) ↦ P.zVec q) hprod
      simpa [zVec_zProd, Finset.sum_apply] using h
    rcases (hY x hxY).1 with rfl | rfl | rfl | rfl
    · exact (hY 1 hxY).2 (restrictOp_one _)
    · have h5 := heval 5
      rw [Finset.sum_eq_single b₀ (fun y hy hne ↦ by
        have := hsub hy; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl
        · exact (hne rfl).elim
        · simp [b₁, hZ₂]
        · simp [b₂, hZ₂]) (fun h ↦ (h hxY).elim)] at h5
      simp [b₀, hZ₂] at h5
    · have h6 := heval 6
      rw [Finset.sum_eq_single b₁ (fun y hy hne ↦ by
        have := hsub hy; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl
        · simp [b₀, hZ₂]
        · exact (hne rfl).elim
        · simp [b₂, hZ₂]) (fun h ↦ (h hxY).elim)] at h6
      simp [b₁, hZ₂] at h6
    · have h7 := heval 7
      rw [Finset.sum_eq_single b₂ (fun y hy hne ↦ by
        have := hsub hy; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl
        · simp [b₀, hZ₂]
        · simp [b₁, hZ₂]
        · exact (hne rfl).elim) (fun h ↦ (h hxY).elim)] at h7
      simp [b₂, hZ₂] at h7
  let g : PauliOp (Fin 8) := b₀ * b₁ * b₂
  have hg_mem : g ∈ zStabilizers (weldedStabilizerCode C₁ C₂ Q₁ Q₂ hQ₁ hQ₂) := by
    rw [zStabilizers_weldedStabilizerCode, mem_weldedZStabilizers_iff]
    have hg_z : g ∈ zTypeSubgroup (Fin 8) :=
      (zTypeSubgroup _).mul_mem ((zTypeSubgroup _).mul_mem (pauliZ_mem_zTypeSubgroup _)
        (pauliZ_mem_zTypeSubgroup _)) (pauliZ_mem_zTypeSubgroup _)
    refine ⟨mem_zTypeOn_iff.mpr ⟨hg_z, fun q hq ↦ ?_⟩, ?_, ?_⟩
    · fin_cases q <;> simp [g, b₀, b₁, b₂, hZ₂, Q₁, Q₂] at hq ⊢
    · have hr1 : restrictOp Q₁ g = 1 := by
        ext q
        · simp
        · simp [g, b₀, b₁, b₂]
        · fin_cases q <;>
            simp only [zVec_restrictOp, PauliOp.zVec_one, Pi.zero_apply, g, b₀, b₁, b₂, hZ₂, Q₁,
              PauliOp.zVec_mul, PauliOp.zVec_pauliZ, Pi.add_apply, Matrix.of_apply,
              Finset.mem_insert, Finset.mem_singleton] <;>
            decide
      rw [hr1]; exact (zStabilizers C₁).one_mem
    · have hr2 : restrictOp Q₂ g = g := by
        ext q
        · simp [g, b₀, b₁, b₂]
        · simp [g, b₀, b₁, b₂]
        · fin_cases q <;>
            simp only [zVec_restrictOp, g, b₀, b₁, b₂, hZ₂, Q₂, PauliOp.zVec_mul,
              PauliOp.zVec_pauliZ, Pi.add_apply, Matrix.of_apply, Finset.mem_insert,
              Finset.mem_singleton] <;>
            decide
      rw [hr2, ← hH₂_gen]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _
        (Subgroup.subset_closure (by simp [H₂Z] : b₀ ∈ H₂Z))
        (Subgroup.subset_closure (by simp [H₂Z] : b₁ ∈ H₂Z)))
        (Subgroup.subset_closure (by simp [H₂Z] : b₂ ∈ H₂Z))
  let invSub : Subgroup (PauliOp (Fin 8)) :=
    { carrier := {h | h.zVec 2 = h.zVec 5}
      mul_mem' := fun {x y} hx hy ↦ by
        change x.zVec 2 = x.zVec 5 at hx
        change y.zVec 2 = y.zVec 5 at hy
        change (x * y).zVec 2 = (x * y).zVec 5
        simp [PauliOp.zVec_mul, hx, hy]
      one_mem' := rfl
      inv_mem' := fun {x} hx ↦ by simpa using hx }
  have hle_inv : Subgroup.closure (literalWeldedGen (Q₁ ∩ Q₂) H₁Z H₂Z) ≤ invSub := by
    refine (Subgroup.closure_le _).mpr ?_
    intro x hx
    obtain ⟨h₁, hh₁, h₂, hh₂, heq, rfl⟩ := mem_literalWeldedGen_iff.mp hx
    rw [hQ12] at heq
    rcases hh₁ with rfl | rfl | rfl | rfl <;> rcases hh₂ with rfl | rfl | rfl | rfl
    all_goals
      have h0 := congrArg (fun P : PauliOp (Fin 8) ↦ P.zVec 0) heq
      have h1 := congrArg (fun P : PauliOp (Fin 8) ↦ P.zVec 1) heq
      simp only [zVec_restrictOp, PauliOp.zVec_one, Pi.zero_apply, a₀, a₁, a₂, b₀, b₁, b₂,
        hZ₁, hZ₂, PauliOp.zVec_pauliZ, Matrix.of_apply, Finset.mem_insert,
        Finset.mem_singleton] at h0 h1
      first
        | exact absurd h0 (by decide)
        | exact absurd h1 (by decide)
        | (change _ = _; rw [hQ12]; simp [a₀, a₁, a₂, b₀, b₁, b₂, hZ₁, hZ₂])
  have hg_not_lit : g ∉ Subgroup.closure (literalWeldedGen (Q₁ ∩ Q₂) H₁Z H₂Z) := by
    intro hmem
    have heq25 : g.zVec 2 = g.zVec 5 := hle_inv hmem
    simp [g, b₀, b₁, b₂, hZ₂] at heq25
  have hg_not_loc : g ∉ Subgroup.closure (localWeldedGen (Q₁ ∩ Q₂) H₁Z H₂Z) := by
    rw [← closure_literalWeldedGen_eq_localWeldedGen (by simp [H₁Z] : (1 : PauliOp (Fin 8)) ∈ H₁Z)
      (by simp [H₂Z] : (1 : PauliOp (Fin 8)) ∈ H₂Z)]
    exact hg_not_lit
  exact ⟨C₁, C₂, Q₁, Q₂, hQ₁, hQ₂, H₁Z, H₂Z,
    isCSSStabilizerCode_toStabilizerCode css₁, isCSSStabilizerCode_toStabilizerCode css₂,
    hH₁_supp, hH₂_supp, hH₁_gen, hH₂_gen, hMin₁, hMin₂, hMatch, hLit₁, hLit₂,
    g, hg_mem, hg_not_lit, hg_not_loc⟩

/-- **Counterexample 2 (`## Formalization Notes`, `main.tex:270, 285`)**:
When `1 ∉ H₁Z` and `1 ∉ H₂Z`, two 3-qubit CSS stabilizer codes can satisfy both `WellMatchedOn`
and `LinearIndepOnWeld`, yet `literalWeldedGen` fails to generate bulk stabilizers in $S_3^Z$. -/
theorem counterexample_missing_identity_in_gen :
    ∃ (C₁ C₂ : StabilizerCode (Fin 3)) (Q₁ Q₂ : Finset (Fin 3))
      (hQ₁ : ∀ x ∈ xStabilizers C₁, x.support ⊆ Q₁)
      (hQ₂ : ∀ x ∈ xStabilizers C₂, x.support ⊆ Q₂)
      (H₁Z H₂Z : Set (PauliOp (Fin 3))),
      IsCSSStabilizerCode C₁ ∧ IsCSSStabilizerCode C₂ ∧
      (∀ h ∈ H₁Z, h ∈ zTypeOn Q₁) ∧ (∀ h ∈ H₂Z, h ∈ zTypeOn Q₂) ∧
      Subgroup.closure H₁Z = zStabilizers C₁ ∧ Subgroup.closure H₂Z = zStabilizers C₂ ∧
      WellMatchedOn (Q₁ ∩ Q₂) H₁Z H₂Z ∧
      LinearIndepOnWeld (Q₁ ∩ Q₂) H₁Z ∧ LinearIndepOnWeld (Q₁ ∩ Q₂) H₂Z ∧
      ∃ g ∈ zStabilizers (weldedStabilizerCode C₁ C₂ Q₁ Q₂ hQ₁ hQ₂),
        g ∉ Subgroup.closure (literalWeldedGen (Q₁ ∩ Q₂) H₁Z H₂Z) := by
  classical
  let Q₁ : Finset (Fin 3) := {0, 1}
  let Q₂ : Finset (Fin 3) := {0, 2}
  let css₁ : CSSCode (Fin 0) (Fin 2) (Fin 3) :=
    { hX := Matrix.of fun i _ ↦ Fin.elim0 i
      hZ := Matrix.of fun j q ↦ match j.val, q.val with
        | 0, 0 | 1, 1 => 1
        | _, _ => 0
      orth := by ext i; exact Fin.elim0 i }
  let css₂ : CSSCode (Fin 0) (Fin 2) (Fin 3) :=
    { hX := Matrix.of fun i _ ↦ Fin.elim0 i
      hZ := Matrix.of fun j q ↦ match j.val, q.val with
        | 0, 0 | 1, 2 => 1
        | _, _ => 0
      orth := by ext i; exact Fin.elim0 i }
  let C₁ := css₁.toStabilizerCode
  let C₂ := css₂.toStabilizerCode
  have hQ₁ : ∀ x ∈ xStabilizers C₁, x.support ⊆ Q₁ := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_xStabilizers_iff.mp hx
    have hxC := css₁.mem_stabilizer_toStabilizerCode_iff.mp hx1
    obtain ⟨c, hc⟩ := Matrix.mem_generatedBy_iff.mp hxC.2.1
    have hx0 : x.xVec = 0 := by rw [← hc]; ext q; simp [Matrix.vecMul, dotProduct]
    intro q hq
    rw [PauliOp.mem_support_iff, hx0, (mem_xTypeSubgroup_iff.mp hx2).2] at hq
    simp at hq
  have hQ₂ : ∀ x ∈ xStabilizers C₂, x.support ⊆ Q₂ := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_xStabilizers_iff.mp hx
    have hxC := css₂.mem_stabilizer_toStabilizerCode_iff.mp hx1
    obtain ⟨c, hc⟩ := Matrix.mem_generatedBy_iff.mp hxC.2.1
    have hx0 : x.xVec = 0 := by rw [← hc]; ext q; simp [Matrix.vecMul, dotProduct]
    intro q hq
    rw [PauliOp.mem_support_iff, hx0, (mem_xTypeSubgroup_iff.mp hx2).2] at hq
    simp at hq
  let z0 : PauliOp (Fin 3) := singleZ 0
  let z1 : PauliOp (Fin 3) := singleZ 1
  let z2 : PauliOp (Fin 3) := singleZ 2
  let H₁Z : Set (PauliOp (Fin 3)) := {z0, z1}
  let H₂Z : Set (PauliOp (Fin 3)) := {z0, z2}
  have hQ12 : Q₁ ∩ Q₂ = ({0} : Finset (Fin 3)) := by decide
  have hH₁_supp : ∀ h ∈ H₁Z, h ∈ zTypeOn Q₁ := by
    rintro h (rfl | rfl) <;>
      refine mem_zTypeOn_iff.mpr ⟨pauliZ_mem_zTypeSubgroup _, fun q hq ↦ ?_⟩ <;>
      fin_cases q <;> simp [z0, z1, singleZ, Q₁] at hq ⊢
  have hH₂_supp : ∀ h ∈ H₂Z, h ∈ zTypeOn Q₂ := by
    rintro h (rfl | rfl) <;>
      refine mem_zTypeOn_iff.mpr ⟨pauliZ_mem_zTypeSubgroup _, fun q hq ↦ ?_⟩ <;>
      fin_cases q <;> simp [z0, z2, singleZ, Q₂] at hq ⊢
  have hH₁_gen : Subgroup.closure H₁Z = zStabilizers C₁ := by
    rw [← zStabilizers_cssCode_eq_closure_rows css₁]
    have e0 : PauliOp.pauliZ (css₁.hZ 0) = z0 := by
      ext q <;> [simp [z0, singleZ]; simp [z0, singleZ]; (fin_cases q <;> simp [z0, singleZ, css₁])]
    have e1 : PauliOp.pauliZ (css₁.hZ 1) = z1 := by
      ext q <;> [simp [z1, singleZ]; simp [z1, singleZ]; (fin_cases q <;> simp [z1, singleZ, css₁])]
    refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ((Subgroup.closure_le _).mpr ?_)
    · rintro h (rfl | rfl)
      · exact Subgroup.subset_closure ⟨0, e0⟩
      · exact Subgroup.subset_closure ⟨1, e1⟩
    · rintro _ ⟨j, rfl⟩
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · dsimp only; rw [e0]; exact Subgroup.subset_closure (by simp [H₁Z])
      · dsimp only; rw [e1]; exact Subgroup.subset_closure (by simp [H₁Z])
  have hH₂_gen : Subgroup.closure H₂Z = zStabilizers C₂ := by
    rw [← zStabilizers_cssCode_eq_closure_rows css₂]
    have e0 : PauliOp.pauliZ (css₂.hZ 0) = z0 := by
      ext q <;> [simp [z0, singleZ]; simp [z0, singleZ]; (fin_cases q <;> simp [z0, singleZ, css₂])]
    have e1 : PauliOp.pauliZ (css₂.hZ 1) = z2 := by
      ext q <;> [simp [z2, singleZ]; simp [z2, singleZ]; (fin_cases q <;> simp [z2, singleZ, css₂])]
    refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ((Subgroup.closure_le _).mpr ?_)
    · rintro h (rfl | rfl)
      · exact Subgroup.subset_closure ⟨0, e0⟩
      · exact Subgroup.subset_closure ⟨1, e1⟩
    · rintro _ ⟨j, rfl⟩
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · dsimp only; rw [e0]; exact Subgroup.subset_closure (by simp [H₂Z])
      · dsimp only; rw [e1]; exact Subgroup.subset_closure (by simp [H₂Z])
  have hr1 : restrictOp (Q₁ ∩ Q₂) z1 = 1 := by
    rw [hQ12]; ext q <;> [simp; simp [z1, singleZ]; (fin_cases q <;> simp [z1, singleZ])]
  have hr2 : restrictOp (Q₁ ∩ Q₂) z2 = 1 := by
    rw [hQ12]; ext q <;> [simp; simp [z2, singleZ]; (fin_cases q <;> simp [z2, singleZ])]
  have hr0_ne : restrictOp (Q₁ ∩ Q₂) z0 ≠ 1 := by
    rw [hQ12]; intro h
    have h0 := congrArg (fun P : PauliOp (Fin 3) ↦ P.zVec 0) h
    simp [z0, singleZ] at h0
  have hMatch : WellMatchedOn (Q₁ ∩ Q₂) H₁Z H₂Z := by
    rw [wellMatchedOn_iff]
    constructor
    · rintro h (rfl | rfl)
      · exact ⟨z0, by simp [H₂Z], rfl⟩
      · exact ⟨z2, by simp [H₂Z], hr1.trans hr2.symm⟩
    · rintro h (rfl | rfl)
      · exact ⟨z0, by simp [H₁Z], rfl⟩
      · exact ⟨z1, by simp [H₁Z], hr2.trans hr1.symm⟩
  have hz0_z : z0 ∈ zTypeSubgroup (Fin 3) := pauliZ_mem_zTypeSubgroup _
  have hInd₁ : LinearIndepOnWeld (Q₁ ∩ Q₂) H₁Z := by
    rw [linearIndepOnWeld_iff]
    intro Y hY ⟨x, hxY⟩
    have hYeq : Y = {z0} := by
      ext y; simp only [Finset.mem_singleton]; constructor
      · intro hy
        rcases (hY y hy).1 with rfl | rfl
        · rfl
        · exact absurd hr1 (hY z1 hy).2
      · rintro rfl
        rcases (hY x hxY).1 with rfl | rfl
        · exact hxY
        · exact absurd hr1 (hY z1 hxY).2
    rw [hYeq, zProd_singleton hz0_z]; exact hr0_ne
  have hInd₂ : LinearIndepOnWeld (Q₁ ∩ Q₂) H₂Z := by
    rw [linearIndepOnWeld_iff]
    intro Y hY ⟨x, hxY⟩
    have hYeq : Y = {z0} := by
      ext y; simp only [Finset.mem_singleton]; constructor
      · intro hy
        rcases (hY y hy).1 with rfl | rfl
        · rfl
        · exact absurd hr2 (hY z2 hy).2
      · rintro rfl
        rcases (hY x hxY).1 with rfl | rfl
        · exact hxY
        · exact absurd hr2 (hY z2 hxY).2
    rw [hYeq, zProd_singleton hz0_z]; exact hr0_ne
  have hz1_mem : z1 ∈ zStabilizers (weldedStabilizerCode C₁ C₂ Q₁ Q₂ hQ₁ hQ₂) := by
    rw [zStabilizers_weldedStabilizerCode, mem_weldedZStabilizers_iff]
    refine ⟨mem_zTypeOn_iff.mpr ⟨pauliZ_mem_zTypeSubgroup _, fun q hq ↦ ?_⟩, ?_, ?_⟩
    · fin_cases q <;> simp [z1, singleZ, Q₁, Q₂] at hq ⊢
    · rw [restrictOp_eq_self_of_mem_zTypeOn (hH₁_supp z1 (by simp [H₁Z]))]
      exact hH₁_gen ▸ Subgroup.subset_closure (by simp [H₁Z])
    · have : restrictOp Q₂ z1 = 1 := by
        ext q <;> [simp; simp [z1, singleZ]; (fin_cases q <;> simp [z1, singleZ, Q₂])]
      rw [this]; exact (zStabilizers C₂).one_mem
  let invSub : Subgroup (PauliOp (Fin 3)) :=
    { carrier := {h | h.zVec 1 = h.zVec 2}
      mul_mem' := fun {x y} hx hy ↦ by
        change x.zVec 1 = x.zVec 2 at hx
        change y.zVec 1 = y.zVec 2 at hy
        change (x * y).zVec 1 = (x * y).zVec 2
        simp [PauliOp.zVec_mul, hx, hy]
      one_mem' := rfl
      inv_mem' := fun {x} hx ↦ by simpa using hx }
  have hle_inv : Subgroup.closure (literalWeldedGen (Q₁ ∩ Q₂) H₁Z H₂Z) ≤ invSub := by
    refine (Subgroup.closure_le _).mpr ?_
    intro x hx
    obtain ⟨a, ha, b, hb, heq, rfl⟩ := mem_literalWeldedGen_iff.mp hx
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · change _ = _; rw [hQ12]; simp [z0, singleZ]
    · exfalso; exact hr0_ne (heq.trans hr2)
    · exfalso; exact hr0_ne (heq.symm.trans hr1)
    · change _ = _; rw [hQ12]; simp [z1, z2, singleZ]
  have hz1_not : z1 ∉ Subgroup.closure (literalWeldedGen (Q₁ ∩ Q₂) H₁Z H₂Z) := by
    intro hm
    have h12 : z1.zVec 1 = z1.zVec 2 := hle_inv hm
    simp [z1, singleZ] at h12
  exact ⟨C₁, C₂, Q₁, Q₂, hQ₁, hQ₂, H₁Z, H₂Z,
    isCSSStabilizerCode_toStabilizerCode css₁, isCSSStabilizerCode_toStabilizerCode css₂,
    hH₁_supp, hH₂_supp, hH₁_gen, hH₂_gen, hMatch, hInd₁, hInd₂, z1, hz1_mem, hz1_not⟩

/-- **Counterexample 3 (`## Formalization Notes`, `main.tex:312-322`)**:
If both $H_1^Z$ and $H_2^Z$ contain non-identity bulk stabilizers ($\theta_{12}(h_1) =
\theta_{12}(h_2) = 1$) at distance $D > 0$, then `literalWeldedGen` contains the disconnected
product $h_1 h_2$, whose width strictly exceeds $R(H_1^Z) + R(H_2^Z)$. -/
theorem counterexample_literal_weldedGen_locality :
    let Q₁ : Finset (Fin 3) := {0, 1}
    let Q₂ : Finset (Fin 3) := {0, 2}
    let z0 : PauliOp (Fin 3) := PauliOp.pauliZ (Pi.single 0 1)
    let z1 : PauliOp (Fin 3) := PauliOp.pauliZ (Pi.single 1 1)
    let z2 : PauliOp (Fin 3) := PauliOp.pauliZ (Pi.single 2 1)
    let H₁Z : Finset (PauliOp (Fin 3)) := {1, z0, z1}
    let H₂Z : Finset (PauliOp (Fin 3)) := {1, z0, z2}
    WellMatchedOn (Q₁ ∩ Q₂) (H₁Z : Set _) (H₂Z : Set _) ∧
      LinearIndepOnWeld (Q₁ ∩ Q₂) (H₁Z : Set _) ∧
      LinearIndepOnWeld (Q₁ ∩ Q₂) (H₂Z : Set _) ∧
      ∃ h ∈ literalWeldedGen (Q₁ ∩ Q₂) (H₁Z : Set _) (H₂Z : Set _),
        let : PseudoMetricSpace (Fin 3) :=
          PseudoMetricSpace.induced (fun i : Fin 3 ↦ (i.val : ℝ)) inferInstance
        setWidth H₁Z + setWidth H₂Z < opWidth h := by
  classical
  let Q₁ : Finset (Fin 3) := {0, 1}
  let Q₂ : Finset (Fin 3) := {0, 2}
  let z0 : PauliOp (Fin 3) := PauliOp.pauliZ (Pi.single 0 1)
  let z1 : PauliOp (Fin 3) := PauliOp.pauliZ (Pi.single 1 1)
  let z2 : PauliOp (Fin 3) := PauliOp.pauliZ (Pi.single 2 1)
  let H₁Z : Finset (PauliOp (Fin 3)) := {1, z0, z1}
  let H₂Z : Finset (PauliOp (Fin 3)) := {1, z0, z2}
  have hQ12 : Q₁ ∩ Q₂ = ({0} : Finset (Fin 3)) := by decide
  have hr1 : restrictOp (Q₁ ∩ Q₂) z1 = 1 := by
    rw [hQ12]; ext q <;> [simp; simp [z1]; (fin_cases q <;> simp [z1])]
  have hr2 : restrictOp (Q₁ ∩ Q₂) z2 = 1 := by
    rw [hQ12]; ext q <;> [simp; simp [z2]; (fin_cases q <;> simp [z2])]
  have hr0_ne : restrictOp (Q₁ ∩ Q₂) z0 ≠ 1 := by
    rw [hQ12]; intro h
    have h0 := congrArg (fun P : PauliOp (Fin 3) ↦ P.zVec 0) h
    simp [z0] at h0
  have hz0_z : z0 ∈ zTypeSubgroup (Fin 3) := pauliZ_mem_zTypeSubgroup _
  refine ⟨?_, ?_, ?_, z1 * z2 * restrictOp (Q₁ ∩ Q₂) z1, ?_, ?_⟩
  · rw [wellMatchedOn_iff]
    constructor
    · intro h hh
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl
      · exact ⟨1, by simp, rfl⟩
      · exact ⟨z0, by simp [z0], rfl⟩
      · exact ⟨z2, by simp [z2], hr1.trans hr2.symm⟩
    · intro h hh
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl
      · exact ⟨1, by simp, rfl⟩
      · exact ⟨z0, by simp [z0], rfl⟩
      · exact ⟨z1, by simp [z1], hr2.trans hr1.symm⟩
  · rw [linearIndepOnWeld_iff]
    intro Y hY ⟨x, hxY⟩
    have hYeq : Y = {z0} := by
      ext y; simp only [Finset.mem_singleton]; constructor
      · intro hy
        have hmem := (hY y hy).1
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · exact absurd (restrictOp_one _) (hY 1 hy).2
        · rfl
        · exact absurd hr1 (hY _ hy).2
      · rintro rfl
        have hmem := (hY x hxY).1
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · exact absurd (restrictOp_one _) (hY 1 hxY).2
        · exact hxY
        · exact absurd hr1 (hY _ hxY).2
    rw [hYeq, zProd_singleton hz0_z]; exact hr0_ne
  · rw [linearIndepOnWeld_iff]
    intro Y hY ⟨x, hxY⟩
    have hYeq : Y = {z0} := by
      ext y; simp only [Finset.mem_singleton]; constructor
      · intro hy
        have hmem := (hY y hy).1
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · exact absurd (restrictOp_one _) (hY 1 hy).2
        · rfl
        · exact absurd hr2 (hY _ hy).2
      · rintro rfl
        have hmem := (hY x hxY).1
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · exact absurd (restrictOp_one _) (hY 1 hxY).2
        · exact hxY
        · exact absurd hr2 (hY _ hxY).2
    rw [hYeq, zProd_singleton hz0_z]; exact hr0_ne
  · exact mem_literalWeldedGen_iff.mpr
      ⟨z1, by simp [z1], z2, by simp [z2], hr1.trans hr2.symm, rfl⟩
  · let _ : PseudoMetricSpace (Fin 3) :=
      PseudoMetricSpace.induced (fun i : Fin 3 ↦ (i.val : ℝ)) inferInstance
    have hw_single : ∀ q : Fin 3, opWidth (PauliOp.pauliZ (Pi.single q 1)) ≤ 0 := fun q ↦ by
      rw [opWidth_le_iff]
      refine ⟨le_refl 0, fun a ha b hb ↦ ?_⟩
      have haq : a = q := by
        rw [PauliOp.mem_support_iff] at ha
        rcases ha with h | h
        · simp at h
        · by_contra hne; exact h (by simp [Pi.single_eq_of_ne hne])
      have hbq : b = q := by
        rw [PauliOp.mem_support_iff] at hb
        rcases hb with h | h
        · simp at h
        · by_contra hne; exact h (by simp [Pi.single_eq_of_ne hne])
      subst haq; subst hbq; simp
    have hw_one : opWidth (1 : PauliOp (Fin 3)) ≤ 0 := by
      rw [opWidth_le_iff]; refine ⟨le_refl 0, fun a ha ↦ ?_⟩; simp at ha
    have hw1 : setWidth H₁Z ≤ 0 := by
      rw [setWidth_le_iff]; refine ⟨le_refl 0, fun h hh ↦ ?_⟩
      simp only [H₁Z, Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl
      · exact hw_one
      · exact hw_single 0
      · exact hw_single 1
    have hw2 : setWidth H₂Z ≤ 0 := by
      rw [setWidth_le_iff]; refine ⟨le_refl 0, fun h hh ↦ ?_⟩
      simp only [H₂Z, Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl
      · exact hw_one
      · exact hw_single 0
      · exact hw_single 2
    have hsup1 : (1 : Fin 3) ∈ (z1 * z2 * restrictOp (Q₁ ∩ Q₂) z1).support := by
      rw [hr1, mul_one, PauliOp.mem_support_iff]; right; simp [z1, z2]
    have hsup2 : (2 : Fin 3) ∈ (z1 * z2 * restrictOp (Q₁ ∩ Q₂) z1).support := by
      rw [hr1, mul_one, PauliOp.mem_support_iff]; right; simp [z1, z2]
    have hdist : (1 : ℝ) ≤ opWidth (z1 * z2 * restrictOp (Q₁ ∩ Q₂) z1) := by
      calc (1 : ℝ) = dist (1 : Fin 3) (2 : Fin 3) := by
            change (1 : ℝ) = dist ((1 : Fin 3).val : ℝ) ((2 : Fin 3).val : ℝ)
            rw [Real.dist_eq]; norm_num
        _ ≤ opWidth _ := dist_le_opWidth hsup1 hsup2
    linarith

/-- **Non-degenerate joint non-vacuity witness** for Theorem `\label{weldingtheorem}` and
Corollary `\label{distance}`: two 3-qubit CSS codes (`k₁ = k₂ = 1`, nontrivial $X$- and
$Z$-stabilizers and nontrivial logical operators) welded on 1 shared qubit into a 5-qubit CSS
code with `k₃ = 1` logical qubit. -/
theorem witness_welding_theorem_nonvacuous :
    ∃ (C₁ C₂ : StabilizerCode (Fin 5)) (Q₁ Q₂ : Finset (Fin 5))
      (hQ₁ : ∀ x ∈ xStabilizers C₁, x.support ⊆ Q₁)
      (hQ₂ : ∀ x ∈ xStabilizers C₂, x.support ⊆ Q₂)
      (H₁Z H₂Z L₁Z L₂Z : Set (PauliOp (Fin 5))),
      IsCSSStabilizerCode C₁ ∧ IsCSSStabilizerCode C₂ ∧
      (∀ h ∈ H₁Z, h ∈ zTypeOn Q₁) ∧ (∀ l ∈ L₁Z, l ∈ zTypeOn Q₁) ∧
      (∀ h ∈ H₂Z, h ∈ zTypeOn Q₂) ∧ (∀ l ∈ L₂Z, l ∈ zTypeOn Q₂) ∧
      Subgroup.closure H₁Z = zStabilizers C₁ ∧ Subgroup.closure H₂Z = zStabilizers C₂ ∧
      IsMinimalZLogicalGen C₁ Q₁ L₁Z ∧ IsMinimalZLogicalGen C₂ Q₂ L₂Z ∧
      WellMatchedNontrivialOn (Q₁ ∩ Q₂) (H₁Z ∪ L₁Z) (H₂Z ∪ L₂Z) ∧
      WellMatchedNontrivialOn (Q₁ ∩ Q₂) L₁Z L₂Z ∧
      LinearIndepOnWeld (Q₁ ∩ Q₂) (H₁Z ∪ L₁Z) ∧
      LinearIndepOnWeld (Q₁ ∩ Q₂) (H₂Z ∪ L₂Z) ∧
      (∃ l ∈ localWeldedGen (Q₁ ∩ Q₂) L₁Z L₂Z,
        l ∈ zNormalizerOn (weldedStabilizerCode C₁ C₂ Q₁ Q₂ hQ₁ hQ₂) (Q₁ ∪ Q₂) ∧
        l ∉ zStabilizers (weldedStabilizerCode C₁ C₂ Q₁ Q₂ hQ₁ hQ₂)) := by
  classical
  let Q₁ : Finset (Fin 5) := {0, 1, 2}
  let Q₂ : Finset (Fin 5) := {0, 3, 4}
  let css₁ : CSSCode (Fin 1) (Fin 1) (Fin 5) :=
    { hX := Matrix.of fun _ q ↦ if q.val ∈ ({0, 1, 2} : Finset ℕ) then 1 else 0
      hZ := Matrix.of fun _ q ↦ if q.val ∈ ({1, 2} : Finset ℕ) then 1 else 0
      orth := by
        ext i j; fin_cases i; fin_cases j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_five,
          Matrix.zero_apply]
        decide }
  let css₂ : CSSCode (Fin 1) (Fin 1) (Fin 5) :=
    { hX := Matrix.of fun _ q ↦ if q.val ∈ ({0, 3, 4} : Finset ℕ) then 1 else 0
      hZ := Matrix.of fun _ q ↦ if q.val ∈ ({3, 4} : Finset ℕ) then 1 else 0
      orth := by
        ext i j; fin_cases i; fin_cases j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_five,
          Matrix.zero_apply]
        decide }
  let C₁ := css₁.toStabilizerCode
  let C₂ := css₂.toStabilizerCode
  have hQ₁ : ∀ x ∈ xStabilizers C₁, x.support ⊆ Q₁ := by
    intro x hx q hq
    obtain ⟨hx1, hx2⟩ := mem_xStabilizers_iff.mp hx
    have hxC := css₁.mem_stabilizer_toStabilizerCode_iff.mp hx1
    obtain ⟨c, hc⟩ := Matrix.mem_generatedBy_iff.mp hxC.2.1
    have hxq : x.xVec q ≠ 0 :=
      (PauliOp.mem_support_iff.mp hq).resolve_right (by rw [(mem_xTypeSubgroup_iff.mp hx2).2]; simp)
    rw [← hc] at hxq
    fin_cases q <;> first | decide | (exfalso; apply hxq; simp [Matrix.vecMul, dotProduct, css₁])
  have hQ₂ : ∀ x ∈ xStabilizers C₂, x.support ⊆ Q₂ := by
    intro x hx q hq
    obtain ⟨hx1, hx2⟩ := mem_xStabilizers_iff.mp hx
    have hxC := css₂.mem_stabilizer_toStabilizerCode_iff.mp hx1
    obtain ⟨c, hc⟩ := Matrix.mem_generatedBy_iff.mp hxC.2.1
    have hxq : x.xVec q ≠ 0 :=
      (PauliOp.mem_support_iff.mp hq).resolve_right (by rw [(mem_xTypeSubgroup_iff.mp hx2).2]; simp)
    rw [← hc] at hxq
    fin_cases q <;> first | decide | (exfalso; apply hxq; simp [Matrix.vecMul, dotProduct, css₂])
  let s₁ : PauliOp (Fin 5) := PauliOp.pauliZ (css₁.hZ 0)
  let s₂ : PauliOp (Fin 5) := PauliOp.pauliZ (css₂.hZ 0)
  let l₁ : PauliOp (Fin 5) := singleZ 0 * singleZ 1
  let l₂ : PauliOp (Fin 5) := singleZ 0 * singleZ 3
  let H₁Z : Set (PauliOp (Fin 5)) := {s₁}
  let H₂Z : Set (PauliOp (Fin 5)) := {s₂}
  let L₁Z : Set (PauliOp (Fin 5)) := {l₁}
  let L₂Z : Set (PauliOp (Fin 5)) := {l₂}
  have hQ12 : Q₁ ∩ Q₂ = ({0} : Finset (Fin 5)) := by decide
  have hH₁_supp : ∀ h ∈ H₁Z, h ∈ zTypeOn Q₁ := by
    rintro _ rfl
    refine mem_zTypeOn_iff.mpr ⟨pauliZ_mem_zTypeSubgroup _, fun q hq ↦ ?_⟩
    fin_cases q <;> simp [s₁, css₁, Q₁] at hq ⊢
  have hH₂_supp : ∀ h ∈ H₂Z, h ∈ zTypeOn Q₂ := by
    rintro _ rfl
    refine mem_zTypeOn_iff.mpr ⟨pauliZ_mem_zTypeSubgroup _, fun q hq ↦ ?_⟩
    fin_cases q <;> simp [s₂, css₂, Q₂] at hq ⊢
  have hL₁_supp : ∀ l ∈ L₁Z, l ∈ zTypeOn Q₁ := by
    rintro _ rfl
    refine mem_zTypeOn_iff.mpr
      ⟨(zTypeSubgroup _).mul_mem (pauliZ_mem_zTypeSubgroup _) (pauliZ_mem_zTypeSubgroup _),
       fun q hq ↦ ?_⟩
    fin_cases q <;> simp [l₁, singleZ, Q₁] at hq ⊢
  have hL₂_supp : ∀ l ∈ L₂Z, l ∈ zTypeOn Q₂ := by
    rintro _ rfl
    refine mem_zTypeOn_iff.mpr
      ⟨(zTypeSubgroup _).mul_mem (pauliZ_mem_zTypeSubgroup _) (pauliZ_mem_zTypeSubgroup _),
       fun q hq ↦ ?_⟩
    fin_cases q <;> simp [l₂, singleZ, Q₂] at hq ⊢
  have hH₁_gen : Subgroup.closure H₁Z = zStabilizers C₁ := by
    rw [← zStabilizers_cssCode_eq_closure_rows css₁]
    congr 1; ext P; simp [H₁Z, s₁, eq_comm]
  have hH₂_gen : Subgroup.closure H₂Z = zStabilizers C₂ := by
    rw [← zStabilizers_cssCode_eq_closure_rows css₂]
    congr 1; ext P; simp [H₂Z, s₂, eq_comm]
  have hl₁N : l₁ ∈ zNormalizerOn C₁ Q₁ := by
    refine mem_zNormalizerOn_iff.mpr ⟨(mem_zNormalizer_iff_commute_xStabilizers
      (isCSSStabilizerCode_toStabilizerCode css₁) (mem_zTypeOn_iff.mp (hL₁_supp l₁ rfl)).1).mpr
      fun x hx ↦ ?_, hL₁_supp l₁ rfl⟩
    obtain ⟨hx1, hx2⟩ := mem_xStabilizers_iff.mp hx
    have hxC := css₁.mem_stabilizer_toStabilizerCode_iff.mp hx1
    obtain ⟨c, hc⟩ := Matrix.mem_generatedBy_iff.mp hxC.2.1
    rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
    have hxv : x.xVec = c 0 • css₁.hX 0 := by rw [← hc]; ext q; simp [Matrix.vecMul, dotProduct]
    have hxz0 : x.zVec = 0 := (mem_xTypeSubgroup_iff.mp hx2).2
    rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) (c 0) with h0 | h1
    · simp [PauliOp.symplecticVec_apply, hxv, h0, hxz0, l₁, singleZ, css₁]
    · simp only [PauliOp.symplecticVec_apply, hxv, h1, hxz0, l₁, singleZ, css₁, Fin.sum_univ_five,
        Pi.smul_apply, one_smul, PauliOp.zVec_mul, PauliOp.zVec_pauliZ, PauliOp.xVec_mul,
        PauliOp.xVec_pauliZ, Pi.add_apply, Pi.zero_apply, zero_mul, add_zero, Matrix.of_apply,
        Pi.single_apply]
      decide
  have hl₂N : l₂ ∈ zNormalizerOn C₂ Q₂ := by
    refine mem_zNormalizerOn_iff.mpr ⟨(mem_zNormalizer_iff_commute_xStabilizers
      (isCSSStabilizerCode_toStabilizerCode css₂) (mem_zTypeOn_iff.mp (hL₂_supp l₂ rfl)).1).mpr
      fun x hx ↦ ?_, hL₂_supp l₂ rfl⟩
    obtain ⟨hx1, hx2⟩ := mem_xStabilizers_iff.mp hx
    have hxC := css₂.mem_stabilizer_toStabilizerCode_iff.mp hx1
    obtain ⟨c, hc⟩ := Matrix.mem_generatedBy_iff.mp hxC.2.1
    rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
    have hxv : x.xVec = c 0 • css₂.hX 0 := by rw [← hc]; ext q; simp [Matrix.vecMul, dotProduct]
    have hxz0 : x.zVec = 0 := (mem_xTypeSubgroup_iff.mp hx2).2
    rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) (c 0) with h0 | h1
    · simp [PauliOp.symplecticVec_apply, hxv, h0, hxz0, l₂, singleZ, css₂]
    · simp only [PauliOp.symplecticVec_apply, hxv, h1, hxz0, l₂, singleZ, css₂, Fin.sum_univ_five,
        Pi.smul_apply, one_smul, PauliOp.zVec_mul, PauliOp.zVec_pauliZ, PauliOp.xVec_mul,
        PauliOp.xVec_pauliZ, Pi.add_apply, Pi.zero_apply, zero_mul, add_zero, Matrix.of_apply,
        Pi.single_apply]
      decide
  have hMin₁ : IsMinimalZLogicalGen C₁ Q₁ L₁Z := by
    rw [isMinimalZLogicalGen_iff]
    constructor
    · refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ?_
      · rintro g (rfl | hgS)
        · exact hl₁N
        · have hgS' := mem_zStabilizers_iff.mp hgS
          exact mem_zNormalizerOn_iff.mpr
            ⟨mem_zNormalizer_iff.mpr ⟨C₁.stabilizer_le_centralizer hgS'.1, hgS'.2⟩,
             ((Subgroup.closure_le _).mpr hH₁_supp) (hH₁_gen.symm ▸ hgS)⟩
      · intro P hPmem
        obtain ⟨hPN, hPt⟩ := mem_zNormalizerOn_iff.mp hPmem
        obtain ⟨hPz, hPsupp⟩ := mem_zTypeOn_iff.mp hPt
        obtain ⟨hPph, hPx0⟩ := mem_zTypeSubgroup_iff.mp hPz
        have hcomm := (mem_zNormalizer_iff_commute_xStabilizers
          (isCSSStabilizerCode_toStabilizerCode css₁) hPz).mp hPN
        have hsum : P.zVec 0 + P.zVec 1 + P.zVec 2 = 0 := by
          have hc := hcomm (PauliOp.pauliX (css₁.hX 0))
            (mem_xStabilizers_iff.mpr ⟨css₁.mem_stabilizer_toStabilizerCode_iff.mpr
              ⟨PauliOp.phase_pauliX _, by
                rw [PauliOp.xVec_pauliX]; exact css₁.hX.row_mem_generatedBy 0, by simp⟩,
              pauliX_mem_xTypeSubgroup _⟩)
          rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def] at hc
          simpa [PauliOp.symplecticVec_apply, Fin.sum_univ_five, css₁, hPx0] using hc
        have h3 : P.zVec 3 = 0 := by
          by_contra hne; exact absurd (hPsupp (PauliOp.mem_support_iff.mpr (.inr hne))) (by decide)
        have h4 : P.zVec 4 = 0 := by
          by_contra hne; exact absurd (hPsupp (PauliOp.mem_support_iff.mpr (.inr hne))) (by decide)
        have hz2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
        have h1eq : P.zVec 1 = P.zVec 0 + P.zVec 2 := hz2 _ _ (by linear_combination hsum)
        have hPeq : P = (if P.zVec 0 = 0 then 1 else l₁) * (if P.zVec 2 = 0 then 1 else s₁) := by
          ext q
          · split_ifs <;> simp [hPph, l₁, s₁, singleZ]
          · split_ifs <;> simp [hPx0, l₁, s₁, singleZ]
          · fin_cases q <;>
              (rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (P.zVec 0) with h0 | h0 <;>
               rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (P.zVec 2) with h2 | h2 <;>
               simp [h0, h2, h1eq, h3, h4, l₁, s₁, singleZ, css₁])
        rw [hPeq]
        refine Subgroup.mul_mem _ ?_ ?_
        · split_ifs
          · exact (Subgroup.closure _).one_mem
          · exact Subgroup.subset_closure (.inl (Set.mem_singleton l₁))
        · split_ifs
          · exact (Subgroup.closure _).one_mem
          · exact Subgroup.subset_closure (.inr (hH₁_gen ▸ Subgroup.subset_closure rfl))
    · rw [eq_bot_iff]
      rintro g ⟨hgL, hgS⟩
      obtain ⟨Y, hY, rfl⟩ :=
        (mem_closure_zType_iff fun l hl ↦ (mem_zTypeOn_iff.mp (hL₁_supp l hl)).1).mp hgL
      by_cases hl1 : l₁ ∈ Y
      · exfalso
        have hYeq : Y = {l₁} := by
          ext y; simp only [Finset.mem_singleton]
          exact ⟨fun hy ↦ hY y hy, fun hy ↦ hy ▸ hl1⟩
        rw [hYeq, zProd_singleton (mem_zTypeOn_iff.mp (hL₁_supp l₁ rfl)).1] at hgS
        have hS := css₁.mem_stabilizer_toStabilizerCode_iff.mp (mem_zStabilizers_iff.mp hgS).1
        obtain ⟨c, hc⟩ := Matrix.mem_generatedBy_iff.mp hS.2.2
        have h0 := congrFun hc 0
        simp [Matrix.vecMul, dotProduct, css₁, l₁, singleZ] at h0
      · have hYeq : Y = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦ hl1 (hY y hy ▸ hy)
        rw [hYeq, zProd_empty]; exact Subgroup.mem_bot.mpr rfl
  have hMin₂ : IsMinimalZLogicalGen C₂ Q₂ L₂Z := by
    rw [isMinimalZLogicalGen_iff]
    constructor
    · refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ?_
      · rintro g (rfl | hgS)
        · exact hl₂N
        · have hgS' := mem_zStabilizers_iff.mp hgS
          exact mem_zNormalizerOn_iff.mpr
            ⟨mem_zNormalizer_iff.mpr ⟨C₂.stabilizer_le_centralizer hgS'.1, hgS'.2⟩,
             ((Subgroup.closure_le _).mpr hH₂_supp) (hH₂_gen.symm ▸ hgS)⟩
      · intro P hPmem
        obtain ⟨hPN, hPt⟩ := mem_zNormalizerOn_iff.mp hPmem
        obtain ⟨hPz, hPsupp⟩ := mem_zTypeOn_iff.mp hPt
        obtain ⟨hPph, hPx0⟩ := mem_zTypeSubgroup_iff.mp hPz
        have hcomm := (mem_zNormalizer_iff_commute_xStabilizers
          (isCSSStabilizerCode_toStabilizerCode css₂) hPz).mp hPN
        have hsum : P.zVec 0 + P.zVec 3 + P.zVec 4 = 0 := by
          have hc := hcomm (PauliOp.pauliX (css₂.hX 0))
            (mem_xStabilizers_iff.mpr ⟨css₂.mem_stabilizer_toStabilizerCode_iff.mpr
              ⟨PauliOp.phase_pauliX _, by
                rw [PauliOp.xVec_pauliX]; exact css₂.hX.row_mem_generatedBy 0, by simp⟩,
              pauliX_mem_xTypeSubgroup _⟩)
          rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def] at hc
          simpa [PauliOp.symplecticVec_apply, Fin.sum_univ_five, css₂, hPx0] using hc
        have h1 : P.zVec 1 = 0 := by
          by_contra hne; exact absurd (hPsupp (PauliOp.mem_support_iff.mpr (.inr hne))) (by decide)
        have h2 : P.zVec 2 = 0 := by
          by_contra hne; exact absurd (hPsupp (PauliOp.mem_support_iff.mpr (.inr hne))) (by decide)
        have hz2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
        have h3eq : P.zVec 3 = P.zVec 0 + P.zVec 4 := hz2 _ _ (by linear_combination hsum)
        have hPeq : P = (if P.zVec 0 = 0 then 1 else l₂) * (if P.zVec 4 = 0 then 1 else s₂) := by
          ext q
          · split_ifs <;> simp [hPph, l₂, s₂, singleZ]
          · split_ifs <;> simp [hPx0, l₂, s₂, singleZ]
          · fin_cases q <;>
              (rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (P.zVec 0) with h0 | h0 <;>
               rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (P.zVec 4) with h4 | h4 <;>
               simp [h0, h4, h3eq, h1, h2, l₂, s₂, singleZ, css₂])
        rw [hPeq]
        refine Subgroup.mul_mem _ ?_ ?_
        · split_ifs
          · exact (Subgroup.closure _).one_mem
          · exact Subgroup.subset_closure (.inl (Set.mem_singleton l₂))
        · split_ifs
          · exact (Subgroup.closure _).one_mem
          · exact Subgroup.subset_closure (.inr (hH₂_gen ▸ Subgroup.subset_closure rfl))
    · rw [eq_bot_iff]
      rintro g ⟨hgL, hgS⟩
      obtain ⟨Y, hY, rfl⟩ :=
        (mem_closure_zType_iff fun l hl ↦ (mem_zTypeOn_iff.mp (hL₂_supp l hl)).1).mp hgL
      by_cases hl2 : l₂ ∈ Y
      · exfalso
        have hYeq : Y = {l₂} := by
          ext y; simp only [Finset.mem_singleton]
          exact ⟨fun hy ↦ hY y hy, fun hy ↦ hy ▸ hl2⟩
        rw [hYeq, zProd_singleton (mem_zTypeOn_iff.mp (hL₂_supp l₂ rfl)).1] at hgS
        have hS := css₂.mem_stabilizer_toStabilizerCode_iff.mp (mem_zStabilizers_iff.mp hgS).1
        obtain ⟨c, hc⟩ := Matrix.mem_generatedBy_iff.mp hS.2.2
        have h0 := congrFun hc 0
        simp [Matrix.vecMul, dotProduct, css₂, l₂, singleZ] at h0
      · have hYeq : Y = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦ hl2 (hY y hy ▸ hy)
        rw [hYeq, zProd_empty]; exact Subgroup.mem_bot.mpr rfl
  have hrs1 : restrictOp (Q₁ ∩ Q₂) s₁ = 1 := by
    rw [hQ12]; ext q <;> [simp; simp [s₁]; (fin_cases q <;> simp [s₁, css₁])]
  have hrs2 : restrictOp (Q₁ ∩ Q₂) s₂ = 1 := by
    rw [hQ12]; ext q <;> [simp; simp [s₂]; (fin_cases q <;> simp [s₂, css₂])]
  have hrl_eq : restrictOp (Q₁ ∩ Q₂) l₁ = restrictOp (Q₁ ∩ Q₂) l₂ := by
    rw [hQ12]; ext q <;> [simp; simp [l₁, l₂, singleZ]; (fin_cases q <;> simp [l₁, l₂, singleZ])]
  have hrl_ne : restrictOp (Q₁ ∩ Q₂) l₁ ≠ 1 := by
    rw [hQ12]; intro h
    have h0 := congrArg (fun P : PauliOp (Fin 5) ↦ P.zVec 0) h
    simp [l₁, singleZ] at h0
  have hMatchL : WellMatchedNontrivialOn (Q₁ ∩ Q₂) L₁Z L₂Z :=
    wellMatchedNontrivialOn_iff.mpr
      ⟨fun l hl _ ↦ ⟨l₂, rfl, by rw [Set.mem_singleton_iff.mp hl]; exact hrl_eq⟩,
        fun l hl _ ↦ ⟨l₁, rfl, by rw [Set.mem_singleton_iff.mp hl]; exact hrl_eq.symm⟩⟩
  have hMatchU : WellMatchedNontrivialOn (Q₁ ∩ Q₂) (H₁Z ∪ L₁Z) (H₂Z ∪ L₂Z) := by
    rw [wellMatchedNontrivialOn_iff]
    constructor
    · rintro h (rfl | rfl) hne
      · exact absurd hrs1 hne
      · exact ⟨l₂, .inr rfl, hrl_eq⟩
    · rintro h (rfl | rfl) hne
      · exact absurd hrs2 hne
      · exact ⟨l₁, .inr rfl, hrl_eq.symm⟩
  have hInd₁ : LinearIndepOnWeld (Q₁ ∩ Q₂) (H₁Z ∪ L₁Z) := by
    rw [linearIndepOnWeld_iff]
    intro Y hY ⟨x, hxY⟩
    have hYeq : Y = {l₁} := by
      ext y; simp only [Finset.mem_singleton]; constructor
      · intro hy
        rcases (hY y hy).1 with rfl | rfl
        · exact absurd hrs1 (hY s₁ hy).2
        · rfl
      · rintro rfl
        rcases (hY x hxY).1 with rfl | rfl
        · exact absurd hrs1 (hY s₁ hxY).2
        · exact hxY
    rw [hYeq, zProd_singleton (mem_zTypeOn_iff.mp (hL₁_supp l₁ rfl)).1]; exact hrl_ne
  have hInd₂ : LinearIndepOnWeld (Q₁ ∩ Q₂) (H₂Z ∪ L₂Z) := by
    rw [linearIndepOnWeld_iff]
    intro Y hY ⟨x, hxY⟩
    have hYeq : Y = {l₂} := by
      ext y; simp only [Finset.mem_singleton]; constructor
      · intro hy
        rcases (hY y hy).1 with rfl | rfl
        · exact absurd hrs2 (hY s₂ hy).2
        · rfl
      · rintro rfl
        rcases (hY x hxY).1 with rfl | rfl
        · exact absurd hrs2 (hY s₂ hxY).2
        · exact hxY
    rw [hYeq, zProd_singleton (mem_zTypeOn_iff.mp (hL₂_supp l₂ rfl)).1]; exact hrl_eq ▸ hrl_ne
  have hMin₃ := welding_theorem_logicals (isCSSStabilizerCode_toStabilizerCode css₁)
    (isCSSStabilizerCode_toStabilizerCode css₂) hQ₁ hQ₂ hH₁_supp hL₁_supp hH₂_supp hL₂_supp
    hH₁_gen hH₂_gen hMin₁ hMin₂ hMatchU hMatchL hInd₁ hInd₂
  set w := l₁ * l₂ * restrictOp (Q₁ ∩ Q₂) l₁
  have hw_mem : w ∈ localWeldedGen (Q₁ ∩ Q₂) L₁Z L₂Z :=
    mem_localWeldedGen_iff.mpr (.inr (.inr ⟨l₁, rfl, l₂, rfl, hrl_eq, hrl_ne, rfl⟩))
  have hw_ne1 : w ≠ 1 := by
    intro h1
    have h0 := congrArg (fun P : PauliOp (Fin 5) ↦ P.zVec 0) h1
    dsimp only [w] at h0
    rw [hQ12] at h0
    simp only [PauliOp.zVec_mul, PauliOp.zVec_one, Pi.add_apply, Pi.zero_apply, zVec_restrictOp,
      l₁, l₂, singleZ, PauliOp.zVec_pauliZ, Finset.mem_singleton, ite_true, Pi.single_apply] at h0
    exact absurd h0 (by decide)
  have hw_norm : w ∈ zNormalizerOn (weldedStabilizerCode C₁ C₂ Q₁ Q₂ hQ₁ hQ₂) (Q₁ ∪ Q₂) := by
    rw [← (isMinimalZLogicalGen_iff.mp hMin₃).1]
    exact Subgroup.subset_closure (.inl hw_mem)
  have hw_notS : w ∉ zStabilizers (weldedStabilizerCode C₁ C₂ Q₁ Q₂ hQ₁ hQ₂) := by
    intro hwS
    have hbot : w ∈ Subgroup.closure (localWeldedGen (Q₁ ∩ Q₂) L₁Z L₂Z) ⊓
        zStabilizers (weldedStabilizerCode C₁ C₂ Q₁ Q₂ hQ₁ hQ₂) :=
      ⟨Subgroup.subset_closure hw_mem, hwS⟩
    rw [(isMinimalZLogicalGen_iff.mp hMin₃).2, Subgroup.mem_bot] at hbot
    exact hw_ne1 hbot
  exact ⟨C₁, C₂, Q₁, Q₂, hQ₁, hQ₂, H₁Z, H₂Z, L₁Z, L₂Z,
    isCSSStabilizerCode_toStabilizerCode css₁, isCSSStabilizerCode_toStabilizerCode css₂,
    hH₁_supp, hL₁_supp, hH₂_supp, hL₂_supp, hH₁_gen, hH₂_gen, hMin₁, hMin₂,
    hMatchU, hMatchL, hInd₁, hInd₂, w, hw_mem, hw_norm, hw_notS⟩

end Papers.arxiv_1406_4227
