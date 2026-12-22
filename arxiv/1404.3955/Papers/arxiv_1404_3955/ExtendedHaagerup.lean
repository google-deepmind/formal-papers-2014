/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kim Morrison, Kevin Walker, "The centre
   of the extended Haagerup subfactor has 22 simple objects", arXiv:1404.3955 (v1),
   https://arxiv.org/abs/1404.3955. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
module

public import Papers.arxiv_1404_3955.ExtendedHaagerupSearch

/-!
# The centre of the extended Haagerup subfactor has 22 simple objects

This module proves the main theorem of Morrison and Walker (arXiv:1404.3955v1), following
Section 3 of the paper.

* `ehMPrime_algDecomp_unique`: the reduced matrix `M'` has a unique algebraic decomposition, up
  to permuting columns. (The ordered form is the kernel computation of
  `ExtendedHaagerupSearch.lean`.)
* `ehM_algDecomp_unique`: hence, by rank reduction (Theorem 2.2), the `14 × 14` matrix `M` of
  inner products of annular Hom spaces has a unique algebraic decomposition up to permuting
  columns, namely the stacked matrix `[I_EH1; I_EH2]` of page 1.
* `extended_haagerup_center_has_22_simple_objects`: hence, by Theorem 2.1, in any fusion
  2-category with the fusion rules and dimensions of the extended Haagerup subfactor, the centre
  has exactly 22 simple objects, and the induction matrices are `I_EH1` and `I_EH2`.

The hypotheses of the last theorem are satisfiable: `ExtendedHaagerupCenter.lean` constructs a
`Fusion2CategoryCenterData` meeting all of them.
-/

public section

namespace Papers.arxiv_1404_3955

open Matrix BigOperators

section Uniqueness

/-- **Uniqueness for `M'`.** Every algebraic decomposition of `(M', v', D)` has 22 columns and
equals `A'` up to a permutation of its columns. This is the statement in Section 3 of the paper
that `M'` has a unique algebraic decomposition. -/
theorem ehMPrime_algDecomp_unique {m : ℕ} (A' : Matrix (Fin 6) (Fin m) ℕ)
    (hAlg : IsAlgDecomp ehMPrime ehVR ehDimD.toComplex A') :
    m = 22 ∧ ∃ σ : Fin 22 ≃ Fin m, ∀ (i : Fin 6) (j : Fin 22), A' i (σ j) = ehAPrime i j := by
  obtain ⟨τ, hOrd⟩ := exists_perm_revLexOrdered A'
  obtain ⟨hm, hEq⟩ := ehMPrime_algDecomp_unique_revLex _ (hAlg.submatrix_equiv τ) hOrd
  exact ⟨hm, (finCongr hm.symm).trans τ, fun i j => by simpa [finCongr] using hEq i j⟩

/-- **Uniqueness for `M`.** Every algebraic decomposition of `(M, {v_EH1, v_EH2}, D)` has 22
columns and equals the stacked matrix `[I_EH1; I_EH2]` of page 1 up to a permutation of its
columns. By Theorem 2.2, a decomposition `A` of `M` is determined by the rows `A'` selected by
`ehIdx`, which form an algebraic decomposition of `M'`; so this follows from uniqueness for
`M'`. -/
theorem ehM_algDecomp_unique {m : ℕ} (A : Matrix (Fin 14) (Fin m) ℕ)
    (hAlg : IsAlgDecomp ehM ehV ehDimD.toComplex A) :
    m = 22 ∧ ∃ σ : Fin 22 ≃ Fin m, ∀ (i : Fin 14) (j : Fin 22), A i (σ j) = ehA i j := by
  obtain ⟨hRed, hAR⟩ := (rank_reduction_idx_algDecomp_iff ehM ehV ehDimD.toComplex ehIdx ehR
    ehR_submatrix_id ehM_eq_R_MPrime_RT A).mp hAlg
  rw [ehMPrime_eq_submatrix, ehV_mulVec_ehR] at hRed
  obtain ⟨hm, σ, hσ⟩ := ehMPrime_algDecomp_unique (A.submatrix ehIdx id) hRed
  refine ⟨hm, σ, fun i j => Nat.cast_injective (R := ℚ) ?_⟩
  -- Both `A` and `[I_EH1; I_EH2]` are `R` times their rows selected by `ehIdx`.
  have hA := congrFun (congrFun hAR i) (σ j)
  have hE := congrFun (congrFun ehA_eq_R_ehAPrime i) j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.submatrix_apply, id_eq] at hA hE hσ
  rw [hA, hE]
  exact Finset.sum_congr rfl fun c _ => by rw [hσ c j]

end Uniqueness

section Realization

/-! ### From fusion 2-categories to matrices

Fix a fusion 2-category `C` (through its Grothendieck-ring data) with two objects, whose
endomorphism categories have the fusion rules of `EH1` and `EH2`, and whose category of
1-morphisms between the two objects has the module structures of the extended Haagerup
bimodule. We enumerate the 14 simple endomorphisms compatibly with the block structure of `ehM`
and identify the matrices and vectors of Theorem 2.1 with the explicit data of Section 3. -/

variable (C : Fusion2CategoryCenterData ℂ) (eObj : C.Obj ≃ Fin 2)
  (e00 : C.HomSimple (eObj.symm 0) (eObj.symm 0) ≃ Fin 6)
  (e11 : C.HomSimple (eObj.symm 1) (eObj.symm 1) ≃ Fin 8)

private lemma obj_zero_ne_one : eObj.symm 0 ≠ eObj.symm 1 := fun h => by
  simpa using eObj.symm.injective h

/-- The simple endomorphisms, listed as those of the first object followed by those of the
second. -/
private def endOfSum : Fin 6 ⊕ Fin 8 → Σ a : C.Obj, C.HomSimple a a :=
  Sum.elim (fun x => ⟨eObj.symm 0, e00.symm x⟩) (fun y => ⟨eObj.symm 1, e11.symm y⟩)

private lemma endOfSum_bijective : Function.Bijective (endOfSum C eObj e00 e11) := by
  constructor
  · rintro (x | y) (x' | y') h
    · simpa [endOfSum] using h
    · exact absurd (congrArg Sigma.fst h) (obj_zero_ne_one C eObj)
    · exact absurd (congrArg Sigma.fst h).symm (obj_zero_ne_one C eObj)
    · simpa [endOfSum] using h
  · rintro ⟨a, X⟩
    obtain ⟨i, rfl⟩ := eObj.symm.surjective a
    match i, X with
    | 0, X => exact ⟨Sum.inl (e00 X), by simp [endOfSum]⟩
    | 1, X => exact ⟨Sum.inr (e11 X), by simp [endOfSum]⟩

/-- The enumeration of the 14 simple endomorphisms of `C` by `Fin 14 = Fin (6 + 8)`: first the
six simple objects of `EH1`, then the eight simple objects of `EH2`. -/
private noncomputable def ehEndEquiv : (Σ a : C.Obj, C.HomSimple a a) ≃ Fin 14 :=
  (Equiv.ofBijective _ (endOfSum_bijective C eObj e00 e11)).symm.trans finSumFinEquiv

local notation "eEnd" => ehEndEquiv C eObj e00 e11

private lemma ehEndEquiv_inl (x : Fin 6) : eEnd ⟨eObj.symm 0, e00.symm x⟩ = Fin.castAdd 8 x := by
  have h : (Equiv.ofBijective _ (endOfSum_bijective C eObj e00 e11)).symm
      ⟨eObj.symm 0, e00.symm x⟩ = Sum.inl x := (Equiv.symm_apply_eq _).mpr rfl
  rw [ehEndEquiv, Equiv.trans_apply, h]
  rfl

private lemma ehEndEquiv_inr (y : Fin 8) : eEnd ⟨eObj.symm 1, e11.symm y⟩ = Fin.natAdd 6 y := by
  have h : (Equiv.ofBijective _ (endOfSum_bijective C eObj e00 e11)).symm
      ⟨eObj.symm 1, e11.symm y⟩ = Sum.inr y := (Equiv.symm_apply_eq _).mpr rfl
  rw [ehEndEquiv, Equiv.trans_apply, h]
  rfl

/-- An index in `Fin 14 = Fin (6 + 8)` is one of the first six or one of the last eight. -/
private lemma fin14_cases (i : Fin 14) :
    (∃ x : Fin 6, i = Fin.castAdd 8 x) ∨ ∃ y : Fin 8, i = Fin.natAdd 6 y :=
  Fin.addCases (m := 6) (n := 8)
    (motive := fun i => (∃ x : Fin 6, i = Fin.castAdd 8 x) ∨ ∃ y : Fin 8, i = Fin.natAdd 6 y)
    (fun x => Or.inl ⟨x, rfl⟩) (fun y => Or.inr ⟨y, rfl⟩) i

private lemma sum_sum_comp_equiv {α β : Type*} [Fintype α] [Fintype β] (e : β ≃ α)
    (f : α → α → ℕ) : ∑ W, ∑ Z, f W Z = ∑ w, ∑ z, f (e w) (e z) := by
  rw [← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun w _ => (Equiv.sum_comp e _).symm

omit eObj e00 e11 in
/-- In a fusion category whose fusion rules are given by a table `N`, in which `0` is the only
candidate for the unit and `d x` the only candidate for the dual of `x`, the dual of `x` is
`d x`. -/
private lemma dual_eq_of_fusion_table {n : ℕ} [NeZero n] {a : C.Obj}
    (e : C.HomSimple a a ≃ Fin n) (N : Fin n → Fin n → Fin n → ℕ) (d : Fin n → Fin n)
    (hN : ∀ x y z, C.homMult (e.symm x) (e.symm y) (e.symm z) = N x y z)
    (hUnit : ∀ u, (∀ x, N u x x = 1) → u = 0) (hDual : ∀ x y, N x y 0 = 1 → y = d x)
    (x : Fin n) : C.dual (e.symm x) = e.symm (d x) := by
  have hunit : C.unit a = e.symm 0 := by
    rw [Equiv.eq_symm_apply]
    refine hUnit _ fun x => ?_
    rw [← hN, e.symm_apply_apply, C.homMult_unit_left]
    simp
  rw [Equiv.eq_symm_apply]
  refine hDual x _ ?_
  rw [← hN, e.symm_apply_apply, ← hunit, ← C.homMult_dual_left, C.homMult_unit_right]
  simp

/-- **The annular matrix of `C` is `ehM`.** Equation (1.1) expresses the matrix of Theorem 2.1 in
terms of fusion multiplicities, and `ehM_eq_equation_1_1` evaluates it for the extended Haagerup
fusion rules. The multiplicities involving 1-morphisms from the second object to the first are
obtained from the bimodule structure by duality. -/
private lemma eh_annularHomMatrix_eq_ehM
    (e01 : C.HomSimple (eObj.symm 0) (eObj.symm 1) ≃ Fin 6)
    (hEH1 : ∀ x y z : Fin 6,
      C.homMult (e00.symm x) (e00.symm y) (e00.symm z) = eh1Fusion x y z)
    (hEH2 : ∀ x y z : Fin 8,
      C.homMult (e11.symm x) (e11.symm y) (e11.symm z) = eh2Fusion x y z)
    (hLeft : ∀ x m n : Fin 6,
      C.homMult (e00.symm x) (e01.symm m) (e01.symm n) = ehLeftMod x m n)
    (hRight : ∀ (m : Fin 6) (y : Fin 8) (n : Fin 6),
      C.homMult (e01.symm m) (e11.symm y) (e01.symm n) = ehRightMod m y n) :
    C.annularHomMatrix eEnd = ehM := by
  -- Duality on `EH1` is trivial, and on `EH2` it is `eh2Dual`.
  have hDual1 : ∀ x, C.dual (e00.symm x) = e00.symm x :=
    dual_eq_of_fusion_table C e00 eh1Fusion id hEH1 (by decide) (by decide)
  have hDual2 : ∀ y, C.dual (e11.symm y) = e11.symm (eh2Dual y) :=
    dual_eq_of_fusion_table C e11 eh2Fusion eh2Dual hEH2 (by decide) (by decide)
  -- The simple 1-morphisms from the second object to the first are the duals of those from the
  -- first to the second, and their fusion rules follow from the bimodule structure.
  let e10 : Fin 6 ≃ C.HomSimple (eObj.symm 1) (eObj.symm 0) :=
    e01.symm.trans (C.dualEquiv (eObj.symm 0) (eObj.symm 1))
  have hRight' : ∀ (y : Fin 8) (z w : Fin 6),
      C.homMult (e11.symm y) (e10 z) (e10 w) = ehRightMod z (eh2Dual y) w := fun y z w => by
    simp only [e10, Equiv.trans_apply, Fusion2CategoryCenterData.dualEquiv_apply]
    rw [← C.homMult_dual_dual, C.dual_involutive, C.dual_involutive, hDual2, hRight]
  have hLeft' : ∀ x z w : Fin 6,
      C.homMult (e10 z) (e00.symm x) (e10 w) = ehLeftMod x z w := fun x z w => by
    simp only [e10, Equiv.trans_apply, Fusion2CategoryCenterData.dualEquiv_apply]
    rw [← C.homMult_dual_dual, C.dual_involutive, C.dual_involutive, hDual1, hLeft]
  obtain ⟨h00, h01, h10, h11⟩ := ehM_eq_equation_1_1
  ext i j
  obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := fin14_cases i <;> obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := fin14_cases j
  · rw [h00, ← ehEndEquiv_inl C eObj e00 e11 x, ← ehEndEquiv_inl C eObj e00 e11 y,
      C.annularHomMatrix_apply_apply, sum_sum_comp_equiv e00.symm]
    simp only [hEH1]
  · rw [h01, ← ehEndEquiv_inl C eObj e00 e11 x, ← ehEndEquiv_inr C eObj e00 e11 y,
      C.annularHomMatrix_apply_apply, sum_sum_comp_equiv e10]
    simp only [hRight', hLeft']
  · rw [h10, ← ehEndEquiv_inr C eObj e00 e11 x, ← ehEndEquiv_inl C eObj e00 e11 y,
      C.annularHomMatrix_apply_apply, sum_sum_comp_equiv e01.symm]
    simp only [hLeft, hRight]
  · rw [h11, ← ehEndEquiv_inr C eObj e00 e11 x, ← ehEndEquiv_inr C eObj e00 e11 y,
      C.annularHomMatrix_apply_apply, sum_sum_comp_equiv e11.symm]
    simp only [hEH2]

/-- The global dimension of `C` is `ehDimD`, the sum of the squares of the dimensions of the
simple objects of `EH1`. -/
private lemma eh_globalDim_eq
    (hDim1 : ∀ x : Fin 6, C.dimEnd (eObj.symm 0) (e00.symm x) = (eh1DimCubic x).toComplex) :
    C.globalDim = ehDimD.toComplex := by
  rw [C.globalDim_eq (eObj.symm 0), ← Equiv.sum_comp e00.symm, ← eh1_sum_dim_sq]
  exact Finset.sum_congr rfl fun x _ => by
    rw [← Fusion2CategoryCenterData.dimEnd_apply, hDim1 x]

/-- The padded dimension vectors of `C` are the vectors `v_EH1` and `v_EH2`. -/
private lemma eh_paddedDimVec_eq
    (hDim1 : ∀ x : Fin 6, C.dimEnd (eObj.symm 0) (e00.symm x) = (eh1DimCubic x).toComplex)
    (hDim2 : ∀ y : Fin 8, C.dimEnd (eObj.symm 1) (e11.symm y) = (eh2DimCubic y).toComplex)
    (b : Fin 2) : C.paddedDimVec eEnd (eObj.symm b) = ehV b := by
  have hne := obj_zero_ne_one C eObj
  funext i
  match b with
  | 0 =>
    obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := fin14_cases i
    · rw [ehV_zero_castAdd, ← ehEndEquiv_inl C eObj e00 e11 x, C.paddedDimVec_apply_self, hDim1]
    · rw [ehV_zero_natAdd, ← ehEndEquiv_inr C eObj e00 e11 y,
        C.paddedDimVec_apply_of_ne _ hne.symm]
  | 1 =>
    obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := fin14_cases i
    · rw [ehV_one_castAdd, ← ehEndEquiv_inl C eObj e00 e11 x, C.paddedDimVec_apply_of_ne _ hne]
    · rw [ehV_one_natAdd, ← ehEndEquiv_inr C eObj e00 e11 y, C.paddedDimVec_apply_self, hDim2]

/-- **Main Theorem** (Morrison and Walker, arXiv:1404.3955v1, title and Section 3). Let `C` be a
fusion 2-category, presented by its Grothendieck-ring data, with two objects `eObj.symm 0` and
`eObj.symm 1`, such that

* the simple endomorphisms of the first object have the fusion rules `eh1Fusion` of `EH1` and the
  dimensions `eh1DimCubic` (`hEH1`, `hDim1`);
* the simple endomorphisms of the second object have the fusion rules `eh2Fusion` of `EH2` and
  the dimensions `eh2DimCubic` (`hEH2`, `hDim2`);
* the simple 1-morphisms from the first object to the second are acted on from the left and from
  the right according to the bimodule structure `ehLeftMod`, `ehRightMod` of the extended
  Haagerup subfactor (`hLeft`, `hRight`).

Then the centre `Z(C)` has exactly **22 simple objects**, and they can be ordered so that the
induction matrices from `EH1` and `EH2` to the centre are the matrices `I_EH1` (`ehIEH1`) and
`I_EH2` (`ehIEH2`) displayed on page 1 of the paper.

The proof is the argument of Section 3: by Theorem 2.1 the stacked induction matrix of `C` is an
algebraic decomposition of the matrix `M` of Equation (1.1), which is `ehM`; and `ehM` has a
unique algebraic decomposition (`ehM_algDecomp_unique`). -/
theorem extended_haagerup_center_has_22_simple_objects
    (e01 : C.HomSimple (eObj.symm 0) (eObj.symm 1) ≃ Fin 6)
    (hEH1 : ∀ x y z : Fin 6,
      C.homMult (e00.symm x) (e00.symm y) (e00.symm z) = eh1Fusion x y z)
    (hEH2 : ∀ x y z : Fin 8,
      C.homMult (e11.symm x) (e11.symm y) (e11.symm z) = eh2Fusion x y z)
    (hLeft : ∀ x m n : Fin 6,
      C.homMult (e00.symm x) (e01.symm m) (e01.symm n) = ehLeftMod x m n)
    (hRight : ∀ (m : Fin 6) (y : Fin 8) (n : Fin 6),
      C.homMult (e01.symm m) (e11.symm y) (e01.symm n) = ehRightMod m y n)
    (hDim1 : ∀ x : Fin 6, C.dimEnd (eObj.symm 0) (e00.symm x) = (eh1DimCubic x).toComplex)
    (hDim2 : ∀ y : Fin 8, C.dimEnd (eObj.symm 1) (e11.symm y) = (eh2DimCubic y).toComplex) :
    Fintype.card C.CenterSimple = 22 ∧
    ∃ eC : C.CenterSimple ≃ Fin 22,
      (∀ (i : Fin 6) (j : Fin 22),
        C.indMat (eObj.symm 0) (e00.symm i) (eC.symm j) = ehIEH1 i j) ∧
      (∀ (i : Fin 8) (j : Fin 22),
        C.indMat (eObj.symm 1) (e11.symm i) (eC.symm j) = ehIEH2 i j) := by
  let eC := Fintype.equivFin C.CenterSimple
  -- Theorem 2.1, with the matrix, vectors and global dimension identified with the explicit data.
  have hAlg : IsAlgDecomp ehM ehV ehDimD.toComplex (C.stackedIndMatrix eEnd eC) := by
    have h := theorem_2_1_induction_isAlgDecomp C eEnd eC
    rw [eh_annularHomMatrix_eq_ehM C eObj e00 e11 e01 hEH1 hEH2 hLeft hRight,
      eh_globalDim_eq C eObj e00 hDim1, isAlgDecomp_iff] at h
    obtain ⟨hDecomp, hCols⟩ := h
    refine (isAlgDecomp_iff _ _ _ _).mpr ⟨hDecomp, fun j => (isAlgCol_iff _ _ _).mpr fun b => ?_⟩
    rw [← eh_paddedDimVec_eq C eObj e00 e11 hDim1 hDim2 b]
    exact (isAlgCol_iff _ _ _).mp (hCols j) (eObj.symm b)
  -- Uniqueness of the algebraic decomposition of `ehM`.
  obtain ⟨hm, σ, hσ⟩ := ehM_algDecomp_unique _ hAlg
  refine ⟨hm, eC.trans σ.symm, fun x j => ?_, fun y j => ?_⟩
  · calc C.indMat (eObj.symm 0) (e00.symm x) ((eC.trans σ.symm).symm j)
        = C.stackedIndMatrix eEnd eC (eEnd ⟨_, e00.symm x⟩) (eC (eC.symm (σ j))) :=
          (C.stackedIndMatrix_apply_apply eEnd eC _ _).symm
      _ = ehIEH1 x j := by
          rw [ehEndEquiv_inl, eC.apply_symm_apply, hσ, ehA_castAdd]
  · calc C.indMat (eObj.symm 1) (e11.symm y) ((eC.trans σ.symm).symm j)
        = C.stackedIndMatrix eEnd eC (eEnd ⟨_, e11.symm y⟩) (eC (eC.symm (σ j))) :=
          (C.stackedIndMatrix_apply_apply eEnd eC _ _).symm
      _ = ehIEH2 y j := by
          rw [ehEndEquiv_inr, eC.apply_symm_apply, hσ, ehA_natAdd]

end Realization

end Papers.arxiv_1404_3955
