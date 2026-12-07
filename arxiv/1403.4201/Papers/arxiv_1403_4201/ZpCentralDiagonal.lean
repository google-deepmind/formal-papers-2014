module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luís Felipe Gonçalves Fonseca, "Graded
   polynomial identities and central polynomials of matrices over an infinite integral domain",
   arXiv:1403.4201, https://arxiv.org/abs/1403.4201, DOI:
   https://doi.org/10.1007/s12215-014-0174-6. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1403_4201.ZpCentralPolynomials

import Mathlib.FieldTheory.Finite.Basic


/-!
# Section 8 (Part 3A): Lemma 8.13 and Theorem 8.14 Generators / Disproof (`arXiv:1403.4201v6`)

Formalizes Lemma 8.13 (`main.tex:1199-1244`), the literal and optional-$z_1, z_2$ generator
sets `(8)–(11)` of Theorem 8.14 (`main.tex:1249-1324`), the augmented-endomorphism convention
witness `felipe23_literal_false`, and centrality inclusion.
-/


public section

namespace Papers.arxiv_1403_4201

open FreeAlgebra GradedAlgebra

/-! ### 1. Lemma 8.13: Pairwise distinct generic diagonal entries -/

section Lemma813

private lemma gradedCentralSpace_generic_le_elementary {K X G : Type*} [CommRing K] [DecidableEq G]
    [Group G] {n : ℕ} {gbar : Fin n → G} (hg : Function.Injective gbar)
    {f : FreeAlgebra K (X × G)}
    (hf : f ∈ gradedCentralSpace K X (genericMatrixGrading K X gbar)) :
    f ∈ gradedCentralSpace K X (elementaryGrading K K gbar) := by
  rw [mem_gradedCentralSpace_generic_iff hg] at hf
  rw [mem_gradedCentralSpace_iff, satisfiesGradedCentralPoly_iff]
  refine ⟨hf.1, fun v hv ↦ ?_⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · have hf0 : f = 0 := FreeAlgebra.ext fun w ↦ by
      rw [wordCoeff_zero]; cases h : w.toList with
      | nil =>
        have hw1 : w = 1 := FreeMonoid.ext h
        rw [hw1, ← evalZeroAlgHom_eq_wordCoeff_one]; exact hf.1
      | cons p _ => exact IsEmpty.elim hX p.1
    rw [hf0, map_zero]; exact Subalgebra.zero_mem _
  · rw [mem_center_matrix_iff_isScalarDiagMatrix, lift_eq_map_evalGenericMatrix hg hv f,
      isScalarDiagMatrix_def]
    have hscal := hf.2
    rw [isScalarDiagMatrix_def] at hscal
    exact ⟨fun i j hij ↦ by rw [Matrix.map_apply, hscal.1 i j hij, map_zero],
      fun i j ↦ by rw [Matrix.map_apply, Matrix.map_apply, hscal.2 i j]⟩

private lemma finsupp_sum_apply_zp {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → (β →₀ M)) (b : β) :
    (∑ i ∈ s, f i) b = ∑ i ∈ s, f i b := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ _ => simp

/-- Under `[Nontrivial K] [NeZero n]`, every diagonal entry of
`evalGenericMatrix K X (zmodCanonicalTuple n) (wordToPoly K w)` is non-zero whenever `w` has
$\mathbb{Z}_n$-degree `0`. -/
theorem evalGenericMatrix_zmodCanonical_diag_ne_zero {K X : Type*} [CommRing K] [Nontrivial K]
    {n : ℕ} [NeZero n] {w : FreeMonoid (X × Multiplicative (ZMod n))}
    (hwdeg : FreeMonoid.gradedWordDeg (Multiplicative (ZMod n)) w = 1) (a : Fin n) :
    evalGenericMatrix K X (zmodCanonicalTuple n) (wordToPoly K w) a a ≠ 0 := by
  have hseq : tupleIndexSeq (zmodCanonicalTuple n) (wordDegTuple w) a w.toList.length = a := by
    rw [fin_eq_iff_natCast_zmod_eq, tupleIndexSeq_zmodCanonicalTuple_coe]
    have htake : (wordDegTuple w).take w.toList.length = wordDegTuple w := by
      rw [← length_wordDegTuple w]; exact List.take_length
    rw [htake, prod_wordDegTuple, hwdeg, toAdd_one, add_zero]
  rw [evalGenericMatrix_wordToPoly_apply (injective_zmodCanonicalTuple n), ite_eq_left
    ⟨mem_tupleIndexFinset_iff.mpr (by rw [tupleIndexSet_zmodCanonicalTuple]; trivial), hseq⟩]
  exact genericWordEntryMonomial_ne_zero _ _ _

/-- **Lemma 8.13 (`\label{felipe17}`, `main.tex:1199-1244`)**:
For prime `p` (`[Fact p.Prime]`) and any non-empty degree-`0` monomial
`w ∉ gradedCentralSpace K X (zmodCanonicalGrading K K p)`, distinct diagonal entries of
`evalGenericMatrix K X (zmodCanonicalTuple p) (wordToPoly K w)` are unequal. -/
theorem evalGenericMatrix_zmodCanonical_diag_inj {K X : Type*} [CommRing K] [Nontrivial K]
    {p : ℕ} [Fact p.Prime] {w : FreeMonoid (X × Multiplicative (ZMod p))} (hw : w ≠ 1)
    (hwdeg : FreeMonoid.gradedWordDeg (Multiplicative (ZMod p)) w = 1)
    (hnc : wordToPoly K w ∉ gradedCentralSpace K X (zmodCanonicalGrading K K p))
    {a b : Fin p} (hab : a ≠ b) :
    evalGenericMatrix K X (zmodCanonicalTuple p) (wordToPoly K w) a a ≠
      evalGenericMatrix K X (zmodCanonicalTuple p) (wordToPoly K w) b b := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  intro heq
  have hseq : ∀ k : Fin p,
      tupleIndexSeq (zmodCanonicalTuple p) (wordDegTuple w) k w.toList.length = k := fun k ↦ by
    rw [fin_eq_iff_natCast_zmod_eq, tupleIndexSeq_zmodCanonicalTuple_coe]
    have htake : (wordDegTuple w).take w.toList.length = wordDegTuple w := by
      rw [← length_wordDegTuple w]; exact List.take_length
    rw [htake, prod_wordDegTuple, hwdeg, toAdd_one, add_zero]
  have hcond : ∀ k : Fin p,
      k ∈ tupleIndexFinset (zmodCanonicalTuple p) (wordDegTuple w) ∧
        tupleIndexSeq (zmodCanonicalTuple p) (wordDegTuple w) k w.toList.length = k := fun k ↦
    ⟨mem_tupleIndexFinset_iff.mpr (by rw [tupleIndexSet_zmodCanonicalTuple]; trivial), hseq k⟩
  have hdeg_ab : genericWordEntryDeg (zmodCanonicalTuple p) w.toList a =
      genericWordEntryDeg (zmodCanonicalTuple p) w.toList b := by
    rw [evalGenericMatrix_wordToPoly_apply (injective_zmodCanonicalTuple p),
      evalGenericMatrix_wordToPoly_apply (injective_zmodCanonicalTuple p),
      ite_eq_left (hcond a), ite_eq_left (hcond b),
      genericWordEntryMonomial_def, genericWordEntryMonomial_def] at heq
    have hc := congrArg
      (fun P : Omega K X (Multiplicative (ZMod p)) p ↦
        P.coeff (genericWordEntryDeg (zmodCanonicalTuple p) w.toList a)) heq
    rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, ite_eq_left rfl] at hc
    by_contra hne; rw [ite_eq_right (Ne.symm hne)] at hc; exact one_ne_zero hc
  let prefCount (q : X × Multiplicative (ZMod p)) (z : ZMod p) : ℕ :=
    ∑ r : Fin w.toList.length,
      if w.toList.get r = q ∧ Multiplicative.toAdd ((w.toList.map Prod.snd).take r.1).prod = z
      then 1 else 0
  have hdeg_eq_pref : ∀ (k c : Fin p) (x : X) (g : Multiplicative (ZMod p)),
      genericWordEntryDeg (zmodCanonicalTuple p) w.toList k (g, x, c) =
        prefCount (x, g) ((c.1 : ZMod p) - (k.1 : ZMod p)) := fun k c x g ↦ by
    rw [genericWordEntryDeg_def, finsupp_sum_apply_zp]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hiff : ((w.toList.get r).2, (w.toList.get r).1,
          tupleIndexSeq (zmodCanonicalTuple p) (w.toList.map Prod.snd) k r.1) = (g, x, c) ↔
        w.toList.get r = (x, g) ∧
          Multiplicative.toAdd ((w.toList.map Prod.snd).take r.1).prod =
            (c.1 : ZMod p) - (k.1 : ZMod p) := by
      constructor
      · intro h
        refine ⟨Prod.ext (congrArg (fun t ↦ t.2.1) h) (congrArg Prod.fst h), ?_⟩
        have hseq_r := congrArg (fun t : GenericVar (Multiplicative (ZMod p)) X p ↦ t.2.2) h
        rw [fin_eq_iff_natCast_zmod_eq, tupleIndexSeq_zmodCanonicalTuple_coe] at hseq_r
        exact eq_sub_of_add_eq' hseq_r
      · rintro ⟨h1, h2⟩
        have hseq_r : tupleIndexSeq (zmodCanonicalTuple p) (w.toList.map Prod.snd) k r.1 = c := by
          rw [fin_eq_iff_natCast_zmod_eq, tupleIndexSeq_zmodCanonicalTuple_coe, h2, add_sub_cancel]
        have hx : (w.toList.get r).1 = x := congrArg Prod.fst h1
        have hg' : (w.toList.get r).2 = g := congrArg Prod.snd h1
        exact Prod.ext hg' (Prod.ext hx hseq_r)
    by_cases hp : ((w.toList.get r).2, (w.toList.get r).1,
        tupleIndexSeq (zmodCanonicalTuple p) (w.toList.map Prod.snd) k r.1) = (g, x, c)
    · rw [hp, Finsupp.single_eq_same, ite_eq_left (hiff.mp hp)]
    · have hnot : ¬ (w.toList.get r = (x, g) ∧
          Multiplicative.toAdd ((w.toList.map Prod.snd).take r.1).prod =
            (c.1 : ZMod p) - (k.1 : ZMod p)) := fun h ↦ hp (hiff.mpr h)
      rw [ite_eq_right hnot, Finsupp.single_apply, ite_eq_right hp]
  let d : ZMod p := (a.1 : ZMod p) - (b.1 : ZMod p)
  have hd : d ≠ 0 := sub_ne_zero.mpr fun heq_ab ↦
    hab ((fin_eq_iff_natCast_zmod_eq a b).mpr heq_ab)
  have hshift : ∀ (q : X × Multiplicative (ZMod p)) (z : ZMod p),
      prefCount q z = prefCount q (z + d) := fun q z ↦ by
    let c : Fin p := zmodFin (z + (a.1 : ZMod p))
    have h1 := congrArg
      (fun f : GenericVar (Multiplicative (ZMod p)) X p →₀ ℕ ↦ f (q.2, q.1, c)) hdeg_ab
    rw [hdeg_eq_pref, hdeg_eq_pref] at h1
    simpa [c, d, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h1
  have hmul_eq : ∀ (m : ℕ) (q : X × Multiplicative (ZMod p)) (z : ZMod p),
      prefCount q (z + (m : ZMod p) * d) = prefCount q z := fun m q ↦ by
    induction m with
    | zero => intro z; simp
    | succ m ih =>
      intro z
      rw [show z + ((m + 1 : ℕ) : ZMod p) * d = (z + (m : ZMod p) * d) + d by push_cast; ring,
        ← hshift, ih]
  have hconst : ∀ (q : X × Multiplicative (ZMod p)) (z₁ z₂ : ZMod p),
      prefCount q z₁ = prefCount q z₂ := fun q z₁ z₂ ↦ by
    let m : ℕ := ((z₁ - z₂) * d⁻¹).val
    have hm : z₂ + (m : ZMod p) * d = z₁ := by
      rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hd, mul_one, add_sub_cancel]
    rw [← hm, hmul_eq]
  have hdeg_all : ∀ i j : Fin p,
      genericWordEntryDeg (zmodCanonicalTuple p) w.toList i =
        genericWordEntryDeg (zmodCanonicalTuple p) w.toList j := fun i j ↦ by
    ext ⟨g, x, c⟩; rw [hdeg_eq_pref, hdeg_eq_pref]; exact hconst (x, g) _ _
  have hscal : IsScalarDiagMatrix
      (evalGenericMatrix K X (zmodCanonicalTuple p) (wordToPoly K w)) := by
    rw [isScalarDiagMatrix_def]
    refine ⟨fun i j hij ↦ ?_, fun i j ↦ ?_⟩
    · rw [evalGenericMatrix_wordToPoly_apply (injective_zmodCanonicalTuple p), ite_eq_right]
      rintro ⟨_, h⟩; exact hij ((hseq i).symm.trans h)
    · rw [evalGenericMatrix_wordToPoly_apply (injective_zmodCanonicalTuple p),
        evalGenericMatrix_wordToPoly_apply (injective_zmodCanonicalTuple p),
        ite_eq_left (hcond i), ite_eq_left (hcond j), genericWordEntryMonomial_def,
        genericWordEntryMonomial_def, hdeg_all i j]
  have hcent_gen : wordToPoly K w ∈
      gradedCentralSpace K X (genericMatrixGrading K X (zmodCanonicalTuple p)) :=
    (mem_gradedCentralSpace_generic_iff (injective_zmodCanonicalTuple p)).mpr
      ⟨evalZeroAlgHom_wordToPoly_of_ne_one hw, hscal⟩
  exact hnc (gradedCentralSpace_generic_le_elementary (injective_zmodCanonicalTuple p) hcent_gen)

/-- Contrapositive diagonal-injectivity form of **Lemma 8.13**:
if `w ≠ 1` has degree `0` and is not central, equal diagonal entries force `a = b`. -/
theorem evalGenericMatrix_zmodCanonical_diag_inj' {K X : Type*} [CommRing K] [Nontrivial K]
    {p : ℕ} [Fact p.Prime] {w : FreeMonoid (X × Multiplicative (ZMod p))} (hw : w ≠ 1)
    (hwdeg : FreeMonoid.gradedWordDeg (Multiplicative (ZMod p)) w = 1)
    (hnc : wordToPoly K w ∉ gradedCentralSpace K X (zmodCanonicalGrading K K p))
    {a b : Fin p}
    (heq : evalGenericMatrix K X (zmodCanonicalTuple p) (wordToPoly K w) a a =
      evalGenericMatrix K X (zmodCanonicalTuple p) (wordToPoly K w) b b) :
    a = b := by
  by_contra hab; exact evalGenericMatrix_zmodCanonical_diag_inj hw hwdeg hnc hab heq

end Lemma813

/-! ### 2. Generators `(8)–(11)` for Theorem 8.14 and Centrality Inclusion -/

section ZpCentralGenerators

/-- Optional variable factor in `(8)–(9)`, mapping `none` to `1` and `some p` to `ι K p`. -/
noncomputable def zpOptVarPoly (K : Type*) {X G : Type*} [CommSemiring K]
    (z : Option (X × G)) : FreeAlgebra K (X × G) := z.elim 1 (ι K)

/-- Definitional expansion of `zpOptVarPoly`. -/
theorem zpOptVarPoly_def (K : Type*) {X G : Type*} [CommSemiring K] (z : Option (X × G)) :
    zpOptVarPoly K z = z.elim 1 (ι K) := by rfl

/-- Evaluating `zpOptVarPoly` on `none` gives `1`. -/
@[simp] theorem zpOptVarPoly_none (K : Type*) {X G : Type*} [CommSemiring K] :
    zpOptVarPoly K (none : Option (X × G)) = 1 := by rfl

/-- Evaluating `zpOptVarPoly` on `some p` gives `FreeAlgebra.ι K p`. -/
@[simp] theorem zpOptVarPoly_some (K : Type*) {X G : Type*} [CommSemiring K] (p : X × G) :
    zpOptVarPoly K (some p) = ι K p := by rfl

/-- Every `zpOptVarPoly K z` is homogeneous in `FreeAlgebra.gradedGrading K X G`. -/
theorem zpOptVarPoly_mem_gradedGrading {K X G : Type*} [CommRing K] [Monoid G]
    (z : Option (X × G)) : ∃ g : Additive G, zpOptVarPoly K z ∈ gradedGrading K X G g := by
  cases z with
  | none => exact ⟨0, SetLike.one_mem_graded _⟩
  | some p => exact ⟨Additive.ofMul p.2, ι_mem_gradedGrading p.1 p.2⟩

/-- Literal generating set `(8)–(11)` of `main.tex:1252-1265`, where `z₁, z₂` are literally
required to be single graded variables in `X × Multiplicative (ZMod p)` (`main.tex:1264-1265`). -/
def zpCentralGenSetLiteral (K X : Type*) [CommRing K] (p : ℕ) :
    Set (FreeAlgebra K (X × Multiplicative (ZMod p))) :=
  {f | (∃ z₁ z₂ : X × Multiplicative (ZMod p), ∃ x₁ x₂ : X, f = ι K z₁ *
        (ι K (x₁, (1 : Multiplicative (ZMod p))) * ι K (x₂, 1) - ι K (x₂, 1) * ι K (x₁, 1)) *
        ι K z₂) ∨
      (∃ z₁ z₂ : X × Multiplicative (ZMod p),
        ∃ (x₁ x₂ x₃ : X) (h : Multiplicative (ZMod p)), h ≠ 1 ∧
        f = ι K z₁ * (ι K (x₁, h) * ι K (x₂, h⁻¹) * ι K (x₃, h) -
          ι K (x₃, h) * ι K (x₂, h⁻¹) * ι K (x₁, h)) * ι K z₂) ∨
      f ∈ zpCentralMonomialGenSet K X p ∨
      (∃ (x : Fin p → X) (d : Fin p → ZMod p), IsCompleteSeq d ∧
        f = cyclicCompletePoly K x d)}

/-- Definitional expansion of `zpCentralGenSetLiteral`. -/
theorem zpCentralGenSetLiteral_def (K X : Type*) [CommRing K] (p : ℕ) :
    zpCentralGenSetLiteral K X p =
      {f | (∃ z₁ z₂ : X × Multiplicative (ZMod p), ∃ x₁ x₂ : X, f = ι K z₁ *
            (ι K (x₁, (1 : Multiplicative (ZMod p))) * ι K (x₂, 1) - ι K (x₂, 1) * ι K (x₁, 1)) *
            ι K z₂) ∨
          (∃ z₁ z₂ : X × Multiplicative (ZMod p),
            ∃ (x₁ x₂ x₃ : X) (h : Multiplicative (ZMod p)), h ≠ 1 ∧
            f = ι K z₁ * (ι K (x₁, h) * ι K (x₂, h⁻¹) * ι K (x₃, h) -
              ι K (x₃, h) * ι K (x₂, h⁻¹) * ι K (x₁, h)) * ι K z₂) ∨
          f ∈ zpCentralMonomialGenSet K X p ∨
          (∃ (x : Fin p → X) (d : Fin p → ZMod p), IsCompleteSeq d ∧
            f = cyclicCompletePoly K x d)} := by rfl

/-- Membership characterization for `zpCentralGenSetLiteral`. -/
@[simp] theorem mem_zpCentralGenSetLiteral_iff {K X : Type*} [CommRing K] {p : ℕ}
    {f : FreeAlgebra K (X × Multiplicative (ZMod p))} :
    f ∈ zpCentralGenSetLiteral K X p ↔
      (∃ z₁ z₂ : X × Multiplicative (ZMod p), ∃ x₁ x₂ : X, f = ι K z₁ *
        (ι K (x₁, (1 : Multiplicative (ZMod p))) * ι K (x₂, 1) - ι K (x₂, 1) * ι K (x₁, 1)) *
        ι K z₂) ∨
      (∃ z₁ z₂ : X × Multiplicative (ZMod p),
        ∃ (x₁ x₂ x₃ : X) (h : Multiplicative (ZMod p)), h ≠ 1 ∧
        f = ι K z₁ * (ι K (x₁, h) * ι K (x₂, h⁻¹) * ι K (x₃, h) -
          ι K (x₃, h) * ι K (x₂, h⁻¹) * ι K (x₁, h)) * ι K z₂) ∨
      f ∈ zpCentralMonomialGenSet K X p ∨
      (∃ (x : Fin p → X) (d : Fin p → ZMod p), IsCompleteSeq d ∧
        f = cyclicCompletePoly K x d) := by rfl

/-- Generating set `(8)–(11)` of `main.tex:1252-1265`, enforcing $\alpha(x_i) \neq 0$ in `(10)`
(Lemma 8.8) and allowing `z₁, z₂` in `(8)–(9)` to be optionally empty
(`z₁, z₂ : Option (X × Multiplicative (ZMod p))`) for augmented $T_{\mathbb{Z}_p}$-spaces. -/
def zpCentralGenSet (K X : Type*) [CommRing K] (p : ℕ) :
    Set (FreeAlgebra K (X × Multiplicative (ZMod p))) :=
  {f | (∃ z₁ z₂ : Option (X × Multiplicative (ZMod p)), ∃ x₁ x₂ : X, f = zpOptVarPoly K z₁ *
        (ι K (x₁, (1 : Multiplicative (ZMod p))) * ι K (x₂, 1) - ι K (x₂, 1) * ι K (x₁, 1)) *
        zpOptVarPoly K z₂) ∨
      (∃ z₁ z₂ : Option (X × Multiplicative (ZMod p)),
        ∃ (x₁ x₂ x₃ : X) (h : Multiplicative (ZMod p)), h ≠ 1 ∧
        f = zpOptVarPoly K z₁ * (ι K (x₁, h) * ι K (x₂, h⁻¹) * ι K (x₃, h) -
          ι K (x₃, h) * ι K (x₂, h⁻¹) * ι K (x₁, h)) * zpOptVarPoly K z₂) ∨
      f ∈ zpCentralMonomialGenSet K X p ∨
      (∃ (x : Fin p → X) (d : Fin p → ZMod p), IsCompleteSeq d ∧
        f = cyclicCompletePoly K x d)}

/-- Definitional expansion of `zpCentralGenSet`. -/
theorem zpCentralGenSet_def (K X : Type*) [CommRing K] (p : ℕ) :
    zpCentralGenSet K X p =
      {f | (∃ z₁ z₂ : Option (X × Multiplicative (ZMod p)), ∃ x₁ x₂ : X, f = zpOptVarPoly K z₁ *
            (ι K (x₁, (1 : Multiplicative (ZMod p))) * ι K (x₂, 1) - ι K (x₂, 1) * ι K (x₁, 1)) *
            zpOptVarPoly K z₂) ∨
          (∃ z₁ z₂ : Option (X × Multiplicative (ZMod p)),
            ∃ (x₁ x₂ x₃ : X) (h : Multiplicative (ZMod p)), h ≠ 1 ∧
            f = zpOptVarPoly K z₁ * (ι K (x₁, h) * ι K (x₂, h⁻¹) * ι K (x₃, h) -
              ι K (x₃, h) * ι K (x₂, h⁻¹) * ι K (x₁, h)) * zpOptVarPoly K z₂) ∨
          f ∈ zpCentralMonomialGenSet K X p ∨
          (∃ (x : Fin p → X) (d : Fin p → ZMod p), IsCompleteSeq d ∧
            f = cyclicCompletePoly K x d)} := by rfl

/-- Membership characterization for `zpCentralGenSet`. -/
@[simp] theorem mem_zpCentralGenSet_iff {K X : Type*} [CommRing K] {p : ℕ}
    {f : FreeAlgebra K (X × Multiplicative (ZMod p))} :
    f ∈ zpCentralGenSet K X p ↔
      (∃ z₁ z₂ : Option (X × Multiplicative (ZMod p)), ∃ x₁ x₂ : X, f = zpOptVarPoly K z₁ *
        (ι K (x₁, (1 : Multiplicative (ZMod p))) * ι K (x₂, 1) - ι K (x₂, 1) * ι K (x₁, 1)) *
        zpOptVarPoly K z₂) ∨
      (∃ z₁ z₂ : Option (X × Multiplicative (ZMod p)),
        ∃ (x₁ x₂ x₃ : X) (h : Multiplicative (ZMod p)), h ≠ 1 ∧
        f = zpOptVarPoly K z₁ * (ι K (x₁, h) * ι K (x₂, h⁻¹) * ι K (x₃, h) -
          ι K (x₃, h) * ι K (x₂, h⁻¹) * ι K (x₁, h)) * zpOptVarPoly K z₂) ∨
      f ∈ zpCentralMonomialGenSet K X p ∨
      (∃ (x : Fin p → X) (d : Fin p → ZMod p), IsCompleteSeq d ∧
        f = cyclicCompletePoly K x d) := by rfl

private lemma satisfiesGradedCentralPoly_mul_around_zmod
    {K X : Type*} [CommRing K] {p : ℕ} {m : FreeAlgebra K (X × Multiplicative (ZMod p))}
    (hm_id : m ∈ gradedTIdeal K X (zmodCanonicalGrading K K p))
    (hm0 : evalZeroAlgHom K m = 0) (z₁ z₂ : Option (X × Multiplicative (ZMod p))) :
    zpOptVarPoly K z₁ * m * zpOptVarPoly K z₂ ∈
      gradedCentralSpace K X (zmodCanonicalGrading K K p) := by
  rw [mem_gradedCentralSpace_iff]
  refine SatisfiesGradedCentralPoly.of_satisfiesGradedPoly
    (by rw [map_mul, map_mul, hm0, mul_zero, zero_mul]) ?_
  rw [← mem_gradedTIdeal_iff]
  exact (gradedTIdeal K X (zmodCanonicalGrading K K p)).mul_mem_right _ _
    ((gradedTIdeal K X (zmodCanonicalGrading K K p)).mul_mem_left _ _ hm_id)

private lemma mul_around_mem_gradedGrading_zp {K X G : Type*} [CommRing K] [Monoid G]
    (z₁ z₂ : Option (X × G)) {m : FreeAlgebra K (X × G)} {g : Additive G}
    (hm : m ∈ gradedGrading K X G g) :
    ∃ d : Additive G, zpOptVarPoly K z₁ * m * zpOptVarPoly K z₂ ∈ gradedGrading K X G d := by
  obtain ⟨g₁, hg₁⟩ := zpOptVarPoly_mem_gradedGrading (K := K) z₁
  obtain ⟨g₂, hg₂⟩ := zpOptVarPoly_mem_gradedGrading (K := K) z₂
  exact ⟨g₁ + g + g₂, SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem hg₁ hm) hg₂⟩

private lemma zpCentralMonomialGenSet_homogeneous {K X : Type*} [CommRing K] {p : ℕ}
    [Fact p.Prime] {f : FreeAlgebra K (X × Multiplicative (ZMod p))}
    (hf : f ∈ zpCentralMonomialGenSet K X p) :
    f ∈ gradedGrading K X (Multiplicative (ZMod p)) 0 := by
  by_cases hp : p = 2
  · subst hp; rw [mem_zpCentralMonomialGenSet_two_iff] at hf
    have hdeg2 : (0 : Additive (Multiplicative (ZMod 2))) =
        Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2)) +
        Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2)) :=
      Additive.toMul.injective (Multiplicative.toAdd.injective (by
        simp only [toMul_zero, toAdd_one, toMul_add, toAdd_mul, toMul_ofMul, toAdd_ofAdd]; rfl))
    have hzsq : ∀ z ∈ gradedGrading K X (Multiplicative (ZMod 2))
        (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2))),
        z ^ 2 ∈ gradedGrading K X (Multiplicative (ZMod 2)) 0 := fun z hz ↦ by
      rw [pow_two, hdeg2]; exact SetLike.GradedMul.mul_mem hz hz
    rcases hf with ⟨z₁, hz₁, rfl⟩ | ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    · exact hzsq z₁ hz₁
    · simpa using SetLike.GradedMul.mul_mem (hzsq z₁ hz₁) (hzsq z₂ hz₂)
  · have hp2 : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm hp)
    rw [mem_zpCentralMonomialGenSet_of_gt_two_iff hp2] at hf
    rcases hf with ⟨l, x, _, _, _, _, rfl⟩
    have hpow0 : ∀ i : Fin l, ι K (x i) ^ p ∈ gradedGrading K X (Multiplicative (ZMod p)) 0 :=
      fun i ↦ by
        have hdeg : p • Additive.ofMul (x i).2 = 0 :=
          Additive.toMul.injective (Multiplicative.toAdd.injective (by simp))
        simpa [hdeg] using SetLike.pow_mem_graded p (ι_mem_gradedGrading (R := K) (x i).1 (x i).2)
    have hlist : ∀ L : List (Fin l),
        (L.map fun i ↦ ι K (x i) ^ p).prod ∈ gradedGrading K X (Multiplicative (ZMod p)) 0 := by
      intro L; induction L with
      | nil => simpa using SetLike.one_mem_graded _
      | cons i L ih =>
        rw [List.map_cons, List.prod_cons, ← add_zero (0 : Additive (Multiplicative (ZMod p)))]
        exact SetLike.GradedMul.mul_mem (hpow0 i) ih
    exact hlist (List.finRange l)

/-- For prime `p`, every polynomial in the $T_{\mathbb{Z}_p}$-space generated by `(8)–(11)`
is a $\mathbb{Z}_p$-graded central polynomial of $M_p(K)$. -/
theorem gradedTSpaceSpan_zpCentralGenSet_le_gradedCentralSpace {K X : Type*} [CommRing K]
    {p : ℕ} [Fact p.Prime] :
    gradedTSpaceSpan K (zpCentralGenSet K X p) ≤
      gradedCentralSpace K X (zmodCanonicalGrading K K p) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine gradedTSpaceSpan_le_gradedCentralSpace_of_homogeneous fun f hf ↦ ?_
  rw [mem_zpCentralGenSet_iff] at hf
  rcases hf with ⟨z₁, z₂, x₁, x₂, rfl⟩ | ⟨z₁, z₂, x₁, x₂, x₃, h, hh, rfl⟩ | hmono | ⟨x, d, hd, rfl⟩
  · have hid := commNeutralGenSet_subset_gradedTIdeal_elementary (K := K) (X := X)
      (S := K) (injective_zmodCanonicalTuple p) (mem_commNeutralGenSet_iff.mpr ⟨x₁, x₂, rfl⟩)
    have h0 : (Additive.ofMul (1 : Multiplicative (ZMod p)) + Additive.ofMul 1 :
        Additive (Multiplicative (ZMod p))) = 0 := Additive.toMul.injective (by simp)
    have hhom : ι K (x₁, (1 : Multiplicative (ZMod p))) * ι K (x₂, 1) -
          ι K (x₂, 1) * ι K (x₁, 1) ∈ gradedGrading K X (Multiplicative (ZMod p)) 0 := by
      refine Submodule.sub_mem _ ?_ ?_ <;>
      · rw [← h0]; exact SetLike.GradedMul.mul_mem
          (ι_mem_gradedGrading _ _) (ι_mem_gradedGrading _ _)
    exact ⟨satisfiesGradedCentralPoly_mul_around_zmod hid (by simp) z₁ z₂,
      mul_around_mem_gradedGrading_zp z₁ z₂ hhom⟩
  · have hid := commTripleGenSet_subset_gradedTIdeal_elementary (K := K) (X := X)
      (S := K) (injective_zmodCanonicalTuple p)
      (mem_commTripleGenSet_iff.mpr ⟨x₁, x₂, x₃, h, hh, rfl⟩)
    have hdeg : Additive.ofMul h + Additive.ofMul h⁻¹ + Additive.ofMul h = Additive.ofMul h :=
      Additive.toMul.injective (by simp)
    have hhom : ι K (x₁, h) * ι K (x₂, h⁻¹) * ι K (x₃, h) -
          ι K (x₃, h) * ι K (x₂, h⁻¹) * ι K (x₁, h) ∈
        gradedGrading K X (Multiplicative (ZMod p)) (Additive.ofMul h) := by
      refine Submodule.sub_mem _ ?_ ?_ <;>
      · rw [← hdeg]; exact SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem
          (ι_mem_gradedGrading _ _) (ι_mem_gradedGrading _ _)) (ι_mem_gradedGrading _ _)
    exact ⟨satisfiesGradedCentralPoly_mul_around_zmod hid (by simp) z₁ z₂,
      mul_around_mem_gradedGrading_zp z₁ z₂ hhom⟩
  · exact ⟨zpSpaceV1_le_gradedCentralSpace
        (by rw [zpSpaceV1_def]; exact subset_gradedTSpaceSpan hmono), 0,
      zpCentralMonomialGenSet_homogeneous hmono⟩
  · exact ⟨cyclicCompletePoly_mem_gradedCentralSpace x hd, _,
      cyclicCompletePoly_mem_gradedGrading hd.sum_eq_zero⟩

end ZpCentralGenerators

/-! ### 3. Augmented-Endomorphism Witness for Theorem 8.14 and Non-Vacuity -/

section Felipe23Disproof

private def twoZeroLenSubmodule (K X : Type*) [CommRing K] (p : ℕ) :
    Submodule K (FreeAlgebra K (X × Multiplicative (ZMod p))) where
  carrier := {f | ∀ w : FreeMonoid (X × Multiplicative (ZMod p)),
    wordCoeff f w ≠ 0 → 3 ≤ w.toList.length ∨ ∃ q ∈ w.toList, q.2 ≠ 1}
  zero_mem' w hw := absurd (wordCoeff_zero w) hw
  add_mem' {a b} ha hb w hw := by
    rw [wordCoeff_add] at hw
    by_cases hwa : wordCoeff a w = 0
    · exact hb w fun hwb ↦ hw (by rw [hwa, hwb, add_zero])
    · exact ha w hwa
  smul_mem' c {a} ha w hw := by
    rw [wordCoeff_smul, smul_eq_mul] at hw; exact ha w fun hwa ↦ hw (by rw [hwa, mul_zero])

private lemma ne_one_letter_of_mem_gradedGrading_ne_zero {K X G : Type*} [CommRing K]
    [Group G] {g : G} (hg : g ≠ 1) {z : FreeAlgebra K (X × G)}
    (hz : z ∈ gradedGrading K X G (Additive.ofMul g))
    {w : FreeMonoid (X × G)} (hw : w ∈ (equivMonoidAlgebraFreeMonoid z).coeff.support) :
    ∃ q ∈ w.toList, q.2 ≠ 1 := by
  classical
  have hw_deg : FreeMonoid.gradedWordDeg G w = g := by
    by_contra hne
    have hexp : z = ∑ u ∈ (equivMonoidAlgebraFreeMonoid z).coeff.support,
        wordCoeff z u • wordToPoly K u := by
      simpa [wordToPoly_def] using eq_sum_wordCoeff_list_prod_map_ι z
    have hdec_sum : ∀ d : Additive G,
        (DirectSum.decompose (gradedGrading K X G) z d : FreeAlgebra K (X × G)) =
          ∑ u ∈ (equivMonoidAlgebraFreeMonoid z).coeff.support,
            if Additive.ofMul (FreeMonoid.gradedWordDeg G u) = d then
              wordCoeff z u • wordToPoly K u else 0 := fun d ↦ by
      conv_lhs => rw [hexp]
      induction (equivMonoidAlgebraFreeMonoid z).coeff.support using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, ih,
          DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul, Finset.sum_cons]
        congr 1
        by_cases haw : Additive.ofMul (FreeMonoid.gradedWordDeg G a) = d
        · subst haw; rw [DirectSum.decompose_of_mem_same (gradedGrading K X G)
            (wordToPoly_mem_gradedGrading a), ite_eq_left rfl]
        · rw [DirectSum.decompose_of_mem_ne (gradedGrading K X G)
            (wordToPoly_mem_gradedGrading a) haw, ite_eq_right haw]; simp
    have h0 : (DirectSum.decompose (gradedGrading K X G) z
        (Additive.ofMul (FreeMonoid.gradedWordDeg G w)) : FreeAlgebra K (X × G)) = 0 := by
      have hne_add : Additive.ofMul g ≠ Additive.ofMul (FreeMonoid.gradedWordDeg G w) :=
        fun h ↦ hne (Additive.toMul.injective h).symm
      rw [DirectSum.decompose_of_mem_ne (gradedGrading K X G) hz hne_add]
    have hc := congrArg (fun t ↦ wordCoeff t w)
      (h0.symm.trans (hdec_sum (Additive.ofMul (FreeMonoid.gradedWordDeg G w))))
    rw [wordCoeff_zero, wordCoeff_sum] at hc
    rw [Finset.sum_eq_single w (fun u _ huw ↦ by
      split_ifs <;> simp [wordCoeff_smul, wordCoeff_wordToPoly,
        show w.toList ≠ u.toList from fun hl ↦ huw (FreeMonoid.ext hl.symm)])
      (fun hnot ↦ False.elim (hnot hw))] at hc
    simp only [↓reduceIte, wordCoeff_smul, wordCoeff_wordToPoly, smul_eq_mul, mul_one] at hc
    exact Finsupp.mem_support_iff.mp hw (by rw [← wordCoeff_def, ← hc])
  by_contra hall; push Not at hall
  have h1 : (w.toList.map Prod.snd).prod = 1 :=
    List.prod_eq_one fun g' hg' ↦ by rcases List.mem_map.mp hg' with ⟨q, hq, rfl⟩; exact hall q hq
  rw [← FreeMonoid.gradedWordDeg_ofList, FreeMonoid.ofList_toList, hw_deg] at h1
  exact hg h1

private lemma isGradedTSpace_twoZeroLenSubmodule {K X : Type*} [CommRing K] {p : ℕ} :
    IsGradedTSpace (twoZeroLenSubmodule K X p) := by
  classical
  rw [isGradedTSpace_iff]
  have exp_eq : ∀ f : FreeAlgebra K (X × Multiplicative (ZMod p)),
      f = ∑ w ∈ (equivMonoidAlgebraFreeMonoid f).coeff.support,
        wordCoeff f w • wordToPoly K w := fun f ↦ by
    simpa [wordToPoly_def] using eq_sum_wordCoeff_list_prod_map_ι f
  have coe_sum_apply : ∀ (s : Finset (FreeMonoid (X × Multiplicative (ZMod p))))
      (u : FreeMonoid (X × Multiplicative (ZMod p)) →
        FreeAlgebra K (X × Multiplicative (ZMod p)))
      (g : Additive (Multiplicative (ZMod p))),
      (DirectSum.decompose (gradedGrading K X (Multiplicative (ZMod p))) (∑ w ∈ s, u w) g :
        FreeAlgebra K (X × Multiplicative (ZMod p))) =
        ∑ w ∈ s, (DirectSum.decompose (gradedGrading K X (Multiplicative (ZMod p)))
          (u w) g : FreeAlgebra K (X × Multiplicative (ZMod p))) := fun s u g ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, DirectSum.decompose_add, DirectSum.add_apply,
        Submodule.coe_add, ih, Finset.sum_cons]
  have hlen1 : ∀ {z : FreeAlgebra K (X × Multiplicative (ZMod p))}
      {c : FreeMonoid (X × Multiplicative (ZMod p))},
      evalZeroAlgHom K z = 0 → c ∈ (equivMonoidAlgebraFreeMonoid z).coeff.support →
      1 ≤ c.toList.length := fun {z c} hz hc ↦ by
    have hc1 : c ≠ 1 := fun h1 ↦ by
      subst h1; rw [evalZeroAlgHom_eq_wordCoeff_one, wordCoeff_def] at hz
      exact Finsupp.mem_support_iff.mp hc hz
    cases h : c.toList with | nil => exact absurd (FreeMonoid.ext h) hc1 | cons _ _ => simp
  have hlist_len : ∀ (φ : gradedGrading K X (Multiplicative (ZMod p)) →ₐᵍ[K]
        gradedGrading K X (Multiplicative (ZMod p)))
      (hφ : IsAugmentedGradedEndo φ)
      (L : List (X × Multiplicative (ZMod p))),
      ∀ u ∈ (equivMonoidAlgebraFreeMonoid (φ (wordToPoly K (FreeMonoid.ofList L)))).coeff.support,
        L.length ≤ u.toList.length := by
    intro φ hφ L
    induction L with
    | nil => intro u _; simp
    | cons q tail ih =>
      intro u hu
      rw [FreeMonoid.ofList_cons, wordToPoly_mul, wordToPoly_of, map_mul,
        Finsupp.mem_support_iff, map_mul equivMonoidAlgebraFreeMonoid, MonoidAlgebra.coeff_mul,
        Finsupp.sum] at hu
      obtain ⟨a, ha_mem, hsum_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
      rw [Finsupp.sum] at hsum_ne
      obtain ⟨b, hb_mem, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
      have hab : a * b = u := by by_contra hne; simp [hne] at hterm
      have ha1 := hlen1 ((isAugmentedGradedEndo_iff.mp hφ) q) ha_mem
      have hb_tail := ih b hb_mem
      rw [← hab, FreeMonoid.toList_mul, List.length_append, List.length_cons]; omega
  refine ⟨fun g f hf ↦ ?_, fun φ hφ f hf ↦ ?_⟩
  · have hdecomp : (DirectSum.decompose (gradedGrading K X (Multiplicative (ZMod p))) f g :
        FreeAlgebra K (X × Multiplicative (ZMod p))) =
        ∑ w ∈ (equivMonoidAlgebraFreeMonoid f).coeff.support,
          if Additive.ofMul (FreeMonoid.gradedWordDeg (Multiplicative (ZMod p)) w) = g then
            wordCoeff f w • wordToPoly K w else 0 := by
      conv_lhs => rw [exp_eq f, coe_sum_apply]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul]
      by_cases hwg : Additive.ofMul (FreeMonoid.gradedWordDeg (Multiplicative (ZMod p)) w) = g
      · subst hwg; rw [DirectSum.decompose_of_mem_same
          (gradedGrading K X (Multiplicative (ZMod p))) (wordToPoly_mem_gradedGrading w),
          ite_eq_left rfl]
      · rw [DirectSum.decompose_of_mem_ne (gradedGrading K X (Multiplicative (ZMod p)))
          (wordToPoly_mem_gradedGrading w) hwg, ite_eq_right hwg]; simp
    rw [hdecomp]; refine Submodule.sum_mem _ fun w hw ↦ ?_; split_ifs with hwg
    · refine Submodule.smul_mem _ _ fun u hu ↦ ?_; rw [wordCoeff_wordToPoly] at hu
      have huw : u.toList = w.toList := by by_contra hne; simp [hne] at hu
      rw [huw]; exact hf w (by simpa [wordCoeff_def] using Finsupp.mem_support_iff.mp hw)
    · exact Submodule.zero_mem _
  · rw [exp_eq f, map_sum]; refine Submodule.sum_mem _ fun w hw ↦ ?_
    rw [map_smul]; refine Submodule.smul_mem _ _ ?_
    rcases hf w (by simpa [wordCoeff_def] using Finsupp.mem_support_iff.mp hw) with
        hw3 | ⟨q, hq, hq1⟩
    · intro u hu
      left
      have hu_sup : u ∈ (equivMonoidAlgebraFreeMonoid
          (φ (wordToPoly K w))).coeff.support := by
        simpa [wordCoeff_def] using Finsupp.mem_support_iff.mpr hu
      have hlen := hlist_len φ hφ w.toList u (by simpa using hu_sup)
      omega
    · have hdecomp_list : ∀ L : List (X × Multiplicative (ZMod p)),
          (∃ q ∈ L, q.2 ≠ 1) →
          φ (wordToPoly K (FreeMonoid.ofList L)) ∈ twoZeroLenSubmodule K X p := by
        intro L hL
        induction L with
        | nil => simp at hL
        | cons r tail ih =>
          rw [FreeMonoid.ofList_cons, wordToPoly_mul, wordToPoly_of, map_mul]
          rcases hL with ⟨q, hq_mem, hq_ne⟩
          rcases List.mem_cons.mp hq_mem with rfl | hq_tail
          · have hφr : φ (ι K q) ∈ gradedGrading K X (Multiplicative (ZMod p))
                (Additive.ofMul q.2) := GradedFunLike.map_mem φ (ι_mem_gradedGrading q.1 q.2)
            intro u hu
            cases htail : tail with
            | nil =>
              subst htail
              simp only [FreeMonoid.ofList_nil, wordToPoly_one, map_one, mul_one] at hu
              right
              exact ne_one_letter_of_mem_gradedGrading_ne_zero hq_ne hφr
                (by rw [wordCoeff_def] at hu; exact Finsupp.mem_support_iff.mpr hu)
            | cons r₂ tail₂ =>
              subst htail
              rw [wordCoeff_def, map_mul equivMonoidAlgebraFreeMonoid, MonoidAlgebra.coeff_mul,
                Finsupp.sum] at hu
              obtain ⟨a, ha_mem, hsum_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
              rw [Finsupp.sum] at hsum_ne
              obtain ⟨b, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
              have hab : a * b = u := by by_contra hne; simp [hne] at hterm
              obtain ⟨q', hq', hq'1⟩ := ne_one_letter_of_mem_gradedGrading_ne_zero hq_ne hφr ha_mem
              have hmem : q' ∈ u.toList := by
                rw [← hab, FreeMonoid.toList_mul]; exact List.mem_append_left _ hq'
              exact Or.inr ⟨q', hmem, hq'1⟩
          · have htail_mem := ih ⟨q, hq_tail, hq_ne⟩
            intro u hu
            rw [wordCoeff_def, map_mul equivMonoidAlgebraFreeMonoid, MonoidAlgebra.coeff_mul,
              Finsupp.sum] at hu
            obtain ⟨a, ha_mem, hsum_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
            rw [Finsupp.sum] at hsum_ne
            obtain ⟨b, hb_mem, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
            have hab : a * b = u := by by_contra hne; simp [hne] at hterm
            rcases htail_mem b (by rw [wordCoeff_def]; exact Finsupp.mem_support_iff.mp hb_mem)
                with hb3 | ⟨q', hq', hq'1⟩
            · left; have ha1 := hlen1 ((isAugmentedGradedEndo_iff.mp hφ) r) ha_mem
              rw [← hab, FreeMonoid.toList_mul, List.length_append]; omega
            · have hmem : q' ∈ u.toList := by
                rw [← hab, FreeMonoid.toList_mul]; exact List.mem_append_right _ hq'
              exact Or.inr ⟨q', hmem, hq'1⟩
      rw [← FreeMonoid.ofList_toList w]; exact hdecomp_list w.toList ⟨q, hq, hq1⟩

/-- **Augmented-endomorphism convention witness for Theorem 8.14 (`main.tex:1249-1266`)**:
Under `Defs.lean`'s augmented $G$-graded endomorphism definition of `IsGradedTSpace`
(`IsAugmentedGradedEndo`, which keeps `C_G(A)` a $T_G$-space uniformly including `n = 1`),
requiring non-empty single variables `z₁, z₂ ∈ ⋃_{g ∈ ℤ_p} X_g` (`main.tex:1264-1265`) omits
the degree-`0` commutator `ι K (e 0, 1) * ι K (e 1, 1) - ι K (e 1, 1) * ι K (e 0, 1)` from
`gradedTSpaceSpan K (zpCentralGenSetLiteral K X p)` (where `zpCentralGenSetLiteral` already
incorporates Lemma 8.8's non-neutral guard in `(10)`). By contrast, under unital
$\mathbb{Z}_p$-graded endomorphisms, `C_{ℤ_p}(M_p(K))` is invariant for every prime `p ≥ 2`
and sending `z₁, z₂ ∈ X_0` to `1` recovers unmultiplied `(8)–(9)` directly (while `(10)`
still genuinely requires $\alpha(x_i) \neq 0$ from Lemma 8.8). -/
theorem felipe23_literal_false {K X : Type*} [CommRing K] [IsDomain K] [Infinite X]
    {p : ℕ} [Fact p.Prime] :
    gradedTSpaceSpan K (zpCentralGenSetLiteral K X p) ≠
      gradedCentralSpace K X (zmodCanonicalGrading K K p) := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hsub : gradedTSpaceSpan K (zpCentralGenSetLiteral K X p) ≤
      twoZeroLenSubmodule K X p := by
    rw [gradedTSpaceSpan_le_iff isGradedTSpace_twoZeroLenSubmodule]; intro f hf
    rw [mem_zpCentralGenSetLiteral_iff] at hf
    rcases hf with ⟨z₁, z₂, x₁, x₂, rfl⟩ | ⟨z₁, z₂, x₁, x₂, x₃, h, _, rfl⟩ | hmono | ⟨x, d, hd, rfl⟩
    · intro w hw
      left
      rw [mul_sub, sub_mul] at hw
      have hterm : ∀ a b c d : X × Multiplicative (ZMod p),
          wordCoeff (ι K a * ι K b * ι K c * ι K d) w ≠ 0 → 4 ≤ w.toList.length := by
        intro a b c d hcw
        have hweq : ι K a * ι K b * ι K c * ι K d =
            wordToPoly K (FreeMonoid.of a * FreeMonoid.of b * FreeMonoid.of c * FreeMonoid.of d) :=
          by simp [wordToPoly_mul]
        rw [hweq, wordCoeff_wordToPoly] at hcw
        have hlist : w.toList = [a, b, c, d] := by by_contra hne; simp [hne] at hcw
        simp [hlist]
      by_cases h1 : wordCoeff (ι K z₁ * (ι K (x₁, 1) * ι K (x₂, 1)) * ι K z₂) w = 0
      · rw [wordCoeff_sub, h1, zero_sub, neg_ne_zero] at hw
        have hlen := hterm z₁ (x₂, 1) (x₁, 1) z₂ (by simpa [mul_assoc] using hw); omega
      · have hlen := hterm z₁ (x₁, 1) (x₂, 1) z₂ (by simpa [mul_assoc] using h1); omega
    · intro w hw
      left
      have hterm : ∀ a b c d e : X × Multiplicative (ZMod p),
          wordCoeff (ι K a * ι K b * ι K c * ι K d * ι K e) w ≠ 0 → 5 ≤ w.toList.length := by
        intro a b c d e hcw
        have hweq : ι K a * ι K b * ι K c * ι K d * ι K e =
            wordToPoly K (FreeMonoid.of a * FreeMonoid.of b * FreeMonoid.of c *
              FreeMonoid.of d * FreeMonoid.of e) := by simp [wordToPoly_mul]
        rw [hweq, wordCoeff_wordToPoly] at hcw
        have hlist : w.toList = [a, b, c, d, e] := by by_contra hne; simp [hne] at hcw
        simp [hlist]
      rw [mul_sub, sub_mul] at hw
      by_cases h1 : wordCoeff (ι K z₁ * (ι K (x₁, h) * ι K (x₂, h⁻¹) * ι K (x₃, h)) *
          ι K z₂) w = 0
      · rw [wordCoeff_sub, h1, zero_sub, neg_ne_zero] at hw
        have hlen := hterm z₁ (x₃, h) (x₂, h⁻¹) (x₁, h) z₂ (by simpa [mul_assoc] using hw); omega
      · have hlen := hterm z₁ (x₁, h) (x₂, h⁻¹) (x₃, h) z₂ (by simpa [mul_assoc] using h1); omega
    · by_cases hp2 : p = 2
      · subst hp2; rw [mem_zpCentralMonomialGenSet_two_iff] at hmono
        have hg1 : (Multiplicative.ofAdd (1 : ZMod 2) : Multiplicative (ZMod 2)) ≠ 1 :=
          fun h ↦ one_ne_zero (Multiplicative.ofAdd.injective h)
        have hz_mem : ∀ z ∈ gradedGrading K X (Multiplicative (ZMod 2))
            (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2))),
            ∀ w ∈ (equivMonoidAlgebraFreeMonoid z).coeff.support, ∃ q ∈ w.toList, q.2 ≠ 1 :=
          fun z hz w hw ↦ ne_one_letter_of_mem_gradedGrading_ne_zero hg1 hz hw
        have hsq_mem : ∀ z ∈ gradedGrading K X (Multiplicative (ZMod 2))
            (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2))),
            z ^ 2 ∈ twoZeroLenSubmodule K X 2 := fun z hz w hw ↦ by
          rw [pow_two, wordCoeff_def, map_mul equivMonoidAlgebraFreeMonoid, MonoidAlgebra.coeff_mul,
            Finsupp.sum] at hw
          obtain ⟨a, ha_mem, hsum_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
          rw [Finsupp.sum] at hsum_ne
          obtain ⟨b, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
          have hab : a * b = w := by by_contra hne; simp [hne] at hterm
          obtain ⟨q, hq, hq1⟩ := hz_mem z hz a ha_mem
          have hmem : q ∈ w.toList := by
            rw [← hab, FreeMonoid.toList_mul]; exact List.mem_append_left _ hq
          exact Or.inr ⟨q, hmem, hq1⟩
        rcases hmono with ⟨z₁, hz₁, rfl⟩ | ⟨z₁, hz₁, z₂, hz₂, rfl⟩
        · exact hsq_mem z₁ hz₁
        · intro w hw
          rw [wordCoeff_def, map_mul equivMonoidAlgebraFreeMonoid, MonoidAlgebra.coeff_mul,
            Finsupp.sum] at hw
          obtain ⟨a, ha_mem, hsum_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
          rw [Finsupp.sum] at hsum_ne
          obtain ⟨b, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
          have hab : a * b = w := by by_contra hne; simp [hne] at hterm
          rcases hsq_mem z₁ hz₁ a (by rw [wordCoeff_def]; exact Finsupp.mem_support_iff.mp ha_mem)
              with ha3 | ⟨q, hq, hq1⟩
          · left; rw [← hab, FreeMonoid.toList_mul, List.length_append]; omega
          · have hmem : q ∈ w.toList := by
              rw [← hab, FreeMonoid.toList_mul]; exact List.mem_append_left _ hq
            exact Or.inr ⟨q, hmem, hq1⟩
      · have hp2' : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm hp2)
        rw [mem_zpCentralMonomialGenSet_of_gt_two_iff hp2'] at hmono
        rcases hmono with ⟨l, x, hl1, _, _, _, rfl⟩
        intro w hw; left
        let L : List (X × Multiplicative (ZMod p)) :=
          ((List.finRange l).map fun i ↦ List.replicate p (x i)).flatten
        have hpoly : ((List.finRange l).map fun i ↦ ι K (x i) ^ p).prod =
            wordToPoly K (FreeMonoid.ofList L) := by
          rw [wordToPoly_ofList]
          simp only [L, List.map_flatten, List.prod_flatten, List.map_map]
          congr 1; exact List.map_congr_left fun i _ ↦ by
            simp [Function.comp_def, List.map_replicate, List.prod_replicate]
        rw [hpoly, wordCoeff_wordToPoly] at hw
        have hw_eq : w.toList = L := by by_contra hne; simp [hne] at hw
        have hmem0 : List.replicate p (x ⟨0, hl1⟩) ∈
            ((List.finRange l).map fun i ↦ List.replicate p (x i)) :=
          List.mem_map.mpr ⟨⟨0, hl1⟩, List.mem_finRange _, rfl⟩
        have hlen_le : ∀ (a : List (X × Multiplicative (ZMod p)))
            (M : List (List (X × Multiplicative (ZMod p)))),
            a ∈ M → a.length ≤ M.flatten.length := fun a M hM ↦ by
          induction M with
          | nil => simp at hM
          | cons hd tl ih =>
            rw [List.flatten_cons, List.length_append]
            rcases List.mem_cons.mp hM with rfl | htl
            · exact Nat.le_add_right _ _
            · exact Nat.le_add_left_of_le (ih htl)
        have h3 : 3 ≤ L.length := by
          calc 3 ≤ p := hp2'
            _ = (List.replicate p (x ⟨0, hl1⟩)).length := (List.length_replicate ..).symm
            _ ≤ L.length := hlen_le _ _ hmem0
        rw [hw_eq]; exact h3
    · rw [cyclicCompletePoly_eq_sum_fin]; refine Submodule.sum_mem _ fun t _ w hw ↦ ?_
      let L : List (X × Multiplicative (ZMod p)) := (List.finRange p).map fun i ↦
        (x (cyclicShiftFin t.1 i), Multiplicative.ofAdd (d (cyclicShiftFin t.1 i)))
      have hpoly : ((List.finRange p).map fun i ↦
          ι K (x (cyclicShiftFin t.1 i), Multiplicative.ofAdd (d (cyclicShiftFin t.1 i)))).prod =
          wordToPoly K (FreeMonoid.ofList L) := by rw [wordToPoly_ofList, List.map_map]; rfl
      rw [hpoly, wordCoeff_wordToPoly] at hw
      have hw_eq : w.toList = L := by by_contra hne; simp [hne] at hw
      by_cases hp2 : p = 2
      · right
        obtain ⟨k₀, hk₀⟩ := hd.surjective (1 : ZMod p)
        dsimp only at hk₀
        have hex_nz : ∃ i₀ : Fin p, d i₀ ≠ 0 := by
          by_contra hall; push Not at hall
          have hsum0 : ∑ i ∈ Finset.Iic k₀, d i = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
          rw [hk₀] at hsum0
          exact one_ne_zero hsum0
        rcases hex_nz with ⟨i₀, hi₀⟩
        have hmem_L : (x i₀, Multiplicative.ofAdd (d i₀)) ∈ L := by
          simp only [L, List.mem_map, List.mem_finRange, true_and]
          exact ⟨(cyclicShiftFin (n := p) t.1).symm i₀, by simp⟩
        exact ⟨(x i₀, Multiplicative.ofAdd (d i₀)), hw_eq ▸ hmem_L,
          fun h1 ↦ hi₀ (Multiplicative.ofAdd.injective h1)⟩
      · left
        have hp3 : 3 ≤ p := lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm hp2)
        have hL_len : L.length = p := by simp [L]
        rw [hw_eq, hL_len]; exact hp3
  let e := Infinite.natEmbedding X
  let f₀ : FreeAlgebra K (X × Multiplicative (ZMod p)) :=
    ι K (e 0, (1 : Multiplicative (ZMod p))) * ι K (e 1, 1) - ι K (e 1, 1) * ι K (e 0, 1)
  have hf₀_mem : f₀ ∈ gradedCentralSpace K X (zmodCanonicalGrading K K p) := by
    rw [mem_gradedCentralSpace_iff]
    refine SatisfiesGradedCentralPoly.of_satisfiesGradedPoly (by simp [f₀]) ?_
    rw [← mem_gradedTIdeal_iff]
    exact commNeutralGenSet_subset_gradedTIdeal_elementary (K := K) (X := X) (S := K)
      (injective_zmodCanonicalTuple p) (mem_commNeutralGenSet_iff.mpr ⟨e 0, e 1, rfl⟩)
  have hf₀_not : f₀ ∉ gradedTSpaceSpan K (zpCentralGenSetLiteral K X p) := fun hmem ↦ by
    let w₀ : FreeMonoid (X × Multiplicative (ZMod p)) :=
      FreeMonoid.of (e 0, 1) * FreeMonoid.of (e 1, 1)
    have hcoeff0 : wordCoeff f₀ w₀ = 1 := by
      have hne : (e 1, (1 : Multiplicative (ZMod p))) ≠ (e 0, 1) := fun h ↦ by
        have := e.injective (congrArg Prod.fst h); omega
      have h1 : f₀ = wordToPoly K w₀ -
          wordToPoly K (FreeMonoid.of (e 1, 1) * FreeMonoid.of (e 0, 1)) := by
        simp [f₀, w₀, wordToPoly_mul]
      rw [h1, wordCoeff_sub, wordCoeff_wordToPoly, wordCoeff_wordToPoly, ite_eq_left rfl,
        ite_eq_right (fun hl ↦ hne (by simpa [w₀] using congrArg List.head? hl)), sub_zero]
    rcases hsub hmem w₀ (by rw [hcoeff0]; exact one_ne_zero) with hw3 | ⟨q, hq, hq1⟩
    · simp [w₀] at hw3
    · simp only [w₀, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.mem_cons,
        List.mem_append, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> exact hq1 rfl
  intro heq; rw [heq] at hf₀_not; exact hf₀_not hf₀_mem

/-- Non-vacuity witness showing that `(ℤ, ℕ, 2)` and `(ℤ, ℕ, 3)` satisfy all standing hypotheses
of `felipe23_literal_false` and `gradedCentralSpace_zmod_eq`. -/
theorem standingHypotheses_zp_theorem_inhabited :
    Nonempty (CommRing ℤ) ∧ IsDomain ℤ ∧ Infinite ℤ ∧ Infinite ℕ ∧
      Fact (Nat.Prime 2) ∧ Fact (Nat.Prime 3) :=
  ⟨⟨inferInstance⟩, inferInstance, inferInstance, inferInstance, ⟨Nat.prime_two⟩,
    ⟨Nat.prime_three⟩⟩

end Felipe23Disproof

end Papers.arxiv_1403_4201
