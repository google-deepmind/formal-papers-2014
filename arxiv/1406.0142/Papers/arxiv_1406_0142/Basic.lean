module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, "Orthogonal basis for
   functions over a slice of the Boolean hypercube", arXiv:1406.0142 (v2),
   https://arxiv.org/abs/1406.0142, DOI: https://doi.org/10.37236/4567. Original paper copyright
   (c) 2014 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Frankl–Graham polynomials and Young's basis (§2–3)

Sequences of length `d` in `[n]` are maps `Fin d → Fin n` (indices and values are 0-based).

* `chiAB A B = ∏ i, (x_{a_i} - x_{b_i})` (Definition 2.2);
* `IsTopSet B`: `B` is increasing and some disjoint sequence `A` satisfies `A < B`
  (Definition 2.3);
* `chiB B = ∑_{A < B} chiAB A B`, the elements of Young's orthogonal basis
  (Definition 3.2);
* `laplacian P = ∑ i, ∂P/∂x_i` and `IsHarmonic` (Definition 2.1).

The main results are that `chiAB A B` and `chiB B` are harmonic multilinear polynomials of pure
degree `d` (the first half of Lemma 2.3).
-/

public section

open MvPolynomial Finset

namespace Papers.arxiv_1406_0142

variable {R : Type*} [CommRing R] {n d : ℕ}

/-- `A < B`: `a_i < b_i` for all `i` (Definition 2.3). -/
def SeqLT (A B : Fin d → Fin n) : Prop := ∀ i, A i < B i

/-- The sequences `A` and `B` are disjoint. -/
def SeqDisjoint (A B : Fin d → Fin n) : Prop := ∀ i j, A i ≠ B j

theorem seqLT_iff {A B : Fin d → Fin n} : SeqLT A B ↔ ∀ i, A i < B i := Iff.rfl

theorem seqDisjoint_iff {A B : Fin d → Fin n} : SeqDisjoint A B ↔ ∀ i j, A i ≠ B j := Iff.rfl

instance (A B : Fin d → Fin n) : Decidable (SeqLT A B) :=
  inferInstanceAs (Decidable (∀ i, A i < B i))

instance (A B : Fin d → Fin n) : Decidable (SeqDisjoint A B) :=
  inferInstanceAs (Decidable (∀ i j, A i ≠ B j))

/-- A *top set* (Definition 2.3): an increasing sequence `B` such that some sequence
`A` of distinct elements, disjoint from `B`, satisfies `A < B`. -/
def IsTopSet (B : Fin d → Fin n) : Prop :=
  StrictMono B ∧ ∃ A : Fin d → Fin n, Function.Injective A ∧ SeqDisjoint A B ∧ SeqLT A B

/-- The Frankl–Graham polynomial `χ_{A,B} = ∏ i, (x_{a_i} - x_{b_i})`. -/
noncomputable def chiAB (A B : Fin d → Fin n) : MvPolynomial (Fin n) R :=
  ∏ i, (X (A i) - X (B i))

theorem isTopSet_def {B : Fin d → Fin n} : IsTopSet B ↔
    StrictMono B ∧ ∃ A : Fin d → Fin n, Function.Injective A ∧ SeqDisjoint A B ∧ SeqLT A B :=
  Iff.rfl

theorem chiAB_def (A B : Fin d → Fin n) :
    (chiAB A B : MvPolynomial (Fin n) R) = ∏ i, (X (A i) - X (B i)) := by
  rw [chiAB]

/-- The sequences `A ∈ S_{n,d}` (distinct entries) disjoint from `B` with `A < B`. -/
def lowerSeqs (B : Fin d → Fin n) : Finset (Fin d → Fin n) :=
  {A | Function.Injective A ∧ SeqDisjoint A B ∧ SeqLT A B}

theorem mem_lowerSeqs {A B : Fin d → Fin n} :
    A ∈ lowerSeqs B ↔ Function.Injective A ∧ SeqDisjoint A B ∧ SeqLT A B := by
  simp [lowerSeqs]

/-- The element `χ_B = ∑_{A < B} χ_{A,B}` of Young's orthogonal basis
(Definition 3.2). -/
noncomputable def chiB (B : Fin d → Fin n) : MvPolynomial (Fin n) R :=
  ∑ A ∈ lowerSeqs B, chiAB A B

theorem chiB_def (B : Fin d → Fin n) :
    (chiB B : MvPolynomial (Fin n) R) = ∑ A ∈ lowerSeqs B, chiAB A B := by
  rw [chiB]

/-- The operator `P ↦ ∑ i, ∂P/∂x_i`. -/
noncomputable def laplacian (P : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  ∑ i, pderiv i P

/-- A polynomial is *multilinear* if every variable appears with degree at most `1`. -/
def IsMultilinear (P : MvPolynomial (Fin n) R) : Prop := ∀ i, degreeOf i P ≤ 1

/-- A *harmonic multilinear polynomial* (Definition 2.1): a multilinear polynomial
`P` with `∑ i, ∂P/∂x_i = 0`. -/
def IsHarmonic (P : MvPolynomial (Fin n) R) : Prop := IsMultilinear P ∧ laplacian P = 0

theorem laplacian_def (P : MvPolynomial (Fin n) R) :
    laplacian P = ∑ i, pderiv i P := by
  rw [laplacian]

theorem isMultilinear_def (P : MvPolynomial (Fin n) R) :
    IsMultilinear P ↔ ∀ i, degreeOf i P ≤ 1 := Iff.rfl

theorem isHarmonic_def (P : MvPolynomial (Fin n) R) :
    IsHarmonic P ↔ IsMultilinear P ∧ laplacian P = 0 := Iff.rfl

theorem laplacian_C (c : R) : laplacian (C c : MvPolynomial (Fin n) R) = 0 := by
  simp [laplacian]

theorem isMultilinear_zero : IsMultilinear (0 : MvPolynomial (Fin n) R) := fun i ↦ by
  simp [degreeOf_zero]

theorem isMultilinear_add {P Q : MvPolynomial (Fin n) R}
    (hP : IsMultilinear P) (hQ : IsMultilinear Q) : IsMultilinear (P + Q) := fun i ↦
  (degreeOf_add_le i P Q).trans (max_le (hP i) (hQ i))

theorem isMultilinear_smul (c : R) {P : MvPolynomial (Fin n) R}
    (hP : IsMultilinear P) : IsMultilinear (c • P) := fun i ↦ by
  rw [smul_eq_C_mul]
  calc degreeOf i (C c * P) ≤ degreeOf i (C c) + degreeOf i P := degreeOf_mul_le i (C c) P
    _ = degreeOf i P := by simp [degreeOf_C]
    _ ≤ 1 := hP i

theorem isHarmonic_zero : IsHarmonic (0 : MvPolynomial (Fin n) R) :=
  ⟨isMultilinear_zero, by simp [laplacian]⟩

theorem isHarmonic_add {P Q : MvPolynomial (Fin n) R}
    (hP : IsHarmonic P) (hQ : IsHarmonic Q) : IsHarmonic (P + Q) := by
  refine ⟨isMultilinear_add hP.1 hQ.1, ?_⟩
  have : laplacian (P + Q) = laplacian P + laplacian Q := by simp [laplacian, sum_add_distrib]
  rw [this, hP.2, hQ.2, add_zero]

theorem isHarmonic_smul (c : R) {P : MvPolynomial (Fin n) R}
    (hP : IsHarmonic P) : IsHarmonic (c • P) := by
  refine ⟨isMultilinear_smul c hP.1, ?_⟩
  simp only [laplacian, smul_eq_C_mul, Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero,
    add_zero]
  rw [← Finset.mul_sum, ← laplacian, hP.2, mul_zero]

theorem laplacian_add (P Q : MvPolynomial (Fin n) R) :
    laplacian (P + Q) = laplacian P + laplacian Q := by
  simp [laplacian, sum_add_distrib]

theorem laplacian_mul (P Q : MvPolynomial (Fin n) R) :
    laplacian (P * Q) = P * laplacian Q + Q * laplacian P := by
  simp [laplacian, Derivation.leibniz, sum_add_distrib, mul_sum]

theorem laplacian_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) R) :
    laplacian (∑ j ∈ s, f j) = ∑ j ∈ s, laplacian (f j) := by
  simp only [laplacian, map_sum]
  exact sum_comm

theorem laplacian_X_sub_X (a b : Fin n) : laplacian (X a - X b : MvPolynomial (Fin n) R) = 0 := by
  simp [laplacian, pderiv_X, Pi.single_apply]

theorem laplacian_prod_eq_zero {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) R)
    (h : ∀ j ∈ s, laplacian (f j) = 0) : laplacian (∏ j ∈ s, f j) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [laplacian]
  | insert a s ha ih =>
    rw [prod_insert ha, laplacian_mul, h a (mem_insert_self a s),
      ih fun j hj ↦ h j (mem_insert_of_mem hj)]
    simp

/-- `χ_{A,B}` is annihilated by `∑ i, ∂/∂x_i` (Lemma 2.3). -/
theorem laplacian_chiAB (A B : Fin d → Fin n) :
    laplacian (chiAB A B : MvPolynomial (Fin n) R) = 0 :=
  laplacian_prod_eq_zero _ _ fun _ _ ↦ laplacian_X_sub_X _ _

/-- `χ_B` is annihilated by `∑ i, ∂/∂x_i`. -/
theorem laplacian_chiB (B : Fin d → Fin n) : laplacian (chiB B : MvPolynomial (Fin n) R) = 0 := by
  rw [chiB, laplacian_sum]
  exact sum_eq_zero fun _ _ ↦ laplacian_chiAB _ _

/-- `χ_{A,B}` has pure degree `d`. -/
theorem isHomogeneous_chiAB (A B : Fin d → Fin n) :
    (chiAB A B : MvPolynomial (Fin n) R).IsHomogeneous d := by
  have := IsHomogeneous.prod (univ : Finset (Fin d)) (fun i ↦ (X (A i) - X (B i) :
    MvPolynomial (Fin n) R)) (fun _ ↦ 1) fun _ _ ↦ (isHomogeneous_X _ _).sub (isHomogeneous_X _ _)
  simpa [chiAB] using this

/-- `χ_B` has pure degree `d`. -/
theorem isHomogeneous_chiB (B : Fin d → Fin n) :
    (chiB B : MvPolynomial (Fin n) R).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun _ _ ↦ isHomogeneous_chiAB _ _

theorem degreeOf_X_le (i j : Fin n) :
    degreeOf i (X j : MvPolynomial (Fin n) R) ≤ if i = j then 1 else 0 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · simp [Subsingleton.elim (X j : MvPolynomial (Fin n) R) 0, degreeOf_zero]
  · rw [degreeOf_X]

/-- `χ_{A,B}` is multilinear when `A` and `B` are disjoint sequences of distinct elements. -/
theorem isMultilinear_chiAB {A B : Fin d → Fin n} (hA : Function.Injective A)
    (hB : Function.Injective B) (hAB : SeqDisjoint A B) :
    IsMultilinear (chiAB A B : MvPolynomial (Fin n) R) := by
  intro j
  calc degreeOf j (chiAB A B : MvPolynomial (Fin n) R)
      ≤ ∑ i, degreeOf j (X (A i) - X (B i) : MvPolynomial (Fin n) R) := degreeOf_prod_le _ _ _
    _ ≤ ∑ i, if A i = j ∨ B i = j then 1 else 0 := by
        refine sum_le_sum fun i _ ↦ (degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
        · refine (degreeOf_X_le _ _).trans ?_
          split_ifs <;> simp_all [eq_comm]
        · refine (degreeOf_X_le _ _).trans ?_
          split_ifs <;> simp_all [eq_comm]
    _ = #{i | A i = j ∨ B i = j} := by rw [card_filter]
    _ ≤ 1 := by
        refine card_le_one.mpr fun i hi i' hi' ↦ ?_
        simp only [mem_filter, mem_univ, true_and] at hi hi'
        rcases hi with hi | hi <;> rcases hi' with hi' | hi'
        · exact hA (hi.trans hi'.symm)
        · exact absurd (hi.trans hi'.symm) (hAB i i')
        · exact absurd (hi'.trans hi.symm) (hAB i' i)
        · exact hB (hi.trans hi'.symm)

theorem isMultilinear_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) R)
    (h : ∀ j ∈ s, IsMultilinear (f j)) : IsMultilinear (∑ j ∈ s, f j) := fun i ↦
  (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j hj ↦ h j hj i)

/-- **Lemma 2.3 (harmonicity).** For disjoint sequences `A`, `B` of distinct
elements, `χ_{A,B}` is a harmonic multilinear polynomial of pure degree `d`. -/
theorem isHarmonic_chiAB {A B : Fin d → Fin n} (hA : Function.Injective A)
    (hB : Function.Injective B) (hAB : SeqDisjoint A B) :
    IsHarmonic (chiAB A B : MvPolynomial (Fin n) R) ∧
      (chiAB A B : MvPolynomial (Fin n) R).IsHomogeneous d :=
  ⟨⟨isMultilinear_chiAB hA hB hAB, laplacian_chiAB A B⟩, isHomogeneous_chiAB A B⟩

/-- For a top set `B`, `χ_B` is a harmonic multilinear polynomial of pure degree `d`, i.e.
`χ_B ∈ Ĥ_{n,d}` (proof of Theorem 3.1). -/
theorem isHarmonic_chiB {B : Fin d → Fin n} (hB : IsTopSet B) :
    IsHarmonic (chiB B : MvPolynomial (Fin n) R) ∧
      (chiB B : MvPolynomial (Fin n) R).IsHomogeneous d := by
  refine ⟨⟨isMultilinear_sum _ _ fun A hA ↦ ?_, laplacian_chiB B⟩, isHomogeneous_chiB B⟩
  obtain ⟨hAi, hAB, -⟩ := mem_lowerSeqs.mp hA
  exact isMultilinear_chiAB hAi hB.1.injective hAB

end Papers.arxiv_1406_0142
