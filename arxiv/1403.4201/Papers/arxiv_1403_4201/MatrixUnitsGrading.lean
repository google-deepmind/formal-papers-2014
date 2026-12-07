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

public import Papers.arxiv_1403_4201.SilvaReduction

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Section 7: Matrix-Units Graded Identities of $M_n(K)$ over an Infinite Integral Domain

Formalization of Section 7 (`main.tex:877-946`) of Luís Felipe Gonçalves Fonseca, *Graded
polynomial identities and central polynomials of matrices over an infinite integral domain*
(`arXiv:1403.4201v6`):

1. **Definition 7.1 (`main.tex:882-891`)**: Semigroup $MU_n$ (`MatrixUnitSemigroup`),
   `muMatrixGrading` on $M_n(S)$ (`DirectSum.Decomposition`, `IsSemigroupGraded`), and
   $T_{MU_n}$-ideals (`semigroupWordDeg`, `IsSemigroupGradedValuation`,
   `SatisfiesSemigroupGradedPoly`, `semigroupGradedTIdeal`, `IsSemigroupGradedEndo`,
   `IsSemigroupGradedTIdeal`, `semigroupGradedTIdealSpan`).
2. **Generators `(5)`--`(7)` and $J_{MU_n}$ (`main.tex:897-909`)**: `muGen5Set`, `muGen6Set`,
   `muGen7Set`, and `idealJMU` (using `x_{ii}y_{ii} - y_{ii}x_{ii}` of line `901`, vs. the
   `y_{jj}` typo in `main.tex:937`).
3. **Definition 7.3 (`main.tex:911-927`)**: $\Omega_1 = K[W]$ (`Omega1`), `muGenericMatrix`,
   $R_1$ (`muGenericSubalgebra`, `muGenericSubalgebraGrading`), `evalGenericMU`,
   `muSpecializationHom`, and multihomogeneity of $T_{MU_n}(R_1)$.
4. **Theorems 7.4 and 7.2 (`main.tex:897-905, 934-943`)**: $T_{MU_n}(R_1) = J_{MU_n}$
   (`semigroupGradedTIdeal_muGeneric_eq_idealJMU`), $T_{MU_n}(M_n(K)) = J_{MU_n}$
   (`semigroupGradedTIdeal_matrix_eq_idealJMU`), and the characteristic-zero field corollary
   (`semigroupGradedTIdeal_matrix_eq_idealJMU_of_charZero`) for `[NeZero n]`.
-/

public section

namespace Papers.arxiv_1403_4201

open FreeAlgebra

/-! ### 1. Definition 7.1 (`MU_n`) and `muMatrixGrading` -/

section MatrixUnitSemigroupDef

/-- Definition 7.1 (`main.tex:882-891`): Semigroup $MU_n = (\widehat{n} \times \widehat{n})
\cup \{0\}$ of matrix units of class $n$. -/
inductive MatrixUnitSemigroup (n : ℕ) : Type
  | zero : MatrixUnitSemigroup n
  | unit (i j : Fin n) : MatrixUnitSemigroup n
  deriving DecidableEq

namespace MatrixUnitSemigroup

/-- Multiplication on `MatrixUnitSemigroup n` (`main.tex:887-890`). -/
protected def mul {n : ℕ} :
    MatrixUnitSemigroup n → MatrixUnitSemigroup n → MatrixUnitSemigroup n
  | .zero, _ | _, .zero => .zero
  | .unit i j, .unit k l => if j = k then .unit i l else .zero

/-- `SemigroupWithZero` instance on `MatrixUnitSemigroup n`. -/
instance instSemigroupWithZero (n : ℕ) : SemigroupWithZero (MatrixUnitSemigroup n) where
  zero := .zero
  mul := MatrixUnitSemigroup.mul
  zero_mul s := by cases s <;> rfl
  mul_zero s := by cases s <;> rfl
  mul_assoc a b c := by
    cases a with
    | zero => cases b <;> cases c <;> rfl
    | unit i j => cases b with
      | zero => cases c <;> rfl
      | unit k l => cases c with
        | zero =>
          change MatrixUnitSemigroup.mul (MatrixUnitSemigroup.mul (.unit i j) (.unit k l))
              .zero =
            MatrixUnitSemigroup.mul (.unit i j) (MatrixUnitSemigroup.mul (.unit k l) .zero)
          by_cases h1 : j = k <;> simp [MatrixUnitSemigroup.mul, h1]
        | unit p q =>
          change MatrixUnitSemigroup.mul (MatrixUnitSemigroup.mul (.unit i j) (.unit k l))
              (.unit p q) =
            MatrixUnitSemigroup.mul (.unit i j) (MatrixUnitSemigroup.mul (.unit k l) (.unit p q))
          by_cases h1 : j = k <;> by_cases h2 : l = p <;>
            simp [MatrixUnitSemigroup.mul, h1, h2]

/-- Characterization of `0 : MatrixUnitSemigroup n`. -/
theorem zero_eq (n : ℕ) : (0 : MatrixUnitSemigroup n) = .zero := by rfl

/-- Simplification of the constructor `MatrixUnitSemigroup.zero` to `0`. -/
theorem zero_constructor_eq (n : ℕ) : (.zero : MatrixUnitSemigroup n) = 0 := by rfl

/-- Multiplication formula on two matrix units in `MatrixUnitSemigroup n`. -/
@[simp] theorem unit_mul_unit {n : ℕ} (i j k l : Fin n) :
    unit i j * unit k l = if j = k then unit i l else 0 := by rfl

private lemma unit_mul_unit_self {n : ℕ} (i j l : Fin n) :
    unit i j * unit j l = unit i l := by simp

end MatrixUnitSemigroup
end MatrixUnitSemigroupDef

section MatrixGrading

variable {K S A : Type*} [CommSemiring K] [Semiring S] [Algebra K S] [Semiring A] [Algebra K A]

/-- Multiplicative compatibility for a family of $K$-submodules indexed by a semigroup $T$. -/
def IsSemigroupGraded {T : Type*} [Mul T] (𝒜 : T → Submodule K A) : Prop :=
  ∀ s₁ s₂ : T, ∀ a ∈ 𝒜 s₁, ∀ b ∈ 𝒜 s₂, a * b ∈ 𝒜 (s₁ * s₂)

/-- Definitional expansion of `IsSemigroupGraded`. -/
theorem isSemigroupGraded_def {T : Type*} [Mul T] (𝒜 : T → Submodule K A) :
    IsSemigroupGraded 𝒜 = ∀ s₁ s₂ : T, ∀ a ∈ 𝒜 s₁, ∀ b ∈ 𝒜 s₂, a * b ∈ 𝒜 (s₁ * s₂) := by rfl

/-- Characterization of `IsSemigroupGraded`. -/
@[simp] theorem isSemigroupGraded_iff {T : Type*} [Mul T] {𝒜 : T → Submodule K A} :
    IsSemigroupGraded 𝒜 ↔ ∀ s₁ s₂ : T, ∀ a ∈ 𝒜 s₁, ∀ b ∈ 𝒜 s₂, a * b ∈ 𝒜 (s₁ * s₂) := by rfl

private lemma matrix_single_mul_single {n : ℕ} (i j k l : Fin n) (r s : S) :
    Matrix.single i j r * Matrix.single k l s =
      if j = k then Matrix.single i l (r * s) else 0 := by
  by_cases h : j = k <;> simp [h, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne]

variable (K S) in
/-- The natural $MU_n$-grading on $M_n(S)$ (`main.tex:879-881`). -/
def muMatrixGrading (n : ℕ) : MatrixUnitSemigroup n → Submodule K (Matrix (Fin n) (Fin n) S)
  | .zero => ⊥
  | .unit i j =>
    { carrier := {M : Matrix (Fin n) (Fin n) S | ∀ a b : Fin n, (a ≠ i ∨ b ≠ j) → M a b = 0}
      zero_mem' := fun _ _ _ ↦ rfl
      add_mem' := fun hA hB a b hab ↦ by simp [hA a b hab, hB a b hab]
      smul_mem' := fun c _ hA a b hab ↦ by simp [hA a b hab] }

/-- The degree-`0` component of `muMatrixGrading K S n` is `⊥`. -/
@[simp] theorem muMatrixGrading_zero (n : ℕ) : muMatrixGrading K S n 0 = ⊥ := by rfl

/-- Membership in the degree-`0` component of `muMatrixGrading K S n`. -/
theorem mem_muMatrixGrading_zero_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) S} :
    M ∈ muMatrixGrading K S n 0 ↔ M = 0 := Submodule.mem_bot K

/-- Membership in the `(i, j)`-component of `muMatrixGrading K S n`. -/
@[simp] theorem mem_muMatrixGrading_unit_iff {n : ℕ} {i j : Fin n}
    {M : Matrix (Fin n) (Fin n) S} : M ∈ muMatrixGrading K S n (.unit i j) ↔
      ∀ a b : Fin n, (a ≠ i ∨ b ≠ j) → M a b = 0 := by rfl

/-- Every matrix unit `Matrix.single i j s` belongs to `muMatrixGrading K S n (.unit i j)`. -/
theorem single_mem_muMatrixGrading {n : ℕ} (i j : Fin n) (s : S) :
    Matrix.single i j s ∈ muMatrixGrading K S n (.unit i j) := fun _ _ hab ↦ by
  rcases hab with ha | hb <;> simp [Ne.symm ‹_›]

/-- Characterization of the `(i, j)`-component as scalar multiples `Matrix.single i j s`. -/
theorem mem_muMatrixGrading_unit_iff_exists_single {n : ℕ} {i j : Fin n}
    {M : Matrix (Fin n) (Fin n) S} :
    M ∈ muMatrixGrading K S n (.unit i j) ↔ ∃ s : S, M = Matrix.single i j s := by
  refine ⟨fun hM ↦ ⟨M i j, ?_⟩, fun ⟨s, h⟩ ↦ h ▸ single_mem_muMatrixGrading i j s⟩
  ext a b; by_cases h : a = i ∧ b = j
  · rcases h with ⟨rfl, rfl⟩; simp
  · rw [not_and_or] at h; rw [hM a b h]; rcases h with ha | hb <;> simp [Ne.symm ‹_›]

/-- Multiplicative compatibility of `muMatrixGrading K S n` with `MatrixUnitSemigroup n`. -/
theorem isSemigroupGraded_muMatrixGrading (n : ℕ) :
    IsSemigroupGraded (muMatrixGrading K S n) := by
  intro s₁ s₂ A hA B hB; cases s₁ with
  | zero => rw [mem_muMatrixGrading_zero_iff.mp hA, zero_mul]; simp
  | unit i j => cases s₂ with
    | zero => rw [mem_muMatrixGrading_zero_iff.mp hB, mul_zero]; simp
    | unit k l =>
      obtain ⟨r, rfl⟩ := mem_muMatrixGrading_unit_iff_exists_single.mp hA
      obtain ⟨s, rfl⟩ := mem_muMatrixGrading_unit_iff_exists_single.mp hB
      rw [matrix_single_mul_single, MatrixUnitSemigroup.unit_mul_unit]
      split_ifs; exacts [single_mem_muMatrixGrading i l (r * s), Submodule.zero_mem _]

/-- Direct-sum decomposition map of $M_n(S)$ over `MatrixUnitSemigroup n`. -/
noncomputable def muDecompose (n : ℕ) (M : Matrix (Fin n) (Fin n) S) :
    DirectSum (MatrixUnitSemigroup n) (fun s ↦ muMatrixGrading K S n s) :=
  ∑ i : Fin n, ∑ j : Fin n, DirectSum.of (fun s ↦ muMatrixGrading K S n s) (.unit i j)
    ⟨Matrix.single i j (M i j), single_mem_muMatrixGrading i j (M i j)⟩

private lemma muDecompose_zero (n : ℕ) : muDecompose (K := K) (S := S) n 0 = 0 :=
  Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
    (congr_arg _ (Subtype.ext (by simp))).trans (map_zero _)

private lemma muDecompose_add (n : ℕ) (M N : Matrix (Fin n) (Fin n) S) :
    muDecompose (K := K) (S := S) n (M + N) = muDecompose n M + muDecompose n N := by
  simp only [muDecompose, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [← map_add]; exact congr_arg _ (Subtype.ext (by simp [Matrix.single_add]))

/-- Direct-sum decomposition of $M_n(S)$ over `MatrixUnitSemigroup n`. -/
noncomputable instance instDecompositionMuMatrixGrading (n : ℕ) :
    DirectSum.Decomposition (muMatrixGrading K S n) where
  decompose' := muDecompose (K := K) n
  left_inv M := by
    simp only [muDecompose, map_sum, DirectSum.coeAddMonoidHom_of]; ext a b
    simp only [Matrix.sum_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single a (fun _ _ hi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi])
        (fun ha ↦ absurd (Finset.mem_univ _) ha),
      Finset.sum_eq_single b (fun _ _ hj ↦ by simp [hj]) (fun hb ↦ absurd (Finset.mem_univ _) hb)]
    simp
  right_inv d := by
    induction d using DirectSum.induction_on with
    | zero => rw [map_zero, muDecompose_zero]
    | of s x =>
      rcases x with ⟨M, hM⟩; rw [DirectSum.coeAddMonoidHom_of]; cases s with
      | zero =>
        obtain rfl : M = 0 := mem_muMatrixGrading_zero_iff.mp hM
        exact (muDecompose_zero (K := K) (S := S) n).trans (map_zero _).symm
      | unit i₀ j₀ =>
        obtain ⟨r, rfl⟩ := mem_muMatrixGrading_unit_iff_exists_single.mp hM
        rw [muDecompose, Finset.sum_eq_single i₀ _ (fun hi ↦ absurd (Finset.mem_univ _) hi),
          Finset.sum_eq_single j₀ _ (fun hj ↦ absurd (Finset.mem_univ _) hj)]
        · simp
        · exact fun j _ hjb ↦ (congr_arg _ (Subtype.ext (by simp [Ne.symm hjb]))).trans
            (map_zero _)
        · exact fun i _ hia ↦ Finset.sum_eq_zero fun j _ ↦
            (congr_arg _ (Subtype.ext (by simp [Ne.symm hia]))).trans (map_zero _)
    | add a b ha hb => rw [map_add, muDecompose_add, ha, hb]

end MatrixGrading

/-! ### 2. Semigroup-graded polynomials, $T_{MU_n}$-ideals, and $J_{MU_n}$ -/

section SemigroupGradedValuationDefs

variable {K X T A : Type*} [CommRing K] [Ring A] [Algebra K A]

/-- A valuation `v : X × T → A` is semigroup-graded on `𝒜` if `v (x, s) ∈ 𝒜 s`. -/
def IsSemigroupGradedValuation (𝒜 : T → Submodule K A) (v : X × T → A) : Prop :=
  ∀ (x : X) (s : T), v (x, s) ∈ 𝒜 s

/-- Definitional expansion of `IsSemigroupGradedValuation`. -/
theorem isSemigroupGradedValuation_def (𝒜 : T → Submodule K A) (v : X × T → A) :
    IsSemigroupGradedValuation 𝒜 v = ∀ (x : X) (s : T), v (x, s) ∈ 𝒜 s := by rfl

/-- Characterization of `IsSemigroupGradedValuation`. -/
@[simp] theorem isSemigroupGradedValuation_iff {𝒜 : T → Submodule K A} {v : X × T → A} :
    IsSemigroupGradedValuation 𝒜 v ↔ ∀ (x : X) (s : T), v (x, s) ∈ 𝒜 s := by rfl

variable (K) in
/-- `f` is a $T$-graded polynomial identity of `𝒜` if `FreeAlgebra.lift K v f = 0` for all
semigroup-graded valuations `v`. -/
def SatisfiesSemigroupGradedPoly (𝒜 : T → Submodule K A) (f : FreeAlgebra K (X × T)) : Prop :=
  ∀ v : X × T → A, IsSemigroupGradedValuation 𝒜 v → FreeAlgebra.lift K v f = 0

/-- Definitional expansion of `SatisfiesSemigroupGradedPoly`. -/
theorem satisfiesSemigroupGradedPoly_def (𝒜 : T → Submodule K A) (f : FreeAlgebra K (X × T)) :
    SatisfiesSemigroupGradedPoly K 𝒜 f =
      ∀ v : X × T → A, IsSemigroupGradedValuation 𝒜 v → FreeAlgebra.lift K v f = 0 := by rfl

/-- Characterization of `SatisfiesSemigroupGradedPoly`. -/
@[simp] theorem satisfiesSemigroupGradedPoly_iff {𝒜 : T → Submodule K A}
    {f : FreeAlgebra K (X × T)} : SatisfiesSemigroupGradedPoly K 𝒜 f ↔
      ∀ v : X × T → A, IsSemigroupGradedValuation 𝒜 v → FreeAlgebra.lift K v f = 0 := by rfl

variable (K X) in
/-- The two-sided ideal $T_T(A)$ of all semigroup-graded polynomial identities of `𝒜`. -/
def semigroupGradedTIdeal (𝒜 : T → Submodule K A) : TwoSidedIdeal (FreeAlgebra K (X × T)) :=
  TwoSidedIdeal.mk' {f : FreeAlgebra K (X × T) | SatisfiesSemigroupGradedPoly K 𝒜 f}
    (fun _ _ ↦ map_zero _) (fun hf hg v hv ↦ by rw [map_add, hf v hv, hg v hv, add_zero])
    (fun hf v hv ↦ by rw [map_neg, hf v hv, neg_zero])
    (fun hf v hv ↦ by rw [map_mul, hf v hv, mul_zero])
    (fun hf v hv ↦ by rw [map_mul, hf v hv, zero_mul])

/-- Carrier characterization of `semigroupGradedTIdeal`. -/
theorem semigroupGradedTIdeal_def (𝒜 : T → Submodule K A) :
    (semigroupGradedTIdeal K X 𝒜 : Set (FreeAlgebra K (X × T))) =
      {f : FreeAlgebra K (X × T) | SatisfiesSemigroupGradedPoly K 𝒜 f} :=
  TwoSidedIdeal.coe_mk' _ _ _ _ _ _

/-- Membership characterization for `semigroupGradedTIdeal`. -/
@[simp] theorem mem_semigroupGradedTIdeal_iff {𝒜 : T → Submodule K A}
    {f : FreeAlgebra K (X × T)} : f ∈ semigroupGradedTIdeal K X 𝒜 ↔
      SatisfiesSemigroupGradedPoly K 𝒜 f := by simp [semigroupGradedTIdeal]

end SemigroupGradedValuationDefs

section SemigroupGradedIdentities

variable {K X T A : Type*} [CommRing K] [SemigroupWithZero T] [Ring A] [Algebra K A]

/-- Semigroup degree of a word `w : FreeMonoid (X × T)` (`0` on `1`). -/
def semigroupWordDeg (w : FreeMonoid (X × T)) : T :=
  match w.toList with | [] => 0 | p :: ps => ps.foldl (fun acc q ↦ acc * q.2) p.2

/-- Definitional expansion of `semigroupWordDeg`. -/
theorem semigroupWordDeg_def (w : FreeMonoid (X × T)) : semigroupWordDeg w =
    match w.toList with | [] => 0 | p :: ps => ps.foldl (fun acc q ↦ acc * q.2) p.2 := by rfl

/-- The empty word has `semigroupWordDeg = 0`. -/
@[simp] theorem semigroupWordDeg_one : semigroupWordDeg (1 : FreeMonoid (X × T)) = 0 := by rfl

/-- A single-letter word `(x, s)` has `semigroupWordDeg = s`. -/
@[simp] theorem semigroupWordDeg_of (p : X × T) :
    semigroupWordDeg (FreeMonoid.of p) = p.2 := by rfl

private lemma foldl_mul_snd (a b : T) (l : List (X × T)) :
    l.foldl (fun acc q ↦ acc * q.2) (a * b) = a * l.foldl (fun acc q ↦ acc * q.2) b := by
  induction l generalizing a b with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, mul_assoc]; exact ih a (b * x.2)

/-- For non-empty words `u ≠ 1` and `v ≠ 1`, `semigroupWordDeg` is multiplicative. -/
theorem semigroupWordDeg_mul {u v : FreeMonoid (X × T)} (hu : u ≠ 1) (hv : v ≠ 1) :
    semigroupWordDeg (u * v) = semigroupWordDeg u * semigroupWordDeg v := by
  cases hu_l : u.toList with
  | nil => exact absurd (FreeMonoid.ext hu_l) hu
  | cons a as => cases hv_l : v.toList with
    | nil => exact absurd (FreeMonoid.ext hv_l) hv
    | cons b bs =>
      have huv : (u * v).toList = a :: (as ++ b :: bs) := by
        rw [FreeMonoid.toList_mul, hu_l, hv_l, List.cons_append]
      simp [semigroupWordDeg_def, huv, hu_l, hv_l, List.foldl_append, foldl_mul_snd]

private lemma list_prod_mem_of_isSemigroupGradedValuation {𝒜 : T → Submodule K A}
    (h𝒜 : IsSemigroupGraded 𝒜) {v : X × T → A} (hv : IsSemigroupGradedValuation 𝒜 v)
    (p : X × T) (l : List (X × T)) :
    ((p :: l).map v).prod ∈ 𝒜 (l.foldl (fun acc q ↦ acc * q.2) p.2) := by
  induction l generalizing p with
  | nil => simpa using hv p.1 p.2
  | cons q qs ih =>
    rw [List.map_cons, List.prod_cons, List.foldl_cons, foldl_mul_snd]
    exact h𝒜 p.2 _ (v p) (hv p.1 p.2) ((q :: qs).map v).prod (ih q)

/-- Any semigroup-graded valuation maps `w ≠ 1` into `𝒜 (semigroupWordDeg w)`. -/
theorem lift_wordToPoly_mem_of_ne_one {𝒜 : T → Submodule K A} (h𝒜 : IsSemigroupGraded 𝒜)
    {v : X × T → A} (hv : IsSemigroupGradedValuation 𝒜 v) {w : FreeMonoid (X × T)} (hw : w ≠ 1) :
    FreeAlgebra.lift K v (wordToPoly K w) ∈ 𝒜 (semigroupWordDeg w) := by
  rw [lift_wordToPoly]; cases h : w.toList with
  | nil => exact absurd (FreeMonoid.ext h) hw
  | cons p ps =>
    rw [semigroupWordDeg_def, h]; exact list_prod_mem_of_isSemigroupGradedValuation h𝒜 hv p ps

/-- An endomorphism `φ` is semigroup-graded if every generator `(x, s)` maps to a zero-constant
polynomial supported in semigroup degree `s`. -/
def IsSemigroupGradedEndo (φ : FreeAlgebra K (X × T) →ₐ[K] FreeAlgebra K (X × T)) : Prop :=
  (∀ x s, evalZeroAlgHom K (φ (FreeAlgebra.ι K (x, s))) = 0) ∧
    ∀ x s (w : FreeMonoid (X × T)),
      FreeAlgebra.wordCoeff (φ (FreeAlgebra.ι K (x, s))) w ≠ 0 → semigroupWordDeg w = s

/-- Definitional expansion of `IsSemigroupGradedEndo`. -/
theorem isSemigroupGradedEndo_def (φ : FreeAlgebra K (X × T) →ₐ[K] FreeAlgebra K (X × T)) :
    IsSemigroupGradedEndo φ = ((∀ x s, evalZeroAlgHom K (φ (FreeAlgebra.ι K (x, s))) = 0) ∧
      ∀ x s (w : FreeMonoid (X × T)), FreeAlgebra.wordCoeff (φ (FreeAlgebra.ι K (x, s))) w ≠ 0 →
        semigroupWordDeg w = s) := by rfl

/-- Characterization of `IsSemigroupGradedEndo`. -/
@[simp] theorem isSemigroupGradedEndo_iff
    {φ : FreeAlgebra K (X × T) →ₐ[K] FreeAlgebra K (X × T)} :
    IsSemigroupGradedEndo φ ↔ (∀ x s, evalZeroAlgHom K (φ (FreeAlgebra.ι K (x, s))) = 0) ∧
      ∀ x s (w : FreeMonoid (X × T)), FreeAlgebra.wordCoeff (φ (FreeAlgebra.ι K (x, s))) w ≠ 0 →
        semigroupWordDeg w = s := by rfl

/-- Composing with an `IsSemigroupGradedEndo` preserves `SatisfiesSemigroupGradedPoly`. -/
theorem SatisfiesSemigroupGradedPoly.comp_endo {𝒜 : T → Submodule K A} (h𝒜 : IsSemigroupGraded 𝒜)
    {φ : FreeAlgebra K (X × T) →ₐ[K] FreeAlgebra K (X × T)} (hφ : IsSemigroupGradedEndo φ)
    {f : FreeAlgebra K (X × T)} (hf : SatisfiesSemigroupGradedPoly K 𝒜 f) :
    SatisfiesSemigroupGradedPoly K 𝒜 (φ f) := by
  intro v hv; let v' : X × T → A := fun p ↦ FreeAlgebra.lift K v (φ (FreeAlgebra.ι K p))
  have hv' : IsSemigroupGradedValuation 𝒜 v' := fun x s ↦ by
    set g := φ (FreeAlgebra.ι K (x, s)); change FreeAlgebra.lift K v g ∈ 𝒜 s
    rw [eq_sum_wordCoeff_list_prod_map_ι g, map_sum]
    refine Submodule.sum_mem (𝒜 s) fun w hw ↦ ?_
    have hw_ne : wordCoeff g w ≠ 0 := by simpa [wordCoeff_def] using Finsupp.mem_support_iff.mp hw
    have hw1 : w ≠ 1 := fun h1 ↦
      hw_ne (h1 ▸ (evalZeroAlgHom_eq_wordCoeff_one g).symm.trans (hφ.1 x s))
    rw [map_smul, ← hφ.2 x s w hw_ne, ← wordToPoly_def]
    exact Submodule.smul_mem _ _ (lift_wordToPoly_mem_of_ne_one h𝒜 hv hw1)
  have hcomp : (FreeAlgebra.lift K v).comp φ = FreeAlgebra.lift K v' :=
    FreeAlgebra.hom_ext (funext fun p ↦ by simp [v'])
  rw [← AlgHom.comp_apply, hcomp]; exact hf v' hv'

/-- A two-sided ideal `I` is a $T_T$-ideal if it is invariant under semigroup-graded
endomorphisms. -/
def IsSemigroupGradedTIdeal (I : TwoSidedIdeal (FreeAlgebra K (X × T))) : Prop :=
  ∀ φ : FreeAlgebra K (X × T) →ₐ[K] FreeAlgebra K (X × T),
    IsSemigroupGradedEndo φ → ∀ f ∈ I, φ f ∈ I

/-- Definitional expansion of `IsSemigroupGradedTIdeal`. -/
theorem isSemigroupGradedTIdeal_def (I : TwoSidedIdeal (FreeAlgebra K (X × T))) :
    IsSemigroupGradedTIdeal I = ∀ φ : FreeAlgebra K (X × T) →ₐ[K] FreeAlgebra K (X × T),
      IsSemigroupGradedEndo φ → ∀ f ∈ I, φ f ∈ I := by rfl

/-- Characterization of `IsSemigroupGradedTIdeal`. -/
@[simp] theorem isSemigroupGradedTIdeal_iff {I : TwoSidedIdeal (FreeAlgebra K (X × T))} :
    IsSemigroupGradedTIdeal I ↔ ∀ φ : FreeAlgebra K (X × T) →ₐ[K] FreeAlgebra K (X × T),
      IsSemigroupGradedEndo φ → ∀ f ∈ I, φ f ∈ I := by rfl

/-- Arbitrary intersections of $T_T$-ideals are $T_T$-ideals. -/
theorem IsSemigroupGradedTIdeal.sInf {S : Set (TwoSidedIdeal (FreeAlgebra K (X × T)))}
    (hS : ∀ I ∈ S, IsSemigroupGradedTIdeal I) : IsSemigroupGradedTIdeal (sInf S) := by
  intro φ hφ f hf; rw [TwoSidedIdeal.mem_sInf] at hf ⊢; exact fun I hI ↦ hS I hI φ hφ f (hf I hI)

/-- `semigroupGradedTIdeal K X 𝒜` is a $T_T$-ideal whenever `𝒜` is `IsSemigroupGraded`. -/
theorem isSemigroupGradedTIdeal_semigroupGradedTIdeal {𝒜 : T → Submodule K A}
    (h𝒜 : IsSemigroupGraded 𝒜) : IsSemigroupGradedTIdeal (semigroupGradedTIdeal K X 𝒜) :=
  fun _ hφ _ hf ↦
    mem_semigroupGradedTIdeal_iff.mpr ((mem_semigroupGradedTIdeal_iff.mp hf).comp_endo h𝒜 hφ)

variable (K) in
/-- The $T_T$-ideal $\langle S \rangle_{T_T}$ generated by `S`. -/
def semigroupGradedTIdealSpan (S : Set (FreeAlgebra K (X × T))) :
    TwoSidedIdeal (FreeAlgebra K (X × T)) :=
  sInf {I : TwoSidedIdeal (FreeAlgebra K (X × T)) |
    IsSemigroupGradedTIdeal I ∧ S ⊆ (I : Set (FreeAlgebra K (X × T)))}

/-- Definitional expansion of `semigroupGradedTIdealSpan`. -/
theorem semigroupGradedTIdealSpan_def (S : Set (FreeAlgebra K (X × T))) :
    semigroupGradedTIdealSpan K S = sInf {I : TwoSidedIdeal (FreeAlgebra K (X × T)) |
      IsSemigroupGradedTIdeal I ∧ S ⊆ (I : Set (FreeAlgebra K (X × T)))} := by rfl

/-- `semigroupGradedTIdealSpan K S` is a $T_T$-ideal. -/
theorem isSemigroupGradedTIdeal_semigroupGradedTIdealSpan (S : Set (FreeAlgebra K (X × T))) :
    IsSemigroupGradedTIdeal (semigroupGradedTIdealSpan K S) :=
  IsSemigroupGradedTIdeal.sInf fun _ hI ↦ hI.1

/-- Every generator set `S` is contained in `semigroupGradedTIdealSpan K S`. -/
theorem subset_semigroupGradedTIdealSpan {S : Set (FreeAlgebra K (X × T))} :
    S ⊆ (semigroupGradedTIdealSpan K S : Set (FreeAlgebra K (X × T))) := fun _ hf ↦ by
  rw [SetLike.mem_coe, semigroupGradedTIdealSpan_def, TwoSidedIdeal.mem_sInf]
  exact fun _ hI ↦ hI.2 hf

/-- Galois connection property for `semigroupGradedTIdealSpan`. -/
theorem semigroupGradedTIdealSpan_le_iff {S : Set (FreeAlgebra K (X × T))}
    {I : TwoSidedIdeal (FreeAlgebra K (X × T))} (hI : IsSemigroupGradedTIdeal I) :
    semigroupGradedTIdealSpan K S ≤ I ↔ S ⊆ (I : Set (FreeAlgebra K (X × T))) :=
  ⟨fun h ↦ Set.Subset.trans subset_semigroupGradedTIdealSpan h, fun h ↦ sInf_le ⟨hI, h⟩⟩

/-- Applying a semigroup-graded endomorphism to any element of `S` stays in the span. -/
theorem apply_mem_semigroupGradedTIdealSpan {S : Set (FreeAlgebra K (X × T))}
    {f : FreeAlgebra K (X × T)} (hf : f ∈ S)
    {φ : FreeAlgebra K (X × T) →ₐ[K] FreeAlgebra K (X × T)} (hφ : IsSemigroupGradedEndo φ) :
    φ f ∈ semigroupGradedTIdealSpan K S :=
  (isSemigroupGradedTIdeal_semigroupGradedTIdealSpan S) φ hφ f
    (subset_semigroupGradedTIdealSpan hf)

end SemigroupGradedIdentities

section IdealJMU

variable (K X : Type*) [CommRing K]

/-- Generators `(5)` (`main.tex:901`): $x_{ii} y_{ii} - y_{ii} x_{ii}$ for $i \in \widehat{n}$. -/
def muGen5Set (n : ℕ) : Set (FreeAlgebra K (X × MatrixUnitSemigroup n)) :=
  {f | ∃ (x y : X) (i : Fin n),
    f = FreeAlgebra.ι K (x, .unit i i) * FreeAlgebra.ι K (y, .unit i i) -
        FreeAlgebra.ι K (y, .unit i i) * FreeAlgebra.ι K (x, .unit i i)}

/-- Generators `(6)` (`main.tex:902`): $x_{ij} y_{ji} z_{ij} - z_{ij} y_{ji} x_{ij}$ for
$i \neq j$. -/
def muGen6Set (n : ℕ) : Set (FreeAlgebra K (X × MatrixUnitSemigroup n)) :=
  {f | ∃ (x y z : X) (i j : Fin n), i ≠ j ∧
    f = FreeAlgebra.ι K (x, .unit i j) * FreeAlgebra.ι K (y, .unit j i) *
          FreeAlgebra.ι K (z, .unit i j) -
        FreeAlgebra.ι K (z, .unit i j) * FreeAlgebra.ι K (y, .unit j i) *
          FreeAlgebra.ι K (x, .unit i j)}

/-- Generators `(7)` (`main.tex:903`): $x_0$ of $MU_n$-degree `0`. -/
def muGen7Set (n : ℕ) : Set (FreeAlgebra K (X × MatrixUnitSemigroup n)) :=
  {f | ∃ x : X, f = FreeAlgebra.ι K (x, (0 : MatrixUnitSemigroup n))}

/-- The $T_{MU_n}$-ideal $J_{MU_n}$ generated by `(5)`, `(6)`, and `(7)` (`main.tex:907-909`). -/
def idealJMU (n : ℕ) : TwoSidedIdeal (FreeAlgebra K (X × MatrixUnitSemigroup n)) :=
  semigroupGradedTIdealSpan K (muGen5Set K X n ∪ muGen6Set K X n ∪ muGen7Set K X n)

/-- Definitional expansion of `idealJMU`. -/
theorem idealJMU_def (n : ℕ) : idealJMU K X n =
    semigroupGradedTIdealSpan K (muGen5Set K X n ∪ muGen6Set K X n ∪ muGen7Set K X n) := by rfl

/-- Every identity in `idealJMU K X n` holds in $M_n(S)$ over a commutative $K$-algebra `S`. -/
theorem idealJMU_le_semigroupGradedTIdeal_muMatrix {S : Type*} [CommRing S] [Algebra K S]
    (n : ℕ) : idealJMU K X n ≤ semigroupGradedTIdeal K X (muMatrixGrading K S n) := by
  rw [idealJMU_def, semigroupGradedTIdealSpan_le_iff
    (isSemigroupGradedTIdeal_semigroupGradedTIdeal (isSemigroupGraded_muMatrixGrading n))]
  rintro f ((⟨x, y, i, rfl⟩ | ⟨x, y, z, i, j, _, rfl⟩) | ⟨x, rfl⟩) <;>
    rw [SetLike.mem_coe, mem_semigroupGradedTIdeal_iff, satisfiesSemigroupGradedPoly_iff] <;>
    intro v hv
  · obtain ⟨r, hr⟩ := mem_muMatrixGrading_unit_iff_exists_single.mp (hv x (.unit i i))
    obtain ⟨s, hs⟩ := mem_muMatrixGrading_unit_iff_exists_single.mp (hv y (.unit i i))
    simp only [map_sub, map_mul, FreeAlgebra.lift_ι_apply, hr, hs, matrix_single_mul_single,
      ite_true, mul_comm r s, sub_self]
  · obtain ⟨r, hr⟩ := mem_muMatrixGrading_unit_iff_exists_single.mp (hv x (.unit i j))
    obtain ⟨s, hs⟩ := mem_muMatrixGrading_unit_iff_exists_single.mp (hv y (.unit j i))
    obtain ⟨t, ht⟩ := mem_muMatrixGrading_unit_iff_exists_single.mp (hv z (.unit i j))
    simp only [map_sub, map_mul, FreeAlgebra.lift_ι_apply, hr, hs, ht, matrix_single_mul_single,
      ite_true]; exact sub_eq_zero.mpr (congr_arg (Matrix.single i j) (by ring))
  · have h0 : v (x, 0) = 0 := mem_muMatrixGrading_zero_iff.mp (hv x 0); simp [h0]

end IdealJMU

/-! ### 3. Definition 7.3 (`Omega1`, `R_1`), generic evaluation, and multihomogeneity -/

section GenericMatrixDefs

/-- The polynomial ring $\Omega_1 = K[W]$ (`main.tex:911-915`). -/
abbrev Omega1 (K X : Type*) [CommSemiring K] (n : ℕ) : Type _ :=
  MvPolynomial ((Fin n × Fin n) × X) K

/-- Definition 7.3 (`main.tex:920-922`):
Generic matrix $A_{(i,j)}^{(x)} = w_{(i,j)}^{(x)} e_{ij}$. -/
noncomputable def muGenericMatrix (K : Type*) [CommSemiring K] {X : Type*} (n : ℕ)
    (i j : Fin n) (x : X) : Matrix (Fin n) (Fin n) (Omega1 K X n) :=
  Matrix.single i j (MvPolynomial.X ((i, j), x))

/-- Definitional expansion of `muGenericMatrix`. -/
theorem muGenericMatrix_def (K : Type*) [CommSemiring K] {X : Type*} (n : ℕ) (i j : Fin n)
    (x : X) : muGenericMatrix K n i j x = Matrix.single i j (MvPolynomial.X ((i, j), x)) := by rfl

/-- Entrywise formula for `muGenericMatrix K n i j x`. -/
theorem muGenericMatrix_apply (K : Type*) [CommSemiring K] {X : Type*} (n : ℕ)
    (i j : Fin n) (x : X) (a b : Fin n) : muGenericMatrix K n i j x a b =
      if a = i ∧ b = j then MvPolynomial.X ((i, j), x) else 0 := by
  rw [muGenericMatrix_def, Matrix.single_apply]
  exact if_congr ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩ rfl rfl

/-- Every generic matrix `muGenericMatrix K n i j x` lies in `muMatrixGrading ... (.unit i j)`. -/
theorem muGenericMatrix_mem_muMatrixGrading (K : Type*) [CommSemiring K] {X : Type*} (n : ℕ)
    (i j : Fin n) (x : X) : muGenericMatrix K n i j x ∈
      muMatrixGrading K (Omega1 K X n) n (.unit i j) := single_mem_muMatrixGrading i j _

end GenericMatrixDefs

section GenericMatrixUnitModel

variable (K X : Type*) [CommRing K]

/-- The set of all generic matrices $A_{(i,j)}^{(x)}$ in $M_n(\Omega_1)$. -/
noncomputable def muGenericSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) (Omega1 K X n)) :=
  {M | ∃ (i j : Fin n) (x : X), M = muGenericMatrix K n i j x}

/-- Definition 7.3 (`main.tex:924-927`): The $K$-subalgebra $R_1 \le M_n(\Omega_1)$. -/
noncomputable def muGenericSubalgebra (n : ℕ) :
    Subalgebra K (Matrix (Fin n) (Fin n) (Omega1 K X n)) := Algebra.adjoin K (muGenericSet K X n)

/-- Definitional expansion of `muGenericSubalgebra`. -/
theorem muGenericSubalgebra_def (n : ℕ) :
    muGenericSubalgebra K X n = Algebra.adjoin K (muGenericSet K X n) := by rfl

/-- Every generic matrix $A_{(i,j)}^{(x)}$ belongs to $R_1$. -/
theorem muGenericMatrix_mem_muGenericSubalgebra (n : ℕ) (i j : Fin n) (x : X) :
    muGenericMatrix K n i j x ∈ muGenericSubalgebra K X n := Algebra.subset_adjoin ⟨i, j, x, rfl⟩

/-- The generic matrix $A_{(i,j)}^{(x)}$ as an element of $R_1$. -/
noncomputable def muGenericMatrixElem (n : ℕ) (i j : Fin n) (x : X) : muGenericSubalgebra K X n :=
  ⟨muGenericMatrix K n i j x, muGenericMatrix_mem_muGenericSubalgebra K X n i j x⟩

/-- Coercion of `muGenericMatrixElem` to $M_n(\Omega_1)$ is `muGenericMatrix`. -/
@[simp] theorem coe_muGenericMatrixElem (n : ℕ) (i j : Fin n) (x : X) :
    (muGenericMatrixElem K X n i j x : Matrix (Fin n) (Fin n) (Omega1 K X n)) =
      muGenericMatrix K n i j x := by rfl

/-- The induced $MU_n$-grading on $R_1$. -/
noncomputable def muGenericSubalgebraGrading (n : ℕ) :
    MatrixUnitSemigroup n → Submodule K (muGenericSubalgebra K X n) :=
  (muGenericSubalgebra K X n).grading (muMatrixGrading K (Omega1 K X n) n)

/-- Definitional expansion of `muGenericSubalgebraGrading`. -/
theorem muGenericSubalgebraGrading_def (n : ℕ) (s : MatrixUnitSemigroup n) :
    muGenericSubalgebraGrading K X n s =
      (muGenericSubalgebra K X n).grading (muMatrixGrading K (Omega1 K X n) n) s := by rfl

/-- Every `muGenericMatrixElem K X n i j x` has degree `.unit i j` in $R_1$. -/
theorem muGenericMatrixElem_mem_muGenericSubalgebraGrading (n : ℕ) (i j : Fin n) (x : X) :
    muGenericMatrixElem K X n i j x ∈ muGenericSubalgebraGrading K X n (.unit i j) := by
  rw [muGenericSubalgebraGrading_def, Subalgebra.mem_grading_iff, coe_muGenericMatrixElem]
  exact muGenericMatrix_mem_muMatrixGrading K n i j x

/-- Multiplicative compatibility of `muGenericSubalgebraGrading K X n`. -/
theorem isSemigroupGraded_muGenericSubalgebraGrading (n : ℕ) :
    IsSemigroupGraded (muGenericSubalgebraGrading K X n) := fun s₁ s₂ _ ha _ hb ↦ by
  rw [muGenericSubalgebraGrading_def, Subalgebra.mem_grading_iff] at ha hb ⊢
  exact isSemigroupGraded_muMatrixGrading n s₁ s₂ _ ha _ hb

/-- The canonical $MU_n$-graded valuation $(x, s) \mapsto A_s^{(x)} \in R_1$. -/
noncomputable def muGenericValuation (n : ℕ) :
    X × MatrixUnitSemigroup n → muGenericSubalgebra K X n
  | (_, .zero) => 0 | (x, .unit i j) => muGenericMatrixElem K X n i j x

/-- `muGenericValuation` is an `IsSemigroupGradedValuation` into $R_1$. -/
theorem isSemigroupGradedValuation_muGenericValuation (n : ℕ) :
    IsSemigroupGradedValuation (muGenericSubalgebraGrading K X n) (muGenericValuation K X n)
  | _, .zero => Submodule.zero_mem _
  | x, .unit i j => muGenericMatrixElem_mem_muGenericSubalgebraGrading K X n i j x

/-- The matrix-valued generic valuation $(x, s) \mapsto A_s^{(x)} \in M_n(\Omega_1)$. -/
noncomputable def muGenericMatrixValuation (n : ℕ) :
    X × MatrixUnitSemigroup n → Matrix (Fin n) (Fin n) (Omega1 K X n)
  | (_, .zero) => 0 | (x, .unit i j) => muGenericMatrix K n i j x

/-- `muGenericMatrixValuation` is an `IsSemigroupGradedValuation` into $M_n(\Omega_1)$. -/
theorem isSemigroupGradedValuation_muGenericMatrixValuation (n : ℕ) :
    IsSemigroupGradedValuation (muMatrixGrading K (Omega1 K X n) n)
      (muGenericMatrixValuation K X n)
  | _, .zero => Submodule.zero_mem _
  | x, .unit i j => muGenericMatrix_mem_muMatrixGrading K n i j x

/-- Matrix-valued evaluation on the generic matrices $A_{(i, j)}^{(x)}$. -/
noncomputable def evalGenericMU (n : ℕ) :
    FreeAlgebra K (X × MatrixUnitSemigroup n) →ₐ[K] Matrix (Fin n) (Fin n) (Omega1 K X n) :=
  FreeAlgebra.lift K (muGenericMatrixValuation K X n)

/-- Definitional expansion of `evalGenericMU`. -/
theorem evalGenericMU_def (n : ℕ) :
    evalGenericMU K X n = FreeAlgebra.lift K (muGenericMatrixValuation K X n) := by rfl

/-- Evaluation of `evalGenericMU` on a degree-`0` generator returns `0`. -/
@[simp] theorem evalGenericMU_ι_zero (n : ℕ) (x : X) :
    evalGenericMU K X n (FreeAlgebra.ι K (x, (0 : MatrixUnitSemigroup n))) = 0 := by
  rw [evalGenericMU_def, FreeAlgebra.lift_ι_apply]; rfl

/-- Evaluation of `evalGenericMU` on `(x, .unit i j)` returns `muGenericMatrix`. -/
@[simp] theorem evalGenericMU_ι_unit (n : ℕ) (x : X) (i j : Fin n) :
    evalGenericMU K X n (FreeAlgebra.ι K (x, .unit i j)) = muGenericMatrix K n i j x := by
  rw [evalGenericMU_def, FreeAlgebra.lift_ι_apply]; rfl

/-- Coercing `FreeAlgebra.lift K (muGenericValuation K X n) f` gives `evalGenericMU K X n f`. -/
@[simp] theorem coe_lift_muGenericValuation (n : ℕ)
    (f : FreeAlgebra K (X × MatrixUnitSemigroup n)) :
    (FreeAlgebra.lift K (muGenericValuation K X n) f : Matrix (Fin n) (Fin n) (Omega1 K X n)) =
      evalGenericMU K X n f := by
  have hhom : (muGenericSubalgebra K X n).val.comp
      (FreeAlgebra.lift K (muGenericValuation K X n)) = evalGenericMU K X n := by
    apply FreeAlgebra.hom_ext; funext ⟨_, s⟩
    cases s <;> simp [muGenericValuation, evalGenericMU_def, muGenericMatrixValuation]
  exact AlgHom.congr_fun hhom f

variable {K X}

/-- Universal specialization $\Omega_1 \to_K S$ induced by an $MU_n$-graded valuation `v`. -/
noncomputable def muSpecializationHom {S : Type*} [CommRing S] [Algebra K S] {n : ℕ}
    (v : X × MatrixUnitSemigroup n → Matrix (Fin n) (Fin n) S) : Omega1 K X n →ₐ[K] S :=
  MvPolynomial.aeval (fun p : (Fin n × Fin n) × X ↦ v (p.2, .unit p.1.1 p.1.2) p.1.1 p.1.2)

/-- Action of `muSpecializationHom v` on an indeterminate `MvPolynomial.X ((i, j), x)`. -/
@[simp] theorem muSpecializationHom_X {S : Type*} [CommRing S] [Algebra K S] {n : ℕ}
    (v : X × MatrixUnitSemigroup n → Matrix (Fin n) (Fin n) S) (i j : Fin n) (x : X) :
    muSpecializationHom v (MvPolynomial.X ((i, j), x) : Omega1 K X n) =
      v (x, .unit i j) i j := by simp [muSpecializationHom]

/-- Universal specialization of a generic matrix entrywise recovers `v (x, s)`. -/
theorem map_muSpecializationHom_muGenericMatrixValuation {S : Type*} [CommRing S] [Algebra K S]
    {n : ℕ} {v : X × MatrixUnitSemigroup n → Matrix (Fin n) (Fin n) S}
    (hv : IsSemigroupGradedValuation (muMatrixGrading K S n) v)
    (x : X) (s : MatrixUnitSemigroup n) :
    (muGenericMatrixValuation K X n (x, s)).map (muSpecializationHom v) = v (x, s) := by
  cases s with
  | zero =>
    rw [MatrixUnitSemigroup.zero_constructor_eq, mem_muMatrixGrading_zero_iff.mp (hv x 0)]
    exact Matrix.map_zero _ (map_zero _)
  | unit i j =>
    obtain ⟨r, hr⟩ := mem_muMatrixGrading_unit_iff_exists_single.mp (hv x (.unit i j))
    ext a b; rw [Matrix.map_apply]
    change muSpecializationHom v (muGenericMatrix K n i j x a b) = v (x, .unit i j) a b
    rw [muGenericMatrix_apply, hr]; by_cases hab : a = i ∧ b = j
    · rcases hab with ⟨rfl, rfl⟩; simp [hr]
    · rw [ite_eq_right hab, map_zero, not_and_or] at *
      rcases hab with ha | hb <;> simp [Ne.symm ‹_›]

/-- Universal specialization formula for $M_n(S)$ under `muMatrixGrading`. -/
theorem lift_eq_map_evalGenericMU {S : Type*} [CommRing S] [Algebra K S] {n : ℕ}
    {v : X × MatrixUnitSemigroup n → Matrix (Fin n) (Fin n) S}
    (hv : IsSemigroupGradedValuation (muMatrixGrading K S n) v)
    (f : FreeAlgebra K (X × MatrixUnitSemigroup n)) :
    FreeAlgebra.lift K v f = (evalGenericMU K X n f).map (muSpecializationHom v) := by
  have hhom : FreeAlgebra.lift K v =
      (muSpecializationHom v).mapMatrix.comp (evalGenericMU K X n) := by
    apply FreeAlgebra.hom_ext; funext ⟨x, s⟩
    simp only [AlgHom.coe_comp, Function.comp_apply, FreeAlgebra.lift_ι_apply,
      AlgHom.mapMatrix_apply, evalGenericMU_def]
    exact (map_muSpecializationHom_muGenericMatrixValuation hv x s).symm
  exact AlgHom.congr_fun hhom f

/-- $f \in T_{MU_n}(R_1)$ if and only if `evalGenericMU K X n f = 0`. -/
theorem mem_semigroupGradedTIdeal_muGeneric_iff {n : ℕ}
    {f : FreeAlgebra K (X × MatrixUnitSemigroup n)} :
    f ∈ semigroupGradedTIdeal K X (muGenericSubalgebraGrading K X n) ↔
      evalGenericMU K X n f = 0 := by
  rw [mem_semigroupGradedTIdeal_iff, satisfiesSemigroupGradedPoly_iff]; constructor
  · intro hf; rw [← coe_lift_muGenericValuation]; exact congr_arg Subtype.val
      (hf (muGenericValuation K X n) (isSemigroupGradedValuation_muGenericValuation K X n))
  · intro hf v hv; apply Subtype.ext; rw [Subalgebra.coe_zero]
    have hv' : IsSemigroupGradedValuation (muMatrixGrading K (Omega1 K X n) n)
        (fun p ↦ (v p : Matrix (Fin n) (Fin n) (Omega1 K X n))) :=
      fun x s ↦ (Subalgebra.mem_grading_iff _ _).mp (hv x s)
    have hval := AlgHom.congr_fun (FreeAlgebra.hom_ext (funext fun p ↦ by simp) :
      (muGenericSubalgebra K X n).val.comp (FreeAlgebra.lift K v) =
        FreeAlgebra.lift K (fun p ↦ (v p : Matrix (Fin n) (Fin n) (Omega1 K X n)))) f
    change (FreeAlgebra.lift K v f : Matrix (Fin n) (Fin n) (Omega1 K X n)) = _ at hval
    rw [hval, lift_eq_map_evalGenericMU hv' f, hf, Matrix.map_zero _ (map_zero _)]

/-- $T_{MU_n}(M_n(K)) \le T_{MU_n}(R_1)$ when $K$ is an infinite integral domain. -/
theorem semigroupGradedTIdeal_matrix_le_muGeneric [IsDomain K] [Infinite K] (n : ℕ) :
    semigroupGradedTIdeal K X (muMatrixGrading K K n) ≤
      semigroupGradedTIdeal K X (muGenericSubalgebraGrading K X n) := by
  intro f hf; rw [mem_semigroupGradedTIdeal_muGeneric_iff]
  apply Matrix.ext; intro a b; rw [Matrix.zero_apply]; apply MvPolynomial.funext; intro c
  rw [map_zero]
  let v : X × MatrixUnitSemigroup n → Matrix (Fin n) (Fin n) K :=
    fun p ↦ (muGenericMatrixValuation K X n p).map (MvPolynomial.eval c)
  have hv : IsSemigroupGradedValuation (muMatrixGrading K K n) v := fun x s ↦ by
    cases s with
    | zero =>
      simp only [v, muGenericMatrixValuation]
      rw [Matrix.map_zero _ (map_zero _)]; exact Submodule.zero_mem _
    | unit i j =>
      have hsingle : v (x, .unit i j) = Matrix.single i j (c ((i, j), x)) := by
        ext r t; simp only [v, muGenericMatrixValuation, Matrix.map_apply, muGenericMatrix_apply,
          Matrix.single_apply]; split_ifs <;> simp_all
      rw [hsingle]; exact single_mem_muMatrixGrading i j _
  have hcomp : FreeAlgebra.lift K v =
      (MvPolynomial.aeval c : Omega1 K X n →ₐ[K] K).mapMatrix.comp (evalGenericMU K X n) := by
    apply FreeAlgebra.hom_ext; funext ⟨x, s⟩
    simp only [Function.comp_apply, AlgHom.coe_comp, FreeAlgebra.lift_ι_apply,
      AlgHom.mapMatrix_apply, evalGenericMU_def]
    cases s with
    | zero => simp [v, muGenericMatrixValuation, Matrix.map_zero _ (map_zero _)]
    | unit i j => simp [v, muGenericMatrixValuation, MvPolynomial.aeval_eq_eval]
  have hval := (mem_semigroupGradedTIdeal_iff.mp hf) v hv
  rw [hcomp, AlgHom.comp_apply] at hval
  simpa [MvPolynomial.aeval_eq_eval] using congr_fun (congr_fun hval a) b

/-- The multidegree exponent in `Omega1 K X n` of a list of variables. -/
noncomputable def muWordEntryDeg {n : ℕ} :
    List (X × MatrixUnitSemigroup n) → ((Fin n × Fin n) × X) →₀ ℕ
  | [] => 0 | (_, .zero) :: ps => muWordEntryDeg ps
  | (x, .unit i j) :: ps => Finsupp.single ((i, j), x) 1 + muWordEntryDeg ps

private lemma semigroupWordDeg_cons_zero {n : ℕ} (x : X) (l : List (X × MatrixUnitSemigroup n)) :
    semigroupWordDeg (FreeMonoid.ofList ((x, (0 : MatrixUnitSemigroup n)) :: l)) = 0 := by
  change l.foldl (fun acc q ↦ acc * q.2) (0 : MatrixUnitSemigroup n) = 0
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldl_cons, zero_mul]; exact ih

private lemma evalGenericMU_list_prod_of_nonempty {n : ℕ} (l : List (X × MatrixUnitSemigroup n))
    (hl : l ≠ []) : evalGenericMU K X n (wordToPoly K (FreeMonoid.ofList l)) =
      match semigroupWordDeg (FreeMonoid.ofList l) with
      | .zero => 0
      | .unit a b => Matrix.single a b (MvPolynomial.monomial (muWordEntryDeg l) 1) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons p ps ih =>
    rcases p with ⟨x, s⟩; cases ps with
    | nil => cases s with
      | zero => rw [wordToPoly_ofList, List.map_singleton, List.prod_singleton,
          MatrixUnitSemigroup.zero_constructor_eq, evalGenericMU_ι_zero]; simp [semigroupWordDeg]
      | unit i j => simp [semigroupWordDeg, muWordEntryDeg, muGenericMatrix_def, MvPolynomial.X]
    | cons q qs =>
      have ih' := ih (List.cons_ne_nil q qs)
      conv_lhs =>
        rw [wordToPoly_ofList, List.map_cons, List.prod_cons, map_mul, ← wordToPoly_ofList]
      cases s with
      | zero =>
        rw [MatrixUnitSemigroup.zero_constructor_eq, semigroupWordDeg_cons_zero x (q :: qs),
          evalGenericMU_ι_zero, zero_mul]
      | unit i j =>
        rw [show semigroupWordDeg (FreeMonoid.ofList ((x, .unit i j) :: q :: qs)) =
            .unit i j * semigroupWordDeg (FreeMonoid.ofList (q :: qs)) by
          rw [FreeMonoid.ofList_cons, semigroupWordDeg_mul (by simp)
            (by simp [FreeMonoid.ext_iff]), semigroupWordDeg_of]]
        cases hdeg : semigroupWordDeg (FreeMonoid.ofList (q :: qs)) with
        | zero =>
          rw [hdeg] at ih'; rw [ih', mul_zero, MatrixUnitSemigroup.zero_constructor_eq, mul_zero]
        | unit k l =>
          rw [hdeg] at ih'; rw [evalGenericMU_ι_unit, muGenericMatrix_def, ih',
            matrix_single_mul_single, MatrixUnitSemigroup.unit_mul_unit]
          by_cases hjk : j = k <;> simp [hjk, muWordEntryDeg, MvPolynomial.X]

/-- Formula for `evalGenericMU K X n (wordToPoly K w)` on any non-empty word `w ≠ 1`. -/
theorem evalGenericMU_wordToPoly_of_ne_one {n : ℕ}
    {w : FreeMonoid (X × MatrixUnitSemigroup n)} (hw : w ≠ 1) :
    evalGenericMU K X n (wordToPoly K w) = match semigroupWordDeg w with
      | .zero => 0
      | .unit a b => Matrix.single a b (MvPolynomial.monomial (muWordEntryDeg w.toList) 1) := by
  have h := evalGenericMU_list_prod_of_nonempty (K := K) w.toList (fun h ↦ hw (FreeMonoid.ext h))
  rwa [FreeMonoid.ofList_toList] at h

/-- Embedding an `Omega1 K X n` variable index `((i, j), x)` into `X × MatrixUnitSemigroup n`. -/
def muVarToFreeVar {n : ℕ} (p : (Fin n × Fin n) × X) : X × MatrixUnitSemigroup n :=
  (p.2, .unit p.1.1 p.1.2)

private lemma mapDomain_muWordEntryDeg_of_deg_ne_zero {n : ℕ}
    {l : List (X × MatrixUnitSemigroup n)} (hl : semigroupWordDeg (FreeMonoid.ofList l) ≠ 0) :
    Finsupp.mapDomain muVarToFreeVar (muWordEntryDeg l) =
      FreeMonoid.wordMultidegree (FreeMonoid.ofList l) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons p ps ih =>
    rcases p with ⟨x, s⟩; cases s with
    | zero => exact absurd (semigroupWordDeg_cons_zero x ps) hl
    | unit i j => cases ps with
      | nil =>
        simp [muWordEntryDeg, FreeMonoid.ofList_cons, FreeMonoid.ofList_nil, muVarToFreeVar]
      | cons q qs =>
        have hps0 : semigroupWordDeg (FreeMonoid.ofList (q :: qs)) ≠ 0 := fun h ↦ hl (by
          rw [FreeMonoid.ofList_cons, semigroupWordDeg_mul (by simp)
            (by simp [FreeMonoid.ext_iff]), semigroupWordDeg_of, h, mul_zero])
        conv_rhs =>
          rw [FreeMonoid.ofList_cons, FreeMonoid.wordMultidegree_mul,
            FreeMonoid.wordMultidegree_of]
        rw [muWordEntryDeg, Finsupp.mapDomain_add, Finsupp.mapDomain_single, ih hps0]; rfl

/-- Every nonzero coefficient of `evalGenericMU K X n (wordToPoly K w) a b` projects to
`FreeMonoid.wordMultidegree w`. -/
theorem mapDomain_eq_wordMultidegree_of_coeff_evalGenericMU_wordToPoly_ne_zero {n : ℕ}
    (w : FreeMonoid (X × MatrixUnitSemigroup n)) (a b : Fin n) {d : ((Fin n × Fin n) × X) →₀ ℕ}
    (hcoeff : (evalGenericMU K X n (wordToPoly K w) a b).coeff d ≠ 0) :
    Finsupp.mapDomain muVarToFreeVar d = FreeMonoid.wordMultidegree w := by
  classical
  by_cases hw1 : w = 1
  · subst hw1; simp only [wordToPoly_one, map_one, Matrix.one_apply] at hcoeff
    split_ifs at hcoeff with hab
    · rw [MvPolynomial.coeff_one] at hcoeff; split_ifs at hcoeff with hd
      · subst hd; simp
      · exact absurd rfl hcoeff
    · exact absurd rfl hcoeff
  · rw [evalGenericMU_wordToPoly_of_ne_one hw1] at hcoeff; cases hdeg : semigroupWordDeg w with
    | zero => rw [hdeg] at hcoeff; simp at hcoeff
    | unit i j =>
      rw [hdeg] at hcoeff; dsimp only at hcoeff; rw [Matrix.single_apply] at hcoeff
      by_cases hij : i = a ∧ j = b
      · rw [ite_eq_left hij] at hcoeff
        have hd : muWordEntryDeg w.toList = d := by
          by_contra hne; exact hcoeff (by simp [MvPolynomial.coeff_monomial, hne])
        subst hd; rw [mapDomain_muWordEntryDeg_of_deg_ne_zero
          (by rw [FreeMonoid.ofList_toList, hdeg]; exact fun h ↦ by cases h),
          FreeMonoid.ofList_toList]
      · simp [hij] at hcoeff

/-- Projection of coefficients of `evalGenericMU K X n (multidegreePart f D)`. -/
theorem coeff_evalGenericMU_multidegreePart [DecidableEq X] {n : ℕ}
    (f : FreeAlgebra K (X × MatrixUnitSemigroup n)) (D : (X × MatrixUnitSemigroup n) →₀ ℕ)
    (a b : Fin n) (d : ((Fin n × Fin n) × X) →₀ ℕ) :
    (evalGenericMU K X n (multidegreePart f D) a b).coeff d =
      if Finsupp.mapDomain muVarToFreeVar d = D then (evalGenericMU K X n f a b).coeff d
      else 0 := by
  classical
  let supp := (equivMonoidAlgebraFreeMonoid f).coeff.support
  have expand : ∀ g : FreeAlgebra K (X × MatrixUnitSemigroup n),
      (equivMonoidAlgebraFreeMonoid g).coeff.support ⊆ supp →
      (evalGenericMU K X n g a b).coeff d =
        ∑ w ∈ supp, wordCoeff g w * (evalGenericMU K X n (wordToPoly K w) a b).coeff d := by
    intro g hsupp
    conv_lhs => rw [show g = ∑ w ∈ (equivMonoidAlgebraFreeMonoid g).coeff.support,
      wordCoeff g w • wordToPoly K w from
      by simpa [wordToPoly_def] using eq_sum_wordCoeff_list_prod_map_ι g]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_smul, smul_eq_mul]
    exact Finset.sum_subset hsupp fun w _ h ↦
      by rw [wordCoeff_def, Finsupp.notMem_support_iff.mp h, zero_mul]
  have hsupp_part :
      (equivMonoidAlgebraFreeMonoid (multidegreePart f D)).coeff.support ⊆ supp := by
    intro w hw; rw [Finsupp.mem_support_iff, ← wordCoeff_def, wordCoeff_multidegreePart] at hw
    split_ifs at hw; exacts [by rwa [Finsupp.mem_support_iff, ← wordCoeff_def], absurd rfl hw]
  rw [expand (multidegreePart f D) hsupp_part, expand f Finset.Subset.rfl]
  have hterm : ∀ w, wordCoeff (multidegreePart f D) w *
      (evalGenericMU K X n (wordToPoly K w) a b).coeff d =
      if Finsupp.mapDomain muVarToFreeVar d = D then
        wordCoeff f w * (evalGenericMU K X n (wordToPoly K w) a b).coeff d
      else 0 := fun w ↦ by
    by_cases hc : (evalGenericMU K X n (wordToPoly K w) a b).coeff d = 0
    · simp [hc]
    · have hmd :=
        mapDomain_eq_wordMultidegree_of_coeff_evalGenericMU_wordToPoly_ne_zero w a b hc
      simp [wordCoeff_multidegreePart, hmd]
  split_ifs with hD
  · exact Finset.sum_congr rfl fun w _ ↦ by simpa [hD] using hterm w
  · exact Finset.sum_eq_zero fun w _ ↦ by simpa [hD] using hterm w

/-- Multihomogeneity of $T_{MU_n}(R_1)$. -/
theorem multidegreePart_mem_semigroupGradedTIdeal_muGeneric {n : ℕ}
    {f : FreeAlgebra K (X × MatrixUnitSemigroup n)}
    (hf : f ∈ semigroupGradedTIdeal K X (muGenericSubalgebraGrading K X n))
    (D : (X × MatrixUnitSemigroup n) →₀ ℕ) :
    multidegreePart f D ∈ semigroupGradedTIdeal K X (muGenericSubalgebraGrading K X n) := by
  classical
  rw [mem_semigroupGradedTIdeal_muGeneric_iff] at hf ⊢
  apply Matrix.ext; intro a b; apply MvPolynomial.ext; intro d
  rw [coeff_evalGenericMU_multidegreePart f D a b d, hf, Matrix.zero_apply]; simp

end GenericMatrixUnitModel

/-! ### 4. Word reduction modulo $J_{MU_n}$ and Theorems 7.4 & 7.2 -/

section WordReduction

variable {K X : Type*} [CommRing K]

private noncomputable def wordSubst {n : ℕ}
    (σ : X × MatrixUnitSemigroup n → FreeMonoid (X × MatrixUnitSemigroup n)) :
    FreeAlgebra K (X × MatrixUnitSemigroup n) →ₐ[K] FreeAlgebra K (X × MatrixUnitSemigroup n) :=
  FreeAlgebra.lift K fun p ↦ wordToPoly K (σ p)

@[simp] private lemma wordSubst_ι {n : ℕ}
    (σ : X × MatrixUnitSemigroup n → FreeMonoid (X × MatrixUnitSemigroup n))
    (p : X × MatrixUnitSemigroup n) :
    wordSubst (K := K) σ (FreeAlgebra.ι K p) = wordToPoly K (σ p) := FreeAlgebra.lift_ι_apply _ p

private lemma isSemigroupGradedEndo_wordSubst {n : ℕ}
    {σ : X × MatrixUnitSemigroup n → FreeMonoid (X × MatrixUnitSemigroup n)}
    (hne : ∀ p, σ p ≠ 1) (hdeg : ∀ p, semigroupWordDeg (σ p) = p.2) :
    IsSemigroupGradedEndo (wordSubst (K := K) σ) := by
  classical
  refine ⟨fun x s ↦ ?_, fun x s w hw ↦ ?_⟩
  · rw [wordSubst_ι]; exact evalZeroAlgHom_wordToPoly_of_ne_one (hne (x, s))
  · rw [wordSubst_ι, wordCoeff_wordToPoly] at hw
    by_cases hwl : w.toList = (σ (x, s)).toList
    · rw [FreeMonoid.ext hwl, hdeg (x, s)]
    · rw [ite_eq_right hwl] at hw; exact False.elim (hw rfl)

/-- `main.tex:929-930`: Any non-empty word `w ≠ 1` with `semigroupWordDeg w = 0` belongs to
`idealJMU K X n` (by specializing generator `(7)`). -/
theorem wordToPoly_mem_idealJMU_of_semigroupWordDeg_eq_zero [Infinite X] {n : ℕ}
    {w : FreeMonoid (X × MatrixUnitSemigroup n)} (hw : w ≠ 1)
    (hdeg : semigroupWordDeg w = 0) : wordToPoly K w ∈ idealJMU K X n := by
  classical
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let σ : X × MatrixUnitSemigroup n → FreeMonoid (X × MatrixUnitSemigroup n) :=
    fun q ↦ if q = (x₀, 0) then w else FreeMonoid.of q
  have hφ := isSemigroupGradedEndo_wordSubst (K := K) (σ := σ)
    (fun q ↦ by dsimp [σ]; by_cases h : q = (x₀, 0) <;> simp [h, hw])
    (fun q ↦ by dsimp [σ]; by_cases h : q = (x₀, 0) <;> simp [h, hdeg])
  rw [← show wordSubst (K := K) σ (FreeAlgebra.ι K (x₀, (0 : MatrixUnitSemigroup n))) =
    wordToPoly K w by simp [σ]]
  exact apply_mem_semigroupGradedTIdealSpan (Or.inr ⟨x₀, rfl⟩) hφ

private lemma ne_one_of_semigroupWordDeg_unit {n : ℕ} {w : FreeMonoid (X × MatrixUnitSemigroup n)}
    {a b : Fin n} (h : semigroupWordDeg w = .unit a b) : w ≠ 1 := fun hw ↦ by simp [hw] at h

private lemma wordToPoly_comm_of_deg_unit_self [Infinite X] {n : ℕ} (i : Fin n)
    {w₁ w₂ : FreeMonoid (X × MatrixUnitSemigroup n)}
    (h1 : semigroupWordDeg w₁ = .unit i i) (h2 : semigroupWordDeg w₂ = .unit i i) :
    wordToPoly K w₁ * wordToPoly K w₂ - wordToPoly K w₂ * wordToPoly K w₁ ∈ idealJMU K X n := by
  classical
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X); obtain ⟨y₀, hyx⟩ := exists_ne x₀
  let p₁ : X × MatrixUnitSemigroup n := (x₀, .unit i i)
  let p₂ : X × MatrixUnitSemigroup n := (y₀, .unit i i)
  have hp12 : p₁ ≠ p₂ := fun h ↦ hyx (congr_arg Prod.fst h).symm
  let σ : X × MatrixUnitSemigroup n → FreeMonoid (X × MatrixUnitSemigroup n) :=
    fun q ↦ if q = p₁ then w₁ else if q = p₂ then w₂ else FreeMonoid.of q
  have hφ := isSemigroupGradedEndo_wordSubst (K := K) (σ := σ)
    (fun q ↦ by
      dsimp [σ]; split_ifs
      exacts [ne_one_of_semigroupWordDeg_unit h1, ne_one_of_semigroupWordDeg_unit h2, by simp])
    (fun q ↦ by dsimp [σ]; split_ifs with h1' h2' <;> simp [p₁, p₂, *])
  rw [← show wordSubst (K := K) σ (FreeAlgebra.ι K p₁ * FreeAlgebra.ι K p₂ -
      FreeAlgebra.ι K p₂ * FreeAlgebra.ι K p₁) = wordToPoly K w₁ * wordToPoly K w₂ -
      wordToPoly K w₂ * wordToPoly K w₁ by simp [σ, hp12.symm]]
  exact apply_mem_semigroupGradedTIdealSpan (Or.inl (Or.inl ⟨x₀, y₀, i, rfl⟩)) hφ

private lemma wordToPoly_triple_rev_mem_idealJMU [Infinite X] {n : ℕ}
    (i j : Fin n) {w₁ w₂ w₃ : FreeMonoid (X × MatrixUnitSemigroup n)}
    (h1 : semigroupWordDeg w₁ = .unit i j) (h2 : semigroupWordDeg w₂ = .unit j i)
    (h3 : semigroupWordDeg w₃ = .unit i j) :
    wordToPoly K w₁ * wordToPoly K w₂ * wordToPoly K w₃ -
      wordToPoly K w₃ * wordToPoly K w₂ * wordToPoly K w₁ ∈ idealJMU K X n := by
  classical
  by_cases hij : i = j
  · subst hij
    have c1 := wordToPoly_comm_of_deg_unit_self (K := K) (X := X) i h1 (by
      rw [semigroupWordDeg_mul (ne_one_of_semigroupWordDeg_unit h2)
        (ne_one_of_semigroupWordDeg_unit h3), h2, h3, MatrixUnitSemigroup.unit_mul_unit_self])
    have c2 := wordToPoly_comm_of_deg_unit_self (K := K) (X := X) i h2 h3
    rw [show wordToPoly K w₁ * wordToPoly K w₂ * wordToPoly K w₃ -
        wordToPoly K w₃ * wordToPoly K w₂ * wordToPoly K w₁ =
        (wordToPoly K w₁ * wordToPoly K (w₂ * w₃) - wordToPoly K (w₂ * w₃) * wordToPoly K w₁) +
        (wordToPoly K w₂ * wordToPoly K w₃ - wordToPoly K w₃ * wordToPoly K w₂) *
          wordToPoly K w₁ by rw [wordToPoly_mul]; simp only [mul_assoc, sub_mul]; abel]
    exact (idealJMU K X n).add_mem c1 ((idealJMU K X n).mul_mem_right _ _ c2)
  · obtain ⟨x₀⟩ := (inferInstance : Nonempty X); obtain ⟨z₀, hzx⟩ := exists_ne x₀
    let p₁ : X × MatrixUnitSemigroup n := (x₀, .unit i j)
    let p₂ : X × MatrixUnitSemigroup n := (x₀, .unit j i)
    let p₃ : X × MatrixUnitSemigroup n := (z₀, .unit i j)
    have hp12 : p₁ ≠ p₂ := fun h ↦ hij (MatrixUnitSemigroup.unit.inj (congr_arg Prod.snd h)).1
    have hp13 : p₁ ≠ p₃ := fun h ↦ hzx (congr_arg Prod.fst h).symm
    have hp23 : p₂ ≠ p₃ := fun h ↦ hij (MatrixUnitSemigroup.unit.inj (congr_arg Prod.snd h)).2
    let σ : X × MatrixUnitSemigroup n → FreeMonoid (X × MatrixUnitSemigroup n) :=
      fun q ↦ if q = p₁ then w₁ else if q = p₂ then w₂ else if q = p₃ then w₃ else FreeMonoid.of q
    have hφ := isSemigroupGradedEndo_wordSubst (K := K) (σ := σ)
      (fun q ↦ by
        dsimp [σ]; split_ifs
        exacts [ne_one_of_semigroupWordDeg_unit h1, ne_one_of_semigroupWordDeg_unit h2,
          ne_one_of_semigroupWordDeg_unit h3, by simp])
      (fun q ↦ by dsimp [σ]; split_ifs with h1' h2' h3' <;> simp [p₁, p₂, p₃, *])
    rw [← show wordSubst (K := K) σ (FreeAlgebra.ι K p₁ * FreeAlgebra.ι K p₂ *
        FreeAlgebra.ι K p₃ - FreeAlgebra.ι K p₃ * FreeAlgebra.ι K p₂ * FreeAlgebra.ι K p₁) =
        wordToPoly K w₁ * wordToPoly K w₂ * wordToPoly K w₃ -
          wordToPoly K w₃ * wordToPoly K w₂ * wordToPoly K w₁ by
      simp [σ, hp12.symm, hp13.symm, hp23.symm]]
    exact apply_mem_semigroupGradedTIdealSpan (Or.inl (Or.inr ⟨x₀, x₀, z₀, i, j, hij, rfl⟩)) hφ

private lemma ofList_ne_one {α : Type*} {l : List α} (hl : l ≠ []) : FreeMonoid.ofList l ≠ 1 :=
  fun h ↦ hl (by simpa [FreeMonoid.ext_iff] using h)

private lemma wordToPoly_append {n : ℕ} (l₁ l₂ : List (X × MatrixUnitSemigroup n)) :
    wordToPoly K (FreeMonoid.ofList (l₁ ++ l₂)) =
      wordToPoly K (FreeMonoid.ofList l₁) * wordToPoly K (FreeMonoid.ofList l₂) := by
  rw [FreeMonoid.ofList_append, wordToPoly_mul]

private lemma mul_eq_unit_iff {n : ℕ} {s₁ s₂ : MatrixUnitSemigroup n} {a b : Fin n} :
    s₁ * s₂ = .unit a b ↔ ∃ c : Fin n, s₁ = .unit a c ∧ s₂ = .unit c b := by
  cases s₁ with
  | zero => simp [MatrixUnitSemigroup.zero_constructor_eq]
  | unit i j => cases s₂ with
    | zero => simp [MatrixUnitSemigroup.zero_constructor_eq]
    | unit k l =>
      rw [MatrixUnitSemigroup.unit_mul_unit]; by_cases hjk : j = k
      · subst hjk; simp [MatrixUnitSemigroup.unit.injEq]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
        refine ⟨fun h ↦ (by cases h), fun ⟨_, h1, h2⟩ ↦ ?_⟩
        simp only [MatrixUnitSemigroup.unit.injEq] at h1 h2
        exact absurd (h1.2.trans h2.1.symm) hjk

private lemma semigroupWordDeg_append {n : ℕ} {l₁ l₂ : List (X × MatrixUnitSemigroup n)}
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) : semigroupWordDeg (FreeMonoid.ofList (l₁ ++ l₂)) =
      semigroupWordDeg (FreeMonoid.ofList l₁) * semigroupWordDeg (FreeMonoid.ofList l₂) := by
  rw [FreeMonoid.ofList_append]; exact semigroupWordDeg_mul (ofList_ne_one h₁) (ofList_ne_one h₂)

private lemma semigroupWordDeg_split_unit {n : ℕ} {l₁ l₂ : List (X × MatrixUnitSemigroup n)}
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) {a b : Fin n}
    (h : semigroupWordDeg (FreeMonoid.ofList (l₁ ++ l₂)) = .unit a b) : ∃ c : Fin n,
      semigroupWordDeg (FreeMonoid.ofList l₁) = .unit a c ∧
      semigroupWordDeg (FreeMonoid.ofList l₂) = .unit c b := by
  rw [semigroupWordDeg_append h₁ h₂] at h; exact mul_eq_unit_iff.mp h

private lemma unit_left_of_cons {n : ℕ} {p : X × MatrixUnitSemigroup n}
    {tl : List (X × MatrixUnitSemigroup n)} {a b : Fin n}
    (h : semigroupWordDeg (FreeMonoid.ofList (p :: tl)) = .unit a b) :
    ∃ c : Fin n, p.2 = .unit a c := by
  cases tl with
  | nil => exact ⟨b, by simpa [semigroupWordDeg] using h⟩
  | cons q qs =>
    obtain ⟨c, h1, _⟩ := semigroupWordDeg_split_unit (l₁ := [p]) (l₂ := q :: qs)
      (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) h
    exact ⟨c, by simpa [semigroupWordDeg] using h1⟩

private lemma unit_right_of_append_singleton {n : ℕ}
    {A : List (X × MatrixUnitSemigroup n)} {r : X × MatrixUnitSemigroup n} {a b : Fin n}
    (h : semigroupWordDeg (FreeMonoid.ofList (A ++ [r])) = .unit a b) :
    ∃ c : Fin n, r.2 = .unit c b := by
  cases A with
  | nil => exact ⟨a, by simpa [semigroupWordDeg] using h⟩
  | cons x xs =>
    obtain ⟨c, _, h2⟩ := semigroupWordDeg_split_unit (l₁ := x :: xs) (l₂ := [r])
      (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) h
    exact ⟨c, by simpa [semigroupWordDeg] using h2⟩

private lemma prefix_deg_of_append {n : ℕ} {W' V : List (X × MatrixUnitSemigroup n)}
    {r : X × MatrixUnitSemigroup n} {a₀ b₀ a' c : Fin n} (hr : r.2 = .unit a' c)
    (h : semigroupWordDeg (FreeMonoid.ofList ((W' ++ [r]) ++ V)) = .unit a₀ b₀) :
    semigroupWordDeg (FreeMonoid.ofList (W' ++ [r])) = .unit a₀ c ∧
      (∀ {X_l : List (X × MatrixUnitSemigroup n)}, X_l ≠ [] →
        semigroupWordDeg (FreeMonoid.ofList X_l) = .unit a₀ c →
        semigroupWordDeg (FreeMonoid.ofList (X_l ++ V)) = .unit a₀ b₀) := by
  have hWne : W' ++ [r] ≠ [] := List.append_ne_nil_of_right_ne_nil W' (List.cons_ne_nil _ _)
  cases V with
  | nil =>
    rw [List.append_nil] at h; obtain ⟨_, hr'⟩ := unit_right_of_append_singleton h
    have hc : c = b₀ := (MatrixUnitSemigroup.unit.inj (hr.symm.trans hr')).2
    exact ⟨hc ▸ h, fun _ hX ↦ by rw [List.append_nil, hX, hc]⟩
  | cons _ _ =>
    obtain ⟨e, hW, hV⟩ := semigroupWordDeg_split_unit hWne (List.cons_ne_nil _ _) h
    obtain ⟨_, hr'⟩ := unit_right_of_append_singleton hW
    have he : e = c := (MatrixUnitSemigroup.unit.inj (hr'.symm.trans hr)).2
    subst he; refine ⟨hW, fun hXne hX ↦ ?_⟩
    rw [semigroupWordDeg_append hXne (List.cons_ne_nil _ _), hX, hV,
      MatrixUnitSemigroup.unit_mul_unit_self]

private lemma exists_adj_transition {α : Type*} (P : α → Prop) :
    ∀ (hd : α) (tl : List α), ¬ P hd → (∃ q ∈ tl, P q) →
      ∃ A r q B, hd :: tl = A ++ r :: q :: B ∧ ¬ P r ∧ P q := by
  classical
  intro hd tl hnh ⟨q₀, hqm, hqP⟩; induction tl generalizing hd with
  | nil => simp at hqm
  | cons x xs ih =>
    by_cases hx : P x
    · exact ⟨[], hd, x, xs, rfl, hnh, hx⟩
    · obtain ⟨A, r, q, B, heq, hnr, hq⟩ :=
        ih x hx ((List.mem_cons.mp hqm).resolve_left fun h ↦ hx (h ▸ hqP))
      exact ⟨hd :: A, r, q, B, by rw [heq]; rfl, hnr, hq⟩

private theorem wordToPoly_sub_mem_idealJMU_of_nodup_perm [Infinite X] {n : ℕ} :
    ∀ (m : ℕ) (l₁ l₂ : List (X × MatrixUnitSemigroup n)) (a₀ b₀ : Fin n),
      l₁.length = m → l₁.Nodup → l₁.Perm l₂ → l₁ ≠ [] →
      semigroupWordDeg (FreeMonoid.ofList l₁) = .unit a₀ b₀ →
      semigroupWordDeg (FreeMonoid.ofList l₂) = .unit a₀ b₀ →
      wordToPoly K (FreeMonoid.ofList l₁) - wordToPoly K (FreeMonoid.ofList l₂) ∈
        idealJMU K X n := by
  classical
  intro m; induction m with
  | zero => intro l₁ _ _ _ hm _ _ hne _ _; exact absurd (List.length_eq_zero_iff.mp hm) hne
  | succ m' ih =>
    intro l₁ l₂ a₀ b₀ hm hnd hperm hne hdeg₁ hdeg₂; cases l₁ with
    | nil => exact absurd rfl hne
    | cons p tl₁ => cases tl₁ with
      | nil => have hl2 : l₂ = [p] := List.perm_singleton.mp hperm.symm; subst hl2; simp
      | cons q₀ qs₀ =>
        let tl₁ := q₀ :: qs₀; have htl1_ne : tl₁ ≠ [] := List.cons_ne_nil q₀ qs₀
        have step_head : ∀ tl₂' : List (X × MatrixUnitSemigroup n),
            (p :: tl₁).Perm (p :: tl₂') →
            semigroupWordDeg (FreeMonoid.ofList (p :: tl₂')) = .unit a₀ b₀ →
            wordToPoly K (FreeMonoid.ofList (p :: tl₁)) -
              wordToPoly K (FreeMonoid.ofList (p :: tl₂')) ∈ idealJMU K X n := by
          intro tl₂' hperm' hdeg₂'
          have hpt := (List.perm_cons p).mp hperm'
          have htl2_ne : tl₂' ≠ [] := fun h ↦ htl1_ne (by simpa [h] using hpt.length_eq)
          obtain ⟨c₁, hp1, htl1_d⟩ := semigroupWordDeg_split_unit (l₁ := [p])
            (List.cons_ne_nil _ _) htl1_ne hdeg₁
          obtain ⟨c₂, hp2, htl2_d⟩ := semigroupWordDeg_split_unit (l₁ := [p])
            (List.cons_ne_nil _ _) htl2_ne hdeg₂'
          have hc12 : c₁ = c₂ := (MatrixUnitSemigroup.unit.inj
            ((by simpa [semigroupWordDeg] using hp1 : p.2 = .unit a₀ c₁).symm.trans
              (by simpa [semigroupWordDeg] using hp2 : p.2 = .unit a₀ c₂))).2
          rw [hc12] at htl1_d
          rw [FreeMonoid.ofList_cons p tl₁, FreeMonoid.ofList_cons p tl₂',
            wordToPoly_mul, wordToPoly_mul, ← mul_sub]
          exact (idealJMU K X n).mul_mem_left _ _ (ih tl₁ tl₂' c₂ b₀ (by simpa [tl₁] using hm)
            (List.nodup_cons.mp hnd).2 hpt htl1_ne htl1_d htl2_d)
        obtain ⟨L₁₂, L₃₄, hl2⟩ := List.append_of_mem (hperm.mem_iff.mp List.mem_cons_self)
        by_cases hL12 : L₁₂ = []
        · subst hL12; rw [hl2] at hperm hdeg₂ ⊢; exact step_head L₃₄ hperm hdeg₂
        · have hl2_nd : l₂.Nodup := hperm.nodup_iff.mp hnd
          have hp_notin : p ∉ L₁₂ := fun hp_in ↦ by
            rw [hl2, List.nodup_append] at hl2_nd
            exact hl2_nd.2.2 p hp_in p List.mem_cons_self rfl
          obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil L₁₂ hL12
          obtain ⟨A, r, q, B, hl1_eq, hr_notin, hq_in⟩ := exists_adj_transition
            (fun z ↦ z ∈ L₁₂) p tl₁ hp_notin ⟨x₀, (List.mem_cons.mp (hperm.symm.mem_iff.mp
              (by rw [hl2]; simp [hx₀]))).resolve_left fun h ↦ hp_notin (h ▸ hx₀), hx₀⟩
          obtain ⟨c, hL, hR⟩ := semigroupWordDeg_split_unit
            (List.append_ne_nil_of_right_ne_nil A (List.cons_ne_nil _ _))
            (List.cons_ne_nil _ _) (by
              rw [show (A ++ [r]) ++ (q :: B) = p :: tl₁ by
                simpa [List.append_assoc] using hl1_eq.symm]; exact hdeg₁)
          have hr_deg := (unit_right_of_append_singleton hL).choose_spec
          have hq_deg := (unit_left_of_cons hR).choose_spec
          obtain ⟨L₁, L₂', hL12_eq⟩ := List.append_of_mem hq_in
          have hr_mem34 : r ∈ p :: L₃₄ := by
            have h := hperm.mem_iff.mp (show r ∈ p :: tl₁ by rw [hl1_eq]; simp)
            rw [hl2, List.mem_append] at h; exact h.resolve_left hr_notin
          obtain ⟨L₃', L₄, h34_eq⟩ := List.append_of_mem hr_mem34
          let L₂ := q :: L₂'; let L₃ := L₃' ++ [r]
          have hl2_b : l₂ = L₁ ++ L₂ ++ L₃ ++ L₄ := by rw [hl2, hL12_eq, h34_eq]; simp [L₂, L₃]
          obtain ⟨tl₃, hL3_eq⟩ : ∃ tl₃, L₃ = p :: tl₃ := by
            cases L₃' with
            | nil => cases h34_eq; exact ⟨[], rfl⟩
            | cons _ xs => cases h34_eq; exact ⟨xs ++ [r], rfl⟩
          obtain ⟨d₀, hp_deg⟩ := unit_left_of_cons hdeg₁
          have hL3_ne : L₃ ≠ [] := by rw [hL3_eq]; exact List.cons_ne_nil _ _
          have hL2_ne : L₂ ≠ [] := List.cons_ne_nil _ _
          rw [show l₂ = (L₁ ++ L₂) ++ (L₃ ++ L₄) by rw [hl2_b]; simp] at hdeg₂
          obtain ⟨e₁, h12_d, h34_d⟩ := semigroupWordDeg_split_unit
            (List.append_ne_nil_of_right_ne_nil _ hL2_ne)
            (List.append_ne_nil_of_left_ne_nil hL3_ne _) hdeg₂
          have he₁ : e₁ = a₀ := by
            rw [show L₃ ++ L₄ = p :: (tl₃ ++ L₄) by rw [hL3_eq]; simp] at h34_d
            exact (MatrixUnitSemigroup.unit.inj
              ((unit_left_of_cons h34_d).choose_spec.symm.trans hp_deg)).1
          rw [he₁] at h12_d h34_d
          obtain ⟨hdeg_L3, h_concat_L4⟩ := prefix_deg_of_append hr_deg h34_d
          have h123_swap : wordToPoly K (FreeMonoid.ofList (L₁ ++ L₂ ++ L₃)) -
              wordToPoly K (FreeMonoid.ofList (L₃ ++ L₂ ++ L₁)) ∈ idealJMU K X n ∧
              semigroupWordDeg (FreeMonoid.ofList (L₃ ++ L₂ ++ L₁)) = .unit a₀ c := by
            by_cases hL1 : L₁ = []
            · subst hL1; rw [List.nil_append] at h12_d
              rw [(MatrixUnitSemigroup.unit.inj (hq_deg.symm.trans
                (unit_left_of_cons h12_d).choose_spec)).1] at hdeg_L3 ⊢
              refine ⟨?_, by rw [List.append_nil, semigroupWordDeg_append hL3_ne hL2_ne, hdeg_L3,
                h12_d, MatrixUnitSemigroup.unit_mul_unit_self]⟩
              rw [List.nil_append, List.append_nil, wordToPoly_append L₂ L₃,
                wordToPoly_append L₃ L₂]
              exact wordToPoly_comm_of_deg_unit_self (K := K) (X := X) a₀ h12_d hdeg_L3
            · obtain ⟨e₃, hL1_d, hL2_d⟩ := semigroupWordDeg_split_unit hL1 hL2_ne h12_d
              rw [(MatrixUnitSemigroup.unit.inj ((unit_left_of_cons hL2_d).choose_spec.symm.trans
                hq_deg)).1] at hL1_d hL2_d
              refine ⟨?_, by rw [semigroupWordDeg_append
                  (List.append_ne_nil_of_left_ne_nil hL3_ne _) hL1,
                semigroupWordDeg_append hL3_ne hL2_ne, hdeg_L3, hL2_d, hL1_d,
                MatrixUnitSemigroup.unit_mul_unit_self, MatrixUnitSemigroup.unit_mul_unit_self]⟩
              rw [wordToPoly_append (L₁ ++ L₂) L₃, wordToPoly_append L₁ L₂,
                wordToPoly_append (L₃ ++ L₂) L₁, wordToPoly_append L₃ L₂]
              exact wordToPoly_triple_rev_mem_idealJMU (K := K) (X := X) a₀ c hL1_d hL2_d hdeg_L3
          let l₂' := L₃ ++ L₂ ++ L₁ ++ L₄
          have hl2'_eq : l₂' = p :: (tl₃ ++ L₂ ++ L₁ ++ L₄) := by simp [l₂', hL3_eq]
          have hstep := step_head (tl₃ ++ L₂ ++ L₁ ++ L₄) (hperm.trans (by
            rw [← hl2'_eq, hl2_b]; simpa [l₂', List.append_assoc] using List.Perm.append_right L₄
              (List.perm_append_comm.trans (List.Perm.append_left L₃ List.perm_append_comm))))
            (hl2'_eq ▸ h_concat_L4 (List.append_ne_nil_of_left_ne_nil
              (List.append_ne_nil_of_left_ne_nil hL3_ne _) _) h123_swap.2)
          rw [show wordToPoly K (FreeMonoid.ofList (p :: tl₁)) -
              wordToPoly K (FreeMonoid.ofList l₂) =
            (wordToPoly K (FreeMonoid.ofList (p :: tl₁)) - wordToPoly K (FreeMonoid.ofList l₂')) -
            (wordToPoly K (FreeMonoid.ofList l₂) - wordToPoly K (FreeMonoid.ofList l₂')) by
              rw [hl2'_eq]; abel]
          refine (idealJMU K X n).sub_mem (hl2'_eq ▸ hstep) ?_
          rw [hl2_b, show l₂' = (L₃ ++ L₂ ++ L₁) ++ L₄ from rfl,
            wordToPoly_append (L₁ ++ L₂ ++ L₃) L₄,
            wordToPoly_append (L₃ ++ L₂ ++ L₁) L₄, ← sub_mul]
          exact (idealJMU K X n).mul_mem_right _ _ h123_swap.1

private lemma exists_perm_of_list_perm {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ σ : Equiv.Perm (Fin l₁.length),
      l₂ = List.ofFn fun i : Fin l₁.length ↦ l₁[(σ i).1]'(σ i).2 := by
  induction h with
  | nil => exact ⟨1, by simp⟩
  | @cons _ _ _ _ ih =>
    rcases ih with ⟨σ, ih⟩
    exact ⟨⟨Fin.cases 0 (fun j ↦ (σ j).succ), Fin.cases 0 (fun j ↦ (σ.symm j).succ),
      Fin.cases rfl (fun _ ↦ by simp), Fin.cases rfl (fun _ ↦ by simp)⟩,
      by rw [List.ofFn_succ, ih]; simp⟩
  | @swap _ _ _ =>
    refine ⟨Equiv.swap 0 1, List.ext_getElem (by simp) fun i hi _ ↦ ?_⟩
    rw [List.getElem_ofFn]; rcases i with _ | _ | i <;> simp [Equiv.swap_apply_def, Fin.ext_iff]
  | @trans a_l b_l c_l h₁₂ h₂₃ ih₁₂ ih₂₃ =>
    rcases ih₁₂ with ⟨σ₁, ih₁⟩; rcases ih₂₃ with ⟨σ₂, ih₂⟩
    let e : Fin b_l.length ≃ Fin a_l.length := finCongr h₁₂.length_eq.symm
    refine ⟨σ₁ * ((e.symm.trans σ₂).trans e),
      List.ext_getElem (by simp [h₁₂.length_eq, h₂₃.length_eq]) fun i hi _ ↦ ?_⟩
    simp only [ih₂, ih₁, List.getElem_ofFn, Equiv.Perm.mul_apply]
    exact congrArg (fun k : Fin a_l.length ↦ a_l[k.1]'k.2) (congrArg σ₁ (Fin.ext (by dsimp [e])))

private lemma list_perm_of_wordMultidegree_eq {α : Type*} {w₁ w₂ : FreeMonoid α}
    (h : FreeMonoid.wordMultidegree w₁ = FreeMonoid.wordMultidegree w₂) :
    w₁.toList.Perm w₂.toList := by
  classical
  refine List.perm_iff_count.mpr fun a ↦ ?_
  have h1 : FreeMonoid.varDegree a w₁ = FreeMonoid.varDegree a w₂ := by
    rw [← FreeMonoid.wordMultidegree_apply w₁ a, ← FreeMonoid.wordMultidegree_apply w₂ a, h]
  rwa [FreeMonoid.varDegree_def, FreeMonoid.varDegree_def] at h1

private lemma semigroupWordDeg_ofList_eq {X' T : Type*} [SemigroupWithZero T]
    (l : List (X' × T)) : semigroupWordDeg (FreeMonoid.ofList l) =
      match l.map Prod.snd with | [] => 0 | s :: ss => ss.foldl (· * ·) s := by
  cases l with
  | nil => rfl
  | cons p ps => simp [semigroupWordDeg, List.foldl_map]

private lemma semigroupWordDeg_eq_of_map_snd {X' Y' T : Type*} [SemigroupWithZero T]
    {l₁ : List (X' × T)} {l₂ : List (Y' × T)} (h : l₁.map Prod.snd = l₂.map Prod.snd) :
    semigroupWordDeg (FreeMonoid.ofList l₁) = semigroupWordDeg (FreeMonoid.ofList l₂) := by
  rw [semigroupWordDeg_ofList_eq, semigroupWordDeg_ofList_eq, h]

/-- Any two non-empty words with the same multidegree and the same non-zero `semigroupWordDeg`
are congruent modulo `idealJMU K X n`. -/
theorem wordToPoly_sub_mem_idealJMU_of_same_multidegree_and_deg [Infinite X] {n : ℕ}
    {w₁ w₂ : FreeMonoid (X × MatrixUnitSemigroup n)}
    (hmult : FreeMonoid.wordMultidegree w₁ = FreeMonoid.wordMultidegree w₂) {a₀ b₀ : Fin n}
    (hdeg1 : semigroupWordDeg w₁ = .unit a₀ b₀) (hdeg2 : semigroupWordDeg w₂ = .unit a₀ b₀) :
    wordToPoly K w₁ - wordToPoly K w₂ ∈ idealJMU K X n := by
  classical
  have hw₁ : w₁ ≠ 1 := ne_one_of_semigroupWordDeg_unit hdeg1
  obtain ⟨σ, hσ⟩ := exists_perm_of_list_perm (list_perm_of_wordMultidegree_eq hmult)
  let r := w₁.toList.length
  let v : Fin r → X × MatrixUnitSemigroup n := fun t ↦ w₁.toList[t.1]'t.2
  let y : Fin r → X := fun t ↦ Infinite.natEmbedding X t.1
  have hy : Function.Injective y := fun _ _ h ↦ Fin.ext ((Infinite.natEmbedding X).injective h)
  let m₁ := List.ofFn fun t : Fin r ↦ (y t, (v t).2)
  let m₂ := List.ofFn fun t : Fin r ↦ (y (σ t), (v (σ t)).2)
  have hm₁_nd : m₁.Nodup := List.nodup_ofFn.mpr fun _ _ h ↦ hy (congr_arg Prod.fst h)
  have hm₁_ne : m₁ ≠ [] := fun h ↦ hw₁ (FreeMonoid.ext (List.length_eq_zero_iff.mp
    (by simpa [m₁, r] using congr_arg List.length h)))
  have hm₁_deg : semigroupWordDeg (FreeMonoid.ofList m₁) = .unit a₀ b₀ := by
    rw [← FreeMonoid.ofList_toList w₁] at hdeg1
    exact (semigroupWordDeg_eq_of_map_snd (List.ext_getElem (by simp [m₁, r])
      fun _ _ _ ↦ by simp [m₁, v])).trans hdeg1
  have hm₂_deg : semigroupWordDeg (FreeMonoid.ofList m₂) = .unit a₀ b₀ := by
    have hmap : m₂.map Prod.snd = w₂.toList.map Prod.snd := by
      rw [hσ]; exact List.ext_getElem (by simp [m₂, r]) fun _ _ _ ↦ by simp [m₂, v]
    rw [← FreeMonoid.ofList_toList w₂] at hdeg2
    exact (semigroupWordDeg_eq_of_map_snd hmap).trans hdeg2
  have hml := wordToPoly_sub_mem_idealJMU_of_nodup_perm (K := K) m₁.length m₁ m₂ a₀ b₀
    rfl hm₁_nd (Equiv.Perm.ofFn_comp_perm σ _).symm hm₁_ne hm₁_deg hm₂_deg
  let σ_sub : X × MatrixUnitSemigroup n → FreeMonoid (X × MatrixUnitSemigroup n) :=
    fun q ↦ if h : ∃ t : Fin r, y t = q.1 ∧ (v t).2 = q.2 then
      FreeMonoid.of (v (Classical.choose h)) else FreeMonoid.of q
  have hφ := isSemigroupGradedEndo_wordSubst (K := K) (σ := σ_sub)
    (fun q ↦ by dsimp [σ_sub]; split_ifs <;> simp)
    (fun q ↦ by
      dsimp [σ_sub]; split_ifs with h
      · simpa using (Classical.choose_spec h).2
      · simp)
  have hsubst : ∀ t : Fin r,
      wordSubst (K := K) σ_sub (FreeAlgebra.ι K (y t, (v t).2)) = FreeAlgebra.ι K (v t) := by
    intro t; have h : ∃ t', y t' = y t ∧ (v t').2 = (v t).2 := ⟨t, rfl, rfl⟩
    rw [wordSubst_ι]; simp only [σ_sub, dite_eq_left_of_eq_true (eq_true h),
      hy (Classical.choose_spec h).1, wordToPoly_of]
  have hmem := (isSemigroupGradedTIdeal_semigroupGradedTIdealSpan _) (wordSubst σ_sub) hφ _ hml
  have himg : ∀ (g : Fin r → Fin r),
      wordSubst (K := K) σ_sub (wordToPoly K (FreeMonoid.ofList (List.ofFn fun t ↦
        (y (g t), (v (g t)).2)))) =
        wordToPoly K (FreeMonoid.ofList (List.ofFn fun t ↦ v (g t))) := fun g ↦ by
    rw [wordToPoly_ofList, map_list_prod, List.map_map, wordToPoly_ofList, List.map_ofFn,
      List.map_ofFn]
    exact congrArg (List.prod ∘ List.ofFn) (funext fun t ↦ hsubst (g t))
  have hw1_eq : w₁.toList = List.ofFn v :=
    List.ext_getElem (by simp [r]) fun _ _ _ ↦ by simp [v]
  rwa [map_sub, show wordSubst (K := K) σ_sub (wordToPoly K (FreeMonoid.ofList m₁)) =
      wordToPoly K w₁ from by rw [← FreeMonoid.ofList_toList w₁, hw1_eq]; exact himg id,
    show wordSubst (K := K) σ_sub (wordToPoly K (FreeMonoid.ofList m₂)) =
      wordToPoly K w₂ from by rw [← FreeMonoid.ofList_toList w₂, hσ]; exact himg σ] at hmem

private lemma evalZeroAlgHom_eq_zero_of_mem_muGeneric {n : ℕ} [NeZero n]
    {f : FreeAlgebra K (X × MatrixUnitSemigroup n)}
    (hf : f ∈ semigroupGradedTIdeal K X (muGenericSubalgebraGrading K X n)) :
    evalZeroAlgHom K f = 0 := by
  rw [mem_semigroupGradedTIdeal_muGeneric_iff] at hf
  have halg : (Algebra.ofId K (Matrix (Fin n) (Fin n) K)).comp (evalZeroAlgHom K) =
      (MvPolynomial.aeval (0 : (Fin n × Fin n) × X → K) :
        Omega1 K X n →ₐ[K] K).mapMatrix.comp (evalGenericMU K X n) := by
    apply FreeAlgebra.hom_ext; funext ⟨x, s⟩; cases s with
    | zero => simp [MatrixUnitSemigroup.zero_constructor_eq, Matrix.map_zero]
    | unit i j =>
      ext a b; simp [evalGenericMU_ι_unit, muGenericMatrix_apply]; split_ifs <;> simp
  have hzero : ((Algebra.ofId K (Matrix (Fin n) (Fin n) K)).comp (evalZeroAlgHom K)) f = 0 := by
    rw [halg, AlgHom.comp_apply, hf, map_zero]
  rw [AlgHom.comp_apply, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one] at hzero
  simpa [Matrix.smul_apply, Matrix.one_apply_eq] using congr_fun (congr_fun hzero 0) 0

private lemma tIdeal_smul_mem {A : Type*} [Ring A] [Algebra K A] (I : TwoSidedIdeal A) (c : K)
    {x : A} (hx : x ∈ I) : c • x ∈ I := by rw [Algebra.smul_def]; exact I.mul_mem_left _ _ hx

private lemma idealJMU_le_muGeneric (n : ℕ) :
    idealJMU K X n ≤ semigroupGradedTIdeal K X (muGenericSubalgebraGrading K X n) := fun _ hf ↦
  mem_semigroupGradedTIdeal_muGeneric_iff.mpr ((mem_semigroupGradedTIdeal_iff.mp
    (idealJMU_le_semigroupGradedTIdeal_muMatrix K X (S := Omega1 K X n) n hf))
    (muGenericMatrixValuation K X n)
    (isSemigroupGradedValuation_muGenericMatrixValuation K X n))

private lemma wordToPoly_mem_multidegreeGrading {n : ℕ} {D : (X × MatrixUnitSemigroup n) →₀ ℕ}
    {w : FreeMonoid (X × MatrixUnitSemigroup n)} (hwm : FreeMonoid.wordMultidegree w = D) :
    wordToPoly K w ∈ FreeAlgebra.multidegreeGrading K (X × MatrixUnitSemigroup n) D := by
  classical
  intro u hu; rw [wordCoeff_wordToPoly] at hu
  split_ifs at hu with hul; exacts [by rw [FreeMonoid.ext hul, hwm], absurd rfl hu]

private lemma support_sub_smul_subset {n : ℕ}
    [DecidableEq (FreeMonoid (X × MatrixUnitSemigroup n))]
    {g h : FreeAlgebra K (X × MatrixUnitSemigroup n)}
    {w₁ : FreeMonoid (X × MatrixUnitSemigroup n)} (h1 : FreeAlgebra.wordCoeff h w₁ = 1)
    (hother : ∀ w, w ≠ w₁ → FreeAlgebra.wordCoeff h w ≠ 0 →
      w ∈ (equivMonoidAlgebraFreeMonoid g).coeff.support) :
    (equivMonoidAlgebraFreeMonoid (g - FreeAlgebra.wordCoeff g w₁ • h)).coeff.support ⊆
      (equivMonoidAlgebraFreeMonoid g).coeff.support.erase w₁ := by
  intro w hw; rw [Finsupp.mem_support_iff, ← wordCoeff_def, wordCoeff_sub, wordCoeff_smul,
    smul_eq_mul] at hw
  refine Finset.mem_erase.mpr ⟨fun hww₁ ↦ hw (by simp [hww₁, h1]), ?_⟩
  by_cases hhw : wordCoeff h w = 0
  · exact Finsupp.mem_support_iff.mpr (by rw [← wordCoeff_def]; simpa [hhw] using hw)
  · exact hother w (fun e ↦ hw (by simp [e, h1])) hhw

private lemma multidegree_comp_mem_idealJMU [Infinite X] {n : ℕ} [NeZero n]
    (D : (X × MatrixUnitSemigroup n) →₀ ℕ) :
    ∀ (l : ℕ) (g : FreeAlgebra K (X × MatrixUnitSemigroup n)),
      (equivMonoidAlgebraFreeMonoid g).coeff.support.card ≤ l →
      g ∈ semigroupGradedTIdeal K X (muGenericSubalgebraGrading K X n) →
      g ∈ FreeAlgebra.multidegreeGrading K (X × MatrixUnitSemigroup n) D →
      g ∈ idealJMU K X n := by
  classical
  intro l; induction l with
  | zero =>
    intro g hc _ _; have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
    have hg0 : g = 0 := FreeAlgebra.ext fun w ↦ by
      rw [wordCoeff_zero, wordCoeff_def]; exact Finsupp.notMem_support_iff.mp (by simp [he])
    exact hg0 ▸ (idealJMU K X n).zero_mem
  | succ l ih =>
    intro g hcard hg_id hg_mult; let supp := (equivMonoidAlgebraFreeMonoid g).coeff.support
    by_cases hcard_le : supp.card ≤ l
    · exact ih g hcard_le hg_id hg_mult
    · obtain ⟨w₁, hw₁_mem⟩ : supp.Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr fun h ↦ hcard_le (by simp [supp, h])
      have hmem_c : ∀ {w}, w ∈ supp → wordCoeff g w ≠ 0 := fun hw ↦ by
        simpa [supp, wordCoeff_def] using Finsupp.mem_support_iff.mp hw
      have hc₁ := hmem_c hw₁_mem
      have hw_ne1 : ∀ {w}, wordCoeff g w ≠ 0 → w ≠ 1 := fun hc h1 ↦ hc (by
        rw [h1, ← evalZeroAlgHom_eq_wordCoeff_one]
        exact evalZeroAlgHom_eq_zero_of_mem_muGeneric hg_id)
      have hw₁_ne1 := hw_ne1 hc₁
      have hw₁_mult : FreeMonoid.wordMultidegree w₁ = D := hg_mult w₁ hc₁
      have step_reduce : ∀ (h : FreeAlgebra K (X × MatrixUnitSemigroup n)),
          h ∈ idealJMU K X n →
          h ∈ FreeAlgebra.multidegreeGrading K (X × MatrixUnitSemigroup n) D →
          (equivMonoidAlgebraFreeMonoid (g - wordCoeff g w₁ • h)).coeff.support ⊆
            supp.erase w₁ → g ∈ idealJMU K X n := fun h hh_id hh_m hsub ↦ by
        have hg'_id := (semigroupGradedTIdeal K X (muGenericSubalgebraGrading K X n)).sub_mem
          hg_id (tIdeal_smul_mem _ (wordCoeff g w₁) (idealJMU_le_muGeneric n hh_id))
        have hg'_m := (FreeAlgebra.multidegreeGrading K _ D).sub_mem hg_mult
          ((FreeAlgebra.multidegreeGrading K _ D).smul_mem (wordCoeff g w₁) hh_m)
        have hcard' := le_trans (Finset.card_le_card hsub)
          (Nat.lt_succ_iff.mp ((Finset.card_erase_lt_of_mem hw₁_mem).trans_le hcard))
        rw [show g = (g - wordCoeff g w₁ • h) + wordCoeff g w₁ • h by simp]
        exact (idealJMU K X n).add_mem (ih _ hcard' hg'_id hg'_m)
          (tIdeal_smul_mem _ (wordCoeff g w₁) hh_id)
      cases hdeg1 : semigroupWordDeg w₁ with
      | zero =>
        exact step_reduce _ (wordToPoly_mem_idealJMU_of_semigroupWordDeg_eq_zero hw₁_ne1 hdeg1)
          (wordToPoly_mem_multidegreeGrading hw₁_mult) (support_sub_smul_subset
            (wordCoeff_wordToPoly_self w₁) fun w hww₁ hcw ↦ by
              rw [wordCoeff_wordToPoly, ite_eq_right (fun e ↦ hww₁ (FreeMonoid.ext e))] at hcw
              exact absurd rfl hcw)
      | unit a₀ b₀ =>
        let d₀ := muWordEntryDeg w₁.toList
        have hcoeff_sum : (∑ w ∈ supp, wordCoeff g w *
            (evalGenericMU K X n (wordToPoly K w) a₀ b₀).coeff d₀) = 0 := by
          have hM := (mem_semigroupGradedTIdeal_muGeneric_iff).mp hg_id
          rw [show g = ∑ w ∈ supp, wordCoeff g w • wordToPoly K w from by
            simpa [supp, wordToPoly_def] using eq_sum_wordCoeff_list_prod_map_ι g] at hM
          simpa [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
            MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul] using
            congr_arg (fun M : Matrix (Fin n) (Fin n) (Omega1 K X n) ↦ (M a₀ b₀).coeff d₀) hM
        have h_w2 : ∃ w₂ ∈ supp, w₂ ≠ w₁ ∧ semigroupWordDeg w₂ = .unit a₀ b₀ := by
          by_contra! hno; apply hc₁; rw [← hcoeff_sum, Finset.sum_eq_single w₁]
          · rw [evalGenericMU_wordToPoly_of_ne_one hw₁_ne1, hdeg1]; dsimp only
            rw [Matrix.single_apply, ite_eq_left ⟨rfl, rfl⟩, MvPolynomial.coeff_monomial,
              ite_eq_left rfl, mul_one]
          · intro w hw_m hww₁; rw [evalGenericMU_wordToPoly_of_ne_one (hw_ne1 (hmem_c hw_m))]
            cases hdw : semigroupWordDeg w with
            | zero => dsimp only; simp
            | unit a' b' =>
              dsimp only; by_cases hab : a' = a₀ ∧ b' = b₀
              · rcases hab with ⟨rfl, rfl⟩; exact absurd hdw (hno w hw_m hww₁)
              · simp [hab]
          · exact fun hnot ↦ absurd hw₁_mem hnot
        obtain ⟨w₂, hw₂_mem, hw₂_ne, hdeg2⟩ := h_w2
        have hw₂_m : FreeMonoid.wordMultidegree w₂ = D := hg_mult w₂ (hmem_c hw₂_mem)
        have hsub : (equivMonoidAlgebraFreeMonoid (g - wordCoeff g w₁ •
            (wordToPoly K w₁ - wordToPoly K w₂))).coeff.support ⊆ supp.erase w₁ :=
          support_sub_smul_subset (by
            rw [wordCoeff_sub, wordCoeff_wordToPoly_self, wordCoeff_wordToPoly,
              ite_eq_right (fun e ↦ hw₂_ne (FreeMonoid.ext e).symm), sub_zero])
            fun w hww₁ hcw ↦ by
            rw [wordCoeff_sub, wordCoeff_wordToPoly, wordCoeff_wordToPoly,
              ite_eq_right (fun e ↦ hww₁ (FreeMonoid.ext e)), zero_sub, neg_ne_zero] at hcw
            by_cases hww₂ : w = w₂
            · exact hww₂ ▸ hw₂_mem
            · rw [ite_eq_right (fun e ↦ hww₂ (FreeMonoid.ext e))] at hcw; exact absurd rfl hcw
        exact step_reduce _ (wordToPoly_sub_mem_idealJMU_of_same_multidegree_and_deg
            (hw₁_mult.trans hw₂_m.symm) hdeg1 hdeg2)
          ((FreeAlgebra.multidegreeGrading K _ D).sub_mem
            (wordToPoly_mem_multidegreeGrading hw₁_mult)
            (wordToPoly_mem_multidegreeGrading hw₂_m)) hsub

end WordReduction

section MainTheorems

/-- **Theorem 7.4 (Part 1, `main.tex:934-940`)**:
For any commutative ring $K$, infinite alphabet $X$, and $n \ge 1$, the $MU_n$-graded polynomial
identities of the generic matrix algebra $R_1$ coincide with $J_{MU_n}$. -/
theorem semigroupGradedTIdeal_muGeneric_eq_idealJMU
    (K X : Type*) [CommRing K] [Infinite X] (n : ℕ) [NeZero n] :
    semigroupGradedTIdeal K X (muGenericSubalgebraGrading K X n) = idealJMU K X n := by
  classical
  refine le_antisymm ?_ (idealJMU_le_muGeneric n)
  intro f hf; rw [← FreeAlgebra.sum_multidegreePart_support f]
  refine sum_mem fun D _ ↦ multidegree_comp_mem_idealJMU D
    (equivMonoidAlgebraFreeMonoid (multidegreePart f D)).coeff.support.card
    (multidegreePart f D) le_rfl (multidegreePart_mem_semigroupGradedTIdeal_muGeneric hf D)
    (FreeAlgebra.multidegreePart_mem_multidegreeGrading f D)

/-- **Theorem 7.4 (Part 2, `main.tex:941-942`)**:
If $K$ is an infinite integral domain, $X$ is an infinite alphabet, and $n \ge 1$, then
$T_{MU_n}(M_n(K)) = J_{MU_n}$. -/
theorem semigroupGradedTIdeal_matrix_eq_idealJMU
    (K X : Type*) [CommRing K] [IsDomain K] [Infinite K] [Infinite X] (n : ℕ) [NeZero n] :
    semigroupGradedTIdeal K X (muMatrixGrading K K n) = idealJMU K X n :=
  le_antisymm ((semigroupGradedTIdeal_matrix_le_muGeneric n).trans
    (le_of_eq (semigroupGradedTIdeal_muGeneric_eq_idealJMU K X n)))
    (idealJMU_le_semigroupGradedTIdeal_muMatrix K X n)

/-- **Theorem 7.2 (Drensky--Bahturin, `main.tex:897-905`)**:
Let $K$ be a field of characteristic zero and $n \ge 1$. Then the $MU_n$-graded polynomial
identities of $M_n(K)$ follow from `(5)`, `(6)`, and `(7)`. -/
theorem semigroupGradedTIdeal_matrix_eq_idealJMU_of_charZero
    (K X : Type*) [Field K] [CharZero K] [Infinite X] (n : ℕ) [NeZero n] :
    semigroupGradedTIdeal K X (muMatrixGrading K K n) = idealJMU K X n :=
  semigroupGradedTIdeal_matrix_eq_idealJMU K X n

end MainTheorems

end Papers.arxiv_1403_4201
