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

public import Papers.arxiv_1404_3955.AlgebraicDecomposition

/-!
# New columns and Theorem 2.4

This module formalizes the end of Section 2 of Morrison and Walker (arXiv:1404.3955v1): the
enumeration of algebraic decompositions one column at a time.

Given a partial algebraic decomposition `B` of `(M, v, D)`, the paper defines a **new column**
for `B` by six conditions (`IsNewCol`), and Theorem 2.4 asserts that every partial algebraic
decomposition with columns in reverse lexicographic order arises by appending a new column to a
shorter one.

## Main definitions

* `TopLeftMinorZero N p`: the top left `p × p` block of `N` is zero, and `IsMaxZeroMinor N p`:
  `p` is the greatest such number.
* `snocCol B w`: the matrix `B` with the column `w` appended, and `takeCols hk A`: the first `k`
  columns of `A`.
* `IsNewCol M v D B w`: `w` is a new column for `B`.
* `ReachableByNewCols M v D B`: `B` is obtained from the empty matrix by repeatedly appending
  new columns.

## Main results

* `isNewCol_cond4_of_cond6`: condition (4) of a new column follows from condition (6), as
  remarked in the paper.
* `isPartialAlgDecomp_snocCol_of_isNewCol`: appending a new column to a partial algebraic
  decomposition in reverse lexicographic order gives another one.
* `theorem_2_4_prefix_isNewCol` and `theorem_2_4_algDecomp_reachable` (Theorem 2.4): if `A` is an
  algebraic decomposition with columns in reverse lexicographic order, then each column of `A` is
  a new column for the columns before it, so the enumeration finds `A`.
* `theorem_2_4_arbitrary_partial_counterexample`: Theorem 2.4 as literally stated, for an
  arbitrary partial algebraic decomposition in reverse lexicographic order, is false.

## How the statements here differ from the paper

Condition (2) forces a new column to be nonzero in the first row in which the residual is
nonzero. A partial algebraic decomposition that is not an initial segment of a complete one need
not have this property, so Theorem 2.4 is proved for the initial segments of algebraic
decompositions. This is all that the enumeration of algebraic decompositions requires.

We read "the top left `p`-by-`p` minor is exactly zero" as saying that the block is the zero
matrix, and state condition (4), `w i ≤ N i j / w j`, in the division free form
`w i * w j ≤ N i j`.
-/

public section

namespace Papers.arxiv_1404_3955

open Matrix

/-! ### Appending and truncating columns -/

section Columns

variable {n m k : ℕ}

/-- The matrix `B` with the column `w` appended on the right. -/
def snocCol (B : Matrix (Fin n) (Fin k) ℕ) (w : Fin n → ℕ) : Matrix (Fin n) (Fin (k + 1)) ℕ :=
  fun i j => Fin.lastCases (w i) (fun j' => B i j') j

/-- The first `k` columns of an `n × m` matrix `A`, for `k ≤ m`. -/
def takeCols (hk : k ≤ m) (A : Matrix (Fin n) (Fin m) ℕ) : Matrix (Fin n) (Fin k) ℕ :=
  fun i j => A i (Fin.castLE hk j)

@[simp]
lemma snocCol_castSucc (B : Matrix (Fin n) (Fin k) ℕ) (w : Fin n → ℕ) (i : Fin n) (j : Fin k) :
    snocCol B w i j.castSucc = B i j :=
  Fin.lastCases_castSucc ..

@[simp]
lemma snocCol_last (B : Matrix (Fin n) (Fin k) ℕ) (w : Fin n → ℕ) (i : Fin n) :
    snocCol B w i (Fin.last k) = w i :=
  Fin.lastCases_last ..

@[simp]
lemma takeCols_apply (hk : k ≤ m) (A : Matrix (Fin n) (Fin m) ℕ) (i : Fin n) (j : Fin k) :
    takeCols hk A i j = A i (Fin.castLE hk j) := by
  rfl

lemma takeCols_self (A : Matrix (Fin n) (Fin m) ℕ) : takeCols le_rfl A = A := by
  rfl

/-- The first `k + 1` columns of `A` are the first `k` columns followed by column `k`. -/
lemma snocCol_takeCols (hk : k + 1 ≤ m) (A : Matrix (Fin n) (Fin m) ℕ) :
    snocCol (takeCols (Nat.le_of_succ_le hk) A) (fun i => A i ⟨k, hk⟩) = takeCols hk A := by
  ext i j
  induction j using Fin.lastCases with
  | last => rw [snocCol_last]; rfl
  | cast j => rw [snocCol_castSucc]; rfl

/-- Appending the column `w` subtracts the rank one matrix `w wᵀ` from the residual. -/
lemma residual_snocCol (M : Matrix (Fin n) (Fin n) ℕ) (B : Matrix (Fin n) (Fin k) ℕ)
    (w : Fin n → ℕ) : residual M (snocCol B w) = residual M B - outer w := by
  rw [residual_eq_sub_sum, residual_eq_sub_sum, Fin.sum_univ_castSucc, sub_sub]
  simp only [snocCol_castSucc, snocCol_last]

/-- The Gram matrix identity `(snocCol B w) * (snocCol B w)ᵀ = B * Bᵀ + w wᵀ`. -/
lemma snocCol_mul_transpose (B : Matrix (Fin n) (Fin k) ℕ) (w : Fin n → ℕ) :
    ((snocCol B w) * (snocCol B w)ᵀ).map (Nat.cast : ℕ → ℤ) =
      (B * Bᵀ).map (Nat.cast : ℕ → ℤ) + outer w := by
  rw [map_natCast_mul_transpose, map_natCast_mul_transpose, Fin.sum_univ_castSucc]
  simp only [snocCol_castSucc, snocCol_last]

/-- If `A` is a decomposition of `M`, then the residual of the first `k` columns of `A` is the
sum of the rank one matrices `a aᵀ` over the remaining columns `a` of `A`. -/
lemma IsDecomposition.residual_takeCols {M : Matrix (Fin n) (Fin n) ℕ}
    {A : Matrix (Fin n) (Fin m) ℕ} (hA : IsDecomposition M A) (hk : k ≤ m) :
    residual M (takeCols hk A) = ∑ c : Fin m with k ≤ c.val, outer fun i => A i c := by
  -- The columns `c < k` of `A` are the columns of `takeCols hk A`.
  have hlt : ∑ c : Fin m with ¬ k ≤ c.val, outer (fun i => A i c) =
      ∑ c : Fin k, outer fun i => takeCols hk A i c := by
    have himage : Finset.univ.map (Fin.castLEEmb hk) =
        Finset.univ.filter fun c : Fin m => ¬ k ≤ c.val := by
      ext c
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, not_le]
      exact ⟨fun ⟨a, ha⟩ => ha ▸ a.isLt, fun hc => ⟨⟨c, hc⟩, rfl⟩⟩
    rw [← himage, Finset.sum_map]
    rfl
  rw [residual_eq_sub_sum, ← hlt, sub_eq_iff_eq_add, Finset.sum_filter_add_sum_filter_not,
    ← map_natCast_mul_transpose, ← (isDecomposition_iff M A).mp hA]

end Columns

/-! ### New columns -/

section NewColumn

variable {n k : ℕ} {ι K : Type*} [Field K]

/-- The top left `p × p` block of `N` is zero. This is how we read "the top left `p`-by-`p`
minor of `N` is exactly zero" in condition (2) of a new column. -/
def TopLeftMinorZero (N : Matrix (Fin n) (Fin n) ℤ) (p : ℕ) : Prop :=
  ∀ i j : Fin n, i.val < p → j.val < p → N i j = 0

/-- `p` is the greatest number, at most `n`, such that the top left `p × p` block of the `n × n`
matrix `N` is zero. -/
def IsMaxZeroMinor (N : Matrix (Fin n) (Fin n) ℤ) (p : ℕ) : Prop :=
  p ≤ n ∧ TopLeftMinorZero N p ∧ ∀ q : ℕ, q ≤ n → TopLeftMinorZero N q → q ≤ p

/-- A vector `w` is a **new column** for the partial algebraic decomposition `B` of `(M, v, D)`
if it satisfies conditions (1) to (6) of Section 2. Write `N = M - B * Bᵀ` for the residual.

1. Each `w i ≥ 0`. This holds because `w` has natural number entries.
2. If `p` is the greatest number such that the top left `p × p` block of `N` is zero, then the
   entry of `w` in the next row is positive (when there is a next row, that is `p < n`).
3. If `B` has a last column `u`, then `w ≤ u` in the lexicographic order.
4. `w i * w j ≤ N i j` for each `j ≤ i`.
5. `w` satisfies the algebraic conditions determined by `v` and `D`.
6. `N - w wᵀ` is a non-negative matrix.

The five conjuncts are conditions (2) to (6), in this order. -/
def IsNewCol (M : Matrix (Fin n) (Fin n) ℕ) (v : ι → Fin n → K) (D : K)
    (B : Matrix (Fin n) (Fin k) ℕ) (w : Fin n → ℕ) : Prop :=
  (∀ p : ℕ, IsMaxZeroMinor (residual M B) p → ∀ hp : p < n, 0 < w ⟨p, hp⟩) ∧
  (∀ hk : 0 < k, ColLexLE w (fun i => B i ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ∧
  (∀ i j : Fin n, j ≤ i → ((w i * w j : ℕ) : ℤ) ≤ residual M B i j) ∧
  IsAlgCol v D w ∧
  IsNonnegResidual (residual M B - outer w)

lemma isNewCol_iff (M : Matrix (Fin n) (Fin n) ℕ) (v : ι → Fin n → K) (D : K)
    (B : Matrix (Fin n) (Fin k) ℕ) (w : Fin n → ℕ) :
    IsNewCol M v D B w ↔
      (∀ p : ℕ, IsMaxZeroMinor (residual M B) p → ∀ hp : p < n, 0 < w ⟨p, hp⟩) ∧
      (∀ hk : 0 < k, ColLexLE w (fun i => B i ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ∧
      (∀ i j : Fin n, j ≤ i → ((w i * w j : ℕ) : ℤ) ≤ residual M B i j) ∧
      IsAlgCol v D w ∧
      IsNonnegResidual (residual M B - outer w) := Iff.rfl

/-- "Condition (4) is redundant with (6)" (Section 2): if `N - w wᵀ` is a non-negative matrix
then `w i * w j ≤ N i j` for all `i` and `j`. This uses that non-negative matrices are entrywise
non-negative. -/
lemma isNewCol_cond4_of_cond6 (N : Matrix (Fin n) (Fin n) ℤ) (w : Fin n → ℕ)
    (h6 : IsNonnegResidual (N - Matrix.of fun i j => (w i : ℤ) * (w j : ℤ))) :
    ∀ i j : Fin n, j ≤ i → ((w i * w j : ℕ) : ℤ) ≤ N i j := by
  intro i j _
  have hij := ((isNonnegResidual_iff _).mp h6).left i j
  rw [Matrix.sub_apply, Matrix.of_apply, sub_nonneg] at hij
  exact_mod_cast hij

/-- Appending a column `w` that is lexicographically at most the last column of `B` preserves
reverse lexicographic order. -/
lemma RevLexOrdered.snocCol {B : Matrix (Fin n) (Fin k) ℕ} (hOrd : RevLexOrdered B)
    {w : Fin n → ℕ}
    (hw : ∀ hk : 0 < k, ColLexLE w (fun i => B i ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) :
    RevLexOrdered (snocCol B w) := by
  rw [revLexOrdered_iff] at hOrd ⊢
  intro j₁ j₂ h
  induction j₂ using Fin.lastCases with
  | last =>
    induction j₁ using Fin.lastCases with
    | last => exact colLexLE_refl _
    | cast j₁ =>
      have hk : 0 < k := j₁.pos
      have hlast : j₁ ≤ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ := Nat.le_sub_one_of_lt j₁.isLt
      simpa only [snocCol_last, snocCol_castSucc] using
        colLexLE_trans (hw hk) (hOrd j₁ _ hlast)
  | cast j₂ =>
    induction j₁ using Fin.lastCases with
    | last => exact absurd h (Fin.castSucc_lt_last j₂).not_ge
    | cast j₁ =>
      simpa only [snocCol_castSucc] using hOrd j₁ j₂ (Fin.castSucc_le_castSucc_iff.mp h)

/-- Appending a new column to a partial algebraic decomposition with columns in reverse
lexicographic order gives a partial algebraic decomposition with one more column, again in
reverse lexicographic order. This is the step of the enumeration described after
Theorem 2.4. -/
lemma isPartialAlgDecomp_snocCol_of_isNewCol
    {M : Matrix (Fin n) (Fin n) ℕ} {v : ι → Fin n → K} {D : K}
    {B : Matrix (Fin n) (Fin k) ℕ} {w : Fin n → ℕ}
    (hB : IsPartialAlgDecomp M v D B) (hOrd : RevLexOrdered B)
    (hw : IsNewCol M v D B w) :
    IsPartialAlgDecomp M v D (snocCol B w) ∧ RevLexOrdered (snocCol B w) := by
  obtain ⟨-, h3, -, h5, h6⟩ := hw
  refine ⟨(isPartialAlgDecomp_iff ..).mpr ⟨?_, fun j => ?_⟩, hOrd.snocCol h3⟩
  · rwa [residual_snocCol]
  · induction j using Fin.lastCases with
    | last => simpa only [snocCol_last] using h5
    | cast j => simpa only [snocCol_castSucc] using hB.isAlgCol j

end NewColumn

/-! ### Theorem 2.4 -/

section Theorem24

variable {n m k : ℕ}

/-- The first `k` columns of an algebraic decomposition form a partial algebraic
decomposition. -/
lemma takeCols_isPartialAlgDecomp (hk : k ≤ m) {ι K : Type*} [Field K]
    {M : Matrix (Fin n) (Fin n) ℕ} {v : ι → Fin n → K} {D : K}
    {A : Matrix (Fin n) (Fin m) ℕ} (hA : IsAlgDecomp M v D A) :
    IsPartialAlgDecomp M v D (takeCols hk A) := by
  refine (isPartialAlgDecomp_iff ..).mpr ⟨?_, fun j => hA.isAlgCol (Fin.castLE hk j)⟩
  rw [hA.isDecomposition.residual_takeCols hk]
  exact isNonnegResidual_sum _ fun c _ => outer_isNonnegResidual _

/-- If `A` is a decomposition of `M`, then the top left `p × p` block of the residual of the
first `k` columns of `A` is zero exactly when the first `p` rows of the remaining columns of `A`
are zero. Indeed the diagonal entry `N i i` of the residual is the sum of the squares `(A i c)²`
over the remaining columns `c`. -/
private lemma IsDecomposition.topLeftMinorZero_residual_takeCols_iff
    {M : Matrix (Fin n) (Fin n) ℕ} {A : Matrix (Fin n) (Fin m) ℕ} (hA : IsDecomposition M A)
    (hk : k ≤ m) (p : ℕ) :
    TopLeftMinorZero (residual M (takeCols hk A)) p ↔
      ∀ i : Fin n, i.val < p → ∀ c : Fin m, k ≤ c.val → A i c = 0 := by
  have hN : ∀ i j : Fin n, residual M (takeCols hk A) i j =
      ∑ c : Fin m with k ≤ c.val, (A i c : ℤ) * (A j c : ℤ) := fun i j => by
    simp only [hA.residual_takeCols hk, Matrix.sum_apply, outer_apply]
  constructor
  · intro hp i hi c hc
    have hdiag := hp i i hi hi
    rw [hN, Finset.sum_eq_zero_iff_of_nonneg fun c _ => mul_self_nonneg _] at hdiag
    exact_mod_cast mul_self_eq_zero.mp (hdiag c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩))
  · intro h i j hi _
    rw [hN]
    refine Finset.sum_eq_zero fun c hc => ?_
    rw [h i hi c (Finset.mem_filter.mp hc).right, Nat.cast_zero, zero_mul]

/-- **Theorem 2.4**, sharp form. Let `A` be an algebraic decomposition of `(M, v, D)` whose
columns are in reverse lexicographic order. Then, for each `k`, column `k` of `A` is a new column
for the partial algebraic decomposition formed by the columns of `A` before it.

The paper states this for an arbitrary partial algebraic decomposition in reverse lexicographic
order; in that generality condition (2) can fail, see
`theorem_2_4_arbitrary_partial_counterexample`.

The substance is condition (2). Let `p` be greatest such that the top left `p × p` block of the
residual `N` of the first `k` columns is zero. Then the first `p` rows of the remaining columns
of `A` vanish, and some remaining column `c` is nonzero in row `p`. Since column `k` is
lexicographically at least column `c` and both vanish above row `p`, column `k` is nonzero in
row `p`. -/
theorem theorem_2_4_prefix_isNewCol (hk : k + 1 ≤ m) {ι K : Type*} [Field K]
    {M : Matrix (Fin n) (Fin n) ℕ} {v : ι → Fin n → K} {D : K}
    {A : Matrix (Fin n) (Fin m) ℕ} (hA : IsAlgDecomp M v D A) (hOrd : RevLexOrdered A) :
    IsNewCol M v D (takeCols (Nat.le_of_succ_le hk) A) (fun i => A i ⟨k, hk⟩) := by
  have hDecomp : IsDecomposition M A := hA.isDecomposition
  rw [revLexOrdered_iff] at hOrd
  -- Condition (6): the residual of the first `k + 1` columns is a non-negative matrix.
  have h6 : IsNonnegResidual (residual M (takeCols (Nat.le_of_succ_le hk) A) -
      outer fun i => A i ⟨k, hk⟩) := by
    rw [← residual_snocCol, snocCol_takeCols]
    exact (takeCols_isPartialAlgDecomp hk hA).isNonnegResidual
  refine ⟨fun p ⟨_, hpZero, hpMax⟩ hpn => ?_, fun hkpos => ?_,
    isNewCol_cond4_of_cond6 _ _ (by rwa [outer_eq_of] at h6), hA.isAlgCol ⟨k, hk⟩, h6⟩
  · -- Condition (2). The first `p` rows of the columns `c ≥ k` of `A` vanish.
    rw [hDecomp.topLeftMinorZero_residual_takeCols_iff] at hpZero
    -- Some column `c ≥ k` is positive in row `p`: otherwise the top left `(p + 1) × (p + 1)`
    -- block of the residual would be zero, contradicting the maximality of `p`.
    obtain ⟨c, hkc, hc⟩ : ∃ c : Fin m, k ≤ c.val ∧ 0 < A ⟨p, hpn⟩ c := by
      by_contra hall
      have hSucc : TopLeftMinorZero (residual M (takeCols (Nat.le_of_succ_le hk) A)) (p + 1) := by
        rw [hDecomp.topLeftMinorZero_residual_takeCols_iff]
        intro i hi c hc
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact hpZero i hlt c hc
        · exact Nat.eq_zero_of_not_pos fun hpos => hall ⟨c, hc, hpos⟩
      exact absurd (hpMax (p + 1) hpn hSucc) (Nat.lt_irrefl p)
    -- Columns `k` and `c` agree above row `p`, and column `c` is at most column `k`.
    have hagree : ∀ i : Fin n, i < ⟨p, hpn⟩ → A i c = A i ⟨k, hk⟩ := fun i hi =>
      (hpZero i hi c hkc).trans (hpZero i hi ⟨k, hk⟩ le_rfl).symm
    exact hc.trans_le ((colLexLE_iff _ _).mp (hOrd ⟨k, hk⟩ c hkc) ⟨p, hpn⟩ hagree)
  · -- Condition (3): column `k` of `A` is at most column `k - 1`.
    exact hOrd ⟨k - 1, by omega⟩ ⟨k, hk⟩ (Nat.sub_le k 1)

/-- The matrices obtained from the empty matrix by repeatedly appending a new column: the
output of the enumeration described after Theorem 2.4. -/
inductive ReachableByNewCols {n : ℕ} {ι K : Type*} [Field K]
    (M : Matrix (Fin n) (Fin n) ℕ) (v : ι → Fin n → K) (D : K) :
    ∀ {k : ℕ}, Matrix (Fin n) (Fin k) ℕ → Prop
  | empty : ReachableByNewCols M v D (fun _ j => Fin.elim0 j)
  | snoc {k : ℕ} {B : Matrix (Fin n) (Fin k) ℕ} {w : Fin n → ℕ} :
      ReachableByNewCols M v D B → IsNewCol M v D B w →
      ReachableByNewCols M v D (snocCol B w)

/-- **Theorem 2.4**, completeness of the enumeration. Every algebraic decomposition `A` of
`(M, v, D)` whose columns are in reverse lexicographic order is obtained from the empty matrix by
repeatedly appending a new column. -/
theorem theorem_2_4_algDecomp_reachable {ι K : Type*} [Field K]
    {M : Matrix (Fin n) (Fin n) ℕ} {v : ι → Fin n → K} {D : K}
    {A : Matrix (Fin n) (Fin m) ℕ} (hA : IsAlgDecomp M v D A) (hOrd : RevLexOrdered A) :
    ReachableByNewCols M v D A := by
  -- By induction on `k`, the first `k` columns of `A` are reachable.
  have hprefix : ∀ (k : ℕ) (hk : k ≤ m), ReachableByNewCols M v D (takeCols hk A) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hEmpty : takeCols hk A = fun _ j => Fin.elim0 j := by
        ext i j
        exact Fin.elim0 j
      rw [hEmpty]
      exact ReachableByNewCols.empty
    | succ k ih =>
      intro hk
      rw [← snocCol_takeCols hk A]
      exact (ih (Nat.le_of_succ_le hk)).snoc (theorem_2_4_prefix_isNewCol hk hA hOrd)
  exact hprefix m le_rfl

/-- Theorem 2.4 fails for arbitrary partial algebraic decompositions. For `M` the `2 × 2`
identity matrix, `v = (1, 1)` and `D = 1`, the one column matrix `B = (0, 1)ᵀ` is a partial
algebraic decomposition in reverse lexicographic order, but it is not obtained by appending a
new column to the empty matrix: the residual of the empty matrix is `M`, so condition (2)
requires the first entry of a new column to be positive. -/
theorem theorem_2_4_arbitrary_partial_counterexample :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℕ) (v : Fin 1 → Fin 2 → ℚ) (D : ℚ)
      (B : Matrix (Fin 2) (Fin 1) ℕ),
      IsPartialAlgDecomp M v D B ∧ RevLexOrdered B ∧
      ¬ ∃ (B₀ : Matrix (Fin 2) (Fin 0) ℕ) (w : Fin 2 → ℕ),
          snocCol B₀ w = B ∧ IsNewCol M v D B₀ w := by
  refine ⟨1, fun _ _ => 1, 1, !![0; 1], (isPartialAlgDecomp_iff ..).mpr ⟨?_, fun j => ?_⟩, ?_, ?_⟩
  · -- The residual is `diag(1, 0)`, the rank one matrix of the column `(1, 0)ᵀ`.
    have hRes : residual (1 : Matrix (Fin 2) (Fin 2) ℕ) !![0; 1] = outer ![1, 0] := by
      ext i j
      rw [residual_apply, outer_apply]
      fin_cases i <;> fin_cases j <;> simp
    rw [hRes]
    exact outer_isNonnegResidual _
  · -- The dot product of the column `(0, 1)ᵀ` with `v = (1, 1)` is `1`.
    have h1 : IsOstrikDNumber ((1 : ℤ) : ℚ) ∧ AlgIntDvd ((1 : ℤ) : ℚ) 1 :=
      ⟨isOstrikDNumber_intCast 1, algIntDvd_one_left isIntegral_one⟩
    refine (isAlgCol_iff ..).mpr fun a => ?_
    fin_cases j
    simpa [Fin.sum_univ_two] using h1
  · rw [revLexOrdered_iff]
    intro j₁ j₂ _
    rw [Subsingleton.elim j₁ j₂]
    exact colLexLE_refl _
  · rintro ⟨B₀, w, hSnoc, hNew⟩
    -- The top left entry of the residual `M` of the empty matrix is nonzero, so `p = 0`.
    have hMax : IsMaxZeroMinor (residual (1 : Matrix (Fin 2) (Fin 2) ℕ) B₀) 0 := by
      refine ⟨Nat.zero_le 2, fun i _ hi => absurd hi (Nat.not_lt_zero _), fun q _ hq => ?_⟩
      by_contra hqpos
      have hq0 : ((0 : Fin 2) : ℕ) < q := Nat.lt_of_not_le hqpos
      have h00 := hq 0 0 hq0 hq0
      simp [residual_apply] at h00
    -- Condition (2) then says `w 0 > 0`, but the first entry of `B` is `0`.
    have hpos : 0 < w 0 := hNew.left 0 hMax (by omega)
    have hw0 : w 0 = 0 := by
      rw [← snocCol_last B₀ w 0, hSnoc]
      rfl
    omega

end Theorem24

end Papers.arxiv_1404_3955
