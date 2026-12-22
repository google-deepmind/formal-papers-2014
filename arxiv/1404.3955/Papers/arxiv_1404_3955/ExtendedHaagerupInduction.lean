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

public import Papers.arxiv_1404_3955.ExtendedHaagerupData
public import Papers.arxiv_1404_3955.RankReduction

/-!
# The induction matrices of the extended Haagerup subfactor

The first page of Morrison and Walker (arXiv:1404.3955v1) displays the two induction matrices
`I_EH1` (`6 × 22`) and `I_EH2` (`8 × 22`) of the centre of the extended Haagerup subfactor. This
module records them (`ehIEH1`, `ehIEH2`), stacks them into the `14 × 22` matrix
`A = [I_EH1; I_EH2]` (`ehA`), and verifies the properties claimed for them:

* `ehA_isAlgDecomp`: `A` is an algebraic decomposition of the annular matrix `ehM` with respect
  to the dimension vectors `ehV` and the global dimension `ehDimD` (so it satisfies everything
  that Theorem 2.1 demands of an induction matrix);
* `ehAPrime_isAlgDecomp`: the rows of `A` selected by `ehIdx`, forming the matrix `A'`
  (`ehAPrime`), are an algebraic decomposition of the reduced matrix `M'`, in accordance with
  Theorem 2.2;
* `ehA_col5_is_unit` and `ehA_four_groups_of_four`: the two observations made on page 1, that the
  fifth column is the tensor unit of the centre, and that there are four sets of four columns
  which restrict identically to both `EH1` and `EH2`.

That `A` is the *only* algebraic decomposition is the main theorem, proved in
`ExtendedHaagerup.lean`.
-/

public section

namespace Papers.arxiv_1404_3955

open Matrix BigOperators

section Page1Matrices

/-- The entries of the `6 × 22` induction matrix `I_EH1` printed on page 1 of the paper. -/
@[expose]
def ehIEH1Data : Array (Array ℕ) :=
#[
  #[1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[2, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1],
  #[1, 2, 1, 1, 0, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1],
  #[2, 4, 4, 1, 0, 2, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1],
  #[4, 5, 2, 1, 0, 3, 5, 5, 5, 5, 3, 3, 3, 3, 4, 4, 4, 4, 1, 1, 1, 1],
  #[1, 3, 2, 1, 0, 2, 3, 3, 3, 3, 1, 1, 1, 1, 2, 2, 2, 2, 1, 1, 1, 1]
]

/-- The `6 × 22` induction matrix `I_EH1` printed on page 1 of the paper: the entry `(X, U)` is
the multiplicity of the simple object `X` of `EH1` in the restriction of the simple object `U`
of the centre. -/
@[expose]
def ehIEH1 : Matrix (Fin 6) (Fin 22) ℕ :=
  fun i j => (ehIEH1Data.getD i.val #[]).getD j.val 0

/-- The entries of the `8 × 22` induction matrix `I_EH2` printed on page 1 of the paper. -/
@[expose]
def ehIEH2Data : Array (Array ℕ) :=
#[
  #[2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1],
  #[2, 2, 1, 1, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1],
  #[1, 4, 4, 1, 0, 3, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1],
  #[3, 4, 2, 1, 0, 2, 4, 4, 4, 4, 2, 2, 2, 2, 3, 3, 3, 3, 1, 1, 1, 1],
  #[3, 4, 2, 1, 0, 2, 4, 4, 4, 4, 2, 2, 2, 2, 3, 3, 3, 3, 1, 1, 1, 1],
  #[1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0],
  #[1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0]
]

/-- The `8 × 22` induction matrix `I_EH2` printed on page 1 of the paper. -/
@[expose]
def ehIEH2 : Matrix (Fin 8) (Fin 22) ℕ :=
  fun i j => (ehIEH2Data.getD i.val #[]).getD j.val 0

/-- The stacked induction matrix `A = [I_EH1; I_EH2]`, a `14 × 22` matrix whose first six rows
are `I_EH1` and whose last eight rows are `I_EH2`. -/
@[expose]
def ehA : Matrix (Fin 14) (Fin 22) ℕ :=
  fun i j => Fin.addCases (m := 6) (n := 8) (motive := fun _ => ℕ) (ehIEH1 · j) (ehIEH2 · j) i

@[simp]
lemma ehA_castAdd (x : Fin 6) (j : Fin 22) : ehA (Fin.castAdd 8 x) j = ehIEH1 x j :=
  Fin.addCases_left x

@[simp]
lemma ehA_natAdd (y : Fin 8) (j : Fin 22) : ehA (Fin.natAdd 6 y) j = ehIEH2 y j :=
  Fin.addCases_right y

/-- The reduced induction matrix `A'`: the six rows of `A` selected by `ehIdx`. Its columns are
in reverse lexicographic order. -/
@[expose]
def ehAPrime : Matrix (Fin 6) (Fin 22) ℕ := ehA.submatrix ehIdx id

/-- `A = R A'`: the stacked matrix is recovered from its six selected rows. -/
lemma ehA_eq_R_ehAPrime :
    ehA.map (Nat.cast : ℕ → ℚ) = ehR * ehAPrime.map (Nat.cast : ℕ → ℚ) := by
  have hZ : ehA.map (Nat.cast : ℕ → ℤ) = ehRInt * ehAPrime.map (Nat.cast : ℕ → ℤ) := by decide
  ext i j
  have hij := congrArg (Int.cast : ℤ → ℚ) (congrFun (congrFun hZ i) j)
  simpa [ehR, Matrix.mul_apply] using hij

end Page1Matrices

section AlgebraicDecomposition

lemma ehAPrime_isDecomposition : IsDecomposition ehMPrime ehAPrime := by
  rw [isDecomposition_iff]
  decide

lemma ehA_isDecomposition : IsDecomposition ehM ehA := by
  rw [isDecomposition_iff]
  decide

/-- The reduced matrix `A'` is an algebraic decomposition of `(M', v R, D)`: it satisfies
`M' = A' A'ᵀ`, and every column pairs with the reduced dimension vector to a d-number dividing
the global dimension. -/
theorem ehAPrime_isAlgDecomp : IsAlgDecomp ehMPrime ehVR ehDimD.toComplex ehAPrime := by
  rw [isAlgDecomp_iff]
  refine ⟨ehAPrime_isDecomposition, fun j => ?_⟩
  rw [isAlgCol_ehVR_iff]
  revert j
  decide

/-- The stacked matrix `A = [I_EH1; I_EH2]` of page 1 is an algebraic decomposition of
`(ehM, ehV, ehDimD)`. By rank reduction (Theorem 2.2) this follows from the corresponding
statement for `A'`. -/
theorem ehA_isAlgDecomp : IsAlgDecomp ehM ehV ehDimD.toComplex ehA := by
  rw [rank_reduction_idx_algDecomp_iff ehM ehV ehDimD.toComplex ehIdx ehR ehR_submatrix_id
    ehM_eq_R_MPrime_RT ehA, ehMPrime_eq_submatrix, ehV_mulVec_ehR]
  exact ⟨ehAPrime_isAlgDecomp, ehA_eq_R_ehAPrime⟩

/-- The dimension of the `j`-th simple object of the centre, computed by restricting to `EH1`
(`a = 0`) or to `EH2` (`a = 1`), is the pairing of the `j`-th column of `A'` with the reduced
dimension vector. In particular the two restrictions give the same dimension. -/
lemma ehA_col_dot_ehV (a : Fin 2) (j : Fin 22) :
    ∑ i : Fin 14, (ehA i j : ℂ) * ehV a i =
      (ehDotVR (Vec6.ofFin fun c => ehAPrime c j)).toComplex := by
  have hw : ∀ i : Fin 14, (ehA i j : ℚ) = ∑ c : Fin 6, ehR i c * (ehAPrime c j : ℚ) := fun i => by
    simpa [Matrix.mul_apply] using congrFun (congrFun ehA_eq_R_ehAPrime i) j
  rw [dot_mulVec_R (ehV a) ehR (fun i => ehA i j) (fun c => ehAPrime c j) hw,
    ehDotVR_toComplex _ a]
  exact Finset.sum_congr rfl fun c _ => by rw [ehV_mul_ehR_eq_ehVR]

end AlgebraicDecomposition

section Page1Observations

/-- Page 1 of the paper observes that the fifth column corresponds to `1 ∈ Z(C)`: it restricts
to the tensor units of `EH1` and of `EH2`, and has dimension `1`. -/
theorem ehA_col5_is_unit :
    (∀ i : Fin 6, ehIEH1 i 4 = if i = 0 then 1 else 0) ∧
    (∀ i : Fin 8, ehIEH2 i 4 = if i = 0 then 1 else 0) ∧
    (∑ i : Fin 14, (ehA i 4 : ℂ) * ehV 0 i = 1) ∧
    (∑ i : Fin 14, (ehA i 4 : ℂ) * ehV 1 i = 1) := by
  have hdim : (ehDotVR (Vec6.ofFin fun c => ehAPrime c 4)).toComplex = 1 := by
    have hd : ehDotVR (Vec6.ofFin fun c => ehAPrime c 4) = ⟨1, 0, 0⟩ := rfl
    rw [hd, CubicInt.toComplex_one]
  exact ⟨by decide, by decide, (ehA_col_dot_ehV 0 4).trans hdim, (ehA_col_dot_ehV 1 4).trans hdim⟩

/-- Page 1 of the paper observes that there are four sets of four objects in `Z(C)` which each
restrict the same way to both `EH1` and `EH2`. These are columns 7 to 10, 11 to 14, 15 to 18 and
19 to 22 (indices `6..9`, `10..13`, `14..17`, `18..21` here). -/
theorem ehA_four_groups_of_four :
    (∀ i : Fin 14, ehA i 6 = ehA i 7 ∧ ehA i 6 = ehA i 8 ∧ ehA i 6 = ehA i 9) ∧
    (∀ i : Fin 14, ehA i 10 = ehA i 11 ∧ ehA i 10 = ehA i 12 ∧ ehA i 10 = ehA i 13) ∧
    (∀ i : Fin 14, ehA i 14 = ehA i 15 ∧ ehA i 14 = ehA i 16 ∧ ehA i 14 = ehA i 17) ∧
    (∀ i : Fin 14, ehA i 18 = ehA i 19 ∧ ehA i 18 = ehA i 20 ∧ ehA i 18 = ehA i 21) := by
  decide

end Page1Observations

end Papers.arxiv_1404_3955
