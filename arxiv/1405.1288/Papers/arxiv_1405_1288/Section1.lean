module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pingzhi Yuan, Lihua You,
   "Some remarks on P, P_0, B and B_0 tensors", arXiv:1405.1288v3,
   https://arxiv.org/abs/1405.1288v3. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.StructuredTensor.BTensor

/-!
# Section 1: Introduction and Song–Qi Preliminaries

Formalization of the definitions, preliminaries, and cited theorems in Section 1 of Pingzhi Yuan
and Lihua You, *Some remarks on $P$, $P_0$, $B$ and $B_0$ tensors* (`arXiv:1405.1288v3`).

## Main declarations

* `Papers.arxiv_1405_1288.odd_isPosSemidef_homogForm_eq_zero`,
  `Papers.arxiv_1405_1288.odd_not_isPosDef`: odd-order vanishing of positive semidefinite
  homogeneous forms and nonexistence of odd-order positive definite tensors in positive dimension
  `0 < n`.
* `Papers.arxiv_1405_1288.isPTensor_iff_max_pos`: equivalence between `CubicTensor.IsPTensor`
  and positivity of `max_{i} x_i (A x^{m-1})_i` on `Fin n` (`0 < n`).
* `Papers.arxiv_1405_1288.thm13_part1_p_h`, `Papers.arxiv_1405_1288.thm13_part1_p_z`,
  `Papers.arxiv_1405_1288.thm13_part1_p0_h`, `Papers.arxiv_1405_1288.thm13_part1_p0_z`,
  `Papers.arxiv_1405_1288.thm13_part2_p`, `Papers.arxiv_1405_1288.thm13_part2_p0`,
  `Papers.arxiv_1405_1288.thm13_part3`, `Papers.arxiv_1405_1288.thm13_part4`,
  `Papers.arxiv_1405_1288.thm13_part5`: all five parts of Theorem 1.3 (Song–Qi Theorem 1).
* `Papers.arxiv_1405_1288.identity_odd_isBTensor`,
  `Papers.arxiv_1405_1288.identity_odd_not_isP0Tensor`,
  `Papers.arxiv_1405_1288.identity_odd_not_isPTensor`: an odd-order identity tensor is a
  $B$-tensor but neither a $P_0$-tensor nor a $P$-tensor (`0 < n`).

## Source correspondence

* `BPtensor20140516.tex` (`arXiv:1405.1288v3`), Section 1:
  - Positive semidefiniteness/definiteness remarks (lines 98–100) ->
    `odd_isPosSemidef_homogForm_eq_zero`, `odd_not_isPosDef`
  - Definition 1.1 -> `CubicTensor.IsP0Tensor`, `CubicTensor.IsPTensor`,
    `isPTensor_iff_max_pos`
  - Definition 1.2 -> `CubicTensor.IsBTensor`, `CubicTensor.IsB0Tensor`
  - Theorem 1.3 (citing Song–Qi Theorem 1) -> `thm13_part1_p_h`, `thm13_part1_p_z`,
    `thm13_part1_p0_h`, `thm13_part1_p0_z`, `thm13_part2_p`, `thm13_part2_p0`, `thm13_part3`,
    `thm13_part4`, `thm13_part5`
  - Odd-order identity tensor example (lines 162–164) -> `identity_odd_isBTensor`,
    `identity_odd_not_isP0Tensor`, `identity_odd_not_isPTensor`
-/

@[expose] public section

namespace Papers.arxiv_1405_1288

section Preliminaries
variable {m n : ℕ}

/-- Every odd-order positive semidefinite real cubic tensor has identically vanishing homogeneous
form. -/
theorem odd_isPosSemidef_homogForm_eq_zero (ho : Odd m) {A : CubicTensor m n ℝ}
    (hA : A.IsPosSemidef) (x : Fin n → ℝ) : A.homogForm x = 0 :=
  hA.homogForm_eq_zero_of_odd ho x

/-- No odd-order real cubic tensor in positive dimension `0 < n` is positive definite. -/
theorem odd_not_isPosDef (ho : Odd m) (hn : 0 < n) (A : CubicTensor m n ℝ) : ¬ A.IsPosDef :=
  CubicTensor.not_isPosDef_of_odd ho hn A

/-- In positive dimension `0 < n`, `A.IsPTensor` is equivalent to `max_i (x_i * (A x^{m-1})_i) > 0`
for every nonzero vector `x`. -/
theorem isPTensor_iff_max_pos (hn : 0 < n) (A : CubicTensor m n ℝ) :
    A.IsPTensor ↔
      ∀ x : Fin n → ℝ, x ≠ 0 →
        0 < Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
          (fun i ↦ x i * A.vecContract x i) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  simp only [CubicTensor.isPTensor_iff, Finset.lt_sup'_iff, Finset.mem_univ, true_and]

end Preliminaries

section Theorem13
variable {m n : ℕ}

/-- Every H-eigenvalue of an even-order (`0 < m`) $P$-tensor is strictly positive. -/
theorem thm13_part1_p_h (he : Even m) (hm : 0 < m) {A : CubicTensor m n ℝ} (hP : A.IsPTensor)
    {lam : ℝ} (hlam : A.IsHEigenvalue lam) : 0 < lam :=
  hP.hEigenvalue_pos he hm hlam

/-- Every Z-eigenvalue of a $P$-tensor is strictly positive (holds in particular for even
orders). -/
theorem thm13_part1_p_z {A : CubicTensor m n ℝ} (hP : A.IsPTensor)
    {lam : ℝ} (hlam : A.IsZEigenvalue lam) : 0 < lam :=
  hP.zEigenvalue_pos hlam

/-- Every H-eigenvalue of an even-order (`0 < m`) $P_0$-tensor is nonnegative. -/
theorem thm13_part1_p0_h (he : Even m) (hm : 0 < m) {A : CubicTensor m n ℝ} (hP0 : A.IsP0Tensor)
    {lam : ℝ} (hlam : A.IsHEigenvalue lam) : 0 ≤ lam :=
  hP0.hEigenvalue_nonneg he hm hlam

/-- Every Z-eigenvalue of a $P_0$-tensor is nonnegative (holds in particular for even orders). -/
theorem thm13_part1_p0_z {A : CubicTensor m n ℝ} (hP0 : A.IsP0Tensor)
    {lam : ℝ} (hlam : A.IsZEigenvalue lam) : 0 ≤ lam :=
  hP0.zEigenvalue_nonneg hlam

/-- A symmetric tensor of order `0 < m` is a $P$-tensor if and only if it is positive definite. -/
theorem thm13_part2_p (hm : 0 < m) {A : CubicTensor m n ℝ} (hS : A.IsSymmetric) :
    A.IsPTensor ↔ A.IsPosDef :=
  hS.isPTensor_iff_isPosDef hm

/-- A symmetric tensor of order `0 < m` is a $P_0$-tensor if and only if it is positive
semidefinite. -/
theorem thm13_part2_p0 (hm : 0 < m) {A : CubicTensor m n ℝ} (hS : A.IsSymmetric) :
    A.IsP0Tensor ↔ A.IsPosSemidef :=
  hS.isP0Tensor_iff_isPosSemidef hm

/-- There does not exist an odd-order symmetric $P$-tensor in positive dimension `0 < n`. -/
theorem thm13_part3 (ho : Odd m) (hn : 0 < n) :
    ¬ ∃ A : CubicTensor m n ℝ, A.IsSymmetric ∧ A.IsPTensor :=
  fun ⟨A, _, hP⟩ ↦ CubicTensor.not_isPTensor_of_odd ho hn A hP

/-- An odd-order $P$-tensor (in particular, any non-symmetric one) has no real Z-eigenvalues. -/
theorem thm13_part4 (ho : Odd m) (hm : 0 < m) {A : CubicTensor m n ℝ} (hP : A.IsPTensor)
    (lam : ℝ) : ¬ A.IsZEigenvalue lam :=
  hP.not_isZEigenvalue_of_odd ho hm lam

/-- Every real Z-eigenvalue of an odd-order $P_0$-tensor equals `0`. -/
theorem thm13_part5 (ho : Odd m) (hm : 0 < m) {A : CubicTensor m n ℝ} (hP0 : A.IsP0Tensor)
    {lam : ℝ} (hlam : A.IsZEigenvalue lam) : lam = 0 :=
  hP0.zEigenvalue_eq_zero_of_odd ho hm hlam

end Theorem13

section IdentityCounterexample
variable {m n : ℕ}

/-- Every odd-order identity tensor is a $B$-tensor (for arbitrary dimension `n`). -/
theorem identity_odd_isBTensor (ho : Odd m) :
    (CubicTensor.identity m n : CubicTensor m n ℝ).IsBTensor :=
  CubicTensor.isBTensor_identity ho.pos

/-- An odd-order identity tensor in positive dimension `0 < n` is not a $P_0$-tensor. -/
theorem identity_odd_not_isP0Tensor (ho : Odd m) (hn : 0 < n) :
    ¬ (CubicTensor.identity m n : CubicTensor m n ℝ).IsP0Tensor := by
  intro hP0
  let x : Fin n → ℝ := Pi.single ⟨0, hn⟩ (-1)
  have hx : x ≠ 0 := fun h ↦ by
    have h0 := congrFun h ⟨0, hn⟩
    norm_num [x] at h0
  obtain ⟨i, hi0, hi⟩ := hP0 x hx
  have hi_eq : i = ⟨0, hn⟩ := by
    by_contra hne
    exact hi0 (by simp [x, Pi.single_eq_of_ne hne])
  subst hi_eq
  rw [CubicTensor.vecContract_identity ho.pos] at hi
  simp only [x, Pi.single_eq_same, CubicTensor.powVec_apply] at hi
  rw [← pow_succ', Nat.sub_add_cancel ho.pos, ho.neg_one_pow] at hi
  norm_num at hi

/-- An odd-order identity tensor in positive dimension `0 < n` is not a $P$-tensor. -/
theorem identity_odd_not_isPTensor (ho : Odd m) (hn : 0 < n) :
    ¬ (CubicTensor.identity m n : CubicTensor m n ℝ).IsPTensor :=
  fun hP ↦ identity_odd_not_isP0Tensor ho hn hP.isP0Tensor

end IdentityCounterexample

end Papers.arxiv_1405_1288
