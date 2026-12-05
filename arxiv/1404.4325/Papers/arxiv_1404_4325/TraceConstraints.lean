module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei B. Rutkevich, "On the spectrum of
   the discrete $1d$ Schr\"odinger operator with an arbitrary even potential", arXiv:1404.4325
   (v1), https://arxiv.org/abs/1404.4325. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1404_4325.HalfChainParity

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Data.Matrix.Basis

/-!
# Trace-Power Constraints and Eliminated Eigenvalue Relations

Trace-power constraints between `evenHalfMatrix` and `oddHalfMatrix` for powers $k = 1, \dots, 5$,
bridge to eigenvalue power sums over $\mathbb{C}$, eliminated polynomial constraints on the
eigenvalue power sums (unnumbered Remark in Section 2, item (2)), and counterexamples documenting
the boundary and exponent discrepancies in `arXiv:1404.4325v1`, under standard Lean axioms.

## Main declarations

- `trace_evenHalfMatrix_eq`, `trace_evenHalfMatrix_sq_eq`, `trace_evenHalfMatrix_cube_eq`,
  `trace_evenHalfMatrix_pow_four_eq`, `trace_evenHalfMatrix_pow_five_eq`: trace-power
  constraints for $k = 1, \dots, 5$.
- `trace_pow_eq_sum_roots_charpoly_pow`, `sum_roots_evenHalfMatrix_pow_one_eq`,
  `sum_roots_evenHalfMatrix_pow_two_eq`, `sum_roots_evenHalfMatrix_pow_three_eq`,
  `sum_roots_cube_sub_eq_sq_constraint`: eigenvalue power-sum identities and eliminated
  potential-free degree-4 polynomial constraint for $M \ge 2$.
- `trace_cube_counterexample_M1`, `trace_pow_four_source_typo_counterexample`,
  `trace_pow_five_counterexample_M2`: formalization-note counterexamples.

## Source correspondence

Corresponds to Section 2 (Eq. (2.10) and unnumbered Remark items (2)–(3)) of
`main.tex` (`arXiv:1404.4325v1`).

## Formalization notes

1. In Eq. (2.10) (line 186 of `arXiv:1404.4325v1`), the fourth-power trace identity prints
   $-8 b_M^2$ instead of $-8 b_M^3$; proved with $-8 b_M^3$ in `trace_evenHalfMatrix_pow_four_eq`
   and witnessed for all $M \ge 2$ by `trace_pow_four_source_typo_counterexample`.
2. In Eq. (2.10) (lines 184–189), powers $k = 3, 4$ require $M \ge 2$ and $k = 5$ requires
   $M \ge 3$; witnessed by `trace_cube_counterexample_M1` and `trace_pow_five_counterexample_M2`
   (see `README.md`, `## Formalization Notes`).
-/

public section

noncomputable section

open scoped BigOperators Matrix
open Polynomial

namespace Papers.arxiv_1404_4325

private lemma cornerProj_mul_cornerProj {M : ℕ} {R : Type*} [CommRing R] :
    cornerProj (R := R) M * cornerProj (R := R) M = cornerProj (R := R) M := by
  by_cases hM : M = 0
  · subst hM; ext i; exact Fin.elim0 i
  · rw [cornerProj_eq_single (Nat.one_le_iff_ne_zero.mpr hM),
      Matrix.single_mul_single_same, mul_one]

private lemma trace_mul_cornerProj {M : ℕ} {R : Type*} [CommRing R] (hM : 1 ≤ M)
    (A : Matrix (Fin M) (Fin M) R) :
    (A * cornerProj (R := R) M).trace = A ⟨M - 1, by omega⟩ ⟨M - 1, by omega⟩ := by
  let e : Fin M := ⟨M - 1, by omega⟩
  rw [cornerProj_eq_single hM]
  change ∑ i : Fin M, (A * Matrix.single e e (1 : R)) i i = A e e
  rw [Finset.sum_eq_single e]
  · rw [Matrix.mul_single_apply_same, mul_one]
  · intro i _ hi
    rw [Matrix.mul_apply, Finset.sum_eq_zero]; intro l _; simp [Matrix.single, Ne.symm hi]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma trace_cornerProj {M : ℕ} {R : Type*} [CommRing R] (hM : 1 ≤ M) :
    (cornerProj (R := R) M).trace = 1 := by
  simpa using trace_mul_cornerProj hM (1 : Matrix (Fin M) (Fin M) R)

private lemma trace_mul_cornerProj_mul_cornerProj {M : ℕ} {R : Type*} [CommRing R] (hM : 1 ≤ M)
    (A B : Matrix (Fin M) (Fin M) R) :
    (A * cornerProj (R := R) M * B * cornerProj (R := R) M).trace =
      A ⟨M - 1, by omega⟩ ⟨M - 1, by omega⟩ * B ⟨M - 1, by omega⟩ ⟨M - 1, by omega⟩ := by
  let e : Fin M := ⟨M - 1, by omega⟩
  rw [trace_mul_cornerProj hM, cornerProj_eq_single hM, Matrix.mul_apply, Finset.sum_eq_single e]
  · rw [Matrix.mul_single_apply_same, mul_one]
  · intro k _ hk
    have hz : (A * Matrix.single e e (1 : R)) e k = 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_zero]; intro l _; simp [Matrix.single, Ne.symm hk]
    rw [hz, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma neg_two_smul_matrix {n : Type*} {R : Type*} [CommRing R] (X : Matrix n n R) :
    (-2 : R) • X = -(X + X) := by
  ext i j; simp; ring

private lemma trace_mul_mul_right_cycle {n : Type*} [Fintype n] {R : Type*} [CommRing R]
    (A B C : Matrix n n R) : (A * (B * C)).trace = (C * A * B).trace := by
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]

private lemma sum_centerMatrix_last {M : ℕ} {R : Type*} [CommRing R] (hM : 2 ≤ M)
    (b : Fin M → R) (f : Fin M → R) :
    ∑ j : Fin M, centerMatrix b ⟨M - 1, by omega⟩ j * f j =
      b ⟨M - 1, by omega⟩ * f ⟨M - 1, by omega⟩ - f ⟨M - 2, by omega⟩ := by
  have h := tridiag_mulVec_apply (centerMatrix b)
    (fun r s hrs ↦ by rw [centerMatrix_apply]; simp [hrs]) f ⟨M - 1, by omega⟩
  have h0 : 0 < M - 1 := by omega
  have h1 : ¬ (M - 1 + 1 < M) := by omega
  have hsub : (⟨M - 1 - 1, by omega⟩ : Fin M) = ⟨M - 2, by omega⟩ := Fin.ext (by dsimp; omega)
  simp only [Matrix.mulVec, dotProduct, h0, h1, ↓reduceDIte, sub_zero, hsub] at h
  rw [centerMatrix_apply, ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne] at h
  exact h

private lemma centerMatrix_sq_last_apply {M : ℕ} {R : Type*} [CommRing R] (hM : 2 ≤ M)
    (b : Fin M → R) (j : Fin M) :
    (centerMatrix b ^ 2) ⟨M - 1, by omega⟩ j =
      if j = ⟨M - 1, by omega⟩ then b ⟨M - 1, by omega⟩ ^ 2 + 1
      else if j = ⟨M - 2, by omega⟩ then -(b ⟨M - 1, by omega⟩ + b ⟨M - 2, by omega⟩)
      else if (j : ℕ) + 3 = M then 1 else 0 := by
  rw [sq, Matrix.mul_apply, sum_centerMatrix_last hM, centerMatrix_apply, centerMatrix_apply]
  set e : Fin M := ⟨M - 1, by omega⟩; set e1 : Fin M := ⟨M - 2, by omega⟩
  by_cases hj0 : j = e
  · subst hj0
    have hne : e1 ≠ e := fun h ↦ by have := congrArg Fin.val h; dsimp [e, e1] at this; omega
    have hc : (e1 : ℕ) + 1 = e ∨ (e : ℕ) + 1 = e1 := Or.inl (by dsimp [e, e1]; omega)
    simp only [↓reduceIte, hne, hc]; ring
  · by_cases hj1 : j = e1
    · subst hj1
      have hne : e ≠ e1 := fun h ↦ by have := congrArg Fin.val h; dsimp [e, e1] at this; omega
      have hc : (e : ℕ) + 1 = e1 ∨ (e1 : ℕ) + 1 = e := Or.inr (by dsimp [e, e1]; omega)
      simp only [hj0, ↓reduceIte, hne, hc]; ring
    · have hnot0 : ¬ ((e : ℕ) + 1 = j ∨ (j : ℕ) + 1 = e) := by
        rintro (h | h)
        · dsimp [e] at h; omega
        · exact hj1 (Fin.ext (by dsimp [e, e1] at h ⊢; omega))
      have hiff : ((e1 : ℕ) + 1 = j ∨ (j : ℕ) + 1 = e1) ↔ (j : ℕ) + 3 = M :=
        ⟨fun h ↦ by
          rcases h with h | h
          · exact absurd (Fin.ext (by dsimp [e, e1] at h ⊢; omega)) hj0
          · dsimp [e1] at h; omega,
         fun h ↦ Or.inr (by dsimp [e1]; omega)⟩
      simp only [hj0, hj1, Ne.symm hj0, Ne.symm hj1, hnot0, hiff, ↓reduceIte]
      split_ifs <;> ring

private lemma centerMatrix_sq_transpose {M : ℕ} {R : Type*} [CommRing R] (b : Fin M → R) :
    (centerMatrix b ^ 2)ᵀ = centerMatrix b ^ 2 := by
  rw [sq, Matrix.transpose_mul, centerMatrix_transpose, ← sq]

private lemma centerMatrix_cube_last_last {M : ℕ} {R : Type*} [CommRing R] (hM : 2 ≤ M)
    (b : Fin M → R) :
    (centerMatrix b ^ 3) ⟨M - 1, by omega⟩ ⟨M - 1, by omega⟩ =
      b ⟨M - 1, by omega⟩ ^ 3 + 2 * b ⟨M - 1, by omega⟩ + b ⟨M - 2, by omega⟩ := by
  rw [pow_succ', Matrix.mul_apply, sum_centerMatrix_last hM]
  have h10 : (centerMatrix b ^ 2) ⟨M - 2, by omega⟩ ⟨M - 1, by omega⟩ =
      (centerMatrix b ^ 2) ⟨M - 1, by omega⟩ ⟨M - 2, by omega⟩ := by
    simpa [Matrix.transpose_apply] using
      congrFun (congrFun (centerMatrix_sq_transpose b) ⟨M - 1, by omega⟩) ⟨M - 2, by omega⟩
  have h00 := centerMatrix_sq_last_apply hM b ⟨M - 1, by omega⟩
  have h01 := centerMatrix_sq_last_apply hM b ⟨M - 2, by omega⟩
  have hne : (⟨M - 2, by omega⟩ : Fin M) ≠ ⟨M - 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  simp only [↓reduceIte] at h00; simp only [hne, ↓reduceIte] at h01
  rw [h00, h10, h01]; ring

private lemma centerMatrix_pow_four_last_last {M : ℕ} {R : Type*} [CommRing R] (hM : 3 ≤ M)
    (b : Fin M → R) :
    (centerMatrix b ^ 4) ⟨M - 1, by omega⟩ ⟨M - 1, by omega⟩ =
      b ⟨M - 1, by omega⟩ ^ 4 + 3 * b ⟨M - 1, by omega⟩ ^ 2 +
        2 * b ⟨M - 2, by omega⟩ * b ⟨M - 1, by omega⟩ + b ⟨M - 2, by omega⟩ ^ 2 + 2 := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, Matrix.mul_apply]
  have hterm : ∀ j : Fin M,
      (centerMatrix b ^ 2) ⟨M - 1, by omega⟩ j * (centerMatrix b ^ 2) j ⟨M - 1, by omega⟩ =
        ((centerMatrix b ^ 2) ⟨M - 1, by omega⟩ j) ^ 2 := fun j ↦ by
    have := congrFun (congrFun (centerMatrix_sq_transpose b) ⟨M - 1, by omega⟩) j
    rw [Matrix.transpose_apply] at this; rw [this, ← sq]
  simp_rw [hterm]
  let e0 : Fin M := ⟨M - 1, by omega⟩; let e1 : Fin M := ⟨M - 2, by omega⟩
  let e2 : Fin M := ⟨M - 3, by omega⟩
  have h01 : e0 ≠ e1 := fun h ↦ by have := congrArg Fin.val h; dsimp [e0, e1] at this; omega
  have h02 : e0 ≠ e2 := fun h ↦ by have := congrArg Fin.val h; dsimp [e0, e2] at this; omega
  have h12 : e1 ≠ e2 := fun h ↦ by have := congrArg Fin.val h; dsimp [e1, e2] at this; omega
  rw [← Finset.sum_subset (Finset.subset_univ ({e0, e1, e2} : Finset (Fin M)))]
  · rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]
    have c0 := centerMatrix_sq_last_apply (by omega) b e0
    have c1 := centerMatrix_sq_last_apply (by omega) b e1
    have c2 := centerMatrix_sq_last_apply (by omega) b e2
    have h2 : (e2 : ℕ) + 3 = M := by dsimp [e2]; omega
    simp only [↓reduceIte, e0] at c0; simp only [h01.symm, ↓reduceIte, e0, e1] at c1
    simp only [h02.symm, h12.symm, h2, ↓reduceIte, e0, e1, e2] at c2
    rw [c0, c1, c2]; ring
  · intro j _ hj
    have c := centerMatrix_sq_last_apply (by omega) b j
    have hj0 : j ≠ e0 := fun h ↦ hj (by simp [h])
    have hj1 : j ≠ e1 := fun h ↦ hj (by simp [h])
    have hj2 : (j : ℕ) + 3 ≠ M := fun h ↦
      hj (by simp [show j = e2 from Fin.ext (by dsimp [e2]; omega)])
    simp only [hj0, hj1, hj2, ↓reduceIte, e0, e1] at c; rw [c, zero_pow two_ne_zero]

/-- First-power trace constraint $\mathrm{Tr}(H^{(ev)}) = -2 + \mathrm{Tr}(H^{(od)})$
for $M \ge 1$. -/
theorem trace_evenHalfMatrix_eq {M : ℕ} {R : Type*} [CommRing R] (hM : 1 ≤ M) (b : Fin M → R) :
    (evenHalfMatrix b).trace = -2 + (oddHalfMatrix b).trace := by
  rw [evenHalfMatrix_eq_center_sub, oddHalfMatrix_eq_center_add,
    Matrix.trace_sub, Matrix.trace_add, trace_cornerProj hM]; ring

/-- Second-power trace constraint
$\mathrm{Tr}((H^{(ev)})^2) = -4 b_{M-1} + \mathrm{Tr}((H^{(od)})^2)$ for $M \ge 1$. -/
theorem trace_evenHalfMatrix_sq_eq {M : ℕ} {R : Type*} [CommRing R] (hM : 1 ≤ M) (b : Fin M → R) :
    (evenHalfMatrix b ^ 2).trace = -4 * b ⟨M - 1, by omega⟩ + (oddHalfMatrix b ^ 2).trace := by
  rw [evenHalfMatrix_eq_center_sub, oddHalfMatrix_eq_center_add]
  set C := centerMatrix b; set P := cornerProj (R := R) M
  have h1 : (C - P) ^ 2 = C ^ 2 - C * P - P * C + P * P := by noncomm_ring
  have h2 : (C + P) ^ 2 = C ^ 2 + C * P + P * C + P * P := by noncomm_ring
  rw [h1, h2, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_mul_comm P C, trace_mul_cornerProj hM C]
  simp only [C, centerMatrix_apply, ↓reduceIte]; ring

/-- Third-power trace constraint
$\mathrm{Tr}((H^{(ev)})^3) = -8 - 6 b_{M-1}^2 + \mathrm{Tr}((H^{(od)})^3)$ for $M \ge 2$. -/
theorem trace_evenHalfMatrix_cube_eq {M : ℕ} {R : Type*} [CommRing R] (hM : 2 ≤ M)
    (b : Fin M → R) :
    (evenHalfMatrix b ^ 3).trace =
      -8 - 6 * b ⟨M - 1, by omega⟩ ^ 2 + (oddHalfMatrix b ^ 3).trace := by
  rw [evenHalfMatrix_eq_center_sub, oddHalfMatrix_eq_center_add]
  set C := centerMatrix b; set P := cornerProj (R := R) M
  have hP2 : P * P = P := cornerProj_mul_cornerProj
  have hdiff : (C - P) ^ 3 - (C + P) ^ 3 =
      (-2 : R) • (C ^ 2 * P + C * P * C + P * C ^ 2 + P * P * P) := by
    rw [neg_two_smul_matrix]; noncomm_ring
  refine eq_add_of_sub_eq ?_
  rw [← Matrix.trace_sub, hdiff, Matrix.trace_smul, smul_eq_mul]
  simp only [Matrix.trace_add, Matrix.mul_assoc, hP2]
  rw [trace_mul_mul_right_cycle C P C, ← sq, Matrix.trace_mul_comm P (C ^ 2),
    trace_mul_cornerProj (by omega) (C ^ 2), trace_cornerProj (by omega)]
  have hC2 := centerMatrix_sq_last_apply hM b ⟨M - 1, by omega⟩
  simp only [↓reduceIte] at hC2; rw [hC2]; ring

/-- Fourth-power trace constraint
$\mathrm{Tr}((H^{(ev)})^4) = -8 b_{M-2} - 24 b_{M-1} - 8 b_{M-1}^3 + \mathrm{Tr}((H^{(od)})^4)$
for $M \ge 2$. -/
theorem trace_evenHalfMatrix_pow_four_eq {M : ℕ} {R : Type*} [CommRing R] (hM : 2 ≤ M)
    (b : Fin M → R) :
    (evenHalfMatrix b ^ 4).trace =
      -8 * b ⟨M - 2, by omega⟩ - 24 * b ⟨M - 1, by omega⟩ - 8 * b ⟨M - 1, by omega⟩ ^ 3 +
        (oddHalfMatrix b ^ 4).trace := by
  rw [evenHalfMatrix_eq_center_sub, oddHalfMatrix_eq_center_add]
  set C := centerMatrix b; set P := cornerProj (R := R) M
  have hP2 : P * P = P := cornerProj_mul_cornerProj
  have hdiff : (C - P) ^ 4 - (C + P) ^ 4 =
      (-2 : R) • (C ^ 3 * P + C ^ 2 * P * C + C * P * C ^ 2 + P * C ^ 3 +
        C * P * P * P + P * C * P * P + P * P * C * P + P * P * P * C) := by
    rw [neg_two_smul_matrix]; noncomm_ring
  refine eq_add_of_sub_eq ?_
  rw [← Matrix.trace_sub, hdiff, Matrix.trace_smul, smul_eq_mul]
  simp only [Matrix.trace_add, Matrix.mul_assoc, hP2]
  rw [trace_mul_mul_right_cycle (C ^ 2) P C, trace_mul_mul_right_cycle C P (C ^ 2),
    show C * C ^ 2 = C ^ 3 by noncomm_ring, show C ^ 2 * C = C ^ 3 by noncomm_ring,
    Matrix.trace_mul_comm P (C ^ 3), Matrix.trace_mul_comm P (C * P), Matrix.mul_assoc, hP2,
    Matrix.trace_mul_comm P C, trace_mul_cornerProj (by omega) (C ^ 3),
    trace_mul_cornerProj (by omega) C, centerMatrix_cube_last_last hM]
  simp only [C, centerMatrix_apply, ↓reduceIte]; ring

/-- Fifth-power trace constraint for $M \ge 3$:
$\mathrm{Tr}((H^{(ev)})^5) = -32 - 10 b_{M-2}^2 - 20 b_{M-2} b_{M-1} - 50 b_{M-1}^2
- 10 b_{M-1}^4 + \mathrm{Tr}((H^{(od)})^5)$. -/
theorem trace_evenHalfMatrix_pow_five_eq {M : ℕ} {R : Type*} [CommRing R] (hM : 3 ≤ M)
    (b : Fin M → R) :
    (evenHalfMatrix b ^ 5).trace =
      -32 - 10 * b ⟨M - 2, by omega⟩ ^ 2 - 20 * b ⟨M - 2, by omega⟩ * b ⟨M - 1, by omega⟩ -
        50 * b ⟨M - 1, by omega⟩ ^ 2 - 10 * b ⟨M - 1, by omega⟩ ^ 4 +
        (oddHalfMatrix b ^ 5).trace := by
  rw [evenHalfMatrix_eq_center_sub, oddHalfMatrix_eq_center_add]
  set C := centerMatrix b; set P := cornerProj (R := R) M
  have hP2 : P * P = P := cornerProj_mul_cornerProj
  have hdiff : (C - P) ^ 5 - (C + P) ^ 5 =
      (-2 : R) • (C ^ 4 * P + C ^ 3 * P * C + C ^ 2 * P * C ^ 2 + C * P * C ^ 3 + P * C ^ 4
        + C ^ 2 * P * P * P + C * P * P * P * C + P * P * P * C ^ 2
        + P * P * C ^ 2 * P + P * C ^ 2 * P * P
        + C * P * C * P * P + C * P * P * C * P + P * C * P * C * P
        + P * C * P * P * C + P * P * C * P * C + P * P * P * P * P) := by
    rw [neg_two_smul_matrix]; noncomm_ring
  refine eq_add_of_sub_eq ?_
  rw [← Matrix.trace_sub, hdiff, Matrix.trace_smul, smul_eq_mul]
  simp only [Matrix.trace_add, Matrix.mul_assoc, hP2]
  have t1 : (C ^ 3 * (P * C)).trace = (C ^ 4 * P).trace := by
    rw [Matrix.trace_mul_comm (C ^ 3), Matrix.mul_assoc, show C * C ^ 3 = C ^ 4 by noncomm_ring,
      Matrix.trace_mul_comm P]
  have t2 : (C ^ 2 * (P * C ^ 2)).trace = (C ^ 4 * P).trace := by
    rw [Matrix.trace_mul_comm (C ^ 2), Matrix.mul_assoc,
      show C ^ 2 * C ^ 2 = C ^ 4 by noncomm_ring, Matrix.trace_mul_comm P]
  have t3 : (C * (P * C ^ 3)).trace = (C ^ 4 * P).trace := by
    rw [Matrix.trace_mul_comm C, Matrix.mul_assoc, show C ^ 3 * C = C ^ 4 by noncomm_ring,
      Matrix.trace_mul_comm P]
  have t4 : (P * C ^ 4).trace = (C ^ 4 * P).trace := Matrix.trace_mul_comm P _
  have t5 : (C * (P * C)).trace = (C ^ 2 * P).trace := by
    rw [Matrix.trace_mul_comm C, Matrix.mul_assoc, show C * C = C ^ 2 by noncomm_ring,
      Matrix.trace_mul_comm P]
  have t6 : (P * C ^ 2).trace = (C ^ 2 * P).trace := Matrix.trace_mul_comm P _
  have t7 : (P * (C ^ 2 * P)).trace = (C ^ 2 * P).trace := by
    rw [Matrix.trace_mul_comm P, Matrix.mul_assoc, hP2]
  have t8 : (C * (P * (C * P))).trace = (C * P * C * P).trace := by
    simp only [Matrix.mul_assoc]
  have t9 : (P * (C * (P * (C * P)))).trace = (C * P * C * P).trace := by
    rw [Matrix.trace_mul_comm P]; simp only [Matrix.mul_assoc, hP2]
  have t10 : (P * (C * (P * C))).trace = (C * P * C * P).trace := by
    rw [Matrix.trace_mul_comm P]; simp only [Matrix.mul_assoc]
  rw [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10,
    trace_mul_cornerProj (by omega) (C ^ 4), trace_mul_cornerProj (by omega) (C ^ 2),
    trace_mul_cornerProj_mul_cornerProj (by omega) C C, trace_cornerProj (by omega),
    centerMatrix_pow_four_last_last hM]
  have hC2 := centerMatrix_sq_last_apply (by omega) b ⟨M - 1, by omega⟩
  simp only [↓reduceIte] at hC2
  rw [hC2]; simp only [C, centerMatrix_apply, ↓reduceIte]; ring

/-- Power-sum identity $\mathrm{Tr}(A^k) = \sum_{\lambda \in \mathrm{roots}(\chi_A)} \lambda^k$
for any complex square matrix $A \in M_M(\mathbb{C})$. -/
theorem trace_pow_eq_sum_roots_charpoly_pow {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (k : ℕ) :
    (A ^ k).trace = (A.charpoly.roots.map fun z : ℂ ↦ z ^ k).sum := by
  obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular A
  rw [Matrix.trace_pow_eq_sum_diag_pow_of_mem_unitaryGroup_isUpperTriangular hU hT k,
    Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT,
    Multiset.map_map]; rfl

/-- First-power eigenvalue sum constraint $\sum \mu_m = -2 + \sum \nu_m$ over $\mathbb{C}$
for $M \ge 1$. -/
theorem sum_roots_evenHalfMatrix_pow_one_eq {M : ℕ} (hM : 1 ≤ M) (b : Fin M → ℂ) :
    ((evenHalfMatrix b).charpoly.roots.map fun z ↦ z ^ 1).sum =
      -2 + ((oddHalfMatrix b).charpoly.roots.map fun z ↦ z ^ 1).sum := by
  rw [← trace_pow_eq_sum_roots_charpoly_pow, ← trace_pow_eq_sum_roots_charpoly_pow,
    pow_one, pow_one]
  exact trace_evenHalfMatrix_eq hM b

/-- Second-power eigenvalue sum constraint $\sum \mu_m^2 = -4 b_{M-1} + \sum \nu_m^2$ over
$\mathbb{C}$ for $M \ge 1$. -/
theorem sum_roots_evenHalfMatrix_pow_two_eq {M : ℕ} (hM : 1 ≤ M) (b : Fin M → ℂ) :
    ((evenHalfMatrix b).charpoly.roots.map fun z ↦ z ^ 2).sum =
      -4 * b ⟨M - 1, by omega⟩ + ((oddHalfMatrix b).charpoly.roots.map fun z ↦ z ^ 2).sum := by
  rw [← trace_pow_eq_sum_roots_charpoly_pow, ← trace_pow_eq_sum_roots_charpoly_pow]
  exact trace_evenHalfMatrix_sq_eq hM b

/-- Third-power eigenvalue sum constraint $\sum \mu_m^3 = -8 - 6 b_{M-1}^2 + \sum \nu_m^3$ over
$\mathbb{C}$ for $M \ge 2$. -/
theorem sum_roots_evenHalfMatrix_pow_three_eq {M : ℕ} (hM : 2 ≤ M) (b : Fin M → ℂ) :
    ((evenHalfMatrix b).charpoly.roots.map fun z ↦ z ^ 3).sum =
      -8 - 6 * b ⟨M - 1, by omega⟩ ^ 2 +
        ((oddHalfMatrix b).charpoly.roots.map fun z ↦ z ^ 3).sum := by
  rw [← trace_pow_eq_sum_roots_charpoly_pow, ← trace_pow_eq_sum_roots_charpoly_pow]
  exact trace_evenHalfMatrix_cube_eq hM b

/-- Eliminated potential-free degree-4 polynomial constraint (Section 2 Remark (2)) for $M \ge 2$:
$\sum \mu_m^3 - \sum \nu_m^3 = -8 - \frac{3}{8}(\sum \nu_m^2 - \sum \mu_m^2)^2$. -/
theorem sum_roots_cube_sub_eq_sq_constraint {M : ℕ} (hM : 2 ≤ M) (b : Fin M → ℂ) :
    ((evenHalfMatrix b).charpoly.roots.map fun z ↦ z ^ 3).sum -
        ((oddHalfMatrix b).charpoly.roots.map fun z ↦ z ^ 3).sum =
      -8 - (3 / 8 : ℂ) * (((oddHalfMatrix b).charpoly.roots.map fun z ↦ z ^ 2).sum -
        ((evenHalfMatrix b).charpoly.roots.map fun z ↦ z ^ 2).sum) ^ 2 := by
  have h2 := sum_roots_evenHalfMatrix_pow_two_eq (by omega) b
  have h3 := sum_roots_evenHalfMatrix_pow_three_eq hM b
  linear_combination h3 - (3 / 8 : ℂ) *
    (((oddHalfMatrix b).charpoly.roots.map fun z ↦ z ^ 2).sum -
      ((evenHalfMatrix b).charpoly.roots.map fun z ↦ z ^ 2).sum +
      4 * b ⟨M - 1, by omega⟩) * h2

/-- Counterexample witnessing that the third-power trace constraint fails at $M = 1$: for
$b = (0)$, $\mathrm{Tr}((H^{(ev)})^3) - \mathrm{Tr}((H^{(od)})^3) = -2 \ne -8$. -/
theorem trace_cube_counterexample_M1 :
    let b : Fin 1 → ℤ := ![0]
    (evenHalfMatrix b ^ 3).trace - (oddHalfMatrix b ^ 3).trace = -2 ∧
      (evenHalfMatrix b ^ 3).trace - (oddHalfMatrix b ^ 3).trace ≠ -8 - 6 * b 0 ^ 2 := by
  dsimp only
  have hEv : evenHalfMatrix (![(0 : ℤ)]) = Matrix.of ![![-1]] := by
    ext i j; fin_cases i; fin_cases j; simp [evenHalfMatrix_apply]
  have hOd : oddHalfMatrix (![(0 : ℤ)]) = Matrix.of ![![1]] := by
    ext i j; fin_cases i; fin_cases j; simp [oddHalfMatrix_apply]
  rw [hEv, hOd]; decide

/-- Counterexample witnessing the quadratic-vs-cubic exponent typo in the fourth-power trace
constraint: for every $M \ge 2$ and constant potential $b \equiv 2$, the true trace difference is
$-128$, whereas the printed formula $-8 b_{M-2} - 24 b_{M-1} - 8 b_{M-1}^2$ gives $-96$. -/
theorem trace_pow_four_source_typo_counterexample {M : ℕ} (hM : 2 ≤ M) :
    let b : Fin M → ℝ := fun _ ↦ 2
    (evenHalfMatrix b ^ 4).trace - (oddHalfMatrix b ^ 4).trace = -128 ∧
      -8 * b ⟨M - 2, by omega⟩ - 24 * b ⟨M - 1, by omega⟩ - 8 * b ⟨M - 1, by omega⟩ ^ 2 = -96 ∧
      (evenHalfMatrix b ^ 4).trace - (oddHalfMatrix b ^ 4).trace ≠
        -8 * b ⟨M - 2, by omega⟩ - 24 * b ⟨M - 1, by omega⟩ - 8 * b ⟨M - 1, by omega⟩ ^ 2 := by
  dsimp only
  have h4 := trace_evenHalfMatrix_pow_four_eq hM (fun _ : Fin M ↦ (2 : ℝ))
  refine ⟨by linarith, by norm_num, by linarith⟩

/-- Counterexample witnessing that the fifth-power trace constraint fails at $M = 2$: for
$b = (0, 0)$, $\mathrm{Tr}((H^{(ev)})^5) - \mathrm{Tr}((H^{(od)})^5) = -22 \ne -32$. -/
theorem trace_pow_five_counterexample_M2 :
    let b : Fin 2 → ℤ := ![0, 0]
    (evenHalfMatrix b ^ 5).trace - (oddHalfMatrix b ^ 5).trace = -22 ∧
      (evenHalfMatrix b ^ 5).trace - (oddHalfMatrix b ^ 5).trace ≠
        -32 - 10 * b 0 ^ 2 - 20 * b 0 * b 1 - 50 * b 1 ^ 2 - 10 * b 1 ^ 4 := by
  dsimp only
  have hEv : evenHalfMatrix (![(0 : ℤ), 0]) = Matrix.of ![![0, -1], ![-1, -1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [evenHalfMatrix_apply]
  have hOd : oddHalfMatrix (![(0 : ℤ), 0]) = Matrix.of ![![0, -1], ![-1, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [oddHalfMatrix_apply]
  rw [hEv, hOd]; decide

end Papers.arxiv_1404_4325
