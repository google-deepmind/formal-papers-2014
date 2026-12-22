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

/-!
# The candidate columns for the reduced extended Haagerup matrix

Section 2 of Morrison and Walker (arXiv:1404.3955v1) enumerates decompositions `M = A Aᵀ` one
column at a time. For the reduced matrix `M'` of Section 3 (`ehMPrime`) this module determines,
once and for all, the finite list of columns that can occur in an *algebraic* decomposition.

A column `w ∈ ℕ⁶` of a decomposition `M' = A Aᵀ` satisfies two elementary constraints:

* the entry bounds `wᵢ wₖ ≤ M'ᵢₖ` (`IsDecomposition.col_mul_col_le`), and
* the ellipsoid bound `wᵀ M'⁻¹ w ≤ 1` (`IsDecomposition.col_quadForm_le`), which we use in the
  denominator-free form `wᵀ Q w ≤ 325` with `Q = 325 M'⁻¹` (`ehQ`), an integer matrix.

Only finitely many `w` satisfy these. Among them, exactly 35 pass the algebraic conditions of
Section 2 (`w · v` is a d-number dividing the global dimension, tested by `ehIsValidCubic`); they
are listed in `ehCandidates`. The enumeration is the Boolean `ehBoxCheck`, which the kernel
evaluates, and the conclusion is `eh_col_mem_candidates`: every column of every algebraic
decomposition of `M'` is one of the 35 candidates.
-/

public section

namespace Papers.arxiv_1404_3955

open Matrix

section GeneralBounds

variable {n m : ℕ} {M : Matrix (Fin n) (Fin n) ℕ} {A : Matrix (Fin n) (Fin m) ℕ}

/-- **Entry bounds.** If `M = A Aᵀ` with nonnegative integer entries, every column `w` of `A`
satisfies `wᵢ wₖ ≤ Mᵢₖ`, because `Mᵢₖ` is a sum of such products over all columns. -/
theorem IsDecomposition.col_mul_col_le (hA : IsDecomposition M A) (j : Fin m) (i k : Fin n) :
    A i j * A k j ≤ M i k := by
  rw [(isDecomposition_iff M A).mp hA, Matrix.mul_apply]
  exact Finset.single_le_sum (f := fun c => A i c * Aᵀ c k) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)

/-- **Ellipsoid bound.** If `M = A Aᵀ` and `Q` is an integer matrix with `M Q = d` for a positive
integer `d` (so that `Q = d M⁻¹`), then every column `w` of `A` satisfies `wᵀ Q w ≤ d`.

Write `u = Q w` and `s = wᵀ Q w = w · u`. Then `uᵀ M u = d s` because `M u = d w`, while
`uᵀ M u = ‖Aᵀ u‖² ≥ (w · u)² = s²` because `w · u` is one of the coordinates of `Aᵀ u`. Hence
`s² ≤ d s`, which forces `s ≤ d`. -/
theorem IsDecomposition.col_quadForm_le (hA : IsDecomposition M A)
    {Q : Matrix (Fin n) (Fin n) ℤ} {d : ℤ} (hd : 0 < d)
    (hQ : M.map (Nat.cast : ℕ → ℤ) * Q = d • (1 : Matrix (Fin n) (Fin n) ℤ)) (j : Fin m) :
    (fun i => (A i j : ℤ)) ⬝ᵥ Q *ᵥ (fun i => (A i j : ℤ)) ≤ d := by
  set w : Fin n → ℤ := fun i => (A i j : ℤ)
  set u : Fin n → ℤ := Q *ᵥ w
  set s : ℤ := w ⬝ᵥ u
  let AZ : Matrix (Fin n) (Fin m) ℤ := A.map (Nat.cast : ℕ → ℤ)
  have hM : M.map (Nat.cast : ℕ → ℤ) = AZ * AZᵀ := by
    rw [(isDecomposition_iff M A).mp hA]
    ext i k
    simp [AZ, Matrix.mul_apply]
  have hMu : u ⬝ᵥ M.map (Nat.cast : ℕ → ℤ) *ᵥ u = d * s := by
    have : M.map (Nat.cast : ℕ → ℤ) *ᵥ u = d • w := by
      rw [Matrix.mulVec_mulVec, hQ, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [this, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  have hs : s = (u ᵥ* AZ) j := by
    simp only [s, w, AZ, dotProduct, Matrix.vecMul, Matrix.map_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hsq : s * s ≤ u ⬝ᵥ M.map (Nat.cast : ℕ → ℤ) *ᵥ u := by
    rw [hM, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, hs]
    exact Finset.single_le_sum (f := fun c => (u ᵥ* AZ) c * (u ᵥ* AZ) c)
      (fun c _ => mul_self_nonneg _) (Finset.mem_univ j)
  nlinarith

end GeneralBounds

section EllipsoidBound

/-- The integer matrix `Q = 325 M'⁻¹`, where `M'` is the reduced matrix `ehMPrime`. -/
@[expose]
def ehQ : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![259, -182, -2, -21, -39, 25],
    ![-182, 178, 6, 0, 31, -21],
    ![-2, 6, 156, 23, 12, -55],
    ![-21, 0, 23, 66, 0, -21],
    ![-39, 31, 12, 0, 62, -42],
    ![25, -21, -55, -21, -42, 48]]

/-- `M' Q = 325`, that is, `Q = 325 M'⁻¹`. -/
lemma ehMPrime_mul_ehQ :
    ehMPrime.map (Nat.cast : ℕ → ℤ) * ehQ = (325 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by
  decide

/-- The quadratic form `w ↦ wᵀ Q w`, written out as a polynomial in the six coordinates so that
the kernel can evaluate it quickly. -/
@[expose]
def ehQuadForm (w : Vec6) : ℤ :=
  let w0 : ℤ := w.x0; let w1 : ℤ := w.x1; let w2 : ℤ := w.x2
  let w3 : ℤ := w.x3; let w4 : ℤ := w.x4; let w5 : ℤ := w.x5
  259 * w0 * w0 + 178 * w1 * w1 + 156 * w2 * w2 + 66 * w3 * w3 + 62 * w4 * w4 + 48 * w5 * w5 +
    2 * (-182 * w0 * w1 - 2 * w0 * w2 - 21 * w0 * w3 - 39 * w0 * w4 + 25 * w0 * w5 +
      6 * w1 * w2 + 31 * w1 * w4 - 21 * w1 * w5 +
      23 * w2 * w3 + 12 * w2 * w4 - 55 * w2 * w5 -
      21 * w3 * w5 - 42 * w4 * w5)

/-- `ehQuadForm` is the quadratic form of the matrix `ehQ`. -/
lemma ehQuadForm_ofFin (w : Fin 6 → ℕ) :
    ehQuadForm (Vec6.ofFin w) = (fun i => (w i : ℤ)) ⬝ᵥ ehQ *ᵥ (fun i => (w i : ℤ)) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_six, ehQuadForm, Vec6.ofFin, ehQ,
    Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Every column `w` of a decomposition `M' = A Aᵀ` of the reduced matrix satisfies the entry
bounds `wᵢ wₖ ≤ M'ᵢₖ` and the ellipsoid bound `wᵀ Q w ≤ 325`. -/
lemma eh_col_bounds {m : ℕ} {A : Matrix (Fin 6) (Fin m) ℕ}
    (hDecomp : IsDecomposition ehMPrime A) (j₀ : Fin m) :
    (∀ i k : Fin 6, A i j₀ * A k j₀ ≤ ehMPrime i k) ∧
    ehQuadForm (Vec6.ofFin (fun i => A i j₀)) ≤ 325 :=
  ⟨hDecomp.col_mul_col_le j₀, by
    rw [ehQuadForm_ofFin]
    exact hDecomp.col_quadForm_le (by norm_num) ehMPrime_mul_ehQ j₀⟩

end EllipsoidBound

section Candidates

/-- The 35 candidate columns for `ehMPrime`, in strictly decreasing lexicographic order: the
vectors `w ∈ ℕ⁶` inside the ellipsoid `wᵀ Q w ≤ 325` and within the entry bounds for which
`w · v` is a d-number dividing the global dimension. -/
@[expose]
def ehCandidates : List Vec6 := [
  ⟨2, 2, 0, 1, 2, 1⟩,
  ⟨1, 2, 1, 1, 1, 2⟩,
  ⟨1, 2, 0, 1, 1, 2⟩,
  ⟨1, 2, 0, 0, 0, 0⟩,
  ⟨1, 1, 3, 3, 7, 11⟩,
  ⟨1, 1, 2, 3, 5, 8⟩,
  ⟨1, 1, 2, 1, 3, 6⟩,
  ⟨1, 1, 2, 0, 2, 5⟩,
  ⟨1, 1, 1, 1, 3, 4⟩,
  ⟨1, 1, 1, 0, 0, 2⟩,
  ⟨1, 1, 0, 2, 0, 1⟩,
  ⟨1, 1, 0, 1, 2, 4⟩,
  ⟨1, 1, 0, 1, 1, 1⟩,
  ⟨1, 1, 0, 0, 1, 1⟩,
  ⟨1, 1, 0, 0, 1, 0⟩,
  ⟨1, 1, 0, 0, 0, 0⟩,
  ⟨1, 0, 2, 2, 6, 8⟩,
  ⟨1, 0, 1, 1, 2, 2⟩,
  ⟨1, 0, 0, 1, 2, 2⟩,
  ⟨1, 0, 0, 0, 1, 0⟩,
  ⟨0, 1, 1, 1, 2, 5⟩,
  ⟨0, 1, 1, 1, 0, 1⟩,
  ⟨0, 1, 0, 1, 0, 2⟩,
  ⟨0, 1, 0, 0, 0, 2⟩,
  ⟨0, 1, 0, 0, 0, 1⟩,
  ⟨0, 0, 2, 2, 5, 9⟩,
  ⟨0, 0, 2, 1, 2, 3⟩,
  ⟨0, 0, 1, 1, 3, 4⟩,
  ⟨0, 0, 1, 1, 1, 3⟩,
  ⟨0, 0, 1, 1, 0, 0⟩,
  ⟨0, 0, 1, 0, 2, 3⟩,
  ⟨0, 0, 1, 0, 0, 0⟩,
  ⟨0, 0, 0, 1, 1, 3⟩,
  ⟨0, 0, 0, 1, 1, 1⟩,
  ⟨0, 0, 0, 0, 0, 1⟩
]

/-- The candidate list is strictly decreasing in the lexicographic order, as the search of
`SearchCert.lean` requires. -/
lemma ehCandidates_strictRevLex :
    ehCandidates.Pairwise (fun u v => v.lexLE u = true ∧ u ≠ v) := by
  decide +kernel

/-- No candidate is the zero vector. -/
lemma ehCandidates_isNonzero : ∀ c ∈ ehCandidates, c.isNonzero = true := by
  decide +kernel

/-- Bounded universal quantifier: `forallLe n f` is `true` exactly when `f k` is `true` for all
`k ≤ n`. It is written as a direct recursion so that the kernel evaluates it without allocating
a list. -/
@[expose]
def forallLe : ℕ → (ℕ → Bool) → Bool
  | 0, f => f 0
  | n + 1, f => f (n + 1) && forallLe n f

lemma forallLe_eq_true {n : ℕ} {f : ℕ → Bool} :
    forallLe n f = true ↔ ∀ k ≤ n, f k = true := by
  induction n with
  | zero => simp [forallLe]
  | succ n ih =>
    rw [forallLe, Bool.and_eq_true, ih]
    exact ⟨fun h k hk => (Nat.le_succ_iff.mp hk).elim (h.right k) (· ▸ h.left),
      fun h => ⟨h _ le_rfl, fun k hk => h k (Nat.le_succ_of_le hk)⟩⟩

/-- The exhaustive enumeration behind `ehCandidates`. It runs through all `w ∈ ℕ⁶` within the
diagonal bounds `wᵢ² ≤ M'ᵢᵢ`, abandons a partial vector as soon as an entry bound
`wᵢ wₖ ≤ M'ᵢₖ` fails, and checks that every surviving vector that lies in the ellipsoid
`wᵀ Q w ≤ 325` and passes the algebraic test `ehIsValidCubic` belongs to `ehCandidates`. -/
@[expose]
def ehBoxCheck : Bool :=
  forallLe 2 fun w0 => forallLe 2 fun w1 =>
    decide (6 < w0 * w1) ||
  forallLe 3 fun w2 =>
    (decide (3 < w0 * w2) || decide (3 < w1 * w2)) ||
  forallLe 4 fun w3 =>
    (decide (5 < w0 * w3) || decide (5 < w1 * w3) || decide (11 < w2 * w3)) ||
  forallLe 8 fun w4 =>
    (decide (9 < w0 * w4) || decide (8 < w1 * w4) || decide (30 < w2 * w4) ||
      decide (29 < w3 * w4)) ||
  forallLe 13 fun w5 =>
    (decide (13 < w0 * w5) || decide (13 < w1 * w5) || decide (48 < w2 * w5) ||
      decide (45 < w3 * w5) || decide (115 < w4 * w5)) ||
    let w : Vec6 := ⟨w0, w1, w2, w3, w4, w5⟩
    (decide (325 < ehQuadForm w) || !ehIsValidCubic (ehDotVR w) || decide (w ∈ ehCandidates))

/-- The enumeration succeeds. This is a kernel computation. -/
theorem ehBoxCheck_eq_true : ehBoxCheck = true := by decide +kernel

/-- A vector within the entry bounds and inside the ellipsoid that passes the algebraic test is
one of the 35 candidates. -/
theorem mem_ehCandidates_of_bounds (w : Vec6)
    (hPair : ∀ i k : Fin 6, w.get i * w.get k ≤ ehMPrime i k)
    (hQuad : ehQuadForm w ≤ 325) (hValid : ehIsValidCubic (ehDotVR w) = true) :
    w ∈ ehCandidates := by
  obtain ⟨w0, w1, w2, w3, w4, w5⟩ := w
  -- The entry bounds, read off from `ehMPrime`.
  obtain ⟨h00, h11, h22, h33, h44, h55⟩ : w0 * w0 ≤ 6 ∧ w1 * w1 ≤ 8 ∧ w2 * w2 ≤ 15 ∧
      w3 * w3 ≤ 17 ∧ w4 * w4 ≤ 79 ∧ w5 * w5 ≤ 181 :=
    ⟨hPair 0 0, hPair 1 1, hPair 2 2, hPair 3 3, hPair 4 4, hPair 5 5⟩
  obtain ⟨h01, h02, h12, h03, h13, h23⟩ : w0 * w1 ≤ 6 ∧ w0 * w2 ≤ 3 ∧ w1 * w2 ≤ 3 ∧
      w0 * w3 ≤ 5 ∧ w1 * w3 ≤ 5 ∧ w2 * w3 ≤ 11 :=
    ⟨hPair 0 1, hPair 0 2, hPair 1 2, hPair 0 3, hPair 1 3, hPair 2 3⟩
  obtain ⟨h04, h14, h24, h34⟩ : w0 * w4 ≤ 9 ∧ w1 * w4 ≤ 8 ∧ w2 * w4 ≤ 30 ∧ w3 * w4 ≤ 29 :=
    ⟨hPair 0 4, hPair 1 4, hPair 2 4, hPair 3 4⟩
  obtain ⟨h05, h15, h25, h35, h45⟩ : w0 * w5 ≤ 13 ∧ w1 * w5 ≤ 13 ∧ w2 * w5 ≤ 48 ∧
      w3 * w5 ≤ 45 ∧ w4 * w5 ≤ 115 :=
    ⟨hPair 0 5, hPair 1 5, hPair 2 5, hPair 3 5, hPair 4 5⟩
  -- Unfold the enumeration and follow the branch of `w` through its six levels.
  have h := ehBoxCheck_eq_true
  simp only [ehBoxCheck, forallLe_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at h
  obtain h | h := h w0 (by nlinarith) w1 (by nlinarith); · omega
  obtain h | h := h w2 (by nlinarith); · omega
  obtain h | h := h w3 (by nlinarith); · omega
  obtain h | h := h w4 (by nlinarith); · omega
  obtain h | h := h w5 (by nlinarith); · omega
  obtain (h | h) | h := h
  · exact absurd hQuad (not_le.mpr h)
  · rw [hValid] at h; cases h
  · exact h

/-- **The candidate list is exhaustive.** Every column of every algebraic decomposition of
`(ehMPrime, ehVR, ehDimD)` is one of the 35 vectors in `ehCandidates`. -/
theorem eh_col_mem_candidates {m : ℕ} {A : Matrix (Fin 6) (Fin m) ℕ}
    (hAlg : IsAlgDecomp ehMPrime ehVR ehDimD.toComplex A) (j₀ : Fin m) :
    Vec6.ofFin (fun i => A i j₀) ∈ ehCandidates := by
  obtain ⟨hDecomp, hCols⟩ := (isAlgDecomp_iff ehMPrime ehVR ehDimD.toComplex A).mp hAlg
  obtain ⟨hPair, hQuad⟩ := eh_col_bounds hDecomp j₀
  refine mem_ehCandidates_of_bounds _ (fun i k => ?_) hQuad ((isAlgCol_ehVR_iff _).mp (hCols j₀))
  rw [Vec6.get_ofFin]
  exact hPair i k

end Candidates

end Papers.arxiv_1404_3955
