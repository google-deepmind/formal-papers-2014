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

public import Papers.arxiv_1404_3955.SchurPSD

/-!
# The column-by-column search, and its completeness

Section 2 of the paper enumerates the decompositions `M = A * Aᵀ` of a symmetric matrix `M` with
entries in `ℕ` by building `A` one column at a time, with the columns in reverse lexicographic
order. A partial decomposition `B` is extended by a *new column* `w`, subject to conditions (1) to
(6) of that section, and Theorem 2.4 says that every decomposition with columns in reverse
lexicographic order arises in this way. Section 3 applies the enumeration to the `6 × 6` matrix
`𝓜'` of the extended Haagerup fusion categories, and reports a unique decomposition.

This module contains the enumeration as a function that the Lean kernel can evaluate, and the
proof that it finds every decomposition.

## The search

The state of the search is the residual `rem = M - B * Bᵀ`, a `SymMat6`, together with a list
`cands` of candidate columns, strictly decreasing in the lexicographic order. `searchColsAux`
looks for the lists of columns `w₁ ≥ w₂ ≥ ⋯` drawn from `cands` with `∑ wₖ * wₖᵀ = rem`. If
`rem` is zero it returns the empty list of columns. Otherwise let `p = rem.firstPosDiag` be the
first row whose diagonal entry in `rem` is positive, and let `searchColsGo` run through the
candidates `c`. The conditions on a new column appear as follows.

1. *Entries are nonnegative.* Columns have type `Vec6`, with entries in `ℕ`.
2. *The new column is positive in row `p`.* A candidate that vanishes above row `p` and in row `p`
   ends the scan: every later candidate is lexicographically smaller, so if it vanishes above
   row `p` it also vanishes in row `p`. Candidates that do not vanish above row `p` are skipped,
   since the diagonal of the residual vanishes there.
3. *The new column is at most the previous one.* After choosing `c`, the search continues with
   the candidates from `c` onwards, which are the candidates lexicographically at most `c`.
4. *An entrywise bound.* The paper notes that this is implied by (6); it is not implemented.
5. *The algebraic conditions.* These are the caller's business: `cands` is any list containing
   every column that may occur.
6. *The new residual is a non-negative matrix.* The residual `rem.subOuter c` is tested for
   entrywise nonnegativity by `isEntryNonneg` and for positive semidefiniteness by `isPSD6`.

## Completeness

`searchColsAux_complete` and its corollary `searchCols_complete` state that every decomposition
with columns in reverse lexicographic order and drawn from `cands` is in the output. This is
Theorem 2.4 in executable form. If `rem = ∑ wₖ * wₖᵀ` with `w₁ ≥ w₂ ≥ ⋯` and `p` is the first
positive diagonal entry of `rem`, then every `wₖ` vanishes above row `p`
(`hasZeroBefore_of_firstPosDiag`) and `w₁` is positive in row `p` (`head_pos_of_firstPosDiag`).
So the scan does not stop before reaching `w₁`, the residual `rem - w₁ * w₁ᵀ = ∑_{k ≥ 2} wₖ * wₖᵀ`
passes both tests in (6) (here the soundness of `isPSD6` is used), and the remaining columns lie
at or after `w₁` in `cands`.

Nothing here asserts that the output consists of decompositions. The caller evaluates the search
and inspects the result.
-/

public section

namespace Papers.arxiv_1404_3955

open Matrix

/-- A list of columns that is strictly decreasing in the lexicographic order. -/
local notation "StrictRevLex" => List.Pairwise fun u v : Vec6 => Vec6.lexLE v u = true ∧ u ≠ v

/-- A list of columns that is weakly decreasing in the lexicographic order. -/
local notation "RevLex" => List.Pairwise fun u v : Vec6 => Vec6.lexLE v u = true

/-- The integer matrix `w * wᵀ`. -/
def Vec6.outer (w : Vec6) : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j => (w.get i : ℤ) * (w.get j : ℤ)

@[simp]
lemma Vec6.outer_apply (w : Vec6) (i j : Fin 6) : w.outer i j = (w.get i : ℤ) * (w.get j : ℤ) := by
  rw [Vec6.outer, Matrix.of_apply]

/-- A nonzero column `w` has `tr (w * wᵀ) ≥ 1`. -/
lemma Vec6.one_le_trace_outer {w : Vec6} (hw : w.isNonzero = true) : 1 ≤ w.outer.trace := by
  obtain ⟨i, hi⟩ := (Vec6.isNonzero_iff w).mp hw
  have hi' : 1 ≤ (w.get i : ℤ) := by omega
  calc (1 : ℤ) ≤ (w.get i : ℤ) * (w.get i : ℤ) := by nlinarith
    _ = w.outer i i := (w.outer_apply i i).symm
    _ ≤ w.outer.trace :=
      Finset.single_le_sum (f := fun k => w.outer k k)
        (fun k _ => by simpa using mul_self_nonneg (w.get k : ℤ)) (Finset.mem_univ i)

namespace SymMat6

/-! ### Arithmetic on packed symmetric matrices -/

/-- The zero matrix. -/
@[expose]
def zero : SymMat6 := ⟨0,0,0,0,0,0, 0,0,0,0,0, 0,0,0,0, 0,0,0, 0,0, 0⟩

/-- `S + w * wᵀ`. -/
@[expose]
def addOuter (S : SymMat6) (w : Vec6) : SymMat6 :=
  let w0 : ℤ := w.x0; let w1 : ℤ := w.x1; let w2 : ℤ := w.x2
  let w3 : ℤ := w.x3; let w4 : ℤ := w.x4; let w5 : ℤ := w.x5
  ⟨S.a00 + w0*w0, S.a01 + w0*w1, S.a02 + w0*w2, S.a03 + w0*w3, S.a04 + w0*w4, S.a05 + w0*w5,
   S.a11 + w1*w1, S.a12 + w1*w2, S.a13 + w1*w3, S.a14 + w1*w4, S.a15 + w1*w5,
   S.a22 + w2*w2, S.a23 + w2*w3, S.a24 + w2*w4, S.a25 + w2*w5,
   S.a33 + w3*w3, S.a34 + w3*w4, S.a35 + w3*w5,
   S.a44 + w4*w4, S.a45 + w4*w5,
   S.a55 + w5*w5⟩

/-- `S - w * wᵀ`: the residual after choosing the column `w`. -/
@[expose]
def subOuter (S : SymMat6) (w : Vec6) : SymMat6 :=
  let w0 : ℤ := w.x0; let w1 : ℤ := w.x1; let w2 : ℤ := w.x2
  let w3 : ℤ := w.x3; let w4 : ℤ := w.x4; let w5 : ℤ := w.x5
  ⟨S.a00 - w0*w0, S.a01 - w0*w1, S.a02 - w0*w2, S.a03 - w0*w3, S.a04 - w0*w4, S.a05 - w0*w5,
   S.a11 - w1*w1, S.a12 - w1*w2, S.a13 - w1*w3, S.a14 - w1*w4, S.a15 - w1*w5,
   S.a22 - w2*w2, S.a23 - w2*w3, S.a24 - w2*w4, S.a25 - w2*w5,
   S.a33 - w3*w3, S.a34 - w3*w4, S.a35 - w3*w5,
   S.a44 - w4*w4, S.a45 - w4*w5,
   S.a55 - w5*w5⟩

/-- `∑ w * wᵀ` over the columns `w` in a list: the matrix `B * Bᵀ` for the matrix `B` with those
columns. -/
@[expose]
def sumOuter : List Vec6 → SymMat6
  | [] => zero
  | w :: ws => (sumOuter ws).addOuter w

/-- Whether the matrix is zero. -/
@[expose]
def isZero (S : SymMat6) : Bool :=
  S.a00 == 0 && S.a01 == 0 && S.a02 == 0 && S.a03 == 0 && S.a04 == 0 && S.a05 == 0 &&
  S.a11 == 0 && S.a12 == 0 && S.a13 == 0 && S.a14 == 0 && S.a15 == 0 &&
  S.a22 == 0 && S.a23 == 0 && S.a24 == 0 && S.a25 == 0 &&
  S.a33 == 0 && S.a34 == 0 && S.a35 == 0 &&
  S.a44 == 0 && S.a45 == 0 &&
  S.a55 == 0

/-- Whether every entry is nonnegative. -/
@[expose]
def isEntryNonneg (S : SymMat6) : Bool :=
  decide (0 ≤ S.a00) && decide (0 ≤ S.a01) && decide (0 ≤ S.a02) &&
  decide (0 ≤ S.a03) && decide (0 ≤ S.a04) && decide (0 ≤ S.a05) &&
  decide (0 ≤ S.a11) && decide (0 ≤ S.a12) && decide (0 ≤ S.a13) &&
  decide (0 ≤ S.a14) && decide (0 ≤ S.a15) &&
  decide (0 ≤ S.a22) && decide (0 ≤ S.a23) && decide (0 ≤ S.a24) &&
  decide (0 ≤ S.a25) &&
  decide (0 ≤ S.a33) && decide (0 ≤ S.a34) && decide (0 ≤ S.a35) &&
  decide (0 ≤ S.a44) && decide (0 ≤ S.a45) &&
  decide (0 ≤ S.a55)

/-- The first row whose diagonal entry is positive, if there is one. -/
@[expose]
def firstPosDiag (S : SymMat6) : Option (Fin 6) :=
  if 0 < S.a00 then some 0
  else if 0 < S.a11 then some 1
  else if 0 < S.a22 then some 2
  else if 0 < S.a33 then some 3
  else if 0 < S.a44 then some 4
  else if 0 < S.a55 then some 5
  else none

/-- The trace. -/
@[expose]
def trace (S : SymMat6) : ℤ :=
  S.a00 + S.a11 + S.a22 + S.a33 + S.a44 + S.a55

/-! ### What the packed operations compute

Each operation above is characterized in terms of the matrix `S.toIntMat`. These are the only
proofs that look at the 21 fields; each expands both sides at all indices and is then closed by
`simp` or linear arithmetic. -/

lemma toIntMat_inj {S T : SymMat6} (h : S.toIntMat = T.toIntMat) : S = T := by
  cases S; cases T
  simp only [← Matrix.ext_iff, forall_fin_six, toIntMat_eq, cons_val, of_apply, mk.injEq] at h ⊢
  omega

lemma toIntMat_zero : zero.toIntMat = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma toIntMat_addOuter (S : SymMat6) (w : Vec6) :
    (S.addOuter w).toIntMat = S.toIntMat + w.outer := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toIntMat_eq, addOuter, Vec6.get_eq, mul_comm]

lemma toIntMat_subOuter (S : SymMat6) (w : Vec6) :
    (S.subOuter w).toIntMat = S.toIntMat - w.outer := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toIntMat_eq, subOuter, Vec6.get_eq, mul_comm]

lemma isZero_iff (S : SymMat6) : S.isZero = true ↔ S.toIntMat = 0 := by
  rw [← Matrix.ext_iff]
  simp only [isZero, Bool.and_eq_true, beq_iff_eq, forall_fin_six, toIntMat_eq, cons_val,
    of_apply, Matrix.zero_apply]
  omega

lemma isEntryNonneg_iff (S : SymMat6) :
    S.isEntryNonneg = true ↔ ∀ i j, 0 ≤ S.toIntMat i j := by
  simp only [isEntryNonneg, Bool.and_eq_true, decide_eq_true_eq, forall_fin_six, toIntMat_eq,
    cons_val, of_apply]
  omega

lemma trace_eq (S : SymMat6) : S.trace = S.toIntMat.trace := by
  simp [trace, Matrix.trace, Fin.sum_univ_six, toIntMat_eq]

/-- `firstPosDiag` returns `p` exactly when the diagonal entry in row `p` is positive and no
earlier diagonal entry is. -/
lemma firstPosDiag_eq_some_iff (S : SymMat6) (p : Fin 6) :
    S.firstPosDiag = some p ↔ 0 < S.toIntMat p p ∧ ∀ i < p, S.toIntMat i i ≤ 0 := by
  simp only [firstPosDiag, forall_fin_six, toIntMat_eq]
  fin_cases p <;> split_ifs <;> simp <;> omega

lemma firstPosDiag_eq_none_iff (S : SymMat6) :
    S.firstPosDiag = none ↔ ∀ i, S.toIntMat i i ≤ 0 := by
  simp only [firstPosDiag, forall_fin_six, toIntMat_eq]
  split_ifs <;> simp <;> omega

lemma subOuter_addOuter (S : SymMat6) (w : Vec6) : (S.addOuter w).subOuter w = S :=
  toIntMat_inj (by rw [toIntMat_subOuter, toIntMat_addOuter, add_sub_cancel_right])

lemma trace_addOuter (S : SymMat6) (w : Vec6) :
    (S.addOuter w).trace = S.trace + w.outer.trace := by
  rw [trace_eq, trace_eq, toIntMat_addOuter, Matrix.trace_add]

/-- A matrix with a positive diagonal entry has a first one. -/
lemma exists_firstPosDiag {S : SymMat6} {i : Fin 6} (hi : 0 < S.toIntMat i i) :
    ∃ p, S.firstPosDiag = some p := by
  cases hS : S.firstPosDiag with
  | none => exact absurd ((firstPosDiag_eq_none_iff S).mp hS i) hi.not_ge
  | some p => exact ⟨p, rfl⟩

/-- A matrix with a first positive diagonal entry is not zero. -/
lemma isZero_eq_false_of_firstPosDiag {S : SymMat6} {p : Fin 6} (hp : S.firstPosDiag = some p) :
    S.isZero = false := by
  have hpos := ((firstPosDiag_eq_some_iff S p).mp hp).left
  refine Bool.eq_false_iff.mpr fun hz => ?_
  rw [(isZero_iff S).mp hz] at hpos
  exact lt_irrefl _ hpos

/-! ### Sums of outer products

The residual of a genuine decomposition is `sumOuter` of the columns still to be chosen. The
facts below about such a matrix are what the completeness proof uses. -/

lemma toIntMat_sumOuter_apply (ws : List Vec6) (i j : Fin 6) :
    (sumOuter ws).toIntMat i j = (ws.map fun w => (w.get i : ℤ) * (w.get j : ℤ)).sum := by
  induction ws with
  | nil => simp [sumOuter, toIntMat_zero]
  | cons w ws ih => simp [sumOuter, toIntMat_addOuter, ih, add_comm]

lemma sumOuter_nonneg (ws : List Vec6) (i j : Fin 6) : 0 ≤ (sumOuter ws).toIntMat i j := by
  rw [toIntMat_sumOuter_apply]
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨w, -, rfl⟩ := List.mem_map.mp hx
  positivity

lemma sumOuter_isEntryNonneg (ws : List Vec6) : (sumOuter ws).isEntryNonneg = true :=
  (isEntryNonneg_iff _).mpr (sumOuter_nonneg ws)

lemma sumOuter_posSemidef (ws : List Vec6) : (sumOuter ws).toMat.PosSemidef := by
  induction ws with
  | nil =>
    rw [sumOuter, toMat, toIntMat_zero, Matrix.map_zero _ Int.cast_zero]
    exact Matrix.PosSemidef.zero
  | cons w ws ih =>
    rw [sumOuter, toMat, toIntMat_addOuter, Matrix.map_add _ Int.cast_add]
    exact ih.add ((isNonnegResidual_iff _).mp (isNonnegResidual_outer w.get)).right

/-- A sum of outer products passes the exact positive semidefiniteness test. This is where the
soundness of `isPSD6` enters the completeness proof. -/
lemma sumOuter_isPSD6 (ws : List Vec6) : isPSD6 (sumOuter ws) = true :=
  posSemidef_imp_isPSD6 _ (sumOuter_posSemidef ws)

/-- The diagonal entry `∑ w, (w i) ^ 2` of a sum of outer products vanishes exactly when every
column vanishes in row `i`. -/
lemma sumOuter_diag_eq_zero_iff (ws : List Vec6) (i : Fin 6) :
    (sumOuter ws).toIntMat i i = 0 ↔ ∀ w ∈ ws, w.get i = 0 := by
  induction ws with
  | nil => simp [sumOuter, toIntMat_zero]
  | cons w ws ih =>
    rw [sumOuter, toIntMat_addOuter, Matrix.add_apply, Vec6.outer_apply,
      add_eq_zero_iff_of_nonneg (sumOuter_nonneg ws i i) (mul_self_nonneg _), ih]
    simp [and_comm]

lemma subOuter_sumOuter_cons (w : Vec6) (ws : List Vec6) :
    (sumOuter (w :: ws)).subOuter w = sumOuter ws :=
  subOuter_addOuter _ w

/-- The trace of a sum of outer products of nonzero columns is at least the number of columns.
This bounds the depth of the search. -/
lemma sumOuter_trace_ge_length (ws : List Vec6) (hnz : ∀ w ∈ ws, w.isNonzero = true) :
    (ws.length : ℤ) ≤ (sumOuter ws).trace := by
  induction ws with
  | nil => exact le_of_eq rfl
  | cons w ws ih =>
    have hw := Vec6.one_le_trace_outer (hnz w List.mem_cons_self)
    have hws := ih fun u hu => hnz u (List.mem_cons_of_mem w hu)
    rw [sumOuter, trace_addOuter, List.length_cons]
    push_cast
    linarith

/-- **Every remaining column vanishes above the first positive diagonal entry of the residual**,
because the diagonal of the residual vanishes there. -/
theorem hasZeroBefore_of_firstPosDiag {ws : List Vec6} {p : Fin 6}
    (hp : (sumOuter ws).firstPosDiag = some p) {w : Vec6} (hw : w ∈ ws) :
    w.hasZeroBefore p = true := by
  refine (Vec6.hasZeroBefore_iff w p).mpr fun i hi => ?_
  have hdiag : (sumOuter ws).toIntMat i i = 0 :=
    le_antisymm (((firstPosDiag_eq_some_iff _ p).mp hp).right i hi) (sumOuter_nonneg ws i i)
  exact (sumOuter_diag_eq_zero_iff ws i).mp hdiag w hw

/-- **The lexicographically largest remaining column is positive in the row of the first positive
diagonal entry of the residual.** Otherwise every remaining column, being at most the largest and
vanishing above that row, would vanish in that row too, and so would the diagonal entry. -/
theorem head_pos_of_firstPosDiag {w : Vec6} {rest : List Vec6} {p : Fin 6}
    (hp : (sumOuter (w :: rest)).firstPosDiag = some p) (hOrd : ∀ u ∈ rest, u.lexLE w = true) :
    0 < w.get p := by
  by_contra hw
  have hw0 : w.get p = 0 := Nat.eq_zero_of_not_pos hw
  have hzero : ∀ u ∈ w :: rest, u.get p = 0 := fun u hu => by
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact hw0
    · exact Nat.le_zero.mp <| hw0 ▸ Vec6.get_le_of_lexLE (hOrd u hu')
        (hasZeroBefore_of_firstPosDiag hp hu) (hasZeroBefore_of_firstPosDiag hp List.mem_cons_self)
  have hpos := ((firstPosDiag_eq_some_iff _ p).mp hp).left
  rw [(sumOuter_diag_eq_zero_iff _ p).mpr hzero] at hpos
  exact lt_irrefl _ hpos

end SymMat6

/-! ### The search -/

/-- The scan over candidate new columns, for a nonzero residual `rem` whose first positive
diagonal entry is in row `p`. Each candidate `c` that vanishes above row `p` and is positive in
row `p` is tried: if the new residual `rem.subOuter c` is entrywise nonnegative and passes
`isPSD6`, the search `step` continues from it with the candidates from `c` onwards, and `c` is
put in front of every list found. The scan ends at the first candidate that vanishes above row `p`
and in row `p`. -/
@[expose]
def searchColsGo (step : SymMat6 → List Vec6 → List (List Vec6)) (rem : SymMat6) (p : Fin 6) :
    List Vec6 → List (List Vec6)
  | [] => []
  | c :: cs =>
    if c.hasZeroBefore p then
      if c.get p == 0 then []
      else
        let rem' := rem.subOuter c
        let here :=
          if rem'.isEntryNonneg && isPSD6 rem' then
            (step rem' (c :: cs)).map (c :: ·)
          else []
        here ++ searchColsGo step rem p cs
    else
      searchColsGo step rem p cs

/-- The branch-and-bound search: all lists of columns from `cands`, in the order of `cands` and
with repetitions allowed, whose outer products sum to `rem`, found by choosing one column at a
time as in Section 2 of the paper. The first argument bounds the number of columns. -/
@[expose]
def searchColsAux : ℕ → SymMat6 → List Vec6 → List (List Vec6)
  | 0, rem, _ => if rem.isZero then [[]] else []
  | fuel' + 1, rem, cands =>
    if rem.isZero then [[]]
    else
      match rem.firstPosDiag with
      | none => []
      | some p => searchColsGo (searchColsAux fuel') rem p cands

private lemma nil_mem_searchColsAux_zero (fuel : ℕ) (cands : List Vec6) :
    [] ∈ searchColsAux fuel SymMat6.zero cands := by
  cases fuel <;> exact List.mem_singleton_self _

private lemma searchColsAux_succ {rem : SymMat6} {p : Fin 6} (hp : rem.firstPosDiag = some p)
    (fuel : ℕ) (cands : List Vec6) :
    searchColsAux (fuel + 1) rem cands = searchColsGo (searchColsAux fuel) rem p cands := by
  simp only [searchColsAux, SymMat6.isZero_eq_false_of_firstPosDiag hp, hp, Bool.false_eq_true,
    ↓reduceIte]

/-- The scan passes over a prefix of the candidates without stopping, provided none of them
vanishes both above row `p` and in row `p`. -/
private lemma mem_searchColsGo_append {step : SymMat6 → List Vec6 → List (List Vec6)}
    {rem : SymMat6} {p : Fin 6} {ws : List Vec6} (pre : List Vec6) {l : List Vec6}
    (hpre : ∀ c ∈ pre, c.hasZeroBefore p = true → c.get p ≠ 0)
    (hws : ws ∈ searchColsGo step rem p l) : ws ∈ searchColsGo step rem p (pre ++ l) := by
  induction pre with
  | nil => exact hws
  | cons c pre ih =>
    have hrec := ih fun d hd => hpre d (List.mem_cons_of_mem c hd)
    rw [List.cons_append, searchColsGo]
    split_ifs with hzero hstop
    · exact absurd (beq_iff_eq.mp hstop) (hpre c List.mem_cons_self hzero)
    · exact List.mem_append_right _ hrec
    · exact hrec

/-- The scan tries its first candidate `w` if `w` satisfies conditions (2) and (6). -/
private lemma cons_mem_searchColsGo {step : SymMat6 → List Vec6 → List (List Vec6)}
    {rem : SymMat6} {p : Fin 6} {w : Vec6} {rest tail : List Vec6}
    (hzero : w.hasZeroBefore p = true) (hpos : 0 < w.get p)
    (hnonneg : (rem.subOuter w).isEntryNonneg = true) (hpsd : isPSD6 (rem.subOuter w) = true)
    (hrest : rest ∈ step (rem.subOuter w) (w :: tail)) :
    w :: rest ∈ searchColsGo step rem p (w :: tail) := by
  have hne : (w.get p == 0) = false := beq_false_of_ne hpos.ne'
  simp only [searchColsGo, hzero, hne, hnonneg, hpsd, Bool.and_self, ↓reduceIte,
    Bool.false_eq_true]
  exact List.mem_append_left _ (List.mem_map_of_mem hrest)

/-- In a strictly decreasing list `pre ++ w :: tail`, an element that is at most `w` lies in
`w :: tail`. -/
private lemma mem_of_lexLE {pre tail : List Vec6} {w u : Vec6}
    (hPair : StrictRevLex (pre ++ w :: tail)) (hu : u ∈ pre ++ w :: tail)
    (huw : u.lexLE w = true) : u ∈ w :: tail := by
  refine (List.mem_append.mp hu).resolve_left fun hpre => ?_
  obtain ⟨hwu, hne⟩ := (List.pairwise_append.mp hPair).right.right u hpre w List.mem_cons_self
  exact hne (Vec6.lexLE_antisymm huw hwu)

/-- **Completeness of the search.** Let `cands` be a strictly decreasing list of nonzero columns.
Then every weakly decreasing list `ws` of columns from `cands` with `∑ w * wᵀ = rem` and at most
`fuel` columns is found by `searchColsAux fuel rem cands`. -/
theorem searchColsAux_complete :
    ∀ (fuel : ℕ) (rem : SymMat6) (cands : List Vec6) (ws : List Vec6),
      StrictRevLex cands →
      (∀ c ∈ cands, c.isNonzero = true) →
      (∀ u ∈ ws, u ∈ cands) →
      RevLex ws →
      SymMat6.sumOuter ws = rem →
      ws.length ≤ fuel →
      ws ∈ searchColsAux fuel rem cands := by
  intro fuel rem cands ws hPair hNz hSub hOrd hsum hlen
  subst hsum
  induction ws generalizing fuel cands with
  | nil => exact nil_mem_searchColsAux_zero fuel cands
  | cons w rest ih =>
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := Nat.exists_eq_add_one.mpr (by
      rw [List.length_cons] at hlen; omega)
    obtain ⟨hwRest, hRestOrd⟩ := List.pairwise_cons.mp hOrd
    -- The residual is not zero, so it has a first positive diagonal entry, in row `p` say.
    obtain ⟨i, hi⟩ := (Vec6.isNonzero_iff w).mp (hNz w (hSub w List.mem_cons_self))
    obtain ⟨p, hp⟩ : ∃ p, (SymMat6.sumOuter (w :: rest)).firstPosDiag = some p :=
      SymMat6.exists_firstPosDiag <| lt_of_le_of_ne (SymMat6.sumOuter_nonneg _ i i) fun h0 =>
        hi ((SymMat6.sumOuter_diag_eq_zero_iff _ i).mp h0.symm w List.mem_cons_self)
    -- Theorem 2.4: `w` vanishes above row `p` and is positive in row `p`.
    have hwZero : w.hasZeroBefore p = true :=
      SymMat6.hasZeroBefore_of_firstPosDiag hp List.mem_cons_self
    have hwPos : 0 < w.get p := SymMat6.head_pos_of_firstPosDiag hp hwRest
    -- Split the candidates at `w`. Those before `w` are larger, so they do not stop the scan.
    obtain ⟨pre, tail, rfl⟩ := List.append_of_mem (hSub w List.mem_cons_self)
    have hpre : ∀ c ∈ pre, c.hasZeroBefore p = true → c.get p ≠ 0 := fun c hc hcZero =>
      have hwc := ((List.pairwise_append.mp hPair).right.right c hc w List.mem_cons_self).left
      (hwPos.trans_le (Vec6.get_le_of_lexLE hwc hwZero hcZero)).ne'
    rw [searchColsAux_succ hp]
    refine mem_searchColsGo_append pre hpre (cons_mem_searchColsGo hwZero hwPos ?_ ?_ ?_)
    -- The new residual is the sum over `rest`, so it passes the tests of condition (6).
    all_goals rw [SymMat6.subOuter_sumOuter_cons]
    · exact SymMat6.sumOuter_isEntryNonneg rest
    · exact SymMat6.sumOuter_isPSD6 rest
    -- The remaining columns are at most `w`, so they are candidates from `w` onwards.
    · exact ih fuel (w :: tail) (List.pairwise_append.mp hPair).right.left
        (fun c hc => hNz c (List.mem_append_right pre hc))
        (fun u hu => mem_of_lexLE hPair (hSub u (List.mem_cons_of_mem w hu)) (hwRest u hu))
        hRestOrd (by simpa using hlen)

/-! ### Decompositions of a matrix -/

/-- The list of columns of a `6 × m` matrix with entries in `ℕ`. -/
@[expose]
def matColsToList {m : ℕ} (A : Matrix (Fin 6) (Fin m) ℕ) : List Vec6 :=
  (List.finRange m).map fun j => Vec6.ofFin (fun i => A i j)

lemma matColsToList_length {m : ℕ} (A : Matrix (Fin 6) (Fin m) ℕ) :
    (matColsToList A).length = m := by
  simp [matColsToList]

/-- A `6 × m` matrix is determined by its list of columns. -/
lemma eq_of_matColsToList_eq {m k : ℕ} {A : Matrix (Fin 6) (Fin m) ℕ}
    {B : Matrix (Fin 6) (Fin k) ℕ} (h : matColsToList A = matColsToList B) :
    ∃ hm : m = k, ∀ (i : Fin 6) (j : Fin k), A i (Fin.cast hm.symm j) = B i j := by
  obtain rfl : m = k := by simpa [matColsToList_length] using congrArg List.length h
  refine ⟨rfl, fun i j => ?_⟩
  have hcol : (Vec6.ofFin fun i => A i j) = Vec6.ofFin fun i => B i j :=
    List.map_inj_left.mp h j (List.mem_finRange j)
  simpa [Vec6.get_ofFin] using congrArg (fun v : Vec6 => v.get i) hcol

/-- The outer products of the columns of `A` sum to `A * Aᵀ`. -/
lemma sumOuter_matColsToList {m : ℕ} (A : Matrix (Fin 6) (Fin m) ℕ) :
    (SymMat6.sumOuter (matColsToList A)).toIntMat = (A * Aᵀ).map (Nat.cast : ℕ → ℤ) := by
  ext i j
  simp [SymMat6.toIntMat_sumOuter_apply, matColsToList, Vec6.get_ofFin, Matrix.mul_apply,
    Fin.sum_univ_def, Function.comp_def]

lemma matColsToList_pairwise_revLex {m : ℕ} {A : Matrix (Fin 6) (Fin m) ℕ}
    (hOrd : RevLexOrdered A) : RevLex (matColsToList A) := by
  rw [matColsToList, List.pairwise_map]
  refine (List.pairwise_lt_finRange m).imp fun {j₁ j₂} hlt => ?_
  rw [Vec6.lexLE_iff, Vec6.get_ofFin, Vec6.get_ofFin]
  exact (revLexOrdered_iff A).mp hOrd j₁ j₂ hlt.le

/-- **The search finds every decomposition.** Let `M` be the packed form of a `6 × 6` matrix
`M_nat` with entries in `ℕ`, and let `cands` be a strictly decreasing list of nonzero columns.
If `A` is a decomposition `M_nat = A * Aᵀ` with columns in reverse lexicographic order, all of
them in `cands`, then the list of columns of `A` is in the output of the search. The trace of `M`
bounds the number of columns of `A`, so it serves as the depth bound. -/
theorem searchCols_complete {m : ℕ}
    (M : SymMat6) (M_nat : Matrix (Fin 6) (Fin 6) ℕ)
    (hM : M.toIntMat = M_nat.map (Nat.cast : ℕ → ℤ))
    (cands : List Vec6)
    (hPair : StrictRevLex cands)
    (hNz : ∀ c ∈ cands, c.isNonzero = true)
    (A : Matrix (Fin 6) (Fin m) ℕ)
    (hDecomp : IsDecomposition M_nat A)
    (hOrd : RevLexOrdered A)
    (hColsIn : ∀ j : Fin m, Vec6.ofFin (fun i => A i j) ∈ cands) :
    matColsToList A ∈ searchColsAux M.trace.toNat M cands := by
  have hSum : SymMat6.sumOuter (matColsToList A) = M := SymMat6.toIntMat_inj <| by
    rw [sumOuter_matColsToList, hM, (isDecomposition_iff M_nat A).mp hDecomp]
  have hSub : ∀ u ∈ matColsToList A, u ∈ cands := fun u hu => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hu
    exact hColsIn j
  have hLen : (matColsToList A).length ≤ M.trace.toNat := by
    have htr := SymMat6.sumOuter_trace_ge_length (matColsToList A) fun u hu => hNz u (hSub u hu)
    rw [hSum] at htr
    omega
  exact searchColsAux_complete M.trace.toNat M cands (matColsToList A)
    hPair hNz hSub (matColsToList_pairwise_revLex hOrd) hSum hLen

end Papers.arxiv_1404_3955
