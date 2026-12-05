module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto B. Corcino, Richell O. Celeste,
   Ken Joffaniel M. Gonzales, "Generalized $q$-Stirling numbers and normal ordering",
   arXiv:1407.3343v1, https://arxiv.org/abs/1407.3343v1. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1407_3343.QBosonAlgebra

import Mathlib.Tactic

/-!
# Ferrers Boards, Row-Creation Rook Numbers, and Normal Ordering

This module formalizes Ferrers boards, Goldman--Haglund row-creation rook placements
$C_k(B; s)$ and rook numbers $R_{s,h,q}[B, k]$, the normal-ordering theorem via rook numbers,
and the Figure 1 witness from Section 3 of Corcino, Celeste, and Gonzales (`arXiv:1407.3343v1`).

## Main declarations

- `Papers.arxiv_1407_3343.FerrersBoard`, `Papers.arxiv_1407_3343.boardOfWord`,
  `Papers.arxiv_1407_3343.staircaseBoard`, `Papers.arxiv_1407_3343.shiftedStaircaseBoard`:
  Ferrers boards, boards outlined by words over $\{U, V\}$, and staircase / shifted staircase
  boards $J_n$ and $J_{n \oplus \alpha}$.
- `Papers.arxiv_1407_3343.subcellCount`, `Papers.arxiv_1407_3343.rooksRight`,
  `Papers.arxiv_1407_3343.RowCreationPlacement`, `Papers.arxiv_1407_3343.rookNumber`,
  `Papers.arxiv_1407_3343.word_eval_eq_sum_rookNumber`,
  `Papers.arxiv_1407_3343.rookNumber_eq_zero_of_posRows_lt`,
  `Papers.arxiv_1407_3343.figure1_witness`, `Papers.arxiv_1407_3343.figure1_rookNumber`:
  row-creation rook placements, rook numbers, the normal-ordering theorem via rook numbers,
  positive-column bound, and Figure 1 witness.

## Source correspondence

- `main.tex`:
  - Section 3 (lines 289--332): Ferrers boards $B(w)$, row-creation rook placements $C_k(B; s)$,
    rook numbers $R_{s,h,q}[B, k]$ (Eq. (24)), normal ordering via rook numbers (Eq. (25)),
    positive-column bound, and Figure 1 ($w = V^2 U^3 V^3 U^2$, $s = 2$).
-/

@[expose] public section

namespace Papers.arxiv_1407_3343

section FerrersBoards

/-- A Ferrers board represented by its number of columns and its non-increasing column heights
from left to right. -/
@[ext]
structure FerrersBoard : Type where
  /-- Number of columns of the Ferrers board. -/
  numCols : ℕ
  /-- Height of each column `c : Fin numCols` (ordered from left to right). -/
  colHeight : Fin numCols → ℕ
  /-- Column heights are non-increasing from left to right. -/
  colHeight_anti : Antitone colHeight

/-- Equality criterion for `FerrersBoard` avoiding heterogeneous equality. -/
theorem FerrersBoard.ext_of_eq {B₁ B₂ : FerrersBoard} (hnum : B₁.numCols = B₂.numCols)
    (hcol : ∀ c : Fin B₁.numCols, B₁.colHeight c = B₂.colHeight ⟨c.val, hnum ▸ c.isLt⟩) :
    B₁ = B₂ := by
  rcases B₁ with ⟨n₁, f₁, hf₁⟩; rcases B₂ with ⟨n₂, f₂, hf₂⟩
  dsimp at hnum hcol; subst hnum; congr 1; exact funext hcol

/-- Prepend a leftmost column of height `H` to a Ferrers board `B`. -/
def FerrersBoard.cons (H : ℕ) (B : FerrersBoard)
    (hH : ∀ c : Fin B.numCols, B.colHeight c ≤ H) : FerrersBoard where
  numCols := B.numCols + 1
  colHeight := Fin.cases H B.colHeight
  colHeight_anti a b hab := by
    induction a using Fin.cases <;> induction b using Fin.cases
    · exact le_rfl
    · exact hH _
    · exact absurd hab (Nat.not_succ_le_zero _)
    · exact B.colHeight_anti (Fin.succ_le_succ_iff.mp hab)

/-- Number of columns of `FerrersBoard.cons H B hH`. -/
@[simp, grind =] lemma FerrersBoard.cons_numCols (H : ℕ) (B : FerrersBoard)
    (hH : ∀ c : Fin B.numCols, B.colHeight c ≤ H) :
    (FerrersBoard.cons H B hH).numCols = B.numCols + 1 := rfl

/-- Column height of `FerrersBoard.cons H B hH` at column `0`. -/
lemma FerrersBoard.cons_colHeight_zero (H : ℕ) (B : FerrersBoard)
    (hH : ∀ c : Fin B.numCols, B.colHeight c ≤ H) :
    (FerrersBoard.cons H B hH).colHeight ⟨0, Nat.succ_pos B.numCols⟩ = H := rfl

/-- Column height of `FerrersBoard.cons H B hH` at column `c.succ`. -/
@[simp, grind =] lemma FerrersBoard.cons_colHeight_succ (H : ℕ) (B : FerrersBoard)
    (hH : ∀ c : Fin B.numCols, B.colHeight c ≤ H) (c : Fin B.numCols) :
    (FerrersBoard.cons H B hH).colHeight c.succ = B.colHeight c := rfl

/-- Recursive pair `(B(w), proof that every column height of B(w) is ≤ w.count .V)`. -/
def boardOfWordWithBound : ∀ w : List WordStep,
    { B : FerrersBoard // ∀ c : Fin B.numCols, B.colHeight c ≤ w.count .V }
  | [] => ⟨⟨0, fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a⟩, fun c ↦ Fin.elim0 c⟩
  | .V :: w =>
    let ⟨B, hB⟩ := boardOfWordWithBound w
    ⟨B, fun c ↦ (hB c).trans (by simp)⟩
  | .U :: w =>
    let ⟨B, hB⟩ := boardOfWordWithBound w
    ⟨FerrersBoard.cons (w.count .V) B hB, Fin.cases le_rfl hB⟩

/-- The Ferrers board `B(w)` outlined by a word `w` over `{U, V}`: columns correspond to `U`
steps from left to right, and each column's height is the count of `V` steps to its right. -/
def boardOfWord (w : List WordStep) : FerrersBoard := (boardOfWordWithBound w).1

/-- Every column height of `boardOfWord w` is bounded above by `w.count .V`. -/
lemma boardOfWord_colHeight_le (w : List WordStep) (c : Fin (boardOfWord w).numCols) :
    (boardOfWord w).colHeight c ≤ w.count .V := (boardOfWordWithBound w).2 c

/-- The number of columns of `boardOfWord w` equals `w.count .U`. -/
lemma boardOfWord_numCols (w : List WordStep) :
    (boardOfWord w).numCols = w.count .U := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x with
    | V => change (boardOfWord w).numCols = (WordStep.V :: w).count .U; simp [ih]
    | U => change (boardOfWord w).numCols + 1 = (WordStep.U :: w).count .U; simp [ih]

/-- Prepending a `V` step does not change `boardOfWord w`. -/
@[simp, grind =] theorem boardOfWord_V_cons (w : List WordStep) :
    boardOfWord (.V :: w) = boardOfWord w := rfl

/-- Prepending a `U` step prepends a leftmost column of height `w.count .V`. -/
theorem boardOfWord_U_cons (w : List WordStep) : boardOfWord (.U :: w) =
    FerrersBoard.cons (w.count .V) (boardOfWord w) (boardOfWord_colHeight_le w) := rfl

/-- The staircase Ferrers board `J_n` with `n` columns of heights `n - 1, n - 2, ..., 0`. -/
def staircaseBoard (n : ℕ) : FerrersBoard where
  numCols := n
  colHeight c := n - 1 - c.val
  colHeight_anti _ _ hab := Nat.sub_le_sub_left hab (n - 1)

/-- The shifted staircase Ferrers board `J_{n ⊕ α}` with `n` columns of heights
`n - 1 + α, n - 2 + α, ..., α`. -/
def shiftedStaircaseBoard (n α : ℕ) : FerrersBoard where
  numCols := n
  colHeight c := n - 1 - c.val + α
  colHeight_anti _ _ hab := Nat.add_le_add_right (Nat.sub_le_sub_left hab (n - 1)) α

private lemma FerrersBoard.colHeight_congr {B₁ B₂ : FerrersBoard} (h : B₁ = B₂)
    (c : Fin B₁.numCols) : B₁.colHeight c = B₂.colHeight ⟨c.val, h ▸ c.isLt⟩ := by subst h; rfl

/-- Identification `B((V U)^n) = J_n`. -/
theorem boardOfWord_VU_pow (n : ℕ) : boardOfWord (wordVU n) = staircaseBoard n := by
  induction n with
  | zero => exact FerrersBoard.ext_of_eq rfl fun c ↦ Fin.elim0 c
  | succ n ih =>
    have hstep : wordVU (n + 1) = .V :: .U :: wordVU n := rfl
    rw [hstep, boardOfWord_V_cons, boardOfWord_U_cons]
    refine FerrersBoard.ext_of_eq
      (by simp [boardOfWord_numCols, staircaseBoard, wordVU_count_U]) fun c ↦ ?_
    have hnum := FerrersBoard.cons_numCols _ (boardOfWord (wordVU n))
      (boardOfWord_colHeight_le (wordVU n))
    obtain ⟨c₀, rfl⟩ : ∃ c₀ : Fin ((boardOfWord (wordVU n)).numCols + 1), c = c₀.cast hnum.symm :=
      ⟨c.cast hnum, by ext; rfl⟩
    induction c₀ using Fin.cases with
    | zero =>
      have h0 : ((0 : Fin ((boardOfWord (wordVU n)).numCols + 1)).cast hnum.symm) =
          ⟨0, Nat.succ_pos _⟩ := rfl
      rw [h0, FerrersBoard.cons_colHeight_zero]; simp [staircaseBoard, wordVU_count_V]
    | succ c' =>
      have hs : c'.succ.cast hnum.symm = c'.succ := rfl
      rw [hs, FerrersBoard.cons_colHeight_succ, FerrersBoard.colHeight_congr ih c']
      simp [staircaseBoard]; omega

/-- Identification `B((V U)^n V^α) = J_{n ⊕ α}`. -/
theorem boardOfWord_VU_pow_V_pow (n α : ℕ) :
    boardOfWord (wordVU n ++ List.replicate α .V) = shiftedStaircaseBoard n α := by
  induction n with
  | zero =>
    have hcu : (List.replicate α WordStep.V).count .U = 0 := List.count_eq_zero.mpr (by simp)
    exact FerrersBoard.ext_of_eq
      (by simp [wordVU_zero, boardOfWord_numCols, shiftedStaircaseBoard, hcu]) fun c ↦
        Fin.elim0 (c.cast (by simp [wordVU_zero, boardOfWord_numCols, hcu]))
  | succ n ih =>
    have hstep : wordVU (n + 1) ++ List.replicate α .V =
        .V :: .U :: (wordVU n ++ List.replicate α .V) := rfl
    rw [hstep, boardOfWord_V_cons, boardOfWord_U_cons]
    have hcu : (List.replicate α WordStep.V).count .U = 0 := List.count_eq_zero.mpr (by simp)
    refine FerrersBoard.ext_of_eq
      (by simp [boardOfWord_numCols, shiftedStaircaseBoard, List.count_append, wordVU_count_U, hcu])
      fun c ↦ ?_
    have hnum := FerrersBoard.cons_numCols _ (boardOfWord (wordVU n ++ List.replicate α .V))
      (boardOfWord_colHeight_le (wordVU n ++ List.replicate α .V))
    obtain ⟨c₀, rfl⟩ :
        ∃ c₀ : Fin ((boardOfWord (wordVU n ++ List.replicate α .V)).numCols + 1),
          c = c₀.cast hnum.symm := ⟨c.cast hnum, by ext; rfl⟩
    induction c₀ using Fin.cases with
    | zero =>
      have h0 : ((0 : Fin ((boardOfWord (wordVU n ++ List.replicate α .V)).numCols + 1)).cast
          hnum.symm) = ⟨0, Nat.succ_pos _⟩ := rfl
      rw [h0, FerrersBoard.cons_colHeight_zero]
      simp [shiftedStaircaseBoard, List.count_append, wordVU_count_V]
    | succ c' =>
      have hs : c'.succ.cast hnum.symm = c'.succ := rfl
      rw [hs, FerrersBoard.cons_colHeight_succ, FerrersBoard.colHeight_congr ih c']
      simp [shiftedStaircaseBoard]; omega

end FerrersBoards

section RowCreationRookNumbers

/-- Number of subcells in a cell of row `r` when `t` rooks appear strictly to its right under
the row-creation rule with parameter `s : ℕ`. For `s = 0`, any rook to the right cancels the
remaining cells in that row (`0` subcells); for `s ≥ 1`, each rook adds `s - 1` subcells. -/
def subcellCount (s t : ℕ) : ℕ :=
  if s = 0 then (if t = 0 then 1 else 0) else 1 + t * (s - 1)

/-- Base case `subcellCount 0 0 = 1`. -/
@[simp, grind =] lemma subcellCount_zero_zero : subcellCount 0 0 = 1 := rfl

/-- Annihilation `subcellCount 0 (t + 1) = 0`. -/
@[simp, grind =] lemma subcellCount_zero_succ (t : ℕ) : subcellCount 0 (t + 1) = 0 := rfl

/-- Positive-parameter subcell count `subcellCount (s + 1) t = 1 + t * s`. -/
@[simp, grind =] lemma subcellCount_succ (s t : ℕ) : subcellCount (s + 1) t = 1 + t * s := rfl

/-- Number of rooks placed strictly to the right of column `c` in row `r`. -/
def rooksRight {B : FerrersBoard}
    (rowChoice : ∀ c : Fin B.numCols, Option (Fin (B.colHeight c)))
    (c : Fin B.numCols) (r : ℕ) : ℕ :=
  (Finset.univ.filter fun c' : Fin B.numCols ↦ c < c' ∧ (rowChoice c').map Fin.val = some r).card

lemma rooksRight_def {B : FerrersBoard}
    (rowChoice : ∀ c : Fin B.numCols, Option (Fin (B.colHeight c))) (c : Fin B.numCols) (r : ℕ) :
    rooksRight rowChoice c r = (Finset.univ.filter fun c' : Fin B.numCols ↦
      c < c' ∧ (rowChoice c').map Fin.val = some r).card := rfl

/-- Fiber type for a cell in row `o : Option (Fin n)` with subcell count function `f : ℕ → ℕ`. -/
abbrev CellFiber (s : ℕ) (f : ℕ → ℕ) {n : ℕ} (o : Option (Fin n)) : Type :=
  Option.rec PUnit (fun r : Fin n ↦ Fin (subcellCount s (f r.val))) o

/-- `Fintype` instance for `CellFiber s f o`. -/
scoped instance instFintypeCellFiber {s : ℕ} {f : ℕ → ℕ} {n : ℕ} (o : Option (Fin n)) :
    Fintype (CellFiber s f o) := by
  cases o <;> infer_instance

/-- A row-creation rook placement on a Ferrers board `B` with parameter `s : ℕ`: at most one
rook per column, together with a subcell choice among the `subcellCount s (rooksRight ...)`
subcells of the chosen cell. -/
@[ext]
structure RowCreationPlacement (B : FerrersBoard) (s : ℕ) : Type where
  /-- Optional row index of the rook placed in column `c`. -/
  rowChoice : ∀ c : Fin B.numCols, Option (Fin (B.colHeight c))
  /-- Subcell index within the chosen cell `(c, r)` (or `PUnit.unit` if column `c` is empty). -/
  subcellChoice : ∀ c : Fin B.numCols, CellFiber s (rooksRight rowChoice c) (rowChoice c)

/-- Sigma-type representation of `RowCreationPlacement B s` for finiteness. -/
abbrev RowCreationSigma (B : FerrersBoard) (s : ℕ) : Type :=
  Σ rowChoice : ∀ c : Fin B.numCols, Option (Fin (B.colHeight c)),
    ∀ c : Fin B.numCols, CellFiber s (rooksRight rowChoice c) (rowChoice c)

/-- Equivalence between `RowCreationPlacement B s` and `RowCreationSigma B s`. -/
def rowCreationEquiv (B : FerrersBoard) (s : ℕ) :
    RowCreationPlacement B s ≃ RowCreationSigma B s where
  toFun φ := ⟨φ.rowChoice, φ.subcellChoice⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Finite` instance for `RowCreationPlacement B s`. -/
instance instFiniteRowCreationPlacement (B : FerrersBoard) (s : ℕ) :
    Finite (RowCreationPlacement B s) :=
  Finite.of_equiv (RowCreationSigma B s) (rowCreationEquiv B s).symm

/-- `Fintype` instance for `RowCreationPlacement B s`. -/
noncomputable instance instFintypeRowCreationPlacement (B : FerrersBoard) (s : ℕ) :
    Fintype (RowCreationPlacement B s) :=
  Fintype.ofFinite (RowCreationPlacement B s)

/-- Total number of rooks in a row-creation placement `φ`. -/
def RowCreationPlacement.numRooks {B : FerrersBoard} {s : ℕ} (φ : RowCreationPlacement B s) : ℕ :=
  (Finset.univ.filter fun c : Fin B.numCols ↦ (φ.rowChoice c).isSome).card

/-- Extract the chosen subcell when `o = some r₀`, avoiding `▸` casts. -/
def subcellAt {B : FerrersBoard} {s : ℕ}
    (rowChoice : ∀ c : Fin B.numCols, Option (Fin (B.colHeight c)))
    (c : Fin B.numCols) (r₀ : Fin (B.colHeight c)) :
    ∀ (o : Option (Fin (B.colHeight c))), CellFiber s (rooksRight rowChoice c) o →
      o = some r₀ → Fin (subcellCount s (rooksRight rowChoice c r₀))
  | none, _, ho => absurd ho (by simp)
  | some _, sc, ho => Fin.cast (by obtain rfl := Option.some.inj ho; rfl) sc

/-- Auxiliary column weight evaluator avoiding dependent type casts. -/
def colWeightAux {B : FerrersBoard} {s : ℕ} {R : Type*} [CommRing R] (h q : R)
    (rowChoice : ∀ c : Fin B.numCols, Option (Fin (B.colHeight c))) (c : Fin B.numCols) :
    ∀ (o : Option (Fin (B.colHeight c))), CellFiber s (rooksRight rowChoice c) o → R
  | none, _ => ∏ r : Fin (B.colHeight c), q ^ subcellCount s (rooksRight rowChoice c r)
  | some r₀, sc => h * q ^ ((∑ r : Fin (B.colHeight c),
      if r < r₀ then subcellCount s (rooksRight rowChoice c r) else 0) + sc.val)

/-- Weight of column `c` in a row-creation placement `φ` with parameters `h, q : R`. -/
def RowCreationPlacement.colWeight {B : FerrersBoard} {s : ℕ}
    (φ : RowCreationPlacement B s) {R : Type*} [CommRing R] (h q : R) (c : Fin B.numCols) : R :=
  colWeightAux h q φ.rowChoice c (φ.rowChoice c) (φ.subcellChoice c)

private lemma colWeightAux_eq_none {B : FerrersBoard} {s : ℕ} {R : Type*} [CommRing R]
    (h q : R) (rowChoice : ∀ c : Fin B.numCols, Option (Fin (B.colHeight c))) (c : Fin B.numCols) :
    ∀ (o : Option (Fin (B.colHeight c))) (sc : CellFiber s (rooksRight rowChoice c) o),
      o = none → colWeightAux h q rowChoice c o sc =
        ∏ r : Fin (B.colHeight c), q ^ subcellCount s (rooksRight rowChoice c r)
  | none, _, _ => rfl
  | some _, _, ho => absurd ho (by simp)

private lemma colWeightAux_eq_some {B : FerrersBoard} {s : ℕ} {R : Type*} [CommRing R]
    (h q : R) (rowChoice : ∀ c : Fin B.numCols, Option (Fin (B.colHeight c)))
    (c : Fin B.numCols) {r₀ : Fin (B.colHeight c)} :
    ∀ (o : Option (Fin (B.colHeight c))) (sc : CellFiber s (rooksRight rowChoice c) o)
      (ho : o = some r₀), colWeightAux h q rowChoice c o sc = h * q ^ ((∑ r : Fin (B.colHeight c),
        if r < r₀ then subcellCount s (rooksRight rowChoice c r) else 0) +
        (subcellAt rowChoice c r₀ o sc ho).val)
  | none, _, ho => absurd ho (by simp)
  | some r₁, sc, ho => by obtain rfl : r₁ = r₀ := Option.some.inj ho; rfl

/-- Column weight when column `c` contains no rook (`φ.rowChoice c = none`). -/
lemma RowCreationPlacement.colWeight_none {B : FerrersBoard} {s : ℕ}
    (φ : RowCreationPlacement B s) {R : Type*} [CommRing R] (h q : R)
    {c : Fin B.numCols} (hrc : φ.rowChoice c = none) : φ.colWeight h q c =
      ∏ r : Fin (B.colHeight c), q ^ subcellCount s (rooksRight φ.rowChoice c r) :=
  colWeightAux_eq_none h q φ.rowChoice c (φ.rowChoice c) (φ.subcellChoice c) hrc

/-- Column weight when column `c` contains a rook in row `r₀` (`φ.rowChoice c = some r₀`). -/
lemma RowCreationPlacement.colWeight_some {B : FerrersBoard} {s : ℕ}
    (φ : RowCreationPlacement B s) {R : Type*} [CommRing R] (h q : R)
    {c : Fin B.numCols} {r₀ : Fin (B.colHeight c)} (hrc : φ.rowChoice c = some r₀) :
    φ.colWeight h q c = h * q ^ ((∑ r : Fin (B.colHeight c),
      if r < r₀ then subcellCount s (rooksRight φ.rowChoice c r) else 0) +
      (subcellAt φ.rowChoice c r₀ (φ.rowChoice c) (φ.subcellChoice c) hrc).val) :=
  colWeightAux_eq_some h q φ.rowChoice c (φ.rowChoice c) (φ.subcellChoice c) hrc

/-- Total weight `ω(φ)` of a row-creation placement `φ`, defined as the product of its column
weights. -/
def RowCreationPlacement.weight {B : FerrersBoard} {s : ℕ}
    (φ : RowCreationPlacement B s) {R : Type*} [CommRing R] (h q : R) : R :=
  ∏ c : Fin B.numCols, φ.colWeight h q c

/-- The row-creation rook number `R_{s,h,q}[B, k] = ∑_{φ ∈ C_k(B; s)} ω(φ)`. -/
noncomputable def rookNumber {R : Type*} [CommRing R]
    (B : FerrersBoard) (s : ℕ) (h q : R) (k : ℕ) : R :=
  ∑ φ ∈ Finset.univ.filter (fun φ : RowCreationPlacement B s ↦ φ.numRooks = k), φ.weight h q

/-- Every row-creation placement has at most as many rooks as `B` has positive-height
columns. -/
lemma RowCreationPlacement.numRooks_le_posCols {B : FerrersBoard} {s : ℕ}
    (φ : RowCreationPlacement B s) :
    φ.numRooks ≤ (Finset.univ.filter fun c : Fin B.numCols ↦ 0 < B.colHeight c).card := by
  refine Finset.card_le_card fun c hc ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  exact (Option.isSome_iff_exists.mp hc).choose.pos

/-- Every row-creation placement on `B` has at most `B.numCols` rooks. -/
lemma RowCreationPlacement.numRooks_le_numCols {B : FerrersBoard} {s : ℕ}
    (φ : RowCreationPlacement B s) : φ.numRooks ≤ B.numCols :=
  (Finset.card_le_univ _).trans_eq (Finset.card_fin B.numCols)

/-- When `k > B.numCols`, `R_{s,h,q}[B, k] = 0`. -/
theorem rookNumber_eq_zero_of_numCols_lt {R : Type*} [CommRing R]
    (B : FerrersBoard) (s : ℕ) (h q : R) {k : ℕ} (hk : B.numCols < k) :
    rookNumber B s h q k = 0 := by
  rw [rookNumber, Finset.filter_eq_empty_iff.mpr, Finset.sum_empty]
  intro φ _ hnum; have hle := φ.numRooks_le_numCols; omega

/-- If `k` exceeds the number of positive-height columns of `B`, then `R_{s,h,q}[B, k] = 0`. -/
theorem rookNumber_eq_zero_of_posRows_lt {R : Type*} [CommRing R]
    (B : FerrersBoard) (s : ℕ) (h q : R) (k : ℕ)
    (hk : (Finset.univ.filter fun c : Fin B.numCols ↦ 0 < B.colHeight c).card < k) :
    rookNumber B s h q k = 0 := by
  rw [rookNumber, Finset.filter_eq_empty_iff.mpr, Finset.sum_empty]
  intro φ _ hnum; have hle := φ.numRooks_le_posCols; omega

private lemma boardOfWord_append_replicate_U_numCols (w : List WordStep) (m : ℕ) :
    (boardOfWord (w ++ List.replicate m .U)).numCols = (boardOfWord w).numCols + m := by
  simp [boardOfWord_numCols, List.count_append]

private lemma boardOfWord_replicate_U_height (m : ℕ)
    (c : Fin (boardOfWord (List.replicate m .U)).numCols) :
    (boardOfWord (List.replicate m .U)).colHeight c = 0 := by
  induction m with
  | zero => exact Fin.elim0 (c.cast (by rw [boardOfWord_numCols, List.count_replicate_self]))
  | succ m ih =>
    have hcons : boardOfWord (List.replicate (m + 1) .U) =
        FerrersBoard.cons _ (boardOfWord (List.replicate m .U))
          (boardOfWord_colHeight_le (List.replicate m .U)) := rfl
    have hnum : (boardOfWord (List.replicate (m + 1) .U)).numCols =
        (boardOfWord (List.replicate m .U)).numCols + 1 := rfl
    rw [FerrersBoard.colHeight_congr hcons c]
    obtain ⟨c₀, rfl⟩ : ∃ c₀ : Fin ((boardOfWord (List.replicate m .U)).numCols + 1),
        c = c₀.cast hnum.symm := ⟨c.cast hnum, by ext; rfl⟩
    induction c₀ using Fin.cases with
    | zero =>
      have h0 : ((0 : Fin ((boardOfWord (List.replicate m .U)).numCols + 1)).cast hnum.symm) =
          ⟨0, Nat.succ_pos _⟩ := rfl
      rw [h0, FerrersBoard.cons_colHeight_zero]
      exact List.count_eq_zero.mpr (by intro h; simp at h)
    | succ c' =>
      have hs : c'.succ.cast hnum.symm = ⟨c'.val + 1, Nat.succ_lt_succ c'.isLt⟩ := rfl
      have hsucc : (FerrersBoard.cons (List.count WordStep.V (List.replicate m WordStep.U))
          (boardOfWord (List.replicate m .U))
          (boardOfWord_colHeight_le (List.replicate m .U))).colHeight
          ⟨c'.val + 1, Nat.succ_lt_succ c'.isLt⟩ =
          (boardOfWord (List.replicate m .U)).colHeight c' := rfl
      rw [hs, hsucc]; exact ih c'

private lemma boardOfWord_append_replicate_U_height_right (w : List WordStep) (m : ℕ)
    (c : Fin (boardOfWord (w ++ List.replicate m .U)).numCols)
    (hge : (boardOfWord w).numCols ≤ c.val) :
    (boardOfWord (w ++ List.replicate m .U)).colHeight c = 0 := by
  induction w with
  | nil => exact boardOfWord_replicate_U_height m c
  | cons x w ih =>
    cases x with
    | V => exact ih c hge
    | U =>
      have hcons : boardOfWord ((.U :: w) ++ List.replicate m .U) =
          FerrersBoard.cons _ (boardOfWord (w ++ List.replicate m .U))
            (boardOfWord_colHeight_le (w ++ List.replicate m .U)) := rfl
      have hnum : (boardOfWord ((.U :: w) ++ List.replicate m .U)).numCols =
          (boardOfWord (w ++ List.replicate m .U)).numCols + 1 := rfl
      rw [FerrersBoard.colHeight_congr hcons c]
      obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin ((boardOfWord (w ++ List.replicate m .U)).numCols + 1),
          c = c₀.cast hnum.symm := ⟨c.cast hnum, by ext; rfl⟩
      subst hc₀
      induction c₀ using Fin.cases with
      | zero =>
        have hpos : 0 < (boardOfWord (.U :: w)).numCols := by simp [boardOfWord_numCols]
        simp at hge; omega
      | succ c' =>
        have hs : c'.succ.cast hnum.symm = ⟨c'.val + 1, Nat.succ_lt_succ c'.isLt⟩ := rfl
        have hsucc : (FerrersBoard.cons (List.count WordStep.V (w ++ List.replicate m WordStep.U))
            (boardOfWord (w ++ List.replicate m .U))
            (boardOfWord_colHeight_le (w ++ List.replicate m .U))).colHeight
            ⟨c'.val + 1, Nat.succ_lt_succ c'.isLt⟩ =
            (boardOfWord (w ++ List.replicate m .U)).colHeight c' := rfl
        rw [hs, hsucc]; refine ih c' ?_
        have h1 : (boardOfWord (.U :: w)).numCols = (boardOfWord w).numCols + 1 := by
          simp [boardOfWord_numCols]
        simp only [Fin.val_cast, Fin.val_succ] at hge; omega

private lemma card_posCols_append_replicate_U (w : List WordStep) (m : ℕ) :
    (Finset.univ.filter fun c : Fin (boardOfWord (w ++ List.replicate m .U)).numCols ↦
      0 < (boardOfWord (w ++ List.replicate m .U)).colHeight c).card ≤
      (boardOfWord w).numCols := by
  let S := Finset.univ.filter fun c : Fin (boardOfWord (w ++ List.replicate m .U)).numCols ↦
    0 < (boardOfWord (w ++ List.replicate m .U)).colHeight c
  have hlt : ∀ c ∈ S, c.val < (boardOfWord w).numCols := by
    intro c hc
    have hpos : 0 < (boardOfWord (w ++ List.replicate m .U)).colHeight c :=
      (Finset.mem_filter.mp hc).2
    by_contra! hge
    rw [boardOfWord_append_replicate_U_height_right w m c hge] at hpos
    exact Nat.lt_irrefl 0 hpos
  let f : S → Fin (boardOfWord w).numCols := fun c ↦ ⟨c.1.val, hlt c.1 c.2⟩
  have hf : Function.Injective f := fun _ _ hij ↦ Subtype.ext (Fin.ext (by simpa [f] using hij))
  calc S.card = Fintype.card S := (Fintype.card_coe S).symm
    _ ≤ Fintype.card (Fin (boardOfWord w).numCols) := Fintype.card_le_of_injective f hf
    _ = (boardOfWord w).numCols := Fintype.card_fin _

private lemma wordH_split_right (r s : ℕ → ℕ) (n : ℕ) :
    ∃ w₀ : List WordStep, wordH r s (n + 1) = w₀ ++ List.replicate (s 0) .U := by
  induction n with
  | zero => exact ⟨List.replicate (r 0) .V, by simp [wordH_succ]⟩
  | succ m ih =>
    obtain ⟨w₀, hw₀⟩ := ih
    exact ⟨List.replicate (r (m + 1)) .V ++ List.replicate (s (m + 1)) .U ++ w₀,
      by rw [wordH_succ, hw₀]; simp only [List.append_assoc]⟩

/-- Positive-column vanishing for block words `H_{r, s}` (`n ≥ 1`): if `k > |s| - s_0`, then
`R_{s',h,q}[B(H_{r,s}), k] = 0`. -/
theorem rookNumber_wordH_eq_zero_of_lt {R : Type*} [CommRing R]
    (r s : ℕ → ℕ) (n s' : ℕ) (h q : R) (k : ℕ)
    (hk : (∑ i ∈ Finset.range (n + 1), s i) - s 0 < k) :
    rookNumber (boardOfWord (wordH r s (n + 1))) s' h q k = 0 := by
  obtain ⟨w₀, hw₀⟩ := wordH_split_right r s n
  rw [hw₀]
  refine rookNumber_eq_zero_of_posRows_lt _ s' h q k ?_
  have hle := card_posCols_append_replicate_U w₀ (s 0)
  have hnum : (boardOfWord w₀).numCols + s 0 = ∑ i ∈ Finset.range (n + 1), s i := by
    rw [← boardOfWord_append_replicate_U_numCols, ← hw₀, boardOfWord_numCols, wordH_count_U]
  omega

private lemma rooksRight_pos_of_lt {B : FerrersBoard}
    (rc : ∀ c : Fin B.numCols, Option (Fin (B.colHeight c)))
    {c₁ c₂ : Fin B.numCols} (hlt : c₁ < c₂) {r : ℕ}
    (h2 : (rc c₂).map Fin.val = some r) : 0 < rooksRight rc c₁ r :=
  Finset.card_pos.mpr ⟨c₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, h2⟩⟩

private lemma absurd_of_zero_rooksRight_pos {B : FerrersBoard} (φ : RowCreationPlacement B 0)
    (c : Fin B.numCols) (r : Fin (B.colHeight c)) (hrc : φ.rowChoice c = some r)
    (hpos : 0 < rooksRight φ.rowChoice c r.val) : False := by
  have hsc : Fin (subcellCount 0 (rooksRight φ.rowChoice c r.val)) :=
    subcellAt φ.rowChoice c r (φ.rowChoice c) (φ.subcellChoice c) hrc
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  rw [hm, subcellCount_zero_succ] at hsc; exact Fin.elim0 hsc

private lemma no_same_row_of_zero {B : FerrersBoard} (φ : RowCreationPlacement B 0)
    {c₁ c₂ : Fin B.numCols} {r : ℕ}
    (h1 : (φ.rowChoice c₁).map Fin.val = some r)
    (h2 : (φ.rowChoice c₂).map Fin.val = some r) : c₁ = c₂ := by
  rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
  · obtain ⟨r₁, hr₁, rfl⟩ := Option.map_eq_some_iff.mp h1
    exact absurd (rooksRight_pos_of_lt φ.rowChoice hlt h2)
      (absurd_of_zero_rooksRight_pos φ c₁ r₁ hr₁)
  · rfl
  · obtain ⟨r₂, hr₂, rfl⟩ := Option.map_eq_some_iff.mp h2
    exact absurd (rooksRight_pos_of_lt φ.rowChoice hgt h1)
      (absurd_of_zero_rooksRight_pos φ c₂ r₂ hr₂)

private lemma option_map_val_eq_some_of_isSome {n : ℕ} {o : Option (Fin n)} (h : o.isSome) :
    o.map Fin.val = some (o.get h).val := by
  cases o with
  | none => simp at h
  | some _ => rfl

/-- When `s = 0` and every column of `B` has height `≤ H`, any placement has `≤ H` rooks. -/
lemma RowCreationPlacement.numRooks_le_of_zero {B : FerrersBoard} {H : ℕ}
    (hH : ∀ c : Fin B.numCols, B.colHeight c ≤ H) (φ : RowCreationPlacement B 0) :
    φ.numRooks ≤ H := by
  let S := Finset.univ.filter fun c : Fin B.numCols ↦ (φ.rowChoice c).isSome
  let f : S → Fin H := fun c ↦
    let hc := (Finset.mem_filter.mp c.2).2
    ⟨((φ.rowChoice c.1).get hc).val, lt_of_lt_of_le ((φ.rowChoice c.1).get hc).isLt (hH c.1)⟩
  have hf : Function.Injective f := by
    intro c₁ c₂ hij
    have hc₁ := (Finset.mem_filter.mp c₁.2).2
    have hc₂ := (Finset.mem_filter.mp c₂.2).2
    have hval : ((φ.rowChoice c₁.1).get hc₁).val =
        ((φ.rowChoice c₂.1).get hc₂).val := Fin.ext_iff.mp hij
    exact Subtype.ext (no_same_row_of_zero φ
      (option_map_val_eq_some_of_isSome hc₁) (hval ▸ option_map_val_eq_some_of_isSome hc₂))
  calc φ.numRooks = S.card := rfl
    _ = Fintype.card S := (Fintype.card_coe S).symm
    _ ≤ Fintype.card (Fin H) := Fintype.card_le_of_injective f hf
    _ = H := Fintype.card_fin H

/-- When `s = 0` and every column of `B` has height `≤ H < k`, `R_{0,h,q}[B, k] = 0`. -/
theorem rookNumber_zero_eq_zero_of_lt {R : Type*} [CommRing R]
    {B : FerrersBoard} {H : ℕ} (hH : ∀ c : Fin B.numCols, B.colHeight c ≤ H)
    (h q : R) {k : ℕ} (hk : H < k) : rookNumber B 0 h q k = 0 := by
  rw [rookNumber, Finset.filter_eq_empty_iff.mpr, Finset.sum_empty]
  intro φ _ hnum; have hle := φ.numRooks_le_of_zero hH; omega

/-- Number of rooks in row `r` across all columns of a placement. -/
def rooksInRow {B : FerrersBoard}
    (rowChoice : ∀ c : Fin B.numCols, Option (Fin (B.colHeight c))) (r : ℕ) : ℕ :=
  (Finset.univ.filter fun c : Fin B.numCols ↦ (rowChoice c).map Fin.val = some r).card

lemma rooksInRow_def {B : FerrersBoard}
    (rowChoice : ∀ c : Fin B.numCols, Option (Fin (B.colHeight c))) (r : ℕ) :
    rooksInRow rowChoice r =
      (Finset.univ.filter fun c : Fin B.numCols ↦ (rowChoice c).map Fin.val = some r).card := rfl

private lemma sum_rooksInRow {B : FerrersBoard} {H s : ℕ}
    (hH : ∀ c : Fin B.numCols, B.colHeight c ≤ H) (φ : RowCreationPlacement B s) :
    ∑ r : Fin H, rooksInRow φ.rowChoice r.val = φ.numRooks := by
  rw [RowCreationPlacement.numRooks, Finset.card_filter]
  simp only [rooksInRow_def, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  cases hrc : φ.rowChoice c with
  | none => simp
  | some r₀ =>
    have hr₀ : r₀.val < H := lt_of_lt_of_le r₀.isLt (hH c)
    simp only [Option.map_some, Option.some.injEq, Option.isSome_some, ↓reduceIte]
    have hif : ∀ x : Fin H, (if r₀.val = x.val then 1 else 0) =
        if x = ⟨r₀.val, hr₀⟩ then 1 else 0 := fun x ↦ by simp [Fin.ext_iff, eq_comm]
    simp [hif]

private lemma rooksInRow_le_one_of_zero {B : FerrersBoard} (φ : RowCreationPlacement B 0)
    (r : ℕ) : rooksInRow φ.rowChoice r ≤ 1 := by
  refine Finset.card_le_one.mpr fun c₁ hc₁ c₂ hc₂ ↦ ?_
  rw [Finset.mem_filter] at hc₁ hc₂; exact no_same_row_of_zero φ hc₁.2 hc₂.2

private lemma sum_subcellCount_rooksInRow {B : FerrersBoard} {H s : ℕ}
    (hH : ∀ c : Fin B.numCols, B.colHeight c ≤ H) (φ : RowCreationPlacement B s) :
    ∑ r : Fin H, subcellCount s (rooksInRow φ.rowChoice r.val) =
      H + φ.numRooks * s - φ.numRooks := by
  cases s with
  | zero =>
    have hle : ∀ r : Fin H, rooksInRow φ.rowChoice r.val ≤ 1 :=
      fun r ↦ rooksInRow_le_one_of_zero φ r.val
    have hterm : ∀ r : Fin H,
        subcellCount 0 (rooksInRow φ.rowChoice r.val) = 1 - rooksInRow φ.rowChoice r.val := by
      intro r; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hle r) with h0 | h1
      · rw [h0]; rfl
      · rw [h1]; rfl
    have hadd : (∑ r : Fin H, (1 - rooksInRow φ.rowChoice r.val)) +
        (∑ r : Fin H, rooksInRow φ.rowChoice r.val) = H := by
      rw [← Finset.sum_add_distrib]
      calc ∑ r : Fin H, (1 - rooksInRow φ.rowChoice r.val + rooksInRow φ.rowChoice r.val)
          = ∑ _r : Fin H, 1 := Finset.sum_congr rfl fun r _ ↦ by have := hle r; omega
        _ = H := by simp
    rw [Finset.sum_congr rfl (fun r _ ↦ hterm r)]; rw [sum_rooksInRow hH φ] at hadd; omega
  | succ s' =>
    have hterm : ∀ r : Fin H,
        subcellCount (s' + 1) (rooksInRow φ.rowChoice r.val) =
          1 + rooksInRow φ.rowChoice r.val * s' := fun _ ↦ rfl
    rw [Finset.sum_congr rfl (fun r _ ↦ hterm r), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_fin, smul_eq_mul, mul_one, ← Finset.sum_mul, sum_rooksInRow hH φ, Nat.mul_succ]
    omega

private lemma sum_fin_pow_lt_add {R : Type*} [CommRing R] (q : R) (H : ℕ) (a : Fin H → ℕ) :
    (∑ r₀ : Fin H, ∑ sc : Fin (a r₀),
      q ^ ((∑ r : Fin H, if r < r₀ then a r else 0) + sc.val)) =
      QAnalogue.qInt q (∑ r : Fin H, a r) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Fin.sum_univ_succ]
    have hsub : ∀ r₀' : Fin H, (∑ r : Fin (H + 1), if r < r₀'.succ then a r else 0) =
        a 0 + ∑ r' : Fin H, if r' < r₀' then a r'.succ else 0 :=
      fun r₀' ↦ by rw [Fin.sum_univ_succ]; simp [Fin.succ_pos, Fin.succ_lt_succ_iff]
    have hsecond : (∑ r₀' : Fin H, ∑ sc : Fin (a r₀'.succ),
        q ^ ((∑ r : Fin (H + 1), if r < r₀'.succ then a r else 0) + sc.val)) =
        q ^ (a 0) * QAnalogue.qInt q (∑ r' : Fin H, a r'.succ) := by
      rw [← ih (fun r' ↦ a r'.succ), Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₀' _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun sc _ ↦ by rw [hsub r₀', add_assoc, pow_add]
    have hfirst : (∑ sc : Fin (a 0),
        q ^ ((∑ r : Fin (H + 1), if r < 0 then a r else 0) + sc.val)) =
        QAnalogue.qInt q (a 0) := by
      have hzero : ∀ r : Fin (H + 1), ¬ (r < 0) := fun r ↦ Fin.not_lt_zero r
      simp [hzero, Fin.sum_univ_eq_sum_range, QAnalogue.qInt_def]
    rw [hfirst, hsecond, ← QAnalogue.qInt_add, Fin.sum_univ_succ]

private lemma rooksRight_cons_succ {H : ℕ} {B' : FerrersBoard}
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H)
    (rc : ∀ c : Fin (FerrersBoard.cons H B' hH).numCols,
      Option (Fin ((FerrersBoard.cons H B' hH).colHeight c)))
    (c : Fin B'.numCols) (r : ℕ) :
    rooksRight rc c.succ r = rooksRight (fun c' : Fin B'.numCols ↦ rc c'.succ) c r := by
  dsimp only [rooksRight]; rw [Finset.card_filter, Finset.card_filter]
  change (∑ c' : Fin (B'.numCols + 1),
    if c.succ < c' ∧ (rc c').map Fin.val = some r then 1 else 0) = _
  rw [Fin.sum_univ_succ]; simp [Fin.succ_lt_succ_iff, Option.map_eq_some_iff]

private lemma rooksRight_cons_zero {H : ℕ} {B' : FerrersBoard}
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H)
    (rc : ∀ c : Fin (FerrersBoard.cons H B' hH).numCols,
      Option (Fin ((FerrersBoard.cons H B' hH).colHeight c))) (r : ℕ) :
    rooksRight rc ⟨0, Nat.succ_pos B'.numCols⟩ r =
      rooksInRow (fun c' : Fin B'.numCols ↦ rc c'.succ) r := by
  dsimp only [rooksRight, rooksInRow]; rw [Finset.card_filter, Finset.card_filter]
  change (∑ c' : Fin (B'.numCols + 1),
    if (0 : Fin (B'.numCols + 1)) < c' ∧ (rc c').map Fin.val = some r then 1 else 0) = _
  rw [Fin.sum_univ_succ]; simp [Fin.succ_pos, Option.map_eq_some_iff]

private def castOptionFin (n s : ℕ) (f g : ℕ → ℕ) (hfg : ∀ r, f r = g r) :
    ∀ o : Option (Fin n), CellFiber s f o → CellFiber s g o
  | none, _ => PUnit.unit
  | some r, sc => Fin.cast (congrArg (subcellCount s) (hfg r.val)) sc

private lemma castOptionFin_inv (n s : ℕ) (f g : ℕ → ℕ) (hfg : ∀ r, f r = g r)
    (hgf : ∀ r, g r = f r) (o : Option (Fin n)) (sc : CellFiber s f o) :
    castOptionFin n s g f hgf o (castOptionFin n s f g hfg o sc) = sc := by
  cases o <;> rfl

/-- Fiber type for the optional rook in the prepended column of height `H`. -/
abbrev OptionSubcell {H : ℕ} (s : ℕ) (f : ℕ → ℕ) (o : Option (Fin H)) : Type :=
  CellFiber s f o

/-- Sigma representation of placements on `FerrersBoard.cons H B' hH`. -/
abbrev ConsPlacementSigma (H : ℕ) (B' : FerrersBoard) (s : ℕ) : Type :=
  Σ φ' : RowCreationSigma B' s,
    Σ o : Option (Fin H), OptionSubcell s (rooksInRow φ'.1) o

private def consRowChoice {H : ℕ} {B' : FerrersBoard}
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H)
    (o : Option (Fin H)) (rc' : ∀ c : Fin B'.numCols, Option (Fin (B'.colHeight c))) :
    ∀ c : Fin (FerrersBoard.cons H B' hH).numCols,
      Option (Fin ((FerrersBoard.cons H B' hH).colHeight c)) :=
  Fin.cases (motive := fun c ↦ Option (Fin ((FerrersBoard.cons H B' hH).colHeight c))) o rc'

private def consSigmaEquiv (H : ℕ) (B' : FerrersBoard)
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H) (s : ℕ) :
    RowCreationSigma (FerrersBoard.cons H B' hH) s ≃ ConsPlacementSigma H B' s where
  toFun x :=
    ⟨⟨fun c ↦ x.1 c.succ, fun c ↦ castOptionFin (B'.colHeight c) s (rooksRight x.1 c.succ)
      (rooksRight (fun c' : Fin B'.numCols ↦ x.1 c'.succ) c)
      (rooksRight_cons_succ hH x.1 c) (x.1 c.succ) (x.2 c.succ)⟩,
      x.1 ⟨0, Nat.succ_pos B'.numCols⟩,
      castOptionFin H s (rooksRight x.1 ⟨0, Nat.succ_pos B'.numCols⟩)
        (rooksInRow fun c' : Fin B'.numCols ↦ x.1 c'.succ) (rooksRight_cons_zero hH x.1)
        (x.1 ⟨0, Nat.succ_pos B'.numCols⟩) (x.2 ⟨0, Nat.succ_pos B'.numCols⟩)⟩
  invFun
    | ⟨⟨rc', sc'⟩, o, sc₀⟩ =>
      ⟨consRowChoice hH o rc', Fin.cases
        (motive := fun c ↦ CellFiber s (rooksRight (consRowChoice hH o rc') c)
          (consRowChoice hH o rc' c))
        (castOptionFin H s (rooksInRow rc') (rooksRight (consRowChoice hH o rc')
          ⟨0, Nat.succ_pos B'.numCols⟩) (fun r ↦ (rooksRight_cons_zero hH
          (consRowChoice hH o rc') r).symm) o sc₀)
        (fun c ↦ castOptionFin (B'.colHeight c) s (rooksRight rc' c) (rooksRight
          (consRowChoice hH o rc') c.succ) (fun r ↦ (rooksRight_cons_succ hH
          (consRowChoice hH o rc') c r).symm) (rc' c) (sc' c))⟩
  left_inv x := by
    rcases x with ⟨rc, sc⟩
    obtain ⟨o, rc', rfl⟩ : ∃ o rc', consRowChoice hH o rc' = rc :=
      ⟨rc ⟨0, Nat.succ_pos B'.numCols⟩, fun c ↦ rc c.succ, funext (Fin.cases rfl fun _ ↦ rfl)⟩
    refine Sigma.ext rfl (heq_of_eq (funext fun c ↦ ?_))
    induction c using Fin.cases with
    | zero =>
      exact castOptionFin_inv H s
        (rooksRight (consRowChoice hH o rc') ⟨0, Nat.succ_pos B'.numCols⟩) (rooksInRow rc')
        (rooksRight_cons_zero hH (consRowChoice hH o rc'))
        (fun r ↦ (rooksRight_cons_zero hH (consRowChoice hH o rc') r).symm)
        o (sc ⟨0, Nat.succ_pos B'.numCols⟩)
    | succ c' =>
      exact castOptionFin_inv (B'.colHeight c') s
        (rooksRight (consRowChoice hH o rc') c'.succ) (rooksRight rc' c')
        (rooksRight_cons_succ hH (consRowChoice hH o rc') c')
        (fun r ↦ (rooksRight_cons_succ hH (consRowChoice hH o rc') c' r).symm)
        (rc' c') (sc c'.succ)
  right_inv y := by
    rcases y with ⟨⟨rc', sc'⟩, ⟨o, sc₀⟩⟩
    refine Sigma.ext (Sigma.ext rfl (heq_of_eq (funext fun c ↦
      castOptionFin_inv (B'.colHeight c) s (rooksRight rc' c)
        (rooksRight (consRowChoice hH o rc') c.succ)
        (fun r ↦ (rooksRight_cons_succ hH (consRowChoice hH o rc') c r).symm)
        (fun r ↦ rooksRight_cons_succ hH (consRowChoice hH o rc') c r) (rc' c) (sc' c))))
      (heq_of_eq (Sigma.ext rfl (heq_of_eq (castOptionFin_inv H s (rooksInRow rc')
        (rooksRight (consRowChoice hH o rc') ⟨0, Nat.succ_pos B'.numCols⟩)
        (fun r ↦ (rooksRight_cons_zero hH (consRowChoice hH o rc') r).symm)
        (fun r ↦ rooksRight_cons_zero hH (consRowChoice hH o rc') r) o sc₀))))

private def consPlacementEquiv (H : ℕ) (B' : FerrersBoard)
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H) (s : ℕ) :
    RowCreationPlacement (FerrersBoard.cons H B' hH) s ≃
      Σ φ' : RowCreationPlacement B' s,
        Σ o : Option (Fin H), OptionSubcell s (rooksInRow φ'.rowChoice) o :=
  (rowCreationEquiv (FerrersBoard.cons H B' hH) s).trans
    ((consSigmaEquiv H B' hH s).trans (Equiv.sigmaCongrLeft (rowCreationEquiv B' s)).symm)

private lemma consPlacementEquiv_symm_rowChoice_zero (H : ℕ) (B' : FerrersBoard)
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H) (s : ℕ)
    (φ' : RowCreationPlacement B' s) (o : Option (Fin H))
    (sc : OptionSubcell s (rooksInRow φ'.rowChoice) o) :
    ((consPlacementEquiv H B' hH s).symm ⟨φ', o, sc⟩).rowChoice ⟨0, Nat.succ_pos _⟩ = o := rfl

@[simp]
private lemma consPlacementEquiv_symm_rowChoice_succ (H : ℕ) (B' : FerrersBoard)
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H) (s : ℕ)
    (φ' : RowCreationPlacement B' s) (o : Option (Fin H))
    (sc : OptionSubcell s (rooksInRow φ'.rowChoice) o) (c : Fin B'.numCols) :
    ((consPlacementEquiv H B' hH s).symm ⟨φ', o, sc⟩).rowChoice c.succ = φ'.rowChoice c := rfl

private lemma sum_fin_congr {M : Type*} [AddCommMonoid M] {m n : ℕ} (h : m = n)
    (f : Fin m → M) (g : Fin n → M) (hfg : ∀ i : Fin m, f i = g (i.cast h)) :
    (∑ i : Fin m, f i) = ∑ j : Fin n, g j := by
  subst h; exact Finset.sum_congr rfl fun i _ ↦ hfg i

private lemma prod_fin_congr {M : Type*} [CommMonoid M] {m n : ℕ} (h : m = n)
    (f : Fin m → M) (g : Fin n → M) (hfg : ∀ i : Fin m, f i = g (i.cast h)) :
    (∏ i : Fin m, f i) = ∏ j : Fin n, g j := by
  subst h; exact Finset.prod_congr rfl fun i _ ↦ hfg i

private lemma consPlacementEquiv_symm_numRooks (H : ℕ) (B' : FerrersBoard)
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H) (s : ℕ)
    (φ' : RowCreationPlacement B' s) (o : Option (Fin H))
    (sc : OptionSubcell s (rooksInRow φ'.rowChoice) o) :
    ((consPlacementEquiv H B' hH s).symm ⟨φ', o, sc⟩).numRooks =
      (if o.isSome then 1 else 0) + φ'.numRooks := by
  set φ := (consPlacementEquiv H B' hH s).symm ⟨φ', o, sc⟩
  have hnum := FerrersBoard.cons_numCols H B' hH
  rw [RowCreationPlacement.numRooks, RowCreationPlacement.numRooks, Finset.card_filter,
    Finset.card_filter, ← sum_fin_congr hnum.symm (fun c : Fin (B'.numCols + 1) ↦
      if (φ.rowChoice (c.cast hnum.symm)).isSome then 1 else 0) _ (fun _ ↦ rfl),
    Fin.sum_univ_succ]
  have h0 : φ.rowChoice ((0 : Fin (B'.numCols + 1)).cast hnum.symm) = o := rfl
  have hs : ∀ c' : Fin B'.numCols, φ.rowChoice (c'.succ.cast hnum.symm) = φ'.rowChoice c' :=
    consPlacementEquiv_symm_rowChoice_succ H B' hH s φ' o sc
  simp only [h0, hs]; rfl

private lemma fin_cast_heq {m n : ℕ} (h : m = n) (i : Fin m) : HEq (Fin.cast h i) i := by
  subst h; rfl

private lemma castOptionFin_heq (n s : ℕ) (f g : ℕ → ℕ) (hfg : ∀ r, f r = g r)
    (o : Option (Fin n)) (sc : CellFiber s f o) :
    HEq (castOptionFin n s f g hfg o sc) sc := by
  cases o with
  | none => exact HEq.rfl
  | some r => exact fin_cast_heq (congrArg (subcellCount s) (hfg r.val)) sc

private lemma fin_val_eq_of_heq {m n : ℕ} (h : m = n) (a : Fin m) (b : Fin n)
    (hab : HEq a b) : a.val = b.val := by
  subst h; cases hab; rfl

private lemma subcellAt_eq_of_heq {B₁ B₂ : FerrersBoard} {s : ℕ}
    {rc₁ : ∀ c : Fin B₁.numCols, Option (Fin (B₁.colHeight c))}
    {rc₂ : ∀ c : Fin B₂.numCols, Option (Fin (B₂.colHeight c))}
    {c₁ : Fin B₁.numCols} {c₂ : Fin B₂.numCols}
    {r₁ : Fin (B₁.colHeight c₁)} {r₂ : Fin (B₂.colHeight c₂)}
    {o₁ : Option (Fin (B₁.colHeight c₁))} (ho₁ : o₁ = some r₁)
    {o₂ : Option (Fin (B₂.colHeight c₂))} (ho₂ : o₂ = some r₂)
    (sc₁ : CellFiber s (rooksRight rc₁ c₁) o₁) (sc₂ : CellFiber s (rooksRight rc₂ c₂) o₂)
    (hrr : rooksRight rc₁ c₁ r₁ = rooksRight rc₂ c₂ r₂) (hsc : HEq sc₁ sc₂) :
    (subcellAt rc₁ c₁ r₁ o₁ sc₁ ho₁).val = (subcellAt rc₂ c₂ r₂ o₂ sc₂ ho₂).val := by
  subst ho₁ ho₂
  exact fin_val_eq_of_heq (congrArg (subcellCount s) hrr) sc₁ sc₂ hsc

private lemma consPlacementEquiv_symm_subcellAt_succ (H : ℕ) (B' : FerrersBoard)
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H) (s : ℕ)
    (φ' : RowCreationPlacement B' s) (o : Option (Fin H))
    (sc : OptionSubcell s (rooksInRow φ'.rowChoice) o)
    (c : Fin B'.numCols) (r₀ : Fin (B'.colHeight c)) (hc' : φ'.rowChoice c = some r₀) :
    (subcellAt ((consPlacementEquiv H B' hH s).symm ⟨φ', o, sc⟩).rowChoice c.succ r₀
      (((consPlacementEquiv H B' hH s).symm ⟨φ', o, sc⟩).rowChoice c.succ)
      (((consPlacementEquiv H B' hH s).symm ⟨φ', o, sc⟩).subcellChoice c.succ)
      ((consPlacementEquiv_symm_rowChoice_succ H B' hH s φ' o sc c).trans hc')).val =
      (subcellAt φ'.rowChoice c r₀ (φ'.rowChoice c) (φ'.subcellChoice c) hc').val := by
  rcases φ' with ⟨rc', sc'⟩
  exact subcellAt_eq_of_heq _ hc' _ (sc' c) (rooksRight_cons_succ hH _ c r₀)
    (castOptionFin_heq (B'.colHeight c) s (rooksRight rc' c) _
      (fun r ↦ (rooksRight_cons_succ hH (consRowChoice hH o rc') c r).symm) (rc' c) (sc' c))

private lemma consPlacementEquiv_symm_colWeight_succ (H : ℕ) (B' : FerrersBoard)
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H) (s : ℕ) {R : Type*} [CommRing R] (h q : R)
    (φ' : RowCreationPlacement B' s) (o : Option (Fin H))
    (sc : OptionSubcell s (rooksInRow φ'.rowChoice) o) (c : Fin B'.numCols) :
    ((consPlacementEquiv H B' hH s).symm ⟨φ', o, sc⟩).colWeight h q c.succ =
      φ'.colWeight h q c := by
  set φ := (consPlacementEquiv H B' hH s).symm ⟨φ', o, sc⟩
  have hrc : ∀ c', φ.rowChoice c'.succ = φ'.rowChoice c' :=
    consPlacementEquiv_symm_rowChoice_succ H B' hH s φ' o sc
  have hrr : ∀ r, rooksRight φ.rowChoice c.succ r = rooksRight φ'.rowChoice c r := fun r ↦ by
    rw [rooksRight_cons_succ hH φ.rowChoice c r, funext hrc]
  cases hc' : φ'.rowChoice c with
  | none =>
    rw [φ.colWeight_none h q ((hrc c).trans hc'), φ'.colWeight_none h q hc']
    exact prod_fin_congr (FerrersBoard.cons_colHeight_succ H B' hH c) _ _
      fun r ↦ by simp only [Fin.val_cast, hrr]
  | some r₀ =>
    rw [φ.colWeight_some h q ((hrc c).trans hc'), φ'.colWeight_some h q hc']; congr 3
    · exact sum_fin_congr (FerrersBoard.cons_colHeight_succ H B' hH c)
        (fun r : Fin ((FerrersBoard.cons H B' hH).colHeight c.succ) ↦
          if r < r₀ then subcellCount s (rooksRight φ.rowChoice c.succ r.val) else 0)
        (fun r : Fin (B'.colHeight c) ↦
          if r < r₀ then subcellCount s (rooksRight φ'.rowChoice c r.val) else 0)
        fun r ↦ ite_congr (propext Fin.lt_def)
          (fun _ ↦ by rw [hrr, Fin.val_cast]) (fun _ ↦ rfl)
    · exact consPlacementEquiv_symm_subcellAt_succ H B' hH s φ' o sc c r₀ hc'

private lemma consPlacementEquiv_symm_weight_none (H : ℕ) (B' : FerrersBoard)
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H) (s : ℕ)
    {R : Type*} [CommRing R] (h q : R) (φ' : RowCreationPlacement B' s) :
    ((consPlacementEquiv H B' hH s).symm ⟨φ', none, PUnit.unit⟩).weight h q =
      q ^ (H + φ'.numRooks * s - φ'.numRooks) * φ'.weight h q := by
  set φ := (consPlacementEquiv H B' hH s).symm ⟨φ', none, PUnit.unit⟩
  have hnum := FerrersBoard.cons_numCols H B' hH
  rw [RowCreationPlacement.weight, ← prod_fin_congr hnum.symm
    (fun c : Fin (B'.numCols + 1) ↦ φ.colWeight h q (c.cast hnum.symm)) _ (fun _ ↦ rfl),
    Fin.prod_univ_succ]
  have hprod : ∏ c : Fin B'.numCols, φ.colWeight h q (c.succ.cast hnum.symm) = φ'.weight h q :=
    Finset.prod_congr rfl fun c _ ↦
      consPlacementEquiv_symm_colWeight_succ H B' hH s h q φ' none PUnit.unit c
  have hcol0 : φ.colWeight h q ((0 : Fin (B'.numCols + 1)).cast hnum.symm) =
      q ^ (H + φ'.numRooks * s - φ'.numRooks) := by
    have h0 : ((0 : Fin (B'.numCols + 1)).cast hnum.symm) = ⟨0, Nat.succ_pos B'.numCols⟩ := rfl
    have hrc' : (fun c' : Fin B'.numCols ↦ φ.rowChoice c'.succ) = φ'.rowChoice :=
      funext (consPlacementEquiv_symm_rowChoice_succ H B' hH s φ' none PUnit.unit)
    rw [h0, φ.colWeight_none h q (consPlacementEquiv_symm_rowChoice_zero H B' hH s φ' none
      PUnit.unit), prod_fin_congr (FerrersBoard.cons_colHeight_zero H B' hH) _
      (fun r : Fin H ↦ q ^ subcellCount s (rooksInRow φ'.rowChoice r.val))
      (fun r ↦ by rw [rooksRight_cons_zero hH φ.rowChoice r.val, hrc', Fin.val_cast]),
      Finset.prod_pow_eq_pow_sum, sum_subcellCount_rooksInRow hH φ']
  rw [hprod, hcol0]

private lemma consPlacementEquiv_symm_weight_some (H : ℕ) (B' : FerrersBoard)
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H) (s : ℕ)
    {R : Type*} [CommRing R] (h q : R) (φ' : RowCreationPlacement B' s) (r₀ : Fin H)
    (sc : OptionSubcell s (rooksInRow φ'.rowChoice) (some r₀)) :
    ((consPlacementEquiv H B' hH s).symm ⟨φ', some r₀, sc⟩).weight h q =
      (h * q ^ ((∑ r : Fin H,
        if r < r₀ then subcellCount s (rooksInRow φ'.rowChoice r.val) else 0) + sc.val)) *
        φ'.weight h q := by
  set φ := (consPlacementEquiv H B' hH s).symm ⟨φ', some r₀, sc⟩
  have hnum := FerrersBoard.cons_numCols H B' hH
  rw [RowCreationPlacement.weight, ← prod_fin_congr hnum.symm
    (fun c : Fin (B'.numCols + 1) ↦ φ.colWeight h q (c.cast hnum.symm)) _ (fun _ ↦ rfl),
    Fin.prod_univ_succ]
  have hprod : ∏ c : Fin B'.numCols, φ.colWeight h q (c.succ.cast hnum.symm) = φ'.weight h q :=
    Finset.prod_congr rfl fun c _ ↦
      consPlacementEquiv_symm_colWeight_succ H B' hH s h q φ' (some r₀) sc c
  have hcol0 : φ.colWeight h q ((0 : Fin (B'.numCols + 1)).cast hnum.symm) =
      h * q ^ ((∑ r : Fin H,
        if r < r₀ then subcellCount s (rooksInRow φ'.rowChoice r.val) else 0) + sc.val) := by
    have h0 : ((0 : Fin (B'.numCols + 1)).cast hnum.symm) = ⟨0, Nat.succ_pos B'.numCols⟩ := rfl
    have hrc' : (fun c' : Fin B'.numCols ↦ φ.rowChoice c'.succ) = φ'.rowChoice :=
      funext (consPlacementEquiv_symm_rowChoice_succ H B' hH s φ' (some r₀) sc)
    rw [h0, φ.colWeight_some h q
      (consPlacementEquiv_symm_rowChoice_zero H B' hH s φ' (some r₀) sc)]; congr 3
    · exact sum_fin_congr (FerrersBoard.cons_colHeight_zero H B' hH)
        (fun r : Fin ((FerrersBoard.cons H B' hH).colHeight ⟨0, Nat.succ_pos B'.numCols⟩) ↦
          if r < r₀ then subcellCount s (rooksRight φ.rowChoice ⟨0, Nat.succ_pos B'.numCols⟩ r.val)
          else 0)
        (fun r : Fin H ↦ if r < r₀ then subcellCount s (rooksInRow φ'.rowChoice r.val) else 0)
        fun r ↦ ite_congr (propext Fin.lt_def)
          (fun _ ↦ by rw [rooksRight_cons_zero hH φ.rowChoice r.val, hrc', Fin.val_cast])
          (fun _ ↦ rfl)
  rw [hprod, hcol0]

private lemma rookNumber_cons_aux {R : Type*} [CommRing R] (H : ℕ) (B' : FerrersBoard)
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H) (s : ℕ) (h q : R) (k : ℕ) :
    rookNumber (FerrersBoard.cons H B' hH) s h q k =
      q ^ (H + k * s - k) * rookNumber B' s h q k +
        ∑ φ' : RowCreationPlacement B' s,
          ∑ r₀ : Fin H, ∑ sc : Fin (subcellCount s (rooksInRow φ'.rowChoice r₀.val)),
            if φ'.numRooks + 1 = k then
              (h * q ^ ((∑ r : Fin H,
                if r < r₀ then subcellCount s (rooksInRow φ'.rowChoice r.val) else 0) + sc.val)) *
                φ'.weight h q
            else 0 := by
  rw [rookNumber, Finset.sum_filter, Fintype.sum_equiv (consPlacementEquiv H B' hH s) _
    (fun x ↦ if ((consPlacementEquiv H B' hH s).symm x).numRooks = k then
      ((consPlacementEquiv H B' hH s).symm x).weight h q else 0)
    (fun φ ↦ by rw [Equiv.symm_apply_apply])]
  simp_rw [Fintype.sum_sigma, Fintype.sum_option, Fintype.sum_unique, PUnit.default_eq_unit,
    consPlacementEquiv_symm_numRooks, consPlacementEquiv_symm_weight_none,
    consPlacementEquiv_symm_weight_some]
  simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte, zero_add,
    add_comm 1]
  rw [Finset.sum_add_distrib]; congr 1; rw [rookNumber, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ' _ ↦ ?_
  split_ifs with hnum
  · rw [hnum]
  · rw [mul_zero]

/-- Rook number of `FerrersBoard.cons H B' hH` for `0` rooks. -/
theorem rookNumber_cons_zero {R : Type*} [CommRing R] (H : ℕ) (B' : FerrersBoard)
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H) (s : ℕ) (h q : R) :
    rookNumber (FerrersBoard.cons H B' hH) s h q 0 = q ^ H * rookNumber B' s h q 0 := by
  rw [rookNumber_cons_aux]; simp

/-- Rook number recurrence of `FerrersBoard.cons H B' hH` for `k + 1` rooks. -/
theorem rookNumber_cons_succ {R : Type*} [CommRing R] (H : ℕ) (B' : FerrersBoard)
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H) (s : ℕ) (h q : R) (k : ℕ) :
    rookNumber (FerrersBoard.cons H B' hH) s h q (k + 1) =
      q ^ (H + (k + 1) * s - (k + 1)) * rookNumber B' s h q (k + 1) +
        (h * QAnalogue.qInt q (H + k * s - k)) * rookNumber B' s h q k := by
  rw [rookNumber_cons_aux]; congr 1
  rw [rookNumber, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ' _ ↦ ?_
  simp only [Nat.add_right_cancel_iff]
  split_ifs with hnum
  · simp_rw [mul_assoc h _ (φ'.weight h q), mul_comm _ (φ'.weight h q), ← mul_assoc h,
      ← Finset.mul_sum]
    rw [sum_fin_pow_lt_add q H (fun r ↦ subcellCount s (rooksInRow φ'.rowChoice r.val)),
      sum_subcellCount_rooksInRow hH φ', hnum]
  · simp

private lemma rookNumber_nil_zero {R : Type*} [CommRing R] (s : ℕ) (h q : R) :
    rookNumber (boardOfWord []) s h q 0 = 1 := by
  let u : Unique (RowCreationPlacement (boardOfWord []) s) :=
    { default := ⟨fun c ↦ Fin.elim0 c, fun c ↦ Fin.elim0 c⟩
      uniq := fun ⟨rc, sc⟩ ↦ by
        obtain rfl : rc = fun c ↦ Fin.elim0 c := funext fun c ↦ Fin.elim0 c
        congr 1; funext c; exact Fin.elim0 c }
  rw [rookNumber, Finset.filter_true_of_mem (fun _ _ ↦ by simp [RowCreationPlacement.numRooks,
    boardOfWord_numCols]), Fintype.sum_eq_single u.default fun φ hne ↦ absurd (u.uniq φ) hne]
  simp [RowCreationPlacement.weight, boardOfWord_numCols]

attribute [irreducible] rookNumber

private lemma rookNumber_zero_imp_le {R : Type*} [CommRing R] {B : FerrersBoard} {H : ℕ}
    (hB : ∀ c : Fin B.numCols, B.colHeight c ≤ H) (h q : R) {k : ℕ}
    (hrn : rookNumber B 0 h q k ≠ 0) : k ≤ H := by
  by_contra! hlt; exact hrn (rookNumber_zero_eq_zero_of_lt hB h q hlt)

private lemma exp_add_one_sub {R : Type*} [CommRing R] {w : List WordStep} {s : ℕ} {h q : R}
    {k : ℕ} (hrn : rookNumber (boardOfWord w) s h q k ≠ 0) :
    k ≤ w.count .V + k * s := by
  cases s with
  | zero => have := rookNumber_zero_imp_le (boardOfWord_colHeight_le w) h q hrn; omega
  | succ s' =>
    exact Nat.le_trans (Nat.le_mul_of_pos_right k (Nat.succ_pos s')) (Nat.le_add_left _ _)

/-- Normal-ordering theorem via row-creation rook numbers:
for any $q$-boson pair `(U, V)` in an `R`-algebra `A` (`U * V = q • (V * U) + h • V ^ s`) and
any word `w` over `{U, V}`, `WordStep.eval U V w` expands as
`∑ k ∈ Finset.range (w.count .U + 1), R_{s,h,q}[B(w), k] • ...`. -/
theorem word_eval_eq_sum_rookNumber {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {s : ℕ} {h q : R} {U V : A} (hUV : IsQBosonPair s h q U V) (w : List WordStep) :
    WordStep.eval U V w =
      ∑ k ∈ Finset.range (w.count .U + 1),
        rookNumber (boardOfWord w) s h q k •
          (V ^ (w.count .V + k * s - k) * U ^ (w.count .U - k)) := by
  induction w with
  | nil => simp [rookNumber_nil_zero]
  | cons x w ih =>
    cases x with
    | V =>
      rw [WordStep.eval_cons_V, ih, Finset.mul_sum, boardOfWord_V_cons,
        List.count_cons_of_ne (by decide), List.count_cons_self]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hrn : rookNumber (boardOfWord w) s h q k = 0
      · simp [hrn]
      · have hk := exp_add_one_sub hrn
        rw [mul_smul_comm, ← mul_assoc, ← pow_succ',
          show w.count .V + 1 + k * s - k = (w.count .V + k * s - k) + 1 by omega]
    | U =>
      set H := w.count .V; set n := w.count .U
      rw [WordStep.eval_cons_U, ih, Finset.mul_sum, List.count_cons_self,
        List.count_cons_of_ne (by decide)]; simp_rw [mul_smul_comm]
      have hterm1 : ∀ k ∈ Finset.range (n + 1),
          rookNumber (boardOfWord w) s h q k • (U * (V ^ (H + k * s - k) * U ^ (n - k))) =
          (q ^ (H + k * s - k) * rookNumber (boardOfWord w) s h q k) •
            (V ^ (H + k * s - k) * U ^ (n + 1 - k)) +
          ((h * QAnalogue.qInt q (H + k * s - k)) * rookNumber (boardOfWord w) s h q k) •
            (V ^ (H + (k + 1) * s - (k + 1)) * U ^ (n + 1 - (k + 1))) := by
        intro k hk; have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [← mul_assoc, U_mul_V_pow hUV (H + k * s - k), add_mul, smul_mul_assoc, smul_mul_assoc,
          smul_add, smul_smul, smul_smul, mul_assoc, ← pow_succ',
          show n - k + 1 = n + 1 - k by omega, show n + 1 - (k + 1) = n - k by omega,
          mul_comm (rookNumber _ _ _ _ _) (q ^ _), mul_comm (rookNumber _ _ _ _ _) (h * _)]
        congr 1
        by_cases hrn : rookNumber (boardOfWord w) s h q k = 0
        · simp [hrn]
        · by_cases hM : H + k * s - k = 0
          · simp [hM]
          · have hk' := exp_add_one_sub hrn
            rw [show H + k * s - k + s - 1 = H + (k + 1) * s - (k + 1) by
              rw [Nat.succ_mul]; omega]
      rw [Finset.sum_congr rfl hterm1, Finset.sum_add_distrib]
      have hsum1 : (∑ k ∈ Finset.range (n + 1),
            (q ^ (H + k * s - k) * rookNumber (boardOfWord w) s h q k) •
              (V ^ (H + k * s - k) * U ^ (n + 1 - k))) =
          ∑ k ∈ Finset.range (n + 2), (q ^ (H + k * s - k) * rookNumber (boardOfWord w) s h q k) •
            (V ^ (H + k * s - k) * U ^ (n + 1 - k)) := by
        rw [Finset.sum_range_succ _ (n + 1), rookNumber_eq_zero_of_numCols_lt _ _ _ _
          (by rw [boardOfWord_numCols]; exact Nat.lt_succ_self n), mul_zero, zero_smul, add_zero]
      have hsum2 : (∑ k ∈ Finset.range (n + 1),
            ((h * QAnalogue.qInt q (H + k * s - k)) * rookNumber (boardOfWord w) s h q k) •
              (V ^ (H + (k + 1) * s - (k + 1)) * U ^ (n + 1 - (k + 1)))) =
          ∑ k ∈ Finset.range (n + 2), (if k = 0 then (0 : R) else
            (h * QAnalogue.qInt q (H + (k - 1) * s - (k - 1))) *
              rookNumber (boardOfWord w) s h q (k - 1)) •
              (V ^ (H + k * s - k) * U ^ (n + 1 - k)) := by symm; rw [Finset.sum_range_succ']; simp
      rw [hsum1, hsum2, ← Finset.sum_add_distrib, boardOfWord_U_cons]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← add_smul]; congr 1
      cases k with
      | zero => simp [rookNumber_cons_zero, H]
      | succ k' => simp [rookNumber_cons_succ, H]

section Figure1Witness

/-- Witness word `w = V^2 U^3 V^3 U^2`. -/
def figure1Word : List WordStep := [.V, .V, .U, .U, .U, .V, .V, .V, .U, .U]

/-- Row choices for an explicit 2-rook placement on `B(V^2 U^3 V^3 U^2)` at `s = 2`: rooks in
columns `1` and `2`, both in row `1`. -/
def figure1RowChoice :
    ∀ c : Fin (boardOfWord figure1Word).numCols,
      Option (Fin ((boardOfWord figure1Word).colHeight c)) :=
  Fin.cases none (Fin.cases (some ⟨1, by decide⟩) (Fin.cases (some ⟨1, by decide⟩)
    (Fin.cases none (Fin.cases none (fun i ↦ Fin.elim0 i)))))

/-- Explicit 2-rook placement on `B(V^2 U^3 V^3 U^2)` at `s = 2` with rooks in columns `1` and
`2`, both in row `1`, using subcell `1` in column `1` and subcell `0` in column `2`. -/
def figure1Placement : RowCreationPlacement (boardOfWord figure1Word) 2 where
  rowChoice := figure1RowChoice
  subcellChoice := Fin.cases PUnit.unit (Fin.cases ⟨1, by decide⟩
    (Fin.cases ⟨0, by decide⟩ (Fin.cases PUnit.unit (Fin.cases PUnit.unit (fun i ↦ Fin.elim0 i)))))

private lemma rooksRight_eq_sum {B : FerrersBoard}
    (rc : ∀ c : Fin B.numCols, Option (Fin (B.colHeight c))) (c : Fin B.numCols) (r : ℕ) :
    rooksRight rc c r = ∑ c' : Fin B.numCols,
      if c.val < c'.val ∧ (rc c').map Fin.val = some r then 1 else 0 :=
  by rw [rooksRight_def, Finset.card_filter]; rfl

/-- Concrete 2-rook witness placement on `B(V^2 U^3 V^3 U^2)` at `s = 2`: `figure1Placement`
has `2` rooks and weight `h ^ 2 * q ^ 8`. -/
theorem figure1_witness {R : Type*} [CommRing R] (h q : R) :
    figure1Placement.numRooks = 2 ∧ figure1Placement.weight h q = h ^ 2 * q ^ 8 := by
  let hnum : (boardOfWord figure1Word).numCols = 5 := rfl
  refine ⟨by rw [RowCreationPlacement.numRooks, Finset.card_filter,
    ← sum_fin_congr hnum.symm (fun i : Fin 5 ↦
      if (figure1Placement.rowChoice (i.cast hnum.symm)).isSome then 1 else 0) _ (fun _ ↦ rfl),
    Fin.sum_univ_five]; rfl, ?_⟩
  rw [RowCreationPlacement.weight, ← prod_fin_congr hnum.symm
    (fun i : Fin 5 ↦ figure1Placement.colWeight h q (i.cast hnum.symm)) _ (fun _ ↦ rfl),
    Fin.prod_univ_five]
  have hrc0 : figure1Placement.rowChoice ((0 : Fin 5).cast hnum.symm) = none := rfl
  have hrc1 : figure1Placement.rowChoice ((1 : Fin 5).cast hnum.symm) = some ⟨1, by decide⟩ := rfl
  have hrc2 : figure1Placement.rowChoice ((2 : Fin 5).cast hnum.symm) = some ⟨1, by decide⟩ := rfl
  have hrc3 : figure1Placement.rowChoice ((3 : Fin 5).cast hnum.symm) = none := rfl
  have hrc4 : figure1Placement.rowChoice ((4 : Fin 5).cast hnum.symm) = none := rfl
  have hrr : ∀ (c : Fin (boardOfWord figure1Word).numCols) (r : ℕ),
      rooksRight figure1Placement.rowChoice c r =
        (if c.val < 1 ∧ 1 = r then 1 else 0) + (if c.val < 2 ∧ 1 = r then 1 else 0) := by
    intro c r
    rw [rooksRight_eq_sum, ← sum_fin_congr hnum.symm (fun c' : Fin 5 ↦
      if c.val < c'.val ∧ (figure1Placement.rowChoice (c'.cast hnum.symm)).map Fin.val = some r
      then 1 else 0) _ (fun _ ↦ rfl), Fin.sum_univ_five, hrc0, hrc1, hrc2, hrc3, hrc4]; simp
  have hlt01 : (0 : ℕ) < 1 := Nat.zero_lt_one
  have hlt11 : ¬ ((1 : ℕ) < 1) := Nat.lt_irrefl 1
  have hlt21 : ¬ ((2 : ℕ) < 1) := by omega
  have h0 : figure1Placement.colWeight h q ((0 : Fin 5).cast hnum.symm) = q ^ 5 := by
    have hht : (boardOfWord figure1Word).colHeight ((0 : Fin 5).cast hnum.symm) = 3 := rfl
    rw [figure1Placement.colWeight_none h q hrc0, ← prod_fin_congr hht.symm
      (fun r : Fin 3 ↦ q ^ subcellCount 2 (rooksRight figure1Placement.rowChoice
        ((0 : Fin 5).cast hnum.symm) r.val)) _ (fun _ ↦ rfl), Fin.prod_univ_three]
    simp [hrr]; ring
  have h12 : ∀ (c : Fin (boardOfWord figure1Word).numCols)
      (r₀ : Fin ((boardOfWord figure1Word).colHeight c)) (hr₀ : r₀.val = 1)
      (hrc : figure1Placement.rowChoice c = some r₀)
      (hht : (boardOfWord figure1Word).colHeight c = 3) (v : ℕ)
      (hv : (subcellAt figure1Placement.rowChoice c r₀
        (figure1Placement.rowChoice c) (figure1Placement.subcellChoice c) hrc).val = v),
      figure1Placement.colWeight h q c = h * q ^ (1 + v) := by
    intro c r₀ hr₀ hrc hht v hv
    rw [figure1Placement.colWeight_some h q hrc]
    rw [sum_fin_congr hht
      (fun r : Fin ((boardOfWord figure1Word).colHeight c) ↦
        if r < r₀ then subcellCount 2 (rooksRight figure1Placement.rowChoice c r.val) else 0)
      (fun r : Fin 3 ↦
        if r.val < 1 then subcellCount 2 (rooksRight figure1Placement.rowChoice c r.val) else 0)
      (fun r ↦ ite_congr (by rw [Fin.lt_def, hr₀, Fin.val_cast])
        (fun _ ↦ by rw [Fin.val_cast]) (fun _ ↦ rfl)), Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hlt01, hlt11, hlt21, ↓reduceIte, hrr, hv]
    simp
  have h34 : ∀ c : Fin (boardOfWord figure1Word).numCols, figure1Placement.rowChoice c = none →
      (boardOfWord figure1Word).colHeight c = 0 → figure1Placement.colWeight h q c = 1 :=
    fun c hrc hht ↦ by
      rw [figure1Placement.colWeight_none h q hrc]
      exact Finset.prod_eq_one fun r _ ↦ Fin.elim0 (Fin.cast hht r)
  rw [h0, h12 _ ⟨1, by decide⟩ rfl hrc1 rfl 1 rfl, h12 _ ⟨1, by decide⟩ rfl hrc2 rfl 0 rfl,
    h34 _ hrc3 rfl, h34 _ hrc4 rfl]; ring

private lemma rookNumber_nil_succ {R : Type*} [CommRing R] (s : ℕ) (h q : R) (k : ℕ) :
    rookNumber (boardOfWord []) s h q (k + 1) = 0 :=
  rookNumber_eq_zero_of_numCols_lt (boardOfWord []) s h q (by rw [boardOfWord_numCols]; simp)

private lemma rookNumber_U_cons_zero {R : Type*} [CommRing R]
    (w : List WordStep) (s : ℕ) (h q : R) : rookNumber (boardOfWord (.U :: w)) s h q 0 =
      q ^ (w.count .V) * rookNumber (boardOfWord w) s h q 0 :=
  by rw [boardOfWord_U_cons]; exact rookNumber_cons_zero _ _ (boardOfWord_colHeight_le w) s h q

private lemma rookNumber_U_cons_succ {R : Type*} [CommRing R]
    (w : List WordStep) (s : ℕ) (h q : R) (k : ℕ) :
    rookNumber (boardOfWord (.U :: w)) s h q (k + 1) =
      q ^ (w.count .V + (k + 1) * s - (k + 1)) * rookNumber (boardOfWord w) s h q (k + 1) +
        (h * QAnalogue.qInt q (w.count .V + k * s - k)) * rookNumber (boardOfWord w) s h q k :=
  by rw [boardOfWord_U_cons]; exact rookNumber_cons_succ _ _ (boardOfWord_colHeight_le w) s h q k

/-- Full rook number `R_{2,h,q}[B(V^2 U^3 V^3 U^2), 2] = h^2 q^3 [3]_q^2 [4]_q` (evaluating to
`36 * h^2` at `q = 1`, with `figure1Placement` contributing the `h^2 q^8` monomial). -/
theorem figure1_rookNumber {R : Type*} [CommRing R] (h q : R) :
    rookNumber (boardOfWord figure1Word) 2 h q 2 =
      h ^ 2 * q ^ 3 * QAnalogue.qInt q 3 ^ 2 * QAnalogue.qInt q 4 := by
  have hw : figure1Word = .V :: .V :: .U :: .U :: .U :: .V :: .V :: .V :: .U :: .U :: [] := rfl
  rw [hw, boardOfWord_V_cons, boardOfWord_V_cons]
  set w₀ : List WordStep := .V :: .V :: .V :: .U :: .U :: []
  have hB0 : boardOfWord w₀ = boardOfWord (.U :: .U :: []) := rfl
  have hc : w₀.count .V = 3 ∧ (WordStep.U :: w₀).count .V = 3 ∧
      (WordStep.U :: WordStep.U :: w₀).count .V = 3 := ⟨rfl, rfl, rfl⟩
  have h012 : rookNumber (boardOfWord w₀) 2 h q 0 = 1 ∧
      rookNumber (boardOfWord w₀) 2 h q 1 = 0 ∧ rookNumber (boardOfWord w₀) 2 h q 2 = 0 := by
    rw [hB0]; exact ⟨by simp [rookNumber_U_cons_zero, rookNumber_nil_zero],
      by simp [rookNumber_U_cons_succ, rookNumber_U_cons_zero, rookNumber_nil_zero,
        rookNumber_nil_succ], by simp [rookNumber_U_cons_succ, rookNumber_nil_succ]⟩
  have hU1 : rookNumber (boardOfWord (.U :: w₀)) 2 h q 0 = q ^ 3 ∧
      rookNumber (boardOfWord (.U :: w₀)) 2 h q 1 = h * QAnalogue.qInt q 3 ∧
      rookNumber (boardOfWord (.U :: w₀)) 2 h q 2 = 0 :=
    ⟨by rw [rookNumber_U_cons_zero, h012.1, hc.1, mul_one],
     by rw [rookNumber_U_cons_succ, h012.2.1, h012.1, hc.1]; simp,
     by rw [rookNumber_U_cons_succ, h012.2.2, h012.2.1]; simp⟩
  have hU2 : rookNumber (boardOfWord (.U :: .U :: w₀)) 2 h q 1 =
      q ^ 4 * (h * QAnalogue.qInt q 3) + (h * QAnalogue.qInt q 3) * q ^ 3 ∧
      rookNumber (boardOfWord (.U :: .U :: w₀)) 2 h q 2 =
      (h * QAnalogue.qInt q 4) * (h * QAnalogue.qInt q 3) :=
    ⟨by rw [rookNumber_U_cons_succ, hU1.2.1, hU1.1, hc.2.1],
     by rw [rookNumber_U_cons_succ, hU1.2.2, hU1.2.1, hc.2.1]; simp⟩
  rw [rookNumber_U_cons_succ, hU2.2, hU2.1, hc.2.2, QAnalogue.qInt_succ q 3,
    QAnalogue.qInt_succ q 2, QAnalogue.qInt_succ q 1, QAnalogue.qInt_one_right]; ring

end Figure1Witness

end RowCreationRookNumbers

end Papers.arxiv_1407_3343

end
