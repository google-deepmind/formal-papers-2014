module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto B. Corcino, Richell O. Celeste,
   Ken Joffaniel M. Gonzales, "Generalized $q$-Stirling numbers and normal ordering",
   arXiv:1407.3343v7, https://arxiv.org/abs/1407.3343v7. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1407_3343.GeneralizedQStirling
public import Mathlib.Combinatorics.Enumerative.Bell

import Mathlib.Tactic

/-!
# Staircase Column Decompositions and Generalized $q$-Bell Definitions

This module formalizes the generalized $q$-Bell polynomials and numbers, the uniform subcell-index
bijection for row-creation rook placements on Ferrers boards, the staircase and shifted-staircase
column decompositions, and the concrete Figure 2 witness from Section 4 of Corcino, Celeste, and
Gonzales (`arXiv:1407.3343v7`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1407_3343.genQBellPoly`, `Papers.arxiv_1407_3343.genQBell`: generalized
  $q$-Bell polynomials $B_{s,h,q}[n; x]$ and generalized $q$-Bell numbers $B_{s,h,q}[n]$.
- `Papers.arxiv_1407_3343.uncanceledSubcells`,
  `Papers.arxiv_1407_3343.colWeight_eq_of_uncanceledSubcells`,
  `Papers.arxiv_1407_3343.placementSubcellEquiv`,
  `Papers.arxiv_1407_3343.rookNumber_eq_sum_weight`: uncanceled-subcell counts per column,
  the uniform subcell-index bijection on Ferrers boards for all $s \in \mathbb{N}$ (including
  $s = 0$), and the placement-sum formula for `rookNumber`.
- `Papers.arxiv_1407_3343.IsStaircaseColDecomp`,
  `Papers.arxiv_1407_3343.existsUnique_staircaseColDecomp`,
  `Papers.arxiv_1407_3343.staircaseColDecomp`,
  `Papers.arxiv_1407_3343.figure2Cols`, `Papers.arxiv_1407_3343.figure2Placement`,
  `Papers.arxiv_1407_3343.figure2_witness`: staircase column decomposition on $J_n$ and the
  concrete witness for $n = 9$, $|\mathcal{C}| = 4$, $r = 4$.
- `Papers.arxiv_1407_3343.IsShiftedStaircaseColDecomp`,
  `Papers.arxiv_1407_3343.existsUnique_shiftedStaircaseColDecomp`,
  `Papers.arxiv_1407_3343.shiftedStaircaseColDecomp`: shifted-staircase column decomposition on
  $J_{n \oplus \alpha}$.

## Source correspondence

- `main.tex` (`arXiv:1407.3343v7`):
  - Section 4 (lines 400--409): generalized $q$-Bell polynomials $B_{s,h,q}[n; x]$ and numbers
    $B_{s,h,q}[n]$.
  - Section 4 (lines 449--453, 480--509): staircase column decomposition (Lemma 15),
    Figure 2 witness ($n = 9$, $|\mathcal{C}| = 4$, $r = 4$), and shifted-staircase column
    decomposition (Lemma 17).
-/

public section

namespace Papers.arxiv_1407_3343

section GenQBell

variable {R S : Type*} [Semiring R] [Semiring S]

/-- Generalized $q$-Bell polynomial $B_{s,h,q}[n; x] = \sum_{k = 0}^n S_{s,h,q}[n, k] x^k$ over a
semiring `R`. -/
def genQBellPoly (s : ℕ) (h q : R) (n : ℕ) (x : R) : R :=
  ∑ k ∈ Finset.range (n + 1), genQStirlingSecond s h q n k * x ^ k

/-- Generalized $q$-Bell number $B_{s,h,q}[n] = B_{s,h,q}[n; 1]$ over a semiring `R`. -/
def genQBell (s : ℕ) (h q : R) (n : ℕ) : R :=
  genQBellPoly s h q n 1

/-- Explicit sum unfolding of `genQBellPoly`. -/
theorem genQBellPoly_def (s : ℕ) (h q : R) (n : ℕ) (x : R) :
    genQBellPoly s h q n x =
      ∑ k ∈ Finset.range (n + 1), genQStirlingSecond s h q n k * x ^ k := by
  rfl

/-- Unfolding of `genQBell` as `genQBellPoly` evaluated at `1`. -/
theorem genQBell_def (s : ℕ) (h q : R) (n : ℕ) :
    genQBell s h q n = genQBellPoly s h q n 1 := by
  rfl

/-- Base evaluation $B_{s,h,q}[0; x] = 1$. -/
@[simp, grind =]
theorem genQBellPoly_zero (s : ℕ) (h q x : R) : genQBellPoly s h q 0 x = 1 := by
  simp [genQBellPoly]

/-- Base evaluation $B_{s,h,q}[0] = 1$. -/
@[simp, grind =]
theorem genQBell_zero (s : ℕ) (h q : R) : genQBell s h q 0 = 1 := by
  simp [genQBell]

/-- Positive-row sum representation $B_{s,h,q}[n + 1; x] = \sum_{k = 1}^{n + 1}
S_{s,h,q}[n + 1, k] x^k$, omitting the vanishing $k = 0$ term. -/
theorem genQBellPoly_succ_eq_sum_Icc (s : ℕ) (h q : R) (n : ℕ) (x : R) :
    genQBellPoly s h q (n + 1) x =
      ∑ k ∈ Finset.Icc 1 (n + 1), genQStirlingSecond s h q (n + 1) k * x ^ k := by
  rw [genQBellPoly, Finset.sum_range_succ']
  simp only [genQStirlingSecond_succ_zero, zero_mul, add_zero]
  refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 i, Nat.succ_le_succ (Nat.le_of_lt_succ
      (Finset.mem_range.mp hi))⟩
  · intro _ _ _ _ h12; dsimp only at h12; omega
  · intro k hk
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    exact ⟨k - 1, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
  · intro _ _; rfl

/-- Sum representation $B_{s,h,q}[n] = \sum_{k = 0}^n S_{s,h,q}[n, k]$. -/
theorem genQBell_eq_sum (s : ℕ) (h q : R) (n : ℕ) :
    genQBell s h q n = ∑ k ∈ Finset.range (n + 1), genQStirlingSecond s h q n k := by
  simp [genQBell, genQBellPoly]

/-- Positive-row sum representation $B_{s,h,q}[n + 1] = \sum_{k = 1}^{n + 1}
S_{s,h,q}[n + 1, k]$. -/
theorem genQBell_succ_eq_sum_Icc (s : ℕ) (h q : R) (n : ℕ) :
    genQBell s h q (n + 1) = ∑ k ∈ Finset.Icc 1 (n + 1), genQStirlingSecond s h q (n + 1) k := by
  simpa [genQBell] using genQBellPoly_succ_eq_sum_Icc s h q n 1

/-- Every semiring homomorphism preserves `genQBellPoly`. -/
theorem map_genQBellPoly (f : R →+* S) (s : ℕ) (h q : R) (n : ℕ) (x : R) :
    f (genQBellPoly s h q n x) = genQBellPoly s (f h) (f q) n (f x) := by
  simp [genQBellPoly, map_genQStirlingSecond]

/-- Every semiring homomorphism preserves `genQBell`. -/
theorem map_genQBell (f : R →+* S) (s : ℕ) (h q : R) (n : ℕ) :
    f (genQBell s h q n) = genQBell s (f h) (f q) n := by
  simpa [genQBell] using map_genQBellPoly f s h q n 1

end GenQBell

section SubcellBijection

private lemma staircaseBoard_numCols (n : ℕ) : (staircaseBoard n).numCols = n := rfl
private lemma staircaseBoard_colHeight (n : ℕ) (c : Fin (staircaseBoard n).numCols) :
    (staircaseBoard n).colHeight c = n - 1 - c.val := rfl
private lemma shiftedStaircaseBoard_numCols (n α : ℕ) :
    (shiftedStaircaseBoard n α).numCols = n := rfl
private lemma shiftedStaircaseBoard_colHeight (n α : ℕ)
    (c : Fin (shiftedStaircaseBoard n α).numCols) :
    (shiftedStaircaseBoard n α).colHeight c = n - 1 - c.val + α := rfl
private lemma numRooks_eq_card {B : FerrersBoard} {s : ℕ} (φ : RowCreationPlacement B s) :
    φ.numRooks = (Finset.univ.filter fun c : Fin B.numCols ↦ (φ.rowChoice c).isSome).card := rfl
private lemma weight_eq_prod {B : FerrersBoard} {s : ℕ} (φ : RowCreationPlacement B s)
    {R : Type*} [CommRing R] (h q : R) :
    φ.weight h q = ∏ c : Fin B.numCols, φ.colWeight h q c := rfl
private lemma subcellAt_some_val {B : FerrersBoard} {s : ℕ}
    (rc : ∀ c : Fin B.numCols, Option (Fin (B.colHeight c))) (c : Fin B.numCols)
    (r₀ : Fin (B.colHeight c)) (sc : Fin (subcellCount s (rooksRight rc c r₀.val))) :
    (subcellAt rc c r₀ (some r₀) sc rfl).val = sc.val := rfl

private def uncanceledSubcellsAux {B : FerrersBoard} {s : ℕ}
    (rowChoice : ∀ c : Fin B.numCols, Option (Fin (B.colHeight c))) (c : Fin B.numCols) :
    ∀ (o : Option (Fin (B.colHeight c))), CellFiber s (rooksRight rowChoice c) o → ℕ
  | none, _ => ∑ r : Fin (B.colHeight c), subcellCount s (rooksRight rowChoice c r.val)
  | some r₀, sc => (∑ r : Fin (B.colHeight c),
      if r < r₀ then subcellCount s (rooksRight rowChoice c r.val) else 0) + sc.val

/-- Number of uncanceled subcells not containing a rook in column `c` of a row-creation placement
`φ`: all subcells of column `c` when column `c` is empty, and the subcells strictly below the rook
(in earlier uncanceled rows together with earlier subcells of the rook's cell) when column `c`
contains a rook. -/
def uncanceledSubcells {B : FerrersBoard} {s : ℕ}
    (φ : RowCreationPlacement B s) (c : Fin B.numCols) : ℕ :=
  uncanceledSubcellsAux φ.rowChoice c (φ.rowChoice c) (φ.subcellChoice c)

private lemma uncanceledSubcellsAux_none {B : FerrersBoard} {s : ℕ}
    (rc : ∀ c : Fin B.numCols, Option (Fin (B.colHeight c))) (c : Fin B.numCols) :
    ∀ (o : Option (Fin (B.colHeight c))) (sc : CellFiber s (rooksRight rc c) o),
      o = none → uncanceledSubcellsAux rc c o sc =
        ∑ r : Fin (B.colHeight c), subcellCount s (rooksRight rc c r.val)
  | none, _, _ => rfl
  | some _, _, ho => absurd ho (by simp)

private lemma uncanceledSubcellsAux_some {B : FerrersBoard} {s : ℕ}
    (rc : ∀ c : Fin B.numCols, Option (Fin (B.colHeight c))) (c : Fin B.numCols)
    {r₀ : Fin (B.colHeight c)} :
    ∀ (o : Option (Fin (B.colHeight c))) (sc : CellFiber s (rooksRight rc c) o)
      (ho : o = some r₀),
      uncanceledSubcellsAux rc c o sc = (∑ r : Fin (B.colHeight c),
        if r < r₀ then subcellCount s (rooksRight rc c r.val) else 0) +
        (subcellAt rc c r₀ o sc ho).val
  | none, _, ho => absurd ho (by simp)
  | some r₁, _, ho => by obtain rfl : r₁ = r₀ := Option.some.inj ho; rfl

/-- Evaluation of `uncanceledSubcells` when column `c` contains no rook. -/
@[simp, grind =]
theorem uncanceledSubcells_none {B : FerrersBoard} {s : ℕ}
    (φ : RowCreationPlacement B s) {c : Fin B.numCols} (hrc : φ.rowChoice c = none) :
    uncanceledSubcells φ c =
      ∑ r : Fin (B.colHeight c), subcellCount s (rooksRight φ.rowChoice c r.val) :=
  uncanceledSubcellsAux_none φ.rowChoice c (φ.rowChoice c) (φ.subcellChoice c) hrc

/-- Evaluation of `uncanceledSubcells` when column `c` contains a rook in row `r₀`. -/
theorem uncanceledSubcells_some {B : FerrersBoard} {s : ℕ}
    (φ : RowCreationPlacement B s) {c : Fin B.numCols} {r₀ : Fin (B.colHeight c)}
    (hrc : φ.rowChoice c = some r₀) :
    uncanceledSubcells φ c =
      (∑ r : Fin (B.colHeight c),
        if r < r₀ then subcellCount s (rooksRight φ.rowChoice c r.val) else 0) +
      (subcellAt φ.rowChoice c r₀ (φ.rowChoice c) (φ.subcellChoice c) hrc).val :=
  uncanceledSubcellsAux_some φ.rowChoice c (φ.rowChoice c) (φ.subcellChoice c) hrc

/-- Case-split unfolding of `uncanceledSubcells`. -/
theorem uncanceledSubcells_def {B : FerrersBoard} {s : ℕ}
    (φ : RowCreationPlacement B s) (c : Fin B.numCols) :
    uncanceledSubcells φ c =
      match hrc : φ.rowChoice c with
      | none => ∑ r : Fin (B.colHeight c), subcellCount s (rooksRight φ.rowChoice c r.val)
      | some r₀ => (∑ r : Fin (B.colHeight c),
          if r < r₀ then subcellCount s (rooksRight φ.rowChoice c r.val) else 0) +
          (subcellAt φ.rowChoice c r₀ (φ.rowChoice c) (φ.subcellChoice c) hrc).val := by
  split
  · next hrc => exact uncanceledSubcells_none φ hrc
  · next r₀ hrc => exact uncanceledSubcells_some φ hrc

/-- Column weight in terms of `uncanceledSubcells`: $h q^{u_c}$ when column `c` contains a rook
and $q^{u_c}$ when column `c` is empty. -/
theorem colWeight_eq_of_uncanceledSubcells {B : FerrersBoard} {s : ℕ}
    (φ : RowCreationPlacement B s) {R : Type*} [CommRing R] (h q : R) (c : Fin B.numCols) :
    φ.colWeight h q c =
      if (φ.rowChoice c).isSome then h * q ^ uncanceledSubcells φ c
      else q ^ uncanceledSubcells φ c := by
  cases hrc : φ.rowChoice c with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [φ.colWeight_none h q hrc, uncanceledSubcells_none φ hrc, Finset.prod_pow_eq_pow_sum]
  | some r₀ =>
    simp only [Option.isSome_some, ↓reduceIte]
    rw [φ.colWeight_some h q hrc, uncanceledSubcells_some φ hrc]

/-- Total placement weight expressed via `numRooks` and `uncanceledSubcells`. -/
theorem weight_eq_pow_numRooks_mul_prod {B : FerrersBoard} {s : ℕ}
    (φ : RowCreationPlacement B s) {R : Type*} [CommRing R] (h q : R) :
    φ.weight h q = h ^ φ.numRooks * ∏ c : Fin B.numCols, q ^ uncanceledSubcells φ c := by
  rw [weight_eq_prod]
  have hcol : ∀ c : Fin B.numCols, φ.colWeight h q c =
      (if (φ.rowChoice c).isSome then h else 1) * q ^ uncanceledSubcells φ c := by
    intro c; rw [colWeight_eq_of_uncanceledSubcells]; split_ifs <;> ring
  simp_rw [hcol, Finset.prod_mul_distrib]; congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, numRooks_eq_card]

private lemma prefix_sum_add_lt {H : ℕ} (a : Fin H → ℕ) (r₀ : Fin H) (v : Fin (a r₀)) :
    (∑ r : Fin H, if r < r₀ then a r else 0) + v.val < ∑ r : Fin H, a r := by
  have hsplit : (∑ r : Fin H, a r) = (∑ r : Fin H, if r < r₀ then a r else 0) +
      (∑ r : Fin H, if ¬ (r < r₀) then a r else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by by_cases h : r < r₀ <;> simp [h]
  have hge : a r₀ ≤ ∑ r : Fin H, if ¬ (r < r₀) then a r else 0 := by
    simpa using Finset.single_le_sum (f := fun r : Fin H ↦ if ¬ (r < r₀) then a r else 0)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r₀)
  have hv := v.isLt; omega

private def sigmaFinMap {H : ℕ} (a : Fin H → ℕ) (x : Σ r₀ : Fin H, Fin (a r₀)) :
    Fin (∑ r : Fin H, a r) :=
  ⟨(∑ r : Fin H, if r < x.1 then a r else 0) + x.2.val, prefix_sum_add_lt a x.1 x.2⟩

private lemma prefix_sum_le_of_lt {H : ℕ} (a : Fin H → ℕ) {r₁ r₂ : Fin H} (hlt : r₁ < r₂) :
    (∑ r : Fin H, if r < r₁ then a r else 0) + a r₁ ≤ ∑ r : Fin H, if r < r₂ then a r else 0 := by
  calc (∑ r : Fin H, if r < r₁ then a r else 0) + a r₁
      = ∑ r : Fin H, ((if r < r₁ then a r else 0) + (if r = r₁ then a r else 0)) := by
          rw [Finset.sum_add_distrib]; simp
    _ ≤ ∑ r : Fin H, if r < r₂ then a r else 0 := Finset.sum_le_sum fun r _ ↦ by
        rcases lt_trichotomy r r₁ with h1 | rfl | h2
        · simp [h1, ne_of_lt h1, lt_trans h1 hlt]
        · simp [hlt]
        · simp [not_lt_of_gt h2, ne_of_gt h2]

private lemma sigmaFinMap_bijective {H : ℕ} (a : Fin H → ℕ) :
    Function.Bijective (sigmaFinMap a) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun ⟨r₁, v₁⟩ ⟨r₂, v₂⟩ heq ↦ ?_, by simp⟩
  have hval : (∑ r : Fin H, if r < r₁ then a r else 0) + v₁.val =
      (∑ r : Fin H, if r < r₂ then a r else 0) + v₂.val := Fin.mk.inj heq
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · have := prefix_sum_le_of_lt a hlt; have := v₁.isLt; omega
  · exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_left_cancel hval)))
  · have := prefix_sum_le_of_lt a hgt; have := v₂.isLt; omega

private lemma sum_rooksRight_col {B : FerrersBoard} {s : ℕ}
    (φ : RowCreationPlacement B s) (c : Fin B.numCols) :
    ∑ r : Fin (B.colHeight c), rooksRight φ.rowChoice c r.val =
      (Finset.univ.filter fun c' : Fin B.numCols ↦ c < c' ∧ (φ.rowChoice c').isSome).card := by
  simp only [rooksRight_def, Finset.card_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  by_cases hlt : c < c'
  · cases hrc : φ.rowChoice c' with
    | none => simp [hlt]
    | some r' =>
      have hr' : r'.val < B.colHeight c :=
        lt_of_lt_of_le r'.isLt (B.colHeight_anti (le_of_lt hlt))
      have hif : ∀ r : Fin (B.colHeight c),
          (if r'.val = r.val then 1 else 0) = if r = ⟨r'.val, hr'⟩ then 1 else 0 :=
        fun r ↦ by simp [Fin.ext_iff, eq_comm]
      simp [hlt, hif]
  · simp [hlt]

private lemma rooksRight_le_one_of_zero {B : FerrersBoard}
    (φ : RowCreationPlacement B 0) (c : Fin B.numCols) (r : ℕ) :
    rooksRight φ.rowChoice c r ≤ 1 := by
  have no_two : ∀ {c₁ c₂ : Fin B.numCols}, c₁ < c₂ →
      (φ.rowChoice c₁).map Fin.val = some r → (φ.rowChoice c₂).map Fin.val = some r → False := by
    intro c₁ c₂ hlt h1 h2
    obtain ⟨r₁, hr₁, rfl⟩ := Option.map_eq_some_iff.mp h1
    have hpos : 0 < rooksRight φ.rowChoice c₁ r₁.val := by
      rw [rooksRight_def]
      exact Finset.card_pos.mpr ⟨c₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, h2⟩⟩
    have hsc := subcellAt φ.rowChoice c₁ r₁ (φ.rowChoice c₁) (φ.subcellChoice c₁) hr₁
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hm, subcellCount_zero_succ] at hsc; exact Fin.elim0 hsc
  rw [rooksRight_def]; refine Finset.card_le_one.mpr fun c₁ hc₁ c₂ hc₂ ↦ ?_
  rw [Finset.mem_filter] at hc₁ hc₂
  rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
  · exact False.elim (no_two hlt hc₁.2.2 hc₂.2.2)
  · rfl
  · exact False.elim (no_two hgt hc₂.2.2 hc₁.2.2)

private lemma sum_subcellCount_col {B : FerrersBoard} {s : ℕ}
    (φ : RowCreationPlacement B s) (c : Fin B.numCols) :
    ∑ r : Fin (B.colHeight c), subcellCount s (rooksRight φ.rowChoice c r.val) =
      B.colHeight c +
        (Finset.univ.filter fun c' : Fin B.numCols ↦ c < c' ∧ (φ.rowChoice c').isSome).card * s -
        (Finset.univ.filter fun c' : Fin B.numCols ↦ c < c' ∧ (φ.rowChoice c').isSome).card := by
  have hsum := sum_rooksRight_col φ c
  cases s with
  | zero =>
    have hterm : ∀ r : Fin (B.colHeight c),
        subcellCount 0 (rooksRight φ.rowChoice c r.val) = 1 - rooksRight φ.rowChoice c r.val := by
      intro r
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (rooksRight_le_one_of_zero φ c r.val) with
        h0 | h1
      · rw [h0]; rfl
      · rw [h1]; rfl
    have hadd : (∑ r : Fin (B.colHeight c), (1 - rooksRight φ.rowChoice c r.val)) +
        (∑ r : Fin (B.colHeight c), rooksRight φ.rowChoice c r.val) = B.colHeight c := by
      rw [← Finset.sum_add_distrib]
      calc ∑ r : Fin (B.colHeight c),
            (1 - rooksRight φ.rowChoice c r.val + rooksRight φ.rowChoice c r.val)
          = ∑ _r : Fin (B.colHeight c), 1 := Finset.sum_congr rfl fun r _ ↦ by
            have := rooksRight_le_one_of_zero φ c r.val; omega
        _ = B.colHeight c := by simp
    rw [Finset.sum_congr rfl fun r _ ↦ hterm r]; rw [hsum] at hadd; omega
  | succ s' =>
    have hterm : ∀ r : Fin (B.colHeight c),
        subcellCount (s' + 1) (rooksRight φ.rowChoice c r.val) =
          1 + rooksRight φ.rowChoice c r.val * s' := fun _ ↦ rfl
    rw [Finset.sum_congr rfl fun r _ ↦ hterm r, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_fin, smul_eq_mul, mul_one, ← Finset.sum_mul, hsum, Nat.mul_succ]; omega

private lemma filter_lt_isSome_eq {B : FerrersBoard} {s : ℕ}
    (φ : RowCreationPlacement B s) (c : Fin B.numCols) :
    ((Finset.univ.filter fun c' : Fin B.numCols ↦ (φ.rowChoice c').isSome).filter (c < ·)) =
      Finset.univ.filter fun c' : Fin B.numCols ↦ c < c' ∧ (φ.rowChoice c').isSome := by
  ext c'; simp [and_comm]

private lemma uncanceledSubcells_lt_of_isSome {B : FerrersBoard} {s : ℕ}
    (φ : RowCreationPlacement B s) {c : Fin B.numCols} (hc : (φ.rowChoice c).isSome) :
    let S := Finset.univ.filter fun c' : Fin B.numCols ↦ (φ.rowChoice c').isSome
    uncanceledSubcells φ c <
      B.colHeight c + (S.filter (c < ·)).card * s - (S.filter (c < ·)).card := by
  intro S; obtain ⟨r₀, hr₀⟩ := Option.isSome_iff_exists.mp hc; rw [uncanceledSubcells_some φ hr₀]
  have hlt := prefix_sum_add_lt
    (fun r : Fin (B.colHeight c) ↦ subcellCount s (rooksRight φ.rowChoice c r.val)) r₀
    (subcellAt φ.rowChoice c r₀ (φ.rowChoice c) (φ.subcellChoice c) hr₀)
  rwa [sum_subcellCount_col φ c, ← filter_lt_isSome_eq φ c] at hlt

private def placementToSubcell {B : FerrersBoard} {s : ℕ} (φ : RowCreationPlacement B s) :
    Σ S : {S : Finset (Fin B.numCols) // ∀ c ∈ S, 0 < B.colHeight c},
      ∀ c : S.1, Fin (B.colHeight c.1 + (S.1.filter (c.1 < ·)).card * s -
        (S.1.filter (c.1 < ·)).card) :=
  ⟨⟨Finset.univ.filter fun c ↦ (φ.rowChoice c).isSome, fun _ hc ↦
      (Option.isSome_iff_exists.mp (Finset.mem_filter.mp hc).2).choose.pos⟩,
    fun c ↦ ⟨uncanceledSubcells φ c.1,
      uncanceledSubcells_lt_of_isSome φ (Finset.mem_filter.mp c.2).2⟩⟩

private lemma subcellData_val_eq {B : FerrersBoard} {s : ℕ}
    (x y : Σ S : {S : Finset (Fin B.numCols) // ∀ c ∈ S, 0 < B.colHeight c},
      ∀ c : S.1, Fin (B.colHeight c.1 + (S.1.filter (c.1 < ·)).card * s -
        (S.1.filter (c.1 < ·)).card))
    (heq : x = y) (c : Fin B.numCols) (hc₁ : c ∈ x.1.1) :
    (x.2 ⟨c, hc₁⟩).val = (y.2 ⟨c, (congrArg (fun z ↦ z.1.1) heq) ▸ hc₁⟩).val := by
  subst heq; rfl

private lemma subcellSigma_mk_eq {α : Type*} {P : Finset α → Prop} {F : Finset α → α → ℕ}
    {s₁ s₂ : {S : Finset α // P S}} {u₁ : ∀ c : s₁.1, Fin (F s₁.1 c.1)}
    {u₂ : ∀ c : s₂.1, Fin (F s₂.1 c.1)} (hS : s₁.1 = s₂.1)
    (hu : ∀ (c : α) (hc₁ : c ∈ s₁.1) (hc₂ : c ∈ s₂.1), (u₁ ⟨c, hc₁⟩).val = (u₂ ⟨c, hc₂⟩).val) :
    (⟨s₁, u₁⟩ : Σ S : {S // P S}, ∀ c : S.1, Fin (F S.1 c.1)) = ⟨s₂, u₂⟩ := by
  rcases s₁ with ⟨S₁, p₁⟩; rcases s₂ with ⟨S₂, p₂⟩
  dsimp only at hS hu; subst hS; cases Subsingleton.elim p₁ p₂
  congr 1; funext c; exact Fin.ext (hu c.1 c.2 c.2)

private lemma rooksRight_congr_gt {B : FerrersBoard}
    {rc₁ rc₂ : ∀ c : Fin B.numCols, Option (Fin (B.colHeight c))} {c : Fin B.numCols}
    (hgt : ∀ c' : Fin B.numCols, c < c' → rc₁ c' = rc₂ c') (r : ℕ) :
    rooksRight rc₁ c r = rooksRight rc₂ c r := by
  rw [rooksRight_def, rooksRight_def]
  refine congrArg Finset.card (Finset.filter_congr fun c' _ ↦ ?_)
  by_cases hlt : c < c' <;> simp [hlt, hgt c']

private lemma placementToSubcell_injective (B : FerrersBoard) (s : ℕ) :
    Function.Injective (placementToSubcell (B := B) (s := s)) := by
  intro φ₁ φ₂ heq
  have hS : (Finset.univ.filter fun c ↦ (φ₁.rowChoice c).isSome) =
      Finset.univ.filter fun c ↦ (φ₂.rowChoice c).isSome := congrArg (fun x ↦ x.1.1) heq
  have hu : ∀ (c : Fin B.numCols)
      (hc₁ : c ∈ Finset.univ.filter fun c' ↦ (φ₁.rowChoice c').isSome),
      uncanceledSubcells φ₁ c = uncanceledSubcells φ₂ c :=
    fun c hc₁ ↦ subcellData_val_eq (placementToSubcell φ₁) (placementToSubcell φ₂) heq c hc₁
  have hrc : φ₁.rowChoice = φ₂.rowChoice := by
    suffices hcol : ∀ d : ℕ, ∀ c : Fin B.numCols, B.numCols - 1 - c.val = d →
        φ₁.rowChoice c = φ₂.rowChoice c from funext fun c ↦ hcol (B.numCols - 1 - c.val) c rfl
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro c _
      have hrr : ∀ r : ℕ, rooksRight φ₁.rowChoice c r = rooksRight φ₂.rowChoice c r :=
        rooksRight_congr_gt fun c' hlt ↦
          ih (B.numCols - 1 - c'.val) (by have := c'.isLt; have : c.val < c'.val := hlt; omega)
            c' rfl
      have hisSome : (φ₁.rowChoice c).isSome = (φ₂.rowChoice c).isSome := by
        have hm := Finset.ext_iff.mp hS c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        cases h1 : (φ₁.rowChoice c).isSome <;> cases h2 : (φ₂.rowChoice c).isSome <;> simp_all
      cases hrc₁ : φ₁.rowChoice c with
      | none =>
        rw [hrc₁] at hisSome
        exact (Option.eq_none_iff_forall_ne_some.mpr fun r hr ↦ by
          rw [hr] at hisSome; simp at hisSome).symm
      | some r₁ =>
        obtain ⟨r₂, hrc₂⟩ := Option.isSome_iff_exists.mp (by simpa [hrc₁] using hisSome.symm)
        have hu_eq := hu c (by simp [hrc₁])
        rw [uncanceledSubcells_some φ₁ hrc₁, uncanceledSubcells_some φ₂ hrc₂] at hu_eq
        set a : Fin (B.colHeight c) → ℕ :=
          fun r ↦ subcellCount s (rooksRight φ₁.rowChoice c r.val)
        have ha2 : ∀ r : Fin (B.colHeight c),
            subcellCount s (rooksRight φ₂.rowChoice c r.val) = a r :=
          fun r ↦ by simp [a, hrr r.val]
        set v₁ := subcellAt φ₁.rowChoice c r₁ (φ₁.rowChoice c) (φ₁.subcellChoice c) hrc₁
        set v₂ : Fin (a r₂) := Fin.cast (ha2 r₂)
          (subcellAt φ₂.rowChoice c r₂ (φ₂.rowChoice c) (φ₂.subcellChoice c) hrc₂)
        have hsum2 : (∑ r : Fin (B.colHeight c),
            if r < r₂ then subcellCount s (rooksRight φ₂.rowChoice c r.val) else 0) =
            ∑ r : Fin (B.colHeight c), if r < r₂ then a r else 0 :=
          Finset.sum_congr rfl fun r _ ↦ by rw [ha2 r]
        have hmap : sigmaFinMap a ⟨r₁, v₁⟩ = sigmaFinMap a ⟨r₂, v₂⟩ :=
          Fin.ext (by dsimp only [sigmaFinMap, v₂, Fin.val_cast]; rwa [hsum2] at hu_eq)
        obtain rfl : r₁ = r₂ := congrArg Sigma.fst ((sigmaFinMap_bijective a).1 hmap)
        exact hrc₂.symm
  rcases φ₁ with ⟨rc, sc₁⟩; rcases φ₂ with ⟨rc₂, sc₂⟩; dsimp only at hrc; subst hrc
  congr 1; funext c
  have hu_some : ∀ r₁ : Fin (B.colHeight c), ∀ h : rc c = some r₁,
      (subcellAt rc c r₁ (rc c) (sc₁ c) h).val = (subcellAt rc c r₁ (rc c) (sc₂ c) h).val := by
    intro r₁ h; have hu_eq := hu c (by simp [h])
    rw [uncanceledSubcells_some ⟨rc, sc₁⟩ h, uncanceledSubcells_some ⟨rc, sc₂⟩ h] at hu_eq
    exact Nat.add_left_cancel hu_eq
  revert hu_some; generalize sc₁ c = x₁, sc₂ c = x₂; revert x₁ x₂
  cases h : rc c with
  | none => intro _ _ _; exact Subsingleton.elim _ _
  | some r₁ => intro _ _ hu_some; exact Fin.ext (hu_some r₁ rfl)

private def castCellFiber {n s : ℕ} {f g : ℕ → ℕ} (hfg : ∀ r, f r = g r) :
    ∀ o : Option (Fin n), CellFiber s f o → CellFiber s g o
  | none, _ => PUnit.unit
  | some r, sc => Fin.cast (congrArg (subcellCount s) (hfg r.val)) sc

private lemma subcellAt_castCellFiber_val {B : FerrersBoard} {s : ℕ}
    {rc rc' : ∀ c : Fin B.numCols, Option (Fin (B.colHeight c))}
    (c : Fin B.numCols) (r₁ : Fin (B.colHeight c))
    (hrr : ∀ r : ℕ, rooksRight rc' c r = rooksRight rc c r)
    (o o2 : Option (Fin (B.colHeight c))) (sc' : CellFiber s (rooksRight rc' c) o)
    (ho : o = some r₁) (ho2 : o2 = some r₁) (heq_o : o2 = o) :
    (subcellAt rc c r₁ o2 (cast (congrArg (CellFiber s (rooksRight rc c)) heq_o.symm)
      (castCellFiber hrr o sc')) ho2).val = (subcellAt rc' c r₁ o sc' ho).val := by
  subst ho heq_o; rfl

private lemma subcellAt_eq_cast_val {B : FerrersBoard} {s : ℕ}
    (rc : ∀ c : Fin B.numCols, Option (Fin (B.colHeight c)))
    (c : Fin B.numCols) (r₀ : Fin (B.colHeight c)) {n : ℕ} (sc₀ : Fin n)
    (heq : n = subcellCount s (rooksRight rc c r₀.val))
    (o₀ : Option (Fin (B.colHeight c))) (hrc0 : o₀ = some r₀) :
    (subcellAt rc c r₀ o₀ (cast (congrArg (CellFiber s (rooksRight rc c)) hrc0.symm)
      (Fin.cast heq sc₀)) hrc0).val = sc₀.val := by
  subst hrc0; simp [subcellAt_some_val]

private lemma placementToSubcell_surjective (B : FerrersBoard) (s : ℕ) :
    Function.Surjective (placementToSubcell (B := B) (s := s)) := by
  rintro ⟨⟨S, hS⟩, u⟩
  suffices hstep : ∀ k ≤ B.numCols, ∃ φ : RowCreationPlacement B s,
      (∀ c : Fin B.numCols, c.val < k → φ.rowChoice c = none) ∧
      (∀ c : Fin B.numCols, k ≤ c.val → ((φ.rowChoice c).isSome ↔ c ∈ S)) ∧
      (∀ (c : Fin B.numCols) (hc : c ∈ S), k ≤ c.val →
        uncanceledSubcells φ c = (u ⟨c, hc⟩).val) by
    obtain ⟨φ, _, hmem, hu_eq⟩ := hstep 0 (Nat.zero_le _)
    have hS_eq : (placementToSubcell φ).1.1 = S := Finset.ext fun c ↦ by
      change c ∈ Finset.univ.filter (fun c' ↦ (φ.rowChoice c').isSome) ↔ c ∈ S
      rw [Finset.mem_filter]
      exact ⟨fun h ↦ (hmem c (Nat.zero_le _)).mp h.2,
        fun h ↦ ⟨Finset.mem_univ c, (hmem c (Nat.zero_le _)).mpr h⟩⟩
    exact ⟨φ, subcellSigma_mk_eq
      (P := fun S' ↦ ∀ c' ∈ S', 0 < B.colHeight c')
      (F := fun S' c' ↦
        B.colHeight c' + (S'.filter (c' < ·)).card * s - (S'.filter (c' < ·)).card)
      (s₁ := (placementToSubcell φ).1) (s₂ := ⟨S, hS⟩)
      (u₁ := (placementToSubcell φ).2) (u₂ := u) hS_eq fun c _ hc₂ ↦ hu_eq c hc₂ (Nat.zero_le _)⟩
  intro k hk; induction hdiff : B.numCols - k generalizing k with
  | zero =>
    obtain rfl : k = B.numCols := by omega
    exact ⟨⟨fun _ ↦ none, fun _ ↦ PUnit.unit⟩, fun _ _ ↦ rfl,
      fun c hc ↦ absurd hc (not_le_of_gt c.isLt), fun c _ hc ↦ absurd hc (not_le_of_gt c.isLt)⟩
  | succ m ih =>
    have hklt : k < B.numCols := by omega
    obtain ⟨φ', hnone', hmem', hu'⟩ := ih (k + 1) (by omega) (by omega)
    let c₀ : Fin B.numCols := ⟨k, hklt⟩
    by_cases hc₀ : c₀ ∈ S
    · have hfilt : (Finset.univ.filter fun c' : Fin B.numCols ↦
          c₀ < c' ∧ (φ'.rowChoice c').isSome) = S.filter (c₀ < ·) := by
        ext c'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hlt, hs⟩ ↦ ⟨(hmem' c' (by have : k < c'.val := hlt; omega)).mp hs, hlt⟩,
          fun ⟨hs, hlt⟩ ↦ ⟨hlt, (hmem' c' (by have : k < c'.val := hlt; omega)).mpr hs⟩⟩
      have hsum : ∑ r : Fin (B.colHeight c₀), subcellCount s (rooksRight φ'.rowChoice c₀ r.val) =
          B.colHeight c₀ + (S.filter (c₀ < ·)).card * s - (S.filter (c₀ < ·)).card := by
        rw [sum_subcellCount_col φ' c₀, hfilt]
      obtain ⟨⟨r₀, sc₀⟩, hpair⟩ := (sigmaFinMap_bijective
        (fun r : Fin (B.colHeight c₀) ↦ subcellCount s (rooksRight φ'.rowChoice c₀ r.val))).2
        (Fin.cast hsum.symm (u ⟨c₀, hc₀⟩))
      let rc : ∀ c : Fin B.numCols, Option (Fin (B.colHeight c)) :=
        fun c ↦ if h : c = c₀ then some (Fin.cast (by rw [h]) r₀) else φ'.rowChoice c
      have hrr_ge : ∀ c : Fin B.numCols, k ≤ c.val →
          ∀ r : ℕ, rooksRight rc c r = rooksRight φ'.rowChoice c r := fun c hge r ↦
        rooksRight_congr_gt (fun c' hlt ↦ by
          have hne : c' ≠ c₀ := fun heq ↦ by subst heq; exact absurd hge (not_le_of_gt hlt)
          simp [rc, hne]) r
      let φ : RowCreationPlacement B s :=
        { rowChoice := rc
          subcellChoice := fun c ↦
            if hlt : c.val < k then by
              have hne : c ≠ c₀ := fun heq ↦ by subst heq; exact Nat.lt_irrefl k hlt
              have hrc_none : rc c = none := by simp [rc, hne, hnone' c (Nat.lt_succ_of_lt hlt)]
              exact cast (congrArg (CellFiber s (rooksRight rc c)) hrc_none.symm) PUnit.unit
            else if h : c = c₀ then by
              subst h; have hrc0 : rc c₀ = some r₀ := by simp [rc]
              exact cast (congrArg (CellFiber s (rooksRight rc c₀)) hrc0.symm)
                (Fin.cast (congrArg (subcellCount s) (hrr_ge c₀ le_rfl r₀.val).symm) sc₀)
            else by
              have hrc_ne : rc c = φ'.rowChoice c := by simp [rc, h]
              exact cast (congrArg (CellFiber s (rooksRight rc c)) hrc_ne.symm)
                (castCellFiber (fun r ↦ (hrr_ge c (by omega) r).symm)
                  (φ'.rowChoice c) (φ'.subcellChoice c)) }
      refine ⟨φ, fun c hlt ↦ ?_, fun c hge ↦ ?_, fun c hc hge ↦ ?_⟩
      · have hne : c ≠ c₀ := fun heq ↦ by subst heq; exact Nat.lt_irrefl k hlt
        simp [φ, rc, hne, hnone' c (Nat.lt_succ_of_lt hlt)]
      · by_cases h : c = c₀
        · subst h; simp [φ, rc, hc₀]
        · simp [φ, rc, h, hmem' c (by have : c.val ≠ k := fun hv ↦ h (Fin.ext hv); omega)]
      · by_cases h : c = c₀
        · subst h; have hrc0 : φ.rowChoice c₀ = some r₀ := by simp [φ, rc]
          rw [uncanceledSubcells_some φ hrc0]
          have hsc0 : φ.subcellChoice c₀ =
              cast (congrArg (CellFiber s (rooksRight rc c₀)) hrc0.symm)
                (Fin.cast (congrArg (subcellCount s) (hrr_ge c₀ le_rfl r₀.val).symm) sc₀) := by
            dsimp only [φ, c₀]; simp
          have hsub : (subcellAt φ.rowChoice c₀ r₀ (φ.rowChoice c₀)
              (φ.subcellChoice c₀) hrc0).val = sc₀.val := by
            rw [hsc0]; exact subcellAt_eq_cast_val φ.rowChoice c₀ r₀ sc₀
              (congrArg (subcellCount s) (hrr_ge c₀ le_rfl r₀.val).symm) (φ.rowChoice c₀) hrc0
          rw [hsub, Finset.sum_congr rfl fun r _ ↦ by rw [hrr_ge c₀ le_rfl r.val]]
          simpa [sigmaFinMap] using congrArg Fin.val hpair
        · have hge' : k + 1 ≤ c.val := by have : c.val ≠ k := fun hv ↦ h (Fin.ext hv); omega
          have hrc_ne : φ.rowChoice c = φ'.rowChoice c := by simp [φ, rc, h]
          obtain ⟨r₁, hr₁'⟩ := Option.isSome_iff_exists.mp ((hmem' c hge').mpr hc)
          have hr₁ : φ.rowChoice c = some r₁ := hrc_ne.trans hr₁'
          rw [uncanceledSubcells_some φ hr₁, ← hu' c hc hge', uncanceledSubcells_some φ' hr₁']
          congr 1
          · exact Finset.sum_congr rfl fun r _ ↦ by rw [hrr_ge c hge r.val]
          · have hsc_eq : φ.subcellChoice c =
                cast (congrArg (CellFiber s (rooksRight rc c)) hrc_ne.symm)
                  (castCellFiber (fun r ↦ (hrr_ge c hge r).symm)
                    (φ'.rowChoice c) (φ'.subcellChoice c)) := by
              dsimp only [φ]; simp [not_lt_of_ge hge, h]
            rw [hsc_eq]; exact subcellAt_castCellFiber_val c r₁ (fun r ↦ (hrr_ge c hge r).symm)
              (φ'.rowChoice c) (φ.rowChoice c) (φ'.subcellChoice c) hr₁' hr₁ hrc_ne
    · refine ⟨φ', fun c hlt ↦ hnone' c (Nat.lt_succ_of_lt hlt), fun c hge ↦ ?_, fun c hc _ ↦ ?_⟩
      · by_cases h : c = c₀
        · subst h; simp [hnone' c₀ (Nat.lt_succ_self k), hc₀]
        · exact hmem' c (by have : c.val ≠ k := fun hv ↦ h (Fin.ext hv); omega)
      · have hne : c ≠ c₀ := fun heq ↦ hc₀ (heq ▸ hc)
        exact hu' c hc (by have : c.val ≠ k := fun hv ↦ hne (Fin.ext hv); omega)

/-- Uniform bijection between row-creation placements `RowCreationPlacement B s` on any Ferrers
board `B` (for all `s : ℕ`, including `s = 0`) and pairs `(S, u)` consisting of a subset `S` of
positive-height rook columns and a subcell index
`u c : Fin (B.colHeight c + (S.filter (c < ·)).card * s - (S.filter (c < ·)).card)` for each
`c ∈ S`. -/
noncomputable def placementSubcellEquiv (B : FerrersBoard) (s : ℕ) :
    RowCreationPlacement B s ≃
      Σ S : {S : Finset (Fin B.numCols) // ∀ c ∈ S, 0 < B.colHeight c},
        ∀ c : S.1, Fin (B.colHeight c.1 + (S.1.filter (c.1 < ·)).card * s -
          (S.1.filter (c.1 < ·)).card) :=
  Equiv.ofBijective placementToSubcell
    ⟨placementToSubcell_injective B s, placementToSubcell_surjective B s⟩

/-- The rook-column set `(placementSubcellEquiv B s φ).1.1` consists of the columns where `φ`
places a rook. -/
@[simp, grind =]
theorem placementSubcellEquiv_fst {B : FerrersBoard} {s : ℕ}
    (φ : RowCreationPlacement B s) :
    (placementSubcellEquiv B s φ).1.1 =
      Finset.univ.filter fun c : Fin B.numCols ↦ (φ.rowChoice c).isSome := by rfl

/-- `placementSubcellEquiv` preserves the number of rooks: `S.card = φ.numRooks`. -/
@[grind =]
theorem card_placementSubcellEquiv_fst {B : FerrersBoard} {s : ℕ}
    (φ : RowCreationPlacement B s) :
    (placementSubcellEquiv B s φ).1.1.card = φ.numRooks := by rfl

/-- On rook columns `c ∈ S`, `(placementSubcellEquiv B s φ).2 ⟨c, hc⟩` equals
`uncanceledSubcells φ c`. -/
@[simp, grind =]
theorem placementSubcellEquiv_snd_val {B : FerrersBoard} {s : ℕ}
    (φ : RowCreationPlacement B s) (c : {c // c ∈ (placementSubcellEquiv B s φ).1.1}) :
    ((placementSubcellEquiv B s φ).2 c).val = uncanceledSubcells φ c.1 := by rfl

/-- On empty columns `c ∉ S`, `uncanceledSubcells φ c` equals the total uncanceled subcell count
`B.colHeight c + (S.filter (c < ·)).card * s - (S.filter (c < ·)).card`. -/
theorem uncanceledSubcells_of_notMem_placementSubcellEquiv {B : FerrersBoard} {s : ℕ}
    (φ : RowCreationPlacement B s) {c : Fin B.numCols}
    (hc : c ∉ (placementSubcellEquiv B s φ).1.1) :
    uncanceledSubcells φ c =
      B.colHeight c + ((placementSubcellEquiv B s φ).1.1.filter (c < ·)).card * s -
        ((placementSubcellEquiv B s φ).1.1.filter (c < ·)).card := by
  have hnone : φ.rowChoice c = none := by
    rw [placementSubcellEquiv_fst, Finset.mem_filter] at hc
    cases h : φ.rowChoice c with
    | none => rfl
    | some _ => exact absurd ⟨Finset.mem_univ c, by simp [h]⟩ hc
  rw [uncanceledSubcells_none φ hnone, sum_subcellCount_col φ c,
    placementSubcellEquiv_fst, filter_lt_isSome_eq]

private noncomputable def placementSum {R : Type*} [CommRing R]
    (B : FerrersBoard) (s : ℕ) (h q : R) (k : ℕ) : R :=
  ∑ φ ∈ Finset.univ.filter (fun φ : RowCreationPlacement B s ↦ φ.numRooks = k), φ.weight h q

private lemma placementSum_eq_subcell_sum {R : Type*} [CommRing R]
    (B : FerrersBoard) (s : ℕ) (h q : R) (k : ℕ) :
    placementSum B s h q k =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin B.numCols))).filter
          (fun S ↦ (∀ c ∈ S, 0 < B.colHeight c) ∧ S.card = k),
        h ^ k *
          (∏ c ∈ Finset.univ \ S,
            q ^ (B.colHeight c + (S.filter (c < ·)).card * s - (S.filter (c < ·)).card)) *
          ∏ c ∈ S, QAnalogue.qInt q
            (B.colHeight c + (S.filter (c < ·)).card * s - (S.filter (c < ·)).card) := by
  rw [placementSum, Finset.sum_filter, Fintype.sum_equiv (placementSubcellEquiv B s) _
    (fun x ↦ if x.1.1.card = k then
      h ^ k * ∏ c : Fin B.numCols, q ^ (if hc : c ∈ x.1.1 then (x.2 ⟨c, hc⟩).val
        else B.colHeight c + (x.1.1.filter (c < ·)).card * s -
          (x.1.1.filter (c < ·)).card) else 0)
    (fun φ ↦ by
      rw [card_placementSubcellEquiv_fst]; split_ifs with hk
      · rw [← hk, weight_eq_pow_numRooks_mul_prod]; congr 1
        refine Finset.prod_congr rfl fun c _ ↦ ?_
        split_ifs with hc
        · rfl
        · rw [uncanceledSubcells_of_notMem_placementSubcellEquiv φ hc]
      · rfl), Fintype.sum_sigma]
  trans ∑ S : {S : Finset (Fin B.numCols) // ∀ c ∈ S, 0 < B.colHeight c},
    if S.1.card = k then
      h ^ k * (∏ c ∈ Finset.univ \ S.1,
          q ^ (B.colHeight c + (S.1.filter (c < ·)).card * s - (S.1.filter (c < ·)).card)) *
        ∏ c ∈ S.1, QAnalogue.qInt q
          (B.colHeight c + (S.1.filter (c < ·)).card * s - (S.1.filter (c < ·)).card)
    else 0
  · refine Finset.sum_congr rfl fun ⟨S, hS⟩ _ ↦ ?_
    split_ifs with hk
    · have hsplit : ∀ u : (∀ c : S, Fin (B.colHeight c.1 + (S.filter (c.1 < ·)).card * s -
            (S.filter (c.1 < ·)).card)),
          (∏ c : Fin B.numCols, q ^ (if hc : c ∈ S then (u ⟨c, hc⟩).val
            else B.colHeight c + (S.filter (c < ·)).card * s - (S.filter (c < ·)).card)) =
          (∏ c ∈ Finset.univ \ S,
            q ^ (B.colHeight c + (S.filter (c < ·)).card * s - (S.filter (c < ·)).card)) *
          ∏ c : S, q ^ (u c).val := fun u ↦ by
        rw [← Finset.prod_sdiff (Finset.subset_univ S)]; congr 1
        · exact Finset.prod_congr rfl fun c hc ↦ by simp [(Finset.mem_sdiff.mp hc).2]
        · rw [← Finset.prod_coe_sort S]; exact Finset.prod_congr rfl fun c _ ↦ by simp [c.2]
      simp_rw [hsplit, ← mul_assoc, ← Finset.mul_sum]; congr 1
      rw [← Fintype.prod_sum (fun (c : S) (i : Fin _) ↦ q ^ i.val), ← Finset.prod_coe_sort S]
      exact Finset.prod_congr rfl fun c _ ↦ by
        rw [Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ q ^ m), QAnalogue.qInt_def]
    · simp
  · rw [← Finset.sum_subtype
      ((Finset.univ : Finset (Finset (Fin B.numCols))).filter fun S ↦ ∀ c ∈ S, 0 < B.colHeight c)
      (fun S ↦ by simp)
      (fun S ↦ if S.card = k then
        h ^ k * (∏ c ∈ Finset.univ \ S,
            q ^ (B.colHeight c + (S.filter (c < ·)).card * s - (S.filter (c < ·)).card)) *
          ∏ c ∈ S, QAnalogue.qInt q
            (B.colHeight c + (S.filter (c < ·)).card * s - (S.filter (c < ·)).card)
        else 0), ← Finset.sum_filter, Finset.filter_filter]

private lemma filter_succ_card {m : ℕ} (S' : Finset (Fin m)) (i : Fin m) :
    ((S'.map (Fin.succEmb m)).filter (Fin.succEmb m i < ·)).card = (S'.filter (i < ·)).card := by
  have hmap : (S'.map (Fin.succEmb m)).filter (Fin.succEmb m i < ·) =
      (S'.filter (i < ·)).map (Fin.succEmb m) := by
    ext c; rw [Finset.mem_filter]; induction c using Fin.cases <;> simp [Fin.succ_lt_succ_iff]
  rw [hmap, Finset.card_map]

private lemma filter_insert_zero_succ_card {m : ℕ} (S' : Finset (Fin m)) (i : Fin m) :
    ((insert (0 : Fin (m + 1)) (S'.map (Fin.succEmb m))).filter (Fin.succEmb m i < ·)).card =
      (S'.filter (i < ·)).card := by
  rw [Finset.filter_insert, ite_eq_right_iff.mpr (by simp), filter_succ_card]

private lemma filter_zero_lt_succ_card {m : ℕ} (S' : Finset (Fin m)) :
    ((S'.map (Fin.succEmb m)).filter ((0 : Fin (m + 1)) < ·)).card = S'.card := by
  rw [Finset.filter_true_of_mem (fun c hc ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hc; exact Fin.succ_pos j), Finset.card_map]

private lemma map_preimage_succ {m : ℕ} {S : Finset (Fin (m + 1))} (hz : (0 : Fin (m + 1)) ∉ S) :
    (S.preimage Fin.succ (Fin.succ_injective m).injOn).map (Fin.succEmb m) = S := by
  ext c; induction c using Fin.cases <;> simp [hz]

private lemma insert_zero_map_preimage_succ {m : ℕ} {S : Finset (Fin (m + 1))}
    (hz : (0 : Fin (m + 1)) ∈ S) :
    insert (0 : Fin (m + 1))
      ((S.preimage Fin.succ (Fin.succ_injective m).injOn).map (Fin.succEmb m)) = S := by
  ext c; induction c using Fin.cases <;> simp [hz]

private lemma placementSum_eq_subcell_sum_of_numCols {R : Type*} [CommRing R]
    (B : FerrersBoard) {n : ℕ} (hnum : B.numCols = n) (colH : Fin n → ℕ)
    (hcol : ∀ c : Fin n, B.colHeight (c.cast hnum.symm) = colH c)
    (s : ℕ) (h q : R) (k : ℕ) :
    placementSum B s h q k =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter
          (fun S ↦ (∀ c ∈ S, 0 < colH c) ∧ S.card = k),
        h ^ k *
          (∏ c ∈ Finset.univ \ S,
            q ^ (colH c + (S.filter (c < ·)).card * s - (S.filter (c < ·)).card)) *
          ∏ c ∈ S, QAnalogue.qInt q
            (colH c + (S.filter (c < ·)).card * s - (S.filter (c < ·)).card) := by
  rcases B with ⟨nc, ch, hanti⟩; dsimp only at hnum hcol; subst hnum
  have hch : ch = colH := funext hcol; subst hch; exact placementSum_eq_subcell_sum _ s h q k

private lemma placementSum_cons_aux {R : Type*} [CommRing R] (H : ℕ) (B' : FerrersBoard)
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H) (s : ℕ) (h q : R) (k : ℕ) :
    placementSum (FerrersBoard.cons H B' hH) s h q k =
      q ^ (H + k * s - k) * placementSum B' s h q k +
        if 1 ≤ k then
          (h * QAnalogue.qInt q (H + (k - 1) * s - (k - 1))) * placementSum B' s h q (k - 1)
        else 0 := by
  set m := B'.numCols
  let colH : Fin (m + 1) → ℕ := Fin.cases H B'.colHeight
  have hcolH : ∀ i : Fin m, colH (Fin.succEmb m i) = B'.colHeight i := fun _ ↦ rfl
  have hnum : (FerrersBoard.cons H B' hH).numCols = m + 1 := FerrersBoard.cons_numCols H B' hH
  have hcol : ∀ c : Fin (m + 1),
      (FerrersBoard.cons H B' hH).colHeight (c.cast hnum.symm) = colH c :=
    Fin.cases (FerrersBoard.cons_colHeight_zero H B' hH)
      (FerrersBoard.cons_colHeight_succ H B' hH)
  rw [placementSum_eq_subcell_sum_of_numCols _ hnum colH hcol s h q k]
  set allSets := (Finset.univ : Finset (Finset (Fin (m + 1)))).filter
    (fun S ↦ (∀ c ∈ S, 0 < colH c) ∧ S.card = k)
  rw [← Finset.sum_filter_add_sum_filter_not allSets (fun S ↦ (0 : Fin (m + 1)) ∉ S)]
  congr 1
  · rw [placementSum_eq_subcell_sum B' s h q k, Finset.mul_sum]
    refine Finset.sum_nbij' (fun S ↦ S.preimage Fin.succ (Fin.succ_injective m).injOn)
      (fun S' ↦ S'.map (Fin.succEmb m)) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      obtain ⟨hS1, hz0⟩ := Finset.mem_filter.mp hS
      obtain ⟨_, hpos, hcard⟩ := Finset.mem_filter.mp hS1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun i hi ↦ hpos i.succ (Finset.mem_preimage.mp hi), ?_⟩
      rw [← Finset.card_map (Fin.succEmb m), map_preimage_succ hz0, hcard]
    · intro S' hS'
      obtain ⟨_, hpos', hcard'⟩ := Finset.mem_filter.mp hS'
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by simp⟩
      · intro c hc; obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hc; exact hpos' i hi
      · rw [Finset.card_map, hcard']
    · intro S hS; exact map_preimage_succ (Finset.mem_filter.mp hS).2
    · intro S' _; ext i; simp
    · intro S hS
      obtain ⟨hS1, hz0⟩ := Finset.mem_filter.mp hS
      obtain ⟨_, _, hcard⟩ := Finset.mem_filter.mp hS1
      set S' := S.preimage Fin.succ (Fin.succ_injective m).injOn
      have hmap : S'.map (Fin.succEmb m) = S := map_preimage_succ hz0
      have hcard' : S'.card = k := by rw [← Finset.card_map (Fin.succEmb m), hmap, hcard]
      have hsdiff : (Finset.univ : Finset (Fin (m + 1))) \ S'.map (Fin.succEmb m) =
          insert 0 ((Finset.univ \ S').map (Fin.succEmb m)) := by
        ext c; induction c using Fin.cases <;> simp
      rw [← hmap, hsdiff, Finset.prod_insert (by simp), Finset.prod_map, Finset.prod_map,
        show ((S'.map (Fin.succEmb m)).filter ((0 : Fin (m + 1)) < ·)).card = k by
          rw [filter_zero_lt_succ_card, hcard']]
      simp_rw [hcolH, filter_succ_card]; simp only [colH, Fin.cases_zero]; ring
  · split_ifs with hk1
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1; simp only [Nat.add_sub_cancel]
      rcases Nat.eq_zero_or_pos H with rfl | hHpos
      · rw [Finset.filter_eq_empty_iff.mpr fun S hS hz0 ↦
          Nat.lt_irrefl 0 ((Finset.mem_filter.mp hS).2.1 0 (Decidable.of_not_not hz0)),
          Finset.sum_empty]
        rcases k' with _ | k''
        · simp
        · rw [placementSum_eq_subcell_sum, Finset.sum_eq_zero fun S' hS' ↦ by
            obtain ⟨_, hpos', hcard'⟩ := Finset.mem_filter.mp hS'
            obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < S'.card)
            have := hpos' i hi; have := hH i; omega, mul_zero]
      · rw [placementSum_eq_subcell_sum B' s h q k', Finset.mul_sum]
        refine Finset.sum_nbij' (fun S ↦ S.preimage Fin.succ (Fin.succ_injective m).injOn)
          (fun S' ↦ insert 0 (S'.map (Fin.succEmb m))) ?_ ?_ ?_ ?_ ?_
        · intro S hS
          obtain ⟨hS1, hz0⟩ := Finset.mem_filter.mp hS
          obtain ⟨_, hpos, hcard⟩ := Finset.mem_filter.mp hS1
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun i hi ↦ hpos i.succ (Finset.mem_preimage.mp hi), ?_⟩
          have hc1 := congrArg Finset.card
            (insert_zero_map_preimage_succ (Decidable.of_not_not hz0))
          rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, hcard] at hc1; omega
        · intro S' hS'
          obtain ⟨_, hpos', hcard'⟩ := Finset.mem_filter.mp hS'
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by simp⟩
          · intro c hc; rcases Finset.mem_insert.mp hc with rfl | hc'
            · exact hHpos
            · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hc'; exact hpos' i hi
          · rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, hcard']
        · intro S hS
          exact insert_zero_map_preimage_succ (Decidable.of_not_not (Finset.mem_filter.mp hS).2)
        · intro S' _; ext i; simp
        · intro S hS
          obtain ⟨hS1, hz0⟩ := Finset.mem_filter.mp hS
          obtain ⟨_, _, hcard⟩ := Finset.mem_filter.mp hS1
          set S' := S.preimage Fin.succ (Fin.succ_injective m).injOn
          have hins : insert 0 (S'.map (Fin.succEmb m)) = S :=
            insert_zero_map_preimage_succ (Decidable.of_not_not hz0)
          have hcard' : S'.card = k' := by
            have hc1 := congrArg Finset.card hins
            rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, hcard] at hc1; omega
          have hsdiff : (Finset.univ : Finset (Fin (m + 1))) \ insert 0 (S'.map (Fin.succEmb m)) =
              (Finset.univ \ S').map (Fin.succEmb m) := by
            ext c; induction c using Fin.cases <;> simp
          rw [← hins, hsdiff, Finset.prod_map, Finset.prod_insert (by simp), Finset.prod_map,
            show ((insert (0 : Fin (m + 1)) (S'.map (Fin.succEmb m))).filter
              ((0 : Fin (m + 1)) < ·)).card = k' by
              simp [Finset.filter_insert, filter_zero_lt_succ_card, hcard']]
          simp_rw [hcolH, filter_insert_zero_succ_card]
          simp only [colH, Fin.cases_zero, pow_succ]; ring
    · obtain rfl : k = 0 := by omega
      rw [Finset.filter_eq_empty_iff.mpr fun S hS hz0 ↦ by
        have hcard := Finset.card_eq_zero.mp (Finset.mem_filter.mp hS).2.2
        subst hcard; exact Finset.notMem_empty 0 (Decidable.of_not_not hz0), Finset.sum_empty]

private lemma rookNumber_staircase_zero_zero {R : Type*} [CommRing R] (s : ℕ) (h q : R) :
    rookNumber (staircaseBoard 0) s h q 0 = 1 := by
  simpa using (genQStirlingSecond_eq_staircase_rookNumber s h q (le_rfl : 0 ≤ 0)).symm

private lemma rookNumber_staircase_zero_succ {R : Type*} [CommRing R]
    (s : ℕ) (h q : R) (k : ℕ) :
    rookNumber (staircaseBoard 0) s h q (k + 1) = 0 :=
  rookNumber_eq_zero_of_numCols_lt (staircaseBoard 0) s h q (Nat.succ_pos k)

/-- Explicit placement-sum formula for `rookNumber B s h q k` on any Ferrers board `B`,
proved via the column-prepending recurrences without unfolding `rookNumber`. -/
theorem rookNumber_eq_sum_weight {R : Type*} [CommRing R]
    (B : FerrersBoard) (s : ℕ) (h q : R) (k : ℕ) :
    rookNumber B s h q k =
      ∑ φ ∈ Finset.univ.filter (fun φ : RowCreationPlacement B s ↦ φ.numRooks = k),
        φ.weight h q := by
  change rookNumber B s h q k = placementSum B s h q k
  suffices hgen : ∀ n : ℕ, ∀ B' : FerrersBoard, B'.numCols = n →
      ∀ k' : ℕ, rookNumber B' s h q k' = placementSum B' s h q k' from hgen B.numCols B rfl k
  intro n; induction n with
  | zero =>
    intro B' hnum k'
    have hB : B' = staircaseBoard 0 := FerrersBoard.ext_of_eq hnum fun c ↦ Fin.elim0 (c.cast hnum)
    subst hB; rw [placementSum_eq_subcell_sum]
    have hS_emp : ∀ S : Finset (Fin (staircaseBoard 0).numCols), S = ∅ :=
      fun S ↦ Finset.eq_empty_of_forall_notMem fun c _ ↦ Fin.elim0 c
    cases k' with
    | zero =>
      rw [rookNumber_staircase_zero_zero, show ((Finset.univ : Finset (Finset _)).filter
        (fun S ↦ (∀ c ∈ S, 0 < (staircaseBoard 0).colHeight c) ∧ S.card = 0)) = {∅} by
          ext S; rw [hS_emp S]; simp, Finset.sum_singleton]
      simp only [pow_zero, one_mul, Finset.sdiff_empty, Finset.prod_empty, mul_one]
      exact (Finset.prod_eq_one fun x _ ↦ Fin.elim0 x).symm
    | succ k' =>
      rw [rookNumber_staircase_zero_succ, show ((Finset.univ : Finset (Finset _)).filter
        (fun S ↦ (∀ c ∈ S, 0 < (staircaseBoard 0).colHeight c) ∧ S.card = k' + 1)) = ∅ by
          ext S; rw [hS_emp S]; simp, Finset.sum_empty]
  | succ m ih =>
    intro B' hnum k'
    let H := B'.colHeight ⟨0, by omega⟩
    let Btail : FerrersBoard :=
      { numCols := m, colHeight := fun i ↦ B'.colHeight ⟨i.val + 1, by omega⟩,
        colHeight_anti := fun a b hab ↦
          B'.colHeight_anti (Fin.mk_le_mk.mpr (Nat.add_le_add_right hab 1)) }
    have hH : ∀ c : Fin Btail.numCols, Btail.colHeight c ≤ H :=
      fun c ↦ B'.colHeight_anti (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have hB : B' = FerrersBoard.cons H Btail hH :=
      FerrersBoard.ext_of_eq hnum fun ⟨cval, _⟩ ↦ by cases cval <;> rfl
    rw [hB]
    cases k' with
    | zero => rw [rookNumber_cons_zero, placementSum_cons_aux, ih Btail rfl 0]; simp
    | succ k'' =>
      rw [rookNumber_cons_succ, placementSum_cons_aux, ih Btail rfl (k'' + 1), ih Btail rfl k'']
      simp

end SubcellBijection

section ColumnDecompositions

private def greedyColSetAux (m : ℕ) (isRook : Fin m → Bool) (u : Fin m → ℕ) (α s : ℕ) :
    ℕ → Finset (Fin m)
  | 0 => ∅
  | k + 1 =>
      let C := greedyColSetAux m isRook u α s k
      if hk : k < m then
        let i : Fin m := ⟨m - 1 - k, by omega⟩
        if isRook i = true ∧ u i < α + s * (C.filter (i < ·)).card then insert i C else C
      else C

private lemma existsUnique_greedyColSet {m : ℕ} (isRook : Fin m → Bool) (u : Fin m → ℕ)
    (α s : ℕ)
    (hnone : ∀ i : Fin m, isRook i = false →
      ∀ t ≤ (Finset.univ.filter fun j : Fin m ↦ i < j ∧ isRook j = true).card,
        α + s * t ≤ u i) :
    ∃! C : Finset (Fin m),
      (∀ i ∈ C, isRook i = true ∧ u i < α + s * (C.filter (i < ·)).card) ∧
      (∀ i : Fin m, i ∉ C → α + s * (C.filter (i < ·)).card ≤ u i) := by
  have hstep : ∀ k ≤ m,
      let C := greedyColSetAux m isRook u α s k
      (∀ j ∈ C, m - k ≤ j.val ∧ isRook j = true) ∧
      (∀ i : Fin m, m - k ≤ i.val →
        (i ∈ C → isRook i = true ∧ u i < α + s * (C.filter (i < ·)).card) ∧
        (i ∉ C → α + s * (C.filter (i < ·)).card ≤ u i)) := by
    intro k hk; induction k with
    | zero =>
      exact ⟨fun _ h ↦ absurd h (Finset.notMem_empty _),
        fun i hi ↦ absurd hi (not_le_of_gt i.isLt)⟩
    | succ k ih =>
      have hklt : k < m := by omega
      obtain ⟨hsupp, hspec⟩ := ih (Nat.le_of_succ_le hk)
      set C := greedyColSetAux m isRook u α s k
      let i₀ : Fin m := ⟨m - 1 - k, by omega⟩
      have hi₀_val : i₀.val = m - 1 - k := rfl
      have hi₀_notMem : i₀ ∉ C := fun hm ↦ by have := (hsupp i₀ hm).1; omega
      have hfilt_gt : ∀ i : Fin m, m - k ≤ i.val →
          (insert i₀ C).filter (i < ·) = C.filter (i < ·) := fun i hi ↦ by
        rw [Finset.filter_insert, ite_eq_right_iff.mpr fun hlt ↦ by
          have : i.val < i₀.val := hlt; omega]
      have hfilt_eq : (insert i₀ C).filter (i₀ < ·) = C.filter (i₀ < ·) := by
        rw [Finset.filter_insert, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl i₀)]
      have hnext : greedyColSetAux m isRook u α s (k + 1) =
          if isRook i₀ = true ∧ u i₀ < α + s * (C.filter (i₀ < ·)).card
          then insert i₀ C else C := by simp only [greedyColSetAux, hklt, ↓reduceDIte]; rfl
      dsimp only; rw [hnext]
      by_cases hcond : isRook i₀ = true ∧ u i₀ < α + s * (C.filter (i₀ < ·)).card
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
        refine ⟨fun j hj ↦ ?_, fun i hi ↦ ?_⟩
        · rcases Finset.mem_insert.mp hj with rfl | hjC
          · exact ⟨by omega, hcond.1⟩
          · exact ⟨by have := (hsupp j hjC).1; omega, (hsupp j hjC).2⟩
        · by_cases heq : i = i₀
          · subst heq
            exact ⟨fun _ ↦ ⟨hcond.1, by rw [hfilt_eq]; exact hcond.2⟩,
              fun hn ↦ absurd (Finset.mem_insert_self i₀ C) hn⟩
          · have hge : m - k ≤ i.val := by
              have : i.val ≠ m - 1 - k := fun hv ↦ heq (Fin.ext (hv.trans hi₀_val.symm)); omega
            rw [hfilt_gt i hge, show (i ∈ insert i₀ C ↔ i ∈ C) by simp [heq]]
            exact hspec i hge
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
        refine ⟨fun j hj ↦ ⟨by have := (hsupp j hj).1; omega, (hsupp j hj).2⟩, fun i hi ↦ ?_⟩
        by_cases heq : i = i₀
        · subst heq; refine ⟨fun hm ↦ absurd hm hi₀_notMem, fun _ ↦ ?_⟩
          cases hr : isRook i₀ with
          | false =>
            refine hnone i₀ hr _ (Finset.card_le_card fun j hj ↦ ?_)
            obtain ⟨hjC, hlt⟩ := Finset.mem_filter.mp hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt, (hsupp j hjC).2⟩
          | true =>
            have hle : ¬ (u i₀ < α + s * (C.filter (i₀ < ·)).card) := fun hu ↦ hcond ⟨hr, hu⟩
            omega
        · exact hspec i (by
            have : i.val ≠ m - 1 - k := fun hv ↦ heq (Fin.ext (hv.trans hi₀_val.symm)); omega)
  have hC : (∀ i ∈ greedyColSetAux m isRook u α s m, isRook i = true ∧
        u i < α + s * ((greedyColSetAux m isRook u α s m).filter (i < ·)).card) ∧
      (∀ i : Fin m, i ∉ greedyColSetAux m isRook u α s m →
        α + s * ((greedyColSetAux m isRook u α s m).filter (i < ·)).card ≤ u i) := by
    obtain ⟨_, hspec⟩ := hstep m le_rfl
    exact ⟨fun i hi ↦ (hspec i (by omega)).1 hi, fun i hi ↦ (hspec i (by omega)).2 hi⟩
  refine ⟨greedyColSetAux m isRook u α s m, hC, fun C' hC' ↦ ?_⟩
  set C := greedyColSetAux m isRook u α s m
  by_contra hne
  let D := Finset.univ.filter fun i : Fin m ↦ ¬ (i ∈ C' ↔ i ∈ C)
  have hD : D.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ hne (Finset.ext fun i ↦ by
    by_contra hiff
    exact Finset.notMem_empty i (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiff⟩))
  let imax := D.max' hD
  have himax : ¬ (imax ∈ C' ↔ imax ∈ C) := (Finset.mem_filter.mp (Finset.max'_mem D hD)).2
  have hcard : (C'.filter (imax < ·)).card = (C.filter (imax < ·)).card := by
    refine congrArg Finset.card (Finset.ext fun j ↦ ?_); simp only [Finset.mem_filter]
    refine ⟨fun ⟨hj, hlt⟩ ↦ ⟨?_, hlt⟩, fun ⟨hj, hlt⟩ ↦ ⟨?_, hlt⟩⟩
    · by_contra hjC
      exact absurd (Finset.le_max' D j (Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, fun h ↦ hjC (h.mp hj)⟩)) (not_le_of_gt hlt)
    · by_contra hjC'
      exact absurd (Finset.le_max' D j (Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, fun h ↦ hjC' (h.mpr hj)⟩)) (not_le_of_gt hlt)
  by_cases hm1 : imax ∈ C'
  · have hm2 : imax ∉ C := fun hm2 ↦ himax ⟨fun _ ↦ hm2, fun _ ↦ hm1⟩
    have h1 := (hC'.1 imax hm1).2; have h2 := hC.2 imax hm2; rw [hcard] at h1; omega
  · have hm2 : imax ∈ C := by
      by_contra hm2; exact himax ⟨fun h ↦ absurd h hm1, fun h ↦ absurd h hm2⟩
    have h1 := hC'.2 imax hm1; have h2 := (hC.1 imax hm2).2; rw [hcard] at h1; omega

private lemma card_filter_lt_fin {m : ℕ} (i : Fin m) :
    (Finset.univ.filter (i < ·)).card = m - 1 - i.val := by
  have hbij : (Finset.univ.filter (i < ·)).map ⟨Fin.val, Fin.val_injective⟩ =
      Finset.Ico (i.val + 1) m := by
    ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Finset.mem_Ico]
    exact ⟨by rintro ⟨j, hj, rfl⟩; exact ⟨hj, j.isLt⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨x, h2⟩, h1, rfl⟩⟩
  rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hbij, Nat.card_Ico]; omega

/-- Predicate characterizing the unique column subset `C ⊆ Fin (n - 1)` of a row-creation
placement `φ` on `staircaseBoard n`: every `i ∈ C` contains a rook among its first `1 + s * t`
uncanceled subcells, and every `i ∉ C` has at least `1 + s * t` uncanceled subcells not containing
a rook, where `t` is the number of columns in `C` strictly to the right of `i`. -/
def IsStaircaseColDecomp {n s : ℕ}
    (φ : RowCreationPlacement (staircaseBoard n) s) (C : Finset (Fin (n - 1))) : Prop :=
  (∀ i ∈ C, (φ.rowChoice ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩).isSome ∧
    uncanceledSubcells φ ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ <
      1 + s * (C.filter (i < ·)).card) ∧
  (∀ i : Fin (n - 1), i ∉ C →
    1 + s * (C.filter (i < ·)).card ≤
      uncanceledSubcells φ ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩)

/-- Unfolding of `IsStaircaseColDecomp`. -/
theorem isStaircaseColDecomp_def {n s : ℕ}
    (φ : RowCreationPlacement (staircaseBoard n) s) (C : Finset (Fin (n - 1))) :
    IsStaircaseColDecomp φ C =
      ((∀ i ∈ C, (φ.rowChoice ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩).isSome ∧
        uncanceledSubcells φ ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ <
          1 + s * (C.filter (i < ·)).card) ∧
      (∀ i : Fin (n - 1), i ∉ C →
        1 + s * (C.filter (i < ·)).card ≤
          uncanceledSubcells φ ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩)) := by
  rfl

/-- Logical characterization of `IsStaircaseColDecomp`. -/
@[simp, grind =]
theorem isStaircaseColDecomp_iff {n s : ℕ}
    (φ : RowCreationPlacement (staircaseBoard n) s) (C : Finset (Fin (n - 1))) :
    IsStaircaseColDecomp φ C ↔
      (∀ i ∈ C, (φ.rowChoice ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩).isSome ∧
        uncanceledSubcells φ ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ <
          1 + s * (C.filter (i < ·)).card) ∧
      (∀ i : Fin (n - 1), i ∉ C →
        1 + s * (C.filter (i < ·)).card ≤
          uncanceledSubcells φ ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩) := by
  rfl

/-- Existence and uniqueness of the column decomposition subset `C ⊆ Fin (n - 1)` for any
row-creation placement `φ` on `staircaseBoard n` and any parameter `s : ℕ`. -/
theorem existsUnique_staircaseColDecomp {n s : ℕ}
    (φ : RowCreationPlacement (staircaseBoard n) s) :
    ∃! C : Finset (Fin (n - 1)), IsStaircaseColDecomp φ C := by
  refine existsUnique_greedyColSet
    (fun i : Fin (n - 1) ↦
      (φ.rowChoice ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩).isSome)
    (fun i : Fin (n - 1) ↦
      uncanceledSubcells φ ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩) 1 s ?_
  intro i hnone t ht
  let c : Fin (staircaseBoard n).numCols := ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩
  have hcS : c ∉ (placementSubcellEquiv (staircaseBoard n) s φ).1.1 := fun hc ↦ by
    have hs := (Finset.mem_filter.mp hc).2; rw [hnone] at hs; exact Bool.false_ne_true hs
  rw [uncanceledSubcells_of_notMem_placementSubcellEquiv φ hcS, staircaseBoard_colHeight]
  set S := (placementSubcellEquiv (staircaseBoard n) s φ).1.1
  have hR_eq : (S.filter (c < ·)).card =
      (Finset.univ.filter fun j : Fin (n - 1) ↦ i < j ∧
        (φ.rowChoice ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le n 1)⟩).isSome = true).card :=
    Finset.card_bij
      (fun c' hc' ↦ (⟨c'.val, by
        have hpos : 0 < n - 1 - c'.val :=
          (placementSubcellEquiv (staircaseBoard n) s φ).1.2 c' (Finset.mem_filter.mp hc').1
        omega⟩ : Fin (n - 1)))
      (fun c' hc' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc').2,
        (Finset.mem_filter.mp (Finset.mem_filter.mp hc').1).2⟩)
      (fun _ _ _ _ h12 ↦ Fin.ext (Fin.mk.inj h12))
      (fun j hj ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le n 1)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hj).2.2⟩, (Finset.mem_filter.mp hj).2.1⟩, by ext; rfl⟩)
  have hR_le : (S.filter (c < ·)).card ≤ (n - 1) - 1 - i.val := by
    rw [hR_eq, ← card_filter_lt_fin i]
    exact Finset.card_le_card fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.1⟩
  have hmul : s * t ≤ (S.filter (c < ·)).card * s := by
    rw [mul_comm]; exact Nat.mul_le_mul_right s (ht.trans (le_of_eq hR_eq.symm))
  have hi_lt : i.val < n - 1 := i.isLt; have hc_val : c.val = i.val := rfl; omega

/-- The unique staircase column decomposition subset `C_φ ⊆ Fin (n - 1)` of a row-creation
placement `φ` on `staircaseBoard n`. -/
noncomputable def staircaseColDecomp {n s : ℕ}
    (φ : RowCreationPlacement (staircaseBoard n) s) : Finset (Fin (n - 1)) :=
  (existsUnique_staircaseColDecomp φ).choose

/-- `staircaseColDecomp φ` satisfies `IsStaircaseColDecomp φ`. -/
theorem staircaseColDecomp_spec {n s : ℕ}
    (φ : RowCreationPlacement (staircaseBoard n) s) :
    IsStaircaseColDecomp φ (staircaseColDecomp φ) :=
  (existsUnique_staircaseColDecomp φ).choose_spec.1

/-- Uniqueness characterization of `staircaseColDecomp φ`. -/
theorem staircaseColDecomp_eq_iff {n s : ℕ}
    (φ : RowCreationPlacement (staircaseBoard n) s) (C : Finset (Fin (n - 1))) :
    staircaseColDecomp φ = C ↔ IsStaircaseColDecomp φ C :=
  ⟨fun h ↦ h ▸ staircaseColDecomp_spec φ,
    fun h ↦ ((existsUnique_staircaseColDecomp φ).choose_spec.2 C h).symm⟩

/-- Predicate characterizing the unique column subset `C ⊆ Fin n` of a row-creation placement `φ`
on `shiftedStaircaseBoard n α`: every `i ∈ C` contains a rook among its first `α + s * t`
uncanceled subcells, and every `i ∉ C` has at least `α + s * t` uncanceled subcells not containing
a rook, where `t` is the number of columns in `C` strictly to the right of `i`. -/
def IsShiftedStaircaseColDecomp {n α s : ℕ}
    (φ : RowCreationPlacement (shiftedStaircaseBoard n α) s) (C : Finset (Fin n)) : Prop :=
  (∀ i ∈ C, (φ.rowChoice ⟨i.val, i.isLt⟩).isSome ∧
    uncanceledSubcells φ ⟨i.val, i.isLt⟩ < α + s * (C.filter (i < ·)).card) ∧
  (∀ i : Fin n, i ∉ C →
    α + s * (C.filter (i < ·)).card ≤ uncanceledSubcells φ ⟨i.val, i.isLt⟩)

/-- Unfolding of `IsShiftedStaircaseColDecomp`. -/
theorem isShiftedStaircaseColDecomp_def {n α s : ℕ}
    (φ : RowCreationPlacement (shiftedStaircaseBoard n α) s) (C : Finset (Fin n)) :
    IsShiftedStaircaseColDecomp φ C =
      ((∀ i ∈ C, (φ.rowChoice ⟨i.val, i.isLt⟩).isSome ∧
        uncanceledSubcells φ ⟨i.val, i.isLt⟩ < α + s * (C.filter (i < ·)).card) ∧
      (∀ i : Fin n, i ∉ C →
        α + s * (C.filter (i < ·)).card ≤ uncanceledSubcells φ ⟨i.val, i.isLt⟩)) := by
  rfl

/-- Logical characterization of `IsShiftedStaircaseColDecomp`. -/
@[simp, grind =]
theorem isShiftedStaircaseColDecomp_iff {n α s : ℕ}
    (φ : RowCreationPlacement (shiftedStaircaseBoard n α) s) (C : Finset (Fin n)) :
    IsShiftedStaircaseColDecomp φ C ↔
      (∀ i ∈ C, (φ.rowChoice ⟨i.val, i.isLt⟩).isSome ∧
        uncanceledSubcells φ ⟨i.val, i.isLt⟩ < α + s * (C.filter (i < ·)).card) ∧
      (∀ i : Fin n, i ∉ C →
        α + s * (C.filter (i < ·)).card ≤ uncanceledSubcells φ ⟨i.val, i.isLt⟩) := by
  rfl

/-- Existence and uniqueness of the shifted-staircase column decomposition subset `C ⊆ Fin n` for
any row-creation placement `φ` on `shiftedStaircaseBoard n α` and all `n α s : ℕ`. -/
theorem existsUnique_shiftedStaircaseColDecomp {n α s : ℕ}
    (φ : RowCreationPlacement (shiftedStaircaseBoard n α) s) :
    ∃! C : Finset (Fin n), IsShiftedStaircaseColDecomp φ C := by
  refine existsUnique_greedyColSet
    (fun i : Fin n ↦ (φ.rowChoice ⟨i.val, i.isLt⟩).isSome)
    (fun i : Fin n ↦ uncanceledSubcells φ ⟨i.val, i.isLt⟩) α s ?_
  intro i hnone t ht
  let c : Fin (shiftedStaircaseBoard n α).numCols := ⟨i.val, i.isLt⟩
  have hcS : c ∉ (placementSubcellEquiv (shiftedStaircaseBoard n α) s φ).1.1 := fun hc ↦ by
    have hs := (Finset.mem_filter.mp hc).2; rw [hnone] at hs; exact Bool.false_ne_true hs
  rw [uncanceledSubcells_of_notMem_placementSubcellEquiv φ hcS, shiftedStaircaseBoard_colHeight]
  set S := (placementSubcellEquiv (shiftedStaircaseBoard n α) s φ).1.1
  have hR_eq : (S.filter (c < ·)).card =
      (Finset.univ.filter fun j : Fin n ↦
        i < j ∧ (φ.rowChoice ⟨j.val, j.isLt⟩).isSome = true).card :=
    Finset.card_bij (fun c' _ ↦ (⟨c'.val, c'.isLt⟩ : Fin n))
      (fun c' hc' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc').2,
        (Finset.mem_filter.mp (Finset.mem_filter.mp hc').1).2⟩)
      (fun _ _ _ _ h12 ↦ Fin.ext (Fin.mk.inj h12))
      (fun j hj ↦ ⟨⟨j.val, j.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩, (Finset.mem_filter.mp hj).2.1⟩,
        by ext; rfl⟩)
  have hR_le : (S.filter (c < ·)).card ≤ n - 1 - i.val := by
    rw [hR_eq, ← card_filter_lt_fin i]
    exact Finset.card_le_card fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.1⟩
  have hmul : s * t ≤ (S.filter (c < ·)).card * s := by
    rw [mul_comm]; exact Nat.mul_le_mul_right s (ht.trans (le_of_eq hR_eq.symm))
  have hc_val : c.val = i.val := rfl; omega

/-- The unique shifted-staircase column decomposition subset `C_φ ⊆ Fin n` of a row-creation
placement `φ` on `shiftedStaircaseBoard n α`. -/
noncomputable def shiftedStaircaseColDecomp {n α s : ℕ}
    (φ : RowCreationPlacement (shiftedStaircaseBoard n α) s) : Finset (Fin n) :=
  (existsUnique_shiftedStaircaseColDecomp φ).choose

/-- `shiftedStaircaseColDecomp φ` satisfies `IsShiftedStaircaseColDecomp φ`. -/
theorem shiftedStaircaseColDecomp_spec {n α s : ℕ}
    (φ : RowCreationPlacement (shiftedStaircaseBoard n α) s) :
    IsShiftedStaircaseColDecomp φ (shiftedStaircaseColDecomp φ) :=
  (existsUnique_shiftedStaircaseColDecomp φ).choose_spec.1

/-- Uniqueness characterization of `shiftedStaircaseColDecomp φ`. -/
theorem shiftedStaircaseColDecomp_eq_iff {n α s : ℕ}
    (φ : RowCreationPlacement (shiftedStaircaseBoard n α) s) (C : Finset (Fin n)) :
    shiftedStaircaseColDecomp φ = C ↔ IsShiftedStaircaseColDecomp φ C :=
  ⟨fun h ↦ h ▸ shiftedStaircaseColDecomp_spec φ,
    fun h ↦ ((existsUnique_shiftedStaircaseColDecomp φ).choose_spec.2 C h).symm⟩

/-- The 4-column subset `{0, 4, 6, 7} ⊆ Fin 8` of positive-height columns on `staircaseBoard 9`
with `r = 4` non-selected positive-height columns `{1, 2, 3, 5}`. -/
def figure2Cols : Finset (Fin 8) := {0, 4, 6, 7}

private def figure2RookSet : Finset (Fin (staircaseBoard 9).numCols) :=
  {⟨0, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}

private lemma figure2_colHeight_ge :
    ∀ c ∈ figure2RookSet,
      1 + (figure2RookSet.filter (c < ·)).card ≤ (staircaseBoard 9).colHeight c := by
  decide

private def figure2SubcellData (s : ℕ) :
    Σ S : {S : Finset (Fin (staircaseBoard 9).numCols) //
        ∀ c ∈ S, 0 < (staircaseBoard 9).colHeight c},
      ∀ c : S.1, Fin ((staircaseBoard 9).colHeight c.1 +
        (S.1.filter (c.1 < ·)).card * s - (S.1.filter (c.1 < ·)).card) :=
  ⟨⟨figure2RookSet, by decide⟩, fun ⟨c, hc⟩ ↦ ⟨0, by
    have h1 := figure2_colHeight_ge c hc
    dsimp only; omega⟩⟩

/-- Concrete row-creation rook placement on `staircaseBoard 9` for any parameter `s : ℕ`, placing
rooks in the initial subcell (`u = 0`) of columns `{0, 4, 6, 7}` and leaving `{1, 2, 3, 5, 8}`
empty. -/
noncomputable def figure2Placement (s : ℕ) : RowCreationPlacement (staircaseBoard 9) s :=
  (placementSubcellEquiv (staircaseBoard 9) s).symm (figure2SubcellData s)

/-- Concrete 9-column staircase decomposition witness: `figure2Cols` has `4` columns (`r = 4`),
`figure2Placement s` places `4` rooks with
`staircaseColDecomp (figure2Placement s) = figure2Cols`,
and its weight factors into the `λ_C` contribution `h ^ 4 * q ^ (4 + 11 * s)` (from `4` bottom
cells and `4 + 4 + 3 + 0 = 11` row-created `s`-blocks) times the empty `staircaseBoard 4` weight
`q ^ 6`. -/
theorem figure2_witness {R : Type*} [CommRing R] (s : ℕ) (h q : R) :
    figure2Cols.card = 4 ∧
    (figure2Placement s).numRooks = 4 ∧
    staircaseColDecomp (figure2Placement s) = figure2Cols ∧
    (figure2Placement s).weight h q = (h ^ 4 * q ^ (4 + 11 * s)) * q ^ 6 := by
  have hle_all : ∀ c : Fin (staircaseBoard 9).numCols, c ∉ figure2RookSet →
      (figure2RookSet.filter (c < ·)).card ≤ (staircaseBoard 9).colHeight c := by decide
  have hmem_col : ∀ i : Fin 8, i ∈ figure2Cols →
      (⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le 9 1)⟩ :
        Fin (staircaseBoard 9).numCols) ∈ figure2RookSet := by decide
  have hnot_col : ∀ i : Fin 8, i ∉ figure2Cols →
      (⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le 9 1)⟩ :
        Fin (staircaseBoard 9).numCols) ∉ figure2RookSet ∧
      (figure2Cols.filter (i < ·)).card =
        (figure2RookSet.filter
          ((⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le 9 1)⟩ :
            Fin (staircaseBoard 9).numCols) < ·)).card ∧
      1 ≤ (staircaseBoard 9).colHeight ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le 9 1)⟩ -
        (figure2RookSet.filter
          ((⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le 9 1)⟩ :
            Fin (staircaseBoard 9).numCols) < ·)).card := by decide
  set φ := figure2Placement s
  have happ := Equiv.apply_symm_apply (placementSubcellEquiv (staircaseBoard 9) s)
    (figure2SubcellData s)
  have hS : (placementSubcellEquiv (staircaseBoard 9) s φ).1.1 = figure2RookSet :=
    congrArg (fun x ↦ x.1.1) happ
  have hnum : φ.numRooks = 4 := by rw [← card_placementSubcellEquiv_fst φ, hS]; decide
  have hu : ∀ c : Fin (staircaseBoard 9).numCols, uncanceledSubcells φ c =
      if c ∈ figure2RookSet then 0
      else ((staircaseBoard 9).colHeight c - (figure2RookSet.filter (c < ·)).card) +
        (figure2RookSet.filter (c < ·)).card * s := fun c ↦ by
    split_ifs with hc
    · have hc' : c ∈ (placementSubcellEquiv (staircaseBoard 9) s φ).1.1 := hS ▸ hc
      rw [← placementSubcellEquiv_snd_val φ ⟨c, hc'⟩]
      exact subcellData_val_eq (placementSubcellEquiv (staircaseBoard 9) s φ)
        (figure2SubcellData s) happ c hc'
    · have hc' : c ∉ (placementSubcellEquiv (staircaseBoard 9) s φ).1.1 := by rwa [hS]
      rw [uncanceledSubcells_of_notMem_placementSubcellEquiv φ hc', hS]
      have := hle_all c hc; omega
  have hisSome : ∀ c : Fin (staircaseBoard 9).numCols,
      (φ.rowChoice c).isSome = true ↔ c ∈ figure2RookSet := fun c ↦ by
    have hm := Finset.ext_iff.mp ((placementSubcellEquiv_fst φ).symm.trans hS) c
    rwa [Finset.mem_filter, and_iff_right (Finset.mem_univ c)] at hm
  refine ⟨by decide, hnum, ?_, ?_⟩
  · rw [staircaseColDecomp_eq_iff, isStaircaseColDecomp_iff]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have hc := hmem_col i hi
      exact ⟨(hisSome _).mpr hc, by rw [hu _, ite_eq_left_iff.mpr fun h ↦ absurd hc h]; omega⟩
    · obtain ⟨hc, h1, h2⟩ := hnot_col i hi
      rw [hu _, ite_eq_right_iff.mpr fun h ↦ absurd h hc, h1, mul_comm s]; omega
  · rw [weight_eq_pow_numRooks_mul_prod φ h q, hnum, Finset.prod_pow_eq_pow_sum]
    have hsplit : ∀ c : Fin (staircaseBoard 9).numCols, uncanceledSubcells φ c =
        (if c ∈ figure2RookSet then 0
          else (staircaseBoard 9).colHeight c - (figure2RookSet.filter (c < ·)).card) +
        (if c ∈ figure2RookSet then 0 else (figure2RookSet.filter (c < ·)).card) * s := fun c ↦ by
      rw [hu c]; split_ifs <;> omega
    have h10 : (∑ c : Fin (staircaseBoard 9).numCols, if c ∈ figure2RookSet then 0
        else (staircaseBoard 9).colHeight c - (figure2RookSet.filter (c < ·)).card) = 10 := by
      decide
    have h11 : (∑ c : Fin (staircaseBoard 9).numCols, if c ∈ figure2RookSet then 0
        else (figure2RookSet.filter (c < ·)).card) = 11 := by decide
    rw [Finset.sum_congr rfl fun c _ ↦ hsplit c, Finset.sum_add_distrib, ← Finset.sum_mul,
      h10, h11, show 10 + 11 * s = (4 + 11 * s) + 6 by omega, pow_add]
    ring

end ColumnDecompositions

end Papers.arxiv_1407_3343

end
