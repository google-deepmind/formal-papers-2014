module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandar Perisic, "Range Algebra for Safe
   Array Splits", arXiv:1402.4843, https://arxiv.org/abs/1402.4843. Original paper copyright (c)
   2014 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Rat.Defs

import Mathlib.Data.Int.DivMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Range Algebra and Bound Rules

This module formalizes the foundational range algebra and integer division conventions from
Aleksandar Perisic, *"Range Algebra for Safe Array Splits"* (`arXiv:1402.4843`, staged source
`paper.md`: *"Exercise: ±1 bug and center of an array problem"*), section "List of the common
rules".

## Main definitions

- `BoundKind`: inclusive (`≤`) vs. exclusive (`<`) endpoint comparator.
- `DivMode` and `div2`: floor (`Int.ediv`, rounding toward `-∞`) vs. truncated (`Int.tdiv`,
  rounding toward `0`) integer division by `2`.
- `IntRange`: integer interval with explicit left/right `BoundKind`, realized on Mathlib's
  canonical `Finset ℤ` intervals (`Finset.Icc`, `Finset.Ico`, `Finset.Ioc`, `Finset.Ioo`).
- `IntRange.toCanonical`: canonicalization to half-open `[u, w)` form.

## Main results

- Exact cardinality formula `IntRange.card_toFinset` / `IntRange.card_toFinset_of_nonneg` unifying
  all four comparator pairs via the `+1/2` / `-1/2` mnemonic penalty
  (`IntRange.adjustment_eq_half_sum`).
- Promotion and reduction rules (`IntRange.promote_right_co`, `IntRange.reduce_left_co`)
  and canonical equivalence (`IntRange.toFinset_toCanonical`).
- All ten common array-length rules, prefix/suffix exclusions, and `k`-element neighborhood rules
  around a position `p`.
- Concrete pitfall analysis (`naive_closed_half_neg_one`, `naive_closed_half_zero`,
  `naive_strict_pair_omits_midpoint`, `naive_table_counts`) of naive `n / 2` ranges under both
  `DivMode.floor` and `DivMode.trunc`.
-/

public section

namespace Papers.arxiv_1402_4843

/-- Whether an integer range endpoint comparator is inclusive (`≤`) or exclusive (`<`). -/
inductive BoundKind where
  /-- Inclusive bound (`≤`). -/
  | inclusive
  /-- Exclusive bound (`<`). -/
  | exclusive
  deriving DecidableEq, Repr

/-- Signed half-integer mnemonic weight of a comparator (`+1/2` for `≤`, `-1/2` for `<`),
matching the paper's mnemonic rule in "List of the common rules". -/
@[expose] def BoundKind.weight : BoundKind → ℚ
  | .inclusive => 1 / 2
  | .exclusive => -(1 / 2)

/-- Integer division rounding semantics for halving: floor division toward `-∞` (Python `//`,
Lean `Int.ediv` / `Int.fdiv`) vs. truncated division toward `0` (C99/C++11 `/`, Lean `Int.tdiv`). -/
inductive DivMode where
  /-- Floor division toward `-∞` (`Int.ediv`, equal to `Int.fdiv` for positive divisors). -/
  | floor
  /-- Truncated division toward `0` (`Int.tdiv`). -/
  | trunc
  deriving DecidableEq, Repr

/-- Integer division by `2` under the selected rounding mode. -/
@[expose] def div2 : DivMode → ℤ → ℤ
  | .floor, x => x / 2
  | .trunc, x => x.tdiv 2

/-- Floor division by `2` evaluates to `x / 2` (`Int.ediv`). -/
@[simp] theorem div2_floor (x : ℤ) : div2 .floor x = x / 2 := by rfl

/-- Truncated division by `2` evaluates to `x.tdiv 2`. -/
@[simp] theorem div2_trunc (x : ℤ) : div2 .trunc x = x.tdiv 2 := by rfl

/-- For nonnegative integers, floor division and truncated division by `2` coincide. -/
theorem div2_floor_eq_div2_trunc_of_nonneg {x : ℤ} (hx : 0 ≤ x) :
    div2 .floor x = div2 .trunc x := by
  simp only [div2]
  exact (Int.tdiv_eq_ediv_of_nonneg hx).symm

/-- Floor division by `2` equals `Int.fdiv · 2` for every integer. -/
theorem div2_floor_eq_fdiv (x : ℤ) : div2 .floor x = x.fdiv 2 := by
  simp only [div2]
  exact (Int.fdiv_eq_ediv_of_nonneg x (by omega)).symm

/-- Explicit values of `div2` at `-1`, highlighting the divergence between floor (`-1`) and
truncated (`0`) division. -/
theorem div2_neg_one : div2 .floor (-1) = -1 ∧ div2 .trunc (-1) = 0 := by
  decide

/-- An integer index range with explicit left and right bounds and comparator kinds. -/
@[ext] structure IntRange where
  /-- Left endpoint value `u`. -/
  leftBound : ℤ
  /-- Right endpoint value `w`. -/
  rightBound : ℤ
  /-- Left comparator (`u ≤ i` vs. `u < i`). -/
  leftKind : BoundKind
  /-- Right comparator (`i ≤ w` vs. `i < w`). -/
  rightKind : BoundKind
  deriving DecidableEq, Repr

/-- Construct the closed range `u ≤ i ≤ w`. -/
@[expose] def IntRange.cc (u w : ℤ) : IntRange := ⟨u, w, .inclusive, .inclusive⟩

/-- Construct the half-open range `u ≤ i < w`. -/
@[expose] def IntRange.co (u w : ℤ) : IntRange := ⟨u, w, .inclusive, .exclusive⟩

/-- Construct the half-open range `u < i ≤ w`. -/
@[expose] def IntRange.oc (u w : ℤ) : IntRange := ⟨u, w, .exclusive, .inclusive⟩

/-- Construct the open range `u < i < w`. -/
@[expose] def IntRange.oo (u w : ℤ) : IntRange := ⟨u, w, .exclusive, .exclusive⟩

/-- Realize an `IntRange` as a canonical Mathlib `Finset ℤ` interval. -/
def IntRange.toFinset (r : IntRange) : Finset ℤ :=
  match r.leftKind, r.rightKind with
  | .inclusive, .inclusive => Finset.Icc r.leftBound r.rightBound
  | .inclusive, .exclusive => Finset.Ico r.leftBound r.rightBound
  | .exclusive, .inclusive => Finset.Ioc r.leftBound r.rightBound
  | .exclusive, .exclusive => Finset.Ioo r.leftBound r.rightBound

/-- Realization of `IntRange.cc u w` as `Finset.Icc u w`. -/
@[simp] theorem IntRange.toFinset_cc (u w : ℤ) : (IntRange.cc u w).toFinset = Finset.Icc u w := by
  rfl

/-- Realization of `IntRange.co u w` as `Finset.Ico u w`. -/
@[simp] theorem IntRange.toFinset_co (u w : ℤ) : (IntRange.co u w).toFinset = Finset.Ico u w := by
  rfl

/-- Realization of `IntRange.oc u w` as `Finset.Ioc u w`. -/
@[simp] theorem IntRange.toFinset_oc (u w : ℤ) : (IntRange.oc u w).toFinset = Finset.Ioc u w := by
  rfl

/-- Realization of `IntRange.oo u w` as `Finset.Ioo u w`. -/
@[simp] theorem IntRange.toFinset_oo (u w : ℤ) : (IntRange.oo u w).toFinset = Finset.Ioo u w := by
  rfl

/-- Membership characterization for `IntRange.toFinset`. -/
theorem IntRange.mem_toFinset_iff (r : IntRange) (i : ℤ) :
    i ∈ r.toFinset ↔
      (match r.leftKind with | .inclusive => r.leftBound ≤ i | .exclusive => r.leftBound < i) ∧
      (match r.rightKind with | .inclusive => i ≤ r.rightBound | .exclusive => i < r.rightBound) :=
  by
  rcases r with ⟨u, w, lk, rk⟩
  cases lk <;> cases rk <;> simp [IntRange.toFinset]

/-- Integer adjustment to `w - u` determined by the comparator pair (`+1`, `0`, `0`, `-1`),
matching the summary table in "List of the common rules". -/
@[expose] def IntRange.adjustment (r : IntRange) : ℤ :=
  match r.leftKind, r.rightKind with
  | .inclusive, .inclusive => 1
  | .inclusive, .exclusive => 0
  | .exclusive, .inclusive => 0
  | .exclusive, .exclusive => -1

/-- The integer adjustment equals the sum of the `+1/2` / `-1/2` mnemonic weights of the left
and right comparators. -/
theorem IntRange.adjustment_eq_half_sum (r : IntRange) :
    (r.adjustment : ℚ) = r.leftKind.weight + r.rightKind.weight := by
  rcases r with ⟨u, w, lk, rk⟩
  cases lk <;> cases rk <;> norm_num [IntRange.adjustment, BoundKind.weight]

/-- Convert any `IntRange` to canonical half-open form `u' ≤ i < w'`. -/
@[expose] def IntRange.toCanonical (r : IntRange) : IntRange :=
  let u' := match r.leftKind with | .inclusive => r.leftBound | .exclusive => r.leftBound + 1
  let w' := match r.rightKind with | .inclusive => r.rightBound + 1 | .exclusive => r.rightBound
  IntRange.co u' w'

/-- Canonical half-open conversion preserves the exact set of integer indices. -/
theorem IntRange.toFinset_toCanonical (r : IntRange) :
    r.toCanonical.toFinset = r.toFinset := by
  ext i
  rw [IntRange.mem_toFinset_iff, IntRange.mem_toFinset_iff]
  rcases r with ⟨u, w, lk, rk⟩
  cases lk <;> cases rk <;> dsimp [IntRange.toCanonical, IntRange.co] <;> omega

/-- General cardinality formula for any `IntRange`: `(w - u + adjustment).toNat`. -/
theorem IntRange.card_toFinset (r : IntRange) :
    r.toFinset.card = (r.rightBound - r.leftBound + r.adjustment).toNat := by
  rcases r with ⟨u, w, lk, rk⟩
  cases lk <;> cases rk <;>
    simp only [IntRange.toFinset, IntRange.adjustment, Int.card_Icc, Int.card_Ico, Int.card_Ioc,
      Int.card_Ioo] <;>
    congr 1 <;> ring

/-- Exact integer cardinality formula `w - u + adjustment` whenever `0 ≤ w - u + adjustment`. -/
theorem IntRange.card_toFinset_of_nonneg (r : IntRange)
    (h : 0 ≤ r.rightBound - r.leftBound + r.adjustment) :
    (r.toFinset.card : ℤ) = r.rightBound - r.leftBound + r.adjustment := by
  rw [IntRange.card_toFinset r, Int.toNat_of_nonneg h]

/-- Left reduction: switching left `≤` to `<` removes the left endpoint `u` from `u ≤ i < w`. -/
theorem IntRange.reduce_left_co (u w : ℤ) :
    (IntRange.oo u w).toFinset = (IntRange.co u w).toFinset.erase u := by
  ext i
  simp only [toFinset_oo, toFinset_co, Finset.mem_Ioo, Finset.mem_erase, Finset.mem_Ico]
  omega

/-- Left reduction reduces cardinality by `1` whenever `u < w`. -/
theorem IntRange.card_reduce_left_co {u w : ℤ} (h : u < w) :
    ((IntRange.oo u w).toFinset.card : ℤ) = ((IntRange.co u w).toFinset.card : ℤ) - 1 := by
  rw [IntRange.card_toFinset_of_nonneg (IntRange.oo u w)
      (by dsimp [IntRange.oo, IntRange.adjustment]; omega),
    IntRange.card_toFinset_of_nonneg (IntRange.co u w)
      (by dsimp [IntRange.co, IntRange.adjustment]; omega)]
  dsimp [IntRange.oo, IntRange.co, IntRange.adjustment]
  ring

/-- Right promotion: switching right `<` to `≤` inserts `w` into `u ≤ i < w` (when `u ≤ w`). -/
theorem IntRange.promote_right_co {u w : ℤ} (h : u ≤ w) :
    (IntRange.cc u w).toFinset = insert w (IntRange.co u w).toFinset := by
  ext i
  simp only [toFinset_cc, toFinset_co, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
  omega

/-- Right promotion increases cardinality by `1` whenever `u ≤ w`. -/
theorem IntRange.card_promote_right_co {u w : ℤ} (h : u ≤ w) :
    ((IntRange.cc u w).toFinset.card : ℤ) = ((IntRange.co u w).toFinset.card : ℤ) + 1 := by
  rw [IntRange.card_toFinset_of_nonneg (IntRange.cc u w)
      (by dsimp [IntRange.cc, IntRange.adjustment]; omega),
    IntRange.card_toFinset_of_nonneg (IntRange.co u w)
      (by dsimp [IntRange.co, IntRange.adjustment]; omega)]
  dsimp [IntRange.cc, IntRange.co, IntRange.adjustment]
  ring

section CommonRules

/-! ### Common Array Length, Exclusion, and Neighborhood Rules

Formalizes the ten bulleted rules, prefix/suffix exclusion rules, `k`-element neighborhood rules,
and canonical conversion identities from "List of the common rules" (`paper.md`, lines 57–107). -/

/-- Rule 1: `b ≤ i ≤ e` has length `n = e - b + 1` (for `n ≥ 0`). -/
theorem card_closed_array {b e : ℤ} (h : b ≤ e + 1) :
    ((Finset.Icc b e).card : ℤ) = e - b + 1 := by
  rw [Int.card_Icc_of_le b e h]
  ring

/-- Rule 2: `b < i ≤ e` has length `n - 1` where `n = e - b + 1` (for `n ≥ 1`). -/
theorem card_leftOpen_array {b e : ℤ} (h : b ≤ e) :
    ((Finset.Ioc b e).card : ℤ) = (e - b + 1) - 1 := by
  rw [Int.card_Ioc_of_le b e h]
  ring

/-- Rule 3: `b ≤ i < e` has length `n - 1` where `n = e - b + 1` (for `n ≥ 1`). -/
theorem card_rightOpen_array {b e : ℤ} (h : b ≤ e) :
    ((Finset.Ico b e).card : ℤ) = (e - b + 1) - 1 := by
  rw [Int.card_Ico_of_le b e h]
  ring

/-- Rule 4: `b < i < e` has length `n - 2` where `n = e - b + 1` (for `n ≥ 2`). -/
theorem card_open_array {b e : ℤ} (h : b < e) :
    ((Finset.Ioo b e).card : ℤ) = (e - b + 1) - 2 := by
  rw [Int.card_Ioo_of_lt b e h]
  ring

/-- Rule 5: `b ≤ i < b + r` has length `r` (for `0 ≤ r`). -/
theorem card_prefix_co {b r : ℤ} (hr : 0 ≤ r) :
    ((Finset.Ico b (b + r)).card : ℤ) = r := by
  rw [Int.card_Ico_of_le b (b + r) (by omega)]
  ring

/-- Rule 6: `b ≤ i ≤ b + r` has length `r + 1` (for `0 ≤ r`), and lies within `[b, e]` iff
`r < e - b + 1`. -/
theorem card_prefix_cc {b r : ℤ} (hr : 0 ≤ r) :
    ((Finset.Icc b (b + r)).card : ℤ) = r + 1 := by
  rw [Int.card_Icc_of_le b (b + r) (by omega)]
  ring

/-- Containment guard for Rule 6: `b ≤ i ≤ b + r` is a subset of `b ≤ i ≤ e` (with `0 ≤ r`)
iff `r < e - b + 1`. -/
theorem prefix_cc_subset_iff {b e r : ℤ} (hr : 0 ≤ r) :
    Finset.Icc b (b + r) ⊆ Finset.Icc b e ↔ r < e - b + 1 := by
  constructor
  · intro hsub
    have hmem : b + r ∈ Finset.Icc b (b + r) := by
      simp only [Finset.mem_Icc]
      omega
    have he := Finset.mem_Icc.mp (hsub hmem)
    omega
  · intro hlt i hi
    simp only [Finset.mem_Icc] at hi ⊢
    omega

/-- Rule 7: `b + r ≤ i ≤ e` has length `n - r` where `n = e - b + 1` (for `r ≤ n`). -/
theorem card_suffix_cc {b e r : ℤ} (hr : r ≤ e - b + 1) :
    ((Finset.Icc (b + r) e).card : ℤ) = (e - b + 1) - r := by
  rw [Int.card_Icc_of_le (b + r) e (by omega)]
  ring

/-- Rule 8: `b + r < i ≤ e` has length `n - r - 1` where `n = e - b + 1` (for `r ≤ e - b`). -/
theorem card_suffix_oc {b e r : ℤ} (hr : r ≤ e - b) :
    ((Finset.Ioc (b + r) e).card : ℤ) = (e - b + 1) - r - 1 := by
  rw [Int.card_Ioc_of_le (b + r) e (by omega)]
  ring

/-- Rule 9: `b ≤ i ≤ e - r` has length `n - r` where `n = e - b + 1` (for `r ≤ n`). -/
theorem card_dropEnd_cc {b e r : ℤ} (hr : r ≤ e - b + 1) :
    ((Finset.Icc b (e - r)).card : ℤ) = (e - b + 1) - r := by
  rw [Int.card_Icc_of_le b (e - r) (by omega)]
  ring

/-- Rule 10: `b ≤ i < e - r` has length `n - r - 1` where `n = e - b + 1` (for `r ≤ e - b`). -/
theorem card_dropEnd_co {b e r : ℤ} (hr : r ≤ e - b) :
    ((Finset.Ico b (e - r)).card : ℤ) = (e - b + 1) - r - 1 := by
  rw [Int.card_Ico_of_le b (e - r) (by omega)]
  ring

/-- Excluding `g` elements from the start of `[b, b + n)` yields `[b + g, b + n)` of length
`n - g`. -/
theorem card_exclude_start {b n g : ℤ} (hgn : g ≤ n) :
    ((Finset.Ico (b + g) (b + n)).card : ℤ) = n - g := by
  rw [Int.card_Ico_of_le (b + g) (b + n) (by omega)]
  ring

/-- Excluding `h` elements from the end of `[b, b + n)` yields `[b, b + (n - h))` of length
`n - h`. -/
theorem card_exclude_end {b n h : ℤ} (hhn : h ≤ n) :
    ((Finset.Ico b (b + (n - h))).card : ℤ) = n - h := by
  rw [Int.card_Ico_of_le b (b + (n - h)) (by omega)]
  ring

/-- `k` elements strictly to the left of `p` (`p - k ≤ i < p`) have cardinality `k`. -/
theorem card_left_of_excl {p k : ℤ} (hk : 0 ≤ k) :
    ((Finset.Ico (p - k) p).card : ℤ) = k := by
  rw [Int.card_Ico_of_le (p - k) p (by omega)]
  ring

/-- `k` elements to the left of `p` including `p`: `p - k + 1 ≤ i < p + 1` equals `p - k < i ≤ p`
and has cardinality `k`. -/
theorem left_of_incl_eq_and_card {p k : ℤ} (hk : 0 ≤ k) :
    Finset.Ico (p - k + 1) (p + 1) = Finset.Ioc (p - k) p ∧
      ((Finset.Ioc (p - k) p).card : ℤ) = k := by
  constructor
  · ext i
    simp only [Finset.mem_Ico, Finset.mem_Ioc]
    omega
  · rw [Int.card_Ioc_of_le (p - k) p (by omega)]
    ring

/-- `k` elements to the right of `p` including `p` (`p ≤ i < p + k`) have cardinality `k`. -/
theorem card_right_of_incl {p k : ℤ} (hk : 0 ≤ k) :
    ((Finset.Ico p (p + k)).card : ℤ) = k := by
  rw [Int.card_Ico_of_le p (p + k) (by omega)]
  ring

/-- `k` elements strictly to the right of `p`: `p + 1 ≤ i < p + k + 1` equals `p < i ≤ p + k`
and has cardinality `k`. -/
theorem right_of_excl_eq_and_card {p k : ℤ} (hk : 0 ≤ k) :
    Finset.Ico (p + 1) (p + k + 1) = Finset.Ioc p (p + k) ∧
      ((Finset.Ioc p (p + k)).card : ℤ) = k := by
  constructor
  · ext i
    simp only [Finset.mem_Ico, Finset.mem_Ioc]
    omega
  · rw [Int.card_Ioc_of_le p (p + k) (by omega)]
    ring

/-- Canonical range conversions: `u ≤ i < w` equals `u ≤ i < u + (w - u)` and `u ≤ i ≤ w - 1`. -/
theorem Ico_conversions (u w : ℤ) :
    Finset.Ico u w = Finset.Ico u (u + (w - u)) ∧
      Finset.Ico u w = Finset.Icc u (w - 1) := by
  constructor
  · congr 1
    ring
  · ext i
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega

end CommonRules

section NaiveHalfPitfalls

/-! ### Pitfalls of Naive `n / 2` Division

Formalizes the tables and pitfall observations from `paper.md` lines 108–135. -/

/-- Pitfall 1: for `n = -1`, the closed range `0 ≤ i ≤ n / 2` has `0` elements under floor
division and `1` element (`{0}`) under truncated division. -/
theorem naive_closed_half_neg_one :
    (Finset.Icc 0 (div2 .floor (-1))).card = 0 ∧
      (Finset.Icc 0 (div2 .trunc (-1))).card = 1 := by
  decide

/-- Pitfall 2: for `n = 0` (empty array), `0 ≤ i ≤ n / 2` erroneously contains index `0`
under both division modes. -/
theorem naive_closed_half_zero (m : DivMode) :
    Finset.Icc 0 (div2 m 0) = {0} := by
  cases m <;> decide

/-- Pitfall 3: for every even `n ≥ 2` (and in fact every `n ≥ 1`), the pair `0 ≤ i < n / 2` and
`n / 2 < i < n` excludes index `n / 2`, so it cannot partition an even-length array without
dropping an element. -/
theorem naive_strict_pair_omits_midpoint {n : ℤ} (hn : 1 ≤ n) :
    n / 2 ∈ Finset.Ico 0 n ∧
      n / 2 ∉ Finset.Ico 0 (n / 2) ∪ Finset.Ioo (n / 2) n := by
  simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Ioo]
  omega

/-- Exact element counts of the four naive `n / 2` ranges for `n = 0, 1, 2, 3, 4`
(matching the table in `paper.md` lines 110–119). -/
theorem naive_table_counts :
    ([0, 1, 2, 3, 4] : List ℤ).map (fun n ↦ (Finset.Ico 0 (n / 2)).card) = [0, 0, 1, 1, 2] ∧
    ([0, 1, 2, 3, 4] : List ℤ).map (fun n ↦ (Finset.Icc 0 (n / 2)).card) = [1, 1, 2, 2, 3] ∧
    ([0, 1, 2, 3, 4] : List ℤ).map (fun n ↦ (Finset.Ioo (n / 2) n).card) = [0, 0, 0, 1, 1] ∧
    ([0, 1, 2, 3, 4] : List ℤ).map (fun n ↦ (Finset.Ico (n / 2) n).card) = [0, 1, 1, 2, 2] := by
  decide

end NaiveHalfPitfalls

end Papers.arxiv_1402_4843
