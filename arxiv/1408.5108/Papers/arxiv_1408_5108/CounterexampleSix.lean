module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Houston, "Tackling the Minimal
   Superpermutation Problem", arXiv:1408.5108, https://arxiv.org/abs/1408.5108v1. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1408_5108.RecursiveLift
public import Papers.arxiv_1408_5108.TspReduction

/-!
# Explicit Six-Symbol Counterexample and Disproof of the Ashlock–Tillotson Conjecture

Houston's explicit length-`872` superpermutation on six symbols, overlap-tightness, permutation
step-weight sum `866`, ATSP/STSP tour realizations, and iterated recursive lifting refuting the
Ashlock–Tillotson minimal-length conjecture for all `n ≥ 6` from Robin Houston, *Tackling the
Minimal Superpermutation Problem* (`arXiv:1408.5108v1`, `866.tex`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `houstonBlocks`, `houstonWord`, `houstonWord_oneIndexed_eq`: Houston's explicit length-`872` word
  on `Fin 6` together with its `1`-indexed `10`-digit block presentation over `{1, 2, 3, 4, 5, 6}`.
- `length_houstonWord`, `houstonWord_lt_ashlockTillotsonBound`, `isSuperpermutation_houstonWord`,
  `not_ashlockTillotsonConjecture_six`: superpermutation verification and disproof of the
  Ashlock–Tillotson conjecture at `n = 6` (`872 < 873`).
- `count_perm_houstonWord_eq_one`, `isOverlapTight_houstonWord`, `head_orderedPerms_houstonWord`,
  `length_orderedPerms_houstonWord`, `sum_overlapGap_orderedPerms_houstonWord`,
  `atspCycle_houstonWord`, `exists_atspCycle_six_weight_866`: unique occurrence of each of the `720`
  permutations, overlap-tightness, starting permutation `List.finRange 6`, adjacent step-weight
  sum `866`, and the weight-`866` ATSP circuit on `Equiv.Perm (Fin 6)`.
- `shortSuperpermAux`, `shortSuperperm`, `isSuperpermutation_shortSuperperm`,
  `isOverlapTight_shortSuperperm`, `length_shortSuperperm`,
  `exists_superpermutation_add_one_eq_ashlockTillotsonBound`,
  `exists_superpermutation_lt_ashlockTillotsonBound`, `not_ashlockTillotsonConjecture_of_six_le`:
  iterated recursive lifting constructing overlap-tight superpermutations of length
  `ashlockTillotsonBound n - 1` and refuting `AshlockTillotsonConjecture n` for all `6 ≤ n`.

## Source correspondence

- `866.tex` Abstract, L15 and Section 3 (`section:short`), L67–70: `houstonBlocks`, `houstonWord`,
  `houstonWord_oneIndexed_eq`, `length_houstonWord`, `houstonWord_lt_ashlockTillotsonBound`,
  `isSuperpermutation_houstonWord`, `not_ashlockTillotsonConjecture_six`.
- `866.tex` Section 2 (`section:tsp`), L48, L56: `isOverlapTight_houstonWord`,
  `head_orderedPerms_houstonWord`, `length_orderedPerms_houstonWord`,
  `sum_overlapGap_orderedPerms_houstonWord`.
- `866.tex` Abstract, L15, Section 1 (`section:msp`), L39, and Section 3 (`section:short`), L68:
  `shortSuperpermAux`, `shortSuperperm`, `isSuperpermutation_shortSuperperm`,
  `isOverlapTight_shortSuperperm`, `length_shortSuperperm`,
  `exists_superpermutation_add_one_eq_ashlockTillotsonBound`,
  `exists_superpermutation_lt_ashlockTillotsonBound`, `not_ashlockTillotsonConjecture_of_six_le`.
-/

public section

namespace Papers.arxiv_1408_5108

open scoped List Nat

/-! ### 1. Houston's Explicit Length-872 Word on Six Symbols -/

/-- The `88` contiguous digit blocks (`87` blocks of `10` symbols followed by `[1, 2]`) of
Houston's length-`872` word on `Fin 6` (`0`-indexed symbols `0, …, 5` for `{1, …, 6}`). -/
@[expose] def houstonBlocks : List (List (Fin 6)) :=
  [[0, 1, 2, 3, 4, 5, 0, 1, 2, 3], [4, 0, 5, 1, 2, 3, 4, 0, 1, 5], [2, 3, 4, 0, 1, 2, 5, 3, 4, 0],
   [2, 1, 5, 3, 4, 0, 2, 5, 1, 3], [4, 0, 2, 5, 3, 1, 4, 0, 2, 5], [3, 4, 1, 0, 2, 5, 3, 4, 0, 1],
   [2, 3, 5, 4, 0, 1, 2, 3, 0, 4], [5, 1, 2, 3, 0, 4, 1, 5, 2, 3], [0, 4, 1, 2, 5, 3, 0, 4, 1, 2],
   [3, 5, 0, 4, 1, 2, 3, 0, 5, 4], [1, 2, 3, 0, 1, 4, 5, 2, 3, 0], [1, 4, 2, 5, 3, 0, 1, 4, 2, 3],
   [5, 0, 1, 4, 2, 3, 0, 5, 1, 4], [2, 3, 0, 1, 5, 4, 2, 3, 0, 1], [2, 4, 5, 3, 0, 1, 2, 4, 3, 5],
   [0, 1, 2, 4, 3, 0, 5, 1, 2, 4], [3, 0, 1, 5, 2, 4, 3, 0, 1, 2], [5, 4, 3, 0, 2, 1, 5, 4, 3, 2],
   [0, 1, 5, 3, 4, 2, 0, 5, 1, 3], [2, 4, 0, 5, 1, 3, 2, 0, 4, 5], [1, 3, 2, 0, 5, 4, 1, 3, 2, 0],
   [5, 1, 4, 3, 2, 0, 5, 1, 3, 4], [2, 0, 5, 3, 1, 4, 2, 0, 3, 5], [1, 4, 2, 0, 3, 1, 5, 4, 2, 0],
   [3, 1, 4, 5, 2, 0, 3, 1, 4, 2], [5, 0, 3, 1, 4, 2, 0, 5, 3, 4], [1, 2, 0, 3, 5, 4, 1, 2, 0, 3],
   [4, 5, 1, 2, 0, 3, 4, 1, 5, 2], [0, 3, 4, 1, 2, 5, 0, 3, 4, 1], [2, 0, 5, 3, 4, 2, 1, 0, 5, 3],
   [4, 2, 0, 1, 5, 3, 2, 4, 0, 1], [5, 3, 2, 0, 4, 1, 5, 3, 2, 0], [1, 4, 5, 3, 2, 1, 0, 4, 5, 3],
   [1, 2, 0, 4, 3, 5, 1, 2, 0, 4], [3, 1, 5, 2, 0, 4, 3, 1, 2, 5], [0, 4, 3, 1, 2, 0, 5, 4, 3, 1],
   [2, 0, 4, 5, 3, 1, 0, 2, 4, 5], [3, 1, 0, 4, 2, 5, 1, 3, 0, 4], [2, 5, 1, 0, 3, 4, 2, 5, 1, 0],
   [4, 3, 2, 5, 1, 0, 4, 2, 3, 5], [1, 0, 2, 4, 3, 5, 1, 0, 2, 3], [4, 5, 1, 0, 2, 3, 5, 4, 1, 0],
   [2, 3, 5, 1, 4, 0, 2, 3, 5, 1], [0, 4, 2, 5, 3, 1, 0, 4, 5, 2], [3, 1, 0, 5, 4, 2, 3, 1, 0, 5],
   [2, 4, 3, 1, 0, 5, 2, 3, 4, 1], [0, 5, 2, 3, 1, 4, 0, 5, 2, 3], [1, 0, 4, 5, 3, 2, 1, 4, 0, 5],
   [3, 2, 1, 4, 5, 0, 3, 2, 1, 4], [5, 3, 0, 2, 1, 4, 5, 3, 2, 0], [1, 5, 4, 3, 2, 1, 0, 5, 4, 3],
   [2, 1, 5, 0, 4, 2, 3, 1, 5, 0], [2, 4, 3, 1, 5, 0, 2, 3, 4, 1], [5, 0, 2, 3, 1, 4, 5, 0, 2, 3],
   [1, 5, 4, 0, 2, 3, 1, 5, 0, 4], [2, 1, 3, 5, 4, 0, 2, 1, 3, 5], [4, 2, 0, 1, 3, 5, 2, 4, 0, 1],
   [3, 5, 2, 0, 4, 1, 3, 5, 2, 0], [1, 4, 3, 5, 2, 1, 0, 4, 3, 5], [2, 1, 4, 0, 3, 5, 2, 1, 4, 3],
   [0, 5, 2, 1, 4, 3, 5, 0, 2, 1], [4, 3, 5, 2, 0, 1, 3, 4, 5, 2], [1, 0, 3, 4, 5, 2, 1, 3, 0, 4],
   [5, 2, 1, 3, 4, 0, 5, 2, 1, 3], [4, 5, 0, 2, 1, 3, 4, 5, 2, 0], [1, 3, 5, 4, 2, 1, 0, 3, 5, 4],
   [2, 1, 3, 0, 5, 4, 2, 1, 3, 5], [0, 4, 2, 1, 5, 3, 0, 4, 2, 1], [5, 0, 3, 4, 2, 1, 5, 0, 4, 3],
   [2, 1, 5, 4, 0, 3, 2, 5, 1, 4], [0, 3, 2, 5, 4, 1, 0, 3, 2, 4], [5, 1, 0, 3, 2, 4, 1, 5, 0, 3],
   [2, 4, 1, 0, 5, 3, 2, 4, 1, 0], [3, 5, 2, 4, 1, 0, 3, 2, 5, 4], [0, 1, 3, 2, 5, 0, 4, 1, 3, 2],
   [5, 0, 1, 4, 3, 2, 5, 0, 1, 3], [4, 2, 5, 0, 1, 3, 2, 4, 5, 0], [1, 3, 2, 5, 4, 0, 3, 1, 2, 4],
   [5, 0, 3, 1, 2, 4, 0, 5, 3, 1], [2, 4, 0, 3, 5, 1, 2, 4, 0, 3], [1, 5, 2, 4, 0, 3, 1, 2, 5, 4],
   [0, 3, 2, 1, 5, 4, 3, 0, 2, 5], [1, 4, 3, 0, 2, 5, 4, 1, 3, 0], [2, 4, 5, 1, 3, 0, 2, 4, 1, 5],
   [3, 0, 2, 4, 1, 3, 5, 0, 2, 4], [1, 3, 0, 5, 2, 4, 1, 3, 0, 2], [5, 4, 3, 1, 0, 2, 5, 4, 3, 0],
   [1, 2]]

/-- Houston's explicit word of length `872` on `Fin 6` (`0`-indexed symbols `0, …, 5` corresponding
to `{1, …, 6}`), exhibiting a six-symbol superpermutation strictly shorter than
`ashlockTillotsonBound 6 = 873`. -/
@[expose] def houstonWord : List (Fin 6) := houstonBlocks.flatten

theorem houstonWord_def : houstonWord = houstonBlocks.flatten := rfl

/-- Explicit `1`-indexed symbol sequence `houstonWord.map (·.val + 1)` over `{1, 2, 3, 4, 5, 6}`,
grouped into `10`-symbol blocks. -/
theorem houstonWord_oneIndexed_eq :
    houstonWord.map (·.val + 1) =
    [[1, 2, 3, 4, 5, 6, 1, 2, 3, 4], [5, 1, 6, 2, 3, 4, 5, 1, 2, 6],
     [3, 4, 5, 1, 2, 3, 6, 4, 5, 1], [3, 2, 6, 4, 5, 1, 3, 6, 2, 4],
     [5, 1, 3, 6, 4, 2, 5, 1, 3, 6], [4, 5, 2, 1, 3, 6, 4, 5, 1, 2],
     [3, 4, 6, 5, 1, 2, 3, 4, 1, 5], [6, 2, 3, 4, 1, 5, 2, 6, 3, 4],
     [1, 5, 2, 3, 6, 4, 1, 5, 2, 3], [4, 6, 1, 5, 2, 3, 4, 1, 6, 5],
     [2, 3, 4, 1, 2, 5, 6, 3, 4, 1], [2, 5, 3, 6, 4, 1, 2, 5, 3, 4],
     [6, 1, 2, 5, 3, 4, 1, 6, 2, 5], [3, 4, 1, 2, 6, 5, 3, 4, 1, 2],
     [3, 5, 6, 4, 1, 2, 3, 5, 4, 6], [1, 2, 3, 5, 4, 1, 6, 2, 3, 5],
     [4, 1, 2, 6, 3, 5, 4, 1, 2, 3], [6, 5, 4, 1, 3, 2, 6, 5, 4, 3],
     [1, 2, 6, 4, 5, 3, 1, 6, 2, 4], [3, 5, 1, 6, 2, 4, 3, 1, 5, 6],
     [2, 4, 3, 1, 6, 5, 2, 4, 3, 1], [6, 2, 5, 4, 3, 1, 6, 2, 4, 5],
     [3, 1, 6, 4, 2, 5, 3, 1, 4, 6], [2, 5, 3, 1, 4, 2, 6, 5, 3, 1],
     [4, 2, 5, 6, 3, 1, 4, 2, 5, 3], [6, 1, 4, 2, 5, 3, 1, 6, 4, 5],
     [2, 3, 1, 4, 6, 5, 2, 3, 1, 4], [5, 6, 2, 3, 1, 4, 5, 2, 6, 3],
     [1, 4, 5, 2, 3, 6, 1, 4, 5, 2], [3, 1, 6, 4, 5, 3, 2, 1, 6, 4],
     [5, 3, 1, 2, 6, 4, 3, 5, 1, 2], [6, 4, 3, 1, 5, 2, 6, 4, 3, 1],
     [2, 5, 6, 4, 3, 2, 1, 5, 6, 4], [2, 3, 1, 5, 4, 6, 2, 3, 1, 5],
     [4, 2, 6, 3, 1, 5, 4, 2, 3, 6], [1, 5, 4, 2, 3, 1, 6, 5, 4, 2],
     [3, 1, 5, 6, 4, 2, 1, 3, 5, 6], [4, 2, 1, 5, 3, 6, 2, 4, 1, 5],
     [3, 6, 2, 1, 4, 5, 3, 6, 2, 1], [5, 4, 3, 6, 2, 1, 5, 3, 4, 6],
     [2, 1, 3, 5, 4, 6, 2, 1, 3, 4], [5, 6, 2, 1, 3, 4, 6, 5, 2, 1],
     [3, 4, 6, 2, 5, 1, 3, 4, 6, 2], [1, 5, 3, 6, 4, 2, 1, 5, 6, 3],
     [4, 2, 1, 6, 5, 3, 4, 2, 1, 6], [3, 5, 4, 2, 1, 6, 3, 4, 5, 2],
     [1, 6, 3, 4, 2, 5, 1, 6, 3, 4], [2, 1, 5, 6, 4, 3, 2, 5, 1, 6],
     [4, 3, 2, 5, 6, 1, 4, 3, 2, 5], [6, 4, 1, 3, 2, 5, 6, 4, 3, 1],
     [2, 6, 5, 4, 3, 2, 1, 6, 5, 4], [3, 2, 6, 1, 5, 3, 4, 2, 6, 1],
     [3, 5, 4, 2, 6, 1, 3, 4, 5, 2], [6, 1, 3, 4, 2, 5, 6, 1, 3, 4],
     [2, 6, 5, 1, 3, 4, 2, 6, 1, 5], [3, 2, 4, 6, 5, 1, 3, 2, 4, 6],
     [5, 3, 1, 2, 4, 6, 3, 5, 1, 2], [4, 6, 3, 1, 5, 2, 4, 6, 3, 1],
     [2, 5, 4, 6, 3, 2, 1, 5, 4, 6], [3, 2, 5, 1, 4, 6, 3, 2, 5, 4],
     [1, 6, 3, 2, 5, 4, 6, 1, 3, 2], [5, 4, 6, 3, 1, 2, 4, 5, 6, 3],
     [2, 1, 4, 5, 6, 3, 2, 4, 1, 5], [6, 3, 2, 4, 5, 1, 6, 3, 2, 4],
     [5, 6, 1, 3, 2, 4, 5, 6, 3, 1], [2, 4, 6, 5, 3, 2, 1, 4, 6, 5],
     [3, 2, 4, 1, 6, 5, 3, 2, 4, 6], [1, 5, 3, 2, 6, 4, 1, 5, 3, 2],
     [6, 1, 4, 5, 3, 2, 6, 1, 5, 4], [3, 2, 6, 5, 1, 4, 3, 6, 2, 5],
     [1, 4, 3, 6, 5, 2, 1, 4, 3, 5], [6, 2, 1, 4, 3, 5, 2, 6, 1, 4],
     [3, 5, 2, 1, 6, 4, 3, 5, 2, 1], [4, 6, 3, 5, 2, 1, 4, 3, 6, 5],
     [1, 2, 4, 3, 6, 1, 5, 2, 4, 3], [6, 1, 2, 5, 4, 3, 6, 1, 2, 4],
     [5, 3, 6, 1, 2, 4, 3, 5, 6, 1], [2, 4, 3, 6, 5, 1, 4, 2, 3, 5],
     [6, 1, 4, 2, 3, 5, 1, 6, 4, 2], [3, 5, 1, 4, 6, 2, 3, 5, 1, 4],
     [2, 6, 3, 5, 1, 4, 2, 3, 6, 5], [1, 4, 3, 2, 6, 5, 4, 1, 3, 6],
     [2, 5, 4, 1, 3, 6, 5, 2, 4, 1], [3, 5, 6, 2, 4, 1, 3, 5, 2, 6],
     [4, 1, 3, 5, 2, 4, 6, 1, 3, 5], [2, 4, 1, 6, 3, 5, 2, 4, 1, 3],
     [6, 5, 4, 2, 1, 3, 6, 5, 4, 1], [2, 3]].flatten := by
  rw [houstonWord, List.map_flatten]
  exact congrArg List.flatten rfl

/-- `houstonWord` has exact length `872`. -/
@[simp] theorem length_houstonWord : houstonWord.length = 872 := by
  rw [houstonWord, List.length_flatten]; rfl

/-- `houstonWord.length` falls one symbol short of `ashlockTillotsonBound 6 = 873`. -/
theorem length_houstonWord_add_one : houstonWord.length + 1 = ashlockTillotsonBound 6 := by
  rw [length_houstonWord, ashlockTillotsonBound_six]

/-- `houstonWord` is strictly shorter than `ashlockTillotsonBound 6 = 873`. -/
theorem houstonWord_lt_ashlockTillotsonBound : houstonWord.length < ashlockTillotsonBound 6 := by
  rw [length_houstonWord, ashlockTillotsonBound_six]; omega

private theorem head?_houstonWord : houstonWord.head? = some 0 := rfl

private theorem head?_reverse_houstonWord : houstonWord.reverse.head? = some 2 := by
  rw [houstonWord, List.reverse_flatten]; rfl

/-- `houstonWord` is non-palindromic (`houstonWord.reverse ≠ houstonWord`). -/
theorem houstonWord_reverse_ne : houstonWord.reverse ≠ houstonWord := fun h ↦ by
  have hhd := congrArg List.head? h
  rw [head?_reverse_houstonWord, head?_houstonWord] at hhd
  simp at hhd

/-! ### 2. Divide-and-Conquer Radix Trie Verification of `IsSuperpermutation houstonWord` -/

private theorem allPermsBitTrie_houstonBlocks :
    allPermsBitTrieFuel 6 16 (buildBitTrieBlocks 6 16 7 houstonBlocks []) 6 []
      (List.finRange 6) = true := rfl

/-- `houstonWord` contains all `6 ! = 720` permutations of `Fin 6` as contiguous infixes. -/
theorem isSuperpermutation_houstonWord : IsSuperpermutation houstonWord :=
  isSuperpermutation_of_allPermsBitTrie (by decide) allPermsBitTrie_houstonBlocks

/-- The Ashlock–Tillotson conjecture fails at `n = 6`. -/
theorem not_ashlockTillotsonConjecture_six : ¬ AshlockTillotsonConjecture 6 := fun h ↦
  Nat.not_le_of_lt houstonWord_lt_ashlockTillotsonBound
    ((ashlockTillotsonConjecture_iff 6).mp h houstonWord isSuperpermutation_houstonWord)

/-! ### 3. Divide-and-Conquer Window Summary, Overlap-Tightness, and Step-Weight Sum 866 -/

private theorem treeScanBlocks_houstonWord :
    treeScanBlocks 6 7 0 houstonBlocks [] =
      some (true, 720, (0, List.finRange 6), (866, [5, 4, 3, 0, 1, 2])) := rfl

private theorem treeScanBlocks_houstonWord_norm :
    treeScanBlocks 6 7 0 houstonBlocks [] =
      some (true, 6 !, (0, List.finRange 6),
        (houstonBlocks.flatten.length - 6, [5, 4, 3, 0, 1, 2])) := by
  have hlen : houstonBlocks.flatten.length = 872 := length_houstonWord
  simpa [hlen, show (6 : ℕ)! = 720 from rfl] using treeScanBlocks_houstonWord

/-- Every permutation list on `Fin 6` occurs as a contiguous subword of `houstonWord` exactly
once. -/
theorem count_perm_houstonWord_eq_one :
    ∀ p : List (Fin 6), IsPermList p → countSubword houstonWord p = 1 :=
  (treeScanBlocks_sound (by omega) isSuperpermutation_houstonWord
    treeScanBlocks_houstonWord_norm).1

/-- `houstonWord` is overlap-tight: its `720` ordered permutations start at index `0`, end at index
`866`, and advance at every step by `6 - maxOverlap`. -/
theorem isOverlapTight_houstonWord : IsOverlapTight houstonWord :=
  (treeScanBlocks_sound (by omega) isSuperpermutation_houstonWord
    treeScanBlocks_houstonWord_norm).2.1

/-- Collapsing adjacent overlaps across `orderedPerms 6 houstonWord` recovers `houstonWord`. -/
theorem collapseOverlap_orderedPerms_houstonWord :
    collapseOverlap (orderedPerms 6 houstonWord) = houstonWord :=
  collapseOverlap_orderedPerms_eq_of_isOverlapTight isOverlapTight_houstonWord

/-- `orderedPerms 6 houstonWord` contains all `6 ! = 720` permutations of `Fin 6`. -/
theorem length_orderedPerms_houstonWord : (orderedPerms 6 houstonWord).length = 720 :=
  length_orderedPerms isSuperpermutation_houstonWord

/-- The first permutation occurring in `houstonWord` is the identity permutation
`List.finRange 6 = [0, 1, 2, 3, 4, 5]`. -/
theorem head_orderedPerms_houstonWord (h : orderedPerms 6 houstonWord ≠ []) :
    (orderedPerms 6 houstonWord).head h = List.finRange 6 :=
  (treeScanBlocks_sound (by omega) isSuperpermutation_houstonWord
    treeScanBlocks_houstonWord_norm).2.2.1 h

/-- The last permutation occurring in `houstonWord` is `[5, 4, 3, 0, 1, 2]`. -/
theorem getLast_orderedPerms_houstonWord (h : orderedPerms 6 houstonWord ≠ []) :
    (orderedPerms 6 houstonWord).getLast h = [5, 4, 3, 0, 1, 2] :=
  (treeScanBlocks_sound (by omega) isSuperpermutation_houstonWord
    treeScanBlocks_houstonWord_norm).2.2.2 h

/-- The sum of adjacent step weights `6 - maxOverlap a b` along `orderedPerms 6 houstonWord` equals
`866`, accounting for `houstonWord.length = 6 + 866 = 872`. -/
theorem sum_overlapGap_orderedPerms_houstonWord :
    ((orderedPerms 6 houstonWord).zipWith (fun a b ↦ 6 - maxOverlap a b)
      (orderedPerms 6 houstonWord).tail).sum = 866 := by
  have hlen := length_collapseOverlap_uniform
    (orderedPerms_ne_nil isSuperpermutation_houstonWord)
    (fun x hx ↦ (mem_orderedPerms_iff.mp hx).1.length_fin)
  rw [collapseOverlap_orderedPerms_houstonWord, length_houstonWord] at hlen
  omega

/-- The ATSP tour `tourOfSuperperm 6 houstonWord` is a loopless Hamiltonian circuit of
`Equiv.Perm (Fin 6)` starting at `1` with `atspWeight 6`-weight `866` and reconstructing
`houstonWord` (`length = 872`). -/
theorem atspCycle_houstonWord :
    let C := tourOfSuperperm 6 houstonWord
    (⊤ : Digraph (Equiv.Perm (Fin 6))).loopless.IsDirectedCycle C ∧
      C.length = Fintype.card (Equiv.Perm (Fin 6)) ∧
      C.head? = some 1 ∧
      Optimization.directedCycleWeight (atspWeight 6) C = 866 ∧
      superpermOfTour 6 (pathOfAtspCycle 6 C) = houstonWord := by
  intro C
  obtain ⟨hP, hPlen, _⟩ := isDirectedPath_tourOfSuperperm isSuperpermutation_houstonWord
  obtain ⟨hsup_eq, hwt⟩ := tourOfSuperperm_of_isOverlapTight isOverlapTight_houstonWord
  have hmap := map_ofFn_tourOfSuperperm 6 houstonWord
  have hhead_list : ((orderedPerms 6 houstonWord).head? : Option (List (Fin 6))) =
      some (List.finRange 6) := by
    have hne := orderedPerms_ne_nil isSuperpermutation_houstonWord
    rw [List.head?_eq_some_head hne, head_orderedPerms_houstonWord hne]
  have hheadC : C.head? = some 1 := by
    cases hC : C with
    | nil => exact absurd hC hP.ne_nil
    | cons σ _ =>
      have hhd_eq : List.ofFn σ = List.finRange 6 := by
        have := congrArg List.head? hmap
        simpa [C, hC, hhead_list] using this
      have hσ1 : σ = 1 :=
        (permEquivPermList 6).injective (Subtype.ext (by
          rw [permEquivPermList_apply, permEquivPermList_apply, ofFn_one_perm]; exact hhd_eq))
      simp [hσ1]
  have hCtop : (⊤ : Digraph (Equiv.Perm (Fin 6))).IsDirectedCycle C :=
    ⟨hP.ne_nil, hP.nodup, hP.isChain, trivial⟩
  have hCloop : (⊤ : Digraph (Equiv.Perm (Fin 6))).loopless.IsDirectedCycle C :=
    (Optimization.isDirectedCycle_top_loopless_iff
      (by rw [hPlen, card_perm_fin]; decide)).mpr hCtop
  have hCwt : Optimization.directedCycleWeight (atspWeight 6) C = 866 := by
    rw [atspWeight_def, Optimization.directedCycleWeight_zeroIncomingWeight_of_head_eq
      (permEdgeWeight 6) hP.nodup hheadC]
    rw [length_houstonWord] at hwt; omega
  have hidx0 : C.idxOf 1 = 0 := by
    cases hC : C with
    | nil => exact absurd hC hP.ne_nil
    | cons σ _ =>
      have : σ = 1 := by simpa [hC] using hheadC
      subst this; simp
  refine ⟨hCloop, hPlen, hheadC, hCwt, ?_⟩
  rw [pathOfAtspCycle_apply, hidx0, List.rotate_zero]
  exact hsup_eq

/-- Explicitly constructs an ATSP Hamiltonian circuit on `Equiv.Perm (Fin 6)` of weight `866`
(and corresponding Jonker–Volgenant symmetric TSP Hamiltonian cycle of weight
`720 * stspPenaltyM 6 + 866`). -/
theorem exists_atspCycle_six_weight_866 :
    (∃ C : List (Equiv.Perm (Fin 6)),
      (⊤ : Digraph (Equiv.Perm (Fin 6))).loopless.IsDirectedCycle C ∧
      C.length = Fintype.card (Equiv.Perm (Fin 6)) ∧
      Optimization.directedCycleWeight (atspWeight 6) C = 866) ∧
    (∃ p : (⊤ : SimpleGraph (Equiv.Perm (Fin 6) ⊕ Equiv.Perm (Fin 6))).Walk (.inl 1) (.inl 1),
      p.IsHamiltonianCycle ∧
      Optimization.simpleWalkWeight (canonicalStspWeight 6) p =
        6 ! * stspPenaltyM 6 + 866) := by
  obtain ⟨hC, hlen, _, hwt, _⟩ := atspCycle_houstonWord
  refine ⟨⟨tourOfSuperperm 6 houstonWord, hC, hlen, hwt⟩, ?_⟩
  exact (canonicalStsp_exists_walk_weight_eq_iff (by omega : 2 ≤ 6) (.inl 1)
    (by decide : 866 ≤ 6 ! * 6)).mpr ⟨tourOfSuperperm 6 houstonWord, hC, hlen, hwt⟩

/-! ### 4. Recursive Lifting to All `n ≥ 6` and Disproof of the Conjecture -/

/-- Auxiliary `k`-fold application of `recursiveLift` starting from `houstonWord` on `Fin (6 + k)`.
-/
@[expose] def shortSuperpermAux : (k : ℕ) → List (Fin (6 + k))
  | 0 => houstonWord
  | k + 1 => recursiveLift (shortSuperpermAux k)

theorem shortSuperpermAux_def :
    shortSuperpermAux = Nat.rec houstonWord (fun _ prev ↦ recursiveLift prev) := by
  funext k; induction k <;> simp [shortSuperpermAux, *]

@[simp] theorem shortSuperpermAux_zero : shortSuperpermAux 0 = houstonWord := rfl

@[simp] theorem shortSuperpermAux_succ (k : ℕ) :
    shortSuperpermAux (k + 1) = recursiveLift (shortSuperpermAux k) := rfl

/-- `shortSuperpermAux k` is a superpermutation on `Fin (6 + k)` for every `k`. -/
theorem isSuperpermutation_shortSuperpermAux :
    (k : ℕ) → IsSuperpermutation (shortSuperpermAux k)
  | 0 => isSuperpermutation_houstonWord
  | k + 1 => isSuperpermutation_recursiveLift (isSuperpermutation_shortSuperpermAux k)

/-- `shortSuperpermAux k` is overlap-tight on `Fin (6 + k)` for every `k`. -/
theorem isOverlapTight_shortSuperpermAux : (k : ℕ) → IsOverlapTight (shortSuperpermAux k)
  | 0 => isOverlapTight_houstonWord
  | k + 1 => isOverlapTight_recursiveLift (isSuperpermutation_shortSuperpermAux k)

/-- Every permutation of `Fin (6 + k)` occurs exactly once in `shortSuperpermAux k`. -/
theorem count_perm_shortSuperpermAux_eq_one :
    (k : ℕ) → ∀ p : List (Fin (6 + k)), IsPermList p → countSubword (shortSuperpermAux k) p = 1
  | 0 => count_perm_houstonWord_eq_one
  | k + 1 => count_perm_recursiveLift_eq_one (isSuperpermutation_shortSuperpermAux k)

/-- `shortSuperpermAux k` is non-palindromic for every `k`. -/
theorem shortSuperpermAux_reverse_ne :
    (k : ℕ) → (shortSuperpermAux k).reverse ≠ shortSuperpermAux k
  | 0 => houstonWord_reverse_ne
  | k + 1 => recursiveLift_reverse_ne_of_reverse_ne (isOverlapTight_shortSuperpermAux k)
      (count_perm_shortSuperpermAux_eq_one k) (shortSuperpermAux_reverse_ne k)

/-- `(shortSuperpermAux k).length + 1 = ashlockTillotsonBound (6 + k)` for every `k`. -/
theorem length_shortSuperpermAux :
    (k : ℕ) → (shortSuperpermAux k).length + 1 = ashlockTillotsonBound (6 + k)
  | 0 => length_houstonWord_add_one
  | k + 1 => by
    rw [shortSuperpermAux_succ,
      length_recursiveLift_eq_of_isOverlapTight (isOverlapTight_shortSuperpermAux k),
      Nat.add_right_comm, length_shortSuperpermAux k, ← Nat.add_assoc, ashlockTillotsonBound_succ]

/-- Explicit superpermutation on `Fin n` of length `ashlockTillotsonBound n - 1` for `6 ≤ n`,
obtained by `(n - 6)`-fold recursive lifting of `houstonWord`. -/
@[expose] def shortSuperperm (n : ℕ) (hn : 6 ≤ n) : List (Fin n) :=
  (shortSuperpermAux (n - 6)).map (Fin.cast (Nat.add_sub_of_le hn))

theorem shortSuperperm_def (n : ℕ) (hn : 6 ≤ n) :
    shortSuperperm n hn = (shortSuperpermAux (n - 6)).map (Fin.cast (Nat.add_sub_of_le hn)) := rfl

/-- At `n = 6`, `shortSuperperm 6 h` coincides with `houstonWord`. -/
@[simp] theorem shortSuperperm_six (h : 6 ≤ 6) : shortSuperperm 6 h = houstonWord := by
  simp [shortSuperperm]

private theorem map_finCast_recursiveLift {m n : ℕ} (h : m = n) (w : List (Fin m)) :
    (recursiveLift w).map (Fin.cast (congrArg (· + 1) h)) = recursiveLift (w.map (Fin.cast h)) := by
  subst h; simp

private theorem shortSuperpermAux_cast_eq {k₁ k₂ n : ℕ} (hk : k₁ = k₂) (h₁ : 6 + k₁ = n)
    (h₂ : 6 + k₂ = n) :
    (shortSuperpermAux k₁).map (Fin.cast h₁) = (shortSuperpermAux k₂).map (Fin.cast h₂) := by
  subst hk; rfl

/-- Stepping from `n` to `n + 1` applies `recursiveLift` to `shortSuperperm n hn`. -/
theorem shortSuperperm_succ (n : ℕ) (hn : 6 ≤ n) (hn' : 6 ≤ n + 1) :
    shortSuperperm (n + 1) hn' = recursiveLift (shortSuperperm n hn) := by
  rw [shortSuperperm_def, shortSuperperm_def,
    shortSuperpermAux_cast_eq (show n + 1 - 6 = (n - 6) + 1 by omega)
      (Nat.add_sub_of_le hn') (congrArg (· + 1) (Nat.add_sub_of_le hn)),
    shortSuperpermAux_succ, map_finCast_recursiveLift]

private theorem isSuperpermutation_map_finCast {m n : ℕ} (h : m = n) {w : List (Fin m)}
    (hw : IsSuperpermutation w) : IsSuperpermutation (w.map (Fin.cast h)) := by
  subst h; simpa using hw

private theorem isOverlapTight_map_finCast {m n : ℕ} (h : m = n) {w : List (Fin m)}
    (hw : IsOverlapTight w) : IsOverlapTight (w.map (Fin.cast h)) := by
  subst h; simpa using hw

private theorem count_perm_map_finCast {m n : ℕ} (h : m = n) {w : List (Fin m)}
    (hw : ∀ p : List (Fin m), IsPermList p → countSubword w p = 1) :
    ∀ p : List (Fin n), IsPermList p → countSubword (w.map (Fin.cast h)) p = 1 := by
  subst h; simpa using hw

private theorem reverse_ne_map_finCast {m n : ℕ} (h : m = n) {w : List (Fin m)}
    (hw : w.reverse ≠ w) : (w.map (Fin.cast h)).reverse ≠ w.map (Fin.cast h) := by
  subst h; simpa using hw

/-- `shortSuperperm n hn` is a superpermutation on `Fin n` for every `6 ≤ n`. -/
theorem isSuperpermutation_shortSuperperm (n : ℕ) (hn : 6 ≤ n) :
    IsSuperpermutation (shortSuperperm n hn) :=
  isSuperpermutation_map_finCast (Nat.add_sub_of_le hn)
    (isSuperpermutation_shortSuperpermAux (n - 6))

/-- `shortSuperperm n hn` is overlap-tight on `Fin n` for every `6 ≤ n`. -/
theorem isOverlapTight_shortSuperperm (n : ℕ) (hn : 6 ≤ n) :
    IsOverlapTight (shortSuperperm n hn) :=
  isOverlapTight_map_finCast (Nat.add_sub_of_le hn) (isOverlapTight_shortSuperpermAux (n - 6))

/-- Every permutation of `Fin n` occurs as a contiguous subword of `shortSuperperm n hn` once. -/
theorem count_perm_shortSuperperm_eq_one (n : ℕ) (hn : 6 ≤ n) :
    ∀ p : List (Fin n), IsPermList p → countSubword (shortSuperperm n hn) p = 1 :=
  count_perm_map_finCast (Nat.add_sub_of_le hn) (count_perm_shortSuperpermAux_eq_one (n - 6))

/-- `shortSuperperm n hn` is non-palindromic for every `6 ≤ n`. -/
theorem shortSuperperm_reverse_ne (n : ℕ) (hn : 6 ≤ n) :
    (shortSuperperm n hn).reverse ≠ shortSuperperm n hn :=
  reverse_ne_map_finCast (Nat.add_sub_of_le hn) (shortSuperpermAux_reverse_ne (n - 6))

/-- `(shortSuperperm n hn).length + 1 = ashlockTillotsonBound n` for every `6 ≤ n`. -/
theorem length_shortSuperperm (n : ℕ) (hn : 6 ≤ n) :
    (shortSuperperm n hn).length + 1 = ashlockTillotsonBound n := by
  rw [shortSuperperm_def, List.length_map, length_shortSuperpermAux (n - 6),
    Nat.add_sub_of_le hn]

/-- `(shortSuperperm n hn).length < ashlockTillotsonBound n` for every `6 ≤ n`. -/
theorem length_shortSuperperm_lt_ashlockTillotsonBound (n : ℕ) (hn : 6 ≤ n) :
    (shortSuperperm n hn).length < ashlockTillotsonBound n := by
  have := length_shortSuperperm n hn; omega

/-- For every `6 ≤ n`, there exists a superpermutation on `Fin n` of exact length
`ashlockTillotsonBound n - 1` (stated additively as `w.length + 1 = ashlockTillotsonBound n`). -/
theorem exists_superpermutation_add_one_eq_ashlockTillotsonBound {n : ℕ} (hn : 6 ≤ n) :
    ∃ w : List (Fin n), IsSuperpermutation w ∧ w.length + 1 = ashlockTillotsonBound n :=
  ⟨shortSuperperm n hn, isSuperpermutation_shortSuperperm n hn, length_shortSuperperm n hn⟩

/-- For every `6 ≤ n`, there exists a superpermutation on `Fin n` strictly shorter than
`ashlockTillotsonBound n`. -/
theorem exists_superpermutation_lt_ashlockTillotsonBound {n : ℕ} (hn : 6 ≤ n) :
    ∃ w : List (Fin n), IsSuperpermutation w ∧ w.length < ashlockTillotsonBound n :=
  ⟨shortSuperperm n hn, isSuperpermutation_shortSuperperm n hn,
    length_shortSuperperm_lt_ashlockTillotsonBound n hn⟩

/-- Disproof of the Ashlock–Tillotson minimal-length conjecture for every alphabet size `6 ≤ n`. -/
theorem not_ashlockTillotsonConjecture_of_six_le {n : ℕ} (hn : 6 ≤ n) :
    ¬ AshlockTillotsonConjecture n := fun h ↦
  Nat.not_le_of_lt (length_shortSuperperm_lt_ashlockTillotsonBound n hn)
    ((ashlockTillotsonConjecture_iff n).mp h (shortSuperperm n hn)
      (isSuperpermutation_shortSuperperm n hn))

end Papers.arxiv_1408_5108
