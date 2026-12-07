# Balancing lists: a proof pearl (`arXiv:1401.7886`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Guyslain Naves and Arnaud Spiwack, *Balancing lists: a proof pearl* (`arXiv:1401.7886`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Balancing lists: a proof pearl*
- **Author(s)**: Guyslain Naves, Arnaud Spiwack
- **Copyright**: Copyright © 2014 Guyslain Naves, Arnaud Spiwack (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1401.7886 (`arXiv:1401.7886v2`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all three stages of the list-balancing development in `arXiv:1401.7886` (`main.tex`), reusing Mathlib's `BinaryTree` (`Mathlib.Data.Tree.Basic`) and `Cslib.DataStructure.SearchTree.Ordered` (`CslibFrontier.DataStructure.SearchTree.Basic`):

1. **Tree carriers & fullness (`Papers/arxiv_1401_7886/Tree.lean`)**: infix traversal (`toList`), fullness predicates (`IsFullAt`, `IsFull`), exact depth and level-filling characterizations (`isFullAt_iff_height_minDepth`, `levelNodes_eq_two_pow_of_isFullAt`), height-indexed `FullTree` (Section 4.1), `listOfFullTreeN`/`listOfFullTree` (Section 5), and the ordered binary search tree bridge (`ordered_of_pairwise_lt`, Section 1 remark).
2. **Initial algorithm with explicit invariants (`Papers/arxiv_1401_7886/Naive.lean`)**: Section 2's alternating-list implementation (`TreeOrElt`, `Naive.join`, `Naive.pass`, `Naive.loop`, `Naive.pow2`, `Naive.pad`, `Naive.complete`, `Naive.balance`), modeling the OCaml `assert false` branch via `Option` and proving safety, order preservation, fullness, and optimal height (`Naive.balance_spec`).
3. **Total non-uniform power-list refinement (`Papers/arxiv_1401_7886/PowerList.lean`)**: Section 3's total implementation using `PowerList`, `AlternatingPowerList`, `Parity`, and `pairUp`, proving length (`PowerList.length_toList`), depth (`PowerList.depth_ofList`), order preservation (`Total.toList_balance`), fullness (`Total.isFullAt_balance`), and optimal height (`Total.height_balance`).
4. **Structurally recursive Coq implementation & order preservation (`Papers/arxiv_1401_7886/CoqBalance.lean`)**: Sections 4–5's indexed power lists (`IndexedPowerList`, `IndexedAPL`), `{1, 2}`-digit `BinaryList` (`cons`, `ofList`, `twice`), height-indexed `pass`, `loop`, `singleton`, and `balance`, proving the main theorem `balance_preserves_order`, exact height optimality (`balance_height`, `height_toBinaryTree_balance`), exact tree-level equivalence with Section 3 (`toBinaryTree_balance_eq_total_balance` via `BinaryList.twice_cons` and `BinaryList.ofList_eq_of_pairUp`), and sorted-list BST preservation (`ordered_toBinaryTree_balance`).
5. **Linear-time complexity analyses (`Papers/arxiv_1401_7886/Complexity.lean`)**: step-count bounds for Section 2 (`naiveBalanceCost_le`), exact closed-form solutions to Section 3.3's higher-order recurrences (`powerListMap_recurrence_exact`, `powerListMap_recurrence_solution`, `powerListOfList_recurrence_solution`, `totalBalanceCost_le`), and Section 4.2's logarithmic worst-case / constant amortized analysis of `BinaryList.cons` (`binaryList_consCost_le_log`, `binaryList_consCost_amortized`, `binaryList_ofListCost_le`, `coqBalanceCost_le`).

## Main Results

| Source reference (`main.tex`) | Lean declaration (`Papers.arxiv_1401_7886`) | Summary |
| :--- | :--- | :--- |
| Section 1 (`main.tex:57`) | `levelNodes_eq_two_pow_of_isFullAt`, `ordered_toBinaryTree_balance` | Every level except the last is filled; sorted lists become full ordered BSTs |
| Section 2 (`main.tex:94–140`) | `Naive.pass_spec`, `Naive.complete_spec_of_ne_nil`, `Naive.balance_spec` | Partial `pass`/`loop` never fails; `Naive.balance` yields a full optimal-height tree |
| Section 3 (`main.tex:164–354`) | `PowerList.length_toList`, `Total.toList_balance`, `Total.isFullAt_balance` | Total non-uniform power-list algorithm preserves infix order and builds a full tree |
| Section 3.3 (`main.tex:360–364`) | `Complexity.powerListMap_recurrence_solution`, `Complexity.powerListOfList_recurrence_solution`, `Complexity.totalBalanceCost_le` | Higher-order recurrence solutions (`C(n, m, f) ≤ n · f(m) + O(n)`) and linear-time bound |
| Section 4.1 (`main.tex:408–424`) | `FullTree`, `pass`, `loop`, `listOfFullTreeN_loop`, `exists_fullTree_iff_isFullAt` | Height-indexed full trees and structurally recursive pairing |
| Section 4.2 (`main.tex:438–535`) | `BinaryList`, `BinaryList.twice_cons`, `toBinaryTree_balance_eq_total_balance`, `Complexity.binaryList_consCost_amortized` | `{1, 2}`-digit binary lists, equivalence with Section 3, constant amortized `cons` |
| Section 5 (`main.tex:559–560`) | `balance_preserves_order`, `balance_height`, `height_toBinaryTree_balance` | `listOfFullTree (balance l) = l` with exact optimal height |

## Formalization Notes

- **Non-uniform inductive types in Lean 4**: In OCaml and Coq (`main.tex:193–197`, `438–443`), `PowerList` and `BinaryList` are defined as non-uniform inductive types where the type parameter `α` varies to `α × α` in recursive occurrences. Because Lean 4 requires varying arguments of an inductive family to be indices, `PowerList` and `BinaryList` are typed `Type u → Type (u + 1)` rather than `Type u → Type u`; all definitions and theorems remain fully universe-polymorphic.
- **Partiality in Section 2**: The OCaml `assert false` branch in Section 2's `pass` (`main.tex:104`) is modeled explicitly with `Option` (`none` for `assert false`), allowing `Naive.balance_spec` to prove unconditionally that `assert false` is never reached on any input list.
