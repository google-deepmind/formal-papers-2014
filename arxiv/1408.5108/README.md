# Tackling the Minimal Superpermutation Problem (`arXiv:1408.5108v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Robin Houston**, *"Tackling the Minimal Superpermutation Problem"* (`arXiv:1408.5108v1`).

## Formalization Notes

All references below are to the compiled LaTeX source `866.tex` (`arXiv:1408.5108v1`).

1. **Length of the recursive lifting construction on non-overlap-tight superpermutations (`Section 1`, `section:msp`, line 22)**:
   - *Source statement*: Line 22 states unconditionally: *"There is a simple construction that takes a superpermutation on $n-1$ symbols of length $k$ and produces a superpermutation on $n$ symbols of length $k + n!$."*
   - *Discrepancy*: Under the paper's definition of a superpermutation on $n - 1$ symbols (line 20: any string containing all $(n-1)!$ permutations as contiguous substrings), a superpermutation $w$ of length $k$ may contain unused slack between consecutive permutations in first-occurrence order. Because Step 3 of the construction (line 33) eliminates overlap between adjacent permutations from scratch, any slack present in $w$ is discarded, so the resulting superpermutation on $n$ symbols has length at most $k + n!$ (`length_recursiveLift_le`), with equality $k + n!$ holding when $w$ is overlap-tight (`IsOverlapTight w`, proved in `length_recursiveLift_eq_of_isOverlapTight`).
   - *Formalization and counterexample*: `Papers.arxiv_1408_5108.length_recursiveLift_counterexample` (`Papers/arxiv_1408_5108/RecursiveLift.lean`) exhibits the word `[0, 1, 1, 0] : List (Fin 2)` (`1221` in $1$-indexed notation, length $k = 4$), which is a palindromic superpermutation on $2$ symbols containing each of `12` and `21` once, and proves that `recursiveLift [0, 1, 1, 0]` equals `palindromicSuperperm 3` (`123121321`), which has length $9 < 4 + 3! = 10$.

## Source & Attribution

- **Title**: *Tackling the Minimal Superpermutation Problem*
- **Author(s)**: Robin Houston
- **Copyright**: Copyright © 2014 Robin Houston (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1408.5108 (`arXiv:1408.5108v1`, version `arXiv:1408.5108v1`); arXiv math.CO (2014)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axiom Footprint

Every mathematical definition, construction, intermediate proposition, and theorem in `arXiv:1408.5108v1` (`866.tex`) is formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved conjecture hypotheses.

All paper-specific constructions and theorems live inside `namespace Papers.arxiv_1408_5108` on canonical `Mathlib` and `PaperLib` types (`List`, `Fin n`, `Equiv.Perm (Fin n)`, `Digraph`, `SimpleGraph`):

1. **Superpermutations, Ashlock–Tillotson bound, and recursive cyclic-shift lifting (`Section 1`, `section:msp`)**:
   - `IsSuperpermutation`, `ashlockTillotsonBound` ($\sum_{i=1}^n i!$), and `AshlockTillotsonConjecture` (`Defs.lean`).
   - Suffix–prefix overlap `maxOverlap`, sequential overlap elimination `collapseOverlap`, first-occurrence permutation ordering `orderedPerms`, and `IsOverlapTight` (`Overlap.lean`).
   - Cyclic-shift lifting `shiftPerm` and `recursiveLift`, overlap-tightness and injectivity of `recursiveLift`, the iterated palindromic family `palindromicSuperperm` achieving length $\sum_{i=1}^n i!$ (`ashlockTillotson_upper_bound`), the worked `121 → 123121321` trace (`example_two_to_three`), explicit `1`-indexed strings for $1 \le n \le 5$ (`palindromicSuperperm_one_eq` through `palindromicSuperperm_five_eq`), and the sharp length inequality `length_recursiveLift_le` / `length_recursiveLift_eq_of_isOverlapTight` (`RecursiveLift.lean`).
2. **Small-alphabet minimality ($n \le 4$) and Johnston's non-uniqueness ($n \ge 5$) (`Section 1`, `section:msp`)**:
   - Certified branch-and-bound proof of the Ashlock–Tillotson lower bound (`ashlockTillotsonConjecture_of_le_four`) and uniqueness up to $S_n$ symbol relabelling (`eq_map_palindromicSuperperm_of_le_four`) for all $n \le 4$ (`SmallMinimality.lean`).
   - Explicit non-palindromic length-`153` superpermutation `johnstonFiveWord` on five symbols and iterated lifts `johnstonSuperperm` establishing non-uniqueness up to $S_n$ relabelling for all $n \ge 5$ (`johnstonSuperperm_ne_map_palindromicSuperperm`, `exists_two_inequivalent_superperms_of_five_le`).
   - Benjamin Chaffin's external exhaustive computer search for $n = 5$ (cited in Section 1) and the empirical Concorde/LKH solver timings and parameter listings in Section 2 are computational solver experiments rather than mathematical theorems proved in the paper.
3. **Asymmetric and symmetric TSP reductions (`Section 2`, `section:tsp`)**:
   - Complete directed graph encoding on $n!$ permutations (`wordEdgeWeight`, `permEdgeWeight`), tour/superpermutation maps (`superpermOfTour`, `tourOfSuperperm`), exact length identity $n + w$ (`length_superpermOfTour`), and equivalence between minimum-weight Hamiltonian paths and minimal superpermutations (`min_hamiltonianPath_iff_min_superpermutation`, `min_superpermutation_iff_min_hamiltonianPath`) (`TspReduction.lean`).
   - Vertex-anchored reduction zeroing incoming edge weights to the identity permutation $1$ (`atspWeight`, `pathOfAtspCycle`), establishing equivalence between minimum-weight ATSP Hamiltonian circuits and minimal superpermutations (`exists_atspCycle_weight_eq_iff_directedPath_one`, `min_atspCycle_iff_min_superpermutation`, `min_atspCycle_loopless_iff_min_superpermutation`).
   - Jonker–Volgenant transformation from ATSP on $n!$ vertices to symmetric TSP on $2(n!)$ vertices (`stspWeight`, `canonicalStspWeight`, `canonicalStsp_exists_walk_weight_eq_iff`, `canonicalStsp_min_to_atsp_and_superpermutation`, `canonicalStsp_jvCycle_isMin_of_atsp_isMin`).
4. **Length-`872` counterexample on six symbols and disproof for all $n \ge 6$ (`Abstract`, `Section 1`, `Section 2`, `Section 3`)**:
   - Houston's explicit length-`872` word `houstonWord` on six symbols (`houstonWord_oneIndexed_eq`, `length_houstonWord`, `houstonWord_lt_ashlockTillotsonBound`), verified as a superpermutation (`isSuperpermutation_houstonWord`) and refuting `AshlockTillotsonConjecture 6` (`not_ashlockTillotsonConjecture_six`) (`CounterexampleSix.lean`).
   - Verification that `houstonWord` is overlap-tight (`isOverlapTight_houstonWord`), starts at `123456`, and induces a loopless ATSP Hamiltonian circuit of weight `866` (`atspCycle_houstonWord`, `exists_atspCycle_six_weight_866`) and a corresponding Jonker–Volgenant symmetric TSP cycle (`CounterexampleSix.lean`).
   - Iterated recursive lifting `shortSuperperm` producing overlap-tight superpermutations of length $(\sum_{i=1}^n i!) - 1$ (`length_shortSuperperm`) and disproving `AshlockTillotsonConjecture n` for all $n \ge 6$ (`exists_superpermutation_lt_ashlockTillotsonBound`, `not_ashlockTillotsonConjecture_of_six_le`).

See `## Formalization Notes` for a statement discrepancy in Section 1 (`866.tex`, line 22) regarding the length of `recursiveLift` on non-overlap-tight superpermutations.

## Module Map

- `PaperLib/Optimization/Combinatorial/TravelingSalesman.lean`: paper-independent directed path/cycle tour weights, vertex-anchored zero-incoming path-to-cycle reduction (`Optimization.zeroIncomingWeight`, `Optimization.exists_directedCycle_weight_eq_iff_directedPath`), and the Jonker–Volgenant symmetric TSP transformation on `V ⊕ V` (`Optimization.jvWeight`, `Optimization.jvCycle`, `Optimization.jv_exists_walk_weight_eq_iff`, `Optimization.jv_directedCycle_min_of_hamiltonianCycle_min`, `Optimization.jvCycle_isMin_of_directedCycle_isMin`).
- `Papers/arxiv_1408_5108/Defs.lean`: `IsPermList`, `permEquivPermList`, `IsSuperpermutation`, `ashlockTillotsonBound`, `AshlockTillotsonConjecture`, and certified base-`n` BST and binary radix-trie superpermutation checkers.
- `Papers/arxiv_1408_5108/Overlap.lean`: `maxOverlap`, `mergeOverlap`, `collapseOverlap`, `firstPos`, `countSubword`, `orderedPerms`, `IsOverlapTight`, and the divide-and-conquer `treeScanBlocks` verifier.
- `Papers/arxiv_1408_5108/RecursiveLift.lean`: `shiftPerm`, `recursiveLift`, `palindromicSuperperm`, `ashlockTillotson_upper_bound`, `example_two_to_three`, explicit `1`-indexed strings for $1 \le n \le 5$, and `length_recursiveLift_counterexample`.
- `Papers/arxiv_1408_5108/SmallMinimality.lean`: certified branch-and-bound minimality and uniqueness up to relabelling for $n \le 4$ (`ashlockTillotsonConjecture_of_le_four`, `eq_map_palindromicSuperperm_of_le_four`) and Johnston's non-uniqueness for all $n \ge 5$ (`johnstonFiveWord`, `johnstonSuperperm`, `exists_two_inequivalent_superperms_of_five_le`).
- `Papers/arxiv_1408_5108/TspReduction.lean`: ATSP and Jonker–Volgenant STSP encodings on `Equiv.Perm (Fin n)` (`permEdgeWeight`, `atspWeight`, `stspWeight`, `canonicalStspWeight`) and tour/superpermutation optimality equivalences.
- `Papers/arxiv_1408_5108/CounterexampleSix.lean`: `houstonWord` (length `872 < 873`), weight-`866` ATSP/STSP cycle realizations (`atspCycle_houstonWord`, `exists_atspCycle_six_weight_866`), and `shortSuperperm` disproving `AshlockTillotsonConjecture n` for all $n \ge 6$.
- `Papers/arxiv_1408_5108.lean`: top-level umbrella module re-exporting all six formalization modules.
