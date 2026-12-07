# Geometric Series as Nontermination Arguments for Linear Lasso Programs (`arXiv:1405.4413`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jan Leike and Matthias Heizmann, *Geometric Series as Nontermination Arguments for Linear Lasso Programs* (`arXiv:1405.4413`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Geometric Series as Nontermination Arguments for Linear Lasso Programs*
- **Author(s)**: Jan Leike, Matthias Heizmann
- **Copyright**: Copyright © 2014 Jan Leike and Matthias Heizmann
- **Source**: https://arxiv.org/abs/1405.4413 (`arXiv:1405.4413v1`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Formalization License**: The Lean 4 formalization code is licensed under the Apache License 2.0 (`Apache-2.0`), adapted from the CC BY 3.0 source preprint.
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Modules

All declarations live in `namespace Papers.arxiv_1405_4413`, exported through `Papers/arxiv-1405.4413.lean`. Polyhedral geometry reuses `TauCeti.IsConvexPolyhedron` from `TauCeti.Analysis.Convex.Polyhedron.Basic`.

- `Papers/arxiv_1405_4413/Defs.lean`: Linear transition relations (`LinearTransition`), linear lasso and linear loop programs (`LinearLassoProgram`, `IsLoopProgram`), infinite and bounded executions (`IsInfiniteExecution`, `IsBoundedExecution`, `IsBoundedExecutionWithNorm`), fixed points (`IsFixedPoint`), recurrence sets (`IsRecurrenceSet`), geometric nontermination arguments (`GeometricNonterminationArgument`, `exec`), and convexity/closedness of transition polyhedra via `TauCeti.IsConvexPolyhedron`.
- `Papers/arxiv_1405_4413/Soundness.lean`: Theorem 1 (`soundness`), Examples 1–2 (`ex:running`, `ex:difficult`), and Subsection 5.2 (integer vs. real nontermination).
- `Papers/arxiv_1405_4413/BoundedExecutions.lean`: Norm equivalence on `ℝ^n` (`exists_norm_bounds_of_seminorm`), Lemma 1 (`fixedPoint_iff_exists_boundedExecution` and `fixedPoint_iff_exists_boundedExecutionWithNorm`), the bounded-execution Corollary (`exists_geometricArgument_of_boundedExecution`), and Example 3 (`ex:strict`).
- `Papers/arxiv_1405_4413/RecurrenceSets.lean`: Recurrence-set soundness (`IsRecurrenceSet.exists_infiniteExecution`), the Subsection 5.1 orbit recurrence-set Lemma (`isRecurrenceSet_orbitSet`), and polyhedral recurrence sets (`isRecurrenceSet_rayPolyhedron`, `exists_polyhedral_recurrenceSet`, `isRecurrenceSet_boundedRayPolyhedron`).

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_1405_4413` |
| :--- | :--- |
| Definition 1: Linear lasso & loop program (`def:linear-lassos`, L151–158) | `LinearTransition`, `LinearLassoProgram`, `LinearLassoProgram.IsLoopProgram`, `LinearLassoProgram.ofLoop` |
| Definition 2: Infinite execution (`def:nontermination`, L160–163) | `LinearLassoProgram.IsInfiniteExecution` |
| Definition 3: Geometric nontermination argument (`def:nt-argument`, L172–193) | `GeometricNonterminationArgument`, `GeometricNonterminationArgument.exec` |
| Theorem 1: Soundness (`thm:soundness`, L202–228) | `GeometricNonterminationArgument.isInfiniteExecution_exec`, `soundness` |
| Example 1 (`ex:running`, L230–269) | `example1Loop`, `example1Program`, `example1Arg`, `example1_isInfiniteExecution`, `example1_exec_succ` (see Formalization Notes) |
| Example 2 (`ex:difficult`, L286–298) | `example2Loop`, `example2Program`, `example2_has_infiniteExecution`, `example2_no_geometricArgument` |
| Section 4: Bounded execution & Lemma 1 (`lem:fixed-point`, L308–365) | `LinearLassoProgram.IsBoundedExecution`, `LinearLassoProgram.IsBoundedExecutionWithNorm`, `fixedPoint_iff_exists_boundedExecution`, `fixedPoint_iff_exists_boundedExecutionWithNorm` |
| Section 4: Corollary (L370–382) | `GeometricNonterminationArgument.ofFixedPoint`, `exists_geometricArgument_of_boundedExecution`, `exists_geometricArgument_of_boundedExecutionWithNorm` |
| Example 3 (`ex:strict`, L387–402) | `example3StrictRel`, `example3_has_boundedExecution`, `example3_no_fixedPoint`, `example3_zero_mem_closure` |
| Subsection 5.1: Recurrence set & Lemma (L416–445) | `LinearLassoProgram.IsRecurrenceSet`, `LinearLassoProgram.IsRecurrenceSet.exists_infiniteExecution`, `GeometricNonterminationArgument.orbitSet`, `GeometricNonterminationArgument.isRecurrenceSet_orbitSet` (see Formalization Notes) |
| Subsection 5.1: Polyhedral recurrence set (L447–456) | `orthSubmodule`, `exists_orthSpan`, `GeometricNonterminationArgument.rayPolyhedron`, `GeometricNonterminationArgument.isConvexPolyhedron_rayPolyhedron`, `GeometricNonterminationArgument.isRecurrenceSet_rayPolyhedron`, `GeometricNonterminationArgument.exists_polyhedral_recurrenceSet`, `GeometricNonterminationArgument.boundedRayPolyhedron`, `GeometricNonterminationArgument.isRecurrenceSet_boundedRayPolyhedron` (see Formalization Notes) |
| Subsection 5.2: Integers vs. Reals (L461–466) | `IsIntegerState`, `integer_soundness`, `integer_params_of_integer_exec`, `exists_real_nonterminating_int_terminating` |

## Formalization Notes

Three minor statement discrepancies in `arXiv:1405.4413` (`main.tex`) were identified and resolved during formalization; each is documented with a compiling counterexample theorem and the corresponding repaired statement under standard Lean axioms.

1. **Example 1 printed matrix vs. pseudocode and witness (`main.tex:230–269`, `ex:running`)**:
   The matrix inequality printed at `main.tex:243–256` writes `-a ≤ 7` (rather than `-a ≤ -7` for `a ≥ 7`) and `-a + b' ≤ 1`, `a - b' ≤ 1` (referencing pre-state `a` with `+1` on the last row rather than post-`a := b` value `b` with `-1`). Consequently, the claimed tuple `x₁ = (7, 8), y = (1, 1)` fails the `(point)` condition on row 4 of the printed matrix (`-7 + 9 = 2 > 1`), proved in `example1_printed_point_fails`, and the printed matrix also accepts guard-violating states such as `(0, 0) → (0, 0)` (`example1_printed_allows_guard_violation`). Under the sequential semantics of the pseudocode `while (a ≥ 7): a := b; b := a + 1` (`a ≥ 7 ∧ a' = b ∧ b' = b + 1`), modeled by `example1Loop`, the tuple `example1Arg` with `x₀ = x₁ = (7, 8)`, `y = (1, 1)`, `λ = 1` is a valid geometric nontermination argument generating the exact displayed execution `(7, 8), (7, 8), (8, 9), (9, 10), …` (`example1_isInfiniteExecution`, `example1_exec_succ`).

2. **Recurrence-set Lemma upper summation index (`main.tex:432–445`)**:
   In Subsection 5.1, the displayed formulas at `main.tex:419` and `main.tex:421` write `LOOP` for `STEM` and omit `x' ∈ S`, while the accompanying prose (`main.tex:418,420`) states the standard recurrence-set definition formalized in `LinearLassoProgram.IsRecurrenceSet`. In the Lemma at `main.tex:437`, the literal set `S = {x₁ + ∑_{i=0}^t λ^i y | t ∈ ℕ}` begins at `x₁ + y` rather than `x₁` (just as in the index shift at `main.tex:216`), so when `y ≠ 0` the state `x₁` is excluded and `S` need not intersect the range of `STEM`; this is witnessed by `literalOrbitSet_not_always_recurrenceSet`. Using the standard `t`-term geometric sum `N.orbitSet = {x₁ + ∑_{i ∈ range t} λ^i y | t ∈ ℕ}` (which includes `x₁` at `t = 0`), the lemma holds in full generality (`GeometricNonterminationArgument.isRecurrenceSet_orbitSet`).

3. **Polyhedral recurrence set upper bound for `λ < 1` (`main.tex:447–456`)**:
   The parenthetical inequality at `main.tex:455`, `yᵀ(x - x₁) ≤ yᵀ(x₁ + (1 - λ)⁻¹ y)`, retains an extra `yᵀ x₁` term on the right-hand side; when `yᵀ x₁ + (1 - λ)⁻¹ ‖y‖² < 0`, the resulting polyhedron is empty and therefore not a recurrence set (`literalBoundedRayPolyhedron_not_always_recurrenceSet`). Two repaired statements hold under standard Lean axioms: (a) the unbounded ray polyhedron `N.rayPolyhedron z` is already a convex polyhedral recurrence set for all `λ > 0`, including `λ < 1` (`GeometricNonterminationArgument.isRecurrenceSet_rayPolyhedron`, `GeometricNonterminationArgument.exists_polyhedral_recurrenceSet`), and (b) when `λ < 1`, imposing the shifted upper bound `yᵀ(x - x₁) ≤ yᵀ((1 - λ)⁻¹ y)` yields a bounded convex polyhedral recurrence set (`GeometricNonterminationArgument.isConvexPolyhedron_boundedRayPolyhedron`, `GeometricNonterminationArgument.isRecurrenceSet_boundedRayPolyhedron`).

*(Proof note on Lemma 1, `main.tex:318–365`: the statement of Lemma 1 is true as stated. In the proof at `main.tex:339–341`, the bound `|z_k - z_{k+1}| ≤ 2d / (k + 1) → 0` alone does not imply that `(z_k)` is Cauchy; our proof instead uses boundedness of `(z_k)` and compactness of closed balls in `ℝ^n` to extract a convergent subsequence `z_{φ(j)} → z*`, combining it with `|z_{φ(j)} - z_{φ(j)+1}| → 0` to conclude `(z*, z*) ∈ LOOP`.)*
