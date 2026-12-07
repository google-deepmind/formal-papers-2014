# Formalization of `arXiv:1408.0242v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mehdi Nadjafikhah and Mehdi Jafari, *Symmetry Reduction of the
Two-Dimensional Ricci Flow Equation* (`arXiv:1408.0242v1`), proved entirely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or `sorry`s.

## Scope & Summary

This formalization covers every compiled mathematical result in Sections 2–5 of
`main.tex`:

- **Section 2 (`LieSymmetries.lean`)**: The two-dimensional Ricci flow PDE
  $u^2 u_t + u_y u_x - u u_{xy} = 0$ (Eq. (2)), the 6-dimensional symmetry Lie algebra
  $\mathfrak{g} \cong \mathrm{aff}(1)^3$ built on the canonical carrier
  `Fin 3 → TauCeti.LieAlgebra.AffineLine ℝ`, the full $6 \times 6$ commutator Table 1 (both
  abstractly and as concrete vector-field commutators on $\mathbb{R}^4$), the six exponentiated
  one-parameter symmetry groups $g_1(s), \dots, g_6(s)$ (Eq. (4)) with flow ODE verification,
  **Theorem 2.1** (invariance of `C²` solutions under all six actions), and a non-constant
  global solution witness.
- **Section 3 (`OptimalSystem.lean`)**: The adjoint representation $\mathrm{Ad}(\exp(s X_i))$
  (Eq. (6), Table 2, matrices $M_1^s, \dots, M_6^s$), verification against `TauCeti.expAd` and
  infinitesimal generator ODEs, the adjoint automorphism subgroup `adjointAutGroup`,
  completeness of the 8-family list in **Theorem 3.1** (Eq. (7)), formal counterexamples to
  literal optimality of Family (8), and exact optimality of the repaired one-dimensional optimal
  system (using `IsOptimalOneDimSystem` and `IsOptimalSubalgebraSystem`).
- **Section 4 (`SimilarityReductions.lean`)**: The worked example Eq. (10)–(12) and all 9 rows
  of **Table 3** (verification of all 27 invariants, exact factored PDE reduction identities,
  and `IsReducedPDESolution → IsRicciFlow2DSolution` lifting theorems).
- **Section 5 (`ODEReductions1.lean`, `ODEReductions2.lean`, `InvariantSolutions1.lean`,
  `InvariantSolutions2.lean`)**: All 25 entries ($\mathcal{A}_1^1$ through $\mathcal{A}_9^2$) of
  **Table 4** (invariants, exact factored PDE-to-ODE reductions, and lifting theorems) and
  **Table 5** (verification that every column-2 ODE solution solves its Table 4 ODE and lifts
  to a `C²` classical solution of the 2D Ricci flow PDE matching column 3).

Four locally repairable discrepancies were identified in `arXiv:1408.0242v1` (Family (8) of
Theorem 3.1, the reduced ODEs for $\mathcal{A}_4^2$ and $\mathcal{A}_5^3$ in Table 4, and the
$a = 1$ log substitution in Table 5 column 3 for $\mathcal{A}_3^1$, $\mathcal{A}_4^1$, and
$\mathcal{A}_4^2$). For each discrepancy, we commit both a formal counterexample theorem under
standard Lean axioms and complete proofs of the sharp repair and all downstream solutions; see
[Formalization Notes](#formalization-notes) for exact citations and theorem names. (Note also that for
$\mathcal{A}_3^2$ in Table 5, both the paper's literal $a = 1$ expression
$\frac{c_2}{x^2}(y/x)^{c_1}$ and the general-$a$ back-substitution satisfy Eq. (2); both are
proved in `InvariantSolutions1.lean`.)

## Module Map

- `Papers/arxiv_1408_0242/Defs.lean`: Partial derivative operators, `ricciFlow2DOp`, `C²`
  solution predicates (`IsRicciFlow2DSolution`, `IsReducedPDESolution`, `IsReducedODESolution`),
  canonical `RicciFlowLieAlgebra`, basis `genX`/`ricciFlowBasis`, vector fields `vfX`, and
  one-parameter groups `symGroup`.
- `Papers/arxiv_1408_0242/ChainRules.lean`: Schwarz symmetry (`partialXY_eq_partialYX`,
  `partialZW_eq_partialWZ`), local solution congruence (`IsRicciFlow2DSolution.congr`), and
  general `C²` chain rules for similarity ansätze.
- `Papers/arxiv_1408_0242/LieSymmetries.lean`: Section 2 (Table 1, Eq. (4), Theorem 2.1, and
  non-vacuity).
- `Papers/arxiv_1408_0242/OptimalSystem.lean`: Section 3 (Table 2, `M₁^s..M₆^s`, Theorem 3.1
  completeness, Formalization Note 1 disproofs, and repaired optimal system).
- `Papers/arxiv_1408_0242/SimilarityReductions.lean`: Section 4 (Eq. (10)–(12) and all 9 rows of
  Table 3).
- `Papers/arxiv_1408_0242/ODEReductions1.lean`: Section 5, Table 4 rows 1–4 (`A^1_1`–`A^2_4`)
  and Formalization Note 2 disproof/repair.
- `Papers/arxiv_1408_0242/ODEReductions2.lean`: Section 5, Table 4 rows 5–9 (`A^1_5`–`A^2_9`)
  and Formalization Note 3 disproof/repair.
- `Papers/arxiv_1408_0242/InvariantSolutions1.lean`: Section 5, Table 5 rows 1–4
  (`A^1_1`–`A^2_4`) and Formalization Note 4 disproofs/repairs.
- `Papers/arxiv_1408_0242/InvariantSolutions2.lean`: Section 5, Table 5 rows 5–9
  (`A^1_5`–`A^2_9`).

## Correspondence Table

| Paper Result | TeX Location | Lean Declaration(s) |
| :--- | :--- | :--- |
| Eq. (2): 2D Ricci flow PDE | `main.tex:56-58` | `Papers.arxiv_1408_0242.ricciFlow2DOp`, `IsRicciFlow2DSolution` |
| Eq. (3) & Table 1: Symmetry Lie algebra | `main.tex:60-84` | `Papers.arxiv_1408_0242.genX`, `vfX`, `lie_genX_table`, `vfApply_vfX_commutator_table` |
| Eq. (4): One-parameter symmetry groups | `main.tex:87-90` | `Papers.arxiv_1408_0242.symGroup`, `symGroup_zero`, `symGroup_add`, `hasDerivAt_symGroup` |
| **Theorem 2.1**: Symmetry invariance of solutions | `main.tex:92-100` | `Papers.arxiv_1408_0242.theorem_2_1_univ`, `theorem_2_1_g1`–`theorem_2_1_g6` |
| Eq. (6) & Table 2: Adjoint representation & matrices | `main.tex:106-130`, `151-180` | `Papers.arxiv_1408_0242.adAut`, `adAut_genX_table`, `adAut_eq_expAd`, `toMatrix_adAut` |
| **Theorem 3.1** (Eq. (7)): 1D optimal system | `main.tex:132-142` | `Papers.arxiv_1408_0242.isOptimalOneDimSystem_repairedOptimalSet`, `isOptimalSubalgebraSystem_repairedOptimalSet`, `forall_ne_zero_exists_mem_paperOptimalSet`, `not_isOptimalOneDimSystem_paperOptimalSet` |
| Eq. (10)–(12) & Table 3: Similarity reductions | `main.tex:211-267` | `Papers.arxiv_1408_0242.workedExample_ricciFlow2DOp`, `table3_row1_invariants`–`table3_row9_solution` |
| Table 4: 25 reduced ODEs | `main.tex:287-334` | `Papers.arxiv_1408_0242.table4_A1_1_reduction`–`table4_A2_9_solution` |
| Table 5: 25 group-invariant solutions | `main.tex:337-401` | `Papers.arxiv_1408_0242.table5_A1_1_solution`–`table5_A2_4_solution`, `isRicciFlow2DSolution_u_A1_5`–`isRicciFlow2DSolution_u_A2_9` |

## Source & Attribution

- **Title**: *Symmetry Reduction of the Two-Dimensional Ricci Flow Equation*
- **Author(s)**: Mehdi Nadjafikhah, Mehdi Jafari
- **Copyright**: Copyright © 2014 Mehdi Nadjafikhah, Mehdi Jafari (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1408.0242 (`arXiv:1408.0242v1`); DOI: https://doi.org/10.1155/2013/373701; Geometry, Volume 2013, Article ID 373701 (2013)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This section records four locally repairable discrepancies identified during the formalization of
Mehdi Nadjafikhah and Mehdi Jafari, *Symmetry Reduction of the Two-Dimensional Ricci Flow
Equation* (`arXiv:1408.0242v1`, `main.tex`). For each item we commit
both a formal counterexample/disproof under standard Lean axioms and a complete formal proof of the
repaired statement and all downstream results.

### 1. Theorem 3.1, Family (8) — Redundancy and Zero Vector in the 1D Optimal System (`main.tex:132-142`)

- **Source statement**: Theorem 3.1 (Eq. (7), `main.tex:136-141`) lists eight
  families as a one-dimensional optimal system for the 6-dimensional symmetry Lie algebra
  $\mathfrak{g}$, with Family (8) stated as
  $$\varepsilon X_1 + c X_2 + \varepsilon' X_3, \qquad \varepsilon, \varepsilon' \in \{-1, 0, 1\},\quad c \in \mathbb{R}.$$
- **Discrepancy**:
  1. Taking $\varepsilon = c = \varepsilon' = 0$ includes the zero vector $0 \in \mathfrak{g}$,
     which does not span a one-dimensional subalgebra.
  2. Even after deleting $0$, Family (8) fails the mutual inequivalence condition of an optimal
     system of one-dimensional subalgebras:
     - Since $\mathrm{Ad}(\exp(s_6 X_6)) X_2 = e^{s_6} X_2$, distinct values of $c$ with the same
       sign lie in the same adjoint orbit; in particular, $X_1 + X_2$ and $X_1 + 2 X_2$ are
       conjugate under $\mathrm{Ad}(\exp(\ln 2 \cdot X_6))$.
     - Since one-dimensional subalgebras are invariant under nonzero scalar multiplication,
       $X_1 + X_3$ and $-X_1 - X_3$ are distinct elements of Family (8) spanning the same
       one-dimensional subalgebra.
  (In addition, the displayed composite adjoint formula in the proof at `main.tex:184-186` writes
  the shift terms on $X_4, X_5, X_6$ rather than on $X_1, X_2, X_3$, and the proof's scaling
  parameters $s_k = \ln|a_j|$ at `main.tex:192-204` omit the minus sign $-\ln|a_j|$.)
- **Formal disproofs**:
  - `Papers.arxiv_1408_0242.zero_mem_paperOptimalSet`
  - `Papers.arxiv_1408_0242.not_isOptimalOneDimSystem_paperOptimalSet`
  - `Papers.arxiv_1408_0242.adAut_5_log_two_conjugates_paperOptimalSet`
  - `Papers.arxiv_1408_0242.neg_same_oneDimSubalgebra_paperOptimalSet`
  - `Papers.arxiv_1408_0242.not_isOptimalOneDimSystem_paperOptimalSet_diff_zero`
- **Sharp repair**: Retain Families (1)–(7) verbatim and replace Family (8) with the 13-element
  irreducible family normalizing the first nonzero coefficient to $+1$ and the remaining
  coefficients to $\{-1, 0, 1\}$:
  $$X_1 + \varepsilon X_2 + \varepsilon' X_3, \qquad X_2 + \varepsilon' X_3, \qquad X_3 \qquad (\varepsilon, \varepsilon' \in \{-1, 0, 1\}).$$
  The exact optimal-system property (spanning and mutual inequivalence) is proved in
  `Papers.arxiv_1408_0242.isOptimalOneDimSystem_repairedOptimalSet` and
  `Papers.arxiv_1408_0242.isOptimalSubalgebraSystem_repairedOptimalSet`, and completeness of the
  paper's original list is proved in
  `Papers.arxiv_1408_0242.forall_ne_zero_exists_mem_paperOptimalSet`.

### 2. Table 4, Row 4, $\mathcal{A}_4^2$ — Sign Errors in the Reduced ODE (`main.tex:308`)

- **Source statement**: For Table 3 Row 4 PDE $f^2 f_w + a(f f_z - z f_z^2 + z f f_{zz}) = 0$
  and invariants $\{s, g\} = \{z, f/w\}$ (ansatz $f(z, w) = w g(z)$), Table 4 prints the reduced
  ODE
  $$g^3 - a(s g'^2 + g g' + s g g'') = 0.$$
- **Discrepancy**: Substituting $f(z, w) = w g(z)$ into Table 3 Row 4 PDE yields
  $$w^2\bigl(g^3 + a(g g' - s g'^2 + s g g'')\bigr) = w^2\bigl(g^3 - a(s g'^2 - g g' - s g g'')\bigr) = 0,$$
  so the signs of $g g'$ and $s g g''$ inside the parenthesized expression are inverted. For
  $a = 1$, the smooth function $g(s) = 2/s$ on $(0, \infty)$ satisfies the printed ODE
  identically, whereas $f(z, w) = 2 w / z$ evaluates the Table 3 Row 4 PDE operator to $8 \neq 0$
  at $(z, w) = (1, 1)$.
- **Formal disproof**: `Papers.arxiv_1408_0242.counterexample_table4_A2_4_paper`
- **Sharp repair**: `Papers.arxiv_1408_0242.odeA24`
  ($g^3 - a(s g'^2 - g g' - s g g'') = 0$), with exact factored reduction and lifting proved in
  `table4_A2_4_reduction` and `table4_A2_4_solution`. The paper's own Table 5 invariant solution
  for $\mathcal{A}_4^2$ solves this repaired ODE (`isReducedODESolution_g_A2_4`).

### 3. Table 4, Row 5, $\mathcal{A}_5^3$ — Spurious Factor $s$ in the Reduced ODE (`main.tex:312`)

- **Source statement**: For Table 3 Row 5 PDE
  $f^2 f_w - f_z^2 - f_w f_z + f f_{zz} + f f_{zw} = 0$ and invariants $\{s, g\} = \{z + w, f\}$
  (ansatz $f(z, w) = g(z + w)$), Table 4 prints the reduced ODE
  $$g^2 g' - 2 g'^2 + 2 s g g'' = 0.$$
- **Discrepancy**: Because $f_z = f_w = g'(s)$ and $f_{zz} = f_{zw} = g''(s)$, substituting
  $f(z, w) = g(z + w)$ directly produces $g^2 g' - 2 g'^2 + 2 g g'' = 0$, with no factor of $s$
  multiplying $2 g g''$. The paper's own Table 5 solution $g(s) = 2 e^s / (e^s - 1)$
  ($c_1 = 1, c_2 = 0$) solves the repaired ODE and lifts to a solution of the Table 3 Row 5 PDE
  on $\{z + w > 0\}$, yet evaluates the printed ODE with $2 s g g''$ to a strictly positive value
  at $s = 2$.
- **Formal disproof**: `Papers.arxiv_1408_0242.counterexample_table4_A3_5_paper`
- **Sharp repair**: `Papers.arxiv_1408_0242.odeA35` ($g^2 g' - 2 g'^2 + 2 g g'' = 0$), with
  exact reduction and lifting proved in `table4_A3_5_reduction` and `table4_A3_5_solution`.

### 4. Table 5, Column 3 for $\mathcal{A}_3^1$, $\mathcal{A}_4^1$, $\mathcal{A}_4^2$ — Specialized Back-Substitution (`main.tex:359, 365, 367`)

- **Source statement**: In Table 3 Rows 3 and 4, the first similarity variable is $z = y / x^a$,
  so $\ln z = \ln y - a \ln x$. However, in the "Solution after substituting" column of Table 5
  for $\mathcal{A}_3^1$ (`main.tex:359`), $\mathcal{A}_4^1$ (`main.tex:365`), and
  $\mathcal{A}_4^2$ (`main.tex:367`), the paper writes $\ln(y/x) = \ln y - \ln x$ (the $a = 1$
  specialization) while keeping the general parameter $a$ elsewhere in each formula.
- **Discrepancy**: For $a \neq 1$, the printed third-column formulas do not satisfy the 2D Ricci
  flow PDE (Eq. (2)):
  - $\mathcal{A}_3^1$: at $a = 2, c_1 = 1, c_2 = 0$ and $(x, y, t) = (1, e, 2)$, the PDE residual
    equals $-e^{-3} \neq 0$.
  - $\mathcal{A}_4^1$: at $a = 2, c_1 = 0$ and $(x, y, t) = (1, 1, 1)$, the PDE residual equals
    $-1/2 \neq 0$.
  - $\mathcal{A}_4^2$: at $a = 2, c_1 = 1/2, c_2 = 0$ and $(x, y, t) = (1, 1, 1)$, the PDE
    residual equals $1/2 \neq 0$.
  (When $a = 1$, all three literal formulas agree with the exact back-substitution and satisfy
  Eq. (2).)
- **Formal disproofs**:
  - `Papers.arxiv_1408_0242.counterexample_table5_A1_3_paper`
  - `Papers.arxiv_1408_0242.counterexample_table5_A1_4_paper`
  - `Papers.arxiv_1408_0242.counterexample_table5_A2_4_paper`
- **Sharp repairs**: Replacing $\ln y - \ln x$ (and $\ln(y/x)$) with $\ln y - a \ln x$ yields
  exact `C²` solutions of Eq. (2) for all real $a$ on the natural open domains, proved in
  `table5_A1_3_solution`, `table5_A1_4_solution`, and `table5_A2_4_solution` (together with the
  $a = 1$ literal specializations `table5_A1_3_paper_solution_a_eq_one`,
  `table5_A1_4_paper_solution_a_eq_one`, and `table5_A2_4_paper_solution_a_eq_one`).
