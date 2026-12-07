# Formalization of `arXiv:1407.0537v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of:

- **Title**: *The boundary value problem for second order ordinary linear differential equations with variable coefficients*
- **Authors**: Aliaskar Tungatarov, S. A. Abdymanapov, D. K. Akhmed-Zaki
- **Source version**: `arXiv:1407.0537v1` (`math.GM`, submitted 2014-06-27)
- **Namespace**: `Papers.arxiv_1407_0537`

## Source & Attribution

- **Original work**: Aliaskar Tungatarov, S. A. Abdymanapov, D. K. Akhmed-Zaki, *"The boundary value problem for second order ordinary linear differential equations with variable coefficients"*, `arXiv:1407.0537v1` (<https://arxiv.org/abs/1407.0537>).
- **Copyright & License**: Copyright (c) 2014 the author(s), licensed under **CC BY 3.0** (<https://creativecommons.org/licenses/by/3.0/>; legal code: <https://creativecommons.org/licenses/by/3.0/legalcode>). The original work is provided without warranties (see Sections 5–6 of the CC BY 3.0 legal code).
- **Modifications**: Mathematical definitions, intermediate estimates, integral identities, and main theorems translated and formalized in Lean 4 (AI-generated formalization) inside `Papers/arxiv_1407_0537/`; no endorsement by or affiliation with the original authors is implied.

## Formalization Notes

The notes below record four minor typographical, sign, and convention discrepancies in the compiled source `main.tex` (`arXiv:1407.0537v1`, using compiled equation numbers `(1)`–`(18)`), together with the amended formulations and compiling counterexamples in [`BoundaryValueProblem.lean`](Papers/arxiv_1407_0537/BoundaryValueProblem.lean).

### 1. Sign of $g(x)$ and $F(x)$ in Equations `(5)`–`(9)` and `(12)` (`main.tex:111, 115, 145, 150, 178`)

- **Source statement**: Integrating $u''(x) + a(x) u(x) = f(x)$ on $[y, x_1]$ gives $u'(x_1) - u'(y) = \int_y^{x_1} (f(t) - a(t) u(t))\,dt$, i.e. $u'(y) = u'(x_1) + \int_y^{x_1} a(t) u(t)\,dt - \int_y^{x_1} f(t)\,dt$. Integrating again on $[0, x]$ yields
  $$u(x) = (Bu)(x) - g(x) + u'(x_1) x + u(0), \qquad g(x) = \int_0^x \int_y^{x_1} f(t)\,dt\,dy,$$
  and therefore $F(x) = -\sum_{k=0}^\infty (B^k g)(x)$ in `(12)`. In `main.tex`, equations `(5)`–`(9)` (`main.tex:111, 119, 129, 140, 145, 150–151`, with $g(x)$ defined at `main.tex:115`) and the definition of $F(x)$ following `(12)` (`main.tex:178`) are printed with $+g(x)$ and $+F(x) = +\sum_{k=0}^\infty (B^k g)(x)$, which instead satisfies $F''(x) + a(x) F(x) = -f(x)$ (whereas equations `(14)` at `main.tex:191–194` and `(16)` at `main.tex:199` already use the consistent signs $F'(x) = -\int_x^{x_1} f(t)\,dt + \int_x^{x_1} a(t) F(t)\,dt$ and $F''(x) = f(x) - a(x) F(x)$).
- **Formalized repair & counterexample**:
  - [`partSolF`](Papers/arxiv_1407_0537/SeriesBounds.lean) defines $F(x) = -\sum_{k=0}^\infty (B^k g)(x)$, and [`eq1Sol_integral_eq`](Papers/arxiv_1407_0537/IntegralEqs.lean), [`eq1Sol_iter_integral_eq`](Papers/arxiv_1407_0537/IntegralEqs.lean), and [`partSolF_isEq1Sol`](Papers/arxiv_1407_0537/IntegralEqs.lean) prove `(5)`, `(9)`, and `(16)` ($F'' + a F = f$).
  - [`errata_sign_counterexample`](Papers/arxiv_1407_0537/BoundaryValueProblem.lean) proves that for $a \equiv 0$, $f \equiv 1$, and $x_1 = 1$, the positive sum $g_+(x) = +\sum_{k=0}^\infty (B^k g)(x) = x - x^2 / 2$ satisfies $g_+''(1/2) = -1 \neq 1 = f(1/2)$.

### 2. Missing Factor of $x$ (or $x_1$) in the First Estimate of `(13)` (`main.tex:182`)

- **Source statement**: The first inequality of equation `(13)` (`main.tex:182`) states
  $$|I_1(x)| \le \frac{2}{2 - |a|_0 x_1^2}.$$
  Because $I_1(x) = x + \sum_{k=1}^\infty a_k(x)$ has leading term $x$ (and $|a_k(x)| \le x (|a|_0 x_1^2 / 2)^k$), the numerator scales linearly with $x \in [0, x_1]$ rather than being dimensionless $2$.
- **Formalized repair & counterexample**:
  - [`abs_fundSol1_le`](Papers/arxiv_1407_0537/SeriesBounds.lean) proves $|I_1(x)| \le \frac{2 x}{2 - |a|_0 x_1^2} \le \frac{2 x_1}{2 - |a|_0 x_1^2}$ for all $x \in [0, x_1]$.
  - [`errata_bound13_counterexample`](Papers/arxiv_1407_0537/BoundaryValueProblem.lean) proves that for $a \equiv 0$ and $x_1 = 2$ (where $|a|_0 x_1^2 = 0 < 2$), $I_1(2) = 2 > 1 = \frac{2}{2 - |a|_0 x_1^2}$.

### 3. Non-Strict (`≤`) vs. Strict (`<`) Inequalities in Equations `(11)` and `(13)` (`main.tex:162–163, 183`)

- **Source statement**: Equation `(11)` (`main.tex:162–163`) and the second estimate of equation `(13)` (`main.tex:183–184`) write strict inequalities (`<`) for all $x \in [0, x_1]$, namely $|a_k(x)| < \frac{|a|_0^k x_1^{2k}}{2^k} x$, $|b_k(x)| < \frac{2 |a|_0^k x_1^{2k}}{2^k}$, and $|I_2(x)| < \frac{2 + |a|_0 x_1^2}{2 - |a|_0 x_1^2}$ (note that equation `(10)` at `main.tex:158–160` and the $|I_1(x)|$ and $|F(x)|$ estimates of `(13)` at `main.tex:182, 184–185` already use non-strict $\le$). At $x = 0$ (even for nonzero $a$), $|a_k(0)| = 0$ hits equality, and when $a \equiv 0$, $|b_k(x)| = 0$ and $|I_2(x)| = 1 = \frac{2 + |a|_0 x_1^2}{2 - |a|_0 x_1^2}$.
- **Formalized repair & counterexample**:
  - [`abs_seqA_le`](Papers/arxiv_1407_0537/SeriesBounds.lean), [`abs_seqB_le`](Papers/arxiv_1407_0537/SeriesBounds.lean), and [`abs_fundSol2_le`](Papers/arxiv_1407_0537/SeriesBounds.lean) (alongside [`abs_fundSol1_le`](Papers/arxiv_1407_0537/SeriesBounds.lean) and [`abs_partSolF_le`](Papers/arxiv_1407_0537/SeriesBounds.lean)) state these bounds with `≤` on $[0, x_1]$.
  - [`errata_strict_ineq_counterexample`](Papers/arxiv_1407_0537/BoundaryValueProblem.lean) proves that for $a \equiv 0$ and $x_1 = 1$, $|a_1(0)| = 0$ and $|I_2(0)| = 1 = \frac{2 + |a|_0 x_1^2}{2 - |a|_0 x_1^2}$.

### 4. Zero-Coefficient Edge Case in Smallness Condition `(3)` (`main.tex:88–89`)

- **Source statement**: Equation `(3)` (`main.tex:88–89`) writes the smallness condition as $x_1 < \sqrt{2 / |a|_0}$, with the standard convention that the condition holds automatically when $|a|_0 = 0$ (consistent with the denominator $2 - |a|_0 x_1^2 > 0$ in equation `(13)` at `main.tex:182–185`). To avoid Lean's totalized real division by zero (`2 / 0 = 0`), the formalization states this condition in the equivalent polynomial form $|a|_0 x_1^2 < 2$.
- **Formalization**:
  - [`SmallnessCond`](Papers/arxiv_1407_0537/Defs.lean) is defined as `essSupNormOn x₁ a * x₁ ^ 2 < 2`, and [`smallnessCond_iff_lt_sqrt`](Papers/arxiv_1407_0537/Defs.lean) proves its equivalence with $x_1 < \sqrt{2 / |a|_0}$ whenever $0 < x_1$ and $0 < |a|_0$.

## Mathematical Content & File Layout

All declarations are isolated inside `namespace Papers.arxiv_1407_0537` and re-exported by [`Papers/arxiv_1407_0537.lean`](Papers/arxiv_1407_0537/):

1. **[`Defs.lean`](Papers/arxiv_1407_0537/Defs.lean)**:
   - Space $S[0, x_1]$ of measurable essentially bounded functions (`InLInfOn`), essential supremum norm $|f|_0$ (`essSupNormOn`), supremum norm $|f|_1$ on $[0, x_1]$ (`supNormOn`), and the smallness hypothesis `(3)`, $|a|_0 x_1^2 < 2$ (`SmallnessCond`, equivalent to $x_1 < \sqrt{2 / |a|_0}$ when $0 < x_1$ and $0 < |a|_0$ in `smallnessCond_iff_lt_sqrt`).
   - Solution space `(2)`, $W_\infty^2[0, x_1] \cap C^1[0, x_1]$ (`InWInf2C1`), second-order linear ODE `(1)`, $u''(x) + a(x) u(x) = f(x)$ (`IsEq1Sol`), and boundary-value Problem D `(4)` (`IsProblemDSol`: $u(0) = \alpha$, $u'(x_1) = \beta$).
   - Volterra-type double-integral operator $(Bu)(x) = \int_0^x \int_y^{x_1} a(t) u(t)\,dt\,dy$ (`intOpB`), iterates $B^k u$ (`iterIntOpB`), inhomogeneous term $g(x) = \int_0^x \int_y^{x_1} f(t)\,dt\,dy$ (`inhomTermG`), and coefficient sequences $a_k(x)$ (`seqA`) and $b_k(x)$ (`seqB`).
2. **[`SeriesBounds.lean`](Papers/arxiv_1407_0537/SeriesBounds.lean)**:
   - Contraction ratio $|a|_0 x_1^2 / 2$ (`contractionRatio`), sharp and interval-uniform operator bounds `(10)` (`abs_iterIntOpB_le_sharp`, `abs_iterIntOpB_le`), and sequence bounds `(11)` (`abs_seqA_le`, `abs_seqB_le_sharp`, `abs_seqB_le`).
   - Uniform convergence on $[0, x_1]$ (`tendstoUniformlyOn_seqA`, `tendstoUniformlyOn_seqB`, `tendstoUniformlyOn_iterIntOpB_g`), continuity (`continuousOn_fundSol1`, `continuousOn_fundSol2`, `continuousOn_partSolF`), and a priori estimates `(13)` (`abs_fundSol1_le`, `abs_fundSol2_le`, `abs_partSolF_le`) for the fundamental solutions $I_1(x)$, $I_2(x)$, the particular solution $F(x)$, and the general solution `(12)`, $u(x) = c_1 I_1(x) + c_2 I_2(x) + F(x)$ (`generalSol`).
3. **[`IntegralEqs.lean`](Papers/arxiv_1407_0537/IntegralEqs.lean)**:
   - Linearity of $B$ and $B^k$, integral equation `(5)` (`eq1Sol_integral_eq`), iterated integral expansion `(9)` (`eq1Sol_iter_integral_eq`), and convergence of the representation `(12)`, $u(x) = u'(x_1) I_1(x) + u(0) I_2(x) + F(x)$, for every solution in $W_\infty^2[0, x_1] \cap C^1[0, x_1]$ (`eq1Sol_eq_generalSol`).
   - Integral fixed-point identities for $I_1, I_2, F$, first-derivative formulas `(14)` (`hasDerivWithinAt_fundSol1`, `hasDerivWithinAt_fundSol2`, `hasDerivWithinAt_partSolF`), boundary values `(17)` (`boundary_values_17`), and verification of the differential equations `(15)`–`(16)` (`fundSol1_isEq1Sol`, `fundSol2_isEq1Sol`, `partSolF_isEq1Sol`, `generalSol_isEq1Sol`).
4. **[`BoundaryValueProblem.lean`](Papers/arxiv_1407_0537/BoundaryValueProblem.lean)**:
   - Wronskian $W(x) = I_1(x) I_2'(x) - I_1'(x) I_2(x) = -I_2(x_1)$ on $[0, x_1]$ (`wronskian_eq`), linear independence of $(I_1, I_2)$ when $I_2(x_1) \neq 0$ (`fundSol_linearIndependent`), and proof that $|a|_0 x_1^2 < 2$ implies $I_2(x_1) \neq 0$ (`fundSol2_end_ne_zero`).
   - **Theorem 2.1** (`general_solution_theorem`): general solution formula `(12)` and unique representation of all solutions in $W_\infty^2[0, x_1] \cap C^1[0, x_1]$.
   - **Theorem 3.1** (`problemD_solution_theorem`): unique solvability of Problem D via formula `(18)`, $u(x) = \beta I_1(x) + \alpha I_2(x) + F(x)$.
   - **Remark 3.1** (`continuous_coeff_contDiff2`): $C^2[0, x_1]$ regularity and pointwise satisfaction of $u''(x) + a(x) u(x) = f(x)$ on $(0, x_1)$ when $a, f \in C[0, x_1]$.
   - Intended-domain non-vacuity example (`problemD_nonzero_coeff_example`) and compiling formalization notes counterexamples (`errata_sign_counterexample`, `errata_bound13_counterexample`, `errata_strict_ineq_counterexample`).

## Formalization Context

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Four minor typographical, sign, and convention adjustments relative to `arXiv:1407.0537v1` are documented with compiling counterexamples in `## Formalization Notes`:
1. The sign of $g(x) = \int_0^x \int_y^{x_1} f(t)\,dt\,dy$ in equations `(5)`–`(9)` and of $F(x)$ in equation `(12)` is `-` rather than `+` (matching equations `(1)`, `(14)`, and `(16)`).
2. The first bound in equation `(13)` carries a factor of $x$ (or $x_1$) in the numerator: $|I_1(x)| \le \frac{2x}{2 - |a|_0 x_1^2} \le \frac{2 x_1}{2 - |a|_0 x_1^2}$.
3. The strict inequalities in equation `(11)` and the $|I_2(x)|$ estimate of equation `(13)` are stated as non-strict (`≤`) so they remain valid at $x = 0$ and $a = 0$.
4. The smallness condition `(3)` is stated equivalently as $|a|_0 x_1^2 < 2$ (avoiding division by $|a|_0 = 0$).
