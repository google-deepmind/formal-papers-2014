# Jacob's Ladders and Invariant Set of Constraints for Reversely Iterated Integrals (`arXiv:1412.2941v1`)

## Formalization Notes

The following minor typographical misprints appear in the compiled source `main.tex` (`arXiv:1412.2941v1`, submitted 2014-12-09) and are resolved in the formalization using the mathematically intended indices established elsewhere in the paper:

1. **Typographical index in Equation `(3.9)` (`main.tex`, line 474)**:
   - *Source statement*: The general matrix entry in Equation `(3.9)` is printed with upper integration limit `\overset{s}{\wideparen{\overset{p-2}{T}+g}}` for $p = s + 1, \dots, k$ and $s = 1, \dots, k - 1$.
   - *Discrepancy & resolution*: Consistent with the derivation in Equation `(3.7)` (lines 446–455), the explicit rows in Equation `(3.10)` (lines 482–502), the extended matrix in Equation `(4.1)` (lines 533–553), and Equation `(4.2)` (line 562), the intended upper limit for entry $(p, s)$ is $\overset{s}{\wideparen{\overset{p-s}{T}+g}}$ (with $p - 2$ appearing only in the $s = 2$ column). `reverselyIteratedEnergy` uses $\overset{s}{\wideparen{\overset{p-s}{T}+g}}$, for which `reverselyIteratedEnergy_eq` proves the claimed value $g$.

2. **Typographical index in row $p = 3$ of Equation `(3.10)` (`main.tex`, line 485)**:
   - *Source statement*: The second integral in row $p = 3$ ($s = 2$) is printed as `\int_{\overset{3}{T}}^{\overset{2}{\wideparen{\overset{2}{T}+g}}}\prod_{0}^{1}`.
   - *Discrepancy & resolution*: With upper limit $\overset{2}{\wideparen{\overset{2}{T}+g}}$, the integral evaluates to $(\overset{2}{T} - \overset{1}{T}) + g > g$ (`reverselyIteratedEnergy_row3_col2_misprint_gt` in `Papers/arxiv-1412.2941/IteratedEnergy.lean`, instantiated on `modelJacobsLadder` via `isJacobsLadder_modelJacobsLadder`). Consistent with Equation `(3.7)` (line 446, $p = 3$) and Equation `(4.1)` (line 540), the intended upper limit is $\overset{2}{\wideparen{\overset{1}{T}+g}}$ ($\overset{s}{\wideparen{\overset{p-s}{T}+g}}$ for $p = 3, s = 2$), for which `local_equalities_theorem` proves equality with $g$.

3. **Domain and differential labels in Appendix A.2 (`main.tex`, lines 649 and 652)**:
   - *Source statement*: The iterated integral in Remark 12 is printed as
     $$\int_{(\mathbb{R}^+_0)^n} \left\{ \int_{\mathbb{R}^+_0} \prod_{l=1}^n \cos(\omega_l x_l) \left[ \int_{\overset{k}{T}}^{\overset{k}{\wideparen{T+\prod\exp(-x_l^2/2)}}} \prod_{r=0}^{k-1} \tilde{Z}^2[\varphi_1^r(t)]\,\mathrm{d}t \right] \mathrm{d}\omega_1\dots\mathrm{d}\omega_n \right\} \mathrm{d}x_1\dots\mathrm{d}\omega_n = \left(\frac{\pi}{2}\right)^n.$$
   - *Discrepancy & resolution*: The inner domain is $(\mathbb{R}_{\ge 0})^n$ (matching the $n$-fold product $\prod_{l=1}^n \cos(\omega_l x_l) \exp(-x_l^2/2)$), and the integration variables are $x = (x_1, \dots, x_n) \in (\mathbb{R}_{\ge 0})^n$ for the inner integral and $\omega = (\omega_1, \dots, \omega_n) \in (\mathbb{R}_{\ge 0})^n$ for the outer integral. `nFold_gaussian_cosine_chain_integral` in `Papers/arxiv-1412.2941/Applications.lean` formalizes this iterated integral over `halfSpaceProdMeasure n` and proves the exact value $(\pi / 2)^n$.

## Source & Attribution

- **Title**: *Jacob's ladders and invariant set of constraints for the reversely iterated integrals (energies) in the theory of the Riemann zeta-function*
- **Author(s)**: Jan Moser
- **Copyright**: Copyright © 2014 Jan Moser (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1412.2941 (`arXiv:1412.2941v1`); arXiv math.CA (2014), submitted 2014-12-09
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This formalization covers all definitions, intermediate lemmas, main theorems, corollaries, and appendix applications of Jan Moser's paper (`main.tex`, `arXiv:1412.2941v1`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms:

- **Primary signal, nonlinear integral equation, and reverse iterations (`Papers/arxiv-1412.2941/ReverseIteration.lean`)**:
  - `primarySignal` ($Z(t)$, represented via Mathlib's `hardyZ`), `primarySignalSq` ($Z^2(t) = \lVert \zeta(1/2 + it) \rVert^2$), and `rescaledSquaredSignal` ($\tilde{Z}^2(t) = \mathrm{d}\varphi_1(t)/\mathrm{d}t$).
  - `moserNonlinearIntegralLHS`, `moserNonlinearIntegralRHS`, and `exists_moser_nonlinear_integral_solution` proving existence of solutions to Moser's nonlinear integral equation $\int_0^{\mu(y)} Z^2(t) e^{-2t/y}\,\mathrm{d}t = \int_0^T Z^2(t)\,\mathrm{d}t$ via continuity of `hardyZ` and the intermediate value theorem.
  - `IsJacobsLadder`, single-step right inverse `revStep`, and $k$-fold reverse iteration `revIter` ($\overset{k}{\wideparen{X}}$), together with strict monotonicity of the reverse-iteration tower (`revIter_lt_revIter_succ`), forward-iterate interval inclusion (`iterate_mem_Icc_of_mem_Icc_revIter`), segment precedence (`revIter_segment_precedes`), and pairwise disjointness of the expanding union $\Delta(T, k, g)$ (`pairwiseDisjoint_disjointSegmentUnion`).
- **Reversely iterated energy matrix, local equalities theorem, and extension (`Papers/arxiv-1412.2941/IteratedEnergy.lean`)**:
  - `iteratedSquaredProduct` ($\prod_{r=0}^{s-1} \tilde{Z}^2[\varphi_1^r(t)]$), `hasDerivAt_iterate_jacobsLadder` (the chain rule $\frac{\mathrm{d}}{\mathrm{d}t}(\varphi_1^s(t)) = \prod_{r=0}^{s-1} \tilde{Z}^2[\varphi_1^r(t)]$), `reverselyIteratedEnergy`, and the fundamental evaluation `reverselyIteratedEnergy_eq`.
  - Non-local energy formulas `nonLocalEnergy_eq` (Eq. `(1.2)`) and `nonLocalEqualities_chain` (Eq. `(2.1)`), asymptotic complementarity `asymptoticComplementarity_of_gap` (Remarks 3–4, Eqs. `(1.6)`–`(1.7)`), and the $o(T / \ln T)$ threshold lemma `exists_threshold_littleO_log` (Eq. `(1.1)`).
  - Section 3 **Theorem** (`local_equalities_theorem`, Eqs. `(3.8)`–`(3.10)`), Section 4 **Corollary** (`extended_equalities_corollary`, Eq. `(4.1)`), translation invariance of the constraint set $S(T, g)$ (`invariantConstraintSet_holds_and_translation_invariant`, Remark 10), and the critical-line $\zeta$-function representation (`zeta_critical_line_constraint_form`, Remark 9, Eq. `(4.2)`).
- **Appendix applications and intended-domain witness (`Papers/arxiv-1412.2941/Applications.lean`)**:
  - Appendix A.1 unbounded division of reversely iterated integrals into $N$ equal parts (`unbounded_equal_division_mul` and `unbounded_equal_division_subinterval`, Eqs. `(A.1)`–`(A.2)`).
  - Appendix A.2 half-line Gaussian cosine Fourier transforms (`halfLine_gaussian_cosine_integral`, `halfLine_gaussian_integral`) and the $n$-fold Gaussian-cosine integral chain (`nFold_gaussian_cosine_chain_integral`, Remark 12).
  - Concrete intended-domain instantiation `modelJacobsLadder` ($t \mapsto t - \sqrt{t}$ on $[4, \infty)$) with `isJacobsLadder_modelJacobsLadder` and `modelJacobsLadder_local_equalities_witness`.

## Module Map

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Entry point | `Papers/arxiv-1412.2941.lean` | Public re-export of all paper modules |
| Sections 1–2 (`(1.3)`–`(1.4)`, `(2.3)`–`(2.9)`, `(3.1)`–`(3.3)`) | `Papers/arxiv-1412.2941/ReverseIteration.lean` | `primarySignal`, `rescaledSquaredSignal`, `exists_moser_nonlinear_integral_solution`, `IsJacobsLadder`, `revIter`, `iterate_mem_Icc_of_mem_Icc_revIter`, `pairwiseDisjoint_disjointSegmentUnion` |
| Sections 1–4 (`(1.1)`–`(1.2)`, `(1.6)`–`(1.7)`, `(2.1)`, `Theorem`, `Corollary`) | `Papers/arxiv-1412.2941/IteratedEnergy.lean` | `iteratedSquaredProduct`, `reverselyIteratedEnergy`, `reverselyIteratedEnergy_eq`, `asymptoticComplementarity_of_gap`, `local_equalities_theorem`, `extended_equalities_corollary`, `invariantConstraintSet_holds_and_translation_invariant`, `zeta_critical_line_constraint_form` |
| Appendix A.1–A.2 (`(A.1)`–`(A.2)`, `Remark 12`) | `Papers/arxiv-1412.2941/Applications.lean` | `unbounded_equal_division_mul`, `unbounded_equal_division_subinterval`, `halfLine_gaussian_cosine_integral`, `nFold_gaussian_cosine_chain_integral`, `modelJacobsLadder`, `isJacobsLadder_modelJacobsLadder` |
