# Counterexample to Comonotone Trigonometric Approximation (`arXiv:1404.6338v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. G. Pleshakov, *"One Counterexample of Comonotone Approximation of $2\pi$-periodic Function on Trigonometric Polynomials"*, `arXiv:1404.6338v1` (25 April 2014).

## Formalization Notes

1. **Definition 2, Equation (12) (`arXiv:1404.6338v1`, lines 274–285 of `main.tex`) — Omitted factor $b$ in the right boundary interval $[\overline{M}b, \pi]$ of the left $b$-trough $K_{l,b}$**:
   - **Printed statement**: In Definition 2, the left $b$-trough $K_{l,b}(x)$ is defined as a $2\pi$-periodic function in $\mathbb{C}^{(4)}$ satisfying $0 \le K_{l,b}(x) \le 1$ on $\mathbb{R}$,
     $$K_{l,b}(x) := \begin{cases} 0, & \text{if } -b \le x \le \frac{\overline{M}b}{2}, \\ 1, & \text{if } x \in [-\pi, -2b] \cup [\overline{M}, \pi]. \end{cases}$$
   - **Note**: In Section 1 (line 179 of `main.tex`), $\overline{M}$ is defined by
     $$\overline{M} := 2 + \pi^3 \sqrt{\frac{M \tilde{M}}{m \tilde{m}}}.$$
     Since $0 < m \le M$ and $0 < \tilde{m} \le \tilde{M}$ for every alternation grid $Y \in \mathbb{Y}_{2s}$, one always has $\overline{M} \ge 2 + \pi^3 > \pi$ (formalized in [`pi_lt_gridMbar`](Papers/arxiv_1404_6338/JacksonKernel.lean)). Consequently, the printed interval $[\overline{M}, \pi]$ is empty, leaving $K_{l,b}(x)$ unconstrained on $[\overline{M}b, \pi]$ apart from $0 \le K_{l,b}(x) \le 1$.
     - Because $K_{l,b}$ is unconstrained on $[\overline{M}b, \pi]$, one can suppress $K_{l,b}$ on a subinterval of $[\overline{M}b, \pi]$ where the integrand of Lemma 4 is strictly negative, making the integral in Lemma 4 strictly positive (contradicting the $< 0$ inequality in Lemma 4) and causing $K_b(x) = \gamma_b K_{r,b}(x) + (1 - \gamma_b) K_{l,b}(x) = \gamma_b < 1$ at points $x \in (\overline{M}b, \pi]$ (contradicting $K_b(x) = 1$ on $\overline{M}b < |x| \le \pi$ in Lemma 5).
     - Symmetry with the right $b$-trough $K_{r,b}$ (defined on $[-\pi, -\overline{M}b] \cup [2b, \pi]$) and the statement and proof of Lemma 5 confirm that the intended second interval is $[\overline{M}b, \pi]$.
   - **Compiled Lean counterexample**: Formalized on the concrete normalized 4-node alternation grid [`erratumGrid`](Papers/arxiv_1404_6338/Definition2Erratum.lean) $\in \mathbb{Y}_4$ ($s = 2$, $i_0 = 3$, [`isNormalizedGrid_erratumGrid`](Papers/arxiv_1404_6338/Definition2Erratum.lean)) in [`counterexample_literal_lemma4_and_lemma5`](Papers/arxiv_1404_6338/Definition2Erratum.lean), which constructs $0 < b < \pi / (2 N \overline{M})$ and a smooth $2\pi$-periodic cutoff $K$ satisfying every condition of the literal definition [`IsLeftTroughLiteral`](Papers/arxiv_1404_6338/TroughTroughs.lean) for which:
     1. the Lemma 4 integral is strictly positive ($> 0$), and
     2. for every $\gamma \in (0, 1)$, the convex combination $\gamma K_{r,b} + (1 - \gamma) K$ fails Lemma 5's boundary condition $K_b(x) = 1$ on $\overline{M}b < |x| \le \pi$ (taking value $\gamma \ne 1$ at $x = 3\pi/8$).
   - **Formalization**: Replacing $[\overline{M}, \pi]$ by $[\overline{M}b, \pi]$ in [`IsLeftTrough`](Papers/arxiv_1404_6338/TroughTroughs.lean) restores both Lemma 4 ([`integral_leftTrough_neg`](Papers/arxiv_1404_6338/TroughConstruction.lean)) and Lemma 5 ([`exists_balancedCutoff`](Papers/arxiv_1404_6338/TroughConstruction.lean), [`balancedCutoffFun_eq_one`](Papers/arxiv_1404_6338/TroughConstruction.lean)), with an explicit smooth $2\pi$-periodic witness given by [`leftTroughFun`](Papers/arxiv_1404_6338/TroughTroughs.lean) and [`isLeftTrough_leftTroughFun`](Papers/arxiv_1404_6338/TroughConstruction.lean).

## Source & Attribution

- **Title**: *One Counterexample of Comonotone Approximation of $2\pi$-periodic Function on Trigonometric Polynomials*
- **Author(s)**: M. G. Pleshakov
- **Copyright**: Copyright © 2014 M. G. Pleshakov (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1404.6338 (`arXiv:1404.6338v1`); arXiv math.CA (2014)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Formalized version**: `arXiv:1404.6338v1` (all compiled definitions, Lemmas 2–5, quantitative estimates (1)–(23), and Example / Example 2).
- **Axioms**: Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only; no custom axioms or external theorem assumptions are used.
- **Definition 2 endpoint note**: In Definition 2 (eq. (12)), the right boundary interval of the left $b$-trough $K_{l,b}$ is printed as $[-\pi, -2b] \cup [\overline{M}, \pi]$ rather than $[-\pi, -2b] \cup [\overline{M}b, \pi]$. Since $\overline{M} \ge 2 + \pi^3 > \pi$, the literal interval $[\overline{M}, \pi]$ is empty. Both the amended definition ([`IsLeftTrough`](Papers/arxiv_1404_6338/TroughTroughs.lean)) and a compiling counterexample to the literal statement ([`counterexample_literal_lemma4_and_lemma5`](Papers/arxiv_1404_6338/Definition2Erratum.lean)) are included; see `## Formalization Notes`.

## Mathematical Overview

Let $s \in \mathbb{N}$ with $s > 0$, and let $Y = \{y_i\}_{i \in \mathbb{Z}} \in \mathbb{Y}_{2s}$ be an alternation grid satisfying $-\pi \le y_{2s} < y_{2s-1} < \dots < y_1 < \pi$ and $y_i = y_{i+2s} + 2\pi$ ([`IsAlternationGrid`](Papers/arxiv_1404_6338/Preliminaries.lean)). A continuous $2\pi$-periodic function $f : \mathbb{R} \to \mathbb{R}$ belongs to the comonotone class $\triangle^{(1)}(Y)$ ([`IsComonotone`](Papers/arxiv_1404_6338/Preliminaries.lean)) if $f$ is nondecreasing on $[y_i, y_{i-1}]$ for odd $i$ and nonincreasing on $[y_i, y_{i-1}]$ for even $i$. Let

$$E_n^{(1)}(f; Y) := \inf_{\tau \in \mathbb{T}_n \cap \triangle^{(1)}(Y)} \|f - \tau\|$$

denote the error of best uniform approximation to $f$ by trigonometric polynomials of order $\le n$ in $\triangle^{(1)}(Y)$ ([`bestComonotoneError`](Papers/arxiv_1404_6338/Preliminaries.lean)).

Pleshakov's main theorem (**Example / Example 2**, equation (22), [`example_comonotone_counterexample`](Papers/arxiv_1404_6338/Counterexample.lean)) shows that Jackson–Stechkin-type error bounds in terms of higher-order moduli of smoothness $\omega_k(f'; 1/n)$ fail for every order $k > 3$:

> For every $Y \in \mathbb{Y}_{2s}$ and every integer $k > 3$, there exists a constant $B_Y > 0$ depending only on $s$, $Y$, and $k$ such that for every $n \in \mathbb{N}$, there exists $f_2 \in \triangle^{(1)}(Y) \cap \mathbb{C}^{(1)}$ satisfying
>
> $$E_n^{(1)}(f_2; Y) > B_Y n^{\frac{k}{3} - 1} \frac{1}{n} \omega_k\left(f_2'; \frac{1}{n}\right).$$

## Proof Architecture & Section-to-Module Mapping

1. **Function Spaces, Grids, and Bernstein's Inequality ([Preliminaries.lean](Papers/arxiv_1404_6338/Preliminaries.lean))**:
   - Uniform periodic supremum norm [`supNormPeriodic`](Papers/arxiv_1404_6338/Preliminaries.lean) and trigonometric polynomials [`IsTrigPoly`](Papers/arxiv_1404_6338/Preliminaries.lean) of order $\le n$.
   - Second-derivative Bernstein inequality [`abs_iteratedDeriv_two_le_of_isTrigPoly`](Papers/arxiv_1404_6338/Preliminaries.lean): $|\tau''(x)| \le n^2 \|\tau\|$.
   - Forward differences [`iterForwardDiff`](Papers/arxiv_1404_6338/Preliminaries.lean), $k$-th order moduli of smoothness [`modulusOfSmoothness`](Papers/arxiv_1404_6338/Preliminaries.lean), subadditivity, the $2^k \|f\|$ and $t^k \|f^{(k)}\|$ estimates, and translation invariance.
   - Alternation grids [`IsAlternationGrid`](Papers/arxiv_1404_6338/Preliminaries.lean), shifted grids [`IsNormalizedGrid`](Papers/arxiv_1404_6338/Preliminaries.lean), comonotone functions [`IsComonotone`](Papers/arxiv_1404_6338/Preliminaries.lean), second-derivative sign [`iteratedDeriv_two_zero_nonneg_of_isComonotone`](Papers/arxiv_1404_6338/Preliminaries.lean) ($\tau''(0) \ge 0$), and best comonotone approximation error [`bestComonotoneError`](Papers/arxiv_1404_6338/Preliminaries.lean).

2. **Fourth-Power Jackson Kernel and Grid Parameters ([JacksonKernel.lean](Papers/arxiv_1404_6338/JacksonKernel.lean))**:
   - Definition of [`jacksonKernel`](Papers/arxiv_1404_6338/JacksonKernel.lean) ($J_N$), evenness, nonnegativity, polynomial order $2N - 2$, unit integral normalization (eq. (7), [`integral_jacksonKernel_eq_pi`](Papers/arxiv_1404_6338/JacksonKernel.lean)), and Jackson's $C^1$ deviation inequality (eq. (8), [`abs_integral_sub_mul_jacksonKernel_le`](Papers/arxiv_1404_6338/JacksonKernel.lean)).
   - Grid sine products [`prodSinHalf`](Papers/arxiv_1404_6338/JacksonKernel.lean) ($\Pi$) and [`prodSinHalfPunctured`](Papers/arxiv_1404_6338/JacksonKernel.lean) ($\Pi_*$), nearest-node half-distance [`gridHalfNearestDist`](Papers/arxiv_1404_6338/JacksonKernel.lean) ($d \le \pi/2$), extrema $M, M_1, m > 0$, Jackson degree [`gridJacksonDegree`](Papers/arxiv_1404_6338/JacksonKernel.lean) ($N$ satisfying eqs. (3)–(5) with $d > 40/N$), shifted quadrature node [`gridTargetDist`](Papers/arxiv_1404_6338/JacksonKernel.lean) ($d^* \in (d/2, d]$, eq. (6)), kernel bounds [`gridKernelMax`](Papers/arxiv_1404_6338/JacksonKernel.lean) ($\tilde M$) and [`gridKernelMin`](Papers/arxiv_1404_6338/JacksonKernel.lean) ($\tilde m > 0$), and [`gridMbar`](Papers/arxiv_1404_6338/JacksonKernel.lean) ($\overline{M} \ge 2 + \pi^3 > \pi$).

3. **Quadrature Balancing and Trough Cutoffs ([TroughTroughs.lean](Papers/arxiv_1404_6338/TroughTroughs.lean), [TroughConstruction.lean](Papers/arxiv_1404_6338/TroughConstruction.lean))**:
   - **Lemma 2** ([`exists_alpha_integral_eq_zero`](Papers/arxiv_1404_6338/TroughTroughs.lean), eq. (11)): chooses $\alpha_b \in (0, 1)$ ([`gridAlpha`](Papers/arxiv_1404_6338/TroughTroughs.lean)) so that the antiderivative $Q(\cdot; b)$ has zero mean change over $[0, 2\pi]$ and therefore lies in $\mathbb{T}_{2N + s - 1}$.
   - **Definition 2** ([`IsRightTrough`](Papers/arxiv_1404_6338/TroughTroughs.lean), [`IsLeftTrough`](Papers/arxiv_1404_6338/TroughTroughs.lean), eq. (12)): right and left $2\pi$-periodic $C^4$ trough cutoffs $K_{r,b}$ and $K_{l,b}$, constructed via smooth transitions in [`rightTroughFun`](Papers/arxiv_1404_6338/TroughTroughs.lean) and [`leftTroughFun`](Papers/arxiv_1404_6338/TroughTroughs.lean).
   - **Lemmas 3–5** ([`integral_rightTrough_pos`](Papers/arxiv_1404_6338/TroughConstruction.lean), [`integral_leftTrough_neg`](Papers/arxiv_1404_6338/TroughConstruction.lean), [`exists_balancedCutoff`](Papers/arxiv_1404_6338/TroughConstruction.lean), eq. (13)): builds the balanced cutoff $K_b = \gamma_b K_{r,b} + (1 - \gamma_b) K_{l,b}$ ([`balancedCutoffFun`](Papers/arxiv_1404_6338/TroughConstruction.lean)) satisfying $K_b(x) = 0$ on $|x| \le b$, $K_b(x) = 1$ on $\overline{M}b \le |x| \le \pi$, $0 \le K_b \le 1$, and the orthogonality condition (13).

4. **Definition 2 Endpoint Analysis ([Definition2Erratum.lean](Papers/arxiv_1404_6338/Definition2Erratum.lean))**:
   - Explicit 4-node alternation grid [`erratumGrid`](Papers/arxiv_1404_6338/Definition2Erratum.lean) $\in \mathbb{Y}_4$ and [`counterexample_literal_lemma4_and_lemma5`](Papers/arxiv_1404_6338/Definition2Erratum.lean) showing that replacing $[\overline{M}b, \pi]$ by $[\overline{M}, \pi]$ gives a counterexample to both Lemma 4 and Lemma 5.

5. **Counterexample Function $g_b$, Polynomial $Q_b$, and Quantitative Bounds ([CounterexampleBounds.lean](Papers/arxiv_1404_6338/CounterexampleBounds.lean))**:
   - Construction of $g_b$ ([`counterexampleFun`](Papers/arxiv_1404_6338/CounterexampleBounds.lean), eq. (14)) and $Q_b$ ([`counterexamplePoly`](Papers/arxiv_1404_6338/CounterexampleBounds.lean), eq. (15)).
   - Verification of flatness $g_b|_{[-b,b]} = 0$ (eq. (16), [`counterexampleFun_eq_zero_of_abs_le`](Papers/arxiv_1404_6338/CounterexampleBounds.lean)), smoothness and comonotonicity $g_b \in \mathbb{C}^{(5)} \cap \triangle^{(1)}(Y)$ (eq. (17), [`isComonotone_counterexampleFun`](Papers/arxiv_1404_6338/CounterexampleBounds.lean)), uniform bounds $\|g_b\| < 1$ and $\|g_b'\| < \tilde M$ (eq. (18)), approximation estimates $\|g_b' - Q_b'\| \le \tilde M \overline{M}^3 b^3 / 8$ and $\|g_b - Q_b\| \le \tilde M \overline{M}^4 b^4 / 8$ (eq. (19), [`supNormPeriodic_deriv_sub_le`](Papers/arxiv_1404_6338/CounterexampleBounds.lean), [`supNormPeriodic_sub_le_mbar_mul`](Papers/arxiv_1404_6338/CounterexampleBounds.lean)), second-derivative curvature bound $Q_b''(0) < -\frac{m \tilde m}{2 \pi^2 M} b^2$ (eq. (20), [`iteratedDeriv_two_counterexamplePoly_zero`](Papers/arxiv_1404_6338/CounterexampleBounds.lean)), and the $b$-independent bound $\|Q_b^{(k+1)}\| < M_k$ ([`exists_uniform_iteratedDeriv_bound`](Papers/arxiv_1404_6338/CounterexampleBounds.lean)).

6. **Main Counterexample Theorem ([Counterexample.lean](Papers/arxiv_1404_6338/Counterexample.lean), [../arxiv-1404.6338.lean](Papers/arxiv_1404_6338/))**:
   - Modulus-of-smoothness estimate $\omega_k(g_b'; t) \le 2^{k-3} \overline{M}^3 \tilde M b^3 + t^k M_k$ (eq. (21), [`modulusOfSmoothness_deriv_counterexampleFun_le`](Papers/arxiv_1404_6338/Counterexample.lean)).
   - Comonotone trigonometric polynomial error lower bound (eq. (23), [`comonotone_poly_error_lower`](Papers/arxiv_1404_6338/Counterexample.lean)) and degree-zero strict positivity ([`zero_lt_bestComonotoneError_counterexampleFun`](Papers/arxiv_1404_6338/Counterexample.lean)).
   - Main theorem [`example_comonotone_counterexample`](Papers/arxiv_1404_6338/Counterexample.lean) (eq. (22)) setting $b_q = q^{-k/3}$ for $q = \max(n, N_0)$ and shifting by $y_1$, together with the concrete non-vacuity instantiation [`example_comonotone_counterexample_on_erratumGrid`](Papers/arxiv_1404_6338/Counterexample.lean).
