# Formalization of `arXiv:1404.0886v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

*$(\alpha,\beta,\lambda,\delta,m,\Omega)_p$-Neighborhood for some families of analytic and multivalent functions* by **Halit Orhan**.

## Formalization Notes

The items below record three typographical discrepancies encountered while formalizing `arXiv:1404.0886v2` (*$(\alpha,\beta,\lambda,\delta,m,\Omega)_p$-Neighborhood for some families of analytic and multivalent functions* by Halit Orhan, `main.tex`). Each item includes a compiling Lean 4 counterexample on genuinely analytic and geometrically $p$-valent functions on the open unit disk `Metric.ball (0 : ℂ) 1` together with the amended theorem proved in the formalization.

---

### 1. Threshold Factorial in the Definition of $(\alpha,\beta,\lambda,m,\delta,\Omega)_p\text{-}M(g)$ (`main.tex`, Section 1, line 215 vs. Section 2, lines 432 and 448)

- **Source location**: `arXiv:1404.0886v2`, Section 1, lines 205–215 (contrasted with Theorem 2.4 at lines 422–433 and Corollary 2.5 at lines 437–450).
- **Note**: When introducing $(\alpha,\beta,\lambda,m,\delta,\Omega)_p\text{-}M(g)$ via
  $$\left\lvert \frac{e^{i\alpha}\mathcal{F}(f^{(m)}(z))}{z^{p-m}} - \frac{e^{i\beta}\mathcal{F}(g^{(m)}(z))}{z^{p-m}} \right\rvert < \delta \qquad (z \in \mathcal{U}),$$
  line 215 repeats the side condition $\delta > \frac{p!}{(p-m-1)!}\sqrt{2[1-\cos(\alpha-\beta)]}$ from $(\alpha,\beta,\lambda,m,\delta,\Omega)_p\text{-}N(g)$ on line 202. However, the leading term of $\mathcal{F}(f^{(m)}(z))/z^{p-m}$ in Eq. (1.3) is $\frac{p!}{(p-m)!}$ rather than $\frac{p!}{(p-m-1)!}$, and Theorem 2.4 (line 432) and Corollary 2.5 (line 448) assume only $\delta > \frac{p!}{(p-m)!}\sqrt{2[1-\cos(\alpha-\beta)]}$ to conclude $f \in (\alpha,\beta,\lambda,m,\delta,\Omega)_p\text{-}M(g)$. Whenever $p - m \ge 2$ and $\cos(\alpha - \beta) < 1$, choosing $\delta$ in $\bigl(\frac{p!}{(p-m)!}\sqrt{2[1-\cos(\alpha-\beta)]},\, \frac{p!}{(p-m-1)!}\sqrt{2[1-\cos(\alpha-\beta)]}\bigr]$ satisfies all hypotheses of Theorem 2.4 and the analytic inequality on $\mathcal{U}$ while violating the $(p-m-1)!$ condition printed on line 215.
- **Lean counterexample**: `Papers.arxiv_1404_0886.erratum_line215_funcNeighborhood_threshold_counterexample` (`Papers/arxiv_1404_0886/NeighborhoodBounds.lean`), taking $p = 2, m = 0, n = 1, \Omega = 0, \lambda = 0, \alpha = \pi/2, \beta = 0, \delta = \frac{3}{2}\sqrt{2}$, and $f(z) = g(z) = z^2$ (both in $\mathcal{A}_2(1)$ and geometrically $2$-valent on $\mathcal{U}$).
- **Formalized statement**: `Papers.arxiv_1404_0886.funcNeighborhood` (`Papers/arxiv_1404_0886/Defs.lean`) characterizes $M(g)$ directly by the uniform bound on $\mathcal{U}$, `Papers.arxiv_1404_0886.lt_delta_of_mem_funcNeighborhood` proves the sharp origin threshold $\delta > \frac{p!}{(p-m)!}\sqrt{2[1-\cos(\alpha-\beta)]}$, and Theorem 2.4 (`Papers.arxiv_1404_0886.mem_funcNeighborhood_of_tsum_le`) and Corollary 2.5 (`Papers.arxiv_1404_0886.mem_funcNeighborhood_of_tsum_abs_norm_sub_le`) hold cleanly in full generality.

---

### 2. Factorial Denominator in Theorem 2.8 (`main.tex`, Section 2, lines 541–550)

- **Source location**: `arXiv:1404.0886v2`, Section 2, Theorem 2.8, line 548.
- **Note**: For $f \in (\alpha,\beta,\lambda,m,\delta,\Omega)_p\text{-}M(g)$ with $0 \le \alpha < \beta \le \pi$ and $\arg(e^{i\alpha}a_{k+p} - e^{i\beta}b_{k+p}) = k\phi$, Theorem 2.8 states the upper bound
  $$\sum_{k=n}^{\infty} \frac{(k+p-m)^{\Omega}(k+p)!(1+\lambda k(p-m)^{-1})}{(p-m)^{\Omega}(k+p-m)!}\lvert e^{i\alpha}a_{k+p} - e^{i\beta}b_{k+p}\rvert \le \delta + \frac{p!}{(p-m-1)!}(\cos\beta - \cos\alpha).$$
  Because the constant term of $\frac{e^{i\alpha}\mathcal{F}(f^{(m)}(z)) - e^{i\beta}\mathcal{F}(g^{(m)}(z))}{z^{p-m}}$ is $\frac{p!}{(p-m)!}(e^{i\alpha} - e^{i\beta})$ and $\cos\beta - \cos\alpha < 0$ for $0 \le \alpha < \beta \le \pi$, replacing $(p-m)!$ by $(p-m-1)!$ makes the printed right-hand side strictly smaller than the true bound whenever $p - m \ge 2$. In particular, for $p = 3, m = 0, n = 1, \Omega = 0, \lambda = 0, \alpha = 0, \beta = \pi, \phi = 0, \delta = \frac{121}{20}$ (which satisfies even $\delta > \frac{3!}{2!}\sqrt{2[1-\cos(-\pi)]} = 6$), $f(z) = \frac{z^3}{1 - z/5} = z^3 + \sum_{k=1}^{\infty} 5^{-k} z^{k+3}$, and $g(z) = z^3$ (both in $\mathcal{A}_3(1)$ and geometrically $3$-valent on $\mathcal{U}$), the series sum equals $\frac{1}{4}$, whereas the printed right-hand side equals $\frac{121}{20} + 3(-2) = \frac{1}{20} < \frac{1}{4}$.
- **Lean counterexample**: `Papers.arxiv_1404_0886.erratum_thm2_8_printed_bound_counterexample` (`Papers/arxiv_1404_0886/NeighborhoodBounds.lean`).
- **Formalized statement**: `Papers.arxiv_1404_0886.summable_and_tsum_salageanFuncWeight_le_of_mem_funcNeighborhood` (`Papers/arxiv_1404_0886/NeighborhoodBounds.lean`), establishing summability and the sharp upper bound $\delta + \frac{p!}{(p-m)!}(\cos\beta - \cos\alpha)$.

---

### 3. Incomplete Angle Substitution in Corollary 2.12 (`main.tex`, Section 2, lines 675–695)

- **Source location**: `arXiv:1404.0886v2`, Section 2, line 675 and Corollary 2.12 (lines 680–695).
- **Note**: Line 675 derives Corollary 2.12 (citing Sağsöz and Kamali, 2013) by setting $m = 0$, $\alpha \mapsto \varphi$, $\wp = \mathcal{F}$, and $\beta \mapsto \alpha$ in Theorem 2.11. In the displayed inequalities of Corollary 2.12 (lines 683–693), the right-hand sides apply $(\alpha,\beta) \mapsto (\varphi,\alpha)$ to obtain $\sqrt{2[1-\cos(\varphi-\alpha)]}$, while the left-hand phase factors and the side condition at lines 687–688 retain $e^{i\alpha}$, $e^{i\beta}$, and $\alpha - \beta$. Taking $p = 1, n = 1, \Omega = 0, \lambda = 0, \alpha = \pi, \beta = 0, \varphi = \pi, \delta = \frac{8}{5}$, and $f(z) = g(z) = z$ on $\mathcal{U}$, every printed hypothesis holds ($2 < \frac{16}{5}$ and $\delta > 1$), whereas the printed conclusion fails at $z = 0$ ($2 < \frac{8}{5}$).
- **Lean counterexample**: `Papers.arxiv_1404_0886.erratum_cor2_12_printed_mixed_angles_counterexample` (`Papers/arxiv_1404_0886/MillerMocanu.lean`).
- **Amended corollary**: `Papers.arxiv_1404_0886.norm_phaseDiff_salageanComboOp_zero_lt_of_deriv_lt` (`Papers/arxiv_1404_0886/MillerMocanu.lean`), applying the substitution $m = 0$ and $(\alpha,\beta) \mapsto (\varphi,\alpha)$ consistently throughout.

## Source & Attribution

- **Title**: *$(\alpha,\beta,\lambda,\delta,m,\Omega)_p$-Neighborhood for some families of analytic and multivalent functions*
- **Author(s)**: Halit Orhan (Department of Mathematics, Faculty of Science, Atatürk University, Erzurum, Turkey)
- **Source**: https://arxiv.org/abs/1404.0886 (`arXiv:1404.0886v2`, submitted 2014-04-03)
- **Copyright**: Copyright © 2014 Halit Orhan, retained under CC BY 3.0.
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`, https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided "as-is" without warranties or conditions of any kind, as set forth in Sections 5–6 of CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-1404.0886.lean` and `Papers/arxiv-1404.0886/*.lean`) together with `README.md` constitute an AI-generated mathematical formalization adapted from `arXiv:1404.0886v2`, translating its definitions, statements, examples, and proofs into Lean 4 (including the statement repairs noted in `## Formalization Notes`). No endorsement by, or affiliation with, the original author is implied.

## Scope & Axiom Footprint

Every definition, theorem, lemma, corollary, example, and remark specialization in `arXiv:1404.0886v2` is formalized and proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` declarations, zero external megatheorem axioms, and zero unproved hypotheses.

- **Canonical complex-analytic carriers and genuine differential operators**: Functions are modeled directly on the open unit disk `Metric.ball (0 : ℂ) 1` in `ℂ`. Higher derivatives $f^{(m)}$ use `iteratedDeriv m f`, the scaled Sălăgean operator $D^\Omega$ (`Papers.arxiv_1404_0886.salageanScaledOp`) is defined by iterating $h \mapsto \frac{z}{p-m} h'(z)$, and the convex-combination operator $\mathcal{F}$ (`Papers.arxiv_1404_0886.salageanComboOp`) is defined as the differential operator $(1 - \lambda) D^\Omega f^{(m)}(z) + \frac{\lambda z}{p-m} (D^\Omega f^{(m)})'(z)$, with all Taylor series identities proved analytically on the open unit disk.
- **Holomorphic removable-singularity quotients**: Quotients by $z^{p-m-1}$ and $z^{p-m}$ on `Metric.ball (0 : ℂ) 1` are modeled via the iterated difference-quotient operator `Papers.arxiv_1404_0886.iteratedDslope` (`(fun g ↦ dslope g 0)^[k]`), extending $h(z)/z^k$ holomorphically across $z = 0$ while remaining provably equivalent to the punctured-disk quotient bound via the maximum modulus principle (`Papers.arxiv_1404_0886.mem_derivNeighborhood_iff_div`, `Papers.arxiv_1404_0886.mem_funcNeighborhood_iff_div`).
- **Multivalued arguments and convergent series**: Infinite coefficient bounds carry explicit `Summable` witnesses alongside `tsum` inequalities, and phase-argument hypotheses in Corollaries 2.3 and 2.5 and Theorems 2.6, 2.8, and 2.10 use `Complex.arg` coerced to `Real.Angle` ($\mathbb{R}/2\pi\mathbb{Z}$) so rays $\arg(\cdot) \equiv k\phi \pmod{2\pi}$ remain satisfiable for arbitrary $\phi \in \mathbb{R}$ as $k \to \infty$.

## Section-to-Module Mapping

| Source (`arXiv:1404.0886v2`) | Module | Principal Lean Declarations |
|:--- |:--- |:--- |
| Section 1 (`lines 65–220`): $\mathcal{A}$, $\mathcal{A}_p(n)$ (Eq. 1.1), $f^{(m)}$ (Eq. 1.2), $D^\Omega$, $\mathcal{F}$ (Eq. 1.3), $N(g)$, $M(g)$ | `Papers/arxiv_1404_0886/Defs.lean` | `Papers.arxiv_1404_0886.iteratedDslope`, `Papers.arxiv_1404_0886.IsMultivalentNormalized`, `Papers.arxiv_1404_0886.IsMultivalentOn`, `Papers.arxiv_1404_0886.salageanScaledOp`, `Papers.arxiv_1404_0886.salageanComboOp`, `Papers.arxiv_1404_0886.salageanFuncWeight`, `Papers.arxiv_1404_0886.salageanDerivWeight`, `Papers.arxiv_1404_0886.derivNeighborhood`, `Papers.arxiv_1404_0886.funcNeighborhood`, `Papers.arxiv_1404_0886.analyticPhaseNeighborhood` |
| Section 2 (`lines 221–564`): Theorem 2.1, Remark 2.2, Example 2.1 (Eqs. 2.3–2.4), Corollary 2.3 (Eq. 2.5), Theorem 2.4, Corollary 2.5, Theorem 2.6, Remark 2.7, Theorem 2.8, Remark 2.9, Theorem 2.10 | `Papers/arxiv_1404_0886/NeighborhoodBounds.lean` | `Papers.arxiv_1404_0886.mem_derivNeighborhood_of_tsum_le`, `Papers.arxiv_1404_0886.mem_derivNeighborhood_zero_of_tsum_le`, `Papers.arxiv_1404_0886.hasSum_inv_mul_succ_shift`, `Papers.arxiv_1404_0886.extremalDerivFunc`, `Papers.arxiv_1404_0886.extremalDerivFunc_mem_derivNeighborhood`, `Papers.arxiv_1404_0886.mem_derivNeighborhood_of_tsum_abs_norm_sub_le`, `Papers.arxiv_1404_0886.mem_funcNeighborhood_of_tsum_le`, `Papers.arxiv_1404_0886.mem_funcNeighborhood_of_tsum_abs_norm_sub_le`, `Papers.arxiv_1404_0886.summable_and_tsum_salageanDerivWeight_le_of_mem_derivNeighborhood`, `Papers.arxiv_1404_0886.summable_and_tsum_salageanFuncWeight_le_of_mem_funcNeighborhood`, `Papers.arxiv_1404_0886.summable_and_tsum_le_of_mem_analyticPhaseNeighborhood` |
| Section 2 (`lines 565–699`): Lemma 2.1 (Jack / Miller–Mocanu), Theorem 2.11 (Eq. 2.6), Corollary 2.12 | `Papers/arxiv_1404_0886/MillerMocanu.lean` | `Papers.arxiv_1404_0886.jacks_lemma_order`, `Papers.arxiv_1404_0886.norm_phaseDiff_salageanComboOp_lt_of_deriv_lt`, `Papers.arxiv_1404_0886.mem_funcNeighborhood_of_deriv_salageanComboOp_lt`, `Papers.arxiv_1404_0886.norm_phaseDiff_salageanComboOp_zero_lt_of_deriv_lt` |
| Paper Umbrella | `Papers/arxiv-1404.0886.lean` | Re-exports `Defs`, `NeighborhoodBounds`, and `MillerMocanu` |

See `## Formalization Notes` for three minor typographical discrepancies in `arXiv:1404.0886v2` together with their compiling Lean counterexamples and amended statements.
