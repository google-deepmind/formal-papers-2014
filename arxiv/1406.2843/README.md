# Inequalities for Lorentz Polynomials (`arXiv:1406.2843`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tamás Erdélyi, *"Inequalities for Lorentz Polynomials"*
(`arXiv:1406.2843v1`, June 2014), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

* **Title**: *Inequalities for Lorentz Polynomials*
* **Author**: Tamás Erdélyi (Department of Mathematics, Texas A&M University)
* **Copyright**: Copyright © 2014 Tamás Erdélyi, retained under the Creative Commons Attribution 3.0
  Unported license
* **Source**: https://arxiv.org/abs/1406.2843 (`arXiv:1406.2843v1`, posted June 11, 2014)
* **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`) —
  https://creativecommons.org/licenses/by/3.0/ (full legal code:
  https://creativecommons.org/licenses/by/3.0/legalcode)
* **Disclaimer of Warranties**: Pursuant to Sections 5 and 6 of `CC BY 3.0`
  (https://creativecommons.org/licenses/by/3.0/legalcode), the original work is provided "as-is"
  without warranties or representations of any kind and with all liability disclaimed.
* **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-1406.2843.lean` and
  `Papers/arxiv-1406.2843/*.lean`, together with `README.md`, constitute an
  AI-generated formalization adapted from `arXiv:1406.2843v1` by translating its mathematical
  definitions, lemmas, theorems, and proofs into Lean 4 (including sharp equivalence formulations of
  the equality cases documented in `## Formalization Notes`). No endorsement by or affiliation with
  the original author or copyright holder is implied.

## Formalization Notes

All primary inequalities in Tamás Erdélyi, *"Inequalities for Lorentz Polynomials"*
(`arXiv:1406.2843v1`, June 2014) — namely Theorems 2.1, 2.2, 2.3, 2.4, and 2.5 together with
Lemmas 3.2, 3.3, and 3.4 (and Lemma 3.1 for non-degenerate subintervals) — hold in full generality.
During formalization in Lean 4, we recorded the following boundary and equality-case refinements on
statements in `arXiv:1406.2843v1` (where Section 4 proves the inequalities while leaving the
equality characterizations in Section 2 implicit), each paired with a verified polynomial witness
and a sharp equivalence theorem.

### 1. Degenerate Single-Point Subinterval in Lemma 3.1 (`main.tex`, lines 261–272)

* **Source statement (`arXiv:1406.2843v1`, Lemma 3.1)**: For real numbers $a \le c \le u \le b$
  (written $a \le c \le d \le b$ in the preprint, reusing the symbol $d$ for both the subinterval
  endpoint and the nonnegative integer degree) and $d \in \mathbb{N}$,
  $\mathcal{B}_d(a, b) \subseteq \mathcal{B}_d(c, u)$.
* **Observation**: The proof in lines 268–270 divides by $u - c$, implicitly assuming a
  non-degenerate subinterval $c < u$. When $c = u$, $d \ge 1$, and $a < b$, every polynomial in
  $\mathcal{B}_d(c, c)$ has the form $(\sum_{j=0}^d (-1)^j a_j)(X - c)^d$ and therefore vanishes at
  $x = c$, whereas $\mathcal{B}_d(a, b)$ contains polynomials that are strictly positive on
  $(a, b)$ (for example $X + 1 \in \mathcal{B}_1(-1, 1)$ at $c = u = 0$, where $(X + 1)(0) = 1$).
* **Formalized witnesses and sharp characterization** (`Papers/arxiv_1406_2843/LorentzCone.lean`):
  * Counterexample at $a = -1, c = u = 0, b = 1, d = 1$:
    `Papers.arxiv_1406_2843.not_lorentzCone_subset_singleton`.
  * Non-degenerate subinterval inclusion ($a \le c < u \le b$):
    `Papers.arxiv_1406_2843.lorentzCone_subset_lorentzCone`.
  * Exact equivalence across all $a \le c \le u \le b$:
    `Papers.arxiv_1406_2843.lorentzCone_subset_lorentzCone_iff`
    ($\mathcal{B}_d(a, b) \subseteq \mathcal{B}_d(c, u) \iff c < u \lor d = 0 \lor a = b$).

### 2. Equality Cases in Theorems 2.1 and 2.2 (`main.tex`, lines 206–218)

* **Source statements (`arXiv:1406.2843v1`, Theorems 2.1 and 2.2)**:
  * Theorem 2.1 states that for $f \in \mathcal{B}_d(-1, 1)$ and $0 < q < p \le \infty$, equality in
    $\|f\|_p \le ((qd + 1)/2)^{1/q - 1/p} \|f\|_q$ holds only for $f(x) := c(x \pm 1)^n$ with
    $c \ge 0$.
  * Theorem 2.2 states that for $f \in \mathcal{P}_{n, 0}$ and $0 < q < p \le \infty$, equality in
    $\|f\|_p \le ((qn + 1)/2)^{1/q - 1/p} \|f\|_q$ holds only for $f(x) := c(x \pm 1)^n$ with
    $0 \ne c \in \mathbb{R}$.
* **Observation**:
  1. In Theorem 2.1, beyond the typographical exponent $n$ for $d$, when $d$ is odd and $c > 0$ the
     polynomial $c(x - 1)^d$ is negative on $(-1, 1)$ and does not belong to
     $\mathcal{B}_d(-1, 1)$, whereas $c(1 - x)^d \in \mathcal{B}_d(-1, 1)$ attains equality at
     $p = \infty$ (for instance $f(x) = 1 - x \in \mathcal{B}_1(-1, 1)$ satisfies
     $\|1 - x\|_\infty = 2 = \|1 - x\|_1$, yet is not of the form $c(x \pm 1)^1$ with $c \ge 0$).
  2. When $0 < q < p < \infty$ is finite and $d \ge 1$ (resp. $n \ge 1$), the first step in the
     proof of Theorem 2.1 ($\int_{-1}^1 |f|^p \le \|f\|_\infty^{p - q} \int_{-1}^1 |f|^q$) is
     strict for every non-constant polynomial, and for $f(x) = c(x + 1)^d$ ($c > 0$) one has
     $\|f\|_p = c \cdot 2^d (2 / (pd + 1))^{1/p} < c \cdot 2^d (2 / (qd + 1))^{1/p} =
     ((qd + 1)/2)^{1/q - 1/p} \|f\|_q$. Thus for $d \ge 1$ and finite $p < \infty$, equality holds
     in Theorem 2.1 only for $f = 0$ and never holds in Theorem 2.2 (so the necessary direction in
     Theorem 2.2 holds vacuously for finite $p < \infty$, and holds as an equivalence at
     $p = \infty$).
* **Formalized witnesses and sharp characterizations** (`Papers/arxiv_1406_2843/Nikolskii.lean`):
  * Odd-degree $p = \infty$ witness ($d = 1, q = 1, p = \infty, f = 1 - X$) and finite-$p$ strict
    witnesses ($d = n = 1, q = 1, p = 2, f = X + 1$):
    `Papers.arxiv_1406_2843.one_sub_X_nikolskii_top_eq_and_not_pow_X_pm_one`,
    `Papers.arxiv_1406_2843.X_add_one_nikolskii_finite_strict`,
    `Papers.arxiv_1406_2843.X_add_one_unitDiskZeroFree_finite_strict`.
  * Sharp equivalences and strict finite-$p$ theorems:
    `Papers.arxiv_1406_2843.iccLpNorm_top_eq_iff_of_mem_lorentzCone`,
    `Papers.arxiv_1406_2843.iccLpNorm_lt_of_mem_lorentzCone_of_ne_top`,
    `Papers.arxiv_1406_2843.iccLpNorm_eq_iff_of_mem_lorentzCone`,
    `Papers.arxiv_1406_2843.iccLpNorm_top_eq_iff_of_mem_unitDiskZeroFree`,
    `Papers.arxiv_1406_2843.iccLpNorm_lt_of_mem_unitDiskZeroFree_of_ne_top`,
    `Papers.arxiv_1406_2843.iccLpNorm_eq_iff_of_mem_unitDiskZeroFree`.

### 3. Constant Centering in the Equality Case of Theorem 2.3 (`main.tex`, lines 224–228)

* **Source statement (`arXiv:1406.2843v1`, Theorem 2.3)**: For $f \in \mathcal{P}_d$ with
  $f' \in \mathcal{B}_{d - 1}(-1, 1)$, $\|f'\|_\infty \le d \|f\|_\infty$, and equality holds only
  for $f(x) := c(x \pm 1)^n$ with $c \ge 0$.
* **Observation**: In the proof chain $\|f'\|_\infty \le \frac{d}{2}(f(1) - f(-1)) \le d \|f\|_\infty$
  (lines 341–342), achieving equality in the second step requires $f(1) = \|f\|_\infty$ and
  $f(-1) = -\|f\|_\infty$. Unshifted powers $c(x + 1)^d$ ($c > 0, d \ge 1$) have $f(-1) = 0$ and
  satisfy $\|f'\|_\infty = \frac{d}{2} \|f\|_\infty < d \|f\|_\infty$, whereas the centered
  polynomials $f(x) = c((x + 1)^d - 2^{d - 1})$ and $f(x) = c(2^{d - 1} - (1 - x)^d)$ ($c \ge 0$)
  satisfy $f' \in \mathcal{B}_{d - 1}(-1, 1)$ and $\|f'\|_\infty = d \|f\|_\infty$ (for example, at
  $d = 2$, $f(x) = (x + 1)^2 - 2$ has $f'(x) = 2(x + 1) \in \mathcal{B}_1(-1, 1)$, $\|f\|_\infty = 2$,
  and $\|f'\|_\infty = 4 = 2 \|f\|_\infty$).
* **Formalized witness and sharp characterization** (`Papers/arxiv_1406_2843/Markov.lean`):
  * Counterexample at $d = 2$ ($f = (X + 1)^2 - 2$ vs $(X + 1)^2$):
    `Papers.arxiv_1406_2843.pow_X_add_one_sub_two_markov_eq_and_not_pow_X_pm_one`.
  * Sharp equivalences:
    `Papers.arxiv_1406_2843.iccLpNorm_top_derivative_eq_iff_of_one_le`,
    `Papers.arxiv_1406_2843.iccLpNorm_top_derivative_eq_iff_of_derivative_mem_lorentzCone`.

### 4. Odd-Degree Sign in the Equality Case of Theorem 2.4 (`main.tex`, lines 52–53 and 232–237)

* **Source statement (`arXiv:1406.2843v1`, Abstract and Theorem 2.4)**: For $f \in \mathcal{P}_n$
  whose derivative $f'$ has all its zeros outside the open unit disk,
  $\|f'\|_\infty \le n \|f\|_\infty$, with equality only for
  $f(x) := c((x \pm 1)^n - 2^{n - 1})$ where $0 \ne c \in \mathbb{R}$.
* **Observation**: For even $n$, $(x - 1)^n = (1 - x)^n \in [0, 2^n]$ on $[-1, 1]$, so subtracting
  $2^{n - 1}$ centers $(x - 1)^n$ on $[-2^{n - 1}, 2^{n - 1}]$. For odd $n$, however,
  $(x - 1)^n = -(1 - x)^n \in [-2^n, 0]$ on $[-1, 1]$, so $(x - 1)^n - 2^{n - 1}$ ranges over
  $[-3 \cdot 2^{n - 1}, -2^{n - 1}]$ and has $\|f\|_\infty = 3 \cdot 2^{n - 1}$, whereas the
  reflected family $c((1 - x)^n - 2^{n - 1}) = -c((x - 1)^n + 2^{n - 1})$ ($c \ne 0$) ranges over
  $[-|c| 2^{n - 1}, |c| 2^{n - 1}]$ and achieves $\|f'\|_\infty = n \|f\|_\infty$ for every
  $n \ge 1$. For instance, at $n = 3$, $f(x) = (1 - x)^3 - 4$ has $f'(x) = -3(1 - x)^2$ (whose only
  zero is $1$), $\|f\|_\infty = 4$, and $\|f'\|_\infty = 12 = 3 \|f\|_\infty$.
* **Formalized witness and sharp characterization** (`Papers/arxiv_1406_2843/Markov.lean`):
  * Odd-degree cubic witness ($n = 3$, $f = (1 - X)^3 - 4$ vs $(X - 1)^3 - 4$):
    `Papers.arxiv_1406_2843.one_sub_X_cube_sub_four_markov_eq_and_not_pow_X_pm_one_sub`.
  * Sharp equivalence across all $n \in \mathbb{N}$:
    `Papers.arxiv_1406_2843.iccLpNorm_top_derivative_eq_mul_iff`.

### 5. Additional Quadratic Extremizers at $n = 2$ in Theorem 2.5 (`main.tex`, lines 244–249)

* **Source statement (`arXiv:1406.2843v1`, Theorem 2.5)**: For $f \in \mathcal{P}_n$ monotone on
  $[-1, 1]$ having all its zeros in $\mathbb{R} \setminus (-1, 1)$,
  $\|f'\|_\infty \le \frac{n}{2} \|f\|_\infty$, with equality only for $f(x) := c(x \pm 1)^n$ where
  $0 \ne c \in \mathbb{R}$.
* **Observation**: Equality in lines 358–360 requires $f'(x) = n c (x + 1)^{n - 1}$ or
  $f'(x) = n c (1 - x)^{n - 1}$ ($c \ne 0$) together with either $f(-1) = 0$ or $f(1) = 0$, giving
  the candidates $c(x \pm 1)^n$, $c((x + 1)^n - 2^n)$, and $c((1 - x)^n - 2^n)$. For $n \ge 3$, the
  shifted candidates $((x + 1)^n - 2^n)$ and $((1 - x)^n - 2^n)$ acquire non-real complex roots from
  non-real $n$-th roots of unity, and for $n = 1$ they coincide with $c(x \mp 1)$, so $c(x \pm 1)^n$
  is indeed the complete equality family for every $n \ne 2$. At $n = 2$, however, both square roots
  of unity are real, and the shifted quadratics
  $$f(x) = c((x + 1)^2 - 4) = c(x + 3)(x - 1) \quad \text{and} \quad
    f(x) = c((x - 1)^2 - 4) = c(x + 1)(x - 3) \qquad (0 \ne c \in \mathbb{R})$$
  are monotone on $[-1, 1]$, have all their zeros in $\{-3, 1\}$ or $\{-1, 3\} \subseteq
  \mathbb{R} \setminus (-1, 1)$, and satisfy $\|f'\|_\infty = 4|c| = \frac{2}{2} \|f\|_\infty$.
* **Formalized witness and sharp characterizations** (`Papers/arxiv_1406_2843/Markov.lean`):
  * Quadratic witness at $n = 2$ ($f = (X + 3)(X - 1)$):
    `Papers.arxiv_1406_2843.quadratic_monotone_exterior_markov_eq_and_not_pow_X_pm_one`.
  * Exact equivalence for $n \ne 2$:
    `Papers.arxiv_1406_2843.iccLpNorm_top_derivative_eq_half_mul_iff_of_ne_two`.
  * Complete equivalence for all $n \in \mathbb{N}$:
    `Papers.arxiv_1406_2843.iccLpNorm_top_derivative_eq_half_mul_iff`.

### Minor Proof-Display Notes (Non-Statement)

For readers cross-referencing the LaTeX source of `arXiv:1406.2843v1` line by line, several minor
typographical slips occur inside intermediate displays without affecting any theorem statement:
line 197 writes $|f(x|$ for $|f(x)|^p$; lines 268 and 270 transpose $(x - c)$ and $(d - x)$;
line 283 writes $\frac{1}{2}|1 \pm \alpha|^2$ for $\frac{1}{4}|1 \pm \alpha|^2$ (formalized as
`Papers.arxiv_1406_2843.quadratic_lorentz_identity`); lines 296 and 300 write $(a_0(b - a))^{dq}$
and $(a_0(b - x))^{dq}$ for $(a_0(b - a)^d)^q$ and $(a_0(x - a)^d)^q$; line 314 cites Lemma 3.2 in
place of Lemma 3.3 and lines 325–326 cite Lemma 3.3 in place of Lemma 3.4; and lines 347 and 356
write $\mathcal{B}_n(-1, 1)$ in place of $\mathcal{B}_{n - 1}(-1, 1)$.

## Mathematical Scope

Every definition, lemma, and theorem in `arXiv:1406.2843v1` is formalized inside
`namespace Papers.arxiv_1406_2843` on Mathlib's univariate polynomial ring `ℝ[X]`, complex algebra
evaluation `aeval : ℂ → ℝ[X] →ₐ[ℝ] ℂ`, interval integrals, and Lebesgue $L^p$ norms/quasinorms
`MeasureTheory.lpNorm` restricted to $[-1, 1]$ (`0 < p ≤ ∞`), under standard Lean axioms with zero
custom axioms or external megatheorems:

1. **Lorentz cones and unit-disk zero-free polynomials (`LorentzCone.lean`)**:
   * The Lorentz cone $\mathcal{B}_d(a, b)$ (`Papers.arxiv_1406_2843.lorentzCone`), Lorentz degree
     $d(f) \in \mathbb{N}_\infty$ (`Papers.arxiv_1406_2843.lorentzDegree`), and the class
     $\mathcal{P}_{n, 0}$ (`Papers.arxiv_1406_2843.unitDiskZeroFree`) of real polynomials of
     degree at most $n$ having no zeros in the open unit disk $\{z \in \mathbb{C} : \|z\| < 1\}$.
   * **Lemma 3.1**: subinterval restriction $\mathcal{B}_d(a, b) \subseteq \mathcal{B}_d(c, u)$ for
     $a \le c < u \le b$ (`Papers.arxiv_1406_2843.lorentzCone_subset_lorentzCone`), together with
     the exact degenerate-subinterval equivalence across $a \le c \le u \le b$
     (`Papers.arxiv_1406_2843.lorentzCone_subset_lorentzCone_iff`).
   * **Lemma 3.2**: real-linear and conjugate-quadratic factorization placing either $f$ or $-f$ in
     $\mathcal{B}_n(-1, 1)$ for every $f \in \mathcal{P}_{n, 0}$
     (`Papers.arxiv_1406_2843.mem_lorentzCone_or_neg_mem_of_mem_unitDiskZeroFree`).
   * **Lemmas 3.3 and 3.4**: endpoint $L^q$ estimate
     $(\max\{f(a), f(b)\})^q \le \frac{qd + 1}{b - a} \int_a^b f(x)^q \, dx$ on $[a, b]$ and
     uniform-to-$L^q$ estimate $\|f\|_\infty^q \le \frac{qd + 1}{2} \|f\|_q^q$ on
     $\mathcal{B}_d(-1, 1)$, together with their equality characterizations.

2. **$L^p([-1, 1])$ and uniform norms (`Norms.lean`)**:
   * `Papers.arxiv_1406_2843.iccLpNorm` unifying finite $L^p([-1, 1])$ norms/quasinorms and the
     uniform norm at $p = \infty$, bridges to interval integrals and `sSup` / compact attainment on
     $[-1, 1]$, and closed-form evaluations on $(X + 1)^d$, $(1 - X)^d$, $(X - 1)^d$, and
     $\pm((X + 1)^d - 2^{d - 1})$, $\pm((1 - X)^d - 2^{d - 1})$.

3. **Right Nikolskii-type inequalities (`Nikolskii.lean`)**:
   * **Theorem 2.1**: $\|f\|_p \le ((qd + 1)/2)^{1/q - 1/p} \|f\|_q$ for all
     $f \in \mathcal{B}_d(-1, 1)$ and $0 < q < p \le \infty$
     (`Papers.arxiv_1406_2843.iccLpNorm_le_of_mem_lorentzCone`,
     `Papers.arxiv_1406_2843.integral_rpow_le_of_mem_lorentzCone`), plus strictness for finite
     $p < \infty$ when $d \ge 1$ and $f \ne 0$ and the exact equality equivalence across all
     $(q, p)$ (`Papers.arxiv_1406_2843.iccLpNorm_eq_iff_of_mem_lorentzCone`).
   * **Theorem 2.2**: $\|f\|_p \le ((qn + 1)/2)^{1/q - 1/p} \|f\|_q$ for all
     $f \in \mathcal{P}_{n, 0}$ and $0 < q < p \le \infty$
     (`Papers.arxiv_1406_2843.iccLpNorm_le_of_mem_unitDiskZeroFree`,
     `Papers.arxiv_1406_2843.integral_rpow_le_of_mem_unitDiskZeroFree`), with exact equality
     characterizations at $p = \infty$
     (`Papers.arxiv_1406_2843.iccLpNorm_top_eq_iff_of_mem_unitDiskZeroFree`) and across all
     $0 < q < p \le \infty$
     (`Papers.arxiv_1406_2843.iccLpNorm_eq_iff_of_mem_unitDiskZeroFree`).

4. **Sharp Markov-type inequalities (`Markov.lean`)**:
   * **Theorem 2.3**: $\|f'\|_\infty \le d \|f\|_\infty$ for $f \in \mathcal{P}_d$ with
     $f' \in \mathcal{B}_{d - 1}(-1, 1)$
     (`Papers.arxiv_1406_2843.iccLpNorm_top_derivative_le_of_derivative_mem_lorentzCone`), with
     equality for $d \ge 1$ if and only if $f(x) = c((x + 1)^d - 2^{d - 1})$ or
     $f(x) = c(2^{d - 1} - (1 - x)^d)$ for $c \ge 0$
     (`Papers.arxiv_1406_2843.iccLpNorm_top_derivative_eq_iff_of_one_le`).
   * **Theorem 2.4**: $\|f'\|_\infty \le n \|f\|_\infty$ for $f \in \mathcal{P}_n$ whose derivative
     has no zeros in the open unit disk (`Papers.arxiv_1406_2843.iccLpNorm_top_derivative_le_mul`),
     with equality if and only if $f(x) = c((x + 1)^n - 2^{n - 1})$ or
     $f(x) = c((1 - x)^n - 2^{n - 1})$ for $0 \ne c \in \mathbb{R}$
     (`Papers.arxiv_1406_2843.iccLpNorm_top_derivative_eq_mul_iff`).
   * **Theorem 2.5**: $\|f'\|_\infty \le \frac{n}{2} \|f\|_\infty$ for $f \in \mathcal{P}_n$
     monotone on $[-1, 1]$ with all complex zeros in $\mathbb{R} \setminus (-1, 1)$
     (`Papers.arxiv_1406_2843.iccLpNorm_top_derivative_le_half_mul`), with equality characterized
     by $c(x \pm 1)^n$ ($c \ne 0$) for every $n \ne 2$
     (`Papers.arxiv_1406_2843.iccLpNorm_top_derivative_eq_half_mul_iff_of_ne_two`) and by
     $c(x \pm 1)^2$, $c(x + 3)(x - 1)$, and $c(x + 1)(x - 3)$ ($c \ne 0$) at $n = 2$
     (`Papers.arxiv_1406_2843.iccLpNorm_top_derivative_eq_half_mul_iff`).

## Module Layout

| Paper section / result (`arXiv:1406.2843v1`) | Lean module |
|:--- |:--- |
| Section 1–2 cones & classes, Lemmas 3.1, 3.2, 3.3, and `sSup` Lemma 3.4 | `Papers/arxiv_1406_2843/LorentzCone.lean` |
| Section 1–2 $L^p([-1, 1])$ & uniform norms and extremal polynomial evaluations | `Papers/arxiv_1406_2843/Norms.lean` |
| Lemma 3.4 (`iccLpNorm`), Theorems 2.1 and 2.2, and equality characterizations | `Papers/arxiv_1406_2843/Nikolskii.lean` |
| Theorems 2.3, 2.4, and 2.5, equality characterizations, and witnesses | `Papers/arxiv_1406_2843/Markov.lean` |
| Umbrella re-export | `Papers/arxiv-1406.2843.lean` |
| Statement discrepancies & formalization notes | `## Formalization Notes` |
