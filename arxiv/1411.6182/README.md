# Spectrum Structure for Eigenvalue Problems Involving Mean Curvature Operators in Euclidean and Minkowski Spaces (`arXiv:1411.6182v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Spectrum structure for eigenvalue problems involving mean curvature operators in Euclidean and Minkowski spaces*
- **Author(s)**: Ruyun Ma, Hongliang Gao, Tianlan Chen
- **Copyright**: Copyright © 2014 Ruyun Ma, Hongliang Gao, Tianlan Chen (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1411.6182 (`arXiv:1411.6182v1`); arXiv math.CA (2014)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This Lean 4 (`v4.36.0`, module system) formalization proves every compiled definition, lemma,
proposition, and theorem of `main.tex` (`arXiv:1411.6182v1`, submitted
2014-11-22) strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s and zero custom axioms.

The positive $S^+_1$ Euclidean result of Cano-Casanova, López-Gómez, and Takimoto (2012) cited as
**Lemma 3.1** (`main.tex:476-493`) is also proved directly from first principles via quadrature in
`Papers.arxiv_1411_6182.lemma_3_1`. Function spaces $C^1_0[0,1]$ and $C^2([a,b])$ are built on the
canonical shared carrier `ContDiffIcc` (`PaperLib.Analysis.FunctionalSpaces.ContDiffInterval`).

Three statement discrepancies in `main.tex` (the missing $n$ in the left endpoint of
Theorem 3.2, the omitted orientation sign $\nu$ in derivative monotonicity and nodal limit slopes,
and endpoint zero-simplicity in $S^\nu_n$ openness) are disproved with explicit counterexamples and
sharply repaired; see [Formalization Notes](#formalization-notes).

## Module Map

Main theorem module: [`Papers/arxiv_1411_6182/MainTheorems.lean`](Papers/arxiv_1411_6182/MainTheorems.lean) (namespace `Papers.arxiv_1411_6182`).

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Orientation sign `Sign`, Banach space `C1Zero` ($E = C^1_0[0,1]$), nodal class `nodalClass` ($S^\nu_n$), and `isOpen_nodalClass`. |
| `Equations.lean` | Divergence `(1.1)`, quasilinear `(1.3)`, and standard `(1.4)` ODE forms, automatic spacelike positivity (`κ < 0`), `constB` ($B$) and `8 * constB ^ 2 < π ^ 2`, `spectrumCurve`, `quadratureJ`, and `not_isOpen_naiveNodalSet`. |
| `EnergyUniqueness.lean` | Conservation laws `(2.4)`/`(5.2)`, Grönwall IVP uniqueness (`curvature_ivp_unique`), `lam_pos_of_isCurvatureSol`, and **Lemma 2.1** (`lemma_2_1`). |
| `BumpStructure.lean` | Subinterval reflection `reflectIcc`, concavity/convexity, midpoint symmetry, and norm characterization on positive and negative bumps. |
| `NodalPeriodicity.lean` | Exact nodal zero lattice $\{j / n\}_{j=0}^n$, alternating shift periodicity `nodal_bump_shift_eq`, and congruence of all $n$ humps (`nodal_any_bump_congruence`). |
| `EigenvalueBounds.lean` | Rayleigh-quotient bounds (`0 < λ < n²π²` for `κ > 0`; `n²π² < λ` for `κ < 0`), **Lemma 2.2** (`lemma_2_2`), and **Lemma 4.1** (`lemma_4_1`). |
| `Rescaling.lean` | Exact bijection `[0, 1/n] ↔ [0, 1]` via `rescaleDown` and `rescaleUp`, preserving `(1.4)` and norms (`nodal_norm_eq_first_hump_norm`). |
| `QuadraturePos.lean` | Reduced Euclidean quadrature branch (`euclLam`, `euclAlpha`, `euclAmp`, `euclPhase`, `euclSol`), singular limit `euclSingularLimit`, and **Lemma 3.1** (`lemma_3_1`). |
| `QuadratureNeg.lean` | **Proposition 5.2** (`proposition_5_2`), reduced Minkowski quadrature branch (`minkLam`, `minkBeta`, `minkAmp`, `minkPhase`, `minkSol`), tent limit `minkTentLimit`, and **Theorem 5.1** (`theorem_5_1`). |
| `MainTheorems.lean` | **Theorem 3.2** (`theorem_3_2`), **Theorem 1.1** (`theorem_1_1`), **Theorem 1.2** (`theorem_1_2`), statement-discrepancy counterexamples, `nodalClass_eq_naiveNodalSet_of_isCurvatureSol`, and non-vacuity witnesses. |

## Paper-to-Lean Index

| Source Claim (`main.tex`) | Lean Declaration (`Papers.arxiv_1411_6182.*`) |
| :--- | :--- |
| `(1.1)`, `(1.3)`, `(1.4)`, equivalence (`main.tex:75-126`) | `IsDivCurvatureSolOn`, `IsQuasilinearCurvatureSolOn`, `IsCurvatureSolOn`, `spacelike_pos_of_isCurvatureSolOn`, `isCurvatureSolOn_iff_quasilinear`, `isCurvatureSolOn_iff_div` |
| Constant `B` in `(1.5)` (`main.tex:134`) | `constB`, `constB_pos`, `eight_constB_sq_lt_pi_sq` |
| Nodal class `S^ν_n` & openness in `E` (`main.tex:188-192, 268-271`) | `C1Zero`, `nodalClass`, `isOpen_nodalClass`, `not_isOpen_naiveNodalSet`, `nodalClass_eq_naiveNodalSet_of_isCurvatureSol` |
| **Lemma 2.1** (`main.tex:307-328`) | `lemma_2_1`, `simple_zeros_of_isCurvatureSol`, `curvature_ivp_unique` |
| **Lemma 2.2** (`main.tex:336-458`) | `lemma_2_2` |
| **Lemma 3.1** (`main.tex:476-493`) | `lemma_3_1` |
| **Theorem 3.2** (`main.tex:500-558`) | `theorem_3_2` (with repaired left endpoint and `ν.toReal` sign; see [Formalization Notes](#formalization-notes)) |
| **Theorem 1.1** (`main.tex:187-219`) | `theorem_1_1` (with `ν.toReal` sign; see [Formalization Notes](#formalization-notes)) |
| **Lemma 4.1** (`main.tex:584-620`) | `lemma_4_1` |
| **Proposition 5.2** (`main.tex:729-763`) | `proposition_5_2` |
| **Theorem 5.1** (`main.tex:650-817`) | `theorem_5_1` |
| **Theorem 1.2** (`main.tex:226-254, 825-856`) | `theorem_1_2` (with `ν.toReal` sign and exact limit $1/(2n\sqrt{-\kappa})$; see [Formalization Notes](#formalization-notes)) |

## Formalization Notes

Formalized from `main.tex` (`arXiv:1411.6182v1`, 2014-11-22 submission)
by Ruyun Ma, Hongliang Gao, and Tianlan Chen. Every counterexample and repair theorem listed below
is proved in Lean 4 strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) in `namespace Papers.arxiv_1411_6182`.

- In **Lemma 3.1** (`main.tex:486`), the displayed line omits $\lim_{\lambda \downarrow 8B^2}$ and prints
  $u'_\lambda(0) = \infty$ (the intended limit from `(1.6)` at `main.tex:147` and `main.tex:510`);
  `lemma_3_1` formalizes the limit statement `tendsto_euclSol_deriv_zero_at_eight_constB_sq`.
- In **Theorem 1.2(5)** (`main.tex:243`), the text prints $\lim_{\lambda \uparrow \infty} \|u_\lambda\|_\infty \le \frac{1}{2n\sqrt{-\kappa}}$; `nodalMinkSol_norm_eq` proves the strict bound $\|u_\lambda\|_\infty < \frac{1}{2n\sqrt{-\kappa}}$ for all $\lambda > n^2\pi^2$, and `tendsto_nodalMinkSol_norm_atTop` (included in `theorem_1_2`) proves the exact limit $\lim_{\lambda \uparrow \infty} \|u_\lambda\|_\infty = \frac{1}{2n\sqrt{-\kappa}}$.
- Minor in-proof typographical slips in `main.tex`—`[1 + (u')^2]^{3/2}` missing $\kappa$ (`main.tex:456`), `(1.5)` cited for `(1.3)` (`main.tex:674`), and $\lambda$ written for $\lambda(\xi)$ (`main.tex:780`)—are handled directly with the exact formulas.

### 1. Missing factor $n$ in the Euclidean left endpoint (`Theorem 3.2`, `main.tex:504-505`)

- **Compiled statement (`main.tex:504-505`)**: Theorem 3.2 states that $\mathfrak{S}^\nu_n$ *"is a
  differentiable monotone curve, which connects $(8n^2 B^2, \frac{1}{2B\sqrt{\kappa}})$ with
  $(\pi^2 n^2, 0)$."*
- **Discrepancy**: Under the rescaling $u(x) = v(nx)$ with $\tilde{\kappa} = n^2 \kappa$ and
  $\tilde{\lambda} = \lambda / n^2$ (`main.tex:534, 548-550`), the $n = 1$ singular limit amplitude
  $\frac{1}{2B\sqrt{\tilde{\kappa}}}$ equals $\frac{1}{2nB\sqrt{\kappa}}$, matching the correct
  value stated in Theorem 1.1(5) (`main.tex:209`). The factor $n$ is omitted in the denominator at
  `main.tex:505` whenever $n \ge 2$.
- **Counterexample**: `Papers.arxiv_1411_6182.theorem_3_2_left_endpoint_counterexample` proves that
  for every $\kappa > 0$, $\nu \in \{+, -\}$, and $n \ge 2$,
  $\|u_\lambda\|_\infty$ does not converge to $\frac{1}{2B\sqrt{\kappa}}$ as
  $\lambda \downarrow 8n^2 B^2$.
- **Repair**: `Papers.arxiv_1411_6182.tendsto_nodalEuclSol_norm_at_left` (and `theorem_3_2`,
  `theorem_1_1`) proves convergence to $\frac{1}{2nB\sqrt{\kappa}}$.

### 2. Omitted orientation sign $\nu \in \{+, -\}$ in derivative monotonicity and nodal limit slopes (`Theorem 1.1(4),(6)`, `main.tex:205, 218`; `Theorem 3.2`, `main.tex:509-510, 516`; `Theorem 1.2(4),(6)`, `main.tex:239, 253`)

- **Compiled statements**:
  - `main.tex:205, 509-510`: Theorem 1.1(4) and Theorem 3.2 state for both $\nu \in \{+, -\}$ that
    $u_\lambda'(0)$ is strictly decreasing on $(8n^2 B^2, n^2 \pi^2)$ and tends to $+\infty$ as
    $\lambda \downarrow 8n^2 B^2$.
  - `main.tex:218, 516`: Theorem 1.1(6) and Theorem 3.2 write $(-1)^j u_{8n^2 B^2}'(j/n) = \infty$
    for $j = 0, \dots, n$ (and `main.tex:218` prints $u_{8B^2}'$ instead of $u_{8n^2 B^2}'$).
  - `main.tex:239`: Theorem 1.2(4) states for both $\nu \in \{+, -\}$ that $u_\lambda'(0)$ is
    strictly increasing on $(n^2 \pi^2, \infty)$.
  - `main.tex:253`: Theorem 1.2(6) states $u_\infty'(j/n) = (-1)^j / \sqrt{-\kappa}$ for
    $j \in \{0, \dots, n\}$.
- **Discrepancy**: Because $u_\lambda^- = -u_\lambda^+$ reverses sign, when $\nu = -$ the slope
  $(u_\lambda^-)'(0)$ is strictly *increasing* (tending to $-\infty$ as $\lambda \downarrow 8n^2 B^2$)
  when $\kappa > 0$ and strictly *decreasing* (tending to $-1/\sqrt{-\kappa}$ as
  $\lambda \to \infty$) when $\kappa < 0$, and the limit slopes at the nodes $j/n$ acquire the
  factor $\nu \in \{+1, -1\}$.
- **Counterexamples**:
  - `Papers.arxiv_1411_6182.theorem_1_1_neg_sign_deriv_not_strictAntiOn`: refutes strict
    decrease of $u_\lambda'(0)$ for $\nu = -$ when $\kappa > 0$.
  - `Papers.arxiv_1411_6182.theorem_1_2_neg_sign_deriv_not_strictMonoOn`: refutes strict
    increase of $u_\lambda'(0)$ for $\nu = -$ when $\kappa < 0$.
  - `Papers.arxiv_1411_6182.theorem_1_2_neg_sign_limit_deriv_erratum`: proves
    $u_\infty'(j/n) = -((-1)^j / \sqrt{-\kappa}) \ne (-1)^j / \sqrt{-\kappa}$ for $\nu = -$.
- **Repairs**: `Papers.arxiv_1411_6182.nodalEuclSol_signed_deriv_zero_strictAntiOn`,
  `tendsto_nodalEuclSol_signed_deriv_zero_at_left`, `tendsto_deriv_nodalEuclSingularLimit_node`,
  `nodalMinkSol_signed_deriv_zero_strictMonoOn`, `tendsto_nodalMinkSol_signed_deriv_zero_atTop`,
  `hasDerivWithinAt_nodalMinkTentLimit_node`, `derivWithin_nodalMinkTentLimit_node`, and the
  corresponding repaired statements in `theorem_3_2`, `theorem_1_1`, and `theorem_1_2` incorporate
  the explicit factor `ν.toReal`.

### 3. Endpoint zero-simplicity in $S^\nu_n$ and openness in $E = C^1_0[0, 1]$ (`main.tex:188-190` vs. `main.tex:271`)

- **Compiled statements**: `main.tex:188-190` defines
  $S^\nu_n := \{u \in C^1_0[0,1] \mid u \text{ has exactly } n-1 \text{ simple zeros in } (0,1), \text{ and } \nu u \text{ is positive near } 0\}$,
  and `main.tex:271` states *"Then $S^\nu_n$ is open in $E$ for each $n \in N$ and $\nu \in \{+,-\}$."*
- **Discrepancy**: Without also requiring simple zeros at the boundary endpoints $0$ and $1$
  ($u'(0) \ne 0$ and $u'(1) \ne 0$), the literal set (`naiveNodalSet`) is not open in $E = C^1_0[0,1]$:
  for example, $u(x) = x(1 - x)^2 \in \mathrm{naiveNodalSet}(+, 1)$ has arbitrarily small
  $C^1$-perturbations $v_\varepsilon(x) = x(1 - x)(1 - x - \varepsilon)$ with an interior zero at
  $1 - \varepsilon \in (0, 1)$.
- **Counterexample**: `Papers.arxiv_1411_6182.not_isOpen_naiveNodalSet` (`Equations.lean`).
- **Repair**: `Papers.arxiv_1411_6182.isOpen_nodalClass` (`Defs.lean`) proves openness in `C1Zero`
  for the standard Rabinowitz nodal class `nodalClass` (requiring simple zeros on all of $[0, 1]$),
  and `Papers.arxiv_1411_6182.nodalClass_eq_naiveNodalSet_of_isCurvatureSol` (`MainTheorems.lean`)
  proves that on nontrivial solutions of `(1.4)` both definitions coincide by Lemma 2.1 (`lemma_2_1`).
