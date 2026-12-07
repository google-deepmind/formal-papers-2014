# On the Asymptotically Simplicity of Periodic Eigenvalues and Titchmarsh's Formula (`arXiv:1407.4994v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Alp Arslan Kıraç's paper *"On the
asymptotically simplicity of periodic eigenvalues and Titchmarsh's formula"* (`arXiv:1407.4994v2`,
2014-07-18). Every theorem, lemma, corollary, and remark in the paper is proved from scratch in
Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry` and zero external megatheorems.

## Source & Attribution

- **Title**: *On the asymptotically simplicity of periodic eigenvalues and Titchmarsh's formula*
- **Author(s)**: Alp Arslan Kıraç
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1407.4994 (`arXiv:1407.4994v2`); arXiv math.SP (2014)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

Consider the one-dimensional periodic Sturm–Liouville (Hill) operator
$$-y''(x) + q(x)\, y(x) = \lambda\, y(x), \qquad x \in [0, a] \quad (a > 0),$$
where $q \in L^1[0, a]$ is real-valued with normalized mean $c_0 = \frac{1}{a} \int_0^a q(x)\, dx = 0$,
Fourier coefficients $c_k = \frac{1}{a} \int_0^a q(x)\, e^{-i 2 k \pi x / a}\, dx$, and uniform
oscillation modulus
$$\rho(N) = \sup_{0 \le x \le a} \left| \int_0^x q(t)\, e^{-i 2 N \pi t / a}\, dt \right|.$$

1. **Uniform Riemann–Lebesgue Lemma (Lemma 1)**: $\int_0^x q(t) e^{i 2 m \pi t / a}\, dt \to 0$
   as $|m| \to \infty$ uniformly in $x \in [0, a]$, so $\rho(2m+2) \to 0$ as $m \to \infty$.
2. **First-Stage $O(\rho(m))$ Eigenvalue Bound (Lemma 3, Eq. (3.1))**:
   $\lambda_{2m+1}, \lambda_{2m+2} = \frac{(2m+2)^2 \pi^2}{a^2} + O(\rho(2m+2))$.
3. **Second-Iterate Remainder Bound (Lemma 4, Eq. (3.16))**: via Fourier integration by parts on the
   zero-mean antiderivatives $Q - Q_0$ and $G^\pm - G^\pm_0$ and a three-way partial-fraction
   decomposition of the double zero-potential series, the second-iterate remainders $R(m)$ and
   repaired $R'(m)$ satisfy $O(\rho(2m+2)\, m^{-1})$.
4. **Asymptotic Simplicity and Improved Titchmarsh Formulas (Theorem 2)**: under Eq. (1.5),
   $$\lim_{m \to \infty} \frac{\rho(2m+2)}{m\, c_{2m+2}} = 0 \qquad (\text{including conditions (1.6) } c_{2m+2} \sim \rho(2m+2) \text{ and (1.7) } |c_{2m+2}| > \varepsilon m^{-1}),$$
   all sufficiently large periodic eigenvalues $\lambda_n$ are algebraically and geometrically
   simple ($\lambda_n < \lambda_{n+1}$ and monodromy matrix $\neq I_2$), and
   $$\lambda_{2m+1} = \frac{(2m+2)^2 \pi^2}{a^2} - |c_{2m+2}| + O(\rho(2m+2)\, m^{-1}), \qquad
     \lambda_{2m+2} = \frac{(2m+2)^2 \pi^2}{a^2} + |c_{2m+2}| + O(\rho(2m+2)\, m^{-1}).$$
5. **Antiperiodic Eigenvalues and Instability-Interval Widths (Section 4, Remarks 1–2)**: analogous
   simplicity and $O(\rho(2m+1)\, m^{-1})$ Titchmarsh formulas hold for the antiperiodic
   eigenvalues $\mu_{2m}, \mu_{2m+1}$, and the repaired instability-interval widths satisfy
   $\ell_{2m+2} = 2 |c_{2m+2}| (1 + o(1))$, $2 |c_{2m+2}| (1 + O(m^{-1}))$, and
   $2 |c_{2m+2}| (1 + O(\rho(2m+2)))$ under Eqs. (1.5), (1.6), and (1.7), respectively.

Two minor typographical discrepancies in `main.tex` (an inner-product exponent sign in Eq. (2.9)
and the missing factor `2 | · |` in Section 4, Remark 2) are documented with formal witnesses and
sharp repairs in [Formalization Notes](#formalization-notes).

## Formalization Notes

Under the `elsart` document class used by `main.tex`, theorem and
lemma environments share a single counter, so the compiled numbered statements are **Lemma 1**,
**Theorem 2**, **Lemma 3**, and **Lemma 4**.

Two local typographical discrepancies were identified in `main.tex`
(`arXiv:1407.4994v2`, 2014-07-18). Both are straightforwardly repaired without affecting the
validity of Lemma 1, Theorem 2, Lemma 3, Lemma 4, or Section 4, Remark 1; for each discrepancy we
formalize both a concrete genuine-carrier witness against the literal printed formula and the sharp
repaired statement under standard Lean axioms.

### 1. Inner-Product Exponent Sign in Eq. (2.9) (`main.tex:250–260`)

#### Source statement

In Section 2 (`main.tex:250–260`), iterating Eq. (2.1) at the negative resonant mode `-(2m+2)`
yields Eq. (2.8):
$$(\Lambda_{m,j,m} - a'(\lambda_{m,j})) v_{m,j}
  = (c_{-2m-2} + b'(\lambda_{m,j})) u_{m,j} + R'(m),$$
where Eq. (2.9) (`main.tex:257–259`) prints the second-iterate remainder $R'(m)$ with a $+i$
exponent in the inner product:
$$R'(m) = \sum_{m_1, m_2}
  \frac{c_{m_1} c_{m_2} (q \Psi_{m,j}, e^{i(2(m + m_1 + m_2) + 2)\pi x/a})}
       {[\lambda_{m,j} - (2(m + m_1) + 2)^2 \pi^2 / a^2]
        [\lambda_{m,j} - (2(m + m_1 + m_2) + 2)^2 \pi^2 / a^2]}.$$

#### Analysis and witness

At index $k = 2m + 2$ in Eq. (2.1), the mode is $e^{i(2(m - k) + 2)\pi x / a} = e^{-i(2m+2)\pi x/a}$.
Two iterations shifting the index by $m_1$ and $m_2$ give the mode
$e^{-i(2(m + m_1 + m_2) + 2)\pi x / a}$ (with a $-i$ sign in the exponent), whereas the denominator
$(-(2(m + m_1 + m_2) + 2))^2 = (2(m + m_1 + m_2) + 2)^2$ is even and absorbs the minus sign.

On the smooth zero-mean real trigonometric potential
$$q(x) = -2 \sin\!\left(\frac{2\pi x}{a}\right) + 2 \cos\!\left(\frac{4\pi x}{a}\right)$$
(`c_1 = i`, `c_{-1} = -i`, `c_2 = c_{-2} = 1`, `c_k = 0` for $|k| \notin \{1, 2\}$) and any
sequence of real-valued normalized periodic eigenfunctions $\Psi_{m,j}$ at
$\lambda_{m,j} \in \{\lambda_{2m+1}, \lambda_{2m+2}\}$, the repaired remainder $R'(m)$ cancels at
order $(2m+2)^{-2}$ (`I_1 = 0` for $2m+2 > 6$) and is $O(m^{-3})$, whereas the literal printed
series $R'_{\mathrm{lit}}(m)$ (`Papers.arxiv_1407_4994.seriesRemRPrimeLiteral`) satisfies
$$(2m+2)^2 \bigl(R'_{\mathrm{lit}}(m) - R'(m)\bigr)
  + \frac{a^4}{8\pi^4}\, u_{m,j} \longrightarrow 0 \quad (m \to \infty)$$
with $|u_{m,j}| \ge 1/2$ for all sufficiently large $m$. Consequently
$R'_{\mathrm{lit}}(m) \neq R'(m)$ and literal Eq. (2.8) fails for all sufficiently large $m$
and both periodic eigenvalues $\lambda_{2m+1}, \lambda_{2m+2}$.

#### Lean declarations

- **Literal definition**: `Papers.arxiv_1407_4994.seriesRemRPrimeLiteral`
- **Genuine-carrier witnesses**:
  `Papers.arxiv_1407_4994.trigDiscrepancyPotential_sequence_discrepancy`,
  `Papers.arxiv_1407_4994.trigDiscrepancyPotential_refutes_literal_m413`
- **Sharp repaired identity and estimate**:
  `Papers.arxiv_1407_4994.perturbation_eq_neg_repaired`,
  `Papers.arxiv_1407_4994.norm_seriesRemR_periodic_le`

### 2. Missing Factor `2` and Complex Modulus in Instability-Interval Widths (`main.tex:560–567`)

#### Source statement

In Section 4, Remark 2 (`main.tex:560–567`), subtracting the Titchmarsh formulas of Theorem 2 for
$\lambda_{2m+2}$ and $\lambda_{2m+1}$ to obtain the instability-interval width
$\ell_{2m+2} = \lambda_{2m+2} - \lambda_{2m+1}$, the paper writes (`main.tex:563–566`):
$$\ell_{2m+2} = c_{2m+2}(1 + o(1)) \quad \text{under Eq. (1.5)},$$
$$\ell_{2m+2} = c_{2m+2}(1 + O(m^{-1})) \quad \text{under Eq. (1.6)},$$
$$\ell_{2m+2} = c_{2m+2}(1 + O(\rho(m))) \quad \text{under Eq. (1.7)}.$$

#### Analysis and witness

From Theorem 2 (`main.tex:114–117, 152–159`),
$$\lambda_{2m+2} = \frac{(2m+2)^2\pi^2}{a^2} + |c_{2m+2}| + O(\rho(m) m^{-1}), \qquad
  \lambda_{2m+1} = \frac{(2m+2)^2\pi^2}{a^2} - |c_{2m+2}| + O(\rho(m) m^{-1}),$$
subtracting gives $\lambda_{2m+2} - \lambda_{2m+1} = 2 |c_{2m+2}| + O(\rho(m) m^{-1})$, so the
printed formulas in Section 4, Remark 2 omit both:
1. the factor $2$ (since $(+|c_{2m+2}|) - (-|c_{2m+2}|) = 2|c_{2m+2}|$), and
2. the complex modulus $|\cdot|$ (since $\ell_{2m+2} > 0$ is real and positive, whereas
   $c_{2m+2} \in \mathbb{C}$ for a real potential $q$ need not be positive or even real; for
   example, on the zero-mean sawtooth potential $q(x) = x - a/2$,
   $c_{2m+2} = \frac{i a}{2\pi(2m+2)}$ is purely imaginary).

In fact, for *every* $(a, q)$ satisfying the hypotheses of Theorem 2,
$\ell_{2m+2} / |c_{2m+2}| \to 2$ as $m \to \infty$, which refutes both
$\ell_{2m+2} = c_{2m+2}(1 + r_m)$ and $\ell_{2m+2} = |c_{2m+2}|(1 + r_m)$ for any sequence
$r_m \to 0$ (including any $r_m = O(m^{-1})$ or $r_m = O(\rho(m))$, since $m^{-1} \to 0$ and
$\rho(m) \to 0$). On $q(x) = x - a/2$ (`sawtoothPotential a`), all three hypotheses
Eqs. (1.5), (1.6), and (1.7) hold simultaneously and all three literal Section 4, Remark 2
formulas fail.

#### Lean declarations

- **Universal and concrete witnesses**:
  `Papers.arxiv_1407_4994.not_hillGapLengthOn_even_literal_mainCondition`,
  `Papers.arxiv_1407_4994.not_hillGapLengthOn_even_literal_conditionC1`,
  `Papers.arxiv_1407_4994.not_hillGapLengthOn_even_literal_conditionC2`,
  `Papers.arxiv_1407_4994.sawtoothPotential_refutes_literal_remark2`
- **Sharp repaired Remark 2 theorems**:
  `Papers.arxiv_1407_4994.hillGapLengthOn_even_asymp_of_mainCondition`
  ($\ell_{2m+2} = 2 |c_{2m+2}| (1 + o(1))$),
  `Papers.arxiv_1407_4994.hillGapLengthOn_even_asymp_of_conditionC1`
  ($\ell_{2m+2} = 2 |c_{2m+2}| (1 + O(m^{-1}))$),
  `Papers.arxiv_1407_4994.hillGapLengthOn_even_asymp_of_conditionC2`
  ($\ell_{2m+2} = 2 |c_{2m+2}| (1 + O(\rho(m)))$)

### 3. Domain and Totalization Guards

- **Non-vanishing denominators in Eqs. (1.5)–(1.6) (`main.tex:154–163`)**:
  `Papers.arxiv_1407_4994.HasMainCondition`, `Papers.arxiv_1407_4994.HasAntiperiodicMainCondition`,
  and `Papers.arxiv_1407_4994.AsympSim` explicitly include eventual non-vanishing of the
  denominator (`fourierCoeffQ a q (2 * m + 2) ≠ 0`, `fourierCoeffQ a q (2 * m + 1) ≠ 0`, and
  `v m ≠ 0`, respectively), guarding against Lean's totalized division `x / 0 = 0` at `q = 0`.
- **Non-zero supremum in strict Eq. (2.3) (`main.tex:212–216`)**:
  For the strict inequality `< 3 M` (`Papers.arxiv_1407_4994.norm_innerOn_potential_mul_lt_three_mul_sup`),
  `0 < supFourierCoeffQ a q` is required because both sides equal `0` when `q = 0` a.e.; the
  unconditional non-strict bound `≤ (5 / 2) M` holds for all `q ∈ L¹[0, a]` in
  `Papers.arxiv_1407_4994.norm_innerOn_potential_mul_le_five_halves_sup`.

## Paper-to-Lean Correspondence

| Paper Reference (`main.tex`) | Mathematical Statement | Lean Declaration |
| :--- | :--- | :--- |
| Eqs. (1.1)–(1.2) (`main.tex:80–91`) | Periodic & antiperiodic Hill eigenvalues $\lambda_n, \mu_n$ and gap lengths $\ell_n$ on $[0, a]$ | `Papers.arxiv_1407_4994.hillPeriodicEigOn`, `Papers.arxiv_1407_4994.hillAntiperiodicEigOn`, `Papers.arxiv_1407_4994.hillGapLengthOn`, `Papers.arxiv_1407_4994.IsTwistedHillEigenpairOn` |
| Lemma 1 (`main.tex:140–142`) | Uniform Riemann–Lebesgue lemma on $[0, a]$ | `MeasureTheory.tendsto_uniform_intervalIntegral_fourier_cocompact`, `Papers.arxiv_1407_4994.tendsto_uniform_integral_fourier_atTop` |
| Eq. (1.4) (`main.tex:145–148`) | Oscillation modulus $\rho(N)$ and $\rho(N) \to 0$ | `Papers.arxiv_1407_4994.rhoOsc`, `Papers.arxiv_1407_4994.tendsto_rhoOsc_cocompact`, `Papers.arxiv_1407_4994.tendsto_rhoOsc_periodic_atTop` |
| Eqs. (1.5)–(1.7) (`main.tex:154–169`) | Hypotheses (1.5), (1.6), (1.7) and implications (1.6) $\Rightarrow$ (1.5), (1.7) $\Rightarrow$ (1.5) | `Papers.arxiv_1407_4994.HasMainCondition`, `Papers.arxiv_1407_4994.HasConditionC1.hasMainCondition`, `Papers.arxiv_1407_4994.HasConditionC2.hasMainCondition` |
| Eqs. (1.8)–(1.9) (`main.tex:174–186`) | Baseline pair asymptotics and non-resonant spectral separation | `Papers.arxiv_1407_4994.tendsto_hillPeriodicEigOn_odd_sub_atTop`, `Papers.arxiv_1407_4994.tendsto_hillPeriodicEigOn_even_sub_atTop`, `Papers.arxiv_1407_4994.abs_eigDiff_ge`, `Papers.arxiv_1407_4994.abs_eigDiff_sub_ge` |
| Eqs. (2.1)–(2.3) (`main.tex:199–216`) | Spectral moment identity, potential Fourier series, and $< 3M$ bound | `Papers.arxiv_1407_4994.eigDiff_mul_eigenCoeff`, `Papers.arxiv_1407_4994.innerOn_potential_mul_eq_tsum`, `Papers.arxiv_1407_4994.norm_innerOn_potential_mul_lt_three_mul_sup` |
| Eqs. (2.5)–(2.9) (`main.tex:230–260`) | Second-order perturbation equations (including repaired $-N$ equation) | `Papers.arxiv_1407_4994.perturbation_eq_pos`, `Papers.arxiv_1407_4994.perturbation_eq_neg_repaired` |
| Eqs. (2.11)–(2.13) (`main.tex:274–284`) | Orthogonal remainder $h_{m,j}$ bounds and $|u|^2 + |v|^2 = 1 + O(m^{-2})$ | `Papers.arxiv_1407_4994.eigenRemainder_l2_le`, `Papers.arxiv_1407_4994.eigenRemainder_sup_le`, `Papers.arxiv_1407_4994.norm_sq_eigenCoeff_add_sq_sub_one_le` |
| Eqs. (3.3)–(3.13) (`main.tex:305–368`) | Single perturbation series estimates $a, a', b, b' = O(\rho(m) m^{-1})$ | `Papers.arxiv_1407_4994.norm_sum_seriesCoeffB_zero_le`, `Papers.arxiv_1407_4994.norm_sum_seriesCoeffA_zero_le`, `Papers.arxiv_1407_4994.norm_seriesCoeffA_le`, `Papers.arxiv_1407_4994.norm_seriesCoeffB_le` |
| Lemma 3, Eq. (3.1) (`main.tex:288–295`) | $\lambda_{2m+1}, \lambda_{2m+2} = ((2m+2)\pi/a)^2 + O(\rho(m))$ | `Papers.arxiv_1407_4994.hillPeriodicEigOn_sub_le_rhoOsc`, `Papers.arxiv_1407_4994.abs_eig_sub_le_rhoOsc` |
| Lemma 4, Eq. (3.16) (`main.tex:397–487`) | $R(m), R'(m) = O(\rho(m) m^{-1})$ via Eqs. (3.21)–(3.25) | `Papers.arxiv_1407_4994.norm_seriesRemR_periodic_le`, `Papers.arxiv_1407_4994.norm_seriesRemR_le`, `Papers.arxiv_1407_4994.norm_sumRemSZero_le`, `Papers.arxiv_1407_4994.norm_sumRemIZero_le` |
| Theorem 2 (`main.tex:152–169, 489–547`) | Asymptotic simplicity and $O(\rho(m) m^{-1})$ Titchmarsh formulas under Eqs. (1.5), (1.6), (1.7) | `Papers.arxiv_1407_4994.main_theorem_periodic`, `Papers.arxiv_1407_4994.periodic_eigenvalues_eventually_simple`, `Papers.arxiv_1407_4994.periodic_eigenvalues_titchmarsh_asymptotics`, `Papers.arxiv_1407_4994.asympSim_periodic_eigDiff`, `Papers.arxiv_1407_4994.main_theorem_periodic_of_conditionC1`, `Papers.arxiv_1407_4994.main_theorem_periodic_of_conditionC2` |
| Section 4, Remark 1 (`main.tex:553–558`) | Antiperiodic simplicity and $O(\rho(2m+1) m^{-1})$ Titchmarsh formulas | `Papers.arxiv_1407_4994.main_theorem_antiperiodic`, `Papers.arxiv_1407_4994.antiperiodic_eigenvalues_eventually_simple` |
| Section 4, Remark 2 (`main.tex:560–567`) | Repaired instability-interval width asymptotics under Eqs. (1.5), (1.6), (1.7) | `Papers.arxiv_1407_4994.hillGapLengthOn_even_asymp_of_mainCondition`, `Papers.arxiv_1407_4994.hillGapLengthOn_even_asymp_of_conditionC1`, `Papers.arxiv_1407_4994.hillGapLengthOn_even_asymp_of_conditionC2`, `Papers.arxiv_1407_4994.hillGapLengthOn_odd_asymp_of_antiperiodicMainCondition` |
| Hypothesis non-vacuity & discrepancy witnesses | Joint witness `q(x) = x - a/2` and witnesses for literal Eq. (2.9) and literal Section 4, Remark 2 | `Papers.arxiv_1407_4994.sawtoothPotential_satisfies_all`, `Papers.arxiv_1407_4994.sawtoothPotential_refutes_literal_remark2`, `Papers.arxiv_1407_4994.trigDiscrepancyPotential_refutes_literal_m413` |

## Module Structure

- `PaperLib/Analysis/Fourier/UniformRiemannLebesgue.lean`: general uniform Riemann–Lebesgue theorem for indefinite Fourier integrals of Bochner-integrable functions on `[a, b]`.
- `Papers/arxiv_1407_4994/Defs.lean`: `[0, a]` Hill eigenvalues/eigenpairs, Fourier setup, `rhoOsc`, Lemma 1, hypotheses, and perturbation series definitions.
- `Papers/arxiv_1407_4994/EigenfunctionFourier.lean`: inner-product algebra, Parseval's identity, orthogonality, spectral separation, and moment identities.
- `Papers/arxiv_1407_4994/EigenfunctionTailSums.lean`: reciprocal sum bounds $O(\ln |N| / |N|)$ and $O(|N|^{-2})$.
- `Papers/arxiv_1407_4994/EigenfunctionBounds.lean`: uniform $L^\infty$ eigenfunction bound, remainder bounds Eqs. (2.11)–(2.13), and Eq. (2.3).
- `Papers/arxiv_1407_4994/PerturbationEquations.lean`: second-order perturbation equations Eq. (2.5) and repaired Eq. (2.8).
- `Papers/arxiv_1407_4994/FourierAntiderivatives.lean`: properties and Fourier coefficients of `auxQ` and `auxG`, and Eq. (3.15).
- `Papers/arxiv_1407_4994/ZeroPotentialSingleSums.lean`: Parseval evaluation and $O(\rho(|N|) / |N|)$ bounds for Eqs. (3.4), (3.9), (3.10), and (3.12).
- `Papers/arxiv_1407_4994/ZeroPotentialDoubleSums.lean`: partial-fraction decomposition Eqs. (3.21), (3.24) and integral evaluations Eqs. (3.22)–(3.23), (3.25).
- `Papers/arxiv_1407_4994/EigenvalueEstimates.lean`: single-series comparisons and Lemma 3 (Eq. (3.1)).
- `Papers/arxiv_1407_4994/RemainderEstimates.lean`: Lemma 4 (Eq. (3.16)) and antiperiodic counterpart.
- `Papers/arxiv_1407_4994/AsymptoticSimplicity.lean`: Theorem 2, Eqs. (1.6)–(1.7) corollaries, and Section 4, Remarks 1–2.
- `Papers/arxiv_1407_4994/ExplicitPotentials.lean`: sawtooth witness and formalization-note witnesses.

## Axiom Verification

Every declaration in `Papers.arxiv_1407_4994` and `PaperLib.Analysis.Fourier.UniformRiemannLebesgue` depends solely on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero custom axioms or megatheorems.
