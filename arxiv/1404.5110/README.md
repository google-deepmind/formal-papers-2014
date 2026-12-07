# Formalization of `arXiv:1404.5110v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Paper**: H. Fakhri and B. Mojaveri, *Generalized Coherent States for the Spherical Harmonics
  $Y_{m}^{m}(\theta,\phi)$*, `arXiv:1404.5110v1` (`Int. J. Mod. Phys. A` **25** (10), 2165–2170,
  2010).

### 1. Section 2, Equation (2) (`main.tex`, lines 93–98): Negative-Order Normalization Branch

#### Printed statement

Section 2 defines the associated Legendre functions for $l \in \mathbb{N}$, $-l \le m \le l$, and
$-1 < x < 1$ via the $(l - m)$-fold Rodrigues derivative in Equation (1) (`main.tex`, lines 87–90),
$$P_{l}^{(m)}(x) = a_{l}^{(m)} (1 - x^2)^{-m/2} \left(\frac{d}{dx}\right)^{l - m} (1 - x^2)^{l},$$
with normalization coefficients printed in Equation (2) (`main.tex`, lines 94–97) as
$$a_{l}^{(m)} = \begin{cases}
  \dfrac{(-1)^{l}}{2^{l}\,l!}\,\dfrac{(l + m)!}{(l - m)!}, & 0 \le m \le l, \\[8pt]
  \dfrac{(-1)^{l - m}}{2^{l}\,l!}, & -l \le m \le 0,
\end{cases}$$
followed immediately by the negative-order proportionality relation in Equation (3) (`main.tex`,
line 102),
$$P_{l}^{(-m)}(x) = (-1)^{m} \frac{(l - m)!}{(l + m)!} P_{l}^{(m)}(x).$$

#### Statement discrepancy and counterexample

In Equation (1), the derivative order is $l - m$, which equals $l + |m|$ when $m < 0$. The second
branch $\frac{(-1)^{l - m}}{2^{l} l!}$ in Equation (2) is the prefactor belonging to the
$(d/dx)^{l + m}$ Rodrigues convention rather than the $(d/dx)^{l - m}$ convention of Equation (1).
Substituting the printed piecewise coefficient (`Papers.arxiv_1404_5110.printedRodriguesNormCoeff`)
into Equation (1) (`Papers.arxiv_1404_5110.printedAssocLegendre`) yields
$P_{l, \mathrm{printed}}^{(-m)}(x) = P_{l, \mathrm{printed}}^{(m)}(x)$ for $0 \le m \le l$, which
disagrees with Equation (3) (as well as the unit normalization of $Y_l^m$ in Equation (8) and the
negative-$m$ terms of Equation (9)) whenever $1 \le m \le l$.

Concretely, at $l = 1$, $m = 1$, and $x = 0 \in (-1, 1)$ (all standing bounds $-l \le \pm m \le l$
and $-1 < x < 1$ satisfied):

- $a_{1, \mathrm{printed}}^{(1)} = \frac{(-1)^1}{2^1 \cdot 1!}\frac{2!}{0!} = -1$, giving
  $P_{1, \mathrm{printed}}^{(1)}(0) = -1$.
- $a_{1, \mathrm{printed}}^{(-1)} = \frac{(-1)^{1 - (-1)}}{2^1 \cdot 1!} = \frac{1}{2}$ and
  $\left.\frac{d^2}{dx^2}(1 - x^2)\right|_{x = 0} = -2$, giving
  $P_{1, \mathrm{printed}}^{(-1)}(0) = -1$.
- Evaluating Equation (3) at $(l, m, x) = (1, 1, 0)$ gives $-1$ on the left-hand side and
  $(-1)^1 \frac{0!}{2!}(-1) = \frac{1}{2}$ on the right-hand side.

This counterexample is formalized under all standing assumptions in
`Papers/arxiv-1404.5110/RodriguesAndErrata.lean` as
`Papers.arxiv_1404_5110.printedAssocLegendre_counterexample_eq_three`.

#### Resolution in the formalization

Because the classical Jacobi–Rodrigues derivative identity
$$\left(\frac{d}{dx}\right)^{l - m} (1 - x^2)^l
  = (-1)^m \frac{(l - m)!}{(l + m)!} (1 - x^2)^m \left(\frac{d}{dx}\right)^{l + m} (1 - x^2)^l$$
already relates orders $l - m$ and $l + m$, the single unified coefficient
$$a_{l}^{(m)} = \frac{(-1)^{l}}{2^{l}\,l!}\,\frac{(l + m)!}{(l - m)!} \qquad (-l \le m \le l)$$
(`Papers.arxiv_1404_5110.rodriguesNormCoeff`) agrees identically with Equation (2) for all
$0 \le m \le l$ and makes Equation (1) coincide with the canonical Condon–Shortley associated
Legendre function `Real.assocLegendre l m x` for all $-l \le m \le l$ and $-1 < x < 1$
(`Papers.arxiv_1404_5110.assocLegendre_eq_rodrigues`), simultaneously satisfying Equations (3),
(4), (5), (6), (7), (8), and (9) without further modification.

## Source & Attribution

- **Title**: *Generalized Coherent States for the Spherical Harmonics $Y_{m}^{m}(\theta,\phi)$*
- **Author(s)**: H. Fakhri, B. Mojaveri
- **Copyright**: Copyright © 2014 H. Fakhri, B. Mojaveri (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1404.5110 (`arXiv:1404.5110v1`); DOI: https://doi.org/10.1142/S0217751X10048226; *Int. J. Mod. Phys. A*, Vol. 25, No. 10 (2010) 2165–2170
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the results of `arXiv:1404.5110v1` (`main.tex`)
on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Polynomial.legendre`,
`Real.assocLegendre`, `SphericalHarmonic.sphericalHarmonic`, `SphericalHarmonic.sphericalInner`,
`MeasureTheory.Lp`, `HilbertBasis`, `circleIntegral`, `iteratedDeriv`, `MvPolynomial`, and
`Complex.polarCoord`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry` and no external axioms.

In Section 2, Equation (2) (`main.tex`, line 96), the negative-order branch printed for $-l \le m \le 0$
omits the factorial ratio and phase needed for Equation (1) to match Equations (3), (8), and (9); see
`## Formalization Notes` for the formalized counterexample and the unified Condon–Shortley
normalization coefficient used across Equations (1)–(9).

## Module Map

| Module | Source Coverage | Key Results |
|:--- |:--- |:--- |
| `Papers/arxiv-1404.5110.lean` | Umbrella re-export | Public entry point importing all submodules |
| `Papers/arxiv-1404.5110/Defs.lean` | Sections 2–3, Eqs. (1)–(11) | `rodriguesNormCoeff`, `printedRodriguesNormCoeff`, `evenGenFun`, `oddGenFun`, `fixedOrderGenFun`, `sphericalKetLp`, `coherentSubspace`, `coherentStateKet`, `coherentStateCompactWavefun`, `coherentMeasure` |
| `Papers/arxiv-1404.5110/RodriguesAndErrata.lean` | Section 2, Eqs. (1)–(3) | `assocLegendre_eq_rodrigues`, `assocLegendre_neg_symm`, `linearIndependent_assocLegendre_fixed_diff`, `lowest_validPair_even_diff`, `finite_validPairs_fixed_sum_bddBelow`, `printedAssocLegendre_counterexample_eq_three` |
| `Papers/arxiv-1404.5110/GeneratingFunctions.lean` | Section 2, Eqs. (4)–(6) | `evenGenFun_eq_circleIntegral_exp`, `evenGenFun_eq_iteratedDeriv_real`, `oddGenFun_eq_iteratedDeriv_real`, `evenGenFun_eq_mul_exp`, `oddGenFun_eq_mul_exp`, `fixedOrderGenFun_eq`, `legendre_generating_function` |
| `Papers/arxiv-1404.5110/CoherentStatesSector.lean` | Section 3, Eqs. (7)–(9) | `map_solidAngleMeasure_eq_toSphere`, `inner_sphericalKetLp`, `sectorHilbertBasis`, `hasSum_ketBra_coherentSubspace`, `coherentStateWavefun_eq_mul_evenGenFun`, `coherentStateWavefun_eq_compact`, `toLp_coherentStateCompactWavefun` |
| `Papers/arxiv-1404.5110/CoherentStatesZero.lean` | Section 3, Eqs. (10)–(11) | `inner_coherentStateZero_self`, `inner_coherentStateKet_zero_eq_one_iff`, `coherentStateZeroWavefun_eq`, `radial_moment_weightKernel`, `memLp_inner_coherentStateZero`, `resolution_of_identity_coherentSubspaceZero` |
| `## Formalization Notes` | Section 2, Eq. (2) | Counterexample and resolution for the negative-order branch of $a_l^{(m)}$ |

## Verification

- Built and linted via `lake build`,
  `lake exe runLinter --no-build`,
  `lake exe module-system 'Papers.arxiv_1404_5110'`, and
  `lake exe axioms --module 'Papers.arxiv_1404_5110'`.
- All declarations lie in `namespace Papers.arxiv_1404_5110` and depend solely on standard Lean
  axioms (`propext`, `Classical.choice`, `Quot.sound`).
