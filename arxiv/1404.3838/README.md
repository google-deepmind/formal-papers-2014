# Generalized $su(2)$ Coherent States for the Landau Levels (`arXiv:1404.3838v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> **A. Dehghani and B. Mojaveri**,
> *Generalized $su(2)$ coherent states for the Landau levels and their nonclassical properties*,
> `arXiv:1404.3838v1` (published in *Eur. Phys. J. D* (2013) **67**: 264,
> DOI: [10.1140/epjd/e2013-40550-2](https://doi.org/10.1140/epjd/e2013-40550-2)).

All compiled mathematical results in `Text.TEX` (Sections 2–4,
Eqs. (1)–(31) and compiled Eqs. (58)–(63) [intended sequential labels (32)–(37)]) are formalized
and verified under standard Lean axioms with zero `sorry`s and
zero external megatheorem axioms. All paper-specific declarations live inside
`namespace Papers.arxiv_1404_3838`, building on the reusable Schwinger two-boson
$\mathfrak{su}(2)$ realization in `PaperLib.RepresentationTheory.SU2.SchwingerBoson` as well
as existing `PaperLib` special-function and orthogonal-polynomial modules (`Racah`, `MeijerG`,
`GenLaguerre`, and `Laguerre.HilbertBasis`).

## Source & Attribution

- **Title:** Generalized $su(2)$ coherent states for the Landau levels and their nonclassical
  properties
- **Authors:** A. Dehghani, B. Mojaveri
- **Source:** [https://arxiv.org/abs/1404.3838](https://arxiv.org/abs/1404.3838)
  (`arXiv:1404.3838v1`), DOI:
  [https://doi.org/10.1140/epjd/e2013-40550-2](https://doi.org/10.1140/epjd/e2013-40550-2)
- **Copyright:** Original paper copyright © 2014 the author(s).
- **License:** Creative Commons Attribution 3.0 Unported (CC BY 3.0),
  [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/)
  (full legal text:
  [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Warranty disclaimer:** As provided in Sections 5–6 of CC BY 3.0, the original work and this
  adaptation are provided "as-is", without warranties of any kind.
- **Modifications & non-endorsement:** This directory is an AI-authored Lean 4 translation and
  formalization of the mathematical definitions, equations, and proofs in the source paper. No
  endorsement by the original authors is implied.

## Module Structure

All paper modules are re-exported by `Papers/arxiv-1404.3838.lean`:

| Module | Paper Scope | Key Declarations |
| --- | --- | --- |
| `PaperLib.RepresentationTheory.SU2.SchwingerBoson` | Reusable Schwinger two-boson $\mathfrak{su}(2)$ realization & spin-$n/2$ Perelomov coherent states | `FockSector`, `annihilateA`/`createA`/`annihilateB`/`createB`, `schwingerPlus`/`schwingerMinus`/`schwingerThird`, `isSl2Triple_schwinger`, `schwingerCasimir_eq`, `su2CoherentState`, `inner_su2CoherentState`, `norm_su2CoherentState` |
| `Papers.arxiv_1404_3838.Defs` | Core definitions for Sections 2–4 (Eqs. 1–31, compiled Eqs. 58–63 [intended 32–37]) | `LandauSubspace`, `landauEnergy`, `landauDiffA`/`ADag`/`B`/`BDag`, `landauHamiltonianDiff`, `landauAngularMomDiff`, `landauWavefunction` (`m : ℤ`), `genSu2CoherentState`, `normConstM`, `weightMeijerG`, `deformedFactorial`, `deformedTruncatedState`, `quadXVec`, `quadPxVec`, `quadSqueezingX`/`Px`, `su2QuadX1`/`X2`, `su2Squeezing1`/`2`, `mandelParamA`/`B`, `crossCorrelationG2` |
| `Papers.arxiv_1404_3838.LandauLevels` | §2 & §3 (Eqs. 1–11c): polar differential Weyl–Heisenberg algebra, Fock-space representation, Schwinger $\mathfrak{su}(2)$ algebra, standing-hypothesis non-vacuity | `landauDiffA_comm_landauDiffADag`, `landauHamiltonianDiff_eq_diffB_sub_angularMom`, `landauHamiltonianDiff_comm_angularMom`, `landauAngularMomDiff_landauWavefunction`, `fock_comm_opA_opADag`, `opA_landauKet`, `landauHamiltonian_fockKet`, `isSl2Triple_gen`, `nonvacuity_landau_system` |
| `Papers.arxiv_1404_3838.LandauWavefunctions` | §2 (Eqs. 1, 5–8): general $(n \in \mathbb{N}, m \in \mathbb{Z}, n \ge -m)$ polar-coordinate Landau eigenfunctions, ladder actions, and $L^2$ orthonormality | `landauWavefunction_orthonormal`, `landauDiffA_landauWavefunction_succ`, `landauDiffADag_landauWavefunction`, `landauDiffB_landauWavefunction_succ`, `landauDiffBDag_landauWavefunction`, `landauDiffB_landauWavefunction_lowest`, `landauHamiltonianDiff_landauWavefunction` |
| `Papers.arxiv_1404_3838.CoherentStates` | §3 & §3.1 (Eqs. 12–15b, 19–21): generalized $su(2)$ coherent states, overlaps, non-orthogonality, and $f$-deformed truncated CS equivalence | `normConstM_eq_generalizedHypergeometric`, `genSu2CoherentState_eq_hypergeometric_genPlus`, `genSu2CoherentState_r_one_eq_su2CoherentState`, `inner_genSu2CoherentState_same_r`, `norm_genSu2CoherentState`, `inner_genSu2CoherentState_diff_r`, `inner_genSu2CoherentState_diff_r_ne_zero`, `inner_genSu2CoherentState_antipodal_eq_zero`, `opA_comp_deformOp`, `opBDag_comp_deformOp`, `deformedTruncatedState_eq_exp_series`, `deformedFactorial_paperDeformationFn`, `genSu2CoherentState_eq_deformedTruncatedState` |
| `Papers.arxiv_1404_3838.MeijerGMoments` | §3 (Eq. 17): Mellin-inversion computation of the radial moments of the Meijer-$G$ weight | `weightMeijerGSeparated`, `differentiableAt_weightMeijerKernel`, `mellinInv_weightMeijerKernel_eq_of_mem_Ioo`, `radial_moment_integral_eq` |
| `Papers.arxiv_1404_3838.ResolutionOfIdentity` | §3 (Eqs. 16, 18): two-dimensional complex-plane resolution of the identity | `integral_weightMeijerG_inner_eq_two_mul`, `resolution_of_identity_genSu2CoherentState`, `erratum_eq18_sign_and_factorial` |
| `Papers.arxiv_1404_3838.WeightPositivity` | §3 (Eq. 18): strict positivity of the Meijer-$G$ weight $K_r(|z|) > 0$ for all $n \ge 1, r \ge 1, x > 0$ via iterated Mellin convolution | `meijerG_weight_pos`, `weightMeijerG_pos`, `literalEq18Weight_neg_example` |
| `Papers.arxiv_1404_3838.QuadratureSqueezing` | §4 (Eqs. 22–26b): field quadratures $x, p_x$, Heisenberg uncertainty, vanishing odd/quadratic ladder moments, quadrature squeezing $S_x, S_{p_x}$ for arbitrary $z \in \mathbb{C}$ | `quadXDiff_eq_mul`, `quadXDiff_comm_quadPxDiffCanonical`, `expect_ladder_monomials_eq_zero`, `varXX_eq_expect_genPlus`, `varPxPx_eq_expect_genPlus`, `covXPx_eq_zero`, `heisenberg_uncertainty_quadXPx`, `quadSqueezingX_eq`, `quadSqueezingPx_eq`, `quadSqueezingX_genSu2_eq`, `quadSqueezingPx_genSu2_eq`, `erratum_eq26_repaired_and_counterexample`, `quadSqueezingPx_r_one_n_two_neg` |
| `Papers.arxiv_1404_3838.Su2Squeezing` | §4 (Eqs. 27–31, compiled Eq. 58 [intended 32a–d], and compiled Eq. 60 [intended 34a–b]): higher-order $su(2)$ quadratures $X_1, X_2$, uncertainty relation, hypergeometric generator expectations, squeezing $S_1 < 0$ for $n = 1$ | `su2QuadX1_comm_su2QuadX2`, `su2_uncertainty_relation`, `su2VarX1_eq`, `su2VarX2_eq`, `eq31_X2_literal_sign_counterexample`, `expect_genPlus_eq`, `expect_genPlus_sq_eq`, `eq32b_literal_lower_params_counterexample`, `expect_genPlus_genMinus_eq`, `expect_numB_eq`, `expect_numB_sq_eq`, `expect_genThird_eq`, `expect_genThird_eq_of_odd`, `eq32d_even_n_pole_counterexample`, `su2Squeezing1_neg_of_n_one` |
| `Papers.arxiv_1404_3838.PhotonStatistics` | §4 (compiled Eqs. 59–63 [intended 33–37]): mode-$a$ and mode-$b$ Mandel parameters, sub-Poissonian statistics, and anti-correlation $G_r^{(2)} < 1$ (`1 ≤ n`) | `expect_numA_eq`, `expect_numA_sq_eq`, `mandelParamB_neg`, `mandelParamA_neg`, `mandelParamA_zero_eq_neg_one`, `expect_numB_numA_eq`, `crossCorrelationG2_eq`, `crossCorrelationG2_lt_one` |

## Formalization Notes

During formalization of `Text.TEX` (`arXiv:1404.3838v1`), seven
local typographical, domain-restriction, or normalization discrepancies (along with a LaTeX
equation counter jump from `(31)` to `(58)` caused by `\addtocounter{tempeq}{27}` at
`Text.TEX:554–556`, shifting intended sequential labels `(32a–d)` and `(33)–(37)` to compiled
`(58)` and `(59)–(63)`) were identified and resolved with explicit counterexample theorems and
repaired formulations (all downstream results hold on the repaired expressions):

1. **Lower parameter length in Eq. (12) (`Text.TEX:271–273`):**
   The printed operator-hypergeometric definition
   ${}_1F_r([n-1], [n-1, n, n+1, \dots, n+r-1], zK_+)|n, -n\rangle$ lists $r$ lower parameters
   after canceling the common $n-1$ entry, which inserts an extra $l = r$ factor compared to the
   series expansion Eq. (13) (`Text.TEX:287–289`, product over $1 \le l \le r-1$).
   `Papers.arxiv_1404_3838.erratum_eq12_off_by_one` proves the concrete discrepancy at
   $(n, r, k) = (2, 2, 1)$ ($1/6$ vs. $1/2$, giving a distinct state), while
   `Papers.arxiv_1404_3838.genSu2CoherentState_eq_hypergeometric_genPlus` proves the exact
   series action matching Eq. (13) (using $r - 1$ lower parameters $n, n+1, \dots, n+r-2$).

2. **Domain restriction on the non-orthogonality remark after Eq. (15b) (`Text.TEX:316–317`):**
   The prose following Eqs. (15a)–(15b) states that distinct states are non-orthogonal for
   $r_1 \ne r_2$ and $z_1 \ne z_2$. While cross-$r$ non-orthogonality
   ${}_{r_1}\langle z|z\rangle_{r_2} \ne 0$ holds unconditionally for all $n \ge 1, r_1, r_2 \ge 1$
   and $z \in \mathbb{C}$ (`Papers.arxiv_1404_3838.inner_genSu2CoherentState_diff_r_ne_zero`),
   for fixed $r$ and general $z_1 \ne z_2 \in \mathbb{C}$ the overlap formula Eq. (15a) vanishes on
   the discrete complex roots of
   ${}_1F_{2r-2}([-n], [n, n, \dots, n+r-2, n+r-2], -\bar{z}_1 z_2)$. For example, the antipodal
   states $z_1 = 1$ and $z_2 = -1$ at $n = r = 1$ satisfy ${}_1\langle 1|-1\rangle_1 = 0$
   (`Papers.arxiv_1404_3838.inner_genSu2CoherentState_antipodal_eq_zero`). Accordingly, same-$r$
   non-orthogonality is proved for $z_1 = 0$
   (`Papers.arxiv_1404_3838.genSu2CoherentState_inner_ne_zero_of_ne`) and for nonnegative real
   labels $x_1, x_2 \ge 0$
   (`Papers.arxiv_1404_3838.inner_genSu2CoherentState_same_r_ne_zero_of_nonneg`).

3. **Sign, $1/n!$ factor, and angular factor of $2$ in Eqs. (17)–(18) (`Text.TEX:335–350`):**
   - In Eq. (18) (`Text.TEX:346–350`), the prefactor ${}_1F_{2r-2}$ is printed with argument
     $+|z|^2$ instead of $-|z|^2$ (from $M_r(|z|)$ in Eq. (14)) and omits the factor $1/n!$.
     Because ${}_1F_{2r-2}([-n], \dots; +|z|^2)$ changes sign, the literal Eq. (18) weight fails
     positivity: `Papers.arxiv_1404_3838.erratum_eq18_sign_and_factorial` and
     `Papers.arxiv_1404_3838.literalEq18Weight_neg_example` prove
     `literalEq18Weight 1 2 2 < 0`. With $-|z|^2$ and $1/n!$ restored (`weightMeijerG`),
     `Papers.arxiv_1404_3838.weightMeijerG_pos` proves strict positivity `0 < weightMeijerG n r x`
     for all $n \ge 1, r \ge 1, x > 0$, and `Papers.arxiv_1404_3838.radial_moment_integral_eq`
     verifies Eq. (17) verbatim.
   - In Eq. (17) (`Text.TEX:335`), the radial integral carries a factor of $\pi$ rather than
     $2\pi = \int_0^{2\pi} d\varphi$, which propagates into an extra factor of $2$ in the
     prefactor of Eq. (18). Consequently, the 2D complex-plane integral against `weightMeijerG`
     equals $2\langle u, v\rangle$ (`Papers.arxiv_1404_3838.integral_weightMeijerG_inner_eq_two_mul`),
     and normalizing by $1/2$ yields the exact identity operator
     (`Papers.arxiv_1404_3838.resolution_of_identity_genSu2CoherentState`).

4. **Sign of $p_x$ in Eq. (22) and prefactor/offset/Gamma-ratio in Eqs. (26a–b) (`Text.TEX:415–418, 455–463, 471–475`):**
   - In single-numbered Eq. (22) (`Text.TEX:415–418`), the momentum expression is printed as
     $p_x = \frac{i}{2}\sqrt{\frac{M\hbar\omega}{2}}(b - b^\dagger + a - a^\dagger)$,
     which simplifies to $(M\omega/2)y$ and commutes with $x$
     (`Papers.arxiv_1404_3838.quadXDiff_comm_quadPxDiff_literal_zero`).
     The canonical conjugate momentum $p_x = -\frac{i}{2}\sqrt{\frac{M\hbar\omega}{2}}(b - b^\dagger - a + a^\dagger) = -i\hbar\partial_x$
     (`quadPxDiffCanonical` / `quadPxVec`) satisfies $[x, p_x] = i\hbar$
     (`Papers.arxiv_1404_3838.quadXDiff_comm_quadPxDiffCanonical`), yields identical variance
     structure $\sigma_{xx} = \frac{\hbar}{M\omega}(n + 1 - 2\operatorname{Re}\langle K_+\rangle)$
     and $\sigma_{p_x p_x} = \frac{M\hbar\omega}{4}(n + 1 - 2\operatorname{Re}\langle K_+\rangle)$
     with identically vanishing covariance $\sigma_{x p_x} = 0$ on every state in $\mathcal{H}_n$
     (`Papers.arxiv_1404_3838.covXPx_eq_zero`), and satisfies Heisenberg uncertainty
     $\sigma_{xx}\sigma_{p_x p_x} \ge \hbar^2/4$
     (`Papers.arxiv_1404_3838.heisenberg_uncertainty_quadXPx`).
   - Literal Eqs. (26a–b) print identical formulas for $S_x$ and $S_{p_x}$ with prefactor
     $M\omega/\hbar$, omit the $-1$ offset from Eq. (24), and omit the $\Gamma(n+1)/\Gamma(n+r-1)$
     factor from $\langle K_+\rangle$ (compiled Eq. (58), first line [intended Eq. (32a)]). The
     exact repaired formulas
     $S_x = \frac{2}{M\omega}(n + 1 - 2\operatorname{Re}\langle K_+\rangle) - 1$ and
     $S_{p_x} = \frac{M\omega}{2}(n + 1 - 2\operatorname{Re}\langle K_+\rangle) - 1$ hold for
     all unit states and all $z \in \mathbb{C}$ (`quadSqueezingX_eq`, `quadSqueezingPx_eq`,
     `quadSqueezingX_genSu2_eq`, `quadSqueezingPx_genSu2_eq`).
     `Papers.arxiv_1404_3838.erratum_eq26_repaired_and_counterexample` disproves literal
     Eqs. (26a–b) at $\hbar = M = \omega = n = r = 1, z = 1$ (where $S_x = 1 \ne -1/2 = S_{p_x} \in (-1, 0)$,
     matching compiled Figure 2(a–b), plotted from `Fig5.eps` and referred to as Figure 5 in the
     Conclusion at `Text.TEX:708`), refutes the $M\omega/\hbar$ scaling at $M = \omega = 2$, and
     witnesses the missing $\Gamma(n+1)/\Gamma(n+r-1)$ factor at $n = 1, r = 3, z = 1$
     ($\operatorname{Re}\langle K_+\rangle = 2/5 \ne 4/5$).
   - Under the repaired Eq. (26b), standard $r = 1$ $su(2)$ coherent states also exhibit
     $p_x$-squeezing for $n > 1$: for instance, at $n = 2, r = 1, z = 1$ and $M = \hbar = \omega = 1$,
     $S_{p_x} = -1/2 \in (-1, 0)$ (`Papers.arxiv_1404_3838.quadSqueezingPx_r_one_n_two_neg`),
     contrasting with the Figure 2 discussion at `Text.TEX:471–475`.

5. **Sign in the $X_2$ variance formula Eq. (31) (`Text.TEX:525–529`):**
   Because $X_2 = (K_- - K_+)/(2i)$, the squared mean is
   $\langle X_2\rangle^2 = -\frac{1}{4}\langle K_- - K_+\rangle^2$, so subtracting
   $\langle X_2\rangle^2$ gives $+\langle K_- - K_+\rangle^2$ in the numerator rather than
   the $-\langle K_- - K_+\rangle^2$ printed in Eq. (31).
   `Papers.arxiv_1404_3838.su2VarX2_eq` proves the repaired identity and
   `Papers.arxiv_1404_3838.eq31_X2_literal_sign_counterexample` refutes the literal sign at
   $n = 1, r = 1, z = i$ ($0 \ne 1/2$).

6. **Lower parameter list length in compiled Eq. (58), second line [intended Eq. (32b)] (`Text.TEX:554–565`):**
   In `Text.TEX:554–556`, `\addtocounter{tempeq}{27}` shifts the 4-line generator-expectation block
   to single-numbered compiled Eq. (58) without `(a)–(d)` sublabels (corresponding to intended
   sequential labels `(32a–d)`). In its second line, the ${}_5F_{2r+2}$ numerator formula for
   $\langle K_+^2\rangle$ prints the lower parameter ellipsis as
   $[n, n, \dots, n+r-1, n+r-1]$ (length $2r$) rather than the full length-$(2r+2)$
   list $[n, n, \dots, n+r, n+r]$ (which cancels four upper parameters $n, n+1, n+r-1, n+r$ to
   yield the ${}_1F_{2r-2}$ ratio with `lowerParamsKPlusSq`).
   `Papers.arxiv_1404_3838.expect_genPlus_sq_eq` proves the exact repaired identity and
   `Papers.arxiv_1404_3838.eq32b_literal_lower_params_counterexample` refutes the literal
   length-$2r$ denominator at $n = 3, r = 2, z = 1$.

7. **Removable pole for even $n$ in compiled Eq. (58), fourth line [intended Eq. (32d)] (`Text.TEX:554–556, 570`):**
   In the fourth line of compiled Eq. (58) (intended Eq. (32d)), the lower parameter $-n/2$ in the
   ${}_2F_{2r-1}$ representation of $\langle K_3\rangle_r$ is a non-positive integer when $n$ is
   even, causing the Pochhammer symbol $(-n/2)_k$ to vanish for $k > n/2$.
   `Papers.arxiv_1404_3838.expect_genThird_eq` establishes the universal identity
   $\langle K_3\rangle_r = \langle N_b\rangle_r - n/2$ for all $n \ge 1$,
   `Papers.arxiv_1404_3838.expect_genThird_eq_of_odd` proves the literal ${}_2F_{2r-1}$ formula
   for all odd $n \ge 1$, and `Papers.arxiv_1404_3838.eq32d_even_n_pole_counterexample`
   witnesses the discrepancy at even $n = 2, r = 1, z = 1$ ($0 \ne -1/4$).

8. **Numerical plots (compiled Figures 1–8, `Text.TEX:352–695`):**
   Figures 1–8 display numerical plots of $K_r(|z|)$, $S_x, S_{p_x}$, $S_1, S_2$,
   $Q_a^{(r)}, Q_b^{(r)}$, and $G_r^{(2)}$ for sample parameter values (with source filenames
   `Fig1.eps`, `Fig5.eps`, `Fig6.eps`, `Fig2.eps`, `Fig3.eps`, `Fig4.eps`, `Fig7.eps`, `Fig8.eps`
   in order of appearance); all underlying analytical identities and qualitative properties
   (positive measure $K_r > 0$, quadrature and $su(2)$ squeezing, sub-Poissonian statistics
   $Q_a^{(r)} < 0, Q_b^{(r)} < 0$ with $Q_a^{(r)}(0) = -1$, and anti-correlation $G_r^{(2)} < 1$
   for all $n \ge 1$) are formally proved in Lean.
