# Formalization of `arXiv:1411.3488v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Long Shi, Zu-Guo Yu, Hai-Lan Huang, Zhi Mao, and Ai-Guo Xiao, *"The subordinated processes controlled by a family of subordinators and corresponding Fokker-Planck type equations"* (`arXiv:1411.3488v1`, *J. Stat. Mech.: Theor. Exp.*, 2014: P12002).

## Source & Attribution

- **Title**: *The subordinated processes controlled by a family of subordinators and corresponding Fokker-Planck type equations*
- **Author(s)**: Long Shi, Zu-Guo Yu, Hai-Lan Huang, Zhi Mao, Ai-Guo Xiao
- **Copyright**: Copyright © 2014 Long Shi, Zu-Guo Yu, Hai-Lan Huang, Zhi Mao, Ai-Guo Xiao (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1411.3488 (`arXiv:1411.3488v1`); DOI: https://doi.org/10.1088/1742-5468/2014/12/P12002; J. Stat. Mech.: Theor. Exp., 2014: P12002
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axiom Status

All modules in `Papers.arxiv_1411_3488` compile cleanly with zero `sorry`s strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no extra axioms or external theorem postulates. Every formalizable mathematical definition, PDF/Laplace identity, Fokker–Planck-type equation, mean square displacement formula, and diffusive-regime classification from Sections 1–4 of `arXiv:1411.3488v1` is formalized on canonical shared carriers (`TauCeti.heatKernel`, `TauCeti.Probability.Distributions.Stable`, `MeasureTheory.riemannLiouvilleIntegral`/`Deriv`, `MeasureTheory.scaleRiemannLiouvilleIntegral`, `Complex.prabhakarKernel`, `Complex.openSector`, `LaplaceTransform`, and `ProbabilityTheory.fokkerPlanckOperator`). Section 5 consists of prose conclusions summarizing Sections 2–4.

Two analytical statement discrepancies in Section 4 (`Eqs. (34)–(35)` and `Eqs. (41)–(43)`) are documented in [Formalization Notes](#formalization-notes), formally disproved under standard Lean axioms, and accompanied by sharp realizations, a Cauchy wedge contour repair, a physical-time Fokker–Planck repair, and global non-vacuity witnesses.

## Module Map

| Module | Coverage (`arXiv:1411.3488v1`) | Key Declarations |
| :--- | :--- | :--- |
| `Subordinator.lean` | §§2–4 subordinator family $t^a Z^{-b}$, $\psi_\alpha$ moments & Laplace rules (Eqs. (8)–(12), (19)–(22), (31)–(33)) | `posStableMeasure`, `posStablePDF`, `powerSubordinatorRV`, `powerSubordinatorPDF`, `laplaceTransform_powerSubordinatorPDF_diag`, `integral_id_mul_powerSubordinatorPDF` |
| `ParentProcess.lean` | Parent FPE, subordination Eq. (3), free parent kernel, MSD Eq. (44), RL Laplace bridge | `fokkerPlanck1D`, `complexFokkerPlanck1D`, `subordinatedPDF`, `msd`, `DiffusiveRegime`, `freeParentPDF`, `shiftedFreeParentPDF`, `realLaplaceTransform_riemannLiouvilleDeriv` |
| `InverseStableSubordination.lean` | §2 inverse $\alpha$-stable subordinator $t^\alpha Z^{-\alpha}$ & time-fractional FPE (Eqs. (6)–(17)) | `section2SubordinatorRV`, `section2PDF`, `realLaplaceTransform_section2_fpe_chain`, `fpe_section2` |
| `InverseStableMSD.lean` | §2 global witness & free-field MSD Eq. (18) | `fpe_section2_shiftedFreeParentPDF`, `msd_subordinated_freeParentPDF_section2`, `msd_of_fpe_section2`, `msd_subordinated_shiftedFreeParentPDF_section2` |
| `StretchedSubordination.lean` | §3 stretched subordinator $t^\beta Z^{-\alpha}$, operator $\Phi_t$, stretched FPE & MSD (Eqs. (19)–(30)) | `section3SubordinatorRV`, `section3PDF`, `stretchedFractionalIntegral`, `stretchedFractionalOp`, `fpe_section3`, `fpe_section3_shiftedFreeParentPDF`, `msd_subordinated_freeParentPDF_section3`, `msd_of_fpe_section3`, `section3_diffusiveRegime` |
| `PowerScaledSubordination.lean` | §4 subordinator $t^\beta Z^{-\beta}$, correlated-CTRW analysis (Eqs. (34)–(35)), $f_1$, MSD & regimes (Eqs. (31)–(39), (44)–(46)) | `section4SubordinatorRV`, `section4PDF`, `correlatedCTRWTimeScale`, `correlatedCTRW_realization_continuous`, `correlatedCTRW_realization_locallyIntegrable`, `not_correlatedCTRWTimeScale_eq_rpow_of_continuous`, `not_correlatedCTRWTimeScale_eq_rpow_of_locallyIntegrable`, `scaledParentPDF`, `msd_section4_eq`, `realLaplaceTransform_msd_section4`, `section4_diffusiveRegime` |
| `ContourLaplace.lean` | §4 Laplace convolution Eq. (40), Eq. (41) lines 1–2 & Prabhakar kernel $k(t, s)$ | `section4Multiplier`, `section4MultiplierLaplace`, `complexLaplace_section4_eq40`, `complexLaplace_section4_eq41_lines1_2`, `section4ContourKernel`, `section4ContourKernelTilde`, `complexLaplace_section4ContourKernel`, `section4_eq40_eq41_freeParentPDF_witness` |
| `ContourRefutation.lean` | §4 Eq. (41) lines 3–4 & Eq. (43) vertical-contour obstructions | `vertical_line_cpow_re_neg`, `section4_eq41_line4_eq43_vertical_obstruction`, `vertical_line_cpow_re_pos_and_inv_cpow_ne`, `laplaceTransform_freeParentPDF`, `complexFokkerPlanck1D_laplace_freeParentPDF`, `section4_eq41_line3_branch_obstruction` |
| `SectorWedgeContour.lean` | §4 sectorial branch repair & Cauchy wedge contour deformation for Eq. (41) | `openSector_valid`, `section4_eq41_line3_valid_on_openSector`, `wedgeIntegral`, `verticalLineIntegral_eq_wedgeIntegral_on`, `section4_eq41_wedge_repair`, `section4_eq41_wedge_repair_freeParentPDF` |
| `Section4FPERepair.lean` | §4 physical-time FPE repair, positive moments of $\psi_\alpha$ & global witness | `section4PDF_eq_jacobian_mul_section2PDF`, `subordinatedPDF_section4_eq_section2_scaled`, `fpe_section4_repaired`, `fpe_section4_repaired_self`, `integrableOn_rpow_mul_posStablePDF_of_lt`, `fpe_section4_repaired_shiftedFreeParentPDF`, `fpe_section4_repaired_self_shiftedFreeParentPDF` |

## Section 4 Discrepancies and Sharp Repairs

1. **Correlated-waiting-time CTRW memory kernel (`Eqs. (34)–(35)`)**: For $0 < \alpha < 1$, no nonnegative continuous memory function $M$ on $[0, \infty)$ can produce $\phi(\tau) = \tau^{\alpha/\beta}$ when $\beta > \alpha / (\alpha + 1)$ (`not_correlatedCTRWTimeScale_eq_rpow_of_continuous`), and no nonnegative locally integrable $M$ on $(0, \infty)$ can do so when $\beta \ge \alpha$ (`not_correlatedCTRWTimeScale_eq_rpow_of_locallyIntegrable`), ruling out all normal-diffusive ($\beta = 1$) and superdiffusive ($1 < \beta < 2$) cases. Sharp realizations exist on the exact complementary ranges $0 < \beta \le \alpha / (\alpha + 1)$ (`correlatedCTRW_realization_continuous`) and $0 < \beta < \alpha$ (`correlatedCTRW_realization_locallyIntegrable`), with standing non-vacuity witnessed by $M \equiv 1$ (`correlatedCTRW_nonvacuity_witness`).
2. **Vertical-contour transforms and branch cuts (`Eqs. (41)–(43)`)**: Along the vertical Bromwich contour $\mathrm{Re}(s) = a > 0$, $\mathrm{Re}(s^{1/\alpha}) < 0$ on an unbounded open vertical arc for every $0 < \alpha < 1$ (`section4_eq41_line4_eq43_vertical_obstruction`), causing divergence of the inner Laplace integral in Eq. (41) line 4 and Eq. (43); additionally, $(s^{1/\alpha})^\alpha \ne s$ on vertical arcs where $\arg(s) > \alpha\pi$, breaking Eq. (41) line 3 even on convergent arcs for $0 < \alpha < 1/3$ on `freeParentPDF` at any $x \ne 0$ (`section4_eq41_line3_branch_obstruction`). Two complementary repairs hold globally: deforming Eq. (41) onto a Cauchy wedge contour inside `Complex.openSector (α * Real.pi / 2)` (`section4_eq41_wedge_repair`, witnessed on `freeParentPDF` by `section4_eq41_wedge_repair_freeParentPDF`), and deriving the exact physical-time fractional PDE $\partial_t W = {}_0 D_t^{1-\alpha} q$ directly on $u > 0$ (`fpe_section4_repaired`, witnessed globally on `shiftedFreeParentPDF` by `fpe_section4_repaired_shiftedFreeParentPDF`).

## Formalization Notes

This document records two analytical statement discrepancies identified during formalization of Long Shi, Zu-Guo Yu, Hai-Lan Huang, Zhi Mao, and Ai-Guo Xiao, *"The subordinated processes controlled by a family of subordinators and corresponding Fokker-Planck type equations"* (`arXiv:1411.3488v1`, *J. Stat. Mech.: Theor. Exp.*, 2014: P12002), together with their formal refutations, non-vacuity witnesses, and sharp repairs under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Correlated-Waiting-Time CTRW Memory Kernel (Section 4, Eqs. (34)–(35))

- **Source location**: `main.tex:407-431` (`arXiv:1411.3488v1`), referring to Ref. [21] (A. V. Chechkin, M. Hofman, and I. M. Sokolov, *"Continuous-time random walk with correlated waiting times"*, *Phys. Rev. E* **80**, 031112, 2009).
- **Statement discrepancy**:
  Section 4 considers the coupled Langevin model (Eq. (34)) with a nonnegative continuous memory function $M(\tau)$ and writes the cumulative time-scale functional (Eq. (35))
  $$\phi(\tau) = \int_0^\tau \left(\int_{\tau'}^\tau M(\tau'' - \tau')\,\mathrm{d}\tau''\right)^\alpha \mathrm{d}\tau' = \int_0^\tau \left(\int_0^s M(r)\,\mathrm{d}r\right)^\alpha \mathrm{d}s.$$
  Comparing Eq. (35) with Eq. (33), the paper asserts $\phi(\tau) = \tau^{\alpha/\beta}$ across the Section 4 parameter range $0 < \alpha < 1$, $0 < \beta < 2$.

  However, setting $I(s) = \int_0^s M(r)\,\mathrm{d}r$:
  1. If $M \ge 0$ is continuous on $[0, \infty)$, then $M$ is bounded on $[0, 1]$ by some $K \ge 0$, giving $I(s) \le K s$ and hence $\phi(\tau) \le \frac{K^\alpha}{\alpha + 1} \tau^{\alpha + 1}$ for $\tau \in (0, 1]$. Near $\tau \to 0^+$, $\phi(\tau) = \tau^{\alpha/\beta}$ requires $\alpha/\beta \ge \alpha + 1$, i.e. $\beta \le \frac{\alpha}{\alpha + 1} < \alpha < 1$.
  2. Even for an arbitrary nonnegative locally integrable memory function $M \in L^1_{\mathrm{loc}}(0, \infty)$, $s \mapsto I(s)^\alpha$ is monotone nondecreasing on $(0, \infty)$, so $\phi(\tau) = \int_0^\tau I(s)^\alpha\,\mathrm{d}s$ satisfies $2\phi(1) \le \phi(2)$ (and $\phi(\tau) \to 0$ with $\phi(\delta) \le \delta \phi'(\delta)$ for small $\delta > 0$). Thus $\phi(\tau) = \tau^{\alpha/\beta}$ is impossible whenever $\beta \ge \alpha$, excluding in particular all normal-diffusive ($\beta = 1$) and superdiffusive ($1 < \beta < 2$) cases under $0 < \alpha < 1$.

- **Formal refutations (`Papers/arxiv_1411_3488/PowerScaledSubordination.lean`)**:
  - `Papers.arxiv_1411_3488.not_correlatedCTRWTimeScale_eq_rpow_of_continuous`: proves for every $0 < \alpha < 1$ and $\beta > \alpha / (\alpha + 1)$ that no $M$ continuous and nonnegative on $[0, \infty)$ satisfies $\phi(\tau) = \tau^{\alpha/\beta}$ for all $\tau > 0$.
  - `Papers.arxiv_1411_3488.not_correlatedCTRWTimeScale_eq_rpow_of_locallyIntegrable`: proves for every $0 < \alpha < 1$ and $\beta \ge \alpha$ that no locally integrable nonnegative $M$ on $(0, \infty)$ satisfies $\phi(\tau) = \tau^{\alpha/\beta}$ for all $\tau > 0$.
  - `Papers.arxiv_1411_3488.not_correlatedCTRW_alpha_half_beta_one`: concrete impossibility instantiation at $\alpha = 1/2$, $\beta = 1$.

- **Standing-hypothesis non-vacuity witness & sharp realizations (`PowerScaledSubordination.lean`)**:
  - `Papers.arxiv_1411_3488.correlatedCTRW_nonvacuity_witness`: verifies all standing hypotheses on $M \equiv 1$, yielding $\phi(\tau) = \tau^{\alpha + 1}/(\alpha + 1)$.
  - `Papers.arxiv_1411_3488.correlatedCTRW_realization_continuous`: sharp constructive realization of $\phi(\tau) = \tau^{\alpha/\beta}$ by a continuous nonnegative memory function on $\mathbb{R}$ for every $0 < \beta \le \alpha / (\alpha + 1)$.
  - `Papers.arxiv_1411_3488.correlatedCTRW_realization_locallyIntegrable`: sharp constructive realization of $\phi(\tau) = \tau^{\alpha/\beta}$ by a locally integrable nonnegative memory function on $(0, \infty)$ for every $0 < \beta < \alpha$.
  - `Papers.arxiv_1411_3488.correlatedCTRW_laplace_eq_section4PDF`: confirms the exact Laplace identity (Eq. (35)) whenever a scale function $\phi$ satisfies $\phi(\tau) = \tau^{\alpha/\beta}$.

---

### 2. Vertical Bromwich Contour Divergence and Branch-Cut Discrepancy (Section 4, Eqs. (41)–(43))

- **Source location**: `main.tex:499-531` (`arXiv:1411.3488v1`).
- **Statement discrepancy**:
  In Eq. (41) lines 3–4 and Eq. (43), the paper evaluates a Bromwich convolution along the vertical contour $\mathrm{Re}(s) = a$ ($0 < a < \mathrm{Re}(u^\alpha)$), replacing $s$ by $(s^{1/\alpha})^\alpha$ inside $\widetilde{W}(x, s^{1/\alpha})$ (line 3) and expanding $\widetilde{W}(x, s^{1/\alpha}) = \int_0^\infty W(x, t') e^{-s^{1/\alpha} t'}\,\mathrm{d}t'$ (line 4 and Eq. (43)).

  Along the vertical line $s = a + iy$ ($a > 0$, $y \in \mathbb{R}$), two independent obstructions arise under the principal fractional power $s^{1/\alpha} = |s|^{1/\alpha} e^{i\arg(s)/\alpha}$ for $0 < \alpha < 1$:
  1. **Obstruction A (half-plane divergence, Eq. (41) line 4 and Eq. (43))**: Whenever $\frac{\alpha\pi}{2} < \arg(s) < \min\bigl(\frac{3\alpha\pi}{2}, \frac{\pi}{2}\bigr)$ (which corresponds to a nonempty open vertical arc $y \in (a \tan\theta_1, a \tan\theta_2)$ for every $0 < \alpha < 1$ and $a > 0$), $\mathrm{Re}(s^{1/\alpha}) < 0$. Consequently, $t' \mapsto e^{-s^{1/\alpha} t'} h(t')$ fails to be integrable on $(0, \infty)$ for $h(t') = 1$, $h(t') = (t' + 1)^{-p}$, the Section 4 subordinated density $W(0, t')$, and $L_{\mathrm{FP},0} W(0, t')$ (`shiftedFreeParentPDF τ₀`, `τ₀ > 0`).
  2. **Obstruction B (principal-branch mismatch, Eq. (41) line 3)**: Whenever $\arg(s) > \alpha\pi$ ($0 < \alpha < 1/2$), $(s^{1/\alpha})^\alpha \ne s$. Moreover, for $0 < \alpha < 1/3$ on the nonempty open arc where $\frac{3\alpha\pi}{2} < \arg(s) < \min\bigl(2\alpha\pi, \frac{\pi}{2}\bigr)$, we simultaneously have $\mathrm{Re}(s^{1/\alpha}) > 0$ (all Laplace transforms converge absolutely) and $(s^{1/\alpha})^\alpha = s e^{-2\pi i \alpha} \ne s$. Evaluated on the genuine normalized smooth free-field parent PDF `freeParentPDF` (`TauCeti.heatKernel`, satisfying `f₁ x 0 = 0` and `HasHalfPlaneDecay 0 0`) at any nonzero position $x \ne 0$ ($\beta = \alpha$), the line-3 integrand factor has strictly smaller modulus than line 2 everywhere along this arc, refuting the full Eq. (41) line-2/line-3 integrand identity.

- **Formal refutations (`Papers/arxiv_1411_3488/ContourRefutation.lean`)**:
  - `Papers.arxiv_1411_3488.vertical_line_cpow_re_neg`, `Papers.arxiv_1411_3488.not_integrableOn_cexp_neg_mul_subordinated_section4_zero`, `Papers.arxiv_1411_3488.not_integrableOn_cexp_neg_mul_fokkerPlanck1D_subordinated_section4_zero`, and `Papers.arxiv_1411_3488.section4_eq41_line4_eq43_vertical_obstruction` (Obstruction A).
  - `Papers.arxiv_1411_3488.vertical_line_cpow_inv_cpow_ne`, `Papers.arxiv_1411_3488.vertical_line_cpow_re_pos_and_inv_cpow_ne`, `Papers.arxiv_1411_3488.realLaplaceTransform_freeParentPDF`, `Papers.arxiv_1411_3488.laplaceTransform_freeParentPDF`, `Papers.arxiv_1411_3488.complexFokkerPlanck1D_laplace_freeParentPDF`, and `Papers.arxiv_1411_3488.section4_eq41_line3_branch_obstruction` (Obstruction B).

- **Sharp repairs & global non-vacuity witnesses (`SectorWedgeContour.lean` & `Section4FPERepair.lean`)**:
  1. **Cauchy wedge contour repair (`SectorWedgeContour.lean`)**:
     - `Papers.arxiv_1411_3488.openSector_valid` and `Papers.arxiv_1411_3488.section4_eq41_line3_valid_on_openSector` prove $\mathrm{Re}(s^{1/\alpha}) > 0$, $(s^{1/\alpha})^\alpha = s$, and exact validity of the Eq. (41) line-3 identity throughout the open sector `Complex.openSector (α * Real.pi / 2)`.
     - `Papers.arxiv_1411_3488.verticalLineIntegral_eq_wedgeIntegral_on` and `Papers.arxiv_1411_3488.verticalLineIntegral_eq_wedgeIntegral` establish Cauchy wedge contour deformation via the 2D divergence theorem for any $0 < \theta < \pi/2$ under quadratic half-plane decay.
     - `Papers.arxiv_1411_3488.section4_eq41_wedge_repair` and `Papers.arxiv_1411_3488.section4_eq41_wedge_repair_of_real` establish the repaired wedge-contour Eq. (41) for $0 < \theta < \alpha \pi / 2$, globally instantiated on `freeParentPDF` ($F = 0$, $x \ne 0$) by `Papers.arxiv_1411_3488.section4_eq41_wedge_repair_freeParentPDF` (complementing `section4_eq40_eq41_freeParentPDF_witness` in `ContourLaplace.lean`).
  2. **Physical-time Fokker–Planck repair (`Section4FPERepair.lean`)**:
     - `Papers.arxiv_1411_3488.section4PDF_eq_jacobian_mul_section2PDF` and `Papers.arxiv_1411_3488.subordinatedPDF_section4_eq_section2_scaled` link the Section 4 density and subordinated PDF via Jacobian rescaling to Section 2.
     - `Papers.arxiv_1411_3488.fpe_section4_repaired` proves the exact physical-time fractional PDE directly from Eq. (40) along the positive real frequency axis $u > 0$:
       $$\partial_t W(x, t) = {}_0 D_t^{1-\alpha}\left(\int_0^\infty (L_{\mathrm{FP}} f_1)(x, \tau)\,\frac{\beta}{\alpha}\tau^{\beta/\alpha - 1}\,g_{\mathrm{inv}}(\tau, t)\,\mathrm{d}\tau\right)(t),$$
       reducing back to Section 2 (`fpe_section2`) when $\beta = \alpha$ (`Papers.arxiv_1411_3488.fpe_section4_repaired_self`).
     - `Papers.arxiv_1411_3488.fpe_section4_repaired_shiftedFreeParentPDF` and `Papers.arxiv_1411_3488.fpe_section4_repaired_self_shiftedFreeParentPDF` provide global non-vacuity witnesses on `shiftedFreeParentPDF τ₀` ($F = 0$) for all $0 < \alpha < 1$, $\beta > 0$, $\tau_0 > 0$, $x \in \mathbb{R}$, and $t > 0$.
