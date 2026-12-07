# Multifunctions of Bounded Variation (`arXiv:1411.0155v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the compiled mathematical discrepancies encountered while formalizing R. B. Vinter, *Multifunctions of Bounded Variation, Preliminary Version I* (`arXiv:1411.0155v3`, `main.tex`, compiled lines 1–2365). Each discrepancy has a formally verified counterexample in Lean 4 on genuine carriers satisfying all stated hypotheses: Propositions 3.2 and 4.3 admit clean local hypothesis repairs, whereas Proposition 5.1(b)–(c) holds verbatim at `h = 0` but is refuted on every neighborhood of `0` and is rescued on a neighborhood only under stronger hypotheses (evaluation along `x^h` and locally constant endpoint controls).

---

### 1. Proposition 3.2 (Eq. (3.4)): Boundary Equality `\delta' = \bar{\delta}` and Uniform Continuity

- **Source location**: `main.tex:578-602` (`arXiv:1411.0155v3`), Proposition 3.2 and Eq. (3.4); proof displays (3.5) (`main.tex:635-636`) and (3.6) (`main.tex:654`).
- **Source statement**: For compact sets `A_1 \subseteq A \subset \mathbb{R}^k`, continuous `\bar{x}`, `F` satisfying `(C1)`–`(C2)` with `\eta_A^{\bar{\delta}}(T) < \infty`, and `0 < \delta' \le \delta \le \bar{\delta}`, Eq. (3.4) states
  `η_{A_1}(t) - η_{A_1}(s) ≤ η_{A_1}^{δ'}(t) - η_{A_1}^{δ'}(s) ≤ η_A^δ(t) - η_A^δ(s)`.
  Moreover, Eqs. (3.5) and (3.6) write `2 \gamma(c \epsilon)` as if `\bar{x}` were `c`-Lipschitz rather than merely continuous on `[S, T]`.
- **Counterexample (`δ' = δ = δ̄`)**: On `[S, T] = [0, 2]`, `\bar{x}(t) = t`, `A = {0, 1}`, `A_1 = {0}`, `\bar{\delta} = 1`, `[s, t] = [1, 2]`, and
  `counterexampleMF t x a = if a = 0 ∧ t < 1 ∧ 2 < x then {1} else if a ≠ 0 ∧ 1 ≤ t then {2} else {0}`
  with modulus `counterexampleModulus r = 2 * min r 1`, all hypotheses of Proposition 3.2 hold, yet at `\delta' = \delta = \bar{\delta} = 1`, a tube point `x = t_2 + 1 > 2` in `\bar{x}([0, 1]) + 1 \mathbb{B}` activates the jump `{1} \to {0}` at `t = 1`, giving `\eta_A^1(2) - \eta_A^1(1) = 2 - 2 = 0 < 1 - 0 = \eta_{A_1}^1(2) - \eta_{A_1}^1(1)`.
  - Lean theorem: `Papers.arxiv_1411_0155.counterexample_prop_simple_eq_deltaBar` in [Continuity.lean](Papers/arxiv_1411_0155/Continuity.lean).
- **Formalization**: Requiring strict `δ' < δ̄` (alongside `δ' ≤ δ ≤ δ̄`) ensures `\bar{x}([σ_1, σ_2]) + δ' \mathbb{B} ⊆ \bar{x}(σ) + δ̄ \mathbb{B}` for sufficiently small `\epsilon` via uniform continuity of `\bar{x}` on `[S, T]`, repairing Eqs. (3.5), (3.6), and (3.4) without assuming Lipschitz continuity of `\bar{x}`.
  - Lean theorems: `Papers.arxiv_1411_0155.toReal_cumVarDelta_sub_le_of_subset`, `Papers.arxiv_1411_0155.cumVarDelta_sub_le_of_subset`, `Papers.arxiv_1411_0155.toReal_cumVar_sub_le_cumVarDelta_sub`, and `Papers.arxiv_1411_0155.cumVar_sub_le_cumVarDelta_sub` in [Continuity.lean](Papers/arxiv_1411_0155/Continuity.lean).

---

### 2. Proposition 4.3 (Eq. (4.8)): Monotonicity of the Continuity Modulus `\theta_{\bar{x}}`

- **Source location**: `main.tex:210` (modulus definition), `main.tex:1211-1254` (Proposition 4.3), and `main.tex:1345` (proof estimate), in `arXiv:1411.0155v3`.
- **Source statement**: Section 1 (`main.tex:210`) defines a modulus of continuity as any function `\theta : [0, \infty) \to [0, \infty)` satisfying `\lim_{s \downarrow 0} \theta(s) = 0`, without requiring monotonicity. Proposition 4.3 assumes `\theta_{\bar{x}}(|b - a|) \le \delta` and bounds `| \int_{[a, b]} d_t m(t, \bar{x}(t)) - (m(b, \xi) - m(a, \xi)) |` using `\theta_{\bar{x}}(|b - a|) (\tilde{\eta}^\delta(b) - \tilde{\eta}^\delta(a))` plus endpoint jumps, invoking `|\bar{x}(t_i^j) - \xi| \le \theta_{\bar{x}}(|t_i^j - t|) \le \theta_{\bar{x}}(|b - a|)` at `main.tex:1345`.
- **Counterexample**: For `[S, T] = [a, b] = [0, 2]`, `m(t, x) = (t x) e_0`, `\bar{x}(t) = 1 - |t - 1|` (`tentTraj`), `\xi = \bar{x}(0) = 0`, `\delta = 1`, and the non-monotone modulus `nonMonotoneModulus r = max 0 (min r (2 - r))`, `\bar{x}` satisfies `|\bar{x}(u) - \bar{x}(v)| \le \theta(|u - v|)` on `[0, 2]` and `\lim_{s \downarrow 0} \theta(s) = 0`, yet `\theta(|2 - 0|) = 0 \le 1` makes the right-hand side of Proposition 4.3 equal `0`, while `\| d_t m([0, 2]) - (m(2, 0) - m(0, 0)) \| \ge 1/4 > 0`.
  - Lean theorem: `Papers.arxiv_1411_0155.counterexample_prop4_3_nonmonotone_modulus` in [PartialVariationEstimate.lean](Papers/arxiv_1411_0155/PartialVariationEstimate.lean).
- **Formalization**: Adding `MonotoneOn θ (Ici 0)` yields the exact bound of Proposition 4.3 and its singleton/endpoint zero-atom corollaries. Every continuous `\bar{x}` on `[S, T]` admits such a monotone modulus via `canonicalModulus xBar S T r = sup { dist (xBar u) (xBar v) | u, v ∈ [S, T], |u - v| ≤ r }`.
  - Lean theorems: `Papers.arxiv_1411_0155.norm_partialVarMeasure_Icc_sub_le`, `Papers.arxiv_1411_0155.canonicalModulus`, `Papers.arxiv_1411_0155.monotoneOn_canonicalModulus`, `Papers.arxiv_1411_0155.tendsto_canonicalModulus_nhdsGT_zero`, `Papers.arxiv_1411_0155.norm_partialVarMeasure_singleton_le`, `Papers.arxiv_1411_0155.partialVarMeasure_singleton_eq_zero_of_tendsto_nhdsGT_left`, and `Papers.arxiv_1411_0155.partialVarMeasure_singleton_eq_zero_of_tendsto_nhdsLT_right` in [PartialVariationEstimate.lean](Papers/arxiv_1411_0155/PartialVariationEstimate.lean).

---

### 3. Proposition 5.1(b)–(c) (Eqs. (5.6)–(5.8)): Behavior Away from `h = 0`

- **Source location**: `main.tex:1594-1638` (`arXiv:1411.0155v3`), Proposition 5.1(b)–(c) and Eqs. (5.6)–(5.8).
- **Source statement**: Under `(S1)`–`(S3)` and `(BV)`, Proposition 5.1 asserts that for all `h` in a neighborhood of `0`, the one-sided derivatives `\lim_{h' \downarrow h}` (Eq. (5.6)) and `\lim_{h' \uparrow h}` (Eq. (5.7)) of `h' \mapsto J(u^{h'})` equal `-\int_{[S,T)} p_h^T(t) d_t m^h(t, \bar{x}(t))` and `-\int_{(S,T]} p_h^T(t) d_t m^h(t, \bar{x}(t))` respectively, and that if `\bar{u}` is continuous at `S` and `T`, then `h' \mapsto J(u^{h'})` is differentiable at every `h` in a neighborhood of `0` with derivative `-\int_{[S,T]} p_h^T(t) d_t m^h(t, \bar{x}(t))` (Eq. (5.8)).
- **Note on `h = 0`**: At `h = 0`, where `x^0 = \bar{x}` and clamping has no effect, Proposition 5.1(b)–(c) holds exactly as stated (`OneSidedSensitivity.lean`: `hasDerivWithinAt_controlCost_Ici_zero`, `hasDerivWithinAt_controlCost_Iic_zero`, `hasDerivAt_controlCost_zero`).
- **Two counterexamples for `h ≠ 0`**:
  1. **Evaluating `d_t m^h` along nominal `\bar{x}` instead of `x^h`**: On `[0, 1]` with `C^∞` data `f(x, u) = ((x_0 + 1) u) e_0`, `g(x) = x_0`, `x_0 = 0`, and `\bar{u}(t) = t` (`[0, 1]`-valued, BV, continuous at `0` and `1`), all hypotheses `(S1)`–`(S3)` and `(BV)` hold, `J(u^h) = \exp((1 - h)^2 / 2) - 1`, and `d/dh' J(u^{h'})|_{h'=h} = -(1 - h)\exp((1 - h)^2 / 2)`, whereas evaluating the partial variation measure `d_t m^h` along `\bar{x}` instead of `x^h` yields a strictly smaller value `< -(1 - h)\exp((1 - h)^2 / 2)` for every `h \in (0, 1)`. Thus all three Eqs. (5.6)–(5.8) fail at every `h \in (0, 1)`.
     - Lean theorem: `Papers.arxiv_1411_0155.counterexample_prop5_1_along_xBar_ne` in [Prop51Counterexamples.lean](Papers/arxiv_1411_0155/Prop51Counterexamples.lean).
  2. **Endpoint clamping under mere continuity of `\bar{u}` at `S` and `T`**: Because Eq. (5.2) clamps `t - h` to `[S, T]`, shifting past a boundary jump or a sequence of interior jumps accumulating at `T` alters the control asymmetrically for `h' > h` versus `h' < h` whenever `h > 0`. On `[0, 2]` with state-free `C^∞` data `f(x, u) = u e_0`, `g(x) = x_0`, `x_0 = 0`, and monotone control `\bar{u}(t) = 1 - 1 / \lceil 1 / (2 - t) \rceil` for `t \in (3/2, 2)`, `\bar{u}` has bounded variation and is continuous at both `0` and `2`, yet for every `m \ge 3`, at `h = 1/m` the right derivative of `h' \mapsto J(u^{h'})` is `-(1 - 1/m)` while the left derivative is `-(1 - 1/(m + 1))`. Thus differentiability (Eq. (5.8)) and Eq. (5.7) (along both `\bar{x}` and `x^h`) fail in every neighborhood of `0`.
     - Lean theorem: `Papers.arxiv_1411_0155.counterexample_prop5_1_clamping_nondiff` in [Prop51Counterexamples.lean](Papers/arxiv_1411_0155/Prop51Counterexamples.lean).
- **Adjusted formulations**:
  1. Evaluating `d_t m^h(t, x^h(t))` along the perturbed trajectory `x^h`, the incremental perturbation `d \mapsto J((u^h)^d)` at `d = 0` admits both one-sided derivatives for all `h \in [-\bar{h}, \bar{h}]`, and the outward one-sided derivatives of `h' \mapsto J(u^{h'})` hold on `Ici h` (for `h \ge 0`) and `Iic h` (for `h \le 0`).
  2. When `\bar{u}` is locally constant near `S` and `T` (`\bar{u}(s) = \bar{u}(S)` on `[S, S + h_0]` and `\bar{u}(s) = \bar{u}(T)` on `[T - h_0, T]` with `S + 2 h_0 \le T`), the shift semigroup `(u^h)^d = u^{h+d}` holds in a neighborhood of `0`, restoring both full two-sided one-sided derivatives (Eqs. (5.6), (5.7)) and full differentiability (Eq. (5.8)) along `x^h` on an open interval `(-h^*, h^*)`.
  - Lean theorems: `Papers.arxiv_1411_0155.exists_pos_incremental_oneSided_deriv`, `Papers.arxiv_1411_0155.exists_pos_outward_oneSided_deriv`, `Papers.arxiv_1411_0155.exists_pos_const_endpoints_oneSided_deriv`, `Papers.arxiv_1411_0155.exists_pos_const_endpoints_hasDerivAt`, and `Papers.arxiv_1411_0155.bangBang_sensitivity_nondegenerate` in [NeighborhoodSensitivity.lean](Papers/arxiv_1411_0155/NeighborhoodSensitivity.lean).

## Source & Attribution

- **Title**: *Multifunctions of Bounded Variation, Preliminary Version I*
- **Author(s)**: R. B. Vinter
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1411.0155 (`arXiv:1411.0155v3`, 2014-11-01); arXiv math.OC (2014)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory formalizes R. B. Vinter's *Multifunctions of Bounded Variation, Preliminary Version I* (`main.tex`, compiled lines 1–2365 up to `\end{document}`, 0 figures; lines 2366–2797 appear after `\end{document}` and are ignored).

All definitions, propositions, examples, counterexamples, and adjusted formulations are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_1411_0155`, using canonical carriers from `Mathlib` and two existing `PaperLib` leaves (`PaperLib.Analysis.ODE.Caratheodory` and `PaperLib.MeasureTheory.Measure.SignedRieszMarkov`).

Three compiled propositions admit edge-case counterexamples as literally stated in `arXiv:1411.0155v3`; each is explicitly disproved by a formal counterexample on genuine Euclidean/metric carriers and proved under its sharp amended hypotheses alongside all downstream results (see `## Formalization Notes`):

1. **Proposition 3.2 (Eq. (3.4))**: requires `0 < \delta' < \bar{\delta}` (rather than `\delta' \le \delta \le \bar{\delta}`), proved in `toReal_cumVarDelta_sub_le_of_subset` and `cumVarDelta_sub_le_of_subset`, with boundary counterexample at `\delta' = \delta = \bar{\delta}` (`counterexample_prop_simple_eq_deltaBar`).
2. **Proposition 4.3 (Eq. (4.8))**: requires a nondecreasing modulus (`MonotoneOn \theta (Ici 0)`), proved in `norm_partialVarMeasure_Icc_sub_le` alongside canonical monotone modulus `canonicalModulus`, with non-monotone counterexample `counterexample_prop4_3_nonmonotone_modulus`.
3. **Proposition 5.1(b)–(c) (Eqs. (5.6)–(5.8))**: proved verbatim at `h = 0` (`hasDerivWithinAt_controlCost_Ici_zero`, `hasDerivWithinAt_controlCost_Iic_zero`, `hasDerivAt_controlCost_zero`), while for `h \ne 0` both nominal-trajectory evaluation along `\bar{x}` and endpoint clamping under mere endpoint continuity fail in every neighborhood of `0` (`counterexample_prop5_1_along_xBar_ne`, `counterexample_prop5_1_clamping_nondiff`). Sharp neighborhood-of-`0` repairs along `x^h` and under locally constant endpoint controls are proved in `exists_pos_incremental_oneSided_deriv`, `exists_pos_outward_oneSided_deriv`, `exists_pos_const_endpoints_oneSided_deriv`, and `exists_pos_const_endpoints_hasDerivAt`.

## Module Map

| Module | Source Correspondence (`main.tex`) | Key Declarations (`Papers.arxiv_1411_0155.*`) |
| --- | --- | --- |
| [Papers/arxiv-1411.0155.lean](Papers/arxiv_1411_0155/) | Full paper root export | Imports all 13 modules below |
| [CumVar.lean](Papers/arxiv_1411_0155/CumVar.lean) | Section 2 (L268–373): Eqs. (2.1), (2.4), (2.5), Def 2.1, Elems (a)–(c), (2.6) | `IntervalPartition`, `trajectoryTube`, `partVarSum`, `cumVarEpsDelta`, `cumVarDelta`, `cumVar`, `HasBoundedVariationAlong`, `hausdorffEDist_le_cumVarEpsDelta_sub` |
| [CumVarExample.lean](Papers/arxiv_1411_0155/CumVarExample.lean) | Section 2 Example (L402–442) | `exampleMap`, `exampleMF`, `exampleSimpleVar`, `cumVar_exampleMF_eq`, `hasBoundedVariationAlong_exampleMF`, `etaSimpleStieltjes`, `etaRefinedStieltjes`, `setIntegral_one_etaSimpleStieltjes_sub_etaRefinedStieltjes_pos` |
| [Continuity.lean](Papers/arxiv_1411_0155/Continuity.lean) | Section 3 (L446–667): Prop 3.1, Prop 3.2 (Eq. (3.4)) | `setLimRight`, `setLimLeft`, `tendsto_hausdorffEDist_setLim*`, `exists_countable_continuous_hausdorffEDist`, `cumVarDelta_sub_le_of_subset`, `cumVar_sub_le_cumVarDelta_sub`, `counterexample_prop_simple_eq_deltaBar` |
| [EndpointModification.lean](Papers/arxiv_1411_0155/EndpointModification.lean) | Section 3 & Appendix (L676–825, 1832–1934, 2088–2158): Prop 3.3, Eq. (3.8), Appendix right-continuity identity, Eq. (3.9) at `S` | `endpointModifiedMF`, `hasBoundedVariationAlong_endpointModifiedMF`, `cumVarDelta_le_iSup_add_jumpRight_of_lt`, `tendsto_cumVar_endpointModifiedMF_nhdsGT_left` |
| [EndpointJumpInterior.lean](Papers/arxiv_1411_0155/EndpointJumpInterior.lean) | Section 3 & Appendix (L676–825, 1991–2084): Eq. (3.10) on `(S, T)`, Eq. (3.11) | `cumVarDelta_eq_endpointModifiedMF_add_of_mem_Ioo`, `cumVar_eq_endpointModifiedMF_add_of_mem_Ioo`, `cumVarDelta_endpointModifiedMF_sub_eq`, `cumVar_endpointModifiedMF_sub_eq` |
| [EndpointContinuity.lean](Papers/arxiv_1411_0155/EndpointContinuity.lean) | Section 3 & Appendix (L676–825, 2162–2338): Appendix right-endpoint jump identities, Eqs. (3.9) & (3.10) at `T` | `cumVar_eq_iSup_add_jumpRight`, `tendsto_cumVar_endpointModifiedMF_nhdsLT_right`, `cumVar_eq_endpointModifiedMF_add_at_right`, `tendsto_cumVar_nhdsGT_left_of_jump_zero`, `tendsto_cumVar_nhdsLT_right_of_jump_zero`, `prop2_3_witnessMF`, `prop2_3_nondegenerate` |
| [PartialVariationMeasure.lean](Papers/arxiv_1411_0155/PartialVariationMeasure.lean) | Section 4 (L901–1208): Prop 4.1, Def 4.2 | `evalVecMeasure`, `pairVecMeasure`, `integralVecMeasure`, `discretePartialMeasure`, `exists_partialVarMeasure_weakStar`, `partialVarMeasure`, `tendsto_pairVecMeasure_partialVarMeasure`, `partialVarMeasure_unique`, `norm_partialVarMeasure_le` |
| [PartialVariationEstimate.lean](Papers/arxiv_1411_0155/PartialVariationEstimate.lean) | Section 4 (L1209–1422): Prop 4.3 (Eq. (4.8)) | `norm_partialVarMeasure_Icc_sub_le`, `canonicalModulus`, `norm_partialVarMeasure_singleton_le`, `partialVarMeasure_singleton_eq_zero_of_tendsto_nhds*`, `partialVarMeasure_linearTestMap_nondegenerate`, `counterexample_prop4_3_nonmonotone_modulus` |
| [DelayedControl.lean](Papers/arxiv_1411_0155/DelayedControl.lean) | Section 5 (L1492–1743): Eqs. (5.1), (5.2), (5.4), (5.5), (5.10), Prop 5.1(a), Eqs. (5.11)–(5.12) | `delayedControl`, `delayedField`, `stateSol`, `controlCost`, `costateSol`, `norm_stateSol_delayedControl_sub_le`, `exists_pos_hasBoundedVariationAlong_delayedField_stateSol`, `tendsto_adjoint_linearization`, `tendsto_adjoint_linearization_delayedField` |
| [ShiftedMeasureLimits.lean](Papers/arxiv_1411_0155/ShiftedMeasureLimits.lean) | Section 5 (L1744–1815): Eqs. (5.13)–(5.16) | `tendsto_inv_mul_integral_sub_partialVarMeasure_right`, `tendsto_inv_mul_integral_sub_partialVarMeasure_left` |
| [OneSidedSensitivity.lean](Papers/arxiv_1411_0155/OneSidedSensitivity.lean) | Section 5 (L1594–1828): Prop 5.1(b)–(c) at `h = 0` (Eqs. (5.6)–(5.8)) | `tendsto_controlCost_right_deriv_zero`, `hasDerivWithinAt_controlCost_Ici_zero`, `tendsto_controlCost_left_deriv_zero`, `tendsto_controlCost_left_diff_quotient_zero`, `hasDerivWithinAt_controlCost_Iic_zero`, `hasDerivAt_controlCost_zero` |
| [NeighborhoodSensitivity.lean](Papers/arxiv_1411_0155/NeighborhoodSensitivity.lean) | Section 5 (L1594–1638): repaired Prop 5.1(b)–(c) near `h = 0` | `partialVarMeasure_congr_Icc`, `exists_pos_incremental_oneSided_deriv`, `exists_pos_outward_oneSided_deriv`, `exists_pos_const_endpoints_oneSided_deriv`, `exists_pos_const_endpoints_hasDerivAt`, `bangBang_sensitivity_nondegenerate` |
| [Prop51Counterexamples.lean](Papers/arxiv_1411_0155/Prop51Counterexamples.lean) | Section 5 (L1594–1638): Prop 5.1(b)–(c) for `h \ne 0` | `counterexample_prop5_1_along_xBar_ne`, `counterexample_prop5_1_clamping_nondiff` |

## Notation & Minor Typographical Notes

- Section 1, Eq. (1.4) (`main.tex:198`) prints `\inf` in place of `\sup` in the Hausdorff distance formula; the standard Hausdorff distance (`Metric.hausdorffEDist`) matches all uses in the paper.
- The Section 2 Example (`main.tex:424, 437`) prints the label of Proposition 3.2 in place of Definition 2.1 and `\eta_{\mathrm{strict}}` for `\eta_{\mathrm{simple}}`.
- Eq. (5.7) (`main.tex:1626`) prints `J(u^h(.)) - J(u^h(.))` in the numerator instead of `J(u^h(.)) - J(u^{h'}(.))`; the formalization uses the intended left difference quotient `(J(u^{h'}) - J(u^h)) / (h' - h) = (J(u^h) - J(u^{h'})) / (h - h')`.
- Section 5, system `(S)` (`main.tex:1502`) prints `x(0) = x_0` while Proposition 5.1 (`main.tex:1603`) specifies `x(S) = x_0`; the formalization uses the general initial time `x(S) = x_0`. Similarly, `(S2)(iii)` (`main.tex:1579`) omits the displacement factor `(x - x')` applied to `\nabla_x f(x', u)` in the Taylor remainder bound; the formalization uses `\|f x v - f x' v - fderiv ℝ (fun z ↦ f z v) x' (x - x')\| \le \theta \|x - x'\| \cdot \|x - x'\|`.
- Minor sign, index, and limit-argument slips inside intermediate proof displays of Proposition 3.3's Appendix (`main.tex:1905–2081`) and Proposition 5.1's proof (`main.tex:1687, 1751, 1779`) do not affect the formalized theorems.
