# Formalization of `arXiv:1407.0662v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *New Approach to the Stability of Chemical Reaction Networks: Piecewise Linear in Rates Lyapunov Functions*
- **Author(s)**: M. Ali Al-Radhawi, David Angeli
- **Copyright**: Copyright © 2014 M. Ali Al-Radhawi, David Angeli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1407.0662 (`arXiv:1407.0662v2`); DOI: https://doi.org/10.1109/TAC.2015.2427691; arXiv math.OC (2014)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Axiom Footprint

This directory contains a complete Lean 4 formalization of M. Ali Al-Radhawi and David Angeli's paper on Piecewise Linear in Rates (PWLR) Lyapunov functions for Chemical Reaction Networks (CRNs), strictly inside `namespace Papers.arxiv_1407_0662`.

- **Axioms**: Every theorem in `Papers.arxiv_1407_0662` is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.
- **Scope**: All definitions, propositions, lemmas, theorems, corollaries, algorithms, and illustrative/biochemical examples from Sections I–VI and the Appendix of `arXiv:1407.0662v2` are formalized. Numerical trajectory simulation plots (such as Figure 2 / Figure 4 phase portraits and time-series trajectories) are outside the theorem scope. Mathematical errata discovered during formalization are documented with verified counterexamples and sharp repaired theorems in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Coverage | Key Declarations |
| --- | --- | --- |
| `Defs.lean` | Section II (CRNs, admissible kinetics $\mathscr{K}_\Gamma$, siphons, deadlocks, subnetworks) | `ReactionNetwork`, `IsAdmissibleKinetics`, `IsWellPosedNetwork`, `IsConservative`, `IsSiphon`, `IsCriticalSiphon`, `IsDeadlock`, `siphonSubnetwork` |
| `KineticsRealization.lean` | Section II (mass-action admissibility & local realization in $\mathscr{K}_\Gamma$) | `massActionKinetics`, `isAdmissibleKinetics_massActionKinetics`, `exists_admissibleKinetics_with_rate_and_jacobian` |
| `PWLRDefs.lean` | Section III.A–B (conic partitions, PWLR/convex PWLR functions, $\dot{V}$, Lyapunov/LaSalle/stability definitions, **C2**, **C4$'$**) | `OrderedConicPartition`, `IsContinuousPWL`, `cvxPWL`, `pwlrDot`, `cvxPwlrDot`, `IsPWLRLyapunovOn`, `IsCvxPWLRLyapunovForFamily`, `SatisfiesLaSalleOn`, `IsGloballyAsymptoticallyStableOn` |
| `PartitionCones.lean` | Section III.A–D (Proposition 1, reduced matrix $\tilde{H}$, neighbor graph $\mathcal{N}_k$, Lemmas 1–2, **C1**/**C3**/**C4**) | `exists_orderedConicPartition`, `reducedRows`, `neighborSet`, `switchedRow`, `lemma1_cont_induction`, `lemma2_conic_basis`, `SatisfiesC1`, `SatisfiesConePosDef`, `SatisfiesC3`, `SatisfiesC3Convex`, `SatisfiesC4` |
| `CRNTrajectories.lean` | Section II–III (stoichiometric classes $\mathscr{C}_{x_0}$, conservative compactness, Brouwer equilibria, Grönwall uniqueness, global ODE solutions) | `isCompact_stoichClass_of_isConservative`, `nonempty_equilibriumSet_of_isBounded_stoichClass`, `exists_equilibrium_on_siphonFace_of_isBounded`, `isCRNSolution_unique`, `exists_isCRNSolution_of_isBounded_stoichClass` |
| `DiniChainRule.lean` | Section III.B–C (Lipschitz PWL regularity, upper Dini derivative chain rule, Danskin formula, trajectory monotonicity) | `upperRightDini_pwlr_le_pwlrDot`, `antitoneOn_pwlr_along_solution`, `antitoneOn_cvxPWL_along_solution` |
| `ConvexCheckingAndAlg.lean` | Section III.D & V.B (Theorem 5 checking criteria for convex PWLR functions, Algorithm 1 & Theorem 12) | `theorem5_cvx_sufficiency`, `theorem5_checkcvx_iff`, `theorem5_redundant_row_counterexample`, `alg1Step`, `alg1Step_eq_self_of_isAlg1Closed`, `theorem12_alg` |
| `LyapunovStability.lean` | Section III.B (Theorem 2 Lyapunov/LaSalle convergence, Corollary 3 uniqueness & global asymptotic stability) | `theorem2_lyap`, `corollary3_global_stability`, `corollary3_cvx_of_isConservative` |
| `CheckingCriteria.lean` | Section III.C (Theorem 4 checking criteria for continuous PWLR functions, sharp cone-positive-definite repair, Erratum 1 counterexample) | `theorem4_checkcont_iff_conePosDef`, `theorem4_checkcont_convex_iff`, `theorem4_convex_iff_c3Convex`, `theorem4_c2_insufficient_counterexample` |
| `ConvexVsContPWLR.lean` | Section III.E (Clarke tangent cones, Lemmas 3–4, Theorem 6 equivalence of continuous and convex PWLR Lyapunov existence) | `clarkeTangentCone_eq_pwlTangentCone`, `lemma3_tan`, `lemma4_cone_addition_open`, `lemma4_endpoint_counterexample`, `theorem6_cont_vs_cvx`, `theorem6_cont_vs_cvx_of_unrestricted_partition` |
| `LaSalleGraphical.lean` | Section III.F (graphical neighbor sets $L_{qi}, L_q$, cumulative vs. raw iteration, **C5i**/**C5$'$i**/**C5**, face restrictions) | `lasalleNeighbors`, `lasalleReachable`, `lasalleIterSpecies`, `rawLasalleRegionIter_period_two_remark`, `SatisfiesC5i`, `SatisfiesC5Primei`, `SatisfiesC5`, `SatisfiesC5AllSiphons` |
| `LaSalleProposition.lean` | Section III.F (Baire-category interior/face LaSalle theorems, siphon support persistence, Proposition 7) | `theorem_lasalle_interior_c5i`, `theorem_lasalle_interior_cvx_c5Primei`, `siphon_persistence_along_isCRNSolution`, `proposition7_lasalle_posOrthant`, `proposition7_lasalle_allSiphons` |
| `NecessaryConditions.lean` | Section IV.A–B (Theorem 8 $P_0$-matrix Jacobian, stoichiometric sign cones, Theorem 9 necessary condition, Corollary 10 critical deadlocks) | `theorem8_jacobian_isP0Matrix`, `stoichSignPartition`, `theorem9_necessary`, `corollary10_criticalDeadlock` |
| `FixedPartitionLP.lean` | Section V.A (Fixed-partition LP construction, Theorem 11, Erratum 1 LP counterexample) | `FixedPartitionLP`, `FixedPartitionLPConvex`, `theorem11_fixedH`, `theorem11_fixedH_convex`, `theorem11_fixedH_c2_insufficient_without_convexity` |
| `MaxMinLyapunov.lean` | Section V.C (Theorem 13 max-min PWLR Lyapunov function & conservative persistence/GAS, Theorem 14 reversible reactions & Erratum counterexample) | `maxMinMatrix`, `theorem13_maxmin`, `uniqueInputProductReactions`, `addReverseReactions`, `theorem14_reversible_maxmin`, `theorem14_column_condition_counterexample` |
| `ConsensusDynamics.lean` | Section VI.A (weighted digraph `Matrix.outLaplacian` Perron–Frobenius, Corollary 15 nonlinear consensus sharp repair & Errata A–B counterexamples) | `exists_pos_vecMul_outLaplacian_eq_zero`, `corollary15_consensus_repaired`, `corollary15_same_kinetics_counterexample`, `corollary15_column_condition_counterexample` |
| `Examples.lean` | Section I, Section VI.B Examples 1–6, Section VI.C Double Futile Cycle (11 species, 12 reactions) | `weightedL1Matrix`, `l1_weighted_stoich_isCvxPWLRLyapunov`, `example1CRN`–`example6CRN`, `doubleFutileCycleCRN` |

## Formalization Notes

This section records mathematical clarifications and localized repairs identified in the compiled LaTeX source of M. Ali Al-Radhawi and David Angeli, *"New Approach to the Stability of Chemical Reaction Networks: Piecewise Linear in Rates Lyapunov Functions"* (`arXiv:1407.0662v2`) during formalization. Where a stated condition requires refinement, each entry gives the exact source location, a compiling Lean 4 counterexample on genuine network/conic carriers, and the sharp repaired statement proved in `Papers/arxiv-1407.0662/`.

---

### 1. Theorems 4 and 11: **C2** is insufficient for positive definiteness without convexity

- **Location**: `arXiv:1407.0662v2`, Section III.C, Theorem 4 (conditions **C1**–**C4**); Section V.A, Theorem 11 (fixed-partition linear program).
- **Issue**: Condition **C2** ($\ker(C) = \ker(\Gamma)$) together with **C1**, **C3**, and **C4** guarantees $V(r) \ge 0$ everywhere and $V(r) = 0$ on $\ker(\Gamma)$, but does **not** prevent a nonconvex continuous PWLR function from vanishing on a ray $r \in \mathcal{R}_k \setminus \ker(\Gamma)$ where $c_k^\top r = 0$ while $c_\ell^\top r \ne 0$ for another row $\ell$. Thus **C1** + **C2** + **C3** + **C4** (and feasibility of the general fixed-partition LP of Theorem 11) does not imply positive definiteness of $\tilde{V}$ relative to $\ker(\Gamma)$.
- **Counterexamples**:
  - `Papers.arxiv_1407_0662.theorem4_c2_insufficient_counterexample` (`CheckingCriteria.lean`): explicit 4-species, 4-reaction well-posed CRN with a compatible 3-hyperplane conic partition and coefficient matrix $C$ satisfying **C1**, **C2**, **C3**, and **C4**, yet failing positive definiteness on a positive admissible rate vector $r \notin \ker(\Gamma)$ (and hence failing `IsPWLRLyapunovForFamily`).
  - `Papers.arxiv_1407_0662.theorem11_fixedH_c2_insufficient_without_convexity` (`FixedPartitionLP.lean`): explicit 2-species, 3-reaction well-posed CRN with a compatible stoichiometric-refining partition and feasible `FixedPartitionLP` solution failing positive definiteness.
- **Sharp Repair**:
  - For general (possibly nonconvex) continuous PWLR functions, replacing **C2** by cone-wise positive definiteness `SatisfiesConePosDef` ($c_k^\top r = 0 \iff \Gamma r = 0$ for $r \in \mathcal{R}_k$) yields an exact if-and-only-if characterization (`theorem4_checkcont_iff_conePosDef` in `CheckingCriteria.lean`, `theorem11_fixedH` in `FixedPartitionLP.lean`).
  - When convexity holds (**C3** with $\eta_{kj} \ge 0$, `SatisfiesC3Convex`), **C2** is both necessary and sufficient (`theorem4_checkcont_convex_iff` in `CheckingCriteria.lean`, `theorem11_fixedH_convex` in `FixedPartitionLP.lean`).

---

### 2. Theorem 5: Necessity of **C4$'$** fails in the presence of LP-dominated redundant rows

- **Location**: `arXiv:1407.0662v2`, Section III.D, Theorem 5.
- **Issue**: Theorem 5 states that a convex PWLR function $\tilde{V}(r) = \max_k |c_k^\top r|$ is a Lyapunov function for $\mathscr{N}_\Gamma$ *if and only if* **C2$'$** and **C4$'$** hold, without an irredundancy hypothesis on the rows of $C$. Even when no two rows of $C$ are scalar multiples of one another (pairwise linear independence), a row $c_k$ can be strictly dominated by a convex combination of other rows (so its active cone has empty interior and never determines $\max_\ell |c_\ell^\top r|$). Such a redundant row need not satisfy **C4$'$** even though $\tilde{V}$ is a valid convex PWLR Lyapunov function.
- **Counterexample**: `Papers.arxiv_1407_0662.theorem5_redundant_row_counterexample` (`ConvexCheckingAndAlg.lean`): well-posed CRN and matrix $C$ with pairwise linearly independent rows such that `IsCvxPWLRLyapunovForFamily N C` holds while `SatisfiesC4Prime N C` fails on a dominated row.
- **Sharp Repair**: Sufficiency holds unconditionally (`theorem5_cvx_sufficiency`), and the full equivalence holds under irredundancy `HasNonemptyActiveCones C` (`theorem5_checkcvx_iff` in `ConvexCheckingAndAlg.lean`).

---

### 3. Lemma 4: Conic sum inclusion fails at convex-combination endpoints $\alpha \in \{0, 1\}$

- **Location**: `arXiv:1407.0662v2`, Section III.E, Lemma 4 (Appendix proof).
- **Issue**: Lemma 4 asserts that for $r = \alpha r_1 + (1 - \alpha) r_2$ with $r_1, r_2 \in G$, $0 \le \alpha \le 1$, the full Minkowski sum $T_{r_1} G \oplus T_{r_2} G$ is contained in $T_r \operatorname{co}(G)$. At the endpoints $\alpha = 0$ or $\alpha = 1$, $r$ equals $r_2$ or $r_1$, and tangent directions from the opposite point need not belong to $T_r \operatorname{co}(G)$.
- **Counterexample**: `Papers.arxiv_1407_0662.lemma4_endpoint_counterexample` (`ConvexVsContPWLR.lean`): explicit polyhedral sublevel set $G = \{r : V(r) \le 1\}$ with $r_1, r_2 \in G$ and $\alpha = 1$ ($r = r_1$) where $0 + w \in T_{r_1} G + T_{r_2} G$ lies outside $T_{r_1} \operatorname{co}(G)$.
- **Sharp Repair**: The unweighted sum inclusion $T_{r_1} G + T_{r_2} G \subseteq T_r \operatorname{co}(G)$ holds for all strict interior combinations $\alpha \in (0, 1)$ (`lemma4_cone_addition_open`), and the weighted inclusion $\alpha T_{r_1} G + (1 - \alpha) T_{r_2} G \subseteq T_r \operatorname{co}(G)$ holds for all $\alpha \in [0, 1]$ (`lemma4_cone_addition_convex` in `ConvexVsContPWLR.lean`).

---

### 4. Section III.F, Proposition 7: Graphical LaSalle iteration, positive inflows, and boundary faces

- **Location**: `arXiv:1407.0662v2`, Section III.F (recursive definition of $L_k^{(j)}$, terminal species set $\bar{I}_k$, and Proposition 7).
- **Issue (a) — Non-cumulative graphical iteration**: The recursive formula $L_k^{(j)} = \bigcup_{\ell \in L_k^{(j-1)}} L_\ell$ omits taking the union with the previous iterate, so on a bipartite transition graph the sequence $L_k^{(j)}$ can oscillate with period $2$ and fail to stabilize, whereas the intended proof argument accumulates all reachable chambers.
  - **Counterexample**: `Papers.arxiv_1407_0662.rawLasalleRegionIter_period_two_remark` (`LaSalleGraphical.lean`): on the reversible pair $X_0 \rightleftharpoons X_1$, `rawLasalleRegionIter` alternates with period $2$ for all $m \in \mathbb{N}$ while the cumulative closure `lasalleRegionIter` stabilizes at $m = 1$ to `Set.univ`.
- **Issue (b) — Positive inflow rates (`IsPositiveInflows`)**: Assumptions **A1**–**A4** in Section II constrain only reactions with at least one reactant ($\alpha_{ij} > 0$) and do not forbid an inflow reaction ($M_j = \emptyset$) from having rate $R_j(x) = 0$. Trajectory support persistence (`siphon_persistence_along_isCRNSolution`, showing that the eventual zero-set of a trajectory is empty or a siphon) requires strictly positive inflow rates `IsPositiveInflows N R_rate`, which holds automatically for positive mass-action kinetics (`isPositiveInflows_massActionKinetics`) and vacuously for networks without inflows (`isPositiveInflows_of_inflowReactions_eq_empty`).
- **Issue (c) — Interior vs. boundary stoichiometric classes**: Proposition 7 states condition **C5** over $\mathscr{N}_\Gamma$ and its critical subnetworks (`SatisfiesC5` / `SatisfiesCvxC5`), noting that noncritical siphons correspond to separate stoichiometric compatibility classes. Accordingly, `SatisfiesC5` establishes the LaSalle condition for every stoichiometric class with strictly positive initial state $x_0 \in \mathbb{R}_{>0}^n$ (`proposition7_lasalle_posOrthant`, `proposition7_lasalle_cvx_posOrthant`, `proposition7_lasalle_noCriticalSiphons_interior`), while trajectories starting on an arbitrary boundary stoichiometric class $x_0 \in \mathbb{R}_{\ge 0}^n$ may lie on a noncritical siphon face and are handled by checking all iterated siphons (`SatisfiesC5AllSiphons` / `SatisfiesCvxC5AllSiphons` in `proposition7_lasalle_allSiphons`, `proposition7_lasalle_cvx_allSiphons`).
- **Sharp Repair**: Using cumulative reachability (`lasalleRegionIter` / `lasalleReachable`), monotonicity guarantees stabilization in at most $2|K|$ steps (`lasalleRegionIter_stabilizes` in `LaSalleGraphical.lean`), and the interior and boundary-face LaSalle theorems hold cleanly under `IsPositiveInflows` (`LaSalleProposition.lean`).

---

### 5. Section V.B, Theorem 12 (Algorithm 1): Reactant-sign consistency and collinear-row elimination

- **Location**: `arXiv:1407.0662v2`, Section V.B, Algorithm 1 (Steps 1–5) and Theorem 12 (Appendix proof).
- **Clarification & Local Refinement**:
  - **Reactant-sign consistency (`hcons`)**: The permissible region $\mathcal{P}(c_k)$ and row augmentation $c_k + \nu_{ki} \gamma_i$ presuppose that $\nu_{ki} = \operatorname{sgn}(c_{kj})$ is well-defined across all $j \in J_{ki}$ (condition **C4$'$**(a)), which is not automatically preserved by arbitrary row augmentations. Accordingly, `theorem12_alg` (`ConvexCheckingAndAlg.lean`) explicitly takes `HasConsistentReactantSigns` on every row of the terminated matrix (alongside nonempty rows and **C2$'$**).
  - **Collinear-pair elimination & full-row sweep**: Step 3 of Algorithm 1 states "eliminating linearly dependent pairs of rows" without specifying which representative to keep. To ensure that termination $C_{k+1} = C_k$ yields $\mathcal{W}(c_r) \subseteq \mathcal{P}(c_r)$ (and hence **C4$'$**(b)) without discarding a dominating row, `alg1Step` sweeps over all current rows, skips zero candidates, and retains the larger-norm representative among collinear pairs (`insertCollinearMax`). Fixed points of `alg1Step` are characterized by `IsAlg1Closed` (`isAlg1Closed_of_alg1Step_eq`, `alg1Step_eq_self_of_isAlg1Closed`, `alg1Step_eq_self_iff_isAlg1Closed`), from which `theorem12_alg` proves `IsCvxPWLRLyapunovForFamily`.

---

### 6. Theorem 14 and Corollary 15: Column-vs-row condition for reversible reactions and sign/kinetics of $F^-$ in consensus

- **Location**: `arXiv:1407.0662v2`, Section V.C, Theorem 14; Section VI.A, Corollary 15.
- **Issue (a) — Column-vs-row slip**: Both Theorem 14 and Corollary 15 state in prose an "equivalently" condition that each column of $\Gamma$ (or $-L$) corresponding to a reversed reaction has at most one positive entry. However, the true graphical condition stated in the first sentence of Theorem 14 — and required in its Appendix proof — is that every *product species* of the reversed reaction has **only that reaction as an input** (i.e., each corresponding *row* of $\beta$, or off-diagonal *row* of $-L$, has at most one positive entry). A column having a single positive entry does not prevent that product species from having multiple input reactions.
  - **Counterexamples**:
    - `Papers.arxiv_1407_0662.theorem14_column_condition_counterexample` (`MaxMinLyapunov.lean`): conservative 3-species, 3-reaction network $X_1 \to X_2$, $X_3 \to X_2$, $2 X_2 \to X_1 + X_3$ satisfying Theorem 13 with $v = (1,1,1)$; column $1$ of $\Gamma$ has a single positive entry (at $X_2$), yet adding the reverse $X_2 \to X_1$ yields admissible mass-action kinetics with strictly positive `cvxPwlrDot`.
    - `Papers.arxiv_1407_0662.corollary15_column_condition_counterexample` (`ConsensusDynamics.lean`): 3-node strongly connected star $1 \leftrightarrow 0 \leftrightarrow 2$, where column $1$ of $-L$ has a single positive entry yet reversing node $1$'s outgoing edge causes $\max_j F_j - \min_j F_j$ to strictly increase along a positive trajectory.
- **Issue (b) — Kinetics class of $F^-$ in Corollary 15**: Corollary 15 writes $F^+, F^- \in \mathscr{K}_{-L}$ for $\dot{x} = -L(F^+(x) - F^-(x))$. Because $-L$ has positive off-diagonal entries and negative diagonal entries, $F^- \in \mathscr{K}_{-L}$ allows $F^-_j$ to depend on $x_j$ just like $F^+_j$. Taking $F^+(x) = x$ and $F^-(x) = 2x$ produces the anti-consensus ODE $\dot{x} = +Lx$, which exits the nonnegative orthant and diverges exponentially.
  - **Counterexample**: `Papers.arxiv_1407_0662.corollary15_same_kinetics_counterexample` (`ConsensusDynamics.lean`): on the 2-node strongly connected digraph, $F^+(x) = x$ and $F^-(x) = 2x$ both lie in $\mathscr{K}_{-L}$, yet starting at $(2, 1)$ gives $x(t) = (\frac{3}{2} + \frac{1}{2} e^{2t}, \frac{3}{2} - \frac{1}{2} e^{2t})$, exiting $\mathbb{R}_{\ge 0}^2$ with $|F_0(x(t)) - F_1(x(t))| = e^{2t} \to \infty$.
- **Sharp Repairs**:
  - Theorem 14 holds under the true unique-input-product condition `V' ⊆ uniqueInputProductReactions N` (`theorem14_reversible_maxmin` in `MaxMinLyapunov.lean`).
  - Corollary 15 holds when $F^+$ has forward kinetics (`IsForwardConsensusKinetics`), $F^-$ is supported on `uniqueInputNodes A` with *reverse-reaction* kinetics depending on the downstream neighbors `{i ≠ j | A i j > 0}` (`IsReverseConsensusKinetics`), yielding boundedness, monotonicity of $\max_j F_j$ and $\min_j F_j$, and asymptotic consensus $\lim_{t \to \infty} F_i(x(t)) = c$ (`corollary15_consensus_repaired` in `ConsensusDynamics.lean`).

---

### 7. Section VI.B, Example 4: Parameter swap $k_1 \leftrightarrow k_3$ in the equilibrium existence threshold

- **Location**: `arXiv:1407.0662v2`, Section VI.B, Example 4 (for $X_3 \xrightarrow{k_1} X_1$, $0 \xrightarrow{k_2} X_2$, $X_1 + X_2 \xrightarrow{k_3} X_3$ with conserved quantity $A = x_1(0) + x_3(0)$).
- **Issue**: The text states that a positive equilibrium exists if $A > k_2 / k_3$ and trajectories grow unbounded if $A \le k_2 / k_3$. In fact, at equilibrium $k_1 x_3 = k_2 = k_3 x_1 x_2$, so $x_3 = k_2 / k_1$ and $x_1 = A - k_2 / k_1 > 0 \iff A > k_2 / k_1$. Whenever $k_2 / k_3 < A \le k_2 / k_1$ (for instance $k_1 = 1, k_2 = 2, k_3 = 10, A = 1$), the stated condition $A > k_2 / k_3$ holds while no equilibrium exists and every forward trajectory has unbounded $X_2$ coordinate.
- **Counterexample & Sharp Repair**: `Papers.arxiv_1407_0662.example4CRN_equilibriumSet_gt`, `example4CRN_equilibriumSet_le_empty`, and `example4CRN_solution_unbounded_le` (`Examples.lean`) prove the exact dichotomy at $A > k_2 / k_1$ vs. $A \le k_2 / k_1$.
