# Linear Elliptic System with Nonlinear Boundary Conditions without Landesman–Lazer Conditions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of ALzaki Fadlallah, *Linear elliptic system with
nonlinear boundary conditions without Landesman-Lazer conditions* (`arXiv:1411.3184v1`, 2014),
proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
external megatheorem axioms and zero open-conjecture hypotheses.

## Formalization Notes

All notes below pertain to the compiled portion of `main.tex` up to
`\end{document}` at line 376 (`arXiv:1411.3184v1`, dated 2014-11-12).

---

### 1. Potential-Matrix Scope in Section 2 (`A = 0` Resonance vs. Coercive `(A1)` / `(A2)`)

* **Source location (`arXiv:1411.3184v1`)**: Abstract (lines 42–46), Section 1 (lines 68–72),
  Theorem 2.1 (lines 209–212), Section 2 proof (lines 221–241), and Example 2.1 / Eq. (2.3)
  (lines 279–288).
* **Issue in the paper**:
  1. Section 1 (lines 68–72) introduces the diagonal potential condition `(A1)` ($a_i \ge 0$ on
     $\Omega$ and $a_i > 0$ on a positive-measure subset) and the matrix potential condition `(A2)`
     ($A(x)$ positive semidefinite on $\Omega$, strictly positive definite on a positive-measure
     subset, and $a_{ij} \in L^p(\Omega)$ with $p > N/2$ for $N \ge 3$, $p > 1$ for $N = 2$),
     noting on line 206 that *"If $Q$ has a compact inverse $Q^{-1}$ then by Leray-Schauder theory
     Eq. (2.1) has a solution."*
  2. However, the statement of Theorem 2.1 (lines 209–212) omits `(A2)` and does not specify
     hypotheses on $A(x)$, while the proof on lines 221–241 asserts that $Lu = h$ is solvable if
     and only if $Ph = 0$ and that $\ker Q = \operatorname{Im} P \simeq \mathbb{R}^k$ consists of
     all constant vectors $c \in \mathbb{R}^k$.
  3. Both assertions fail when $A(x) \not\equiv 0$:
     - Under `(A1)` or `(A2)`, the bilinear form $B_A(u, v) = \int_\Omega \nabla u \cdot \nabla v +
       \int_\Omega \langle A(x) u, v \rangle$ is coercive on $H^1(\Omega; \mathbb{R}^k)$, so
       $\ker L = \{0\}$ (not $\mathbb{R}^k$), $Lu = h$ is uniquely solvable for **every** $h \in
       L^2(\partial\Omega; \mathbb{R}^k)$ regardless of whether $Ph = 0$, and the nonlinear system
       is solvable by Lax–Milgram + compact boundary trace + Schauder's fixed-point theorem without
       requiring $\bar{h} = 0$ or `(G3)`–`(G4)` (exactly as stated on line 206).
     - Conversely, if $A(x)$ is merely smooth and positive semidefinite (as written in the Abstract,
       line 43, and Example 2.1, line 288, *"where $A(x)$ is positive semidefinite matrix"*), so
       that $A(x)$ has a nontrivial constant kernel in some components and is coercive in others
       (for example $A(x) = \operatorname{diag}(1, 0)$), Theorem 2.1 **fails even for $h \equiv 0$**:
       the coercive first component pins down $\|u_1\|_{L^2(\partial\Omega)}$ independently of the
       free constant shift $(0, c_2) \in \ker A$, which can obstruct the resonance compatibility
       condition $\int_{\partial\Omega} g_2(u_1, u_2)\,d\sigma_\partial = 0$ for every $(u_1, u_2)$
       even when $g$ satisfies `(G1)`, `(G3)`, and `(G4)`.
* **Formal resolution & machine-checked counterexamples**:
  - **Resonance case ($A = 0$)**: `Papers.arxiv_1411_3184.ResonanceExistence` formalizes the full
    Lyapunov–Schmidt / Leray–Schauder degree argument of Section 2 (`zeroMeanNeumannInverseL`,
    `linearNeumannSolvable_iff_systemBoundaryMean_eq_zero`,
    `exists_weakSolution_zeroPotential_of_lipschitz`, `theorem_main_zeroPotential`) for $A = 0$,
    where $\ker L = \operatorname{Im} P \simeq \mathbb{R}^k$ and $Lu = \psi \iff P\psi = 0$ hold
    verbatim.
  - **Coercive potential case (`(A2)` and `(A1)`)**: `Papers.arxiv_1411_3184.CoerciveExistence`
    formalizes subcritical Sobolev–Hölder continuity and Rellich–Kondrachov coercivity of $B_A$
    (`isCoercive_potentialEnergyForm_of_coerciveMatrixPotential`,
    `isCoercive_potentialEnergyForm_of_diagonalPotential`) and proves weak-solution existence
    (`exists_weakSolution_of_coerciveMatrixPotential`,
    `exists_weakSolution_of_coerciveMatrixPotential_and_satisfiesG1`,
    `exists_weakSolution_of_diagonalPotential`,
    `exists_weakSolution_of_diagonalPotential_and_satisfiesG1`) for arbitrary $h \in
    C(\partial\Omega, \mathbb{R}^k)$ without requiring $\bar{h} = 0$.
  - **Machine-checked counterexamples (`Papers.arxiv_1411_3184.Errata`)**:
    1. `not_exists_weakSolution_posSemidef_counterexample`: on the smooth planar unit disk $\Omega =
       B(0, 1) \subset \mathbb{R}^2$ with smooth positive semidefinite $A(x) =
       \operatorname{diag}(1, 0)$ and $h \equiv 0$, constructs explicit smooth maps $g, \varphi:
       \mathbb{R}^2 \to \mathbb{R}^2$ satisfying `SatisfiesG1 g`, `SatisfiesG3 g φ`, and
       `SatisfiesG4 φ` ($\deg(\varphi) = 2 \neq 0$) for which **no** weak solution $u \in
       H^1(\Omega; \mathbb{R}^2)$ exists.
    2. `coercive_neumann_nonzero_mean_solvable`: on $\Omega = B(0, 1) \subset \mathbb{R}^2$ with
       $k = 1$ and $A(x) = I_1$ (satisfying both `(A1)` and `(A2)`), proves that $h \equiv 1$ has
       $Ph \neq 0$ yet admits a **unique** weak solution, while $\ker L = \{0\}$ excludes nonzero
       constant functions.

---

### 2. Example 2.1 Exponent Discrepancy (`1 + |u|_E^3` vs. `1 + |u|_E^2`)

* **Source location (`arXiv:1411.3184v1`)**: Example 2.1, Eq. (2.3) (lines 282–287; boundary
  condition on line 285) vs. prose verification (lines 289–297).
* **Issue in the paper**: Eq. (2.3) (line 285) displays the boundary nonlinearity
  $\frac{u}{1 + |u|_E^3}$ (with vector $u$ in the numerator), whereas line 291 defines
  $g(u) = \frac{u}{1 + |u|_E^2}$ when checking `(G1)`, `(G3)`, and `(G4)`. In addition, line 289
  describes $h$ as "real valued", whereas for the $k = 2$ system $u = (u_1, u_2) \in \mathbb{R}^2$
  the boundary datum is $\mathbb{R}^2$-valued ($h \in C(\partial\Omega, \mathbb{R}^2)$).
* **Formal resolution**: Both $g_{\text{cubic}}(u) = (1 + \|u\|^3)^{-1} u$ and $g_{\text{quad}}(u) =
  (1 + \|u\|^2)^{-1} u$ belong to $C^1(\mathbb{R}^k, \mathbb{R}^k)$, vanish as $\|u\| \to \infty$,
  and satisfy `(G1)`, `(G3)` with $\varphi = \mathrm{id}$, and `(G4)`. Both are formalized in full
  for $\mathbb{R}^2$-valued $h \in C(\partial\Omega, \mathbb{R}^2)$ in
  `Papers.arxiv_1411_3184.Example` (`exampleNonlinearityCubic`, `exampleNonlinearityQuad`, and
  existence theorems in both the $A = 0$ resonance and `(A2)` coercive regimes).

---

### 3. Minor Notational Typos Reconciled Without Altering Content

1. **Unit-sphere notation in `(G2)` (`arXiv:1411.3184v1`, Section 1.1, lines 148 and 151)**:
   Line 148 writes `[G2] We will assume that $S^{k-1} \cap \partial\Omega \neq \emptyset$ and Let $\mathbb{S} = S^{k-1} \cap \partial\Omega$`,
   and line 151 writes `$\varphi \in C(\mathbb{S}, \mathbb{S})$` (mixing the target unit sphere
   $S^{k-1} \subset \mathbb{R}^k$ with the spatial domain boundary $\partial\Omega \subset
   \mathbb{R}^N$). Because $g : \mathbb{R}^k \to \mathbb{R}^k$ and `(G3)`–`(G4)` (lines 149–152)
   evaluate $g(r z)$ and $\deg(\varphi)$ on the target unit sphere, the formalization uses the
   canonical target unit sphere $S^{k-1} \subset \mathbb{R}^k$
   (`Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1`).
2. **Unnormalized integral typo in Lemma 1.1 (`arXiv:1411.3184v1`, Section 1.2, lines 168–169)**:
   Line 168 writes $u = \bar{u} + \tilde{u}$ parenthetically with
   *"where $\bar{u} = \int_{\partial\Omega} u(x)dx = 0$,"*, whereas line 169 assumes
   $|\bar{u}|_E \ge R$ (with $R > 0$) and line 225 defines the normalized boundary mean
   $Pu = |\partial\Omega|^{-1} \int_{\partial\Omega} u\,d\sigma_\partial$ (with $P\tilde{u} = 0$).
   In `Papers.arxiv_1411_3184.lemma_one`, $\bar{u}$ is defined as the true normalized boundary
   mean $|\partial\Omega|^{-1} \int_{\partial\Omega} u\,d\sigma_\partial$, so
   $\tilde{u} = u - \bar{u}$ has zero boundary mean and $|\bar{u}|_E \ge R$ is consistent.

## Source & Attribution

* **Title**: *Linear elliptic system with nonlinear boundary conditions without Landesman-Lazer
  conditions*
* **Author**: ALzaki Fadlallah
* **Copyright**: Copyright © 2014 ALzaki Fadlallah (retained under CC BY 3.0).
* **Source & Version**: <https://arxiv.org/abs/1411.3184> (`arXiv:1411.3184v1`, 2014-11-12;
  compiled portion of `main.tex` through `\end{document}` at line 376)
* **Source License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0),
  <https://creativecommons.org/licenses/by/3.0/> (full legal code:
  <https://creativecommons.org/licenses/by/3.0/legalcode>).
* **Disclaimer of Warranties**: Pursuant to Sections 5 and 6 of CC BY 3.0, the original work is
  provided "as-is" without representations, warranties, or conditions of any kind, express or
  implied, and without liability for damages.
* **Adaptation & Non-Endorsement Notice**: This directory (`Papers/arxiv-1411.3184/` and
  `Papers/arxiv-1411.3184.lean`) is an AI-generated Lean 4 formalization adapted from the source
  paper above, translating its mathematical definitions, lemmas, theorems, examples, and proof
  arguments into machine-checked Lean 4 code. No endorsement by the original author is implied.

## Mathematical Overview

Let $\Omega \subset \mathbb{R}^N$ ($N \ge 2$) be a connected bounded domain and consider the
coupled elliptic boundary-value system

$$
\begin{cases}
-\Delta u + A(x)\,u = 0 & \text{in } \Omega,\\
\dfrac{\partial u}{\partial \nu} + g(u) = h(x) & \text{on } \partial\Omega,
\end{cases}
$$

for $u : \Omega \to \mathbb{R}^k$, where $g \in C^1(\mathbb{R}^k, \mathbb{R}^k)$ may vanish at
infinity ($\lim_{\|u\| \to \infty} g(u) = 0$) so that classical Landesman–Lazer nonresonance
conditions fail. Instead of Landesman–Lazer bounds, the paper imposes asymptotic directional
stabilization `(G1)`–`(G4)`: $g$ is bounded and nonvanishing outside a large ball,
$g(r z)/\|g(r z)\| \to \varphi(z)$ uniformly on the unit sphere $S^{k-1}$ as $r \to \infty$, and
the limiting spherical map $\varphi : S^{k-1} \to S^{k-1}$ has nonzero topological degree
$\deg(\varphi) \neq 0$.

This formalization covers all definitions, lemmas, main existence theorems, examples, and scope
clarifications from `arXiv:1411.3184v1`:

1. **Function Spaces, Trace Operators & Hypotheses (`Defs.lean`)**:
   Vector Sobolev and boundary Lebesgue spaces `SystemH1 Ω k` ($H^1(\Omega; \mathbb{R}^k)$) and
   `SystemBoundaryL2 Ω k` ($L^2(\partial\Omega, \sigma_\partial; \mathbb{R}^k)$), Euclidean
   boundary trace `systemTraceL`, boundary mean `systemBoundaryMean`, potential hypotheses
   `HasDiagonalPotential` (`(A1)`), `HasPosSemidefPotential`, and `HasCoerciveMatrixPotential`
   (`(A2)`), nonlinearity hypotheses `SatisfiesG1`, `SatisfiesG3`, and `SatisfiesG4` (stated via
   `ContinuousMap.sphereDegree`), and the weak variational formulation
   `IsWeakEllipticNeumannSolution`.
2. **Large-Ball Degree & Mean-Integral Nonvanishing (`Lemma1.lean`)**:
   Connects `ContinuousMap.sphereDegree` of $\varphi : S^{k-1} \to S^{k-1}$ to the Euclidean
   Brouwer degree `TauCeti.brouwerDegree g (Metric.ball 0 R) 0 ≠ 0` for large $R$
   (`brouwerDegree_largeBall_ne_zero`), and proves Lemma 1.1 (`lemma_one` and its measurable
   $\sigma_\partial$-a.e. bounded generalization `integral_comp_ne_zero_of_ae_bound`).
3. **Pure-Neumann Resonance Existence ($A = 0$, `ResonanceExistence.lean`)**:
   Proves the Fredholm compatibility criterion `linearNeumannSolvable_iff_systemBoundaryMean_eq_zero`
   ($Lu = \psi \iff P\psi = 0$), constructs the continuous linear zero-mean Neumann right inverse
   `zeroMeanNeumannInverseL` via Lax–Milgram on `TauCeti.PDE.meanAugmentedEnergyForm`, proves
   compactness of `systemTraceL` and continuity of `boundaryNemytskii`, combines the global
   Stampacchia $L^\infty(\partial\Omega)$ Neumann estimate
   (`EllipticBoundarySystems.exists_ae_abs_le_of_weakNeumann`) with Lemma 1.1 to establish uniform a
   priori bounds along the Lyapunov–Schmidt homotopy, and applies Leray–Schauder continuation on
   product domains (`BrouwerDegree.leraySchauder_compact_homotopy_prod`) to prove
   `exists_weakSolution_zeroPotential_of_lipschitz` and Theorem 2.1 (`theorem_main_zeroPotential`).
4. **Coercive Matrix & Diagonal Potential Existence (`(A2)` & `(A1)`, `CoerciveExistence.lean`)**:
   Establishes the unified $N \ge 2$ subcritical Sobolev–Hölder trilinear bound
   `exists_norm_sq_mul_integral_le_of_memLp`, proves Rellich–Kondrachov coercivity of
   `potentialEnergyForm` under both `(A2)` (`isCoercive_potentialEnergyForm_of_coerciveMatrixPotential`)
   and `(A1)` (`isCoercive_potentialEnergyForm_of_diagonalPotential`), and proves weak-solution
   existence via Lax–Milgram + compact boundary trace + Schauder's fixed-point theorem
   (`exists_weakSolution_of_coerciveMatrixPotential`, `exists_weakSolution_of_diagonalPotential`).
5. **Example 2.1 & Non-Constant Unit-Disk Witnesses (`Example.lean`)**:
   Verifies `(G1)`, `(G3)` ($\varphi = \mathrm{id}$), `(G4)` ($\deg(\mathrm{id}) = 1$), and
   $\lim_{\|u\| \to \infty} g(u) = 0$ for both $g(u) = u / (1 + \|u\|^3)$ (Eq. (2.3)) and
   $g(u) = u / (1 + \|u\|^2)$ (prose), proves existence in both the $A = 0$ resonance and `(A2)`
   coercive regimes, and constructs genuinely non-constant, nonzero weak solutions on the planar
   unit disk $B(0, 1) \subset \mathbb{R}^2$ with zero-mean boundary forcing $h(x) = x$.
6. **Machine-Checked Scope Counterexamples (`Errata.lean` & `## Formalization Notes`)**:
   Proves on $B(0, 1) \subset \mathbb{R}^2$ that Theorem 2.1 fails when $A(x) =
   \operatorname{diag}(1, 0)$ is merely smooth positive semidefinite without `(A2)`
   (`not_exists_weakSolution_posSemidef_counterexample`, with $\deg(\varphi) = 2$ and $h = 0$), and
   that coercive potentials satisfy $\ker L = \{0\}$ with unique solvability even when $Ph \neq 0$
   (`coercive_neumann_nonzero_mean_solvable`).

## Reusable `PaperLib/` Foundations Added

* `PaperLib/Analysis/BrouwerDegree/Product.lean` (+ `.tex`): smooth compact approximation,
  Cartesian product stabilization `BrouwerDegree.brouwerDegree_prod_id` /
  `BrouwerDegree.brouwerDegree_id_prod`, and Leray–Schauder compact-homotopy continuation on
  product domains `BrouwerDegree.leraySchauder_compact_homotopy_prod`.
* `PaperLib/Analysis/BrouwerDegree/Sphere.lean` (+ `.tex`): exact bridge between topological
  `ContinuousMap.sphereDegree` and analytical `TauCeti.brouwerDegree` via radial homogeneous
  extension (`BrouwerDegree.brouwerDegree_radial_eq_sphereDegree`) and asymptotic radial limits
  (`BrouwerDegree.brouwerDegree_largeBall_ne_zero_of_sphereDegree`).
* `PaperLib/Analysis/EllipticBoundarySystems/NeumannBoundedness.lean` (+ `.tex`): Euclidean
  boundary trace truncation commutation, supercritical $L^q(\partial\Omega)$ ($q > 2$) trace
  estimate, trace compactness `EllipticBoundarySystems.isCompactOperator_frontierTraceEuclidL`, and
  the global Stampacchia $L^\infty(\partial\Omega) \cap L^\infty(\Omega)$ Neumann bound
  `EllipticBoundarySystems.exists_ae_abs_le_of_weakNeumann`.

## Source-to-Lean Fidelity Inventory

| Source Item (`arXiv:1411.3184v1`) | Lines in `main.tex` | Lean Declaration(s) (`namespace Papers.arxiv_1411_3184`) | Module | Status |
|:--- |:--- |:--- |:--- |:--- |
| Boundary system Eq. (1.1) weak variational formulation | 75–81 | `IsWeakEllipticNeumannSolution`, `isWeakEllipticNeumannSolution_zeroPotential` | `Defs.lean` | Complete |
| Diagonal potential hypothesis `(A1)` | 68–69 | `HasDiagonalPotential`, `hasDiagonalPotential_iff` | `Defs.lean` | Complete |
| Positive semidefinite & coercive matrix potential `(A2)` | 70–72 | `HasPosSemidefPotential`, `HasCoerciveMatrixPotential` | `Defs.lean` | Complete |
| Nonlinearity hypothesis `(G1)` | 146–147 | `SatisfiesG1`, `satisfiesG1_iff` | `Defs.lean` | Complete |
| Sphere limit `(G2)`–`(G3)` & continuity / sphere-invariance of $\varphi$ | 148–151 | `SatisfiesG3`, `continuousOn_and_mapsTo_of_satisfiesG1_G3` | `Defs.lean` | Complete |
| Spherical degree condition `(G4)` ($\deg(\varphi) \neq 0$) | 152 | `SatisfiesG4`, `satisfiesG4_iff_sphereDegree` | `Defs.lean` | Complete |
| Large-ball Brouwer degree $\deg(g, B(R), 0) \neq 0$ | 162–163, 272–273 | `brouwerDegree_largeBall_ne_zero` | `Lemma1.lean` | Complete |
| **Lemma 1.1** | 165–197 | `lemma_one`, `integral_comp_ne_zero_of_ae_bound` | `Lemma1.lean` | Complete |
| Coercive-potential existence ($Q^{-1}$ compact, `(A2)` & `(A1)`) | 68–72, 206 | `isCoercive_potentialEnergyForm_of_coerciveMatrixPotential`, `isCoercive_potentialEnergyForm_of_diagonalPotential`, `exists_weakSolution_of_coerciveMatrixPotential`, `exists_weakSolution_of_diagonalPotential` | `CoerciveExistence.lean` | Complete |
| Pure-Neumann Fredholm compatibility $Lu = \psi \iff P\psi = 0$ | 221–225 | `linearNeumannSolvable_iff_systemBoundaryMean_eq_zero` | `ResonanceExistence.lean` | Complete |
| Right inverse $K : \operatorname{Im}(I - P) \to \tilde{W}$ & compact trace | 230–235 | `zeroMeanNeumannInverseL`, `existsUnique_zeroMean_weakNeumann`, `isCompactOperator_systemTraceL` | `ResonanceExistence.lean` | Complete |
| Boundary Nemytskii operator $N(w) = h - g(w)$ | 204–205, 237–238 | `boundaryNemytskii`, `continuous_boundaryNemytskii` | `ResonanceExistence.lean` | Complete |
| **Theorem 2.1** ($A = 0$ resonance case) | 209–277 | `theorem_main_zeroPotential`, `exists_weakSolution_zeroPotential_of_lipschitz` | `ResonanceExistence.lean` | Complete |
| **Example 2.1** (Eq. (2.3) cubic & prose quadratic) | 279–299 | `example_cubic_zeroPotential_exists`, `example_quad_zeroPotential_exists`, `example_cubic_coerciveMatrixPotential_exists`, `example_quad_coerciveMatrixPotential_exists`, `example_cubic_unitDisk_nonzeroForcing_witness`, `example_cubic_coercive_unitDisk_witness` | `Example.lean` | Complete |
| Scope counterexamples (PSD $A = \operatorname{diag}(1,0)$ & coercive $Ph \neq 0$) | 43, 68–72, 209–241, 288 | `not_exists_weakSolution_posSemidef_counterexample`, `coercive_neumann_nonzero_mean_solvable` | `Errata.lean` | Complete |

## Verification

All modules compile with zero `sorry`s and zero linter warnings under standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`):

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_1411_3184'
```
