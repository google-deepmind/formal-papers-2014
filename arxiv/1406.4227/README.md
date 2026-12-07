# 3-d Topological Quantum Memory with a Power-Law Energy Barrier (`arXiv:1406.4227`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Kamil P. Michnicki, *"3-d topological quantum memory with a
power-law energy barrier"* (`arXiv:1406.4227`, Phys. Rev. Lett. **113**, 130501 (2014)), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *3-d topological quantum memory with a power-law energy barrier*
- **Author(s)**: Kamil P. Michnicki
- **Copyright**: Copyright © 2014 Kamil P. Michnicki (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1406.4227 (`arXiv:1406.4227v1`); DOI: https://doi.org/10.1103/PhysRevLett.113.130501
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all definitions, observations, lemmas, theorems, corollaries, and
constructions in the compiled source `main.tex`:

1. **General CSS Welding Theory (Appendix, `main.tex:160-326`)**: Formalizes CSS stabilizer
   subgroups, active qubit supports, Pauli restrictions $\theta_Q$, welded stabilizer codes
   $S_3 = \langle H_3^X \cup S_3^Z \rangle$, Observations 11 and 13, Lemma 17 (`gen1`), Theorem 16
   (`weldingtheorem`, including the encoded-qubit counting formula $k_3 = n_1 + n_2 + m$), and
   Corollary 19 (`distance`) on metric operator widths, together with a concrete non-vacuity
   witness and three Appendix counterexample theorems documenting sharp hypotheses.
2. **Stabilizer Hamiltonians, Energy Barriers, and Ising Reductions (Sections I–II,
   `main.tex:60-74, 110-140`)**: Formalizes $H = -\sum_{h \in R} h$ on
   `InformationTheory.Coding.QubitHilbert`, proves that its ground-state eigenspace equals
   `StabilizerCode.codeSubspace`, establishes exact Pauli excited-state eigenvalues and CSS
   factorization $\Delta = \min(\Delta^Z, \Delta^X)$, and proves exact and asymptotic Ising
   energy barriers on $K_2$ ($\Delta = 1$), $K_{1,3}$ ($\Delta = 2$), the 2D $N \times N$ grid
   ($N \le \Delta \le N + 1$), and the 3D $R \times R \times R$ cubic grid
   ($R^2 / 4 \le \Delta \le R^2 + R + 1$).
3. **Graph-Welded Solid Codes $\mathcal{W}(G, N)$ (Section II, `main.tex:78-140`)**: Constructs
   the unified family of graph-welded 3D solid CSS codes $\mathcal{W}(G, N)$ for any finite
   connected oriented graph $G = (V, E)$ and side length $N \ge 3$. Proves $k = 1$,
   $\dim_{\mathbb{C}} \mathcal{H}_c = 2$, exact distances $d_X = |V| + |E|(N - 3)$ and
   $d_Z = N^2$, exact energy barriers $\Delta^Z(\mathcal{W}(G, N)) = \Delta_{\mathrm{Ising}}(G)$
   and $\Delta^X(\mathcal{W}(G, N)) = \Delta_{\mathrm{Ising}}(\mathrm{Grid}_{2\mathrm{D}}(N))$,
   and instantiates the single solid code ($G = K_2$), three welded solids ($G = K_{1,3}$,
   increasing $\Delta^Z$ from $1$ to $2$), the 3D cubic lattice of welded solids ($G = G_R$), and
   an exact isomorphism bridging the general Appendix `weldedStabilizerCode` construction on two
   embedded solid codes to $\mathcal{W}(P_3, N)$.
4. **Explicit 3D Local Embedding & Headline Theorem (`main.tex:46, 72, 134-140`)**: Constructs
   an explicit finite-density, geometrically local embedding of the 3D cubic welded code into
   $[0, 6 R N)^3 \subset \mathbb{Z}^3$ for all $R \ge 2, N \ge 5$ (at most `31` qubits per
   $\mathbb{Z}^3$ site, check weights $\le 6$ for $X$-stars and $\le 8$ for $Z$-plaquettes,
   $\ell_\infty$ check diameter $\le 62$). Choosing $N = R^2 + 1$ and $L = 6 R (R^2 + 1)$ yields
   $n = \Theta(L^3)$ qubits, $k = 1$ ($\dim_{\mathbb{C}} \mathcal{H}_c = 2$), macroscopic distance
   $d_{\min} = (R^2 + 1)^2 = \Theta(L^{4/3})$, and power-law energy barrier
   $\Delta = \Theta(L^{2/3})$ proved in both exact integer-polynomial and real `Real.rpow` form.

All stabilizer-code and CSS-code carriers build directly on
`PaperLib.InformationTheory.Coding.StabilizerCode.Basic` (`PauliOp`, `StabilizerCode`, `CSSCode`,
`QubitHilbert`) and `TauCeti.Coding.LinearCode`, with graph theory and real exponentiation from
`Mathlib`.

## Structure & Main Results

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv-1406.4227.lean` | Public umbrella re-exporting all 12 submodules |
| `Papers/arxiv-1406.4227/WeldingDefs.lean` | CSS subgroups, `restrictOp`, `weldedStabilizerCode`, Observations 11 and 13 |
| `Papers/arxiv-1406.4227/Welding.lean` | `WellMatchedOn`, `LinearIndepOnWeld`, Lemma 17, Theorem 16, Corollary 19 |
| `Papers/arxiv-1406.4227/WeldingWitnesses.lean` | Non-vacuity witness & 3 Appendix counterexamples |
| `Papers/arxiv-1406.4227/EnergyBarrier.lean` | `stabilizerHamiltonian`, ground space, `energyBarrier`, CSS factorization |
| `Papers/arxiv-1406.4227/IsingBarrier.lean` | Ising barriers for $K_2$, $K_{1,3}$, 2D $N \times N$ grid, 3D $R \times R \times R$ grid |
| `Papers/arxiv-1406.4227/WeldedSolidDefs.lean` | `OrientedGraph`, `Grid3DEdge`, `WeldedQubit`, `weldedHX`, `weldedHZ` |
| `Papers/arxiv-1406.4227/WeldedSolidCSS.lean` | CSS orthogonality, `weldedSolidCSS`, `logicalZ`/`logicalX`, `vertexFlux` |
| `Papers/arxiv-1406.4227/WeldedSolidCode.lean` | 4-step sweeping proof, $k = 1$, $\dim_{\mathbb{C}} = 2$, $d_X$, $d_Z$, $d_{\min}$ |
| `Papers/arxiv-1406.4227/WeldedEnergyBarrier.lean` | $\Delta^Z = \Delta_{\mathrm{Ising}}(G)$, $\Delta^X = \Delta_{\mathrm{Ising}}(\mathrm{Grid}_{2\mathrm{D}}(N))$ |
| `Papers/arxiv-1406.4227/WeldedExamples.lean` | `solidCode`, `threeWeldedSolids`, `cubicWeldedCode`, two-solid welding bridge |
| `Papers/arxiv-1406.4227/CubicEmbedding.lean` | `embedCubicQubit`, $[0, 6RN)^3$ box, density $\le 31$, $\ell_\infty$ locality $\le 62$ |
| `Papers/arxiv-1406.4227/MainTheorem.lean` | Check weights $\le 6, 8$ and `main_theorem_power_law_energy_barrier` |

### Source-to-Lean Result Map (`main.tex`)

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_1406_4227` |
| :--- | :--- |
| §I Stabilizer Hamiltonian & ground space (`main.tex:60-68`) | `stabilizerHamiltonian`, `stabilizerHamiltonian_apply_pauli`, `mem_codeSubspace_iff_hamiltonian_ground` |
| §I–IIB Energy barrier & CSS factorization (`main.tex:68, 140`) | `energyBarrier`, `zEnergyBarrier`, `xEnergyBarrier`, `css_energyBarrier_eq_min` |
| §IIA Solid code ($k=1$, $\dim=2$, $\Delta^Z=1$, `main.tex:78-108`) | `solidCode`, `solidCode_summary`, `isingEnergyBarrier_path2Graph` |
| §IIB Three welded solids ($k=1$, $\Delta^Z=2$, `main.tex:110-132`) | `threeWeldedSolids`, `threeWeldedSolids_summary`, `isingEnergyBarrier_star3Graph` |
| §IIB Two-solid welding isomorphism (`main.tex:116`) | `weldedStabilizerCode_two_solids_eq` |
| §IIB Graph-welded solid codes $\mathcal{W}(G, N)$ (`main.tex:134-139`) | `weldedSolidCSS`, `numLogicalQubits_weldedSolidCSS`, `finrank_codeSubspace_weldedSolidCSS`, `distX_weldedSolidCSS`, `distZ_weldedSolidCSS`, `zEnergyBarrier_weldedSolid_eq`, `xEnergyBarrier_weldedSolid_eq`, `energyBarrier_weldedSolid_eq` |
| §IIB Cubic welded code & Ising barriers (`main.tex:134-140`) | `cubicWeldedCode`, `cubicWeldedCode_summary`, `isingEnergyBarrier_grid2DGraph_bounds`, `isingEnergyBarrier_grid3DGraph_bounds` |
| Abstract / §I / §IIB Main result (`main.tex:46, 72, 140`) | `embedCubicQubit_mem_box`, `embedCubicQubit_finite_density`, `cubicWeldedCode_xCheck_locality`, `cubicWeldedCode_zCheck_locality`, `cubicWeldedCode_xCheck_weight_le`, `cubicWeldedCode_zCheck_weight_le`, `main_theorem_power_law_energy_barrier` |
| Appendix Defs 1–10 (`main.tex:173-224`) | `IsCSSStabilizerCode`, `xStabilizers`, `zStabilizers`, `zNormalizer`, `IsMinimalZLogicalGen`, `activeQubits`, `restrictOp` |
| Appendix Obs 11 (`main.tex:228-233`) | `restrictOp_mem_zNormalizer_of_welded` |
| Appendix Def 12 (`main.tex:236-245`) | `weldedZStabilizers`, `weldedXStabilizers`, `weldedStabilizerCode`, `isCSSStabilizerCode_weldedStabilizerCode` |
| Appendix Obs 13 (`main.tex:249-254`) | `restrictOp_nontrivial_of_welded_nontrivial` |
| Appendix Defs 14–15 (`main.tex:258-264`) | `WellMatchedOn`, `WellMatchedNontrivialOn`, `LiteralIndepOnWeld`, `LinearIndepOnWeld` |
| Appendix Lemma 17 (`gen1`, `main.tex:278-290`) | `welding_lemma_gen1_stab_right`, `welding_lemma_gen1_right`, `welding_lemma_gen1_left` |
| Appendix Theorem 16 (`weldingtheorem`, `main.tex:266-275, 294-303`) | `welding_theorem_stabilizers`, `welding_theorem_logicals`, `welding_theorem_encoded_qubits` |
| Appendix Def 18 & Corollary 19 (`distance`, `main.tex:308-322`) | `opWidth`, `setWidth`, `opWidth_weld_mul_le`, `welding_locality_corollary` |

## Formalization Notes

Three minor technical points in the Appendix of `arXiv:1406.4227` (`main.tex`) require slightly sharper formulations than their literal wording in order to hold without exception. In each case, we formalize both a compiling counterexample to the literal phrasing (under standard Lean axioms) and the sharp repaired theorem:

1. **Independence on the weld (`main.tex:262-264`, Definition 15 & Theorem 16 `main.tex:266-273`)**:
   The literal wording of Definition 15 (`LiteralIndepOnWeld`) requires only that nonempty products
   $\prod_{h \in Y} h \neq I$ on the full qubit set rather than on the weld intersection
   $Q_1 \cap Q_2$. However, the proof of Lemma 17 (`main.tex:287`) uses that no nonempty subset of
   weld-supported generators cancels on the weld intersection $Q_1 \cap Q_2$ (as reflected in the
   wording "linearly independent on the weld" in Corollary 19, `main.tex:314`). Without weld-level
   linear independence $\theta_{12}(\prod_{h \in Y} h) \neq I$ (`LinearIndepOnWeld`), Lemma 17 and
   Theorem 16 fail: a concrete 4-qubit counterexample satisfying `LiteralIndepOnWeld` and all other
   hypotheses of Theorem 16 is proved in
   `Papers.arxiv_1406_4227.counterexample_literal_indepOnWeld`. Under `LinearIndepOnWeld`,
   Lemma 17 and Theorem 16 hold in full (`welding_lemma_gen1_right`, `welding_lemma_gen1_left`,
   `welding_theorem_stabilizers`, `welding_theorem_logicals`, `welding_theorem_encoded_qubits`).
2. **Bulk operators unsupported on the weld (`main.tex:270-271, 285`)**:
   In the proof of Lemma 17 (`main.tex:285`), an operator $g \in H_2^Z$ with $\theta_1(g) = I$ is
   recovered in $H_3^Z = \{h_1 h_2 \theta_{12}(h_1) : h_1 \in H_1^Z, h_2 \in H_2^Z, \theta_{12}(h_1) = \theta_{12}(h_2)\}$
   by taking $h_1 = I$ (the text briefly swaps the labels $h_1, h_2$). This requires either
   $I \in H_i^Z, L_i^Z$ (matching the convention noted in §IIB, `main.tex:116`: *"If we treat the
   identity operator $I$ as a $Z$-type operator..."*) or explicitly keeping bulk generators with
   $\theta_{12}(h) = I$ unwelded (`localWeldedGen`). Without $I \in H_i^Z$, the literal pairing
   set `literalWeldedGen` misses bulk generators; a 2-qubit counterexample is proved in
   `Papers.arxiv_1406_4227.counterexample_missing_identity_in_gen`. When $I$ is included (or
   using `localWeldedGen`), `closure_literalWeldedGen_eq_localWeldedGen` and Theorem 16 hold.
3. **Locality width bound for literal pairing (`main.tex:270, 312-322`, Corollary 19 `distance`)**:
   When $h_1 \in H_1^Z$ and $h_2 \in H_2^Z$ have $\theta_{12}(h_1) = \theta_{12}(h_2) = I$
   (disjoint bulk operators), the literal pairing $h_1 h_2 \theta_{12}(h_1) = h_1 h_2$ combines
   two spatially distant bulk checks with no shared weld qubit, violating
   $R(H_3^Z \cup H_3^X) \le R(H_1^Z \cup H_1^X) + R(H_2^Z \cup H_2^X)$ as witnessed by
   `Papers.arxiv_1406_4227.counterexample_literal_weldedGen_locality`. Keeping bulk operators
   with $\theta_{12}(h) = I$ unwelded while welding only pairs sharing nontrivial weld support
   (`localWeldedGen`) generates the identical subgroup (`closure_literalWeldedGen_eq_localWeldedGen`)
   and satisfies the exact triangle-inequality width bound (`welding_locality_corollary`).

All hypotheses of the repaired Appendix welding theorems are jointly inhabited on a concrete
non-degenerate CSS example (`Papers.arxiv_1406_4227.witness_welding_theorem_nonvacuous`, with
$k_1 = k_2 = k_3 = 1$, nontrivial bulk checks, and nontrivial weld support).
