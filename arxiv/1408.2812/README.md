# Formalization of *Homomorphism Reconfiguration via Homotopy* (`arXiv:1408.2812v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor clarifications and generalization details observed when formalizing
Marcin Wrochna, *Homomorphism Reconfiguration via Homotopy* (`arXiv:1408.2812` v2, March 2017,
compiled TeX source `homoReconf.tex`).

### 1. Primitive roots in the Footnote 1 loops-allowed generalization (`homoReconf.tex:134, 170, 698–707`)

- **Source location**: `homoReconf.tex` (`arXiv:1408.2812` v2), Section 1 line 134 (Footnote 1,
  loops-allowed generalization), Section 2 line 170 (standing assumption that target graphs $H$
  are loopless and square-free), and Section 7 lines 698–707 (primitive root definition and
  Fact 7.3), used in Lemma 7.4 (lines 719–756).
- **Source statement**: Under the standing loopless assumption of Section 2 (`homoReconf.tex:170`),
  Section 7 (`homoReconf.tex:698`) defines the *primitive root* of a non-empty closed reduced walk
  $C \in \pi(H)$ as *"the unique $R \in \pi(H)$ such that $C = R^n$ for some $n \in \mathbb{N}$
  such that $n$ is maximized"*. Footnote 1 (`homoReconf.tex:134`) remarks that all results extend
  to target graphs $H$ with loops allowed under the monochromatic neighborhood property
  ($|N_H(a) \cap N_H(b)| \le 1$ for $a \neq b$), omitting the additional group-theoretic details
  needed when loops are present.
- **Note**: On the paper's standing loopless domain, every non-empty closed reduced walk has a
  cyclically reduced core of length $\ge 2$, so the max-exponent definition of line 698 is well
  defined and agrees verbatim with the minimal-length characterization `LoopGraph.IsPrimitiveRoot`
  (`hasPaperMaxExponentRoot_iff_isPrimitiveRoot_of_two_le_core` in [`Errata.lean`](Papers/arxiv_1408_2812/Errata.lean)).
  In the Footnote 1 loops-allowed extension, however, a self-loop $e = (u, u)$ satisfies
  $e \cdot e = \varepsilon$ in $\pi(H)$; thus any nontrivial closed walk $C$ whose cyclically
  reduced core is a single self-loop has order $2$ and satisfies $C^{2k+1} = C$ for every
  $k \in \mathbb{N}$, leaving the natural exponent $n$ unbounded above. [`Errata.lean`](Papers/arxiv_1408_2812/Errata.lean)
  records concrete witnesses on $G = K_3$ and $H = K_2^{\circ}$ (`no_paperMaxExponent_k2OneLoop`,
  `no_paperMaxExponent_errataSurjImage`).
- **Unified formulation (`PaperLib/Combinatorics/SimpleGraph/LoopGraph/PrimitiveRoot.lean` & [`Errata.lean`](Papers/arxiv_1408_2812/Errata.lean))**:
  - Defining `LoopGraph.IsPrimitiveRoot C R` by requiring $C = R^k$ for some $k \ge 1$ with
    `R.walk.length` minimal among all roots $R'$ (computed constructively by
    `LoopGraph.primitiveRoot`) agrees with the paper's max-exponent definition on all loopless
    target graphs and yields existence, uniqueness, Fact 7.3 (`fact_commuteRoot_repaired`,
    `LoopGraph.Pi1.commute_iff`), and Lemma 7.4 (`isTopologicallyValid_iff_zpow_primitiveRoot`)
    uniformly across both loopless and looped `LoopGraph`s.

### 2. Minor typographic slip in Corollary 5.2 (`homoReconf.tex:465`)

- **Source location**: `homoReconf.tex` (`arXiv:1408.2812` v2), Section 5, Corollary 5.2
  (lines 461–466).
- **Note**: Line 465 writes *"there is an $\alpha(C)$-tight closed walk in $H$"*, where the
  intended hypothesis (following Lemma 5.1 and the proof immediately below) is an $\alpha$-tight
  closed walk $C$ in $G$ containing a vertex $v$ with $\beta(v) = \alpha(v)$.
  `eq_of_isRealizable_of_isTightClosedWalk` in [`HomRecoloring.lean`](Papers/arxiv_1408_2812/HomRecoloring.lean)
  formalizes the intended statement.

### 3. Uniform polynomial-time complexity model (Lemma 5.3, Theorem 6.1, Fact 7.2, Lemma 7.5, Section 8)

- **Source location**: `homoReconf.tex` (`arXiv:1408.2812` v2), Section 1 line 137, Section 2
  line 180, Lemma 5.3 (line 481), Theorem 6.1 (line 501), Fact 7.2 (line 679), Lemma 7.5
  (line 758), Theorem 8.1 (line 813), Corollary 8.2 (line 855), and Theorem 8.3 (line 861).
- **Note**: All algorithmic statements take both $G$ and $H$ uniformly as part of the input
  (`HomReconfInstance`, `ShortestHomReconfInstance`, `TightWalkInstance`, `CharReconfInput`) and
  prove polynomial-time computability (`ComputableInPolyTime`, `Computability.InP`) in the
  combined input size of $G$ and $H$ under `PaperLib`'s `Turing.FinTM2` multi-tape Turing machine
  model, rather than tracking the paper's explicit RAM step-count exponents (e.g.,
  $O(|V(G)||E(G)|)$ in Lemma 5.3, $O(|V(G)|^2 + |V(G)||Q|)$ in Theorem 6.1, and
  $O(|E(G)||V(G)| + |E(H)|)$ in Fact 7.2, Lemma 7.5, Theorem 8.1, and Corollary 8.2). For
  Corollary 8.2 and Theorem 8.3, both the Footnote 1 loops-allowed MNP decision languages
  (`homReconfLanguage_inP`, `shortestHomReconfLanguage_inP`) and the Section 2 loopless
  square-free languages (`looplessHomReconfLanguage_inP`, `looplessShortestHomReconfLanguage_inP`)
  are proved in `InP`.

## Source & Attribution

- **Title**: *Homomorphism Reconfiguration via Homotopy*
- **Author(s)**: Marcin Wrochna
- **Copyright**: Copyright © 2017 Marcin Wrochna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1408.2812 (`arXiv:1408.2812` v2, March 2017); DOI: https://doi.org/10.1137/17m1122578; SIAM Journal on Discrete Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axiom Profile

All formalizable definitions, lemmas, facts, theorems, corollaries, and figure witnesses from the
compiled TeX of `arXiv:1408.2812` v2 (`homoReconf.tex` and included TikZ figures) are formalized
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s
and zero extra axioms. Conjecture 9.2 (Bonamy's open conjecture on induced cycles of length
divisible by $3$, `homoReconf.tex:918–920`) is an open problem and is intentionally omitted.

## Paper-to-Lean Correspondence

| Paper item (`homoReconf.tex`, `arXiv:1408.2812` v2) | Module | Main Lean declaration(s) |
|:--- |:--- |:--- |
| Sec. 1–2 (`L87–188`): $\mathrm{Hom}_1(G, H)$, $H$-colorings, uniform encodings | [`Defs.lean`](Papers/arxiv_1408_2812/Defs.lean) | `homRecoloringGraph`, `HomReconfInstance`, `ShortestHomReconfInstance`, `TightWalkInstance`, `homReconfLanguage`, `looplessHomReconfLanguage`, `shortestHomReconfLanguage`, `looplessShortestHomReconfLanguage` |
| Sec. 3 (`L258–292`): Vertex walks $S(v)$, realizability | [`Defs.lean`](Papers/arxiv_1408_2812/Defs.lean) | `stepWalk`, `vertexWalk`, `IsRealizable`, `two_mul_length_eq_sum_length_vertexWalk` |
| Lemma 4.1 (`L315`) | [`HomRecoloring.lean`](Papers/arxiv_1408_2812/HomRecoloring.lean) | `vertexWalk_eq_conj_of_walk`, `mapWalk_eq_conj_of_vertexWalk` |
| Definition 4.2 (`L381`) | [`Defs.lean`](Papers/arxiv_1408_2812/Defs.lean) | `IsTopologicallyValid` |
| Corollary 4.3 (`L389`) | [`HomRecoloring.lean`](Papers/arxiv_1408_2812/HomRecoloring.lean) | `isTopologicallyValid_of_isRealizable` |
| Lemma 4.4 (`L407`) | [`HomRecoloring.lean`](Papers/arxiv_1408_2812/HomRecoloring.lean) | `isTopologicallyValid_iff_path_indep`, `vertexTarget_eq` |
| Lemma 5.1 (`L439`) | [`HomRecoloring.lean`](Papers/arxiv_1408_2812/HomRecoloring.lean) | `IsFrozenVertex`, `IsTightClosedWalk`, `isFrozenVertex_of_mem_isTightClosedWalk` |
| Corollary 5.2 (`L461`) | [`HomRecoloring.lean`](Papers/arxiv_1408_2812/HomRecoloring.lean) | `eq_of_isRealizable_of_isTightClosedWalk` |
| Lemma 5.3 (`L481`): dart digraph & explicit tight-walk algorithm | [`HomRecoloring.lean`](Papers/arxiv_1408_2812/HomRecoloring.lean), [`PolyTightWalks.lean`](Papers/arxiv_1408_2812/PolyTightWalks.lean) | `exists_isTightClosedWalk_iff_exists_tightDart_cycle`, `encodeGWalk`, `encodeGWalk_injective`, `tightWalkAlg`, `computableInPolyTime_tightWalkAlg`, `tightWalkAlg_spec` |
| Theorem 6.1 (`L501`): realizability characterization & uniform reconstruction | [`Characterization.lean`](Papers/arxiv_1408_2812/Characterization.lean), [`PolyVarWalkOps.lean`](Papers/arxiv_1408_2812/PolyVarWalkOps.lean), [`PolyCharacterization.lean`](Papers/arxiv_1408_2812/PolyCharacterization.lean) | `buildRecoloringWalk`, `isRealizable_iff_characterization`, `charReconfAlg`, `computableInPolyTime_charReconfAlg`, `charReconfAlg_spec`, `varVertexTargetBits_encodeHWalk` |
| Corollary 6.2 (`L641`) | [`Characterization.lean`](Papers/arxiv_1408_2812/Characterization.lean) | `exists_walk_reduced_length_le`, `vertexWalk_isReduced_of_shortest` |
| Connected-component decomposition (Sec. 2 & Sec. 6) | [`ComponentDecomp.lean`](Papers/arxiv_1408_2812/ComponentDecomp.lean) | `reachable_iff_forall_compRoot`, `exists_walk_length_le_iff_compRoots`, `exists_compWalk_eq_length_iff_min_dist` |
| Fact 7.1 (`L671`) & co-tree generators | `CoTreeBridge.lean`, [`Enumeration.lean`](Papers/arxiv_1408_2812/Enumeration.lean) | `SimpleGraph.toLoopGraph_reduce_eq_prod_fundamentalCycles`, `isTopologicallyValid_iff_fundamentalCycles` |
| Fact 7.2 (`L679`): uniform simultaneous conjugacy search | `SimultaneousConjugacy.lean`, [`PolyTargetBFS.lean`](Papers/arxiv_1408_2812/PolyTargetBFS.lean), [`PolySCS.lean`](Papers/arxiv_1408_2812/PolySCS.lean), [`PolySCSSpec.lean`](Papers/arxiv_1408_2812/PolySCSSpec.lean) | `LoopGraph.solveSimulConj?`, `topoValidDecider`, `computableInPolyTime_topoValidDecider`, `topoValidDecider_spec`, `topoValidDecider_spec_of_connected` |
| Fact 7.3 (`L702`) & Footnote 1 primitive-root analysis | `PrimitiveRoot.lean`, [`Errata.lean`](Papers/arxiv_1408_2812/Errata.lean) | `LoopGraph.Pi1.commute_iff`, `hasPaperMaxExponentRoot_iff_isPrimitiveRoot_of_two_le_core`, `no_paperMaxExponent_k2OneLoop`, `fact_commuteRoot_repaired` |
| Lemma 7.4 (`L719`) | [`Enumeration.lean`](Papers/arxiv_1408_2812/Enumeration.lean) | `isTopologicallyValid_iff_zpow_primitiveRoot` |
| Lemma 7.5 (`L758`): uniform topologically valid walk enumeration | [`Enumeration.lean`](Papers/arxiv_1408_2812/Enumeration.lean), [`PolySCS.lean`](Papers/arxiv_1408_2812/PolySCS.lean), [`PolySCSSpec.lean`](Papers/arxiv_1408_2812/PolySCSSpec.lean) | `TopoValidClass`, `exists_topoValidClass`, `scsMode`, `computableInPolyTime_scsMode`, `scsMode_spec`, `scsMode_spec_of_connected` |
| Theorem 8.1 (`L813`): uniform realizable walk enumeration | [`Enumeration.lean`](Papers/arxiv_1408_2812/Enumeration.lean), [`PolyReach.lean`](Papers/arxiv_1408_2812/PolyReach.lean) | `RealizableClass`, `exists_realizableClass`, `compRealizableMode`, `computableInPolyTime_compRealizableMode`, `compRealizableMode_spec`, `compRealizableMode_spec_of_connected` |
| Corollary 8.2 (`L855`): uniform $H$-Recoloring $\in \mathrm{P}$ | [`PolyReach.lean`](Papers/arxiv_1408_2812/PolyReach.lean) | `homReconfDecider`, `computableInPolyTime_homReconfDecider`, `homReconfLanguage_inP`, `looplessHomReconfDecider`, `looplessHomReconfLanguage_inP` |
| Theorem 8.3 (`L861`): uniform Shortest $H$-Recoloring $\in \mathrm{P}$ | [`Enumeration.lean`](Papers/arxiv_1408_2812/Enumeration.lean), [`PolyTargetBFS.lean`](Papers/arxiv_1408_2812/PolyTargetBFS.lean), [`PolyCost.lean`](Papers/arxiv_1408_2812/PolyCost.lean), [`PolynomialTime.lean`](Papers/arxiv_1408_2812/PolynomialTime.lean) | `coset_min_natAbs_bound`, `allEven_opt_candidate_of_shortest`, `parityBfsWalkBits_spec`, `totalMinDoubleCost_spec`, `shortestHomReconfDecider`, `shortestHomReconfLanguage_inP`, `looplessShortestHomReconfLanguage_inP` |
| Theorem 9.1 (`L897`): 3-colorability without $3 \mid |C|$ cycles | [`ThreeColoring.lean`](Papers/arxiv_1408_2812/ThreeColoring.lean) | `exists_hom_completeThree_of_no_cycle_dvd_three`, `colorable_three_of_no_cycle_dvd_three` |
| Conjecture 9.2 (`L918`) | — | Open conjecture of Bonamy (intentionally omitted) |
| Figures 1, 6, 7, 8 & language witnesses | [`Witnesses.lean`](Papers/arxiv_1408_2812/Witnesses.lean) | `fig1_witness`, `fig6a_witness`, `fig6b_isFrozenVertex_iff`, `fig7_witness`, `fig8_witness`, `completeThree_language_witness`, `k2OneLoop_language_witness`, `pawWithLoop_language_witness` |

## Module Structure

### Shared Library Carriers (`PaperLib/`)

- `PaperLib/Combinatorics/SimpleGraph/LoopGraph/Basic.lean`: `LoopGraph`, walks, looplessness, bipartiteness, monochromatic neighborhood property (`HasMonochromaticNeighborhood`), and vertex/walk bitstring encodings.
- `PaperLib/Combinatorics/SimpleGraph/LoopGraph/Groupoid.lean`: fundamental groupoid `ReducedWalk`, fundamental group `Pi1`, backtracking reduction, and cyclic reduced cores.
- `PaperLib/Combinatorics/SimpleGraph/LoopGraph/PrimitiveRoot.lean`: minimal-length `IsPrimitiveRoot`, constructive `primitiveRoot`, commutation criterion (`Pi1.commute_iff`), and `ZMod`/power bounds.
- `PaperLib/Combinatorics/SimpleGraph/LoopGraph/Conjugacy.lean`: reduced-core cyclic-permutation conjugacy decision procedure `LoopGraph.solveConj?`.
- `PaperLib/Combinatorics/SimpleGraph/LoopGraph/SimultaneousConjugacy.lean`: decidable solver `LoopGraph.solveSimulConj?` for simultaneous conjugacy systems in $\pi(H)$.
- Reused `PaperLib` foundations: `PaperLib/Combinatorics/SimpleGraph/{RootedTree,CoTreeBridge}.lean` (spanning trees and fundamental-cycle generation) and `PaperLib/Computability/Complexity/PolynomialTime/{Basic,Composition,ArrayMachine}.lean` (`Turing.FinTM2`, `ComputableInPolyTime`, `Computability.InP`).

### Paper Modules (`Papers/arxiv_1408_2812/`)

- [`Defs.lean`](Papers/arxiv_1408_2812/Defs.lean): graph homomorphisms to `LoopGraph`, $\mathrm{Hom}_1(G, H)$, `stepWalk`, `vertexWalk`, topological validity, frozen vertices, tight closed walks, dart transitions, and uniform varying-`H` encodings (`HomReconfInstance`, `ShortestHomReconfInstance`, `TightWalkInstance`) for both Footnote 1 MNP and Section 2 loopless decision languages.
- [`HomRecoloring.lean`](Papers/arxiv_1408_2812/HomRecoloring.lean): Lemma 4.1, Definition 4.2, Corollary 4.3, Lemma 4.4, Lemma 5.1, Corollary 5.2, and the dart-digraph characterization (`TightDartPath`) for Lemma 5.3.
- [`Errata.lean`](Papers/arxiv_1408_2812/Errata.lean): `IsPaperMaxExponent`, `HasPaperMaxExponentRoot`, equivalence on loopless graphs (`hasPaperMaxExponentRoot_iff_isPrimitiveRoot_of_two_le_core`), Footnote 1 self-loop torsion witnesses on `K_3 → K_2^∘`, and unified primitive-root/commutation theorems (Fact 7.3).
- [`Characterization.lean`](Papers/arxiv_1408_2812/Characterization.lean): topological precedence DAG (`TargetPrecedes`, `targetRank`), round-robin interleaving reconstruction (`buildRecoloringWalk`), Theorem 6.1, and Corollary 6.2.
- [`ComponentDecomp.lean`](Papers/arxiv_1408_2812/ComponentDecomp.lean): connected-component subgraphs (`compSubgraph`), roots (`compRoot`), isolated-vertex recoloring, step-length decomposition (`exists_walk_length_le_iff_compRoots`), and minimum component distance (`exists_compWalk_eq_length_iff_min_dist`).
- [`Enumeration.lean`](Papers/arxiv_1408_2812/Enumeration.lean): Fact 7.1, Fact 7.2, Lemma 7.4, Lemma 7.5, Theorem 8.1, and Theorem 8.3 optimization bounds (`coset_min_natAbs_bound`, `allEven_opt_candidate`, `allEven_opt_candidate_of_shortest`).
- [`ThreeColoring.lean`](Papers/arxiv_1408_2812/ThreeColoring.lean): Theorem 9.1 (`exists_hom_completeThree_of_no_cycle_dvd_three`, `colorable_three_of_no_cycle_dvd_three`) proved via Wrochna's reconfiguration argument using Theorem 6.1 with $H = K_3$.
- [`Witnesses.lean`](Papers/arxiv_1408_2812/Witnesses.lean): machine-checked realizations of Figures 1, 6, 7, and 8 and positive/negative uniform decision-language witnesses on `completeThree`, `k2OneLoop`, and `pawWithLoop`.
- [`PolyGraphOps.lean`](Papers/arxiv_1408_2812/PolyGraphOps.lean), [`PolyBFS.lean`](Papers/arxiv_1408_2812/PolyBFS.lean), [`PolyTargetBFS.lean`](Papers/arxiv_1408_2812/PolyTargetBFS.lean), [`PolyTightWalks.lean`](Papers/arxiv_1408_2812/PolyTightWalks.lean), [`PolyWalkAlg.lean`](Papers/arxiv_1408_2812/PolyWalkAlg.lean), [`PolyStepLoops.lean`](Papers/arxiv_1408_2812/PolyStepLoops.lean): uniform polynomial-time target/source graph decoding (`isMnpBool`, `isLooplessBool`), BFS spanning trees on `G`, uniform BFS on `H` and its bipartite double cover `H × K_2` (`targetBfsWalkBits`, `parityBfsWalkBits`), dart-digraph tight-walk detection and explicit tight-walk construction (`tightWalkAlg`, Lemma 5.3), runtime-`nH` walk reduction/conjugacy/primitive-root operations, and fundamental-cycle step loops.
- [`PolySCS.lean`](Papers/arxiv_1408_2812/PolySCS.lean), [`PolySCSSpec.lean`](Papers/arxiv_1408_2812/PolySCSSpec.lean): uniform polynomial-time simultaneous conjugacy solver `scsMode`, Fact 7.2 decider `topoValidDecider_spec*`, full Lemma 7.5 specification `scsMode_spec`, and connected-`G` bridge `scsMode_spec_of_connected`.
- [`PolyReach.lean`](Papers/arxiv_1408_2812/PolyReach.lean): uniform polynomial-time realizability classifier `compRealizableMode` (Theorem 8.1), connected-`G` bridge `compRealizableMode_spec_of_connected`, and Corollary 8.2 (`homReconfLanguage_inP`, `looplessHomReconfLanguage_inP`).
- [`PolyCost.lean`](Papers/arxiv_1408_2812/PolyCost.lean), [`PolynomialTime.lean`](Papers/arxiv_1408_2812/PolynomialTime.lean): uniform polynomial-time component cost evaluation, bounded coset search (Mode 2), `H × K_2` parity-BFS prefix-bridge-suffix minimization (Mode 3), componentwise aggregation (`totalMinDoubleCost`), and Theorem 8.3 (`shortestHomReconfLanguage_inP`, `looplessShortestHomReconfLanguage_inP`).
- [`PolyVarWalkOps.lean`](Papers/arxiv_1408_2812/PolyVarWalkOps.lean), [`PolyCharacterization.lean`](Papers/arxiv_1408_2812/PolyCharacterization.lean): uniform `CharReconfInput` / `encodeReconfWalk` encodings and polynomial-time round-robin topological-sort reconfiguration sequence reconstruction (`charReconfAlg`, `charReconfAlg_spec`) for Theorem 6.1 Part 2.
