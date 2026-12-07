# `arXiv:1401.0500v1` — Kinser Inequalities and Related Matroids

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Amanda Cameron, *"Kinser inequalities and related matroids"*
(`arXiv:1401.0500v1`, compiled source `final2.tex`).

All compiled definitions, lemmas, propositions, theorems, and corollaries across Chapters 1–8 are
formalized faithfully inside `namespace Papers.arxiv_1401_0500` (together with reusable
paper-independent matroid modules in `PaperLib/Combinatorics/Matroid/`), verified solely under
standard Lean axioms with zero `sorry`s and zero megatheorems. Chapter 8 includes a minor
boundary-condition repair of Lemma 8.6 (Oxley Theorem 6.10.10, `3 ≤ r`, see
`## Formalization Notes` below).

## Source & Attribution

- **Title**: *Kinser inequalities and related matroids*
- **Author(s)**: Amanda Cameron
- **Copyright**: Copyright © 2014 Amanda Cameron (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1401.0500 (`arXiv:1401.0500v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

### Paper Modules (`Papers/arxiv-1401.0500/`)

- `Papers/arxiv-1401.0500.lean` — Umbrella re-export module for `Papers.arxiv_1401_0500`.
- `Papers/arxiv-1401.0500/VMatroidAndBasics.lean` — Chapters 1–2: Ingleton and Kinser inequalities,
  finite-rank-axiom impossibility conjecture, Vámos' `VMatroid`, finite matroids, rank axioms
  R1–R3 and `matroidOfRank`, closure axioms CL1–CL4, circuit axioms C1–C3 and `matroidOfCircuits`,
  circuit–hyperplane relaxation, deletion, contraction, duality, Oxley Props. 2.1.7 and 3.3.5,
  transversal matroids, and truncation.
- `Papers/arxiv-1401.0500/KinserClasses.lean` — Chapters 3–4: representable matroids satisfy all
  Kinser inequalities, Kinser matroids `Kin(r)`, `Kin(r)^-`, and `Kin(r)_i^=`, minor and direct-sum
  closure of $\mathcal{K}_n$, independent/flat bad-family reductions, strict containment of
  representable matroids in $\mathcal{K}_\infty$ via $F_7 \oplus F_7^-$, hierarchy containment
  $\mathcal{K}_n \supseteq \mathcal{K}_{n+1}$, strict separation
  $\mathrm{Kin}(n)^- \in \mathcal{K}_{n-1} \setminus \mathcal{K}_n$, excluded-minor partition for
  $\mathcal{K}_4$, and $\mathcal{K}_4 = \mathcal{K}_4^*$.
- `Papers/arxiv-1401.0500/KinserFiveDualSetup.lean` — Chapter 5 setup: rank formulas, single-element
  contraction representability, dual-deletion membership, bad-flat reductions, and symmetry
  involution for $\mathrm{Kin}(5)^-$.
- `Papers/arxiv-1401.0500/KinserFiveDual.lean` — Chapter 5 main proof: exhaustive case analysis
  (Cases 1–4) proving $\mathrm{Kin}(5)^- \in \mathcal{K}_5^*$ (`kinserFive_dual_mem`) and
  $\mathcal{K}_5 \neq \mathcal{K}_5^*$ (`kinserFive_ne_dual`).
- `Papers/arxiv-1401.0500/Complexity.lean` — Chapter 6: binary spikes $Z_r$, matrix representation
  $[I_r \mid J_r - I_r]$ over $\mathrm{GF}(2)$, even-rank relaxation failure of Ingleton and Kinser
  inequalities, and the $2^{r-1}$ independence-oracle query lower bound ruling out polynomial-time
  oracle machines for $\mathcal{K}_n$ and $\mathcal{K}_n^*$ ($n \ge 4$).
- `Papers/arxiv-1401.0500/ExcludedMinors.lean` — Chapter 7 Lemma 7.2: embedding any
  finite $\mathbb{K}$-representable matroid as a minor of a rank-$r$ matroid partitioned into two
  independent hyperplanes over an infinite field $\mathbb{K}$.
- `Papers/arxiv-1401.0500/ExcludedMinorsBase.lean`, `ExcludedMinorsBuild.lean`,
  `ExcludedMinorsProps.lean`, `ExcludedMinorsContract.lean`, `ExcludedMinorsDoubleRelax.lean`,
  `ExcludedMinorsMain.lean` — Chapter 7 main construction and theorem: building $N$ and its
  relaxation $N' = N\text{.relax}(H_0 \cup \{e,f\})$ with $N' \in \mathcal{K}_n \setminus
  \mathcal{K}_{n+1}$, proving all proper minors are $\mathbb{K}$-representable (contraction of
  $e, f$, deletion, and double-relaxation Lemma 7.7), concluding Theorem 7.3
  (`excludedMinor_kinserSucc_of_representable`), the Mayhew–Newman–Whittle theorem
  (Theorems 1.5 and 7.1, `mnw_excludedMinor_of_representable`), the infinite excluded-minors
  strengthening (`infinite_excludedMinors_representable`), and an unconditional witness over
  $\mathbb{Q}$ (`excludedMinor_kinserSucc_witness`).
- `Papers/arxiv-1401.0500/ConjecturesAndErrata.lean` — Chapter 8: open conjectures on
  $\mathcal{K}_n^*$, implication Conjecture 8.3 $\Rightarrow$ Conjecture 8.4
  ($\mathcal{K}_\infty^* = \mathcal{K}_\infty$), Dowling geometries, repaired Lemma 8.6 (Oxley
  Theorem 6.10.10, $r \ge 3$) with $r = 1, 2$ counterexamples and non-vacuity witnesses, skew
  partial fields, chain groups, elementary/$G$-primitive chains, cocircuit matroid construction,
  and representability bridges.

### Shared Library Modules Added (`PaperLib/Combinatorics/Matroid/`)

- `PaperLib/Combinatorics/Matroid/KinserInequality.lean` — Ingleton/Kinser inequalities,
  $\mathcal{K}_n$, $\mathcal{K}_\infty$, dual classes $\mathcal{K}_n^*$, $\mathcal{K}_\infty^*$,
  representability soundness, and canonical open-conjecture `Prop` definitions.
- `PaperLib/Combinatorics/Matroid/KinserMatroid.lean` — Transversal matroids $M_{r+1}$, Kinser
  matroids $\mathrm{Kin}(r)$, $\mathrm{Kin}(r)^-$, $\mathrm{Kin}(r)_i^=$, non-Fano matroid
  $F_7^-$, infinite-field representability, circuit–hyperplane characterizations, and
  $\mathrm{Kin}(r)^- \notin \mathcal{K}_r$.
- `PaperLib/Combinatorics/Matroid/BinarySpike.lean` — Binary spikes $Z_r$ over $\mathrm{GF}(2)$,
  circuit and circuit–hyperplane classification, self-duality for even $r$, and Ingleton violation
  under arbitrary circuit–hyperplane relaxation.
- `PaperLib/Combinatorics/Matroid/DowlingGeometry.lean` &
  `PaperLib/Combinatorics/Matroid/DowlingRepresentation.lean` — Dowling geometries $Q_r(G)$ via
  biased/frame matroids, circuit characterization, repaired Oxley Theorem 6.10.10 ($3 \le r$),
  $r = 1, 2$ counterexamples, and `Matroid.DowlingKinserConjecture`.
- `PaperLib/Combinatorics/Matroid/SkewPartialField.lean` — Skew partial fields, $R$-chain groups,
  elementary and $G$-primitive chains, $\mathbb{P}$-chain groups, cocircuit matroid construction,
  field-representability bridge, and `Matroid.SkewPartialFieldKinserConjecture`.

## Statement Coverage

| Source (`final2.tex`) | Formalized Declaration (`Papers.arxiv_1401_0500.*`) |
| --- | --- |
| Definitions 1.1–1.2 (Ingleton & Kinser inequalities, L88–119) | `ingletonInequality_iff`, `kinserInequality_four_iff_ingleton`, `isInKinserClass_iff_subsets` |
| Conjecture 1.3 (L123–126) | `finiteRankAxiomImpossibilityConjecture_iff` |
| Definition 1.4 (V-matroids, L130–138) | `VMatroid`, `VMatroid.toMatroid`, `VMatroid.toFinitaryMatroid` |
| Theorems 1.5 & 7.1 (Mayhew–Newman–Whittle, L146–148, L1932–1934) | `mnw_excludedMinor_of_representable`, `mnw_excludedMinor_of_representable_ulift`, `infinite_excludedMinors_representable` |
| Definitions 2.1–2.17 & Lemmas 2.3, 2.5, 2.6, 2.12, 2.13, 2.16 (L156–291) | `matroidOfRank`, `closure_cl1`–`closure_cl4`, `isCircuit_c1`–`isCircuit_c3`, `matroidOfCircuits`, `relax_rank_properties`, `relax_dual_eq`, `relax_contractElem_of_notMem`, `relax_deleteElem_of_notMem_of_not_isColoop`, `relax_deleteElem_of_mem`, `relax_contractElem_of_mem_of_not_isLoop`, `transversalMatroid_spec`, `truncation_spec` |
| Lemma 3.2 (L327–387) | `matroid_isRepresentableOver_isInKinserClass`, `matroid_isRepresentableOver_isInKinserClassInf` |
| Definitions 3.3–3.4 (L392–402) | `KinserClass`, `KinserClassInf`, `DualKinserClass`, `DualKinserClassInf` |
| Lemmas 3.5–3.8 ($\mathrm{Kin}(r)$, $\mathrm{Kin}(r)^-$, $\mathrm{Kin}(r)_i^=$, L485–511) | `kinserMatroid_isRepresentableOver`, `kinserMatroid_isCircuitHyperplane_pair`, `kinserMatroidRelax_not_isInKinserClass`, `kinserMatroidDoubleRelax_isRepresentableOver` |
| Lemmas 3.9–3.11, Definition 3.12 & Lemma 3.13 (L515–616) | `isMinorClosedClass_finiteKinserClass`, `exists_badFamily_indep`, `exists_badFamily_isFlat`, `isInKinserClass_disjointSum` |
| Lemma 4.1 (L623–637) | `fanoDisjointSumNonFano_props` |
| Lemmas 4.2–4.3 (L639–732) | `isInKinserClass_of_succ`, `kinserMatroidRelax_isInKinserClass_pred`, `kinserMatroidRelax_in_gap` |
| Lemmas 4.4–4.5 (L744–858) | `excludedMinor_kinserFour_partition`, `kinserFour_dual_iff`, `isDualClosedClass_finiteKinserFour` |
| Theorems 4.6 & 5.1 (L933–935, L956–1886) | `kinserFive_dual_mem`, `kinserFive_ne_dual`, `not_isDualClosedClass_finiteKinserFive` |
| Definition 6.1, Lemma 6.2 & Theorem 6.3 (L1894–1926) | `binarySpike`, `binarySpike_iso_matrixVec`, `even_binarySpike_relax_not_satisfiesIngleton`, `oracleAlg_kinserClass_lower_bound`, `no_polytime_oracleAlg_kinserClass`, `no_polytime_oracleAlg_dualKinserClass` |
| Lemma 7.2 (L1937–1940) & MNW Lemma 2.2 | `exists_vector_notMem_subspaces`, `exists_nonzero_notMem_subspaces`, `exists_partition_two_indep_hyperplanes_hasIsoMinor` |
| Theorem 7.3 & Lemmas 7.4–7.8 (L1944–2062) | `ch7_base_properties`, `ch7_two_ch_representable`, `ch7_proper_minors_representable`, `ch7_isInKinserClass_n`, `excludedMinor_kinserSucc_of_representable`, `excludedMinor_kinserSucc_of_representable_ulift`, `excludedMinor_kinserSucc_witness` |
| Conjectures 8.1–8.4 (L2070–2094) | `kinserClassNotDualClosedConjecture`, `kinserRelaxDualGapConjecture`, `kinserDualShiftConjecture`, `kinserInfDualClosedConjecture`, `kinserInfDualClosedConjecture_of_kinserDualShiftConjecture` |
| Definition 8.5, Lemma 8.6 (Oxley Theorem 6.10.10) & Conjecture 8.7 (L2107–2124) | `dowlingGeometry_rank`, `dowlingGeometry_isCircuit_triangle_iff`, `dowlingGeometry_isCircuit_handcuff`, `dowlingGeometry_isRepresentableOver_iff`, `dowlingGeometry_isInKinserClassInf_of_isCyclic`, `dowlingKinserConjecture` |
| Definitions 8.8–8.12, Lemma 8.13 & Conjecture 8.14 (L2128–2165) | `SkewPartialField`, `RChainGroup`, `IsElementarySkewChain`, `IsGPrimitiveChain`, `SkewPartialFieldChainGroup`, `skewPartialFieldMatroid_isCocircuit_iff`, `IsRepresentableOverSkewPartialField`, `isRepresentableOver_isRepresentableOverSkewPartialField`, `skewPartialFieldKinserConjecture` |

## Formalization Notes

- **Lemma 8.6 (Chapter 8, citing Oxley Theorem 6.10.10, `final2.tex:2116-2118`, `arXiv:1401.0500v1`)**:
  The compiled statement characterizes when a rank-$r$ Dowling geometry $Q_r(G)$ over a finite group
  $G$ is representable over a field $\mathbb{F}$ ("if and only if $G$ is isomorphic to a subgroup of
  the multiplicative group of $\mathbb{F}$") without stating the rank condition $r \ge 3$ from
  Oxley's Theorem 6.10.10. Without $r \ge 3$, the forward direction fails at both $r = 1$ and
  $r = 2$:
  - At $r = 1$, $Q_1(\mathbb{Z}/2\mathbb{Z}) \cong U_{1,1}$ is representable over $\mathbb{F}_2$,
    even though $|\mathbb{F}_2^\times| = 1$ admits no injective homomorphism from
    $\mathbb{Z}/2\mathbb{Z}$ (`Papers.arxiv_1401_0500.dowlingGeometry_rank_one_counterexample`).
  - At $r = 2$, $Q_2(\mathbb{Z}/3\mathbb{Z}) \cong U_{2,5}$ is representable over $\mathbb{F}_5$,
    even though $3 \nmid 4 = |\mathbb{F}_5^\times|$ so $\mathbb{Z}/3\mathbb{Z}$ does not embed into
    $\mathbb{F}_5^\times$ (`Papers.arxiv_1401_0500.dowlingGeometry_rank_two_counterexample`).
  - The unguarded universal statements (both injective-homomorphism and `Subgroup` forms) are
    disproved under standard Lean axioms in `Papers.arxiv_1401_0500.oxley_6_10_10_unguarded_false`
    and `Papers.arxiv_1401_0500.oxley_6_10_10_unguarded_subgroup_false`.
  - With the sharp hypothesis `3 ≤ r`, the full characterization is proved in
    `Papers.arxiv_1401_0500.dowlingGeometry_isRepresentableOver_iff` (and
    `dowlingGeometry_isRepresentableOver_iff_subgroup`), with unconditional non-vacuity and
    sharpness witnesses in `Papers.arxiv_1401_0500.oxley_6_10_10_hypotheses_nonvacuous`
    (nontrivial `G = Multiplicative (ZMod 3)`, `F = ZMod 5`) and
    `Papers.arxiv_1401_0500.dowlingGeometry_rank_three_zmod_three_witness` (at $r = 3$,
    showing $Q_3(\mathbb{Z}/3\mathbb{Z})$ is $\mathbb{C}$-representable and lies in
    $\mathcal{K}_\infty$ while failing $\mathbb{F}_5$-representability), and all downstream
    consequences (such as `dowlingGeometry_isInKinserClassInf_of_isCyclic`, which holds for all
    $r \ge 0$) are proved in full.
