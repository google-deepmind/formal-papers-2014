# The Derivative Degree Sequences of Finite Simple Connected Graphs are Parking Functions (`arXiv:1409.4163v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Johan Kok, *The Derivative Degree Sequences of Finite Simple Connected Graphs are Parking Functions* (`arXiv:1409.4163v1`, `main.tex`).

## Formalization Notes

The notes below record mathematical statement discrepancies and formalization notes observed in the compiled text of Johan Kok, *The Derivative Degree Sequences of Finite Simple Connected Graphs are Parking Functions* (`arXiv:1409.4163v1`, `main.tex`), together with Lean 4 counterexamples on genuine `SimpleGraph` / sequence carriers and sharp amended formulations.

1. **Converse of zero-prepending remark (Section 2, prose immediately following Theorem 2.1, `arXiv:1409.4163v1`)**:
   - *Source statement*: Following Theorem 2.1, the prose states that $(0, a_1, \dots, a_n)$ is a parking function on $n + 1$ parking spaces if and only if $(a_1, \dots, a_n)$ is a parking function on $n$ parking spaces.
   - *Discrepancy*: Only the forward direction holds in general (`Combinatorics.isZeroParkingFunction_option_zero`). The sequence $(0, 2, 2)$ parks on $3$ spaces ($0 \mapsto p_1$, $2 \mapsto p_2$, $2 \mapsto p_3$), whereas $(2, 2)$ fails to park on $2$ spaces because no entry is $\le 1$.
   - *Lean witness*: `Combinatorics.zero_prepend_converse_counterexample` in `Papers/arxiv_1409_4163/ParkingSeq.lean`.

2. **Proposition 2.2 ($\Delta(G) \le \lceil n / 2 \rceil$, Section 2, `arXiv:1409.4163v1`)**:
   - *Source statement*: Claims that for every finite simple connected graph $G$ on $n$ vertices, if $\Delta(G) \le \lceil n / 2 \rceil$, then the degree sequence $d(G)$ is a parking function.
   - *Discrepancy*: Every cycle graph $C_n$ ($n \ge 3$) is simple and connected with $\Delta(C_n) = 2 \le \lceil n / 2 \rceil$, yet its degree sequence $(2, \dots, 2)$ has no entry $\le 1$ and is not a parking function. Even if $G$ is additionally required to possess a pendant vertex, the bound $\Delta(G) \le \lceil n / 2 \rceil$ remains insufficient: attaching a pendant vertex to $K_{3,3}$ yields a connected $7$-vertex graph with degree sequence $(4, 3, 3, 3, 3, 3, 1)$, where $\Delta = 4 = \lceil 7 / 2 \rceil$, which still fails at prefix threshold $2$.
   - *Lean witnesses & repairs*:
     - Counterexamples: `SimpleGraph.cycleGraph_not_isZeroParkingFunction`, `SimpleGraph.proposition_2_2_counterexample` (`cycleGraph 3`), and `SimpleGraph.proposition_2_2_pendant_counterexample` (`SimpleGraph.prop22Counterexample7` on `Fin 7`) in `Papers/arxiv_1409_4163/DegreeParking.lean`.
     - Sharp sufficient conditions: `SimpleGraph.isZeroParkingFunction_degree_of_le_one` ($\Delta(G) \le 1$) and `SimpleGraph.isZeroParkingFunction_degree_of_le_two_of_exists_le_one` ($\Delta(G) \le 2$ with at least one vertex of degree $\le 1$).

3. **Corollary 2.3 (Pendant-vertex boundary guard $|V| \ge 2$, Section 2, `arXiv:1409.4163v1`)**:
   - *Source statement*: Claims that if the degree sequence of a finite simple connected graph $G$ is a parking function, then $G$ has at least one pendant vertex.
   - *Discrepancy*: Under the paper's zero-relaxed parking function convention, the $1$-vertex connected graph $K_1$ (`Fin 1`) has degree sequence $(0)$, which is a valid zero-allowed parking function on $1$ space, yet $K_1$ has no pendant vertex because its unique vertex has degree $0$.
   - *Lean theorems & boundary guard*: `SimpleGraph.exists_degree_le_one_of_isZeroParkingFunction` proves unconditionally for any nonempty finite graph (`[Nonempty V]`) that some vertex has degree $\le 1$, and `SimpleGraph.exists_isPendant_of_isZeroParkingFunction` proves the exact pendant-vertex conclusion under `[Nontrivial V]` ($|V| \ge 2$) in `Papers/arxiv_1409_4163/DegreeParking.lean`.

4. **Lemma 2.4 ($\Delta(J_n(1)) \le \lceil n / 2 \rceil$, Section 2, `arXiv:1409.4163v1`)**:
   - *Source statement*: States that every finite Jaco graph $J_n(1)$ satisfies $\Delta(J_n(1)) \le \lceil n / 2 \rceil$, and Corollary 2.5 deduces that $d(J_n(1))$ is a parking function via Proposition 2.2.
   - *Discrepancy*: Under the standard inductive definition of the finite Jaco graph $J_n(1)$ (vertices $v_1, \dots, v_n$ with $v_i \sim v_j$ for $i < j \iff j \le 2i - d^-(v_i)$), the bound $\Delta(J_n(1)) \le \lceil n / 2 \rceil$ holds for $1 \le n \le 7$ and $n = 9$ but fails beginning at $n = 8$, where vertex $v_5$ (zero-indexed `4 : Fin 8`) has $2$ in-neighbors $\{v_3, v_4\}$ and $3$ out-neighbors $\{v_6, v_7, v_8\}$, giving degree $5 > \lceil 8 / 2 \rceil = 4$. Nevertheless, Corollary 2.5 holds unconditionally for all $n$ directly from $d_{J_n(1)}(v_i) \le i$.
   - *Lean witnesses & proofs*: `SimpleGraph.jacoGraph_maxDegree_le_of_le_seven`, `SimpleGraph.jacoGraph_maxDegree_le_nine`, `SimpleGraph.jacoGraph_eight_counterexample`, and `SimpleGraph.jacoGraph_isZeroParkingFunction` in `Papers/arxiv_1409_4163/DegreeParking.lean`.

5. **Corollary 2.8 (Unicyclic graphs, Section 2, `arXiv:1409.4163v1`)**:
   - *Source statement*: Claims that the degree sequence of any unicyclic graph is a parking function.
   - *Discrepancy*: Proposition 2.7 assumes that at least one pendant vertex remains, whereas Corollary 2.8 omits that assumption. The cycle $C_3$ is connected and unicyclic (`(cycleGraph 3).IsUnicyclic`), yet $(2, 2, 2)$ is not a parking function.
   - *Lean witness & repair*: Counterexample `SimpleGraph.corollary_2_8_counterexample` (`cycleGraph 3`); repaired sharp theorem `SimpleGraph.isZeroParkingFunction_degree_of_isUnicyclic_of_exists_isPendant` (and `SimpleGraph.isZeroParkingFunction_tree_sup_edge` for Proposition 2.7) in `Papers/arxiv_1409_4163/DegreeParking.lean`.

6. **Theorem 2.10 (Daneel's theorem, Section 2, `arXiv:1409.4163v1`)**:
   - *Source statement*: Claims that every derivative degree sequence $d_d(G) \in \mathbb{D}_d(G)$ of a finite simple connected graph $G$ is a parking function.
   - *Discrepancy*: The theorem holds for all finite simple graphs on $n \le 6$ vertices, but fails starting at $n = 7$. Attaching a vertex of degree $2$ to two vertices of $K_6$ produces a finite simple connected $7$-vertex graph with degree sequence $(6, 6, 5, 5, 5, 5, 2)$; taking the scale $\ell = 2$ gives the derivative degree sequence $(3, 3, 3, 3, 3, 3, 1)$, which is not a parking function because only $1 < 2$ entries are $\le 2$.
   - *Lean witness & repairs*:
     - Counterexample: `SimpleGraph.daneelCounterexample7` and `SimpleGraph.daneel_theorem_counterexample` in `Papers/arxiv_1409_4163/DerivativeDegree.lean`.
     - Amended theorems: `SimpleGraph.derivativeDegreeSeq_isZeroParkingFunction_of_card_le_six` (sharp bound $|V| \le 6$), `SimpleGraph.derivativeDegreeSeq_isZeroParkingFunction_of_degree_le_two_mul` (sufficient condition $\forall v,\, G.\mathrm{degree}\;v \le 2\ell$), and `SimpleGraph.derivativeDegreeSeq_isZeroParkingFunction_iff` (exact prefix-count criterion).

7. **Theorem 2.14 (a), (b) and intermediate claim $\xi(K_n) = 1$ (Section 2.2, `arXiv:1409.4163v1`)**:
   - *Source statements*: Theorem 2.14(a) asserts $\xi(G_1 + G_2) \le 1$ whenever $d(G_1)$ and $d(G_2)$ are both parking functions; Theorem 2.14(b) asserts $\xi(G_1 + G_2) \le \xi(G_1) + \xi(G_2) + 1$ otherwise; the proof of part (b) also asserts $\xi(K_n) = 1$ for all $n \in \mathbb{N}$ (and $\xi(C_n + C_m) = 2$).
   - *Discrepancies*:
     1. In `K_n`, two vertices park per round until $1$ or $2$ vertices remain, giving $\xi(K_n) = \lfloor (n - 1) / 2 \rfloor$ (as proved in Lemma 2.12), so $\xi(K_5) = 2 \ne 1$.
     2. For part (a), $P_4$ is a tree with a parking-function degree sequence ($\xi(P_4) = 0$), yet in the join $P_4 + P_4$ on $8$ vertices, parking the four degree-$5$ leaves first fills slots $p_5, \dots, p_8$ and leaves the four internal vertices inducing $K_4$ on slots $p_1, \dots, p_4$, which requires $2$ loops ($\xi(P_4 + P_4) \ge 2 > 1$).
     3. For part (b), $\xi(C_{20}) = 1$, yet in the join $C_{20} + C_{20}$ on $40$ vertices, a greedy stream leaving $P_{10} + P_{11}$, then $P_4 + P_6$, then $K_4$, then $K_2$ requires $4$ loops ($\xi(C_{20} + C_{20}) \ge 4 > \xi(C_{20}) + \xi(C_{20}) + 1 = 3$).
   - *Lean witnesses & repair*: `SimpleGraph.loopingNumber_completeGraph_eq`, `SimpleGraph.completeGraph_five_loopingNumber`, `SimpleGraph.theorem_2_14_a_counterexample`, `SimpleGraph.theorem_2_14_b_counterexample`, and the general sharp bound `SimpleGraph.loopingNumber_join_le` ($\xi(G_1 + G_2) \le \lfloor (|V_1| + |V_2| - 1) / 2 \rfloor$) in `Papers/arxiv_1409_4163/LoopingNumber.lean`.

8. **Remainder degree notes in Sections 2.3.1 and 2.3.2 (`arXiv:1409.4163v1`)**:
   - *Source statements*: Section 2.3.1 writes that after $10$ vertices of the Frucht graph $F_1$ park on the first stream, the $2$ remaining vertices are always isolated with induced degree $0$. Section 2.3.2 writes that among the $3$ remaining vertices of the Folkman graph $F_2$, at most one has induced degree $2$ and the other two have degree $0$.
   - *Discrepancy*: Both looping-number conclusions ($\xi(F_1) = 1$ and $\xi(F_2) = 1$) hold unconditionally, but the stated intermediate induced-degree descriptions admit counterexamples depending on vertex arrival order: in `fruchtGraph12`, choosing two adjacent vertices last leaves $K_2$ with induced degrees $(1, 1)$; in any $3$-vertex simple graph, if one vertex has degree $2$, the other two vertices both have degree at least $1$ (in `folkmanGraph20`, choosing $\{0, 1, 10\}$ last leaves $P_3$ with induced degrees $(2, 1, 1)$).
   - *Lean witnesses & theorems*: `SimpleGraph.fruchtGraph12_non_isolated_remainder_witness`, `SimpleGraph.loopingNumber_fruchtGraph12`, `SimpleGraph.one_le_inducedDeg_of_card_eq_three_of_inducedDeg_eq_two`, `SimpleGraph.folkmanGraph20_path3_remainder_witness`, and `SimpleGraph.loopingNumber_folkmanGraph20` in `Papers/arxiv_1409_4163/SpecialGraphs.lean`.

## Source & Attribution

- **Title**: *The Derivative Degree Sequences of Finite Simple Connected Graphs are Parking Functions*
- **Author**: Johan Kok
- **Copyright**: Copyright © 2014 Johan Kok (retained under the Creative Commons Attribution 3.0 Unported license)
- **Source**: <https://arxiv.org/abs/1409.4163> (`arXiv:1409.4163v1`, 2014-09-15; `main.tex`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) — canonical URL <https://creativecommons.org/licenses/by/3.0/>, legal code <https://creativecommons.org/licenses/by/3.0/legalcode>
- **Disclaimer of Warranties**: The source work and this adaptation are provided as-is without warranties of any kind (see Sections 5–6 of CC BY 3.0 at <https://creativecommons.org/licenses/by/3.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv-1409.4163/`, the root umbrella `Papers/arxiv-1409.4163.lean`, and this `README.md` are an AI-generated formalization adapted from the source preprint (translating definitions, statements, and proofs into Lean 4 and adding counterexamples and repaired formulations where the source statements fail). No endorsement by or affiliation with the original author is implied.

## Scope

- Every theorem in `Papers.arxiv_1409_4163` is formalized without `sorry` and proved under standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with zero external axioms or conjectures.
- All graphs are modeled on Mathlib's `SimpleGraph V` over finite vertex types `[Fintype V]`, reusing `Combinatorics.IsParkingFunction` (`PaperLib.Combinatorics.ParkingFunction.Basic`), `SimpleGraph.IsUnicyclic`/`IsPendant` (`PaperLib.Combinatorics.SimpleGraph.PendantPruning`), `SimpleGraph.disjointUnion` (`PaperLib.Combinatorics.SimpleGraph.Kneser`), `SimpleGraph.join` (`PaperLib.Combinatorics.StructuralDecomposition.Modular`), and `SimpleGraph.octahedronGraph` (`PaperLib.Combinatorics.ElectricalNetwork.Platonic`).
- All valid results of `arXiv:1409.4163v1` (Corollary 1.1, Theorem 2.1, Corollary 2.3, Corollary 2.5, Theorem 2.6, Proposition 2.7, Lemma 2.9, Theorem 2.11, Lemma 2.12, finite-index Corollary 2.13, and Section 2.3 examples) are proved faithfully. Where the source preprint contains statement discrepancies (Proposition 2.2, Lemma 2.4, Corollary 2.8, Theorem 2.10 Daneel's theorem, Theorem 2.14, and prose notes in Section 2 and Sections 2.3.1–2.3.2), the formalization provides compiling counterexamples on genuine finite graphs and proves sharp amended theorems; see `## Formalization Notes`.
- For Corollary 2.13 (written $\xi(\cup_{i \in \mathbb{N}} P_i) = \xi(P_{\sum_{i \in \mathbb{N}}})$ in the source text), the proof by two-graph induction shows a finite collection of nonempty paths is intended; `SimpleGraph.loopingNumber_disjointUnion_pathGraph` formalizes the finite-index identity over arbitrary nonempty `[Fintype ι]`.

## Module Overview

| Module / File | Paper Section(s) | Key Formalized Contents |
|:--- |:--- |:--- |
| [`ParkingSeq.lean`](Papers/arxiv_1409_4163/ParkingSeq.lean) | §1, Cor. 1.1 | `Combinatorics.IsZeroParkingFunction`, bridge to `IsParkingFunction`, sorting/permutation criteria, greedy `parkStep`/`parkStream` equivalence, zero-prepending (`isZeroParkingFunction_option_zero` and converse witness), `Sigma`/`Sum` closure, and `isZeroParkingFunction_insert_leaf`. |
| [`DegreeParking.lean`](Papers/arxiv_1409_4163/DegreeParking.lean) | §2 (Thm. 2.1–Lem. 2.9) | Spanning subgraphs (Thm. 2.1), `C_n`/7-vertex counterexamples and adjusted formulations for Prop. 2.2, pendant existence (Cor. 2.3), Jaco graphs `jacoGraph` (Lem. 2.4 counterexample at `n = 8`, Cor. 2.5 for all `n`), trees (Thm. 2.6), unicyclic graphs with pendant (Prop. 2.7 & Cor. 2.8 repair/`C_3` witness), and disjoint unions (Lem. 2.9). |
| [`DerivativeDegree.lean`](Papers/arxiv_1409_4163/DerivativeDegree.lean) | §2 (Def. 2.1, Thm. 2.10) | `SimpleGraph.derivativeDegreeSeq`, `SimpleGraph.derivativeDegreeSeqs`, 7-vertex connected counterexample `daneelCounterexample7` refuting Daneel's theorem, sharp small-order theorem (`|V| ≤ 6`), `G.degree v ≤ 2 * ℓ` criterion, and exact prefix characterization. |
| [`LoopingNumber.lean`](Papers/arxiv_1409_4163/LoopingNumber.lean) | §§2.1–2.2 (Thm. 2.11–2.14) | `SimpleGraph.LoopingTrace`, `recursiveParkingSet`, `loopingNumber`, termination & finiteness (Thm. 2.11), sharp bound `⌊(n - 1) / 2⌋` (Lem. 2.12), `K_n`/`C_n`/`P_n` values, finite path unions (Cor. 2.13), and join counterexamples `P_4 + P_4`, `C_20 + C_20`, and `K_5` to Thm. 2.14 with repaired join bound. |
| [`SpecialGraphs.lean`](Papers/arxiv_1409_4163/SpecialGraphs.lean) | §2.3 (§§2.3.1–2.3.3) | 12-vertex asymmetric Frucht graph (`fruchtGraph12`, `ξ = 1`), 20-vertex semisymmetric Folkman graph (`folkmanGraph20`, `ξ = 1`), Platonic octahedron (`octahedronGraph`, `ξ = 2` with both `C_3` and `P_3` traces), and §2.3.1–2.3.2 remainder witnesses. |
| [`../arxiv-1409.4163.lean`](Papers/arxiv_1409_4163/) | Umbrella | Public re-export of all five modules. |
