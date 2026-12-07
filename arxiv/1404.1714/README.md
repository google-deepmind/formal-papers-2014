# Characteristics of the Jaco Graph, $J_\infty(a), a \in \mathbb{N}$ (`arXiv:1404.1714v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all definitions, structural properties, lemmas, propositions, corollaries, and theorems in `arXiv:1404.1714v1`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or unproved hypotheses, including an unconditional proof of Proposition 4.4 (marked conjectured in the source).

## Formalization Notes

The notes below record minor statement discrepancies encountered while formalizing `arXiv:1404.1714v1` (`main.tex`, submitted 7 April 2014), together with the adjusted statements proved in Lean and the accompanying counterexamples verified in `Papers/arxiv_1404_1714/Errata.lean` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Lemma 1.4 (`main.tex:95-99`, `arXiv:1404.1714v1`) — Coefficient Bound at $i = 2$

- **Source statement**: Expresses $n = \sum_{i \in \mathbb{N}} \alpha_i U_i$ uniquely subject to $0 \le \alpha_1 < a$, $0 \le \alpha_i \le a$ ($i > 2$), and $\alpha_i = a \implies \alpha_{i - 1} = 0$.
- **Note**: Writing $i > 2$ rather than $i \ge 2$ leaves $\alpha_2$ unconstrained from above. At $a = 1, n = 2$, both $2 U_2(1, -1) = 2$ ($\alpha_2 = 2$) and $1 U_3(1, -1) = 2$ ($\alpha_3 = 1$) satisfy all printed constraints (including $\alpha_i = 1 \implies \alpha_{i - 1} = 0$, since $\alpha_2 = 2 \ne 1$), so uniqueness does not hold without $0 \le \alpha_2 \le a$. (In addition, the auxiliary display $U_{2j} = \sum_{i = 2}^j a U_{2i - 1}$ inside the proof of Theorem 1.5 at `main.tex:117` omits the $i = 1$ summand $a U_1 = a$; including $i = 1$ gives $U_{2j} = \sum_{i = 1}^j a U_{2i - 1}$, and Theorem 1.5 itself holds as stated.)
- **Formalization**: `IsGenZeckendorf` (`LucasZeckendorf.lean`) imposes `∀ i, 2 ≤ i → α i ≤ a`, under which `existsUnique_genZeckendorf` proves existence and uniqueness for all $a \in \mathbb{N}_+$ and $n \in \mathbb{N}$.
- **Counterexample**: `Papers.arxiv_1404_1714.erratum_lemma_1_4_literal_nonunique` (`Errata.lean`).

---

### 2. Lemma 2.2 (`main.tex:155-157`, `arXiv:1404.1714v1`) — Smallest Tail to $v_n$ vs. Prime Jaconian Vertex

- **Source statement**: If $(v_i, v_n)$ is defined in $J_n(a)$ for smallest $i$, then $v_i$ is the prime Jaconian vertex of $J_n(a)$.
- **Note**: As the proof notes (`main.tex:159`), $d(v_j) \le d(v_i)$ holds for all $j > i$, and in fact $d(v_j) \le d(v_i)$ also holds for all $j < i$, so $v_i$ always attains maximum degree $\Delta(J_n(a))$ ($v_i \in \mathbb{J}(J_n(a))$). However, $v_{i - 1}$ can tie $v_i$ in degree when $a(i - 1) + c_{a, i} = n$, making $v_{i - 1}$ the lowest-indexed (prime) Jaconian vertex. Specifically, in $J_4(1)$ ($a = 1, n = 4$), the arcs are $(v_1, v_2), (v_2, v_3), (v_3, v_4)$, so $v_3$ is the smallest tail of an arc to $v_4$, whereas $d(v_2) = d(v_3) = 2 = \Delta(J_4(1))$ gives prime Jaconian vertex $v_2 \ne v_3$.
- **Formalization**: `lemma_2_2_repaired` (`FiniteGraph.lean`) proves that whenever $(v_i, v_n)$ is defined for smallest $i$ in $J_n(a)$, $i = c_{a, n}$, $v_i \in \mathbb{J}(J_n(a))$, and either $v_i$ or $v_{i - 1}$ is the prime Jaconian vertex (characterized by `primeJaconianVertex_eq_pred_iff`). Notably, completeness of the Hope subgraph (`hopeSubgraph_eq_top`) and Corollary 3.3 (`corollary_3_3_edgeFinset_succ`) remain valid in both cases.
- **Counterexample**: `Papers.arxiv_1404_1714.erratum_lemma_2_2_counterexample` (`Errata.lean`).

---

### 3. Theorem 3.2 (`main.tex:190-199`, `arXiv:1404.1714v1`) — Summation Upper Limit $k = \Delta(J_n(a))$ vs. Prime Jaconian Index

- **Source statement**: If $\Delta(J_n(a)) = k$, then $\epsilon(J_n(a)) = \epsilon(\mathbb{H}(J_n(a))) + \sum_{i = 1}^k d^+(v_i)$.
- **Note**: By Definition 2.4 (`main.tex:140-143`), the Hope subgraph $\mathbb{H}(J_n(a))$ is induced on $\{v_{p + 1}, \dots, v_n\}$ where $v_p$ is the prime Jaconian vertex. When $a = 1$ and $n \ge 2$, $p = \Delta(J_n(1)) = k$, so the formula holds (`theorem_3_2_of_one`). For $a \ge 2$, however, $p$ can be strictly smaller than $k = \Delta(J_n(a))$: in $J_3(2)$ ($a = 2, n = 3$), $J_3(2) \cong K_3$ has $\epsilon(J_3(2)) = 3$, $k = \Delta(J_3(2)) = 2$, prime Jaconian vertex $v_1$ ($p = 1$), and $\epsilon(\mathbb{H}(J_3(2))) = \epsilon(K_2) = 1$, whereas $\epsilon(\mathbb{H}(J_3(2))) + \sum_{i = 1}^2 d^+(v_i)$ evaluates to $1 + (2 + 1) = 4 \ne 3$ using finite outdegrees in $J_3(2)$ and to $1 + (2 + 3) = 6 \ne 3$ using infinite outdegrees in $J_\infty(2)$. Notably, in `main.tex:198` the proof substitutes $(n - k)(n - k - 1)/2$ for $\epsilon(\mathbb{H}(J_n(a)))$, which cancels the extra finite outdegrees $\sum_{i = p + 1}^k (n - i)$ and yields a valid identity for all $a, n$ when $d^+(v_i)$ denotes finite outdegree in $J_n(a)$.
- **Formalization**: `theorem_3_2_repaired` (`EdgesAndBettina.lean`) proves $\epsilon(J_n(a)) = \epsilon(\mathbb{H}(J_n(a))) + \sum_{v \le v_p} d^+_{J_n(a)}(v)$ for all $a, n \in \mathbb{N}_+$; `theorem_3_2_closed_finite_outDegree` proves the line-198 closed formula $(n - k)(n - k - 1)/2 + \sum_{v \le k} d^+_{J_n(a)}(v)$ for all $a, n \in \mathbb{N}_+$; and `theorem_3_2_of_one` / `theorem_3_2_of_one_eq` prove the literal statement at $a = 1$.
- **Counterexample**: `Papers.arxiv_1404_1714.erratum_theorem_3_2_counterexample` (`Errata.lean`).

---

### 4. Lemma 3.6 (`main.tex:230-235`, `arXiv:1404.1714v1`) — Nested Subscript Typo on the Right-Hand Side

- **Source statement**: For $i \in \mathbb{N}$ in $J_\infty(1)$, $d^+(v_{i + d^+(v_i)}) = i = d^+(v_{i + d^+(v_{i + d^+(v_{i - 1})})})$.
- **Note**: The proof (`main.tex:234`) sets $\ell = i + d^+(v_{i - 1})$ and proves $d^+(v_\ell) = i$; the theorem display inadvertently duplicates $i + d^+(v_{\dots})$ on the right-hand side. At $i = 2$, $2 + d^+(v_1) = 3$, $2 + d^+(v_3) = 4$, and $d^+(v_4) = 3 \ne 2$.
- **Formalization**: `lemma_3_6_repaired_jacoSeq` and `lemma_3_6_repaired` (`EdgesAndBettina.lean`) prove $d^+(v_{i + d^+(v_i)}) = i = d^+(v_{i + d^+(v_{i - 1})})$.
- **Counterexample**: `Papers.arxiv_1404_1714.erratum_lemma_3_6_literal_counterexample` (`Errata.lean`).

---

### 5. Lemma 4.1 (`main.tex:258-260`, `arXiv:1404.1714v1`) — Omitted $i \ge 2$ Condition

- **Source statement**: In $J_n(a)$, for smallest $k$ such that $k + d^+(v_k) \ge i$, $d_{J_n(a)}(v_1, v_i) = d_{J_n(a)}(v_1, v_k) + 1$.
- **Note**: At $i = 1$, $k = 1$ minimizes $k + d^+(v_k) \ge 1$, while $d_{J_n(a)}(v_1, v_1) = 0 \ne d_{J_n(a)}(v_1, v_1) + 1 = 1$.
- **Formalization**: `lemma_4_1_dist_eq_succ` (`ShortestPaths.lean`) includes `2 ≤ (i.1 : ℕ)` and proves the identity for all $2 \le i \le n$.
- **Counterexample**: `Papers.arxiv_1404_1714.erratum_lemma_4_1_at_one` (`Errata.lean`).

---

### 6. Proposition 4.3 (`main.tex:275-277`, `arXiv:1404.1714v1`) — Unconditional Validity of the Sum Recurrence for $j \ge 2$

- **Source statement**: For vertex $v_j$ ($j \ge 1$) in $J_n(1)$, if and only if $d^+(v_j) \notin \mathbb{F}$, $\psi(v_j) = \sum_{i = l}^{f_t} \psi(v_i)$, where $f_t$ is the largest Fibonacci number less than $j$ and $l$ is the smallest integer such that $(v_l, v_j)$ exists.
- **Note**: At $j = 1$, no incoming arc $(v_l, v_1)$ exists in $J_n(1)$. For every $2 \le j \le n$, when $d^+(v_j) \in \mathbb{F}$ we have $l = c_{1, j} = f_t$, so the sum $\sum_{i = l}^{f_t} \psi(v_i)$ collapses to the single term $\psi(v_{f_t}) = 1 = \psi(v_j)$ and still equals $\psi(v_j)$ (for example, at $j = 4$ in $J_4(1)$, $d^+(v_4) = 3 = F_4 \in \mathbb{F}$, $l = f_t = 3$, and $\psi(v_4) = 1 = \sum_{i = 3}^3 \psi(v_i)$). Thus the sum recurrence holds unconditionally for all $2 \le j \le n$, while $d^+(v_j) \notin \mathbb{F}$ characterizes when the summation interval is non-trivial ($l < f_t$).
- **Formalization**: `psi_eq_sum_Icc` and `numShortestPaths_eq_sum_Icc` (`ShortestPaths.lean`) prove the sum recurrence unconditionally for all $2 \le j \le n$, and `jacoSeq_one_not_mem_range_fib_iff` proves `infOutDegree 1 j ∉ Set.range Nat.fib ↔ l < f_t`.
- **Counterexample**: `Papers.arxiv_1404_1714.erratum_proposition_4_3_converse` (`Errata.lean`).

---

### Note on Proposition 4.4 (`main.tex:282-289`, `arXiv:1404.1714v1`)

Proposition 4.4 is marked `(Conjectured)` in `main.tex:286` and listed as `[Open problem: Prove Proposition 4.4]` in `main.tex:289`. Its statement holds unconditionally for all $k \ge 7$ and is proved in `Papers.arxiv_1404_1714.proposition_4_4_nonRepetitive_iff` (`ShortestPaths.lean`), with concrete witnesses for both truth values ($k = 7$ and $k = 8$) verified in `nonvacuity_prop_4_4_both_branches` (`Errata.lean`).

## Source & Attribution

- **Title**: *Characteristics of Jaco Graphs, $J_\infty(a), a \in \Bbb N$* (typeset in `main.tex` as *Characteristics of the Jaco Graph, $J_\infty(a), a \in \Bbb N$*)
- **Author(s)**: Johan Kok, Paul Fisher, Bettina Wilkens, Mokhwetha Mabula, Vivian Mukungunugwa
- **Copyright**: Copyright © 2014 Johan Kok, Paul Fisher, Bettina Wilkens, Mokhwetha Mabula, Vivian Mukungunugwa (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1404.1714 (`arXiv:1404.1714v1`, submitted 7 April 2014); arXiv math.CO (2014)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axiom Footprint

- **Axioms**: Every declaration in `Papers.arxiv_1404_1714` depends exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No additional axioms or external megatheorems are used.
- **Canonical Mathematical Carriers**:
  - Directed graphs `J_∞(a)` and `J_n(a)` are formalized on `Digraph ℕ+` and `Digraph (Set.Icc (1 : ℕ+) n)` via `Digraph.induce`, with underlying undirected graphs `underlyingJacoGraph a n` defined via `Digraph.toSimpleGraphInclusive` and `Digraph.IsOrientationOf`.
  - Generalized Lucas sequences `U_n(a, -1)` connect to `LinearRecurrence.lucasU (a : ℤ) (-1)` and real characteristic roots via `Real.sqrt`, while `a = 1` Fibonacci representations use `Nat.fib`, `Nat.zeckendorf`, and `List.IsZeckendorfRep`.
  - Shortest-path distances and path counts in `J_n(a)` and `J_n(1)` are defined directly on `SimpleGraph.Walk` and `SimpleGraph.dist`.
- **Conjectured Result Proved Unconditionally**: Proposition 4.4 (`main.tex:282-289`, marked `(Conjectured)` and listed as `[Open problem: Prove Proposition 4.4]`) is proved unconditionally for all $k \ge 7$ in `proposition_4_4_nonRepetitive_iff`. The other two open problems posed at the end of Section 4 (`main.tex:288, 290`, asking whether a closed formula exists for $\epsilon(J_n(1))$ and asking for $\mathrm{Card}\,\mathbb{J}(J_n(a))$ in general) are exploratory research questions rather than theorem statements.
- **Statement Discrepancies**: Six minor boundary or index discrepancies in the source statements are documented with compiling counterexamples on canonical carriers in `## Formalization Notes` and `Papers/arxiv_1404_1714/Errata.lean`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_1404_1714.lean` | Top-level umbrella module exporting the entire formalization |
| `Papers/arxiv_1404_1714/Defs.lean` | Core definitions (`infiniteJacoGraph`, `jacoSeq`, `genLucas`, `lizSeq`, `finiteJacoGraph`, `underlyingJacoGraph`, `jaconianVertices`, `primeJaconianVertex`, `hopeSubgraph`, `distanceRootVertices`, `numShortestPaths`, `psi`) and basic API |
| `Papers/arxiv_1404_1714/InfiniteGraph.lean` | Section 1 structural properties of `J_∞(a)` and `(c_{a, n})` (Lemma 1.1, Corollary 1.2, Lemma 1.3) |
| `Papers/arxiv_1404_1714/LucasZeckendorf.lean` | Section 1 Binet formula, generalized Zeckendorf representation (Lemma 1.4), shift correction `τ(n)`, and Theorem 1.5 |
| `Papers/arxiv_1404_1714/FiniteGraph.lean` | Section 2 finite degree formulas, Properties 1–4, completeness of `ℍ(J_n(a))`, Lemmas 2.1–2.3, and Theorem 2.4 |
| `Papers/arxiv_1404_1714/EdgesAndBettina.lean` | Section 3 edge counts (Proposition 3.1, Theorem 3.2, Corollary 3.3), `a = 1` specializations (Lemma 3.4, Corollary 3.5, Lemma 3.6), and Bettina's Theorem (Theorem 3.7) |
| `Papers/arxiv_1404_1714/ShortestPaths.lean` | Section 4 Liz numbers, Properties 5–6, shortest distances (Lemma 4.1), path counts (Propositions 4.2–4.3), and unconditional proof of Proposition 4.4 |
| `Papers/arxiv_1404_1714/Errata.lean` | Compiling counterexamples for documented statement discrepancies and concrete intended-domain witnesses |

## Source-to-Lean Correspondence (`namespace Papers.arxiv_1404_1714`)

| Source item (`main.tex`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Definition 1.1 (`:55-57`) | `infiniteJacoGraph`, `infiniteJacoGraph_adj_iff` | Infinite directed Jaco graph $J_\infty(a)$ on $\mathbb{N}_+$ |
| Definition 1.2 (`:58-62`) | `jacoSeq`, `jacoSeq_spec` | Companion sequence $(c_{a, n})_{n \ge 0}$ |
| Lemma 1.1(a)–(d) (`:64-70`) | `infOutDegree_add_infInDegree`, `infInDegree_succ_eq_or_add_one`, `infiniteJacoGraph_adj_between`, `infOutDegree_eq_pred_mul_add_jacoSeq` | Exact degree balance, step-by-at-most-1, interval adjacency, and relation to $c_{a, n}$ |
| Corollary 1.2 (`:78-80`) | `infInDegree_eq_sub_jacoSeq`, `infInDegree_succ_eq_sub_jacoSeq_or`, `jacoSeq_succ_eq_or_add_one`, `jacoSeq_mono` | Well-definedness and monotonicity of $(c_{a, n})$ |
| Lemma 1.3 (`:81-83`) | `jacoSeq_mul_add_jacoSeq_sub` | $c_{a,\, a k + c_{a, k} - b} = k$ for $0 \le b < a$ |
| Lucas recurrence & Binet (`:88-92`) | `genLucas`, `genLucas_intCast`, `binetRootR`, `binetRootS`, `genLucas_binet` | Generalized Lucas sequence $U_n(a, -1)$ and closed real root formula |
| Lemma 1.4 (`:95-99`) | `IsGenZeckendorf`, `genZeckendorfSum`, `existsUnique_genZeckendorf`, `genZeckendorfCoeff` | Coefficient bound $0 \le \alpha_i \le a$ stated for $i \ge 2$ (see `## Formalization Notes`) |
| Shift $\tau(n)$ & Theorem 1.5 (`:103-113`) | `tauShiftOfCoeff`, `tauShift`, `jacoSeq_eq_genZeckendorf_shift`, `jacoSeq_eq_sum_add_tauShift` | Generalized Lucassian–Zeckendorf formula for $c_{a, n}$ |
| Definitions 2.1–2.4 (`:131-143`) | `finiteJacoGraph`, `underlyingJacoGraph`, `jaconianVertices`, `primeJaconianVertex`, `hopeSubgraph`, `hopeSubgraph_eq_top` | Finite Jaco graphs $J_n(a)$, Jaconian set, prime Jaconian vertex, and completeness of $\mathbb{H}(J_n(a))$ |
| Properties 1–4 (`:145-148`) | `property_1_degree_mul_prefix`, `property_2_maxDegree_mono`, `property_3_minDegree_le`, `property_4_inDegree_eq_degree_sub` | Prefix full-degree propagation, $\Delta$-monotonicity, $\delta \le a$, and in-degree identity |
| Lemma 2.1 (`:149-151`) | `underlyingJacoGraph_eq_top_of_le_add_one`, `lemma_2_1_complete` | Completeness and $\Delta(J_i(a)) = i - 1$ for $i \le a + 1$ |
| Lemma 2.2 (`:155-157`) | `jacoSeqVertex_mem_jaconianVertices`, `primeJaconianVertex_eq_jacoSeq_or_pred`, `lemma_2_2_repaired` | Smallest tail $v_i$ to $v_n$ lies in $\mathbb{J}(J_n(a))$, with prime Jaconian vertex $v_i$ or $v_{i - 1}$ (see `## Formalization Notes`) |
| Lemma 2.3 (`:161-163`) | `lemma_2_3_degree_diff_le` | $\lvert d(v_i) - d(v_{i - 1}) \rvert \le a$ in $J_n(a)$ ($n \ge 2$) |
| Theorem 2.4 (`:169-171`) | `theorem_2_4_smallest_maxDegree_mul_succ` | Minimality of $k = a(a + 1) + 1$ for $\Delta(J_k(a)) = a(a + 1)$ and $\mathbb{J}(J_k(a)) = \{v_{a + 1}\}$ |
| Proposition 3.1 (`:184-186`) | `proposition_3_1_edgeFinset_card` | $\epsilon(J_m(a)) = m(m - 1)/2$ for $m \le a + 1$ |
| Theorem 3.2 (`:190-199`) | `hopeSubgraph_card_edgeFinset`, `theorem_3_2_repaired`, `theorem_3_2_closed_finite_outDegree`, `theorem_3_2_of_one`, `theorem_3_2_of_one_eq` | Repaired general Hope decomposition, line-198 closed finite-outdegree formula, and exact $a = 1$ case (see `## Formalization Notes`) |
| Corollary 3.3 (`:200-209`) | `corollary_3_3_edgeFinset_succ`, `corollary_3_3_edgeFinset_succ_int` | Recursive edge count from $J_n(a)$ to $J_{n + 1}(a)$ |
| Lemma 3.4 & Corollary 3.5 (`:217-229`) | `lemma_3_4`, `corollary_3_5`, `corollary_3_5_jacoSeq` | Specialization of Section 1 recurrences to $a = 1$ |
| Lemma 3.6 (`:230-232`) | `lemma_3_6_repaired_jacoSeq`, `lemma_3_6_repaired` | $d^+(v_{i + d^+(v_i)}) = i = d^+(v_{i + d^+(v_{i - 1})})$ (see `## Formalization Notes`) |
| Theorem 3.7 (`:236-241`) | `bettina_theorem_jacoSeq`, `bettina_theorem`, `jacoSeq_one_fib` | Bettina's Theorem expressing $d^+(v_n)$ in $J_\infty(1)$ via Zeckendorf representations |
| Definitions 4.1–4.2 & Properties 5–6 (`:248-256`) | `lizSeq`, `distanceRootVertices`, `property_5_distanceRootVertices`, `property_6_lizSeq_one_eq_fib` | Liz numbers $B_i$, distance-root set $\mathbb{D}(J_n(a))$, and $a = 1$ Fibonacci identity |
| Lemma 4.1 (`:258-260`) | `dist_v1_eq_of_lizSeq_lt_le`, `lemma_4_1_dist_eq_succ` | Shortest-path step $d(v_1, v_i) = d(v_1, v_k) + 1$ for $2 \le i \le n$ (see `## Formalization Notes`) |
| Definition 4.3 & Proposition 4.2 (`:264-269`) | `numShortestPaths`, `psi`, `proposition_4_2_unique_shortest_path_iff` | Uniqueness of shortest path from $v_1$ to $v_j$ iff $d^+(v_j) \in \mathbb{F}$ |
| Proposition 4.3 (`:275-277`) | `psi_eq_sum_Icc`, `numShortestPaths_eq_sum_Icc`, `jacoSeq_one_not_mem_range_fib_iff` | Unconditional recurrence $\psi(v_j) = \sum_{i = l}^{f_t} \psi(v_i)$ for $2 \le j \le n$, with $l < f_t \iff d^+(v_j) \notin \mathbb{F}$ (see `## Formalization Notes`) |
| Proposition 4.4 (`:282-284`) | `proposition_4_4_nonRepetitive_iff` | Conjectured in source; proved unconditionally for all $k \ge 7$ |
