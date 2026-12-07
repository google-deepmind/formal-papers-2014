# Formalization of `arXiv:1406.6168`: *Total Irregularity and $f_t$-Irregularity of Linear Jaco Graphs*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) of Johan Kok's paper *Total Irregularity and
$f_t$-Irregularity of Linear Jaco Graphs* (`arXiv:1406.6168`), with zero megatheorems and zero
unproven or conditional assumptions. All paper declarations live inside
`namespace Papers.arxiv_1406_6168`.

## Formalization Notes

The notes below record five statement or manual-calculation discrepancies identified in the staged
LaTeX source of Johan Kok, *Total Irregularity and $f_t$-Irregularity of Linear Jaco Graphs*,
`arXiv:1406.6168` (`main.tex`, submitted `2014-06-24`, staged revision updated `2016-01-12` citing
Kok, Susanth, and Kalayathankal 2015 `[6]`). Each item is accompanied by a compiling Lean 4
counterexample on the paper's underlying Jaco graphs `Papers.arxiv_1406_6168.jacoGraph` and a
proof of the sharp amended statement.

---

### 1. Manual Calculation Entries in Table 1 ($i = 12$) and Table 2 ($i = 8$)

1. **Source location**: `main.tex`, line 85 (Section 2, Table 1, row $i = 12$) and line 130
   (Section 3, Table 2, row $i = 8$), `arXiv:1406.6168` (staged revision updated `2016-01-12`).
2. **Note**:
   - In Table 1, row $i = 12$ correctly records the degree sequence
     $\mathbb{D}(J^*_{12}(x)) = (1, 2, 3, 4, 5, 6, 7, 7, 6, 6, 5, 4)$. Because the sum of degrees in
     any finite simple graph is even, $\mathrm{irr}_t(G) = \sum_{1 \le a < b \le n} \lvert d(v_a) - d(v_b)\rvert$
     is always even; summing over all $\binom{12}{2} = 66$ pairs gives
     $\mathrm{irr}_t(J^*_{12}(x)) = 148$, whereas Table 1 lists `149`.
   - In Table 2, row $i = 8$ correctly records the Fibonacci weight sequence
     $\mathbb{F}(J^*_8(x)) = (1, 1, 2, 3, 5, 3, 3, 2)$; summing pairwise absolute differences over
     all $\binom{8}{2} = 28$ pairs gives $\mathrm{firr}_t(J^*_8(x)) = 42$, whereas Table 2 lists
     `54`. All remaining rows of Tables 1 and 2 ($1 \le i \le 12$) match the exact values.
3. **Compiling Lean counterexamples**:
   - `Papers.arxiv_1406_6168.totalIrregularity_jacoGraph_twelve` and
     `Papers.arxiv_1406_6168.totalIrregularity_jacoGraph_twelve_ne` in
     [Recursion.lean](Papers/arxiv_1406_6168/Recursion.lean) prove `totalIrregularity (jacoGraph 12) = 148` and
     `totalIrregularity (jacoGraph 12) ≠ 149`.
   - `Papers.arxiv_1406_6168.fibTotalIrregularity_jacoGraph_eight` and
     `Papers.arxiv_1406_6168.fibTotalIrregularity_jacoGraph_eight_ne` in
     [Recursion.lean](Papers/arxiv_1406_6168/Recursion.lean) prove `fibTotalIrregularity (jacoGraph 8) = 42` and
     `fibTotalIrregularity (jacoGraph 8) ≠ 54`.
4. **Sharp repaired evaluations**:
   - `Papers.arxiv_1406_6168.map_totalIrregularity_jacoGraph_twelve` and
     `Papers.arxiv_1406_6168.map_fibTotalIrregularity_jacoGraph_twelve` in
     [Recursion.lean](Papers/arxiv_1406_6168/Recursion.lean) certify all twelve rows of Tables 1 and 2.

---

### 2. Summand and Pair-Count Domain in Theorem 2.1

1. **Source location**: `main.tex`, lines 90–95 (Section 2, compiled Theorem 2.1; referred to in
   Section 4, line 268 as "Theorem 1.1"), `arXiv:1406.6168` (staged revision updated `2016-01-12`).
2. **Note**:
   Theorem 2.1 states
   $$\mathrm{irr}_t(J^*_{n+1}(x)) = \mathrm{irr}_t(J^*_n(x)) + \sum_{i=1}^{\ell_1} i - \sum_{i=1}^{\ell_2} i + \sum_{i=1}^{n} \lvert (n - k) - d^*(v_i)\rvert,$$
   describing $\ell_1$ (resp. $\ell_2$) in prose as "the number of vertices $v_i$ with
   $d(v_i) \le d(v_{k+j})$ [resp. $d(v_i) > d(v_{k+j})$], $j \in \{1, 2, \dots, n - k\}$".
   As derived in the proof (lines 98–100), each cross pair $(v_i, v_{k+j})$ with $1 \le i \le k$ and
   $1 \le j \le n - k$ changes its pairwise difference $\lvert d(v_{k+j}) - d(v_i)\rvert$ by $+1$
   when $d(v_i) \le d(v_{k+j})$ and by $-1$ when $d(v_i) > d(v_{k+j})$, whereas pairs inside
   $\{v_1, \dots, v_k\}$ or inside $\{v_{k+1}, \dots, v_n\}$ preserve their absolute degree
   differences. Each counted pair therefore contributes $\pm 1$ rather than $i$; summing $i$ yields
   triangular numbers $\frac{\ell_1(\ell_1 + 1)}{2} - \frac{\ell_2(\ell_2 + 1)}{2}$. At $n = 4$,
   $k = \Delta(J^*_4(x)) = 2$, $\ell_1 = 3$, $\ell_2 = 1$, and
   $\sum_{i=1}^4 \lvert 2 - d^*(v_i)\rvert = 2$, so $\mathrm{irr}_t(J^*_5(x)) = 8$, whereas the
   printed triangular sum gives $4 + 6 - 1 + 2 = 11 \neq 8$.
3. **Compiling Lean counterexample**:
   `Papers.arxiv_1406_6168.totalIrregularity_jacoGraph_five_ne_triangular` in
   [Recursion.lean](Papers/arxiv_1406_6168/Recursion.lean) provides a counterexample to the literal triangular-sum formula
   at $n = 4$.
4. **Sharp amended theorem**:
   `Papers.arxiv_1406_6168.totalIrregularity_jacoGraph_succ` in [Recursion.lean](Papers/arxiv_1406_6168/Recursion.lean)
   proves for all $n \in \mathbb{N}$:
   $$\mathrm{irr}_t(J^*_{n+1}(x)) = \mathrm{irr}_t(J^*_n(x)) + \ell_1 - \ell_2 + \sum_{i=1}^{n} \lvert (n - k) - d^*(v_i)\rvert,$$
   with $\ell_1 = \mathrm{jacoSplitLeCount}(n)$ and $\ell_2 = \mathrm{jacoSplitGtCount}(n)$ counting
   the cross pairs $(v_i, v_j)$ with $1 \le i \le k < j \le n$.

---

### 3. Inner Summation Upper Limit in Theorem 3.2 and Corollary 3.3

1. **Source location**: `main.tex`, lines 158–168 (Section 3.1, Lumin's 2nd Theorem, compiled
   Theorem 3.2) and lines 233–242 (Section 3.1, compiled Corollary 3.3), `arXiv:1406.6168` (staged
   revision updated `2016-01-12`).
2. **Note**:
   In the proof of Theorem 3.2 (line 170), the vertices of $J^*_n(x) \cup J^*_m(x)$ are indexed
   $v_1, \dots, v_n$ in $J^*_n(x)$ and $v_{n+1}, \dots, v_{n+m}$ in $J^*_m(x)$, and line 212
   identifies the unconverted remainder terms as $(n + \ell) + 1 \le j \le n + m$ (corresponding to
   the last $m - \ell$ vertices of $J^*_m(x)$). In the displayed $n > m$ clauses of Theorem 3.2
   (line 163) and Corollary 3.3 (line 238), however, the upper limit of the inner sum is printed as
   $m$ instead of $n + m$: $\sum_{i=\ell+1}^n \sum_{j=n+(\ell+1)}^m \dots$. Because
   $n + \ell + 1 > m$ whenever $n > m$, the literal inner range is empty, reducing the bound to
   $2(\mathrm{irr}_t(J^*_n(x)) + \mathrm{irr}_t(J^*_m(x)))$ (and analogously for $\mathrm{firr}_t$).
   For $(n, m) = (5, 2)$ ($\ell = 1$), $\mathrm{irr}_t(J^*_5(x) \sqcup J^*_2(x)) = 18 > 16 = 2(8 + 0)$;
   for $(n, m) = (6, 4)$ ($\ell = 2$), $\mathrm{firr}_t(J^*_6(x) \sqcup J^*_4(x)) = 21 > 18 = 2(9 + 0)$.
3. **Compiling Lean counterexamples**:
   - `Papers.arxiv_1406_6168.not_totalIrregularity_jacoGraph_five_two_sum_le_two_mul` in
     [EdgeJoint.lean](Papers/arxiv_1406_6168/EdgeJoint.lean) disproves the empty-remainder bound for $\mathrm{irr}_t$ at
     $(n, m) = (5, 2)$.
   - `Papers.arxiv_1406_6168.not_fibTotalIrregularity_jacoGraph_six_four_sum_le_two_mul` in
     [EdgeJoint.lean](Papers/arxiv_1406_6168/EdgeJoint.lean) disproves the empty-remainder bound for $\mathrm{firr}_t$ at
     $(n, m) = (6, 4)$.
4. **Sharp amended theorems**:
   - `Papers.arxiv_1406_6168.totalIrregularity_jacoGraph_sum_le` and
     `Papers.arxiv_1406_6168.totalIrregularity_jacoGraph_sum_self` in
     [EdgeJoint.lean](Papers/arxiv_1406_6168/EdgeJoint.lean) prove Theorem 3.2 with the remainder sum taken over
     $v_i \in V(J^*_n(x))$ ($i > \ell$) and $u_j \in V(J^*_m(x))$ ($j > \ell$) for all $m \le n$.
   - `Papers.arxiv_1406_6168.fibTotalIrregularity_jacoGraph_sum_le` and
     `Papers.arxiv_1406_6168.fibTotalIrregularity_jacoGraph_sum_self` in
     [EdgeJoint.lean](Papers/arxiv_1406_6168/EdgeJoint.lean) prove Corollary 3.3 for all $m \le n$.

---

### 4. Order-$1$ Boundary Case ($n = 1$ or $m = 1$) in Lemma 3.4

1. **Source location**: `main.tex`, lines 249–254 (Section 3.1, compiled Lemma 3.4),
   `arXiv:1406.6168` (staged revision updated `2016-01-12`).
2. **Note**:
   Lemma 3.4 states $\mathrm{firr}_t(J^*_n(x) \cup J^*_m(x)) = \mathrm{firr}_t(J^*_n(x) \rightsquigarrow_{v_1 u_1} J^*_m(x))$
   without restricting $n, m \ge 2$, and its proof (line 253) uses $d(v_1) = 1$ and $d(u_1) = 1$.
   Throughout the paper (Definition 2.2, Table 1 row 1, Table 2 row 1), $n = 1 \in \mathbb{N}$ is
   part of the family, and in $J^*_1(x)$ the unique vertex $v_1$ has degree $0$ ($f_0 = 0$) rather
   than $1$ ($f_1 = 1$). At $(n, m) = (1, 2)$, $J^*_1(x) \sqcup J^*_2(x)$ has Fibonacci weights
   $(0, 1, 1)$ and $\mathrm{firr}_t = 2$, whereas $J^*_1(x) \rightsquigarrow_{v_1 u_1} J^*_2(x) \cong P_3$
   has Fibonacci weights $(1, 1, 1)$ and $\mathrm{firr}_t = 0$.
3. **Compiling Lean counterexample**:
   `Papers.arxiv_1406_6168.fibTotalIrregularity_jacoGraph_one_two_edgeJoint_ne` in
   [EdgeJoint.lean](Papers/arxiv_1406_6168/EdgeJoint.lean) proves
   `fibTotalIrregularity (jacoGraph 1 ⊕g jacoGraph 2) ≠ fibTotalIrregularity (edgeJoint (jacoGraph 1) (jacoGraph 2) 0 0)`.
4. **Sharp amended theorems**:
   `Papers.arxiv_1406_6168.fibTotalIrregularity_jacoGraph_edgeJoint_first_eq` in
   [EdgeJoint.lean](Papers/arxiv_1406_6168/EdgeJoint.lean) proves equality for all $n \ge 2$ and $m \ge 2$, and
   `Papers.arxiv_1406_6168.fibTotalIrregularity_jacoGraph_edgeJoint_first_eq_iff` proves that for
   $n, m \ge 1$, equality holds if and only if $(n = 1 \land m = 1) \lor (n \ge 2 \land m \ge 2)$.

---

### 5. Weight Increment Expression and $m = 1$ Case in Theorem 3.5

1. **Source location**: `main.tex`, lines 255–265 (Section 3.1, compiled Theorem 3.5),
   `arXiv:1406.6168` (staged revision updated `2016-01-12`).
2. **Note**:
   - For $G' = J^*_n(x) \rightsquigarrow_{v_i u_1} J^*_m(x)$ ($n \ge 3$, $m \ge 1$, $i \neq 1$),
     Theorem 3.5 writes the change from $\mathrm{firr}_t(J^*_n(x) \cup J^*_m(x))$ as
     $$+\sum_{v_j \in V_1} \lvert f_{d(v_i)} - f_{d(v_j)}\rvert - \sum_{v_j \in V_2} \lvert f_{d(v_i)} - f_{d(v_j)}\rvert + \sum_{u_k \in V_3} \lvert f_{d(v_i)} - f_{d(u_k)}\rvert - \sum_{u_k \in V_4} \lvert f_{d(v_i)} - f_{d(u_k)}\rvert.$$
     However, increasing $d(v_i)$ to $d(v_i) + 1$ shifts the Fibonacci weight of $v_i$ by
     $f_{d(v_i) + 1} - f_{d(v_i)}$ rather than $\lvert f_{d(v_i)} - f_{d(v_j)}\rvert$, and $v_i \in V_1$
     does not form a pair with itself (leaving $a - 1$ vertices in $V_1 \setminus \{v_i\}$). Even
     for $m \ge 2$, at $n = 3$, $m = 2$, and $i = 2$ ($d(v_2) = 2$), every vertex in $J^*_3(x)$ and
     $J^*_2(x)$ initially has Fibonacci weight $1$, so the printed RHS evaluates to $0$; yet in $G'$
     vertex $v_2$ has degree $3$ ($f_3 = 2$) and the other four vertices have weight $1$, giving
     $\mathrm{firr}_t(G') = 4 \neq 0$.
   - In addition, when $m = 1$ (explicitly permitted by $m \ge 1$ on line 256), $u_1$ has degree $0$
     ($f_0 = 0$) in $J^*_1(x)$ and degree $1$ ($f_1 = 1$) in $G'$, reducing the cross differences
     with all $n$ vertices of $J^*_n(x)$ ($n \ge 2$) by $n$; for $n = 3$, $m = 1$, $i = 3$,
     $\mathrm{firr}_t(G') = 0 \neq 3 = \mathrm{firr}_t(J^*_3(x) \sqcup J^*_1(x))$.
3. **Compiling Lean counterexamples**:
   - `Papers.arxiv_1406_6168.fibTotalIrregularity_jacoGraph_three_two_edgeJoint_ne_printed` in
     [EdgeJoint.lean](Papers/arxiv_1406_6168/EdgeJoint.lean) disproves the printed RHS at $n = 3, m = 2, v_2$.
   - `Papers.arxiv_1406_6168.fibTotalIrregularity_jacoGraph_three_one_edgeJoint_ne` in
     [EdgeJoint.lean](Papers/arxiv_1406_6168/EdgeJoint.lean) disproves $m = 1$ invariance at $n = 3, m = 1, v_3$.
4. **Sharp amended theorems**:
   - `Papers.arxiv_1406_6168.fibTotalIrregularity_jacoGraph_edgeJoint_of_two_le` in
     [EdgeJoint.lean](Papers/arxiv_1406_6168/EdgeJoint.lean) proves for all $m \ge 2$ and every vertex $v_i \in V(J^*_n(x))$:
     $$\mathrm{firr}_t(G') = \mathrm{firr}_t(J^*_n(x)) + \mathrm{firr}_t(J^*_m(x)) + \sum_{j=1}^n \sum_{k=1}^m \lvert f_{d(v_j)} - f_{d(u_k)}\rvert + \bigl((a - 1) - b + a^* - b^*\bigr)(f_{d(v_i) + 1} - f_{d(v_i)}).$$
   - `Papers.arxiv_1406_6168.fibTotalIrregularity_jacoGraph_edgeJoint` in
     [EdgeJoint.lean](Papers/arxiv_1406_6168/EdgeJoint.lean) proves the unified formula valid for all $n \ge 2$ and all
      $m \ge 1$, subtracting the additional term $n$ when $m = 1$.

---

### 6. Notational and Index Clarifications

1. **Source location**: `main.tex`, lines 50–56, 88, 109, 145, and 270, `arXiv:1406.6168` (staged
   revision updated `2016-01-12`).
2. **Note**:
   - Throughout the source paper, $\mathbb{N} = \{1, 2, 3, \dots\}$; the formalization uses `ℕ+`
     for $J_\infty(x)$ and `Fin n` with the 1-based embedding `u ↦ (u : ℕ) + 1` for $J_n(x)$ and
     $J^*_n(x)$. In Definition 2.1 (`main.tex`, lines 51–53), the unifying linear arc rule
     $2i - d^-(v_i) \ge j$ does not depend on the label $x$, so `jacoInfDigraph`, `jacoDigraph`,
     and `jacoGraph` omit the unused parameter $x$.
   - On line 88, the inline prose equation $d^-(v_i) = n - d^+(v_i)$ is a typographical slip for
     $d^-(v_i) = i - d^+(v_i)$ (matching the column header $d^+(v_i) = i - d^-(v_i)$ of Table 1 and
     proved as `Papers.arxiv_1406_6168.jacoInDegree_add_jacoOutDegree`).
   - In Theorem 3.1 (line 145), the outer summation index in
     $\sum_{j=k+1}^{n-1}\sum_{j=i+1}^{n}$ is a typographical slip for $i = k+1, \dots, n-1$, and
     the concluding display on line 154 writes $k$ where the theorem statement (lines 144–147)
     distinguishes $\ell_{(1,i)} - \ell_{(2,i)}$; the repaired theorem statement itself holds for
     all $n \in \mathbb{N}$ in `Papers.arxiv_1406_6168.fibTotalIrregularity_jacoGraph_succ`.
   - In Sections 3 and 4 (`main.tex`, lines 109 and 270), non-regularity of $P_n$ requires $n \ge 3$
     (`Papers.arxiv_1406_6168.not_isRegular_pathGraph` and
     `Papers.arxiv_1406_6168.connected_nonregular_isFibRegular_iff_iso_pathGraph`), and
     $\mathrm{firr}_t^\pm(P_n) = 4(n - 2)$ requires $n \ge 2$
     (`Papers.arxiv_1406_6168.signedFibTotalIrregularity_pathGraph`).

## Source & Attribution

- **Title**: *Total Irregularity and $f_t$-Irregularity of Linear Jaco Graphs*
- **Author**: Johan Kok
- **Source**: https://arxiv.org/abs/1406.6168 (`arXiv:1406.6168v3`; submitted `2014-06-24`,
  formalized from the staged LaTeX source `main.tex` updated `2016-01-12` citing Kok, Susanth, and
  Kalayathankal 2015 `[6]`)
- **Copyright**: Copyright © 2014–2016 Johan Kok. Retained source open-access notice (`main.tex`,
  line 272): *"Open access: This paper is distributed under the terms of the Creative Commons
  Attribution License which permits any use, distribution and reproduction in any medium, provided
  the original author(s) and the source are credited."*
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is licensed "as-is" and provided without warranties
  of any kind, as set forth in Section 5 of CC BY 4.0.
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_1406_6168/` and
  `README.md` are an AI-generated formalization and mathematical adaptation of the source preprint
  (including formal counterexamples and repaired statements for source discrepancies documented in
  `## Formalization Notes`).
- **Non-Endorsement**: Nothing in this formalization constitutes or implies endorsement by Johan
  Kok.

## Mathematical Scope & Axiom Status

- **Axioms**: Every declaration in `Papers.arxiv_1406_6168` depends solely on standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`), with zero megatheorems and zero unproven or
  conditional assumptions.
- **Coverage**: All sections of the compiled LaTeX source (`Sections 1–4`, lines 30–282 of
  `main.tex`) are formalized on canonical `SimpleGraph` and `Digraph` carriers:
  - **Section 1**: Total irregularity $\mathrm{irr}_t(G) = \frac{1}{2}\sum_{u,v \in V(G)} \lvert d(u) - d(v)\rvert$,
    its upper-triangular `Fin n` formulations, vanishing on 1-vertex and regular graphs, and
    evenness of the count of odd-degree vertices.
  - **Section 2**: Infinite Jaco digraph $J_\infty(x)$ on $\mathbb{N}^+$ (Definition 2.1, where the
    order-$1$ / identity-root rule $(v_i, v_j) \in A \iff 2i - d^-(v_i) \ge j$ for $i < j$ is
    characterized directly via `Digraph.inNeighborSet` and proved unique), finite Jaco digraphs
    $J_n(x)$ and underlying simple graphs $J^*_n(x)$ on `Fin n` (Definition 2.2), closed-form
    degrees and Fisher/Bettina small-vs-large split, prime Jaconian vertex and maximum degree
    $k = \Delta(J^*_n(x)) = n - d^-(v_{n+1})$, connectivity of $J^*_n(x)$, Table 1 evaluations for
    $1 \le n \le 12$, and the repaired recursive formula for $\mathrm{irr}_t(J^*_{n+1}(x))$
    (Theorem 2.1).
  - **Section 3 & Section 3.1**: Fibonacci vertex weights $f_{d(v)}$, total Fibonaccian irregularity
    $\mathrm{firr}_t(G)$, $f$-regularity, the bidirectional theorem that finite connected
    non-regular $f$-regular graphs are up to isomorphism precisely the path graphs $P_n$ ($n \ge 3$),
    closed formulas for stars $S_{1,n}$ and complete bipartite graphs $K_{n,m}$, Table 2 evaluations
    for $1 \le n \le 12$, Lumin's Theorem (Theorem 3.1), Abdo–Dimitrov disjoint-union
    superadditivity, Lumin's 2nd Theorem (Theorem 3.2) and Corollary 3.3, edge-joints
    $G \rightsquigarrow_{vu} H$ (Definition 3.1), and amended Lemma 3.4 and Theorem 3.5.
  - **Section 4**: Signed $\pm$-Fibonacci weights $f^\pm_i$ and irregularity
    $\mathrm{firr}_t^\pm(G)$, vanishing on regular graphs and cycles $C_n$, and the exact path
    formula $\mathrm{firr}_t^\pm(P_n) = 4(n - 2)$ for $n \ge 2$.

## Source-to-Lean Correspondence

| Source Item | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Abstract & Section 1 (`main.tex:41`, `46-48`): total irregularity $\mathrm{irr}_t(G)$ and parity of odd-degree vertices | `Irregularity.lean` | `Papers.arxiv_1406_6168.totalWeightIrregularity`, `Papers.arxiv_1406_6168.totalIrregularity`, `Papers.arxiv_1406_6168.totalIrregularity_fin_eq`, `Papers.arxiv_1406_6168.totalIrregularity_fin_Ico_eq`, `Papers.arxiv_1406_6168.totalIrregularity_of_subsingleton`, `Papers.arxiv_1406_6168.totalIrregularity_eq_zero_iff_isRegular`, `Papers.arxiv_1406_6168.even_card_odd_degree` |
| Section 2, Definition 2.1 (`main.tex:50-53`): infinite linear Jaco root digraph $J_\infty(x)$ and uniqueness | `JacoGraph.lean` | `Papers.arxiv_1406_6168.jacoInfDigraph`, `Papers.arxiv_1406_6168.jacoInfDigraph_adj_iff_inNeighborSet`, `Papers.arxiv_1406_6168.existsUnique_jacoInfDigraph`, `Papers.arxiv_1406_6168.lt_of_jacoInfDigraph_adj`, `Papers.arxiv_1406_6168.jacoInfDigraph_adj_of_lt_of_lt`, `Papers.arxiv_1406_6168.ncard_inNeighborSet_add_outNeighborSet_jacoInfDigraph` |
| Section 2, Definition 2.2 (`main.tex:54-56`, `88`): finite Jaco digraphs $J_n(x)$, underlying graphs $J^*_n(x)$, degree formulas, and $\Delta(J^*_n(x))$ | `JacoGraph.lean` | `Papers.arxiv_1406_6168.jacoDigraph`, `Papers.arxiv_1406_6168.jacoGraph`, `Papers.arxiv_1406_6168.isOrientationOf_jacoGraph`, `Papers.arxiv_1406_6168.degree_jacoGraph`, `Papers.arxiv_1406_6168.degree_jacoGraph_eq_of_jacoReach_le`, `Papers.arxiv_1406_6168.degree_jacoGraph_eq_of_lt_jacoReach`, `Papers.arxiv_1406_6168.maxDegree_jacoGraph`, `Papers.arxiv_1406_6168.connected_jacoGraph` |
| Section 2, Table 1 (`main.tex:58-87`): certified degrees and $\mathrm{irr}_t(J^*_n(x))$ for $1 \le n \le 12$ | `JacoGraph.lean`, `Recursion.lean` | `Papers.arxiv_1406_6168.map_jacoInDegree_and_jacoOutDegree_twelve`, `Papers.arxiv_1406_6168.map_degree_jacoGraph_twelve`, `Papers.arxiv_1406_6168.map_totalIrregularity_jacoGraph_twelve`, `Papers.arxiv_1406_6168.totalIrregularity_jacoGraph_twelve`, `Papers.arxiv_1406_6168.totalIrregularity_jacoGraph_twelve_ne` |
| Section 2, Theorem 2.1 (`main.tex:90-105`): step recursion for $\mathrm{irr}_t(J^*_{n+1}(x))$ (repaired, with counterexample at $n = 4$) | `Recursion.lean` | `Papers.arxiv_1406_6168.jacoSplitLeCount`, `Papers.arxiv_1406_6168.jacoSplitGtCount`, `Papers.arxiv_1406_6168.totalIrregularity_jacoGraph_succ`, `Papers.arxiv_1406_6168.totalIrregularity_jacoGraph_five_ne_triangular` |
| Section 3 (`main.tex:107-109`): Fibonacci weight $f_{d(v)}$, $\mathrm{firr}_t(G)$, $f$-regularity path classification, $S_{1,n}$, and $K_{n,m}$ | `Irregularity.lean` | `Papers.arxiv_1406_6168.fibWeight`, `Papers.arxiv_1406_6168.fibTotalIrregularity`, `Papers.arxiv_1406_6168.IsFibRegular`, `Papers.arxiv_1406_6168.connected_nonregular_isFibRegular_iff_iso_pathGraph`, `Papers.arxiv_1406_6168.fibTotalIrregularity_starGraph`, `Papers.arxiv_1406_6168.fibTotalIrregularity_completeBipartiteGraph` |
| Section 3, Table 2 (`main.tex:111-140`): certified Fibonacci weights and $\mathrm{firr}_t(J^*_n(x))$ for $1 \le n \le 12$ | `Recursion.lean` | `Papers.arxiv_1406_6168.map_fibWeight_jacoGraph_twelve`, `Papers.arxiv_1406_6168.map_fibTotalIrregularity_jacoGraph_twelve`, `Papers.arxiv_1406_6168.fibTotalIrregularity_jacoGraph_eight`, `Papers.arxiv_1406_6168.fibTotalIrregularity_jacoGraph_eight_ne` |
| Section 3, Theorem 3.1 / Lumin's Theorem (`main.tex:142-155`): step recursion for $\mathrm{firr}_t(J^*_{n+1}(x))$ | `Recursion.lean` | `Papers.arxiv_1406_6168.luminGtCount`, `Papers.arxiv_1406_6168.luminLeCount`, `Papers.arxiv_1406_6168.fibTotalIrregularity_jacoGraph_succ` |
| Section 3.1 (`main.tex:157`): Abdo–Dimitrov disjoint-union superadditivity | `Irregularity.lean` | `Papers.arxiv_1406_6168.totalIrregularity_sum`, `Papers.arxiv_1406_6168.add_totalIrregularity_le_sum` |
| Section 3.1, Theorem 3.2 / Lumin's 2nd Theorem (`main.tex:158-232`): $\mathrm{irr}_t(J^*_n(x) \cup J^*_m(x))$ (repaired, with counterexample at $(5, 2)$) | `EdgeJoint.lean` | `Papers.arxiv_1406_6168.totalIrregularity_jacoGraph_sum_le`, `Papers.arxiv_1406_6168.totalIrregularity_jacoGraph_sum_self`, `Papers.arxiv_1406_6168.not_totalIrregularity_jacoGraph_five_two_sum_le_two_mul` |
| Section 3.1, Corollary 3.3 (`main.tex:233-245`): $\mathrm{firr}_t(J^*_n(x) \cup J^*_m(x))$ (repaired, with counterexample at $(6, 4)$) | `EdgeJoint.lean` | `Papers.arxiv_1406_6168.fibTotalIrregularity_jacoGraph_sum_le`, `Papers.arxiv_1406_6168.fibTotalIrregularity_jacoGraph_sum_self`, `Papers.arxiv_1406_6168.not_fibTotalIrregularity_jacoGraph_six_four_sum_le_two_mul` |
| Section 3.1, Definition 3.1 (`main.tex:246-248`): edge-joint operation $G \rightsquigarrow_{vu} H$ | `EdgeJoint.lean` | `Papers.arxiv_1406_6168.edgeJoint`, `Papers.arxiv_1406_6168.edgeJoint_adj`, `Papers.arxiv_1406_6168.edgeJointSymmIso`, `Papers.arxiv_1406_6168.connected_edgeJoint`, `Papers.arxiv_1406_6168.connected_jacoGraph_edgeJoint` |
| Section 3.1, Lemma 3.4 (`main.tex:249-254`): $\mathrm{firr}_t$ invariance under edge-joint at $v_1, u_1$ (guarded for $n, m \ge 2$, exact iff, and $(1, 2)$ counterexample) | `EdgeJoint.lean` | `Papers.arxiv_1406_6168.fibTotalIrregularity_jacoGraph_edgeJoint_first_eq`, `Papers.arxiv_1406_6168.fibTotalIrregularity_jacoGraph_edgeJoint_first_eq_iff`, `Papers.arxiv_1406_6168.fibTotalIrregularity_jacoGraph_one_two_edgeJoint_ne` |
| Section 3.1, Theorem 3.5 (`main.tex:255-265`): $\mathrm{firr}_t$ under general edge-joint at $v_i, u_1$ (repaired for $m \ge 2$ and $m \ge 1$, with $(3, 2)$ and $(3, 1)$ counterexamples) | `EdgeJoint.lean` | `Papers.arxiv_1406_6168.fibTotalIrregularity_jacoGraph_edgeJoint_of_two_le`, `Papers.arxiv_1406_6168.fibTotalIrregularity_jacoGraph_edgeJoint`, `Papers.arxiv_1406_6168.fibTotalIrregularity_jacoGraph_three_two_edgeJoint_ne_printed`, `Papers.arxiv_1406_6168.fibTotalIrregularity_jacoGraph_three_one_edgeJoint_ne` |
| Section 4 (`main.tex:266-272`): signed $\pm$-Fibonacci weights $f_i^\pm$, $\mathrm{firr}_t^\pm(C_n) = 0$, and $\mathrm{firr}_t^\pm(P_n) = 4(n - 2)$ ($n \ge 2$) | `Irregularity.lean` | `Papers.arxiv_1406_6168.signedFibWeight`, `Papers.arxiv_1406_6168.signedFibTotalIrregularity`, `Papers.arxiv_1406_6168.signedFibTotalIrregularity_eq_zero_of_isRegular`, `Papers.arxiv_1406_6168.cycleGraph_irregularities_eq_zero`, `Papers.arxiv_1406_6168.signedFibTotalIrregularity_pathGraph` |

## Module Structure

- [Irregularity.lean](Papers/arxiv_1406_6168/Irregularity.lean) (`Papers.arxiv_1406_6168.Irregularity`):
  General `Papers.arxiv_1406_6168.totalWeightIrregularity`, `totalIrregularity`, `fibWeight`,
  `fibTotalIrregularity`, `IsFibRegular`, path isomorphism classification
  `connected_nonregular_isFibRegular_iff_iso_pathGraph`, star and complete bipartite formulas, and
  Section 4 `signedFibTotalIrregularity`.
- [JacoGraph.lean](Papers/arxiv_1406_6168/JacoGraph.lean) (`Papers.arxiv_1406_6168.JacoGraph`):
  Computable recursive sequence `jacoInDegree` / `jacoReach` / `jacoOutDegree`, infinite Jaco
  digraph `jacoInfDigraph` with uniqueness `existsUnique_jacoInfDigraph`, finite `jacoDigraph` and
  `jacoGraph`, closed-form vertex degrees, maximum degree and prime Jaconian vertex, step
  $n \to n + 1$ degree transitions, and connectivity.
- [Recursion.lean](Papers/arxiv_1406_6168/Recursion.lean) (`Papers.arxiv_1406_6168.Recursion`):
  Certified Table 1 and Table 2 values for $1 \le n \le 12$ (plus disproofs of the manual entries at
  $n = 12$ and $n = 8$), amended Theorem 2.1 (`totalIrregularity_jacoGraph_succ`) with
  triangular-sum disproof at $n = 4$, and Lumin's Theorem 3.1
  (`fibTotalIrregularity_jacoGraph_succ`).
- [EdgeJoint.lean](Papers/arxiv_1406_6168/EdgeJoint.lean) (`Papers.arxiv_1406_6168.EdgeJoint`):
  Prefix-matching disjoint-union bound, repaired Lumin's 2nd Theorem 3.2 and Corollary 3.3 (with
  disproofs of the empty-remainder upper bound), `edgeJoint` (Definition 3.1), repaired Lemma 3.4
  and its exact iff characterization, and amended Theorem 3.5 for both $m \ge 2$ and general
  $m \ge 1$.
