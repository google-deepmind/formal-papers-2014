# A Note on the Number of Edges of the Jaco Graph, $J_n(1), n \in \mathbb{N}$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Johan Kok and Vivian Mukungunugwa, *"A note on the number of edges of the
Jaco Graph, $J_n(1), n \in \mathbb{N}$"*, `arXiv:1409.0656v1`.

## Formalization Notes

The notes below record mathematical statement discrepancies and omitted algorithmic details
encountered while formalizing Johan Kok and Vivian Mukungunugwa, *"A note on the number of edges of
the Jaco Graph, $J_n(1), n \in \mathbb{N}$"*, `arXiv:1409.0656v1` (`main.tex`).

### 1. Subsection 2.1, "The adapted Fisher Algorithm" (`main.tex` lines 60–66, `arXiv:1409.0656v1`)

- **Source location**: Subsection 2.1, Steps 0–6 of **"The adapted Fisher Algorithm"** (`main.tex`,
  lines 60–66, `arXiv:1409.0656v1`).
- **Note**: Steps 1–4 of the printed pseudocode set $ent_{1i} = i$,
  $ent_{2i} = ent_{1(i-1)} - ent_{4(i-1)}$, $ent_{3i} = ent_{1i} - ent_{2i}$, and
  $ent_{5i} = ent_{5(i-1)} + ent_{2i}$, referencing the fourth-column entry
  $ent_{4(i-1)} = \Delta(J_{i-1}(1))$ in Step 2 and printing column 4 ($\Delta(J_i(1))$) throughout
  the 35-row table (`main.tex` lines 68–141), while omitting the update step for $ent_{4i}$ at
  $i \ge 4$.
- **Restored update rule (`Papers/arxiv_1409_0656/BettinaTheory.lean`, `Papers/arxiv_1409_0656/FisherAndSecondFormula.lean`)**:
  `Papers.arxiv_1409_0656.adaptedFisherRow` restores the original Fisher update rule from [3],
  proved unconditionally from the graph definition in
  `Papers.arxiv_1409_0656.maxDegree_jacoGraph_succ`:
  $$ent_{4i} = \begin{cases}
    ent_{4(i-1)} + 1 & \text{if } ent_{2i} = ent_{3(ent_{4(i-1)} + 1)}, \\
    ent_{4(i-1)} & \text{otherwise.}
  \end{cases}$$
  For example, at $i = 4$ we have $ent_{4,3} = 2$ and $ent_{2,4} = 3 - 2 = 1 \ne 2 = ent_{3,3}$, so
  $\Delta(J_4(1)) = 2$; at $i = 5$ we have $ent_{4,4} = 2$ and
  $ent_{2,5} = 4 - 2 = 2 = ent_{3,3}$, so $\Delta(J_5(1)) = 3$. Full soundness for all
  $i \in \mathbb{N}^+$ is proved in `Papers.arxiv_1409_0656.adaptedFisherRow_eq` (with step
  characterization `Papers.arxiv_1409_0656.adaptedFisherRow_of_four_le`), and all 35 printed rows
  are verified in `Papers.arxiv_1409_0656.jacoGraph_table_rows_one_to_thirtyFive`.

### 2. Section 2, "Second formula" (`main.tex` line 143, `arXiv:1409.0656v1`)

- **Source location**: Section 2, paragraph **"Second formula:"** (`main.tex`, line 143, `arXiv:1409.0656v1`).
- **Note**: Starting from the exact identity
  $$\varepsilon(J_n(1)) = \sum_{i=1}^n d^-(v_i)$$
  and substituting $d^-(v_i) = i - d^+(v_i)$ (where $d^+(v_i)$ denotes the out-degree of $v_i$ in
  $J_\infty(1)$), line 143 prints
  $$\varepsilon(J_n(1)) = \frac{1}{2}n(n - 1) - \sum_{i=1}^n d^+(v_i)$$
  and, for $n \ge 2$ using $d^+(v_1) = 1$,
  $$\varepsilon(J_n(1)) = \bigl(\tfrac{1}{2}(n(n - 1) - 1\bigr) - \sum_{i=2}^n d^+(v_i).$$
  Because $\sum_{i=1}^n i = \frac{1}{2}n(n + 1)$ rather than $\frac{1}{2}n(n - 1)$, both printed
  expressions undercount $\varepsilon(J_n(1))$ for every $n$. Two lines below in **Example 1**
  (`main.tex` line 145, $n = 15$), the authors themselves evaluate the intended formula with
  $n(n + 1)$:
  $$\varepsilon(J_{15}(1)) = \frac{1}{2} \cdot 15 \cdot (15 + 1) - 1 - \sum_{i=2}^{15} d^+(v_i)
  = 119 - 75 = 44.$$
- **Formalized counterexamples (`Papers/arxiv_1409_0656/FisherAndSecondFormula.lean`)**:
  Evaluated over $\mathbb{Z}$ and $\mathbb{Q}$ on the genuine finite Jaco digraph
  `Papers.arxiv_1409_0656.jacoGraph n` (avoiding any natural-number subtraction or integer-division
  truncation), the printed expressions disagree with `(jacoGraph n).arcCount` for every $n \ge 1$
  (respectively every $n \ge 2$), including at $n = 15$ where $\varepsilon(J_{15}(1)) = 44$,
  whereas $\frac{1}{2} \cdot 15 \cdot 14 - 1 - 75 = 29$ and
  $\frac{1}{2}(15 \cdot 14 - 1) - 75 = \frac{59}{2}$:
  - `Papers.arxiv_1409_0656.intCast_arcCount_jacoGraph_ne_choose_two_sub_sum_outDegree`
  - `Papers.arxiv_1409_0656.ratCast_arcCount_jacoGraph_ne_half_mul_sub_one_sub_sum_tail`
  - `Papers.arxiv_1409_0656.ratCast_arcCount_jacoGraph_ne_choose_two_sub_one_sub_sum_tail`
  - `Papers.arxiv_1409_0656.intCast_arcCount_jacoGraph_fifteen_ne_choose_two_sub_sum_outDegree`
  - `Papers.arxiv_1409_0656.ratCast_arcCount_jacoGraph_fifteen_ne_half_mul_sub_one_sub_sum_tail`
  - `Papers.arxiv_1409_0656.ratCast_arcCount_jacoGraph_fifteen_ne_choose_two_sub_one_sub_sum_tail`
- **Amended statements (`Papers/arxiv_1409_0656/FisherAndSecondFormula.lean`)**:
  Replacing $n(n - 1)$ with $\sum_{i=1}^n i = \frac{1}{2}n(n + 1)$ yields the exact identities
  $$\varepsilon(J_n(1)) = \frac{1}{2}n(n + 1) - \sum_{i=1}^n d^+(v_i)
  \quad \text{and, for } n \ge 2,\quad
  \varepsilon(J_n(1)) = \left(\frac{1}{2}n(n + 1) - 1\right) - \sum_{i=2}^n d^+(v_i),$$
  formalized over $\mathbb{N}$ (with explicit non-truncation upper bounds), $\mathbb{Z}$, and
  $\mathbb{Q}$:
  - `Papers.arxiv_1409_0656.sum_jacoInfOutDegree_le_triangular`
  - `Papers.arxiv_1409_0656.arcCount_jacoGraph_add_sum_outDegree`
  - `Papers.arxiv_1409_0656.arcCount_jacoGraph_eq_triangular_sub_sum_outDegree`
  - `Papers.arxiv_1409_0656.intCast_arcCount_jacoGraph_eq_sub_sum_outDegree`
  - `Papers.arxiv_1409_0656.ratCast_arcCount_jacoGraph_eq_sub_sum_outDegree`
  - `Papers.arxiv_1409_0656.sum_tail_jacoInfOutDegree_le`
  - `Papers.arxiv_1409_0656.arcCount_jacoGraph_eq_triangular_sub_one_sub_sum_tail`
  - `Papers.arxiv_1409_0656.ratCast_arcCount_jacoGraph_eq_sub_one_sub_sum_tail`

## Source & Attribution

- **Title**: *A note on the number of edges of the Jaco Graph, $J_n(1), n \in \mathbb{N}$*
- **Authors**: Johan Kok and Vivian Mukungunugwa
- **Copyright**: Copyright © 2014 Johan Kok and Vivian Mukungunugwa, retained under the license
  below. Supplied open-access statement in the compiled preprint (`main.tex`, line 172): *"This
  paper is distributed under the terms of the Creative Commons Attribution License which permits
  any use, distribution and reproduction in any medium, provided the original author(s) and the
  source are credited."*
- **Source**: https://arxiv.org/abs/1409.0656 (`arXiv:1409.0656v1`, submitted 2 September 2014)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`) —
  https://creativecommons.org/licenses/by/3.0/ (legal code:
  https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided without warranties of any kind, as
  set forth in Sections 5–6 of the CC BY 3.0 legal code
  (https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_1409_0656/` and the
  accompanying `README.md` are an AI-generated formalization adapted from `arXiv:1409.0656v1`,
  translating and verifying its definitions, algorithms, propositions, worked examples, and cited
  prerequisites in Lean 4. No endorsement by or affiliation with the original authors or copyright
  holders is implied.

## Mathematical Scope & Axiom Footprint

This formalization covers all mathematical definitions, recursive formulas, algorithms, invariant
tables, propositions, and worked examples in the compiled source of `arXiv:1409.0656v1` strictly in
standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`), with zero `sorry`s
and zero custom or external axioms:

1. **Infinite and finite order-1 Jaco graphs (`Section 1`)**: the infinite directed Jaco graph
   $J_\infty(1)$ (`Papers.arxiv_1409_0656.infiniteJacoGraph : Digraph ℕ+`) defined directly by the
   recursive rule $i < j \wedge 2i - d^-(v_i) \ge j$, its four fundamental properties
   (positive-integer vertex indexing, strict index increase along arcs, contiguous incoming-tail
   intervals, and total vertex degree $d(v_k) = k$), and the finite truncations $J_n(1)$
   (`Papers.arxiv_1409_0656.jacoGraph n : Digraph (Fin n)`) canonically isomorphic to the induced
   subdigraph on $\{v_1, \dots, v_n\}$ with vertex degree bound $d_{J_n(1)}(v_i) \le i$.
2. **Cited prerequisites proved unconditionally**: the Carlitz–Knuth Fibonacci predecessor-shift
   operator $\tau(n) = \sum_{k \in Z(n)} F_{k - 1}$ (`Papers.arxiv_1409_0656.fibPredShift`), its
   Galois insertion with the successor shift $\sigma(m) = \sum_{k \in Z(m)} F_{k + 1} = m + \tau(m)$,
   Bettina's theorem identifying $d^+(v_i) = \tau(i)$ and $d^-(v_i) = i - \tau(i)$, the
   transitive-tournament Hope graph $\mathbb{H}_n(1)$ (`Papers.arxiv_1409_0656.jacoHopeGraph n`),
   and Fisher's maximum-degree identity
   $d^-(v_i) = \nu(\mathbb{H}_{i - 1}(1)) = (i - 1) - \Delta(J_{i - 1}(1))$.
3. **First recursive formula, adapted Fisher algorithm, and 35-row table (`Lemma 2.1`,
   `Subsection 2.1`)**: the step recursion $\varepsilon(J_n(1)) = \varepsilon(J_{n - 1}(1)) +
   d^-(v_n)$, the executable dynamic-programming adapted Fisher algorithm
   (`Papers.arxiv_1409_0656.adaptedFisherRow`), its soundness theorem for all $i \in \mathbb{N}^+$,
   the Fibonacci-row law $\Delta(J_{f_k}(1)) = f_{k - 1}$ ($k \ge 3$), and exact verification of
   all $35$ rows of the table in Subsection 2.1.
4. **Second formula and Example 1 (`Section 2`)**: the outdegree-sum edge-count formulas
   $\varepsilon(J_n(1)) = \frac{1}{2}n(n + 1) - \sum_{i=1}^n d^+(v_i) = \left(\frac{1}{2}n(n + 1)
   - 1\right) - \sum_{i=2}^n d^+(v_i)$ (together with documented counterexamples to the printed
   $n(n - 1)$ slip on line 143; see `## Formalization Notes`) and the evaluation
   $\varepsilon(J_{15}(1)) = 119 - 75 = 44$.
5. **Third formula, Propositions 2.2–2.3, and Examples 2–3 (`Section 2`)**: the bridging-arc
   maximum offset $j_{\max}$ (`Papers.arxiv_1409_0656.jacoBridgeMaxOffset`), the three-step edge
   decomposition and closed degree-sum formula of Proposition 2.2 when $n = m + d^+(v_m)$
   ($m = d^+(v_n)$), the predecessor fallback of Proposition 2.3 when $n - 1 \ne m + d^+(v_m)$,
   the evaluations $\varepsilon(J_{31}(1)) = 186$ and $\varepsilon(J_{17}(1)) = 63 - 7 = 56$, and
   the universal coverage dichotomy across all $n \in \mathbb{N}^+$.

## Module Structure

| Source Section (`main.tex`) | Lean Module | Principal Contents |
|:--- |:--- |:--- |
| Section 2 (`[1]`, `[4]`, lines 42, 144–171) | `Papers/arxiv_1409_0656/ZeckendorfShift.lean` | `fibPredShift`, `giFibPredSuccShift`, consecutive Zeckendorf dichotomy |
| Section 1 & Lemma 2.1 (lines 47–55, 143) | `Papers/arxiv_1409_0656/JacoGraph.lean` | `infiniteJacoGraph`, `jacoGraph`, `jacoGraphIsoInduce`, Lemma 2.1 |
| Section 1, Subsection 2.1 & `[4]` (lines 47, 58–70, 144, 157) | `Papers/arxiv_1409_0656/BettinaTheory.lean` | Bettina's theorem, tail-interval property, $\Delta(J_n(1))$, `jacoHopeGraph`, Fisher's identity |
| Subsection 2.1, Second formula & Example 1 (lines 57–148) | `Papers/arxiv_1409_0656/FisherAndSecondFormula.lean` | `adaptedFisherRow`, 35-row table, repaired Second formula, formalization notes disproofs, $J_{15}(1)$ |
| Section 2, Propositions 2.2–2.3 & Examples 2–3 (lines 149–171) | `Papers/arxiv_1409_0656/ThirdFormula.lean` | `jacoBridgeMaxOffset`, Proposition 2.2, $J_{31}(1)$, Proposition 2.3, $J_{17}(1)$, dichotomy |
