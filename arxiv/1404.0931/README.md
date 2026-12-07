# The Minimal Total Irregularity of Graphs (`arXiv:1404.0931v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **The Minimal Total Irregularity of Graphs** by Yingxue Zhu, Lihua You, and
Jieshan Yang (`arXiv:1404.0931v1`, dated `2014-04-03`).

## Formalization Notes

The notes below record boundary refinements and counterexample witnesses encountered while
formalizing Yingxue Zhu, Lihua You, and Jieshan Yang, *The Minimal Total Irregularity of Graphs*
(`arXiv:1404.0931v1`, dated `2014-04-03`, `main.tex`). All
counterexamples and sharp amended statements are machine-checked in
`Papers/arxiv_1404_0931/Errata.lean`, `Papers/arxiv_1404_0931/BranchTransformation.lean`,
`Papers/arxiv_1404_0931/Trees.lean`, and `Papers/arxiv_1404_0931/OpenProblem.lean`.

---

### 1. Remark 3 (Section 2, `main.tex` lines 247–252 of `arXiv:1404.0931v1`): Same-Vertex Repetition of Branch-Transformation

- **Source statement (`arXiv:1404.0931v1`, Section 2, Remark 3, lines 247–252)**:
  > "Let $G'$ be the graph obtained from $G$ by branch-transformation from $u$ to $v$. [...] If
  > $d_{G'}(u)\geq 3$, $G'$ has at least two pendent vertices, and there exists a hanging tree of
  > $G'$ connecting to the vertex $u$, we can repeat branch-transformation on $G'$ from the vertex
  > $u$, till the degree of $u$ is equal to $2$, or there is only one pendent vertex in the
  > resulting graph, or there is not any hanging tree connecting to the vertex $u$."
- **Mathematical observation**: A branch-transformation *from the fixed vertex $u$* requires a
  hanging tree $T$ connecting to $u$ together with a pendent vertex $v' \notin V(T)$ (line 162). On
  $n \ge 7$ vertices, a graph $G'$ obtained from $G$ by a branch-transformation at $u$ can have its
  unique hanging tree connecting to $u$ contain *all* pendent vertices of $G'$; in that case no
  further branch-transformation *from that same vertex $u$* exists even though $d_{G'}(u) \ge 3$,
  $G'$ has at least two pendent vertices, and a hanging tree connecting to $u$ exists. However, when
  $G'$ has at least two pendent vertices inside $T$, $T$ itself contains a vertex $u'$ of degree
  $\ge 3$ in $G'$ from which a branch-transformation *does* exist, so the paper's unrestricted
  three-condition characterization in lines 254–261 holds verbatim when the source vertex may be
  re-selected.
- **Machine-checked counterexample & sharp characterizations**:
  - `Papers.arxiv_1404_0931.remark3_same_vertex_counterexample` (`Errata.lean`): on `Fin 7`,
    `remark3InitialGraph` ($G$: triangle `{0, 1, 2}`, hanging tree `{3, 4, 5}` at `0`, and leaf
    `{6}` at `0`) and `remark3SameVertexGraph := branchTransform remark3InitialGraph 0 4 6` ($G'$:
    triangle `{0, 1, 2}` plus hanging tree `{3, 4, 5, 6}` at `0` via `{0, 3}, {3, 4}, {4, 6},
    {3, 5}`) are connected unicyclic graphs satisfying `IsBranchTransformation G G' 0 4`,
    $d_{G'}(0) = 3 \ge 3$, `2 ≤ pendantCount G'`, and existence of the hanging tree `{3, 4, 5, 6}`
    connecting to `0`, yet $G'$ admits no branch-transformation *from `0`*.
  - `Papers.arxiv_1404_0931.exists_isBranchTransformation_from_same_iff` and
    `Papers.arxiv_1404_0931.exists_iterated_branchTransformation_from_same`
    (`BranchTransformation.lean`): exact single-step criterion and multi-step termination theorem
    for repeating branch-transformations from a fixed vertex $u$ (requiring `∃ v ∉ S,
    (G.neighborSet v).ncard = 1`).
  - `Papers.arxiv_1404_0931.exists_isBranchTransformation_iff` and
    `Papers.arxiv_1404_0931.exists_iterated_branchTransformation`
    (`BranchTransformation.lean`): prove the paper's three-condition equivalence in lines 254–261
    and multi-step termination without extra hypotheses when the source vertex $u$ may be
    re-selected.

---

### 2. Theorem 5 (Section 3, `main.tex` lines 275–278 of `arXiv:1404.0931v1`): Equality Characterization at $n = 1$

- **Source statement (`arXiv:1404.0931v1`, Section 3, Theorem 5, lines 275–278)**:
  > "Let $G=(V,E)$ be a tree on $n$ vertices. Then $\mathrm{irr}_t(G)\geq 2n-4$, and the equality
  > holds if and only if $G\cong P_n$."
- **Mathematical observation**: Line 283 of the proof writes $h = |\{w \in V \mid d_G(w) = 1\}| \ge
  2$, which requires $n \ge 2$. Over $\mathbb{Z}$, the inequality $\mathrm{irr}_t(G) \ge 2n - 4$
  still holds at $n = 1$ ($0 \ge -2$), whereas the equality characterization fails for the unique
  1-vertex tree $P_1$, which satisfies $P_1 \cong P_1$ and $\mathrm{irr}_t(P_1) = 0 \ne -2 =
  2 \cdot 1 - 4$. For all $n \ge 2$, both the bound and the equality characterization hold as
  stated.
- **Machine-checked counterexample & sharp statements**:
  - `Papers.arxiv_1404_0931.theorem5_n_eq_one_equality_counterexample` (`Errata.lean`): on
    `Fin 1`, `pathGraph 1` is a tree isomorphic to $P_1$ with
    `(totalIrregularity (pathGraph 1) : ℤ) = 0 ≠ 2 * 1 - 4`.
  - `Papers.arxiv_1404_0931.two_mul_card_sub_four_le_totalIrregularity_of_isTree`
    (`Trees.lean`): proves the $\mathbb{Z}$-valued lower bound $2n - 4 \le \mathrm{irr}_t(G)$ for
    every finite tree (including $n = 1$).
  - `Papers.arxiv_1404_0931.totalIrregularity_ge_of_isTree` and
    `Papers.arxiv_1404_0931.totalIrregularity_eq_of_isTree_iff` (`Trees.lean`): prove the
    exact bound and $G \cong P_n$ equality characterization for all $n \ge 2$.

---

### 3. Conjecture 16 (Section 6, `main.tex` lines 730–732 of `arXiv:1404.0931v1`): Counterexample Family for Odd $n \ge 5$

- **Source statement (`arXiv:1404.0931v1`, Section 6, Conjecture 16, lines 730–732)**:
  > "Let $G$ be a simple connected graph with $n$ vertices. If $G$ is not a regular graph, then
  > $\mathrm{irr}_t(G)\geq 2n-4$."
- **Mathematical observation**: Conjecture 16 is proposed as an open problem in Section 6 and is
  never assumed in Sections 1–5. While it holds for all $n \le 4$ and for the sparse families
  studied in Sections 3–5, it does not hold in general for dense graphs on odd $n = 2k + 1 \ge 5$
  vertices: deleting a $k$-edge matching on $\{1, \dots, 2k\}$ from $K_{2k+1}$ yields a simple
  connected graph with one universal vertex of degree $n - 1$ and $n - 1$ vertices of degree
  $n - 2$, whose total irregularity is $\mathrm{irr}_t(G) = n - 1 < 2n - 4$ (as subsequently noted
  in the total-irregularity literature, e.g., Nasiri et al. and Abdo–Dimitrov). At $n = 5$ ($k =
  2$), this graph is the 4-wheel $W_4$ with degree sequence $(4, 3, 3, 3, 3)$ and
  $\mathrm{irr}_t(W_4) = 4 < 6$.
- **Machine-checked counterexamples & verified cases**:
  - `Papers.arxiv_1404_0931.conjecture16_counterexample_wheel4` (`Errata.lean`) and
    `Papers.arxiv_1404_0931.not_conjecture16_five` (`OpenProblem.lean`): explicit 5-vertex
    disproof via `oddConjecture16Counterexample 2` on `Fin 5`.
  - `Papers.arxiv_1404_0931.not_conjecture16_of_odd` (`OpenProblem.lean`): disproves
    `Conjecture16 n` for every odd $n \ge 5$.
  - `Papers.arxiv_1404_0931.conjecture16_of_le_four`,
    `Papers.arxiv_1404_0931.conjecture16_bound_of_isTree`,
    `Papers.arxiv_1404_0931.conjecture16_bound_of_isUnicyclic`, and
    `Papers.arxiv_1404_0931.conjecture16_bound_of_isBicyclic` (`OpenProblem.lean`): prove
    `Conjecture16 n` for $n \le 4$ and confirm the $2n - 4$ lower bound on all trees ($n \ge 2$),
    non-regular unicyclic graphs ($n \ge 4$), and bicyclic graphs ($n \ge 7$).

## Source & Attribution

- **Title**: *The Minimal Total Irregularity of Graphs*
- **Authors**: Yingxue Zhu, Lihua You, and Jieshan Yang (School of Mathematical Sciences, South
  China Normal University, Guangzhou, P.R. China)
- **Copyright**: Copyright © 2014 Yingxue Zhu, Lihua You, and Jieshan Yang, retained under the
  Creative Commons Attribution 3.0 Unported License (`CC BY 3.0`)
- **Source**: https://arxiv.org/abs/1404.0931 (`arXiv:1404.0931v1`, submitted `2014-04-03`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`) —
  https://creativecommons.org/licenses/by/3.0/ (full legal code:
  https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided under `CC BY 3.0` without warranties
  of any kind (see Sections 5–6 of https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv-1404.0931*` and the
  accompanying documentation (`README.md`) are an AI-generated formalization adapted
  from the `arXiv:1404.0931v1` preprint, translating its definitions, theorems, remarks, open
  problem, and proofs into machine-checked Lean 4 code. No endorsement by or affiliation with the
  original authors or copyright holders is implied.

## Scope & Foundations

Every definition, lemma, theorem, remark, cited upper bound, and open conjecture in Sections 1–6 of
`arXiv:1404.0931v1` is formalized on `SimpleGraph V` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms or conditional
conjecture hypotheses. All paper-specific declarations reside in
`namespace Papers.arxiv_1404_0931`.

For a graph $G = (V, E)$ with vertex degree $d_G(u)$, Abdo and Dimitrov defined the **total
irregularity**

$$\mathrm{irr}_t(G) = \frac{1}{2} \sum_{u, v \in V} |d_G(u) - d_G(v)|.$$

Using the **branch-transformation** introduced in Section 2, the paper determines the first, second,
and third minimal values of $\mathrm{irr}_t(G)$ (along with degree-sequence and graph-isomorphism
characterizations of the extremal graphs) across $n$-vertex trees, unicyclic graphs, and bicyclic
graphs:

| Graph family | First minimal $\mathrm{irr}_t$ | Second minimal $\mathrm{irr}_t$ | Third minimal $\mathrm{irr}_t$ |
|:--- |:--- |:--- |:--- |
| Trees ($n \ge 6$) | $2n - 4$ ($G \cong P_n$) | $4n - 10$ (`(3, 2, ..., 2, 1, 1, 1)`) | $6n - 20$ (`(3, 3, 2, ..., 2, 1, 1, 1, 1)`) |
| Unicyclic ($n \ge 5$) | $0$ ($G \cong C_n$) | $2n - 2$ (`(3, 2, ..., 2, 1)`) | $4n - 8$ (`(3, 3, 2, ..., 2, 1, 1)`) |
| Bicyclic ($n \ge 7$) | $2n - 4$ (`(3, 3, 2, ..., 2)`) | $2n - 2$ (`(4, 2, ..., 2)`) | $4n - 10$ (`(3, 3, 3, 2, ..., 2, 1)`) |

In Section 6, the paper states Conjecture 16, proposing that every non-regular
simple connected graph on $n$ vertices satisfies $\mathrm{irr}_t(G) \ge 2n - 4$. In
`OpenProblem.lean`, we formalize `Conjecture16 n` as a `Prop`, verify that the bound holds for all
$n \le 4$ as well as for trees ($n \ge 2$), non-regular unicyclic graphs ($n \ge 4$), and bicyclic
graphs ($n \ge 7$), and prove that `Conjecture16 n` fails for every odd $n \ge 5$ (including the
5-vertex 4-wheel $W_4$, which satisfies $\mathrm{irr}_t(W_4) = 4 < 6 = 2 \cdot 5 - 4$; see
`## Formalization Notes`).

## Section-to-Module Mapping

| Paper section | Lean module | Key formalized results |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv-1404.0931.lean` | Re-exports all modules of `arXiv:1404.0931v1` |
| Section 1 (defs & Lemma 4) | `Papers/arxiv_1404_0931/Defs.lean` | `degreeSeq`, `edgeImbalance`, `irregularity` (eq. 1), `totalIrregularity` (eq. 2), `totalIrregularity_eq_of_degreeSeq_eq`, `exists_degreeSeq_eq_and_irregularity_ne`, `totalIrregularity_eq_zero_iff`, `irregularity_eq_zero_iff_of_connected`, `irregularity_le_totalIrregularity`, `sum_degree_eq_two_mul_card_edgeFinset` (Lemma 4) |
| Section 1 (cited upper bounds) | `Papers/arxiv_1404_0931/UpperBounds.lean` | Unconditional proofs of Theorem 1 (Abdo–Dimitrov, 2012): `totalIrregularity_le_cubic`, `totalIrregularity_le_mul_of_isTree`, `totalIrregularity_eq_mul_iff_of_isTree` |
| Section 2 (Branch-transformation) | `Papers/arxiv_1404_0931/BranchTransformation.lean` | `IsHangingTreeAt`, `IsHangingTreeConnectingTo`, `branchTransform`, `IsBranchTransformation`, Lemma 2 (`totalIrregularity_add_eq_of_isBranchTransformation`, `totalIrregularity_lt_of_isBranchTransformation`), Remark 3, `exists_isBranchTransformation_from_same_iff`, `exists_iterated_branchTransformation_from_same`, `exists_isBranchTransformation_iff`, `exists_iterated_branchTransformation` |
| Section 3 (Trees) | `Papers/arxiv_1404_0931/Trees.lean` | `exists_isHangingTreeConnectingTo_of_isTree`, Theorem 5, Theorem 6, Theorem 7, Remark 8 (`secondMinTree`, `thirdMinTree`, `tree_three_minimal_values`) |
| Section 4 (Unicyclic graphs) | `Papers/arxiv_1404_0931/Unicyclic.lean` | `exists_isHangingTreeConnectingTo_of_isUnicyclic`, Theorem 9, Theorem 10, Remark 11 (`secondMinUnicyclic`, `thirdMinUnicyclic`, `unicyclic_three_minimal_values`) |
| Section 5 (Bicyclic cores & decomposition) | `Papers/arxiv_1404_0931/BicyclicStructure.lean` | `infinityGraph` ($\infty(p, q, l)$, Figures 2–3), `thetaBicyclicGraph` ($\theta(p, q, l)$, Figure 4), `twoCore`, `IsInBPlus` ($B_n^+$), `IsInBPlusPlus` ($B_n^{++}$), `IsInThetaClass` ($\Theta_n$), `isBicyclic_iff_bPlus_or_bPlusPlus_or_thetaClass` |
| Section 5.1–5.4 (Bicyclic bounds) | `Papers/arxiv_1404_0931/Bicyclic.lean` | Theorem 12, Theorem 13, Theorem 14, Theorem 15, `exists_extremal_bPlus`, `exists_extremal_bPlusPlus`, `exists_extremal_theta`, `bicyclic_three_minimal_values` |
| Section 6 (Open problem) | `Papers/arxiv_1404_0931/OpenProblem.lean` | `totalIrregularity_eq_zero_of_connected_iff`, `exists_connected_totalIrregularity_eq_zero`, `Conjecture16` (Conjecture 16), `conjecture16_of_le_four`, `conjecture16_bound_of_isTree`, `conjecture16_bound_of_isUnicyclic`, `conjecture16_bound_of_isBicyclic`, `oddConjecture16Counterexample`, `not_conjecture16_five`, `not_conjecture16_of_odd` |
| Boundary & counterexample witnesses | `Papers/arxiv_1404_0931/Errata.lean` | `remark3InitialGraph`, `remark3SameVertexGraph`, `remark3_same_vertex_counterexample`, `theorem5_n_eq_one_equality_counterexample`, `conjecture16_counterexample_wheel4` |
