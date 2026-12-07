# Identifying Codes on Directed De Bruijn Graphs (`arXiv:1412.5842v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Debra Boutin, Victoria Horan Goliber, and Mikko Pelto,
*Identifying Codes on Directed De Bruijn Graphs* (`arXiv:1412.5842v3`, revised 2017-06-22; active
TeX source `DirIDCodes_VHG_20170612.tex`, lines 1–696), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Identifying Codes on Directed De Bruijn Graphs*
- **Author(s)**: Debra Boutin, Victoria Horan Goliber, Mikko Pelto
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication (public release notice `88ABW-2015-3797` in `DirIDCodes_VHG_20170612.tex`).
- **Source**: <https://arxiv.org/abs/1412.5842> (`arXiv:1412.5842v3`, arXiv math.CO, submitted
  2014-12-18, revised 2017-06-22; active LaTeX document `DirIDCodes_VHG_20170612.tex`,
  lines 1–696).
- **Source Paper License**: CC0 1.0 Universal (`CC0 1.0`) Public Domain Dedication —
  canonical URL <https://creativecommons.org/publicdomain/zero/1.0/>,
  legal code <https://creativecommons.org/publicdomain/zero/1.0/legalcode>.
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0 Universal; see <https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_1412_5842/`,
  `Papers/arxiv_1412_5842.lean`, and `README.md` are an AI-generated mathematical
  formalization adapted from the source preprint. No endorsement by or affiliation with the original
  authors, copyright holders, their institutions, or arXiv is implied.

## Scope & Mathematical Content

- **Entrypoint module**: `Papers/arxiv_1412_5842.lean` (namespace `Papers.arxiv_1412_5842`)
  exports all twelve submodules in `Papers/arxiv_1412_5842/` and establishes every formalizable
  result of the compiled TeX document `DirIDCodes_VHG_20170612.tex` (lines 1–696; excluding the
  uncompiled duplicate bibliography block on lines 698–733 after `\end{document}`) under standard
  Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Underlying mathematical carriers**: Directed de Bruijn graphs `deBruijnDigraph α n` (`Digraph
  (DeBruijnVertex α n)` on fixed-length words `{w: List α // w.length = n}`), directed metric balls
  `Digraph.inBall` / `Digraph.outBall`, identifying codes `Digraph.IsIdentifyingCode` /
  `Digraph.identCodeNum`, distance domination `Digraph.IsDistDominatingSet` / `Digraph.distDomNum`,
  directed resolving sets `Digraph.IsDirectedResolvingSet` / `Digraph.directedMetricDim`,
  determining sets `Digraph.IsDeterminingSet` / `Digraph.determiningNum`, line digraphs
  `Digraph.lineDigraph`, and minimal / almost-minimal word periodicity (`List.IsMinimalPeriodic`,
  `List.IsAlmostMinimalPeriodic`).
- **Source statement discrepancies**: Six boundary or hypothesis discrepancies in the printed text
  of `DirIDCodes_VHG_20170612.tex` are recorded in [Formalization Notes](#formalization-notes),
  each with a compiling Lean counterexample on `deBruijnDigraph` and a sharp formalized statement.

## Formalization Notes

This section documents the six statement discrepancies identified while formalizing the compiled
document `DirIDCodes_VHG_20170612.tex` (`arXiv:1412.5842v3`, lines 1–696; the uncompiled duplicate
bibliography block after `\end{document}` on lines 698–733 is outside the active source). Each
entry cites the exact compiled TeX location, provides a compiling Lean counterexample on
`deBruijnDigraph` satisfying all standing assumptions (`d ≥ 2`, `n ≥ 1`), and states the sharp
formalized theorem. A seventh entry records a minor proof typo in Theorem 4.6.

---

### 1. Abstract & Section 1 — `(n, t) = (1, 1)` Boundary in `t`-Identifiability Classification

- **Source location**: `DirIDCodes_VHG_20170612.tex`, Abstract (line 61) and Section 1 (line 99).
- **Note**: The paper states that $\vec{\mathcal{B}}(d, n)$ is $t$-identifiable for all
  $n \geq 2t - 1$. At $(n, t) = (1, 1)$, the inequality $n \geq 2t - 1 = 1$ holds, yet
  $\vec{\mathcal{B}}(d, 1)$ is the complete looped digraph on $d$ vertices (every pair of vertices
  has closed $1$-in-ball equal to the entire vertex set $V$), so no $1$-identifying code exists
  when $d \geq 2$.
- **Lean counterexample**: `not_isIdentifiable_deBruijn_dim_one` in
  `Papers/arxiv_1412_5842/IdentifiabilityClassification.lean` proves
  `¬ (deBruijnDigraph α 1).IsIdentifiable 1` for every `[Nontrivial α]`.
- **Formalized statement**: `isIdentifiable_deBruijn_of_two_mul_sub_one_le` in
  `Papers/arxiv_1412_5842/IdentifiabilityClassification.lean` proves
  `(deBruijnDigraph α n).IsIdentifiable t` for all finite `α` with `2 ≤ Fintype.card α`, `1 ≤ t`,
  `2 * t - 1 ≤ n`, and `(n, t) ≠ (1, 1)`.

---

### 2. Lemma 3.3 — Singleton vs. Pair Exclusion in `B_t^-(v)`

- **Source location**: `DirIDCodes_VHG_20170612.tex`, Section 3, Lemma 3.3 (line 195).
- **Note**: After correctly asserting $d(u, v) = d(u, w)$ for all $u \notin \{v, w\}$, the second
  sentence writes $B_t^-(v) \setminus \{v\} = B_t^-(w) \setminus \{w\}$ for all $t \leq n$.
  Whenever $v \to w$ or $w \to v$ (e.g. $v = 00$, $w = 01$ in $\vec{\mathcal{B}}(2, 2)$ with
  $t = 1$), $v \in B_t^-(w) \setminus \{w\}$ because there is a directed edge $00 \to 01$, whereas
  $v \notin B_t^-(v) \setminus \{v\}$.
- **Lean counterexample**: `not_samenbrhd_sdiff_singleton_fin_two` in
  `Papers/arxiv_1412_5842/DeBruijnBasics.lean` proves that for `x = [0, 0]` and `y = [0, 1]` in
  `deBruijnDigraph (Fin 2) 2`, `deBruijnPrefix x = deBruijnPrefix y` and `x ≠ y`, yet
  `(deBruijnDigraph (Fin 2) 2).inBall 1 x \ {x} ≠ (deBruijnDigraph (Fin 2) 2).inBall 1 y \ {y}`.
- **Formalized statement**: `deBruijn_inBall_sdiff_pair_eq_of_prefix_eq` in
  `Papers/arxiv_1412_5842/DeBruijnBasics.lean` proves
  `(deBruijnDigraph α n).inBall t x \ {x, y} = (deBruijnDigraph α n).inBall t y \ {x, y}`
  whenever `deBruijnPrefix x = deBruijnPrefix y` (for all `t`), which suffices for Theorem 3.5 and
  Theorem 4.6.

---

### 3. Theorem 3.7 — Odd `n` Alphabet Restriction and `d = 2` Case for Construction `S'`

- **Source location**: `DirIDCodes_VHG_20170612.tex`, Section 3, Theorem 3.7 (lines 357–383).
- **Note**: The even-$n$ branch ($n \geq 4$, $d \geq 2$) holds as stated. For odd $n \geq 5$, the
  printed construction adjusts $S$ using pairs $a \neq b \in \mathcal{A}_2 = \{0, 1\}$ rather than
  all pairs $a \neq b \in \mathcal{A}_d$; when $d \geq 3$, alternating words involving letters
  outside $\{0, 1\}$ (such as $02020$ and $02022$ in $\vec{\mathcal{B}}(3, 5)$) remain unseparated.
  Even after extending the swap to all pairs $a \neq b \in \mathcal{A}_d$, the explicit
  construction $S'$ requires $d \geq 3$: for $d = 2$ and odd $n \geq 5$, the vertices
  $(01)^{(n-1)/2}0$ and $(10)^{(n-1)/2}1$ are not separated by $S'$ (for example, in
  $\vec{\mathcal{B}}(2, 5)$, $01010$ and $10101$ share the $2$-identifying set
  $\{00101, 11010\}$). Note that Theorem 3.6 independently constructs an optimal $2$-identifying
  code of size $d^{n-1}(d - 1)$ for all $d \geq 2$ and $n \geq 5$, so the optimal $2$-identifying
  code size $d^{n-1}(d - 1)$ still holds for all $d \geq 2$ and $n \geq 4$.
- **Lean counterexamples**:
  - `not_isIdentifyingCode_oddTwoIdentCode_binary_fin_three_five` in
    `Papers/arxiv_1412_5842/TwoIdentifying.lean` proves that the literal $\mathcal{A}_2$ variant
    fails in `deBruijnDigraph (Fin 3) 5`.
  - `not_isIdentifyingCode_oddTwoIdentCode_full_fin_two_five` in
    `Papers/arxiv_1412_5842/TwoIdentifying.lean` proves that the full-alphabet set
    `oddTwoIdentCode (Fin 2) 5` fails to be a `2`-identifying code in `deBruijnDigraph (Fin 2) 5`.
- **Formalized statements**: `isIdentifyingCode_evenTwoIdentCode` and `identCodeNum_two_eq_of_even`
  cover all even $n \geq 4, d \geq 2$, while `isIdentifyingCode_oddTwoIdentCode` and
  `identCodeNum_two_eq_of_odd_of_card_ge_three` in `Papers/arxiv_1412_5842/TwoIdentifying.lean`
  prove that `oddTwoIdentCode α n` (replacing $\mathcal{A}_2$ by $\alpha$) is an optimal
  $2$-identifying code of size $d^{n - 1}(d - 1)$ whenever $n \geq 5$ is odd and $d \geq 3$.

---

### 4. Theorem 3.8 — Omitted `"or almost ℓ-periodic"` in Second Branch

- **Source location**: `DirIDCodes_VHG_20170612.tex`, Section 3, Theorem 3.8 (lines 387–396).
- **Note**: In the definition of $S$, the first branch tests whether $w^{(1, w_1 + m)}(1 : n - 1)$
  is "$\ell$-periodic or almost $\ell$-periodic" (while its extension by $w_n + m$ is not),
  whereas the second branch requires $w_1 \neq w_n$ and tests only that
  $w^{(1, w_1 + m)}(1 : n - 1)$ "is not $\ell$-periodic for any $m$ and $\ell \in \{1, 2\}$",
  omitting "or almost $\ell$-periodic". At $(d, n) = (2, 4)$, the length-$3$ prefix $010$ shared by
  $0100$ and $0101$ is almost $2$-periodic (via $010 \oplus 1 = 0101$), while neither $010$ nor its
  shifted prefix $110$ is strictly $1$- or $2$-periodic. Consequently, $0100$ (which has
  $w_1 = w_4 = 0$) enters the first branch at $m = 0, \ell = 2$ (because $010$ is almost
  $2$-periodic whereas $0100$ is not), while $0101$ (which has $w_1 = 0 \neq 1 = w_4$) enters the
  literal second branch. Both words therefore belong to $S_{\text{lit}}$, yielding
  $|S_{\text{lit}}| = 12 \neq 8 = 2^{4 - 1}(2 - 1)$.
- **Lean counterexample**: `not_card_oneIdentVariantLiteralCode_fin_two_four` in
  `Papers/arxiv_1412_5842/OneIdentVariant.lean` proves
  `(oneIdentVariantLiteralCode (Fin 2) 4).card ≠ 2 ^ (4 - 1) * (2 - 1)` (it has size `12 ≠ 8`)
  and that both `[0, 1, 0, 0]` and `[0, 1, 0, 1]` belong to `oneIdentVariantLiteralCode (Fin 2) 4`.
- **Formalized statements**: `card_oneIdentVariantCode`, `isIdentifyingCode_oneIdentVariantCode`,
  and `identCodeNum_one_deBruijn_eq_of_three_le` in `Papers/arxiv_1412_5842/OneIdentVariant.lean`
  prove that testing `IsPeriodicOrAlmostMinimal l` (`IsMinimalPeriodic l ∨
  IsAlmostMinimalPeriodic l`) in both branches yields an optimal $1$-identifying code of size
  $d^{n - 1}(d - 1)$ for all $n \geq 3$ and $d \geq 2$.

---

### 5. Theorem 3.11 — Missing `n ≥ 2` Hypothesis

- **Source location**: `DirIDCodes_VHG_20170612.tex`, Section 3, Theorem 3.11 (line 422).
- **Note**: The theorem states that if $n$ is odd, or $n$ is even and $d > 2$, then
  $S = \mathcal{A}_d^n \setminus \{a \oplus \mathcal{A}_d^{n-2} \oplus a \mid a \in \mathcal{A}_d\}$
  is an optimal $1$-identifying code for $\vec{\mathcal{B}}(d, n)$, without explicitly requiring
  $n \geq 2$ (and tacitly $d \geq 2$). For $n = 1$ (which is odd), the expression
  $\mathcal{A}_d^{n-2}$ is ill-typed, and taking $\{x \mid x_1 \neq x_n\} = \emptyset$ fails
  because $\vec{\mathcal{B}}(2, 1)$ is not $1$-identifiable.
- **Lean counterexample**: `not_isIdentifyingCode_simpleOneIdentCode_dim_one` in
  `Papers/arxiv_1412_5842/SimpleOneIdent.lean` proves
  `¬ (deBruijnDigraph (Fin 2) 1).IsIdentifyingCode 1 (simpleOneIdentCode (Fin 2) 1 : Set _)`.
- **Formalized statements**: `isIdentifyingCode_simpleOneIdentCode` and
  `identCodeNum_one_eq_of_odd_or_card_gt_two` in `Papers/arxiv_1412_5842/SimpleOneIdent.lean`
  establish the construction and its optimal cardinality $d^{n - 1}(d - 1)$ under `2 ≤ n`,
  `2 ≤ Fintype.card α`, and `Odd n ∨ 2 < Fintype.card α`.

---

### 6. Corollary 4.7 — `(d, t, n) = (2, 1, 2)` Exception to Metric-Dimension / Code-Size Equality

- **Source location**: `DirIDCodes_VHG_20170612.tex`, Section 4.2, Corollary 4.7 (line 579).
- **Note**: Corollary 4.7 states that the directed metric dimension of
  $\vec{\mathcal{B}}(d, n)$ equals the minimum size of a $t$-identifying code whenever $2t \leq n$.
  At $(d, t, n) = (2, 1, 2)$, we have $2t = 2 \leq n$ and directed metric dimension
  $2^{2 - 1}(2 - 1) = 2$, yet $\vec{\mathcal{B}}(2, 2)$ has no $1$-identifying code of size $2$
  (any $2$-element subset has at most $2^2 - 1 = 3 < 4$ nonempty subsets, so it cannot assign
  distinct nonempty $1$-identifying sets to all $4$ vertices; concretely, for $\{00, 10\}$,
  vertices $00$ and $01$ share the $1$-identifying set $\{00, 10\}$ and $11$ has empty identifying
  set, while for $\{01, 11\}$, vertices $10$ and $11$ share $\{01, 11\}$ and $00$ has empty
  identifying set). Every $1$-identifying code has size at least $3$, achieved by $\{00, 01, 10\}$.
- **Lean counterexample**: `identCodeNum_ne_directedMetricDim_fin_two_two` in
  `Papers/arxiv_1412_5842/ResolvingSets.lean` proves
  `(deBruijnDigraph (Fin 2) 2).identCodeNum 1 ≠ (deBruijnDigraph (Fin 2) 2).directedMetricDim`
  (specifically `3 ≠ 2`).
- **Formalized statement**: `identCodeNum_eq_directedMetricDim_of_ne_fin_two_two` in
  `Papers/arxiv_1412_5842/IdentifiabilityClassification.lean` proves equality for every tuple
  with `2 ≤ Fintype.card α`, `1 ≤ t`, `2 * t ≤ n`, and `(Fintype.card α, t, n) ≠ (2, 1, 2)`.

---

### 7. Theorem 4.6 — Proof Typo in Directed Resolving Set Witness

- **Source location**: `DirIDCodes_VHG_20170612.tex`, Section 4.2, proof of Theorem 4.6 (line 575).
- **Note**: The statement of Theorem 4.6 ($\vec{\dim}(\vec{\mathcal{B}}(d, n)) = d^{n-1}(d-1)$)
  is exact. At the end of its proof, the text writes that $\{w \oplus 0 \mid w \in \mathcal{A}^{n-1}\}$
  is a directed resolving set of size $d^{n-1}(d-1)$; the intended complement
  $\{w \oplus a \mid w \in \mathcal{A}^{n-1},\ a \in \mathcal{A} \setminus \{0\}\}$ has cardinality
  $d^{n-1}(d-1)$ and is formalized in `deBruijnResolvingSet` /
  `isDirectedResolvingSet_deBruijnResolvingSet` (`Papers/arxiv_1412_5842/ResolvingSets.lean`).

## Source-to-Module Map

| Source reference (`DirIDCodes_VHG_20170612.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Abstract & Sec. 1 (L61, L99): full `t`-identifiability classification | `IdentifiabilityClassification.lean` | `not_isIdentifiable_deBruijn_dim_one`, `isIdentifiable_deBruijn_two_three`, `isIdentifiable_deBruijn_of_two_mul_sub_one_le` |
| Fig. 1 (L75–95): subset inclusion diagram | `DeBruijnBasics.lean` | `Digraph.IsIdentifyingCode.isDistDominatingSet`, `isDeterminingSet_of_isIdentifyingCode`, `isDeterminingSet_of_isDirectedResolvingSet` |
| Sec. 2 (L104–177): word ops and Lemmas 2.6–2.10 | `DeBruijnBasics.lean` | `setWordConcat`, `deBruijnPrefix`, `deBruijnSuffix`, `wordSlice`, `listShiftAt`, `deBruijnShiftAt`, `fineWilf_strict_of_periods`, `berstelBoasson_listShiftAt`, `not_isMinimalPeriodic_listShiftAt`, `not_hasWordPeriod_wordSlice_listShiftAt`, `dvd_and_hasWordPeriod_append_of_listShiftAt_wordSlice` |
| Lemmas 3.2–3.3 (L193–195) | `DeBruijnBasics.lean` | `deBruijn_exists_walk_length_iff`, `mem_inBall_deBruijn_iff`, `deBruijn_edist_eq_of_prefix_eq`, `deBruijn_inBall_sdiff_pair_eq_of_prefix_eq`, `not_samenbrhd_sdiff_singleton_fin_two` |
| Fig. 2 (L206–243, L255): `B(2, 3)` codes | `IdentifyingLowerBound.lean` | `fig2CodeFinTwoThree`, `identCodeNum_one_deBruijn_fin_two_three`, `isIdentifyingCode_two_deBruijn_fin_two_three_mem`, `identCodeNum_two_deBruijn_fin_two_three`, `not_isIdentifiable_deBruijn_fin_two_three_of_ge_three` |
| Theorem 3.5 (L249–253): universal `d^(n - 1)(d - 1)` lower bound | `IdentifyingLowerBound.lean` | `deBruijn_card_isIdentifyingCode_ge`, `deBruijn_le_identCodeNum` |
| Theorem 3.6 (L259–353): optimal `t`-identifying code (`n ≥ 2t, n ≥ 5, t ≥ 2`) | `OptimalTIdentConstruction.lean`, `OptimalTIdentifying.lean` | `optimalTIdentCode`, `card_optimalTIdentCode`, `isIdentifyingCode_optimalTIdentCode`, `isIdentifiable_deBruijn_of_five_le_of_two_mul_le`, `identCodeNum_deBruijn_eq_of_five_le_of_two_mul_le` |
| Theorem 3.7 (L357–383): `2`-identifying codes (`n > 3`) | `TwoIdentifying.lean` | `evenTwoIdentCode`, `identCodeNum_two_eq_of_even`, `oddTwoIdentCode`, `identCodeNum_two_eq_of_odd_of_card_ge_three`, `not_isIdentifyingCode_oddTwoIdentCode_binary_fin_three_five`, `not_isIdentifyingCode_oddTwoIdentCode_full_fin_two_five` |
| Theorem 3.8 (L387–396): variant `1`-identifying code (`n ≥ 3`) | `OneIdentVariant.lean` | `IsPeriodicOrAlmostMinimal`, `oneIdentVariantLiteralCode`, `not_card_oneIdentVariantLiteralCode_fin_two_four`, `oneIdentVariantCode`, `card_oneIdentVariantCode`, `isIdentifyingCode_oneIdentVariantCode`, `identCodeNum_one_deBruijn_eq_of_three_le` |
| Theorem 3.9 (L398–409): `t`-identifying code for `n = 2t - 1 ≥ 5` | `Mpt11Construction.lean`, `TIdentifyingVariations.lean` | `mpt11Code`, `mem_mpt11B3_iff`, `card_mpt11Code`, `isIdentifyingCode_mpt11Code`, `isIdentifiable_deBruijn_of_two_mul_sub_one` |
| Theorem 3.10 (L413–418): impossibility for `n ≤ 2t - 2` | `IdentifyingLowerBound.lean` | `exists_deBruijn_inBall_eq_of_le_two_mul_sub_two`, `not_isIdentifiable_deBruijnDigraph_of_le_two_mul_sub_two` |
| Theorem 3.11 (L422–440): simple `1`-identifying code | `SimpleOneIdent.lean` | `simpleOneIdentCode`, `isIdentifyingCode_simpleOneIdentCode`, `identCodeNum_one_eq_of_odd_or_card_gt_two`, `not_isIdentifyingCode_simpleOneIdentCode_dim_one`, `not_isIdentifyingCode_simpleOneIdentCode_fin_two_four` |
| Sec. 4.1 (L451–521): Theorems 4.2–4.4 (`t`-domination) | `DominationBounds.lean` | `distDomNum_one_deBruijnDigraph`, `tDomSet`, `isDistDominatingSet_tDomSet`, `card_tDomSet`, `card_tDomSet_real`, `distDomNum_deBruijn_ge_nat`, `distDomNum_deBruijn_ge_real`, `distDomNum_deBruijn_eq_of_mod_eq` |
| Fig. 3, Theorem 4.6, Corollary 4.7 (L532–579) | `ResolvingSets.lean`, `IdentifiabilityClassification.lean` | `fig3ResSetFinTwoThree`, `directedMetricDim_deBruijnDigraph`, `identCodeNum_ne_directedMetricDim_fin_two_two`, `identCodeNum_eq_directedMetricDim_of_ne_fin_two_two` |
| Fig. 4, Lemmas 4.10–4.11, Theorem 4.12, Corollary 4.13 (L597–677) | `DeterminingAndAut.lean` | `fig4DetSetFinTwoThree`, `determiningNum_deBruijn_fin_two_three`, `isDeterminingSet_loopSet_dim_two`, `deBruijnAutMulEquivTwo`, `deBruijnSuccIsoLineDigraph`, `deBruijnAutMulEquivOfTwoLe`, `deBruijnAutMulEquiv`, `determiningNum_deBruijnDigraph` |

## Axioms

All results in `Papers.arxiv_1412_5842` are proved with zero `sorry`s and depend only on the
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or
`sorryAx`.
