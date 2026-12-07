# On the Maximal Operators of Vilenkin–Fejér Means (`arXiv:1410.6416v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of George Tephnadze, *On The maximal operators of Vilenkin-Fejér means*,
`arXiv:1410.6416v1`, *Turkish Journal of Mathematics* **37** (2013), 308–318 (source `main.tex`,
compiled lines 1–766 ending at `\end{document}`).

## Formalization Notes

All references below use compiled equation and theorem numbers from `main.tex` (lines 1–766 ending
at `\end{document}`) of George Tephnadze, *On The maximal operators of Vilenkin-Fejér means*,
`arXiv:1410.6416v1` (*Turk. J. Math.* **37** (2013), 308–318). Under the paper's standing
assumptions (`∀ k, 2 ≤ m k` and `Vilenkin.IsBounded m`), four auxiliary kernel inequalities in the
text exhibit statement discrepancies, and the opening index inequality in Lemma 2 admits a boundary
counterexample unless narrowed to the strict range used in the proof; each is accompanied by a
compiling Lean counterexample on canonical Vilenkin groups and a sharp amended statement, leaving
Lemma 4, Theorem 1, Theorem 2, and Corollary 1 unaffected. All identifiers below are in
`namespace Papers.arxiv_1410_6416`.

### 1. Eq. (6) (Section 2, `main.tex` lines 260–263)

- **Compiled statement**: For every $n \ge 1$ and $x \in G_m$,
  $n |K_n(x)| \le c \sum_{A=0}^{|n|} M_A |K_{M_A}(x)|$.
- **Note**: In the Walsh–Paley case $m_0 = 2$, every $n \ge 1$ satisfies $n = 1$ or
  $n \ge M_1$. When $m_0 \ge 3$ and $2 \le n < M_1 = m_0$, however, the Vilenkin length is
  $|n| = 0$, so the right-hand sum reduces to $c M_0 |K_{M_0}(x)| = c |K_1(x)| = 0$, whereas at
  $x = 0$ the left-hand side equals $n (n - 1) / 2 > 0$.
- **Lean counterexample**: `Papers.arxiv_1410_6416.not_eq_5_at_radix_three` (on the constant
  radix-$3$ group $m \equiv 3$ at $n = 2$ and $x = 0$) and
  `Papers.arxiv_1410_6416.not_eq_5_of_radix_three` in `Papers/arxiv_1410_6416/Preliminaries.lean`.
- **Amended statements**: `Papers.arxiv_1410_6416.eq_5_repaired` restricts to the exact valid
  range $n = 1 \lor M_1 \le n$ (covering every application in Lemma 4, where $n \ge M_N$ with
  $N \ge 1$), and `Papers.arxiv_1410_6416.eq_5_add_one` holds for all $n \ge 1$ upon adding $1$
  inside the right-hand factor.

### 2. Eq. (7) (Section 4, Proof of Lemma 4, `main.tex` lines 434–438)

- **Compiled statement**: For $x \in I_N^{k, \alpha, l, \beta}$ and $k < A \le l$,
  $|K_{M_A}(x)| = M_k / |1 - r_k(x)| \le m_k M_k / (2\pi \alpha)$.
- **Note**: Since $|1 - r_k(x)| = 2 \sin(\pi \alpha / m_k)$ for $1 \le \alpha < m_k$,
  Jordan's lower bound gives $|1 - r_k(x)| \ge 4 \min(\alpha, m_k - \alpha) / m_k$, whereas the
  upper bound $2\pi \alpha / m_k$ runs in the opposite direction and omits the reflection
  $m_k - \alpha$ when $2\alpha > m_k$. At $m \equiv 2$, $\alpha = 1$, $|K_{M_1}(x)| = 1/2 > 1/\pi$;
  at $m \equiv 4$, $\alpha = 3$, $|K_{M_1}(x)| = 1/\sqrt{2} > 2/(3\pi)$ (and also exceeds the
  unreflected $1/3$).
- **Lean counterexamples**: `Papers.arxiv_1410_6416.not_eq_6_at_walsh`,
  `Papers.arxiv_1410_6416.not_eq_6_at_radix_four`, and `Papers.arxiv_1410_6416.not_eq_6` in
  `Papers/arxiv_1410_6416/Preliminaries.lean`.
- **Formalized statement**: `Papers.arxiv_1410_6416.eq_6_repaired` proves
  $|K_{M_A}(x)| = M_k / |1 - r_k(x)| \le m_k M_k / (4 \min(\alpha, m_k - \alpha)) \le m_k M_k / 4$,
  providing the same $O(M_k)$ bound used in Eq. (8).

### 3. Eq. (10) (Section 4, Proof of Lemma 4, `main.tex` lines 457–461)

- **Compiled statement**: For $x \in I_N^{k, N}$ and $n \ge M_N$,
  $\int_{I_N} n |K_n(x - t)| \, d\mu(t) \le \sum_{A=0}^{|n|} M_A \int_{I_N} |K_{M_A}(x - t)| \, d\mu(t)$.
- **Note**: The bounded-radix constant $c$ from Eq. (6) is omitted on the right-hand side. On
  the radix-$4$ group ($m \equiv 4$) with $N = 1$, $k = 0$, $x = e_0$, and $n = 12$ ($|12| = 1$),
  the left-hand integral equals $(3/2) / |1 - i|$, whereas the right-hand sum equals $1 / |1 - i|$.
- **Lean counterexample**: `Papers.arxiv_1410_6416.not_eq_9_at_radix_four` in
  `Papers/arxiv_1410_6416/FejerEstimates.lean`.
- **Formalized statement**: `Papers.arxiv_1410_6416.eq_9_repaired` restores the uniform
  bounded-radix constant $c > 0$.

### 4. Eq. (11) (Section 4, Proof of Lemma 4, `main.tex` lines 478–484)

- **Compiled statement**: For $x \in I_N^{k, N}$, $q \in \{N, \dots, |n| - 1\}$, and $n \ge M_N$,
  $\int_{I_N} |K_n(x - t)| \, d\mu(t) \le \frac{c}{n} \sum_{A=0}^{q-1} M_A \int_{I_N} M_k \, d\mu(t)
  \le \frac{c M_k M_q}{n M_N} \le \frac{c M_k}{M_N}$.
- **Note**: The integral is written over all of $I_N$ rather than the coordinate-agreement
  slice $E_q = \{t \in I_N \mid (\forall j \in [N, q),\, t_j = x_j) \land t_q \ne x_q\}$ (which has
  $\mu(E_q) \le M_q^{-1}$), and the $A = q$ summand is omitted. Over all of $I_N$, the intermediate
  bound $c M_k M_q / (n M_N)$ fails uniformly on the Walsh–Paley group ($m \equiv 2$) at $N = 1$,
  $k = 0$, $q = 1$, $x = e_0$: taking $n = q_{A-1} = \sum_{j=0}^{A-1} M_{2j}$ yields
  $n \int_{I_1} |K_n(e_0 - t)| \, d\mu(t) \ge (A - 1) / 8 \to \infty$ as $A \to \infty$.
- **Lean counterexample**: `Papers.arxiv_1410_6416.not_eq_10_at_walsh` in
  `Papers/arxiv_1410_6416/FejerEstimates.lean`.
- **Amended statements**: `Papers.arxiv_1410_6416.eq_10_repaired` establishes the slice bound
  $\int_{E_q} |K_n(x - t)| \, d\mu(t) \le c M_k / n$ for $N \le q$, and
  `Papers.arxiv_1410_6416.eq_11_repaired` establishes the complementary tail-slice bound
  $\int_{E_{\mathrm{tail}}} |K_n(x - t)| \, d\mu(t) \le c M_k / M_N$ on
  $E_{\mathrm{tail}} = \{t \in I_N \mid \forall j \in [N, |n|),\, t_j = x_j\}$; summing over
  $N \le q < |n|$ yields Lemma 4 (`Papers.arxiv_1410_6416.lemma_4_eq`,
  `Papers.arxiv_1410_6416.lemma_4`).

### Additional Formalization Notes

- **Lemma 2 index range (Section 4, `main.tex` lines 384–400)**: The opening sentence writes
  $k \le s < A$, while the coordinate specification immediately below restricts to
  $k = 0, \dots, A - 3$ and $s = k + 2, \dots, A - 1$ (and the proof of Theorem 2 also applies
  Lemma 2 at $l = s + 1$). At $k = s = 0$ on the Walsh–Paley group ($A = 3$, $x = e_0 + e_1$),
  $q_2 |K_{q_2}(x)| = 0 < 1/4$ (`Papers.arxiv_1410_6416.lemma_2_counterexample_self` in
  `Papers/arxiv_1410_6416/AlternatingFejer.lean`), whereas the lower bound holds sharply for all
  $0 \le k < s < A$ (`Papers.arxiv_1410_6416.lemma_2` and
  `Papers.arxiv_1410_6416.lemma_2_of_add_two`).
- **Eq. (8) upper summation limit (Section 4, `main.tex` lines 444–447)**: On $I_N^{k, l}$
  ($k < l < N$), $K_{M_l}(x)$ can be nonzero of order $M_k$, contributing $O(M_k M_l)$ alongside
  $\sum_{A=0}^{l-1} M_A |K_{M_A}(x)|$; because $1 \le l$ and $M_l \le M M_{l-1}$ on bounded
  Vilenkin groups, both inequalities in Eq. (8) hold with a uniform bounded-radix constant $c$
  (`Papers.arxiv_1410_6416.eq_7` in `Papers/arxiv_1410_6416/FejerEstimates.lean`).
- **Maximal operator index domain and single-martingale construction (Section 1, Section 3,
  Section 5, `main.tex` lines 41, 74, 314, 337, 343–365, 568–700)**: Since $\sigma_n f$ is
  defined for $n \in P_+$ (`main.tex` line 235), $\sigma_0 f = 0$, $\log(0 + 1) = 0$, and $\varphi$
  is defined on $P_+$ (`ℕ+`), the suprema in `Vilenkin.logFejerMaxMg`,
  `Papers.arxiv_1410_6416.phiFejerMax`, `Papers.arxiv_1410_6416.phiFejerMaxMg`,
  `Papers.arxiv_1410_6416.theorem_2`, and `Papers.arxiv_1410_6416.corollary_1` are indexed over
  `n : ℕ+`. In the proof of Theorem 2 (`main.tex` lines 652–698), combining a rapidly sparse
  positive weighted series of the scaled blocks $M_{2A_k}(D_{M_{2A_k+1}} - D_{M_{2A_k}})$ yields
  the single martingale $f \in H_{1/2}(G_m)$ asserted by Theorem 2 (the informal proof also prints
  $\varphi(n_k)$ for $\varphi(q_{n_k})$ on line 692 and writes $m_{2l+1}$ for $m_{2l+1} - 1$ on
  lines 676–677).

## Source & Attribution

- **Title**: *On The maximal operators of Vilenkin-Fejér means*
- **Author(s)**: George Tephnadze (Department of Mathematics, Faculty of Exact and Natural
  Sciences, Tbilisi State University)
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication
  and Certification.
- **Source**: https://arxiv.org/abs/1410.6416 (`arXiv:1410.6416v1`); Turk J Math, 37, (2013),
  308–318 (arXiv submission 2014-10-04)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification
  (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see
  https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope & Axioms

- **Scope**: Complete formalization of all definitions, main theorems, auxiliary propositions, and
  the corollary in `main.tex` over `Mathlib`, the `PaperLib.Analysis.Vilenkin` leaf modules
  (`Group`, `System`, `FejerMeanKernel`, `FejerBoundsExt`, `CylinderHardy`, `WeiszCriterion`),
  and transitive `PaperLib.Analysis.Duren.Continuous`:
  - Cylinder slice decompositions Eqs. (2)–(3), the radix-scale Dirichlet kernel formula Eq. (4),
    uniform $L^1$ Fejér boundedness Eq. (5), and dyadic-radix Fejér majorization Eq. (6) (with
    counterexamples and adjusted formulations).
  - Lemma 1 (Weisz's atomic $H_p \to L_p$ criterion), Lemma 2 (alternating even-sum lower bound),
    Lemma 3 (Gát's formula for $K_{M_A}$), and Lemma 4 (uniform $I_N$-integral estimate on off-zero
    blocks $I_N^{k, l}$, together with Eqs. (7)–(12)).
  - Theorem 1 ($H_{1/2}(G_m) \to L_{1/2}(G_m)$ boundedness of
    $\widetilde{\sigma}^* f = \sup_{n \ge 1} |\sigma_n f| / \log^2(n + 1)$).
  - Theorem 2 (existence of a single martingale $f \in H_{1/2}(G_m)$ satisfying
    $\sup_{n \ge 1} \|\sigma_n f / \varphi(n)\|_{L_{1/2}} = \infty$ whenever
    $\varphi : \mathbb{N}_+ \to [1, \infty)$ is nondecreasing and
    $\limsup_{n \to \infty} \log^2(n + 1) / \varphi(n) = \infty$) and Corollary 1 (unboundedness
    of $\sup_{n \ge 1} |\sigma_n f| / \varphi(n)$ from $H_{1/2}(G_m)$ to $L_{1/2}(G_m)$ under the
    same condition).
- **Axioms**: Every theorem and lemma is proved unconditionally under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Source section / result | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Section 2 (Eqs. (2)–(6)), Lemmas 1 & 3, Eq. (7) | `Papers/arxiv_1410_6416/Preliminaries.lean` | `slicePiece`, `sliceBlock`, `offZeroBlock`, `eq_1`–`eq_4`, `lemma_1`, `lemma_3`, `eq_5_repaired`, `eq_6_repaired` |
| Section 4, Lemma 2 ($q_A$ and lower bound) | `Papers/arxiv_1410_6416/AlternatingFejer.lean` | `altEvenSum`, `length_altEvenSum`, `digit_altEvenSum`, `upperTrunc_altEvenSum`, `lemma_2`, `lemma_2_of_add_two`, `lemma_2_counterexample_self` |
| Section 4, Eqs. (8)–(12), Lemma 4 | `Papers/arxiv_1410_6416/FejerEstimates.lean` | `eq_7`, `eq_8`, `not_eq_9_at_radix_four`, `eq_9_repaired`, `not_eq_10_at_walsh`, `eq_10_repaired`, `eq_11_repaired`, `lemma_4_eq`, `lemma_4` |
| Section 3 & Section 5 (Eq. (13)), Theorem 1 | `Papers/arxiv_1410_6416/LogMaximalBoundedness.lean` | `fejerMean_translate`, `logFejerMax_translate`, `logFejerMax_le_of_bound`, `lintegral_logFejerMax_atom_tail_le`, `theorem_1_lintegral`, `theorem_1`, `theorem_1_nonvacuous_altTwoThree` |
| Section 1 (Eq. (1)), Section 3 & Section 5 (Eqs. (14)–(16)), Theorem 2 & Corollary 1 | `Papers/arxiv_1410_6416/CounterexampleUnboundedness.lean` | `phiFejerMax`, `phiFejerMaxMg`, `diffBlock`, `scaledDiffBlock`, `theorem_2_lintegral`, `theorem_2`, `corollary_1_lintegral`, `corollary_1`, `theorem_2_corollary_1_joint_nonvacuous` |
| Umbrella export | `Papers/arxiv-1410.6416.lean` | Re-exports all five modules above |
