# Common Coupled Fixed Point Theorems for Maps in a $T_0$-ultra-quasi-metric Space (`arXiv:1412.1362v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Common Coupled Fixed Point Theorems for Maps in a $T_0$-ultra-quasi-metric Space*
- **Author(s)**: Collins Amburo Agyingi, Yaé Ulrich Gaba
- **Copyright**: Copyright © 2014 Collins Amburo Agyingi, Yaé Ulrich Gaba (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1412.1362 (`arXiv:1412.1362`, version `arXiv:1412.1362v1`); Scientific Journal of Mathematics Research, April 2014, Volume 4, Issue 2, PP.13-19
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axiom Summary

This formalization covers all definitions, propositions, theorems, corollaries, and examples from Section 2 through Section 4 of `main.tex` (`arXiv:1412.1362v1`). Every declaration in this formalization (both in `Papers/arxiv_1412_1362/` and its upstream `PaperLib.Topology.MetricSpace.QuasiMetric.*` prerequisites) is proved exclusively under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

Because several main theorem statements and intermediate proof steps in `arXiv:1412.1362v1` require strengthened or repaired hypotheses as written, those results are formalized in sharpened/repaired form alongside compiling counterexamples verifying each original discrepancy (detailed in [Formalization Notes](#formalization-notes)):
1. Replacing the vacuous asymmetric guard $0 < \min\{d(x, y), d(y, x)\}$ by $x \ne y$ (and noting the exact coincidence-point form of the auxiliary separation inequality).
2. Assuming $q$-spherical completeness of the restricted subspace $(f(X), d|_{f(X)})$ (which follows automatically when $f$ is surjective, though not from $T(X) \subseteq f(X)$ and $q$-spherical completeness of $X$ alone).
3. Restricting uniqueness claims in Agyingi's multi-valued fixed point theorem to existence (as multi-valued fixed points need not be unique).
4. Replacing the paper's invalid intermediate symmetrized radius-attainment proof step (`main.tex:277, 312`, refuted in `Errata.lean`) with a maximal strictly-increasing double-ball chain proof (`MultiValuedFixedPt.lean`) so the repaired multi-valued fixed point, coincidence, and Jungck theorems hold without `IsSymmAttainableRadius`, and clarifying $T_0$ separation on $S_{\mathrm{cl}}$ rather than all of $2^X_j$.

## Module Map

### Supporting `PaperLib` Modules

- `PaperLib.Topology.MetricSpace.QuasiMetric.Basic` / `PaperLib.Topology.MetricSpace.QuasiMetric.HyperconvexHull`: closed balls `PaperLib.Metric.closedForwardBall`, `PaperLib.Metric.closedBackwardBall`, and bicompleteness `PaperLib.Metric.IsBicomplete`.
- `PaperLib.Topology.MetricSpace.QuasiMetric.UltraQuasiMetric`: `PaperLib.Metric.IsUltraQuasiPseudometric`, `PaperLib.Metric.IsT0UltraQuasiMetric`, `PaperLib.Metric.IsSupContinuous`, `PaperLib.Metric.IsMixedBinaryIntersection`, `PaperLib.Metric.IsQSphericallyComplete` (including Künzi–Otafudu Lemma 9 and Propositions 2–3), and Bonsangue's space `PaperLib.Metric.bonsangueDist` on $\mathbb{R}_{\ge 0}$.
- `PaperLib.Topology.MetricSpace.QuasiMetric.QuasiHausdorff`: point-set distances `PaperLib.Metric.distPtSet` and `PaperLib.Metric.distSetPt`, joincompact subsets `PaperLib.Metric.IsJoinCompact` / `PaperLib.Metric.JoinCompacts` ($2^X_j$), join-biclosed subsets `PaperLib.Metric.IsJoinBiClosed` / `PaperLib.Metric.JoinBiClosedCompacts` ($S_{\mathrm{cl}}$), Hausdorff ultra-quasi-pseudometric `PaperLib.Metric.quasiHausdorffDist`, Künzi–Ryser $T_0$-separation on $S_{\mathrm{cl}}$, and failure of $T_0$-separation on `JoinCompacts bonsangueDist`.

### Paper Modules (`Papers.arxiv_1412_1362`)

| Module | Contents | Source Reference |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_1412_1362/Defs.lean) | Contraction predicates (`IsSingleJungckContraction`, `IsFiveTermJungckContraction`, `IsMultiAgyingiContraction`, `IsMultiJungckContraction`), literal `0 < min` predicates, coincidental commutativity, `IsRaoSeparationCondition`, `IsRaoCoincidenceSeparation`, `IsSymmAttainableRadius` | `main.tex:99, 105-108, 202-210, 238, 241, 247-255, 277, 312` |
| [SingleValued.lean](Papers/arxiv_1412_1362/SingleValued.lean) | Repaired single-valued coincidence, common fixed point, and uniqueness theorems; five-term and $f = \mathrm{id}$ corollaries; non-vacuity witness `singleValued_hypotheses_nonvacuous` | `main.tex:93-95, 101-213` |
| [MultiValuedFixedPt.lean](Papers/arxiv_1412_1362/MultiValuedFixedPt.lean) | Agyingi's multi-valued fixed point existence theorem (`multivalued_agyingi_fixedPt_repaired`) without `IsSymmAttainableRadius` | `main.tex:237-239, 364` |
| [MultiValued.lean](Papers/arxiv_1412_1362/MultiValued.lean) | Repaired multi-valued coincidence, common fixed point, and uniqueness theorems; surjective specialization; non-vacuity witness `multiValued_hypotheses_nonvacuous` | `main.tex:243-362` |
| [Errata.lean](Papers/arxiv_1412_1362/Errata.lean) | Compiling counterexamples and structural disproofs for every discrepancy in [Formalization Notes](#formalization-notes) | `main.tex:93-95, 101-139, 201-205, 233-255, 273-360` |

### Compiled Source Correspondence

| Compiled TeX Item | Source Span | Lean Declaration(s) |
| :--- | :--- | :--- |
| Definition 2.1 | `main.tex:52-63` | `PaperLib.Metric.IsUltraQuasiPseudometric`, `PaperLib.Metric.IsT0UltraQuasiMetric`, `PaperLib.Metric.instIsUltrametricDistSymmetrized` |
| Example 2.2 | `main.tex:65-67` | `PaperLib.Metric.bonsangueDist`, `PaperLib.Metric.symmetrizeDist_bonsangueDist_eq`, `PaperLib.Metric.isQSphericallyComplete_bonsangueDist` |
| Definition 2.3 | `main.tex:69-71` | `PaperLib.Metric.IsSupContinuous`, `PaperLib.Metric.closedForwardBall`, `PaperLib.Metric.closedBackwardBall` |
| Lemma 2.4 | `main.tex:73` | `PaperLib.Metric.closedForwardBall_inter_closedBackwardBall_nonempty_iff` |
| Definition 2.5 | `main.tex:75` | `PaperLib.Metric.IsMixedBinaryIntersection` |
| Definition 2.6 | `main.tex:77` | `PaperLib.Metric.IsQSphericallyComplete` |
| Proposition 2.7 | `main.tex:81-85` | `PaperLib.Metric.isQSphericallyComplete_dualPremetric_iff`, `PaperLib.Metric.IsQSphericallyComplete.sphericallyCompleteSpace_symmetrized` |
| Definition 2.8 | `main.tex:87` | `PaperLib.Metric.IsBicomplete`, `PaperLib.Metric.isBicomplete_iff_isWeakComplete` |
| Proposition 2.9 | `main.tex:89` | `PaperLib.Metric.IsQSphericallyComplete.isBicomplete` |
| Theorem 2.10 | `main.tex:93-95` | `Papers.arxiv_1412_1362.theorem1_agyingi_and_corollary_id` (literal guard refuted in `erratum_min_guard_fixedPt_false`, `erratum_min_guard_unique_false`) |
| Definition 3.1 | `main.tex:99` | `Papers.arxiv_1412_1362.CoincidentallyCommuteAt` |
| Theorem 3.2 (Eqs. (1)–(2)) | `main.tex:101-199` | `Papers.arxiv_1412_1362.mainresult_repaired`, `mainresult_of_surjective`, `coincidence_of_singleJungck`, `commonFixedPt_and_unique_of_coincidence` |
| Corollary 3.3 (Eq. (5)) | `main.tex:201-211` | `Papers.arxiv_1412_1362.IsFiveTermJungckContraction.isSingleJungckContraction`, `corollary_fiveTerm`, `corollary_fiveTerm_of_surjective` |
| Corollary 3.4 | `main.tex:213` | `Papers.arxiv_1412_1362.theorem1_agyingi_and_corollary_id` |
| Definition 4.1 | `main.tex:223-233` | `PaperLib.Metric.distPtSet`, `distSetPt`, `quasiHausdorffDist`, `JoinCompacts`, `JoinBiClosedCompacts` (`erratum_joinCompacts_not_t0`) |
| Theorem 4.2 | `main.tex:237-239` | `Papers.arxiv_1412_1362.multivalued_agyingi_fixedPt_repaired` (non-uniqueness in `erratum_agyingi_multi_nonunique`) |
| Definition 4.3 | `main.tex:241` | `Papers.arxiv_1412_1362.IsMultiCoincidentallyCommutingAt` |
| Theorem 4.4 (Eqs. (6)–(9)) | `main.tex:243-362` | `Papers.arxiv_1412_1362.multivalued_jungck_repaired`, `multivalued_jungck_of_surjective`, `multivalued_coincidence_repaired`, `multivalued_commonFixedPt_and_unique_of_coincidence` |
| Remark 4.5 | `main.tex:364` | `Papers.arxiv_1412_1362.multivalued_agyingi_fixedPt_repaired` |

## Formalization Notes

This section records mathematical statement discrepancies and unproved proof steps identified in `main.tex` (`arXiv:1412.1362v1`), together with the corresponding compiling counterexamples in [Errata.lean](Papers/arxiv_1412_1362/Errata.lean) and repairs in [SingleValued.lean](Papers/arxiv_1412_1362/SingleValued.lean) and [MultiValued.lean](Papers/arxiv_1412_1362/MultiValued.lean).

1. **Vacuous `0 < min{d(x, y), d(y, x)}` guard (`main.tex:95, 108, 205, 250`)**
   - *Source claim*: Theorem 2.10 (`main.tex:93-95`), Theorem 3.2 (`main.tex:101-110`), Corollary 3.3 / Equation (5) (`main.tex:201-205`), and Theorem 4.4 (`main.tex:243-250`) restrict the contraction inequalities to pairs satisfying $0 < \min\{d(x, y), d(y, x)\}$.
   - *Discrepancy*: On an asymmetric $T_0$-ultra-quasi-metric space, one frequently has $\min\{d(x, y), d(y, x)\} = 0$ for all $x, y \in X$ (for instance on Bonsangue's $q$-spherically complete space $(\mathbb{R}_{\ge 0}, n)$ in Example 2.2, `main.tex:65`, where $n(x, y) = 0$ whenever $x \le y$). The literal condition then holds vacuously for every map, allowing fixed-point-free maps and distinct common fixed points.
   - *Verification & repair*: `erratum_min_guard_fixedPt_false` exhibits $T(x) = 1$ at $x = 0$ and $0$ otherwise (with $f = \mathrm{id}$) on $(\mathbb{R}_{\ge 0}, n)$ with no coincidence or fixed point, and `erratum_min_guard_unique_false` exhibits $f = T = \mathrm{id}$ with distinct common fixed points $0 \ne 1$. In `SingleValued.lean` and `MultiValued.lean`, the guard is strengthened to $x \ne y$ (`IsSingleJungckContraction`, `IsFiveTermJungckContraction`, `IsMultiJungckContraction`), matching the intended non-diagonal condition used in the uniqueness and Zorn-maximality steps.

2. **Range $q$-spherical completeness (`main.tex:101-103, 125-126, 244-245, 272-273`)**
   - *Source claim*: Theorems 3.2 and 4.4 assume only that $(X, d)$ is $q$-spherically complete and $T(X) \subseteq f(X)$ (respectively $Tx \subseteq f(X)$), and the proofs at `main.tex:125-126` and `main.tex:272-273` assert that a nonempty intersection $C = \bigcap C^a$ in $X$ meets $f(X)$.
   - *Discrepancy*: Even when $f(X)$ is $d^s$-closed (hence bicomplete in $X$) and the contraction holds for all $x \ne y$, $(f(X), d|_{f(X)})$ need not be $q$-spherically complete, so $C \cap f(X)$ may be empty and no coincidence point need exist.
   - *Verification & repair*: `erratum_range_not_qsc_no_coincidence` takes $(X, d) = (\mathbb{R}_{\ge 0}, n)$, $f(x) = 2$ for $x \le 1$ and $f(x) = x$ for $x > 1$, and $T(x) = (1 + f(x))/2$, showing that $f(X) = \{2\} \cup (1, \infty)$ is $d^s$-closed and all remaining single- and multi-valued hypotheses hold (including `IsFiveTermJungckContraction` and `IsSymmAttainableRadius`), yet $Tx \ne fx$ for every $x$. The repaired theorems assume `IsQSphericallyComplete (restrictQuasiMetric d (Set.range f))` directly (and `mainresult_of_surjective` / `multivalued_jungck_of_surjective` derive it when $f$ is surjective). Note also that `main.tex:133-139` attempts to prove $C_d(fb, \alpha_b) \subseteq C_d(fa, \alpha_a)$ without applying Equation (2); `singleBall_subset_of_mem` supplies the direct proof using Equation (2).

3. **Non-uniqueness in Agyingi's multi-valued fixed point theorem (Theorem 4.2, `main.tex:237-239`)**
   - *Source claim*: Theorem 4.2 (`main.tex:237-239`) states that a multi-valued contraction $T : X \to 2^X_j$ satisfying $H(Tx, Ty) < \max\{d(x, y), d(Tx, x), d(y, Ty)\}$ for all $x \ne y$ has a *unique* fixed point $x \in Tx$.
   - *Discrepancy*: Uniqueness fails even when $T$ maps into $S_{\mathrm{cl}} \cap 2^X_j$: a constant multi-valued map $T(x) = A$ with $|A| \ge 2$ satisfies $H(Tx, Ty) = 0$ and has positive right-hand side whenever $x \ne y$, yet every element of $A$ is a fixed point.
   - *Verification & repair*: `erratum_agyingi_multi_nonunique` constructs a 4-point $q$-spherically complete $T_0$-ultra-quasi-metric space `(Fin 4, d4)` and $A = \{1, 2\} \in S_{\mathrm{cl}} \cap 2^X_j$ with $1 \in T 1$ and $2 \in T 2$. `multivalued_agyingi_fixedPt_repaired` in [MultiValuedFixedPt.lean](Papers/arxiv_1412_1362/MultiValuedFixedPt.lean) formalizes the existence conclusion without extra radius-attainment hypotheses.

4. **Section 4 hyperspace separation, radius attainment, conclusion typo, and separation condition (`main.tex:233, 254, 264, 277, 312, 360`)**
   - *4a. $T_0$ separation on $2^X_j$ (Definition 4.1, `main.tex:233`)*: `main.tex:233` refers to $H$ on all nonempty joincompact subsets $2^X_j$ as a $T_0$-ultra-quasi-metric (`JoinCompacts`), whereas $T_0$ separation holds on $S_{\mathrm{cl}}$ (`JoinBiClosedCompacts`) and fails on $2^X_j$. Verified on $(\mathbb{R}_{\ge 0}, n)$ by `erratum_joinCompacts_not_t0` with $K_1 = \{0, 2\}$ and $K_2 = \{0, 1, 2\}$.
   - *4b. Symmetrized radius attainment in the proof of Theorem 4.4 (`main.tex:264, 277, 312`)*: The proof claims that for $A \in 2^X_j$ there exists $u \in A$ with $d^s(x, u) \le \max\{d(A, x), d(x, A)\}$ (also writing radius $d(fa, Ta)$ instead of $\beta_a$ in `main.tex:264`). In asymmetric $T_0$-ultra-quasi-metric spaces, $d(x, A)$ and $d(A, x)$ can be attained at distinct points of $A$, causing $d^s(x, u) > \max\{d(A, x), d(x, A)\}$ for every $u \in A$. Verified both on $2^X_j$ in Bonsangue's space (`erratum_symm_attainment_bonsangue_false`, $A = \{0, 2\}$, $x = 1$) and on $S_{\mathrm{cl}}$ in a 7-point $q$-spherically complete space (`erratum_symm_attainment_scl_false`, $A = \{3, 5\}$, $x = 2$). While this intermediate proof step fails in asymmetric spaces, `MultiValuedFixedPt.lean` and `MultiValued.lean` prove `multivalued_agyingi_fixedPt_repaired`, `multivalued_coincidence_repaired`, and `multivalued_jungck_repaired` **without** `IsSymmAttainableRadius` (using a maximal strictly-increasing double-ball chain and tail-limit compactness argument instead).
   - *4c. Concluding equality $z = f^2 z$ (Theorem 4.4 proof, `main.tex:360`)*: `main.tex:360` concludes "Thus $z = f^2 z$ is the unique common fixed point of $f$ and $T$", whereas the argument in `main.tex:330-359` only proves $f z = f^2 z \in T(f z)$ without proving $f z = z$. Under the literal $0 < \min$ guard, `erratum_typo_z_eq_ffz_false` exhibits a 2-point $q$-spherically complete space `(Fin 2, d2)` with $f(x) = 1$, $T(x) = \{1\}$, and $z = 0$ satisfying all hypotheses and $f 0 \in T 0$, yet $0 \ne f(f 0) = 1$. Once Equation (7) holds for $x \ne y$, `multivalued_commonFixedPt_and_unique_of_coincidence` proves $f z = z = f(f z) \in T(f z)$.
   - *4d. Over-quantification in Equation (8) (Theorem 4.4, `main.tex:254`)*: In Equation (8), $d^s(f u, f x) \le \min\{H(T u, T f y), H(T f y, T u)\}$ is quantified over all $u \in X$ whenever $f x \in T y$. Combined with the repaired contraction Equation (7) ($x \ne y$) and a coincidentally commuting coincidence point $f z \in T z$, `erratum_rao_contraction_forces_subsingleton` proves that $X$ is forced to be a subsingleton ($|X| \le 1$). Restricting Equation (8) to coincidence pairs $f x \in T x$ and $f u \in T u$ (`IsRaoCoincidenceSeparation`) suffices for both `f(fz) = fz` and uniqueness while admitting genuine infinite asymmetric examples (`multiValued_hypotheses_nonvacuous`).
