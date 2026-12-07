# The field of the Reals and the Random Graph are not Finite-Word Ordinal-Automatic (`arXiv:1410.5197`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Alexander Kartzow, *The field of the Reals and the Random Graph are not Finite-Word Ordinal-Automatic* (`arXiv:1410.5197`).

## Source & Attribution

- **Title**: *The field of the Reals and the Random Graph are not Finite-Word Ordinal-Automatic*
- **Author(s)**: Alexander Kartzow
- **Copyright**: Copyright © 2014 Alexander Kartzow (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1410.5197 (`arXiv:1410.5197v1`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Declarations Reused

- **TauCeti** (`TauCeti.Combinatorics.SimpleGraph.ExtensionProperty`):
  - `TauCeti.radoGraph` — the canonical countable Rado (random) graph.
  - `TauCeti.hasExtensionProperty_radoGraph` — proof that `TauCeti.radoGraph` satisfies the Alice's Restaurant extension property.
  - `SimpleGraph.HasExtensionProperty` / `SimpleGraph.hasExtensionProperty_def`.
- **Mathlib**: `Ordinal`, `Cardinal`, `Cardinal.cof`, `Ordinal.omega0`, `Ordinal.opow`, `FirstOrder.Language`, `FirstOrder.Language.graph`, `SimpleGraph`, `SimpleGraph.structure`, `PartialOrder`, `IsAntichain`, `CommRing`, `IsDomain`, `Field`, `ℝ`, `ZMod 2`, `Real.rpow`.

## Module Structure

All declarations live in `namespace Papers.arxiv_1410_5197` and are re-exported by [`Papers/arxiv_1410_5197.lean`](Papers/arxiv_1410_5197/).

| Module | Summary |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_1410_5197/Defs.lean) | Section 2: cofinality, `ω₁ + ω^ω`, ordinal truncation/coefficients, finite-support `(α)`-words, `OrdinalAutomaton`, `AlphaAutomaticPresentation`, `IsAlphaAutomatic`, `IsAlphaAutomaticRing`, `IsAlphaAutomaticGraph`, indistinguishability, free/maximal-free sets, and growth rate `ν_Fam^Φ`. |
| [`RunConcat.lean`](Papers/arxiv_1410_5197/RunConcat.lean) | Run algebra (`HasRunIn`), constant-word concatenation/looping, limit-set tail stabilization, and ordinal absorption lemmas. |
| [`WellOrder.lean`](Papers/arxiv_1410_5197/WellOrder.lean) | Lemma 3.19 of [HuKaSchl14] (`lem:WellOrder`): finite-support subset automaton (`exists_suppSubset_automaton`) and colexicographic well-order automaton (`exists_wellOrder_automaton`). |
| [`Pumping.lean`](Papers/arxiv_1410_5197/Pumping.lean) | Propositions 3.6 & 3.7 of [HuKaSchl14]: countable (`pumpingLemma_countable`) and uncountable (`pumpingLemma_uncountable`) constant-word pumping lemmas. |
| [`ClosureBasic.lean`](Papers/arxiv_1410_5197/ClosureBasic.lean) | Boolean & relational closure constructions for ordinal automata (`univAutomaton`, `emptyAutomaton`, `interAutomaton`, `unionAutomaton`, `mapAlphabetAutomaton`, `reindexAutomaton`, `eqAutomaton`, `projAutomaton`, `concatAutomaton`). |
| [`OrdDetectors.lean`](Papers/arxiv_1410_5197/OrdDetectors.lean) | Ordinal-level detector automata (`multOmegaPowAutomaton`, `exactOneAutomaton`, `exactOmegaPowAutomaton`, `exists_exactSmallOrd_automaton`). |
| [`Closure.lean`](Papers/arxiv_1410_5197/Closure.lean) | Complementation for `α ≤ ω₁` and `α < ω₁ + ω^ω` (`exists_compl_automaton`), difference and universal projection closure, and injective presentations below `ω₁ + ω^ω` (`exists_injective_presentation`). |
| [`GrowthRateU.lean`](Papers/arxiv_1410_5197/GrowthRateU.lean) | Neighborhoods `U_m(β)`, `U_m(X, δ)`, `U_m^i(X, δ)`, repaired cardinality bound (`card_ordNbhdIter_le`), literal counterexample (`boundsOnU_literal_counterexample`), and word-count bound (`ncard_words_supp_subset_le`). |
| [`GrowthRateAux.lean`](Papers/arxiv_1410_5197/GrowthRateAux.lean) | Constant `K` (`growthK`), empty-support gap pumping Lemma (`pumping_in_empty_supp_gap`, `eq:suppEMpty`), and gap-splicing indistinguishability (`spliceGapWord_indistinguishable`). |
| [`GrowthRateHi.lean`](Papers/arxiv_1410_5197/GrowthRateHi.lean) | High-coefficient prefix decomposition (`hiPrefix`) and Case 1 reduction (`step_case1_large_coeff_gap`). |
| [`GrowthRateStep.lean`](Papers/arxiv_1410_5197/GrowthRateStep.lean) | Full support-reduction step (`exists_step_down_supp_outside_U`), Proposition `prop:RelativeGrowthsOrdinalAutomatic` (`exists_indistinguishable_supp_subset_U`), and support-bounded maximal free sets (`exists_maximalFree_supp_subset_U`). |
| [`GrowthRate.lean`](Papers/arxiv_1410_5197/GrowthRate.lean) | Theorem `thm:GrowthRageOrdinalAutomatic` (`ordinalAutomatic_growthRate_bound`) and literal counterexample (`growthRate_literal_counterexample`). |
| [`ApplicationsGraph.lean`](Papers/arxiv_1410_5197/ApplicationsGraph.lean) | Section 5.1: Rado graph growth rate (`radoGraph_growthRate_eq_two_pow`) and non-`(α)`-automaticity (`radoGraph_not_alphaAutomatic`), plus the Section 5.1 Remark on the Fraïssé random partial order (`exists_randomPoset_on_nat`, `randomPoset_not_alphaAutomatic`). |
| [`ApplicationsDomains.lean`](Papers/arxiv_1410_5197/ApplicationsDomains.lean) | Section 5.2: affine injectivity Lemma (`exists_affine_injOn_of_infinite_domain`), support-growth Proposition (`infinite_alphaAutomatic_domain_support_growth`), both finite-domain counterexamples, and non-`(α)`-automaticity of infinite integral domains, infinite fields, and `(ℝ, +, ·, 0, 1)` (`no_alphaAutomatic_infinite_integralDomain`, `no_alphaAutomatic_infinite_field`, `reals_not_alphaAutomatic`). |
| [`Delhomme.lean`](Papers/arxiv_1410_5197/Delhomme.lean) | Section 4 Proposition (Delhommé 2004): word-automatic (`delhomme_wordAutomatic_growthRate`) and tree-automatic (`delhomme_treeAutomatic_growthRate`) growth-rate bounds, plus a non-degenerate infinite witness (`exists_wordAutomatic_nondegenerate_graph`). |
| [`OptimalityAut.lean`](Papers/arxiv_1410_5197/OptimalityAut.lean) | Section 6 (Part I): `TriAlpha`, triangular domains `D_n`, word sets `T_n`, operations `f_a`/`f_b`, `T_{n+1} = f_a(T_n²) ∪ f_b(T_n²)`, and explicit 14-state `(ω^2)`-automata `triFnAut` with exact recognition (`triFnAut_rel`). |
| [`Optimality.lean`](Papers/arxiv_1410_5197/Optimality.lean) | Section 6 (Part II): maximal free sets (`isMaximalFree_triWords_iff`), exact growth rate (`growthRate_triWords`), superlinear violation (`triWords_growthRate_not_linear`), `(ω^2)`-automaticity witness (`triStructure_is_omegaSqAutomatic`), and non-word-automaticity (`triStructure_not_wordAutomatic`). |

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| §2 Definitions: `(α)`-words, restrictions, automata, runs, convolution, `(α)`-automatic structures, growth rate (`L340-538`) | `FinOrdinalWord`, `FinOrdinalWord.restrict`, `OrdinalAutomaton`, `OrdinalAutomaton.IsRun`, `OrdinalAutomaton.language`, `FinOrdinalWord.convolve`, `AlphaAutomaticPresentation`, `IsAlphaAutomatic`, `Indistinguishable`, `IsFree`, `IsMaximalFree`, `restrictCard`, `growthRateOn`, `growthRate` (`Defs.lean`) |
| §3 Proposition `prop:PumpingLemma` (`L560-568`, Prop. 3.6 of [HuKaSchl14]) | `pumpingLemma_countable` (`Pumping.lean`) |
| §3 Proposition `prop:PumpingLemmaUnc` (`L571-579`, Prop. 3.7 of [HuKaSchl14]) | `pumpingLemma_uncountable` (`Pumping.lean`) |
| §3 Lemma `lem:WellOrder` (`L582-589`, Lemma 3.19 of [HuKaSchl14]) | `exists_wellOrder_automaton`, `exists_suppSubset_automaton` (`WellOrder.lean`) |
| §4 Proposition (`L598-606`, Delhommé 2004) | `delhomme_wordAutomatic_growthRate`, `delhomme_treeAutomatic_growthRate` (`Delhomme.lean`) |
| §4 Definition of `U_m(β)`, `U_m(X, δ)`, `U_m^i(X, δ)` (`L615-649`) | `ordNbhd`, `ordNbhdSet`, `ordNbhdIter`, `ordMaxCoeff`, `ordMaxCoeffFinset`, `ordTruncCard` (`GrowthRateU.lean`) |
| §4 Lemma `lem:BoundsOnU` (`L651-658`) | `card_ordNbhdIter_le`, `boundsOnU_literal_counterexample` (`GrowthRateU.lean`) |
| §4 Proposition `prop:RelativeGrowthsOrdinalAutomatic` (`L686-690`) | `exists_indistinguishable_supp_subset_U`, `exists_maximalFree_supp_subset_U` (`GrowthRateStep.lean`) |
| §4 Lemma `eq:suppEMpty` (`L694-715`) | `pumping_in_empty_supp_gap` (`GrowthRateAux.lean`) |
| §4 Theorem `thm:GrowthRageOrdinalAutomatic` (`L1044-1049`) | `ordinalAutomatic_growthRate_bound`, `growthRate_literal_counterexample` (`GrowthRate.lean`) |
| §5.1 Theorem: Random graph is not `(α)`-automatic (`L1096-1100`) | `radoGraph_growthRate_eq_two_pow`, `hasExtensionProperty_not_alphaAutomatic`, `radoGraph_not_alphaAutomatic` (`ApplicationsGraph.lean`) |
| §5.1 Remark: Random partial order is not `(α)`-automatic (`L1110-1114`) | `HasPosetExtensionProperty`, `exists_randomPoset_on_nat`, `randomPoset_not_alphaAutomatic` (`ApplicationsGraph.lean`) |
| §5.2 Lemma: Injective affine map on finite subsets (`L1138-1144`) | `exists_affine_injOn_of_infinite_domain`, `integralDomain_affine_inj_finite_counterexample` (`ApplicationsDomains.lean`) |
| §5.2 Proposition: Quadratic support growth for `(α)`-automatic integral domains (`L1147-1163`) | `infinite_alphaAutomatic_domain_support_growth`, `integralDomain_support_growth_finite_counterexample` (`ApplicationsDomains.lean`) |
| §5.2 Footnote / [HuKaSchl14]: Injective presentations below `ω₁ + ω^ω` (`L1150-1154`) | `exists_injective_presentation`, `exists_compl_automaton` (`Closure.lean`) |
| §5.2 Corollary: No `(α)`-automatic infinite integral domain, infinite field, or `(ℝ, +, ·, 0, 1)` for `α < ω₁ + ω^ω` (`L1227-1253`) | `no_alphaAutomatic_infinite_integralDomain`, `no_alphaAutomatic_infinite_field`, `reals_not_alphaAutomatic` (`ApplicationsDomains.lean`) |
| §6 Definition & Corollary: Triangular `(ω^2)`-structure, exact growth rate `m · 2^{n+2}`, and non-word-automaticity (`L1270-1328`) | `triDom`, `triWords`, `triFn`, `triFnAut`, `triFnAut_rel`, `triWords_succ`, `isMaximalFree_triWords_iff`, `growthRate_triWords`, `triWords_growthRate_not_linear`, `triStructure_is_omegaSqAutomatic`, `triStructure_not_wordAutomatic` (`OptimalityAut.lean`, `Optimality.lean`) |

## Formalization Notes

During formalization of `arXiv:1410.5197` (`main.tex`), four minor edge-case omissions in the literal statements were identified. Each is harmless to the paper's main theorems; we formalize both a compiling counterexample to the literal statement and the sharp repaired theorem under standard Lean axioms.

1. **Off-by-one factor in Lemma `lem:BoundsOnU` (`main.tex:651-658`, `arXiv:1410.5197`)**:
   - The proof correctly observes that each coefficient of $\omega^j$ ($0 \le j \le m$) in an element of $U_m^i(X, \alpha)$ lies in $\{0, 1, \dots, c_m(X \cup \{\alpha\}) + i m\}$, which has $c_m(X \cup \{\alpha\}) + i m + 1$ possible values rather than $c_m(X \cup \{\alpha\}) + i m$.
   - For $m = 1$, $i = 1$, $X = \emptyset$, and $\alpha = \omega_1 \cdot 2$, we have $c_1(X \cup \{\alpha\}) = 0$ and $d_1(X \cup \{\alpha\}) = 2$, so the literal bound evaluates to $(0 + 1)^2 \cdot (1 + 1) \cdot 2 = 4$, while $U_1^1(\emptyset, \omega_1 \cdot 2)$ contains all $8$ ordinals $\omega_1 \cdot a + \omega \cdot b + c$ ($a, b, c \in \{0, 1\}$).
   - **Formalization**: `Papers.arxiv_1410_5197.boundsOnU_literal_counterexample` (`GrowthRateU.lean`) proves this counterexample ($4 < 8 \le |U_1^1(\emptyset, \omega_1 \cdot 2)|$). The sharp repaired bound $(c_m(X \cup \{\alpha\}) + i m + 1)^{m + 1} \cdot (i m + 1) \cdot d_m(X \cup \{\alpha\})$ is proved in `Papers.arxiv_1410_5197.card_ordNbhdIter_le` (`GrowthRateU.lean`) and suffices unchanged for all downstream results.

2. **Arbitrarily large finite sets in Theorem `thm:GrowthRageOrdinalAutomatic` (`main.tex:1044-1049`, `arXiv:1410.5197`) and the Section 4 Delhommé Proposition (`main.tex:598-606`)**:
   - The standing assumption on $\mathcal{F}$ (`main.tex:501-502`, repeated at `main.tex:1045-1046`) states only that $\mathcal{F}$ is an infinite family of subsets with $\emptyset \in \mathcal{F}$. However, the proof at `main.tex:1060` explicitly picks a finite set $F_0 \in \mathcal{F}$ of cardinality $|F_0| > N$.
   - If $\mathcal{F} = \{\emptyset\} \cup \{\{w\} \mid w \in \mathrm{Bool}^{(\omega)}\}$, then $\mathcal{F}$ is infinite with $\emptyset \in \mathcal{F}$, yet $\mathcal{F}$ contains no set of size $n \ge 2$, so $\nu_{\mathcal{F}}^{\Phi}(n) = \inf \emptyset = \infty$ for all $n \ge 2$, and the inequality $\nu_{\mathcal{F}}^{\Phi}(n) \le n^c$ holds for only finitely many $n \in \mathbb{N}$.
   - **Formalization**: `Papers.arxiv_1410_5197.growthRate_literal_counterexample` (`GrowthRate.lean`) proves this counterexample unconditionally. The sharp repaired theorems `Papers.arxiv_1410_5197.ordinalAutomatic_growthRate_bound` (`GrowthRate.lean`), `Papers.arxiv_1410_5197.delhomme_wordAutomatic_growthRate`, and `Papers.arxiv_1410_5197.delhomme_treeAutomatic_growthRate` (`Delhomme.lean`) assume `∀ N : ℕ, ∃ E ∈ Fam, E.Finite ∧ N < E.ncard` (which holds in every application: all subsets, all antichains, and $\{T_n\}_{n \in \mathbb{N}}$).

3. **Infinitude hypothesis in the Section 5.2 Lemma (`main.tex:1138-1144`, `arXiv:1410.5197`)**:
   - The literal statement quantifies over any integral domain $(D, +, \cdot, 0, 1)$ and finite subset $E \subseteq D$, asserting the existence of $d \in D$ making $(e_1, e_2) \mapsto e_1 d + e_2$ injective on $E \times E$. For a finite field/domain such as $D = \mathbb{Z}/2\mathbb{Z}$ with $E = D$, $|E|^2 = 4 > 2 = |D|$, so no map $E^2 \to D$ can be injective.
   - **Formalization**: `Papers.arxiv_1410_5197.integralDomain_affine_inj_finite_counterexample` (`ApplicationsDomains.lean`) proves the counterexample on `ZMod 2`. The repaired statement `Papers.arxiv_1410_5197.exists_affine_injOn_of_infinite_domain` (`ApplicationsDomains.lean`) adds `[Infinite D]` and is used to prove all Section 5.2 corollaries.

4. **Infinitude hypothesis in the Section 5.2 Proposition (`main.tex:1147-1163`, `arXiv:1410.5197`)**:
   - Likewise, the literal statement quantifies over any $(\alpha)$-automatic integral domain $(D, +, \cdot, 0, 1)$ ($\alpha < \omega_1 + \omega^\omega$) and asserts a constant $m$ such that $|\{d \in D \mid \operatorname{supp}(d) \subseteq U_m(X, \alpha)\}| \ge |\{d \in D \mid \operatorname{supp}(d) \subseteq X\}|^2$ for every finite $X \subseteq \alpha$. On the finite `(1)`-automatic integral domain $D = \mathbb{Z}/2\mathbb{Z}$ (with injective presentation encoding $0, 1$ as length-$1$ words over `Bool`), taking $X = \{0\}$ gives $|\{d \in D \mid \operatorname{supp}(d) \subseteq X\}|^2 = 2^2 = 4 > 2 = |D|$.
   - **Formalization**: `Papers.arxiv_1410_5197.integralDomain_support_growth_finite_counterexample` (`ApplicationsDomains.lean`) constructs an explicit injective `(1)`-automatic presentation of `ZMod 2` and proves that for every $m \in \mathbb{N}$ the literal inequality fails at $X = \{0\}$. The repaired statement `Papers.arxiv_1410_5197.infinite_alphaAutomatic_domain_support_growth` (`ApplicationsDomains.lean`) adds `[Infinite D]`, yielding the Section 5.2 Corollaries (`no_alphaAutomatic_infinite_integralDomain`, `no_alphaAutomatic_infinite_field`, `reals_not_alphaAutomatic`) as stated in `main.tex:1227-1253`.
