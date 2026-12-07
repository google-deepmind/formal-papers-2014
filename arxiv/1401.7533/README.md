# Relaxed Recovery Conditions for OMP/OLS by Exploiting both Coherence and Decay

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:1401.7533` (revised 2015-10-08) in `namespace Papers.arxiv_1401_7533`.

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Relaxed Recovery Conditions for OMP/OLS by Exploiting both Coherence and Decay*
- **Author(s)**: Cédric Herzet, Angélique Drémeau, Charles Soussen
- **Copyright**: Copyright © 2014–2015 Cédric Herzet, Angélique Drémeau, Charles Soussen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1401.7533 (`arXiv:1401.7533v3`); arXiv cs.IT / math.IT (submitted 2014-01-29, revised 2015-10-08)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axioms

Every mathematical definition, algorithm specification, lemma, theorem, and corollary in the staged 2015-10-08 revision of `arXiv:1401.7533` (`muvsdecay_final.tex`) is formalized on shared Euclidean inner-product and matrix carriers (`Matrix m n ℝ`, `EuclideanSpace ℝ m`, `Matrix.colEuclidean`, `Matrix.mutualCoherence`, `Submodule.starProjection`, and `ContinuousLinearMap.moorePenrose`) and proved under standard Lean axioms, with no external megatheorems and no unproved conjecture hypotheses.

- **Standard Lean axioms:** `propext`, `Classical.choice`, `Quot.sound`

Figures 1 and 2 in Section II-A (`Figure1.pdf`, plotting the algebraic curve $2\mu(k - i)/(1 - i\mu)$ at $k = 5$, and `Figure2.pdf`, plotting empirical Monte Carlo frequencies over 2,000 random draws) are illustrative numerical plots rather than separate theorem statements. No mathematical discrepancies were found in `arXiv:1401.7533` (see `## Formalization Notes`).

## Module Map

| Module | Contents & Source Correspondence (`muvsdecay_final.tex`) |
|:--- |:--- |
| `Papers/arxiv_1401_7533/Defs.lean` | Unit-norm dictionaries (`IsUnitNormDictionary`), noisy and noiseless observation models (`linearMeasurement`, `noiselessMeasurement`, `eq:defy`), restricted norms (`l1NormOn`, `l1NormCompl`, `linftyNormOn`), exact support and flatness predicates (`IsSupportedOn`, `IsFlatOn`, `eq:defflatv`), ordered support enumerations (`IsOrderedEnumeration`, `exists_isOrderedEnumeration`, `nextOrderedMag`, `eq:h1`–`eq:h2`, `eq:h1B`–`eq:h2B`), column spans, orthogonal complement projectors with Moore–Penrose link (`orthProjCompl_eq_id_sub_moorePenrose`), residuals, and projected dictionary atoms (`projectedAtom`, `normalizedProjectedAtom`, `oxxAtom`, `sec:Oxx`). |
| `Papers/arxiv_1401_7533/SelectionRule.lean` | One-step greedy rules for OMP (`IsOMPStep`), OLS (`IsOLSStep`), and unified `Oxx` (`IsOxxStep`, `alg:Oxx`), orthogonal residual update (`residual_insert_eq`, `norm_residual_insert_sq`), projected-atom selection equivalence (`isOxxStep_iff_oxxAtom`, `eq:atomselection2`), multi-step traces and `k`-step support recovery (`IsOxxTrace`, `exists_isOxxTrace`, `OxxRecoversSupport`), and parameters `alphaG`, `muG`, `gammaK` (`eq:defgamma`), and `horizonDecayFactor`. |
| `Papers/arxiv_1401_7533/ProjectedAtoms.lean` | Projected-atom squared-norm lower bound and cross-inner-product upper bound under `(Q.card : ℝ) * A.mutualCoherence < 1` (`norm_projectedAtom_sq_ge`, `abs_inner_projectedAtom_le`, `projectedAtom_coherence_bounds`, Lemma 1 / `lemma:laumu`) and unified `α_g`/`μ_g` correlation bounds for OMP and OLS (`oxxAtom_projectedAtom_bounds`, Lemma 2 / `lemma:alphabeta`). |
| `Papers/arxiv_1401_7533/MainStepLemma.lean` | Simplification `muG_eq_of_le_inv_succ` (Lemma 3 / `lemma:alphabetaa`), monotonicity of `1 / (α_g - μ_g)` up to `γ_k` (`inv_alphaG_sub_muG_le_gammaK`) and opposite monotonicity regimes of `horizonDecayFactor`, and the fundamental one-step greedy selection lemma (`oxxStep_mem_sdiff_of_main_ineq`, Lemma 4 / `lem:mainlemma`). |
| `Papers/arxiv_1401_7533/SufficientConditions.lean` | One-step and multi-step uniform successful termination (`oxxStep_mem_sdiff_of_coherence_lt`, `oxx_uniform_termination`, `eq:partialmucondition`), coherence relaxation beyond `1 / (2k - 1)` for non-flat sparse vectors (`exists_relaxed_coherence_of_not_flat`, Theorem 1 / `eq:relaxation_theorem`), noisy compressible `k`-step recovery (`oxx_noisy_decay_recovery`, Theorem 5 / `th:noisymainresult`; `oxx_noisy_coherence_recovery`, Theorem 4 / `corr:SRCnoisy`; `oxx_noisy_sparse_uniform_recovery`, `eq:condnoisystd1`–`eq:condnoisystd2`), and noiseless horizon-1 and dyadic decay recovery (`oxx_noiseless_decay_recovery`, Theorem 2 direct / `th:mainresult2`; `oxx_dyadic_decay_recovery`, Corollary 1 / `cor:kstepsuccess`). |
| `Papers/arxiv_1401_7533/PartialRecovery.lean` | Top-`p` unselected index set (`topUnselected`), partial support recovery and successful termination in both `μ < 1 / k` (`oxx_partial_recovery_of_lt_inv_k`) and `1 / k ≤ μ < 1 / (g + r)` (`oxx_partial_recovery_of_ge_inv_k`) regimes (Theorem 3 / `th:mainresult3`), first-`p`-steps support selection (`oxx_first_p_steps_in_support`, Corollary 2 / `corr:partial_recovery`), and top-`p` component selection (`oxx_until_top_p_selected`, Corollary 3 / `corr:partial_recovery2`). |
| `Papers/arxiv_1401_7533/EquiangularDictionary.lean` | Rank-one all-ones projector (`allOnesProj`), equiangular Gram matrix (`equiangularGram`), symmetric PSD square-root dictionary (`equiangularDict`, `eq:dicodef`–`eq:prod_scal_atomes`) with unit-norm columns and mutual coherence `μ`, and exact attainment of `α_g` and `-μ_g` (`equiangularDict_inner_oxxAtom_self`, `equiangularDict_inner_oxxAtom_ne`, Lemma 5 / `lem:equiv_alphag_mu`). |
| `Papers/arxiv_1401_7533/ConverseTightness.lean` | Boundary horizon-1 decay signals (`IsBoundaryDecayVector`, `boundaryDecayVec`, `eq:thevampireslayer`), deterministic greedy prefix selection and `j`-th step tie-breaking ambiguity (`boundaryDecayVector_greedy_selection`, Lemma 6 / `lem:goodatomselecCN`), worst-case tightness of `μ < 1 / k` and each horizon-1 decay inequality (`oxx_converse_coherence_tight`, `oxx_converse_decay_tight`, Theorem 2 converse / `th:mainresult2`), and concrete `4 × 4` relaxed-regime non-vacuity witness (`exists_relaxed_horizon_witness_finFour`). |
