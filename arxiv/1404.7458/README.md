# Automata in SageMath — Combinatorics Meets Theoretical Computer Science (`arXiv:1404.7458v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete AI-generated Lean 4 formalization of Clemens Heuberger, Daniel Krenn, and Sara Kropf,
*Automata in SageMath---Combinatorics meets Theoretical Computer Science*
([arXiv:1404.7458v4](https://arxiv.org/abs/1404.7458),
DOI [10.46298/dmtcs.1352](https://doi.org/10.46298/dmtcs.1352), *Discrete Mathematics &
Theoretical Computer Science*, Vol. 18 no. 3, 2016).

## Overview

The paper develops the theory and concrete finite-state constructions connecting regular
languages, deterministic and non-deterministic automata, subsequential transducers, and the
combinatorial and asymptotic analysis of redundant binary digit expansions:

1. **Prelude and Non-Adjacent Form (Sections 0 and 2)**: Signed binary expansions over
   `{-1, 0, 1}`, Reitwiesner's existence and uniqueness theorem for the canonical Non-Adjacent
   Form (NAF), regular-expression and deterministic/non-deterministic automaton characterizations
   of NAF words, Myhill–Nerode minimization, exponential state blowup under powerset
   determinization, and matrix-power word counting (`(4 / 3) * 2^n - (1 / 3) * (-1)^n`).
2. **Transducer Constructions of the NAF (Section 3)**: Three equivalent subsequential
   transducers computing the NAF (manual carry rules, algorithmic carry transition function on
   `{-1, 0, 1}`, and `3n - n` subtraction via `Triple × Id`), Bellman–Ford shortest-path proof
   of minimum Hamming weight among all signed-binary representations of an integer, and the
   Chang–Tsao-Wu theorem.
3. **The `3/2`–`1/2`-Non-Adjacent Form (Section 4)**: Modular construction of the 9-state
   transducer computing the digitwise difference of the NAFs of `3n / 2` and `n / 2` over
   `{-2, -1, 0, 1, 2}`, its minimal 17-state recognition DFA and cyclotomic word-count formula,
   Choffrut onward simplification of the composed Hamming-weight transducer, bivariate
   polynomial transition matrices, Markov stationary distribution, asymptotic expectation
   `(5 / 9) * k + O(1)` and variance `(44 / 243) * k + O(1)`, and comparison against standard
   binary (`(1 / 2) * k`) and classical NAF (`(1 / 3) * k + O(1)`).

## Module Map

- `Papers/arxiv_1404_7458.lean`: Root umbrella module re-exporting all seven submodules.
- `Papers/arxiv_1404_7458/DigitExpansions.lean`: Finite digit alphabets `BitDigit`, `SignedBit`,
  and `ExtendedBit`; base-2 integer and shifted dyadic evaluations `evalBase2` and
  `evalShiftedBase2`; Hamming weights; Section 0.1 Prelude identities and `14` examples; and
  Reitwiesner's `existsUnique_canonicalNAF`.
- `Papers/arxiv_1404_7458/AutomataLanguages.lean`: Partial and complete DFAs (`PartialDFA`,
  `fig1Automaton`), Section 2.1 regular expression `nafRegex` and minimal 3-state DFA
  `nafCompleteDFA`, Section 2.2 Boolean/NFA constructions (`containsWordNFA`, `nafLanguage2DFA`,
  `nafLanguage3DFA`) and `2^m` determinization blowup (`nthFromEndNFA`), and Section 2.3 matrix
  word counting (`card_nafWords_length_eq_closed_form`).
- `Papers/arxiv_1404_7458/Transducers.lean`: Deterministic and subsequential transducers
  (`DetTransducer`, `SubseqTransducer`), `DetTransducer.withFinalWordOut`, synchronous
  `SubseqTransducer.cartesianProduct` (`zipPadNone`), `SubseqTransducer.comp`, Choffrut onward
  prefix pushing (`SubseqTransducer.pushPrefixes`), and non-uniqueness of minimal subsequential
  transducers (`exists_nonisomorphic_minimal_subseqTransducers`).
- `Papers/arxiv_1404_7458/NAFTransducers.lean`: Manual (`nafSubseq`), algorithmic
  (`nafAlgoSubseq`, 6-state `nafAllSubseq`), and subtractive (`tripleSubseq`, `combined3nN`,
  `naf3Subseq`) NAF transducers; Bellman–Ford weight optimality
  (`hammingWeight_intToCanonicalNAF_le`); and the Chang–Tsao-Wu theorem
  (`naf3Subseq_chang_tsao_wu`).
- `Papers/arxiv_1404_7458/ThreeHalfNAF.lean`: Modular construction (`threeHalfNAFComposed`) and
  explicit 9-state realization (`threeHalfNAFTransducer`, Figure 5) of the `3/2`–`1/2`-NAF,
  minimal 17-state output-projection DFA (`threeHalfNAFDFA`, `accepts_threeHalfNAFDFA`,
  `isMinimalDFA_threeHalfNAFDFA`), 7th-order linear recurrence and cyclotomic closed-form word
  count (`threeHalfNAFWordCount_eq_cyclotomic_closed_form`,
  `threeHalfNAFWordCount_eq_complex_exp_closed_form`), and Choffrut simplification
  (`simplifiedWeightThreeHalfNAF`).
- `Papers/arxiv_1404_7458/AdjacencyMarkov.lean`: Bivariate polynomial transition matrix
  (`bivariateTransitionMatrix`, `section46AdjacencyMatrix`), PGF matrix power identity
  (`bivariate_pgf_matrix_pow`), doubly stochastic Markov matrix `probTransitionMatrix`, 6-step
  contraction (`probTransitionMatrix_pow_six`), unique normalized stationary distribution
  (`stationaryVec_unique_left_eigenvector`), and derivative density `5 / 9`
  (`derivative_section46AdjacencyMatrix_density`).
- `Papers/arxiv_1404_7458/AsymptoticMoments.lean`: Rational Poisson potentials and uniform
  moment asymptotics on `{0, 1}^k` (`expectedThreeHalfNAFWeight_second_order_bound`,
  `expectedThreeHalfNAFWeight_isBigO`, `varianceThreeHalfNAFWeight_bound_and_isBigO`,
  `covarianceThreeHalfNAFInput_bound_and_isBigO`), exact moments of binary and classical NAF
  expansions (`expectedBinaryWeight_and_variance_eq`, `expectedNAFWeight_closed_form_and_isBigO`),
  equivalence of `absSignedTransducer` and `weightSignedTransducer`, and the main comparison
  theorem (`section48_hamming_weight_comparison`).

## Main Results

- `Papers.arxiv_1404_7458.existsUnique_canonicalNAF`: Every integer `n : ℤ` admits a unique
  canonical Non-Adjacent Form over `{-1, 0, 1}` with no adjacent nonzero digits and no trailing
  zero digit.
- `Papers.arxiv_1404_7458.matches_nafRegex_iff_isNAFWord` and
  `Papers.arxiv_1404_7458.isMinimalDFA_nafCompleteDFA`: Equivalence of NAF words with the
  regular expression `(0 + 10 + (-1)0)* (1 + (-1) + ε)` and minimality of the 3-state complete
  recognition DFA.
- `Papers.arxiv_1404_7458.card_dfa_ge_two_pow_of_accepts_nthFromEndNFA`: Explicit `(m + 1)`-state
  NFA family whose minimal equivalent complete DFA has at least `2^m` states.
- `Papers.arxiv_1404_7458.card_nafWords_length_eq_closed_form`: Number of NAF words of length
  `n` equals `(4 / 3) * 2^n - (1 / 3) * (-1)^n`.
- `Papers.arxiv_1404_7458.hammingWeight_intToCanonicalNAF_le`: Bellman–Ford shortest-path
  optimality proving that the canonical NAF minimizes Hamming weight among all signed-binary
  expansions evaluating to `n`.
- `Papers.arxiv_1404_7458.naf3Subseq_chang_tsao_wu`: Subtracting the binary expansion of `n`
  from that of `3n` produces a valid NAF evaluating to `2n` (hence `n` at digit shift `2^(-1)`).
- `Papers.arxiv_1404_7458.evalExtendedBits_threeHalfNAFTransducer`: The 9-state transducer `T`
  is simulation-equivalent to `Minus(NAF3(Triple) × NAF3)` and evaluates to `n` at digit shift
  `2^(-2)`.
- `Papers.arxiv_1404_7458.accepts_threeHalfNAFDFA`,
  `Papers.arxiv_1404_7458.isMinimalDFA_threeHalfNAFDFA`, and
  `Papers.arxiv_1404_7458.threeHalfNAFWordCount_eq_complex_exp_closed_form`: The 17-state DFA
  `R` recognizes the exact output language of `T`, is Myhill–Nerode minimal, and counts accepted
  length-`n` words via the closed form in `ℚ(ζ₃)` (`ζ = exp(2πi / 3)`).
- `Papers.arxiv_1404_7458.stationaryVec_unique_left_eigenvector` and
  `Papers.arxiv_1404_7458.derivative_section46AdjacencyMatrix_density`: Uniqueness of the
  stationary distribution `(1 / 9, ..., 1 / 9)` of `A(1)` and stationary output density `5 / 9`.
- `Papers.arxiv_1404_7458.expectedThreeHalfNAFWeight_second_order_bound`,
  `Papers.arxiv_1404_7458.varianceThreeHalfNAFWeight_bound_and_isBigO`, and
  `Papers.arxiv_1404_7458.section48_hamming_weight_comparison`: Constructive Poisson-potential
  proofs of `E[wt(T(w))] = (5 / 9) * k + O(1)` (with sharp constant `23 / 27 + O(2^(-k))`),
  `Var(wt(T(w))) = (44 / 243) * k + O(1)`, `Cov = O(1)`, and strict finite-length dominance
  `expectedNAFWeight k < expectedBinaryWeight k < expectedThreeHalfNAFWeight k` for all `k ≥ 3`.

## Formalization Notes

### Digit Ordering and Shifted Positional Value

Following Section 2 of the paper, finite-state machines process expansions least-significant
digit first (`[d₀, d₁, ..., d_{m-1}]` evaluates to `∑ i, dᵢ · 2ⁱ`). Subtracting binary expansions
of `3n` and `n` shifts the output by `2⁻¹` (`evalShiftedBase2 1`), and subtracting the resulting
NAFs of `3n / 2` and `n / 2` shifts the output of `threeHalfNAFTransducer` by `2⁻²`
(`evalShiftedBase2 2`), matching the paper's explanation on `14` (`[0, 0, 2, 0, 1, -1, 1]`).

### Constructive Spectral Contraction and Martingale Potentials

All asymptotic mean, variance, and covariance theorems in Sections 4.6–4.8 are proved without
external spectral or Perron–Frobenius axioms. Instead, we establish the exact 6-step matrix
identity `probTransitionMatrix ^ 6 = (1 / 64) • 1 + (7 / 64) • Ones` over `ℚ` together with
explicit rational solutions to the Poisson equations `(I - P) g = f - μ • 1`, yielding explicit
uniform error bounds valid for every finite input length `k : ℕ` as well as Mathlib
`Asymptotics.IsBigO` statements at `Filter.atTop`.

## Source & Attribution

Source paper attribution (CC BY 4.0, adapted work):

- **Title**: *Automata in SageMath---Combinatorics meets Theoretical Computer Science*
- **Author(s)**: Clemens Heuberger, Daniel Krenn, Sara Kropf
- **Copyright**: Copyright © 2016 by the authors (Clemens Heuberger, Daniel Krenn, Sara Kropf;
  retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/1404.7458](https://arxiv.org/abs/1404.7458)
  (`arXiv:1404.7458v4`); DOI: [https://doi.org/10.46298/dmtcs.1352](https://doi.org/10.46298/dmtcs.1352);
  *Discrete Mathematics & Theoretical Computer Science*, Vol. 18 no. 3, Analysis of Algorithms
  (May 10, 2016), dmtcs:1352.
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/)
  ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated Lean 4 formalization adapted from the source paper (`arXiv:1404.7458v4`) as part of
  Formal Papers; no endorsement by or affiliation with the original authors or copyright holders is
  implied.
