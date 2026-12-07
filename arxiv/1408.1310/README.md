# Maximum-Likelihood Soft-Decision Decoding for Binary Linear Block Codes Based on Their Supercodes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Yunghsiang S. Han, Hung-Ta Pai, Po-Ning Chen, and Ting-Yi Wu**,
*Maximum-likelihood Soft-decision Decoding for Binary Linear Block Codes Based on Their Supercodes*
(`arXiv:1408.1310v1`, [https://arxiv.org/abs/1408.1310](https://arxiv.org/abs/1408.1310)).

## Overview

Given an `(n, k)` binary linear block code `C` with parity-check matrix decomposed as
`H = [H̄; P]`, where `H̄` defines an `(n, k̄)` supercode `C̄ ⊇ C` (`k̄ > k`), the paper develops
a two-phase maximum-likelihood (ML) soft-decision decoding algorithm over the code trellis `𝒯`:

1. **Phase 1 (Backward Viterbi on Super-Trellis `𝒯̄`)**: Computes exact minimum backward path
   metrics `c(s̄_ℓ)` for all states `s̄_ℓ` of `𝒯̄` via backward dynamic programming, providing an
   admissible heuristic `h(x_{(ℓ)}) = c(β(s_ℓ))` under the state projection `β(s_ℓ) = s̄_ℓ`.
2. **Phase 2 (Priority-First Search on Trellis `𝒯`)**: Explores paths in `𝒯` ordered by
   `f(x_{(ℓ)}) = g(x_{(ℓ)}) + h(x_{(ℓ)})` using an Open Stack, a Close Table keyed by
   `(ℓ, s_ℓ)`, and an upper-bound pruning threshold `ρ`.

All declarations reside in `namespace Papers.arxiv_1408_1310` and are verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Module Map

- [`Papers/arxiv_1408_1310.lean`](Papers/arxiv_1408_1310/): Root umbrella importing all submodules.
- [`Papers/arxiv_1408_1310/Defs.lean`](Papers/arxiv_1408_1310/Defs.lean): Section II parity-check decomposition
  (`compositeParityCheck`, `blockCode`, `superCode`), trellis and super-trellis state recursions
  (`trellisState`, `IsValidTrellisPath`, `IsValidBackwardSuperPath`, `projState`), bit/forward/backward
  metrics (`bitMetric`, `forwardMetric`, `backwardMetric`), and ML decoding / syndrome-coset
  equivalence (`IsMLCodeword`, `isMLCodeword_add_iff_min_errorCoset`).
- [`Papers/arxiv_1408_1310/Algorithm.lean`](Papers/arxiv_1408_1310/Algorithm.lean): Section III Phase 1 backward Viterbi
  dynamic programming (`backwardViterbiCost`, `backwardViterbiCost_le_backwardMetric`), evaluation
  functions (`gEval`, `hEval`, `fEval`), Phase 2 priority-first search (`PFSAState`, `pfsaInit`,
  `pfsaStep`, `pfsaLoop`, `runPFSA`) with well-founded termination (`pfsaMeasure_step_lt`), and
  Section V AWGN log-likelihood ratio (`awgn_llr_eq`) and metric scaling invariance
  (`isMLCodeword_smul_pos_iff`).
- [`Papers/arxiv_1408_1310/Optimality.lean`](Papers/arxiv_1408_1310/Optimality.lean): Section IV `Lemma 1`
  (`projState_trellisState_snoc`), `Lemma 2` (`fEval_le_fEval_snoc`), `Theorem 1`
  (`runPFSA_isSome_and_isMLCodeword`), and a concrete non-degenerate witness on the `(4, 1)`
  binary repetition code inside the `(4, 3)` single-parity-check supercode
  (`rep4_witness_nonvacuous_and_optimal`).

*(Note: The empirical decoding-complexity simulation measurements on Reed–Muller codes in
Section V (Table I) and the concluding remarks in Section VI contain no mathematical theorems;
all mathematical definitions, lemmas, theorems, and proofs in Sections I–V are formalized above.)*

## Source & Attribution

- **Title**: Maximum-likelihood Soft-decision Decoding for Binary Linear Block Codes Based on Their Supercodes
- **Authors / Creators**: Yunghsiang S. Han, Hung-Ta Pai, Po-Ning Chen, Ting-Yi Wu
- **Copyright**: Copyright © 2014 Yunghsiang S. Han, Hung-Ta Pai, Po-Ning Chen, Ting-Yi Wu
- **Source**: `arXiv:1408.1310v1` ([https://arxiv.org/abs/1408.1310](https://arxiv.org/abs/1408.1310))
- **License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`),
  [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/)
  (legal code: [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode))
- **Disclaimer of Warranties**: Pursuant to Sections 5–6 of the Creative Commons Attribution 3.0
  Unported license, the original work and this adapted formalization are provided "as-is" without
  representations or warranties of any kind, express or implied.
- **Adaptation / Modification Notice**: This work is an AI-generated Lean 4 formalization and
  accompanying documentation adapted from the original LaTeX preprint `arXiv:1408.1310v1` by
  translating its definitions, lemmas, theorems, and proofs into machine-checked Lean 4 code.
- **No Endorsement**: No endorsement of this adaptation by the original authors or licensors is
  implied.
