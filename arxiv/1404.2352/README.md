# Low-complexity Decoding is Asymptotically Optimal in the SIMO MAC

Lean 4 formalization of **Mainak Chowdhury and Andrea Goldsmith**, *"Low-complexity Decoding is Asymptotically Optimal in the SIMO MAC"*, `arXiv:1404.2352v1` (2014).

**Summary of results:** All sound definitions, Theorem 1 (ML decoding exponential block-error decay on the genuine channel-and-noise probability space), Lemma 1, Lemma 3, Definition 1, Sections VI.A–VI.C, and the repaired Lemma 4 are formalized and proved under standard Lean axioms. For the randomized interval-search-and-quantize (r-ISQ) decoder, **Theorem 2**, **Theorem 3**, **Theorem 4** (Section VI.E), **Theorem 5**, and the **Section VI.D $O(n^{-\gamma})$ per-user error rate claim** are **refuted** under all standing hypotheses of `arXiv:1404.2352v1` (for both box-constrained and affine-subspace r-ISQ, under every valid tie-breaking selector, whenever $m \le n / 4{,}000{,}000$), with public zero-`sorry` formal disproofs and a simultaneous standing-hypothesis non-vacuity witness proved under standard Lean axioms in `Papers/arxiv_1404_2352/RISQRefutation.lean`. See `## Refuted Key Results` and `## Formalization Notes` below.

## Refuted Key Results

All refutation theorems below are proved under standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`) in `Papers/arxiv_1404_2352/RISQRefutation.lean`, together with the simultaneous standing-hypothesis non-vacuity witness `Papers.arxiv_1404_2352.risq_standing_hypotheses_nonvacuous`:

- **Theorem 2 (`reliable_uncoded_transmission_low_complexity_decoder_journal.tex:294-300`, `arXiv:1404.2352v1`)**: refuted for box-constrained r-ISQ by `Papers.arxiv_1404_2352.disproof_thm_main_risq_block_error` and for affine-subspace r-ISQ by `Papers.arxiv_1404_2352.disproof_thm_main_risq_affine_block_error` (for every $\sigma > 0$, every valid tie-breaking selector, and every BPSK codeword sequence, $P_e^{1/8} \le 2^{-d n \log n}$ fails at exact antenna ratio $m = \frac{1}{8{,}000{,}000} n$ because $P_e^{1/8} \ge 1/2$ for all sufficiently large $n$).
- **Theorem 3 (`reliable_uncoded_transmission_low_complexity_decoder_journal.tex:320-325`, `arXiv:1404.2352v1`)**: refuted for both box-constrained and affine-subspace r-ISQ by `Papers.arxiv_1404_2352.disproof_thm_main2_risq_per_user_error` (at exact ratio $m = q + 1$, $n = 8{,}000{,}000 (q + 1)$, the per-user symbol error probability stays $\ge 1/10$ for every valid selector, codeword sequence, and user index $j$, and does not tend to $0$).
- **Theorem 4 (`reliable_uncoded_transmission_low_complexity_decoder_journal.tex:756-760`, `arXiv:1404.2352v1`)**: refuted for both r-ISQ variants under $\alpha_n = (\log n)^{-\xi}$ ($\xi > 0$) by `Papers.arxiv_1404_2352.disproof_thm4_vanishing_alpha_per_user_error`.
- **Theorem 5 (`reliable_uncoded_transmission_low_complexity_decoder_journal.tex:769-775`, `arXiv:1404.2352v1`)**: refuted for both r-ISQ variants under $\alpha_n = (\log n)^{-\xi}$ ($0 < \xi < 1$) by `Papers.arxiv_1404_2352.disproof_thm_mainseq_risq_block_error`.
- **Section VI.D per-user rate claim (`reliable_uncoded_transmission_low_complexity_decoder_journal.tex:302-305,750-752`, `arXiv:1404.2352v1`)**: refuted ($P_e \le n^{-\gamma}$ for $\gamma > 0$) for both r-ISQ variants at exact ratio $m = \frac{1}{8{,}000{,}000} n$ by `Papers.arxiv_1404_2352.disproof_section6d_sublinear_risq_rate`.

Downstream r-ISQ claims depending on refuted Theorem 2 / Theorem 3 / Theorem 4 / Theorem 5 / Lemma 2 / line-550 surjectivity (namely positive r-ISQ decoding error-decay bounds for Theorems 2, 3, 4, and 5, the Section VI.A / VI.B / VI.C r-ISQ generalizations of Theorems 2–3 to general fading, general constellations, and finite-blocklength constellations, and the Section VI.D $O(n^{-\gamma})$ per-user r-ISQ error-rate claim) are superseded by the disproofs above. All sound channel-matrix, Berry–Esseen, constellation-quantizer, and tail-probability ingredients in Sections IV, V, VI.A, VI.B–C, VI.D, and VI.E are formalized and proved.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source of Mainak Chowdhury and Andrea Goldsmith, *"Low-complexity Decoding is Asymptotically Optimal in the SIMO MAC"*, `arXiv:1404.2352v1` (`reliable_uncoded_transmission_low_complexity_decoder_journal.tex`), together with the corresponding Lean 4 disproofs, counterexamples, clarifications, and repaired statements.

---

### 1. Theorems 2, 3, 4, 5 and Section VI.D: Refutation of Asymptotic Reliability of the r-ISQ Decoder

#### Source statements (`arXiv:1404.2352v1`)

- **Theorem 2 (`reliable_uncoded_transmission_low_complexity_decoder_journal.tex:294`)**: claims that under r-ISQ decoding (the unnumbered r-ISQ display and Eq. (21), `reliable_uncoded_transmission_low_complexity_decoder_journal.tex:272,541`) with $m = \alpha n$, $\alpha > 0$, and any constant $k > 0$, there exists $d > 0$ such that $P_e^k \le 2^{-d n \log n}$ for all sufficiently large $n$.
- **Theorem 3 (`reliable_uncoded_transmission_low_complexity_decoder_journal.tex:320`)**: claims that the per-user symbol error probability of the r-ISQ decoder vanishes as $n \to \infty$ for every fixed $\alpha > 0$.
- **Section VI.D (`reliable_uncoded_transmission_low_complexity_decoder_journal.tex:302,750`)**: claims that the r-ISQ per-user error probability decays faster than $n^{-\gamma}$ for $0 < \gamma < 1$.
- **Theorem 4 (`reliable_uncoded_transmission_low_complexity_decoder_journal.tex:756`)** and **Theorem 5 (`reliable_uncoded_transmission_low_complexity_decoder_journal.tex:769`)**: claim the corresponding vanishing per-user error probability and $P_e^k \le 2^{-d n (\log n)^{1-\xi}}$ decay for $\alpha_n = (\log n)^{-\xi}$ ($0 < \xi < 1$).

#### Mathematical cause and refutation proof

The paper's proof of Theorems 2–5 passes from the exponential-complexity $(\epsilon, \boldsymbol{\delta})$-grid decoder to the polynomial-time r-ISQ decoder $\hat{\mathbf{x}} = \mathrm{sgn}(P_S(\mathbf{x}_r))$ ($\mathbf{x}_r \sim \mathrm{Unif}([-1, 1]^n)$) via Lemma 2 and the line-550 surjectivity claim (both refuted in Note 2 below). In fact, the r-ISQ decoder itself fails to be reliable whenever the receive-to-transmit antenna ratio $m / n$ is small (in particular $m \le n / 4{,}000{,}000$, which holds for the constant ratio $\alpha = 1 / 8{,}000{,}000 > 0$ and for all sufficiently large $n$ when $\alpha_n = (\log n)^{-\xi}$):

1. **Gaussian zonotope covering (module `Papers.arxiv_1404_2352.ZonotopeCovering`)**: By Hahn–Banach separation (`exists_mem_box_mulVec_eq_of_norm_le_inf_l1`), if $\|\mathbf{H}^\top \mathbf{v}\|_1 \ge c$ for every unit vector $\mathbf{v} \in \mathbb{S}^{m-1}$, then the image zonotope $\mathbf{H}([-r, r]^n)$ contains the Euclidean ball of radius $r c$. By transpose invariance of `gaussianChannelMeasure m n`, single-direction Gaussian $\ell_2^2$ and $\ell_1$ exponential tail bounds, and a sphere covering net (`sphereCoverNet`), the measurable event `goodChannelSet m n` on which $\|\mathbf{H}^\top \mathbf{v}\|_1 \ge n / 50$ for all $\mathbf{v} \in \mathbb{S}^{m-1}$ has probability at least $1 - 2 (7 / 10)^n$ whenever $2000 m \le n$ (`measureReal_goodChannelSet_ge`).
2. **Small $\ell_\infty$ projection distance to $\mathbf{x}_r$ (module `Papers.arxiv_1404_2352.RISQRefutation`)**: Conditioned on $\mathbf{x}_r \in [-1, 1]^n$, the residual $\mathbf{b} = \mathbf{y} - \mathbf{H}(\frac{3}{4} \mathbf{x}_r)$ has expected squared Euclidean norm $O(m n + m \sigma^2)$, so for $m \le n / 4{,}000{,}000$ and large $n$ we have $\|\mathbf{b}\|_2 \le n / 200 = \frac{1}{4} \cdot \frac{n}{50}$ with high probability (`measureReal_residual_energy_tail_le`). On the intersection `risqCoreGoodEvent m n x0`, zonotope feasibility supplies $\mathbf{u} \in [-1/4, 1/4]^n$ with $\mathbf{H}\mathbf{u} = \mathbf{b}$, so $\mathbf{z} = \frac{3}{4} \mathbf{x}_r + \mathbf{u}$ satisfies $\mathbf{z} \in [-1, 1]^n$, $\mathbf{H}\mathbf{z} = \mathbf{y}$ (hence $\mathbf{z}$ belongs to both `isqBoxMinimizerSet H y` and `affineSolutionSet H xStar` for every box minimizer `xStar`), and $\|\mathbf{x}_r - \mathbf{z}\|_\infty \le 1/2$.
3. **Forced sign errors on every tie-breaking selector**: Consequently, every $\ell_\infty$ projection $\mathbf{p} \in P_S(\mathbf{x}_r)$ (for either the box-constrained or affine-subspace solution set $S$) satisfies $\|\mathbf{x}_r - \mathbf{p}\|_\infty \le \|\mathbf{x}_r - \mathbf{z}\|_\infty \le 1/2$. On every coordinate $j$ where $x_{r, j} x_{0, j} < -1/2$ (an independent event of probability $1/4$ under `uniformCubeMeasure n`), $\mathrm{sgn}(p_j) \ne x_{0, j}$ (`risq_core_box_error_of_mem`, `risq_core_affine_error_of_mem`). Hence for all sufficiently large $n$ and $m \le n / 4{,}000{,}000$, every valid r-ISQ tie-breaking selector has per-user error probability $\ge 1/10$ and probability $\ge 1/2$ of at least $n / 8$ symbol errors (`risq_box_selector_block_error_ge_half`, `risq_affine_selector_block_error_ge_half`, `risq_box_selector_user_error_ge_tenth`, `risq_affine_selector_user_error_ge_tenth`).

#### Lean 4 disproofs and non-vacuity witness (`Papers/arxiv_1404_2352/RISQRefutation.lean`)

- `Papers.arxiv_1404_2352.disproof_thm_main_risq_block_error` and `Papers.arxiv_1404_2352.disproof_thm_main_risq_affine_block_error` (Theorem 2).
- `Papers.arxiv_1404_2352.disproof_thm_main2_risq_per_user_error` (Theorem 3).
- `Papers.arxiv_1404_2352.disproof_thm4_vanishing_alpha_per_user_error` (Theorem 4).
- `Papers.arxiv_1404_2352.disproof_thm_mainseq_risq_block_error` (Theorem 5).
- `Papers.arxiv_1404_2352.disproof_section6d_sublinear_risq_rate` (Section VI.D $O(n^{-\gamma})$ rate claim).
- `Papers.arxiv_1404_2352.risq_standing_hypotheses_nonvacuous` (simultaneous standing-hypothesis non-vacuity witness).

---

### 2. Section V, Lemma 2 (lines 502–516) and Surjectivity Remark (line 550)

#### Source statement (`arXiv:1404.2352v1`)

In Section V (`reliable_uncoded_transmission_low_complexity_decoder_journal.tex`, lines 502–506), Lemma 2 states that for the solution set $S$ of the ISQ decoder and the $(\epsilon, \boldsymbol{\delta})$-grid minimizer $\hat{\mathbf{x}}_{\epsilon, \boldsymbol{\delta}}$,

$$\|\hat{\mathbf{x}}_{\epsilon, \boldsymbol{\delta}} - P_S(\hat{\mathbf{x}}_{\epsilon, \boldsymbol{\delta}})\|_{\infty} \leq \epsilon,$$

where $P_S(\mathbf{y}) = \mathrm{argmin}_{\mathbf{x} \in S} \|\mathbf{y} - \mathbf{x}\|_{\infty}$ (Eq. (20), line 491). Subsequently, lines 548–551 assert that the mapping $\boldsymbol{\delta} \mapsto P_S(\hat{\mathbf{x}}_{\epsilon, \boldsymbol{\delta}})$ from $\boldsymbol{\delta}$ to $S$ is onto (surjective).

#### Discussion

1. **Grid minimizer $\ell_\infty$ distance for non-orthogonal $\mathbf{H}$**: When $n \geq 2$ and the columns of $\mathbf{H} \in \mathbb{R}^{m \times n}$ are not pairwise orthogonal, the sublevel sets of $g(\mathbf{x}) = \|\mathbf{y} - \mathbf{H}\mathbf{x}\|_2^2$ are anisotropic. In dimension $(m, n) = (2, 3)$ ($\alpha = 2/3$, matching Figure 2), taking

   $$\mathbf{H} = \begin{pmatrix} 1 & -10 & 0 \\ 0 & 1 & 0 \end{pmatrix}, \quad \mathbf{y} = \begin{pmatrix} 0 \\ 1/20 \end{pmatrix}, \quad \epsilon = \frac{1}{5} \in \left(0, \frac{1}{4}\right), \quad \boldsymbol{\delta} = (0, 0, 0)$$

   gives $g(x_1, x_2, x_3) = (x_1 - 10 x_2)^2 + (x_2 - 1/20)^2$, whose continuous minimizers on $[-1, 1]^3$ all have first coordinate $1/2$, whereas every grid minimizer on $\mathcal{G}_{3, 1/5, \mathbf{0}}$ has first coordinate $0$, yielding $\|\hat{\mathbf{x}}_{\epsilon, \boldsymbol{\delta}} - \mathbf{p}\|_{\infty} \geq \frac{1}{2} > \frac{1}{5} = \epsilon$.
2. **Bounded image of $P_S$ on $[-1, 1]^n$ versus unbounded affine subspace $S$**: Whenever $\mathbf{H}$ has a nontrivial right nullspace ($m < n$), the affine subspace $S = \{\mathbf{x} \in \mathbb{R}^n : \mathbf{H}\mathbf{x} = \mathbf{H}\hat{\mathbf{x}}\}$ (line 487) is unbounded in $\ell_\infty$ norm, whereas for any $\mathbf{g} \in [-1, 1]^n$ its $\ell_\infty$ projection onto $S$ has uniformly bounded $\ell_\infty$ norm.

#### Lean 4 counterexamples and valid companion statements (module `Papers.arxiv_1404_2352.AsymptoticAnalysis`)

- **Counterexamples**:
  - `Papers.arxiv_1404_2352.exists_gridMinimizer_linfDist_gt_eps` (the $(m, n) = (2, 3)$ counterexample to Lemma 2).
  - `Papers.arxiv_1404_2352.not_surjective_linfProj_of_nonempty_nullspace` (bounded image of $P_S$ on `unitCube 3` vs. unbounded `affineSolutionSet`).
- **Valid companion statements**:
  - `Papers.arxiv_1404_2352.exists_mem_epsDeltaGrid_linfDist_le_eps`: every point $\mathbf{x}^* \in S \cap [-1, 1]^n$ is within $\ell_\infty$ distance $\epsilon$ of some grid point.
  - `Papers.arxiv_1404_2352.exists_epsDeltaGridMinimizer_norm_sub_le_eps_of_hasOrthogonalCols`: Lemma 2 holds when `HasOrthogonalCols H` and $\mathbf{y} = \mathbf{H}\mathbf{x}^*$ with $\mathbf{x}^* \in [-1, 1]^n$.
  - `Papers.arxiv_1404_2352.numSymbolErrors_vecSgn_le_add_smallCoordSet`: sign-preservation error bound under $\epsilon$-$\ell_\infty$ perturbation.

---

### 3. Section VI.E, Lemma 4 (lines 763–767)

#### Source statement (`arXiv:1404.2352v1`)

In Section VI.E (`reliable_uncoded_transmission_low_complexity_decoder_journal.tex`, lines 763–767), for $\alpha_n = (\log n)^{-\xi}$ ($0 < \xi < 1$, $m = \alpha_n n$), Lemma 4 states:

> For any $i > k' n$, there exists an $n_0$ and an $a > 0$, such that for all $n > n_0$,
> $$P\left(\left\|\sum_{j=1}^n c_j \mathbf{h}_j\right\|^2 < n (\log n)^{1-\xi}\right) \leq \exp\left(-n (\log n)^{1-\xi}\right).$$

#### Discussion

While the sentence retains the quantifier "there exists an $n_0$ and an $a > 0$" from Lemma 1, the scale factor $a$ was omitted from both the threshold and the exponent of the display (effectively setting $a = 1$). At $a = 1$, $m = \lceil \alpha_n n \rceil$, $i = n > k' n$, and $\mathbf{c} = (1, \ldots, 1) \in [1, 2]^n$, the event $\|\mathbf{H}\mathbf{c}\|_2^2 < n (\log n)^{1-\xi}$ has probability strictly exceeding $\exp(-n (\log n)^{1-\xi})$ for all sufficiently large $n$. Restoring the quantified scale factor $a > 0$ (e.g. $a = 1/8$) repairs Lemma 4.

#### Lean 4 counterexample and repaired statements (module `Papers.arxiv_1404_2352.Extensions`)

- **Counterexample**: `Papers.arxiv_1404_2352.not_eventually_lemma1mod_unscaled`.
- **Repaired Lemma 4**: `Papers.arxiv_1404_2352.lemma1mod_sqNorm_mulVec_tail_bound`, `Papers.arxiv_1404_2352.lemma1mod_errorCoeffBox_tail_bound`, and `Papers.arxiv_1404_2352.lemma1mod_integral_exp_neg_sqNorm_le`.

---

### 4. Section VI.B, Scalar Grid Separation Inequality (`reliable_uncoded_transmission_low_complexity_decoder_journal.tex:670`, Figure 3 lines 672–723)

#### Source statement (`arXiv:1404.2352v1`)

In Section VI.B (`reliable_uncoded_transmission_low_complexity_decoder_journal.tex:670`), the displayed definition of the scalar grid $\mathcal{G}_{1, \epsilon}$ writes strict separation $\|g_i - g_j\|_\infty > \epsilon$ for $i \ne j$, and immediately illustrates valid scalar grids for $\epsilon = 1/3$ in Figure 3 (lines 672–723) using $\{-2/3, -1/3, 0, 1/3, 2/3\}$ (BPSK) and $\{-2/3, -1/3, 0, 1/3, 2/3\}^2$ (4-PSK).

#### Discussion and Lean 4 formalization (module `Papers.arxiv_1404_2352.GeneralConstellations`)

Adjacent points in both Figure 3 grids have $\ell_\infty$ distance exactly $1/3 = \epsilon$ (so strict $\|g_i - g_j\|_\infty > 1/3$ fails, witnessed by `Papers.arxiv_1404_2352.fig3BpskGrid_sep_not_strict`), while every point satisfies the ball bound $\|g\|_2 \le 1$ (`Papers.arxiv_1404_2352.fig3QpskGrid_norm_sq_le_one`, since $(2/3)^2 + (2/3)^2 = 8/9 \le 1$). Accordingly, `IsGeneralScalarGrid` uses the non-strict separation condition $\epsilon \le \|g_1 - g_2\|_\infty$, under which both the embedded Figure 3(a) BPSK grid and Figure 3(b) 4-PSK grid satisfy `IsGeneralScalarGrid` (`Papers.arxiv_1404_2352.fig3BpskGrid_isGeneralScalarGrid`, `Papers.arxiv_1404_2352.fig3QpskGrid_isGeneralScalarGrid`).

---

### 5. Section VI.A, Lemma 3 (Berry–Esseen, lines 609–614)

#### Source statement (`arXiv:1404.2352v1`)

In Section VI.A (`reliable_uncoded_transmission_low_complexity_decoder_journal.tex`, lines 609–614), Lemma 3 states the Berry–Esseen bound for $N$ i.i.d. random variables $U_1, \dots, U_N$ with $E[|U_i|^3] \le \infty$ and $E[|U_i|^2] = \sigma^2$, omitting the standard zero-mean hypothesis ($E[U_i] = 0$), positivity/sample-size conditions ($\sigma > 0$, $N \ge 1$), and printing $E[|U_i|^3] \le \infty$ instead of $E[|U_i|^3] < \infty$.

#### Lean 4 clarification (module `Papers.arxiv_1404_2352.GeneralFading`)

`Papers.arxiv_1404_2352.lemma3_berryEsseen_iid` (with explicit constant $K = 27$, and its weighted non-i.i.d. companion `Papers.arxiv_1404_2352.berryEsseen_weighted_row_sum`) clarifies the standard hypotheses: zero mean (`∫ ω, U 0 ω ∂P = 0`), positive standard deviation (`0 < σ`), `1 ≤ N`, and finite third absolute moment (`Integrable (fun ω ↦ |U 0 ω| ^ 3) P`).

---

### 6. Sections VI.B–VI.C, Block $\ell_{\infty,2}$ Norm for General Constellations ($d \ge 2$)

In `Papers.arxiv_1404_2352.GeneralConstellations`, `constellationBox` and `generalLinfProjSet` (used in `generalIsqBoxMinimizerSet` and `generalRisqSolutionSet`) measure vector-valued symbol sequences `Fin n → EuclideanSpace ℝ (Fin d)` using the block $\ell_{\infty, 2}$ norm $\max_{i \in \mathrm{Fin}\,n} \|x_i\|_2$ for $d \ge 2$, matching the constellation norm bound $\|x_i\|_2 \le \max_{m_j \in \mathcal{M}} \|m_j\|_2$ and reducing to the standard $\ell_\infty$ norm when $d = 1$.

## Source & Attribution

- **Title**: *Low-complexity Decoding is Asymptotically Optimal in the SIMO MAC*
- **Author(s)**: Mainak Chowdhury, Andrea Goldsmith
- **Copyright**: Copyright © 2014 Mainak Chowdhury, Andrea Goldsmith (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1404.2352 (`arXiv:1404.2352v1`); arXiv cs.IT (2014)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers/arxiv_1404_2352/` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or `sorry`s.

- **System model, decoders, and Section IV error bounds (`SystemModel`)**:
  Formalizes the $n$-user, $m$-antenna SIMO MAC $\mathbf{y} = \mathbf{H}\mathbf{x} + \boldsymbol{\nu}$ (`receivedSignal`, Figure 1), the BPSK constellation $\{-1, +1\}^n$ (`bpskSet`) and hypercube $[-1, +1]^n$ (`unitCube`), the ML (`mlSolutionSet`), ISQ (`isqBoxMinimizerSet`, `isqSolutionSet`), and r-ISQ (`affineSolutionSet`, `nullSpaceTranslateSet`, `linfProjSet`, `linfDist`, `risqSolutionSet`) decoders, the i.i.d. $\mathcal{N}(0, 1)$ channel measure (`gaussianChannelMeasure`) and exact chi-squared Laplace transform (`integral_exp_neg_mul_sqNorm_mulVec_gaussianChannelMeasure`), the ML union-bound exponential decay (`exists_mlUnionBound_le_two_rpow_neg`), and the Section IV Gaussian $Q$-function / Chernoff bound, permutation invariance of $P_i$, union bound, and binary-entropy binomial bound.
- **Canonical probability measures, Theorem 1 (ML decoding), and per-user decomposition (`MLDecoding`)**:
  Constructs the canonical receiver Gaussian noise measure `gaussianNoiseMeasure` ($\mathcal{N}(0, \sigma^2)^m$), the joint channel-noise product measure `channelNoiseMeasure`, the uniform hypercube measure `uniformCubeMeasure` ($\mathrm{Unif}([-1, 1]^n)$), and the joint r-ISQ product measure `risqJointMeasure`; defines the genuine ML error event `mlErrorEvent` and probability `mlErrorProb` on `mlSolutionSet`, proves `mlErrorProb_le_mlUnionBound`, and proves **Theorem 1** (`thm_log2_ml_error_bound`, `thm_log2_ml_selector_error_bound`) as well as the probabilistic per-user symbol error decomposition (`expected_numSymbolErrors_div_le`).
- **Section V $(\epsilon, \boldsymbol{\delta})$-grid, Lemma 1, and Lemma 2 analysis (`AsymptoticAnalysis`)**:
  Formalizes `epsDeltaScalarGrid`, `epsDeltaGrid`, `epsDeltaGridMinimizerSet`, `epsDeltaISQSolutionSet`, **Lemma 1** (`lemma1_sqNorm_mulVec_tail_bound`, `lemma1_errorCoeffBox_tail_bound`, `exists_integral_exp_neg_sqNorm_mulVec_le`), the binary-entropy grid union bound (`gridUnionBound_le_mul_two_rpow`, `exists_gridUnionBound_le_two_rpow_neg`, `integral_randomizedGridError_le`), the Lemma 2 / surjectivity counterexamples (`exists_gridMinimizer_linfDist_gt_eps`, `not_surjective_linfProj_of_nonempty_nullspace`) and orthogonal-column / sign-preservation theorems, and `smallCoordCoeffBox`.
- **Gaussian zonotope covering and r-ISQ refutations (`ZonotopeCovering`, `RISQRefutation`)**:
  Proves Hahn–Banach zonotope feasibility (`exists_mem_box_mulVec_eq_of_norm_le_inf_l1`), transpose invariance and single-direction $\ell_2^2$/$\ell_1$ Gaussian tail bounds, the sphere-covering uniform $\ell_1$ lower bound (`measureReal_goodChannelSet_ge`), and the six formal disproofs of Theorems 2, 3, 4, 5 and Section VI.D for both box-constrained and affine-subspace r-ISQ decoders under every valid tie-breaking selector, together with the standing-hypothesis non-vacuity witness `risq_standing_hypotheses_nonvacuous`.
- **Section VI.A general fading via Berry–Esseen (`GeneralFading`)**:
  Proves the i.i.d. and weighted Berry–Esseen bounds (**Lemma 3**, `lemma3_berryEsseen_iid`, `berryEsseen_weighted_row_sum`), row-product Laplace factorization (`generalFading_row_prod_eq_pow`), the layer-cake / CDF-to-Laplace comparison bound (`generalFading_laplace_le_of_cdf_bound`), and the end-to-end i.i.d. general-fading Laplace and lower-tail decay theorems (`generalFading_laplace_decay_of_iid_entries`, `generalFading_tail_bound_of_iid_entries`).
- **Sections VI.B–VI.C general and finite-blocklength constellations (`GeneralConstellations`)**:
  Formalizes the nearest-point constellation quantizer (**Definition 1**, `constellationQuantizer`, `vecConstellationQuantizer`, `constellationQuantizer_bpsk1D_eq_scalarSgn`), generalized ISQ/r-ISQ/$(\epsilon, \boldsymbol{\delta})$-ISQ decoders on `EuclideanSpace ℝ (Fin d)` for multi-dimensional and $T$-slot block-fading constellations, explicit verification of the 5-point BPSK and 25-point 4-PSK Figure 3 grids (`fig3BpskGrid`, `fig3QpskGrid`), the minimum-distance squared-norm bound (`sum_norm_sub_sq_ge_mul_dmin_sq`), and multi-dimensional block-fading tail bounds (`generalConstellation_tail_bound`, `generalConstellation_error_tail_bound`).
- **Sections VI.D–VI.E sublinear tail bound and vanishing $\alpha_n$ (`Extensions`)**:
  Proves the sublinear $n^{1-\gamma}$ Gaussian channel tail bound (`sublinearError_tail_bound`), defines $\alpha_n = (\log n)^{-\xi}$ (`alphaSeq`), refutes the unscaled ($a = 1$) display of Lemma 4 (`not_eventually_lemma1mod_unscaled`), and proves the repaired **Lemma 4** (`lemma1mod_sqNorm_mulVec_tail_bound`, `lemma1mod_errorCoeffBox_tail_bound`, `lemma1mod_integral_exp_neg_sqNorm_le`).

## Section-to-Module Mapping

| Paper Section (`arXiv:1404.2352v1`) | Lean Module | Primary Declarations |
|:--- |:--- |:--- |
| Section II: System Model (Figure 1, Eq. (1)) | `SystemModel`, `MLDecoding` | `channelCol`, `IsBPSKCodeword`, `bpskSet`, `unitCube`, `receivedSignal`, `gaussianChannelMeasure`, `gaussianNoiseMeasure`, `channelNoiseMeasure` |
| Section III: ML Decoder & Theorem 1 (Eq. (2), Theorem 1) | `SystemModel`, `MLDecoding` | `leastSquaresObj`, `mlSolutionSet`, `mlUnionBound`, `exists_mlUnionBound_le_two_rpow_neg`, `mlErrorEvent`, `mlErrorProb`, `mlErrorProb_le_mlUnionBound`, `thm_log2_ml_error_bound`, `thm_log2_ml_selector_error_bound` |
| Section III: ISQ / r-ISQ Decoders & Refuted Theorems 2–3 (Eq. (3), r-ISQ display, Theorems 2–3) | `SystemModel`, `MLDecoding`, `ZonotopeCovering`, `RISQRefutation` | `isqBoxMinimizerSet`, `isqSolutionSet`, `affineSolutionSet`, `linfProjSet`, `risqSolutionSet`, `risqAffineSolutionSet`, `uniformCubeMeasure`, `risqJointMeasure`, `disproof_thm_main_risq_block_error`, `disproof_thm_main_risq_affine_block_error`, `disproof_thm_main2_risq_per_user_error`, `risq_standing_hypotheses_nonvacuous` |
| Section IV: Error Probability Bounds (Eqs. (5), (7)) | `SystemModel`, `MLDecoding` | `errorCoeffBox`, `gaussianQ_sqrt_sqNorm_mulVec_div_le`, `subsetErrorExp`, `averagedErrorProb`, `subsetErrorExp_eq_averagedErrorProb`, `sum_powersetCard_subsetErrorExp_eq`, `expected_numSymbolErrors_div_le` |
| Section V: $(\epsilon, \boldsymbol{\delta})$-Grid, Lemma 1, Lemma 2 (Lemma 1, Eq. (19), Eq. (20), Lemma 2, Figure 2) | `AsymptoticAnalysis` | `epsDeltaGrid`, `epsDeltaISQSolutionSet`, `lemma1_sqNorm_mulVec_tail_bound`, `exists_integral_exp_neg_sqNorm_mulVec_le`, `exists_gridUnionBound_le_two_rpow_neg`, `exists_gridMinimizer_linfDist_gt_eps`, `not_surjective_linfProj_of_nonempty_nullspace`, `exists_epsDeltaGridMinimizer_norm_sub_le_eps_of_hasOrthogonalCols`, `numSymbolErrors_vecSgn_le_add_smallCoordSet` |
| Section VI.A: General Fading Distribution (Lemma 3, Eqs. (24)–(31)) | `GeneralFading` | `stdNormalCdf`, `lemma3_berryEsseen_iid`, `berryEsseen_weighted_row_sum`, `generalFading_row_prod_eq_pow`, `generalFading_laplace_le_of_cdf_bound`, `generalFading_laplace_decay_of_iid_entries`, `generalFading_tail_bound_of_iid_entries` |
| Sections VI.B–VI.C: General & Finite-Blocklength Constellations (Definition 1, Eq. (32), Figure 3, $(\epsilon, \boldsymbol{\delta})$-ISQ display) | `GeneralConstellations` | `constellationQuantizer`, `vecConstellationQuantizer`, `generalIsqSolutionSet`, `generalRisqSolutionSet`, `IsGeneralScalarGrid`, `fig3BpskGrid`, `fig3QpskGrid`, `sum_norm_sub_sq_ge_mul_dmin_sq`, `generalConstellation_tail_bound`, `generalConstellation_error_tail_bound` |
| Section VI.D: Sublinear Error Threshold & Refuted Rate Claim | `Extensions`, `RISQRefutation` | `sublinearError_tail_bound`, `disproof_section6d_sublinear_risq_rate` |
| Section VI.E: Vanishing $\alpha_n$, Lemma 4, Refuted Theorems 4–5 (Lemma 4, Theorems 4–5) | `Extensions`, `RISQRefutation` | `alphaSeq`, `lemma1mod_sqNorm_mulVec_tail_bound`, `not_eventually_lemma1mod_unscaled`, `lemma1mod_integral_exp_neg_sqNorm_le`, `disproof_thm4_vanishing_alpha_per_user_error`, `disproof_thm_mainseq_risq_block_error` |
