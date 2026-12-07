# On the Maximal Operators of Riesz Logarithmic Means of Vilenkin–Fourier Series

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of George Tephnadze's paper on $(H_p, L_p)$ and
$(H_p, L_{p, \infty})$ inequalities and divergence sharpness for maximal operators of Riesz
logarithmic means of one-dimensional Vilenkin–Fourier series on bounded Vilenkin groups.

## Formalization Notes

The main theorems of George Tephnadze, *"On the maximal operators of Riesz logarithmic means of
Vilenkin-Fourier series"*, *Studia Scientiarum Mathematicarum Hungarica*, 51 (1), 105–120 (2014),
`arXiv:1410.7975v1`, hold in full on all bounded Vilenkin groups. Below we record three minor
statement and index discrepancies encountered in the compiled LaTeX source (`main.tex` in
`arXiv:1410.7975v1`), together with compiling counterexamples on bounded Vilenkin groups satisfying
all standing assumptions of the paper and the amended statements proved in Lean.

---

### 1. Constant Atom $a \equiv 1$ in Lemma 1 (`arXiv:1410.7975v1`, `main.tex` lines 375–380, 441–460)

- **Source statement**: Section 2 (`main.tex` lines 375–380) defines a $p$-atom solely via a
  zero-mean condition $\int_I a\,d\mu = 0$ on a supporting Vilenkin interval $I$ with
  $\|a\|_\infty \le \mu(I)^{-1/p}$, and Lemma 1 (`main.tex` lines 441–460, citing Weisz [24],
  *Summability of multi-dimensional Fourier series and Hardy spaces*, 2002) states that a
  martingale $f = (f^{(n)})_{n \ge 0}$ belongs to $H_p(G_m)$ ($0 < p \le 1$) if and only if
  $f^{(n)} = \sum_{k=0}^\infty \mu_k S_{M_n} a_k$ with $\sum_{k=0}^\infty |\mu_k|^p < \infty$ for
  such $p$-atoms $a_k$.
- **Note**: For every zero-mean $p$-atom $a_k$, $S_{M_0} a_k(x) = S_1 a_k(x) = \int_{G_m}
  a_k\,d\mu = 0$ identically on $G_m$, so any series $\sum_{k=0}^\infty \mu_k S_{M_n} a_k$ of
  zero-mean $p$-atoms has initial martingale level $f^{(0)} \equiv 0$. By contrast, the constant
  martingale $f^{(n)} \equiv 1$ on the Walsh–Paley dyadic group $G_2$ ($m_k \equiv 2$, bounded by
  $B = 2$) satisfies $f^* \equiv 1 \in L^p(G_2)$ (`\|f\|_{H_p} = 1 < \infty`), hence belongs to
  $H_p(G_2)$ while having $f^{(0)} \equiv 1 \ne 0$. In Weisz's definition of a simple $p$-atom
  ([21, 24]), the constant function $a \equiv 1$ is explicitly included alongside zero-mean
  $p$-atoms to account for $f^{(0)}$.
- **Compiling Lean counterexample**:
  `Papers.arxiv_1410_7975.walshPaley_const_one_not_sum_meanZeroAtom_partialSum`
  (`Papers/arxiv_1410_7975/MainResults.lean`; see also
  `VilenkinHarmonic.walshPaley_const_one_atomic_benchmark` in
  `PaperLib/Analysis/Vilenkin/AtomicDecomposition.lean`).
- **Formalized statement**: Using Weisz's simple $p$-atoms (`VilenkinHarmonic.IsSimpleVilenkinAtom`,
  allowing $a \equiv 1$ or `VilenkinHarmonic.IsMeanZeroVilenkinAtom`), Lemma 1 holds in full (both
  for general complex martingales in
  `Papers.arxiv_1410_7975.memVilenkinHardy_iff_exists_isSimpleVilenkinAtom_partialSum` and for
  real-valued martingales with real weights in
  `Papers.arxiv_1410_7975.memVilenkinHardy_iff_exists_real_isSimpleVilenkinAtom_partialSum`,
  together with the quasi-norm equivalence
  `Papers.arxiv_1410_7975.vilenkinHardyNorm_le_sInf_vilenkinAtomicPartialSumNorms` and
  `Papers.arxiv_1410_7975.sInf_vilenkinAtomicPartialSumNorms_le` in
  `Papers/arxiv_1410_7975/Boundedness.lean`), while zero-mean $p$-atoms alone characterize the
  mean-zero subspace $\{f \in H_p(G_m) : f^{(0)} = 0\}$
  (`VilenkinHarmonic.exists_isMeanZeroVilenkinAtom_tsum_of_memVilenkinHardy_eq_zero`).

---

### 2. Walsh–Paley vs. General Bounded-Vilenkin Formula in Lemma 2 (`arXiv:1410.7975v1`, `main.tex` lines 462–476)

- **Source statement**: Under the paper's standing bounded-Vilenkin assumption ($m_k \ge 2$,
  $\sup_n m_n < \infty$, `main.tex` lines 153–175), Lemma 2 (`main.tex` lines 462–476) states that
  for $A > t$ ($t, A \in \mathbb{N}$) and $x \in I_t \setminus I_{t+1}$,
  $$K_{2^A}(x) = \begin{cases} 2^{t-1} & \text{if } x \in I_A(e_t), \\
  (2^A + 1)/2 & \text{if } x \in I_A, \\ 0 & \text{otherwise.} \end{cases}$$
- **Note**: The printed display copies the dyadic Walsh–Paley specialization ($m_k \equiv 2$,
  $M_A = 2^A$, $x_t = 1$) rather than Gát's general Vilenkin formula for $K_{M_A}$ ([5],
  *J. Approx. Theory* 124 (2003), 25–43). On the
  ternary bounded Vilenkin group $G_3$ ($m_k \equiv 3$, bounded by $B = 3$), taking $A = 1$,
  $t = 0$, and $x = 2 e_0 \in I_0 \setminus I_1$ gives $x \notin I_1(e_0)$ and $x \notin I_1$, yet
  neither $K_{2^1}(2 e_0) = K_2(2 e_0) = 1/2$ nor $K_{M_1}(2 e_0) = K_3(2 e_0) = (1 - r_0(2 e_0))^{-1}$
  vanishes. In addition, the second case $x \in I_A$ is disjoint from the hypothesis
  $x \in I_t \setminus I_{t+1}$ ($t < A$), and on $I_A$ itself the 0-indexed Fejér kernel defined on
  line 269 ($K_n = \frac{1}{n} \sum_{k=0}^{n-1} D_k$ with $D_0 = 0$) satisfies
  $K_{M_A}(x) = (M_A - 1)/2$ (so $K_{2^1}(0) = 1/2$, not $(2^1 + 1)/2 = 3/2$).
- **Compiling Lean counterexample**:
  `Papers.arxiv_1410_7975.ternary_gat_fejerKernel_discrepancy` (`Papers/arxiv_1410_7975/Kernels.lean`).
- **Formalized statement**: For every Vilenkin sequence $m$ and $A \in \mathbb{N}$,
  $K_{M_A}(x) = (M_A - 1)/2$ on $I_A$
  (`VilenkinHarmonic.vilenkinFejerKernel_vilenkinModulus_of_mem_vilenkinZeroInterval`), and for
  $t < A$ and $x \in I_t \setminus I_{t+1}$, $K_{M_A}(x) = M_t / (1 - r_t(x))$ if
  $x \in I_A(x_t e_t)$ and $0$ otherwise
  (`VilenkinHarmonic.vilenkinFejerKernel_vilenkinModulus_of_mem_sdiff`), specializing on $G_2$ to
  $K_{2^A}(x) = 2^{t-1} \mathbf{1}_{I_A(e_t)}(x)$ on $I_t \setminus I_{t+1}$
  (`VilenkinHarmonic.walshPaley_vilenkinFejerKernel_two_pow_of_mem_sdiff` in
  `PaperLib/Analysis/Vilenkin/FejerKernelBound.lean`).

---

### 3. Summation Index Shifts in Equations (2), (10), and (12) and Omitted $\limsup$ in Equation (6) (`arXiv:1410.7975v1`, `main.tex` lines 203–210, 426–429, 548–567)

- **Source statements**:
  1. Equation (2) (`main.tex` lines 203–210) writes the single-jump shell union in
     $\overline{I_M} = G_m \setminus I_M$ over $\bigcup_{k=1}^{M-1} \bigcup_{x_k=1}^{m_k-1}
     I_M(x_k e_k)$ (whereas lines 625 and 808 in the proofs sum over $k = 0, \dots, N - 1$).
  2. Equations (10) and (12) (`main.tex` lines 548–551, 564–567) write
     the Abel transformation of $R_n f$ and $L_n$ as
     $$R_n f = \frac{1}{l_n} \sum_{j=1}^{n-1} \frac{\sigma_j f}{j + 1} + \frac{\sigma_n f}{l_n},
       \qquad
       L_n = \frac{1}{l_n} \sum_{j=1}^{n-1} \frac{K_j}{j + 1} + \frac{K_n}{l_n}.$$
- **Note**:
  1. In Equation (2), starting the second union at $k = 1$ omits the $k = 0$ single-jump shells
     $I_M(x_0 e_0)$ ($1 \le x_0 < m_0$). In particular, at $M = 1$ on $G_2$, both unions over
     $0 \le k \le -1$ and $1 \le k \le 0$ are empty, whereas $e_0 \in G_2 \setminus I_1$.
  2. Equations (10) and (12) correspond to the 1-indexed Fejér convention $\sigma_n^{\mathrm{1\text{-}idx}}
     = \frac{1}{n} \sum_{k=1}^n S_k$, whereas Section 2 (`main.tex` lines 262–269) defines
     $S_0 f := 0$, $\sigma_n f := \frac{1}{n} \sum_{k=0}^{n-1} S_k f$, and
     $K_n := \frac{1}{n} \sum_{k=0}^{n-1} D_k$ (so $\sigma_n^{\mathrm{1\text{-}idx}} = \frac{n+1}{n}
     \sigma_{n+1}$ and $\sigma_1 f = 0$, $K_1 = 0$). At $n = 1$ on $G_2$ with $f \equiv 1$,
     $R_1 f(0) = S_1 f(0) / l_1 = 1$ and $L_1(0) = 1$, whereas the printed right-hand sides of
     Equations (10) and (12) evaluate to $\sigma_1 f(0) / l_1 = 0$ and $K_1(0) / l_1 = 0$.
  3. *(Typographical note on Equation (6), `main.tex` line 427)*: Equation (6) omits the
     $\overline{\lim}_{n \to \infty}$ prefix present in the parallel condition Equation (5)
     (`main.tex` line 404); the proof of Theorem 3(b) (`main.tex` lines 819–828) immediately
     unpacks Equation (6) as the $\limsup_{n \to \infty} = +\infty$ condition along an increasing
     sequence $(\lambda_k)$, which is how Theorem 3(b) is formalized.
- **Compiling Lean counterexample**:
  `Papers.arxiv_1410_7975.walshPaley_compl_one_and_abel_index_discrepancy`
  (`Papers/arxiv_1410_7975/Kernels.lean`).
- **Amended statements**:
  1. Starting the single-jump shell union at $k = 0$ gives the exact pairwise-disjoint partition of
     $G_m \setminus I_M$ for every $M \in \mathbb{N}$
     (`VilenkinHarmonic.compl_vilenkinZeroInterval_eq_biUnion` in
     `PaperLib/Analysis/Vilenkin/Basic.lean`).
  2. Under the paper's 0-indexed Fejér definition ($S_k = (k + 1)\sigma_{k+1} - k \sigma_k$,
     $\sigma_1 = 0$), the exact Abel identities for $n \ge 1$ are
     $$R_n f = \frac{1}{l_n} \left(\sum_{j=2}^n \frac{\sigma_j f}{j - 1}
       + \frac{n + 1}{n}\,\sigma_{n+1} f\right), \qquad
       L_n = \frac{1}{l_n} \left(\sum_{j=2}^n \frac{K_j}{j - 1}
       + \frac{n + 1}{n}\,K_{n+1}\right),$$
     proved in `Papers.arxiv_1410_7975.vilenkinMartingaleRieszLogMean_eq_abel_fejerMean`,
     `Papers.arxiv_1410_7975.vilenkinRieszLogMean_eq_abel_fejerMean`, and
     `Papers.arxiv_1410_7975.vilenkinRieszLogKernel_eq_abel_fejerKernel`
     (`Papers/arxiv_1410_7975/Defs.lean`), yielding the sharp pointwise bound $R^* f \le 2 \sigma^* f$
     (`Papers.arxiv_1410_7975.vilenkinMartingaleRieszLogMax_le_two_mul_fejerMax`) and all
     downstream shell bounds in Theorems 1, 2, and 3.

## Source & Attribution

- **Title**: *On the maximal operators of Riesz logarithmic means of Vilenkin-Fourier series*
- **Author**: George Tephnadze
- **Journal**: *Studia Scientiarum Mathematicarum Hungarica*, 51 (1), 105–120 (2014)
- **Source**: https://arxiv.org/abs/1410.7975 (formalized version: `arXiv:1410.7975v1`)
- **Copyright / Public-Domain Dedication**: Dedicated to the public domain by the author under the
  arXiv Creative Commons Public Domain Dedication
  (`http://creativecommons.org/licenses/publicdomain/`; succeeded by CC0 1.0 Universal,
  `https://creativecommons.org/publicdomain/zero/1.0/` and
  `https://creativecommons.org/publicdomain/zero/1.0/legalcode`).
- **Disclaimer of Warranties**: The original work is provided "as-is", without warranties of any
  kind, as set forth in the Creative Commons Public Domain Dedication
  (`http://creativecommons.org/licenses/publicdomain/`) and Section 4(b) of CC0 1.0 Universal
  (`https://creativecommons.org/publicdomain/zero/1.0/legalcode`).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-1410.7975/`,
  `Papers/arxiv-1410.7975.lean`, and `README.md` constitute an AI-generated
  formalization adapted from `arXiv:1410.7975v1`, translating the paper's definitions, lemmas, and
  theorems into machine-checked Lean 4 proofs. No endorsement by or affiliation with the original
  author is implied.

## Scope & Foundations

Every definition, auxiliary proposition, boundedness theorem, and sharpness theorem in
`arXiv:1410.7975v1` (Sections 1–5) is formalized completely and unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No external theorems are assumed as
axioms, megatheorems, or conditional hypotheses; in particular, Weisz's atomic decomposition of
Vilenkin martingale Hardy spaces $H_p(G_m)$ ($0 < p \le 1$), Gát's exact formula and uniform
$L^1(G_m)$ boundedness for Vilenkin–Fejér kernels, completeness of the Vilenkin orthonormal system
in $L^2(G_m)$, and Weisz's weak-type $(H_{1/2}, L_{1/2, \infty})$ theorem for the maximal Fejér
operator $\sigma^*$ are all proved from first principles in `PaperLib/Analysis/Vilenkin/`.

Three minor statement and index discrepancies in `arXiv:1410.7975v1` (omission of the constant atom
$a \equiv 1$ in Lemma 1, printing of the Walsh–Paley formula $K_{2^A}$ in Lemma 2 under the
bounded-Vilenkin assumption, and 1-indexed summation shifts in Equations (2), (10), and (12), along
with an omitted $\limsup$ prefix in Equation (6)) are documented with compiling counterexamples and
sharp amended statements in `## Formalization Notes`.

## Mathematical Overview

Let $m = (m_k)_{k \ge 0}$ be a bounded Vilenkin sequence ($2 \le m_k \le B$) with compact Vilenkin
group $G_m = \prod_{k = 0}^\infty \mathbb{Z}_{m_k}$, normalized Haar probability measure $\mu$,
generalized moduli $M_0 = 1$, $M_{k+1} = m_k M_k$, Vilenkin characters $(\psi_n)_{n \ge 0}$,
Fourier partial sums $S_n f$, Fejér means $\sigma_n f$, harmonic numbers
$l_n = \sum_{k=1}^n \frac{1}{k}$ (`harmonic n`), and Riesz logarithmic means
$$R_n f := \frac{1}{l_n} \sum_{k = 1}^n \frac{S_k f}{k}.$$
For Vilenkin martingales $f = (f^{(n)})_{n \ge 0}$ in the martingale Hardy space $H_p(G_m)$
($0 < p \le 1$), the paper establishes sharp boundedness and divergence results for the unweighted
and weighted maximal operators
$$R^* f := \sup_{n \ge 1} |R_n f|, \qquad
  \widetilde{R}^* f := \sup_{n \ge 1} \frac{|R_n f|}{\log(n + 1)}, \qquad
  \widetilde{R}_p^* f := \sup_{n \ge 1} \frac{\log(n + 1)\,|R_n f|}{(n + 1)^{1/p - 2}}.$$

1. **Theorem 1 (Critical weak-type boundedness)**: $R^*$ maps $H_{1/2}(G_m)$ boundedly into the
   weak Lorentz space $L_{1/2, \infty}(G_m)$, proved via exact Abel summation
   $R^* f \le 2 \sigma^* f$ and Weisz's Theorem W.
2. **Theorem 2 (Critical weighted strong-type $(H_{1/2}, L_{1/2})$ and sharpness)**:
   - **(a)** $\widetilde{R}^*$ maps $H_{1/2}(G_m)$ boundedly into $L_{1/2}(G_m)$.
   - **(b)** For every nondecreasing $\varphi : \mathbb{N}_+ \to [1, \infty)$ satisfying
     $\limsup_{n \to \infty} \frac{\log(n + 1)}{\varphi(n)} = +\infty$, the maximal operator
     $\sup_{n \ge 1} |R_n f| / \varphi(n)$ is unbounded from $H_{1/2}(G_m)$ to $L_{1/2}(G_m)$.
3. **Theorem 3 (Subcritical weighted strong-type $(H_p, L_p)$ and weak-type sharpness,
   $0 < p < 1/2$)**:
   - **(a)** For $0 < p < 1/2$, $\widetilde{R}_p^*$ maps $H_p(G_m)$ boundedly into $L_p(G_m)$.
   - **(b)** For $0 < p < 1/2$ and every nondecreasing $\varphi : \mathbb{N}_+ \to [1, \infty)$
     satisfying $\limsup_{n \to \infty} \frac{(n + 1)^{1/p - 2}}{\log(n + 1)\,\varphi(n)} = +\infty$,
     the maximal operator $\sup_{n \ge 1} |R_n f| / \varphi(n)$ is unbounded even from $H_p(G_m)$
     to the weak space $L_{p, \infty}(G_m)$.

## Section-to-Module Mapping

| Paper section & items (`arXiv:1410.7975v1`) | Lean module(s) | Key declarations (`VilenkinHarmonic` / `Papers.arxiv_1410_7975`) |
|:--- |:--- |:--- |
| §1 Theorem W (Weisz maximal Fejér weak-$(1/2, \infty)$) | `PaperLib/Analysis/Vilenkin/MaximalFejer.lean` | `VilenkinHarmonic.mul_vilenkinMeasure_vilenkinMartingaleFejerMax_gt_le`, `VilenkinHarmonic.eLorentzNorm_vilenkinMartingaleFejerMax_le`, `VilenkinHarmonic.memLorentz_vilenkinMartingaleFejerMax` |
| §2 Vilenkin group $G_m$, Haar measure $\mu$, intervals $I_n(x)$, shell partition (2) | `PaperLib/Analysis/Vilenkin/Basic.lean` | `VilenkinHarmonic.VilenkinGroup`, `VilenkinHarmonic.vilenkinModulus`, `VilenkinHarmonic.vilenkinDigit`, `VilenkinHarmonic.vilenkinMeasure`, `VilenkinHarmonic.isAddHaarMeasure_vilenkinMeasure`, `VilenkinHarmonic.vilenkinInterval`, `VilenkinHarmonic.compl_vilenkinZeroInterval_eq_biUnion` |
| §2 Vilenkin characters $\psi_n$, $L^2$ basis, $S_n$, $\sigma_n$, $D_{M_n}$ (3), $\|K_n\|_{L^1}$ (4) | `PaperLib/Analysis/Vilenkin/{Fourier,FejerKernelBound}.lean` | `VilenkinHarmonic.vilenkinRademacher`, `VilenkinHarmonic.vilenkinChar`, `VilenkinHarmonic.vilenkinHilbertBasis`, `VilenkinHarmonic.vilenkinDirichletKernel_vilenkinModulus`, `VilenkinHarmonic.integral_norm_vilenkinFejerKernel_le` |
| §2 Filtration $\mathcal{F}_n$, Hardy spaces $H_p(G_m)$, $p$-atoms, martingale Fourier series | `PaperLib/Analysis/Vilenkin/{Filtration,MartingaleFourier}.lean` | `VilenkinHarmonic.vilenkinFiltration`, `VilenkinHarmonic.MemVilenkinHardy`, `VilenkinHarmonic.eVilenkinHardyNorm`, `VilenkinHarmonic.IsMeanZeroVilenkinAtom`, `VilenkinHarmonic.IsSimpleVilenkinAtom`, `VilenkinHarmonic.vilenkinMartingalePartialSum`, `VilenkinHarmonic.vilenkinMartingaleFejerMax` |
| §2 & §5.1 Riesz means $R_n f$, kernels $L_n$, maximal operators $R^*, \widetilde{R}^*, \widetilde{R}_p^*$, Abel summation (10)–(12) | `Papers/arxiv_1410_7975/Defs.lean` | `vilenkinRieszLogMean`, `vilenkinRieszLogKernel`, `vilenkinMartingaleRieszLogMean`, `vilenkinMartingaleRieszLogMax`, `vilenkinWeightedRieszLogMax`, `vilenkinSubcritRieszLogMax`, `vilenkinPhiRieszLogMax`, `vilenkinMartingaleRieszLogMean_eq_abel_fejerMean`, `vilenkinMartingaleRieszLogMax_le_two_mul_fejerMax` |
| §4 Lemmas 2, 3, and 4 (Equations (8)–(9)) & off-support shell estimates (13)–(15), (23)–(25) | `PaperLib/Analysis/Vilenkin/FejerKernelBound.lean`, `Papers/arxiv_1410_7975/Kernels.lean` | `VilenkinHarmonic.vilenkinFejerKernel_vilenkinModulus_of_mem_sdiff`, `VilenkinHarmonic.setIntegral_norm_vilenkinFejerKernel_sub_le_of_mem_twoJump_level`, `setIntegral_sum_norm_vilenkinFejerKernel_div_le_of_mem_twoJump_level`, `setIntegral_sum_norm_vilenkinFejerKernel_div_le_of_mem_singleJump`, `norm_vilenkinRieszLogMean_div_log_le_of_mem_twoJump`, `log_mul_norm_vilenkinRieszLogMean_div_rpow_le_of_mem_singleJump` |
| §4 Lemma 1 (Equation (7)) & §3 Theorems 1, 2(a), 3(a) | `PaperLib/Analysis/Vilenkin/AtomicDecomposition.lean`, `Papers/arxiv_1410_7975/Boundedness.lean` | `memVilenkinHardy_iff_exists_isSimpleVilenkinAtom_partialSum`, `memVilenkinHardy_iff_exists_real_isSimpleVilenkinAtom_partialSum`, `eLorentzNorm_vilenkinMartingaleRieszLogMax_le`, `eLpNorm_vilenkinWeightedRieszLogMax_le`, `eLpNorm_vilenkinSubcritRieszLogMax_le` |
| §3 Theorems 2(b) (Equation (5)), 3(b) (Equation (6)), joint mixed-radix non-vacuity & Note 1 witness | `Papers/arxiv_1410_7975/MainResults.lean` | `exists_gt_eLpNorm_vilenkinPhiRieszLogMax_half`, `not_exists_eLpNorm_vilenkinPhiRieszLogMax_half_le`, `exists_gt_mul_vilenkinMeasure_vilenkinPhiRieszLogMax_gt`, `not_exists_eLorentzNorm_vilenkinPhiRieszLogMax_le`, `mixedRadix_rieszLogMax_joint_nonvacuity` |

## Building & Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_1410_7975'
```
