# Strong Convergence Theorems of Walsh–Fejér Means (`arXiv:1410.7636v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Self-contained Lean 4 formalization of George Tephnadze, *"Strong convergence theorems of
Walsh–Fejér means"*, `arXiv:1410.7636v1`.

All definitions, cited harmonic-analysis prerequisites, auxiliary lemmas, and main theorems in the
compiled source are formalized and proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom `megatheorem` axioms and zero unproved
conjectures.

## Formalization Notes

The notes below record minor hypothesis clarifications and statement or proof-step discrepancies
encountered while formalizing George Tephnadze, *"Strong convergence theorems of Walsh–Fejér
means"*, `arXiv:1410.7636v1` (`main.tex`). None of these items affect the validity of the paper's
main theorems (**Theorem 1(a)**, **Theorem 1(b)**, and **Theorem 2**); each boundary or formula
discrepancy is accompanied by a compiling Lean 4 counterexample on the Cantor dyadic group
$G = (\mathbb{Z}/2\mathbb{Z})^{\mathbb{N}}$ and the corresponding sharp formalized statement.

---

### 1. Abstract Prose Summary vs. Section 1 Clarification (`main.tex`, lines 43–47 vs. 95–114)

* **Compiled source location (`arXiv:1410.7636v1`)**: `main.tex`, lines 43–47 (Abstract):
  > *"As main result we prove that Fejér means of Walsh-Fourier series are uniformly bounded
  > operators from $H_p$ to $H_p$ $(0 < p \le 1/2)$."*
* **Note**: As Section 1 of `arXiv:1410.7636v1` itself explains (lines 95–114, citing
  Goginava's **Theorem G**), uniform $H_p(G) \to L^p(G)$ and $H_p(G) \to H_p(G)$ boundedness of the
  Walsh–Fejér means $\sigma_n$ holds only for $p > 1 / 2$ (**Theorem W1**) and fails for every
  $0 < p \le 1 / 2$. The main positive result established in the paper (equation `(2)` at lines
  96–101 and **Theorem 1(a)** at lines 395–404) is instead the weighted Cesàro–Fejér strong
  convergence inequality in $H_p(G)$.
* **Compiling counterexample**:
  `Papers.arxiv_1410_7636.not_exists_hardyENNorm_regular_fejerMean_le_of_le_half`
  (`Papers/arxiv_1410_7636/StrongConvergence.lean`), deduced from Goginava's Theorem G
  (`Papers.arxiv_1410_7636.exists_memHardy_iSup_eLpNorm_fejerMean_eq_top`), giving a counterexample
  to the existence of any constant $c \ge 0$ such that
  $\|\mathrm{regular}(\sigma_n F)\|_{H_p} \le c \|F\|_{H_p}$ for all $F \in H_p(G)$ and
  $n \in \mathbb{N}$ when $0 < p \le 1 / 2$.
* **Formalized main statement**:
  `Papers.arxiv_1410_7636.DyadicMartingale.exists_sum_hardyENNorm_regular_fejerMean_le` and
  `Papers.arxiv_1410_7636.DyadicMartingale.exists_sum_hardyNorm_regular_fejerMean_le`
  (`Papers/arxiv_1410_7636/StrongConvergence.lean`).

---

### 2. Countable Atomic $p$-Subadditivity in Lemma 1 (`main.tex`, lines 436–450)

* **Compiled source location (`arXiv:1410.7636v1`)**: `main.tex`, lines 436–450 (Section 4,
  **Lemma 1**, citing Weisz):
  > *"Suppose that an operator $T$ is sublinear and for some $0 < p \le 1$,
  > $\int_{\overline{I}} |Ta|^p \, d\mu \le c_p < \infty$, for every $p$-atom $a$, where $I$ denote
  > the support of the atom. If $T$ is bounded from $L_\infty$ to $L_\infty$, then
  > $\|TF\|_p \le c_p \|F\|_{H_p}$."*
* **Note**: The statement in Section 4 describes $T$ as "sublinear" without explicitly writing
  measurability or countable ($\sigma$-)sublinearity. On general non-regular dyadic martingales
  $F \in H_p(G)$ ($0 < p \le 1$), the atomic decomposition $F_n = \sum_{k=0}^\infty \mu_k S_{2^n} a_k$
  is an infinite series, so bare finite sublinearity does not control $T F$ from the action of $T$
  on atoms. Following Weisz's $\sigma$-sublinear convention, the formalization makes Borel
  measurability and countable atomic $p$-subadditivity (`hT_sub`:
  $|T F(x)|^p \le \sum_{k=0}^\infty |\mu_k|^p |T(\mathrm{regular}(a_k))(x)|^p$) explicit hypotheses;
  every operator to which Lemma 1 is applied in Section 5 satisfies these hypotheses.
* **Formalized statements**:
  `Papers.arxiv_1410_7636.DyadicMartingale.exists_const_lemma_weisz` and
  `Papers.arxiv_1410_7636.DyadicMartingale.exists_eLpNorm_le_hardyENNorm_of_lemma_weisz`
  (`Papers/arxiv_1410_7636/AtomicFejerBounds.lean`).

---

### 3. Omitted Strict Ordering $k < l$ (and Index Typo $m \mapsto k$) in Lemma 2 (`main.tex`, lines 452–469)

* **Compiled source location (`arXiv:1410.7636v1`)**: `main.tex`, lines 452–469 (Section 4,
  **Lemma 2**):
  > *"Let $x \in I_{l+1}(e_k + e_l)$, $k = 0, \dots, M - 2$, $l = 0, \dots, M - 1$. Then
  > $\int_{I_M} |K_n(x + t)| \, d\mu(t) \le \frac{c \, 2^{l + k}}{n \, 2^M}$ for $n > 2^M$.
  > Let $x \in I_M(e_k)$, $m = 0, \dots, M - 1$. Then
  > $\int_{I_M} |K_n(x + t)| \, d\mu(t) \le \frac{c \, 2^k}{2^M}$ for $n > 2^M$."*
* **Note**: In the first inequality of Lemma 2, the strict index ordering $k < l$ is omitted
  from the statement (it is later supplied when Lemma 2 is applied at line 617 in the complement
  decomposition `(3)` of $\overline{I_M}$). Without $k < l$, the inequality fails in both excluded
  regimes:
  1. When $k = l = 0$ and $M = 2$, $e_0 + e_0 = 0$ in $(\mathbb{Z}/2\mathbb{Z})^{\mathbb{N}}$, so
     $0 \in I_1(e_0 + e_0) = I_1$, and for $n = 2^m$ ($m \ge 3$) one has
     $\int_{I_2} |K_{2^m}(0 + t)| \, d\mu(t) \ge \int_{I_m} K_{2^m}(t) \, d\mu(t) \ge 1 / 2$,
     whereas $c / (4 \cdot 2^m) \to 0$ as $m \to \infty$.
  2. When $k = 1 > l = 0$ and $M \ge 3$, $e_0 \in I_1(e_1 + e_0)$, and for $n = 2^M + 2^{M+1} =
     3 \cdot 2^M$ one has $|K_n(e_0 + t)| = 1 / 6$ on $I_{M+1}(e_M) \subseteq I_M$, giving
     $\int_{I_M} |K_n(e_0 + t)| \, d\mu(t) \ge \frac{1}{12 \cdot 2^M}$, which cannot be bounded by
     $\frac{2 c}{n \, 2^M} = \frac{2 c}{3 \cdot 4^M}$ uniformly as $M \to \infty$.
  In the second sentence (line 463), the index range is printed as $m = 0, \dots, M - 1$ for
  $k = 0, \dots, M - 1$.
* **Compiling counterexamples**:
  `Papers.arxiv_1410_7636.not_exists_const_lemma_goginava_unrestricted_eq` ($k = l = 0$) and
  `Papers.arxiv_1410_7636.not_exists_const_lemma_goginava_unrestricted_ne` ($k = 1 > l = 0$) in
  `Papers/arxiv_1410_7636/KernelEstimates.lean`.
* **Amended formalized statements**:
  `Papers.arxiv_1410_7636.integral_originDyadicCylinder_abs_walshFejerKernel_le_of_bitPair` and
  `Papers.arxiv_1410_7636.exists_const_lemma_goginava_bitPair` (for $k < l < M$ and $2^M < n$),
  and `Papers.arxiv_1410_7636.integral_originDyadicCylinder_abs_walshFejerKernel_le_of_bitVec` and
  `Papers.arxiv_1410_7636.exists_const_lemma_goginava_bitVec` (for $k < M$ and $2^M < n$) in
  `Papers/arxiv_1410_7636/KernelEstimates.lean`.

---

### 4. Boundary Run $l_1 = 0$ in Lemma 3 (`main.tex`, lines 474–545)

* **Compiled source location (`arXiv:1410.7636v1`)**: `main.tex`, lines 474–482 and 539–543
  (Section 4, **Lemma 3**):
  > *"Let $n = \sum_{i=1}^s \sum_{k=l_i}^{m_i} 2^k$, where
  > $0 \le l_1 \le m_1 \le l_2 - 2 < l_2 \le m_2 \le \dots \le l_s - 2 < l_s \le m_s$. Then
  > $n |K_n(x)| \ge \frac{2^{2 l_i}}{16}$ for $x \in I_{l_i + 1}(e_{l_i - 1} + e_{l_i})$."*
* **Note**: When the lowest binary run starts at $l_1 = 0$ (i.e., $n$ is odd), the coordinate
  index $l_1 - 1 = -1$ in $e_{l_1 - 1}$ is not a natural number, and lines 509–510 evaluate
  $2^{l_i} K_{2^{l_i}}(x) = 2^{2 l_i} / 4$ via Gát's formula `(8)`, which requires $0 \le t < n$
  (here $t = l_i - 1 < l_i$, vacuous at $l_i = 0$). Indeed, for $n = 3 = 2^0 + 2^1$ ($s = 1$,
  $l_1 = 0$, $m_1 = 1$) one has $3 |K_3(e_0 + e_1)| = 0 < 1 / 16$, and for $n = 7 = 2^0 + 2^1 + 2^2$
  ($s = 1$, $l_1 = 0$, $m_1 = 2$) every order-$1$ dyadic cylinder $I_1(y)$ contains a point where
  $K_7(x) = 0$. Every higher run ($i \ge 2$) automatically satisfies $l_i \ge m_1 + 2 \ge 2 \ge 1$,
  so the pointwise lower bound holds for every run with $l_i \ge 1$, and the downstream global
  $L^{1/2}$ lower bound $\int_G (n |K_n(x)|)^{1/2} \, d\mu(x) \ge c \, V(n)$ used in the proof of
  **Theorem 2** (lines 970–976, where the summation lower index is printed as $i = 0$ instead of
  $i = 1$) holds unconditionally for **all** $n \in \mathbb{N}$ (combining the $l_i \ge 1$ runs for
  $s \ge 2$ with $\int_G (n |K_n|)^{1/2} \, d\mu \ge 1 / 4$ when $s = 1$ and $l_1 = 0$).
* **Compiling counterexamples**:
  `Papers.arxiv_1410_7636.mul_abs_walshFejerKernel_three_bitVec_zero_add_one`,
  `Papers.arxiv_1410_7636.exists_mem_dyadicCylinder_one_walshFejerKernel_seven_eq_zero`, and
  `Papers.arxiv_1410_7636.not_exists_one_cylinder_lemma_tephnadze_seven` in
  `Papers/arxiv_1410_7636/KernelEstimates.lean`.
* **Amended formalized statements**:
  `Papers.arxiv_1410_7636.IsBinRunDecomp.le_mul_abs_walshFejerKernel` (requiring $1 \le l_i$) and
  the unconditional global estimate
  `Papers.arxiv_1410_7636.natBinVariation_div_le_integral_rpow_half_mul_walshFejerKernel` (valid
  for all $n \in \mathbb{N}$) in `Papers/arxiv_1410_7636/KernelEstimates.lean`.

---

### 5. Test-Function Subscript and Fine's Variation Constant in the Proof of Theorem 2 (`main.tex`, lines 912–943 & 978–982)

* **Compiled source location (`arXiv:1410.7636v1`)**: `main.tex`, lines 913, 940, and 978–982 (plus
  minor notation in Theorem 2 at lines 421–430 and 991):
  1. Lines 913 and 940 write $F_m = 2^m (D_{2^m + 1} - D_{2^m})$, whereas equations `(37)`–`(38)`
     (lines 918–933) expand $\widehat{F}_m(i) = 2^m$ for $i = 2^m, \dots, 2^{m+1} - 1$, which is the
     spectrum of the Dirichlet-difference atom $2^m (D_{2^{m+1}} - D_{2^m})$.
  2. Lines 978–982 quote Fine's asymptotic as
     $\frac{1}{n \log n} \sum_{k=1}^n V(k) = \frac{1}{4 \log 2} + o(1)$.
  3. Theorem 2 (lines 421–430 and 991) opens with a vestigial "Let $F \in H_{1/2}$" before taking
     $\sup_{\|F\|_{H_p} \le 1}$ (writing $H_p$ for $H_{1/2}$).
* **Note**:
  1. For every $m \ge 1$, the literal difference $2^m (D_{2^m + 1} - D_{2^m})$ equals the single
     scaled Walsh character $2^m w_{2^m}$, whose $(2^m + 1)$-st Walsh–Fourier coefficient vanishes
     (contradicting `(37)`) and whose $H_{1/2}(G)$ quasinorm equals $2^m > 1$ (contradicting
     `\|F_m\|_{H_{1/2}} \le 1` in `(39)`). Replacing $D_{2^m + 1}$ by $D_{2^{m+1}}$ restores
     `(37)`–`(40)` with $\|F_m\|_{H_{1/2}} = 1$. (At line 955, $\sum_{j=1}^n (D_{j + 2^m} -
     D_{2^m}) = w_{2^m} \sum_{j=1}^n D_j$ carries the unimodular factor $w_{2^m}$, which drops out
     under $|\cdot|$.)
  2. For binary variation $V(k) = k_0 + \sum_{j=1}^\infty |k_j - k_{j-1}|$, the exact dyadic block
     sum is $\sum_{k=1}^{2^m - 1} V(k) = (m + 1) 2^{m - 1}$, so the asymptotic constant in natural
     logarithms is $\frac{1}{2 \log 2}$ rather than $\frac{1}{4 \log 2}$ (the binary digit sum
     $s_2(k)$ and binary variation $V(k)$ share the same asymptotic mean
     $\frac{1}{2} \log_2 n = \frac{1}{2 \log 2} \log n$, whereas the number of maximal binary
     $1$-runs $s(k) = V(k) / 2$ — and Fine's 1949 Cesàro slope for the Walsh–Dirichlet Lebesgue
     constants $L_k = \|D_k\|_1$ — has half that mean, $\frac{1}{4 \log 2} \log n$). Since
     $\frac{1}{2 \log 2} > 0$, the divergence conclusion of Theorem 2 is unaffected.
* **Compiling counterexamples**:
  `Papers.arxiv_1410_7636.literal_line913_walshDirichlet_sub_discrepancy`
  (`Papers/arxiv_1410_7636/StrongDivergence.lean`) and
  `Papers.arxiv_1410_7636.not_tendsto_sum_natBinVariation_quarter_log2`
  (`Papers/arxiv_1410_7636/KernelEstimates.lean`, alongside the true limit `(2 * Real.log 2)⁻¹` in
  `MeasureTheory.tendsto_sum_natBinVariation_div_mul_log` in
  `PaperLib/Analysis/WalshSeries/Group.lean`).
* **Formalized main statements**:
  `Papers.arxiv_1410_7636.iSup_sum_eLpNorm_fejerMean_half_eq_top`,
  `Papers.arxiv_1410_7636.forall_exists_memHardy_half_le_avg_sum_fejerMean`, and
  `Papers.arxiv_1410_7636.forall_exists_memHardy_half_le_avg_sum_fejerMean_integral`
  (`Papers/arxiv_1410_7636/StrongDivergence.lean`).

## Source & Attribution

* **Title**: *Strong convergence theorems of Walsh–Fejér means*
* **Author**: George Tephnadze (Department of Mathematics, Faculty of Exact and Natural Sciences,
  Tbilisi State University)
* **Source**: [`https://arxiv.org/abs/1410.7636`](https://arxiv.org/abs/1410.7636), formalized
  version `arXiv:1410.7636v1` (2014-10-04); journal publication in *Acta Mathematica Hungarica* 142
  (2014), 244–259, DOI: [`10.1007/s10474-013-0361-5`](https://doi.org/10.1007/s10474-013-0361-5)
* **Copyright & Public-Domain Dedication**: Original preprint authored by George Tephnadze (2014)
  and made available on arXiv under the Creative Commons Public Domain Certification / Dedication.
* **Source Paper License**: Creative Commons Public Domain Dedication
  (`http://creativecommons.org/licenses/publicdomain/`, succeeded by CC0 1.0 Universal Public
  Domain Dedication, `https://creativecommons.org/publicdomain/zero/1.0/`, legal code
  `https://creativecommons.org/publicdomain/zero/1.0/legalcode`).
* **Disclaimer of Warranties**: The source work and this adaptation are provided "as is", without
  warranties or representations of any kind (see the Creative Commons Public Domain Dedication and
  Section 4(b) of CC0 1.0 Universal, `https://creativecommons.org/publicdomain/zero/1.0/legalcode`).
* **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-1410.7636.lean` and
  `Papers/arxiv-1410.7636/*.lean`) and companion documentation (`README.md`) constitute
  an AI-generated Lean 4 formalization adapted from `arXiv:1410.7636v1`, translating its
  definitions, statements, and proofs into machine-checked Lean 4. No endorsement by or affiliation
  with the original author or publisher is implied.

## Mathematical Overview

Let $G = (\mathbb{Z}/2\mathbb{Z})^{\mathbb{N}}$ denote the Cantor dyadic group equipped with its
normalized Haar probability measure $\mu$, dyadic cylinders $I_n(x)$, dyadic filtration
$(\mathcal{F}_n)_{n \ge 0}$, Walsh–Paley orthonormal system $(w_n)_{n \ge 0}$, partial-sum
operators $S_n$, and Walsh–Fejér (Cesàro) means $\sigma_n = \frac{1}{n} \sum_{k=1}^n S_k$. For a
dyadic martingale $F = (F_n)_{n \ge 0}$, the maximal Hardy space $H_p(G)$ ($0 < p < \infty$) is
defined by the quasinorm $\|F\|_{H_p} = \|\sup_{n \in \mathbb{N}} |F_n|\|_{L^p(G, \mu)}$.

While Weisz (**Theorem W1**) showed that $\|\sigma_k F\|_{H_p} \le c_p \|F\|_{H_p}$ uniformly in $k$
whenever $p > 1 / 2$, Goginava (**Theorem G**) proved that for every $0 < p \le 1 / 2$ there exists
$F \in H_p(G)$ with $\sup_n \|\sigma_n F\|_{L^p(G)} = \infty$. Tephnadze's main results establish
the sharp strong Cesàro–Fejér summability and divergence behavior across the critical regime
$0 < p \le 1 / 2$:

1. **Theorem 1(a) (Strong $H_p$ convergence for $0 < p \le 1 / 2$)**: There exists a constant
   $c_p > 0$ depending only on $p$ such that for every $F \in H_p(G)$ and every integer $n \ge 2$,
   $$\frac{1}{(\log n)^{\lfloor 1 / 2 + p \rfloor}} \sum_{m=1}^n
     \frac{\|\sigma_m F\|_{H_p}^p}{m^{2 - 2p}} \le c_p \|F\|_{H_p}^p$$
   (with the $n = 1$ term satisfying $\|\sigma_1 F\|_{H_p} \le \|F\|_{H_p}$ separately so that the
   logarithmic denominator $\log n$ is evaluated strictly on $n \ge 2$).
2. **Theorem 1(b) (Sharpness of the polynomial weight $m^{2 - 2p}$ for $0 < p < 1 / 2$)**: For any
   $0 < p < 1 / 2$ and any nondecreasing weight $\Phi : \mathbb{N}_+ \to [1, \infty)$ satisfying
   $$\limsup_{k \to \infty} \frac{2^{k(2 - 2p)}}{\Phi(2^k)} = \infty,$$
   there exists $F \in H_p(G)$ such that
   $$\sum_{m=1}^\infty \frac{\|\sigma_m F\|_{L^{p, \infty}}^p}{\Phi(m)} = \infty.$$
3. **Theorem 2 (Sharpness of the logarithmic factor $\log n$ at the endpoint $p = 1 / 2$)**:
   $$\sup_{n \ge 1} \sup_{\|F\|_{H_{1/2}} \le 1} \frac{1}{n} \sum_{m=1}^n
     \|\sigma_m F\|_{L^{1/2}}^{1/2} = \infty.$$

## Section-to-Module Mapping

| Source section / result (`arXiv:1410.7636v1`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 2: Cantor group $G$, cylinders $I_n(x)$, Rademacher & Walsh–Paley system, variation $V(n)$, kernels $D_n$ & $K_n$ | `PaperLib/Analysis/WalshSeries/{Group,Kernels}.lean` | `MeasureTheory.CantorGroup`, `MeasureTheory.dyadicCylinder`, `MeasureTheory.cantorMeasure`, `MeasureTheory.natBinVariation`, `MeasureTheory.IsBinRunDecomp`, `MeasureTheory.walshPaley`, `MeasureTheory.walshPaleyHilbertBasis`, `MeasureTheory.walshDirichletKernel`, `MeasureTheory.walshFejerKernel`, `MeasureTheory.integral_abs_walshFejerKernel_le_two` |
| Section 2: Dyadic martingales, $H_p(G)$, weak-$L^p$, **Theorem W2** (atomic decomposition), conjugate transforms `(11)`–`(12)` | `PaperLib/Analysis/WalshSeries/{Martingale,DyadicAtom,Atomic,AtomicCriterion,GoodLambda,RademacherKhintchine,Conjugate}.lean` | `MeasureTheory.DyadicMartingale`, `MeasureTheory.DyadicMartingale.hardyENNorm`, `MeasureTheory.DyadicMartingale.hardyNorm`, `MeasureTheory.weakLpENNorm`, `MeasureTheory.IsSimpleDyadicAtom`, `MeasureTheory.DyadicMartingale.memHardy_iff_exists_atomic_decomp`, `MeasureTheory.DyadicMartingale.exists_atomic_sInf_bounds`, `MeasureTheory.DyadicMartingale.exists_burkholder_khintchine_conjTransform`, `MeasureTheory.DyadicMartingale.exists_conjTransform_fejerMean_equiv` |
| Section 1: Simon's partial-sum strong convergence `(1)` ($0 < p \le 1$ and $p = 1$) | `Papers/arxiv_1410_7636/PartialSumBounds.lean` | `Papers.arxiv_1410_7636.DyadicMartingale.exists_sum_eLpNorm_partialSum_le_hardyENNorm`, `Papers.arxiv_1410_7636.DyadicMartingale.exists_sum_integral_abs_partialSum_le_hardyNorm`, `Papers.arxiv_1410_7636.DyadicMartingale.exists_sum_eLpNorm_partialSum_one_le_hardyENNorm`, `Papers.arxiv_1410_7636.DyadicMartingale.exists_sum_integral_abs_partialSum_one_le_hardyNorm` |
| Section 2 & Section 4: **Lemma 2** (Goginava), **Lemma 3** (Tephnadze), set $\mathbb{A}_{0,2}$, Fine's variation constant | `Papers/arxiv_1410_7636/KernelEstimates.lean` | `Papers.arxiv_1410_7636.integral_originDyadicCylinder_abs_walshFejerKernel_le_of_bitPair`, `Papers.arxiv_1410_7636.integral_originDyadicCylinder_abs_walshFejerKernel_le_of_bitVec`, `Papers.arxiv_1410_7636.IsBinRunDecomp.le_mul_abs_walshFejerKernel`, `Papers.arxiv_1410_7636.natBinVariation_div_le_integral_rpow_half_mul_walshFejerKernel`, `Papers.arxiv_1410_7636.walshSetA02` |
| Section 4 **Lemma 1** (Weisz) & Section 5 $L^p$ strong Fejér bounds (`(18)`, `(19)`, `(20)`) | `Papers/arxiv_1410_7636/AtomicFejerBounds.lean` | `Papers.arxiv_1410_7636.DyadicMartingale.exists_const_lemma_weisz`, `Papers.arxiv_1410_7636.DyadicMartingale.exists_eLpNorm_le_hardyENNorm_of_lemma_weisz`, `Papers.arxiv_1410_7636.abs_walshFejerMean_atom_le_of_bitPair`, `Papers.arxiv_1410_7636.abs_walshFejerMean_atom_le_of_bitVec`, `Papers.arxiv_1410_7636.exists_setIntegral_compl_abs_walshFejerMean_atom_rpow_le`, `Papers.arxiv_1410_7636.DyadicMartingale.exists_sum_eLpNorm_fejerMean_le_hardyENNorm`, `Papers.arxiv_1410_7636.DyadicMartingale.exists_eLpNorm_fejerMean_le_hardyENNorm_of_gt_half_le_one` |
| Section 3 & Section 5: **Theorem 1(b)** and **Theorem G** ($0 < p < 1 / 2$) | `Papers/arxiv_1410_7636/WeakDivergence.lean` | `Papers.arxiv_1410_7636.exists_memHardy_weakLp_fejerMean_diverges_of_lt_half`, `Papers.arxiv_1410_7636.exists_memHardy_tendsto_sum_weakLpNorm_fejerMean_div_atTop`, `Papers.arxiv_1410_7636.exists_memHardy_tsum_weakLpENNorm_fejerMean_div_eq_top`, `Papers.arxiv_1410_7636.memHardy_weakLp_fejerMean_diverges_max_rpow_of_lt_half`, `Papers.arxiv_1410_7636.exists_memHardy_iSup_eLpNorm_fejerMean_eq_top_of_lt_half` |
| Section 3 & Section 5: **Theorem 2** and **Theorem G** ($p = 1 / 2$) | `Papers/arxiv_1410_7636/StrongDivergence.lean` | `Papers.arxiv_1410_7636.iSup_sum_eLpNorm_fejerMean_half_eq_top`, `Papers.arxiv_1410_7636.forall_exists_memHardy_half_le_avg_sum_fejerMean`, `Papers.arxiv_1410_7636.forall_exists_memHardy_half_le_avg_sum_fejerMean_integral`, `Papers.arxiv_1410_7636.exists_memHardy_half_iSup_eLpNorm_fejerMean_eq_top` |
| Section 1, Section 3 & Section 5: **Theorem 1(a)** (`(2)` / `(17)`), **Theorem W1**, and unified **Theorem G** ($0 < p \le 1 / 2$) | `Papers/arxiv_1410_7636/StrongConvergence.lean` | `Papers.arxiv_1410_7636.DyadicMartingale.exists_sum_hardyENNorm_regular_fejerMean_le`, `Papers.arxiv_1410_7636.DyadicMartingale.exists_sum_hardyNorm_regular_fejerMean_le`, `Papers.arxiv_1410_7636.DyadicMartingale.hardyENNorm_regular_fejerMean_one_le`, `Papers.arxiv_1410_7636.DyadicMartingale.exists_hardyENNorm_regular_fejerMean_le_of_gt_half`, `Papers.arxiv_1410_7636.DyadicMartingale.exists_sum_hardyENNorm_regular_fejerMean_le_of_gt_half`, `Papers.arxiv_1410_7636.exists_memHardy_iSup_eLpNorm_fejerMean_eq_top` |
