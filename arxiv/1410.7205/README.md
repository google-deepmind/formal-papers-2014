# Strong Convergence of Two-Dimensional Walsh–Fourier Series

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **George Tephnadze**, *"Strong convergence of two-dimensional Walsh-Fourier series"*, `arXiv:1410.7205v1` (*Ukrainian Mathematical Journal*, 65, No. 6 (2013), 822–834), formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero external axiom pillars.

## Formalization Notes

The notes below record one statement discrepancy encountered while formalizing George Tephnadze, *"Strong convergence of two-dimensional Walsh-Fourier series"*, `arXiv:1410.7205v1` (2014-10-04).

---

### 1. Exceptional Constant Atom $a \equiv 1$ in the Atomic Decomposition of $H_p(G \times G)$

- **Source location**: `arXiv:1410.7205v1` (`main.tex`), Section 2 definition of $p$-atom (lines 321–331) and Section 4, Lemma 1 (lines 357–374).
- **Description**: Section 2 defines a bounded measurable function $a$ to be a $p$-atom if there exists a two-dimensional dyadic square $I \times I$ such that $\mathrm{supp}(a) \subseteq I \times I$, $\|a\|_\infty \le \mu(I \times I)^{-1/p}$, and $\int_{I \times I} a\, d\mu = 0$. Section 4, Lemma 1 (citing F. Weisz, *Martingale Hardy spaces and their Applications in Fourier analysis*, Lecture Notes in Mathematics 1568, Springer, 1994, Definition 2.1 and Theorem 2.2, p. 22) then states that an arbitrary martingale $f \in H_p(G \times G)$ ($0 < p \le 1$) admits a representation $f_{n,n} = \sum_{k=0}^\infty \mu_k E_{n,n} a_k$ into $p$-atoms with $\sum_{k=0}^\infty |\mu_k|^p < \infty$.
  In Weisz's definition on a probability space, a $p$-atom is either a mean-zero dyadic atom as above **or** the exceptional constant function $a \equiv 1$ on $G \times G$. If $p$-atoms are restricted to have zero integral, then every atom $a_k$ satisfies $(E_{0,0} a_k)(z) = \int_{G \times G} a_k\, d\mu = 0$, forcing $f_{0,0} \equiv 0$ for every series $\sum_{k=0}^\infty \mu_k E_{n,n} a_k$. Consequently, nonzero constant martingales such as $f_{n,n} \equiv 1$ belong to $H_p(G \times G)$ with $\|f\|_{H_p} = 1$, yet admit no decomposition into purely mean-zero atoms.
- **Lean counterexample**: `Papers.arxiv_1410_7205.not_exists_meanZeroAtomDecomp_const_one` in `Papers/arxiv_1410_7205/AtomicDecomp.lean` proves that for every $0 < p \le 1$, the constant martingale `fun _ _ ↦ (1 : ℝ)` satisfies `MemHardyMartingale p` with `hardyMartingaleNorm p (fun _ _ ↦ (1 : ℝ)) = 1`, while no sequence of mean-zero $p$-atoms (`IsMeanZeroAtom p`) and $\ell^p$ weights satisfies `IsMeanZeroAtomDecomp`.
- **Formalized resolution**: `Defs.lean` defines both `IsMeanZeroAtom` (strictly mean-zero dyadic $p$-atoms) and Weisz's full notion `IsAtom p a` (`(∀ z, a z = 1) ∨ IsMeanZeroAtom p a`). `AtomicDecomp.lean` proves both the full Lemma 1 characterization of $H_p(G \times G)$ using `IsAtom` (`memHardyMartingale_iff_exists_atomDecomp` and `exists_constants_hardyMartingaleNorm_equiv_atomDecompQuasiNorm`) and the exact characterization of the mean-zero subspace $\{f \in H_p(G \times G) \mid f_{0,0} = 0\}$ using `IsMeanZeroAtom` (`memHardyMartingale_and_zero_iff_exists_meanZeroAtomDecomp`). In `AtomBound.lean`, the uniform strong convergence bound (`exists_uniform_bound_atom_quadratical_partialSum`) is verified on both mean-zero atoms and the constant atom $a \equiv 1$, so Theorem 1 (`exists_bound_strong_convergence_martingale`) holds unconditionally for all $f \in H_p(G \times G)$.

## Source & Attribution

- **Title**: *Strong convergence of two-dimensional Walsh-Fourier series*
- **Author(s)**: George Tephnadze
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1410.7205 (`arXiv:1410.7205v1`, submitted 2014-10-04); *Ukrainian Mathematical Journal* (UMJ), 65, N6, (2013), 822–834
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/, legal code: https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Let $G = \prod_{k=0}^\infty \mathbb{Z}_2$ be the Cantor dyadic group (`CantorDyadicGroup`) equipped with its normalized Haar probability measure $\mu$, and let $G \times G$ carry the product Haar probability measure (`haarProd`) and the diagonal two-dimensional dyadic filtration $(\mathcal{F}_{n,n})_{n \in \mathbb{N}}$ (`dyadicFiltration`) generated by dyadic squares $I_n(x) \times I_n(y)$ of measure $2^{-n} \times 2^{-n} = 4^{-n}$. For a one-parameter dyadic martingale $f = (f_{n,n})_{n \in \mathbb{N}}$ in the martingale Hardy space $H_p(G \times G)$ (`MemHardyMartingale p f`, defined by $\|f\|_{H_p} = \|\sup_{n \in \mathbb{N}} |f_{n,n}|\|_{L_p} < \infty$), let $S_{M,N} f$ (`martingalePartialSum2D M N f`) denote the rectangular partial sums of its two-dimensional Paley–Walsh–Fourier series.

Every definition, auxiliary lemma, and main theorem of `arXiv:1410.7205v1` is proved under standard Lean axioms:

1. **Atomic decomposition of $H_p(G \times G)$ for $0 < p \le 1$ (Section 4, Lemma 1)**:
   - `Papers.arxiv_1410_7205.memHardyMartingale_iff_exists_atomDecomp` and `Papers.arxiv_1410_7205.eHardyMartingaleNorm_lt_top_iff_exists_atomDecomp`: a martingale $f$ belongs to $H_p(G \times G)$ ($0 < p \le 1$) if and only if $f_{n,n} = \sum_{k=0}^\infty \mu_k E_{n,n} a_k$ pointwise with $\sum_{k=0}^\infty |\mu_k|^p < \infty$ and $p$-atoms $a_k$ (`IsAtom p (a k)`), proved via predictable child-maximal stopping times and Doob martingale convergence.
   - `Papers.arxiv_1410_7205.exists_constants_hardyMartingaleNorm_equiv_atomDecompQuasiNorm`: two-sided quasi-norm equivalence $\|f\|_{H_p} \sim \inf \bigl(\sum_{k=0}^\infty |\mu_k|^p\bigr)^{1/p}$ (`atomDecompQuasiNorm`).
   - `Papers.arxiv_1410_7205.memHardyMartingale_and_zero_iff_exists_meanZeroAtomDecomp`: characterization of the mean-zero subspace $\{f \in H_p(G \times G) \mid f_{0,0} = 0\}$ via strictly mean-zero $p$-atoms (`IsMeanZeroAtom`).
2. **Strong convergence of quadratical Walsh–Fourier partial sums for $0 < p < 1$ (Section 3, Theorem 1 & Section 5)**:
   - `Papers.arxiv_1410_7205.exists_uniform_bound_atom_quadratical_partialSum`: uniform bound $\sum_{n=1}^\infty \|S_{n,n} a\|_{L_p}^p / n^{3 - 2p} \le C_p$ over all two-dimensional dyadic $p$-atoms $a$, decomposing $G \times G$ into the four dyadic regions $\overline{I}_N \times \overline{I}_N$, $\overline{I}_N \times I_N$, $I_N \times \overline{I}_N$, and $I_N \times I_N$.
   - `Papers.arxiv_1410_7205.exists_bound_strong_convergence_martingale` (together with Bochner-integral form `exists_bound_strong_convergence_martingale_integral` and `ℝ≥0∞` form `exists_bound_strong_convergence_martingale_ennreal`): for every $0 < p < 1$, there exists $c_p > 0$ such that for all $f \in H_p(G \times G)$,
     $$\sum_{n=1}^\infty \frac{\|S_{n,n} f\|_{L_p}^p}{n^{3 - 2p}} \le c_p \|f\|_{H_p}^p.$$
   - `Papers.arxiv_1410_7205.exists_bound_strong_convergence_fun`: function-level specialization to integrable functions $g \in L_1(G \times G)$ whose diagonal dyadic maximal function (`eDyadicMaximal g`) lies in $L_p(G \times G)$ via `regularMartingale g`.
3. **Sharpness of the weight $n^{-(3 - 2p)}$ in $\mathrm{weak}\text{-}L_p$ (Section 3, Theorem 2 & Section 5)**:
   - `Papers.arxiv_1410_7205.exists_martingale_eWeakLpNorm_weighted_tsum_eq_top` and `Papers.arxiv_1410_7205.exists_martingale_weakLpNorm_weighted_sum_tendsto_atTop`: for every $0 < p < 1$ and every nondecreasing function $\Phi : \mathbb{N} \to [1, \infty)$ satisfying $\lim_{n \to \infty} \Phi(n) = +\infty$, there exists a martingale $f \in H_p(G \times G)$ such that
     $$\sum_{n=1}^\infty \frac{\|S_{n,n} f\|_{\mathrm{weak}\text{-}L_p}^p \Phi(n)}{n^{3 - 2p}} = \infty.$$

Note: the background one-dimensional and two-dimensional results surveyed for context in Section 1 (Simon's 1D $H_1$ and $H_p$ bounds, Weisz's restricted rectangular two-parameter bound, and the $p = 1$ logarithmic bound of Goginava and Gogoladze, `main.tex` lines 86–140) are historical literature citations rather than theorems proved in the paper, and are outside the scope of this formalization.

## Module Overview

| Module | Source Sections (`main.tex`) | Mathematical Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_1410_7205/Defs.lean` | Section 2 (lines 150–332) | 1D/2D Paley–Walsh characters, Dirichlet kernel identities (3), (4), (7), product Haar measure `haarProd`, dyadic squares and diagonal filtration `dyadicFiltration`, martingale Hardy space `MemHardyMartingale`, weak-$L_p$ quasi-norm `eWeakLpNorm` / `weakLpNorm`, and $p$-atoms `IsMeanZeroAtom` / `IsAtom`. |
| `Papers/arxiv_1410_7205/AtomicDecomp.lean` | Section 4, Lemma 1 (lines 355–375) | Stopping-time atomic decomposition of $H_p(G \times G)$ for $0 < p \le 1$, infimal atomic quasi-norm equivalence (5), termwise Walsh–Fourier partial-sum convergence, and the constant-martingale counterexample for purely mean-zero atoms (`## Formalization Notes`). |
| `Papers/arxiv_1410_7205/AtomBound.lean` | Section 5, Proof of Theorem 1 (lines 378–635) | Uniform strong convergence inequality (6) over two-dimensional dyadic $p$-atoms via the four regional estimates (8), (9), (10), and (11). |
| `Papers/arxiv_1410_7205/StrongConvergence.lean` | Section 3, Theorem 1 & Section 5 (lines 335–341, 378–384, 635) | Theorem 1 strong convergence bound (2) on $H_p(G \times G)$ ($0 < p < 1$), specialization to $g \in L_1(G \times G)$ via `regularMartingale`, and non-constant intended-domain witness `walsh2D 1 1` at $p = 1/2$. |
| `Papers/arxiv_1410_7205/Sharpness.lean` | Section 3, Theorem 2 & Section 5 (lines 343–354, 637–823) | Lacunary frequency-block martingale construction (equations (12)–(19)) proving Theorem 2 in both `ℝ≥0∞` series and real partial-sum forms. |
| `Papers/arxiv-1410.7205.lean` | Umbrella | Re-exports all five modules under `namespace Papers.arxiv_1410_7205`. |

See `## Formalization Notes` for a note on the inclusion of the exceptional unit constant atom $a \equiv 1$ in Lemma 1.
