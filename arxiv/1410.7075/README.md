# Formalization of *A note on the Vilenkin-Fourier coefficients* (`arXiv:1410.7075v1`)

## Source & Attribution

- **Title**: *A note on the Vilenkin-Fourier coefficients*
- **Author(s)**: George Tephnadze
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1410.7075 (`arXiv:1410.7075v1`); DOI: https://doi.org/10.1515/gmj-2013-0007; arXiv math.CA (2014)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

This formalization establishes **Theorem 1** of George Tephnadze (`arXiv:1410.7075v1`), characterizing the exact order of magnitude of Vilenkin--Fourier coefficients in the martingale Hardy spaces $H_p(G_m)$ ($0 < p < 1$) over bounded Vilenkin groups $G_m = \prod_{k=0}^\infty \mathbb{Z}/m_k\mathbb{Z}$ ($\sup_k m_k < \infty$). All definitions and proofs are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Upper bound (Theorem 1(a))**: For every bounded Vilenkin system $m$, every $0 < p < 1$, and every martingale $f \in H_p(G_m)$, there exists an explicit positive constant $c_p'(m)$ depending only on $m$ and $p$ such that
   $$|\widehat{f}(n)| \le c_p'(m)\, n^{1/p - 1}\, \|f\|_{H_p(G_m)} \qquad (n \ge 1),$$
   as well as $|\widehat{f}(n)| \le c_p(m)\, (n + 1)^{1/p - 1}\, \|f\|_{H_p(G_m)}$ for all $n \in \mathbb{N}$. The proof constructs the scaled partial-sum maximal operator
   $$\widetilde{S_p^*}(f)(x) := \sup_{n \in \mathbb{N}} \frac{|S_n f(x)|}{(n + 1)^{1/p - 1}},$$
   proves its $L^\infty(G_m) \to L^\infty(G_m)$ boundedness and uniform off-support $L^p$ boundedness on zero-mean simple $p$-atoms via Paley's Dirichlet kernel shell bounds, applies Weisz's sublinear atomic interpolation theorem to deduce $\widetilde{S_p^*} : H_p(G_m) \to L^p(G_m)$, and bounds $\widehat{f}(n)\psi_n = S_{n+1} f - S_n f$.
2. **Sharpness (Theorem 1(b))**: Conversely, for every bounded Vilenkin system $m$, every $0 < p < 1$, and every nondecreasing nonnegative weight $\Phi : \mathbb{N} \to \mathbb{R}$ satisfying $\limsup_{n \to \infty} n^{1/p - 1}/\Phi(n) = \infty$, there exists a real-valued zero-mean martingale $f_0 \in H_p(G_m)$ satisfying $\limsup_{n \to \infty} |\widehat{f_0}(n)|/\Phi(n) = \infty$. The construction extracts a sparse sequence of generalized place-value moduli $M_{\alpha_k}$ and assembles a convergent $\ell^p$-weighted series of zero-mean simple block $p$-atoms $a_{\alpha_k} = \frac{M_{\alpha_k}^{1/p - 1}}{M}(D_{M_{\alpha_k+1}} - D_{M_{\alpha_k}})$.

## Module Map

### Reusable Vilenkin Harmonic Analysis & Martingale Hardy Modules (`PaperLib/`)

- `PaperLib/Analysis/HarmonicAnalysis/VilenkinSystem/Basic.lean`: Vilenkin radix sequences (`PaperLib.VilenkinSystem.IsVilenkinSeq`, `PaperLib.VilenkinSystem.IsBoundedVilenkinSeq`), canonical benchmark sequences (`walshSeq`, `constVilenkinSeq`, `mixedVilenkinSeq`, `cantorUnboundedSeq`), compact abelian Vilenkin groups (`PaperLib.VilenkinSystem.VilenkinGroup`), normalized Haar product measure (`PaperLib.VilenkinSystem.vilenkinMeasure`), generalized place-value moduli $M_k$, $m$-ary digits $n_k$, clopen cylinder intervals $I_n(x)$, and concentric shell decompositions.
- `PaperLib/Analysis/HarmonicAnalysis/VilenkinSystem/Characters.lean`: generalized Rademacher functions $r_k$, Vilenkin characters $\psi_n$, Fourier coefficients $\widehat{f}(k)$, partial sums $S_n f$, Dirichlet kernels $D_n$, $D_{M_n} = M_n \mathbf{1}_{I_n(0)}$, Paley's decomposition, pointwise shell bounds, $L^1$ Lebesgue-constant bounds, $L^2(G_m, \mu_m)$ `HilbertBasis` completeness, Parseval's identity, Pontryagin dual exhaustion, and the Riemann--Lebesgue lemma.
- `PaperLib/Analysis/HarmonicAnalysis/VilenkinSystem/Martingale.lean`: Vilenkin coset filtrations $(\mathcal{F}_n)_{n \in \mathbb{N}}$, conditional expectations $E_n f = S_{M_n} f$, discrete-time Vilenkin martingales (`PaperLib.VilenkinSystem.VilenkinMartingale`), Fourier coefficient stabilization, $L^2$/$L^\infty$ bounded martingale representation, martingale maximal functions $f^*$, Hardy spaces $H_p(G_m)$ (`PaperLib.VilenkinSystem.MemMartingaleHp`), and zero-mean/general simple $p$-atoms with Fourier vanishing up to $M_N$.
- `PaperLib/Analysis/HarmonicAnalysis/VilenkinSystem/AtomicDecomposition.lean`: maximal parent-interval covers and predictable stopping times $\nu_j$, Weisz's atomic decomposition of $H_p(G_m)$ ($0 < p \le 1$) and its zero-mean subspace, Hardy quasinorm equivalence with atomic $\ell^p$ infima, and Weisz's sublinear operator interpolation theorem $H_p(G_m) \to L^p(G_m)$ (`PaperLib.VilenkinSystem.eLpNorm_le_of_sublinear_on_atoms`).

### Paper Formalization (`Papers/arxiv-1410.7075/`)

- `Papers/arxiv-1410.7075.lean`: root umbrella module exporting `Papers.arxiv_1410_7075.Sharpness`, `Papers.arxiv_1410_7075.UpperBound`, and the combined `Papers.arxiv_1410_7075.tephnadze_theorem_1`.
- `Papers/arxiv-1410.7075/UpperBound.lean`: scaled partial-sum maximal operator $\widetilde{S_p^*}$, $L^\infty \to L^\infty$ and off-support atomic $L^p$ estimates, $H_p(G_m) \to L^p(G_m)$ boundedness, Theorem 1(a) (`Papers.arxiv_1410_7075.norm_vilenkinMartingaleFourierCoeff_le_rpow` and `norm_vilenkinMartingaleFourierCoeff_le_succ_rpow`), and concrete non-vacuity instantiations on `walshSeq` and `mixedVilenkinSeq` at $p = 1/2$.
- `Papers/arxiv-1410.7075/Sharpness.lean`: block $p$-atoms, sparse modulus subsequence extraction, block martingale construction, Theorem 1(b) (`Papers.arxiv_1410_7075.exists_memMartingaleHp_limsup_ereal_vilenkinFourierCoeff_div_eq_top` and `ℝ≥0∞`/`Filter.atTop` variants), and concrete sharpness witnesses on `walshSeq` and `mixedVilenkinSeq` at $p = 1/2$.

## Formalization Notes

The following clarified hypotheses and minor proof-step adjustments were recorded during formalization of `arXiv:1410.7075v1`:

1. **Theorem 1(a) — Index lower bound ($n \ge 1$)**: Theorem 1(a) in `main.tex` states $|\widehat{f}(n)| \le c_p n^{1/p - 1} \|f\|_{H_p}$ without explicitly restricting $n \ge 1$. At the boundary index $n = 0$ with $0 < p < 1$, one has $0^{1/p - 1} = 0$, whereas the constant martingale $f \equiv 1 \in H_p(G_m)$ satisfies $\|f\|_{H_p(G_m)} = 1$ and $|\widehat{f}(0)| = 1 > 0$. The formalization adds the boundary hypothesis `1 ≤ n` to `norm_vilenkinMartingaleFourierCoeff_le_rpow` (and `tephnadze_theorem_1`) and also provides the unconditional $(n + 1)^{1/p - 1}$ estimate valid for every $n \in \mathbb{N}$ in `norm_vilenkinMartingaleFourierCoeff_le_succ_rpow`.
2. **Theorem 1(a) — Dependence of the constant on $M = \sup_k m_k$**: Although the source preamble fixes a bounded Vilenkin group $G_m$ ($\sup_k m_k < \infty$), Theorem 1(a) states that $c_p$ depends only on $p$. Across the family of bounded Vilenkin groups, no constant independent of $m$ suffices: for $p = 1/2$, $n = 1$, and the constant-radix sequence $m_j \equiv 2k$ ($k \ge 2$), the zero-mean martingale generated by $g = \mathbf{1}_{I_1(0)} - \mathbf{1}_{I_1(z)}$ (where $z_0 = k \bmod 2k$) satisfies $\|g\|_{H_{1/2}(G_m)} = k^{-2}$ and $|\widehat{g}(1)| = k^{-1}$, giving $|\widehat{g}(1)| / \|g\|_{H_{1/2}(G_m)} = k \to \infty$ as $k \to \infty$. The formalization makes the dependence on both $m$ (via `vilenkinSupBound m`) and $p$ explicit in `tephnadzeUpperConst m p` and `tephnadzeUpperSuccConst m p`.
3. **Proof of Theorem 1(a) — Constant factor in Equation (11)**: In the pointwise transition from partial sums to Fourier coefficients (compiled Equation (11)), splitting $\widehat{f}(n)\psi_n = S_{n+1} f - S_n f$ and scaling the $S_{n+1} f$ term by $((n + 2) / (n + 1))^{1/p - 1} \le 2^{1/p - 1}$ yields the factor $1 + 2^{1/p - 1}$ rather than $2$ in front of $\widetilde{S_p^*}(f)(x)$ (formalized in `ofReal_norm_vilenkinMartingaleFourierCoeff_div_le` and `norm_vilenkinMartingaleFourierCoeff_div_le`). This adjustment affects only the explicit value of the constant $c_p(m)$ and leaves the theorem statement unchanged.
