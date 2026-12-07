# Maps Preserving Peripheral Spectrum of Generalized Jordan Products of Operators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wen Zhang, Jinchuan Hou, and Xiaofei Qi, *Maps preserving peripheral spectrum of generalized Jordan products of operators* (`arXiv:1402.0946v1`).

## Summary of Formalized Results

Let $X_1, X_2$ be complex Banach spaces of dimension at least $3$ (`3 ≤ Module.rank ℂ Xᵢ`), let $\mathcal{A}_i \subseteq \mathcal{B}(X_i)$ be standard operator algebras (non-unital subalgebras containing all bounded finite-rank operators), and let $T_1 \circ \cdots \circ T_k = T_{i_1}\cdots T_{i_m} + T_{i_m}\cdots T_{i_1}$ be a generalized Jordan product of $k \ge 2$ operators along a surjective word $(i_1,\dots,i_m)$ in which at least one symbol occurs uniquely (Definition 1.1, Eqs. (1.1)–(1.2)).

- **Main Classification (Theorem 1.2, Eq. (1.3); [`peripheralSpectrum_genJordanProd_preserver_iff`](Papers/arxiv_1402_0946/MainTheorem.lean))**: A map $\Phi : \mathcal{A}_1 \to \mathcal{A}_2$ whose range contains all operators in $\mathcal{A}_2$ of rank at most $3$ satisfies
  $$\sigma_\pi(\Phi(A_1)\circ\cdots\circ\Phi(A_k)) = \sigma_\pi(A_1\circ\cdots\circ A_k) \qquad (\forall A_1,\dots,A_k \in \mathcal{A}_1)$$
  if and only if either:
  1. there exist a scalar $c \in \mathbb{C}$ with $c^m = 1$ and a continuous linear isomorphism $e : X_1 \simeqL[\mathbb{C}] X_2$ such that $\Phi(A) = c \cdot (e \circ A \circ e^{-1})$ for all $A \in \mathcal{A}_1$; or
  2. $X_1$ and $X_2$ are reflexive, and there exist a scalar $c \in \mathbb{C}$ with $c^m = 1$ and a continuous linear isomorphism $e : X_1^* \simeqL[\mathbb{C}] X_2$ such that $\Phi(A) = c \cdot (e \circ A^* \circ e^{-1})$ for all $A \in \mathcal{A}_1$.
- **Power-Jordan Reduction (Theorem 3.1, Eq. (3.1); [`exists_conj_or_dual_conj_of_pow_jordan_preserver`](Papers/arxiv_1402_0946/MainTheorem.lean))**: Classifies maps preserving $\sigma_\pi(B^r A B^s + B^s A B^r)$ for any $(r, s) \neq (0, 0)$, including an unconditional proof of the equal-exponent case $r = s > 0$.
- **Rank-One & Square-Zero Rank-Two Characterizations ([`RankOnePowJordan.lean`](Papers/arxiv_1402_0946/RankOnePowJordan.lean), [`RankOneJordanPow.lean`](Papers/arxiv_1402_0946/RankOneJordanPow.lean), [`RankOneSpectrum.lean`](Papers/arxiv_1402_0946/RankOneSpectrum.lean))**: Spectral-cardinality characterizations via $B^r A B^s + B^s A B^r$ for $0 < r < s$ (Lemma 2.1), via $A B^s + B^s A$ for $s > 0$ (Lemma 2.2, Corollary 2.3), and the exact peripheral-spectrum formula for $(Bx)\otimes f + x \otimes (B^* f)$ (Lemma 2.4).
- **Idempotent Orthogonality & Infinite-Dimensional Automatic Continuity ([`IdempotentOrthogonality.lean`](Papers/arxiv_1402_0946/IdempotentOrthogonality.lean), [`IdempotentCollineation.lean`](Papers/arxiv_1402_0946/IdempotentCollineation.lean), [`IdempotentContinuity.lean`](Papers/arxiv_1402_0946/IdempotentContinuity.lean))**: Peripheral-spectrum characterization of mutual orthogonality $PQ = QP = 0$ on $\mathcal{I}_1(X)$ (Lemma 3.5), projective collineation reduction to semilinear equivalences, and automatic continuity of $\tau$, $T$, and $T^{-1}$ in infinite dimensions (Lemma 3.6).
- **Sharpness & Non-Vacuity ([`MainTheorem.lean`](Papers/arxiv_1402_0946/MainTheorem.lean))**: Explicit counterexamples on $\mathbb{C}^3$ showing that Theorem 1.2 requires $k \ge 2$ and Theorem 3.1 requires $(r, s) \neq (0, 0)$, together with infinite-dimensional non-vacuity instantiations on $\ell^2(\mathbb{N}; \mathbb{C})$ and $\ell^1(\mathbb{N}; \mathbb{C})$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv-1402.0946.lean`](Papers/arxiv_1402_0946/): Top-level export module.
- [`Defs.lean`](Papers/arxiv_1402_0946/Defs.lean): Peripheral spectrum $\sigma_\pi(T)$, generalized products and generalized Jordan products (Definition 1.1), substitution reduction, similarity/Banach-transpose invariance, standard operator algebras, Hahn–Banach interpolation, rank-one operators $x \otimes f$, and rank-one idempotents $\mathcal{I}_1(X)$.
- [`FiniteRankMatrix.lean`](Papers/arxiv_1402_0946/FiniteRankMatrix.lean): Finite-dimensional biorthogonal complementation, block operator matrices, Schur triangularization, and rank-two normal forms.
- [`RankOneSpectrum.lean`](Papers/arxiv_1402_0946/RankOneSpectrum.lean): Weinstein–Aronszajn nonzero spectrum symmetry, peripheral spectra of rank-one sums and Jordan products (Lemma 2.4 and its Claim 2.3 application), injectivity, and zero preservation (Lemmas 3.2–3.3, Corollary 3.4).
- [`KaplanskyAlgebraic.lean`](Papers/arxiv_1402_0946/KaplanskyAlgebraic.lean): Locally algebraic linear operators and Kaplansky's bounded-degree polynomial identity theorem in degree $\le 2$ (Lemma 2.2, Case 2).
- [`RankOnePowJordan.lean`](Papers/arxiv_1402_0946/RankOnePowJordan.lean): Rank-one characterizations for positive exponents $r, s > 0$ and bidirectional rank-one preservation (Lemma 2.1, Claim 1.2).
- [`RankOneJordanPow.lean`](Papers/arxiv_1402_0946/RankOneJordanPow.lean): Rank-one and square-zero rank-two characterizations via $A B^s + B^s A$ for $s > 0$ (Lemma 2.2, Corollary 2.3).
- [`RankOneLinearPreserver.lean`](Papers/arxiv_1402_0946/RankOneLinearPreserver.lean): Linearity of positive-exponent preservers and Hou's structural theorem on rank-one linear preservers (Claims 1.3–1.4, Eq. (3.3)).
- [`PosExponentPreserver.lean`](Papers/arxiv_1402_0946/PosExponentPreserver.lean): Uniform $(r + s + 1)$-th root-of-unity compatibility and Theorem 3.1 for $r, s > 0$ (Claims 1.5–1.7, Eq. (3.2)).
- [`IdempotentOrthogonality.lean`](Papers/arxiv_1402_0946/IdempotentOrthogonality.lean): Peripheral-spectrum characterization of mutual orthogonality $PQ = QP = 0$ on $\mathcal{I}_1(X)$ (Lemma 3.5).
- [`IdempotentClique.lean`](Papers/arxiv_1402_0946/IdempotentClique.lean): Maximal cliques in the idempotent adjacency graph and range-clique vs. dual-clique dichotomy.
- [`IdempotentCollineation.lean`](Papers/arxiv_1402_0946/IdempotentCollineation.lean): Fundamental Theorem of Projective Geometry reduction to semilinear equivalences and Closed-Graph continuity for continuous isometric $\tau$ (Lemma 3.6, algebraic part).
- [`IdempotentContinuity.lean`](Papers/arxiv_1402_0946/IdempotentContinuity.lean): Automatic continuity of $\tau$, $T$, and $T^{-1}$ from infinite-dimensionality (`¬ FiniteDimensional ℂ X₁`) yielding bounded linear or conjugate-linear isomorphisms (Lemma 3.6, infinite-dimensional refinement).
- [`ZeroExponentCase.lean`](Papers/arxiv_1402_0946/ZeroExponentCase.lean): Root-of-unity scaling, spectral rigidity of $\mathbb{C}$-automorphisms, and Theorem 3.1 for $s > r = 0$ (Claims 2.1–2.6).
- [`MainTheorem.lean`](Papers/arxiv_1402_0946/MainTheorem.lean): Theorem 3.1 (all $(r, s) \neq (0, 0)$), Theorem 1.2 (`iff`), sharpness counterexamples, and infinite-dimensional $\ell^2$/$\ell^1$ instantiations.

## Formalization Notes

Three statement discrepancies and standing boundary conventions in `main.tex` (`arXiv:1402.0946v1`) are recorded below alongside compiling Lean witnesses and the corresponding formalized statements.

### 1. Lemma 2.4 (Section 2, `main.tex` lines 642–652): Non-singleton peripheral spectrum in the third branch

- **Compiled statement**: In Lemma 2.4 (cited from Cui and Li), for $x \in X$, $f \in X^*$, and $B \in \mathcal{A}$, the third branch ($f(x) \neq 0$, $f(Bx) \neq 0$, $f(B^2 x) \neq 0$) states that $\sigma_\pi((Bx)\otimes f + x \otimes (B^* f)) = \{\alpha\}$ is a singleton, where $|\alpha| = \max\{|f(Bx) + \sqrt{f(B^2 x) f(x)}|, |f(Bx) - \sqrt{f(B^2 x) f(x)}|\}$.
- **Why the singleton claim fails**: The nonzero spectrum of $(Bx)\otimes f + x \otimes (B^* f)$ is contained in $\{f(Bx) + w, f(Bx) - w\}$ where $w^2 = f(B^2 x) f(x)$. Whenever $f(x)$, $f(Bx)$, and $f(B^2 x)$ are nonzero and $f(B^2 x) f(x) / f(Bx)^2 \in (-\infty, 0)$ (equivalently $\mathrm{Re}(f(Bx)\overline{w}) = 0$ with $w \neq 0$), the two roots $f(Bx) \pm w$ are distinct and have equal modulus, so $\sigma_\pi((Bx)\otimes f + x \otimes (B^* f)) = \{f(Bx) + w, f(Bx) - w\}$ has cardinality $2$ rather than $1$.
- **Formalized counterexample and adjusted formulation**:
  - Counterexample on $\mathbb{C}^3$: [`counterexample_lemma_2_4_singleton`](Papers/arxiv_1402_0946/RankOneSpectrum.lean) takes $x = e_0$, $f = e_0^*$, and $B(z_0, z_1, z_2) = (z_0 - 2z_1, z_0 - z_1, 0)$ (sending $e_0 \mapsto e_0 + e_1$, $e_1 \mapsto -2e_0 - e_1$, $e_2 \mapsto 0$), so $B^2 e_0 = -e_0$, $f(x) = 1$, $f(Bx) = 1$, $f(B^2 x) = -1$, and $\sigma_\pi((Bx)\otimes f + x \otimes (B^* f)) = \{1 + i, 1 - i\}$ of cardinality $2$.
  - Adjusted formulation: [`peripheralSpectrum_rankOneOp_jordan`](Papers/arxiv_1402_0946/RankOneSpectrum.lean) proves the exact general formula $\sigma_\pi((Bx)\otimes f + x \otimes (B^* f)) = \{z \in \{f(Bx) + w, f(Bx) - w\} \mid \|z\| = \max(\|f(Bx) + w\|, \|f(Bx) - w\|)\}$ where $w^2 = f(B^2 x) f(x)$ (matching branches 1–2 verbatim and covering the two-point case in branch 3). The paper's downstream use of Lemma 2.4 in Section 3, Claim 2.3 ($\sigma_\pi(P_1 P_2 + P_2 P_1) \neq \{-2\}$ for rank-one idempotents) holds unconditionally via [`peripheralSpectrum_mul_add_swap_rankOneIdempotents_ne_neg_two`](Papers/arxiv_1402_0946/RankOneSpectrum.lean).

### 2. Corollary 2.3(3) (Section 2, `main.tex` lines 595–606): Exponent $r$ in item (3)

- **Compiled statement**: For a positive integer $s > 0$ and a nonzero operator $A \in \mathcal{B}(X)$ on a complex Banach space $X$ with $\dim X \ge 3$, Corollary 2.3 states the equivalence of: (1) $A$ has rank $1$, or $A$ has rank $2$ with $A^2 = 0$; (2) $\sigma_\pi(A B^s + B^s A)$ has at most two elements for every $B \in \mathcal{B}(X)$; and (3) "There exists no operator $B$ with rank at most $3$ such that $B^r A B^s + B^s A B^r$ has rank at most $6$ and $\sigma_\pi(B^r A B^s + B^s A B^r)$ has more than two elements." Item (3) prints $B^r A B^s + B^s A B^r$ with an unbound exponent $r$, whereas the statement introduces only $s > 0$, item (2) and the proof (`main.tex` lines 608–638) use $A B^s + B^s A$ ($r = 0$), and Section 3, Claim 2.2 (`main.tex` line 1094) applies Corollary 2.3 for $s > r = 0$.
- **Why literal item (3) fails for $0 < r < s$**: When $0 < r < s$, condition (1) does not imply literal item (3): a rank-two operator $A$ with $A^2 = 0$ can admit an operator $B$ of rank at most $3$ such that $\mathrm{rank}(B^r A B^s + B^s A B^r) \le 6$ while $\sigma_\pi(B^r A B^s + B^s A B^r)$ contains strictly more than two elements.
- **Formalized counterexample and adjusted formulation**:
  - Counterexample for $0 < r < s$: [`counterexample_corollary_2_3_pos_r`](Papers/arxiv_1402_0946/RankOneJordanPow.lean) constructs on `EuclideanSpace ℂ (Fin 4)` ($\mathbb{C}^4$), for any $0 < r < s$, a nonzero rank-two square-zero operator $A$ and an operator $B$ with $\mathrm{rank}(B) \le 3$ such that $\mathrm{rank}(B^r A B^s + B^s A B^r) \le 6$ and $|\sigma_\pi(B^r A B^s + B^s A B^r)| > 2$.
  - Adjusted formulation: [`tfae_rank_eq_one_or_two_sq_zero_jordan_pow`](Papers/arxiv_1402_0946/RankOneJordanPow.lean) establishes the equivalence of (1), (2), and (3) with $A B^s + B^s A$ ($r = 0$, $s > 0$) characterizing nonzero operators $A$ that have rank $1$ or have rank $2$ with $A^2 = 0$.

### 3. Theorems 1.2 and 3.1 (`main.tex` lines 53, 163–182, 663–676, 692–693): Standing arity and exponent hypotheses

- **Clarified hypotheses**: The abstract (`main.tex` line 53) specifies $k \ge 2$ for the generalized Jordan product in Theorem 1.2, and Lemma 3.3 (`main.tex` lines 692–693) specifies $(r, s) \neq (0, 0)$ (with lines 675–676 restricting to $s = r > 0$ or $s > r \ge 0$), whereas those two conditions are omitted from the displayed headers of Theorems 1.2 and 3.1. Both hypotheses are made explicit in [`peripheralSpectrum_genJordanProd_preserver_iff`](Papers/arxiv_1402_0946/MainTheorem.lean) (`hk : 2 ≤ k`) and [`exists_conj_or_dual_conj_of_pow_jordan_preserver`](Papers/arxiv_1402_0946/MainTheorem.lean) (`hrs : r ≠ 0 ∨ s ≠ 0`), and their necessity on $\mathbb{C}^3$ is verified in [`counterexample_theorem_1_2_arity_one`](Papers/arxiv_1402_0946/MainTheorem.lean) and [`counterexample_theorem_3_1_zero_zero`](Papers/arxiv_1402_0946/MainTheorem.lean).

## Source & Attribution

- **Title**: *Maps preserving peripheral spectrum of generalized Jordan products of operators*
- **Authors**: Wen Zhang, Jinchuan Hou, Xiaofei Qi
- **Source**: `arXiv:1402.0946v1` (<https://arxiv.org/abs/1402.0946>)
- **Copyright**: Copyright © 2014 Wen Zhang, Jinchuan Hou, Xiaofei Qi
- **License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`, <https://creativecommons.org/licenses/by/3.0/>; legal code at <https://creativecommons.org/licenses/by/3.0/legalcode>). In accordance with CC BY 3.0 Sections 5–6, the original work and this adaptation are provided as-is without warranties of any kind.
- **Modifications**: AI-generated Lean 4 formalization and accompanying documentation adapted from the preprint, translating its definitions, theorems, and proofs into Lean 4. No endorsement by the original authors or licensors is implied.
