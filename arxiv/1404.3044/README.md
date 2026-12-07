# Formalization of `arxiv-1404.3044` — *The wronskian solution of the constrained discrete KP hierarchy*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of Maohua Li and Jingsong He, *"The wronskian solution of the
constrained discrete KP hierarchy"*, `arXiv:1404.3044v1`
(`wronskian_solution_cdkpv25.tex`).

## Formalization Notes

All entries below document compiled statements in `wronskian_solution_cdkpv25.tex`
(`arXiv:1404.3044v1`, before `\end{document}`) where literal mathematical evaluation diverges
from the paper's printed formula. Each mathematical discrepancy is backed by a compiling Lean 4
counterexample on genuine difference-ring / polynomial / analytic carriers together with the sharp
amended statement.

1. **Equation (2.1) vs. equations (2.2) and (2.6) (lines 118–163)**
   - **Printed statement**: Equation (2.1) writes $L(n) = \Delta + \sum_{i=1}^\infty u_i(n) \Delta^{-i}$
     (so $L_+ = \Delta$, i.e., $L_0 = -1$), while (2.2) gives $\partial_{t_l} L = [(L^l)_+, L]$ and
     (2.6) defines $L = W \circ \Delta \circ W^{-1}$ with $W = 1 + \sum_{j \ge 1} w_j \Delta^{-j}$.
   - **Note**: For a general dressing operator $W$,
     $$(W \circ \Delta \circ W^{-1})_+ = \Delta - \Delta(w_1) = \Lambda - (1 + \Delta(w_1)),$$
     and $([B_1, L])_0 = \Delta(u_1)$, so the condition $L_+ = \Delta$ is neither produced by general
     dressing nor preserved by the $t_1$ Lax flow when $\Delta(w_1) \neq 0$ or $\Delta(u_1) \neq 0$.
   - **Lean witness & repair**:
     - Disproofs on $\mathbb{Q}[X]$ with $\sigma(p(X)) = p(X + 1)$:
       `Papers.arxiv_1404_3044.PseudoDiffOp.not_isDKPLaxFlow_of_isFirstOrderLaxOp` and
       `Papers.arxiv_1404_3044.PseudoDiffOp.not_isFirstOrderLaxOp_dressingLax`
       (`Papers/arxiv_1404_3044/CdKPHierarchy.lean`).
     - Repaired invariant Lax class: `Papers.arxiv_1404_3044.PseudoDiffOp.IsMonicFirstOrderLaxOp`
       ($L_+ = \Lambda + u_0$, preserved under `dressingLax` and `IsDKPLaxFlow`;
       `Papers/arxiv_1404_3044/DressingSato.lean`).

2. **Equation (2.5) (lines 142–147)**
   - **Printed statement**: For $m = 1$, $l = 2$, equation (2.5) prints
     $$q_{1,t_2} = \Delta^2 q_1 + 2 q_1^2 r_1, \qquad
       r_{1,t_2} = -{\Delta^*}^2 r_1 + 2 q_1 r_1^2
       = r_1(n) - 2 r_1(n-1) + r_1(n-2) + 2 q_1(n) r_1(n)^2.$$
   - **Note**: For $L = \Delta + q_1 \Delta^{-1} r_1$, computing $B_2 = (L^2)_+$ yields
     $B_2 = \Delta^2 + \sigma(q_1) r_1 + q_1 \sigma^{-1}(r_1)$. Hence the exact $t_2$ eigenfunction
     and adjoint flows from eq. (2.4) (`q_{1,t_2} = B_2 q_1`, `r_{1,t_2} = -B_2^* r_1`)
     are
     $$q_{1,t_2} = \Delta^2 q_1 + (\sigma(q_1) r_1 + q_1 \sigma^{-1}(r_1)) q_1, \qquad
       r_{1,t_2} = -{\Delta^*}^2 r_1 - (\sigma(q_1) r_1 + q_1 \sigma^{-1}(r_1)) r_1,$$
     and the expansion of $-{\Delta^*}^2 r_1$ is
     $-r_1(n - 2) + 2 r_1(n - 1) - r_1(n)$ (the opposite sign of $+r_1(n) - 2 r_1(n - 1) + r_1(n - 2)$).
   - **Lean witness & repair**:
     - Disproofs on $\mathbb{Q}[X]$:
       `Papers.arxiv_1404_3044.PseudoDiffOp.laxPosPart_two_eval_ne_printed_eq_2_5`,
       `Papers.arxiv_1404_3044.PseudoDiffOp.neg_adjointEval_laxPosPart_two_ne_printed_eq_2_5`, and
       `Papers.arxiv_1404_3044.PseudoDiffOp.neg_adjDiff_sq_ne_printed_eq_2_5`
       (`Papers/arxiv_1404_3044/CdKPHierarchy.lean`).
     - Amended formulas: `Papers.arxiv_1404_3044.PseudoDiffOp.eval_laxPosPart_two` and
       `Papers.arxiv_1404_3044.PseudoDiffOp.neg_adjointEval_laxPosPart_two`
       (`Papers/arxiv_1404_3044/DressingSato.lean`).

3. **Equations (2.19) and (2.21) (Theorem 2.1, lines 219, 250)**
   - **Printed statement**: Equation (2.19) prints a stray argument `(q_j^{[j-1])})` with an unclosed
     bracket inside the inverse-adjoint gauge factor `((T_d^{[j]})^{-1})^{*}`, and equation (2.21)
     prints $T_m^{-1} = \sum_{i=1}^m \phi_i \circ \Delta^{-1} b_i$ using an undefined symbol $\phi_i$
     in place of $q_i$ (whereas the first column of the preceding determinant in (2.21) has entries
     $q_i \circ \Delta^{-1}$).
   - **Formalization**: `Papers.arxiv_1404_3044.PseudoDiffOp.IsGaugeChainR` / `Papers.arxiv_1404_3044.PseudoDiffOp.gaugeChainR`
     (`Papers/arxiv_1404_3044/CdKPHierarchy.lean`) and
     `Papers.arxiv_1404_3044.PseudoDiffOp.gaugeOpInv_eq_sum` (`Papers/arxiv_1404_3044/GaugeTransformation.lean`).

4. **Equation (3.1) (line 263)**
   - **Printed statement**: $(q \circ \Delta^{-1} \circ r \circ K)_- = - q \circ \Delta^{-1} \circ K^*(r)$.
   - **Note**: With $\Delta = \Lambda - 1$ and $K^*(r) = \sum_{j \ge 0} \sigma^{-j}(K_j r)$
     (already seen at $K = 1$, where $1^*(r) = r$ and $(q \circ \Delta^{-1} \circ r \circ 1)_- = q \circ \Delta^{-1} \circ r$),
     the exact identity carries a $+$ sign:
     $$(q \circ \Delta^{-1} \circ r \circ K)_- = q \circ \Delta^{-1} \circ K^*(r).$$
   - **Lean witness & repair**:
     - Disproof (for any commutative ring with $2 \neq 0$):
       `Papers.arxiv_1404_3044.PseudoDiffOp.negPart_deltaInv_mul_one_ne_neg`
       (`Papers/arxiv_1404_3044/PseudoDiffActions.lean`).
     - Amended identity: `Papers.arxiv_1404_3044.PseudoDiffOp.negPart_deltaInv_mul_mul`
       (`Papers/arxiv_1404_3044/PseudoDiffActions.lean`).

5. **Theorem 3.1 (lines 279, 296–300, 314, 319)**
   - **Printed statement**: Line 279 prints $L = (L)_+ + \sum_{j=1}^m f_j \circ \Delta \circ g_j$;
     eq. (3.6) (lines 296–300) prints the Sylvester–Wronskian identity without the dividing factor
     $W_m^\Delta(f_1, \dots, f_m)$ on the right-hand side (and with index typos $W_{m+M+1}^\Delta$ on
     the left and $W_m$ on the right); line 314 writes $W_m^\Delta(f_1, \dots, f_m, \Delta^k f_j)$;
     and line 319 restricts the converse to $(M < m)$.
   - **Note**:
     1. As shown by eq. (3.7), the negative part of $L = T_m \circ \Delta \circ T_m^{-1}$
        is $L_- = \sum_{j=1}^m T_m(\Delta f_j) \circ \Delta^{-1} \circ b_j$ (whereas
        $\sum_{j=1}^m f_j \circ \Delta \circ g_j$ is pure-difference and has negative part $0$).
     2. Dividing by $W_m^\Delta(f_1, \dots, f_m)$ on the right-hand side of eq. (3.6) (lines 296–300)
        is required whenever $W_m^\Delta(f_1, \dots, f_m) \neq 1$, though the zero-equivalence
        between eqs. (3.3) and (3.4) remains unaffected when
        $W_m^\Delta(f_1, \dots, f_m) \neq 0$.
     3. The three-way equivalence holds for all $M \in \mathbb{N}$, including $M \ge m$ (and $M = m$).
   - **Lean witness & repair**:
     - Disproof of the unscaled Sylvester–Wronskian identity whenever $W_m^\Delta(q) \notin \{0, 1\}$,
       plus concrete inhabited witness over $\mathrm{Frac}(\mathbb{Q}[X])$ ($\sigma(X) = 2 X$):
       `Papers.arxiv_1404_3044.wronskian_gaugeEval_ne_unscaled` and
       `Papers.arxiv_1404_3044.wronskian_gaugeEval_ne_unscaled_witness` (`Papers/arxiv_1404_3044/Wronskian.lean`).
     - Disproof of the line 279 formula $L_- = \sum_{j=1}^m f_j \circ \Delta \circ g_j$ on a
       non-degenerate 2-component Lax operator:
       `Papers.arxiv_1404_3044.cdKP_printed_lax_ne` (`Papers/arxiv_1404_3044/MainTheorem.lean`).
     - Amended identities and unconditional Theorem 3.1 (including $M = m$ and $m = 0$):
       `Papers.arxiv_1404_3044.wronskian_gaugeEval_eq_div` (`Papers/arxiv_1404_3044/Wronskian.lean`),
       `Papers.arxiv_1404_3044.negPart_gaugeLax_pow`, `Papers.arxiv_1404_3044.cdKP_wronskian_criterion`, and
       `Papers.arxiv_1404_3044.cdKP_wronskian_criterion_self` (`Papers/arxiv_1404_3044/MainTheorem.lean`).

6. **Equations (4.10c–d) (lines 409–410)**
   - **Printed statement**: Prints $g_1^\Delta \triangleq (T_2^{-1})^*(\Delta^k g_1) = -\Lambda(f_2 / W_2^\Delta(f_1, f_2))$
     and $g_2^\Delta \triangleq (T_2^{-1})^*(\Delta^k g_1) = \Lambda(f_1 / W_2^\Delta(f_1, f_2))$.
   - **Note**: From Theorem 2.1 and eq. (3.7), $g_1^\Delta, g_2^\Delta$ are the inverse cofactor
     coefficients $b_1, b_2$ (`gaugeMinorCoeff`) in $T_2^{-1} = f_1 \circ \Delta^{-1} \circ b_1 + f_2 \circ \Delta^{-1} \circ b_2$
     (satisfying $T_2^*(b_i) = 0$), rather than $(T_2^{-1})^*(\Delta^k g_1)$ (and (4.10d) also prints $g_1$
     in place of $g_2$). When the seed is the free operator $L^{(0)} = \Delta$ ($g_i = 0$),
     $(T_2^{-1})^*(\Delta^k 0) = 0$ whereas $g_1^\Delta, g_2^\Delta$ are strictly nonzero whenever
     $z_1, z_2, z_3$ are not all equal. The right-hand-side formulas
     $-\Lambda(f_2 / W_2^\Delta(f_1, f_2))$ and $\Lambda(f_1 / W_2^\Delta(f_1, f_2))$ are exact.
   - **Lean witness & formalization**: `Papers.arxiv_1404_3044.cdKPG1Delta_eq`,
     `Papers.arxiv_1404_3044.cdKPG2Delta_eq`, `Papers.arxiv_1404_3044.cdKPG1Delta_ne_zero`,
     `Papers.arxiv_1404_3044.cdKPG2Delta_ne_zero` (`Papers/arxiv_1404_3044/SolitonExample.lean`), and
     `Papers.arxiv_1404_3044.PseudoDiffOp.adjointEval_gaugeOp_gaugeMinorCoeff`
     (`Papers/arxiv_1404_3044/CdKPHierarchy.lean`).

7. **Equation (4.15) (line 448)**
   - **Printed statement**:
     $$q_1 = \frac{(-1)^{k+2} z^{2k+2} (1+z)^n (1-z)^n e^{2 z^2 y}}
       {(1+z)^n (1-z)^n + \frac{(1+z)^n e^\eta + (1-z)^n e^{-\eta}}{2} e^{z^2 y}}.$$
   - **Note**: Substituting $(z_1, z_2, z_3) = (z, 0, -z)$ and $(c_1, c_2, c_3) = (c, 0, -c)$
     into eq. (4.12) yields a factor $e^{2 z^2 y}$ on the first denominator term $(1+z)^n (1-z)^n$:
     $$q_1 = \frac{(-1)^{k+2} z^{2k+2} (1+z)^n (1-z)^n e^{2 z^2 y}}
       {(1+z)^n (1-z)^n e^{2 z^2 y} + \frac{(1+z)^n e^\eta + (1-z)^n e^{-\eta}}{2} e^{z^2 y}},$$
     which cancels $e^{z^2 y}$ to match eqs. (4.16)–(4.21) cleanly.
   - **Lean witness & repair**:
     - Disproof at $(z, c, k, n, x, y, t_3) = (1/2, 0, 1, 0, 0, 1, 0)$:
       `Papers.arxiv_1404_3044.solitonQ1_printed_ne` (`Papers/arxiv_1404_3044/SolitonProfile.lean`).
     - Amended identity for all $k \ge 1$, $-1 < z < 1$, $z \neq 0$:
       `Papers.arxiv_1404_3044.solitonQ1_eq` (`Papers/arxiv_1404_3044/SolitonProfile.lean`).

8. **Section 4 Remark on $z = z_1$ or $z = z_3$ (line 482) and prose count (line 488)**
   - **Printed statement**: Line 482 states that choosing $z = z_1$ or $z = z_3$ yields only a
     one-soliton solution because $f_1^\Delta = 0$ in (4.10a) or $f_2^\Delta = 0$ in (4.10b) separately.
     Line 488 writes "five conditions" while listing six pairs $(n, k) \in \{0,1,2\} \times \{1,2\}$.
   - **Note**: When $z = z_1$, $f_1^\Delta = 0$ indeed holds (`Papers.arxiv_1404_3044.remark_z_eq_z1_f1Delta_eq_zero`).
     When $z = z_3$ and $d = c_3$ (so $f_1 = E_1 + E_3$ and $f_2 = E_2 + E_3$), the reduction criterion
     $W_4^\Delta(f_1, f_2, \Delta^k f_1, \Delta^k f_2) = 0$ holds, yet **both**
     $f_1^\Delta \neq 0$ and $f_2^\Delta \neq 0$ whenever $z_1, z_2, z_3$ are distinct and
     $z_1^k, z_2^k \neq z_3^k$ (the two channels become proportional:
     $(z_2^k - z_3^k) f_1^\Delta = (z_1^k - z_3^k) f_2^\Delta$, producing a one-component reduction).
   - **Lean witness**: `Papers.arxiv_1404_3044.remark_z_eq_z1_f1Delta_eq_zero` and
     `Papers.arxiv_1404_3044.remark_z_eq_z3_both_ne_zero` (`Papers/arxiv_1404_3044/SolitonExample.lean`).

## Source & Attribution

- **Title**: *The wronskian solution of the constrained discrete KP hierarchy*
- **Author(s)**: Maohua Li, Jingsong He
- **Source**: [https://arxiv.org/abs/1404.3044](https://arxiv.org/abs/1404.3044) (formalized version: [`arXiv:1404.3044v1`](https://arxiv.org/abs/1404.3044v1), 2014-04-11); Journal: *Commun Nonlinear Sci Numer Simulat* 34 (2016) 210–223; DOI: [10.1016/j.cnsns.2015.10.021](https://doi.org/10.1016/j.cnsns.2015.10.021)
- **Copyright**: Copyright © 2014 Maohua Li and Jingsong He (retained by the original authors / copyright holders under CC BY 3.0).
- **Source Paper License**: [Creative Commons Attribution 3.0 Unported (CC BY 3.0)](https://creativecommons.org/licenses/by/3.0/) ([legal code](https://creativecommons.org/licenses/by/3.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 3.0 subject to its disclaimer of warranties and limitation of liability (Sections 5–6 of [CC BY 3.0](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_1404_3044.lean` and `Papers/arxiv_1404_3044/**/*.lean`) and accompanying `README.md` is a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and compiled statement discrepancies documented in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Scope & Coverage

- **Axiom footprint**: Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`s and zero custom axioms.
- **Compiled TeX coverage**: Formalizes the discrete Lax/Sato hierarchy, Ablowitz–Ladik $t_2$
  flows, difference $\Delta$-Wronskian theory, determinant representations (Theorem 2.1),
  annihilators and the Wronskian reduction criterion (Theorem 3.1), and the algebraic and 3-time
  analytic Section 4 soliton reductions in Sections 2–4 of
  `wronskian_solution_cdkpv25.tex` (before `\end{document}`, lines
  1–682). Background remarks not formalized are the infinite-series logarithmic expansion in
  eq. (2.9) (line 167), the Sato wave / Miwa-shift formulas in eqs. (2.11)–(2.14)
  (lines 174–191), the remark that $\tau_\Delta$ is a dKP $\tau$-function
  (line 204), and the complex DNLS scaling remark ($r_1 = q_1^*$, $t_2 = i t_2$, lines 148–150).
- **Omitted figures**: The Section 4 numerical `.jpg` plot files referenced in lines 683–802 (`q1n0k1.jpg`, `r0n0k1.jpg`, `u2n0k1.jpg`, `u2n0k2.jpg`, `uodddiffk1n1.jpg`, etc.) are not included in the source archive and are not part of the formalization; the underlying analytic formulas $q_1, r_1, u_1, \Delta u_1$ (`solitonQ1_eq`, `solitonR1_eq_odd`, `solitonR1_eq_even`, `solitonU1_eq`, `solitonU1_zero_t3_c_odd`, `solitonU1_zero_t3_c_even`, `deltaU1`), their global nonvanishing (`solitonTau_ne_zero`, `solitonU1_den_pos`), positivity (`solitonU1_half_pos_of_odd`), and coordinatewise differentiability (`solitonU1_hasDerivAt_update`) are proved in Lean.
- **Reused infrastructure**: Uses `TauCeti.RingTheory.Derivation.Localization` (for extending derivations to fraction fields) and `Mathlib`.

## Module Layout

| Module | Scope & Source Correspondence |
|:--- |:--- |
| `Papers/arxiv_1404_3044/PseudoDiffOp.lean` | Section 2 (eq. (2.1)): `shiftAutZPow`, `fwdDiff`, `adjDiff`, noncommutative ring `PseudoDiffOp R σ`, $\Delta \circ \Delta^{-1} = \Delta^{-1} \circ \Delta = 1$, and exact splitting $P = P_+ + P_-$ |
| `Papers/arxiv_1404_3044/PseudoDiffActions.lean` | Section 3 (eq. (3.1)): left action `eval`, formal adjoint `adjointEval`, negative-part identities for $K \circ q \circ \Delta^{-1} \circ r$ and $q \circ \Delta^{-1} \circ r \circ K$ (eq. (3.1)), and sign-discrepancy witness |
| `Papers/arxiv_1404_3044/Wronskian.lean` | Sections 2–3 (eqs. (2.15), (3.3)–(3.4), (3.6)): $\Delta$-Wronskian, Casorati equivalence, fixed-field linear independence, discrete Sylvester–Wronskian identity, and unscaled-identity witness `wronskian_gaugeEval_ne_unscaled_witness` |
| `Papers/arxiv_1404_3044/GaugeTransformation.lean` | Section 2, Theorem 2.1 (eqs. (2.20)–(2.22)): `darbouxOp`, `gaugeOp` ($T_m$), `gaugeOpInv` ($T_m^{-1}$), determinant expansions, `gaugeMinorCoeff` ($b_i$), and negative-part conjugation |
| `Papers/arxiv_1404_3044/DressingSato.lean` | Section 2 (eqs. (2.1)–(2.8)): `opDeriv`, invariant `IsMonicFirstOrderLaxOp`, Ablowitz–Ladik $t_2$ positive part, dressing operator `IsDressingOp`, and Sato $\implies$ Lax |
| `Papers/arxiv_1404_3044/ExpShiftField.lean` | Sections 2–4 (eqs. (2.9)–(2.10), (3.5), (4.5)): formal `ExpShiftField ι`, `expShiftAut`, `expTimeDeriv`, analytic `expFun`, `expEvalAt`, linear independence, and global nonvanishing |
| `Papers/arxiv_1404_3044/CdKPHierarchy.lean` | Section 2 (eqs. (2.16)–(2.19)): `gaugeDressing`, `gaugeLaxOp`, Sato/Lax flow induction, multi-channel gauge chains, adjoint chain `IsGaugeChainR`, and polynomial witnesses for eqs. (2.1), (2.5), (2.6) |
| `Papers/arxiv_1404_3044/MainTheorem.lean` | Section 3 (Theorem 3.1, eqs. (3.2)–(3.7)): `IsMonicDiffOp`, `evalKer`, annihilators $A, B$, `linearIndependent_gaugeMinorCoeff`, eq. (3.7), Theorem 3.1 (`cdKP_wronskian_criterion`), $2 \to 1$ witness, and `cdKP_printed_lax_ne` |
| `Papers/arxiv_1404_3044/SolitonExample.lean` | Section 4 (eqs. (4.1)–(4.14)): 4-mode Vandermonde reduction, reduced 3-mode $k$-constrained Lax/Sato flows, `cdKPG1Delta_ne_zero` / `cdKPG2Delta_ne_zero`, Theorem 3.1 specialization, Remark audit (line 482), and analytic differentiability |
| `Papers/arxiv_1404_3044/SolitonProfile.lean` | Section 4 (eqs. (4.15)–(4.21)): symmetric soliton specialization, repaired eq. (4.15) + counterexample, eqs. (4.16)–(4.21), $n = 0$ KP limit, and $\Delta u_1$ |
| `Papers/arxiv_1404_3044.lean` | Paper umbrella module (`Papers.arxiv_1404_3044`) |

## Main Declarations

- **Operators & Wronskians**: `Papers.arxiv_1404_3044.PseudoDiffOp`,
  `Papers.arxiv_1404_3044.wronskian`, `Papers.arxiv_1404_3044.wronskian_eq_casorati`,
  `Papers.arxiv_1404_3044.wronskian_ne_zero_iff_linearIndependent`,
  `Papers.arxiv_1404_3044.wronskian_gaugeEval_eq_div`,
  `Papers.arxiv_1404_3044.wronskian_gaugeEval_ne_unscaled_witness`
- **Theorem 2.1**:
  `Papers.arxiv_1404_3044.PseudoDiffOp.gaugeOp_eq_wronskianDetOp`,
  `Papers.arxiv_1404_3044.PseudoDiffOp.gaugeOpInv_eq_sum`,
  `Papers.arxiv_1404_3044.PseudoDiffOp.eval_gaugeOp`
- **Dressing, Sato & Multi-Channel Chains**:
  `Papers.arxiv_1404_3044.PseudoDiffOp.isSatoEq_gaugeDressing_of_linear`,
  `Papers.arxiv_1404_3044.PseudoDiffOp.isDKPLaxFlow_gaugeLaxOp_of_linear`,
  `Papers.arxiv_1404_3044.PseudoDiffOp.adjointEval_gaugeChainOp_gaugeChainR`
- **Theorem 3.1 & Annihilators**:
  `Papers.arxiv_1404_3044.PseudoDiffOp.exists_left_right_monic_annihilators`,
  `Papers.arxiv_1404_3044.PseudoDiffOp.linearIndependent_gaugeMinorCoeff`,
  `Papers.arxiv_1404_3044.negPart_gaugeLax_pow`,
  `Papers.arxiv_1404_3044.cdKP_wronskian_criterion`,
  `Papers.arxiv_1404_3044.cdKP_wronskian_reduction_nonvacuous`,
  `Papers.arxiv_1404_3044.cdKP_printed_lax_ne`
- **Section 4 Soliton Reduction**: `Papers.arxiv_1404_3044.fourMode_reduction_wronskian`,
  `Papers.arxiv_1404_3044.cdKPG1Delta_ne_zero`,
  `Papers.arxiv_1404_3044.cdKPG2Delta_ne_zero`,
  `Papers.arxiv_1404_3044.cdKP_operator_reduction`,
  `Papers.arxiv_1404_3044.cdKP_section4_wronskian_criterion`,
  `Papers.arxiv_1404_3044.solitonTau_ne_zero`, `Papers.arxiv_1404_3044.solitonQ1_eq`,
  `Papers.arxiv_1404_3044.solitonR1_eq_odd`, `Papers.arxiv_1404_3044.solitonR1_eq_even`,
  `Papers.arxiv_1404_3044.solitonU1_eq`, `Papers.arxiv_1404_3044.solitonU1_zero_t3_c_odd`,
  `Papers.arxiv_1404_3044.solitonU1_zero_t3_c_even`,
  `Papers.arxiv_1404_3044.solitonU1_hasDerivAt_update`
