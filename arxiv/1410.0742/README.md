# Rook-Theoretic Proofs of Identities Related to Spivey's Bell Number Formula (`arXiv:1410.0742v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ken Joffaniel M. Gonzales, Roberto B. Corcino, and Richell O. Celeste, *"Rook theoretic proofs of some identities related to Spivey's Bell number formula"*, `arXiv:1410.0742v4` (submitted October 2, 2014; `main.tex`).

All declarations live strictly in `namespace Papers.arxiv_1410_0742` and are proved exclusively under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing canonical carriers and identities from `Mathlib` and `PaperLib`.

## Formalization Notes

This section records typographical, indexing, boundary, and algebraic discrepancies observed in Ken Joffaniel M. Gonzales, Roberto B. Corcino, and Richell O. Celeste, *"Rook theoretic proofs of some identities related to Spivey's Bell number formula"*, `arXiv:1410.0742v4` (`main.tex`). Every item below has a concrete counterexample proved under standard Lean axioms in [`Errata.lean`](Papers/arxiv_1410_0742/Errata.lean), together with its adjusted formulation and full proofs of all downstream identities.

### Summary of Discrepancies and Repairs

1. **Lemma 3 (`main.tex:196`): greedy column partition**
   - *Source text*: States existence and uniqueness of the greedy column subset $\mathcal{C}$ for placements on $J_n$ (`jBoard n`), whereas the proof (`main.tex:198`) immediately specializes to $J'_{n,\alpha}$ (`jPrimeBoard n α`).
   - *Discrepancy*: Column $0$ of $J_n$ has height $0$, so neither condition (a) (a rook in column $0$) nor condition (b) (at least $1 + t$ uncanceled rook-free cells in column $0$) can hold for $J_1$ with the empty placement.
   - *Counterexample*: `Papers.arxiv_1410_0742.erratum_lemma1_jBoard_false` ([`Errata.lean`](Papers/arxiv_1410_0742/Errata.lean)).
   - *Repair*: Formulated and proved in `Papers.arxiv_1410_0742.lemma1_exists_unique` ([`LemmaAlpha.lean`](Papers/arxiv_1410_0742/LemmaAlpha.lean)) for all boards whose column heights satisfy $j + 1 \le h(j)$, instantiated for `jGeneralPrimeBoard` in `lemma1_jGeneralPrimeBoard`.

2. **Remark 4, Eq. (12) (`main.tex:291`): Mező's dual factorial identity**
   - *Source text*: Writes
     $$(n+m)! = \sum_{r=0}^n \sum_{j=0}^m c(m,j) m^{\overline{n-r}} \binom{m}{j} r!.$$
   - *Discrepancy*: The factor $\binom{m}{j}$ should be $\binom{n}{r}$ (matching Eq. (6) at $s = 1, q = 1$). At $(n, m) = (1, 2)$, the literal RHS evaluates to $9 \neq 6 = (1+2)!$.
   - *Counterexample*: `Papers.arxiv_1410_0742.erratum_mezo_choose_m_j_ne` ([`Errata.lean`](Papers/arxiv_1410_0742/Errata.lean)).
   - *Repair*: Proved in `Papers.arxiv_1410_0742.mezo_dual_factorial_repaired` ([`BellIdentities.lean`](Papers/arxiv_1410_0742/BellIdentities.lean)) with $\binom{n}{r}$.

3. **Proposition 8, Part 2 (`main.tex:316`): multi-group rook partition identity**
   - *Source text*: Writes
     $$S_{s,q}[n+j-1, m_1+\cdots+m_j+j-1] = \sum_{\substack{k_1+\cdots+k_j=n\\ k_1,\ldots,k_n\in\mathbb N}} q^{\sum_{t=1}^{i-1} k_t + (k_t - m_t)(s-1)} \prod_{i=1}^j \sum \mathrm{wt}(\phi),$$
     with $k_n$ written for $k_j$ under the sum.
   - *Discrepancy*: Placing the $q$-power factor outside $\prod_{i=1}^j$ leaves the index $i$ unbound and omits the empty separator column's height contribution $i - 2$ (for separator $i \ge 2$ in 1-based indexing). At $j = 3$, $n = 0$, $m = k = (0,0,0)$, $s = 0$, $q = 2$, the LHS is $S_{0,2}[2,2] = 2$ while the literal product without the height shift evaluates to $1$.
   - *Counterexample*: `Papers.arxiv_1410_0742.erratum_multiGroup_separator_missing_shift` ([`Errata.lean`](Papers/arxiv_1410_0742/Errata.lean)).
   - *Repair*: Placed the separator factor inside $\prod_{i=0}^{j-1}$ with the exact height term $(i - 1)$ for $i \ge 1$ in `Papers.arxiv_1410_0742.genStirling_pivot_sum_eq_prod` and `genStirling_pivot_sum_eq_prod_rule` ([`BellIdentities.lean`](Papers/arxiv_1410_0742/BellIdentities.lean)).

4. **Section 4 (`main.tex:344`): pre-weight convention on the two-parameter board $J^{c,d}_n$**
   - *Source text*: Describes $J^{c,d}_n$ as outlined by $(VU)^n$ with bottom cell pre-weight $d$ and non-bottom cell pre-weight $c + d$.
   - *Discrepancy*: Under that literal convention (`jCDLiteral`), $J^{1,0}_2$ has pre-weight $0$ (rather than $1$) in its only cell $(1,0)$, violating Remark 5 ($J^{1,0}_n = J_n$, `main.tex:346`), Proposition 9 (`main.tex:354`), Theorem 10 (`main.tex:366`), and its proof (`main.tex:375-381`), and giving `rookWeightSum (jCDLiteral 2 1 0) _ 0 2 1 = 0 ≠ 1 = S_{0,2}[2,1]`.
   - *Counterexample*: `Papers.arxiv_1410_0742.erratum_jCDLiteral_one_zero_ne_jBoard` ([`Errata.lean`](Papers/arxiv_1410_0742/Errata.lean)).
   - *Repair*: Formalized `jCD` in [`Defs.lean`](Papers/arxiv_1410_0742/Defs.lean) with bottom cell pre-weight $c + d$ and non-bottom cell pre-weight $c$, restoring $J^{1,0}_n = J_n$ (`genStirlingCD_one_zero_eq`) and matching Remark 5, Proposition 9, and Theorem 10 (`main.tex:346-354, 375-381`).

5. **Proposition 9 (`main.tex:354`): triangular recurrence for $S^{c,d}_{s,q}[n, k]$ at $n = 1$**
   - *Source text*: States the recurrence
     $$S^{c,d}_{s,q}[n,k] = q^{c(n-1)+d+(n-k)(s-1)} S^{c,d}_{s,q}[n-1,k-1] + [c(n-1)+d+(n-k-1)(s-1)]_q S^{c,d}_{s,q}[n-1,k]$$
     without stating $n \ge 2$.
   - *Discrepancy*: Column $0$ of $J^{c,d}_n$ has height $0$, so at $n = 1, k = 1, c = 1, d = 1, s = 0, q = 2$ the LHS is $S^{1,1}_{0,2}[1,1] = 1$ whereas the RHS evaluates to $2^1 \cdot 1 + [2]_2 \cdot 0 = 2$ (since $c(n-1) + d + (n-k-1)(s-1) = 0 + 1 + (-1)(-1) = 2$).
   - *Counterexample*: `Papers.arxiv_1410_0742.erratum_genStirlingCD_rec_n_one` ([`Errata.lean`](Papers/arxiv_1410_0742/Errata.lean)).
   - *Repair*: Proved `Papers.arxiv_1410_0742.genStirlingCD_rec` ([`TypeII.lean`](Papers/arxiv_1410_0742/TypeII.lean)) for $2 \le n$ and $1 \le k$, alongside the $(VU)^n V$ board `genStirlingCDPrime` where the recurrence holds unconditionally from $n = 0$.

6. **Theorem 10 (`main.tex:366`) and Theorem 12 (`main.tex:397`): two-parameter convolutions at $m = 0$**
   - *Source text*: States both $S^{c,d}_{s,q}[n+m, k]$ convolutions for all $n, m, k \in \mathbb{N}$ without assuming $m \ge 1$ or $d = 0$.
   - *Discrepancy*: At $m = 0$, the LHS counts rook placements on $J^{c,d}_{n+0} = J^{c,d}_n$ (`jCD n c d`), while the RHS reduces to $j = 0$ and evaluates the $(n - k)$-rook weight sum on the $(VU)^n V$ board $J'_{n; d, c}$ (`jGeneralPrimeBoard n d c`). On every column $u \ge 1$, both boards have the exact same default pre-weight sum $uc + d$; the entire factor-$q^d$ discrepancy comes solely from column $0$, which has height $0$ (empty weight $1$) on $J^{c,d}_n$ versus height $1$ with pre-weight $d$ ($0$-rook weight $q^d$) on $J'_{n; d, c}$. For $(n, m, k, c, d, s, q) = (2, 0, 2, 1, 1, 0, 2)$, this column-$0$ factor $q^d = 2$ gives $S^{1,1}_{0,2}[2,2] = 4 \neq 8$ in both identities.
   - *Counterexamples*: `Papers.arxiv_1410_0742.erratum_t1_m_zero` and `Papers.arxiv_1410_0742.erratum_typeII_ne_m_zero` ([`Errata.lean`](Papers/arxiv_1410_0742/Errata.lean)).
   - *Repair*: Proved `Papers.arxiv_1410_0742.genStirlingCD_add_oh` and `genStirlingCD_add_ne` ([`TypeII.lean`](Papers/arxiv_1410_0742/TypeII.lean)) under the sharp condition $1 \le m \lor d = 0$, and proved the unconditional convolutions `genStirlingCDPrime_add_oh` and `genStirlingCDPrime_add_ne` on `jCDPrime`.

7. **Section 4 (`main.tex:333, 337-340`), Proposition 9 (`main.tex:358`), Theorem 10 (`main.tex:370`), Corollary 11 / Eq. (13) (`main.tex:385, 389`), and Theorem 12 / Eq. (14) (`main.tex:401`): Hsu–Shiue and Remmel–Wachs Type II specializations and sign/index discrepancies**
   - *Discrepancies*:
     - Section 4 (`main.tex:333`): Swaps the $(\alpha, \beta, \rho) = (0, 1, 0)$ specializations of $S^1$ and $S^2$ (`erratum_hsuShiue_swap_333`: at $(2,1)$, $S^1 = 1 \neq -1 = s(2,1)$ and $S^2 = -1 \neq 1 = S(2,1)$).
     - Section 4 (`main.tex:337-338`): Leaves the exponent parameter $t$ in $p^{t-k\beta}$ / $p^{t+\rho-k\alpha}$ unbound and omits the `_{p,q}` bracket subscripts.
     - Section 4 (`main.tex:340`): Contradicts itself at $(n, k) = (0, 0)$ by claiming both $S^{1,p,q}_{0,0} = S^{2,p,q}_{0,0} = 1$ and $S_{n,k} = 0$ if $k = 0$ (`erratum_rwPQStirling_zero_zero_340`); omits the boundary product $S^{1,p,q}_{n,0}(\alpha,\beta,\rho) = p^{nt} \prod_{i=0}^{n-1} [\rho - i\alpha]_{p,q}$ for $n \ge 1, \rho \neq 0$ (`erratum_rwStirling1_k_zero_340`: $1 \neq 0$ at $(1,1,1,2,1,0)$); and asserts general duality $S^{1,p,q}_{n,k}(\alpha,\beta,\rho) = S^{2,p,q}_{n,k}(\beta,\alpha,-\rho)$, which fails whenever $p \neq 1$ and $\rho \neq 0$ (`erratum_rwPQStirling_duality_340`: at $(0,1,2,3,2,0,2,1)$, $136/3 \neq 136/27$ on repaired `rwPQStirling1`/`2` and $76/3 \neq 76/27$ on literal $k = 0 \Rightarrow 0$ sequences).
     - Proposition 9 (`main.tex:358`): Identifies $S^{1,1,q}_{n,k}(\alpha,\beta,\rho)$ with $S^{\beta-\alpha, -\rho}_{-\beta+1, q}[n,k]$ on $J^{c,d}_n$, which has the wrong column-$0$ height and opposite sign on $\rho$ (`erratum_genStirlingCD_rwStirling1_358`: $0 \neq 1$ at $(0,1,1,2,1,0)$).
     - Theorem 10 (`main.tex:370`): Writes $S^{1,1,q}_{n,k}$ on the LHS instead of $S^{1,1,q}_{n+m,k}$ and uses $-\rho$ in place of $+\rho$ (`erratum_t1_rw_370`: $0 \neq 2$ at $(1,1,2,0,1,1,2)$).
     - Section 4 before Corollary 11 (`main.tex:385`): Writes $\sum_{k=0}^n S^{1,1,q}_n(\alpha,\beta,\rho)$ omitting the column index $k$ and $x^k$.
     - Corollary 11, Eq. (13) (`main.tex:389`): Omits $x^j$ on the RHS and uses $-\rho$ in place of $+\rho$ (`erratum_mezz_rw_389`: $5 \neq 3$ at $(0,1,2,0,1,1,2)$).
     - Theorem 12, Eq. (14) (`main.tex:401`): Reverses signs inside the $q$-exponent and bracket (`erratum_typeII_ne_401`: $8 \neq 1/2$ at $(1,1,1,0,1,1,2)$).
   - *Counterexamples*: `erratum_hsuShiue_swap_333`, `erratum_rwPQStirling_zero_zero_340`, `erratum_rwStirling1_k_zero_340`, `erratum_rwPQStirling_duality_340`, `erratum_genStirlingCD_rwStirling1_358`, `erratum_t1_rw_370`, `erratum_mezz_rw_389`, and `erratum_typeII_ne_401` ([`Errata.lean`](Papers/arxiv_1410_0742/Errata.lean)).
   - *Repairs*: Proved `hsuShiueS1_zero_one_zero` and `hsuShiueS2_zero_one_zero`, the general $(p,q,t)$ sequences `rwPQStirling1` and `rwPQStirling2` with `rwPQStirling1_one_left`, `rwPQStirling2_one_left`, sharp duality `rwPQStirling1_eq_rwPQStirling2_dual` ($p = 1 \lor \rho = 0$), and specializations `rwPQStirling1_zero_one_zero_one` / `rwPQStirling2_zero_one_zero_one` / `rwStirling2_zero_one_zero_one` ([`HsuShiue.lean`](Papers/arxiv_1410_0742/HsuShiue.lean)), `rwStirling1_succ_zero` (`HsuShiue.lean`), the exact $(VU)^n V$ correspondence `genStirlingCDPrime_eq_rwStirling1` ($S'^{\beta-\alpha,\rho}_{1-\beta,q}[n,k] = S^{1,1,q}_{n,k}(\alpha,\beta,\rho)$) and `genStirlingCDPrime_eq_rwStirling2` ([`TypeII.lean`](Papers/arxiv_1410_0742/TypeII.lean)), and the repaired Type II convolutions `rwStirling1_add_oh`, `rwBellPoly_add`, `rwBellPoly_add_one`, and `rwStirling1_add_ne` ([`TypeII.lean`](Papers/arxiv_1410_0742/TypeII.lean)).

8. **Remark 6 (`main.tex:349-350`): $m$-jump boards $Jb_{n,m}$ vs. $J^{c,d}_{n-1}$**
   - *Source text*: States that *"A 'special case' of $J^{c,d}_{n-1}$ with $c=m, d=0$ are the $m$-jump boards $Jb_{n,m}$ [Goldman–Haglund, Example 3] which have column heights $0, m, 2m, \ldots, (n-1)m$. One sees that these two boards have identical column pre-weights."*
   - *Discrepancy*: First, $J^{c,d}_{n-1}$ has $n - 1$ columns (heights $0, \dots, n - 2$), whereas $Jb_{n,m}$ has $n$ columns (heights $0, m, \dots, (n - 1)m$), so their rook weight sums disagree literally (at $n = 2, m = 2, k = 1, s = 0, q = 2$, $Jb_{2,2}$ has $1$-rook weight sum $3$ whereas $J^{2,0}_1$ has $0$ and $S^{2,0}_{0,2}[1,1] = 1$; at $n = 2, m = 1, k = 2, s = 0, q = 2$, $Jb_{2,1}$ has $0$-rook weight sum $2$ whereas $J^{1,0}_1$ has $1$ and $S^{1,0}_{0,2}[1,2] = 0$). Second, even after repairing width $n - 1 \to n$, for $m \neq 1$ and $n \ge 2$ the boards $Jb_{n,m}$ and $J^{m,0}_n$ have different column heights ($mj \neq j$, e.g. $2 \neq 1$ at $j = 1$) and cell pre-weights; only their *column pre-weight sums* agree ($\sum_r \mathrm{defaultPW}_{Jb}(j, r) = mj = \sum_r \mathrm{defaultPW}_{J^{m,0}_n}(j, r)$), which implies equality of rook weight sums by Proposition 2.
   - *Counterexample*: `Papers.arxiv_1410_0742.erratum_jJumpBoard_literal_349` ([`Errata.lean`](Papers/arxiv_1410_0742/Errata.lean)).
   - *Repair*: Proved `Papers.arxiv_1410_0742.jJumpBoard_colSum_eq_jCD` and `rookWeightSum_jJumpBoard_eq_genStirlingCD` ([`StirlingSpecialization.lean`](Papers/arxiv_1410_0742/StirlingSpecialization.lean)), identifying the $(n - k)$-rook weight sum on $Jb_{n,m}$ with $S^{m,0}_{s,q}[n, k]$ over $n$ columns.

9. **Section 5 Remark (`main.tex:407`): $B_{1,q}[n] = [n]_q!$**
   - *Source text*: Claims that "it is not true that $[n]_q! = \sum_{k=0}^n c_q[n,k]$, where $c_q[n,k] = S_{1,q}[n,k]$."
   - *Discrepancy*: By the triangular recurrence `genStirling_rec` (Proposition 1) at $s = 1$, $S_{1,q}[n,k] = c_q[n,k]$ (unsigned $q$-Stirling numbers of the first kind), whose sum over $k = 0, \dots, n$ is identically $[n]_q!$ for every $q > 0$ and $n \in \mathbb{N}$ (e.g., $21 = [3]_2! = \sum_{k=0}^3 S_{1,2}[3,k]$).
   - *Counterexample*: `Papers.arxiv_1410_0742.erratum_remark407_false` ([`Errata.lean`](Papers/arxiv_1410_0742/Errata.lean)), together with the general identity `Papers.arxiv_1410_0742.genBell_one_eq_qFactorial` ([`StirlingSpecialization.lean`](Papers/arxiv_1410_0742/StirlingSpecialization.lean)).

### Non-Vacuity Verification

`Papers.arxiv_1410_0742.intended_domain_nonvacuous` ([`Errata.lean`](Papers/arxiv_1410_0742/Errata.lean)) provides an explicit joint witness at $q = 2, s = 3, \alpha = 2, \beta = 5, \rho = 7, c = 3, d = 4, n = 2, m = 2, k = 1$ verifying that all standing hypotheses hold simultaneously with non-zero evaluations of `qBracket`, `genStirling`, `genStirlingCD`, and `rwStirling1`.

## Source & Attribution

- **Title**: *Rook theoretic proofs of some identities related to Spivey's Bell number formula*
- **Author(s)**: Ken Joffaniel M. Gonzales, Roberto B. Corcino, Richell O. Celeste
- **Copyright**: Copyright © 2014 Ken Joffaniel M. Gonzales, Roberto B. Corcino, Richell O. Celeste (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1410.0742 (`arXiv:1410.0742v4`); arXiv math.CO (2014)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` placeholders and zero external megatheorems or conjecture axioms.
- **Canonical Upstream Reuse**:
  - `Mathlib.Combinatorics.Enumerative.Stirling` (`Nat.stirlingFirst`, `Nat.stirlingSecond`, `Nat.signedStirlingFirst`)
  - `Mathlib.Combinatorics.Enumerative.Bell` (`Nat.bell`)
  - `PaperLib.NumberTheory.BernoulliPolynomial.QGenocchi` (`Real.qBracket`)
  - `PaperLib.Combinatorics.Enumerative.DegenerateStirling` (`degenerateDescPochhammer`)
  - `PaperLib.RingTheory.HabiroRing.QAnalogue` (`QAnalogue.qInt`, `QAnalogue.qFactorial`, `QAnalogue.qBinom`)
  - `PaperLib.Combinatorics.Enumerative.QBinomialPartition` (`QAnalogue.rectBox`, `QAnalogue.qBinom_eq_sum_rectBox_of_le`)
  - `PaperLib.Combinatorics.Enumerative.QStirling` (`QAnalogue.qStirlingSecond`)
  - `PaperLib.Combinatorics.QStirlingFirst.Basic` (`QAnalogue.qUnsignedStirlingFirst`)
  - `PaperLib.Combinatorics.Enumerative.Twelvefold` (`Nat.bell_eq_sum_stirlingSecond`)
  - `PaperLib.Combinatorics.Enumerative.Stirling` (`Nat.sum_stirlingFirst`)
- **Paper-Side Repair of Source Typographical & Boundary Discrepancies**: Nine source discrepancy groups (sign flips, missing shift terms, switched indices, swapped labels, unbound/inconsistent $(p,q)$ parameters, missing boundary conditions, an off-by-one $m$-jump board index, and one false remark in Section 5) were identified in `arXiv:1410.0742v4` (`main.tex`). Every discrepancy is demonstrated with an explicit counterexample theorem in [`Errata.lean`](Papers/arxiv_1410_0742/Errata.lean) (see [Formalization Notes](#formalization-notes)), and all amended statements and downstream theorems are proved in full.

## Module Map

| Module | Contents | Source (`main.tex`) |
| --- | --- | --- |
| [`Defs.lean`](Papers/arxiv_1410_0742/Defs.lean) | Word-outlined boards `boardHeightsOfWord`, `WeightedBoard`, `RookPlacement`, `RookRule` (`defaultRule`, `ruleR`), `Real.qBracket` bridges (`real_qBracket_ne_one`, `real_qBracket_natCast`), `jBoard`, `jPrimeBoard`, `jGeneralPrimeBoard`, `jCD`, `genStirling`, `genBellPoly`, `genBell`, `genStirlingCD`, Remark 1 (`sum_col_rook_weight`), and Figures 1–3 (`fig_rookplc2_weight`, `fig_rookplc_weight`) | §2 (L128–183, Remark 1), §4 (L344), Figures 1–3 (L464–525) |
| [`RookModel.lean`](Papers/arxiv_1410_0742/RookModel.lean) | Subset-sum expansion `rookWeightSum_eq_sum_powersetCard`, rule invariance `rookWeightSum_rule_eq`, column-sum invariance `rookWeightSum_eq_of_colSum` / `rookWeightSum_board_eq_of_colSum` (Proposition 2), prefix recurrences | §2 (Proposition 2, L180–183) |
| [`BinomialPartition.lean`](Papers/arxiv_1410_0742/BinomialPartition.lean) | Médicis–Leroux $q$-binomial partition identities `qBinom_eq_sum_nondecreasing` and `qBinom_eq_sum_weakComp` | §3 (L188–190) |
| [`StirlingSpecialization.lean`](Papers/arxiv_1410_0742/StirlingSpecialization.lean) | Equivalence with the original Goldman–Haglund cell-weight model (Remark 2, `placementWeight_defaultRule_eq_gh`), $m$-jump boards `jJumpBoard` and `jJumpBoard_colSum_eq_jCD` / `rookWeightSum_jJumpBoard_eq_genStirlingCD` (Remark 6), Proposition 1 (`genStirling_rec`), specializations to $q$-Stirling, $q$-unsigned Stirling first kind, classical Stirling, Bell, factorial, and $q$-factorial numbers (`genBell_one_eq_qFactorial`) | §2 (Proposition 1, Remark 2, L147–174), §4 (Remark 6, L349–350) |
| [`HsuShiue.lean`](Papers/arxiv_1410_0742/HsuShiue.lean) | `degenerateDescPochhammer` expansions (`degenerateDescPochhammer_eq_sum_hsuShiueS1`/`_S2`), Hsu–Shiue numbers `hsuShiueS1`/`hsuShiueS2`, Remmel–Wachs $(p,q)$-brackets `pqBracket`, general $(p,q,t)$ and $(1,q)$ Type II Stirling numbers (`rwPQStirling1`/`2`, `rwStirling1`/`2`, sharp duality `rwPQStirling1_eq_rwPQStirling2_dual`, classical specializations), Bell polynomials `rwBellPoly`, and repaired board `jCDPrime` / `genStirlingCDPrime` | §4 (L328–341, L344), Proposition 9 (L358) |
| [`LemmaAlpha.lean`](Papers/arxiv_1410_0742/LemmaAlpha.lean) | Repaired greedy subset decomposition `lemma1_exists_unique` (Lemma 3 for $j + 1 \le h(j)$), $S^{c,0}_{s,q}$ API, and both forms of Lemma 4 / Eqs. (2)–(3) (`lemmaAlpha_general_oh`, `lemmaAlpha_general_oh1`, `lemmaAlpha_oh`, `lemmaAlpha_oh1`) | §3 (Lemma 3, Lemma 4, Eqs. (2)–(3), L196–222) |
| [`Convolution.lean`](Papers/arxiv_1410_0742/Convolution.lean) | Two-block board splitting `rookWeightSum_jCD_split`, additive convolutions `genStirling_add_oh` (Theorem 5, Eq. (4)) and `genStirling_add_ne` (Theorem 6, Eq. (7)), pivot splitting `rookWeightSum_jBoard_succ_pivot`, and `genStirling_succ_add_oh` / `genStirling_succ_add_oh1` (Theorem 7, Eqs. (10)–(11)) | §3 (Theorems 5–7, Eqs. (4), (7), (10)–(11), L228–277) |
| [`TypeII.lean`](Papers/arxiv_1410_0742/TypeII.lean) | Boundary values and recurrence `genStirlingCD_rec` (Proposition 9, $2 \le n$), full recurrence for `genStirlingCDPrime` and identifications `genStirlingCDPrime_eq_rwStirling1` / `_eq_rwStirling2`, splitting and Type II convolutions `genStirlingCD_add_oh`, `genStirlingCD_add_ne`, `rwStirling1_add_oh` (Theorem 10), `rwBellPoly_add`, `rwBellPoly_add_one` (Corollary 11, Eq. (13)), `rwStirling1_add_ne` (Theorem 12, Eq. (14)) | §4 (Proposition 9, Theorem 10, Corollary 11 / Eq. (13), Theorem 12 / Eq. (14), L352–405) |
| [`BellIdentities.lean`](Papers/arxiv_1410_0742/BellIdentities.lean) | Normal-ordering rescaled recurrence `normalOrder_rescaled_rec`, Remark 3 (`lemmaAlpha_term_ne_witness`), generalized Bell convolutions (`genBellPoly_add_oh` Eq. (5), `genBell_add_oh` Eq. (6), `genBellPoly_add_ne` Eq. (8), `genBell_add_ne` Eq. (9)), Katriel's $q$-Spivey identity `katriel_qBell_add`, Spivey's Bell formula `spivey_bell` (Eq. (1)), Mező's duals (Remark 4, Eq. (12) repaired: `mezo_dual_factorial_repaired`, `mezo_dual_factorial_ne`, `mezo_dual_factorial_reindexed`), new $1/q$-identity `qStirlingSecond_add_inv`, multi-group partition Proposition 8 (`genStirling_sum_eq_prod`, repaired `genStirling_pivot_sum_eq_prod`, `_rule` variants), and `rwBellPoly_add_mezo_zero_one` | §1 Eq. (1) (L122), §2 (L158), §3 (Remark 3, Theorems 5–6 Eqs. (5)–(6), (8)–(9), Remark 4 Eq. (12), Proposition 8, L224–323), §4 (L393) |
| [`Errata.lean`](Papers/arxiv_1410_0742/Errata.lean) | Standard-Lean-axioms counterexamples for all 9 source discrepancy groups and joint non-vacuity witness `intended_domain_nonvacuous` | §3–§5 ([Formalization Notes](#formalization-notes)) |

All 10 modules are re-exported by [`../arxiv_1410_0742.lean`](Papers/arxiv_1410_0742/).
