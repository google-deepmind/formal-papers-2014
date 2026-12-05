# Formalization of Murat Kirişci, *"$p$-Hahn Sequence Space"* (`arXiv:1401.2475`)

## Formalization Notes

Notes on compiled statements in Murat Kirişci, *"$p$-Hahn Sequence Space"* (`arXiv:1401.2475`, `main.tex`) that fail as literally stated under the paper's standing assumptions (`1 < p < \infty`, with 1-based shifted natural weights `k \mapsto n + 1` on `\mathbb{N} \to \mathbb{C}`). Every item below has a formal disproof theorem verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_1401_2475`, alongside the non-vacuity witness `Papers.arxiv_1401_2475.nonvacuity_pHahnSpace`.

### 1. Theorem 2.2 (`main.tex:149–151`): `h_p = \ell_p \cap \int bv_0^p`

- **Compiled statement**: Claims `h_p = \ell_p \cap \int bv^p = \ell_p \cap \int bv_0^p`.
- **Note**: The first equality `h_p = \ell_p \cap \int bv^p` holds, but the second equality fails for every `1 < p`: a sequence `x \in h_p` need not satisfy `(k + 1) x_k \to 0`.
- **Counterexample & Lean refutation**: `x_n = (n + 1)^{-(p+1)/(2p)}` satisfies `x \in h_p` while `|(n + 1) x_n| = (n + 1)^{(p-1)/(2p)} \ge 1 \not\to 0`. Formally disproved in `Papers.arxiv_1401_2475.pHahnSet_ne_lp_inter_intBV0p` (with the true equality proved in `Papers.arxiv_1401_2475.pHahnSet_eq_lp_inter_intBVp`).

### 2. Theorem 2.3 (`main.tex:193–195`): `$AK$-property` of `h_p` for `1 < p`

- **Compiled statement**: Claims `h_p` (`1 < p < \infty`) is a `$BK$-space` with the `$AK$-property`.
- **Note**: While `h_p` is a `$BK$-space` for all `1 \le p` and `h = h_1` has `$AK`, `h_p` does not have `$AK` when `1 < p`. In the proof (`main.tex:204`), `\|x - x^{[m]}\|_{h_p}` omits the boundary jump term `(m + 1) |x_{m+1}|` arising from `(M(x - x^{[m]}))_m = -(m + 1) x_{m+1}`.
- **Counterexample & Lean refutation**: For `x_n = (n + 1)^{-(p+1)/(2p)} \in h_p`, `\|x - x^{[m]}\|_{h_p} \ge (m + 1)|x_{m+1}| \ge 1/2` for all `m`. Formally disproved in `Papers.arxiv_1401_2475.not_isAKSpace_pHahnSpace` (with `p = 1` AK proved in `Papers.arxiv_1401_2475.isAKSpace_pHahnSpace_one`). Corollary 2.4 (`isADSpace_pHahnSpace`) remains true and is proved directly from the Schauder basis `b^{(k)}` in Theorem 2.5.

### 3. Theorem 2.7 (`main.tex:279–285`): Incomparability of `h_p` and `\ell_\infty`

- **Compiled statement**: Claims neither of `h_p` and `\ell_\infty` includes the other (`1 < p < \infty`), offering `b_k = \sum_{i=1}^k 1/(i+1)` as a witness in `h_p \setminus \ell_\infty`.
- **Note**: By definition every `x \in h_p` satisfies `\lim_k x_k = 0`, so `h_p \subset c_0 \subset \ell_\infty`; in particular, the divergent partial-sum sequence `b_k` does not lie in `c_0` or `h_p`.
- **Counterexample and formalization**: Both `Papers.arxiv_1401_2475.not_pHahnSet_incomparable_lInfty` and `Papers.arxiv_1401_2475.harmonicPartialSum_not_mem_pHahnSet` are formally proved, together with the true strict inclusion `h_p \subset \ell_\infty` in `Papers.arxiv_1401_2475.pHahnSet_ssubset_lInfty`.

### 4. Theorem 3.6 (`main.tex:360–367`): `\alpha`-duals `d_1` and `d_2`

- **Compiled statement**: Claims `[h_p]^\alpha = d_1` and `[h]^\alpha = d_2`, where `d_1` and `d_2` sum `|\sum_{n \in K} a_n / (k+1)|^q` (resp. `q = 1`) over all `k \in \mathbb{N}` without restricting to `n \le k`.
- **Note**: In the proof (`main.tex:376–380`), the summation matrix `D_{nk}` is nonzero only for `k \ge n`, i.e. `n \le k`. Dropping the `n \le k` filter in `d_1` and `d_2` makes the sum factor as `|\sum_{n \in K} a_n|^q \sum_{k=0}^\infty (k+1)^{-q}`.
- **Counterexamples & Lean refutations**:
  - For `p = 1`: `unitSeq 0 \in h^\alpha \setminus d_2` since `\sum_k (k+1)^{-1}` diverges (`Papers.arxiv_1401_2475.alphaDual_pHahnSet_one_ne_d2Set`).
  - For `1 < p`: `a_n = (n + 1)^{-1} \in \ell_q \subseteq h_p^\alpha` (`h_p \subseteq \ell_p`) fails to be in `d_1` because taking `K = \{0, \dots, N-1\}` yields unbounded harmonic sums (`Papers.arxiv_1401_2475.alphaDual_pHahnSet_ne_d1Set`).
- **Amended characterizations**: `Papers.arxiv_1401_2475.mem_alphaDual_pHahnSet_one_iff` (`\sup_j (j+1)^{-1} \sum_{n=0}^j |a_n| < \infty`) and `Papers.arxiv_1401_2475.mem_alphaDual_pHahnSet_iff` (restoring `n \in K.filter (\cdot \le k)`).

### 5. Theorem 3.7 (`main.tex:386–407`): `\beta`-dual `d_3` and `d_3 \subset cs`

- **Compiled statement**: Claims `[h_p]^\beta = d_3` (`1 < p < \infty`) and (`main.tex:406`) `d_3 \subset cs`.
- **Note**: Both claims fail:
  1. `(-1)^k \in d_3 \setminus cs`, giving a counterexample to `d_3 \subseteq cs` (`Papers.arxiv_1401_2475.not_d3Set_subset_cs`).
  2. In `main.tex:397`, summing `a_k \sum_{j=k}^n y_j / (j+1)` omits the Abel boundary term `(\sum_{j=0}^n a_j) x_{n+1}` and reverses the index bounds inside `d_3`.
- **Counterexample & Lean refutation**: `a_j = (j + 1)^{-1/q}` satisfies `\sum_{j=k}^n a_j \le p (n + 1)^{1/p}` by the mean value theorem, giving `a \in d_3`, while the Cesàro averages `(k+1)^{-1} \sum_{j=0}^k a_j \ge (k+1)^{-1/q}` fail to lie in `\ell_q`, so `a \notin [h_p]^\beta` (`Papers.arxiv_1401_2475.betaDual_pHahnSet_ne_d3Set`).
- **Amended characterizations**: `Papers.arxiv_1401_2475.mem_betaDual_pHahnSet_iff` (`a \in [h_p]^\beta \iff ((k+1)^{-1} \sum_{j=0}^k a_j) \in \ell_q \land \sup_n (n+1)^{-1/p} |\sum_{j=0}^n a_j| < \infty`) and `Papers.arxiv_1401_2475.mem_fDual_pHahnSpace_iff`.

### 6. Corollary 3.9(i) (`main.tex:420–425`): `[h_p]^\beta = [h_p]^f` for `1 < p`

- **Compiled statement**: Claims `[h_p]^\beta = [h_p]^f` by citing Theorem 2.3's `$AK$-property` and Lemma 3.8(ii).
- **Note**: Since `h_p` fails `$AK` for `1 < p`, `[h_p]^\beta \subsetneq [h_p]^f`: membership in `[h_p]^f` requires only `((k+1)^{-1} \sum_{j=0}^k a_j) \in \ell_q`, whereas `[h_p]^\beta` additionally requires `\sup_n (n+1)^{-1/p} |\sum_{j=0}^n a_j| < \infty`.
- **Counterexample & Lean refutation**: Choosing `c` supported on `k = 2^m` with `c_{2^m} = 2^{-m/(2q)}` and `a_0 = c_0`, `a_{k+1} = (k+2) c_{k+1} - (k+1) c_k` yields `a \in [h_p]^f \setminus [h_p]^\beta` (`Papers.arxiv_1401_2475.betaDual_pHahnSet_ne_fDual`). At `p = 1`, `[h]^\beta = [h]^f` holds (`Papers.arxiv_1401_2475.betaDual_pHahnSet_one_eq_fDual`). Corollary 3.9(ii) (`[h_p]^\beta = [h_p]^\gamma` for `1 \le p`) remains true via the `$AD$-property` (`Papers.arxiv_1401_2475.betaDual_pHahnSet_eq_gammaDual`).

### 7. Corollary 4.2 (`main.tex:452–463`): Matrix classes `(\ell_1 : h)` and `(c : h) = (c_0 : h) = (\ell_\infty : h)`

- **Compiled statement**: Claims `A \in (\ell_1 : h)` iff `\sup_k \sum_n |\widetilde{a}_{nk}| < \infty` (part (i)), and `A \in (c : h) = (c_0 : h) = (\ell_\infty : h)` iff `\sup_{K \in \mathcal{F}} \sum_n |\sum_{k \in K} \widetilde{a}_{nk}| < \infty` (part (ii)).
- **Note**: In `h = M^{-1}(c_0 \text{...})` vs `(\text{target}) \in h`, the condition `\widetilde{A}x \in \ell_1` ensures `(A x)_n` converges, not that `(A x)_n \to 0`; both characterizations omit `\forall k, \lim_n a_{nk} = 0` (`MemC0Seq (fun n ↦ A n k)`). Note that the equality `(c : h) = (c_0 : h) = (\ell_\infty : h)` itself is true.
- **Counterexample & Lean refutations**: The constant-row matrix `A_{nk} = (\text{unitSeq } 0)_k` has `\widetilde{A} = 0` (satisfying both right-hand conditions) while `A e_0 = (1, 1, \dots) \notin c_0`. Formally disproved in `Papers.arxiv_1401_2475.not_memMatrixClass_l1_h_iff_paper` and `Papers.arxiv_1401_2475.not_memMatrixClass_c_h_iff_paper`, with repaired sharp criteria proved in `Papers.arxiv_1401_2475.memMatrixClass_l1_h_iff`, `Papers.arxiv_1401_2475.memMatrixClass_lInfty_h_iff`, and the true triple equality in `Papers.arxiv_1401_2475.matrixClass_c_h_eq_c0_h_eq_lInfty_h`.

### 8. Theorem 4.3 (`main.tex:465–487`): Reduction of `(h_p : \mu)` to `(h : \mu)` via `\overline{A}`

- **Compiled statement**: Claims `A \in (h_p : \mu)` iff `(a_{nk})_k \in [h_p]^\beta` for all `n` and `\overline{A} \in (h : \mu)`, where `\overline{a}_{nk} = \sum_{j=k}^\infty a_{nj}/(j+1)`.
- **Note**: The proof (`main.tex:474–486`) both transposes the Abel-summation weights (`\sum_{j=k}^\infty a_{nj}/(j+1)` instead of `(k+1)^{-1} \sum_{j=0}^k a_{nj}`) and treats `h_p` (`M`-transform in `\ell_p`) as isomorphic to `h` (`M`-transform in `\ell_1`).
- **Counterexample & Lean refutations**: For any `1 < p`, the diagonal matrix `A_{nn} = (n + 1)^{(3p+1)/(4p)}` has finitely supported rows (hence in `[h_p]^\beta`), `\overline{A}_{nk} = (n+1)^{-(p-1)/(4p)}` for `k \le n` (`0` for `k > n`) satisfying `\overline{A} \in (h : c_0) \subseteq (h : c) \subseteq (h : \ell_\infty)`, yet `A` maps `x_n = (n + 1)^{-(p+1)/(2p)} \in h_p` to `(n + 1)^{(p-1)/(4p)} \notin \ell_\infty`. Formally disproved for linear sequence spaces `\mu : \mathrm{Submodule}\ \mathbb{C}\ (\mathbb{N} \to \mathbb{C})` in `Papers.arxiv_1401_2475.not_memMatrixClass_pHahn_mu_iff_aBar` (and specifically at `\mu = c` and `\mu = c_0` in `not_memMatrixClass_pHahn_c_iff_aBar`, `not_memMatrixClass_pHahn_c0_iff_aBar`).

### 9. Theorem 4.4 (`main.tex:491–501`): Equivalence `A \in (\mu : h_p) \iff \widetilde{A} \in (\mu : h)`

- **Compiled statement**: Claims `A \in (\mu : h_p) \iff \widetilde{A} \in (\mu : h)` for any sequence space `\mu`.
- **Note**: Both implications fail over linear sequence spaces `\mu : \mathrm{Submodule}\ \mathbb{C}\ (\mathbb{N} \to \mathbb{C})`:
  - `(\Rightarrow)` fails for `1 < p` because `\widetilde{A} x = M(A x) \in \ell_p` does not imply `M(A x) \in \ell_1`.
  - `(\Leftarrow)` fails for all `1 \le p` because `\widetilde{A} = 0 \in (\mu : h)` does not imply `A x \in c_0`.
- **Counterexamples & Lean refutations**: `A = \mathrm{id}` on `\mu = h_p` (`\widetilde{\mathrm{id}} = M`) refutes `(\Rightarrow)` via `h \subsetneq h_p` (`Papers.arxiv_1401_2475.not_memMatrixClass_mu_pHahn_imp_aTilde_h` and `not_memMatrixClass_pHahn_pHahn_imp_aTilde_h`); `A_{nk} = (\text{unitSeq } 0)_k` on `\mu = h_p` refutes `(\Leftarrow)` (`Papers.arxiv_1401_2475.not_memMatrixClass_aTilde_h_imp_mu_pHahn` and `not_memMatrixClass_aTilde_h_imp_pHahn_pHahn`).

### 10. Corollary 4.5(i)–(iv) (`main.tex:505–522`): Characterizations of `(h_p : \ell_\infty)`, `(h_p : c)`, `(h_p : c_0)`, `(h_p : \ell_1)`

- **Compiled statement**: Combines Theorem 4.3 with Lemma 3.1–3.4 and inserts `q`-th powers onto `|\sum_{v} \overline{a}_{nv}|`.
- **Note**: All four parts fail for every `1 < p`.
- **Counterexamples & Lean refutations**:
  - Parts (i)–(iii): the diagonal matrix `diagAlpha p` (`A_{nn} = (n+1)^{(3p+1)/(4p)}`) satisfies all stated right-hand bounds for `\overline{A}` (even under both uniform `(n, k)` and pointwise-in-`n` readings of (4.5)(i)), yet fails `A \in (h_p : \ell_\infty)`, `(h_p : c)`, `(h_p : c_0)` (`Papers.arxiv_1401_2475.not_memMatrixClass_pHahn_lInfty_iff_paper`, `not_memMatrixClass_pHahn_lInfty_iff_paper_pointwise`, `not_memMatrixClass_pHahn_c_iff_paper`, `not_memMatrixClass_pHahn_c0_iff_paper`).
  - Part (iv): the identity matrix `idMatrix` has finitely supported rows, `\overline{\mathrm{id}}_{nk} = (n+1)^{-1}` for `k \le n`, and bounded `q`-norm sums (`q = \mathrm{dualConj}\ p > 1`), yet maps `x_n = (n+1)^{-1} \in h_p` to `x \notin \ell_1` (`Papers.arxiv_1401_2475.not_memMatrixClass_pHahn_l1_iff_paper`).

### 11. Corollary 4.6(i)–(ii) (`main.tex:524–535`): Characterizations of `(\ell_1 : h_p)` and `(c : h_p) = (c_0 : h_p) = (\ell_\infty : h_p)`

- **Compiled statement**: Claims `A \in (\ell_1 : h_p)` iff `\sup_{K \in \mathcal{F}} \sum_k |\sum_{n \in K} \widetilde{a}_{nk}| < \infty` (part (i)), and `A \in (c : h_p) = (c_0 : h_p) = (\ell_\infty : h_p)` iff `\sup_{K \in \mathcal{F}} \sum_n |\sum_{k \in K} \widetilde{a}_{nk}| < \infty` (part (ii)).
- **Note**: Both characterizations omit the null-column requirement `\forall k, (a_{nk})_n \in c_0` and replace `\ell_p`-conditions on `\widetilde{A}` by `\ell_1`-conditions (while the triple equality `(c : h_p) = (c_0 : h_p) = (\ell_\infty : h_p)` itself is true for `1 < p`).
- **Counterexample & Lean refutations**: `A_{nk} = (\text{unitSeq } 0)_k` has `\widetilde{A} = 0` while `A e_0 = (1, 1, \dots) \notin c_0`, disproving both equivalences in `Papers.arxiv_1401_2475.not_memMatrixClass_l1_pHahn_iff_paper` and `Papers.arxiv_1401_2475.not_memMatrixClass_c_pHahn_iff_paper`. The true triple equality and repaired `(\ell_1 : h_p)` characterization are proved in `Papers.arxiv_1401_2475.matrixClass_c_pHahn_eq_c0_pHahn_eq_lInfty_pHahn` and `Papers.arxiv_1401_2475.memMatrixClass_l1_pHahn_iff`.

## Source & Attribution

- **Title**: *p_Hahn Sequence Space*
- **Author(s)**: Murat Kirişci
- **Copyright**: Copyright © 2014 Murat Kirişci (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1401.2475 (`arXiv:1401.2475`); arXiv math.FA (2014)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All Lean 4 proofs and refutations in `Papers/arxiv_1401_2475/` live strictly inside `namespace Papers.arxiv_1401_2475`, carry zero `sorry`, and are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external `megatheorem` axioms. The formalization reuses canonical sequence-space and BK/FK-space carriers from `Mathlib`, `TauCeti`, and `PaperLib.Analysis.SequenceSpace.*` (`GenHahnSpace`, `IsBKSpace`, `IsAKSpace`, `IsFrechetSequenceSpace`, `alphaDual`, `betaDual`, `gammaDual`, `MemMatrixClass`, `IsSolidSeqSpace`, `IsMonotoneSeqSpace`, `IsPerfectSeqSpace`, `sum_div_rpow_le_hardy`), adopting 1-based shifted natural weights `k \mapsto n + 1` on `ℕ → ℂ` matching `SequenceSpace.GenHahnSpace` (the source writes `\mathbb{N} = \{0, 1, 2, \dots\}` in §1 while using weights `k`, `1/k`, and `x_{k-1}` starting at `k = 1`).

This formalization addresses every compiled definition, lemma, proposition, theorem, and corollary in `main.tex`, formally refuting eleven inaccurate literal claims rather than asserting them as true:
- All sound definitions, structural theorems, and matrix lemmas are proved under standard Lean axioms (`0` `sorry`).
- Eleven groups of statements across §§2–4 do not hold as written under the paper's standing assumptions; each literal statement admits a formal counterexample under standard Lean axioms (`0` `sorry`) satisfying all standing hypotheses alongside the non-vacuity witness `Papers.arxiv_1401_2475.nonvacuity_pHahnSpace`, and amended sharp characterizations are proved for `[h]^\alpha`, `[h_p]^\alpha`, `[h_p]^\beta`, `[h_p]^f`, `(\ell_1 : h)`, `(\ell_\infty : h)`, and `(\ell_1 : h_p)` as well as the triple equalities `(c : h_p) = (c_0 : h_p) = (\ell_\infty : h_p)` (`1 \le p`).

## Refuted Key Results

Each refuted compiled claim from `main.tex` (`arXiv:1401.2475`) is disproved directly under all standing hypotheses and standard Lean axioms (detailed counterexamples and repairs are documented in `## Formalization Notes`):

- **Theorem 2.2, second equality** (`main.tex:149–151`, `arXiv:1401.2475`): `h_p = \ell_p \cap \int bv_0^p` for `1 < p` is refuted by `Papers.arxiv_1401_2475.pHahnSet_ne_lp_inter_intBV0p` (see `## Formalization Notes`). True identity `h_p = \ell_p \cap \int bv^p` is proved in `Papers.arxiv_1401_2475.pHahnSet_eq_lp_inter_intBVp`. Downstream results not formalized (depend on refuted Theorem 2.2): None.
- **Theorem 2.3, `$AK$-property` for `1 < p`** (`main.tex:193–195`, `arXiv:1401.2475`): refuted by `Papers.arxiv_1401_2475.not_isAKSpace_pHahnSpace` (see `## Formalization Notes`). The BK-space property (`isBKSpace_pHahnSpace`), `p = 1` AK-property (`isAKSpace_pHahnSpace_one`), and Corollary 2.4 (`isADSpace_pHahnSpace`, proved unconditionally from Theorem 2.5) are proved. Downstream results not formalized (depend on refuted Theorem 2.3): None.
- **Theorem 2.7** (`main.tex:279–285`, `arXiv:1401.2475`): incomparability of `h_p` and `\ell_\infty` and membership of `b_k = \sum_{i=1}^k 1/(i+1)` in `h_p` are refuted by `Papers.arxiv_1401_2475.not_pHahnSet_incomparable_lInfty` and `Papers.arxiv_1401_2475.harmonicPartialSum_not_mem_pHahnSet` (see `## Formalization Notes`); true strict inclusion `h_p \subset \ell_\infty` is proved in `Papers.arxiv_1401_2475.pHahnSet_ssubset_lInfty`. Downstream results not formalized (depend on refuted Theorem 2.7): None.
- **Theorem 3.6** (`main.tex:360–367`, `arXiv:1401.2475`): `[h]^\alpha = d_2` and `[h_p]^\alpha = d_1` (`1 < p`) are refuted by `Papers.arxiv_1401_2475.alphaDual_pHahnSet_one_ne_d2Set` and `Papers.arxiv_1401_2475.alphaDual_pHahnSet_ne_d1Set` (see `## Formalization Notes`); repaired characterizations are proved in `mem_alphaDual_pHahnSet_one_iff` and `mem_alphaDual_pHahnSet_iff`. Downstream results not formalized (depend on refuted Theorem 3.6): None.
- **Theorem 3.7** (`main.tex:386–407`, `arXiv:1401.2475`): `d_3 \subset cs` and `[h_p]^\beta = d_3` (`1 < p`) are refuted by `Papers.arxiv_1401_2475.not_d3Set_subset_cs` and `Papers.arxiv_1401_2475.betaDual_pHahnSet_ne_d3Set` (see `## Formalization Notes`); repaired characterizations are proved in `mem_betaDual_pHahnSet_iff` and `mem_fDual_pHahnSpace_iff`. Downstream results not formalized (depend on refuted Theorem 3.7): None (Corollary 3.11 is proved unconditionally in `Duals.lean`).
- **Corollary 3.9(i)** (`main.tex:420–425`, `arXiv:1401.2475`): `[h_p]^\beta = [h_p]^f` (`1 < p`) is refuted by `Papers.arxiv_1401_2475.betaDual_pHahnSet_ne_fDual` (see `## Formalization Notes`); `[h]^\beta = [h]^f` (`p = 1`) and Corollary 3.9(ii) `[h_p]^\beta = [h_p]^\gamma` (`1 \le p`) are proved in `betaDual_pHahnSet_one_eq_fDual` and `betaDual_pHahnSet_eq_gammaDual`. Downstream results not formalized (depend on refuted Corollary 3.9(i)): None.
- **Corollary 4.2(i)–(ii)** (`main.tex:452–463`, `arXiv:1401.2475`): the stated characterizations of `(\ell_1 : h)` and `(c : h) = (c_0 : h) = (\ell_\infty : h)` are refuted by `Papers.arxiv_1401_2475.not_memMatrixClass_l1_h_iff_paper` and `Papers.arxiv_1401_2475.not_memMatrixClass_c_h_iff_paper` (see `## Formalization Notes`); the true triple equality `matrixClass_c_h_eq_c0_h_eq_lInfty_h` and amended criteria `memMatrixClass_l1_h_iff`, `memMatrixClass_lInfty_h_iff` are proved. Downstream results not formalized (depend on refuted Corollary 4.2): None.
- **Theorem 4.3** (`main.tex:465–487`, `arXiv:1401.2475`): `A \in (h_p : \mu) \iff (\forall n, A_n \in [h_p]^\beta) \land \overline{A} \in (h : \mu)` is refuted for `1 < p` over linear sequence spaces `\mu` by `Papers.arxiv_1401_2475.not_memMatrixClass_pHahn_mu_iff_aBar` (plus concrete `\mu = c, c_0` failures `not_memMatrixClass_pHahn_c_iff_aBar`, `not_memMatrixClass_pHahn_c0_iff_aBar`; see `## Formalization Notes`). Downstream results not formalized (depend on refuted Theorem 4.3): None.
- **Theorem 4.4** (`main.tex:491–501`, `arXiv:1401.2475`): both directions of `A \in (\mu : h_p) \iff \widetilde{A} \in (\mu : h)` over linear sequence spaces `\mu` are refuted by `Papers.arxiv_1401_2475.not_memMatrixClass_mu_pHahn_imp_aTilde_h` and `not_memMatrixClass_pHahn_pHahn_imp_aTilde_h` (`1 < p`), and `Papers.arxiv_1401_2475.not_memMatrixClass_aTilde_h_imp_mu_pHahn` and `not_memMatrixClass_aTilde_h_imp_pHahn_pHahn` (`1 \le p`; see `## Formalization Notes`). Downstream results not formalized (depend on refuted Theorem 4.4): None.
- **Corollary 4.5(i)–(iv)** (`main.tex:505–522`, `arXiv:1401.2475`): all four characterizations of `(h_p : \ell_\infty)`, `(h_p : c)`, `(h_p : c_0)`, and `(h_p : \ell_1)` are refuted for `1 < p` by `Papers.arxiv_1401_2475.not_memMatrixClass_pHahn_lInfty_iff_paper`, `not_memMatrixClass_pHahn_lInfty_iff_paper_pointwise`, `not_memMatrixClass_pHahn_c_iff_paper`, `not_memMatrixClass_pHahn_c0_iff_paper`, and `not_memMatrixClass_pHahn_l1_iff_paper` (see `## Formalization Notes`). Downstream results not formalized (depend on refuted Corollary 4.5): None.
- **Corollary 4.6(i)–(ii)** (`main.tex:524–535`, `arXiv:1401.2475`): the stated characterizations of `(\ell_1 : h_p)` and `(c : h_p) = (c_0 : h_p) = (\ell_\infty : h_p)` are refuted for `1 < p` by `Papers.arxiv_1401_2475.not_memMatrixClass_l1_pHahn_iff_paper` and `Papers.arxiv_1401_2475.not_memMatrixClass_c_pHahn_iff_paper` (see `## Formalization Notes`); the true triple equality `matrixClass_c_pHahn_eq_c0_pHahn_eq_lInfty_pHahn` and repaired `(\ell_1 : h_p)` criterion `memMatrixClass_l1_pHahn_iff` are proved. Downstream results not formalized (depend on refuted Corollary 4.6): None.

## Module Structure

- [`Papers/arxiv_1401_2475.lean`](Papers/arxiv_1401_2475/): root export module importing all submodules.
- [`Defs.lean`](Papers/arxiv_1401_2475/Defs.lean): `mTransform`, `mMatrix`, `MemPHahn`, `pHahnSet`, Banach BK-space / FK-space `PHahnSpace`, `PHahnSpace.toLpEquiv`, `bBasis` / `bBasisVec`, `intSpace`, `MemBVpSeq`, `MemBV0pSeq`, `sigmaInfty`, `d1Set`, `d2Set`, `d3Set`, `fDual`, `aTilde`, `aBar`, and `nonvacuity_pHahnSpace`.
- [`ClassicalHahnAndHardy.lean`](Papers/arxiv_1401_2475/ClassicalHahnAndHardy.lean): §2 theorems and refutations (`Lemma 2.1`, discrete tail Hardy inequality, `Theorem 2.2`–`Theorem 2.8`, `Corollary 2.4`).
- [`MatrixLemmas.lean`](Papers/arxiv_1401_2475/MatrixLemmas.lean): `Lemma 3.1`–`Lemma 3.5`, `Lemma 3.8` (Wilansky Theorem 7.2.7), `Lemma 3.10`, and `Lemma 4.1`.
- [`Duals.lean`](Papers/arxiv_1401_2475/Duals.lean): §3 dual characterizations, refutations, and non-monotonicity (`Theorem 3.6`, `Theorem 3.7`, `Corollary 3.9`, `Corollary 3.11`).
- [`MatrixTransformations.lean`](Papers/arxiv_1401_2475/MatrixTransformations.lean): §4 matrix-class theorems, refutations, triple equalities, and amended criteria (`Corollary 4.2`, `Theorem 4.3`, `Theorem 4.4`, `Corollary 4.5`, `Corollary 4.6`).
- `## Formalization Notes`: detailed mathematical summary of the eleven refuted statement groups, counterexamples, and amended theorems.
