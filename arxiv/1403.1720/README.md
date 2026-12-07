# The Sequence Space `bv` and Some Applications (`arXiv:1403.1720v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`namespace Papers.arxiv_1403_1720`) of Murat Kirişci, *The sequence space `bv` and some applications* (`arXiv:1403.1720v1`, 2014-03-07). All definitions and theorems are built on canonical `Mathlib`, `TauCeti`, and `PaperLib` sequence-space carriers (`lp`, `C₀(ℕ, 𝕜)`, `ConvergentSeq`, `MatrixDomain`, `BVSeq`, `IsBKSpace`, `IsAKSpace`, `IsFrechetSequenceSpace`, `Seminorm.LocalCompletion`) and proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Sections 1–2 are formalized faithfully. Several displayed formulas and theorem statements in Sections 3.1–3.3 (`bv(C)`, `bv(G)`, and `bv(R)`) contain index swaps, dropped diagonal terms, or mismatched dual-space conditions in the source LaTeX; each is formalized in sharp amended form in `WeightedMeanBV.lean`, `RieszBV.lean`, and `CesaroBV.lean`, with explicit standard-Lean-axioms counterexample theorems disproving the literal statements in `ErrataCounterexamples.lean` and documented in `## Formalization Notes`. Section 4 (`Conclusion`, `main.tex:576–589`) contains bibliographic remarks and open future directions rather than formal mathematical claims.

## Source & Attribution

- **Title**: *The sequence space bv and some applications*
- **Author(s)**: Murat Kirişci
- **Copyright**: Copyright © 2014 Murat Kirişci (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1403.1720v1 (`arXiv:1403.1720v1`); arXiv math.FA (2014)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this README are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| File | Contents |
|:--- |:--- |
| [Papers/arxiv_1403_1720.lean](Papers/arxiv_1403_1720/) | Public umbrella module re-exporting all submodules below. |
| [Defs.lean](Papers/arxiv_1403_1720/Defs.lean) | Bounded series (`MemBSSeq`), `seqDivSet`, `multiplierSet`, `alphaDual`, `gammaDual`, generalized weighted mean `G(u, v)`, `Γ = Δ G(u, v)`, `Γ⁻¹`, `BvGSeq`, Riesz mean `R^q`, `Σ = Δ R^q`, `Σ⁻¹`, `BvRSeq`, Cesàro mean `C₁`, `Φ = Δ C₁`, `Φ⁻¹`, and `BvCSeq`. |
| [WellKnown.lean](Papers/arxiv_1403_1720/WellKnown.lean) | Strict `bv`/`bv₀`/`bv_p` inclusions and Schauder bases; `bv(A)` BK-space and isometries to `bv` and `ℓ₁`; full 24-entry classical `α`/`β`/`γ`-dual table; `c₀* ≃ₗᵢ ℓ₁` and `c* ≃ₗᵢ ℓ₁`; `‖a‖_β = ‖a‖₁` on `ℓ_∞^β`; `matrixTransformCLM` continuity; Başar–Altay `A ∈ (X : Y_U) ↔ U A ∈ (X : Y)` and dual matrices; Wilansky Theorems 4.3.2 & 7.2.9 (`BetaDualSpace`, `betaDualHatCLM`, `betaDualHatEquivOfAK`); Lemma 2.12 and Başar–Altay `((ℓ₁)_T : Y)` characterization. |
| [FKSpaces.lean](Papers/arxiv_1403_1720/FKSpaces.lean) | Zeller's FK-domain theorem (`FKMatrixDomain`, `withSeminorms_zellerSeminorms`, `FKMatrixDomain.instIsFrechetSequenceSpace`, `isVonNBounded_fkMatrixDomain_iff`); Bennett's `ℓ₁ ⊆ X`, `A ∈ (ℓ₁ : X)`, `bv₀ ⊆ X`, `bv ⊆ X`, and `A ∈ (bv₀ : X)` characterizations; Snyder's co-null FK-spaces (`IsConullFKSpace`) and Bennett's co-null corollary (`bv ⊆ X`). |
| [WeightedMeanBV.lean](Papers/arxiv_1403_1720/WeightedMeanBV.lean) | Section 3.2 `bv(G)`: repaired Schauder basis `s⁽ᵏ⁾` (`bvGStepSeq`, `bvGSchauderBasis`), `α`-dual (`alphaWeightedMatrix`), `β`/`γ`-duals (`betaWeightedMatrix`), and `(bv(G) : Y)` / `(Y : bv(G))` matrix characterizations. |
| [RieszBV.lean](Papers/arxiv_1403_1720/RieszBV.lean) | Section 3.3 `bv(R)`: specialization of `WeightedMeanBV` to Riesz weights `q_k > 0` (`bvRStepSeq`, `bvRSchauderBasis`, `alphaRieszMatrix`, `betaRieszMatrix`, `rieszDualOpMatrix`, `(bv(R) : Y)`, `(Y : bv(R))`). |
| [CesaroBV.lean](Papers/arxiv_1403_1720/CesaroBV.lean) | Section 3.1 `bv(C)`: specialization of `RieszBV` to Cesàro weights `q_k = 1` (`bvCStepSeq`, `bvCSchauderBasis`, `alphaCesaroMatrix`, `betaCesaroMatrix`, `cesaroDualOpMatrix`, `(bv(C) : Y)`, `(Y : bv(C))`). |
| [ErrataCounterexamples.lean](Papers/arxiv_1403_1720/ErrataCounterexamples.lean) | Standing-hypothesis non-vacuity witnesses (`nonvacuity_bvCSeq`, `nonvacuity_bvGSeq`, `nonvacuity_bvRSeq`) and 15 counterexample theorems disproving literal un-amended statements in Sections 3.1–3.3 under standard Lean axioms. |
| [Formalization Notes](#formalization-notes) | Detailed log of Section 2 notational slips and Section 3.1–3.3 discrepancies, adjusted formulations, and Lean counterexample references. |

## Formalization Notes

This section records the discrepancies observed between the literal LaTeX statements in Murat Kirişci, *The sequence space `bv` and some applications* (`arXiv:1403.1720v1`, `main.tex`) and the exact mathematical statements proved in `Papers/arxiv_1403_1720/`. All adjusted formulations live in `WeightedMeanBV.lean`, `RieszBV.lean`, and `CesaroBV.lean`, and every literal discrepancy in Sections 3.1–3.3 is accompanied by a verified counterexample theorem (plus standing-hypothesis non-vacuity theorems `Papers.arxiv_1403_1720.nonvacuity_bvCSeq`, `Papers.arxiv_1403_1720.nonvacuity_bvGSeq`, and `Papers.arxiv_1403_1720.nonvacuity_bvRSeq`) in `ErrataCounterexamples.lean` under standard Lean axioms.

### Section 2 Minor Typographical and Hypothesis Notes

- **Theorem 2.7 (`main.tex:222–225`)**: The source prints `(e ∈ E)` instead of `(e ∈ X)` for the ambient FK-space `X` and shifts between `0`-based (`n = 0, 1, 2, ...` in Section 1) and `1`-based (`j = 1, 2, ...`) unit vector indices. `FKSpaces.lean` (`Papers.arxiv_1403_1720.memBvSeq_subset_range_seqCoordLM_iff`) formalizes the intended `0`-based characterization on `X` (`constOneSeq ∈ Set.range (seqCoordLM 𝕜 E)`).
- **Theorems 2.10 and 2.11 (Wilansky Theorems 4.3.2 and 7.2.9, `main.tex:241–252`)**: The source statements omit the standing hypothesis `φ ⊆ X` (`hφ : ∀ k, unitSeq k ∈ Set.range ι`), which is mathematically required in both theorems: in Theorem 2.10 (`Papers.arxiv_1403_1720.BetaDualSpace`, `Papers.arxiv_1403_1720.isBKSpace_betaDualSpace`, `Papers.arxiv_1403_1720.norm_betaDualSpace_eq_wilansky`) for `‖·‖_β` to be positive-definite (otherwise failing, e.g., on `{x ∈ c₀ : x₀ = 0}`), and in Theorem 2.11 (`Papers.arxiv_1403_1720.betaDualHatCLM`, `Papers.arxiv_1403_1720.betaDualHatCLM_injective`, `Papers.arxiv_1403_1720.betaDualHatEquivOfAK`) for injectivity of `widehat : X^β → X^*` (otherwise failing, e.g., on `X = span{e}`). `WellKnown.lean` includes `hφ` explicitly in both theorems.

### Section 3.1 (`bv(C)`)

1. **Cesàro difference matrix `Φ = Δ C₁` (`main.tex:299–304`)**:
   The source shifts `1`-based denominators into `0`-based formulas (`\phi_{nk} = -1 / ((n + 1) n)` for `0 ≤ k < n`, `1 / n` for `k = n`, and similarly in Eq. (3.2)), leaving denominators singular at `n = 0` or `k = 0`. In `0`-based indexing (`n, k ∈ ℕ`), the exact difference matrix `Φ = Δ C₁` (`Papers.arxiv_1403_1720.cesaroPhiMatrix`) has `Φ_{0, 0} = 1`, `Φ_{m+1, k} = -((m + 1)(m + 2))⁻¹` for `k < m + 1`, and `Φ_{m+1, m+1} = (m + 2)⁻¹`.

2. **Schauder basis `t⁽ᵏ⁾` (Theorem 3.1, `main.tex:307–320`)**:
   The displayed piecewise definition reverses the off-diagonal branches, setting `t_n^{(k)} = 1` for `n < k` and `0` for `n > k`. For `x = e⁽⁰⁾ ∈ bv(C)`, the coordinate-`0` partial sums of `∑_k (Φ x)_k t_0^{(k)}` converge to `0 ≠ 1`, and `Φ t⁽¹⁾ ≠ e⁽¹⁾`.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_1403_1720.refute_bvC_basis_literal`
   - **Formalization**: `t_n^{(k)} = 0` for `n < k`, `k + 1` for `n = k`, and `1` for `k < n` (`Papers.arxiv_1403_1720.bvCStepSeq`, `Papers.arxiv_1403_1720.hasSum_bvCSchauderBasis`).

3. **`α`-dual of `bv(C)` (Theorem 3.2, `main.tex:325–340`)**:
   The matrix `B = (b_{nk})` places `a_k` instead of `a_n` in the `k < n` branch, causing `e⁽⁰⁾ ∈ bv(C)^α` to have constant-`1` column `0`, which fails `∑_n |b_{n,0}| < ∞`.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_1403_1720.refute_bvC_alphaDual_literal`
   - **Formalization**: `b_{nk} = a_n` for `k < n` (`Papers.arxiv_1403_1720.alphaCesaroMatrix`, `Papers.arxiv_1403_1720.mem_alphaDual_bvC_iff_d1`, `Papers.arxiv_1403_1720.mem_alphaDual_bvC_iff`).

4. **`β`- and `γ`-duals of `bv(C)` (Theorems 3.3–3.4, `main.tex:342–369`)**:
   Two issues appear together: (i) the matrix `D = (d_{nk})` sets `d_{nk} = ∑_{j=k}^n a_j` for `k > n` (empty sum `0`) and `0` for `k < n`, so `a_k = (k + 1)⁻¹` satisfies both `d₂` and `d₃` while lying outside `bv(C)^γ` and `bv(C)^β`; (ii) even after repairing `D` (or swapping `k > n` to `k < n`), the set `d₃` uses the `(ℓ₁ : ℓ₁)` column `ℓ₁`-sum `sup_k ∑_n |d_{nk}| < ∞` instead of the `(ℓ₁ : ℓ_∞)` supremum `sup_{n, k} |d_{nk}| < ∞` from Lemma 2.12 (i), which fails for `a'_k = (-1)^k / (k + 1) ∈ bv(C)^β ⊆ bv(C)^γ`.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_1403_1720.refute_bvC_beta_gamma_dual_literal`
   - **Formalization**: `d_{nk} = (k + 1) a_k + ∑_{j=k+1}^n a_j` for `k ≤ n` (`Papers.arxiv_1403_1720.betaCesaroMatrix`), with `d₃` requiring `sup_{n, k} |d_{nk}| < ∞` (`Papers.arxiv_1403_1720.mem_betaDual_bvC_iff_d2_inter_d3`, `Papers.arxiv_1403_1720.mem_gammaDual_bvC_iff_d3`, `Papers.arxiv_1403_1720.mem_betaDual_bvC_iff`, `Papers.arxiv_1403_1720.mem_gammaDual_bvC_iff`).

5. **Matrix class `(bv(C) : Y)` (Theorem 3.5, Eq. (3.5), `main.tex:371–398`)**:
   The matrix `\tilde{a}_{nk}` uses the finite prefix sum `∑_{j=0}^{k-1} a_{nj} + (k + 1) a_{nk}` rather than `(k + 1) a_{nk} + ∑_{j=k+1}^∞ a_{nj}`. For `Y = c₀`, an explicit matrix `A` with every row in `bv(C)^β` and `E = \tilde{A} ∈ (ℓ₁ : c₀)` satisfies `A e = e ∉ c₀`.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_1403_1720.refute_bvC_mtrtrf1_literal`
   - **Formalization**: `Papers.arxiv_1403_1720.cesaroDualOpMatrix`, `Papers.arxiv_1403_1720.memMatrixClass_bvC_left_iff`.

6. **Matrix class `(Y : bv(C))` (Theorem 3.6, Eq. (3.6), `main.tex:401–415`)**:
   The theorem relates `B = (\tilde{b}_{nk})` and `F = (f_{nk})` via `f_{nk} = \tilde{b}_{nk}` (making `F = B` literally, whereas `F = Φ A` and `B = A` were intended), and `\tilde{b}_{nk}` shifts the denominator to `n, n + 1` with sum up to `n` instead of `Φ A`. For `Y = ℓ₁` and `B_{nk} = δ_{k,0}`, `B ∈ (ℓ₁ : bv(C))` yet `B ∉ (ℓ₁ : ℓ₁)`.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_1403_1720.refute_bvC_mtrtrf2_literal`
   - **Formalization**: `Papers.arxiv_1403_1720.memMatrixClass_right_bvC_iff`, `Papers.arxiv_1403_1720.memMatrixClass_right_bvC_iff_of_eq`.

### Section 3.2 (`bv(G)`)

1. **Matrix `Γ = Δ G(u, v)` (`main.tex:426, 430`)**:
   The condition `1 ≤ k < n` omits the `k = 0` subdiagonal entries `(u_n - u_{n-1}) v_0` for `n ≥ 1` (`0 ≤ k < n`, with row `0` given by `u_0 v_0` at `k = 0`). Formalized in `Papers.arxiv_1403_1720.gammaMatrix`.

2. **Schauder basis `s⁽ᵏ⁾` (Theorem 3.7, `main.tex:435–448`)**:
   The `1 < k < n` branch writes `(v_n)⁻¹ (u_k⁻¹ - u_{k-1}⁻¹)` instead of `(v_n)⁻¹ (u_n⁻¹ - u_{n-1}⁻¹)` for all `k < n` (also omitting `k = 0, 1`). For `u_n = 2⁻ⁿ`, `v_n = 1`, `Γ s⁽²⁾ ≠ e⁽²⁾` and the expansion of `bvGStepSeq u v 2 ∈ bv(G)` fails at coordinate `3`.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_1403_1720.refute_bvG_basis_literal`
   - **Formalization**: `Papers.arxiv_1403_1720.bvGStepSeq`, `Papers.arxiv_1403_1720.hasSum_bvGSchauderBasis`.

3. **`α`-dual of `bv(G)` (Theorem 3.8, `main.tex:450–463`)**:
   The matrix `H = (h_{nk})` places `k` instead of `n` in `v_k⁻¹ (u_k⁻¹ - u_{k-1}⁻¹) a_n` (`1 ≤ k < n`), and `d₅` writes a row-type supremum `sup_{N ∈ F} ∑_k |h_{nk}| < ∞`. For `u_n = 2⁻ⁿ`, `v_n = 1`, `a_n = 2⁻ⁿ`, every row and column sum of `H` is `≤ 2`, yet `a ∉ bv(G)^α`.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_1403_1720.refute_bvG_alphaDual_literal`
   - **Formalization**: `Papers.arxiv_1403_1720.alphaWeightedMatrix`, `Papers.arxiv_1403_1720.mem_alphaDual_bvG_iff`.

4. **`β`- and `γ`-duals of `bv(G)` (Corollary 3.9, `main.tex:466–475`)**:
   The corollary reverses the membership classes: `(a_n / (u_n v_n)) ∈ c` is written in `{bv(G)}^β` instead of `∈ ℓ_∞`, while `{v_k⁻¹ (u_k⁻¹ - u_{k-1}⁻¹) a_k}` is placed in `ℓ₁` instead of shifting to `v_{n+1}⁻¹ (u_{n+1}⁻¹ - u_n⁻¹) a_{n+1}` in `cs` (for `β`) and `bs` (for `γ`). Both literal conditions fail on explicit `u, v, a`.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_1403_1720.refute_bvG_beta_gamma_dual_literal`
   - **Formalization**: `Papers.arxiv_1403_1720.mem_betaDual_bvG_iff`, `Papers.arxiv_1403_1720.mem_gammaDual_bvG_iff`.

5. **Matrix class `(bv(G) : Y)` (Theorem 3.10, `main.tex:479–485`)**:
   Neither displayed relation linking `a_{nk}` and `b_{nj}` matches the Başar–Altay dual transformation `b_{nk} = a_{nk}/(u_k v_k) + ∑_{j=k+1}^∞ (a_{nj}/v_j)(u_j⁻¹ - u_{j-1}⁻¹)`. For `u_n = (n + 1)⁻¹`, `v_n = 1`, `A_{nk} = δ_{k,n+1}`, and `Y = c₀`, every row of `A` lies in `bv(G)^β` and the second literal formula gives `B = A ∈ (ℓ₁ : c₀)` while `A e = e ∉ c₀`.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_1403_1720.refute_bvG_matrix_from_literal`
   - **Formalization**: `Papers.arxiv_1403_1720.weightedMeanDualOpMatrix`, `Papers.arxiv_1403_1720.memMatrixClass_bvG_left_iff`.

6. **Matrix class `(Y : bv(G))` (Theorem 3.11, `main.tex:487–493`)**:
   The literal formula `t_{nk} = ∑_{j=0}^n (u_n - u_{n-1}) v_j a_{jk}` sums up to `n` and omits the diagonal term `u_n v_n a_{nk}`; the amended formula `T = Γ A` uses `t_{0,k} = u_0 v_0 a_{0,k}` at row `0` and `t_{n,k} = ∑_{j=0}^{n-1} (u_n - u_{n-1}) v_j a_{jk} + u_n v_n a_{nk}` for `n ≥ 1`. For `u ≡ 1, v ≡ 1, Y = ℓ₁, A_{nk} = δ_{k,0}`, the literal formula gives `T = 0 ∈ (ℓ₁ : ℓ₁)` yet `A ∉ (ℓ₁ : bv(G))`.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_1403_1720.refute_bvG_matrix_to_literal`
   - **Formalization**: `Papers.arxiv_1403_1720.memMatrixClass_right_bvG_iff`, `Papers.arxiv_1403_1720.memMatrixClass_right_bvG_iff_of_eq`.

### Section 3.3 (`bv(R)`)

1. **Matrix `Σ = Δ R^q` (`main.tex:501, 505`)**:
   The condition `1 ≤ k < n` omits `k = 0` (`0 ≤ k < n`, with row `0` given by `σ_{0,0} = 1`). Formalized in `Papers.arxiv_1403_1720.rieszSigmaMatrix`.

2. **Schauder basis `p⁽ᵏ⁾` (Theorem 3.12, `main.tex:510–523`)**:
   For `1 ≤ k < n`, the entry is printed as `(Q_k - Q_{k-1}) / q_n` instead of `(Q_n - Q_{n-1}) / q_n = 1` (and `1 ≤ k` omits `k = 0`). For `q_k = 2^k`, `Σ p⁽¹⁾ ≠ e⁽¹⁾` and the expansion fails at coordinate `2`.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_1403_1720.refute_bvR_basis_literal`
   - **Formalization**: `Papers.arxiv_1403_1720.bvRStepSeq`, `Papers.arxiv_1403_1720.hasSum_bvRSchauderBasis`.

3. **`α`-dual of `bv(R)` (Theorem 3.13, `main.tex:526–539`)**:
   The subdiagonal `1 ≤ k < n` entry puts `q_k` instead of `q_n` in the denominator (failing to cancel `Q_n - Q_{n-1} = q_n` to `a_n`), and `d₆` uses a row-type supremum `sup_{N ∈ F} ∑_k |m_{nk}| < ∞`. Both directions fail on explicit `q, a`.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_1403_1720.refute_bvR_alphaDual_literal`
   - **Formalization**: `Papers.arxiv_1403_1720.alphaRieszMatrix`, `Papers.arxiv_1403_1720.mem_alphaDual_bvR_iff`.

4. **`β`- and `γ`-duals of `bv(R)` (Corollary 3.14, `main.tex:542–550`)**:
   The corollary writes `{((Q_n - Q_{n-1}) / q_k) a_n} ∈ ℓ₁` (with free index `k`, and `ℓ₁` instead of `a ∈ cs` for `β` and `a ∈ bs` for `γ`) and `((Q_n / q_n) a_n) ∈ c` in `{bv(R)}^β` instead of `∈ ℓ_∞`. Both fail on explicit `q, a`.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_1403_1720.refute_bvR_beta_gamma_dual_literal`
   - **Formalization**: `Papers.arxiv_1403_1720.mem_betaDual_bvR_iff`, `Papers.arxiv_1403_1720.mem_gammaDual_bvR_iff`.

5. **Matrix class `(bv(R) : Y)` (Theorem 3.15, `main.tex:552–559`)**:
   The displayed relations replace `b_{nk} = (Q_k / q_k) a_{nk} + ∑_{j=k+1}^∞ a_{nj}` with `(1/Q_n - 1/Q_{n-1}) q_j b_{nj}` and `((Q_n - Q_{n-1})/q_k) a_{nk}`. For `q ≡ 1, Y = c₀, A_{nk} = δ_{k,n+1}`, every row of `A` lies in `bv(R)^β` and `B ∈ (ℓ₁ : c₀)` while `A e = e ∉ c₀`.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_1403_1720.refute_bvR_matrix_from_literal`
   - **Formalization**: `Papers.arxiv_1403_1720.rieszDualOpMatrix`, `Papers.arxiv_1403_1720.memMatrixClass_bvR_left_iff`.

6. **Matrix class `(Y : bv(R))` (Theorem 3.16, `main.tex:561–566`)**:
   The sum `∑_{k=0}^n (1/Q_n - 1/Q_{n-1}) q_j a_{jk}` sums over dummy `k` instead of `j` and omits the diagonal `(q_n / Q_n) a_{nk}` term (`∑_{j=0}^{n-1}` + diagonal `(q_n/Q_n) a_{nk}` gives `Σ A`). For `q ≡ 1, Y = ℓ₁, A_{nk} = δ_{k,0}`, `A ∈ (ℓ₁ : bv(R))` while `W_{m+1, 0} = -(m + 1)⁻¹` puts `W e⁽⁰⁾ ∉ ℓ₁`.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_1403_1720.refute_bvR_matrix_to_literal`
   - **Formalization**: `Papers.arxiv_1403_1720.memMatrixClass_right_bvR_iff`, `Papers.arxiv_1403_1720.memMatrixClass_right_bvR_iff_of_eq`.
