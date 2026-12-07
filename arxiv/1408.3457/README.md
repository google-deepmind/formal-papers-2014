# New Result and Some Open Problems on the Primitive Degree of Nonnegative Tensors (`arXiv:1408.3457v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Pingzhi Yuan, Zilong He, and Lihua You, *New result and some open problems on the primitive degree of nonnegative tensors* (`arXiv:1408.3457v1`, `New_result_and_som_open_problems_on_the_primitive_degree__of_Tensors.tex`).

## Formalization Notes

All definitions, propositions, and theorems in Sections 1–3 (including the main exponent-set theorem `E(m, n) = {1, ..., (n - 1)^2 + 1}` for `m ≥ 3`, `n ≥ 2`) and Propositions 4.4, 4.7, 4.9, 4.10, 4.14, and Example 4.15 in Section 4 hold as stated in `arXiv:1408.3457v1`.

Below we record two closely related `n = 2` boundary discrepancies in Section 4 (`New_result_and_som_open_problems_on_the_primitive_degree__of_Tensors.tex`, `arXiv:1408.3457v1`), where `r(m, n)` and `R_j(m, n)` are defined under the standing hypothesis `m ≥ 2, n ≥ 2` (line 849), together with their `n ≥ 3` statements and counterexamples at `n = 2`.

### 1. Proposition 4.6 (lines 862–938 of `arXiv:1408.3457v1`) at `n = 2`

- **Compiled source statement**: Under the standing assumption `m ≥ 2, n ≥ 2` of line 849, Proposition 4.6 states
  \[
    r(2, n) = n^2 - 4n + 6,
  \]
  where `r(2, n)` is the maximum of `\gamma_j(A)` over all `n × n` nonnegative non-primitive matrices `A` admitting some `j` for which `A` is `j`-primitive.
- **Discrepancy at `n = 2`**: At `n = 2`, every `2 × 2` nonnegative non-primitive matrix `A` that is `j`-primitive satisfies `\gamma_j(A) = 1`, so `r(2, 2) = 1`, whereas `n^2 - 4n + 6 = 2^2 - 8 + 6 = 2`. In the proof of Proposition 4.6:
  1. For the upper bound (lines 885–888), when the maximal strongly connected component `V_1` containing `j` has `|V_1| = 1` (`|V_1| ≤ n - 1 = 1` at `n = 2`), `V_1 = {j}` carries a loop so any vertex reaching `j` already reaches `j` in `1` step; substituting the `(|V_1| - 1)^2 + 1` bound into `|V_1|^2 - 3|V_1| + n + 2` and evaluating at `|V_1| = n - 1` adds an extra `+1` when `|V_1| = 1`.
  2. For the lower bound (lines 890–936), the `n × n` block matrix `M_2` is built from the `(n - 1) × (n - 1)` Wielandt cycle-plus-chord matrix, which requires `n - 1 ≥ 2` (i.e. `n ≥ 3`).
- **Lean counterexample & sharp amended theorems** (`Papers/arxiv_1408_3457/MatrixNonPrimitiveBound.lean`, `Papers/arxiv_1408_3457/TensorNonPrimitiveBounds.lean`):
  - Counterexample at `n = 2` (satisfying `m = 2 ≥ 2` and `n = 2 ≥ 2`): `Papers.arxiv_1408_3457.maxNonPrimDegree_eq_one_of_dim_two` (`maxNonPrimDegree m 2 = 1` for all `2 ≤ m`) and `Papers.arxiv_1408_3457.maxNonPrimDegree_two_two_ne_formula` (`maxNonPrimDegree 2 2 = 1 ∧ (maxNonPrimDegree 2 2 : ℤ) ≠ 2 ^ 2 - 4 * 2 + 6`).
  - Sharp amended statements for all `3 ≤ n`: `Papers.arxiv_1408_3457.maxNonPrimMatrixExponent_eq`, `Papers.arxiv_1408_3457.maxNonPrimDegree_two` (`maxNonPrimDegree 2 n = (n - 2) ^ 2 + 2`), and `Papers.arxiv_1408_3457.maxNonPrimDegree_two_int` (`(maxNonPrimDegree 2 n : ℤ) = (n : ℤ) ^ 2 - 4 * (n : ℤ) + 6`).

### 2. Proposition 4.8 (lines 950–1006 of `arXiv:1408.3457v1`) at `n = 2`

- **Compiled source statement**: Under the standing assumption `m ≥ 2, n ≥ 2` of line 849, Proposition 4.8 states that if `m ≥ \lfloor (n - 1)/2 \rfloor + 1`, then
  \[
    \binom{n - 1}{\lfloor (n - 1)/2 \rfloor} + 1 \le r(m, n) \le 2^n - 1.
  \]
- **Discrepancy at `n = 2`**: At `n = 2`, `\lfloor (2 - 1)/2 \rfloor + 1 = 1` holds for every `m ≥ 2`, and `\binom{2 - 1}{\lfloor (2 - 1)/2 \rfloor} + 1 = \binom{1}{0} + 1 = 2`, whereas `r(m, 2) = 1` for every `m ≥ 2` (in the proof's subset-chain construction on `[n] \setminus \{1\}`, `\lfloor (2 - 1)/2 \rfloor = 0` produces the empty subset `S_1 = \emptyset`, which cannot index a nonempty multi-index set `\{i_2, \ldots, i_m\} = S_1`). Note also that for `n ∈ \{3, 4\}`, `\lfloor (n - 1)/2 \rfloor = 1` produces singleton subsets `S_j`, so the condition `\{i_2, \ldots, i_m\} = S_j` specifies constant tails `i_2 = \cdots = i_m` and populates off-zero columns of `M(\mathbb{A})`; for `n ∈ \{3, 4\}` the lower bound `\binom{2}{1} + 1 = 3 ≤ 3 = r(2, 3) ≤ r(m, 3)` and `\binom{3}{1} + 1 = 4 < 6 = r(2, 4) ≤ r(m, 4)` holds directly via Proposition 4.6 and Proposition 4.10(i), while for `n ≥ 5` (`\lfloor (n - 1)/2 \rfloor ≥ 2`) the subset-chain hypermatrix has zero off-zero majorization columns and `0`-primitive degree `\binom{n - 1}{\lfloor (n - 1)/2 \rfloor} + 1` verbatim.
- **Lean counterexample & sharp amended theorems** (`Papers/arxiv_1408_3457/TensorNonPrimitiveBounds.lean`, `Papers/arxiv_1408_3457/SubsetChainBound.lean`):
  - Counterexample at `n = 2` (satisfying `m ≥ 2`, `n = 2 ≥ 2`, and `m ≥ \lfloor (2 - 1)/2 \rfloor + 1 = 1`): `Papers.arxiv_1408_3457.not_choose_add_one_le_maxNonPrimDegree_dim_two` (`¬ (Nat.choose (2 - 1) ((2 - 1) / 2) + 1 ≤ maxNonPrimDegree m 2)`).
  - Universal upper bound for all `2 ≤ m` and `2 ≤ n`: `Papers.arxiv_1408_3457.maxNonPrimDegree_le_two_pow_sub_one` (`maxNonPrimDegree m n ≤ 2 ^ n - 1`).
  - Sharp repaired two-sided bound for all `3 ≤ n` and `(n - 1) / 2 + 1 ≤ m`: `Papers.arxiv_1408_3457.choose_add_one_le_maxNonPrimDegree_and_le` (`Nat.choose (n - 1) ((n - 1) / 2) + 1 ≤ maxNonPrimDegree m n ∧ maxNonPrimDegree m n ≤ 2 ^ n - 1`).

### 3. Open Conjecture 4.5 (lines 832–836 of `arXiv:1408.3457v1`)

Conjecture 4.5 is proposed by the authors in Section 4 ("Some open problems for further research") as an open question asking whether a nonnegative order-`m` dimension-`n` tensor is primitive if and only if it is irreducible and `j`-primitive for some `j ∈ [n]`. Because the paper states Conjecture 4.5 as an open problem rather than a claimed theorem, we formalize the conjecture as the predicate `Papers.arxiv_1408_3457.IrreduciblePrimitiveAtEquiv m n` in `Papers/arxiv_1408_3457/IrreducibilityAndConjecture.lean`, prove the forward implication unconditionally (`Papers.arxiv_1408_3457.isIrreducible_and_exists_isIndexPrimitive_of_isPrimitive_fin`) as well as the `m = 2` (`Papers.arxiv_1408_3457.irreduciblePrimitiveAtEquiv_two`) and `n = 2` (`Papers.arxiv_1408_3457.irreduciblePrimitiveAtEquiv_dim_two`) cases, and record an explicit `(m, n) = (3, 3)` counterexample (`Papers.arxiv_1408_3457.not_irreduciblePrimitiveAtEquiv_three_three`) showing that the converse fails for `m ≥ 3, n ≥ 3`.

## Source & Attribution

- **Title**: *New result and some open problems on the primitive degree of nonnegative tensors*
- **Author(s)**: Pingzhi Yuan, Zilong He, Lihua You
- **Copyright**: Copyright © 2014 Pingzhi Yuan, Zilong He, Lihua You (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1408.3457 (`arXiv:1408.3457v1`); arXiv math.CO (2014-08-14)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Coverage**: All formalizable definitions, propositions, theorems, remarks, and examples across Sections 1–4 of `arXiv:1408.3457v1` are formalized on canonical hypermatrix, matrix, digraph, and arrow-walk carriers (`Hypermatrix m (Fin n) ℝ`, `Matrix (Fin n) (Fin n) ℝ`, `Digraph (Fin n)`, and `TauCeti.ArrowWalk`), strictly inside `namespace Papers.arxiv_1408_3457`:
  - Section 1: Chang–Pearson–Zhang homogeneous map and primitivity, Shao's general tensor product and associativity, Pearson's essential positivity and majorization matrix, zero-nonzero pattern invariance, the sharp Yuan–He–You upper bound `γ(𝔸) ≤ (n - 1)^2 + 1` resolving Shao's polynomial-bound conjecture via `(X - 1)^2 + 1`, and exponent-set inclusions `E(m, n) ⊆ [1, (n - 1)^2 + 1]` and `E(2, n) = E_n`.
  - Section 2: Columnwise `j`-primitivity (`IsIndexPrimitive`) and `γ(𝔸) = max_j γ_j(𝔸)`, reachability support recurrences `reachSet`, reversed digraph walk characterizations via `Matrix.supportDigraph.reverse` and `TauCeti.ArrowWalk`, majorization-matrix primitivity inheritance, Wielandt's extremal matrix `Matrix.wielandtMatrix n` and base tensor `baseTensor` (`𝔸_0`), `γ_{n-1}(𝔸_0) = n^2 - 3n + 3`, pairwise distinctness of `S_1(𝔸_0, n - 1), ..., S_{n^2 - 3n + 2}(𝔸_0, n - 1)`, and modular cyclic-interval and column-shift formulas.
  - Section 3: The Yuan–He–You parametric tensor family `familyTensor` (`𝔸_k` for `1 ≤ k ≤ n^2 - 3n + 2`), reachability-support agreement `S_t(𝔸_k, j) = S_t(𝔸_0, j)` for `1 ≤ t ≤ k`, exact columnwise and global degrees `γ_j(𝔸_k) = k + n - j` and `γ(𝔸_k) = k + n`, explicit small-exponent primitive matrices `smallExpMatrix` (`A_t` for `1 ≤ t ≤ n`), and the main gap-free exponent-set theorem `E(m, n) = {1, ..., (n - 1)^2 + 1}` for all `m ≥ 3` and `n ≥ 2`.
  - Section 4: Permutation similarity `IsPermSimilar` and extremal non-uniqueness `𝔸_{n^2-3n+2} ≇ 𝔸_0` at degree `(n - 1)^2 + 1` (`m ≥ 3`, `n ≥ 3`), the consecutive columnwise spectrum `{γ_1(𝔸_k), ..., γ_n(𝔸_k)} = [k + 1, k + n]`, Chang–Pearson–Zhang irreducibility, the matrix primitivity criterion `A.IsPrimitive ↔ A.IsIrreducible ∧ ∃ j, A.IsIndexPrimitive j`, Conjecture 4.5 (`IrreduciblePrimitiveAtEquiv m n`, its positive `m = 2` and `n = 2` cases, and an explicit `(3, 3)` counterexample `irreducibleNotPrimWitness`), the non-primitive `j`-primitive degree sets `nonPrimDegreeAtSet` (`R_j(m, n)`) and extremal invariant `maxNonPrimDegree` (`r(m, n)`), order lifting and monotonicity in `m`, `r(2, n) = (n - 2)^2 + 2 = n^2 - 4n + 6` (`n ≥ 3`), the middle-binomial subset-chain bounds `\binom{n - 1}{\lfloor (n - 1)/2 \rfloor} + 1 ≤ r(m, n) ≤ 2^n - 1` (`n ≥ 3`, `m ≥ \lfloor (n - 1)/2 \rfloor + 1`), Shao's strong primitivity `IsStronglyPrimitive` / `strongPrimitiveDegree` (`η(𝔸)`), tail positivity `exists_pos_cons_of_isStronglyPrimitive_fin`, and the `3 × 3 × 3` Example 4.15 tensor with `η(𝔸) = 4`. (Open Questions 4.1, 4.2, 4.11, 4.12, and 4.16 are open research prompts rather than theorem claims; their motivating equations and invariants `IsPermSimilar`, `image_indexPrimitiveDegree_familyTensor`, `nonPrimDegreeAtSet`, `maxNonPrimDegree`, and `Hypermatrix.strongPrimitiveDegree` are formalized.)
- **Statement discrepancies**: Two `n = 2` boundary discrepancies in Section 4 (Propositions 4.6 and 4.8) are documented with `n = 2` counterexamples (`r(m, 2) = 1`) and `n ≥ 3` theorems in `## Formalization Notes`.

## Module Structure

- Paper umbrella: [`Papers/arxiv_1408_3457.lean`](Papers/arxiv_1408_3457/) (`Papers.arxiv_1408_3457`).
- Upstream reusable hypermatrix theory (`PaperLib/LinearAlgebra/NonnegativeTensor/`):
  - Prior modules reused: `Basic`, `Primitivity`, `Digraph`, `Reachability`, `WielandtMatrix`, `DegreeBound`, `ZEigenvalue`.
  - Added general leaf modules: [`OrderLifting.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/NonnegativeTensor/OrderLifting.lean) (`Hypermatrix.liftOrder`, majorization transfer, `2^|V| - 1` bound, irreducibility, `Matrix.IsIndexPrimitive`) and [`StrongPrimitivity.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/NonnegativeTensor/StrongPrimitivity.lean) (`Hypermatrix.IsStronglyPrimitive`, `Hypermatrix.strongPrimitiveDegree`, tail positivity).

| Module | Source section (`arXiv:1408.3457v1`) | Key Lean declarations (`Papers.arxiv_1408_3457.*`) |
|:--- |:--- |:--- |
| [`ModularIntervalsAndSmallExp.lean`](Papers/arxiv_1408_3457/ModularIntervalsAndSmallExp.lean) | Sections 1–3 (`E(m, n)`, `\|a\|_n`, Remarks 2.4 & 2.13, `A_t`) | `exponentSet`, `matrixExponentSet`, `exponentSet_two_eq_matrixExponentSet`, `resIdx`, `primitiveDegree_eq_sup_resIdx`, `cyclicInterval`, `cyclicInterval_arc_subset_of_mem`, `image_shiftSucc_cyclicInterval`, `smallExpMatrix`, `primitiveIndex_smallExpMatrix`, `mem_exponentSet_of_le_dim` |
| [`ShaoPowersAndDigraph.lean`](Papers/arxiv_1408_3457/ShaoPowersAndDigraph.lean) | Sections 1–2 (Definitions 1.1–1.7, Propositions 1.4–1.8, Conjecture 1.9, Theorem 1.10, Definitions 2.1 & 2.5, Propositions 2.2–2.9) | `generalMulTensor_castOrder_cons_fin`, `essentiallyPositive_fin_iff_majorization_and_basis`, `isPrimitive_fin_iff_changMap_and_isLeast`, `isPrimitive_fin_iff_essentiallyPositive_pow`, `primitiveDegree_le_wielandt_fin`, `exists_polynomial_bound_primitiveDegree`, `reachSet_fin_properties`, `matrix_reachSet_fin_eq_setOf_arrowWalk`, `primitiveDegree_fin_eq_majorizationMatrix` |
| [`BaseTensor.lean`](Papers/arxiv_1408_3457/BaseTensor.lean) | Section 2 (`M_1`, `𝔸_0`, Propositions 2.10–2.12) | `baseTensor`, `isPrimitive_baseTensor`, `primitiveDegree_baseTensor`, `primitiveIndex_wielandtMatrix_eq`, `isIndexPrimitive_baseTensor_pred`, `indexPrimitiveDegree_baseTensor_pred`, `reachSet_baseTensor_pred`, `card_reachSet_baseTensor_pred`, `reachSet_baseTensor_shift`, `injOn_reachSet_baseTensor_pred`, `reachSet_baseTensor_max_eq_erase` |
| [`ParametricFamily.lean`](Papers/arxiv_1408_3457/ParametricFamily.lean) | Section 3 (`𝔸_k`, Propositions 3.1–3.2, Theorem 3.3) | `familyTensor`, `isPrimitive_familyTensor`, `not_isMajorizationSupported_familyTensor`, `reachSet_familyTensor_pred`, `reachSet_familyTensor_of_le`, `indexPrimitiveDegree_familyTensor`, `primitiveDegree_familyTensor` |
| [`ExponentSet.lean`](Papers/arxiv_1408_3457/ExponentSet.lean) | Section 3 (Theorem 3.4) & Section 4 (Equation (4.1), `𝔸_{n^2-3n+2} ≇ 𝔸_0`) | `mem_exponentSet_of_gt_dim`, `exponentSet_eq_Icc`, `exponentSet_three_four`, `IsPermSimilar`, `extremal_familyTensor_ne_permSimilar_baseTensor`, `image_indexPrimitiveDegree_familyTensor` |
| [`IrreducibilityAndConjecture.lean`](Papers/arxiv_1408_3457/IrreducibilityAndConjecture.lean) | Section 4 (Definition 4.3, Proposition 4.4, Conjecture 4.5) | `isReducible_fin_iff`, `isIrreducible_fin_forall_iff`, `matrix_isPrimitive_fin_iff_isIrreducible_and_exists_isIndexPrimitive`, `IrreduciblePrimitiveAtEquiv`, `irreduciblePrimitiveAtEquiv_two`, `irreduciblePrimitiveAtEquiv_dim_two`, `irreducibleNotPrimWitness`, `not_irreduciblePrimitiveAtEquiv_three_three` |
| [`MatrixNonPrimitiveBound.lean`](Papers/arxiv_1408_3457/MatrixNonPrimitiveBound.lean) | Section 4 (`R_j(2, n)`, `r(2, n)`, Proposition 4.6 matrix part) | `nonPrimMatrixExponentAtSet`, `nonPrimMatrixExponentSet`, `maxNonPrimMatrixExponent`, `isGreatest_nonPrimMatrixExponentSet`, `extremalNonPrimMatrix`, `nonPrim_matrix_indexPrimitiveDegree_le`, `maxNonPrimMatrixExponent_eq` |
| [`TensorNonPrimitiveBounds.lean`](Papers/arxiv_1408_3457/TensorNonPrimitiveBounds.lean) | Section 4 (Propositions 4.6–4.7, Proposition 4.8 upper bound, Propositions 4.9–4.10) | `indexPrimitiveDegree_bounds_of_isPrimitive`, `exists_ne_majorizationMatrix_pos_fin`, `nonPrimDegreeAtSet`, `maxNonPrimDegree`, `maxNonPrimDegree_le_two_pow_sub_one`, `liftOrder_fin_isIndexPrimitive_and_degree`, `nonPrimDegreeAtSet_mono`, `maxNonPrimDegree_mono`, `maxNonPrimDegree_eq_one_of_dim_two`, `maxNonPrimDegree_two`, `maxNonPrimDegree_two_two_ne_formula` |
| [`SubsetChainBound.lean`](Papers/arxiv_1408_3457/SubsetChainBound.lean) | Section 4 (Proposition 4.8 lower bound & `n = 2` boundary witness) | `subsetChainTensor`, `isNonneg_subsetChainTensor`, `not_isPrimitive_subsetChainTensor`, `indexPrimitiveDegree_subsetChainTensor`, `choose_add_one_le_maxNonPrimDegree_and_le`, `not_choose_add_one_le_maxNonPrimDegree_dim_two` |
| [`StrongPrimitivity.lean`](Papers/arxiv_1408_3457/StrongPrimitivity.lean) | Section 4 (Definition 4.13, Proposition 4.14, Equation (4.2), Example 4.15) | `isStronglyPrimitive_fin_iff_and_isLeast`, `isPrimitive_and_le_of_isStronglyPrimitive_fin`, `isStronglyPrimitive_ofMatrix_fin_iff_and_eq`, `exists_isPrimitive_not_isStronglyPrimitive_fin`, `exists_pos_cons_of_isStronglyPrimitive_fin`, `exampleFourFifteenTensor`, `shaoPow_exampleFourFifteenTensor_two_pos_iff`, `shaoPow_exampleFourFifteenTensor_three_pos_iff`, `strongPrimitiveDegree_exampleFourFifteenTensor` |

## Verification Commands

```bash
lake build --no-ansi -q PaperLib.LinearAlgebra.NonnegativeTensor.OrderLifting PaperLib.LinearAlgebra.NonnegativeTensor.StrongPrimitivity Papers.arxiv_1408_3457
lake exe runLinter --no-build PaperLib.LinearAlgebra.NonnegativeTensor.OrderLifting PaperLib.LinearAlgebra.NonnegativeTensor.StrongPrimitivity Papers.arxiv_1408_3457
lake exe module-system PaperLib.LinearAlgebra.NonnegativeTensor.OrderLifting PaperLib.LinearAlgebra.NonnegativeTensor.StrongPrimitivity Papers.arxiv_1408_3457
lake exe axioms --module PaperLib.LinearAlgebra.NonnegativeTensor.OrderLifting
lake exe axioms --module PaperLib.LinearAlgebra.NonnegativeTensor.StrongPrimitivity
lake exe axioms --module Papers.arxiv_1408_3457
```
