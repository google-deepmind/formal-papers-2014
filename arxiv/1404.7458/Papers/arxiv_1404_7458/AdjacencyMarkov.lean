module
/- Source paper attribution (adapted work):
  Adapted (AI-generated Lean 4 formalization) from: Clemens Heuberger, Daniel Krenn, Sara Kropf,
  "Automata in SageMath---Combinatorics meets Theoretical Computer Science", arXiv:1404.7458v4,
  https://arxiv.org/abs/1404.7458v4, DOI: https://doi.org/10.46298/dmtcs.1352. Original paper
  copyright (c) 2016 the authors, licensed under CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
  mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
  original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_1404_7458.ThreeHalfNAF

/-!
# Bivariate Adjacency Matrices and Markov Chain Stationary Density

This module formalizes Section 4.6 (`Also Possible: Adjacency Matrices`) of Heuberger, Krenn,
and Kropf (`arXiv:1404.7458v4`):

* `bivariateTransitionMatrix` and `section46AdjacencyMatrix`: the polynomial transition matrix
  `W.adjacency_matrix(entry=am_entry)` assigning `(1 / 2) * y ^ (sum word_out)` to each binary
  transition, and its identity with the displayed `9 × 9` matrix `A` (`@sageinline34`).
* `bivariate_pgf_matrix_pow`: general Flajolet–Sedgewick matrix power formula for the uniform
  probability generating polynomial of output digit sums over `{0, 1}^k`.
* `probTransitionMatrix`, `probTransitionMatrix_doublyStochastic`, and
  `probTransitionMatrix_pow_six`: the doubly stochastic Markov matrix `P = A(1)` and its exact
  6-step contraction `P ^ 6 = (1 / 64) • 1 + (7 / 64) • Ones`.
* `stationaryVec_unique_left_eigenvector` and `derivative_section46AdjacencyMatrix_density`:
  uniqueness of the normalized stationary vector `v = (1 / 9, ..., 1 / 9)` (`@sageinline35`),
  derivative expected-output vector `(0, 1, 1, 0, 1, 0, 1 / 2, 1, 1 / 2)` (`@sageinline36`), and
  stationary density `v ⬝ᵥ expectedOutputVec = 5 / 9` (`@sageinline37`–`@sageinline38`).
-/

@[expose] public section

namespace Papers.arxiv_1404_7458

open scoped BigOperators Matrix

/-! ### Uniform summation over `Fin k → BitDigit` -/

/-- Evaluates a sum over the unique length-`0` binary word `Fin.elim0`. -/
theorem sum_fin_zero_bitDigit {M : Type*} [AddCommMonoid M] (Φ : List BitDigit → M) :
    ∑ f : Fin 0 → BitDigit, Φ (List.ofFn f) = Φ [] := by
  rw [Fintype.sum_subsingleton _ Fin.elim0]
  rfl

/-- Splits a sum over binary words of length `k + 1` according to the leading digit `0` or `1`. -/
theorem sum_fin_succ_bitDigit {M : Type*} [AddCommMonoid M] (k : ℕ) (Φ : List BitDigit → M) :
    ∑ f : Fin (k + 1) → BitDigit, Φ (List.ofFn f) =
      (∑ g : Fin k → BitDigit, Φ (.zero :: List.ofFn g)) +
        (∑ g : Fin k → BitDigit, Φ (.one :: List.ofFn g)) := by
  have hbij : ∑ f : Fin (k + 1) → BitDigit, Φ (List.ofFn f) =
      ∑ bg ∈ (Finset.univ : Finset (BitDigit × (Fin k → BitDigit))),
        Φ (bg.1 :: List.ofFn bg.2) := by
    refine Finset.sum_bij (fun f _ => (f 0, fun i => f i.succ)) ?_ ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro f₁ _ f₂ _ heq
      have h0 : f₁ 0 = f₂ 0 := congrArg Prod.fst heq
      have htail : (fun i : Fin k => f₁ i.succ) = (fun i : Fin k => f₂ i.succ) :=
        congrArg Prod.snd heq
      funext i
      exact Fin.cases h0 (fun j => congrFun htail j) i
    · rintro ⟨b, g⟩ _
      refine ⟨@Fin.cons k (fun _ => BitDigit) b g, Finset.mem_univ _, ?_⟩
      ext
      · exact @Fin.cons_zero k (fun _ => BitDigit) b g
      · exact @Fin.cons_succ k (fun _ => BitDigit) b g _
    · intro f _
      rw [List.ofFn_succ]
  rw [hbij, Fintype.sum_prod_type]
  have huniv : (Finset.univ : Finset BitDigit) = {.zero, .one} := rfl
  rw [huniv, Finset.sum_pair (by decide)]

theorem sum_const_fin_bitDigit (k : ℕ) (c : ℚ) :
    ∑ _ : Fin k → BitDigit, c = (2 : ℚ) ^ k * c := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, BitDigit.card]
  simp [nsmul_eq_mul]

/-! ### Bivariate Adjacency Matrix `A(y)` and PGF Matrix Power Formula -/

/-- Total output digit sum produced by a binary subsequential transducer starting from state `q`
on input word `w`. -/
def transducerOutSumFrom {σ : Type*} (T : SubseqTransducer BitDigit BitDigit σ) (q : σ)
    (w : List BitDigit) : ℕ :=
  ((T.transduceFrom q w).map BitDigit.valNat).sum

theorem transducerOutSumFrom_def {σ : Type*} (T : SubseqTransducer BitDigit BitDigit σ) (q : σ)
    (w : List BitDigit) :
    transducerOutSumFrom T q w = ((T.transduceFrom q w).map BitDigit.valNat).sum := rfl

@[simp]
theorem transducerOutSumFrom_nil {σ : Type*} (T : SubseqTransducer BitDigit BitDigit σ) (q : σ) :
    transducerOutSumFrom T q [] = ((T.finalOut q).map BitDigit.valNat).sum := rfl

@[simp]
theorem transducerOutSumFrom_cons {σ : Type*} (T : SubseqTransducer BitDigit BitDigit σ) (q : σ)
    (b : BitDigit) (ws : List BitDigit) :
    transducerOutSumFrom T q (b :: ws) =
      ((T.step q b).2.map BitDigit.valNat).sum + transducerOutSumFrom T (T.step q b).1 ws := by
  unfold transducerOutSumFrom
  rw [SubseqTransducer.transduceFrom_cons, List.map_append, List.sum_append]

/-- Bivariate transition matrix `W.adjacency_matrix(entry=am_entry)` over `ℚ[X]` (Section 4.6,
lines 1602–1608), assigning `(1 / 2) * X ^ (sum word_out)` to each binary transition `p → q`. -/
noncomputable def bivariateTransitionMatrix {σ : Type*} [DecidableEq σ]
    (T : SubseqTransducer BitDigit BitDigit σ) : Matrix σ σ (Polynomial ℚ) :=
  fun p q =>
    (if (T.step p .zero).1 = q then
      Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ ((T.step p .zero).2.map BitDigit.valNat).sum
     else 0) +
    (if (T.step p .one).1 = q then
      Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ ((T.step p .one).2.map BitDigit.valNat).sum
     else 0)

/-- Explicit `9 × 9` bivariate adjacency matrix `A(y)` displayed in Section 4.6 (`@sageinline34`,
with indeterminate `y = Polynomial.X`). -/
noncomputable def section46AdjacencyMatrix : Matrix (Fin 9) (Fin 9) (Polynomial ℚ) :=
  let h : Polynomial ℚ := Polynomial.C (1 / 2 : ℚ)
  let y : Polynomial ℚ := Polynomial.X
  ![![0, h, 0, 0, 0, 0, 0, 0, h],
    ![h * y, 0, 0, 0, 0, 0, h * y, 0, 0],
    ![0, 0, h, 0, 0, h * y ^ 2, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, h, h, 0],
    ![0, 0, 0, 0, h, h * y ^ 2, 0, 0, 0],
    ![h, 0, 0, h, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, h, 0, 0, h * y, 0],
    ![0, 0, 0, h * y, 0, 0, 0, 0, h * y],
    ![0, h * y, h, 0, 0, 0, 0, 0, 0]]

/-- Transition target and output-sum specification for `simplifiedWeightThreeHalfNAF`. -/
def simplifiedStepRow (i : Fin 9) : (Fin 9 × ℕ) × (Fin 9 × ℕ) :=
  match i.val with
  | 0 => ((8, 0), (1, 0))
  | 1 => ((0, 1), (6, 1))
  | 2 => ((2, 0), (5, 2))
  | 3 => ((7, 0), (6, 0))
  | 4 => ((5, 2), (4, 0))
  | 5 => ((0, 0), (3, 0))
  | 6 => ((7, 1), (4, 0))
  | 7 => ((8, 1), (3, 1))
  | _ => ((2, 0), (1, 1))

/-- Final output digit sum of each state of `simplifiedWeightThreeHalfNAF`. -/
def simplifiedFinalSum (i : Fin 9) : ℕ :=
  match i.val with
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 1
  | 4 => 2
  | 5 => 0
  | 6 => 2
  | 7 => 1
  | _ => 0

theorem simplifiedStepRow_spec (i : Fin 9) :
    (simplifiedWeightThreeHalfNAF.step i .zero).1 = (simplifiedStepRow i).1.1 ∧
    ((simplifiedWeightThreeHalfNAF.step i .zero).2.map BitDigit.valNat).sum =
      (simplifiedStepRow i).1.2 ∧
    (simplifiedWeightThreeHalfNAF.step i .one).1 = (simplifiedStepRow i).2.1 ∧
    ((simplifiedWeightThreeHalfNAF.step i .one).2.map BitDigit.valNat).sum =
      (simplifiedStepRow i).2.2 ∧
    ((simplifiedWeightThreeHalfNAF.finalOut i).map BitDigit.valNat).sum =
      simplifiedFinalSum i := by
  revert i
  decide

/-- **Section 4.6 Adjacency Matrix Identity (`@sageinline34`)**: the bivariate transition matrix
of `simplifiedWeightThreeHalfNAF` equals the explicit `9 × 9` matrix `section46AdjacencyMatrix`. -/
theorem bivariateTransitionMatrix_simplifiedWeight_eq :
    bivariateTransitionMatrix simplifiedWeightThreeHalfNAF = section46AdjacencyMatrix := by
  funext i j
  have hrow := simplifiedStepRow_spec i
  unfold bivariateTransitionMatrix
  rw [hrow.1, hrow.2.1, hrow.2.2.1, hrow.2.2.2.1]
  fin_cases i
  all_goals fin_cases j
  all_goals simp [simplifiedStepRow, section46AdjacencyMatrix]

/-- **Bivariate Moment-Generating Matrix Power Formula** (Sections 4.6–4.7, Flajolet–Sedgewick):
for any finite binary subsequential transducer `T`, state `p`, and input length `k`, the `p`-th
entry of `(bivariateTransitionMatrix T ^ k) *ᵥ (fun r => X ^ sum(finalOut r))` equals the
uniform probability generating polynomial of `transducerOutSumFrom T p` over `{0, 1}^k`. -/
theorem bivariate_pgf_matrix_pow {σ : Type*} [Fintype σ] [DecidableEq σ]
    (T : SubseqTransducer BitDigit BitDigit σ) (k : ℕ) (p : σ) :
    ((bivariateTransitionMatrix T ^ k) *ᵥ
        (fun r => Polynomial.X ^ ((T.finalOut r).map BitDigit.valNat).sum)) p =
      Polynomial.C ((1 / 2 : ℚ) ^ k) *
        ∑ f : Fin k → BitDigit, Polynomial.X ^ transducerOutSumFrom T p (List.ofFn f) := by
  induction k generalizing p with
  | zero =>
    simp only [pow_zero, Matrix.one_mulVec, map_one, one_mul]
    rw [sum_fin_zero_bitDigit (fun w => Polynomial.X ^ transducerOutSumFrom T p w),
      transducerOutSumFrom_nil]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
    have hcongr : ∑ q : σ, bivariateTransitionMatrix T p q *
        ((bivariateTransitionMatrix T ^ k) *ᵥ
          (fun r => Polynomial.X ^ ((T.finalOut r).map BitDigit.valNat).sum)) q =
        ∑ q : σ, bivariateTransitionMatrix T p q *
          (Polynomial.C ((1 / 2 : ℚ) ^ k) *
            ∑ g : Fin k → BitDigit, Polynomial.X ^ transducerOutSumFrom T q (List.ofFn g)) := by
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [ih q]
    rw [hcongr]
    simp only [bivariateTransitionMatrix, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hhalf : Polynomial.C ((1 / 2 : ℚ) ^ (k + 1)) =
        Polynomial.C (1 / 2 : ℚ) * Polynomial.C ((1 / 2 : ℚ) ^ k) := by
      rw [← Polynomial.C_mul, pow_succ']
    rw [hhalf, sum_fin_succ_bitDigit k (fun w => Polynomial.X ^ transducerOutSumFrom T p w),
      mul_add]
    simp only [transducerOutSumFrom_cons, pow_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun g _ => ?_
      ring
    · refine Finset.sum_congr rfl fun g _ => ?_
      ring

/-! ### Markov Transition Matrix `P = A(1)`, Stationary Distribution, and Density `5 / 9` -/

/-- Twice the Markov transition matrix (`2 * P`) as an integer-free `ℕ` matrix. -/
def twoProbNatMatrix : Matrix (Fin 9) (Fin 9) ℕ :=
  ![![0, 1, 0, 0, 0, 0, 0, 0, 1],
    ![1, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 1, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 1, 0],
    ![0, 0, 0, 0, 1, 1, 0, 0, 0],
    ![1, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 1, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 1],
    ![0, 1, 1, 0, 0, 0, 0, 0, 0]]

/-- Transition probability matrix `P = A.subs(y=1)` on `Fin 9` (Section 4.6, line 1617). -/
def probTransitionMatrix : Matrix (Fin 9) (Fin 9) ℚ :=
  fun i j => (twoProbNatMatrix i j : ℚ) / 2

theorem section46AdjacencyMatrix_eval_one :
    section46AdjacencyMatrix.map (Polynomial.eval 1) = probTransitionMatrix := by
  funext i j
  rw [Matrix.map_apply]
  fin_cases i
  all_goals fin_cases j
  all_goals
    dsimp [section46AdjacencyMatrix, probTransitionMatrix, twoProbNatMatrix]
    norm_num [Polynomial.eval_zero, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]

private theorem twoProbNatMatrix_row_col_sums :
    (∀ i : Fin 9, ∑ j : Fin 9, twoProbNatMatrix i j = 2) ∧
    (∀ j : Fin 9, ∑ i : Fin 9, twoProbNatMatrix i j = 2) := by
  decide

/-- `probTransitionMatrix` is nonnegative and doubly stochastic (both row sums and column sums
equal `1`). -/
theorem probTransitionMatrix_doublyStochastic :
    (∀ i j : Fin 9, 0 ≤ probTransitionMatrix i j) ∧
    (∀ i : Fin 9, ∑ j : Fin 9, probTransitionMatrix i j = 1) ∧
    (∀ j : Fin 9, ∑ i : Fin 9, probTransitionMatrix i j = 1) := by
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · unfold probTransitionMatrix
    positivity
  · unfold probTransitionMatrix
    rw [← Finset.sum_div]
    have hr : (∑ j : Fin 9, (twoProbNatMatrix i j : ℚ)) = 2 := by
      rw [← Nat.cast_sum, twoProbNatMatrix_row_col_sums.1 i]
      norm_num
    rw [hr]
    norm_num
  · unfold probTransitionMatrix
    rw [← Finset.sum_div]
    have hc : (∑ i : Fin 9, (twoProbNatMatrix i j : ℚ)) = 2 := by
      rw [← Nat.cast_sum, twoProbNatMatrix_row_col_sums.2 j]
      norm_num
    rw [hc]
    norm_num

private theorem twoProbNatMatrix_eq_ite (q j : Fin 9) :
    twoProbNatMatrix q j =
      (if (simplifiedStepRow q).1.1 = j then 1 else 0) +
        (if (simplifiedStepRow q).2.1 = j then 1 else 0) := by
  revert j
  fin_cases q
  all_goals decide

theorem probTransitionMatrix_mulVec_apply (v : Fin 9 → ℚ) (q : Fin 9) :
    (probTransitionMatrix *ᵥ v) q =
      (v (simplifiedWeightThreeHalfNAF.step q .zero).1 +
        v (simplifiedWeightThreeHalfNAF.step q .one).1) / 2 := by
  have hrow := simplifiedStepRow_spec q
  rw [hrow.1, hrow.2.2.1, Matrix.mulVec, dotProduct]
  simp only [probTransitionMatrix, twoProbNatMatrix_eq_ite, Nat.cast_add, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, add_div, add_mul, ite_div, zero_div, zero_mul, ite_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

private def twoProbPowTable : Fin 7 → Matrix (Fin 9) (Fin 9) ℕ
  | ⟨0, _⟩ =>
    ![![1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 1]]
  | ⟨1, _⟩ => twoProbNatMatrix
  | ⟨2, _⟩ =>
    ![![1, 1, 1, 0, 0, 0, 1, 0, 0], ![0, 1, 0, 0, 1, 0, 0, 1, 1],
      ![1, 0, 1, 1, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 1, 0, 0, 1, 1],
      ![1, 0, 0, 1, 1, 1, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 1, 1, 1],
      ![0, 0, 0, 1, 1, 1, 0, 0, 1], ![0, 1, 1, 0, 0, 0, 1, 1, 0],
      ![1, 0, 1, 0, 0, 1, 1, 0, 0]]
  | ⟨3, _⟩ =>
    ![![1, 1, 1, 0, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 0, 1],
      ![1, 1, 1, 1, 0, 1, 1, 1, 1], ![0, 1, 1, 1, 1, 1, 1, 1, 1],
      ![1, 1, 0, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 0, 1, 1, 1],
      ![1, 1, 1, 1, 1, 1, 1, 1, 0], ![1, 0, 1, 1, 1, 1, 1, 1, 1],
      ![1, 1, 1, 1, 1, 1, 0, 1, 1]]
  | ⟨4, _⟩ =>
    ![![2, 2, 2, 2, 2, 2, 1, 1, 2], ![2, 2, 2, 1, 2, 2, 2, 2, 1],
      ![2, 2, 2, 2, 1, 1, 2, 2, 2], ![2, 1, 2, 2, 2, 2, 2, 2, 1],
      ![2, 2, 1, 2, 2, 1, 2, 2, 2], ![1, 2, 2, 1, 2, 2, 2, 2, 2],
      ![2, 1, 1, 2, 2, 2, 2, 2, 2], ![1, 2, 2, 2, 2, 2, 1, 2, 2],
      ![2, 2, 2, 2, 1, 2, 2, 1, 2]]
  | ⟨5, _⟩ =>
    ![![4, 4, 4, 3, 3, 4, 4, 3, 3], ![4, 3, 3, 4, 4, 4, 3, 3, 4],
      ![3, 4, 4, 3, 3, 3, 4, 4, 4], ![3, 3, 3, 4, 4, 4, 3, 4, 4],
      ![3, 4, 3, 3, 4, 3, 4, 4, 4], ![4, 3, 4, 4, 4, 4, 3, 3, 3],
      ![3, 4, 3, 4, 4, 3, 3, 4, 4], ![4, 3, 4, 4, 3, 4, 4, 3, 3],
      ![4, 4, 4, 3, 3, 3, 4, 4, 3]]
  | ⟨_, _⟩ =>
    ![![8, 7, 7, 7, 7, 7, 7, 7, 7], ![7, 8, 7, 7, 7, 7, 7, 7, 7],
      ![7, 7, 8, 7, 7, 7, 7, 7, 7], ![7, 7, 7, 8, 7, 7, 7, 7, 7],
      ![7, 7, 7, 7, 8, 7, 7, 7, 7], ![7, 7, 7, 7, 7, 8, 7, 7, 7],
      ![7, 7, 7, 7, 7, 7, 8, 7, 7], ![7, 7, 7, 7, 7, 7, 7, 8, 7],
      ![7, 7, 7, 7, 7, 7, 7, 7, 8]]

private theorem twoProbPowTable_zero (i j : Fin 9) :
    twoProbPowTable 0 i j = if i = j then 1 else 0 := by
  revert j
  fin_cases i
  all_goals decide

private theorem twoProbPowTable_step (k : Fin 6) (i j : Fin 9) :
    twoProbPowTable k.succ i j =
      ∑ r : Fin 9, twoProbPowTable k.castSucc i r * twoProbNatMatrix r j := by
  revert j
  fin_cases k
  all_goals
    fin_cases i
    all_goals decide

private theorem twoProbPowTable_six (i j : Fin 9) :
    twoProbPowTable 6 i j = (if i = j then 1 else 0) + 7 := by
  revert j
  fin_cases i
  all_goals decide

private theorem twoProbPowTable_eq_pow (k : ℕ) (hk : k < 7) :
    twoProbPowTable ⟨k, hk⟩ = twoProbNatMatrix ^ k := by
  induction k with
  | zero =>
    funext i j
    rw [pow_zero, Matrix.one_apply]
    exact twoProbPowTable_zero i j
  | succ k ih =>
    have hk6 : k < 6 := by omega
    have hidx : (⟨k + 1, hk⟩ : Fin 7) = Fin.succ ⟨k, hk6⟩ := rfl
    have hcast : Fin.castSucc (⟨k, hk6⟩ : Fin 6) = ⟨k, by omega⟩ := rfl
    funext i j
    rw [hidx, twoProbPowTable_step ⟨k, hk6⟩ i j, hcast, ih (by omega), pow_succ,
      Matrix.mul_apply]

/-- **Exact 6-Step Mixing Contraction of `P`**: `probTransitionMatrix ^ 6` equals
`(1 / 64) • 1 + (7 / 64) • Ones`, proving that the minimal polynomial of `P` divides
`(X - 1) * (X ^ 6 - 1 / 64)` and every non-stationary mode contracts by exactly `1 / 64` every
`6` steps. -/
theorem probTransitionMatrix_pow_six :
    probTransitionMatrix ^ 6 =
      (1 / 64 : ℚ) • (1 : Matrix (Fin 9) (Fin 9) ℚ) +
        (7 / 64 : ℚ) • Matrix.of (fun _ _ => (1 : ℚ)) := by
  have hscale : probTransitionMatrix =
      (1 / 2 : ℚ) • twoProbNatMatrix.map (Nat.cast : ℕ → ℚ) := by
    funext i j
    simp only [probTransitionMatrix, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    ring
  have h6nat : twoProbNatMatrix ^ 6 =
      (1 : Matrix (Fin 9) (Fin 9) ℕ) + Matrix.of (fun _ _ => 7) := by
    funext i j
    rw [← twoProbPowTable_eq_pow 6 (by omega), Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
    exact twoProbPowTable_six i j
  have hcast_pow : (twoProbNatMatrix.map (Nat.cast : ℕ → ℚ)) ^ 6 =
      ((twoProbNatMatrix ^ 6).map (Nat.cast : ℕ → ℚ)) := by
    exact (Matrix.map_pow twoProbNatMatrix (Nat.castRingHom ℚ) 6).symm
  rw [hscale, smul_pow, hcast_pow, h6nat]
  funext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.of_apply, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, smul_eq_mul]
    norm_num
  · simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply_ne hij,
      Matrix.of_apply, zero_add, Nat.cast_ofNat, smul_eq_mul, mul_zero]
    norm_num

/-- Normalized stationary left eigenvector `v = (1/9, ..., 1/9)` (`@sageinline35`, Section 4.6). -/
def stationaryVec : Fin 9 → ℚ :=
  fun _ => 1 / 9

/-- **Unique Stationary Distribution Theorem** (`(A.subs(y=1) - I).left_kernel().basis()`,
Section 4.6, lines 1617–1626): `stationaryVec` is a probability vector fixed by right-multiplying
by `probTransitionMatrix`, and the left `1`-eigenspace of `probTransitionMatrix` is strictly
1-dimensional (`u ᵥ* P = u ↔ u = (∑ i, u i) • stationaryVec`). -/
theorem stationaryVec_unique_left_eigenvector :
    stationaryVec ᵥ* probTransitionMatrix = stationaryVec ∧
    ∑ i : Fin 9, stationaryVec i = 1 ∧
    ∀ u : Fin 9 → ℚ,
      u ᵥ* probTransitionMatrix = u ↔ u = (∑ i : Fin 9, u i) • stationaryVec := by
  have hfix : stationaryVec ᵥ* probTransitionMatrix = stationaryVec := by
    funext j
    simp only [Matrix.vecMul, dotProduct, stationaryVec]
    rw [← Finset.mul_sum, probTransitionMatrix_doublyStochastic.2.2 j, mul_one]
  have hnorm : ∑ i : Fin 9, stationaryVec i = 1 := by
    simp only [stationaryVec, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  refine ⟨hfix, hnorm, fun u => ⟨?_, ?_⟩⟩
  · intro hu
    have hu_pow : ∀ m : ℕ, u ᵥ* (probTransitionMatrix ^ m) = u := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ, ← Matrix.vecMul_vecMul, ihm, hu]
    have h6 := hu_pow 6
    rw [probTransitionMatrix_pow_six] at h6
    funext j
    have hj := congrFun h6 j
    rw [Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_smul, Matrix.vecMul_one] at hj
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
    have hones : (u ᵥ* Matrix.of (fun _ _ : Fin 9 => (1 : ℚ))) j = ∑ i : Fin 9, u i := by
      simp [Matrix.vecMul, dotProduct]
    rw [hones] at hj
    change u j = (∑ i : Fin 9, u i) * (1 / 9 : ℚ)
    linarith
  · intro hu_eq
    rw [hu_eq, Matrix.smul_vecMul, hfix]

private def twoExpectedOutNat (i : Fin 9) : ℕ :=
  match i.val with
  | 0 => 0
  | 1 => 2
  | 2 => 2
  | 3 => 0
  | 4 => 2
  | 5 => 0
  | 6 => 1
  | 7 => 2
  | _ => 1

/-- Expected transition output vector `(0, 1, 1, 0, 1, 0, 1/2, 1, 1/2)` (`@sageinline36`). -/
def expectedOutputVec : Fin 9 → ℚ :=
  ![0, 1, 1, 0, 1, 0, 1 / 2, 1, 1 / 2]

/-- **Section 4.6 Derivative & Stationary Density Theorem** (`@sageinline36`–`@sageinline38`,
lines 1632–1645): evaluating `derivative(A, y)` at `y = 1` and multiplying by `(1, ..., 1)` yields
`expectedOutputVec = (0, 1, 1, 0, 1, 0, 1/2, 1, 1/2)`, whose dot product with `stationaryVec`
equals `5 / 9`. -/
theorem derivative_section46AdjacencyMatrix_density :
    ((section46AdjacencyMatrix.map Polynomial.derivative).map (Polynomial.eval 1)) *ᵥ
        (fun _ : Fin 9 => (1 : ℚ)) = expectedOutputVec ∧
    stationaryVec ⬝ᵥ expectedOutputVec = 5 / 9 := by
  have hev : ∀ i : Fin 9, expectedOutputVec i = (twoExpectedOutNat i : ℚ) / 2 := by
    intro i
    fin_cases i
    all_goals
      dsimp [expectedOutputVec, twoExpectedOutNat]
      norm_num
  refine ⟨?_, ?_⟩
  · funext i
    rw [Matrix.mulVec, dotProduct]
    simp only [Matrix.map_apply, mul_one]
    fin_cases i
    all_goals
      rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
      dsimp [section46AdjacencyMatrix, expectedOutputVec]
      norm_num [Polynomial.derivative_zero, Polynomial.derivative_mul, Polynomial.derivative_C,
        Polynomial.derivative_X, Polynomial.derivative_X_pow, Polynomial.eval_zero,
        Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
        Polynomial.eval_X]
  · rw [dotProduct]
    have hsum : ∑ i : Fin 9, stationaryVec i * expectedOutputVec i =
        (1 / 18 : ℚ) * ∑ i : Fin 9, (twoExpectedOutNat i : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hev i]
      unfold stationaryVec
      ring
    have hnat : ∑ i : Fin 9, twoExpectedOutNat i = 10 := by decide
    rw [hsum, ← Nat.cast_sum, hnat]
    norm_num

/-- Non-vacuity witness instantiating `bivariateTransitionMatrix`, `probTransitionMatrix`,
`stationaryVec`, and `expectedOutputVec`. -/
theorem witness_section46_markov_density :
    bivariateTransitionMatrix simplifiedWeightThreeHalfNAF = section46AdjacencyMatrix ∧
    stationaryVec ᵥ* probTransitionMatrix = stationaryVec ∧
    stationaryVec ⬝ᵥ expectedOutputVec = 5 / 9 :=
  ⟨bivariateTransitionMatrix_simplifiedWeight_eq,
    stationaryVec_unique_left_eigenvector.1,
    derivative_section46AdjacencyMatrix_density.2⟩

end Papers.arxiv_1404_7458
