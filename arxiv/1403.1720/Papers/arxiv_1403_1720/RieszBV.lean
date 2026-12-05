module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murat Kirişci, "The sequence space bv and
   some applications", arXiv:1403.1720, https://arxiv.org/abs/1403.1720. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1403_1720.WeightedMeanBV

/-!
# The Riesz Bounded-Variation Sequence Space `bv(R)` (`arXiv:1403.1720`, §3.3)

This module formalizes Section 3.3 of Murat Kirişci's *The Sequence Space `bv` and Some
Applications* (`arXiv:1403.1720`, `main.tex` lines 496–568) on `BvRSeq`
($bv(R) = (\ell_1)_\Sigma$, where $\Sigma = \Delta R^q$), obtained by specializing
`WeightedMeanBV` at `u = rieszU 𝕜 q` ($1 / Q_n$) and `v = rieszV 𝕜 q` ($q_n$), using standard
Lean axioms only and repairing the source's index and dual-class typos to exact sharp statements:

1. **Schauder basis `p⁽ᵏ⁾`**: `bvRStepSeq`, `bvRSchauderBasis`, `bvRToSeqLM_bvRSchauderBasis`,
   `bvRSchauderBasis_coord_apply`, and `hasSum_bvRSchauderBasis` (repairing
   `(Q_k - Q_{k-1}) / q_n` and `1 ≤ k < n` in Theorem `basisRiesz` to
   `(Q_n - Q_{n-1}) / q_n = 1` for `k < n`).
2. **$\alpha$-dual of `bv(R)`**: `alphaRieszMatrix`, `mem_alphaDual_bvR_iff_matrix`, and
   `mem_alphaDual_bvR_iff` (repairing `(Q_n - Q_{n-1}) / q_k` and `1 ≤ k < n` in Theorem
   `alphaRiesz` to `a_n` for `k < n`, and repairing the $(\ell_1 : \ell_1)$ column-sum condition
   to `a ∈ ℓ₁ ∧ (Q_n / q_n * a_n) ∈ ℓ_∞`).
3. **$\beta$-dual and $\gamma$-dual of `bv(R)`**: `betaRieszMatrix`,
   `mem_betaDual_bvR_iff_matrix`, `mem_betaDual_bvR_iff`, `mem_gammaDual_bvR_iff_matrix`, and
   `mem_gammaDual_bvR_iff` (repairing the dual conditions to `(Q_n / q_n * a_n) ∈ ℓ_∞` paired
   with `a ∈ cs` for `β`-dual and `a ∈ bs` for `γ`-dual).
4. **Matrix class `(bv(R) : Y)`**: both the canonical characterization
   `memMatrixClass_bvR_left_iff_rieszDualOpMatrix` via `rieszDualOpMatrix` and the relational
   theorem `memMatrixClass_bvR_left_iff`.
5. **Matrix class `(Y : bv(R))`**: explicit row formulas `triMatrixMul_rieszSigmaMatrix_zero` and
   `triMatrixMul_rieszSigmaMatrix_succ`, `memMatrixClass_right_bvR_iff`, and
   `memMatrixClass_right_bvR_iff_of_eq`.
-/

public section

open Filter Topology
open scoped ENNReal

namespace Papers.arxiv_1403_1720

open SequenceSpace

section RieszAlgebraHelpers

private lemma riesz_diag_mul {𝕜 : Type*} [RCLike 𝕜] {q : ℕ → ℝ} (hq : ∀ k, 0 < q k)
    (c : 𝕜) (n : ℕ) :
    c / (rieszU 𝕜 q n * rieszV 𝕜 q n) = ((rieszWeights q n / q n : ℝ) : 𝕜) * c := by
  have hinv : (rieszU 𝕜 q n * rieszV 𝕜 q n)⁻¹ = ((rieszWeights q n / q n : ℝ) : 𝕜) := by
    rw [← gammaInvMatrix_diag (rieszU 𝕜 q) (rieszV 𝕜 q) n, ← rieszSigmaInvMatrix_def,
      rieszSigmaInvMatrix_apply hq n n]
    simp
  rw [div_eq_mul_inv, hinv, mul_comm]

private lemma riesz_subdiag_mul {𝕜 : Type*} [RCLike 𝕜] {q : ℕ → ℝ} (hq : ∀ k, 0 < q k)
    (c : 𝕜) {j : ℕ} (hj : 0 < j) :
    c / rieszV 𝕜 q j * ((rieszU 𝕜 q j)⁻¹ - (rieszU 𝕜 q (j - 1))⁻¹) = c := by
  have h1 : (rieszV 𝕜 q j)⁻¹ * ((rieszU 𝕜 q j)⁻¹ - (rieszU 𝕜 q (j - 1))⁻¹) = 1 := by
    rw [← gammaInvMatrix_of_gt (rieszU 𝕜 q) (rieszV 𝕜 q) hj, ← rieszSigmaInvMatrix_def,
      rieszSigmaInvMatrix_apply hq j 0]
    have hlt : ¬ j < 0 := Nat.not_lt_zero j
    have hne : (0 : ℕ) ≠ j := hj.ne
    simp [hlt, hne]
  rw [div_eq_mul_inv, mul_assoc, h1, mul_one]

private lemma riesz_diag_fun {𝕜 : Type*} [RCLike 𝕜] {q : ℕ → ℝ} (hq : ∀ k, 0 < q k)
    (a : ℕ → 𝕜) :
    (fun n ↦ a n / (rieszU 𝕜 q n * rieszV 𝕜 q n)) =
      fun n ↦ ((rieszWeights q n / q n : ℝ) : 𝕜) * a n :=
  funext fun n ↦ riesz_diag_mul hq (a n) n

private lemma riesz_subdiag_fun {𝕜 : Type*} [RCLike 𝕜] {q : ℕ → ℝ} (hq : ∀ k, 0 < q k)
    (a : ℕ → 𝕜) :
    (fun n ↦ a (n + 1) / rieszV 𝕜 q (n + 1) * ((rieszU 𝕜 q (n + 1))⁻¹ - (rieszU 𝕜 q n)⁻¹)) =
      fun n ↦ a (n + 1) :=
  funext fun n ↦ riesz_subdiag_mul hq (a (n + 1)) (Nat.succ_pos n)

private lemma memL1Seq_shift_iff {𝕜 : Type*} [Norm 𝕜] (a : ℕ → 𝕜) :
    MemL1Seq (fun n ↦ a (n + 1)) ↔ MemL1Seq a := by
  simp only [memL1Seq_def]
  exact summable_nat_add_iff (f := fun k ↦ ‖a k‖) 1

private lemma sum_range_shift {𝕜 : Type*} [AddCommGroup 𝕜] (a : ℕ → 𝕜) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), a (k + 1) = (∑ k ∈ Finset.range (n + 2), a k) - a 0 := by
  rw [Finset.sum_range_succ' a (n + 1), add_sub_cancel_right]

private lemma memCSSeq_shift_iff {𝕜 : Type*} [AddCommGroup 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalAddGroup 𝕜] (a : ℕ → 𝕜) :
    MemCSSeq (fun n ↦ a (n + 1)) ↔ MemCSSeq a := by
  simp only [memCSSeq_def, sum_range_shift]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s + a 0, ?_⟩
    rw [← tendsto_add_atTop_iff_nat 1]
    simpa only [sub_add_cancel] using hs.add_const (a 0)
  · rintro ⟨s, hs⟩
    exact ⟨s - a 0, (hs.comp (tendsto_add_atTop_nat 1)).sub_const (a 0)⟩

private lemma memBSSeq_shift_iff {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] (a : ℕ → 𝕜) :
    MemBSSeq (fun n ↦ a (n + 1)) ↔ MemBSSeq a := by
  simp only [memBSSeq_def, sum_range_shift]
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨max ‖a 0‖ (M + ‖a 0‖), Set.forall_mem_range.2 fun n ↦ ?_⟩
    cases n with
    | zero => simp
    | succ m =>
      have h1 : ‖(∑ k ∈ Finset.range (m + 2), a k) - a 0‖ ≤ M := hM ⟨m, rfl⟩
      have h2 : ‖∑ k ∈ Finset.range (m + 2), a k‖ ≤
          ‖(∑ k ∈ Finset.range (m + 2), a k) - a 0‖ + ‖a 0‖ := by
        simpa only [sub_add_cancel] using
          norm_add_le ((∑ k ∈ Finset.range (m + 2), a k) - a 0) (a 0)
      exact (h2.trans (add_le_add h1 le_rfl)).trans (le_max_right _ _)
  · rintro ⟨M, hM⟩
    refine ⟨M + ‖a 0‖, Set.forall_mem_range.2 fun n ↦ ?_⟩
    exact (norm_sub_le _ _).trans (add_le_add (hM ⟨n + 1, rfl⟩) le_rfl)

private lemma set_memBvRSeq_eq {𝕜 : Type*} [RCLike 𝕜] (q : ℕ → ℝ) :
    {x : ℕ → 𝕜 | memBvRSeq 𝕜 q x} = {x : ℕ → 𝕜 | memBvGSeq (rieszU 𝕜 q) (rieszV 𝕜 q) x} := by
  ext x
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, memBvRSeq_def, rieszMatrix_def, memBvGSeq_def]

private lemma bvRToSeqLM_eq_bvGToSeqLM {𝕜 : Type*} [RCLike 𝕜] {q : ℕ → ℝ}
    (hq : ∀ k, 0 < q k) (x : BvRSeq 𝕜 hq) :
    bvRToSeqLM 𝕜 hq x = bvGToSeqLM (rieszU_ne_zero hq) (rieszV_ne_zero hq) x := by
  ext n
  rw [bvRToSeqLM_apply, bvGToSeqLM_apply, Finset.sum_range_succ, ← rieszSigmaInvMatrix_def,
    rieszSigmaInvMatrix_apply hq n n]
  have hdiag :
      (if n < n then (0 : 𝕜) else if n = n then ((rieszWeights q n / q n : ℝ) : 𝕜) else 1) *
        x.toTarget n = ((rieszWeights q n / q n : ℝ) : 𝕜) * x.toTarget n := by
    simp
  have hlt : ∑ k ∈ Finset.range n,
      rieszSigmaInvMatrix 𝕜 q n k * x.toTarget k =
      ∑ k ∈ Finset.range n, x.toTarget k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k < n := Finset.mem_range.1 hk
    rw [rieszSigmaInvMatrix_apply hq n k]
    have h1 : ¬ n < k := by omega
    have h2 : k ≠ n := hkn.ne
    simp [h1, h2]
  rw [hdiag, hlt]

end RieszAlgebraHelpers

/-! ### Section 1: Schauder Basis `p⁽ᵏ⁾` of `bv(R)` -/

section SchauderBasisBvR

/-- The `k`-th canonical basis sequence `p⁽ᵏ⁾ = Σ⁻¹ e⁽ᵏ⁾` in `bv(R)`, with coordinates `0` for
`n < k`, `Q_n / q_n` for `n = k`, and `1` for `k < n`. -/
noncomputable def bvRStepSeq (𝕜 : Type*) [RCLike 𝕜] (q : ℕ → ℝ) (k : ℕ) : ℕ → 𝕜 :=
  fun n ↦ if n < k then 0 else if n = k then ((rieszWeights q n / q n : ℝ) : 𝕜) else 1

theorem bvRStepSeq_def (𝕜 : Type*) [RCLike 𝕜] (q : ℕ → ℝ) (k : ℕ) :
    bvRStepSeq 𝕜 q k =
      fun n ↦ if n < k then 0 else if n = k then ((rieszWeights q n / q n : ℝ) : 𝕜) else 1 :=
  (rfl)

@[simp]
theorem bvRStepSeq_apply (𝕜 : Type*) [RCLike 𝕜] (q : ℕ → ℝ) (k n : ℕ) :
    bvRStepSeq 𝕜 q k n =
      if n < k then 0 else if n = k then ((rieszWeights q n / q n : ℝ) : 𝕜) else 1 :=
  (rfl)

theorem bvRStepSeq_eq_zero_of_lt {𝕜 : Type*} [RCLike 𝕜] (q : ℕ → ℝ) {k n : ℕ} (h : n < k) :
    bvRStepSeq 𝕜 q k n = 0 := by
  simp [h]

theorem bvRStepSeq_self {𝕜 : Type*} [RCLike 𝕜] (q : ℕ → ℝ) (k : ℕ) :
    bvRStepSeq 𝕜 q k k = ((rieszWeights q k / q k : ℝ) : 𝕜) := by
  simp

theorem bvRStepSeq_of_gt {𝕜 : Type*} [RCLike 𝕜] (q : ℕ → ℝ) {k n : ℕ} (h : k < n) :
    bvRStepSeq 𝕜 q k n = 1 := by
  have h1 : ¬ n < k := by omega
  have h2 : n ≠ k := h.ne'
  simp [h1, h2]

/-- Entrywise identification of `bvRStepSeq` with the `k`-th column of `Σ⁻¹`. -/
theorem bvRStepSeq_eq_rieszSigmaInvMatrix {𝕜 : Type*} [RCLike 𝕜] {q : ℕ → ℝ}
    (hq : ∀ k, 0 < q k) (k n : ℕ) :
    bvRStepSeq 𝕜 q k n = rieszSigmaInvMatrix 𝕜 q n k := by
  rw [bvRStepSeq_apply, rieszSigmaInvMatrix_apply hq]
  by_cases hnk : n < k <;> by_cases hkn : k = n <;> simp [hnk, hkn, eq_comm]

/-- Specialization identity connecting `bvRStepSeq` and `bvGStepSeq`. -/
theorem bvRStepSeq_eq_bvGStepSeq {𝕜 : Type*} [RCLike 𝕜] {q : ℕ → ℝ}
    (hq : ∀ k, 0 < q k) (k : ℕ) :
    bvRStepSeq 𝕜 q k = bvGStepSeq (rieszU 𝕜 q) (rieszV 𝕜 q) k := by
  ext n
  rw [bvGStepSeq_eq_gammaInvMatrix, ← rieszSigmaInvMatrix_def]
  exact bvRStepSeq_eq_rieszSigmaInvMatrix hq k n

/-- The canonical Schauder basis `{p⁽ᵏ⁾}_{k ∈ ℕ}` of `BvRSeq 𝕜 hq`. -/
noncomputable def bvRSchauderBasis (𝕜 : Type*) [RCLike 𝕜] {q : ℕ → ℝ}
    (hq : ∀ k, 0 < q k) :
    SchauderBasis 𝕜 (BvRSeq 𝕜 hq) :=
  bvGSchauderBasis (rieszU_ne_zero hq) (rieszV_ne_zero hq)

@[simp]
theorem bvRToSeqLM_bvRSchauderBasis {𝕜 : Type*} [RCLike 𝕜] {q : ℕ → ℝ}
    (hq : ∀ k, 0 < q k) (k : ℕ) :
    bvRToSeqLM 𝕜 hq (bvRSchauderBasis 𝕜 hq k) = bvRStepSeq 𝕜 q k := by
  rw [bvRToSeqLM_eq_bvGToSeqLM, bvRSchauderBasis, bvGToSeqLM_bvGSchauderBasis,
    ← bvRStepSeq_eq_bvGStepSeq hq]

/-- Each basis sequence `bvRStepSeq 𝕜 q k` belongs to `bv(R)`. -/
theorem memBvRSeq_bvRStepSeq {𝕜 : Type*} [RCLike 𝕜] {q : ℕ → ℝ}
    (hq : ∀ k, 0 < q k) (k : ℕ) :
    memBvRSeq 𝕜 q (bvRStepSeq 𝕜 q k) := by
  rw [memBvRSeq_def, rieszMatrix_def, ← memBvGSeq_def, bvRStepSeq_eq_bvGStepSeq hq]
  exact memBvGSeq_bvGStepSeq (rieszU_ne_zero hq) (rieszV_ne_zero hq) k

/-- The `k`-th Schauder coordinate of `x ∈ bv(R)` equals `(Σ x)_k`. -/
theorem bvRSchauderBasis_coord_apply {𝕜 : Type*} [RCLike 𝕜] {q : ℕ → ℝ}
    (hq : ∀ k, 0 < q k) (k : ℕ) (x : BvRSeq 𝕜 hq) :
    (bvRSchauderBasis 𝕜 hq).coord k x =
      matrixTransform (rieszSigmaMatrix 𝕜 q) (bvRToSeqLM 𝕜 hq x) k := by
  rw [bvRToSeqLM_eq_bvGToSeqLM, rieszSigmaMatrix_def]
  exact bvGSchauderBasis_coord_apply (rieszU_ne_zero hq) (rieszV_ne_zero hq) k x

/-- Conditional Schauder expansion `x = ∑_{k=0}^∞ (Σ x)_k • p⁽ᵏ⁾` in `BvRSeq 𝕜 hq`. -/
theorem hasSum_bvRSchauderBasis {𝕜 : Type*} [RCLike 𝕜] {q : ℕ → ℝ}
    (hq : ∀ k, 0 < q k) (x : BvRSeq 𝕜 hq) :
    HasSum (fun k ↦ (matrixTransform (rieszSigmaMatrix 𝕜 q) (bvRToSeqLM 𝕜 hq x) k) •
      bvRSchauderBasis 𝕜 hq k) x (SummationFilter.conditional ℕ) := by
  simp_rw [bvRToSeqLM_eq_bvGToSeqLM, rieszSigmaMatrix_def]
  exact hasSum_bvGSchauderBasis (rieszU_ne_zero hq) (rieszV_ne_zero hq) x

/-- Uniqueness of coefficients in the `bvRSchauderBasis` expansion. -/
theorem eq_rieszSigma_bvRToSeqLM_of_hasSum_bvRSchauderBasis {𝕜 : Type*} [RCLike 𝕜] {q : ℕ → ℝ}
    (hq : ∀ k, 0 < q k) {x : BvRSeq 𝕜 hq} {c : ℕ → 𝕜}
    (hc : HasSum (fun k ↦ c k • bvRSchauderBasis 𝕜 hq k) x (SummationFilter.conditional ℕ))
    (k : ℕ) :
    c k = matrixTransform (rieszSigmaMatrix 𝕜 q) (bvRToSeqLM 𝕜 hq x) k := by
  rw [bvRToSeqLM_eq_bvGToSeqLM, rieszSigmaMatrix_def]
  exact eq_gamma_bvGToSeqLM_of_hasSum_bvGSchauderBasis
    (rieszU_ne_zero hq) (rieszV_ne_zero hq) hc k

end SchauderBasisBvR

/-! ### Section 2: `α`-Dual of `bv(R)` -/

section AlphaDualBvR

/-- The `α`-dual characterizing matrix `M_{nk} = a_n (Σ⁻¹)_{nk}` for `bv(R)` (`0` for `n < k`,
`(Q_n / q_n) a_n` for `k = n`, and `a_n` for `k < n`). -/
noncomputable def alphaRieszMatrix (𝕜 : Type*) [RCLike 𝕜] (q : ℕ → ℝ) (a : ℕ → 𝕜) :
    ℕ → ℕ → 𝕜 :=
  fun n k ↦ if n < k then 0 else if k = n then ((rieszWeights q n / q n : ℝ) : 𝕜) * a n else a n

theorem alphaRieszMatrix_def {𝕜 : Type*} [RCLike 𝕜] (q : ℕ → ℝ) (a : ℕ → 𝕜) :
    alphaRieszMatrix 𝕜 q a = fun n k ↦
      if n < k then 0 else if k = n then ((rieszWeights q n / q n : ℝ) : 𝕜) * a n else a n :=
  (rfl)

@[simp]
theorem alphaRieszMatrix_apply {𝕜 : Type*} [RCLike 𝕜] (q : ℕ → ℝ) (a : ℕ → 𝕜) (n k : ℕ) :
    alphaRieszMatrix 𝕜 q a n k =
      if n < k then 0 else if k = n then ((rieszWeights q n / q n : ℝ) : 𝕜) * a n else a n :=
  (rfl)

theorem alphaRieszMatrix_eq_alphaWeightedMatrix {𝕜 : Type*} [RCLike 𝕜] {q : ℕ → ℝ}
    (hq : ∀ k, 0 < q k) (a : ℕ → 𝕜) :
    alphaRieszMatrix 𝕜 q a = alphaWeightedMatrix (rieszU 𝕜 q) (rieszV 𝕜 q) a := by
  ext n k
  rw [alphaRieszMatrix_apply, alphaWeightedMatrix_apply]
  split_ifs with hlt heq
  · rfl
  · exact (riesz_diag_mul hq (a n) n).symm
  · have hkn : k < n := lt_of_le_of_ne (not_lt.1 hlt) heq
    exact (riesz_subdiag_mul hq (a n) (Nat.zero_lt_of_lt hkn)).symm

/-- Matrix characterization of `(bv(R))^α`:
`a ∈ (bv(R))^α ↔ alphaRieszMatrix 𝕜 q a ∈ (ℓ₁ : ℓ₁)`. -/
theorem mem_alphaDual_bvR_iff_matrix {𝕜 : Type*} [RCLike 𝕜] {q : ℕ → ℝ}
    (hq : ∀ k, 0 < q k) (a : ℕ → 𝕜) :
    a ∈ alphaDual {x : ℕ → 𝕜 | memBvRSeq 𝕜 q x} ↔
      MemMatrixClass (alphaRieszMatrix 𝕜 q a)
        {x : ℕ → 𝕜 | MemL1Seq x} {x : ℕ → 𝕜 | MemL1Seq x} := by
  rw [set_memBvRSeq_eq, alphaRieszMatrix_eq_alphaWeightedMatrix hq a]
  exact mem_alphaDual_bvG_iff_matrix (rieszU_ne_zero hq) (rieszV_ne_zero hq) a

/-- Explicit sequence characterization of `(bv(R))^α`:
`a ∈ (bv(R))^α ↔ a ∈ ℓ₁ ∧ (Q_n / q_n * a_n) ∈ ℓ_∞`. -/
theorem mem_alphaDual_bvR_iff {𝕜 : Type*} [RCLike 𝕜] {q : ℕ → ℝ}
    (hq : ∀ k, 0 < q k) (a : ℕ → 𝕜) :
    a ∈ alphaDual {x : ℕ → 𝕜 | memBvRSeq 𝕜 q x} ↔
      MemL1Seq a ∧ MemLInftySeq (fun n ↦ ((rieszWeights q n / q n : ℝ) : 𝕜) * a n) := by
  rw [set_memBvRSeq_eq, mem_alphaDual_bvG_iff (rieszU_ne_zero hq) (rieszV_ne_zero hq) a, and_comm,
    riesz_subdiag_fun hq a, riesz_diag_fun hq a, memL1Seq_shift_iff]

end AlphaDualBvR

/-! ### Section 3: `β`-Dual and `γ`-Dual of `bv(R)` -/

section BetaAndGammaDualBvR

/-- The Başar–Altay characterizing matrix `B^Σ` for `(bv(R))^β` and `(bv(R))^γ`. -/
noncomputable def betaRieszMatrix (𝕜 : Type*) [RCLike 𝕜] (q : ℕ → ℝ) (a : ℕ → 𝕜)
    (n k : ℕ) : 𝕜 :=
  if n < k then 0
  else ((rieszWeights q k / q k : ℝ) : 𝕜) * a k + ∑ j ∈ Finset.Ico (k + 1) (n + 1), a j

theorem betaRieszMatrix_def {𝕜 : Type*} [RCLike 𝕜] (q : ℕ → ℝ) (a : ℕ → 𝕜) :
    betaRieszMatrix 𝕜 q a = fun n k ↦
      if n < k then 0
      else ((rieszWeights q k / q k : ℝ) : 𝕜) * a k + ∑ j ∈ Finset.Ico (k + 1) (n + 1), a j :=
  (rfl)

theorem betaRieszMatrix_eq_zero_of_lt {𝕜 : Type*} [RCLike 𝕜] (q : ℕ → ℝ) (a : ℕ → 𝕜)
    {n k : ℕ} (h : n < k) : betaRieszMatrix 𝕜 q a n k = 0 := by
  simp [betaRieszMatrix, h]

@[simp]
theorem betaRieszMatrix_apply {𝕜 : Type*} [RCLike 𝕜] (q : ℕ → ℝ) (a : ℕ → 𝕜) (n k : ℕ) :
    betaRieszMatrix 𝕜 q a n k =
      if n < k then 0
      else ((rieszWeights q k / q k : ℝ) : 𝕜) * a k + ∑ j ∈ Finset.Ico (k + 1) (n + 1), a j :=
  (rfl)

theorem betaRieszMatrix_eq_betaWeightedMatrix {𝕜 : Type*} [RCLike 𝕜] {q : ℕ → ℝ}
    (hq : ∀ k, 0 < q k) (a : ℕ → 𝕜) :
    betaRieszMatrix 𝕜 q a = betaWeightedMatrix (rieszU 𝕜 q) (rieszV 𝕜 q) a := by
  ext n k
  rw [betaRieszMatrix_apply, betaWeightedMatrix_apply (rieszU_ne_zero hq) (rieszV_ne_zero hq)]
  by_cases hkn : k ≤ n
  · have hnot : ¬ n < k := not_lt.2 hkn
    simp only [hnot, hkn, ↓reduceIte]
    congr 1
    · exact (riesz_diag_mul hq (a k) k).symm
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjpos : 0 < j := Nat.zero_lt_of_lt (Finset.mem_Ico.1 hj).1
      exact (riesz_subdiag_mul hq (a j) hjpos).symm
  · have hlt : n < k := lt_of_not_ge hkn
    simp [hlt, hkn]

/-- Matrix characterization of `(bv(R))^β`:
`a ∈ (bv(R))^β ↔ betaRieszMatrix 𝕜 q a ∈ (ℓ₁ : c)`. -/
theorem mem_betaDual_bvR_iff_matrix {𝕜 : Type*} [RCLike 𝕜] {q : ℕ → ℝ}
    (hq : ∀ k, 0 < q k) (a : ℕ → 𝕜) :
    a ∈ betaDual {x : ℕ → 𝕜 | memBvRSeq 𝕜 q x} ↔
      MemMatrixClass (betaRieszMatrix 𝕜 q a)
        {x : ℕ → 𝕜 | MemL1Seq x} {x : ℕ → 𝕜 | MemConvergentSeq x} := by
  rw [set_memBvRSeq_eq, betaRieszMatrix_eq_betaWeightedMatrix hq a]
  exact mem_betaDual_bvG_iff_matrix (rieszU_ne_zero hq) (rieszV_ne_zero hq) a

/-- Matrix characterization of `(bv(R))^γ`:
`a ∈ (bv(R))^γ ↔ betaRieszMatrix 𝕜 q a ∈ (ℓ₁ : ℓ_∞)`. -/
theorem mem_gammaDual_bvR_iff_matrix {𝕜 : Type*} [RCLike 𝕜] {q : ℕ → ℝ}
    (hq : ∀ k, 0 < q k) (a : ℕ → 𝕜) :
    a ∈ gammaDual {x : ℕ → 𝕜 | memBvRSeq 𝕜 q x} ↔
      MemMatrixClass (betaRieszMatrix 𝕜 q a)
        {x : ℕ → 𝕜 | MemL1Seq x} {x : ℕ → 𝕜 | MemLInftySeq x} := by
  rw [set_memBvRSeq_eq, betaRieszMatrix_eq_betaWeightedMatrix hq a]
  exact mem_gammaDual_bvG_iff_matrix (rieszU_ne_zero hq) (rieszV_ne_zero hq) a

/-- Explicit sequence characterization of `(bv(R))^γ`:
`a ∈ (bv(R))^γ ↔ a ∈ bs ∧ (Q_n / q_n * a_n) ∈ ℓ_∞`. -/
theorem mem_gammaDual_bvR_iff {𝕜 : Type*} [RCLike 𝕜] {q : ℕ → ℝ}
    (hq : ∀ k, 0 < q k) (a : ℕ → 𝕜) :
    a ∈ gammaDual {x : ℕ → 𝕜 | memBvRSeq 𝕜 q x} ↔
      MemBSSeq a ∧ MemLInftySeq (fun n ↦ ((rieszWeights q n / q n : ℝ) : 𝕜) * a n) := by
  rw [set_memBvRSeq_eq, mem_gammaDual_bvG_iff (rieszU_ne_zero hq) (rieszV_ne_zero hq) a, and_comm,
    riesz_subdiag_fun hq a, riesz_diag_fun hq a, memBSSeq_shift_iff]

/-- Explicit sequence characterization of `(bv(R))^β`:
`a ∈ (bv(R))^β ↔ a ∈ cs ∧ (Q_n / q_n * a_n) ∈ ℓ_∞`. -/
theorem mem_betaDual_bvR_iff {𝕜 : Type*} [RCLike 𝕜] {q : ℕ → ℝ}
    (hq : ∀ k, 0 < q k) (a : ℕ → 𝕜) :
    a ∈ betaDual {x : ℕ → 𝕜 | memBvRSeq 𝕜 q x} ↔
      MemCSSeq a ∧ MemLInftySeq (fun n ↦ ((rieszWeights q n / q n : ℝ) : 𝕜) * a n) := by
  rw [set_memBvRSeq_eq, mem_betaDual_bvG_iff (rieszU_ne_zero hq) (rieszV_ne_zero hq) a, and_comm,
    riesz_subdiag_fun hq a, riesz_diag_fun hq a, memCSSeq_shift_iff]

end BetaAndGammaDualBvR

/-! ### Section 4: Matrix Class `(bv(R) : Y)` -/

section MatrixClassBvRLeft

/-- Canonical operator matrix `B = rieszDualOpMatrix 𝕜 q A` associated with `A ∈ (bv(R) : Y)`:
`B_{nk} = (Q_k / q_k) A_{nk} + ∑_{j=0}^∞ A_{n, k+1+j}`. -/
noncomputable def rieszDualOpMatrix (𝕜 : Type*) [RCLike 𝕜] (q : ℕ → ℝ) (A : ℕ → ℕ → 𝕜) :
    ℕ → ℕ → 𝕜 :=
  fun n k ↦ ((rieszWeights q k / q k : ℝ) : 𝕜) * A n k + seriesLim fun j ↦ A n (k + 1 + j)

theorem rieszDualOpMatrix_def {𝕜 : Type*} [RCLike 𝕜] (q : ℕ → ℝ) (A : ℕ → ℕ → 𝕜) :
    rieszDualOpMatrix 𝕜 q A =
      fun n k ↦ ((rieszWeights q k / q k : ℝ) : 𝕜) * A n k +
        seriesLim fun j ↦ A n (k + 1 + j) :=
  (rfl)

@[simp]
theorem rieszDualOpMatrix_apply {𝕜 : Type*} [RCLike 𝕜] (q : ℕ → ℝ) (A : ℕ → ℕ → 𝕜)
    (n k : ℕ) :
    rieszDualOpMatrix 𝕜 q A n k =
      ((rieszWeights q k / q k : ℝ) : 𝕜) * A n k + seriesLim fun j ↦ A n (k + 1 + j) :=
  (rfl)

theorem rieszDualOpMatrix_eq_weightedMeanDualOpMatrix {𝕜 : Type*} [RCLike 𝕜] {q : ℕ → ℝ}
    (hq : ∀ k, 0 < q k) (A : ℕ → ℕ → 𝕜) :
    rieszDualOpMatrix 𝕜 q A = weightedMeanDualOpMatrix (rieszU 𝕜 q) (rieszV 𝕜 q) A := by
  ext n k
  rw [rieszDualOpMatrix_apply, weightedMeanDualOpMatrix_apply]
  congr 1
  · exact (riesz_diag_mul hq (A n k) k).symm
  · congr 1
    ext j
    have hpos : 0 < k + 1 + j := by omega
    have hsub : k + 1 + j - 1 = k + j := by omega
    simpa only [hsub] using (riesz_subdiag_mul hq (A n (k + 1 + j)) hpos).symm

/-- Whenever `A n ∈ (bv(R))^β`, the columnwise partial sums converge to
`rieszDualOpMatrix 𝕜 q A n k`. -/
theorem tendsto_rieszDualOpMatrix {𝕜 : Type*} [RCLike 𝕜] {q : ℕ → ℝ} (hq : ∀ k, 0 < q k)
    {A : ℕ → ℕ → 𝕜} {n : ℕ} (hAn : A n ∈ betaDual {x : ℕ → 𝕜 | memBvRSeq 𝕜 q x}) (k : ℕ) :
    Tendsto (fun m ↦ ((rieszWeights q k / q k : ℝ) : 𝕜) * A n k +
      ∑ j ∈ Finset.Ico (k + 1) (m + 1), A n j) atTop (𝓝 (rieszDualOpMatrix 𝕜 q A n k)) := by
  rw [set_memBvRSeq_eq] at hAn
  rw [rieszDualOpMatrix_eq_weightedMeanDualOpMatrix hq A]
  refine (tendsto_weightedMeanDualOpMatrix (rieszU_ne_zero hq) (rieszV_ne_zero hq) hAn k).congr
    fun m ↦ ?_
  congr 1
  · exact riesz_diag_mul hq (A n k) k
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact riesz_subdiag_mul hq (A n j) (Nat.zero_lt_of_lt (Finset.mem_Ico.1 hj).1)

/-- Any matrix `B` satisfying the columnwise limit condition under `∀ n, A n ∈ (bv(R))^β` agrees
with `rieszDualOpMatrix 𝕜 q A`. -/
theorem eq_rieszDualOpMatrix_of_tendsto {𝕜 : Type*} [RCLike 𝕜] {q : ℕ → ℝ}
    (hq : ∀ k, 0 < q k) {A B : ℕ → ℕ → 𝕜}
    (hA : ∀ n, A n ∈ betaDual {x : ℕ → 𝕜 | memBvRSeq 𝕜 q x})
    (hB : ∀ n k, Tendsto (fun m ↦ ((rieszWeights q k / q k : ℝ) : 𝕜) * A n k +
      ∑ j ∈ Finset.Ico (k + 1) (m + 1), A n j) atTop (𝓝 (B n k))) (n k : ℕ) :
    B n k = rieszDualOpMatrix 𝕜 q A n k :=
  tendsto_nhds_unique (hB n k) (tendsto_rieszDualOpMatrix hq (hA n) k)

/-- **Relational characterization of `(bv(R) : Y)`**: for any sequence space `Y` and any matrix
`B` giving the columnwise limits `B_{nk} = lim_{m → ∞} ((Q_k / q_k) A_{nk} + ∑_{j=k+1}^m A_{nj})`
whenever each row of `A` lies in `(bv(R))^β`, `A ∈ (bv(R) : Y)` iff every row of `A` lies in
`(bv(R))^β` and `B ∈ (ℓ₁ : Y)`. -/
theorem memMatrixClass_bvR_left_iff {𝕜 : Type*} [RCLike 𝕜] {q : ℕ → ℝ}
    (hq : ∀ k, 0 < q k) {A B : ℕ → ℕ → 𝕜} (Y : Set (ℕ → 𝕜))
    (hB : (∀ n, A n ∈ betaDual {x : ℕ → 𝕜 | memBvRSeq 𝕜 q x}) →
      ∀ n k, Tendsto (fun m ↦ ((rieszWeights q k / q k : ℝ) : 𝕜) * A n k +
        ∑ j ∈ Finset.Ico (k + 1) (m + 1), A n j) atTop (𝓝 (B n k))) :
    MemMatrixClass A {x : ℕ → 𝕜 | memBvRSeq 𝕜 q x} Y ↔
      (∀ n, A n ∈ betaDual {x : ℕ → 𝕜 | memBvRSeq 𝕜 q x}) ∧
        MemMatrixClass B {x : ℕ → 𝕜 | MemL1Seq x} Y := by
  rw [set_memBvRSeq_eq]
  refine memMatrixClass_bvG_left_iff (rieszU_ne_zero hq) (rieszV_ne_zero hq) Y fun hA n k ↦ ?_
  have hA' : ∀ m, A m ∈ betaDual {x : ℕ → 𝕜 | memBvRSeq 𝕜 q x} := by
    simpa only [set_memBvRSeq_eq] using hA
  refine (hB hA' n k).congr fun m ↦ ?_
  congr 1
  · exact (riesz_diag_mul hq (A n k) k).symm
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact (riesz_subdiag_mul hq (A n j) (Nat.zero_lt_of_lt (Finset.mem_Ico.1 hj).1)).symm

/-- **Canonical characterization of `(bv(R) : Y)`** using `rieszDualOpMatrix 𝕜 q A`. -/
theorem memMatrixClass_bvR_left_iff_rieszDualOpMatrix {𝕜 : Type*} [RCLike 𝕜] {q : ℕ → ℝ}
    (hq : ∀ k, 0 < q k) (A : ℕ → ℕ → 𝕜) (Y : Set (ℕ → 𝕜)) :
    MemMatrixClass A {x : ℕ → 𝕜 | memBvRSeq 𝕜 q x} Y ↔
      (∀ n, A n ∈ betaDual {x : ℕ → 𝕜 | memBvRSeq 𝕜 q x}) ∧
        MemMatrixClass (rieszDualOpMatrix 𝕜 q A) {x : ℕ → 𝕜 | MemL1Seq x} Y :=
  memMatrixClass_bvR_left_iff hq Y fun hA n k ↦ tendsto_rieszDualOpMatrix hq (hA n) k

end MatrixClassBvRLeft

/-! ### Section 5: Matrix Class `(Y : bv(R))` -/

section MatrixClassBvRRight

/-- Row `0` formula for the composite target matrix `W = Σ * A`: `W_{0, k} = A_{0, k}`. -/
theorem triMatrixMul_rieszSigmaMatrix_zero {𝕜 : Type*} [RCLike 𝕜] {q : ℕ → ℝ}
    (hq : ∀ k, 0 < q k) (A : ℕ → ℕ → 𝕜) (k : ℕ) :
    triMatrixMul (rieszSigmaMatrix 𝕜 q) A 0 k = A 0 k := by
  rw [triMatrixMul_apply, Finset.sum_range_one, rieszSigmaMatrix_zero hq 0]
  simp

/-- Row `n + 1` formula for the composite target matrix `W = Σ * A`:
`W_{n+1, k} = ∑_{j=0}^n (1/Q_{n+1} - 1/Q_n) q_j A_{jk} + (q_{n+1} / Q_{n+1}) A_{n+1, k}`. -/
theorem triMatrixMul_rieszSigmaMatrix_succ {𝕜 : Type*} [RCLike 𝕜] (q : ℕ → ℝ)
    (A : ℕ → ℕ → 𝕜) (n k : ℕ) :
    triMatrixMul (rieszSigmaMatrix 𝕜 q) A (n + 1) k =
      ∑ j ∈ Finset.range (n + 1),
        (((1 / rieszWeights q (n + 1) - 1 / rieszWeights q n) * q j : ℝ) : 𝕜) * A j k +
        ((q (n + 1) / rieszWeights q (n + 1) : ℝ) : 𝕜) * A (n + 1) k := by
  rw [triMatrixMul_apply, Finset.sum_range_succ, rieszSigmaMatrix_succ_apply]
  have hdiag :
      (if n + 1 < n + 1 then
          (((1 / rieszWeights q (n + 1) - 1 / rieszWeights q n) * q (n + 1) : ℝ) : 𝕜)
        else if n + 1 = n + 1 then ((q (n + 1) / rieszWeights q (n + 1) : ℝ) : 𝕜)
        else 0) * A (n + 1) k =
        ((q (n + 1) / rieszWeights q (n + 1) : ℝ) : 𝕜) * A (n + 1) k := by
    simp
  rw [hdiag]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hlt : j < n + 1 := Finset.mem_range.1 hj
  rw [rieszSigmaMatrix_succ_apply]
  simp [hlt]

/-- **Characterization of `(Y : bv(R))`**: for any sequence space `Y`,
`A ∈ (Y : bv(R)) ↔ Σ A ∈ (Y : ℓ₁)`. -/
theorem memMatrixClass_right_bvR_iff {𝕜 : Type*} [RCLike 𝕜] {q : ℕ → ℝ}
    (hq : ∀ k, 0 < q k) (A : ℕ → ℕ → 𝕜) (Y : Set (ℕ → 𝕜)) :
    MemMatrixClass A Y {x : ℕ → 𝕜 | memBvRSeq 𝕜 q x} ↔
      MemMatrixClass (triMatrixMul (rieszSigmaMatrix 𝕜 q) A) Y {x : ℕ → 𝕜 | MemL1Seq x} := by
  rw [set_memBvRSeq_eq, rieszSigmaMatrix_def]
  exact memMatrixClass_right_bvG_iff (rieszU_ne_zero hq) (rieszV_ne_zero hq) A Y

/-- Relational form of `(Y : bv(R))` for any matrix `W` satisfying the explicit row formulas for
`Σ * A`. -/
theorem memMatrixClass_right_bvR_iff_of_eq {𝕜 : Type*} [RCLike 𝕜] {q : ℕ → ℝ}
    (hq : ∀ k, 0 < q k) {A W : ℕ → ℕ → 𝕜} (Y : Set (ℕ → 𝕜))
    (hW0 : ∀ k, W 0 k = A 0 k)
    (hWsucc : ∀ n k, W (n + 1) k =
      ∑ j ∈ Finset.range (n + 1),
        (((1 / rieszWeights q (n + 1) - 1 / rieszWeights q n) * q j : ℝ) : 𝕜) * A j k +
        ((q (n + 1) / rieszWeights q (n + 1) : ℝ) : 𝕜) * A (n + 1) k) :
    MemMatrixClass A Y {x : ℕ → 𝕜 | memBvRSeq 𝕜 q x} ↔
      MemMatrixClass W Y {x : ℕ → 𝕜 | MemL1Seq x} := by
  have hWeq : W = triMatrixMul (rieszSigmaMatrix 𝕜 q) A := by
    ext n k
    cases n with
    | zero => rw [hW0, triMatrixMul_rieszSigmaMatrix_zero hq]
    | succ n => rw [hWsucc, triMatrixMul_rieszSigmaMatrix_succ]
  rw [hWeq]
  exact memMatrixClass_right_bvR_iff hq A Y

end MatrixClassBvRRight

end Papers.arxiv_1403_1720
