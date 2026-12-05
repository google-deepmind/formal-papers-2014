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

public import Papers.arxiv_1403_1720.RieszBV

/-!
# The Cesàro Bounded-Variation Sequence Space `bv(C)` (`arXiv:1403.1720`, §3.1)

This module formalizes Section 3.1 of Murat Kirişci's *The Sequence Space `bv` and Some
Applications* (`arXiv:1403.1720`, `main.tex` lines 292–416) on `BvCSeq`
($bv(C) = (\ell_1)_\Phi$, where $\Phi = \Delta C_1$), obtained by specializing `RieszBV` at
`q := fun _ ↦ 1` using standard Lean axioms only and repairing the source's index and dual-class
typos to exact sharp statements:

1. **Schauder basis `t⁽ᵏ⁾`**: `bvCStepSeq`, `bvCStepSeq_eq_bvRStepSeq`, `bvCSchauderBasis`,
   `bvCToSeqLM_bvCSchauderBasis`, `memBvCSeq_bvCStepSeq`, `bvCSchauderBasis_coord_apply`,
   `hasSum_bvCSchauderBasis`, and `eq_cesaroPhi_bvCToSeqLM_of_hasSum_bvCSchauderBasis`
   (repairing the swapped `n < k` / `n > k` branches for `t⁽ᵏ⁾` to `0` for `n < k`, `k + 1` for
   `n = k`, and `1` for `k < n`).
2. **$\alpha$-dual of `bv(C)`**: `alphaCesaroMatrix`, `mem_alphaDual_bvC_iff_matrix`, the
   explicit `d₁` columnwise `Summable`/`BddAbove` characterization `mem_alphaDual_bvC_iff_d1`,
   and `mem_alphaDual_bvC_iff` (`a ∈ ℓ₁ ∧ ((n + 1) * a_n) ∈ ℓ_∞`).
3. **$\beta$-dual and $\gamma$-dual of `bv(C)`**: `betaCesaroMatrix`,
   `mem_betaDual_bvC_iff_matrix`, the `d₂ ∩ d₃` column-limit/supremum form
   `mem_betaDual_bvC_iff_d2_inter_d3`, `mem_gammaDual_bvC_iff_matrix`, the `d₃` supremum form
   `mem_gammaDual_bvC_iff_d3`, `mem_betaDual_bvC_iff`, and `mem_gammaDual_bvC_iff`.
4. **Matrix class `(bv(C) : Y)`**: both the canonical characterization
   `memMatrixClass_bvC_left_iff_cesaroDualOpMatrix` via `cesaroDualOpMatrix` and the relational
   theorem `memMatrixClass_bvC_left_iff`.
5. **Matrix class `(Y : bv(C))`**: explicit row formulas `triMatrixMul_cesaroPhiMatrix_zero` and
   `triMatrixMul_cesaroPhiMatrix_succ`, `memMatrixClass_right_bvC_iff`, and
   `memMatrixClass_right_bvC_iff_of_eq`.
-/

public section

open Filter Topology
open scoped ENNReal

namespace Papers.arxiv_1403_1720

open SequenceSpace

section CesaroAlgebraHelpers

private lemma cesaro_weight_ratio {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) :
    ((rieszWeights (fun _ : ℕ ↦ (1 : ℝ)) n / (fun _ : ℕ ↦ (1 : ℝ)) n : ℝ) : 𝕜) =
      (n + 1 : 𝕜) := by
  rw [rieszWeights_const_one]
  push_cast
  simp

private lemma set_memBvCSeq_eq {𝕜 : Type*} [RCLike 𝕜] :
    {x : ℕ → 𝕜 | memBvCSeq 𝕜 x} = {x : ℕ → 𝕜 | memBvRSeq 𝕜 (fun _ ↦ 1) x} := by
  ext x
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, memBvCSeq_def, cesaroMatrix_def, ← memBvRSeq_def]

private lemma bvCToSeqLM_eq_bvRToSeqLM {𝕜 : Type*} [RCLike 𝕜] (x : BvCSeq 𝕜) :
    bvCToSeqLM 𝕜 x = bvRToSeqLM 𝕜 cesaroWeights_pos x := by
  ext n
  rw [bvCToSeqLM_apply, bvRToSeqLM_apply, cesaro_weight_ratio]

end CesaroAlgebraHelpers

/-! ### Section 1: Schauder Basis `t⁽ᵏ⁾` of `bv(C)` -/

section SchauderBasisBvC

/-- The `k`-th canonical basis sequence `t⁽ᵏ⁾ = Φ⁻¹ e⁽ᵏ⁾` in `bv(C)`, with coordinates `0` for
`n < k`, `k + 1` for `n = k`, and `1` for `k < n`. -/
def bvCStepSeq (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) : ℕ → 𝕜 :=
  fun n ↦ if n < k then 0 else if n = k then (k + 1 : 𝕜) else 1

theorem bvCStepSeq_def (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) :
    bvCStepSeq 𝕜 k = fun n ↦ if n < k then 0 else if n = k then (k + 1 : 𝕜) else 1 :=
  (rfl)

@[simp]
theorem bvCStepSeq_apply (𝕜 : Type*) [RCLike 𝕜] (k n : ℕ) :
    bvCStepSeq 𝕜 k n = if n < k then 0 else if n = k then (k + 1 : 𝕜) else 1 :=
  (rfl)

theorem bvCStepSeq_eq_zero_of_lt (𝕜 : Type*) [RCLike 𝕜] {k n : ℕ} (h : n < k) :
    bvCStepSeq 𝕜 k n = 0 := by
  simp [h]

theorem bvCStepSeq_self (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) :
    bvCStepSeq 𝕜 k k = (k + 1 : 𝕜) := by
  simp

theorem bvCStepSeq_of_gt (𝕜 : Type*) [RCLike 𝕜] {k n : ℕ} (h : k < n) :
    bvCStepSeq 𝕜 k n = 1 := by
  have h1 : ¬ n < k := by omega
  have h2 : n ≠ k := h.ne'
  simp [h1, h2]

/-- Entrywise identification of `bvCStepSeq` with the `k`-th column of `Φ⁻¹`. -/
theorem bvCStepSeq_eq_cesaroPhiInvMatrix {𝕜 : Type*} [RCLike 𝕜] (k n : ℕ) :
    bvCStepSeq 𝕜 k n = cesaroPhiInvMatrix 𝕜 n k := by
  rw [bvCStepSeq_apply, cesaroPhiInvMatrix_apply]
  by_cases hnk : n < k
  · simp [hnk]
  · by_cases hkn : k = n
    · subst hkn; simp
    · have hnk' : n ≠ k := ne_comm.1 hkn
      simp [hnk, hkn, hnk']

/-- Specialization identity connecting `bvCStepSeq` and `bvRStepSeq`. -/
theorem bvCStepSeq_eq_bvRStepSeq {𝕜 : Type*} [RCLike 𝕜] (k : ℕ) :
    bvCStepSeq 𝕜 k = bvRStepSeq 𝕜 (fun _ ↦ 1) k := by
  ext n
  rw [bvCStepSeq_apply, bvRStepSeq_apply]
  by_cases hnk : n < k
  · simp [hnk]
  · by_cases hneq : n = k
    · subst hneq
      rw [cesaro_weight_ratio]
    · simp [hnk, hneq]

/-- The canonical Schauder basis `{t⁽ᵏ⁾}_{k ∈ ℕ}` of `BvCSeq 𝕜`. -/
noncomputable def bvCSchauderBasis (𝕜 : Type*) [RCLike 𝕜] : SchauderBasis 𝕜 (BvCSeq 𝕜) :=
  bvRSchauderBasis 𝕜 cesaroWeights_pos

theorem bvCSchauderBasis_def (𝕜 : Type*) [RCLike 𝕜] :
    bvCSchauderBasis 𝕜 = bvRSchauderBasis 𝕜 cesaroWeights_pos :=
  (rfl)

@[simp]
theorem bvCToSeqLM_bvCSchauderBasis {𝕜 : Type*} [RCLike 𝕜] (k : ℕ) :
    bvCToSeqLM 𝕜 (bvCSchauderBasis 𝕜 k) = bvCStepSeq 𝕜 k := by
  rw [bvCToSeqLM_eq_bvRToSeqLM, bvCSchauderBasis_def, bvRToSeqLM_bvRSchauderBasis,
    ← bvCStepSeq_eq_bvRStepSeq]

/-- Each basis sequence `bvCStepSeq 𝕜 k` belongs to `bv(C)`. -/
theorem memBvCSeq_bvCStepSeq {𝕜 : Type*} [RCLike 𝕜] (k : ℕ) :
    memBvCSeq 𝕜 (bvCStepSeq 𝕜 k) := by
  rw [← Set.mem_ofPred_eq (p := memBvCSeq 𝕜), set_memBvCSeq_eq, Set.mem_ofPred_eq,
    bvCStepSeq_eq_bvRStepSeq]
  exact memBvRSeq_bvRStepSeq cesaroWeights_pos k

/-- The `k`-th Schauder coordinate of `x ∈ bv(C)` equals `(Φ x)_k`. -/
theorem bvCSchauderBasis_coord_apply {𝕜 : Type*} [RCLike 𝕜] (k : ℕ) (x : BvCSeq 𝕜) :
    (bvCSchauderBasis 𝕜).coord k x =
      matrixTransform (cesaroPhiMatrix 𝕜) (bvCToSeqLM 𝕜 x) k := by
  rw [bvCSchauderBasis_def, cesaroPhiMatrix_def, bvCToSeqLM_eq_bvRToSeqLM]
  exact bvRSchauderBasis_coord_apply cesaroWeights_pos k x

/-- Conditional Schauder expansion `x = ∑_{k=0}^∞ (Φ x)_k • t⁽ᵏ⁾` in `BvCSeq 𝕜`. -/
theorem hasSum_bvCSchauderBasis {𝕜 : Type*} [RCLike 𝕜] (x : BvCSeq 𝕜) :
    HasSum (fun k ↦ (matrixTransform (cesaroPhiMatrix 𝕜) (bvCToSeqLM 𝕜 x) k) •
      bvCSchauderBasis 𝕜 k) x (SummationFilter.conditional ℕ) := by
  simp_rw [cesaroPhiMatrix_def, bvCToSeqLM_eq_bvRToSeqLM, bvCSchauderBasis_def]
  exact hasSum_bvRSchauderBasis cesaroWeights_pos x

/-- Uniqueness of coefficients in the `bvCSchauderBasis` expansion. -/
theorem eq_cesaroPhi_bvCToSeqLM_of_hasSum_bvCSchauderBasis {𝕜 : Type*} [RCLike 𝕜]
    {x : BvCSeq 𝕜} {c : ℕ → 𝕜}
    (hc : HasSum (fun k ↦ c k • bvCSchauderBasis 𝕜 k) x (SummationFilter.conditional ℕ))
    (k : ℕ) :
    c k = matrixTransform (cesaroPhiMatrix 𝕜) (bvCToSeqLM 𝕜 x) k := by
  rw [cesaroPhiMatrix_def, bvCToSeqLM_eq_bvRToSeqLM]
  rw [bvCSchauderBasis_def] at hc
  exact eq_rieszSigma_bvRToSeqLM_of_hasSum_bvRSchauderBasis cesaroWeights_pos hc k

end SchauderBasisBvC

/-! ### Section 2: `α`-Dual of `bv(C)` -/

section AlphaDualBvC

/-- The `α`-dual characterizing matrix `B_{nk} = a_n (Φ⁻¹)_{nk}` for `bv(C)` (`0` for `n < k`,
`(n + 1) a_n` for `k = n`, and `a_n` for `k < n`). -/
def alphaCesaroMatrix (𝕜 : Type*) [RCLike 𝕜] (a : ℕ → 𝕜) : ℕ → ℕ → 𝕜 :=
  fun n k ↦ if n < k then 0 else if k = n then (n + 1 : 𝕜) * a n else a n

theorem alphaCesaroMatrix_def (𝕜 : Type*) [RCLike 𝕜] (a : ℕ → 𝕜) :
    alphaCesaroMatrix 𝕜 a =
      fun (n k : ℕ) ↦ if n < k then 0 else if k = n then (n + 1 : 𝕜) * a n else a n :=
  (rfl)

@[simp]
theorem alphaCesaroMatrix_apply (𝕜 : Type*) [RCLike 𝕜] (a : ℕ → 𝕜) (n k : ℕ) :
    alphaCesaroMatrix 𝕜 a n k =
      if n < k then 0 else if k = n then (n + 1 : 𝕜) * a n else a n :=
  (rfl)

theorem alphaCesaroMatrix_eq_alphaRieszMatrix {𝕜 : Type*} [RCLike 𝕜] (a : ℕ → 𝕜) :
    alphaCesaroMatrix 𝕜 a = alphaRieszMatrix 𝕜 (fun _ ↦ 1) a := by
  ext n k
  rw [alphaCesaroMatrix_apply, alphaRieszMatrix_apply, cesaro_weight_ratio]

/-- Matrix characterization of `(bv(C))^α`:
`a ∈ (bv(C))^α ↔ alphaCesaroMatrix 𝕜 a ∈ (ℓ₁ : ℓ₁)`. -/
theorem mem_alphaDual_bvC_iff_matrix {𝕜 : Type*} [RCLike 𝕜] (a : ℕ → 𝕜) :
    a ∈ alphaDual {x : ℕ → 𝕜 | memBvCSeq 𝕜 x} ↔
      MemMatrixClass (alphaCesaroMatrix 𝕜 a)
        {x : ℕ → 𝕜 | MemL1Seq x} {x : ℕ → 𝕜 | MemL1Seq x} := by
  rw [set_memBvCSeq_eq, alphaCesaroMatrix_eq_alphaRieszMatrix a]
  exact mem_alphaDual_bvR_iff_matrix cesaroWeights_pos a

/-- Explicit columnwise `d₁` characterization of `(bv(C))^α`:
`a ∈ (bv(C))^α` iff each column of `alphaCesaroMatrix 𝕜 a` is absolutely summable and the
column `ℓ₁`-norms are uniformly bounded (`sup_k ∑_n ‖B_{nk}‖ < ∞`). -/
theorem mem_alphaDual_bvC_iff_d1 {𝕜 : Type*} [RCLike 𝕜] (a : ℕ → 𝕜) :
    a ∈ alphaDual {x : ℕ → 𝕜 | memBvCSeq 𝕜 x} ↔
      (∀ k, Summable fun n ↦ ‖alphaCesaroMatrix 𝕜 a n k‖) ∧
        BddAbove (Set.range fun k ↦ ∑' n, ‖alphaCesaroMatrix 𝕜 a n k‖) :=
  (mem_alphaDual_bvC_iff_matrix a).trans (memMatrixClass_l1_l1_iff _)

/-- Explicit sequence characterization of `(bv(C))^α`:
`a ∈ (bv(C))^α ↔ a ∈ ℓ₁ ∧ ((n + 1) * a_n) ∈ ℓ_∞`. -/
theorem mem_alphaDual_bvC_iff {𝕜 : Type*} [RCLike 𝕜] (a : ℕ → 𝕜) :
    a ∈ alphaDual {x : ℕ → 𝕜 | memBvCSeq 𝕜 x} ↔
      MemL1Seq a ∧ MemLInftySeq (fun n ↦ (n + 1 : 𝕜) * a n) := by
  rw [set_memBvCSeq_eq, mem_alphaDual_bvR_iff cesaroWeights_pos a]
  simp only [cesaro_weight_ratio]

end AlphaDualBvC

/-! ### Section 3: `β`-Dual and `γ`-Dual of `bv(C)` -/

section BetaAndGammaDualBvC

/-- The Başar–Altay characterizing matrix `D = B^Φ` for `(bv(C))^β` and `(bv(C))^γ`. -/
def betaCesaroMatrix (𝕜 : Type*) [RCLike 𝕜] (a : ℕ → 𝕜) (n k : ℕ) : 𝕜 :=
  if n < k then 0 else (k + 1 : 𝕜) * a k + ∑ j ∈ Finset.Ico (k + 1) (n + 1), a j

theorem betaCesaroMatrix_def (𝕜 : Type*) [RCLike 𝕜] (a : ℕ → 𝕜) :
    betaCesaroMatrix 𝕜 a = fun (n k : ℕ) ↦
      if n < k then 0 else (k + 1 : 𝕜) * a k + ∑ j ∈ Finset.Ico (k + 1) (n + 1), a j :=
  (rfl)

theorem betaCesaroMatrix_eq_zero_of_lt (𝕜 : Type*) [RCLike 𝕜] (a : ℕ → 𝕜)
    {n k : ℕ} (h : n < k) : betaCesaroMatrix 𝕜 a n k = 0 := by
  simp [betaCesaroMatrix, h]

@[simp]
theorem betaCesaroMatrix_apply (𝕜 : Type*) [RCLike 𝕜] (a : ℕ → 𝕜) (n k : ℕ) :
    betaCesaroMatrix 𝕜 a n k =
      if n < k then 0 else (k + 1 : 𝕜) * a k + ∑ j ∈ Finset.Ico (k + 1) (n + 1), a j :=
  (rfl)

theorem betaCesaroMatrix_eq_betaRieszMatrix {𝕜 : Type*} [RCLike 𝕜] (a : ℕ → 𝕜) :
    betaCesaroMatrix 𝕜 a = betaRieszMatrix 𝕜 (fun _ ↦ 1) a := by
  ext n k
  rw [betaCesaroMatrix_apply, betaRieszMatrix_apply, cesaro_weight_ratio]

/-- Matrix characterization of `(bv(C))^β`:
`a ∈ (bv(C))^β ↔ betaCesaroMatrix 𝕜 a ∈ (ℓ₁ : c)`. -/
theorem mem_betaDual_bvC_iff_matrix {𝕜 : Type*} [RCLike 𝕜] (a : ℕ → 𝕜) :
    a ∈ betaDual {x : ℕ → 𝕜 | memBvCSeq 𝕜 x} ↔
      MemMatrixClass (betaCesaroMatrix 𝕜 a)
        {x : ℕ → 𝕜 | MemL1Seq x} {x : ℕ → 𝕜 | MemConvergentSeq x} := by
  rw [set_memBvCSeq_eq, betaCesaroMatrix_eq_betaRieszMatrix a]
  exact mem_betaDual_bvR_iff_matrix cesaroWeights_pos a

/-- Explicit `d₂ ∩ d₃` characterization of `(bv(C))^β`:
`a ∈ (bv(C))^β` iff every column of `betaCesaroMatrix 𝕜 a` converges (`d₂`) and all entries are
uniformly bounded (`d₃`). -/
theorem mem_betaDual_bvC_iff_d2_inter_d3 {𝕜 : Type*} [RCLike 𝕜] (a : ℕ → 𝕜) :
    a ∈ betaDual {x : ℕ → 𝕜 | memBvCSeq 𝕜 x} ↔
      (∀ k, MemConvergentSeq fun n ↦ betaCesaroMatrix 𝕜 a n k) ∧
        BddAbove (Set.range fun p : ℕ × ℕ ↦ ‖betaCesaroMatrix 𝕜 a p.1 p.2‖) :=
  (mem_betaDual_bvC_iff_matrix a).trans ((memMatrixClass_l1_c_iff _).trans and_comm)

/-- Matrix characterization of `(bv(C))^γ`:
`a ∈ (bv(C))^γ ↔ betaCesaroMatrix 𝕜 a ∈ (ℓ₁ : ℓ_∞)`. -/
theorem mem_gammaDual_bvC_iff_matrix {𝕜 : Type*} [RCLike 𝕜] (a : ℕ → 𝕜) :
    a ∈ gammaDual {x : ℕ → 𝕜 | memBvCSeq 𝕜 x} ↔
      MemMatrixClass (betaCesaroMatrix 𝕜 a)
        {x : ℕ → 𝕜 | MemL1Seq x} {x : ℕ → 𝕜 | MemLInftySeq x} := by
  rw [set_memBvCSeq_eq, betaCesaroMatrix_eq_betaRieszMatrix a]
  exact mem_gammaDual_bvR_iff_matrix cesaroWeights_pos a

/-- Explicit `d₃` characterization of `(bv(C))^γ`:
`a ∈ (bv(C))^γ` iff the entries of `betaCesaroMatrix 𝕜 a` are uniformly bounded. -/
theorem mem_gammaDual_bvC_iff_d3 {𝕜 : Type*} [RCLike 𝕜] (a : ℕ → 𝕜) :
    a ∈ gammaDual {x : ℕ → 𝕜 | memBvCSeq 𝕜 x} ↔
      BddAbove (Set.range fun p : ℕ × ℕ ↦ ‖betaCesaroMatrix 𝕜 a p.1 p.2‖) :=
  (mem_gammaDual_bvC_iff_matrix a).trans (memMatrixClass_l1_lInfty_iff _)

/-- Explicit sequence characterization of `(bv(C))^γ`:
`a ∈ (bv(C))^γ ↔ a ∈ bs ∧ ((n + 1) * a_n) ∈ ℓ_∞`. -/
theorem mem_gammaDual_bvC_iff {𝕜 : Type*} [RCLike 𝕜] (a : ℕ → 𝕜) :
    a ∈ gammaDual {x : ℕ → 𝕜 | memBvCSeq 𝕜 x} ↔
      MemBSSeq a ∧ MemLInftySeq (fun n ↦ (n + 1 : 𝕜) * a n) := by
  rw [set_memBvCSeq_eq, mem_gammaDual_bvR_iff cesaroWeights_pos a]
  simp only [cesaro_weight_ratio]

/-- Explicit sequence characterization of `(bv(C))^β`:
`a ∈ (bv(C))^β ↔ a ∈ cs ∧ ((n + 1) * a_n) ∈ ℓ_∞`. -/
theorem mem_betaDual_bvC_iff {𝕜 : Type*} [RCLike 𝕜] (a : ℕ → 𝕜) :
    a ∈ betaDual {x : ℕ → 𝕜 | memBvCSeq 𝕜 x} ↔
      MemCSSeq a ∧ MemLInftySeq (fun n ↦ (n + 1 : 𝕜) * a n) := by
  rw [set_memBvCSeq_eq, mem_betaDual_bvR_iff cesaroWeights_pos a]
  simp only [cesaro_weight_ratio]

end BetaAndGammaDualBvC

/-! ### Section 4: Matrix Class `(bv(C) : Y)` -/

section MatrixClassBvCLeft

/-- Canonical operator matrix `E = cesaroDualOpMatrix 𝕜 A` associated with `A ∈ (bv(C) : Y)`:
`E_{nk} = (k + 1) A_{nk} + ∑_{j=0}^∞ A_{n, k+1+j}`. -/
noncomputable def cesaroDualOpMatrix (𝕜 : Type*) [RCLike 𝕜] (A : ℕ → ℕ → 𝕜) : ℕ → ℕ → 𝕜 :=
  fun n k ↦ (k + 1 : 𝕜) * A n k + seriesLim fun j ↦ A n (k + 1 + j)

theorem cesaroDualOpMatrix_def (𝕜 : Type*) [RCLike 𝕜] (A : ℕ → ℕ → 𝕜) :
    cesaroDualOpMatrix 𝕜 A =
      fun (n k : ℕ) ↦ (k + 1 : 𝕜) * A n k + seriesLim fun j ↦ A n (k + 1 + j) :=
  (rfl)

@[simp]
theorem cesaroDualOpMatrix_apply (𝕜 : Type*) [RCLike 𝕜] (A : ℕ → ℕ → 𝕜) (n k : ℕ) :
    cesaroDualOpMatrix 𝕜 A n k =
      (k + 1 : 𝕜) * A n k + seriesLim fun j ↦ A n (k + 1 + j) :=
  (rfl)

theorem cesaroDualOpMatrix_eq_rieszDualOpMatrix {𝕜 : Type*} [RCLike 𝕜] (A : ℕ → ℕ → 𝕜) :
    cesaroDualOpMatrix 𝕜 A = rieszDualOpMatrix 𝕜 (fun _ ↦ 1) A := by
  ext n k
  rw [cesaroDualOpMatrix_apply, rieszDualOpMatrix_apply, cesaro_weight_ratio]

/-- Whenever `A n ∈ (bv(C))^β`, the columnwise partial sums converge to
`cesaroDualOpMatrix 𝕜 A n k`. -/
theorem tendsto_cesaroDualOpMatrix {𝕜 : Type*} [RCLike 𝕜] {A : ℕ → ℕ → 𝕜} {n : ℕ}
    (hAn : A n ∈ betaDual {x : ℕ → 𝕜 | memBvCSeq 𝕜 x}) (k : ℕ) :
    Tendsto (fun m ↦ (k + 1 : 𝕜) * A n k + ∑ j ∈ Finset.Ico (k + 1) (m + 1), A n j)
      atTop (𝓝 (cesaroDualOpMatrix 𝕜 A n k)) := by
  rw [set_memBvCSeq_eq] at hAn
  rw [cesaroDualOpMatrix_eq_rieszDualOpMatrix]
  simpa only [cesaro_weight_ratio] using tendsto_rieszDualOpMatrix cesaroWeights_pos hAn k

/-- Any matrix `E` satisfying the columnwise limit condition under `∀ n, A n ∈ (bv(C))^β` agrees
with `cesaroDualOpMatrix 𝕜 A`. -/
theorem eq_cesaroDualOpMatrix_of_tendsto {𝕜 : Type*} [RCLike 𝕜] {A E : ℕ → ℕ → 𝕜}
    (hA : ∀ n, A n ∈ betaDual {x : ℕ → 𝕜 | memBvCSeq 𝕜 x})
    (hE : ∀ (n k : ℕ), Tendsto (fun m ↦ (k + 1 : 𝕜) * A n k +
      ∑ j ∈ Finset.Ico (k + 1) (m + 1), A n j) atTop (𝓝 (E n k))) (n k : ℕ) :
    E n k = cesaroDualOpMatrix 𝕜 A n k :=
  tendsto_nhds_unique (hE n k) (tendsto_cesaroDualOpMatrix (hA n) k)

/-- **Relational characterization of `(bv(C) : Y)`**: for any sequence space `Y` and any matrix
`E` giving the columnwise limits `E_{nk} = lim_{m → ∞} ((k + 1) A_{nk} + ∑_{j=k+1}^m A_{nj})`
whenever each row of `A` lies in `(bv(C))^β`, `A ∈ (bv(C) : Y)` iff every row of `A` lies in
`(bv(C))^β` and `E ∈ (ℓ₁ : Y)`. -/
theorem memMatrixClass_bvC_left_iff {𝕜 : Type*} [RCLike 𝕜] {A E : ℕ → ℕ → 𝕜}
    (Y : Set (ℕ → 𝕜))
    (hE : (∀ n, A n ∈ betaDual {x : ℕ → 𝕜 | memBvCSeq 𝕜 x}) →
      ∀ (n k : ℕ), Tendsto (fun m ↦ (k + 1 : 𝕜) * A n k +
        ∑ j ∈ Finset.Ico (k + 1) (m + 1), A n j) atTop (𝓝 (E n k))) :
    MemMatrixClass A {x : ℕ → 𝕜 | memBvCSeq 𝕜 x} Y ↔
      (∀ n, A n ∈ betaDual {x : ℕ → 𝕜 | memBvCSeq 𝕜 x}) ∧
        MemMatrixClass E {x : ℕ → 𝕜 | MemL1Seq x} Y := by
  rw [set_memBvCSeq_eq]
  refine memMatrixClass_bvR_left_iff cesaroWeights_pos Y fun hA n k ↦ ?_
  have hA' : ∀ m, A m ∈ betaDual {x : ℕ → 𝕜 | memBvCSeq 𝕜 x} := by
    simpa only [set_memBvCSeq_eq] using hA
  simpa only [cesaro_weight_ratio] using hE hA' n k

/-- **Canonical characterization of `(bv(C) : Y)`** using `cesaroDualOpMatrix 𝕜 A`. -/
theorem memMatrixClass_bvC_left_iff_cesaroDualOpMatrix {𝕜 : Type*} [RCLike 𝕜]
    (A : ℕ → ℕ → 𝕜) (Y : Set (ℕ → 𝕜)) :
    MemMatrixClass A {x : ℕ → 𝕜 | memBvCSeq 𝕜 x} Y ↔
      (∀ n, A n ∈ betaDual {x : ℕ → 𝕜 | memBvCSeq 𝕜 x}) ∧
        MemMatrixClass (cesaroDualOpMatrix 𝕜 A) {x : ℕ → 𝕜 | MemL1Seq x} Y :=
  memMatrixClass_bvC_left_iff Y fun hA n k ↦ tendsto_cesaroDualOpMatrix (hA n) k

end MatrixClassBvCLeft

/-! ### Section 5: Matrix Class `(Y : bv(C))` -/

section MatrixClassBvCRight

/-- Row `0` formula for the composite target matrix `F = Φ * A`: `F_{0, k} = A_{0, k}`. -/
theorem triMatrixMul_cesaroPhiMatrix_zero {𝕜 : Type*} [RCLike 𝕜]
    (A : ℕ → ℕ → 𝕜) (k : ℕ) :
    triMatrixMul (cesaroPhiMatrix 𝕜) A 0 k = A 0 k := by
  rw [cesaroPhiMatrix_def]
  exact triMatrixMul_rieszSigmaMatrix_zero cesaroWeights_pos A k

/-- Row `n + 1` formula for the composite target matrix `F = Φ * A`:
`F_{n+1, k} = (n + 2)⁻¹ A_{n+1, k} - ((n + 1)(n + 2))⁻¹ ∑_{j=0}^n A_{jk}`. -/
theorem triMatrixMul_cesaroPhiMatrix_succ {𝕜 : Type*} [RCLike 𝕜]
    (A : ℕ → ℕ → 𝕜) (n k : ℕ) :
    triMatrixMul (cesaroPhiMatrix 𝕜) A (n + 1) k =
      (n + 2 : 𝕜)⁻¹ * A (n + 1) k -
        ((n + 1 : 𝕜) * (n + 2 : 𝕜))⁻¹ * ∑ j ∈ Finset.range (n + 1), A j k := by
  rw [cesaroPhiMatrix_def, triMatrixMul_rieszSigmaMatrix_succ]
  have hdiag : ((1 / rieszWeights (fun _ : ℕ ↦ (1 : ℝ)) (n + 1) : ℝ) : 𝕜) = (n + 2 : 𝕜)⁻¹ := by
    rw [rieszWeights_const_one]
    push_cast
    rw [one_div, add_assoc]
    norm_num
  have hsub :
      (((1 / rieszWeights (fun _ : ℕ ↦ (1 : ℝ)) (n + 1) -
        1 / rieszWeights (fun _ : ℕ ↦ (1 : ℝ)) n) * (1 : ℝ) : ℝ) : 𝕜) =
      -((n + 1 : 𝕜) * (n + 2 : 𝕜))⁻¹ := by
    rw [rieszWeights_const_one, rieszWeights_const_one]
    have hcalc : (1 / (((n + 1 : ℕ) : ℝ) + 1) - 1 / ((n : ℝ) + 1)) * 1 =
        -(((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹ := by
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hn2 : (((n + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    rw [hcalc]
    push_cast
    ring
  simp_rw [hsub, ← Finset.mul_sum, hdiag]
  ring

/-- **Characterization of `(Y : bv(C))`**: for any sequence space `Y`,
`A ∈ (Y : bv(C)) ↔ Φ A ∈ (Y : ℓ₁)`. -/
theorem memMatrixClass_right_bvC_iff {𝕜 : Type*} [RCLike 𝕜]
    (A : ℕ → ℕ → 𝕜) (Y : Set (ℕ → 𝕜)) :
    MemMatrixClass A Y {x : ℕ → 𝕜 | memBvCSeq 𝕜 x} ↔
      MemMatrixClass (triMatrixMul (cesaroPhiMatrix 𝕜) A) Y {x : ℕ → 𝕜 | MemL1Seq x} := by
  rw [set_memBvCSeq_eq, cesaroPhiMatrix_def]
  exact memMatrixClass_right_bvR_iff cesaroWeights_pos A Y

/-- Relational form of `(Y : bv(C))` for any matrix `F` satisfying the explicit row formulas for
`Φ * A`. -/
theorem memMatrixClass_right_bvC_iff_of_eq {𝕜 : Type*} [RCLike 𝕜]
    {A F : ℕ → ℕ → 𝕜} (Y : Set (ℕ → 𝕜))
    (hF0 : ∀ k, F 0 k = A 0 k)
    (hFsucc : ∀ n k, F (n + 1) k =
      (n + 2 : 𝕜)⁻¹ * A (n + 1) k -
        ((n + 1 : 𝕜) * (n + 2 : 𝕜))⁻¹ * ∑ j ∈ Finset.range (n + 1), A j k) :
    MemMatrixClass A Y {x : ℕ → 𝕜 | memBvCSeq 𝕜 x} ↔
      MemMatrixClass F Y {x : ℕ → 𝕜 | MemL1Seq x} := by
  have hFeq : F = triMatrixMul (cesaroPhiMatrix 𝕜) A := by
    ext n k
    cases n with
    | zero => rw [hF0, triMatrixMul_cesaroPhiMatrix_zero]
    | succ n => rw [hFsucc, triMatrixMul_cesaroPhiMatrix_succ]
  rw [hFeq]
  exact memMatrixClass_right_bvC_iff A Y

end MatrixClassBvCRight

end Papers.arxiv_1403_1720
