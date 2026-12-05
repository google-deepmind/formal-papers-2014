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

public import Papers.arxiv_1403_1720.Defs
public import Papers.arxiv_1403_1720.WellKnown

/-!
# The Generalized Weighted-Mean Sequence Space `bv(G)` (`arXiv:1403.1720`, §3.2)

This module formalizes Section 3.2 of Murat Kirişci's *The Sequence Space `bv` and Some
Applications* (`arXiv:1403.1720`, `main.tex` lines 419–493) on `BvGSeq`
($bv(G) = (\ell_1)_\Gamma$, where $\Gamma = \Delta G(u, v)$), using standard Lean axioms only and
repairing the source's index and dual-class typos to exact sharp statements:

1. **Schauder basis `s⁽ᵏ⁾`**: `bvGStepSeq`, `bvGSchauderBasis`, `bvGToSeqLM_bvGSchauderBasis`,
   `bvGSchauderBasis_coord_apply`, and `hasSum_bvGSchauderBasis` (repairing `1 < k < n` and
   `u_k, u_{k-1}` in Theorem `basisweighted` to `k < n` and `u_n, u_{n-1}`).
2. **$\alpha$-dual of `bv(G)`**: `alphaWeightedMatrix`, `mem_alphaDual_bvG_iff_matrix`, and
   `mem_alphaDual_bvG_iff` (repairing `1 ≤ k < n` and `u_k, v_k` in Theorem `alphaweighted` to
   `k < n` and `u_n, v_n`, and repairing the $(\ell_1 : \ell_1)$ column-sum condition).
3. **$\beta$-dual and $\gamma$-dual of `bv(G)`**: `betaWeightedMatrix`,
   `mem_betaDual_bvG_iff_matrix`, `mem_betaDual_bvG_iff`, `mem_gammaDual_bvG_iff_matrix`, and
   `mem_gammaDual_bvG_iff` (repairing the swapped $\ell_1$/$c$/$\ell_\infty$ membership conditions
   to `(a_n / (u_n v_n)) ∈ ℓ_∞` paired with `cs` for `β`-dual and `bs` for `γ`-dual).
4. **Matrix class `(bv(G) : Y)`**: both the relational theorem `memMatrixClass_bvG_left_iff`
   and its canonical specialization `memMatrixClass_bvG_left_iff_weightedMeanDualOpMatrix` via
   `weightedMeanDualOpMatrix`.
5. **Matrix class `(Y : bv(G))`**: explicit row formulas `triMatrixMul_gammaMatrix_zero` and
   `triMatrixMul_gammaMatrix_succ`, and `memMatrixClass_right_bvG_iff`.
-/

public section

open Filter Topology
open scoped ENNReal

namespace Papers.arxiv_1403_1720

open SequenceSpace

/-! ### Section 1: Schauder Basis `s⁽ᵏ⁾` of `bv(G)` -/

section SchauderBasisBvG

/-- The `k`-th canonical basis sequence `s⁽ᵏ⁾ = Γ⁻¹ e⁽ᵏ⁾` in `bv(G)`, with coordinates `0` for
`n < k`, `(u n * v n)⁻¹` for `n = k`, and `(v n)⁻¹ * ((u n)⁻¹ - (u (n - 1))⁻¹)` for `k < n`. -/
def bvGStepSeq {𝕜 : Type*} [DivisionRing 𝕜] (u v : ℕ → 𝕜) (k : ℕ) : ℕ → 𝕜 :=
  fun n ↦ gammaInvMatrix u v n k

theorem bvGStepSeq_def {𝕜 : Type*} [DivisionRing 𝕜] (u v : ℕ → 𝕜) (k : ℕ) :
    bvGStepSeq u v k = fun n ↦ gammaInvMatrix u v n k := (rfl)

theorem bvGStepSeq_eq_gammaInvMatrix {𝕜 : Type*} [DivisionRing 𝕜] (u v : ℕ → 𝕜) (k n : ℕ) :
    bvGStepSeq u v k n = gammaInvMatrix u v n k := (rfl)

@[simp]
theorem bvGStepSeq_apply {𝕜 : Type*} [DivisionRing 𝕜] (u v : ℕ → 𝕜) (k n : ℕ) :
    bvGStepSeq u v k n =
      if n < k then 0
      else if k = n then (u n * v n)⁻¹
      else (v n)⁻¹ * ((u n)⁻¹ - (u (n - 1))⁻¹) :=
  gammaInvMatrix_apply u v n k

theorem bvGStepSeq_eq_zero_of_lt {𝕜 : Type*} [DivisionRing 𝕜] (u v : ℕ → 𝕜)
    {k n : ℕ} (h : n < k) : bvGStepSeq u v k n = 0 :=
  gammaInvMatrix_eq_zero_of_lt u v h

theorem bvGStepSeq_self {𝕜 : Type*} [DivisionRing 𝕜] (u v : ℕ → 𝕜) (k : ℕ) :
    bvGStepSeq u v k k = (u k * v k)⁻¹ :=
  gammaInvMatrix_diag u v k

theorem bvGStepSeq_of_gt {𝕜 : Type*} [DivisionRing 𝕜] (u v : ℕ → 𝕜)
    {k n : ℕ} (h : k < n) :
    bvGStepSeq u v k n = (v n)⁻¹ * ((u n)⁻¹ - (u (n - 1))⁻¹) :=
  gammaInvMatrix_of_gt u v h

/-- Applying `Γ⁻¹` to the `k`-th unit sequence `unitSeq k` gives `bvGStepSeq u v k`. -/
theorem matrixTransform_gammaInvMatrix_unitSeq {𝕜 : Type*} [DivisionRing 𝕜]
    [TopologicalSpace 𝕜] [T2Space 𝕜] (u v : ℕ → 𝕜) (k : ℕ) :
    matrixTransform (gammaInvMatrix u v) (unitSeq k) = bvGStepSeq u v k := by
  rw [matrixTransform_unitSeq]
  rfl

/-- The canonical Schauder basis `{s⁽ᵏ⁾}_{k ∈ ℕ}` of `BvGSeq u v hu hv`. -/
noncomputable def bvGSchauderBasis {𝕜 : Type*} [RCLike 𝕜] {u v : ℕ → 𝕜}
    (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0) :
    SchauderBasis 𝕜 (BvGSeq u v hu hv) :=
  matrixDomainSchauderBasis (isTriangleMatrix_gammaMatrix hu hv) (lpToSeqLM 𝕜 1)
    (lp.unconditionalBasis ENNReal.one_ne_top).toSchauderBasis

@[simp]
theorem bvGToSeqLM_bvGSchauderBasis {𝕜 : Type*} [RCLike 𝕜] {u v : ℕ → 𝕜}
    (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0) (k : ℕ) :
    bvGToSeqLM hu hv (bvGSchauderBasis hu hv k) = bvGStepSeq u v k := by
  rw [bvGToSeqLM_def, bvGSchauderBasis, matrixDomainToSeqLM_matrixDomainSchauderBasis,
    triMatrixInv_gammaMatrix hu hv]
  have hunit :
      lpToSeqLM 𝕜 1 ((lp.unconditionalBasis ENNReal.one_ne_top).toSchauderBasis k) =
        unitSeq k := by
    ext n
    simp [lpToSeqLM_apply, lp.single_apply, Pi.single_apply, unitSeq_apply]
  rw [hunit, matrixTransform_gammaInvMatrix_unitSeq]

/-- Each basis sequence `bvGStepSeq u v k` belongs to `bv(G)`. -/
theorem memBvGSeq_bvGStepSeq {𝕜 : Type*} [RCLike 𝕜] {u v : ℕ → 𝕜}
    (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0) (k : ℕ) :
    memBvGSeq u v (bvGStepSeq u v k) := by
  rw [← Set.mem_ofPred_eq (p := memBvGSeq u v), ← range_bvGToSeqLM hu hv]
  exact ⟨bvGSchauderBasis hu hv k, bvGToSeqLM_bvGSchauderBasis hu hv k⟩

/-- The `k`-th Schauder coordinate of `x ∈ bv(G)` equals `(Γ x)_k`. -/
theorem bvGSchauderBasis_coord_apply {𝕜 : Type*} [RCLike 𝕜] {u v : ℕ → 𝕜}
    (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0) (k : ℕ) (x : BvGSeq u v hu hv) :
    (bvGSchauderBasis hu hv).coord k x =
      matrixTransform (gammaMatrix u v) (bvGToSeqLM hu hv x) k := by
  rw [bvGSchauderBasis, matrixDomainSchauderBasis_coord_apply,
    matrixTransform_gammaMatrix_bvGToSeqLM]
  simp [lpToSeqLM_apply]

/-- Conditional Schauder expansion `x = ∑_{k=0}^∞ (Γ x)_k • s⁽ᵏ⁾` in `BvGSeq u v hu hv`. -/
theorem hasSum_bvGSchauderBasis {𝕜 : Type*} [RCLike 𝕜] {u v : ℕ → 𝕜}
    (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0) (x : BvGSeq u v hu hv) :
    HasSum (fun k ↦ (matrixTransform (gammaMatrix u v) (bvGToSeqLM hu hv x) k) •
      bvGSchauderBasis hu hv k) x (SummationFilter.conditional ℕ) := by
  simpa only [← bvGSchauderBasis_coord_apply hu hv _ x] using
    (bvGSchauderBasis hu hv).expansion x

/-- Uniqueness of coefficients in the `bvGSchauderBasis` expansion. -/
theorem eq_gamma_bvGToSeqLM_of_hasSum_bvGSchauderBasis {𝕜 : Type*} [RCLike 𝕜] {u v : ℕ → 𝕜}
    (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0) {x : BvGSeq u v hu hv} {c : ℕ → 𝕜}
    (hc : HasSum (fun k ↦ c k • bvGSchauderBasis hu hv k) x (SummationFilter.conditional ℕ))
    (k : ℕ) :
    c k = matrixTransform (gammaMatrix u v) (bvGToSeqLM hu hv x) k := by
  rw [← bvGSchauderBasis_coord_apply hu hv k x]
  exact ((bvGSchauderBasis hu hv).coord_eq_of_hasSum hc k).symm

end SchauderBasisBvG

/-! ### Section 2: `α`-Dual of `bv(G)` -/

section AlphaDualBvG

/-- The `α`-dual characterizing matrix `H_{nk} = a_n (Γ⁻¹)_{nk}` for `bv(G)` (`0` for `n < k`,
`a_n / (u_n v_n)` for `n = k`, and `(a_n / v_n) (1 / u_n - 1 / u_{n - 1})` for `k < n`). -/
def alphaWeightedMatrix {𝕜 : Type*} [DivisionRing 𝕜] (u v a : ℕ → 𝕜) : ℕ → ℕ → 𝕜 :=
  fun n k ↦ a n * gammaInvMatrix u v n k

theorem alphaWeightedMatrix_def {𝕜 : Type*} [DivisionRing 𝕜] (u v a : ℕ → 𝕜) :
    alphaWeightedMatrix u v a = fun n k ↦ a n * gammaInvMatrix u v n k := (rfl)

theorem alphaWeightedMatrix_eq_mul_gammaInvMatrix {𝕜 : Type*} [DivisionRing 𝕜]
    (u v a : ℕ → 𝕜) (n k : ℕ) :
    alphaWeightedMatrix u v a n k = a n * gammaInvMatrix u v n k := (rfl)

@[simp]
theorem alphaWeightedMatrix_apply {𝕜 : Type*} [DivisionRing 𝕜]
    (u v a : ℕ → 𝕜) (n k : ℕ) :
    alphaWeightedMatrix u v a n k =
      if n < k then 0
      else if k = n then a n / (u n * v n)
      else a n / v n * ((u n)⁻¹ - (u (n - 1))⁻¹) := by
  rw [alphaWeightedMatrix_eq_mul_gammaInvMatrix, gammaInvMatrix_apply]
  split_ifs
  · rw [mul_zero]
  · rw [div_eq_mul_inv]
  · rw [← mul_assoc, div_eq_mul_inv]

private lemma alphaWeightedMatrix_eq_basarAltayAMatrix {𝕜 : Type*} [RCLike 𝕜] {u v : ℕ → 𝕜}
    (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0) (a : ℕ → 𝕜) :
    alphaWeightedMatrix u v a = basarAltayAMatrix a (gammaMatrix u v) := by
  ext n k
  rw [alphaWeightedMatrix_eq_mul_gammaInvMatrix, basarAltayAMatrix_apply,
    triMatrixInv_gammaMatrix hu hv]
  by_cases hkn : k ≤ n
  · simp [hkn]
  · have hnk : n < k := Nat.lt_of_not_le hkn
    simp [hkn, hnk]

/-- Matrix characterization of `(bv(G))^α`:
`a ∈ (bv(G))^α ↔ alphaWeightedMatrix u v a ∈ (ℓ₁ : ℓ₁)`. -/
theorem mem_alphaDual_bvG_iff_matrix {𝕜 : Type*} [RCLike 𝕜] {u v : ℕ → 𝕜}
    (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0) (a : ℕ → 𝕜) :
    a ∈ alphaDual {x : ℕ → 𝕜 | memBvGSeq u v x} ↔
      MemMatrixClass (alphaWeightedMatrix u v a)
        {x : ℕ → 𝕜 | MemL1Seq x} {x : ℕ → 𝕜 | MemL1Seq x} := by
  have hset : {x : ℕ → 𝕜 | memBvGSeq u v x} =
      matrixDomain (gammaMatrix u v) {y : ℕ → 𝕜 | MemL1Seq y} :=
    Set.ext (memBvGSeq_iff_mem_matrixDomain_gamma u v)
  rw [hset, alphaDual_matrixDomain_eq (isTriangleMatrix_gammaMatrix hu hv), Set.mem_ofPred_eq,
    ← alphaWeightedMatrix_eq_basarAltayAMatrix hu hv a]

/-- Explicit sequence characterization of `(bv(G))^α`: `a ∈ (bv(G))^α` iff
`(a_n / (u_n v_n)) ∈ ℓ_∞` and `((a_{n + 1} / v_{n + 1}) (1 / u_{n + 1} - 1 / u_n)) ∈ ℓ₁`. -/
theorem mem_alphaDual_bvG_iff {𝕜 : Type*} [RCLike 𝕜] {u v : ℕ → 𝕜}
    (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0) (a : ℕ → 𝕜) :
    a ∈ alphaDual {x : ℕ → 𝕜 | memBvGSeq u v x} ↔
      MemLInftySeq (fun n ↦ a n / (u n * v n)) ∧
        MemL1Seq (fun n ↦ a (n + 1) / v (n + 1) * ((u (n + 1))⁻¹ - (u n)⁻¹)) := by
  rw [mem_alphaDual_bvG_iff_matrix hu hv a, memMatrixClass_l1_l1_iff]
  let c : ℕ → 𝕜 := fun n ↦ a n / (u n * v n)
  let d : ℕ → 𝕜 := fun n ↦ a (n + 1) / v (n + 1) * ((u (n + 1))⁻¹ - (u n)⁻¹)
  have htail (k m : ℕ) :
      alphaWeightedMatrix u v a (m + (k + 1)) k = d (m + k) := by
    have h1 : ¬ m + (k + 1) < k := by omega
    have h2 : k ≠ m + (k + 1) := by omega
    have h3 : m + (k + 1) - 1 = m + k := by omega
    rw [alphaWeightedMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim), h3]
    simp [d, add_assoc]
  have hpref_sum (k : ℕ) :
      ∑ n ∈ Finset.range (k + 1), ‖alphaWeightedMatrix u v a n k‖ = ‖c k‖ := by
    rw [Finset.sum_eq_single k]
    · simp [c]
    · intro n hn hnk
      have hlt : n < k := lt_of_le_of_ne (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)) hnk
      simp [hlt]
    · intro hk
      exact (hk (Finset.mem_range.2 (Nat.lt_succ_self k))).elim
  constructor
  · rintro ⟨hsum, M, hM⟩
    have h0 : Summable fun m ↦ ‖alphaWeightedMatrix u v a (m + (0 + 1)) 0‖ :=
      (summable_nat_add_iff (0 + 1)).2 (hsum 0)
    have hd : MemL1Seq d :=
      (memL1Seq_def d).2 <| by simpa only [htail 0, add_zero] using h0
    refine ⟨?_, hd⟩
    refine (memLInftySeq_def c).2 ⟨M, Set.forall_mem_range.2 fun k ↦ ?_⟩
    calc ‖c k‖ = ‖alphaWeightedMatrix u v a k k‖ := by simp [c]
      _ ≤ ∑' n, ‖alphaWeightedMatrix u v a n k‖ := (hsum k).le_tsum k fun _ _ ↦ norm_nonneg _
      _ ≤ M := hM ⟨k, rfl⟩
  · rintro ⟨hc, hd⟩
    obtain ⟨M, hM⟩ := (memLInftySeq_def c).1 hc
    have hd_sum : Summable fun m ↦ ‖d m‖ := (memL1Seq_def d).1 hd
    have hsum (k : ℕ) : Summable fun n ↦ ‖alphaWeightedMatrix u v a n k‖ := by
      rw [← summable_nat_add_iff (k + 1)]
      simpa only [htail k] using (summable_nat_add_iff k).2 hd_sum
    refine ⟨hsum, M + ∑' m, ‖d m‖, Set.forall_mem_range.2 fun k ↦ ?_⟩
    have hsplit := (hsum k).sum_add_tsum_nat_add (k + 1)
    rw [hpref_sum k] at hsplit
    have htail_le : ∑' m, ‖alphaWeightedMatrix u v a (m + (k + 1)) k‖ ≤ ∑' m, ‖d m‖ := by
      simp_rw [htail k]
      have hkd := hd_sum.sum_add_tsum_nat_add k
      have hnn : 0 ≤ ∑ m ∈ Finset.range k, ‖d m‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
    linarith [hM ⟨k, rfl⟩]

end AlphaDualBvG

/-! ### Section 3: `β`-Dual and `γ`-Dual of `bv(G)` -/

section BetaAndGammaDualBvG

/-- The Başar–Altay characterizing matrix `B^Γ` for `(bv(G))^β` and `(bv(G))^γ`. -/
noncomputable def betaWeightedMatrix {𝕜 : Type*} [RCLike 𝕜] (u v a : ℕ → 𝕜) : ℕ → ℕ → 𝕜 :=
  basarAltayBMatrix a (gammaMatrix u v)

theorem betaWeightedMatrix_def {𝕜 : Type*} [RCLike 𝕜] (u v a : ℕ → 𝕜) :
    betaWeightedMatrix u v a = basarAltayBMatrix a (gammaMatrix u v) := (rfl)

theorem betaWeightedMatrix_eq_zero_of_lt {𝕜 : Type*} [RCLike 𝕜] (u v a : ℕ → 𝕜)
    {n k : ℕ} (h : n < k) : betaWeightedMatrix u v a n k = 0 := by
  rw [betaWeightedMatrix_def, basarAltayBMatrix_apply, Finset.Icc_eq_empty (not_le.2 h),
    Finset.sum_empty]

theorem betaWeightedMatrix_apply {𝕜 : Type*} [RCLike 𝕜] {u v : ℕ → 𝕜}
    (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0) (a : ℕ → 𝕜) (n k : ℕ) :
    betaWeightedMatrix u v a n k =
      if k ≤ n then
        a k / (u k * v k) +
          ∑ j ∈ Finset.Ico (k + 1) (n + 1), a j / v j * ((u j)⁻¹ - (u (j - 1))⁻¹)
      else 0 := by
  rw [betaWeightedMatrix_def, basarAltayBMatrix_apply, triMatrixInv_gammaMatrix hu hv]
  by_cases hkn : k ≤ n
  · simp only [hkn, ↓reduceIte]
    have hIcc : Finset.Icc k n = insert k (Finset.Ico (k + 1) (n + 1)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hk_not : k ∉ Finset.Ico (k + 1) (n + 1) := by simp
    rw [hIcc, Finset.sum_insert hk_not, gammaInvMatrix_diag]
    congr 1
    · rw [div_eq_mul_inv]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hkj : k < j := (Finset.mem_Ico.1 hj).1
      rw [gammaInvMatrix_of_gt u v hkj, ← mul_assoc, div_eq_mul_inv]
  · simp only [hkn, ↓reduceIte, Finset.Icc_eq_empty hkn, Finset.sum_empty]

private lemma sum_Ico_bvG_diff {𝕜 : Type*} [DivisionRing 𝕜]
    (u v a : ℕ → 𝕜) {k n : ℕ} (hkn : k ≤ n) :
    ∑ j ∈ Finset.Ico (k + 1) (n + 1), a j / v j * ((u j)⁻¹ - (u (j - 1))⁻¹) =
      (∑ i ∈ Finset.range n, a (i + 1) / v (i + 1) * ((u (i + 1))⁻¹ - (u i)⁻¹)) -
        ∑ i ∈ Finset.range k, a (i + 1) / v (i + 1) * ((u (i + 1))⁻¹ - (u i)⁻¹) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
  induction m with
  | zero => simp
  | succ m ih =>
    have hle : k + 1 ≤ k + m + 1 := by omega
    rw [show k + (m + 1) + 1 = (k + m + 1) + 1 by omega, Finset.sum_Ico_succ_top hle,
      ih (by omega), show k + (m + 1) = k + m + 1 by omega, Finset.sum_range_succ]
    simp only [Nat.add_succ_sub_one, add_zero]
    abel

/-- Matrix characterization of `(bv(G))^β`:
`a ∈ (bv(G))^β ↔ betaWeightedMatrix u v a ∈ (ℓ₁ : c)`. -/
theorem mem_betaDual_bvG_iff_matrix {𝕜 : Type*} [RCLike 𝕜] {u v : ℕ → 𝕜}
    (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0) (a : ℕ → 𝕜) :
    a ∈ betaDual {x : ℕ → 𝕜 | memBvGSeq u v x} ↔
      MemMatrixClass (betaWeightedMatrix u v a)
        {x : ℕ → 𝕜 | MemL1Seq x} {x : ℕ → 𝕜 | MemConvergentSeq x} := by
  have hset : {x : ℕ → 𝕜 | memBvGSeq u v x} =
      matrixDomain (gammaMatrix u v) {y : ℕ → 𝕜 | MemL1Seq y} :=
    Set.ext (memBvGSeq_iff_mem_matrixDomain_gamma u v)
  rw [hset, betaDual_matrixDomain_eq (isTriangleMatrix_gammaMatrix hu hv)]
  rfl

/-- Matrix characterization of `(bv(G))^γ`:
`a ∈ (bv(G))^γ ↔ betaWeightedMatrix u v a ∈ (ℓ₁ : ℓ_∞)`. -/
theorem mem_gammaDual_bvG_iff_matrix {𝕜 : Type*} [RCLike 𝕜] {u v : ℕ → 𝕜}
    (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0) (a : ℕ → 𝕜) :
    a ∈ gammaDual {x : ℕ → 𝕜 | memBvGSeq u v x} ↔
      MemMatrixClass (betaWeightedMatrix u v a)
        {x : ℕ → 𝕜 | MemL1Seq x} {x : ℕ → 𝕜 | MemLInftySeq x} := by
  have hset : {x : ℕ → 𝕜 | memBvGSeq u v x} =
      matrixDomain (gammaMatrix u v) {y : ℕ → 𝕜 | MemL1Seq y} :=
    Set.ext (memBvGSeq_iff_mem_matrixDomain_gamma u v)
  rw [hset, gammaDual_matrixDomain_eq (isTriangleMatrix_gammaMatrix hu hv)]
  rfl

/-- Explicit sequence characterization of `(bv(G))^γ`: `a ∈ (bv(G))^γ` iff
`(a_n / (u_n v_n)) ∈ ℓ_∞` and `((a_{n + 1} / v_{n + 1}) (1 / u_{n + 1} - 1 / u_n)) ∈ bs`. -/
theorem mem_gammaDual_bvG_iff {𝕜 : Type*} [RCLike 𝕜] {u v : ℕ → 𝕜}
    (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0) (a : ℕ → 𝕜) :
    a ∈ gammaDual {x : ℕ → 𝕜 | memBvGSeq u v x} ↔
      MemLInftySeq (fun n ↦ a n / (u n * v n)) ∧
        MemBSSeq (fun n ↦ a (n + 1) / v (n + 1) * ((u (n + 1))⁻¹ - (u n)⁻¹)) := by
  rw [mem_gammaDual_bvG_iff_matrix hu hv a, memMatrixClass_l1_lInfty_iff]
  let c : ℕ → 𝕜 := fun n ↦ a n / (u n * v n)
  let d : ℕ → 𝕜 := fun n ↦ a (n + 1) / v (n + 1) * ((u (n + 1))⁻¹ - (u n)⁻¹)
  let S : ℕ → 𝕜 := fun n ↦ ∑ i ∈ Finset.range n, d i
  have hB_eq {n k : ℕ} (hkn : k ≤ n) :
      betaWeightedMatrix u v a n k = c k + S n - S k := by
    rw [betaWeightedMatrix_apply hu hv, ite_eq_left_iff.mpr (fun h ↦ (h hkn).elim),
      sum_Ico_bvG_diff u v a hkn]
    change c k + (S n - S k) = c k + S n - S k
    abel
  constructor
  · rintro ⟨M, hM⟩
    have hc : MemLInftySeq c := (memLInftySeq_def c).2 ⟨M, Set.forall_mem_range.2 fun k ↦ by
      have hkk : betaWeightedMatrix u v a k k = c k := by simp [hB_eq le_rfl]
      simpa only [hkk] using hM ⟨(k, k), rfl⟩⟩
    have hd : MemBSSeq d := (memBSSeq_def d).2 ⟨M + ‖c 0‖, Set.forall_mem_range.2 fun m ↦ by
      have h0 : S (m + 1) = betaWeightedMatrix u v a (m + 1) 0 - c 0 := by
        rw [hB_eq (Nat.zero_le (m + 1))]
        simp [S]
      have hsum_eq : ∑ i ∈ Finset.range (m + 1), d i = S (m + 1) := rfl
      rw [hsum_eq, h0]
      exact (norm_sub_le _ _).trans (add_le_add (hM ⟨(m + 1, 0), rfl⟩) le_rfl)⟩
    exact ⟨hc, hd⟩
  · rintro ⟨hc, hd⟩
    obtain ⟨M₁, hM₁⟩ := (memLInftySeq_def c).1 hc
    obtain ⟨M₂, hM₂⟩ := (memBSSeq_def d).1 hd
    have hM₁_nn : 0 ≤ M₁ := (norm_nonneg (c 0)).trans (hM₁ ⟨0, rfl⟩)
    have hS_le (n : ℕ) : ‖S n‖ ≤ max M₂ 0 := by
      cases n with
      | zero => simp [S]
      | succ m => exact (hM₂ ⟨m, rfl⟩).trans (le_max_left _ _)
    refine ⟨M₁ + 2 * max M₂ 0, Set.forall_mem_range.2 fun p ↦ ?_⟩
    by_cases hkn : p.2 ≤ p.1
    · rw [hB_eq hkn]
      calc ‖c p.2 + S p.1 - S p.2‖
          ≤ ‖c p.2 + S p.1‖ + ‖S p.2‖ := norm_sub_le _ _
        _ ≤ (‖c p.2‖ + ‖S p.1‖) + ‖S p.2‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ M₁ + 2 * max M₂ 0 := by linarith [hM₁ ⟨p.2, rfl⟩, hS_le p.1, hS_le p.2]
    · rw [betaWeightedMatrix_eq_zero_of_lt u v a (Nat.lt_of_not_le hkn), norm_zero]
      positivity

/-- Explicit sequence characterization of `(bv(G))^β`: `a ∈ (bv(G))^β` iff
`(a_n / (u_n v_n)) ∈ ℓ_∞` and `((a_{n + 1} / v_{n + 1}) (1 / u_{n + 1} - 1 / u_n)) ∈ cs`. -/
theorem mem_betaDual_bvG_iff {𝕜 : Type*} [RCLike 𝕜] {u v : ℕ → 𝕜}
    (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0) (a : ℕ → 𝕜) :
    a ∈ betaDual {x : ℕ → 𝕜 | memBvGSeq u v x} ↔
      MemLInftySeq (fun n ↦ a n / (u n * v n)) ∧
        MemCSSeq (fun n ↦ a (n + 1) / v (n + 1) * ((u (n + 1))⁻¹ - (u n)⁻¹)) := by
  rw [mem_betaDual_bvG_iff_matrix hu hv a, memMatrixClass_l1_c_iff]
  let c : ℕ → 𝕜 := fun n ↦ a n / (u n * v n)
  let d : ℕ → 𝕜 := fun n ↦ a (n + 1) / v (n + 1) * ((u (n + 1))⁻¹ - (u n)⁻¹)
  let S : ℕ → 𝕜 := fun n ↦ ∑ i ∈ Finset.range n, d i
  have hB_eq {n k : ℕ} (hkn : k ≤ n) :
      betaWeightedMatrix u v a n k = c k + S n - S k := by
    rw [betaWeightedMatrix_apply hu hv, ite_eq_left_iff.mpr (fun h ↦ (h hkn).elim),
      sum_Ico_bvG_diff u v a hkn]
    change c k + (S n - S k) = c k + S n - S k
    abel
  constructor
  · rintro ⟨⟨M, hM⟩, hcol⟩
    have hc : MemLInftySeq c := (memLInftySeq_def c).2 ⟨M, Set.forall_mem_range.2 fun k ↦ by
      have hkk : betaWeightedMatrix u v a k k = c k := by simp [hB_eq le_rfl]
      simpa only [hkk] using hM ⟨(k, k), rfl⟩⟩
    obtain ⟨l, hl⟩ := (memConvergentSeq_def _).1 (hcol 0)
    have hd : MemCSSeq d := (memCSSeq_def d).2 ⟨l - c 0, by
      refine ((hl.comp (tendsto_add_atTop_nat 1)).sub_const (c 0)).congr fun m ↦ ?_
      dsimp only [Function.comp_apply]
      rw [hB_eq (Nat.zero_le (m + 1))]
      simp [S]⟩
    exact ⟨hc, hd⟩
  · rintro ⟨hc, hd⟩
    have hgamma : a ∈ gammaDual {x : ℕ → 𝕜 | memBvGSeq u v x} :=
      (mem_gammaDual_bvG_iff hu hv a).2 ⟨hc, memBSSeq_of_memCSSeq hd⟩
    have hbdd : BddAbove (Set.range fun p : ℕ × ℕ ↦ ‖betaWeightedMatrix u v a p.1 p.2‖) :=
      (memMatrixClass_l1_lInfty_iff _).1 ((mem_gammaDual_bvG_iff_matrix hu hv a).1 hgamma)
    obtain ⟨s, hs⟩ := (memCSSeq_def d).1 hd
    have hS_lim : Tendsto S atTop (𝓝 s) := by
      rw [← tendsto_add_atTop_iff_nat 1]
      exact hs
    refine ⟨hbdd, fun k ↦ (memConvergentSeq_def _).2 ⟨c k - S k + s, ?_⟩⟩
    refine ((tendsto_const_nhds (x := c k - S k)).add hS_lim).congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hkn
    rw [hB_eq hkn]
    abel

end BetaAndGammaDualBvG

/-! ### Section 4: Matrix Class `(bv(G) : Y)` -/

section MatrixClassBvGLeft

/-- Canonical operator matrix `B = weightedMeanDualOpMatrix u v A` associated with
`A ∈ (bv(G) : Y)`:
`B_{nk} = A_{nk} / (u_k v_k) + ∑_j (A_{n, k+1+j} / v_{k+1+j}) (1 / u_{k+1+j} - 1 / u_{k+j})`.
-/
noncomputable def weightedMeanDualOpMatrix {𝕜 : Type*} [RCLike 𝕜] (u v : ℕ → 𝕜)
    (A : ℕ → ℕ → 𝕜) : ℕ → ℕ → 𝕜 :=
  fun n k ↦ A n k / (u k * v k) +
    seriesLim fun j ↦
      A n (k + 1 + j) / v (k + 1 + j) * ((u (k + 1 + j))⁻¹ - (u (k + j))⁻¹)

theorem weightedMeanDualOpMatrix_def {𝕜 : Type*} [RCLike 𝕜] (u v : ℕ → 𝕜)
    (A : ℕ → ℕ → 𝕜) :
    weightedMeanDualOpMatrix u v A =
      fun n k ↦ A n k / (u k * v k) +
        seriesLim fun j ↦
          A n (k + 1 + j) / v (k + 1 + j) * ((u (k + 1 + j))⁻¹ - (u (k + j))⁻¹) := (rfl)

@[simp]
theorem weightedMeanDualOpMatrix_apply {𝕜 : Type*} [RCLike 𝕜] (u v : ℕ → 𝕜)
    (A : ℕ → ℕ → 𝕜) (n k : ℕ) :
    weightedMeanDualOpMatrix u v A n k =
      A n k / (u k * v k) +
        seriesLim fun j ↦
          A n (k + 1 + j) / v (k + 1 + j) * ((u (k + 1 + j))⁻¹ - (u (k + j))⁻¹) := (rfl)

/-- Whenever `A n ∈ (bv(G))^β`, the columnwise partial sums converge to
`weightedMeanDualOpMatrix u v A n k`. -/
theorem tendsto_weightedMeanDualOpMatrix {𝕜 : Type*} [RCLike 𝕜] {u v : ℕ → 𝕜}
    (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0) {A : ℕ → ℕ → 𝕜} {n : ℕ}
    (hAn : A n ∈ betaDual {x : ℕ → 𝕜 | memBvGSeq u v x}) (k : ℕ) :
    Tendsto (fun m ↦ A n k / (u k * v k) +
      ∑ j ∈ Finset.Ico (k + 1) (m + 1), A n j / v j * ((u j)⁻¹ - (u (j - 1))⁻¹))
      atTop (𝓝 (weightedMeanDualOpMatrix u v A n k)) := by
  have hd : MemCSSeq (fun i ↦ A n (i + 1) / v (i + 1) * ((u (i + 1))⁻¹ - (u i)⁻¹)) :=
    ((mem_betaDual_bvG_iff hu hv (A n)).1 hAn).2
  let d : ℕ → 𝕜 := fun i ↦ A n (i + 1) / v (i + 1) * ((u (i + 1))⁻¹ - (u i)⁻¹)
  let dk : ℕ → 𝕜 := fun j ↦ d (k + j)
  have hdk_eq : dk =
      fun j ↦ A n (k + 1 + j) / v (k + 1 + j) * ((u (k + 1 + j))⁻¹ - (u (k + j))⁻¹) := by
    ext j
    simp [dk, d, add_assoc, add_comm 1 j]
  have hdk : MemCSSeq dk := by
    obtain ⟨s, hs⟩ := (memCSSeq_def d).1 hd
    refine (memCSSeq_def dk).2 ⟨s - ∑ i ∈ Finset.range k, d i, ?_⟩
    have hs' : Tendsto (fun r ↦ ∑ i ∈ Finset.range (k + (r + 1)), d i) atTop (𝓝 s) := by
      refine (hs.comp (tendsto_add_atTop_nat k)).congr fun r ↦ ?_
      simp [add_assoc, add_comm r k]
    refine (hs'.sub_const (∑ i ∈ Finset.range k, d i)).congr fun r ↦ ?_
    rw [Finset.sum_range_add d k (r + 1), add_sub_cancel_left]
  rw [← tendsto_add_atTop_iff_nat (k + 1), weightedMeanDualOpMatrix_apply, ← hdk_eq]
  have hsum_eq (r : ℕ) :
      (∑ j ∈ Finset.Ico (k + 1) (r + (k + 1) + 1),
        A n j / v j * ((u j)⁻¹ - (u (j - 1))⁻¹)) =
        ∑ j ∈ Finset.range (r + 1), dk j := by
    rw [sum_Ico_bvG_diff u v (A n) (by omega : k ≤ r + (k + 1)),
      show r + (k + 1) = k + (r + 1) by omega, Finset.sum_range_add d k (r + 1),
      add_sub_cancel_left]
  simp_rw [hsum_eq]
  exact tendsto_const_nhds.add hdk.tendsto_sum_seriesLim

/-- Any matrix `B` satisfying the columnwise limit condition under `∀ n, A n ∈ (bv(G))^β` agrees
with `weightedMeanDualOpMatrix u v A`. -/
theorem eq_weightedMeanDualOpMatrix_of_tendsto {𝕜 : Type*} [RCLike 𝕜] {u v : ℕ → 𝕜}
    (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0) {A B : ℕ → ℕ → 𝕜}
    (hA : ∀ n, A n ∈ betaDual {x : ℕ → 𝕜 | memBvGSeq u v x})
    (hB : ∀ n k, Tendsto (fun m ↦ A n k / (u k * v k) +
      ∑ j ∈ Finset.Ico (k + 1) (m + 1), A n j / v j * ((u j)⁻¹ - (u (j - 1))⁻¹))
      atTop (𝓝 (B n k))) (n k : ℕ) :
    B n k = weightedMeanDualOpMatrix u v A n k :=
  tendsto_nhds_unique (hB n k) (tendsto_weightedMeanDualOpMatrix hu hv (hA n) k)

/-- **Relational characterization of `(bv(G) : Y)`**: for any sequence space `Y` and any matrix
`B` giving the columnwise limits `B_{nk} = lim_{m → ∞} (A_{nk}/(u_k v_k) + ∑_{j=k+1}^m ...)`
whenever each row of `A` lies in `(bv(G))^β`, `A ∈ (bv(G) : Y)` iff every row of `A` lies in
`(bv(G))^β` and `B ∈ (ℓ₁ : Y)`. -/
theorem memMatrixClass_bvG_left_iff {𝕜 : Type*} [RCLike 𝕜] {u v : ℕ → 𝕜}
    (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0) {A B : ℕ → ℕ → 𝕜} (Y : Set (ℕ → 𝕜))
    (hB : (∀ n, A n ∈ betaDual {x : ℕ → 𝕜 | memBvGSeq u v x}) →
      ∀ n k, Tendsto (fun m ↦ A n k / (u k * v k) +
        ∑ j ∈ Finset.Ico (k + 1) (m + 1), A n j / v j * ((u j)⁻¹ - (u (j - 1))⁻¹))
        atTop (𝓝 (B n k))) :
    MemMatrixClass A {x : ℕ → 𝕜 | memBvGSeq u v x} Y ↔
      (∀ n, A n ∈ betaDual {x : ℕ → 𝕜 | memBvGSeq u v x}) ∧
        MemMatrixClass B {x : ℕ → 𝕜 | MemL1Seq x} Y := by
  have hset : {x : ℕ → 𝕜 | memBvGSeq u v x} =
      matrixDomain (gammaMatrix u v) {x : ℕ → 𝕜 | MemL1Seq x} :=
    Set.ext (memBvGSeq_iff_mem_matrixDomain_gamma u v)
  rw [hset]
  refine memMatrixClass_matrixDomain_l1_iff (isTriangleMatrix_gammaMatrix hu hv) Y fun hA n k ↦ ?_
  have hA' : ∀ m, A m ∈ betaDual {x : ℕ → 𝕜 | memBvGSeq u v x} := by
    simpa only [hset] using hA
  refine (hB hA' n k).congr' ?_
  filter_upwards [eventually_ge_atTop k] with m hkm
  have hlhs : ∑ j ∈ Finset.Icc k m, A n j * triMatrixInv (gammaMatrix u v) j k =
      betaWeightedMatrix u v (A n) m k := by
    rw [betaWeightedMatrix_def, basarAltayBMatrix_apply]
  rw [hlhs, betaWeightedMatrix_apply hu hv, ite_eq_left_iff.mpr (fun h ↦ (h hkm).elim)]

/-- **Canonical characterization of `(bv(G) : Y)`** using `weightedMeanDualOpMatrix u v A`. -/
theorem memMatrixClass_bvG_left_iff_weightedMeanDualOpMatrix {𝕜 : Type*} [RCLike 𝕜]
    {u v : ℕ → 𝕜} (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0)
    (A : ℕ → ℕ → 𝕜) (Y : Set (ℕ → 𝕜)) :
    MemMatrixClass A {x : ℕ → 𝕜 | memBvGSeq u v x} Y ↔
      (∀ n, A n ∈ betaDual {x : ℕ → 𝕜 | memBvGSeq u v x}) ∧
        MemMatrixClass (weightedMeanDualOpMatrix u v A) {x : ℕ → 𝕜 | MemL1Seq x} Y :=
  memMatrixClass_bvG_left_iff hu hv Y fun hA n k ↦
    tendsto_weightedMeanDualOpMatrix hu hv (hA n) k

end MatrixClassBvGLeft

/-! ### Section 5: Matrix Class `(Y : bv(G))` -/

section MatrixClassBvGRight

/-- Row `0` formula for the composite target matrix `T = Γ * A`:
`T_{0, k} = u_0 v_0 A_{0, k}`. -/
theorem triMatrixMul_gammaMatrix_zero {𝕜 : Type*} [Ring 𝕜] (u v : ℕ → 𝕜)
    (A : ℕ → ℕ → 𝕜) (k : ℕ) :
    triMatrixMul (gammaMatrix u v) A 0 k = u 0 * v 0 * A 0 k := by
  rw [triMatrixMul_apply, Finset.sum_range_one, gammaMatrix_zero]
  simp

/-- Row `n + 1` formula for the composite target matrix `T = Γ * A`:
`T_{n+1, k} = ∑_{j=0}^n (u_{n+1} - u_n) v_j A_{jk} + u_{n+1} v_{n+1} A_{n+1, k}`. -/
theorem triMatrixMul_gammaMatrix_succ {𝕜 : Type*} [Ring 𝕜] (u v : ℕ → 𝕜)
    (A : ℕ → ℕ → 𝕜) (n k : ℕ) :
    triMatrixMul (gammaMatrix u v) A (n + 1) k =
      ∑ j ∈ Finset.range (n + 1), (u (n + 1) - u n) * v j * A j k +
        u (n + 1) * v (n + 1) * A (n + 1) k := by
  rw [triMatrixMul_apply, Finset.sum_range_succ, gammaMatrix_succ_apply]
  have hdiag :
      (if n + 1 < n + 1 then (u (n + 1) - u n) * v (n + 1)
        else if n + 1 = n + 1 then u (n + 1) * v (n + 1) else 0) * A (n + 1) k =
        u (n + 1) * v (n + 1) * A (n + 1) k := by
    simp
  rw [hdiag]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hlt : j < n + 1 := Finset.mem_range.1 hj
  rw [gammaMatrix_succ_apply]
  simp [hlt]

/-- **Characterization of `(Y : bv(G))`**: for any sequence space `Y`,
`A ∈ (Y : bv(G)) ↔ Γ A ∈ (Y : ℓ₁)`. -/
theorem memMatrixClass_right_bvG_iff {𝕜 : Type*} [RCLike 𝕜] {u v : ℕ → 𝕜}
    (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0) (A : ℕ → ℕ → 𝕜) (Y : Set (ℕ → 𝕜)) :
    MemMatrixClass A Y {x : ℕ → 𝕜 | memBvGSeq u v x} ↔
      MemMatrixClass (triMatrixMul (gammaMatrix u v) A) Y {x : ℕ → 𝕜 | MemL1Seq x} := by
  have hset : {x : ℕ → 𝕜 | memBvGSeq u v x} =
      matrixDomain (gammaMatrix u v) {x : ℕ → 𝕜 | MemL1Seq x} :=
    Set.ext (memBvGSeq_iff_mem_matrixDomain_gamma u v)
  rw [hset]
  exact memMatrixClass_matrixDomain_iff_triMatrixMul (isTriangleMatrix_gammaMatrix hu hv)
    Y {x : ℕ → 𝕜 | MemL1Seq x}

/-- Relational form of `(Y : bv(G))` for any matrix `T` satisfying the explicit row formulas for
`Γ * A`. -/
theorem memMatrixClass_right_bvG_iff_of_eq {𝕜 : Type*} [RCLike 𝕜] {u v : ℕ → 𝕜}
    (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0) {A T : ℕ → ℕ → 𝕜} (Y : Set (ℕ → 𝕜))
    (hT0 : ∀ k, T 0 k = u 0 * v 0 * A 0 k)
    (hTsucc : ∀ n k, T (n + 1) k =
      ∑ j ∈ Finset.range (n + 1), (u (n + 1) - u n) * v j * A j k +
        u (n + 1) * v (n + 1) * A (n + 1) k) :
    MemMatrixClass A Y {x : ℕ → 𝕜 | memBvGSeq u v x} ↔
      MemMatrixClass T Y {x : ℕ → 𝕜 | MemL1Seq x} := by
  have hTeq : T = triMatrixMul (gammaMatrix u v) A := by
    ext n k
    cases n with
    | zero => rw [hT0, triMatrixMul_gammaMatrix_zero]
    | succ n => rw [hTsucc, triMatrixMul_gammaMatrix_succ]
  rw [hTeq]
  exact memMatrixClass_right_bvG_iff hu hv A Y

end MatrixClassBvGRight

end Papers.arxiv_1403_1720
