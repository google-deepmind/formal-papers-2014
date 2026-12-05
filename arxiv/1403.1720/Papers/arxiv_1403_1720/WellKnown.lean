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

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Well-Known Results for `arxiv-1403.1720`

This module formalizes the classical sequence-space, duality, BK-space, and matrix-transformation
results collected in Section 2 of Murat Kirişci's *The Sequence Space `bv` and Some Applications*
(`arXiv:1403.1720`), using standard Lean axioms only:

* Strict inclusion chains for `bv`, `bv₀`, `bv_p`, Schauder basis properties, and the triangular
  matrix domain `bv(A)` as a Banach BK-space linearly isometric to `bv` and to `ℓ₁`.
* Full classical `α`-, `β`-, and `γ`-dual table for `c₀`, `c`, `ℓ_∞`, `ℓ₁`, `cs`, `bs`, `bv`, and
  `bv₀`.
* Linear isometries `c₀* ≃ₗᵢ ℓ₁` and `c* ≃ₗᵢ ℓ₁`, together with `‖a‖_β = ‖a‖_1` on `ℓ_∞^β`.
* Automatic continuity of matrix transformations between BK-spaces, the Başar–Altay target
  characterization `A ∈ (X : Y_U) ↔ U A ∈ (X : Y)`, and the Başar–Altay dual characterization
  matrices for `λ_U^α`, `λ_U^β`, and `λ_U^γ`.
* Wilansky Theorems 4.3.2 and 7.2.9: the Banach BK-space `BetaDualSpace` with its partial-sum
  operator norm, the injective continuous embedding into `StrongDual`, and surjectivity for
  AK-spaces.
* Classical `ℓ₁`-domain matrix characterizations `(ℓ₁ : ℓ_∞)`, `(ℓ₁ : c)`, `(ℓ₁ : c₀)`, `(ℓ₁ : ℓ₁)`,
  and the general triangular-domain characterization `((ℓ₁)_T : Y)`.
-/

public section

open Filter Topology
open scoped ENNReal ZeroAtInfty

namespace Papers.arxiv_1403_1720

open SequenceSpace

private lemma seriesLim_eq_tsum_of_summable_norm {𝕜 : Type*} [RCLike 𝕜] {f : ℕ → 𝕜}
    (hf : Summable fun k ↦ ‖f k‖) : seriesLim f = ∑' k, f k :=
  tendsto_nhds_unique ((memL1Seq_def f).2 hf).memCSSeq.tendsto_sum_seriesLim
    (hf.of_norm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))

private lemma summable_norm_of_lp1 {𝕜 : Type*} [RCLike 𝕜] (a : lp (fun _ : ℕ ↦ 𝕜) 1) :
    Summable fun n ↦ ‖a n‖ := by
  have hm := lp.memℓp a
  rw [memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)] at hm
  simpa using hm

private lemma norm_lp1_eq_tsum {𝕜 : Type*} [RCLike 𝕜] (a : lp (fun _ : ℕ ↦ 𝕜) 1) :
    ‖a‖ = ∑' n, ‖a n‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]

private lemma lp1_single_toSeq {𝕜 : Type*} [RCLike 𝕜] (k : ℕ) :
    lpToSeqLM 𝕜 1 (lp.single 1 k (1 : 𝕜)) = unitSeq k :=
  funext fun j ↦ by simp [lpToSeqLM_apply, lp.single_apply, Pi.single_apply, unitSeq_apply]

/-! ### Section 1: `bv`, `bv₀`, `bv_p`, and `bv(A)` -/

section BvAndBvMatrix

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Summary of the strict inclusion chain `ℓ₁ ⊂ bv₀ ⊂ bv = bv₀ + ⟨e⟩ ⊂ c`. -/
theorem bv_inclusions_strict :
    ({x : ℕ → 𝕜 | MemL1Seq x} ⊂ {x : ℕ → 𝕜 | MemBv0Seq x}) ∧
      ({x : ℕ → 𝕜 | MemBv0Seq x} ⊂ {x : ℕ → 𝕜 | MemBvSeq x}) ∧
      ({x : ℕ → 𝕜 | MemBvSeq x} ⊂ {x : ℕ → 𝕜 | MemConvergentSeq x}) ∧
      bv0Submodule 𝕜 ⊔ Submodule.span 𝕜 {bvConstOne 𝕜} = ⊤ :=
  ⟨l1_ssubset_bv0, bv0_ssubset_bv, bv_ssubset_c, bv0Submodule_sup_span_bvConstOne 𝕜⟩

/-- Summary of the `bv_p` inclusion relations: `ℓ_p ⊂ bv_p`, `bv_p ⊂ bv_s` for `1 ≤ p < s`, and
incomparability of `bv_p` and `ℓ_∞` for `1 < p < ∞`. -/
theorem bvp_inclusions :
    (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], {x : ℕ → 𝕜 | Memℓp x p} ⊂ {x : ℕ → 𝕜 | MemBVpSeq p x}) ∧
      (∀ (p s : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ s)], p < s →
        {x : ℕ → 𝕜 | MemBVpSeq p x} ⊂ {x : ℕ → 𝕜 | MemBVpSeq s x}) ∧
      (∀ (p : ℝ≥0∞), 1 < p → p < ∞ →
        ¬ ({x : ℕ → 𝕜 | MemBVpSeq p x} ⊆ {x : ℕ → 𝕜 | MemLInftySeq x}) ∧
          ¬ ({x : ℕ → 𝕜 | MemLInftySeq x} ⊆ {x : ℕ → 𝕜 | MemBVpSeq p x})) :=
  ⟨fun p _ ↦ lp_ssubset_bvp p, fun _ _ _ _ h ↦ bvp_ssubset_bvs h,
    fun _ hp1 hp ↦ ⟨not_bvp_subset_lInfty hp1 hp, not_lInfty_subset_bvp hp1 hp⟩⟩

/-- Every `x ∈ bv_p` (`1 ≤ p < ∞`) expands uniquely in the Schauder basis `b^{(k)}`, whereas
`bv_∞` admits no Schauder basis. -/
theorem bvp_schauderBasis_summary :
    (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (x : BVSeq 𝕜 p),
      HasSum (fun k ↦ (matrixTransform bvBackDiffMatrix (bvToSeqLM 𝕜 p x) k) •
        bvSchauderBasis 𝕜 p hp k) x (SummationFilter.conditional ℕ)) ∧
      IsEmpty (SchauderBasis 𝕜 (BVSeq 𝕜 ∞)) :=
  ⟨fun p _ hp x ↦ hasSum_bvSchauderBasis 𝕜 p hp x, isEmpty_schauderBasis_bvSeq_infty⟩

/-- Membership in `bv(A) = {x : ℕ → 𝕜 | A x ∈ bv}`. -/
def memBvMatrixSeq (A : ℕ → ℕ → 𝕜) (x : ℕ → 𝕜) : Prop :=
  x ∈ matrixDomain A {y : ℕ → 𝕜 | MemBvSeq y}

theorem memBvMatrixSeq_def (A : ℕ → ℕ → 𝕜) (x : ℕ → 𝕜) :
    memBvMatrixSeq A x ↔ x ∈ matrixDomain A {y : ℕ → 𝕜 | MemBvSeq y} := Iff.rfl

/-- The Banach BK-space `bv(A) = (bv)_A` for a triangle matrix `A`. -/
abbrev BvMatrixSeq (A : ℕ → ℕ → 𝕜) (hA : IsTriangleMatrix A) : Type _ :=
  MatrixDomain A hA (bvToSeqLM 𝕜 1)

/-- Canonical linear sequence embedding of `bv(A)` into `ℕ → 𝕜`. -/
noncomputable def bvMatrixToSeqLM (A : ℕ → ℕ → 𝕜) (hA : IsTriangleMatrix A) :
    BvMatrixSeq A hA →ₗ[𝕜] (ℕ → 𝕜) :=
  matrixDomainToSeqLM A hA (bvToSeqLM 𝕜 1)

theorem bvMatrixToSeqLM_def (A : ℕ → ℕ → 𝕜) (hA : IsTriangleMatrix A) :
    bvMatrixToSeqLM A hA = matrixDomainToSeqLM A hA (bvToSeqLM 𝕜 1) := (rfl)

theorem range_bvMatrixToSeqLM (A : ℕ → ℕ → 𝕜) (hA : IsTriangleMatrix A) :
    Set.range (bvMatrixToSeqLM A hA) = {x : ℕ → 𝕜 | memBvMatrixSeq A x} := by
  have hbv : {y : ℕ → 𝕜 | MemBVpSeq 1 y} = {y : ℕ → 𝕜 | MemBvSeq y} :=
    Set.ext fun y ↦ (memBvSeq_iff_memBVpSeq_one y).symm
  rw [bvMatrixToSeqLM_def, range_matrixDomainToSeqLM, range_bvToSeqLM 𝕜 1, hbv]; rfl

/-- For any triangle matrix `A`, `bv(A)` is a Banach BK-space. -/
theorem isBKSpace_bvMatrixSeq (A : ℕ → ℕ → 𝕜) (hA : IsTriangleMatrix A) :
    IsBKSpace (bvMatrixToSeqLM A hA) :=
  isBKSpace_matrixDomain hA (isBKSpace_bvSeq 𝕜 1)

/-- The BK-space norm on `bv(A)` satisfies `‖x‖_{bv(A)} = ‖A x‖_{bv}`. -/
theorem norm_bvMatrixSeq_eq_bvSeqNorm {A : ℕ → ℕ → 𝕜} (hA : IsTriangleMatrix A)
    (x : BvMatrixSeq A hA) :
    ‖x‖ = bvSeqNorm (matrixTransform A (bvMatrixToSeqLM A hA x)) := by
  rw [MatrixDomain.norm_def, norm_bvSeq_one_eq_bvSeqNorm, bvMatrixToSeqLM_def,
    matrixTransform_matrixDomainToSeqLM]

/-- Linear isometric equivalence `bv(A) ≃ₗᵢ[𝕜] bv` induced by a triangle matrix `A`. -/
noncomputable def bvMatrixLinearIsometryEquivBv (A : ℕ → ℕ → 𝕜) (hA : IsTriangleMatrix A) :
    BvMatrixSeq A hA ≃ₗᵢ[𝕜] BVSeq 𝕜 1 :=
  matrixDomainLinearIsometryEquiv A hA (bvToSeqLM 𝕜 1)

/-- Linear isometric equivalence `bv(A) ≃ₗᵢ[𝕜] ℓ₁` induced by a triangle matrix `A`. -/
noncomputable def bvMatrixLinearIsometryEquivL1 (A : ℕ → ℕ → 𝕜) (hA : IsTriangleMatrix A) :
    BvMatrixSeq A hA ≃ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 :=
  (bvMatrixLinearIsometryEquivBv A hA).trans (bvSeqLinearIsometryEquiv 𝕜 1)

end BvAndBvMatrix

/-! ### Section 2: Classical `α`-, `β`-, and `γ`-Dual Table -/

section ClassicalDuals

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma sub_c0_c : {x : ℕ → 𝕜 | MemC0Seq x} ⊆ {x | MemConvergentSeq x} :=
  fun _ hx ↦ hx.memConvergentSeq
private lemma sub_c_lInfty : {x : ℕ → 𝕜 | MemConvergentSeq x} ⊆ {x | MemLInftySeq x} :=
  fun _ hx ↦ hx.memLInftySeq
private lemma sub_cs_bs : {x : ℕ → 𝕜 | MemCSSeq x} ⊆ {x | MemBSSeq x} :=
  fun _ hx ↦ memBSSeq_of_memCSSeq hx
private lemma sub_bs_lInfty : {x : ℕ → 𝕜 | MemBSSeq x} ⊆ {x | MemLInftySeq x} :=
  fun _ hx ↦ hx.memLInftySeq
private lemma sub_bv0_bv : {x : ℕ → 𝕜 | MemBv0Seq x} ⊆ {x | MemBvSeq x} :=
  fun _ hx ↦ ((memBv0Seq_def _).1 hx).1
private lemma sub_bv_c : {x : ℕ → 𝕜 | MemBvSeq x} ⊆ {x | MemConvergentSeq x} :=
  fun _ hx ↦ hx.memConvergentSeq

private lemma abel_sum_eq (a x : ℕ → 𝕜) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), a k * x k =
      (∑ k ∈ Finset.range n, (a k - a (k + 1)) * (∑ j ∈ Finset.range (k + 1), x j)) +
        a n * (∑ j ∈ Finset.range (n + 1), x j) := by
  let S : ℕ → 𝕜 := fun k ↦ ∑ j ∈ Finset.range (k + 1), x j
  change ∑ k ∈ Finset.range (n + 1), a k * x k =
    (∑ k ∈ Finset.range n, (a k - a (k + 1)) * S k) + a n * S n
  induction n with
  | zero => simp [S]
  | succ m ih =>
    have hSm : S (m + 1) = S m + x (m + 1) := Finset.sum_range_succ x (m + 1)
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := m), hSm]; ring

private lemma memL1Seq_of_mul_bounded {a x : ℕ → 𝕜} (ha : MemL1Seq a) (hx : MemLInftySeq x) :
    MemL1Seq fun k ↦ a k * x k := by
  obtain ⟨M, hM⟩ := (memLInftySeq_def x).1 hx
  refine (memL1Seq_def _).2 <|
    (((memL1Seq_def a).1 ha).mul_right M).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM ⟨k, rfl⟩) (norm_nonneg _)

private lemma l1_sub_alpha_lInfty :
    {a : ℕ → 𝕜 | MemL1Seq a} ⊆ alphaDual {x : ℕ → 𝕜 | MemLInftySeq x} :=
  fun _ ha ↦ mem_alphaDual_iff.2 fun _ hx ↦ memL1Seq_of_mul_bounded ha hx

private lemma lInfty_sub_alpha_l1 :
    {a : ℕ → 𝕜 | MemLInftySeq a} ⊆ alphaDual {x : ℕ → 𝕜 | MemL1Seq x} :=
  fun a ha ↦ mem_alphaDual_iff.2 fun x hx ↦ by
    rw [show (fun k ↦ a k * x k) = fun k ↦ x k * a k from funext fun _ ↦ mul_comm _ _]
    exact memL1Seq_of_mul_bounded hx ha

private lemma bv0_tail_single (n k : ℕ) :
    bv0ToSeqLM 𝕜 ((bv0ForwardDiffEquiv 𝕜).symm (lp.single 1 n (1 : 𝕜))) k =
      if k ≤ n then 1 else 0 := by
  rw [bv0ToSeqLM_bv0ForwardDiffEquiv_symm]
  by_cases hkn : k ≤ n
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hkn
    rw [show (fun j ↦ (lp.single 1 n (1 : 𝕜) : ℕ → 𝕜) (k + j)) =
      fun j ↦ if j = r then 1 else 0 from funext fun j ↦ by
        simp only [lp.single_apply, Pi.single_apply, show k + j = n ↔ j = r by omega],
      tsum_ite_eq, ite_eq_left_iff.mpr (fun h ↦ (h hkn).elim)]
  · rw [show (fun j ↦ (lp.single 1 n (1 : 𝕜) : ℕ → 𝕜) (k + j)) = fun _ ↦ 0 from funext fun j ↦ by
        simp [lp.single_apply, show k + j ≠ n by omega],
      tsum_zero, ite_eq_right_iff.mpr (fun h ↦ (hkn h).elim)]

private lemma exists_unit_c0_phase (c : ℕ → 𝕜) (N : ℕ) :
    ∃ f : C₀(ℕ, 𝕜), ‖f‖ ≤ 1 ∧ (∀ k < N, c k * f k = ((‖c k‖ : ℝ) : 𝕜)) ∧
      (∀ k, N ≤ k → f k = 0) := by
  classical
  let w : ℕ → 𝕜 := fun k ↦ if c k = 0 then 0 else (c k)⁻¹ * ((‖c k‖ : ℝ) : 𝕜)
  let f : C₀(ℕ, 𝕜) := ∑ j ∈ Finset.range N, ZeroAtInftyContinuousMap.single j (w j)
  have hf (k : ℕ) : f k = if k < N then w k else 0 := by
    simp only [f, ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply,
      ZeroAtInftyContinuousMap.single_apply]
    by_cases hk : k < N
    · rw [Finset.sum_eq_single k (fun _ _ h ↦ by simp [Ne.symm h])
        (fun h ↦ (h (Finset.mem_range.2 hk)).elim)]; simp [hk]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hk h).elim)]
      exact Finset.sum_eq_zero fun j hj ↦ by
        have := Finset.mem_range.1 hj; simp [show k ≠ j by omega]
  refine ⟨f, (ZeroAtInftyContinuousMap.norm_le zero_le_one).2 fun k ↦ ?_, fun k hk ↦ ?_,
    fun k hk ↦ by rw [hf, ite_eq_right_iff.mpr (fun h ↦ (not_lt.2 hk h).elim)]⟩
  · rw [hf]; dsimp only [w]; split_ifs with h1 h2
    · simp
    · rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 h2)]
    · simp
  · rw [hf, ite_eq_left_iff.mpr (fun h ↦ (h hk).elim)]; dsimp only [w]
    by_cases hck : c k = 0
    · simp [hck]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hck h).elim), ← mul_assoc, mul_inv_cancel₀ hck, one_mul]

private lemma gammaDual_l1_subset_lInfty :
    gammaDual {x : ℕ → 𝕜 | MemL1Seq x} ⊆ {a : ℕ → 𝕜 | MemLInftySeq a} := by
  intro a ha
  let f : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) :=
    fun n ↦ ∑ k ∈ Finset.range (n + 1), a k • (isBKSpace_lp_one 𝕜).coordCLM k
  have hf (n : ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) 1) : f n x = ∑ k ∈ Finset.range (n + 1), a k * x k := by
    simp [f, smul_eq_mul, lpToSeqLM_apply]
  obtain ⟨C, hC⟩ := banach_steinhaus (g := f) fun x ↦ by
    obtain ⟨M, hM⟩ := (memBSSeq_def _).1 (mem_gammaDual_iff.1 ha _
      (by rw [← range_lpToSeqLM_one 𝕜]; exact ⟨x, rfl⟩))
    exact ⟨M, fun n ↦ by simpa only [hf, lpToSeqLM_apply] using hM ⟨n, rfl⟩⟩
  refine (memLInftySeq_def a).2 ⟨C, Set.forall_mem_range.2 fun n ↦ ?_⟩
  let en : lp (fun _ : ℕ ↦ 𝕜) 1 := lp.single 1 n 1
  have hfn : f n en = a n := by
    rw [hf, Finset.sum_eq_single n (fun _ _ h ↦ by simp [en, lp.single_apply, h])
      (fun h ↦ (h (Finset.mem_range.2 (Nat.lt_succ_self n))).elim)]; simp [en]
  have hle := (f n).le_opNorm en; have hnorm : ‖en‖ = 1 := by simp [en]
  rw [hfn, hnorm, mul_one] at hle; exact hle.trans (hC n)

private lemma gammaDual_c0_subset_l1 :
    gammaDual {x : ℕ → 𝕜 | MemC0Seq x} ⊆ {a : ℕ → 𝕜 | MemL1Seq a} := by
  intro a ha
  let f : ℕ → StrongDual 𝕜 C₀(ℕ, 𝕜) :=
    fun n ↦ ∑ k ∈ Finset.range (n + 1), a k • (isBKSpace_c0 𝕜).coordCLM k
  have hf (n : ℕ) (x : C₀(ℕ, 𝕜)) : f n x = ∑ k ∈ Finset.range (n + 1), a k * x k := by
    simp [f, smul_eq_mul, c0ToSeqLM_apply]
  obtain ⟨C, hC⟩ := banach_steinhaus (g := f) fun x ↦ by
    obtain ⟨M, hM⟩ := (memBSSeq_def _).1 (mem_gammaDual_iff.1 ha _
      (by rw [← range_c0ToSeqLM 𝕜]; exact ⟨x, rfl⟩))
    exact ⟨M, fun n ↦ by simpa only [hf, c0ToSeqLM_apply] using hM ⟨n, rfl⟩⟩
  refine (memL1Seq_def a).2 (summable_of_sum_range_le (c := C) (fun _ ↦ norm_nonneg _) fun N ↦ ?_)
  cases N with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact (norm_nonneg (f 0)).trans (hC 0)
  | succ m =>
    obtain ⟨x, hx1, hxphase, _⟩ := exists_unit_c0_phase a (m + 1)
    have hsum : f m x = (((∑ k ∈ Finset.range (m + 1), ‖a k‖) : ℝ) : 𝕜) := by
      rw [hf]; push_cast; exact Finset.sum_congr rfl fun k hk ↦ hxphase k (Finset.mem_range.1 hk)
    calc ∑ k ∈ Finset.range (m + 1), ‖a k‖ = ‖f m x‖ := by
          rw [hsum, RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
      _ ≤ ‖f m‖ * ‖x‖ := (f m).le_opNorm x
      _ ≤ C * 1 := mul_le_mul (hC m) hx1 (norm_nonneg x) ((norm_nonneg (f m)).trans (hC m))
      _ = C := mul_one C

private lemma alphaDual_bv0_subset_l1 :
    alphaDual {x : ℕ → 𝕜 | MemBv0Seq x} ⊆ {a : ℕ → 𝕜 | MemL1Seq a} := by
  intro a ha
  let U : ℕ → ℕ → 𝕜 := fun n k ↦ if n ≤ k then a n else 0
  have hU : MemMatrixClass U (Set.range (lpToSeqLM 𝕜 1)) (Set.range (lpToSeqLM 𝕜 1)) := by
    rw [range_lpToSeqLM_one 𝕜]
    have hrow (n : ℕ) (y : ℕ → 𝕜) (hy : MemL1Seq y) : Summable fun k ↦ ‖U n k * y k‖ :=
      (((memL1Seq_def y).1 hy).mul_left ‖a n‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
        dsimp only [U]; split_ifs
        · rw [norm_mul]
        · rw [zero_mul, norm_zero]; exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    refine memMatrixClass_iff.2 ⟨fun n ↦ mem_betaDual_iff.2 fun y hy ↦
      ((memL1Seq_def _).2 (hrow n y hy)).memCSSeq, fun y hy ↦ ?_⟩
    obtain ⟨ylp, rfl⟩ : y ∈ Set.range (lpToSeqLM 𝕜 1) := by rw [range_lpToSeqLM_one 𝕜]; exact hy
    let x := bv0ToSeqLM 𝕜 ((bv0ForwardDiffEquiv 𝕜).symm ylp)
    have hx_bv0 : MemBv0Seq x := by
      have : x ∈ Set.range (bv0ToSeqLM 𝕜) := ⟨_, rfl⟩
      rwa [range_bv0ToSeqLM 𝕜] at this
    have hEq : matrixTransform U (lpToSeqLM 𝕜 1 ylp) = fun n ↦ a n * x n := funext fun n ↦ by
      rw [matrixTransform_apply, seriesLim_eq_tsum_of_summable_norm (hrow n _ hy),
        show x n = ∑' k, ylp (n + k) from bv0ToSeqLM_bv0ForwardDiffEquiv_symm 𝕜 ylp n,
        ← tsum_mul_left]
      have hsupp : Function.support (fun k ↦ U n k * lpToSeqLM 𝕜 1 ylp k) ⊆
          Set.range (fun k ↦ n + k) := fun k hk ↦ by
        by_contra h
        have hlt : ¬ n ≤ k := fun hle ↦ h ⟨k - n, by dsimp only; omega⟩
        exact hk (by simp [U, hlt])
      have hinj : Function.Injective (fun k : ℕ ↦ n + k) := add_right_injective n
      rw [← hinj.tsum_eq hsupp]
      exact tsum_congr fun k ↦ by simp [U, lpToSeqLM_apply]
    rw [hEq]; exact mem_alphaDual_iff.1 ha x hx_bv0
  let T := matrixTransformCLM (isBKSpace_lp_one 𝕜) (isBKSpace_lp_one 𝕜) hU
  refine (memL1Seq_def a).2 (summable_of_sum_range_le (c := ‖T‖) (fun _ ↦ norm_nonneg _) fun N ↦ ?_)
  cases N with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact norm_nonneg T
  | succ m =>
    have hTm (n : ℕ) : (T (lp.single 1 m 1) : ℕ → 𝕜) n = if n ≤ m then a n else 0 := by
      have h := congr_fun
        (matrixTransformCLM_apply (isBKSpace_lp_one 𝕜) (isBKSpace_lp_one 𝕜) hU (lp.single 1 m 1)) n
      rw [lpToSeqLM_apply, lp1_single_toSeq, matrixTransform_unitSeq] at h; exact h
    have hnorm : ‖T (lp.single 1 m 1)‖ = ∑ n ∈ Finset.range (m + 1), ‖a n‖ := by
      rw [norm_lp1_eq_tsum, tsum_eq_sum (s := Finset.range (m + 1))]
      · exact Finset.sum_congr rfl fun n hn ↦ by
          have hnm : n ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
          rw [hTm n, ite_eq_left_iff.mpr (fun h ↦ (h hnm).elim)]
      · intro n hn
        have hnot : ¬ n ≤ m := fun h ↦ hn (Finset.mem_range.2 (Nat.lt_succ_of_le h))
        rw [hTm n, ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim), norm_zero]
    calc ∑ n ∈ Finset.range (m + 1), ‖a n‖ = ‖T (lp.single 1 m 1)‖ := hnorm.symm
      _ ≤ ‖T‖ * ‖(lp.single 1 m (1 : 𝕜) : lp (fun _ : ℕ ↦ 𝕜) 1)‖ := T.le_opNorm _
      _ = ‖T‖ := by simp

private lemma alphaDual_cs_subset_l1 :
    alphaDual {x : ℕ → 𝕜 | MemCSSeq x} ⊆ {a : ℕ → 𝕜 | MemL1Seq a} := by
  intro a ha
  let M : ℕ → ℕ → 𝕜 := fun n k ↦ a n * (bvBackDiffMatrix : ℕ → ℕ → 𝕜) n k
  have hM_lt : IsLowerTriangularMatrix M := (isLowerTriangularMatrix_def _).2 fun n k h ↦ by
    dsimp only [M]; rw [bvBackDiffMatrix_eq_zero_of_lt h, mul_zero]
  have hM_apply (f : ℕ → 𝕜) (n : ℕ) :
      matrixTransform M f n = a n * matrixTransform bvBackDiffMatrix f n := by
    rw [hM_lt.matrixTransform_apply, isLowerTriangularMatrix_bvBackDiffMatrix.matrixTransform_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [M]; ring
  have hA : MemMatrixClass M (Set.range (c0ToSeqLM 𝕜)) (Set.range (lpToSeqLM 𝕜 1)) := by
    rw [range_c0ToSeqLM 𝕜, range_lpToSeqLM_one 𝕜]
    refine memMatrixClass_iff.2 ⟨fun n ↦ mem_betaDual_iff.2 fun f _ ↦ hM_lt.memCSSeq_mul f n,
      fun f hf ↦ ?_⟩
    have hx_cs : MemCSSeq (matrixTransform bvBackDiffMatrix f) := (memCSSeq_def _).2 ⟨0, by
      rw [show (fun n ↦ ∑ j ∈ Finset.range (n + 1), matrixTransform bvBackDiffMatrix f j) = f from
        funext fun n ↦ by
          rw [← matrixTransform_sumTriangleMatrix_apply,
            matrixTransform_sumTriangleMatrix_bvBackDiffMatrix]]
      exact (memC0Seq_def f).1 hf⟩
    rw [funext (hM_apply f)]; exact mem_alphaDual_iff.1 ha _ hx_cs
  let T := matrixTransformCLM (isBKSpace_c0 𝕜) (isBKSpace_lp_one 𝕜) hA
  refine (memL1Seq_def a).2 (summable_of_sum_range_le (c := ‖T‖) (fun _ ↦ norm_nonneg _) fun N ↦ ?_)
  cases N with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact norm_nonneg T
  | succ m =>
    let f : C₀(ℕ, 𝕜) :=
      ∑ j ∈ Finset.range (m + 1), ZeroAtInftyContinuousMap.single j (if Even j then (1 : 𝕜) else 0)
    have hf_val (k : ℕ) : f k = if k ≤ m ∧ Even k then 1 else 0 := by
      simp only [f, ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply,
        ZeroAtInftyContinuousMap.single_apply]
      by_cases hkm : k ≤ m
      · rw [Finset.sum_eq_single k (fun _ _ h ↦ by simp [Ne.symm h])
          (fun h ↦ (h (Finset.mem_range.2 (Nat.lt_succ_of_le hkm))).elim)]; simp [hkm]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hkm h.1).elim)]
        exact Finset.sum_eq_zero fun j hj ↦ by
          have := Finset.mem_range.1 hj; simp [show k ≠ j by omega]
    have hf_norm : ‖f‖ ≤ 1 := (ZeroAtInftyContinuousMap.norm_le zero_le_one).2 fun k ↦ by
      rw [hf_val k]; split_ifs <;> simp
    have hTf_norm (k : ℕ) (hk : k ≤ m) : ‖(T f : ℕ → 𝕜) k‖ = ‖a k‖ := by
      have h := congr_fun (matrixTransformCLM_apply (isBKSpace_c0 𝕜) (isBKSpace_lp_one 𝕜) hA f) k
      rw [lpToSeqLM_apply, hM_apply] at h; rw [h]
      cases k with
      | zero => rw [matrixTransform_bvBackDiffMatrix_zero, c0ToSeqLM_apply, hf_val 0]; simp
      | succ r =>
        rw [matrixTransform_bvBackDiffMatrix_succ, c0ToSeqLM_apply, c0ToSeqLM_apply,
          hf_val (r + 1), hf_val r]
        have hr : r ≤ m := Nat.le_of_succ_le hk
        by_cases hev : Even r
        · have hodd : ¬ Even (r + 1) := by simpa [Nat.even_add_one] using hev
          simp [hk, hr, hev, hodd]
        · have hev1 : Even (r + 1) := Nat.even_add_one.2 hev
          simp [hk, hr, hev, hev1]
    calc ∑ k ∈ Finset.range (m + 1), ‖a k‖
        = ∑ k ∈ Finset.range (m + 1), ‖(T f : ℕ → 𝕜) k‖ := Finset.sum_congr rfl fun k hk ↦
          (hTf_norm k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).symm
      _ ≤ ∑' k, ‖(T f : ℕ → 𝕜) k‖ := (summable_norm_of_lp1 (T f)).sum_le_tsum _ fun _ _ ↦
          norm_nonneg _
      _ = ‖T f‖ := (norm_lp1_eq_tsum (T f)).symm
      _ ≤ ‖T‖ * ‖f‖ := T.le_opNorm f
      _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left hf_norm (norm_nonneg T)
      _ = ‖T‖ := mul_one ‖T‖

private lemma bv0_subset_betaDual_bs :
    {a : ℕ → 𝕜 | MemBv0Seq a} ⊆ betaDual {x : ℕ → 𝕜 | MemBSSeq x} := by
  intro a ha; obtain ⟨ha_bv, ha_c0⟩ := (memBv0Seq_def a).1 ha
  refine mem_betaDual_iff.2 fun x hx ↦ ?_
  let S : ℕ → 𝕜 := fun k ↦ ∑ j ∈ Finset.range (k + 1), x j
  obtain ⟨M, hM⟩ := (memBSSeq_def x).1 hx
  have hdiff_sum : Summable fun k ↦ ‖(a k - a (k + 1)) * S k‖ :=
    ((((memBvSeq_def a).1 ha_bv).congr fun _ ↦ norm_sub_rev _ _).mul_right M).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM ⟨k, rfl⟩) (norm_nonneg _)
  have htail0 : Tendsto (fun n ↦ a n * S n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun n ↦ ‖a n‖ * M) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_zero_iff_norm_tendsto_zero.1 ((memC0Seq_def a).1 ha_c0)).mul_const M
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM ⟨n, rfl⟩) (norm_nonneg _)) h0
  refine (memCSSeq_def _).2 ⟨∑' k, (a k - a (k + 1)) * S k, ?_⟩
  have hlim := hdiff_sum.of_norm.hasSum.tendsto_sum_nat.add htail0
  rw [add_zero] at hlim; exact hlim.congr fun n ↦ (abel_sum_eq a x n).symm

private lemma bs_subset_gammaDual_bv :
    {a : ℕ → 𝕜 | MemBSSeq a} ⊆ gammaDual {x : ℕ → 𝕜 | MemBvSeq x} := by
  intro a ha; obtain ⟨M, hM⟩ := (memBSSeq_def a).1 ha
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ⟨0, rfl⟩)
  refine mem_gammaDual_iff.2 fun x hx ↦ ?_
  obtain ⟨B, hB⟩ := (memLInftySeq_def x).1 hx.memConvergentSeq.memLInftySeq
  have hB0 : 0 ≤ B := (norm_nonneg (x 0)).trans (hB ⟨0, rfl⟩)
  have hx_rev : Summable fun k ↦ ‖x k - x (k + 1)‖ :=
    ((memBvSeq_def x).1 hx).congr fun _ ↦ norm_sub_rev _ _
  refine (memBSSeq_def _).2 ⟨(∑' k, ‖x k - x (k + 1)‖) * M + B * M,
    Set.forall_mem_range.2 fun n ↦ ?_⟩
  rw [show ∑ k ∈ Finset.range (n + 1), a k * x k = ∑ k ∈ Finset.range (n + 1), x k * a k from
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _, abel_sum_eq x a n]
  calc ‖(∑ k ∈ Finset.range n, (x k - x (k + 1)) * ∑ j ∈ Finset.range (k + 1), a j) +
          x n * ∑ j ∈ Finset.range (n + 1), a j‖
      ≤ (∑ k ∈ Finset.range n, ‖x k - x (k + 1)‖ * M) + B * M := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM ⟨k, rfl⟩) (norm_nonneg _))
        · rw [norm_mul]; exact mul_le_mul (hB ⟨n, rfl⟩) (hM ⟨n, rfl⟩) (norm_nonneg _) hB0
    _ = (∑ k ∈ Finset.range n, ‖x k - x (k + 1)‖) * M + B * M := by rw [Finset.sum_mul]
    _ ≤ (∑' k, ‖x k - x (k + 1)‖) * M + B * M := by
        gcongr; exact hx_rev.sum_le_tsum (Finset.range n) fun _ _ ↦ norm_nonneg _

private lemma gammaDual_bv0_subset_bs :
    gammaDual {x : ℕ → 𝕜 | MemBv0Seq x} ⊆ {a : ℕ → 𝕜 | MemBSSeq a} := by
  intro a ha
  let f : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) := fun n ↦
    ∑ k ∈ Finset.range (n + 1), a k • (((isBKSpace_bv0Submodule 𝕜).coordCLM k).comp
      (bv0ForwardDiffEquiv 𝕜).symm.toContinuousLinearMap)
  have hf (n : ℕ) (y : lp (fun _ : ℕ ↦ 𝕜) 1) :
      f n y = ∑ k ∈ Finset.range (n + 1),
        a k * bv0ToSeqLM 𝕜 ((bv0ForwardDiffEquiv 𝕜).symm y) k := by simp [f, smul_eq_mul]
  obtain ⟨C, hC⟩ := banach_steinhaus (g := f) fun y ↦ by
    have hx : bv0ToSeqLM 𝕜 ((bv0ForwardDiffEquiv 𝕜).symm y) ∈ {z : ℕ → 𝕜 | MemBv0Seq z} := by
      rw [← range_bv0ToSeqLM 𝕜]; exact ⟨_, rfl⟩
    obtain ⟨M, hM⟩ := (memBSSeq_def _).1 (mem_gammaDual_iff.1 ha _ hx)
    exact ⟨M, fun n ↦ by simpa only [hf] using hM ⟨n, rfl⟩⟩
  refine (memBSSeq_def a).2 ⟨C, Set.forall_mem_range.2 fun n ↦ ?_⟩
  let en : lp (fun _ : ℕ ↦ 𝕜) 1 := lp.single 1 n 1
  have hfn : f n en = ∑ k ∈ Finset.range (n + 1), a k := by
    rw [hf]
    exact Finset.sum_congr rfl fun k hk ↦ by
      have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      rw [bv0_tail_single n k, ite_eq_left_iff.mpr (fun h ↦ (h hkn).elim), mul_one]
  calc ‖∑ k ∈ Finset.range (n + 1), a k‖ = ‖f n en‖ := by rw [hfn]
    _ ≤ ‖f n‖ * ‖en‖ := (f n).le_opNorm en
    _ = ‖f n‖ := by simp [en]
    _ ≤ C := hC n

private lemma gammaDual_cs_subset_bv :
    gammaDual {x : ℕ → 𝕜 | MemCSSeq x} ⊆ {a : ℕ → 𝕜 | MemBvSeq a} := by
  intro a ha
  let g : ℕ → StrongDual 𝕜 C₀(ℕ, 𝕜) := fun n ↦
    (∑ k ∈ Finset.range n, (a k - a (k + 1)) • (isBKSpace_c0 𝕜).coordCLM k) +
      a n • (isBKSpace_c0 𝕜).coordCLM n
  have hg (n : ℕ) (f : C₀(ℕ, 𝕜)) :
      g n f = ∑ k ∈ Finset.range (n + 1),
        a k * matrixTransform bvBackDiffMatrix (c0ToSeqLM 𝕜 f) k := by
    have hSx (k : ℕ) : ∑ j ∈ Finset.range (k + 1),
        matrixTransform bvBackDiffMatrix (c0ToSeqLM 𝕜 f) j = f k := by
      rw [← matrixTransform_sumTriangleMatrix_apply,
        matrixTransform_sumTriangleMatrix_bvBackDiffMatrix, c0ToSeqLM_apply]
    rw [abel_sum_eq a (matrixTransform bvBackDiffMatrix (c0ToSeqLM 𝕜 f)) n]
    simp_rw [hSx]; simp [g, smul_eq_mul, c0ToSeqLM_apply]
  obtain ⟨C, hC⟩ := banach_steinhaus (g := g) fun f ↦ by
    have hx_cs : MemCSSeq (matrixTransform bvBackDiffMatrix (c0ToSeqLM 𝕜 f)) := (memCSSeq_def _).2
      ⟨0, by
        rw [show (fun n ↦ ∑ j ∈ Finset.range (n + 1),
            matrixTransform bvBackDiffMatrix (c0ToSeqLM 𝕜 f) j) = ⇑f from funext fun n ↦ by
          rw [← matrixTransform_sumTriangleMatrix_apply,
            matrixTransform_sumTriangleMatrix_bvBackDiffMatrix, c0ToSeqLM_apply],
          ← Nat.cofinite_eq_atTop]
        exact f.tendsto_cofinite⟩
    obtain ⟨M, hM⟩ := (memBSSeq_def _).1 (mem_gammaDual_iff.1 ha _ hx_cs)
    exact ⟨M, fun n ↦ by simpa only [hg] using hM ⟨n, rfl⟩⟩
  have hsum : Summable fun k ↦ ‖a k - a (k + 1)‖ :=
    summable_of_sum_range_le (c := C) (fun _ ↦ norm_nonneg _) fun n ↦ by
      obtain ⟨f, hf1, hfphase, hf0⟩ := exists_unit_c0_phase (fun k ↦ a k - a (k + 1)) n
      have hgn : g n f = (((∑ k ∈ Finset.range n, ‖a k - a (k + 1)‖) : ℝ) : 𝕜) := by
        simp only [g, add_apply, sum_apply, smul_apply, IsBKSpace.coordCLM_apply, c0ToSeqLM_apply,
          smul_eq_mul, hf0 n le_rfl, mul_zero, add_zero]
        push_cast; exact Finset.sum_congr rfl fun k hk ↦ hfphase k (Finset.mem_range.1 hk)
      calc ∑ k ∈ Finset.range n, ‖a k - a (k + 1)‖ = ‖g n f‖ := by
            rw [hgn, RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
        _ ≤ ‖g n‖ * ‖f‖ := (g n).le_opNorm f
        _ ≤ C * 1 := mul_le_mul (hC n) hf1 (norm_nonneg f) ((norm_nonneg (g n)).trans (hC n))
        _ = C := mul_one C
  exact (memBvSeq_def a).2 (hsum.congr fun _ ↦ norm_sub_rev _ _)

/-- `c₀^α = ℓ₁`. -/
theorem alphaDual_c0_eq_l1 : alphaDual {x : ℕ → 𝕜 | MemC0Seq x} = {a | MemL1Seq a} :=
  Set.Subset.antisymm
    ((alphaDual_subset_betaDual _).trans
      ((betaDual_subset_gammaDual _).trans gammaDual_c0_subset_l1))
    (l1_sub_alpha_lInfty.trans (alphaDual_antitone (sub_c0_c.trans sub_c_lInfty)))

/-- `c^α = ℓ₁`. -/
theorem alphaDual_c_eq_l1 : alphaDual {x : ℕ → 𝕜 | MemConvergentSeq x} = {a | MemL1Seq a} :=
  Set.Subset.antisymm ((alphaDual_antitone sub_c0_c).trans alphaDual_c0_eq_l1.subset)
    (l1_sub_alpha_lInfty.trans (alphaDual_antitone sub_c_lInfty))

/-- `ℓ_∞^α = ℓ₁`. -/
theorem alphaDual_lInfty_eq_l1 : alphaDual {x : ℕ → 𝕜 | MemLInftySeq x} = {a | MemL1Seq a} :=
  Set.Subset.antisymm ((alphaDual_antitone sub_c_lInfty).trans alphaDual_c_eq_l1.subset)
    l1_sub_alpha_lInfty

/-- `ℓ₁^α = ℓ_∞`. -/
theorem alphaDual_l1_eq_lInfty : alphaDual {x : ℕ → 𝕜 | MemL1Seq x} = {a | MemLInftySeq a} :=
  Set.Subset.antisymm
    ((alphaDual_subset_betaDual _).trans
      ((betaDual_subset_gammaDual _).trans gammaDual_l1_subset_lInfty))
    lInfty_sub_alpha_l1

/-- `cs^α = ℓ₁`. -/
theorem alphaDual_cs_eq_l1 : alphaDual {x : ℕ → 𝕜 | MemCSSeq x} = {a | MemL1Seq a} :=
  Set.Subset.antisymm alphaDual_cs_subset_l1
    (l1_sub_alpha_lInfty.trans (alphaDual_antitone (sub_cs_bs.trans sub_bs_lInfty)))

/-- `bs^α = ℓ₁`. -/
theorem alphaDual_bs_eq_l1 : alphaDual {x : ℕ → 𝕜 | MemBSSeq x} = {a | MemL1Seq a} :=
  Set.Subset.antisymm ((alphaDual_antitone sub_cs_bs).trans alphaDual_cs_subset_l1)
    (l1_sub_alpha_lInfty.trans (alphaDual_antitone sub_bs_lInfty))

/-- `bv₀^α = ℓ₁`. -/
theorem alphaDual_bv0_eq_l1 : alphaDual {x : ℕ → 𝕜 | MemBv0Seq x} = {a | MemL1Seq a} :=
  Set.Subset.antisymm alphaDual_bv0_subset_l1
    (l1_sub_alpha_lInfty.trans
      (alphaDual_antitone ((sub_bv0_bv.trans sub_bv_c).trans sub_c_lInfty)))

/-- `bv^α = ℓ₁`. -/
theorem alphaDual_bv_eq_l1 : alphaDual {x : ℕ → 𝕜 | MemBvSeq x} = {a | MemL1Seq a} :=
  Set.Subset.antisymm ((alphaDual_antitone sub_bv0_bv).trans alphaDual_bv0_subset_l1)
    (l1_sub_alpha_lInfty.trans (alphaDual_antitone (sub_bv_c.trans sub_c_lInfty)))

/-- `c₀^β = ℓ₁`. -/
theorem betaDual_c0_eq_l1 : betaDual {x : ℕ → 𝕜 | MemC0Seq x} = {a | MemL1Seq a} :=
  Set.ext fun a ↦ (mem_betaDual_c0_iff a).trans (memL1Seq_def a).symm

/-- `c^β = ℓ₁`. -/
theorem betaDual_c_eq_l1 : betaDual {x : ℕ → 𝕜 | MemConvergentSeq x} = {a | MemL1Seq a} :=
  Set.ext fun a ↦ (mem_betaDual_convergentSeq_iff a).trans (memL1Seq_def a).symm

/-- `ℓ_∞^β = ℓ₁`. -/
theorem betaDual_lInfty_eq_l1 : betaDual {x : ℕ → 𝕜 | MemLInftySeq x} = {a | MemL1Seq a} :=
  Set.ext fun a ↦ (mem_betaDual_lInfty_iff a).trans (memL1Seq_def a).symm

/-- `ℓ₁^β = ℓ_∞`. -/
theorem betaDual_l1_eq_lInfty : betaDual {x : ℕ → 𝕜 | MemL1Seq x} = {a | MemLInftySeq a} :=
  Set.Subset.antisymm ((betaDual_subset_gammaDual _).trans gammaDual_l1_subset_lInfty)
    (lInfty_sub_alpha_l1.trans (alphaDual_subset_betaDual _))

/-- `cs^β = bv`. -/
theorem betaDual_cs_eq_bv : betaDual {x : ℕ → 𝕜 | MemCSSeq x} = {a | MemBvSeq a} :=
  SequenceSpace.betaDual_cs_eq_bv

/-- `bs^β = bv₀`. -/
theorem betaDual_bs_eq_bv0 : betaDual {x : ℕ → 𝕜 | MemBSSeq x} = {a | MemBv0Seq a} := by
  refine Set.Subset.antisymm ?_ bv0_subset_betaDual_bs
  intro a ha
  have ha_bv : MemBvSeq a := by
    have hcs : a ∈ betaDual {x : ℕ → 𝕜 | MemCSSeq x} := betaDual_antitone sub_cs_bs ha
    rwa [SequenceSpace.betaDual_cs_eq_bv] at hcs
  have ha_c0 : MemC0Seq a := by
    have hprod := (mem_betaDual_iff.1 ha _ memBSSeq_altOne).memC0Seq
    rw [memC0Seq_def, tendsto_zero_iff_norm_tendsto_zero] at hprod ⊢
    exact hprod.congr fun k ↦ by rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one]
  exact (memBv0Seq_def a).2 ⟨ha_bv, ha_c0⟩

/-- `bv^β = cs`. -/
theorem betaDual_bv_eq_cs : betaDual {x : ℕ → 𝕜 | MemBvSeq x} = {a | MemCSSeq a} :=
  SequenceSpace.betaDual_bv_eq_cs

/-- `bv₀^β = bs`. -/
theorem betaDual_bv0_eq_bs : betaDual {x : ℕ → 𝕜 | MemBv0Seq x} = {a | MemBSSeq a} := by
  refine Set.Subset.antisymm ((betaDual_subset_gammaDual _).trans gammaDual_bv0_subset_bs) ?_
  intro a ha; refine mem_betaDual_iff.2 fun x hx ↦ ?_
  have hsym := mem_betaDual_iff.1 (bv0_subset_betaDual_bs hx) a ha
  rwa [show (fun k ↦ x k * a k) = fun k ↦ a k * x k from funext fun _ ↦ mul_comm _ _] at hsym

/-- `c₀^γ = ℓ₁`. -/
theorem gammaDual_c0_eq_l1 : gammaDual {x : ℕ → 𝕜 | MemC0Seq x} = {a | MemL1Seq a} :=
  Set.Subset.antisymm gammaDual_c0_subset_l1
    (alphaDual_c0_eq_l1.symm.subset.trans
      ((alphaDual_subset_betaDual _).trans (betaDual_subset_gammaDual _)))

/-- `c^γ = ℓ₁`. -/
theorem gammaDual_c_eq_l1 : gammaDual {x : ℕ → 𝕜 | MemConvergentSeq x} = {a | MemL1Seq a} :=
  Set.Subset.antisymm ((gammaDual_antitone sub_c0_c).trans gammaDual_c0_subset_l1)
    (alphaDual_c_eq_l1.symm.subset.trans
      ((alphaDual_subset_betaDual _).trans (betaDual_subset_gammaDual _)))

/-- `ℓ_∞^γ = ℓ₁`. -/
theorem gammaDual_lInfty_eq_l1 : gammaDual {x : ℕ → 𝕜 | MemLInftySeq x} = {a | MemL1Seq a} :=
  Set.Subset.antisymm ((gammaDual_antitone sub_c_lInfty).trans gammaDual_c_eq_l1.subset)
    (alphaDual_lInfty_eq_l1.symm.subset.trans
      ((alphaDual_subset_betaDual _).trans (betaDual_subset_gammaDual _)))

/-- `ℓ₁^γ = ℓ_∞`. -/
theorem gammaDual_l1_eq_lInfty : gammaDual {x : ℕ → 𝕜 | MemL1Seq x} = {a | MemLInftySeq a} :=
  Set.Subset.antisymm gammaDual_l1_subset_lInfty
    (lInfty_sub_alpha_l1.trans ((alphaDual_subset_betaDual _).trans (betaDual_subset_gammaDual _)))

/-- `bs^γ = bv`. -/
theorem gammaDual_bs_eq_bv : gammaDual {x : ℕ → 𝕜 | MemBSSeq x} = {a | MemBvSeq a} := by
  refine Set.Subset.antisymm ((gammaDual_antitone sub_cs_bs).trans gammaDual_cs_subset_bv) ?_
  intro a ha; refine mem_gammaDual_iff.2 fun x hx ↦ ?_
  have hsym := mem_gammaDual_iff.1 (bs_subset_gammaDual_bv hx) a ha
  rwa [show (fun k ↦ x k * a k) = fun k ↦ a k * x k from funext fun _ ↦ mul_comm _ _] at hsym

/-- `cs^γ = bv`. -/
theorem gammaDual_cs_eq_bv : gammaDual {x : ℕ → 𝕜 | MemCSSeq x} = {a | MemBvSeq a} :=
  Set.Subset.antisymm gammaDual_cs_subset_bv
    (gammaDual_bs_eq_bv.symm.subset.trans (gammaDual_antitone sub_cs_bs))

/-- `bv^γ = bs`. -/
theorem gammaDual_bv_eq_bs : gammaDual {x : ℕ → 𝕜 | MemBvSeq x} = {a | MemBSSeq a} :=
  Set.Subset.antisymm ((gammaDual_antitone sub_bv0_bv).trans gammaDual_bv0_subset_bs)
    bs_subset_gammaDual_bv

/-- `bv₀^γ = bs`. -/
theorem gammaDual_bv0_eq_bs : gammaDual {x : ℕ → 𝕜 | MemBv0Seq x} = {a | MemBSSeq a} :=
  Set.Subset.antisymm gammaDual_bv0_subset_bs
    (bs_subset_gammaDual_bv.trans (gammaDual_antitone sub_bv0_bv))

end ClassicalDuals

/-! ### Section 3: Continuous Duals `c₀* ≃ₗᵢ ℓ₁`, `c* ≃ₗᵢ ℓ₁`, and `‖a‖_β = ‖a‖₁` -/

section ContinuousDuals

/-- Linear isometric isomorphism `c₀* ≃ₗᵢ[𝕜] ℓ₁`. -/
noncomputable def c0StrongDualEquivL1 (𝕜 : Type*) [RCLike 𝕜] :
    StrongDual 𝕜 C₀(ℕ, 𝕜) ≃ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 :=
  (ZeroAtInftyContinuousMap.dualEquiv (𝕜 := 𝕜) (ι := ℕ)).symm

@[simp]
theorem c0StrongDualEquivL1_apply {𝕜 : Type*} [RCLike 𝕜]
    (Λ : StrongDual 𝕜 C₀(ℕ, 𝕜)) (k : ℕ) :
    c0StrongDualEquivL1 𝕜 Λ k = Λ (ZeroAtInftyContinuousMap.single k 1) :=
  ZeroAtInftyContinuousMap.dualEquiv_symm_apply Λ k

private noncomputable def cStrongDualToL1Fun {𝕜 : Type*} [RCLike 𝕜]
    (Λ : StrongDual 𝕜 (ConvergentSeq 𝕜)) : ℕ → 𝕜
  | 0 => Λ (cConstOne 𝕜) - ∑' k, Λ (cSingle 𝕜 k 1)
  | k + 1 => Λ (cSingle 𝕜 k 1)

private lemma memℓp_cStrongDualToL1Fun {𝕜 : Type*} [RCLike 𝕜]
    (Λ : StrongDual 𝕜 (ConvergentSeq 𝕜)) : Memℓp (cStrongDualToL1Fun Λ) 1 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one]
  rw [← summable_nat_add_iff 1]
  simpa [cStrongDualToL1Fun] using summable_norm_strongDual_cSingle 𝕜 Λ

private noncomputable def cStrongDualFromL1 {𝕜 : Type*} [RCLike 𝕜]
    (a : lp (fun _ : ℕ ↦ 𝕜) 1) : StrongDual 𝕜 (ConvergentSeq 𝕜) := by
  have ha1 := summable_norm_of_lp1 a
  have ha_sum : Summable fun k ↦ ‖a (k + 1)‖ := (summable_nat_add_iff 1).2 ha1
  have hprod (x : ConvergentSeq 𝕜) : Summable fun k ↦ a (k + 1) * x.1 k :=
    ((ha_sum.mul_right ‖x‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 k)
        (norm_nonneg _)).of_norm
  let L : ConvergentSeq 𝕜 →ₗ[𝕜] 𝕜 :=
    { toFun x := a 0 * cLimCLM 𝕜 x + ∑' k, a (k + 1) * x.1 k
      map_add' x y := by
        simp only [map_add, mul_add, Submodule.coe_add, lp.coeFn_add, Pi.add_apply]
        rw [(hprod x).tsum_add (hprod y)]; ring
      map_smul' c x := by
        simp only [map_smul, RingHom.id_apply, smul_eq_mul, Submodule.coe_smul_of_tower,
          lp.coeFn_smul, Pi.smul_apply]
        rw [show (fun k ↦ a (k + 1) * (c * x.1 k)) = fun k ↦ c * (a (k + 1) * x.1 k) from
          funext fun _ ↦ by ring, tsum_mul_left]; ring }
  refine LinearMap.mkContinuous L ‖a‖ fun x ↦ ?_
  calc ‖L x‖ ≤ ‖a 0 * cLimCLM 𝕜 x‖ + ‖∑' k, a (k + 1) * x.1 k‖ := norm_add_le _ _
    _ ≤ ‖a 0‖ * ‖x‖ + (∑' k, ‖a (k + 1)‖) * ‖x‖ := by
        refine add_le_add ?_ ?_
        · rw [norm_mul]
          exact mul_le_mul_of_nonneg_left
            (by simpa [norm_cLimCLM] using (cLimCLM 𝕜).le_opNorm x) (norm_nonneg _)
        · rw [← tsum_mul_right]
          exact (norm_tsum_le_tsum_norm (hprod x).norm).trans
            ((hprod x).norm.tsum_le_tsum (fun k ↦ by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 k)
                (norm_nonneg _)) (ha_sum.mul_right ‖x‖))
    _ = ‖a‖ * ‖x‖ := by rw [norm_lp1_eq_tsum a, ha1.tsum_eq_zero_add, add_mul]

/-- Linear isometric isomorphism `c* ≃ₗᵢ[𝕜] ℓ₁`. -/
noncomputable def cStrongDualEquivL1 (𝕜 : Type*) [RCLike 𝕜] :
    StrongDual 𝕜 (ConvergentSeq 𝕜) ≃ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 where
  toFun Λ := ⟨cStrongDualToL1Fun Λ, memℓp_cStrongDualToL1Fun Λ⟩
  map_add' Λ₁ Λ₂ := by
    ext n; cases n with
    | zero =>
      change (Λ₁ + Λ₂) (cConstOne 𝕜) - ∑' k, (Λ₁ + Λ₂) (cSingle 𝕜 k 1) =
        (Λ₁ (cConstOne 𝕜) - ∑' k, Λ₁ (cSingle 𝕜 k 1)) +
          (Λ₂ (cConstOne 𝕜) - ∑' k, Λ₂ (cSingle 𝕜 k 1))
      simp only [add_apply]
      rw [(summable_norm_strongDual_cSingle 𝕜 Λ₁).of_norm.tsum_add
        (summable_norm_strongDual_cSingle 𝕜 Λ₂).of_norm]; ring
    | succ _ => rfl
  map_smul' c Λ := by
    ext n; cases n with
    | zero =>
      change (c • Λ) (cConstOne 𝕜) - ∑' k, (c • Λ) (cSingle 𝕜 k 1) =
        c * (Λ (cConstOne 𝕜) - ∑' k, Λ (cSingle 𝕜 k 1))
      simp only [smul_apply, smul_eq_mul]; rw [tsum_mul_left]; ring
    | succ _ => rfl
  invFun := cStrongDualFromL1
  left_inv Λ := by
    ext x
    change (Λ (cConstOne 𝕜) - ∑' k, Λ (cSingle 𝕜 k 1)) * cLimCLM 𝕜 x +
      ∑' k, Λ (cSingle 𝕜 k 1) * x.1 k = Λ x
    exact (convergentSeq_strongDual_apply 𝕜 Λ x).symm
  right_inv a := by
    have hsingle (k : ℕ) : cStrongDualFromL1 a (cSingle 𝕜 k 1) = a (k + 1) := by
      change a 0 * cLimCLM 𝕜 (cSingle 𝕜 k 1) + ∑' j, a (j + 1) * (cSingle 𝕜 k 1).1 j = _
      rw [cLimCLM_cSingle, mul_zero, zero_add]
      rw [show (fun j ↦ a (j + 1) * (cSingle 𝕜 k 1).1 j) = fun j ↦ if j = k then a (k + 1) else 0
        from funext fun j ↦ by rw [cSingle_apply]; split_ifs with h <;> simp [h], tsum_ite_eq]
    ext n; cases n with
    | zero =>
      change cStrongDualFromL1 a (cConstOne 𝕜) - ∑' k, cStrongDualFromL1 a (cSingle 𝕜 k 1) = a 0
      simp_rw [hsingle]
      change a 0 * cLimCLM 𝕜 (cConstOne 𝕜) + ∑' k, a (k + 1) * (cConstOne 𝕜).1 k -
        ∑' k, a (k + 1) = a 0
      simp [cLimCLM_cConstOne, cConstOne_apply]
    | succ k => exact hsingle k
  norm_map' Λ := by
    let y : lp (fun _ : ℕ ↦ 𝕜) 1 := ⟨cStrongDualToL1Fun Λ, memℓp_cStrongDualToL1Fun Λ⟩
    change ‖y‖ = ‖Λ‖
    rw [norm_lp1_eq_tsum y, (summable_norm_of_lp1 y).tsum_eq_zero_add,
      norm_convergentSeq_strongDual_eq 𝕜 Λ]; rfl

@[simp]
theorem cStrongDualEquivL1_zero {𝕜 : Type*} [RCLike 𝕜] (Λ : StrongDual 𝕜 (ConvergentSeq 𝕜)) :
    cStrongDualEquivL1 𝕜 Λ 0 = Λ (cConstOne 𝕜) - ∑' k, Λ (cSingle 𝕜 k 1) := (rfl)

@[simp]
theorem cStrongDualEquivL1_succ {𝕜 : Type*} [RCLike 𝕜]
    (Λ : StrongDual 𝕜 (ConvergentSeq 𝕜)) (k : ℕ) :
    cStrongDualEquivL1 𝕜 Λ (k + 1) = Λ (cSingle 𝕜 k 1) := (rfl)

/-- For every `a ∈ ℓ_∞^β`, the `β`-dual norm relative to `ℓ_∞` equals `∑' k, ‖a k‖`. -/
theorem betaDualNorm_lInfty_eq_l1Norm {𝕜 : Type*} [RCLike 𝕜] {a : ℕ → 𝕜}
    (ha : a ∈ betaDual {x : ℕ → 𝕜 | MemLInftySeq x}) :
    betaDualNorm (lpToSeqLM 𝕜 ∞) a = ∑' k, ‖a k‖ :=
  betaDualNorm_lp_infty_eq_tsum ((mem_betaDual_lInfty_iff a).1 ha)

end ContinuousDuals

/-! ### Section 4–6: Matrix Continuity, Target Domains, and Başar–Altay Dual Matrices -/

section MatrixTools

variable {𝕜 E F : Type*} [RCLike 𝕜]

/-- Every matrix transformation between Banach BK-spaces induces a unique continuous linear map. -/
theorem existsUnique_clm_of_memMatrixClass
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {ιE : E →ₗ[𝕜] (ℕ → 𝕜)} {ιF : F →ₗ[𝕜] (ℕ → 𝕜)}
    (hE : IsBKSpace ιE) (hF : IsBKSpace ιF) {A : ℕ → ℕ → 𝕜}
    (hA : MemMatrixClass A (Set.range ιE) (Set.range ιF)) :
    ∃! T : E →L[𝕜] F, ∀ x : E, ιF (T x) = matrixTransform A (ιE x) :=
  ⟨matrixTransformCLM hE hF hA, matrixTransformCLM_apply hE hF hA, fun _ hT ↦ by
    ext x; exact hF.injective ((hT x).trans (matrixTransformCLM_apply hE hF hA x).symm)⟩

/-- Başar–Altay target matrix domain characterization: for any triangle matrix `U`,
`A ∈ (X : Y_U) ↔ U A ∈ (X : Y)`. -/
theorem memMatrixClass_matrixDomain_iff_triMatrixMul {U A : ℕ → ℕ → 𝕜}
    (hU : IsTriangleMatrix U) (X Y : Set (ℕ → 𝕜)) :
    MemMatrixClass A X (matrixDomain U Y) ↔ MemMatrixClass (triMatrixMul U A) X Y :=
  hU.memMatrixClass_matrixDomain_iff X Y

/-- Başar–Altay matrix `C = (c_{nk})` with `c_{nk} = a_n v_{nk}` (`k ≤ n`) and `0` (`k > n`),
where `V = U⁻¹`, used to characterize `λ_U^α`. -/
noncomputable def basarAltayAMatrix (a : ℕ → 𝕜) (U : ℕ → ℕ → 𝕜) : ℕ → ℕ → 𝕜 :=
  fun n k ↦ if k ≤ n then a n * triMatrixInv U n k else 0

theorem basarAltayAMatrix_def (a : ℕ → 𝕜) (U : ℕ → ℕ → 𝕜) :
    basarAltayAMatrix a U = fun n k ↦ if k ≤ n then a n * triMatrixInv U n k else 0 := (rfl)

@[simp]
theorem basarAltayAMatrix_apply (a : ℕ → 𝕜) (U : ℕ → ℕ → 𝕜) (n k : ℕ) :
    basarAltayAMatrix a U n k = if k ≤ n then a n * triMatrixInv U n k else 0 := (rfl)

theorem isLowerTriangularMatrix_basarAltayAMatrix (a : ℕ → 𝕜) (U : ℕ → ℕ → 𝕜) :
    IsLowerTriangularMatrix (basarAltayAMatrix a U) :=
  (isLowerTriangularMatrix_def _).2 fun _ _ h ↦ by simp [not_le.2 h]

/-- Başar–Altay matrix `B^U = (b_{nk})` with `b_{nk} = ∑_{j=k}^n a_j v_{jk}` (`k ≤ n`) and
`0` (`k > n`), where `V = U⁻¹`, used to characterize `λ_U^β` and `λ_U^γ`. -/
noncomputable def basarAltayBMatrix (a : ℕ → 𝕜) (U : ℕ → ℕ → 𝕜) : ℕ → ℕ → 𝕜 :=
  fun n k ↦ ∑ j ∈ Finset.Icc k n, a j * triMatrixInv U j k

theorem basarAltayBMatrix_def (a : ℕ → 𝕜) (U : ℕ → ℕ → 𝕜) :
    basarAltayBMatrix a U = fun n k ↦ ∑ j ∈ Finset.Icc k n, a j * triMatrixInv U j k := (rfl)

@[simp]
theorem basarAltayBMatrix_apply (a : ℕ → 𝕜) (U : ℕ → ℕ → 𝕜) (n k : ℕ) :
    basarAltayBMatrix a U n k = ∑ j ∈ Finset.Icc k n, a j * triMatrixInv U j k := (rfl)

theorem isLowerTriangularMatrix_basarAltayBMatrix (a : ℕ → 𝕜) (U : ℕ → ℕ → 𝕜) :
    IsLowerTriangularMatrix (basarAltayBMatrix a U) :=
  (isLowerTriangularMatrix_def _).2 fun _ _ h ↦ by simp [Finset.Icc_eq_empty (not_le.2 h)]

theorem matrixTransform_basarAltayAMatrix_apply (a : ℕ → 𝕜) {U : ℕ → ℕ → 𝕜}
    (hU : IsTriangleMatrix U) (y : ℕ → 𝕜) (n : ℕ) :
    matrixTransform (basarAltayAMatrix a U) y n = a n * matrixTransform (triMatrixInv U) y n := by
  have hV := ((isTriangleMatrix_def _).1 hU.triMatrixInv_isTriangleMatrix).1
  rw [(isLowerTriangularMatrix_basarAltayAMatrix a U).matrixTransform_apply,
    hV.matrixTransform_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk ↦ by
    simp [Nat.lt_succ_iff.1 (Finset.mem_range.1 hk), mul_assoc]

theorem matrixTransform_basarAltayBMatrix_apply (a : ℕ → 𝕜) {U : ℕ → ℕ → 𝕜}
    (hU : IsTriangleMatrix U) (y : ℕ → 𝕜) (n : ℕ) :
    matrixTransform (basarAltayBMatrix a U) y n =
      ∑ j ∈ Finset.range (n + 1), a j * matrixTransform (triMatrixInv U) y j := by
  have hV := ((isTriangleMatrix_def _).1 hU.triMatrixInv_isTriangleMatrix).1
  rw [(isLowerTriangularMatrix_basarAltayBMatrix a U).matrixTransform_apply]
  have hL : ∑ k ∈ Finset.range (n + 1), basarAltayBMatrix a U n k * y k =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        if k ≤ j then a j * triMatrixInv U j k * y k else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [basarAltayBMatrix_apply, Finset.sum_mul, ← Finset.sum_filter]
    exact Finset.sum_congr
      (by ext j; simp [Finset.mem_Icc, Finset.mem_range, and_comm]) fun _ _ ↦ rfl
  rw [hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [hV.matrixTransform_apply, Finset.mul_sum, ← Finset.sum_filter]
  rw [show (Finset.range (n + 1)).filter (fun k ↦ k ≤ j) = Finset.range (j + 1) by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]; omega]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma mem_matrixDomain_triangle_iff {U : ℕ → ℕ → 𝕜} (hU : IsTriangleMatrix U)
    (X : Set (ℕ → 𝕜)) (x : ℕ → 𝕜) : x ∈ matrixDomain U X ↔ matrixTransform U x ∈ X := by
  rw [mem_matrixDomain_iff]
  exact and_iff_right fun n ↦ (((isTriangleMatrix_def U).1 hU).1).memCSSeq_mul x n

/-- Başar–Altay `α`-dual characterization of a triangular matrix domain `X_U`. -/
theorem alphaDual_matrixDomain_eq {U : ℕ → ℕ → 𝕜} (hU : IsTriangleMatrix U) (X : Set (ℕ → 𝕜)) :
    alphaDual (matrixDomain U X) =
      {a : ℕ → 𝕜 | MemMatrixClass (basarAltayAMatrix a U) X {y | MemL1Seq y}} := by
  ext a; rw [mem_alphaDual_iff, Set.mem_ofPred_eq, memMatrixClass_iff]
  constructor
  · intro ha
    refine ⟨fun n ↦ mem_betaDual_iff.2 fun y _ ↦
      (isLowerTriangularMatrix_basarAltayAMatrix a U).memCSSeq_mul y n, fun y hy ↦ ?_⟩
    rw [funext (matrixTransform_basarAltayAMatrix_apply a hU y)]
    exact ha _ (by
      rw [mem_matrixDomain_triangle_iff hU, hU.matrixTransform_triMatrixInv_right]; exact hy)
  · rintro ⟨_, hA⟩ x hx
    rw [show (fun n ↦ a n * x n) = matrixTransform (basarAltayAMatrix a U) (matrixTransform U x)
      from funext fun n ↦ by
        rw [matrixTransform_basarAltayAMatrix_apply a hU, hU.matrixTransform_triMatrixInv_left]]
    exact hA _ ((mem_matrixDomain_triangle_iff hU X x).1 hx)

/-- Başar–Altay `β`-dual characterization of a triangular matrix domain `X_U`. -/
theorem betaDual_matrixDomain_eq {U : ℕ → ℕ → 𝕜} (hU : IsTriangleMatrix U) (X : Set (ℕ → 𝕜)) :
    betaDual (matrixDomain U X) =
      {a : ℕ → 𝕜 | MemMatrixClass (basarAltayBMatrix a U) X {y | MemConvergentSeq y}} := by
  ext a; rw [mem_betaDual_iff, Set.mem_ofPred_eq, memMatrixClass_iff]
  constructor
  · intro ha
    refine ⟨fun n ↦ mem_betaDual_iff.2 fun y _ ↦
      (isLowerTriangularMatrix_basarAltayBMatrix a U).memCSSeq_mul y n, fun y hy ↦ ?_⟩
    rw [Set.mem_ofPred_eq, memConvergentSeq_def,
      funext (matrixTransform_basarAltayBMatrix_apply a hU y)]
    exact (memCSSeq_def _).1 (ha _ (by
      rw [mem_matrixDomain_triangle_iff hU, hU.matrixTransform_triMatrixInv_right]; exact hy))
  · rintro ⟨_, hB⟩ x hx
    rw [memCSSeq_def, show (fun n ↦ ∑ j ∈ Finset.range (n + 1), a j * x j) =
      matrixTransform (basarAltayBMatrix a U) (matrixTransform U x) from funext fun n ↦ by
        rw [matrixTransform_basarAltayBMatrix_apply a hU, hU.matrixTransform_triMatrixInv_left]]
    exact (memConvergentSeq_def _).1 (hB _ ((mem_matrixDomain_triangle_iff hU X x).1 hx))

/-- Başar–Altay `γ`-dual characterization of a triangular matrix domain `X_U`. -/
theorem gammaDual_matrixDomain_eq {U : ℕ → ℕ → 𝕜} (hU : IsTriangleMatrix U) (X : Set (ℕ → 𝕜)) :
    gammaDual (matrixDomain U X) =
      {a : ℕ → 𝕜 | MemMatrixClass (basarAltayBMatrix a U) X {y | MemLInftySeq y}} := by
  ext a; rw [mem_gammaDual_iff, Set.mem_ofPred_eq, memMatrixClass_iff]
  constructor
  · intro ha
    refine ⟨fun n ↦ mem_betaDual_iff.2 fun y _ ↦
      (isLowerTriangularMatrix_basarAltayBMatrix a U).memCSSeq_mul y n, fun y hy ↦ ?_⟩
    rw [Set.mem_ofPred_eq, memLInftySeq_def,
      funext (matrixTransform_basarAltayBMatrix_apply a hU y)]
    exact (memBSSeq_def _).1 (ha _ (by
      rw [mem_matrixDomain_triangle_iff hU, hU.matrixTransform_triMatrixInv_right]; exact hy))
  · rintro ⟨_, hB⟩ x hx
    rw [memBSSeq_def, show (fun n ↦ ‖∑ j ∈ Finset.range (n + 1), a j * x j‖) =
      fun n ↦ ‖matrixTransform (basarAltayBMatrix a U) (matrixTransform U x) n‖ from
        funext fun n ↦ by
          rw [matrixTransform_basarAltayBMatrix_apply a hU, hU.matrixTransform_triMatrixInv_left]]
    exact (memLInftySeq_def _).1 (hB _ ((mem_matrixDomain_triangle_iff hU X x).1 hx))

end MatrixTools

/-! ### Section 7: Wilansky Theorems 4.3.2 and 7.2.9 (`BetaDualSpace` and `widehat`) -/

section WilanskyBetaDual

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The `n`-th partial-sum functional `x ↦ ∑_{k=0}^n a_k (ι x)_k` on a BK-space `(E, ι)`. -/
noncomputable def betaDualPartialSumCLM {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hE : IsBKSpace ι)
    (a : ℕ → 𝕜) (n : ℕ) : StrongDual 𝕜 E :=
  ∑ k ∈ Finset.range (n + 1), a k • hE.coordCLM k

@[simp]
theorem betaDualPartialSumCLM_apply {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hE : IsBKSpace ι)
    (a : ℕ → 𝕜) (n : ℕ) (x : E) :
    betaDualPartialSumCLM hE a n x = ∑ k ∈ Finset.range (n + 1), a k * ι x k := by
  simp [betaDualPartialSumCLM, smul_eq_mul]

/-- The `β`-dual BK-space `X^β` of a Banach BK-space `(E, ι)` containing all unit coordinate
vectors `e^{(k)}`, equipped with the Wilansky norm
`‖a‖_β = sup_{n} ‖∑_{k=0}^n a_k P_k‖ = sup_{‖x‖ = 1} sup_n ‖∑_{k=0}^n a_k x_k‖`. -/
structure BetaDualSpace {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hE : IsBKSpace ι)
    (hφ : ∀ k, unitSeq k ∈ Set.range ι) where
  /-- Underlying coordinate sequence in `(range ι)^β`. -/
  val : ℕ → 𝕜
  /-- Proof of membership in `(range ι)^β`. -/
  mem : val ∈ betaDual (Set.range ι)

@[ext]
theorem BetaDualSpace.ext {ι : E →ₗ[𝕜] (ℕ → 𝕜)} {hE : IsBKSpace ι}
    {hφ : ∀ k, unitSeq k ∈ Set.range ι} {a b : BetaDualSpace hE hφ} (h : a.val = b.val) :
    a = b := by cases a; cases b; congr

section BetaDualSpaceInstances

variable {ι : E →ₗ[𝕜] (ℕ → 𝕜)} {hE : IsBKSpace ι} {hφ : ∀ k, unitSeq k ∈ Set.range ι}

instance instZeroBetaDualSpace : Zero (BetaDualSpace hE hφ) :=
  ⟨⟨0, mem_betaDual_iff.2 fun _ _ ↦ (memCSSeq_def _).2 ⟨0, by simp⟩⟩⟩
instance instAddBetaDualSpace : Add (BetaDualSpace hE hφ) :=
  ⟨fun a b ↦ ⟨a.val + b.val, betaDual_add_mem a.mem b.mem⟩⟩
instance instNegBetaDualSpace : Neg (BetaDualSpace hE hφ) :=
  ⟨fun a ↦ ⟨-a.val, by simpa using betaDual_smul_mem (-1 : 𝕜) a.mem⟩⟩
instance instSubBetaDualSpace : Sub (BetaDualSpace hE hφ) :=
  ⟨fun a b ↦ ⟨a.val - b.val, by
    rw [sub_eq_add_neg]
    exact betaDual_add_mem a.mem (by simpa using betaDual_smul_mem (-1 : 𝕜) b.mem)⟩⟩
instance instSMulNatBetaDualSpace : SMul ℕ (BetaDualSpace hE hφ) :=
  ⟨fun n a ↦ ⟨n • a.val, by
    rw [show n • a.val = ((n : 𝕜) • a.val) from funext fun _ ↦ by simp]
    exact betaDual_smul_mem (n : 𝕜) a.mem⟩⟩
instance instSMulIntBetaDualSpace : SMul ℤ (BetaDualSpace hE hφ) :=
  ⟨fun n a ↦ ⟨n • a.val, by
    rw [show n • a.val = ((n : 𝕜) • a.val) from funext fun _ ↦ by simp]
    exact betaDual_smul_mem (n : 𝕜) a.mem⟩⟩
instance instSMulBetaDualSpace : SMul 𝕜 (BetaDualSpace hE hφ) :=
  ⟨fun c a ↦ ⟨c • a.val, betaDual_smul_mem c a.mem⟩⟩
instance instAddCommGroupBetaDualSpace : AddCommGroup (BetaDualSpace hE hφ) :=
  Function.Injective.addCommGroup BetaDualSpace.val (fun _ _ h ↦ BetaDualSpace.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instModuleBetaDualSpace : Module 𝕜 (BetaDualSpace hE hφ) :=
  Function.Injective.module 𝕜
    { toFun := BetaDualSpace.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ BetaDualSpace.ext h) (fun _ _ ↦ rfl)
noncomputable instance instNormBetaDualSpace : Norm (BetaDualSpace hE hφ) :=
  ⟨fun a ↦ ⨆ n : ℕ, ‖betaDualPartialSumCLM hE a.val n‖⟩

theorem BetaDualSpace.norm_def (a : BetaDualSpace hE hφ) :
    ‖a‖ = ⨆ n : ℕ, ‖betaDualPartialSumCLM hE a.val n‖ := (rfl)

/-- Canonical linear sequence embedding `BetaDualSpace hE hφ →ₗ[𝕜] (ℕ → 𝕜)`. -/
def betaDualToSeqLM (hE : IsBKSpace ι) (hφ : ∀ k, unitSeq k ∈ Set.range ι) :
    BetaDualSpace hE hφ →ₗ[𝕜] (ℕ → 𝕜) where
  toFun := BetaDualSpace.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem betaDualToSeqLM_apply (a : BetaDualSpace hE hφ) (k : ℕ) :
    betaDualToSeqLM hE hφ a k = a.val k := (rfl)

variable [CompleteSpace E]

private lemma bddAbove_betaDualPartialSumCLM {a : ℕ → 𝕜} (ha : a ∈ betaDual (Set.range ι)) :
    BddAbove (Set.range fun n ↦ ‖betaDualPartialSumCLM hE a n‖) := by
  obtain ⟨C, hC⟩ := banach_steinhaus (g := betaDualPartialSumCLM hE a) fun x ↦ by
    obtain ⟨M, hM⟩ := (memBSSeq_def _).1
      (memBSSeq_of_memCSSeq (mem_betaDual_iff.1 ha (ι x) ⟨x, rfl⟩))
    exact ⟨M, fun n ↦ by simpa only [betaDualPartialSumCLM_apply] using hM ⟨n, rfl⟩⟩
  exact ⟨C, Set.forall_mem_range.2 hC⟩

private lemma partialSumCLM_norm_le (a : BetaDualSpace hE hφ) (n : ℕ) :
    ‖betaDualPartialSumCLM hE a.val n‖ ≤ ‖a‖ :=
  le_ciSup (bddAbove_betaDualPartialSumCLM a.mem) n

private lemma coord_norm_le_betaDualSpace_norm (a : BetaDualSpace hE hφ) (k : ℕ) :
    ‖a.val k‖ ≤ ‖(hφ k).choose‖ * ‖a‖ := by
  let ek := (hφ k).choose
  have hek : ι ek = unitSeq k := (hφ k).choose_spec
  have hval : betaDualPartialSumCLM hE a.val k ek = a.val k := by
    rw [betaDualPartialSumCLM_apply, Finset.sum_eq_single k]
    · rw [hek, unitSeq_apply]; simp
    · intro j _ hjk
      rw [hek, unitSeq_apply, ite_eq_right_iff.mpr (fun h ↦ (hjk h).elim), mul_zero]
    · intro h; exact (h (Finset.mem_range.2 (Nat.lt_succ_self k))).elim
  calc ‖a.val k‖ = ‖betaDualPartialSumCLM hE a.val k ek‖ := by rw [hval]
    _ ≤ ‖betaDualPartialSumCLM hE a.val k‖ * ‖ek‖ := (betaDualPartialSumCLM hE a.val k).le_opNorm ek
    _ ≤ ‖a‖ * ‖ek‖ := mul_le_mul_of_nonneg_right (partialSumCLM_norm_le a k) (norm_nonneg ek)
    _ = ‖ek‖ * ‖a‖ := mul_comm _ _

/-- `NormedSpace.Core` witness for the Wilansky norm on `BetaDualSpace hE hφ`. -/
theorem BetaDualSpace.normedCore : NormedSpace.Core 𝕜 (BetaDualSpace hE hφ) where
  norm_nonneg _ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  norm_eq_zero_iff a := by
    constructor
    · intro ha; ext k
      have hle := coord_norm_le_betaDualSpace_norm a k
      rw [ha, mul_zero] at hle; exact norm_le_zero_iff.1 hle
    · rintro rfl; rw [BetaDualSpace.norm_def]
      have h0 (n : ℕ) : ‖betaDualPartialSumCLM hE (0 : BetaDualSpace hE hφ).val n‖ = 0 := by
        have hp : betaDualPartialSumCLM hE (0 : BetaDualSpace hE hφ).val n = 0 := by
          ext x; rw [betaDualPartialSumCLM_apply]; change ∑ _ ∈ _, (0 : 𝕜) * _ = 0; simp
        rw [hp, norm_zero]
      simp_rw [h0]; exact ciSup_const
  norm_smul c a := by
    have hp (n : ℕ) : betaDualPartialSumCLM hE (c • a).val n =
        c • betaDualPartialSumCLM hE a.val n := by
      ext x; simp only [betaDualPartialSumCLM_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        change (c * a.val _) * ι x _ = c * (a.val _ * ι x _); ring
    rw [BetaDualSpace.norm_def, BetaDualSpace.norm_def]; simp_rw [hp, norm_smul]
    exact (Real.mul_iSup_of_nonneg (norm_nonneg c) _).symm
  norm_triangle a b := by
    rw [BetaDualSpace.norm_def]; refine ciSup_le fun n ↦ ?_
    have hp : betaDualPartialSumCLM hE (a + b).val n =
        betaDualPartialSumCLM hE a.val n + betaDualPartialSumCLM hE b.val n := by
      ext x; simp only [betaDualPartialSumCLM_apply, add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        change (a.val _ + b.val _) * ι x _ = a.val _ * ι x _ + b.val _ * ι x _; ring
    rw [hp]
    exact (norm_add_le _ _).trans
      (add_le_add (partialSumCLM_norm_le a n) (partialSumCLM_norm_le b n))

noncomputable instance instNormedAddCommGroupBetaDualSpace :
    NormedAddCommGroup (BetaDualSpace hE hφ) :=
  NormedAddCommGroup.ofCore BetaDualSpace.normedCore

noncomputable instance instNormedSpaceBetaDualSpace :
    NormedSpace 𝕜 (BetaDualSpace hE hφ) :=
  NormedSpace.ofCore BetaDualSpace.normedCore

/-- **Wilansky norm formula**: `‖a‖ = sup_{‖x‖ = 1} sup_n ‖∑_{k=0}^n a_k (ι x)_k‖`. -/
theorem norm_betaDualSpace_eq_wilansky (a : BetaDualSpace hE hφ) :
    ‖a‖ = ⨆ x : {x : E // ‖x‖ = 1}, ⨆ n : ℕ, ‖∑ k ∈ Finset.range (n + 1), a.val k * ι x.1 k‖ := by
  have he0_ne : (hφ 0).choose ≠ 0 := fun h0 ↦ by
    have h1 := congr_fun (hφ 0).choose_spec 0; rw [h0, map_zero] at h1; simp at h1
  have : Nonempty {x : E // ‖x‖ = 1} := ⟨⟨((‖(hφ 0).choose‖ : ℝ) : 𝕜)⁻¹ • (hφ 0).choose, by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 he0_ne)]⟩⟩
  have hle_a (x : {x : E // ‖x‖ = 1}) (n : ℕ) :
      ‖∑ k ∈ Finset.range (n + 1), a.val k * ι x.1 k‖ ≤ ‖a‖ := by
    rw [← betaDualPartialSumCLM_apply hE a.val n x.1]
    calc ‖betaDualPartialSumCLM hE a.val n x.1‖
        ≤ ‖betaDualPartialSumCLM hE a.val n‖ * ‖x.1‖ :=
          (betaDualPartialSumCLM hE a.val n).le_opNorm _
      _ = ‖betaDualPartialSumCLM hE a.val n‖ := by rw [x.2, mul_one]
      _ ≤ ‖a‖ := partialSumCLM_norm_le a n
  have hinner_bdd (x : {x : E // ‖x‖ = 1}) :
      BddAbove (Set.range fun n : ℕ ↦ ‖∑ k ∈ Finset.range (n + 1), a.val k * ι x.1 k‖) :=
    ⟨‖a‖, Set.forall_mem_range.2 (hle_a x)⟩
  have houter_bdd : BddAbove (Set.range fun x : {x : E // ‖x‖ = 1} ↦
      ⨆ n : ℕ, ‖∑ k ∈ Finset.range (n + 1), a.val k * ι x.1 k‖) :=
    ⟨‖a‖, Set.forall_mem_range.2 fun x ↦ ciSup_le (hle_a x)⟩
  refine le_antisymm ?_ (ciSup_le fun x ↦ ciSup_le (hle_a x))
  rw [BetaDualSpace.norm_def]
  refine ciSup_le fun n ↦ ContinuousLinearMap.opNorm_le_bound _
    (Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _) fun x ↦ ?_
  by_cases hx : x = 0
  · subst hx; simp only [map_zero, norm_zero, mul_zero, le_refl]
  · let c : 𝕜 := ((‖x‖ : ℝ) : 𝕜)
    have hc : c ≠ 0 := by simp [c, hx]
    let u : {y : E // ‖y‖ = 1} := ⟨c⁻¹ • x, by
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]⟩
    have hx_eq : x = c • u.1 := by
      change x = c • (c⁻¹ • x); rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
    have hnorm_eq : ‖betaDualPartialSumCLM hE a.val n x‖ =
        ‖∑ k ∈ Finset.range (n + 1), a.val k * ι u.1 k‖ * ‖x‖ := by
      conv_lhs => rw [hx_eq]
      rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), mul_comm ‖x‖,
        betaDualPartialSumCLM_apply]
    rw [hnorm_eq]
    exact mul_le_mul_of_nonneg_right
      ((le_ciSup (hinner_bdd u) n).trans (le_ciSup houter_bdd u)) (norm_nonneg x)

private lemma tendsto_sum_range_seq {f : ℕ → ℕ → 𝕜} {g : ℕ → 𝕜}
    (hf : ∀ k, Tendsto (fun m ↦ f m k) atTop (𝓝 (g k))) (n : ℕ) :
    Tendsto (fun m ↦ ∑ k ∈ Finset.range n, f m k) atTop (𝓝 (∑ k ∈ Finset.range n, g k)) := by
  induction n with
  | zero => simp
  | succ m ih => simpa only [Finset.sum_range_succ] using ih.add (hf m)

/-- **Wilansky Theorem 4.3.2 (completeness)**: `BetaDualSpace hE hφ` is a Banach space. -/
instance instCompleteSpaceBetaDualSpace : CompleteSpace (BetaDualSpace hE hφ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcoord_cauchy (k : ℕ) : CauchySeq fun m ↦ (u m).val k := by
    rw [Metric.cauchySeq_iff] at hu ⊢; intro ε hε
    let C := ‖(hφ k).choose‖ + 1; have hC : 0 < C := by positivity
    obtain ⟨N, hN⟩ := hu (ε / C) (div_pos hε hC)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdist : ‖u m - u n‖ < ε / C := by simpa [dist_eq_norm] using hN m hm n hn
    rw [dist_eq_norm]; change ‖(u m - u n).val k‖ < ε
    calc ‖(u m - u n).val k‖ ≤ ‖(hφ k).choose‖ * ‖u m - u n‖ :=
          coord_norm_le_betaDualSpace_norm (u m - u n) k
      _ ≤ C * ‖u m - u n‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hdist hC
      _ = ε := mul_div_cancel₀ ε hC.ne'
  have hlim_ex (k : ℕ) := cauchySeq_tendsto_of_complete (hcoord_cauchy k)
  let a : ℕ → 𝕜 := fun k ↦ (hlim_ex k).choose
  have ha_lim (k : ℕ) : Tendsto (fun m ↦ (u m).val k) atTop (𝓝 (a k)) := (hlim_ex k).choose_spec
  have htail_bound : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n : ℕ, ∀ x : E,
      ‖∑ k ∈ Finset.range (n + 1), ((u m).val k - a k) * ι x k‖ ≤ ε * ‖x‖ := by
    intro ε hε; obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨N, fun m hm n x ↦ ?_⟩
    have hlim_sum := tendsto_sum_range_seq
      (f := fun p k ↦ ((u m).val k - (u p).val k) * ι x k)
      (g := fun k ↦ ((u m).val k - a k) * ι x k)
      (fun k ↦ (tendsto_const_nhds.sub (ha_lim k)).mul_const _) (n + 1)
    refine le_of_tendsto hlim_sum.norm (eventually_atTop.2 ⟨N, fun p hp ↦ ?_⟩)
    have hdist : ‖u m - u p‖ ≤ ε := le_of_lt (by simpa [dist_eq_norm] using hN m hm p hp)
    calc ‖∑ k ∈ Finset.range (n + 1), ((u m).val k - (u p).val k) * ι x k‖
        = ‖betaDualPartialSumCLM hE (u m - u p).val n x‖ := by
          rw [betaDualPartialSumCLM_apply]; rfl
      _ ≤ ‖betaDualPartialSumCLM hE (u m - u p).val n‖ * ‖x‖ :=
          (betaDualPartialSumCLM hE _ n).le_opNorm x
      _ ≤ ‖u m - u p‖ * ‖x‖ :=
          mul_le_mul_of_nonneg_right (partialSumCLM_norm_le (u m - u p) n) (norm_nonneg x)
      _ ≤ ε * ‖x‖ := mul_le_mul_of_nonneg_right hdist (norm_nonneg x)
  have ha_mem : a ∈ betaDual (Set.range ι) := by
    refine mem_betaDual_iff.2 ?_; rintro _ ⟨x, rfl⟩
    have hcauchy : CauchySeq fun n ↦ ∑ k ∈ Finset.range (n + 1), a k * ι x k := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      let R := ‖x‖ + 1; have hR : 0 < R := by positivity
      obtain ⟨M, hM⟩ := htail_bound (ε / (3 * R)) (by positivity)
      have hum : CauchySeq fun n ↦ ∑ k ∈ Finset.range (n + 1), (u M).val k * ι x k :=
        (mem_betaDual_iff.1 (u M).mem (ι x) ⟨x, rfl⟩).tendsto_sum_seriesLim.cauchySeq
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hum (ε / 3) (by positivity)
      refine ⟨N, fun p hp q hq ↦ ?_⟩; rw [dist_eq_norm]
      let dp : 𝕜 := ∑ k ∈ Finset.range (p + 1), ((u M).val k - a k) * ι x k
      let dq : 𝕜 := ∑ k ∈ Finset.range (q + 1), ((u M).val k - a k) * ι x k
      let dM : 𝕜 := (∑ k ∈ Finset.range (p + 1), (u M).val k * ι x k) -
        (∑ k ∈ Finset.range (q + 1), (u M).val k * ι x k)
      rw [show (∑ k ∈ Finset.range (p + 1), a k * ι x k) -
          (∑ k ∈ Finset.range (q + 1), a k * ι x k) = -dp + dq + dM by
        dsimp only [dp, dq, dM]; simp only [sub_mul, Finset.sum_sub_distrib]; abel]
      have h1 : ‖dp‖ ≤ ε / (3 * R) * ‖x‖ := hM M le_rfl p x
      have h2 : ‖dq‖ ≤ ε / (3 * R) * ‖x‖ := hM M le_rfl q x
      have h3 : ‖dM‖ < ε / 3 := by simpa [dist_eq_norm] using hN p hp q hq
      have hRle : ε / (3 * R) * ‖x‖ ≤ ε / 3 := by
        have h1' : ‖x‖ / R ≤ 1 := (div_le_one hR).2 (by linarith)
        calc ε / (3 * R) * ‖x‖ = (ε / 3) * (‖x‖ / R) := by
              rw [← div_div, div_mul_eq_mul_div, mul_div_assoc]
          _ ≤ (ε / 3) * 1 := by gcongr
          _ = ε / 3 := mul_one _
      calc ‖-dp + dq + dM‖ ≤ ‖-dp + dq‖ + ‖dM‖ := norm_add_le _ _
        _ ≤ (‖-dp‖ + ‖dq‖) + ‖dM‖ := add_le_add (norm_add_le _ _) le_rfl
        _ = ‖dp‖ + ‖dq‖ + ‖dM‖ := by rw [norm_neg]
        _ < ε := by linarith
    exact (memCSSeq_def _).2 (cauchySeq_tendsto_of_complete hcauchy)
  refine ⟨⟨a, ha_mem⟩, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := htail_bound (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm ↦ ?_⟩; rw [dist_eq_norm, BetaDualSpace.norm_def]
  have hle : (⨆ n : ℕ, ‖betaDualPartialSumCLM hE (u m - ⟨a, ha_mem⟩).val n‖) ≤ ε / 2 :=
    ciSup_le fun n ↦ ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun x ↦ by
      rw [betaDualPartialSumCLM_apply]; exact hN m hm n x
  linarith

/-- **Wilansky Theorem 4.3.2 (BK-space property)**: `BetaDualSpace hE hφ` is a BK-space. -/
theorem isBKSpace_betaDualSpace : IsBKSpace (betaDualToSeqLM hE hφ) where
  injective _ _ h := BetaDualSpace.ext h
  continuous_coord k := by
    let L : BetaDualSpace hE hφ →ₗ[𝕜] 𝕜 :=
      { toFun a := a.val k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact (L.mkContinuous ‖(hφ k).choose‖ fun a ↦ coord_norm_le_betaDualSpace_norm a k).continuous

/-- **Wilansky Theorem 7.2.9**: canonical continuous linear embedding
`widehat : BetaDualSpace hE hφ →L[𝕜] StrongDual 𝕜 E` sending `a ↦ (x ↦ ∑' k, a_k x_k)`. -/
noncomputable def betaDualHatCLM (hE : IsBKSpace ι) (hφ : ∀ k, unitSeq k ∈ Set.range ι) :
    BetaDualSpace hE hφ →L[𝕜] StrongDual 𝕜 E := by
  let L : BetaDualSpace hE hφ →ₗ[𝕜] StrongDual 𝕜 E :=
    { toFun a := betaDualCLM hE a.mem
      map_add' a b := by
        ext x; simp only [betaDualCLM_apply, add_apply]
        rw [show (fun k ↦ (a + b).val k * ι x k) =
          (fun k ↦ a.val k * ι x k) + (fun k ↦ b.val k * ι x k) from funext fun _ ↦ add_mul _ _ _]
        exact seriesLim_add (mem_betaDual_iff.1 a.mem (ι x) ⟨x, rfl⟩)
          (mem_betaDual_iff.1 b.mem (ι x) ⟨x, rfl⟩)
      map_smul' c a := by
        ext x; simp only [betaDualCLM_apply, RingHom.id_apply, smul_apply]
        rw [show (fun k ↦ (c • a).val k * ι x k) = c • (fun k ↦ a.val k * ι x k) from
          funext fun _ ↦ by change (c * a.val _) * ι x _ = c * (a.val _ * ι x _); ring]
        exact seriesLim_smul c (mem_betaDual_iff.1 a.mem (ι x) ⟨x, rfl⟩) }
  refine LinearMap.mkContinuous L 1 fun a ↦ ?_; rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun x ↦ ?_
  change ‖betaDualCLM hE a.mem x‖ ≤ ‖a‖ * ‖x‖; rw [betaDualCLM_apply]
  refine le_of_tendsto (mem_betaDual_iff.1 a.mem (ι x) ⟨x, rfl⟩).tendsto_sum_seriesLim.norm
    (Eventually.of_forall fun n ↦ ?_)
  rw [← betaDualPartialSumCLM_apply hE a.val n x]
  exact ((betaDualPartialSumCLM hE a.val n).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (partialSumCLM_norm_le a n) (norm_nonneg x))

@[simp]
theorem betaDualHatCLM_apply (a : BetaDualSpace hE hφ) (x : E) :
    betaDualHatCLM hE hφ a x = seriesLim fun k ↦ a.val k * ι x k :=
  betaDualCLM_apply hE a.mem x

theorem norm_betaDualHatCLM_le (a : BetaDualSpace hE hφ) : ‖betaDualHatCLM hE hφ a‖ ≤ ‖a‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun x ↦ ?_
  rw [betaDualHatCLM_apply]
  refine le_of_tendsto (mem_betaDual_iff.1 a.mem (ι x) ⟨x, rfl⟩).tendsto_sum_seriesLim.norm
    (Eventually.of_forall fun n ↦ ?_)
  rw [← betaDualPartialSumCLM_apply hE a.val n x]
  exact ((betaDualPartialSumCLM hE a.val n).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (partialSumCLM_norm_le a n) (norm_nonneg x))

theorem norm_betaDualHatCLM_eq_betaDualNorm (a : BetaDualSpace hE hφ) :
    ‖betaDualHatCLM hE hφ a‖ = betaDualNorm ι a.val := by
  rw [show betaDualHatCLM hE hφ a = betaDualCLM hE a.mem by
    ext x; rw [betaDualHatCLM_apply, betaDualCLM_apply], norm_betaDualCLM_eq_betaDualNorm hE a.mem]

/-- **Wilansky Theorem 7.2.9 (injectivity)**: `betaDualHatCLM` is injective. -/
theorem betaDualHatCLM_injective : Function.Injective (betaDualHatCLM hE hφ) := by
  intro a b hab; ext k
  have h := congr_arg (fun f : StrongDual 𝕜 E ↦ f (hφ k).choose) hab
  simp only [betaDualHatCLM_apply, (hφ k).choose_spec, seriesLim_mul_unitSeq] at h; exact h

/-- **Wilansky Theorem 7.2.9 (AK isomorphism)**: when `(E, ι)` is an AK-space, `betaDualHatCLM` is
a topological linear isomorphism `BetaDualSpace ≃L[𝕜] StrongDual 𝕜 E`. -/
noncomputable def betaDualHatEquivOfAK {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hAK : IsAKSpace ι) :
    BetaDualSpace hAK.isBKSpace hAK.unitSeq_mem_range ≃L[𝕜] StrongDual 𝕜 E := by
  refine ContinuousLinearEquiv.ofBijective (betaDualHatCLM hAK.isBKSpace hAK.unitSeq_mem_range)
    (LinearMap.ker_eq_bot.2 betaDualHatCLM_injective) (LinearMap.range_eq_top.2 fun Λ ↦ ?_)
  let a : ℕ → 𝕜 := fun k ↦ Λ (hAK.unitVec k)
  have ha_tendsto (x : E) :
      Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), a k * ι x k) atTop (𝓝 (Λ x)) :=
    (((Λ.continuous.tendsto x).comp (hAK.tendsto_sum_unitVec x)).comp
      (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp only [Function.comp_apply, map_sum, map_smul, smul_eq_mul, a]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have ha_mem : a ∈ betaDual (Set.range ι) := mem_betaDual_iff.2 <| by
    rintro _ ⟨x, rfl⟩; exact (memCSSeq_def _).2 ⟨Λ x, ha_tendsto x⟩
  refine ⟨⟨a, ha_mem⟩, ?_⟩
  ext x; change betaDualHatCLM hAK.isBKSpace hAK.unitSeq_mem_range ⟨a, ha_mem⟩ x = Λ x
  rw [betaDualHatCLM_apply]
  exact tendsto_nhds_unique
    (mem_betaDual_iff.1 ha_mem (ι x) ⟨x, rfl⟩).tendsto_sum_seriesLim (ha_tendsto x)

@[simp]
theorem betaDualHatEquivOfAK_apply {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hAK : IsAKSpace ι)
    (a : BetaDualSpace hAK.isBKSpace hAK.unitSeq_mem_range) (x : E) :
    betaDualHatEquivOfAK hAK a x = seriesLim fun k ↦ a.val k * ι x k := by
  change betaDualHatCLM hAK.isBKSpace hAK.unitSeq_mem_range a x = _
  exact betaDualHatCLM_apply a x

end BetaDualSpaceInstances

end WilanskyBetaDual

/-! ### Section 8: Matrix Classes on `ℓ₁` and `(ℓ₁)_T` -/

section L1MatrixClasses

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Lemma (`duallem1` (i))**: `A ∈ (ℓ₁ : ℓ_∞) ↔ sup_{n, k} ‖a_{nk}‖ < ∞`. -/
theorem memMatrixClass_l1_lInfty_iff (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x : ℕ → 𝕜 | MemL1Seq x} {x : ℕ → 𝕜 | MemLInftySeq x} ↔
      BddAbove (Set.range fun p : ℕ × ℕ ↦ ‖A p.1 p.2‖) := by
  constructor
  · intro hA
    have hA' : MemMatrixClass A (Set.range (lpToSeqLM 𝕜 1)) (Set.range (lpToSeqLM 𝕜 ∞)) := by
      rwa [range_lpToSeqLM_one 𝕜, range_lpToSeqLM_infty 𝕜]
    let T := matrixTransformCLM (isBKSpace_lp_one 𝕜) (isBKSpace_lp_infty 𝕜) hA'
    refine ⟨‖T‖, Set.forall_mem_range.2 fun p ↦ ?_⟩
    let e : lp (fun _ : ℕ ↦ 𝕜) 1 := lp.single 1 p.2 1
    have hTe : (T e : ℕ → 𝕜) p.1 = A p.1 p.2 := by
      have h := congr_fun
        (matrixTransformCLM_apply (isBKSpace_lp_one 𝕜) (isBKSpace_lp_infty 𝕜) hA' e) p.1
      rw [lpToSeqLM_apply, lp1_single_toSeq, matrixTransform_unitSeq] at h; exact h
    calc ‖A p.1 p.2‖ = ‖(T e : ℕ → 𝕜) p.1‖ := by rw [hTe]
      _ ≤ ‖T e‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero (T e) p.1
      _ ≤ ‖T‖ * ‖e‖ := T.le_opNorm e
      _ = ‖T‖ := by simp [e]
  · rintro ⟨M, hM⟩
    have hrow (n : ℕ) (x : ℕ → 𝕜) (hx : MemL1Seq x) : Summable fun k ↦ ‖A n k * x k‖ :=
      (((memL1Seq_def x).1 hx).mul_left M).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM ⟨(n, k), rfl⟩) (norm_nonneg _)
    refine memMatrixClass_iff.2 ⟨fun n ↦ mem_betaDual_iff.2 fun x hx ↦
      ((memL1Seq_def _).2 (hrow n x hx)).memCSSeq, fun x hx ↦ ?_⟩
    refine (memLInftySeq_def _).2 ⟨M * ∑' k, ‖x k‖, Set.forall_mem_range.2 fun n ↦ ?_⟩
    rw [matrixTransform_apply, seriesLim_eq_tsum_of_summable_norm (hrow n x hx)]
    calc ‖∑' k, A n k * x k‖ ≤ ∑' k, ‖A n k * x k‖ := norm_tsum_le_tsum_norm (hrow n x hx)
      _ ≤ ∑' k, M * ‖x k‖ :=
          (hrow n x hx).tsum_le_tsum (fun k ↦ by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM ⟨(n, k), rfl⟩) (norm_nonneg _))
            (((memL1Seq_def x).1 hx).mul_left M)
      _ = M * ∑' k, ‖x k‖ := tsum_mul_left

/-- **Lemma (`duallem1` (ii))**: `A ∈ (ℓ₁ : c) ↔ sup_{n, k} ‖a_{nk}‖ < ∞ ∧ ∀ k, (a_{nk})_n ∈ c`. -/
theorem memMatrixClass_l1_c_iff (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x : ℕ → 𝕜 | MemL1Seq x} {x : ℕ → 𝕜 | MemConvergentSeq x} ↔
      BddAbove (Set.range fun p : ℕ × ℕ ↦ ‖A p.1 p.2‖) ∧ ∀ k, MemConvergentSeq fun n ↦ A n k := by
  have h := memMatrixClass_convergentSeq_iff_of_schauderBasis
    (isBKSpace_lp_one 𝕜) (isAKSpace_lp_one 𝕜).toSchauderBasis (A := A)
  rw [range_lpToSeqLM_one 𝕜, memMatrixClass_l1_lInfty_iff] at h
  refine h.trans (and_congr Iff.rfl (forall_congr' fun k ↦ ?_))
  rw [IsAKSpace.toSchauderBasis_apply, IsAKSpace.apply_unitVec, matrixTransform_unitSeq]

/-- `A ∈ (ℓ₁ : c₀) ↔ sup_{n, k} ‖a_{nk}‖ < ∞ ∧ ∀ k, (a_{nk})_n ∈ c₀`. -/
theorem memMatrixClass_l1_c0_iff (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x : ℕ → 𝕜 | MemL1Seq x} {x : ℕ → 𝕜 | MemC0Seq x} ↔
      BddAbove (Set.range fun p : ℕ × ℕ ↦ ‖A p.1 p.2‖) ∧ ∀ k, MemC0Seq fun n ↦ A n k := by
  have h := memMatrixClass_c0_iff_of_schauderBasis
    (isBKSpace_lp_one 𝕜) (isAKSpace_lp_one 𝕜).toSchauderBasis (A := A)
  rw [range_lpToSeqLM_one 𝕜, memMatrixClass_l1_lInfty_iff] at h
  refine h.trans (and_congr Iff.rfl (forall_congr' fun k ↦ ?_))
  rw [IsAKSpace.toSchauderBasis_apply, IsAKSpace.apply_unitVec, matrixTransform_unitSeq]

/-- **Lemma (`duallem1` (iii))**: `A ∈ (ℓ₁ : ℓ₁) ↔ sup_k ∑_n ‖a_{nk}‖ < ∞`. -/
theorem memMatrixClass_l1_l1_iff (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x : ℕ → 𝕜 | MemL1Seq x} {x : ℕ → 𝕜 | MemL1Seq x} ↔
      (∀ k, Summable fun n ↦ ‖A n k‖) ∧ BddAbove (Set.range fun k ↦ ∑' n, ‖A n k‖) := by
  constructor
  · intro hA
    have hA' : MemMatrixClass A (Set.range (lpToSeqLM 𝕜 1)) (Set.range (lpToSeqLM 𝕜 1)) := by
      rwa [range_lpToSeqLM_one 𝕜]
    let T := matrixTransformCLM (isBKSpace_lp_one 𝕜) (isBKSpace_lp_one 𝕜) hA'
    have hTe (k : ℕ) : (T (lp.single 1 k 1) : ℕ → 𝕜) = fun n ↦ A n k := funext fun n ↦ by
      have h := congr_fun
        (matrixTransformCLM_apply (isBKSpace_lp_one 𝕜) (isBKSpace_lp_one 𝕜) hA'
          (lp.single 1 k 1)) n
      rw [lpToSeqLM_apply, lp1_single_toSeq, matrixTransform_unitSeq] at h; exact h
    have hsum (k : ℕ) : Summable fun n ↦ ‖A n k‖ := by
      simpa only [hTe k] using summable_norm_of_lp1 (T (lp.single 1 k 1))
    refine ⟨hsum, ‖T‖, Set.forall_mem_range.2 fun k ↦ ?_⟩
    calc ∑' n, ‖A n k‖ = ‖T (lp.single 1 k 1)‖ := by
          rw [norm_lp1_eq_tsum, hTe k]
      _ ≤ ‖T‖ * ‖(lp.single 1 k (1 : 𝕜) : lp (fun _ : ℕ ↦ 𝕜) 1)‖ := T.le_opNorm _
      _ = ‖T‖ := by simp
  · rintro ⟨hsum, M, hM⟩
    have hentry (n k : ℕ) : ‖A n k‖ ≤ M :=
      ((hsum k).le_tsum n fun _ _ ↦ norm_nonneg _).trans (hM ⟨k, rfl⟩)
    have hrow (n : ℕ) (x : ℕ → 𝕜) (hx : MemL1Seq x) : Summable fun k ↦ ‖A n k * x k‖ :=
      (((memL1Seq_def x).1 hx).mul_left M).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hentry n k) (norm_nonneg _)
    refine memMatrixClass_iff.2 ⟨fun n ↦ mem_betaDual_iff.2 fun x hx ↦
      ((memL1Seq_def _).2 (hrow n x hx)).memCSSeq, fun x hx ↦ ?_⟩
    refine (memL1Seq_def _).2
      (summable_of_sum_range_le (c := M * ∑' k, ‖x k‖) (fun _ ↦ norm_nonneg _) fun N ↦ ?_)
    have hterm (n : ℕ) : ‖matrixTransform A x n‖ ≤ ∑' k, ‖A n k‖ * ‖x k‖ := by
      rw [matrixTransform_apply, seriesLim_eq_tsum_of_summable_norm (hrow n x hx)]
      exact (norm_tsum_le_tsum_norm (hrow n x hx)).trans_eq (tsum_congr fun _ ↦ norm_mul _ _)
    calc ∑ n ∈ Finset.range N, ‖matrixTransform A x n‖
        ≤ ∑ n ∈ Finset.range N, ∑' k, ‖A n k‖ * ‖x k‖ := Finset.sum_le_sum fun n _ ↦ hterm n
      _ = ∑' k, ∑ n ∈ Finset.range N, ‖A n k‖ * ‖x k‖ :=
          (Summable.tsum_finsetSum fun n _ ↦ (hrow n x hx).congr fun _ ↦ norm_mul _ _).symm
      _ = ∑' k, (∑ n ∈ Finset.range N, ‖A n k‖) * ‖x k‖ :=
          tsum_congr fun _ ↦ (Finset.sum_mul _ _ _).symm
      _ ≤ ∑' k, M * ‖x k‖ := by
          have hcol (k : ℕ) : ∑ n ∈ Finset.range N, ‖A n k‖ ≤ M :=
            ((hsum k).sum_le_tsum (Finset.range N) fun _ _ ↦ norm_nonneg _).trans (hM ⟨k, rfl⟩)
          refine Summable.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right (hcol k) (norm_nonneg _))
            (Summable.of_nonneg_of_le
              (fun _ ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _))
              (fun k ↦ mul_le_mul_of_nonneg_right (hcol k) (norm_nonneg _))
              (((memL1Seq_def x).1 hx).mul_left M)) (((memL1Seq_def x).1 hx).mul_left M)
      _ = M * ∑' k, ‖x k‖ := tsum_mul_left

/-- **Başar–Altay general `((\ell_1)_T : Y)` characterization**: for any triangle matrix `T` with
inverse `S = triMatrixInv T` and any sequence space `Y`, if `E` gives the columnwise limits
`E n k = lim_{m → ∞} ∑_{j=k}^m A n j * S j k` whenever each row of `A` lies in `((\ell_1)_T)^β`,
then `A ∈ ((ℓ₁)_T : Y) ↔ (∀ n, A n ∈ ((ℓ₁)_T)^β) ∧ E ∈ (ℓ₁ : Y)`. -/
theorem memMatrixClass_matrixDomain_l1_iff {T A E : ℕ → ℕ → 𝕜} (hT : IsTriangleMatrix T)
    (Y : Set (ℕ → 𝕜))
    (hE : (∀ n, A n ∈ betaDual (matrixDomain T {x : ℕ → 𝕜 | MemL1Seq x})) →
      ∀ n k, Tendsto (fun m ↦ ∑ j ∈ Finset.Icc k m, A n j * triMatrixInv T j k)
        atTop (𝓝 (E n k))) :
    MemMatrixClass A (matrixDomain T {x : ℕ → 𝕜 | MemL1Seq x}) Y ↔
      (∀ n, A n ∈ betaDual (matrixDomain T {x : ℕ → 𝕜 | MemL1Seq x})) ∧
        MemMatrixClass E {x : ℕ → 𝕜 | MemL1Seq x} Y := by
  have hbridge : (∀ n, A n ∈ betaDual (matrixDomain T {x : ℕ → 𝕜 | MemL1Seq x})) →
      (∀ n, E n ∈ betaDual {x : ℕ → 𝕜 | MemL1Seq x}) ∧
      (∀ y : ℕ → 𝕜, MemL1Seq y →
        matrixTransform A (matrixTransform (triMatrixInv T) y) = matrixTransform E y) := by
    intro hAβ
    have hB_bdd (n : ℕ) : ∃ M : ℝ, ∀ m k, ‖basarAltayBMatrix (A n) T m k‖ ≤ M := by
      have h := hAβ n; rw [betaDual_matrixDomain_eq hT] at h
      obtain ⟨⟨M, hM⟩, _⟩ := (memMatrixClass_l1_c_iff _).1 h; exact ⟨M, fun m k ↦ hM ⟨(m, k), rfl⟩⟩
    have hE_bdd (n : ℕ) : ∃ M : ℝ, ∀ k, ‖E n k‖ ≤ M := by
      obtain ⟨M, hM⟩ := hB_bdd n
      exact ⟨M, fun k ↦ le_of_tendsto (hE hAβ n k).norm (Eventually.of_forall fun m ↦ hM m k)⟩
    have hEβ (n : ℕ) : E n ∈ betaDual {x : ℕ → 𝕜 | MemL1Seq x} := by
      rw [betaDual_l1_eq_lInfty]; obtain ⟨M, hM⟩ := hE_bdd n
      exact (memLInftySeq_def _).2 ⟨M, Set.forall_mem_range.2 hM⟩
    refine ⟨hEβ, fun y hy ↦ funext fun n ↦ ?_⟩
    obtain ⟨M, hM⟩ := hB_bdd n
    have hdom : Tendsto (fun m ↦ ∑' k, basarAltayBMatrix (A n) T m k * y k) atTop
        (𝓝 (∑' k, E n k * y k)) :=
      tendsto_tsum_of_dominated_convergence (((memL1Seq_def y).1 hy).mul_left M)
        (fun k ↦ (hE hAβ n k).mul_const (y k))
        (Eventually.of_forall fun m k ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM m k) (norm_nonneg _))
    have htsum_eq (m : ℕ) : (∑' k, basarAltayBMatrix (A n) T m k * y k) =
        ∑ j ∈ Finset.range (m + 1), A n j * matrixTransform (triMatrixInv T) y j := by
      rw [← matrixTransform_basarAltayBMatrix_apply (A n) hT y m,
        (isLowerTriangularMatrix_basarAltayBMatrix (A n) T).matrixTransform_apply]
      refine tsum_eq_sum fun k hk ↦ ?_
      have hlt : m < k := Nat.lt_of_succ_le (not_lt.1 (by simpa [Finset.mem_range] using hk))
      rw [(isLowerTriangularMatrix_def _).1 (isLowerTriangularMatrix_basarAltayBMatrix (A n) T)
        m k hlt, zero_mul]
    simp_rw [htsum_eq] at hdom
    have hx_mem : matrixTransform (triMatrixInv T) y ∈ matrixDomain T {x : ℕ → 𝕜 | MemL1Seq x} := by
      rw [mem_matrixDomain_triangle_iff hT, hT.matrixTransform_triMatrixInv_right]; exact hy
    have hLHS : matrixTransform A (matrixTransform (triMatrixInv T) y) n = ∑' k, E n k * y k := by
      rw [matrixTransform_apply]
      exact tendsto_nhds_unique (mem_betaDual_iff.1 (hAβ n) _ hx_mem).tendsto_sum_seriesLim hdom
    have hE_sum : Summable fun k ↦ ‖E n k * y k‖ := by
      obtain ⟨ME, hME⟩ := hE_bdd n
      exact (((memL1Seq_def y).1 hy).mul_left ME).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        fun k ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hME k) (norm_nonneg _)
    rw [hLHS, matrixTransform_apply, seriesLim_eq_tsum_of_summable_norm hE_sum]
  constructor
  · intro hA
    obtain ⟨hAβ, hAY⟩ := memMatrixClass_iff.1 hA; obtain ⟨hEβ, heq⟩ := hbridge hAβ
    refine ⟨hAβ, memMatrixClass_iff.2 ⟨hEβ, fun y hy ↦ ?_⟩⟩
    rw [← heq y hy]
    exact hAY _ (by
      rw [mem_matrixDomain_triangle_iff hT, hT.matrixTransform_triMatrixInv_right]; exact hy)
  · rintro ⟨hAβ, hEY⟩; obtain ⟨_, heq⟩ := hbridge hAβ
    refine memMatrixClass_iff.2 ⟨hAβ, fun x hx ↦ ?_⟩
    have hy : MemL1Seq (matrixTransform T x) := (mem_matrixDomain_triangle_iff hT _ x).1 hx
    rw [← hT.matrixTransform_triMatrixInv_left x, heq _ hy]
    exact (memMatrixClass_iff.1 hEY).2 _ hy

end L1MatrixClasses

end Papers.arxiv_1403_1720
