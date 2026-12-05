module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murat Kirişci, "p_Hahn Sequence Space",
   arXiv:1401.2475, https://arxiv.org/abs/1401.2475. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1401_2475.Defs
public import PaperLib.Analysis.SequenceSpace.MatrixClass
public import PaperLib.Analysis.SequenceSpace.Solidity

import PaperLib.Analysis.SequenceSpace.HolderConverse
import PaperLib.Analysis.LocallyConvex.Completion
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Analysis.Normed.Lp.Dual

/-!
# Matrix-Class Characterizations, Wilansky FK Duality, and Solidity Lemmas

Formalizes the matrix-class characterizations and structural sequence-space lemmas in Sections 3
and 4 of Murat Kirişci's *"$p$-Hahn Sequence Space"* (`arXiv:1401.2475`):

* **Lemma 3.1**: `memMatrixClass_h_l1_iff`, `memMatrixClass_lp_l1_iff` —
  characterizations of `(h : ℓ₁)` and `(ℓ_p : ℓ₁)` (`1 < p < ∞`).
* **Lemma 3.2**: `memMatrixClass_h_c_iff`, `memMatrixClass_lp_c_iff` —
  characterizations of `(h : c)` and `(ℓ_p : c)` (`1 < p < ∞`).
* **Lemma 3.3**: `memMatrixClass_h_lInfty_iff`,
  `memMatrixClass_lp_lInfty_iff`, `memMatrixClass_lInfty_lInfty_iff'` — characterizations of
  `(h : ℓ_∞)` and `(ℓ_p : ℓ_∞)` (`1 < p ≤ ∞`).
* **Lemma 3.4**: `memMatrixClass_h_c0_iff` — characterization of `(h : c₀)`.
* **Lemma 3.5**: `memMatrixClass_h_h_iff` — characterization of `(h : h)`.
* **Lemma 3.8 (`\label{lem0}`, Wilansky Theorem 7.2.7)**: `betaDual_subset_gammaDual'`,
  `gammaDual_subset_fDual_of_isFrechetSequenceSpace`, `betaDual_eq_fDual_of_ak`,
  `betaDual_eq_gammaDual_of_ad`.
* **Lemma 3.10**: `isSolid_of_isPerfect`, `isMonotone_of_isSolid`,
  `alphaDual_eq_gammaDual_of_isSolid`, `alphaDual_eq_betaDual_of_isMonotone`.
* **Lemma 4.1**: `memMatrixClass_matrixDomain_iff_of_isTriangleMatrix` —
  triangle-matrix target reduction `A ∈ (X : Y_U) ↔ U A ∈ (X : Y)`.

## Source correspondence

* `main.tex`:
  - §3 (L304–358): `memMatrixClass_h_l1_iff`, `memMatrixClass_lp_l1_iff`,
    `memMatrixClass_h_c_iff`, `memMatrixClass_lp_c_iff`, `memMatrixClass_h_lInfty_iff`,
    `memMatrixClass_lp_lInfty_iff`, `memMatrixClass_lInfty_lInfty_iff'`,
    `memMatrixClass_h_c0_iff`, `memMatrixClass_h_h_iff`.
  - §3 (L409–416): `betaDual_subset_gammaDual'`,
    `gammaDual_subset_fDual_of_isFrechetSequenceSpace`, `betaDual_eq_fDual_of_ak`,
    `betaDual_eq_gammaDual_of_ad`.
  - §3 (L428–435): `isSolid_of_isPerfect`, `isMonotone_of_isSolid`,
    `alphaDual_eq_gammaDual_of_isSolid`, `alphaDual_eq_betaDual_of_isMonotone`.
  - §4 (L447–449): `memMatrixClass_matrixDomain_iff_of_isTriangleMatrix`.
-/

public section

open Filter Set Topology
open scoped ENNReal BigOperators

namespace Papers.arxiv_1401_2475

open SequenceSpace
open PaperLib.SequenceSpace (MemBSSeq memBSSeq_def gammaDual mem_gammaDual_iff
  alphaDual_subset_betaDual betaDual_subset_gammaDual)

/-! ### Section 0: Abel summation, weight-decay, and AK-property on `h = h₁` -/

section HahnOnePrelims

private lemma mem_pHahnSet_one_iff (x : ℕ → ℂ) :
    x ∈ pHahnSet 1 ↔ MemC0Seq x ∧ MemL1Seq (mTransform x) := by
  rw [mem_pHahnSet_iff, memPHahn_def, memLpSeq_one_iff_memL1Seq]

private lemma eq_tsum_mTransform_div_of_mem_pHahnSet_one {x : ℕ → ℂ} (hx : x ∈ pHahnSet 1)
    (n : ℕ) : x n = ∑' k : ℕ, mTransform x (n + k) / ((n + k + 1 : ℕ) : ℂ) := by
  have : Fact (1 ≤ ENNReal.ofReal 1) := fact_one_le_ofReal le_rfl
  have hx1 := (memPHahn_def 1 x).1 ((mem_pHahnSet_iff 1 x).1 hx)
  let xVec : PHahnSpace 1 le_rfl := ⟨x, hx1.1, hx1.2⟩
  have hinv : (PHahnSpace.toLpEquiv 1 le_rfl).symm (PHahnSpace.toLpEquiv 1 le_rfl xVec) = xVec :=
    (PHahnSpace.toLpEquiv 1 le_rfl).left_inv xVec
  have hcoord := congrFun (congrArg (fun z : PHahnSpace 1 le_rfl ↦ (z : ℕ → ℂ)) hinv) n
  rw [PHahnSpace.toLpEquiv_symm_apply] at hcoord
  refine hcoord.symm.trans (tsum_congr fun k ↦ ?_)
  rw [PHahnSpace.toLpEquiv_apply]

private lemma tendsto_natCast_succ_mul_norm_of_mem_pHahnSet_one {x : ℕ → ℂ}
    (hx : x ∈ pHahnSet 1) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖x n‖) atTop (𝓝 0) := by
  have hm_sum : Summable fun k : ℕ ↦ ‖mTransform x k‖ :=
    (memL1Seq_def _).1 ((mem_pHahnSet_one_iff x).1 hx).2
  have htail_lim : Tendsto (fun n : ℕ ↦ ∑' k : ℕ, ‖mTransform x (n + k)‖) atTop (𝓝 0) :=
    (tendsto_sum_nat_add fun k ↦ ‖mTransform x k‖).congr fun n ↦
      tsum_congr fun k ↦ by simp only [add_comm n k]
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) htail_lim
  have htail_norm : Summable fun k : ℕ ↦ ‖mTransform x (n + k)‖ :=
    ((summable_nat_add_iff n).2 hm_sum).congr fun k ↦ by rw [add_comm]
  have hdiv_norm : Summable fun k : ℕ ↦ ‖mTransform x (n + k) / ((n + k + 1 : ℕ) : ℂ)‖ :=
    htail_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
      rw [norm_div, Complex.norm_natCast]
      exact div_le_self (norm_nonneg _) (by exact_mod_cast Nat.succ_pos (n + k))
  have hstep1 : ‖x n‖ ≤ ∑' k : ℕ, ‖mTransform x (n + k) / ((n + k + 1 : ℕ) : ℂ)‖ := by
    rw [eq_tsum_mTransform_div_of_mem_pHahnSet_one hx n]
    exact norm_tsum_le_tsum_norm hdiv_norm
  calc ((n + 1 : ℕ) : ℝ) * ‖x n‖
      ≤ ((n + 1 : ℕ) : ℝ) * ∑' k : ℕ, ‖mTransform x (n + k) / ((n + k + 1 : ℕ) : ℂ)‖ :=
        mul_le_mul_of_nonneg_left hstep1 (Nat.cast_nonneg _)
    _ = ∑' k : ℕ, ((n + 1 : ℕ) : ℝ) * ‖mTransform x (n + k) / ((n + k + 1 : ℕ) : ℂ)‖ :=
        tsum_mul_left.symm
    _ ≤ ∑' k : ℕ, ‖mTransform x (n + k)‖ :=
        (hdiv_norm.mul_left ((n + 1 : ℕ) : ℝ)).tsum_le_tsum (fun k ↦ by
          rw [norm_div, Complex.norm_natCast, mul_div_assoc']
          have hpos : (0 : ℝ) < ((n + k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (n + k)
          have hle : ((n + 1 : ℕ) : ℝ) ≤ ((n + k + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.succ_le_succ (Nat.le_add_right n k)
          calc ((n + 1 : ℕ) : ℝ) * ‖mTransform x (n + k)‖ / ((n + k + 1 : ℕ) : ℝ)
              ≤ ((n + k + 1 : ℕ) : ℝ) * ‖mTransform x (n + k)‖ / ((n + k + 1 : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) hpos.le
            _ = ‖mTransform x (n + k)‖ := mul_div_cancel_left₀ _ hpos.ne') htail_norm

private lemma tendsto_natCast_succ_mul_succ_of_mem_pHahnSet_one {x : ℕ → ℂ}
    (hx : x ∈ pHahnSet 1) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * x (n + 1)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim := (tendsto_natCast_succ_mul_norm_of_mem_pHahnSet_one hx).comp
    (tendsto_add_atTop_nat 1)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim
  rw [norm_mul, Complex.norm_natCast]
  have hle : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (n + 1)
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

private lemma abel_sum_mTransform (a x : ℕ → ℂ) (N : ℕ) :
    ∑ k ∈ Finset.range N, a k * x k =
      (∑ k ∈ Finset.range N,
        (((k + 1 : ℕ) : ℂ)⁻¹ * ∑ v ∈ Finset.range (k + 1), a v) * mTransform x k) +
      (∑ v ∈ Finset.range N, a v) * x N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, mTransform_apply]
    have hne : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero N)
    have hterm :
        (((N + 1 : ℕ) : ℂ)⁻¹ * ∑ v ∈ Finset.range (N + 1), a v) *
          (((N + 1 : ℕ) : ℂ) * (x N - x (N + 1))) =
        (∑ v ∈ Finset.range (N + 1), a v) * (x N - x (N + 1)) := by
      rw [mul_assoc, mul_left_comm ((N + 1 : ℕ) : ℂ)⁻¹ (∑ v ∈ Finset.range (N + 1), a v) _,
        ← mul_assoc ((N + 1 : ℕ) : ℂ)⁻¹ ((N + 1 : ℕ) : ℂ) _, inv_mul_cancel₀ hne, one_mul]
    rw [hterm, Finset.sum_range_succ]
    ring

private lemma abel_betaDual_and_matrixTransform {A : ℕ → ℕ → ℂ}
    (hB_bdd : ∀ n, MemLInftySeq
      fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ)⁻¹ * ∑ v ∈ Finset.range (k + 1), A n v) :
    (∀ n, A n ∈ betaDual (pHahnSet 1)) ∧
      ∀ x ∈ pHahnSet 1,
        matrixTransform A x =
          matrixTransform
            (fun n k ↦ ((k + 1 : ℕ) : ℂ)⁻¹ * ∑ v ∈ Finset.range (k + 1), A n v)
            (mTransform x) := by
  let B : ℕ → ℕ → ℂ := fun n k ↦ ((k + 1 : ℕ) : ℂ)⁻¹ * ∑ v ∈ Finset.range (k + 1), A n v
  have hB_row (n : ℕ) : B n ∈ betaDual {y : ℕ → ℂ | MemL1Seq y} :=
    (mem_betaDual_l1_iff (B n)).2 (hB_bdd n)
  have htend (n : ℕ) {x : ℕ → ℂ} (hx : x ∈ pHahnSet 1) :
      Tendsto (fun N ↦ ∑ k ∈ Finset.range (N + 1), A n k * x k) atTop
        (𝓝 (seriesLim fun k ↦ B n k * mTransform x k)) := by
    have hm : mTransform x ∈ {y : ℕ → ℂ | MemL1Seq y} := ((mem_pHahnSet_one_iff x).1 hx).2
    have hcs : MemCSSeq fun k ↦ B n k * mTransform x k :=
      mem_betaDual_iff.1 (hB_row n) (mTransform x) hm
    have hrem : Tendsto (fun N ↦ (∑ v ∈ Finset.range (N + 1), A n v) * x (N + 1)) atTop
        (𝓝 0) := by
      obtain ⟨C, hC⟩ := (memLInftySeq_def (B n)).1 (hB_bdd n)
      have h0 : Tendsto (fun N ↦ C * ‖((N + 1 : ℕ) : ℂ) * x (N + 1)‖) atTop (𝓝 0) := by
        simpa only [norm_zero, mul_zero] using
          (tendsto_natCast_succ_mul_succ_of_mem_pHahnSet_one hx).norm.const_mul C
      refine squeeze_zero_norm (fun N ↦ ?_) h0
      have hne : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero N)
      have hfac : (∑ v ∈ Finset.range (N + 1), A n v) * x (N + 1) =
          B n N * (((N + 1 : ℕ) : ℂ) * x (N + 1)) := by
        dsimp only [B]
        rw [mul_assoc, mul_left_comm ((N + 1 : ℕ) : ℂ)⁻¹ _ _,
          ← mul_assoc ((N + 1 : ℕ) : ℂ)⁻¹ ((N + 1 : ℕ) : ℂ) _, inv_mul_cancel₀ hne, one_mul]
      rw [hfac, norm_mul]
      exact mul_le_mul_of_nonneg_right (hC ⟨N, rfl⟩) (norm_nonneg _)
    have hadd := hcs.tendsto_sum_seriesLim.add hrem
    rw [add_zero] at hadd
    exact hadd.congr fun N ↦ (abel_sum_mTransform (A n) x (N + 1)).symm
  refine ⟨fun n ↦ mem_betaDual_iff.2 fun x hx ↦ (memCSSeq_def _).2 ⟨_, htend n hx⟩,
    fun x hx ↦ funext fun n ↦ ?_⟩
  rw [matrixTransform_apply, matrixTransform_apply]
  exact seriesLim_eq_of_tendsto (htend n hx)

private lemma matrixTransform_bBasis (A : ℕ → ℕ → ℂ) (k n : ℕ) :
    matrixTransform A (bBasis k) n =
      ((k + 1 : ℕ) : ℂ)⁻¹ * ∑ v ∈ Finset.range (k + 1), A n v := by
  rw [matrixTransform_apply, seriesLim_of_eventually_zero (N := k) fun v hv ↦ by
    rw [bBasis_apply_of_gt hv, mul_zero]]
  have hsum : ∑ v ∈ Finset.range (k + 1), A n v * bBasis k v =
      (∑ v ∈ Finset.range (k + 1), A n v) * ((k + 1 : ℕ) : ℂ)⁻¹ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [bBasis_apply_of_le (Nat.le_of_lt_succ (Finset.mem_range.1 hv))]
  rw [hsum, mul_comm]

private lemma norm_bBasisVec_one (k : ℕ) : ‖bBasisVec 1 le_rfl k‖ = 1 := by
  have : Fact (1 ≤ ENNReal.ofReal 1) := fact_one_le_ofReal le_rfl
  rw [← (PHahnSpace.toLpEquiv 1 le_rfl).norm_map, toLpEquiv_bBasisVec]
  have h := lp.norm_single (E := fun _ : ℕ ↦ ℂ) (ENNReal.ofReal_pos.2 zero_lt_one) k (1 : ℂ)
  exact h.trans norm_one

private lemma isAKSpace_pHahnSpace_one : IsAKSpace (PHahnSpace.toSeqLM 1 le_rfl) where
  isBKSpace := PHahnSpace.isBKSpace 1 le_rfl
  unitSeq_mem_range k := ⟨PHahnSpace.unitVec 1 le_rfl k, PHahnSpace.toSeqLM_unitVec 1 le_rfl k⟩
  tendsto_section x e he := by
    have heb (k : ℕ) : e k = PHahnSpace.unitVec 1 le_rfl k :=
      PHahnSpace.toSeqLM_injective 1 le_rfl (by rw [he k, PHahnSpace.toSeqLM_unitVec])
    have hsum_eq (N : ℕ) :
        ∑ k ∈ Finset.range (N + 1), (PHahnSpace.toSeqLM 1 le_rfl x k) • e k = x.seqSection N := by
      simp_rw [heb, PHahnSpace.toSeqLM_apply, ← PHahnSpace.seqSection_eq_sum_unitVec]
    rw [← tendsto_add_atTop_iff_nat 1, tendsto_iff_norm_sub_tendsto_zero]
    simp_rw [hsum_eq, norm_sub_rev]
    have hval (N m : ℕ) :
        ‖mTransform (⇑(x - x.seqSection N)) m‖ =
          if m < N then 0 else if m = N then ((N + 1 : ℕ) : ℝ) * ‖x (N + 1)‖
          else ‖mTransform x m‖ := by
      rw [mTransform_apply, show (⇑(x - x.seqSection N) : ℕ → ℂ) = ⇑x - ⇑(x.seqSection N) from
        funext (PHahnSpace.sub_apply x (x.seqSection N)), Pi.sub_apply, Pi.sub_apply,
        PHahnSpace.seqSection_apply, PHahnSpace.seqSection_apply]
      rcases lt_trichotomy m N with hlt | rfl | hgt
      · rw [ite_eq_left hlt, seqSection_apply_of_le _ hlt.le, seqSection_apply_of_le _ hlt,
          sub_self, sub_self, sub_self, mul_zero, norm_zero]
      · rw [ite_eq_right (lt_irrefl m), ite_eq_left rfl, seqSection_apply_of_le _ le_rfl,
          seqSection_apply_of_gt _ (Nat.lt_succ_self m), sub_self, sub_zero, zero_sub,
          mul_neg, norm_neg, norm_mul, Complex.norm_natCast]
      · rw [ite_eq_right hgt.not_gt, ite_eq_right hgt.ne', seqSection_apply_of_gt _ hgt,
          seqSection_apply_of_gt _ (hgt.trans (Nat.lt_succ_self m)), sub_zero, sub_zero,
          ← mTransform_apply]
    have hnorm_eq (N : ℕ) : ‖x - x.seqSection N‖ =
        ((N + 1 : ℕ) : ℝ) * ‖x (N + 1)‖ + ∑' m : ℕ, ‖mTransform x (m + (N + 1))‖ := by
      have hm_sum : Summable fun m : ℕ ↦ ‖mTransform (⇑(x - x.seqSection N)) m‖ := by
        simpa only [Real.rpow_one] using
          (memLpSeq_def 1 _).1 (x - x.seqSection N).memLp
      rw [PHahnSpace.norm_def]
      simp only [Real.rpow_one, one_div, inv_one]
      rw [← hm_sum.sum_add_tsum_nat_add (N + 1), Finset.sum_range_succ, Finset.sum_eq_zero,
        zero_add, hval N N, ite_eq_right (lt_irrefl N), ite_eq_left rfl]
      · congr 1
        exact tsum_congr fun m ↦ by
          rw [add_comm m (N + 1), hval N (N + 1 + m), ite_eq_right (by omega),
            ite_eq_right (by omega)]
      · intro m hm
        rw [hval N m, ite_eq_left (Finset.mem_range.1 hm)]
    have hx_mem : (x : ℕ → ℂ) ∈ pHahnSet 1 :=
      (mem_pHahnSet_iff 1 x).2 x.memPHahn
    have hterm1 : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) * ‖x (N + 1)‖) atTop (𝓝 0) := by
      simpa only [norm_mul, Complex.norm_natCast, norm_zero] using
        (tendsto_natCast_succ_mul_succ_of_mem_pHahnSet_one hx_mem).norm
    have hm_x : Summable fun m : ℕ ↦ ‖mTransform x m‖ := by
      simpa only [Real.rpow_one] using (memLpSeq_def 1 _).1 x.memLp
    have hterm2 : Tendsto (fun N : ℕ ↦ ∑' m : ℕ, ‖mTransform x (m + (N + 1))‖) atTop (𝓝 0) :=
      (tendsto_sum_nat_add fun m ↦ ‖mTransform x m‖).comp (tendsto_add_atTop_nat 1)
    simpa only [hnorm_eq, add_zero] using hterm1.add hterm2

private lemma lpToSeqLM_single_one_local (p : ℝ≥0∞) (k : ℕ) :
    lpToSeqLM ℂ p (lp.single (E := fun _ : ℕ ↦ ℂ) p k 1) = unitSeq k := by
  ext j
  simp [lpToSeqLM_apply, lp.single_apply, Pi.single_apply, unitSeq_apply]

private lemma betaDualCLM_lp_single {p : ℝ≥0∞} [Fact (1 ≤ p)] {a : ℕ → ℂ}
    (ha : a ∈ betaDual (Set.range (lpToSeqLM ℂ p))) (k : ℕ) :
    betaDualCLM (isBKSpace_lp ℂ p) ha (lp.single (E := fun _ : ℕ ↦ ℂ) p k 1) = a k := by
  rw [betaDualCLM_apply, lpToSeqLM_single_one_local]
  exact seriesLim_mul_unitSeq a k

private lemma mem_lpToSeqLM_iff_memLpSeq {p : ℝ} (hp : 1 < p) (x : ℕ → ℂ) :
    Memℓp x (ENNReal.ofReal p) ↔ MemLpSeq p x := by
  have hp_pos : 0 < (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal (by linarith)]; linarith
  rw [memℓp_gen_iff hp_pos, ENNReal.toReal_ofReal (by linarith), memLpSeq_def]

end HahnOnePrelims

/-! ### Section 1: Matrix-class characterizations for `h` and `ℓ_p` (Lemmas 3.1–3.5) -/

section MatrixClassLemmas

/-- **Lemma 3.1(i)**: `A ∈ (h : ℓ₁)` if and only if every column of `A` is in
`ℓ₁` and `sup_k (k + 1)⁻¹ ∑_{n=0}^∞ |∑_{v=0}^k a_{nv}| < ∞`. -/
theorem memMatrixClass_h_l1_iff (A : ℕ → ℕ → ℂ) :
    MemMatrixClass A (pHahnSet 1) {x | MemL1Seq x} ↔
      (∀ k, Summable fun n ↦ ‖A n k‖) ∧
        BddAbove (Set.range fun k : ℕ ↦
          ((k + 1 : ℕ) : ℝ)⁻¹ * ∑' n, ‖∑ v ∈ Finset.range (k + 1), A n v‖) := by
  constructor
  · intro hA
    have hA' : MemMatrixClass A (Set.range (PHahnSpace.toSeqLM 1 le_rfl))
        (Set.range (lpToSeqLM ℂ 1)) := by
      rwa [PHahnSpace.range_toSeqLM 1 le_rfl, range_lpToSeqLM_one ℂ]
    let L := matrixTransformCLM (PHahnSpace.isBKSpace 1 le_rfl) (isBKSpace_lp_one ℂ) hA'
    have hcol (k : ℕ) : Summable fun n ↦ ‖A n k‖ := by
      have hmem := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).1
        (L (PHahnSpace.unitVec 1 le_rfl k)).2
      simp only [ENNReal.toReal_one, Real.rpow_one] at hmem
      refine hmem.congr fun n ↦ ?_
      have h1 := congrFun (matrixTransformCLM_apply (PHahnSpace.isBKSpace 1 le_rfl)
        (isBKSpace_lp_one ℂ) hA' (PHahnSpace.unitVec 1 le_rfl k)) n
      rw [lpToSeqLM_apply, PHahnSpace.toSeqLM_unitVec, matrixTransform_unitSeq] at h1
      rw [h1]
    refine ⟨hcol, ⟨‖L‖, Set.forall_mem_range.2 fun k ↦ ?_⟩⟩
    have hLb (n : ℕ) : (L (bBasisVec 1 le_rfl k) : ℕ → ℂ) n =
        ((k + 1 : ℕ) : ℂ)⁻¹ * ∑ v ∈ Finset.range (k + 1), A n v := by
      have h1 := congrFun (matrixTransformCLM_apply (PHahnSpace.isBKSpace 1 le_rfl)
        (isBKSpace_lp_one ℂ) hA' (bBasisVec 1 le_rfl k)) n
      rwa [lpToSeqLM_apply, toSeqLM_bBasisVec, matrixTransform_bBasis] at h1
    have hnorm : ‖L (bBasisVec 1 le_rfl k)‖ =
        ((k + 1 : ℕ) : ℝ)⁻¹ * ∑' n, ‖∑ v ∈ Finset.range (k + 1), A n v‖ := by
      rw [lp.norm_eq_tsum_rpow (by norm_num)]
      simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one, hLb]
      simp_rw [norm_mul, norm_inv, Complex.norm_natCast]
      rw [tsum_mul_left]
    rw [← hnorm]
    simpa only [norm_bBasisVec_one, mul_one] using L.le_opNorm (bBasisVec 1 le_rfl k)
  · rintro ⟨hcol, M, hM⟩
    let B : ℕ → ℕ → ℂ := fun n k ↦ ((k + 1 : ℕ) : ℂ)⁻¹ * ∑ v ∈ Finset.range (k + 1), A n v
    have hB_sum (k : ℕ) : Summable fun n ↦ ‖B n k‖ := by
      have hsum_range : Summable fun n ↦ ∑ v ∈ Finset.range (k + 1), ‖A n v‖ :=
        summable_sum fun v _ ↦ hcol v
      refine (hsum_range.mul_left ((k + 1 : ℕ) : ℝ)⁻¹).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun n ↦ ?_
      dsimp only [B]
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    have hB_l1 : MemMatrixClass B {x | MemL1Seq x} {x | MemL1Seq x} := by
      rw [memMatrixClass_l1_l1_iff]
      refine ⟨hB_sum, M, fun k ↦ ?_⟩
      have heq : (∑' n, ‖B n k‖) =
          ((k + 1 : ℕ) : ℝ)⁻¹ * ∑' n, ‖∑ v ∈ Finset.range (k + 1), A n v‖ := by
        have hfn : (fun n ↦ ‖B n k‖) =
            fun n ↦ ((k + 1 : ℕ) : ℝ)⁻¹ * ‖∑ v ∈ Finset.range (k + 1), A n v‖ :=
          funext fun n ↦ by simp only [B, norm_mul, norm_inv, Complex.norm_natCast]
        rw [hfn, tsum_mul_left]
      rw [heq]
      exact hM ⟨k, rfl⟩
    have hB_bdd (n : ℕ) : MemLInftySeq (B n) :=
      (mem_betaDual_l1_iff (B n)).1 ((memMatrixClass_iff.1 hB_l1).1 n)
    obtain ⟨hrow, htrans⟩ := abel_betaDual_and_matrixTransform hB_bdd
    refine memMatrixClass_iff.2 ⟨hrow, fun x hx ↦ ?_⟩
    rw [htrans x hx]
    exact (memMatrixClass_iff.1 hB_l1).2 (mTransform x) ((mem_pHahnSet_one_iff x).1 hx).2

/-- **Lemma 3.1(ii)**: for `1 < p < ∞` with conjugate exponent
`q = dualConj p`, `A ∈ (ℓ_p : ℓ₁)` if and only if
`∃ M, ∀ K : Finset ℕ, Summable (fun k ↦ ‖∑ n ∈ K, A n k‖ ^ q) ∧ ∑' k, ‖∑ n ∈ K, A n k‖ ^ q ≤ M`.
-/
theorem memMatrixClass_lp_l1_iff {p : ℝ} (hp : 1 < p) (A : ℕ → ℕ → ℂ) :
    MemMatrixClass A {x | MemLpSeq p x} {x | MemL1Seq x} ↔
      ∃ M : ℝ, ∀ K : Finset ℕ,
        Summable (fun k ↦ ‖∑ n ∈ K, A n k‖ ^ dualConj p) ∧
        ∑' k, ‖∑ n ∈ K, A n k‖ ^ dualConj p ≤ M := by
  have hq : 1 < dualConj p := one_lt_dualConj hp
  have hpq : p.HolderConjugate (dualConj p) := holderConjugate_dualConj hp
  let p' : ℝ≥0∞ := ENNReal.ofReal p
  let q' : ℝ≥0∞ := ENNReal.ofReal (dualConj p)
  have : Fact (1 ≤ p') := fact_one_le_ofReal hp.le
  have : Fact (1 ≤ q') := fact_one_le_ofReal hq.le
  have hp_top : p' ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_top : q' ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_toReal : p'.toReal = p := ENNReal.toReal_ofReal (by linarith)
  have hq_toReal : q'.toReal = dualConj p := ENNReal.toReal_ofReal (by linarith)
  have hp_pos : 0 < p'.toReal := by rw [hp_toReal]; linarith
  have hq_pos : 0 < q'.toReal := by rw [hq_toReal]; linarith
  have hpq' : p'.toReal.HolderConjugate q'.toReal := by
    rw [hp_toReal, hq_toReal]; exact hpq
  have : ENNReal.HolderConjugate q' p' := ENNReal.HolderConjugate.of_toReal hpq'.symm
  constructor
  · intro hA
    have hA' : MemMatrixClass A (Set.range (lpToSeqLM ℂ p')) (Set.range (lpToSeqLM ℂ 1)) := by
      rwa [range_lpToSeqLM_eq_memLpSeq ℂ p' hp_top, hp_toReal, range_lpToSeqLM_one ℂ]
    let L := matrixTransformCLM (isBKSpace_lp ℂ p') (isBKSpace_lp_one ℂ) hA'
    refine ⟨‖L‖ ^ dualConj p, fun K ↦ ?_⟩
    let ψ : StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 1) := ∑ n ∈ K, lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 1 n
    have hψ_norm : ‖ψ‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound ψ zero_le_one fun y ↦ ?_
      rw [one_mul]
      have hy_sum : Summable fun n : ℕ ↦ ‖y n‖ := by
        simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).1 y.2
      have hy_norm : ‖y‖ = ∑' n : ℕ, ‖y n‖ := by
        rw [lp.norm_eq_tsum_rpow (by norm_num)]; simp
      have hψ_apply : ψ y = ∑ n ∈ K, y n := by
        simp [ψ, lp.evalCLM_apply]
      rw [hψ_apply, hy_norm]
      exact (norm_sum_le K (fun n ↦ y n)).trans (hy_sum.sum_le_tsum K fun _ _ ↦ norm_nonneg _)
    let Φ : StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) p') := ψ.comp L
    have hΦ_single (k : ℕ) : Φ (lp.single p' k 1) = ∑ n ∈ K, A n k := by
      simp only [Φ, ψ, ContinuousLinearMap.comp_apply, sum_apply, lp.evalCLM_apply]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have h1 := congrFun (matrixTransformCLM_apply (isBKSpace_lp ℂ p') (isBKSpace_lp_one ℂ)
        hA' (lp.single p' k 1)) n
      rwa [lpToSeqLM_apply, lpToSeqLM_single_one_local, matrixTransform_unitSeq] at h1
    let aK := (lp.dualEquiv ℂ ℕ q' p' hp_top).symm Φ
    have haK_mem : Summable fun k ↦ ‖∑ n ∈ K, A n k‖ ^ dualConj p := by
      have hm := (memℓp_gen_iff hq_pos).1 aK.2
      rw [hq_toReal] at hm
      refine hm.congr fun k ↦ ?_
      rw [lp.dualEquiv_symm_apply hp_top Φ k, hΦ_single k]
    have haK_tsum : ∑' k, ‖∑ n ∈ K, A n k‖ ^ dualConj p = ‖Φ‖ ^ dualConj p := by
      have hnorm := ContinuousLinearMap.norm_rpow_eq_tsum_norm_lp_single_rpow hq_top hp_top Φ
      rw [hq_toReal] at hnorm
      rw [hnorm]
      exact tsum_congr fun k ↦ by rw [hΦ_single k]
    have hΦ_le : ‖Φ‖ ≤ ‖L‖ :=
      (ψ.opNorm_comp_le L).trans (mul_le_of_le_one_left (norm_nonneg L) hψ_norm)
    refine ⟨haK_mem, ?_⟩
    rw [haK_tsum]
    exact Real.rpow_le_rpow (norm_nonneg Φ) hΦ_le (by linarith)
  · rintro ⟨M, hM⟩
    let M' : ℝ := max M 0
    have hM'0 : 0 ≤ M' := le_max_right M 0
    have hrow_lp (n : ℕ) : Memℓp (A n) q' := by
      have h1 := (hM {n}).1
      simp only [Finset.sum_singleton] at h1
      rw [memℓp_gen_iff hq_pos, hq_toReal]
      exact h1
    have hrow (n : ℕ) : A n ∈ betaDual {x | MemLpSeq p x} := by
      have hmem := (mem_betaDual_lp_iff hpq.symm (A n)).2 (hrow_lp n)
      refine mem_betaDual_iff.2 fun x hx ↦ mem_betaDual_iff.1 hmem x ?_
      exact (mem_lpToSeqLM_iff_memLpSeq hp x).2 hx
    refine memMatrixClass_iff.2 ⟨hrow, fun x hx ↦ ?_⟩
    let xVec : lp (fun _ : ℕ ↦ ℂ) p' := ⟨x, (mem_lpToSeqLM_iff_memLpSeq hp x).2 hx⟩
    have hAx_sum (n : ℕ) : Summable fun k ↦ A n k * x k :=
      ((lp.summable_mul hpq'.symm ⟨A n, hrow_lp n⟩ xVec).congr
        fun k ↦ (norm_mul (A n k) (x k)).symm).of_norm
    have hAx_eq (n : ℕ) : matrixTransform A x n = ∑' k, A n k * x k := by
      rw [matrixTransform_apply, seriesLim_eq_tsum_of_summable (hAx_sum n)]
    have hsub_le (K : Finset ℕ) :
        ‖∑ n ∈ K, matrixTransform A x n‖ ≤ M' ^ (1 / dualConj p) * ‖xVec‖ := by
      have hK_lp : Memℓp (fun k ↦ ∑ n ∈ K, A n k) q' := by
        rw [memℓp_gen_iff hq_pos, hq_toReal]
        exact (hM K).1
      let aK : lp (fun _ : ℕ ↦ ℂ) q' := ⟨fun k ↦ ∑ n ∈ K, A n k, hK_lp⟩
      have hsum_swap : ∑ n ∈ K, matrixTransform A x n = ∑' k, aK k * xVec k := by
        simp_rw [hAx_eq]
        rw [← Summable.tsum_finsetSum fun n _ ↦ hAx_sum n]
        exact tsum_congr fun k ↦ by
          change (∑ n ∈ K, A n k * x k) = (∑ n ∈ K, A n k) * x k
          rw [Finset.sum_mul]
      have hho := lp.tsum_mul_le_mul_norm hpq'.symm aK xVec
      have htsum_norm : Summable fun k ↦ ‖aK k * xVec k‖ := by
        simpa only [norm_mul] using hho.1
      have haK_norm : ‖aK‖ ≤ M' ^ (1 / dualConj p) := by
        rw [lp.norm_eq_tsum_rpow hq_pos, hq_toReal]
        exact Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          ((hM K).2.trans (le_max_left M 0)) (by positivity)
      calc ‖∑ n ∈ K, matrixTransform A x n‖
          = ‖∑' k, aK k * xVec k‖ := by rw [hsum_swap]
        _ ≤ ∑' k, ‖aK k * xVec k‖ := norm_tsum_le_tsum_norm htsum_norm
        _ = ∑' k, ‖aK k‖ * ‖xVec k‖ := tsum_congr fun _ ↦ norm_mul _ _
        _ ≤ ‖aK‖ * ‖xVec‖ := hho.2
        _ ≤ M' ^ (1 / dualConj p) * ‖xVec‖ :=
            mul_le_mul_of_nonneg_right haK_norm (norm_nonneg _)
    rw [Set.mem_ofPred_eq, memL1Seq_def]
    refine summable_of_sum_le (c := 4 * (M' ^ (1 / dualConj p) * ‖xVec‖))
      (fun _ ↦ norm_nonneg _) fun N ↦ ?_
    classical
    let N1 : Finset ℕ := N.filter fun n ↦ 0 ≤ (matrixTransform A x n).re
    let N2 : Finset ℕ := N.filter fun n ↦ (matrixTransform A x n).re < 0
    let N3 : Finset ℕ := N.filter fun n ↦ 0 ≤ (matrixTransform A x n).im
    let N4 : Finset ℕ := N.filter fun n ↦ (matrixTransform A x n).im < 0
    have hre_split : ∑ n ∈ N, |(matrixTransform A x n).re| =
        (∑ n ∈ N1, (matrixTransform A x n).re) - ∑ n ∈ N2, (matrixTransform A x n).re := by
      rw [← Finset.sum_filter_add_sum_filter_not N (fun n ↦ 0 ≤ (matrixTransform A x n).re)]
      have hpos : ∑ n ∈ N1, |(matrixTransform A x n).re| = ∑ n ∈ N1, (matrixTransform A x n).re :=
        Finset.sum_congr rfl fun n hn ↦ abs_of_nonneg (Finset.mem_filter.1 hn).2
      have hneg : ∑ n ∈ N.filter (fun n ↦ ¬0 ≤ (matrixTransform A x n).re),
          |(matrixTransform A x n).re| = -∑ n ∈ N2, (matrixTransform A x n).re := by
        have hflt : N.filter (fun n ↦ ¬0 ≤ (matrixTransform A x n).re) = N2 := by
          ext n; simp [N2]
        rw [hflt, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun n hn ↦ abs_of_neg (Finset.mem_filter.1 hn).2
      rw [hpos, hneg, sub_eq_add_neg]
    have him_split : ∑ n ∈ N, |(matrixTransform A x n).im| =
        (∑ n ∈ N3, (matrixTransform A x n).im) - ∑ n ∈ N4, (matrixTransform A x n).im := by
      rw [← Finset.sum_filter_add_sum_filter_not N (fun n ↦ 0 ≤ (matrixTransform A x n).im)]
      have hpos : ∑ n ∈ N3, |(matrixTransform A x n).im| = ∑ n ∈ N3, (matrixTransform A x n).im :=
        Finset.sum_congr rfl fun n hn ↦ abs_of_nonneg (Finset.mem_filter.1 hn).2
      have hneg : ∑ n ∈ N.filter (fun n ↦ ¬0 ≤ (matrixTransform A x n).im),
          |(matrixTransform A x n).im| = -∑ n ∈ N4, (matrixTransform A x n).im := by
        have hflt : N.filter (fun n ↦ ¬0 ≤ (matrixTransform A x n).im) = N4 := by
          ext n; simp [N4]
        rw [hflt, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun n hn ↦ abs_of_neg (Finset.mem_filter.1 hn).2
      rw [hpos, hneg, sub_eq_add_neg]
    have hre1 : ∑ n ∈ N1, (matrixTransform A x n).re ≤ M' ^ (1 / dualConj p) * ‖xVec‖ := by
      rw [← Complex.re_sum]
      exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hsub_le N1))
    have hre2 : -(∑ n ∈ N2, (matrixTransform A x n).re) ≤ M' ^ (1 / dualConj p) * ‖xVec‖ := by
      rw [← Complex.re_sum]
      exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (hsub_le N2))
    have him3 : ∑ n ∈ N3, (matrixTransform A x n).im ≤ M' ^ (1 / dualConj p) * ‖xVec‖ := by
      rw [← Complex.im_sum]
      exact (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (hsub_le N3))
    have him4 : -(∑ n ∈ N4, (matrixTransform A x n).im) ≤ M' ^ (1 / dualConj p) * ‖xVec‖ := by
      rw [← Complex.im_sum]
      exact (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans (hsub_le N4))
    have hnorm_sum : ∑ n ∈ N, ‖matrixTransform A x n‖ ≤
        (∑ n ∈ N, |(matrixTransform A x n).re|) + ∑ n ∈ N, |(matrixTransform A x n).im| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun n _ ↦ Complex.norm_le_abs_re_add_abs_im (matrixTransform A x n)
    linarith

/-- **Lemma 3.3(i)**: `A ∈ (h : ℓ_∞)` if and only if
`sup_{n, k} (k + 1)⁻¹ |∑_{v=0}^k a_{nv}| < ∞`. -/
theorem memMatrixClass_h_lInfty_iff (A : ℕ → ℕ → ℂ) :
    MemMatrixClass A (pHahnSet 1) {x | MemLInftySeq x} ↔
      BddAbove (Set.range fun nk : ℕ × ℕ ↦
        ((nk.2 + 1 : ℕ) : ℝ)⁻¹ * ‖∑ v ∈ Finset.range (nk.2 + 1), A nk.1 v‖) := by
  constructor
  · intro hA
    have hA' : MemMatrixClass A (Set.range (PHahnSpace.toSeqLM 1 le_rfl))
        (Set.range (lpToSeqLM ℂ ∞)) := by
      rwa [PHahnSpace.range_toSeqLM 1 le_rfl, range_lpToSeqLM_infty ℂ]
    let L := matrixTransformCLM (PHahnSpace.isBKSpace 1 le_rfl) (isBKSpace_lp_infty ℂ) hA'
    refine ⟨‖L‖, Set.forall_mem_range.2 fun nk ↦ ?_⟩
    have h1 := congrFun (matrixTransformCLM_apply (PHahnSpace.isBKSpace 1 le_rfl)
      (isBKSpace_lp_infty ℂ) hA' (bBasisVec 1 le_rfl nk.2)) nk.1
    rw [lpToSeqLM_apply, toSeqLM_bBasisVec, matrixTransform_bBasis] at h1
    have hnorm : ((nk.2 + 1 : ℕ) : ℝ)⁻¹ * ‖∑ v ∈ Finset.range (nk.2 + 1), A nk.1 v‖ =
        ‖(L (bBasisVec 1 le_rfl nk.2) : ℕ → ℂ) nk.1‖ := by
      rw [h1, norm_mul, norm_inv, Complex.norm_natCast]
    rw [hnorm]
    calc ‖(L (bBasisVec 1 le_rfl nk.2) : ℕ → ℂ) nk.1‖
        ≤ ‖L (bBasisVec 1 le_rfl nk.2)‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero _ nk.1
      _ ≤ ‖L‖ * ‖bBasisVec 1 le_rfl nk.2‖ := L.le_opNorm _
      _ = ‖L‖ := by rw [norm_bBasisVec_one, mul_one]
  · rintro ⟨M, hM⟩
    let B : ℕ → ℕ → ℂ := fun n k ↦ ((k + 1 : ℕ) : ℂ)⁻¹ * ∑ v ∈ Finset.range (k + 1), A n v
    have hB_entry (n k : ℕ) : ‖B n k‖ ≤ M := by
      dsimp only [B]
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      exact hM ⟨(n, k), rfl⟩
    have hB_lInfty : MemMatrixClass B {x | MemL1Seq x} {x | MemLInftySeq x} :=
      (memMatrixClass_l1_lInfty_iff B).2 ⟨M, hB_entry⟩
    have hB_bdd (n : ℕ) : MemLInftySeq (B n) :=
      (memLInftySeq_def (B n)).2 ⟨M, Set.forall_mem_range.2 (hB_entry n)⟩
    obtain ⟨hrow, htrans⟩ := abel_betaDual_and_matrixTransform hB_bdd
    refine memMatrixClass_iff.2 ⟨hrow, fun x hx ↦ ?_⟩
    rw [htrans x hx]
    exact (memMatrixClass_iff.1 hB_lInfty).2 (mTransform x) ((mem_pHahnSet_one_iff x).1 hx).2

/-- **Lemma 3.3(ii)**: for `1 < p < ∞` with conjugate exponent
`q = dualConj p`, `A ∈ (ℓ_p : ℓ_∞)` if and only if
`∃ M, ∀ n, Summable (fun k ↦ ‖A n k‖ ^ q) ∧ ∑' k, ‖A n k‖ ^ q ≤ M`. -/
theorem memMatrixClass_lp_lInfty_iff {p : ℝ} (hp : 1 < p) (A : ℕ → ℕ → ℂ) :
    MemMatrixClass A {x | MemLpSeq p x} {x | MemLInftySeq x} ↔
      ∃ M : ℝ, ∀ n : ℕ,
        Summable (fun k ↦ ‖A n k‖ ^ dualConj p) ∧
        ∑' k, ‖A n k‖ ^ dualConj p ≤ M := by
  have hq : 1 < dualConj p := one_lt_dualConj hp
  have hpq : p.HolderConjugate (dualConj p) := holderConjugate_dualConj hp
  let p' : ℝ≥0∞ := ENNReal.ofReal p
  let q' : ℝ≥0∞ := ENNReal.ofReal (dualConj p)
  have : Fact (1 ≤ p') := fact_one_le_ofReal hp.le
  have : Fact (1 ≤ q') := fact_one_le_ofReal hq.le
  have hp_top : p' ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_top : q' ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_toReal : p'.toReal = p := ENNReal.toReal_ofReal (by linarith)
  have hq_toReal : q'.toReal = dualConj p := ENNReal.toReal_ofReal (by linarith)
  have hq_pos : 0 < q'.toReal := by rw [hq_toReal]; linarith
  have hpq' : p'.toReal.HolderConjugate q'.toReal := by
    rw [hp_toReal, hq_toReal]; exact hpq
  have : ENNReal.HolderConjugate q' p' := ENNReal.HolderConjugate.of_toReal hpq'.symm
  have hDom : {x : ℕ → ℂ | MemLpSeq p x} = Set.range (lpToSeqLM ℂ p') := by
    rw [range_lpToSeqLM_eq_memLpSeq ℂ p' hp_top, hp_toReal]
  rw [hDom, ← range_lpToSeqLM_infty ℂ, memMatrixClass_lp_infty_iff (isBKSpace_lp ℂ p') A]
  have hrow_iff (n : ℕ) :
      A n ∈ betaDual (Set.range (lpToSeqLM ℂ p')) ↔ Summable fun k ↦ ‖A n k‖ ^ dualConj p := by
    rw [range_lpToSeqLM_eq_memLpSeq ℂ p' hp_top, hp_toReal]
    constructor
    · intro ha
      have ha' : A n ∈ betaDual {x : ℕ → ℂ | Memℓp x p'} := by
        refine mem_betaDual_iff.2 fun x hx ↦ mem_betaDual_iff.1 ha x ?_
        exact (mem_lpToSeqLM_iff_memLpSeq hp x).1 hx
      have hmem := (mem_betaDual_lp_iff hpq.symm (A n)).1 ha'
      rw [memℓp_gen_iff hq_pos, hq_toReal] at hmem
      exact hmem
    · intro hsum
      have hmem : Memℓp (A n) q' := by rw [memℓp_gen_iff hq_pos, hq_toReal]; exact hsum
      have ha' := (mem_betaDual_lp_iff hpq.symm (A n)).2 hmem
      refine mem_betaDual_iff.2 fun x hx ↦ mem_betaDual_iff.1 ha' x ?_
      exact (mem_lpToSeqLM_iff_memLpSeq hp x).2 hx
  have hnorm_eq {n : ℕ} (ha : A n ∈ betaDual (Set.range (lpToSeqLM ℂ p'))) :
      betaDualNorm (lpToSeqLM ℂ p') (A n) ^ dualConj p = ∑' k, ‖A n k‖ ^ dualConj p := by
    rw [betaDualNorm_eq_norm_betaDualCLM (isBKSpace_lp ℂ p') ha]
    have h1 := ContinuousLinearMap.norm_rpow_eq_tsum_norm_lp_single_rpow hq_top hp_top
      (betaDualCLM (isBKSpace_lp ℂ p') ha)
    rw [hq_toReal] at h1
    rw [h1]
    exact tsum_congr fun k ↦ by rw [betaDualCLM_lp_single ha k]
  constructor
  · rintro ⟨hrow, M, hM⟩
    let M' : ℝ := max M 0
    refine ⟨M' ^ dualConj p, fun n ↦ ⟨(hrow_iff n).1 (hrow n), ?_⟩⟩
    rw [← hnorm_eq (hrow n)]
    exact Real.rpow_le_rpow (betaDualNorm_nonneg _ _)
      ((hM ⟨n, rfl⟩).trans (le_max_left M 0)) (by linarith)
  · rintro ⟨M, hM⟩
    let M' : ℝ := max M 0
    have hrow (n : ℕ) : A n ∈ betaDual (Set.range (lpToSeqLM ℂ p')) :=
      (hrow_iff n).2 (hM n).1
    refine ⟨hrow, M' ^ (1 / dualConj p), Set.forall_mem_range.2 fun n ↦ ?_⟩
    have hbd : betaDualNorm (lpToSeqLM ℂ p') (A n) ^ dualConj p ≤ M' := by
      rw [hnorm_eq (hrow n)]
      exact (hM n).2.trans (le_max_left M 0)
    calc betaDualNorm (lpToSeqLM ℂ p') (A n)
        = (betaDualNorm (lpToSeqLM ℂ p') (A n) ^ dualConj p) ^ (1 / dualConj p) := by
          rw [← Real.rpow_mul (betaDualNorm_nonneg _ _), mul_one_div_cancel (by linarith),
            Real.rpow_one]
      _ ≤ M' ^ (1 / dualConj p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (betaDualNorm_nonneg _ _) _) hbd (by positivity)

/-- **Lemma 3.3(ii) (`\label{lemmaR4}`, `p = ∞` boundary)**: `A ∈ (ℓ_∞ : ℓ_∞)` if and only if
`HasBoundedRowL1 A`. -/
theorem memMatrixClass_lInfty_lInfty_iff' (A : ℕ → ℕ → ℂ) :
    MemMatrixClass A {x | MemLInftySeq x} {x | MemLInftySeq x} ↔ HasBoundedRowL1 A :=
  SequenceSpace.memMatrixClass_lInfty_lInfty_iff A

/-- **Lemma 3.2(i)**: `A ∈ (h : c)` if and only if
`sup_{n, k} (k + 1)⁻¹ |∑_{v=0}^k a_{nv}| < ∞` and every column of `A` converges. -/
theorem memMatrixClass_h_c_iff (A : ℕ → ℕ → ℂ) :
    MemMatrixClass A (pHahnSet 1) {x | MemConvergentSeq x} ↔
      BddAbove (Set.range fun nk : ℕ × ℕ ↦
        ((nk.2 + 1 : ℕ) : ℝ)⁻¹ * ‖∑ v ∈ Finset.range (nk.2 + 1), A nk.1 v‖) ∧
        ∀ k, MemConvergentSeq fun n ↦ A n k := by
  have h := memMatrixClass_convergentSeq_iff_of_schauderBasis (PHahnSpace.isBKSpace 1 le_rfl)
    isAKSpace_pHahnSpace_one.toSchauderBasis (A := A)
  rw [PHahnSpace.range_toSeqLM 1 le_rfl, memMatrixClass_h_lInfty_iff A] at h
  rw [h]
  refine and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  rw [IsAKSpace.toSchauderBasis_apply, IsAKSpace.apply_unitVec, matrixTransform_unitSeq]

/-- **Lemma 3.2(ii)**: for `1 < p < ∞` with conjugate exponent
`q = dualConj p`, `A ∈ (ℓ_p : c)` if and only if every column of `A` converges and
`∃ M, ∀ n, Summable (fun k ↦ ‖A n k‖ ^ q) ∧ ∑' k, ‖A n k‖ ^ q ≤ M`. -/
theorem memMatrixClass_lp_c_iff {p : ℝ} (hp : 1 < p) (A : ℕ → ℕ → ℂ) :
    MemMatrixClass A {x | MemLpSeq p x} {x | MemConvergentSeq x} ↔
      (∀ k, MemConvergentSeq fun n ↦ A n k) ∧
        ∃ M : ℝ, ∀ n : ℕ,
          Summable (fun k ↦ ‖A n k‖ ^ dualConj p) ∧
          ∑' k, ‖A n k‖ ^ dualConj p ≤ M := by
  let p' : ℝ≥0∞ := ENNReal.ofReal p
  have : Fact (1 ≤ p') := fact_one_le_ofReal hp.le
  have hp_top : p' ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_toReal : p'.toReal = p := ENNReal.toReal_ofReal (by linarith)
  have hAK : IsAKSpace (lpToSeqLM ℂ p') := isAKSpace_lp ℂ p' hp_top
  have h := memMatrixClass_convergentSeq_iff_of_schauderBasis (isBKSpace_lp ℂ p')
    hAK.toSchauderBasis (A := A)
  rw [range_lpToSeqLM_eq_memLpSeq ℂ p' hp_top, hp_toReal, memMatrixClass_lp_lInfty_iff hp A] at h
  rw [h, and_comm]
  refine and_congr_left fun _ ↦ forall_congr' fun k ↦ ?_
  rw [IsAKSpace.toSchauderBasis_apply, IsAKSpace.apply_unitVec, matrixTransform_unitSeq]

/-- **Lemma 3.4**: `A ∈ (h : c₀)` if and only if
`sup_{n, k} (k + 1)⁻¹ |∑_{v=0}^k a_{nv}| < ∞` and every column of `A` tends to `0`. -/
theorem memMatrixClass_h_c0_iff (A : ℕ → ℕ → ℂ) :
    MemMatrixClass A (pHahnSet 1) {x | MemC0Seq x} ↔
      BddAbove (Set.range fun nk : ℕ × ℕ ↦
        ((nk.2 + 1 : ℕ) : ℝ)⁻¹ * ‖∑ v ∈ Finset.range (nk.2 + 1), A nk.1 v‖) ∧
        ∀ k, MemC0Seq fun n ↦ A n k := by
  have h := memMatrixClass_c0_iff_of_schauderBasis (PHahnSpace.isBKSpace 1 le_rfl)
    isAKSpace_pHahnSpace_one.toSchauderBasis (A := A)
  rw [PHahnSpace.range_toSeqLM 1 le_rfl, memMatrixClass_h_lInfty_iff A] at h
  rw [h]
  refine and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  rw [IsAKSpace.toSchauderBasis_apply, IsAKSpace.apply_unitVec, matrixTransform_unitSeq]

private lemma aTilde_mem_betaDual {A : ℕ → ℕ → ℂ} {X : Set (ℕ → ℂ)}
    (hrow : ∀ n, A n ∈ betaDual X) (n : ℕ) : aTilde A n ∈ betaDual X := by
  have hsub : A n + (-1 : ℂ) • A (n + 1) ∈ betaDual X :=
    betaDual_add_mem (hrow n) (betaDual_smul_mem (-1 : ℂ) (hrow (n + 1)))
  have hsmul := betaDual_smul_mem ((n + 1 : ℕ) : ℂ) hsub
  have hfn : ((n + 1 : ℕ) : ℂ) • (A n + (-1 : ℂ) • A (n + 1)) = aTilde A n := by
    ext k
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, aTilde_apply]
    ring
  rwa [hfn] at hsmul

private lemma mTransform_matrixTransform_eq_aTilde {A : ℕ → ℕ → ℂ} {X : Set (ℕ → ℂ)}
    (hrow : ∀ n, A n ∈ betaDual X) {x : ℕ → ℂ} (hx : x ∈ X) :
    mTransform (matrixTransform A x) = matrixTransform (aTilde A) x := by
  ext n
  rw [mTransform_apply, matrixTransform_apply, matrixTransform_apply, matrixTransform_apply]
  have h1 : MemCSSeq fun k ↦ A n k * x k := mem_betaDual_iff.1 (hrow n) x hx
  have h2 : MemCSSeq fun k ↦ A (n + 1) k * x k := mem_betaDual_iff.1 (hrow (n + 1)) x hx
  have h12 : MemCSSeq ((fun k ↦ A n k * x k) - fun k ↦ A (n + 1) k * x k) :=
    (memCSSeq_def _).2 ⟨_, (h1.tendsto_sum_seriesLim.sub h2.tendsto_sum_seriesLim).congr
      fun N ↦ by simp only [Pi.sub_apply, Finset.sum_sub_distrib]⟩
  rw [← seriesLim_sub h1 h2, ← smul_eq_mul, ← seriesLim_smul ((n + 1 : ℕ) : ℂ) h12]
  refine congrArg seriesLim (funext fun k ↦ ?_)
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, aTilde_apply]
  ring

/-- **Lemma 3.5**: `A ∈ (h : h)` if and only if every column of `A` tends to
`0`, `∑_{n=0}^∞ (n + 1) |a_{nk} - a_{n+1, k}|` converges for each `k`, and
`sup_k (k + 1)⁻¹ ∑_{n=0}^∞ (n + 1) |∑_{v=0}^k (a_{nv} - a_{n+1, v})| < ∞`. -/
theorem memMatrixClass_h_h_iff (A : ℕ → ℕ → ℂ) :
    MemMatrixClass A (pHahnSet 1) (pHahnSet 1) ↔
      (∀ k, MemC0Seq fun n ↦ A n k) ∧
      (∀ k, Summable fun n ↦ ((n + 1 : ℕ) : ℝ) * ‖A n k - A (n + 1) k‖) ∧
      BddAbove (Set.range fun k : ℕ ↦
        ((k + 1 : ℕ) : ℝ)⁻¹ *
          ∑' n, ((n + 1 : ℕ) : ℝ) * ‖∑ v ∈ Finset.range (k + 1), (A n v - A (n + 1) v)‖) := by
  have h_char :
      MemMatrixClass A (pHahnSet 1) (pHahnSet 1) ↔
        MemMatrixClass A (pHahnSet 1) {y | MemC0Seq y} ∧
        MemMatrixClass (aTilde A) (pHahnSet 1) {y | MemL1Seq y} := by
    constructor
    · intro hA
      have hA' := memMatrixClass_iff.1 hA
      refine ⟨memMatrixClass_iff.2 ⟨hA'.1, fun x hx ↦ ((mem_pHahnSet_one_iff _).1
        (hA'.2 x hx)).1⟩, memMatrixClass_iff.2 ⟨aTilde_mem_betaDual hA'.1, fun x hx ↦ ?_⟩⟩
      rw [Set.mem_ofPred_eq, ← mTransform_matrixTransform_eq_aTilde hA'.1 hx]
      exact ((mem_pHahnSet_one_iff _).1 (hA'.2 x hx)).2
    · rintro ⟨hC0, hL1⟩
      have hC0' := memMatrixClass_iff.1 hC0
      refine memMatrixClass_iff.2 ⟨hC0'.1, fun x hx ↦ (mem_pHahnSet_one_iff _).2 ?_⟩
      refine ⟨hC0'.2 x hx, ?_⟩
      rw [mTransform_matrixTransform_eq_aTilde hC0'.1 hx]
      exact (memMatrixClass_iff.1 hL1).2 x hx
  have hnorm_aTilde_entry (n k : ℕ) :
      ‖aTilde A n k‖ = ((n + 1 : ℕ) : ℝ) * ‖A n k - A (n + 1) k‖ := by
    rw [aTilde_apply, norm_mul, Complex.norm_natCast]
  have hnorm_aTilde_sum (n k : ℕ) :
      ‖∑ v ∈ Finset.range (k + 1), aTilde A n v‖ =
        ((n + 1 : ℕ) : ℝ) * ‖∑ v ∈ Finset.range (k + 1), (A n v - A (n + 1) v)‖ := by
    have heq : ∑ v ∈ Finset.range (k + 1), aTilde A n v =
        ((n + 1 : ℕ) : ℂ) * ∑ v ∈ Finset.range (k + 1), (A n v - A (n + 1) v) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ aTilde_apply A n v
    rw [heq, norm_mul, Complex.norm_natCast]
  rw [h_char, memMatrixClass_h_c0_iff A, memMatrixClass_h_l1_iff (aTilde A)]
  simp_rw [hnorm_aTilde_entry, hnorm_aTilde_sum]
  constructor
  · rintro ⟨⟨_, hc0⟩, ⟨hsum, hbdd⟩⟩
    exact ⟨hc0, hsum, hbdd⟩
  · rintro ⟨hc0, hsum, M, hM⟩
    refine ⟨⟨⟨M, Set.forall_mem_range.2 fun nk ↦ ?_⟩, hc0⟩, ⟨hsum, M, hM⟩⟩
    let n := nk.1
    let k := nk.2
    let S : ℕ → ℂ := fun m ↦ ∑ v ∈ Finset.range (k + 1), A m v
    have hS_diff_eq (m : ℕ) :
        S m - S (m + 1) = ∑ v ∈ Finset.range (k + 1), (A m v - A (m + 1) v) := by
      simp only [S, Finset.sum_sub_distrib]
    have hS_wsum : Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * ‖S m - S (m + 1)‖ := by
      have hfin : Summable fun m : ℕ ↦
          ∑ v ∈ Finset.range (k + 1), ((m + 1 : ℕ) : ℝ) * ‖A m v - A (m + 1) v‖ :=
        summable_sum fun v _ ↦ hsum v
      refine hfin.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
      rw [hS_diff_eq m, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg _)
    have hS_nsum : Summable fun m : ℕ ↦ ‖S m - S (m + 1)‖ :=
      hS_wsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦
        le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast Nat.succ_pos m)
    have hS_shift_nsum : Summable fun m : ℕ ↦ ‖S (n + m) - S (n + m + 1)‖ :=
      ((summable_nat_add_iff n).2 hS_nsum).congr fun m ↦ by rw [add_comm n m, add_assoc]
    have hS_shift_sum : Summable fun m : ℕ ↦ S (n + m) - S (n + m + 1) :=
      hS_shift_nsum.of_norm
    have hS_lim : Tendsto (fun m : ℕ ↦ S (n + m)) atTop (𝓝 0) := by
      have h0 : (0 : ℂ) = ∑ _v ∈ Finset.range (k + 1), (0 : ℂ) := by simp
      rw [h0]
      exact tendsto_finsetSum _ fun v _ ↦
        ((memC0Seq_def _).1 (hc0 v)).comp (tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun m hm ↦ by omega⟩)
    have hS_tele : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, (S (n + m) - S (n + m + 1)))
        atTop (𝓝 (S n)) := by
      have hsub := (tendsto_const_nhds (x := S n)).sub hS_lim
      rw [sub_zero] at hsub
      refine hsub.congr fun N ↦ ?_
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ← ih, add_assoc]; ring
    have hSn_eq : S n = ∑' m : ℕ, (S (n + m) - S (n + m + 1)) :=
      tendsto_nhds_unique hS_tele hS_shift_sum.hasSum.tendsto_sum_nat
    have hSn_le : ‖S n‖ ≤ ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * ‖S m - S (m + 1)‖ := by
      calc ‖S n‖
          = ‖∑' m : ℕ, (S (n + m) - S (n + m + 1))‖ := by rw [hSn_eq]
        _ ≤ ∑' m : ℕ, ‖S (n + m) - S (n + m + 1)‖ := norm_tsum_le_tsum_norm hS_shift_nsum
        _ ≤ ∑' m : ℕ, ((m + n + 1 : ℕ) : ℝ) * ‖S (m + n) - S (m + n + 1)‖ :=
            hS_shift_nsum.tsum_le_tsum (fun m ↦ by
              rw [add_comm n m]
              exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast Nat.succ_pos _))
              ((summable_nat_add_iff n).2 hS_wsum)
        _ ≤ ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * ‖S m - S (m + 1)‖ := by
            have hsplit := hS_wsum.sum_add_tsum_nat_add n
            have h0 : 0 ≤ ∑ m ∈ Finset.range n, ((m + 1 : ℕ) : ℝ) * ‖S m - S (m + 1)‖ :=
              Finset.sum_nonneg fun _ _ ↦ by positivity
            linarith
    calc ((k + 1 : ℕ) : ℝ)⁻¹ * ‖∑ v ∈ Finset.range (k + 1), A n v‖
        = ((k + 1 : ℕ) : ℝ)⁻¹ * ‖S n‖ := rfl
      _ ≤ ((k + 1 : ℕ) : ℝ)⁻¹ * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * ‖S m - S (m + 1)‖ :=
          mul_le_mul_of_nonneg_left hSn_le (by positivity)
      _ ≤ M := by simpa only [hS_diff_eq] using hM ⟨k, rfl⟩

end MatrixClassLemmas

/-! ### Section 2: Wilansky's Theorem 7.2.7 for FK-Spaces (Lemma 3.8) -/

section WilanskyFKDuality

/-- **Lemma 3.8(i), first inclusion**: `X^β ⊆ X^γ` for every sequence set
`X : Set (ℕ → ℂ)`. -/
theorem betaDual_subset_gammaDual' (X : Set (ℕ → ℂ)) : betaDual X ⊆ gammaDual X :=
  betaDual_subset_gammaDual X

private lemma exists_seminorm_bound_partialSum_of_gammaDual {E : Type*} [AddCommGroup E]
    [Module ℂ E] [UniformSpace E] [IsFrechetSequenceSpace ℂ ℕ E] {a : ℕ → ℂ}
    (ha : a ∈ gammaDual (Set.range fun x : E ↦ fun k ↦ seqCoord ℂ ℕ k x)) :
    ∃ p : Seminorm ℂ E, Continuous p ∧
      ∀ (n : ℕ) (x : E), ‖∑ k ∈ Finset.range n, a k * seqCoord ℂ ℕ k x‖ ≤ p x := by
  have hFr : IsFrechetSpace ℂ E := inferInstance
  have := hFr.isUniformAddGroup
  have := hFr.barrelledSpace
  obtain ⟨q, _, hq⟩ := IsFrechetSpace.exists_monotone_nat (𝕜 := ℂ) (E := E)
  have : ContinuousSMul ℂ E := hq.continuousSMul
  let S : ℕ → E →L[ℂ] ℂ := fun n ↦ ∑ k ∈ Finset.range n, a k • seqCoord ℂ ℕ k
  have hS_apply (n : ℕ) (x : E) : S n x = ∑ k ∈ Finset.range n, a k * seqCoord ℂ ℕ k x := by
    simp [S, smul_eq_mul]
  let qC : SeminormFamily ℂ ℂ Unit := fun _ ↦ normSeminorm ℂ ℂ
  have hqC : WithSeminorms qC := norm_withSeminorms ℂ ℂ
  have hbdd : ∀ (_ : Unit) (x : E), BddAbove (Set.range fun n : ℕ ↦ qC () (S n x)) := by
    intro _ x
    have hmem : MemBSSeq fun k ↦ a k * seqCoord ℂ ℕ k x :=
      mem_gammaDual_iff.1 ha (fun k ↦ seqCoord ℂ ℕ k x) ⟨x, rfl⟩
    obtain ⟨M, hM⟩ := (memBSSeq_def _).1 hmem
    refine ⟨max 0 M, Set.forall_mem_range.2 fun n ↦ ?_⟩
    change ‖S n x‖ ≤ max 0 M
    rw [hS_apply]
    cases n with
    | zero => simp
    | succ m => exact (hM ⟨m, rfl⟩).trans (le_max_right 0 M)
  obtain ⟨p, hp_cont, hp_le⟩ := (hqC.uniformEquicontinuous_iff_exists_continuous_seminorm
    (fun n ↦ (S n).toLinearMap)).mp (hqC.banach_steinhaus hbdd) ()
  exact ⟨p, hp_cont, fun n x ↦ by
    simpa only [qC, Seminorm.comp_apply, coe_normSeminorm, ContinuousLinearMap.coe_coe,
      hS_apply] using hp_le n x⟩

/-- **Lemma 3.8(i), second inclusion (`\label{lem0}`, Wilansky Theorem 7.2.7)**: for any FK-space
`E` (`IsFrechetSequenceSpace ℂ ℕ E`) containing unit vectors `e : ℕ → E` with
`seqCoord ℂ ℕ i (e j) = unitSeq j i`, `E^γ ⊆ E^f`. -/
theorem gammaDual_subset_fDual_of_isFrechetSequenceSpace {E : Type*} [AddCommGroup E] [Module ℂ E]
    [UniformSpace E] [IsFrechetSequenceSpace ℂ ℕ E] (e : ℕ → E)
    (he : ∀ i j : ℕ, seqCoord ℂ ℕ i (e j) = unitSeq j i) :
    gammaDual (Set.range fun x : E ↦ fun k ↦ seqCoord ℂ ℕ k x) ⊆ fDual E e := by
  intro a ha
  have hFr : IsFrechetSpace ℂ E := inferInstance
  have := hFr.isUniformAddGroup
  have := hFr.toPolynormableSpace
  obtain ⟨p, hp_cont, hp_le⟩ := exists_seminorm_bound_partialSum_of_gammaDual ha
  let V : Submodule ℂ E := Submodule.span ℂ (Set.range e)
  have hfin (x : E) (hx : x ∈ V) : MemFinSeq fun k ↦ seqCoord ℂ ℕ k x := by
    rw [memFinSeq_def]
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      refine (Set.finite_singleton j).subset fun i hi ↦ ?_
      by_contra hne
      exact hi (by
        change seqCoord ℂ ℕ i (e j) = 0
        rw [he i j, unitSeq_ne (by simpa only [Set.mem_singleton_iff] using hne)])
    | zero => simp
    | add x y _ _ ihx ihy =>
      refine (ihx.union ihy).subset fun k hk ↦ ?_
      by_contra hnot
      simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
      exact hk (by simp [hnot.1, hnot.2])
    | smul c x _ ihx =>
      refine ihx.subset fun k hk ↦ ?_
      by_contra hnot
      simp only [Function.mem_support, not_not] at hnot
      exact hk (by simp [hnot])
  have hcs (z : V) : MemCSSeq fun k ↦ a k * seqCoord ℂ ℕ k z.1 :=
    ((memFinSeq_def _).2 (((memFinSeq_def _).1 (hfin z.1 z.2)).subset fun k hk ↦ by
      by_contra h0
      exact hk (by simp [not_not.1 h0]))).memL1Seq.memCSSeq
  let f0 : Module.Dual ℂ V :=
    { toFun x := seriesLim fun k ↦ a k * seqCoord ℂ ℕ k x.1
      map_add' x y := by
        have hfn : (fun k ↦ a k * seqCoord ℂ ℕ k (x + y).1) =
            (fun k ↦ a k * seqCoord ℂ ℕ k x.1) + (fun k ↦ a k * seqCoord ℂ ℕ k y.1) := by
          ext k; simp [mul_add]
        rw [hfn, seriesLim_add (hcs x) (hcs y)]
      map_smul' c x := by
        have hfn : (fun k ↦ a k * seqCoord ℂ ℕ k (c • x).1) =
            c • (fun k ↦ a k * seqCoord ℂ ℕ k x.1) := by
          ext k; simp [mul_left_comm]
        rw [hfn, RingHom.id_apply, seriesLim_smul c (hcs x)] }
  have hf0_le (x : V) : ‖f0 x‖ ≤ p x.1 :=
    le_of_tendsto (hcs x).tendsto_sum_seriesLim.norm
      (Eventually.of_forall fun N ↦ hp_le (N + 1) x.1)
  obtain ⟨g, hg_ext, _⟩ :=
    Module.Dual.exists_continuous_extension_of_le_seminorm V f0 hp_cont hf0_le
  refine (mem_fDual_iff e a).2 ⟨g, fun k ↦ ?_⟩
  let ek : V := ⟨e k, Submodule.subset_span ⟨k, rfl⟩⟩
  calc g (e k) = f0 ek := hg_ext ek
    _ = seriesLim fun i ↦ a i * seqCoord ℂ ℕ i (e k) := rfl
    _ = seriesLim fun i ↦ a i * unitSeq k i := by
        exact congrArg seriesLim (funext fun i ↦ by rw [he i k])
    _ = a k := seriesLim_mul_unitSeq a k

/-- **Lemma 3.8(ii) (`\label{lem0}`, Wilansky Theorem 7.2.7)**: if an FK-space
`(E, seqCoord, e)` has the AK-property, then `E^β = E^f`. -/
theorem betaDual_eq_fDual_of_ak {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsFrechetSequenceSpace ℂ ℕ E] (e : ℕ → E)
    (he : ∀ i j : ℕ, seqCoord ℂ ℕ i (e j) = unitSeq j i)
    (hak : ∀ x : E, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, seqCoord ℂ ℕ k x • e k) atTop (𝓝 x)) :
    betaDual (Set.range fun x : E ↦ fun k ↦ seqCoord ℂ ℕ k x) = fDual E e := by
  refine Set.Subset.antisymm
    ((betaDual_subset_gammaDual' _).trans (gammaDual_subset_fDual_of_isFrechetSequenceSpace e he))
    fun a ha ↦ ?_
  obtain ⟨f, hf⟩ := (mem_fDual_iff e a).1 ha
  refine mem_betaDual_iff.2 ?_
  rintro _ ⟨x, rfl⟩
  refine (memCSSeq_def _).2 ⟨f x, ?_⟩
  have hlim := ((f.continuous.tendsto x).comp (hak x)).comp (tendsto_add_atTop_nat 1)
  refine hlim.congr fun n ↦ ?_
  simp only [Function.comp_apply, map_sum, map_smul, smul_eq_mul, hf]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- **Lemma 3.8(iii) (`\label{lem0}`, Wilansky Theorem 7.2.7)**: if an FK-space
`(E, seqCoord)` has the AD-property (`IsADSpace`), then `E^β = E^γ`. -/
theorem betaDual_eq_gammaDual_of_ad {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsFrechetSequenceSpace ℂ ℕ E] (had : IsADSpace (fun (x : E) k ↦ seqCoord ℂ ℕ k x)) :
    betaDual (Set.range fun x : E ↦ fun k ↦ seqCoord ℂ ℕ k x) =
      gammaDual (Set.range fun x : E ↦ fun k ↦ seqCoord ℂ ℕ k x) := by
  have hFr : IsFrechetSpace ℂ E := inferInstance
  have := hFr.isUniformAddGroup
  refine Set.Subset.antisymm (betaDual_subset_gammaDual' _) fun a ha ↦ ?_
  obtain ⟨p, hp_cont, hp_le⟩ := exists_seminorm_bound_partialSum_of_gammaDual ha
  refine mem_betaDual_iff.2 ?_
  rintro _ ⟨x, rfl⟩
  let S : ℕ → E → ℂ := fun n y ↦ ∑ k ∈ Finset.range n, a k * seqCoord ℂ ℕ k y
  have hS_cauchy : CauchySeq fun n ↦ S n x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hcont : Continuous fun y : E ↦ p (y - x) :=
      hp_cont.comp (continuous_id.sub continuous_const)
    have hopen : IsOpen {y : E | p (y - x) < ε / 3} := isOpen_lt hcont continuous_const
    have hx_mem : x ∈ {y : E | p (y - x) < ε / 3} := by
      simp only [Set.mem_ofPred_eq, sub_self, map_zero]; positivity
    obtain ⟨y, hy_ball, hy_fin⟩ :=
      ((isADSpace_iff _).1 had).inter_open_nonempty _ hopen ⟨x, hx_mem⟩
    have hy_fin' : (Function.support fun k ↦ seqCoord ℂ ℕ k y).Finite := (memFinSeq_def _).1 hy_fin
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ k ≥ N, seqCoord ℂ ℕ k y = 0 := by
      classical
      by_cases hne : hy_fin'.toFinset.Nonempty
      · refine ⟨hy_fin'.toFinset.sup id + 1, fun k hk ↦ ?_⟩
        by_contra h0
        have hk_mem := hy_fin'.mem_toFinset.2 h0
        have hle := Finset.le_sup (f := id) hk_mem
        simp only [id] at hle
        omega
      · refine ⟨0, fun k _ ↦ ?_⟩
        by_contra h0
        exact hne ⟨k, hy_fin'.mem_toFinset.2 h0⟩
    have hSy_eq {m n : ℕ} (hm : N ≤ m) (hn : N ≤ n) : S m y = S n y := by
      have hcut (r : ℕ) (hr : N ≤ r) : S r y = S N y := by
        dsimp only [S]
        rw [← Finset.sum_subset (Finset.range_mono hr)]
        intro k _ hk
        have hkN : k ≥ N := by simp only [Finset.mem_range, not_lt] at hk; exact hk
        rw [hN k hkN, mul_zero]
      rw [hcut m hm, hcut n hn]
    have hdiff (n : ℕ) : ‖S n x - S n y‖ ≤ p (y - x) := by
      have hlin : S n x - S n y = -(S n (y - x)) := by
        dsimp only [S]
        rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_sub]
        ring
      rw [hlin, norm_neg]
      exact hp_le n (y - x)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have htri : S m x - S n x = (S m x - S m y) + (S m y - S n y) + (S n y - S n x) := by ring
    have hmid : S m y - S n y = 0 := sub_eq_zero.2 (hSy_eq hm hn)
    rw [htri, hmid, add_zero]
    have h1 := norm_add_le (S m x - S m y) (S n y - S n x)
    have h2 : ‖S n y - S n x‖ = ‖S n x - S n y‖ := norm_sub_rev _ _
    have hy_lt : p (y - x) < ε / 3 := hy_ball
    linarith [hdiff m, hdiff n]
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hS_cauchy
  exact (memCSSeq_def _).2 ⟨l, hl.comp (tendsto_add_atTop_nat 1)⟩

end WilanskyFKDuality

/-! ### Section 3: Perfect, Solid, and Monotone Sequence Spaces (Lemma 3.10) -/

section SolidityLemmas

/-- **Lemma 3.10(i), first implication**: every perfect sequence space is
solid (normal). -/
theorem isSolid_of_isPerfect {𝕜 : Type*} [NormedField 𝕜] {X : Set (ℕ → 𝕜)}
    (hX : IsPerfectSeqSpace X) : IsSolidSeqSpace X :=
  hX.isSolid

/-- **Lemma 3.10(i), second implication**: every solid sequence space is
monotone. -/
theorem isMonotone_of_isSolid {𝕜 : Type*} [NormedRing 𝕜] [NormOneClass 𝕜] {X : Set (ℕ → 𝕜)}
    (hX : IsSolidSeqSpace X) : IsMonotoneSeqSpace X :=
  hX.isMonotone

/-- **Lemma 3.10(ii)**: if `X : Set (ℕ → ℂ)` is solid (normal), then
`X^α = X^γ`. -/
theorem alphaDual_eq_gammaDual_of_isSolid {X : Set (ℕ → ℂ)} (hX : IsSolidSeqSpace X) :
    alphaDual X = gammaDual X := by
  refine Set.Subset.antisymm
    ((alphaDual_subset_betaDual X).trans (betaDual_subset_gammaDual X)) fun a ha ↦ ?_
  rw [mem_alphaDual_iff]
  intro x hx
  let θ : ℕ → ℂ := fun k ↦ starRingEnd ℂ (a k * x k) / (‖a k * x k‖ : ℂ)
  have hθ_norm (k : ℕ) : ‖θ k‖ ≤ 1 := by
    dsimp only [θ]
    rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    exact div_self_le_one ‖a k * x k‖
  have hy_mem : (fun k ↦ θ k * x k) ∈ X := hX x hx θ hθ_norm
  have hmul_eq (k : ℕ) : a k * (θ k * x k) = (‖a k * x k‖ : ℂ) := by
    dsimp only [θ]
    have hre :
        a k * x k * (starRingEnd ℂ (a k * x k) / (‖a k * x k‖ : ℂ)) = (‖a k * x k‖ : ℂ) := by
      rcases eq_or_ne (‖a k * x k‖ : ℂ) 0 with h0 | hne
      · have hz : a k * x k = 0 := norm_eq_zero.1 (by simpa only [Complex.ofReal_eq_zero] using h0)
        simp [hz]
      · rw [mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq,
          mul_div_cancel_right₀ _ hne]
    calc a k * (starRingEnd ℂ (a k * x k) / (‖a k * x k‖ : ℂ) * x k)
        = a k * x k * (starRingEnd ℂ (a k * x k) / (‖a k * x k‖ : ℂ)) := by ring
      _ = (‖a k * x k‖ : ℂ) := hre
  have hbs : MemBSSeq fun k ↦ (‖a k * x k‖ : ℂ) := by
    simpa only [hmul_eq] using mem_gammaDual_iff.1 ha _ hy_mem
  obtain ⟨M, hM⟩ := (memBSSeq_def _).1 hbs
  rw [memL1Seq_def]
  refine summable_of_sum_range_le (c := M) (fun _ ↦ norm_nonneg _) fun N ↦ ?_
  have hle : ∑ k ∈ Finset.range N, ‖a k * x k‖ ≤ ∑ k ∈ Finset.range (N + 1), ‖a k * x k‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N))
      fun _ _ _ ↦ norm_nonneg _
  have hnorm : ‖∑ k ∈ Finset.range (N + 1), (‖a k * x k‖ : ℂ)‖ =
      ∑ k ∈ Finset.range (N + 1), ‖a k * x k‖ := by
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  exact hle.trans (hnorm ▸ hM ⟨N, rfl⟩)

/-- **Lemma 3.10(iii)**: if `X : Set (ℕ → ℂ)` is monotone, then
`X^α = X^β`. -/
theorem alphaDual_eq_betaDual_of_isMonotone {X : Set (ℕ → ℂ)} (hX : IsMonotoneSeqSpace X) :
    alphaDual X = betaDual X := by
  refine Set.Subset.antisymm (alphaDual_subset_betaDual X) fun a ha ↦ ?_
  rw [mem_alphaDual_iff]
  intro x hx
  let z : ℕ → ℂ := fun k ↦ a k * x k
  have hs_nonneg (s : Set ℕ) (f : ℕ → ℝ) (hf_nonneg : ∀ k ∈ s, 0 ≤ f k)
      (hconv : ∃ L : ℝ, Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1),
        by classical exact if k ∈ s then f k else 0) atTop (𝓝 L)) :
      Summable fun k ↦ by classical exact if k ∈ s then f k else 0 := by
    obtain ⟨L, hL⟩ := hconv
    have hnonneg (k : ℕ) : (0 : ℝ) ≤ (by classical exact if k ∈ s then f k else 0) := by
      classical
      split_ifs with hk
      · exact hf_nonneg k hk
      · exact le_rfl
    refine summable_of_sum_range_le (c := L) hnonneg fun N ↦ ?_
    have hmono : Monotone fun n : ℕ ↦
        ∑ k ∈ Finset.range (n + 1), by classical exact if k ∈ s then f k else 0 :=
      fun m n hmn ↦ Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.add_le_add_right hmn 1)) fun k _ _ ↦ hnonneg k
    have hle : (∑ k ∈ Finset.range N, by classical exact if k ∈ s then f k else 0) ≤
        ∑ k ∈ Finset.range (N + 1), by classical exact if k ∈ s then f k else 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N))
        fun k _ _ ↦ hnonneg k
    exact hle.trans (hmono.ge_of_tendsto hL N)
  have hcs_restrict (s : Set ℕ) :
      MemCSSeq fun k ↦ by classical exact if k ∈ s then z k else 0 := by
    have hres := mem_betaDual_iff.1 ha _ ((isMonotoneSeqSpace_iff X).1 hX x hx s)
    obtain ⟨l, hl⟩ := (memCSSeq_def _).1 hres
    refine (memCSSeq_def _).2 ⟨l, hl.congr fun n ↦ Finset.sum_congr rfl fun k _ ↦ ?_⟩
    by_cases hk : k ∈ s <;> simp [z, hk]
  have hre_pos : Summable fun k ↦
      by classical exact if 0 ≤ (z k).re then (z k).re else 0 := by
    obtain ⟨l, hl⟩ := (memCSSeq_def _).1 (hcs_restrict {k | 0 ≤ (z k).re})
    refine hs_nonneg {k | 0 ≤ (z k).re} (fun k ↦ (z k).re) (fun _ hk ↦ hk) ⟨l.re, ?_⟩
    refine ((Complex.continuous_re.tendsto l).comp hl).congr fun n ↦ ?_
    simp only [Function.comp_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : 0 ≤ (z k).re <;> simp [hk]
  have hre_neg : Summable fun k ↦
      by classical exact if (z k).re < 0 then -(z k).re else 0 := by
    obtain ⟨l, hl⟩ := (memCSSeq_def _).1 (hcs_restrict {k | (z k).re < 0})
    refine hs_nonneg {k | (z k).re < 0} (fun k ↦ -(z k).re)
      (fun _ hk ↦ neg_nonneg.2 (le_of_lt hk)) ⟨-l.re, ?_⟩
    have hlim := ((Complex.continuous_re.tendsto l).comp hl).neg
    refine hlim.congr fun n ↦ ?_
    simp only [Function.comp_apply, Complex.re_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : (z k).re < 0 <;> simp [hk]
  have him_pos : Summable fun k ↦
      by classical exact if 0 ≤ (z k).im then (z k).im else 0 := by
    obtain ⟨l, hl⟩ := (memCSSeq_def _).1 (hcs_restrict {k | 0 ≤ (z k).im})
    refine hs_nonneg {k | 0 ≤ (z k).im} (fun k ↦ (z k).im) (fun _ hk ↦ hk) ⟨l.im, ?_⟩
    refine ((Complex.continuous_im.tendsto l).comp hl).congr fun n ↦ ?_
    simp only [Function.comp_apply, Complex.im_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : 0 ≤ (z k).im <;> simp [hk]
  have him_neg : Summable fun k ↦
      by classical exact if (z k).im < 0 then -(z k).im else 0 := by
    obtain ⟨l, hl⟩ := (memCSSeq_def _).1 (hcs_restrict {k | (z k).im < 0})
    refine hs_nonneg {k | (z k).im < 0} (fun k ↦ -(z k).im)
      (fun _ hk ↦ neg_nonneg.2 (le_of_lt hk)) ⟨-l.im, ?_⟩
    have hlim := ((Complex.continuous_im.tendsto l).comp hl).neg
    refine hlim.congr fun n ↦ ?_
    simp only [Function.comp_apply, Complex.im_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : (z k).im < 0 <;> simp [hk]
  have hsum_re : Summable fun k ↦ |(z k).re| := by
    refine (hre_pos.add hre_neg).congr fun k ↦ ?_
    by_cases hk : 0 ≤ (z k).re
    · rw [abs_of_nonneg hk, ite_eq_left hk, ite_eq_right (not_lt.2 hk), add_zero]
    · have hlt : (z k).re < 0 := not_le.1 hk
      rw [abs_of_neg hlt, ite_eq_right hk, ite_eq_left hlt, zero_add]
  have hsum_im : Summable fun k ↦ |(z k).im| := by
    refine (him_pos.add him_neg).congr fun k ↦ ?_
    by_cases hk : 0 ≤ (z k).im
    · rw [abs_of_nonneg hk, ite_eq_left hk, ite_eq_right (not_lt.2 hk), add_zero]
    · have hlt : (z k).im < 0 := not_le.1 hk
      rw [abs_of_neg hlt, ite_eq_right hk, ite_eq_left hlt, zero_add]
  rw [memL1Seq_def]
  exact (hsum_re.add hsum_im).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦
    Complex.norm_le_abs_re_add_abs_im (z k)

end SolidityLemmas

/-! ### Section 4: Triangle-Matrix Target Reduction (Lemma 4.1) -/

section MatrixDomainReduction

/-- **Lemma 4.1**: if `U` is a triangle matrix, then `A ∈ (X : Y_U)` if and
only if `U A ∈ (X : Y)`. -/
theorem memMatrixClass_matrixDomain_iff_of_isTriangleMatrix {U A : ℕ → ℕ → ℂ}
    (hU : IsTriangleMatrix U) (X Y : Set (ℕ → ℂ)) :
    MemMatrixClass A X (matrixDomain U Y) ↔ MemMatrixClass (triMatrixMul U A) X Y :=
  hU.memMatrixClass_matrixDomain_iff X Y

end MatrixDomainReduction

end Papers.arxiv_1401_2475
